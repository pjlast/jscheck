//! Thin Language Server Protocol (`--lsp`) surface over `jscheck-workspace`.
//!
//! Serves both standalone JavaScript (`.js`, `.mjs`, `.cjs`) and embedded HTML `<script>`
//! documents (`.html`, `.htm`) with live diagnostics, provenance related-information links,
//! hover types, cross-file go-to-definition, find-references, and structural completions.

mod position;

use std::collections::HashMap;
use std::env;
use std::error::Error;
use std::path::{Path, PathBuf};

use jscheck_infer::{
    Diagnostic as CoreDiagnostic, DocumentSymbolInfo, FoldingRangeKindInfo, InlayHintKindInfo,
    OutlineKind, Severity,
};
use jscheck_workspace::{CodeActionKindInfo, CompletionKind, HighlightKind, Workspace};
use lsp_server::{Connection, ExtractError, Message, Notification, Request, Response};
use lsp_types::notification::{
    DidChangeTextDocument, DidCloseTextDocument, DidOpenTextDocument, DidSaveTextDocument,
    Notification as LspNotification, PublishDiagnostics,
};
use lsp_types::request::{
    CodeActionRequest, Completion, DocumentHighlightRequest, DocumentSymbolRequest,
    FoldingRangeRequest, GotoDefinition, HoverRequest, InlayHintRequest, PrepareRenameRequest,
    References, Rename, Request as LspRequest, SemanticTokensFullRequest, SignatureHelpRequest,
    WorkspaceSymbolRequest,
};
use lsp_types::{
    CodeAction, CodeActionKind, CodeActionOptions, CodeActionOrCommand,
    CodeActionProviderCapability, CodeActionResponse, CompletionItem, CompletionItemKind,
    CompletionOptions, CompletionResponse, Diagnostic, DiagnosticRelatedInformation,
    DiagnosticSeverity, DocumentHighlight, DocumentHighlightKind, DocumentSymbol,
    DocumentSymbolResponse, Documentation, FoldingRange, FoldingRangeKind,
    FoldingRangeProviderCapability, GotoDefinitionResponse, Hover, HoverContents,
    HoverProviderCapability, InitializeParams, InlayHint, InlayHintKind, InlayHintLabel, Location,
    MarkupContent, MarkupKind, OneOf, ParameterInformation, ParameterLabel, PrepareRenameResponse,
    PublishDiagnosticsParams, RenameOptions, SaveOptions, SemanticToken, SemanticTokenModifier,
    SemanticTokenType, SemanticTokens, SemanticTokensFullOptions, SemanticTokensLegend,
    SemanticTokensOptions, SemanticTokensResult, SemanticTokensServerCapabilities,
    ServerCapabilities, ServerInfo, SignatureHelp, SignatureHelpOptions, SignatureInformation,
    SymbolInformation, SymbolKind, TextDocumentSyncCapability, TextDocumentSyncKind,
    TextDocumentSyncOptions, TextDocumentSyncSaveOptions, TextEdit, Uri, WorkspaceEdit,
    WorkspaceSymbolResponse,
};

use crate::position::{LineMap, apply_content_change, path_to_uri, uri_to_path};

/// Launch the `jscheck` Language Server over standard input / standard output.
pub fn run_stdio() -> Result<(), Box<dyn Error + Send + Sync>> {
    let (connection, io_threads) = Connection::stdio();
    run_connection(&connection)?;
    // Drop `connection` before joining so the stdio writer thread observes channel closure and exits.
    drop(connection);
    io_threads.join()?;
    Ok(())
}

/// Run the LSP initialization handshake and main message loop over any `lsp_server::Connection`
/// (stdio in production, in-memory channel in tests).
pub fn run_connection(connection: &Connection) -> Result<(), Box<dyn Error + Send + Sync>> {
    let (init_id, init_params_val) = connection.initialize_start()?;
    let init_params: InitializeParams = serde_json::from_value(init_params_val)?;

    let init_result = serde_json::json!({
        "capabilities": build_server_capabilities(),
        "serverInfo": ServerInfo {
            name: "jscheck".to_string(),
            version: Some(env!("CARGO_PKG_VERSION").to_string()),
        }
    });
    connection.initialize_finish(init_id, init_result)?;

    let root = extract_workspace_root(&init_params);
    let mut server = LspServer::new(root);
    server.main_loop(connection)?;
    Ok(())
}

fn build_server_capabilities() -> ServerCapabilities {
    ServerCapabilities {
        text_document_sync: Some(TextDocumentSyncCapability::Options(
            TextDocumentSyncOptions {
                open_close: Some(true),
                change: Some(TextDocumentSyncKind::INCREMENTAL),
                save: Some(TextDocumentSyncSaveOptions::SaveOptions(SaveOptions {
                    include_text: Some(true),
                })),
                ..TextDocumentSyncOptions::default()
            },
        )),
        hover_provider: Some(HoverProviderCapability::Simple(true)),
        definition_provider: Some(OneOf::Left(true)),
        references_provider: Some(OneOf::Left(true)),
        document_symbol_provider: Some(OneOf::Left(true)),
        workspace_symbol_provider: Some(OneOf::Left(true)),
        inlay_hint_provider: Some(OneOf::Left(true)),
        document_highlight_provider: Some(OneOf::Left(true)),
        folding_range_provider: Some(FoldingRangeProviderCapability::Simple(true)),
        semantic_tokens_provider: Some(SemanticTokensServerCapabilities::SemanticTokensOptions(
            SemanticTokensOptions {
                legend: SemanticTokensLegend {
                    token_types: vec![
                        SemanticTokenType::NAMESPACE,
                        SemanticTokenType::CLASS,
                        SemanticTokenType::INTERFACE,
                        SemanticTokenType::PARAMETER,
                        SemanticTokenType::VARIABLE,
                        SemanticTokenType::PROPERTY,
                        SemanticTokenType::FUNCTION,
                        SemanticTokenType::METHOD,
                    ],
                    token_modifiers: vec![
                        SemanticTokenModifier::DECLARATION,
                        SemanticTokenModifier::READONLY,
                        SemanticTokenModifier::DEFAULT_LIBRARY,
                    ],
                },
                full: Some(SemanticTokensFullOptions::Bool(true)),
                range: None,
                work_done_progress_options: Default::default(),
            },
        )),
        rename_provider: Some(OneOf::Right(RenameOptions {
            prepare_provider: Some(true),
            work_done_progress_options: Default::default(),
        })),
        code_action_provider: Some(CodeActionProviderCapability::Options(CodeActionOptions {
            code_action_kinds: Some(vec![
                CodeActionKind::QUICKFIX,
                CodeActionKind::REFACTOR,
                CodeActionKind::SOURCE_ORGANIZE_IMPORTS,
            ]),
            work_done_progress_options: Default::default(),
            resolve_provider: None,
        })),
        signature_help_provider: Some(SignatureHelpOptions {
            trigger_characters: Some(vec!["(".to_string(), ",".to_string()]),
            retrigger_characters: Some(vec![",".to_string()]),
            work_done_progress_options: Default::default(),
        }),
        completion_provider: Some(CompletionOptions {
            trigger_characters: Some(vec![".".to_string()]),
            ..CompletionOptions::default()
        }),
        ..ServerCapabilities::default()
    }
}

#[allow(deprecated)]
fn extract_workspace_root(params: &InitializeParams) -> PathBuf {
    if let Some(folders) = &params.workspace_folders
        && let Some(first) = folders.first()
        && let Some(path) = uri_to_path(&first.uri)
    {
        return path;
    }
    if let Some(root_uri) = &params.root_uri
        && let Some(path) = uri_to_path(root_uri)
    {
        return path;
    }
    env::current_dir().unwrap_or_else(|_| PathBuf::from("."))
}

struct LspServer {
    workspace: Workspace,
    /// Open documents tracked by normalized path -> client URI + live buffer text.
    open_docs: HashMap<PathBuf, (Uri, String)>,
}

impl LspServer {
    fn new(root: PathBuf) -> Self {
        Self {
            workspace: Workspace::new(root),
            open_docs: HashMap::new(),
        }
    }

    fn main_loop(&mut self, connection: &Connection) -> Result<(), Box<dyn Error + Send + Sync>> {
        for msg in &connection.receiver {
            match msg {
                Message::Request(req) => {
                    if connection.handle_shutdown(&req)? {
                        return Ok(());
                    }
                    let resp = self.handle_request(req);
                    connection.sender.send(Message::Response(resp))?;
                }
                Message::Notification(notif) => {
                    self.handle_notification(notif, connection)?;
                }
                Message::Response(_) => {}
            }
        }
        Ok(())
    }

    fn handle_notification(
        &mut self,
        notif: Notification,
        connection: &Connection,
    ) -> Result<(), Box<dyn Error + Send + Sync>> {
        let notif = match cast_notification::<DidOpenTextDocument>(notif) {
            Ok(params) => {
                let uri = params.text_document.uri;
                let text = params.text_document.text;
                if let Some(raw_path) = uri_to_path(&uri) {
                    let norm = self.workspace.set_overlay(&raw_path, text.clone());
                    self.open_docs.insert(norm.clone(), (uri.clone(), text));
                    self.publish_diagnostics_for(connection, &norm, &uri)?;
                }
                return Ok(());
            }
            Err(ExtractError::MethodMismatch(n)) => n,
            Err(ExtractError::JsonError { .. }) => return Ok(()),
        };

        let notif = match cast_notification::<DidChangeTextDocument>(notif) {
            Ok(params) => {
                let uri = params.text_document.uri;
                if let Some(raw_path) = uri_to_path(&uri) {
                    let norm = self.find_open_path(&raw_path, &uri);
                    let mut text = self
                        .open_docs
                        .get(&norm)
                        .map(|(_, t)| t.clone())
                        .or_else(|| self.workspace.read_file_content(&norm).ok())
                        .unwrap_or_default();
                    for change in &params.content_changes {
                        apply_content_change(&mut text, change);
                    }
                    let invalidated = self.workspace.update_file(&norm, text.clone());
                    let stored_norm = invalidated.first().cloned().unwrap_or(norm);
                    self.open_docs
                        .insert(stored_norm.clone(), (uri.clone(), text));

                    // Re-publish diagnostics for the edited document plus any open reverse
                    // dependents whose cached summary was invalidated!
                    for affected in invalidated {
                        if let Some((dep_uri, _)) = self.open_docs.get(&affected).cloned() {
                            self.publish_diagnostics_for(connection, &affected, &dep_uri)?;
                        }
                    }
                }
                return Ok(());
            }
            Err(ExtractError::MethodMismatch(n)) => n,
            Err(ExtractError::JsonError { .. }) => return Ok(()),
        };

        let notif = match cast_notification::<DidSaveTextDocument>(notif) {
            Ok(params) => {
                let uri = params.text_document.uri;
                if let Some(raw_path) = uri_to_path(&uri) {
                    let norm = self.find_open_path(&raw_path, &uri);
                    if let Some(text) = params.text {
                        let invalidated = self.workspace.update_file(&norm, text.clone());
                        let stored_norm = invalidated.first().cloned().unwrap_or(norm);
                        self.open_docs.insert(stored_norm, (uri, text));
                        for affected in invalidated {
                            if let Some((dep_uri, _)) = self.open_docs.get(&affected).cloned() {
                                self.publish_diagnostics_for(connection, &affected, &dep_uri)?;
                            }
                        }
                    } else {
                        self.publish_diagnostics_for(connection, &norm, &uri)?;
                    }
                }
                return Ok(());
            }
            Err(ExtractError::MethodMismatch(n)) => n,
            Err(ExtractError::JsonError { .. }) => return Ok(()),
        };

        if let Ok(params) = cast_notification::<DidCloseTextDocument>(notif) {
            let uri = params.text_document.uri;
            if let Some(raw_path) = uri_to_path(&uri) {
                let norm = self.find_open_path(&raw_path, &uri);
                self.open_docs.remove(&norm);
                let invalidated = self.workspace.remove_overlay(&norm);
                // Clear diagnostics for the closed document.
                send_publish_diagnostics(connection, uri, Vec::new())?;
                for affected in invalidated {
                    if let Some((dep_uri, _)) = self.open_docs.get(&affected).cloned() {
                        self.publish_diagnostics_for(connection, &affected, &dep_uri)?;
                    }
                }
            }
        }

        Ok(())
    }

    fn handle_request(&mut self, req: Request) -> Response {
        let req = match cast_request::<HoverRequest>(req) {
            Ok((id, params)) => {
                let result = self.on_hover(
                    &params.text_document_position_params.text_document.uri,
                    params.text_document_position_params.position,
                );
                return Response::new_ok(id, result);
            }
            Err(ExtractError::MethodMismatch(r)) => r,
            Err(ExtractError::JsonError { .. }) => {
                return Response::new_err(
                    lsp_server::RequestId::from(0),
                    lsp_server::ErrorCode::InvalidParams as i32,
                    "invalid hover params".to_string(),
                );
            }
        };

        let req = match cast_request::<GotoDefinition>(req) {
            Ok((id, params)) => {
                let result = self.on_goto_definition(
                    &params.text_document_position_params.text_document.uri,
                    params.text_document_position_params.position,
                );
                return Response::new_ok(id, result);
            }
            Err(ExtractError::MethodMismatch(r)) => r,
            Err(ExtractError::JsonError { .. }) => {
                return Response::new_err(
                    lsp_server::RequestId::from(0),
                    lsp_server::ErrorCode::InvalidParams as i32,
                    "invalid definition params".to_string(),
                );
            }
        };

        let req = match cast_request::<References>(req) {
            Ok((id, params)) => {
                let result = self.on_references(
                    &params.text_document_position.text_document.uri,
                    params.text_document_position.position,
                    params.context.include_declaration,
                );
                return Response::new_ok(id, result);
            }
            Err(ExtractError::MethodMismatch(r)) => r,
            Err(ExtractError::JsonError { .. }) => {
                return Response::new_err(
                    lsp_server::RequestId::from(0),
                    lsp_server::ErrorCode::InvalidParams as i32,
                    "invalid references params".to_string(),
                );
            }
        };

        let req = match cast_request::<Completion>(req) {
            Ok((id, params)) => {
                let result = self.on_completion(
                    &params.text_document_position.text_document.uri,
                    params.text_document_position.position,
                );
                return Response::new_ok(id, result);
            }
            Err(ExtractError::MethodMismatch(r)) => r,
            Err(ExtractError::JsonError { .. }) => {
                return Response::new_err(
                    lsp_server::RequestId::from(0),
                    lsp_server::ErrorCode::InvalidParams as i32,
                    "invalid completion params".to_string(),
                );
            }
        };

        let req = match cast_request::<DocumentSymbolRequest>(req) {
            Ok((id, params)) => {
                let result = self.on_document_symbol(&params.text_document.uri);
                return Response::new_ok(id, result);
            }
            Err(ExtractError::MethodMismatch(r)) => r,
            Err(ExtractError::JsonError { .. }) => {
                return Response::new_err(
                    lsp_server::RequestId::from(0),
                    lsp_server::ErrorCode::InvalidParams as i32,
                    "invalid documentSymbol params".to_string(),
                );
            }
        };

        let req = match cast_request::<WorkspaceSymbolRequest>(req) {
            Ok((id, params)) => {
                let result = self.on_workspace_symbol(&params.query);
                return Response::new_ok(id, result);
            }
            Err(ExtractError::MethodMismatch(r)) => r,
            Err(ExtractError::JsonError { .. }) => {
                return Response::new_err(
                    lsp_server::RequestId::from(0),
                    lsp_server::ErrorCode::InvalidParams as i32,
                    "invalid workspace/symbol params".to_string(),
                );
            }
        };

        let req = match cast_request::<InlayHintRequest>(req) {
            Ok((id, params)) => {
                let result = self.on_inlay_hint(&params.text_document.uri, params.range);
                return Response::new_ok(id, result);
            }
            Err(ExtractError::MethodMismatch(r)) => r,
            Err(ExtractError::JsonError { .. }) => {
                return Response::new_err(
                    lsp_server::RequestId::from(0),
                    lsp_server::ErrorCode::InvalidParams as i32,
                    "invalid inlayHint params".to_string(),
                );
            }
        };

        let req = match cast_request::<SignatureHelpRequest>(req) {
            Ok((id, params)) => {
                let result = self.on_signature_help(
                    &params.text_document_position_params.text_document.uri,
                    params.text_document_position_params.position,
                );
                return Response::new_ok(id, result);
            }
            Err(ExtractError::MethodMismatch(r)) => r,
            Err(ExtractError::JsonError { .. }) => {
                return Response::new_err(
                    lsp_server::RequestId::from(0),
                    lsp_server::ErrorCode::InvalidParams as i32,
                    "invalid signatureHelp params".to_string(),
                );
            }
        };

        let req = match cast_request::<DocumentHighlightRequest>(req) {
            Ok((id, params)) => {
                let result = self.on_document_highlight(
                    &params.text_document_position_params.text_document.uri,
                    params.text_document_position_params.position,
                );
                return Response::new_ok(id, result);
            }
            Err(ExtractError::MethodMismatch(r)) => r,
            Err(ExtractError::JsonError { .. }) => {
                return Response::new_err(
                    lsp_server::RequestId::from(0),
                    lsp_server::ErrorCode::InvalidParams as i32,
                    "invalid documentHighlight params".to_string(),
                );
            }
        };

        let req = match cast_request::<PrepareRenameRequest>(req) {
            Ok((id, params)) => {
                let result = self.on_prepare_rename(&params.text_document.uri, params.position);
                return Response::new_ok(id, result);
            }
            Err(ExtractError::MethodMismatch(r)) => r,
            Err(ExtractError::JsonError { .. }) => {
                return Response::new_err(
                    lsp_server::RequestId::from(0),
                    lsp_server::ErrorCode::InvalidParams as i32,
                    "invalid prepareRename params".to_string(),
                );
            }
        };

        let req = match cast_request::<Rename>(req) {
            Ok((id, params)) => {
                match self.on_rename(
                    &params.text_document_position.text_document.uri,
                    params.text_document_position.position,
                    &params.new_name,
                ) {
                    Ok(edit) => return Response::new_ok(id, edit),
                    Err(msg) => {
                        return Response::new_err(
                            id,
                            lsp_server::ErrorCode::InvalidParams as i32,
                            msg,
                        );
                    }
                }
            }
            Err(ExtractError::MethodMismatch(r)) => r,
            Err(ExtractError::JsonError { .. }) => {
                return Response::new_err(
                    lsp_server::RequestId::from(0),
                    lsp_server::ErrorCode::InvalidParams as i32,
                    "invalid rename params".to_string(),
                );
            }
        };

        let req = match cast_request::<CodeActionRequest>(req) {
            Ok((id, params)) => {
                let result = self.on_code_action(
                    &params.text_document.uri,
                    params.range,
                    params.context.only.as_deref(),
                );
                return Response::new_ok(id, result);
            }
            Err(ExtractError::MethodMismatch(r)) => r,
            Err(ExtractError::JsonError { .. }) => {
                return Response::new_err(
                    lsp_server::RequestId::from(0),
                    lsp_server::ErrorCode::InvalidParams as i32,
                    "invalid codeAction params".to_string(),
                );
            }
        };

        let req = match cast_request::<FoldingRangeRequest>(req) {
            Ok((id, params)) => {
                let result = self.on_folding_range(&params.text_document.uri);
                return Response::new_ok(id, result);
            }
            Err(ExtractError::MethodMismatch(r)) => r,
            Err(ExtractError::JsonError { .. }) => {
                return Response::new_err(
                    lsp_server::RequestId::from(0),
                    lsp_server::ErrorCode::InvalidParams as i32,
                    "invalid foldingRange params".to_string(),
                );
            }
        };

        let req = match cast_request::<SemanticTokensFullRequest>(req) {
            Ok((id, params)) => {
                let result = self.on_semantic_tokens_full(&params.text_document.uri);
                return Response::new_ok(id, result);
            }
            Err(ExtractError::MethodMismatch(r)) => r,
            Err(ExtractError::JsonError { .. }) => {
                return Response::new_err(
                    lsp_server::RequestId::from(0),
                    lsp_server::ErrorCode::InvalidParams as i32,
                    "invalid semanticTokens params".to_string(),
                );
            }
        };

        Response::new_err(
            req.id,
            lsp_server::ErrorCode::MethodNotFound as i32,
            format!("unsupported LSP method: {}", req.method),
        )
    }

    fn on_hover(&mut self, uri: &Uri, position: lsp_types::Position) -> Option<Hover> {
        let path = uri_to_path(uri)?;
        let source = self.workspace.read_file_content(&path).ok()?;
        let map = LineMap::new(&source);
        let offset = map.position_to_offset(position);

        let info = self.workspace.hover_info_at(&path, offset)?;
        let range = map.span_to_range(info.span);
        let value = match info.doc {
            Some(doc) => format!("```js\n{}\n```\n\n---\n\n{doc}", info.ty),
            None => format!("```js\n{}\n```", info.ty),
        };
        Some(Hover {
            contents: HoverContents::Markup(MarkupContent {
                kind: MarkupKind::Markdown,
                value,
            }),
            range: Some(range),
        })
    }

    fn on_goto_definition(
        &mut self,
        uri: &Uri,
        position: lsp_types::Position,
    ) -> Option<GotoDefinitionResponse> {
        let path = uri_to_path(uri)?;
        let source = self.workspace.read_file_content(&path).ok()?;
        let map = LineMap::new(&source);
        let offset = map.position_to_offset(position);

        let loc = self.workspace.goto_definition(&path, offset)?;
        let target_uri = self
            .open_docs
            .get(&loc.path)
            .map(|(u, _)| u.clone())
            .or_else(|| path_to_uri(&loc.path))?;
        let target_src = self
            .workspace
            .read_file_content(&loc.path)
            .unwrap_or_default();
        let target_map = LineMap::new(&target_src);
        let range = target_map.span_to_range(loc.span);

        Some(GotoDefinitionResponse::Scalar(Location::new(
            target_uri, range,
        )))
    }

    fn on_references(
        &mut self,
        uri: &Uri,
        position: lsp_types::Position,
        include_declaration: bool,
    ) -> Option<Vec<Location>> {
        let path = uri_to_path(uri)?;
        let source = self.workspace.read_file_content(&path).ok()?;
        let map = LineMap::new(&source);
        let offset = map.position_to_offset(position);

        let refs = self
            .workspace
            .find_references(&path, offset, include_declaration);
        let mut out = Vec::with_capacity(refs.len());
        for loc in refs {
            let Some(ref_uri) = self
                .open_docs
                .get(&loc.path)
                .map(|(u, _)| u.clone())
                .or_else(|| path_to_uri(&loc.path))
            else {
                continue;
            };
            let ref_src = self
                .workspace
                .read_file_content(&loc.path)
                .unwrap_or_default();
            let ref_map = LineMap::new(&ref_src);
            out.push(Location::new(ref_uri, ref_map.span_to_range(loc.span)));
        }
        Some(out)
    }

    fn on_completion(
        &mut self,
        uri: &Uri,
        position: lsp_types::Position,
    ) -> Option<CompletionResponse> {
        let path = uri_to_path(uri)?;
        let source = self.workspace.read_file_content(&path).ok()?;
        let map = LineMap::new(&source);
        let offset = map.position_to_offset(position);

        let entries = self.workspace.completions_at(&path, offset);
        let items: Vec<CompletionItem> = entries
            .into_iter()
            .map(|entry| {
                let additional_text_edits = if entry.additional_edits.is_empty() {
                    None
                } else {
                    Some(
                        entry
                            .additional_edits
                            .into_iter()
                            .map(|e| TextEdit {
                                range: map.span_to_range(e.span),
                                new_text: e.new_text,
                            })
                            .collect(),
                    )
                };
                CompletionItem {
                    label: entry.label,
                    kind: Some(match entry.kind {
                        CompletionKind::Function => CompletionItemKind::FUNCTION,
                        CompletionKind::Class => CompletionItemKind::CLASS,
                        CompletionKind::Method => CompletionItemKind::METHOD,
                        CompletionKind::Property => CompletionItemKind::PROPERTY,
                        CompletionKind::Variable => CompletionItemKind::VARIABLE,
                    }),
                    detail: Some(entry.detail),
                    documentation: entry.doc.map(|doc| {
                        lsp_types::Documentation::MarkupContent(MarkupContent {
                            kind: MarkupKind::Markdown,
                            value: doc,
                        })
                    }),
                    additional_text_edits,
                    ..CompletionItem::default()
                }
            })
            .collect();

        Some(CompletionResponse::Array(items))
    }

    fn on_document_symbol(&mut self, uri: &Uri) -> Option<DocumentSymbolResponse> {
        let path = uri_to_path(uri)?;
        let source = self.workspace.read_file_content(&path).ok()?;
        let map = LineMap::new(&source);
        let syms = self.workspace.document_symbols(&path);
        let converted: Vec<DocumentSymbol> = syms
            .into_iter()
            .map(|s| convert_document_symbol(s, &map))
            .collect();
        Some(DocumentSymbolResponse::Nested(converted))
    }

    #[allow(deprecated)]
    fn on_workspace_symbol(&mut self, query: &str) -> Option<WorkspaceSymbolResponse> {
        let entries = self.workspace.workspace_symbols(query);
        let mut out = Vec::with_capacity(entries.len());
        for entry in entries {
            let Some(uri) = self
                .open_docs
                .get(&entry.path)
                .map(|(u, _)| u.clone())
                .or_else(|| path_to_uri(&entry.path))
            else {
                continue;
            };
            let src = self
                .workspace
                .read_file_content(&entry.path)
                .unwrap_or_default();
            let map = LineMap::new(&src);
            out.push(SymbolInformation {
                name: entry.name,
                kind: outline_to_symbol_kind(entry.kind),
                tags: None,
                deprecated: None,
                location: Location::new(uri, map.span_to_range(entry.span)),
                container_name: entry.container_name,
            });
        }
        Some(WorkspaceSymbolResponse::Flat(out))
    }

    fn on_inlay_hint(&mut self, uri: &Uri, range: lsp_types::Range) -> Option<Vec<InlayHint>> {
        let path = uri_to_path(uri)?;
        let source = self.workspace.read_file_content(&path).ok()?;
        let map = LineMap::new(&source);
        let start = map.position_to_offset(range.start);
        let end = map.position_to_offset(range.end);
        let hints = self.workspace.inlay_hints(&path, start, end);
        let out: Vec<InlayHint> = hints
            .into_iter()
            .map(|h| InlayHint {
                position: map.offset_to_position(h.offset),
                label: InlayHintLabel::String(h.label),
                kind: Some(match h.kind {
                    InlayHintKindInfo::Type => InlayHintKind::TYPE,
                    InlayHintKindInfo::Parameter => InlayHintKind::PARAMETER,
                }),
                text_edits: None,
                tooltip: None,
                padding_left: Some(false),
                padding_right: Some(false),
                data: None,
            })
            .collect();
        Some(out)
    }

    fn on_signature_help(
        &mut self,
        uri: &Uri,
        position: lsp_types::Position,
    ) -> Option<SignatureHelp> {
        let path = uri_to_path(uri)?;
        let source = self.workspace.read_file_content(&path).ok()?;
        let map = LineMap::new(&source);
        let offset = map.position_to_offset(position);
        let info = self.workspace.signature_help_at(&path, offset)?;

        let params: Vec<ParameterInformation> = info
            .parameters
            .into_iter()
            .map(|p| ParameterInformation {
                label: ParameterLabel::Simple(p),
                documentation: None,
            })
            .collect();

        Some(SignatureHelp {
            signatures: vec![SignatureInformation {
                label: info.label,
                documentation: info.doc.map(|d| {
                    Documentation::MarkupContent(MarkupContent {
                        kind: MarkupKind::Markdown,
                        value: d,
                    })
                }),
                parameters: Some(params),
                active_parameter: Some(info.active_parameter),
            }],
            active_signature: Some(0),
            active_parameter: Some(info.active_parameter),
        })
    }

    fn on_document_highlight(
        &mut self,
        uri: &Uri,
        position: lsp_types::Position,
    ) -> Option<Vec<DocumentHighlight>> {
        let path = uri_to_path(uri)?;
        let source = self.workspace.read_file_content(&path).ok()?;
        let map = LineMap::new(&source);
        let offset = map.position_to_offset(position);
        let entries = self.workspace.document_highlights_at(&path, offset);
        Some(
            entries
                .into_iter()
                .map(|h| DocumentHighlight {
                    range: map.span_to_range(h.span),
                    kind: Some(match h.kind {
                        HighlightKind::Read => DocumentHighlightKind::READ,
                        HighlightKind::Write => DocumentHighlightKind::WRITE,
                    }),
                })
                .collect(),
        )
    }

    fn on_prepare_rename(
        &mut self,
        uri: &Uri,
        position: lsp_types::Position,
    ) -> Option<PrepareRenameResponse> {
        let path = uri_to_path(uri)?;
        let source = self.workspace.read_file_content(&path).ok()?;
        let map = LineMap::new(&source);
        let offset = map.position_to_offset(position);
        let (span, placeholder) = self.workspace.prepare_rename(&path, offset)?;
        Some(PrepareRenameResponse::RangeWithPlaceholder {
            range: map.span_to_range(span),
            placeholder,
        })
    }

    fn on_rename(
        &mut self,
        uri: &Uri,
        position: lsp_types::Position,
        new_name: &str,
    ) -> Result<WorkspaceEdit, String> {
        let path = uri_to_path(uri).ok_or_else(|| "invalid document URI".to_string())?;
        let source = self
            .workspace
            .read_file_content(&path)
            .map_err(|e| e.to_string())?;
        let map = LineMap::new(&source);
        let offset = map.position_to_offset(position);
        let edits_by_file = self.workspace.rename_symbol(&path, offset, new_name)?;

        #[allow(clippy::mutable_key_type)]
        let mut changes: HashMap<Uri, Vec<TextEdit>> = HashMap::new();
        for (file_path, edits) in edits_by_file {
            let Some(file_uri) = self
                .open_docs
                .get(&file_path)
                .map(|(u, _)| u.clone())
                .or_else(|| path_to_uri(&file_path))
            else {
                continue;
            };
            let file_src = self
                .workspace
                .read_file_content(&file_path)
                .unwrap_or_default();
            let file_map = LineMap::new(&file_src);
            let lsp_edits: Vec<TextEdit> = edits
                .into_iter()
                .map(|e| TextEdit {
                    range: file_map.span_to_range(e.span),
                    new_text: e.new_text,
                })
                .collect();
            changes.insert(file_uri, lsp_edits);
        }

        Ok(WorkspaceEdit {
            changes: Some(changes),
            document_changes: None,
            change_annotations: None,
        })
    }

    fn on_code_action(
        &mut self,
        uri: &Uri,
        range: lsp_types::Range,
        only: Option<&[CodeActionKind]>,
    ) -> Option<CodeActionResponse> {
        let path = uri_to_path(uri)?;
        let source = self.workspace.read_file_content(&path).ok()?;
        let map = LineMap::new(&source);
        let start = map.position_to_offset(range.start);
        let end = map.position_to_offset(range.end);
        let actions = self.workspace.code_actions(&path, start, end);

        let mut out = Vec::new();
        for action in actions {
            let lsp_kind = match action.kind {
                CodeActionKindInfo::QuickFix => CodeActionKind::QUICKFIX,
                CodeActionKindInfo::Refactor => CodeActionKind::REFACTOR,
                CodeActionKindInfo::SourceOrganizeImports => {
                    CodeActionKind::SOURCE_ORGANIZE_IMPORTS
                }
            };
            if let Some(allowed) = only {
                let kind_str = lsp_kind.as_str();
                let matches = allowed.iter().any(|k| {
                    let a = k.as_str();
                    kind_str == a || kind_str.starts_with(&format!("{a}."))
                });
                if !matches {
                    continue;
                }
            }
            let lsp_edits: Vec<TextEdit> = action
                .edits
                .into_iter()
                .map(|e| TextEdit {
                    range: map.span_to_range(e.span),
                    new_text: e.new_text,
                })
                .collect();
            #[allow(clippy::mutable_key_type)]
            let mut changes: HashMap<Uri, Vec<TextEdit>> = HashMap::new();
            changes.insert(uri.clone(), lsp_edits);
            out.push(CodeActionOrCommand::CodeAction(CodeAction {
                title: action.title,
                kind: Some(lsp_kind),
                is_preferred: Some(action.is_preferred),
                edit: Some(WorkspaceEdit {
                    changes: Some(changes),
                    document_changes: None,
                    change_annotations: None,
                }),
                ..CodeAction::default()
            }));
        }
        Some(out)
    }

    fn on_folding_range(&self, uri: &Uri) -> Option<Vec<FoldingRange>> {
        let path = uri_to_path(uri)?;
        let source = self.workspace.read_file_content(&path).ok()?;
        let map = LineMap::new(&source);
        let ranges = self.workspace.folding_ranges(&path);
        let mut out = Vec::with_capacity(ranges.len());
        for r in ranges {
            let start = map.offset_to_position(r.start_offset);
            let end = map.offset_to_position(r.end_offset);
            if end.line <= start.line {
                continue;
            }
            out.push(FoldingRange {
                start_line: start.line,
                start_character: Some(start.character),
                end_line: end.line,
                end_character: Some(end.character),
                kind: Some(match r.kind {
                    FoldingRangeKindInfo::Comment => FoldingRangeKind::Comment,
                    FoldingRangeKindInfo::Imports => FoldingRangeKind::Imports,
                    FoldingRangeKindInfo::Region => FoldingRangeKind::Region,
                }),
                collapsed_text: None,
            });
        }
        Some(out)
    }

    fn on_semantic_tokens_full(&mut self, uri: &Uri) -> Option<SemanticTokensResult> {
        let path = uri_to_path(uri)?;
        let source = self.workspace.read_file_content(&path).ok()?;
        let map = LineMap::new(&source);
        let tokens = self.workspace.semantic_tokens(&path);
        let mut data = Vec::with_capacity(tokens.len());
        let mut prev_line = 0u32;
        let mut prev_col = 0u32;
        for tok in tokens {
            let range = map.span_to_range(tok.span);
            if range.start.line != range.end.line {
                continue;
            }
            let len = range.end.character.saturating_sub(range.start.character);
            if len == 0 {
                continue;
            }
            let delta_line = range.start.line.saturating_sub(prev_line);
            let delta_start = if delta_line == 0 {
                range.start.character.saturating_sub(prev_col)
            } else {
                range.start.character
            };
            data.push(SemanticToken {
                delta_line,
                delta_start,
                length: len,
                token_type: tok.kind as u32,
                token_modifiers_bitset: tok.modifiers,
            });
            prev_line = range.start.line;
            prev_col = range.start.character;
        }
        Some(SemanticTokensResult::Tokens(SemanticTokens {
            result_id: None,
            data,
        }))
    }

    fn publish_diagnostics_for(
        &mut self,
        connection: &Connection,
        path: &Path,
        uri: &Uri,
    ) -> Result<(), Box<dyn Error + Send + Sync>> {
        let source = self.workspace.read_file_content(path).unwrap_or_default();
        let map = LineMap::new(&source);
        let diagnostics = match self.workspace.analyze_file(path) {
            Ok(res) => res
                .diagnostics
                .iter()
                .map(|d| convert_diagnostic(d, &map, uri))
                .collect(),
            Err(_) => Vec::new(),
        };
        send_publish_diagnostics(connection, uri.clone(), diagnostics)
    }

    fn find_open_path(&self, raw_path: &Path, uri: &Uri) -> PathBuf {
        for (p, (open_uri, _)) in &self.open_docs {
            if open_uri == uri {
                return p.clone();
            }
        }
        raw_path.to_path_buf()
    }
}

#[allow(deprecated)]
fn convert_document_symbol(sym: DocumentSymbolInfo, map: &LineMap<'_>) -> DocumentSymbol {
    let children = if sym.children.is_empty() {
        None
    } else {
        Some(
            sym.children
                .into_iter()
                .map(|c| convert_document_symbol(c, map))
                .collect(),
        )
    };
    DocumentSymbol {
        name: sym.name,
        detail: sym.detail,
        kind: outline_to_symbol_kind(sym.kind),
        tags: None,
        deprecated: None,
        range: map.span_to_range(sym.span),
        selection_range: map.span_to_range(sym.selection_span),
        children,
    }
}

fn outline_to_symbol_kind(kind: OutlineKind) -> SymbolKind {
    match kind {
        OutlineKind::Function => SymbolKind::FUNCTION,
        OutlineKind::Class => SymbolKind::CLASS,
        OutlineKind::Method => SymbolKind::METHOD,
        OutlineKind::Property => SymbolKind::PROPERTY,
        OutlineKind::Variable => SymbolKind::VARIABLE,
        OutlineKind::Constant => SymbolKind::CONSTANT,
        OutlineKind::Interface => SymbolKind::INTERFACE,
        OutlineKind::Namespace => SymbolKind::NAMESPACE,
    }
}

fn convert_diagnostic(diag: &CoreDiagnostic, map: &LineMap<'_>, uri: &Uri) -> Diagnostic {
    let related_information = if diag.labels.is_empty() {
        None
    } else {
        Some(
            diag.labels
                .iter()
                .map(|lbl| DiagnosticRelatedInformation {
                    location: Location::new(uri.clone(), map.span_to_range(lbl.span)),
                    message: lbl.message.clone(),
                })
                .collect(),
        )
    };

    Diagnostic {
        range: map.span_to_range(diag.span),
        severity: Some(match diag.severity {
            Severity::Error => DiagnosticSeverity::ERROR,
            Severity::Warning => DiagnosticSeverity::WARNING,
        }),
        source: Some("jscheck".to_string()),
        message: diag.message.clone(),
        related_information,
        ..Diagnostic::default()
    }
}

fn send_publish_diagnostics(
    connection: &Connection,
    uri: Uri,
    diagnostics: Vec<Diagnostic>,
) -> Result<(), Box<dyn Error + Send + Sync>> {
    let params = PublishDiagnosticsParams {
        uri,
        diagnostics,
        version: None,
    };
    let notif = Notification::new(
        PublishDiagnostics::METHOD.to_string(),
        serde_json::to_value(params)?,
    );
    connection.sender.send(Message::Notification(notif))?;
    Ok(())
}

fn cast_request<R: LspRequest>(
    req: Request,
) -> Result<(lsp_server::RequestId, R::Params), ExtractError<Request>> {
    req.extract(R::METHOD)
}

fn cast_notification<N: LspNotification>(
    notif: Notification,
) -> Result<N::Params, ExtractError<Notification>> {
    notif.extract(N::METHOD)
}

#[cfg(test)]
mod tests {
    use super::*;
    use lsp_types::notification::Initialized;
    use lsp_types::request::{Initialize, Shutdown};
    use lsp_types::{
        CompletionParams, DidChangeTextDocumentParams, DidOpenTextDocumentParams,
        GotoDefinitionParams, HoverParams, InitializedParams, Position, ReferenceContext,
        ReferenceParams, TextDocumentContentChangeEvent, TextDocumentIdentifier, TextDocumentItem,
        TextDocumentPositionParams, VersionedTextDocumentIdentifier, WorkspaceFolder,
    };
    use std::str::FromStr;
    use std::thread;

    fn send_req<R: LspRequest>(
        client: &Connection,
        id: i32,
        params: R::Params,
    ) -> serde_json::Value {
        let req = Request::new(
            lsp_server::RequestId::from(id),
            R::METHOD.to_string(),
            serde_json::to_value(params).unwrap(),
        );
        client.sender.send(Message::Request(req)).unwrap();
        loop {
            match client.receiver.recv().unwrap() {
                Message::Response(resp) if resp.id == lsp_server::RequestId::from(id) => {
                    return resp.response_result.expect("unexpected LSP error response");
                }
                Message::Notification(_) => continue,
                other => panic!("unexpected LSP message: {other:?}"),
            }
        }
    }

    fn send_notif<N: LspNotification>(client: &Connection, params: N::Params) {
        let notif = Notification::new(N::METHOD.to_string(), serde_json::to_value(params).unwrap());
        client.sender.send(Message::Notification(notif)).unwrap();
    }

    fn recv_diagnostics(client: &Connection) -> PublishDiagnosticsParams {
        match client.receiver.recv().unwrap() {
            Message::Notification(n) if n.method == PublishDiagnostics::METHOD => {
                serde_json::from_value(n.params).unwrap()
            }
            other => panic!("expected publishDiagnostics, got: {other:?}"),
        }
    }

    #[test]
    fn end_to_end_lsp_session_serves_js_and_html_hover_diagnostics_definition_refs_and_completion()
    {
        let (server_conn, client_conn) = Connection::memory();
        let server_thread = thread::spawn(move || {
            run_connection(&server_conn).expect("LSP server exited with error");
        });

        // 1. Initialize handshake
        let root_uri = Uri::from_str("file:///lsp-workspace").unwrap();
        let init_params = InitializeParams {
            workspace_folders: Some(vec![WorkspaceFolder {
                uri: root_uri,
                name: "lsp-workspace".to_string(),
            }]),
            ..InitializeParams::default()
        };
        let init_res = send_req::<Initialize>(&client_conn, 1, init_params);
        assert_eq!(init_res["serverInfo"]["name"], "jscheck");
        assert_eq!(init_res["capabilities"]["hoverProvider"], true);
        send_notif::<Initialized>(&client_conn, InitializedParams {});

        // 2. Open `utils.js` (clean, polymorphic)
        let utils_uri = Uri::from_str("file:///lsp-workspace/utils.js").unwrap();
        let utils_src = "export function wrap(x) {\n  return [x];\n}\nexport function getPort() {\n  return 8080;\n}\n";
        send_notif::<DidOpenTextDocument>(
            &client_conn,
            DidOpenTextDocumentParams {
                text_document: TextDocumentItem {
                    uri: utils_uri.clone(),
                    language_id: "javascript".to_string(),
                    version: 1,
                    text: utils_src.to_string(),
                },
            },
        );
        let utils_diags = recv_diagnostics(&client_conn);
        assert!(utils_diags.diagnostics.is_empty());

        // 3. Open `main.js` importing from `./utils.js` with a guaranteed crash + provenance!
        let main_uri = Uri::from_str("file:///lsp-workspace/main.js").unwrap();
        let main_src = "import { wrap, getPort } from \"./utils.js\";\nconst list = wrap(\"hi\");\nconst port = getPort();\nport();\n";
        send_notif::<DidOpenTextDocument>(
            &client_conn,
            DidOpenTextDocumentParams {
                text_document: TextDocumentItem {
                    uri: main_uri.clone(),
                    language_id: "javascript".to_string(),
                    version: 1,
                    text: main_src.to_string(),
                },
            },
        );
        let main_diags = recv_diagnostics(&client_conn);
        assert_eq!(main_diags.diagnostics.len(), 1);
        assert!(
            main_diags.diagnostics[0]
                .message
                .contains("cannot call value of type `number`")
        );
        assert_eq!(main_diags.diagnostics[0].range.start.line, 3);

        // 4. Hover on `list` in `main.js` -> ```js\nstring[]\n```
        let hover_val = send_req::<HoverRequest>(
            &client_conn,
            2,
            HoverParams {
                text_document_position_params: TextDocumentPositionParams {
                    text_document: TextDocumentIdentifier {
                        uri: main_uri.clone(),
                    },
                    position: Position::new(1, 7),
                },
                work_done_progress_params: Default::default(),
            },
        );
        let hover: Hover = serde_json::from_value(hover_val).unwrap();
        let HoverContents::Markup(markup) = hover.contents else {
            panic!("expected markdown hover");
        };
        assert_eq!(markup.value, "```js\nstring[]\n```");

        // 5. Go-to-definition on `wrap` call in `main.js` -> jumps to `utils.js` line 0!
        let def_val = send_req::<GotoDefinition>(
            &client_conn,
            3,
            GotoDefinitionParams {
                text_document_position_params: TextDocumentPositionParams {
                    text_document: TextDocumentIdentifier {
                        uri: main_uri.clone(),
                    },
                    position: Position::new(1, 14),
                },
                work_done_progress_params: Default::default(),
                partial_result_params: Default::default(),
            },
        );
        let GotoDefinitionResponse::Scalar(def_loc) = serde_json::from_value(def_val).unwrap()
        else {
            panic!("expected scalar location");
        };
        assert_eq!(def_loc.uri, utils_uri);
        assert_eq!(def_loc.range.start.line, 0);

        // 6. Find references on `wrap` in `utils.js` -> finds declaration + `main.js` call!
        let refs_val = send_req::<References>(
            &client_conn,
            4,
            ReferenceParams {
                text_document_position: TextDocumentPositionParams {
                    text_document: TextDocumentIdentifier {
                        uri: utils_uri.clone(),
                    },
                    position: Position::new(0, 17),
                },
                context: ReferenceContext {
                    include_declaration: true,
                },
                work_done_progress_params: Default::default(),
                partial_result_params: Default::default(),
            },
        );
        let refs: Vec<Location> = serde_json::from_value(refs_val).unwrap();
        assert!(refs.iter().any(|l| l.uri == utils_uri));
        assert!(
            refs.iter()
                .any(|l| l.uri == main_uri && l.range.start.line == 1)
        );

        // 7. Open `index.html` with `<script src="./utils.js">` and test hover + completion!
        let html_uri = Uri::from_str("file:///lsp-workspace/index.html").unwrap();
        let html_src = "<!doctype html>\n<html>\n<body>\n  <script src=\"./utils.js\"></script>\n  <script>\n    const items = wrap(42);\n    document.\n  </script>\n</body>\n</html>\n";
        send_notif::<DidOpenTextDocument>(
            &client_conn,
            DidOpenTextDocumentParams {
                text_document: TextDocumentItem {
                    uri: html_uri.clone(),
                    language_id: "html".to_string(),
                    version: 1,
                    text: html_src.to_string(),
                },
            },
        );
        let _html_diags = recv_diagnostics(&client_conn);

        // Trigger dot completion right after `document.` on line 6, col 13!
        let comp_val = send_req::<Completion>(
            &client_conn,
            5,
            CompletionParams {
                text_document_position: TextDocumentPositionParams {
                    text_document: TextDocumentIdentifier {
                        uri: html_uri.clone(),
                    },
                    position: Position::new(6, 13),
                },
                context: None,
                work_done_progress_params: Default::default(),
                partial_result_params: Default::default(),
            },
        );
        let CompletionResponse::Array(items) = serde_json::from_value(comp_val).unwrap() else {
            panic!("expected completion array");
        };
        assert!(
            items.iter().any(|it| it.label == "querySelector"),
            "expected DOM `querySelector` completion in HTML <script>, got: {items:?}"
        );

        // 8. Incremental edit fixing `main.js` clears the diagnostic live!
        send_notif::<DidChangeTextDocument>(
            &client_conn,
            DidChangeTextDocumentParams {
                text_document: VersionedTextDocumentIdentifier {
                    uri: main_uri.clone(),
                    version: 2,
                },
                content_changes: vec![TextDocumentContentChangeEvent {
                    range: Some(lsp_types::Range::new(
                        Position::new(3, 0),
                        Position::new(3, 7),
                    )),
                    range_length: None,
                    text: "const ok = port + 1;".to_string(),
                }],
            },
        );
        let fixed_diags = recv_diagnostics(&client_conn);
        assert!(
            fixed_diags.diagnostics.is_empty(),
            "expected 0 diagnostics after fix, got: {:?}",
            fixed_diags.diagnostics
        );

        // 9. Clean LSP shutdown + exit
        let _ = send_req::<Shutdown>(&client_conn, 6, ());
        send_notif::<lsp_types::notification::Exit>(&client_conn, ());
        server_thread.join().unwrap();
    }

    #[test]
    fn end_to_end_lsp_session_serves_gopls_quality_of_life_providers() {
        let (server_conn, client_conn) = Connection::memory();
        let server_thread = thread::spawn(move || {
            run_connection(&server_conn).expect("LSP server exited with error");
        });

        let root_uri = Uri::from_str("file:///qol-workspace").unwrap();
        let init_res = send_req::<Initialize>(
            &client_conn,
            1,
            InitializeParams {
                workspace_folders: Some(vec![WorkspaceFolder {
                    uri: root_uri,
                    name: "qol-workspace".to_string(),
                }]),
                ..InitializeParams::default()
            },
        );
        assert_eq!(init_res["capabilities"]["documentSymbolProvider"], true);
        assert_eq!(init_res["capabilities"]["workspaceSymbolProvider"], true);
        assert_eq!(init_res["capabilities"]["inlayHintProvider"], true);
        assert_eq!(init_res["capabilities"]["documentHighlightProvider"], true);
        assert_eq!(init_res["capabilities"]["foldingRangeProvider"], true);
        assert!(init_res["capabilities"]["codeActionProvider"].is_object());
        assert!(init_res["capabilities"]["semanticTokensProvider"].is_object());
        send_notif::<Initialized>(&client_conn, InitializedParams {});

        // Open `math.js`
        let math_uri = Uri::from_str("file:///qol-workspace/math.js").unwrap();
        let math_src = "/** Adds two numbers. */\nexport function add(a, b) {\n  return a + b;\n}\nexport function unusedFn() {\n  return 0;\n}\n";
        send_notif::<DidOpenTextDocument>(
            &client_conn,
            DidOpenTextDocumentParams {
                text_document: TextDocumentItem {
                    uri: math_uri.clone(),
                    language_id: "javascript".to_string(),
                    version: 1,
                    text: math_src.to_string(),
                },
            },
        );
        let _ = recv_diagnostics(&client_conn);

        // Open `app.js`
        let app_uri = Uri::from_str("file:///qol-workspace/app.js").unwrap();
        let app_src = "import { unusedFn, add } from \"./math.js\";\nlet total = add(1, 2);\ntotal = add(total, 3);\nconst empty = null;\nconst oops = empty.prop;\nfunction makeLabel(x) {\n  return \"v=\" + x;\n}\n";
        send_notif::<DidOpenTextDocument>(
            &client_conn,
            DidOpenTextDocumentParams {
                text_document: TextDocumentItem {
                    uri: app_uri.clone(),
                    language_id: "javascript".to_string(),
                    version: 1,
                    text: app_src.to_string(),
                },
            },
        );
        let _ = recv_diagnostics(&client_conn);

        // 1. documentSymbol
        let doc_syms_val = send_req::<DocumentSymbolRequest>(
            &client_conn,
            2,
            lsp_types::DocumentSymbolParams {
                text_document: TextDocumentIdentifier {
                    uri: app_uri.clone(),
                },
                work_done_progress_params: Default::default(),
                partial_result_params: Default::default(),
            },
        );
        let DocumentSymbolResponse::Nested(doc_syms) =
            serde_json::from_value(doc_syms_val).unwrap()
        else {
            panic!("expected nested document symbols");
        };
        assert!(doc_syms.iter().any(|s| s.name == "makeLabel"));

        // 2. workspace/symbol
        let ws_syms_val = send_req::<WorkspaceSymbolRequest>(
            &client_conn,
            3,
            lsp_types::WorkspaceSymbolParams {
                query: "makeL".to_string(),
                work_done_progress_params: Default::default(),
                partial_result_params: Default::default(),
            },
        );
        let WorkspaceSymbolResponse::Flat(ws_syms) = serde_json::from_value(ws_syms_val).unwrap()
        else {
            panic!("expected flat workspace symbols");
        };
        assert!(ws_syms.iter().any(|s| s.name == "makeLabel"));

        // 3. inlayHint
        let hints_val = send_req::<InlayHintRequest>(
            &client_conn,
            4,
            lsp_types::InlayHintParams {
                text_document: TextDocumentIdentifier {
                    uri: app_uri.clone(),
                },
                range: lsp_types::Range::new(Position::new(0, 0), Position::new(8, 0)),
                work_done_progress_params: Default::default(),
            },
        );
        let hints: Vec<InlayHint> = serde_json::from_value(hints_val).unwrap();
        assert!(
            hints
                .iter()
                .any(|h| matches!(&h.label, InlayHintLabel::String(s) if s == ": number")),
            "expected `: number` inlay hint on `total`, got: {hints:?}"
        );

        // 4. signatureHelp inside `add(total, 3)` at col 19 (2nd arg)
        let sig_val = send_req::<SignatureHelpRequest>(
            &client_conn,
            5,
            lsp_types::SignatureHelpParams {
                text_document_position_params: TextDocumentPositionParams {
                    text_document: TextDocumentIdentifier {
                        uri: app_uri.clone(),
                    },
                    position: Position::new(2, 19),
                },
                context: None,
                work_done_progress_params: Default::default(),
            },
        );
        let sig: SignatureHelp = serde_json::from_value(sig_val).unwrap();
        assert_eq!(sig.active_parameter, Some(1));
        assert!(sig.signatures[0].label.contains("a:"));

        // 5. documentHighlight on `total` (read + write)
        let hl_val = send_req::<DocumentHighlightRequest>(
            &client_conn,
            6,
            lsp_types::DocumentHighlightParams {
                text_document_position_params: TextDocumentPositionParams {
                    text_document: TextDocumentIdentifier {
                        uri: app_uri.clone(),
                    },
                    position: Position::new(1, 5),
                },
                work_done_progress_params: Default::default(),
                partial_result_params: Default::default(),
            },
        );
        let highlights: Vec<DocumentHighlight> = serde_json::from_value(hl_val).unwrap();
        assert_eq!(highlights.len(), 3);
        assert!(
            highlights
                .iter()
                .any(|h| h.kind == Some(DocumentHighlightKind::WRITE))
        );
        assert!(
            highlights
                .iter()
                .any(|h| h.kind == Some(DocumentHighlightKind::READ))
        );

        // 6. prepareRename & cross-file rename on `add`
        let prep_val = send_req::<PrepareRenameRequest>(
            &client_conn,
            7,
            TextDocumentPositionParams {
                text_document: TextDocumentIdentifier {
                    uri: app_uri.clone(),
                },
                position: Position::new(1, 13),
            },
        );
        let PrepareRenameResponse::RangeWithPlaceholder { placeholder, .. } =
            serde_json::from_value(prep_val).unwrap()
        else {
            panic!("expected RangeWithPlaceholder");
        };
        assert_eq!(placeholder, "add");

        let ren_val = send_req::<Rename>(
            &client_conn,
            8,
            lsp_types::RenameParams {
                text_document_position: TextDocumentPositionParams {
                    text_document: TextDocumentIdentifier {
                        uri: app_uri.clone(),
                    },
                    position: Position::new(1, 13),
                },
                new_name: "sum".to_string(),
                work_done_progress_params: Default::default(),
            },
        );
        let edit: WorkspaceEdit = serde_json::from_value(ren_val).unwrap();
        #[allow(clippy::mutable_key_type)]
        let changes = edit.changes.expect("expected workspace changes");
        assert!(changes.contains_key(&math_uri));
        assert!(changes.contains_key(&app_uri));

        // 7. codeAction: optional chaining `?.` on line 4 (`empty.prop`) + organize imports
        let ca_val = send_req::<CodeActionRequest>(
            &client_conn,
            9,
            lsp_types::CodeActionParams {
                text_document: TextDocumentIdentifier {
                    uri: app_uri.clone(),
                },
                range: lsp_types::Range::new(Position::new(4, 13), Position::new(4, 23)),
                context: lsp_types::CodeActionContext {
                    diagnostics: Vec::new(),
                    only: None,
                    trigger_kind: None,
                },
                work_done_progress_params: Default::default(),
                partial_result_params: Default::default(),
            },
        );
        let actions: CodeActionResponse = serde_json::from_value(ca_val).unwrap();
        assert!(
            actions.iter().any(|a| matches!(
                a,
                CodeActionOrCommand::CodeAction(ca) if ca.title.contains("optional chaining")
            )),
            "expected optional chaining code action, got: {actions:?}"
        );
        assert!(
            actions.iter().any(|a| matches!(
                a,
                CodeActionOrCommand::CodeAction(ca)
                    if ca.kind == Some(CodeActionKind::SOURCE_ORGANIZE_IMPORTS)
            )),
            "expected organizeImports code action, got: {actions:?}"
        );

        // 8. foldingRange
        let fold_val = send_req::<FoldingRangeRequest>(
            &client_conn,
            10,
            lsp_types::FoldingRangeParams {
                text_document: TextDocumentIdentifier {
                    uri: app_uri.clone(),
                },
                work_done_progress_params: Default::default(),
                partial_result_params: Default::default(),
            },
        );
        let folds: Vec<FoldingRange> = serde_json::from_value(fold_val).unwrap();
        assert!(!folds.is_empty(), "expected folding ranges for app.js");

        // 9. semanticTokens/full
        let sem_val = send_req::<SemanticTokensFullRequest>(
            &client_conn,
            11,
            lsp_types::SemanticTokensParams {
                text_document: TextDocumentIdentifier {
                    uri: app_uri.clone(),
                },
                work_done_progress_params: Default::default(),
                partial_result_params: Default::default(),
            },
        );
        let SemanticTokensResult::Tokens(sem_tokens) = serde_json::from_value(sem_val).unwrap()
        else {
            panic!("expected full semantic tokens");
        };
        assert!(
            !sem_tokens.data.is_empty(),
            "expected non-empty semantic tokens for app.js"
        );

        // Clean shutdown
        let _ = send_req::<Shutdown>(&client_conn, 12, ());
        send_notif::<lsp_types::notification::Exit>(&client_conn, ());
        server_thread.join().unwrap();
    }
}
