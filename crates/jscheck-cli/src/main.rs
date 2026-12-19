use std::process::ExitCode;

fn main() -> ExitCode {
    println!("jscheck v{}", env!("CARGO_PKG_VERSION"));
    ExitCode::SUCCESS
}
