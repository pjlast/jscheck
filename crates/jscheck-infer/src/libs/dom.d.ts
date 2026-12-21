// Built-in browser DOM & Web Platform API declarations for `jscheck`.
// Parsed once per process via `jscheck_infer::dts::analyze_dts_source` and cached in `OnceLock`.

interface Event {
    readonly type: string;
    readonly target: HTMLElement | null;
    readonly currentTarget: HTMLElement | null;
    readonly bubbles: boolean;
    readonly cancelable: boolean;
    readonly defaultPrevented: boolean;
    readonly timeStamp: number;
    readonly key: string;
    readonly code: string;
    readonly clientX: number;
    readonly clientY: number;
    readonly pageX: number;
    readonly pageY: number;
    readonly button: number;
    readonly buttons: number;
    readonly ctrlKey: boolean;
    readonly shiftKey: boolean;
    readonly altKey: boolean;
    readonly metaKey: boolean;
    readonly deltaX: number;
    readonly deltaY: number;
    readonly detail: any;
    preventDefault(): void;
    stopPropagation(): void;
    stopImmediatePropagation(): void;
    [key: string]: any;
}

declare var Event: {
    prototype: Event;
    new (type: string, eventInitDict?: { bubbles?: boolean; cancelable?: boolean; composed?: boolean }): Event;
};

interface CustomEvent<T = any> extends Event {
    readonly detail: T;
}

declare var CustomEvent: {
    prototype: CustomEvent;
    new <T = any>(type: string, eventInitDict?: { detail?: T; bubbles?: boolean; cancelable?: boolean }): CustomEvent<T>;
};

interface DOMTokenList {
    readonly length: number;
    readonly value: string;
    add(...tokens: string[]): void;
    remove(...tokens: string[]): void;
    toggle(token: string, force?: boolean): boolean;
    contains(token: string): boolean;
    replace(token: string, newToken: string): boolean;
    item(index: number): string | null;
}

interface DOMRect {
    readonly x: number;
    readonly y: number;
    readonly width: number;
    readonly height: number;
    readonly top: number;
    readonly right: number;
    readonly bottom: number;
    readonly left: number;
}

interface CanvasRenderingContext2D {
    readonly canvas: HTMLCanvasElement;
    fillStyle: any;
    strokeStyle: any;
    lineWidth: number;
    lineCap: string;
    lineJoin: string;
    font: string;
    textAlign: string;
    textBaseline: string;
    globalAlpha: number;
    globalCompositeOperation: string;
    save(): void;
    restore(): void;
    scale(x: number, y: number): void;
    rotate(angle: number): void;
    translate(x: number, y: number): void;
    transform(a: number, b: number, c: number, d: number, e: number, f: number): void;
    setTransform(a: number, b: number, c: number, d: number, e: number, f: number): void;
    clearRect(x: number, y: number, w: number, h: number): void;
    fillRect(x: number, y: number, w: number, h: number): void;
    strokeRect(x: number, y: number, w: number, h: number): void;
    beginPath(): void;
    closePath(): void;
    moveTo(x: number, y: number): void;
    lineTo(x: number, y: number): void;
    arc(x: number, y: number, radius: number, startAngle: number, endAngle: number, counterclockwise?: boolean): void;
    rect(x: number, y: number, w: number, h: number): void;
    fill(): void;
    stroke(): void;
    clip(): void;
    fillText(text: string, x: number, y: number, maxWidth?: number): void;
    strokeText(text: string, x: number, y: number, maxWidth?: number): void;
    measureText(text: string): { readonly width: number };
    drawImage(image: any, dx: number, dy: number, ...rest: number[]): void;
    [key: string]: any;
}

interface HTMLElement {
    id: string;
    readonly tagName: string;
    className: string;
    innerHTML: string;
    innerText: string;
    textContent: string | null;
    value: string;
    href: string;
    src: string;
    disabled: boolean;
    checked: boolean;
    hidden: boolean;
    title: string;
    tabIndex: number;
    readonly style: any;
    readonly dataset: any;
    readonly classList: DOMTokenList;
    readonly children: HTMLElement[];
    readonly childNodes: HTMLElement[];
    readonly firstElementChild: HTMLElement | null;
    readonly lastElementChild: HTMLElement | null;
    readonly nextElementSibling: HTMLElement | null;
    readonly previousElementSibling: HTMLElement | null;
    readonly parentElement: HTMLElement | null;
    readonly parentNode: HTMLElement | null;
    width: number;
    height: number;
    readonly clientWidth: number;
    readonly clientHeight: number;
    readonly offsetWidth: number;
    readonly offsetHeight: number;
    readonly scrollWidth: number;
    readonly scrollHeight: number;
    scrollTop: number;
    scrollLeft: number;
    addEventListener(type: string, listener: (ev: Event) => any, options?: any): void;
    removeEventListener(type: string, listener: (ev: Event) => any, options?: any): void;
    dispatchEvent(event: Event): boolean;
    querySelector(selectors: string): HTMLElement | null;
    querySelectorAll(selectors: string): HTMLElement[];
    closest(selectors: string): HTMLElement | null;
    matches(selectors: string): boolean;
    getAttribute(qualifiedName: string): string | null;
    setAttribute(qualifiedName: string, value: string): void;
    removeAttribute(qualifiedName: string): void;
    hasAttribute(qualifiedName: string): boolean;
    appendChild(node: any): HTMLElement;
    removeChild(child: any): HTMLElement;
    append(...nodes: any[]): void;
    prepend(...nodes: any[]): void;
    remove(): void;
    cloneNode(deep?: boolean): HTMLElement;
    getBoundingClientRect(): DOMRect;
    focus(): void;
    blur(): void;
    click(): void;
    scrollIntoView(arg?: any): void;
    getContext(contextId: string, options?: any): any;
    [key: string]: any;
}

declare var HTMLElement: {
    prototype: HTMLElement;
    new (): HTMLElement;
};

interface HTMLCanvasElement extends HTMLElement {
    width: number;
    height: number;
    getContext(contextId: "2d", options?: any): CanvasRenderingContext2D | null;
    getContext(contextId: string, options?: any): any;
    toDataURL(type?: string, quality?: any): string;
    toBlob(callback: (blob: Blob | null) => void, type?: string, quality?: any): void;
}

declare var HTMLCanvasElement: {
    prototype: HTMLCanvasElement;
    new (): HTMLCanvasElement;
};

interface HTMLInputElement extends HTMLElement {
    type: string;
    name: string;
    value: string;
    valueAsNumber: number;
    checked: boolean;
    disabled: boolean;
    placeholder: string;
    readonly files: File[] | null;
    select(): void;
}

declare var HTMLInputElement: {
    prototype: HTMLInputElement;
    new (): HTMLInputElement;
};

interface HTMLImageElement extends HTMLElement {
    src: string;
    alt: string;
    width: number;
    height: number;
    readonly naturalWidth: number;
    readonly naturalHeight: number;
    readonly complete: boolean;
    crossOrigin: string | null;
    decode(): Promise<void>;
}

declare var HTMLImageElement: {
    prototype: HTMLImageElement;
    new (width?: number, height?: number): HTMLImageElement;
};

declare var Image: {
    prototype: HTMLImageElement;
    new (width?: number, height?: number): HTMLImageElement;
};

interface Storage {
    readonly length: number;
    getItem(key: string): string | null;
    setItem(key: string, value: string): void;
    removeItem(key: string): void;
    clear(): void;
    key(index: number): string | null;
}

interface Location {
    href: string;
    readonly origin: string;
    protocol: string;
    host: string;
    hostname: string;
    port: string;
    pathname: string;
    search: string;
    hash: string;
    reload(): void;
    assign(url: string): void;
    replace(url: string): void;
}

interface History {
    readonly length: number;
    readonly state: any;
    back(): void;
    forward(): void;
    go(delta?: number): void;
    pushState(data: any, unused: string, url?: string | null): void;
    replaceState(data: any, unused: string, url?: string | null): void;
}

interface GPU {
    getPreferredCanvasFormat(): string;
    requestAdapter(options?: any): Promise<any>;
    [key: string]: any;
}

interface Navigator {
    readonly userAgent: string;
    readonly language: string;
    readonly languages: string[];
    readonly onLine: boolean;
    readonly hardwareConcurrency: number;
    readonly maxTouchPoints: number;
    readonly gpu: GPU;
    readonly clipboard: {
        readText(): Promise<string>;
        writeText(data: string): Promise<void>;
    };
    sendBeacon(url: string, data?: any): boolean;
    [key: string]: any;
}

interface URLSearchParams {
    readonly size: number;
    append(name: string, value: string): void;
    delete(name: string): void;
    get(name: string): string | null;
    getAll(name: string): string[];
    has(name: string): boolean;
    set(name: string, value: string): void;
    sort(): void;
    toString(): string;
    forEach(callbackfn: (value: string, key: string, parent: URLSearchParams) => void): void;
}

declare var URLSearchParams: {
    prototype: URLSearchParams;
    new (init?: any): URLSearchParams;
};

interface URL {
    href: string;
    readonly origin: string;
    protocol: string;
    username: string;
    password: string;
    host: string;
    hostname: string;
    port: string;
    pathname: string;
    search: string;
    readonly searchParams: URLSearchParams;
    hash: string;
    toString(): string;
    toJSON(): string;
}

declare var URL: {
    prototype: URL;
    new (url: string, base?: string | URL): URL;
    createObjectURL(obj: Blob): string;
    revokeObjectURL(url: string): void;
};

interface Headers {
    append(name: string, value: string): void;
    delete(name: string): void;
    get(name: string): string | null;
    has(name: string): boolean;
    set(name: string, value: string): void;
    forEach(callbackfn: (value: string, key: string) => void): void;
}

declare var Headers: {
    prototype: Headers;
    new (init?: any): Headers;
};

interface Blob {
    readonly size: number;
    readonly type: string;
    text(): Promise<string>;
    arrayBuffer(): Promise<ArrayBuffer>;
    slice(start?: number, end?: number, contentType?: string): Blob;
}

declare var Blob: {
    prototype: Blob;
    new (blobParts?: any[], options?: { type?: string }): Blob;
};

interface File extends Blob {
    readonly name: string;
    readonly lastModified: number;
}

declare var File: {
    prototype: File;
    new (fileBits: any[], fileName: string, options?: { type?: string; lastModified?: number }): File;
};

interface FormData {
    append(name: string, value: string | Blob, fileName?: string): void;
    delete(name: string): void;
    get(name: string): string | File | null;
    getAll(name: string): (string | File)[];
    has(name: string): boolean;
    set(name: string, value: string | Blob, fileName?: string): void;
}

declare var FormData: {
    prototype: FormData;
    new (form?: HTMLElement): FormData;
};

interface AbortSignal {
    readonly aborted: boolean;
    readonly reason: any;
    addEventListener(type: string, listener: (ev: Event) => any): void;
    removeEventListener(type: string, listener: (ev: Event) => any): void;
}

interface AbortController {
    readonly signal: AbortSignal;
    abort(reason?: any): void;
}

declare var AbortController: {
    prototype: AbortController;
    new (): AbortController;
};

interface Response {
    readonly ok: boolean;
    readonly status: number;
    readonly statusText: string;
    readonly url: string;
    readonly redirected: boolean;
    readonly headers: Headers;
    readonly bodyUsed: boolean;
    readonly body: any;
    text(): Promise<string>;
    json(): Promise<any>;
    blob(): Promise<Blob>;
    arrayBuffer(): Promise<ArrayBuffer>;
    clone(): Response;
}

declare var Response: {
    prototype: Response;
    new (body?: any, init?: { status?: number; statusText?: string; headers?: any }): Response;
};

interface Performance {
    readonly timeOrigin: number;
    now(): number;
    mark(markName: string): void;
    measure(measureName: string, startMark?: string, endMark?: string): void;
}

interface Crypto {
    randomUUID(): string;
    getRandomValues<T>(array: T): T;
    readonly subtle: any;
}

interface WebSocket {
    readonly url: string;
    readonly readyState: number;
    binaryType: string;
    onopen: ((ev: Event) => any) | null;
    onmessage: ((ev: Event) => any) | null;
    onerror: ((ev: Event) => any) | null;
    onclose: ((ev: Event) => any) | null;
    send(data: string | ArrayBuffer | Blob): void;
    close(code?: number, reason?: string): void;
    addEventListener(type: string, listener: (ev: Event) => any): void;
    removeEventListener(type: string, listener: (ev: Event) => any): void;
}

declare var WebSocket: {
    prototype: WebSocket;
    new (url: string | URL, protocols?: string | string[]): WebSocket;
    readonly CONNECTING: number;
    readonly OPEN: number;
    readonly CLOSING: number;
    readonly CLOSED: number;
};

interface ResizeObserver {
    observe(target: HTMLElement, options?: any): void;
    unobserve(target: HTMLElement): void;
    disconnect(): void;
}

declare var ResizeObserver: {
    prototype: ResizeObserver;
    new (callback: (entries: any[], observer: ResizeObserver) => void): ResizeObserver;
};

interface IntersectionObserver {
    observe(target: HTMLElement): void;
    unobserve(target: HTMLElement): void;
    disconnect(): void;
}

declare var IntersectionObserver: {
    prototype: IntersectionObserver;
    new (callback: (entries: any[], observer: IntersectionObserver) => void, options?: any): IntersectionObserver;
};

interface MutationObserver {
    observe(target: HTMLElement, options?: any): void;
    disconnect(): void;
    takeRecords(): any[];
}

declare var MutationObserver: {
    prototype: MutationObserver;
    new (callback: (mutations: any[], observer: MutationObserver) => void): MutationObserver;
};

interface Document {
    getElementById(elementId: string): HTMLElement | null;
    querySelector(selectors: string): HTMLElement | null;
    querySelectorAll(selectors: string): HTMLElement[];
    getElementsByClassName(classNames: string): HTMLElement[];
    getElementsByTagName(qualifiedName: string): HTMLElement[];
    createElement(tagName: string): HTMLElement;
    createTextNode(data: string): HTMLElement;
    createDocumentFragment(): HTMLElement;
    readonly body: HTMLElement;
    readonly head: HTMLElement;
    readonly documentElement: HTMLElement;
    readonly activeElement: HTMLElement | null;
    title: string;
    cookie: string;
    readonly readyState: string;
    readonly visibilityState: string;
    readonly hidden: boolean;
    readonly URL: string;
    addEventListener(type: string, listener: (ev: Event) => any, options?: any): void;
    removeEventListener(type: string, listener: (ev: Event) => any, options?: any): void;
    dispatchEvent(event: Event): boolean;
    [key: string]: any;
}

interface Window {
    readonly document: Document;
    readonly location: Location;
    readonly history: History;
    readonly navigator: Navigator;
    readonly localStorage: Storage;
    readonly sessionStorage: Storage;
    readonly performance: Performance;
    readonly crypto: Crypto;
    readonly innerWidth: number;
    readonly innerHeight: number;
    readonly outerWidth: number;
    readonly outerHeight: number;
    readonly devicePixelRatio: number;
    readonly scrollX: number;
    readonly scrollY: number;
    alert(message?: any): void;
    confirm(message?: string): boolean;
    prompt(message?: string, _default?: string): string | null;
    open(url?: string, target?: string, features?: string): Window | null;
    close(): void;
    scrollTo(x: number, y: number): void;
    getComputedStyle(elt: HTMLElement, pseudoElt?: string | null): any;
    matchMedia(query: string): { readonly matches: boolean; readonly media: string; addEventListener(t: string, l: (e: Event) => any): void };
    addEventListener(type: string, listener: (ev: Event) => any, options?: any): void;
    removeEventListener(type: string, listener: (ev: Event) => any, options?: any): void;
    requestAnimationFrame(callback: (time: number) => void): number;
    cancelAnimationFrame(handle: number): void;
    setTimeout(handler: any, timeout?: number, ...args: any[]): number;
    clearTimeout(id?: number): void;
    setInterval(handler: any, timeout?: number, ...args: any[]): number;
    clearInterval(id?: number): void;
    fetch(input: string | URL | any, init?: any): Promise<Response>;
    [key: string]: any;
}

declare var document: Document;
declare var window: Window;
declare var self: Window;
declare var location: Location;
declare var history: History;
declare var navigator: Navigator;
declare var localStorage: Storage;
declare var sessionStorage: Storage;
declare var performance: Performance;
declare var crypto: Crypto;
declare var innerWidth: number;
declare var innerHeight: number;
declare var devicePixelRatio: number;

declare function fetch(input: string | URL | any, init?: any): Promise<Response>;
declare function alert(message?: any): void;
declare function confirm(message?: string): boolean;
declare function prompt(message?: string, _default?: string): string | null;
declare function requestAnimationFrame(callback: (time: number) => void): number;
declare function cancelAnimationFrame(handle: number): void;
declare function getComputedStyle(elt: HTMLElement, pseudoElt?: string | null): any;
declare function matchMedia(query: string): { readonly matches: boolean; readonly media: string; addEventListener(t: string, l: (e: Event) => any): void };
declare function queueMicrotask(callback: () => void): void;
declare function structuredClone<T>(value: T): T;
declare function atob(data: string): string;
declare function btoa(data: string): string;
