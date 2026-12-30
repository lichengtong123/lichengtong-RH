"use strict";

const frame = document.getElementById("reader");
const english = document.documentElement.lang.startsWith("en");
const filename = english
  ? "Prime-Counting-and-the-Riemann-Hypothesis-Review-Encrypted.pdf"
  : "素数计数与黎曼猜想-预印本-同行审阅-加密.pdf";
const manuscript = new URL(filename, window.location.href);
const viewer = new URL("pdfjs/web/viewer.html", window.location.href);
viewer.searchParams.set("file", manuscript.href);
viewer.hash = "zoom=auto";

// Configure the same-origin viewer before it opens the encrypted manuscript.
document.addEventListener("webviewerloaded", (event) => {
  if (event.detail?.source !== frame.contentWindow) return;
  const options = event.detail.source.PDFViewerApplicationOptions;
  options.set("disablePreferences", true);
  options.set("enableScripting", false);
  options.set("enableAltTextModelDownload", false);
  options.set("sidebarViewOnLoad", 0);
  // Fetch only the parts needed, so that the password prompt is not held up by the whole 50 MB file.
  options.set("disableStream", true);
  options.set("disableAutoFetch", true);
  options.set("localeProperties", { lang: english ? "en-US" : "zh-CN" });
});

// Tell the reader what is happening until the password prompt or the first page appears.
const loading = document.getElementById("loading");
const messages = english
  ? {
      opening: "Opening the manuscript. On a slow connection this may take a minute or two.",
      failed: "The manuscript could not be opened. Please reload the page, or use “Download encrypted PDF” at the top right."
    }
  : {
      opening: "正在打开书稿。网速较慢时可能需要一两分钟，请稍候。",
      failed: "书稿未能打开。请刷新页面重试，或点右上方“下载加密 PDF”，在本机打开。"
    };
let prompted = false;
let watching = false;
let failed = false;
loading.hidden = false;
const timer = setInterval(() => {
  const app = frame.contentWindow?.PDFViewerApplication;
  if (app?.eventBus && !watching) {
    watching = true;
    app.eventBus.on("documenterror", () => {
      failed = true;
      loading.textContent = messages.failed;
      loading.hidden = false;
      clearInterval(timer);
    });
    app.eventBus.on("pagerendered", () => {
      loading.hidden = true;
      clearInterval(timer);
    });
  }
  if (failed) return;
  if (frame.contentDocument?.getElementById("passwordDialog")?.open) {
    prompted = true;
    loading.hidden = true;
  } else {
    if (prompted) loading.textContent = messages.opening;
    loading.hidden = false;
  }
}, 250);

frame.src = viewer.href;
