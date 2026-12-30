import { chromium } from "playwright-core";
import { globSync } from "node:fs";
import os from "node:os";
const exe = os.homedir()+"/Library/Caches/ms-playwright/chromium-1255/chrome-mac-arm64/Google Chrome for Testing.app/Contents/MacOS/Google Chrome for Testing";
export async function boot(q="sample=showcase", opts={}) {
  const b = await chromium.launch({ executablePath: exe, headless: true, args:["--enable-unsafe-webgpu","--use-angle=metal","--enable-gpu"] });
  const c = await b.newContext({ viewport:{width:1500,height:950}, deviceScaleFactor:2, ...opts });
  const p = await c.newPage();
  p.on("console", m => { if (m.type()==="error"||m.type()==="warning") console.log("[console]", m.text().slice(0,300)); });
  p.on("pageerror", e => console.log("[pageerror]", e.message));
  await p.goto("http://localhost:48995/app?sw=0&qa=1&"+q);
  await p.waitForFunction(()=>window.__bdDebug?.isReady,null,{timeout:30000});
  await p.waitForTimeout(3000);
  return {b,p};
}
export const rpc=(p,cmd,params={})=>p.evaluate(([c,a])=>window.__bdDebug.rpc(c,a),[cmd,params]);
