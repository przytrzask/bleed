import {boot,rpc} from "./lib.mjs"; import {writeFileSync,mkdirSync} from "node:fs"; import os from "node:os";
const {b,p}=await boot("new=1");
const ok=async(c,a)=>{const r=await rpc(p,c,a); if(!r.ok) throw new Error(c+" "+JSON.stringify(r).slice(0,400)); return r.result};
const mk=async a=>{const r=await ok("node.create",a);return r.id||r.node?.id};
let s=7; const rnd=()=>{s=(s*16807)%2147483647;return s/2147483647}; const jit=a=>(rnd()-.5)*2*a; const R=Math.round;
await p.evaluate(()=>__bdDebug.clearDoc());
await ok("doc.update",{name:"Highline hero"});
await ok("page.set_bg",{color:"#d5dad3"});
const W=1440,H=900;
const f=await mk({kind:"frame",name:"Hero",x:0,y:0,w:W,h:H,fill:null,clip:true});
// Vector whose path is given in frame coordinates
const vec=async(parent,name,polys,fill,extra={})=>{
  const all=polys.flat(),x0=Math.min(...all.map(q=>q[0])),y0=Math.min(...all.map(q=>q[1])),x1=Math.max(...all.map(q=>q[0])),y1=Math.max(...all.map(q=>q[1]));
  const d=polys.map(P=>"M"+P.map(q=>`${R(q[0]-x0)} ${R(q[1]-y0)}`).join("L")+"Z").join("");
  const [ox,oy]=extra.off||[0,0];
  return mk({kind:"vector",name,parent,x:R(x0-ox),y:R(y0-oy),w:R(x1-x0),h:R(y1-y0),d,fill});
};
const lin=(...st)=>({kind:"linear",p0:{x:.5,y:0},p1:{x:.5,y:1},stops:st.map(([pos,color])=>({pos,color}))});
// A ridge through chosen points, roughened by midpoint displacement
const ridge=(pts,rough,depth=4)=>{let a=pts;for(let i=0;i<depth;i++){const o=[];for(let k=0;k<a.length-1;k++){const [x,y]=a[k],[X,Y]=a[k+1];o.push(a[k]);if(X-x>14)o.push([(x+X)/2+jit((X-x)*.12),(y+Y)/2+jit(rough*(X-x)/120)])}o.push(a.at(-1));a=o}return a};
const near=(L,x)=>{let i=0;L.forEach((q,k)=>{if(Math.abs(q[0]-x)<Math.abs(L[i][0]-x))i=k});return i};
// Sunlit side of a peak: down its right ridge, back along a jagged foot, up a crooked spine
const face=(L,x,drop,lean)=>{let i=near(L,x);for(let k=Math.max(0,i-4);k<Math.min(L.length,i+5);k++)if(L[k][1]<L[i][1])i=k;const P=L[i],r=[P];let k=i+1;while(k<L.length&&L[k][1]<P[1]+drop*.8&&L[k][0]-P[0]<drop*1.7){r.push(L[k]);k++}
  const E=r.at(-1),S=[P[0]-lean*drop*.35,P[1]+drop];const n=7;for(let j=1;j<n;j++){const t=j/n;r.push([E[0]+(S[0]-E[0])*t,E[1]+(S[1]-E[1])*t+(j%2?-1:1)*drop*.13+jit(drop*.05)])}
  r.push(S);for(let j=1;j<5;j++){const t=j/5;r.push([S[0]+(P[0]-S[0])*t+(j%2?1:-1)*drop*.05,S[1]+(P[1]-S[1])*t])}return r};
const range=async(name,pts,rough,fill,lit,peaks)=>{const L=ridge(pts,rough);const g=await mk({kind:"group",name,parent:f,x:0,y:0,w:W,h:H});
  await vec(g,"Rock",[[...L,[L.at(-1)[0],H+20],[L[0][0],H+20]]],fill);
  if(peaks) await vec(g,"Light",peaks.map(([x,d,l=1])=>face(L,x,d,l)),lit); return L};
const text=async(name,t,x,y,w,h,size,weight,color,o={})=>{const id=await mk({kind:"text",name,parent:o.parent||f,x,y,w,h,text:t,font_family:o.font||"Familjen Grotesk",font_size:size,font_weight:weight,fill:color});await ok("text.style",{id,line_height:o.lh||Math.round(size*1.35),letter_spacing:o.ls||0,align_h:o.align||"left",auto_resize:"none"});await rpc(p,"node.update",{id,x,y,w,h});return id};

await mk({kind:"rect",name:"Sky",parent:f,x:0,y:0,w:W,h:H,fill:lin([0,"#0d2a39"],[.28,"#2c6272"],[.44,"#7a9f9a"],[.56,"#ecb98a"],[.68,"#fadcb0"])});
await mk({kind:"ellipse",name:"Sun glow",parent:f,x:680,y:150,w:680,h:680,fill:{kind:"radial",stops:[{pos:0,color:"rgba(255,226,176,0.85)"},{pos:.35,color:"rgba(255,206,148,0.38)"},{pos:1,color:"rgba(255,196,140,0)"}]}});
await mk({kind:"ellipse",name:"Sun",parent:f,x:936,y:372,w:200,h:200,fill:lin([0,"#f0653f"],[1,"#f58a55"])});
await range("Far range",[[-80,610],[60,540],[170,470],[260,535],[390,500],[500,560],[640,505],[760,565],[900,520],[1010,585],[1150,500],[1260,455],[1370,530],[1520,560]],16,lin([0,"#a3aca3"],[.45,"#d9b592"],[1,"#e9c39b"]),"#f3cfa5",[[170,70],[640,55],[1260,80]]);
const F="Big Shoulders Display";
const h1=await text("Headline","SLEEP ABOVE\nTHE CLOUDS",60,112,1320,440,236,800,"#fff4df",{font:F,lh:206,align:"center",ls:-2});
await range("Middle range",[[-80,600],[40,560],[150,600],[290,500],[372,440],[450,506],[570,590],[700,628],[840,600],[950,640],[1080,560],[1190,470],[1262,520],[1350,470],[1520,590]],20,lin([0,"#4f7a81"],[.5,"#8ba39b"],[1,"#b9b59c"]),"#f0b98f",[[372,125],[40,55],[1190,105],[1350,80]]);
const mist=async(name,y,h,c,peak)=>mk({kind:"rect",name,parent:f,x:-60,y,w:W+120,h,fill:lin([0,`rgba(${c},0)`],[.55,`rgba(${c},${peak})`],[1,`rgba(${c},0)`])});
await mist("High mist",520,230,"255,232,204",.75);
const L3=await range("Near range",[[-80,560],[30,585],[120,640],[260,690],[420,660],[540,612],[640,662],[780,712],[930,690],[1080,640],[1210,585],[1300,618],[1400,570],[1520,540]],17,lin([0,"#1f4c57"],[.6,"#3d6a70"],[1,"#5d8483"]),"#7fa39c",[[540,85],[1210,95],[30,60]]);
// Hut on the near ridge, the only warm light on the dark side
const hi=near(L3,1080),hx=L3[hi][0]-34,hy=L3[hi][1]-26;
const hut=await mk({kind:"group",name:"Hut",parent:f,x:0,y:0,w:80,h:60});
await vec(hut,"Hut walls",[[[hx,hy+20],[hx+34,hy-6],[hx+68,hy+20],[hx+68,hy+62],[hx,hy+62]]],"#0c2b34");
await vec(hut,"Hut roof",[[[hx-9,hy+22],[hx+34,hy-12],[hx+77,hy+22],[hx+72,hy+27],[hx+34,hy-3],[hx-4,hy+27]]],"#f3e3c6");
const win=await vec(hut,"Hut windows",[[[hx+12,hy+27],[hx+28,hy+27],[hx+28,hy+40],[hx+12,hy+40]],[[hx+40,hy+27],[hx+56,hy+27],[hx+56,hy+40],[hx+40,hy+40]]],"#ffc261");
await ok("style.add_effect",{id:win,kind:"outer_glow",radius:16,spread:2,color:"#ffb04dcc"});
await mist("Low cloud",620,200,"226,232,220",.62);
// Pines: stacked, slightly uneven boughs
const pine=(x,y,h)=>{const w=h*.36,n=h>150?7:5,L=[],Rr=[];for(let i=1;i<=n;i++){const t=i/n,yy=y-h+h*.94*t,ww=w/2*Math.pow(t,.85)*(1+jit(.14));L.push([x-ww,yy+jit(2)],[x-ww*.5,yy-h*.02]);Rr.push([x+ww*(1+jit(.1)),yy+jit(2)],[x+ww*.5,yy-h*.02])}L.pop();Rr.pop();return[[x,y-h],...Rr,[x+h*.02,y-h*.06],[x+h*.02,y+8],[x-h*.02,y+8],[x-h*.02,y-h*.06],...L.reverse()]};
const forest=async(name,pts,rough,fill,count,h0,h1,skip)=>{const G=ridge(pts,rough,3),T=[];for(let i=0;i<count;i++){const x=-30+(W+60)*(i+rnd()*.8)/count;if(skip&&x>skip[0]&&x<skip[1])continue;const k=near(G,x);T.push(pine(x,G[k][1]+8,h0+rnd()*(h1-h0)))}
  const g=await mk({kind:"group",name,parent:f,x:0,y:0,w:W,h:H});await vec(g,"Trees",T,fill);await vec(g,"Ground",[[...G,[G.at(-1)[0],H+20],[G[0][0],H+20]]],fill)};
await forest("Forest",[[-80,715],[200,748],[480,772],[760,778],[1000,762],[1250,735],[1520,700]],6,"#0d333d",52,44,92);
await forest("Foreground",[[-80,760],[140,790],[340,812],[720,826],[1100,812],[1300,786],[1520,750]],5,"#041519",15,150,330,[250,1190]);
const cream="#fff4df",soft="#c9d6d0";
const nav=await mk({kind:"group",name:"Navigation",parent:f,x:0,y:0,w:W,h:80});
await text("Logo","Highline",64,34,160,32,24,700,cream,{parent:nav});
let nx=556;for(const [t,w] of [["Huts",50],["Routes",62],["Season",64],["Journal",66]]){await text(t,t,nx,38,w+10,24,16,500,cream,{parent:nav});nx+=w+34}
await mk({kind:"rect",name:"Button",parent:nav,x:1236,y:28,w:140,h:44,fill:cream,radius:22});
await text("Button label","Book a bunk",1236,39,140,22,16,600,"#0d2a39",{parent:nav,align:"center"});
const copy=await mk({kind:"group",name:"Intro",parent:f,x:0,y:0,w:W,h:H});
await text("Lead","Nine staffed huts on one 140 km ridge trail.\nWalk light, eat hot, wake up over the weather.",400,826,440,52,18,500,cream,{parent:copy,lh:25});
await mk({kind:"rect",name:"Plan button",parent:copy,x:876,y:826,w:164,h:50,fill:"#ffb65c",radius:25});
await text("Plan label","Plan a route",876,839,164,24,17,700,"#1b1206",{parent:copy,align:"center"});
await ok("viewport.zoom_to",{ids:[f]}); await p.evaluate(()=>__bdDebug.clearSelection()); await p.waitForTimeout(3500);
const r=await rpc(p,"export.json",{}); console.log("json",JSON.stringify(r).length);
const out=os.homedir()+"/projects/bleed/showcase"; mkdirSync(out,{recursive:true});
const x=await ok("export.bleed_base64",{}); const k=Object.keys(x); console.log(k); const b64=x.data||x.base64||x.bleed_base64; writeFileSync(out+"/highline-hero.bleed",Buffer.from(b64,"base64"));
await p.screenshot({path:"hero0.png"});
await rpc(p,"node.update",{id:f,clip:true});
await p.evaluate(()=>document.querySelector("canvas.bd-canvas").focus());await p.keyboard.press("Shift+Digit3");await p.waitForSelector('.bd-explode[data-ready="true"]',{timeout:12000});await p.waitForTimeout(1500);await p.screenshot({path:"hero1.png"});console.log(await p.textContent(".bd-explode-count"));
await b.close();
