import {mkdirSync,readFileSync,readdirSync,writeFileSync} from 'node:fs';
const V='#VALUE!',N='#NAME?',R='#REF!',NA='#N/A',NUM='#NUM!',D='#DIV/0!';
const err=c=>{throw Symbol.for(c)};
const codeOf=v=>typeof v==='symbol';
const flag=s=>s==='TRUE'?true:s==='FALSE'?false:undefined;
function num(v){
  if(typeof v!=='string') return +v;
  const s=v.trim();
  if(!/^[+-]?(?:\d+\.?\d*|\.\d+)(?:e[+-]?\d+)?%?$/i.test(s)) err(V);
  return parseFloat(s)/(s.endsWith('%')?100:1);
}
const finite=v=>Number.isFinite(v)?v:err(NUM);
const string=v=>typeof v==='number'?String(+v.toPrecision(15)):typeof v==='boolean'?String(v).toUpperCase():v??'';
const answer=v=>typeof v==='string'?JSON.stringify(v):typeof v==='boolean'?string(v):codeOf(v)?v.description:v??0;
const truth=v=>typeof v==='string'?flag(v.toUpperCase())??err(V):!!v;
const defaults={number:0,string:'',boolean:false,object:0};
function order(a,b){
  a??=defaults[typeof b];
  b??=defaults[typeof a];
  if(typeof a!==typeof b) return typeof a==='number'||typeof b==='boolean'?-1:1;
  if(typeof a==='string') [a,b]=[a.toLowerCase(),b.toLowerCase()];
  return (a>b)-(a<b);
}
const prec={'<':1,'>':1,'=':1,'<=':1,'>=':1,'<>':1,'&':2,'+':3,'-':3,'/':4,'*':4,'^':5};
const coord=s=>[+(s=s.replaceAll('$','')).slice(1),(s.charCodeAt(0)&31)-1];
const slot=(r,c)=>r*26+c;
function parse(s,links){
  const ts=s.match(/"(?:[^"]|"")*"|\d+(\.\d+)?|[A-Z_$][\w.$]*|<>|<=|>=|\S/gi);
  let at=0;
  function expr(level=1){
    const t=ts[at++],word=t.toUpperCase();
    let a;
    if(t==='-'||t==='+') a=[t,expr(7)];
    else if(t==='('){a=expr();at++}
    else if(t[0]==='"') a=t.slice(1,-1).replaceAll('""','"');
    else if(/^\d/.test(t)) a=+t;
    else if(ts[at]==='('){
      const args=[];
      if(ts[++at]!==')') do {args.push(expr())} while(ts[at++]===',');
      else at++;
      a=['!',word,args];
    }else if(/^\$?[A-Z]\$?[1-9]\d{0,2}$/.test(word)){
      let [r,c]=coord(word),y=r,x=c;
      const span=ts[at]===':';
      if(span){
        [y,x]=coord(ts[++at]);
        at++;
        if(y<r) [r,y]=[y,r];
        if(x<c) [c,x]=[x,c];
      }
      a=[span?':':'@',r,c,y,x];
      links.push(a);
    }else a=flag(word)??['?'];
    while(level<7&&ts[at]==='%') a=[ts[at++],a];
    while(prec[ts[at]]>=level){
      const op=ts[at++];
      a=[op,a,expr(prec[op]+1)];
    }
    return a;
  }
  return expr();
}
const ref=t=>Array.isArray(t)&&'@:'.includes(t[0]);
function* scan([,r,c,y,x]){
  for(;r<=y;r++) for(let col=c;col<=x;col++) yield slot(r,col);
}
const limits={
  COUNT:0,SUM:0,AVERAGE:0,MIN:0,MAX:0,CONCAT:0,IF:23,VLOOKUP:34,INDEX:23,MATCH:23,
  LEFT:12,RIGHT:12,LEN:11,DATE:33,YEAR:11,MONTH:11,DAY:11
};
const day=86400000, origin=Date.UTC(1899,11,30);
const serial=n=>n>=61&&n<=2958465?n:err(NUM);
let ast,cache;
function cell(id,raw){
  if(cache[id]===undefined&&id in ast){
    try{cache[id]=value(ast[id])}
    catch(e){if(!codeOf(e)) throw e;cache[id]=e}
  }
  const v=cache[id]??null;
  if(!raw&&codeOf(v)) throw v;
  return v;
}
function find(key,range,mode){
  let best=0,pos=0;
  for(const id of scan(range)){
    pos++;
    const v=cell(id,true);
    if(v===null||typeof v!==typeof key) continue;
    const cmp=order(v,key);
    if(!mode&&!cmp) return pos;
    if(mode*cmp>0) break;
    if(mode) best=pos;
  }
  return best||err(NA);
}
const int=t=>Math.trunc(num(value(t)));
function gather(f,args){
  const ns=[];
  for(const t of args) for(const id of ref(t)?scan(t):[null]){
    try{
      const v=id===null?value(t):cell(id);
      if(f==='CONCAT') ns.push(string(v));
      else if(typeof v==='number'||id===null&&(f!=='COUNT'||v!==null)) ns.push(num(v));
    }catch(e){if(f!=='COUNT'||!codeOf(e)) throw e}
  }
  if(f==='COUNT') return ns.length;
  if(f==='CONCAT') return ns.join('');
  if(f[0]==='M'){
    const choose=Math[f.toLowerCase()];
    return ns.length?ns.reduce((a,b)=>choose(a,b)):0;
  }
  const sum=finite(ns.reduce((a,b)=>a+b,0));
  return f==='SUM'?sum:ns.length?sum/ns.length:err(D);
}
function invoke(f,args){
  const n=limits[f],[a,b,c,d]=args;
  if(n===undefined) err(N);
  if(!n) return gather(f,args);
  if(args.length<(n/10|0)||args.length>n%10) err(V);
  if(f==='IF') return truth(value(a))?value(b):value(c??false);
  if(f==='INDEX'){
    if(!ref(a)) err(V);
    const [,r,x,y,z]=a;
    let i=int(b)-1,j=c===undefined?0:int(c)-1;
    if(c===undefined&&r===y) [i,j]=[0,i];
    if(i<0||j<0) err(V);
    if(r+i>y||x+j>z) err(R);
    return cell(slot(r+i,x+j));
  }
  const v=value(a);
  if(f==='MATCH'||f==='VLOOKUP'){
    if(v===null) err(NA);
    if(!ref(b)) err(V);
    const [,r,x,y,z]=b;
    if(f==='MATCH'){
      const mode=c===undefined?1:Math.sign(int(c));
      if(r<y&&x<z) err(NA);
      return find(v,b,mode);
    }
    const col=x+int(c)-1,mode=d===undefined||truth(value(d))?1:0;
    if(col<x) err(V);
    if(col>z) err(R);
    return cell(slot(r+find(v,[0,r,x,y,x],mode)-1,col));
  }
  if(f==='DATE'){
    const y=Math.trunc(num(v)),m=int(b)-1,d=int(c);
    return y>=1900&&y<=9999?serial((Date.UTC(y,m,d)-origin)/day):err(NUM);
  }
  if(f==='LEN') return string(v).length;
  if(n===12){
    const s=string(v),k=b===undefined?1:int(b);
    if(k<0) err(V);
    return f==='LEFT'?s.slice(0,k):k?s.slice(-k):'';
  }
  const date=new Date(origin+day*serial(Math.floor(num(v))));
  return f==='DAY'?date.getUTCDate():f==='YEAR'?date.getUTCFullYear():date.getUTCMonth()+1;
}
function value(t){
  if(!Array.isArray(t)) return t;
  const [op,a,b]=t;
  if(op==='!') return invoke(a,b);
  if(op==='?'||op===':') err(op==='?'?N:V);
  if(op==='@') return cell(slot(a,b));
  const v=value(a);
  if(b===undefined) return op==='+'?v:op==='-'?-num(v):num(v)/100;
  if(op==='&') return string(v)+string(value(b));
  if(prec[op]===1){
    const c=order(v,value(b));
    return {'<':c<0,'>':c>0,'=':!c,'<=':c<=0,'>=':c>=0,'<>':!!c}[op];
  }
  const x=num(v),y=num(value(b));
  if(op==='/'&&!y) err(D);
  if(op==='^'&&!x&&y<=0) err(y?D:NUM);
  return finite(op==='*'?x*y:op==='/'?x/y:op==='+'?x+y:op==='-'?x-y:x**y);
}
const literal=s=>s[0]==="'"?s.slice(1):flag(s)??(/^-?\d+(\.\d+)?$/.test(s)?+s:s);
function solve(text){
  ast=[];cache=[];
  const jobs=[],links=[],edges=[];
  for(const line of text.split(/\r?\n/)){
    if(!line) continue;
    const [label,s]=line.split('\t'),[r,c]=coord(label),id=slot(r,c);
    if(s[0]!=='=') cache[id]=literal(s);
    else{
      ast[id]=parse(s.slice(1),links[id]=[]);
      jobs.push([id,r,c,label]);
    }
  }
  for(const [id] of jobs)
    edges[id]=jobs.filter(([,r,c])=>links[id].some(([,y,x,b,z])=>y<=r&&r<=b&&x<=c&&c<=z));
  for(const job of jobs){
    const id=job[0],seen=new Set(edges[id]);
    for(const [k] of seen) edges[k].forEach(j=>seen.add(j));
    if(seen.has(job)) cache[id]=Symbol.for('#CIRC!');
  }
  return jobs.map(([id,,,label])=>label+'\t'+answer(cell(id,true))+'\n').join('');
}
const I=process.env.MAKEFUN_INPUT_DIR??'/input',O=process.env.MAKEFUN_OUTPUT_DIR??'/output';
for(const id of readdirSync(I)){
  const s=solve(readFileSync(I+'/'+id+'/workbook.txt','utf8')),out=O+'/'+id;
  mkdirSync(out,{recursive:true});
  writeFileSync(out+'/values.txt',s);
}
