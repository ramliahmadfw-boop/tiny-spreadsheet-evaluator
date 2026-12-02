import {mkdirSync,readdirSync,readFileSync,writeFileSync} from 'node:fs';
const V='#VALUE!',R='#REF!',N='#NUM!',D='#DIV/0!',NA='#N/A',NAME='#NAME?';
const fail=code=>{throw code};
const bool=s=>s==='TRUE'?true:s==='FALSE'?false:undefined;
const truth=v=>typeof v==='string'?bool(v.toUpperCase())??fail(V):!!v;
function num(v){
  if(typeof v!=='string') return +v;
  const s=v.trim();
  if(!/^[+-]?(?:\d+\.?\d*|\.\d+)(?:e[+-]?\d+)?%?$/i.test(s)) fail(V);
  return parseFloat(s)/(s.endsWith('%')?100:1);
}
const finite=n=>Number.isFinite(n)?n:fail(N);
const str=v=>typeof v==='number'?String(+v.toPrecision(15)):typeof v==='boolean'?v?'TRUE':'FALSE':v??'';
const zero={number:0,string:'',boolean:false,object:0};
function cmp(a,b){
  a??=zero[typeof b];
  b??=zero[typeof a];
  if(typeof a!==typeof b) return typeof a==='number'||typeof b==='boolean'?-1:1;
  if(typeof a==='string') [a,b]=[a.toLowerCase(),b.toLowerCase()];
  return (a>b)-(a<b);
}
const prec={'=':1,'<>':1,'<':1,'>':1,'<=':1,'>=':1,'&':2,'+':3,'-':3,'*':4,'/':4,'^':5};
const coord=s=>[+(s=s.replaceAll('$','')).slice(1),s.charCodeAt(0)-65];
function parse(s,refs){
  const tokens=s.match(/"(?:[^"]|"")*"|\d+(?:\.\d+)?|[a-z_$][\w.$]*|<=|>=|<>|\S/gi);
  let i=0;
  function expr(min=1){
    const t=tokens[i++],upper=t.toUpperCase();
    let a;
    if(t==='+'||t==='-') a=[t,expr(7)];
    else if(t==='('){
      a=expr();
      i++;
    } else if(t[0]==='"') a=t.slice(1,-1).replaceAll('""','"');
    else if(/^\d/.test(t)) a=+t;
    else if(tokens[i]==='('){
      const args=[];
      if(tokens[++i]!==')') do { args.push(expr()); } while(tokens[i++]===',');
      else i++;
      a=['!',upper,args];
    } else if(/^\$?[A-Z]\$?[1-9]\d{0,2}$/.test(upper)){
      let [r,c]=coord(upper),y=r,x=c;
      const range=tokens[i]===':';
      if(range){
        [y,x]=coord(tokens[++i].toUpperCase());
        i++;
        if(r>y) [r,y]=[y,r];
        if(c>x) [c,x]=[x,c];
      }
      refs.push(a=[range?':':'@',r,c,y,x]);
    } else a=bool(upper)??['?'];
    while(min<=6&&tokens[i]==='%') a=[tokens[i++],a];
    while(prec[tokens[i]]>=min){
      const op=tokens[i++];
      a=[op,a,expr(prec[op]+1)];
    }
    return a;
  }
  return expr();
}
const ref=t=>Array.isArray(t)&&'@:'.includes(t[0]);
function* cells([,r,c,y,x]){
  for(;r<=y;r++) for(let col=c;col<=x;col++) yield r*32+col;
}
const arity={
  IF:23,SUM:0,AVERAGE:0,MIN:0,MAX:0,COUNT:0,CONCAT:0,VLOOKUP:34,
  INDEX:23,MATCH:23,LEFT:12,RIGHT:12,LEN:11,DATE:33,YEAR:11,MONTH:11,DAY:11
};
const epoch=Date.UTC(1899,11,30),day=86400000;
const serial = n=>n>=61&&n<=2958465?n:fail(N);
const int = t=>Math.trunc(num(value(t)));
let formulas,memo;
function read(id,raw){
  if(!(id in memo)&&id in formulas){
    try { memo[id]=value(formulas[id]); }
    catch(e){ if(typeof e!=='string') throw e; memo[id]=[e]; }
  }
  const v=memo[id]??null;
  return !raw&&Array.isArray(v)?fail(v[0]):v;
}
function lookup(list,key,mode){
  let hit=0,i=0;
  for(const id of list){
    i++;
    const v=read(id,true);
    if(v===null||typeof v!==typeof key) continue;
    const order=cmp(v,key);
    if(!mode&&!order) return i;
    if(order*mode>0) break;
    if(mode) hit=i;
  }
  return hit||fail(NA);
}
function call(f,args){
  const size=arity[f],[a,b,c,d]=args;
  if(size===undefined) fail(NAME);
  if(size&&(args.length<(size/10|0)||args.length>size%10)) fail(V);
  if(f==='IF') return truth(value(a))?value(b):value(c??false);
  if(!size){
    const list=[];
    for(const t of args) for(const id of ref(t)?cells(t):[null]){
      try {
        const v=id===null?value(t):read(id);
        if(f==='CONCAT') list.push(str(v));
        else if(id===null||typeof v==='number'){
          if(f!=='COUNT'||v!==null) list.push(num(v));
        }
      } catch(e){ if(f!=='COUNT') throw e; }
    }
    if(f==='COUNT') return list.length;
    if(f==='CONCAT') return list.join('');
    if(f[0]==='M') return list.length?Math[f.toLowerCase()](...list):0;
    const sum=finite(list.reduce((x,y)=>x+y,0));
    return f==='SUM'?sum:list.length?sum/list.length:fail(D);
  }
  if(f==='INDEX'){
    if(!ref(a)) fail(V);
    const [,r,x,y,z]=a,n=int(b)-1,across=c===undefined&&r===y;
    const row=across?0:n,col=c===undefined?(across?n:0):int(c)-1;
    if(row<0||col<0) fail(V);
    if(r+row>y||x+col>z) fail(R);
    return read((r+row)*32+x+col);
  }
  const v=value(a);
  if(f==='MATCH'||f==='VLOOKUP'){
    if(v===null) fail(NA);
    if(!ref(b)) fail(V);
    const [,r,x,y,z]=b;
    if(f==='MATCH'){
      const mode=c===undefined?1:Math.sign(int(c));
      if(r<y&&x<z) fail(NA);
      return lookup(cells(b),v,mode);
    }
    const col=x+int(c)-1,mode=d===undefined||truth(value(d))?1:0;
    if(col<x) fail(V);
    if(col>z) fail(R);
    return read((r+lookup(cells([0,r,x,y,x]),v,mode)-1)*32+col);
  }
  if(f==='DATE'){
    const y=Math.trunc(num(v)),m=int(b)-1,d=int(c);
    return y>=1900&&y<=9999?serial((Date.UTC(y,m,d)-epoch)/day):fail(N);
  }
  if(f==='LEN') return str(v).length;
  if(size===12){
    const s=str(v),n=b===undefined?1:int(b);
    if(n<0) fail(V);
    return f==='LEFT'?s.slice(0,n):s.slice(Math.max(0,s.length-n));
  }
  const date=new Date(epoch+day*serial(Math.floor(num(v))));
  return f==='YEAR'?date.getUTCFullYear():f==='MONTH'?date.getUTCMonth()+1:date.getUTCDate();
}
function value(t){
  if(!Array.isArray(t)) return t;
  const [op,a,b]=t;
  if(op==='!') return call(a,b);
  if(op==='?') fail(NAME);
  if(op===':') fail(V);
  if(op==='@') return read(a*32+b);
  const x=value(a);
  if(b===undefined) return op==='+'?x:op==='-'?-num(x):num(x)/100;
  if(op==='&') return str(x)+str(value(b));
  if(prec[op]===1){
    const n=cmp(x,value(b));
    return {'=':!n,'<>':!!n,'<':n<0,'>':n>0,'<=':n<=0,'>=':n>=0}[op];
  }
  const n=num(x),m=num(value(b));
  if(op==='/'&&!m) fail(D);
  if(op==='^'&&!n&&m<=0) fail(m?D:N);
  return finite(op==='+'?n+m:op==='-'?n-m:op==='*'?n*m:op==='/'?n/m:n**m);
}
function solve(input){
  formulas=[];
  memo=[];
  const edges=[],ids=[];
  for(const line of input.split(/\r?\n/)){
    if(!line) continue;
    const [label,s]=line.split('\t'),[r,c]=coord(label),id=r*32+c;
    if(s[0]==='='){
      formulas[id]=parse(s.slice(1),edges[id]=[]);
      ids.push([id,label]);
    } else memo[id]=s[0]==="'"?s.slice(1):bool(s)??(/^-?\d+(\.\d+)?$/.test(s)?+s:s);
  }
  for(const [id] of ids)
    edges[id]=edges[id].flatMap(t=>[...cells(t)].filter(k=>k in formulas));
  for(const [id] of ids){
    const seen=new Set(edges[id]);
    for(const k of seen){
      if(seen.has(id)) break;
      edges[k].forEach(n=>seen.add(n));
    }
    if(seen.has(id)) memo[id]=['#CIRC!'];
  }
  let out='';
  for(const [id,label] of ids){
    const v=read(id,true);
    out+=label+'\t'+(typeof v==='string'?JSON.stringify(v):typeof v==='boolean'?str(v):v??0)+'\n';
  }
  return out;
}
const I=process.env.MAKEFUN_INPUT_DIR??'/input',O=process.env.MAKEFUN_OUTPUT_DIR??'/output';
for(const id of readdirSync(I).sort()){
  const values=solve(readFileSync(I+'/'+id+'/workbook.txt','utf8'));
  const dir=O+'/'+id;
  mkdirSync(dir,{recursive:true});
  writeFileSync(dir+'/values.txt',values);
}
