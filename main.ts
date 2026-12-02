import {readFileSync as read,writeFileSync as write,readdirSync as list,mkdirSync as mkdir} from 'node:fs'

const [D,V,R,U,A,N,C]='#DIV/0! #VALUE! #REF! #NAME? #N/A #NUM! #CIRC!'.split(' ').map(Symbol)
const err=x=>typeof x==='symbol', bool=x=>x?'TRUE':'FALSE'
const num=x=>{
 if(typeof x!=='string')return err(x)?x:+x
 const m=x.match(/^\s*([+-]?(?:\d+\.?\d*|\.\d+)(?:e[+-]?\d+)?)\s*(%?)\s*$/i)
 return m?+m[1]/(m[2]?100:1):V
}
const str=x=>x===null?'':typeof x==='number'?String(+x.toPrecision(15)):typeof x==='boolean'?bool(x):x
const yes=x=>typeof x==='string'?({TRUE:true,FALSE:false}[x.toUpperCase()]??V):err(x)?x:(+x!==0)
const rank=x=>typeof x==='number'?0:typeof x==='string'?1:2
const zero=x=>[0,'',false][rank(x)]
function cmp(x,y){
 if(x===null)x=zero(y)
 if(y===null)y=zero(x)
 const d=rank(x)-rank(y)
 if(d)return Math.sign(d)
 if(typeof x==='string'){x=x.toLowerCase();y=y.toLowerCase()}
 return x<y?-1:x>y?1:0
}
const fin=x=>isFinite(x)?x:N
const lex=/\s*((\$?[A-Z]\$?[1-9]\d{0,2}(?::\$?[A-Z]\$?[1-9]\d{0,2})?)(?![\w.(])|\d+(?:\.\d+)?|"(?:[^"]|"")*"|[A-Za-z_][\w.]*|<>|<=|>=|[-+*/^&=<>%(),])/y
const prec=['= <> < > <= >=','&','+ -','* /','^'].map(s=>s.split(' '))
const pos=s=>[s.charCodeAt(0)-64,+s.slice(1)]
const key=(c,r)=>r*32+c
function parse(s,ds){
 const t=[]
 lex.lastIndex=0
 for(let m;(m=lex.exec(s));){
  if(!m[2]){t.push(m[1]);continue}
  const [p,q]=m[2].replaceAll('$','').split(':').map(pos)
  const [c,r]=p,[d,y]=q??p
  const b=[q?'g':'r',min(c,d),min(r,y),max(c,d),max(r,y)]
  ds.push(b);t.push(b)
 }
 let i=0
 function atom(){
  const w=t[i++]
  if(Array.isArray(w))return w
  if(w==='-'||w==='+')return ['u',w,atom()]
  if(w==='('){const x=expr();i++;return x}
  if(w[0]==='"')return w.slice(1,-1).replaceAll('""','"')
  if(/^\d/.test(w))return +w
  const f=w.toUpperCase()
  if(t[i]!=='(')return f==='TRUE'||(f==='FALSE'?false:U)
  const a=['f',f]
  i++
  if(t[i]!==')')do{a.push(expr())}while(t[i++]===',')
  else i++
  return a
 }
 function expr(k=0){
  let x=k===5?atom():expr(k+1)
  if(k===5)while(t[i]==='%')x=['u',t[i++],x]
  else while(prec[k].includes(t[i]))x=['b',t[i++],x,expr(k+1)]
  return x
 }
 return expr()
}
const {floor,min,max,trunc,pow}=Math
function serial(y,m,d){
 const t=y*12+(m-1)
 y=floor(t/12)
 m=t-y*12+1
 if(m<=2)y--
 const e=floor(y/400),a=y-e*400
 const z=e*146097+(a*365+floor(a/4)-floor(a/100)+floor((153*(m+(m>2?-3:9))+2)/5))-719468
 return z+(d-1)+25569
}
const bad=x=>x<61||x>2958465
const box=x=>Array.isArray(x)&&'rg'.includes(x[0])
function look(x,a,t){
 let j=-1
 for(let i=0;i<a.length;i++){
  const y=a[i]
  if(y===null||typeof x!==typeof y)continue
  const d=cmp(y,x)
  if(t===0){if(!d)return i}
  else if(t===1?d<=0:d>=0)j=i
  else break
 }
 return j
}
function solve(text){
const cells=new Map,fs=[]
for(const line of text.split('\n')){
 if(!line)continue
 const i=line.indexOf('\t'),r=line.slice(0,i),s=line.slice(i+1),[c,y]=pos(r),f={r,c,y}
 cells.set(key(c,y),f)
 if(s[0]==='='){f.d=[];f.a=parse(s.slice(1),f.d);fs.push(f)}
 else f.v=s[0]==="'"?s.slice(1):s==='TRUE'?true:s==='FALSE'?false:/^-?\d+(\.\d+)?$/.test(s)?+s:s
}
let n=0
const stack=[]
function visit(f){
 f.i=f.l=++n
 stack.push(f)
 f.on=true
 let self=false
 for(const [,c,r,d,s] of f.d)for(const g of fs){
  if(g.c<c||g.c>d||g.y<r||g.y>s)continue
  if(g===f)self=true
  if(!g.i){visit(g);f.l=min(f.l,g.l)}
  else if(g.on)f.l=min(f.l,g.i)
 }
 if(f.l===f.i){
  const cycle=self||stack.at(-1)!==f
  let g
  do{g=stack.pop();g.on=false;if(cycle)g.v=C}while(g!==f)
 }
}
for(const f of fs)if(!f.i)visit(f)
const get=(c,r,f=cells.get(key(c,r)))=>f?(f.v??=ev(f.a)??0):null
function* vals([,c,r,d,s]){
 for(let y=r;y<=s;y++)for(let x=c;x<=d;x++)yield get(x,y)
}
function call(f,a){
 const l=a.length,ok=(x,y=x)=>l>=x&&l<=y,at=i=>ev(a[i]),int=i=>{
  const x=num(at(i))
  return err(x)?x:trunc(x)
 }
 let x,y,z,q
 if(['SUM','AVERAGE','MIN','MAX','COUNT','CONCAT'].includes(f)){
  let s=f==='CONCAT'?'':0,n=0
  for(const b of a){
   const r=box(b)
   for(let v of r?vals(b):[ev(b)]){
    if(f==='COUNT'){
     if(typeof v==='number'||!r&&v!==null&&!err(num(v)))n++
     continue
    }
    if(r&&typeof v!=='number'&&!err(v)&&f!=='CONCAT')continue
    v=f==='CONCAT'?str(v):num(v)
    if(err(v))return v
    if(f==='MIN'||f==='MAX'){if(!n||(f==='MIN'?v<s:v>s))s=v}
    else s+=v
    n++
   }
  }
  return f==='COUNT'?n:f==='AVERAGE'?n?fin(s/n):D:f==='SUM'?fin(s):s
 }
 switch(f){
 case 'IF':
  if(!ok(2,3))return V
  x=yes(at(0))
  return err(x)?x:x?at(1):l===3?at(2):false
 case 'INDEX':{
  if(!ok(2,3)||!box(q=a[0]))return V
  const [,c,r,d,s]=q
  x=int(1)
  if(err(x))return x
  y=l===3?int(2):1
  if(err(y))return y
  if(l===2&&r===s&&c<d){y=x;x=1}
  return x<1||y<1?V:x>s-r+1||y>d-c+1?R:get(c+y-1,r+x-1)
 }
 case 'MATCH':case 'VLOOKUP':{
  const v=f==='VLOOKUP'
  if(!ok(2+v,3+v))return V
  x=at(0)
  if(err(x??A))return x??A
  if(!box(q=a[1]))return V
  const [,c,r,d,s]=q
  y=l>=3?int(2):1
  if(err(y))return y
  if(!v)return c!==d&&r!==s?A:(look(x,[...vals(q)],Math.sign(y))+1||A)
  z=l===4?yes(at(3)):true
  if(err(z))return z
  if(y<1||y>d-c+1)return y<1?V:R
  const k=look(x,[...vals(['g',c,r,c,s])],+z)
  return k<0?A:get(c+y-1,r+k)
 }
 case 'LEN':case 'LEFT':case 'RIGHT':
  if(!ok(1,1+(f!=='LEN')))return V
  x=str(at(0))
  if(err(x))return x
  if(f==='LEN')return x.length
  y=l===2?int(1):1
  return err(y)?y:y<0?V:f==='LEFT'?x.slice(0,y):y?x.slice(-y):''
 case 'DATE':
  if(!ok(3))return V
  x=int(0);if(err(x))return x
  y=int(1);if(err(y))return y
  z=int(2);if(err(z))return z
  if(x<1900||x>9999)return N
  x=serial(x,y,z)
  return bad(x)?N:x
 case 'YEAR':case 'MONTH':case 'DAY':
  if(!ok(1))return V
  x=num(at(0))
  if(err(x))return x
  if(bad(x=floor(x)))return N
  y=new Date((x-25569)*864e5)
  return f==='YEAR'?y.getUTCFullYear():f==='MONTH'?y.getUTCMonth()+1:y.getUTCDate()
 default:return U
 }
}
function ev(t){
 if(!Array.isArray(t))return t
 const [k,o,a,b]=t
 if(k==='r')return get(o,a)
 if(k==='g')return V
 if(k==='f')return call(o,t.slice(2))
 if(k==='u'){
  const v=ev(a)
  if(o==='+')return v
  const x=num(v)
  return err(x)?x:o==='%'?x/100:x===0?0:-x
 }
 const f=o==='&'?str:prec[0].includes(o)?x=>x:num
 const x=f(ev(a))
 if(err(x))return x
 const y=f(ev(b))
 if(err(y))return y
 switch(o){
 case '+':return fin(x+y)
 case '-':return fin(x-y)
 case '*':return fin(x*y)
 case '/':return y===0?D:fin(x/y)
 case '^':return x===0&&y<=0?y===0?N:D:fin(pow(x,y))
 case '&':return x+y
 default:{
  const d=cmp(x,y)
  return o==='='?d===0:o==='<>'?d!==0:o==='<'?d<0:o==='>'?d>0:o==='<='?d<=0:d>=0
 }
 }
}
return fs.map(f=>f.r+'\t'+fmt(get(f.c,f.y))+'\n').join('')
}
const fmt=v=>err(v)?v.description:typeof v==='string'?JSON.stringify(v):typeof v==='boolean'?bool(v):v
const {MAKEFUN_INPUT_DIR:I='/input',MAKEFUN_OUTPUT_DIR:O='/output'}=process.env
for(const id of list(I).sort()){
 const p=O+'/'+id
 mkdir(p,{recursive:true})
 write(p+'/values.txt',solve(read(I+'/'+id+'/workbook.txt','utf8')))
}
