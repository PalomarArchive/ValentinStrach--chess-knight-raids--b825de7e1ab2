// Chess960: least number of White lines that refute every list of three Black moves.
// usage: node code/search960.js outdir [part parts] ; one file per array, existing files are kept.
//
// Loop: (a) choose a smallest family of lines refuting the witness lists found so far (exact set
// cover); (b) look for a list of three moves that survives this family; (c) if there is none, the
// family is optimal; otherwise add the list to the witnesses. At the end the witnesses are thinned
// out as long as they still require the same number of lines.
const E=require('./chess960.js'),fs=require('fs'),path=require('path');
const B=32768,B2=B*B; // a line of White is coded a + B b + B² c, with 0 for no move

// lists that no line of A refutes
function survivors(s0,A){const o=[];
 const rec=(states,k,pre)=>{const t=[];
  for(const[s,l]of states)if(k<l.length&&E.legal(s,l[k]))t.push([E.jouer(s,l[k]),l]);
  if(!t.length){o.push(pre);return}
  let c=E.coups(t[0][0]);for(let i=1;i<t.length;i++)c=c.filter(m=>E.legal(t[i][0],m));
  for(const m of c)if(k===2)o.push([...pre,m]);else rec(t.map(([s,l])=>[E.jouer(s,m),l]),k+1,[...pre,m])};
 rec(A.map(l=>[s0,l]),0,[]);return o}

// shortest lines that refute the list P
function refuters(s0,P){const L=[];
 const rec=(s,k,pre)=>{const w=k===0?1:k===1?B:B2;
  for(const a of E.coups(s)){const q=E.jouer(s,a),l=pre+a*w;if(!E.legal(q,P[k]))L.push(l);else if(k<2)rec(E.jouer(q,P[k]),k+1,l)}};
 rec(s0,0,0);return L}

const bits=x=>{let n=0;while(x){x&=x-1n;n++}return n};

// smallest family of lines meeting each of the given sets of lines
function cover(R){const M=new Map(),NR=R.length;
 R.forEach((S,i)=>{const b=1n<<BigInt(i);for(const l of S)M.set(l,(M.get(l)||0n)|b)});
 const u=new Map();
 for(const[l,x0]of M){let x=x0;if(l>=B)x|=M.get(l%B)||0n;if(l>=B2)x|=M.get(l%B2)||0n;if(!u.has(x))u.set(x,l)}
 const K=[...u.keys()].map(x=>[x,bits(x)]).sort((a,b)=>b[1]-a[1]),G=[];
 for(const[x,n]of K)if(!G.some(([y])=>(x&~y)===0n))G.push([x,n]);
 const by=[];for(let i=0;i<NR;i++)by.push(G.filter(([x])=>x>>BigInt(i)&1n).map(x=>x[0]));
 const rec=(r,k)=>{if(!r)return[];if(!k||G[0][1]*k<bits(r))return null;
  let b=null;for(let i=0;i<NR;i++)if(r>>BigInt(i)&1n)if(!b||by[i].length<b.length)b=by[i];
  for(const x of b){const s=rec(r&~x,k-1);if(s)return[u.get(x),...s]}return null};
 for(let k=1;;k++){const s=rec((1n<<BigInt(NR))-1n,k);if(s)return s.map(l=>[l%B,Math.floor(l/B)%B,Math.floor(l/B2)].filter(x=>x))}}

function solve(n){let seed=7;const rnd=k=>{seed=(seed*1103515245+12345)%2147483648;return seed%k};
 const t=E.array(n),s0=E.depart9(t),W=[],R=[];let A=[[E.coups(s0)[0]]];
 for(;;){const v=survivors(s0,A);if(!v.length)break;
  const C=[];for(let i=0;i<Math.min(6,v.length);i++){const q=v[rnd(v.length)].slice();while(q.length<3)q.push(q[0]);C.push([refuters(s0,q),q])}
  C.sort((a,b)=>a[0].length-b[0].length);
  for(const c of C.slice(0,2)){R.push(c[0]);W.push(c[1])}
  A=cover(R)}
 let keep=W.map((_,i)=>i);const enough=L=>L.length&&cover(L.map(i=>R[i])).length===A.length;
 for(let p=keep.length>>1;p>=1;p>>=1)for(let i=0;i+p<=keep.length;){const x=keep.slice(0,i).concat(keep.slice(i+p));if(enough(x))keep=x;else i+=p}
 const name=l=>l.map(E.nom).join(' ');
 return{n,array:E.str(t),min:A.length,lines:A.map(name),witnesses:keep.map(i=>name(W[i]))}}

const[,,dir,p='0',q='1']=process.argv;fs.mkdirSync(dir,{recursive:true});
for(let n=+p;n<960;n+=+q){const f=path.join(dir,n+'.json');if(!fs.existsSync(f))fs.writeFileSync(f,JSON.stringify(solve(n))+'\n')}
