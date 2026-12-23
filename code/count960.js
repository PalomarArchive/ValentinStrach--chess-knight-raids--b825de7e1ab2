// Chess960: number of safe lists of two Black moves in each starting array, with the engine of
// chess960.js. Same task as count960.py, which uses python-chess; the two outputs are identical.
// usage: node code/count960.js [part parts]
const E=require('./chess960.js');
const key=s=>s.b.join()+'|'+s.c+'|'+s.e;
// positions after every White move, without repetition
const after=L=>{const M=new Map();for(const s of L)for(const a of E.coups(s)){const p=E.jouer(s,a);M.set(key(p),p)}return[...M.values()]};
// moves that are legal in all positions
const common=L=>{let c=E.coups(L[0]);for(let i=1;i<L.length&&c.length;i++)c=c.filter(m=>E.legal(L[i],m));return c};
// array number n, in the usual numbering of Chess960
function array(n){const t=Array(8).fill(0),free=()=>t.map((x,i)=>x?-1:i).filter(i=>i>=0);
 const N=[[0,1],[0,2],[0,3],[0,4],[1,2],[1,3],[1,4],[2,3],[2,4],[3,4]];
 t[2*(n%4)+1]=3;n>>=2;t[2*(n%4)]=3;n>>=2;t[free()[n%6]]=5;n=(n/6)|0;
 const l=free();t[l[N[n][0]]]=2;t[l[N[n][1]]]=2;const r=free();t[r[0]]=4;t[r[1]]=6;t[r[2]]=4;return t}
const p=+(process.argv[2]||0),q=+(process.argv[3]||1);
for(let n=p;n<960;n+=q){const t=array(n),first=after([E.depart9(t)]);let k=0;
 for(const m of common(first))k+=common(after(first.map(s=>E.jouer(s,m)))).length;
 console.log(n,t.map(x=>' PNBRQK'[x]).join(''),k)}
