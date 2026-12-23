// Chess960 rules on top of rules.js. Castling is coded king square -> rook square, flag 7.
const fs=require('fs');let src=fs.readFileSync(__dirname+'/rules.js','utf8');
src+=`
var K0=4,TR=7,TL=0;
var poser0=poser;
poser=function(b,m,e){ if((m>>12)===7){var a=m%64,z=(m>>6)%64,t=b[a]>0?1:-1,r=a-a%8,d=z>a;b[a]=0;b[z]=0;b[r+(d?6:2)]=6*t;b[r+(d?5:3)]=4*t;return} var k=Math.abs(b[m%64]);
 if(k===6){b[(m>>6)%64]=b[m%64];b[m%64]=0;return} poser0(b,m,e)};
roque=function(){return false};
function roque9(s,z){ var t=s.t,b=s.b,r=t===1?0:56,k=r+K0,d=z>k,bit=(d?1:2)*(t===1?1:4),i;
 if(z!==r+(d?TR:TL))return false;if(b[k]!==6*t||b[z]!==4*t||!(s.c&bit))return false;
 var kd=r+(d?6:2),td=r+(d?5:3),lo=Math.min(k,z,kd,td),hi=Math.max(k,z,kd,td);
 for(i=lo;i<=hi;i++)if(i!==k&&i!==z&&b[i]!==0)return false;
 var bb=b.slice();bb[k]=0;bb[z]=0; // king and rook do not hide each other
 for(i=Math.min(k,kd);i<=Math.max(k,kd);i++){var c=b.slice();c[k]=0;if(attaque(c,i,-t))return false}
 return true}
var bruts0=bruts;bruts=function(s){var o=bruts0(s),r=s.t===1?0:56;[TR,TL].forEach(function(f){if(roque9(s,r+f))o.push(coup(r+K0,r+f,7))});return o};
var legal0=legal;legal=function(s,m){if((m>>12)===7)return m%64===(s.t===1?0:56)+K0&&roque9(s,(m>>6)%64)&&sur(s,m);return legal0(s,m)};
function depart9(t){var b=new Int8Array(64),i;for(i=0;i<8;i++){b[i]=t[i];b[8+i]=1;b[48+i]=-1;b[56+i]=-t[i]}
 K0=t.indexOf(6);TL=t.indexOf(4);TR=t.lastIndexOf(4);PERD={};PERD[TL]=2;PERD[TR]=1;PERD[K0]=3;PERD[56+TL]=8;PERD[56+TR]=4;PERD[56+K0]=12;return{b:b,t:1,c:15,e:-1}}
`;
eval(src+';module.exports={depart9,coups,jouer,legal,lire,nomCase,bruts,echec,coup}');
const E=module.exports;
E.nom=m=>E.nomCase(m%64)+E.nomCase((m>>6)%64)+((m>>12)===7?'(castle)':'');
E.key=s=>{let k='';for(let i=0;i<64;i++)k+=String.fromCharCode(s.b[i]+70);return k+s.t+s.c+','+s.e};
E.avances=etats=>{const M=new Map();for(const s of etats)for(const a of E.coups(s)){const p=E.jouer(s,a);const k=E.key(p);if(!M.has(k))M.set(k,p)}return[...M.values()]};
E.array=n=>{const t=Array(8).fill(0);const N=[[0,1],[0,2],[0,3],[0,4],[1,2],[1,3],[1,4],[2,3],[2,4],[3,4]];t[2*(n%4)+1]=3;n>>=2;t[2*(n%4)]=3;n>>=2;let lib=()=>t.map((x,i)=>x?-1:i).filter(i=>i>=0);t[lib()[n%6]]=5;n=(n/6)|0;const l=lib();t[l[N[n][0]]]=2;t[l[N[n][1]]]=2;const r=lib();t[r[0]]=4;t[r[1]]=6;t[r[2]]=4;return t};
E.str=t=>t.map(x=>' PNBRQK'[x]).join('');
if(require.main===module){ // node chess960.js perft 518 100 …
 const pf=(s,d)=>d?E.coups(s).reduce((n,m)=>n+pf(E.jouer(s,m),d-1),0):1;
 for(const n of process.argv.slice(3)){const t=E.array(+n);console.log(n,E.str(t),[1,2,3,4].map(d=>pf(E.depart9(t),d)).join(' '))}}
