"""Independent check of the Chess960 certificates with python-chess (no code shared with the search).

For each starting array: (1) every list of three Black moves is made illegal by one of the listed
White lines; (2) no smaller family of White lines, of any kind, refutes all the witness lists, so
that the size of the family is the exact minimum.
usage: check960.py certificates.jsonl [part parts]"""
import chess,itertools,json,sys

def setup(n):
    b=chess.Board.from_chess960_pos(n);b.clean_castling_rights();return b
def move(name):
    """A move is a pair (python-chess move, is it castling?). Castling is written king square, rook
    square, then "(castle)"; the flag separates it from a king move to the same square."""
    return chess.Move.from_uci(name[:4]),name.endswith("(castle)")
def legal(b,m):return b.is_legal(m[0]) and b.is_castling(m[0])==m[1]
def moves(b):return {(m,b.is_castling(m)) for m in b.legal_moves}
def survivors(start,lines):
    """Lists of three Black moves that stay legal against every line, for as long as it lasts."""
    out=[]
    def go(states,k,pre):
        t=[]
        for b,l in states:
            if k<len(l) and legal(b,l[k]):
                c=b.copy(stack=False);c.push(l[k][0]);t.append((c,l))
        if not t:out.append(pre);return
        common=set.intersection(*[moves(c) for c,_ in t])
        for m in common:
            if k==2:out.append(pre+[m]);continue
            u=[]
            for c,l in t:
                d=c.copy(stack=False);d.push(m[0]);u.append((d,l))
            go(u,k+1,pre+[m])
    go([(start.copy(),l) for l in lines],0,[]);return out
def refuters(start,prog):
    """Shortest White move sequences after which the next move of the list is illegal."""
    out=set()
    def go(b,k,pre):
        for w in moves(b):
            b.push(w[0])
            if not legal(b,prog[k]):out.add(pre+(w,))
            elif k<2:
                b.push(prog[k][0]);go(b,k+1,pre+(w,));b.pop()
            b.pop()
    go(start.copy(),0,());return out
def cover_exists(sets,n,k):
    """Exact search: do k of the sets cover 0..n-1?"""
    by=[[s for s in sets if i in s] for i in range(n)]
    def go(left,k):
        if not left:return True
        if k==0:return False
        i=min(left,key=lambda i:len(by[i]))
        return any(go(left-s,k-1) for s in by[i])
    return go(frozenset(range(n)),k)
def check(c):
    s=setup(c["n"]);name=s.board_fen().split("/")[-1]
    assert name==c["array"],(name,c["array"])
    P=lambda l:[move(x) for x in l.split()]
    ok1=not survivors(s,[P(l) for l in c["lines"]]) and len(c["lines"])==c["min"]
    W=[P(l) for l in c["witnesses"]]
    R=[refuters(s,p) for p in W]
    lines=set().union(*R)
    cov={frozenset(i for i,r in enumerate(R) if any(l[:k] in r for k in (1,2,3))) for l in lines}
    cov=[x for x in cov if not any(x<y for y in cov)]
    ok2=not cover_exists(cov,len(W),c["min"]-1)
    return ok1,ok2
if __name__=="__main__":
    p,q=(int(sys.argv[2]),int(sys.argv[3])) if len(sys.argv)>3 else (0,1)
    n=bad=0
    for i,l in enumerate(open(sys.argv[1])):
        if i%q!=p:continue
        c=json.loads(l);r=check(c);n+=1
        if r!=(True,True):bad+=1;print("FAILED",c["n"],r,flush=True)
        elif len(sys.argv)>4:print(c["n"],c["min"],"ok",flush=True)
    print(n,"arrays checked,",bad,"failures")
