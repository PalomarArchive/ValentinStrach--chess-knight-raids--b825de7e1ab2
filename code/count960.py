"""For each of the 960 starting arrays of Chess960, the number of lists of two Black moves that stay
legal whatever White plays (python-chess). usage: count960.py [part parts]"""
import sys
from check960 import setup,moves
def after(boards):
    """Positions after every White move, without repetition."""
    out={}
    for b in boards:
        for w in b.legal_moves:
            c=b.copy(stack=False);c.push(w);out.setdefault((c.board_fen(),c.castling_rights,c.ep_square),c)
    return list(out.values())
def common(boards):
    s=None
    for b in boards:
        s=moves(b) if s is None else s&moves(b)
        if not s:break
    return s
def two(n):
    first=after([setup(n)]);k=0
    for m in common(first):
        l=[]
        for b in first:
            c=b.copy(stack=False);c.push(m[0]);l.append(c)
        k+=len(common(after(l)))
    return k
if __name__=="__main__":
    p,q=map(int,sys.argv[1:3]) if len(sys.argv)>2 else (0,1)
    for n in range(p,960,q):print(n,setup(n).board_fen().split("/")[-1],two(n),flush=True)
