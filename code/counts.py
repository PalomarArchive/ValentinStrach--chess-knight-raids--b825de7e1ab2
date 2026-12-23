"""Counts for the usual starting position (python-chess, 1 to 2 minutes).

* the four raids: numbers of lists of 1, 2, 3 Black moves still legal against all four;
* lists of two moves safe before the game (173);
* after 1.e4 seen by Black: safe lists of two moves (227) and of three moves (1)."""
import chess
from check960 import survivors, move, moves
from count960 import after, common

RAIDS=["b1c3 c3d5 d5f6","b1a3 a3b5 b5d6","g1f3 f3d4 d4e6","g1f3 f3e5 e5c6"]

def safe(black,n):
    """Safe lists of n moves; `black` holds the possible positions, Black to move."""
    out=[]
    for m in common(black):
        if n==1:out.append((m[0].uci(),));continue
        l=[]
        for b in black:
            c=b.copy(stack=False);c.push(m[0]);l.append(c)
        out+=[(m[0].uci(),)+r for r in safe(after(l),n-1)]
    return out

if __name__=="__main__":
    s=chess.Board()
    print("lists of three moves left by the four raids:",len(survivors(s,[[move(x) for x in l.split()] for l in RAIDS])))
    print("safe lists of two moves:",len(safe(after([s]),2)))
    s.push_uci("e2e4")
    print("after 1.e4, two moves:",len(safe([s],2)))
    print("after 1.e4, three moves:",safe([s],3))
