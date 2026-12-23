"""The twelve arrays of Chess960 where not even two moves are guaranteed: queen on a1, bishop on b1
and king on g1, or the mirror image. The same four lines of White, two moves long, refute every list
of two Black moves in the first six arrays, and their mirror images in the other six."""
import chess
from check960 import setup,legal,moves,move
arrays=[n for n in range(960) if (lambda r:(r[:2]=="QB" and r[6]=="K") or (r[6:]=="BQ" and r[1]=="K"))(setup(n).board_fen().split("/")[-1])]
def survivors2(start,lines):
    states=[]
    for l in lines:
        assert legal(start,l[0]);b=start.copy();b.push(l[0][0]);states.append((b,l))
    out=[]
    for m in set.intersection(*[moves(b) for b,_ in states]):
        t=[]
        for b,l in states:
            c=b.copy();c.push(m[0])
            if legal(c,l[1]):c.push(l[1][0]);t.append(c)
        if not t:out.append((m,));continue
        out+=[(m,x) for x in set.intersection(*[moves(c) for c in t])]
    return out
if __name__=="__main__":
    print(len(arrays),arrays)
    for n in arrays:
        s=setup(n);r=s.board_fen().split("/")[-1]
        L=["c2c4 b1h7","b2b4 a1g7","b2b4 a1h8","a2a4 a1a2"]
        if r[0]=="R":L=[l.translate(str.maketrans("abcdefgh","hgfedcba")) for l in L]
        print(n,r,L,"lists left:",[" ".join(x[0].uci() for x in y) for y in survivors2(s,[[move(x) for x in l.split()] for l in L])])
