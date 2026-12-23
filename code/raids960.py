"""In which starting arrays of Chess960 do the four raids themselves refute every list of three moves?
(They need White knights on b1 and g1.)"""
from check960 import setup,survivors,move
R=["b1c3 c3d5 d5f6","b1a3 a3b5 b5d6","g1f3 f3d4 d4e6","g1f3 f3e5 e5c6"]
R=[[move(x) for x in l.split()] for l in R]
for n in range(960):
    s=setup(n);r=s.board_fen().split("/")[-1]
    if r[1]+r[6]=="NN":print(n,r,"yes" if not survivors(s,R) else "no")
