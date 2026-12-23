"""Second method for the minimum (python-chess, no shared code): eight Black programmes such that no
three White lines, whatever they are, refute all of them."""
import chess,itertools,sys
T=["d7d6 c7c6 e8d7","g7g6 b8c6 g8f6","g7g6 e7e6 e8e7","c7c6 d8c7 e8d8","g8h6 h6f5 f5d6","g7g6 f7f5 a7a5","d7d5 f7f5 e8f7","e7e6 f8e7 e8f8"]
def refuters(prog):
    """Shortest White move sequences after which the next move of the programme is illegal."""
    prog=[chess.Move.from_uci(m) for m in prog.split()];out=[]
    def go(b,k,pre):
        for w in list(b.legal_moves):
            b.push(w)
            if prog[k] not in b.legal_moves: out.append(pre+(w.uci(),))
            elif k+1<len(prog):
                b.push(prog[k]);go(b,k+1,pre+(w.uci(),));b.pop()
            b.pop()
    go(chess.Board(),0,());return out
def main(T):
    L=[refuters(t) for t in T]
    print([len(l) for l in L])
    lines=set(itertools.chain(*L));S=[set(l) for l in L]
    cov={frozenset(i for i in range(len(T)) if any(l[:k] in S[i] for k in range(1,4))) for l in lines}
    cov=[c for c in cov if not any(c<d for d in cov)]
    print(len(lines),"lines,",len(cov),"maximal sets of refuted programmes, largest",max(map(len,cov)))
    ok=all(len(frozenset().union(*c))<len(T) for c in itertools.combinations(cov,3))
    four=any(len(frozenset().union(*c))==len(T) for c in itertools.combinations(cov,4))
    print("no three lines refute all:",ok,"; four lines can:",four)
    for c in sorted(cov,key=len,reverse=True):print(sorted(c),end=' ')
main(T)
