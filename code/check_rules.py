"""Compare the rules written in Lean (KnightRaids/Rules.lean) with python-chess.

Counts of move sequences (perft) from positions rich in castling, en passant, promotions and pins,
and from positions of random games. Run `lake build perft` first, then `python3 code/check_rules.py`.
"""
import random, subprocess, sys
import chess

FENS = [
    (chess.STARTING_FEN, 3),
    ("r3k2r/p1ppqpb1/bn2pnp1/3PN3/1p2P3/2N2Q1p/PPPBBPPP/R3K2R w KQkq - 0 1", 3),
    ("8/2p5/3p4/KP5r/1R3p1k/8/4P1P1/8 w - - 0 1", 4),
    ("r3k2r/Pppp1ppp/1b3nbN/nP6/BBP1P3/q4N2/Pp1P2PP/R2Q1RK1 w kq - 0 1", 3),
    ("r2q1rk1/pP1p2pp/Q4n2/bbp1p3/Np6/1B3NBn/pPPP1PPP/R3K2R b KQ - 0 1", 3),
    ("rnbq1k1r/pp1Pbppp/2p5/8/2B5/8/PPP1NnPP/RNBQK2R w KQ - 1 8", 3),
    ("r4rk1/1pp1qppp/p1np1n2/2b1p1B1/2B1P1b1/P1NP1N2/1PP1QPPP/R4RK1 w - - 0 10", 2),
]


def perft(b, n):
    if n == 1:
        return b.legal_moves.count()
    s = 0
    for m in list(b.legal_moves):
        b.push(m)
        s += perft(b, n - 1)
        b.pop()
    return s


def encode(b, n):
    x = 0
    for q, p in b.piece_map().items():
        x += (p.piece_type + (0 if p.color else 8)) << (4 * q)
    c = b.castling_rights
    f = [chess.H1, chess.A1, chess.H8, chess.A8]
    # The Lean rules record the square crossed by the pawn after every double step.
    ep = 64 if b.ep_square is None else b.ep_square
    return " ".join(map(str, [x, int(b.turn)] + [int(bool(c >> q & 1)) for q in f] + [ep, n]))


cases = [(chess.Board(f), n) for f, n in FENS]
random.seed(2026)
for _ in range(400):
    b = chess.Board()
    for _ in range(random.randrange(4, 160)):
        l = list(b.legal_moves)
        if not l:
            break
        b.push(random.choice(l))
    if any(b.legal_moves):
        cases.append((b, 2))
exe = sys.argv[1] if len(sys.argv) > 1 else ".lake/build/bin/perft"
out = subprocess.run([exe], input="\n".join(encode(b, n) for b, n in cases) + "\n",
                     capture_output=True, text=True, check=True).stdout.split()
bad = 0
total = 0
for (b, n), got in zip(cases, out, strict=True):
    want = perft(b, n)
    total += want
    if want != int(got):
        bad += 1
        print("DIFFERENT", b.fen(), n, "python-chess", want, "Lean", got)
print(len(cases), "positions,", total, "sequences,", bad, "differences")
sys.exit(bad > 0)
