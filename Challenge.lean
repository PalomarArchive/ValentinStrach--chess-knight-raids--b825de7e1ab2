/-
Copyright (c) 2026 Valentin Strach. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# Three moves of Black fixed in advance: statements

Black writes a list of moves before the game, White plays anything. Bo Cowgill proved in Lean
(December 2026, github.com/bocowgill/chess-delayed-information) that two moves can be guaranteed
legal and three cannot. This file states a short certificate for the second half, and its
optimality.

* `four_raids`: four fixed lines of White, all knight moves, refute every list of three moves.
* `safe_length_le_two`, `two_safe`: so a safe list has at most two moves, and e7–e6, Qd8–e7 is safe.
* `four_le_of_refutes_all`: no family of three lines of White does it, whatever the pieces used and
  however long the lines.

The rules come first, then the definitions `Safe` and `refutes`, then the statements.
-/

@[expose] public section

/-!
# The rules of chess, up to the legality of a single move

Squares are numbered `0 … 63` (`a1 = 0`, `b1 = 1`, …, `h1 = 7`, `a2 = 8`, …, `h8 = 63`).
Every rule deciding whether a move is legal is present: movement of the pieces, captures, double
pawn steps, en passant, promotion, castling with its rights, and safety of one's own king.
Draw rules play no role: they never change the legality of a move on the board.

All functions are computable, so that the kernel of Lean can evaluate them.
-/

namespace KnightRaids

/-- A piece code: `0` for an empty square, `1 … 6` for White's pawn, knight, bishop, rook, queen
and king, and `9 … 14` for the same pieces of Black. -/
abbrev Code := Nat

/-- Codes of kinds: `1` pawn, `2` knight, `3` bishop, `4` rook, `5` queen, `6` king. -/
def kind (c : Code) : Nat := Nat.mod c 8

/-- `true` stands for White and `false` for Black. -/
def isOf (white : Bool) (c : Code) : Bool :=
  match white with
  | true => Nat.ble 1 c && Nat.ble c 6
  | false => Nat.ble 9 c && Nat.ble c 14

/-- The code of the piece of a side and a kind. -/
def piece (white : Bool) (k : Nat) : Code :=
  match white with
  | true => k
  | false => 8 + k

/-- A board is written in base 16: the digit of weight `16 ^ q` is the code on square `q`. -/
abbrev Board := Nat

def get (b : Board) (q : Nat) : Code := Nat.mod (Nat.div b (Nat.pow 16 q)) 16

/-- Put the code `c` on square `q`. -/
def set (b : Board) (q : Nat) (c : Code) : Board := Nat.add (Nat.sub b (Nat.mul (get b q) (Nat.pow 16 q))) (Nat.mul c (Nat.pow 16 q))

def file (q : Nat) : Nat := Nat.mod q 8
def rank (q : Nat) : Nat := Nat.div q 8

/-- Distance between two numbers. -/
def dist (a b : Nat) : Nat := Nat.add (Nat.sub a b) (Nat.sub b a)


structure Move where
  src : Nat
  dst : Nat
  /-- Kind chosen for a promotion, `0` if the move is not a promotion. -/
  promo : Nat := 0
  deriving DecidableEq, Repr

structure Position where
  board : Board
  /-- `true` if White is to move. -/
  white : Bool
  /-- Castling rights: White king side, White queen side, Black king side, Black queen side. -/
  wk : Bool
  wq : Bool
  bk : Bool
  bq : Bool
  /-- Square crossed by a pawn that has just made a double step, or `64`. -/
  ep : Nat

/-- The squares `a + d, a + 2d, …`, `n` of them, are empty. The step is `d = up - down`. -/
def clearRun (b : Board) (up down : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, a => Nat.beq (get b (a + up - down)) 0 && clearRun b up down n (a + up - down)

/-- On a common line (row, column or diagonal), the squares strictly between `x` and `y` are
empty. A step changes the file by `0, 1` or `-1` and the rank by `0, 1` or `-1`. -/
def clearBetween (b : Board) (x y : Nat) : Bool :=
  let df := dist (file x) (file y)
  let dr := dist (rank x) (rank y)
  let up := cond (Nat.blt (file x) (file y)) 1 0 + cond (Nat.blt (rank x) (rank y)) 8 0
  let down := cond (Nat.blt (file y) (file x)) 1 0 + cond (Nat.blt (rank y) (rank x)) 8 0
  clearRun b up down (max df dr - 1) x

def sameLine (x y : Nat) : Bool := Nat.beq (file x) (file y) || Nat.beq (rank x) (rank y)
def sameDiagonal (x y : Nat) : Bool :=
  Nat.beq (dist (file x) (file y)) (dist (rank x) (rank y))

/-- `y` is one rank ahead of `x` for the given side. -/
def ahead (white : Bool) (x y : Nat) : Bool :=
  match white with
  | true => Nat.beq (rank y) (rank x + 1)
  | false => Nat.beq (rank x) (rank y + 1)

/-- The piece `c`, standing on `x`, attacks the square `y ≠ x`. -/
def attacks (b : Board) (c : Code) (x y : Nat) : Bool :=
  match kind c with
  | 1 => Nat.beq (dist (file x) (file y)) 1 && ahead (Nat.ble c 6) x y
  | 2 => Nat.beq (dist (file x) (file y) * dist (rank x) (rank y)) 2
  | 3 => sameDiagonal x y && clearBetween b x y
  | 4 => sameLine x y && clearBetween b x y
  | 5 => (sameDiagonal x y || sameLine x y) && clearBetween b x y
  | 6 => Nat.ble (dist (file x) (file y)) 1 && Nat.ble (dist (rank x) (rank y)) 1
  | _ => false

/-- `f` holds for some number below `n`. -/
def anyBelow (f : Nat → Bool) (n : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) false (fun k rest => f k || rest) n

/-- Some piece of the given side attacks the square `y`. -/
def attacked (b : Board) (white : Bool) (y : Nat) : Bool :=
  anyBelow (fun x => isOf white (get b x) && (!Nat.beq x y && attacks b (get b x) x y)) 64

/-- The king of the given side is attacked. -/
def inCheck (b : Board) (white : Bool) : Bool :=
  anyBelow (fun k => Nat.beq (get b k) (piece white 6) && attacked b (!white) k) 64

/-- First square of the back rank of a side. -/
def home (white : Bool) : Nat := cond white 0 56

/-- Castling, except for the safety of the final square, checked by `legal`. -/
def castles (p : Position) (m : Move) : Bool :=
  let h := home p.white
  let free q := Nat.beq (get p.board (h + q)) 0
  let safe q := !attacked p.board (!p.white) (h + q)
  Nat.beq m.src (h + 4) && Nat.beq (get p.board (h + 4)) (piece p.white 6) &&
  ((Nat.beq m.dst (h + 6) && cond p.white p.wk p.bk &&
      Nat.beq (get p.board (h + 7)) (piece p.white 4) && free 5 && free 6 && safe 4 && safe 5) ||
   (Nat.beq m.dst (h + 2) && cond p.white p.wq p.bq &&
      Nat.beq (get p.board h) (piece p.white 4) && free 1 && free 2 && free 3 && safe 4 && safe 3))

/-- A pawn move without capture: one step, or two steps from the initial rank. -/
def pawnPush (p : Position) (m : Move) : Bool :=
  Nat.beq (file m.src) (file m.dst) && Nat.beq (get p.board m.dst) 0 &&
  (ahead p.white m.src m.dst ||
    (Nat.beq (rank m.src) (cond p.white 1 6) && Nat.beq (rank m.dst) (cond p.white 3 4) &&
      clearBetween p.board m.src m.dst))

/-- A pawn capture, ordinary or en passant. -/
def pawnTake (p : Position) (m : Move) : Bool :=
  Nat.beq (dist (file m.src) (file m.dst)) 1 && ahead p.white m.src m.dst &&
  (isOf (!p.white) (get p.board m.dst) || Nat.beq m.dst p.ep)

/-- The choice of promotion: a knight, bishop, rook or queen exactly when a pawn reaches the last
rank. -/
def promoOk (p : Position) (m : Move) : Bool :=
  cond (Nat.beq (kind (get p.board m.src)) 1 && Nat.beq (rank m.dst) (cond p.white 7 0))
    (Nat.ble 2 m.promo && Nat.ble m.promo 5) (Nat.beq m.promo 0)

/-- The board after a move. -/
def moveBoard (p : Position) (m : Move) : Board :=
  let c := get p.board m.src
  let b := set (set p.board m.src 0) m.dst (cond (Nat.beq m.promo 0) c (piece p.white m.promo))
  let h := home p.white
  match kind c with
  | 1 => cond (Nat.beq m.dst p.ep && !Nat.beq (file m.src) (file m.dst))
      (set b (8 * rank m.src + file m.dst) 0) b
  | 6 => cond (Nat.beq (dist (file m.src) (file m.dst)) 2)
      (cond (Nat.blt m.src m.dst)
        (set (set b (h + 7) 0) (h + 5) (piece p.white 4))
        (set (set b h 0) (h + 3) (piece p.white 4))) b
  | _ => b

/-- The rules of movement, without the safety of one's own king. -/
def pseudoLegal (p : Position) (m : Move) : Bool :=
  let c := get p.board m.src
  Nat.blt m.src 64 && Nat.blt m.dst 64 && isOf p.white c && !Nat.beq m.src m.dst &&
  !isOf p.white (get p.board m.dst) && !Nat.beq (kind (get p.board m.dst)) 6 && promoOk p m &&
  (match kind c with
    | 1 => pawnPush p m || pawnTake p m
    | 6 => attacks p.board c m.src m.dst || castles p m
    | _ => attacks p.board c m.src m.dst)

/-- A move is legal if it follows the rules of movement and does not leave one's king attacked. -/
def legal (p : Position) (m : Move) : Bool :=
  pseudoLegal p m && !inCheck (moveBoard p m) p.white

/-- The position after a move. A castling right is lost as soon as something leaves or reaches the
initial square of the king or of the rook. -/
def play (p : Position) (m : Move) : Position :=
  let untouched q := !Nat.beq m.src q && !Nat.beq m.dst q
  { board := moveBoard p m
    white := !p.white
    wk := p.wk && untouched 4 && untouched 7
    wq := p.wq && untouched 4 && untouched 0
    bk := p.bk && untouched 60 && untouched 63
    bq := p.bq && untouched 60 && untouched 56
    ep := cond (Nat.beq (kind (get p.board m.src)) 1 && Nat.beq (dist (rank m.src) (rank m.dst)) 2)
      ((m.src + m.dst) / 2) 64 }

/-- The initial position: ranks 8 to 1 are read from left to right, each one from `h` to `a`. -/
def initial : Position :=
  { board := 0xCABEDBAC_99999999_00000000_00000000_00000000_00000000_11111111_42365324
    white := true, wk := true, wq := true, bk := true, bq := true, ep := 64 }



/-! ## Lists of moves fixed before the game, and lines of White that refute them -/

/-- `ms` is a list of replies fixed in advance, and `p` a position where the opponent is to move.
The list is *safe* if each reply is legal at its turn, whatever legal moves the opponent plays. -/
def Safe : Position → List Move → Prop
  | _, [] => True
  | p, m :: ms => ∀ w, legal p w = true →
      legal (play p w) m = true ∧ Safe (play (play p w) m) ms

/-- The line `ws`, itself fixed in advance, refutes the list `ms`: played against it, all moves
are legal on both sides up to a move of `ws` after which the next move of `ms` is illegal. -/
def refutes : Position → List Move → List Move → Bool
  | p, w :: ws, m :: ms =>
      legal p w && (!legal (play p w) m || refutes (play (play p w) m) ws ms)
  | _, _, _ => false

/-- A move given by its two squares, as in `mv 1 18` for b1–c3. -/
def mv (a b : Nat) : Move := ⟨a, b, 0⟩

/-- The four raids: Nc3–Nd5–Nf6, Na3–Nb5–Nd6, Nf3–Nd4–Ne6 and Nf3–Ne5–Nc6. -/
def raids : List (List Move) :=
  [[mv 1 18, mv 18 35, mv 35 45],
   [mv 1 16, mv 16 33, mv 33 43],
   [mv 6 21, mv 21 27, mv 27 44],
   [mv 6 21, mv 21 36, mv 36 42]]


/-- **Four raids.** Every list of three replies is refuted by one of the four raids. -/
theorem four_raids (ms : List Move) (len : ms.length = 3) :
    ∃ r ∈ raids, refutes initial r ms = true := by
  sorry

/-- No safe list has more than two replies. -/
theorem safe_length_le_two (ms : List Move) (h : Safe initial ms) : ms.length ≤ 2 := by
  sorry

/-- The list e7–e6, Qd8–e7 is safe. -/
theorem two_safe : Safe initial [mv 52 44, mv 59 52] := by
  sorry

/-- **Four is the minimum.** If every list of three replies is refuted by one of the lines of a
family, the family has at least four lines. The lines are arbitrary: any pieces, any length. -/
theorem four_le_of_refutes_all (lines : List (List Move))
    (h : ∀ ms : List Move, ms.length = 3 → ∃ r ∈ lines, refutes initial r ms = true) :
    4 ≤ lines.length := by
  sorry

end KnightRaids
