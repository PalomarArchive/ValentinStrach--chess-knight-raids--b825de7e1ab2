/-
Copyright (c) 2026 Valentin Strach. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KnightRaids.Moves

/-! Counts of positions, compared with python-chess by `code/check_rules.py`.
Reads lines `board white wk wq bk bq ep depth` (numbers) and prints one count for each. -/

@[expose] public section

open KnightRaids

def perft : Nat → Position → Nat
  | 0, _ => 1
  | 1, p => (moves p).length
  | n + 1, p => (moves p).foldl (fun s m => s + perft n (play p m)) 0

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    match (line.trimAscii.toString.splitOn " ").map String.toNat! with
    | [b, w, wk, wq, bk, bq, ep, n] =>
      IO.println (perft n ⟨b, w == 1, wk == 1, wq == 1, bk == 1, bq == 1, ep⟩)
    | _ => IO.println "?"
