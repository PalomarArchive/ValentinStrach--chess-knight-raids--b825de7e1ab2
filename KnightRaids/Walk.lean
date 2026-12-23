/-
Copyright (c) 2026 Valentin Strach. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KnightRaids.Moves

/-!
# Which lists can one line of White refute together?

Several lists of replies are followed at the same time through every line of White. For each line
we record the numbers of the lists it refutes, and check that they fit in one of the given groups.
-/

@[expose] public section

namespace KnightRaids

/-- A list still followed: its number, the position, and the replies to come. -/
structure State where
  num : Nat
  pos : Position
  todo : List Move

/-- The numbers in `l` all belong to one of the groups. -/
def fits (groups : List (List Nat)) (l : List Nat) : Bool :=
  groups.any fun g => l.all fun i => g.contains i

/-- Lists refuted by the move `w`. -/
def struck (w : Move) (ss : List State) : List Nat :=
  ss.filterMap fun s => match s.todo with
    | [] => none
    | m :: _ => cond (legal s.pos w && !legal (play s.pos w) m) (some s.num) none

/-- Lists that go on after the move `w` and the reply. A list with no more reply is dropped. -/
def goOn (w : Move) (ss : List State) : List State :=
  ss.filterMap fun s => match s.todo with
    | m :: k :: ms => cond (legal s.pos w && legal (play s.pos w) m)
        (some ⟨s.num, play (play s.pos w) m, k :: ms⟩) none
    | _ => none

/-- Moves legal for one of the lists at least, without repetition. -/
def options : List State → List Move
  | [] => []
  | s :: ss => let l := options ss
    (moves s.pos).foldr (fun m r => cond (l.contains m) r (m :: r)) l

/-- After `n` more moves of White at most, the lists refuted always fit in one of the groups. -/
def walk (groups : List (List Nat)) : Nat → List State → List Nat → Bool
  | 0, ss, done => fits groups (ss.map State.num ++ done)
  | n + 1, ss, done => fits groups (ss.map State.num ++ done) ||
      (fits groups done && (options ss).all fun w =>
        walk groups n (goOn w ss) (struck w ss ++ done))

theorem mem_foldr {l : List Move} {m : Move} :
    ∀ {k : List Move}, m ∈ k ∨ m ∈ l →
      m ∈ k.foldr (fun m r => cond (l.contains m) r (m :: r)) l
  | [], h => by simpa using h
  | a :: k, h => by
    rw [List.foldr_cons]
    by_cases ha : m = a
    · subst ha
      cases c : l.contains m with
      | true => exact mem_foldr (.inr (List.contains_iff_mem.mp c))
      | false => exact List.mem_cons_self
    · have : m ∈ k ∨ m ∈ l := by simpa [ha] using h
      cases l.contains a with
      | true => exact mem_foldr this
      | false => exact List.mem_cons_of_mem _ (mem_foldr this)

theorem mem_options : ∀ {ss : List State} {s : State} {m : Move}, s ∈ ss →
    legal s.pos m = true → m ∈ options ss
  | t :: ss, s, m, hs, h => by
    rw [options]
    refine mem_foldr ?_
    rcases List.mem_cons.mp hs with rfl | hs
    · exact .inl (mem_moves h)
    · exact .inr (mem_options hs h)

theorem fits_iff {groups : List (List Nat)} {l : List Nat} :
    fits groups l = true ↔ ∃ g ∈ groups, ∀ i ∈ l, i ∈ g := by
  simp [fits]

theorem walk_sound {groups : List (List Nat)} : ∀ {n : Nat} {ss : List State} {done : List Nat},
    walk groups n ss done = true → ∀ ws : List Move, ∃ g ∈ groups, (∀ i ∈ done, i ∈ g) ∧
      ∀ s ∈ ss, refutes s.pos ws s.todo = true → s.num ∈ g := by
  -- All numbers together fit in a group.
  have easy : ∀ {ss : List State} {done : List Nat} (ws : List Move),
      fits groups (ss.map State.num ++ done) = true → ∃ g ∈ groups, (∀ i ∈ done, i ∈ g) ∧
        ∀ s ∈ ss, refutes s.pos ws s.todo = true → s.num ∈ g := by
    intro ss done ws h
    obtain ⟨g, hg, all⟩ := fits_iff.mp h
    exact ⟨g, hg, fun i hi => all i (List.mem_append.mpr (.inr hi)), fun s hs _ =>
      all _ (List.mem_append.mpr (.inl (List.mem_map_of_mem hs)))⟩
  intro n
  induction n with
  | zero => exact fun h ws => easy ws h
  | succ n ih =>
    intro ss done h ws
    rw [walk, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h, all⟩
    · exact easy ws h
    -- If the line refutes nothing, any group containing `done` is suitable.
    have nothing : (∀ s ∈ ss, refutes s.pos ws s.todo = false) → ∃ g ∈ groups,
        (∀ i ∈ done, i ∈ g) ∧ ∀ s ∈ ss, refutes s.pos ws s.todo = true → s.num ∈ g := by
      intro no
      obtain ⟨g, hg, d⟩ := fits_iff.mp h
      exact ⟨g, hg, d, fun s hs r => by rw [no s hs] at r; contradiction⟩
    cases ws with
    | nil => exact nothing fun s _ => by simp [refutes]
    | cons w ws =>
      by_cases mem : w ∈ options ss
      · obtain ⟨g, hg, d, rest⟩ := ih (List.all_eq_true.mp all w mem) ws
        refine ⟨g, hg, fun i hi => d i (List.mem_append.mpr (.inr hi)), fun s hs r => ?_⟩
        obtain ⟨i, p, todo⟩ := s
        cases todo with
        | nil => simp [refutes] at r
        | cons m ms =>
          simp only [refutes, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at r
          obtain ⟨l, r⟩ := r
          cases e : legal (play p w) m with
          | false =>
            refine d i (List.mem_append.mpr (.inl ?_))
            exact List.mem_filterMap.mpr ⟨_, hs, by simp [l, e]⟩
          | true =>
            have r := r.resolve_left (by simp [e])
            cases ms with
            | nil => cases ws <;> simp [refutes] at r
            | cons k ms =>
              exact rest ⟨i, play (play p w) m, k :: ms⟩
                (List.mem_filterMap.mpr ⟨_, hs, by simp [l, e]⟩) r
      · refine nothing fun s hs => ?_
        have l : legal s.pos w = false := by
          cases l : legal s.pos w with
          | false => rfl
          | true => exact absurd (mem_options hs l) mem
        cases e : s.todo <;> simp [refutes, l]

end KnightRaids
