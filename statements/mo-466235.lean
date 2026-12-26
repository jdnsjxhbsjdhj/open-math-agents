import Mathlib

/- Transfinite five in a row, Maker version: only the first player can win, by completing a finite line, and the second player only blocks. The board C is an arbitrary set and Lines an arbitrary family of finite winning sets. WinIn n means that the first player, to move, forces a win within n of their own moves. Wins is the transfinite notion: the least set of positions closed under the game rules, so that its values may a priori be infinite ordinals. The theorem says that, at positions with infinitely many empty squares, the values are always finite, that each bounded win lives on a finite set of squares, that the second player has a reply preserving non winning, and that non winning is preserved at limit stages of play. The last clause records the five in a row instance on the integer lattice. -/
namespace OMA.S_mo_466235

variable {C : Type*}

def Free (M B : Set C) : Set C := (M ∪ B)ᶜ

def WinIn (Lines : Set (Finset C)) : ℕ → Set C → Set C → Prop
  | 0, _, _ => False
  | n + 1, M, B => ∃ a ∈ Free M B, (∃ L ∈ Lines, (L : Set C) ⊆ insert a M) ∨
      ∀ b ∈ Free (insert a M) B, WinIn Lines n (insert a M) (insert b B)

inductive Wins (Lines : Set (Finset C)) : Set C → Set C → Prop
  | now (M B : Set C) (a : C) (ha : a ∈ Free M B) (h : ∃ L ∈ Lines, (L : Set C) ⊆ insert a M) :
      Wins Lines M B
  | step (M B : Set C) (a : C) (ha : a ∈ Free M B)
      (h : ∀ b ∈ Free (insert a M) B, Wins Lines (insert a M) (insert b B)) : Wins Lines M B

def fiveLines : Set (Finset (ℤ × ℤ)) :=
  {L | ∃ p : ℤ × ℤ, ∃ d ∈ [((1 : ℤ), (0 : ℤ)), (0, 1), (1, 1), (1, -1)],
    L = (Finset.range 5).image (fun k : ℕ => p + (k : ℤ) • d)}

theorem main :
    (∀ (C : Type) (Lines : Set (Finset C)),
      (∀ M B : Set C, (Free M B).Infinite → (Wins Lines M B ↔ ∃ n, WinIn Lines n M B)) ∧
      (∀ (n : ℕ) (M B : Set C), (Free M B).Infinite → WinIn Lines n M B →
        ∃ S : Finset C, ∀ M' B' : Set C, M ∩ S ⊆ M' → B' ∩ S ⊆ B → (Free M' B').Infinite →
          WinIn Lines n M' B') ∧
      (∀ M B : Set C, ¬ Wins Lines M B → ∀ a ∈ Free M B,
        (∀ L ∈ Lines, ¬ (L : Set C) ⊆ insert a M) ∧
        ∃ b ∈ Free (insert a M) B, ¬ Wins Lines (insert a M) (insert b B)) ∧
      (∀ (T : Type) [Preorder T] [IsDirected T (· ≤ ·)] [Nonempty T] (M B : T → Set C),
        Monotone M → Monotone B → (Free (⋃ t, M t) (⋃ t, B t)).Infinite →
        (∀ t, ¬ Wins Lines (M t) (B t)) → ¬ Wins Lines (⋃ t, M t) (⋃ t, B t))) ∧
    (∀ M B : Set (ℤ × ℤ), M.Finite → B.Finite →
      (Wins fiveLines M B ↔ ∃ n, WinIn fiveLines n M B)) := by
  sorry

end OMA.S_mo_466235
