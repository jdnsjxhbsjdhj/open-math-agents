import Mathlib

/-!
# Periodicity in the cumulative hierarchy

Source: https://mathoverflow.net/questions/469841
Credit: @Cameron-Lyons

The first question asks for a parity phenomenon at the low levels. We
exhibit one for reducibility by reindexing. Begin with ordinary renaming
of the entries of finite sets, then take inverse image at every power set.
The trace records membership on the coordinates fixed by all renamings.

On odd levels countable families with common trace have an upper bound,
and conversely. On even levels every trace class contains an infinite
pairwise incompatible family. This includes the hereditarily finite level.
We include an identification respecting membership with the actual ranks.
The separate question about determinacy is not assumed or addressed.
-/

namespace OMA.S_mo_469841

/-- The elements of the actual rank of height omega plus n. -/
abbrev RankLevel (n : ℕ) :=
  {x : ZFSet.{0} // x ∈ ZFSet.vonNeumann (Ordinal.omega0 + n)}

abbrev HF := RankLevel 0

/-- Coordinates for the tower. A hereditarily finite set is a finite
set of hereditarily finite objects. -/
def Level : ℕ → Type 1
  | 0 => Finset HF
  | n + 1 => Set (Level n)

def RepresentsRanks : Prop :=
  ∃ b : (n : ℕ) → Level n ≃ RankLevel n,
    (∀ (x : HF) (A : Finset HF), x.val ∈ (b 0 A).val ↔ x ∈ A) ∧
    ∀ (n : ℕ) (x : Level n) (A : Set (Level n)),
      (b n x).val ∈ (b (n + 1) A).val ↔ x ∈ A

noncomputable def change : (n : ℕ) → (HF → HF) → Level n → Level n
  | 0, f => by classical exact fun s : Finset HF => s.image f
  | n + 1, f => fun A : Set (Level n) => change n f ⁻¹' A

def Red (n : ℕ) (A B : Level n) : Prop :=
  ∃ f : HF → HF, Function.Injective f ∧ change n f B = A

def TraceEq : (n : ℕ) → Level n → Level n → Prop
  | 0 => fun A B : Finset HF =>
      ∀ x : HF, (∀ f : HF → HF, Function.Injective f → f x = x) → (x ∈ A ↔ x ∈ B)
  | n + 1 => fun A B : Set (Level n) =>
      ∀ x : Level n, (∀ f : HF → HF, Function.Injective f → change n f x = x) →
        (x ∈ A ↔ x ∈ B)

theorem main : RepresentsRanks ∧
    (∀ n, (∀ A, Red n A A) ∧
      (∀ A B C, Red n A B → Red n B C → Red n A C) ∧
      (∀ A B, Red n A B → TraceEq n A B)) ∧
    (∀ (k : ℕ) (F : ℕ → Level (2 * k + 1)),
      (∃ B, ∀ i, Red (2 * k + 1) (F i) B) ↔
        ∀ i j, TraceEq (2 * k + 1) (F i) (F j)) ∧
    (∀ (k : ℕ) (A : Level (2 * k)), ∃ F : ℕ → Level (2 * k),
      (∀ i, TraceEq (2 * k) (F i) A) ∧
      Pairwise (fun i j => ¬ ∃ B, Red (2 * k) (F i) B ∧ Red (2 * k) (F j) B)) := by
  sorry

end OMA.S_mo_469841
