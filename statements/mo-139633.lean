import Mathlib

/-!
# Saturated ideals on the countable subsets of omega_n

Source: https://mathoverflow.net/questions/139633
Credit: @Kay0k1

The post is about normal ideals on the countable subsets of `λ = ω_n` that are `ω_(n+1)`-saturated,
says that this is the minimal possible saturation and that the generic ultrapowers are well-founded,
and asks for lower bounds for the consistency strength when `n > 1`.

The theorem gives the two combinatorial facts of ZFC behind this.  `Λ` is a set, a stand-in for `λ`.
* `NormalFine I`: `I` is a proper countably complete normal fine ideal on the countable subsets of
  `Λ`, written as a family of sets of subsets of `Λ` which contains the set of uncountable subsets.
* `Saturated I`: each family of `I`-positive sets whose pairwise intersections are in `I` has at
  most `|Λ|` members, that is, `I` is `|Λ|^+`-saturated.
* `Partition I S W`: `W` is an `I`-partition of the positive set `S`, a maximal family of positive
  subsets of `S` with pairwise intersections in `I`.
* `Precipitous I`: the criterion of Jech, Magidor, Mitchell and Prikry, which is equivalent to
  well-foundedness of all generic ultrapowers by `I`: for a positive `S` and `I`-partitions
  `W 0, W 1, ...` of `S`, each refining the one before, there are `X n ∈ W n` which decrease and have
  a common element.

(1) For `|Λ| = ω_n`, `n ≥ 1`, there are `ω_n` pairwise disjoint positive sets.  So `ω_n`-saturation is
    impossible, and `ω_(n+1)` is the least possible value.
(2) An `|Λ|^+`-saturated ideal is precipitous, for every infinite `Λ`.  By the known theorem that a
    precipitous ideal gives an inner model with a measurable cardinal, a measurable cardinal is a
    lower bound for the consistency strength for each `n`.

Caveat: the inner model theorem is cited, not proved, and no lower bound beyond a measurable cardinal
is obtained; the exact strength for `n > 1` is not addressed.
-/

namespace OMA.S_mo_139633

open Cardinal

structure NormalFine {Λ : Type} (I : Set (Set (Set Λ))) : Prop where
  down : ∀ X Y, X ⊆ Y → Y ∈ I → X ∈ I
  iUnion : ∀ X : ℕ → Set (Set Λ), (∀ n, X n ∈ I) → (⋃ n, X n) ∈ I
  proper : Set.univ ∉ I
  countable : {z : Set Λ | ¬ z.Countable} ∈ I
  fine : ∀ a : Λ, {z : Set Λ | a ∉ z} ∈ I
  normal : ∀ X : Λ → Set (Set Λ), (∀ a, X a ∈ I) → {z : Set Λ | ∃ a ∈ z, z ∈ X a} ∈ I

/-- `I` is `|Λ|^+`-saturated. -/
def Saturated {Λ : Type} (I : Set (Set (Set Λ))) : Prop :=
  ∀ W : Set (Set (Set Λ)), (∀ X ∈ W, X ∉ I) → (∀ X ∈ W, ∀ Y ∈ W, X ≠ Y → X ∩ Y ∈ I) → #W ≤ #Λ

structure Partition {Λ : Type} (I : Set (Set (Set Λ))) (S : Set (Set Λ))
    (W : Set (Set (Set Λ))) : Prop where
  pos : ∀ X ∈ W, X ∉ I ∧ X ⊆ S
  disj : ∀ X ∈ W, ∀ Y ∈ W, X ≠ Y → X ∩ Y ∈ I
  max : ∀ Z, Z ∉ I → Z ⊆ S → ∃ X ∈ W, Z ∩ X ∉ I

def Precipitous {Λ : Type} (I : Set (Set (Set Λ))) : Prop :=
  ∀ S, S ∉ I → ∀ W : ℕ → Set (Set (Set Λ)), (∀ n, Partition I S (W n)) →
    (∀ n, ∀ X ∈ W (n + 1), ∃ Y ∈ W n, X ⊆ Y) →
    ∃ X : ℕ → Set (Set Λ), (∀ n, X n ∈ W n) ∧ (∀ n, X (n + 1) ⊆ X n) ∧ (⋂ n, X n).Nonempty

theorem main :
    (∀ n : ℕ, 1 ≤ n → ∀ Λ : Type, #Λ = ℵ_ n → ∀ I : Set (Set (Set Λ)), NormalFine I →
      ∃ (A : Set Λ) (X : Λ → Set (Set Λ)), #A = ℵ_ n ∧ (∀ a ∈ A, X a ∉ I) ∧
        ∀ a ∈ A, ∀ b ∈ A, a ≠ b → Disjoint (X a) (X b)) ∧
    (∀ (Λ : Type) [Infinite Λ] (I : Set (Set (Set Λ))), NormalFine I → Saturated I →
      Precipitous I) := by
  sorry

end OMA.S_mo_139633
