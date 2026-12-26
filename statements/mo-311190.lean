import Mathlib

/-!
# Separation and reduction in the projective hierarchy, and models with a good wellordering

Source: https://mathoverflow.net/questions/311190
Credit: @Kay0k1

The post recalls the separation principles Sep(Sigma^1_n, Delta^1_n) and Sep(Pi^1_n, Delta^1_n) for
boldface classes and asks what is known about them in generic models. The theorem gives two
general facts, for every level of the hierarchy.
1. If Sigma^1_n has the reduction property, then separation holds for Pi^1_n and fails for Sigma^1_n.
   The same is true with the two classes exchanged. So in a model where separation fails for
   both classes, or holds for both, neither class has the reduction property.
2. If the reals have a good wellordering at level m, then for all n >= m with n >= 2 the class
   Sigma^1_n has the reduction property. Hence separation holds for Pi^1_n and fails for Sigma^1_n for
   all these n. The ground model L and its generic extensions L[a] by one real a have a good boldface
   Delta^1_2 wellordering, so this decides separation there for all n >= 2.
In the file the index is shifted: Sig n is the boldface class Sigma^1_(n+1).
-/

namespace OMA.S_mo_311190

/-- The Baire space. -/
abbrev N : Type := ℕ → ℕ

/-- The boldface class `Σ¹_{n+1}` of subsets of a space `X`. A set is `Σ¹₁` if it is the projection of a
closed subset of `X × N`, and `Σ¹_{n+2}` if it is the projection of a subset of `X × N` whose
complement is `Σ¹_{n+1}`. -/
def Sig : ℕ → (X : Type) → [TopologicalSpace X] → Set X → Prop
  | 0, X, _, A => ∃ B : Set (X × N), IsClosed B ∧ A = {x | ∃ y, (x, y) ∈ B}
  | n + 1, X, _, A => ∃ B : Set (X × N), Sig n (X × N) Bᶜ ∧ A = {x | ∃ y, (x, y) ∈ B}

/-- The subsets of the Baire space in `Σ¹_{n+1}`. -/
def SigN (n : ℕ) (A : Set N) : Prop := Sig n N A

/-- The subsets of the Baire space in `Π¹_{n+1}`. -/
def PiN (n : ℕ) (A : Set N) : Prop := Sig n N Aᶜ

/-- Separation for the class `Γ`: two disjoint sets in `Γ` are separated by a set `D` such that both `D`
and its complement are in `Γ`. -/
def Separation (Γ : Set N → Prop) : Prop :=
  ∀ A B, Γ A → Γ B → Disjoint A B → ∃ D, Γ D ∧ Γ Dᶜ ∧ A ⊆ D ∧ Disjoint D B

/-- The reduction property for the class `Γ`. -/
def Reduction (Γ : Set N → Prop) : Prop :=
  ∀ A B, Γ A → Γ B → ∃ A' B', Γ A' ∧ Γ B' ∧ A' ⊆ A ∧ B' ⊆ B ∧ A' ∪ B' = A ∪ B ∧ Disjoint A' B'

/-- The `i`-th row of `y`, seen as a sequence of elements of the Baire space. -/
def row (y : N) (i : ℕ) : N := fun k => y (Nat.pair i k)

/-- A good wellordering at level `m`: all initial segments are countable, and the relation saying that
the rows of `y` enumerate the initial segment up to `x` is in `Σ¹_{m+1}`. -/
def GoodOrder (m : ℕ) (r : N → N → Prop) : Prop :=
  IsWellOrder N r ∧ (∀ x, ∃ y, ∀ z, (r z x ∨ z = x) ↔ ∃ i, row y i = z) ∧
    Sig m (N × N) {p | ∀ z, (r z p.1 ∨ z = p.1) ↔ ∃ i, row p.2 i = z}

theorem main :
    (∀ n, Reduction (SigN n) → Separation (PiN n) ∧ ¬ Separation (SigN n)) ∧
    (∀ n, Reduction (PiN n) → Separation (SigN n) ∧ ¬ Separation (PiN n)) ∧
    (∀ m r, GoodOrder m r → ∀ n, m ≤ n → 1 ≤ n →
      Reduction (SigN n) ∧ Separation (PiN n) ∧ ¬ Separation (SigN n)) := by
  sorry

end OMA.S_mo_311190
