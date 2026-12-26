import OMAReductions.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
import Mathlib

/-!
Theorem 3.6 of Bender and Glauberman from Theorems 3.4 and 3.5, split along two general facts.

* `H1`: a group of odd order with a faithful representation of dimension two over a field of
  characteristic prime to the order of the group is commutative.
* `H2`: a noncyclic commutative group `A` that acts on a group `G` of coprime order. Then `G` is generated
  by the fixed points of the subgroups `Y` of `A` with cyclic quotient.
* `H3`: Theorem 3.6 follows from these two facts together with Theorems 3.4 and 3.5.

Credit: @bigdegenenergy
-/

open Subgroup

namespace OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1

/-- **Representations of dimension two of a group of odd order.** -/
def H1 : Prop :=
  ∀ (F G V : Type) [Field F] [Group G] [Finite G] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (ρ : Representation F G V), Odd (Nat.card G) → Module.finrank F V = 2 →
    Function.Injective ρ → (∀ q : ℕ, q.Prime → q ∣ Nat.card G → ¬ CharP F q) → ∀ a b : G, a * b = b * a

/-- **Generation by fixed points of subgroups with cyclic quotient.** -/
def H2 : Prop :=
  ∀ (A G : Type) [Group A] [Finite A] [IsMulCommutative A] [Group G] [Finite G] (φ : A →* MulAut G),
    (Nat.card A).Coprime (Nat.card G) → ¬ IsCyclic A →
    closure {g | ∃ Y : Subgroup A, (∃ a : A, Y ⊔ zpowers a = ⊤) ∧ ∀ y ∈ Y, φ y g = g} = ⊤

/-- **Theorem 3.6 from these two facts and Theorems 3.4 and 3.5.** -/
def H3 : Prop :=
  (∀ (F G V : Type) [Field F] [Group G] [Finite G] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (ρ : Representation F G V), Odd (Nat.card G) → Module.finrank F V = 2 →
    Function.Injective ρ → (∀ q : ℕ, q.Prime → q ∣ Nat.card G → ¬ CharP F q) → ∀ a b : G, a * b = b * a) →
  (∀ (A G : Type) [Group A] [Finite A] [IsMulCommutative A] [Group G] [Finite G] (φ : A →* MulAut G),
    (Nat.card A).Coprime (Nat.card G) → ¬ IsCyclic A →
    closure {g | ∃ Y : Subgroup A, (∃ a : A, Y ⊔ zpowers a = ⊤) ∧ ∀ y ∈ Y, φ y g = g} = ⊤) →
  (∀ (F G V : Type) [Field F] [Group G] [Finite G] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (ρ : Representation F G V) (K R : Subgroup G), Group.IsSolvable G →
    Odd (Nat.card G) → K.Normal → K.IsComplement' R → (Nat.card K).Coprime (Nat.card R) →
    (Nat.card R).Prime → (Nat.card G : F) ≠ 0 → (∀ v, (∀ r ∈ R, ρ r v = v) → v = 0) →
    ∀ g ∈ ⁅R, K⁆, ρ g = 1) →
  (∀ (F G V : Type) [Field F] [Group G] [Finite G] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (ρ : Representation F G V) (K R : Subgroup G), Group.IsSolvable K →
    K.Normal → K.IsComplement' R → K ≠ ⊥ → (Nat.card R).Prime →
    (∀ a ∈ R, a ≠ 1 → ∀ n ∈ K, a * n = n * a → n = 1) → (Nat.card G : F) ≠ 0 →
    Module.finrank F (Representation.invariants (ρ.comp R.subtype)) = 1 → ∀ g ∈ ⁅K, K⁆, ρ g = 1) →
  ∀ (G : Type) [Group G] [Finite G], Group.IsSolvable G → Odd (Nat.card G) →
  ∀ (N K : Subgroup G) (x : G), N.Normal → (Nat.card N).Coprime N.index → N.IsComplement' K →
    N ≤ commutator G → x ∈ K → (orderOf x).Prime →
    (∀ r, r.Prime → ∀ a ∈ N, ∀ b ∈ N, a ^ r = 1 → b ^ r = 1 → a * b = b * a → x * a = a * x →
      x * b = b * x → a ≠ 1 → b ∈ zpowers a) →
    ∀ p, p.Prime → ∃ A B : Subgroup G, A.Normal ∧ B.Normal ∧ A ≤ B ∧ B ≤ N ∧
      ¬ p ∣ Nat.card A ∧ (∃ n, A.relIndex B = p ^ n) ∧ ¬ p ∣ B.relIndex N

theorem main : H1 → H2 → H3 → OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4 := fun h1 h2 h3 h34 h35 _ => h3 h1 h2 h34 h35

end OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
