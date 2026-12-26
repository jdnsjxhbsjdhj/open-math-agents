import OMAReductions.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
Theorem 3.6 of Bender and Glauberman on `p`-length one, split along two inputs from
representation theory (a field of characteristic prime to the group order) and one from group theory.

* `H1`: Theorem 3.4. `K` is a normal Hall subgroup with a complement `R` of prime order in a solvable
  group of odd order. If `R` has no nonzero fixed vector in `V`, then `[R, K]` acts trivially on `V`.
* `H2`: Theorem 3.5. `K R` is a Frobenius group with solvable kernel `K` and `R` has prime order. If the
  space of the fixed vectors of `R` in `V` has dimension one, then `[K, K]` acts trivially on `V`.
* `H3`: the conjugacy part of the Schur-Zassenhaus theorem.
* `H4`: Theorem 3.6 follows from these three statements (minimal counterexample).

Credit: @bigdegenenergy
-/

open Subgroup

namespace OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1

/-- **Theorem 3.4.** -/
def H1 : Prop :=
  ∀ (F G V : Type) [Field F] [Group G] [Finite G] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (ρ : Representation F G V) (K R : Subgroup G), Group.IsSolvable G →
    Odd (Nat.card G) → K.Normal → K.IsComplement' R → (Nat.card K).Coprime (Nat.card R) →
    (Nat.card R).Prime → (Nat.card G : F) ≠ 0 → (∀ v, (∀ r ∈ R, ρ r v = v) → v = 0) →
    ∀ g ∈ ⁅R, K⁆, ρ g = 1

/-- **Theorem 3.5.** -/
def H2 : Prop :=
  ∀ (F G V : Type) [Field F] [Group G] [Finite G] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (ρ : Representation F G V) (K R : Subgroup G), Group.IsSolvable K →
    K.Normal → K.IsComplement' R → K ≠ ⊥ → (Nat.card R).Prime →
    (∀ a ∈ R, a ≠ 1 → ∀ n ∈ K, a * n = n * a → n = 1) → (Nat.card G : F) ≠ 0 →
    Module.finrank F (Representation.invariants (ρ.comp R.subtype)) = 1 → ∀ g ∈ ⁅K, K⁆, ρ g = 1

/-- **Schur-Zassenhaus, conjugacy.** Two complements of a normal Hall subgroup `N` are conjugate by an
element of `N` if `N` or the quotient is solvable. -/
def H3 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (N K L : Subgroup G) [N.Normal],
    (Nat.card N).Coprime N.index → Group.IsSolvable N ∨ Group.IsSolvable (G ⧸ N) →
    N.IsComplement' K → N.IsComplement' L → ∃ n ∈ N, K.map (MulAut.conj n).toMonoidHom = L

/-- **Theorem 3.6 from Theorem 3.4, Theorem 3.5 and the conjugacy of complements.** -/
def H4 : Prop :=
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
  (∀ (G : Type) [Group G] [Finite G] (N K L : Subgroup G) [N.Normal],
    (Nat.card N).Coprime N.index → Group.IsSolvable N ∨ Group.IsSolvable (G ⧸ N) →
    N.IsComplement' K → N.IsComplement' L → ∃ n ∈ N, K.map (MulAut.conj n).toMonoidHom = L) →
  ∀ (G : Type) [Group G] [Finite G], Group.IsSolvable G → Odd (Nat.card G) →
  ∀ (N K : Subgroup G) (x : G), N.Normal → (Nat.card N).Coprime N.index → N.IsComplement' K →
    N ≤ commutator G → x ∈ K → (orderOf x).Prime →
    (∀ r, r.Prime → ∀ a ∈ N, ∀ b ∈ N, a ^ r = 1 → b ^ r = 1 → a * b = b * a → x * a = a * x →
      x * b = b * x → a ≠ 1 → b ∈ zpowers a) →
    ∀ p, p.Prime → ∃ A B : Subgroup G, A.Normal ∧ B.Normal ∧ A ≤ B ∧ B ≤ N ∧
      ¬ p ∣ Nat.card A ∧ (∃ n, A.relIndex B = p ^ n) ∧ ¬ p ∣ B.relIndex N

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := fun h1 h2 h3 h4 => h4 h1 h2 h3

end OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
