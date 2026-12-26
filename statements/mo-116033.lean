import Mathlib

/-!
Koszul computation of Ext over an exterior algebra.
Over any commutative ring and any rank n, the divided-power Koszul complex with basis e_S x^[m] is a free resolution of the trivial module over the exterior algebra: it is exact with an explicit contracting homotopy, minimal, and the lowering operators are commuting chain maps dual to the monomials of x. So Ext is the polynomial algebra on n classes, with Sym(n,k) in degree k. This is the non-equivariant form of Q2.
Limits: Stated on explicit bases; Mathlib's Ext functor, the Yoneda-product formalism, the G-equivariance, and Q1 are not formalized.
-/

open Finsupp

namespace OMA.S_mo_116033

variable {R : Type} [CommRing R] {n : ℕ}

abbrev Koszul (R : Type) [CommRing R] (n : ℕ) := (Finset (Fin n) × Multiset (Fin n)) →₀ R

def sgn (R : Type) [CommRing R] {n : ℕ} (i : Fin n) (S : Finset (Fin n)) : R :=
  (-1) ^ (S.filter (· < i)).card

noncomputable def eps (i : Fin n) : Koszul R n →ₗ[R] Koszul R n :=
  linearCombination R fun b => if i ∈ b.1 then 0 else single (insert i b.1, b.2) (sgn R i b.1)

noncomputable def del (i : Fin n) : Koszul R n →ₗ[R] Koszul R n :=
  linearCombination R fun b => if i ∈ b.2 then single (b.1, b.2.erase i) 1 else 0

noncomputable def dif : Koszul R n →ₗ[R] Koszul R n := ∑ i, eps i ∘ₗ del i

noncomputable def augm : Koszul R n →ₗ[R] Koszul R n :=
  linearCombination R fun b => if b.1 = ∅ ∧ b.2 = 0 then single b 1 else 0

theorem main : ∀ (R : Type) [CommRing R] (n : ℕ),
    (∀ i : Fin n, eps (R := R) i ∘ₗ eps i = 0) ∧
    (∀ i j : Fin n, eps (R := R) i ∘ₗ eps j = -(eps (R := R) j ∘ₗ eps i)) ∧
    (∀ (S : Finset (Fin n)) (m : Multiset (Fin n)),
      ((S.sort (· ≤ ·)).map (eps (R := R))).prod (single (∅, m) 1) = single (S, m) 1) ∧
    (∀ i : Fin n, dif (R := R) ∘ₗ eps i = -(eps (R := R) i ∘ₗ dif)) ∧
    (dif (R := R) (n := n) ∘ₗ dif = 0) ∧
    (∃ h : Koszul R n →ₗ[R] Koszul R n, dif ∘ₗ h + h ∘ₗ dif = LinearMap.id - augm) ∧
    (∀ x : Koszul R n, dif x ∈ ⨆ i : Fin n, LinearMap.range (eps (R := R) i)) ∧
    (∀ i : Fin n, dif (R := R) ∘ₗ del i = del i ∘ₗ dif) ∧
    (∀ i j : Fin n, del (R := R) i ∘ₗ del j = del j ∘ₗ del i) ∧
    (∀ (l : List (Fin n)) (m : Multiset (Fin n)), m.card = l.length →
      (l.map (del (R := R))).prod (single (∅, m) 1) =
        if m = (l : Multiset (Fin n)) then single (∅, 0) 1 else 0) ∧
    (∀ k : ℕ, Nat.card (Sym (Fin n) k) = (n + k - 1).choose k) := by
  sorry

end OMA.S_mo_116033
