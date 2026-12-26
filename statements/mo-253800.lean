import Mathlib

/-!
Source: https://mathoverflow.net/questions/253800
Credit: @Student, @Kay0k1

Endomorphism ring criterion for a lattice equipped with a Prym involution:
given an abelian group L with no 2-torsion and an involution sigma : L ->+ L
(sigma^2 = 1), the fixed sublattice L_+ = ker(1 - sigma) and anti-fixed
sublattice L_- = ker(1 + sigma) satisfy L_+ inter L_- = 0 and 2L subset L_+ + L_-.
When an endomorphism f : L ->+ L acts as scalar lam on L_+ and scalar mu on L_-,
the identity 2 f = (lam + mu) id + (lam - mu) sigma holds. If the gluing is
non-split (there exists x in L such that x + sigma x is not divisible by 2 in L),
then lam - mu is automatically even, forcing f to lie in Z + Z * sigma.

Scope caveat: Formalizes the exact integral lattice / endomorphism-ring
mechanism determining when End(J(C)) equals Z + Z * sigma^* once the
isotypic components J(C/sigma) and P(C, sigma) have endomorphism ring Z and
no nonzero cross-homomorphisms, together with the non-splitting witness on
2-torsion. Does not formalize the moduli space R_g, monodromy computation, or
the Mumford-Beauville theorem for generic Prym curves.
-/

namespace OMA.S_mo_253800

/-- Fixed sublattice L_+ = ker(1 - sigma). -/
def plusSub {L : Type*} [AddCommGroup L] (σ : L →+ L) : AddSubgroup L where
  carrier := {x : L | σ x = x}
  add_mem' := fun hx hy => by
    change σ (_ + _) = _ + _
    rw [map_add, hx, hy]
  zero_mem' := map_zero σ
  neg_mem' := fun hx => by
    change σ (-_) = -_
    rw [map_neg, hx]

/-- Anti-fixed sublattice L_- = ker(1 + sigma). -/
def minusSub {L : Type*} [AddCommGroup L] (σ : L →+ L) : AddSubgroup L where
  carrier := {x : L | σ x = -x}
  add_mem' := fun hx hy => by
    change σ (_ + _) = -(_ + _)
    rw [map_add, hx, hy, neg_add]
  zero_mem' := by simp
  neg_mem' := fun hx => by
    change σ (-_) = -(-_)
    rw [map_neg, hx]

theorem main :
    ∀ (L : Type*) [AddCommGroup L] (σ : L →+ L),
      (∀ x : L, σ (σ x) = x) →
      (∀ z : L, (2 : ℤ) • z = 0 → z = 0) →
      (∀ x : L, x ∈ plusSub σ → x ∈ minusSub σ → x = 0) ∧
      (∀ x : L, x + σ x ∈ plusSub σ ∧ x - σ x ∈ minusSub σ ∧
        (2 : ℤ) • x = (x + σ x) + (x - σ x)) ∧
      (∀ (f : L →+ L) (lam mu : ℤ),
        (∀ x ∈ plusSub σ, f x = lam • x) →
        (∀ x ∈ minusSub σ, f x = mu • x) →
        (∀ x : L, (2 : ℤ) • f x = (lam + mu) • x + (lam - mu) • σ x) ∧
        ((∃ x : L, ∀ y : L, x + σ x ≠ (2 : ℤ) • y) →
          Even (lam - mu) ∧
          ∃ a b : ℤ, ∀ x : L, f x = a • x + b • σ x)) := by
  sorry

end OMA.S_mo_253800
