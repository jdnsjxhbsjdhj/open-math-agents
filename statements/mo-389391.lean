import Mathlib

/-!
# Semilinear Frobenius invariants and cofinite place intersections in Ogus conjecture

Source: https://mathoverflow.net/questions/389391
Credit: @Kay0k1

The post proposes a formulation of Ogus conjecture on crystalline Frobenius invariants and
algebraic cycles. Two algebraic subtleties arise directly from the proposed formulation:
1. A Frobenius endomorphism Phi on an F-crystal M over W is sigma-semilinear for a ring
   endomorphism sigma : W ->+* W, and the invariant locus is {z in M | Phi z = c * z} (with
   c = p^r). This locus is a submodule over the fixed subring W^sigma, but NOT in general a
   W-submodule: if sigma w != w and c * (sigma w - w) * z != 0, then w * z leaves the locus.
2. Asking for classes invariant at almost all places (cofinite filter) differs fundamentally
   from taking the union over all places v in I: the cofinite intersection is always a
   submodule contained in the union, whereas the union of submodules fails to be closed under
   addition whenever two elements lie in incompatible proper submodules.

Scope: exact algebraic structure of sigma-semilinear eigenspaces and cofinite-vs-union place
conditions underlying the statement of Ogus conjecture. Does not construct crystalline
cohomology, Berthelot-Ogus comparison isomorphisms, or prove/disprove Ogus conjecture.
-/

namespace OMA.S_mo_389391

theorem main :
    -- (1) sigma-semilinear Frobenius eigenspace is a W^sigma-submodule, not a W-submodule
    (∀ (W M : Type) [CommRing W] [AddCommGroup M] [Module W M]
      (σ : W →+* W) (Φ : M →+ M)
      (hsemi : ∀ (w : W) (z : M), Φ (w • z) = σ w • Φ z)
      (c : W),
      let eig : Set M := {z | Φ z = c • z}
      let Wfix : Subring W :=
        { carrier := {w | σ w = w}
          mul_mem' := fun {a b} ha hb => by
            change σ (a * b) = a * b
            rw [map_mul]
            exact congrArg₂ (· * ·) ha hb
          one_mem' := map_one σ
          add_mem' := fun {a b} ha hb => by
            change σ (a + b) = a + b
            rw [map_add]
            exact congrArg₂ (· + ·) ha hb
          zero_mem' := map_zero σ
          neg_mem' := fun {a} ha => by
            change σ (-a) = -a
            rw [map_neg]
            exact congrArg Neg.neg ha }
      (0 ∈ eig) ∧
      (∀ x ∈ eig, ∀ y ∈ eig, x + y ∈ eig) ∧
      (∀ x ∈ eig, -x ∈ eig) ∧
      (∀ w ∈ Wfix, ∀ z ∈ eig, w • z ∈ eig) ∧
      (∀ (w : W) (z : M), z ∈ eig → (c * (σ w - w)) • z ≠ 0 → w • z ∉ eig)) ∧
    -- (2) Cofinite intersection of submodules is a submodule contained in the union,
    --     while the union of submodules need not be closed under addition
    (∀ (R M I : Type) [CommRing R] [AddCommGroup M] [Module R M]
      (S : I → Submodule R M),
      let cof : Set M := {x | ∀ᶠ v in Filter.cofinite, x ∈ S v}
      let uni : Set M := {x | ∃ v : I, x ∈ S v}
      (0 ∈ cof) ∧
      (∀ x ∈ cof, ∀ y ∈ cof, x + y ∈ cof) ∧
      (∀ x ∈ cof, -x ∈ cof) ∧
      (∀ r : R, ∀ x ∈ cof, r • x ∈ cof) ∧
      (∀ [Infinite I], cof ⊆ uni)) ∧
    -- (3) Explicit witness that the union of two proper submodules is not closed under addition
    (∃ (S : Bool → Submodule ℤ (ℤ × ℤ)) (x y : ℤ × ℤ),
      x ∈ S false ∧ y ∈ S true ∧ (x + y) ∉ {z | ∃ b : Bool, z ∈ S b}) := by
  sorry

end OMA.S_mo_389391
