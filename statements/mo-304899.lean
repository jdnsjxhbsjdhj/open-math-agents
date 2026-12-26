import Mathlib

/- The semisimple support of the cuspidal character sheaf of SL2, on the level of functions over a finite field
of odd order. V is the principal series induced from the quadratic character chi of the split torus, realised as
functions on the plane homogeneous of type chi, with SL2 (indeed every 2 by 2 matrix of determinant one) acting
by right translation. The operator T sums a function over the affine line det(v, w) = 1. It commutes with the
group and squares to the scalar chi(-1) q, so V splits into two eigenspaces with eigenvalues plus and minus lam.
The difference of the characters of the two summands is the trace of T composed with the group element divided
by lam. That class function vanishes at split regular semisimple elements and at the identity, and on the regular
unipotent u_b it equals lam chi(b): the nontrivial local system on the regular unipotent orbit. -/
namespace OMA.S_mo_304899

variable (F : Type) [Field F] [Fintype F] [DecidableEq F]

noncomputable def chi (a : F) : ℂ := ((quadraticChar F a : ℤ) : ℂ)

def V : Submodule ℂ (F × F → ℂ) where
  carrier := {φ | ∀ (t : F) (w : F × F), φ (t • w) = chi F t * φ w}
  add_mem' := by
    intro a b ha hb t w
    simp only [Pi.add_apply, ha t w, hb t w, mul_add]
  zero_mem' := by intro t w; simp
  smul_mem' := by
    intro c a ha t w
    simp only [Pi.smul_apply, ha t w, smul_eq_mul]
    ring

def det2 (v w : F × F) : F := v.1 * w.2 - v.2 * w.1

def act (g : Matrix (Fin 2) (Fin 2) F) (w : F × F) : F × F :=
  (w.1 * g 0 0 + w.2 * g 1 0, w.1 * g 0 1 + w.2 * g 1 1)

theorem main : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], ringChar F ≠ 2 →
    ∃ (T : V F →ₗ[ℂ] V F) (ρ : Matrix (Fin 2) (Fin 2) F → (V F →ₗ[ℂ] V F)),
      (∀ (φ : V F) (v : F × F), (T φ).1 v = ∑ w : F × F, if det2 F v w = 1 then φ.1 w else 0) ∧
      (∀ (g : Matrix (Fin 2) (Fin 2) F) (φ : V F) (v : F × F), g.det = 1 → (ρ g φ).1 v = φ.1 (act F g v)) ∧
      (∀ g : Matrix (Fin 2) (Fin 2) F, g.det = 1 → T ∘ₗ ρ g = ρ g ∘ₗ T) ∧
      T ∘ₗ T = (chi F (-1) * (Fintype.card F : ℂ)) • LinearMap.id ∧
      Module.finrank ℂ (V F) = Fintype.card F + 1 ∧
      LinearMap.trace ℂ (V F) T = 0 ∧
      (∀ b : F, LinearMap.trace ℂ (V F) (T ∘ₗ ρ !![1, b; 0, 1]) = (Fintype.card F : ℂ) * chi F (-b)) ∧
      (∀ a : F, a ≠ 0 → a ^ 2 ≠ 1 → LinearMap.trace ℂ (V F) (T ∘ₗ ρ !![a, 0; 0, a⁻¹]) = 0) ∧
      (∀ lam : ℂ, lam ^ 2 = chi F (-1) * (Fintype.card F : ℂ) →
        lam ≠ 0 ∧ IsCompl (Module.End.eigenspace T lam) (Module.End.eigenspace T (-lam)) ∧
        (∀ g : Matrix (Fin 2) (Fin 2) F, g.det = 1 →
          (∀ φ ∈ Module.End.eigenspace T lam, ρ g φ ∈ Module.End.eigenspace T lam) ∧
          (∀ φ ∈ Module.End.eigenspace T (-lam), ρ g φ ∈ Module.End.eigenspace T (-lam))) ∧
        2 * Module.finrank ℂ (Module.End.eigenspace T lam) = Fintype.card F + 1 ∧
        2 * Module.finrank ℂ (Module.End.eigenspace T (-lam)) = Fintype.card F + 1 ∧
        (∀ b : F, LinearMap.trace ℂ (V F) (T ∘ₗ ρ !![1, b; 0, 1]) / lam = lam * chi F b)) := by
  sorry

end OMA.S_mo_304899
