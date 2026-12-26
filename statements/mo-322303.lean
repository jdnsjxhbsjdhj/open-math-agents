import Mathlib

/-!
Source: https://mathoverflow.net/questions/322303
Credit: @Kay0k1

On the torus of complex dimension m at least 2 with its standard complex structure J, the space of almost complex structures modulo diffeomorphisms is infinite dimensional at the linear level. The tangent space at J is the cokernel of the map sending a vector field X to the Lie derivative L_X J = J DX - DX J, with values in the endomorphism fields anticommuting with J. In the Fourier model (finitely many modes, complex coefficients) this cokernel is not finite dimensional, since for every frequency the symbol goes from a space of dimension 2m into one of dimension at least 2m^2. So there is no locally finite dimensional chart, in contrast with the moduli of integrable complex structures. Scope: linearization at the standard structure on trigonometric polynomial fields; no smooth completion and no statement about the nonlinear quotient topology.
-/

namespace OMA.S_mo_322303

open Matrix

abbrev Idx (m : ℕ) := Fin m × Fin 2

/-- The standard complex structure on real coordinates (i,0), (i,1). -/
def Jc (m : ℕ) : Matrix (Idx m) (Idx m) ℂ :=
  fun p q => if p.1 = q.1 then
    (if p.2 = 1 ∧ q.2 = 0 then 1 else if p.2 = 0 ∧ q.2 = 1 then -1 else 0) else 0

/-- Infinitesimal deformations of J: matrices anticommuting with J. -/
def Def (m : ℕ) : Submodule ℂ (Matrix (Idx m) (Idx m) ℂ) where
  carrier := {A | A * Jc m + Jc m * A = 0}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    rw [add_mul, mul_add, add_add_add_comm, ha, hb, add_zero]
  zero_mem' := by simp
  smul_mem' := by
    intro c a ha
    simp only [Set.mem_setOf_eq] at *
    rw [smul_mul_assoc, mul_smul_comm, ← smul_add, ha, smul_zero]

/-- The Fourier mode k part of X ↦ L_X J = J DX - DX J, where DX has mode i X_k k^T. -/
def lie (m : ℕ) (k : Idx m → ℤ) (X : Idx m → ℂ) : Matrix (Idx m) (Idx m) ℂ :=
  Complex.I • (Jc m * vecMulVec X (fun i => (k i : ℂ)) - vecMulVec X (fun i => (k i : ℂ)) * Jc m)

theorem main :
  ∀ m : ℕ, 2 ≤ m →
    ∃ L : ((Idx m → ℤ) →₀ (Idx m → ℂ)) →ₗ[ℂ] ((Idx m → ℤ) →₀ Def m),
      (∀ X k, ((L X k : Def m) : Matrix (Idx m) (Idx m) ℂ) = lie m k (X k)) ∧
      ¬ ∃ s : Finset ((Idx m → ℤ) →₀ Def m),
        Submodule.span ℂ (s : Set ((Idx m → ℤ) →₀ Def m)) ⊔ LinearMap.range L = ⊤ := by
  sorry

end OMA.S_mo_322303
