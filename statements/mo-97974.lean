import Mathlib

/- States of an abelian fractional quantum Hall fluid at level k on a surface of genus g, as representations of the finite Heisenberg group of the surface. U and W are the holonomy operators of the two families of cycles and they commute up to the k-th root of unity given by the intersection pairing. Every finite dimensional representation is the standard space of functions on the flux sectors tensored with a multiplicity space M, so the degeneracy is a multiple of k to the g. Two minimal ones are isomorphic by an intertwiner which is unique up to a nonzero scalar. -/
namespace OMA.S_mo_97974

variable {k g : ℕ}

abbrev Flux (k g : ℕ) := Fin g → ZMod k

structure Rep (k g : ℕ) (ω : ℂ) (V : Type) [AddCommGroup V] [Module ℂ V] where
  U : Flux k g → (V →ₗ[ℂ] V)
  W : Flux k g → (V →ₗ[ℂ] V)
  U_zero : U 0 = LinearMap.id
  U_add : ∀ a b, U (a + b) = U a ∘ₗ U b
  W_zero : W 0 = LinearMap.id
  W_add : ∀ a b, W (a + b) = W a ∘ₗ W b
  weyl : ∀ a b v, U a (W b v) = ω ^ (∑ i, a i * b i).val • W b (U a v)

def fixed {ω : ℂ} {V : Type} [AddCommGroup V] [Module ℂ V] (R : Rep k g ω V) : Submodule ℂ V where
  carrier := {v | ∀ a, R.U a v = v}
  add_mem' h1 h2 a := by rw [map_add, h1 a, h2 a]
  zero_mem' a := map_zero _
  smul_mem' c v h a := by rw [map_smul, h a]

theorem main :
    (∀ (k g : ℕ) [NeZero k] (ω : ℂ), IsPrimitiveRoot ω k →
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (R : Rep k g ω V),
        (∃ e : V ≃ₗ[ℂ] (Flux k g → fixed R),
          (∀ a v c, e (R.U a v) c = ω ^ (∑ i, a i * c i).val • e v c) ∧
          (∀ b v c, e (R.W b v) c = e v (c - b))) ∧
        Module.finrank ℂ V = k ^ g * Module.finrank ℂ (fixed R)) ∧
    (∀ (k g : ℕ) [NeZero k] (ω : ℂ), IsPrimitiveRoot ω k →
      ∀ (V V' : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V']
        (R : Rep k g ω V) (R' : Rep k g ω V'),
        Module.finrank ℂ V = k ^ g → Module.finrank ℂ V' = k ^ g →
        ∃ T : V ≃ₗ[ℂ] V',
          (∀ a v, T (R.U a v) = R'.U a (T v)) ∧ (∀ b v, T (R.W b v) = R'.W b (T v)) ∧
          ∀ T' : V ≃ₗ[ℂ] V',
            (∀ a v, T' (R.U a v) = R'.U a (T' v)) → (∀ b v, T' (R.W b v) = R'.W b (T' v)) →
            ∃ z : ℂ, z ≠ 0 ∧ ∀ v, T' v = z • T v) ∧
    (∀ (k g : ℕ) [NeZero k] (ω : ℂ), IsPrimitiveRoot ω k →
      ∃ R : Rep k g ω (Flux k g → ℂ), Module.finrank ℂ (Flux k g → ℂ) = k ^ g ∧
        ∀ a f c, R.U a f c = ω ^ (∑ i, a i * c i).val * f c) := by
  sorry

end OMA.S_mo_97974
