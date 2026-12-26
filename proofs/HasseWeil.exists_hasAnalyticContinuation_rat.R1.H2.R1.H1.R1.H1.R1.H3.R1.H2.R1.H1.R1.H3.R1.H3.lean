import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @drdedge

/-!
# Integrality of the local parameters

Each root of the characteristic polynomial belongs to the spectrum.
Raising it to the order of the group element gives one, so the root
is integral over the integers.
-/

namespace WeightOneSeries

open scoped Classical
noncomputable section

open scoped Matrix in
theorem b_roots : ∀ (G : Type) [Group G] [Finite G]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin 2) ℂ) (g : G) (a b : ℂ),
    a+b = (ρ g).1.trace → a*b = (ρ g).1.det → IsIntegral ℤ a ∧ IsIntegral ℤ b := by
  intro G _ _ ρ g a b ht hd
  have hp : (ρ g).1 ^ orderOf g = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    change ((ρ g) ^ orderOf g).1 = (1 : Matrix.GeneralLinearGroup (Fin 2) ℂ).1
    rw [← map_pow, pow_orderOf_eq_one, map_one]
  have hint (t : ℂ) (hr : t^2 - (a+b)*t + a*b = 0) : IsIntegral ℤ t := by
    have hs : t ∈ spectrum ℂ (ρ g).1 := by
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_fin_two, ← ht, ← hd,
        Polynomial.IsRoot.def]
      simpa only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] using hr
    have he := spectrum.pow_mem_pow (ρ g).1 (orderOf g) hs
    rw [hp, spectrum.one_eq, Set.mem_singleton_iff] at he
    apply IsIntegral.of_pow (orderOf_pos g)
    rw [he]
    exact isIntegral_one
  exact ⟨hint a (by ring), hint b (by ring)⟩

end

end WeightOneSeries

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H3 := WeightOneSeries.b_roots
