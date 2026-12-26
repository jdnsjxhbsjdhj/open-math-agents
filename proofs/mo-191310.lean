import OMAStatements.S_mo_191310
import Mathlib

open Real OMA.S_mo_191310

namespace OMA.P_mo_191310

lemma sol (G : ℝ → ℝ) (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G) (hb : ∀ y, |G y| ≤ 1) :
    IsBoundedWaveSolution (fun x t => G (x + t)) :=
  ⟨hG.comp (contDiff_fst.add contDiff_snd), ⟨1, fun x t => hb _⟩, fun x t => by
    simp only [deriv_comp_const_add, deriv_comp_add_const]⟩

lemma key (y : ℝ) (h : cos (arctan y) = 1) : y = 0 :=
  arctan_eq_zero_iff.1 ((cos_eq_one_iff_of_lt_of_lt
    (by linarith [neg_pi_div_two_lt_arctan y, pi_pos])
    (by linarith [arctan_lt_pi_div_two y, pi_pos])).1 h)

end OMA.P_mo_191310

open OMA.P_mo_191310

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_191310.main) := by
  intro hmain
  obtain ⟨C₁, C₂, k, φ₁, φ₂, s, -, hf⟩ := hmain _ _
    (sol (cos ∘ arctan) (contDiff_cos.comp contDiff_arctan) fun y => abs_cos_le_one _)
    (sol (sin ∘ arctan) (contDiff_sin.comp contDiff_arctan) fun y => abs_sin_le_one _)
    fun x t => by simp
  have e x : cos (arctan x) = C₁ * sin (k * x) * sin φ₁ + C₂ * cos (k * x) * sin φ₂ := by
    simpa [-cos_arctan] using (hf x 0).1
  have e0 := e 0
  simp at e0
  by_cases hk : k = 0
  · exact one_ne_zero (key 1 (by rw [e 1]; simpa [hk] using e0.symm))
  · simpa [hk, pi_ne_zero] using key (2 * π / k) (by
      rw [e, show k * (2 * π / k) = 2 * π by field_simp]
      simpa using e0.symm)
