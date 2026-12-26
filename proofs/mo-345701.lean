import OMAStatements.S_mo_345701
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

section
open OMA.S_mo_345701 Complex

lemma mo345701_I1 (a z : ℂ) :
    ‖1 - star a * z‖ ^ 2 - ‖z - a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
  simp [Complex.sq_norm, normSq_apply]
  ring

lemma mo345701_D {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) : 0 < ‖1 - star a * z‖ :=
  (norm_sub_norm_le _ _).trans_lt' (by simp; nlinarith [norm_nonneg a])

lemma mo345701_N (a z : ℂ) (θ : ℝ) : ‖mobius a θ z‖ = ‖z - a‖ / ‖1 - star a * z‖ := by
  simp [mobius]

lemma mo345701_M1 {a z : ℂ} (θ : ℝ) (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : ‖mobius a θ z‖ < 1 := by
  rw [mo345701_N, div_lt_one (mo345701_D ha hz.le)]
  nlinarith [mo345701_I1 a z, mo345701_D ha hz.le, (sq_lt_one_iff₀ (norm_nonneg a)).2 ha,
    (sq_lt_one_iff₀ (norm_nonneg z)).2 hz]

lemma mo345701_M2 {a z : ℂ} (θ : ℝ) (ha : ‖a‖ < 1) (hz : ‖z‖ = 1) : ‖mobius a θ z‖ = 1 := by
  rw [mo345701_N, div_eq_one_iff_eq (mo345701_D ha hz.le).ne']
  nlinarith [hz ▸ mo345701_I1 a z, norm_nonneg (z - a), mo345701_D ha hz.le]

lemma mo345701_L {a z : ℂ} (θ : ℝ) (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    mobius (-exp (I * θ) * a) (-θ) (mobius a θ z) = z := by
  have := mul_comm (star a) z ▸ norm_pos_iff.1 (mo345701_D ha hz)
  rw [mobius, div_eq_iff (norm_pos_iff.1 (mo345701_D (by simpa : ‖-exp (I * θ) * a‖ < 1)
    (le_of_lt_or_eq (hz.lt_or_eq.imp (mo345701_M1 θ ha) (mo345701_M2 θ ha)))))]
  simp [mobius, ← exp_conj, exp_neg] at *
  field

theorem OMA.solution : type_of% @OMA.S_mo_345701.main := by
  refine ⟨mo345701_I1, fun a θ ha => ⟨?_, ?_⟩⟩ <;>
    refine Set.InvOn.bijOn ⟨fun _ h => mo345701_L θ ha h.le, fun _ h => by
      simpa [exp_neg] using mo345701_L (-θ) (by simpa : ‖-exp (I * θ) * a‖ < 1) h.le⟩ ?_ ?_ <;>
    intro _ h <;> simp_all [mo345701_M1, mo345701_M2]

end
