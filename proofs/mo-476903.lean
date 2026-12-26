import OMAStatements.S_mo_476903
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Filter MeasureTheory Real Topology OMA.S_mo_476903

private lemma exactODE (w : ℝ → ℝ) (c : ℝ) (hz : w 0 = 0) (hd : Differentiable ℝ w) :
    ∀ y, Solves w y c ↔ y = fun t => exp (w t - c*t) := by
  intro y
  have dw (t : ℝ) : HasDerivAt (fun s => w s - c*s) (deriv w t - c) t := by
    simpa only [Pi.sub_def, mul_one] using (hd t).hasDerivAt.sub ((hasDerivAt_id' t).const_mul c)
  constructor
  · rintro ⟨hy, h⟩
    let f := fun t => y t * exp (-(w t - c*t))
    have df (t : ℝ) : HasDerivAt f 0 t := by
      have h₁ := (h t).mul (dw t).neg.exp
      simp only [Pi.neg_apply] at h₁
      rw [show y t * (deriv w t - c) * exp (-(w t - c*t)) +
          y t * (exp (-(w t - c*t)) * -(deriv w t - c)) = 0 by ring] at h₁
      exact h₁
    funext t
    have e := is_const_of_deriv_eq_zero (fun s => (df s).differentiableAt)
      (fun s => (df s).deriv) t 0
    unfold f at e
    rw [hy, hz, mul_zero, sub_zero, neg_zero, exp_zero, one_mul, exp_neg,
      ← div_eq_mul_inv, div_eq_one_iff_eq (exp_ne_zero _)] at e
    exact e
  · rintro rfl
    exact ⟨by simp [hz], fun t => (dw t).exp⟩

theorem OMA.solution : type_of% @OMA.S_mo_476903.main := by
  intro Ω _ P _ T W w ht hz hd hm hw
  constructor
  · intro c n ω
    simp_rw [exactODE _ _ (hz n ω) (hd n ω)]
    exact ⟨_, rfl, fun _ h => h⟩
  intro c y h
  have he (n : ℕ) (ω : Ω) : y n ω = fun t => exp (w n ω t - c*t) :=
    (exactODE _ _ (hz n ω) (hd n ω) _).mp (h n ω)
  simp_rw [he]
  have hl : TendstoInMeasure P (fun n ω => exp (w n ω T - c*T)) atTop
      (fun ω => exp (W ω - c*T)) := by
    refine (exists_seq_tendstoInMeasure_atTop_iff (fun n =>
      ((hm n).sub measurable_const).exp.aestronglyMeasurable)).mpr ?_
    intro ns hns
    obtain ⟨s, hs, hlim⟩ := (hw.comp hns.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨s, hs, ?_⟩
    filter_upwards [hlim] with ω hω
    exact (hω.sub_const _).rexp
  refine ⟨hl, ?_, ?_⟩
  · intro h'
    obtain ⟨s, hs, ha⟩ := hl.exists_seq_tendsto_ae
    obtain ⟨u, hu, hb⟩ := (h'.comp hs.tendsto_atTop).exists_seq_tendsto_ae
    obtain ⟨ω, h₁, h₂⟩ := (ha.and hb).exists
    have e := exp_injective (tendsto_nhds_unique (h₁.comp hu.tendsto_atTop) h₂)
    apply mul_right_cancel₀ ht.ne'
    linarith
  · rintro rfl
    simpa only [one_div, inv_mul_eq_div] using hl
