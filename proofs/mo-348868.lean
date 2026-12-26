import OMAStatements.S_mo_348868

open Complex Real OMA.S_mo_348868

namespace O270M348868

lemma tri_eq (τ a b : ℂ) (n : ℤ) :
    tri τ a b n = cexp (π * I * τ * a ^ 2 + 2 * π * I * a * b) *
      jacobiTheta₂_term n (b + a * τ) τ := by
  unfold tri jacobiTheta₂_term
  rw [← Complex.exp_add]
  congr 1
  ring

lemma tri_summable (τ : ℂ) (hτ : 0 < τ.im) (a b : ℂ) : Summable (tri τ a b) := by
  have h := ((summable_jacobiTheta₂_term_iff (b + a * τ) τ).2 hτ).mul_left
    (cexp (π * I * τ * a ^ 2 + 2 * π * I * a * b))
  refine h.congr (fun n => ?_)
  rw [tri_eq]

lemma sign_tri (τ a b : ℂ) (n : ℤ) :
    (-1 : ℂ) ^ n * tri τ a b n = cexp (-(π * I * a)) * tri τ a (b + 1 / 2) n := by
  have h1 : (-1 : ℂ) ^ n = cexp ((n : ℂ) * (π * I)) := by
    rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]
  rw [h1]
  unfold tri
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  ring

lemma tri_half_real (t : ℝ) (n : ℤ) :
    tri ((t : ℂ) * I) (1 / 2) 0 n = ((Real.exp (-(π * t * ((n : ℝ) + 1 / 2) ^ 2)) : ℝ) : ℂ) := by
  unfold tri
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

end O270M348868

open O270M348868 in
theorem OMA.solution : type_of% @OMA.S_mo_348868.main := by
  refine ⟨fun τ hτ a b => ⟨tri_summable τ hτ a b, ?_⟩, fun τ hτ a b => ?_, fun τ n => ⟨?_, ?_⟩,
    fun τ hτ => ?_, fun t ht => ?_⟩
  · refine ((tri_summable τ hτ a (b + 1 / 2)).mul_left (cexp (-(π * I * a)))).congr (fun n => ?_)
    rw [sign_tri]
  · simp_rw [sign_tri]
    rw [tsum_mul_left]
  · unfold tri
    congr 1
    push_cast
    ring
  · rw [zpow_sub₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_neg, zpow_one]
    rw [div_eq_mul_inv, ← zpow_neg]
    have : (-1 : ℂ) ^ (-n) = (-1 : ℂ) ^ n := by
      rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]
    rw [this]
    ring
  · set f : ℤ → ℂ := fun n => (-1 : ℂ) ^ n * tri τ (1 / 2) 0 n with hf
    have hneg : ∀ n : ℤ, f (-1 - n) = -f n := by
      intro n
      simp only [hf]
      have h1 : tri τ (1 / 2) 0 (-1 - n) = tri τ (1 / 2) 0 n := by
        unfold tri
        congr 1
        push_cast
        ring
      have h2 : (-1 : ℂ) ^ (-1 - n) = -((-1 : ℂ) ^ n) := by
        rw [zpow_sub₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_neg, zpow_one]
        rw [div_eq_mul_inv, ← zpow_neg]
        have : (-1 : ℂ) ^ (-n) = (-1 : ℂ) ^ n := by
          rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]
        rw [this]
        ring
      rw [h1, h2]
      ring
    have hS : ∑' n, f n = -∑' n, f n := by
      rw [← tsum_neg]
      rw [← (Equiv.subLeft (-1 : ℤ)).tsum_eq]
      refine tsum_congr (fun n => ?_)
      simp only [Equiv.subLeft_apply]
      rw [hneg]
    linear_combination hS / 2
  · have hs : Summable (fun n : ℤ => Real.exp (-(π * t * ((n : ℝ) + 1 / 2) ^ 2))) := by
      rw [← Complex.summable_ofReal]
      refine (tri_summable ((t : ℂ) * I) (by simpa using ht) (1 / 2) 0).congr (fun n => ?_)
      rw [tri_half_real]
    have heq : ∑' n : ℤ, tri ((t : ℂ) * I) (1 / 2) 0 n =
        ((∑' n : ℤ, Real.exp (-(π * t * ((n : ℝ) + 1 / 2) ^ 2)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      exact tsum_congr (fun n => tri_half_real t n)
    rw [heq, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨hs.tsum_pos (fun n => (Real.exp_pos _).le) 0 (Real.exp_pos _), rfl⟩
