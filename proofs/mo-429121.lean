import OMAStatements.S_mo_429121
open OMA.S_mo_429121 Real
namespace ExplicitNN
noncomputable section

lemma threshold {κ ε θ : ℝ} (hκ : 0 < κ) (he : 0 < ε) (ht : 0 < θ)
    (hl : 0 < log (κ/ε)) (D n : ℝ) (hd : 0 < D) :
    exp 1 * (ε/κ)^(θ*n/2) * D ≤ 1 ↔ 2*(1+log D)/(θ*log (κ/ε)) ≤ n := by
  have hv : log (ε/κ) = -log (κ/ε) := by
    rw [log_div he.ne' hκ.ne', log_div hκ.ne' he.ne']
    ring
  rw [← Real.log_le_log_iff (by positivity) (by norm_num), Real.log_one,
    Real.log_mul (by positivity) hd.ne', Real.log_mul (by positivity) (by positivity),
    log_exp, log_rpow (by positivity), hv, div_le_iff₀ (mul_pos ht hl)]
  constructor <;> intro h <;> linarith

lemma tau_bound {L θ : ℝ} (hL : 0 < L) (ht : 0 < θ) :
    exp (-θ*L)/32 ≤ 1/32 := by
  have h : -θ*L ≤ 0 := by nlinarith
  linarith [Real.exp_le_one_iff.mpr h]

lemma geometric {ε τ : ℝ} (he : 0 < ε) (he' : ε < 1/2)
    (ht : 0 < τ) (ht' : τ ≤ 1/32) :
    1/(1-τ^(ε/(1-ε))) + 1/(1-τ) ≤ 3/ε := by
  have hb : 0 < 1-ε := by linarith
  have hlog : log τ ≤ -1 := by
    have a : log τ ≤ log ((2:ℝ)^5)⁻¹ :=
      Real.log_le_log ht (by norm_num; linarith)
    rw [Real.log_inv, Real.log_pow] at a
    norm_num at a
    linarith [Real.log_two_gt_d9]
  have t : τ ^ (ε/(1-ε)) ≤ (1+ε)⁻¹ := by
    rw [rpow_def_of_pos ht, ← one_div, le_div_iff₀ (by linarith : 0 < 1+ε)]
    have h : log τ * (ε/(1-ε)) ≤ -ε := by
      rw [← mul_div_assoc, div_le_iff₀ hb]
      nlinarith
    have hx := exp_le_exp.mpr h
    rw [Real.exp_neg] at hx
    calc
      _ ≤ (exp ε)⁻¹ * (1+ε) := mul_le_mul_of_nonneg_right hx (by linarith)
      _ ≤ 1 := by rw [inv_mul_le_iff₀ (by positivity)]; linarith [Real.add_one_le_exp ε]
  have hs : ε/2 ≤ 1 - τ^(ε/(1-ε)) := by
    have q : (1+ε)⁻¹ ≤ 1-ε/2 := by
      rw [← one_div, div_le_iff₀ (by linarith : 0 < 1+ε)]
      nlinarith
    linarith
  have hx : 1/(1-τ^(ε/(1-ε))) ≤ 2/ε := by
    rw [div_le_div_iff₀ (by linarith) he]
    linarith
  have hy : 1/(1-τ) ≤ 1/ε := by
    rw [div_le_div_iff₀ (by linarith) he]
    linarith
  rw [show (3:ℝ)/ε = 2/ε+1/ε by ring]
  exact add_le_add hx hy

lemma packed {L θ : ℝ} (hL : 1/4 ≤ L) (ht : θ < 1) (ht0 : 0 < θ)
    {β : ℝ} (hb : 1/2 ≤ β) :
    32 * (8*(8192 * exp ((1+θ)*L))/(exp (-θ*L)/32)^2)^(1/β) ≤
      (2:ℝ)^⌈58+12*L⌉₊ := by
  let m := ⌈58+12*L⌉₊
  have hl : 0 < L := by linarith
  have h2 : 2/3 < log 2 := by linarith [Real.log_two_gt_d9]
  have hr : 8*(8192 * exp ((1+θ)*L))/(exp (-θ*L)/32)^2 =
      2^26 * exp ((1+3*θ)*L) := by
    rw [show (1+3*θ)*L = (1+θ)*L - 2*(-θ*L) by ring, Real.exp_sub, two_mul (-θ*L), Real.exp_add]
    ring
  rw [hr, ← Real.log_le_log_iff (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_rpow (by positivity), log_mul (by positivity) (by positivity), log_exp, log_pow, log_pow,
    show log 32 = 5*log 2 by rw [← show (2:ℝ)^5 = 32 by norm_num, log_pow]; norm_num]
  push_cast
  have hc : 58+12*L ≤ (m:ℝ) := Nat.le_ceil _
  have hi : 1/β ≤ 2 := (div_le_iff₀ (by linarith : 0 < β)).mpr (by linarith)
  calc
    _ ≤ 5*log 2 + 2*(26*log 2 + 4*L) := by
      have he : 0 ≤ 26*log 2 + (1+3*θ)*L := by positivity
      have hx : (1+3*θ)*L ≤ 4*L := by nlinarith
      nlinarith
    _ ≤ (58+12*L)*log 2 := by nlinarith
    _ ≤ (m:ℝ)*log 2 := mul_le_mul_of_nonneg_right hc (by linarith)
end
end ExplicitNN

open ExplicitNN
set_option maxHeartbeats 900000 in
theorem OMA.solution : type_of% @OMA.S_mo_429121.main := by
  intro K ε θ hK he he' ht ht'
  let κ := log K
  let L := log (κ/ε)
  let τ := exp (-θ*L)/32
  let m := ⌈58+12*L⌉₊
  let N := ⌈1024*κ/θ⌉₊
  have hk : 2/3 < κ := by
    unfold κ
    linarith [Real.log_two_gt_d9,Real.log_le_log (by norm_num : (0:ℝ)<2) hK]
  have hk0 : 0 < κ := by linarith
  have hL : 1/4 ≤ L := by
    have hx : (κ/ε)⁻¹ ≤ 3/4 := by
      rw [inv_div, div_le_iff₀ hk0]
      linarith
    exact le_trans (by linarith) (one_sub_inv_le_log_of_pos (div_pos hk0 he))
  have hl : 0 < L := by linarith
  have hτ : 0 < τ := by unfold τ; positivity
  have hτ' : τ ≤ 1/32 := tau_bound hl ht
  have hm : 2*(m:ℝ) ≤ 496*L := by
    have h : (m:ℝ) < 58+12*L+1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  dsimp only
  refine ⟨?_, packed (β := 1-ε) hL ht' ht (by linarith), hm, ?_, ?_,
    threshold hk0 he ht hl⟩
  · have hh : 1 ≤ 64*κ/τ := (le_div_iff₀ hτ).mpr (by linarith)
    have hb := Real.rpow_le_self_of_one_le hh (by linarith : 1-ε ≤ 1)
    have hg := geometric he he' hτ hτ'
    have hid : exp ((1+θ)*L) = κ/ε * exp (θ*L) := by
      rw [add_mul, one_mul, exp_add, show exp L = κ/ε from exp_log (by positivity)]
    change (64*κ/τ)^(1-ε) * (1/(1-τ^(ε/(1-ε))) + 1/(1-τ)) ≤ 8192 * exp ((1+θ)*L)
    calc
      _ ≤ (64*κ/τ)^(1-ε) * (3/ε) := mul_le_mul_of_nonneg_left hg (by positivity)
      _ ≤ 64*κ/τ * (3/ε) := mul_le_mul_of_nonneg_right hb (by positivity)
      _ = 6144 * exp ((1+θ)*L) := by
        rw [hid]
        unfold τ
        rw [neg_mul,exp_neg]
        field_simp
        <;> ring
      _ ≤ _ := by gcongr; norm_num
  · have hK0 : 0 < K := by linarith
    apply (threshold hk0 he ht hl (K^(2*m)) N (by positivity)).mpr
    rw [div_le_iff₀ (mul_pos ht hl),log_pow]
    push_cast
    have hN : 1024*κ ≤ (N:ℝ)*θ := (div_le_iff₀ ht).mp (Nat.le_ceil _)
    have hkl : 1/6 ≤ κ*L := by nlinarith
    change 2*(1+2*(m:ℝ)*κ) ≤ (N:ℝ)*(θ*L)
    nlinarith [mul_le_mul_of_nonneg_right hm hk0.le,mul_le_mul_of_nonneg_right hN hl.le]
  · rw [Real.rpow_def_of_pos (div_pos hk0 he)]
    change 16*(8192 * exp ((1+θ)*L))/τ^2 ≤ 2^27 * exp (L*(1+3*θ))
    unfold τ
    rw [show L*(1+3*θ) = (1+θ)*L - 2*(-θ*L) by ring,exp_sub,two_mul (-θ*L),Real.exp_add]
    exact le_of_eq (by ring)

