import OMAReductions.R_oeis_a215970_R1
import Mathlib

/-!
# A quadratic de-weighting criterion for A215970

Credit: @Zihanbubu, https://oeis.org/A215970 (H. Dabrowski).
The Euler product is the one from @pRizz's parent reduction.
Separate a Chebyshev-type estimate from two purely analytic tasks.
Write X=10^n, f for the fraction of hits and w for the sum of their
base-ten logarithms divided by X. Cauchy on the hits, followed by
an estimate over ALL bases, gives (nf-w)^2 <= K f. First this bounds
nf, then f tends to zero and the same inequality makes nf-w vanish.
The weighted prime estimate remains conjectural.
-/

namespace OMA.R_oeis_a215970_R1_H2_R1
open Filter Finset OMA.S_oeis_a215970
open scoped Topology

def H1 : Prop :=
  ∀ (f w : ℕ → ℝ) (K L : ℝ), 0 ≤ K →
    (∀ n, 0 ≤ f n ∧ f n ≤ 1) →
    (∀ n : ℕ, ((n:ℝ) * f n - w n)^2 ≤ K * f n) →
    Tendsto w atTop (𝓝 L) → Tendsto (fun n : ℕ => (n:ℝ) * f n) atTop (𝓝 L)

def H2 : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ,
    (∑ b ∈ Ioo 1 (10^n : ℕ), ((n:ℝ) - Real.log b / Real.log 10)^2) ≤ K * 10^n

def H3 : Prop :=
  Tendsto (fun n : ℕ => (n:ℝ) * Li ((10:ℝ)^n) / (10:ℝ)^n) atTop (𝓝 (1 / Real.log 10))

def H4 : Prop :=
  ∀ c : ℝ, 0 < c →
    Tendsto (fun N : ℕ => (∏ p ∈ Nat.primesBelow N,
      if p = 2 then 1 else
        (1 - (if 131072 ∣ p - 1 then 65536 else 0 : ℝ) / p) / (1 - 1 / p)) / 65536)
      atTop (𝓝 c) →
    Tendsto (fun n : ℕ =>
      (∑ b ∈ (Ioo 1 (10^n : ℕ)).filter (fun b => (1 + b ^ 65536).Prime),
        Real.log b / Real.log 10) / (10:ℝ)^n) atTop (𝓝 (c / Real.log 10))

theorem bootstrap : H1 := by
  intro f w K L hk hf he hw
  have z : Tendsto f atTop (𝓝 0) := by
    have h := ((hw.add_const K).add_const 1).div_atTop tendsto_natCast_atTop_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun n => (hf n).1) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    apply (le_div_iff₀ (by positivity : 0 < (n:ℝ))).mpr
    have hs : ((n:ℝ)*f n-w n)^2 ≤ K :=
      (he n).trans (mul_le_of_le_one_right hk (hf n).2)
    nlinarith [sq_nonneg ((n:ℝ)*f n-w n-1)]
  have er : Tendsto (fun n : ℕ => (n:ℝ)*f n-w n) atTop (𝓝 0) := by
    have kz := z.const_mul K
    rw [mul_zero] at kz
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [kz.eventually (gt_mem_nhds (show 0 < ε^2 by positivity))] with n hn
    rw [Real.dist_eq,sub_zero]
    change K * f n < ε^2 at hn
    nlinarith [he n, sq_abs ((n:ℝ)*f n-w n)]
  simpa only [zero_add,sub_add_cancel] using er.add hw

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a215970_R1.H2 := by
  intro pass moment li weights c hc prod
  obtain ⟨K,hk,hM⟩ := moment
  let S (n : ℕ) := (Ioo 1 (10^n : ℕ)).filter (fun b => (1 + b ^ 65536).Prime)
  let f (n : ℕ) := ((S n).card : ℝ) / (10:ℝ)^n
  let w (n : ℕ) := (∑ b ∈ S n, Real.log b / Real.log 10) / (10:ℝ)^n
  have bnd (n : ℕ) : 0 ≤ f n ∧ f n ≤ 1 := by
    unfold f
    refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
    rw [one_mul]
    have l : (S n).card ≤ 10^n := by
      apply (card_filter_le _ _).trans
      have hs : Ioo 1 (10^n : ℕ) ⊆ range (10^n) :=
        fun _ hx => mem_range.mpr (mem_Ioo.mp hx).2
      exact (card_le_card hs).trans (card_range _).le
    exact_mod_cast l
  have err (n : ℕ) : ((n:ℝ)*f n-w n)^2 ≤ K * f n := by
    let D (b : ℕ) := (n:ℝ) - Real.log b / Real.log 10
    have e : (n:ℝ)*f n-w n = (∑ b ∈ S n, D b) / (10:ℝ)^n := by
      unfold f w D
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
      ring
    have h : ∑ b ∈ S n, (D b)^2 ≤ K * 10^n :=
      le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)) (hM n)
    have q : (∑ b ∈ S n, D b)^2 ≤ ((S n).card:ℝ) * ∑ b ∈ S n, (D b)^2 :=
      sq_sum_le_card_mul_sum_sq
    rw [e,div_pow]
    apply (div_le_iff₀ (by positivity)).mpr
    refine (q.trans (mul_le_mul_of_nonneg_left h (by positivity))).trans_eq ?_
    unfold f
    field_simp
    <;> ring
  have h := pass f w K (c / Real.log 10) hk bnd err (weights c hc prod)
  have g := li.const_mul c
  rw [← mul_div_assoc, mul_one] at g
  have hp : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have z : c / Real.log 10 ≠ 0 := by positivity
  have r := h.div g z
  rw [div_self z] at r
  apply Asymptotics.isEquivalent_of_tendsto_one
  apply r.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  change ((n:ℝ) * ((a n:ℝ) / 10^n)) / (c * ((n:ℝ) * Li (10^n) / 10^n)) =
    (a n:ℝ) / (c * Li (10^n))
  have hn' : (n:ℝ) ≠ 0 := by positivity
  rw [← mul_div_assoc,← mul_div_assoc,div_div_div_cancel_right₀ (by positivity : (10:ℝ)^n ≠ 0),
    mul_left_comm c,mul_div_mul_left _ _ hn']

end OMA.R_oeis_a215970_R1_H2_R1
