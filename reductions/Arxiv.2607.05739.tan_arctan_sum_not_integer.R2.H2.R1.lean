import OMAReductions.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R2
import Mathlib

-- Credit: @bigdegenenergy

/-! Phase localization, inert-prime sieving, and 2-adic parity for the tail of R2.

Beyond 2^64, any integral tangent value lies exponentially close to a half-period
of the complementary angle sum. Using the fourth-order midpoint asymptotic for
angleSum, every putative integer index n >= 2^64 is uniquely pinned as the floor
of exp(k * pi / 2 - c) for an integer k >= 29 of opposite parity to n, with
log(n + 1/2) lying in a shrinking 1/(4 n^2) window below k * pi / 2 - c.

We also prove that any such integer quotient m satisfies the 2-adic parity law
m.natAbs % 2 = ((n + 1) / 2) % 2 and that n avoids every inert prime root
p | A (n % p) for primes p = 3 mod 4.

This splits R2.H2 cleanly at the unsigned 128-bit boundary (k = 56 vs k = 57):
- H1: finite certified exclusion of half-periods 29 <= k <= 56 (covering 2^64 <= n < 2^128).
- H2: sharply localized tail above 2^128 (k >= 57) with opposite parity, floor window,
  inert-prime sieve, 2-adic parity, exponential quotient bound, and signed prime-power tests.
-/

namespace ArctanR2H2Phase

open Arxiv.«2607.05739» Finset Filter
open scoped Topology QuadraticAlgebra

private lemma nonneg_on_unit {f g : ℝ → ℝ} (hz : f 0 = 0)
    (hd : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (g x) x)
    (hpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g x)
    {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ f x := by
  have mono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) 1)
    (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
    (fun y hy => (hd y (interior_subset hy)).hasDerivWithinAt)
    (fun y hy => hpos y (interior_subset hy))
  simpa only [hz] using mono (show (0 : ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
    ⟨hx, hx1⟩ hx

lemma phaseDefect_hasDerivAt {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    HasDerivAt (fun y : ℝ => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y)
      (5 * x ^ 2 / ((4 - x ^ 2) * (1 + x ^ 2))) x := by
  have hs : x ^ 2 ≤ 1 := by nlinarith
  have hp : 1 + x / 2 ≠ 0 := by linarith
  have hm : 1 - x / 2 ≠ 0 := by linarith
  have h₁' : HasDerivAt (fun z : ℝ => 1 + z / 2) (1 / 2) x :=
    ((hasDerivAt_id x).div_const 2).const_add 1
  have h₂' : HasDerivAt (fun z : ℝ => 1 - z / 2) (-(1 / 2)) x :=
    ((hasDerivAt_id x).div_const 2).const_sub 1
  have hlog := ((h₁'.log hp).sub (h₂'.log hm)).sub (Real.hasDerivAt_arctan x)
  convert hlog using 1 <;> first | rfl | skip
  have h2m : 2 - x ≠ 0 := by linarith
  have h2p : 2 + x ≠ 0 := by linarith
  have h4 : 4 - x ^ 2 ≠ 0 := by linarith
  have h1s : 1 + x ^ 2 ≠ 0 := by positivity
  field_simp [hp, hm, h2m, h2p, h4, h1s]
  ring

lemma phaseDefect_bounds {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    let d := fun y : ℝ => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
    0 ≤ d x ∧ d x ≤ x ^ 3 := by
  let d : ℝ → ℝ := fun y => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
  have hz : d 0 = 0 := by norm_num [d]
  have hd : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt d (5 * y ^ 2 / ((4 - y ^ 2) * (1 + y ^ 2))) y :=
    fun y hy => phaseDefect_hasDerivAt hy.1 hy.2
  have hb : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ 5 * y ^ 2 / ((4 - y ^ 2) * (1 + y ^ 2)) ∧
      5 * y ^ 2 / ((4 - y ^ 2) * (1 + y ^ 2)) ≤ 3 * y ^ 2 := by
    intro y ⟨hy0, hy1⟩
    have hs : y ^ 2 ≤ 1 := by nlinarith
    have hD : 3 ≤ (4 - y ^ 2) * (1 + y ^ 2) := by nlinarith
    refine ⟨div_nonneg (by positivity) (by linarith), ?_⟩
    rw [div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg y]
  constructor
  · exact nonneg_on_unit hz hd (fun y hy => (hb y hy).1) h0 h1
  · apply sub_nonneg.mp
    apply nonneg_on_unit (f := fun y => y ^ 3 - d y)
      (g := fun y => 3 * y ^ 2 - 5 * y ^ 2 / ((4 - y ^ 2) * (1 + y ^ 2)))
      (by norm_num [hz]) _ _ h0 h1
    · intro y hy
      convert (hasDerivAt_pow 3 y).sub (hd y hy) using 1 <;> rfl
    · exact fun y hy => sub_nonneg.mpr (hb y hy).2

lemma phaseDefect_summable :
    let d := fun y : ℝ => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
    Summable (fun k : ℕ => d (1 / ((k : ℝ) + 1))) := by
  have hcomp : Summable (fun k : ℕ => (1 / ((k : ℝ) + 1)) ^ 3) := by
    have h := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 3)).comp_injective
      Nat.succ_injective
    simpa only [Function.comp_def, Nat.cast_succ, one_div_pow] using h
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hcomp
  · have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hle : 1 / ((k : ℝ) + 1) ≤ 1 := (div_le_one hpos).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
    exact (phaseDefect_bounds (by positivity) hle).1
  · have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hle : 1 / ((k : ℝ) + 1) ≤ 1 := (div_le_one hpos).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
    exact (phaseDefect_bounds (by positivity) hle).2

private lemma angleSum_succ (n : ℕ) :
    angleSum (n + 1) = angleSum n + Real.arctan (1 / ((n : ℝ) + 1)) := by
  unfold angleSum
  rw [sum_Icc_succ_top (by omega), Nat.cast_succ]

lemma angleSum_sub_log_eq (M : ℕ) :
    let d := fun y : ℝ => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
    angleSum M - Real.log ((M : ℝ) + 1 / 2) =
      -Real.log (1 / 2) - ∑ k ∈ range M, d (1 / ((k : ℝ) + 1)) := by
  let d : ℝ → ℝ := fun y => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
  change angleSum M - Real.log ((M : ℝ) + 1 / 2) = -Real.log (1 / 2) - ∑ k ∈ range M, d (1 / ((k : ℝ) + 1))
  induction M with
  | zero => simp [angleSum]
  | succ M ih =>
    rw [angleSum_succ, sum_range_succ, Nat.cast_succ]
    have hM : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    have h1 : (0 : ℝ) < (M : ℝ) + 1 / 2 := by positivity
    have h2 : (0 : ℝ) < (M : ℝ) + 1 + 1 / 2 := by positivity
    have ha : 1 + (1 / ((M : ℝ) + 1)) / 2 = ((M : ℝ) + 1 + 1 / 2) / ((M : ℝ) + 1) := by
      field_simp
    have hb : 1 - (1 / ((M : ℝ) + 1)) / 2 = ((M : ℝ) + 1 / 2) / ((M : ℝ) + 1) := by
      field_simp
      ring
    have hd : d (1 / ((M : ℝ) + 1)) =
        Real.log ((M : ℝ) + 1 + 1 / 2) - Real.log ((M : ℝ) + 1 / 2) -
          Real.arctan (1 / ((M : ℝ) + 1)) := by
      dsimp only [d]
      rw [ha, hb, Real.log_div h2.ne' hM.ne', Real.log_div h1.ne' hM.ne']
      ring
    linarith only [ih, hd]

/-- Exact split of the phase constant at any finite anchor M. -/
lemma phaseConst_eq_sub_tsum (M : ℕ) :
    let d := fun y : ℝ => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
    let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
    c = angleSum M - Real.log ((M : ℝ) + 1 / 2) -
      ∑' k : ℕ, d (1 / (((M + k : ℕ) : ℝ) + 1)) := by
  let d : ℝ → ℝ := fun y => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
  have hsplit := phaseDefect_summable.sum_add_tsum_nat_add M
  have hcast : (fun k : ℕ => d (1 / (((k + M : ℕ) : ℝ) + 1))) =
      (fun k : ℕ => d (1 / (((M + k : ℕ) : ℝ) + 1))) := by
    ext k; rw [Nat.add_comm]
  rw [hcast] at hsplit
  have hsub := angleSum_sub_log_eq M
  dsimp only at hsub hsplit ⊢
  linarith only [hsub, hsplit]

private lemma midpoint_local_bound {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    let d := fun y : ℝ => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
    let e := (20 / 3 * x ^ 3) / (4 - x ^ 2) ^ 2 - d x
    0 ≤ e ∧ e ≤ x ^ 5 := by
  let d : ℝ → ℝ := fun y => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
  let e (y : ℝ) := (20 / 3 * y ^ 3) / (4 - y ^ 2) ^ 2 - d y
  let v (y : ℝ) := y ^ 4 * (380 + 5 * y ^ 2) / (3 * (4 - y ^ 2) ^ 3 * (1 + y ^ 2))
  have hd (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt e (v y) y := by
    obtain ⟨h₀, h₁⟩ := hy
    have hs : y ^ 2 ≤ 1 := by nlinarith [mul_nonneg h₀ (sub_nonneg.mpr h₁)]
    have hD : 0 < 4 - y ^ 2 := by linarith
    have hpot := ((hasDerivAt_pow 3 y).const_mul (20 / 3 : ℝ)).div
      (((hasDerivAt_pow 2 y).const_sub 4).pow 2) (pow_ne_zero 2 hD.ne')
    convert hpot.sub (phaseDefect_hasDerivAt h₀ h₁) using 1 <;> first | rfl | skip
    dsimp [v]
    have h4 : 4 - y ^ 2 ≠ 0 := hD.ne'
    have h1s : 1 + y ^ 2 ≠ 0 := by positivity
    field_simp [h4, h1s]
    ring
  have hb (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ v y ∧ v y ≤ 5 * y ^ 4 := by
    obtain ⟨h₀, h₁⟩ := hy
    have hs : y ^ 2 ≤ 1 := by nlinarith [mul_nonneg h₀ (sub_nonneg.mpr h₁)]
    have hD : 3 ≤ 4 - y ^ 2 := by linarith
    have hd3 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hD 3
    have hden : 81 ≤ 3 * (4 - y ^ 2) ^ 3 * (1 + y ^ 2) := by
      nlinarith only [hd3, mul_nonneg (pow_nonneg (show 0 ≤ 4 - y ^ 2 by linarith) 3) (sq_nonneg y)]
    dsimp [v]
    constructor
    · exact div_nonneg (by positivity) (by linarith only [hden])
    · apply (div_le_iff₀ (by linarith only [hden] : 0 < 3 * (4 - y ^ 2) ^ 3 * (1 + y ^ 2))).mpr
      have hh : 380 + 5 * y ^ 2 ≤ 5 * (3 * (4 - y ^ 2) ^ 3 * (1 + y ^ 2)) := by linarith only [hs, hden]
      nlinarith only [mul_le_mul_of_nonneg_left hh (pow_nonneg h₀ 4)]
  have hz : e 0 = 0 := by norm_num [e, d]
  constructor
  · exact nonneg_on_unit hz hd (fun y hy => (hb y hy).1) hx hx1
  · apply sub_nonneg.mp
    apply nonneg_on_unit (f := fun y => y ^ 5 - e y) (g := fun y => 5 * y ^ 4 - v y)
      (by norm_num [hz]) _ _ hx hx1
    · intro y hy
      convert (hasDerivAt_pow 5 y).sub (hd y hy) using 1 <;> rfl
    · exact fun y hy => sub_nonneg.mpr (hb y hy).2

private lemma midpoint_step (t : ℝ) (ht : 0 ≤ t) :
    let u := t + 1
    let e := Real.arctan (1 / u) -
      (Real.log (u + 1 / 2) - Real.log (t + 1 / 2)) +
      (5 / (24 * (t + 1 / 2) ^ 2) - 5 / (24 * (u + 1 / 2) ^ 2))
    0 ≤ e ∧ e ≤ (1 / u) ^ 5 := by
  let u := t + 1
  have hu : 0 < u := by dsimp [u]; linarith
  have h₁ : 1 / u ≤ 1 := (div_le_iff₀ hu).mpr (by dsimp [u]; linarith)
  have ha : 1 + (1 / u) / 2 = (u + 1 / 2) / u := by field_simp
  have hb : 1 - (1 / u) / 2 = (t + 1 / 2) / u := by dsimp [u]; field_simp; ring
  have hpos : 0 < t + 1 / 2 := by linarith
  have he : (20 / 3 * (1 / u) ^ 3) / (4 - (1 / u) ^ 2) ^ 2 =
      5 / (24 * (t + 1 / 2) ^ 2) - 5 / (24 * (u + 1 / 2) ^ 2) := by
    dsimp [u]
    have ht₀ : 0 < 2 * t + 1 := by linarith
    have ht₁ : 0 < 2 * t + 3 := by linarith
    have hd : 4 - (1 / (t + 1)) ^ 2 = (2 * t + 1) * (2 * t + 3) / (t + 1) ^ 2 := by
      field_simp; ring
    rw [hd]
    field_simp [ht₀.ne', ht₁.ne']
    ring
  have h := midpoint_local_bound (by positivity : 0 ≤ 1 / u) h₁
  dsimp only at h
  rw [he, ha, hb, Real.log_div (by positivity) hu.ne', Real.log_div hpos.ne' hu.ne'] at h
  constructor <;> linarith only [h.1, h.2]

private lemma finite_estimate (m n : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) :
    let a := fun k : ℕ => angleSum k - Real.log ((k : ℝ) + 1 / 2) - 5 / (24 * ((k : ℝ) + 1 / 2) ^ 2)
    a m ≤ a n ∧ a n + 1 / (4 * (n : ℝ) ^ 4) ≤ a m + 1 / (4 * (m : ℝ) ^ 4) := by
  let a (k : ℕ) := angleSum k - Real.log ((k : ℝ) + 1 / 2) - 5 / (24 * ((k : ℝ) + 1 / 2) ^ 2)
  change a m ≤ a n ∧ a n + _ ≤ a m + _
  induction n, hmn using Nat.le_induction with
  | base => exact ⟨le_rfl, le_rfl⟩
  | succ n hmn ih =>
    have hn : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    obtain ⟨lo, hi⟩ := midpoint_step (n : ℝ) hn.le
    have difference : (1 / ((n : ℝ) + 1)) ^ 5 ≤ 1 / (4 * (n : ℝ) ^ 4) - 1 / (4 * ((n : ℝ) + 1) ^ 4) := by
      apply sub_nonneg.mp
      field_simp
      ring_nf
      positivity
    have gain : a n ≤ a (n + 1) ∧
        a (n + 1) + 1 / (4 * ((n + 1 : ℕ) : ℝ) ^ 4) ≤ a n + 1 / (4 * (n : ℝ) ^ 4) := by
      dsimp only [a]
      rw [angleSum_succ, Nat.cast_succ]
      constructor <;> linarith only [lo, hi, difference]
    exact ⟨ih.1.trans gain.1, gain.2.trans ih.2⟩

/-- Fourth-order midpoint enclosure of the phase constant at every positive index n. -/
lemma phaseConst_midpoint_bounds (n : ℕ) (hn : 1 ≤ n) :
    let d := fun y : ℝ => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
    let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
    let a := angleSum n - Real.log ((n : ℝ) + 1 / 2) - 5 / (24 * ((n : ℝ) + 1 / 2) ^ 2)
    a ≤ c ∧ c ≤ a + 1 / (4 * (n : ℝ) ^ 4) := by
  let d : ℝ → ℝ := fun y => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
  let c : ℝ := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
  let a (k : ℕ) := angleSum k - Real.log ((k : ℝ) + 1 / 2) - 5 / (24 * ((k : ℝ) + 1 / 2) ^ 2)
  have hsum : Tendsto (fun k : ℕ => -Real.log (1 / 2) -
      ∑ i ∈ range k, d (1 / ((i : ℝ) + 1))) atTop (𝓝 c) := by
    simpa only [c] using tendsto_const_nhds.sub phaseDefect_summable.hasSum.tendsto_sum_nat
  have hcorr : Tendsto (fun k : ℕ => 5 / (24 * ((k : ℝ) + 1 / 2) ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => (k : ℝ) + 1 / 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have h2 : Tendsto (fun k : ℕ => 24 * ((k : ℝ) + 1 / 2) ^ 2) atTop atTop :=
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp h1).const_mul_atTop (by norm_num)
    exact tendsto_const_nhds.div_atTop h2
  have ha_tendsto : Tendsto a atTop (𝓝 c) := by
    have hsub := hsum.sub hcorr
    rw [sub_zero] at hsub
    refine hsub.congr fun k => ?_
    dsimp only [a]
    rw [angleSum_sub_log_eq k]
  constructor
  · exact ge_of_tendsto ha_tendsto ((eventually_ge_atTop n).mono fun k hk => (finite_estimate n k hn hk).1)
  · exact le_of_tendsto ha_tendsto ((eventually_ge_atTop n).mono fun k hk => by
      have h2 := (finite_estimate n k hn hk).2
      have hpos : (0 : ℝ) ≤ 1 / (4 * (k : ℝ) ^ 4) := by positivity
      linarith only [h2, hpos])

private lemma phaseConst_coarse :
    let d := fun y : ℝ => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
    let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
    (0.15 : ℝ) < c ∧ c < (0.62 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := phaseConst_midpoint_bounds 1 le_rfl
  dsimp only at hlo hhi ⊢
  have ha1 : angleSum 1 = Real.pi / 4 := by
    simp [angleSum, Real.arctan_one]
  have hlog_hi : Real.log ((1 : ℝ) + 1 / 2) ≤ 1 / 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
    norm_num at h ⊢
    linarith
  have hlog_lo : (1 : ℝ) / 3 ≤ Real.log ((1 : ℝ) + 1 / 2) := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 / 3 by norm_num)
    have hinv : Real.log ((2 : ℝ) / 3) = -Real.log ((1 : ℝ) + 1 / 2) := by
      rw [show ((1 : ℝ) + 1 / 2) = ((2 : ℝ) / 3)⁻¹ by norm_num, Real.log_inv, neg_neg]
    linarith
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  constructor <;> linarith only [hlo, hhi, ha1, hlog_hi, hlog_lo, hpi_lo, hpi_hi]

private lemma complementary_angles (n : ℕ) :
    (∑ j ∈ Icc 1 n, Real.arctan j) + angleSum n = (n : ℝ) * (Real.pi / 2) := by
  unfold angleSum
  rw [← sum_add_distrib]
  calc
    _ = ∑ _j ∈ Icc 1 n, Real.pi / 2 := by
      apply sum_congr rfl
      intro j hj
      have hp : 0 < (j : ℝ) := by exact_mod_cast (mem_Icc.mp hj).1
      rw [one_div, Real.arctan_inv_of_pos hp]
      ring
    _ = _ := by simp [Nat.card_Icc, nsmul_eq_mul]

private lemma arctan_abs_le (t : ℝ) : |Real.arctan t| ≤ |t| := by
  have up : ∀ u : ℝ, 0 ≤ u → Real.arctan u ≤ u := fun u hu => by
    simpa only [Real.tan_arctan] using
      Real.le_tan (Real.arctan_nonneg.mpr hu) (Real.arctan_lt_pi_div_two u)
  rcases le_or_gt 0 t with h | h
  · simpa [abs_of_nonneg h, abs_of_nonneg (Real.arctan_nonneg.mpr h)] using up t h
  · simpa [abs_of_nonpos h.le, abs_of_nonpos (Real.arctan_le_zero.mpr h.le)] using
      up (-t) (neg_nonneg.mpr h.le)

/-- Integral tangent quotient pins the complementary angle sum to a half-period of opposite parity. -/
lemma angle_near_grid_odd {n : ℕ} {m : ℤ} (hm : B n = A n * m) (hm0 : m ≠ 0) :
    ∃ k : ℤ, Odd ((n : ℤ) - k) ∧ |angleSum n - (k : ℝ) * (Real.pi / 2)| ≤ 1 / |(m : ℝ)| := by
  let θ := ∑ j ∈ Icc 1 n, Real.arctan j
  let ε := Real.arctan (1 / (m : ℝ))
  obtain ⟨c, _hc, hcos, hsin⟩ := ArctanTrigBridge.scaled_coordinates n
  have hε : Real.sin ε = (1 / (m : ℝ)) * Real.cos ε := by
    apply (div_eq_iff (Real.cos_arctan_pos _).ne').mp
    exact (Real.tan_eq_sin_div_cos _).symm.trans (Real.tan_arctan _)
  have zm : (m : ℝ) ≠ 0 := by exact_mod_cast hm0
  have hzero : Real.cos (θ + ε) = 0 := by
    rw [Real.cos_add, hε]
    dsimp only [θ]
    rw [hcos, hsin, hm, Int.cast_mul]
    field_simp
    ring
  obtain ⟨r, hr⟩ := Real.cos_eq_zero_iff.mp hzero
  refine ⟨(n : ℤ) - (2 * r + 1), ⟨r, by ring⟩, ?_⟩
  have hs := complementary_angles n
  change θ + angleSum n = _ at hs
  have he : angleSum n - (((n : ℤ) - (2 * r + 1) : ℤ) : ℝ) * (Real.pi / 2) = ε := by
    push_cast
    linarith only [hs, hr]
  rw [he]
  simpa only [ε, abs_div, abs_one] using arctan_abs_le (1 / (m : ℝ))

private lemma exp_ge_hundred_sq {n : ℕ} (hn : 2 ^ 64 ≤ n) : 100 * n ^ 2 ≤ 2 ^ (n / 8) := by
  have aux (k : ℕ) (hk : 32 ≤ k) : 100 * (8 * (k + 1)) ^ 2 ≤ 2 ^ k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [pow_succ 2 k]
      have hsq : (k + 2) ^ 2 ≤ 2 * (k + 1) ^ 2 := by nlinarith only [hk]
      nlinarith only [ih, hsq]
  have hle : n ≤ 8 * (n / 8 + 1) := by omega
  have hsq : n ^ 2 ≤ (8 * (n / 8 + 1)) ^ 2 := Nat.pow_le_pow_left hle 2
  exact (Nat.mul_le_mul_left 100 hsq).trans (aux (n / 8) (by omega))

/-- For n >= 2^64 and an exponentially large integer quotient, the log-scale phase sits in
(1/(6n^2), 1/(4n^2)) below k*pi/2 - c for a unique natural k >= 29 of opposite parity. -/
lemma localize_large {n : ℕ} {m : ℤ} (hn : 2 ^ 64 ≤ n)
    (hmb : 2 ^ (n / 8) ≤ m.natAbs) (hm : B n = A n * m) :
    let d := fun y : ℝ => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
    let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
    ∃ k : ℕ, 29 ≤ k ∧ Odd ((n : ℤ) - (k : ℤ)) ∧
      1 / (6 * (n : ℝ) ^ 2) < (k : ℝ) * (Real.pi / 2) - c - Real.log ((n : ℝ) + 1 / 2) ∧
      (k : ℝ) * (Real.pi / 2) - c - Real.log ((n : ℝ) + 1 / 2) < 1 / (4 * (n : ℝ) ^ 2) := by
  let d : ℝ → ℝ := fun y => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
  let c : ℝ := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
  have hm_big : 100 * n ^ 2 ≤ m.natAbs := (exp_ge_hundred_sq hn).trans hmb
  have hm0 : m ≠ 0 := by
    intro h
    subst h
    simp only [Int.natAbs_zero] at hm_big
    nlinarith only [hn, hm_big]
  obtain ⟨kz, hodd, hgrid⟩ := angle_near_grid_odd hm hm0
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn_big : (2 ^ 64 : ℝ) ≤ n := by exact_mod_cast hn
  have hmR : 100 * (n : ℝ) ^ 2 ≤ |(m : ℝ)| := by
    have h1 : (100 * (n : ℤ) ^ 2) ≤ |m| := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hm_big
    exact_mod_cast h1
  have hrecip : 1 / |(m : ℝ)| ≤ 1 / (100 * (n : ℝ) ^ 2) :=
    one_div_le_one_div_of_le (by positivity) hmR
  have hdist : |angleSum n - (kz : ℝ) * (Real.pi / 2)| ≤ 1 / (100 * (n : ℝ) ^ 2) :=
    hgrid.trans hrecip
  obtain ⟨habs_lo, habs_hi⟩ := abs_le.mp hdist
  obtain ⟨hmid_lo, hmid_hi⟩ := phaseConst_midpoint_bounds n (by omega)
  dsimp only at hmid_lo hmid_hi
  change angleSum n - Real.log ((n : ℝ) + 1 / 2) - 5 / (24 * ((n : ℝ) + 1 / 2) ^ 2) ≤ c at hmid_lo
  change c ≤ angleSum n - Real.log ((n : ℝ) + 1 / 2) - 5 / (24 * ((n : ℝ) + 1 / 2) ^ 2) +
    1 / (4 * (n : ℝ) ^ 4) at hmid_hi
  have h5_lo : 1 / (5 * (n : ℝ) ^ 2) ≤ 5 / (24 * ((n : ℝ) + 1 / 2) ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hn_big]
  have h5_hi : 5 / (24 * ((n : ℝ) + 1 / 2) ^ 2) ≤ 5 / (24 * (n : ℝ) ^ 2) := by
    gcongr
    linarith
  have h4_small : 1 / (4 * (n : ℝ) ^ 4) ≤ 1 / (100 * (n : ℝ) ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h25 : (25 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn_big]
    have h4eq : (n : ℝ) ^ 4 = (n : ℝ) ^ 2 * (n : ℝ) ^ 2 := by ring
    nlinarith only [h25, h4eq, sq_nonneg (n : ℝ)]
  have hgap_lo : 1 / (6 * (n : ℝ) ^ 2) <
      (kz : ℝ) * (Real.pi / 2) - c - Real.log ((n : ℝ) + 1 / 2) := by
    have hdiff : 1 / (6 * (n : ℝ) ^ 2) <
        1 / (5 * (n : ℝ) ^ 2) - 1 / (100 * (n : ℝ) ^ 2) - 1 / (100 * (n : ℝ) ^ 2) := by
      have : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
      field_simp
      linarith
    linarith only [hmid_hi, h5_lo, h4_small, habs_hi, hdiff]
  have hgap_hi : (kz : ℝ) * (Real.pi / 2) - c - Real.log ((n : ℝ) + 1 / 2) <
      1 / (4 * (n : ℝ) ^ 2) := by
    have hdiff : 5 / (24 * (n : ℝ) ^ 2) + 1 / (100 * (n : ℝ) ^ 2) < 1 / (4 * (n : ℝ) ^ 2) := by
      have : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
      field_simp
      linarith
    linarith only [hmid_lo, h5_hi, habs_lo, hdiff]
  have hlog_lb : 64 * Real.log 2 ≤ Real.log ((n : ℝ) + 1 / 2) := by
    have hle : ((2 : ℝ) ^ 64) ≤ (n : ℝ) + 1 / 2 := by linarith only [hn_big]
    have h := Real.log_le_log (by positivity) hle
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have hk_lb : (28 : ℝ) < (kz : ℝ) := by
    have hc : (0.15 : ℝ) < c := phaseConst_coarse.1
    have hlog2 := Real.log_two_gt_d9
    have hpi_hi := Real.pi_lt_d4
    have hpi_pos := Real.pi_pos
    have hpos_gap : (0 : ℝ) < 1 / (6 * (n : ℝ) ^ 2) := by positivity
    by_contra! hle
    have hmul : (kz : ℝ) * (Real.pi / 2) ≤ 28 * (Real.pi / 2) :=
      mul_le_mul_of_nonneg_right hle (by positivity)
    linarith only [hmul, hgap_lo, hpos_gap, hlog_lb, hc, hlog2, hpi_hi]
  have hkz_ge : (29 : ℤ) ≤ kz := by
    have hlt : (28 : ℤ) < kz := by exact_mod_cast hk_lb
    omega
  refine ⟨kz.toNat, by omega, ?_, ?_, ?_⟩
  · have hcast : ((kz.toNat : ℕ) : ℤ) = kz := Int.toNat_of_nonneg (by omega)
    simpa only [hcast] using hodd
  · have hcast : ((kz.toNat : ℕ) : ℝ) = (kz : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ kz by omega)
    simpa only [hcast] using hgap_lo
  · have hcast : ((kz.toNat : ℕ) : ℝ) = (kz : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ kz by omega)
    simpa only [hcast] using hgap_hi

/-- Exponential form of the phase window pins n uniquely as the floor of exp(k*pi/2 - c). -/
lemma exp_window_of_log {k n : ℕ} (hn : 2 ^ 64 ≤ n) (hk : 57 ≤ k) :
    let d := fun y : ℝ => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
    let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
    1 / (6 * (n : ℝ) ^ 2) < (k : ℝ) * (Real.pi / 2) - c - Real.log ((n : ℝ) + 1 / 2) →
    (k : ℝ) * (Real.pi / 2) - c - Real.log ((n : ℝ) + 1 / 2) < 1 / (4 * (n : ℝ) ^ 2) →
    let t := Real.exp ((k : ℝ) * (Real.pi / 2) - c)
    ⌊t⌋₊ = n ∧ 2 ^ 128 ≤ n ∧
      (n : ℝ) + 1 / 2 + 1 / (6 * (n : ℝ)) < t ∧ t < (n : ℝ) + 1 / 2 + 1 / (3 * (n : ℝ)) := by
  intro d c hlo hhi
  let t := Real.exp ((k : ℝ) * (Real.pi / 2) - c)
  let δ := (k : ℝ) * (Real.pi / 2) - c - Real.log ((n : ℝ) + 1 / 2)
  have hn_big : (2 ^ 64 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hhalf_pos : (0 : ℝ) < (n : ℝ) + 1 / 2 := by positivity
  have ht_eq : t = ((n : ℝ) + 1 / 2) * Real.exp δ := by
    dsimp only [t, δ]
    rw [Real.exp_sub ((k : ℝ) * (Real.pi / 2) - c), Real.exp_log hhalf_pos,
      mul_div_cancel₀ _ hhalf_pos.ne']
  have ht_lo : (n : ℝ) + 1 / 2 + 1 / (6 * (n : ℝ)) < t := by
    have hexp : 1 + δ ≤ Real.exp δ := by linarith only [Real.add_one_le_exp δ]
    have hmul : ((n : ℝ) + 1 / 2) * (1 + 1 / (6 * (n : ℝ) ^ 2)) < t := by
      rw [ht_eq]
      have h1 : 1 + 1 / (6 * (n : ℝ) ^ 2) < 1 + δ := by dsimp only [δ]; linarith only [hlo]
      have h2 := mul_lt_mul_of_pos_left h1 hhalf_pos
      have h3 := mul_le_mul_of_nonneg_left hexp hhalf_pos.le
      linarith only [h2, h3]
    have halg : (n : ℝ) + 1 / 2 + 1 / (6 * (n : ℝ)) ≤
        ((n : ℝ) + 1 / 2) * (1 + 1 / (6 * (n : ℝ) ^ 2)) := by
      field_simp
      linarith
    linarith only [hmul, halg]
  have ht_hi : t < (n : ℝ) + 1 / 2 + 1 / (3 * (n : ℝ)) := by
    have hδ_lt : δ < 1 / (4 * (n : ℝ) ^ 2) := hhi
    have h1m_pos : (0 : ℝ) < 1 - 1 / (4 * (n : ℝ) ^ 2) := by
      have : (1 : ℝ) < 4 * (n : ℝ) ^ 2 := by nlinarith only [hn_big]
      have : 1 / (4 * (n : ℝ) ^ 2) < 1 := (div_lt_one (by positivity)).mpr this
      linarith
    have h1mδ : 1 - δ ≤ Real.exp (-δ) := by linarith only [Real.add_one_le_exp (-δ)]
    have h1m_le : 1 - 1 / (4 * (n : ℝ) ^ 2) < Real.exp (-δ) := by linarith only [hδ_lt, h1mδ]
    have hexp_hi : Real.exp δ < 1 / (1 - 1 / (4 * (n : ℝ) ^ 2)) := by
      rw [Real.exp_neg] at h1m_le
      have hinv := (one_div_lt_one_div (inv_pos.mpr (Real.exp_pos δ)) h1m_pos).mpr h1m_le
      simpa only [one_div, inv_inv] using hinv
    have hmul : t < ((n : ℝ) + 1 / 2) / (1 - 1 / (4 * (n : ℝ) ^ 2)) := by
      have h1 := mul_lt_mul_of_pos_left hexp_hi hhalf_pos
      rw [← ht_eq, mul_one_div] at h1
      exact h1
    have halg : ((n : ℝ) + 1 / 2) / (1 - 1 / (4 * (n : ℝ) ^ 2)) ≤
        (n : ℝ) + 1 / 2 + 1 / (3 * (n : ℝ)) := by
      rw [div_le_iff₀ h1m_pos]
      have h4n2 : 4 * (n : ℝ) ^ 2 - 1 > 0 := by nlinarith only [hn_big]
      have hclear : (1 - 1 / (4 * (n : ℝ) ^ 2)) = (4 * (n : ℝ) ^ 2 - 1) / (4 * (n : ℝ) ^ 2) := by
        field_simp
      rw [hclear]
      rw [← sub_nonneg]
      have hcomb : ((n : ℝ) + 1 / 2 + 1 / (3 * (n : ℝ))) *
          ((4 * (n : ℝ) ^ 2 - 1) / (4 * (n : ℝ) ^ 2)) - ((n : ℝ) + 1 / 2) =
          (2 * (n : ℝ) ^ 2 - 3 * (n : ℝ) - 2) / (24 * (n : ℝ) ^ 3) := by
        field_simp
        ring
      rw [hcomb]
      apply div_nonneg _ (by positivity)
      nlinarith only [hn_big]
    linarith only [hmul, halg]
  have hfloor : ⌊t⌋₊ = n := by
    have h6pos : (0 : ℝ) < 1 / (6 * (n : ℝ)) := by positivity
    rw [Nat.floor_eq_iff (by linarith only [ht_lo, hn_pos, h6pos] : 0 ≤ t)]
    have h13 : 1 / (3 * (n : ℝ)) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith only [hn_big]
    constructor <;> linarith only [ht_lo, ht_hi, h13, hn_pos, h6pos]
  have hn128 : 2 ^ 128 ≤ n := by
    have hkR : (57 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hpi := Real.pi_gt_d4
    have hc : c < (0.62 : ℝ) := phaseConst_coarse.2
    have hlog2 := Real.log_two_lt_d9
    have hexp_arg : 128 * Real.log 2 < (k : ℝ) * (Real.pi / 2) - c := by
      nlinarith only [hkR, hpi, hc, hlog2]
    have ht_big : (2 : ℝ) ^ 128 < t := by
      have h2 : (2 : ℝ) ^ 128 = Real.exp (128 * Real.log 2) := by
        rw [← Real.exp_log (show (0 : ℝ) < (2 : ℝ) ^ 128 by positivity), Real.log_pow]
        norm_num
      rw [h2]
      exact Real.exp_lt_exp.mpr hexp_arg
    have hle : (2 ^ 128 : ℕ) ≤ ⌊t⌋₊ :=
      Nat.le_floor (by exact_mod_cast ht_big.le)
    rwa [hfloor] at hle
  exact ⟨hfloor, hn128, ht_lo, ht_hi⟩

-- 2-adic parity of m from R2's product_two valuation theorem

private lemma natAbs_sq_add_one_val2 (u : ℕ) : (1 + u ^ 2).factorization 2 = u % 2 := by
  by_cases he : u % 2 = 0
  · rw [he]
    apply Nat.factorization_eq_zero_of_not_dvd
    obtain ⟨q, rfl⟩ : ∃ q, u = 2 * q := ⟨u / 2, by omega⟩
    rw [show 1 + (2 * q) ^ 2 = 2 * (2 * q * q) + 1 by ring]
    omega
  · have ho : u % 2 = 1 := by omega
    rw [ho]
    obtain ⟨q, rfl⟩ : ∃ q, u = 2 * q + 1 := ⟨u / 2, by omega⟩
    let w := 2 * (q * q + q) + 1
    have hprod : 1 + (2 * q + 1) ^ 2 = 2 * w := by dsimp [w]; ring
    have hodd : ¬ 2 ∣ w := by dsimp [w]; omega
    have hw : w ≠ 0 := by dsimp [w]; omega
    rw [hprod, Nat.factorization_mul (by decide : 2 ≠ 0) hw, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hodd, Nat.add_zero]
    exact Nat.prime_two.factorization_self

/-- The 2-adic valuation of the Gaussian norm fixes the parity of any integer quotient. -/
lemma quotient_parity {n : ℕ} {m : ℤ} (hm : B n = A n * m) :
    m.natAbs % 2 = ((n + 1) / 2) % 2 := by
  have hnorm : (∏ k ∈ Icc 1 n, (k ^ 2 + 1)) = (A n).natAbs ^ 2 * (1 + m.natAbs ^ 2) := by
    rw [ArctanGlobal.product_norm, hm, Int.natAbs_mul]
    ring
  have hA0 : (A n).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (ArctanGlobal.real_ne_zero n)
  have hval := congrArg (fun x : ℕ => x.factorization 2) hnorm
  rw [ArctanCert.Valuations.product_two,
    Nat.factorization_mul (pow_ne_zero 2 hA0) (by positivity),
    Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    natAbs_sq_add_one_val2] at hval
  omega

-- Inert-prime sieve: for every prime p = 3 mod 4, p does not divide A (n % p)

private lemma coord_succ (n : ℕ) :
    A (n + 1) = A n - B n * ((n : ℤ) + 1) ∧ B (n + 1) = A n * ((n : ℤ) + 1) + B n := by
  have h : gaussProd (n + 1) = gaussProd n * (⟨1, ((n + 1 : ℕ) : ℤ)⟩ : GaussianInt) :=
    Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1) _
  constructor <;> simp [A, B, h, Zsqrtd.re_mul, Zsqrtd.im_mul]
  ring

private lemma coord_mod_succ (p n : ℕ) :
    (A (n + 1) : ZMod p) = (A n : ZMod p) - (B n : ZMod p) * ((n : ZMod p) + 1) ∧
    (B (n + 1) : ZMod p) = (A n : ZMod p) * ((n : ZMod p) + 1) + (B n : ZMod p) := by
  obtain ⟨ha, hb⟩ := coord_succ n
  simp [ha, hb]

private lemma shift_mod {p : ℕ} (hb : (B p : ZMod p) = 0) (n : ℕ) :
    (A (p + n) : ZMod p) = (A p : ZMod p) * (A n : ZMod p) ∧
    (B (p + n) : ZMod p) = (A p : ZMod p) * (B n : ZMod p) := by
  induction n with
  | zero =>
    have hA : A 0 = 1 := by decide
    have hB : B 0 = 0 := by decide
    simp [hb, hA, hB]
  | succ n ih =>
    obtain ⟨aa, bb⟩ := coord_mod_succ p (p + n)
    obtain ⟨a, b⟩ := coord_mod_succ p n
    rw [Nat.add_succ, aa, bb, a, b, ih.1, ih.2]
    simp only [Nat.cast_add, ZMod.natCast_self, zero_add]
    constructor <;> ring

private lemma coordinates_mod {p : ℕ} (hb : (B p : ZMod p) = 0) (n : ℕ) :
    (A n : ZMod p) = (A p : ZMod p) ^ (n / p) * (A (n % p) : ZMod p) ∧
    (B n : ZMod p) = (A p : ZMod p) ^ (n / p) * (B (n % p) : ZMod p) := by
  have blocks (r k : ℕ) :
      (A (p * k + r) : ZMod p) = (A p : ZMod p) ^ k * (A r : ZMod p) ∧
      (B (p * k + r) : ZMod p) = (A p : ZMod p) ^ k * (B r : ZMod p) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := shift_mod hb (p * k + r)
      rw [show p * (k + 1) + r = p + (p * k + r) by ring, h.1, h.2, ih.1, ih.2, pow_succ]
      constructor <;> ring
  simpa only [Nat.div_add_mod] using blocks (n % p) (n / p)

private lemma finite_field_prod {K S : Type*} [Field K] [Fintype K] [CommRing S] [Algebra K S] (z : S) :
    (∏ k : K, (z - algebraMap K S k)) = z ^ (Fintype.card K) - z := by
  classical
  let f : Polynomial K := Polynomial.X ^ (Fintype.card K) - Polynomial.X
  have hr : f.roots = Finset.univ.val := FiniteField.roots_X_pow_card_sub_X K
  have hm : f.Monic := Polynomial.monic_X_pow_sub (by simpa using (Fintype.one_lt_card (α := K)))
  have hd : f.natDegree = Fintype.card K :=
    FiniteField.X_pow_card_sub_X_natDegree_eq K Fintype.one_lt_card
  have hp := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm (by rw [hr, hd]; rfl)
  rw [hr] at hp
  change (∏ k : K, (Polynomial.X - Polynomial.C k)) = f at hp
  simpa [f] using congrArg (Polynomial.aeval z) hp

private lemma full_residues {p : ℕ} [NeZero p] {S : Type*} [CommMonoid S] (f : ZMod p → S) :
    (∏ k ∈ Finset.Icc 1 p, f (k : ZMod p)) = ∏ k : ZMod p, f k := by
  let e : ZMod p ≃ Fin p := {
    toFun := fun k => ⟨k.val, k.val_lt⟩
    invFun := fun i => (i.val : ZMod p)
    left_inv := fun k => ZMod.natCast_zmod_val k
    right_inv := fun i => Fin.ext (by simp [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]) }
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_eq_prod_range]
  simp only [Nat.add_sub_cancel_right, Nat.cast_add, Nat.cast_one]
  rw [← Fin.prod_univ_eq_prod_range (fun k : ℕ => f (1 + (k : ZMod p)))]
  exact (e.symm.trans (Equiv.addLeft 1)).prod_comp f

private lemma inert_block {p : ℕ} (hp : Nat.Prime p) (h : p % 4 = 3) :
    (A p : ZMod p) = 2 ∧ (B p : ZMod p) = 0 := by
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  let j : QuadraticAlgebra (ZMod p) (-1) 0 := QuadraticAlgebra.omega
  let ι := algebraMap (ZMod p) (QuadraticAlgebra (ZMod p) (-1) 0)
  let φ : GaussianInt →+* QuadraticAlgebra (ZMod p) (-1) 0 := {
    toFun := fun z => ⟨(z.re : ZMod p), (z.im : ZMod p)⟩
    map_zero' := by ext <;> simp
    map_one' := by ext <;> simp
    map_add' := by intro z w; ext <;> simp
    map_mul' := by intro z w; ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul] }
  have hj : j ^ 2 = -1 := by ext <;> simp [j, pow_two]
  have hpow4 (z : QuadraticAlgebra (ZMod p) (-1) 0) (hz : z ^ 2 = -1) : z ^ p = -z := by
    have h₄ : z ^ 4 = 1 := by rw [show 4 = 2 * 2 by decide, pow_mul, hz]; ring
    have h₃ : z ^ 3 = -z := by rw [pow_succ, hz, neg_one_mul]
    calc
      z ^ p = z ^ (4 * (p / 4) + 3) := congrArg (z ^ ·) (by omega)
      _ = -z := by rw [pow_add, pow_mul, h₄, one_pow, one_mul, h₃]
  have hφ (k : ℕ) : φ (⟨1, (k : ℤ)⟩ : GaussianInt) = 1 + j * ι (k : ZMod p) := by
    ext <;> simp [φ, j, ι]
  have hf (k : ZMod p) : 1 + j * ι k = (-j) * (j - ι k) := by linear_combination hj
  have hblock : φ (gaussProd p) = 2 := calc
    _ = ∏ k ∈ Finset.Icc 1 p, (1 + j * ι (k : ZMod p)) := by
      rw [gaussProd, map_prod]; exact Finset.prod_congr rfl fun k _ => hφ k
    _ = ∏ k : ZMod p, (1 + j * ι k) := full_residues (fun k => 1 + j * ι k)
    _ = (-j) ^ p * (j ^ p - j) := by
      simp only [hf, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ZMod.card]
      rw [finite_field_prod j, ZMod.card]
    _ = 2 := by
      rw [hpow4 j hj, hpow4 (-j) (by simpa using hj)]
      linear_combination -2 * hj
  exact ⟨congrArg QuadraticAlgebra.re hblock, congrArg QuadraticAlgebra.im hblock⟩

/-- Every integral index avoids all inert prime roots in the prefix real coordinate. -/
lemma inert_not_dvd_A {n : ℕ} {m : ℤ} (hm : B n = A n * m)
    {p : ℕ} (hp : p.Prime) (hmod : p % 4 = 3) : ¬ (p : ℤ) ∣ A (n % p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  intro ha
  obtain ⟨hpa, hpb⟩ := inert_block hp hmod
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide) hd
    omega
  have hAp : (A p : ZMod p) ≠ 0 := hpa ▸ htwo
  have hBr : (B (n % p) : ZMod p) ≠ 0 := by
    intro hb
    have hnorm : ((∏ k ∈ Icc 1 (n % p), (k ^ 2 + 1) : ℕ) : ℤ) = A (n % p) ^ 2 + B (n % p) ^ 2 :=
      ArctanGlobal.product_norm_int (n % p)
    have hAz : (A (n % p) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ha
    have h0 : (((∏ k ∈ Icc 1 (n % p), (k ^ 2 + 1) : ℕ) : ℤ) : ZMod p) = 0 := by
      rw [hnorm]; push_cast; rw [hAz, hb]; ring
    have hd : p ∣ ∏ k ∈ Icc 1 (n % p), (k ^ 2 + 1) := by
      exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
    have hpos : 0 < ∏ k ∈ Icc 1 (n % p), (k ^ 2 + 1) := Finset.prod_pos fun _ _ => by positivity
    have hval := (hp.dvd_iff_one_le_factorization hpos.ne').mp hd
    have hzero := ArctanGlobal.inert_order_zero (n % p) hp hmod
    omega
  obtain ⟨hAn, hBn⟩ := coordinates_mod hpb n
  have hAz : (A (n % p) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ha
  rw [hAz, mul_zero] at hAn
  have hBn0 : (B n : ZMod p) ≠ 0 := hBn ▸ mul_ne_zero (pow_ne_zero _ hAp) hBr
  have hBn_eq : (B n : ZMod p) = (A n : ZMod p) * (m : ZMod p) := by
    simpa only [Int.cast_mul] using congrArg (fun z : ℤ => (z : ZMod p)) hm
  rw [hAn, zero_mul] at hBn_eq
  exact hBn0 hBn_eq

end ArctanR2H2Phase

namespace OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R2_H2_R1

open Arxiv.«2607.05739» Finset

/-- Every half-period crossing from 2^64 through 2^128 (29 <= k <= 56) avoids the
shrinking logarithmic half-integer window. -/
def H1 : Prop :=
  let d := fun x : ℝ => Real.log (1 + x / 2) - Real.log (1 - x / 2) - Real.arctan x
  let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
  ∀ k : ℕ, 29 ≤ k → k ≤ 56 →
    ∀ n : ℕ, 2 ^ 64 ≤ n →
      1 / (6 * (n : ℝ) ^ 2) < (k : ℝ) * (Real.pi / 2) - c - Real.log ((n : ℝ) + 1 / 2) →
      (k : ℝ) * (Real.pi / 2) - c - Real.log ((n : ℝ) + 1 / 2) < 1 / (4 * (n : ℝ) ^ 2) →
      False

/-- Every surviving half-period crossing above 2^128 (k >= 57) satisfies the exact floor
formula, shrinking half-integer window, opposite parity, inert-prime sieve, 2-adic parity,
exponential quotient lower bound, and all signed prime-power congruences, yet is not integral. -/
def H2 : Prop :=
  let d := fun x : ℝ => Real.log (1 + x / 2) - Real.log (1 - x / 2) - Real.arctan x
  let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
  ∀ k : ℕ, 57 ≤ k →
    let t := Real.exp ((k : ℝ) * (Real.pi / 2) - c)
    let n := ⌊t⌋₊
    2 ^ 128 ≤ n →
    Odd ((n : ℤ) - (k : ℤ)) →
    (n : ℝ) + 1 / 2 + 1 / (6 * (n : ℝ)) < t →
    t < (n : ℝ) + 1 / 2 + 1 / (3 * (n : ℝ)) →
    (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ (p : ℤ) ∣ A (n % p)) →
    ∀ m : ℤ, 2 ^ (n / 8) ≤ m.natAbs →
      m.natAbs % 2 = ((n + 1) / 2) % 2 →
      (∀ (p e d : ℕ) (u : ℤ), p.Prime → 0 < d → (p : ℤ) ^ (e + d) ∣ 1 + u ^ 2 →
        (p : ℤ) ^ (e + d) ∣ (∏ i ∈ Icc 1 n, (1 + u * (i : ℤ))) →
        (¬ (p : ℤ) ^ (e + 1) ∣ (∏ i ∈ Icc 1 n, (1 - u * (i : ℤ)))) → (p : ℤ) ^ d ∣ m - u) →
      B n ≠ A n * m

theorem main : H1 → H2 → OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R2.H2 := by
  intro h1 h2 j hj
  let N := 4 ^ j
  let C := (Ico N (4 * N)).filter (fun n : ℕ => 8 * (n : ℤ) * |A n| ≤ |B n|)
  dsimp only
  intro hC m hmb hcert hm
  let n := C.max' hC
  have hmem : n ∈ C := C.max'_mem hC
  have hn_lo : N ≤ n := (Finset.mem_Ico.mp (Finset.mem_filter.mp hmem).1).1
  have hN_ge : 4 ^ 32 ≤ N := Nat.pow_le_pow_right (by decide) hj
  have hn64 : 2 ^ 64 ≤ n := by
    have : 2 ^ 64 = 4 ^ 32 := by decide
    omega
  obtain ⟨k, hk29, hodd, hlo, hhi⟩ := ArctanR2H2Phase.localize_large hn64 hmb hm
  by_cases hsmall : k ≤ 56
  · exact h1 k hk29 hsmall n hn64 hlo hhi
  · have hk57 : 57 ≤ k := by omega
    obtain ⟨hfloor, hn128, htlo, hthi⟩ := ArctanR2H2Phase.exp_window_of_log hn64 hk57 hlo hhi
    have hinert : ∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ (p : ℤ) ∣ A (n % p) :=
      fun p hp hmod => ArctanR2H2Phase.inert_not_dvd_A hm hp hmod
    have hpar : m.natAbs % 2 = ((n + 1) / 2) % 2 := ArctanR2H2Phase.quotient_parity hm
    have htail := h2 k hk57
    dsimp only at htail
    rw [hfloor] at htail
    exact htail hn128 hodd htlo hthi hinert m hmb hpar hcert hm

end OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R2_H2_R1
