import OMAReductions.R_oeis_a395412_R1_H2_R1
import Mathlib

namespace OMA.P_oeis_a395412_R1_H2_R1_H2
open Filter Finset ArithmeticFunction
open scoped Topology ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-- For squarefree `a`, the squares dividing `b ^ 2 * a` are those of divisors of `b`. -/
theorem sq_dvd_iff {a b d : ℕ} (ha : Squarefree a) (hb : 0 < b) :
    d ^ 2 ∣ b ^ 2 * a ↔ d ∣ b := by
  constructor
  · intro h
    obtain ⟨m, n, hc, hd, hb'⟩ := Nat.exists_coprime d b
    have hg : 0 < Nat.gcd d b := Nat.gcd_pos_of_pos_right _ hb
    generalize Nat.gcd d b = g at hd hb' hg
    subst hd
    subst hb'
    have h1 : g ^ 2 * m ^ 2 ∣ g ^ 2 * (n ^ 2 * a) := by
      convert h using 1 <;> ring
    have h2 : m ^ 2 ∣ n ^ 2 * a := Nat.dvd_of_mul_dvd_mul_left (by positivity) h1
    have h3 : m ^ 2 ∣ a := (Nat.Coprime.pow 2 2 hc).dvd_of_dvd_mul_left h2
    have h4 : m = 1 := Nat.isUnit_iff.mp (ha m (by rwa [← sq]))
    rw [h4]
    exact mul_dvd_mul_right (one_dvd n) g
  · intro h
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd h 2) a

theorem indicator (M n : ℕ) (hn : 0 < n) (hM : n ≤ M) :
    (∑ d ∈ Icc 1 M, if d ^ 2 ∣ n then μ d else 0) = if Squarefree n then 1 else 0 := by
  obtain ⟨a, b, hab, ha⟩ := Nat.sq_mul_squarefree n
  have hb : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · subst h
      simp at hab
      omega
    · exact h
  have ha0 : 0 < a := Nat.pos_of_ne_zero ha.ne_zero
  have hset : (Icc 1 M).filter (fun d => d ^ 2 ∣ n) = b.divisors := by
    ext d
    rw [mem_filter, mem_Icc, Nat.mem_divisors, ← hab, sq_dvd_iff ha hb]
    constructor
    · rintro ⟨_, h⟩
      exact ⟨h, hb.ne'⟩
    · rintro ⟨h, _⟩
      have h1 := Nat.le_of_dvd hb h
      have h2 := Nat.pos_of_dvd_of_pos h hb
      have h3 : b ≤ n := by rw [← hab]; nlinarith
      exact ⟨⟨h2, by omega⟩, h⟩
  have hsum : ∑ d ∈ b.divisors, μ d = if b = 1 then 1 else 0 := by
    have h := congrArg (fun f : ArithmeticFunction ℤ => f b) coe_zeta_mul_moebius
    simpa only [coe_zeta_mul_apply, one_apply] using h
  rw [← sum_filter, hset, hsum]
  have hiff : b = 1 ↔ Squarefree n := by
    constructor
    · intro h
      rw [← hab, h]
      simpa using ha
    · intro h
      exact Nat.isUnit_iff.mp (h b ⟨a, by rw [← hab]; ring⟩)
  simp only [hiff]

theorem count (M : ℕ) :
    (((Ioc 0 M).filter Squarefree).card : ℤ) = ∑ d ∈ Icc 1 M, μ d * ((M / d ^ 2 : ℕ) : ℤ) := by
  rw [card_filter]
  push_cast
  have h : ∀ n ∈ Ioc 0 M, (if Squarefree n then (1 : ℤ) else 0) =
      ∑ d ∈ Icc 1 M, if d ^ 2 ∣ n then μ d else 0 := fun n hn =>
    (indicator M n (mem_Ioc.mp hn).1 (mem_Ioc.mp hn).2).symm
  rw [sum_congr rfl h, sum_comm]
  apply sum_congr rfl
  intro d _
  rw [← sum_filter, sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul, mul_comm]
  simp

theorem count_range (N : ℕ) :
    (((range N).filter Squarefree).card : ℝ) = ∑' d : ℕ, (μ d : ℝ) * (((N - 1) / d ^ 2 : ℕ) : ℝ) := by
  have hset : (range N).filter Squarefree = (Ioc 0 (N - 1)).filter Squarefree := by
    ext n
    simp only [mem_filter, mem_range, mem_Ioc]
    constructor
    · rintro ⟨h, hs⟩
      have := Nat.pos_of_ne_zero hs.ne_zero
      exact ⟨by omega, hs⟩
    · rintro ⟨h, hs⟩
      exact ⟨by omega, hs⟩
  have hz : ∀ d ∉ Icc 1 (N - 1), (μ d : ℝ) * (((N - 1) / d ^ 2 : ℕ) : ℝ) = 0 := by
    intro d hd
    rcases Nat.eq_zero_or_pos d with h | h
    · simp [h]
    · have h1 : N - 1 < d := by
        by_contra hc
        exact hd (mem_Icc.mpr ⟨h, by omega⟩)
      have h2 : N - 1 < d ^ 2 := by nlinarith
      simp [Nat.div_eq_of_lt h2]
  rw [tsum_eq_sum hz, hset]
  have h := congrArg (fun z : ℤ => (z : ℝ)) (count (N - 1))
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] at h
  exact h

theorem quotient_bounds (N d : ℕ) (hN : 0 < N) (hd : 0 < d) :
    (((N - 1) / d ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) ^ 2 ∧
    (N : ℝ) / (d : ℝ) ^ 2 ≤ (((N - 1) / d ^ 2 : ℕ) : ℝ) + 1 := by
  have hD : 0 < d ^ 2 := by positivity
  have hD' : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
  have h1 := Nat.div_mul_le_self (N - 1) (d ^ 2)
  have h2 := Nat.lt_div_mul_add (a := N - 1) hD
  constructor
  · rw [le_div_iff₀ hD']
    exact_mod_cast (show (N - 1) / d ^ 2 * d ^ 2 ≤ N by omega)
  · rw [div_le_iff₀ hD']
    have h3 : N ≤ ((N - 1) / d ^ 2 + 1) * d ^ 2 := by
      rw [add_mul, one_mul]
      omega
    exact_mod_cast h3

theorem moebius_abs (d : ℕ) : |(μ d : ℝ)| ≤ 1 := by
  exact_mod_cast (abs_moebius_le_one (n := d))

theorem limit :
    Tendsto (fun N : ℕ => (((range N).filter Squarefree).card : ℝ) / N) atTop
      (𝓝 (∑' d : ℕ, (μ d : ℝ) * (1 / (d : ℝ) ^ 2))) := by
  have heq : (fun N : ℕ => (((range N).filter Squarefree).card : ℝ) / N) =
      fun N : ℕ => ∑' d : ℕ, (μ d : ℝ) * ((((N - 1) / d ^ 2 : ℕ) : ℝ) / N) := by
    funext N
    rw [count_range, ← tsum_div_const]
    simp only [mul_div_assoc]
  rw [heq]
  apply tendsto_tsum_of_dominated_convergence (bound := fun d : ℕ => 1 / (d : ℝ) ^ 2)
  · exact Real.summable_one_div_nat_pow.mpr (by norm_num)
  · intro d
    apply Tendsto.const_mul
    rcases Nat.eq_zero_or_pos d with h | h
    · simp [h]
    have hinv : Tendsto (fun N : ℕ => 1 / (d : ℝ) ^ 2 - 1 / (N : ℝ)) atTop
        (𝓝 (1 / (d : ℝ) ^ 2)) := by
      simpa using tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv tendsto_const_nhds
    · filter_upwards [eventually_gt_atTop 0] with N hN
      have hN' : (0 : ℝ) < N := by exact_mod_cast hN
      have hb := (quotient_bounds N d hN h).2
      rw [le_div_iff₀ hN', sub_mul, one_div_mul_cancel hN'.ne', one_div_mul_eq_div]
      linarith
    · filter_upwards [eventually_gt_atTop 0] with N hN
      have hN' : (0 : ℝ) < N := by exact_mod_cast hN
      have hb := (quotient_bounds N d hN h).1
      rw [div_le_iff₀ hN', one_div_mul_eq_div]
      exact hb
  · filter_upwards [eventually_gt_atTop 0] with N hN d
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    rcases Nat.eq_zero_or_pos d with h | h
    · simp [h]
    have hq : (((N - 1) / d ^ 2 : ℕ) : ℝ) / N ≤ 1 / (d : ℝ) ^ 2 := by
      rw [div_le_iff₀ hN', one_div_mul_eq_div]
      exact (quotient_bounds N d hN h).1
    have hq0 : 0 ≤ (((N - 1) / d ^ 2 : ℕ) : ℝ) / N := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hq0]
    calc _ ≤ 1 * ((((N - 1) / d ^ 2 : ℕ) : ℝ) / N) :=
          mul_le_mul_of_nonneg_right (moebius_abs d) hq0
      _ ≤ _ := by rw [one_mul]; exact hq

theorem value : ∑' d : ℕ, (μ d : ℝ) * (1 / (d : ℝ) ^ 2) = 6 / Real.pi ^ 2 := by
  have hs : 1 < (2 : ℂ).re := by norm_num
  have h := LSeries_zeta_mul_Lseries_moebius hs
  rw [LSeries_zeta_eq_riemannZeta hs, riemannZeta_two] at h
  have hL : LSeries (fun n : ℕ => ((μ n : ℤ) : ℂ)) 2 =
      ((∑' d : ℕ, (μ d : ℝ) * (1 / (d : ℝ) ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    unfold LSeries
    apply tsum_congr
    intro d
    rcases Nat.eq_zero_or_pos d with hd | hd
    · simp [hd]
    · rw [LSeries.term_of_ne_zero hd.ne', Complex.cpow_ofNat]
      push_cast
      ring
  rw [hL] at h
  have h' : Real.pi ^ 2 / 6 * (∑' d : ℕ, (μ d : ℝ) * (1 / (d : ℝ) ^ 2)) = 1 := by
    exact_mod_cast h
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp at h' ⊢
  linarith

theorem density :
    Tendsto (fun N : ℕ => (((range N).filter Squarefree).card : ℝ) / N) atTop
      (𝓝 (6 / Real.pi ^ 2)) := value ▸ limit

end OMA.P_oeis_a395412_R1_H2_R1_H2

open Filter in
theorem OMA.solution : OMA.R_oeis_a395412_R1_H2_R1.H2 := by
  have top : Tendsto (fun k : ℕ => OMA.S_oeis_a395412.pr (k + 1)) atTop atTop := by
    simpa [OMA.S_oeis_a395412.pr] using
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have h := OMA.P_oeis_a395412_R1_H2_R1_H2.density.comp top
  unfold OMA.R_oeis_a395412_R1_H2_R1.H2
  refine h.congr fun k => ?_
  simp only [Function.comp_apply]
