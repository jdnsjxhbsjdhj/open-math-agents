import OMAReductions.R_RiemannHypothesis_lagarias_criterion_R1_H1_R3
import Mathlib

/-!
Step `RiemannHypothesis.lagarias_criterion.R1.H1.R3.H2`:
Unconditional proof of Robin's inequality `σ(n) < exp(γ) * n * log(log n)` for all
`131072 ≤ n` with `log n < 74500`, using an elementary colossally-abundant certificate
with fixed-point arithmetic at scale `10^9` and 20 kernel-checked monotone chunks.
Credit: @para1lel
-/

namespace OMA.RobinIntermediate

open Real Finset Filter Topology
open scoped ArithmeticFunction.sigma

/- Part 1: Elementary logarithm inequalities -/

private lemma log_div_ge_artanh {q : ℚ} (hq : 1 ≤ q) (N : ℕ) :
    ((2 * ∑ i ∈ Finset.range N, ((q - 1) / (q + 1)) ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℚ) : ℚ) : ℝ) ≤
      Real.log (q : ℝ) := by
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hDen : (0 : ℝ) < (q : ℝ) + 1 := by linarith
  have hz0 : (0 : ℝ) ≤ ((q : ℝ) - 1) / ((q : ℝ) + 1) := div_nonneg (by linarith) hDen.le
  have hz1 : ((q : ℝ) - 1) / ((q : ℝ) + 1) < 1 := (div_lt_one hDen).mpr (by linarith)
  have hRatio : (1 + ((q : ℝ) - 1) / ((q : ℝ) + 1)) / (1 - ((q : ℝ) - 1) / ((q : ℝ) + 1)) = (q : ℝ) := by
    field_simp; ring
  have h := Real.sum_range_le_log_div hz0 hz1 N
  rw [hRatio] at h
  push_cast
  linarith

private lemma log_one_add_div_one_sub_le (N : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    Real.log ((1 + u) / (1 - u)) ≤
      2 * (∑ i ∈ Finset.range N, u ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)) +
        (2 : ℝ) / ((2 * N + 1 : ℕ) : ℝ) * (u ^ (2 * N + 1) / (1 - u ^ 2)) := by
  let g : ℝ → ℝ := fun t =>
    2 * (∑ i ∈ Finset.range N, t ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)) +
      (2 : ℝ) / ((2 * N + 1 : ℕ) : ℝ) * (t ^ (2 * N + 1) / (1 - t ^ 2)) -
      Real.log ((1 + t) / (1 - t))
  have hg0 : g 0 = 0 := by simp [g]
  suffices hmono : MonotoneOn g (Set.Icc 0 u) by
    have hle := hmono (Set.left_mem_Icc.mpr hu0) (Set.right_mem_Icc.mpr hu0) hu0
    dsimp [g] at hle hg0
    linarith
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) u, HasDerivAt g
      (2 * (∑ i ∈ Finset.range N, t ^ (2 * i)) +
        (2 : ℝ) / ((2 * N + 1 : ℕ) : ℝ) *
          ((((2 * N + 1 : ℕ) : ℝ) * t ^ (2 * N) * (1 - t ^ 2) + t ^ (2 * N + 1) * (2 * t)) / (1 - t ^ 2) ^ 2) -
        2 / (1 - t ^ 2)) t := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hu1
    have h1mt : 0 < 1 - t := by linarith
    have h1pt : 0 < 1 + t := by linarith
    have h1mt2 : 1 - t ^ 2 ≠ 0 := by nlinarith
    have hd_sum : HasDerivAt (fun x => ∑ i ∈ Finset.range N, x ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ))
        (∑ i ∈ Finset.range N, t ^ (2 * i)) t := by
      have hterm : ∀ i ∈ Finset.range N,
          HasDerivAt (fun x : ℝ => x ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)) (t ^ (2 * i)) t := by
        intro i _
        have h1 : HasDerivAt (fun x : ℝ => x ^ (2 * i + 1)) (((2 * i + 1 : ℕ) : ℝ) * t ^ (2 * i)) t := by
          simpa using hasDerivAt_pow (2 * i + 1) t
        have hne : ((2 * i + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have h2 := h1.div_const ((2 * i + 1 : ℕ) : ℝ)
        rwa [mul_div_cancel_left₀ _ hne] at h2
      simpa using HasDerivAt.fun_sum hterm
    have hd_tail : HasDerivAt (fun x : ℝ => x ^ (2 * N + 1) / (1 - x ^ 2))
        ((((2 * N + 1 : ℕ) : ℝ) * t ^ (2 * N) * (1 - t ^ 2) + t ^ (2 * N + 1) * (2 * t)) / (1 - t ^ 2) ^ 2) t := by
      have hnum : HasDerivAt (fun x : ℝ => x ^ (2 * N + 1)) (((2 * N + 1 : ℕ) : ℝ) * t ^ (2 * N)) t := by
        simpa using hasDerivAt_pow (2 * N + 1) t
      have hden : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * t)) t := by
        have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
        have hsub := (hasDerivAt_const t (1 : ℝ)).fun_sub h2
        simpa using hsub
      have hdiv := hnum.fun_div hden h1mt2
      simpa [sub_neg_eq_add] using hdiv
    have hd_log : HasDerivAt (fun x : ℝ => Real.log ((1 + x) / (1 - x))) (2 / (1 - t ^ 2)) t := by
      have h1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + t)) t := by
        simpa using ((hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t)).log h1pt.ne'
      have h2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - t)) t := by
        simpa [neg_div] using ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).log h1mt.ne'
      have hsub : HasDerivAt (fun x : ℝ => Real.log (1 + x) - Real.log (1 - x)) (1 / (1 + t) - (-1 / (1 - t))) t :=
        h1.fun_sub h2
      have hval : 1 / (1 + t) - (-1 / (1 - t)) = 2 / (1 - t ^ 2) := by field_simp; ring
      rw [hval] at hsub
      refine hsub.congr_of_eventuallyEq ?_
      filter_upwards [IsOpen.mem_nhds (isOpen_Ioo (a := (-1 : ℝ)) (b := 1)) ⟨by linarith, ht1⟩] with x hx
      rw [Real.log_div (by linarith [hx.1]) (by linarith [hx.2])]
    exact ((hd_sum.const_mul 2).fun_add (hd_tail.const_mul _)).fun_sub hd_log
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
  · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    have ht' := interior_subset ht
    rw [(hderiv t ht').deriv]
    have ht0 : 0 ≤ t := ht'.1
    have ht1 : t < 1 := lt_of_le_of_lt ht'.2 hu1
    have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith
    have hgeom : (∑ i ∈ Finset.range N, t ^ (2 * i)) * (1 - t ^ 2) = 1 - t ^ (2 * N) := by
      have h1 : ∑ i ∈ Finset.range N, t ^ (2 * i) = ∑ i ∈ Finset.range N, (t ^ 2) ^ i := by
        apply Finset.sum_congr rfl; intro i _; rw [← pow_mul]
      rw [h1, geom_sum_mul_neg, ← pow_mul]
    have hsum_eq : 2 * (∑ i ∈ Finset.range N, t ^ (2 * i)) - 2 / (1 - t ^ 2) =
        -(2 * t ^ (2 * N) / (1 - t ^ 2)) := by
      rw [← neg_div, eq_div_iff h1mt2.ne']
      have : (2 * ∑ i ∈ Finset.range N, t ^ (2 * i) - 2 / (1 - t ^ 2)) * (1 - t ^ 2) =
          2 * ((∑ i ∈ Finset.range N, t ^ (2 * i)) * (1 - t ^ 2)) - 2 := by
        field_simp
      rw [this, hgeom]; ring
    have hneN : ((2 * N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hsimp : (2 : ℝ) / ((2 * N + 1 : ℕ) : ℝ) *
        ((((2 * N + 1 : ℕ) : ℝ) * t ^ (2 * N) * (1 - t ^ 2) + t ^ (2 * N + 1) * (2 * t)) / (1 - t ^ 2) ^ 2) =
        2 * t ^ (2 * N) / (1 - t ^ 2) +
          (4 : ℝ) / ((2 * N + 1 : ℕ) : ℝ) * (t ^ (2 * N + 2) / (1 - t ^ 2) ^ 2) := by
      rw [show t ^ (2 * N + 2) = t ^ (2 * N + 1) * t by rw [pow_succ]]
      field_simp [hneN, h1mt2.ne']
      ring
    have hnonneg : 0 ≤ (4 : ℝ) / ((2 * N + 1 : ℕ) : ℝ) * (t ^ (2 * N + 2) / (1 - t ^ 2) ^ 2) := by
      positivity
    linarith

private lemma log_div_le_artanh {q : ℚ} (hq : 1 ≤ q) (N : ℕ) :
    Real.log (q : ℝ) ≤
      ((2 * ∑ i ∈ Finset.range N, ((q - 1) / (q + 1)) ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℚ) +
        (2 : ℚ) / ((2 * N + 1 : ℕ) : ℚ) *
          (((q - 1) / (q + 1)) ^ (2 * N + 1) / (1 - ((q - 1) / (q + 1)) ^ 2)) : ℚ) : ℝ) := by
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hDen : (0 : ℝ) < (q : ℝ) + 1 := by linarith
  have hz0 : (0 : ℝ) ≤ ((q : ℝ) - 1) / ((q : ℝ) + 1) := div_nonneg (by linarith) hDen.le
  have hz1 : ((q : ℝ) - 1) / ((q : ℝ) + 1) < 1 := (div_lt_one hDen).mpr (by linarith)
  have hRatio : (1 + ((q : ℝ) - 1) / ((q : ℝ) + 1)) / (1 - ((q : ℝ) - 1) / ((q : ℝ) + 1)) = (q : ℝ) := by
    field_simp; ring
  have h := log_one_add_div_one_sub_le N hz0 hz1
  rw [hRatio] at h
  push_cast at h ⊢
  exact h

private lemma log_one_add_le_cubic {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3 := by
  let g : ℝ → ℝ := fun t => t - t ^ 2 / 2 + t ^ 3 / 3 - Real.log (1 + t)
  have hg0 : g 0 = 0 := by simp [g]
  suffices hmono : MonotoneOn g (Set.Icc 0 x) by
    have hle := hmono (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx
    dsimp [g] at hle hg0
    linarith
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) x, HasDerivAt g (t ^ 3 / (1 + t)) t := by
    intro t ht
    have h1t : 0 < 1 + t := by linarith [ht.1]
    have h1 : HasDerivAt (fun s : ℝ => s - s ^ 2 / 2 + s ^ 3 / 3) (1 - t + t ^ 2) t := by
      have ha := hasDerivAt_id t
      have hb : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
        simpa using (hasDerivAt_pow 2 t).div_const 2
      have hc : HasDerivAt (fun s : ℝ => s ^ 3 / 3) (t ^ 2) t := by
        simpa using (hasDerivAt_pow 3 t).div_const 3
      exact (ha.fun_sub hb).fun_add hc
    have h2 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t)).log h1t.ne'
    have hsub := h1.fun_sub h2
    have heq : 1 - t + t ^ 2 - 1 / (1 + t) = t ^ 3 / (1 + t) := by field_simp [h1t.ne']; ring
    rwa [heq] at hsub
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
  · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
  · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    have ht' := interior_subset ht
    rw [(hd t ht').deriv]
    exact div_nonneg (pow_nonneg ht'.1 3) (by linarith [ht'.1])

private lemma log_one_sub_le_quad {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Real.log (1 - x) ≤ -x - x ^ 2 / 2 := by
  let g : ℝ → ℝ := fun t => -t - t ^ 2 / 2 - Real.log (1 - t)
  have hg0 : g 0 = 0 := by simp [g]
  suffices hmono : MonotoneOn g (Set.Icc 0 x) by
    have hle := hmono (Set.left_mem_Icc.mpr hx0) (Set.right_mem_Icc.mpr hx0) hx0
    dsimp [g] at hle hg0
    linarith
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) x, HasDerivAt g (t ^ 2 / (1 - t)) t := by
    intro t ht
    have h1mt : 0 < 1 - t := by linarith [ht.2]
    have h1 : HasDerivAt (fun s : ℝ => -s - s ^ 2 / 2) (-1 - t) t := by
      have ha := (hasDerivAt_id t).fun_neg
      have hb : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
        simpa using (hasDerivAt_pow 2 t).div_const 2
      exact ha.fun_sub hb
    have h2 : HasDerivAt (fun s : ℝ => Real.log (1 - s)) (-1 / (1 - t)) t := by
      simpa [neg_div] using ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).log h1mt.ne'
    have hsub := h1.fun_sub h2
    have heq : -1 - t - (-1 / (1 - t)) = t ^ 2 / (1 - t) := by field_simp [h1mt.ne']; ring
    rwa [heq] at hsub
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
  · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
  · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    have ht' := interior_subset ht
    rw [(hd t ht').deriv]
    exact div_nonneg (sq_nonneg t) (by linarith [ht'.2])

private lemma nat_cast_sub_ge (a b : ℕ) : (a : ℝ) - (b : ℝ) ≤ ((a - b : ℕ) : ℝ) := by
  by_cases h : b ≤ a
  · rw [Nat.cast_sub h]
  · have h0 : a - b = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge h)
    rw [h0]; simp only [Nat.cast_zero]
    have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast le_of_not_ge h
    linarith

private lemma nat_div_le_real (a b : ℕ) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  exact_mod_cast (Nat.cast_div_le (α := ℝ) (m := a) (n := b))

private lemma real_div_le_nat_ceil (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (((a + b - 1) / b : ℕ) : ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  have h : a ≤ ((a + b - 1) / b) * b := by
    have h1 := Nat.div_add_mod (a + b - 1) b
    have h2 := Nat.mod_lt (a + b - 1) hb
    rw [Nat.mul_comm] at h1
    omega
  exact_mod_cast h

/- Part 2: Fixed-point scale 10^9 certified log tables and Euler-Mascheroni lower bound -/

private def S : ℕ := 1000000000
private def log2Lo : ℕ := 693147180
private def log2Hi : ℕ := 693147181

private def tabLo : List ℕ := [
    0, 15504186, 30771658, 45809536, 60624621, 75223421, 89612158, 103796793,
    117783035, 131576357, 145182009, 158605030, 171850256, 184922338, 197825743, 210564769,
    223143551, 235566071, 247836163, 259957524, 271933715, 283768173, 295464212, 307025035,
    318453731, 329753286, 340926586, 351976423, 362905493, 373716409, 384411698, 394993808,
    405465108, 415827895, 426084395, 436236766, 446287102, 456237433, 466089729, 475845904,
    485507815, 495077266, 504556010, 513945751, 523248143, 532464798, 541597282, 550647117,
    559615787, 568504735, 577315365, 586049045, 594707107, 603290851, 611801541, 620240409,
    628608659, 636907462, 645137961, 653301272, 661398482, 669430653, 677398823, 685304003
  ]

private def tabHi : List ℕ := [
    0, 15504187, 30771659, 45809537, 60624622, 75223422, 89612159, 103796794,
    117783036, 131576358, 145182010, 158605031, 171850257, 184922339, 197825744, 210564770,
    223143552, 235566072, 247836164, 259957525, 271933716, 283768174, 295464213, 307025036,
    318453732, 329753287, 340926587, 351976424, 362905494, 373716410, 384411699, 394993809,
    405465109, 415827896, 426084396, 436236767, 446287103, 456237434, 466089730, 475845905,
    485507816, 495077267, 504556011, 513945752, 523248144, 532464799, 541597283, 550647118,
    559615788, 568504736, 577315366, 586049046, 594707108, 603290852, 611801542, 620240410,
    628608660, 636907463, 645137962, 653301273, 661398483, 669430654, 677398824, 685304004
  ]

private def artanhLoQ (num den N : ℕ) : ℚ :=
  let q : ℚ := (num : ℚ) / (den : ℚ)
  let u : ℚ := (q - 1) / (q + 1)
  2 * ∑ i ∈ Finset.range N, u ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℚ)

private def artanhHiQ (num den N : ℕ) : ℚ :=
  let q : ℚ := (num : ℚ) / (den : ℚ)
  let u : ℚ := (q - 1) / (q + 1)
  artanhLoQ num den N + (2 : ℚ) / ((2 * N + 1 : ℕ) : ℚ) * (u ^ (2 * N + 1) / (1 - u ^ 2))

private lemma artanhLoQ_le_log (num den N : ℕ) (hd : 0 < den) (hle : den ≤ num) :
    (artanhLoQ num den N : ℝ) ≤ Real.log ((num : ℝ) / (den : ℝ)) := by
  have hq : (1 : ℚ) ≤ (num : ℚ) / (den : ℚ) := (one_le_div (by exact_mod_cast hd)).mpr (by exact_mod_cast hle)
  simpa [artanhLoQ] using log_div_ge_artanh hq N

private lemma log_le_artanhHiQ (num den N : ℕ) (hd : 0 < den) (hle : den ≤ num) :
    Real.log ((num : ℝ) / (den : ℝ)) ≤ (artanhHiQ num den N : ℝ) := by
  have hq : (1 : ℚ) ≤ (num : ℚ) / (den : ℚ) := (one_le_div (by exact_mod_cast hd)).mpr (by exact_mod_cast hle)
  simpa [artanhHiQ, artanhLoQ] using log_div_le_artanh hq N

private theorem log2Lo_cert : ((log2Lo : ℚ) / S) ≤ artanhLoQ 2 1 14 := by decide +kernel
private theorem log2Hi_cert : artanhHiQ 2 1 14 ≤ ((log2Hi : ℚ) / S) := by decide +kernel

private lemma log2Lo_le : (log2Lo : ℝ) / S ≤ Real.log 2 := by
  have h1 : (log2Lo : ℝ) / S ≤ (artanhLoQ 2 1 14 : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).mpr log2Lo_cert
    push_cast at this; exact this
  have h2 := artanhLoQ_le_log 2 1 14 (by decide) (by decide)
  simpa using h1.trans h2

private lemma log_two_le_log2Hi : Real.log 2 ≤ (log2Hi : ℝ) / S := by
  have h1 : (artanhHiQ 2 1 14 : ℝ) ≤ (log2Hi : ℝ) / S := by
    have := (Rat.cast_le (K := ℝ)).mpr log2Hi_cert
    push_cast at this; exact this
  have h2 := log_le_artanhHiQ 2 1 14 (by decide) (by decide)
  simpa using h2.trans h1

private theorem tabLo_cert :
    (List.range 64).all (fun j => decide (((tabLo.getD j 0 : ℚ) / S) ≤ artanhLoQ (64 + j) 64 12)) = true := by
  decide +kernel

private theorem tabHi_cert :
    (List.range 64).all (fun j => decide (artanhHiQ (64 + j) 64 12 ≤ ((tabHi.getD j 0 : ℚ) / S))) = true := by
  decide +kernel

private lemma tabLo_le (j : ℕ) (hj : j < 64) :
    (tabLo.getD j 0 : ℝ) / S ≤ Real.log ((64 + j : ℝ) / 64) := by
  have hmem : j ∈ List.range 64 := List.mem_range.mpr hj
  have h := List.all_eq_true.mp tabLo_cert j hmem
  have hq : ((tabLo.getD j 0 : ℚ) / S) ≤ artanhLoQ (64 + j) 64 12 := of_decide_eq_true h
  have h1 : (tabLo.getD j 0 : ℝ) / S ≤ (artanhLoQ (64 + j) 64 12 : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).mpr hq
    push_cast at this; exact this
  have h2 := artanhLoQ_le_log (64 + j) 64 12 (by decide) (by omega)
  simpa [Nat.cast_add] using h1.trans h2

private lemma log_le_tabHi (j : ℕ) (hj : j < 64) :
    Real.log ((64 + j : ℝ) / 64) ≤ (tabHi.getD j 0 : ℝ) / S := by
  have hmem : j ∈ List.range 64 := List.mem_range.mpr hj
  have h := List.all_eq_true.mp tabHi_cert j hmem
  have hq : artanhHiQ (64 + j) 64 12 ≤ ((tabHi.getD j 0 : ℚ) / S) := of_decide_eq_true h
  have h1 : (artanhHiQ (64 + j) 64 12 : ℝ) ≤ (tabHi.getD j 0 : ℝ) / S := by
    have := (Rat.cast_le (K := ℝ)).mpr hq
    push_cast at this; exact this
  have h2 := log_le_artanhHiQ (64 + j) 64 12 (by decide) (by omega)
  simpa [Nat.cast_add] using h2.trans h1

private def logRatLo (num den : ℕ) : ℕ :=
  let k := Nat.log 2 (num / den)
  let d := den * 2 ^ k
  let j := (64 * (num - d)) / d
  let a := 64 * num
  let b := d * (64 + j)
  let diff := a - b
  let summ := a + b
  let rem := (2 * S * diff) / summ + (2 * S * diff * diff * diff) / (3 * summ * summ * summ)
  k * log2Lo + tabLo.getD j 0 + rem

private def logRatHi (num den : ℕ) : ℕ :=
  let k := Nat.log 2 (num / den)
  let d := den * 2 ^ k
  let j := (64 * (num - d)) / d
  let a := 64 * num
  let b := d * (64 + j)
  let diff := a - b
  let summ := a + b
  let t1 := (2 * S * diff + summ - 1) / summ
  let t3 := (2 * S * diff ^ 3 + 3 * summ ^ 3 - 1) / (3 * summ ^ 3)
  let t5 := (S * diff ^ 5 + summ ^ 5 - 1) / (summ ^ 5)
  k * log2Hi + tabHi.getD j 0 + t1 + t3 + t5

private lemma logRat_decomp (num den : ℕ) (hd : 0 < den) (hle : den ≤ num) :
    let k := Nat.log 2 (num / den)
    let d := den * 2 ^ k
    let j := (64 * (num - d)) / d
    let a := 64 * num
    let b := d * (64 + j)
    0 < d ∧ d ≤ num ∧ num < 2 * d ∧ j < 64 ∧ 0 < b ∧ b ≤ a ∧ 128 * (a - b) < a + b ∧
      Real.log ((num : ℝ) / (den : ℝ)) =
        (k : ℝ) * Real.log 2 + Real.log ((64 + j : ℝ) / 64) + Real.log ((a : ℝ) / (b : ℝ)) := by
  intro k d j a b
  have hq_pos : 0 < num / den := Nat.div_pos hle hd
  have h2k_le : 2 ^ k ≤ num / den := Nat.pow_log_le_self 2 hq_pos.ne'
  have hlt_2k1 : num / den < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) (num / den)
  have hd_pos : 0 < d := Nat.mul_pos hd (pow_pos (by decide) k)
  have hd_le : d ≤ num := by
    calc d = den * 2 ^ k := rfl
      _ ≤ den * (num / den) := Nat.mul_le_mul_left den h2k_le
      _ ≤ num := Nat.mul_div_le num den
  have hnum_lt : num < 2 * d := by
    have h1 : num < den * 2 ^ (k + 1) := by
      have h2 := Nat.lt_mul_of_div_lt hlt_2k1 hd
      simpa [Nat.mul_comm] using h2
    calc num < den * 2 ^ (k + 1) := h1
      _ = 2 * d := by dsimp [d]; rw [pow_succ]; ring
  have hj_lt : j < 64 := by
    dsimp [j]
    rw [Nat.div_lt_iff_lt_mul hd_pos]
    omega
  have hb_pos : 0 < b := by dsimp [b]; exact Nat.mul_pos hd_pos (Nat.add_pos_left (by decide) j)
  have hb_le : b ≤ a := by
    have h1 : d * j ≤ 64 * (num - d) := Nat.mul_div_le (64 * (num - d)) d
    dsimp [a, b]
    have h2 : d * (64 + j) = 64 * d + d * j := by ring
    omega
  have ha_lt : a < b + d := by
    have h1 : 64 * (num - d) < d * (j + 1) := by
      have := Nat.lt_mul_of_div_lt (Nat.lt_succ_self j) hd_pos
      simpa [Nat.mul_comm] using this
    dsimp [a, b]
    have h2 : d * (64 + j) + d = 64 * d + d * (j + 1) := by ring
    omega
  have h128 : 128 * (a - b) < a + b := by
    have h64d : 64 * d ≤ b := by
      dsimp [b]
      calc 64 * d = d * 64 := by ring
        _ ≤ d * (64 + j) := Nat.mul_le_mul_left d (Nat.le_add_right 64 j)
    omega
  have hlog_eq : Real.log ((num : ℝ) / (den : ℝ)) =
      (k : ℝ) * Real.log 2 + Real.log ((64 + j : ℝ) / 64) + Real.log ((a : ℝ) / (b : ℝ)) := by
    have hdenR : (0 : ℝ) < den := by exact_mod_cast hd
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd_pos
    have hbR : (0 : ℝ) < b := by exact_mod_cast hb_pos
    have haR : (0 : ℝ) < a := by exact_mod_cast (lt_of_lt_of_le hb_pos hb_le)
    have hnumR : (0 : ℝ) < num := by exact_mod_cast (lt_of_lt_of_le hd_pos hd_le)
    have hprod : (num : ℝ) / (den : ℝ) = ((2 : ℝ) ^ k) * (((64 + j : ℝ) / 64) * ((a : ℝ) / (b : ℝ))) := by
      have hd_eq : (d : ℝ) = (den : ℝ) * (2 : ℝ) ^ k := by dsimp [d]; push_cast; rfl
      have ha_eq : (a : ℝ) = 64 * (num : ℝ) := by dsimp [a]; push_cast; rfl
      have hb_eq : (b : ℝ) = (d : ℝ) * (64 + (j : ℝ)) := by dsimp [b]; push_cast; rfl
      rw [ha_eq, hb_eq, hd_eq]
      have h64j : (64 : ℝ) + (j : ℝ) ≠ 0 := by positivity
      field_simp [hdenR.ne', h64j]
    rw [hprod, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    ring
  exact ⟨hd_pos, hd_le, hnum_lt, hj_lt, hb_pos, hb_le, h128, hlog_eq⟩

private lemma logRatLo_le (num den : ℕ) (hd : 0 < den) (hle : den ≤ num) :
    (logRatLo num den : ℝ) / S ≤ Real.log ((num : ℝ) / (den : ℝ)) := by
  obtain ⟨_, _, _, hj_lt, hb_pos, hb_le, _, hlog_eq⟩ := logRat_decomp num den hd hle
  set k := Nat.log 2 (num / den)
  set d := den * 2 ^ k
  set j := (64 * (num - d)) / d
  set a := 64 * num
  set b := d * (64 + j)
  set diff := a - b
  set summ := a + b
  have h1 : ((k * log2Lo : ℕ) : ℝ) / S ≤ (k : ℝ) * Real.log 2 := by
    rw [Nat.cast_mul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left log2Lo_le (Nat.cast_nonneg k)
  have h2 : (tabLo.getD j 0 : ℝ) / S ≤ Real.log ((64 + j : ℝ) / 64) := tabLo_le j hj_lt
  have h3 : (((2 * S * diff) / summ + (2 * S * diff * diff * diff) / (3 * summ * summ * summ) : ℕ) : ℝ) / S ≤
      Real.log ((a : ℝ) / (b : ℝ)) := by
    have hq : (1 : ℚ) ≤ (a : ℚ) / (b : ℚ) :=
      (one_le_div (by exact_mod_cast hb_pos)).mpr (by exact_mod_cast hb_le)
    have hart := log_div_ge_artanh hq 2
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hart
    have hu : (((a : ℚ) / (b : ℚ) - 1) / ((a : ℚ) / (b : ℚ) + 1) : ℝ) = (diff : ℝ) / (summ : ℝ) := by
      have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb_pos.ne'
      have hsR : (summ : ℝ) ≠ 0 := by exact_mod_cast (show 0 < summ by omega).ne'
      have hdiffR : (diff : ℝ) = (a : ℝ) - (b : ℝ) := by dsimp [diff]; exact Nat.cast_sub hb_le
      have hsummR : (summ : ℝ) = (a : ℝ) + (b : ℝ) := by dsimp [summ]; push_cast; rfl
      push_cast; rw [hdiffR, hsummR]; field_simp [hbR, hsR]
    have hSR : (0 : ℝ) < S := by norm_num [S]
    have ha1 := nat_div_le_real (2 * S * diff) summ
    have ha2 := nat_div_le_real (2 * S * diff * diff * diff) (3 * summ * summ * summ)
    push_cast at ha1 ha2 hart ⊢
    have hdiv : ((2 * (S : ℝ) * diff / summ + 2 * (S : ℝ) * diff * diff * diff / (3 * summ * summ * summ)) / S) =
        2 * ((diff : ℝ) / summ) + 2 * ((diff : ℝ) / summ) ^ 3 / 3 := by
      field_simp [hSR.ne']
    have hart' : 2 * ((diff : ℝ) / summ) + 2 * ((diff : ℝ) / summ) ^ 3 / 3 ≤ Real.log ((a : ℝ) / (b : ℝ)) := by
      have hsimp : 2 * ((((a : ℝ) / b - 1) / ((a : ℝ) / b + 1)) ^ 1 / 1 +
          (((a : ℝ) / b - 1) / ((a : ℝ) / b + 1)) ^ 3 / 3) =
          2 * ((diff : ℝ) / summ) + 2 * ((diff : ℝ) / summ) ^ 3 / 3 := by
        have hu' : ((a : ℝ) / b - 1) / ((a : ℝ) / b + 1) = (diff : ℝ) / summ := by simpa using hu
        rw [hu']; ring
      linarith
    have hcomb : (((2 * S * diff / summ : ℕ) : ℝ) + ((2 * S * diff * diff * diff / (3 * summ * summ * summ) : ℕ) : ℝ)) / S ≤
        2 * ((diff : ℝ) / summ) + 2 * ((diff : ℝ) / summ) ^ 3 / 3 := by
      rw [← hdiv]
      exact div_le_div_of_nonneg_right (by linarith) hSR.le
    exact hcomb.trans hart'
  rw [hlog_eq]
  change (((k * log2Lo + tabLo.getD j 0 + ((2 * S * diff) / summ +
      (2 * S * diff * diff * diff) / (3 * summ * summ * summ)) : ℕ) : ℝ) / S) ≤ _
  rw [Nat.cast_add, Nat.cast_add, add_div, add_div]
  linarith

private lemma log_le_logRatHi (num den : ℕ) (hd : 0 < den) (hle : den ≤ num) :
    Real.log ((num : ℝ) / (den : ℝ)) ≤ (logRatHi num den : ℝ) / S := by
  obtain ⟨_, _, _, hj_lt, hb_pos, hb_le, h128, hlog_eq⟩ := logRat_decomp num den hd hle
  set k := Nat.log 2 (num / den)
  set d := den * 2 ^ k
  set j := (64 * (num - d)) / d
  set a := 64 * num
  set b := d * (64 + j)
  set diff := a - b
  set summ := a + b
  have hs_pos : 0 < summ := by omega
  have h1 : (k : ℝ) * Real.log 2 ≤ ((k * log2Hi : ℕ) : ℝ) / S := by
    rw [Nat.cast_mul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left log_two_le_log2Hi (Nat.cast_nonneg k)
  have h2 : Real.log ((64 + j : ℝ) / 64) ≤ (tabHi.getD j 0 : ℝ) / S := log_le_tabHi j hj_lt
  have h3 : Real.log ((a : ℝ) / (b : ℝ)) ≤
      ((((2 * S * diff + summ - 1) / summ : ℕ) : ℝ) +
        (((2 * S * diff ^ 3 + 3 * summ ^ 3 - 1) / (3 * summ ^ 3) : ℕ) : ℝ) +
        (((S * diff ^ 5 + summ ^ 5 - 1) / (summ ^ 5) : ℕ) : ℝ)) / S := by
    have hSR : (0 : ℝ) < S := by norm_num [S]
    have hdiffR : (diff : ℝ) = (a : ℝ) - (b : ℝ) := by dsimp [diff]; exact Nat.cast_sub hb_le
    have hsummR : (summ : ℝ) = (a : ℝ) + (b : ℝ) := by dsimp [summ]; push_cast; rfl
    have hbR : (0 : ℝ) < b := by exact_mod_cast hb_pos
    have hsR : (0 : ℝ) < summ := by exact_mod_cast hs_pos
    let u : ℝ := (diff : ℝ) / (summ : ℝ)
    have hu0 : 0 ≤ u := div_nonneg (Nat.cast_nonneg _) hsR.le
    have hu128 : 128 * u < 1 := by
      dsimp [u]; rw [mul_div_assoc', div_lt_one hsR]; exact_mod_cast h128
    have hu1 : u < 1 := by linarith
    have hrat : (1 + u) / (1 - u) = (a : ℝ) / (b : ℝ) := by
      dsimp [u]; rw [hdiffR, hsummR]; field_simp [hbR.ne', hsR.ne']; ring
    have hart := log_one_add_div_one_sub_le 2 hu0 hu1
    rw [hrat] at hart
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hart
    have htail : (2 : ℝ) / ((2 * 2 + 1 : ℕ) : ℝ) * (u ^ (2 * 2 + 1) / (1 - u ^ 2)) ≤ u ^ 5 := by
      have h1mu2 : (2 : ℝ) / 5 ≤ 1 - u ^ 2 := by nlinarith
      have h5 : (2 * 2 + 1 : ℕ) = 5 := rfl
      rw [h5]; norm_num
      rw [mul_div_assoc', div_le_iff₀ (by linarith : (0 : ℝ) < 1 - u ^ 2)]
      nlinarith [pow_nonneg hu0 5]
    have hlog_u : Real.log ((a : ℝ) / (b : ℝ)) ≤ 2 * u + 2 * u ^ 3 / 3 + u ^ 5 := by
      have hsimp : 2 * (u ^ 1 / ((1 : ℕ) : ℝ) + u ^ 3 / ((3 : ℕ) : ℝ)) = 2 * u + 2 * u ^ 3 / 3 := by
        push_cast; ring
      linarith
    have hc1 := real_div_le_nat_ceil (2 * S * diff) summ hs_pos
    have hc3 := real_div_le_nat_ceil (2 * S * diff ^ 3) (3 * summ ^ 3) (by positivity)
    have hc5 := real_div_le_nat_ceil (S * diff ^ 5) (summ ^ 5) (by positivity)
    have hcomb : 2 * u + 2 * u ^ 3 / 3 + u ^ 5 =
        ((2 * (S : ℝ) * diff) / summ + (2 * (S : ℝ) * diff ^ 3) / (3 * summ ^ 3) +
          ((S : ℝ) * diff ^ 5) / (summ ^ 5)) / S := by
      dsimp [u]; field_simp [hSR.ne', hsR.ne']
    rw [hcomb] at hlog_u
    push_cast at hc1 hc3 hc5
    exact hlog_u.trans (div_le_div_of_nonneg_right (by linarith) hSR.le)
  rw [hlog_eq]
  change _ ≤ (((k * log2Hi + tabHi.getD j 0 + (2 * S * diff + summ - 1) / summ +
      (2 * S * diff ^ 3 + 3 * summ ^ 3 - 1) / (3 * summ ^ 3) +
      (S * diff ^ 5 + summ ^ 5 - 1) / (summ ^ 5) : ℕ) : ℝ) / S)
  push_cast
  have hsplit : ((k : ℝ) * (log2Hi : ℝ) + (tabHi.getD j 0 : ℝ) +
      (((2 * S * diff + summ - 1) / summ : ℕ) : ℝ) +
      (((2 * S * diff ^ 3 + 3 * summ ^ 3 - 1) / (3 * summ ^ 3) : ℕ) : ℝ) +
      (((S * diff ^ 5 + summ ^ 5 - 1) / (summ ^ 5) : ℕ) : ℝ)) / S =
      ((k * log2Hi : ℕ) : ℝ) / S + (tabHi.getD j 0 : ℝ) / S +
      ((((2 * S * diff + summ - 1) / summ : ℕ) : ℝ) +
        (((2 * S * diff ^ 3 + 3 * summ ^ 3 - 1) / (3 * summ ^ 3) : ℕ) : ℝ) +
        (((S * diff ^ 5 + summ ^ 5 - 1) / (summ ^ 5) : ℕ) : ℝ)) / S := by
    push_cast; ring
  rw [hsplit]
  linarith

private def log1pInvHi (p : ℕ) : ℕ :=
  (S + p - 1) / p - S / (2 * p * p) + (S + 3 * p ^ 3 - 1) / (3 * p ^ 3)

private lemma log1pInvHi_ge (p : ℕ) (hp : 1 ≤ p) :
    Real.log (1 + 1 / (p : ℝ)) ≤ (log1pInvHi p : ℝ) / S := by
  have hp0 : 0 < p := by omega
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp0
  have hSR : (0 : ℝ) < S := by norm_num [S]
  have hcub := log_one_add_le_cubic (x := 1 / (p : ℝ)) (by positivity)
  have hc1 := real_div_le_nat_ceil S p hp0
  have hf2 := nat_div_le_real S (2 * p * p)
  have hc3 := real_div_le_nat_ceil S (3 * p ^ 3) (by positivity)
  have hsub := nat_cast_sub_ge ((S + p - 1) / p) (S / (2 * p * p))
  have hrhs : (1 / (p : ℝ) - (1 / (p : ℝ)) ^ 2 / 2 + (1 / (p : ℝ)) ^ 3 / 3) =
      ((S : ℝ) / (p : ℝ) - (S : ℝ) / ((2 * p * p : ℕ) : ℝ) + (S : ℝ) / ((3 * p ^ 3 : ℕ) : ℝ)) / S := by
    push_cast; field_simp [hpR.ne', hSR.ne']
  rw [hrhs] at hcub
  refine hcub.trans ?_
  dsimp [log1pInvHi]
  rw [Nat.cast_add]
  exact div_le_div_of_nonneg_right (by linarith) hSR.le

private def gammaLo : ℕ := 577210000

private theorem gamma_rat_cert :
    ((gammaLo : ℚ) / S) ≤
      harmonic 100 - ((logRatHi 201 2 : ℚ) / S) - (1 : ℚ) / 240000 := by
  decide +kernel

/-- Elementary telescoping lower bound: `eulerMascheroniConstant >= 0.577210`. -/
private lemma gammaLo_le_eulerMascheroni : (gammaLo : ℝ) / S ≤ Real.eulerMascheroniConstant := by
  have hstep : ∀ k : ℕ, 2 ≤ k →
      Real.log (((k : ℝ) + 1 / 2) / ((k : ℝ) - 1 / 2)) - 1 / (k : ℝ) ≤
        1 / (24 * ((k - 1 : ℕ) : ℝ) ^ 2) - 1 / (24 * (k : ℝ) ^ 2) := by
    intro k hk
    have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hu0 : (0 : ℝ) ≤ 1 / (2 * (k : ℝ)) := by positivity
    have hu1 : (1 : ℝ) / (2 * (k : ℝ)) < 1 := by rw [div_lt_one (by linarith)]; linarith
    have hrat : (1 + 1 / (2 * (k : ℝ))) / (1 - 1 / (2 * (k : ℝ))) =
        ((k : ℝ) + 1 / 2) / ((k : ℝ) - 1 / 2) := by
      field_simp [show (k : ℝ) ≠ 0 by linarith, show (k : ℝ) - 1 / 2 ≠ 0 by linarith]
    have hlog := log_one_add_div_one_sub_le 1 hu0 hu1
    rw [hrat] at hlog
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hlog
    have h1 : 2 * ((1 / (2 * (k : ℝ))) ^ 1 / ((1 : ℕ) : ℝ)) = 1 / (k : ℝ) := by
      push_cast; field_simp
    have h2 : (2 : ℝ) / ((2 * 1 + 1 : ℕ) : ℝ) *
        ((1 / (2 * (k : ℝ))) ^ (2 * 1 + 1) / (1 - (1 / (2 * (k : ℝ))) ^ 2)) =
        1 / (3 * (k : ℝ) * (4 * (k : ℝ) ^ 2 - 1)) := by
      have h3 : (2 * 1 + 1 : ℕ) = 3 := rfl
      rw [h3]; push_cast
      have hne : 4 * (k : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
      field_simp [show (k : ℝ) ≠ 0 by linarith, hne]; ring
    have h3 : 1 / (3 * (k : ℝ) * (4 * (k : ℝ) ^ 2 - 1)) ≤
        1 / (24 * ((k - 1 : ℕ) : ℝ) ^ 2) - 1 / (24 * (k : ℝ) ^ 2) := by
      have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      rw [hkm1]
      have hpos1 : 0 < 3 * (k : ℝ) * (4 * (k : ℝ) ^ 2 - 1) := by nlinarith
      have hrhs : 1 / (24 * ((k : ℝ) - 1) ^ 2) - 1 / (24 * (k : ℝ) ^ 2) =
          (2 * (k : ℝ) - 1) / (24 * ((k : ℝ) - 1) ^ 2 * (k : ℝ) ^ 2) := by
        field_simp [show (k : ℝ) - 1 ≠ 0 by linarith, show (k : ℝ) ≠ 0 by linarith]; ring
      have hpos2 : 0 < 24 * ((k : ℝ) - 1) ^ 2 * (k : ℝ) ^ 2 := by nlinarith
      rw [hrhs, div_le_div_iff₀ hpos1 hpos2]
      nlinarith [sq_nonneg ((k : ℝ) - 2)]
    linarith
  have htel : ∀ M : ℕ, 100 ≤ M →
      (harmonic 100 : ℝ) - Real.log ((201 : ℝ) / 2) - 1 / 240000 ≤
        (harmonic M : ℝ) - Real.log ((M : ℝ) + 1 / 2) - 1 / (24 * (M : ℝ) ^ 2) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base =>
      have h1 : ((100 : ℕ) : ℝ) + 1 / 2 = 201 / 2 := by norm_num
      have h2 : (24 : ℝ) * ((100 : ℕ) : ℝ) ^ 2 = 240000 := by norm_num
      rw [h1, h2]
    | succ M hM ih =>
      have hs := hstep (M + 1) (by omega)
      have hsub_nat : M + 1 - 1 = M := by omega
      rw [hsub_nat] at hs
      have hlog_sub : Real.log (((M + 1 : ℕ) : ℝ) + 1 / 2) - Real.log ((M : ℝ) + 1 / 2) =
          Real.log ((((M + 1 : ℕ) : ℝ) + 1 / 2) / (((M + 1 : ℕ) : ℝ) - 1 / 2)) := by
        have hden : ((M + 1 : ℕ) : ℝ) - 1 / 2 = (M : ℝ) + 1 / 2 := by push_cast; ring
        rw [hden, Real.log_div (by positivity) (by positivity)]
      have hharm : (harmonic (M + 1) : ℝ) = (harmonic M : ℝ) + 1 / ((M + 1 : ℕ) : ℝ) := by
        rw [harmonic_succ]; push_cast; ring
      linarith
  have hev : ∀ᶠ M : ℕ in atTop,
      (harmonic 100 : ℝ) - Real.log ((201 : ℝ) / 2) - 1 / 240000 ≤
        (harmonic M : ℝ) - Real.log ((M : ℝ) + 1 / 2) := by
    filter_upwards [eventually_ge_atTop 100] with M hM
    have h1 := htel M hM
    have h2 : (0 : ℝ) ≤ 1 / (24 * (M : ℝ) ^ 2) := by positivity
    linarith
  have htend : Tendsto (fun M : ℕ => (harmonic M : ℝ) - Real.log ((M : ℝ) + 1 / 2))
      atTop (𝓝 Real.eulerMascheroniConstant) := by
    have h1 := Real.tendsto_harmonic_sub_log
    have h2 : Tendsto (fun M : ℕ => Real.log ((M : ℝ) + 1 / 2) - Real.log (M : ℝ)) atTop (𝓝 0) :=
      (Real.tendsto_log_comp_add_sub_log (1 / 2 : ℝ)).comp tendsto_natCast_atTop_atTop
    have hsub := h1.sub h2
    rw [sub_zero] at hsub
    refine hsub.congr (fun M => by ring)
  have hlim : (harmonic 100 : ℝ) - Real.log ((201 : ℝ) / 2) - 1 / 240000 ≤
      Real.eulerMascheroniConstant :=
    ge_of_tendsto htend hev
  have hrat : (gammaLo : ℝ) / S ≤ (harmonic 100 : ℝ) - (logRatHi 201 2 : ℝ) / S - 1 / 240000 := by
    have := (Rat.cast_le (K := ℝ)).mpr gamma_rat_cert
    push_cast at this; exact this
  have hlog201 := log_le_logRatHi 201 2 (by decide) (by decide)
  norm_num at hlog201
  linarith

/- Part 3: Primality filter on [381, 75000] and certified small-prime table (p <= 380) -/

private def small58 : List ℕ := [
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37,
    41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
    97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151,
    157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
    227, 229, 233, 239, 241, 251, 257, 263, 269, 271
  ]

private def keepPrime (n : ℕ) : Bool :=
  small58.all (fun q => n % q != 0)

private theorem small58_bounds :
    small58.all (fun q => decide (2 ≤ q ∧ q ≤ 271)) = true := by decide +kernel

private theorem small58_covers :
    (List.range 272).all (fun i => small58.any (fun q => (i + 2) % q == 0)) = true := by
  decide +kernel

private lemma keepPrime_iff_prime {n : ℕ} (h1 : 381 ≤ n) (h2 : n ≤ 75000) :
    keepPrime n = true ↔ n.Prime := by
  constructor
  · intro hk
    rw [keepPrime, List.all_eq_true] at hk
    by_contra hnp
    have hd_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hd_dvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hd_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have hd_le : n.minFac ≤ 273 := by nlinarith
    have hd_ge : 2 ≤ n.minFac := hd_prime.two_le
    have hmem : n.minFac - 2 ∈ List.range 272 := List.mem_range.mpr (by omega)
    have hcov := List.all_eq_true.mp small58_covers (n.minFac - 2) hmem
    rw [List.any_eq_true] at hcov
    obtain ⟨q, hq_mem, hq_dvd⟩ := hcov
    have hq_mod : n.minFac % q = 0 := by
      have : (n.minFac - 2 + 2) = n.minFac := by omega
      rw [this] at hq_dvd
      simpa [beq_iff_eq] using hq_dvd
    have hqn : q ∣ n := dvd_trans (Nat.dvd_of_mod_eq_zero hq_mod) hd_dvd
    have hne := hk q hq_mem
    simp only [bne_iff_ne, ne_eq] at hne
    exact hne (Nat.mod_eq_zero_of_dvd hqn)
  · intro hp
    rw [keepPrime, List.all_eq_true]
    intro q hq
    have hqb := of_decide_eq_true (List.all_eq_true.mp small58_bounds q hq)
    simp only [bne_iff_ne, ne_eq]
    intro hmod
    have hdvd : q ∣ n := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd q hdvd with hq1 | hqn <;> omega

private def smallData : List (ℕ × ℕ × ℕ) := [
    (2, 693147181, 693147180), (3, 405465109, 1098612288), (5, 223143552, 1609437911),
    (7, 154150682, 1945910147), (11, 95310182, 2397895271), (13, 80042711, 2564949355),
    (17, 60624622, 2833213341), (19, 54067224, 2944438976), (23, 44451765, 3135494213),
    (29, 35091322, 3367295827), (31, 32789825, 3433987202), (37, 27398977, 3610917909),
    (41, 24692615, 3713572063), (43, 23530500, 3761200112), (47, 21506208, 3850147598),
    (53, 19048197, 3970291910), (59, 17094436, 4077537441), (61, 16529305, 4110873861),
    (67, 15037879, 4204692616), (71, 14184637, 4262679873), (73, 13793324, 4290459437),
    (79, 12739028, 4369447849), (83, 12121363, 4418840604), (89, 11299558, 4488636366),
    (97, 10362789, 4574710975), (101, 9950333, 4615120513), (103, 9756177, 4634728984),
    (107, 9389742, 4672828831), (109, 9216657, 4691347878), (113, 8888949, 4727387815),
    (127, 7905182, 4844187083), (131, 7662875, 4875197318), (137, 7326042, 4919980920),
    (139, 7220250, 4934473928), (149, 6734034, 5003946300), (151, 6644545, 5017279832),
    (157, 6389800, 5056245800), (163, 6153868, 5093750196), (167, 6006027, 5117993808),
    (173, 5797120, 5153291589), (179, 5602257, 5187385800), (181, 5540183, 5198497026),
    (191, 5249358, 5252273423), (193, 5194819, 5262690184), (197, 5089071, 5283203723),
    (199, 5037796, 5293304819), (211, 4750604, 5351858127), (223, 4494392, 5407171766),
    (227, 4415021, 5424950013), (229, 4376376, 5433721998), (233, 4301084, 5451038448),
    (239, 4192881, 5476463547), (241, 4158012, 5484796928), (251, 3992023, 5525452933),
    (257, 3898642, 5549076079), (263, 3809530, 5572154026), (269, 3724401, 5594711374),
    (271, 3696864, 5602118815), (277, 3616642, 5624017500), (281, 3565068, 5638354663),
    (283, 3539829, 5645446891), (293, 3418809, 5680172603), (307, 3262647, 5726847741),
    (311, 3220616, 5739792906), (313, 3200004, 5746203185), (317, 3159562, 5758901768),
    (331, 3025723, 5802118369), (337, 2971773, 5820082925), (347, 2886007, 5849324774),
    (349, 2869444, 5855071916), (353, 2836883, 5866468051), (359, 2789404, 5883322383),
    (367, 2728516, 5905361843), (373, 2684567, 5921578413), (379, 2642011, 5937536198)
  ]

private theorem smallData_entries_ok :
    smallData.all (fun t =>
      decide (2 ≤ t.1 ∧ t.1 ≤ 380 ∧ t.2.1 = logRatHi t.1 (t.1 - 1) ∧ t.2.2 = logRatLo t.1 1)) = true := by
  decide +kernel

private theorem smallData_covers_380 :
    (List.range 379).all (fun i => smallData.any (fun t => (i + 2) % t.1 == 0)) = true := by
  decide +kernel

private theorem smallData_sorted :
    (smallData.map Prod.fst).Pairwise (· < ·) := by decide +kernel

private lemma smallData_nodup : (smallData.map Prod.fst).Nodup :=
  smallData_sorted.imp (fun h => ne_of_lt h)

private lemma prime_mem_smallData {p : ℕ} (hp : p.Prime) (hle : p ≤ 380) :
    ∃ l1 lp, (p, l1, lp) ∈ smallData := by
  have hp2 : 2 ≤ p := hp.two_le
  have hmem : p - 2 ∈ List.range 379 := List.mem_range.mpr (by omega)
  have hcov := List.all_eq_true.mp smallData_covers_380 (p - 2) hmem
  rw [List.any_eq_true] at hcov
  obtain ⟨⟨q, l1, lp⟩, hq_mem, hq_dvd⟩ := hcov
  have hqb := of_decide_eq_true (List.all_eq_true.mp smallData_entries_ok (q, l1, lp) hq_mem)
  have hmod : p % q = 0 := by
    have : p - 2 + 2 = p := by omega
    rw [this] at hq_dvd
    simpa [beq_iff_eq] using hq_dvd
  have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero hmod
  rcases hp.eq_one_or_self_of_dvd q hdvd with hq1 | hqp
  · omega
  · subst hqp
    exact ⟨l1, lp, hq_mem⟩

/- Part 4: Colossally-abundant prime terms, discrete concavity, and streaming checker -/

private noncomputable def gPrime (p M b : ℕ) : ℝ :=
  Real.log (((p : ℝ) ^ (b + 1) - 1) / ((p : ℝ) ^ b * ((p : ℝ) - 1))) -
    (b : ℝ) * Real.log (p : ℝ) / (M : ℝ)

private lemma gPrime_zero (p M : ℕ) (hp : 2 ≤ p) : gPrime p M 0 = 0 := by
  dsimp [gPrime]
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  rw [pow_one, pow_zero, one_mul, div_self hp1, Real.log_one]
  simp

private lemma gPrime_one (p M : ℕ) (hp : 2 ≤ p) :
    gPrime p M 1 = Real.log (1 + 1 / (p : ℝ)) - Real.log (p : ℝ) / (M : ℝ) := by
  dsimp [gPrime]
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hrat : ((p : ℝ) ^ 2 - 1) / ((p : ℝ) ^ 1 * ((p : ℝ) - 1)) = 1 + 1 / (p : ℝ) := by
    field_simp [hp0, hp1]; ring
  rw [hrat, Nat.cast_one, one_mul]

private lemma gPrime_succ_le {p M k : ℕ} (hp : 2 ≤ p)
    (h : ((p - 1 : ℕ) : ℝ) / ((p : ℝ) * ((p : ℝ) ^ (k + 1) - 1)) ≤ Real.log (p : ℝ) / (M : ℝ)) :
    gPrime p M (k + 1) ≤ gPrime p M k := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hpk1 : (1 : ℝ) < (p : ℝ) ^ (k + 1) := by
    calc (1 : ℝ) < (2 : ℝ) ^ 1 := by norm_num
      _ ≤ (p : ℝ) ^ 1 := pow_le_pow_left₀ (by norm_num) hpR 1
      _ ≤ (p : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by linarith) (by omega)
  have hpk2 : (1 : ℝ) < (p : ℝ) ^ (k + 2) := by
    calc (1 : ℝ) < (p : ℝ) ^ (k + 1) := hpk1
      _ ≤ (p : ℝ) ^ (k + 2) := pow_le_pow_right₀ (by linarith) (by omega)
  have hnum1 : 0 < ((p : ℝ) ^ (k + 2) - 1) / ((p : ℝ) ^ (k + 1) * ((p : ℝ) - 1)) :=
    div_pos (by linarith) (by positivity)
  have hnum0 : 0 < ((p : ℝ) ^ (k + 1) - 1) / ((p : ℝ) ^ k * ((p : ℝ) - 1)) :=
    div_pos (by linarith) (by positivity)
  have hdiff_log :
      Real.log (((p : ℝ) ^ (k + 2) - 1) / ((p : ℝ) ^ (k + 1) * ((p : ℝ) - 1))) -
      Real.log (((p : ℝ) ^ (k + 1) - 1) / ((p : ℝ) ^ k * ((p : ℝ) - 1))) =
      Real.log (1 + ((p - 1 : ℕ) : ℝ) / ((p : ℝ) * ((p : ℝ) ^ (k + 1) - 1))) := by
    rw [← Real.log_div hnum1.ne' hnum0.ne']
    congr 1
    have hpm1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [hpm1]
    have hpow2 : (p : ℝ) ^ (k + 2) = (p : ℝ) ^ (k + 1) * (p : ℝ) := by rw [pow_succ]
    have hpow1 : (p : ℝ) ^ (k + 1) = (p : ℝ) ^ k * (p : ℝ) := by rw [pow_succ]
    have hne1 : (p : ℝ) ^ (k + 1) - 1 ≠ 0 := by linarith
    have hnek : (p : ℝ) ^ k ≠ 0 := by positivity
    field_simp [hp0.ne', hp1.ne', hne1, hnek]
    rw [hpow2, hpow1]; ring
  have hlog_le : Real.log (1 + ((p - 1 : ℕ) : ℝ) / ((p : ℝ) * ((p : ℝ) ^ (k + 1) - 1))) ≤
      ((p - 1 : ℕ) : ℝ) / ((p : ℝ) * ((p : ℝ) ^ (k + 1) - 1)) := by
    have hpos : 0 < 1 + ((p - 1 : ℕ) : ℝ) / ((p : ℝ) * ((p : ℝ) ^ (k + 1) - 1)) := by
      have : 0 ≤ ((p - 1 : ℕ) : ℝ) / ((p : ℝ) * ((p : ℝ) ^ (k + 1) - 1)) :=
        div_nonneg (Nat.cast_nonneg _) (mul_nonneg hp0.le (by linarith))
      linarith
    linarith [Real.log_le_sub_one_of_pos hpos]
  dsimp [gPrime]
  have hcast : ((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ) / (M : ℝ) =
      (k : ℝ) * Real.log (p : ℝ) / (M : ℝ) + Real.log (p : ℝ) / (M : ℝ) := by
    push_cast; ring
  linarith

private lemma gPrime_le_of_ge {p M a b : ℕ} (hp : 2 ≤ p) (hab : a ≤ b)
    (h : ((p - 1 : ℕ) : ℝ) / ((p : ℝ) * ((p : ℝ) ^ (a + 1) - 1)) ≤ Real.log (p : ℝ) / (M : ℝ)) :
    gPrime p M b ≤ gPrime p M a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ k hak ih =>
    have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
    have hpa : (1 : ℝ) < (p : ℝ) ^ (a + 1) := by
      calc (1 : ℝ) < (2 : ℝ) ^ 1 := by norm_num
        _ ≤ (p : ℝ) ^ 1 := pow_le_pow_left₀ (by norm_num) hpR 1
        _ ≤ (p : ℝ) ^ (a + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    have hpow_le : (p : ℝ) ^ (a + 1) ≤ (p : ℝ) ^ (k + 1) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    have hstep : ((p - 1 : ℕ) : ℝ) / ((p : ℝ) * ((p : ℝ) ^ (k + 1) - 1)) ≤ Real.log (p : ℝ) / (M : ℝ) := by
      refine le_trans ?_ h
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos (by linarith) (by linarith))
        (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
    exact (gPrime_succ_le hp hstep).trans ih

private lemma gPrime_tail_le_zero {p M P b : ℕ} (hp : 2 ≤ p) (hM : 0 < M)
    (hP : P + 1 ≤ p) (hcond : M * S ≤ (P + 1) * logRatLo (P + 1) 1) :
    gPrime p M b ≤ 0 := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hP1R : (0 : ℝ) < (P + 1 : ℕ) := by positivity
  have hSR : (0 : ℝ) < S := by norm_num [S]
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hlogP1 : (logRatLo (P + 1) 1 : ℝ) / S ≤ Real.log ((P + 1 : ℕ) : ℝ) := by
    simpa using logRatLo_le (P + 1) 1 (by decide) (by omega)
  have hlog_mono : Real.log ((P + 1 : ℕ) : ℝ) ≤ Real.log (p : ℝ) :=
    Real.log_le_log hP1R (by exact_mod_cast hP)
  have hcondR : (M : ℝ) * S ≤ ((P + 1 : ℕ) : ℝ) * (logRatLo (P + 1) 1 : ℝ) := by exact_mod_cast hcond
  have h1p : 1 / (p : ℝ) ≤ Real.log (p : ℝ) / (M : ℝ) := by
    have h1 : 1 / (p : ℝ) ≤ 1 / ((P + 1 : ℕ) : ℝ) :=
      one_div_le_one_div_of_le hP1R (by exact_mod_cast hP)
    have h2 : 1 / ((P + 1 : ℕ) : ℝ) ≤ (logRatLo (P + 1) 1 : ℝ) / S / (M : ℝ) := by
      rw [div_div, div_le_div_iff₀ hP1R (by positivity)]
      linarith
    have h3 : (logRatLo (P + 1) 1 : ℝ) / S / (M : ℝ) ≤ Real.log (p : ℝ) / (M : ℝ) :=
      div_le_div_of_nonneg_right (hlogP1.trans hlog_mono) hMR.le
    linarith
  have h0 : ((p - 1 : ℕ) : ℝ) / ((p : ℝ) * ((p : ℝ) ^ (0 + 1) - 1)) ≤ Real.log (p : ℝ) / (M : ℝ) := by
    have hpm1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [hpm1, zero_add, pow_one]
    have hne : (p : ℝ) - 1 ≠ 0 := by linarith
    have heq : ((p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) - 1)) = 1 / (p : ℝ) := by
      field_simp [hne]
    rw [heq]; exact h1p
  calc gPrime p M b ≤ gPrime p M 0 := gPrime_le_of_ge hp (Nat.zero_le b) h0
    _ = 0 := gPrime_zero p M hp

private lemma gPrime_med_bounds {p M P : ℕ} (hp1 : 381 ≤ p) (hpP : p ≤ P) (hM : 0 < M)
    (hhi : (2 * P + 1) * logRatHi P 1 ≤ 2 * M * S)
    (hmed : M * S ≤ (381 * 381 - 1) * logRatLo 381 1) :
    (∀ b : ℕ, gPrime p M b ≤ (log1pInvHi p : ℝ) / S - (logRatLo p 1 : ℝ) / ((S : ℝ) * M)) ∧
    0 ≤ (log1pInvHi p : ℝ) / S - (logRatLo p 1 : ℝ) / ((S : ℝ) * M) := by
  have hp2 : 2 ≤ p := by omega
  have hpR : (381 : ℝ) ≤ p := by exact_mod_cast hp1
  have hPR : (381 : ℝ) ≤ P := by exact_mod_cast (le_trans hp1 hpP)
  have hSR : (0 : ℝ) < S := by norm_num [S]
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hlogp_lo : (logRatLo p 1 : ℝ) / S ≤ Real.log (p : ℝ) := by
    simpa using logRatLo_le p 1 (by decide) (by omega)
  have hg1_le : gPrime p M 1 ≤ (log1pInvHi p : ℝ) / S - (logRatLo p 1 : ℝ) / ((S : ℝ) * M) := by
    rw [gPrime_one p M hp2]
    have h1 := log1pInvHi_ge p (by omega)
    have h2 : (logRatLo p 1 : ℝ) / ((S : ℝ) * M) ≤ Real.log (p : ℝ) / (M : ℝ) := by
      rw [← div_div]
      exact div_le_div_of_nonneg_right hlogp_lo hMR.le
    linarith
  have hg1_nonneg : 0 ≤ gPrime p M 1 := by
    rw [gPrime_one p M hp2]
    have hq : (1 : ℚ) ≤ ((p + 1 : ℕ) : ℚ) / (p : ℚ) :=
      (one_le_div (by positivity)).mpr (by exact_mod_cast (by omega : p ≤ p + 1))
    have hart := log_div_ge_artanh hq 1
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hart
    have hrat_p : ((p : ℝ) + 1) / (p : ℝ) = 1 + 1 / (p : ℝ) := by
      field_simp [show (p : ℝ) ≠ 0 by linarith]
    have hu_p : (((p : ℝ) + 1) / (p : ℝ) - 1) / (((p : ℝ) + 1) / (p : ℝ) + 1) =
        1 / (2 * (p : ℝ) + 1) := by
      field_simp [show (p : ℝ) ≠ 0 by linarith]; ring
    have h2p1 : 2 / (2 * (p : ℝ) + 1) ≤ Real.log (1 + 1 / (p : ℝ)) := by
      push_cast at hart
      rw [hu_p, hrat_p] at hart
      have hsimp : 2 * ((1 / (2 * (p : ℝ) + 1)) ^ 1 / 1) = 2 / (2 * (p : ℝ) + 1) := by ring
      linarith
    have hlogP_hi : Real.log (P : ℝ) ≤ (logRatHi P 1 : ℝ) / S := by
      simpa using log_le_logRatHi P 1 (by decide) (by omega)
    have hlogp_P : Real.log (p : ℝ) ≤ Real.log (P : ℝ) :=
      Real.log_le_log (by linarith) (by exact_mod_cast hpP)
    have hhiR : ((2 * P + 1 : ℕ) : ℝ) * (logRatHi P 1 : ℝ) ≤ 2 * (M : ℝ) * S := by exact_mod_cast hhi
    have hbound : (logRatHi P 1 : ℝ) / S / (M : ℝ) ≤ 2 / (2 * (P : ℝ) + 1) := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by linarith)]
      push_cast at hhiR; linarith
    have hmonoP : 2 / (2 * (P : ℝ) + 1) ≤ 2 / (2 * (p : ℝ) + 1) :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) (by exact_mod_cast (by omega : 2 * p + 1 ≤ 2 * P + 1))
    have hdiv_le : Real.log (p : ℝ) / (M : ℝ) ≤ (logRatHi P 1 : ℝ) / S / (M : ℝ) :=
      div_le_div_of_nonneg_right (hlogp_P.trans hlogP_hi) hMR.le
    linarith
  refine ⟨?_, le_trans hg1_nonneg hg1_le⟩
  intro b
  rcases b with _ | b'
  · rw [gPrime_zero p M hp2]; exact le_trans hg1_nonneg hg1_le
  · have hstep1 : ((p - 1 : ℕ) : ℝ) / ((p : ℝ) * ((p : ℝ) ^ (1 + 1) - 1)) ≤ Real.log (p : ℝ) / (M : ℝ) := by
      have hlog381 : (logRatLo 381 1 : ℝ) / S ≤ Real.log (381 : ℝ) := by
        simpa using logRatLo_le 381 1 (by decide) (by decide)
      have hlog381_p : Real.log (381 : ℝ) ≤ Real.log (p : ℝ) := Real.log_le_log (by norm_num) hpR
      have hmedR : (M : ℝ) * S ≤ ((381 * 381 - 1 : ℕ) : ℝ) * (logRatLo 381 1 : ℝ) := by exact_mod_cast hmed
      have h1 : ((p - 1 : ℕ) : ℝ) / ((p : ℝ) * ((p : ℝ) ^ 2 - 1)) ≤ 1 / ((p : ℝ) ^ 2 - 1) := by
        have hpm1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
        rw [hpm1, div_le_div_iff₀ (by nlinarith) (by nlinarith)]
        nlinarith
      have h2 : 1 / ((p : ℝ) ^ 2 - 1) ≤ 1 / ((381 * 381 - 1 : ℕ) : ℝ) := by
        refine one_div_le_one_div_of_le (by norm_num) ?_
        norm_num; nlinarith
      have h3 : 1 / ((381 * 381 - 1 : ℕ) : ℝ) ≤ (logRatLo 381 1 : ℝ) / S / (M : ℝ) := by
        rw [div_div, div_le_div_iff₀ (by norm_num) (by positivity)]
        linarith
      have h4 : (logRatLo 381 1 : ℝ) / S / (M : ℝ) ≤ Real.log (p : ℝ) / (M : ℝ) :=
        div_le_div_of_nonneg_right (hlog381.trans hlog381_p) hMR.le
      linarith
    exact (gPrime_le_of_ge hp2 (Nat.succ_le_succ (Nat.zero_le b')) hstep1).trans hg1_le

private def findSmallA (p lp_lo M : ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _ => none
  | fuel + 1, a, pp =>
    if (p - 1) * M * S ≤ p * (pp - 1) * lp_lo then some a
    else findSmallA p lp_lo M fuel (a + 1) (pp * p)

private lemma findSmallA_sound (p lp_lo M : ℕ) :
    ∀ fuel a pp a', pp = p ^ (a + 1) →
      findSmallA p lp_lo M fuel a pp = some a' →
      (p - 1) * M * S ≤ p * (p ^ (a' + 1) - 1) * lp_lo := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ h; simp [findSmallA] at h
  | succ fuel ih =>
    intro a pp a' hpp h
    rw [findSmallA] at h
    split_ifs at h with hc
    · simp only [Option.some.injEq] at h
      subst h; rw [← hpp]; exact hc
    · exact ih (a + 1) (pp * p) a' (by rw [hpp, ← pow_succ]) h

private def smallBestLoop (p l1_hi lp_lo M : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, best => best
  | rem + 1, b, pb1, best =>
    let val := l1_hi - S / pb1 - S / (2 * pb1 * pb1) - (b * lp_lo) / M
    let best' := if best < val then val else best
    smallBestLoop p l1_hi lp_lo M rem (b + 1) (pb1 * p) best'

private lemma smallBestLoop_sound (p l1_hi lp_lo M : ℕ) :
    ∀ rem b pb1 best, pb1 = p ^ (b + 1) →
      best ≤ smallBestLoop p l1_hi lp_lo M rem b pb1 best ∧
      ∀ k, b ≤ k → k < b + rem →
        l1_hi - S / p ^ (k + 1) - S / (2 * p ^ (k + 1) * p ^ (k + 1)) - (k * lp_lo) / M ≤
          smallBestLoop p l1_hi lp_lo M rem b pb1 best := by
  intro rem
  induction rem with
  | zero =>
    intro b pb1 best _
    exact ⟨le_rfl, fun k h1 h2 => by omega⟩
  | succ rem ih =>
    intro b pb1 best hpb
    rw [smallBestLoop]
    set val := l1_hi - S / pb1 - S / (2 * pb1 * pb1) - (b * lp_lo) / M
    set best' := if best < val then val else best
    have hbb : best ≤ best' := by dsimp [best']; split_ifs <;> omega
    have hvb : val ≤ best' := by dsimp [best']; split_ifs <;> omega
    have ⟨hge, hloop⟩ := ih (b + 1) (pb1 * p) best' (by rw [hpb, ← pow_succ])
    refine ⟨le_trans hbb hge, fun k hk1 hk2 => ?_⟩
    rcases Nat.eq_or_lt_of_le hk1 with rfl | hlt
    · rw [← hpb]; exact le_trans hvb hge
    · exact hloop k hlt (by omega)

private def smallPrimeTermHiAux (fuel p l1_hi lp_lo M : ℕ) : Option ℕ :=
  match findSmallA p lp_lo M fuel 0 p with
  | none => none
  | some a => some (smallBestLoop p l1_hi lp_lo M a 1 (p * p) 0)

private def smallPrimeTermHi (p l1_hi lp_lo M : ℕ) : Option ℕ :=
  smallPrimeTermHiAux 26 p l1_hi lp_lo M

private lemma smallPrimeTermHi_k_bound {p l1_hi lp_lo M k : ℕ}
    (hp : 2 ≤ p) (hM : 0 < M)
    (hlog1_hi : Real.log ((p : ℝ) / ((p : ℝ) - 1)) ≤ (l1_hi : ℝ) / S)
    (hlogp_lo : (lp_lo : ℝ) / S ≤ Real.log (p : ℝ)) :
    gPrime p M (k + 1) ≤
      ((l1_hi - S / p ^ (k + 2) - S / (2 * p ^ (k + 2) * p ^ (k + 2)) - ((k + 1) * lp_lo) / M : ℕ) : ℝ) / S := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hSR : (0 : ℝ) < S := by norm_num [S]
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  set m := k + 1
  have hpk1_pos : (0 : ℝ) < (p : ℝ) ^ (m + 1) := by positivity
  have hpk1_gt1 : (1 : ℝ) < (p : ℝ) ^ (m + 1) := by
    calc (1 : ℝ) < (2 : ℝ) ^ 1 := by norm_num
      _ ≤ (p : ℝ) ^ 1 := pow_le_pow_left₀ (by norm_num) hpR 1
      _ ≤ (p : ℝ) ^ (m + 1) := pow_le_pow_right₀ (by linarith) (by omega)
  have hsplit : Real.log (((p : ℝ) ^ (m + 1) - 1) / ((p : ℝ) ^ m * ((p : ℝ) - 1))) =
      Real.log ((p : ℝ) / ((p : ℝ) - 1)) + Real.log (1 - 1 / (p : ℝ) ^ (m + 1)) := by
    have h1 : 0 < (p : ℝ) / ((p : ℝ) - 1) := div_pos (by linarith) (by linarith)
    have h2 : 0 < 1 - 1 / (p : ℝ) ^ (m + 1) := by
      rw [sub_pos, div_lt_one hpk1_pos]; exact hpk1_gt1
    rw [← Real.log_mul h1.ne' h2.ne']
    congr 1
    have hpk : (p : ℝ) ^ (m + 1) = (p : ℝ) ^ m * (p : ℝ) := by rw [pow_succ]
    field_simp [show (p : ℝ) - 1 ≠ 0 by linarith, hpk1_pos.ne', show (p : ℝ) ^ m ≠ 0 by positivity]
    rw [hpk]; ring
  have hquad := log_one_sub_le_quad (x := 1 / (p : ℝ) ^ (m + 1)) (by positivity)
    (by rw [div_lt_one hpk1_pos]; exact hpk1_gt1)
  have hd1 := nat_div_le_real S (p ^ (m + 1))
  have hd2 := nat_div_le_real S (2 * p ^ (m + 1) * p ^ (m + 1))
  have hd3 := nat_div_le_real (m * lp_lo) M
  have hs1 := nat_cast_sub_ge l1_hi (S / p ^ (m + 1))
  have hs2 := nat_cast_sub_ge (l1_hi - S / p ^ (m + 1)) (S / (2 * p ^ (m + 1) * p ^ (m + 1)))
  have hs3 := nat_cast_sub_ge (l1_hi - S / p ^ (m + 1) - S / (2 * p ^ (m + 1) * p ^ (m + 1))) ((m * lp_lo) / M)
  have hterm1 : ((S / p ^ (m + 1) : ℕ) : ℝ) / S ≤ 1 / (p : ℝ) ^ (m + 1) := by
    rw [div_le_iff₀ hSR]
    have : (S : ℝ) / ((p ^ (m + 1) : ℕ) : ℝ) = 1 / (p : ℝ) ^ (m + 1) * S := by push_cast; ring
    linarith
  have hterm2 : ((S / (2 * p ^ (m + 1) * p ^ (m + 1)) : ℕ) : ℝ) / S ≤
      (1 / (p : ℝ) ^ (m + 1)) ^ 2 / 2 := by
    rw [div_le_iff₀ hSR]
    have : (S : ℝ) / ((2 * p ^ (m + 1) * p ^ (m + 1) : ℕ) : ℝ) =
        (1 / (p : ℝ) ^ (m + 1)) ^ 2 / 2 * S := by push_cast; ring
    linarith
  have hterm3 : (((m * lp_lo) / M : ℕ) : ℝ) / S ≤ (m : ℝ) * Real.log (p : ℝ) / (M : ℝ) := by
    have hmul : ((m * lp_lo : ℕ) : ℝ) / (M : ℝ) / S = (m : ℝ) * ((lp_lo : ℝ) / S) / (M : ℝ) := by
      push_cast; ring
    have h1 : (((m * lp_lo) / M : ℕ) : ℝ) / S ≤ ((m * lp_lo : ℕ) : ℝ) / (M : ℝ) / S :=
      div_le_div_of_nonneg_right hd3 hSR.le
    have h2 : (m : ℝ) * ((lp_lo : ℝ) / S) / (M : ℝ) ≤ (m : ℝ) * Real.log (p : ℝ) / (M : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlogp_lo (Nat.cast_nonneg m)) hMR.le
    linarith
  have hnum : (l1_hi : ℝ) - ((S / p ^ (m + 1) : ℕ) : ℝ) -
      ((S / (2 * p ^ (m + 1) * p ^ (m + 1)) : ℕ) : ℝ) - (((m * lp_lo) / M : ℕ) : ℝ) ≤
      ((l1_hi - S / p ^ (m + 1) - S / (2 * p ^ (m + 1) * p ^ (m + 1)) - (m * lp_lo) / M : ℕ) : ℝ) := by
    linarith
  have hdiv := div_le_div_of_nonneg_right hnum hSR.le
  simp only [sub_div] at hdiv
  dsimp [gPrime]
  rw [hsplit]
  linarith

private lemma smallPrimeTermHiAux_sound {fuel p l1_hi lp_lo M res : ℕ}
    (hp : 2 ≤ p) (hM : 0 < M)
    (hl1 : l1_hi = logRatHi p (p - 1)) (hlp : lp_lo = logRatLo p 1)
    (h : smallPrimeTermHiAux fuel p l1_hi lp_lo M = some res) :
    ∀ b : ℕ, gPrime p M b ≤ (res : ℝ) / S := by
  dsimp only [smallPrimeTermHiAux] at h
  cases hf : findSmallA p lp_lo M fuel 0 p with
  | none => rw [hf] at h; cases h
  | some a =>
    rw [hf] at h
    simp only [Option.some.injEq] at h
    subst h
    have ha_cond := findSmallA_sound p lp_lo M fuel 0 p a (by rw [zero_add, pow_one]) hf
    have hloop := smallBestLoop_sound p l1_hi lp_lo M a 1 (p * p) 0 (by rw [pow_two])
    have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
    have hSR : (0 : ℝ) < S := by norm_num [S]
    have hMR : (0 : ℝ) < M := by exact_mod_cast hM
    have hlogp_lo : (lp_lo : ℝ) / S ≤ Real.log (p : ℝ) := by
      rw [hlp]; simpa using logRatLo_le p 1 (by decide) (by omega)
    have hlog1_hi : Real.log ((p : ℝ) / ((p : ℝ) - 1)) ≤ (l1_hi : ℝ) / S := by
      rw [hl1]
      have h := log_le_logRatHi p (p - 1) (by omega) (by omega)
      have hpm1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      rwa [hpm1] at h
    have hle_k : ∀ k : ℕ, k ≤ a → gPrime p M k ≤ (smallBestLoop p l1_hi lp_lo M a 1 (p * p) 0 : ℝ) / S := by
      intro k hk
      rcases k with _ | k'
      · rw [gPrime_zero p M hp]; positivity
      · have hval_le := hloop.2 (k' + 1) (by omega) (by omega)
        have hcast_le : ((l1_hi - S / p ^ (k' + 2) - S / (2 * p ^ (k' + 2) * p ^ (k' + 2)) -
            ((k' + 1) * lp_lo) / M : ℕ) : ℝ) / S ≤
            (smallBestLoop p l1_hi lp_lo M a 1 (p * p) 0 : ℝ) / S :=
          div_le_div_of_nonneg_right (by exact_mod_cast hval_le) hSR.le
        exact (smallPrimeTermHi_k_bound hp hM hlog1_hi hlogp_lo).trans hcast_le
    intro b
    by_cases hba : b ≤ a
    · exact hle_k b hba
    · have hab : a ≤ b := by omega
      have hpa1 : 1 ≤ p ^ (a + 1) := Nat.one_le_pow _ _ (by omega)
      have ha_step : ((p - 1 : ℕ) : ℝ) / ((p : ℝ) * ((p : ℝ) ^ (a + 1) - 1)) ≤ Real.log (p : ℝ) / (M : ℝ) := by
        have hpa_pos : (0 : ℝ) < (p : ℝ) ^ (a + 1) - 1 := by
          have : (1 : ℝ) < (p : ℝ) ^ (a + 1) := by
            calc (1 : ℝ) < (2 : ℝ) ^ 1 := by norm_num
              _ ≤ (p : ℝ) ^ 1 := pow_le_pow_left₀ (by norm_num) hpR 1
              _ ≤ (p : ℝ) ^ (a + 1) := pow_le_pow_right₀ (by linarith) (by omega)
          linarith
        have hcondR : ((p - 1 : ℕ) : ℝ) * (M : ℝ) * S ≤
            (p : ℝ) * (((p ^ (a + 1) - 1 : ℕ) : ℝ)) * (lp_lo : ℝ) := by exact_mod_cast ha_cond
        rw [Nat.cast_sub hpa1, Nat.cast_pow, Nat.cast_one] at hcondR
        have h1 : ((p - 1 : ℕ) : ℝ) / ((p : ℝ) * ((p : ℝ) ^ (a + 1) - 1)) ≤ (lp_lo : ℝ) / S / (M : ℝ) := by
          rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
        have h2 : (lp_lo : ℝ) / S / (M : ℝ) ≤ Real.log (p : ℝ) / (M : ℝ) :=
          div_le_div_of_nonneg_right hlogp_lo hMR.le
        exact h1.trans h2
      exact (gPrime_le_of_ge hp hab ha_step).trans (hle_k a le_rfl)

private lemma smallPrimeTermHi_sound {p l1_hi lp_lo M res : ℕ}
    (hp : 2 ≤ p) (hM : 0 < M)
    (hl1 : l1_hi = logRatHi p (p - 1)) (hlp : lp_lo = logRatLo p 1)
    (h : smallPrimeTermHi p l1_hi lp_lo M = some res) :
    ∀ b : ℕ, gPrime p M b ≤ (res : ℝ) / S :=
  smallPrimeTermHiAux_sound hp hM hl1 hlp h

private def smallSumList (M P : ℕ) : List (ℕ × ℕ × ℕ) → Option ℕ
  | [] => some 0
  | (p, l1_hi, lp_lo) :: rest =>
    match smallSumList M P rest with
    | none => none
    | some acc =>
      if p ≤ P then
        match smallPrimeTermHi p l1_hi lp_lo M with
        | none => none
        | some t => some (t + acc)
      else some acc

private lemma smallSumList_sound (M P : ℕ) (hM : 0 < M) (v : ℕ → ℕ) :
    ∀ (L : List (ℕ × ℕ × ℕ)) (tot : ℕ),
      (L.map Prod.fst).Nodup →
      (∀ t ∈ L, 2 ≤ t.1 ∧ t.2.1 = logRatHi t.1 (t.1 - 1) ∧ t.2.2 = logRatLo t.1 1) →
      smallSumList M P L = some tot →
      ∀ (T : Finset ℕ), (∀ p ∈ T, p ≤ P ∧ ∃ l1 lp, (p, l1, lp) ∈ L) →
        ∑ p ∈ T, gPrime p M (v p) ≤ (tot : ℝ) / S := by
  intro L
  induction L with
  | nil =>
    intro tot _ _ hsum T hT
    simp only [smallSumList, Option.some.injEq] at hsum
    subst hsum
    have hTe : T = ∅ := by
      ext p; simp only [Finset.notMem_empty, iff_false]
      intro hp; obtain ⟨_, _, _, hm⟩ := hT p hp; cases hm
    rw [hTe]; simp
  | cons hd rest ih =>
    rcases hd with ⟨p, l1, lp⟩
    intro tot hnodup hok hsum T hT
    simp only [List.map_cons, List.nodup_cons] at hnodup
    obtain ⟨_, hnodup_rest⟩ := hnodup
    have hok_hd := hok (p, l1, lp) (List.mem_cons_self ..)
    have hok_rest : ∀ t ∈ rest, 2 ≤ t.1 ∧ t.2.1 = logRatHi t.1 (t.1 - 1) ∧ t.2.2 = logRatLo t.1 1 :=
      fun t ht => hok t (List.mem_cons_of_mem _ ht)
    simp only [smallSumList] at hsum
    cases hrest : smallSumList M P rest with
    | none => rw [hrest] at hsum; cases hsum
    | some acc =>
      rw [hrest] at hsum
      dsimp only at hsum
      have hT_erase : ∀ q ∈ T.erase p, q ≤ P ∧ ∃ l1' lp', (q, l1', lp') ∈ rest := by
        intro q hq
        have hq_ne : q ≠ p := (Finset.mem_erase.mp hq).1
        have hq_T : q ∈ T := (Finset.mem_erase.mp hq).2
        obtain ⟨hqP, l1', lp', hmem⟩ := hT q hq_T
        refine ⟨hqP, l1', lp', ?_⟩
        rcases List.mem_cons.mp hmem with heq | hm
        · exact absurd (congrArg Prod.fst heq) hq_ne
        · exact hm
      have ih_acc := ih acc hnodup_rest hok_rest hrest (T.erase p) hT_erase
      by_cases hpP : p ≤ P
      · rw [if_pos hpP] at hsum
        cases hterm : smallPrimeTermHi p l1 lp M with
        | none => rw [hterm] at hsum; cases hsum
        | some t =>
          rw [hterm] at hsum
          simp only [Option.some.injEq] at hsum
          subst hsum
          have ht_bound := smallPrimeTermHi_sound hok_hd.1 hM hok_hd.2.1 hok_hd.2.2 hterm (v p)
          rw [Nat.cast_add, add_div]
          by_cases hpT : p ∈ T
          · rw [← Finset.add_sum_erase T (fun q => gPrime q M (v q)) hpT]
            linarith
          · have hTeq : T.erase p = T := Finset.erase_eq_of_notMem hpT
            rw [hTeq] at ih_acc
            have ht0 : (0 : ℝ) ≤ (t : ℝ) / S := by positivity
            linarith
      · rw [if_neg hpP] at hsum
        simp only [Option.some.injEq] at hsum
        subst hsum
        have hp_not_T : p ∉ T := fun hpT => hpP (hT p hpT).1
        rw [Finset.erase_eq_of_notMem hp_not_T] at ih_acc
        exact ih_acc

private def refS1 (P : ℕ) : ℕ :=
  ∑ n ∈ (Finset.Ioc 380 P).filter (fun n => keepPrime n = true), log1pInvHi n

private def refTh (P : ℕ) : ℕ :=
  ∑ n ∈ (Finset.Ioc 380 P).filter (fun n => keepPrime n = true), logRatLo n 1

private def advancePrimesGo : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, s1, th => (s1, th)
  | fuel + 1, n, s1, th =>
    if keepPrime n then
      advancePrimesGo fuel (n + 1) (s1 + log1pInvHi n) (th + logRatLo n 1)
    else
      advancePrimesGo fuel (n + 1) s1 th

private def advancePrimes (curP P curS1 curTh : ℕ) : ℕ × ℕ :=
  advancePrimesGo (P - curP) (curP + 1) curS1 curTh

private lemma advancePrimesGo_sound :
    ∀ fuel k s1 th, 380 ≤ k → s1 = refS1 k → th = refTh k →
      advancePrimesGo fuel (k + 1) s1 th = (refS1 (k + fuel), refTh (k + fuel)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k s1 th _ hs ht
    simp [advancePrimesGo, hs, ht]
  | succ fuel ih =>
    intro k s1 th hk hs ht
    rw [advancePrimesGo]
    have hIoc : Finset.Ioc 380 (k + 1) = insert (k + 1) (Finset.Ioc 380 k) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnotmem : k + 1 ∉ (Finset.Ioc 380 k).filter (fun n => keepPrime n = true) := by
      simp only [Finset.mem_filter, Finset.mem_Ioc]; omega
    have hS1_step : refS1 (k + 1) = refS1 k + if keepPrime (k + 1) = true then log1pInvHi (k + 1) else 0 := by
      dsimp [refS1]; rw [hIoc, Finset.filter_insert]
      by_cases hkp : keepPrime (k + 1) = true
      · rw [if_pos hkp, if_pos hkp, Finset.sum_insert hnotmem, add_comm]
      · rw [if_neg hkp, if_neg hkp, Nat.add_zero]
    have hTh_step : refTh (k + 1) = refTh k + if keepPrime (k + 1) = true then logRatLo (k + 1) 1 else 0 := by
      dsimp [refTh]; rw [hIoc, Finset.filter_insert]
      by_cases hkp : keepPrime (k + 1) = true
      · rw [if_pos hkp, if_pos hkp, Finset.sum_insert hnotmem, add_comm]
      · rw [if_neg hkp, if_neg hkp, Nat.add_zero]
    have hidx : k + 1 + fuel = k + (fuel + 1) := by omega
    by_cases hkp : keepPrime (k + 1) = true
    · rw [if_pos hkp]
      rw [if_pos hkp] at hS1_step hTh_step
      have := ih (k + 1) (s1 + log1pInvHi (k + 1)) (th + logRatLo (k + 1) 1) (by omega)
        (by rw [hS1_step, hs]) (by rw [hTh_step, ht])
      rwa [hidx] at this
    · rw [if_neg hkp]
      rw [if_neg hkp, Nat.add_zero] at hS1_step hTh_step
      have := ih (k + 1) s1 th (by omega) (by omega) (by omega)
      rwa [hidx] at this

private lemma advancePrimes_sound {curP P curS1 curTh : ℕ}
    (h380 : 380 ≤ curP) (hle : curP ≤ P) (hs : curS1 = refS1 curP) (ht : curTh = refTh curP) :
    advancePrimes curP P curS1 curTh = (refS1 P, refTh P) := by
  dsimp [advancePrimes]
  have h := advancePrimesGo_sound (P - curP) curP curS1 curTh h380 hs ht
  have heq : curP + (P - curP) = P := by omega
  rwa [heq] at h

private lemma log_sigma_div_sub_log_div_M {n M : ℕ} (hn : 1 ≤ n) :
    Real.log ((σ 1 n : ℝ) / n) - Real.log (n : ℝ) / (M : ℝ) =
      ∑ p ∈ n.primeFactors, gPrime p M (n.factorization p) := by
  have hn0 : n ≠ 0 := by omega
  have hsigma : (σ 1 n : ℝ) =
      ∏ p ∈ n.primeFactors, ∑ i ∈ Finset.range (n.factorization p + 1), (p : ℝ) ^ i := by
    have h := ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) (n := n) hn0
    rw [h]; simp
  have hnprod : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p) := by
    have hNat : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n := by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn0
    exact_mod_cast hNat.symm
  have hterm_eq : ∀ p ∈ n.primeFactors,
      (∑ i ∈ Finset.range (n.factorization p + 1), (p : ℝ) ^ i) / (p : ℝ) ^ (n.factorization p) =
      ((p : ℝ) ^ (n.factorization p + 1) - 1) / ((p : ℝ) ^ (n.factorization p) * ((p : ℝ) - 1)) := by
    intro p hp
    have hpR : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    rw [geom_sum_eq (ne_of_gt hpR)]
    have hne1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have hne2 : (p : ℝ) ^ (n.factorization p) ≠ 0 := by positivity
    field_simp [hne1, hne2]
  have hterm_ne : ∀ p ∈ n.primeFactors,
      ((p : ℝ) ^ (n.factorization p + 1) - 1) / ((p : ℝ) ^ (n.factorization p) * ((p : ℝ) - 1)) ≠ 0 := by
    intro p hp
    have hpR : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    have hpow : (1 : ℝ) < (p : ℝ) ^ (n.factorization p + 1) :=
      one_lt_pow₀ hpR (Nat.succ_ne_zero _)
    exact div_ne_zero (by linarith) (mul_ne_zero (by positivity) (by linarith))
  have hlog_sig : Real.log ((σ 1 n : ℝ) / n) =
      ∑ p ∈ n.primeFactors, Real.log (((p : ℝ) ^ (n.factorization p + 1) - 1) /
        ((p : ℝ) ^ (n.factorization p) * ((p : ℝ) - 1))) := by
    rw [hsigma, hnprod, ← Finset.prod_div_distrib]
    have hcongr : (∏ p ∈ n.primeFactors,
        (∑ i ∈ Finset.range (n.factorization p + 1), (p : ℝ) ^ i) / (p : ℝ) ^ (n.factorization p)) =
        ∏ p ∈ n.primeFactors,
          ((p : ℝ) ^ (n.factorization p + 1) - 1) / ((p : ℝ) ^ (n.factorization p) * ((p : ℝ) - 1)) :=
      Finset.prod_congr rfl hterm_eq
    rw [hcongr, Real.log_prod hterm_ne]
  have hlog_n : Real.log (n : ℝ) / (M : ℝ) =
      ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log (p : ℝ) / (M : ℝ) := by
    rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization, Finset.sum_div]
  rw [hlog_sig, hlog_n, ← Finset.sum_sub_distrib]
  rfl

private def checkOne (curP curS1 curTh curA B M P : ℕ) : Option (ℕ × ℕ × ℕ × ℕ) :=
  if 10000 ≤ curA ∧ curA < B ∧ 0 < M ∧ P ≤ 75000 ∧ M * S ≤ (P + 1) * logRatLo (P + 1) 1 then
    let logA_lo := logRatLo curA 10000
    if S ≤ logA_lo then
      let rhs_lo := gammaLo + logRatLo logA_lo S
      let add_B := (S * B + 10000 * M - 1) / (10000 * M)
      if P ≤ 380 then
        match smallSumList M P smallData with
        | none => none
        | some sSum =>
          if sSum + add_B < rhs_lo then some (curP, curS1, curTh, B)
          else none
      else
        if curP ≤ P ∧ (2 * P + 1) * logRatHi P 1 ≤ 2 * M * S ∧
            M * S ≤ (381 * 381 - 1) * logRatLo 381 1 then
          let pRes := advancePrimes curP P curS1 curTh
          match smallSumList M P smallData with
          | none => none
          | some sSum =>
            if sSum + (pRes.1 - pRes.2 / M) + add_B < rhs_lo then
              some (P, pRes.1, pRes.2, B)
            else
              none
        else none
    else none
  else none

private lemma robin_of_interval_bound {n curA B M F_hi : ℕ}
    (hn1 : 1 ≤ n) (hcurA : 10000 ≤ curA) (hM : 0 < M)
    (hlogA_ge : S ≤ logRatLo curA 10000)
    (hA : (curA : ℝ) / 10000 ≤ Real.log (n : ℝ))
    (hB : Real.log (n : ℝ) < (B : ℝ) / 10000)
    (hF : ∑ p ∈ n.primeFactors, gPrime p M (n.factorization p) ≤ (F_hi : ℝ) / S)
    (hcert : F_hi + (S * B + 10000 * M - 1) / (10000 * M) <
      gammaLo + logRatLo (logRatLo curA 10000) S) :
    (σ 1 n : ℝ) < Real.exp Real.eulerMascheroniConstant * n * Real.log (Real.log n) := by
  have hSR : (0 : ℝ) < S := by norm_num [S]
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hsum_eq := log_sigma_div_sub_log_div_M (M := M) hn1
  have haddB : Real.log (n : ℝ) / (M : ℝ) < (((S * B + 10000 * M - 1) / (10000 * M) : ℕ) : ℝ) / S := by
    have h1 : Real.log (n : ℝ) / (M : ℝ) < (B : ℝ) / 10000 / (M : ℝ) :=
      div_lt_div_of_pos_right hB hMR
    have h2 : (B : ℝ) / 10000 / (M : ℝ) = ((S * B : ℕ) : ℝ) / ((10000 * M : ℕ) : ℝ) / S := by
      push_cast; field_simp [hSR.ne', hMR.ne']
    have h3 := real_div_le_nat_ceil (S * B) (10000 * M) (by positivity)
    have h4 := div_le_div_of_nonneg_right h3 hSR.le
    linarith
  have hlogA_pos : (0 : ℝ) < (curA : ℝ) / 10000 := by
    have : (10000 : ℝ) ≤ curA := by exact_mod_cast hcurA
    linarith
  have hlogA_lo : (logRatLo curA 10000 : ℝ) / S ≤ Real.log (Real.log (n : ℝ)) := by
    have h1 := logRatLo_le curA 10000 (by decide) hcurA
    have h2 : Real.log ((curA : ℝ) / 10000) ≤ Real.log (Real.log (n : ℝ)) :=
      Real.log_le_log hlogA_pos hA
    exact h1.trans h2
  have hlogA_ge1 : (1 : ℝ) ≤ (logRatLo curA 10000 : ℝ) / S := by
    rw [one_le_div hSR]; exact_mod_cast hlogA_ge
  have hloglog_pos : (0 : ℝ) < Real.log (Real.log (n : ℝ)) := by linarith
  have hloglogA_lo : (logRatLo (logRatLo curA 10000) S : ℝ) / S ≤ Real.log (Real.log (Real.log (n : ℝ))) := by
    have h1 := logRatLo_le (logRatLo curA 10000) S (by norm_num [S]) hlogA_ge
    have h2 : Real.log ((logRatLo curA 10000 : ℝ) / S) ≤ Real.log (Real.log (Real.log (n : ℝ))) :=
      Real.log_le_log (by linarith) hlogA_lo
    exact h1.trans h2
  have hgamma := gammaLo_le_eulerMascheroni
  have hcertR : ((F_hi : ℝ) + (((S * B + 10000 * M - 1) / (10000 * M) : ℕ) : ℝ)) / S ≤
      ((gammaLo : ℝ) + (logRatLo (logRatLo curA 10000) S : ℝ)) / S := by
    apply div_le_div_of_nonneg_right _ hSR.le
    exact_mod_cast (le_of_lt hcert)
  have hlog_lt : Real.log ((σ 1 n : ℝ) / n) <
      Real.eulerMascheroniConstant + Real.log (Real.log (Real.log (n : ℝ))) := by
    rw [add_div, add_div] at hcertR
    linarith
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsig_pos : (0 : ℝ) < σ 1 n := by
    have : 0 < σ 1 n := by rw [ArithmeticFunction.sigma_pos_iff]; omega
    exact_mod_cast this
  have hexp := Real.exp_lt_exp.mpr hlog_lt
  rw [Real.exp_log (div_pos hsig_pos hnR), Real.exp_add, Real.exp_log hloglog_pos] at hexp
  rw [div_lt_iff₀ hnR] at hexp
  simpa only [mul_assoc, mul_comm (Real.log (Real.log (n : ℝ))) (n : ℝ)] using hexp

private lemma checkOne_sound {curP curS1 curTh curA B M P newP newS1 newTh newA : ℕ}
    (hinv : 380 ≤ curP ∧ curP ≤ 75000 ∧ curS1 = refS1 curP ∧ curTh = refTh curP)
    (hchk : checkOne curP curS1 curTh curA B M P = some (newP, newS1, newTh, newA)) :
    (380 ≤ newP ∧ newP ≤ 75000 ∧ newS1 = refS1 newP ∧ newTh = refTh newP) ∧
    newA = B ∧
    ∀ n : ℕ, 1 ≤ n → (curA : ℝ) / 10000 ≤ Real.log (n : ℝ) → Real.log (n : ℝ) < (B : ℝ) / 10000 →
      (σ 1 n : ℝ) < Real.exp Real.eulerMascheroniConstant * n * Real.log (Real.log n) := by
  dsimp only [checkOne] at hchk
  by_cases hc1 : 10000 ≤ curA ∧ curA < B ∧ 0 < M ∧ P ≤ 75000 ∧ M * S ≤ (P + 1) * logRatLo (P + 1) 1
  · rw [if_pos hc1] at hchk
    obtain ⟨h10k, _, hM, hP75, htail_cond⟩ := hc1
    by_cases hc2 : S ≤ logRatLo curA 10000
    · rw [if_pos hc2] at hchk
      by_cases hcP : P ≤ 380
      · rw [if_pos hcP] at hchk
        cases hsm : smallSumList M P smallData with
        | none => rw [hsm] at hchk; cases hchk
        | some sSum =>
          rw [hsm] at hchk
          dsimp only at hchk
          by_cases hlt : sSum + (S * B + 10000 * M - 1) / (10000 * M) <
              gammaLo + logRatLo (logRatLo curA 10000) S
          · rw [if_pos hlt] at hchk
            simp only [Option.some.injEq, Prod.mk.injEq] at hchk
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hchk
            refine ⟨hinv, rfl, fun n hn1 hA hB => ?_⟩
            refine robin_of_interval_bound hn1 h10k hM hc2 hA hB ?_ hlt
            have hsplit : ∑ p ∈ n.primeFactors, gPrime p M (n.factorization p) =
                (∑ p ∈ n.primeFactors.filter (fun p => p ≤ P), gPrime p M (n.factorization p)) +
                (∑ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ P), gPrime p M (n.factorization p)) :=
              (Finset.sum_filter_add_sum_filter_not _ _ _).symm
            have htail : ∑ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ P), gPrime p M (n.factorization p) ≤ 0 := by
              apply Finset.sum_nonpos
              intro p hp
              rw [Finset.mem_filter] at hp
              exact gPrime_tail_le_zero (Nat.prime_of_mem_primeFactors hp.1).two_le hM (by omega) htail_cond
            have hsmall : ∑ p ∈ n.primeFactors.filter (fun p => p ≤ P), gPrime p M (n.factorization p) ≤
                (sSum : ℝ) / S := by
              apply smallSumList_sound M P hM n.factorization smallData sSum smallData_nodup
              · intro t ht
                have h := of_decide_eq_true (List.all_eq_true.mp smallData_entries_ok t ht)
                exact ⟨h.1, h.2.2.1, h.2.2.2⟩
              · exact hsm
              · intro p hp
                rw [Finset.mem_filter] at hp
                exact ⟨hp.2, prime_mem_smallData (Nat.prime_of_mem_primeFactors hp.1) (by omega)⟩
            linarith
          · rw [if_neg hlt] at hchk; cases hchk
      · rw [if_neg hcP] at hchk
        by_cases hcMed : curP ≤ P ∧ (2 * P + 1) * logRatHi P 1 ≤ 2 * M * S ∧
            M * S ≤ (381 * 381 - 1) * logRatLo 381 1
        · rw [if_pos hcMed] at hchk
          obtain ⟨hcurP_le, hhi_cond, hmed_cond⟩ := hcMed
          have hadv : advancePrimes curP P curS1 curTh = (refS1 P, refTh P) :=
            advancePrimes_sound hinv.1 hcurP_le hinv.2.2.1 hinv.2.2.2
          rw [hadv] at hchk
          cases hsm : smallSumList M P smallData with
          | none => rw [hsm] at hchk; cases hchk
          | some sSum =>
            rw [hsm] at hchk
            dsimp only at hchk
            by_cases hlt : sSum + (refS1 P - refTh P / M) + (S * B + 10000 * M - 1) / (10000 * M) <
                gammaLo + logRatLo (logRatLo curA 10000) S
            · rw [if_pos hlt] at hchk
              simp only [Option.some.injEq, Prod.mk.injEq] at hchk
              obtain ⟨rfl, rfl, rfl, rfl⟩ := hchk
              refine ⟨⟨by omega, hP75, rfl, rfl⟩, rfl, fun n hn1 hA hB => ?_⟩
              refine robin_of_interval_bound hn1 h10k hM hc2 hA hB ?_ hlt
              have hSR : (0 : ℝ) < S := by norm_num [S]
              have hsplit1 : ∑ p ∈ n.primeFactors, gPrime p M (n.factorization p) =
                  (∑ p ∈ n.primeFactors.filter (fun p => p ≤ P), gPrime p M (n.factorization p)) +
                  (∑ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ P), gPrime p M (n.factorization p)) :=
                (Finset.sum_filter_add_sum_filter_not _ _ _).symm
              have hsplit2 : ∑ p ∈ n.primeFactors.filter (fun p => p ≤ P), gPrime p M (n.factorization p) =
                  (∑ p ∈ (n.primeFactors.filter (fun p => p ≤ P)).filter (fun p => p ≤ 380),
                    gPrime p M (n.factorization p)) +
                  (∑ p ∈ (n.primeFactors.filter (fun p => p ≤ P)).filter (fun p => ¬ p ≤ 380),
                    gPrime p M (n.factorization p)) :=
                (Finset.sum_filter_add_sum_filter_not _ _ _).symm
              have htail : ∑ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ P), gPrime p M (n.factorization p) ≤ 0 := by
                apply Finset.sum_nonpos
                intro p hp
                rw [Finset.mem_filter] at hp
                exact gPrime_tail_le_zero (Nat.prime_of_mem_primeFactors hp.1).two_le hM (by omega) htail_cond
              have hsmall : ∑ p ∈ (n.primeFactors.filter (fun p => p ≤ P)).filter (fun p => p ≤ 380),
                  gPrime p M (n.factorization p) ≤ (sSum : ℝ) / S := by
                apply smallSumList_sound M P hM n.factorization smallData sSum smallData_nodup
                · intro t ht
                  have h := of_decide_eq_true (List.all_eq_true.mp smallData_entries_ok t ht)
                  exact ⟨h.1, h.2.2.1, h.2.2.2⟩
                · exact hsm
                · intro p hp
                  rw [Finset.mem_filter, Finset.mem_filter] at hp
                  exact ⟨hp.1.2, prime_mem_smallData (Nat.prime_of_mem_primeFactors hp.1.1) hp.2⟩
              have hmed : ∑ p ∈ (n.primeFactors.filter (fun p => p ≤ P)).filter (fun p => ¬ p ≤ 380),
                  gPrime p M (n.factorization p) ≤ ((refS1 P - refTh P / M : ℕ) : ℝ) / S := by
                let U := (Finset.Ioc 380 P).filter (fun q => keepPrime q = true)
                have hsub : (n.primeFactors.filter (fun p => p ≤ P)).filter (fun p => ¬ p ≤ 380) ⊆ U := by
                  intro p hp
                  rw [Finset.mem_filter, Finset.mem_filter] at hp
                  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp.1.1
                  rw [Finset.mem_filter, Finset.mem_Ioc]
                  refine ⟨⟨by omega, hp.1.2⟩, (keepPrime_iff_prime (by omega) (by omega)).mpr hpr⟩
                have hstep1 : ∑ p ∈ (n.primeFactors.filter (fun p => p ≤ P)).filter (fun p => ¬ p ≤ 380),
                    gPrime p M (n.factorization p) ≤
                    ∑ p ∈ (n.primeFactors.filter (fun p => p ≤ P)).filter (fun p => ¬ p ≤ 380),
                      ((log1pInvHi p : ℝ) / S - (logRatLo p 1 : ℝ) / ((S : ℝ) * M)) := by
                  apply Finset.sum_le_sum
                  intro p hp
                  rw [Finset.mem_filter, Finset.mem_filter] at hp
                  exact (gPrime_med_bounds (by omega) hp.1.2 hM hhi_cond hmed_cond).1 (n.factorization p)
                have hstep2 : ∑ p ∈ (n.primeFactors.filter (fun p => p ≤ P)).filter (fun p => ¬ p ≤ 380),
                    ((log1pInvHi p : ℝ) / S - (logRatLo p 1 : ℝ) / ((S : ℝ) * M)) ≤
                    ∑ p ∈ U, ((log1pInvHi p : ℝ) / S - (logRatLo p 1 : ℝ) / ((S : ℝ) * M)) := by
                  apply Finset.sum_le_sum_of_subset_of_nonneg hsub
                  intro q hq _
                  rw [Finset.mem_filter, Finset.mem_Ioc] at hq
                  exact (gPrime_med_bounds (by omega) hq.1.2 hM hhi_cond hmed_cond).2
                have hstep3 : ∑ p ∈ U, ((log1pInvHi p : ℝ) / S - (logRatLo p 1 : ℝ) / ((S : ℝ) * M)) =
                    ((refS1 P : ℝ) - (refTh P : ℝ) / (M : ℝ)) / S := by
                  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div]
                  have h1 : ∑ p ∈ U, (log1pInvHi p : ℝ) = (refS1 P : ℝ) := by
                    dsimp [refS1, U]; push_cast; rfl
                  have h2 : ∑ p ∈ U, (logRatLo p 1 : ℝ) = (refTh P : ℝ) := by
                    dsimp [refTh, U]; push_cast; rfl
                  rw [h1, h2, sub_div, div_div]; ring
                have hstep4 : ((refS1 P : ℝ) - (refTh P : ℝ) / (M : ℝ)) / S ≤
                    ((refS1 P - refTh P / M : ℕ) : ℝ) / S := by
                  apply div_le_div_of_nonneg_right _ hSR.le
                  have hd := nat_div_le_real (refTh P) M
                  have hsb := nat_cast_sub_ge (refS1 P) (refTh P / M)
                  linarith
                linarith
              rw [Nat.cast_add, add_div]
              linarith
            · rw [if_neg hlt] at hchk; cases hchk
        · rw [if_neg hcMed] at hchk; cases hchk
    · rw [if_neg hc2] at hchk; cases hchk
  · rw [if_neg hc1] at hchk; cases hchk

/- Part 5: 20 verified certificate chunks and main theorem -/

private def checkChunk : ℕ × ℕ × ℕ × ℕ → List (ℕ × ℕ × ℕ) → Option (ℕ × ℕ × ℕ × ℕ)
  | st, [] => some st
  | (curP, curS1, curTh, curA), (B, M, P) :: rest =>
    match checkOne curP curS1 curTh curA B M P with
    | none => none
    | some st' => checkChunk st' rest

private lemma checkChunk_sound {curP curS1 curTh curA endP endS1 endTh endA : ℕ}
    {L : List (ℕ × ℕ × ℕ)}
    (hinv : 380 ≤ curP ∧ curP ≤ 75000 ∧ curS1 = refS1 curP ∧ curTh = refTh curP)
    (hchk : checkChunk (curP, curS1, curTh, curA) L = some (endP, endS1, endTh, endA)) :
    (380 ≤ endP ∧ endP ≤ 75000 ∧ endS1 = refS1 endP ∧ endTh = refTh endP) ∧
    ∀ n : ℕ, 1 ≤ n → (curA : ℝ) / 10000 ≤ Real.log (n : ℝ) → Real.log (n : ℝ) < (endA : ℝ) / 10000 →
      (σ 1 n : ℝ) < Real.exp Real.eulerMascheroniConstant * n * Real.log (Real.log n) := by
  induction L generalizing curP curS1 curTh curA with
  | nil =>
    simp only [checkChunk, Option.some.injEq, Prod.mk.injEq] at hchk
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hchk
    exact ⟨hinv, fun _ _ h1 h2 => by linarith⟩
  | cons hd rest ih =>
    rcases hd with ⟨B, M, P⟩
    simp only [checkChunk] at hchk
    cases h1 : checkOne curP curS1 curTh curA B M P with
    | none => rw [h1] at hchk; cases hchk
    | some st' =>
      rcases st' with ⟨midP, midS1, midTh, midA⟩
      rw [h1] at hchk
      obtain ⟨hmid_inv, hmidA, hmid_rob⟩ := checkOne_sound hinv h1
      subst hmidA
      obtain ⟨hend_inv, hrest_rob⟩ := ih hmid_inv hchk
      refine ⟨hend_inv, fun n hn1 hA hE => ?_⟩
      by_cases hlt : Real.log (n : ℝ) < (midA : ℝ) / 10000
      · exact hmid_rob n hn1 hA hlt
      · exact hrest_rob n hn1 (le_of_not_gt hlt) hE

private def chunkItems1 : List (ℕ × ℕ × ℕ) := [
    (125087, 33, 12), (134111, 36, 13), (144906, 40, 14),
    (158587, 44, 15), (175043, 48, 16), (192814, 52, 17),
    (211003, 59, 19), (229157, 72, 22), (248603, 76, 23),
    (269685, 88, 26), (294434, 97, 28), (323106, 110, 31),
    (352981, 124, 34), (386561, 138, 37), (423694, 156, 41),
    (463459, 166, 43), (505212, 185, 47), (550187, 215, 53),
    (600737, 240, 58), (655901, 255, 61), (716738, 297, 69),
    (782451, 318, 73), (850592, 350, 79), (921362, 404, 89),
    (996836, 449, 97), (1077286, 477, 102), (1159058, 505, 107),
    (1239153, 528, 111), (1322271, 638, 130), (1410471, 691, 139),
    (1504075, 745, 148), (1602884, 805, 158), (1706938, 866, 168),
    (1815087, 903, 174)
  ]

private theorem cert1 :
    checkChunk (380, 0, 0, 117835) chunkItems1 =
      some (380, 0, 0, 1815087) := by
  decide +kernel

private def chunkItems2 : List (ℕ × ℕ × ℕ) := [
    (1926400, 971, 185), (2042057, 1040, 196), (2159382, 1116, 208),
    (2281592, 1237, 227), (2408263, 1250, 229), (2536772, 1321, 240),
    (2667107, 1445, 259), (2800150, 1498, 267), (2934799, 1584, 280),
    (3069132, 1670, 293), (3206295, 1805, 313), (3344375, 1900, 327),
    (3486607, 1995, 341), (3633761, 2098, 356), (3785343, 2201, 371),
    (3941610, 2303, 386), (4102639, 2415, 402), (4269431, 2527, 418),
    (4442726, 2647, 435), (4621276, 2775, 453), (4803942, 2846, 463),
    (4989614, 3040, 490), (5178351, 3177, 509), (5370855, 3315, 528),
    (5570357, 3461, 548), (5777502, 3607, 568), (5990596, 3762, 589),
    (6209459, 3925, 611), (6431746, 4088, 633), (6657934, 4170, 644),
    (6886248, 4335, 666), (7116786, 4606, 702), (7352214, 4788, 726),
    (7593204, 4970, 750)
  ]

private theorem cert2 :
    checkChunk (380, 0, 0, 1815087) chunkItems2 =
      some (750, 105393118, 359727182535, 7593204) := by
  decide +kernel

private def chunkItems3 : List (ℕ × ℕ × ℕ) := [
    (7838186, 5161, 775), (8088201, 5345, 799), (8345315, 5545, 825),
    (8606894, 5746, 851), (8873205, 5956, 878), (9143211, 6166, 905),
    (9418550, 6386, 933), (9698092, 6605, 961), (9982716, 6826, 989),
    (10272647, 7056, 1018), (10566197, 7135, 1028), (10861525, 7366, 1057),
    (11158227, 7605, 1087), (11455184, 7837, 1116), (11752199, 8078, 1146),
    (12052135, 8320, 1176), (12356030, 8749, 1229), (12662991, 8805, 1236),
    (12972705, 9261, 1292), (13285857, 9310, 1298), (13598222, 9556, 1328),
    (13913324, 10041, 1387), (14236385, 10304, 1419), (14567460, 10577, 1452),
    (14904100, 10859, 1486), (15244695, 10901, 1491), (15588479, 11434, 1555),
    (15936252, 11467, 1559), (16286437, 11760, 1594), (16637196, 12045, 1628),
    (16987818, 12348, 1664), (17339629, 12643, 1699), (17693136, 12938, 1734),
    (18048334, 13243, 1770)
  ]

private theorem cert3 :
    checkChunk (750, 105393118, 359727182535, 7593204) chunkItems3 =
      some (1770, 225843698, 1368252140455, 18048334) := by
  decide +kernel

private def chunkItems4 : List (ℕ × ℕ × ℕ) := [
    (18405942, 13540, 1805), (18769082, 14154, 1877), (19136521, 14162, 1878),
    (19507791, 14796, 1952), (19885322, 15122, 1990), (20267617, 15131, 1991),
    (20654186, 15440, 2027), (21044509, 15777, 2066), (21438344, 16114, 2105),
    (21835022, 16443, 2143), (22234575, 17173, 2227), (22640454, 17530, 2268),
    (23051580, 17539, 2269), (23467636, 18256, 2351), (23888965, 18265, 2352),
    (24313898, 18589, 2389), (24740534, 18967, 2432), (25168937, 19346, 2475),
    (25600874, 20159, 2567), (26039703, 20548, 2611), (26486950, 20948, 2656),
    (26940950, 21357, 2702), (27401013, 21366, 2703), (27862987, 21704, 2741),
    (28325957, 22115, 2787), (28789300, 22526, 2833), (29252837, 22938, 2879),
    (29716954, 23360, 2926), (30182053, 23765, 2971), (30648916, 24197, 3019),
    (31117951, 24612, 3065), (31589845, 25598, 3174), (32068489, 25607, 3175),
    (32552605, 26478, 3271)
  ]

private theorem cert4 :
    checkChunk (1770, 225843698, 1368252140455, 18048334) chunkItems4 =
      some (3271, 303001135, 2837171605409, 32552605) := by
  decide +kernel

private def chunkItems5 : List (ℕ × ℕ × ℕ) := [
    (33044235, 26924, 3320), (33542840, 26933, 3321), (34045768, 27243, 3355),
    (34553973, 28321, 3473), (35069496, 28330, 3474), (35589790, 28633, 3507),
    (36115928, 29109, 3559), (36646000, 29596, 3612), (37179258, 30084, 3665),
    (37715612, 30572, 3718), (38254629, 31070, 3772), (38796528, 31569, 3826),
    (39341457, 32069, 3880), (39889019, 32570, 3934), (40438217, 33081, 3989),
    (40989925, 33592, 4044), (41544048, 34104, 4099), (42100446, 34626, 4155),
    (42659756, 35149, 4211), (43221866, 35664, 4266), (43784760, 36198, 4323),
    (44349977, 36723, 4379), (44918732, 37249, 4435), (45491377, 37785, 4492),
    (46067538, 38331, 4550), (46647264, 38868, 4607), (47231052, 39416, 4665),
    (47817799, 39974, 4724), (48408079, 40523, 4782), (49001419, 41082, 4841),
    (49600575, 41651, 4901), (50206009, 42222, 4961), (50815242, 42793, 5021),
    (51427285, 43374, 5082)
  ]

private theorem cert5 :
    checkChunk (3271, 303001135, 2837171605409, 32552605) chunkItems5 =
      some (5082, 355920563, 4644104034759, 51427285) := by
  decide +kernel

private def chunkItems6 : List (ℕ × ℕ × ℕ) := [
    (52041666, 43956, 5143), (52659734, 44548, 5205), (53282207, 45131, 5266),
    (53909994, 45735, 5329), (54544698, 46329, 5391), (55185712, 46943, 5455),
    (55831572, 47558, 5519), (56480577, 48184, 5584), (57134727, 48810, 5649),
    (57792209, 49437, 5714), (58452785, 50074, 5780), (59116784, 50712, 5846),
    (59780757, 51341, 5911), (60446045, 52000, 5979), (61115744, 52641, 6045),
    (61789434, 53291, 6112), (62466668, 53943, 6179), (63147576, 54605, 6247),
    (63831126, 55267, 6315), (64514919, 55931, 6383), (65198369, 56595, 6451),
    (65883231, 57270, 6520), (66571041, 57945, 6589), (67261887, 58621, 6658),
    (67955535, 59298, 6727), (68652082, 59975, 6796), (69351178, 60663, 6866),
    (70051787, 61352, 6936), (70753672, 62032, 7005), (71455155, 62732, 7076),
    (72157916, 63423, 7146), (72863468, 64114, 7216), (73570907, 64816, 7287),
    (74281621, 65519, 7358)
  ]

private theorem cert6 :
    checkChunk (5082, 355920563, 4644104034759, 51427285) chunkItems6 =
      some (7358, 397912229, 6896115988930, 74281621) := by
  decide +kernel

private def chunkItems7 : List (ℕ × ℕ × ℕ) := [
    (74997490, 66223, 7429), (75720371, 66927, 7500), (76448431, 67652, 7573),
    (77178932, 68367, 7645), (77911891, 69093, 7718), (78646624, 69830, 7792),
    (79384959, 70557, 7865), (80126605, 71296, 7939), (80871821, 72034, 8013),
    (81622720, 72784, 8088), (82378675, 73534, 8163), (83140476, 74285, 8238),
    (83907099, 75057, 8315), (84678720, 75819, 8391), (85456125, 76592, 8468),
    (86240945, 77376, 8546), (87033801, 78170, 8625), (87833820, 78966, 8704),
    (88638318, 79772, 8784), (89446810, 80579, 8864), (90259118, 81396, 8945),
    (91075775, 82215, 9026), (91896468, 83044, 9108), (92722077, 83874, 9190),
    (93551567, 84715, 9273), (94384688, 85556, 9356), (95220912, 86399, 9439),
    (96057649, 87252, 9523), (96895662, 88095, 9606), (97735645, 88950, 9690),
    (98577531, 89806, 9774), (99420298, 90651, 9857), (100262796, 91518, 9942),
    (101105980, 92386, 10027)
  ]

private theorem cert7 :
    checkChunk (7358, 397912229, 6896115988930, 74281621) chunkItems7 =
      some (10027, 432002135, 9561576027534, 101105980) := by
  decide +kernel

private def chunkItems8 : List (ℕ × ℕ × ℕ) := [
    (101951790, 93244, 10111), (102798580, 94103, 10195), (103646396, 94963, 10279),
    (104493930, 95834, 10364), (105341830, 96715, 10450), (106190027, 97577, 10534),
    (107039971, 98460, 10620), (107891237, 99323, 10704), (108743718, 100207, 10790),
    (109598763, 101082, 10875), (110456001, 101957, 10960), (111316319, 102843, 11046),
    (112180204, 103730, 11132), (113047304, 104628, 11219), (113918516, 105517, 11305),
    (114793488, 106416, 11392), (115673091, 107326, 11480), (116556993, 108237, 11568),
    (117446760, 109149, 11656), (118343797, 110072, 11745), (119248857, 111005, 11835),
    (120160925, 111940, 11925), (121078424, 112896, 12017), (122001854, 113842, 12108),
    (122930789, 114810, 12201), (123865433, 115778, 12294), (124805678, 116747, 12387),
    (125751435, 117728, 12481), (126701143, 118719, 12576), (127653355, 119711, 12671),
    (128607859, 120704, 12766), (129565210, 121697, 12861), (130526182, 122702, 12957),
    (131489029, 123708, 13053)
  ]

private theorem cert8 :
    checkChunk (10027, 432002135, 9561576027534, 101105980) chunkItems8 =
      some (13053, 460201333, 12591686079771, 131489029) := by
  decide +kernel

private def chunkItems9 : List (ℕ × ℕ × ℕ) := [
    (132454097, 124714, 13149), (133420756, 125731, 13246), (134389352, 126749, 13343),
    (135360571, 127757, 13439), (136334544, 128787, 13537), (137312666, 129807, 13634),
    (138294788, 130839, 13732), (139279201, 131871, 13830), (140265994, 132903, 13928),
    (141255078, 133947, 14027), (142247238, 134992, 14126), (143244150, 136037, 14225),
    (144247414, 137094, 14325), (145257911, 138151, 14425), (146274906, 139220, 14526),
    (147298291, 140300, 14628), (148327755, 141381, 14730), (149361534, 142472, 14833),
    (150398801, 143576, 14937), (151439520, 144669, 15040), (152485047, 145774, 15144),
    (153534939, 146890, 15249), (154587864, 148007, 15354), (155642292, 149124, 15459),
    (156698336, 150253, 15565), (157756309, 151372, 15670), (158815123, 152491, 15775),
    (159873944, 153633, 15882), (160932666, 154754, 15987), (161992102, 155886, 16093),
    (163051353, 157030, 16200), (164111108, 158164, 16306), (165172894, 159298, 16412),
    (166236540, 160434, 16518)
  ]

private theorem cert9 :
    checkChunk (13053, 460201333, 12591686079771, 131489029) chunkItems9 =
      some (16518, 484443714, 16018747203193, 166236540) := by
  decide +kernel

private def chunkItems10 : List (ℕ × ℕ × ℕ) := [
    (167302949, 161569, 16624), (168371936, 162717, 16731), (169444442, 163865, 16838),
    (170521419, 165013, 16945), (171602227, 166173, 17053), (172686439, 167334, 17161),
    (173774349, 168495, 17269), (174867187, 169668, 17378), (175963450, 170842, 17487),
    (177061946, 172027, 17597), (178162754, 173212, 17707), (179266660, 174399, 17817),
    (180374461, 175586, 17927), (181485102, 176784, 18038), (182598109, 177983, 18149),
    (183712746, 179183, 18260), (184827927, 180384, 18371), (185943274, 181585, 18482),
    (187058457, 182808, 18595), (188175483, 184011, 18706), (189295158, 185225, 18818),
    (190419593, 186440, 18930), (191550282, 187655, 19042), (192688045, 188893, 19156),
    (193833444, 190120, 19269), (194987023, 191370, 19384), (196147331, 192621, 19499),
    (197311939, 193883, 19615), (198482609, 195157, 19732), (199659280, 196431, 19849),
    (200842065, 197707, 19966), (202029863, 199004, 20085), (203221484, 200292, 20203),
    (204417305, 201602, 20323)
  ]

private theorem cert10 :
    checkChunk (16518, 484443714, 16018747203193, 166236540) chunkItems10 =
      some (20323, 505264194, 19769622291570, 204417305) := by
  decide +kernel

private def chunkItems11 : List (ℕ × ℕ × ℕ) := [
    (205616850, 202901, 20442), (206820393, 204213, 20562), (208029003, 205536, 20683),
    (209243059, 206849, 20803), (210463052, 208184, 20925), (211688494, 209520, 21047),
    (212919113, 210857, 21169), (214153984, 212205, 21292), (215394120, 213566, 21416),
    (216639454, 214926, 21540), (217888070, 216288, 21664), (219139971, 217661, 21789),
    (220394605, 219035, 21914), (221652736, 220421, 22040), (222912694, 221807, 22166),
    (224174222, 223184, 22291), (225437587, 224583, 22418), (226703715, 225971, 22544),
    (227973012, 227371, 22671), (229244489, 228772, 22798), (230518158, 230174, 22925),
    (231794629, 231577, 23052), (233071735, 232980, 23179), (234350030, 234406, 23308),
    (235629808, 235821, 23436), (236913371, 237226, 23563), (238199271, 238655, 23692),
    (239486978, 240072, 23820), (240775115, 241502, 23949), (242063260, 242921, 24077),
    (243349054, 244352, 24206), (244633181, 245772, 24334), (245917279, 247215, 24464),
    (247201663, 248637, 24592)
  ]

private theorem cert11 :
    checkChunk (20323, 505264194, 19769622291570, 204417305) chunkItems11 =
      some (24592, 524528132, 24087009209979, 247201663) := by
  decide +kernel

private def chunkItems12 : List (ℕ × ℕ × ℕ) := [
    (248488040, 250071, 24721), (249777553, 251494, 24849), (251070528, 252929, 24978),
    (252367230, 254375, 25108), (253667875, 255812, 25237), (254972449, 257260, 25367),
    (256280666, 258719, 25498), (257593711, 260180, 25629), (258910634, 261641, 25760),
    (260231496, 263114, 25892), (261556109, 264588, 26024), (262884538, 266062, 26156),
    (264216532, 267548, 26289), (265551666, 269035, 26422), (266889663, 270534, 26556),
    (268231786, 272022, 26689), (269576257, 273533, 26824), (270922720, 275023, 26957),
    (272270734, 276547, 27093), (273620563, 278060, 27228), (274973548, 279574, 27363),
    (276331037, 281089, 27498), (277693539, 282615, 27634), (279062046, 284142, 27770),
    (280434088, 285681, 27907), (281809403, 287221, 28044), (283187723, 288762, 28181),
    (284570253, 290314, 28319), (285957931, 291878, 28458), (287350659, 293432, 28596),
    (288745546, 294998, 28735), (290141850, 296564, 28874), (291539748, 298153, 29015),
    (292939884, 299721, 29154)
  ]

private theorem cert12 :
    checkChunk (24592, 524528132, 24087009209979, 247201663) chunkItems12 =
      some (29154, 541076171, 28615163925261, 292939884) := by
  decide +kernel

private def chunkItems13 : List (ℕ × ℕ × ℕ) := [
    (294341835, 301301, 29294), (295745490, 302892, 29435), (297150789, 304473, 29575),
    (298558253, 306066, 29716), (299969152, 307648, 29856), (301384105, 309242, 29997),
    (302804442, 310849, 30139), (304229117, 312456, 30281), (305658444, 314063, 30423),
    (307093148, 315683, 30566), (308533839, 317314, 30710), (309980628, 318946, 30854),
    (311432660, 320591, 30999), (312890552, 322235, 31144), (314352771, 323892, 31290),
    (315818229, 325550, 31436), (317288673, 327208, 31582), (318764234, 328879, 31729),
    (320245202, 330561, 31877), (321733627, 332244, 32025), (323229292, 333939, 32174),
    (324731880, 335635, 32323), (326239683, 337354, 32474), (327751705, 339063, 32624),
    (329267772, 340795, 32776), (330788050, 342516, 32927), (332312060, 344250, 33079),
    (333839078, 345995, 33232), (335369874, 347730, 33384), (336903956, 349477, 33537),
    (338439467, 351236, 33691), (339975755, 352985, 33844), (341512258, 354734, 33997),
    (343050761, 356506, 34152)
  ]

private theorem cert13 :
    checkChunk (29154, 541076171, 28615163925261, 292939884) chunkItems13 =
      some (34152, 556258719, 33589149399504, 343050761) := by
  decide +kernel

private def chunkItems14 : List (ℕ × ℕ × ℕ) := [
    (344591877, 358257, 34305), (346134415, 360031, 34460), (347678033, 361782, 34613),
    (349222193, 363546, 34767), (350766920, 365323, 34922), (352313360, 367099, 35077),
    (353860954, 368877, 35232), (355410308, 370655, 35387), (356961317, 372422, 35541),
    (358513855, 374213, 35697), (360070486, 375993, 35852), (361630869, 377786, 36008),
    (363194191, 379579, 36164), (364761201, 381372, 36320), (366332383, 383178, 36477),
    (367907550, 384985, 36634), (369485920, 386792, 36791), (371065928, 388600, 36948),
    (372646729, 390432, 37107), (374229203, 392241, 37264), (375813662, 394062, 37422),
    (377399808, 395907, 37582), (378985780, 397730, 37740), (380573355, 399565, 37899),
    (382163150, 401401, 38058), (383756463, 403237, 38217), (385352842, 405074, 38376),
    (386953013, 406923, 38536), (388558181, 408773, 38696), (390166665, 410623, 38856),
    (391778472, 412486, 39017), (393393639, 414350, 39178), (395011110, 416225, 39340),
    (396630589, 418101, 39502)
  ]

private theorem cert14 :
    checkChunk (34152, 556258719, 33589149399504, 343050761) chunkItems14 =
      some (39502, 570030453, 38908535383159, 396630589) := by
  decide +kernel

private def chunkItems15 : List (ℕ × ℕ × ℕ) := [
    (398252694, 419967, 39663), (399878032, 421856, 39826), (401505528, 423734, 39988),
    (403135562, 425625, 40151), (404767783, 427516, 40314), (406404360, 429408, 40477),
    (408045279, 431312, 40641), (409691778, 433217, 40805), (411342991, 435122, 40969),
    (412999210, 437052, 41135), (414659150, 438958, 41299), (416322951, 440901, 41466),
    (417990899, 442844, 41633), (419661854, 444787, 41800), (421336072, 446732, 41967),
    (423011778, 448677, 42134), (424688852, 450622, 42301), (426366282, 452569, 42468),
    (428042411, 454527, 42636), (429716922, 456487, 42804), (431389091, 458447, 42972),
    (433058800, 460384, 43138), (434727336, 462333, 43305), (436396172, 464295, 43473),
    (438066272, 466234, 43639), (439737297, 468198, 43807), (441410407, 470150, 43974),
    (443084729, 472114, 44142), (444759334, 474056, 44308), (446435147, 476022, 44476),
    (448112564, 477988, 44644), (449790816, 479943, 44811), (451469731, 481923, 44980),
    (453149794, 483868, 45146)
  ]

private theorem cert15 :
    checkChunk (39502, 570030453, 38908535383159, 396630589) chunkItems15 =
      some (45146, 582621785, 44575496879942, 453149794) := by
  decide +kernel

private def chunkItems16 : List (ℕ × ℕ × ℕ) := [
    (454831753, 485836, 45314), (456515456, 487829, 45484), (458201561, 489800, 45652),
    (459890286, 491782, 45821), (461581792, 493765, 45990), (463277043, 495737, 46158),
    (464975971, 497733, 46328), (466679122, 499730, 46498), (468386342, 501727, 46668),
    (470097040, 503737, 46839), (471811431, 505747, 47010), (473531099, 507770, 47182),
    (475256359, 509793, 47354), (476986885, 511817, 47526), (478722125, 513854, 47699),
    (480461384, 515902, 47873), (482204651, 517952, 48047), (483952700, 520002, 48221),
    (485706351, 522064, 48396), (487465464, 524127, 48571), (489229804, 526203, 48747),
    (490998784, 528279, 48923), (492772774, 530368, 49100), (494550987, 532469, 49278),
    (496333367, 534570, 49456), (498119404, 536673, 49634), (499909236, 538775, 49812),
    (501702425, 540879, 49990), (503498250, 543007, 50170), (505296395, 545124, 50349),
    (507096991, 547265, 50530), (508900430, 549382, 50709), (510708261, 551525, 50890),
    (512520639, 553668, 51071)
  ]

private theorem cert16 :
    checkChunk (45146, 582621785, 44575496879942, 453149794) chunkItems16 =
      some (51071, 593896492, 50418880060600, 512520639) := by
  decide +kernel

private def chunkItems17 : List (ℕ × ℕ × ℕ) := [
    (514338272, 555823, 51253), (516160864, 557967, 51434), (517986684, 560136, 51617),
    (519815115, 562281, 51798), (521645914, 564451, 51981), (523479018, 566633, 52165),
    (525314383, 568804, 52348), (527153163, 570976, 52531), (528995587, 573172, 52716),
    (530841726, 575357, 52900), (532691538, 577555, 53085), (534544246, 579741, 53269),
    (536399800, 581939, 53454), (538259069, 584151, 53640), (540121522, 586363, 53826),
    (541986966, 588587, 54013), (543855746, 590800, 54199), (545729193, 593026, 54386),
    (547606214, 595252, 54573), (549485645, 597491, 54761), (551368308, 599731, 54949),
    (553254546, 601971, 55137), (555144709, 604224, 55326), (557039141, 606477, 55515),
    (558938727, 608731, 55704), (560842286, 610998, 55894), (562748890, 613265, 56084),
    (564658588, 615533, 56274), (566572177, 617825, 56466), (568488401, 620106, 56657),
    (570406807, 622400, 56849), (572326245, 624682, 57040), (574245939, 626989, 57233),
    (576165108, 629273, 57424)
  ]

private theorem cert17 :
    checkChunk (51071, 593896492, 50418880060600, 512520639) chunkItems17 =
      some (57424, 604834758, 56883380874824, 576165108) := by
  decide +kernel

private def chunkItems18 : List (ℕ × ℕ × ℕ) := [
    (578084636, 631581, 57617), (580004683, 633878, 57809), (581924383, 636164, 58000),
    (583843783, 638474, 58193), (585762003, 640761, 58384), (587678837, 643061, 58576),
    (589594897, 645361, 58768), (591511291, 647661, 58960), (593427242, 649963, 59152),
    (595341773, 652253, 59343), (597254254, 654543, 59534), (599164374, 656835, 59725),
    (601072001, 659126, 59916), (602978682, 661431, 60108), (604883981, 663700, 60297),
    (606788498, 665994, 60488), (608693250, 668288, 60679), (610597604, 670571, 60869),
    (612501458, 672854, 61059), (614405987, 675162, 61251), (616312306, 677447, 61441),
    (618220112, 679744, 61632), (620128254, 682030, 61822), (622037940, 684316, 62012),
    (623948685, 686615, 62203), (625860594, 688915, 62394), (627774801, 691227, 62586),
    (629691154, 693540, 62778), (631610334, 695853, 62970), (633532402, 698167, 63162),
    (635458574, 700482, 63354), (637387746, 702797, 63546), (639318612, 705112, 63738),
    (641249583, 707453, 63932)
  ]

private theorem cert18 :
    checkChunk (57424, 604834758, 56883380874824, 576165108) chunkItems18 =
      some (63932, 614533540, 63359064279591, 641249583) := by
  decide +kernel

private def chunkItems19 : List (ℕ × ℕ × ℕ) := [
    (643181572, 709782, 64125), (645115347, 712111, 64318), (647051916, 714454, 64512),
    (648992094, 716796, 64706), (650936366, 719140, 64900), (652885012, 721484, 65094),
    (654837252, 723840, 65289), (656793306, 726197, 65484), (658752737, 728567, 65680),
    (660714191, 730926, 65875), (662677815, 733297, 66071), (664643754, 735680, 66268),
    (666613658, 738065, 66465), (668587254, 740449, 66662), (670564931, 742835, 66859),
    (672546490, 745233, 67057), (674531384, 747632, 67255), (676519427, 750043, 67454),
    (678509485, 752443, 67652), (680501581, 754856, 67851), (682495077, 757269, 68050),
    (684490277, 759695, 68250), (686488584, 762121, 68450), (688490318, 764536, 68649),
    (690495587, 766964, 68849), (692504439, 769404, 69050), (694517446, 771833, 69250),
    (696534832, 774275, 69451), (698556814, 776741, 69654), (700585268, 779196, 69856),
    (702620354, 781663, 70059), (704661493, 784144, 70263), (706708076, 786625, 70467),
    (708759874, 789106, 70671)
  ]

private theorem cert19 :
    checkChunk (63932, 614533540, 63359064279591, 641249583) chunkItems19 =
      some (70671, 623333304, 69940356489785, 708759874) := by
  decide +kernel

private def chunkItems20 : List (ℕ × ℕ × ℕ) := [
    (710817571, 791601, 70876), (712880265, 794108, 71082), (714947997, 796627, 71289),
    (717019225, 799123, 71494), (719093506, 801644, 71701), (721171174, 804190, 71910),
    (723251287, 806713, 72117), (725333336, 809248, 72325), (727417737, 811783, 72533),
    (729504949, 814332, 72742), (731594874, 816881, 72951), (733686467, 819430, 73160),
    (735781423, 821980, 73369), (737880163, 824531, 73578), (739981980, 827095, 73788),
    (742087378, 829671, 73999), (744196696, 832224, 74208), (746309206, 834814, 74420)
  ]

private theorem cert20 :
    checkChunk (70671, 623333304, 69940356489785, 708759874) chunkItems20 =
      some (74420, 628022334, 73745533216035, 746309206) := by
  decide +kernel


private theorem start_log_cert : (117835 : ℚ) / 10000 ≤ 17 * ((log2Lo : ℚ) / S) := by decide +kernel

private theorem h2_proved : OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R3.H2 := by
  intro n hn131 hlog74500
  have hn1 : 1 ≤ n := by omega
  have hlog_ge : (117835 : ℝ) / 10000 ≤ Real.log (n : ℝ) := by
    have h1 : (117835 : ℝ) / 10000 ≤ 17 * ((log2Lo : ℝ) / S) := by
      have := (Rat.cast_le (K := ℝ)).mpr start_log_cert
      push_cast at this; exact this
    have h2 : 17 * ((log2Lo : ℝ) / S) ≤ 17 * Real.log 2 :=
      mul_le_mul_of_nonneg_left log2Lo_le (by norm_num)
    have h3 : 17 * Real.log 2 = Real.log ((131072 : ℕ) : ℝ) := by
      have : ((131072 : ℕ) : ℝ) = (2 : ℝ) ^ (17 : ℕ) := by norm_num
      rw [this, Real.log_pow]; norm_num
    have h4 : Real.log ((131072 : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn131)
    linarith
  have h0 : 380 ≤ 380 ∧ 380 ≤ 75000 ∧ (0 : ℕ) = refS1 380 ∧ (0 : ℕ) = refTh 380 :=
    ⟨le_rfl, by decide, by simp [refS1], by simp [refTh]⟩
  have h1 := checkChunk_sound h0 cert1
  have h2 := checkChunk_sound h1.1 cert2
  have h3 := checkChunk_sound h2.1 cert3
  have h4 := checkChunk_sound h3.1 cert4
  have h5 := checkChunk_sound h4.1 cert5
  have h6 := checkChunk_sound h5.1 cert6
  have h7 := checkChunk_sound h6.1 cert7
  have h8 := checkChunk_sound h7.1 cert8
  have h9 := checkChunk_sound h8.1 cert9
  have h10 := checkChunk_sound h9.1 cert10
  have h11 := checkChunk_sound h10.1 cert11
  have h12 := checkChunk_sound h11.1 cert12
  have h13 := checkChunk_sound h12.1 cert13
  have h14 := checkChunk_sound h13.1 cert14
  have h15 := checkChunk_sound h14.1 cert15
  have h16 := checkChunk_sound h15.1 cert16
  have h17 := checkChunk_sound h16.1 cert17
  have h18 := checkChunk_sound h17.1 cert18
  have h19 := checkChunk_sound h18.1 cert19
  have h20 := checkChunk_sound h19.1 cert20
  by_cases hc1 : Real.log (n : ℝ) < (1815087 : ℝ) / 10000
  · exact h1.2 n hn1 (by linarith) hc1
  by_cases hc2 : Real.log (n : ℝ) < (7593204 : ℝ) / 10000
  · exact h2.2 n hn1 (by linarith) hc2
  by_cases hc3 : Real.log (n : ℝ) < (18048334 : ℝ) / 10000
  · exact h3.2 n hn1 (by linarith) hc3
  by_cases hc4 : Real.log (n : ℝ) < (32552605 : ℝ) / 10000
  · exact h4.2 n hn1 (by linarith) hc4
  by_cases hc5 : Real.log (n : ℝ) < (51427285 : ℝ) / 10000
  · exact h5.2 n hn1 (by linarith) hc5
  by_cases hc6 : Real.log (n : ℝ) < (74281621 : ℝ) / 10000
  · exact h6.2 n hn1 (by linarith) hc6
  by_cases hc7 : Real.log (n : ℝ) < (101105980 : ℝ) / 10000
  · exact h7.2 n hn1 (by linarith) hc7
  by_cases hc8 : Real.log (n : ℝ) < (131489029 : ℝ) / 10000
  · exact h8.2 n hn1 (by linarith) hc8
  by_cases hc9 : Real.log (n : ℝ) < (166236540 : ℝ) / 10000
  · exact h9.2 n hn1 (by linarith) hc9
  by_cases hc10 : Real.log (n : ℝ) < (204417305 : ℝ) / 10000
  · exact h10.2 n hn1 (by linarith) hc10
  by_cases hc11 : Real.log (n : ℝ) < (247201663 : ℝ) / 10000
  · exact h11.2 n hn1 (by linarith) hc11
  by_cases hc12 : Real.log (n : ℝ) < (292939884 : ℝ) / 10000
  · exact h12.2 n hn1 (by linarith) hc12
  by_cases hc13 : Real.log (n : ℝ) < (343050761 : ℝ) / 10000
  · exact h13.2 n hn1 (by linarith) hc13
  by_cases hc14 : Real.log (n : ℝ) < (396630589 : ℝ) / 10000
  · exact h14.2 n hn1 (by linarith) hc14
  by_cases hc15 : Real.log (n : ℝ) < (453149794 : ℝ) / 10000
  · exact h15.2 n hn1 (by linarith) hc15
  by_cases hc16 : Real.log (n : ℝ) < (512520639 : ℝ) / 10000
  · exact h16.2 n hn1 (by linarith) hc16
  by_cases hc17 : Real.log (n : ℝ) < (576165108 : ℝ) / 10000
  · exact h17.2 n hn1 (by linarith) hc17
  by_cases hc18 : Real.log (n : ℝ) < (641249583 : ℝ) / 10000
  · exact h18.2 n hn1 (by linarith) hc18
  by_cases hc19 : Real.log (n : ℝ) < (708759874 : ℝ) / 10000
  · exact h19.2 n hn1 (by linarith) hc19
  exact h20.2 n hn1 (by linarith) (by linarith)

end OMA.RobinIntermediate

theorem OMA.solution : OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R3.H2 :=
  OMA.RobinIntermediate.h2_proved
