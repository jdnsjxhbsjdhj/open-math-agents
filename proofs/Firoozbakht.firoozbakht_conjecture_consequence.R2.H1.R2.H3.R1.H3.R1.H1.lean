import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Nonvanishing of `riemannZeta` on `[1/2, 1) x (0, 14)`.

We combine:
1. Order-4 Euler-Maclaurin continuation and explicit remainder bound for `riemannZeta`
   on the open quarter plane `QP = {z | 0 < z.re ∧ 0 < z.im}` (adapted from `mo-347741.lean`).
2. Fixed-point integer interval arithmetic (`D = 2^20 = 1048576`) with kernel-checked soundness
   for `+`, `-`, `*`, positive inversion, `exp` on nonpositive reals, `cos`/`sin` via `π/2`
   reduction and degree 8/9 Taylor polynomials, and `n^(-s)`.
3. Certified `log m` enclosures for `m = 2..7` deduced from the certified `exp` evaluator.
4. Eleven balanced binary-space-partition trees covering `[1/2, 1] x [0, 14]`, each verified
   independently by `decide +kernel`.
-/

namespace OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H1

open Complex Real Set Finset MeasureTheory intervalIntegral

/- Part 1: Order-4 Euler-Maclaurin representation and error bound on the quarter plane -/

private noncomputable def kq (a t : ℝ) : ℝ := (t - a) ^ 2 * (a + 1 - t) ^ 2 / 24
private noncomputable def kq1 (a t : ℝ) : ℝ := (t - a) * (a + 1 - t) * (2 * a + 1 - 2 * t) / 12
private noncomputable def kq2 (a t : ℝ) : ℝ := (1 - 6 * (t - a) + 6 * (t - a) ^ 2) / 12
private noncomputable def kq3 (a t : ℝ) : ℝ := (t - a) - 1 / 2

private lemma hasDerivAt_kq (a t : ℝ) : HasDerivAt (kq a) (kq1 a t) t := by
  have h1 : HasDerivAt (fun x : ℝ => x - a) 1 t := (hasDerivAt_id' t).sub_const a
  have h2 : HasDerivAt (fun x : ℝ => a + 1 - x) (-1) t := (hasDerivAt_id' t).const_sub (a + 1)
  have h := ((h1.fun_pow 2).fun_mul (h2.fun_pow 2)).div_const 24
  unfold kq kq1
  convert h using 1 <;> first | rfl | (push_cast; ring)

private lemma hasDerivAt_kq1 (a t : ℝ) : HasDerivAt (kq1 a) (kq2 a t) t := by
  have h1 : HasDerivAt (fun x : ℝ => x - a) 1 t := (hasDerivAt_id' t).sub_const a
  have h2 : HasDerivAt (fun x : ℝ => a + 1 - x) (-1) t := (hasDerivAt_id' t).const_sub (a + 1)
  have h3 : HasDerivAt (fun x : ℝ => 2 * a + 1 - 2 * x) (-(2 * 1)) t :=
    ((hasDerivAt_id' t).const_mul 2).const_sub (2 * a + 1)
  have h := ((h1.fun_mul h2).fun_mul h3).div_const 12
  unfold kq1 kq2
  convert h using 1 <;> first | rfl | ring

private lemma hasDerivAt_kq2 (a t : ℝ) : HasDerivAt (kq2 a) (kq3 a t) t := by
  have h1 : HasDerivAt (fun x : ℝ => x - a) 1 t := (hasDerivAt_id' t).sub_const a
  have h := (((h1.const_mul 6).const_sub 1).fun_add ((h1.fun_pow 2).const_mul 6)).div_const 12
  unfold kq2 kq3
  convert h using 1 <;> first | rfl | (push_cast; ring)

private lemma hasDerivAt_kq3 (a t : ℝ) : HasDerivAt (kq3 a) 1 t :=
  ((hasDerivAt_id' t).sub_const a).sub_const (1 / 2 : ℝ)

private lemma kq_nonneg (a t : ℝ) : 0 ≤ kq a t := by unfold kq; positivity

private lemma integral_kq (a : ℝ) : ∫ t in a..a + 1, kq a t = 1 / 720 := by
  have hQ : ∀ t ∈ Set.uIcc a (a + 1), HasDerivAt
      (fun t => ((t - a) ^ 3 / 3 - (t - a) ^ 4 / 2 + (t - a) ^ 5 / 5) / 24) (kq a t) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => x - a) 1 t := (hasDerivAt_id' t).sub_const a
    have h := ((((h1.fun_pow 3).div_const 3).sub ((h1.fun_pow 4).div_const 2)).add
      ((h1.fun_pow 5).div_const 5)).div_const 24
    convert h using 1 <;> first | rfl | (dsimp [kq]; ring)
  rw [integral_eq_sub_of_hasDerivAt hQ
    ((continuous_iff_continuousAt.mpr fun t => (hasDerivAt_kq a t).continuousAt).intervalIntegrable _ _)]
  norm_num

private theorem corrected_trapezoid {g g1 g2 g3 g4 : ℝ → ℂ} {a M : ℝ}
    (h0 : ∀ t ∈ Set.uIcc a (a + 1), HasDerivAt g (g1 t) t)
    (h1 : ∀ t ∈ Set.uIcc a (a + 1), HasDerivAt g1 (g2 t) t)
    (h2 : ∀ t ∈ Set.uIcc a (a + 1), HasDerivAt g2 (g3 t) t)
    (h3 : ∀ t ∈ Set.uIcc a (a + 1), HasDerivAt g3 (g4 t) t)
    (hc : ContinuousOn g4 (Set.uIcc a (a + 1)))
    (hM : ∀ t ∈ Set.Icc a (a + 1), ‖g4 t‖ ≤ M) :
    ‖(∫ t in a..a + 1, g t) - ((g a + g (a + 1)) / 2 - (g1 (a + 1) - g1 a) / 12)‖
      ≤ M / 720 := by
  have hab : a ≤ a + 1 := by linarith
  have hcg : ContinuousOn g (Set.uIcc a (a + 1)) := fun t ht =>
    (h0 t ht).continuousAt.continuousWithinAt
  have hck : Continuous fun t => ((kq a t : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp
      (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_kq a t).continuousAt)
  have hF : ∀ t ∈ Set.uIcc a (a + 1), HasDerivAt
      (fun t => ((kq a t : ℝ) : ℂ) * g3 t - ((kq1 a t : ℝ) : ℂ) * g2 t
        + ((kq2 a t : ℝ) : ℂ) * g1 t - ((kq3 a t : ℝ) : ℂ) * g t)
      (((kq a t : ℝ) : ℂ) * g4 t - g t) t := by
    intro t ht
    have e0 := (hasDerivAt_kq a t).ofReal_comp.mul (h3 t ht)
    have e1 := (hasDerivAt_kq1 a t).ofReal_comp.mul (h2 t ht)
    have e2 := (hasDerivAt_kq2 a t).ofReal_comp.mul (h1 t ht)
    have e3 := (hasDerivAt_kq3 a t).ofReal_comp.mul (h0 t ht)
    convert ((e0.sub e1).add e2).sub e3 using 1 <;> first | rfl | (push_cast; ring)
  have hint : IntervalIntegrable (fun t => ((kq a t : ℝ) : ℂ) * g4 t - g t) volume a (a + 1) :=
    ((hck.continuousOn.mul hc).sub hcg).intervalIntegrable
  have hftc := integral_eq_sub_of_hasDerivAt hF hint
  have hkg : IntervalIntegrable (fun t => ((kq a t : ℝ) : ℂ) * g4 t) volume a (a + 1) :=
    (hck.continuousOn.mul hc).intervalIntegrable
  rw [integral_sub hkg hcg.intervalIntegrable] at hftc
  have hend : ((kq a (a + 1) : ℝ) : ℂ) = 0 ∧ ((kq1 a (a + 1) : ℝ) : ℂ) = 0
      ∧ ((kq2 a (a + 1) : ℝ) : ℂ) = 1 / 12 ∧ ((kq3 a (a + 1) : ℝ) : ℂ) = 1 / 2
      ∧ ((kq a a : ℝ) : ℂ) = 0 ∧ ((kq1 a a : ℝ) : ℂ) = 0
      ∧ ((kq2 a a : ℝ) : ℂ) = 1 / 12 ∧ ((kq3 a a : ℝ) : ℂ) = -1 / 2 := by
    simp only [kq, kq1, kq2, kq3]; push_cast; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := hend
  simp only [e1, e2, e3, e4, e5, e6, e7, e8] at hftc
  have hkey : (∫ t in a..a + 1, g t) - ((g a + g (a + 1)) / 2 - (g1 (a + 1) - g1 a) / 12)
      = ∫ t in a..a + 1, ((kq a t : ℝ) : ℂ) * g4 t := by
    linear_combination (-1 : ℂ) * hftc
  rw [hkey]
  calc ‖∫ t in a..a + 1, ((kq a t : ℝ) : ℂ) * g4 t‖
      ≤ ∫ t in a..a + 1, ‖((kq a t : ℝ) : ℂ) * g4 t‖ :=
        intervalIntegral.norm_integral_le_integral_norm hab
    _ ≤ ∫ t in a..a + 1, kq a t * M := by
        refine intervalIntegral.integral_mono_on hab hkg.norm ?_ fun t ht => ?_
        · exact ((continuous_iff_continuousAt.mpr fun t =>
            (hasDerivAt_kq a t).continuousAt).mul continuous_const).intervalIntegrable _ _
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (kq_nonneg a t)]
          exact mul_le_mul_of_nonneg_left (hM t ht) (kq_nonneg a t)
    _ = M / 720 := by
        rw [intervalIntegral.integral_mul_const, integral_kq]
        ring

private noncomputable def eBlock (s : ℂ) (x : ℝ) : ℂ :=
  (((x + 1 : ℝ) : ℂ) ^ (1 - s) - ((x : ℝ) : ℂ) ^ (1 - s)) / (1 - s)
    - (((x : ℝ) : ℂ) ^ (-s) + ((x + 1 : ℝ) : ℂ) ^ (-s)) / 2
    - s / 12 * (((x + 1 : ℝ) : ℂ) ^ (-s - 1) - ((x : ℝ) : ℂ) ^ (-s - 1))

private noncomputable def P4 (s : ℂ) : ℂ := s * (s + 1) * (s + 2) * (s + 3)

private lemma ne_zero_of_re_neg {r : ℂ} (h : r.re < 0) : r ≠ 0 := by
  rintro rfl; simp at h

private theorem norm_eBlock_le {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) {x : ℝ} (hx : 1 ≤ x) :
    ‖eBlock s x‖ ≤ ‖P4 s‖ * x ^ (-s.re - 4) / 720 := by
  have hx0 : 0 < x := by linarith
  have hpos : ∀ t ∈ Set.uIcc x (x + 1), 0 < t := by
    intro t ht
    rw [Set.uIcc_of_le (by linarith)] at ht
    linarith [ht.1]
  have r0 : (-s : ℂ) ≠ 0 := ne_zero_of_re_neg (by simp; linarith)
  have r1 : (-s - 1 : ℂ) ≠ 0 := ne_zero_of_re_neg (by simp; linarith)
  have r2 : (-s - 1 - 1 : ℂ) ≠ 0 := ne_zero_of_re_neg (by simp; linarith)
  have r3 : (-s - 1 - 1 - 1 : ℂ) ≠ 0 := ne_zero_of_re_neg (by simp; linarith)
  set g : ℝ → ℂ := fun t => (t : ℂ) ^ (-s)
  set g1 : ℝ → ℂ := fun t => -s * (t : ℂ) ^ (-s - 1)
  set g2 : ℝ → ℂ := fun t => -s * (-s - 1) * (t : ℂ) ^ (-s - 1 - 1)
  set g3 : ℝ → ℂ := fun t => -s * (-s - 1) * (-s - 1 - 1) * (t : ℂ) ^ (-s - 1 - 1 - 1)
  set g4 : ℝ → ℂ := fun t =>
    -s * (-s - 1) * (-s - 1 - 1) * (-s - 1 - 1 - 1) * (t : ℂ) ^ (-s - 1 - 1 - 1 - 1)
  have d0 : ∀ t ∈ Set.uIcc x (x + 1), HasDerivAt g (g1 t) t := fun t ht =>
    hasDerivAt_ofReal_cpow_const (hpos t ht).ne' r0
  have d1 : ∀ t ∈ Set.uIcc x (x + 1), HasDerivAt g1 (g2 t) t := fun t ht => by
    have := (hasDerivAt_ofReal_cpow_const (hpos t ht).ne' r1).const_mul (-s)
    convert this using 1 <;> first | rfl | (dsimp [g2]; ring)
  have d2 : ∀ t ∈ Set.uIcc x (x + 1), HasDerivAt g2 (g3 t) t := fun t ht => by
    have := (hasDerivAt_ofReal_cpow_const (hpos t ht).ne' r2).const_mul (-s * (-s - 1))
    convert this using 1 <;> first | rfl | (dsimp [g3]; ring)
  have d3 : ∀ t ∈ Set.uIcc x (x + 1), HasDerivAt g3 (g4 t) t := fun t ht => by
    have := (hasDerivAt_ofReal_cpow_const (hpos t ht).ne' r3).const_mul
      (-s * (-s - 1) * (-s - 1 - 1))
    convert this using 1 <;> first | rfl | (dsimp [g4]; ring)
  have r4 : (-s - 1 - 1 - 1 - 1 : ℂ) ≠ 0 := ne_zero_of_re_neg (by simp; linarith)
  have hc4 : ContinuousOn g4 (Set.uIcc x (x + 1)) := fun t ht =>
    ((hasDerivAt_ofReal_cpow_const (hpos t ht).ne' r4).continuousAt.const_mul
      _).continuousWithinAt
  have hM : ∀ t ∈ Set.Icc x (x + 1), ‖g4 t‖ ≤ ‖P4 s‖ * x ^ (-s.re - 4) := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    simp only [g4]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have hP : ‖-s * (-s - 1) * (-s - 1 - 1) * (-s - 1 - 1 - 1)‖ = ‖P4 s‖ := by
      rw [show -s * (-s - 1) * (-s - 1 - 1) * (-s - 1 - 1 - 1) = P4 s by unfold P4; ring]
    rw [hP]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hre : (-s - 1 - 1 - 1 - 1).re = -s.re - 4 := by simp; ring
    rw [hre]
    exact Real.rpow_le_rpow_of_nonpos hx0 ht.1 (by linarith)
  have hT := corrected_trapezoid d0 d1 d2 d3 hc4 hM
  have h0 : (0 : ℝ) ∉ Set.uIcc x (x + 1) := fun h => (lt_irrefl 0) (hpos 0 h)
  have hI : ∫ t in x..x + 1, g t
      = ((((x + 1 : ℝ) : ℂ) ^ (-s + 1) - ((x : ℝ) : ℂ) ^ (-s + 1)) / (-s + 1)) := by
    simp only [g]
    rw [integral_cpow (Or.inr ⟨fun h => hs1 (by linear_combination -h), h0⟩)]
  have hE : eBlock s x
      = (∫ t in x..x + 1, g t) - ((g x + g (x + 1)) / 2 - (g1 (x + 1) - g1 x) / 12) := by
    rw [hI]
    simp only [eBlock, g, g1]
    rw [show (-s + 1 : ℂ) = 1 - s by ring]
    push_cast
    ring
  rw [hE]
  exact hT

private lemma eBlock_nat (s : ℂ) (n : ℕ) :
    eBlock s (n : ℝ)
      = (((n + 1 : ℕ) : ℂ) ^ (1 - s) - (n : ℂ) ^ (1 - s)) / (1 - s)
        - ((n : ℂ) ^ (-s) + ((n + 1 : ℕ) : ℂ) ^ (-s)) / 2
        - s / 12 * (((n + 1 : ℕ) : ℂ) ^ (-s - 1) - (n : ℂ) ^ (-s - 1)) := by
  simp only [eBlock]
  push_cast
  ring

private lemma hasSum_shift {w : ℂ} (hw : 1 < w.re) (N : ℕ) :
    HasSum (fun k : ℕ => ((k + N : ℕ) : ℂ) ^ (-w))
      (riemannZeta w - ∑ i ∈ Finset.range N, (i : ℂ) ^ (-w)) := by
  have hsum : Summable (fun n : ℕ => 1 / (n : ℂ) ^ w) := Complex.summable_one_div_nat_cpow.mpr hw
  have h : HasSum (fun n : ℕ => (n : ℂ) ^ (-w)) (riemannZeta w) := by
    rw [zeta_eq_tsum_one_div_nat_cpow hw]
    convert hsum.hasSum using 1
    funext n; rw [Complex.cpow_neg, one_div]
  exact (hasSum_nat_add_iff' N).mpr h

private lemma hasSum_shift_succ {w : ℂ} (hw : 1 < w.re) (N : ℕ) :
    HasSum (fun k : ℕ => ((k + 1 + N : ℕ) : ℂ) ^ (-w))
      (riemannZeta w - ∑ i ∈ Finset.range N, (i : ℂ) ^ (-w) - (N : ℂ) ^ (-w)) := by
  have h := (hasSum_nat_add_iff' 1).mpr (hasSum_shift hw N)
  simpa [Finset.sum_range_one, add_comm, add_left_comm, add_assoc] using h

private theorem zeta_em4_of_two_lt {s : ℂ} (hs : 2 < s.re) (N : ℕ) :
    riemannZeta s
      = ∑ i ∈ Finset.range N, (i : ℂ) ^ (-s) + (N : ℂ) ^ (1 - s) / (s - 1)
        + (N : ℂ) ^ (-s) / 2 + s / 12 * (N : ℂ) ^ (-s - 1)
        - ∑' k : ℕ, eBlock s ((k + N : ℕ) : ℝ) := by
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
  have h1s : (1 - s : ℂ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  have hA := hasSum_shift (w := s) (by linarith) N
  have hA1 := hasSum_shift_succ (w := s) (by linarith) N
  have hC := hasSum_shift (w := s - 1) (by simp; linarith) N
  have hC1 := hasSum_shift_succ (w := s - 1) (by simp; linarith) N
  have hD := hasSum_shift (w := s + 1) (by simp; linarith) N
  have hD1 := hasSum_shift_succ (w := s + 1) (by simp; linarith) N
  have hE := (((hC1.sub hC).div_const (1 - s)).sub ((hA.add hA1).div_const 2)).sub
    ((hD1.sub hD).mul_left (s / 12))
  have hfun : (fun k : ℕ => eBlock s ((k + N : ℕ) : ℝ))
      = fun k : ℕ =>
        (((k + 1 + N : ℕ) : ℂ) ^ (-(s - 1)) - ((k + N : ℕ) : ℂ) ^ (-(s - 1))) / (1 - s)
        - (((k + N : ℕ) : ℂ) ^ (-s) + ((k + 1 + N : ℕ) : ℂ) ^ (-s)) / 2
        - s / 12 * (((k + 1 + N : ℕ) : ℂ) ^ (-(s + 1)) - ((k + N : ℕ) : ℂ) ^ (-(s + 1))) := by
    funext k
    rw [eBlock_nat]
    have e1 : (k + N + 1 : ℕ) = k + 1 + N := by omega
    rw [e1, show (-(s - 1) : ℂ) = 1 - s by ring, show (-(s + 1) : ℂ) = -s - 1 by ring]
  rw [← hfun] at hE
  rw [hE.tsum_eq]
  rw [show (-(s - 1) : ℂ) = 1 - s by ring, show (-(s + 1) : ℂ) = -s - 1 by ring]
  field_simp
  ring

private noncomputable def emRHS (N : ℕ) (s : ℂ) : ℂ :=
  ∑ i ∈ Finset.range N, (i : ℂ) ^ (-s) + (N : ℂ) ^ (1 - s) / (s - 1)
    + (N : ℂ) ^ (-s) / 2 + s / 12 * (N : ℂ) ^ (-s - 1)
    - ∑' k : ℕ, eBlock s ((k + N : ℕ) : ℝ)

private def QP : Set ℂ := {z | 0 < z.re ∧ 0 < z.im}

private lemma isOpen_QP : IsOpen QP :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_const Complex.continuous_im)

private lemma convex_QP : Convex ℝ QP := by
  have hre : IsLinearMap ℝ (fun z : ℂ => z.re) :=
    ⟨fun x y => Complex.add_re x y, fun c x => by simp [Complex.real_smul, Complex.mul_re]⟩
  have him : IsLinearMap ℝ (fun z : ℂ => z.im) :=
    ⟨fun x y => Complex.add_im x y, fun c x => by simp [Complex.real_smul, Complex.mul_im]⟩
  exact (convex_halfSpace_gt hre 0).inter (convex_halfSpace_gt him 0)

private lemma ne_one_of_QP {z : ℂ} (hz : z ∈ QP) : z ≠ 1 := by
  rintro rfl; simp [QP] at hz

private lemma differentiableAt_eBlock {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : s ≠ 1) :
    DifferentiableAt ℂ (fun w => eBlock w x) s := by
  have hb0 : ((x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hb1 : ((x + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hl : DifferentiableAt ℂ (fun w : ℂ => 1 - w) s :=
    (differentiableAt_const _).sub differentiableAt_id
  have hn : DifferentiableAt ℂ (fun w : ℂ => -w) s := differentiableAt_id.neg
  have hn1 : DifferentiableAt ℂ (fun w : ℂ => -w - 1) s := hn.sub (differentiableAt_const _)
  unfold eBlock
  refine (((hl.const_cpow (Or.inl hb1)).sub (hl.const_cpow (Or.inl hb0))).div hl
    (sub_ne_zero.mpr (Ne.symm hs))).sub
    (((hn.const_cpow (Or.inl hb0)).add (hn.const_cpow (Or.inl hb1))).div_const 2) |>.sub
    ((differentiableAt_id.div_const 12).mul
      ((hn1.const_cpow (Or.inl hb1)).sub (hn1.const_cpow (Or.inl hb0))))

private lemma summable_shift_rpow {p : ℝ} (hp : 1 < p) (N : ℕ) :
    Summable (fun k : ℕ => (((k + N : ℕ) : ℝ)) ^ (-p)) := by
  have hbase : Summable (fun k : ℕ => ((k : ℝ)) ^ (-p)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  exact (summable_nat_add_iff (f := fun k : ℕ => ((k : ℝ)) ^ (-p)) N).mpr hbase |>.congr
    fun k => by push_cast; ring_nf

private lemma differentiableOn_tail {N : ℕ} (hN : 1 ≤ N) :
    DifferentiableOn ℂ (fun s => ∑' k : ℕ, eBlock s ((k + N : ℕ) : ℝ)) QP := by
  intro s₀ hs₀
  obtain ⟨hre0, him0⟩ := hs₀
  set δ : ℝ := min s₀.re s₀.im / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδre : δ ≤ s₀.re / 2 := by rw [hδ]; linarith [min_le_left s₀.re s₀.im]
  have hδim : δ ≤ s₀.im / 2 := by rw [hδ]; linarith [min_le_right s₀.re s₀.im]
  have hball : ∀ w ∈ Metric.ball s₀ δ, s₀.re / 2 ≤ w.re ∧ 0 < w.im ∧ ‖w‖ ≤ ‖s₀‖ + δ := by
    intro w hw
    have hd : ‖w - s₀‖ < δ := by rwa [Metric.mem_ball, dist_eq_norm] at hw
    have h1 := Complex.abs_re_le_norm (w - s₀)
    have h2 := Complex.abs_im_le_norm (w - s₀)
    rw [Complex.sub_re] at h1
    rw [Complex.sub_im] at h2
    refine ⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h2).1], ?_⟩
    calc ‖w‖ = ‖s₀ + (w - s₀)‖ := by ring_nf
      _ ≤ ‖s₀‖ + ‖w - s₀‖ := norm_add_le _ _
      _ ≤ ‖s₀‖ + δ := by linarith
  set R : ℝ := ‖s₀‖ + δ + 3 with hR
  have hsub : Metric.ball s₀ δ ⊆ QP := fun w hw => by
    obtain ⟨h1, h2, -⟩ := hball w hw
    exact ⟨by linarith, h2⟩
  have hu : Summable (fun k : ℕ => R ^ 4 * (((k + N : ℕ) : ℝ)) ^ (-(s₀.re / 2 + 4)) / 720) :=
    ((summable_shift_rpow (p := s₀.re / 2 + 4) (by linarith) N).mul_left (R ^ 4)).div_const 720
  have hF_le : ∀ (k : ℕ) (w : ℂ), w ∈ Metric.ball s₀ δ →
      ‖eBlock w ((k + N : ℕ) : ℝ)‖ ≤ R ^ 4 * (((k + N : ℕ) : ℝ)) ^ (-(s₀.re / 2 + 4)) / 720 := by
    intro k w hw
    obtain ⟨h1, h2, h3⟩ := hball w hw
    have hx1 : (1 : ℝ) ≤ ((k + N : ℕ) : ℝ) := by
      have : 1 ≤ k + N := by omega
      exact_mod_cast this
    refine (norm_eBlock_le (by linarith) (ne_one_of_QP (hsub hw)) hx1).trans ?_
    have hP : ‖P4 w‖ ≤ R ^ 4 := by
      unfold P4
      have e1 : ‖w + 1‖ ≤ R := by
        calc ‖w + 1‖ ≤ ‖w‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
          _ ≤ R := by simp; linarith
      have e2 : ‖w + 2‖ ≤ R := by
        calc ‖w + 2‖ ≤ ‖w‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
          _ ≤ R := by simp; linarith
      have e3 : ‖w + 3‖ ≤ R := by
        calc ‖w + 3‖ ≤ ‖w‖ + ‖(3 : ℂ)‖ := norm_add_le _ _
          _ ≤ R := by simp; linarith
      have e0 : ‖w‖ ≤ R := by linarith
      rw [norm_mul, norm_mul, norm_mul]
      calc ‖w‖ * ‖w + 1‖ * ‖w + 2‖ * ‖w + 3‖ ≤ R * R * R * R := by gcongr
        _ = R ^ 4 := by ring
    have hpow : (((k + N : ℕ) : ℝ)) ^ (-w.re - 4) ≤ (((k + N : ℕ) : ℝ)) ^ (-(s₀.re / 2 + 4)) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have hnn : 0 ≤ (((k + N : ℕ) : ℝ)) ^ (-w.re - 4) := Real.rpow_nonneg (by linarith) _
    have := mul_le_mul hP hpow hnn (by positivity)
    linarith
  have hdiff : ∀ k : ℕ, DifferentiableOn ℂ (fun w => eBlock w ((k + N : ℕ) : ℝ)) (Metric.ball s₀ δ) :=
    fun k w hw => (differentiableAt_eBlock (by
      have : 1 ≤ k + N := by omega
      exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one this))
      (ne_one_of_QP (hsub hw))).differentiableWithinAt
  have hD := differentiableOn_tsum_of_summable_norm hu hdiff Metric.isOpen_ball hF_le
  exact (hD.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ0))).differentiableWithinAt

private lemma differentiableOn_emRHS {N : ℕ} (hN : 1 ≤ N) : DifferentiableOn ℂ (emRHS N) QP := by
  intro s hs
  have hs0 : s ≠ 0 := by rintro rfl; simp [QP] at hs
  have hs1 := ne_one_of_QP hs
  have hn : DifferentiableAt ℂ (fun w : ℂ => -w) s := differentiableAt_id.neg
  have hsum : DifferentiableAt ℂ (fun w => ∑ i ∈ Finset.range N, (i : ℂ) ^ (-w)) s :=
    DifferentiableAt.fun_sum fun i _ => hn.const_cpow (Or.inr (neg_ne_zero.mpr hs0))
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2 : DifferentiableAt ℂ (fun w : ℂ => (N : ℂ) ^ (1 - w) / (w - 1)) s :=
    (((differentiableAt_const _).sub differentiableAt_id).const_cpow (Or.inl hNne)).div
      (differentiableAt_id.sub (differentiableAt_const _)) (sub_ne_zero.mpr hs1)
  have h3 : DifferentiableAt ℂ (fun w : ℂ => (N : ℂ) ^ (-w) / 2) s :=
    (hn.const_cpow (Or.inl hNne)).div_const 2
  have h4 : DifferentiableAt ℂ (fun w : ℂ => w / 12 * (N : ℂ) ^ (-w - 1)) s :=
    (differentiableAt_id.div_const 12).mul
      ((hn.sub (differentiableAt_const _)).const_cpow (Or.inl hNne))
  have h5 : DifferentiableAt ℂ (fun s => ∑' k : ℕ, eBlock s ((k + N : ℕ) : ℝ)) s :=
    (differentiableOn_tail hN).differentiableAt (isOpen_QP.mem_nhds hs)
  exact ((((hsum.add h2).add h3).add h4).sub h5).differentiableWithinAt

private theorem zeta_em4 {s : ℂ} (hs : s ∈ QP) {N : ℕ} (hN : 1 ≤ N) : riemannZeta s = emRHS N s := by
  have hzd : DifferentiableOn ℂ riemannZeta QP := fun z hz =>
    (differentiableAt_riemannZeta (ne_one_of_QP hz)).differentiableWithinAt
  have hz : AnalyticOnNhd ℂ riemannZeta QP := hzd.analyticOnNhd isOpen_QP
  have he : AnalyticOnNhd ℂ (emRHS N) QP := (differentiableOn_emRHS hN).analyticOnNhd isOpen_QP
  have hmem : (3 + I : ℂ) ∈ QP := by simp [QP]
  have hev : riemannZeta =ᶠ[nhds (3 + I : ℂ)] emRHS N := by
    have hopen : IsOpen {z : ℂ | 2 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    refine Filter.eventuallyEq_of_mem (hopen.mem_nhds (by simp; norm_num)) fun z hz => ?_
    exact zeta_em4_of_two_lt hz N
  exact hz.eqOn_of_preconnected_of_eventuallyEq he convex_QP.isPreconnected hmem hev hs

private theorem norm_tail_le {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) {N : ℕ} (hN : 2 ≤ N) :
    ‖∑' k : ℕ, eBlock s ((k + N : ℕ) : ℝ)‖
      ≤ ‖P4 s‖ * (((N : ℝ) - 1) ^ (-s.re - 3) / (s.re + 3)) / 720 := by
  set p : ℝ := s.re + 4 with hp
  have hsumb : Summable (fun k : ℕ => (((k + N : ℕ) : ℝ)) ^ (-p)) :=
    summable_shift_rpow (by linarith) N
  have hb : ∀ k : ℕ, ‖eBlock s ((k + N : ℕ) : ℝ)‖
      ≤ ‖P4 s‖ * (((k + N : ℕ) : ℝ)) ^ (-p) / 720 := by
    intro k
    have hx1 : (1 : ℝ) ≤ ((k + N : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + N)
    have := norm_eBlock_le hs hs1 hx1
    rwa [show -s.re - 4 = -p by rw [hp]; ring] at this
  have hg : Summable (fun k : ℕ => ‖P4 s‖ * (((k + N : ℕ) : ℝ)) ^ (-p) / 720) :=
    (hsumb.mul_left _).div_const _
  have hnorm : Summable (fun k : ℕ => ‖eBlock s ((k + N : ℕ) : ℝ)‖) :=
    hg.of_nonneg_of_le (fun k => norm_nonneg _) hb
  have hKR : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 1)
  have hanti : AntitoneOn (fun t : ℝ => t ^ (-p)) (Set.Ici ((N - 1 : ℕ) : ℝ)) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hKR hx) hxy (by linarith)
  have hintg : MeasureTheory.IntegrableOn (fun t : ℝ => t ^ (-p)) (Set.Ioi ((N - 1 : ℕ) : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hKR
  have hnonneg : ∀ t ∈ Set.Ioi ((N - 1 : ℕ) : ℝ), 0 ≤ (fun t : ℝ => t ^ (-p)) t := fun t ht =>
    Real.rpow_nonneg (le_of_lt (lt_of_le_of_lt hKR.le ht)) _
  have htail := AntitoneOn.tsum_comp_add_le_integral (N - 1) hanti hintg hnonneg
  have hidx : ∀ n : ℕ, n + (N - 1) + 1 = n + N := fun n => by omega
  simp only [hidx] at htail
  have hint : ∫ t in Set.Ioi ((N - 1 : ℕ) : ℝ), t ^ (-p)
      = ((N : ℝ) - 1) ^ (-s.re - 3) / (s.re + 3) := by
    rw [integral_Ioi_rpow_of_lt (by linarith) hKR, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one,
      show -p + 1 = -(s.re + 3) by rw [hp]; ring, neg_div_neg_eq]
    congr 1
    ring_nf
  rw [hint] at htail
  calc ‖∑' k : ℕ, eBlock s ((k + N : ℕ) : ℝ)‖
      ≤ ∑' k : ℕ, ‖eBlock s ((k + N : ℕ) : ℝ)‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' k : ℕ, ‖P4 s‖ * (((k + N : ℕ) : ℝ)) ^ (-p) / 720 := hnorm.tsum_le_tsum hb hg
    _ = ‖P4 s‖ * (∑' k : ℕ, (((k + N : ℕ) : ℝ)) ^ (-p)) / 720 := by
        rw [tsum_div_const, tsum_mul_left]
    _ ≤ ‖P4 s‖ * (((N : ℝ) - 1) ^ (-s.re - 3) / (s.re + 3)) / 720 := by
        gcongr

private theorem zeta_em4_error {s : ℂ} (hs : s ∈ QP) {N : ℕ} (hN : 2 ≤ N) :
    ‖riemannZeta s - (∑ i ∈ Finset.range N, (i : ℂ) ^ (-s) + (N : ℂ) ^ (1 - s) / (s - 1)
        + (N : ℂ) ^ (-s) / 2 + s / 12 * (N : ℂ) ^ (-s - 1))‖
      ≤ ‖P4 s‖ * (((N : ℝ) - 1) ^ (-s.re - 3) / (s.re + 3)) / 720 := by
  rw [zeta_em4 hs (N := N) (by omega)]
  have h : emRHS N s - (∑ i ∈ Finset.range N, (i : ℂ) ^ (-s) + (N : ℂ) ^ (1 - s) / (s - 1)
        + (N : ℂ) ^ (-s) / 2 + s / 12 * (N : ℂ) ^ (-s - 1))
      = -∑' k : ℕ, eBlock s ((k + N : ℕ) : ℝ) := by
    unfold emRHS; ring
  rw [h, norm_neg]
  exact norm_tail_le hs.1 (ne_one_of_QP hs) hN

private theorem em4_main_eq (s : ℂ) {N : ℕ} (hN : N ≠ 0) :
    ∑ i ∈ Finset.range N, (i : ℂ) ^ (-s) + (N : ℂ) ^ (1 - s) / (s - 1)
        + (N : ℂ) ^ (-s) / 2 + s / 12 * (N : ℂ) ^ (-s - 1)
      = ∑ i ∈ Finset.range N, (i : ℂ) ^ (-s)
        + (N : ℂ) ^ (-s) * ((N : ℂ) * (s - 1)⁻¹ + 1 / 2 + s / (12 * (N : ℂ))) := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have h1 : (N : ℂ) ^ (1 - s) = (N : ℂ) * (N : ℂ) ^ (-s) := by
    rw [show (1 - s : ℂ) = 1 + (-s) by ring, Complex.cpow_add _ _ hN', Complex.cpow_one]
  have h2 : (N : ℂ) ^ (-s - 1) = (N : ℂ) ^ (-s) / (N : ℂ) := by
    rw [show (-s - 1 : ℂ) = (-s) + (-1) by ring, Complex.cpow_add _ _ hN',
      Complex.cpow_neg_one, div_eq_mul_inv]
  rw [h1, h2]
  field_simp [hN']
  ring

private theorem em4_main_mul_sm1 (s : ℂ) {N : ℕ} (hN : N ≠ 0) (hs1 : s ≠ 1) :
    (s - 1) * (∑ i ∈ Finset.range N, (i : ℂ) ^ (-s) + (N : ℂ) ^ (1 - s) / (s - 1)
        + (N : ℂ) ^ (-s) / 2 + s / 12 * (N : ℂ) ^ (-s - 1))
      = (s - 1) * (∑ i ∈ Finset.range N, (i : ℂ) ^ (-s))
        + (N : ℂ) ^ (-s) * ((N : ℂ) + (s - 1) * (1 / 2 + s / (12 * (N : ℂ)))) := by
  rw [em4_main_eq s hN]
  have hsm1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hcancel : (s - 1) * ((N : ℂ) * (s - 1)⁻¹) = (N : ℂ) := by
    rw [mul_left_comm, mul_inv_cancel₀ hsm1, mul_one]
  calc (s - 1) * (∑ i ∈ Finset.range N, (i : ℂ) ^ (-s)
          + (N : ℂ) ^ (-s) * ((N : ℂ) * (s - 1)⁻¹ + 1 / 2 + s / (12 * (N : ℂ))))
      = (s - 1) * (∑ i ∈ Finset.range N, (i : ℂ) ^ (-s))
          + (N : ℂ) ^ (-s) * ((s - 1) * ((N : ℂ) * (s - 1)⁻¹)
            + (s - 1) * (1 / 2 + s / (12 * (N : ℂ)))) := by ring
    _ = _ := by rw [hcancel]

/- Part 2: Elementary Taylor bounds for exp (u ≤ 0) and cos / sin -/

private lemma exp_alternating_nonneg (k : ℕ) :
    ∀ u : ℝ, u ≤ 0 →
      0 ≤ (-1 : ℝ) ^ k * (Real.exp u - ∑ j ∈ Finset.range k, u ^ j / (j.factorial : ℝ)) := by
  induction k with
  | zero =>
    intro u _
    simp [(Real.exp_pos u).le]
  | succ m ih =>
    intro u hu
    let F : ℝ → ℝ := fun t =>
      (-1 : ℝ) ^ (m + 1) * (Real.exp t - ∑ j ∈ Finset.range (m + 1), t ^ j / (j.factorial : ℝ))
    have hF0 : F 0 = 0 := by
      dsimp [F]
      rw [Real.exp_zero, Finset.sum_range_succ']
      simp
    have hderiv : ∀ t : ℝ, HasDerivAt F
        (-((-1 : ℝ) ^ m * (Real.exp t - ∑ j ∈ Finset.range m, t ^ j / (j.factorial : ℝ)))) t := by
      intro t
      have hsum_d : HasDerivAt (fun x : ℝ => ∑ j ∈ Finset.range (m + 1), x ^ j / (j.factorial : ℝ))
          (∑ j ∈ Finset.range m, t ^ j / (j.factorial : ℝ)) t := by
        rw [show (fun x : ℝ => ∑ j ∈ Finset.range (m + 1), x ^ j / (j.factorial : ℝ)) =
            fun x : ℝ => (∑ j ∈ Finset.range m, x ^ (j + 1) / ((j + 1).factorial : ℝ)) + 1 by
          funext x; rw [Finset.sum_range_succ']; simp]
        have hd : HasDerivAt (fun x : ℝ => ∑ j ∈ Finset.range m, x ^ (j + 1) / ((j + 1).factorial : ℝ))
            (∑ j ∈ Finset.range m, t ^ j / (j.factorial : ℝ)) t := by
          have hterm : ∀ j ∈ Finset.range m,
              HasDerivAt (fun x : ℝ => x ^ (j + 1) / ((j + 1).factorial : ℝ))
                (t ^ j / (j.factorial : ℝ)) t := by
            intro j _
            have h1 := (hasDerivAt_pow (j + 1) t).div_const ((j + 1).factorial : ℝ)
            refine h1.congr_deriv ?_
            rw [Nat.add_sub_cancel, Nat.factorial_succ]
            push_cast
            have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
            field_simp [hj1]
          simpa using HasDerivAt.fun_sum hterm
        simpa using hd.add_const (1 : ℝ)
      have hsub := (Real.hasDerivAt_exp t).sub hsum_d
      have hmul := hsub.const_mul ((-1 : ℝ) ^ (m + 1))
      refine hmul.congr_deriv ?_
      rw [pow_succ]
      ring
    have hcont : ContinuousOn F (Set.Iic 0) :=
      (continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt).continuousOn
    have hdiff : DifferentiableOn ℝ F (interior (Set.Iic 0)) := fun t _ =>
      (hderiv t).differentiableAt.differentiableWithinAt
    have hanti : AntitoneOn F (Set.Iic 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Iic 0) hcont hdiff
      intro t ht
      rw [interior_Iic] at ht
      rw [(hderiv t).deriv]
      have hih := ih t ht.le
      linarith
    have hle : F 0 ≤ F u := hanti (Set.mem_Iic.mpr hu) (Set.mem_Iic.mpr le_rfl) hu
    rw [hF0] at hle
    exact hle

private lemma exp_ge_poly9 {u : ℝ} (hu : u ≤ 0) :
    ∑ j ∈ Finset.range 10, u ^ j / (j.factorial : ℝ) ≤ Real.exp u := by
  have h := exp_alternating_nonneg 10 u hu
  norm_num at h
  linarith

private lemma exp_le_poly10 {u : ℝ} (hu : u ≤ 0) :
    Real.exp u ≤ ∑ j ∈ Finset.range 11, u ^ j / (j.factorial : ℝ) := by
  have h := exp_alternating_nonneg 11 u hu
  norm_num at h
  linarith

private lemma deriv_nonneg_of_zero {f f' : ℝ → ℝ} (h0 : f 0 = 0)
    (hd : ∀ t : ℝ, HasDerivAt f (f' t) t) (hpos : ∀ t : ℝ, 0 ≤ t → 0 ≤ f' t) :
    ∀ x : ℝ, 0 ≤ x → 0 ≤ f x := by
  intro x hx
  have hcont : ContinuousOn f (Set.Ici 0) :=
    (continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt).continuousOn
  have hdiff : DifferentiableOn ℝ f (interior (Set.Ici 0)) := fun t _ =>
    (hd t).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont hdiff
    intro t ht
    rw [interior_Ici] at ht
    rw [(hd t).deriv]
    exact hpos t ht.le
  have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  linarith

private lemma sin_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x := by
  have h := deriv_nonneg_of_zero (f := fun t => t - Real.sin t) (f' := fun t => 1 - Real.cos t)
    (by simp) (fun t => (hasDerivAt_id t).sub (Real.hasDerivAt_sin t))
    (fun t _ => by linarith [Real.cos_le_one t]) x hx
  linarith

private lemma cos_ge_one_sub_sq_div_two (x : ℝ) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  suffices h : ∀ t : ℝ, 0 ≤ t → 1 - t ^ 2 / 2 ≤ Real.cos t by
    rcases le_total 0 x with hx | hx
    · exact h x hx
    · have := h (-x) (by linarith)
      rw [Real.cos_neg] at this
      nlinarith
  intro t ht
  have h := deriv_nonneg_of_zero
    (f := fun u => Real.cos u - (1 - u ^ 2 / 2))
    (f' := fun u => u - Real.sin u)
    (by simp)
    (fun u => by
      have hd1 := Real.hasDerivAt_cos u
      have hd2 := ((hasDerivAt_pow 2 u).div_const 2).const_sub 1
      refine (hd1.sub hd2).congr_deriv ?_
      ring)
    (fun u hu => by linarith [sin_le_self_of_nonneg hu]) t ht
  linarith

private lemma trig_taylor_chain :
    ∀ x : ℝ, 0 ≤ x →
      (Real.sin x ≤ x) ∧
      (1 - x ^ 2 / 2 ≤ Real.cos x) ∧
      (x - x ^ 3 / 6 ≤ Real.sin x) ∧
      (Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24) ∧
      (Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120) ∧
      (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x) ∧
      (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ Real.sin x) ∧
      (Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320) ∧
      (Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880) ∧
      (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 ≤ Real.cos x) ∧
      (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800 ≤ Real.sin x) := by
  have h1 : ∀ x : ℝ, 0 ≤ x → Real.sin x ≤ x := fun _ hx => sin_le_self_of_nonneg hx
  have h2 : ∀ x : ℝ, 0 ≤ x → 1 - x ^ 2 / 2 ≤ Real.cos x := fun x _ => cos_ge_one_sub_sq_div_two x
  have h3 : ∀ x : ℝ, 0 ≤ x → x - x ^ 3 / 6 ≤ Real.sin x := fun x hx => by
    have := deriv_nonneg_of_zero
      (f := fun u => Real.sin u - (u - u ^ 3 / 6))
      (f' := fun u => Real.cos u - (1 - u ^ 2 / 2))
      (by simp)
      (fun u => ((Real.hasDerivAt_sin u).sub ((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6))).congr_deriv (by ring))
      (fun u hu => by linarith [h2 u hu]) x hx
    linarith
  have h4 : ∀ x : ℝ, 0 ≤ x → Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := fun x hx => by
    have := deriv_nonneg_of_zero
      (f := fun u => (1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u)
      (f' := fun u => Real.sin u - (u - u ^ 3 / 6))
      (by simp)
      (fun u => (((((hasDerivAt_pow 2 u).div_const 2).const_sub 1).add
        ((hasDerivAt_pow 4 u).div_const 24)).sub (Real.hasDerivAt_cos u)).congr_deriv (by ring))
      (fun u hu => by linarith [h3 u hu]) x hx
    linarith
  have h5 : ∀ x : ℝ, 0 ≤ x → Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := fun x hx => by
    have := deriv_nonneg_of_zero
      (f := fun u => (u - u ^ 3 / 6 + u ^ 5 / 120) - Real.sin u)
      (f' := fun u => (1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u)
      (by simp)
      (fun u => ((((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6)).add
        ((hasDerivAt_pow 5 u).div_const 120)).sub (Real.hasDerivAt_sin u)).congr_deriv (by ring))
      (fun u hu => by linarith [h4 u hu]) x hx
    linarith
  have h6 : ∀ x : ℝ, 0 ≤ x → 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := fun x hx => by
    have := deriv_nonneg_of_zero
      (f := fun u => Real.cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720))
      (f' := fun u => (u - u ^ 3 / 6 + u ^ 5 / 120) - Real.sin u)
      (by simp)
      (fun u => ((Real.hasDerivAt_cos u).sub (((((hasDerivAt_pow 2 u).div_const 2).const_sub 1).add
        ((hasDerivAt_pow 4 u).div_const 24)).sub ((hasDerivAt_pow 6 u).div_const 720))).congr_deriv (by ring))
      (fun u hu => by linarith [h5 u hu]) x hx
    linarith
  have h7 : ∀ x : ℝ, 0 ≤ x → x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ Real.sin x := fun x hx => by
    have := deriv_nonneg_of_zero
      (f := fun u => Real.sin u - (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040))
      (f' := fun u => Real.cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720))
      (by simp)
      (fun u => ((Real.hasDerivAt_sin u).sub ((((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6)).add
        ((hasDerivAt_pow 5 u).div_const 120)).sub ((hasDerivAt_pow 7 u).div_const 5040))).congr_deriv (by ring))
      (fun u hu => by linarith [h6 u hu]) x hx
    linarith
  have h8 : ∀ x : ℝ, 0 ≤ x → Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 :=
    fun x hx => by
    have := deriv_nonneg_of_zero
      (f := fun u => (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320) - Real.cos u)
      (f' := fun u => Real.sin u - (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040))
      (by simp)
      (fun u => (((((((hasDerivAt_pow 2 u).div_const 2).const_sub 1).add
        ((hasDerivAt_pow 4 u).div_const 24)).sub ((hasDerivAt_pow 6 u).div_const 720)).add
        ((hasDerivAt_pow 8 u).div_const 40320)).sub (Real.hasDerivAt_cos u)).congr_deriv (by ring))
      (fun u hu => by linarith [h7 u hu]) x hx
    linarith
  have h9 : ∀ x : ℝ, 0 ≤ x →
      Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 := fun x hx => by
    have := deriv_nonneg_of_zero
      (f := fun u => (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 + u ^ 9 / 362880) - Real.sin u)
      (f' := fun u => (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320) - Real.cos u)
      (by simp)
      (fun u => ((((((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6)).add
        ((hasDerivAt_pow 5 u).div_const 120)).sub ((hasDerivAt_pow 7 u).div_const 5040)).add
        ((hasDerivAt_pow 9 u).div_const 362880)).sub (Real.hasDerivAt_sin u)).congr_deriv (by ring))
      (fun u hu => by linarith [h8 u hu]) x hx
    linarith
  have h10 : ∀ x : ℝ, 0 ≤ x →
      1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 ≤ Real.cos x :=
    fun x hx => by
    have := deriv_nonneg_of_zero
      (f := fun u => Real.cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320 - u ^ 10 / 3628800))
      (f' := fun u => (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 + u ^ 9 / 362880) - Real.sin u)
      (by simp)
      (fun u => ((Real.hasDerivAt_cos u).sub (((((((hasDerivAt_pow 2 u).div_const 2).const_sub 1).add
        ((hasDerivAt_pow 4 u).div_const 24)).sub ((hasDerivAt_pow 6 u).div_const 720)).add
        ((hasDerivAt_pow 8 u).div_const 40320)).sub ((hasDerivAt_pow 10 u).div_const 3628800))).congr_deriv (by ring))
      (fun u hu => by linarith [h9 u hu]) x hx
    linarith
  have h11 : ∀ x : ℝ, 0 ≤ x →
      x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800 ≤ Real.sin x :=
    fun x hx => by
    have := deriv_nonneg_of_zero
      (f := fun u => Real.sin u - (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 + u ^ 9 / 362880 - u ^ 11 / 39916800))
      (f' := fun u => Real.cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320 - u ^ 10 / 3628800))
      (by simp)
      (fun u => ((Real.hasDerivAt_sin u).sub ((((((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6)).add
        ((hasDerivAt_pow 5 u).div_const 120)).sub ((hasDerivAt_pow 7 u).div_const 5040)).add
        ((hasDerivAt_pow 9 u).div_const 362880)).sub ((hasDerivAt_pow 11 u).div_const 39916800))).congr_deriv (by ring))
      (fun u hu => by linarith [h10 u hu]) x hx
    linarith
  intro x hx
  exact ⟨h1 x hx, h2 x hx, h3 x hx, h4 x hx, h5 x hx, h6 x hx, h7 x hx, h8 x hx, h9 x hx, h10 x hx, h11 x hx⟩

private lemma cos_taylor8_err {x : ℝ} (hx : |x| ≤ 1) :
    |Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320)| ≤ 1 / 1048576 := by
  have habs : |x| ^ 10 ≤ 1 := by
    have h1 : |x| ^ 10 ≤ (1 : ℝ) ^ 10 := pow_le_pow_left₀ (abs_nonneg x) hx 10
    simpa using h1
  have h10 : x ^ 10 ≤ 1 := by
    have : x ^ 10 = |x| ^ 10 := by
      rw [show (10 : ℕ) = 2 * 5 by rfl, pow_mul, pow_mul, sq_abs]
    linarith
  rcases le_total 0 x with h | h
  · have hc := trig_taylor_chain x h
    rw [abs_le]
    constructor <;> linarith [hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.1]
  · have hc := trig_taylor_chain (-x) (by linarith)
    have hcos : Real.cos (-x) = Real.cos x := Real.cos_neg x
    rw [hcos] at hc
    have he1 : (-x) ^ 2 = x ^ 2 := by ring
    have he2 : (-x) ^ 4 = x ^ 4 := by ring
    have he3 : (-x) ^ 6 = x ^ 6 := by ring
    have he4 : (-x) ^ 8 = x ^ 8 := by ring
    have he5 : (-x) ^ 10 = x ^ 10 := by ring
    rw [he1, he2, he3, he4, he5] at hc
    rw [abs_le]
    constructor <;> linarith [hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.1]

private lemma sin_taylor9_err {x : ℝ} (hx : |x| ≤ 1) :
    |Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880)| ≤ 1 / 1048576 := by
  have habs : |x| ^ 11 ≤ 1 := by
    have h1 : |x| ^ 11 ≤ (1 : ℝ) ^ 11 := pow_le_pow_left₀ (abs_nonneg x) hx 11
    simpa using h1
  rcases le_total 0 x with h | h
  · have hc := trig_taylor_chain x h
    have hx11 : x ^ 11 ≤ 1 := by rwa [abs_of_nonneg h] at habs
    rw [abs_le]
    constructor <;> linarith [hc.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2]
  · have hc := trig_taylor_chain (-x) (by linarith)
    have hsin : Real.sin (-x) = -Real.sin x := Real.sin_neg x
    rw [hsin] at hc
    have hnx11 : (-x) ^ 11 ≤ 1 := by rwa [abs_of_nonpos h] at habs
    have h9 := hc.2.2.2.2.2.2.2.2.1
    have h11 := hc.2.2.2.2.2.2.2.2.2.2
    have hr1 : (-x) - (-x) ^ 3 / 6 + (-x) ^ 5 / 120 - (-x) ^ 7 / 5040 + (-x) ^ 9 / 362880 =
        -(x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880) := by ring
    rw [hr1] at h9 h11
    rw [abs_le]
    constructor <;> linarith

/- Part 3: Fixed-point integer interval arithmetic (`D = 2^20 = 1048576`) -/

private abbrev D : ℤ := 1048576

private lemma D_pos : (0 : ℝ) < (D : ℝ) := by norm_num

private def seqZ {α : Type} (x : ℤ) (k : ℤ → α) : α :=
  match x with
  | .ofNat 0 => k 0
  | .ofNat (n + 1) => k (.ofNat (n + 1))
  | .negSucc 0 => k (.negSucc 0)
  | .negSucc (n + 1) => k (.negSucc (n + 1))

private lemma seqZ_eq {α : Type} (x : ℤ) (k : ℤ → α) : seqZ x k = k x := by
  cases x with
  | ofNat n => cases n <;> rfl
  | negSucc n => cases n <;> rfl

private def fdiv (a b : ℤ) : ℤ := a / b
private def cdiv (a b : ℤ) : ℤ := (a + b - 1) / b

private lemma fdiv_mul_le (a : ℤ) {b : ℤ} (hb : 0 < b) : fdiv a b * b ≤ a := by
  unfold fdiv
  have h1 := Int.mul_ediv_add_emod a b
  have h2 := Int.emod_nonneg a (Int.ne_of_gt hb)
  nlinarith

private lemma le_cdiv_mul (a : ℤ) {b : ℤ} (hb : 0 < b) : a ≤ cdiv a b * b := by
  unfold cdiv
  have h1 := Int.mul_ediv_add_emod (a + b - 1) b
  have h2 := Int.emod_lt_of_pos (a + b - 1) hb
  nlinarith

private lemma fdiv_le_div (a : ℤ) {b : ℤ} (hb : 0 < b) : ((fdiv a b : ℤ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hbR]
  exact_mod_cast fdiv_mul_le a hb

private lemma div_le_cdiv (a : ℤ) {b : ℤ} (hb : 0 < b) : (a : ℝ) / (b : ℝ) ≤ ((cdiv a b : ℤ) : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_le_iff₀ hbR]
  exact_mod_cast le_cdiv_mul a hb

private structure FI where
  lo : ℤ
  hi : ℤ

private def seqFI {α : Type} (I : FI) (k : FI → α) : α :=
  match I with
  | ⟨a, b⟩ => seqZ a fun a' => seqZ b fun b' => k ⟨a', b'⟩

private lemma seqFI_eq {α : Type} (I : FI) (k : FI → α) : seqFI I k = k I := by
  cases I with
  | mk a b => simp only [seqFI, seqZ_eq]

private def FI.mem (I : FI) (x : ℝ) : Prop :=
  (I.lo : ℝ) / (D : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ) / (D : ℝ)

private def FI.exactZ (n : ℤ) : FI := ⟨n * D, n * D⟩

private lemma FI.mem_exactZ (n : ℤ) : (FI.exactZ n).mem (n : ℝ) := by
  have hD : (D : ℝ) ≠ 0 := D_pos.ne'
  constructor <;> (simp only [FI.exactZ, Int.cast_mul]; rw [mul_div_cancel_right₀ _ hD])

private def FI.add (I J : FI) : FI := ⟨I.lo + J.lo, I.hi + J.hi⟩

private lemma FI.mem_add {I J : FI} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) :
    (I.add J).mem (x + y) := by
  constructor
  · simp only [FI.add, Int.cast_add, add_div]; linarith [hx.1, hy.1]
  · simp only [FI.add, Int.cast_add, add_div]; linarith [hx.2, hy.2]

private def FI.neg (I : FI) : FI := ⟨-I.hi, -I.lo⟩

private lemma FI.mem_neg {I : FI} {x : ℝ} (hx : I.mem x) : (I.neg).mem (-x) := by
  constructor
  · simp only [FI.neg, Int.cast_neg, neg_div]; linarith [hx.2]
  · simp only [FI.neg, Int.cast_neg, neg_div]; linarith [hx.1]

private def FI.sub (I J : FI) : FI := ⟨I.lo - J.hi, I.hi - J.lo⟩

private lemma FI.mem_sub {I J : FI} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) :
    (I.sub J).mem (x - y) := by
  constructor
  · simp only [FI.sub, Int.cast_sub, sub_div]; linarith [hx.1, hy.2]
  · simp only [FI.sub, Int.cast_sub, sub_div]; linarith [hx.2, hy.1]

private lemma mul_corners_le {a b xl xu yl yu : ℝ}
    (hx1 : xl ≤ a) (hx2 : a ≤ xu) (hy1 : yl ≤ b) (hy2 : b ≤ yu) :
    min (min (xl * yl) (xl * yu)) (min (xu * yl) (xu * yu)) ≤ a * b := by
  have hlin (t : ℝ) (ht1 : yl ≤ t) (ht2 : t ≤ yu) (c : ℝ) : min (c * yl) (c * yu) ≤ c * t := by
    rcases le_total 0 c with hc | hc
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left ht1 hc)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left ht2 hc)
  have hlin2 (c : ℝ) : min (xl * c) (xu * c) ≤ a * c := by
    rcases le_total 0 c with hc | hc
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hx1 hc)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hx2 hc)
  have h1 : min (xl * yl) (xl * yu) ≤ xl * b := hlin b hy1 hy2 xl
  have h2 : min (xu * yl) (xu * yu) ≤ xu * b := hlin b hy1 hy2 xu
  exact (min_le_min h1 h2).trans (hlin2 b)

private lemma le_mul_corners {a b xl xu yl yu : ℝ}
    (hx1 : xl ≤ a) (hx2 : a ≤ xu) (hy1 : yl ≤ b) (hy2 : b ≤ yu) :
    a * b ≤ max (max (xl * yl) (xl * yu)) (max (xu * yl) (xu * yu)) := by
  have h := mul_corners_le (a := -a) (b := b) (xl := -xu) (xu := -xl) (yl := yl) (yu := yu)
    (by linarith) (by linarith) hy1 hy2
  have heq : min (min (-xu * yl) (-xu * yu)) (min (-xl * yl) (-xl * yu)) =
      -max (max (xl * yl) (xl * yu)) (max (xu * yl) (xu * yu)) := by
    simp only [neg_mul, min_neg_neg, max_comm]
  rw [heq, neg_mul] at h
  linarith

private lemma min_div_pos {a b c : ℝ} (hc : 0 ≤ c) : min a b / c = min (a / c) (b / c) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h hc)]
  · rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right h hc)]

private lemma max_div_pos {a b c : ℝ} (hc : 0 ≤ c) : max a b / c = max (a / c) (b / c) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h hc)]
  · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h hc)]

private def FI.mul (I J : FI) : FI :=
  seqFI I fun I => seqFI J fun J =>
  seqZ (I.lo * J.lo) fun p1 =>
  seqZ (I.lo * J.hi) fun p2 =>
  seqZ (I.hi * J.lo) fun p3 =>
  seqZ (I.hi * J.hi) fun p4 =>
  ⟨fdiv (min (min p1 p2) (min p3 p4)) D, cdiv (max (max p1 p2) (max p3 p4)) D⟩

private lemma FI.mul_eq (I J : FI) :
    FI.mul I J =
      ⟨fdiv (min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi))) D,
       cdiv (max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi))) D⟩ := by
  simp only [FI.mul, seqFI_eq, seqZ_eq]

private lemma FI.mem_mul {I J : FI} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) :
    (I.mul J).mem (x * y) := by
  rw [FI.mul_eq]
  have hD : (0 : ℝ) < (D : ℝ) := D_pos
  have hDZ : (0 : ℤ) < D := by decide
  have hD2 : (0 : ℝ) < (D : ℝ) ^ 2 := by positivity
  constructor
  · have hc := mul_corners_le hx.1 hx.2 hy.1 hy.2
    have hmul : (((min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi)) : ℤ) : ℝ)) / (D : ℝ) ^ 2
        = min (min (((I.lo : ℝ) / D) * ((J.lo : ℝ) / D)) (((I.lo : ℝ) / D) * ((J.hi : ℝ) / D)))
              (min (((I.hi : ℝ) / D) * ((J.lo : ℝ) / D)) (((I.hi : ℝ) / D) * ((J.hi : ℝ) / D))) := by
      simp only [Int.cast_min, Int.cast_mul, min_div_pos hD2.le]
      congr 1 <;> congr 1 <;> ring
    have hf := fdiv_le_div (min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi))) hDZ
    have hf' : ((fdiv (min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi))) D : ℤ) : ℝ) / (D : ℝ) ≤
        ((min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi)) : ℤ) : ℝ) / (D : ℝ) ^ 2 := by
      rw [sq, ← div_div]
      exact div_le_div_of_nonneg_right hf hD.le
    exact hf'.trans (hmul.trans_le hc)
  · have hc := le_mul_corners hx.1 hx.2 hy.1 hy.2
    have hmul : (((max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi)) : ℤ) : ℝ)) / (D : ℝ) ^ 2
        = max (max (((I.lo : ℝ) / D) * ((J.lo : ℝ) / D)) (((I.lo : ℝ) / D) * ((J.hi : ℝ) / D)))
              (max (((I.hi : ℝ) / D) * ((J.lo : ℝ) / D)) (((I.hi : ℝ) / D) * ((J.hi : ℝ) / D))) := by
      simp only [Int.cast_max, Int.cast_mul, max_div_pos hD2.le]
      congr 1 <;> congr 1 <;> ring
    have hf := div_le_cdiv (max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi))) hDZ
    have hf' : ((max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi)) : ℤ) : ℝ) / (D : ℝ) ^ 2 ≤
        ((cdiv (max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi))) D : ℤ) : ℝ) / (D : ℝ) := by
      rw [sq, ← div_div]
      exact div_le_div_of_nonneg_right hf hD.le
    exact (hc.trans_eq hmul.symm).trans hf'

private def FI.smulPosDiv (I : FI) (p q : ℤ) : FI :=
  ⟨fdiv (I.lo * p) q, cdiv (I.hi * p) q⟩

private lemma FI.mem_smulPosDiv {I : FI} {x : ℝ} (hx : I.mem x) {p q : ℤ}
    (hp : 0 ≤ p) (hq : 0 < q) :
    (I.smulPosDiv p q).mem (x * ((p : ℝ) / (q : ℝ))) := by
  have hpR : (0 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hD : (0 : ℝ) < (D : ℝ) := D_pos
  constructor
  · have h1 := fdiv_le_div (I.lo * p) hq
    have h2 : ((I.lo * p : ℤ) : ℝ) / (q : ℝ) / (D : ℝ) = ((I.lo : ℝ) / (D : ℝ)) * ((p : ℝ) / (q : ℝ)) := by
      push_cast; ring
    calc ((FI.smulPosDiv I p q).lo : ℝ) / (D : ℝ)
        ≤ ((I.lo * p : ℤ) : ℝ) / (q : ℝ) / (D : ℝ) := div_le_div_of_nonneg_right h1 hD.le
      _ = ((I.lo : ℝ) / (D : ℝ)) * ((p : ℝ) / (q : ℝ)) := h2
      _ ≤ x * ((p : ℝ) / (q : ℝ)) := mul_le_mul_of_nonneg_right hx.1 (div_nonneg hpR hqR.le)
  · have h1 := div_le_cdiv (I.hi * p) hq
    have h2 : ((I.hi * p : ℤ) : ℝ) / (q : ℝ) / (D : ℝ) = ((I.hi : ℝ) / (D : ℝ)) * ((p : ℝ) / (q : ℝ)) := by
      push_cast; ring
    calc x * ((p : ℝ) / (q : ℝ))
        ≤ ((I.hi : ℝ) / (D : ℝ)) * ((p : ℝ) / (q : ℝ)) :=
          mul_le_mul_of_nonneg_right hx.2 (div_nonneg hpR hqR.le)
      _ = ((I.hi * p : ℤ) : ℝ) / (q : ℝ) / (D : ℝ) := h2.symm
      _ ≤ ((FI.smulPosDiv I p q).hi : ℝ) / (D : ℝ) := div_le_div_of_nonneg_right h1 hD.le

private def FI.smulInt (I : FI) (k : ℤ) : FI :=
  if 0 ≤ k then ⟨I.lo * k, I.hi * k⟩ else ⟨I.hi * k, I.lo * k⟩

private lemma FI.mem_smulInt {I : FI} {x : ℝ} (hx : I.mem x) (k : ℤ) :
    (I.smulInt k).mem ((k : ℝ) * x) := by
  unfold FI.smulInt
  split_ifs with hk
  · have hkR : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    constructor
    · simp only [Int.cast_mul]; rw [mul_div_right_comm]; linarith [mul_le_mul_of_nonneg_left hx.1 hkR]
    · simp only [Int.cast_mul]; rw [mul_div_right_comm]; linarith [mul_le_mul_of_nonneg_left hx.2 hkR]
  · have hkR : (k : ℝ) ≤ 0 := by
      have : k ≤ 0 := by omega
      exact_mod_cast this
    constructor
    · simp only [Int.cast_mul]; rw [mul_div_right_comm]; linarith [mul_le_mul_of_nonpos_left hx.2 hkR]
    · simp only [Int.cast_mul]; rw [mul_div_right_comm]; linarith [mul_le_mul_of_nonpos_left hx.1 hkR]

private def FI.invPos (I : FI) : FI :=
  ⟨fdiv (D * D) I.hi, cdiv (D * D) I.lo⟩

private lemma FI.mem_invPos {I : FI} {x : ℝ} (hx : I.mem x) (hpos : 0 < I.lo) :
    (I.invPos).mem x⁻¹ := by
  have hD : (0 : ℝ) < (D : ℝ) := D_pos
  have hloR : (0 : ℝ) < (I.lo : ℝ) := by exact_mod_cast hpos
  have hlo_le_hi : (I.lo : ℝ) ≤ (I.hi : ℝ) := by
    have : (I.lo : ℝ) / (D : ℝ) ≤ (I.hi : ℝ) / (D : ℝ) := hx.1.trans hx.2
    exact (div_le_div_iff_of_pos_right hD).mp this
  have hhiZ : 0 < I.hi := by
    have : (0 : ℝ) < (I.hi : ℝ) := lt_of_lt_of_le hloR hlo_le_hi
    exact_mod_cast this
  have hhiR : (0 : ℝ) < (I.hi : ℝ) := by exact_mod_cast hhiZ
  have hxpos : 0 < x := lt_of_lt_of_le (div_pos hloR hD) hx.1
  constructor
  · have h1 := fdiv_le_div (D * D) hhiZ
    have h2 : ((D * D : ℤ) : ℝ) / (I.hi : ℝ) / (D : ℝ) = ((I.hi : ℝ) / (D : ℝ))⁻¹ := by
      push_cast; field_simp [hD.ne', hhiR.ne']
    calc ((FI.invPos I).lo : ℝ) / (D : ℝ)
        ≤ ((D * D : ℤ) : ℝ) / (I.hi : ℝ) / (D : ℝ) := div_le_div_of_nonneg_right h1 hD.le
      _ = ((I.hi : ℝ) / (D : ℝ))⁻¹ := h2
      _ ≤ x⁻¹ := inv_anti₀ hxpos hx.2
  · have h1 := div_le_cdiv (D * D) hpos
    have h2 : ((D * D : ℤ) : ℝ) / (I.lo : ℝ) / (D : ℝ) = ((I.lo : ℝ) / (D : ℝ))⁻¹ := by
      push_cast; field_simp [hD.ne', hloR.ne']
    calc x⁻¹ ≤ ((I.lo : ℝ) / (D : ℝ))⁻¹ := inv_anti₀ (div_pos hloR hD) hx.1
      _ = ((D * D : ℤ) : ℝ) / (I.lo : ℝ) / (D : ℝ) := h2.symm
      _ ≤ ((FI.invPos I).hi : ℝ) / (D : ℝ) := div_le_div_of_nonneg_right h1 hD.le

private def FI.inflate (I : FI) (e : ℤ) : FI := ⟨I.lo - e, I.hi + e⟩

private lemma FI.mem_inflate {I : FI} {x y : ℝ} {e : ℤ} (hx : I.mem x)
    (hdiff : |y - x| ≤ (e : ℝ) / (D : ℝ)) : (I.inflate e).mem y := by
  have hd := abs_le.mp hdiff
  constructor
  · simp only [FI.inflate, Int.cast_sub, sub_div]; linarith [hx.1, hd.1]
  · simp only [FI.inflate, Int.cast_add, add_div]; linarith [hx.2, hd.2]

/- Part 4: Certified exp, log 2..7, and cos/sin on FI -/

private def fiExpPtNeg (xInt : ℤ) : FI :=
  seqFI ⟨fdiv xInt 4, cdiv xInt 4⟩ fun u =>
  let t0 : FI := ⟨D, D⟩
  seqFI ((t0.mul u).smulPosDiv 1 1) fun t1 =>
  seqFI ((t1.mul u).smulPosDiv 1 2) fun t2 =>
  seqFI ((t2.mul u).smulPosDiv 1 3) fun t3 =>
  seqFI ((t3.mul u).smulPosDiv 1 4) fun t4 =>
  seqFI ((t4.mul u).smulPosDiv 1 5) fun t5 =>
  seqFI ((t5.mul u).smulPosDiv 1 6) fun t6 =>
  seqFI ((t6.mul u).smulPosDiv 1 7) fun t7 =>
  seqFI ((t7.mul u).smulPosDiv 1 8) fun t8 =>
  seqFI ((t8.mul u).smulPosDiv 1 9) fun t9 =>
  seqFI ((t9.mul u).smulPosDiv 1 10) fun t10 =>
  seqFI (((((((((t0.add t1).add t2).add t3).add t4).add t5).add t6).add t7).add t8).add t9) fun s9 =>
  seqFI (s9.add t10) fun s10 =>
  seqFI ⟨max 0 s9.lo, s10.hi⟩ fun eu =>
  seqFI (eu.mul eu) fun eu2 =>
  eu2.mul eu2

private lemma mem_fiExpPtNeg {xInt : ℤ} (hx : xInt ≤ 0) :
    (fiExpPtNeg xInt).mem (Real.exp ((xInt : ℝ) / (D : ℝ))) := by
  unfold fiExpPtNeg
  simp only [seqFI_eq]
  set x : ℝ := (xInt : ℝ) / (D : ℝ)
  set v : ℝ := x / 4
  have hv_le : v ≤ 0 := by
    have hxR : (xInt : ℝ) ≤ 0 := by exact_mod_cast hx
    have hD := D_pos
    have : x ≤ 0 := div_nonpos_of_nonpos_of_nonneg hxR hD.le
    dsimp [v]; linarith
  set u : FI := ⟨fdiv xInt 4, cdiv xInt 4⟩
  set t0 : FI := ⟨D, D⟩
  set t1 := (t0.mul u).smulPosDiv 1 1
  set t2 := (t1.mul u).smulPosDiv 1 2
  set t3 := (t2.mul u).smulPosDiv 1 3
  set t4 := (t3.mul u).smulPosDiv 1 4
  set t5 := (t4.mul u).smulPosDiv 1 5
  set t6 := (t5.mul u).smulPosDiv 1 6
  set t7 := (t6.mul u).smulPosDiv 1 7
  set t8 := (t7.mul u).smulPosDiv 1 8
  set t9 := (t8.mul u).smulPosDiv 1 9
  set t10 := (t9.mul u).smulPosDiv 1 10
  set s9 := ((((((((t0.add t1).add t2).add t3).add t4).add t5).add t6).add t7).add t8).add t9
  set s10 := s9.add t10
  set eu : FI := ⟨max 0 s9.lo, s10.hi⟩
  have hu : u.mem v := by
    have h4 : (0 : ℤ) < 4 := by decide
    have hD := D_pos
    constructor
    · have h1 := fdiv_le_div xInt h4
      have h2 : ((xInt : ℝ) / 4) / (D : ℝ) = v := by dsimp [v, x]; ring
      exact (div_le_div_of_nonneg_right h1 hD.le).trans_eq h2
    · have h1 := div_le_cdiv xInt h4
      have h2 : ((xInt : ℝ) / 4) / (D : ℝ) = v := by dsimp [v, x]; ring
      exact h2.symm.trans_le (div_le_div_of_nonneg_right h1 hD.le)
  have ht0 : t0.mem (v ^ 0 / ((0 : ℕ).factorial : ℝ)) := by
    simpa [t0, FI.exactZ] using FI.mem_exactZ 1
  have step : ∀ {k : ℕ} {T : FI}, T.mem (v ^ k / (k.factorial : ℝ)) →
      ((T.mul u).smulPosDiv 1 (k + 1 : ℤ)).mem
        (v ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
    intro k T hT
    have h := FI.mem_smulPosDiv (FI.mem_mul hT hu) (p := 1) (q := (k + 1 : ℤ)) (by omega) (by omega)
    have heq : v ^ k / (k.factorial : ℝ) * v * (((1 : ℤ) : ℝ) / ((k + 1 : ℤ) : ℝ)) =
        v ^ (k + 1) / ((k + 1).factorial : ℝ) := by
      rw [pow_succ, Nat.factorial_succ]
      push_cast
      have hf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hf, hk1]
    rwa [heq] at h
  have ht1 : t1.mem (v ^ 1 / ((1 : ℕ).factorial : ℝ)) := step ht0
  have ht2 : t2.mem (v ^ 2 / ((2 : ℕ).factorial : ℝ)) := step ht1
  have ht3 : t3.mem (v ^ 3 / ((3 : ℕ).factorial : ℝ)) := step ht2
  have ht4 : t4.mem (v ^ 4 / ((4 : ℕ).factorial : ℝ)) := step ht3
  have ht5 : t5.mem (v ^ 5 / ((5 : ℕ).factorial : ℝ)) := step ht4
  have ht6 : t6.mem (v ^ 6 / ((6 : ℕ).factorial : ℝ)) := step ht5
  have ht7 : t7.mem (v ^ 7 / ((7 : ℕ).factorial : ℝ)) := step ht6
  have ht8 : t8.mem (v ^ 8 / ((8 : ℕ).factorial : ℝ)) := step ht7
  have ht9 : t9.mem (v ^ 9 / ((9 : ℕ).factorial : ℝ)) := step ht8
  have ht10 : t10.mem (v ^ 10 / ((10 : ℕ).factorial : ℝ)) := step ht9
  have hs9 : s9.mem (v ^ 0 / (Nat.factorial 0 : ℝ) + v ^ 1 / (Nat.factorial 1 : ℝ) +
      v ^ 2 / (Nat.factorial 2 : ℝ) + v ^ 3 / (Nat.factorial 3 : ℝ) +
      v ^ 4 / (Nat.factorial 4 : ℝ) + v ^ 5 / (Nat.factorial 5 : ℝ) +
      v ^ 6 / (Nat.factorial 6 : ℝ) + v ^ 7 / (Nat.factorial 7 : ℝ) +
      v ^ 8 / (Nat.factorial 8 : ℝ) + v ^ 9 / (Nat.factorial 9 : ℝ)) :=
    FI.mem_add (FI.mem_add (FI.mem_add (FI.mem_add (FI.mem_add (FI.mem_add
      (FI.mem_add (FI.mem_add (FI.mem_add ht0 ht1) ht2) ht3) ht4) ht5) ht6) ht7) ht8) ht9
  have hs10 := FI.mem_add hs9 ht10
  have hsum9 : (∑ j ∈ Finset.range 10, v ^ j / (j.factorial : ℝ)) =
      v ^ 0 / (Nat.factorial 0 : ℝ) + v ^ 1 / (Nat.factorial 1 : ℝ) + v ^ 2 / (Nat.factorial 2 : ℝ) +
      v ^ 3 / (Nat.factorial 3 : ℝ) + v ^ 4 / (Nat.factorial 4 : ℝ) + v ^ 5 / (Nat.factorial 5 : ℝ) +
      v ^ 6 / (Nat.factorial 6 : ℝ) + v ^ 7 / (Nat.factorial 7 : ℝ) + v ^ 8 / (Nat.factorial 8 : ℝ) +
      v ^ 9 / (Nat.factorial 9 : ℝ) := by
    simp [Finset.sum_range_succ]
  have hsum10 : (∑ j ∈ Finset.range 11, v ^ j / (j.factorial : ℝ)) =
      (∑ j ∈ Finset.range 10, v ^ j / (j.factorial : ℝ)) + v ^ 10 / (Nat.factorial 10 : ℝ) := by
    rw [Finset.sum_range_succ]
  have heu : eu.mem (Real.exp v) := by
    constructor
    · dsimp [eu]
      rw [Int.cast_max, Int.cast_zero, max_div_pos D_pos.le, zero_div]
      exact max_le (Real.exp_pos v).le (hs9.1.trans (hsum9.symm.trans_le (exp_ge_poly9 hv_le)))
    · dsimp [eu]
      exact (exp_le_poly10 hv_le).trans (by rw [hsum10, hsum9]; exact hs10.2)
  have heu4 := FI.mem_mul (FI.mem_mul heu heu) (FI.mem_mul heu heu)
  have hexp4 : (Real.exp v * Real.exp v) * (Real.exp v * Real.exp v) = Real.exp x := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; dsimp [v]; ring
  rw [hexp4] at heu4
  exact heu4

private def fiExpNeg (I : FI) : FI :=
  seqFI (fiExpPtNeg I.lo) fun a =>
  seqFI (fiExpPtNeg I.hi) fun b =>
  ⟨a.lo, b.hi⟩

private lemma mem_fiExpNeg {I : FI} {x : ℝ} (hx : I.mem x) (hhi : I.hi ≤ 0) :
    (fiExpNeg I).mem (Real.exp x) := by
  unfold fiExpNeg
  simp only [seqFI_eq]
  have hlo : I.lo ≤ 0 := by
    have : (I.lo : ℝ) / (D : ℝ) ≤ (I.hi : ℝ) / (D : ℝ) := hx.1.trans hx.2
    have hle : (I.lo : ℝ) ≤ (I.hi : ℝ) := (div_le_div_iff_of_pos_right D_pos).mp this
    have hhiR : (I.hi : ℝ) ≤ 0 := by exact_mod_cast hhi
    exact_mod_cast (hle.trans hhiR)
  have ha := mem_fiExpPtNeg hlo
  have hb := mem_fiExpPtNeg hhi
  constructor
  · exact ha.1.trans (Real.exp_le_exp.mpr hx.1)
  · exact (Real.exp_le_exp.mpr hx.2).trans hb.2

private lemma log_mem_of_exp_check (m : ℕ) (hm : 0 < m) (lo hi : ℤ)
    (hlo0 : 0 ≤ lo) (hhi0 : 0 ≤ hi)
    (hlo : D ≤ (fiExpPtNeg (-lo)).lo * (m : ℤ))
    (hhi : (fiExpPtNeg (-hi)).hi * (m : ℤ) ≤ D) :
    (⟨lo, hi⟩ : FI).mem (Real.log (m : ℝ)) := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hD := D_pos
  have ha := mem_fiExpPtNeg (xInt := -lo) (by omega)
  have hb := mem_fiExpPtNeg (xInt := -hi) (by omega)
  constructor
  · have h1 : (1 : ℝ) ≤ Real.exp ((-lo : ℤ) / (D : ℝ)) * (m : ℝ) := by
      have hloR : (D : ℝ) ≤ ((fiExpPtNeg (-lo)).lo : ℝ) * (m : ℝ) := by exact_mod_cast hlo
      have hdiv : (1 : ℝ) ≤ (((fiExpPtNeg (-lo)).lo : ℝ) / (D : ℝ)) * (m : ℝ) := by
        rw [div_mul_eq_mul_div, one_le_div hD]; exact hloR
      exact hdiv.trans (mul_le_mul_of_nonneg_right ha.1 hmR.le)
    have h2 : Real.exp ((lo : ℝ) / (D : ℝ)) ≤ (m : ℝ) := by
      have hneg : ((-lo : ℤ) : ℝ) / (D : ℝ) = -((lo : ℝ) / (D : ℝ)) := by push_cast; ring
      rw [hneg, Real.exp_neg] at h1
      have hep := Real.exp_pos ((lo : ℝ) / (D : ℝ))
      have := mul_le_mul_of_nonneg_left h1 hep.le
      rw [mul_one, ← mul_assoc, mul_inv_cancel₀ hep.ne', one_mul] at this
      exact this
    exact (Real.le_log_iff_exp_le hmR).mpr h2
  · have h1 : Real.exp ((-hi : ℤ) / (D : ℝ)) * (m : ℝ) ≤ (1 : ℝ) := by
      have hhiR : ((fiExpPtNeg (-hi)).hi : ℝ) * (m : ℝ) ≤ (D : ℝ) := by exact_mod_cast hhi
      have hdiv : (((fiExpPtNeg (-hi)).hi : ℝ) / (D : ℝ)) * (m : ℝ) ≤ (1 : ℝ) := by
        rw [div_mul_eq_mul_div, div_le_one hD]; exact hhiR
      exact (mul_le_mul_of_nonneg_right hb.2 hmR.le).trans hdiv
    have h2 : (m : ℝ) ≤ Real.exp ((hi : ℝ) / (D : ℝ)) := by
      have hneg : ((-hi : ℤ) : ℝ) / (D : ℝ) = -((hi : ℝ) / (D : ℝ)) := by push_cast; ring
      rw [hneg, Real.exp_neg] at h1
      have hep := Real.exp_pos ((hi : ℝ) / (D : ℝ))
      have := mul_le_mul_of_nonneg_left h1 hep.le
      rw [mul_one, ← mul_assoc, mul_inv_cancel₀ hep.ne', one_mul] at this
      exact this
    exact (Real.log_le_iff_le_exp hmR).mpr h2

private def logTab (m : ℕ) : FI :=
  match m with
  | 2 => ⟨726792, 726844⟩
  | 3 => ⟨1151948, 1152004⟩
  | 4 => ⟨1453608, 1453664⟩
  | 5 => ⟨1687576, 1687656⟩
  | 6 => ⟨1878768, 1878836⟩
  | 7 => ⟨2040392, 2040480⟩
  | _ => ⟨0, 0⟩

private theorem logTab_check_ok :
    (D ≤ (fiExpPtNeg (-726792)).lo * 2 ∧ (fiExpPtNeg (-726844)).hi * 2 ≤ D) ∧
    (D ≤ (fiExpPtNeg (-1151948)).lo * 3 ∧ (fiExpPtNeg (-1152004)).hi * 3 ≤ D) ∧
    (D ≤ (fiExpPtNeg (-1453608)).lo * 4 ∧ (fiExpPtNeg (-1453664)).hi * 4 ≤ D) ∧
    (D ≤ (fiExpPtNeg (-1687576)).lo * 5 ∧ (fiExpPtNeg (-1687656)).hi * 5 ≤ D) ∧
    (D ≤ (fiExpPtNeg (-1878768)).lo * 6 ∧ (fiExpPtNeg (-1878836)).hi * 6 ≤ D) ∧
    (D ≤ (fiExpPtNeg (-2040392)).lo * 7 ∧ (fiExpPtNeg (-2040480)).hi * 7 ≤ D) := by
  decide +kernel

private lemma mem_logTab {m : ℕ} (hm2 : 2 ≤ m) (hm7 : m ≤ 7) :
    (logTab m).mem (Real.log (m : ℝ)) := by
  obtain ⟨h2, h3, h4, h5, h6, h7⟩ := logTab_check_ok
  interval_cases m
  · exact log_mem_of_exp_check 2 (by omega) 726792 726844 (by omega) (by omega) h2.1 h2.2
  · exact log_mem_of_exp_check 3 (by omega) 1151948 1152004 (by omega) (by omega) h3.1 h3.2
  · exact log_mem_of_exp_check 4 (by omega) 1453608 1453664 (by omega) (by omega) h4.1 h4.2
  · exact log_mem_of_exp_check 5 (by omega) 1687576 1687656 (by omega) (by omega) h5.1 h5.2
  · exact log_mem_of_exp_check 6 (by omega) 1878768 1878836 (by omega) (by omega) h6.1 h6.2
  · exact log_mem_of_exp_check 7 (by omega) 2040392 2040480 (by omega) (by omega) h7.1 h7.2

private def piHalfFI : FI := ⟨1647099, 1647100⟩

private lemma mem_piHalfFI : piHalfFI.mem (Real.pi / 2) := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  constructor <;> (dsimp [piHalfFI]; norm_num; linarith)

private def fiCosSinPt (rFI : FI) : FI × FI :=
  seqFI rFI fun rFI =>
  seqFI (rFI.mul rFI) fun r2 =>
  seqFI (r2.mul rFI) fun r3 =>
  seqFI (r2.mul r2) fun r4 =>
  seqFI (r4.mul rFI) fun r5 =>
  seqFI (r4.mul r2) fun r6 =>
  seqFI (r6.mul rFI) fun r7 =>
  seqFI (r4.mul r4) fun r8 =>
  seqFI (r8.mul rFI) fun r9 =>
  let c := (((FI.exactZ 1 |>.sub (r2.smulPosDiv 1 2)).add (r4.smulPosDiv 1 24)).sub
      (r6.smulPosDiv 1 720)).add (r8.smulPosDiv 1 40320)
  let s := (((rFI.sub (r3.smulPosDiv 1 6)).add (r5.smulPosDiv 1 120)).sub
      (r7.smulPosDiv 1 5040)).add (r9.smulPosDiv 1 362880)
  (c.inflate 1, s.inflate 1)

private lemma mem_fiCosSinPt {rFI : FI} {r : ℝ} (hr : rFI.mem r)
    (hlo : -D ≤ rFI.lo) (hhi : rFI.hi ≤ D) :
    (fiCosSinPt rFI).1.mem (Real.cos r) ∧ (fiCosSinPt rFI).2.mem (Real.sin r) := by
  unfold fiCosSinPt
  simp only [seqFI_eq]
  have hD := D_pos
  have habs : |r| ≤ 1 := by
    rw [abs_le]
    have h1 : (-1 : ℝ) ≤ (rFI.lo : ℝ) / (D : ℝ) := by
      have : (-D : ℝ) ≤ (rFI.lo : ℝ) := by exact_mod_cast hlo
      rw [le_div_iff₀ hD]; linarith
    have h2 : (rFI.hi : ℝ) / (D : ℝ) ≤ 1 := by
      have : (rFI.hi : ℝ) ≤ (D : ℝ) := by exact_mod_cast hhi
      rw [div_le_iff₀ hD]; linarith
    exact ⟨h1.trans hr.1, hr.2.trans h2⟩
  have hr2 : (rFI.mul rFI).mem (r ^ 2) := by simpa [sq] using FI.mem_mul hr hr
  have hr3 : ((rFI.mul rFI).mul rFI).mem (r ^ 3) := by
    have h := FI.mem_mul hr2 hr; rwa [show r ^ 2 * r = r ^ 3 by ring] at h
  have hr4 : ((rFI.mul rFI).mul (rFI.mul rFI)).mem (r ^ 4) := by
    have h := FI.mem_mul hr2 hr2; rwa [show r ^ 2 * r ^ 2 = r ^ 4 by ring] at h
  have hr5 : (((rFI.mul rFI).mul (rFI.mul rFI)).mul rFI).mem (r ^ 5) := by
    have h := FI.mem_mul hr4 hr; rwa [show r ^ 4 * r = r ^ 5 by ring] at h
  have hr6 : (((rFI.mul rFI).mul (rFI.mul rFI)).mul (rFI.mul rFI)).mem (r ^ 6) := by
    have h := FI.mem_mul hr4 hr2; rwa [show r ^ 4 * r ^ 2 = r ^ 6 by ring] at h
  have hr7 : ((((rFI.mul rFI).mul (rFI.mul rFI)).mul (rFI.mul rFI)).mul rFI).mem (r ^ 7) := by
    have h := FI.mem_mul hr6 hr; rwa [show r ^ 6 * r = r ^ 7 by ring] at h
  have hr8 : (((rFI.mul rFI).mul (rFI.mul rFI)).mul ((rFI.mul rFI).mul (rFI.mul rFI))).mem (r ^ 8) := by
    have h := FI.mem_mul hr4 hr4; rwa [show r ^ 4 * r ^ 4 = r ^ 8 by ring] at h
  have hr9 : ((((rFI.mul rFI).mul (rFI.mul rFI)).mul ((rFI.mul rFI).mul (rFI.mul rFI))).mul rFI).mem (r ^ 9) := by
    have h := FI.mem_mul hr8 hr; rwa [show r ^ 8 * r = r ^ 9 by ring] at h
  have hcpoly : ((((FI.exactZ 1 |>.sub ((rFI.mul rFI).smulPosDiv 1 2)).add
      (((rFI.mul rFI).mul (rFI.mul rFI)).smulPosDiv 1 24)).sub
      ((((rFI.mul rFI).mul (rFI.mul rFI)).mul (rFI.mul rFI)).smulPosDiv 1 720)).add
      ((((rFI.mul rFI).mul (rFI.mul rFI)).mul ((rFI.mul rFI).mul (rFI.mul rFI))).smulPosDiv 1 40320)).mem
      (1 - r ^ 2 / 2 + r ^ 4 / 24 - r ^ 6 / 720 + r ^ 8 / 40320) := by
    have h1 := FI.mem_exactZ 1
    have h2 := FI.mem_smulPosDiv hr2 (p := 1) (q := 2) (by decide) (by decide)
    have h4 := FI.mem_smulPosDiv hr4 (p := 1) (q := 24) (by decide) (by decide)
    have h6 := FI.mem_smulPosDiv hr6 (p := 1) (q := 720) (by decide) (by decide)
    have h8 := FI.mem_smulPosDiv hr8 (p := 1) (q := 40320) (by decide) (by decide)
    have hcomb := FI.mem_add (FI.mem_sub (FI.mem_add (FI.mem_sub h1 h2) h4) h6) h8
    have heq : (1 : ℝ) - r ^ 2 * ((1 : ℝ) / 2) + r ^ 4 * ((1 : ℝ) / 24) -
        r ^ 6 * ((1 : ℝ) / 720) + r ^ 8 * ((1 : ℝ) / 40320) =
        1 - r ^ 2 / 2 + r ^ 4 / 24 - r ^ 6 / 720 + r ^ 8 / 40320 := by ring
    push_cast at hcomb
    rwa [heq] at hcomb
  have hspoly : ((((rFI.sub (((rFI.mul rFI).mul rFI).smulPosDiv 1 6)).add
      ((((rFI.mul rFI).mul (rFI.mul rFI)).mul rFI).smulPosDiv 1 120)).sub
      (((((rFI.mul rFI).mul (rFI.mul rFI)).mul (rFI.mul rFI)).mul rFI).smulPosDiv 1 5040)).add
      (((((rFI.mul rFI).mul (rFI.mul rFI)).mul ((rFI.mul rFI).mul (rFI.mul rFI))).mul rFI).smulPosDiv 1 362880)).mem
      (r - r ^ 3 / 6 + r ^ 5 / 120 - r ^ 7 / 5040 + r ^ 9 / 362880) := by
    have h3 := FI.mem_smulPosDiv hr3 (p := 1) (q := 6) (by decide) (by decide)
    have h5 := FI.mem_smulPosDiv hr5 (p := 1) (q := 120) (by decide) (by decide)
    have h7 := FI.mem_smulPosDiv hr7 (p := 1) (q := 5040) (by decide) (by decide)
    have h9 := FI.mem_smulPosDiv hr9 (p := 1) (q := 362880) (by decide) (by decide)
    have hcomb := FI.mem_add (FI.mem_sub (FI.mem_add (FI.mem_sub hr h3) h5) h7) h9
    have heq : r - r ^ 3 * ((1 : ℝ) / 6) + r ^ 5 * ((1 : ℝ) / 120) -
        r ^ 7 * ((1 : ℝ) / 5040) + r ^ 9 * ((1 : ℝ) / 362880) =
        r - r ^ 3 / 6 + r ^ 5 / 120 - r ^ 7 / 5040 + r ^ 9 / 362880 := by ring
    push_cast at hcomb
    rwa [heq] at hcomb
  refine ⟨?_, ?_⟩
  · exact FI.mem_inflate hcpoly (by simpa using cos_taylor8_err habs)
  · exact FI.mem_inflate hspoly (by simpa using sin_taylor9_err habs)

private def fiCosSinOpt (th : FI) : Option (FI × FI) :=
  seqFI th fun th =>
  seqZ (fdiv (th.lo + th.hi) 2) fun midInt =>
  seqZ (max (midInt - th.lo) (th.hi - midInt)) fun radInt =>
  seqZ (fdiv (midInt + 823550) 1647100) fun q =>
  seqFI ((⟨midInt, midInt⟩ : FI).sub (piHalfFI.smulInt q)) fun rFI =>
  if -D ≤ rFI.lo && rFI.hi ≤ D then
    match fiCosSinPt rFI with
    | (cm, sm) =>
      seqFI cm fun cm => seqFI sm fun sm =>
      let qm := q % 4
      let (c0, s0) :=
        if qm == 0 then (cm, sm)
        else if qm == 1 then (sm.neg, cm)
        else if qm == 2 then (cm.neg, sm.neg)
        else (sm, cm.neg)
      seqFI c0 fun c0 => seqFI s0 fun s0 =>
      seqZ (cdiv (radInt * radInt) (2 * D)) fun radSqHalf =>
      seqFI ⟨D - radSqHalf, D⟩ fun cd =>
      seqFI ⟨-radInt, radInt⟩ fun sd =>
      some ((c0.mul cd).sub (s0.mul sd), (s0.mul cd).add (c0.mul sd))
  else
    none

private lemma cos_sin_add_int_mul_pi_div_two (r : ℝ) (q : ℤ) :
    (q % 4 = 0 → Real.cos (r + (q : ℝ) * (Real.pi / 2)) = Real.cos r ∧
                 Real.sin (r + (q : ℝ) * (Real.pi / 2)) = Real.sin r) ∧
    (q % 4 = 1 → Real.cos (r + (q : ℝ) * (Real.pi / 2)) = -Real.sin r ∧
                 Real.sin (r + (q : ℝ) * (Real.pi / 2)) = Real.cos r) ∧
    (q % 4 = 2 → Real.cos (r + (q : ℝ) * (Real.pi / 2)) = -Real.cos r ∧
                 Real.sin (r + (q : ℝ) * (Real.pi / 2)) = -Real.sin r) ∧
    (q % 4 = 3 → Real.cos (r + (q : ℝ) * (Real.pi / 2)) = Real.sin r ∧
                 Real.sin (r + (q : ℝ) * (Real.pi / 2)) = -Real.cos r) := by
  have hdiv : (q : ℝ) * (Real.pi / 2) = ((q % 4 : ℤ) : ℝ) * (Real.pi / 2) + ((q / 4 : ℤ) : ℝ) * (2 * Real.pi) := by
    have hq : q = 4 * (q / 4) + q % 4 := (Int.mul_ediv_add_emod q 4).symm
    have hqR : (q : ℝ) = 4 * ((q / 4 : ℤ) : ℝ) + ((q % 4 : ℤ) : ℝ) := by exact_mod_cast hq
    rw [hqR]; ring
  have hcos_shift : ∀ a : ℝ, Real.cos (a + ((q / 4 : ℤ) : ℝ) * (2 * Real.pi)) = Real.cos a :=
    fun a => Real.cos_add_int_mul_two_pi a (q / 4)
  have hsin_shift : ∀ a : ℝ, Real.sin (a + ((q / 4 : ℤ) : ℝ) * (2 * Real.pi)) = Real.sin a :=
    fun a => Real.sin_add_int_mul_two_pi a (q / 4)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h0
    rw [hdiv, ← add_assoc, hcos_shift, hsin_shift, h0]
    simp
  · intro h1
    rw [hdiv, ← add_assoc, hcos_shift, hsin_shift, h1]
    simp [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  · intro h2
    rw [hdiv, ← add_assoc, hcos_shift, hsin_shift, h2]
    have : r + ((2 : ℤ) : ℝ) * (Real.pi / 2) = r + Real.pi := by push_cast; ring
    rw [this, Real.cos_add_pi, Real.sin_add_pi]
    exact ⟨rfl, rfl⟩
  · intro h3
    rw [hdiv, ← add_assoc, hcos_shift, hsin_shift, h3]
    have : r + ((3 : ℤ) : ℝ) * (Real.pi / 2) = (r + Real.pi) + Real.pi / 2 := by push_cast; ring
    rw [this, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.cos_add_pi, Real.sin_add_pi]
    exact ⟨by ring, by ring⟩

private lemma mem_fiCosSinOpt {th : FI} {x : ℝ} {cFI sFI : FI}
    (hx : th.mem x) (hopt : fiCosSinOpt th = some (cFI, sFI)) :
    cFI.mem (Real.cos x) ∧ sFI.mem (Real.sin x) := by
  unfold fiCosSinOpt at hopt
  simp only [seqFI_eq, seqZ_eq] at hopt
  set midInt := fdiv (th.lo + th.hi) 2
  set radInt := max (midInt - th.lo) (th.hi - midInt)
  set q := fdiv (midInt + 823550) 1647100
  set rFI := (⟨midInt, midInt⟩ : FI).sub (piHalfFI.smulInt q)
  by_cases hcond : (-D ≤ rFI.lo && rFI.hi ≤ D) = true
  · rw [if_pos hcond] at hopt
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    obtain ⟨hlo, hhi⟩ := hcond
    set mid : ℝ := (midInt : ℝ) / (D : ℝ)
    set r : ℝ := mid - (q : ℝ) * (Real.pi / 2)
    have hmid_mem : (⟨midInt, midInt⟩ : FI).mem mid := ⟨le_rfl, le_rfl⟩
    have hr_mem : rFI.mem r := FI.mem_sub hmid_mem (FI.mem_smulInt mem_piHalfFI q)
    have ⟨hcm, hsm⟩ := mem_fiCosSinPt hr_mem hlo hhi
    have hrot := cos_sin_add_int_mul_pi_div_two r q
    have hmid_eq : r + (q : ℝ) * (Real.pi / 2) = mid := by dsimp [r]; ring
    have hqm_range : 0 ≤ q % 4 ∧ q % 4 < 4 := ⟨Int.emod_nonneg q (by decide), Int.emod_lt_of_pos q (by decide)⟩
    set δ : ℝ := x - mid
    have hδ_abs : |δ| ≤ (radInt : ℝ) / (D : ℝ) := by
      rw [abs_le]
      have h1 : ((midInt - th.lo : ℤ) : ℝ) ≤ (radInt : ℝ) := by exact_mod_cast le_max_left (midInt - th.lo) (th.hi - midInt)
      have h2 : ((th.hi - midInt : ℤ) : ℝ) ≤ (radInt : ℝ) := by exact_mod_cast le_max_right (midInt - th.lo) (th.hi - midInt)
      push_cast at h1 h2
      have hD := D_pos
      constructor
      · have : -(radInt : ℝ) / (D : ℝ) ≤ (th.lo : ℝ) / (D : ℝ) - mid := by
          dsimp [mid]; rw [← sub_div]; exact div_le_div_of_nonneg_right (by linarith) hD.le
        linarith [hx.1]
      · have : (th.hi : ℝ) / (D : ℝ) - mid ≤ (radInt : ℝ) / (D : ℝ) := by
          dsimp [mid]; rw [← sub_div]; exact div_le_div_of_nonneg_right (by linarith) hD.le
        linarith [hx.2]
    set cd : FI := ⟨D - cdiv (radInt * radInt) (2 * D), D⟩
    set sd : FI := ⟨-radInt, radInt⟩
    have hcd : cd.mem (Real.cos δ) := by
      have hD := D_pos
      constructor
      · have h1 := cos_ge_one_sub_sq_div_two δ
        have hδ2 : δ ^ 2 ≤ ((radInt : ℝ) / (D : ℝ)) ^ 2 := by
          rw [← sq_abs δ]; exact pow_le_pow_left₀ (abs_nonneg δ) hδ_abs 2
        have hcdiv := div_le_cdiv (radInt * radInt) (by decide : (0 : ℤ) < 2 * D)
        have hcdiv' : ((radInt : ℝ) / (D : ℝ)) ^ 2 / 2 ≤ ((cdiv (radInt * radInt) (2 * D) : ℤ) : ℝ) / (D : ℝ) := by
          have heq : ((radInt : ℝ) / (D : ℝ)) ^ 2 / 2 = (((radInt * radInt : ℤ) : ℝ) / ((2 * D : ℤ) : ℝ)) / (D : ℝ) := by
            push_cast; ring
          rw [heq]
          exact div_le_div_of_nonneg_right hcdiv hD.le
        have hsub : ((D - cdiv (radInt * radInt) (2 * D) : ℤ) : ℝ) / (D : ℝ) =
            1 - ((cdiv (radInt * radInt) (2 * D) : ℤ) : ℝ) / (D : ℝ) := by
          push_cast; field_simp [hD.ne']
        dsimp [cd]; rw [hsub]
        linarith
      · have : (D : ℝ) / (D : ℝ) = 1 := div_self hD.ne'
        dsimp [cd]; rw [this]; exact Real.cos_le_one δ
    have hsd : sd.mem (Real.sin δ) := by
      have hsin := Real.abs_sin_le_abs (x := δ)
      have hle := hsin.trans hδ_abs
      have habs := abs_le.mp hle
      constructor
      · simp only [sd, Int.cast_neg, neg_div]; exact habs.1
      · exact habs.2
    have hx_eq : x = mid + δ := by dsimp [δ]; ring
    have finish : ∀ {c0 s0 : FI}, c0.mem (Real.cos mid) → s0.mem (Real.sin mid) →
        ((c0.mul cd).sub (s0.mul sd)).mem (Real.cos x) ∧
        ((s0.mul cd).add (c0.mul sd)).mem (Real.sin x) := by
      intro c0 s0 hc0 hs0
      have h1 := FI.mem_sub (FI.mem_mul hc0 hcd) (FI.mem_mul hs0 hsd)
      have h2 := FI.mem_add (FI.mem_mul hs0 hcd) (FI.mem_mul hc0 hsd)
      rw [← Real.cos_add, ← hx_eq] at h1
      have hsin_add : Real.sin mid * Real.cos δ + Real.cos mid * Real.sin δ = Real.sin x := by
        rw [hx_eq, Real.sin_add]
      rw [hsin_add] at h2
      exact ⟨h1, h2⟩
    have hcases : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
    rcases hcases with h0 | h1 | h2 | h3
    · simp only [h0, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hopt
      obtain ⟨rfl, rfl⟩ := hopt
      have ⟨hc, hs⟩ := hrot.1 h0; rw [hmid_eq] at hc hs
      exact finish (hc ▸ hcm) (hs ▸ hsm)
    · simp only [h1, beq_iff_eq, show (1 : ℤ) ≠ 0 by decide, ↓reduceIte, beq_self_eq_true,
        Option.some.injEq, Prod.mk.injEq] at hopt
      obtain ⟨rfl, rfl⟩ := hopt
      have ⟨hc, hs⟩ := hrot.2.1 h1; rw [hmid_eq] at hc hs
      exact finish (hc ▸ FI.mem_neg hsm) (hs ▸ hcm)
    · simp only [h2, beq_iff_eq, show (2 : ℤ) ≠ 0 by decide, show (2 : ℤ) ≠ 1 by decide,
        ↓reduceIte, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hopt
      obtain ⟨rfl, rfl⟩ := hopt
      have ⟨hc, hs⟩ := hrot.2.2.1 h2; rw [hmid_eq] at hc hs
      exact finish (hc ▸ FI.mem_neg hcm) (hs ▸ FI.mem_neg hsm)
    · simp only [h3, beq_iff_eq, show (3 : ℤ) ≠ 0 by decide, show (3 : ℤ) ≠ 1 by decide,
        show (3 : ℤ) ≠ 2 by decide, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hopt
      obtain ⟨rfl, rfl⟩ := hopt
      have ⟨hc, hs⟩ := hrot.2.2.2 h3; rw [hmid_eq] at hc hs
      exact finish (hc ▸ hsm) (hs ▸ FI.mem_neg hcm)
  · rw [if_neg hcond] at hopt; simp at hopt

/- Part 5: Complex fixed-point interval arithmetic `FCI` and `n^(-s)` -/

private structure FCI where
  re : FI
  im : FI

private def seqFCI {α : Type} (S : FCI) (k : FCI → α) : α :=
  match S with
  | ⟨r, i⟩ => seqFI r fun r' => seqFI i fun i' => k ⟨r', i'⟩

private lemma seqFCI_eq {α : Type} (S : FCI) (k : FCI → α) : seqFCI S k = k S := by
  cases S with
  | mk r i => simp only [seqFCI, seqFI_eq]

private def FCI.mem (S : FCI) (z : ℂ) : Prop :=
  S.re.mem z.re ∧ S.im.mem z.im

private def FCI.exactZ (n : ℤ) : FCI := ⟨FI.exactZ n, FI.exactZ 0⟩

private lemma FCI.mem_exactZ (n : ℤ) : (FCI.exactZ n).mem (n : ℂ) := by
  constructor
  · simpa [FCI.exactZ] using FI.mem_exactZ n
  · simpa [FCI.exactZ] using FI.mem_exactZ 0

private def FCI.add (A B : FCI) : FCI := ⟨A.re.add B.re, A.im.add B.im⟩

private lemma FCI.mem_add {A B : FCI} {z w : ℂ} (hz : A.mem z) (hw : B.mem w) :
    (A.add B).mem (z + w) :=
  ⟨FI.mem_add hz.1 hw.1, FI.mem_add hz.2 hw.2⟩

private def FCI.sub (A B : FCI) : FCI := ⟨A.re.sub B.re, A.im.sub B.im⟩

private lemma FCI.mem_sub {A B : FCI} {z w : ℂ} (hz : A.mem z) (hw : B.mem w) :
    (A.sub B).mem (z - w) :=
  ⟨FI.mem_sub hz.1 hw.1, FI.mem_sub hz.2 hw.2⟩

private def FCI.mul (A B : FCI) : FCI :=
  seqFCI A fun A => seqFCI B fun B =>
  ⟨(A.re.mul B.re).sub (A.im.mul B.im), (A.re.mul B.im).add (A.im.mul B.re)⟩

private lemma FCI.mem_mul {A B : FCI} {z w : ℂ} (hz : A.mem z) (hw : B.mem w) :
    (A.mul B).mem (z * w) := by
  unfold FCI.mul
  simp only [seqFCI_eq]
  exact ⟨FI.mem_sub (FI.mem_mul hz.1 hw.1) (FI.mem_mul hz.2 hw.2),
    FI.mem_add (FI.mem_mul hz.1 hw.2) (FI.mem_mul hz.2 hw.1)⟩

private def FCI.smulPosDiv (A : FCI) (p q : ℤ) : FCI :=
  ⟨A.re.smulPosDiv p q, A.im.smulPosDiv p q⟩

private lemma FCI.mem_smulPosDiv {A : FCI} {z : ℂ} (hz : A.mem z) {p q : ℤ}
    (hp : 0 ≤ p) (hq : 0 < q) :
    (A.smulPosDiv p q).mem (z * (((p : ℝ) / (q : ℝ) : ℝ) : ℂ)) := by
  constructor
  · simpa [FCI.smulPosDiv, Complex.mul_re] using FI.mem_smulPosDiv hz.1 hp hq
  · simpa [FCI.smulPosDiv, Complex.mul_im] using FI.mem_smulPosDiv hz.2 hp hq

private def FCI.inflate (A : FCI) (e : ℤ) : FCI := ⟨A.re.inflate e, A.im.inflate e⟩

private lemma FCI.mem_inflate {A : FCI} {z w : ℂ} {e : ℤ} (hz : A.mem z)
    (hnorm : ‖w - z‖ ≤ (e : ℝ) / (D : ℝ)) : (A.inflate e).mem w :=
  ⟨FI.mem_inflate hz.1 ((Complex.abs_re_le_norm (w - z)).trans hnorm),
   FI.mem_inflate hz.2 ((Complex.abs_im_le_norm (w - z)).trans hnorm)⟩

private def FCI.awayFromZero (A : FCI) : Bool :=
  (0 < A.re.lo) || (A.re.hi < 0) || (0 < A.im.lo) || (A.im.hi < 0)

private lemma FCI.ne_zero_of_awayFromZero {A : FCI} {z : ℂ} (hz : A.mem z)
    (h : A.awayFromZero = true) : z ≠ 0 := by
  intro hz0
  rw [hz0] at hz
  simp only [FCI.mem, FI.mem, Complex.zero_re, Complex.zero_im] at hz
  unfold FCI.awayFromZero at h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  have hD := D_pos
  rcases h with ((h1 | h2) | h3) | h4
  · have : (0 : ℝ) < (A.re.lo : ℝ) / (D : ℝ) := div_pos (by exact_mod_cast h1) hD
    linarith [hz.1.1]
  · have : (A.re.hi : ℝ) / (D : ℝ) < 0 := div_neg_of_neg_of_pos (by exact_mod_cast h2) hD
    linarith [hz.1.2]
  · have : (0 : ℝ) < (A.im.lo : ℝ) / (D : ℝ) := div_pos (by exact_mod_cast h3) hD
    linarith [hz.2.1]
  · have : (A.im.hi : ℝ) / (D : ℝ) < 0 := div_neg_of_neg_of_pos (by exact_mod_cast h4) hD
    linarith [hz.2.2]

private def fciCpowNegOpt (n : ℕ) (S : FCI) : Option FCI :=
  seqFI (logTab n) fun ln =>
  seqFI (S.re.mul ln).neg fun eArg =>
  if eArg.hi ≤ 0 then
    seqFI (fiExpNeg eArg) fun r =>
    seqFI (S.im.mul ln) fun th =>
    match fiCosSinOpt th with
    | some (c, s) => seqFI c fun c => seqFI s fun s => some ⟨r.mul c, (r.mul s).neg⟩
    | none => none
  else
    none

private lemma mem_fciCpowNegOpt {n : ℕ} (hn2 : 2 ≤ n) (hn7 : n ≤ 7)
    {S : FCI} {s : ℂ} (hS : S.mem s) {R : FCI}
    (hopt : fciCpowNegOpt n S = some R) :
    R.mem ((n : ℂ) ^ (-s)) := by
  unfold fciCpowNegOpt at hopt
  simp only [seqFI_eq] at hopt
  split_ifs at hopt with hhi
  cases hcs : fiCosSinOpt (S.im.mul (logTab n)) with
  | none => rw [hcs] at hopt; simp at hopt
  | some p =>
    rw [hcs] at hopt
    injection hopt with hR
    rw [← hR]
    have hln : (logTab n).mem (Real.log (n : ℝ)) := mem_logTab hn2 hn7
    have heArg : (S.re.mul (logTab n)).neg.mem (-(s.re * Real.log (n : ℝ))) :=
      FI.mem_neg (FI.mem_mul hS.1 hln)
    have hr : (fiExpNeg (S.re.mul (logTab n)).neg).mem (Real.exp (-(s.re * Real.log (n : ℝ)))) :=
      mem_fiExpNeg heArg hhi
    have hth : (S.im.mul (logTab n)).mem (s.im * Real.log (n : ℝ)) := FI.mem_mul hS.2 hln
    have ⟨hc, hs⟩ := mem_fiCosSinOpt hth hcs
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hcpow : (n : ℂ) ^ (-s) =
        Complex.exp (↑(-(s.re * Real.log (n : ℝ))) + ↑(-(s.im * Real.log (n : ℝ))) * Complex.I) := by
      rw [Complex.cpow_def_of_ne_zero hn0]
      have hlog : Complex.log (n : ℂ) = ((Real.log (n : ℝ) : ℝ) : ℂ) := by
        rw [show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_log hnR.le]
      rw [hlog]
      congr 1
      apply Complex.ext <;> simp <;> ring
    have hexp : (n : ℂ) ^ (-s) =
        ((Real.exp (-(s.re * Real.log (n : ℝ))) : ℝ) : ℂ) *
        (((Real.cos (s.im * Real.log (n : ℝ)) : ℝ) : ℂ) +
         ((-Real.sin (s.im * Real.log (n : ℝ)) : ℝ) : ℂ) * Complex.I) := by
      rw [hcpow, Complex.exp_add, Complex.exp_ofReal_mul_I, ← Complex.ofReal_exp,
        Real.cos_neg, Real.sin_neg]
    have hre : ((n : ℂ) ^ (-s)).re =
        Real.exp (-(s.re * Real.log (n : ℝ))) * Real.cos (s.im * Real.log (n : ℝ)) := by
      rw [hexp]
      simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have him : ((n : ℂ) ^ (-s)).im =
        -(Real.exp (-(s.re * Real.log (n : ℝ))) * Real.sin (s.im * Real.log (n : ℝ))) := by
      rw [hexp]
      simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    exact ⟨by rw [hre]; exact FI.mem_mul hr hc, by rw [him]; exact FI.mem_neg (FI.mem_mul hr hs)⟩

private def sumCpowOpt (S : FCI) : ℕ → Option FCI
  | 0 => some (FCI.exactZ 0)
  | 1 => some (FCI.exactZ 0)
  | 2 => some (FCI.exactZ 1)
  | n + 1 =>
    match sumCpowOpt S n, fciCpowNegOpt n S with
    | some acc, some t => some (acc.add t)
    | _, _ => none

private lemma mem_sumCpowOpt {S : FCI} {s : ℂ} (hS : S.mem s) (hs0 : s ≠ 0) :
    ∀ {N : ℕ} {R : FCI}, N ≤ 8 → sumCpowOpt S N = some R →
      R.mem (∑ i ∈ Finset.range N, (i : ℂ) ^ (-s))
  | 0, R, _, hopt => by
    simp [sumCpowOpt] at hopt
    rw [← hopt]
    simpa using FCI.mem_exactZ 0
  | 1, R, _, hopt => by
    simp [sumCpowOpt] at hopt
    rw [← hopt, Finset.sum_range_one]
    simp [Complex.zero_cpow (neg_ne_zero.mpr hs0)]
    simpa using FCI.mem_exactZ 0
  | 2, R, _, hopt => by
    simp [sumCpowOpt] at hopt
    rw [← hopt, Finset.sum_range_succ, Finset.sum_range_one]
    simp [Complex.zero_cpow (neg_ne_zero.mpr hs0)]
    simpa using FCI.mem_exactZ 1
  | n + 3, R, hN8, hopt => by
    change (match sumCpowOpt S (n + 2), fciCpowNegOpt (n + 2) S with
      | some acc, some t => some (acc.add t)
      | _, _ => none) = some R at hopt
    cases h1 : sumCpowOpt S (n + 2) with
    | none => rw [h1] at hopt; simp at hopt
    | some acc =>
      rw [h1] at hopt
      cases h2 : fciCpowNegOpt (n + 2) S with
      | none => rw [h2] at hopt; simp at hopt
      | some t =>
        rw [h2] at hopt
        injection hopt with hR
        rw [← hR, Finset.sum_range_succ]
        have hacc := mem_sumCpowOpt hS hs0 (N := n + 2) (by omega) h1
        have ht := mem_fciCpowNegOpt (n := n + 2) (by omega) (by omega) hS h2
        exact FCI.mem_add hacc ht

/- Part 6: Rigorous integer EM4 error bound and box verifier -/

private def normCeil (reHi imHi : ℤ) : ℤ :=
  seqZ (max reHi imHi) fun M =>
  seqZ (min reHi imHi) fun m =>
  if 0 < M then M + cdiv (m * m) (2 * M) else 0

private lemma normCeil_nonneg (reHi imHi : ℤ) : 0 ≤ normCeil reHi imHi := by
  unfold normCeil
  simp only [seqZ_eq]
  split_ifs with hM
  · have h2M : 0 < 2 * max reHi imHi := by omega
    have hc := div_le_cdiv (min reHi imHi * min reHi imHi) h2M
    have hnn : (0 : ℝ) ≤ ((min reHi imHi * min reHi imHi : ℤ) : ℝ) / ((2 * max reHi imHi : ℤ) : ℝ) := by
      have : (0 : ℝ) ≤ ((min reHi imHi : ℝ)) ^ 2 := sq_nonneg _
      have h2MR : (0 : ℝ) < ((2 * max reHi imHi : ℤ) : ℝ) := by exact_mod_cast h2M
      have heq : ((min reHi imHi * min reHi imHi : ℤ) : ℝ) = ((min reHi imHi : ℝ)) ^ 2 := by push_cast; ring
      rw [heq]; exact div_nonneg this h2MR.le
    have hc0 : (0 : ℤ) ≤ cdiv (min reHi imHi * min reHi imHi) (2 * max reHi imHi) := by
      exact_mod_cast (hnn.trans hc)
    omega
  · exact le_rfl

private lemma norm_le_normCeil {z : ℂ} {reHi imHi : ℤ}
    (hre0 : 0 ≤ z.re) (hre : z.re ≤ (reHi : ℝ) / (D : ℝ))
    (him : |z.im| ≤ (imHi : ℝ) / (D : ℝ)) :
    ‖z‖ ≤ (normCeil reHi imHi : ℝ) / (D : ℝ) := by
  have hD := D_pos
  have hreHi : 0 ≤ reHi := by
    have h0 : (0 : ℝ) ≤ (reHi : ℝ) / (D : ℝ) := hre0.trans hre
    have h1 : (0 : ℝ) ≤ (reHi : ℝ) := by
      have := mul_nonneg h0 hD.le
      rwa [div_mul_cancel₀ _ hD.ne'] at this
    exact_mod_cast h1
  have himHi : 0 ≤ imHi := by
    have h0 : (0 : ℝ) ≤ (imHi : ℝ) / (D : ℝ) := (abs_nonneg _).trans him
    have h1 : (0 : ℝ) ≤ (imHi : ℝ) := by
      have := mul_nonneg h0 hD.le
      rwa [div_mul_cancel₀ _ hD.ne'] at this
    exact_mod_cast h1
  have hsq : z.re ^ 2 + z.im ^ 2 ≤ ((reHi : ℝ) / (D : ℝ)) ^ 2 + ((imHi : ℝ) / (D : ℝ)) ^ 2 := by
    have h1 : z.re ^ 2 ≤ ((reHi : ℝ) / (D : ℝ)) ^ 2 := pow_le_pow_left₀ hre0 hre 2
    have h2 : z.im ^ 2 ≤ ((imHi : ℝ) / (D : ℝ)) ^ 2 := by
      rw [← sq_abs z.im]; exact pow_le_pow_left₀ (abs_nonneg _) him 2
    linarith
  set M := max reHi imHi
  set m := min reHi imHi
  have hMm_sq : (reHi : ℝ) ^ 2 + (imHi : ℝ) ^ 2 = (M : ℝ) ^ 2 + (m : ℝ) ^ 2 := by
    rcases le_total reHi imHi with h | h
    · simp only [M, m, max_eq_right h, min_eq_left h]; ring
    · simp only [M, m, max_eq_left h, min_eq_right h]
  have hltR : (reHi : ℝ) ^ 2 + (imHi : ℝ) ^ 2 ≤ (normCeil reHi imHi : ℝ) ^ 2 := by
    unfold normCeil
    simp only [seqZ_eq]
    split_ifs with hM
    · have h2M : 0 < 2 * M := by omega
      have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
      have hc := div_le_cdiv (m * m) h2M
      have hcR : (m : ℝ) ^ 2 / (2 * (M : ℝ)) ≤ (cdiv (m * m) (2 * M) : ℝ) := by
        convert hc using 1; push_cast; ring
      have hge : (M : ℝ) + (m : ℝ) ^ 2 / (2 * (M : ℝ)) ≤ ((M + cdiv (m * m) (2 * M) : ℤ) : ℝ) := by
        push_cast; linarith
      have hsq_id : ((M : ℝ) + (m : ℝ) ^ 2 / (2 * (M : ℝ))) ^ 2 =
          (M : ℝ) ^ 2 + (m : ℝ) ^ 2 + ((m : ℝ) ^ 2 / (2 * (M : ℝ))) ^ 2 := by
        field_simp [hMR.ne']; ring
      have hsq_le : ((M : ℝ) + (m : ℝ) ^ 2 / (2 * (M : ℝ))) ^ 2 ≤
          ((M + cdiv (m * m) (2 * M) : ℤ) : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hge 2
      rw [hMm_sq]
      nlinarith [sq_nonneg ((m : ℝ) ^ 2 / (2 * (M : ℝ)))]
    · have hM0 : M = 0 := by
        have : 0 ≤ M := le_trans hreHi (le_max_left reHi imHi)
        omega
      have hre0' : reHi = 0 := by
        have : reHi ≤ M := le_max_left reHi imHi
        omega
      have him0' : imHi = 0 := by
        have : imHi ≤ M := le_max_right reHi imHi
        omega
      simp [hre0', him0']
  have hnorm_sq : ‖z‖ ^ 2 ≤ ((normCeil reHi imHi : ℝ) / (D : ℝ)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
    calc z.re ^ 2 + z.im ^ 2
        ≤ ((reHi : ℝ) / (D : ℝ)) ^ 2 + ((imHi : ℝ) / (D : ℝ)) ^ 2 := hsq
      _ = ((reHi : ℝ) ^ 2 + (imHi : ℝ) ^ 2) / (D : ℝ) ^ 2 := by ring
      _ ≤ (normCeil reHi imHi : ℝ) ^ 2 / (D : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right hltR (by positivity)
      _ = ((normCeil reHi imHi : ℝ) / (D : ℝ)) ^ 2 := by ring
  have hnr : 0 ≤ (normCeil reHi imHi : ℝ) / (D : ℝ) :=
    div_nonneg (by exact_mod_cast normCeil_nonneg reHi imHi) hD.le
  nlinarith [norm_nonneg z]

private def sqNm1Tab (N : ℕ) : ℤ :=
  match N with
  | 3 => 1482910
  | 4 => 1816186
  | 7 => 2568476
  | _ => 1

private lemma sqNm1Tab_spec {N : ℕ} (hN : 2 ≤ N) :
    0 < sqNm1Tab N ∧ (sqNm1Tab N : ℝ) / (D : ℝ) ≤ Real.sqrt ((N : ℝ) - 1) := by
  have hsq_of : ∀ (v : ℤ), 0 < v → v * v ≤ (((N - 1 : ℕ) : ℤ) * D * D) →
      0 < v ∧ (v : ℝ) / (D : ℝ) ≤ Real.sqrt ((N : ℝ) - 1) := by
    intro v hv hle
    refine ⟨hv, ?_⟩
    have hD := D_pos
    have hleR : ((v : ℝ) / (D : ℝ)) ^ 2 ≤ (N : ℝ) - 1 := by
      have h1 : (v : ℝ) ^ 2 ≤ ((N - 1 : ℕ) : ℝ) * (D : ℝ) ^ 2 := by
        have hc : ((v * v : ℤ) : ℝ) ≤ ((((N - 1 : ℕ) : ℤ) * D * D : ℤ) : ℝ) := by exact_mod_cast hle
        have hvv : ((v * v : ℤ) : ℝ) = (v : ℝ) ^ 2 := by push_cast; ring
        have hdd : ((((N - 1 : ℕ) : ℤ) * D * D : ℤ) : ℝ) = ((N - 1 : ℕ) : ℝ) * (D : ℝ) ^ 2 := by
          push_cast; ring
        linarith
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at h1
      rw [div_pow, div_le_iff₀ (by positivity)]
      exact h1
    have hnn : 0 ≤ (v : ℝ) / (D : ℝ) := div_nonneg (by exact_mod_cast hv.le) hD.le
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt hleR
  by_cases h3 : N = 3
  · subst h3; exact hsq_of 1482910 (by decide) (by decide)
  by_cases h4 : N = 4
  · subst h4; exact hsq_of 1816186 (by decide) (by decide)
  by_cases h7 : N = 7
  · subst h7; exact hsq_of 2568476 (by decide) (by decide)
  have hdef : sqNm1Tab N = 1 := by
    unfold sqNm1Tab
    split <;> simp_all
  rw [hdef]
  apply hsq_of 1 (by decide)
  have hNm1 : (1 : ℤ) ≤ ((N - 1 : ℕ) : ℤ) := by omega
  have hD2 : (1 : ℤ) ≤ D * D := by decide
  nlinarith

private def em4ErrInt (S : FCI) (N : ℕ) : ℤ :=
  seqZ (max (|S.im.lo|) (|S.im.hi|)) fun imHi =>
  seqZ (normCeil S.re.hi imHi) fun n0 =>
  seqZ (normCeil (S.re.hi + D) imHi) fun n1 =>
  seqZ (normCeil (S.re.hi + 2 * D) imHi) fun n2 =>
  seqZ (normCeil (S.re.hi + 3 * D) imHi) fun n3 =>
  seqZ (cdiv (n0 * n1) D) fun p1 =>
  seqZ (cdiv (p1 * n2) D) fun p2 =>
  seqZ (cdiv (p2 * n3) D) fun p4 =>
  seqZ (2520 * (((N - 1 : ℕ) : ℤ) ^ 3) * sqNm1Tab N) fun denom =>
  cdiv (p4 * D) denom

private lemma em4_err_le_em4ErrInt {S : FCI} {s : ℂ} {N : ℕ}
    (hS : S.mem s) (hs_re : 1 / 2 ≤ s.re) (hN : 2 ≤ N) :
    ‖P4 s‖ * (((N : ℝ) - 1) ^ (-s.re - 3) / (s.re + 3)) / 720 ≤ (em4ErrInt S N : ℝ) / (D : ℝ) := by
  unfold em4ErrInt
  simp only [seqZ_eq]
  have hD := D_pos
  have hDZ : (0 : ℤ) < D := by decide
  set imHi : ℤ := max (|S.im.lo|) (|S.im.hi|)
  have him_le : |s.im| ≤ (imHi : ℝ) / (D : ℝ) := by
    rw [abs_le]
    have h1 : -imHi ≤ S.im.lo := by
      have hle : |S.im.lo| ≤ imHi := le_max_left _ _
      have hna : -|S.im.lo| ≤ S.im.lo := neg_abs_le S.im.lo
      linarith
    have h2 : S.im.hi ≤ imHi := by
      have hle : |S.im.hi| ≤ imHi := le_max_right _ _
      have hla : S.im.hi ≤ |S.im.hi| := le_abs_self S.im.hi
      linarith
    have h1R : -((imHi : ℝ) / (D : ℝ)) ≤ (S.im.lo : ℝ) / (D : ℝ) := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast h1) hD.le
    have h2R : (S.im.hi : ℝ) / (D : ℝ) ≤ (imHi : ℝ) / (D : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast h2) hD.le
    exact ⟨h1R.trans hS.2.1, hS.2.2.trans h2R⟩
  have hnk : ∀ k : ℕ, ‖s + (k : ℂ)‖ ≤ (normCeil (S.re.hi + (k : ℤ) * D) imHi : ℝ) / (D : ℝ) := by
    intro k
    apply norm_le_normCeil
    · simp; linarith
    · simp only [Complex.add_re, Complex.natCast_re, Int.cast_add, Int.cast_mul, Int.cast_natCast]
      rw [add_div, mul_div_cancel_right₀ _ hD.ne']
      linarith [hS.1.2]
    · simpa using him_le
  have hn0 : ‖s‖ ≤ (normCeil S.re.hi imHi : ℝ) / (D : ℝ) := by simpa using hnk 0
  have hn1 : ‖s + 1‖ ≤ (normCeil (S.re.hi + D) imHi : ℝ) / (D : ℝ) := by simpa using hnk 1
  have hn2 : ‖s + 2‖ ≤ (normCeil (S.re.hi + 2 * D) imHi : ℝ) / (D : ℝ) := by simpa using hnk 2
  have hn3 : ‖s + 3‖ ≤ (normCeil (S.re.hi + 3 * D) imHi : ℝ) / (D : ℝ) := by simpa using hnk 3
  set n0 := normCeil S.re.hi imHi
  set n1 := normCeil (S.re.hi + D) imHi
  set n2 := normCeil (S.re.hi + 2 * D) imHi
  set n3 := normCeil (S.re.hi + 3 * D) imHi
  set p1 := cdiv (n0 * n1) D
  set p2 := cdiv (p1 * n2) D
  set p4 := cdiv (p2 * n3) D
  have hp1 : ((n0 : ℝ) / (D : ℝ)) * ((n1 : ℝ) / (D : ℝ)) ≤ (p1 : ℝ) / (D : ℝ) := by
    have h := div_le_div_of_nonneg_right (div_le_cdiv (n0 * n1) hDZ) hD.le
    have heq : ((n0 : ℝ) / (D : ℝ)) * ((n1 : ℝ) / (D : ℝ)) = (((n0 * n1 : ℤ) : ℝ) / (D : ℝ)) / (D : ℝ) := by
      push_cast; ring
    exact heq.trans_le h
  have hp2 : ((p1 : ℝ) / (D : ℝ)) * ((n2 : ℝ) / (D : ℝ)) ≤ (p2 : ℝ) / (D : ℝ) := by
    have h := div_le_div_of_nonneg_right (div_le_cdiv (p1 * n2) hDZ) hD.le
    have heq : ((p1 : ℝ) / (D : ℝ)) * ((n2 : ℝ) / (D : ℝ)) = (((p1 * n2 : ℤ) : ℝ) / (D : ℝ)) / (D : ℝ) := by
      push_cast; ring
    exact heq.trans_le h
  have hp4 : ((p2 : ℝ) / (D : ℝ)) * ((n3 : ℝ) / (D : ℝ)) ≤ (p4 : ℝ) / (D : ℝ) := by
    have h := div_le_div_of_nonneg_right (div_le_cdiv (p2 * n3) hDZ) hD.le
    have heq : ((p2 : ℝ) / (D : ℝ)) * ((n3 : ℝ) / (D : ℝ)) = (((p2 * n3 : ℤ) : ℝ) / (D : ℝ)) / (D : ℝ) := by
      push_cast; ring
    exact heq.trans_le h
  have hn_nn : ∀ a b : ℤ, 0 ≤ (normCeil a b : ℝ) / (D : ℝ) := fun a b =>
    div_nonneg (by exact_mod_cast normCeil_nonneg a b) hD.le
  have hP4 : ‖P4 s‖ ≤ (p4 : ℝ) / (D : ℝ) := by
    unfold P4
    rw [norm_mul, norm_mul, norm_mul]
    have h01 : ‖s‖ * ‖s + 1‖ ≤ (p1 : ℝ) / (D : ℝ) :=
      (mul_le_mul hn0 hn1 (norm_nonneg _) (hn_nn _ _)).trans hp1
    have h012 : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ ≤ (p2 : ℝ) / (D : ℝ) :=
      (mul_le_mul h01 hn2 (norm_nonneg _) (le_trans (by positivity) h01)).trans hp2
    exact (mul_le_mul h012 hn3 (norm_nonneg _) (le_trans (by positivity) h012)).trans hp4
  obtain ⟨hsq_pos, hsq_le⟩ := sqNm1Tab_spec hN
  have hsqR_pos : (0 : ℝ) < (sqNm1Tab N : ℝ) := by exact_mod_cast hsq_pos
  have hNm1_ge1 : (1 : ℝ) ≤ (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hrpow_le : ((N : ℝ) - 1) ^ (-s.re - 3) ≤ (D : ℝ) / (((N : ℝ) - 1) ^ 3 * (sqNm1Tab N : ℝ)) := by
    have h1 : ((N : ℝ) - 1) ^ (-s.re - 3) ≤ ((N : ℝ) - 1) ^ (-(7 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hNm1_ge1 (by linarith)
    have h2 : ((N : ℝ) - 1) ^ (-(7 / 2 : ℝ)) = (((N : ℝ) - 1) ^ 3 * Real.sqrt ((N : ℝ) - 1))⁻¹ := by
      rw [Real.rpow_neg hNm1_pos.le, Real.sqrt_eq_rpow]
      congr 1
      have h3 : ((N : ℝ) - 1) ^ (3 : ℝ) = ((N : ℝ) - 1) ^ (3 : ℕ) := Real.rpow_natCast _ 3
      rw [← h3, ← Real.rpow_add hNm1_pos]
      norm_num
    have h3 : (((N : ℝ) - 1) ^ 3 * Real.sqrt ((N : ℝ) - 1))⁻¹ ≤
        (((N : ℝ) - 1) ^ 3 * ((sqNm1Tab N : ℝ) / (D : ℝ)))⁻¹ := by
      apply inv_anti₀ (by positivity)
      exact mul_le_mul_of_nonneg_left hsq_le (by positivity)
    have h4 : (((N : ℝ) - 1) ^ 3 * ((sqNm1Tab N : ℝ) / (D : ℝ)))⁻¹ =
        (D : ℝ) / (((N : ℝ) - 1) ^ 3 * (sqNm1Tab N : ℝ)) := by
      field_simp [hD.ne', hNm1_pos.ne', hsqR_pos.ne']
    exact h1.trans ((h2.trans_le h3).trans_eq h4)
  set denom : ℤ := 2520 * (((N - 1 : ℕ) : ℤ) ^ 3) * sqNm1Tab N
  have hdenom_pos : 0 < denom := by
    have h1 : (0 : ℤ) < ((N - 1 : ℕ) : ℤ) := by omega
    positivity
  have hdenomR : (denom : ℝ) = 2520 * ((N : ℝ) - 1) ^ 3 * (sqNm1Tab N : ℝ) := by
    dsimp [denom]
    push_cast
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  have htail : (((N : ℝ) - 1) ^ (-s.re - 3) / (s.re + 3)) / 720 ≤ (D : ℝ) / (denom : ℝ) := by
    have hsr : (7 / 2 : ℝ) ≤ s.re + 3 := by linarith
    have hdiv1 : ((N : ℝ) - 1) ^ (-s.re - 3) / (s.re + 3) ≤
        ((D : ℝ) / (((N : ℝ) - 1) ^ 3 * (sqNm1Tab N : ℝ))) / (7 / 2 : ℝ) := by
      exact div_le_div₀ (by positivity) hrpow_le (by positivity) hsr
    have hdiv2 := div_le_div_of_nonneg_right hdiv1 (by norm_num : (0 : ℝ) ≤ 720)
    refine hdiv2.trans_eq ?_
    rw [hdenomR]
    field_simp [hNm1_pos.ne', hsqR_pos.ne']
    ring
  have htail_nn : 0 ≤ (((N : ℝ) - 1) ^ (-s.re - 3) / (s.re + 3)) / 720 := by positivity
  have hp4_nn : 0 ≤ (p4 : ℝ) / (D : ℝ) := (norm_nonneg (P4 s)).trans hP4
  have hcomb : ‖P4 s‖ * (((N : ℝ) - 1) ^ (-s.re - 3) / (s.re + 3)) / 720 ≤ (p4 : ℝ) / (denom : ℝ) := by
    have hmul := mul_le_mul hP4 htail htail_nn hp4_nn
    calc ‖P4 s‖ * (((N : ℝ) - 1) ^ (-s.re - 3) / (s.re + 3)) / 720
        = ‖P4 s‖ * ((((N : ℝ) - 1) ^ (-s.re - 3) / (s.re + 3)) / 720) := by ring
      _ ≤ ((p4 : ℝ) / (D : ℝ)) * ((D : ℝ) / (denom : ℝ)) := hmul
      _ = (p4 : ℝ) / (denom : ℝ) := by field_simp [hD.ne', (show (denom : ℝ) ≠ 0 by exact_mod_cast hdenom_pos.ne')]
  have hcdiv := div_le_cdiv (p4 * D) hdenom_pos
  have hcdiv' : (p4 : ℝ) / (denom : ℝ) ≤ ((cdiv (p4 * D) denom : ℤ) : ℝ) / (D : ℝ) := by
    have heq : (p4 : ℝ) / (denom : ℝ) = (((p4 * D : ℤ) : ℝ) / (denom : ℝ)) / (D : ℝ) := by
      push_cast; field_simp [hD.ne']
    rw [heq]
    exact div_le_div_of_nonneg_right hcdiv hD.le
  exact hcomb.trans hcdiv'

private def boxOk (N : ℕ) (multSm1 : Bool) (S : FCI) : Bool :=
  match sumCpowOpt S N, fciCpowNegOpt N S with
  | some tot, some nS =>
    seqFCI tot fun tot => seqFCI nS fun nS =>
    seqZ (em4ErrInt S N) fun err =>
    seqFCI ⟨S.re.sub (FI.exactZ 1), S.im⟩ fun sM1 =>
    if multSm1 then
      let half : FCI := ⟨⟨D / 2, D / 2⟩, ⟨0, 0⟩⟩
      seqFCI ((FCI.exactZ (N : ℤ)).add (sM1.mul (half.add (S.smulPosDiv 1 (12 * (N : ℤ)))))) fun c =>
      seqFCI ((sM1.mul tot).add (nS.mul c)) fun res =>
      seqZ (max (|S.re.lo - D|) (|S.re.hi - D|) + max (|S.im.lo|) (|S.im.hi|)) fun maxSm1 =>
      seqZ (cdiv (err * maxSm1) D) fun errScaled =>
      (res.inflate errScaled).awayFromZero
    else
      seqFI ((sM1.re.mul sM1.re).add (sM1.im.mul sM1.im)) fun d =>
      if 0 < d.lo then
        seqFI d.invPos fun di =>
        seqFCI ⟨sM1.re.mul di, sM1.im.neg.mul di⟩ fun invSm1 =>
        let half : FCI := ⟨⟨D / 2, D / 2⟩, ⟨0, 0⟩⟩
        seqFCI (((invSm1.smulPosDiv (N : ℤ) 1).add half).add (S.smulPosDiv 1 (12 * (N : ℤ)))) fun c =>
        seqFCI (tot.add (nS.mul c)) fun res =>
        (res.inflate err).awayFromZero
      else
        false
  | _, _ => false

private lemma no_zero_of_boxOk {N : ℕ} (hN2 : 2 ≤ N) (hN7 : N ≤ 7) (multSm1 : Bool)
    {S : FCI} (hok : boxOk N multSm1 S = true)
    {ρ : ℂ} (hre : 1 / 2 ≤ ρ.re) (him : 0 < ρ.im) (hS : S.mem ρ) :
    riemannZeta ρ ≠ 0 := by
  have hQP : ρ ∈ QP := ⟨by linarith, him⟩
  have hρ0 : ρ ≠ 0 := by intro h; rw [h] at hre; norm_num at hre
  have hρ1 : ρ ≠ 1 := ne_one_of_QP hQP
  have hN0 : N ≠ 0 := by omega
  have hD := D_pos
  have hDZ : (0 : ℤ) < D := by decide
  unfold boxOk at hok
  cases htot : sumCpowOpt S N with
  | none => rw [htot] at hok; simp at hok
  | some tot =>
    rw [htot] at hok
    cases hnS : fciCpowNegOpt N S with
    | none => rw [hnS] at hok; simp at hok
    | some nS =>
      rw [hnS] at hok
      simp only [seqFCI_eq, seqFI_eq, seqZ_eq] at hok
      have htot_mem : tot.mem (∑ i ∈ Finset.range N, (i : ℂ) ^ (-ρ)) :=
        mem_sumCpowOpt hS hρ0 (by omega) htot
      have hnS_mem : nS.mem ((N : ℂ) ^ (-ρ)) :=
        mem_fciCpowNegOpt hN2 hN7 hS hnS
      have hsM1_mem : (⟨S.re.sub (FI.exactZ 1), S.im⟩ : FCI).mem (ρ - 1) := by
        constructor
        · simpa using FI.mem_sub hS.1 (FI.mem_exactZ 1)
        · simpa using hS.2
      have hhalf_mem : (⟨⟨D / 2, D / 2⟩, ⟨0, 0⟩⟩ : FCI).mem ((1 / 2 : ℂ)) := by
        have hre_half : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
        have him_half : ((1 / 2 : ℂ)).im = 0 := by norm_num
        exact ⟨⟨by rw [hre_half]; norm_num, by rw [hre_half]; norm_num⟩,
               ⟨by rw [him_half]; norm_num, by rw [him_half]; norm_num⟩⟩
      have hs12_mem : (S.smulPosDiv 1 (12 * (N : ℤ))).mem (ρ / (12 * (N : ℂ))) := by
        have h := FCI.mem_smulPosDiv hS (p := 1) (q := 12 * (N : ℤ)) (by decide) (by omega)
        have heq : ρ * ((((1 : ℤ) : ℝ) / ((12 * (N : ℤ) : ℤ) : ℝ) : ℝ) : ℂ) = ρ / (12 * (N : ℂ)) := by
          push_cast; ring
        rwa [heq] at h
      have hem := (zeta_em4_error hQP hN2).trans (em4_err_le_em4ErrInt hS hre hN2)
      set mainZ : ℂ := ∑ i ∈ Finset.range N, (i : ℂ) ^ (-ρ) + (N : ℂ) ^ (1 - ρ) / (ρ - 1)
        + (N : ℂ) ^ (-ρ) / 2 + ρ / 12 * (N : ℂ) ^ (-ρ - 1)
      cases multSm1 with
      | true =>
        simp only [↓reduceIte] at hok
        have hc_mem : ((FCI.exactZ (N : ℤ)).add
            ((⟨S.re.sub (FI.exactZ 1), S.im⟩ : FCI).mul
              ((⟨⟨D / 2, D / 2⟩, ⟨0, 0⟩⟩ : FCI).add (S.smulPosDiv 1 (12 * (N : ℤ)))))).mem
            ((N : ℂ) + (ρ - 1) * (1 / 2 + ρ / (12 * (N : ℂ)))) := by
          have hN_mem : (FCI.exactZ (N : ℤ)).mem (N : ℂ) := by simpa using FCI.mem_exactZ (N : ℤ)
          exact FCI.mem_add hN_mem (FCI.mem_mul hsM1_mem (FCI.mem_add hhalf_mem hs12_mem))
        have hres_mem : (((⟨S.re.sub (FI.exactZ 1), S.im⟩ : FCI).mul tot).add
            (nS.mul ((FCI.exactZ (N : ℤ)).add
              ((⟨S.re.sub (FI.exactZ 1), S.im⟩ : FCI).mul
                ((⟨⟨D / 2, D / 2⟩, ⟨0, 0⟩⟩ : FCI).add (S.smulPosDiv 1 (12 * (N : ℤ)))))))).mem
            ((ρ - 1) * mainZ) := by
          rw [em4_main_mul_sm1 ρ hN0 hρ1]
          exact FCI.mem_add (FCI.mem_mul hsM1_mem htot_mem) (FCI.mem_mul hnS_mem hc_mem)
        set maxSm1 : ℤ := max (|S.re.lo - D|) (|S.re.hi - D|) + max (|S.im.lo|) (|S.im.hi|)
        have hsm1_norm : ‖ρ - 1‖ ≤ (maxSm1 : ℝ) / (D : ℝ) := by
          have h1 : |(ρ - 1).re| ≤ (max (|S.re.lo - D|) (|S.re.hi - D|) : ℝ) / (D : ℝ) := by
            rw [abs_le]
            have ha : -(max (|S.re.lo - D|) (|S.re.hi - D|)) ≤ S.re.lo - D := by
              have hle := le_max_left (|S.re.lo - D|) (|S.re.hi - D|)
              have hna := neg_abs_le (S.re.lo - D)
              linarith
            have hb : S.re.hi - D ≤ max (|S.re.lo - D|) (|S.re.hi - D|) := by
              have hle := le_max_right (|S.re.lo - D|) (|S.re.hi - D|)
              have hla := le_abs_self (S.re.hi - D)
              linarith
            have haR : -((max (|S.re.lo - D|) (|S.re.hi - D|) : ℝ) / (D : ℝ)) ≤ (S.re.lo : ℝ) / (D : ℝ) - 1 := by
              have hsub : ((S.re.lo - D : ℤ) : ℝ) / (D : ℝ) = (S.re.lo : ℝ) / (D : ℝ) - 1 := by
                push_cast; field_simp [hD.ne']
              rw [← hsub, ← neg_div]
              exact div_le_div_of_nonneg_right (by exact_mod_cast ha) hD.le
            have hbR : (S.re.hi : ℝ) / (D : ℝ) - 1 ≤ (max (|S.re.lo - D|) (|S.re.hi - D|) : ℝ) / (D : ℝ) := by
              have hsub : ((S.re.hi - D : ℤ) : ℝ) / (D : ℝ) = (S.re.hi : ℝ) / (D : ℝ) - 1 := by
                push_cast; field_simp [hD.ne']
              rw [← hsub]
              exact div_le_div_of_nonneg_right (by exact_mod_cast hb) hD.le
            simp only [Complex.sub_re, Complex.one_re]
            exact ⟨by linarith [hS.1.1], by linarith [hS.1.2]⟩
          have h2 : |(ρ - 1).im| ≤ (max (|S.im.lo|) (|S.im.hi|) : ℝ) / (D : ℝ) := by
            rw [abs_le]
            have ha : -(max (|S.im.lo|) (|S.im.hi|)) ≤ S.im.lo := by
              have hle := le_max_left (|S.im.lo|) (|S.im.hi|)
              have hna := neg_abs_le S.im.lo
              linarith
            have hb : S.im.hi ≤ max (|S.im.lo|) (|S.im.hi|) := by
              have hle := le_max_right (|S.im.lo|) (|S.im.hi|)
              have hla := le_abs_self S.im.hi
              linarith
            simp only [Complex.sub_im, Complex.one_im, sub_zero]
            have haR : -((max (|S.im.lo|) (|S.im.hi|) : ℝ) / (D : ℝ)) ≤ (S.im.lo : ℝ) / (D : ℝ) := by
              rw [← neg_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast ha) hD.le
            have hbR : (S.im.hi : ℝ) / (D : ℝ) ≤ (max (|S.im.lo|) (|S.im.hi|) : ℝ) / (D : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hb) hD.le
            exact ⟨haR.trans hS.2.1, hS.2.2.trans hbR⟩
          have htri : ‖ρ - 1‖ ≤ |(ρ - 1).re| + |(ρ - 1).im| := Complex.norm_le_abs_re_add_abs_im (ρ - 1)
          have hadd : (maxSm1 : ℝ) / (D : ℝ) =
              (max (|S.re.lo - D|) (|S.re.hi - D|) : ℝ) / (D : ℝ) + (max (|S.im.lo|) (|S.im.hi|) : ℝ) / (D : ℝ) := by
            dsimp [maxSm1]; push_cast; rw [add_div]
          linarith
        have hdiff_sm1 : ‖(ρ - 1) * riemannZeta ρ - (ρ - 1) * mainZ‖ ≤
            ((cdiv (em4ErrInt S N * maxSm1) D : ℤ) : ℝ) / (D : ℝ) := by
          have hfac : (ρ - 1) * riemannZeta ρ - (ρ - 1) * mainZ = (ρ - 1) * (riemannZeta ρ - mainZ) := by ring
          rw [hfac, norm_mul]
          have herr_nn : 0 ≤ (em4ErrInt S N : ℝ) / (D : ℝ) := (norm_nonneg _).trans hem
          have hmul : ‖ρ - 1‖ * ‖riemannZeta ρ - mainZ‖ ≤ ((em4ErrInt S N : ℝ) / (D : ℝ)) * ((maxSm1 : ℝ) / (D : ℝ)) := by
            rw [mul_comm]
            exact mul_le_mul hem hsm1_norm (norm_nonneg _) herr_nn
          have hcdiv := div_le_cdiv (em4ErrInt S N * maxSm1) hDZ
          have hcdiv' : ((em4ErrInt S N : ℝ) / (D : ℝ)) * ((maxSm1 : ℝ) / (D : ℝ)) ≤
              ((cdiv (em4ErrInt S N * maxSm1) D : ℤ) : ℝ) / (D : ℝ) := by
            have heq : ((em4ErrInt S N : ℝ) / (D : ℝ)) * ((maxSm1 : ℝ) / (D : ℝ)) =
                (((em4ErrInt S N * maxSm1 : ℤ) : ℝ) / (D : ℝ)) / (D : ℝ) := by
              push_cast; ring
            rw [heq]
            exact div_le_div_of_nonneg_right hcdiv hD.le
          exact hmul.trans hcdiv'
        have hmem_sz := FCI.mem_inflate hres_mem hdiff_sm1
        have hne : (ρ - 1) * riemannZeta ρ ≠ 0 := FCI.ne_zero_of_awayFromZero hmem_sz hok
        intro hz
        rw [hz, mul_zero] at hne
        exact hne rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hok
        split_ifs at hok with hdpos
        have hd_mem : (((S.re.sub (FI.exactZ 1)).mul (S.re.sub (FI.exactZ 1))).add (S.im.mul S.im)).mem
            (Complex.normSq (ρ - 1)) := by
          rw [Complex.normSq_apply]
          exact FI.mem_add (FI.mem_mul hsM1_mem.1 hsM1_mem.1) (FI.mem_mul hsM1_mem.2 hsM1_mem.2)
        have hdi_mem : ((((S.re.sub (FI.exactZ 1)).mul (S.re.sub (FI.exactZ 1))).add (S.im.mul S.im)).invPos).mem
            (Complex.normSq (ρ - 1))⁻¹ := FI.mem_invPos hd_mem hdpos
        have hinv_mem : (⟨(S.re.sub (FI.exactZ 1)).mul
            ((((S.re.sub (FI.exactZ 1)).mul (S.re.sub (FI.exactZ 1))).add (S.im.mul S.im)).invPos),
            S.im.neg.mul
            ((((S.re.sub (FI.exactZ 1)).mul (S.re.sub (FI.exactZ 1))).add (S.im.mul S.im)).invPos)⟩ : FCI).mem
            (ρ - 1)⁻¹ := by
          constructor
          · rw [Complex.inv_re, div_eq_mul_inv]
            exact FI.mem_mul hsM1_mem.1 hdi_mem
          · rw [Complex.inv_im, div_eq_mul_inv]
            exact FI.mem_mul (FI.mem_neg hsM1_mem.2) hdi_mem
        have hNinv_mem : ((⟨(S.re.sub (FI.exactZ 1)).mul
            ((((S.re.sub (FI.exactZ 1)).mul (S.re.sub (FI.exactZ 1))).add (S.im.mul S.im)).invPos),
            S.im.neg.mul
            ((((S.re.sub (FI.exactZ 1)).mul (S.re.sub (FI.exactZ 1))).add (S.im.mul S.im)).invPos)⟩ : FCI).smulPosDiv
            (N : ℤ) 1).mem ((N : ℂ) * (ρ - 1)⁻¹) := by
          have h := FCI.mem_smulPosDiv hinv_mem (p := (N : ℤ)) (q := 1) (by omega) (by decide)
          have heq : (ρ - 1)⁻¹ * ((((N : ℤ) : ℝ) / ((1 : ℤ) : ℝ) : ℝ) : ℂ) = (N : ℂ) * (ρ - 1)⁻¹ := by
            push_cast; ring
          rwa [heq] at h
        have hres_mem : (tot.add (nS.mul
            (((⟨(S.re.sub (FI.exactZ 1)).mul
              ((((S.re.sub (FI.exactZ 1)).mul (S.re.sub (FI.exactZ 1))).add (S.im.mul S.im)).invPos),
              S.im.neg.mul
              ((((S.re.sub (FI.exactZ 1)).mul (S.re.sub (FI.exactZ 1))).add (S.im.mul S.im)).invPos)⟩ : FCI).smulPosDiv
              (N : ℤ) 1 |>.add ⟨⟨D / 2, D / 2⟩, ⟨0, 0⟩⟩).add (S.smulPosDiv 1 (12 * (N : ℤ)))))).mem mainZ := by
          dsimp [mainZ]
          rw [em4_main_eq ρ hN0]
          exact FCI.mem_add htot_mem (FCI.mem_mul hnS_mem (FCI.mem_add (FCI.mem_add hNinv_mem hhalf_mem) hs12_mem))
        have hmem_z := FCI.mem_inflate hres_mem hem
        exact FCI.ne_zero_of_awayFromZero hmem_z hok

/- Part 7: Binary space partition tree verifier and 11 certified strips -/

private inductive BTree where
  | leaf : BTree
  | splitRe (mid : ℤ) (l r : BTree) : BTree
  | splitIm (mid : ℤ) (l r : BTree) : BTree

private def checkTree (N : ℕ) (multSm1 : Bool) (S : FCI) : BTree → Bool
  | .leaf => boxOk N multSm1 S
  | .splitRe mid l r =>
      checkTree N multSm1 ⟨⟨S.re.lo, mid⟩, S.im⟩ l &&
      checkTree N multSm1 ⟨⟨mid, S.re.hi⟩, S.im⟩ r
  | .splitIm mid l r =>
      checkTree N multSm1 ⟨S.re, ⟨S.im.lo, mid⟩⟩ l &&
      checkTree N multSm1 ⟨S.re, ⟨mid, S.im.hi⟩⟩ r

private lemma no_zero_of_checkTree {N : ℕ} (hN2 : 2 ≤ N) (hN7 : N ≤ 7) (multSm1 : Bool) :
    ∀ (t : BTree) (S : FCI), checkTree N multSm1 S t = true →
      ∀ {ρ : ℂ}, 1 / 2 ≤ ρ.re → 0 < ρ.im → S.mem ρ → riemannZeta ρ ≠ 0
  | .leaf, S, ht, ρ, hre, him, hS => no_zero_of_boxOk hN2 hN7 multSm1 ht hre him hS
  | .splitRe mid l r, S, ht, ρ, hre, him, hS => by
    simp only [checkTree, Bool.and_eq_true] at ht
    rcases le_total ρ.re ((mid : ℝ) / (D : ℝ)) with hle | hge
    · exact no_zero_of_checkTree hN2 hN7 multSm1 l ⟨⟨S.re.lo, mid⟩, S.im⟩ ht.1 hre him ⟨⟨hS.1.1, hle⟩, hS.2⟩
    · exact no_zero_of_checkTree hN2 hN7 multSm1 r ⟨⟨mid, S.re.hi⟩, S.im⟩ ht.2 hre him ⟨⟨hge, hS.1.2⟩, hS.2⟩
  | .splitIm mid l r, S, ht, ρ, hre, him, hS => by
    simp only [checkTree, Bool.and_eq_true] at ht
    rcases le_total ρ.im ((mid : ℝ) / (D : ℝ)) with hle | hge
    · exact no_zero_of_checkTree hN2 hN7 multSm1 l ⟨S.re, ⟨S.im.lo, mid⟩⟩ ht.1 hre him ⟨hS.1, ⟨hS.2.1, hle⟩⟩
    · exact no_zero_of_checkTree hN2 hN7 multSm1 r ⟨S.re, ⟨mid, S.im.hi⟩⟩ ht.2 hre him ⟨hS.1, ⟨hge, hS.2.2⟩⟩

private def tree0 : BTree :=
  (.splitIm 524288 (.splitRe 786432 .leaf .leaf) (.splitRe 786432 (.splitIm 786432 .leaf .leaf) .leaf))

private theorem strip0_ok : checkTree 3 true ⟨⟨524288, 1048576⟩, ⟨0, 1048576⟩⟩ tree0 = true := by
  decide +kernel

private def tree1 : BTree :=
  (.splitIm 1572864 (.splitRe 786432 (.splitIm 1310720 (.splitRe 655360 (.splitIm 1179648 .leaf .leaf) .leaf) (.splitRe 655360 (.splitIm 1441792 .leaf .leaf) (.splitIm 1441792 .leaf .leaf))) (.splitIm 1310720 .leaf (.splitRe 917504 .leaf .leaf))) (.splitRe 786432 (.splitIm 1835008 (.splitRe 655360 (.splitIm 1703936 .leaf .leaf) (.splitIm 1703936 .leaf .leaf)) (.splitRe 655360 (.splitIm 1966080 .leaf .leaf) (.splitIm 1966080 .leaf .leaf))) (.splitIm 1835008 (.splitRe 917504 .leaf .leaf) .leaf)))

private theorem strip1_ok : checkTree 4 false ⟨⟨524288, 1048576⟩, ⟨1048576, 2097152⟩⟩ tree1 = true := by
  decide +kernel

private def tree2 : BTree :=
  (.splitIm 2621440 (.splitRe 786432 (.splitIm 2359296 (.splitRe 655360 .leaf .leaf) .leaf) (.splitIm 2359296 .leaf .leaf)) (.splitRe 786432 (.splitIm 2883584 .leaf .leaf) .leaf))

private theorem strip2_ok : checkTree 4 false ⟨⟨524288, 1048576⟩, ⟨2097152, 3145728⟩⟩ tree2 = true := by
  decide +kernel

private def tree3 : BTree :=
  (.splitIm 4718592 (.splitIm 3932160 (.splitIm 3538944 (.splitRe 786432 .leaf .leaf) .leaf) (.splitIm 4325376 .leaf .leaf)) (.splitIm 5505024 (.splitIm 5111808 .leaf .leaf) .leaf))

private theorem strip3_ok : checkTree 4 false ⟨⟨524288, 1048576⟩, ⟨3145728, 6291456⟩⟩ tree3 = true := by
  decide +kernel

private def tree4 : BTree :=
  (.splitIm 7340032 (.splitIm 6815744 .leaf .leaf) .leaf)

private theorem strip4_ok : checkTree 4 false ⟨⟨524288, 1048576⟩, ⟨6291456, 8388608⟩⟩ tree4 = true := by
  decide +kernel

private def tree5 : BTree :=
  (.splitIm 9961472 (.splitIm 9175040 (.splitIm 8781824 .leaf .leaf) .leaf) (.splitIm 10747904 .leaf (.splitIm 11141120 .leaf .leaf)))

private theorem strip5_ok : checkTree 7 false ⟨⟨524288, 1048576⟩, ⟨8388608, 11534336⟩⟩ tree5 = true := by
  decide +kernel

private def tree6 : BTree :=
  (.splitIm 12582912 (.splitIm 12058624 .leaf .leaf) (.splitIm 13107200 (.splitRe 786432 .leaf .leaf) (.splitRe 786432 (.splitIm 13369344 .leaf .leaf) (.splitIm 13369344 .leaf .leaf))))

private theorem strip6_ok : checkTree 7 false ⟨⟨524288, 1048576⟩, ⟨11534336, 13631488⟩⟩ tree6 = true := by
  decide +kernel

private def tree7 : BTree :=
  (.splitRe 786432 (.splitIm 13893632 .leaf (.splitRe 655360 (.splitIm 14024704 .leaf .leaf) .leaf)) (.splitIm 13893632 .leaf (.splitRe 917504 .leaf .leaf)))

private theorem strip7_ok : checkTree 7 false ⟨⟨524288, 1048576⟩, ⟨13631488, 14155776⟩⟩ tree7 = true := by
  decide +kernel

private def tree8 : BTree :=
  (.splitRe 786432 (.splitRe 655360 (.splitIm 14286848 .leaf (.splitRe 589824 .leaf .leaf)) (.splitIm 14286848 .leaf .leaf)) (.splitRe 917504 .leaf .leaf))

private theorem strip8_ok : checkTree 7 false ⟨⟨524288, 1048576⟩, ⟨14155776, 14417920⟩⟩ tree8 = true := by
  decide +kernel

private def tree9 : BTree :=
  (.splitRe 786432 (.splitRe 655360 (.splitRe 589824 (.splitIm 14483456 .leaf .leaf) (.splitIm 14483456 .leaf .leaf)) (.splitRe 720896 (.splitIm 14483456 .leaf .leaf) .leaf)) (.splitRe 917504 .leaf .leaf))

private theorem strip9_ok : checkTree 7 false ⟨⟨524288, 1048576⟩, ⟨14417920, 14548992⟩⟩ tree9 = true := by
  decide +kernel

private def tree10 : BTree :=
  (.splitRe 786432 (.splitRe 655360 (.splitRe 589824 (.splitIm 14614528 (.splitRe 557056 .leaf .leaf) (.splitRe 557056 (.splitIm 14647296 .leaf (.splitRe 540672 .leaf .leaf)) (.splitIm 14647296 .leaf (.splitRe 573440 .leaf .leaf)))) (.splitIm 14614528 (.splitRe 622592 .leaf (.splitIm 14581760 .leaf .leaf)) (.splitRe 622592 (.splitIm 14647296 .leaf (.splitRe 606208 .leaf .leaf)) (.splitIm 14647296 .leaf .leaf)))) (.splitRe 720896 (.splitIm 14614528 (.splitRe 688128 .leaf .leaf) (.splitRe 688128 .leaf .leaf)) (.splitIm 14614528 .leaf .leaf))) (.splitRe 917504 (.splitRe 851968 .leaf .leaf) .leaf))

private theorem strip10_ok : checkTree 7 false ⟨⟨524288, 1048576⟩, ⟨14548992, 14680064⟩⟩ tree10 = true := by
  decide +kernel

theorem no_zero_box (ρ : ℂ) (hre0 : 1 / 2 ≤ ρ.re) (hre1 : ρ.re < 1)
    (him0 : 0 < ρ.im) (him14 : ρ.im < 14) : riemannZeta ρ ≠ 0 := by
  have hreM : (⟨524288, 1048576⟩ : FI).mem ρ.re := by
    constructor <;> (norm_num; linarith)
  by_cases h1 : ρ.im ≤ 1
  · exact no_zero_of_checkTree (by omega) (by omega) true tree0 _ strip0_ok hre0 him0
      ⟨hreM, ⟨by norm_num; linarith, by norm_num; linarith⟩⟩
  by_cases h2 : ρ.im ≤ 2
  · exact no_zero_of_checkTree (by omega) (by omega) false tree1 _ strip1_ok hre0 him0
      ⟨hreM, ⟨by norm_num; linarith, by norm_num; linarith⟩⟩
  by_cases h3 : ρ.im ≤ 3
  · exact no_zero_of_checkTree (by omega) (by omega) false tree2 _ strip2_ok hre0 him0
      ⟨hreM, ⟨by norm_num; linarith, by norm_num; linarith⟩⟩
  by_cases h6 : ρ.im ≤ 6
  · exact no_zero_of_checkTree (by omega) (by omega) false tree3 _ strip3_ok hre0 him0
      ⟨hreM, ⟨by norm_num; linarith, by norm_num; linarith⟩⟩
  by_cases h8 : ρ.im ≤ 8
  · exact no_zero_of_checkTree (by omega) (by omega) false tree4 _ strip4_ok hre0 him0
      ⟨hreM, ⟨by norm_num; linarith, by norm_num; linarith⟩⟩
  by_cases h11 : ρ.im ≤ 11
  · exact no_zero_of_checkTree (by omega) (by omega) false tree5 _ strip5_ok hre0 him0
      ⟨hreM, ⟨by norm_num; linarith, by norm_num; linarith⟩⟩
  by_cases h13 : ρ.im ≤ 13
  · exact no_zero_of_checkTree (by omega) (by omega) false tree6 _ strip6_ok hre0 him0
      ⟨hreM, ⟨by norm_num; linarith, by norm_num; linarith⟩⟩
  by_cases h135 : ρ.im ≤ 27 / 2
  · exact no_zero_of_checkTree (by omega) (by omega) false tree7 _ strip7_ok hre0 him0
      ⟨hreM, ⟨by norm_num; linarith, by norm_num; linarith⟩⟩
  by_cases h1375 : ρ.im ≤ 55 / 4
  · exact no_zero_of_checkTree (by omega) (by omega) false tree8 _ strip8_ok hre0 him0
      ⟨hreM, ⟨by norm_num; linarith, by norm_num; linarith⟩⟩
  by_cases h13875 : ρ.im ≤ 111 / 8
  · exact no_zero_of_checkTree (by omega) (by omega) false tree9 _ strip9_ok hre0 him0
      ⟨hreM, ⟨by norm_num; linarith, by norm_num; linarith⟩⟩
  exact no_zero_of_checkTree (by omega) (by omega) false tree10 _ strip10_ok hre0 him0
    ⟨hreM, ⟨by norm_num; linarith, by norm_num; linarith⟩⟩

end OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1.H1 := by
  intro ρ hζ hre0 hre1 him0 him14
  exact OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H1.no_zero_box
    ρ hre0 hre1 him0 him14 hζ
