import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Local zero-counting bound for primitive nonprincipal Dirichlet L-functions in
-- [1 - delta, 1] x [t0 - delta, t0 + delta]: O(1 + delta * log (q * (|t0| + 2))).
-- Uses Landau Borel-Caratheodory factorization (Abel4 + LandauDecomp) and positivity of
-- Re(1 / (z - rho)) at z = 1 + delta + i * t0.

namespace OMA.P_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1

namespace Abel4

open Complex Finset Filter
open scoped Topology

noncomputable def F (c : ℂ) (y : ℝ) : ℂ := (y : ℂ) ^ c
noncomputable def D1 (c : ℂ) (y : ℝ) : ℂ := F c y - F c (y + 1)
noncomputable def D2 (c : ℂ) (y : ℝ) : ℂ := D1 c y - D1 c (y + 1)
noncomputable def D3 (c : ℂ) (y : ℝ) : ℂ := D2 c y - D2 c (y + 1)
noncomputable def D4 (c : ℂ) (y : ℝ) : ℂ := D3 c y - D3 c (y + 1)

lemma hasDerivAt_F (c : ℂ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun x => F c x) (c * F (c - 1) y) y := by
  have h := (hasDerivAt_id (y : ℂ)).cpow_const (c := c) (ofReal_mem_slitPlane.2 hy)
  simpa [F] using h.comp_ofReal

lemma hasDerivAt_D1 (c : ℂ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun x => D1 c x) (c * D1 (c - 1) y) y := by
  have h1 := hasDerivAt_F c hy
  have h2 := HasDerivAt.comp_add_const y 1 (hasDerivAt_F c (by linarith : 0 < y + 1))
  have e1 : (fun x => D1 c x) = (fun x => F c x) - (fun x => F c (x + 1)) := by
    funext x; simp only [D1, Pi.sub_apply]
  rw [e1, show c * D1 (c - 1) y = c * F (c - 1) y - c * F (c - 1) (y + 1) by
    simp only [D1]; ring]
  exact h1.sub h2

lemma hasDerivAt_D2 (c : ℂ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun x => D2 c x) (c * D2 (c - 1) y) y := by
  have h1 := hasDerivAt_D1 c hy
  have h2 := HasDerivAt.comp_add_const y 1 (hasDerivAt_D1 c (by linarith : 0 < y + 1))
  have e1 : (fun x => D2 c x) = (fun x => D1 c x) - (fun x => D1 c (x + 1)) := by
    funext x; simp only [D2, Pi.sub_apply]
  rw [e1, show c * D2 (c - 1) y = c * D1 (c - 1) y - c * D1 (c - 1) (y + 1) by
    simp only [D2]; ring]
  exact h1.sub h2

lemma hasDerivAt_D3 (c : ℂ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun x => D3 c x) (c * D3 (c - 1) y) y := by
  have h1 := hasDerivAt_D2 c hy
  have h2 := HasDerivAt.comp_add_const y 1 (hasDerivAt_D2 c (by linarith : 0 < y + 1))
  have e1 : (fun x => D3 c x) = (fun x => D2 c x) - (fun x => D2 c (x + 1)) := by
    funext x; simp only [D3, Pi.sub_apply]
  rw [e1, show c * D3 (c - 1) y = c * D2 (c - 1) y - c * D2 (c - 1) (y + 1) by
    simp only [D3]; ring]
  exact h1.sub h2

lemma step {g h : ℝ → ℂ} {k : ℂ} {M r : ℝ} (hM : 0 ≤ M) (hr : r ≤ 0)
    (hd : ∀ y, 0 < y → HasDerivAt g (k * h y) y)
    (hb : ∀ y, 0 < y → ‖h y‖ ≤ M * y ^ r) {y : ℝ} (hy : 0 < y) :
    ‖g y - g (y + 1)‖ ≤ ‖k‖ * M * y ^ r := by
  have hbd : ∀ z ∈ Set.Ico y (y + 1), ‖k * h z‖ ≤ ‖k‖ * M * y ^ r := by
    intro z hz
    have hz0 : 0 < z := lt_of_lt_of_le hy hz.1
    rw [norm_mul, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    calc ‖h z‖ ≤ M * z ^ r := hb z hz0
      _ ≤ M * y ^ r := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hy hz.1 hr) hM
  have key := norm_image_sub_le_of_norm_deriv_le_segment' (f := g) (a := y) (b := y + 1)
    (f' := fun z => k * h z)
    (fun z hz => (hd z (lt_of_lt_of_le hy hz.1)).hasDerivWithinAt) hbd (y + 1)
    ⟨by linarith, le_rfl⟩
  have e : y + 1 - y = 1 := by ring
  rw [e, mul_one, norm_sub_rev] at key
  exact key

lemma norm_F (c : ℂ) {y : ℝ} (hy : 0 < y) : ‖F c y‖ = y ^ c.re := by
  simp only [F]; rw [norm_cpow_eq_rpow_re_of_pos hy]

lemma D4_bound (c : ℂ) (hc : c.re - 4 ≤ 0) {y : ℝ} (hy : 0 < y) :
    ‖D4 c y‖ ≤ ‖c‖ * (‖c - 1‖ * (‖c - 2‖ * (‖c - 3‖ * 1))) * y ^ (c.re - 4) := by
  have b1 : ∀ y : ℝ, 0 < y → ‖D1 (c - 3) y‖ ≤ ‖c - 3‖ * 1 * y ^ (c.re - 4) := by
    intro y hy
    refine step (g := fun x => F (c - 3) x) (h := fun x => F (c - 4) x) (k := c - 3)
      zero_le_one hc ?_ ?_ hy
    · intro z hz
      have h := hasDerivAt_F (c - 3) hz
      rwa [show c - 3 - 1 = c - 4 by ring] at h
    · intro z hz
      rw [norm_F _ hz, one_mul]
      apply le_of_eq; congr 1
  have b2 : ∀ y : ℝ, 0 < y → ‖D2 (c - 2) y‖ ≤ ‖c - 2‖ * (‖c - 3‖ * 1) * y ^ (c.re - 4) := by
    intro y hy
    refine step (g := fun x => D1 (c - 2) x) (h := fun x => D1 (c - 3) x) (k := c - 2)
      (by positivity) hc ?_ b1 hy
    intro z hz
    have h := hasDerivAt_D1 (c - 2) hz
    rwa [show c - 2 - 1 = c - 3 by ring] at h
  have b3 : ∀ y : ℝ, 0 < y → ‖D3 (c - 1) y‖ ≤ ‖c - 1‖ * (‖c - 2‖ * (‖c - 3‖ * 1)) * y ^ (c.re - 4) := by
    intro y hy
    refine step (g := fun x => D2 (c - 1) x) (h := fun x => D2 (c - 2) x) (k := c - 1)
      (by positivity) hc ?_ b2 hy
    intro z hz
    have h := hasDerivAt_D2 (c - 1) hz
    rwa [show c - 1 - 1 = c - 2 by ring] at h
  exact step (g := fun x => D3 c x) (h := fun x => D3 (c - 1) x) (k := c)
    (by positivity) hc (fun z hz => hasDerivAt_D3 c hz) b3 hy

noncomputable def K0 (s : ℂ) (n : ℕ) : ℂ := F (-s) ((n : ℝ) + 1)
def Δ (K : ℕ → ℂ) (n : ℕ) : ℂ := K n - K (n + 1)

lemma K4_eq (s : ℂ) (n : ℕ) : Δ (Δ (Δ (Δ (K0 s)))) n = D4 (-s) ((n : ℝ) + 1) := by
  simp only [Δ, K0, D4, D3, D2, D1]; push_cast; ring_nf

lemma norm_K0 (s : ℂ) (n : ℕ) : ‖K0 s n‖ = ((n : ℝ) + 1) ^ (-s.re) := by
  rw [K0, norm_F _ (by positivity)]; simp

lemma sumK0 {s : ℂ} (hs : 1 < s.re) : Summable (fun n => ‖K0 s n‖) := by
  have h : Summable (fun n : ℕ => ((n : ℝ)) ^ (-s.re)) := Real.summable_nat_rpow.mpr (by linarith)
  have h2 := (summable_nat_add_iff 1).mpr h
  refine h2.congr (fun n => ?_)
  rw [norm_K0]; push_cast; ring_nf

lemma sumΔ {K : ℕ → ℂ} (h : Summable fun n => ‖K n‖) : Summable fun n => ‖Δ K n‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => norm_sub_le _ _)
    (h.add ((summable_nat_add_iff 1).mpr h))

lemma sumMul {B K : ℕ → ℂ} {M : ℝ} (hB : ∀ n, ‖B n‖ ≤ M) (h : Summable fun n => ‖K n‖) :
    Summable fun n => B n * K n :=
  Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hB n) (norm_nonneg _))
    (h.mul_left M))

def psum (b : ℕ → ℂ) (n : ℕ) : ℂ := ∑ i ∈ range (n + 1), b i

lemma abel (b K : ℕ → ℂ) {M : ℝ} (hB : ∀ n, ‖psum b n‖ ≤ M) (hK : Summable fun n => ‖K n‖) :
    ∑' n, b n * K n = ∑' n, psum b n * Δ K n := by
  have hK1 : Summable fun n => ‖K (n + 1)‖ := (summable_nat_add_iff 1).mpr hK
  have hBK : Summable fun n => psum b n * K n := sumMul hB hK
  have hBK' : Summable fun n => psum b n * K (n + 1) := sumMul hB hK1
  let C : ℕ → ℂ := fun n => (∑ i ∈ range n, b i) * K n
  have hC : Summable C := (summable_nat_add_iff 1).mp hBK'
  have e1 : ∀ n, b n * K n = psum b n * K n - C n := by
    intro n; simp only [psum, C, Finset.sum_range_succ]; ring
  calc ∑' n, b n * K n = ∑' n, (psum b n * K n - C n) := tsum_congr e1
    _ = ∑' n, psum b n * K n - ∑' n, C n := hBK.tsum_sub hC
    _ = ∑' n, psum b n * K n - ∑' n, psum b n * K (n + 1) := by
        rw [hC.tsum_eq_zero_add]; simp [C, psum]
    _ = ∑' n, psum b n * Δ K n := by
        rw [← hBK.tsum_sub hBK']; congr 1; ext n; simp only [Δ]; ring

lemma telescope {K : ℕ → ℂ} (hK : Summable fun n => ‖K n‖) : ∑' n, Δ K n = K 0 := by
  have h0 : Summable K := hK.of_norm
  have h1 : Summable fun n => K (n + 1) := (summable_nat_add_iff 1).mpr h0
  simp only [Δ]; rw [h0.tsum_sub h1, h0.tsum_eq_zero_add]; ring

section Periodic
variable {q : ℕ}

lemma window {b : ℕ → ℂ} (hper : ∀ n, b (n + q) = b n) (m : ℕ) :
    ∑ i ∈ range q, b (m + i) = ∑ i ∈ range q, b i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← ih]
    have h1 := Finset.sum_range_succ (fun i => b (m + i)) q
    have h2 := Finset.sum_range_succ' (fun i => b (m + i)) q
    rw [hper m] at h1
    simp only [add_zero] at h2
    have e : ∑ i ∈ range q, b (m + 1 + i) = ∑ i ∈ range q, b (m + (i + 1)) := by
      apply sum_congr rfl; intro i _; congr 1; omega
    rw [e]
    exact (add_right_cancel (h1.symm.trans h2)).symm

lemma per_mul {f : ℕ → ℂ} (hf : ∀ n, f (n + q) = f n) (r k : ℕ) : f (r + q * k) = f r := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, ← add_assoc, hf, ih]

lemma psum_per {b : ℕ → ℂ} (hper : ∀ n, b (n + q) = b n) (hsum : ∑ i ∈ range q, b i = 0)
    (n : ℕ) : psum b (n + q) = psum b n := by
  simp only [psum]
  rw [show n + q + 1 = (n + 1) + q by ring, Finset.sum_range_add, window hper, hsum, add_zero]

lemma psum_bound (hq : 0 < q) {b : ℕ → ℂ} {M : ℝ} (hM : 0 ≤ M) (hper : ∀ n, b (n + q) = b n)
    (hsum : ∑ i ∈ range q, b i = 0) (hb : ∀ n, ‖b n‖ ≤ M) (n : ℕ) :
    ‖psum b n‖ ≤ q * M := by
  have e : psum b n = psum b (n % q) := by
    conv_lhs => rw [← Nat.mod_add_div n q]
    exact per_mul (psum_per hper hsum) _ _
  rw [e]
  have hr : n % q + 1 ≤ q := Nat.mod_lt n hq
  calc ‖psum b (n % q)‖ ≤ ∑ i ∈ range (n % q + 1), ‖b i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ range (n % q + 1), M := sum_le_sum fun i _ => hb i
    _ = ((n % q + 1 : ℕ) : ℝ) * M := by simp
    _ ≤ q * M := mul_le_mul_of_nonneg_right (by exact_mod_cast hr) hM

noncomputable def mean (q : ℕ) (A : ℕ → ℂ) : ℂ := (∑ i ∈ range q, A i) / q

lemma mean_bound (hq : 0 < q) {A : ℕ → ℂ} {M : ℝ} (hA : ∀ n, ‖A n‖ ≤ M) : ‖mean q A‖ ≤ M := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [mean, norm_div, Complex.norm_natCast, div_le_iff₀ hq']
  calc ‖∑ i ∈ range q, A i‖ ≤ ∑ i ∈ range q, ‖A i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ range q, M := sum_le_sum fun i _ => hA i
    _ = M * q := by simp [mul_comm]

noncomputable def ctr (q : ℕ) (b : ℕ → ℂ) (n : ℕ) : ℂ := psum b n - mean q (psum b)

lemma ctr_props (hq : 0 < q) {b : ℕ → ℂ} {M : ℝ} (hM : 0 ≤ M) (hper : ∀ n, b (n + q) = b n)
    (hsum : ∑ i ∈ range q, b i = 0) (hb : ∀ n, ‖b n‖ ≤ M) :
    (∀ n, ctr q b (n + q) = ctr q b n) ∧ (∑ i ∈ range q, ctr q b i = 0) ∧
      (∀ n, ‖ctr q b n‖ ≤ 2 * (q * M)) := by
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  refine ⟨fun n => by simp only [ctr]; rw [psum_per hper hsum], ?_, fun n => ?_⟩
  · simp only [ctr, mean]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp; ring
  · have h1 := psum_bound hq hM hper hsum hb n
    have h2 := mean_bound hq (psum_bound hq hM hper hsum hb)
    calc ‖ctr q b n‖ ≤ ‖psum b n‖ + ‖mean q (psum b)‖ := norm_sub_le _ _
      _ ≤ 2 * (q * M) := by linarith

end Periodic

lemma K4_le (z : ℂ) (n : ℕ) {R e : ℝ} (hR : ‖z‖ ≤ R) (he : -z.re - 4 ≤ e) (hz : -4 ≤ z.re) :
    ‖Δ (Δ (Δ (Δ (K0 z)))) n‖ ≤ R * ((R + 1) * ((R + 2) * ((R + 3) * 1))) * ((n : ℝ) + 1) ^ e := by
  rw [K4_eq]
  refine (D4_bound (-z) (by simp; linarith) (by positivity)).trans ?_
  have n1 : ‖-z‖ ≤ R := by rw [norm_neg]; exact hR
  have n2 : ‖-z - 1‖ ≤ R + 1 := (norm_sub_le _ _).trans (by simp; linarith)
  have n3 : ‖-z - 2‖ ≤ R + 2 := (norm_sub_le _ _).trans (by simp; linarith)
  have n4 : ‖-z - 3‖ ≤ R + 3 := (norm_sub_le _ _).trans (by simp; linarith)
  have hy : 1 ≤ (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hp : ((n : ℝ) + 1) ^ ((-z).re - 4) ≤ ((n : ℝ) + 1) ^ e :=
    Real.rpow_le_rpow_of_exponent_le hy (by simp; linarith)
  have hR0 : 0 ≤ R := le_trans (norm_nonneg _) hR
  apply mul_le_mul _ hp (by positivity) (by positivity)
  exact mul_le_mul n1
    (mul_le_mul n2
      (mul_le_mul n3 (mul_le_mul_of_nonneg_right n4 zero_le_one) (by positivity) (by linarith))
      (by positivity) (by linarith))
    (by positivity) hR0

lemma dK0 (n : ℕ) : Differentiable ℂ (fun s => K0 s n) := by
  have hne : ((((n : ℝ) + 1 : ℝ)) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]; positivity
  show Differentiable ℂ (fun s : ℂ => ((((n : ℝ) + 1 : ℝ)) : ℂ) ^ (-s))
  exact Differentiable.const_cpow differentiable_neg (Or.inl hne)

lemma dΔ (K : ℂ → ℕ → ℂ) (h : ∀ n, Differentiable ℂ (fun s => K s n)) (n : ℕ) :
    Differentiable ℂ (fun s => Δ (K s) n) := (h n).sub (h (n + 1))

lemma char_sum {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (hχ : χ ≠ 1) :
    ∑ k ∈ range d, χ (k : ZMod d) = 0 := by
  rw [← Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ k : ZMod d, χ k := by
      let e : Fin d ≃ ZMod d := Equiv.ofBijective (fun i ↦ (i.val : ZMod d)) ⟨
        fun i j hij ↦ Fin.ext (by
          simpa only [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt]
            using congrArg ZMod.val hij),
        fun k ↦ ⟨⟨k.val, k.val_lt⟩, ZMod.natCast_zmod_val k⟩⟩
      exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
    _ = 0 := χ.sum_eq_zero_of_ne_one hχ

theorem main_bound :
    ∃ A : ℝ, 0 < A ∧ ∀ (d : ℕ) [NeZero d], 2 < d →
      ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
        ∀ (t : ℝ) (w : ℂ), w ∈ Metric.closedBall ((2 : ℂ) + (t : ℂ) * Complex.I) 4 →
          ‖χ.LFunction w‖ ≤ A * ((d : ℝ) * (|t| + 2)) ^ A := by
  have hZs : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-2 : ℝ)) := by
    have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1))
    refine h.congr (fun n => ?_); push_cast; ring_nf
  set Z : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) ^ (-2 : ℝ) with hZdef
  have hZ0 : 0 ≤ Z := tsum_nonneg (fun n => by positivity)
  set A : ℝ := 83 + 5000 * Z with hAdef
  have hA4 : (4 : ℝ) ≤ A := by linarith
  refine ⟨A, by positivity, ?_⟩
  intro d _ hd χ hχ t w hw
  have hdpos : 0 < d := by omega
  have hu1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  set u : ℝ := (d : ℝ) with hu
  let b1 : ℕ → ℂ := fun n => χ ((n + 1 : ℕ) : ZMod d)
  have hb1per : ∀ n, b1 (n + d) = b1 n := by
    intro n; simp only [b1]; congr 1; push_cast; simp
  have hb1sum : ∑ i ∈ range d, b1 i = 0 := by
    have hf : ∀ n, (fun i : ℕ => χ (i : ZMod d)) (n + d) = (fun i : ℕ => χ (i : ZMod d)) n := by
      intro n; simp
    have hw1 := window (b := fun i : ℕ => χ (i : ZMod d)) hf 1
    calc ∑ i ∈ range d, b1 i = ∑ i ∈ range d, (fun i : ℕ => χ (i : ZMod d)) (1 + i) :=
          sum_congr rfl (fun i _ => by simp only [b1]; rw [add_comm])
      _ = 0 := by rw [hw1]; exact char_sum χ hχ
  have hb1 : ∀ n, ‖b1 n‖ ≤ 1 := fun n => χ.norm_le_one _
  obtain ⟨hb2per, hb2sum, hb2⟩ := ctr_props hdpos zero_le_one hb1per hb1sum hb1
  set b2 := ctr d b1 with hb2def
  obtain ⟨hb3per, hb3sum, hb3⟩ := ctr_props hdpos (by positivity) hb2per hb2sum hb2
  set b3 := ctr d b2 with hb3def
  obtain ⟨hb4per, hb4sum, hb4⟩ := ctr_props hdpos (by positivity) hb3per hb3sum hb3
  set b4 := ctr d b3 with hb4def
  have hA1 := psum_bound hdpos zero_le_one hb1per hb1sum hb1
  have hA2 := psum_bound hdpos (by positivity) hb2per hb2sum hb2
  have hA3 := psum_bound hdpos (by positivity) hb3per hb3sum hb3
  have hA4' := psum_bound hdpos (by positivity) hb4per hb4sum hb4
  set c1 := mean d (psum b1) with hc1
  set c2 := mean d (psum b2) with hc2
  set c3 := mean d (psum b3) with hc3
  have hc1b : ‖c1‖ ≤ u * 1 := mean_bound hdpos hA1
  have hc2b : ‖c2‖ ≤ u * (2 * (u * 1)) := mean_bound hdpos hA2
  have hc3b : ‖c3‖ ≤ u * (2 * (u * (2 * (u * 1)))) := mean_bound hdpos hA3
  set M4 : ℝ := u * (2 * (u * (2 * (u * (2 * (u * 1)))))) with hM4
  have hM40 : 0 ≤ M4 := by positivity
  let E : ℂ → ℂ := fun s =>
    c1 * K0 s 0 + c2 * Δ (K0 s) 0 + c3 * Δ (Δ (K0 s)) 0 +
      ∑' n, psum b4 n * Δ (Δ (Δ (Δ (K0 s)))) n
  have hrep : ∀ s : ℂ, 1 < s.re → χ.LFunction s = E s := by
    intro s hs
    have hK0 := sumK0 hs
    have hK1 := sumΔ hK0
    have hK2 := sumΔ hK1
    have hK3 := sumΔ hK2
    have e1 : χ.LFunction s = ∑' n, b1 n * K0 s n := by
      rw [DirichletCharacter.LFunction_eq_LSeries χ hs, LSeries,
        (DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs).tsum_eq_zero_add,
        LSeries.term_zero, zero_add]
      congr 1; ext n
      rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n)]
      simp only [b1, K0, F, div_eq_mul_inv, ← Complex.cpow_neg]
      push_cast; ring_nf
    have e2 : ∀ n, psum b1 n = b2 n + c1 := by intro n; simp only [hb2def, ctr]; ring
    have e3 : ∀ n, psum b2 n = b3 n + c2 := by intro n; simp only [hb3def, ctr]; ring
    have e4 : ∀ n, psum b3 n = b4 n + c3 := by intro n; simp only [hb4def, ctr]; ring
    rw [e1, abel b1 (K0 s) hA1 hK0]
    simp only [e2, add_mul]
    rw [(sumMul hb2 hK1).tsum_add (hK1.of_norm.mul_left c1), tsum_mul_left, telescope hK0,
      abel b2 (Δ (K0 s)) hA2 hK1]
    simp only [e3, add_mul]
    rw [(sumMul hb3 hK2).tsum_add (hK2.of_norm.mul_left c2), tsum_mul_left, telescope hK1,
      abel b3 (Δ (Δ (K0 s))) hA3 hK2]
    simp only [e4, add_mul]
    rw [(sumMul hb4 hK3).tsum_add (hK3.of_norm.mul_left c3), tsum_mul_left, telescope hK2,
      abel b4 (Δ (Δ (Δ (K0 s)))) hA4' hK3]
    simp only [E]; ring
  have d4 := dΔ _ (dΔ _ (dΔ _ (dΔ _ dK0)))
  have hE : DifferentiableOn ℂ E {z : ℂ | -3 < z.re} := by
    intro s hs
    have hs' : -3 < s.re := hs
    set δ : ℝ := (s.re + 3) / 2 with hδ
    set R : ℝ := ‖s‖ + 1 with hR
    let U : Set ℂ := {z : ℂ | -3 + δ < z.re} ∩ {z : ℂ | ‖z‖ < R}
    have hUo : IsOpen U := (isOpen_lt continuous_const continuous_re).inter
      (isOpen_lt continuous_norm continuous_const)
    have hsU : s ∈ U := ⟨show -3 + δ < s.re by rw [hδ]; linarith, show ‖s‖ < R by rw [hR]; linarith⟩
    have hu_sum : Summable (fun n : ℕ =>
        M4 * (R * ((R + 1) * ((R + 2) * ((R + 3) * 1)))) * ((n : ℝ) + 1) ^ (-(1 + δ))) := by
      have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith : -(1 + δ) < -1))
      refine (h.mul_left (M4 * (R * ((R + 1) * ((R + 2) * ((R + 3) * 1)))))).congr (fun n => ?_)
      push_cast; ring_nf
    have hT : DifferentiableOn ℂ (fun z => ∑' n, psum b4 n * Δ (Δ (Δ (Δ (K0 z)))) n) U := by
      refine differentiableOn_tsum_of_summable_norm hu_sum
        (fun n => ((differentiable_const _).mul (d4 n)).differentiableOn) hUo ?_
      intro n z hz
      obtain ⟨hz1, hz2⟩ := hz
      have hz1' : -3 + δ < z.re := hz1
      have hz2' : ‖z‖ < R := hz2
      rw [norm_mul]
      refine (mul_le_mul (hA4' n) (K4_le z n (e := -(1 + δ)) hz2'.le (by linarith) (by linarith))
        (norm_nonneg _) hM40).trans (le_of_eq (by ring))
    have h1 : DifferentiableAt ℂ (fun z => c1 * K0 z 0 + c2 * Δ (K0 z) 0 + c3 * Δ (Δ (K0 z)) 0) s :=
      ((((dK0 0).const_mul c1).add ((dΔ _ dK0 0).const_mul c2)).add
        ((dΔ _ (dΔ _ dK0) 0).const_mul c3)) s
    exact (h1.add (hT.differentiableAt (hUo.mem_nhds hsU))).differentiableWithinAt
  have ho : IsOpen {z : ℂ | -3 < z.re} := isOpen_lt continuous_const continuous_re
  have hcv : Convex ℝ {z : ℂ | -3 < z.re} :=
    (convex_Ioi (-3 : ℝ)).linear_preimage reCLM.toLinearMap
  have hEq : Set.EqOn χ.LFunction E {z : ℂ | -3 < z.re} := by
    refine (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd ho
      |>.eqOn_of_preconnected_of_eventuallyEq (hE.analyticOnNhd ho) hcv.isPreconnected
        (z₀ := 2) (by norm_num) ?_
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show 1 < (2 : ℂ).re by norm_num)] with z hz
    exact hrep z hz
  rw [Metric.mem_closedBall, Complex.dist_eq] at hw
  set s0 : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I with hs0
  have hre : -2 ≤ w.re := by
    have h := Complex.abs_re_le_norm (w - s0)
    have e : (w - s0).re = w.re - 2 := by simp [hs0]
    rw [e] at h
    have := (abs_le.mp (h.trans hw)).1
    linarith
  have hs0n : ‖s0‖ ≤ 2 + |t| := by
    refine (norm_add_le _ _).trans ?_
    simp [Complex.norm_real]
  have hwn : ‖w‖ ≤ |t| + 6 := by
    have h2 : ‖w‖ ≤ ‖s0‖ + ‖w - s0‖ := by
      calc ‖w‖ = ‖s0 + (w - s0)‖ := by ring_nf
        _ ≤ ‖s0‖ + ‖w - s0‖ := norm_add_le _ _
    linarith
  rw [hEq (show -3 < w.re by linarith)]
  simp only [E]
  set R : ℝ := |t| + 6 with hR
  have hR0 : 0 ≤ R := by positivity
  have hK00 : ‖K0 w 0‖ = 1 := by rw [norm_K0]; simp
  have hK01 : ‖K0 w 1‖ ≤ 4 := by
    rw [norm_K0]
    have : (((1 : ℕ) : ℝ) + 1) ^ (-w.re) ≤ (((1 : ℕ) : ℝ) + 1) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    norm_num at this ⊢
    linarith
  have hK02 : ‖K0 w 2‖ ≤ 9 := by
    rw [norm_K0]
    have : (((2 : ℕ) : ℝ) + 1) ^ (-w.re) ≤ (((2 : ℕ) : ℝ) + 1) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    norm_num at this ⊢
    linarith
  have hK10 : ‖Δ (K0 w) 0‖ ≤ 5 := by
    refine (norm_sub_le _ _).trans ?_
    rw [hK00]; linarith
  have hK20 : ‖Δ (Δ (K0 w)) 0‖ ≤ 18 := by
    have hΔ1 : ‖Δ (K0 w) 1‖ ≤ 13 := by
      refine (norm_sub_le _ _).trans ?_
      linarith
    refine (norm_sub_le _ _).trans ?_
    linarith
  have hT : ‖∑' n, psum b4 n * Δ (Δ (Δ (Δ (K0 w)))) n‖ ≤
      M4 * (R * ((R + 1) * ((R + 2) * ((R + 3) * 1)))) * Z := by
    refine tsum_of_norm_bounded
      (hZs.hasSum.mul_left (M4 * (R * ((R + 1) * ((R + 2) * ((R + 3) * 1)))))) ?_
    intro n
    rw [norm_mul]
    exact (mul_le_mul (hA4' n) (K4_le w n (e := -2) hwn (by linarith) (by linarith))
      (norm_nonneg _) hM40).trans (le_of_eq (by ring))
  set X : ℝ := |t| + 2 with hX
  have hX2 : 2 ≤ X := by have := abs_nonneg t; linarith
  have hP : R * ((R + 1) * ((R + 2) * ((R + 3) * 1))) ≤ 625 * X ^ 4 := by
    calc R * ((R + 1) * ((R + 2) * ((R + 3) * 1)))
        ≤ (5 * X) * ((5 * X) * ((5 * X) * ((5 * X) * 1))) := by gcongr <;> linarith
      _ = 625 * X ^ 4 := by ring
  have hmain :
      ‖c1 * K0 w 0 + c2 * Δ (K0 w) 0 + c3 * Δ (Δ (K0 w)) 0 +
          ∑' n, psum b4 n * Δ (Δ (Δ (Δ (K0 w)))) n‖ ≤
        u * 1 * 1 + u * (2 * (u * 1)) * 5 + u * (2 * (u * (2 * (u * 1)))) * 18 +
          M4 * (625 * X ^ 4) * Z := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, hK00]; exact mul_le_mul_of_nonneg_right hc1b zero_le_one
        · rw [norm_mul]; exact mul_le_mul hc2b hK10 (norm_nonneg _) (by positivity)
      · rw [norm_mul]; exact mul_le_mul hc3b hK20 (norm_nonneg _) (by positivity)
    · refine hT.trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP hM40) hZ0
  have hX1 : 1 ≤ X := by linarith
  have hpow4 :
      ‖c1 * K0 w 0 + c2 * Δ (K0 w) 0 + c3 * Δ (Δ (K0 w)) 0 +
          ∑' n, psum b4 n * Δ (Δ (Δ (Δ (K0 w)))) n‖ ≤
        A * (u * X) ^ (4 : ℕ) := by
    refine hmain.trans ?_
    have hv1 : u ≤ u ^ 4 * X ^ 4 :=
      (le_self_pow₀ hu1 (by norm_num)).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hX1))
    have hv2 : u ^ 2 ≤ u ^ 4 * X ^ 4 :=
      (pow_le_pow_right₀ hu1 (by norm_num)).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hX1))
    have hv3 : u ^ 3 ≤ u ^ 4 * X ^ 4 :=
      (pow_le_pow_right₀ hu1 (by norm_num)).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hX1))
    rw [hM4, hAdef, mul_pow]
    nlinarith [mul_nonneg hZ0 (by positivity : (0 : ℝ) ≤ u ^ 4 * X ^ 4)]
  refine hpow4.trans ?_
  have huX1 : 1 ≤ u * X := by nlinarith
  have hrpow : (u * X) ^ (4 : ℕ) ≤ (u * X) ^ A := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le huX1 (by norm_num; exact hA4)
  exact mul_le_mul_of_nonneg_left hrpow (by positivity)

end Abel4

namespace LandauDecomp

open Complex Metric Filter Real Finset Function
open scoped Topology BigOperators

lemma mem_cb {s₀ z : ℂ} {r : ℝ} : z ∈ closedBall s₀ r ↔ ‖z - s₀‖ ≤ r := by
  rw [mem_closedBall, dist_eq_norm]

lemma zeta_two_tail :
    ∑' n : ℕ, ite (n = 1) (0 : ℝ) (1 / (n : ℝ) ^ 2) = Real.pi ^ 2 / 6 - 1 := by
  have hz := hasSum_zeta_two
  have h := hz.summable.tsum_eq_add_tsum_ite 1
  rw [hz.tsum_eq] at h
  norm_num at h ⊢
  linarith

lemma lower_on_re_two {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (t : ℝ) :
    2 - Real.pi ^ 2 / 6 ≤ ‖χ.LFunction ((2 : ℂ) + (t : ℂ) * Complex.I)‖ := by
  set s : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I with hs
  have hre : s.re = 2 := by simp [hs]
  have hre1 : 1 < s.re := by rw [hre]; norm_num
  have hS : Summable (LSeries.term (fun n : ℕ => χ n) s) := by
    have hbd : ∀ n : ℕ, ‖LSeries.term (fun n : ℕ => χ n) s n‖ ≤ 1 / (n : ℝ) ^ 2 := by
      intro n
      by_cases hn : n = 0
      · subst hn; simp [LSeries.term]
      · rw [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
          hre, Real.rpow_two]
        have hχ : ‖χ n‖ ≤ 1 := DirichletCharacter.norm_le_one χ n
        exact div_le_div_of_nonneg_right hχ (by positivity)
    exact Summable.of_norm_bounded (by simpa using hasSum_zeta_two.summable) hbd
  have hLeq : χ.LFunction s = ∑' n : ℕ, LSeries.term (fun n : ℕ => χ n) s n :=
    DirichletCharacter.LFunction_eq_LSeries χ hre1
  rw [hLeq, hS.tsum_eq_add_tsum_ite 1]
  have h1 : LSeries.term (fun n : ℕ => χ n) s 1 = 1 := by
    simp [LSeries.term]
  rw [h1]
  have htail_bd : ‖∑' n : ℕ, ite (n = 1) (0 : ℂ) (LSeries.term (fun n : ℕ => χ n) s n)‖ ≤
      Real.pi ^ 2 / 6 - 1 := by
    rw [← zeta_two_tail]
    have hz2 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) := hasSum_zeta_two.summable
    have hsum_r : Summable (fun n : ℕ => ite (n = 1) (0 : ℝ) (1 / (n : ℝ) ^ 2)) :=
      Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
        (fun n => by by_cases h : n = 1 <;> simp [h]) hz2
    refine norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun n => norm_nonneg _) ?_ hsum_r) |>.trans
      (Summable.tsum_le_tsum ?_ (Summable.of_nonneg_of_le (fun n => norm_nonneg _) ?_ hsum_r) hsum_r)
    all_goals
      intro n
      by_cases hne : n = 1
      · simp [hne]
      · simp only [hne, ↓reduceIte]
        by_cases hn0 : n = 0
        · subst hn0; simp [LSeries.term]
        · rw [LSeries.term_of_ne_zero hn0, norm_div,
            Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0), hre, Real.rpow_two]
          exact div_le_div_of_nonneg_right (DirichletCharacter.norm_le_one χ n) (by positivity)
  have htri := norm_sub_norm_le (1 : ℂ) (-(∑' n : ℕ, ite (n = 1) (0 : ℂ) (LSeries.term (fun n : ℕ => χ n) s n)))
  simp only [sub_neg_eq_add, norm_neg, norm_one] at htri
  linarith

lemma lower_const_pos : (0 : ℝ) < 2 - Real.pi ^ 2 / 6 := by
  have hp : Real.pi < 3.15 := Real.pi_lt_d2
  nlinarith [Real.pi_pos]

lemma norm_logDeriv_zero_free (g : ℂ → ℂ) (s₀ : ℂ) (K : ℝ) (hK : 0 < K)
    (hgd : DifferentiableOn ℂ g (closedBall s₀ (3 / 2)))
    (hne : ∀ z ∈ closedBall s₀ (5 / 4), g z ≠ 0)
    (hbd : ∀ z ∈ closedBall s₀ (5 / 4), ‖g z‖ ≤ Real.exp K * ‖g s₀‖)
    (s : ℂ) (hs : s ∈ closedBall s₀ 1) :
    ‖deriv g s / g s‖ ≤ 144 * K := by
  rw [mem_cb] at hs
  have hmemU : ∀ z ∈ ball s₀ (5 / 4), ‖z - s₀‖ < 5 / 4 := fun z hz => by
    rw [mem_ball, dist_eq_norm] at hz; exact hz
  have hgU : ∀ z ∈ ball s₀ (5 / 4), g z ≠ 0 := fun z hz => hne z (mem_cb.mpr (hmemU z hz).le)
  have han : AnalyticOnNhd ℂ g (ball s₀ (3 / 2)) :=
    (hgd.mono ball_subset_closedBall).analyticOnNhd isOpen_ball
  have hsub : ball s₀ (5 / 4) ⊆ ball s₀ (3 / 2) := ball_subset_ball (by norm_num)
  have hgdA : ∀ z ∈ ball s₀ (5 / 4), DifferentiableAt ℂ g z := fun z hz =>
    (han z (hsub hz)).differentiableAt
  have hqd : DifferentiableOn ℂ (fun z => deriv g z / g z) (ball s₀ (5 / 4)) := fun z hz =>
    (((han z (hsub hz)).deriv).differentiableAt.div (hgdA z hz) (hgU z hz)).differentiableWithinAt
  obtain ⟨F, hF0, hF⟩ := (hqd.isExactOn_ball).with_val_at s₀ 0
  have hu : ∀ z ∈ ball s₀ (5 / 4), HasDerivAt (fun w => g w * Complex.exp (-F w)) 0 z := by
    intro z hz
    have hgz := hgU z hz
    have h3 := (hgdA z hz).hasDerivAt.mul ((hF z hz).neg).cexp
    refine h3.congr_deriv ?_
    field_simp [hgz]
    ring
  have hs0U : s₀ ∈ ball s₀ (5 / 4) := mem_ball_self (by norm_num)
  have hconst : ∀ z ∈ ball s₀ (5 / 4), g z * Complex.exp (-F z) = g s₀ := by
    intro z hz
    have := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball s₀ (5 / 4)).isPreconnected
      (fun w hw => (hu w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => by simpa using (hu w hw).deriv) hz hs0U
    simpa [hF0] using this
  have hre : ∀ z ∈ ball s₀ (5 / 4), (F z).re ≤ K := by
    intro z hz
    have hgz : g z = g s₀ * Complex.exp (F z) := by
      rw [← hconst z hz, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    have hb := hbd z (mem_cb.mpr (hmemU z hz).le)
    have hg0 : 0 < ‖g s₀‖ := norm_pos_iff.mpr (hne s₀ (mem_closedBall_self (by norm_num)))
    rw [hgz, norm_mul, Complex.norm_exp] at hb
    exact Real.exp_le_exp.mp (by nlinarith)
  have hBC : ∀ z, ‖z - s₀‖ ≤ 9 / 8 → ‖F z‖ ≤ 18 * K := by
    intro z hz
    have hin : ∀ w ∈ ball (0 : ℂ) (5 / 4), s₀ + w ∈ ball s₀ (5 / 4) := by
      intro w hw
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      rw [mem_ball, dist_zero_right] at hw; exact hw
    have hhd : DifferentiableOn ℂ (fun w => F (s₀ + w)) (ball 0 (5 / 4)) := fun w hw =>
      ((hF _ (hin w hw)).differentiableAt.comp w
        (differentiableAt_id.const_add s₀)).differentiableWithinAt
    have hmaps : Set.MapsTo (fun w => F (s₀ + w)) (ball 0 (5 / 4)) {z | z.re ≤ K} :=
      fun w hw => hre _ (hin w hw)
    have hw : z - s₀ ∈ ball (0 : ℂ) (5 / 4) := by
      rw [mem_ball, dist_zero_right]; linarith
    have key := Complex.borelCaratheodory_zero hK hhd hmaps (by norm_num) hw (by simp [hF0])
    have e : s₀ + (z - s₀) = z := by ring
    simp only [e] at key
    calc ‖F z‖ ≤ 2 * K * ‖z - s₀‖ / (5 / 4 - ‖z - s₀‖) := key
      _ ≤ 18 * K := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith [mul_le_mul_of_nonneg_left hz hK.le]
  have hsU : closedBall s (1 / 8) ⊆ ball s₀ (5 / 4) := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    rw [mem_ball, dist_eq_norm, ← sub_add_sub_cancel z s s₀]
    calc ‖(z - s) + (s - s₀)‖ ≤ ‖z - s‖ + ‖s - s₀‖ := norm_add_le _ _
      _ < 5 / 4 := by linarith
  have hFd : DifferentiableOn ℂ F (ball s₀ (5 / 4)) := fun z hz =>
    (hF z hz).differentiableAt.differentiableWithinAt
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 1 / 8)
    (hFd.diffContOnCl_ball hsU) (C := 18 * K) (fun z hz => hBC z (by
      rw [mem_sphere, dist_eq_norm] at hz
      rw [← sub_add_sub_cancel z s s₀]
      calc ‖(z - s) + (s - s₀)‖ ≤ ‖z - s‖ + ‖s - s₀‖ := norm_add_le _ _
        _ ≤ 9 / 8 := by linarith))
  have hsU' : s ∈ ball s₀ (5 / 4) := hsU (mem_closedBall_self (by norm_num))
  rw [(hF s hsU').deriv] at hcauchy
  have e6 : 18 * K / (1 / 8) = 144 * K := by ring
  linarith

private lemma factor' (f : ℂ → ℂ) (ρ : ℂ) (h : f ρ = 0) (z : ℂ) : f z = (z - ρ) * dslope f ρ z := by
  have := sub_smul_dslope f ρ z
  rw [h, sub_zero, smul_eq_mul] at this
  exact this.symm

private lemma diff_dslope' (f : ℂ → ℂ) (s₀ ρ : ℂ) (hf : DifferentiableOn ℂ f (closedBall s₀ (3 / 2)))
    (hρ : ‖ρ - s₀‖ ≤ 5 / 4) :
    DifferentiableOn ℂ (dslope f ρ) (closedBall s₀ (3 / 2)) := by
  have hn : closedBall s₀ (3 / 2) ∈ nhds ρ :=
    closedBall_mem_nhds_of_mem (by rw [mem_ball, dist_eq_norm]; linarith)
  exact (Complex.differentiableOn_dslope hn).mpr hf

private lemma maxmod (f : ℂ → ℂ) (s₀ ρ : ℂ) (E : ℝ) (hE : 0 ≤ E)
    (hf : DifferentiableOn ℂ f (closedBall s₀ (3 / 2)))
    (hbd : ∀ z ∈ closedBall s₀ (3 / 2), ‖f z‖ ≤ E * ‖f s₀‖)
    (hρ0 : f ρ = 0) (hρ2 : ‖ρ - s₀‖ ≤ 5 / 4) :
    ∀ z ∈ closedBall s₀ (3 / 2), ‖dslope f ρ z‖ ≤ (E * 5) * ‖dslope f ρ s₀‖ := by
  intro z hz
  have hfg := factor' f ρ hρ0
  have hgd := diff_dslope' f s₀ ρ hf hρ2
  have hn0 : ‖f s₀‖ = ‖s₀ - ρ‖ * ‖dslope f ρ s₀‖ := by rw [hfg s₀, norm_mul]
  have hsr : ‖s₀ - ρ‖ ≤ 5 / 4 := by rw [norm_sub_rev]; exact hρ2
  have h3 : ‖f s₀‖ ≤ 5 / 4 * ‖dslope f ρ s₀‖ := by
    rw [hn0]; exact mul_le_mul_of_nonneg_right hsr (norm_nonneg _)
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball s₀ (3 / 2))
    Metric.isBounded_ball (hgd.diffContOnCl_ball subset_rfl) ?_ ?_
  · rw [frontier_ball s₀ (by norm_num)]
    intro w hw
    have hw' : w ∈ closedBall s₀ (3 / 2) := sphere_subset_closedBall hw
    rw [mem_sphere_iff_norm] at hw
    have htri := norm_sub_le_norm_sub_add_norm_sub w ρ s₀
    have h2 : 1 / 4 ≤ ‖w - ρ‖ := by linarith
    have h1 : ‖w - ρ‖ * ‖dslope f ρ w‖ ≤ E * ‖f s₀‖ := by
      rw [← norm_mul, ← hfg w]; exact hbd w hw'
    nlinarith [mul_le_mul_of_nonneg_right h2 (norm_nonneg (dslope f ρ w)),
      mul_le_mul_of_nonneg_left h3 hE, norm_nonneg (dslope f ρ s₀)]
  · rw [closure_ball s₀ (by norm_num)]; exact hz

private lemma ord_ne_top (f : ℂ → ℂ) (s₀ : ℂ) (hf : DifferentiableOn ℂ f (closedBall s₀ (3 / 2)))
    (hf0 : f s₀ ≠ 0) (x : ℂ) (hx : ‖x - s₀‖ ≤ 5 / 4) :
    analyticOrderAt f x ≠ ⊤ := by
  have han : AnalyticOnNhd ℂ f (ball s₀ (3 / 2)) :=
    (hf.mono ball_subset_closedBall).analyticOnNhd isOpen_ball
  have h0 : analyticOrderAt f s₀ ≠ ⊤ := by
    rw [analyticOrderAt_eq_zero.mpr (Or.inr hf0)]
    exact ENat.zero_ne_top
  exact han.analyticOrderAt_ne_top_of_isPreconnected (convex_ball s₀ (3 / 2)).isPreconnected
    (mem_ball_self (by norm_num)) (by rw [mem_ball, dist_eq_norm]; linarith) h0

private lemma zeros_finite (f : ℂ → ℂ) (s₀ : ℂ) (hf : DifferentiableOn ℂ f (closedBall s₀ (3 / 2)))
    (hf0 : f s₀ ≠ 0) :
    {z : ℂ | ‖z - s₀‖ ≤ 5 / 4 ∧ f z = 0}.Finite := by
  by_contra hinf
  have hK : IsCompact (Metric.closedBall s₀ (5 / 4)) := isCompact_closedBall s₀ _
  have hsub : {z : ℂ | ‖z - s₀‖ ≤ 5 / 4 ∧ f z = 0} ⊆ Metric.closedBall s₀ (5 / 4) := fun z hz => by
    rw [Metric.mem_closedBall, dist_eq_norm]; exact hz.1
  obtain ⟨x, hxK, hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hK hsub
  have hfr : ∃ᶠ z in nhdsWithin x {x}ᶜ, f z = 0 := by
    rw [accPt_iff_frequently_nhdsNE] at hx
    exact hx.mono fun z hz => hz.2
  have han : AnalyticOnNhd ℂ f (ball s₀ (3 / 2)) :=
    (hf.mono ball_subset_closedBall).analyticOnNhd isOpen_ball
  have hxU : x ∈ ball s₀ (3 / 2) := closedBall_subset_ball (by norm_num) hxK
  exact hf0 (han.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball s₀ (3 / 2)).isPreconnected
    hxU hfr (mem_ball_self (by norm_num)))

private lemma main_ind_exact (s₀ : ℂ) (Z : Finset ℂ) (hZs : ∀ x ∈ Z, ‖x - s₀‖ ≤ 5 / 4) :
    ∀ n : ℕ, ∀ f : ℂ → ℂ, ∀ E : ℝ, 0 ≤ E →
    DifferentiableOn ℂ f (closedBall s₀ (3 / 2)) → f s₀ ≠ 0 →
    (∀ z ∈ closedBall s₀ (3 / 2), ‖f z‖ ≤ E * ‖f s₀‖) →
    (∀ z : ℂ, ‖z - s₀‖ ≤ 5 / 4 → f z = 0 → z ∈ Z) →
    ∑ x ∈ Z, analyticOrderNatAt f x = n →
    ∃ (L : List ℂ) (g : ℂ → ℂ), DifferentiableOn ℂ g (closedBall s₀ (3 / 2)) ∧
      (∀ z : ℂ, f z = (L.map (fun ρ => z - ρ)).prod * g z) ∧
      L.length = n ∧
      (∀ ρ ∈ L, ‖ρ - s₀‖ ≤ 5 / 4) ∧
      (∀ x : ℂ, ‖x - s₀‖ ≤ 5 / 4 → L.count x = analyticOrderNatAt f x) ∧
      (∀ z ∈ closedBall s₀ (5 / 4), g z ≠ 0) ∧
      (∀ z ∈ closedBall s₀ (3 / 2), ‖g z‖ ≤ (E * 5 ^ n) * ‖g s₀‖) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro f E hE hf hf0 hbd hZ hn
  by_cases hex : ∃ ρ, ‖ρ - s₀‖ ≤ 5 / 4 ∧ f ρ = 0
  · obtain ⟨ρ, hρ2, hρ0⟩ := hex
    have hfg := factor' f ρ hρ0
    have hgd := diff_dslope' f s₀ ρ hf hρ2
    have hg0 : dslope f ρ s₀ ≠ 0 := by
      intro h; apply hf0; rw [hfg, h, mul_zero]
    have hgb := maxmod f s₀ ρ E hE hf hbd hρ0 hρ2
    have hgZ : ∀ z, ‖z - s₀‖ ≤ 5 / 4 → dslope f ρ z = 0 → z ∈ Z := fun z hz h0 =>
      hZ z hz (by rw [hfg, h0, mul_zero])
    have hρZ : ρ ∈ Z := hZ ρ hρ2 hρ0
    have hfun : f = (fun z => z - ρ) * dslope f ρ := funext fun z => hfg z
    have hlin_top : ∀ x, analyticOrderAt (fun z => z - ρ) x ≠ ⊤ := fun x => by
      by_cases h : x = ρ
      · subst h; simp
      · simp [h]
    have hanG : AnalyticOnNhd ℂ (dslope f ρ) (ball s₀ (3 / 2)) :=
      (hgd.mono ball_subset_closedBall).analyticOnNhd isOpen_ball
    have hord_any : ∀ x : ℂ, ‖x - s₀‖ ≤ 5 / 4 → analyticOrderNatAt f x =
        (if x = ρ then 1 else 0) + analyticOrderNatAt (dslope f ρ) x := by
      intro x hx
      have h := analyticOrderNatAt_mul (by fun_prop)
        (hanG x (by rw [mem_ball, dist_eq_norm]; linarith)) (hlin_top x)
        (ord_ne_top _ s₀ hgd hg0 x hx)
      rw [← hfun] at h
      have hlin : analyticOrderNatAt (fun z => z - ρ) x = if x = ρ then 1 else 0 := by
        split_ifs with h'
        · subst h'; simp [analyticOrderNatAt]
        · simp [analyticOrderNatAt, h']
      rw [h, hlin]
    have hsum : ∑ x ∈ Z, analyticOrderNatAt f x =
        1 + ∑ x ∈ Z, analyticOrderNatAt (dslope f ρ) x := by
      rw [Finset.sum_congr rfl (fun x hx => hord_any x (hZs x hx)), Finset.sum_add_distrib,
        Finset.sum_ite_eq' Z ρ (fun _ => 1)]
      simp [hρZ]
    obtain ⟨L, g', hg'd, hfg', hlen, hL, hcnt, hne', hb'⟩ :=
      ih _ (by omega) (dslope f ρ) (E * 5) (by positivity) hgd hg0 hgb hgZ rfl
    refine ⟨ρ :: L, g', hg'd, ?_, ?_, ?_, ?_, hne', ?_⟩
    · intro z; rw [hfg z, hfg' z]; simp only [List.map_cons, List.prod_cons, mul_assoc]
    · simp only [List.length_cons, hlen]; omega
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | h
      · exact hρ2
      · exact hL r h
    · intro x hx
      rw [hord_any x hx, List.count_cons, hcnt x hx]
      by_cases hxr : x = ρ
      · subst hxr; simp [add_comm]
      · simp [hxr, beq_false_of_ne (Ne.symm hxr)]
    · have hn' : n = 1 + ∑ x ∈ Z, analyticOrderNatAt (dslope f ρ) x := by rw [← hn, hsum]
      intro z hz
      calc ‖g' z‖ ≤ E * 5 * 5 ^ (∑ x ∈ Z, analyticOrderNatAt (dslope f ρ) x) * ‖g' s₀‖ := hb' z hz
        _ = E * 5 ^ n * ‖g' s₀‖ := by rw [hn', pow_add]; ring
  · push Not at hex
    have hn0 : n = 0 := by
      rw [← hn]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hx0 : f x ≠ 0 := hex x (hZs x hx)
      rw [analyticOrderNatAt, analyticOrderAt_eq_zero.mpr (Or.inr hx0)]
      simp
    refine ⟨[], f, hf, fun z => by simp, by simp [hn0], fun _ h => by simp at h, ?_,
      fun z hz => hex z (mem_cb.mp hz), ?_⟩
    · intro x hx
      have hx0 : f x ≠ 0 := hex x hx
      rw [analyticOrderNatAt, analyticOrderAt_eq_zero.mpr (Or.inr hx0)]
      simp
    · intro z hz; rw [hn0, pow_zero, mul_one]; exact hbd z hz

private lemma jensen_count_unit (f : ℂ → ℂ) (s₀ : ℂ) (M : ℝ) (hM : 1 < M)
    (hf : DifferentiableOn ℂ f (closedBall s₀ (3 / 2))) (hf0 : f s₀ ≠ 0)
    (hbd : ∀ z ∈ closedBall s₀ (3 / 2), ‖f z‖ ≤ M * ‖f s₀‖)
    (Z : Finset ℂ) (hZs : ∀ x ∈ Z, ‖x - s₀‖ ≤ 5 / 4) :
    ((∑ x ∈ Z, analyticOrderNatAt f x : ℕ) : ℝ) ≤
      Real.log M / Real.log ((7 / 5 : ℝ) / (5 / 4)) := by
  have han : AnalyticOnNhd ℂ f (ball s₀ (3 / 2)) :=
    (hf.mono ball_subset_closedBall).analyticOnNhd isOpen_ball
  let a : ℂ := (f s₀)⁻¹
  let g : ℂ → ℂ := fun z => a * f z
  have ha_ne : a ≠ 0 := inv_ne_zero hf0
  have hga : AnalyticOnNhd ℂ g (closedBall s₀ |(7 / 5 : ℝ)|) := by
    rw [abs_of_pos (by norm_num)]
    exact (analyticOnNhd_const (v := a)).mul (han.mono (closedBall_subset_ball (by norm_num)))
  have hg0 : g s₀ = 1 := inv_mul_cancel₀ hf0
  have hgb : ∀ z ∈ sphere s₀ |(7 / 5 : ℝ)|, ‖g z‖ ≤ M := by
    intro z hz
    rw [abs_of_pos (by norm_num)] at hz
    have hmem : z ∈ closedBall s₀ (3 / 2) :=
      closedBall_subset_closedBall (by norm_num) (sphere_subset_closedBall hz)
    have hfz := hbd z hmem
    have hf0pos : 0 < ‖f s₀‖ := norm_pos_iff.mpr hf0
    show ‖a * f z‖ ≤ M
    rw [norm_mul, norm_inv, inv_mul_le_iff₀ hf0pos]
    linarith
  have hJ := AnalyticOnNhd.sum_divisor_le (c := s₀) (r := 5 / 4) (R := 7 / 5) (M := M) (f := g)
    (by norm_num) (by norm_num) hM.le hga (by rw [hg0]; exact one_ne_zero) hgb
  rw [hg0, norm_one, div_one] at hJ
  have hsup : (Function.support (MeromorphicOn.divisor g (closedBall s₀ |(5 / 4 : ℝ)|))).Finite :=
    (MeromorphicOn.divisor g (closedBall s₀ |(5 / 4 : ℝ)|)).finiteSupport (isCompact_closedBall _ _)
  have hga54 : AnalyticOnNhd ℂ g (closedBall s₀ |(5 / 4 : ℝ)|) :=
    hga.mono (closedBall_subset_closedBall (by norm_num))
  have hdiv_nonneg : ∀ u : ℂ, 0 ≤ MeromorphicOn.divisor g (closedBall s₀ |(5 / 4 : ℝ)|) u :=
    MeromorphicOn.AnalyticOnNhd.divisor_nonneg hga54
  have hsum_le : (∑ x ∈ Z, (analyticOrderNatAt f x : ℤ)) ≤
      ∑ᶠ u : ℂ, MeromorphicOn.divisor g (closedBall s₀ |(5 / 4 : ℝ)|) u := by
    rw [finsum_eq_sum _ hsup]
    have hZsub : ∀ x ∈ Z, (analyticOrderNatAt f x : ℤ) ≤
        MeromorphicOn.divisor g (closedBall s₀ |(5 / 4 : ℝ)|) x := by
      intro x hx
      have hx_cb : x ∈ closedBall s₀ |(5 / 4 : ℝ)| := by
        rw [abs_of_pos (by norm_num), mem_cb]; exact hZs x hx
      rw [MeromorphicOn.divisor_apply (hga.mono (closedBall_subset_closedBall (by norm_num))).meromorphicOn hx_cb]
      have hfu : AnalyticAt ℂ f x := han x (by rw [mem_ball, dist_eq_norm]; linarith [hZs x hx])
      have hgu : AnalyticAt ℂ g x := (analyticAt_const (v := a)).mul hfu
      have hord_eq : analyticOrderAt g x = analyticOrderAt f x := by
        have hmul := analyticOrderAt_mul (f := fun _ : ℂ => a) (g := f) (analyticAt_const (v := a)) hfu
        have h0 : analyticOrderAt (fun _ : ℂ => a) x = 0 := analyticOrderAt_eq_zero.mpr (Or.inr ha_ne)
        rw [h0, zero_add] at hmul
        exact hmul
      rw [hgu.meromorphicOrderAt_eq, hord_eq]
      have hne : analyticOrderAt f x ≠ ⊤ := ord_ne_top f s₀ hf hf0 x (hZs x hx)
      rw [analyticOrderNatAt, ← ENat.natCast_toNat hne]
      simp
    calc ∑ x ∈ Z, (analyticOrderNatAt f x : ℤ)
        ≤ ∑ x ∈ Z, MeromorphicOn.divisor g (closedBall s₀ |(5 / 4 : ℝ)|) x :=
          Finset.sum_le_sum hZsub
      _ ≤ ∑ x ∈ Z ∪ hsup.toFinset, MeromorphicOn.divisor g (closedBall s₀ |(5 / 4 : ℝ)|) x :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun u _ _ => hdiv_nonneg u)
      _ = ∑ x ∈ hsup.toFinset, MeromorphicOn.divisor g (closedBall s₀ |(5 / 4 : ℝ)|) x := by
          refine (Finset.sum_subset Finset.subset_union_right fun u _ hu => ?_).symm
          rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hu
          exact hu
  have hcast : ((∑ x ∈ Z, analyticOrderNatAt f x : ℕ) : ℝ) ≤
      ((∑ᶠ u : ℂ, MeromorphicOn.divisor g (closedBall s₀ |(5 / 4 : ℝ)|) u : ℤ) : ℝ) := by
    exact_mod_cast hsum_le
  exact hcast.trans hJ

lemma logDeriv_list_prod_mul (L : List ℂ) (g : ℂ → ℂ) (z : ℂ)
    (hg : DifferentiableAt ℂ g z) (hg0 : g z ≠ 0) (hL : ∀ ρ ∈ L, z ≠ ρ) :
    deriv (fun w => (L.map (fun ρ => w - ρ)).prod * g w) z /
      ((L.map (fun ρ => z - ρ)).prod * g z) =
    deriv g z / g z + (L.map (fun ρ => (z - ρ)⁻¹)).sum := by
  induction L with
  | nil => simp
  | cons ρ L ih =>
    have hzρ : z - ρ ≠ 0 := sub_ne_zero.mpr (hL ρ List.mem_cons_self)
    have hL' : ∀ r ∈ L, z ≠ r := fun r hr => hL r (List.mem_cons_of_mem ρ hr)
    have hprod_L : (L.map (fun r => z - r)).prod ≠ 0 := by
      refine List.prod_ne_zero ?_
      intro h0
      obtain ⟨r, hr, hzr⟩ := List.mem_map.mp h0
      exact sub_ne_zero.mpr (hL' r hr) hzr
    have hprod_ne : (L.map (fun r => z - r)).prod * g z ≠ 0 := mul_ne_zero hprod_L hg0
    have hdiff_tail : DifferentiableAt ℂ (fun w => (L.map (fun r => w - r)).prod * g w) z := by
      have hp : DifferentiableAt ℂ (fun w => (L.map (fun r => w - r)).prod) z := by
        clear ih hL hL' hprod_L hprod_ne
        induction L with
        | nil => exact differentiableAt_const 1
        | cons r L' ih' =>
          simp only [List.map_cons, List.prod_cons]
          exact (differentiableAt_id.sub_const r).mul ih'
      exact hp.mul hg
    have hfun : (fun w => ((ρ :: L).map (fun r => w - r)).prod * g w) =
        fun w => (w - ρ) * ((L.map (fun r => w - r)).prod * g w) := by
      funext w; simp only [List.map_cons, List.prod_cons, mul_assoc]
    rw [hfun]
    have hder : HasDerivAt (fun w => (w - ρ) * ((L.map (fun r => w - r)).prod * g w))
        (1 * ((L.map (fun r => z - r)).prod * g z) +
          (z - ρ) * deriv (fun w => (L.map (fun r => w - r)).prod * g w) z) z :=
      (hasDerivAt_id z |>.sub_const ρ).mul hdiff_tail.hasDerivAt
    rw [hder.deriv]
    have hstep : (1 * ((L.map (fun r => z - r)).prod * g z) +
          (z - ρ) * deriv (fun w => (L.map (fun r => w - r)).prod * g w) z) /
          ((z - ρ) * ((L.map (fun r => z - r)).prod * g z)) =
        (z - ρ)⁻¹ + deriv (fun w => (L.map (fun r => w - r)).prod * g w) z /
          ((L.map (fun r => z - r)).prod * g z) := by
      field_simp [hzρ, hprod_L, hg0]
    simp only [List.map_cons, List.prod_cons, List.sum_cons, mul_assoc]
    rw [hstep, ih hL']
    ring

lemma landau_decomp_LFunction :
    ∃ C_L : ℝ, 0 < C_L ∧ ∀ (d : ℕ) [NeZero d], 2 < d →
      ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → ∀ t₀ : ℝ,
        let s₀ : ℂ := (2 : ℂ) + (t₀ : ℂ) * Complex.I
        ∃ (L : List ℂ) (g : ℂ → ℂ),
          DifferentiableOn ℂ g (closedBall s₀ (39 / 10)) ∧
          (∀ z : ℂ, χ.LFunction z = (L.map (fun ρ => z - ρ)).prod * g z) ∧
          (∀ ρ ∈ L, ‖ρ - s₀‖ ≤ 13 / 4 ∧ χ.LFunction ρ = 0) ∧
          (∀ ρ : ℂ, ‖ρ - s₀‖ ≤ 13 / 4 → L.count ρ = analyticOrderNatAt χ.LFunction ρ) ∧
          (L.length : ℝ) ≤ C_L * Real.log ((d : ℝ) * (|t₀| + 2)) ∧
          (∀ z ∈ closedBall s₀ (13 / 4), g z ≠ 0) ∧
          (∀ z ∈ closedBall s₀ (13 / 5),
            ‖deriv g z / g z‖ ≤ C_L * Real.log ((d : ℝ) * (|t₀| + 2))) := by
  obtain ⟨A, hA_pos, hAbel⟩ := Abel4.main_bound
  set m₀ : ℝ := 2 - Real.pi ^ 2 / 6
  have hm₀_pos : 0 < m₀ := lower_const_pos
  set cJ : ℝ := Real.log ((7 / 5 : ℝ) / (5 / 4))
  have hcJ_pos : 0 < cJ := Real.log_pos (by norm_num)
  set K₁ : ℝ := max 1 (A + |Real.log (A / m₀)| + 1)
  have hK₁_pos : 0 < K₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set C_L : ℝ := max (K₁ / cJ) (144 * (K₁ + (K₁ / cJ) * Real.log 5) / (13 / 5))
  have hC_L_pos : 0 < C_L := by
    have : 0 < K₁ / cJ := div_pos hK₁_pos hcJ_pos
    exact lt_of_lt_of_le this (le_max_left _ _)
  refine ⟨C_L, hC_L_pos, ?_⟩
  intro d hNZ hd χ hprim t₀
  set s₀ : ℂ := (2 : ℂ) + (t₀ : ℂ) * Complex.I with hs₀_def
  set sc : ℝ := 13 / 5 with hsc_def
  have hsc_pos : (0 : ℝ) < sc := by norm_num [hsc_def]
  have hχ1 : χ ≠ 1 := by
    rintro rfl
    rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_one] at hprim
    omega
  set X : ℝ := (d : ℝ) * (|t₀| + 2) with hX_def
  have hX6 : (6 : ℝ) ≤ X := by
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have ht2 : (2 : ℝ) ≤ |t₀| + 2 := by linarith [abs_nonneg t₀]
    nlinarith
  have hlogX1 : (1 : ℝ) ≤ Real.log X := by
    have h1 : Real.exp 1 ≤ X := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have hlogX_pos : 0 < Real.log X := by linarith
  -- Rescale: f(u) = χ.LFunction (s₀ + sc * u)
  let f : ℂ → ℂ := fun u => χ.LFunction (s₀ + (sc : ℂ) * u)
  have hf_diff : Differentiable ℂ f := fun u =>
    (DirichletCharacter.differentiable_LFunction hχ1 _).comp u
      ((differentiableAt_const s₀).add ((differentiableAt_const (sc : ℂ)).mul differentiableAt_id))
  have hf0_norm : m₀ ≤ ‖f 0‖ := by
    simpa [f, s₀, m₀] using lower_on_re_two χ t₀
  have hf0 : f 0 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hm₀_pos hf0_norm)
  set M : ℝ := Real.exp (K₁ * Real.log X) with hM_def
  have hM1 : 1 < M := by
    rw [hM_def, Real.one_lt_exp_iff]
    exact mul_pos hK₁_pos hlogX_pos
  have hf_bd : ∀ u ∈ closedBall (0 : ℂ) (3 / 2), ‖f u‖ ≤ M * ‖f 0‖ := by
    intro u hu
    have hu' : ‖u‖ ≤ 3 / 2 := by simpa [mem_cb] using hu
    have hmem4 : s₀ + (sc : ℂ) * u ∈ closedBall s₀ 4 := by
      rw [mem_cb, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsc_pos.le]
      rw [hsc_def]; linarith
    have h1 : ‖f u‖ ≤ A * X ^ A := hAbel d hd χ hχ1 t₀ _ hmem4
    have h2 : A * X ^ A / m₀ ≤ M := by
      have heq : A * X ^ A / m₀ = A / m₀ * X ^ A := by ring
      rw [heq]
      have hpos1 : 0 < A / m₀ * X ^ A := by positivity
      rw [← Real.exp_log hpos1, hM_def, Real.exp_le_exp]
      rw [Real.log_mul (div_pos hA_pos hm₀_pos).ne' (Real.rpow_pos_of_pos (by linarith) A).ne',
        Real.log_rpow (by linarith)]
      have hle1 : Real.log (A / m₀) ≤ |Real.log (A / m₀)| := le_abs_self _
      have hle2 : A + |Real.log (A / m₀)| + 1 ≤ K₁ := le_max_right _ _
      nlinarith [abs_nonneg (Real.log (A / m₀))]
    have h3 : A * X ^ A ≤ M * m₀ := (div_le_iff₀ hm₀_pos).mp h2
    exact h1.trans (h3.trans (mul_le_mul_of_nonneg_left hf0_norm (by positivity)))
  have hfin := zeros_finite f 0 hf_diff.differentiableOn hf0
  let Zf : Finset ℂ := hfin.toFinset
  have hZfs : ∀ x ∈ Zf, ‖x - 0‖ ≤ 5 / 4 := fun x hx => by
    rw [sub_zero]; exact (hfin.mem_toFinset.mp hx).1 |> fun h => by simpa using h
  have hZmem : ∀ z : ℂ, ‖z - 0‖ ≤ 5 / 4 → f z = 0 → z ∈ Zf := fun z hz h0 =>
    hfin.mem_toFinset.mpr ⟨hz, h0⟩
  set n : ℕ := ∑ x ∈ Zf, analyticOrderNatAt f x
  have hn_jensen : (n : ℝ) ≤ (K₁ / cJ) * Real.log X := by
    have hJ := jensen_count_unit f 0 M hM1 hf_diff.differentiableOn hf0 hf_bd Zf hZfs
    rw [hM_def, Real.log_exp] at hJ
    calc (n : ℝ) ≤ K₁ * Real.log X / cJ := hJ
      _ = (K₁ / cJ) * Real.log X := by ring
  obtain ⟨Lu, gu, hgu_diff, hfu_eq, hLu_len, hLu_bd, hLu_cnt, hgu_ne, hgu_bd⟩ :=
    main_ind_exact 0 Zf hZfs n f M (by linarith [hM1]) hf_diff.differentiableOn hf0 hf_bd hZmem rfl
  -- Map back to z-coordinates: z = s₀ + sc * u, u = (z - s₀) / sc
  let L : List ℂ := Lu.map (fun u => s₀ + (sc : ℂ) * u)
  let g : ℂ → ℂ := fun z => ((sc : ℂ) ^ n)⁻¹ * gu ((z - s₀) / (sc : ℂ))
  have hscC : (sc : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsc_pos.ne'
  have hL_len : L.length = n := by simp [L, hLu_len]
  have hprod_map : ∀ z : ℂ, (L.map (fun ρ => z - ρ)).prod =
      (sc : ℂ) ^ n * (Lu.map (fun u => (z - s₀) / (sc : ℂ) - u)).prod := by
    intro z
    rw [← hLu_len]
    dsimp only [L]
    rw [List.map_map]
    clear hgu_diff hfu_eq hLu_len hLu_bd hLu_cnt hgu_ne hgu_bd hL_len
    induction Lu with
    | nil => simp
    | cons u Lu' ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, Function.comp_apply, pow_succ', ih]
      have h1 : z - (s₀ + (sc : ℂ) * u) = (sc : ℂ) * ((z - s₀) / (sc : ℂ) - u) := by
        field_simp [hscC]; ring
      rw [h1]; ring
  have hmap_cb : ∀ {a : ℝ} {z : ℂ}, z ∈ closedBall s₀ (sc * a) →
      (z - s₀) / (sc : ℂ) ∈ closedBall (0 : ℂ) a := by
    intro a z hz
    rw [mem_cb, sub_zero, norm_div, Complex.norm_real, Real.norm_of_nonneg hsc_pos.le,
      div_le_iff₀ hsc_pos]
    rw [mem_cb] at hz; linarith
  refine ⟨L, g, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- DifferentiableOn g on closedBall s₀ (39/10)
    intro z hz
    have hzu : (z - s₀) / (sc : ℂ) ∈ closedBall (0 : ℂ) (3 / 2) :=
      hmap_cb (a := 3 / 2) (by rw [show sc * (3 / 2) = 39 / 10 by norm_num [hsc_def]]; exact hz)
    have hlin : DifferentiableOn ℂ (fun w : ℂ => (w - s₀) / (sc : ℂ)) (closedBall s₀ (39 / 10)) :=
      (differentiableOn_id.sub (differentiableOn_const s₀)).div_const (sc : ℂ)
    have hcomp : DifferentiableWithinAt ℂ (fun w => gu ((w - s₀) / (sc : ℂ))) (closedBall s₀ (39 / 10)) z :=
      (hgu_diff _ hzu).comp z (hlin z hz) fun w hw =>
        hmap_cb (a := 3 / 2) (by rw [show sc * (3 / 2) = 39 / 10 by norm_num [hsc_def]]; exact hw)
    exact (differentiableWithinAt_const _).mul hcomp
  · -- Factorization χ.LFunction z = prod * g z
    intro z
    have hz_eq : s₀ + (sc : ℂ) * ((z - s₀) / (sc : ℂ)) = z := by field_simp [hscC]; ring
    have h1 := hfu_eq ((z - s₀) / (sc : ℂ))
    dsimp only [f] at h1
    rw [hz_eq] at h1
    rw [h1, hprod_map z]
    dsimp only [g]
    have hpow : (sc : ℂ) ^ n ≠ 0 := pow_ne_zero n hscC
    field_simp [hpow]
  · -- Every ρ ∈ L has ‖ρ - s₀‖ ≤ 13/4 and χ.LFunction ρ = 0
    intro ρ hρ
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hρ
    have hu_bd : ‖u‖ ≤ 5 / 4 := by simpa using hLu_bd u hu
    refine ⟨?_, ?_⟩
    · rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsc_pos.le, hsc_def]
      linarith
    · have h1 := hfu_eq u
      dsimp only [f] at h1
      rw [h1]
      have h0 : (0 : ℂ) ∈ Lu.map (fun r => u - r) :=
        List.mem_map.mpr ⟨u, hu, sub_self u⟩
      rw [List.prod_eq_zero h0, zero_mul]
  · -- Multiplicity count
    intro ρ hρ
    set u : ℂ := (ρ - s₀) / (sc : ℂ)
    have hρ_eq : s₀ + (sc : ℂ) * u = ρ := by dsimp only [u]; field_simp [hscC]; ring
    have hu_bd : ‖u - 0‖ ≤ 5 / 4 := by
      rw [sub_zero]; dsimp only [u]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hsc_pos.le, div_le_iff₀ hsc_pos, hsc_def]
      linarith
    have hinj : Function.Injective (fun w : ℂ => s₀ + (sc : ℂ) * w) := fun w₁ w₂ h => by
      have h1 : (sc : ℂ) * w₁ = (sc : ℂ) * w₂ := add_left_cancel h
      exact mul_left_cancel₀ hscC h1
    have hcnt_L : L.count ρ = Lu.count u := by
      rw [← hρ_eq]
      exact List.count_map_of_injective Lu _ hinj u
    rw [hcnt_L, hLu_cnt u hu_bd]
    -- analyticOrderNatAt f u = analyticOrderNatAt χ.LFunction ρ
    have hord_f : analyticOrderAt f u = analyticOrderAt χ.LFunction ρ := by
      have hL_an : AnalyticAt ℂ χ.LFunction ρ :=
        (DirichletCharacter.differentiable_LFunction hχ1).analyticAt ρ
      have hlin_an : AnalyticAt ℂ (fun w : ℂ => s₀ + (sc : ℂ) * w) u := by fun_prop
      have hne_top : analyticOrderAt χ.LFunction ρ ≠ ⊤ := by
        have h0 : analyticOrderAt χ.LFunction s₀ ≠ ⊤ := by
          rw [analyticOrderAt_eq_zero.mpr (Or.inr (by simpa [f] using hf0))]
          exact ENat.zero_ne_top
        exact ((DirichletCharacter.differentiable_LFunction hχ1).differentiableOn.analyticOnNhd
          isOpen_univ).analyticOrderAt_ne_top_of_isPreconnected
          isPreconnected_univ (Set.mem_univ s₀) (Set.mem_univ ρ) h0
      obtain ⟨φ, hφ_an, hφ0, hφ_eq⟩ := (hL_an.analyticOrderAt_ne_top).mp hne_top
      have hcomp_eq : f =ᶠ[nhds u] fun w => (w - u) ^ analyticOrderNatAt χ.LFunction ρ •
          ((sc : ℂ) ^ analyticOrderNatAt χ.LFunction ρ * φ (s₀ + (sc : ℂ) * w)) := by
        have hnhds : Filter.Tendsto (fun w : ℂ => s₀ + (sc : ℂ) * w) (nhds u) (nhds ρ) := by
          rw [← hρ_eq]; exact hlin_an.continuousAt.tendsto
        filter_upwards [hnhds.eventually hφ_eq] with w hw
        dsimp only [f]
        rw [hw]
        have hsub : s₀ + (sc : ℂ) * w - ρ = (sc : ℂ) * (w - u) := by rw [← hρ_eq]; ring
        simp only [hsub, smul_eq_mul, mul_pow]
        ring
      have hφ'_an : AnalyticAt ℂ (fun w => (sc : ℂ) ^ analyticOrderNatAt χ.LFunction ρ *
          φ (s₀ + (sc : ℂ) * w)) u :=
        (analyticAt_const).mul (by
          rw [← hρ_eq] at hφ_an
          exact AnalyticAt.comp (f := fun w : ℂ => s₀ + (sc : ℂ) * w) (g := φ) hφ_an hlin_an)
      have hφ'_ne : (sc : ℂ) ^ analyticOrderNatAt χ.LFunction ρ * φ (s₀ + (sc : ℂ) * u) ≠ 0 := by
        rw [hρ_eq]; exact mul_ne_zero (pow_ne_zero _ hscC) hφ0
      rw [analyticOrderAt_congr hcomp_eq]
      have h1 := analyticOrderAt_mul (f := fun w : ℂ => (w - u) ^ analyticOrderNatAt χ.LFunction ρ)
        (g := fun w => (sc : ℂ) ^ analyticOrderNatAt χ.LFunction ρ * φ (s₀ + (sc : ℂ) * w))
        (by fun_prop) hφ'_an
      change analyticOrderAt ((fun w : ℂ => (w - u) ^ analyticOrderNatAt χ.LFunction ρ) *
        (fun w => (sc : ℂ) ^ analyticOrderNatAt χ.LFunction ρ * φ (s₀ + (sc : ℂ) * w))) u = _
      have hzero : analyticOrderAt
          (fun w => (sc : ℂ) ^ analyticOrderNatAt χ.LFunction ρ * φ (s₀ + (sc : ℂ) * w)) u = 0 :=
        analyticOrderAt_eq_zero.mpr (Or.inr hφ'_ne)
      rw [h1, hzero, add_zero]
      have hpow_ord : analyticOrderAt (fun w : ℂ => (w - u) ^ analyticOrderNatAt χ.LFunction ρ) u =
          analyticOrderNatAt χ.LFunction ρ := by
        generalize analyticOrderNatAt χ.LFunction ρ = k
        induction k with
        | zero => simp [analyticOrderAt_eq_zero]
        | succ m ih =>
          have heq : (fun w : ℂ => (w - u) ^ (m + 1)) = (fun w : ℂ => (w - u) ^ m) * (fun w : ℂ => w - u) := by
            funext w; simp [pow_succ]
          have hmul := analyticOrderAt_mul
            (by fun_prop : AnalyticAt ℂ (fun w : ℂ => (w - u) ^ m) u)
            (by fun_prop : AnalyticAt ℂ (fun w : ℂ => w - u) u)
          rw [heq, hmul, ih]
          simp
      rw [hpow_ord, analyticOrderNatAt, ENat.natCast_toNat hne_top]
    simp only [analyticOrderNatAt, hord_f]
  · -- Length bound
    rw [hL_len]
    exact hn_jensen.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hlogX_pos.le)
  · -- g zero-free on closedBall s₀ (13/4)
    intro z hz
    dsimp only [g]
    have hzu : (z - s₀) / (sc : ℂ) ∈ closedBall (0 : ℂ) (5 / 4) :=
      hmap_cb (a := 5 / 4) (by rw [show sc * (5 / 4) = 13 / 4 by norm_num [hsc_def]]; exact hz)
    exact mul_ne_zero (inv_ne_zero (pow_ne_zero n hscC)) (hgu_ne _ hzu)
  · -- ‖deriv g z / g z‖ ≤ C_L * log X on closedBall s₀ (13/5)
    intro z hz
    set u : ℂ := (z - s₀) / (sc : ℂ) with hu_def
    have hu_cb : u ∈ closedBall (0 : ℂ) 1 :=
      hmap_cb (a := 1) (by rw [show sc * 1 = 13 / 5 by norm_num [hsc_def]]; exact hz)
    set K : ℝ := (K₁ + (K₁ / cJ) * Real.log 5) * Real.log X
    have hK_pos : 0 < K := by
      have : 0 < Real.log 5 := Real.log_pos (by norm_num)
      positivity
    have hgu_exp : ∀ w ∈ closedBall (0 : ℂ) (5 / 4), ‖gu w‖ ≤ Real.exp K * ‖gu 0‖ := by
      intro w hw
      have h1 := hgu_bd w (closedBall_subset_closedBall (by norm_num) hw)
      have h2 : M * 5 ^ n ≤ Real.exp K := by
        have hpos : 0 < M * 5 ^ n := by positivity
        rw [← Real.exp_log hpos, Real.exp_le_exp, Real.log_mul (by positivity) (by positivity),
          hM_def, Real.log_exp, Real.log_pow]
        dsimp only [K]
        nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 5)]
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
    have hgu_logd := norm_logDeriv_zero_free gu 0 K hK_pos hgu_diff hgu_ne hgu_exp u hu_cb
    -- Relate deriv g z / g z = (1 / sc) * (deriv gu u / gu u)
    have hgu_at : DifferentiableAt ℂ gu u := by
      have hopen : IsOpen (ball (0 : ℂ) (3 / 2)) := isOpen_ball
      exact (hgu_diff.mono ball_subset_closedBall).differentiableAt
        (hopen.mem_nhds (closedBall_subset_ball (by norm_num) hu_cb))
    have hg_der : HasDerivAt g (((sc : ℂ) ^ n)⁻¹ * (deriv gu u * (sc : ℂ)⁻¹)) z := by
      have hlin : HasDerivAt (fun w : ℂ => (w - s₀) / (sc : ℂ)) (sc : ℂ)⁻¹ z := by
        simpa [one_div] using ((hasDerivAt_id z).sub_const s₀).div_const (sc : ℂ)
      have hcomp := hgu_at.hasDerivAt.comp z hlin
      exact hcomp.const_mul (((sc : ℂ) ^ n)⁻¹)
    have hlog_eq : deriv g z / g z = (sc : ℂ)⁻¹ * (deriv gu u / gu u) := by
      rw [hg_der.deriv]
      dsimp only [g]
      rw [← hu_def]
      have hpow : ((sc : ℂ) ^ n)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero n hscC)
      have hgu0 : gu u ≠ 0 := hgu_ne u (closedBall_subset_closedBall (by norm_num) hu_cb)
      field_simp [hpow, hgu0, hscC]
    rw [hlog_eq, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hsc_pos.le]
    calc sc⁻¹ * ‖deriv gu u / gu u‖
        ≤ sc⁻¹ * (144 * K) := mul_le_mul_of_nonneg_left hgu_logd (inv_nonneg.mpr hsc_pos.le)
      _ = (144 * (K₁ + (K₁ / cJ) * Real.log 5) / (13 / 5)) * Real.log X := by
          dsimp only [K, sc]; ring
      _ ≤ C_L * Real.log X := mul_le_mul_of_nonneg_right (le_max_right _ _) hlogX_pos.le

end LandauDecomp

namespace LocalZeroCount

open Complex Metric Filter Real Finset Function ArithmeticFunction
open scoped Topology BigOperators Classical

private lemma no_primitive_two (χ : DirichletCharacter ℂ 2) (h : χ.IsPrimitive) : False := by
  have h1 : χ = 1 := by
    ext a
    have : a = 1 := by
      rcases a with ⟨v, w, h1, h2⟩
      ext
      revert v w
      decide
    simp [this]
  subst h1
  rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one] at h
  omega

private lemma list_map_re_sum (L : List ℂ) (f : ℂ → ℂ) :
    ((L.map f).sum).re = (L.map (fun ρ => (f ρ).re)).sum := by
  induction L with
  | nil => simp
  | cons a t ih => simp [ih]

private lemma list_count_sum_le {α : Type*} [DecidableEq α] (L : List α) (f : α → ℝ)
    (hf : ∀ x ∈ L, 0 ≤ f x) (Z : Finset α) :
    ∑ x ∈ Z, (L.count x : ℝ) * f x ≤ (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have hfa : 0 ≤ f a := hf a List.mem_cons_self
    have hft : ∀ x ∈ t, 0 ≤ f x := fun x hx => hf x (List.mem_cons_of_mem a hx)
    have hih := ih hft
    simp only [List.map_cons, List.sum_cons]
    have hstep : ∑ x ∈ Z, ((a :: t).count x : ℝ) * f x =
        (∑ x ∈ Z, (t.count x : ℝ) * f x) + (if a ∈ Z then f a else 0) := by
      have hcnt : ∀ x ∈ Z, ((a :: t).count x : ℝ) * f x =
          (t.count x : ℝ) * f x + (if x = a then f a else 0) := by
        intro x _
        by_cases hxa : x = a
        · subst hxa
          rw [List.count_cons_self]
          push_cast
          simp [add_mul]
        · rw [List.count_cons_of_ne (Ne.symm hxa)]
          simp [hxa]
      rw [Finset.sum_congr rfl hcnt, Finset.sum_add_distrib, Finset.sum_ite_eq']
    rw [hstep]
    split_ifs <;> linarith

private lemma zeta_logDeriv_bound :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      ‖- deriv riemannZeta ((1 + δ : ℝ) : ℂ) / riemannZeta ((1 + δ : ℝ) : ℂ)‖ ≤ 1 / δ + C₀ := by
  let G : ℂ → ℂ := Function.update (fun s : ℂ => (s - 1) * riemannZeta s) 1 1
  have hG_diff : Differentiable ℂ G := by
    intro s
    rcases eq_or_ne s 1 with rfl | hs
    · refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have hloc : G =ᶠ[𝓝 t] fun w => (w - 1) * riemannZeta w := by
          filter_upwards [isOpen_ne.mem_nhds ht] with w hw
          exact Function.update_of_ne hw _ _
        exact hloc.differentiableAt_iff.mpr
          ((differentiableAt_id.sub (differentiableAt_const 1)).mul (differentiableAt_riemannZeta ht))
      · simpa only [G, continuousAt_update_same] using riemannZeta_residue_one
    · have hloc : G =ᶠ[𝓝 s] fun w => (w - 1) * riemannZeta w := by
        filter_upwards [isOpen_ne.mem_nhds hs] with w hw
        exact Function.update_of_ne hw _ _
      exact hloc.differentiableAt_iff.mpr
        ((differentiableAt_id.sub (differentiableAt_const 1)).mul (differentiableAt_riemannZeta hs))
  have hG_ne : ∀ x ∈ Set.Icc (1 : ℝ) (3 / 2), G (x : ℂ) ≠ 0 := by
    intro x hx
    rcases eq_or_ne x 1 with rfl | hx1
    · simp [G]
    · have hxC : (x : ℂ) ≠ 1 := by exact_mod_cast hx1
      rw [show G (x : ℂ) = ((x : ℂ) - 1) * riemannZeta (x : ℂ) from Function.update_of_ne hxC _ _]
      exact mul_ne_zero (sub_ne_zero.mpr hxC)
        (riemannZeta_ne_zero_of_one_le_re (by simpa using hx.1))
  have hcont : ContinuousOn (fun x : ℝ => ‖deriv G (x : ℂ) / G (x : ℂ)‖) (Set.Icc (1 : ℝ) (3 / 2)) := by
    refine ContinuousOn.norm ?_
    refine ContinuousOn.div ?_ ?_ hG_ne
    · exact (hG_diff.deriv.continuous.comp Complex.continuous_ofReal).continuousOn
    · exact (hG_diff.continuous.comp Complex.continuous_ofReal).continuousOn
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun δ hδ1 hδ2 => ?_⟩
  set x : ℝ := 1 + δ
  set s : ℂ := (x : ℂ)
  have hx_mem : x ∈ Set.Icc (1 : ℝ) (3 / 2) := ⟨by linarith, by linarith⟩
  have hs1 : s ≠ 1 := by
    intro h
    dsimp only [s] at h
    have : x = 1 := by exact_mod_cast h
    linarith
  have hs_sub : s - 1 = (δ : ℂ) := by
    dsimp only [s, x]; push_cast; ring
  have hloc : G =ᶠ[𝓝 s] fun w => (w - 1) * riemannZeta w := by
    filter_upwards [isOpen_ne.mem_nhds hs1] with w hw
    exact Function.update_of_ne hw _ _
  have hder_prod : HasDerivAt (fun w => (w - 1) * riemannZeta w)
      (1 * riemannZeta s + (s - 1) * deriv riemannZeta s) s :=
    ((hasDerivAt_id s).sub_const 1).mul (differentiableAt_riemannZeta hs1).hasDerivAt
  have hder_G : deriv G s = riemannZeta s + (δ : ℂ) * deriv riemannZeta s := by
    have h := hder_prod.congr_of_eventuallyEq hloc
    rw [h.deriv, one_mul, hs_sub]
  have hGs : G s = (δ : ℂ) * riemannZeta s := by
    dsimp only [G]; rw [Function.update_of_ne hs1, hs_sub]
  have hδC : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ1.ne'
  have hζ0 : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by simp [s, x]; linarith)
  have hGs0 : G s ≠ 0 := by rw [hGs]; exact mul_ne_zero hδC hζ0
  have hid : - deriv riemannZeta s / riemannZeta s = (δ : ℂ)⁻¹ - deriv G s / G s := by
    rw [hder_G, hGs]
    field_simp [hδC, hζ0]
    ring
  have hbd_G : ‖deriv G s / G s‖ ≤ max B 1 := by
    have h1 := hB x hx_mem
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans (le_max_left _ _)
  rw [hid]
  calc ‖(δ : ℂ)⁻¹ - deriv G s / G s‖
      ≤ ‖(δ : ℂ)⁻¹‖ + ‖deriv G s / G s‖ := norm_sub_le _ _
    _ = 1 / δ + ‖deriv G s / G s‖ := by
        rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hδ1.le, one_div]
    _ ≤ 1 / δ + max B 1 := by linarith

private lemma norm_LFunction_logDeriv_le {C₀ : ℝ}
    (hζ : ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      ‖- deriv riemannZeta ((1 + δ : ℝ) : ℂ) / riemannZeta ((1 + δ : ℝ) : ℂ)‖ ≤ 1 / δ + C₀)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t₀ : ℝ) {δ : ℝ} (hδ1 : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    let z : ℂ := ((1 + δ : ℝ) : ℂ) + (t₀ : ℂ) * Complex.I
    ‖deriv χ.LFunction z / χ.LFunction z‖ ≤ 1 / δ + C₀ := by
  intro z
  have hz_re : 1 < z.re := by simp [z]; linarith
  have hs_re : 1 < (((1 + δ : ℝ) : ℂ)).re := by simp; linarith
  let fχ : ℕ → ℂ := fun n => (χ (n : ZMod q) : ℂ)
  let fΛ : ℕ → ℂ := fun n => (ArithmeticFunction.vonMangoldt n : ℂ)
  have hderiv_eq : deriv (LSeries fχ) z = deriv χ.LFunction z := by
    refine Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_iff_exists_mem.mpr ?_)
    exact ⟨{w : ℂ | 1 < w.re}, (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz_re,
      fun w hw => (DirichletCharacter.LFunction_eq_LSeries χ hw).symm⟩
  have hL_eq : LSeries (fχ * fΛ) z = - deriv χ.LFunction z / χ.LFunction z := by
    rw [DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hz_re, hderiv_eq,
      DirichletCharacter.LFunction_eq_LSeries χ hz_re]
  have hsum_χ : Summable (LSeries.term (fχ * fΛ) z) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hz_re
  have hsum_Λ : Summable (LSeries.term fΛ ((1 + δ : ℝ) : ℂ)) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hs_re
  have hterm_le : ∀ n : ℕ,
      ‖LSeries.term (fχ * fΛ) z n‖ ≤
        (LSeries.term fΛ ((1 + δ : ℝ) : ℂ) n).re := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
      have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
      have hterm1 : LSeries.term (fχ * fΛ) z n =
          (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) / (n : ℂ) ^ z := by
        simp [LSeries.term, hn, fχ, fΛ]
      have hterm2 : LSeries.term fΛ ((1 + δ : ℝ) : ℂ) n =
          ((ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (1 + δ) : ℝ) : ℂ) := by
        simp only [LSeries.term, hn, ↓reduceIte, fΛ]
        rw [← Complex.ofReal_natCast n, ← Complex.ofReal_cpow hnR_pos.le]
        push_cast
        rfl
      rw [hterm1, hterm2, Complex.ofReal_re, norm_div, norm_mul,
        Complex.norm_natCast_cpow_of_pos hn_pos,
        Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have hzre_eq : z.re = 1 + δ := by simp [z]
      rw [hzre_eq]
      have hχ1 : ‖χ (n : ZMod q)‖ ≤ 1 := χ.norm_le_one _
      have hden_pos : 0 < (n : ℝ) ^ (1 + δ) := Real.rpow_pos_of_pos hnR_pos _
      calc ‖χ (n : ZMod q)‖ * ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (1 + δ)
          ≤ 1 * ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (1 + δ) := by gcongr
        _ = ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (1 + δ) := by ring
  have hre_sum : Summable (fun n => (LSeries.term fΛ ((1 + δ : ℝ) : ℂ) n).re) :=
    Complex.reCLM.summable hsum_Λ
  calc ‖deriv χ.LFunction z / χ.LFunction z‖
      = ‖- deriv χ.LFunction z / χ.LFunction z‖ := by rw [neg_div, norm_neg]
    _ = ‖LSeries (fχ * fΛ) z‖ := by rw [hL_eq]
    _ ≤ ∑' n, ‖LSeries.term (fχ * fΛ) z n‖ := norm_tsum_le_tsum_norm hsum_χ.norm
    _ ≤ ∑' n, (LSeries.term fΛ ((1 + δ : ℝ) : ℂ) n).re :=
        hsum_χ.norm.tsum_le_tsum hterm_le hre_sum
    _ = (LSeries fΛ ((1 + δ : ℝ) : ℂ)).re := (Complex.re_tsum hsum_Λ).symm
    _ ≤ ‖LSeries fΛ ((1 + δ : ℝ) : ℂ)‖ := Complex.re_le_norm _
    _ = ‖- deriv riemannZeta ((1 + δ : ℝ) : ℂ) / riemannZeta ((1 + δ : ℝ) : ℂ)‖ := by
        rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs_re]
    _ ≤ 1 / δ + C₀ := hζ δ hδ1 hδ2

theorem local_zero_count :
    OMA.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  obtain ⟨C_L, hC_L_pos, hLandau⟩ := LandauDecomp.landau_decomp_LFunction
  obtain ⟨C₀, hC₀_pos, hζ⟩ := zeta_logDeriv_bound
  set C : ℝ := max (5 + 5 * C₀) (5 * C_L)
  have hC_pos : 0 < C := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  refine ⟨C, hC_pos, fun q _ hq2 χ hprim hχ1 t₀ δ hδ1 hδ2 Z hZ => ?_⟩
  rcases eq_or_lt_of_le hq2 with rfl | hq3
  · exact False.elim (no_primitive_two χ hprim)
  obtain ⟨L, g, hg_diff, hfac, hL_spec, hL_cnt, _, hg_ne, hg_logd⟩ := hLandau q hq3 χ hprim t₀
  set s₀ : ℂ := (2 : ℂ) + (t₀ : ℂ) * Complex.I
  set z : ℂ := ((1 + δ : ℝ) : ℂ) + (t₀ : ℂ) * Complex.I
  have hzs₀ : ‖z - s₀‖ ≤ 1 := by
    have hsub : z - s₀ = ((δ - 1 : ℝ) : ℂ) := by
      dsimp only [z, s₀]; push_cast; ring
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hz_cb5 : z ∈ closedBall s₀ (13 / 5) := by
    rw [mem_closedBall, dist_eq_norm]; linarith
  have hz_cb4 : z ∈ closedBall s₀ (13 / 4) := by
    rw [mem_closedBall, dist_eq_norm]; linarith
  have hg_at : DifferentiableAt ℂ g z :=
    (hg_diff.mono ball_subset_closedBall).differentiableAt
      (isOpen_ball.mem_nhds (by rw [mem_ball, dist_eq_norm]; linarith))
  have hg_z_ne : g z ≠ 0 := hg_ne z hz_cb4
  have hL_re_lt1 : ∀ ρ ∈ L, ρ.re < 1 := by
    intro ρ hρ
    by_contra hle
    push Not at hle
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ1) hle (hL_spec ρ hρ).2
  have hL_ne : ∀ ρ ∈ L, z ≠ ρ := by
    intro ρ hρ heq
    have h1 := hL_re_lt1 ρ hρ
    have h2 : z.re = 1 + δ := by simp [z]
    rw [← heq] at h1
    linarith
  have hL_re_pos : ∀ ρ ∈ L, 0 ≤ ((z - ρ)⁻¹).re := by
    intro ρ hρ
    rw [Complex.inv_re]
    have h1 : 0 < (z - ρ).re := by
      simp only [Complex.sub_re, z, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
      linarith [hL_re_lt1 ρ hρ]
    exact div_nonneg h1.le (Complex.normSq_nonneg _)
  have hlog_eq : deriv χ.LFunction z / χ.LFunction z =
      deriv g z / g z + (L.map (fun ρ => (z - ρ)⁻¹)).sum := by
    have hfun : χ.LFunction = fun w => (L.map (fun ρ => w - ρ)).prod * g w := funext hfac
    rw [hfun]
    exact LandauDecomp.logDeriv_list_prod_mul L g z hg_at hg_z_ne hL_ne
  have hsum_re_le : (L.map (fun ρ => ((z - ρ)⁻¹).re)).sum ≤
      (1 / δ + C₀) + C_L * Real.log ((q : ℝ) * (|t₀| + 2)) := by
    have hre := congrArg Complex.re hlog_eq
    rw [Complex.add_re, list_map_re_sum] at hre
    have h1 : (deriv χ.LFunction z / χ.LFunction z).re ≤ ‖deriv χ.LFunction z / χ.LFunction z‖ :=
      Complex.re_le_norm _
    have h2 : -(deriv g z / g z).re ≤ ‖deriv g z / g z‖ := by
      have := Complex.re_le_norm (-(deriv g z / g z))
      rwa [Complex.neg_re, norm_neg] at this
    have h3 : ‖deriv χ.LFunction z / χ.LFunction z‖ ≤ 1 / δ + C₀ :=
      norm_LFunction_logDeriv_le hζ χ t₀ hδ1 hδ2
    have h4 : ‖deriv g z / g z‖ ≤ C_L * Real.log ((q : ℝ) * (|t₀| + 2)) := hg_logd z hz_cb5
    linarith
  have hZ_term : ∀ ρ ∈ Z,
      (analyticOrderNatAt χ.LFunction ρ : ℝ) * (1 / (5 * δ)) ≤
        (L.count ρ : ℝ) * ((z - ρ)⁻¹).re := by
    intro ρ hρ
    obtain ⟨_, hre1, hre2, him⟩ := hZ ρ hρ
    have hρ_cb : ‖ρ - s₀‖ ≤ 13 / 4 := by
      have hsq : ‖ρ - s₀‖ ^ 2 ≤ (13 / 4 : ℝ) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have hre_s : (ρ - s₀).re = ρ.re - 2 := by simp [s₀]
        have him_s : (ρ - s₀).im = ρ.im - t₀ := by simp [s₀]
        rw [hre_s, him_s]
        have ha : |ρ.im - t₀| ≤ 1 / 2 := him.trans hδ2
        have ha2 : (ρ.im - t₀) * (ρ.im - t₀) ≤ (1 / 2 : ℝ) ^ 2 := by
          have := abs_le.mp ha; nlinarith
        have hr2 : (ρ.re - 2) * (ρ.re - 2) ≤ (3 / 2 : ℝ) ^ 2 := by nlinarith
        nlinarith
      nlinarith [norm_nonneg (ρ - s₀)]
    have hcnt : L.count ρ = analyticOrderNatAt χ.LFunction ρ := hL_cnt ρ hρ_cb
    rw [hcnt]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [Complex.inv_re, Complex.normSq_apply]
    have hzre : (z - ρ).re = 1 + δ - ρ.re := by simp [z]
    have hzim : (z - ρ).im = t₀ - ρ.im := by simp [z]
    rw [hzre, hzim]
    have hnum : δ ≤ 1 + δ - ρ.re := by linarith
    have hnum_hi : 1 + δ - ρ.re ≤ 2 * δ := by linarith
    have him2 : (t₀ - ρ.im) * (t₀ - ρ.im) ≤ δ * δ := by
      have h1 : |t₀ - ρ.im| ≤ δ := by rwa [abs_sub_comm]
      have := abs_le.mp h1; nlinarith
    have hden_pos : 0 < (1 + δ - ρ.re) * (1 + δ - ρ.re) + (t₀ - ρ.im) * (t₀ - ρ.im) := by
      nlinarith
    have hden_le : (1 + δ - ρ.re) * (1 + δ - ρ.re) + (t₀ - ρ.im) * (t₀ - ρ.im) ≤ 5 * δ * δ := by
      nlinarith
    rw [div_le_div_iff₀ (by positivity) hden_pos]
    nlinarith
  have hsum_Z : (1 / (5 * δ)) * ∑ ρ ∈ Z, (analyticOrderNatAt χ.LFunction ρ : ℝ) ≤
      (1 / δ + C₀) + C_L * Real.log ((q : ℝ) * (|t₀| + 2)) := by
    calc (1 / (5 * δ)) * ∑ ρ ∈ Z, (analyticOrderNatAt χ.LFunction ρ : ℝ)
        = ∑ ρ ∈ Z, (analyticOrderNatAt χ.LFunction ρ : ℝ) * (1 / (5 * δ)) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ρ _; ring
      _ ≤ ∑ ρ ∈ Z, (L.count ρ : ℝ) * ((z - ρ)⁻¹).re := Finset.sum_le_sum hZ_term
      _ ≤ (L.map (fun ρ => ((z - ρ)⁻¹).re)).sum :=
          list_count_sum_le L (fun ρ => ((z - ρ)⁻¹).re) hL_re_pos Z
      _ ≤ (1 / δ + C₀) + C_L * Real.log ((q : ℝ) * (|t₀| + 2)) := hsum_re_le
  have hmul := mul_le_mul_of_nonneg_left hsum_Z (show (0 : ℝ) ≤ 5 * δ by positivity)
  have hlhs : (5 * δ) * ((1 / (5 * δ)) * ∑ ρ ∈ Z, (analyticOrderNatAt χ.LFunction ρ : ℝ)) =
      ∑ ρ ∈ Z, (analyticOrderNatAt χ.LFunction ρ : ℝ) := by
    field_simp [hδ1.ne']
  have hrhs_eq : (5 * δ) * ((1 / δ + C₀) + C_L * Real.log ((q : ℝ) * (|t₀| + 2))) =
      5 + 5 * C₀ * δ + 5 * C_L * (δ * Real.log ((q : ℝ) * (|t₀| + 2))) := by
    field_simp [hδ1.ne']
  have hlog_nn : 0 ≤ Real.log ((q : ℝ) * (|t₀| + 2)) := by
    apply Real.log_nonneg
    have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
    have ht2 : (2 : ℝ) ≤ |t₀| + 2 := by linarith [abs_nonneg t₀]
    nlinarith
  have hC1 : 5 + 5 * C₀ ≤ C := le_max_left _ _
  have hC2 : 5 * C_L ≤ C := le_max_right _ _
  rw [hlhs, hrhs_eq] at hmul
  have hterm1 : 5 + 5 * C₀ * δ ≤ C := by nlinarith
  have hterm2 : 5 * C_L * (δ * Real.log ((q : ℝ) * (|t₀| + 2))) ≤
      C * (δ * Real.log ((q : ℝ) * (|t₀| + 2))) :=
    mul_le_mul_of_nonneg_right hC2 (mul_nonneg hδ1.le hlog_nn)
  linarith

end LocalZeroCount

end OMA.P_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1

theorem OMA.solution :
    OMA.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 :=
  OMA.P_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1.LocalZeroCount.local_zero_count
