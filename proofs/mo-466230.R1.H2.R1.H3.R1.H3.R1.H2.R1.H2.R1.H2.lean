import OMAReductions.R_mo_466230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Use discrete Parseval to replace the off-band sum with its band complement.

namespace OMA.P_mo_466230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2

open Finset
open scoped ComplexConjugate
noncomputable section

def e (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)


lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  simp only [e, Complex.ofReal_add, add_mul, Complex.exp_add]

lemma e_conj (x : ℝ) : conj (e x) = e (-x) := by
  simp [e, ← Complex.exp_conj]

lemma e_pow (x : ℝ) (n : ℕ) : e x ^ n = e (n * x) := by
  simp only [e]
  rw [← Complex.exp_nat_mul]
  push_cast
  ring_nf

lemma e_dist (x : ℝ) : ‖e (2 * x) - 1‖ = ‖2 * Real.sin x‖ := by
  have hx := Complex.norm_exp_I_mul_ofReal_sub_one (2*x)
  simpa [e, mul_comm Complex.I, show 2*x/2 = x by ring] using hx

lemma kernel_ne (M : ℕ) (x : ℝ) (h : Real.sin x ≠ 0) :
    ‖∑ n ∈ range M, e (2 * x * n)‖ =
      ‖Real.sin (M * x)‖ / ‖Real.sin x‖ := by
  have hx : e (2*x) ≠ 1 := by
    intro he
    have hd := e_dist x
    rw [he, sub_self, norm_zero] at hd
    exact h ((mul_eq_zero.mp (norm_eq_zero.mp hd.symm)).resolve_left two_ne_zero)
  have he : ∀ n : ℕ, e (2*x*(n:ℝ)) = e (2*x)^n := by
    intro n
    rw [e_pow, mul_comm (n : ℝ)]
  simp_rw [he, geom_sum_eq hx M, e_pow, norm_div]
  rw [show (M:ℝ)*(2*x) = 2*(M*x) by ring, e_dist, e_dist]
  simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]
  field_simp [abs_ne_zero.mpr h]

lemma orthog (M : ℕ) (k : ℤ) (hM : 0 < M)
    (hklo : -(M : ℤ) < k) (hkhi : k < (M : ℤ)) :
    (∑ a ∈ range M, e (2 * Real.pi * a * k / M)) = if k = 0 then (M : ℂ) else 0 := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
  have h := OMA.R_mo_466230_R1_H2_R1.geom_root_orthog N k (by omega) (by omega)
  change _ = if k = 0 then ((N + 1 : ℕ) : ℂ) else 0
  rw [← h]
  apply Finset.sum_congr rfl
  intro a _
  unfold e
  congr 1
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_intCast, Complex.ofReal_ofNat, Nat.succ_eq_add_one]
  ring
lemma sqsum (s : Finset ℕ) (z : ℕ → ℂ) :
    ((Complex.normSq (∑ n ∈ s, z n) : ℝ) : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, z i * conj (z j) := by
  rw [Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma parseval (M : ℕ) (hM : 0 < M) (t : ℝ) :
    ∑ a ∈ range M, Complex.normSq (∑ n ∈ range M, e (2 * Real.pi * (a / (M : ℝ) - t) * n)) =
      (M : ℝ)^2 := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [sqsum, e_conj, ← e_add]
  rw [Finset.sum_comm]
  have hinner (i : ℕ) (hi : i ∈ range M) :
      (∑ a ∈ range M, ∑ j ∈ range M,
        e (2 * Real.pi * ((a : ℝ) / M - t) * i + -(2 * Real.pi * ((a : ℝ) / M - t) * j))) = (M : ℂ) := by
    rw [Finset.sum_comm]
    have ht (j : ℕ) (hj : j ∈ range M) :
        (∑ a ∈ range M,
          e (2 * Real.pi * ((a : ℝ) / M - t) * i + -(2 * Real.pi * ((a : ℝ) / M - t) * j))) =
          if j = i then (M : ℂ) else 0 := by
      have split (a : ℕ) :
          2 * Real.pi * ((a : ℝ) / M - t) * i + -(2 * Real.pi * ((a : ℝ) / M - t) * j) =
            -(2 * Real.pi * t * ((i : ℝ) - j)) + 2 * Real.pi * a * (((i : ℤ) - (j : ℤ) : ℤ) : ℝ) / M := by
        push_cast
        ring
      simp_rw [split, e_add, ← Finset.mul_sum]
      rw [orthog M ((i : ℤ) - (j : ℤ)) hM (by simp at hi hj; omega) (by simp at hi hj; omega)]
      by_cases hij : j = i
      · subst j
        simp [e]
      · have hne : (i : ℤ) - (j : ℤ) ≠ 0 := by omega
        simp [hne, hij]
    rw [Finset.sum_congr rfl ht]
    simp [hi]
  rw [Finset.sum_congr rfl hinner]
  simp [pow_two]
def near (M Q q b : ℕ) : Finset ℕ :=
  (range M).filter (fun a : ℕ => |(a * q : ℤ) - (b * M : ℤ)| ≤ (Q : ℤ))

def angle (M q b a : ℕ) : ℝ :=
  Real.pi * ((a : ℝ) - b * M / q)

def realKernel (M : ℕ) (x : ℝ) : ℝ :=
  if x = 0 then 1 else (Real.sin x / (M * Real.sin (x / M))) ^ 2

lemma kernel_formula (M q b a : ℕ) (hM : 0 < M) (hq : 0 < q)
    (ha : a < M) (hb : b < q) :
    Complex.normSq (∑ n ∈ range M, e (2 * Real.pi * (a / (M : ℝ) - b / (q : ℝ)) * n)) /
      (M : ℝ)^2 = realKernel M (angle M q b a) := by
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  let x : ℝ := angle M q b a
  have hx : x / M = Real.pi * ((a : ℝ)/M - b/q) := by
    dsimp [x, angle]
    field_simp
  have he (n : ℕ) :
      2 * Real.pi * ((a : ℝ) / M - b / q) * n = 2 * (x / M) * n := by rw [hx]; ring
  simp_rw [he]
  rw [← Complex.sq_norm]
  change _ = realKernel M x
  by_cases hz : x = 0
  · simp [hz, realKernel, e, hm.ne']
  · have ha' : (a : ℝ) < M := by exact_mod_cast ha
    have hb' : (b : ℝ) < q := by exact_mod_cast hb
    have ha1 : (a : ℝ)/M < 1 := (div_lt_one hm).mpr ha'
    have hb1 : (b : ℝ)/q < 1 := (div_lt_one hqr).mpr hb'
    have ha0 : (0 : ℝ) ≤ a / M := by positivity
    have hb0 : (0 : ℝ) ≤ b / q := by positivity
    have hylo : -Real.pi < x / M := by
      rw [hx]
      nlinarith [mul_lt_mul_of_pos_left (show (-1:ℝ) < a/M - b/q by linarith) Real.pi_pos]
    have hyhi : x / M < Real.pi := by
      rw [hx]
      nlinarith [mul_lt_mul_of_pos_left (show (a:ℝ)/M - b/q < 1 by linarith) Real.pi_pos]
    have hy0 : x / M ≠ 0 := div_ne_zero hz hm.ne'
    have hs : Real.sin (x / M) ≠ 0 := by
      rcases lt_or_gt_of_ne hy0 with hneg | hpos
      · exact (Real.sin_neg_of_neg_of_neg_pi_lt hneg hylo).ne
      · exact (Real.sin_pos_of_pos_of_lt_pi hpos hyhi).ne'
    rw [kernel_ne _ _ hs, show (M : ℝ) * (x/M) = x by field_simp]
    simp only [realKernel, if_neg hz, Real.norm_eq_abs, div_pow, sq_abs]
    field_simp
lemma proxy_pos (M x : ℝ) (hm : 0 < M) (hx : |x / M| ≤ 1) (hx0 : x ≠ 0) :
    0 ≤ (Real.sin x / (M * Real.sin (x / M))) ^ 2 - Real.sinc x ^ 2 ∧
    (Real.sin x / (M * Real.sin (x / M))) ^ 2 - Real.sinc x ^ 2 ≤ 1/M^2 := by
  let y := x / M
  have hy : |y| ≤ 1 := hx
  have hy0 : 0 < |y| := abs_pos.mpr (div_ne_zero hx0 hm.ne')
  have hsin : |y| - |y|^3/6 ≤ |Real.sin y| := by
    have h := Real.sin_ge_sub_cube (abs_nonneg y)
    rcases abs_cases y with ⟨hey, _⟩ | ⟨hey, _⟩
    · rw [hey] at h ⊢
      exact h.trans (le_abs_self _)
    · rw [hey] at h ⊢
      rw [Real.sin_neg] at h
      exact h.trans (neg_le_abs _)
  have hysq : |y|^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hy) (abs_nonneg y)]
  have hsLower : (5/6 : ℝ) * |y| ≤ |Real.sin y| := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hysq) (abs_nonneg y)]
  have hsUpper : |Real.sin y| ≤ |y| := Real.abs_sin_le_abs
  have hsn : 0 < |Real.sin y| := by linarith
  have hs0 : Real.sin y ≠ 0 := abs_pos.mp hsn
  have hdiff : |y|^2 - |Real.sin y|^2 ≤ |y|^2 * |Real.sin y|^2 := by
    calc
      |y|^2 - |Real.sin y|^2 = (|y| - |Real.sin y|) * (|y| + |Real.sin y|) := by ring
      _ ≤ (|y|^3/6) * (2*|y|) := by gcongr <;> linarith
      _ ≤ |y|^2 * |Real.sin y|^2 := by
        have hs' : |y|^2 / 3 ≤ |Real.sin y|^2 := by
          nlinarith [sq_nonneg (|Real.sin y| - (5/6 : ℝ)*|y|),
            mul_nonneg (sub_nonneg.mpr hsLower) (abs_nonneg y)]
        nlinarith [mul_nonneg (sub_nonneg.mpr hs') (sq_nonneg |y|)]
  rw [sq_abs, sq_abs] at hdiff
  have hs_le : Real.sin y ^ 2 ≤ y^2 := Real.sin_sq_le_sq
  have hratio : 0 ≤ y^2 / Real.sin y ^ 2 - 1 ∧
      y^2 / Real.sin y ^ 2 - 1 ≤ y^2 := by
    have hd : 0 < Real.sin y ^ 2 := sq_pos_of_ne_zero hs0
    constructor
    · exact sub_nonneg.mpr ((le_div_iff₀ hd).mpr (by linarith))
    · rw [sub_le_iff_le_add, div_le_iff₀ hd]
      linarith
  rw [Real.sinc_of_ne_zero hx0]
  have hrew : (Real.sin x / (M * Real.sin y))^2 - (Real.sin x / x)^2 =
      (Real.sin x / x)^2 * (y^2 / Real.sin y ^ 2 - 1) := by
    have hh : x = M * y := by dsimp [y]; field_simp
    field_simp
    <;> rw [hh]
    <;> ring
  change 0 ≤ (Real.sin x / (M * Real.sin y)) ^ 2 - (Real.sin x / x)^2 ∧ _
  rw [hrew]
  refine ⟨mul_nonneg (sq_nonneg _) hratio.1, ?_⟩
  calc
    _ ≤ (Real.sin x / x)^2 * y^2 := by gcongr; exact hratio.2
    _ = Real.sin x ^ 2 / M^2 := by dsimp [y]; field_simp
    _ ≤ 1 / M^2 := by
      gcongr
      nlinarith [Real.sin_sq_le_one x]
lemma band_card (M Q q b : ℕ) (hq : 0 < q) :
    (near M Q q b).card ≤ 2*Q+1 := by
  let f (a : ℕ) : ℤ := (a * q : ℤ) - (b * M : ℤ)
  have hm : Set.MapsTo f (near M Q q b : Set ℕ) (Icc (-(Q : ℤ)) (Q : ℤ) : Set ℤ) := by
    intro a ha
    exact mem_Icc.mpr (abs_le.mp (mem_filter.mp ha).2)
  have hi : Set.InjOn f (near M Q q b : Set ℕ) := by
    intro a _ c _ hac
    dsimp [f] at hac
    exact_mod_cast (mul_right_cancel₀ (by exact_mod_cast hq.ne' : (q : ℤ) ≠ 0)
      (sub_left_inj.mp hac))
  have hb := Finset.card_le_card_of_injOn f hm hi
  refine hb.trans ?_
  simp [Int.card_Icc]
  omega

lemma band_small (M Q q b a : ℕ) (hM : 30005 ≤ M) (hQ : Q ≤ 150) (hq : 2 ≤ q)
    (ha : a ∈ near M Q q b) :
    |angle M q b a / (M : ℝ)| ≤ 1 := by
  have hM' : (30005 : ℝ) ≤ M := by exact_mod_cast hM
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hQ' : (Q : ℝ) ≤ 150 := by exact_mod_cast hQ
  have hm : (0 : ℝ) < M := by linarith
  have hqr : (0 : ℝ) < q := by linarith
  have hd := (mem_filter.mp ha).2
  have hdr : |(a : ℝ) * q - b * M| ≤ Q := by exact_mod_cast hd
  have he : angle M q b a / (M : ℝ) =
      Real.pi * ((a : ℝ) * q - b * M) / (q * M) := by
    unfold angle
    field_simp
    <;> ring
  rw [he, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (mul_pos hqr hm)]
  rw [div_le_one (mul_pos hqr hm)]
  nlinarith [Real.pi_lt_four, abs_nonneg ((a : ℝ)*q-b*M),
    mul_nonneg (sub_nonneg.mpr hq') (sub_nonneg.mpr hM'),
    mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hdr)]

lemma normalize_off (M Q q b : ℕ) (hM : 0 < M) (hq : 0 < q) (hb : b < q) :
    (∑ a ∈ (range M).filter (fun a : ℕ => ¬ |(a * q : ℤ) - (b * M : ℤ)| ≤ (Q : ℤ)),
      Complex.normSq (∑ n ∈ range M,
        Complex.exp (2 * Real.pi * Complex.I *
          ((a : ℂ) / (M : ℂ) - (b : ℂ) / (q : ℂ)) * (n : ℂ)))) / (M : ℝ)^2 =
    1 - ∑ a ∈ near M Q q b, realKernel M (angle M q b a) := by
  have he (a n : ℕ) :
      Complex.exp (2 * Real.pi * Complex.I *
        ((a : ℂ) / (M : ℂ) - (b : ℂ) / (q : ℂ)) * (n : ℂ)) =
      e (2 * Real.pi * ((a : ℝ) / M - b / q) * n) := by
    simp only [e, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub,
      Complex.ofReal_natCast, Complex.ofReal_ofNat]
    ring
  simp_rw [he]
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  let w (a : ℕ) := Complex.normSq (∑ n ∈ range M, e (2 * Real.pi * ((a : ℝ) / M - b / q) * n))
  have ht : (∑ a ∈ range M, w a) = (M : ℝ)^2 := parseval M hM (b / (q : ℝ))
  have hs := Finset.sum_filter_add_sum_filter_not (range M)
    (fun a : ℕ => |(a * q : ℤ) - (b * M : ℤ)| ≤ (Q : ℤ)) w
  change (∑ a ∈ near M Q q b, w a) + _ = _ at hs
  have hn : (∑ a ∈ near M Q q b, w a) / (M : ℝ)^2 =
      ∑ a ∈ near M Q q b, realKernel M (angle M q b a) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a ha => ?_
    exact kernel_formula M q b a hM hq (mem_range.mp (mem_filter.mp ha).1) hb
  rw [← hn]
  change (∑ a ∈ (range M).filter _, w a) / (M : ℝ)^2 = _
  rw [show (1 : ℝ) = (M : ℝ)^2 / (M : ℝ)^2 by simp [hMr.ne'], ← sub_div]
  congr 1
  linarith

lemma point_error (M : ℕ) (x : ℝ) (hm : 0 < M) (hx : |x / M| ≤ 1) :
    0 ≤ realKernel M x - Real.sinc x ^ 2 ∧
    realKernel M x - Real.sinc x ^ 2 ≤ 1 / (M : ℝ)^2 := by
  by_cases hz : x = 0
  · simp [hz, realKernel]
  · simpa [realKernel, hz] using proxy_pos M x (by exact_mod_cast hm) hx hz

lemma comparison (M Q q b : ℕ) (hM : 30005 ≤ M) (hQ : Q ≤ 150) (hq : 2 ≤ q) (hb : b < q) :
    let E := ∑ a ∈ near M Q q b, (realKernel M (angle M q b a) - Real.sinc (angle M q b a)^2)
    0 ≤ E ∧ E ≤ ((2 * Q + 1 : ℕ) : ℝ) / (M : ℝ)^2 := by
  dsimp only
  have hm : 0 < M := by omega
  have hqp : 0 < q := by omega
  have hp (a : ℕ) (ha : a ∈ near M Q q b) := point_error M (angle M q b a) hm
    (band_small M Q q b a hM hQ hq ha)
  refine ⟨Finset.sum_nonneg fun a ha => (hp a ha).1, ?_⟩
  calc
    _ ≤ ∑ _a ∈ near M Q q b, (1 : ℝ) / (M : ℝ)^2 :=
      Finset.sum_le_sum fun a ha => (hp a ha).2
    _ = ((near M Q q b).card : ℝ) / (M : ℝ)^2 := by simp [nsmul_eq_mul, div_eq_mul_inv]
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast band_card M Q q b hqp) (sq_nonneg _)
end
end OMA.P_mo_466230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2

open Finset
set_option maxRecDepth 1500 in
open OMA.P_mo_466230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2 in
theorem OMA.solution : OMA.R_mo_466230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro M Q q b hM hQ hq hb
  let P := 1 - ∑ a ∈ near M Q q b, Real.sinc (angle M q b a)^2
  let T := (∑ a ∈ (range M).filter (fun a : ℕ => ¬ |(a * q : ℤ) - (b * M : ℤ)| ≤ (Q : ℤ)),
    Complex.normSq (∑ n ∈ range M,
      Complex.exp (2 * Real.pi * Complex.I *
        ((a : ℂ) / (M : ℂ) - (b : ℂ) / (q : ℂ)) * (n : ℂ)))) / (M : ℝ)^2
  change 0 ≤ P - T ∧ P - T ≤ ((2 * Q + 1 : ℕ) : ℝ) / (M : ℝ)^2
  have h := comparison M Q q b hM hQ hq hb
  dsimp only at h
  rw [Finset.sum_sub_distrib] at h
  have hh : P - T =
      (∑ a ∈ near M Q q b, realKernel M (angle M q b a)) -
      (∑ a ∈ near M Q q b, Real.sinc (angle M q b a)^2) := by
    dsimp only [P, T]
    rw [normalize_off M Q q b (by omega) (by omega) hb]
    ring
  rwa [hh]
