import OMAReductions.R_mo_283568_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_283568_R1_H1

open OMA.S_mo_283568 OMA.R_mo_283568_R1 Bundle MeasureTheory Filter Topology
open scoped Bundle ContDiff Manifold

/-! Section 1: Elementary Euclidean 3-space cross product and basis decomposition -/

private noncomputable def cross3 (a b : E3) : E3 :=
  (a 1 * b 2 - a 2 * b 1) • basisVec3 0 +
  (a 2 * b 0 - a 0 * b 2) • basisVec3 1 +
  (a 0 * b 1 - a 1 * b 0) • basisVec3 2

private lemma basisVec3_apply (i j : Fin 3) :
    (basisVec3 i) j = if j = i then (1 : ℝ) else 0 := by
  simp [basisVec3]

private lemma cross3_apply_0 (a b : E3) : (cross3 a b) 0 = a 1 * b 2 - a 2 * b 1 := by
  simp [cross3, basisVec3_apply]

private lemma cross3_apply_1 (a b : E3) : (cross3 a b) 1 = a 2 * b 0 - a 0 * b 2 := by
  simp [cross3, basisVec3_apply]

private lemma cross3_apply_2 (a b : E3) : (cross3 a b) 2 = a 0 * b 1 - a 1 * b 0 := by
  simp [cross3, basisVec3_apply]

private lemma inner_E3_eq (a b : E3) :
    inner ℝ a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma norm_sq_E3_eq (a : E3) :
    ‖a‖ ^ 2 = a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_E3_eq]
  ring

private lemma inner_cross3_left (a b : E3) : inner ℝ (cross3 a b) a = 0 := by
  rw [inner_E3_eq, cross3_apply_0, cross3_apply_1, cross3_apply_2]
  ring

private lemma inner_cross3_right (a b : E3) : inner ℝ (cross3 a b) b = 0 := by
  rw [inner_E3_eq, cross3_apply_0, cross3_apply_1, cross3_apply_2]
  ring

private lemma norm_sq_cross3 (a b : E3) :
    ‖cross3 a b‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 - (inner ℝ a b) ^ 2 := by
  rw [norm_sq_E3_eq, cross3_apply_0, cross3_apply_1, cross3_apply_2,
    norm_sq_E3_eq, norm_sq_E3_eq, inner_E3_eq]
  ring

private lemma ortho_smul_cross3 {a b u : E3}
    (ha : inner ℝ u a = 0) (hb : inner ℝ u b = 0) :
    ‖cross3 a b‖ ^ 2 • u = (inner ℝ u (cross3 a b)) • cross3 a b := by
  rw [inner_E3_eq] at ha hb
  set c := cross3 a b
  have hnorm : ‖‖c‖ ^ 2 • u - (inner ℝ u c) • c‖ ^ 2 = 0 := by
    have h0 : (‖c‖ ^ 2 • u - (inner ℝ u c) • c) 0 =
        (‖c‖ ^ 2) * u 0 - (inner ℝ u c) * c 0 := by simp
    have h1 : (‖c‖ ^ 2 • u - (inner ℝ u c) • c) 1 =
        (‖c‖ ^ 2) * u 1 - (inner ℝ u c) * c 1 := by simp
    have h2 : (‖c‖ ^ 2 • u - (inner ℝ u c) • c) 2 =
        (‖c‖ ^ 2) * u 2 - (inner ℝ u c) * c 2 := by simp
    rw [norm_sq_E3_eq, h0, h1, h2, norm_sq_E3_eq, inner_E3_eq]
    have hc0 : c 0 = a 1 * b 2 - a 2 * b 1 := cross3_apply_0 a b
    have hc1 : c 1 = a 2 * b 0 - a 0 * b 2 := cross3_apply_1 a b
    have hc2 : c 2 = a 0 * b 1 - a 1 * b 0 := cross3_apply_2 a b
    rw [hc0, hc1, hc2]
    have hdet : ((a 1 * b 2 - a 2 * b 1) ^ 2 + (a 2 * b 0 - a 0 * b 2) ^ 2 +
        (a 0 * b 1 - a 1 * b 0) ^ 2) * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) -
        (u 0 * (a 1 * b 2 - a 2 * b 1) + u 1 * (a 2 * b 0 - a 0 * b 2) +
          u 2 * (a 0 * b 1 - a 1 * b 0)) ^ 2 =
        (u 0 * a 0 + u 1 * a 1 + u 2 * a 2) ^ 2 * (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) +
        (u 0 * b 0 + u 1 * b 1 + u 2 * b 2) ^ 2 * (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) -
        2 * (u 0 * a 0 + u 1 * a 1 + u 2 * a 2) * (u 0 * b 0 + u 1 * b 1 + u 2 * b 2) *
          (a 0 * b 0 + a 1 * b 1 + a 2 * b 2) := by ring
    have hdet0 : ((a 1 * b 2 - a 2 * b 1) ^ 2 + (a 2 * b 0 - a 0 * b 2) ^ 2 +
        (a 0 * b 1 - a 1 * b 0) ^ 2) * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) -
        (u 0 * (a 1 * b 2 - a 2 * b 1) + u 1 * (a 2 * b 0 - a 0 * b 2) +
          u 2 * (a 0 * b 1 - a 1 * b 0)) ^ 2 = 0 := by
      rw [hdet, ha, hb]; ring
    have hexp : (((a 1 * b 2 - a 2 * b 1) ^ 2 + (a 2 * b 0 - a 0 * b 2) ^ 2 +
          (a 0 * b 1 - a 1 * b 0) ^ 2) * u 0 -
          (u 0 * (a 1 * b 2 - a 2 * b 1) + u 1 * (a 2 * b 0 - a 0 * b 2) +
            u 2 * (a 0 * b 1 - a 1 * b 0)) * (a 1 * b 2 - a 2 * b 1)) ^ 2 +
        (((a 1 * b 2 - a 2 * b 1) ^ 2 + (a 2 * b 0 - a 0 * b 2) ^ 2 +
          (a 0 * b 1 - a 1 * b 0) ^ 2) * u 1 -
          (u 0 * (a 1 * b 2 - a 2 * b 1) + u 1 * (a 2 * b 0 - a 0 * b 2) +
            u 2 * (a 0 * b 1 - a 1 * b 0)) * (a 2 * b 0 - a 0 * b 2)) ^ 2 +
        (((a 1 * b 2 - a 2 * b 1) ^ 2 + (a 2 * b 0 - a 0 * b 2) ^ 2 +
          (a 0 * b 1 - a 1 * b 0) ^ 2) * u 2 -
          (u 0 * (a 1 * b 2 - a 2 * b 1) + u 1 * (a 2 * b 0 - a 0 * b 2) +
            u 2 * (a 0 * b 1 - a 1 * b 0)) * (a 0 * b 1 - a 1 * b 0)) ^ 2 =
        ((a 1 * b 2 - a 2 * b 1) ^ 2 + (a 2 * b 0 - a 0 * b 2) ^ 2 +
          (a 0 * b 1 - a 1 * b 0) ^ 2) *
        (((a 1 * b 2 - a 2 * b 1) ^ 2 + (a 2 * b 0 - a 0 * b 2) ^ 2 +
          (a 0 * b 1 - a 1 * b 0) ^ 2) * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) -
          (u 0 * (a 1 * b 2 - a 2 * b 1) + u 1 * (a 2 * b 0 - a 0 * b 2) +
            u 2 * (a 0 * b 1 - a 1 * b 0)) ^ 2) := by ring
    rw [hexp, hdet0, mul_zero]
  have hz : ‖‖c‖ ^ 2 • u - (inner ℝ u c) • c‖ = 0 := by
    nlinarith [sq_nonneg ‖‖c‖ ^ 2 • u - (inner ℝ u c) • c‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

private lemma ortho_eq_smul_of_ortho_pair {a b n u : E3}
    (hdet : 0 < ‖a‖ ^ 2 * ‖b‖ ^ 2 - (inner ℝ a b) ^ 2)
    (hn : ‖n‖ = 1) (hna : inner ℝ n a = 0) (hnb : inner ℝ n b = 0)
    (hua : inner ℝ u a = 0) (hub : inner ℝ u b = 0) :
    u = (inner ℝ u n) • n := by
  set c := cross3 a b
  have hc_sq : 0 < ‖c‖ ^ 2 := by rw [norm_sq_cross3]; exact hdet
  have hc_ne : ‖c‖ ≠ 0 := by intro h; rw [h] at hc_sq; norm_num at hc_sq
  have hnc : ‖c‖ ^ 2 • n = (inner ℝ n c) • c := ortho_smul_cross3 hna hnb
  have huc : ‖c‖ ^ 2 • u = (inner ℝ u c) • c := ortho_smul_cross3 hua hub
  have h_in_ne : inner ℝ n c ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hnc
    have h1 := congr_arg norm hnc
    rw [norm_smul, norm_zero, Real.norm_of_nonneg (sq_nonneg _), hn, mul_one] at h1
    linarith
  have hc_eq : c = (‖c‖ ^ 2 / inner ℝ n c) • n := by
    calc c = (inner ℝ n c)⁻¹ • (inner ℝ n c • c) := by
            rw [smul_smul, inv_mul_cancel₀ h_in_ne, one_smul]
      _ = (inner ℝ n c)⁻¹ • (‖c‖ ^ 2 • n) := by rw [← hnc]
      _ = (‖c‖ ^ 2 / inner ℝ n c) • n := by rw [smul_smul, div_eq_inv_mul]
  have hu_smul : u = ((inner ℝ u c) / (inner ℝ n c)) • n := by
    have h1 : ‖c‖ ^ 2 • u = (inner ℝ u c * (‖c‖ ^ 2 / inner ℝ n c)) • n := by
      calc ‖c‖ ^ 2 • u = inner ℝ u c • c := huc
        _ = inner ℝ u c • ((‖c‖ ^ 2 / inner ℝ n c) • n) :=
            congr_arg (fun v : E3 => inner ℝ u c • v) hc_eq
        _ = (inner ℝ u c * (‖c‖ ^ 2 / inner ℝ n c)) • n := by rw [smul_smul]
    have h2 : u = ((‖c‖ ^ 2)⁻¹ * (inner ℝ u c * (‖c‖ ^ 2 / inner ℝ n c))) • n := by
      have := congr_arg (fun v : E3 => (‖c‖ ^ 2)⁻¹ • v) h1
      simpa [smul_smul, inv_mul_cancel₀ hc_sq.ne'] using this
    have hcoef : (‖c‖ ^ 2)⁻¹ * (inner ℝ u c * (‖c‖ ^ 2 / inner ℝ n c)) =
        inner ℝ u c / inner ℝ n c := by
      field_simp [hc_ne, h_in_ne]
    rwa [hcoef] at h2
  have hcoef_eq : inner ℝ u n = inner ℝ u c / inner ℝ n c := by
    conv_lhs => rw [hu_smul]
    rw [inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, hn, one_pow, mul_one]
  rw [hcoef_eq]
  exact hu_smul

private lemma unit_ortho_eq_or_neg {a b n u : E3}
    (hdet : 0 < ‖a‖ ^ 2 * ‖b‖ ^ 2 - (inner ℝ a b) ^ 2)
    (hn : ‖n‖ = 1) (hna : inner ℝ n a = 0) (hnb : inner ℝ n b = 0)
    (hu : ‖u‖ = 1) (hua : inner ℝ u a = 0) (hub : inner ℝ u b = 0) :
    u = n ∨ u = -n := by
  have heq := ortho_eq_smul_of_ortho_pair hdet hn hna hnb hua hub
  have hnorm := congr_arg norm heq
  rw [hu, norm_smul, hn, mul_one, Real.norm_eq_abs] at hnorm
  rcases abs_eq (by positivity : (0 : ℝ) ≤ 1) |>.mp hnorm.symm with h1 | h1
  · left; rw [heq, h1, one_smul]
  · right; rw [heq, h1, neg_one_smul]

private lemma decomp_E3_basis (f : Fin 2 → E3) (n : E3) (g gInv : Matrix (Fin 2) (Fin 2) ℝ)
    (hg : ∀ i j, g i j = inner ℝ (f i) (f j))
    (hinv : g * gInv = 1)
    (hdet : 0 < g 0 0 * g 1 1 - g 0 1 * g 1 0)
    (hn : ‖n‖ = 1) (hnf : ∀ i, inner ℝ n (f i) = 0) (w : E3) :
    w = (∑ k : Fin 2, (∑ l : Fin 2, gInv k l * inner ℝ w (f l)) • f k) +
        (inner ℝ w n) • n := by
  set w' : E3 := w - (∑ k : Fin 2, (∑ l : Fin 2, gInv k l * inner ℝ w (f l)) • f k) -
      (inner ℝ w n) • n
  have hsymm : ∀ i j, g i j = g j i := fun i j => by rw [hg, hg, real_inner_comm]
  have hdet' : 0 < ‖f 0‖ ^ 2 * ‖f 1‖ ^ 2 - (inner ℝ (f 0) (f 1)) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← hg 0 0, ← hg 1 1,
      ← hg 0 1, sq]
    simpa [hsymm 1 0] using hdet
  have hinv_entry : ∀ i l : Fin 2, ∑ k : Fin 2, gInv k l * g k i = if i = l then 1 else 0 := by
    intro i l
    have h1 := congr_fun (congr_fun hinv i) l
    simp only [Matrix.mul_apply, Matrix.one_apply] at h1
    calc ∑ k : Fin 2, gInv k l * g k i
        = ∑ k : Fin 2, g i k * gInv k l := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hsymm k i, mul_comm]
      _ = if i = l then 1 else 0 := h1
  have hw'_f : ∀ i : Fin 2, inner ℝ w' (f i) = 0 := by
    intro i
    simp only [w', inner_sub_left, inner_smul_left, conj_trivial, sum_inner, hnf i, mul_zero,
      sub_zero]
    have hsum : (∑ k : Fin 2, (∑ l : Fin 2, gInv k l * inner ℝ w (f l)) * inner ℝ (f k) (f i)) =
        inner ℝ w (f i) := by
      simp_rw [← hg]
      calc ∑ k : Fin 2, (∑ l : Fin 2, gInv k l * inner ℝ w (f l)) * g k i
          = ∑ k : Fin 2, ∑ l : Fin 2, gInv k l * g k i * inner ℝ w (f l) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun l _ => by ring
        _ = ∑ l : Fin 2, (∑ k : Fin 2, gInv k l * g k i) * inner ℝ w (f l) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ => by rw [Finset.sum_mul]
        _ = ∑ l : Fin 2, (if i = l then (1 : ℝ) else 0) * inner ℝ w (f l) := by
              refine Finset.sum_congr rfl fun l _ => by rw [hinv_entry i l]
        _ = inner ℝ w (f i) := by simp
    rw [hsum, sub_self]
  have hw'_n : inner ℝ w' n = 0 := by
    simp only [w', inner_sub_left, inner_smul_left, conj_trivial, sum_inner,
      real_inner_self_eq_norm_sq, hn, one_pow, mul_one]
    have hfn : ∀ k : Fin 2, inner ℝ (f k) n = 0 := fun k => by rw [real_inner_comm, hnf k]
    simp [hfn]
  have hw'_eq := ortho_eq_smul_of_ortho_pair hdet' hn (hnf 0) (hnf 1) (hw'_f 0) (hw'_f 1)
  rw [hw'_n, zero_smul] at hw'_eq
  have : w - ((∑ k : Fin 2, (∑ l : Fin 2, gInv k l * inner ℝ w (f l)) • f k) +
      (inner ℝ w n) • n) = 0 := by
    rw [sub_add_eq_sub_sub]
    exact hw'_eq
  exact sub_eq_zero.mp this

private lemma unique_E3_basis_coeff (f : Fin 2 → E3) (n : E3) (g gInv : Matrix (Fin 2) (Fin 2) ℝ)
    (hg : ∀ i j, g i j = inner ℝ (f i) (f j))
    (hinv : gInv * g = 1)
    (hnf : ∀ i, inner ℝ n (f i) = 0)
    (c c' : Fin 2 → ℝ) (d d' : ℝ)
    (heq : (∑ k : Fin 2, c k • f k) + d • n = (∑ k : Fin 2, c' k • f k) + d' • n) :
    ∀ m : Fin 2, c m = c' m := by
  have hinner : ∀ l : Fin 2, ∑ k : Fin 2, c k * g k l = ∑ k : Fin 2, c' k * g k l := by
    intro l
    have h1 := congr_arg (fun v : E3 => inner ℝ v (f l)) heq
    simp only [inner_add_left, sum_inner, inner_smul_left, conj_trivial, hnf l, mul_zero,
      add_zero] at h1
    simpa [hg] using h1
  intro m
  have hmul := congr_arg (fun v : Fin 2 → ℝ => ∑ l : Fin 2, gInv m l * v l) (funext hinner)
  have hsymm : ∀ k l, g k l = g l k := fun k l => by rw [hg, hg, real_inner_comm]
  have hcalc : ∀ x : Fin 2 → ℝ,
      (∑ l : Fin 2, gInv m l * ∑ k : Fin 2, x k * g k l) = x m := by
    intro x
    calc ∑ l : Fin 2, gInv m l * ∑ k : Fin 2, x k * g k l
        = ∑ l : Fin 2, ∑ k : Fin 2, (gInv m l * g l k) * x k := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by rw [hsymm k l]; ring
      _ = ∑ k : Fin 2, (∑ l : Fin 2, gInv m l * g l k) * x k := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]
      _ = ∑ k : Fin 2, (if m = k then (1 : ℝ) else 0) * x k := by
            refine Finset.sum_congr rfl fun k _ => ?_
            have h1 := congr_fun (congr_fun hinv m) k
            simp only [Matrix.mul_apply, Matrix.one_apply] at h1
            rw [h1]
      _ = x m := by simp
  rw [hcalc c, hcalc c'] at hmul
  exact hmul

private lemma contDiffOn_cross3 {U : Set E2} {a b : E2 → E3}
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U) :
    ContDiffOn ℝ ∞ (fun y => cross3 (a y) (b y)) U := by
  have ha_coord : ∀ i : Fin 3, ContDiffOn ℝ ∞ (fun y => a y i) U := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).contDiff.comp_contDiffOn ha
  have hb_coord : ∀ i : Fin 3, ContDiffOn ℝ ∞ (fun y => b y i) U := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).contDiff.comp_contDiffOn hb
  unfold cross3
  refine (((((ha_coord 1).mul (hb_coord 2)).sub ((ha_coord 2).mul (hb_coord 1))).smul
    contDiffOn_const).add
    ((((ha_coord 2).mul (hb_coord 0)).sub ((ha_coord 0).mul (hb_coord 2))).smul
      contDiffOn_const)).add
    ((((ha_coord 0).mul (hb_coord 1)).sub ((ha_coord 1).mul (hb_coord 0))).smul
      contDiffOn_const)

/-! Section 2: Calculus helpers on E2 and S2 -/

private noncomputable def pDeriv2Vec (φ : E2 → E3) (i : Fin 2) (y : E2) : E3 :=
  fderiv ℝ φ y (basisVec2 i)

private lemma contDiffOn_pDeriv2Vec {U : Set E2} (hU : IsOpen U) {φ : E2 → E3}
    (hφ : ContDiffOn ℝ ∞ φ U) (i : Fin 2) :
    ContDiffOn ℝ ∞ (pDeriv2Vec φ i) U := by
  have hf : ContDiffOn ℝ ∞ (fderiv ℝ φ) U := hφ.fderiv_of_isOpen hU (by simp)
  exact hf.clm_apply contDiffOn_const

private lemma contDiffOn_partialDeriv2 {U : Set E2} (hU : IsOpen U) {φ : E2 → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ U) (i : Fin 2) :
    ContDiffOn ℝ ∞ (partialDeriv2 φ i) U := by
  have hf : ContDiffOn ℝ ∞ (fderiv ℝ φ) U := hφ.fderiv_of_isOpen hU (by simp)
  exact hf.clm_apply contDiffOn_const

private lemma fderiv_apply_eq_snd_fderiv {U : Set E2} (hU : IsOpen U) {φ : E2 → E3}
    (hφ : ContDiffOn ℝ ∞ φ U) {y : E2} (hy : y ∈ U) (v w : E2) :
    fderiv ℝ (fun z => fderiv ℝ φ z v) y w = fderiv ℝ (fderiv ℝ φ) y w v := by
  have hf : ContDiffAt ℝ ∞ (fderiv ℝ φ) y :=
    (hφ.fderiv_of_isOpen hU (by simp)).contDiffAt (hU.mem_nhds hy)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ φ) y := hf.differentiableAt (by simp)
  have h1 := hdiff.hasFDerivAt.clm_apply (hasFDerivAt_const v y)
  have h2 := congr_arg (fun L => L w) h1.fderiv
  simpa using h2

private lemma two_le_infty : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

private lemma pDeriv2Vec_comm {U : Set E2} (hU : IsOpen U) {φ : E2 → E3}
    (hφ : ContDiffOn ℝ ∞ φ U) {y : E2} (hy : y ∈ U) (i j : Fin 2) :
    pDeriv2Vec (pDeriv2Vec φ j) i y = pDeriv2Vec (pDeriv2Vec φ i) j y := by
  unfold pDeriv2Vec
  rw [fderiv_apply_eq_snd_fderiv hU hφ hy (basisVec2 j) (basisVec2 i),
    fderiv_apply_eq_snd_fderiv hU hφ hy (basisVec2 i) (basisVec2 j)]
  have hmin : minSmoothness ℝ 2 ≤ ∞ := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact two_le_infty
  have hsymm := (hφ.contDiffAt (hU.mem_nhds hy)).isSymmSndFDerivAt hmin
  exact hsymm.eq (basisVec2 i) (basisVec2 j)

private lemma partialDeriv2_inner {U : Set E2} (hU : IsOpen U) {u v : E2 → E3}
    (hu : ContDiffOn ℝ ∞ u U) (hv : ContDiffOn ℝ ∞ v U) {y : E2} (hy : y ∈ U) (i : Fin 2) :
    partialDeriv2 (fun z => inner ℝ (u z) (v z)) i y =
      inner ℝ (pDeriv2Vec u i y) (v y) + inner ℝ (u y) (pDeriv2Vec v i y) := by
  have hu' : DifferentiableAt ℝ u y := (hu.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
  have hv' : DifferentiableAt ℝ v y := (hv.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
  have h1 := hu'.hasFDerivAt.inner ℝ hv'.hasFDerivAt
  have h2 := congr_arg (fun L => L (basisVec2 i)) h1.fderiv
  simpa [partialDeriv2, pDeriv2Vec, add_comm] using h2

private lemma pDeriv2Vec_smul {U : Set E2} (hU : IsOpen U) {c : E2 → ℝ} {v : E2 → E3}
    (hc : ContDiffOn ℝ ∞ c U) (hv : ContDiffOn ℝ ∞ v U) {y : E2} (hy : y ∈ U) (i : Fin 2) :
    pDeriv2Vec (fun z => c z • v z) i y =
      (partialDeriv2 c i y) • v y + c y • pDeriv2Vec v i y := by
  have hc' : DifferentiableAt ℝ c y := (hc.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
  have hv' : DifferentiableAt ℝ v y := (hv.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
  have h1 := hc'.hasFDerivAt.smul hv'.hasFDerivAt
  have h2 := congr_arg (fun L => L (basisVec2 i)) h1.fderiv
  rw [show (fun z => c z • v z) = c • v from rfl]
  simpa [partialDeriv2, pDeriv2Vec, add_comm] using h2

private lemma pDeriv2Vec_add {U : Set E2} (hU : IsOpen U) {u v : E2 → E3}
    (hu : ContDiffOn ℝ ∞ u U) (hv : ContDiffOn ℝ ∞ v U) {y : E2} (hy : y ∈ U) (i : Fin 2) :
    pDeriv2Vec (fun z => u z + v z) i y = pDeriv2Vec u i y + pDeriv2Vec v i y := by
  have hu' : DifferentiableAt ℝ u y := (hu.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
  have hv' : DifferentiableAt ℝ v y := (hv.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
  have h1 := hu'.hasFDerivAt.add hv'.hasFDerivAt
  have h2 := congr_arg (fun L => L (basisVec2 i)) h1.fderiv
  rw [show (fun z => u z + v z) = u + v from rfl]
  simpa [pDeriv2Vec] using h2

private lemma pDeriv2Vec_sub {U : Set E2} (hU : IsOpen U) {u v : E2 → E3}
    (hu : ContDiffOn ℝ ∞ u U) (hv : ContDiffOn ℝ ∞ v U) {y : E2} (hy : y ∈ U) (i : Fin 2) :
    pDeriv2Vec (fun z => u z - v z) i y = pDeriv2Vec u i y - pDeriv2Vec v i y := by
  have hu' : DifferentiableAt ℝ u y := (hu.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
  have hv' : DifferentiableAt ℝ v y := (hv.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
  have h1 := hu'.hasFDerivAt.sub hv'.hasFDerivAt
  have h2 := congr_arg (fun L => L (basisVec2 i)) h1.fderiv
  rw [show (fun z => u z - v z) = u - v from rfl]
  simpa [pDeriv2Vec] using h2

private lemma pDeriv2Vec_congr_on {U : Set E2} (hU : IsOpen U) {u v : E2 → E3}
    (huv : Set.EqOn u v U) {y : E2} (hy : y ∈ U) (i : Fin 2) :
    pDeriv2Vec u i y = pDeriv2Vec v i y := by
  have hev : u =ᶠ[𝓝 y] v := Filter.eventuallyEq_of_mem (hU.mem_nhds hy) huv
  simp [pDeriv2Vec, hev.fderiv_eq]

private lemma partialDeriv2_congr_on {U : Set E2} (hU : IsOpen U) {u v : E2 → ℝ}
    (huv : Set.EqOn u v U) {y : E2} (hy : y ∈ U) (i : Fin 2) :
    partialDeriv2 u i y = partialDeriv2 v i y := by
  have hev : u =ᶠ[𝓝 y] v := Filter.eventuallyEq_of_mem (hU.mem_nhds hy) huv
  simp [partialDeriv2, hev.fderiv_eq]

private lemma deriv_deriv_nonpos_of_isLocalMax {φ : ℝ → ℝ}
    (hφ : ContDiffAt ℝ 2 φ 0) (hmax : IsLocalMax φ 0) :
    deriv (deriv φ) 0 ≤ 0 := by
  by_contra hlt
  push Not at hlt
  have hderiv0 : deriv φ 0 = 0 := hmax.deriv_eq_zero
  have hcd_ev : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 φ t := hφ.eventually (by simp)
  have hdiff_d : DifferentiableAt ℝ (deriv φ) 0 := by
    have hfd : ContDiffAt ℝ 1 (fderiv ℝ φ) 0 := hφ.fderiv_right (by norm_cast)
    exact (hfd.clm_apply contDiffAt_const).differentiableAt (by norm_cast)
  have hslope : Tendsto (fun t : ℝ => t⁻¹ * (deriv φ t - deriv φ 0)) (𝓝[≠] 0)
      (𝓝 (deriv (deriv φ) 0)) := by
    simpa [hasDerivAt_iff_tendsto_slope_zero, slope_def_field] using hdiff_d.hasDerivAt
  have hpos_ev : ∀ᶠ t : ℝ in 𝓝[≠] 0, 0 < t⁻¹ * (deriv φ t - deriv φ 0) :=
    hslope.eventually (Ioi_mem_nhds hlt)
  rw [eventually_nhdsWithin_iff] at hpos_ev
  have hall : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
      φ t ≤ φ 0 ∧ ContDiffAt ℝ 2 φ t ∧ (t ≠ 0 → 0 < t⁻¹ * (deriv φ t - deriv φ 0)) :=
    hmax.and (hcd_ev.and hpos_ev)
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hall
  let b : ℝ := r / 2
  have hb_eq : b = r / 2 := rfl
  have hb_pos : 0 < b := by positivity
  have hcont : ContinuousOn φ (Set.Icc 0 b) := by
    intro t ht
    have ht_ball : dist t 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      linarith [ht.2, hb_eq]
    exact (hr ht_ball).2.1.continuousAt.continuousWithinAt
  have hdiff_on : ∀ t ∈ Set.Ioo 0 b, HasDerivAt φ (deriv φ t) t := by
    intro t ht
    have ht_ball : dist t 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1.le]
      linarith [ht.2, hb_eq]
    exact ((hr ht_ball).2.1.differentiableAt (by simp)).hasDerivAt
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope φ (deriv φ) hb_pos hcont hdiff_on
  have hc_ball : dist c 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hc_mem.1.le]
    linarith [hc_mem.2, hb_eq]
  have hc_ratio : 0 < c⁻¹ * (deriv φ c - deriv φ 0) := (hr hc_ball).2.2 hc_mem.1.ne'
  rw [hderiv0, sub_zero] at hc_ratio
  have hc_dpos : 0 < deriv φ c := by
    have := mul_pos hc_mem.1 hc_ratio
    rwa [← mul_assoc, mul_inv_cancel₀ hc_mem.1.ne', one_mul] at this
  rw [hc_eq, sub_zero] at hc_dpos
  have hφ_gt : φ 0 < φ b := by
    have := mul_pos hc_dpos hb_pos
    rw [div_mul_cancel₀ _ hb_pos.ne'] at this
    linarith
  have hb_ball : dist b 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hb_pos.le]
    linarith [hb_eq]
  have hφ_le : φ b ≤ φ 0 := (hr hb_ball).1
  linarith

private lemma contDiffOn_comp_extChartAt_symm {g : S2 → E3}
    (hg : ContMDiff (𝓡 2) 𝓘(ℝ, E3) ∞ g) (p : S2) :
    ContDiffOn ℝ ∞ (g ∘ (extChartAt (𝓡 2) p).symm) (extChartAt (𝓡 2) p).target := by
  have h1 : ContMDiffOn (𝓡 2) 𝓘(ℝ, E3) ∞ (g ∘ (extChartAt (𝓡 2) p).symm)
      (extChartAt (𝓡 2) p).target :=
    hg.comp_contMDiffOn (contMDiffOn_extChartAt_symm p)
  exact contMDiffOn_iff_contDiffOn.mp h1

private lemma mfderiv_comp_extChartAt_symm {g : S2 → E3}
    (hg : ContMDiff (𝓡 2) 𝓘(ℝ, E3) ∞ g) (p : S2) {y : E2}
    (hy : y ∈ (extChartAt (𝓡 2) p).target) (w : E2) :
    mfderiv (𝓡 2) 𝓘(ℝ, E3) g ((extChartAt (𝓡 2) p).symm y)
      (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p).symm y w) =
      fderiv ℝ (g ∘ (extChartAt (𝓡 2) p).symm) y w := by
  have hopen : IsOpen (extChartAt (𝓡 2) p).target := isOpen_extChartAt_target (I := 𝓡 2) p
  have hsymm_mdiff : MDifferentiableAt (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p).symm y :=
    ((contMDiffOn_extChartAt_symm (n := ∞) p).contMDiffAt (hopen.mem_nhds hy)).mdifferentiableAt
      (by simp)
  have hg_mdiff : MDifferentiableAt (𝓡 2) 𝓘(ℝ, E3) g ((extChartAt (𝓡 2) p).symm y) :=
    hg.mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp_apply (I := 𝓡 2) (I' := 𝓡 2) (I'' := 𝓘(ℝ, E3))
    y hg_mdiff hsymm_mdiff w
  rw [← hcomp, mfderiv_eq_fderiv]
  rfl

private lemma mfderiv_at_eq_fderiv_comp_symm {g : S2 → E3}
    (hg : ContMDiff (𝓡 2) 𝓘(ℝ, E3) ∞ g) (p : S2) (v : TangentSpace (𝓡 2) p) :
    (mfderiv (𝓡 2) 𝓘(ℝ, E3) g p v : E3) =
      fderiv ℝ (g ∘ (extChartAt (𝓡 2) p).symm) (extChartAt (𝓡 2) p p)
        (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p) p v) := by
  set e := extChartAt (𝓡 2) p
  have hev : g =ᶠ[𝓝 p] (g ∘ e.symm) ∘ e := by
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 2) p] with q hq
    simp [e.left_inv hq]
  have hopen : IsOpen e.target := isOpen_extChartAt_target (I := 𝓡 2) p
  have hy₀ : e p ∈ e.target := e.map_source (mem_extChartAt_source p)
  have h1 : MDifferentiableAt (𝓡 2) 𝓘(ℝ, E3) (g ∘ e.symm) (e p) :=
    ((contDiffOn_comp_extChartAt_symm hg p).contDiffAt (hopen.mem_nhds hy₀)).contMDiffAt.mdifferentiableAt
      (by simp)
  have h2 : MDifferentiableAt (𝓡 2) (𝓡 2) e p :=
    (contMDiffAt_extChartAt (I := 𝓡 2) (n := ∞)).mdifferentiableAt (by simp)
  have h3 : mfderiv (𝓡 2) 𝓘(ℝ, E3) g p v =
      mfderiv (𝓡 2) 𝓘(ℝ, E3) ((g ∘ e.symm) ∘ e) p v := by
    rw [hev.mfderiv_eq]
    rfl
  rw [h3, mfderiv_comp_apply (I := 𝓡 2) (I' := 𝓡 2) (I'' := 𝓘(ℝ, E3)) p h1 h2 v, mfderiv_eq_fderiv]
  rfl

private lemma mfderiv_extChartAt_comp_symm_local (p : S2) {y : E2}
    (hy : y ∈ (extChartAt (𝓡 2) p).target) :
    (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p) ((extChartAt (𝓡 2) p).symm y)).comp
      (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p).symm y) =
      ContinuousLinearMap.id ℝ (TangentSpace (𝓡 2) y) := by
  have h := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓡 2) (x := p) hy
  simpa [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] using h

private lemma mfderiv_extChartAt_symm_comp_local (p : S2) {y : E2}
    (hy : y ∈ (extChartAt (𝓡 2) p).target) :
    (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p).symm y).comp
      (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p) ((extChartAt (𝓡 2) p).symm y)) =
      ContinuousLinearMap.id ℝ (TangentSpace (𝓡 2) ((extChartAt (𝓡 2) p).symm y)) := by
  have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := 𝓡 2) (x := p) hy
  simpa [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] using h

private lemma metricInChart_posDef
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    (p : S2) {y : E2} (hy : y ∈ (extChartAt (𝓡 2) p).target) :
    0 < (metricInChart p y).det := by
  set dInv := mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p).symm y
  set dFwd := mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p) ((extChartAt (𝓡 2) p).symm y)
  have hcomp := mfderiv_extChartAt_comp_symm_local p hy
  have hdInv_inj : Function.Injective dInv := by
    intro v1 v2 hv
    have h1 : dFwd (dInv v1) = v1 := congr_arg (fun f => f v1) hcomp
    have h2 : dFwd (dInv v2) = v2 := congr_arg (fun f => f v2) hcomp
    exact h1.symm.trans ((congr_arg dFwd hv).trans h2)
  set v0 := dInv (basisVec2 0)
  set v1 := dInv (basisVec2 1)
  have hv0_ne : v0 ≠ 0 := by
    intro h
    have := hdInv_inj (h.trans (map_zero dInv).symm)
    have h0 := congr_arg (fun v : E2 => v 0) this
    simp [basisVec2] at h0
    change (1 : ℝ) = 0 at h0
    norm_num at h0
  have hg0 : 0 < inner ℝ v0 v0 := real_inner_self_pos.mpr hv0_ne
  have hlin : ∀ c : ℝ, v1 - c • v0 ≠ 0 := by
    intro c hc
    let e0 : TangentSpace (𝓡 2) y := basisVec2 0
    let e1 : TangentSpace (𝓡 2) y := basisVec2 1
    have hsub : dInv (e1 - c • e0) = 0 := by
      rw [map_sub, map_smul]; exact hc
    have hzero := hdInv_inj (hsub.trans (map_zero dInv).symm)
    have h1 := congr_arg (fun v : E2 => v 1) hzero
    have h1' : (basisVec2 1) 1 - c * (basisVec2 0) 1 = (0 : E2) 1 := h1
    simp only [basisVec2, PiLp.single_apply, Fin.isValue, ite_true,
      show (1 : Fin 2) ≠ 0 by decide, ite_false, mul_zero, sub_zero] at h1'
    change (1 : ℝ) = 0 at h1'
    norm_num at h1'
  let c : ℝ := inner ℝ v1 v0 / inner ℝ v0 v0
  have hpos : 0 < inner ℝ (v1 - c • v0) (v1 - c • v0) := real_inner_self_pos.mpr (hlin c)
  have hexp : inner ℝ (v1 - c • v0) (v1 - c • v0) =
      (inner ℝ v0 v0 * inner ℝ v1 v1 - inner ℝ v0 v1 * inner ℝ v1 v0) / inner ℝ v0 v0 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, real_inner_comm v1 v0]
    simp only [conj_trivial, c]
    field_simp [hg0.ne']
    ring
  rw [hexp] at hpos
  have hmul := (div_pos_iff_of_pos_right hg0).mp hpos
  rw [Matrix.det_fin_two]
  exact hmul

private lemma invMetricInChart_mul_metricInChart
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    (p : S2) {y : E2} (hy : y ∈ (extChartAt (𝓡 2) p).target) :
    invMetricInChart p y * metricInChart p y = 1 := by
  have hdet : (metricInChart p y).det ≠ 0 := (metricInChart_posDef p hy).ne'
  have hu : IsUnit (metricInChart p y).det := isUnit_iff_ne_zero.mpr hdet
  exact Matrix.nonsing_inv_mul _ hu

private lemma metricInChart_mul_invMetricInChart
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    (p : S2) {y : E2} (hy : y ∈ (extChartAt (𝓡 2) p).target) :
    metricInChart p y * invMetricInChart p y = 1 := by
  have hdet : (metricInChart p y).det ≠ 0 := (metricInChart_posDef p hy).ne'
  have hu : IsUnit (metricInChart p y).det := isUnit_iff_ne_zero.mpr hdet
  exact Matrix.mul_nonsing_inv _ hu

/-! Section 3: Existence and smoothness of the outward unit normal N -/

private lemma exists_outward_normal_at
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    (K : Set E3) (F : S2 → E3) (hF : IsSmoothConvexEmbedding K F) (p : S2) :
    ∃ n : E3, ‖n‖ = 1 ∧
      (∀ v : TangentSpace (𝓡 2) p, inner ℝ n (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = 0) ∧
      (∀ x ∈ K, inner ℝ (x - F p) n ≤ 0) ∧
      (∀ x ∈ interior K, inner ℝ (x - F p) n < 0) := by
  rcases hF with ⟨hK_comp, hK_conv, hK_int, hF_smooth, _hF_inj, hF_range, _hF_isom⟩
  have hFp_fr : F p ∈ frontier K := by rw [← hF_range]; exact ⟨p, rfl⟩
  have hFp_not_int : F p ∉ interior K := hFp_fr.2
  obtain ⟨L, hL⟩ := geometric_hahn_banach_open_point hK_conv.interior isOpen_interior hFp_not_int
  set w : E3 := (InnerProductSpace.toDual ℝ E3).symm L
  have hw_eq : ∀ x : E3, inner ℝ w x = L x := fun x => InnerProductSpace.toDual_symm_apply
  have hw_lt : ∀ x ∈ interior K, inner ℝ (x - F p) w < 0 := by
    intro x hx
    rw [inner_sub_left, real_inner_comm w x, real_inner_comm w (F p), hw_eq, hw_eq]
    linarith [hL x hx]
  have hw_ne : w ≠ 0 := by
    obtain ⟨x₀, hx₀⟩ := hK_int
    intro h0
    have := hw_lt x₀ hx₀
    rw [h0, inner_zero_right] at this
    exact lt_irrefl _ this
  set n : E3 := ‖w‖⁻¹ • w
  have hn_norm : ‖n‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
  have hn_lt : ∀ x ∈ interior K, inner ℝ (x - F p) n < 0 := by
    intro x hx
    rw [inner_smul_right]
    have hpos : 0 < ‖w‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hw_ne)
    exact mul_neg_of_pos_of_neg hpos (hw_lt x hx)
  have hn_le : ∀ x ∈ K, inner ℝ (x - F p) n ≤ 0 := by
    intro x hx
    have hcl : closure (interior K) = closure K :=
      hK_conv.closure_interior_eq_closure_of_nonempty_interior hK_int
    have hx_cl : x ∈ closure (interior K) := by rw [hcl]; exact subset_closure hx
    have hclosed : IsClosed {z : E3 | inner ℝ (z - F p) n ≤ 0} :=
      isClosed_le ((continuous_id.sub continuous_const).inner continuous_const) continuous_const
    exact closure_minimal (fun z hz => (hn_lt z hz).le) hclosed hx_cl
  have hn_ortho : ∀ v : TangentSpace (𝓡 2) p,
      inner ℝ n (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = 0 := by
    set e := extChartAt (𝓡 2) p
    set y₀ : E2 := e p
    have hy₀ : y₀ ∈ e.target := e.map_source (mem_extChartAt_source p)
    have hopen : IsOpen e.target := isOpen_extChartAt_target (I := 𝓡 2) p
    set f : E2 → E3 := F ∘ e.symm
    set φ : E2 → ℝ := fun y => inner ℝ n (f y - F p)
    have hmax : IsLocalMax φ y₀ := by
      refine Filter.eventually_of_mem (hopen.mem_nhds hy₀) fun y hy => ?_
      have hfy_K : f y ∈ K := by
        have hfr : f y ∈ frontier K := by rw [← hF_range]; exact ⟨e.symm y, rfl⟩
        exact hK_comp.isClosed.frontier_subset hfr
      have hφ0 : φ y₀ = 0 := by
        simp only [φ, f, Function.comp_apply, y₀, e.left_inv (mem_extChartAt_source p),
          sub_self, inner_zero_right]
      rw [hφ0, show φ y = inner ℝ (f y - F p) n from real_inner_comm (f y - F p) n]
      exact hn_le (f y) hfy_K
    have hfderiv0 : fderiv ℝ φ y₀ = 0 := hmax.fderiv_eq_zero
    have hf_cd : ContDiffOn ℝ ∞ f e.target := contDiffOn_comp_extChartAt_symm hF_smooth p
    have hf_diff : DifferentiableAt ℝ f y₀ :=
      (hf_cd.contDiffAt (hopen.mem_nhds hy₀)).differentiableAt (by simp)
    have hφ_fderiv : HasFDerivAt φ
        ((innerSL ℝ n).comp (fderiv ℝ f y₀)) y₀ := by
      have hsub : HasFDerivAt (fun y => f y - F p) (fderiv ℝ f y₀) y₀ :=
        hf_diff.hasFDerivAt.sub_const (F p)
      exact (innerSL ℝ n).hasFDerivAt.comp y₀ hsub
    have heq_fderiv : (innerSL ℝ n).comp (fderiv ℝ f y₀) = 0 :=
      hφ_fderiv.fderiv.symm.trans hfderiv0
    intro v
    set w' : E2 := mfderiv (𝓡 2) (𝓡 2) e p v
    have hfv : (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v : E3) = fderiv ℝ f y₀ w' :=
      mfderiv_at_eq_fderiv_comp_symm hF_smooth p v
    change inner ℝ n (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v : E3) = 0
    rw [hfv]
    have h0 := congr_arg (fun T => T w') heq_fderiv
    simpa [innerSL_apply_apply] using h0
  exact ⟨n, hn_norm, hn_ortho, hn_le, hn_lt⟩

private noncomputable def outwardNormal
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    (K : Set E3) (F : S2 → E3) (hF : IsSmoothConvexEmbedding K F) (p : S2) : E3 :=
  Classical.choose (exists_outward_normal_at K F hF p)

private lemma outwardNormal_spec
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    (K : Set E3) (F : S2 → E3) (hF : IsSmoothConvexEmbedding K F) (p : S2) :
    ‖outwardNormal K F hF p‖ = 1 ∧
      (∀ v : TangentSpace (𝓡 2) p,
        inner ℝ (outwardNormal K F hF p) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = 0) ∧
      (∀ x ∈ K, inner ℝ (x - F p) (outwardNormal K F hF p) ≤ 0) ∧
      (∀ x ∈ interior K, inner ℝ (x - F p) (outwardNormal K F hF p) < 0) :=
  Classical.choose_spec (exists_outward_normal_at K F hF p)

private lemma contMDiff_outwardNormal
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    (K : Set E3) (F : S2 → E3) (hF : IsSmoothConvexEmbedding K F) :
    ContMDiff (𝓡 2) 𝓘(ℝ, E3) ∞ (outwardNormal K F hF) := by
  set N := outwardNormal K F hF
  rcases hF with ⟨_hK_comp, _hK_conv, hK_int, hF_smooth, _hF_inj, _hF_range, hF_isom⟩
  obtain ⟨x₀, hx₀⟩ := hK_int
  intro p
  set e := extChartAt (𝓡 2) p
  set U := e.target
  have hopen : IsOpen U := isOpen_extChartAt_target (I := 𝓡 2) p
  set y₀ := e p
  have hy₀ : y₀ ∈ U := e.map_source (mem_extChartAt_source p)
  set f : E2 → E3 := F ∘ e.symm
  have hf_cd : ContDiffOn ℝ ∞ f U := contDiffOn_comp_extChartAt_symm hF_smooth p
  set f0 : E2 → E3 := pDeriv2Vec f 0
  set f1 : E2 → E3 := pDeriv2Vec f 1
  have hf0_cd : ContDiffOn ℝ ∞ f0 U := contDiffOn_pDeriv2Vec hopen hf_cd 0
  have hf1_cd : ContDiffOn ℝ ∞ f1 U := contDiffOn_pDeriv2Vec hopen hf_cd 1
  have hfi_eq : ∀ (y : E2), y ∈ U → ∀ (i : Fin 2),
      pDeriv2Vec f i y =
        (mfderiv (𝓡 2) 𝓘(ℝ, E3) F (e.symm y) (mfderiv (𝓡 2) (𝓡 2) e.symm y (basisVec2 i)) : E3) := by
    intro y hy i
    exact (mfderiv_comp_extChartAt_symm hF_smooth p hy (basisVec2 i)).symm
  have hdet_pos : ∀ y ∈ U, 0 < ‖f0 y‖ ^ 2 * ‖f1 y‖ ^ 2 - (inner ℝ (f0 y) (f1 y)) ^ 2 := by
    intro y hy
    have hinner : ∀ i j : Fin 2, inner ℝ (pDeriv2Vec f i y) (pDeriv2Vec f j y) =
        metricInChart p y i j := by
      intro i j
      rw [hfi_eq y hy i, hfi_eq y hy j]
      exact hF_isom (e.symm y) (mfderiv (𝓡 2) (𝓡 2) e.symm y (basisVec2 i))
        (mfderiv (𝓡 2) (𝓡 2) e.symm y (basisVec2 j))
    have hpos := metricInChart_posDef p hy
    rw [Matrix.det_fin_two] at hpos
    have hsymm : metricInChart p y 0 1 = metricInChart p y 1 0 := by
      simp only [metricInChart, Matrix.of_apply]
      exact real_inner_comm _ _
    have h00 : ‖f0 y‖ ^ 2 = metricInChart p y 0 0 := by
      rw [← real_inner_self_eq_norm_sq]; exact hinner 0 0
    have h11 : ‖f1 y‖ ^ 2 = metricInChart p y 1 1 := by
      rw [← real_inner_self_eq_norm_sq]; exact hinner 1 1
    have h01 : inner ℝ (f0 y) (f1 y) = metricInChart p y 0 1 := hinner 0 1
    rw [h00, h11, h01, sq]
    rw [← hsymm] at hpos
    exact hpos
  set c : E2 → E3 := fun y => cross3 (f0 y) (f1 y)
  have hc_cd : ContDiffOn ℝ ∞ c U := contDiffOn_cross3 hf0_cd hf1_cd
  have hc_sq_pos : ∀ y ∈ U, 0 < inner ℝ (c y) (c y) := by
    intro y hy
    rw [real_inner_self_eq_norm_sq, norm_sq_cross3]
    exact hdet_pos y hy
  set u : E2 → E3 := fun y => (Real.sqrt (inner ℝ (c y) (c y)))⁻¹ • c y
  have hu_cd : ContDiffOn ℝ ∞ u U := by
    have hsq : ContDiffOn ℝ ∞ (fun y => inner ℝ (c y) (c y)) U := hc_cd.inner ℝ hc_cd
    have hsqrt : ContDiffOn ℝ ∞ (fun y => Real.sqrt (inner ℝ (c y) (c y))) U :=
      hsq.sqrt fun y hy => (hc_sq_pos y hy).ne'
    have hinv : ContDiffOn ℝ ∞ (fun y => (Real.sqrt (inner ℝ (c y) (c y)))⁻¹) U :=
      hsqrt.inv fun y hy => (Real.sqrt_pos.mpr (hc_sq_pos y hy)).ne'
    exact hinv.smul hc_cd
  have hu_norm : ∀ y ∈ U, ‖u y‖ = 1 := by
    intro y hy
    have hpos : 0 < ‖c y‖ := by
      have := hc_sq_pos y hy
      rw [real_inner_self_eq_norm_sq] at this
      nlinarith [norm_nonneg (c y)]
    have hsqrt : Real.sqrt (inner ℝ (c y) (c y)) = ‖c y‖ := by
      rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    simp only [u, hsqrt, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ hpos.ne'
  have hu_ortho0 : ∀ y ∈ U, inner ℝ (u y) (f0 y) = 0 := by
    intro y _
    simp [u, c, inner_smul_left, inner_cross3_left]
  have hu_ortho1 : ∀ y ∈ U, inner ℝ (u y) (f1 y) = 0 := by
    intro y _
    simp [u, c, inner_smul_left, inner_cross3_right]
  have hN_pm : ∀ y ∈ U, N (e.symm y) = u y ∨ N (e.symm y) = -u y := by
    intro y hy
    have hspec := outwardNormal_spec K F ⟨_hK_comp, _hK_conv, ⟨x₀, hx₀⟩, hF_smooth, _hF_inj,
      _hF_range, hF_isom⟩ (e.symm y)
    have hN0 : inner ℝ (N (e.symm y)) (f0 y) = 0 := by
      rw [show f0 y = pDeriv2Vec f 0 y from rfl, hfi_eq y hy 0]
      exact hspec.2.1 _
    have hN1 : inner ℝ (N (e.symm y)) (f1 y) = 0 := by
      rw [show f1 y = pDeriv2Vec f 1 y from rfl, hfi_eq y hy 1]
      exact hspec.2.1 _
    exact unit_ortho_eq_or_neg (hdet_pos y hy) (hu_norm y hy) (hu_ortho0 y hy) (hu_ortho1 y hy)
      hspec.1 hN0 hN1
  have hN_lt : ∀ y ∈ U, inner ℝ (x₀ - f y) (N (e.symm y)) < 0 := fun y _ =>
    (outwardNormal_spec K F ⟨_hK_comp, _hK_conv, ⟨x₀, hx₀⟩, hF_smooth, _hF_inj,
      _hF_range, hF_isom⟩ (e.symm y)).2.2.2 x₀ hx₀
  set φ : E2 → ℝ := fun y => inner ℝ (x₀ - f y) (u y)
  have hφ_cont : ContinuousAt φ y₀ := by
    have hcd : ContDiffOn ℝ ∞ φ U :=
      (contDiffOn_const.sub hf_cd).inner ℝ hu_cd
    exact (hcd.contDiffAt (hopen.mem_nhds hy₀)).continuousAt
  have hcongr_and_smooth : ∀ (s : ℝ), (s = 1 ∨ s = -1) →
      (∀ᶠ y in 𝓝 y₀, N (e.symm y) = s • u y) →
      ContMDiffAt (𝓡 2) 𝓘(ℝ, E3) ∞ N p := by
    intro s _hs hev
    have hsu : ContDiffAt ℝ ∞ (fun y => s • u y) y₀ :=
      (hu_cd.const_smul s).contDiffAt (hopen.mem_nhds hy₀)
    have hcomp : ContMDiffAt (𝓡 2) 𝓘(ℝ, E3) ∞ ((fun y => s • u y) ∘ e) p :=
      hsu.contMDiffAt.comp p contMDiffAt_extChartAt
    have hev_p : N =ᶠ[𝓝 p] ((fun y => s • u y) ∘ e) := by
      have he_cont : ContinuousAt e p := continuousAt_extChartAt (I := 𝓡 2) p
      have hsrc : ∀ᶠ q in 𝓝 p, q ∈ e.source := extChartAt_source_mem_nhds (I := 𝓡 2) p
      have h1 : ∀ᶠ q in 𝓝 p, N (e.symm (e q)) = s • u (e q) := he_cont.eventually hev
      filter_upwards [hsrc, h1] with q hq hq1
      simpa [e.left_inv hq] using hq1
    exact hcomp.congr_of_eventuallyEq hev_p
  rcases hN_pm y₀ hy₀ with hpos | hneg
  · have hφ0 : φ y₀ < 0 := by
      have := hN_lt y₀ hy₀
      rwa [hpos] at this
    have hev_lt : ∀ᶠ y in 𝓝 y₀, y ∈ U ∧ φ y < 0 :=
      Filter.inter_mem (hopen.mem_nhds hy₀) (hφ_cont.eventually (Iio_mem_nhds hφ0))
    refine hcongr_and_smooth 1 (Or.inl rfl) ?_
    filter_upwards [hev_lt] with y ⟨hy, hφy⟩
    rcases hN_pm y hy with h1 | h2
    · simpa using h1
    · exfalso
      have hlt := hN_lt y hy
      rw [h2, inner_neg_right] at hlt
      linarith
  · have hφ0 : 0 < φ y₀ := by
      have := hN_lt y₀ hy₀
      rw [hneg, inner_neg_right] at this
      linarith
    have hev_gt : ∀ᶠ y in 𝓝 y₀, y ∈ U ∧ 0 < φ y :=
      Filter.inter_mem (hopen.mem_nhds hy₀) (hφ_cont.eventually (Ioi_mem_nhds hφ0))
    refine hcongr_and_smooth (-1) (Or.inr rfl) ?_
    filter_upwards [hev_gt] with y ⟨hy, hφy⟩
    rcases hN_pm y hy with h1 | h2
    · exfalso
      have hlt := hN_lt y hy
      rw [h1] at hlt
      linarith
    · simpa using h2

/-! Section 4: Shape operator B and its extrinsic and algebraic properties -/

private noncomputable def shapeOpOf
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    (F N : S2 → E3) (p : S2) :
    TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p :=
  letI : FiniteDimensional ℝ (TangentSpace (𝓡 2) p) :=
    inferInstanceAs (FiniteDimensional ℝ E2)
  letI : CompleteSpace (TangentSpace (𝓡 2) p) :=
    FiniteDimensional.complete ℝ (TangentSpace (𝓡 2) p)
  let dF : TangentSpace (𝓡 2) p →L[ℝ] E3 := mfderiv (𝓡 2) 𝓘(ℝ, E3) F p
  let dN : TangentSpace (𝓡 2) p →L[ℝ] E3 := mfderiv (𝓡 2) 𝓘(ℝ, E3) N p
  dF.adjoint.comp dN

private lemma inner_mfderiv_normal_eq_zero
    (N : S2 → E3) (hN_smooth : ContMDiff (𝓡 2) 𝓘(ℝ, E3) ∞ N)
    (hN_norm : ∀ p : S2, ‖N p‖ = 1) (p : S2) (v : TangentSpace (𝓡 2) p) :
    inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) N p v : E3) (N p) = 0 := by
  set e := extChartAt (𝓡 2) p
  set y₀ := e p
  have hy₀ : y₀ ∈ e.target := e.map_source (mem_extChartAt_source p)
  have hopen : IsOpen e.target := isOpen_extChartAt_target (I := 𝓡 2) p
  set n : E2 → E3 := N ∘ e.symm
  have hn_cd : ContDiffOn ℝ ∞ n e.target := contDiffOn_comp_extChartAt_symm hN_smooth p
  have hn_diff : DifferentiableAt ℝ n y₀ :=
    (hn_cd.contDiffAt (hopen.mem_nhds hy₀)).differentiableAt (by simp)
  have hconst : (fun y => inner ℝ (n y) (n y)) =ᶠ[𝓝 y₀] (fun _ => (1 : ℝ)) := by
    refine Filter.eventually_of_mem (hopen.mem_nhds hy₀) fun y _ => ?_
    dsimp only [n, Function.comp_apply]
    rw [real_inner_self_eq_norm_sq, hN_norm (e.symm y), one_pow]
  have hf1 : fderiv ℝ (fun y => inner ℝ (n y) (n y)) y₀ = 0 := by
    rw [hconst.fderiv_eq]
    exact fderiv_const_apply (1 : ℝ)
  have hf2 := hn_diff.hasFDerivAt.inner ℝ hn_diff.hasFDerivAt
  have hsymm : e.symm y₀ = p := e.left_inv (mem_extChartAt_source p)
  set w : E2 := mfderiv (𝓡 2) (𝓡 2) e p v
  have hmf : (mfderiv (𝓡 2) 𝓘(ℝ, E3) N p v : E3) = fderiv ℝ n y₀ w :=
    mfderiv_at_eq_fderiv_comp_symm hN_smooth p v
  have h0 := congr_arg (fun L => L w) (hf2.fderiv.symm.trans hf1)
  have h0' : inner ℝ (n y₀) (fderiv ℝ n y₀ w) + inner ℝ (fderiv ℝ n y₀ w) (n y₀) = 0 := by
    simpa [fderivInnerCLM_apply] using h0
  rw [real_inner_comm (fderiv ℝ n y₀ w) (n y₀)] at h0'
  have hres : inner ℝ (fderiv ℝ n y₀ w) (n y₀) = 0 := by linarith
  rw [hmf, show N p = n y₀ by simp [n, hsymm]]
  exact hres

private lemma finrank_tangentSpace_local (p : S2) :
    Module.finrank ℝ (TangentSpace (𝓡 2) p) = 2 := by
  show Module.finrank ℝ E2 = 2
  simp [E2]

private lemma mfderiv_F_shapeOpOf_eq
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    (F N : S2 → E3)
    (hF_isom : ∀ (p : S2) (u v : TangentSpace (𝓡 2) p),
      inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = inner ℝ u v)
    (hN_smooth : ContMDiff (𝓡 2) 𝓘(ℝ, E3) ∞ N)
    (hN_norm : ∀ p : S2, ‖N p‖ = 1)
    (hN_ortho : ∀ (p : S2) (v : TangentSpace (𝓡 2) p),
      inner ℝ (N p) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = 0)
    (p : S2) (v : TangentSpace (𝓡 2) p) :
    mfderiv (𝓡 2) 𝓘(ℝ, E3) F p (shapeOpOf F N p v) = mfderiv (𝓡 2) 𝓘(ℝ, E3) N p v := by
  let : FiniteDimensional ℝ (TangentSpace (𝓡 2) p) :=
    inferInstanceAs (FiniteDimensional ℝ E2)
  let : CompleteSpace (TangentSpace (𝓡 2) p) :=
    FiniteDimensional.complete ℝ (TangentSpace (𝓡 2) p)
  set dF : TangentSpace (𝓡 2) p →L[ℝ] E3 := mfderiv (𝓡 2) 𝓘(ℝ, E3) F p
  set dN : TangentSpace (𝓡 2) p →L[ℝ] E3 := mfderiv (𝓡 2) 𝓘(ℝ, E3) N p
  set ob : OrthonormalBasis (Fin 2) ℝ (TangentSpace (𝓡 2) p) :=
    (stdOrthonormalBasis ℝ (TangentSpace (𝓡 2) p)).reindex
      (finCongr (finrank_tangentSpace_local p))
  let fvec : Fin 2 → E3 := fun i => dF (ob i)
  have hg_eq : ∀ i j : Fin 2, (1 : Matrix (Fin 2) (Fin 2) ℝ) i j = inner ℝ (fvec i) (fvec j) := by
    intro i j
    have h1 : inner ℝ (fvec i) (fvec j) = inner ℝ (ob i) (ob j) := hF_isom p (ob i) (ob j)
    rw [h1, ob.inner_eq_ite]
    simp [Matrix.one_apply]
  have hdet : 0 < (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 -
      (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 := by norm_num
  have hnf : ∀ i : Fin 2, inner ℝ (N p) (fvec i) = 0 := fun i => hN_ortho p (ob i)
  have hdecomp := decomp_E3_basis fvec (N p) 1 1 hg_eq (mul_one 1) hdet (hN_norm p) hnf (dN v)
  have hdn_ortho : inner ℝ (dN v) (N p) = 0 := inner_mfderiv_normal_eq_zero N hN_smooth hN_norm p v
  rw [hdn_ortho, zero_smul, add_zero] at hdecomp
  set u : TangentSpace (𝓡 2) p :=
    ∑ k : Fin 2, (∑ l : Fin 2, (1 : Matrix (Fin 2) (Fin 2) ℝ) k l * inner ℝ (dN v) (fvec l)) • ob k
  have hdFu : dF u = dN v := by
    rw [hdecomp]
    simp [u, fvec, map_smul]
  have hadj : dF.adjoint (dF u) = u := by
    refine ext_inner_right ℝ fun z => ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact hF_isom p u z
  show dF (dF.adjoint (dN v)) = dN v
  rw [← hdFu, hadj]

/-! Section 5: Local coordinate formulas, Gauss-Codazzi equations, and positivity -/

private lemma endomInChart_weingarten
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    (F N : S2 → E3) (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    (hF_smooth : ContMDiff (𝓡 2) 𝓘(ℝ, E3) ∞ F)
    (hN_smooth : ContMDiff (𝓡 2) 𝓘(ℝ, E3) ∞ N)
    (hWein : ∀ (p : S2) (v : TangentSpace (𝓡 2) p),
      mfderiv (𝓡 2) 𝓘(ℝ, E3) N p v = mfderiv (𝓡 2) 𝓘(ℝ, E3) F p (B p v))
    (p : S2) {y : E2} (hy : y ∈ (extChartAt (𝓡 2) p).target) (j : Fin 2) :
    pDeriv2Vec (N ∘ (extChartAt (𝓡 2) p).symm) j y =
      ∑ k : Fin 2, endomInChart B p y k j • pDeriv2Vec (F ∘ (extChartAt (𝓡 2) p).symm) k y := by
  set e := extChartAt (𝓡 2) p
  set q := e.symm y
  set dInv := mfderiv (𝓡 2) (𝓡 2) e.symm y
  set dFwd := mfderiv (𝓡 2) (𝓡 2) e q
  set w : E2 := dFwd (B q (dInv (basisVec2 j)))
  have hw_decomp : w = w 0 • basisVec2 0 + w 1 • basisVec2 1 := by
    ext i; fin_cases i <;> simp [basisVec2]
  have hB_decomp : B q (dInv (basisVec2 j)) =
      ∑ k : Fin 2, endomInChart B p y k j • dInv (basisVec2 k) := by
    have hcomp := mfderiv_extChartAt_symm_comp_local p hy
    have h1 : dInv (dFwd (B q (dInv (basisVec2 j)))) = B q (dInv (basisVec2 j)) :=
      congr_arg (fun T => T (B q (dInv (basisVec2 j)))) hcomp
    rw [← h1]
    change dInv w = _
    rw [hw_decomp]
    let e0 : TangentSpace (𝓡 2) y := basisVec2 0
    let e1 : TangentSpace (𝓡 2) y := basisVec2 1
    change dInv (w 0 • e0 + w 1 • e1) = _
    rw [map_add, map_smul, map_smul, Fin.sum_univ_two]
    rfl
  have h1 : pDeriv2Vec (N ∘ e.symm) j y =
      (mfderiv (𝓡 2) 𝓘(ℝ, E3) N q (dInv (basisVec2 j)) : E3) :=
    (mfderiv_comp_extChartAt_symm hN_smooth p hy (basisVec2 j)).symm
  have h2 : (mfderiv (𝓡 2) 𝓘(ℝ, E3) N q (dInv (basisVec2 j)) : E3) =
      (mfderiv (𝓡 2) 𝓘(ℝ, E3) F q (B q (dInv (basisVec2 j))) : E3) :=
    hWein q (dInv (basisVec2 j))
  have h3 : (mfderiv (𝓡 2) 𝓘(ℝ, E3) F q (B q (dInv (basisVec2 j))) : E3) =
      ∑ k : Fin 2, endomInChart B p y k j • pDeriv2Vec (F ∘ e.symm) k y := by
    rw [hB_decomp, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul]
    congr 1
    exact mfderiv_comp_extChartAt_symm hF_smooth p hy (basisVec2 k)
  exact h1.trans (h2.trans h3)

private lemma metricInChart_eq_inner_pDeriv2Vec
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    (F : S2 → E3) (hF_smooth : ContMDiff (𝓡 2) 𝓘(ℝ, E3) ∞ F)
    (hF_isom : ∀ (p : S2) (u v : TangentSpace (𝓡 2) p),
      inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = inner ℝ u v)
    (p : S2) {y : E2} (hy : y ∈ (extChartAt (𝓡 2) p).target) (i j : Fin 2) :
    metricInChart p y i j =
      inner ℝ (pDeriv2Vec (F ∘ (extChartAt (𝓡 2) p).symm) i y)
        (pDeriv2Vec (F ∘ (extChartAt (𝓡 2) p).symm) j y) := by
  simp only [metricInChart, Matrix.of_apply, pDeriv2Vec]
  rw [← mfderiv_comp_extChartAt_symm hF_smooth p hy (basisVec2 i),
    ← mfderiv_comp_extChartAt_symm hF_smooth p hy (basisVec2 j)]
  exact (hF_isom ((extChartAt (𝓡 2) p).symm y)
    (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p).symm y (basisVec2 i))
    (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p).symm y (basisVec2 j))).symm

private lemma contDiffOn_metricInChart
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    (F : S2 → E3) (hF_smooth : ContMDiff (𝓡 2) 𝓘(ℝ, E3) ∞ F)
    (hF_isom : ∀ (p : S2) (u v : TangentSpace (𝓡 2) p),
      inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = inner ℝ u v)
    (p : S2) (i j : Fin 2) :
    ContDiffOn ℝ ∞ (fun y => metricInChart p y i j) (extChartAt (𝓡 2) p).target := by
  have hopen : IsOpen (extChartAt (𝓡 2) p).target := isOpen_extChartAt_target (I := 𝓡 2) p
  have hf := contDiffOn_comp_extChartAt_symm hF_smooth p
  have h1 : ContDiffOn ℝ ∞
      (fun y => inner ℝ (pDeriv2Vec (F ∘ (extChartAt (𝓡 2) p).symm) i y)
        (pDeriv2Vec (F ∘ (extChartAt (𝓡 2) p).symm) j y))
      (extChartAt (𝓡 2) p).target :=
    (contDiffOn_pDeriv2Vec hopen hf i).inner ℝ (contDiffOn_pDeriv2Vec hopen hf j)
  exact h1.congr fun y hy => metricInChart_eq_inner_pDeriv2Vec F hF_smooth hF_isom p hy i j

private lemma contDiffOn_invMetricInChart
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    (F : S2 → E3) (hF_smooth : ContMDiff (𝓡 2) 𝓘(ℝ, E3) ∞ F)
    (hF_isom : ∀ (p : S2) (u v : TangentSpace (𝓡 2) p),
      inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = inner ℝ u v)
    (p : S2) (i j : Fin 2) :
    ContDiffOn ℝ ∞ (fun y => invMetricInChart p y i j) (extChartAt (𝓡 2) p).target := by
  have hg := contDiffOn_metricInChart F hF_smooth hF_isom p
  have hdet_cd : ContDiffOn ℝ ∞ (fun y => (metricInChart p y).det) (extChartAt (𝓡 2) p).target := by
    have : (fun y => (metricInChart p y).det) =
        fun y => metricInChart p y 0 0 * metricInChart p y 1 1 -
          metricInChart p y 0 1 * metricInChart p y 1 0 := by
      ext y; exact Matrix.det_fin_two _
    rw [this]
    exact ((hg 0 0).mul (hg 1 1)).sub ((hg 0 1).mul (hg 1 0))
  have hdet_inv : ContDiffOn ℝ ∞ (fun y => ((metricInChart p y).det)⁻¹)
      (extChartAt (𝓡 2) p).target :=
    hdet_cd.inv fun y hy => (metricInChart_posDef p hy).ne'
  have hinv_entry : ∀ y, invMetricInChart p y i j =
      ((metricInChart p y).det)⁻¹ * (Matrix.adjugate (metricInChart p y) i j) := by
    intro y
    change ((metricInChart p y)⁻¹) i j = _
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
    simp
  simp_rw [hinv_entry]
  refine hdet_inv.mul ?_
  fin_cases i <;> fin_cases j
  · simpa [Matrix.adjugate_fin_two] using hg 1 1
  · simpa [Matrix.adjugate_fin_two] using (hg 0 1).neg
  · simpa [Matrix.adjugate_fin_two] using (hg 1 0).neg
  · simpa [Matrix.adjugate_fin_two] using hg 0 0

private lemma contDiffOn_christoffelInChart
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    (F : S2 → E3) (hF_smooth : ContMDiff (𝓡 2) 𝓘(ℝ, E3) ∞ F)
    (hF_isom : ∀ (p : S2) (u v : TangentSpace (𝓡 2) p),
      inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = inner ℝ u v)
    (p : S2) (k i j : Fin 2) :
    ContDiffOn ℝ ∞ (christoffelInChart p k i j) (extChartAt (𝓡 2) p).target := by
  have hopen : IsOpen (extChartAt (𝓡 2) p).target := isOpen_extChartAt_target (I := 𝓡 2) p
  have hg := contDiffOn_metricInChart F hF_smooth hF_isom p
  have hginv := contDiffOn_invMetricInChart F hF_smooth hF_isom p
  unfold christoffelInChart
  refine contDiffOn_const.mul ?_
  refine ContDiffOn.sum fun l _ => ?_
  exact (hginv k l).mul
    (((contDiffOn_partialDeriv2 hopen (hg j l) i).add
      (contDiffOn_partialDeriv2 hopen (hg i l) j)).sub
      (contDiffOn_partialDeriv2 hopen (hg i j) l))

private lemma christoffelInChart_eq_inner
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    (F : S2 → E3) (hF_smooth : ContMDiff (𝓡 2) 𝓘(ℝ, E3) ∞ F)
    (hF_isom : ∀ (p : S2) (u v : TangentSpace (𝓡 2) p),
      inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = inner ℝ u v)
    (p : S2) {y : E2} (hy : y ∈ (extChartAt (𝓡 2) p).target) (k i j : Fin 2) :
    christoffelInChart p k i j y =
      ∑ l : Fin 2, invMetricInChart p y k l *
        inner ℝ (pDeriv2Vec (pDeriv2Vec (F ∘ (extChartAt (𝓡 2) p).symm) j) i y)
          (pDeriv2Vec (F ∘ (extChartAt (𝓡 2) p).symm) l y) := by
  set U := (extChartAt (𝓡 2) p).target
  have hopen : IsOpen U := isOpen_extChartAt_target (I := 𝓡 2) p
  set f := F ∘ (extChartAt (𝓡 2) p).symm
  have hf : ContDiffOn ℝ ∞ f U := contDiffOn_comp_extChartAt_symm hF_smooth p
  have hdg : ∀ a b c : Fin 2,
      partialDeriv2 (fun z => metricInChart p z b c) a y =
        inner ℝ (pDeriv2Vec (pDeriv2Vec f b) a y) (pDeriv2Vec f c y) +
        inner ℝ (pDeriv2Vec f b y) (pDeriv2Vec (pDeriv2Vec f c) a y) := by
    intro a b c
    have hcongr : Set.EqOn (fun z => metricInChart p z b c)
        (fun z => inner ℝ (pDeriv2Vec f b z) (pDeriv2Vec f c z)) U :=
      fun z hz => metricInChart_eq_inner_pDeriv2Vec F hF_smooth hF_isom p hz b c
    rw [partialDeriv2_congr_on hopen hcongr hy a]
    exact partialDeriv2_inner hopen (contDiffOn_pDeriv2Vec hopen hf b)
      (contDiffOn_pDeriv2Vec hopen hf c) hy a
  unfold christoffelInChart
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hdg i j l, hdg j i l, hdg l i j]
  have h1 : pDeriv2Vec (pDeriv2Vec f i) j y = pDeriv2Vec (pDeriv2Vec f j) i y :=
    pDeriv2Vec_comm hopen hf hy j i
  have h2 : pDeriv2Vec (pDeriv2Vec f l) i y = pDeriv2Vec (pDeriv2Vec f i) l y :=
    pDeriv2Vec_comm hopen hf hy i l
  have h3 : pDeriv2Vec (pDeriv2Vec f l) j y = pDeriv2Vec (pDeriv2Vec f j) l y :=
    pDeriv2Vec_comm hopen hf hy j l
  rw [h1, h2, h3, real_inner_comm (pDeriv2Vec f j y) (pDeriv2Vec (pDeriv2Vec f i) l y)]
  ring

private lemma secondFund_eq_neg_inner
    (F N : S2 → E3)
    (hF_smooth : ContMDiff (𝓡 2) 𝓘(ℝ, E3) ∞ F)
    (hN_smooth : ContMDiff (𝓡 2) 𝓘(ℝ, E3) ∞ N)
    (hN_ortho : ∀ (p : S2) (v : TangentSpace (𝓡 2) p),
      inner ℝ (N p) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = 0)
    (p : S2) {y : E2} (hy : y ∈ (extChartAt (𝓡 2) p).target) (i j : Fin 2) :
    inner ℝ (pDeriv2Vec (N ∘ (extChartAt (𝓡 2) p).symm) j y)
      (pDeriv2Vec (F ∘ (extChartAt (𝓡 2) p).symm) i y) =
      -inner ℝ (pDeriv2Vec (pDeriv2Vec (F ∘ (extChartAt (𝓡 2) p).symm) i) j y)
        (N ((extChartAt (𝓡 2) p).symm y)) := by
  set U := (extChartAt (𝓡 2) p).target
  have hopen : IsOpen U := isOpen_extChartAt_target (I := 𝓡 2) p
  set f := F ∘ (extChartAt (𝓡 2) p).symm
  set n := N ∘ (extChartAt (𝓡 2) p).symm
  have hf : ContDiffOn ℝ ∞ f U := contDiffOn_comp_extChartAt_symm hF_smooth p
  have hn : ContDiffOn ℝ ∞ n U := contDiffOn_comp_extChartAt_symm hN_smooth p
  have hzero_on : Set.EqOn (fun z => inner ℝ (n z) (pDeriv2Vec f i z)) (fun _ => (0 : ℝ)) U := by
    intro z hz
    change inner ℝ (N ((extChartAt (𝓡 2) p).symm z)) (fderiv ℝ f z (basisVec2 i)) = 0
    rw [← mfderiv_comp_extChartAt_symm hF_smooth p hz (basisVec2 i)]
    exact hN_ortho _ _
  have hderiv0 : partialDeriv2 (fun z => inner ℝ (n z) (pDeriv2Vec f i z)) j y = 0 := by
    rw [partialDeriv2_congr_on hopen hzero_on hy j]
    simp [partialDeriv2]
  rw [partialDeriv2_inner hopen hn (contDiffOn_pDeriv2Vec hopen hf i) hy j] at hderiv0
  have hcomm : inner ℝ (n y) (pDeriv2Vec (pDeriv2Vec f i) j y) =
      inner ℝ (pDeriv2Vec (pDeriv2Vec f i) j y) (N ((extChartAt (𝓡 2) p).symm y)) :=
    real_inner_comm (pDeriv2Vec (pDeriv2Vec f i) j y) (n y)
  linarith

private lemma secondFund_symm
    (F N : S2 → E3)
    (hF_smooth : ContMDiff (𝓡 2) 𝓘(ℝ, E3) ∞ F)
    (hN_smooth : ContMDiff (𝓡 2) 𝓘(ℝ, E3) ∞ N)
    (hN_ortho : ∀ (p : S2) (v : TangentSpace (𝓡 2) p),
      inner ℝ (N p) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = 0)
    (p : S2) {y : E2} (hy : y ∈ (extChartAt (𝓡 2) p).target) (i j : Fin 2) :
    inner ℝ (pDeriv2Vec (N ∘ (extChartAt (𝓡 2) p).symm) j y)
      (pDeriv2Vec (F ∘ (extChartAt (𝓡 2) p).symm) i y) =
      inner ℝ (pDeriv2Vec (N ∘ (extChartAt (𝓡 2) p).symm) i y)
        (pDeriv2Vec (F ∘ (extChartAt (𝓡 2) p).symm) j y) := by
  rw [secondFund_eq_neg_inner F N hF_smooth hN_smooth hN_ortho p hy i j,
    secondFund_eq_neg_inner F N hF_smooth hN_smooth hN_ortho p hy j i,
    pDeriv2Vec_comm (isOpen_extChartAt_target (I := 𝓡 2) p)
      (contDiffOn_comp_extChartAt_symm hF_smooth p) hy j i]

private lemma endomInChart_eq_invMetric_mul_secondFund
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    (F N : S2 → E3) (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    (hF_smooth : ContMDiff (𝓡 2) 𝓘(ℝ, E3) ∞ F)
    (hF_isom : ∀ (p : S2) (u v : TangentSpace (𝓡 2) p),
      inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = inner ℝ u v)
    (hN_smooth : ContMDiff (𝓡 2) 𝓘(ℝ, E3) ∞ N)
    (hWein : ∀ (p : S2) (v : TangentSpace (𝓡 2) p),
      mfderiv (𝓡 2) 𝓘(ℝ, E3) N p v = mfderiv (𝓡 2) 𝓘(ℝ, E3) F p (B p v))
    (p : S2) {y : E2} (hy : y ∈ (extChartAt (𝓡 2) p).target) (k j : Fin 2) :
    endomInChart B p y k j =
      ∑ l : Fin 2, invMetricInChart p y k l *
        inner ℝ (pDeriv2Vec (N ∘ (extChartAt (𝓡 2) p).symm) j y)
          (pDeriv2Vec (F ∘ (extChartAt (𝓡 2) p).symm) l y) := by
  have hwein := endomInChart_weingarten F N B hF_smooth hN_smooth hWein p hy j
  have hinner : ∀ l : Fin 2,
      inner ℝ (pDeriv2Vec (N ∘ (extChartAt (𝓡 2) p).symm) j y)
        (pDeriv2Vec (F ∘ (extChartAt (𝓡 2) p).symm) l y) =
      ∑ r : Fin 2, metricInChart p y l r * endomInChart B p y r j := by
    intro l
    rw [hwein, sum_inner]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [inner_smul_left, conj_trivial,
      ← metricInChart_eq_inner_pDeriv2Vec F hF_smooth hF_isom p hy r l]
    have hsymm : metricInChart p y r l = metricInChart p y l r := by
      simp only [metricInChart, Matrix.of_apply]
      exact real_inner_comm _ _
    rw [hsymm, mul_comm]
  simp_rw [hinner]
  calc endomInChart B p y k j
      = ∑ r : Fin 2, (if k = r then (1 : ℝ) else 0) * endomInChart B p y r j := by simp
    _ = ∑ r : Fin 2, (∑ l : Fin 2, invMetricInChart p y k l * metricInChart p y l r) *
          endomInChart B p y r j := by
          refine Finset.sum_congr rfl fun r _ => ?_
          have h1 := congr_fun (congr_fun (invMetricInChart_mul_metricInChart p hy) k) r
          simp only [Matrix.mul_apply, Matrix.one_apply] at h1
          rw [h1]
    _ = ∑ l : Fin 2, invMetricInChart p y k l *
          ∑ r : Fin 2, metricInChart p y l r * endomInChart B p y r j := by
          trans ∑ r : Fin 2, ∑ l : Fin 2,
            invMetricInChart p y k l * (metricInChart p y l r * endomInChart B p y r j)
          · refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun l _ => by ring
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => by rw [Finset.mul_sum]

private lemma contDiffOn_endomInChart
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    (F N : S2 → E3) (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    (hF_smooth : ContMDiff (𝓡 2) 𝓘(ℝ, E3) ∞ F)
    (hF_isom : ∀ (p : S2) (u v : TangentSpace (𝓡 2) p),
      inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = inner ℝ u v)
    (hN_smooth : ContMDiff (𝓡 2) 𝓘(ℝ, E3) ∞ N)
    (hWein : ∀ (p : S2) (v : TangentSpace (𝓡 2) p),
      mfderiv (𝓡 2) 𝓘(ℝ, E3) N p v = mfderiv (𝓡 2) 𝓘(ℝ, E3) F p (B p v))
    (p : S2) (k j : Fin 2) :
    ContDiffOn ℝ ∞ (fun y => endomInChart B p y k j) (extChartAt (𝓡 2) p).target := by
  have hopen : IsOpen (extChartAt (𝓡 2) p).target := isOpen_extChartAt_target (I := 𝓡 2) p
  have hf := contDiffOn_comp_extChartAt_symm hF_smooth p
  have hn := contDiffOn_comp_extChartAt_symm hN_smooth p
  have hginv := contDiffOn_invMetricInChart F hF_smooth hF_isom p
  have h1 : ContDiffOn ℝ ∞ (fun y =>
      ∑ l : Fin 2, invMetricInChart p y k l *
        inner ℝ (pDeriv2Vec (N ∘ (extChartAt (𝓡 2) p).symm) j y)
          (pDeriv2Vec (F ∘ (extChartAt (𝓡 2) p).symm) l y))
      (extChartAt (𝓡 2) p).target := by
    refine ContDiffOn.sum fun l _ => ?_
    exact (hginv k l).mul ((contDiffOn_pDeriv2Vec hopen hn j).inner ℝ
      (contDiffOn_pDeriv2Vec hopen hf l))
  exact h1.congr fun y hy =>
    endomInChart_eq_invMetric_mul_secondFund F N B hF_smooth hF_isom hN_smooth hWein p hy k j

private lemma gauss_formula
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    (F N : S2 → E3)
    (hF_smooth : ContMDiff (𝓡 2) 𝓘(ℝ, E3) ∞ F)
    (hF_isom : ∀ (p : S2) (u v : TangentSpace (𝓡 2) p),
      inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = inner ℝ u v)
    (hN_smooth : ContMDiff (𝓡 2) 𝓘(ℝ, E3) ∞ N)
    (hN_norm : ∀ p : S2, ‖N p‖ = 1)
    (hN_ortho : ∀ (p : S2) (v : TangentSpace (𝓡 2) p),
      inner ℝ (N p) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = 0)
    (p : S2) {y : E2} (hy : y ∈ (extChartAt (𝓡 2) p).target) (i j : Fin 2) :
    pDeriv2Vec (pDeriv2Vec (F ∘ (extChartAt (𝓡 2) p).symm) j) i y =
      (∑ k : Fin 2, christoffelInChart p k i j y •
        pDeriv2Vec (F ∘ (extChartAt (𝓡 2) p).symm) k y) -
      inner ℝ (pDeriv2Vec (N ∘ (extChartAt (𝓡 2) p).symm) i y)
        (pDeriv2Vec (F ∘ (extChartAt (𝓡 2) p).symm) j y) •
        (N ((extChartAt (𝓡 2) p).symm y)) := by
  set e := extChartAt (𝓡 2) p
  set f := F ∘ e.symm
  set n := N ∘ e.symm
  let fvec : Fin 2 → E3 := fun k => pDeriv2Vec f k y
  have hg_eq : ∀ a b : Fin 2, metricInChart p y a b = inner ℝ (fvec a) (fvec b) :=
    fun a b => metricInChart_eq_inner_pDeriv2Vec F hF_smooth hF_isom p hy a b
  have hdet : 0 < metricInChart p y 0 0 * metricInChart p y 1 1 -
      metricInChart p y 0 1 * metricInChart p y 1 0 := by
    have := metricInChart_posDef p hy
    rwa [Matrix.det_fin_two] at this
  have hinv := metricInChart_mul_invMetricInChart p hy
  have hnf : ∀ k : Fin 2, inner ℝ (n y) (fvec k) = 0 := by
    intro k
    change inner ℝ (N (e.symm y)) (fderiv ℝ f y (basisVec2 k)) = 0
    rw [← mfderiv_comp_extChartAt_symm hF_smooth p hy (basisVec2 k)]
    exact hN_ortho _ _
  have hdecomp := decomp_E3_basis fvec (n y) (metricInChart p y) (invMetricInChart p y)
    hg_eq hinv hdet (hN_norm (e.symm y)) hnf (pDeriv2Vec (pDeriv2Vec f j) i y)
  have hchr : ∀ k : Fin 2,
      (∑ l : Fin 2, invMetricInChart p y k l * inner ℝ (pDeriv2Vec (pDeriv2Vec f j) i y) (fvec l)) =
      christoffelInChart p k i j y :=
    fun k => (christoffelInChart_eq_inner F hF_smooth hF_isom p hy k i j).symm
  have hnorm_comp : inner ℝ (pDeriv2Vec (pDeriv2Vec f j) i y) (n y) =
      -inner ℝ (pDeriv2Vec n i y) (pDeriv2Vec f j y) := by
    have h1 := secondFund_eq_neg_inner F N hF_smooth hN_smooth hN_ortho p hy j i
    dsimp only [n, f, e, Function.comp_apply] at h1 ⊢
    linarith
  rw [hdecomp]
  simp_rw [hchr, hnorm_comp]
  rw [neg_smul, sub_eq_add_neg]
  rfl

private lemma codazzi_eq_zero
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    (F N : S2 → E3) (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    (hF_smooth : ContMDiff (𝓡 2) 𝓘(ℝ, E3) ∞ F)
    (hF_isom : ∀ (p : S2) (u v : TangentSpace (𝓡 2) p),
      inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = inner ℝ u v)
    (hN_smooth : ContMDiff (𝓡 2) 𝓘(ℝ, E3) ∞ N)
    (hN_norm : ∀ p : S2, ‖N p‖ = 1)
    (hN_ortho : ∀ (p : S2) (v : TangentSpace (𝓡 2) p),
      inner ℝ (N p) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = 0)
    (hWein : ∀ (p : S2) (v : TangentSpace (𝓡 2) p),
      mfderiv (𝓡 2) 𝓘(ℝ, E3) N p v = mfderiv (𝓡 2) 𝓘(ℝ, E3) F p (B p v))
    (p : S2) (k i j : Fin 2) :
    codazziInChart B p k i j (extChartAt (𝓡 2) p p) = 0 := by
  set e := extChartAt (𝓡 2) p
  set U := e.target
  have hopen : IsOpen U := isOpen_extChartAt_target (I := 𝓡 2) p
  set y := e p
  have hy : y ∈ U := e.map_source (mem_extChartAt_source p)
  set f := F ∘ e.symm
  set n := N ∘ e.symm
  have hf : ContDiffOn ℝ ∞ f U := contDiffOn_comp_extChartAt_symm hF_smooth p
  have hn : ContDiffOn ℝ ∞ n U := contDiffOn_comp_extChartAt_symm hN_smooth p
  have hB_cd : ∀ a b : Fin 2, ContDiffOn ℝ ∞ (fun z => endomInChart B p z a b) U :=
    fun a b => contDiffOn_endomInChart F N B hF_smooth hF_isom hN_smooth hWein p a b
  have hderiv_n : ∀ a b : Fin 2,
      pDeriv2Vec (pDeriv2Vec n b) a y =
        (∑ m : Fin 2,
          (partialDeriv2 (fun z => endomInChart B p z m b) a y +
            ∑ l : Fin 2, christoffelInChart p m a l y * endomInChart B p y l b) •
            pDeriv2Vec f m y) +
        (-(∑ l : Fin 2, endomInChart B p y l b *
            inner ℝ (pDeriv2Vec n a y) (pDeriv2Vec f l y))) • n y := by
    intro a b
    have hcongr : Set.EqOn (pDeriv2Vec n b)
        (fun z => endomInChart B p z 0 b • pDeriv2Vec f 0 z +
          endomInChart B p z 1 b • pDeriv2Vec f 1 z) U := by
      intro z hz
      rw [endomInChart_weingarten F N B hF_smooth hN_smooth hWein p hz b, Fin.sum_univ_two]
    rw [pDeriv2Vec_congr_on hopen hcongr hy a]
    have ht0 : ContDiffOn ℝ ∞ (fun z => endomInChart B p z 0 b • pDeriv2Vec f 0 z) U :=
      (hB_cd 0 b).smul (contDiffOn_pDeriv2Vec hopen hf 0)
    have ht1 : ContDiffOn ℝ ∞ (fun z => endomInChart B p z 1 b • pDeriv2Vec f 1 z) U :=
      (hB_cd 1 b).smul (contDiffOn_pDeriv2Vec hopen hf 1)
    rw [pDeriv2Vec_add hopen ht0 ht1 hy a,
      pDeriv2Vec_smul hopen (hB_cd 0 b) (contDiffOn_pDeriv2Vec hopen hf 0) hy a,
      pDeriv2Vec_smul hopen (hB_cd 1 b) (contDiffOn_pDeriv2Vec hopen hf 1) hy a,
      gauss_formula F N hF_smooth hF_isom hN_smooth hN_norm hN_ortho p hy a 0,
      gauss_formula F N hF_smooth hF_isom hN_smooth hN_norm hN_ortho p hy a 1]
    dsimp only [f, n, e, Function.comp_apply]
    simp only [Fin.sum_univ_two, smul_add, smul_smul, add_smul, neg_smul, sub_eq_add_neg]
    module
  have hcomm : pDeriv2Vec (pDeriv2Vec n j) i y = pDeriv2Vec (pDeriv2Vec n i) j y :=
    pDeriv2Vec_comm hopen hn hy i j
  rw [hderiv_n i j, hderiv_n j i] at hcomm
  let fvec : Fin 2 → E3 := fun m => pDeriv2Vec f m y
  have hg_eq : ∀ a b : Fin 2, metricInChart p y a b = inner ℝ (fvec a) (fvec b) :=
    fun a b => metricInChart_eq_inner_pDeriv2Vec F hF_smooth hF_isom p hy a b
  have hinv := invMetricInChart_mul_metricInChart p hy
  have hnf : ∀ m : Fin 2, inner ℝ (n y) (fvec m) = 0 := by
    intro m
    change inner ℝ (N (e.symm y)) (fderiv ℝ f y (basisVec2 m)) = 0
    rw [← mfderiv_comp_extChartAt_symm hF_smooth p hy (basisVec2 m)]
    exact hN_ortho _ _
  have hcoeff := unique_E3_basis_coeff fvec (n y) (metricInChart p y) (invMetricInChart p y)
    hg_eq hinv hnf _ _ _ _ hcomm k
  have hchr_symm : ∀ l : Fin 2, christoffelInChart p l i j y = christoffelInChart p l j i y := by
    intro l
    rw [christoffelInChart_eq_inner F hF_smooth hF_isom p hy l i j,
      christoffelInChart_eq_inner F hF_smooth hF_isom p hy l j i]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [pDeriv2Vec_comm hopen hf hy i j]
  unfold codazziInChart covDerivEndomInChart
  have hsub_eq :
      (∑ l : Fin 2, christoffelInChart p l i j y * endomInChart B p y k l) =
      (∑ l : Fin 2, christoffelInChart p l j i y * endomInChart B p y k l) := by
    refine Finset.sum_congr rfl fun l _ => by rw [hchr_symm l]
  linarith

private lemma gauss_eq_det
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    (F N : S2 → E3) (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    (hF_smooth : ContMDiff (𝓡 2) 𝓘(ℝ, E3) ∞ F)
    (hF_isom : ∀ (p : S2) (u v : TangentSpace (𝓡 2) p),
      inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = inner ℝ u v)
    (hN_smooth : ContMDiff (𝓡 2) 𝓘(ℝ, E3) ∞ N)
    (hN_norm : ∀ p : S2, ‖N p‖ = 1)
    (hN_ortho : ∀ (p : S2) (v : TangentSpace (𝓡 2) p),
      inner ℝ (N p) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = 0)
    (hWein : ∀ (p : S2) (v : TangentSpace (𝓡 2) p),
      mfderiv (𝓡 2) 𝓘(ℝ, E3) N p v = mfderiv (𝓡 2) 𝓘(ℝ, E3) F p (B p v))
    (p : S2) :
    (endomInChart B p (extChartAt (𝓡 2) p p)).det = gaussCurvature p := by
  set e := extChartAt (𝓡 2) p
  set U := e.target
  have hopen : IsOpen U := isOpen_extChartAt_target (I := 𝓡 2) p
  set y := e p
  have hy : y ∈ U := e.map_source (mem_extChartAt_source p)
  set f := F ∘ e.symm
  set n := N ∘ e.symm
  have hf : ContDiffOn ℝ ∞ f U := contDiffOn_comp_extChartAt_symm hF_smooth p
  have hn : ContDiffOn ℝ ∞ n U := contDiffOn_comp_extChartAt_symm hN_smooth p
  have hchr_cd : ∀ a b c : Fin 2, ContDiffOn ℝ ∞ (christoffelInChart p a b c) U :=
    fun a b c => contDiffOn_christoffelInChart F hF_smooth hF_isom p a b c
  let hfun : Fin 2 → Fin 2 → E2 → ℝ := fun a b z =>
    inner ℝ (pDeriv2Vec n a z) (pDeriv2Vec f b z)
  have hh_cd : ∀ a b : Fin 2, ContDiffOn ℝ ∞ (hfun a b) U := fun a b =>
    (contDiffOn_pDeriv2Vec hopen hn a).inner ℝ (contDiffOn_pDeriv2Vec hopen hf b)
  have hderiv3 : ∀ i j k : Fin 2,
      pDeriv2Vec (pDeriv2Vec (pDeriv2Vec f k) j) i y =
        (∑ l : Fin 2,
          (partialDeriv2 (christoffelInChart p l j k) i y +
            (∑ m : Fin 2, christoffelInChart p l i m y * christoffelInChart p m j k y) -
            hfun j k y * endomInChart B p y l i) • pDeriv2Vec f l y) +
        (-(partialDeriv2 (hfun j k) i y +
            ∑ m : Fin 2, christoffelInChart p m j k y * hfun i m y)) • n y := by
    intro i j k
    have hcongr : Set.EqOn (pDeriv2Vec (pDeriv2Vec f k) j)
        (fun z => (christoffelInChart p 0 j k z • pDeriv2Vec f 0 z +
          christoffelInChart p 1 j k z • pDeriv2Vec f 1 z) - hfun j k z • n z) U := by
      intro z hz
      rw [gauss_formula F N hF_smooth hF_isom hN_smooth hN_norm hN_ortho p hz j k,
        Fin.sum_univ_two]
      rfl
    rw [pDeriv2Vec_congr_on hopen hcongr hy i]
    have ht0 : ContDiffOn ℝ ∞ (fun z => christoffelInChart p 0 j k z • pDeriv2Vec f 0 z) U :=
      (hchr_cd 0 j k).smul (contDiffOn_pDeriv2Vec hopen hf 0)
    have ht1 : ContDiffOn ℝ ∞ (fun z => christoffelInChart p 1 j k z • pDeriv2Vec f 1 z) U :=
      (hchr_cd 1 j k).smul (contDiffOn_pDeriv2Vec hopen hf 1)
    have htn : ContDiffOn ℝ ∞ (fun z => hfun j k z • n z) U := (hh_cd j k).smul hn
    rw [pDeriv2Vec_sub hopen (ht0.add ht1) htn hy i,
      pDeriv2Vec_add hopen ht0 ht1 hy i,
      pDeriv2Vec_smul hopen (hchr_cd 0 j k) (contDiffOn_pDeriv2Vec hopen hf 0) hy i,
      pDeriv2Vec_smul hopen (hchr_cd 1 j k) (contDiffOn_pDeriv2Vec hopen hf 1) hy i,
      pDeriv2Vec_smul hopen (hh_cd j k) hn hy i,
      endomInChart_weingarten F N B hF_smooth hN_smooth hWein p hy i,
      gauss_formula F N hF_smooth hF_isom hN_smooth hN_norm hN_ortho p hy i 0,
      gauss_formula F N hF_smooth hF_isom hN_smooth hN_norm hN_ortho p hy i 1]
    dsimp only [f, n, e, hfun, Function.comp_apply]
    simp only [Fin.sum_univ_two, smul_sub, smul_add, smul_smul, add_smul, sub_smul,
      neg_smul, sub_eq_add_neg]
    module
  have hriem : ∀ l i j k : Fin 2,
      partialDeriv2 (christoffelInChart p l j k) i y -
        partialDeriv2 (christoffelInChart p l i k) j y +
        ∑ m : Fin 2, (christoffelInChart p l i m y * christoffelInChart p m j k y -
          christoffelInChart p l j m y * christoffelInChart p m i k y) =
      hfun j k y * endomInChart B p y l i - hfun i k y * endomInChart B p y l j := by
    intro l i j k
    have hcomm : pDeriv2Vec (pDeriv2Vec (pDeriv2Vec f k) j) i y =
        pDeriv2Vec (pDeriv2Vec (pDeriv2Vec f k) i) j y :=
      pDeriv2Vec_comm hopen (contDiffOn_pDeriv2Vec hopen hf k) hy i j
    rw [hderiv3 i j k, hderiv3 j i k] at hcomm
    let fvec : Fin 2 → E3 := fun r => pDeriv2Vec f r y
    have hg_eq : ∀ a b : Fin 2, metricInChart p y a b = inner ℝ (fvec a) (fvec b) :=
      fun a b => metricInChart_eq_inner_pDeriv2Vec F hF_smooth hF_isom p hy a b
    have hinv := invMetricInChart_mul_metricInChart p hy
    have hnf : ∀ r : Fin 2, inner ℝ (n y) (fvec r) = 0 := by
      intro r
      change inner ℝ (N (e.symm y)) (fderiv ℝ f y (basisVec2 r)) = 0
      rw [← mfderiv_comp_extChartAt_symm hF_smooth p hy (basisVec2 r)]
      exact hN_ortho _ _
    have hcoeff := unique_E3_basis_coeff fvec (n y) (metricInChart p y) (invMetricInChart p y)
      hg_eq hinv hnf _ _ _ _ hcomm l
    simp only [Fin.sum_univ_two] at hcoeff ⊢
    linarith
  have hric : ∀ j k : Fin 2,
      ricciInChart p j k y =
        ∑ i : Fin 2, (hfun j k y * endomInChart B p y i i -
          hfun i k y * endomInChart B p y i j) := by
    intro j k
    unfold ricciInChart
    refine Finset.sum_congr rfl fun i _ => hriem i i j k
  have hh_eq_gB : ∀ a b : Fin 2,
      hfun a b y = ∑ r : Fin 2, metricInChart p y b r * endomInChart B p y r a := by
    intro a b
    simp only [hfun]
    rw [endomInChart_weingarten F N B hF_smooth hN_smooth hWein p hy a, sum_inner]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [inner_smul_left, conj_trivial,
      ← metricInChart_eq_inner_pDeriv2Vec F hF_smooth hF_isom p hy r b]
    have hsymm : metricInChart p y r b = metricInChart p y b r := by
      simp only [metricInChart, Matrix.of_apply]
      exact real_inner_comm _ _
    rw [hsymm, mul_comm]
  have hinv_g : ∀ a r : Fin 2,
      ∑ k : Fin 2, invMetricInChart p y a k * metricInChart p y k r = if a = r then 1 else 0 := by
    intro a r
    have h1 := congr_fun (congr_fun (invMetricInChart_mul_metricInChart p hy) a) r
    simpa [Matrix.mul_apply, Matrix.one_apply] using h1
  have hsum1 : ∑ j : Fin 2, ∑ k : Fin 2, invMetricInChart p y j k * hfun j k y =
      ∑ r : Fin 2, endomInChart B p y r r := by
    simp_rw [hh_eq_gB]
    calc ∑ j : Fin 2, ∑ k : Fin 2, invMetricInChart p y j k *
          ∑ r : Fin 2, metricInChart p y k r * endomInChart B p y r j
        = ∑ j : Fin 2, ∑ r : Fin 2,
            (∑ k : Fin 2, invMetricInChart p y j k * metricInChart p y k r) *
            endomInChart B p y r j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            trans ∑ k : Fin 2, ∑ r : Fin 2,
              (invMetricInChart p y j k * metricInChart p y k r) * endomInChart B p y r j
            · refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => by ring
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ => by rw [Finset.sum_mul]
      _ = ∑ j : Fin 2, ∑ r : Fin 2, (if j = r then (1 : ℝ) else 0) * endomInChart B p y r j := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => by rw [hinv_g]
      _ = ∑ r : Fin 2, endomInChart B p y r r := by
            simp [Fin.sum_univ_two]
  have hsum2 : ∀ i : Fin 2,
      ∑ j : Fin 2, ∑ k : Fin 2, invMetricInChart p y j k * (hfun i k y * endomInChart B p y i j) =
      ∑ j : Fin 2, endomInChart B p y j i * endomInChart B p y i j := by
    intro i
    simp_rw [hh_eq_gB i]
    refine Finset.sum_congr rfl fun j _ => ?_
    calc ∑ k : Fin 2, invMetricInChart p y j k *
          ((∑ r : Fin 2, metricInChart p y k r * endomInChart B p y r i) * endomInChart B p y i j)
        = ∑ r : Fin 2, (∑ k : Fin 2, invMetricInChart p y j k * metricInChart p y k r) *
            (endomInChart B p y r i * endomInChart B p y i j) := by
            trans ∑ k : Fin 2, ∑ r : Fin 2,
              (invMetricInChart p y j k * metricInChart p y k r) *
              (endomInChart B p y r i * endomInChart B p y i j)
            · refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => by ring
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ => by rw [Finset.sum_mul]
      _ = ∑ r : Fin 2, (if j = r then (1 : ℝ) else 0) *
            (endomInChart B p y r i * endomInChart B p y i j) := by
            refine Finset.sum_congr rfl fun r _ => by rw [hinv_g]
      _ = endomInChart B p y j i * endomInChart B p y i j := by simp
  unfold gaussCurvature
  change (endomInChart B p y).det =
    (1 / 2 : ℝ) * ∑ j : Fin 2, ∑ k : Fin 2, invMetricInChart p y j k * ricciInChart p j k y
  simp_rw [hric]
  have hsplit :
      (∑ j : Fin 2, ∑ k : Fin 2, invMetricInChart p y j k *
        ∑ i : Fin 2, (hfun j k y * endomInChart B p y i i - hfun i k y * endomInChart B p y i j)) =
      (∑ i : Fin 2, (∑ j : Fin 2, ∑ k : Fin 2, invMetricInChart p y j k * hfun j k y) *
        endomInChart B p y i i) -
      (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
        invMetricInChart p y j k * (hfun i k y * endomInChart B p y i j)) := by
    simp only [Fin.sum_univ_two]
    ring
  rw [hsplit, hsum1]
  simp_rw [hsum2]
  rw [Matrix.det_fin_two]
  simp only [Fin.sum_univ_two]
  ring

private lemma isSelfAdjoint_shapeOp
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    (F N : S2 → E3) (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    (hF_smooth : ContMDiff (𝓡 2) 𝓘(ℝ, E3) ∞ F)
    (hF_isom : ∀ (p : S2) (u v : TangentSpace (𝓡 2) p),
      inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = inner ℝ u v)
    (hN_smooth : ContMDiff (𝓡 2) 𝓘(ℝ, E3) ∞ N)
    (hN_ortho : ∀ (p : S2) (v : TangentSpace (𝓡 2) p),
      inner ℝ (N p) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = 0)
    (hWein : ∀ (p : S2) (v : TangentSpace (𝓡 2) p),
      mfderiv (𝓡 2) 𝓘(ℝ, E3) N p v = mfderiv (𝓡 2) 𝓘(ℝ, E3) F p (B p v)) :
    IsSelfAdjointEndom B := by
  intro p u v
  set e := extChartAt (𝓡 2) p
  set y₀ := e p
  have hy₀ : y₀ ∈ e.target := e.map_source (mem_extChartAt_source p)
  set wu : E2 := mfderiv (𝓡 2) (𝓡 2) e p u
  set wv : E2 := mfderiv (𝓡 2) (𝓡 2) e p v
  have hdecomp : ∀ (z : TangentSpace (𝓡 2) p) (wz : E2),
      wz = mfderiv (𝓡 2) (𝓡 2) e p z →
      (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p z : E3) =
        wz 0 • pDeriv2Vec (F ∘ e.symm) 0 y₀ + wz 1 • pDeriv2Vec (F ∘ e.symm) 1 y₀ ∧
      (mfderiv (𝓡 2) 𝓘(ℝ, E3) N p z : E3) =
        wz 0 • pDeriv2Vec (N ∘ e.symm) 0 y₀ + wz 1 • pDeriv2Vec (N ∘ e.symm) 1 y₀ := by
    intro z wz hwz
    have hwz_eq : wz = wz 0 • basisVec2 0 + wz 1 • basisVec2 1 := by
      ext i; fin_cases i <;> simp [basisVec2]
    constructor
    · have hF2 := mfderiv_at_eq_fderiv_comp_symm hF_smooth p z
      rw [← hwz] at hF2
      conv_lhs => rw [hF2, hwz_eq]
      rw [map_add, map_smul, map_smul]; rfl
    · have hN2 := mfderiv_at_eq_fderiv_comp_symm hN_smooth p z
      rw [← hwz] at hN2
      conv_lhs => rw [hN2, hwz_eq]
      rw [map_add, map_smul, map_smul]; rfl
  obtain ⟨hFu, hNu⟩ := hdecomp u wu rfl
  obtain ⟨hFv, hNv⟩ := hdecomp v wv rfl
  have hlhs : inner ℝ (B p u) v = inner ℝ
      (wu 0 • pDeriv2Vec (N ∘ e.symm) 0 y₀ + wu 1 • pDeriv2Vec (N ∘ e.symm) 1 y₀)
      (wv 0 • pDeriv2Vec (F ∘ e.symm) 0 y₀ + wv 1 • pDeriv2Vec (F ∘ e.symm) 1 y₀) := by
    rw [← hF_isom p (B p u) v]
    change inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p (B p u) : E3)
        (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v : E3) = _
    rw [← hWein p u, hNu, hFv]
    rfl
  have hrhs : inner ℝ u (B p v) = inner ℝ
      (wv 0 • pDeriv2Vec (N ∘ e.symm) 0 y₀ + wv 1 • pDeriv2Vec (N ∘ e.symm) 1 y₀)
      (wu 0 • pDeriv2Vec (F ∘ e.symm) 0 y₀ + wu 1 • pDeriv2Vec (F ∘ e.symm) 1 y₀) := by
    rw [← hF_isom p u (B p v)]
    change inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p u : E3)
        (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p (B p v) : E3) = _
    rw [real_inner_comm, ← hWein p v, hNv, hFu]
    rfl
  rw [hlhs, hrhs]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial]
  have hs01 := secondFund_symm F N hF_smooth hN_smooth hN_ortho p hy₀ 0 1
  dsimp only [e] at hs01 ⊢
  rw [hs01]
  ring

private lemma isPosSemidef_shapeOp
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    (K : Set E3) (F N : S2 → E3) (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    (hK_closed : IsClosed K)
    (hF_smooth : ContMDiff (𝓡 2) 𝓘(ℝ, E3) ∞ F)
    (hF_range : Set.range F = frontier K)
    (hF_isom : ∀ (p : S2) (u v : TangentSpace (𝓡 2) p),
      inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = inner ℝ u v)
    (hN_smooth : ContMDiff (𝓡 2) 𝓘(ℝ, E3) ∞ N)
    (hN_ortho : ∀ (p : S2) (v : TangentSpace (𝓡 2) p),
      inner ℝ (N p) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = 0)
    (hN_out : ∀ (p : S2), ∀ x ∈ K, inner ℝ (x - F p) (N p) ≤ 0)
    (hWein : ∀ (p : S2) (v : TangentSpace (𝓡 2) p),
      mfderiv (𝓡 2) 𝓘(ℝ, E3) N p v = mfderiv (𝓡 2) 𝓘(ℝ, E3) F p (B p v)) :
    IsPosSemidefEndom B := by
  intro p v
  set e := extChartAt (𝓡 2) p
  set U := e.target
  have hopen : IsOpen U := isOpen_extChartAt_target (I := 𝓡 2) p
  set y₀ := e p
  have hy₀ : y₀ ∈ U := e.map_source (mem_extChartAt_source p)
  have hsymm : e.symm y₀ = p := e.left_inv (mem_extChartAt_source p)
  set f : E2 → E3 := F ∘ e.symm
  have hf_cd : ContDiffOn ℝ ∞ f U := contDiffOn_comp_extChartAt_symm hF_smooth p
  set w : E2 := mfderiv (𝓡 2) (𝓡 2) e p v
  set γ : ℝ → E2 := fun t => y₀ + t • w
  have hγ_cd : ContDiff ℝ ∞ γ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hγ0 : γ 0 = y₀ := by simp [γ]
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ w t := fun t => by
    have h1 := ((hasDerivAt_id t).smul_const w).const_add y₀
    simpa [γ] using h1
  set φ : ℝ → ℝ := fun t => inner ℝ (N p) (f (γ t) - F p)
  have hφ_cd : ContDiffAt ℝ 2 φ 0 := by
    have hf_at : ContDiffAt ℝ ∞ f (γ 0) := by
      rw [hγ0]; exact hf_cd.contDiffAt (hopen.mem_nhds hy₀)
    have hcomp : ContDiffAt ℝ ∞ (fun t => f (γ t)) 0 := hf_at.comp 0 hγ_cd.contDiffAt
    have h1 : ContDiffAt ℝ ∞ φ 0 := contDiffAt_const.inner ℝ (hcomp.sub contDiffAt_const)
    exact h1.of_le two_le_infty
  have hφ_max : IsLocalMax φ 0 := by
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ U :=
      (hγ_cd.continuous.continuousAt).eventually (by rw [hγ0]; exact hopen.mem_nhds hy₀)
    filter_upwards [hev] with t ht
    have hfy_K : f (γ t) ∈ K := by
      have hfr : f (γ t) ∈ frontier K := by rw [← hF_range]; exact ⟨e.symm (γ t), rfl⟩
      exact hK_closed.frontier_subset hfr
    have hφ0 : φ 0 = 0 := by
      simp [φ, f, hγ0, hsymm]
    rw [hφ0, show φ t = inner ℝ (f (γ t) - F p) (N p) from real_inner_comm (f (γ t) - F p) (N p)]
    exact hN_out p (f (γ t)) hfy_K
  have hdd_nonpos : deriv (deriv φ) 0 ≤ 0 := deriv_deriv_nonpos_of_isLocalMax hφ_cd hφ_max
  have hderiv_ev : deriv φ =ᶠ[𝓝 (0 : ℝ)] (fun t => inner ℝ (N p) (fderiv ℝ f (γ t) w)) := by
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ U :=
      (hγ_cd.continuous.continuousAt).eventually (by rw [hγ0]; exact hopen.mem_nhds hy₀)
    filter_upwards [hev] with t ht
    have hf_diff : DifferentiableAt ℝ f (γ t) :=
      (hf_cd.contDiffAt (hopen.mem_nhds ht)).differentiableAt (by simp)
    have h1 : HasDerivAt (fun s => f (γ s) - F p) (fderiv ℝ f (γ t) w) t :=
      (hf_diff.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)).sub_const (F p)
    have h2 : HasDerivAt φ (inner ℝ (N p) (fderiv ℝ f (γ t) w)) t :=
      (innerSL ℝ (N p)).hasFDerivAt.comp_hasDerivAt t h1
    exact h2.deriv
  have hdd_eq : deriv (deriv φ) 0 = inner ℝ (N p) (fderiv ℝ (fderiv ℝ f) y₀ w w) := by
    rw [hderiv_ev.deriv_eq]
    have hfd_cd : ContDiffOn ℝ ∞ (fun z => fderiv ℝ f z w) U :=
      (hf_cd.fderiv_of_isOpen hopen (by simp)).clm_apply contDiffOn_const
    have hfd_diff : DifferentiableAt ℝ (fun z => fderiv ℝ f z w) (γ 0) := by
      rw [hγ0]; exact (hfd_cd.contDiffAt (hopen.mem_nhds hy₀)).differentiableAt (by simp)
    have h0 := hfd_diff.hasFDerivAt.comp_hasDerivAt 0 (hγ_deriv 0)
    have h2 : HasDerivAt (fun t => inner ℝ (N p) (fderiv ℝ f (γ t) w))
        (inner ℝ (N p) (fderiv ℝ (fun z => fderiv ℝ f z w) (γ 0) w)) 0 :=
      (innerSL ℝ (N p)).hasFDerivAt.comp_hasDerivAt 0 h0
    rw [h2.deriv, hγ0, fderiv_apply_eq_snd_fderiv hopen hf_cd hy₀ w w]
  have hw_eq : w = w 0 • basisVec2 0 + w 1 • basisVec2 1 := by
    ext i; fin_cases i <;> simp [basisVec2]
  have hbilin : fderiv ℝ (fderiv ℝ f) y₀ w w =
      ∑ i : Fin 2, ∑ j : Fin 2, (w i * w j) • pDeriv2Vec (pDeriv2Vec f j) i y₀ := by
    conv_lhs => rw [hw_eq]
    simp only [map_add, map_smul, FunLike.coe_add, FunLike.coe_smul,
      Pi.add_apply, Pi.smul_apply, smul_add, smul_smul, Fin.sum_univ_two]
    have hterm : ∀ i j : Fin 2,
        fderiv ℝ (fderiv ℝ f) y₀ (basisVec2 i) (basisVec2 j) =
        pDeriv2Vec (pDeriv2Vec f j) i y₀ := fun i j =>
      (fderiv_apply_eq_snd_fderiv hopen hf_cd hy₀ (basisVec2 j) (basisVec2 i)).symm
    simp_rw [hterm]
    module
  have hBvv : inner ℝ (B p v) v =
      ∑ i : Fin 2, ∑ j : Fin 2, w i * w j *
        inner ℝ (pDeriv2Vec (N ∘ e.symm) i y₀) (pDeriv2Vec f j y₀) := by
    have hFv : (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v : E3) =
        w 0 • pDeriv2Vec f 0 y₀ + w 1 • pDeriv2Vec f 1 y₀ := by
      have h2 := mfderiv_at_eq_fderiv_comp_symm hF_smooth p v
      conv_lhs => rw [h2]; change fderiv ℝ f y₀ w; rw [hw_eq]
      rw [map_add, map_smul, map_smul]; rfl
    have hNv : (mfderiv (𝓡 2) 𝓘(ℝ, E3) N p v : E3) =
        w 0 • pDeriv2Vec (N ∘ e.symm) 0 y₀ + w 1 • pDeriv2Vec (N ∘ e.symm) 1 y₀ := by
      have h2 := mfderiv_at_eq_fderiv_comp_symm hN_smooth p v
      conv_lhs => rw [h2]; change fderiv ℝ (N ∘ e.symm) y₀ w; rw [hw_eq]
      rw [map_add, map_smul, map_smul]; rfl
    have hinner : inner ℝ (B p v) v =
        inner ℝ (w 0 • pDeriv2Vec (N ∘ e.symm) 0 y₀ + w 1 • pDeriv2Vec (N ∘ e.symm) 1 y₀)
          (w 0 • pDeriv2Vec f 0 y₀ + w 1 • pDeriv2Vec f 1 y₀) := by
      rw [← hF_isom p (B p v) v]
      change inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p (B p v) : E3)
          (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v : E3) = _
      rw [← hWein p v, hNv, hFv]
      rfl
    rw [hinner]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
      Fin.sum_univ_two]
    ring
  have hneg_eq : inner ℝ (N p) (fderiv ℝ (fderiv ℝ f) y₀ w w) = -inner ℝ (B p v) v := by
    rw [real_inner_comm (fderiv ℝ (fderiv ℝ f) y₀ w w) (N p), hbilin, hBvv]
    simp only [sum_inner, inner_smul_left, conj_trivial]
    have hterm : ∀ i j : Fin 2,
        inner ℝ (pDeriv2Vec (pDeriv2Vec f j) i y₀) (N p) =
        -inner ℝ (pDeriv2Vec (N ∘ e.symm) i y₀) (pDeriv2Vec f j y₀) := by
      intro i j
      have h1 := secondFund_eq_neg_inner F N hF_smooth hN_smooth hN_ortho p hy₀ j i
      rw [hsymm] at h1
      linarith
    simp_rw [hterm]
    simp only [Fin.sum_univ_two]
    ring
  rw [hdd_eq, hneg_eq] at hdd_nonpos
  linarith

private theorem solution_aux : OMA.R_mo_283568_R1.H1 := by
  intro _ _ K F hF
  set N := outwardNormal K F hF
  have hN_smooth : ContMDiff (𝓡 2) 𝓘(ℝ, E3) ∞ N :=
    contMDiff_outwardNormal K F hF
  have hN_norm : ∀ p : S2, ‖N p‖ = 1 :=
    fun p => (outwardNormal_spec K F hF p).1
  have hN_ortho : ∀ (p : S2) (v : TangentSpace (𝓡 2) p),
      inner ℝ (N p) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = 0 :=
    fun p => (outwardNormal_spec K F hF p).2.1
  have hN_out : ∀ (p : S2), ∀ x ∈ K, inner ℝ (x - F p) (N p) ≤ 0 :=
    fun p => (outwardNormal_spec K F hF p).2.2.1
  set B := shapeOpOf F N
  rcases hF with ⟨hK_comp, _hK_conv, _hK_int, hF_smooth, _hF_inj, hF_range, hF_isom⟩
  have hWein : ∀ (p : S2) (v : TangentSpace (𝓡 2) p),
      mfderiv (𝓡 2) 𝓘(ℝ, E3) N p v =
        mfderiv (𝓡 2) 𝓘(ℝ, E3) F p (B p v) :=
    fun p v => (mfderiv_F_shapeOpOf_eq F N hF_isom
      hN_smooth hN_norm hN_ortho p v).symm
  refine ⟨B, ⟨N, ⟨hN_smooth, fun p => ⟨hN_norm p, hN_ortho p, hN_out p⟩⟩, hWein⟩, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p k j
    exact (contDiffOn_endomInChart F N B hF_smooth hF_isom
      hN_smooth hWein p k j).of_le two_le_infty
  · exact isSelfAdjoint_shapeOp F N B hF_smooth hF_isom
      hN_smooth hN_ortho hWein
  · exact isPosSemidef_shapeOp K F N B hK_comp.isClosed
      hF_smooth hF_range hF_isom hN_smooth hN_ortho hN_out hWein
  · intro p
    exact gauss_eq_det F N B hF_smooth hF_isom
      hN_smooth hN_norm hN_ortho hWein p
  · intro p k i j
    exact codazzi_eq_zero F N B hF_smooth hF_isom
      hN_smooth hN_norm hN_ortho hWein p k i j

end OMA.P_mo_283568_R1_H1

theorem OMA.solution : OMA.R_mo_283568_R1.H1 := OMA.P_mo_283568_R1_H1.solution_aux
