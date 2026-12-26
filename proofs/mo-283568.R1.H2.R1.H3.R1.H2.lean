import OMAReductions.R_mo_283568_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
Proof of `OMA.R_mo_283568_R1_H2_R1_H3_R1.H2` (Herglotz integral inequality on `S²`).

For any two `C³` convex isometric embeddings `F, F' : (S², g) → ∂K, ∂K'` with outward unit
normals `N, N'` and shape operators `B, B'`, we prove `det(B' - B) = 0` everywhere on `S²`.

Method:
1. Pull both embeddings back to `ℝ²` via the explicit stereographic parametrization
   `stereo : E2 → S2 \ {v₀}`.
2. For any `x₀ ∈ interior K`, the tangential projection `F^top` of `F - x₀` and support function
   `h = ⟨F - x₀, N⟩ > 0` satisfy the Herglotz divergence identity on `ℝ²`:
   `∂₀ (√det(g) W^0) + ∂₁ (√det(g) W^1) = √det(g) (tr(T) - h tr(adj(T) B))`
   for both `T = B` and `T = B'`, where `W = adj(T)(F^top)`.
3. Because `‖∂_i (F ∘ stereo)(y)‖ = O((1 + ‖y‖²)⁻¹)` and `‖W(y)‖ = O(1)`, the cross-product
   bound gives `|√det(g) W^i(y)| ≤ C / (1 + ‖y‖²)`.
4. Integrating over `[-R, R]²` via 1D FTC and Fubini (`intervalIntegral_intervalIntegral_swap`)
   yields boundary integrals bounded by `O(R / (1 + R²)) → 0`.
5. Combining the identity for `(F, F')` and the symmetric identity for `(F', F)` cancels
   `∫ √det(g) (tr B' - tr B)` and forces `∫_{[-R₀, R₀]²} √det(g) h (-det(B' - B)) = 0` for all
   `R₀ > 0`, hence `det(B' - B) = 0` on `S² \ {v₀}` and by continuity on all of `S²`.
-/

namespace OMA.P_mo_283568_R1_H2_R1_H3_R1_H2

open OMA.S_mo_283568 OMA.R_mo_283568_R1 OMA.R_mo_283568_R1_H2_R1 OMA.R_mo_283568_R1_H2_R1_H3_R1
open Bundle MeasureTheory Filter Topology
open scoped Bundle ContDiff Manifold

/-! Section 1: Elementary E3 cross product and linear algebra -/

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

private lemma norm_sq_cross3 (a b : E3) :
    ‖cross3 a b‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 - (inner ℝ a b) ^ 2 := by
  rw [norm_sq_E3_eq, cross3_apply_0, cross3_apply_1, cross3_apply_2,
    norm_sq_E3_eq, norm_sq_E3_eq, inner_E3_eq]
  ring

private lemma norm_cross3_le (a b : E3) : ‖cross3 a b‖ ≤ ‖a‖ * ‖b‖ := by
  have hsq : ‖cross3 a b‖ ^ 2 ≤ (‖a‖ * ‖b‖) ^ 2 := by
    rw [norm_sq_cross3, mul_pow]
    nlinarith [sq_nonneg (inner ℝ a b)]
  nlinarith [norm_nonneg (cross3 a b), mul_nonneg (norm_nonneg a) (norm_nonneg b)]

private lemma cross3_self (a : E3) : cross3 a a = 0 := by
  ext i
  fin_cases i
  · simp [cross3_apply_0]; ring
  · simp [cross3_apply_1]; ring
  · simp [cross3_apply_2]; ring

private lemma cross3_add_left (a b c : E3) : cross3 (a + b) c = cross3 a c + cross3 b c := by
  ext i
  fin_cases i
  · simp [cross3_apply_0]; ring
  · simp [cross3_apply_1]; ring
  · simp [cross3_apply_2]; ring

private lemma cross3_add_right (a b c : E3) : cross3 a (b + c) = cross3 a b + cross3 a c := by
  ext i
  fin_cases i
  · simp [cross3_apply_0]; ring
  · simp [cross3_apply_1]; ring
  · simp [cross3_apply_2]; ring

private lemma cross3_smul_left (r : ℝ) (a b : E3) : cross3 (r • a) b = r • cross3 a b := by
  ext i
  fin_cases i
  · simp [cross3_apply_0]; ring
  · simp [cross3_apply_1]; ring
  · simp [cross3_apply_2]; ring

private lemma cross3_smul_right (r : ℝ) (a b : E3) : cross3 a (r • b) = r • cross3 a b := by
  ext i
  fin_cases i
  · simp [cross3_apply_0]; ring
  · simp [cross3_apply_1]; ring
  · simp [cross3_apply_2]; ring

private lemma ortho_smul_cross3 {a b u : E3}
    (ha : inner ℝ u a = 0) (hb : inner ℝ u b = 0) :
    ‖cross3 a b‖ ^ 2 • u = (inner ℝ u (cross3 a b)) • cross3 a b := by
  rw [inner_E3_eq] at ha hb
  set c := cross3 a b
  have hnorm : ‖‖c‖ ^ 2 • u - (inner ℝ u c) • c‖ ^ 2 = 0 := by
    have h0 : (‖c‖ ^ 2 • u - (inner ℝ u c) • c) 0 = (‖c‖ ^ 2) * u 0 - (inner ℝ u c) * c 0 := by simp
    have h1 : (‖c‖ ^ 2 • u - (inner ℝ u c) • c) 1 = (‖c‖ ^ 2) * u 1 - (inner ℝ u c) * c 1 := by simp
    have h2 : (‖c‖ ^ 2 • u - (inner ℝ u c) • c) 2 = (‖c‖ ^ 2) * u 2 - (inner ℝ u c) * c 2 := by simp
    rw [norm_sq_E3_eq, h0, h1, h2, norm_sq_E3_eq, inner_E3_eq,
      cross3_apply_0, cross3_apply_1, cross3_apply_2]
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

/-! Section 2: Algebraic PSD determinant inequality `det(M' - M) ≤ 0` -/

private lemma det_sub_nonpos_of_symm_psd
    {M M' : Matrix (Fin 2) (Fin 2) ℝ}
    (hMs : M 0 1 = M 1 0) (hM's : M' 0 1 = M' 1 0)
    (hM0 : 0 ≤ M 0 0) (hM1 : 0 ≤ M 1 1)
    (hM'0 : 0 ≤ M' 0 0) (hM'1 : 0 ≤ M' 1 1)
    (hK : 0 ≤ M.det) (hdet : M'.det = M.det) :
    (M' - M).det ≤ 0 := by
  set a := M 0 0
  set b := M 0 1
  set c := M 1 1
  set a' := M' 0 0
  set b' := M' 0 1
  set c' := M' 1 1
  set K := M.det
  have hKeq : a * c - b ^ 2 = K := by
    have := Matrix.det_fin_two M
    rw [← hMs] at this; linarith [sq b]
  have hK'eq : a' * c' - b' ^ 2 = K := by
    have := Matrix.det_fin_two M'
    rw [← hM's, hdet] at this; linarith [sq b']
  have hsub_eq : -(M' - M).det = a' * c + a * c' - 2 * b * b' - 2 * K := by
    have := Matrix.det_fin_two (M' - M)
    simp only [Matrix.sub_apply] at this
    rw [← hMs, ← hM's] at this
    linarith [sq b, sq b', hKeq, hK'eq]
  suffices h : 0 ≤ a' * c + a * c' - 2 * b * b' - 2 * K by linarith
  rcases hM0.eq_or_lt with ha0 | ha_pos
  · have hb0 : b = 0 := by
      have : b ^ 2 ≤ 0 := by rw [← ha0] at hKeq; linarith
      exact sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg b))
    have hK0 : K = 0 := by rw [← ha0, hb0] at hKeq; linarith
    rw [← ha0, hb0, hK0]
    nlinarith
  · rcases hM'0.eq_or_lt with ha'0 | ha'_pos
    · have hb'0 : b' = 0 := by
        have : b' ^ 2 ≤ 0 := by rw [← ha'0] at hK'eq; linarith
        exact sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg b'))
      have hK0 : K = 0 := by rw [← ha'0, hb'0] at hK'eq; linarith
      rw [← ha'0, hb'0, hK0]
      nlinarith
    · have hprod : a * a' * (a' * c + a * c' - 2 * b * b' - 2 * K) =
          K * (a' - a) ^ 2 + (a' * b - a * b') ^ 2 := by
        calc a * a' * (a' * c + a * c' - 2 * b * b' - 2 * K)
            = a' ^ 2 * (a * c - b ^ 2) + a ^ 2 * (a' * c' - b' ^ 2)
              - 2 * a * a' * K + (a' ^ 2 * b ^ 2 - 2 * a * a' * b * b' + a ^ 2 * b' ^ 2) := by ring
          _ = K * (a' - a) ^ 2 + (a' * b - a * b') ^ 2 := by rw [hKeq, hK'eq]; ring
      have hrhs : 0 ≤ K * (a' - a) ^ 2 + (a' * b - a * b') ^ 2 := by positivity
      have haa'_pos : 0 < a * a' := mul_pos ha_pos ha'_pos
      nlinarith

private lemma neg_det_sub_eq_trace_cofactor
    (M M' : Matrix (Fin 2) (Fin 2) ℝ) (hdet : M'.det = M.det) :
    -(M' - M).det = ((M'.trace • (1 : Matrix (Fin 2) (Fin 2) ℝ) - M') * M).trace - 2 * M.det := by
  have h1 := Matrix.det_fin_two (M' - M)
  have h2 := Matrix.det_fin_two M
  have h3 := Matrix.det_fin_two M'
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    ite_true, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, ite_false] at *
  linarith

/-! Section 3: Explicit stereographic parametrization `stereo : E2 → S2` -/

private noncomputable def stereoVal (y : E2) : E3 :=
  let d := 1 + (y 0) ^ 2 + (y 1) ^ 2
  (1 / d) • ((2 * y 0) • basisVec3 0 + (2 * y 1) • basisVec3 1 + ((y 0) ^ 2 + (y 1) ^ 2 - 1) • basisVec3 2)

private lemma stereoVal_mem_sphere (y : E2) : stereoVal y ∈ Metric.sphere (0 : E3) 1 := by
  rw [Metric.mem_sphere, dist_zero_right]
  have hd : 0 < 1 + (y 0) ^ 2 + (y 1) ^ 2 := by positivity
  have hsq : ‖stereoVal y‖ ^ 2 = 1 := by
    rw [norm_sq_E3_eq]
    have h0 : (stereoVal y) 0 = (2 * y 0) / (1 + (y 0) ^ 2 + (y 1) ^ 2) := by
      simp [stereoVal, basisVec3_apply, div_eq_inv_mul]
    have h1 : (stereoVal y) 1 = (2 * y 1) / (1 + (y 0) ^ 2 + (y 1) ^ 2) := by
      simp [stereoVal, basisVec3_apply, div_eq_inv_mul]
    have h2 : (stereoVal y) 2 = ((y 0) ^ 2 + (y 1) ^ 2 - 1) / (1 + (y 0) ^ 2 + (y 1) ^ 2) := by
      simp [stereoVal, basisVec3_apply, div_eq_inv_mul]
    rw [h0, h1, h2]
    field_simp [hd.ne']
    ring
  nlinarith [norm_nonneg (stereoVal y)]

private noncomputable def stereo (y : E2) : S2 :=
  ⟨stereoVal y, stereoVal_mem_sphere y⟩

private lemma fact_finrank_E3 : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp [E3]⟩

private lemma contDiff_stereoVal : ContDiff ℝ ∞ stereoVal := by
  have hy0 : ContDiff ℝ ∞ (fun y : E2 => y 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff
  have hy1 : ContDiff ℝ ∞ (fun y : E2 => y 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff
  have hd : ContDiff ℝ ∞ (fun y : E2 => 1 + (y 0) ^ 2 + (y 1) ^ 2) :=
    (contDiff_const.add (hy0.pow 2)).add (hy1.pow 2)
  have hd_ne : ∀ y : E2, 1 + (y 0) ^ 2 + (y 1) ^ 2 ≠ 0 := fun y => by positivity
  have hinv : ContDiff ℝ ∞ (fun y : E2 => 1 / (1 + (y 0) ^ 2 + (y 1) ^ 2)) :=
    contDiff_const.div hd hd_ne
  unfold stereoVal
  refine hinv.smul ?_
  refine ((((contDiff_const.mul hy0).smul contDiff_const).add
    ((contDiff_const.mul hy1).smul contDiff_const)).add
    ((((hy0.pow 2).add (hy1.pow 2)).sub contDiff_const).smul contDiff_const))

private lemma contMDiff_stereo : ContMDiff 𝓘(ℝ, E2) (𝓡 2) ∞ stereo := by
  letI := fact_finrank_E3
  have h1 : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E3) ∞ stereoVal := contDiff_stereoVal.contMDiff
  exact h1.codRestrict_sphere stereoVal_mem_sphere

private lemma stereoVal_deriv_formula (y : E2) :
    let d := 1 + (y 0) ^ 2 + (y 1) ^ 2
    fderiv ℝ stereoVal y (basisVec2 0) =
      (2 / d ^ 2) • ((1 - (y 0) ^ 2 + (y 1) ^ 2) • basisVec3 0 +
        (-2 * y 0 * y 1) • basisVec3 1 + (2 * y 0) • basisVec3 2) ∧
    fderiv ℝ stereoVal y (basisVec2 1) =
      (2 / d ^ 2) • ((-2 * y 0 * y 1) • basisVec3 0 +
        (1 + (y 0) ^ 2 - (y 1) ^ 2) • basisVec3 1 + (2 * y 1) • basisVec3 2) := by
  have hd_pos : 0 < 1 + (y 0) ^ 2 + (y 1) ^ 2 := by positivity
  have hcoord : ∀ (k : Fin 2) (j : Fin 3),
      (fderiv ℝ stereoVal y (basisVec2 k)) j =
        deriv (fun t : ℝ => (stereoVal (y + t • basisVec2 k)) j) 0 := by
    intro k j
    have hdiff : DifferentiableAt ℝ stereoVal y := contDiff_stereoVal.contDiffAt.differentiableAt (by simp)
    have hγ : HasDerivAt (fun t : ℝ => y + t • basisVec2 k) (basisVec2 k) 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec2 k)).const_add y
      rwa [one_smul] at h
    have hcomp : HasDerivAt (fun t : ℝ => stereoVal (y + t • basisVec2 k))
        (fderiv ℝ stereoVal y (basisVec2 k)) 0 := by
      have hFd : HasFDerivAt stereoVal (fderiv ℝ stereoVal y) (y + (0 : ℝ) • basisVec2 k) := by
        simpa using hdiff.hasFDerivAt
      exact hFd.comp_hasDerivAt 0 hγ
    have hproj : HasDerivAt (fun t : ℝ => (stereoVal (y + t • basisVec2 k)) j)
        ((fderiv ℝ stereoVal y (basisVec2 k)) j) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j).hasFDerivAt.comp_hasDerivAt 0 hcomp
    exact hproj.deriv.symm
  have hcomp_deriv : ∀ (a b c : ℝ → ℝ) (a' b' : ℝ),
      HasDerivAt a a' 0 → HasDerivAt b b' 0 → b 0 ≠ 0 →
      (∀ t, c t = a t / b t) →
      deriv c 0 = (a' * b 0 - a 0 * b') / (b 0) ^ 2 := by
    intro a b c a' b' ha hb hb0 hc
    have h := (ha.div hb hb0).congr_of_eventuallyEq (Filter.Eventually.of_forall hc)
    exact h.deriv
  have h0_eq : ∀ t : ℝ, (y + t • basisVec2 0) 0 = y 0 + t ∧ (y + t • basisVec2 0) 1 = y 1 := by
    intro t; simp [basisVec2]
  have h1_eq : ∀ t : ℝ, (y + t • basisVec2 1) 0 = y 0 ∧ (y + t • basisVec2 1) 1 = y 1 + t := by
    intro t; simp [basisVec2]
  have hd0 : HasDerivAt (fun t : ℝ => 1 + (y 0 + t) ^ 2 + (y 1) ^ 2) (2 * y 0) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).const_add (y 0)).pow 2
    have h2 := (h1.const_add (1 : ℝ)).add_const ((y 1) ^ 2)
    simpa [pow_one] using h2
  have hd1 : HasDerivAt (fun t : ℝ => 1 + (y 0) ^ 2 + (y 1 + t) ^ 2) (2 * y 1) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).const_add (y 1)).pow 2
    have h2 := h1.const_add (1 + (y 0) ^ 2)
    simpa [pow_one] using h2
  constructor
  · ext j
    rw [hcoord 0 j]
    match j with
    | 0 =>
      have hc : ∀ t : ℝ, (stereoVal (y + t • basisVec2 0)) 0 =
          (2 * (y 0 + t)) / (1 + (y 0 + t) ^ 2 + (y 1) ^ 2) := by
        intro t; simp [stereoVal, basisVec3_apply, h0_eq t, div_eq_inv_mul]
      have ha : HasDerivAt (fun t : ℝ => 2 * (y 0 + t)) 2 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add (y 0)).const_mul 2
      rw [hcomp_deriv _ _ _ _ _ ha hd0 (by simpa using hd_pos.ne') hc]
      simp [basisVec3_apply]; field_simp [hd_pos.ne']; ring
    | 1 =>
      have hc : ∀ t : ℝ, (stereoVal (y + t • basisVec2 0)) 1 =
          (2 * y 1) / (1 + (y 0 + t) ^ 2 + (y 1) ^ 2) := by
        intro t; simp [stereoVal, basisVec3_apply, h0_eq t, div_eq_inv_mul]
      have ha : HasDerivAt (fun _ : ℝ => 2 * y 1) 0 0 := hasDerivAt_const 0 _
      rw [hcomp_deriv _ _ _ _ _ ha hd0 (by simpa using hd_pos.ne') hc]
      simp [basisVec3_apply]; field_simp [hd_pos.ne']
    | 2 =>
      have hc : ∀ t : ℝ, (stereoVal (y + t • basisVec2 0)) 2 =
          ((y 0 + t) ^ 2 + (y 1) ^ 2 - 1) / (1 + (y 0 + t) ^ 2 + (y 1) ^ 2) := by
        intro t; simp [stereoVal, basisVec3_apply, h0_eq t, div_eq_inv_mul]
      have ha : HasDerivAt (fun t : ℝ => (y 0 + t) ^ 2 + (y 1) ^ 2 - 1) (2 * y 0) 0 := by
        have h1 := (((hasDerivAt_id (0 : ℝ)).const_add (y 0)).pow 2).add_const ((y 1) ^ 2)
        simpa [pow_one] using h1.sub_const 1
      rw [hcomp_deriv _ _ _ _ _ ha hd0 (by simpa using hd_pos.ne') hc]
      simp [basisVec3_apply]; field_simp [hd_pos.ne']; ring
  · ext j
    rw [hcoord 1 j]
    match j with
    | 0 =>
      have hc : ∀ t : ℝ, (stereoVal (y + t • basisVec2 1)) 0 =
          (2 * y 0) / (1 + (y 0) ^ 2 + (y 1 + t) ^ 2) := by
        intro t; simp [stereoVal, basisVec3_apply, h1_eq t, div_eq_inv_mul]
      have ha : HasDerivAt (fun _ : ℝ => 2 * y 0) 0 0 := hasDerivAt_const 0 _
      rw [hcomp_deriv _ _ _ _ _ ha hd1 (by simpa using hd_pos.ne') hc]
      simp [basisVec3_apply]; field_simp [hd_pos.ne']
    | 1 =>
      have hc : ∀ t : ℝ, (stereoVal (y + t • basisVec2 1)) 1 =
          (2 * (y 1 + t)) / (1 + (y 0) ^ 2 + (y 1 + t) ^ 2) := by
        intro t; simp [stereoVal, basisVec3_apply, h1_eq t, div_eq_inv_mul]
      have ha : HasDerivAt (fun t : ℝ => 2 * (y 1 + t)) 2 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add (y 1)).const_mul 2
      rw [hcomp_deriv _ _ _ _ _ ha hd1 (by simpa using hd_pos.ne') hc]
      simp [basisVec3_apply]; field_simp [hd_pos.ne']; ring
    | 2 =>
      have hc : ∀ t : ℝ, (stereoVal (y + t • basisVec2 1)) 2 =
          ((y 0) ^ 2 + (y 1 + t) ^ 2 - 1) / (1 + (y 0) ^ 2 + (y 1 + t) ^ 2) := by
        intro t; simp [stereoVal, basisVec3_apply, h1_eq t, div_eq_inv_mul]
      have ha : HasDerivAt (fun t : ℝ => (y 0) ^ 2 + (y 1 + t) ^ 2 - 1) (2 * y 1) 0 := by
        have h1 := (((hasDerivAt_id (0 : ℝ)).const_add (y 1)).pow 2).const_add ((y 0) ^ 2)
        simpa [pow_one] using h1.sub_const 1
      rw [hcomp_deriv _ _ _ _ _ ha hd1 (by simpa using hd_pos.ne') hc]
      simp [basisVec3_apply]; field_simp [hd_pos.ne']; ring

private lemma stereoVal_deriv_norms (y : E2) :
    ‖fderiv ℝ stereoVal y (basisVec2 0)‖ = 2 / (1 + (y 0) ^ 2 + (y 1) ^ 2) ∧
    ‖fderiv ℝ stereoVal y (basisVec2 1)‖ = 2 / (1 + (y 0) ^ 2 + (y 1) ^ 2) ∧
    inner ℝ (fderiv ℝ stereoVal y (basisVec2 0)) (fderiv ℝ stereoVal y (basisVec2 1)) = 0 := by
  obtain ⟨h0, h1⟩ := stereoVal_deriv_formula y
  have hd_pos : 0 < 1 + (y 0) ^ 2 + (y 1) ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have hsq : ‖fderiv ℝ stereoVal y (basisVec2 0)‖ ^ 2 = (2 / (1 + (y 0) ^ 2 + (y 1) ^ 2)) ^ 2 := by
      rw [h0, norm_sq_E3_eq]
      simp [basisVec3_apply]; field_simp [hd_pos.ne']; ring
    nlinarith [norm_nonneg (fderiv ℝ stereoVal y (basisVec2 0)), div_pos (by norm_num : (0 : ℝ) < 2) hd_pos]
  · have hsq : ‖fderiv ℝ stereoVal y (basisVec2 1)‖ ^ 2 = (2 / (1 + (y 0) ^ 2 + (y 1) ^ 2)) ^ 2 := by
      rw [h1, norm_sq_E3_eq]
      simp [basisVec3_apply]; field_simp [hd_pos.ne']; ring
    nlinarith [norm_nonneg (fderiv ℝ stereoVal y (basisVec2 1)), div_pos (by norm_num : (0 : ℝ) < 2) hd_pos]
  · rw [h0, h1, inner_E3_eq]
    simp [basisVec3_apply]; field_simp [hd_pos.ne']; ring

private lemma fderiv_stereoVal_injective (y : E2) :
    Function.Injective (fderiv ℝ stereoVal y) := by
  obtain ⟨hn0, hn1, horth⟩ := stereoVal_deriv_norms y
  intro a b hab
  have h0 : fderiv ℝ stereoVal y (a - b) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr hab
  have hdecomp : a - b = (a - b) 0 • basisVec2 0 + (a - b) 1 • basisVec2 1 := by
    ext i; fin_cases i <;> simp [basisVec2]
  rw [hdecomp, map_add, map_smul, map_smul] at h0
  have hnsq := congr_arg (fun w : E3 => ‖w‖ ^ 2) h0
  rw [norm_zero, zero_pow (by norm_num), ← real_inner_self_eq_norm_sq,
    inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_comm (fderiv ℝ stereoVal y (basisVec2 0)) (fderiv ℝ stereoVal y (basisVec2 1)),
    horth, hn0, hn1] at hnsq
  simp only [conj_trivial, mul_zero, add_zero, zero_add] at hnsq
  have hpos : 0 < (2 / (1 + (y 0) ^ 2 + (y 1) ^ 2)) ^ 2 := by positivity
  have hprod0 : ((a - b) 0 ^ 2 + (a - b) 1 ^ 2) * (2 / (1 + (y 0) ^ 2 + (y 1) ^ 2)) ^ 2 = 0 := by
    nlinarith
  have hsum0 : (a - b) 0 ^ 2 + (a - b) 1 ^ 2 = 0 := (mul_eq_zero.mp hprod0).resolve_right hpos.ne'
  have hc0 : (a - b) 0 = 0 := by nlinarith [sq_nonneg ((a - b) 0), sq_nonneg ((a - b) 1)]
  have hc1 : (a - b) 1 = 0 := by nlinarith [sq_nonneg ((a - b) 0), sq_nonneg ((a - b) 1)]
  apply sub_eq_zero.mp
  ext i; fin_cases i <;> assumption

private lemma mfderiv_stereo_injective (y : E2) :
    Function.Injective (mfderiv 𝓘(ℝ, E2) (𝓡 2) stereo y) := by
  letI := fact_finrank_E3
  have hι_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 (Subtype.val : S2 → E3) :=
    contMDiff_coe_sphere (n := 2) (m := (1 : ℕ∞))
  have hd_st : MDifferentiableAt 𝓘(ℝ, E2) (𝓡 2) stereo y :=
    (contMDiff_stereo y).mdifferentiableAt (by simp)
  have hd_val : MDifferentiableAt (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) (stereo y) :=
    (hι_c1 _).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp y hd_val hd_st
  have hmf : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E3) (Subtype.val ∘ stereo) y = fderiv ℝ stereoVal y :=
    mfderiv_eq_fderiv
  rw [hmf] at hcomp
  intro (a : E2) (b : E2) hab
  apply fderiv_stereoVal_injective y
  have h1 := congr_arg (fun T => T a) hcomp
  have h2 := congr_arg (fun T => T b) hcomp
  change fderiv ℝ stereoVal y a = mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) (stereo y)
    (mfderiv 𝓘(ℝ, E2) (𝓡 2) stereo y a) at h1
  change fderiv ℝ stereoVal y b = mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) (stereo y)
    (mfderiv 𝓘(ℝ, E2) (𝓡 2) stereo y b) at h2
  rw [h1, h2, hab]

private lemma stereo_surj_ne_north (p : S2) (hp : (p : E3) ≠ basisVec3 2) :
    ∃ y : E2, stereo y = p := by
  have hpnorm : (p : E3) 0 ^ 2 + (p : E3) 1 ^ 2 + (p : E3) 2 ^ 2 = 1 := by
    have h := norm_sq_E3_eq (p : E3)
    have h1 : ‖(p : E3)‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using p.2
    rw [h1, one_pow] at h
    exact h.symm
  have h1sub : 1 - (p : E3) 2 ≠ 0 := by
    intro h0
    have hz : (p : E3) 2 = 1 := by linarith
    rw [hz] at hpnorm
    have hx : (p : E3) 0 = 0 := by nlinarith [sq_nonneg ((p : E3) 0), sq_nonneg ((p : E3) 1)]
    have hy : (p : E3) 1 = 0 := by nlinarith [sq_nonneg ((p : E3) 0), sq_nonneg ((p : E3) 1)]
    apply hp
    ext i; fin_cases i
    · simp [hx, basisVec3_apply]
    · simp [hy, basisVec3_apply]
    · simp [hz, basisVec3_apply]
  let y : E2 := ((p : E3) 0 / (1 - (p : E3) 2)) • basisVec2 0 +
    ((p : E3) 1 / (1 - (p : E3) 2)) • basisVec2 1
  refine ⟨y, Subtype.ext ?_⟩
  have hy0 : y 0 = (p : E3) 0 / (1 - (p : E3) 2) := by simp [y, basisVec2]
  have hy1 : y 1 = (p : E3) 1 / (1 - (p : E3) 2) := by simp [y, basisVec2]
  have hd : 1 + (y 0) ^ 2 + (y 1) ^ 2 = 2 / (1 - (p : E3) 2) := by
    rw [hy0, hy1]
    field_simp [h1sub]
    nlinarith
  ext i
  match i with
  | 0 =>
    change (stereoVal y) 0 = (p : E3) 0
    simp [stereoVal, basisVec3_apply]; rw [hd, hy0]; field_simp [h1sub]
  | 1 =>
    change (stereoVal y) 1 = (p : E3) 1
    simp [stereoVal, basisVec3_apply]; rw [hd, hy1]; field_simp [h1sub]
  | 2 =>
    change (stereoVal y) 2 = (p : E3) 2
    simp [stereoVal, basisVec3_apply]; rw [hd, hy0, hy1]; field_simp [h1sub]; nlinarith [hpnorm]

private lemma mfderiv_sphereVal_injective (p₀ : S2) :
    Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) p₀) := by
  letI := fact_finrank_E3
  have hι_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 (Subtype.val : S2 → E3) :=
    contMDiff_coe_sphere (n := 2) (m := (1 : ℕ∞))
  by_cases hp : (p₀ : E3) ≠ basisVec3 2
  · obtain ⟨z, rfl⟩ := stereo_surj_ne_north p₀ hp
    letI : FiniteDimensional ℝ (TangentSpace (𝓡 2) (stereo z)) :=
      inferInstanceAs (FiniteDimensional ℝ E2)
    have hd_st : MDifferentiableAt 𝓘(ℝ, E2) (𝓡 2) stereo z :=
      (contMDiff_stereo z).mdifferentiableAt (by simp)
    have hd_val : MDifferentiableAt (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) (stereo z) :=
      (hι_c1 _).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp z hd_val hd_st
    have hmf : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E3) (Subtype.val ∘ stereo) z = fderiv ℝ stereoVal z :=
      mfderiv_eq_fderiv
    rw [hmf] at hcomp
    have hfin : Module.finrank ℝ E2 = Module.finrank ℝ (TangentSpace (𝓡 2) (stereo z)) := rfl
    have hd_st_surj : Function.Surjective (mfderiv 𝓘(ℝ, E2) (𝓡 2) stereo z) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp (mfderiv_stereo_injective z)
    intro u₁ u₂ hu
    obtain ⟨a₁, rfl⟩ := hd_st_surj u₁
    obtain ⟨a₂, rfl⟩ := hd_st_surj u₂
    have heq : fderiv ℝ stereoVal z a₁ = fderiv ℝ stereoVal z a₂ := by
      have h1 := congr_arg (fun T => T a₁) hcomp
      have h2 := congr_arg (fun T => T a₂) hcomp
      change fderiv ℝ stereoVal z a₁ = mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) (stereo z)
        (mfderiv 𝓘(ℝ, E2) (𝓡 2) stereo z a₁) at h1
      change fderiv ℝ stereoVal z a₂ = mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) (stereo z)
        (mfderiv 𝓘(ℝ, E2) (𝓡 2) stereo z a₂) at h2
      rw [h1, h2]; exact hu
    rw [fderiv_stereoVal_injective z heq]
  · push Not at hp
    let stereoNeg : E2 → S2 := fun y => -stereo y
    have hp_eq : p₀ = stereoNeg 0 := by
      apply Subtype.ext
      rw [hp]
      ext i; fin_cases i <;> simp [stereoNeg, stereo, stereoVal, basisVec3_apply]
    rw [hp_eq]
    letI : FiniteDimensional ℝ (TangentSpace (𝓡 2) (stereoNeg 0)) :=
      inferInstanceAs (FiniteDimensional ℝ E2)
    have hd_sn : MDifferentiableAt 𝓘(ℝ, E2) (𝓡 2) stereoNeg 0 :=
      ((contMDiff_neg_sphere (n := 2) (m := ∞)).comp contMDiff_stereo 0).mdifferentiableAt (by simp)
    have hd_val : MDifferentiableAt (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) (stereoNeg 0) :=
      (hι_c1 _).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp (0 : E2) hd_val hd_sn
    have hmf : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E3) (Subtype.val ∘ stereoNeg) 0 = -fderiv ℝ stereoVal 0 := by
      rw [mfderiv_eq_fderiv]
      have hfn : (Subtype.val : S2 → E3) ∘ stereoNeg = -stereoVal := rfl
      rw [hfn, fderiv_neg]
    rw [hmf] at hcomp
    have hneg_inj : Function.Injective (-fderiv ℝ stereoVal 0) := by
      intro a b hab
      apply fderiv_stereoVal_injective 0
      simpa using congr_arg Neg.neg hab
    have hd_sn_inj : Function.Injective (mfderiv 𝓘(ℝ, E2) (𝓡 2) stereoNeg 0) := by
      intro (a : E2) (b : E2) hab
      apply hneg_inj
      have h1 := congr_arg (fun T => T a) hcomp
      have h2 := congr_arg (fun T => T b) hcomp
      change (-fderiv ℝ stereoVal 0) a = mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) (stereoNeg 0)
        (mfderiv 𝓘(ℝ, E2) (𝓡 2) stereoNeg 0 a) at h1
      change (-fderiv ℝ stereoVal 0) b = mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) (stereoNeg 0)
        (mfderiv 𝓘(ℝ, E2) (𝓡 2) stereoNeg 0 b) at h2
      rw [h1, h2, hab]
    have hfin : Module.finrank ℝ E2 = Module.finrank ℝ (TangentSpace (𝓡 2) (stereoNeg 0)) := rfl
    have hd_sn_surj : Function.Surjective (mfderiv 𝓘(ℝ, E2) (𝓡 2) stereoNeg 0) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hd_sn_inj
    intro u₁ u₂ hu
    obtain ⟨a₁, rfl⟩ := hd_sn_surj u₁
    obtain ⟨a₂, rfl⟩ := hd_sn_surj u₂
    have heq : (-fderiv ℝ stereoVal 0) a₁ = (-fderiv ℝ stereoVal 0) a₂ := by
      have h1 := congr_arg (fun T => T a₁) hcomp
      have h2 := congr_arg (fun T => T a₂) hcomp
      change (-fderiv ℝ stereoVal 0) a₁ = mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) (stereoNeg 0)
        (mfderiv 𝓘(ℝ, E2) (𝓡 2) stereoNeg 0 a₁) at h1
      change (-fderiv ℝ stereoVal 0) a₂ = mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) (stereoNeg 0)
        (mfderiv 𝓘(ℝ, E2) (𝓡 2) stereoNeg 0 a₂) at h2
      rw [h1, h2]; exact hu
    rw [hneg_inj heq]

/-! Section 4: Uniform distortion bound `‖dF_p u‖ ≤ M ‖dι_p u‖` and `‖B p‖ ≤ M_B` on compact `S²` -/

private lemma detS_pos_at_chart (p₀ : S2) :
    let e := extChartAt (𝓡 2) p₀
    let S : Fin 2 → E2 → E3 := fun i y => fderiv ℝ ((Subtype.val : S2 → E3) ∘ e.symm) y (basisVec2 i)
    0 < ‖S 0 (e p₀)‖ ^ 2 * ‖S 1 (e p₀)‖ ^ 2 - (inner ℝ (S 0 (e p₀)) (S 1 (e p₀))) ^ 2 := by
  letI := fact_finrank_E3
  have hι_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 (Subtype.val : S2 → E3) :=
    contMDiff_coe_sphere (n := 2) (m := (1 : ℕ∞))
  let e := extChartAt (𝓡 2) p₀
  have hopen : IsOpen e.target := isOpen_extChartAt_target p₀
  have hy₀ : e p₀ ∈ e.target := e.map_source (mem_extChartAt_source p₀)
  let S : Fin 2 → E2 → E3 := fun i y => fderiv ℝ ((Subtype.val : S2 → E3) ∘ e.symm) y (basisVec2 i)
  let q₀ : S2 := e.symm (e p₀)
  let dInv0 : E2 →L[ℝ] TangentSpace (𝓡 2) q₀ := mfderiv (𝓡 2) (𝓡 2) e.symm (e p₀)
  let dι0 : TangentSpace (𝓡 2) q₀ →L[ℝ] E3 := mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) q₀
  have hcomp_val : ∀ i : Fin 2, S i (e p₀) = dι0 (dInv0 (basisVec2 i)) := by
    intro i
    have h1 : MDifferentiableAt (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) q₀ :=
      (hι_c1 _).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt (𝓡 2) (𝓡 2) e.symm (e p₀) :=
      ((contMDiffOn_extChartAt_symm (n := (1 : ℕ∞)) p₀).contMDiffAt (hopen.mem_nhds hy₀)).mdifferentiableAt (by simp)
    have hc := congr_arg (fun T => T (basisVec2 i)) (mfderiv_comp (e p₀) h1 h2)
    have heq : mfderiv (𝓡 2) 𝓘(ℝ, E3) ((Subtype.val : S2 → E3) ∘ e.symm) (e p₀) =
        fderiv ℝ ((Subtype.val : S2 → E3) ∘ e.symm) (e p₀) := mfderiv_eq_fderiv
    rw [heq] at hc
    exact hc
  have hι_inj : Function.Injective dι0 := mfderiv_sphereVal_injective q₀
  have hdInv_inj : Function.Injective dInv0 := by
    have hcomp := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓡 2) (x := p₀) hy₀
    simp only [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] at hcomp
    intro a b hab
    have ha : mfderiv (𝓡 2) (𝓡 2) e (e.symm (e p₀)) (dInv0 a) = a := congr_arg (fun T => T a) hcomp
    have hb : mfderiv (𝓡 2) (𝓡 2) e (e.symm (e p₀)) (dInv0 b) = b := congr_arg (fun T => T b) hcomp
    exact ha.symm.trans ((congr_arg _ hab).trans hb)
  have hS0_ne : S 0 (e p₀) ≠ 0 := by
    intro h0
    rw [hcomp_val 0] at h0
    have := hdInv_inj (hι_inj (h0.trans (map_zero _).symm) |>.trans (map_zero _).symm)
    have hc : (basisVec2 0) 0 = (0 : E2) 0 := congr_arg (fun v : E2 => v 0) this
    have h1 : (basisVec2 0) 0 = 1 := by simp [basisVec2]
    have hz : (0 : E2) 0 = 0 := rfl
    linarith
  have hS_lin : ∀ c : ℝ, S 1 (e p₀) - c • S 0 (e p₀) ≠ 0 := by
    intro c hc
    rw [hcomp_val 0, hcomp_val 1, ← map_smul, ← map_sub, ← map_smul, ← map_sub] at hc
    have := hdInv_inj (hι_inj (hc.trans (map_zero _).symm) |>.trans (map_zero _).symm)
    have h1 := congr_arg (fun v : E2 => v 1) this
    have h1' : (basisVec2 1) 1 - c * (basisVec2 0) 1 = (0 : E2) 1 := h1
    simp only [basisVec2, PiLp.single_apply, Fin.isValue, ite_true,
      show (1 : Fin 2) ≠ 0 by decide, ite_false, mul_zero, sub_zero] at h1'
    change (1 : ℝ) = 0 at h1'; norm_num at h1'
  have h00_pos : 0 < ‖S 0 (e p₀)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hS0_ne)
  let c : ℝ := inner ℝ (S 1 (e p₀)) (S 0 (e p₀)) / ‖S 0 (e p₀)‖ ^ 2
  have hpos : 0 < inner ℝ (S 1 (e p₀) - c • S 0 (e p₀)) (S 1 (e p₀) - c • S 0 (e p₀)) :=
    real_inner_self_pos.mpr (hS_lin c)
  have hident : inner ℝ (S 1 (e p₀) - c • S 0 (e p₀)) (S 1 (e p₀) - c • S 0 (e p₀)) =
      (‖S 0 (e p₀)‖ ^ 2 * ‖S 1 (e p₀)‖ ^ 2 - (inner ℝ (S 0 (e p₀)) (S 1 (e p₀))) ^ 2) /
        ‖S 0 (e p₀)‖ ^ 2 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    simp only [conj_trivial, c]
    rw [real_inner_comm (S 0 (e p₀)) (S 1 (e p₀))]
    field_simp [h00_pos.ne']; ring
  rw [hident] at hpos
  exact (div_pos_iff_of_pos_right h00_pos).mp hpos

private lemma distortion_pointwise_alg {a0 a1 s0 s1 : E3} {w0 w1 δ B₀ : ℝ}
    (hδ_pos : 0 < δ) (hB₀_pos : 0 < B₀)
    (hdet_gt : δ < ‖s0‖ ^ 2 * ‖s1‖ ^ 2 - (inner ℝ s0 s1) ^ 2)
    (hnum_lt : 2 * (‖a0‖ ^ 2 + ‖a1‖ ^ 2) * (‖s0‖ ^ 2 + ‖s1‖ ^ 2) < B₀) :
    ‖w0 • a0 + w1 • a1‖ ≤ Real.sqrt (B₀ / δ) * ‖w0 • s0 + w1 • s1‖ := by
  have hFu_sq : ‖w0 • a0 + w1 • a1‖ ^ 2 ≤ 2 * (‖a0‖ ^ 2 + ‖a1‖ ^ 2) * (w0 ^ 2 + w1 ^ 2) := by
    have htri : ‖w0 • a0 + w1 • a1‖ ≤ |w0| * ‖a0‖ + |w1| * ‖a1‖ := by
      calc ‖w0 • a0 + w1 • a1‖ ≤ ‖w0 • a0‖ + ‖w1 • a1‖ := norm_add_le _ _
        _ = |w0| * ‖a0‖ + |w1| * ‖a1‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hsq : (|w0| * ‖a0‖ + |w1| * ‖a1‖) ^ 2 ≤ 2 * (‖a0‖ ^ 2 + ‖a1‖ ^ 2) * (w0 ^ 2 + w1 ^ 2) := by
      have h1 : (|w0| * ‖a0‖ + |w1| * ‖a1‖) ^ 2 ≤ 2 * ((|w0| * ‖a0‖) ^ 2 + (|w1| * ‖a1‖) ^ 2) := by
        nlinarith only [sq_nonneg (|w0| * ‖a0‖ - |w1| * ‖a1‖)]
      rw [mul_pow, mul_pow, sq_abs, sq_abs] at h1
      nlinarith only [h1, sq_nonneg (w0 * ‖a1‖), sq_nonneg (w1 * ‖a0‖)]
    have hsq1 : ‖w0 • a0 + w1 • a1‖ ^ 2 ≤ (|w0| * ‖a0‖ + |w1| * ‖a1‖) ^ 2 := by
      nlinarith only [htri, norm_nonneg (w0 • a0 + w1 • a1), abs_nonneg w0, abs_nonneg w1, norm_nonneg a0, norm_nonneg a1]
    exact le_trans hsq1 hsq
  have hιu_sq : (‖s0‖ ^ 2 * ‖s1‖ ^ 2 - (inner ℝ s0 s1) ^ 2) * (w0 ^ 2 + w1 ^ 2) ≤
      (‖s0‖ ^ 2 + ‖s1‖ ^ 2) * ‖w0 • s0 + w1 • s1‖ ^ 2 := by
    have hnsq : ‖w0 • s0 + w1 • s1‖ ^ 2 = inner ℝ (w0 • s0 + w1 • s1) (w0 • s0 + w1 • s1) :=
      (real_inner_self_eq_norm_sq _).symm
    rw [hnsq, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm s0 s1]
    simp only [conj_trivial]
    set a := ‖s0‖ ^ 2; set b := inner ℝ s0 s1; set c := ‖s1‖ ^ 2
    have hident : (a + c) * (w0 * (w0 * a) + w0 * (w1 * b) + (w1 * (w0 * b) + w1 * (w1 * c))) -
        (a * c - b ^ 2) * (w0 ^ 2 + w1 ^ 2) = (a * w0 + b * w1) ^ 2 + (b * w0 + c * w1) ^ 2 := by ring
    nlinarith only [hident, sq_nonneg (a * w0 + b * w1), sq_nonneg (b * w0 + c * w1)]
  have hSsum_pos : 0 < ‖s0‖ ^ 2 + ‖s1‖ ^ 2 := by
    nlinarith only [hδ_pos, hdet_gt, sq_nonneg (inner ℝ s0 s1), sq_nonneg ‖s0‖, sq_nonneg ‖s1‖]
  have hmul1 : (‖s0‖ ^ 2 + ‖s1‖ ^ 2) * ‖w0 • a0 + w1 • a1‖ ^ 2 ≤
      2 * (‖a0‖ ^ 2 + ‖a1‖ ^ 2) * (‖s0‖ ^ 2 + ‖s1‖ ^ 2) * (w0 ^ 2 + w1 ^ 2) := by
    have := mul_le_mul_of_nonneg_left hFu_sq hSsum_pos.le
    linarith only [this]
  have h1 : δ * (w0 ^ 2 + w1 ^ 2) ≤ (‖s0‖ ^ 2 * ‖s1‖ ^ 2 - (inner ℝ s0 s1) ^ 2) * (w0 ^ 2 + w1 ^ 2) :=
    mul_le_mul_of_nonneg_right hdet_gt.le (by positivity)
  have h2 : 2 * (‖a0‖ ^ 2 + ‖a1‖ ^ 2) * (‖s0‖ ^ 2 + ‖s1‖ ^ 2) * (w0 ^ 2 + w1 ^ 2) ≤ B₀ * (w0 ^ 2 + w1 ^ 2) :=
    mul_le_mul_of_nonneg_right hnum_lt.le (by positivity)
  have h3 := mul_le_mul_of_nonneg_left (le_trans hmul1 h2) hδ_pos.le
  have h4 := mul_le_mul_of_nonneg_left (le_trans h1 hιu_sq) hB₀_pos.le
  have hstep : (‖s0‖ ^ 2 + ‖s1‖ ^ 2) * (δ * ‖w0 • a0 + w1 • a1‖ ^ 2) ≤
      (‖s0‖ ^ 2 + ‖s1‖ ^ 2) * (B₀ * ‖w0 • s0 + w1 • s1‖ ^ 2) := by
    have e1 : (‖s0‖ ^ 2 + ‖s1‖ ^ 2) * (δ * ‖w0 • a0 + w1 • a1‖ ^ 2) = δ * ((‖s0‖ ^ 2 + ‖s1‖ ^ 2) * ‖w0 • a0 + w1 • a1‖ ^ 2) := by ring
    have e2 : (‖s0‖ ^ 2 + ‖s1‖ ^ 2) * (B₀ * ‖w0 • s0 + w1 • s1‖ ^ 2) = B₀ * ((‖s0‖ ^ 2 + ‖s1‖ ^ 2) * ‖w0 • s0 + w1 • s1‖ ^ 2) := by ring
    have e3 : δ * (B₀ * (w0 ^ 2 + w1 ^ 2)) = B₀ * (δ * (w0 ^ 2 + w1 ^ 2)) := by ring
    linarith only [h3, h4, e1, e2, e3]
  have hstep2 : δ * ‖w0 • a0 + w1 • a1‖ ^ 2 ≤ B₀ * ‖w0 • s0 + w1 • s1‖ ^ 2 :=
    le_of_mul_le_mul_left hstep hSsum_pos
  have hfinal_sq : ‖w0 • a0 + w1 • a1‖ ^ 2 ≤ (B₀ / δ) * ‖w0 • s0 + w1 • s1‖ ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ_pos]; linarith only [hstep2]
  have hsqrt_sq : (Real.sqrt (B₀ / δ) * ‖w0 • s0 + w1 • s1‖) ^ 2 = (B₀ / δ) * ‖w0 • s0 + w1 • s1‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hB₀_pos.le hδ_pos.le)]
  nlinarith only [hfinal_sq, hsqrt_sq, norm_nonneg (w0 • a0 + w1 • a1),
    mul_nonneg (Real.sqrt_nonneg (B₀ / δ)) (norm_nonneg (w0 • s0 + w1 • s1))]

private lemma exists_local_distortion_bound
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    {F : S2 → E3} (hF_c3 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 3 F) (p₀ : S2) :
    ∃ U : Set S2, IsOpen U ∧ p₀ ∈ U ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q ∈ U, ∀ u : TangentSpace (𝓡 2) q,
        ‖id (α := E3) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F q u)‖ ≤
          C * ‖id (α := E3) (mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) q u)‖ := by
  letI := fact_finrank_E3
  have hF_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 F := hF_c3.of_le (by norm_num)
  have hι_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 (Subtype.val : S2 → E3) :=
    contMDiff_coe_sphere (n := 2) (m := (1 : ℕ∞))
  let e := extChartAt (𝓡 2) p₀
  have hopen : IsOpen e.target := isOpen_extChartAt_target p₀
  have hy₀ : e p₀ ∈ e.target := e.map_source (mem_extChartAt_source p₀)
  have hf_c1 : ContDiffOn ℝ 1 (F ∘ e.symm) e.target :=
    contMDiffOn_iff_contDiffOn.mp (hF_c1.comp_contMDiffOn (contMDiffOn_extChartAt_symm p₀))
  have hι_cd : ContDiffOn ℝ 1 ((Subtype.val : S2 → E3) ∘ e.symm) e.target :=
    contMDiffOn_iff_contDiffOn.mp (hι_c1.comp_contMDiffOn (contMDiffOn_extChartAt_symm p₀))
  let A : Fin 2 → E2 → E3 := fun i y => fderiv ℝ (F ∘ e.symm) y (basisVec2 i)
  let S : Fin 2 → E2 → E3 := fun i y => fderiv ℝ ((Subtype.val : S2 → E3) ∘ e.symm) y (basisVec2 i)
  have hA_cont : ∀ i : Fin 2, ContinuousOn (A i) e.target := fun i =>
    ((hf_c1.fderiv_of_isOpen hopen (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).clm_apply
      contDiffOn_const).continuousOn
  have hS_cont : ∀ i : Fin 2, ContinuousOn (S i) e.target := fun i =>
    ((hι_cd.fderiv_of_isOpen hopen (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).clm_apply
      contDiffOn_const).continuousOn
  have hS_det_pos : 0 < ‖S 0 (e p₀)‖ ^ 2 * ‖S 1 (e p₀)‖ ^ 2 - (inner ℝ (S 0 (e p₀)) (S 1 (e p₀))) ^ 2 :=
    detS_pos_at_chart p₀
  let detS : E2 → ℝ := fun y => ‖S 0 y‖ ^ 2 * ‖S 1 y‖ ^ 2 - (inner ℝ (S 0 y) (S 1 y)) ^ 2
  let numA : E2 → ℝ := fun y => 2 * (‖A 0 y‖ ^ 2 + ‖A 1 y‖ ^ 2) * (‖S 0 y‖ ^ 2 + ‖S 1 y‖ ^ 2)
  have hdetS_cont : ContinuousAt detS (e p₀) :=
    ((((hS_cont 0).norm.pow 2).mul ((hS_cont 1).norm.pow 2)).sub
      (((hS_cont 0).inner (hS_cont 1)).pow 2)).continuousAt (hopen.mem_nhds hy₀)
  have hnumA_cont : ContinuousAt numA (e p₀) :=
    ((continuousOn_const.mul (((hA_cont 0).norm.pow 2).add ((hA_cont 1).norm.pow 2))).mul
      (((hS_cont 0).norm.pow 2).add ((hS_cont 1).norm.pow 2))).continuousAt (hopen.mem_nhds hy₀)
  let δ : ℝ := detS (e p₀) / 2
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  let B₀ : ℝ := numA (e p₀) + 1
  have hB₀_pos : 0 < B₀ := by dsimp only [B₀, numA]; positivity
  have hev_y : ∀ᶠ y in 𝓝 (e p₀), y ∈ e.target ∧ δ < detS y ∧ numA y < B₀ :=
    Filter.inter_mem (hopen.mem_nhds hy₀) (Filter.inter_mem
      (hdetS_cont.eventually (Ioi_mem_nhds (by dsimp only [δ]; linarith)))
      (hnumA_cont.eventually (Iio_mem_nhds (by dsimp only [B₀]; linarith))))
  have hev_q : ∀ᶠ q in 𝓝 p₀, q ∈ e.source ∧ e q ∈ e.target ∧ δ < detS (e q) ∧ numA (e q) < B₀ :=
    Filter.inter_mem (extChartAt_source_mem_nhds (I := 𝓡 2) p₀) ((continuousAt_extChartAt (I := 𝓡 2) p₀).eventually hev_y)
  obtain ⟨U, hU_sub, hU_open, hp₀U⟩ := mem_nhds_iff.mp hev_q
  refine ⟨U, hU_open, hp₀U, Real.sqrt (B₀ / δ), Real.sqrt_nonneg _, fun q hq => ?_⟩
  obtain ⟨hq_src, hq_tgt, hdet_gt, hnum_lt⟩ := hU_sub hq
  let y : E2 := e q
  have hsymm : e.symm y = q := e.left_inv hq_src
  have hcongr : ∀ {x₁ x₂ : S2}, x₁ = x₂ →
      (∀ u : TangentSpace (𝓡 2) x₁, ‖id (α := E3) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F x₁ u)‖ ≤
        Real.sqrt (B₀ / δ) * ‖id (α := E3) (mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) x₁ u)‖) →
      (∀ u : TangentSpace (𝓡 2) x₂, ‖id (α := E3) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F x₂ u)‖ ≤
        Real.sqrt (B₀ / δ) * ‖id (α := E3) (mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) x₂ u)‖) := by
    rintro x _ rfl h; exact h
  refine hcongr hsymm fun u => ?_
  let q' : S2 := e.symm y
  let dInv : E2 →L[ℝ] TangentSpace (𝓡 2) q' := mfderiv (𝓡 2) (𝓡 2) e.symm y
  let dFwd : TangentSpace (𝓡 2) q' →L[ℝ] E2 := mfderiv (𝓡 2) (𝓡 2) e q'
  let dF : TangentSpace (𝓡 2) q' →L[ℝ] E3 := mfderiv (𝓡 2) 𝓘(ℝ, E3) F q'
  let dι : TangentSpace (𝓡 2) q' →L[ℝ] E3 := mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) q'
  let w : E2 := dFwd u
  have hu_decomp : u = w 0 • dInv (basisVec2 0) + w 1 • dInv (basisVec2 1) := by
    have hw : w = w 0 • basisVec2 0 + w 1 • basisVec2 1 := by
      ext i; fin_cases i <;> simp [basisVec2]
    have hcomp := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := 𝓡 2) (x := p₀) hq_tgt
    simp only [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] at hcomp
    have h1 : dInv w = u := congr_arg (fun T => T u) hcomp
    conv_lhs => rw [← h1, hw, map_add, map_smul, map_smul]
  have hA_eq : ∀ i : Fin 2, A i y = dF (dInv (basisVec2 i)) := by
    intro i
    have h1 : MDifferentiableAt (𝓡 2) 𝓘(ℝ, E3) F q' := (hF_c1 _).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt (𝓡 2) (𝓡 2) e.symm y :=
      ((contMDiffOn_extChartAt_symm (n := (1 : ℕ∞)) p₀).contMDiffAt (hopen.mem_nhds hq_tgt)).mdifferentiableAt (by simp)
    have hc := congr_arg (fun T => T (basisVec2 i)) (mfderiv_comp y h1 h2)
    have heq : mfderiv (𝓡 2) 𝓘(ℝ, E3) (F ∘ e.symm) y = fderiv ℝ (F ∘ e.symm) y := mfderiv_eq_fderiv
    rw [heq] at hc; exact hc
  have hS_eq : ∀ i : Fin 2, S i y = dι (dInv (basisVec2 i)) := by
    intro i
    have h1 : MDifferentiableAt (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) q' :=
      (hι_c1 _).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt (𝓡 2) (𝓡 2) e.symm y :=
      ((contMDiffOn_extChartAt_symm (n := (1 : ℕ∞)) p₀).contMDiffAt (hopen.mem_nhds hq_tgt)).mdifferentiableAt (by simp)
    have hc := congr_arg (fun T => T (basisVec2 i)) (mfderiv_comp y h1 h2)
    have heq : mfderiv (𝓡 2) 𝓘(ℝ, E3) ((Subtype.val : S2 → E3) ∘ e.symm) y =
        fderiv ℝ ((Subtype.val : S2 → E3) ∘ e.symm) y := mfderiv_eq_fderiv
    rw [heq] at hc; exact hc
  have hFu : dF u = w 0 • A 0 y + w 1 • A 1 y := by
    conv_lhs => rw [hu_decomp]
    rw [map_add, map_smul, map_smul, hA_eq 0, hA_eq 1]
  have hιu : dι u = w 0 • S 0 y + w 1 • S 1 y := by
    conv_lhs => rw [hu_decomp]
    rw [map_add, map_smul, map_smul, hS_eq 0, hS_eq 1]
  change ‖dF u‖ ≤ Real.sqrt (B₀ / δ) * ‖dι u‖
  rw [hFu, hιu]
  exact distortion_pointwise_alg hδ_pos hB₀_pos hdet_gt hnum_lt

private lemma exists_distortion_bound
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    {F : S2 → E3} (hF_c3 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 3 F) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (p : S2) (u : TangentSpace (𝓡 2) p),
      ‖id (α := E3) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p u)‖ ≤
        M * ‖id (α := E3) (mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) p u)‖ := by
  have hloc := exists_local_distortion_bound hF_c3
  choose U hU_open hpU C hC_nn hCU using hloc
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU_open
    (fun p _ => Set.mem_iUnion.mpr ⟨p, hpU p⟩)
  let M : ℝ := s.sup' (by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty] at hs
    have hmem : (⟨basisVec3 2, by simp [basisVec3]⟩ : S2) ∈ Set.univ := Set.mem_univ _
    have := hs hmem
    simp at this) C
  refine ⟨max M 0, le_max_right M 0, fun p u => ?_⟩
  have hp_mem : p ∈ ⋃ i ∈ s, U i := hs (Set.mem_univ p)
  simp only [Set.mem_iUnion, exists_prop] at hp_mem
  obtain ⟨i, his, hpi⟩ := hp_mem
  have hCi : C i ≤ max M 0 := le_trans (Finset.le_sup' C his) (le_max_left M 0)
  calc ‖id (α := E3) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p u)‖
      ≤ C i * ‖id (α := E3) (mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) p u)‖ := hCU i p hpi u
    _ ≤ max M 0 * ‖id (α := E3) (mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) p u)‖ :=
        mul_le_mul_of_nonneg_right hCi (norm_nonneg _)

private lemma exists_opNorm_bound_of_isC1_selfAdjoint
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    {T : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}
    (hT_c1 : ∀ (p : S2) (k j : Fin 2),
      ContDiffOn ℝ 1 (fun y => endomInChart T p y k j) (extChartAt (𝓡 2) p).target)
    (hT_sa : IsSelfAdjointEndom T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : S2) (v : TangentSpace (𝓡 2) p), ‖T p v‖ ≤ C * ‖v‖ := by
  let φ : S2 → ℝ := fun p =>
    let M := endomInChart T p (extChartAt (𝓡 2) p p)
    M.trace ^ 2 - 2 * M.det
  have hφ_cont : Continuous φ := by
    rw [continuous_iff_continuousAt]
    intro p₀
    let e := extChartAt (𝓡 2) p₀
    have hopen : IsOpen e.target := isOpen_extChartAt_target p₀
    have hy₀ : e p₀ ∈ e.target := e.map_source (mem_extChartAt_source p₀)
    have htr_c : ContinuousOn (fun y => (endomInChart T p₀ y).trace) e.target := by
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
      exact (hT_c1 p₀ 0 0).continuousOn.add (hT_c1 p₀ 1 1).continuousOn
    have hdet_c : ContinuousOn (fun y => (endomInChart T p₀ y).det) e.target := by
      simp only [Matrix.det_fin_two]
      exact ((hT_c1 p₀ 0 0).continuousOn.mul (hT_c1 p₀ 1 1).continuousOn).sub
        ((hT_c1 p₀ 0 1).continuousOn.mul (hT_c1 p₀ 1 0).continuousOn)
    let ψ : E2 → ℝ := fun y => (endomInChart T p₀ y).trace ^ 2 - 2 * (endomInChart T p₀ y).det
    have hψ_at : ContinuousAt ψ (e p₀) :=
      ((htr_c.pow 2).sub (continuousOn_const.mul hdet_c)).continuousAt (hopen.mem_nhds hy₀)
    have hev : φ =ᶠ[𝓝 p₀] (ψ ∘ e) := by
      filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 2) p₀] with q hq
      have hqt : e q ∈ e.target := e.map_source hq
      have hqsymm : e.symm (e q) = q := e.left_inv hq
      have hqt2 : extChartAt (𝓡 2) q q ∈ (extChartAt (𝓡 2) q).target :=
        (extChartAt (𝓡 2) q).map_source (mem_extChartAt_source q)
      have hqsymm2 : (extChartAt (𝓡 2) q).symm (extChartAt (𝓡 2) q q) = q :=
        (extChartAt (𝓡 2) q).left_inv (mem_extChartAt_source q)
      -- Both charts represent the same linear map T q, so trace and det agree!
      have hbasis_tr : ∀ (r : S2) (y : E2) (hy : y ∈ (extChartAt (𝓡 2) r).target),
          (endomInChart T r y).trace =
            LinearMap.trace ℝ (TangentSpace (𝓡 2) ((extChartAt (𝓡 2) r).symm y))
              (T ((extChartAt (𝓡 2) r).symm y)).toLinearMap ∧
          (endomInChart T r y).det =
            LinearMap.det (T ((extChartAt (𝓡 2) r).symm y)).toLinearMap := by
        intro r y hy
        let er := extChartAt (𝓡 2) r
        let dInv := mfderiv (𝓡 2) (𝓡 2) er.symm y
        let dFwd := mfderiv (𝓡 2) (𝓡 2) er (er.symm y)
        have hc1 := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓡 2) (x := r) hy
        have hc2 := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := 𝓡 2) (x := r) hy
        simp only [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] at hc1 hc2
        let eqv : E2 ≃ₗ[ℝ] TangentSpace (𝓡 2) (er.symm y) :=
          { toFun := dInv, map_add' := map_add dInv, map_smul' := map_smul dInv, invFun := dFwd
            left_inv := fun v => congr_arg (fun f => f v) hc1
            right_inv := fun v => congr_arg (fun f => f v) hc2 }
        let b : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡 2) (er.symm y)) :=
          (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map eqv
        have hmat : endomInChart T r y = LinearMap.toMatrix b b (T (er.symm y)).toLinearMap := by
          ext k j
          simp only [endomInChart, LinearMap.toMatrix_apply, Matrix.of_apply, b,
            Module.Basis.map_apply, Module.Basis.map_repr, LinearEquiv.trans_apply,
            OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
            OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
            basisVec2, ContinuousLinearMap.coe_coe]
          rfl
        rw [hmat, ← LinearMap.trace_eq_matrix_trace ℝ b, LinearMap.det_toMatrix]
        exact ⟨rfl, rfl⟩
      obtain ⟨htr1, hdet1⟩ := hbasis_tr q (extChartAt (𝓡 2) q q) hqt2
      obtain ⟨htr2, hdet2⟩ := hbasis_tr p₀ (e q) hqt
      have htr_congr : ∀ {x y : S2}, x = y →
          LinearMap.trace ℝ (TangentSpace (𝓡 2) x) (T x).toLinearMap =
          LinearMap.trace ℝ (TangentSpace (𝓡 2) y) (T y).toLinearMap := by
        rintro x _ rfl; rfl
      have hdet_congr : ∀ {x y : S2}, x = y →
          LinearMap.det (T x).toLinearMap = LinearMap.det (T y).toLinearMap := by
        rintro x _ rfl; rfl
      have htr_eq : (endomInChart T q (extChartAt (𝓡 2) q q)).trace = (endomInChart T p₀ (e q)).trace := by
        rw [htr1, htr2]; exact htr_congr (hqsymm2.trans hqsymm.symm)
      have hdet_eq : (endomInChart T q (extChartAt (𝓡 2) q q)).det = (endomInChart T p₀ (e q)).det := by
        rw [hdet1, hdet2]; exact hdet_congr (hqsymm2.trans hqsymm.symm)
      dsimp only [φ, ψ, Function.comp_apply]
      rw [htr_eq, hdet_eq]
    exact (hψ_at.comp (continuousAt_extChartAt (I := 𝓡 2) p₀)).congr hev.symm
  have hS2_ne : (Set.univ : Set S2).Nonempty :=
    ⟨⟨basisVec3 2, by simp [Metric.mem_sphere, basisVec3]⟩, Set.mem_univ _⟩
  obtain ⟨p_max, -, hp_max⟩ := isCompact_univ.exists_isMaxOn hS2_ne hφ_cont.continuousOn
  let C₀ : ℝ := max (φ p_max) 0
  refine ⟨Real.sqrt C₀, Real.sqrt_nonneg _, fun p v => ?_⟩
  letI : FiniteDimensional ℝ (TangentSpace (𝓡 2) p) := inferInstanceAs (FiniteDimensional ℝ E2)
  have hfin : Module.finrank ℝ (TangentSpace (𝓡 2) p) = 2 := by
    show Module.finrank ℝ E2 = 2; simp [E2]
  let ob : OrthonormalBasis (Fin 2) ℝ (TangentSpace (𝓡 2) p) :=
    (stdOrthonormalBasis ℝ (TangentSpace (𝓡 2) p)).reindex (finCongr hfin)
  let M : Matrix (Fin 2) (Fin 2) ℝ := LinearMap.toMatrix ob.toBasis ob.toBasis (T p).toLinearMap
  have hM_entry : ∀ i j : Fin 2, M i j = inner ℝ (ob i) (T p (ob j)) := by
    intro i j
    simp only [M, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, ContinuousLinearMap.coe_coe,
      OrthonormalBasis.repr_apply_apply]
  have hMs : M 0 1 = M 1 0 := by
    rw [hM_entry, hM_entry, ← hT_sa p (ob 0) (ob 1), real_inner_comm]
  have hφ_eq : φ p = (M 0 0) ^ 2 + (M 0 1) ^ 2 + (M 1 0) ^ 2 + (M 1 1) ^ 2 := by
    have hy : extChartAt (𝓡 2) p p ∈ (extChartAt (𝓡 2) p).target :=
      (extChartAt (𝓡 2) p).map_source (mem_extChartAt_source p)
    have hsymm : (extChartAt (𝓡 2) p).symm (extChartAt (𝓡 2) p p) = p :=
      (extChartAt (𝓡 2) p).left_inv (mem_extChartAt_source p)
    let ep := extChartAt (𝓡 2) p
    let dInv := mfderiv (𝓡 2) (𝓡 2) ep.symm (ep p)
    let dFwd := mfderiv (𝓡 2) (𝓡 2) ep (ep.symm (ep p))
    have hc1 := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓡 2) (x := p) hy
    have hc2 := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := 𝓡 2) (x := p) hy
    simp only [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] at hc1 hc2
    let eqv : E2 ≃ₗ[ℝ] TangentSpace (𝓡 2) (ep.symm (ep p)) :=
      { toFun := dInv, map_add' := map_add dInv, map_smul' := map_smul dInv, invFun := dFwd
        left_inv := fun w => congr_arg (fun f => f w) hc1
        right_inv := fun w => congr_arg (fun f => f w) hc2 }
    let b : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡 2) (ep.symm (ep p))) :=
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map eqv
    have hmat : endomInChart T p (ep p) = LinearMap.toMatrix b b (T (ep.symm (ep p))).toLinearMap := by
      ext k j
      simp only [endomInChart, LinearMap.toMatrix_apply, Matrix.of_apply, b,
        Module.Basis.map_apply, Module.Basis.map_repr, LinearEquiv.trans_apply,
        OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
        OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
        basisVec2, ContinuousLinearMap.coe_coe]
      rfl
    have htr : (endomInChart T p (ep p)).trace = M.trace := by
      rw [hmat, ← LinearMap.trace_eq_matrix_trace ℝ b, hsymm, LinearMap.trace_eq_matrix_trace ℝ ob.toBasis]
    have hdet : (endomInChart T p (ep p)).det = M.det := by
      rw [hmat, LinearMap.det_toMatrix, hsymm, ← LinearMap.det_toMatrix ob.toBasis]
    dsimp only [φ]
    rw [htr, hdet, Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two]
    simp only [Matrix.diag_apply]
    rw [hMs]
    ring
  have hv_norm : ‖v‖ ^ 2 = (ob.repr v 0) ^ 2 + (ob.repr v 1) ^ 2 := by
    have h1 := ob.repr.norm_map v
    rw [← h1, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hTv_norm : ‖T p v‖ ^ 2 = (ob.repr (T p v) 0) ^ 2 + (ob.repr (T p v) 1) ^ 2 := by
    have h1 := ob.repr.norm_map (T p v)
    rw [← h1, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hcoord : ∀ i : Fin 2, ob.repr (T p v) i = M i 0 * ob.repr v 0 + M i 1 * ob.repr v 1 := by
    intro i
    have hv_sum := ob.sum_repr v
    rw [Fin.sum_univ_two] at hv_sum
    have hTv : T p v = ob.repr v 0 • T p (ob 0) + ob.repr v 1 • T p (ob 1) := by
      conv_lhs => rw [← hv_sum]; rw [map_add, map_smul, map_smul]
    rw [hTv, map_add, map_smul, map_smul]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, OrthonormalBasis.repr_apply_apply]
    rw [← hM_entry i 0, ← hM_entry i 1]
    ring
  have hφ_le : φ p ≤ C₀ := le_trans (hp_max (Set.mem_univ p)) (le_max_left _ _)
  have hsq : ‖T p v‖ ^ 2 ≤ (Real.sqrt C₀ * ‖v‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (le_max_right _ _), hTv_norm, hv_norm, hcoord 0, hcoord 1]
    have hcs0 : (M 0 0 * ob.repr v 0 + M 0 1 * ob.repr v 1) ^ 2 ≤
        ((M 0 0) ^ 2 + (M 0 1) ^ 2) * ((ob.repr v 0) ^ 2 + (ob.repr v 1) ^ 2) := by
      nlinarith [sq_nonneg (M 0 0 * ob.repr v 1 - M 0 1 * ob.repr v 0)]
    have hcs1 : (M 1 0 * ob.repr v 0 + M 1 1 * ob.repr v 1) ^ 2 ≤
        ((M 1 0) ^ 2 + (M 1 1) ^ 2) * ((ob.repr v 0) ^ 2 + (ob.repr v 1) ^ 2) := by
      nlinarith [sq_nonneg (M 1 0 * ob.repr v 1 - M 1 1 * ob.repr v 0)]
    nlinarith [hφ_eq, hφ_le, sq_nonneg (ob.repr v 0), sq_nonneg (ob.repr v 1)]
  nlinarith [norm_nonneg (T p v), mul_nonneg (Real.sqrt_nonneg C₀) (norm_nonneg v)]

/-! Section 5: 2D calculus on `E2`, Herglotz divergence identity, and `[-R, R]²` integration -/

private noncomputable def pD2 (φ : E2 → E3) (i : Fin 2) (y : E2) : E3 :=
  fderiv ℝ φ y (basisVec2 i)

private lemma contDiff_pD2 {m n : WithTop ℕ∞} (hmn : m + 1 ≤ n) {φ : E2 → E3}
    (hφ : ContDiff ℝ n φ) (i : Fin 2) : ContDiff ℝ m (pD2 φ i) :=
  (hφ.fderiv_right hmn).clm_apply contDiff_const

private lemma contDiff_pD2_scalar {m n : WithTop ℕ∞} (hmn : m + 1 ≤ n) {φ : E2 → ℝ}
    (hφ : ContDiff ℝ n φ) (i : Fin 2) : ContDiff ℝ m (partialDeriv2 φ i) :=
  (hφ.fderiv_right hmn).clm_apply contDiff_const

private lemma pD2_comm {n : WithTop ℕ∞} (hn : 2 ≤ n) {φ : E2 → E3}
    (hφ : ContDiff ℝ n φ) (y : E2) (i j : Fin 2) :
    pD2 (pD2 φ j) i y = pD2 (pD2 φ i) j y := by
  have h12 : (1 : WithTop ℕ∞) + 1 ≤ n := by
    have : (1 : WithTop ℕ∞) + 1 = 2 := by norm_num
    rw [this]; exact hn
  have hf : DifferentiableAt ℝ (fderiv ℝ φ) y :=
    (hφ.fderiv_right h12).contDiffAt.differentiableAt (by simp)
  have hda : pD2 (pD2 φ j) i y = fderiv ℝ (fderiv ℝ φ) y (basisVec2 i) (basisVec2 j) := by
    have h1 := hf.hasFDerivAt.clm_apply (hasFDerivAt_const (basisVec2 j) y)
    have h2 := congr_arg (fun L => L (basisVec2 i)) h1.fderiv
    change (fderiv ℝ (fun z => (fderiv ℝ φ z) (basisVec2 j)) y) (basisVec2 i) = _
    simpa only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.zero_apply, map_zero, zero_add] using h2
  have hdb : pD2 (pD2 φ i) j y = fderiv ℝ (fderiv ℝ φ) y (basisVec2 j) (basisVec2 i) := by
    have h1 := hf.hasFDerivAt.clm_apply (hasFDerivAt_const (basisVec2 i) y)
    have h2 := congr_arg (fun L => L (basisVec2 j)) h1.fderiv
    change (fderiv ℝ (fun z => (fderiv ℝ φ z) (basisVec2 i)) y) (basisVec2 j) = _
    simpa only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.zero_apply, map_zero, zero_add] using h2
  rw [hda, hdb]
  have hmin : minSmoothness ℝ 2 ≤ n := by rw [minSmoothness_of_isRCLikeNormedField]; exact hn
  exact (hφ.contDiffAt.isSymmSndFDerivAt hmin).eq (basisVec2 i) (basisVec2 j)

private lemma partialDeriv2_inner_all {n₁ n₂ : WithTop ℕ∞} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    {u v : E2 → E3} (hu : ContDiff ℝ n₁ u) (hv : ContDiff ℝ n₂ v) (y : E2) (i : Fin 2) :
    partialDeriv2 (fun z => inner ℝ (u z) (v z)) i y =
      inner ℝ (pD2 u i y) (v y) + inner ℝ (u y) (pD2 v i y) := by
  have hu' : DifferentiableAt ℝ u y := hu.contDiffAt.differentiableAt (by intro h; rw [h] at hn₁; norm_num at hn₁)
  have hv' : DifferentiableAt ℝ v y := hv.contDiffAt.differentiableAt (by intro h; rw [h] at hn₂; norm_num at hn₂)
  have h1 := hu'.hasFDerivAt.inner ℝ hv'.hasFDerivAt
  have h2 := congr_arg (fun L => L (basisVec2 i)) h1.fderiv
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply] at h2
  simpa [partialDeriv2, pD2, add_comm] using h2

private lemma pD2_smul_all {n₁ n₂ : WithTop ℕ∞} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    {c : E2 → ℝ} {v : E2 → E3} (hc : ContDiff ℝ n₁ c) (hv : ContDiff ℝ n₂ v) (y : E2) (i : Fin 2) :
    pD2 (fun z => c z • v z) i y = (partialDeriv2 c i y) • v y + c y • pD2 v i y := by
  have hc' : DifferentiableAt ℝ c y := hc.contDiffAt.differentiableAt (by intro h; rw [h] at hn₁; norm_num at hn₁)
  have hv' : DifferentiableAt ℝ v y := hv.contDiffAt.differentiableAt (by intro h; rw [h] at hn₂; norm_num at hn₂)
  have h1 := hc'.hasFDerivAt.smul hv'.hasFDerivAt
  have h2 := congr_arg (fun L => L (basisVec2 i)) h1.fderiv
  rw [show (fun z => c z • v z) = c • v from rfl]
  simpa [partialDeriv2, pD2, add_comm] using h2

private lemma pD2_add_all {n₁ n₂ : WithTop ℕ∞} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    {u v : E2 → E3} (hu : ContDiff ℝ n₁ u) (hv : ContDiff ℝ n₂ v) (y : E2) (i : Fin 2) :
    pD2 (fun z => u z + v z) i y = pD2 u i y + pD2 v i y := by
  have hu' : DifferentiableAt ℝ u y := hu.contDiffAt.differentiableAt (by intro h; rw [h] at hn₁; norm_num at hn₁)
  have hv' : DifferentiableAt ℝ v y := hv.contDiffAt.differentiableAt (by intro h; rw [h] at hn₂; norm_num at hn₂)
  have h1 := hu'.hasFDerivAt.add hv'.hasFDerivAt
  have h2 := congr_arg (fun L => L (basisVec2 i)) h1.fderiv
  rw [show (fun z => u z + v z) = u + v from rfl]
  simpa [pD2] using h2

private lemma partialDeriv2_mul_all {n₁ n₂ : WithTop ℕ∞} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    {u v : E2 → ℝ} (hu : ContDiff ℝ n₁ u) (hv : ContDiff ℝ n₂ v) (y : E2) (i : Fin 2) :
    partialDeriv2 (fun z => u z * v z) i y =
      partialDeriv2 u i y * v y + u y * partialDeriv2 v i y := by
  have hu' : DifferentiableAt ℝ u y := hu.contDiffAt.differentiableAt (by intro h; rw [h] at hn₁; norm_num at hn₁)
  have hv' : DifferentiableAt ℝ v y := hv.contDiffAt.differentiableAt (by intro h; rw [h] at hn₂; norm_num at hn₂)
  have h1 := hu'.hasFDerivAt.mul hv'.hasFDerivAt
  have h2 := congr_arg (fun L => L (basisVec2 i)) h1.fderiv
  rw [show (fun z => u z * v z) = u * v from rfl]
  simpa [partialDeriv2, smul_eq_mul, mul_comm, add_comm] using h2

private lemma partialDeriv2_add_all {n₁ n₂ : WithTop ℕ∞} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    {u v : E2 → ℝ} (hu : ContDiff ℝ n₁ u) (hv : ContDiff ℝ n₂ v) (y : E2) (i : Fin 2) :
    partialDeriv2 (fun z => u z + v z) i y = partialDeriv2 u i y + partialDeriv2 v i y := by
  have hu' : DifferentiableAt ℝ u y := hu.contDiffAt.differentiableAt (by intro h; rw [h] at hn₁; norm_num at hn₁)
  have hv' : DifferentiableAt ℝ v y := hv.contDiffAt.differentiableAt (by intro h; rw [h] at hn₂; norm_num at hn₂)
  have h1 := hu'.hasFDerivAt.add hv'.hasFDerivAt
  have h2 := congr_arg (fun L => L (basisVec2 i)) h1.fderiv
  rw [show (fun z => u z + v z) = u + v from rfl]
  simpa [partialDeriv2] using h2

private lemma partialDeriv2_sub_all {n₁ n₂ : WithTop ℕ∞} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    {u v : E2 → ℝ} (hu : ContDiff ℝ n₁ u) (hv : ContDiff ℝ n₂ v) (y : E2) (i : Fin 2) :
    partialDeriv2 (fun z => u z - v z) i y = partialDeriv2 u i y - partialDeriv2 v i y := by
  have hu' : DifferentiableAt ℝ u y := hu.contDiffAt.differentiableAt (by intro h; rw [h] at hn₁; norm_num at hn₁)
  have hv' : DifferentiableAt ℝ v y := hv.contDiffAt.differentiableAt (by intro h; rw [h] at hn₂; norm_num at hn₂)
  have h1 := hu'.hasFDerivAt.sub hv'.hasFDerivAt
  have h2 := congr_arg (fun L => L (basisVec2 i)) h1.fderiv
  rw [show (fun z => u z - v z) = u - v from rfl]
  simpa [partialDeriv2] using h2

private lemma partialDeriv2_neg_all {n : WithTop ℕ∞} (hn : 1 ≤ n)
    {u : E2 → ℝ} (hu : ContDiff ℝ n u) (y : E2) (i : Fin 2) :
    partialDeriv2 (fun z => -u z) i y = -partialDeriv2 u i y := by
  have hu' : DifferentiableAt ℝ u y := hu.contDiffAt.differentiableAt (by intro h; rw [h] at hn; norm_num at hn)
  have h1 := hu'.hasFDerivAt.neg
  have h2 := congr_arg (fun L => L (basisVec2 i)) h1.fderiv
  rw [show (fun z => -u z) = -u from rfl]
  simpa [partialDeriv2] using h2

/-- Convert a pair `(a, b) : ℝ × ℝ` to `E2`. -/
private noncomputable def mkE2 (a b : ℝ) : E2 :=
  a • basisVec2 0 + b • basisVec2 1

private lemma mkE2_apply_0 (a b : ℝ) : (mkE2 a b) 0 = a := by simp [mkE2, basisVec2]
private lemma mkE2_apply_1 (a b : ℝ) : (mkE2 a b) 1 = b := by simp [mkE2, basisVec2]

private lemma continuous_mkE2 : Continuous (fun p : ℝ × ℝ => mkE2 p.1 p.2) :=
  (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)

private lemma hasDerivAt_mkE2_fst {P : E2 → ℝ} (hP : ContDiff ℝ 1 P) (a b : ℝ) :
    HasDerivAt (fun x : ℝ => P (mkE2 x b)) (partialDeriv2 P 0 (mkE2 a b)) a := by
  have hγ : HasDerivAt (fun x : ℝ => mkE2 x b) (basisVec2 0) a := by
    have h := ((hasDerivAt_id a).smul_const (basisVec2 0)).add_const (b • basisVec2 1)
    rwa [one_smul] at h
  exact (hP.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt a hγ

private lemma hasDerivAt_mkE2_snd {P : E2 → ℝ} (hP : ContDiff ℝ 1 P) (a b : ℝ) :
    HasDerivAt (fun y : ℝ => P (mkE2 a y)) (partialDeriv2 P 1 (mkE2 a b)) b := by
  have hγ : HasDerivAt (fun y : ℝ => mkE2 a y) (basisVec2 1) b := by
    have h := ((hasDerivAt_id b).smul_const (basisVec2 1)).const_add (a • basisVec2 0)
    rwa [one_smul] at h
  exact (hP.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt b hγ

/-- Green / Divergence theorem on `[-R, R]²` for any `C¹` vector field `(P₀, P₁)` on `E2`,
bounded by `C / (1 + x² + y²)`. -/
private lemma abs_square_integral_div_le
    {P₀ P₁ : E2 → ℝ} (hP₀ : ContDiff ℝ 1 P₀) (hP₁ : ContDiff ℝ 1 P₁)
    {C : ℝ} (hC : 0 ≤ C)
    (hb0 : ∀ y : E2, |P₀ y| ≤ C / (1 + (y 0) ^ 2 + (y 1) ^ 2))
    (hb1 : ∀ y : E2, |P₁ y| ≤ C / (1 + (y 0) ^ 2 + (y 1) ^ 2))
    {R : ℝ} (hR : 0 ≤ R) :
    |∫ b in (-R)..R, ∫ a in (-R)..R,
      (partialDeriv2 P₀ 0 (mkE2 a b) + partialDeriv2 P₁ 1 (mkE2 a b))| ≤
      8 * C * R / (1 + R ^ 2) := by
  have hcont0 : Continuous (fun p : ℝ × ℝ => partialDeriv2 P₀ 0 (mkE2 p.1 p.2)) :=
    (contDiff_pD2_scalar (m := 0) (by norm_num) hP₀ 0).continuous.comp continuous_mkE2
  have hcont1 : Continuous (fun p : ℝ × ℝ => partialDeriv2 P₁ 1 (mkE2 p.1 p.2)) :=
    (contDiff_pD2_scalar (m := 0) (by norm_num) hP₁ 1).continuous.comp continuous_mkE2
  have hsplit : (∫ b in (-R)..R, ∫ a in (-R)..R,
        (partialDeriv2 P₀ 0 (mkE2 a b) + partialDeriv2 P₁ 1 (mkE2 a b))) =
      (∫ b in (-R)..R, ∫ a in (-R)..R, partialDeriv2 P₀ 0 (mkE2 a b)) +
      (∫ b in (-R)..R, ∫ a in (-R)..R, partialDeriv2 P₁ 1 (mkE2 a b)) := by
    have hinner : ∀ b : ℝ,
        (∫ a in (-R)..R, (partialDeriv2 P₀ 0 (mkE2 a b) + partialDeriv2 P₁ 1 (mkE2 a b))) =
        (∫ a in (-R)..R, partialDeriv2 P₀ 0 (mkE2 a b)) +
        (∫ a in (-R)..R, partialDeriv2 P₁ 1 (mkE2 a b)) := by
      intro b
      exact intervalIntegral.integral_add
        ((hcont0.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
        ((hcont1.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
    simp_rw [hinner]
    have hI0_cont : Continuous (fun b : ℝ => ∫ a in (-R)..R, partialDeriv2 P₀ 0 (mkE2 a b)) := by
      have hftc : ∀ b : ℝ, ∫ a in (-R)..R, partialDeriv2 P₀ 0 (mkE2 a b) =
          P₀ (mkE2 R b) - P₀ (mkE2 (-R) b) := fun b =>
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun a _ => hasDerivAt_mkE2_fst hP₀ a b)
          ((hcont0.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
      simp_rw [hftc]
      exact (hP₀.continuous.comp (continuous_mkE2.comp (continuous_const.prodMk continuous_id))).sub
        (hP₀.continuous.comp (continuous_mkE2.comp (continuous_const.prodMk continuous_id)))
    have hI1_cont : Continuous (fun b : ℝ => ∫ a in (-R)..R, partialDeriv2 P₁ 1 (mkE2 a b)) := by
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun b a => partialDeriv2 P₁ 1 (mkE2 a b)) (hcont1.comp continuous_swap) (-R) R
    exact intervalIntegral.integral_add (hI0_cont.intervalIntegrable _ _) (hI1_cont.intervalIntegrable _ _)
  have hterm0 : ∫ b in (-R)..R, ∫ a in (-R)..R, partialDeriv2 P₀ 0 (mkE2 a b) =
      ∫ b in (-R)..R, (P₀ (mkE2 R b) - P₀ (mkE2 (-R) b)) := by
    refine intervalIntegral.integral_congr fun b _ => ?_
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun a _ => hasDerivAt_mkE2_fst hP₀ a b)
      ((hcont0.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
  have hterm1 : ∫ b in (-R)..R, ∫ a in (-R)..R, partialDeriv2 P₁ 1 (mkE2 a b) =
      ∫ a in (-R)..R, (P₁ (mkE2 a R) - P₁ (mkE2 a (-R))) := by
    have hswap : (∫ b in (-R)..R, ∫ a in (-R)..R, partialDeriv2 P₁ 1 (mkE2 a b)) =
        ∫ a in (-R)..R, ∫ b in (-R)..R, partialDeriv2 P₁ 1 (mkE2 a b) := by
      have hint : IntegrableOn (Function.uncurry fun b a => partialDeriv2 P₁ 1 (mkE2 a b))
          (Set.uIoc (-R) R ×ˢ Set.uIoc (-R) R) := by
        have hc : Continuous (Function.uncurry fun b a => partialDeriv2 P₁ 1 (mkE2 a b)) :=
          hcont1.comp continuous_swap
        exact (hc.continuousOn.integrableOn_compact
          (isCompact_uIcc.prod isCompact_uIcc)).mono_set
          (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
      exact MeasureTheory.intervalIntegral_intervalIntegral_swap hint
    rw [hswap]
    refine intervalIntegral.integral_congr fun a _ => ?_
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun b _ => hasDerivAt_mkE2_snd hP₁ a b)
      ((hcont1.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
  have hbd0 : |∫ b in (-R)..R, (P₀ (mkE2 R b) - P₀ (mkE2 (-R) b))| ≤ 4 * C * R / (1 + R ^ 2) := by
    have hle : ∀ b ∈ Set.uIoc (-R) R, ‖P₀ (mkE2 R b) - P₀ (mkE2 (-R) b)‖ ≤ 2 * C / (1 + R ^ 2) := by
      intro b _
      rw [Real.norm_eq_abs]
      have h1 := hb0 (mkE2 R b)
      have h2 := hb0 (mkE2 (-R) b)
      rw [mkE2_apply_0, mkE2_apply_1] at h1 h2
      have hd1 : 1 + R ^ 2 ≤ 1 + R ^ 2 + b ^ 2 := by nlinarith [sq_nonneg b]
      have hd2 : 1 + R ^ 2 ≤ 1 + (-R) ^ 2 + b ^ 2 := by nlinarith [sq_nonneg b]
      have hden_pos : 0 < 1 + R ^ 2 := by positivity
      have h1' : |P₀ (mkE2 R b)| ≤ C / (1 + R ^ 2) :=
        le_trans h1 (div_le_div_of_nonneg_left hC hden_pos hd1)
      have h2' : |P₀ (mkE2 (-R) b)| ≤ C / (1 + R ^ 2) :=
        le_trans h2 (div_le_div_of_nonneg_left hC hden_pos hd2)
      have htri := abs_sub (P₀ (mkE2 R b)) (P₀ (mkE2 (-R) b))
      have hadd : C / (1 + R ^ 2) + C / (1 + R ^ 2) = 2 * C / (1 + R ^ 2) := by ring
      linarith
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hle
    rw [Real.norm_eq_abs] at hnorm
    have habs : |R - -R| = 2 * R := by rw [sub_neg_eq_add, ← two_mul, abs_of_nonneg (by linarith)]
    rw [habs] at hnorm
    calc |∫ b in (-R)..R, (P₀ (mkE2 R b) - P₀ (mkE2 (-R) b))|
        ≤ 2 * C / (1 + R ^ 2) * (2 * R) := hnorm
      _ = 4 * C * R / (1 + R ^ 2) := by ring
  have hbd1 : |∫ a in (-R)..R, (P₁ (mkE2 a R) - P₁ (mkE2 a (-R)))| ≤ 4 * C * R / (1 + R ^ 2) := by
    have hle : ∀ a ∈ Set.uIoc (-R) R, ‖P₁ (mkE2 a R) - P₁ (mkE2 a (-R))‖ ≤ 2 * C / (1 + R ^ 2) := by
      intro a _
      rw [Real.norm_eq_abs]
      have h1 := hb1 (mkE2 a R)
      have h2 := hb1 (mkE2 a (-R))
      rw [mkE2_apply_0, mkE2_apply_1] at h1 h2
      have hd1 : 1 + R ^ 2 ≤ 1 + a ^ 2 + R ^ 2 := by nlinarith [sq_nonneg a]
      have hd2 : 1 + R ^ 2 ≤ 1 + a ^ 2 + (-R) ^ 2 := by nlinarith [sq_nonneg a]
      have hden_pos : 0 < 1 + R ^ 2 := by positivity
      have h1' : |P₁ (mkE2 a R)| ≤ C / (1 + R ^ 2) :=
        le_trans h1 (div_le_div_of_nonneg_left hC hden_pos hd1)
      have h2' : |P₁ (mkE2 a (-R))| ≤ C / (1 + R ^ 2) :=
        le_trans h2 (div_le_div_of_nonneg_left hC hden_pos hd2)
      have htri := abs_sub (P₁ (mkE2 a R)) (P₁ (mkE2 a (-R)))
      have hadd : C / (1 + R ^ 2) + C / (1 + R ^ 2) = 2 * C / (1 + R ^ 2) := by ring
      linarith
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hle
    rw [Real.norm_eq_abs] at hnorm
    have habs : |R - -R| = 2 * R := by rw [sub_neg_eq_add, ← two_mul, abs_of_nonneg (by linarith)]
    rw [habs] at hnorm
    calc |∫ a in (-R)..R, (P₁ (mkE2 a R) - P₁ (mkE2 a (-R)))|
        ≤ 2 * C / (1 + R ^ 2) * (2 * R) := hnorm
      _ = 4 * C * R / (1 + R ^ 2) := by ring
  rw [hsplit, hterm0, hterm1]
  have htri := abs_add_le (∫ b in (-R)..R, (P₀ (mkE2 R b) - P₀ (mkE2 (-R) b)))
    (∫ a in (-R)..R, (P₁ (mkE2 a R) - P₁ (mkE2 a (-R))))
  have hadd : 4 * C * R / (1 + R ^ 2) + 4 * C * R / (1 + R ^ 2) = 8 * C * R / (1 + R ^ 2) := by ring
  linarith

private lemma square_integral_mono
    {φ : ℝ × ℝ → ℝ} (hcont : Continuous φ) (hnn : ∀ x y : ℝ, 0 ≤ φ (x, y))
    {R₀ R : ℝ} (hR₀ : 0 ≤ R₀) (hle : R₀ ≤ R) :
    (∫ b in (-R₀)..R₀, ∫ a in (-R₀)..R₀, φ (a, b)) ≤
      ∫ b in (-R)..R, ∫ a in (-R)..R, φ (a, b) := by
  have hint_a : ∀ b u v : ℝ, IntervalIntegrable (fun a => φ (a, b)) volume u v := fun b u v =>
    (hcont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable u v
  have hinner_mono : ∀ b : ℝ, (∫ a in (-R₀)..R₀, φ (a, b)) ≤ ∫ a in (-R)..R, φ (a, b) := by
    intro b
    have h1 := intervalIntegral.integral_add_adjacent_intervals (hint_a b (-R) (-R₀)) (hint_a b (-R₀) R₀)
    have h2 := intervalIntegral.integral_add_adjacent_intervals (hint_a b (-R) R₀) (hint_a b R₀ R)
    have hnn1 : 0 ≤ ∫ a in (-R)..(-R₀), φ (a, b) :=
      intervalIntegral.integral_nonneg (by linarith) (fun a _ => hnn a b)
    have hnn2 : 0 ≤ ∫ a in R₀..R, φ (a, b) :=
      intervalIntegral.integral_nonneg hle (fun a _ => hnn a b)
    linarith
  have houter_cont : ∀ r : ℝ, Continuous (fun b : ℝ => ∫ a in (-r)..r, φ (a, b)) := fun r =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun b a => φ (a, b)) (hcont.comp continuous_swap) (-r) r
  have hstep1 : (∫ b in (-R₀)..R₀, ∫ a in (-R₀)..R₀, φ (a, b)) ≤
      ∫ b in (-R₀)..R₀, ∫ a in (-R)..R, φ (a, b) :=
    intervalIntegral.integral_mono_on (by linarith) ((houter_cont R₀).intervalIntegrable _ _)
      ((houter_cont R).intervalIntegrable _ _) (fun b _ => hinner_mono b)
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    ((houter_cont R).intervalIntegrable (μ := volume) (-R) (-R₀))
    ((houter_cont R).intervalIntegrable (μ := volume) (-R₀) R₀)
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    ((houter_cont R).intervalIntegrable (μ := volume) (-R) R₀)
    ((houter_cont R).intervalIntegrable (μ := volume) R₀ R)
  have hnn1 : 0 ≤ ∫ b in (-R)..(-R₀), ∫ a in (-R)..R, φ (a, b) :=
    intervalIntegral.integral_nonneg (by linarith) (fun b _ =>
      intervalIntegral.integral_nonneg (by linarith) (fun a _ => hnn a b))
  have hnn2 : 0 ≤ ∫ b in R₀..R, ∫ a in (-R)..R, φ (a, b) :=
    intervalIntegral.integral_nonneg hle (fun b _ =>
      intervalIntegral.integral_nonneg (by linarith) (fun a _ => hnn a b))
  linarith

private lemma eq_zero_of_square_integral_zero
    {φ : ℝ × ℝ → ℝ} (hcont : Continuous φ) (hnn : ∀ x y : ℝ, 0 ≤ φ (x, y))
    (hzero : ∀ R : ℝ, 0 ≤ R → (∫ b in (-R)..R, ∫ a in (-R)..R, φ (a, b)) = 0)
    (x₀ y₀ : ℝ) :
    φ (x₀, y₀) = 0 := by
  by_contra hne
  have hpos : 0 < φ (x₀, y₀) := lt_of_le_of_ne (hnn x₀ y₀) (Ne.symm hne)
  have hev : ∀ᶠ p : ℝ × ℝ in 𝓝 (x₀, y₀), φ (x₀, y₀) / 2 < φ p :=
    hcont.continuousAt.eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
  let r : ℝ := δ / 2
  have hr_pos : 0 < r := by dsimp only [r]; linarith
  let R : ℝ := |x₀| + |y₀| + r + 1
  have hR_pos : 0 ≤ R := by dsimp only [R]; positivity
  have hx_lo : -R ≤ x₀ - r := by dsimp only [R]; linarith [neg_abs_le x₀, abs_nonneg y₀]
  have hx_hi : x₀ + r ≤ R := by dsimp only [R]; linarith [le_abs_self x₀, abs_nonneg y₀]
  have hy_lo : -R ≤ y₀ - r := by dsimp only [R]; linarith [neg_abs_le y₀, abs_nonneg x₀]
  have hy_hi : y₀ + r ≤ R := by dsimp only [R]; linarith [le_abs_self y₀, abs_nonneg x₀]
  have hbox : ∀ a ∈ Set.Icc (x₀ - r) (x₀ + r), ∀ b ∈ Set.Icc (y₀ - r) (y₀ + r),
      φ (x₀, y₀) / 2 ≤ φ (a, b) := by
    intro a ha b hb
    have hd : dist (a, b) (x₀, y₀) < δ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have ha' : |a - x₀| ≤ r := abs_le.mpr ⟨by linarith [ha.1], by linarith [ha.2]⟩
      have hb' : |b - y₀| ≤ r := abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩
      have hmax : max |a - x₀| |b - y₀| ≤ r := max_le ha' hb'
      dsimp only [r] at hmax; linarith
    exact (hδ hd).le
  have hint_a : ∀ b u v : ℝ, IntervalIntegrable (fun a => φ (a, b)) volume u v := fun b u v =>
    (hcont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable u v
  have hinner_lb : ∀ b ∈ Set.Icc (y₀ - r) (y₀ + r),
      r * φ (x₀, y₀) ≤ ∫ a in (-R)..R, φ (a, b) := by
    intro b hb
    have h1 := intervalIntegral.integral_add_adjacent_intervals (hint_a b (-R) (x₀ - r)) (hint_a b (x₀ - r) (x₀ + r))
    have h2 := intervalIntegral.integral_add_adjacent_intervals (hint_a b (-R) (x₀ + r)) (hint_a b (x₀ + r) R)
    have hnn1 : 0 ≤ ∫ a in (-R)..(x₀ - r), φ (a, b) :=
      intervalIntegral.integral_nonneg hx_lo (fun a _ => hnn a b)
    have hnn2 : 0 ≤ ∫ a in (x₀ + r)..R, φ (a, b) :=
      intervalIntegral.integral_nonneg hx_hi (fun a _ => hnn a b)
    have hmid : r * φ (x₀, y₀) ≤ ∫ a in (x₀ - r)..(x₀ + r), φ (a, b) := by
      have hle := intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (hint_a b (x₀ - r) (x₀ + r)) (fun a ha => hbox a ha b hb)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle
      linarith
    linarith
  have houter_cont : Continuous (fun b : ℝ => ∫ a in (-R)..R, φ (a, b)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun b a => φ (a, b)) (hcont.comp continuous_swap) (-R) R
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (houter_cont.intervalIntegrable (μ := volume) (-R) (y₀ - r))
    (houter_cont.intervalIntegrable (μ := volume) (y₀ - r) (y₀ + r))
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (houter_cont.intervalIntegrable (μ := volume) (-R) (y₀ + r))
    (houter_cont.intervalIntegrable (μ := volume) (y₀ + r) R)
  have hnn1 : 0 ≤ ∫ b in (-R)..(y₀ - r), ∫ a in (-R)..R, φ (a, b) :=
    intervalIntegral.integral_nonneg hy_lo (fun b _ =>
      intervalIntegral.integral_nonneg (by linarith) (fun a _ => hnn a b))
  have hnn2 : 0 ≤ ∫ b in (y₀ + r)..R, ∫ a in (-R)..R, φ (a, b) :=
    intervalIntegral.integral_nonneg hy_hi (fun b _ =>
      intervalIntegral.integral_nonneg (by linarith) (fun a _ => hnn a b))
  have hmid : 2 * r * (r * φ (x₀, y₀)) ≤ ∫ b in (y₀ - r)..(y₀ + r), ∫ a in (-R)..R, φ (a, b) := by
    have hle := intervalIntegral.integral_mono_on (by linarith) (intervalIntegrable_const (μ := volume))
      (houter_cont.intervalIntegrable (μ := volume) (y₀ - r) (y₀ + r)) hinner_lb
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    linarith
  have hpos_int : 0 < 2 * r * (r * φ (x₀, y₀)) := by positivity
  linarith [hzero R hR_pos]

private lemma herglotz_div_alg_step
    (B00 B01 B10 B11 D00 D01 D10 D11 dD11_0 dD01_0 dD10_1 dD00_1
     X0 X1 dX0_0 dX1_0 dX0_1 dX1_1 G000 G001 G010 G011 G100 G101 G110 G111 h : ℝ)
    (hcod10 : dD11_0 - dD10_1 + (G100 * D01 + G101 * D11) - (G110 * D00 + G111 * D10) = 0)
    (hcod01 : dD00_1 - dD01_0 + (G010 * D00 + G011 * D10) - (G000 * D01 + G001 * D11) = 0)
    (hX00 : dX0_0 + (G000 * X0 + G001 * X1) = 1 - h * B00)
    (hX01 : dX1_0 + (G100 * X0 + G101 * X1) = 0 - h * B10)
    (hX10 : dX0_1 + (G010 * X0 + G011 * X1) = 0 - h * B01)
    (hX11 : dX1_1 + (G110 * X0 + G111 * X1) = 1 - h * B11)
    (hgs0 : G001 = G010) (hgs1 : G101 = G110) :
    (G000 + G101) * (D11 * X0 + (-D01) * X1) +
      (dD11_0 * X0 + D11 * dX0_0 + ((-dD01_0) * X1 + (-D01) * dX1_0)) +
    ((G010 + G111) * ((-D10) * X0 + D00 * X1) +
      ((-dD10_1) * X0 + (-D10) * dX0_1 + (dD00_1 * X1 + D00 * dX1_1))) =
    (D00 + D11) - h * ((D11 * B00 + (-D01) * B10) + ((-D10) * B01 + D00 * B11)) := by
  linear_combination X0 * hcod10 + X1 * hcod01 + D11 * hX00 - D01 * hX01 - D10 * hX10 + D00 * hX11

private lemma endomInChart_eq_toMatrix_self
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    (T : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p) (q : S2) :
    (endomInChart T q (extChartAt (𝓡 2) q q)).trace =
      LinearMap.trace ℝ (TangentSpace (𝓡 2) q) (T q).toLinearMap ∧
    (endomInChart T q (extChartAt (𝓡 2) q q)).det =
      LinearMap.det (T q).toLinearMap := by
  let eq := extChartAt (𝓡 2) q
  have hqt : eq q ∈ eq.target := eq.map_source (mem_extChartAt_source q)
  have hqsymm : eq.symm (eq q) = q := eq.left_inv (mem_extChartAt_source q)
  let dInv := mfderiv (𝓡 2) (𝓡 2) eq.symm (eq q)
  let dFwd := mfderiv (𝓡 2) (𝓡 2) eq (eq.symm (eq q))
  have hc1 := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓡 2) (x := q) hqt
  have hc2 := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := 𝓡 2) (x := q) hqt
  simp only [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] at hc1 hc2
  let eqv : E2 ≃ₗ[ℝ] TangentSpace (𝓡 2) (eq.symm (eq q)) :=
    { toFun := dInv, map_add' := map_add dInv, map_smul' := map_smul dInv, invFun := dFwd
      left_inv := fun w => congr_arg (fun f => f w) hc1
      right_inv := fun w => congr_arg (fun f => f w) hc2 }
  let b2 : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡 2) (eq.symm (eq q))) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map eqv
  have hmat : endomInChart T q (eq q) = LinearMap.toMatrix b2 b2 (T (eq.symm (eq q))).toLinearMap := by
    ext r c; simp only [endomInChart, LinearMap.toMatrix_apply, Matrix.of_apply, b2,
      Module.Basis.map_apply, Module.Basis.map_repr, LinearEquiv.trans_apply,
      OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
      basisVec2, ContinuousLinearMap.coe_coe]; rfl
  constructor
  · rw [hmat, ← LinearMap.trace_eq_matrix_trace ℝ b2, hqsymm]
  · rw [hmat, LinearMap.det_toMatrix, hqsymm]

private lemma endomInChart_sub_det_self
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    (T₁ T₂ : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p) (q : S2) :
    (endomInChart T₁ q (extChartAt (𝓡 2) q q) - endomInChart T₂ q (extChartAt (𝓡 2) q q)).det =
      LinearMap.det (T₁ q - T₂ q).toLinearMap := by
  let eq := extChartAt (𝓡 2) q
  have hqt : eq q ∈ eq.target := eq.map_source (mem_extChartAt_source q)
  have hqsymm : eq.symm (eq q) = q := eq.left_inv (mem_extChartAt_source q)
  let dInv := mfderiv (𝓡 2) (𝓡 2) eq.symm (eq q)
  let dFwd := mfderiv (𝓡 2) (𝓡 2) eq (eq.symm (eq q))
  have hc1 := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓡 2) (x := q) hqt
  have hc2 := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := 𝓡 2) (x := q) hqt
  simp only [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] at hc1 hc2
  let eqv : E2 ≃ₗ[ℝ] TangentSpace (𝓡 2) (eq.symm (eq q)) :=
    { toFun := dInv, map_add' := map_add dInv, map_smul' := map_smul dInv, invFun := dFwd
      left_inv := fun w => congr_arg (fun f => f w) hc1
      right_inv := fun w => congr_arg (fun f => f w) hc2 }
  let b2 : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡 2) (eq.symm (eq q))) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map eqv
  have hmat1 : endomInChart T₁ q (eq q) = LinearMap.toMatrix b2 b2 (T₁ (eq.symm (eq q))).toLinearMap := by
    ext r c; simp only [endomInChart, LinearMap.toMatrix_apply, Matrix.of_apply, b2,
      Module.Basis.map_apply, Module.Basis.map_repr, LinearEquiv.trans_apply,
      OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
      basisVec2, ContinuousLinearMap.coe_coe]; rfl
  have hmat2 : endomInChart T₂ q (eq q) = LinearMap.toMatrix b2 b2 (T₂ (eq.symm (eq q))).toLinearMap := by
    ext r c; simp only [endomInChart, LinearMap.toMatrix_apply, Matrix.of_apply, b2,
      Module.Basis.map_apply, Module.Basis.map_repr, LinearEquiv.trans_apply,
      OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
      basisVec2, ContinuousLinearMap.coe_coe]; rfl
  rw [hmat1, hmat2, ← map_sub, ← ContinuousLinearMap.toLinearMap_sub, LinearMap.det_toMatrix, hqsymm]

private lemma stereo_gauss_codazzi
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    (g gInv : E2 → Matrix (Fin 2) (Fin 2) ℝ) (Γ : Fin 2 → Fin 2 → Fin 2 → E2 → ℝ)
    (hdet_pos : ∀ y : E2, 0 < (g y).det)
    (hg_mul_inv : ∀ y : E2, g y * gInv y = 1)
    (hinv_mul_g : ∀ y : E2, gInv y * g y = 1)
    (G M : S2 → E3) (Tmat : E2 → Matrix (Fin 2) (Fin 2) ℝ)
    (hG : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 3 G) (hM : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 2 M)
    (hgG : ∀ y i j, g y i j = inner ℝ (pD2 (G ∘ stereo) i y) (pD2 (G ∘ stereo) j y))
    (hΓG : ∀ k i j y, Γ k i j y = ∑ l : Fin 2, gInv y k l * inner ℝ (pD2 (pD2 (G ∘ stereo) j) i y) (pD2 (G ∘ stereo) l y))
    (hMn : ∀ p, ‖M p‖ = 1)
    (hMo : ∀ p v, inner ℝ (M p) (mfderiv (𝓡 2) 𝓘(ℝ, E3) G p v) = 0)
    (hT_c1 : ∀ k j, ContDiff ℝ 1 (fun y => Tmat y k j))
    (hW : ∀ y j, pD2 (M ∘ stereo) j y = ∑ k : Fin 2, Tmat y k j • pD2 (G ∘ stereo) k y) :
    (∀ y i j, pD2 (pD2 (G ∘ stereo) j) i y =
      (∑ k : Fin 2, Γ k i j y • pD2 (G ∘ stereo) k y) +
      (inner ℝ (pD2 (pD2 (G ∘ stereo) j) i y) (M (stereo y))) • M (stereo y)) ∧
    (∀ y k i j, partialDeriv2 (fun z => Tmat z k j) i y + ∑ l : Fin 2, Γ k i l y * Tmat y l j =
      partialDeriv2 (fun z => Tmat z k i) j y + ∑ l : Fin 2, Γ k j l y * Tmat y l i) := by
  have hGc : ContDiff ℝ 3 (G ∘ stereo) := contMDiff_iff_contDiff.mp (hG.comp (contMDiff_stereo.of_le (WithTop.coe_le_coe.mpr le_top)))
  have hMc : ContDiff ℝ 2 (M ∘ stereo) := contMDiff_iff_contDiff.mp (hM.comp (contMDiff_stereo.of_le (WithTop.coe_le_coe.mpr le_top)))
  have hG1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 G := hG.of_le (by norm_num)
  have hd_st : ∀ (y : E2) (v : E2), fderiv ℝ (G ∘ stereo) y v =
      mfderiv (𝓡 2) 𝓘(ℝ, E3) G (stereo y) (mfderiv 𝓘(ℝ, E2) (𝓡 2) stereo y v) := by
    intro y v
    have h1 : MDifferentiableAt (𝓡 2) 𝓘(ℝ, E3) G (stereo y) := (hG1 _).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt 𝓘(ℝ, E2) (𝓡 2) stereo y := (contMDiff_stereo y).mdifferentiableAt (by simp)
    have hc := congr_arg (fun T => T v) (mfderiv_comp y h1 h2)
    have hmf : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E3) (G ∘ stereo) y = fderiv ℝ (G ∘ stereo) y := mfderiv_eq_fderiv
    rw [hmf] at hc; exact hc
  have hgauss : ∀ y i j, pD2 (pD2 (G ∘ stereo) j) i y =
      (∑ k : Fin 2, Γ k i j y • pD2 (G ∘ stereo) k y) +
      (inner ℝ (pD2 (pD2 (G ∘ stereo) j) i y) (M (stereo y))) • M (stereo y) := by
    intro y i j
    have hnf : ∀ k : Fin 2, inner ℝ (M (stereo y)) (pD2 (G ∘ stereo) k y) = 0 := by
      intro k; simp only [pD2]; rw [hd_st y (basisVec2 k)]; exact hMo _ _
    have hdet' : 0 < g y 0 0 * g y 1 1 - g y 0 1 * g y 1 0 := by
      have := hdet_pos y; rwa [Matrix.det_fin_two] at this
    have hdec := decomp_E3_basis (fun k => pD2 (G ∘ stereo) k y) (M (stereo y)) (g y) (gInv y)
      (hgG y) (hg_mul_inv y) hdet' (hMn (stereo y)) hnf (pD2 (pD2 (G ∘ stereo) j) i y)
    conv_lhs => rw [hdec]
    congr 1; refine Finset.sum_congr rfl fun k _ => ?_
    rw [hΓG k i j y]
  refine ⟨hgauss, fun y k i j => ?_⟩
  have hdn : ∀ a b : Fin 2, ∃ cN : ℝ, pD2 (pD2 (M ∘ stereo) b) a y =
      (∑ m : Fin 2, (partialDeriv2 (fun z => Tmat z m b) a y +
        ∑ l : Fin 2, Γ m a l y * Tmat y l b) • pD2 (G ∘ stereo) m y) +
      cN • M (stereo y) := by
    intro a b
    have heq : pD2 (M ∘ stereo) b = fun z => Tmat z 0 b • pD2 (G ∘ stereo) 0 z +
        Tmat z 1 b • pD2 (G ∘ stereo) 1 z := by
      ext z; rw [hW z b, Fin.sum_univ_two]
    rw [heq]
    have ht0 : ContDiff ℝ 1 (fun z => Tmat z 0 b • pD2 (G ∘ stereo) 0 z) :=
      (hT_c1 0 b).smul (contDiff_pD2 (m := 1) (by norm_num) hGc 0)
    have ht1 : ContDiff ℝ 1 (fun z => Tmat z 1 b • pD2 (G ∘ stereo) 1 z) :=
      (hT_c1 1 b).smul (contDiff_pD2 (m := 1) (by norm_num) hGc 1)
    rw [pD2_add_all (by norm_num) (by norm_num) ht0 ht1 y a,
      pD2_smul_all (by norm_num) (by norm_num) (hT_c1 0 b) (contDiff_pD2 (m := 1) (by norm_num) hGc 0) y a,
      pD2_smul_all (by norm_num) (by norm_num) (hT_c1 1 b) (contDiff_pD2 (m := 1) (by norm_num) hGc 1) y a,
      hgauss y a 0, hgauss y a 1]
    refine ⟨Tmat y 0 b * inner ℝ (pD2 (pD2 (G ∘ stereo) 0) a y) (M (stereo y)) +
      Tmat y 1 b * inner ℝ (pD2 (pD2 (G ∘ stereo) 1) a y) (M (stereo y)), ?_⟩
    simp only [Fin.sum_univ_two, smul_add, smul_smul, add_smul]
    module
  obtain ⟨c1, hc1⟩ := hdn i j
  obtain ⟨c2, hc2⟩ := hdn j i
  have hcomm := pD2_comm (by norm_num) hMc y i j
  rw [hc1, hc2] at hcomm
  have hnf : ∀ m : Fin 2, inner ℝ (M (stereo y)) (pD2 (G ∘ stereo) m y) = 0 := by
    intro m; simp only [pD2]; rw [hd_st y (basisVec2 m)]; exact hMo _ _
  exact unique_E3_basis_coeff (fun m => pD2 (G ∘ stereo) m y) (M (stereo y)) (g y) (gInv y)
    (hgG y) (hinv_mul_g y) hnf _ _ c1 c2 hcomm k

private lemma herglotz_W_vec_bound
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    (F N : S2 → E3) (B B' : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    (x₀ : E3) (h : S2 → ℝ)
    (hF_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 F)
    (hF_iso : ∀ (p : S2) (u v : TangentSpace (𝓡 2) p),
      inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = inner ℝ u v)
    (hN_norm : ∀ p : S2, ‖N p‖ = 1)
    (hN_orth : ∀ (p : S2) (v : TangentSpace (𝓡 2) p), inner ℝ (N p) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = 0)
    (M_B M_B' R_K : ℝ) (hMB_nn : 0 ≤ M_B) (hMB'_nn : 0 ≤ M_B')
    (hMB : ∀ (p : S2) (v : TangentSpace (𝓡 2) p), ‖B p v‖ ≤ M_B * ‖v‖)
    (hMB' : ∀ (p : S2) (v : TangentSpace (𝓡 2) p), ‖B' p v‖ ≤ M_B' * ‖v‖)
    (hRK : ∀ p : S2, ‖F p - x₀‖ ≤ R_K)
    (y : E2) (b : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡 2) (stereo y)))
    (hbi : ∀ i : Fin 2, b i = mfderiv 𝓘(ℝ, E2) (𝓡 2) stereo y (basisVec2 i))
    (Bmat B'mat : Matrix (Fin 2) (Fin 2) ℝ)
    (hBe : Bmat = LinearMap.toMatrix b b (B (stereo y)).toLinearMap)
    (hB'e : B'mat = LinearMap.toMatrix b b (B' (stereo y)).toLinearMap)
    (X0 X1 : ℝ)
    (hdec : F (stereo y) - x₀ = (X0 • pD2 (F ∘ stereo) 0 y + X1 • pD2 (F ∘ stereo) 1 y) + h (stereo y) • N (stereo y)) :
    let Dmat := B'mat - Bmat
    let tildeD := Dmat.trace • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Dmat
    ‖(tildeD 0 0 * X0 + tildeD 0 1 * X1) • pD2 (F ∘ stereo) 0 y +
      (tildeD 1 0 * X0 + tildeD 1 1 * X1) • pD2 (F ∘ stereo) 1 y‖ ≤ 3 * (M_B' + M_B) * R_K := by
  intro Dmat tildeD
  let p := stereo y
  let dF : TangentSpace (𝓡 2) p →L[ℝ] E3 := mfderiv (𝓡 2) 𝓘(ℝ, E3) F p
  have hd_st : ∀ v : E2, fderiv ℝ (F ∘ stereo) y v = dF (mfderiv 𝓘(ℝ, E2) (𝓡 2) stereo y v) := by
    intro v
    have h1 : MDifferentiableAt (𝓡 2) 𝓘(ℝ, E3) F p := (hF_c1 _).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt 𝓘(ℝ, E2) (𝓡 2) stereo y := (contMDiff_stereo y).mdifferentiableAt (by simp)
    have hc := congr_arg (fun T => T v) (mfderiv_comp y h1 h2)
    have hmf : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E3) (F ∘ stereo) y = fderiv ℝ (F ∘ stereo) y := mfderiv_eq_fderiv
    rw [hmf] at hc; exact hc
  let u_tan : TangentSpace (𝓡 2) p := X0 • b 0 + X1 • b 1
  have hFu_tan : dF u_tan = X0 • pD2 (F ∘ stereo) 0 y + X1 • pD2 (F ∘ stereo) 1 y := by
    rw [map_add, map_smul, map_smul, hbi 0, hbi 1, ← hd_st (basisVec2 0), ← hd_st (basisVec2 1)]
    rfl
  have hu_norm : ‖u_tan‖ ≤ R_K := by
    have hsq : ‖u_tan‖ ^ 2 ≤ ‖F p - x₀‖ ^ 2 := by
      have h1 : ‖u_tan‖ ^ 2 = ‖dF u_tan‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
        exact (hF_iso p u_tan u_tan).symm
      rw [h1, hFu_tan]
      have horth : inner ℝ (X0 • pD2 (F ∘ stereo) 0 y + X1 • pD2 (F ∘ stereo) 1 y) (N p) = 0 := by
        rw [inner_add_left, inner_smul_left, inner_smul_left, real_inner_comm (N p), real_inner_comm (N p)]
        have h0 : inner ℝ (N p) (pD2 (F ∘ stereo) 0 y) = 0 := by
          simp only [pD2]; rw [hd_st (basisVec2 0)]; exact hN_orth p _
        have h1' : inner ℝ (N p) (pD2 (F ∘ stereo) 1 y) = 0 := by
          simp only [pD2]; rw [hd_st (basisVec2 1)]; exact hN_orth p _
        rw [h0, h1']; simp
      have hpyth : ‖F p - x₀‖ ^ 2 = ‖X0 • pD2 (F ∘ stereo) 0 y + X1 • pD2 (F ∘ stereo) 1 y‖ ^ 2 + (h p) ^ 2 := by
        set v : E3 := X0 • pD2 (F ∘ stereo) 0 y + X1 • pD2 (F ∘ stereo) 1 y
        have hdec' : F p - x₀ = v + h p • N p := hdec
        rw [hdec', norm_add_sq_real, norm_smul, Real.norm_eq_abs, hN_norm p, mul_one,
          inner_smul_right, horth, mul_zero, mul_zero, add_zero, sq_abs]
      nlinarith only [hpyth, sq_nonneg (h p)]
    have hmax : ‖F p - x₀‖ ≤ R_K := hRK p
    nlinarith only [hsq, hmax, norm_nonneg u_tan, norm_nonneg (F p - x₀)]
  let D_op : TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p := B' p - B p
  let tildeD_op : TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p :=
    Dmat.trace • ContinuousLinearMap.id ℝ (TangentSpace (𝓡 2) p) - D_op
  have hD_mat : Dmat = LinearMap.toMatrix b b D_op.toLinearMap := by
    dsimp only [Dmat, D_op]; rw [hB'e, hBe, ← map_sub, ← ContinuousLinearMap.toLinearMap_sub]
  have ht_mat : tildeD = LinearMap.toMatrix b b tildeD_op.toLinearMap := by
    have hlin : tildeD_op.toLinearMap = Dmat.trace • LinearMap.id - D_op.toLinearMap := by
      ext v; rfl
    rw [hlin, map_sub, map_smul, LinearMap.toMatrix_id, ← hD_mat]
  have htilde_apply : dF (tildeD_op u_tan) =
      (tildeD 0 0 * X0 + tildeD 0 1 * X1) • pD2 (F ∘ stereo) 0 y +
      (tildeD 1 0 * X0 + tildeD 1 1 * X1) • pD2 (F ∘ stereo) 1 y := by
    have htu : tildeD_op u_tan = (tildeD 0 0 * X0 + tildeD 0 1 * X1) • b 0 +
        (tildeD 1 0 * X0 + tildeD 1 1 * X1) • b 1 := by
      have hcomp : ∀ j : Fin 2, tildeD_op (b j) = tildeD 0 j • b 0 + tildeD 1 j • b 1 := by
        intro j
        rw [ht_mat, ← b.sum_repr (tildeD_op (b j)), Fin.sum_univ_two]
        simp [LinearMap.toMatrix_apply]
      dsimp only [u_tan]
      rw [map_add, map_smul, map_smul, hcomp 0, hcomp 1]
      simp only [smul_add, smul_smul, add_smul]
      module
    rw [htu, map_add, map_smul, map_smul, hbi 0, hbi 1, ← hd_st (basisVec2 0), ← hd_st (basisVec2 1)]
    rfl
  rw [← htilde_apply]
  have hiso_n : ‖dF (tildeD_op u_tan)‖ = ‖tildeD_op u_tan‖ := by
    have h1 : inner ℝ (dF (tildeD_op u_tan)) (dF (tildeD_op u_tan)) = inner ℝ (tildeD_op u_tan) (tildeD_op u_tan) :=
      hF_iso p (tildeD_op u_tan) (tildeD_op u_tan)
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
    nlinarith only [h1, norm_nonneg (dF (tildeD_op u_tan)), norm_nonneg (tildeD_op u_tan)]
  rw [hiso_n]
  have hD_bound : ∀ v : TangentSpace (𝓡 2) p, ‖D_op v‖ ≤ (M_B' + M_B) * ‖v‖ := fun v => by
    calc ‖B' p v - B p v‖ ≤ ‖B' p v‖ + ‖B p v‖ := norm_sub_le _ _
      _ ≤ M_B' * ‖v‖ + M_B * ‖v‖ := add_le_add (hMB' p v) (hMB p v)
      _ = (M_B' + M_B) * ‖v‖ := by ring
  have htr_bound : |Dmat.trace| ≤ 2 * (M_B' + M_B) := by
    letI : FiniteDimensional ℝ (TangentSpace (𝓡 2) p) := inferInstanceAs (FiniteDimensional ℝ E2)
    have hfin : Module.finrank ℝ (TangentSpace (𝓡 2) p) = 2 := by
      show Module.finrank ℝ E2 = 2; simp [E2]
    let ob : OrthonormalBasis (Fin 2) ℝ (TangentSpace (𝓡 2) p) :=
      (stdOrthonormalBasis ℝ (TangentSpace (𝓡 2) p)).reindex (finCongr hfin)
    have htr_eq : Dmat.trace = inner ℝ (ob 0) (D_op (ob 0)) + inner ℝ (ob 1) (D_op (ob 1)) := by
      rw [hD_mat, ← LinearMap.trace_eq_matrix_trace ℝ b,
        LinearMap.trace_eq_matrix_trace ℝ ob.toBasis, Matrix.trace, Fin.sum_univ_two]
      simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
        OrthonormalBasis.coe_toBasis_repr_apply, ContinuousLinearMap.coe_coe,
        OrthonormalBasis.repr_apply_apply]
    rw [htr_eq]
    have hi : ∀ i : Fin 2, |inner ℝ (ob i) (D_op (ob i))| ≤ M_B' + M_B := fun i => by
      calc |inner ℝ (ob i) (D_op (ob i))| ≤ ‖ob i‖ * ‖D_op (ob i)‖ := abs_real_inner_le_norm _ _
        _ = ‖D_op (ob i)‖ := by rw [ob.orthonormal.1 i, one_mul]
        _ ≤ (M_B' + M_B) * ‖ob i‖ := hD_bound (ob i)
        _ = M_B' + M_B := by rw [ob.orthonormal.1 i, mul_one]
    have htri := abs_add_le (inner ℝ (ob 0) (D_op (ob 0))) (inner ℝ (ob 1) (D_op (ob 1)))
    linarith [hi 0, hi 1]
  calc ‖tildeD_op u_tan‖
      = ‖Dmat.trace • u_tan - D_op u_tan‖ := rfl
    _ ≤ ‖Dmat.trace • u_tan‖ + ‖D_op u_tan‖ := norm_sub_le _ _
    _ = |Dmat.trace| * ‖u_tan‖ + ‖D_op u_tan‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ 2 * (M_B' + M_B) * ‖u_tan‖ + (M_B' + M_B) * ‖u_tan‖ :=
        add_le_add (mul_le_mul_of_nonneg_right htr_bound (norm_nonneg _)) (hD_bound u_tan)
    _ = 3 * (M_B' + M_B) * ‖u_tan‖ := by ring
    _ ≤ 3 * (M_B' + M_B) * R_K := mul_le_mul_of_nonneg_left hu_norm (by positivity)

private lemma herglotz_assemble_square_bound
    {P₀ P₁ : E2 → ℝ} {s trMat negDetMat trCh negDetCh : E2 → ℝ} {hS : E2 → ℝ} {C_P : ℝ}
    (hP₀ : ContDiff ℝ 1 P₀) (hP₁ : ContDiff ℝ 1 P₁) (hCP_nn : 0 ≤ C_P)
    (hP0_bd : ∀ y : E2, |P₀ y| ≤ C_P / (1 + (y 0) ^ 2 + (y 1) ^ 2))
    (hP1_bd : ∀ y : E2, |P₁ y| ≤ C_P / (1 + (y 0) ^ 2 + (y 1) ^ 2))
    (hs_cont : Continuous s) (hh_cont : Continuous hS)
    (htr_cont : Continuous trMat) (hnd_cont : Continuous negDetMat)
    (hdiv : ∀ y : E2, partialDeriv2 P₀ 0 y + partialDeriv2 P₁ 1 y = s y * trMat y - s y * hS y * negDetMat y)
    (hinv : ∀ y : E2, trMat y = trCh y ∧ negDetMat y = negDetCh y)
    {R : ℝ} (hR : 0 ≤ R) :
    |(∫ b in (-R)..R, ∫ a in (-R)..R, s (mkE2 a b) * trCh (mkE2 a b)) -
      (∫ b in (-R)..R, ∫ a in (-R)..R, s (mkE2 a b) * hS (mkE2 a b) * negDetCh (mkE2 a b))| ≤
      8 * C_P * R / (1 + R ^ 2) := by
  have hdiv_bd := abs_square_integral_div_le hP₀ hP₁ hCP_nn hP0_bd hP1_bd hR
  have htr_c : Continuous (fun p : ℝ × ℝ => s (mkE2 p.1 p.2) * trMat (mkE2 p.1 p.2)) :=
    (hs_cont.comp continuous_mkE2).mul (htr_cont.comp continuous_mkE2)
  have hnd_c : Continuous (fun p : ℝ × ℝ => s (mkE2 p.1 p.2) * hS (mkE2 p.1 p.2) * negDetMat (mkE2 p.1 p.2)) :=
    ((hs_cont.comp continuous_mkE2).mul (hh_cont.comp continuous_mkE2)).mul (hnd_cont.comp continuous_mkE2)
  have heq_int : (∫ b in (-R)..R, ∫ a in (-R)..R,
        (partialDeriv2 P₀ 0 (mkE2 a b) + partialDeriv2 P₁ 1 (mkE2 a b))) =
      (∫ b in (-R)..R, ∫ a in (-R)..R, s (mkE2 a b) * trCh (mkE2 a b)) -
      (∫ b in (-R)..R, ∫ a in (-R)..R, s (mkE2 a b) * hS (mkE2 a b) * negDetCh (mkE2 a b)) := by
    have hinner : ∀ b : ℝ,
        (∫ a in (-R)..R, (partialDeriv2 P₀ 0 (mkE2 a b) + partialDeriv2 P₁ 1 (mkE2 a b))) =
        (∫ a in (-R)..R, s (mkE2 a b) * trMat (mkE2 a b)) -
        (∫ a in (-R)..R, s (mkE2 a b) * hS (mkE2 a b) * negDetMat (mkE2 a b)) := by
      intro b
      simp_rw [hdiv]
      exact intervalIntegral.integral_sub
        ((htr_c.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
        ((hnd_c.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
    simp_rw [hinner]
    rw [intervalIntegral.integral_sub
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun b a => s (mkE2 a b) * trMat (mkE2 a b)) (htr_c.comp continuous_swap) (-R) R).intervalIntegrable _ _)
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun b a => s (mkE2 a b) * hS (mkE2 a b) * negDetMat (mkE2 a b)) (hnd_c.comp continuous_swap) (-R) R).intervalIntegrable _ _)]
    congr 1
    · refine intervalIntegral.integral_congr fun b _ => intervalIntegral.integral_congr fun a _ => ?_
      rw [(hinv (mkE2 a b)).1]
    · refine intervalIntegral.integral_congr fun b _ => intervalIntegral.integral_congr fun a _ => ?_
      rw [(hinv (mkE2 a b)).2]
  rw [← heq_int]
  simpa [mul_assoc] using hdiv_bd

private lemma herglotz_stereo_basis
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    (F N F' N' : S2 → E3)
    (B B' : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    (hF_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 F) (hN_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 N)
    (hF'_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 F') (hN'_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 N')
    (hF_iso : ∀ (p : S2) (u v : TangentSpace (𝓡 2) p),
      inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = inner ℝ u v)
    (hF'_iso : ∀ (p : S2) (u v : TangentSpace (𝓡 2) p),
      inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F' p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F' p v) = inner ℝ u v)
    (hWeing : ∀ (p : S2) (v : TangentSpace (𝓡 2) p),
      mfderiv (𝓡 2) 𝓘(ℝ, E3) N p v = mfderiv (𝓡 2) 𝓘(ℝ, E3) F p (B p v))
    (hWeing' : ∀ (p : S2) (v : TangentSpace (𝓡 2) p),
      mfderiv (𝓡 2) 𝓘(ℝ, E3) N' p v = mfderiv (𝓡 2) 𝓘(ℝ, E3) F' p (B' p v))
    (g gInv : E2 → Matrix (Fin 2) (Fin 2) ℝ)
    (hg_def : ∀ y i j, g y i j = inner ℝ (pD2 (F ∘ stereo) i y) (pD2 (F ∘ stereo) j y))
    (hinv_mul_g : ∀ y : E2, gInv y * g y = 1) (y : E2) :
    ∃ b : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡 2) (stereo y)),
      (∀ i : Fin 2, b i = mfderiv 𝓘(ℝ, E2) (𝓡 2) stereo y (basisVec2 i)) ∧
      (Matrix.of fun k j => ∑ l : Fin 2, gInv y k l * inner ℝ (pD2 (N ∘ stereo) j y) (pD2 (F ∘ stereo) l y)) =
        LinearMap.toMatrix b b (B (stereo y)).toLinearMap ∧
      (Matrix.of fun k j => ∑ l : Fin 2, gInv y k l * inner ℝ (pD2 (N' ∘ stereo) j y) (pD2 (F' ∘ stereo) l y)) =
        LinearMap.toMatrix b b (B' (stereo y)).toLinearMap := by
  letI : FiniteDimensional ℝ (TangentSpace (𝓡 2) (stereo y)) :=
    inferInstanceAs (FiniteDimensional ℝ E2)
  have hd_st : ∀ (G : S2 → E3), ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 G → ∀ v : E2,
      fderiv ℝ (G ∘ stereo) y v =
        mfderiv (𝓡 2) 𝓘(ℝ, E3) G (stereo y) (mfderiv 𝓘(ℝ, E2) (𝓡 2) stereo y v) := by
    intro G hG v
    have h1 : MDifferentiableAt (𝓡 2) 𝓘(ℝ, E3) G (stereo y) := (hG _).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt 𝓘(ℝ, E2) (𝓡 2) stereo y := (contMDiff_stereo y).mdifferentiableAt (by simp)
    have hc := congr_arg (fun T => T v) (mfderiv_comp y h1 h2)
    have hmf : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E3) (G ∘ stereo) y = fderiv ℝ (G ∘ stereo) y := mfderiv_eq_fderiv
    rw [hmf] at hc; exact hc
  have hd_inj : Function.Injective (mfderiv 𝓘(ℝ, E2) (𝓡 2) stereo y) := mfderiv_stereo_injective y
  have hfin : Module.finrank ℝ E2 = Module.finrank ℝ (TangentSpace (𝓡 2) (stereo y)) := rfl
  have hd_surj : Function.Surjective (mfderiv 𝓘(ℝ, E2) (𝓡 2) stereo y) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hd_inj
  let eqv : E2 ≃ₗ[ℝ] TangentSpace (𝓡 2) (stereo y) :=
    LinearEquiv.ofBijective (mfderiv 𝓘(ℝ, E2) (𝓡 2) stereo y).toLinearMap ⟨hd_inj, hd_surj⟩
  let b : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡 2) (stereo y)) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map eqv
  have hbi : ∀ i : Fin 2, b i = mfderiv 𝓘(ℝ, E2) (𝓡 2) stereo y (basisVec2 i) := fun i => by
    have heq : (EuclideanSpace.basisFun (Fin 2) ℝ i : E2) = basisVec2 i := by
      ext k; simp [basisVec2, EuclideanSpace.basisFun_apply]
    change (mfderiv 𝓘(ℝ, E2) (𝓡 2) stereo y) (EuclideanSpace.basisFun (Fin 2) ℝ i) =
      (mfderiv 𝓘(ℝ, E2) (𝓡 2) stereo y) (basisVec2 i)
    exact congr_arg (mfderiv 𝓘(ℝ, E2) (𝓡 2) stereo y) heq
  have hmat_of : ∀ (G M : S2 → E3) (T : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p),
      ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 G → ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 M →
      (∀ (p : S2) (u v : TangentSpace (𝓡 2) p),
        inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) G p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) G p v) = inner ℝ u v) →
      (∀ (p : S2) (v : TangentSpace (𝓡 2) p),
        mfderiv (𝓡 2) 𝓘(ℝ, E3) M p v = mfderiv (𝓡 2) 𝓘(ℝ, E3) G p (T p v)) →
      (Matrix.of fun k j => ∑ l : Fin 2, gInv y k l * inner ℝ (pD2 (M ∘ stereo) j y) (pD2 (G ∘ stereo) l y)) =
        LinearMap.toMatrix b b (T (stereo y)).toLinearMap := by
    intro G M T hG hM hG_iso hW
    ext k j
    simp only [Matrix.of_apply]
    set c := fun r => LinearMap.toMatrix b b (T (stereo y)).toLinearMap r j
    have hTb : T (stereo y) (b j) = ∑ r : Fin 2, c r • b r := by
      have h := b.sum_repr (T (stereo y) (b j))
      rw [← h]; refine Finset.sum_congr rfl fun r _ => ?_
      simp [c, LinearMap.toMatrix_apply]
    have hinner : ∀ l : Fin 2, inner ℝ (pD2 (M ∘ stereo) j y) (pD2 (G ∘ stereo) l y) =
        ∑ r : Fin 2, g y l r * c r := by
      intro l
      simp only [pD2]
      have h1 : fderiv ℝ (M ∘ stereo) y (basisVec2 j) =
          mfderiv (𝓡 2) 𝓘(ℝ, E3) G (stereo y) (T (stereo y) (b j)) := by
        rw [hd_st M hM (basisVec2 j), hW, ← hbi j]
      have h2 : fderiv ℝ (G ∘ stereo) y (basisVec2 l) =
          mfderiv (𝓡 2) 𝓘(ℝ, E3) G (stereo y) (b l) := by
        rw [hd_st G hG (basisVec2 l), ← hbi l]
      rw [h1, h2]
      trans inner ℝ (T (stereo y) (b j)) (b l)
      · exact hG_iso (stereo y) (T (stereo y) (b j)) (b l)
      rw [hTb, sum_inner]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [inner_smul_left, conj_trivial, mul_comm]
      congr 1
      rw [hg_def y l r]
      simp only [pD2]
      have hf1 : fderiv ℝ (F ∘ stereo) y (basisVec2 l) = mfderiv (𝓡 2) 𝓘(ℝ, E3) F (stereo y) (b l) := by
        rw [hd_st F hF_c1 (basisVec2 l), ← hbi l]
      have hf2 : fderiv ℝ (F ∘ stereo) y (basisVec2 r) = mfderiv (𝓡 2) 𝓘(ℝ, E3) F (stereo y) (b r) := by
        rw [hd_st F hF_c1 (basisVec2 r), ← hbi r]
      rw [hf1, hf2]
      trans inner ℝ (b l) (b r)
      · exact real_inner_comm (b l) (b r)
      exact (hF_iso (stereo y) (b l) (b r)).symm
    simp_rw [hinner]
    calc ∑ l : Fin 2, gInv y k l * ∑ r : Fin 2, g y l r * c r
        = ∑ r : Fin 2, (∑ l : Fin 2, gInv y k l * g y l r) * c r := by
            trans ∑ l : Fin 2, ∑ r : Fin 2, (gInv y k l * g y l r) * c r
            · refine Finset.sum_congr rfl fun l _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
            · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => by rw [Finset.sum_mul]
      _ = ∑ r : Fin 2, (if k = r then (1 : ℝ) else 0) * c r := by
            refine Finset.sum_congr rfl fun r _ => ?_
            have h1 := congr_fun (congr_fun (hinv_mul_g y) k) r
            simpa [Matrix.mul_apply, Matrix.one_apply] using congr_arg (· * c r) h1
      _ = c k := by simp
  exact ⟨b, hbi, hmat_of F N B hF_c1 hN_c1 hF_iso hWeing,
    hmat_of F' N' B' hF'_c1 hN'_c1 hF'_iso hWeing'⟩

/-! Section 6: Herglotz divergence identity on `E2` via `stereo` -/

private lemma stereo_jacobi_formula
    (g gInv : E2 → Matrix (Fin 2) (Fin 2) ℝ)
    (s : E2 → ℝ)
    (Γ : Fin 2 → Fin 2 → Fin 2 → E2 → ℝ)
    (hg_c2 : ∀ i j : Fin 2, ContDiff ℝ 2 (fun y => g y i j))
    (hgsym : ∀ z, g z 1 0 = g z 0 1)
    (hdet_pos : ∀ y : E2, 0 < (g y).det)
    (hgInv_eq : ∀ y : E2, gInv y = (g y)⁻¹)
    (hs_eq_sqrt : ∀ y : E2, s y = Real.sqrt ((g y).det))
    (hs_c2 : ContDiff ℝ 2 s)
    (hΓ_def : ∀ k i j y, Γ k i j y =
      (1 / 2 : ℝ) * ∑ l : Fin 2, gInv y k l *
        (partialDeriv2 (fun z => g z j l) i y +
         partialDeriv2 (fun z => g z i l) j y -
         partialDeriv2 (fun z => g z i j) l y)) :
    ∀ i y, partialDeriv2 s i y = s y * (Γ 0 i 0 y + Γ 1 i 1 y) := by
  intro i y
  have hs_pos : 0 < s y := by rw [hs_eq_sqrt]; exact Real.sqrt_pos.mpr (hdet_pos y)
  have hdet_eq : ∀ z, (g z).det = g z 0 0 * g z 1 1 - g z 0 1 * g z 1 0 := fun z => Matrix.det_fin_two _
  have hs_deriv : 2 * s y * partialDeriv2 s i y = partialDeriv2 (fun z => (g z).det) i y := by
    have hsq : (fun z => s z * s z) = fun z => (g z).det := by
      ext z; rw [hs_eq_sqrt, Real.mul_self_sqrt (hdet_pos z).le]
    have h1 := partialDeriv2_mul_all (by norm_num) (by norm_num) hs_c2 hs_c2 y i
    rw [hsq] at h1
    linarith
  have hddet : partialDeriv2 (fun z => (g z).det) i y =
      partialDeriv2 (fun z => g z 0 0) i y * g y 1 1 + g y 0 0 * partialDeriv2 (fun z => g z 1 1) i y -
      (partialDeriv2 (fun z => g z 0 1) i y * g y 1 0 + g y 0 1 * partialDeriv2 (fun z => g z 1 0) i y) := by
    have hfn : (fun z => (g z).det) = fun z => g z 0 0 * g z 1 1 - g z 0 1 * g z 1 0 := funext hdet_eq
    rw [hfn, partialDeriv2_sub_all (by norm_num) (by norm_num) ((hg_c2 0 0).mul (hg_c2 1 1))
      ((hg_c2 0 1).mul (hg_c2 1 0)) y i,
      partialDeriv2_mul_all (by norm_num) (by norm_num) (hg_c2 0 0) (hg_c2 1 1) y i,
      partialDeriv2_mul_all (by norm_num) (by norm_num) (hg_c2 0 1) (hg_c2 1 0) y i]
  have hgInv_entries : gInv y 0 0 = g y 1 1 / (g y).det ∧ gInv y 1 1 = g y 0 0 / (g y).det ∧
      gInv y 0 1 = -g y 0 1 / (g y).det ∧ gInv y 1 0 = -g y 1 0 / (g y).det := by
    have hinv_e : ∀ a b, gInv y a b = ((g y).det)⁻¹ * Matrix.adjugate (g y) a b := fun a b => by
      rw [hgInv_eq y, Matrix.inv_def, Ring.inverse_eq_inv']; simp
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hinv_e, Matrix.adjugate_fin_two]; simp [div_eq_inv_mul]
    · rw [hinv_e, Matrix.adjugate_fin_two]; simp [div_eq_inv_mul]
    · rw [hinv_e, Matrix.adjugate_fin_two]; simp [div_eq_inv_mul]
    · rw [hinv_e, Matrix.adjugate_fin_two]; simp [div_eq_inv_mul]
  have htrΓ : 2 * (g y).det * (Γ 0 i 0 y + Γ 1 i 1 y) = partialDeriv2 (fun z => (g z).det) i y := by
    rw [hΓ_def 0 i 0 y, hΓ_def 1 i 1 y]
    simp only [Fin.sum_univ_two, hgInv_entries.1, hgInv_entries.2.1, hgInv_entries.2.2.1, hgInv_entries.2.2.2]
    rw [hddet]
    have h10 : (fun z => g z 1 0) = (fun z => g z 0 1) := funext hgsym
    rw [h10, hgsym y]
    have hdet_ne : (g y).det ≠ 0 := (hdet_pos y).ne'
    field_simp [hdet_ne]; ring
  have hs_sq : s y * s y = (g y).det := by rw [hs_eq_sqrt, Real.mul_self_sqrt (hdet_pos y).le]
  have h2 : 2 * (s y * s y) * (Γ 0 i 0 y + Γ 1 i 1 y) = 2 * s y * partialDeriv2 s i y := by
    rw [hs_sq, htrΓ, hs_deriv]
  nlinarith only [h2, hs_pos]

private lemma herglotz_div_ident_pointwise
    (s : E2 → ℝ)
    (Γ : Fin 2 → Fin 2 → Fin 2 → E2 → ℝ)
    (Bmat B'mat : E2 → Matrix (Fin 2) (Fin 2) ℝ)
    (X : Fin 2 → E2 → ℝ)
    (h_st : E2 → ℝ)
    (hs_c2 : ContDiff ℝ 2 s)
    (hds_eq : ∀ i y, partialDeriv2 s i y = s y * (Γ 0 i 0 y + Γ 1 i 1 y))
    (hΓ_symm : ∀ k i j y, Γ k i j y = Γ k j i y)
    (hBmat_c1 : ∀ k j : Fin 2, ContDiff ℝ 1 (fun y => Bmat y k j))
    (hB'mat_c1 : ∀ k j : Fin 2, ContDiff ℝ 1 (fun y => B'mat y k j))
    (hX_c2 : ∀ k : Fin 2, ContDiff ℝ 2 (X k))
    (hcodB : ∀ y k i j, partialDeriv2 (fun z => Bmat z k j) i y +
        ∑ l : Fin 2, Γ k i l y * Bmat y l j =
      partialDeriv2 (fun z => Bmat z k i) j y +
        ∑ l : Fin 2, Γ k j l y * Bmat y l i)
    (hcodB' : ∀ y k i j, partialDeriv2 (fun z => B'mat z k j) i y +
        ∑ l : Fin 2, Γ k i l y * B'mat y l j =
      partialDeriv2 (fun z => B'mat z k i) j y +
        ∑ l : Fin 2, Γ k j l y * B'mat y l i)
    (hdX_eq : ∀ y i k, partialDeriv2 (X k) i y + ∑ l : Fin 2, Γ k i l y * X l y =
      (if k = i then (1 : ℝ) else 0) - h_st y * Bmat y k i)
    (hdet_mat_eq : ∀ y : E2, (B'mat y).det = (Bmat y).det)
    (Dmat tildeD : E2 → Matrix (Fin 2) (Fin 2) ℝ)
    (W P : Fin 2 → E2 → ℝ)
    (hDmat_def : Dmat = fun y => B'mat y - Bmat y)
    (htildeD_def : tildeD = fun y => (Dmat y).trace • 1 - Dmat y)
    (hW_def : W = fun i y => ∑ j : Fin 2, tildeD y i j * X j y)
    (hP_def : P = fun i y => s y * W i y)
    (hDmat_c1 : ∀ k j : Fin 2, ContDiff ℝ 1 (fun y => Dmat y k j))
    (htildeD_c1 : ∀ i j : Fin 2, ContDiff ℝ 1 (fun y => tildeD y i j))
    (hW_c1 : ∀ i : Fin 2, ContDiff ℝ 1 (W i)) :
    ∀ y : E2,
      partialDeriv2 (P 0) 0 y + partialDeriv2 (P 1) 1 y =
        s y * ((B'mat y).trace - (Bmat y).trace) -
        s y * h_st y * (-(B'mat y - Bmat y).det) := by
  subst hP_def hW_def htildeD_def hDmat_def
  intro y
  let Dmat : E2 → Matrix (Fin 2) (Fin 2) ℝ := fun z => B'mat z - Bmat z
  let tildeD : E2 → Matrix (Fin 2) (Fin 2) ℝ := fun z => (Dmat z).trace • 1 - Dmat z
  let W : Fin 2 → E2 → ℝ := fun i z => ∑ j : Fin 2, tildeD z i j * X j z
  let P : Fin 2 → E2 → ℝ := fun i z => s z * W i z
  have hdP : ∀ i : Fin 2, partialDeriv2 (P i) i y =
      s y * ((Γ 0 i 0 y + Γ 1 i 1 y) * W i y + partialDeriv2 (W i) i y) := by
    intro i
    rw [partialDeriv2_mul_all (by norm_num) (by norm_num) hs_c2 (hW_c1 i) y i, hds_eq i y]
    ring
  have hdW : ∀ i : Fin 2, partialDeriv2 (W i) i y =
      (partialDeriv2 (fun z => tildeD z i 0) i y * X 0 y + tildeD y i 0 * partialDeriv2 (X 0) i y) +
      (partialDeriv2 (fun z => tildeD z i 1) i y * X 1 y + tildeD y i 1 * partialDeriv2 (X 1) i y) := by
    intro i
    have hWeq : W i = fun z => tildeD z i 0 * X 0 z + tildeD z i 1 * X 1 z := by
      ext z; simp [W, Fin.sum_univ_two]
    rw [hWeq, partialDeriv2_add_all (by norm_num) (by norm_num)
      ((htildeD_c1 i 0).mul ((hX_c2 0).of_le (m := 1) (by norm_num)))
      ((htildeD_c1 i 1).mul ((hX_c2 1).of_le (m := 1) (by norm_num))) y i,
      partialDeriv2_mul_all (by norm_num) (by norm_num) (htildeD_c1 i 0) (hX_c2 0) y i,
      partialDeriv2_mul_all (by norm_num) (by norm_num) (htildeD_c1 i 1) (hX_c2 1) y i]
  have hcodD : ∀ k i j, partialDeriv2 (fun z => Dmat z k j) i y + ∑ l : Fin 2, Γ k i l y * Dmat y l j =
      partialDeriv2 (fun z => Dmat z k i) j y + ∑ l : Fin 2, Γ k j l y * Dmat y l i := by
    intro k i j
    have h1 := hcodB y k i j
    have h2 := hcodB' y k i j
    have hsub1 : partialDeriv2 (fun z => Dmat z k j) i y =
        partialDeriv2 (fun z => B'mat z k j) i y - partialDeriv2 (fun z => Bmat z k j) i y :=
      partialDeriv2_sub_all (by norm_num) (by norm_num) (hB'mat_c1 k j) (hBmat_c1 k j) y i
    have hsub2 : partialDeriv2 (fun z => Dmat z k i) j y =
        partialDeriv2 (fun z => B'mat z k i) j y - partialDeriv2 (fun z => Bmat z k i) j y :=
      partialDeriv2_sub_all (by norm_num) (by norm_num) (hB'mat_c1 k i) (hBmat_c1 k i) y j
    rw [hsub1, hsub2]
    simp only [Dmat, Matrix.sub_apply, Fin.sum_univ_two] at *
    linarith
  have hcod10 : partialDeriv2 (fun z => Dmat z 1 1) 0 y - partialDeriv2 (fun z => Dmat z 1 0) 1 y +
      (Γ 1 0 0 y * Dmat y 0 1 + Γ 1 0 1 y * Dmat y 1 1) -
      (Γ 1 1 0 y * Dmat y 0 0 + Γ 1 1 1 y * Dmat y 1 0) = 0 := by
    have h := hcodD 1 0 1; simp only [Fin.sum_univ_two] at h; linarith
  have hcod01 : partialDeriv2 (fun z => Dmat z 0 0) 1 y - partialDeriv2 (fun z => Dmat z 0 1) 0 y +
      (Γ 0 1 0 y * Dmat y 0 0 + Γ 0 1 1 y * Dmat y 1 0) -
      (Γ 0 0 0 y * Dmat y 0 1 + Γ 0 0 1 y * Dmat y 1 1) = 0 := by
    have h := hcodD 0 1 0; simp only [Fin.sum_univ_two] at h; linarith
  have hdt00 : partialDeriv2 (fun z => tildeD z 0 0) 0 y = partialDeriv2 (fun z => Dmat z 1 1) 0 y := by
    have : (fun z => tildeD z 0 0) = fun z => Dmat z 1 1 := by
      ext z; simp [tildeD, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
    rw [this]
  have hdt01 : partialDeriv2 (fun z => tildeD z 0 1) 0 y = -partialDeriv2 (fun z => Dmat z 0 1) 0 y := by
    have : (fun z => tildeD z 0 1) = fun z => -Dmat z 0 1 := by
      ext z; simp [tildeD, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
    rw [this]; exact partialDeriv2_neg_all (by norm_num) (hDmat_c1 0 1) y 0
  have hdt10 : partialDeriv2 (fun z => tildeD z 1 0) 1 y = -partialDeriv2 (fun z => Dmat z 1 0) 1 y := by
    have : (fun z => tildeD z 1 0) = fun z => -Dmat z 1 0 := by
      ext z; simp [tildeD, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
    rw [this]; exact partialDeriv2_neg_all (by norm_num) (hDmat_c1 1 0) y 1
  have hdt11 : partialDeriv2 (fun z => tildeD z 1 1) 1 y = partialDeriv2 (fun z => Dmat z 0 0) 1 y := by
    have : (fun z => tildeD z 1 1) = fun z => Dmat z 0 0 := by
      ext z; simp [tildeD, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
    rw [this]
  have hX00 := hdX_eq y 0 0
  have hX01 := hdX_eq y 0 1
  have hX10 := hdX_eq y 1 0
  have hX11 := hdX_eq y 1 1
  simp only [Fin.sum_univ_two, ite_true, show (0 : Fin 2) ≠ 1 by decide,
    show (1 : Fin 2) ≠ 0 by decide, ite_false] at hX00 hX01 hX10 hX11
  have hgs0 := hΓ_symm 0 0 1 y
  have hgs1 := hΓ_symm 1 0 1 y
  have htr_negdet := neg_det_sub_eq_trace_cofactor (Bmat y) (B'mat y) (hdet_mat_eq y)
  have htr_alg : (tildeD y * Bmat y).trace = -(B'mat y - Bmat y).det := by
    rw [htr_negdet]
    have hsub : ∀ i j, Dmat y i j = B'mat y i j - Bmat y i j := fun _ _ => rfl
    have ht00 : tildeD y 0 0 = Dmat y 1 1 := by simp [tildeD, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
    have ht01 : tildeD y 0 1 = -Dmat y 0 1 := by simp [tildeD, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
    have ht10 : tildeD y 1 0 = -Dmat y 1 0 := by simp [tildeD, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
    have ht11 : tildeD y 1 1 = Dmat y 0 0 := by simp [tildeD, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
    have hlhs : (tildeD y * Bmat y).trace =
        (tildeD y 0 0 * Bmat y 0 0 + tildeD y 0 1 * Bmat y 1 0) +
        (tildeD y 1 0 * Bmat y 0 1 + tildeD y 1 1 * Bmat y 1 1) := by
      simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply]
    have hrhs_tr : (((B'mat y).trace • (1 : Matrix (Fin 2) (Fin 2) ℝ) - B'mat y) * Bmat y).trace =
        (B'mat y 1 1 * Bmat y 0 0 - B'mat y 0 1 * Bmat y 1 0) +
        (-B'mat y 1 0 * Bmat y 0 1 + B'mat y 0 0 * Bmat y 1 1) := by
      simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply]; ring
    rw [hlhs, hrhs_tr, Matrix.det_fin_two, ht00, ht01, ht10, ht11, hsub, hsub, hsub, hsub]
    ring
  rw [hdP 0, hdP 1, hdW 0, hdW 1, hdt00, hdt01, hdt10, hdt11]
  have hmain_alg : (Γ 0 0 0 y + Γ 1 0 1 y) * W 0 y +
      (partialDeriv2 (fun z => Dmat z 1 1) 0 y * X 0 y + tildeD y 0 0 * partialDeriv2 (X 0) 0 y +
        (-partialDeriv2 (fun z => Dmat z 0 1) 0 y * X 1 y + tildeD y 0 1 * partialDeriv2 (X 1) 0 y)) +
      ((Γ 0 1 0 y + Γ 1 1 1 y) * W 1 y +
        (-partialDeriv2 (fun z => Dmat z 1 0) 1 y * X 0 y + tildeD y 1 0 * partialDeriv2 (X 0) 1 y +
          (partialDeriv2 (fun z => Dmat z 0 0) 1 y * X 1 y + tildeD y 1 1 * partialDeriv2 (X 1) 1 y))) =
      ((B'mat y).trace - (Bmat y).trace) - h_st y * (tildeD y * Bmat y).trace := by
    have ht00 : tildeD y 0 0 = Dmat y 1 1 := by simp [tildeD, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
    have ht01 : tildeD y 0 1 = -Dmat y 0 1 := by simp [tildeD, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
    have ht10 : tildeD y 1 0 = -Dmat y 1 0 := by simp [tildeD, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
    have ht11 : tildeD y 1 1 = Dmat y 0 0 := by simp [tildeD, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
    have hW0 : W 0 y = Dmat y 1 1 * X 0 y + (-Dmat y 0 1) * X 1 y := by
      simp only [W, Fin.sum_univ_two, ht00, ht01]
    have hW1 : W 1 y = (-Dmat y 1 0) * X 0 y + Dmat y 0 0 * X 1 y := by
      simp only [W, Fin.sum_univ_two, ht10, ht11]
    have htr_diff : (B'mat y).trace - (Bmat y).trace = Dmat y 0 0 + Dmat y 1 1 := by
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Dmat, Matrix.sub_apply]; ring
    have htr_prod : (tildeD y * Bmat y).trace =
        (Dmat y 1 1 * Bmat y 0 0 + (-Dmat y 0 1) * Bmat y 1 0) +
        ((-Dmat y 1 0) * Bmat y 0 1 + Dmat y 0 0 * Bmat y 1 1) := by
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply, ht00, ht01, ht10, ht11]
    rw [hW0, hW1, ht00, ht01, ht10, ht11, htr_diff, htr_prod]
    exact herglotz_div_alg_step
      (Bmat y 0 0) (Bmat y 0 1) (Bmat y 1 0) (Bmat y 1 1)
      (Dmat y 0 0) (Dmat y 0 1) (Dmat y 1 0) (Dmat y 1 1)
      (partialDeriv2 (fun z => Dmat z 1 1) 0 y) (partialDeriv2 (fun z => Dmat z 0 1) 0 y)
      (partialDeriv2 (fun z => Dmat z 1 0) 1 y) (partialDeriv2 (fun z => Dmat z 0 0) 1 y)
      (X 0 y) (X 1 y)
      (partialDeriv2 (X 0) 0 y) (partialDeriv2 (X 1) 0 y)
      (partialDeriv2 (X 0) 1 y) (partialDeriv2 (X 1) 1 y)
      (Γ 0 0 0 y) (Γ 0 0 1 y) (Γ 0 1 0 y) (Γ 0 1 1 y)
      (Γ 1 0 0 y) (Γ 1 0 1 y) (Γ 1 1 0 y) (Γ 1 1 1 y)
      (h_st y) hcod10 hcod01 hX00 hX01 hX10 hX11 hgs0 hgs1
  rw [← mul_add, hmain_alg, htr_alg]
  ring

private lemma herglotz_one_side
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    (K : Set E3) (F F' N N' : S2 → E3)
    (B B' : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    (hK_int : (interior K).Nonempty)
    (hF_c3 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 3 F)
    (hF_iso : ∀ (p : S2) (u v : TangentSpace (𝓡 2) p),
      inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = inner ℝ u v)
    (hN_c2 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 2 N)
    (hN_spec : ∀ p : S2, ‖N p‖ = 1 ∧
      (∀ v : TangentSpace (𝓡 2) p, inner ℝ (N p) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = 0) ∧
      (∀ x ∈ K, inner ℝ (x - F p) (N p) ≤ 0))
    (hWeing : ∀ (p : S2) (v : TangentSpace (𝓡 2) p),
      mfderiv (𝓡 2) 𝓘(ℝ, E3) N p v = mfderiv (𝓡 2) 𝓘(ℝ, E3) F p (B p v))
    (hB_c1 : ∀ (p : S2) (k j : Fin 2),
      ContDiffOn ℝ 1 (fun y => endomInChart B p y k j) (extChartAt (𝓡 2) p).target)
    (hB_sa : IsSelfAdjointEndom B)
    (hF'_c3 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 3 F')
    (hF'_iso : ∀ (p : S2) (u v : TangentSpace (𝓡 2) p),
      inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F' p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F' p v) = inner ℝ u v)
    (hN'_c2 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 2 N')
    (hN'_spec : ∀ p : S2, ‖N' p‖ = 1 ∧
      (∀ v : TangentSpace (𝓡 2) p, inner ℝ (N' p) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F' p v) = 0))
    (hWeing' : ∀ (p : S2) (v : TangentSpace (𝓡 2) p),
      mfderiv (𝓡 2) 𝓘(ℝ, E3) N' p v = mfderiv (𝓡 2) 𝓘(ℝ, E3) F' p (B' p v))
    (hB'_c1 : ∀ (p : S2) (k j : Fin 2),
      ContDiffOn ℝ 1 (fun y => endomInChart B' p y k j) (extChartAt (𝓡 2) p).target)
    (hB'_sa : IsSelfAdjointEndom B')
    (hdet_eq : ∀ p : S2, (endomInChart B' p (extChartAt (𝓡 2) p p)).det =
      (endomInChart B p (extChartAt (𝓡 2) p p)).det) :
    ∃ (h : S2 → ℝ) (C : ℝ),
      Continuous h ∧ (∀ p : S2, 0 < h p) ∧ 0 ≤ C ∧
      ∀ R : ℝ, 0 ≤ R →
        let f : E2 → E3 := F ∘ stereo
        let s : E2 → ℝ := fun y => ‖cross3 (pD2 f 0 y) (pD2 f 1 y)‖
        let trDiff : S2 → ℝ := fun p =>
          (endomInChart B' p (extChartAt (𝓡 2) p p)).trace -
          (endomInChart B p (extChartAt (𝓡 2) p p)).trace
        let negDet : S2 → ℝ := fun p =>
          -(endomInChart B' p (extChartAt (𝓡 2) p p) -
            endomInChart B p (extChartAt (𝓡 2) p p)).det
        |(∫ b in (-R)..R, ∫ a in (-R)..R, s (mkE2 a b) * trDiff (stereo (mkE2 a b))) -
          (∫ b in (-R)..R, ∫ a in (-R)..R, s (mkE2 a b) * h (stereo (mkE2 a b)) * negDet (stereo (mkE2 a b)))| ≤
          C * R / (1 + R ^ 2) := by
  obtain ⟨x₀, hx₀⟩ := hK_int
  let h : S2 → ℝ := fun p => inner ℝ (F p - x₀) (N p)
  have hh_cont : Continuous h :=
    ((hF_c3.continuous).sub continuous_const).inner hN_c2.continuous
  have hh_pos : ∀ p : S2, 0 < h p := by
    intro p
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
    have hmem : x₀ + (ε / 2) • N p ∈ K := by
      refine interior_subset (hball ?_)
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, (hN_spec p).1,
        mul_one, Real.norm_of_nonneg (by linarith)]
      linarith
    have hle := (hN_spec p).2.2 _ hmem
    have hsub : x₀ + (ε / 2) • N p - F p = -(F p - x₀) + (ε / 2) • N p := by abel
    rw [hsub, inner_add_left, inner_neg_left, inner_smul_left, real_inner_self_eq_norm_sq,
      (hN_spec p).1] at hle
    simp only [conj_trivial, one_pow, mul_one] at hle
    dsimp only [h]; linarith
  -- Pull back F, N, F', N' along stereo : E2 → S2
  let f : E2 → E3 := F ∘ stereo
  let n : E2 → E3 := N ∘ stereo
  let f' : E2 → E3 := F' ∘ stereo
  let n' : E2 → E3 := N' ∘ stereo
  have hf_c3 : ContDiff ℝ 3 f := contMDiff_iff_contDiff.mp (hF_c3.comp (contMDiff_stereo.of_le (WithTop.coe_le_coe.mpr le_top)))
  have hn_c2 : ContDiff ℝ 2 n := contMDiff_iff_contDiff.mp (hN_c2.comp (contMDiff_stereo.of_le (WithTop.coe_le_coe.mpr le_top)))
  have hf'_c3 : ContDiff ℝ 3 f' := contMDiff_iff_contDiff.mp (hF'_c3.comp (contMDiff_stereo.of_le (WithTop.coe_le_coe.mpr le_top)))
  have hn'_c2 : ContDiff ℝ 2 n' := contMDiff_iff_contDiff.mp (hN'_c2.comp (contMDiff_stereo.of_le (WithTop.coe_le_coe.mpr le_top)))
  have hF_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 F := hF_c3.of_le (by norm_num)
  have hF'_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 F' := hF'_c3.of_le (by norm_num)
  have hN_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 N := hN_c2.of_le (by norm_num)
  have hN'_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 N' := hN'_c2.of_le (by norm_num)
  -- Chain rule for stereo
  have hd_st : ∀ (G : S2 → E3), ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 G → ∀ (y : E2) (v : E2),
      fderiv ℝ (G ∘ stereo) y v =
        mfderiv (𝓡 2) 𝓘(ℝ, E3) G (stereo y) (mfderiv 𝓘(ℝ, E2) (𝓡 2) stereo y v) := by
    intro G hG y v
    have h1 : MDifferentiableAt (𝓡 2) 𝓘(ℝ, E3) G (stereo y) := (hG _).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt 𝓘(ℝ, E2) (𝓡 2) stereo y := (contMDiff_stereo y).mdifferentiableAt (by simp)
    have hc := congr_arg (fun T => T v) (mfderiv_comp y h1 h2)
    have hmf : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E3) (G ∘ stereo) y = fderiv ℝ (G ∘ stereo) y := mfderiv_eq_fderiv
    rw [hmf] at hc; exact hc
  -- Metric g, inverse gInv, determinant detg, and sqrt(det g) = s
  let g : E2 → Matrix (Fin 2) (Fin 2) ℝ := fun y => Matrix.of fun i j => inner ℝ (pD2 f i y) (pD2 f j y)
  have hg_eq_f' : ∀ y i j, g y i j = inner ℝ (pD2 f' i y) (pD2 f' j y) := by
    intro y i j
    simp only [g, Matrix.of_apply, pD2]
    have h1 := hF_iso (stereo y) (mfderiv 𝓘(ℝ, E2) (𝓡 2) stereo y (basisVec2 i))
      (mfderiv 𝓘(ℝ, E2) (𝓡 2) stereo y (basisVec2 j))
    have h2 := hF'_iso (stereo y) (mfderiv 𝓘(ℝ, E2) (𝓡 2) stereo y (basisVec2 i))
      (mfderiv 𝓘(ℝ, E2) (𝓡 2) stereo y (basisVec2 j))
    have hi1 : fderiv ℝ f y (basisVec2 i) = mfderiv (𝓡 2) 𝓘(ℝ, E3) F (stereo y)
        (mfderiv 𝓘(ℝ, E2) (𝓡 2) stereo y (basisVec2 i)) := hd_st F hF_c1 y (basisVec2 i)
    have hj1 : fderiv ℝ f y (basisVec2 j) = mfderiv (𝓡 2) 𝓘(ℝ, E3) F (stereo y)
        (mfderiv 𝓘(ℝ, E2) (𝓡 2) stereo y (basisVec2 j)) := hd_st F hF_c1 y (basisVec2 j)
    have hi2 : fderiv ℝ f' y (basisVec2 i) = mfderiv (𝓡 2) 𝓘(ℝ, E3) F' (stereo y)
        (mfderiv 𝓘(ℝ, E2) (𝓡 2) stereo y (basisVec2 i)) := hd_st F' hF'_c1 y (basisVec2 i)
    have hj2 : fderiv ℝ f' y (basisVec2 j) = mfderiv (𝓡 2) 𝓘(ℝ, E3) F' (stereo y)
        (mfderiv 𝓘(ℝ, E2) (𝓡 2) stereo y (basisVec2 j)) := hd_st F' hF'_c1 y (basisVec2 j)
    rw [hi1, hj1, hi2, hj2]
    exact h1.trans h2.symm
  have hg_c2 : ∀ i j : Fin 2, ContDiff ℝ 2 (fun y => g y i j) := fun i j =>
    (contDiff_pD2 (m := 2) (by norm_num) hf_c3 i).inner ℝ (contDiff_pD2 (m := 2) (by norm_num) hf_c3 j)
  have hdet_pos : ∀ y : E2, 0 < (g y).det := by
    intro y
    let dSt : E2 →L[ℝ] TangentSpace (𝓡 2) (stereo y) := mfderiv 𝓘(ℝ, E2) (𝓡 2) stereo y
    have hd_st_inj : Function.Injective dSt := mfderiv_stereo_injective y
    set v0 := dSt (basisVec2 0)
    set v1 := dSt (basisVec2 1)
    have hv0_ne : v0 ≠ 0 := by
      intro h0
      have := hd_st_inj (h0.trans (map_zero _).symm)
      have hc := congr_arg (fun v : E2 => v 0) this
      simp [basisVec2] at hc
    have hlin : ∀ c : ℝ, v1 - c • v0 ≠ 0 := by
      intro c hc
      have hsub : dSt (basisVec2 1 - c • basisVec2 0) = 0 := by
        rw [map_sub, map_smul]; exact hc
      have hzero := hd_st_inj (hsub.trans (map_zero _).symm)
      have h1 := congr_arg (fun v : E2 => v 1) hzero
      have h1' : (basisVec2 1) 1 - c * (basisVec2 0) 1 = (0 : E2) 1 := h1
      simp only [basisVec2, PiLp.single_apply, Fin.isValue, ite_true,
        show (1 : Fin 2) ≠ 0 by decide, ite_false, mul_zero, sub_zero] at h1'
      change (1 : ℝ) = 0 at h1'; norm_num at h1'
    have hg00_pos : 0 < inner ℝ v0 v0 := real_inner_self_pos.mpr hv0_ne
    let c : ℝ := inner ℝ v1 v0 / inner ℝ v0 v0
    have hpos : 0 < inner ℝ (v1 - c • v0) (v1 - c • v0) := real_inner_self_pos.mpr (hlin c)
    have hident : inner ℝ (v1 - c • v0) (v1 - c • v0) =
        (inner ℝ v0 v0 * inner ℝ v1 v1 - inner ℝ v0 v1 * inner ℝ v1 v0) / inner ℝ v0 v0 := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right]
      simp only [conj_trivial, c]
      rw [real_inner_comm v0 v1]
      field_simp [hg00_pos.ne']; ring
    rw [hident] at hpos
    have hmul := (div_pos_iff_of_pos_right hg00_pos).mp hpos
    have hg_eq : ∀ i j : Fin 2, g y i j = inner ℝ (dSt (basisVec2 i)) (dSt (basisVec2 j)) := by
      intro i j
      simp only [g, Matrix.of_apply, pD2]
      have hi1 : fderiv ℝ f y (basisVec2 i) = mfderiv (𝓡 2) 𝓘(ℝ, E3) F (stereo y) (dSt (basisVec2 i)) :=
        hd_st F hF_c1 y (basisVec2 i)
      have hj1 : fderiv ℝ f y (basisVec2 j) = mfderiv (𝓡 2) 𝓘(ℝ, E3) F (stereo y) (dSt (basisVec2 j)) :=
        hd_st F hF_c1 y (basisVec2 j)
      rw [hi1, hj1]
      exact hF_iso (stereo y) (dSt (basisVec2 i)) (dSt (basisVec2 j))
    rw [Matrix.det_fin_two, hg_eq 0 0, hg_eq 1 1, hg_eq 0 1, hg_eq 1 0]
    exact hmul
  let gInv : E2 → Matrix (Fin 2) (Fin 2) ℝ := fun y => (g y)⁻¹
  have hg_mul_inv : ∀ y : E2, g y * gInv y = 1 := fun y =>
    Matrix.mul_nonsing_inv (g y) (isUnit_iff_ne_zero.mpr (hdet_pos y).ne')
  have hinv_mul_g : ∀ y : E2, gInv y * g y = 1 := fun y =>
    Matrix.nonsing_inv_mul (g y) (isUnit_iff_ne_zero.mpr (hdet_pos y).ne')
  have hdet_c2 : ContDiff ℝ 2 (fun y => (g y).det) := by
    have : (fun y => (g y).det) = fun y => g y 0 0 * g y 1 1 - g y 0 1 * g y 1 0 := by
      ext y; exact Matrix.det_fin_two _
    rw [this]; exact ((hg_c2 0 0).mul (hg_c2 1 1)).sub ((hg_c2 0 1).mul (hg_c2 1 0))
  have hgInv_c2 : ∀ i j : Fin 2, ContDiff ℝ 2 (fun y => gInv y i j) := by
    intro i j
    have hinv_entry : ∀ y, gInv y i j = ((g y).det)⁻¹ * Matrix.adjugate (g y) i j := fun y => by
      change ((g y)⁻¹) i j = _; rw [Matrix.inv_def, Ring.inverse_eq_inv']; simp
    simp_rw [hinv_entry]
    refine (hdet_c2.inv fun y => (hdet_pos y).ne').mul ?_
    fin_cases i <;> fin_cases j
    · simpa [Matrix.adjugate_fin_two] using hg_c2 1 1
    · simpa [Matrix.adjugate_fin_two] using (hg_c2 0 1).neg
    · simpa [Matrix.adjugate_fin_two] using (hg_c2 1 0).neg
    · simpa [Matrix.adjugate_fin_two] using hg_c2 0 0
  let s : E2 → ℝ := fun y => ‖cross3 (pD2 f 0 y) (pD2 f 1 y)‖
  have hs_eq_sqrt : ∀ y : E2, s y = Real.sqrt ((g y).det) := by
    intro y
    have hsq : (s y) ^ 2 = (g y).det := by
      dsimp only [s]
      rw [norm_sq_cross3, Matrix.det_fin_two]
      simp only [g, Matrix.of_apply, real_inner_self_eq_norm_sq, sq]
      rw [real_inner_comm (pD2 f 1 y) (pD2 f 0 y)]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hs_c2 : ContDiff ℝ 2 s := by
    have h : s = fun y => Real.sqrt ((g y).det) := funext hs_eq_sqrt
    rw [h]; exact hdet_c2.sqrt (fun y => (hdet_pos y).ne')
  -- Christoffel symbols Γ^k_{ij}(y) in stereo coordinates
  let Γ : Fin 2 → Fin 2 → Fin 2 → E2 → ℝ := fun k i j y =>
    (1 / 2 : ℝ) * ∑ l : Fin 2, gInv y k l *
      (partialDeriv2 (fun z => g z j l) i y +
       partialDeriv2 (fun z => g z i l) j y -
       partialDeriv2 (fun z => g z i j) l y)
  have hΓ_symm : ∀ k i j y, Γ k i j y = Γ k j i y := by
    intro k i j y
    dsimp only [Γ]
    congr 1; refine Finset.sum_congr rfl fun l _ => ?_
    have hsym : (fun z => g z i j) = (fun z => g z j i) := by
      ext z; simp only [g, Matrix.of_apply]; exact real_inner_comm _ _
    rw [hsym]; ring
  have hΓ_eq_f : ∀ k i j y, Γ k i j y = ∑ l : Fin 2, gInv y k l * inner ℝ (pD2 (pD2 f j) i y) (pD2 f l y) := by
    intro k i j y
    have hdg : ∀ a b c : Fin 2, partialDeriv2 (fun z => g z b c) a y =
        inner ℝ (pD2 (pD2 f b) a y) (pD2 f c y) + inner ℝ (pD2 f b y) (pD2 (pD2 f c) a y) := fun a b c =>
      partialDeriv2_inner_all (by norm_num) (by norm_num)
        (contDiff_pD2 (m := 2) (by norm_num) hf_c3 b)
        (contDiff_pD2 (m := 2) (by norm_num) hf_c3 c) y a
    dsimp only [Γ]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hdg i j l, hdg j i l, hdg l i j,
      pD2_comm (by norm_num) hf_c3 y j i, pD2_comm (by norm_num) hf_c3 y i l,
      pD2_comm (by norm_num) hf_c3 y j l,
      real_inner_comm (pD2 f j y) (pD2 (pD2 f i) l y)]
    ring
  have hΓ_eq_f' : ∀ k i j y, Γ k i j y = ∑ l : Fin 2, gInv y k l * inner ℝ (pD2 (pD2 f' j) i y) (pD2 f' l y) := by
    intro k i j y
    have hdg : ∀ a b c : Fin 2, partialDeriv2 (fun z => g z b c) a y =
        inner ℝ (pD2 (pD2 f' b) a y) (pD2 f' c y) + inner ℝ (pD2 f' b y) (pD2 (pD2 f' c) a y) := by
      intro a b c
      have heq : (fun z => g z b c) = fun z => inner ℝ (pD2 f' b z) (pD2 f' c z) :=
        funext fun z => hg_eq_f' z b c
      rw [heq]
      exact partialDeriv2_inner_all (by norm_num) (by norm_num)
        (contDiff_pD2 (m := 2) (by norm_num) hf'_c3 b)
        (contDiff_pD2 (m := 2) (by norm_num) hf'_c3 c) y a
    dsimp only [Γ]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hdg i j l, hdg j i l, hdg l i j,
      pD2_comm (by norm_num) hf'_c3 y j i, pD2_comm (by norm_num) hf'_c3 y i l,
      pD2_comm (by norm_num) hf'_c3 y j l,
      real_inner_comm (pD2 f' j y) (pD2 (pD2 f' i) l y)]
    ring
  -- Jacobi formula: ∂_i s = s * (Γ^0_{i0} + Γ^1_{i1})
  have hds_eq : ∀ i y, partialDeriv2 s i y = s y * (Γ 0 i 0 y + Γ 1 i 1 y) :=
    stereo_jacobi_formula g gInv s Γ hg_c2
      (fun z => by simp only [g, Matrix.of_apply]; exact real_inner_comm _ _)
      hdet_pos (fun _ => rfl) hs_eq_sqrt hs_c2 (fun _ _ _ _ => rfl)
  -- Define matrices Bmat, B'mat in stereo coordinates
  let Bmat : E2 → Matrix (Fin 2) (Fin 2) ℝ := fun y =>
    Matrix.of fun k j => ∑ l : Fin 2, gInv y k l * inner ℝ (pD2 n j y) (pD2 f l y)
  let B'mat : E2 → Matrix (Fin 2) (Fin 2) ℝ := fun y =>
    Matrix.of fun k j => ∑ l : Fin 2, gInv y k l * inner ℝ (pD2 n' j y) (pD2 f' l y)
  -- Show Bmat y and B'mat y represent B (stereo y) and B' (stereo y) in the stereo basis!
  have hst_basis : ∀ y : E2, ∃ b : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡 2) (stereo y)),
      (∀ i : Fin 2, b i = mfderiv 𝓘(ℝ, E2) (𝓡 2) stereo y (basisVec2 i)) ∧
      Bmat y = LinearMap.toMatrix b b (B (stereo y)).toLinearMap ∧
      B'mat y = LinearMap.toMatrix b b (B' (stereo y)).toLinearMap :=
    herglotz_stereo_basis F N F' N' B B' hF_c1 hN_c1 hF'_c1 hN'_c1 hF_iso hF'_iso hWeing hWeing'
      g gInv (fun _ _ _ => rfl) hinv_mul_g
  -- Weingarten in stereo coordinates
  have hWein_st : ∀ y j, pD2 n j y = ∑ k : Fin 2, Bmat y k j • pD2 f k y := by
    intro y j
    obtain ⟨b, hbi, hB_eq, -⟩ := hst_basis y
    let dF : TangentSpace (𝓡 2) (stereo y) →L[ℝ] E3 := mfderiv (𝓡 2) 𝓘(ℝ, E3) F (stereo y)
    have hTb : B (stereo y) (b j) = ∑ k : Fin 2, Bmat y k j • b k := by
      rw [hB_eq, ← b.sum_repr (B (stereo y) (b j))]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [LinearMap.toMatrix_apply]
    simp only [pD2]
    rw [hd_st N hN_c1 y (basisVec2 j), hWeing, ← hbi j, hTb]
    change dF (∑ k : Fin 2, Bmat y k j • b k) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, hbi k]
    congr 1
    exact (hd_st F hF_c1 y (basisVec2 k)).symm
  have hWein'_st : ∀ y j, pD2 n' j y = ∑ k : Fin 2, B'mat y k j • pD2 f' k y := by
    intro y j
    obtain ⟨b, hbi, -, hB'_eq⟩ := hst_basis y
    let dF' : TangentSpace (𝓡 2) (stereo y) →L[ℝ] E3 := mfderiv (𝓡 2) 𝓘(ℝ, E3) F' (stereo y)
    have hTb : B' (stereo y) (b j) = ∑ k : Fin 2, B'mat y k j • b k := by
      rw [hB'_eq, ← b.sum_repr (B' (stereo y) (b j))]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [LinearMap.toMatrix_apply]
    simp only [pD2]
    rw [hd_st N' hN'_c1 y (basisVec2 j), hWeing', ← hbi j, hTb]
    change dF' (∑ k : Fin 2, B'mat y k j • b k) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, hbi k]
    congr 1
    exact (hd_st F' hF'_c1 y (basisVec2 k)).symm
  -- Regularity of Bmat and B'mat
  have hBmat_c1 : ∀ k j : Fin 2, ContDiff ℝ 1 (fun y => Bmat y k j) := fun k j => by
    show ContDiff ℝ 1 (fun y => ∑ l : Fin 2, gInv y k l * inner ℝ (pD2 n j y) (pD2 f l y))
    exact ContDiff.sum fun l _ => ((hgInv_c2 k l).of_le (by norm_num)).mul
      ((contDiff_pD2 (m := 1) (by norm_num) hn_c2 j).inner ℝ
        (contDiff_pD2 (m := 1) (by norm_num) hf_c3 l))
  have hB'mat_c1 : ∀ k j : Fin 2, ContDiff ℝ 1 (fun y => B'mat y k j) := fun k j => by
    show ContDiff ℝ 1 (fun y => ∑ l : Fin 2, gInv y k l * inner ℝ (pD2 n' j y) (pD2 f' l y))
    exact ContDiff.sum fun l _ => ((hgInv_c2 k l).of_le (by norm_num)).mul
      ((contDiff_pD2 (m := 1) (by norm_num) hn'_c2 j).inner ℝ
        (contDiff_pD2 (m := 1) (by norm_num) hf'_c3 l))
  -- Gauss and Codazzi in stereo coordinates for both Bmat and B'mat!
  obtain ⟨hgauss_f, hcodB⟩ := stereo_gauss_codazzi g gInv Γ hdet_pos hg_mul_inv hinv_mul_g
    F N Bmat hF_c3 hN_c2 (fun _ _ _ => rfl) hΓ_eq_f (fun p => (hN_spec p).1) (fun p => (hN_spec p).2.1)
    hBmat_c1 hWein_st
  obtain ⟨-, hcodB'⟩ := stereo_gauss_codazzi g gInv Γ hdet_pos hg_mul_inv hinv_mul_g
    F' N' B'mat hF'_c3 hN'_c2 hg_eq_f' hΓ_eq_f' (fun p => (hN'_spec p).1) (fun p => (hN'_spec p).2)
    hB'mat_c1 hWein'_st
  -- Tangential projection X^k(y) of f y - x₀
  let X : Fin 2 → E2 → ℝ := fun k y => ∑ l : Fin 2, gInv y k l * inner ℝ (f y - x₀) (pD2 f l y)
  have hX_c2 : ∀ k : Fin 2, ContDiff ℝ 2 (X k) := fun k =>
    ContDiff.sum fun l _ => (hgInv_c2 k l).mul
      (((hf_c3.of_le (by norm_num)).sub contDiff_const).inner ℝ (contDiff_pD2 (m := 2) (by norm_num) hf_c3 l))
  have hdecomp_f : ∀ y : E2, f y - x₀ = (∑ k : Fin 2, X k y • pD2 f k y) + h (stereo y) • n y := by
    intro y
    have hnf : ∀ k : Fin 2, inner ℝ (n y) (pD2 f k y) = 0 := by
      intro k; simp only [pD2, n, Function.comp_apply]; rw [hd_st F hF_c1 y (basisVec2 k)]; exact (hN_spec _).2.1 _
    have hdet' : 0 < g y 0 0 * g y 1 1 - g y 0 1 * g y 1 0 := by
      have := hdet_pos y; rwa [Matrix.det_fin_two] at this
    exact decomp_E3_basis (fun k => pD2 f k y) (n y) (g y) (gInv y)
      (fun _ _ => rfl) (hg_mul_inv y) hdet' (hN_spec _).1 hnf (f y - x₀)
  -- Covariant derivative of X: ∂_i X^k + ∑_l Γ^k_{il} X^l = δ_{ik} - h Bmat^k_i
  have hdX_eq : ∀ y i k, partialDeriv2 (X k) i y + ∑ l : Fin 2, Γ k i l y * X l y =
      (if k = i then (1 : ℝ) else 0) - h (stereo y) * Bmat y k i := by
    intro y i k
    have hEq : (fun z => f z - x₀) = fun z => (X 0 z • pD2 f 0 z + X 1 z • pD2 f 1 z) +
        h (stereo z) • n z := by
      ext z; rw [hdecomp_f z, Fin.sum_univ_two]
    have hLHS : pD2 (fun z => f z - x₀) i y = pD2 f i y := by
      have h1 := (((hf_c3.contDiffAt (x := y)).differentiableAt (by norm_num)).hasFDerivAt.sub_const x₀).fderiv
      simpa [pD2] using congr_arg (fun L => L (basisVec2 i)) h1
    have hhs_c2 : ContDiff ℝ 2 (fun z => h (stereo z)) :=
      ((hf_c3.of_le (by norm_num)).sub contDiff_const).inner ℝ hn_c2
    have ht0 : ContDiff ℝ 1 (fun z => X 0 z • pD2 f 0 z) :=
      ((hX_c2 0).of_le (by norm_num)).smul (contDiff_pD2 (m := 1) (by norm_num) hf_c3 0)
    have ht1 : ContDiff ℝ 1 (fun z => X 1 z • pD2 f 1 z) :=
      ((hX_c2 1).of_le (by norm_num)).smul (contDiff_pD2 (m := 1) (by norm_num) hf_c3 1)
    have htn : ContDiff ℝ 1 (fun z => h (stereo z) • n z) :=
      (hhs_c2.of_le (by norm_num)).smul (hn_c2.of_le (by norm_num))
    have hRHS : pD2 (fun z => f z - x₀) i y =
        (∑ m : Fin 2, (partialDeriv2 (X m) i y + (∑ l : Fin 2, Γ m i l y * X l y) +
          h (stereo y) * Bmat y m i) • pD2 f m y) +
        (X 0 y * inner ℝ (pD2 (pD2 f 0) i y) (n y) + X 1 y * inner ℝ (pD2 (pD2 f 1) i y) (n y) +
          partialDeriv2 (fun z => h (stereo z)) i y) • n y := by
      conv_lhs =>
        rw [hEq, pD2_add_all (by norm_num) (by norm_num) (ht0.add ht1) htn y i,
          pD2_add_all (by norm_num) (by norm_num) ht0 ht1 y i,
          pD2_smul_all (by norm_num) (by norm_num) (hX_c2 0) (contDiff_pD2 (m := 1) (by norm_num) hf_c3 0) y i,
          pD2_smul_all (by norm_num) (by norm_num) (hX_c2 1) (contDiff_pD2 (m := 1) (by norm_num) hf_c3 1) y i,
          pD2_smul_all (by norm_num) (by norm_num) hhs_c2 hn_c2 y i,
          hgauss_f y i 0, hgauss_f y i 1, hWein_st y i]
      dsimp only [n, f, Function.comp_apply]
      simp only [Fin.sum_univ_two, smul_add, smul_smul, add_smul]
      module
    have hLHS2 : pD2 f i y = (∑ m : Fin 2, (if m = i then (1 : ℝ) else 0) • pD2 f m y) + (0 : ℝ) • n y := by
      simp
    have heq2 := hLHS2.symm.trans (hLHS.symm.trans hRHS)
    have hnf : ∀ m : Fin 2, inner ℝ (n y) (pD2 f m y) = 0 := by
      intro m; simp only [pD2, n, Function.comp_apply]; rw [hd_st F hF_c1 y (basisVec2 m)]; exact (hN_spec _).2.1 _
    have hc := unique_E3_basis_coeff (fun m => pD2 f m y) (n y) (g y) (gInv y)
      (fun _ _ => rfl) (hinv_mul_g y) hnf _ _ 0 _ heq2 k
    linarith
  -- Divergence identity for ANY C^1 Codazzi matrix Tmat (apply to B'mat - Bmat directly!)
  let Dmat : E2 → Matrix (Fin 2) (Fin 2) ℝ := fun y => B'mat y - Bmat y
  let tildeD : E2 → Matrix (Fin 2) (Fin 2) ℝ := fun y => (Dmat y).trace • 1 - Dmat y
  let W : Fin 2 → E2 → ℝ := fun i y => ∑ j : Fin 2, tildeD y i j * X j y
  let P : Fin 2 → E2 → ℝ := fun i y => s y * W i y
  have hDmat_c1 : ∀ k j : Fin 2, ContDiff ℝ 1 (fun y => Dmat y k j) := fun k j =>
    (hB'mat_c1 k j).sub (hBmat_c1 k j)
  have htildeD_c1 : ∀ i j : Fin 2, ContDiff ℝ 1 (fun y => tildeD y i j) := by
    intro i j
    match i, j with
    | 0, 0 =>
      have : (fun y => tildeD y 0 0) = fun y => Dmat y 1 1 := by
        ext y; simp [tildeD, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
      rw [this]; exact hDmat_c1 1 1
    | 0, 1 =>
      have : (fun y => tildeD y 0 1) = fun y => -Dmat y 0 1 := by
        ext y; simp [tildeD, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
      rw [this]; exact (hDmat_c1 0 1).neg
    | 1, 0 =>
      have : (fun y => tildeD y 1 0) = fun y => -Dmat y 1 0 := by
        ext y; simp [tildeD, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
      rw [this]; exact (hDmat_c1 1 0).neg
    | 1, 1 =>
      have : (fun y => tildeD y 1 1) = fun y => Dmat y 0 0 := by
        ext y; simp [tildeD, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
      rw [this]; exact hDmat_c1 0 0
  have hW_c1 : ∀ i : Fin 2, ContDiff ℝ 1 (W i) := fun i =>
    ContDiff.sum fun j _ => (htildeD_c1 i j).mul ((hX_c2 j).of_le (by norm_num))
  have hP_c1 : ∀ i : Fin 2, ContDiff ℝ 1 (P i) := fun i =>
    (hs_c2.of_le (by norm_num)).mul (hW_c1 i)
  have hdet_mat_eq : ∀ y : E2, (B'mat y).det = (Bmat y).det := by
    intro y
    obtain ⟨b, -, hBe, hB'e⟩ := hst_basis y
    have h1 : (Bmat y).det = (endomInChart B (stereo y) (extChartAt (𝓡 2) (stereo y) (stereo y))).det := by
      rw [hBe, LinearMap.det_toMatrix, (endomInChart_eq_toMatrix_self B (stereo y)).2]
    have h2 : (B'mat y).det = (endomInChart B' (stereo y) (extChartAt (𝓡 2) (stereo y) (stereo y))).det := by
      rw [hB'e, LinearMap.det_toMatrix, (endomInChart_eq_toMatrix_self B' (stereo y)).2]
    rw [h1, h2, hdet_eq (stereo y)]
  have hdiv_ident : ∀ y : E2,
      partialDeriv2 (P 0) 0 y + partialDeriv2 (P 1) 1 y =
        s y * ((B'mat y).trace - (Bmat y).trace) -
        s y * h (stereo y) * (-(B'mat y - Bmat y).det) :=
    herglotz_div_ident_pointwise s Γ Bmat B'mat X (fun y => h (stereo y))
      hs_c2 hds_eq hΓ_symm hBmat_c1 hB'mat_c1 hX_c2 hcodB hcodB' hdX_eq hdet_mat_eq
      Dmat tildeD W P rfl rfl rfl rfl hDmat_c1 htildeD_c1 hW_c1
  -- Uniform decay bound |P i y| ≤ C_P / (1 + (y 0)² + (y 1)²)
  obtain ⟨M_F, hMF_nn, hMF⟩ := exists_distortion_bound hF_c3
  obtain ⟨M_B, hMB_nn, hMB⟩ := exists_opNorm_bound_of_isC1_selfAdjoint hB_c1 hB_sa
  obtain ⟨M_B', hMB'_nn, hMB'⟩ := exists_opNorm_bound_of_isC1_selfAdjoint hB'_c1 hB'_sa
  have hS2_ne : (Set.univ : Set S2).Nonempty :=
    ⟨⟨basisVec3 2, by simp [Metric.mem_sphere, basisVec3]⟩, Set.mem_univ _⟩
  obtain ⟨p_max, -, hp_max⟩ := isCompact_univ.exists_isMaxOn hS2_ne
    (((hF_c3.continuous.sub continuous_const).norm).continuousOn)
  let R_K : ℝ := ‖F p_max - x₀‖
  have hRK_nn : 0 ≤ R_K := norm_nonneg _
  let M_W : ℝ := 3 * (M_B' + M_B) * R_K
  let C_P : ℝ := 2 * M_W * M_F
  have hCP_nn : 0 ≤ C_P := by dsimp only [C_P, M_W]; positivity
  have hW_vec_bound : ∀ y : E2, ‖W 0 y • pD2 f 0 y + W 1 y • pD2 f 1 y‖ ≤ M_W := by
    intro y
    obtain ⟨b, hbi, hBe, hB'e⟩ := hst_basis y
    have hdec := hdecomp_f y
    rw [Fin.sum_univ_two] at hdec
    have hbd := herglotz_W_vec_bound F N B B' x₀ h hF_c1 hF_iso
      (fun p => (hN_spec p).1) (fun p => (hN_spec p).2.1) M_B M_B' R_K hMB_nn hMB'_nn
      hMB hMB' (fun p => hp_max (Set.mem_univ p)) y b hbi (Bmat y) (B'mat y) hBe hB'e
      (X 0 y) (X 1 y) hdec
    simpa only [W, Fin.sum_univ_two, tildeD, Dmat, M_W, f] using hbd
  have hE_bound : ∀ (i : Fin 2) (y : E2), ‖pD2 f i y‖ ≤ 2 * M_F / (1 + (y 0) ^ 2 + (y 1) ^ 2) := by
    intro i y
    letI := fact_finrank_E3
    have hι_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 (Subtype.val : S2 → E3) :=
      contMDiff_coe_sphere (n := 2) (m := (1 : ℕ∞))
    have hle := hMF (stereo y) (mfderiv 𝓘(ℝ, E2) (𝓡 2) stereo y (basisVec2 i))
    have hFval : id (α := E3) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F (stereo y)
        (mfderiv 𝓘(ℝ, E2) (𝓡 2) stereo y (basisVec2 i))) = pD2 f i y :=
      (hd_st F hF_c1 y (basisVec2 i)).symm
    have hval : id (α := E3) (mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) (stereo y)
        (mfderiv 𝓘(ℝ, E2) (𝓡 2) stereo y (basisVec2 i))) = fderiv ℝ stereoVal y (basisVec2 i) :=
      (hd_st Subtype.val hι_c1 y (basisVec2 i)).symm
    rw [hFval, hval] at hle
    obtain ⟨hn0, hn1, -⟩ := stereoVal_deriv_norms y
    match i with
    | 0 => rw [hn0] at hle; linarith [show M_F * (2 / (1 + (y 0) ^ 2 + (y 1) ^ 2)) =
        2 * M_F / (1 + (y 0) ^ 2 + (y 1) ^ 2) by ring]
    | 1 => rw [hn1] at hle; linarith [show M_F * (2 / (1 + (y 0) ^ 2 + (y 1) ^ 2)) =
        2 * M_F / (1 + (y 0) ^ 2 + (y 1) ^ 2) by ring]
  have hP0_bd : ∀ y : E2, |P 0 y| ≤ C_P / (1 + (y 0) ^ 2 + (y 1) ^ 2) := by
    intro y
    have hcr : cross3 (W 0 y • pD2 f 0 y + W 1 y • pD2 f 1 y) (pD2 f 1 y) =
        W 0 y • cross3 (pD2 f 0 y) (pD2 f 1 y) := by
      rw [cross3_add_left, cross3_smul_left, cross3_smul_left, cross3_self, smul_zero, add_zero]
    have hnorm : |P 0 y| = ‖cross3 (W 0 y • pD2 f 0 y + W 1 y • pD2 f 1 y) (pD2 f 1 y)‖ := by
      rw [hcr, norm_smul, Real.norm_eq_abs]
      dsimp only [P, s]
      rw [abs_mul, abs_of_nonneg (norm_nonneg _), mul_comm]
    rw [hnorm]
    calc ‖cross3 (W 0 y • pD2 f 0 y + W 1 y • pD2 f 1 y) (pD2 f 1 y)‖
        ≤ ‖W 0 y • pD2 f 0 y + W 1 y • pD2 f 1 y‖ * ‖pD2 f 1 y‖ := norm_cross3_le _ _
      _ ≤ M_W * (2 * M_F / (1 + (y 0) ^ 2 + (y 1) ^ 2)) :=
          mul_le_mul (hW_vec_bound y) (hE_bound 1 y) (norm_nonneg _) (by dsimp only [M_W]; positivity)
      _ = C_P / (1 + (y 0) ^ 2 + (y 1) ^ 2) := by dsimp only [C_P]; ring
  have hP1_bd : ∀ y : E2, |P 1 y| ≤ C_P / (1 + (y 0) ^ 2 + (y 1) ^ 2) := by
    intro y
    have hcr : cross3 (pD2 f 0 y) (W 0 y • pD2 f 0 y + W 1 y • pD2 f 1 y) =
        W 1 y • cross3 (pD2 f 0 y) (pD2 f 1 y) := by
      rw [cross3_add_right, cross3_smul_right, cross3_smul_right, cross3_self, smul_zero, zero_add]
    have hnorm : |P 1 y| = ‖cross3 (pD2 f 0 y) (W 0 y • pD2 f 0 y + W 1 y • pD2 f 1 y)‖ := by
      rw [hcr, norm_smul, Real.norm_eq_abs]
      dsimp only [P, s]
      rw [abs_mul, abs_of_nonneg (norm_nonneg _), mul_comm]
    rw [hnorm]
    calc ‖cross3 (pD2 f 0 y) (W 0 y • pD2 f 0 y + W 1 y • pD2 f 1 y)‖
        ≤ ‖pD2 f 0 y‖ * ‖W 0 y • pD2 f 0 y + W 1 y • pD2 f 1 y‖ := norm_cross3_le _ _
      _ ≤ (2 * M_F / (1 + (y 0) ^ 2 + (y 1) ^ 2)) * M_W :=
          mul_le_mul (hE_bound 0 y) (hW_vec_bound y) (norm_nonneg _) (by positivity)
      _ = C_P / (1 + (y 0) ^ 2 + (y 1) ^ 2) := by dsimp only [C_P]; ring
  -- Relate (B'mat y).trace - (Bmat y).trace and -(B'mat y - Bmat y).det to endomInChart
  have hbasis_inv : ∀ y : E2,
      (B'mat y).trace - (Bmat y).trace =
        (endomInChart B' (stereo y) (extChartAt (𝓡 2) (stereo y) (stereo y))).trace -
        (endomInChart B (stereo y) (extChartAt (𝓡 2) (stereo y) (stereo y))).trace ∧
      -(B'mat y - Bmat y).det =
        -(endomInChart B' (stereo y) (extChartAt (𝓡 2) (stereo y) (stereo y)) -
          endomInChart B (stereo y) (extChartAt (𝓡 2) (stereo y) (stereo y))).det := by
    intro y
    obtain ⟨b, -, hBe, hB'e⟩ := hst_basis y
    constructor
    · rw [hB'e, hBe, ← LinearMap.trace_eq_matrix_trace ℝ b, ← LinearMap.trace_eq_matrix_trace ℝ b,
        (endomInChart_eq_toMatrix_self B' (stereo y)).1, (endomInChart_eq_toMatrix_self B (stereo y)).1]
    · rw [hB'e, hBe, ← map_sub, ← ContinuousLinearMap.toLinearMap_sub, LinearMap.det_toMatrix,
        endomInChart_sub_det_self B' B (stereo y)]
  -- Assemble the square integral bound!
  refine ⟨h, 8 * C_P, hh_cont, hh_pos, mul_nonneg (by norm_num) hCP_nn, fun R hR => ?_⟩
  have htr_c : Continuous (fun y => (B'mat y).trace - (Bmat y).trace) := by
    have hc1 : Continuous (fun y => (B'mat y).trace) := by
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
      exact (hB'mat_c1 0 0).continuous.add (hB'mat_c1 1 1).continuous
    have hc2 : Continuous (fun y => (Bmat y).trace) := by
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
      exact (hBmat_c1 0 0).continuous.add (hBmat_c1 1 1).continuous
    exact hc1.sub hc2
  have hnd_c : Continuous (fun y => -(B'mat y - Bmat y).det) := by
    simp only [Matrix.det_fin_two, Matrix.sub_apply]
    exact ((((hB'mat_c1 0 0).continuous.sub (hBmat_c1 0 0).continuous).mul
      ((hB'mat_c1 1 1).continuous.sub (hBmat_c1 1 1).continuous)).sub
      (((hB'mat_c1 0 1).continuous.sub (hBmat_c1 0 1).continuous).mul
      ((hB'mat_c1 1 0).continuous.sub (hBmat_c1 1 0).continuous))).neg
  exact herglotz_assemble_square_bound (hP_c1 0) (hP_c1 1) hCP_nn hP0_bd hP1_bd
    hs_c2.continuous (hh_cont.comp contMDiff_stereo.continuous) htr_c hnd_c
    hdiv_ident hbasis_inv hR

/-! Section 7: Final proof of `OMA.R_mo_283568_R1_H2_R1_H3_R1.H2` -/

private theorem solution_aux : OMA.R_mo_283568_R1_H2_R1_H3_R1.H2 := by
  intro _ _ K K' F F' N N' B B'
    hK_int hK'_int hF_c3 hF'_c3 hN_c2 hN'_c2 hF_iso hF'_iso
    hN_spec hN'_spec hWeing hWeing' hB_c1 hB'_c1 hB_sa hB_psd hB'_sa hB'_psd hB_det hB'_det
  -- Step 1: Pointwise nonnegativity of -(det(B' - B))
  have hnegDet_nn : ∀ p : S2,
      0 ≤ -(endomInChart B' p (extChartAt (𝓡 2) p p) -
        endomInChart B p (extChartAt (𝓡 2) p p)).det := by
    intro p
    letI : FiniteDimensional ℝ (TangentSpace (𝓡 2) p) := inferInstanceAs (FiniteDimensional ℝ E2)
    have hfin : Module.finrank ℝ (TangentSpace (𝓡 2) p) = 2 := by
      show Module.finrank ℝ E2 = 2; simp [E2]
    let ob : OrthonormalBasis (Fin 2) ℝ (TangentSpace (𝓡 2) p) :=
      (stdOrthonormalBasis ℝ (TangentSpace (𝓡 2) p)).reindex (finCongr hfin)
    let M : Matrix (Fin 2) (Fin 2) ℝ := LinearMap.toMatrix ob.toBasis ob.toBasis (B p).toLinearMap
    let M' : Matrix (Fin 2) (Fin 2) ℝ := LinearMap.toMatrix ob.toBasis ob.toBasis (B' p).toLinearMap
    have hMe : ∀ i j, M i j = inner ℝ (ob i) (B p (ob j)) := fun i j => by
      simp [M, LinearMap.toMatrix_apply, OrthonormalBasis.repr_apply_apply]
    have hM'e : ∀ i j, M' i j = inner ℝ (ob i) (B' p (ob j)) := fun i j => by
      simp [M', LinearMap.toMatrix_apply, OrthonormalBasis.repr_apply_apply]
    have hMs : M 0 1 = M 1 0 := by rw [hMe, hMe, ← hB_sa p (ob 0) (ob 1), real_inner_comm]
    have hM's : M' 0 1 = M' 1 0 := by rw [hM'e, hM'e, ← hB'_sa p (ob 0) (ob 1), real_inner_comm]
    have hM0 : 0 ≤ M 0 0 := by rw [hMe, real_inner_comm]; exact hB_psd p (ob 0)
    have hM1 : 0 ≤ M 1 1 := by rw [hMe, real_inner_comm]; exact hB_psd p (ob 1)
    have hM'0 : 0 ≤ M' 0 0 := by rw [hM'e, real_inner_comm]; exact hB'_psd p (ob 0)
    have hM'1 : 0 ≤ M' 1 1 := by rw [hM'e, real_inner_comm]; exact hB'_psd p (ob 1)
    have hMdet_nn : 0 ≤ M.det := by
      rw [Matrix.det_fin_two, ← hMs]
      -- Cauchy-Schwarz for PSD B: (B(u), v)^2 ≤ (B(u), u) (B(v), v)
      have hquad : ∀ t : ℝ, 0 ≤ M 0 0 * t ^ 2 + 2 * M 0 1 * t + M 1 1 := by
        intro t
        have hp := hB_psd p (t • ob 0 + ob 1)
        rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right] at hp
        simp only [conj_trivial] at hp
        rw [real_inner_comm (ob 0) (B p (ob 0)), real_inner_comm (ob 1) (B p (ob 0)),
          real_inner_comm (ob 0) (B p (ob 1)), real_inner_comm (ob 1) (B p (ob 1)),
          ← hMe 0 0, ← hMe 1 0, ← hMe 0 1, ← hMe 1 1, hMs] at hp
        have heq : M 0 0 * t ^ 2 + 2 * M 0 1 * t + M 1 1 =
            t * (t * M 0 0) + t * M 1 0 + (t * M 1 0 + M 1 1) := by rw [hMs]; ring
        linarith only [hp, heq]
      rcases hM0.eq_or_lt with h0 | hpos
      · have hb0 : M 0 1 = 0 := by
          by_contra hne
          have h := hquad (-((M 1 1 + 1) / (2 * M 0 1)))
          rw [← h0] at h
          have hcalc : 0 * (-((M 1 1 + 1) / (2 * M 0 1))) ^ 2 +
              2 * M 0 1 * -((M 1 1 + 1) / (2 * M 0 1)) + M 1 1 = -1 := by
            field_simp [hne]; ring
          linarith
        rw [← h0, hb0]; norm_num
      · have h := hquad (-M 0 1 / M 0 0)
        have hcalc : M 0 0 * (-M 0 1 / M 0 0) ^ 2 + 2 * M 0 1 * (-M 0 1 / M 0 0) + M 1 1 =
            (M 0 0 * M 1 1 - M 0 1 * M 0 1) / M 0 0 := by
          field_simp [hpos.ne']; ring
        rw [hcalc] at h
        exact (div_nonneg_iff.mp h).resolve_right (by intro hc; linarith) |>.1
    have hy : extChartAt (𝓡 2) p p ∈ (extChartAt (𝓡 2) p).target :=
      (extChartAt (𝓡 2) p).map_source (mem_extChartAt_source p)
    have hsymm : (extChartAt (𝓡 2) p).symm (extChartAt (𝓡 2) p p) = p :=
      (extChartAt (𝓡 2) p).left_inv (mem_extChartAt_source p)
    let ep := extChartAt (𝓡 2) p
    let dInv := mfderiv (𝓡 2) (𝓡 2) ep.symm (ep p)
    let dFwd := mfderiv (𝓡 2) (𝓡 2) ep (ep.symm (ep p))
    have hc1 := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓡 2) (x := p) hy
    have hc2 := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := 𝓡 2) (x := p) hy
    simp only [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] at hc1 hc2
    let eqv : E2 ≃ₗ[ℝ] TangentSpace (𝓡 2) (ep.symm (ep p)) :=
      { toFun := dInv, map_add' := map_add dInv, map_smul' := map_smul dInv, invFun := dFwd
        left_inv := fun w => congr_arg (fun f => f w) hc1
        right_inv := fun w => congr_arg (fun f => f w) hc2 }
    let b2 : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡 2) (ep.symm (ep p))) :=
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map eqv
    have hmatB : endomInChart B p (ep p) = LinearMap.toMatrix b2 b2 (B (ep.symm (ep p))).toLinearMap := by
      ext r c; simp only [endomInChart, LinearMap.toMatrix_apply, Matrix.of_apply, b2,
        Module.Basis.map_apply, Module.Basis.map_repr, LinearEquiv.trans_apply,
        OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
        OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
        basisVec2, ContinuousLinearMap.coe_coe]; rfl
    have hmatB' : endomInChart B' p (ep p) = LinearMap.toMatrix b2 b2 (B' (ep.symm (ep p))).toLinearMap := by
      ext r c; simp only [endomInChart, LinearMap.toMatrix_apply, Matrix.of_apply, b2,
        Module.Basis.map_apply, Module.Basis.map_repr, LinearEquiv.trans_apply,
        OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
        OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
        basisVec2, ContinuousLinearMap.coe_coe]; rfl
    have hdet_eq : M'.det = M.det := by
      rw [LinearMap.det_toMatrix, LinearMap.det_toMatrix, ← hsymm, ← LinearMap.det_toMatrix b2,
        ← LinearMap.det_toMatrix b2, ← hmatB, ← hmatB', hB_det p, hB'_det p]
    have hsub_eq : (endomInChart B' p (ep p) - endomInChart B p (ep p)).det = (M' - M).det := by
      rw [hmatB', hmatB, ← map_sub, ← ContinuousLinearMap.coe_sub, LinearMap.det_toMatrix, hsymm]
      dsimp only [M, M']
      rw [← map_sub, ← ContinuousLinearMap.coe_sub, LinearMap.det_toMatrix]
    rw [hsub_eq]
    have hle := det_sub_nonpos_of_symm_psd hMs hM's hM0 hM1 hM'0 hM'1 hMdet_nn hdet_eq
    linarith
  -- Step 2: Apply herglotz_one_side to (F, F') and symmetrically to (F', F)!
  have hdet_same : ∀ p : S2, (endomInChart B' p (extChartAt (𝓡 2) p p)).det =
      (endomInChart B p (extChartAt (𝓡 2) p p)).det := fun p => by rw [hB_det p, hB'_det p]
  obtain ⟨h, C₁, hh_cont, hh_pos, hC₁_nn, hbd₁⟩ := herglotz_one_side K F F' N N' B B'
    hK_int hF_c3 hF_iso hN_c2 hN_spec hWeing hB_c1 hB_sa
    hF'_c3 hF'_iso hN'_c2 (fun p => ⟨(hN'_spec p).1, (hN'_spec p).2.1⟩) hWeing' hB'_c1 hB'_sa hdet_same
  obtain ⟨h', C₂, hh'_cont, hh'_pos, hC₂_nn, hbd₂⟩ := herglotz_one_side K' F' F N' N B' B
    hK'_int hF'_c3 hF'_iso hN'_c2 hN'_spec hWeing' hB'_c1 hB'_sa
    hF_c3 hF_iso hN_c2 (fun p => ⟨(hN_spec p).1, (hN_spec p).2.1⟩) hWeing hB_c1 hB_sa (fun p => (hdet_same p).symm)
  -- Show s_F(y) = s_{F'}(y) for all y : E2 (same induced metric g!)
  have hs_same : ∀ y : E2, ‖cross3 (pD2 (F' ∘ stereo) 0 y) (pD2 (F' ∘ stereo) 1 y)‖ =
      ‖cross3 (pD2 (F ∘ stereo) 0 y) (pD2 (F ∘ stereo) 1 y)‖ := by
    intro y
    have hF1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 F := hF_c3.of_le (by norm_num)
    have hF'1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 F' := hF'_c3.of_le (by norm_num)
    have hst : ∀ (G : S2 → E3), ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 G → ∀ i : Fin 2,
        pD2 (G ∘ stereo) i y = mfderiv (𝓡 2) 𝓘(ℝ, E3) G (stereo y)
          (mfderiv 𝓘(ℝ, E2) (𝓡 2) stereo y (basisVec2 i)) := by
      intro G hG i
      have h1 : MDifferentiableAt (𝓡 2) 𝓘(ℝ, E3) G (stereo y) := (hG _).mdifferentiableAt (by simp)
      have h2 : MDifferentiableAt 𝓘(ℝ, E2) (𝓡 2) stereo y := (contMDiff_stereo y).mdifferentiableAt (by simp)
      have hc := congr_arg (fun T => T (basisVec2 i)) (mfderiv_comp y h1 h2)
      have hmf : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E3) (G ∘ stereo) y = fderiv ℝ (G ∘ stereo) y := mfderiv_eq_fderiv
      rw [hmf] at hc; exact hc
    have hsq : ‖cross3 (pD2 (F' ∘ stereo) 0 y) (pD2 (F' ∘ stereo) 1 y)‖ ^ 2 =
        ‖cross3 (pD2 (F ∘ stereo) 0 y) (pD2 (F ∘ stereo) 1 y)‖ ^ 2 := by
      let v0 := mfderiv 𝓘(ℝ, E2) (𝓡 2) stereo y (basisVec2 0)
      let v1 := mfderiv 𝓘(ℝ, E2) (𝓡 2) stereo y (basisVec2 1)
      have hi_eq : ∀ i j : Fin 2, inner ℝ (pD2 (F' ∘ stereo) i y) (pD2 (F' ∘ stereo) j y) =
          inner ℝ (pD2 (F ∘ stereo) i y) (pD2 (F ∘ stereo) j y) := by
        intro i j
        have h1 := hF'_iso (stereo y) (mfderiv 𝓘(ℝ, E2) (𝓡 2) stereo y (basisVec2 i))
          (mfderiv 𝓘(ℝ, E2) (𝓡 2) stereo y (basisVec2 j))
        have h2 := hF_iso (stereo y) (mfderiv 𝓘(ℝ, E2) (𝓡 2) stereo y (basisVec2 i))
          (mfderiv 𝓘(ℝ, E2) (𝓡 2) stereo y (basisVec2 j))
        rw [hst F' hF'1 i, hst F' hF'1 j, hst F hF1 i, hst F hF1 j]
        exact h1.trans h2.symm
      rw [norm_sq_cross3, norm_sq_cross3, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hi_eq 0 0, hi_eq 1 1, hi_eq 0 1]
    nlinarith [norm_nonneg (cross3 (pD2 (F' ∘ stereo) 0 y) (pD2 (F' ∘ stereo) 1 y)),
      norm_nonneg (cross3 (pD2 (F ∘ stereo) 0 y) (pD2 (F ∘ stereo) 1 y))]
  -- Also det(B - B') = det(B' - B) for 2×2 matrices!
  have hdet_symm : ∀ p : S2,
      (endomInChart B p (extChartAt (𝓡 2) p p) - endomInChart B' p (extChartAt (𝓡 2) p p)).det =
      (endomInChart B' p (extChartAt (𝓡 2) p p) - endomInChart B p (extChartAt (𝓡 2) p p)).det := by
    intro p
    rw [Matrix.det_fin_two, Matrix.det_fin_two]
    simp only [Matrix.sub_apply]; ring
  -- Step 3: Continuity of negDet on S2
  have hnegDet_cont : Continuous (fun p : S2 => -(endomInChart B' p (extChartAt (𝓡 2) p p) -
      endomInChart B p (extChartAt (𝓡 2) p p)).det) := by
    rw [continuous_iff_continuousAt]
    intro p₀
    let e := extChartAt (𝓡 2) p₀
    have hopen : IsOpen e.target := isOpen_extChartAt_target p₀
    have hy₀ : e p₀ ∈ e.target := e.map_source (mem_extChartAt_source p₀)
    let ψ : E2 → ℝ := fun y => -(endomInChart B' p₀ y - endomInChart B p₀ y).det
    have hψ_cont : ContinuousAt ψ (e p₀) := by
      have hc : ContinuousOn ψ e.target := by
        simp only [ψ, Matrix.det_fin_two, Matrix.sub_apply]
        exact ((((hB'_c1 p₀ 0 0).continuousOn.sub (hB_c1 p₀ 0 0).continuousOn).mul
          ((hB'_c1 p₀ 1 1).continuousOn.sub (hB_c1 p₀ 1 1).continuousOn)).sub
          (((hB'_c1 p₀ 0 1).continuousOn.sub (hB_c1 p₀ 0 1).continuousOn).mul
          ((hB'_c1 p₀ 1 0).continuousOn.sub (hB_c1 p₀ 1 0).continuousOn))).neg
      exact hc.continuousAt (hopen.mem_nhds hy₀)
    have hev : (fun p : S2 => -(endomInChart B' p (extChartAt (𝓡 2) p p) -
        endomInChart B p (extChartAt (𝓡 2) p p)).det) =ᶠ[𝓝 p₀] (ψ ∘ e) := by
      filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 2) p₀] with q hq
      have hqt : e q ∈ e.target := e.map_source hq
      have hqsymm : e.symm (e q) = q := e.left_inv hq
      have hqt2 : extChartAt (𝓡 2) q q ∈ (extChartAt (𝓡 2) q).target :=
        (extChartAt (𝓡 2) q).map_source (mem_extChartAt_source q)
      have hqsymm2 : (extChartAt (𝓡 2) q).symm (extChartAt (𝓡 2) q q) = q :=
        (extChartAt (𝓡 2) q).left_inv (mem_extChartAt_source q)
      have hdet_ch : ∀ (r : S2) (y : E2) (hy : y ∈ (extChartAt (𝓡 2) r).target),
          (endomInChart B' r y - endomInChart B r y).det =
            LinearMap.det (B' ((extChartAt (𝓡 2) r).symm y) - B ((extChartAt (𝓡 2) r).symm y)).toLinearMap := by
        intro r y hy
        let er := extChartAt (𝓡 2) r
        let dInv := mfderiv (𝓡 2) (𝓡 2) er.symm y
        let dFwd := mfderiv (𝓡 2) (𝓡 2) er (er.symm y)
        have hc1 := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓡 2) (x := r) hy
        have hc2 := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := 𝓡 2) (x := r) hy
        simp only [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] at hc1 hc2
        let eqv : E2 ≃ₗ[ℝ] TangentSpace (𝓡 2) (er.symm y) :=
          { toFun := dInv, map_add' := map_add dInv, map_smul' := map_smul dInv, invFun := dFwd
            left_inv := fun w => congr_arg (fun f => f w) hc1
            right_inv := fun w => congr_arg (fun f => f w) hc2 }
        let b : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡 2) (er.symm y)) :=
          (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map eqv
        have hmatB : endomInChart B r y = LinearMap.toMatrix b b (B (er.symm y)).toLinearMap := by
          ext k j; simp only [endomInChart, LinearMap.toMatrix_apply, Matrix.of_apply, b,
            Module.Basis.map_apply, Module.Basis.map_repr, LinearEquiv.trans_apply,
            OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
            OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
            basisVec2, ContinuousLinearMap.coe_coe]; rfl
        have hmatB' : endomInChart B' r y = LinearMap.toMatrix b b (B' (er.symm y)).toLinearMap := by
          ext k j; simp only [endomInChart, LinearMap.toMatrix_apply, Matrix.of_apply, b,
            Module.Basis.map_apply, Module.Basis.map_repr, LinearEquiv.trans_apply,
            OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
            OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
            basisVec2, ContinuousLinearMap.coe_coe]; rfl
        rw [hmatB', hmatB, ← map_sub, ← ContinuousLinearMap.coe_sub, LinearMap.det_toMatrix]
      dsimp only [ψ, Function.comp_apply]
      rw [hdet_ch q (extChartAt (𝓡 2) q q) hqt2, hdet_ch p₀ (e q) hqt]
      have hdet_congr : ∀ {x y : S2}, x = y →
          LinearMap.det (B' x - B x).toLinearMap = LinearMap.det (B' y - B y).toLinearMap := by
        rintro x _ rfl; rfl
      exact congr_arg Neg.neg (hdet_congr (hqsymm2.trans hqsymm.symm))
    exact (hψ_cont.comp (continuousAt_extChartAt (I := 𝓡 2) p₀)).congr hev.symm
  -- Step 4: Combine hbd₁ and hbd₂ to show I₁(R₀) = 0 for all R₀ ≥ 0!
  let s : E2 → ℝ := fun y => ‖cross3 (pD2 (F ∘ stereo) 0 y) (pD2 (F ∘ stereo) 1 y)‖
  have hs_cont : Continuous s := by
    have hf3 : ContDiff ℝ 3 (F ∘ stereo) := contMDiff_iff_contDiff.mp (hF_c3.comp (contMDiff_stereo.of_le (WithTop.coe_le_coe.mpr le_top)))
    have hc0 : Continuous (pD2 (F ∘ stereo) 0) := (contDiff_pD2 (m := 2) (by norm_num) hf3 0).continuous
    have hc1 : Continuous (pD2 (F ∘ stereo) 1) := (contDiff_pD2 (m := 2) (by norm_num) hf3 1).continuous
    have hcr : Continuous (fun y => cross3 (pD2 (F ∘ stereo) 0 y) (pD2 (F ∘ stereo) 1 y)) := by
      unfold cross3
      have ha : ∀ i : Fin 3, Continuous (fun y => pD2 (F ∘ stereo) 0 y i) := fun i =>
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).continuous.comp hc0
      have hb : ∀ i : Fin 3, Continuous (fun y => pD2 (F ∘ stereo) 1 y i) := fun i =>
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).continuous.comp hc1
      exact (((((ha 1).mul (hb 2)).sub ((ha 2).mul (hb 1))).smul continuous_const).add
        ((((ha 2).mul (hb 0)).sub ((ha 0).mul (hb 2))).smul continuous_const)).add
        ((((ha 0).mul (hb 1)).sub ((ha 1).mul (hb 0))).smul continuous_const)
    exact hcr.norm
  let φ₁ : ℝ × ℝ → ℝ := fun p => s (mkE2 p.1 p.2) * h (stereo (mkE2 p.1 p.2)) *
    (-(endomInChart B' (stereo (mkE2 p.1 p.2)) (extChartAt (𝓡 2) (stereo (mkE2 p.1 p.2)) (stereo (mkE2 p.1 p.2))) -
       endomInChart B (stereo (mkE2 p.1 p.2)) (extChartAt (𝓡 2) (stereo (mkE2 p.1 p.2)) (stereo (mkE2 p.1 p.2)))).det)
  have hφ₁_cont : Continuous φ₁ :=
    ((hs_cont.comp continuous_mkE2).mul (hh_cont.comp (contMDiff_stereo.continuous.comp continuous_mkE2))).mul
      (hnegDet_cont.comp (contMDiff_stereo.continuous.comp continuous_mkE2))
  have hφ₁_nn : ∀ a b : ℝ, 0 ≤ φ₁ (a, b) := fun a b =>
    mul_nonneg (mul_nonneg (norm_nonneg _) (hh_pos _).le) (hnegDet_nn _)
  have hI₁_zero : ∀ R₀ : ℝ, 0 ≤ R₀ → (∫ b in (-R₀)..R₀, ∫ a in (-R₀)..R₀, φ₁ (a, b)) = 0 := by
    intro R₀ hR₀
    have hnn : 0 ≤ ∫ b in (-R₀)..R₀, ∫ a in (-R₀)..R₀, φ₁ (a, b) :=
      intervalIntegral.integral_nonneg (by linarith) fun b _ =>
        intervalIntegral.integral_nonneg (by linarith) fun a _ => hφ₁_nn a b
    by_contra hne
    have hpos : 0 < ∫ b in (-R₀)..R₀, ∫ a in (-R₀)..R₀, φ₁ (a, b) := lt_of_le_of_ne hnn (Ne.symm hne)
    set I₀ := ∫ b in (-R₀)..R₀, ∫ a in (-R₀)..R₀, φ₁ (a, b)
    let R : ℝ := max R₀ ((C₁ + C₂ + 1) / I₀)
    have hR_ge : R₀ ≤ R := le_max_left _ _
    have hR_nn : 0 ≤ R := le_trans hR₀ hR_ge
    have hR_pos : 0 < R := lt_of_lt_of_le (div_pos (by linarith) hpos) (le_max_right _ _)
    have h1 := hbd₁ R hR_nn
    have h2 := hbd₂ R hR_nn
    dsimp only at h1 h2
    -- Rewrite h2 in terms of the same s and negated trDiff and same negDet!
    have hJ_neg : (∫ b in (-R)..R, ∫ a in (-R)..R,
          ‖cross3 (pD2 (F' ∘ stereo) 0 (mkE2 a b)) (pD2 (F' ∘ stereo) 1 (mkE2 a b))‖ *
            ((endomInChart B (stereo (mkE2 a b)) (extChartAt (𝓡 2) (stereo (mkE2 a b)) (stereo (mkE2 a b)))).trace -
             (endomInChart B' (stereo (mkE2 a b)) (extChartAt (𝓡 2) (stereo (mkE2 a b)) (stereo (mkE2 a b)))).trace)) =
        -(∫ b in (-R)..R, ∫ a in (-R)..R,
          s (mkE2 a b) *
            ((endomInChart B' (stereo (mkE2 a b)) (extChartAt (𝓡 2) (stereo (mkE2 a b)) (stereo (mkE2 a b)))).trace -
             (endomInChart B (stereo (mkE2 a b)) (extChartAt (𝓡 2) (stereo (mkE2 a b)) (stereo (mkE2 a b)))).trace)) := by
      have hinner : ∀ b : ℝ,
          (∫ a in (-R)..R, ‖cross3 (pD2 (F' ∘ stereo) 0 (mkE2 a b)) (pD2 (F' ∘ stereo) 1 (mkE2 a b))‖ *
            ((endomInChart B (stereo (mkE2 a b)) (extChartAt (𝓡 2) (stereo (mkE2 a b)) (stereo (mkE2 a b)))).trace -
             (endomInChart B' (stereo (mkE2 a b)) (extChartAt (𝓡 2) (stereo (mkE2 a b)) (stereo (mkE2 a b)))).trace)) =
          -(∫ a in (-R)..R, s (mkE2 a b) *
            ((endomInChart B' (stereo (mkE2 a b)) (extChartAt (𝓡 2) (stereo (mkE2 a b)) (stereo (mkE2 a b)))).trace -
             (endomInChart B (stereo (mkE2 a b)) (extChartAt (𝓡 2) (stereo (mkE2 a b)) (stereo (mkE2 a b)))).trace)) := by
        intro b
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun a _ => ?_
        rw [hs_same (mkE2 a b)]; dsimp only [s]; ring
      simp_rw [hinner]
      exact intervalIntegral.integral_neg
    have hI₂_nn : 0 ≤ ∫ b in (-R)..R, ∫ a in (-R)..R,
        ‖cross3 (pD2 (F' ∘ stereo) 0 (mkE2 a b)) (pD2 (F' ∘ stereo) 1 (mkE2 a b))‖ * h' (stereo (mkE2 a b)) *
          -(endomInChart B (stereo (mkE2 a b)) (extChartAt (𝓡 2) (stereo (mkE2 a b)) (stereo (mkE2 a b))) -
            endomInChart B' (stereo (mkE2 a b)) (extChartAt (𝓡 2) (stereo (mkE2 a b)) (stereo (mkE2 a b)))).det := by
      refine intervalIntegral.integral_nonneg (by linarith) fun b _ =>
        intervalIntegral.integral_nonneg (by linarith) fun a _ => ?_
      rw [hdet_symm]
      exact mul_nonneg (mul_nonneg (norm_nonneg _) (hh'_pos _).le) (hnegDet_nn _)
    rw [hJ_neg] at h2
    rw [abs_le] at h1 h2
    have hI₁_le : ∫ b in (-R)..R, ∫ a in (-R)..R, φ₁ (a, b) ≤ (C₁ + C₂) * R / (1 + R ^ 2) := by
      have hsum : (∫ b in (-R)..R, ∫ a in (-R)..R, φ₁ (a, b)) +
          (∫ b in (-R)..R, ∫ a in (-R)..R,
            ‖cross3 (pD2 (F' ∘ stereo) 0 (mkE2 a b)) (pD2 (F' ∘ stereo) 1 (mkE2 a b))‖ * h' (stereo (mkE2 a b)) *
              -(endomInChart B (stereo (mkE2 a b)) (extChartAt (𝓡 2) (stereo (mkE2 a b)) (stereo (mkE2 a b))) -
                endomInChart B' (stereo (mkE2 a b)) (extChartAt (𝓡 2) (stereo (mkE2 a b)) (stereo (mkE2 a b)))).det) ≤
          C₁ * R / (1 + R ^ 2) + C₂ * R / (1 + R ^ 2) := by
        dsimp only [φ₁, s] at *
        linarith [h1.1, h2.1]
      have hrhs : C₁ * R / (1 + R ^ 2) + C₂ * R / (1 + R ^ 2) = (C₁ + C₂) * R / (1 + R ^ 2) := by ring
      linarith
    have hmono := square_integral_mono hφ₁_cont hφ₁_nn hR₀ hR_ge
    have hbd_small : (C₁ + C₂) * R / (1 + R ^ 2) < I₀ := by
      have hden : 0 < 1 + R ^ 2 := by positivity
      rw [div_lt_iff₀ hden]
      have hR_big : (C₁ + C₂ + 1) / I₀ ≤ R := le_max_right _ _
      have hmul : C₁ + C₂ + 1 ≤ I₀ * R := by
        have := (div_le_iff₀ hpos).mp hR_big
        linarith
      nlinarith
    linarith
  -- Step 5: Deduce det(B' - B) = 0 on S² \ {north}, then at north by continuity!
  have hzero_st : ∀ y : E2,
      (endomInChart B' (stereo y) (extChartAt (𝓡 2) (stereo y) (stereo y)) -
        endomInChart B (stereo y) (extChartAt (𝓡 2) (stereo y) (stereo y))).det = 0 := by
    intro y
    have hφ0 := eq_zero_of_square_integral_zero hφ₁_cont hφ₁_nn hI₁_zero (y 0) (y 1)
    have hmk : mkE2 (y 0) (y 1) = y := by ext i; fin_cases i <;> simp [mkE2, basisVec2]
    dsimp only [φ₁] at hφ0
    rw [hmk] at hφ0
    have hs_pos : 0 < s y := by
      have hF1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 F := hF_c3.of_le (by norm_num)
      have hd_st : ∀ v : E2, fderiv ℝ (F ∘ stereo) y v =
          mfderiv (𝓡 2) 𝓘(ℝ, E3) F (stereo y) (mfderiv 𝓘(ℝ, E2) (𝓡 2) stereo y v) := by
        intro v
        have h1 : MDifferentiableAt (𝓡 2) 𝓘(ℝ, E3) F (stereo y) := (hF1 _).mdifferentiableAt (by simp)
        have h2 : MDifferentiableAt 𝓘(ℝ, E2) (𝓡 2) stereo y := (contMDiff_stereo y).mdifferentiableAt (by simp)
        have hc := congr_arg (fun T => T v) (mfderiv_comp y h1 h2)
        have hmf : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E3) (F ∘ stereo) y = fderiv ℝ (F ∘ stereo) y := mfderiv_eq_fderiv
        rw [hmf] at hc; exact hc
      let dSt : E2 →L[ℝ] TangentSpace (𝓡 2) (stereo y) := mfderiv 𝓘(ℝ, E2) (𝓡 2) stereo y
      have hd_inj : Function.Injective dSt := mfderiv_stereo_injective y
      set v0 := dSt (basisVec2 0)
      set v1 := dSt (basisVec2 1)
      have hv0_ne : v0 ≠ 0 := by
        intro h0; have := hd_inj (h0.trans (map_zero _).symm)
        have hc := congr_arg (fun v : E2 => v 0) this
        simp [basisVec2] at hc
      have hlin : ∀ c : ℝ, v1 - c • v0 ≠ 0 := by
        intro c hc
        have hsub : dSt (basisVec2 1 - c • basisVec2 0) = 0 := by
          rw [map_sub, map_smul]; exact hc
        have hzero := hd_inj (hsub.trans (map_zero _).symm)
        have h1 := congr_arg (fun v : E2 => v 1) hzero
        have h1' : (basisVec2 1) 1 - c * (basisVec2 0) 1 = (0 : E2) 1 := h1
        simp only [basisVec2, PiLp.single_apply, Fin.isValue, ite_true,
          show (1 : Fin 2) ≠ 0 by decide, ite_false, mul_zero, sub_zero] at h1'
        change (1 : ℝ) = 0 at h1'; norm_num at h1'
      have hg00_pos : 0 < inner ℝ v0 v0 := real_inner_self_pos.mpr hv0_ne
      let c : ℝ := inner ℝ v1 v0 / inner ℝ v0 v0
      have hpos : 0 < inner ℝ (v1 - c • v0) (v1 - c • v0) := real_inner_self_pos.mpr (hlin c)
      have hident : inner ℝ (v1 - c • v0) (v1 - c • v0) =
          (inner ℝ v0 v0 * inner ℝ v1 v1 - (inner ℝ v0 v1) ^ 2) / inner ℝ v0 v0 := by
        rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
          inner_smul_left, inner_smul_right]
        simp only [conj_trivial, c]
        rw [real_inner_comm v0 v1]
        field_simp [hg00_pos.ne']; ring
      rw [hident] at hpos
      have hdetp := (div_pos_iff_of_pos_right hg00_pos).mp hpos
      have hsq : (s y) ^ 2 = inner ℝ v0 v0 * inner ℝ v1 v1 - (inner ℝ v0 v1) ^ 2 := by
        dsimp only [s, pD2]
        have h00 : inner ℝ (fderiv ℝ (F ∘ stereo) y (basisVec2 0)) (fderiv ℝ (F ∘ stereo) y (basisVec2 0)) =
            inner ℝ v0 v0 := by rw [hd_st (basisVec2 0)]; exact hF_iso (stereo y) v0 v0
        have h11 : inner ℝ (fderiv ℝ (F ∘ stereo) y (basisVec2 1)) (fderiv ℝ (F ∘ stereo) y (basisVec2 1)) =
            inner ℝ v1 v1 := by rw [hd_st (basisVec2 1)]; exact hF_iso (stereo y) v1 v1
        have h01 : inner ℝ (fderiv ℝ (F ∘ stereo) y (basisVec2 0)) (fderiv ℝ (F ∘ stereo) y (basisVec2 1)) =
            inner ℝ v0 v1 := by rw [hd_st (basisVec2 0), hd_st (basisVec2 1)]; exact hF_iso (stereo y) v0 v1
        rw [norm_sq_cross3, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, h00, h11, h01]
      nlinarith [norm_nonneg (cross3 (pD2 (F ∘ stereo) 0 y) (pD2 (F ∘ stereo) 1 y))]
    have hsh_pos : 0 < s y * h (stereo y) := mul_pos hs_pos (hh_pos (stereo y))
    have hneg0 : -(endomInChart B' (stereo y) (extChartAt (𝓡 2) (stereo y) (stereo y)) -
        endomInChart B (stereo y) (extChartAt (𝓡 2) (stereo y) (stereo y))).det = 0 :=
      (mul_eq_zero.mp hφ0).resolve_left hsh_pos.ne'
    linarith
  intro p
  by_cases hp : (p : E3) ≠ basisVec3 2
  · obtain ⟨y, rfl⟩ := stereo_surj_ne_north p hp
    exact hzero_st y
  · push Not at hp
    -- p is the north pole: approximate by stereo (n, 0) as n → ∞!
    have htend : Tendsto (fun n : ℕ => stereo (mkE2 (n : ℝ) 0)) atTop (𝓝 p) := by
      rw [tendsto_subtype_rng, Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
      refine ⟨max N 1, fun n hn => ?_⟩
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (le_trans (le_max_right _ _) hn)
      have hnN : 2 / ε < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr (le_trans (le_max_left _ _) hn))
      rw [dist_eq_norm, hp]
      have hd_pos : 0 < 1 + (n : ℝ) ^ 2 := by positivity
      have h0 : ((stereo (mkE2 (n : ℝ) 0) : E3) - basisVec3 2) 0 = 2 * (n : ℝ) / (1 + (n : ℝ) ^ 2) := by
        simp [stereo, stereoVal, mkE2, basisVec2, basisVec3_apply, div_eq_inv_mul]
      have h1 : ((stereo (mkE2 (n : ℝ) 0) : E3) - basisVec3 2) 1 = 0 := by
        simp [stereo, stereoVal, mkE2, basisVec2, basisVec3_apply]
      have h2 : ((stereo (mkE2 (n : ℝ) 0) : E3) - basisVec3 2) 2 = -2 / (1 + (n : ℝ) ^ 2) := by
        have hv : (stereo (mkE2 (n : ℝ) 0) : E3) 2 = ((n : ℝ) ^ 2 - 1) / (1 + (n : ℝ) ^ 2) := by
          simp [stereo, stereoVal, mkE2, basisVec2, basisVec3_apply, div_eq_inv_mul]
        change (stereo (mkE2 (n : ℝ) 0) : E3) 2 - (basisVec3 2) 2 = _
        rw [hv, basisVec3_apply]; simp only [ite_true]; field_simp [hd_pos.ne']; ring
      have hsq : ‖(stereo (mkE2 (n : ℝ) 0) : E3) - basisVec3 2‖ ^ 2 = 4 / (1 + (n : ℝ) ^ 2) := by
        rw [norm_sq_E3_eq, h0, h1, h2]; field_simp [hd_pos.ne']; ring
      have hlt_sq : 4 / (1 + (n : ℝ) ^ 2) < ε ^ 2 := by
        rw [div_lt_iff₀ hd_pos]
        have hmul : 2 < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hnN
        have hsq_lt : 4 < ((n : ℝ) * ε) ^ 2 := by nlinarith only [hmul]
        have hre : ((n : ℝ) * ε) ^ 2 = ε ^ 2 * (n : ℝ) ^ 2 := by ring
        nlinarith only [hsq_lt, hre, sq_nonneg ε]
      nlinarith only [hsq, hlt_sq, norm_nonneg ((stereo (mkE2 (n : ℝ) 0) : E3) - basisVec3 2), hε]
    have hcomp : Tendsto (fun n : ℕ => -(endomInChart B' (stereo (mkE2 (n : ℝ) 0))
          (extChartAt (𝓡 2) (stereo (mkE2 (n : ℝ) 0)) (stereo (mkE2 (n : ℝ) 0))) -
        endomInChart B (stereo (mkE2 (n : ℝ) 0))
          (extChartAt (𝓡 2) (stereo (mkE2 (n : ℝ) 0)) (stereo (mkE2 (n : ℝ) 0)))).det)
        atTop (𝓝 (-(endomInChart B' p (extChartAt (𝓡 2) p p) -
          endomInChart B p (extChartAt (𝓡 2) p p)).det)) :=
      hnegDet_cont.continuousAt.tendsto.comp htend
    have h0seq : (fun n : ℕ => -(endomInChart B' (stereo (mkE2 (n : ℝ) 0))
          (extChartAt (𝓡 2) (stereo (mkE2 (n : ℝ) 0)) (stereo (mkE2 (n : ℝ) 0))) -
        endomInChart B (stereo (mkE2 (n : ℝ) 0))
          (extChartAt (𝓡 2) (stereo (mkE2 (n : ℝ) 0)) (stereo (mkE2 (n : ℝ) 0)))).det) =
        fun _ : ℕ => (0 : ℝ) := by
      ext n; rw [hzero_st (mkE2 (n : ℝ) 0), neg_zero]
    rw [h0seq] at hcomp
    have hlim0 := tendsto_nhds_unique hcomp tendsto_const_nhds
    linarith

end OMA.P_mo_283568_R1_H2_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_283568_R1_H2_R1_H3_R1.H2 :=
  OMA.P_mo_283568_R1_H2_R1_H3_R1_H2.solution_aux
