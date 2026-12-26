import OMAReductions.R_mo_295430_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_295430_R1_H1

open OMA.S_mo_295430 MeasureTheory

private lemma norm_gt_one {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = (n : ℝ)) :
    1 < ‖z‖ := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : (1 : ℝ) < ‖z‖ ^ 2 := by linarith
  nlinarith [norm_nonneg z]

private lemma z_ne_zero {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = (n : ℝ)) :
    z ≠ 0 := by
  intro h
  have h1 := norm_gt_one hn hz
  rw [h, norm_zero] at h1
  linarith

private lemma norm_inv_lt_one {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = (n : ℝ)) :
    ‖z⁻¹‖ < 1 := by
  have h1 := norm_gt_one hn hz
  rw [norm_inv]
  exact inv_lt_one_of_one_lt₀ h1

private lemma summable_bound {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = (n : ℝ)) :
    Summable (fun j : ℕ => (n : ℝ) * ‖z⁻¹‖ ^ (j + 1)) := by
  have hlt := norm_inv_lt_one hn hz
  have hgeom : Summable (fun j : ℕ => ‖z⁻¹‖ ^ j) :=
    summable_geometric_of_lt_one (norm_nonneg _) hlt
  have hshift : Summable (fun j : ℕ => ‖z⁻¹‖ ^ (j + 1)) := by
    simpa [pow_succ'] using hgeom.mul_left ‖z⁻¹‖
  exact hshift.mul_left (n : ℝ)

private lemma summable_digits_term {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = (n : ℝ))
    (d : ℕ → Fin n) :
    Summable (fun j : ℕ => ((d j).val : ℂ) * (z⁻¹) ^ (j + 1)) := by
  refine Summable.of_norm_bounded (summable_bound hn hz) fun j => ?_
  rw [norm_mul, norm_pow, Complex.norm_natCast]
  have hd : ((d j).val : ℝ) ≤ (n : ℝ) := by exact_mod_cast (d j).isLt.le
  gcongr

private lemma norm_digits_le {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = (n : ℝ))
    (d : ℕ → Fin n) :
    ‖digits (n := n) z d‖ ≤ ∑' j : ℕ, (n : ℝ) * ‖z⁻¹‖ ^ (j + 1) := by
  have hsum := summable_digits_term hn hz d
  calc
    ‖digits (n := n) z d‖ ≤ ∑' j : ℕ, ‖((d j).val : ℂ) * (z⁻¹) ^ (j + 1)‖ :=
      norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' j : ℕ, (n : ℝ) * ‖z⁻¹‖ ^ (j + 1) := by
      refine Summable.tsum_le_tsum (fun j => ?_) hsum.norm (summable_bound hn hz)
      rw [norm_mul, norm_pow, Complex.norm_natCast]
      have hd : ((d j).val : ℝ) ≤ (n : ℝ) := by exact_mod_cast (d j).isLt.le
      gcongr

private lemma words_im_zero {n : ℕ} {z : ℂ} (hzim : z.im = 0) :
    ∀ k : ℕ, ∀ w ∈ words n z k, w.im = 0
  | 0, w, hw => by
    rw [words, Set.mem_singleton_iff] at hw
    simp [hw]
  | k + 1, w, hw => by
    rcases hw with ⟨y, hy, d, -, rfl⟩
    have hyim := words_im_zero hzim k y hy
    simp [Complex.add_im, Complex.mul_im, hzim, hyim]

private lemma z_im_ne_zero {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = (n : ℝ))
    (hcov : Covers n z) : z.im ≠ 0 := by
  intro hzim
  obtain ⟨a, ha, hIa⟩ := hcov Complex.I
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp ha
  have haim : a.im = 0 := words_im_zero hzim k a hk
  obtain ⟨d, hd⟩ := hIa
  have hinv_im : (z⁻¹).im = 0 := by
    simp [Complex.inv_im, hzim]
  have hpow_im : ∀ m : ℕ, ((z⁻¹) ^ m).im = 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Complex.mul_im, ih, hinv_im]
      ring
  have hdig_im : (digits (n := n) z d).im = 0 := by
    change Complex.imCLM (∑' j : ℕ, ((d j).val : ℂ) * (z⁻¹) ^ (j + 1)) = 0
    rw [Complex.imCLM.map_tsum (summable_digits_term hn hz d)]
    have hzero : ∀ j : ℕ, Complex.imCLM (((d j).val : ℂ) * (z⁻¹) ^ (j + 1)) = 0 := by
      intro j
      change (((d j).val : ℂ) * (z⁻¹) ^ (j + 1)).im = 0
      rw [Complex.mul_im, Complex.natCast_im, zero_mul, add_zero, hpow_im (j + 1), mul_zero]
    simp_rw [hzero]
    simp
  have hIim := congrArg Complex.im hd
  rw [hdig_im, Complex.sub_im, Complex.I_im, haim, sub_zero] at hIim
  norm_num at hIim

private lemma tile_isCompact {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = (n : ℝ)) :
    IsCompact (tile n z) := by
  have hcont : Continuous (digits (n := n) z) := by
    refine continuous_tsum (u := fun j : ℕ => (n : ℝ) * ‖z⁻¹‖ ^ (j + 1))
      (fun j => ?_) (summable_bound hn hz) (fun j d => ?_)
    · have h1 : Continuous (fun d : ℕ → Fin n => ((d j).val : ℂ)) :=
        (continuous_of_discreteTopology (f := fun x : Fin n => (x.val : ℂ))).comp
          (continuous_apply j)
      exact h1.mul continuous_const
    · rw [norm_mul, norm_pow, Complex.norm_natCast]
      have hd : ((d j).val : ℝ) ≤ (n : ℝ) := by exact_mod_cast (d j).isLt.le
      gcongr
  exact isCompact_range hcont

private lemma words_finite (n : ℕ) (z : ℂ) : ∀ k : ℕ, (words n z k).Finite
  | 0 => Set.finite_singleton 0
  | k + 1 => by
    have ih := words_finite n z k
    have hsub : words n z (k + 1) ⊆
        (fun p : ℂ × ℕ => z * p.1 + (p.2 : ℂ)) '' (words n z k ×ˢ Set.Iio n) := by
      intro x hx
      rcases hx with ⟨y, hy, d, hd, rfl⟩
      exact ⟨(y, d), ⟨hy, hd⟩, rfl⟩
    exact ((ih.prod (Set.finite_Iio n)).image _).subset hsub

private lemma integers_countable (n : ℕ) (z : ℂ) : (integers n z).Countable :=
  Set.countable_iUnion fun k => (words_finite n z k).countable

private lemma zero_mem_integers (n : ℕ) (z : ℂ) : (0 : ℂ) ∈ integers n z :=
  Set.mem_iUnion.mpr ⟨0, Set.mem_singleton 0⟩

private lemma mul_add_mem_integers {n : ℕ} {z y : ℂ} {d : ℕ}
    (hy : y ∈ integers n z) (hd : d < n) : z * y + (d : ℂ) ∈ integers n z := by
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hy
  exact Set.mem_iUnion.mpr ⟨k + 1, ⟨y, hk, d, hd, rfl⟩⟩

private lemma words_mono {n : ℕ} {z : ℂ} (hn : 2 ≤ n) :
    ∀ k : ℕ, words n z k ⊆ words n z (k + 1)
  | 0, x, hx => by
    rw [words, Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨0, Set.mem_singleton 0, 0, by omega, by simp⟩
  | k + 1, x, hx => by
    rcases hx with ⟨y, hy, d, hd, rfl⟩
    exact ⟨y, words_mono hn k hy, d, hd, rfl⟩

private lemma words_mono_le {n : ℕ} {z : ℂ} (hn : 2 ≤ n) {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) :
    words n z k₁ ⊆ words n z k₂ := by
  induction hle with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact ih.trans (words_mono hn _)

private def evalWord (n : ℕ) (z : ℂ) : ∀ k : ℕ, (Fin k → Fin n) → ℂ
  | 0, _ => 0
  | k + 1, u => z * evalWord n z k (fun i => u i.castSucc) + ((u (Fin.last k)).val : ℂ)

private lemma range_evalWord (n : ℕ) (z : ℂ) :
    ∀ k : ℕ, Set.range (evalWord n z k) = words n z k
  | 0 => by
    ext x
    simp [evalWord, words]
  | k + 1 => by
    have ih := range_evalWord n z k
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨evalWord n z k (fun i => u i.castSucc), ?_, (u (Fin.last k)).val,
        (u (Fin.last k)).isLt, rfl⟩
      rw [← ih]
      exact ⟨_, rfl⟩
    · rintro ⟨y, hy, d, hd, rfl⟩
      rw [← ih] at hy
      obtain ⟨u, rfl⟩ := hy
      refine ⟨Fin.snoc u ⟨d, hd⟩, ?_⟩
      simp only [evalWord, Fin.snoc_castSucc, Fin.snoc_last]

private lemma tile_mul_z {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = (n : ℝ)) :
    (fun x : ℂ => z * x) '' tile n z =
      ⋃ d : Fin n, (fun t : ℂ => (d.val : ℂ) + t) '' tile n z := by
  have hz0 := z_ne_zero hn hz
  ext x
  constructor
  · rintro ⟨_, ⟨d, rfl⟩, rfl⟩
    refine Set.mem_iUnion.mpr ⟨d 0, digits (n := n) z (fun j => d (j + 1)), ⟨_, rfl⟩, ?_⟩
    have hsum := summable_digits_term hn hz d
    have htsum : digits (n := n) z d =
        ((d 0).val : ℂ) * z⁻¹ + ∑' j : ℕ, ((d (j + 1)).val : ℂ) * (z⁻¹) ^ (j + 2) := by
      unfold digits
      rw [hsum.tsum_eq_zero_add]
      simp
    have hsum' : Summable (fun j : ℕ => ((d (j + 1)).val : ℂ) * (z⁻¹) ^ (j + 2)) :=
      (summable_nat_add_iff 1).mpr hsum
    have hmul : z * ∑' j : ℕ, ((d (j + 1)).val : ℂ) * (z⁻¹) ^ (j + 2) =
        digits (n := n) z (fun j => d (j + 1)) := by
      rw [← hsum'.tsum_mul_left]
      unfold digits
      congr 1
      ext j
      rw [pow_succ' z⁻¹ (j + 1)]
      have hzz : z * z⁻¹ = 1 := mul_inv_cancel₀ hz0
      calc
        z * (((d (j + 1)).val : ℂ) * (z⁻¹ * (z⁻¹) ^ (j + 1)))
            = ((d (j + 1)).val : ℂ) * ((z * z⁻¹) * (z⁻¹) ^ (j + 1)) := by ring
        _ = ((d (j + 1)).val : ℂ) * (z⁻¹) ^ (j + 1) := by rw [hzz, one_mul]
    dsimp only
    rw [htsum, mul_add, hmul]
    have hzz : z * z⁻¹ = 1 := mul_inv_cancel₀ hz0
    calc
      ((d 0).val : ℂ) + digits (n := n) z (fun j => d (j + 1))
          = ((d 0).val : ℂ) * (z * z⁻¹) + digits (n := n) z (fun j => d (j + 1)) := by
            rw [hzz, mul_one]
      _ = z * (((d 0).val : ℂ) * z⁻¹) + digits (n := n) z (fun j => d (j + 1)) := by ring
  · intro hx
    obtain ⟨d0, _, ⟨d, rfl⟩, rfl⟩ := Set.mem_iUnion.mp hx
    let d' : ℕ → Fin n := fun j => Nat.casesOn j d0 d
    refine ⟨digits (n := n) z d', ⟨d', rfl⟩, ?_⟩
    have hsum := summable_digits_term hn hz d'
    have htsum : digits (n := n) z d' =
        (d0.val : ℂ) * z⁻¹ + ∑' j : ℕ, ((d j).val : ℂ) * (z⁻¹) ^ (j + 2) := by
      unfold digits
      rw [hsum.tsum_eq_zero_add]
      simp [d']
    have hsum' : Summable (fun j : ℕ => ((d j).val : ℂ) * (z⁻¹) ^ (j + 2)) := by
      have := (summable_nat_add_iff 1).mpr hsum
      simpa [d'] using this
    have hmul : z * ∑' j : ℕ, ((d j).val : ℂ) * (z⁻¹) ^ (j + 2) = digits (n := n) z d := by
      rw [← hsum'.tsum_mul_left]
      unfold digits
      congr 1
      ext j
      rw [pow_succ' z⁻¹ (j + 1)]
      have hzz : z * z⁻¹ = 1 := mul_inv_cancel₀ hz0
      calc
        z * (((d j).val : ℂ) * (z⁻¹ * (z⁻¹) ^ (j + 1)))
            = ((d j).val : ℂ) * ((z * z⁻¹) * (z⁻¹) ^ (j + 1)) := by ring
        _ = ((d j).val : ℂ) * (z⁻¹) ^ (j + 1) := by rw [hzz, one_mul]
    dsimp only
    rw [htsum, mul_add, hmul]
    have hzz : z * z⁻¹ = 1 := mul_inv_cancel₀ hz0
    calc
      z * ((d0.val : ℂ) * z⁻¹) + digits (n := n) z d
          = (d0.val : ℂ) * (z * z⁻¹) + digits (n := n) z d := by ring
      _ = (d0.val : ℂ) + digits (n := n) z d := by rw [hzz, mul_one]

private lemma tile_mul_z_pow {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = (n : ℝ)) :
    ∀ k : ℕ, (fun x : ℂ => z ^ k * x) '' tile n z =
      ⋃ u : Fin k → Fin n, (fun t : ℂ => evalWord n z k u + t) '' tile n z
  | 0 => by
    ext x
    simp [evalWord]
  | k + 1 => by
    have ih := tile_mul_z_pow hn hz k
    have h1 := tile_mul_z hn hz
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      dsimp only
      have hstep : z ^ (k + 1) * t = z * (z ^ k * t) := by ring
      rw [hstep]
      have hmem : z ^ k * t ∈ ⋃ u : Fin k → Fin n,
          (fun s : ℂ => evalWord n z k u + s) '' tile n z := by
        rw [← ih]; exact ⟨t, ht, rfl⟩
      obtain ⟨u, s, hs, hsu⟩ := Set.mem_iUnion.mp hmem
      have hzs : z * s ∈ ⋃ d : Fin n, (fun r : ℂ => (d.val : ℂ) + r) '' tile n z := by
        rw [← h1]; exact ⟨s, hs, rfl⟩
      obtain ⟨d, r, hr, hdr⟩ := Set.mem_iUnion.mp hzs
      dsimp only at hsu hdr
      refine Set.mem_iUnion.mpr ⟨Fin.snoc u d, r, hr, ?_⟩
      dsimp only
      simp only [evalWord, Fin.snoc_castSucc, Fin.snoc_last]
      calc
        z * evalWord n z k u + (d.val : ℂ) + r
            = z * evalWord n z k u + ((d.val : ℂ) + r) := by ring
        _ = z * evalWord n z k u + z * s := by rw [hdr]
        _ = z * (evalWord n z k u + s) := by ring
        _ = z * (z ^ k * t) := by rw [hsu]
    · intro hx
      obtain ⟨u, r, hr, rfl⟩ := Set.mem_iUnion.mp hx
      simp only [evalWord]
      have hzs : (u (Fin.last k)).val + r ∈ (fun x : ℂ => z * x) '' tile n z := by
        rw [h1]
        exact Set.mem_iUnion.mpr ⟨u (Fin.last k), r, hr, rfl⟩
      obtain ⟨s, hs, hzs_eq⟩ := hzs
      dsimp only at hzs_eq
      have hys : evalWord n z k (fun i => u i.castSucc) + s ∈
          (fun x : ℂ => z ^ k * x) '' tile n z := by
        rw [ih]
        exact Set.mem_iUnion.mpr ⟨fun i => u i.castSucc, s, hs, rfl⟩
      obtain ⟨t, ht, hyt_eq⟩ := hys
      dsimp only at hyt_eq
      refine ⟨t, ht, ?_⟩
      calc
        z ^ (k + 1) * t = z * (z ^ k * t) := by ring
        _ = z * (evalWord n z k (fun i => u i.castSucc) + s) := by rw [hyt_eq]
        _ = z * evalWord n z k (fun i => u i.castSucc) + z * s := by ring
        _ = z * evalWord n z k (fun i => u i.castSucc) + (((u (Fin.last k)).val : ℂ) + r) := by
            rw [hzs_eq]
        _ = z * evalWord n z k (fun i => u i.castSucc) + ((u (Fin.last k)).val : ℂ) + r := by ring

private lemma volume_translate_eq (a : ℂ) (s : Set ℂ) :
    volume ((fun t : ℂ => a + t) '' s) = volume s := by
  have heq : (fun t : ℂ => a + t) '' s = (fun x : ℂ => x + (-a)) ⁻¹' s := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨t, ht, rfl⟩
      simpa using ht
    · intro hx
      exact ⟨x + (-a), hx, by ring⟩
  rw [heq, MeasureTheory.measure_preimage_add_right]

private lemma det_mulLeft_complex (w : ℂ) :
    LinearMap.det (LinearMap.mulLeft ℝ w) = ‖w‖ ^ 2 := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  have h00 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI (LinearMap.mulLeft ℝ w) 0 0 =
      w.re := by
    simp [LinearMap.toMatrix_apply]
  have h10 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI (LinearMap.mulLeft ℝ w) 1 0 =
      w.im := by
    simp [LinearMap.toMatrix_apply]
  have h01 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI (LinearMap.mulLeft ℝ w) 0 1 =
      -w.im := by
    simp [LinearMap.toMatrix_apply]
  have h11 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI (LinearMap.mulLeft ℝ w) 1 1 =
      w.re := by
    simp [LinearMap.toMatrix_apply]
  rw [h00, h10, h01, h11]
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

private lemma volume_mul_complex (w : ℂ) (s : Set ℂ) :
    volume ((fun x : ℂ => w * x) '' s) = ENNReal.ofReal (‖w‖ ^ 2) * volume s := by
  have h := MeasureTheory.Measure.addHaar_image_linearMap (volume : Measure ℂ)
    (LinearMap.mulLeft ℝ w) s
  rw [det_mulLeft_complex, abs_of_nonneg (sq_nonneg ‖w‖)] at h
  exact h

private lemma finite_of_separated_bounded {S : Set ℂ} {δ R : ℝ}
    (hδ : 0 < δ) (hsep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → δ ≤ ‖a - b‖)
    (hbdd : ∀ a ∈ S, ‖a‖ ≤ R) : S.Finite := by
  by_contra hinf
  have hne : S.Infinite := hinf
  let e : ℕ ↪ S := hne.natEmbedding
  have hmem : ∀ k : ℕ, (e k : ℂ) ∈ Metric.closedBall (0 : ℂ) R := by
    intro k
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hbdd (e k) (e k).2
  obtain ⟨x, _, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall (0 : ℂ) R).tendsto_subseq hmem
  have hcauchy : CauchySeq (fun k => (e (φ k) : ℂ)) := hφ_lim.cauchySeq
  rw [Metric.cauchySeq_iff] at hcauchy
  obtain ⟨N, hN⟩ := hcauchy δ hδ
  have hlt : dist (e (φ N) : ℂ) (e (φ (N + 1)) : ℂ) < δ :=
    hN N le_rfl (N + 1) (Nat.le_succ N)
  have hne_val : (e (φ N) : ℂ) ≠ (e (φ (N + 1)) : ℂ) := by
    intro heq
    have h1 : φ N = φ (N + 1) := e.injective (Subtype.ext heq)
    have h2 : N < N + 1 := Nat.lt_succ_self N
    exact (hφ_mono h2).ne h1
  have hge : δ ≤ ‖(e (φ N) : ℂ) - (e (φ (N + 1)) : ℂ)‖ :=
    hsep _ (e (φ N)).2 _ (e (φ (N + 1))).2 hne_val
  rw [dist_eq_norm] at hlt
  linarith

private lemma digits_prepend_k {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = (n : ℝ))
    (d : ℕ → Fin n) (k : ℕ) (s : ℕ → Fin n) :
    (∑ j ∈ Finset.range k, ((d j).val : ℂ) * (z⁻¹) ^ (j + 1)) +
        (z⁻¹) ^ k * digits (n := n) z s ∈ tile n z := by
  let e : ℕ → Fin n := fun j => if j < k then d j else s (j - k)
  refine ⟨e, ?_⟩
  have hsum := summable_digits_term hn hz e
  unfold digits
  rw [← hsum.sum_add_tsum_nat_add k]
  have h1 : ∑ j ∈ Finset.range k, ((e j).val : ℂ) * (z⁻¹) ^ (j + 1) =
      ∑ j ∈ Finset.range k, ((d j).val : ℂ) * (z⁻¹) ^ (j + 1) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j < k := Finset.mem_range.mp hj
    simp [e, hjk]
  have h2 : ∑' j : ℕ, ((e (j + k)).val : ℂ) * (z⁻¹) ^ (j + k + 1) =
      (z⁻¹) ^ k * ∑' j : ℕ, ((s j).val : ℂ) * (z⁻¹) ^ (j + 1) := by
    rw [← (summable_digits_term hn hz s).tsum_mul_left]
    congr 1
    ext j
    have hnot : ¬ (j + k < k) := by omega
    simp only [e, hnot, ↓reduceIte, Nat.add_sub_cancel]
    have hpow : (z⁻¹) ^ (j + k + 1) = (z⁻¹) ^ k * (z⁻¹) ^ (j + 1) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow]
    ring
  rw [h1, h2]

end OMA.P_mo_295430_R1_H1

open OMA.S_mo_295430 OMA.P_mo_295430_R1_H1 MeasureTheory

theorem OMA.solution : OMA.R_mo_295430_R1.H1 := by
  intro n z hn hz hcov
  have hz0 : z ≠ 0 := z_ne_zero hn hz
  have him : z.im ≠ 0 := z_im_ne_zero hn hz hcov
  have hTcomp : IsCompact (tile n z) := tile_isCompact hn hz
  have hTclosed : IsClosed (tile n z) := hTcomp.isClosed
  have hTmeas : MeasurableSet (tile n z) := hTclosed.measurableSet
  have hTlt : volume (tile n z) < ⊤ := hTcomp.measure_lt_top
  let R_tile : ℝ := ∑' j : ℕ, (n : ℝ) * ‖z⁻¹‖ ^ (j + 1)
  have hTbdd : ∀ t ∈ tile n z, ‖t‖ ≤ R_tile := by
    rintro _ ⟨d, rfl⟩
    exact norm_digits_le hn hz d
  have hR_nonneg : 0 ≤ R_tile :=
    tsum_nonneg fun j => mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (norm_nonneg _) _)
  have hcov_union : (⋃ a : integers n z, (fun t : ℂ => (a : ℂ) + t) '' tile n z) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨a, ha, hxa⟩ := hcov x
    exact ⟨⟨a, ha⟩, x - a, hxa, by ring⟩
  have : Countable (integers n z) := (integers_countable n z).to_subtype
  have hclosed_trans : ∀ a : ℂ, IsClosed ((fun t : ℂ => a + t) '' tile n z) := fun a => by
    have h := (Homeomorph.addLeft a).isClosed_image (s := tile n z)
    exact h.mpr hTclosed
  obtain ⟨a_int, ha_int⟩ :=
    nonempty_interior_of_iUnion_of_closed (fun a : integers n z => hclosed_trans a.1) hcov_union
  have hTint_ne : (interior (tile n z)).Nonempty := by
    obtain ⟨y, hy⟩ := ha_int
    refine ⟨y - a_int.1, ?_⟩
    let hhomeo := Homeomorph.addLeft a_int.1
    have hpre : hhomeo ⁻¹' ((fun t : ℂ => a_int.1 + t) '' tile n z) = tile n z := by
      ext t
      simp [hhomeo]
    rw [← hpre, ← hhomeo.preimage_interior]
    simpa [hhomeo] using hy
  obtain ⟨x0, hx0⟩ := hTint_ne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x0 hx0
  have hball_sub : Metric.ball x0 r ⊆ tile n z := hball.trans interior_subset
  have hvol : 0 < volume (tile n z) := by
    have hbpos : 0 < volume (Metric.ball x0 r) :=
      Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hr)
    exact lt_of_lt_of_le hbpos (measure_mono hball_sub)
  have heval_disj : ∀ k : ℕ, ∀ u v : Fin k → Fin n, u ≠ v →
      volume (((fun t => evalWord n z k u + t) '' tile n z) ∩
        ((fun t => evalWord n z k v + t) '' tile n z)) = 0 := by
    intro k u v huv
    let A : (Fin k → Fin n) → Set ℂ := fun w => (fun t => evalWord n z k w + t) '' tile n z
    have hAmeas : ∀ w, MeasurableSet (A w) := fun w => (hclosed_trans _).measurableSet
    have hAvol : ∀ w, volume (A w) = volume (tile n z) := fun w => volume_translate_eq _ _
    have hUeq : (⋃ w : Fin k → Fin n, A w) = (fun x : ℂ => z ^ k * x) '' tile n z :=
      (tile_mul_z_pow hn hz k).symm
    have hUvol : volume (⋃ w : Fin k → Fin n, A w) = ((n : ENNReal) ^ k) * volume (tile n z) := by
      rw [hUeq, volume_mul_complex, norm_pow, ← pow_mul, mul_comm k 2, pow_mul, hz]
      rw [ENNReal.ofReal_pow (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
    have hUfin : volume (⋃ w : Fin k → Fin n, A w) ≠ ⊤ := by
      rw [hUvol]
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top n)) hTlt.ne
    let rest : Finset (Fin k → Fin n) := Finset.univ.erase u |>.erase v
    have hsub : (⋃ w : Fin k → Fin n, A w) ⊆ (A u ∪ A v) ∪ (⋃ w ∈ rest, A w) := by
      intro x hx
      obtain ⟨w, hw⟩ := Set.mem_iUnion.mp hx
      by_cases hwu : w = u
      · exact Or.inl (Or.inl (hwu ▸ hw))
      · by_cases hwv : w = v
        · exact Or.inl (Or.inr (hwv ▸ hw))
        · exact Or.inr (Set.mem_iUnion₂.mpr ⟨w, by simp [rest, hwu, hwv], hw⟩)
    have hle1 : volume (⋃ w : Fin k → Fin n, A w) ≤
        volume (A u ∪ A v) + ∑ w ∈ rest, volume (A w) := by
      calc
        volume (⋃ w : Fin k → Fin n, A w)
            ≤ volume ((A u ∪ A v) ∪ (⋃ w ∈ rest, A w)) := measure_mono hsub
        _ ≤ volume (A u ∪ A v) + volume (⋃ w ∈ rest, A w) := measure_union_le _ _
        _ ≤ volume (A u ∪ A v) + ∑ w ∈ rest, volume (A w) :=
            add_le_add le_rfl (measure_biUnion_finset_le rest A)
    have hadd_inter : volume (A u ∪ A v) + volume (A u ∩ A v) = volume (A u) + volume (A v) :=
      measure_union_add_inter (A u) (hAmeas v)
    have hsum_eq : volume (A u) + volume (A v) + ∑ w ∈ rest, volume (A w) =
        volume (⋃ w : Fin k → Fin n, A w) := by
      have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
      have hu_mem : u ∈ (Finset.univ : Finset (Fin k → Fin n)) := Finset.mem_univ u
      have hsum1 : ∑ w : Fin k → Fin n, volume (A w) =
          volume (A u) + volume (A v) + ∑ w ∈ rest, volume (A w) := by
        rw [← Finset.add_sum_erase _ _ hu_mem, ← Finset.add_sum_erase _ _ hv_mem]
        simp only [rest]
        ring
      rw [← hsum1, hUvol]
      simp only [hAvol, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow]
    have hle2 : volume (⋃ w : Fin k → Fin n, A w) + volume (A u ∩ A v) ≤
        volume (⋃ w : Fin k → Fin n, A w) + 0 := by
      conv_rhs => rw [add_zero, ← hsum_eq]
      calc
        volume (⋃ w : Fin k → Fin n, A w) + volume (A u ∩ A v)
            ≤ (volume (A u ∪ A v) + ∑ w ∈ rest, volume (A w)) + volume (A u ∩ A v) :=
          add_le_add hle1 le_rfl
        _ = (volume (A u ∪ A v) + volume (A u ∩ A v)) + ∑ w ∈ rest, volume (A w) := by ring
        _ = volume (A u) + volume (A v) + ∑ w ∈ rest, volume (A w) := by rw [hadd_inter]
    exact le_antisymm ((ENNReal.add_le_add_iff_left hUfin).mp hle2) zero_le
  have heval_inj : ∀ k : ℕ, Function.Injective (evalWord n z k) := by
    intro k u v heq
    by_contra huv
    have h0 := heval_disj k u v huv
    rw [heq, Set.inter_self, volume_translate_eq] at h0
    exact hvol.ne' h0
  have hdisj : ∀ a ∈ integers n z, ∀ b ∈ integers n z, a ≠ b →
      volume (((fun t => a + t) '' tile n z) ∩ ((fun t => b + t) '' tile n z)) = 0 := by
    intro a ha b hb hab
    obtain ⟨k1, hk1⟩ := Set.mem_iUnion.mp ha
    obtain ⟨k2, hk2⟩ := Set.mem_iUnion.mp hb
    let k := max k1 k2
    have hak : a ∈ words n z k := words_mono_le hn (le_max_left k1 k2) hk1
    have hbk : b ∈ words n z k := words_mono_le hn (le_max_right k1 k2) hk2
    rw [← range_evalWord] at hak hbk
    obtain ⟨u, rfl⟩ := hak
    obtain ⟨v, rfl⟩ := hbk
    have huv : u ≠ v := fun h => hab (by rw [h])
    exact heval_disj k u v huv
  have hsep : ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ integers n z, ∀ b ∈ integers n z, a ≠ b → δ ≤ ‖a - b‖ := by
    refine ⟨2 * r, by linarith, fun a ha b hb hab => ?_⟩
    by_contra hlt
    push Not at hlt
    let Ua : Set ℂ := (fun t => a + t) '' Metric.ball x0 r
    let Ub : Set ℂ := (fun t => b + t) '' Metric.ball x0 r
    have hUa_open : IsOpen Ua := (Homeomorph.addLeft a).isOpen_image.mpr Metric.isOpen_ball
    have hUb_open : IsOpen Ub := (Homeomorph.addLeft b).isOpen_image.mpr Metric.isOpen_ball
    let m : ℂ := x0 + (a + b) / 2
    have hm_Ua : m ∈ Ua := by
      refine ⟨x0 + (b - a) / 2, ?_, by ring⟩
      rw [Metric.mem_ball, dist_eq_norm]
      have h1 : x0 + (b - a) / 2 - x0 = -(a - b) / 2 := by ring
      rw [h1, norm_div, norm_neg, Complex.norm_ofNat]
      linarith
    have hm_Ub : m ∈ Ub := by
      refine ⟨x0 + (a - b) / 2, ?_, by ring⟩
      rw [Metric.mem_ball, dist_eq_norm]
      have h1 : x0 + (a - b) / 2 - x0 = (a - b) / 2 := by ring
      rw [h1, norm_div, Complex.norm_ofNat]
      linarith
    have hpos : 0 < volume (Ua ∩ Ub) :=
      (hUa_open.inter hUb_open).measure_pos volume ⟨m, hm_Ua, hm_Ub⟩
    have hsub : Ua ∩ Ub ⊆ ((fun t => a + t) '' tile n z) ∩ ((fun t => b + t) '' tile n z) :=
      Set.inter_subset_inter (Set.image_mono hball_sub) (Set.image_mono hball_sub)
    have h0 := hdisj a ha b hb hab
    have hpos' : 0 < volume (((fun t => a + t) '' tile n z) ∩ ((fun t => b + t) '' tile n z)) :=
      lt_of_lt_of_le hpos (measure_mono hsub)
    exact hpos'.ne' h0
  obtain ⟨δ, hδ, hsep_fn⟩ := hsep
  have hzero_int : (0 : ℂ) ∈ interior (tile n z) := by
    let F : Set ℂ := { w : ℂ | w ∈ integers n z ∧ ‖w‖ ≤ 1 + R_tile }
    have hFfin : F.Finite :=
      finite_of_separated_bounded hδ (fun a ha b hb hab => hsep_fn a ha.1 b hb.1 hab)
        (fun a ha => ha.2)
    have hexK : ∃ K : ℕ, F ⊆ words n z K := by
      have hmem : ∀ w ∈ hFfin.toFinset, ∃ k : ℕ, w ∈ words n z k := fun w hw =>
        Set.mem_iUnion.mp (hFfin.mem_toFinset.mp hw).1
      choose fk hfk using hmem
      let K : ℕ := hFfin.toFinset.attach.sup (fun x => fk x.1 x.2)
      refine ⟨K, fun w hw => ?_⟩
      have hwf : w ∈ hFfin.toFinset := hFfin.mem_toFinset.mpr hw
      have hle : fk w hwf ≤ K :=
        Finset.le_sup (f := fun x : { x // x ∈ hFfin.toFinset } => fk x.1 x.2)
          (Finset.mem_attach _ ⟨w, hwf⟩)
      exact words_mono_le hn hle (hfk w hwf)
    obtain ⟨K, hFK⟩ := hexK
    have hball1 : Metric.ball (0 : ℂ) 1 ⊆ (fun x : ℂ => z ^ K * x) '' tile n z := by
      intro x hx
      rw [Metric.mem_ball, dist_zero_right] at hx
      obtain ⟨a, ha, hxa⟩ := hcov x
      have ha_norm : ‖a‖ ≤ 1 + R_tile := by
        have h1 : a = x - (x - a) := by ring
        rw [h1]
        calc
          ‖x - (x - a)‖ ≤ ‖x‖ + ‖x - a‖ := norm_sub_le _ _
          _ ≤ 1 + R_tile := add_le_add hx.le (hTbdd _ hxa)
      have haK : a ∈ words n z K := hFK ⟨ha, ha_norm⟩
      rw [← range_evalWord] at haK
      obtain ⟨u, rfl⟩ := haK
      rw [tile_mul_z_pow hn hz K]
      exact Set.mem_iUnion.mpr ⟨u, x - evalWord n z K u, hxa, by ring⟩
    have hzK0 : z ^ K ≠ 0 := pow_ne_zero K hz0
    have hball0 : Metric.ball (0 : ℂ) (‖z ^ K‖⁻¹) ⊆ tile n z := by
      intro y hy
      rw [Metric.mem_ball, dist_zero_right] at hy
      have hzy : z ^ K * y ∈ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right, norm_mul]
        have hposK : 0 < ‖z ^ K‖ := norm_pos_iff.mpr hzK0
        calc
          ‖z ^ K‖ * ‖y‖ < ‖z ^ K‖ * ‖z ^ K‖⁻¹ := mul_lt_mul_of_pos_left hy hposK
          _ = 1 := mul_inv_cancel₀ hposK.ne'
      obtain ⟨t, ht, hteq⟩ := hball1 hzy
      have : t = y := mul_left_cancel₀ hzK0 hteq
      exact this ▸ ht
    have hr0 : 0 < ‖z ^ K‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hzK0)
    exact interior_maximal hball0 Metric.isOpen_ball (Metric.mem_ball_self hr0)
  let S0 : Set ℂ := ⋃ w ∈ (fun y => z * y) '' integers n z, (fun t => w + t) '' tile n z
  let U : ℕ → Set ℂ := fun d => (fun x : ℂ => (d : ℂ) + x) '' S0
  have hU_eq : ∀ d : ℕ,
      U d = ⋃ y ∈ integers n z, (fun t : ℂ => (z * y + (d : ℂ)) + t) '' tile n z := by
    intro d
    ext x
    simp only [U, S0, Set.mem_image, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨s, ⟨w, ⟨y, hy, rfl⟩, t, ht, rfl⟩, rfl⟩
      exact ⟨y, hy, t, ht, by ring⟩
    · rintro ⟨y, hy, t, ht, rfl⟩
      exact ⟨z * y + t, ⟨z * y, ⟨y, hy, rfl⟩, t, ht, rfl⟩, by ring⟩
  have hU0 : U 0 = S0 := by
    ext x
    simp [U]
  have hU_cover : (⋃ d : Fin n, U d.val) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨a, ha, hxa⟩ := hcov x
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp ha
    cases k with
    | zero =>
      rw [words, Set.mem_singleton_iff] at hk
      subst hk
      refine ⟨⟨0, by omega⟩, ?_⟩
      rw [hU_eq]
      exact Set.mem_iUnion₂.mpr ⟨0, zero_mem_integers n z, x - 0, hxa, by simp⟩
    | succ m =>
      rcases hk with ⟨y, hy, d, hd, rfl⟩
      refine ⟨⟨d, hd⟩, ?_⟩
      rw [hU_eq]
      exact Set.mem_iUnion₂.mpr ⟨y, Set.mem_iUnion.mpr ⟨m, hy⟩, x - (z * y + (d : ℂ)), hxa, by ring⟩
  have hU_disj : ∀ d1 d2 : ℕ, d1 < n → d2 < n → d1 ≠ d2 → volume (U d1 ∩ U d2) = 0 := by
    intro d1 d2 hd1 hd2 hne
    rw [hU_eq d1, hU_eq d2]
    have hsub : (⋃ y1 ∈ integers n z, (fun t => (z * y1 + (d1 : ℂ)) + t) '' tile n z) ∩
        (⋃ y2 ∈ integers n z, (fun t => (z * y2 + (d2 : ℂ)) + t) '' tile n z) ⊆
        ⋃ y1 ∈ integers n z, ⋃ y2 ∈ integers n z,
          (((fun t => (z * y1 + (d1 : ℂ)) + t) '' tile n z) ∩
            ((fun t => (z * y2 + (d2 : ℂ)) + t) '' tile n z)) := by
      intro x hx
      rcases hx with ⟨h1, h2⟩
      obtain ⟨y1, hy1, hx1⟩ := Set.mem_iUnion₂.mp h1
      obtain ⟨y2, hy2, hx2⟩ := Set.mem_iUnion₂.mp h2
      exact Set.mem_iUnion₂.mpr ⟨y1, hy1, Set.mem_iUnion₂.mpr ⟨y2, hy2, hx1, hx2⟩⟩
    refine measure_mono_null hsub ?_
    refine (measure_biUnion_null_iff (integers_countable n z)).mpr fun y1 hy1 => ?_
    refine (measure_biUnion_null_iff (integers_countable n z)).mpr fun y2 hy2 => ?_
    have hw1 : z * y1 + (d1 : ℂ) ∈ integers n z := mul_add_mem_integers hy1 hd1
    have hw2 : z * y2 + (d2 : ℂ) ∈ integers n z := mul_add_mem_integers hy2 hd2
    have hneq : z * y1 + (d1 : ℂ) ≠ z * y2 + (d2 : ℂ) := by
      intro heq
      obtain ⟨k1, hk1⟩ := Set.mem_iUnion.mp hy1
      obtain ⟨k2, hk2⟩ := Set.mem_iUnion.mp hy2
      let k := max k1 k2
      have h1k : y1 ∈ words n z k := words_mono_le hn (le_max_left k1 k2) hk1
      have h2k : y2 ∈ words n z k := words_mono_le hn (le_max_right k1 k2) hk2
      rw [← range_evalWord] at h1k h2k
      obtain ⟨u1, rfl⟩ := h1k
      obtain ⟨u2, rfl⟩ := h2k
      let v1 : Fin (k + 1) → Fin n := Fin.snoc u1 ⟨d1, hd1⟩
      let v2 : Fin (k + 1) → Fin n := Fin.snoc u2 ⟨d2, hd2⟩
      have hv_eq : evalWord n z (k + 1) v1 = evalWord n z (k + 1) v2 := by
        simpa [evalWord, v1, v2] using heq
      have hv12 : v1 = v2 := heval_inj (k + 1) hv_eq
      have hlast := congrFun hv12 (Fin.last k)
      simp only [v1, v2, Fin.snoc_last, Fin.mk.injEq] at hlast
      exact hne hlast
    exact hdisj _ hw1 _ hw2 hneq
  have hS0_diff_Un : volume (S0 \ U n) = 0 := by
    have hcov1 : (⋃ d ∈ Finset.Ico 1 (n + 1), U d) = Set.univ := by
      ext x
      simp only [Set.mem_iUnion, Finset.mem_Ico, Set.mem_univ, iff_true]
      have hx : x - 1 ∈ Set.univ := Set.mem_univ _
      rw [← hU_cover] at hx
      obtain ⟨d, hd⟩ := Set.mem_iUnion.mp hx
      refine ⟨d.val + 1, ⟨by omega, by omega⟩, ?_⟩
      obtain ⟨s, hs, hse⟩ := hd
      refine ⟨s, hs, ?_⟩
      push_cast
      linear_combination hse
    have hsub : S0 \ U n ⊆ ⋃ d ∈ Finset.Ico 1 n, (U 0 ∩ U d) := by
      intro x ⟨hxS, hxn⟩
      have hx1 : x ∈ ⋃ d ∈ Finset.Ico 1 (n + 1), U d := by rw [hcov1]; trivial
      obtain ⟨d, hd, hxd⟩ := Set.mem_iUnion₂.mp hx1
      rw [Finset.mem_Ico] at hd
      have hdlt : d < n := by
        by_contra hge
        have : d = n := by omega
        exact hxn (this ▸ hxd)
      exact Set.mem_iUnion₂.mpr ⟨d, Finset.mem_Ico.mpr ⟨hd.1, hdlt⟩, hU0.symm ▸ hxS, hxd⟩
    refine measure_mono_null hsub ?_
    refine (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun d hd => ?_
    rw [Finset.mem_coe, Finset.mem_Ico] at hd
    exact hU_disj 0 d (by omega) hd.2 (by omega)
  have hUn_diff_S0 : volume (U n \ S0) = 0 := by
    have hsub : U n \ S0 ⊆ ⋃ d ∈ Finset.Ico 1 n, (U n ∩ U d) := by
      intro x ⟨hxn, hxS⟩
      have hx0 : x ∈ ⋃ d : Fin n, U d.val := by rw [hU_cover]; trivial
      obtain ⟨d, hxd⟩ := Set.mem_iUnion.mp hx0
      have hdpos : 1 ≤ d.val := by
        by_contra hlt
        have hd0 : d.val = 0 := by omega
        exact hxS (hU0 ▸ hd0 ▸ hxd)
      exact Set.mem_iUnion₂.mpr ⟨d.val, Finset.mem_Ico.mpr ⟨hdpos, d.isLt⟩, hxn, hxd⟩
    refine measure_mono_null hsub ?_
    refine (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun d hd => ?_
    rw [Finset.mem_coe, Finset.mem_Ico] at hd
    have hshift : U n ∩ U d = (fun x : ℂ => (1 : ℂ) + x) '' (U (n - 1) ∩ U (d - 1)) := by
      ext x
      simp only [U, Set.mem_inter_iff, Set.mem_image]
      constructor
      · rintro ⟨⟨s1, hs1, h1⟩, ⟨s2, hs2, h2⟩⟩
        refine ⟨x - 1, ⟨⟨s1, hs1, ?_⟩, ⟨s2, hs2, ?_⟩⟩, by ring⟩
        · have hn1 : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
          rw [hn1]; linear_combination h1
        · have hd1 : ((d - 1 : ℕ) : ℂ) = (d : ℂ) - 1 := by
            rw [Nat.cast_sub hd.1, Nat.cast_one]
          rw [hd1]; linear_combination h2
      · rintro ⟨y, ⟨⟨s1, hs1, h1⟩, ⟨s2, hs2, h2⟩⟩, rfl⟩
        refine ⟨⟨s1, hs1, ?_⟩, ⟨s2, hs2, ?_⟩⟩
        · have hn1 : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
          rw [hn1] at h1; linear_combination h1
        · have hd1 : ((d - 1 : ℕ) : ℂ) = (d : ℂ) - 1 := by
            rw [Nat.cast_sub hd.1, Nat.cast_one]
          rw [hd1] at h2; linear_combination h2
    rw [hshift, volume_translate_eq]
    exact hU_disj (n - 1) (d - 1) (by omega) (by omega) (by omega)
  have hS0_closed : IsClosed S0 := by
    rw [← closure_subset_iff_isClosed]
    intro x hx
    let Fx : Set ℂ := { w : ℂ | w ∈ integers n z ∧ ‖w‖ ≤ ‖x‖ + 1 + R_tile }
    have hFxfin : Fx.Finite :=
      finite_of_separated_bounded hδ (fun a ha b hb hab => hsep_fn a ha.1 b hb.1 hab)
        (fun a ha => ha.2)
    let Gx : Set ℂ := Fx ∩ ((fun y => z * y) '' integers n z)
    have hGxfin : Gx.Finite := hFxfin.subset Set.inter_subset_left
    let Kx : Set ℂ := ⋃ w ∈ Gx, (fun t => w + t) '' tile n z
    have hKx_closed : IsClosed Kx := hGxfin.isClosed_biUnion fun w _ => hclosed_trans w
    have hKx_sub : Kx ⊆ S0 := by
      intro y hy
      obtain ⟨w, hw, hyw⟩ := Set.mem_iUnion₂.mp hy
      exact Set.mem_iUnion₂.mpr ⟨w, hw.2, hyw⟩
    have hloc : S0 ∩ Metric.ball x 1 ⊆ Kx := by
      intro y ⟨hyS, hyB⟩
      obtain ⟨w, hwz, t, ht, rfl⟩ := Set.mem_iUnion₂.mp hyS
      obtain ⟨u, hu, rfl⟩ := hwz
      have hzu_int : z * u ∈ integers n z := by
        simpa using mul_add_mem_integers hu (by omega : 0 < n)
      have hnorm : ‖z * u‖ ≤ ‖x‖ + 1 + R_tile := by
        rw [Metric.mem_ball, dist_eq_norm] at hyB
        have h1 : z * u = ((z * u + t) - x) + x - t := by ring
        have h2 : ‖z * u + t‖ ≤ ‖x‖ + 1 := by
          have : z * u + t = ((z * u + t) - x) + x := by ring
          rw [this]
          linarith [norm_add_le ((z * u + t) - x) x]
        have h3 : z * u = (z * u + t) - t := by ring
        rw [h3]
        linarith [norm_sub_le (z * u + t) t, hTbdd t ht]
      exact Set.mem_iUnion₂.mpr ⟨z * u, ⟨⟨hzu_int, hnorm⟩, ⟨u, hu, rfl⟩⟩, t, ht, rfl⟩
    have hx_cl : x ∈ closure (S0 ∩ Metric.ball x 1) := by
      rw [Metric.mem_closure_iff] at hx ⊢
      intro ε hε
      obtain ⟨y, hyS, hy_dist⟩ := hx (min ε 1) (lt_min hε zero_lt_one)
      refine ⟨y, ⟨hyS, ?_⟩, lt_of_lt_of_le hy_dist (min_le_left _ _)⟩
      rw [Metric.mem_ball, dist_comm]
      exact lt_of_lt_of_le hy_dist (min_le_right _ _)
    have hxKx : x ∈ Kx := hKx_closed.closure_subset (closure_mono hloc hx_cl)
    exact hKx_sub hxKx
  have hUn_closed : IsClosed (U n) := (Homeomorph.addLeft (n : ℂ)).isClosed_image.mpr hS0_closed
  have hT_reg : tile n z ⊆ closure (interior (tile n z)) := by
    obtain ⟨r0, hr0, hball0⟩ := Metric.isOpen_iff.mp isOpen_interior (0 : ℂ) hzero_int
    have hball0_sub : Metric.ball (0 : ℂ) r0 ⊆ tile n z := hball0.trans interior_subset
    rintro _ ⟨d, rfl⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    have htend : Filter.Tendsto (fun k : ℕ => ‖z⁻¹‖ ^ k * R_tile) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
        (norm_inv_lt_one hn hz)).mul_const R_tile
    have hev := (Metric.tendsto_atTop.mp htend) ε hε
    obtain ⟨k, hk⟩ := hev
    have hkε : ‖z⁻¹‖ ^ k * R_tile < ε := by
      have := hk k le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) hR_nonneg)]
        at this
      exact this
    let p : ℂ := ∑ j ∈ Finset.range k, ((d j).val : ℂ) * (z⁻¹) ^ (j + 1)
    let φ : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ ((z⁻¹) ^ k) (pow_ne_zero k (inv_ne_zero hz0))).trans
      (Homeomorph.addLeft p)
    have hφ_sub : φ '' Metric.ball (0 : ℂ) r0 ⊆ tile n z := by
      rintro _ ⟨s, hs, rfl⟩
      obtain ⟨ds, rfl⟩ := hball0_sub hs
      exact digits_prepend_k hn hz d k ds
    have hp_int : p ∈ interior (tile n z) := by
      have hopen : IsOpen (φ '' Metric.ball (0 : ℂ) r0) :=
        φ.isOpen_image.mpr Metric.isOpen_ball
      refine interior_maximal hφ_sub hopen ⟨0, Metric.mem_ball_self hr0, ?_⟩
      simp [φ]
    refine ⟨p, hp_int, ?_⟩
    rw [dist_eq_norm]
    have hdiff : digits (n := n) z d - p = (z⁻¹) ^ k * digits (n := n) z (fun j => d (j + k)) := by
      have hsum := summable_digits_term hn hz d
      have hsplit := hsum.sum_add_tsum_nat_add k
      have htail : ∑' j : ℕ, ((d (j + k)).val : ℂ) * (z⁻¹) ^ (j + k + 1) =
          (z⁻¹) ^ k * digits (n := n) z (fun j => d (j + k)) := by
        unfold digits
        rw [← (summable_digits_term hn hz (fun j => d (j + k))).tsum_mul_left]
        congr 1
        ext j
        have hpow : (z⁻¹) ^ (j + k + 1) = (z⁻¹) ^ k * (z⁻¹) ^ (j + 1) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow]; ring
      change (∑' j, ((d j).val : ℂ) * (z⁻¹) ^ (j + 1)) - p = _
      rw [← hsplit, htail]
      ring
    rw [hdiff, norm_mul, norm_pow]
    calc
      ‖z⁻¹‖ ^ k * ‖digits (n := n) z (fun j => d (j + k))‖
          ≤ ‖z⁻¹‖ ^ k * R_tile := by
            gcongr
            exact norm_digits_le hn hz _
      _ < ε := hkε
  have hS0_reg : S0 ⊆ closure (interior S0) := by
    intro x hx
    obtain ⟨w, hw, t, ht, rfl⟩ := Set.mem_iUnion₂.mp hx
    have ht_cl : t ∈ closure (interior (tile n z)) := hT_reg ht
    have h1 : w + t ∈ (Homeomorph.addLeft w) '' closure (interior (tile n z)) := ⟨t, ht_cl, rfl⟩
    rw [(Homeomorph.addLeft w).image_closure] at h1
    have hsub : (Homeomorph.addLeft w) '' interior (tile n z) ⊆ interior S0 := by
      rw [(Homeomorph.addLeft w).image_interior]
      refine interior_mono fun y hy => Set.mem_iUnion₂.mpr ⟨w, hw, hy⟩
    exact closure_mono hsub h1
  have hUn_reg : U n ⊆ closure (interior (U n)) := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := hx
    have hs_cl : s ∈ closure (interior S0) := hS0_reg hs
    have h1 : (n : ℂ) + s ∈ (Homeomorph.addLeft (n : ℂ)) '' closure (interior S0) := ⟨s, hs_cl, rfl⟩
    rw [(Homeomorph.addLeft (n : ℂ)).image_closure, (Homeomorph.addLeft (n : ℂ)).image_interior]
      at h1
    exact h1
  have hper : U n = S0 := by
    apply Set.Subset.antisymm
    · have hint : interior (U n) ⊆ S0 := by
        intro x hx
        by_contra hxS
        have hopen : IsOpen (interior (U n) \ S0) := isOpen_interior.sdiff hS0_closed
        have hpos : 0 < volume (interior (U n) \ S0) := hopen.measure_pos volume ⟨x, hx, hxS⟩
        have hsub : interior (U n) \ S0 ⊆ U n \ S0 := Set.sdiff_subset_sdiff_left interior_subset
        have hpos' : 0 < volume (U n \ S0) := lt_of_lt_of_le hpos (measure_mono hsub)
        exact hpos'.ne' hUn_diff_S0
      exact hUn_reg.trans (hS0_closed.closure_subset_iff.mpr hint)
    · have hint : interior S0 ⊆ U n := by
        intro x hx
        by_contra hxU
        have hopen : IsOpen (interior S0 \ U n) := isOpen_interior.sdiff hUn_closed
        have hpos : 0 < volume (interior S0 \ U n) := hopen.measure_pos volume ⟨x, hx, hxU⟩
        have hsub : interior S0 \ U n ⊆ S0 \ U n := Set.sdiff_subset_sdiff_left interior_subset
        have hpos' : 0 < volume (S0 \ U n) := lt_of_lt_of_le hpos (measure_mono hsub)
        exact hpos'.ne' hS0_diff_Un
      exact hS0_reg.trans (hUn_closed.closure_subset_iff.mpr hint)
  exact ⟨him, hvol, hdisj, ⟨δ, hδ, hsep_fn⟩, hzero_int, hper⟩
