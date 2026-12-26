import OMAReductions.R_mo_295430_R1_H2_R1
import Mathlib

-- Step mo-295430.R1.H2.R1.H1: hypothesis H1 of reduction mo-295430.R1.H2.R1
-- Credit: @GusEllerm

namespace OMA.P_mo_295430_R1_H2_R1_H1

open OMA.S_mo_295430
open Set MeasureTheory Filter Topology

/- Section 1: Basic properties of words, integers, tile, and U₀ -/

private def U0 (n : ℕ) (z : ℂ) : Set ℂ :=
  ⋃ w ∈ (fun y => z * y) '' integers n z, (fun t => w + t) '' tile n z

private lemma norm_z_gt_one {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n) : 1 < ‖z‖ := by
  have h1 : (1 : ℝ) < ‖z‖ ^ 2 := by
    rw [hz]
    exact_mod_cast (by omega : 1 < n)
  nlinarith [norm_nonneg z]

private lemma z_ne_zero {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n) : z ≠ 0 := by
  have := norm_z_gt_one hn hz
  intro h
  rw [h, norm_zero] at this
  linarith

private lemma norm_z_inv_lt_one {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n) :
    ‖z⁻¹‖ < 1 := by
  rw [norm_inv]
  exact inv_lt_one_of_one_lt₀ (norm_z_gt_one hn hz)

private lemma zero_mem_words {n : ℕ} {z : ℂ} (hn : 2 ≤ n) : ∀ k, (0 : ℂ) ∈ words n z k
  | 0 => rfl
  | k + 1 => ⟨0, zero_mem_words hn k, 0, by omega, by simp⟩

private lemma zero_mem_integers {n : ℕ} {z : ℂ} : (0 : ℂ) ∈ integers n z :=
  mem_iUnion.mpr ⟨0, rfl⟩

private lemma words_mono {n : ℕ} {z : ℂ} (hn : 2 ≤ n) :
    ∀ k, words n z k ⊆ words n z (k + 1)
  | 0 => fun x hx => by
    have hx0 : x = 0 := hx
    subst hx0
    exact zero_mem_words hn 1
  | k + 1 => fun x ⟨y, hy, d, hd, hx⟩ => ⟨y, words_mono hn k hy, d, hd, hx⟩

private lemma words_mul_z_add {n : ℕ} {z : ℂ} {k : ℕ} {y : ℂ} (hy : y ∈ words n z k)
    {d : ℕ} (hd : d < n) : z * y + d ∈ words n z (k + 1) :=
  ⟨y, hy, d, hd, rfl⟩

private lemma mul_z_add_mem_integers {n : ℕ} {z : ℂ} {y : ℂ} (hy : y ∈ integers n z)
    {d : ℕ} (hd : d < n) : z * y + d ∈ integers n z := by
  obtain ⟨k, hk⟩ := mem_iUnion.mp hy
  exact mem_iUnion.mpr ⟨k + 1, words_mul_z_add hk hd⟩

private lemma mul_z_mem_integers {n : ℕ} {z : ℂ} (hn : 2 ≤ n) {y : ℂ} (hy : y ∈ integers n z) :
    z * y ∈ integers n z := by
  simpa using mul_z_add_mem_integers hy (d := 0) (by omega)

private lemma one_mem_integers {n : ℕ} {z : ℂ} (hn : 2 ≤ n) : (1 : ℂ) ∈ integers n z := by
  simpa using mul_z_add_mem_integers (n := n) (z := z) zero_mem_integers (d := 1) (by omega)

private lemma z_pow_mul_add_words_mem_integers {n : ℕ} {z : ℂ} :
    ∀ k, ∀ y ∈ integers n z, ∀ w ∈ words n z k, z ^ k * y + w ∈ integers n z
  | 0, y, hy, w, hw => by
    have hw0 : w = 0 := hw
    subst hw0
    simpa using hy
  | k + 1, y, hy, w, ⟨w', hw', d, hd, hw⟩ => by
    subst hw
    have hrec := z_pow_mul_add_words_mem_integers k y hy w' hw'
    have hstep := mul_z_add_mem_integers hrec hd
    convert hstep using 1
    ring

private lemma words_finite (n : ℕ) (z : ℂ) : ∀ k, (words n z k).Finite
  | 0 => finite_singleton 0
  | k + 1 => by
    have hsub : words n z (k + 1) ⊆
        ⋃ d : Fin n, (fun y => z * y + (d.val : ℂ)) '' words n z k := by
      rintro x ⟨y, hy, d, hd, rfl⟩
      exact mem_iUnion.mpr ⟨⟨d, hd⟩, y, hy, rfl⟩
    exact (finite_iUnion fun d => (words_finite n z k).image _).subset hsub

private lemma integers_countable (n : ℕ) (z : ℂ) : (integers n z).Countable :=
  countable_iUnion fun k => (words_finite n z k).countable

private lemma digits_summable {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n) (d : ℕ → Fin n) :
    Summable (fun j : ℕ => ((d j).val : ℂ) * (z⁻¹) ^ (j + 1)) := by
  have hr : ‖z⁻¹‖ < 1 := norm_z_inv_lt_one hn hz
  refine Summable.of_norm_bounded (g := fun j : ℕ => (n : ℝ) * ‖z⁻¹‖ ^ (j + 1)) ?_ ?_
  · have hgeo : Summable (fun j : ℕ => ‖z⁻¹‖ ^ j) :=
      summable_geometric_of_lt_one (norm_nonneg _) hr
    simpa [pow_succ, mul_assoc] using (hgeo.mul_right ‖z⁻¹‖).mul_left (n : ℝ)
  · intro j
    rw [norm_mul, norm_pow, Complex.norm_natCast]
    have hle : ((d j).val : ℝ) ≤ (n : ℝ) := by exact_mod_cast (d j).isLt.le
    exact mul_le_mul_of_nonneg_right hle (pow_nonneg (norm_nonneg _) _)

private lemma continuous_digits {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n) :
    Continuous (digits (n := n) z) := by
  have hr : ‖z⁻¹‖ < 1 := norm_z_inv_lt_one hn hz
  refine continuous_tsum (u := fun j : ℕ => (n : ℝ) * ‖z⁻¹‖ ^ (j + 1)) ?_ ?_ ?_
  · intro j
    have hproj : Continuous (fun d : ℕ → Fin n => d j) := continuous_apply j
    have hval : Continuous (fun a : Fin n => (a.val : ℂ)) := continuous_of_discreteTopology
    exact (hval.comp hproj).mul continuous_const
  · have hgeo : Summable (fun j : ℕ => ‖z⁻¹‖ ^ j) :=
      summable_geometric_of_lt_one (norm_nonneg _) hr
    simpa [pow_succ, mul_assoc] using (hgeo.mul_right ‖z⁻¹‖).mul_left (n : ℝ)
  · intro j d
    rw [norm_mul, norm_pow, Complex.norm_natCast]
    have hle : ((d j).val : ℝ) ≤ (n : ℝ) := by exact_mod_cast (d j).isLt.le
    exact mul_le_mul_of_nonneg_right hle (pow_nonneg (norm_nonneg _) _)

private lemma isCompact_tile {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n) :
    IsCompact (tile n z) :=
  isCompact_range (continuous_digits hn hz)

private lemma tile_bounded {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n) :
    ∃ R : ℝ, 0 < R ∧ ∀ t ∈ tile n z, ‖t‖ < R := by
  obtain ⟨C, hC⟩ := (isCompact_tile hn hz).isBounded.subset_closedBall (0 : ℂ)
  refine ⟨max C 1 + 1, by positivity, fun t ht => ?_⟩
  have h1 : ‖t‖ ≤ C := by simpa [Metric.mem_closedBall, dist_zero_right] using hC ht
  linarith [le_max_left C 1]

private def consDigit {n : ℕ} (d₀ : Fin n) (d : ℕ → Fin n) : ℕ → Fin n
  | 0 => d₀
  | j + 1 => d j

private lemma digits_cons {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n)
    (d₀ : Fin n) (d : ℕ → Fin n) :
    digits z (consDigit d₀ d) = (d₀.val : ℂ) * z⁻¹ + z⁻¹ * digits z d := by
  have hsum : Summable (fun j : ℕ => ((consDigit d₀ d j).val : ℂ) * (z⁻¹) ^ (j + 1)) :=
    digits_summable hn hz (consDigit d₀ d)
  unfold digits
  rw [hsum.tsum_eq_zero_add]
  simp only [consDigit, zero_add, pow_one]
  congr 1
  have hsum' := digits_summable hn hz d
  rw [← hsum'.tsum_mul_left]
  congr 1
  ext j
  ring

private lemma tile_prepend {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n)
    {d : ℕ} (hd : d < n) {t : ℂ} (ht : t ∈ tile n z) :
    (d : ℂ) * z⁻¹ + z⁻¹ * t ∈ tile n z := by
  obtain ⟨seq, rfl⟩ := ht
  refine ⟨consDigit ⟨d, hd⟩ seq, ?_⟩
  exact digits_cons hn hz ⟨d, hd⟩ seq

private lemma tile_div_z {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n)
    {t : ℂ} (ht : t ∈ tile n z) : z⁻¹ * t ∈ tile n z := by
  simpa using tile_prepend hn hz (d := 0) (by omega) ht

private lemma tile_mul_z_eq {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n) :
    (fun t => z * t) '' tile n z =
      ⋃ d : Fin n, (fun t => (d.val : ℂ) + t) '' tile n z := by
  have hzne : z ≠ 0 := z_ne_zero hn hz
  ext x
  constructor
  · rintro ⟨t, ⟨seq, rfl⟩, rfl⟩
    let d₀ : Fin n := seq 0
    let tail : ℕ → Fin n := fun j => seq (j + 1)
    have hseq : seq = consDigit d₀ tail := by
      ext j
      cases j <;> rfl
    rw [hseq, digits_cons hn hz d₀ tail]
    refine mem_iUnion.mpr ⟨d₀, digits z tail, ⟨tail, rfl⟩, ?_⟩
    field_simp [hzne]
  · rintro hx
    obtain ⟨d₀, t, ht, rfl⟩ := mem_iUnion.mp hx
    refine ⟨(d₀.val : ℂ) * z⁻¹ + z⁻¹ * t, tile_prepend hn hz d₀.isLt ht, ?_⟩
    field_simp [hzne]

private lemma tile_mul_z_pow_eq {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n) :
    ∀ k : ℕ, (fun t => z ^ k * t) '' tile n z =
      ⋃ w ∈ words n z k, (fun t => w + t) '' tile n z
  | 0 => by simp [words]
  | k + 1 => by
    have ih := tile_mul_z_pow_eq hn hz k
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      have h3 : z ^ k * t ∈ ⋃ w ∈ words n z k, (fun s => w + s) '' tile n z := by
        rw [← ih]; exact ⟨t, ht, rfl⟩
      obtain ⟨w, hw, u, hu, hwu⟩ := mem_iUnion₂.mp h3
      dsimp only at hwu
      have h4 : z * u ∈ ⋃ d : Fin n, (fun s => (d.val : ℂ) + s) '' tile n z := by
        rw [← tile_mul_z_eq hn hz]; exact ⟨u, hu, rfl⟩
      obtain ⟨d₁, v, hv, hdv⟩ := mem_iUnion.mp h4
      dsimp only at hdv
      refine mem_iUnion₂.mpr ⟨z * w + d₁.val, words_mul_z_add hw d₁.isLt, v, hv, ?_⟩
      calc (z * w + (d₁.val : ℂ)) + v
          = z * w + ((d₁.val : ℂ) + v) := by ring
        _ = z * w + z * u := by rw [hdv]
        _ = z * (w + u) := by ring
        _ = z * (z ^ k * t) := by rw [hwu]
        _ = z ^ (k + 1) * t := by ring
    · rintro hx
      obtain ⟨w, ⟨w', hw', d, hd, rfl⟩, v, hv, rfl⟩ := mem_iUnion₂.mp hx
      have h1 : (d : ℂ) + v ∈ (fun t => z * t) '' tile n z := by
        rw [tile_mul_z_eq hn hz]
        exact mem_iUnion.mpr ⟨⟨d, hd⟩, v, hv, rfl⟩
      obtain ⟨u, hu, hzu⟩ := h1
      dsimp only at hzu
      have h2 : w' + u ∈ (fun t => z ^ k * t) '' tile n z := by
        rw [ih]
        exact mem_iUnion₂.mpr ⟨w', hw', u, hu, rfl⟩
      obtain ⟨t, ht, hkt⟩ := h2
      dsimp only at hkt
      refine ⟨t, ht, ?_⟩
      calc z ^ (k + 1) * t = z * (z ^ k * t) := by ring
        _ = z * (w' + u) := by rw [hkt]
        _ = z * w' + z * u := by ring
        _ = z * w' + ((d : ℂ) + v) := by rw [hzu]
        _ = z * w' + (d : ℂ) + v := by ring

private lemma tile_subset_closure_interior {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n)
    (hzero : (0 : ℂ) ∈ interior (tile n z)) :
    tile n z ⊆ closure (interior (tile n z)) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hzero)
  obtain ⟨R, hR, hbd⟩ := tile_bounded hn hz
  have hzne : z ≠ 0 := z_ne_zero hn hz
  have hzgt : 1 < ‖z‖ := norm_z_gt_one hn hz
  intro t ht
  rw [Metric.mem_closure_iff]
  intro ε hε
  have htend : Tendsto (fun m : ℕ => R * (‖z‖⁻¹) ^ m) atTop (𝓝 0) := by
    have h0 : Tendsto (fun m : ℕ => (‖z‖⁻¹) ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hzgt)
    simpa using h0.const_mul R
  obtain ⟨m, hm⟩ := (htend.eventually (gt_mem_nhds hε)).exists
  have hpow : z ^ m * t ∈ ⋃ w ∈ words n z m, (fun s => w + s) '' tile n z := by
    rw [← tile_mul_z_pow_eq hn hz m]
    exact ⟨t, ht, rfl⟩
  obtain ⟨w, hw, s, hs, hws⟩ := mem_iUnion₂.mp hpow
  have hzm_ne : z ^ m ≠ 0 := pow_ne_zero m hzne
  let y : ℂ := (z ^ m)⁻¹ * w
  refine ⟨y, ?_, ?_⟩
  · -- Show y ∈ interior (tile n z) via Metric.ball y (r / ‖z‖ ^ m) ⊆ tile n z
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    refine ⟨r / ‖z‖ ^ m, div_pos hr (pow_pos (by linarith) m), fun u hu => ?_⟩
    have hzu : z ^ m * u - w ∈ Metric.ball (0 : ℂ) r := by
      rw [Metric.mem_ball, dist_zero_right]
      have h1 : z ^ m * u - w = z ^ m * (u - y) := by
        dsimp [y]; field_simp [hzm_ne]
      rw [h1, norm_mul, norm_pow]
      have h2 : ‖u - y‖ < r / ‖z‖ ^ m := by simpa [Metric.mem_ball, dist_eq_norm] using hu
      have hpos : (0 : ℝ) < ‖z‖ ^ m := pow_pos (by linarith) m
      calc ‖z‖ ^ m * ‖u - y‖ < ‖z‖ ^ m * (r / ‖z‖ ^ m) :=
            mul_lt_mul_of_pos_left h2 hpos
        _ = r := mul_div_cancel₀ r hpos.ne'
    have hmem : z ^ m * u ∈ (fun v => z ^ m * v) '' tile n z := by
      rw [tile_mul_z_pow_eq hn hz m]
      exact mem_iUnion₂.mpr ⟨w, hw, z ^ m * u - w, hball hzu, by ring⟩
    obtain ⟨v, hv, hvu⟩ := hmem
    have : u = v := mul_left_cancel₀ hzm_ne hvu.symm
    exact this ▸ hv
  · rw [dist_eq_norm]
    have hty : t - y = (z ^ m)⁻¹ * s := by
      dsimp [y]
      apply mul_left_cancel₀ hzm_ne
      calc z ^ m * (t - (z ^ m)⁻¹ * w) = z ^ m * t - w := by field_simp [hzm_ne]
        _ = s := by rw [← hws]; ring
        _ = z ^ m * ((z ^ m)⁻¹ * s) := by field_simp [hzm_ne]
    rw [hty, norm_mul, norm_inv, norm_pow, ← inv_pow]
    have hsR : ‖s‖ < R := hbd s hs
    calc (‖z‖⁻¹) ^ m * ‖s‖ < (‖z‖⁻¹) ^ m * R :=
          mul_lt_mul_of_pos_left hsR (pow_pos (inv_pos.mpr (by linarith)) m)
      _ = R * (‖z‖⁻¹) ^ m := mul_comm _ _
      _ < ε := hm

private lemma finite_integers_inter_closedBall {n : ℕ} {z : ℂ}
    (hsep : ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ integers n z, ∀ b ∈ integers n z, a ≠ b → δ ≤ ‖a - b‖)
    (x₀ : ℂ) (ρ : ℝ) : (integers n z ∩ Metric.closedBall x₀ ρ).Finite := by
  obtain ⟨δ, hδ, hδsep⟩ := hsep
  by_contra hinf
  have hcomp : IsCompact (Metric.closedBall x₀ ρ) := isCompact_closedBall x₀ ρ
  let emb : ℕ ↪ ↥(integers n z ∩ Metric.closedBall x₀ ρ) := Set.Infinite.natEmbedding _ hinf
  let seq : ℕ → ℂ := fun k => (emb k).1
  have hseq_mem : ∀ k, seq k ∈ Metric.closedBall x₀ ρ := fun k => (emb k).2.2
  obtain ⟨p, -, φ, hφ_mono, hφ_lim⟩ := hcomp.tendsto_subseq hseq_mem
  have hnear : ∀ᶠ k in atTop, dist (seq (φ k)) p < δ / 2 :=
    hφ_lim.eventually (Metric.ball_mem_nhds p (half_pos hδ))
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp hnear
  have hk0 : dist (seq (φ k)) p < δ / 2 := hk k le_rfl
  have hk1 : dist (seq (φ (k + 1))) p < δ / 2 := hk (k + 1) (Nat.le_succ k)
  have hne : seq (φ k) ≠ seq (φ (k + 1)) := by
    intro h
    have h1 : emb (φ k) = emb (φ (k + 1)) := Subtype.ext h
    have h2 : φ k = φ (k + 1) := emb.injective h1
    exact Nat.ne_of_lt (hφ_mono (Nat.lt_succ_self k)) h2
  have hdist : δ ≤ ‖seq (φ k) - seq (φ (k + 1))‖ :=
    hδsep _ (emb (φ k)).2.1 _ (emb (φ (k + 1))).2.1 hne
  have htri : ‖seq (φ k) - seq (φ (k + 1))‖ < δ := by
    rw [← dist_eq_norm]
    calc dist (seq (φ k)) (seq (φ (k + 1)))
        ≤ dist (seq (φ k)) p + dist p (seq (φ (k + 1))) := dist_triangle _ _ _
      _ = dist (seq (φ k)) p + dist (seq (φ (k + 1))) p := by rw [dist_comm p]
      _ < δ / 2 + δ / 2 := add_lt_add hk0 hk1
      _ = δ := add_halves δ
  linarith

private lemma isClosed_U0 {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n)
    (hsep : ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ integers n z, ∀ b ∈ integers n z, a ≠ b → δ ≤ ‖a - b‖) :
    IsClosed (U0 n z) := by
  obtain ⟨R, hR, hbd⟩ := tile_bounded hn hz
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro x hx
  -- Only finitely many w ∈ z * integers have (w + tile) meeting ball x 1
  let S : Set ℂ := integers n z ∩ Metric.closedBall x (R + 1)
  have hSfin : S.Finite := finite_integers_inter_closedBall hsep x (R + 1)
  let F : Set ℂ := ⋃ w ∈ S ∩ ((fun y => z * y) '' integers n z), (fun t => w + t) '' tile n z
  have hFclosed : IsClosed F := by
    refine Set.Finite.isClosed_biUnion (hSfin.subset inter_subset_left) fun w _ => ?_
    exact ((isCompact_tile hn hz).image (continuous_const_add w)).isClosed
  have hxF : x ∉ F := by
    intro hmem
    obtain ⟨w, hw, t, ht, rfl⟩ := mem_iUnion₂.mp hmem
    exact hx (mem_iUnion₂.mpr ⟨w, hw.2, t, ht, rfl⟩)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hFclosed.isOpen_compl x hxF
  refine ⟨min ε 1, lt_min hε zero_lt_one, fun u hu huU0 => ?_⟩
  obtain ⟨w, hw, t, ht, rfl⟩ := mem_iUnion₂.mp huU0
  have hw_int : w ∈ integers n z := by
    obtain ⟨y, hy, rfl⟩ := hw
    exact mul_z_mem_integers hn hy
  have hu_dist : dist (w + t) x < 1 :=
    lt_of_lt_of_le (Metric.mem_ball.mp hu) (min_le_right _ _)
  have hw_ball : w ∈ Metric.closedBall x (R + 1) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have htR : ‖t‖ < R := hbd t ht
    have h1 : ‖w + t - x‖ < 1 := by simpa [dist_eq_norm] using hu_dist
    have h2 : w - x = (w + t - x) - t := by ring
    rw [h2]
    calc ‖(w + t - x) - t‖ ≤ ‖w + t - x‖ + ‖t‖ := norm_sub_le _ _
      _ ≤ 1 + R := by linarith
      _ = R + 1 := by ring
  have huF : w + t ∈ F := mem_iUnion₂.mpr ⟨w, ⟨⟨hw_int, hw_ball⟩, hw⟩, t, ht, rfl⟩
  have hu_eps : w + t ∈ Metric.ball x ε :=
    Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hu) (min_le_left _ _))
  exact hball hu_eps huF

private lemma U0_subset_closure_interior {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n)
    (hzero : (0 : ℂ) ∈ interior (tile n z)) :
    U0 n z ⊆ closure (interior (U0 n z)) := by
  intro x hx
  obtain ⟨w, hw, t, ht, rfl⟩ := mem_iUnion₂.mp hx
  have ht' : t ∈ closure (interior (tile n z)) := tile_subset_closure_interior hn hz hzero ht
  have hshift : w + t ∈ closure ((fun s => w + s) '' interior (tile n z)) :=
    (Homeomorph.addLeft w).continuous.continuousOn.image_closure
      (mem_image_of_mem _ ht')
  refine closure_mono ?_ hshift
  rintro u ⟨s, hs, rfl⟩
  have hsub : (fun s => w + s) '' tile n z ⊆ U0 n z :=
    subset_biUnion_of_mem (u := fun w => (fun s => w + s) '' tile n z) hw
  have hopen : IsOpen ((fun s => w + s) '' interior (tile n z)) :=
    (Homeomorph.addLeft w).isOpenMap _ isOpen_interior
  exact interior_maximal (Subset.trans (image_mono interior_subset) hsub) hopen ⟨s, hs, rfl⟩

private lemma z_mul_ne_add_digit {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n)
    (hzero : (0 : ℂ) ∈ interior (tile n z))
    (hdisj : ∀ a ∈ integers n z, ∀ b ∈ integers n z, a ≠ b →
      volume (((fun t => a + t) '' tile n z) ∩ ((fun t => b + t) '' tile n z)) = 0)
    {b c : ℂ} (hb : b ∈ integers n z) (hc : c ∈ integers n z)
    {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d < n) :
    z * b ≠ z * c + (d : ℂ) := by
  intro heq
  have hzne : z ≠ 0 := z_ne_zero hn hz
  have hbc : b ≠ c := by
    intro h
    subst h
    have hd0 : (d : ℂ) = 0 := by linear_combination -heq
    have : d = 0 := Nat.cast_eq_zero.mp hd0
    omega
  obtain ⟨r, hr, hball_tile⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hzero)
  have hsub : Metric.ball b (r / ‖z‖) ⊆
      ((fun t => b + t) '' tile n z) ∩ ((fun t => c + t) '' tile n z) := by
    intro x hx
    have hzx : z * (x - b) ∈ Metric.ball (0 : ℂ) r := by
      rw [Metric.mem_ball, dist_zero_right, norm_mul]
      have hxb : ‖x - b‖ < r / ‖z‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hx
      have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hzne
      calc ‖z‖ * ‖x - b‖ < ‖z‖ * (r / ‖z‖) := mul_lt_mul_of_pos_left hxb hzpos
        _ = r := mul_div_cancel₀ r hzpos.ne'
    have ht : z * (x - b) ∈ tile n z := hball_tile hzx
    have hx_eq : b + z⁻¹ * (z * (x - b)) = x := by field_simp [hzne]; ring
    refine ⟨⟨z⁻¹ * (z * (x - b)), tile_div_z hn hz ht, hx_eq⟩,
      ⟨(d : ℂ) * z⁻¹ + z⁻¹ * (z * (x - b)), tile_prepend hn hz hd2 ht, ?_⟩⟩
    have hbc_eq : b = c + (d : ℂ) * z⁻¹ := by
      apply mul_left_cancel₀ hzne
      calc z * b = z * c + (d : ℂ) := heq
        _ = z * (c + (d : ℂ) * z⁻¹) := by field_simp [hzne]
    calc c + ((d : ℂ) * z⁻¹ + z⁻¹ * (z * (x - b)))
        = (c + (d : ℂ) * z⁻¹) + z⁻¹ * (z * (x - b)) := by ring
      _ = b + z⁻¹ * (z * (x - b)) := by rw [← hbc_eq]
      _ = x := hx_eq
  have hpos : 0 < volume (Metric.ball b (r / ‖z‖)) :=
    Metric.isOpen_ball.measure_pos volume ⟨b, Metric.mem_ball_self (div_pos hr (norm_pos_iff.mpr hzne))⟩
  have hzero_vol : volume (((fun t => b + t) '' tile n z) ∩ ((fun t => c + t) '' tile n z)) = 0 :=
    hdisj b hb c hc hbc
  have hle : volume (Metric.ball b (r / ‖z‖)) ≤
      volume (((fun t => b + t) '' tile n z) ∩ ((fun t => c + t) '' tile n z)) :=
    measure_mono hsub
  rw [hzero_vol] at hle
  exact not_lt_of_ge hle hpos

private lemma volume_one_tile_inter_U0 {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n)
    (hzero : (0 : ℂ) ∈ interior (tile n z))
    (hdisj : ∀ a ∈ integers n z, ∀ b ∈ integers n z, a ≠ b →
      volume (((fun t => a + t) '' tile n z) ∩ ((fun t => b + t) '' tile n z)) = 0) :
    volume (((fun t => (1 : ℂ) + t) '' tile n z) ∩ U0 n z) = 0 := by
  have hsub : ((fun t => (1 : ℂ) + t) '' tile n z) ∩ U0 n z ⊆
      ⋃ y ∈ integers n z,
        ((fun t => (1 : ℂ) + t) '' tile n z) ∩ ((fun t => z * y + t) '' tile n z) := by
    rintro x ⟨hx1, hxU⟩
    obtain ⟨w, ⟨y, hy, rfl⟩, t, ht, rfl⟩ := mem_iUnion₂.mp hxU
    exact mem_iUnion₂.mpr ⟨y, hy, hx1, ⟨t, ht, rfl⟩⟩
  refine measure_mono_null hsub ?_
  refine (measure_biUnion_null_iff (integers_countable n z)).mpr fun y hy => ?_
  have hne : (1 : ℂ) ≠ z * y := by
    intro h
    have := z_mul_ne_add_digit hn hz hzero hdisj hy zero_mem_integers (d := 1) le_rfl (by omega)
    simp at this
    exact this h.symm
  exact hdisj 1 (one_mem_integers hn) (z * y) (mul_z_mem_integers hn hy) hne

/- Section 2: Strip Local Periodicity -/

private lemma hper_int {n : ℕ} {z : ℂ}
    (hper : (fun x => (n : ℂ) + x) '' U0 n z = U0 n z) :
    ∀ m : ℤ, ∀ x : ℂ, x ∈ U0 n z ↔ (m : ℂ) * (n : ℂ) + x ∈ U0 n z := by
  have hstep : ∀ x : ℂ, x ∈ U0 n z ↔ (n : ℂ) + x ∈ U0 n z := by
    intro x
    constructor
    · intro hx
      rw [← hper]
      exact ⟨x, hx, rfl⟩
    · intro hx
      rw [← hper] at hx
      obtain ⟨y, hy, hyx⟩ := hx
      have : y = x := by linear_combination hyx
      exact this ▸ hy
  have hnat : ∀ k : ℕ, ∀ x : ℂ, x ∈ U0 n z ↔ (k : ℂ) * (n : ℂ) + x ∈ U0 n z := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [ih x, hstep ((k : ℂ) * (n : ℂ) + x)]
      have : (n : ℂ) + ((k : ℂ) * (n : ℂ) + x) = ((k + 1 : ℕ) : ℂ) * (n : ℂ) + x := by
        push_cast; ring
      rw [this]
  intro m
  cases m with
  | ofNat k =>
    intro x
    simpa using hnat k x
  | negSucc k =>
    intro x
    have h := hnat (k + 1) (Int.negSucc k * (n : ℂ) + x)
    have hcancel : ((k + 1 : ℕ) : ℂ) * (n : ℂ) + (Int.negSucc k * (n : ℂ) + x) = x := by
      simp only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one]
      ring
    rw [hcancel] at h
    exact h.symm

private lemma local_periodicity_strip {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n)
    (hdisj : ∀ a ∈ integers n z, ∀ b ∈ integers n z, a ≠ b →
      volume (((fun t => a + t) '' tile n z) ∩ ((fun t => b + t) '' tile n z)) = 0)
    (hsep : ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ integers n z, ∀ b ∈ integers n z, a ≠ b → δ ≤ ‖a - b‖)
    (hzero : (0 : ℂ) ∈ interior (tile n z))
    (hper : (fun x => (n : ℂ) + x) '' U0 n z = U0 n z) :
    ∃ r : ℝ, 0 < r ∧ ∀ k : ℕ, 1 ≤ k → ∀ y ∈ integers n z, ∀ x : ℂ,
      |x.im| + (n : ℝ) < r * ‖z‖ ^ k →
      (x ∈ U0 n z ↔ z ^ k * y + x ∈ U0 n z) := by
  obtain ⟨r, hr, hball_tile⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hzero)
  have hzne : z ≠ 0 := z_ne_zero hn hz
  have hU0_closed : IsClosed (U0 n z) := isClosed_U0 hn hz hsep
  have hU0_reg : U0 n z ⊆ closure (interior (U0 n z)) := U0_subset_closure_interior hn hz hzero
  -- Pairwise overlap null set N
  let N : Set ℂ :=
    ⋃ a ∈ integers n z, ⋃ b ∈ integers n z,
      if a ≠ b then ((fun t => a + t) '' tile n z) ∩ ((fun t => b + t) '' tile n z) else ∅
  have hN_null : volume N = 0 := by
    refine (measure_biUnion_null_iff (integers_countable n z)).mpr fun a ha => ?_
    refine (measure_biUnion_null_iff (integers_countable n z)).mpr fun b hb => ?_
    split_ifs with hab
    · exact hdisj a ha b hb hab
    · simp
  -- Core ball local periodicity
  have hball_per : ∀ k : ℕ, 1 ≤ k → ∀ y ∈ integers n z, ∀ x : ℂ,
      ‖x‖ < r * ‖z‖ ^ k → (x ∈ U0 n z ↔ z ^ k * y + x ∈ U0 n z) := by
    intro k hk y hy
    have hBall_sub : Metric.ball (0 : ℂ) (r * ‖z‖ ^ k) ⊆
        ⋃ w ∈ words n z k, (fun t => w + t) '' tile n z := by
      intro u hu
      rw [← tile_mul_z_pow_eq hn hz k]
      have hzm_ne : z ^ k ≠ 0 := pow_ne_zero k hzne
      refine ⟨(z ^ k)⁻¹ * u, hball_tile ?_, by field_simp [hzm_ne]⟩
      rw [Metric.mem_ball, dist_zero_right, norm_mul, norm_inv, norm_pow]
      have hu' : ‖u‖ < r * ‖z‖ ^ k := by simpa [Metric.mem_ball, dist_zero_right] using hu
      have hpos : 0 < ‖z‖ ^ k := pow_pos (norm_pos_iff.mpr hzne) k
      calc (‖z‖ ^ k)⁻¹ * ‖u‖ < (‖z‖ ^ k)⁻¹ * (r * ‖z‖ ^ k) :=
            mul_lt_mul_of_pos_left hu' (inv_pos.mpr hpos)
        _ = r := by field_simp [hpos.ne']
    -- Pointwise off the null set N ∪ (z^k * y + ·)⁻¹ N
    let N' : Set ℂ := N ∪ ((fun u => z ^ k * y + u) ⁻¹' N)
    have hN'_null : volume N' = 0 := by
      refine measure_union_null hN_null ?_
      rw [measure_preimage_add]
      exact hN_null
    have hpt : ∀ u ∈ Metric.ball (0 : ℂ) (r * ‖z‖ ^ k), u ∉ N' →
        (u ∈ U0 n z ↔ z ^ k * y + u ∈ U0 n z) := by
      intro u hu huN
      have huN1 : u ∉ N := fun h => huN (Or.inl h)
      have huN2 : z ^ k * y + u ∉ N := fun h => huN (Or.inr h)
      obtain ⟨w, hw, t, ht, rfl⟩ := mem_iUnion₂.mp (hBall_sub hu)
      have hw_int : w ∈ integers n z := mem_iUnion.mpr ⟨k, hw⟩
      have hshift_int : z ^ k * y + w ∈ integers n z :=
        z_pow_mul_add_words_mem_integers k y hy w hw
      -- Decompose w = z * w' + d since k ≥ 1
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      obtain ⟨w', hw', d, hd, rfl⟩ := hw
      have hw'_int : w' ∈ integers n z := mem_iUnion.mpr ⟨k', hw'⟩
      constructor
      · intro hU
        obtain ⟨v, ⟨b, hb, rfl⟩, s, hs, hvs⟩ := mem_iUnion₂.mp hU
        have heq : z * w' + (d : ℂ) = z * b := by
          by_contra hne
          apply huN1
          refine mem_iUnion₂.mpr ⟨z * w' + (d : ℂ), hw_int, ?_⟩
          refine mem_iUnion₂.mpr ⟨z * b, mul_z_mem_integers hn hb, ?_⟩
          rw [if_pos hne]
          exact ⟨⟨t, ht, rfl⟩, ⟨s, hs, hvs⟩⟩
        have hd0 : d = 0 := by
          by_contra hdnz
          exact z_mul_ne_add_digit hn hz hzero hdisj hb hw'_int (by omega) hd heq.symm
        subst hd0
        refine mem_iUnion₂.mpr ⟨z * (z ^ k' * y + w'),
          ⟨z ^ k' * y + w', z_pow_mul_add_words_mem_integers k' y hy w' hw', rfl⟩, t, ht, ?_⟩
        dsimp only
        simp only [Nat.cast_zero, add_zero, pow_succ]
        ring
      · intro hU
        obtain ⟨v, ⟨b, hb, rfl⟩, s, hs, hvs⟩ := mem_iUnion₂.mp hU
        have heq : z ^ (k' + 1) * y + (z * w' + (d : ℂ)) = z * b := by
          by_contra hne
          apply huN2
          refine mem_iUnion₂.mpr ⟨z ^ (k' + 1) * y + (z * w' + (d : ℂ)), hshift_int, ?_⟩
          refine mem_iUnion₂.mpr ⟨z * b, mul_z_mem_integers hn hb, ?_⟩
          rw [if_pos hne]
          refine ⟨⟨t, ht, by dsimp only; rw [pow_succ]; ring⟩, ⟨s, hs, hvs⟩⟩
        have heq' : z * b = z * (z ^ k' * y + w') + (d : ℂ) := by
          rw [← heq]; ring
        have hd0 : d = 0 := by
          by_contra hdnz
          exact z_mul_ne_add_digit hn hz hzero hdisj hb
            (z_pow_mul_add_words_mem_integers k' y hy w' hw') (by omega) hd heq'
        subst hd0
        refine mem_iUnion₂.mpr ⟨z * w', ⟨w', hw'_int, rfl⟩, t, ht, by simp⟩
    -- Lift from full-measure subset to all points in ball via U0 = closure(interior U0) & IsClosed U0
    intro x hx_norm
    have hx_ball : x ∈ Metric.ball (0 : ℂ) (r * ‖z‖ ^ k) := by
      simpa [Metric.mem_ball, dist_zero_right] using hx_norm
    constructor
    · intro hxU
      have hcl : x ∈ closure (interior (U0 n z)) := hU0_reg hxU
      rw [Metric.mem_closure_iff] at hcl
      have hlim : ∀ ε > 0, ∃ u ∈ U0 n z, u ∈ Metric.ball (0 : ℂ) (r * ‖z‖ ^ k) ∧
          u ∉ N' ∧ dist x u < ε := by
        intro ε hε
        obtain ⟨u₀, hu₀_int, hxu₀⟩ := hcl (min (ε / 2) ((r * ‖z‖ ^ k - ‖x‖) / 2))
          (lt_min (half_pos hε) (half_pos (sub_pos.mpr hx_norm)))
        have hopen : IsOpen (interior (U0 n z) ∩ Metric.ball (0 : ℂ) (r * ‖z‖ ^ k) ∩
            Metric.ball x ε) :=
          (isOpen_interior.inter Metric.isOpen_ball).inter Metric.isOpen_ball
        have hu₀_in : u₀ ∈ interior (U0 n z) ∩ Metric.ball (0 : ℂ) (r * ‖z‖ ^ k) ∩
            Metric.ball x ε := by
          refine ⟨⟨hu₀_int, ?_⟩, ?_⟩
          · rw [Metric.mem_ball, dist_zero_right]
            have h1 : ‖u₀ - x‖ < (r * ‖z‖ ^ k - ‖x‖) / 2 := by
              rw [← dist_eq_norm, dist_comm]
              exact lt_of_lt_of_le hxu₀ (min_le_right _ _)
            have h2 : ‖u₀‖ ≤ ‖x‖ + ‖u₀ - x‖ := by
              simpa [add_sub_cancel] using norm_add_le x (u₀ - x)
            linarith
          · rw [Metric.mem_ball, dist_comm]
            have : dist x u₀ < ε / 2 := lt_of_lt_of_le hxu₀ (min_le_left _ _)
            linarith
        have hpos : 0 < volume (interior (U0 n z) ∩ Metric.ball (0 : ℂ) (r * ‖z‖ ^ k) ∩
            Metric.ball x ε) := hopen.measure_pos volume ⟨u₀, hu₀_in⟩
        have hne : ((interior (U0 n z) ∩ Metric.ball (0 : ℂ) (r * ‖z‖ ^ k) ∩
            Metric.ball x ε) \ N').Nonempty := by
          by_contra hemp
          have hsubN : interior (U0 n z) ∩ Metric.ball (0 : ℂ) (r * ‖z‖ ^ k) ∩
              Metric.ball x ε ⊆ N' := fun u hu => by
            by_contra huN
            exact hemp ⟨u, hu, huN⟩
          have hle : volume (interior (U0 n z) ∩ Metric.ball (0 : ℂ) (r * ‖z‖ ^ k) ∩
              Metric.ball x ε) ≤ volume N' := measure_mono hsubN
          rw [hN'_null] at hle
          exact not_lt_of_ge hle hpos
        obtain ⟨u, ⟨⟨hu_int, hu_b⟩, hu_eps⟩, hu_notN⟩ := hne
        exact ⟨u, interior_subset hu_int, hu_b, hu_notN, by simpa [Metric.mem_ball, dist_comm] using hu_eps⟩
      rw [← hU0_closed.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨u, huU, huB, huN, hxu⟩ := hlim ε hε
      refine ⟨z ^ k * y + u, (hpt u huB huN).mp huU, ?_⟩
      simpa [dist_eq_norm] using hxu
    · intro hshiftU
      have hcl : z ^ k * y + x ∈ closure (interior (U0 n z)) := hU0_reg hshiftU
      rw [Metric.mem_closure_iff] at hcl
      rw [← hU0_closed.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨v₀, hv₀_int, hxv₀⟩ := hcl (min (ε / 2) ((r * ‖z‖ ^ k - ‖x‖) / 2))
        (lt_min (half_pos hε) (half_pos (sub_pos.mpr hx_norm)))
      let u₀ : ℂ := v₀ - z ^ k * y
      have hxu₀ : dist x u₀ < min (ε / 2) ((r * ‖z‖ ^ k - ‖x‖) / 2) := by
        have : dist x u₀ = dist (z ^ k * y + x) v₀ := by
          simp [u₀, dist_eq_norm]
          congr 1; ring
        rw [this]; exact hxv₀
      let W : Set ℂ := ((fun u => z ^ k * y + u) ⁻¹' interior (U0 n z)) ∩
          Metric.ball (0 : ℂ) (r * ‖z‖ ^ k) ∩ Metric.ball x ε
      have hW_open : IsOpen W :=
        ((isOpen_interior.preimage (continuous_const_add _)).inter Metric.isOpen_ball).inter
          Metric.isOpen_ball
      have hu₀_W : u₀ ∈ W := by
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · change z ^ k * y + u₀ ∈ interior (U0 n z)
          simpa [u₀] using hv₀_int
        · rw [Metric.mem_ball, dist_zero_right]
          have h1 : ‖u₀ - x‖ < (r * ‖z‖ ^ k - ‖x‖) / 2 := by
            rw [← dist_eq_norm, dist_comm]
            exact lt_of_lt_of_le hxu₀ (min_le_right _ _)
          have h2 : ‖u₀‖ ≤ ‖x‖ + ‖u₀ - x‖ := by
            simpa [add_sub_cancel] using norm_add_le x (u₀ - x)
          linarith
        · rw [Metric.mem_ball, dist_comm]
          have : dist x u₀ < ε / 2 := lt_of_lt_of_le hxu₀ (min_le_left _ _)
          linarith
      have hpos : 0 < volume W := hW_open.measure_pos volume ⟨u₀, hu₀_W⟩
      have hne : (W \ N').Nonempty := by
        by_contra hemp
        have hsubN : W ⊆ N' := fun u hu => by
          by_contra huN
          exact hemp ⟨u, hu, huN⟩
        have hle : volume W ≤ volume N' := measure_mono hsubN
        rw [hN'_null] at hle
        exact not_lt_of_ge hle hpos
      obtain ⟨u, ⟨⟨hu_int, hu_b⟩, hu_eps⟩, hu_notN⟩ := hne
      exact ⟨u, (hpt u hu_b hu_notN).mpr (interior_subset hu_int),
        by simpa [Metric.mem_ball, dist_comm] using hu_eps⟩
  -- Extend from ball to horizontal strip using n-periodicity
  refine ⟨r, hr, fun k hk y hy x hx => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let m : ℤ := ⌊x.re / (n : ℝ)⌋
  let x' : ℂ := x - (m : ℂ) * (n : ℂ)
  have hx'_re_ge : 0 ≤ x'.re := by
    have hm : (m : ℝ) ≤ x.re / (n : ℝ) := Int.floor_le _
    have hmul : (m : ℝ) * (n : ℝ) ≤ x.re := (le_div_iff₀ hn_pos).mp hm
    simp only [x', Complex.sub_re, Complex.mul_re, Complex.intCast_re, Complex.natCast_re,
      Complex.intCast_im, Complex.natCast_im, mul_zero, sub_zero]
    linarith
  have hx'_re_lt : x'.re < (n : ℝ) := by
    have hm : x.re / (n : ℝ) < (m : ℝ) + 1 := Int.lt_floor_add_one _
    have hmul : x.re < ((m : ℝ) + 1) * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hm
    simp only [x', Complex.sub_re, Complex.mul_re, Complex.intCast_re, Complex.natCast_re,
      Complex.intCast_im, Complex.natCast_im, mul_zero, sub_zero]
    linarith
  have hx'_im : x'.im = x.im := by
    simp [x']
  have hx'_norm : ‖x'‖ < r * ‖z‖ ^ k := by
    have h1 : ‖x'‖ ≤ |x'.re| + |x'.im| := Complex.norm_le_abs_re_add_abs_im x'
    rw [abs_of_nonneg hx'_re_ge, hx'_im] at h1
    linarith
  have h1 : x ∈ U0 n z ↔ x' ∈ U0 n z := by
    have := hper_int hper m x'
    have hx_eq : (m : ℂ) * (n : ℂ) + x' = x := by dsimp [x']; ring
    rw [hx_eq] at this
    exact this.symm
  have h2 : z ^ k * y + x ∈ U0 n z ↔ z ^ k * y + x' ∈ U0 n z := by
    have := hper_int hper m (z ^ k * y + x')
    have hx_eq : (m : ℂ) * (n : ℂ) + (z ^ k * y + x') = z ^ k * y + x := by dsimp [x']; ring
    rw [hx_eq] at this
    exact this.symm
  rw [h1, h2]
  exact hball_per k hk y hy x' hx'_norm

/- Section 3: Small-Imaginary-Gap Case -/

private lemma case_small_gap {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n)
    (hsep : ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ integers n z, ∀ b ∈ integers n z, a ≠ b → δ ≤ ‖a - b‖)
    (hzero : (0 : ℂ) ∈ interior (tile n z))
    (hper : (fun x => (n : ℂ) + x) '' U0 n z = U0 n z)
    (hloc : ∃ r : ℝ, 0 < r ∧ ∀ k : ℕ, 1 ≤ k → ∀ y ∈ integers n z, ∀ x : ℂ,
      |x.im| + (n : ℝ) < r * ‖z‖ ^ k →
      (x ∈ U0 n z ↔ z ^ k * y + x ∈ U0 n z))
    (hsmall : ∃ M : ℝ, 0 < M ∧ ∀ K : ℕ, ∃ k ≥ K, ∃ y₁ ∈ integers n z, ∃ y₂ ∈ integers n z,
      0 < |(z ^ k * (y₁ - y₂)).im| ∧ |(z ^ k * (y₁ - y₂)).im| ≤ M) :
    ∃ v : ℂ, v.im ≠ 0 ∧ (fun x => v + x) '' U0 n z = U0 n z := by
  obtain ⟨r, hr, hloc⟩ := hloc
  obtain ⟨M, hM, hsmall⟩ := hsmall
  have hU0_closed : IsClosed (U0 n z) := isClosed_U0 hn hz hsep
  have hU0_reg : U0 n z ⊆ closure (interior (U0 n z)) := U0_subset_closure_interior hn hz hzero
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hzgt : 1 < ‖z‖ := norm_z_gt_one hn hz
  -- Build a sequence of shifts u_j in the compact set [0, n] × ([-M, -M/2] ∪ [M/2, M])
  have hex : ∀ j : ℕ, ∃ (k : ℕ) (u : ℂ),
      j + 1 ≤ k ∧ 0 ≤ u.re ∧ u.re ≤ (n : ℝ) ∧ M / 2 ≤ |u.im| ∧ |u.im| ≤ M ∧
      ∀ x : ℂ, |x.im| + 2 * M + (n : ℝ) < r * ‖z‖ ^ k →
        (x ∈ U0 n z ↔ u + x ∈ U0 n z) := by
    intro j
    obtain ⟨k, hk, y₁, hy₁, y₂, hy₂, hpos, hle⟩ := hsmall (j + 1)
    have hk1 : 1 ≤ k := by omega
    let v0 : ℂ := z ^ k * (y₁ - y₂)
    have hv0_pos : 0 < |v0.im| := hpos
    have hv0_le : |v0.im| ≤ M := hle
    -- Local periodicity for a single shift by v0
    have hv0_per : ∀ x : ℂ, |x.im| + M + (n : ℝ) < r * ‖z‖ ^ k →
        (x ∈ U0 n z ↔ v0 + x ∈ U0 n z) := by
      intro x hx
      have hx1 : |x.im| + (n : ℝ) < r * ‖z‖ ^ k := by linarith
      have hxv : |(v0 + x).im| + (n : ℝ) < r * ‖z‖ ^ k := by
        have htri : |(v0 + x).im| ≤ |v0.im| + |x.im| := by
          rw [Complex.add_im]; exact abs_add_le _ _
        linarith
      have h1 := hloc k hk1 y₁ hy₁ x hx1
      have h2 := hloc k hk1 y₂ hy₂ (v0 + x) hxv
      have heq : z ^ k * y₂ + (v0 + x) = z ^ k * y₁ + x := by dsimp [v0]; ring
      rw [heq] at h2
      exact h1.trans h2.symm
    -- Scale v0 by m : ℕ so that M / 2 ≤ |(m * v0).im| ≤ M
    let m : ℕ := Nat.ceil (M / (2 * |v0.im|))
    have hm_pos : 1 ≤ m := by
      have hge : 0 < M / (2 * |v0.im|) := by positivity
      exact Nat.ceil_pos.mpr hge
    have hm_lo : M / 2 ≤ (m : ℝ) * |v0.im| := by
      have h1 : M / (2 * |v0.im|) ≤ (m : ℝ) := Nat.le_ceil _
      have h2 := (div_le_iff₀ (by positivity : 0 < 2 * |v0.im|)).mp h1
      linarith
    have hm_hi : (m : ℝ) * |v0.im| ≤ M := by
      by_cases hhalf : |v0.im| ≤ M / 2
      · have h1 : (m : ℝ) < M / (2 * |v0.im|) + 1 := Nat.ceil_lt_add_one (by positivity)
        have h2 : (m : ℝ) * |v0.im| < (M / (2 * |v0.im|) + 1) * |v0.im| :=
          mul_lt_mul_of_pos_right h1 hv0_pos
        have h3 : (M / (2 * |v0.im|) + 1) * |v0.im| = M / 2 + |v0.im| := by
          field_simp [hv0_pos.ne']
        linarith
      · push Not at hhalf
        have hle1 : M / (2 * |v0.im|) ≤ ((1 : ℕ) : ℝ) := by
          rw [Nat.cast_one, div_le_one (by positivity)]
          linarith
        have hm1 : m ≤ 1 := Nat.ceil_le.mpr hle1
        have hmeq : m = 1 := by omega
        rw [hmeq, Nat.cast_one, one_mul]
        exact hv0_le
    -- Local periodicity for t * v0 (t ≤ m) by induction on t
    have hmul_per : ∀ t : ℕ, t ≤ m → ∀ x : ℂ,
        |x.im| + 2 * M + (n : ℝ) < r * ‖z‖ ^ k →
        (x ∈ U0 n z ↔ (t : ℂ) * v0 + x ∈ U0 n z) := by
      intro t
      induction t with
      | zero => intro _ x _; simp
      | succ t ih =>
        intro htm x hx
        have h1 := ih (by omega) x hx
        have hstep_bd : |((t : ℂ) * v0 + x).im| + M + (n : ℝ) < r * ‖z‖ ^ k := by
          have htri : |((t : ℂ) * v0 + x).im| ≤ (t : ℝ) * |v0.im| + |x.im| := by
            rw [Complex.add_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
              zero_mul, add_zero]
            calc |(t : ℝ) * v0.im + x.im| ≤ |(t : ℝ) * v0.im| + |x.im| := abs_add_le _ _
              _ = (t : ℝ) * |v0.im| + |x.im| := by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg t)]
          have htle : (t : ℝ) * |v0.im| ≤ (m : ℝ) * |v0.im| :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : t ≤ m)) (abs_nonneg _)
          linarith
        have h2 := hv0_per ((t : ℂ) * v0 + x) hstep_bd
        have heq : v0 + ((t : ℂ) * v0 + x) = ((t + 1 : ℕ) : ℂ) * v0 + x := by
          push_cast; ring
        rw [heq] at h2
        exact h1.trans h2
    -- Reduce Re((m : ℂ) * v0) mod n
    let w : ℂ := (m : ℂ) * v0
    let q : ℤ := ⌊w.re / (n : ℝ)⌋
    let u : ℂ := w - (q : ℂ) * (n : ℂ)
    have hu_re_ge : 0 ≤ u.re := by
      have hq : (q : ℝ) ≤ w.re / (n : ℝ) := Int.floor_le _
      have := (le_div_iff₀ hn_pos).mp hq
      simp only [u, Complex.sub_re, Complex.mul_re, Complex.intCast_re, Complex.natCast_re,
        Complex.intCast_im, Complex.natCast_im, mul_zero, sub_zero]
      linarith
    have hu_re_le : u.re ≤ (n : ℝ) := by
      have hq : w.re / (n : ℝ) < (q : ℝ) + 1 := Int.lt_floor_add_one _
      have := (div_lt_iff₀ hn_pos).mp hq
      simp only [u, Complex.sub_re, Complex.mul_re, Complex.intCast_re, Complex.natCast_re,
        Complex.intCast_im, Complex.natCast_im, mul_zero, sub_zero]
      linarith
    have hu_im : |u.im| = (m : ℝ) * |v0.im| := by
      simp only [u, w, Complex.sub_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
        Complex.intCast_re, Complex.intCast_im, zero_mul, mul_zero, add_zero, sub_zero]
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
    refine ⟨k, u, hk, hu_re_ge, hu_re_le, hu_im ▸ hm_lo, hu_im ▸ hm_hi, fun x hx => ?_⟩
    have h1 := hmul_per m le_rfl x hx
    have h2 := hper_int hper (-q) (w + x)
    have heq : ((-q : ℤ) : ℂ) * (n : ℂ) + (w + x) = u + x := by
      dsimp [u]; push_cast; ring
    rw [heq] at h2
    exact h1.trans h2
  choose k u hk hu_re0 hu_ren hu_im_lo hu_im_hi hu_per using hex
  -- Compact set K_comp
  let K : Set ℂ :=
    {w : ℂ | 0 ≤ w.re ∧ w.re ≤ (n : ℝ) ∧ M / 2 ≤ |w.im| ∧ |w.im| ≤ M}
  have hK_compact : IsCompact K := by
    have hclosed : IsClosed K := by
      have h1 : IsClosed {w : ℂ | 0 ≤ w.re} := isClosed_le continuous_const Complex.continuous_re
      have h2 : IsClosed {w : ℂ | w.re ≤ (n : ℝ)} := isClosed_le Complex.continuous_re continuous_const
      have h3 : IsClosed {w : ℂ | M / 2 ≤ |w.im|} :=
        isClosed_le continuous_const (continuous_abs.comp Complex.continuous_im)
      have h4 : IsClosed {w : ℂ | |w.im| ≤ M} :=
        isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const
      have hK_eq : K = ({w : ℂ | 0 ≤ w.re} ∩ {w : ℂ | w.re ≤ (n : ℝ)}) ∩
          ({w : ℂ | M / 2 ≤ |w.im|} ∩ {w : ℂ | |w.im| ≤ M}) := by
        ext w; simp [K]; tauto
      rw [hK_eq]
      exact (h1.inter h2).inter (h3.inter h4)
    have hbd : Bornology.IsBounded K := by
      rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
      refine ⟨(n : ℝ) + M, fun w hw => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 := Complex.norm_le_abs_re_add_abs_im w
      rw [abs_of_nonneg hw.1] at h1
      linarith [hw.2.1, hw.2.2.2]
    exact Metric.isCompact_of_isClosed_isBounded hclosed hbd
  have hu_mem : ∀ j, u j ∈ K := fun j => ⟨hu_re0 j, hu_ren j, hu_im_lo j, hu_im_hi j⟩
  obtain ⟨v, hvK, φ, hφ_mono, hφ_lim⟩ := hK_compact.tendsto_subseq hu_mem
  have hv_im_ne : v.im ≠ 0 := by
    intro h0
    have := hvK.2.2.1
    rw [h0, abs_zero] at this
    linarith
  -- Show v is a global period of U0 n z
  have hk_tend : Tendsto (fun j : ℕ => r * ‖z‖ ^ (k (φ j))) atTop atTop := by
    have hpow : Tendsto (fun j : ℕ => ‖z‖ ^ j) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hzgt
    have hsub : Tendsto (fun j : ℕ => ‖z‖ ^ (k (φ j))) atTop atTop := by
      refine tendsto_atTop_mono (fun j => ?_) (hpow.comp hφ_mono.tendsto_atTop)
      exact pow_le_pow_right₀ hzgt.le (by have := hk (φ j); omega)
    exact Filter.Tendsto.const_mul_atTop hr hsub
  have hv_fwd : ∀ x ∈ U0 n z, v + x ∈ U0 n z := by
    intro x hx
    have hev : ∀ᶠ j in atTop, u (φ j) + x ∈ U0 n z := by
      filter_upwards [hk_tend.eventually_gt_atTop (|x.im| + 2 * M + (n : ℝ))] with j hj
      exact (hu_per (φ j) x hj).mp hx
    have hlim : Tendsto (fun j => u (φ j) + x) atTop (𝓝 (v + x)) :=
      hφ_lim.add tendsto_const_nhds
    exact hU0_closed.mem_of_tendsto hlim hev
  have hv_bwd : ∀ x : ℂ, v + x ∈ U0 n z → x ∈ U0 n z := by
    intro x hvx
    -- First prove for y ∈ interior (U0 n z): y - v ∈ U0 n z
    have hint : ∀ y ∈ interior (U0 n z), y - v ∈ U0 n z := by
      intro y hy
      have hopen : interior (U0 n z) ∈ 𝓝 y := isOpen_interior.mem_nhds hy
      have hlim_y : Tendsto (fun j => u (φ j) + (y - v)) atTop (𝓝 y) := by
        have hsum : Tendsto (fun j => u (φ j) + (y - v)) atTop (𝓝 (v + (y - v))) :=
          hφ_lim.add tendsto_const_nhds
        simpa [add_sub_cancel] using hsum
      have hev1 : ∀ᶠ j in atTop, u (φ j) + (y - v) ∈ U0 n z :=
        (hlim_y.eventually hopen).mono fun j hj => interior_subset hj
      have hev2 : ∀ᶠ j in atTop, |(y - v).im| + 2 * M + (n : ℝ) < r * ‖z‖ ^ (k (φ j)) :=
        hk_tend.eventually_gt_atTop _
      obtain ⟨j, hj1, hj2⟩ := (hev1.and hev2).exists
      exact (hu_per (φ j) (y - v) hj2).mpr hj1
    -- Approximate v + x by points y ∈ interior (U0 n z)
    have hcl : v + x ∈ closure (interior (U0 n z)) := hU0_reg hvx
    rw [← hU0_closed.closure_eq, Metric.mem_closure_iff]
    rw [Metric.mem_closure_iff] at hcl
    intro ε hε
    obtain ⟨y, hy_int, hvy⟩ := hcl ε hε
    refine ⟨y - v, hint y hy_int, ?_⟩
    have : dist x (y - v) = dist (v + x) y := by
      simp [dist_eq_norm]; congr 1; ring
    rw [this]; exact hvy
  refine ⟨v, hv_im_ne, ?_⟩
  ext w
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hv_fwd x hx
  · intro hw
    refine ⟨w - v, hv_bwd (w - v) (by simpa using hw), by ring⟩

/- Section 4: Diverging-Imaginary-Gap Case -> 2 * z.re is Rational -/

private lemma horizontal_period_group {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n)
    (hdisj : ∀ a ∈ integers n z, ∀ b ∈ integers n z, a ≠ b →
      volume (((fun t => a + t) '' tile n z) ∩ ((fun t => b + t) '' tile n z)) = 0)
    (hzero : (0 : ℂ) ∈ interior (tile n z))
    (hper : (fun x => (n : ℂ) + x) '' U0 n z = U0 n z) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ D : ℕ, 0 < D ∧
      ∀ t : ℝ, (∀ x : ℂ, |x.im| < r₀ → (x ∈ U0 n z ↔ (t : ℂ) + x ∈ U0 n z)) →
        ∃ m : ℤ, t = (m : ℝ) * (n : ℝ) / (D : ℝ) := by
  obtain ⟨r, hr, hball_tile⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hzero)
  let r₀ : ℝ := r / 2
  have hr₀ : 0 < r₀ := half_pos hr
  let P : Set ℝ := {t : ℝ | ∀ x : ℂ, |x.im| < r₀ → (x ∈ U0 n z ↔ (t : ℂ) + x ∈ U0 n z)}
  have hP_zero : (0 : ℝ) ∈ P := fun x _ => by simp
  have hP_add : ∀ a ∈ P, ∀ b ∈ P, a + b ∈ P := by
    intro a ha b hb x hx
    have h1 := hb x hx
    have hbx_im : |((b : ℂ) + x).im| < r₀ := by simpa using hx
    have h2 := ha ((b : ℂ) + x) hbx_im
    have heq : (a : ℂ) + ((b : ℂ) + x) = ((a + b : ℝ) : ℂ) + x := by push_cast; ring
    rw [heq] at h2
    exact h1.trans h2
  have hP_neg : ∀ a ∈ P, -a ∈ P := by
    intro a ha x hx
    have hax_im : |((-a : ℝ) + x : ℂ).im| < r₀ := by simpa using hx
    have h1 := ha (((-a : ℝ) : ℂ) + x) hax_im
    have heq : (a : ℂ) + (((-a : ℝ) : ℂ) + x) = x := by push_cast; ring
    rw [heq] at h1
    exact h1.symm
  have hP_sub : ∀ a ∈ P, ∀ b ∈ P, a - b ∈ P := fun a ha b hb => by
    rw [sub_eq_add_neg]; exact hP_add a ha (-b) (hP_neg b hb)
  have hP_zsmul : ∀ (m : ℤ) (a : ℝ), a ∈ P → (m : ℝ) * a ∈ P := by
    have hnat : ∀ (k : ℕ) (a : ℝ), a ∈ P → (k : ℝ) * a ∈ P := by
      intro k
      induction k with
      | zero => intro a _; simpa using hP_zero
      | succ k ih =>
        intro a ha
        have : ((k + 1 : ℕ) : ℝ) * a = (k : ℝ) * a + a := by push_cast; ring
        rw [this]
        exact hP_add _ (ih a ha) a ha
    intro m a ha
    cases m with
    | ofNat k => simpa using hnat k a ha
    | negSucc k =>
      have : (Int.negSucc k : ℝ) * a = -(((k + 1 : ℕ) : ℝ) * a) := by
        simp only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one]; ring
      rw [this]
      exact hP_neg _ (hnat (k + 1) a ha)
  have hP_n : (n : ℝ) ∈ P := by
    intro x _
    have := hper_int hper 1 x
    simpa using this
  -- Uniform separation of P: every nonzero element of P has |t| ≥ r₀
  have hP_sep : ∀ t ∈ P, t ≠ 0 → r₀ ≤ |t| := by
    intro t ht htne
    by_contra hlt
    push Not at hlt
    have hpos_t : 0 < |t| := abs_pos.mpr htne
    have habs_mem : |t| ∈ P := by
      rcases le_or_gt 0 t with h | h
      · rw [abs_of_nonneg h]; exact ht
      · rw [abs_of_neg h]; exact hP_neg t ht
    -- Every point in ball 1 (r / 4) lies in U0 n z, contradicting volume_one_tile_inter_U0
    have hball_in_U0 : Metric.ball (1 : ℂ) (r / 4) ⊆
        ((fun t => (1 : ℂ) + t) '' tile n z) ∩ U0 n z := by
      intro x hx
      have hx_dist : ‖x - 1‖ < r / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
      have hx_tile : x ∈ (fun s => (1 : ℂ) + s) '' tile n z := by
        refine ⟨x - 1, hball_tile ?_, by ring⟩
        rw [Metric.mem_ball, dist_zero_right]
        linarith
      refine ⟨hx_tile, ?_⟩
      have hx_im : |x.im| < r / 4 := by
        have h1 : |x.im| = |(x - 1).im| := by simp
        rw [h1]
        exact lt_of_le_of_lt (Complex.abs_im_le_norm (x - 1)) hx_dist
      let m : ℤ := ⌊x.re / |t|⌋
      let y : ℂ := x - (((m : ℝ) * |t| : ℝ) : ℂ)
      have hy_re0 : 0 ≤ y.re := by
        have h1 : (m : ℝ) ≤ x.re / |t| := Int.floor_le _
        have h2 := (le_div_iff₀ hpos_t).mp h1
        simp only [y, Complex.sub_re, Complex.ofReal_re]
        linarith
      have hy_re1 : y.re < |t| := by
        have h1 : x.re / |t| < (m : ℝ) + 1 := Int.lt_floor_add_one _
        have h2 := (div_lt_iff₀ hpos_t).mp h1
        simp only [y, Complex.sub_re, Complex.ofReal_re]
        linarith
      have hy_im : y.im = x.im := by simp [y]
      have hy_norm : ‖y‖ < r := by
        have h1 := Complex.norm_le_abs_re_add_abs_im y
        rw [abs_of_nonneg hy_re0, hy_im] at h1
        dsimp only [r₀] at hlt
        linarith
      have hy_U0 : y ∈ U0 n z := by
        refine mem_iUnion₂.mpr ⟨0, ⟨0, zero_mem_integers, by simp⟩, y, hball_tile ?_, by simp⟩
        simpa [Metric.mem_ball, dist_zero_right] using hy_norm
      have hy_im_lt : |y.im| < r₀ := by rw [hy_im]; dsimp only [r₀]; linarith
      have hmP : (m : ℝ) * |t| ∈ P := hP_zsmul m |t| habs_mem
      have hshift := (hmP y hy_im_lt).mp hy_U0
      have heq : (((m : ℝ) * |t| : ℝ) : ℂ) + y = x := by dsimp [y]; ring
      rwa [heq] at hshift
    have hpos_ball : 0 < volume (Metric.ball (1 : ℂ) (r / 4)) :=
      Metric.isOpen_ball.measure_pos volume ⟨1, Metric.mem_ball_self (by linarith)⟩
    have hle : volume (Metric.ball (1 : ℂ) (r / 4)) ≤
        volume (((fun t => (1 : ℂ) + t) '' tile n z) ∩ U0 n z) := measure_mono hball_in_U0
    rw [volume_one_tile_inter_U0 hn hz hzero hdisj] at hle
    exact not_lt_of_ge hle hpos_ball
  -- S = P ∩ (0, n] is finite and nonempty
  let S : Set ℝ := {t ∈ P | 0 < t ∧ t ≤ (n : ℝ)}
  have hS_ne : S.Nonempty := ⟨(n : ℝ), hP_n, by exact_mod_cast (by omega : 0 < n), le_rfl⟩
  have hS_fin : S.Finite := by
    by_contra hinf
    let emb : ℕ ↪ ↥S := Set.Infinite.natEmbedding S hinf
    have hcomp : IsCompact (Set.Icc (0 : ℝ) (n : ℝ)) := isCompact_Icc
    have hmem : ∀ j, (emb j).1 ∈ Set.Icc (0 : ℝ) (n : ℝ) :=
      fun j => ⟨(emb j).2.2.1.le, (emb j).2.2.2⟩
    obtain ⟨p, -, φ, hφ_mono, hφ_lim⟩ := hcomp.tendsto_subseq hmem
    obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp
      (hφ_lim.eventually (Metric.ball_mem_nhds p (half_pos hr₀)))
    have hk0 : |(emb (φ k)).1 - p| < r₀ / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hk k le_rfl
    have hk1 : |(emb (φ (k + 1))).1 - p| < r₀ / 2 := by
      simpa [Metric.mem_ball, Real.dist_eq] using hk (k + 1) (Nat.le_succ k)
    have hne : (emb (φ k)).1 ≠ (emb (φ (k + 1))).1 := by
      intro h
      exact Nat.ne_of_lt (hφ_mono (Nat.lt_succ_self k)) (emb.injective (Subtype.ext h))
    have hsep_ab : r₀ ≤ |(emb (φ k)).1 - (emb (φ (k + 1))).1| :=
      hP_sep _ (hP_sub _ (emb (φ k)).2.1 _ (emb (φ (k + 1))).2.1) (sub_ne_zero.mpr hne)
    have htri : |(emb (φ k)).1 - (emb (φ (k + 1))).1| < r₀ := by
      calc |(emb (φ k)).1 - (emb (φ (k + 1))).1|
          = |((emb (φ k)).1 - p) - ((emb (φ (k + 1))).1 - p)| := by ring_nf
        _ ≤ |(emb (φ k)).1 - p| + |(emb (φ (k + 1))).1 - p| := abs_sub _ _
        _ < r₀ / 2 + r₀ / 2 := add_lt_add hk0 hk1
        _ = r₀ := add_halves r₀
    linarith
  let Sf : Finset ℝ := hS_fin.toFinset
  have hSf_ne : Sf.Nonempty := (Set.Finite.toFinset_nonempty hS_fin).mpr hS_ne
  let d₀ : ℝ := Sf.min' hSf_ne
  have hd₀_S : d₀ ∈ S := (Set.Finite.mem_toFinset hS_fin).mp (Finset.min'_mem Sf hSf_ne)
  have hd₀_P : d₀ ∈ P := hd₀_S.1
  have hd₀_pos : 0 < d₀ := hd₀_S.2.1
  have hd₀_le_n : d₀ ≤ (n : ℝ) := hd₀_S.2.2
  have hd₀_div : ∀ t ∈ P, ∃ m : ℤ, t = (m : ℝ) * d₀ := by
    intro t ht
    let m : ℤ := ⌊t / d₀⌋
    let rem : ℝ := t - (m : ℝ) * d₀
    have hrem_P : rem ∈ P := hP_sub t ht _ (hP_zsmul m d₀ hd₀_P)
    have hrem_ge : 0 ≤ rem := by
      have h1 : (m : ℝ) ≤ t / d₀ := Int.floor_le _
      have := (le_div_iff₀ hd₀_pos).mp h1
      linarith
    have hrem_lt : rem < d₀ := by
      have h1 : t / d₀ < (m : ℝ) + 1 := Int.lt_floor_add_one _
      have := (div_lt_iff₀ hd₀_pos).mp h1
      linarith
    have hrem_zero : rem = 0 := by
      by_contra hnz
      have hrem_pos : 0 < rem := lt_of_le_of_ne hrem_ge (Ne.symm hnz)
      have hrem_S : rem ∈ S := ⟨hrem_P, hrem_pos, hrem_lt.le.trans hd₀_le_n⟩
      have hmin : d₀ ≤ rem := Finset.min'_le Sf rem ((Set.Finite.mem_toFinset hS_fin).mpr hrem_S)
      linarith
    exact ⟨m, by linarith⟩
  obtain ⟨Dz, hDz⟩ := hd₀_div (n : ℝ) hP_n
  have hDz_pos : 0 < Dz := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hpos_r : (0 : ℝ) < (Dz : ℝ) := by nlinarith
    exact_mod_cast hpos_r
  let D : ℕ := Dz.toNat
  have hD_pos : 0 < D := by omega
  have hD_cast : (D : ℝ) = (Dz : ℝ) := by
    have : (D : ℤ) = Dz := Int.toNat_of_nonneg hDz_pos.le
    exact_mod_cast this
  have hd₀_eq : d₀ = (n : ℝ) / (D : ℝ) := by
    have hD_ne : (D : ℝ) ≠ 0 := by exact_mod_cast hD_pos.ne'
    rw [eq_div_iff hD_ne, mul_comm, hD_cast]
    exact hDz.symm
  refine ⟨r₀, hr₀, D, hD_pos, fun t ht => ?_⟩
  obtain ⟨m, hm⟩ := hd₀_div t ht
  exact ⟨m, by rw [hm, hd₀_eq]; ring⟩

private lemma points_in_ball_lower_bound {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n)
    (hc : Covers n z)
    (hsep : ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ integers n z, ∀ b ∈ integers n z, a ≠ b → δ ≤ ‖a - b‖) :
    ∃ R : ℝ, 0 < R ∧ ∀ L : ℝ, 4 * R ≤ L →
      let V : Finset ℂ := (finite_integers_inter_closedBall hsep 0 L).toFinset.filter (fun y => ‖y‖ < L)
      (L / (8 * R)) ^ 2 ≤ (V.card : ℝ) := by
  obtain ⟨R, hR, hbd⟩ := tile_bounded hn hz
  refine ⟨R, hR, fun L hL => ?_⟩
  dsimp only
  let V : Finset ℂ := (finite_integers_inter_closedBall hsep 0 L).toFinset.filter (fun y => ‖y‖ < L)
  let M : ℕ := ⌊L / (4 * R)⌋₊
  have hM_ge : L / (8 * R) ≤ (M : ℝ) := by
    have h1 : 1 ≤ L / (4 * R) := by rw [one_le_div (by positivity)]; linarith
    have h2 : L / (4 * R) - 1 < (M : ℝ) := Nat.sub_one_lt_floor _
    have h3 : (1 : ℝ) ≤ (M : ℝ) := by
      have hM1 : 1 ≤ M := Nat.le_floor (by simpa using h1)
      exact_mod_cast hM1
    have h4 : L / (8 * R) = (L / (4 * R)) / 2 := by ring
    linarith
  -- Pack M × M grid points c(i, j) = (2*i*R, 2*j*R)
  let ctr : Fin M × Fin M → ℂ := fun p =>
    ⟨2 * (p.1.val : ℝ) * R, 2 * (p.2.val : ℝ) * R⟩
  have hex : ∀ p : Fin M × Fin M, ∃ y ∈ integers n z, ctr p - y ∈ tile n z := fun p => hc (ctr p)
  choose y hy_int hy_tile using hex
  have hy_in_V : ∀ p : Fin M × Fin M, y p ∈ V := by
    intro p
    have hdist : ‖ctr p - y p‖ < R := hbd _ (hy_tile p)
    have hL_pos : 0 < L := by linarith
    have hM_le : (M : ℝ) ≤ L / (4 * R) := Nat.floor_le (by positivity)
    have h4MR : 4 * (M : ℝ) * R ≤ L := by
      have := (le_div_iff₀ (by positivity : 0 < 4 * R)).mp hM_le
      linarith
    have hi_lt : (p.1.val : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast p.1.isLt
    have hj_lt : (p.2.val : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast p.2.isLt
    have hctr_norm : ‖ctr p‖ ≤ L - 4 * R := by
      have h1 := Complex.norm_le_abs_re_add_abs_im (ctr p)
      have hre0 : 0 ≤ (ctr p).re := by simp [ctr]; positivity
      have him0 : 0 ≤ (ctr p).im := by simp [ctr]; positivity
      rw [abs_of_nonneg hre0, abs_of_nonneg him0] at h1
      simp only [ctr] at h1
      nlinarith
    have hy_norm : ‖y p‖ < L := by
      have h1 : ‖y p‖ ≤ ‖ctr p‖ + ‖ctr p - y p‖ := by
        calc ‖y p‖ = ‖ctr p - (ctr p - y p)‖ := by congr 1; ring
          _ ≤ ‖ctr p‖ + ‖ctr p - y p‖ := norm_sub_le _ _
      linarith
    refine Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ⟨hy_int p, ?_⟩, hy_norm⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using hy_norm.le
  have hy_inj : Function.Injective y := by
    intro p q hpq
    by_contra hne
    have hdist_ctr : 2 * R ≤ ‖ctr p - ctr q‖ := by
      have hcases : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
        by_contra h
        push Not at h
        exact hne (Prod.ext h.1 h.2)
      rcases hcases with h1 | h2
      · have hre : 2 * R ≤ |(ctr p - ctr q).re| := by
          simp only [ctr, Complex.sub_re]
          have hne_z : (p.1.val : ℤ) - (q.1.val : ℤ) ≠ 0 := by
            intro h0
            exact h1 (Fin.ext (by omega))
          have hdiff : (1 : ℝ) ≤ |(p.1.val : ℝ) - (q.1.val : ℝ)| := by
            have : (1 : ℤ) ≤ |(p.1.val : ℤ) - (q.1.val : ℤ)| := Int.one_le_abs hne_z
            exact_mod_cast this
          have hfac : 2 * (p.1.val : ℝ) * R - 2 * (q.1.val : ℝ) * R =
              (2 * R) * ((p.1.val : ℝ) - (q.1.val : ℝ)) := by ring
          rw [hfac, abs_mul, abs_of_pos (by positivity : 0 < 2 * R)]
          nlinarith
        exact hre.trans (Complex.abs_re_le_norm _)
      · have him : 2 * R ≤ |(ctr p - ctr q).im| := by
          simp only [ctr, Complex.sub_im]
          have hne_z : (p.2.val : ℤ) - (q.2.val : ℤ) ≠ 0 := by
            intro h0
            exact h2 (Fin.ext (by omega))
          have hdiff : (1 : ℝ) ≤ |(p.2.val : ℝ) - (q.2.val : ℝ)| := by
            have : (1 : ℤ) ≤ |(p.2.val : ℤ) - (q.2.val : ℤ)| := Int.one_le_abs hne_z
            exact_mod_cast this
          have hfac : 2 * (p.2.val : ℝ) * R - 2 * (q.2.val : ℝ) * R =
              (2 * R) * ((p.2.val : ℝ) - (q.2.val : ℝ)) := by ring
          rw [hfac, abs_mul, abs_of_pos (by positivity : 0 < 2 * R)]
          nlinarith
        exact him.trans (Complex.abs_im_le_norm _)
    have hpR : ‖ctr p - y p‖ < R := hbd _ (hy_tile p)
    have hqR : ‖ctr q - y q‖ < R := hbd _ (hy_tile q)
    have htri : ‖ctr p - ctr q‖ < 2 * R := by
      have : ctr p - ctr q = (ctr p - y p) - (ctr q - y q) := by rw [hpq]; ring
      rw [this]
      calc ‖(ctr p - y p) - (ctr q - y q)‖ ≤ ‖ctr p - y p‖ + ‖ctr q - y q‖ := norm_sub_le _ _
        _ < R + R := add_lt_add hpR hqR
        _ = 2 * R := by ring
    linarith
  have hcard : M * M ≤ V.card := by
    have h1 : (Finset.univ.image y).card ≤ V.card :=
      Finset.card_le_card (Finset.image_subset_iff.mpr fun p _ => hy_in_V p)
    rw [Finset.card_image_of_injective _ hy_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin] at h1
    exact h1
  have hcard_r : ((M : ℝ) ^ 2) ≤ (V.card : ℝ) := by
    have : ((M * M : ℕ) : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hcard
    simpa [sq] using this
  have hL_nonneg : 0 ≤ L / (8 * R) := div_nonneg (by linarith) (by positivity)
  have hsq : (L / (8 * R)) ^ 2 ≤ (M : ℝ) ^ 2 :=
    pow_le_pow_left₀ hL_nonneg hM_ge 2
  exact hsq.trans hcard_r

private lemma card_separated_finset_le (S : Finset ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hbd : ∀ x ∈ S, |x| ≤ B) (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 < |x - y|) :
    (S.card : ℝ) ≤ 2 * B + 2 := by
  let f : ℝ → ℕ := fun x => ⌊x + B⌋₊
  have hf_mem : ∀ x ∈ S, f x ∈ Finset.range (⌊2 * B⌋₊ + 1) := by
    intro x hx
    rw [Finset.mem_range]
    have hxB : x + B ≤ 2 * B := by linarith [(abs_le.mp (hbd x hx)).2]
    exact Nat.lt_succ_of_le (Nat.floor_mono hxB)
  have hf_inj : Set.InjOn f (S : Set ℝ) := by
    intro x hx y hy hxy
    by_contra hne
    have hx0 : 0 ≤ x + B := by linarith [(abs_le.mp (hbd x hx)).1]
    have hy0 : 0 ≤ y + B := by linarith [(abs_le.mp (hbd y hy)).1]
    have hx1 : (f x : ℝ) ≤ x + B := Nat.floor_le hx0
    have hx2 : x + B < (f x : ℝ) + 1 := Nat.lt_floor_add_one _
    have hy1 : (f y : ℝ) ≤ y + B := Nat.floor_le hy0
    have hy2 : y + B < (f y : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [hxy] at hx1 hx2
    have hdiff : |x - y| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith [hsep x hx y hy hne]
  have hcard : S.card ≤ ⌊2 * B⌋₊ + 1 := by
    calc S.card = (S.image f).card := (Finset.card_image_of_injOn hf_inj).symm
      _ ≤ (Finset.range (⌊2 * B⌋₊ + 1)).card := Finset.card_le_card (Finset.image_subset_iff.mpr hf_mem)
      _ = ⌊2 * B⌋₊ + 1 := Finset.card_range _
  have hfl : (⌊2 * B⌋₊ : ℝ) ≤ 2 * B := Nat.floor_le (by linarith)
  have hcard_r : (S.card : ℝ) ≤ (⌊2 * B⌋₊ : ℝ) + 1 := by exact_mod_cast hcard
  linarith

private lemma large_component_cauchy_schwarz {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    [DecidableEq γ] (V : Finset α) (f : α → β) (g : α → γ)
    (hinj : ∀ u ∈ V, ∀ v ∈ V, f u = f v → g u = g v → u = v) (hVne : V.Nonempty) :
    ∃ C ⊆ V, C.Nonempty ∧
      (∀ u ∈ C, ∀ v ∈ C,
        Relation.EqvGen (fun a b : α => a ∈ V ∧ b ∈ V ∧ (f a = f b ∨ g a = g b)) u v) ∧
      (V.card : ℝ) ^ 2 ≤ (C.card : ℝ) * ((V.image f).card : ℝ) * ((V.image g).card : ℝ) := by
  classical
  let rel : α → α → Prop := fun a b => a ∈ V ∧ b ∈ V ∧ (f a = f b ∨ g a = g b)
  let eqv : α → α → Prop := Relation.EqvGen rel
  have heqv_refl : ∀ a, eqv a a := Relation.EqvGen.refl
  have heqv_symm : ∀ a b, eqv a b → eqv b a := fun _ _ h => Relation.EqvGen.symm _ _ h
  have heqv_trans : ∀ a b c, eqv a b → eqv b c → eqv a c :=
    fun _ _ _ h1 h2 => Relation.EqvGen.trans _ _ _ h1 h2
  -- Class of v in V
  let cls : α → Finset α := fun v => V.filter (fun u => eqv v u)
  let classes : Finset (Finset α) := V.image cls
  have hclasses_ne : classes.Nonempty := hVne.image cls
  have hcls_mem : ∀ v ∈ V, v ∈ cls v := fun v hv => Finset.mem_filter.mpr ⟨hv, heqv_refl v⟩
  have hcls_eq_or_disj : ∀ C₁ ∈ classes, ∀ C₂ ∈ classes, C₁ ≠ C₂ → Disjoint C₁ C₂ := by
    intro C₁ hC₁ C₂ hC₂ hne
    obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_image.mp hC₁
    obtain ⟨v₂, hv₂, rfl⟩ := Finset.mem_image.mp hC₂
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    apply hne
    have h1 := (Finset.mem_filter.mp hu₁).2
    have h2 := (Finset.mem_filter.mp hu₂).2
    have hv12 : eqv v₁ v₂ := heqv_trans v₁ u v₂ h1 (heqv_symm v₂ u h2)
    ext w
    simp only [cls, Finset.mem_filter]
    exact ⟨fun ⟨hw, h⟩ => ⟨hw, heqv_trans v₂ v₁ w (heqv_symm v₁ v₂ hv12) h⟩,
      fun ⟨hw, h⟩ => ⟨hw, heqv_trans v₁ v₂ w hv12 h⟩⟩
  have hbiUnion_eq : classes.biUnion id = V := by
    ext u
    simp only [Finset.mem_biUnion, id_eq]
    constructor
    · rintro ⟨C, hC, huC⟩
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hC
      exact (Finset.mem_filter.mp huC).1
    · intro hu
      exact ⟨cls u, Finset.mem_image_of_mem cls hu, hcls_mem u hu⟩
  have hsum_card : ∑ C ∈ classes, C.card = V.card := by
    rw [← hbiUnion_eq]
    exact (Finset.card_biUnion fun C₁ hC₁ C₂ hC₂ hne => hcls_eq_or_disj C₁ hC₁ C₂ hC₂ hne).symm
  -- Distinct classes have disjoint f-images and disjoint g-images
  have hdisj_f : ∀ C₁ ∈ classes, ∀ C₂ ∈ classes, C₁ ≠ C₂ → Disjoint (C₁.image f) (C₂.image f) := by
    intro C₁ hC₁ C₂ hC₂ hne
    obtain ⟨v₁, _, rfl⟩ := Finset.mem_image.mp hC₁
    obtain ⟨v₂, _, rfl⟩ := Finset.mem_image.mp hC₂
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hy₁
    obtain ⟨u₂, hu₂, hfu⟩ := Finset.mem_image.mp hy₂
    have hu₁V := (Finset.mem_filter.mp hu₁).1
    have hu₂V := (Finset.mem_filter.mp hu₂).1
    have hu12 : eqv u₁ u₂ := Relation.EqvGen.rel u₁ u₂ ⟨hu₁V, hu₂V, Or.inl hfu.symm⟩
    have hv12 : eqv v₁ v₂ :=
      heqv_trans v₁ u₁ v₂ (Finset.mem_filter.mp hu₁).2
        (heqv_trans u₁ u₂ v₂ hu12 (heqv_symm v₂ u₂ (Finset.mem_filter.mp hu₂).2))
    apply hne
    ext w
    simp only [cls, Finset.mem_filter]
    exact ⟨fun ⟨hw, h⟩ => ⟨hw, heqv_trans v₂ v₁ w (heqv_symm v₁ v₂ hv12) h⟩,
      fun ⟨hw, h⟩ => ⟨hw, heqv_trans v₁ v₂ w hv12 h⟩⟩
  have hdisj_g : ∀ C₁ ∈ classes, ∀ C₂ ∈ classes, C₁ ≠ C₂ → Disjoint (C₁.image g) (C₂.image g) := by
    intro C₁ hC₁ C₂ hC₂ hne
    obtain ⟨v₁, _, rfl⟩ := Finset.mem_image.mp hC₁
    obtain ⟨v₂, _, rfl⟩ := Finset.mem_image.mp hC₂
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hy₁
    obtain ⟨u₂, hu₂, hgu⟩ := Finset.mem_image.mp hy₂
    have hu₁V := (Finset.mem_filter.mp hu₁).1
    have hu₂V := (Finset.mem_filter.mp hu₂).1
    have hu12 : eqv u₁ u₂ := Relation.EqvGen.rel u₁ u₂ ⟨hu₁V, hu₂V, Or.inr hgu.symm⟩
    have hv12 : eqv v₁ v₂ :=
      heqv_trans v₁ u₁ v₂ (Finset.mem_filter.mp hu₁).2
        (heqv_trans u₁ u₂ v₂ hu12 (heqv_symm v₂ u₂ (Finset.mem_filter.mp hu₂).2))
    apply hne
    ext w
    simp only [cls, Finset.mem_filter]
    exact ⟨fun ⟨hw, h⟩ => ⟨hw, heqv_trans v₂ v₁ w (heqv_symm v₁ v₂ hv12) h⟩,
      fun ⟨hw, h⟩ => ⟨hw, heqv_trans v₁ v₂ w hv12 h⟩⟩
  have hsum_f : ∑ C ∈ classes, (C.image f).card ≤ (V.image f).card := by
    rw [← Finset.card_biUnion (fun C₁ hC₁ C₂ hC₂ hne => hdisj_f C₁ hC₁ C₂ hC₂ hne)]
    refine Finset.card_le_card ?_
    intro y hy
    obtain ⟨C, hC, hyC⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hyC
    exact Finset.mem_image_of_mem f (Finset.mem_filter.mp hu).1
  have hsum_g : ∑ C ∈ classes, (C.image g).card ≤ (V.image g).card := by
    rw [← Finset.card_biUnion (fun C₁ hC₁ C₂ hC₂ hne => hdisj_g C₁ hC₁ C₂ hC₂ hne)]
    refine Finset.card_le_card ?_
    intro y hy
    obtain ⟨C, hC, hyC⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hyC
    exact Finset.mem_image_of_mem g (Finset.mem_filter.mp hu).1
  have hC_le_prod : ∀ C ∈ classes, C.card ≤ (C.image f).card * (C.image g).card := by
    intro C hC
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hC
    have hsub : (cls v).image (fun u => (f u, g u)) ⊆ (cls v).image f ×ˢ (cls v).image g := by
      intro p hp
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem f hu, Finset.mem_image_of_mem g hu⟩
    have hcard_img : ((cls v).image (fun u => (f u, g u))).card = (cls v).card := by
      refine Finset.card_image_of_injOn fun u₁ hu₁ u₂ hu₂ heq => ?_
      have hp := Prod.mk.inj heq
      exact hinj u₁ (Finset.mem_filter.mp hu₁).1 u₂ (Finset.mem_filter.mp hu₂).1 hp.1 hp.2
    rw [← hcard_img, ← Finset.card_product]
    exact Finset.card_le_card hsub
  -- Pick C₀ ∈ classes of maximal cardinality
  obtain ⟨C₀, hC₀_mem, hC₀_max⟩ := Finset.exists_max_image classes Finset.card hclasses_ne
  obtain ⟨v₀, hv₀, hC₀_eq⟩ := Finset.mem_image.mp hC₀_mem
  refine ⟨C₀, ?_, ?_, ?_, ?_⟩
  · rw [← hC₀_eq]; exact Finset.filter_subset _ _
  · rw [← hC₀_eq]; exact ⟨v₀, hcls_mem v₀ hv₀⟩
  · intro u hu w hw
    rw [← hC₀_eq] at hu hw
    exact heqv_trans u v₀ w (heqv_symm v₀ u (Finset.mem_filter.mp hu).2) (Finset.mem_filter.mp hw).2
  · -- Cauchy-Schwarz: V.card ≤ √C₀.card * ∑ √(a_C * b_C) ≤ √C₀.card * √(∑ a_C) * √(∑ b_C)
    have hstep1 : (V.card : ℝ) ≤ Real.sqrt (C₀.card : ℝ) *
        ∑ C ∈ classes, Real.sqrt ((C.image f).card : ℝ) * Real.sqrt ((C.image g).card : ℝ) := by
      rw [← hsum_card, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun C hC => ?_
      have h1 : (C.card : ℝ) ≤ (C₀.card : ℝ) := by exact_mod_cast hC₀_max C hC
      have h2 : (C.card : ℝ) ≤ ((C.image f).card : ℝ) * ((C.image g).card : ℝ) := by
        exact_mod_cast hC_le_prod C hC
      have hsq : (C.card : ℝ) = Real.sqrt (C.card : ℝ) * Real.sqrt (C.card : ℝ) :=
        (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm
      rw [hsq, ← Real.sqrt_mul (Nat.cast_nonneg ((C.image f).card))]
      exact mul_le_mul (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq classes
      (fun C => Real.sqrt ((C.image f).card : ℝ))
      (fun C => Real.sqrt ((C.image g).card : ℝ))
    have hsq_f : ∑ C ∈ classes, (Real.sqrt ((C.image f).card : ℝ)) ^ 2 ≤ ((V.image f).card : ℝ) := by
      have : ∑ C ∈ classes, (Real.sqrt ((C.image f).card : ℝ)) ^ 2 =
          ∑ C ∈ classes, ((C.image f).card : ℝ) :=
        Finset.sum_congr rfl fun C _ => Real.sq_sqrt (Nat.cast_nonneg _)
      rw [this, ← Nat.cast_sum]
      exact_mod_cast hsum_f
    have hsq_g : ∑ C ∈ classes, (Real.sqrt ((C.image g).card : ℝ)) ^ 2 ≤ ((V.image g).card : ℝ) := by
      have : ∑ C ∈ classes, (Real.sqrt ((C.image g).card : ℝ)) ^ 2 =
          ∑ C ∈ classes, ((C.image g).card : ℝ) :=
        Finset.sum_congr rfl fun C _ => Real.sq_sqrt (Nat.cast_nonneg _)
      rw [this, ← Nat.cast_sum]
      exact_mod_cast hsum_g
    have hsq1 : (V.card : ℝ) ^ 2 ≤ (C₀.card : ℝ) *
        (∑ C ∈ classes, Real.sqrt ((C.image f).card : ℝ) * Real.sqrt ((C.image g).card : ℝ)) ^ 2 := by
      have h := pow_le_pow_left₀ (Nat.cast_nonneg _) hstep1 2
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at h
      exact h
    have hprod_le : (∑ C ∈ classes, Real.sqrt ((C.image f).card : ℝ) *
        Real.sqrt ((C.image g).card : ℝ)) ^ 2 ≤
        ((V.image f).card : ℝ) * ((V.image g).card : ℝ) :=
      hcs.trans (mul_le_mul hsq_f hsq_g (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
    calc (V.card : ℝ) ^ 2
        ≤ (C₀.card : ℝ) * (∑ C ∈ classes, Real.sqrt ((C.image f).card : ℝ) *
            Real.sqrt ((C.image g).card : ℝ)) ^ 2 := hsq1
      _ ≤ (C₀.card : ℝ) * (((V.image f).card : ℝ) * ((V.image g).card : ℝ)) :=
          mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg _)
      _ = (C₀.card : ℝ) * ((V.image f).card : ℝ) * ((V.image g).card : ℝ) := by ring

private lemma large_component_in_lattice {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n)
    (hc : Covers n z) (him : z.im ≠ 0)
    (hdisj : ∀ a ∈ integers n z, ∀ b ∈ integers n z, a ≠ b →
      volume (((fun t => a + t) '' tile n z) ∩ ((fun t => b + t) '' tile n z)) = 0)
    (hsep : ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ integers n z, ∀ b ∈ integers n z, a ≠ b → δ ≤ ‖a - b‖)
    (hzero : (0 : ℂ) ∈ interior (tile n z))
    (hper : (fun x => (n : ℂ) + x) '' U0 n z = U0 n z)
    (hloc : ∃ r : ℝ, 0 < r ∧ ∀ k : ℕ, 1 ≤ k → ∀ y ∈ integers n z, ∀ x : ℂ,
      |x.im| + (n : ℝ) < r * ‖z‖ ^ k → (x ∈ U0 n z ↔ z ^ k * y + x ∈ U0 n z))
    (hdiv : ∀ M : ℝ, 0 < M → ∃ K : ℕ, ∀ k ≥ K, ∀ y₁ ∈ integers n z, ∀ y₂ ∈ integers n z,
      (z ^ k * y₁).im ≠ (z ^ k * y₂).im → M < |(z ^ k * (y₁ - y₂)).im|) :
    ∃ (k : ℕ) (D : ℕ) (R : ℝ) (c₀ : ℝ), 1 ≤ k ∧ 0 < D ∧ 0 < R ∧ 0 < c₀ ∧
      (∀ k' ≥ k, ∀ y₁ ∈ integers n z, ∀ y₂ ∈ integers n z,
        (z ^ k' * y₁).im ≠ (z ^ k' * y₂).im → 1 < |(z ^ k' * (y₁ - y₂)).im|) ∧
      (∀ k' ≥ k, ∀ y₁ ∈ integers n z, ∀ y₂ ∈ integers n z,
        (z ^ k' * y₁).im = (z ^ k' * y₂).im →
          ∃ m : ℤ, z ^ k' * (y₁ - y₂) = (((m : ℝ) * (n : ℝ) / (D : ℝ)) : ℂ)) ∧
      ∀ L : ℝ, max (4 * R) 1 ≤ L →
        ∃ C : Finset ℂ, (∀ y ∈ C, y ∈ integers n z ∧ ‖y‖ < L) ∧ C.Nonempty ∧
          c₀ * L ^ 2 ≤ (C.card : ℝ) ∧
          ∀ y₀ ∈ C, ∀ y ∈ C, ∃ m₁ m₂ : ℤ,
            z ^ (k + 1) * (y - y₀) =
              (((m₁ : ℝ) * (n : ℝ) / (D : ℝ)) : ℂ) * z + (((m₂ : ℝ) * (n : ℝ) / (D : ℝ)) : ℂ) := by
  obtain ⟨r, hr, hloc⟩ := hloc
  obtain ⟨r₀, hr₀, D, hD, hP⟩ := horizontal_period_group hn hz hdisj hzero hper
  obtain ⟨K₁, hK₁⟩ := hdiv 1 zero_lt_one
  obtain ⟨R, hR, hV_lb⟩ := points_in_ball_lower_bound hn hz hc hsep
  have hzgt : 1 < ‖z‖ := norm_z_gt_one hn hz
  have hzne : z ≠ 0 := z_ne_zero hn hz
  -- Choose k ≥ max K₁ 1 so that r₀ + n < r * ‖z‖ ^ k
  have htend : Tendsto (fun m : ℕ => r * ‖z‖ ^ m) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hr (tendsto_pow_atTop_atTop_of_one_lt hzgt)
  obtain ⟨K₂, hK₂⟩ := Filter.eventually_atTop.mp (htend.eventually_gt_atTop (r₀ + (n : ℝ)))
  let k : ℕ := max (max K₁ K₂) 1
  have hk1 : 1 ≤ k := le_max_right _ _
  have hk_K1 : K₁ ≤ k := le_trans (le_max_left _ _) (le_max_left _ _)
  have hk_K2 : K₂ ≤ k := le_trans (le_max_right _ _) (le_max_left _ _)
  have hsep_im : ∀ k' ≥ k, ∀ y₁ ∈ integers n z, ∀ y₂ ∈ integers n z,
      (z ^ k' * y₁).im ≠ (z ^ k' * y₂).im → 1 < |(z ^ k' * (y₁ - y₂)).im| :=
    fun k' hk' => hK₁ k' (hk_K1.trans hk')
  have hsame : ∀ k' ≥ k, ∀ y₁ ∈ integers n z, ∀ y₂ ∈ integers n z,
      (z ^ k' * y₁).im = (z ^ k' * y₂).im →
        ∃ m : ℤ, z ^ k' * (y₁ - y₂) = (((m : ℝ) * (n : ℝ) / (D : ℝ)) : ℂ) := by
    intro k' hk' y₁ hy₁ y₂ hy₂ heq_im
    have him0 : (z ^ k' * (y₁ - y₂)).im = 0 := by
      rw [mul_sub, Complex.sub_im]; linarith
    let t : ℝ := (z ^ k' * (y₁ - y₂)).re
    have ht_eq : (t : ℂ) = z ^ k' * (y₁ - y₂) := Complex.ext rfl (by simpa using him0.symm)
    have ht_per : ∀ x : ℂ, |x.im| < r₀ → (x ∈ U0 n z ↔ (t : ℂ) + x ∈ U0 n z) := by
      intro x hx
      have hbd1 : |x.im| + (n : ℝ) < r * ‖z‖ ^ k' := by
        have h1 : r₀ + (n : ℝ) < r * ‖z‖ ^ k' := hK₂ k' (hk_K2.trans hk')
        linarith
      have hbd2 : |((t : ℂ) + x).im| + (n : ℝ) < r * ‖z‖ ^ k' := by
        simpa using hbd1
      have h1 := hloc k' (by omega) y₁ hy₁ x hbd1
      have h2 := hloc k' (by omega) y₂ hy₂ ((t : ℂ) + x) hbd2
      have hadd : z ^ k' * y₂ + ((t : ℂ) + x) = z ^ k' * y₁ + x := by rw [ht_eq]; ring
      rw [hadd] at h2
      exact h1.trans h2.symm
    obtain ⟨m, hm⟩ := hP t ht_per
    refine ⟨m, ?_⟩
    rw [← ht_eq, hm]
    push_cast
    rfl
  -- Define constant c₀ for the component lower bound
  let C1 : ℝ := 2 * ‖z‖ ^ k + 2
  let C2 : ℝ := 2 * ‖z‖ ^ (k + 1) + 2
  let c₀ : ℝ := (1 / (8 * R)) ^ 4 / (C1 * C2)
  have hc₀_pos : 0 < c₀ := by positivity
  refine ⟨k, D, R, c₀, hk1, hD, hR, hc₀_pos, hsep_im, hsame, fun L hL => ?_⟩
  have hL4R : 4 * R ≤ L := le_trans (le_max_left _ _) hL
  have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hL
  let V : Finset ℂ := (finite_integers_inter_closedBall hsep 0 L).toFinset.filter (fun y => ‖y‖ < L)
  have hV_lb' : (L / (8 * R)) ^ 2 ≤ (V.card : ℝ) := hV_lb L hL4R
  have hV_ne : V.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, Finset.card_empty, Nat.cast_zero] at hV_lb'
    have hpos : 0 < (L / (8 * R)) ^ 2 := by positivity
    linarith
  let fk : ℂ → ℝ := fun y => (z ^ k * y).im
  let fk1 : ℂ → ℝ := fun y => (z ^ (k + 1) * y).im
  have hinj_fg : ∀ u ∈ V, ∀ v ∈ V, fk u = fk v → fk1 u = fk1 v → u = v := by
    intro u _ v _ h1 h2
    have hzk_im : (z ^ k * (u - v)).im = 0 := by
      rw [mul_sub, Complex.sub_im]; exact sub_eq_zero.mpr h1
    have hzk1_im : (z ^ (k + 1) * (u - v)).im = 0 := by
      rw [mul_sub, Complex.sub_im]; exact sub_eq_zero.mpr h2
    have hmul_im : (z * (z ^ k * (u - v))).im = 0 := by
      convert hzk1_im using 2; ring
    rw [Complex.mul_im, hzk_im, mul_zero, zero_add] at hmul_im
    have hzk_re : (z ^ k * (u - v)).re = 0 := (mul_eq_zero.mp hmul_im).resolve_left him
    have hzk_eq : z ^ k * (u - v) = 0 := Complex.ext hzk_re hzk_im
    have huv0 : u - v = 0 := (mul_eq_zero.mp hzk_eq).resolve_left (pow_ne_zero k hzne)
    exact sub_eq_zero.mp huv0
  obtain ⟨C, hCV, hCne, hCeqv, hC_cs⟩ := large_component_cauchy_schwarz V fk fk1 hinj_fg hV_ne
  -- Upper bounds on |(V.image fk)| and |(V.image fk1)|
  have hV_mem : ∀ y ∈ V, y ∈ integers n z ∧ ‖y‖ < L := fun y hy =>
    ⟨((Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hy).1).1, (Finset.mem_filter.mp hy).2⟩
  have hfk_card : ((V.image fk).card : ℝ) ≤ C1 * L := by
    have h1 := card_separated_finset_le (V.image fk) (‖z‖ ^ k * L) (by positivity)
      (fun x hx => by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        calc |(z ^ k * y).im| ≤ ‖z ^ k * y‖ := Complex.abs_im_le_norm _
          _ = ‖z‖ ^ k * ‖y‖ := by rw [norm_mul, norm_pow]
          _ ≤ ‖z‖ ^ k * L := mul_le_mul_of_nonneg_left (hV_mem y hy).2.le (by positivity))
      (fun x hx w hw hxw => by
        obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hw
        have hsub : fk y₁ - fk y₂ = (z ^ k * (y₁ - y₂)).im := by
          simp only [fk, mul_sub, Complex.sub_im]
        rw [hsub]
        exact hsep_im k le_rfl y₁ (hV_mem y₁ hy₁).1 y₂ (hV_mem y₂ hy₂).1 hxw)
    have : 2 * (‖z‖ ^ k * L) + 2 ≤ C1 * L := by
      dsimp [C1]; nlinarith
    exact h1.trans this
  have hfk1_card : ((V.image fk1).card : ℝ) ≤ C2 * L := by
    have h1 := card_separated_finset_le (V.image fk1) (‖z‖ ^ (k + 1) * L) (by positivity)
      (fun x hx => by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        calc |(z ^ (k + 1) * y).im| ≤ ‖z ^ (k + 1) * y‖ := Complex.abs_im_le_norm _
          _ = ‖z‖ ^ (k + 1) * ‖y‖ := by rw [norm_mul, norm_pow]
          _ ≤ ‖z‖ ^ (k + 1) * L := mul_le_mul_of_nonneg_left (hV_mem y hy).2.le (by positivity))
      (fun x hx w hw hxw => by
        obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hw
        have hsub : fk1 y₁ - fk1 y₂ = (z ^ (k + 1) * (y₁ - y₂)).im := by
          simp only [fk1, mul_sub, Complex.sub_im]
        rw [hsub]
        exact hsep_im (k + 1) (Nat.le_succ k) y₁ (hV_mem y₁ hy₁).1 y₂ (hV_mem y₂ hy₂).1 hxw)
    have : 2 * (‖z‖ ^ (k + 1) * L) + 2 ≤ C2 * L := by
      dsimp [C2]; nlinarith
    exact h1.trans this
  have hC_lb : c₀ * L ^ 2 ≤ (C.card : ℝ) := by
    have hV4 : (1 / (8 * R)) ^ 4 * L ^ 4 ≤ (V.card : ℝ) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hV_lb' 2
      have heq : ((L / (8 * R)) ^ 2) ^ 2 = (1 / (8 * R)) ^ 4 * L ^ 4 := by ring
      rwa [heq] at hsq
    have hprod_ub : ((V.image fk).card : ℝ) * ((V.image fk1).card : ℝ) ≤ C1 * C2 * L ^ 2 := by
      calc ((V.image fk).card : ℝ) * ((V.image fk1).card : ℝ)
          ≤ (C1 * L) * (C2 * L) := mul_le_mul hfk_card hfk1_card (Nat.cast_nonneg _) (by positivity)
        _ = C1 * C2 * L ^ 2 := by ring
    have h1 : (1 / (8 * R)) ^ 4 * L ^ 4 ≤ (C.card : ℝ) * (C1 * C2 * L ^ 2) := by
      calc (1 / (8 * R)) ^ 4 * L ^ 4 ≤ (V.card : ℝ) ^ 2 := hV4
        _ ≤ (C.card : ℝ) * ((V.image fk).card : ℝ) * ((V.image fk1).card : ℝ) := hC_cs
        _ = (C.card : ℝ) * (((V.image fk).card : ℝ) * ((V.image fk1).card : ℝ)) := by ring
        _ ≤ (C.card : ℝ) * (C1 * C2 * L ^ 2) :=
            mul_le_mul_of_nonneg_left hprod_ub (Nat.cast_nonneg _)
    have hpos_denom : 0 < C1 * C2 * L ^ 2 := by positivity
    have hdiv_le : ((1 / (8 * R)) ^ 4 * L ^ 4) / (C1 * C2 * L ^ 2) ≤ (C.card : ℝ) :=
      (div_le_iff₀ hpos_denom).mpr (by linarith)
    have hsimp : ((1 / (8 * R)) ^ 4 * L ^ 4) / (C1 * C2 * L ^ 2) = c₀ * L ^ 2 := by
      dsimp [c₀]
      have hLne : L ≠ 0 := by linarith
      field_simp [hLne]
    rwa [hsimp] at hdiv_le
  -- Every two points in C differ by a lattice step
  have hlat : ∀ y₀ ∈ C, ∀ y ∈ C, ∃ m₁ m₂ : ℤ,
      z ^ (k + 1) * (y - y₀) =
        (((m₁ : ℝ) * (n : ℝ) / (D : ℝ)) : ℂ) * z + (((m₂ : ℝ) * (n : ℝ) / (D : ℝ)) : ℂ) := by
    intro y₀ hy₀ y hy
    have hrel := hCeqv y₀ hy₀ y hy
    clear hy₀ hy
    induction hrel with
    | rel a b hab =>
      rcases hab with ⟨haV, hbV, hfk_eq | hfk1_eq⟩
      · obtain ⟨m, hm⟩ := hsame k le_rfl b (hV_mem b hbV).1 a (hV_mem a haV).1 hfk_eq.symm
        refine ⟨m, 0, ?_⟩
        simp only [Int.cast_zero, zero_mul, zero_div, Complex.ofReal_zero, add_zero]
        calc z ^ (k + 1) * (b - a) = (z ^ k * (b - a)) * z := by ring
          _ = (((m : ℝ) * (n : ℝ) / (D : ℝ)) : ℂ) * z := by rw [hm]
      · obtain ⟨m, hm⟩ := hsame (k + 1) (Nat.le_succ k) b (hV_mem b hbV).1 a (hV_mem a haV).1 hfk1_eq.symm
        refine ⟨0, m, ?_⟩
        simp only [Int.cast_zero, zero_mul, zero_div, Complex.ofReal_zero, zero_mul, zero_add]
        exact hm
    | refl a =>
      refine ⟨0, 0, by simp⟩
    | symm a b _ ih =>
      obtain ⟨m₁, m₂, h⟩ := ih
      refine ⟨-m₁, -m₂, ?_⟩
      have : z ^ (k + 1) * (a - b) = -(z ^ (k + 1) * (b - a)) := by ring
      rw [this, h]
      push_cast
      ring
    | trans a b c _ _ ih1 ih2 =>
      obtain ⟨m₁, m₂, h1⟩ := ih1
      obtain ⟨m₃, m₄, h2⟩ := ih2
      refine ⟨m₁ + m₃, m₂ + m₄, ?_⟩
      have : z ^ (k + 1) * (c - a) = z ^ (k + 1) * (c - b) + z ^ (k + 1) * (b - a) := by ring
      rw [this, h2, h1]
      push_cast
      ring
  exact ⟨C, fun y hy => hV_mem y (hCV hy), hCne, hC_lb, hlat⟩

private lemma two_re_rational {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n)
    (hc : Covers n z) (him : z.im ≠ 0)
    (hdisj : ∀ a ∈ integers n z, ∀ b ∈ integers n z, a ≠ b →
      volume (((fun t => a + t) '' tile n z) ∩ ((fun t => b + t) '' tile n z)) = 0)
    (hsep : ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ integers n z, ∀ b ∈ integers n z, a ≠ b → δ ≤ ‖a - b‖)
    (hzero : (0 : ℂ) ∈ interior (tile n z))
    (hper : (fun x => (n : ℂ) + x) '' U0 n z = U0 n z)
    (hloc : ∃ r : ℝ, 0 < r ∧ ∀ k : ℕ, 1 ≤ k → ∀ y ∈ integers n z, ∀ x : ℂ,
      |x.im| + (n : ℝ) < r * ‖z‖ ^ k → (x ∈ U0 n z ↔ z ^ k * y + x ∈ U0 n z))
    (hdiv : ∀ M : ℝ, 0 < M → ∃ K : ℕ, ∀ k ≥ K, ∀ y₁ ∈ integers n z, ∀ y₂ ∈ integers n z,
      (z ^ k * y₁).im ≠ (z ^ k * y₂).im → M < |(z ^ k * (y₁ - y₂)).im|) :
    ∃ q : ℚ, (q : ℝ) = 2 * z.re := by
  obtain ⟨k, D, R, c₀, hk1, hD, hR, hc₀, hsep_im, hsame, hcomp⟩ :=
    large_component_in_lattice hn hz hc him hdisj hsep hzero hper hloc hdiv
  let C3 : ℝ := 2 * ‖z‖ ^ (k + 2) + 2
  let L : ℝ := max (max (4 * R) 1) ((C3 + 1) / c₀)
  have hL_ge : max (4 * R) 1 ≤ L := le_max_left _ _
  have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hL_ge
  have hL_big : (C3 + 1) / c₀ ≤ L := le_max_right _ _
  obtain ⟨C, hCmem, hCne, hCcard, hClat⟩ := hcomp L hL_ge
  let fk2 : ℂ → ℝ := fun y => (z ^ (k + 2) * y).im
  have hfk2_card : ((C.image fk2).card : ℝ) ≤ C3 * L := by
    have h1 := card_separated_finset_le (C.image fk2) (‖z‖ ^ (k + 2) * L) (by positivity)
      (fun x hx => by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        calc |(z ^ (k + 2) * y).im| ≤ ‖z ^ (k + 2) * y‖ := Complex.abs_im_le_norm _
          _ = ‖z‖ ^ (k + 2) * ‖y‖ := by rw [norm_mul, norm_pow]
          _ ≤ ‖z‖ ^ (k + 2) * L := mul_le_mul_of_nonneg_left (hCmem y hy).2.le (by positivity))
      (fun x hx w hw hxw => by
        obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hw
        have hsub : fk2 y₁ - fk2 y₂ = (z ^ (k + 2) * (y₁ - y₂)).im := by
          simp only [fk2, mul_sub, Complex.sub_im]
        rw [hsub]
        exact hsep_im (k + 2) (by omega) y₁ (hCmem y₁ hy₁).1 y₂ (hCmem y₂ hy₂).1 hxw)
    have : 2 * (‖z‖ ^ (k + 2) * L) + 2 ≤ C3 * L := by dsimp [C3]; nlinarith
    exact h1.trans this
  have hlt_card : (C.image fk2).card < C.card := by
    have hlt_r : ((C.image fk2).card : ℝ) < (C.card : ℝ) := by
      have h1 : (C3 + 1) * L ≤ c₀ * L ^ 2 := by
        have h2 := (div_le_iff₀ hc₀).mp hL_big
        nlinarith
      linarith
    exact_mod_cast hlt_r
  obtain ⟨y₁, hy₁, y₂, hy₂, hne12, hfk2_eq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt_card (fun y hy => Finset.mem_image_of_mem fk2 hy)
  obtain ⟨m₁, m₂, hlat⟩ := hClat y₂ hy₂ y₁ hy₁
  obtain ⟨m₃, hm₃⟩ := hsame (k + 2) (by omega) y₁ (hCmem y₁ hy₁).1 y₂ (hCmem y₂ hy₂).1 hfk2_eq
  -- Multiply hlat by z and equate to hm₃
  have hquad : (((m₁ : ℝ) * (n : ℝ) / (D : ℝ)) : ℂ) * z ^ 2 +
      (((m₂ : ℝ) * (n : ℝ) / (D : ℝ)) : ℂ) * z = (((m₃ : ℝ) * (n : ℝ) / (D : ℝ)) : ℂ) := by
    have h1 : z ^ (k + 2) * (y₁ - y₂) = z * (z ^ (k + 1) * (y₁ - y₂)) := by ring
    rw [hm₃, hlat] at h1
    linear_combination -h1
  have hm₃_ne : m₃ ≠ 0 := by
    intro h0
    rw [h0] at hm₃
    simp only [Int.cast_zero, zero_mul, zero_div, Complex.ofReal_zero] at hm₃
    have := (mul_eq_zero.mp hm₃).resolve_left (pow_ne_zero (k + 2) (z_ne_zero hn hz))
    exact hne12 (sub_eq_zero.mp this)
  have hm₁_ne : m₁ ≠ 0 := by
    intro h0
    rw [h0] at hquad
    simp only [Int.cast_zero, zero_mul, zero_div, Complex.ofReal_zero, zero_add] at hquad
    have hq_real : ∀ m : ℤ,
        ((((m : ℝ) * (n : ℝ) / (D : ℝ)) : ℂ)) = Complex.ofReal ((m : ℝ) * (n : ℝ) / (D : ℝ)) := by
      intro m; push_cast; rfl
    rw [hq_real m₂, hq_real m₃] at hquad
    have him_q := congrArg Complex.im hquad
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at him_q
    have hm₂_0 : (m₂ : ℝ) * (n : ℝ) / (D : ℝ) = 0 := (mul_eq_zero.mp him_q).resolve_right him
    rw [hm₂_0, Complex.ofReal_zero, zero_mul] at hquad
    have hre_q := congrArg Complex.re hquad
    simp only [Complex.zero_re, Complex.ofReal_re] at hre_q
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hD_ne : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
    have : (m₃ : ℝ) = 0 := by
      have h1 : (m₃ : ℝ) * (n : ℝ) = 0 := (div_eq_zero_iff.mp hre_q.symm).resolve_right hD_ne
      exact (mul_eq_zero.mp h1).resolve_right hn_ne
    exact hm₃_ne (by exact_mod_cast this)
  -- Take imaginary part of hquad: (m₁ * n / D) * (2 * z.re * z.im) + (m₂ * n / D) * z.im = 0
  have hq_real : ∀ m : ℤ,
      ((((m : ℝ) * (n : ℝ) / (D : ℝ)) : ℂ)) = Complex.ofReal ((m : ℝ) * (n : ℝ) / (D : ℝ)) := by
    intro m; push_cast; rfl
  rw [hq_real m₁, hq_real m₂, hq_real m₃] at hquad
  have him_quad := congrArg Complex.im hquad
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero, sq] at him_quad
  have hfactor : ((m₁ : ℝ) * (2 * z.re) + (m₂ : ℝ)) * ((n : ℝ) / (D : ℝ) * z.im) = 0 := by
    linear_combination him_quad
  have hnz_fac : (n : ℝ) / (D : ℝ) * z.im ≠ 0 :=
    mul_ne_zero (div_ne_zero (by exact_mod_cast (by omega : n ≠ 0)) (by exact_mod_cast hD.ne')) him
  have hlin : (m₁ : ℝ) * (2 * z.re) + (m₂ : ℝ) = 0 := (mul_eq_zero.mp hfactor).resolve_right hnz_fac
  refine ⟨-(m₂ : ℚ) / (m₁ : ℚ), ?_⟩
  push_cast
  have hm₁_r : (m₁ : ℝ) ≠ 0 := by exact_mod_cast hm₁_ne
  field_simp [hm₁_r]
  linarith

/- Section 5: Denominator Exclusion (2 * z.re ∈ ℤ) + Kátai-Szabó CNS -> Non-Real Period -/

private lemma words_of_mem_ball {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n)
    (hdisj : ∀ a ∈ integers n z, ∀ b ∈ integers n z, a ≠ b →
      volume (((fun t => a + t) '' tile n z) ∩ ((fun t => b + t) '' tile n z)) = 0)
    (hzero : (0 : ℂ) ∈ interior (tile n z)) :
    ∃ r : ℝ, 0 < r ∧ ∀ m : ℕ, ∀ y ∈ integers n z, ‖y‖ < r * ‖z‖ ^ m → y ∈ words n z m := by
  obtain ⟨r, hr, hball_tile⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hzero)
  have hzne : z ≠ 0 := z_ne_zero hn hz
  refine ⟨r, hr, fun m y hy hy_norm => ?_⟩
  by_contra hnot
  let ε : ℝ := min r (r * ‖z‖ ^ m - ‖y‖)
  have hε : 0 < ε := lt_min hr (sub_pos.mpr hy_norm)
  have hsub1 : Metric.ball y ε ⊆ (fun t => y + t) '' tile n z := by
    intro u hu
    refine ⟨u - y, hball_tile ?_, by ring⟩
    rw [Metric.mem_ball, dist_zero_right]
    have h1 : ‖u - y‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hu
    exact lt_of_lt_of_le h1 (min_le_left _ _)
  have hsub2 : Metric.ball y ε ⊆ ⋃ w ∈ words n z m, (fun t => w + t) '' tile n z := by
    intro u hu
    rw [← tile_mul_z_pow_eq hn hz m]
    have hzm_ne : z ^ m ≠ 0 := pow_ne_zero m hzne
    refine ⟨(z ^ m)⁻¹ * u, hball_tile ?_, by field_simp [hzm_ne]⟩
    rw [Metric.mem_ball, dist_zero_right, norm_mul, norm_inv, norm_pow]
    have hu_e : ‖u - y‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hu
    have hu_y : ‖u - y‖ < r * ‖z‖ ^ m - ‖y‖ := lt_of_lt_of_le hu_e (min_le_right _ _)
    have hu_norm : ‖u‖ < r * ‖z‖ ^ m := by
      have : ‖u‖ ≤ ‖y‖ + ‖u - y‖ := by simpa [add_sub_cancel] using norm_add_le y (u - y)
      linarith
    have hpos : 0 < ‖z‖ ^ m := pow_pos (norm_pos_iff.mpr hzne) m
    calc (‖z‖ ^ m)⁻¹ * ‖u‖ < (‖z‖ ^ m)⁻¹ * (r * ‖z‖ ^ m) :=
          mul_lt_mul_of_pos_left hu_norm (inv_pos.mpr hpos)
      _ = r := by field_simp [hpos.ne']
  have hsub : Metric.ball y ε ⊆
      ⋃ w ∈ words n z m, ((fun t => y + t) '' tile n z) ∩ ((fun t => w + t) '' tile n z) := by
    intro u hu
    obtain ⟨w, hw, huw⟩ := mem_iUnion₂.mp (hsub2 hu)
    exact mem_iUnion₂.mpr ⟨w, hw, hsub1 hu, huw⟩
  have hnull : volume (⋃ w ∈ words n z m,
      ((fun t => y + t) '' tile n z) ∩ ((fun t => w + t) '' tile n z)) = 0 := by
    refine (measure_biUnion_null_iff (words_finite n z m).countable).mpr fun w hw => ?_
    have hne : y ≠ w := fun h => hnot (h ▸ hw)
    exact hdisj y hy w (mem_iUnion.mpr ⟨m, hw⟩) hne
  have hpos : 0 < volume (Metric.ball y ε) :=
    Metric.isOpen_ball.measure_pos volume ⟨y, Metric.mem_ball_self hε⟩
  have hle : volume (Metric.ball y ε) ≤ _ := measure_mono hsub
  rw [hnull] at hle
  exact not_lt_of_ge hle hpos

private lemma words_digits {n : ℕ} {z : ℂ} :
    ∀ m : ℕ, ∀ y ∈ words n z m,
      ∃ d : Fin m → Fin n, y = ∑ j : Fin m, ((d j).val : ℂ) * z ^ j.val
  | 0, y, hy => by
    have hy0 : y = 0 := hy
    exact ⟨Fin.elim0, by simp [hy0]⟩
  | m + 1, y, ⟨w, hw, c, hc, hy⟩ => by
    subst hy
    obtain ⟨d', hd'⟩ := words_digits m w hw
    refine ⟨Fin.cons ⟨c, hc⟩ d', ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
    rw [hd', Finset.mul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

private lemma card_digits_mod_pow_le (n Q : ℕ) (hQ : 2 ≤ Q) :
    ∀ (s : ℕ) (u : ℤ), IsCoprime u (Q : ℤ) → ∀ (T : ℤ),
      (Finset.univ.filter (fun d : Fin s → Fin n =>
        (Q : ℤ) ^ s ∣ ((∑ r : Fin s, ((d r).val : ℤ) * (u * (Q : ℤ)) ^ r.val) - T))).card
        ≤ ((n + Q - 1) / Q) ^ s := by
  intro s
  induction s with
  | zero =>
    intro u hu T
    have hle : (Finset.univ.filter (fun d : Fin 0 → Fin n =>
        (Q : ℤ) ^ 0 ∣ ((∑ r : Fin 0, ((d r).val : ℤ) * (u * (Q : ℤ)) ^ r.val) - T))).card ≤
        (Finset.univ : Finset (Fin 0 → Fin n)).card := Finset.card_filter_le _ _
    exact le_trans hle (by simp)
  | succ s ih =>
    intro u hu T
    let F : Finset (Fin (s + 1) → Fin n) := Finset.univ.filter (fun d : Fin (s + 1) → Fin n =>
      (Q : ℤ) ^ (s + 1) ∣ ((∑ r : Fin (s + 1), ((d r).val : ℤ) * (u * (Q : ℤ)) ^ r.val) - T))
    -- Fiber over d 0 ∈ S0
    let S0 : Finset (Fin n) := Finset.univ.filter (fun c : Fin n => (Q : ℤ) ∣ ((c.val : ℤ) - T))
    have hS0_card : S0.card ≤ (n + Q - 1) / Q := by
      let g : Fin n → Fin ((n + Q - 1) / Q) := fun c =>
        ⟨c.val / Q, by
          have h1 : c.val < n := c.isLt
          have hQ0 : 0 < Q := by omega
          have h2 : c.val / Q * Q ≤ c.val := Nat.div_mul_le_self c.val Q
          have h3 : (n + Q - 1) / Q * Q + (n + Q - 1) % Q = n + Q - 1 := Nat.div_add_mod' _ _
          have h4 : (n + Q - 1) % Q < Q := Nat.mod_lt _ hQ0
          by_contra hge
          push Not at hge
          have h5 : (n + Q - 1) / Q * Q ≤ c.val / Q * Q := Nat.mul_le_mul_right Q hge
          omega⟩
      have hg_inj : Set.InjOn g (S0 : Set (Fin n)) := by
        intro c₁ hc₁ c₂ hc₂ hge
        have h1 : (Q : ℤ) ∣ ((c₁.val : ℤ) - T) := (Finset.mem_filter.mp hc₁).2
        have h2 : (Q : ℤ) ∣ ((c₂.val : ℤ) - T) := (Finset.mem_filter.mp hc₂).2
        have hdiff : (Q : ℤ) ∣ ((c₁.val : ℤ) - (c₂.val : ℤ)) := by
          have : (c₁.val : ℤ) - (c₂.val : ℤ) = ((c₁.val : ℤ) - T) - ((c₂.val : ℤ) - T) := by ring
          rw [this]; exact dvd_sub h1 h2
        have hdiv_eq : c₁.val / Q = c₂.val / Q := congrArg Fin.val hge
        have hmod_eq : c₁.val % Q = c₂.val % Q := by
          have hmod_z : (c₁.val : ℤ) % (Q : ℤ) = (c₂.val : ℤ) % (Q : ℤ) :=
            Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdiff)
          exact_mod_cast hmod_z
        have hdm1 : Q * (c₁.val / Q) + c₁.val % Q = c₁.val := Nat.div_add_mod c₁.val Q
        have hdm2 : Q * (c₂.val / Q) + c₂.val % Q = c₂.val := Nat.div_add_mod c₂.val Q
        exact Fin.ext (by rw [← hdm1, ← hdm2, hdiv_eq, hmod_eq])
      calc S0.card = (S0.image g).card := (Finset.card_image_of_injOn hg_inj).symm
        _ ≤ (Finset.univ : Finset (Fin ((n + Q - 1) / Q))).card := Finset.card_le_card (Finset.subset_univ _)
        _ = (n + Q - 1) / Q := by simp
    -- For each c ∈ S0, bound fiber {d ∈ F | d 0 = c} by ((n + Q - 1) / Q) ^ s
    have hfiber : ∀ c ∈ S0, (F.filter (fun d => d 0 = c)).card ≤ ((n + Q - 1) / Q) ^ s := by
      intro c hc
      obtain ⟨T1, hT1⟩ := (Finset.mem_filter.mp hc).2
      -- Get u_inv with u * u_inv ≡ 1 (mod Q ^ s)
      obtain ⟨u_inv, v_inv, huv⟩ := hu.pow_right (n := s)
      let T' : ℤ := -u_inv * T1
      let F' : Finset (Fin s → Fin n) := Finset.univ.filter (fun d' : Fin s → Fin n =>
        (Q : ℤ) ^ s ∣ ((∑ r : Fin s, ((d' r).val : ℤ) * (u * (Q : ℤ)) ^ r.val) - T'))
      have hmap : (F.filter (fun d => d 0 = c)).card ≤ F'.card := by
        let tail : (Fin (s + 1) → Fin n) → (Fin s → Fin n) := fun d r => d r.succ
        have hinj : Set.InjOn tail ((F.filter (fun d => d 0 = c)) : Set _) := by
          intro d₁ hd₁ d₂ hd₂ htail
          have hc1 : d₁ 0 = c := (Finset.mem_filter.mp hd₁).2
          have hc2 : d₂ 0 = c := (Finset.mem_filter.mp hd₂).2
          ext i
          refine Fin.cases ?_ (fun r => congrArg Fin.val (congrFun htail r)) i
          rw [hc1, hc2]
        have hsub : (F.filter (fun d => d 0 = c)).image tail ⊆ F' := by
          intro d' hd'
          obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hd'
          have hdF := (Finset.mem_filter.mp hd).1
          have hd0 : d 0 = c := (Finset.mem_filter.mp hd).2
          have hdvd : (Q : ℤ) ^ (s + 1) ∣
              ((∑ r : Fin (s + 1), ((d r).val : ℤ) * (u * (Q : ℤ)) ^ r.val) - T) :=
            (Finset.mem_filter.mp hdF).2
          rw [Fin.sum_univ_succ] at hdvd
          simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, hd0] at hdvd
          have hsum_eq : (∑ r : Fin s, ((d r.succ).val : ℤ) * (u * (Q : ℤ)) ^ (r.val + 1)) =
              (Q : ℤ) * (u * ∑ r : Fin s, ((d r.succ).val : ℤ) * (u * (Q : ℤ)) ^ r.val) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            ring
          rw [hsum_eq] at hdvd
          have hrew : ((c.val : ℤ) + (Q : ℤ) * (u * ∑ r : Fin s, ((d r.succ).val : ℤ) *
              (u * (Q : ℤ)) ^ r.val)) - T =
              (Q : ℤ) * (T1 + u * ∑ r : Fin s, ((d r.succ).val : ℤ) * (u * (Q : ℤ)) ^ r.val) := by
            linear_combination hT1
          rw [hrew, pow_succ'] at hdvd
          have hQne : (Q : ℤ) ≠ 0 := by omega
          have hdvd_s : (Q : ℤ) ^ s ∣
              (T1 + u * ∑ r : Fin s, ((d r.succ).val : ℤ) * (u * (Q : ℤ)) ^ r.val) :=
            (mul_dvd_mul_iff_left hQne).mp hdvd
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          -- Multiply by u_inv and use u_inv * u + v_inv * Q ^ s = 1
          have hmul : (Q : ℤ) ^ s ∣
              u_inv * (T1 + u * ∑ r : Fin s, ((d r.succ).val : ℤ) * (u * (Q : ℤ)) ^ r.val) :=
            dvd_mul_of_dvd_right hdvd_s u_inv
          have hdiff : ((∑ r : Fin s, ((d r.succ).val : ℤ) * (u * (Q : ℤ)) ^ r.val) - T') =
              u_inv * (T1 + u * ∑ r : Fin s, ((d r.succ).val : ℤ) * (u * (Q : ℤ)) ^ r.val) +
              (Q : ℤ) ^ s * (v_inv * ∑ r : Fin s, ((d r.succ).val : ℤ) * (u * (Q : ℤ)) ^ r.val) := by
            dsimp [T']
            linear_combination (∑ r : Fin s, ((d r.succ).val : ℤ) * (u * (Q : ℤ)) ^ r.val) * huv.symm
          rw [hdiff]
          exact dvd_add hmul (dvd_mul_right _ _)
        calc (F.filter (fun d => d 0 = c)).card
            = ((F.filter (fun d => d 0 = c)).image tail).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ F'.card := Finset.card_le_card hsub
      exact hmap.trans (ih u hu T')
    -- Sum fiber sizes over c ∈ S0
    have hF_sub : F ⊆ S0.biUnion (fun c => F.filter (fun d => d 0 = c)) := by
      intro d hd
      refine Finset.mem_biUnion.mpr ⟨d 0, ?_, Finset.mem_filter.mpr ⟨hd, rfl⟩⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hdvd := (Finset.mem_filter.mp hd).2
      have hdvd1 : (Q : ℤ) ∣ ((∑ r : Fin (s + 1), ((d r).val : ℤ) * (u * (Q : ℤ)) ^ r.val) - T) :=
        dvd_trans (dvd_pow_self (Q : ℤ) (Nat.succ_ne_zero s)) hdvd
      rw [Fin.sum_univ_succ] at hdvd1
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ] at hdvd1
      have hrest : (Q : ℤ) ∣ ∑ r : Fin s, ((d r.succ).val : ℤ) * (u * (Q : ℤ)) ^ (r.val + 1) := by
        refine Finset.dvd_sum fun r _ => ?_
        rw [pow_succ]
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) _
      have heq : ((d 0).val : ℤ) - T =
          (((d 0).val : ℤ) + ∑ r : Fin s, ((d r.succ).val : ℤ) * (u * (Q : ℤ)) ^ (r.val + 1) - T) -
          ∑ r : Fin s, ((d r.succ).val : ℤ) * (u * (Q : ℤ)) ^ (r.val + 1) := by ring
      rw [heq]
      exact dvd_sub hdvd1 hrest
    calc F.card ≤ (S0.biUnion (fun c => F.filter (fun d => d 0 = c))).card := Finset.card_le_card hF_sub
      _ ≤ ∑ c ∈ S0, (F.filter (fun d => d 0 = c)).card := Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ S0, ((n + Q - 1) / Q) ^ s := Finset.sum_le_sum hfiber
      _ = S0.card * ((n + Q - 1) / Q) ^ s := by simp
      _ ≤ ((n + Q - 1) / Q) * ((n + Q - 1) / Q) ^ s := Nat.mul_le_mul_right _ hS0_card
      _ = ((n + Q - 1) / Q) ^ (s + 1) := by rw [pow_succ']

private def evalRev (K : ℕ) (P : Polynomial ℤ) (x : ℤ) : ℤ :=
  ∑ j ∈ Finset.range (K + 1), P.coeff j * x ^ (K - j)

private lemma evalRev_mul_quad (m : ℕ) (hm : 3 ≤ m) (a : ℤ) (b n : ℕ) (H : Polynomial ℤ)
    (hH : H.natDegree ≤ m - 3) (x : ℤ) :
    evalRev (m - 1) ((Polynomial.C (b : ℤ) * Polynomial.X ^ 2 -
        Polynomial.C a * Polynomial.X + Polynomial.C ((b * n : ℕ) : ℤ)) * H) x =
      ((b : ℤ) - a * x + ((b * n : ℕ) : ℤ) * x ^ 2) * evalRev (m - 3) H x := by
  have hH_coeff : ∀ j, m - 2 ≤ j → H.coeff j = 0 := fun j hj =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  -- Expand linearity of evalRev across the 3 summands
  have hterm2 : evalRev (m - 1) (Polynomial.C (b : ℤ) * Polynomial.X ^ 2 * H) x =
      (b : ℤ) * evalRev (m - 3) H x := by
    unfold evalRev
    rw [Finset.mul_sum]
    have hm1 : m - 1 + 1 = 2 + (m - 3 + 1) := by omega
    rw [hm1, Finset.sum_range_add]
    have hlow : ∑ j ∈ Finset.range 2,
        (Polynomial.C (b : ℤ) * Polynomial.X ^ 2 * H).coeff j * x ^ (m - 1 - j) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj2 : j < 2 := Finset.mem_range.mp hj
      have hc0 : (Polynomial.C (b : ℤ) * Polynomial.X ^ 2 * H).coeff j = 0 := by
        rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
        simp [not_le.mpr hj2]
      rw [hc0, zero_mul]
    rw [hlow, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, Polynomial.coeff_C_mul, add_comm 2 j, Polynomial.coeff_X_pow_mul]
    have hsub : m - 1 - (j + 2) = m - 3 - j := by omega
    rw [hsub]
    ring
  have hterm1 : evalRev (m - 1) (Polynomial.C a * Polynomial.X * H) x =
      a * x * evalRev (m - 3) H x := by
    unfold evalRev
    rw [Finset.mul_sum]
    have hm1 : m - 1 + 1 = 1 + (m - 2 + 1) := by omega
    rw [hm1, Finset.sum_range_add]
    have hlow : ∑ j ∈ Finset.range 1,
        (Polynomial.C a * Polynomial.X * H).coeff j * x ^ (m - 1 - j) = 0 := by
      simp [mul_assoc]
    rw [hlow, zero_add]
    have hm2 : m - 2 + 1 = (m - 3 + 1) + 1 := by omega
    rw [hm2, Finset.sum_range_succ]
    have htop : (Polynomial.C a * Polynomial.X * H).coeff (1 + (m - 3 + 1)) *
        x ^ (m - 1 - (1 + (m - 3 + 1))) = 0 := by
      rw [mul_assoc, Polynomial.coeff_C_mul, add_comm 1 _, Polynomial.coeff_X_mul, hH_coeff _ (by omega)]
      simp
    rw [htop, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjlt : j ≤ m - 3 := by have := Finset.mem_range.mp hj; omega
    rw [mul_assoc, Polynomial.coeff_C_mul, add_comm 1 j, Polynomial.coeff_X_mul]
    have hsub : m - 1 - (j + 1) = (m - 3 - j) + 1 := by omega
    rw [hsub, pow_succ]
    ring
  have hterm0 : evalRev (m - 1) (Polynomial.C ((b * n : ℕ) : ℤ) * H) x =
      ((b * n : ℕ) : ℤ) * x ^ 2 * evalRev (m - 3) H x := by
    unfold evalRev
    rw [Finset.mul_sum]
    have hm1 : m - 1 + 1 = (m - 3 + 1) + 2 := by omega
    rw [hm1, Finset.sum_range_add]
    have hhi : ∑ j ∈ Finset.range 2,
        (Polynomial.C ((b * n : ℕ) : ℤ) * H).coeff (m - 3 + 1 + j) *
          x ^ (m - 1 - (m - 3 + 1 + j)) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Polynomial.coeff_C_mul, hH_coeff _ (by omega)]
      simp
    rw [hhi, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjlt : j ≤ m - 3 := by have := Finset.mem_range.mp hj; omega
    rw [Polynomial.coeff_C_mul]
    have hsub : m - 1 - j = (m - 3 - j) + 2 := by omega
    rw [hsub, pow_add]
    ring
  have hlin : evalRev (m - 1) ((Polynomial.C (b : ℤ) * Polynomial.X ^ 2 -
      Polynomial.C a * Polynomial.X + Polynomial.C ((b * n : ℕ) : ℤ)) * H) x =
      evalRev (m - 1) (Polynomial.C (b : ℤ) * Polynomial.X ^ 2 * H) x -
      evalRev (m - 1) (Polynomial.C a * Polynomial.X * H) x +
      evalRev (m - 1) (Polynomial.C ((b * n : ℕ) : ℤ) * H) x := by
    unfold evalRev
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hpoly : (Polynomial.C (b : ℤ) * Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X +
        Polynomial.C ((b * n : ℕ) : ℤ)) * H =
        Polynomial.C (b : ℤ) * Polynomial.X ^ 2 * H - Polynomial.C a * Polynomial.X * H +
        Polynomial.C ((b * n : ℕ) : ℤ) * H := by ring
    rw [hpoly, Polynomial.coeff_add, Polynomial.coeff_sub]
    ring
  rw [hlin, hterm2, hterm1, hterm0]
  ring

private lemma denom_eq_one {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n)
    (hc : Covers n z) (him : z.im ≠ 0)
    (hdisj : ∀ a ∈ integers n z, ∀ b ∈ integers n z, a ≠ b →
      volume (((fun t => a + t) '' tile n z) ∩ ((fun t => b + t) '' tile n z)) = 0)
    (hsep : ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ integers n z, ∀ b ∈ integers n z, a ≠ b → δ ≤ ‖a - b‖)
    (hzero : (0 : ℂ) ∈ interior (tile n z))
    (hper : (fun x => (n : ℂ) + x) '' U0 n z = U0 n z)
    (hloc : ∃ r : ℝ, 0 < r ∧ ∀ k : ℕ, 1 ≤ k → ∀ y ∈ integers n z, ∀ x : ℂ,
      |x.im| + (n : ℝ) < r * ‖z‖ ^ k → (x ∈ U0 n z ↔ z ^ k * y + x ∈ U0 n z))
    (hdiv : ∀ M : ℝ, 0 < M → ∃ K : ℕ, ∀ k ≥ K, ∀ y₁ ∈ integers n z, ∀ y₂ ∈ integers n z,
      (z ^ k * y₁).im ≠ (z ^ k * y₂).im → M < |(z ^ k * (y₁ - y₂)).im|)
    (q : ℚ) (hq : (q : ℝ) = 2 * z.re) :
    ∃ a : ℤ, z ^ 2 = (a : ℂ) * z - (n : ℂ) := by
  let a : ℤ := q.num
  let b : ℕ := q.den
  have hb_pos : 0 < b := q.pos
  have hcop : Nat.Coprime a.natAbs b := q.reduced
  -- Basic quadratic equation: b * z ^ 2 = a * z - b * n
  have hz_quad : (b : ℂ) * z ^ 2 = (a : ℂ) * z - ((b * n : ℕ) : ℂ) := by
    have hq_eq : (a : ℝ) / (b : ℝ) = 2 * z.re := by
      rw [← hq, Rat.cast_def]
    have hab_r : (a : ℝ) = 2 * z.re * (b : ℝ) := by
      have hb_r : (b : ℝ) ≠ 0 := by exact_mod_cast hb_pos.ne'
      exact (div_eq_iff hb_r).mp hq_eq
    have hnormSq : z.re ^ 2 + z.im ^ 2 = (n : ℝ) := by
      have h1 : Complex.normSq z = ‖z‖ ^ 2 := Complex.normSq_eq_norm_sq z
      rw [hz] at h1
      simpa [Complex.normSq_apply, sq] using h1
    apply Complex.ext
    · simp only [sq, Complex.mul_re, Complex.sub_re, Complex.natCast_re, Complex.natCast_im,
        Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero, Nat.cast_mul]
      linear_combination -z.re * hab_r - (b : ℝ) * hnormSq
    · simp only [sq, Complex.mul_im, Complex.sub_im, Complex.natCast_re, Complex.natCast_im,
        Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero, Nat.cast_mul]
      linear_combination -z.im * hab_r
  by_cases hb1 : b = 1
  · refine ⟨a, ?_⟩
    rw [hb1] at hz_quad
    simpa using hz_quad
  · exfalso
    have hb2 : 2 ≤ b := by omega
    let p : ℕ := b.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpb : p ∣ b := Nat.minFac_dvd b
    have hpa : ¬ ((p : ℤ) ∣ a) := by
      intro hdvd
      have hdvd_nat : p ∣ a.natAbs := Int.natCast_dvd.mp hdvd
      have h1 : p ∣ Nat.gcd a.natAbs b := Nat.dvd_gcd hdvd_nat hpb
      rw [hcop.gcd_eq_one] at h1
      exact hp.not_dvd_one h1
    have : Fact p.Prime := ⟨hp⟩
    let e : ℕ := padicValNat p b
    have he_pos : 1 ≤ e := one_le_padicValNat_of_dvd hb_pos.ne' hpb
    let Q : ℕ := p ^ e
    have hQ2 : 2 ≤ Q := by
      calc 2 ≤ p := hp.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he_pos
    have hQb : Q ∣ b := pow_padicValNat_dvd
    let b' : ℕ := b / Q
    have hb_eq : b = Q * b' := (Nat.mul_div_cancel' hQb).symm
    have hpb' : ¬ (p ∣ b') := by
      intro hdiv
      have hQ1 : p ^ (e + 1) ∣ b := by
        rw [hb_eq, pow_succ]
        exact Nat.mul_dvd_mul_left Q hdiv
      have hle : e + 1 ≤ e := (padicValNat_dvd_iff_le hb_pos.ne').mp hQ1
      omega
    have hcop_aQ : IsCoprime a (Q : ℤ) := by
      have h1 : Nat.Coprime a.natAbs p := (hp.coprime_iff_not_dvd.mpr fun hd =>
        hpa (Int.natCast_dvd.mpr hd)).symm
      have h2 : Nat.Coprime a.natAbs Q := h1.pow_right e
      exact Int.isCoprime_iff_nat_coprime.mpr (by simpa using h2)
    have hcop_b'Q : IsCoprime (b' : ℤ) (Q : ℤ) := by
      have h1 : Nat.Coprime b' p := (hp.coprime_iff_not_dvd.mpr hpb').symm
      have h2 : Nat.Coprime b' Q := h1.pow_right e
      exact Int.isCoprime_iff_nat_coprime.mpr (by simpa using h2)
    -- Get large component data and words_of_mem_ball radius
    obtain ⟨k, D, R, c₀, hk1, hD, hR, hc₀, _, _, hcomp⟩ :=
      large_component_in_lattice hn hz hc him hdisj hsep hzero hper hloc hdiv
    obtain ⟨r_w, hr_w, hwords_ball⟩ := words_of_mem_ball hn hz hdisj hzero
    -- Fixed integer N₀ clearing denominators of y - y₀ for y, y₀ ∈ C
    let N₀ : ℕ := n ^ (k + 1) * D * b ^ (k + 1)
    have hN₀_pos : 0 < N₀ := by positivity
    let v : ℕ := padicValNat p N₀
    have hv_dvd : p ^ v ∣ N₀ := pow_padicValNat_dvd
    let N' : ℕ := N₀ / p ^ v
    have hN₀_eq : N₀ = p ^ v * N' := (Nat.mul_div_cancel' hv_dvd).symm
    have hpN' : ¬ (p ∣ N') := by
      intro hdiv
      have h1 : p ^ (v + 1) ∣ N₀ := by rw [hN₀_eq, pow_succ]; exact Nat.mul_dvd_mul_left _ hdiv
      have h2 : v + 1 ≤ v := (padicValNat_dvd_iff_le hN₀_pos.ne').mp h1
      omega
    have hcop_N'Q : IsCoprime (N' : ℤ) (Q : ℤ) := by
      have h1 : Nat.Coprime N' p := (hp.coprime_iff_not_dvd.mpr hpN').symm
      exact Int.isCoprime_iff_nat_coprime.mpr (by simpa using h1.pow_right e)
    -- Prove: (b * starRingEnd ℂ z) ^ j * (A * z + B) is a ℤ-linear combination of z and 1
    have hbzbar : (b : ℂ) * starRingEnd ℂ z = (a : ℂ) - (b : ℂ) * z := by
      have h1 : z + starRingEnd ℂ z = (2 * z.re : ℝ) := by
        apply Complex.ext <;> simp [two_mul]
      have hq_eq : (a : ℝ) = 2 * z.re * (b : ℝ) := by
        have hb_r : (b : ℝ) ≠ 0 := by exact_mod_cast hb_pos.ne'
        have : (a : ℝ) / (b : ℝ) = 2 * z.re := by rw [← hq, Rat.cast_def]
        exact (div_eq_iff hb_r).mp this
      have h2 : (a : ℂ) = ((2 * z.re : ℝ) : ℂ) * (b : ℂ) := by exact_mod_cast hq_eq
      rw [← h1] at h2
      linear_combination -h2
    have hmul_bzbar : ∀ (j : ℕ) (A B : ℤ), ∃ A' B' : ℤ,
        ((b : ℂ) * starRingEnd ℂ z) ^ j * ((A : ℂ) * z + (B : ℂ)) = (A' : ℂ) * z + (B' : ℂ) := by
      intro j
      induction j with
      | zero => intro A B; exact ⟨A, B, by simp⟩
      | succ j ih =>
        intro A B
        obtain ⟨A₁, B₁, h1⟩ := ih A B
        refine ⟨-(b : ℤ) * B₁, a * B₁ + ((b * n : ℕ) : ℤ) * A₁, ?_⟩
        rw [pow_succ', mul_assoc, h1, hbzbar]
        have hz_quad' : (b : ℂ) * z ^ 2 = (a : ℂ) * z - (b : ℂ) * (n : ℂ) := by
          simpa [Nat.cast_mul] using hz_quad
        push_cast
        linear_combination -(A₁ : ℂ) * hz_quad'
    have hclear : ∀ y₀ y : ℂ, (∃ m₁ m₂ : ℤ,
        z ^ (k + 1) * (y - y₀) =
          (((m₁ : ℝ) * (n : ℝ) / (D : ℝ)) : ℂ) * z + (((m₂ : ℝ) * (n : ℝ) / (D : ℝ)) : ℂ)) →
        ∃ A B : ℤ, (N₀ : ℂ) * (y - y₀) = (A : ℂ) * z + (B : ℂ) := by
      rintro y₀ y ⟨m₁, m₂, hlat⟩
      have hzzbar : z * starRingEnd ℂ z = (n : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp
      have hpow_n : ((b : ℂ) * starRingEnd ℂ z) ^ (k + 1) * z ^ (k + 1) =
          ((b ^ (k + 1) * n ^ (k + 1) : ℕ) : ℂ) := by
        calc ((b : ℂ) * starRingEnd ℂ z) ^ (k + 1) * z ^ (k + 1)
            = (b : ℂ) ^ (k + 1) * (z * starRingEnd ℂ z) ^ (k + 1) := by ring
          _ = (b : ℂ) ^ (k + 1) * (n : ℂ) ^ (k + 1) := by rw [hzzbar]
          _ = ((b ^ (k + 1) * n ^ (k + 1) : ℕ) : ℂ) := by push_cast; ring
      have hD_ne : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
      have hscale : (N₀ : ℂ) * (y - y₀) =
          ((b : ℂ) * starRingEnd ℂ z) ^ (k + 1) *
            (((m₁ * (n : ℤ) : ℤ) : ℂ) * z + ((m₂ * (n : ℤ) : ℤ) : ℂ)) := by
        have hD_lat : (D : ℂ) * (z ^ (k + 1) * (y - y₀)) =
            ((m₁ * (n : ℤ) : ℤ) : ℂ) * z + ((m₂ * (n : ℤ) : ℤ) : ℂ) := by
          rw [hlat]
          push_cast
          field_simp [hD_ne]
        calc (N₀ : ℂ) * (y - y₀)
            = ((b ^ (k + 1) * n ^ (k + 1) : ℕ) : ℂ) * ((D : ℂ) * (y - y₀)) := by
                dsimp [N₀]; push_cast; ring
          _ = (((b : ℂ) * starRingEnd ℂ z) ^ (k + 1) * z ^ (k + 1)) * ((D : ℂ) * (y - y₀)) := by
                rw [hpow_n]
          _ = ((b : ℂ) * starRingEnd ℂ z) ^ (k + 1) * ((D : ℂ) * (z ^ (k + 1) * (y - y₀))) := by
                ring
          _ = ((b : ℂ) * starRingEnd ℂ z) ^ (k + 1) *
                (((m₁ * (n : ℤ) : ℤ) : ℂ) * z + ((m₂ * (n : ℤ) : ℤ) : ℂ)) := by rw [hD_lat]
      rw [hscale]
      exact hmul_bzbar (k + 1) (m₁ * n) (m₂ * n)
    -- Primitive quadratic polynomial g = b * X^2 - a * X + b * n
    let g : Polynomial ℤ :=
      Polynomial.C (b : ℤ) * Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X +
        Polynomial.C ((b * n : ℕ) : ℤ)
    have hg_coeff2 : g.coeff 2 = (b : ℤ) := by
      dsimp only [g]
      rw [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow,
        Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
      simp
    have hg_coeff1 : g.coeff 1 = -a := by
      dsimp only [g]
      rw [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow,
        Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
      simp
    have hg_deg : g.natDegree = 2 := by
      have hle : g.natDegree ≤ 2 := by
        refine le_trans (Polynomial.natDegree_add_le _ _)
          (max_le ?_ (by rw [Polynomial.natDegree_C]; exact Nat.zero_le 2))
        refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
        · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
        · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
      have hge : 2 ≤ g.natDegree := Polynomial.le_natDegree_of_ne_zero (by rw [hg_coeff2]; omega)
      omega
    have hg_prim : g.IsPrimitive := by
      rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
      intro r hr
      obtain ⟨F, hF⟩ := hr
      have hrb : r ∣ (b : ℤ) := by
        rw [← hg_coeff2, hF, Polynomial.coeff_C_mul]; exact dvd_mul_right _ _
      have hra : r ∣ a := by
        have h1 : r ∣ -a := by
          rw [← hg_coeff1, hF, Polynomial.coeff_C_mul]; exact dvd_mul_right _ _
        exact dvd_neg.mp h1
      have hr_nat : r.natAbs ∣ Nat.gcd a.natAbs b :=
        Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr hra) (Int.natAbs_dvd_natAbs.mpr hrb)
      rw [hcop.gcd_eq_one] at hr_nat
      exact Int.isUnit_iff_natAbs_eq.mpr (Nat.dvd_one.mp hr_nat)
    have hg_dvd_of_aeval : ∀ P : Polynomial ℤ, Polynomial.aeval z P = 0 → g ∣ P := by
      intro P hPz
      rw [Polynomial.IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map ℚ hg_prim]
      let gQ : Polynomial ℚ := g.map (Int.castRingHom ℚ)
      let PQ : Polynomial ℚ := P.map (Int.castRingHom ℚ)
      change gQ ∣ PQ
      have hgQ_ne : gQ ≠ 0 := by
        intro h0
        have : gQ.coeff 2 = 0 := by rw [h0]; simp
        simp only [gQ, Polynomial.coeff_map, Int.coe_castRingHom] at this
        rw [hg_coeff2] at this
        have : b = 0 := by exact_mod_cast this
        omega
      have hgQ_deg : gQ.degree = 2 := by
        have hc2 : gQ.coeff 2 = (b : ℚ) := by
          simp only [gQ, Polynomial.coeff_map, Int.coe_castRingHom]
          rw [hg_coeff2]; simp
        have hnd : gQ.natDegree = 2 := by
          have hle : gQ.natDegree ≤ 2 :=
            Polynomial.natDegree_map_le.trans hg_deg.le
          have hge : 2 ≤ gQ.natDegree := Polynomial.le_natDegree_of_ne_zero (by
            rw [hc2]; exact_mod_cast hb_pos.ne')
          omega
        rw [Polynomial.degree_eq_natDegree hgQ_ne, hnd]
        rfl
      let Rq : Polynomial ℚ := PQ % gQ
      have hRq_deg : Rq.degree < 2 := by
        rw [← hgQ_deg]
        exact EuclideanDomain.mod_lt PQ hgQ_ne
      have hgQ_z : Polynomial.aeval z gQ = 0 := by
        simp [gQ, g, hz_quad]
      have hPQ_z : Polynomial.aeval z PQ = 0 := by
        simp only [PQ, Polynomial.aeval_def, Polynomial.eval₂_map]
        have hcomp : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = algebraMap ℤ ℂ := by
          ext; simp
        rw [hcomp]
        simpa [Polynomial.aeval_def] using hPz
      have hRq_z : Polynomial.aeval z Rq = 0 := by
        have hdiv := EuclideanDomain.div_add_mod PQ gQ
        have h := congrArg (Polynomial.aeval z) hdiv
        simp only [map_add, map_mul, hgQ_z, zero_mul, zero_add] at h
        exact h.trans hPQ_z
      have hRq_zero : Rq = 0 := by
        by_contra hne
        have hnd_lt : Rq.natDegree < 2 := by
          have := hRq_deg
          rw [Polynomial.degree_eq_natDegree hne] at this
          exact WithBot.coe_lt_coe.mp this
        have hRq_eq : Rq = Polynomial.C (Rq.coeff 1) * Polynomial.X + Polynomial.C (Rq.coeff 0) := by
          ext j
          rcases j with _ | _ | j
          · simp
          · simp
          · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Rq.natDegree < j + 2)]
        rw [hRq_eq] at hRq_z
        simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
          eq_ratCast] at hRq_z
        have him0 := congrArg Complex.im hRq_z
        simp only [Complex.add_im, Complex.mul_im, Complex.ratCast_re, Complex.ratCast_im,
          zero_mul, add_zero, Complex.zero_im] at him0
        have hc1 : Rq.coeff 1 = 0 := by
          have : (Rq.coeff 1 : ℝ) = 0 := (mul_eq_zero.mp him0).resolve_right him
          exact_mod_cast this
        rw [hc1] at hRq_z
        simp only [Rat.cast_zero, zero_mul, zero_add] at hRq_z
        have hc0 : Rq.coeff 0 = 0 := by exact_mod_cast hRq_z
        apply hne
        rw [hRq_eq, hc1, hc0]
        simp
      exact EuclideanDomain.mod_eq_zero.mp hRq_zero
    -- Choose m large enough so that n^(v+2) * ((n+Q-1)/Q)^(m-2-v) < c₀ * r_w^2 * n^m
    let ratio : ℝ := (((n + Q - 1) / Q : ℕ) : ℝ) / (n : ℝ)
    have hratio_lt : ratio < 1 := by
      have hlt_nat : (n + Q - 1) / Q < n := by
        have h1 : n + Q ≤ Q * n := by nlinarith
        exact Nat.div_lt_of_lt_mul (by omega)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      rw [div_lt_one hn_pos]
      exact_mod_cast hlt_nat
    have hratio_nonneg : 0 ≤ ratio := by positivity
    have htend_ratio : Tendsto (fun m : ℕ => ratio ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nonneg hratio_lt
    have htend_L : Tendsto (fun m : ℕ => r_w * ‖z‖ ^ m) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hr_w (tendsto_pow_atTop_atTop_of_one_lt (norm_z_gt_one hn hz))
    let target_r : ℝ := (c₀ * r_w ^ 2) / ((n : ℝ) ^ (2 * v + 4))
    have htarget_pos : 0 < target_r := by positivity
    obtain ⟨M1, hM1⟩ := Filter.eventually_atTop.mp (htend_ratio.eventually (gt_mem_nhds htarget_pos))
    obtain ⟨M2, hM2⟩ := Filter.eventually_atTop.mp (htend_L.eventually_ge_atTop (max (4 * R) 1))
    let m : ℕ := max (max M1 M2) (v + 4)
    have hm_M1 : M1 ≤ m := le_trans (le_max_left _ _) (le_max_left _ _)
    have hm_M2 : M2 ≤ m := le_trans (le_max_right _ _) (le_max_left _ _)
    have hm_v : v + 4 ≤ m := le_max_right _ _
    let L : ℝ := r_w * ‖z‖ ^ m
    have hL_ge : max (4 * R) 1 ≤ L := hM2 m hm_M2
    obtain ⟨C, hCmem, hCne, hCcard, hClat⟩ := hcomp L hL_ge
    obtain ⟨y₀, hy₀⟩ := hCne
    -- Every y ∈ C lies in words n z m
    have hC_words : ∀ y ∈ C, y ∈ words n z m := fun y hy =>
      hwords_ball m y (hCmem y hy).1 (hCmem y hy).2
    -- Build β ∈ ℤ solving b*n*β^2 - a*β + b ≡ 0 (mod Q^M) with β = Q * u, IsCoprime u Q
    let M : ℕ := m - 2
    obtain ⟨a_inv, a_cof, ha_inv⟩ := hcop_aQ.pow_right (n := M)
    -- Picard sequence β_seq s
    let β_seq : ℕ → ℤ := fun s =>
      Nat.rec 0 (fun _ prev => a_inv * ((b : ℤ) + ((b * n : ℕ) : ℤ) * prev ^ 2)) s
    have hβ_dvd_Q : ∀ s, (Q : ℤ) ∣ β_seq s := by
      intro s
      cases s with
      | zero => simp [β_seq]
      | succ s =>
        dsimp [β_seq]
        have h1 : (Q : ℤ) ∣ (b : ℤ) := by exact_mod_cast hQb
        have h2 : (Q : ℤ) ∣ ((b * n : ℕ) : ℤ) := by
          push_cast; exact dvd_mul_of_dvd_left h1 _
        exact dvd_mul_of_dvd_right (dvd_add h1 (dvd_mul_of_dvd_left h2 _)) _
    have hβ_cauchy : ∀ s, (Q : ℤ) ^ (s + 1) ∣ (β_seq (s + 1) - β_seq s) := by
      intro s
      induction s with
      | zero =>
        simpa [β_seq] using hβ_dvd_Q 1
      | succ s ih =>
        have hdiff : β_seq (s + 2) - β_seq (s + 1) =
            a_inv * ((b * n : ℕ) : ℤ) * (β_seq (s + 1) + β_seq s) * (β_seq (s + 1) - β_seq s) := by
          dsimp [β_seq]; ring
        rw [hdiff, pow_succ']
        have hQb_z : (Q : ℤ) ∣ ((b * n : ℕ) : ℤ) := by
          push_cast; exact dvd_mul_of_dvd_left (by exact_mod_cast hQb) _
        have hfac : (Q : ℤ) ∣ a_inv * ((b * n : ℕ) : ℤ) * (β_seq (s + 1) + β_seq s) :=
          dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hQb_z _) _
        exact mul_dvd_mul hfac ih
    have hβ_succ : ∀ s, β_seq (s + 1) = a_inv * ((b : ℤ) + ((b * n : ℕ) : ℤ) * (β_seq s) ^ 2) :=
      fun _ => rfl
    let β : ℤ := β_seq M
    have hβ_root : (Q : ℤ) ^ M ∣ ((b : ℤ) - a * β + ((b * n : ℕ) : ℤ) * β ^ 2) := by
      have h1 : (Q : ℤ) ^ M ∣ (β_seq (M + 1) - β_seq M) :=
        dvd_trans (pow_dvd_pow (Q : ℤ) (Nat.le_succ M)) (hβ_cauchy M)
      have h2 : (Q : ℤ) ^ M ∣ a * (β_seq (M + 1) - β_seq M) := dvd_mul_of_dvd_right h1 a
      have h3 : (b : ℤ) - a * β + ((b * n : ℕ) : ℤ) * β ^ 2 =
          a * (β_seq (M + 1) - β) + (Q : ℤ) ^ M * (a_cof * ((b : ℤ) + ((b * n : ℕ) : ℤ) * β ^ 2)) := by
        dsimp only [β]
        rw [hβ_succ M]
        linear_combination ((b : ℤ) + ((b * n : ℕ) : ℤ) * β_seq M ^ 2) * ha_inv.symm
      rw [h3]
      exact dvd_add h2 (dvd_mul_right _ _)
    let u : ℤ := a_inv * (b' : ℤ) * (1 + (n : ℤ) * (β_seq (M - 1)) ^ 2)
    have hβ_eq_Qu : β = (Q : ℤ) * u := by
      have hM1 : M = (M - 1) + 1 := by omega
      dsimp [β]
      conv_lhs => rw [hM1]
      dsimp [β_seq, u]
      rw [hb_eq]
      push_cast
      ring
    have hu_cop : IsCoprime u (Q : ℤ) := by
      have ha_inv_cop : IsCoprime a_inv (Q : ℤ) := by
        refine ⟨a, a_cof * (Q : ℤ) ^ (M - 1), ?_⟩
        have hM1 : M = (M - 1) + 1 := by omega
        calc a * a_inv + a_cof * (Q : ℤ) ^ (M - 1) * (Q : ℤ)
            = a_inv * a + a_cof * (Q : ℤ) ^ M := by
              conv_rhs => rw [hM1, pow_succ]
              ring
          _ = 1 := ha_inv
      have h1_cop : IsCoprime (1 + (n : ℤ) * (β_seq (M - 1)) ^ 2) (Q : ℤ) := by
        obtain ⟨w, hw⟩ := hβ_dvd_Q (M - 1)
        refine ⟨1, -(n : ℤ) * (Q : ℤ) * w ^ 2, ?_⟩
        rw [hw]; ring
      exact (ha_inv_cop.mul_left hcop_b'Q).mul_left h1_cop
    -- Extract digits d₀ of y₀ and digits d of every y ∈ C
    obtain ⟨d₀, hd₀⟩ := words_digits m y₀ (hC_words y₀ hy₀)
    let L₀ : ℕ := m - 2 - v
    have hL₀_le : L₀ ≤ m := by omega
    let T_target : ℤ := ∑ r : Fin L₀, ((d₀ ⟨m - 1 - r.val, by omega⟩).val : ℤ) * (u * (Q : ℤ)) ^ r.val
    -- Map y ∈ C to its digit tuple (d_{m-1}, ..., d_{m-L₀}) and tail (d_{m-L₀-1}, ..., d_0)
    have hC_digits : ∀ y ∈ C, ∃ d : Fin m → Fin n,
        y = ∑ j : Fin m, ((d j).val : ℂ) * z ^ j.val ∧
        (Q : ℤ) ^ L₀ ∣ ((∑ r : Fin L₀, ((d ⟨m - 1 - r.val, by omega⟩).val : ℤ) *
          (u * (Q : ℤ)) ^ r.val) - T_target) := by
      intro y hy
      obtain ⟨d, hd⟩ := words_digits m y (hC_words y hy)
      obtain ⟨A, B, hAB⟩ := hclear y₀ y (hClat y₀ hy₀ y hy)
      -- Define P(X) = N₀ * ∑ (d j - d₀ j) X^j - (A X + B)
      let P : Polynomial ℤ :=
        Polynomial.C (N₀ : ℤ) *
          (∑ j : Fin m, Polynomial.C (((d j).val : ℤ) - ((d₀ j).val : ℤ)) * Polynomial.X ^ j.val) -
          (Polynomial.C A * Polynomial.X + Polynomial.C B)
      have hPz : Polynomial.aeval z P = 0 := by
        simp only [P, map_sub, map_mul, map_add, map_sum, Polynomial.aeval_X,
          map_pow, map_intCast, map_natCast, eq_intCast]
        have hsum_y : ∑ j : Fin m, (((d j).val : ℂ) - ((d₀ j).val : ℂ)) * z ^ j.val = y - y₀ := by
          rw [hd, hd₀, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        calc (N₀ : ℂ) * (∑ j : Fin m, (((d j).val : ℂ) - ((d₀ j).val : ℂ)) * z ^ j.val) -
              ((A : ℂ) * z + (B : ℂ))
            = (N₀ : ℂ) * (y - y₀) - ((A : ℂ) * z + (B : ℂ)) := by rw [hsum_y]
          _ = 0 := sub_eq_zero.mpr hAB
      obtain ⟨H, hPH⟩ := hg_dvd_of_aeval P hPz
      have hP_deg : P.natDegree ≤ m - 1 := by
        refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
        · refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
          refine Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun j _ => ?_
          exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp; omega)
        · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
          exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp; omega)
      have hH_deg : H.natDegree ≤ m - 3 := by
        by_cases hH0 : H = 0
        · simp [hH0]
        · have hg0 : g ≠ 0 := by
            intro h0; have := hg_deg; rw [h0] at this; simp at this
          have hdeg_mul := Polynomial.natDegree_mul hg0 hH0
          rw [← hPH, hg_deg] at hdeg_mul
          omega
      have heval_dvd : (Q : ℤ) ^ M ∣ evalRev (m - 1) P β := by
        rw [hPH, evalRev_mul_quad m (by omega) a b n H hH_deg β]
        exact dvd_mul_of_dvd_left hβ_root _
      -- Compute evalRev (m - 1) P β mod Q ^ M: the A X + B part is divisible by Q ^ M!
      have hP_coeff : ∀ j (hj : j ∈ Finset.range m),
          P.coeff j = (N₀ : ℤ) * (((d ⟨j, Finset.mem_range.mp hj⟩).val : ℤ) -
            ((d₀ ⟨j, Finset.mem_range.mp hj⟩).val : ℤ)) -
            (if j = 1 then A else 0) - (if j = 0 then B else 0) := by
        intro j hj
        have hjm : j < m := Finset.mem_range.mp hj
        simp only [P, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
          Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C,
          mul_ite, mul_one, mul_zero]
        have hsum_j : ∑ x : Fin m, (if j = x.val then ((d x).val : ℤ) - ((d₀ x).val : ℤ) else 0) =
            ((d ⟨j, hjm⟩).val : ℤ) - ((d₀ ⟨j, hjm⟩).val : ℤ) := by
          rw [Finset.sum_eq_single ⟨j, hjm⟩]
          · simp
          · intro x _ hx
            have hne : j ≠ x.val := fun h => hx (Fin.ext h.symm)
            simp [hne]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        rw [hsum_j]
        by_cases hj1 : j = 1
        · subst hj1; simp
        · have hj1' : 1 ≠ j := Ne.symm hj1
          simp [hj1, hj1']
      have hAB_dvd : (Q : ℤ) ^ M ∣
          (∑ j ∈ Finset.range m, ((if j = 1 then A else 0) + (if j = 0 then B else 0)) *
            β ^ (m - 1 - j)) := by
        refine Finset.dvd_sum fun j _ => ?_
        by_cases hj1 : j = 1
        · subst hj1
          have hsub : m - 1 - 1 = M := by omega
          rw [hsub, hβ_eq_Qu, mul_pow]
          exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
        · by_cases hj0 : j = 0
          · subst hj0
            have hsub : m - 1 - 0 = M + 1 := by omega
            rw [hsub, hβ_eq_Qu, mul_pow]
            exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow (Q : ℤ) (Nat.le_succ M)) _) _
          · simp [hj1, hj0]
      have hN₀_dvd : (Q : ℤ) ^ M ∣
          (N₀ : ℤ) * ∑ j : Fin m, (((d j).val : ℤ) - ((d₀ j).val : ℤ)) * β ^ (m - 1 - j.val) := by
        have hrew : (N₀ : ℤ) * ∑ j : Fin m, (((d j).val : ℤ) - ((d₀ j).val : ℤ)) * β ^ (m - 1 - j.val) =
            evalRev (m - 1) P β +
            ∑ j ∈ Finset.range m, ((if j = 1 then A else 0) + (if j = 0 then B else 0)) *
              β ^ (m - 1 - j) := by
          unfold evalRev
          have hm1 : m - 1 + 1 = m := by omega
          rw [hm1, Finset.mul_sum, ← Finset.sum_add_distrib, ← Fin.sum_univ_eq_sum_range
            (fun j => P.coeff j * β ^ (m - 1 - j) +
              ((if j = 1 then A else 0) + (if j = 0 then B else 0)) * β ^ (m - 1 - j))]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hP_coeff j.val (Finset.mem_range.mpr j.isLt)]
          ring
        rw [hrew]
        exact dvd_add heval_dvd hAB_dvd
      -- Cancel N₀ = p^v * N' (with p^v ∣ Q^v and IsCoprime N' Q)
      have hpv_dvd_Qv : (p : ℤ) ^ v ∣ (Q : ℤ) ^ v := by
        dsimp [Q]
        have : p ^ v ∣ (p ^ e) ^ v := by
          rw [← pow_mul]
          exact Nat.pow_dvd_pow p (Nat.le_mul_of_pos_left v (by omega))
        exact_mod_cast this
      have hsum_dvd_L₀ : (Q : ℤ) ^ L₀ ∣
          ∑ j : Fin m, (((d j).val : ℤ) - ((d₀ j).val : ℤ)) * β ^ (m - 1 - j.val) := by
        have hM_eq : M = v + L₀ := by omega
        have h1 : (p : ℤ) ^ v * (Q : ℤ) ^ L₀ ∣
            (p : ℤ) ^ v * ((N' : ℤ) * ∑ j : Fin m, (((d j).val : ℤ) - ((d₀ j).val : ℤ)) * β ^ (m - 1 - j.val)) := by
          have hsub : (p : ℤ) ^ v * (Q : ℤ) ^ L₀ ∣ (Q : ℤ) ^ M := by
            rw [hM_eq, pow_add]
            exact mul_dvd_mul_right hpv_dvd_Qv _
          have hN_cast : (N₀ : ℤ) = (p : ℤ) ^ v * (N' : ℤ) := by exact_mod_cast hN₀_eq
          rw [← mul_assoc, ← hN_cast]
          exact dvd_trans hsub hN₀_dvd
        have hpv_ne : (p : ℤ) ^ v ≠ 0 := pow_ne_zero v (by exact_mod_cast hp.ne_zero)
        have h2 : (Q : ℤ) ^ L₀ ∣
            (N' : ℤ) * ∑ j : Fin m, (((d j).val : ℤ) - ((d₀ j).val : ℤ)) * β ^ (m - 1 - j.val) :=
          (mul_dvd_mul_iff_left hpv_ne).mp h1
        exact (hcop_N'Q.pow_right (n := L₀)).symm.dvd_of_dvd_mul_left h2
      -- Drop terms with m - 1 - j ≥ L₀ (since Q ^ L₀ ∣ β ^ (m - 1 - j)) and reindex r = m - 1 - j
      have hdrop : (Q : ℤ) ^ L₀ ∣
          ((∑ r : Fin L₀, ((d ⟨m - 1 - r.val, by omega⟩).val : ℤ) * (u * (Q : ℤ)) ^ r.val) - T_target) := by
        have heq_sub : ((∑ r : Fin L₀, ((d ⟨m - 1 - r.val, by omega⟩).val : ℤ) * (u * (Q : ℤ)) ^ r.val) - T_target) =
            ∑ r : Fin L₀, (((d ⟨m - 1 - r.val, by omega⟩).val : ℤ) -
              ((d₀ ⟨m - 1 - r.val, by omega⟩).val : ℤ)) * β ^ r.val := by
          dsimp [T_target]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [hβ_eq_Qu]; ring
        rw [heq_sub]
        -- Reindex j ∈ Fin m via r = m - 1 - j
        let rev : Fin m ≃ Fin m := Fin.revPerm
        have hrev_sum : ∑ j : Fin m, (((d j).val : ℤ) - ((d₀ j).val : ℤ)) * β ^ (m - 1 - j.val) =
            ∑ r : Fin m, (((d ⟨m - 1 - r.val, by omega⟩).val : ℤ) -
              ((d₀ ⟨m - 1 - r.val, by omega⟩).val : ℤ)) * β ^ r.val := by
          rw [← Equiv.sum_comp rev]
          refine Finset.sum_congr rfl fun r _ => ?_
          have hrv : (rev r).val = m - 1 - r.val := by
            have h1 : (rev r).val = m - (r.val + 1) := by simp [rev, Fin.rev]
            omega
          have hsub : m - 1 - (rev r).val = r.val := by omega
          have hfin : rev r = ⟨m - 1 - r.val, by omega⟩ := Fin.ext hrv
          rw [hsub, hfin]
        rw [hrev_sum] at hsum_dvd_L₀
        -- Split Fin m sum into r < L₀ and L₀ ≤ r
        have hsplit : ∑ r : Fin m, (((d ⟨m - 1 - r.val, by omega⟩).val : ℤ) -
              ((d₀ ⟨m - 1 - r.val, by omega⟩).val : ℤ)) * β ^ r.val =
            (∑ r : Fin L₀, (((d ⟨m - 1 - r.val, by omega⟩).val : ℤ) -
              ((d₀ ⟨m - 1 - r.val, by omega⟩).val : ℤ)) * β ^ r.val) +
            ∑ r ∈ Finset.univ.filter (fun r : Fin m => L₀ ≤ r.val),
              (((d ⟨m - 1 - r.val, by omega⟩).val : ℤ) -
              ((d₀ ⟨m - 1 - r.val, by omega⟩).val : ℤ)) * β ^ r.val := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin m => r.val < L₀)]
          congr 1
          · refine (Finset.sum_bij (fun (r : Fin L₀) _ => (⟨r.val, by omega⟩ : Fin m))
              (fun r _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩)
              (fun r₁ _ r₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun r hr => ⟨⟨r.val, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
              (fun _ _ => rfl)).symm
          · refine Finset.sum_congr (by ext r; simp [not_lt]) fun _ _ => rfl
        have htail_dvd : (Q : ℤ) ^ L₀ ∣
            ∑ r ∈ Finset.univ.filter (fun r : Fin m => L₀ ≤ r.val),
              (((d ⟨m - 1 - r.val, by omega⟩).val : ℤ) -
              ((d₀ ⟨m - 1 - r.val, by omega⟩).val : ℤ)) * β ^ r.val := by
          refine Finset.dvd_sum fun r hr => ?_
          have hr_ge : L₀ ≤ r.val := (Finset.mem_filter.mp hr).2
          rw [hβ_eq_Qu, mul_pow]
          exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow (Q : ℤ) hr_ge) _) _
        rw [hsplit] at hsum_dvd_L₀
        exact (dvd_add_left htail_dvd).mp hsum_dvd_L₀
      exact ⟨d, hd, hdrop⟩
    -- Count C by mapping each y ∈ C to its digit vector d : Fin m → Fin n
    choose d_of hd_eq hd_cong using fun y : {y // y ∈ C} => hC_digits y.1 y.2
    let head : (Fin m → Fin n) → (Fin L₀ → Fin n) := fun d r => d ⟨m - 1 - r.val, by omega⟩
    let tail : (Fin m → Fin n) → (Fin (v + 2) → Fin n) := fun d r => d ⟨r.val, by omega⟩
    let S_head : Finset (Fin L₀ → Fin n) := Finset.univ.filter (fun f : Fin L₀ → Fin n =>
      (Q : ℤ) ^ L₀ ∣ ((∑ r : Fin L₀, ((f r).val : ℤ) * (u * (Q : ℤ)) ^ r.val) - T_target))
    let pack : {y // y ∈ C} → (Fin L₀ → Fin n) × (Fin (v + 2) → Fin n) :=
      fun y => (head (d_of y), tail (d_of y))
    have hpack_inj : Function.Injective pack := by
      intro y₁ y₂ hpk
      have hhd : head (d_of y₁) = head (d_of y₂) := congrArg Prod.fst hpk
      have htl : tail (d_of y₁) = tail (d_of y₂) := congrArg Prod.snd hpk
      have hd_eq_fn : d_of y₁ = d_of y₂ := by
        funext j
        have hjlt : j.val < m := j.isLt
        by_cases hj : j.val < v + 2
        · have := congrFun htl ⟨j.val, hj⟩
          simpa [tail] using this
        · have hidx : m - 1 - j.val < L₀ := by omega
          have := congrFun hhd ⟨m - 1 - j.val, hidx⟩
          have heq_fin : (⟨m - 1 - (m - 1 - j.val), by omega⟩ : Fin m) = j :=
            Fin.ext (show m - 1 - (m - 1 - j.val) = j.val by omega)
          simpa [head, heq_fin] using this
      exact Subtype.ext (by rw [hd_eq y₁, hd_eq y₂, hd_eq_fn])
    have hpack_mem : ∀ y : {y // y ∈ C}, pack y ∈ S_head ×ˢ (Finset.univ : Finset (Fin (v + 2) → Fin n)) := by
      intro y
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd_cong y⟩, Finset.mem_univ _⟩
    have hC_ub : C.card ≤ ((n + Q - 1) / Q) ^ L₀ * n ^ (v + 2) := by
      have h1 : C.card = Fintype.card {y // y ∈ C} := (Fintype.card_coe C).symm
      have h2 : Fintype.card {y // y ∈ C} = (Finset.univ.image pack).card := by
        rw [Finset.card_image_of_injective _ hpack_inj, Finset.card_univ]
      have h3 : (Finset.univ.image pack).card ≤ (S_head ×ˢ (Finset.univ : Finset (Fin (v + 2) → Fin n))).card :=
        Finset.card_le_card (Finset.image_subset_iff.mpr fun y _ => hpack_mem y)
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h3
      have h4 := card_digits_mod_pow_le n Q hQ2 L₀ u hu_cop T_target
      calc C.card ≤ S_head.card * n ^ (v + 2) := by omega
        _ ≤ ((n + Q - 1) / Q) ^ L₀ * n ^ (v + 2) := Nat.mul_le_mul_right _ h4
    -- Compare hCcard (c₀ * r_w^2 * n^m ≤ C.card) with hC_ub
    have hC_lb : c₀ * r_w ^ 2 * (n : ℝ) ^ m ≤ (C.card : ℝ) := by
      have hL2 : L ^ 2 = r_w ^ 2 * (n : ℝ) ^ m := by
        dsimp [L]
        rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul, hz]
      rw [hL2] at hCcard
      linarith
    have hC_ub_r : (C.card : ℝ) ≤ (((n + Q - 1) / Q : ℕ) : ℝ) ^ L₀ * (n : ℝ) ^ (v + 2) := by
      exact_mod_cast hC_ub
    have hratio_m : ratio ^ m < target_r := hM1 m hm_M1
    have hq_le_n : (((n + Q - 1) / Q : ℕ) : ℝ) ≤ (n : ℝ) := by
      have h1 : n + Q - 1 ≤ Q * n := by
        have h2 : n + Q ≤ Q * n := by nlinarith
        omega
      have : (n + Q - 1) / Q ≤ n := Nat.div_le_of_le_mul h1
      exact_mod_cast this
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have h_ub_bound : (((n + Q - 1) / Q : ℕ) : ℝ) ^ L₀ * (n : ℝ) ^ (v + 2) ≤
        (n : ℝ) ^ (2 * v + 4) * ratio ^ m * (n : ℝ) ^ m := by
      have hpow_m : ratio ^ m * (n : ℝ) ^ m = (((n + Q - 1) / Q : ℕ) : ℝ) ^ m := by
        rw [← mul_pow]; dsimp [ratio]; field_simp [hn_pos.ne']
      rw [mul_assoc, hpow_m]
      have hm_eq : m = L₀ + (v + 2) := by omega
      -- Wait: ratio ^ m * n ^ m = ((n+Q-1)/Q)^m is SMALLER than ((n+Q-1)/Q)^L₀ * n^(v+2) unless we multiply by (n / ((n+Q-1)/Q))^(v+2) ≤ n^(v+2)!
      have hq_ge1 : (1 : ℝ) ≤ (((n + Q - 1) / Q : ℕ) : ℝ) := by
        have : 1 ≤ (n + Q - 1) / Q := Nat.div_pos (by omega) (by omega)
        exact_mod_cast this
      have h1 : (((n + Q - 1) / Q : ℕ) : ℝ) ^ L₀ ≤ (((n + Q - 1) / Q : ℕ) : ℝ) ^ m :=
        pow_le_pow_right₀ hq_ge1 hL₀_le
      have h2 : (n : ℝ) ^ (v + 2) ≤ (n : ℝ) ^ (2 * v + 4) :=
        pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ n)) (by omega)
      calc (((n + Q - 1) / Q : ℕ) : ℝ) ^ L₀ * (n : ℝ) ^ (v + 2)
          ≤ (((n + Q - 1) / Q : ℕ) : ℝ) ^ m * (n : ℝ) ^ (2 * v + 4) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = (n : ℝ) ^ (2 * v + 4) * (((n + Q - 1) / Q : ℕ) : ℝ) ^ m := mul_comm _ _
    have hcontra : (n : ℝ) ^ (2 * v + 4) * ratio ^ m * (n : ℝ) ^ m <
        c₀ * r_w ^ 2 * (n : ℝ) ^ m := by
      have h1 : (n : ℝ) ^ (2 * v + 4) * ratio ^ m < c₀ * r_w ^ 2 := by
        have hpos_v : (0 : ℝ) < (n : ℝ) ^ (2 * v + 4) := by positivity
        have := (lt_div_iff₀ hpos_v).mp hratio_m
        linarith
      exact mul_lt_mul_of_pos_right h1 (by positivity)
    linarith

/- Section 6: Kátai-Szabó CNS + Lattice Identity -> Non-Real Period -/

private def cnsStep (n : ℕ) (a : ℤ) (pq : ℤ × ℤ) : ℤ × ℤ :=
  let p' := pq.1 / (n : ℤ)
  (pq.2 + a * p', -p')

private def cnsNorm (n : ℕ) (a : ℤ) (pq : ℤ × ℤ) : ℤ :=
  pq.1 ^ 2 + a * pq.1 * pq.2 + (n : ℤ) * pq.2 ^ 2

private lemma cnsStep_mem_integers {n : ℕ} {a : ℤ} {w : ℂ} (hn : 2 ≤ n)
    (hw : w ^ 2 = (a : ℂ) * w - (n : ℂ)) (pq : ℤ × ℤ)
    (h : ((cnsStep n a pq).1 : ℂ) + ((cnsStep n a pq).2 : ℂ) * w ∈ integers n w) :
    (pq.1 : ℂ) + (pq.2 : ℂ) * w ∈ integers n w := by
  let d : ℕ := (pq.1 % (n : ℤ)).toNat
  have hmod_nonneg : 0 ≤ pq.1 % (n : ℤ) := Int.emod_nonneg pq.1 (by omega)
  have hmod_lt : pq.1 % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos pq.1 (by omega)
  have hd_lt : d < n := by omega
  have hdiv_mod : (n : ℤ) * (pq.1 / (n : ℤ)) + (d : ℤ) = pq.1 := by
    have hd_cast : (d : ℤ) = pq.1 % (n : ℤ) := Int.toNat_of_nonneg hmod_nonneg
    rw [hd_cast]
    exact Int.mul_ediv_add_emod pq.1 (n : ℤ)
  have hstep := mul_z_add_mem_integers h hd_lt
  convert hstep using 1
  simp only [cnsStep]
  have hdiv_c : (n : ℂ) * ((pq.1 / (n : ℤ) : ℤ) : ℂ) + (d : ℂ) = (pq.1 : ℂ) := by
    exact_mod_cast hdiv_mod
  push_cast
  linear_combination -hdiv_c + ((pq.1 / (n : ℤ) : ℤ) : ℂ) * hw

private lemma cnsStep_iter_mem_integers {n : ℕ} {a : ℤ} {w : ℂ} (hn : 2 ≤ n)
    (hw : w ^ 2 = (a : ℂ) * w - (n : ℂ)) :
    ∀ k : ℕ, ∀ pq : ℤ × ℤ, (cnsStep n a)^[k] pq = (0, 0) →
      (pq.1 : ℂ) + (pq.2 : ℂ) * w ∈ integers n w
  | 0, pq, h => by
    have hp : pq.1 = 0 := congrArg Prod.fst h
    have hq : pq.2 = 0 := congrArg Prod.snd h
    simp [hp, hq, zero_mem_integers]
  | k + 1, pq, h => by
    rw [Function.iterate_succ_apply] at h
    exact cnsStep_mem_integers hn hw pq (cnsStep_iter_mem_integers hn hw k _ h)

private lemma cnsNorm_nonneg {n : ℕ} {a : ℤ} (hn : 2 ≤ n) (ha2 : a ^ 2 < 4 * (n : ℤ))
    (pq : ℤ × ℤ) : 0 ≤ cnsNorm n a pq := by
  have h : 4 * (n : ℤ) * cnsNorm n a pq =
      (2 * (n : ℤ) * pq.2 + a * pq.1) ^ 2 + (4 * (n : ℤ) - a ^ 2) * pq.1 ^ 2 := by
    dsimp [cnsNorm]; ring
  nlinarith [sq_nonneg (2 * (n : ℤ) * pq.2 + a * pq.1), sq_nonneg pq.1]

private lemma cnsNorm_step_le_real {n : ℕ} {a : ℤ} (hn : 2 ≤ n) (ha2 : a ^ 2 < 4 * (n : ℤ))
    (pq : ℤ × ℤ) :
    Real.sqrt (cnsNorm n a (cnsStep n a pq) : ℝ) ≤
      (Real.sqrt (cnsNorm n a pq : ℝ) + ((n : ℝ) - 1)) / Real.sqrt (n : ℝ) := by
  -- Use complex representation w = (a + i * sqrt(4n - a^2)) / 2 with w^2 = a*w - n, |w|^2 = n
  have hdisc : (0 : ℝ) < 4 * (n : ℝ) - (a : ℝ) ^ 2 := by exact_mod_cast (by omega : 0 < 4 * (n : ℤ) - a ^ 2)
  let w : ℂ := ⟨(a : ℝ) / 2, Real.sqrt (4 * (n : ℝ) - (a : ℝ) ^ 2) / 2⟩
  have hw_sq : w ^ 2 = (a : ℂ) * w - (n : ℂ) := by
    apply Complex.ext
    · rw [sq]
      simp only [w, Complex.mul_re, Complex.sub_re, Complex.intCast_re, Complex.intCast_im,
        Complex.natCast_re, zero_mul, sub_zero]
      have hsq : Real.sqrt (4 * (n : ℝ) - (a : ℝ) ^ 2) * Real.sqrt (4 * (n : ℝ) - (a : ℝ) ^ 2) =
          4 * (n : ℝ) - (a : ℝ) ^ 2 := Real.mul_self_sqrt hdisc.le
      have hsq4 : Real.sqrt (4 * (n : ℝ) - (a : ℝ) ^ 2) / 2 *
          (Real.sqrt (4 * (n : ℝ) - (a : ℝ) ^ 2) / 2) = (4 * (n : ℝ) - (a : ℝ) ^ 2) / 4 := by
        rw [div_mul_div_comm, hsq]; norm_num
      rw [hsq4]
      ring
    · simp only [w, sq, Complex.mul_im, Complex.sub_im, Complex.intCast_re, Complex.intCast_im,
        Complex.natCast_im, zero_mul, add_zero, sub_zero]
      ring
  have hw_normSq : Complex.normSq w = (n : ℝ) := by
    simp only [w, Complex.normSq_apply]
    have hsq : Real.sqrt (4 * (n : ℝ) - (a : ℝ) ^ 2) * Real.sqrt (4 * (n : ℝ) - (a : ℝ) ^ 2) =
        4 * (n : ℝ) - (a : ℝ) ^ 2 := Real.mul_self_sqrt hdisc.le
    have hsq4 : Real.sqrt (4 * (n : ℝ) - (a : ℝ) ^ 2) / 2 *
        (Real.sqrt (4 * (n : ℝ) - (a : ℝ) ^ 2) / 2) = (4 * (n : ℝ) - (a : ℝ) ^ 2) / 4 := by
      rw [div_mul_div_comm, hsq]; norm_num
    linarith
  have hw_norm : ‖w‖ = Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_sq (norm_nonneg w), ← Complex.normSq_eq_norm_sq, hw_normSq]
  have hnorm_eq : ∀ uv : ℤ × ℤ, ‖(uv.1 : ℂ) + (uv.2 : ℂ) * w‖ = Real.sqrt (cnsNorm n a uv : ℝ) := by
    intro uv
    rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq]
    congr 1
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero, add_zero, zero_add, w, cnsNorm]
    have hsq : Real.sqrt (4 * (n : ℝ) - (a : ℝ) ^ 2) * Real.sqrt (4 * (n : ℝ) - (a : ℝ) ^ 2) =
        4 * (n : ℝ) - (a : ℝ) ^ 2 := Real.mul_self_sqrt hdisc.le
    push_cast
    nlinarith
  rw [← hnorm_eq (cnsStep n a pq), ← hnorm_eq pq, ← hw_norm]
  let d : ℤ := pq.1 % (n : ℤ)
  have hd0 : 0 ≤ d := Int.emod_nonneg pq.1 (by omega)
  have hd1 : d ≤ (n : ℤ) - 1 := by
    have := Int.emod_lt_of_pos pq.1 (by omega : (0 : ℤ) < (n : ℤ))
    omega
  have hrel : w * (((cnsStep n a pq).1 : ℂ) + ((cnsStep n a pq).2 : ℂ) * w) =
      ((pq.1 : ℂ) + (pq.2 : ℂ) * w) - (d : ℂ) := by
    have hdiv_mod : (n : ℤ) * (pq.1 / (n : ℤ)) + d = pq.1 := Int.mul_ediv_add_emod pq.1 (n : ℤ)
    have hdiv_c : (n : ℂ) * ((pq.1 / (n : ℤ) : ℤ) : ℂ) + (d : ℂ) = (pq.1 : ℂ) := by
      exact_mod_cast hdiv_mod
    simp only [cnsStep]
    push_cast
    linear_combination hdiv_c - ((pq.1 / (n : ℤ) : ℤ) : ℂ) * hw_sq
  have hw_pos : 0 < ‖w‖ := by
    rw [hw_norm]; exact Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
  rw [le_div_iff₀ hw_pos, mul_comm, ← norm_mul, hrel]
  have hd_norm : ‖(d : ℂ)‖ ≤ (n : ℝ) - 1 := by
    rw [Complex.norm_intCast, abs_of_nonneg (by exact_mod_cast hd0)]
    exact_mod_cast hd1
  calc ‖((pq.1 : ℂ) + (pq.2 : ℂ) * w) - (d : ℂ)‖
      ≤ ‖(pq.1 : ℂ) + (pq.2 : ℂ) * w‖ + ‖(d : ℂ)‖ := norm_sub_le _ _
    _ ≤ ‖(pq.1 : ℂ) + (pq.2 : ℂ) * w‖ + ((n : ℝ) - 1) := by linarith

private def cnsStepIter (n : ℕ) (a : ℤ) : ℕ → ℤ × ℤ → ℤ × ℤ
  | 0, pq => pq
  | k + 1, pq => if pq == (0, 0) then (0, 0) else cnsStepIter n a k (cnsStep n a pq)

private lemma cnsStep_iterate_zero (n : ℕ) (a : ℤ) : ∀ k, (cnsStep n a)^[k] (0, 0) = (0, 0)
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply, show cnsStep n a (0, 0) = (0, 0) by simp [cnsStep]]
    exact cnsStep_iterate_zero n a k

private lemma cnsStepIter_eq_iterate (n : ℕ) (a : ℤ) :
    ∀ k pq, cnsStepIter n a k pq = (cnsStep n a)^[k] pq
  | 0, _ => rfl
  | k + 1, pq => by
    dsimp only [cnsStepIter]
    split_ifs with h
    · have hpq : pq = (0, 0) := by simpa using h
      subst hpq
      exact (cnsStep_iterate_zero n a (k + 1)).symm
    · rw [Function.iterate_succ_apply, cnsStepIter_eq_iterate n a k]

private def cnsBoundSmall (n : ℕ) : ℤ :=
  if n < 4 then (n : ℤ) + 5
  else if n < 9 then (n : ℤ) + 7
  else if n < 16 then (n : ℤ) + 9
  else (n : ℤ) + 11

private def cnsCheckOne (n : ℕ) : Bool :=
  let B : ℤ := cnsBoundSmall n
  (List.range 11).all fun ai =>
    let a : ℤ := 1 - (ai : ℤ)
    if a ^ 2 < 4 * (n : ℤ) then
      (List.range 13).all fun qi =>
        let q : ℤ := (qi : ℤ) - 6
        if (4 * (n : ℤ) - a ^ 2) * q ^ 2 < 4 * B then
          let p0 : ℤ := (-a * q) / 2
          (List.range 11).all fun pi =>
            let p : ℤ := p0 + (pi : ℤ) - 5
            if cnsNorm n a (p, q) < B then
              cnsStepIter n a 8 (p, q) == (0, 0)
            else true
        else true
    else true

private lemma cnsCheckOne_2 : cnsCheckOne 2 = true := by decide
private lemma cnsCheckOne_3 : cnsCheckOne 3 = true := by decide
private lemma cnsCheckOne_4 : cnsCheckOne 4 = true := by decide
private lemma cnsCheckOne_5 : cnsCheckOne 5 = true := by decide
private lemma cnsCheckOne_6 : cnsCheckOne 6 = true := by decide
private lemma cnsCheckOne_7 : cnsCheckOne 7 = true := by decide
private lemma cnsCheckOne_8 : cnsCheckOne 8 = true := by decide
private lemma cnsCheckOne_9 : cnsCheckOne 9 = true := by decide
private lemma cnsCheckOne_10 : cnsCheckOne 10 = true := by decide
private lemma cnsCheckOne_11 : cnsCheckOne 11 = true := by decide
private lemma cnsCheckOne_12 : cnsCheckOne 12 = true := by decide
private lemma cnsCheckOne_13 : cnsCheckOne 13 = true := by decide
private lemma cnsCheckOne_14 : cnsCheckOne 14 = true := by decide
private lemma cnsCheckOne_15 : cnsCheckOne 15 = true := by decide
private lemma cnsCheckOne_16 : cnsCheckOne 16 = true := by decide
private lemma cnsCheckOne_17 : cnsCheckOne 17 = true := by decide
private lemma cnsCheckOne_18 : cnsCheckOne 18 = true := by decide

private lemma cnsCheckOne_ok (n : ℕ) (h2 : 2 ≤ n) (h18 : n ≤ 18) : cnsCheckOne n = true := by
  interval_cases n
  · exact cnsCheckOne_2
  · exact cnsCheckOne_3
  · exact cnsCheckOne_4
  · exact cnsCheckOne_5
  · exact cnsCheckOne_6
  · exact cnsCheckOne_7
  · exact cnsCheckOne_8
  · exact cnsCheckOne_9
  · exact cnsCheckOne_10
  · exact cnsCheckOne_11
  · exact cnsCheckOne_12
  · exact cnsCheckOne_13
  · exact cnsCheckOne_14
  · exact cnsCheckOne_15
  · exact cnsCheckOne_16
  · exact cnsCheckOne_17
  · exact cnsCheckOne_18

private lemma ediv_neg_one_of_neg_ge {n : ℕ} {p : ℤ} (hn : 0 < (n : ℤ))
    (hp0 : p < 0) (hpn : -(n : ℤ) ≤ p) : p / (n : ℤ) = -1 := by
  have h1 := Int.mul_ediv_add_emod p (n : ℤ)
  have h2 := Int.emod_nonneg p hn.ne'
  have h3 := Int.emod_lt_of_pos p hn
  nlinarith

private lemma cnsStep_terminates {n : ℕ} {a : ℤ} (hn : 2 ≤ n) (ha : a ≤ 1)
    (ha2 : a ^ 2 < 4 * (n : ℤ)) :
    ∀ pq : ℤ × ℤ, ∃ k : ℕ, (cnsStep n a)^[k] pq = (0, 0) := by
  have hreal_bound : ∀ pq : ℤ × ℤ,
      Real.sqrt (cnsNorm n a pq : ℝ) ≤ Real.sqrt (n : ℝ) + 1 →
      ∃ k : ℕ, (cnsStep n a)^[k] pq = (0, 0) := by
    -- Helper: if 19 ≤ n and q ∈ {-1, 0, 1, 2} inside the ball, terminates in ≤ 6 steps
    have hq_small : 19 ≤ n → ∀ p q : ℤ,
        Real.sqrt (cnsNorm n a (p, q) : ℝ) ≤ Real.sqrt (n : ℝ) + 1 →
        (q = -1 ∨ q = 0 ∨ q = 1 ∨ q = 2) →
        ∃ k : ℕ, (cnsStep n a)^[k] (p, q) = (0, 0) := by
      intro hn19 p q hle hq_cases
      have hsq_r : (cnsNorm n a (p, q) : ℝ) ≤ (Real.sqrt (n : ℝ) + 1) ^ 2 := by
        have hnn : 0 ≤ (cnsNorm n a (p, q) : ℝ) := by exact_mod_cast cnsNorm_nonneg hn ha2 (p, q)
        rw [← Real.sq_sqrt hnn]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
      have hsn_sq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
      have hsn_ge : (4 : ℝ) < Real.sqrt (n : ℝ) := by
        have h1 : (16 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 16 < n)
        have h2 := Real.sqrt_lt_sqrt (by norm_num) h1
        have h16 : Real.sqrt (16 : ℝ) = 4 := by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        linarith
      have hsn_lt : 2 * Real.sqrt (n : ℝ) + 2 < (n : ℝ) := by nlinarith
      have ha_abs : |(a : ℝ)| < 2 * Real.sqrt (n : ℝ) := by
        have h1 : (a : ℝ) ^ 2 < (2 * Real.sqrt (n : ℝ)) ^ 2 := by
          rw [mul_pow, hsn_sq]
          exact_mod_cast (by omega : a ^ 2 < 4 * (n : ℤ))
        have h2 := sq_lt_sq.mp h1
        rwa [abs_of_pos (by positivity : 0 < 2 * Real.sqrt (n : ℝ))] at h2
      have ha_lb : -2 * Real.sqrt (n : ℝ) < (a : ℝ) := by linarith [(abs_lt.mp ha_abs).1]
      have ha_ub : (a : ℝ) ≤ 1 := by exact_mod_cast ha
      have hnorm_ub : (p : ℝ) ^ 2 + (a : ℝ) * (p : ℝ) * (q : ℝ) + (n : ℝ) * (q : ℝ) ^ 2 ≤
          (n : ℝ) + 2 * Real.sqrt (n : ℝ) + 1 := by
        have : (cnsNorm n a (p, q) : ℝ) =
            (p : ℝ) ^ 2 + (a : ℝ) * (p : ℝ) * (q : ℝ) + (n : ℝ) * (q : ℝ) ^ 2 := by
          simp [cnsNorm]
        nlinarith
      -- Useful small terminal paths
      have h10 : (cnsStep n a)^[1] (1, 0) = (0, 0) := by
        simp [cnsStep, Int.ediv_eq_zero_of_lt (by omega : (0 : ℤ) ≤ 1) (by omega : (1 : ℤ) < n)]
      have h20 : (cnsStep n a)^[1] (2, 0) = (0, 0) := by
        simp [cnsStep, Int.ediv_eq_zero_of_lt (by omega : (0 : ℤ) ≤ 2) (by omega : (2 : ℤ) < n)]
      have h01 : (cnsStep n a)^[2] (0, 1) = (0, 0) := by
        simp [Function.iterate_succ_apply, cnsStep,
          Int.ediv_eq_zero_of_lt (by omega : (0 : ℤ) ≤ 1) (by omega : (1 : ℤ) < n)]
      have h11 : (cnsStep n a)^[2] (1, 1) = (0, 0) := by
        simp [Function.iterate_succ_apply, cnsStep,
          Int.ediv_eq_zero_of_lt (by omega : (0 : ℤ) ≤ 1) (by omega : (1 : ℤ) < n)]
      have h_range_1 : ∀ x : ℤ, 0 ≤ x → x < (n : ℤ) → (cnsStep n a)^[2] (x, 1) = (0, 0) := by
        intro x hx0 hxn
        simp [Function.iterate_succ_apply, cnsStep, Int.ediv_eq_zero_of_lt hx0 hxn,
          Int.ediv_eq_zero_of_lt (by omega : (0 : ℤ) ≤ 1) (by omega : (1 : ℤ) < n)]
      have h_neg1_0 : ∃ k : ℕ, (cnsStep n a)^[k] (-1, 0) = (0, 0) := by
        have hdiv : (-1 : ℤ) / (n : ℤ) = -1 :=
          ediv_neg_one_of_neg_ge (by omega) (by omega) (by omega)
        have hstep1 : cnsStep n a (-1, 0) = (-a, 1) := by simp [cnsStep, hdiv]
        by_cases ha0 : a ≤ 0
        · refine ⟨3, ?_⟩
          rw [Function.iterate_succ_apply, hstep1]
          exact h_range_1 (-a) (by omega) (by
            have : ((-a : ℤ) : ℝ) < (n : ℝ) := by push_cast; linarith
            exact_mod_cast this)
        · have ha1 : a = 1 := by omega
          refine ⟨4, ?_⟩
          rw [Function.iterate_succ_apply, hstep1, ha1]
          rw [Function.iterate_succ_apply]
          have hstep2 : cnsStep n 1 (-1, 1) = (0, 1) := by simp [cnsStep, hdiv]
          rw [hstep2]
          simpa [ha1] using h01
      rcases hq_cases with rfl | rfl | rfl | rfl
      · -- q = -1: prove -n < p < n
        push_cast at hnorm_ub
        have hp_lt : p < (n : ℤ) := by
          by_contra hge
          have hge_r : (n : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : (n : ℤ) ≤ p)
          nlinarith
        have hp_gt : -(n : ℤ) < p := by
          by_contra hle'
          have hle_r : (p : ℝ) ≤ -(n : ℝ) := by exact_mod_cast (by omega : p ≤ -(n : ℤ))
          nlinarith
        by_cases hp0 : 0 ≤ p
        · have hdiv : p / (n : ℤ) = 0 := Int.ediv_eq_zero_of_lt hp0 hp_lt
          obtain ⟨k, hk⟩ := h_neg1_0
          refine ⟨k + 1, ?_⟩
          rw [Function.iterate_succ_apply]
          have : cnsStep n a (p, -1) = (-1, 0) := by simp [cnsStep, hdiv]
          rwa [this]
        · have hdiv : p / (n : ℤ) = -1 :=
            ediv_neg_one_of_neg_ge (by omega) (by omega) (by omega)
          have hstep1 : cnsStep n a (p, -1) = (-1 - a, 1) := by
            simp only [cnsStep, hdiv]; ring_nf
          by_cases ha_neg : a ≤ -1
          · refine ⟨3, ?_⟩
            rw [Function.iterate_succ_apply, hstep1]
            exact h_range_1 (-1 - a) (by omega) (by
              have : ((-1 - a : ℤ) : ℝ) < (n : ℝ) := by push_cast; linarith
              exact_mod_cast this)
          · have ha01 : a = 0 ∨ a = 1 := by omega
            rcases ha01 with rfl | rfl
            · refine ⟨4, ?_⟩
              rw [Function.iterate_succ_apply, hstep1, Function.iterate_succ_apply]
              have hdiv1 : (-1 : ℤ) / (n : ℤ) = -1 :=
                ediv_neg_one_of_neg_ge (by omega) (by omega) (by omega)
              have hstep2 : cnsStep n 0 (-1 - 0, 1) = (1, 1) := by
                simp only [cnsStep, sub_zero, hdiv1]; norm_num
              rw [hstep2]
              exact h11
            · refine ⟨4, ?_⟩
              rw [Function.iterate_succ_apply, hstep1, Function.iterate_succ_apply]
              have hdiv2 : (-2 : ℤ) / (n : ℤ) = -1 :=
                ediv_neg_one_of_neg_ge (by omega) (by omega) (by omega)
              have hstep2 : cnsStep n 1 (-1 - 1, 1) = (0, 1) := by
                have h2eq : (-1 - 1 : ℤ) = -2 := by norm_num
                simp only [cnsStep, h2eq, hdiv2]; norm_num
              rw [hstep2]
              exact h01
      · -- q = 0: |p| < n
        push_cast at hnorm_ub
        have hp_lt : p < (n : ℤ) := by
          have : (p : ℝ) < (n : ℝ) := by nlinarith
          exact_mod_cast this
        have hp_gt : -(n : ℤ) < p := by
          have : -(n : ℝ) < (p : ℝ) := by nlinarith
          exact_mod_cast this
        by_cases hp0 : 0 ≤ p
        · refine ⟨1, ?_⟩
          simp [cnsStep, Int.ediv_eq_zero_of_lt hp0 hp_lt]
        · have hdiv : p / (n : ℤ) = -1 :=
            ediv_neg_one_of_neg_ge (by omega) (by omega) (by omega)
          have hstep1 : cnsStep n a (p, 0) = (-a, 1) := by simp [cnsStep, hdiv]
          have hstep_neg1 : cnsStep n a (-1, 0) = (-a, 1) := by
            have hdiv1 : (-1 : ℤ) / (n : ℤ) = -1 :=
              ediv_neg_one_of_neg_ge (by omega) (by omega) (by omega)
            simp [cnsStep, hdiv1]
          obtain ⟨k, hk⟩ := h_neg1_0
          cases k with
          | zero => simp at hk
          | succ k =>
            rw [Function.iterate_succ_apply, hstep_neg1] at hk
            refine ⟨k + 1, ?_⟩
            rw [Function.iterate_succ_apply, hstep1]
            exact hk
      · -- q = 1: -n < p < n
        push_cast at hnorm_ub
        have hp_lt : p < (n : ℤ) := by
          by_contra hge
          have hge_r : (n : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : (n : ℤ) ≤ p)
          nlinarith
        have hp_gt : -(n : ℤ) < p := by
          by_contra hle'
          have hle_r : (p : ℝ) ≤ -(n : ℝ) := by exact_mod_cast (by omega : p ≤ -(n : ℤ))
          nlinarith
        by_cases hp0 : 0 ≤ p
        · exact ⟨2, h_range_1 p hp0 hp_lt⟩
        · have hdiv : p / (n : ℤ) = -1 :=
            ediv_neg_one_of_neg_ge (by omega) (by omega) (by omega)
          have hstep1 : cnsStep n a (p, 1) = (1 - a, 1) := by
            simp only [cnsStep, hdiv]; ring_nf
          refine ⟨3, ?_⟩
          rw [Function.iterate_succ_apply, hstep1]
          exact h_range_1 (1 - a) (by omega) (by
            have : ((1 - a : ℤ) : ℝ) < (n : ℝ) := by push_cast; linarith
            exact_mod_cast this)
      · -- q = 2: 0 ≤ p < n
        push_cast at hnorm_ub
        have hp_nonneg : 0 ≤ p := by
          by_contra hlt
          have hlt_r : (p : ℝ) < 0 := by exact_mod_cast (by omega : p < 0)
          by_cases ha0 : a ≤ 0
          · have ha0_r : (a : ℝ) ≤ 0 := by exact_mod_cast ha0
            nlinarith
          · have ha1 : a = 1 := by omega
            have ha1_r : (a : ℝ) = 1 := by exact_mod_cast ha1
            nlinarith [sq_nonneg ((p : ℝ) + 1)]
        have hp_lt : p < (n : ℤ) := by
          by_contra hge
          have hge_r : (n : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : (n : ℤ) ≤ p)
          have hpa : (n : ℝ) - 2 * Real.sqrt (n : ℝ) < (p : ℝ) + (a : ℝ) := by linarith
          have hsq_pa : ((n : ℝ) - 2 * Real.sqrt (n : ℝ)) ^ 2 < ((p : ℝ) + (a : ℝ)) ^ 2 := by
            have hpos_l : 0 < (n : ℝ) - 2 * Real.sqrt (n : ℝ) := by nlinarith
            nlinarith
          have ha2_r : (a : ℝ) ^ 2 < 4 * (n : ℝ) := by exact_mod_cast ha2
          nlinarith
        refine ⟨2, ?_⟩
        rw [Function.iterate_succ_apply]
        have hstep1 : cnsStep n a (p, 2) = (2, 0) := by
          simp [cnsStep, Int.ediv_eq_zero_of_lt hp_nonneg hp_lt]
        rw [hstep1]
        exact h20
    intro pq hle
    by_cases hn19 : 19 ≤ n
    · -- First step lands in the ball with q₁ = -(pq.1 / n) ∈ {-1, 0, 1, 2}
      have hstep_ball : Real.sqrt (cnsNorm n a (cnsStep n a pq) : ℝ) ≤ Real.sqrt (n : ℝ) + 1 := by
        have h1 := cnsNorm_step_le_real hn ha2 pq
        have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
        have hsn_sq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
        have h2 : (Real.sqrt (cnsNorm n a pq : ℝ) + ((n : ℝ) - 1)) / Real.sqrt (n : ℝ) ≤
            Real.sqrt (n : ℝ) + 1 := by
          rw [div_le_iff₀ hsn_pos]
          nlinarith
        exact h1.trans h2
      -- Show |pq.1| < 2 * n, hence pq.1 / n ∈ {-2, -1, 0, 1}, so -(pq.1 / n) ∈ {-1, 0, 1, 2}
      have hdisc_ge3 : 3 ≤ 4 * (n : ℤ) - a ^ 2 := by
        have hmod : a ^ 2 % 4 = 0 ∨ a ^ 2 % 4 = 1 := by
          rcases Int.emod_two_eq_zero_or_one a with h | h
          · left; obtain ⟨t, rfl⟩ := Int.dvd_of_emod_eq_zero h; ring_nf; omega
          · right; have : a = 2 * (a / 2) + 1 := by omega
            rw [this]; ring_nf; omega
        omega
      have hp_abs : |pq.1| < 2 * (n : ℤ) := by
        have hsq_r : (cnsNorm n a pq : ℝ) ≤ (Real.sqrt (n : ℝ) + 1) ^ 2 := by
          have hnn : 0 ≤ (cnsNorm n a pq : ℝ) := by exact_mod_cast cnsNorm_nonneg hn ha2 pq
          rw [← Real.sq_sqrt hnn]
          exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
        have hsn_sq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
        have hsn_ge : (4 : ℝ) < Real.sqrt (n : ℝ) := by
          have h1 : (16 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 16 < n)
          have h2 := Real.sqrt_lt_sqrt (by norm_num) h1
          have h16 : Real.sqrt (16 : ℝ) = 4 := by
            rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          linarith
        have hid : 4 * (n : ℤ) * cnsNorm n a pq =
            (2 * (n : ℤ) * pq.2 + a * pq.1) ^ 2 + (4 * (n : ℤ) - a ^ 2) * pq.1 ^ 2 := by
          dsimp [cnsNorm]; ring
        have h3p2 : (3 : ℝ) * (pq.1 : ℝ) ^ 2 ≤ 4 * (n : ℝ) * ((n : ℝ) + 2 * Real.sqrt (n : ℝ) + 1) := by
          have hid_r : 4 * (n : ℝ) * (cnsNorm n a pq : ℝ) =
              (2 * (n : ℝ) * (pq.2 : ℝ) + (a : ℝ) * (pq.1 : ℝ)) ^ 2 +
              (4 * (n : ℝ) - (a : ℝ) ^ 2) * (pq.1 : ℝ) ^ 2 := by exact_mod_cast hid
          have h3r : (3 : ℝ) ≤ 4 * (n : ℝ) - (a : ℝ) ^ 2 := by exact_mod_cast hdisc_ge3
          nlinarith [sq_nonneg (2 * (n : ℝ) * (pq.2 : ℝ) + (a : ℝ) * (pq.1 : ℝ)), sq_nonneg (pq.1 : ℝ)]
        have hp2_lt : (pq.1 : ℝ) ^ 2 < (2 * (n : ℝ)) ^ 2 := by nlinarith
        have hp_lt_r : |(pq.1 : ℝ)| < 2 * (n : ℝ) := by
          have := sq_lt_sq.mp hp2_lt
          rwa [abs_of_pos (by positivity : 0 < 2 * (n : ℝ))] at this
        exact_mod_cast hp_lt_r
      have hq1_cases : (cnsStep n a pq).2 = -1 ∨ (cnsStep n a pq).2 = 0 ∨
          (cnsStep n a pq).2 = 1 ∨ (cnsStep n a pq).2 = 2 := by
        simp only [cnsStep]
        have hbounds : -2 * (n : ℤ) < pq.1 ∧ pq.1 < 2 * (n : ℤ) := abs_lt.mp hp_abs
        have hdiv_ge : -2 ≤ pq.1 / (n : ℤ) := by
          have h1 : (n : ℤ) * (-2) ≤ pq.1 := by omega
          exact (Int.le_ediv_iff_mul_le (by omega)).mpr (by linarith)
        have hdiv_le : pq.1 / (n : ℤ) ≤ 1 := by
          have h1 : pq.1 < (n : ℤ) * 2 := by omega
          have h2 : pq.1 / (n : ℤ) < 2 := (Int.ediv_lt_iff_lt_mul (by omega)).mpr (by linarith)
          omega
        omega
      obtain ⟨k, hk⟩ := hq_small hn19 (cnsStep n a pq).1 (cnsStep n a pq).2 hstep_ball hq1_cases
      exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
    · -- 2 ≤ n ≤ 18: extract from cnsCheckSmall_eq_true
      have hn_le18 : n ≤ 18 := by omega
      let B : ℤ := cnsBoundSmall n
      have hB_ge : (n : ℤ) + 2 * (Nat.sqrt n : ℤ) + 3 ≤ B := by
        dsimp [B, cnsBoundSmall]
        split_ifs with h4 h9 h16
        · have : Nat.sqrt n ≤ 1 := Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by omega)); omega
        · have : Nat.sqrt n ≤ 2 := Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by omega)); omega
        · have : Nat.sqrt n ≤ 3 := Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by omega)); omega
        · have : Nat.sqrt n ≤ 4 := Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (show n < 5 ^ 2 by omega)); omega
      have hnorm_lt_B : cnsNorm n a pq < B := by
        have hsq_r : (cnsNorm n a pq : ℝ) ≤ (Real.sqrt (n : ℝ) + 1) ^ 2 := by
          have hnn : 0 ≤ (cnsNorm n a pq : ℝ) := by exact_mod_cast cnsNorm_nonneg hn ha2 pq
          rw [← Real.sq_sqrt hnn]
          exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
        have hsn_sq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
        have hsqrt_lt : Real.sqrt (n : ℝ) < (Nat.sqrt n : ℝ) + 1 := by
          have hnat : n < (Nat.sqrt n + 1) ^ 2 := by
            have := Nat.lt_succ_sqrt n; nlinarith
          have hr : (n : ℝ) < ((Nat.sqrt n : ℝ) + 1) ^ 2 := by exact_mod_cast hnat
          have h2 := Real.sqrt_lt_sqrt (Nat.cast_nonneg n) hr
          rwa [Real.sqrt_sq (by positivity)] at h2
        have hlt_r : (cnsNorm n a pq : ℝ) < ((n : ℤ) + 2 * (Nat.sqrt n : ℤ) + 3 : ℤ) := by
          push_cast; nlinarith
        have hlt_z : cnsNorm n a pq < (n : ℤ) + 2 * (Nat.sqrt n : ℤ) + 3 := by exact_mod_cast hlt_r
        omega
      have hdisc_ge3 : 3 ≤ 4 * (n : ℤ) - a ^ 2 := by
        have hmod : a ^ 2 % 4 = 0 ∨ a ^ 2 % 4 = 1 := by
          rcases Int.emod_two_eq_zero_or_one a with h | h
          · left; obtain ⟨t, rfl⟩ := Int.dvd_of_emod_eq_zero h; ring_nf; omega
          · right; have : a = 2 * (a / 2) + 1 := by omega
            rw [this]; ring_nf; omega
        omega
      have ha_ge : -9 ≤ a := by nlinarith
      have hB_le : B ≤ 29 := by
        dsimp [B, cnsBoundSmall]; split_ifs <;> omega
      have hid : 4 * cnsNorm n a pq =
          (2 * pq.1 + a * pq.2) ^ 2 + (4 * (n : ℤ) - a ^ 2) * pq.2 ^ 2 := by
        dsimp [cnsNorm]; ring
      have hq_cond : (4 * (n : ℤ) - a ^ 2) * pq.2 ^ 2 < 4 * B := by
        nlinarith [sq_nonneg (2 * pq.1 + a * pq.2)]
      have hq_bd : -6 ≤ pq.2 ∧ pq.2 ≤ 6 := by
        have h3q2 : 3 * pq.2 ^ 2 < 4 * 29 := by
          nlinarith [sq_nonneg (2 * pq.1 + a * pq.2), sq_nonneg pq.2]
        constructor <;> nlinarith
      let p0 : ℤ := (-a * pq.2) / 2
      have hp_bd : p0 - 5 ≤ pq.1 ∧ pq.1 ≤ p0 + 5 := by
        have h2p2 : (2 * pq.1 + a * pq.2) ^ 2 < 4 * 29 := by
          nlinarith [sq_nonneg pq.2]
        have h2p_range : -10 ≤ 2 * pq.1 + a * pq.2 ∧ 2 * pq.1 + a * pq.2 ≤ 10 := by
          constructor <;> nlinarith
        have hdm : 2 * p0 + (-a * pq.2) % 2 = -a * pq.2 := Int.mul_ediv_add_emod (-a * pq.2) 2
        have hneg : -a * pq.2 = -(a * pq.2) := by ring
        have hm0 : 0 ≤ (-a * pq.2) % 2 := Int.emod_nonneg (-a * pq.2) (by norm_num)
        have hm1 : (-a * pq.2) % 2 < 2 := Int.emod_lt_of_pos (-a * pq.2) (by norm_num)
        omega
      have hchk := cnsCheckOne_ok n hn hn_le18
      simp only [cnsCheckOne, List.all_eq_true, List.mem_range] at hchk
      have h1 := hchk (1 - a).toNat (by omega)
      have ha_eq : (1 : ℤ) - ((1 - a).toNat : ℤ) = a := by omega
      rw [ha_eq, if_pos ha2] at h1
      simp only [List.all_eq_true, List.mem_range] at h1
      have h2 := h1 (pq.2 + 6).toNat (by omega)
      have hq_eq : ((pq.2 + 6).toNat : ℤ) - 6 = pq.2 := by omega
      rw [hq_eq, if_pos hq_cond] at h2
      simp only [List.all_eq_true, List.mem_range] at h2
      have h3 := h2 (pq.1 - p0 + 5).toNat (by omega)
      have hp_eq : p0 + ((pq.1 - p0 + 5).toNat : ℤ) - 5 = pq.1 := by omega
      rw [show (-a * pq.2) / 2 = p0 from rfl, hp_eq, if_pos hnorm_lt_B] at h3
      refine ⟨8, ?_⟩
      rw [← cnsStepIter_eq_iterate]
      simpa using h3
  -- Strong induction on (cnsNorm n a pq).toNat
  suffices h : ∀ N : ℕ, ∀ pq : ℤ × ℤ, (cnsNorm n a pq).toNat = N →
      ∃ k : ℕ, (cnsStep n a)^[k] pq = (0, 0) from
    fun pq => h (cnsNorm n a pq).toNat pq rfl
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro pq hN
    by_cases hle : Real.sqrt (cnsNorm n a pq : ℝ) ≤ Real.sqrt (n : ℝ) + 1
    · exact hreal_bound pq hle
    · push Not at hle
      have hsn_gt1 : 1 < Real.sqrt (n : ℝ) := by
        have h1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
        simpa using Real.sqrt_lt_sqrt zero_le_one h1
      have hsn_sq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
      have hstep_lt : Real.sqrt (cnsNorm n a (cnsStep n a pq) : ℝ) < Real.sqrt (cnsNorm n a pq : ℝ) := by
        have h1 := cnsNorm_step_le_real hn ha2 pq
        have h2 : (Real.sqrt (cnsNorm n a pq : ℝ) + ((n : ℝ) - 1)) / Real.sqrt (n : ℝ) <
            Real.sqrt (cnsNorm n a pq : ℝ) := by
          rw [div_lt_iff₀ (by linarith)]
          nlinarith
        exact lt_of_le_of_lt h1 h2
      have hnorm_lt : cnsNorm n a (cnsStep n a pq) < cnsNorm n a pq := by
        have hlt_r : (cnsNorm n a (cnsStep n a pq) : ℝ) < (cnsNorm n a pq : ℝ) := by
          have hnn1 : 0 ≤ (cnsNorm n a (cnsStep n a pq) : ℝ) := by
            exact_mod_cast cnsNorm_nonneg hn ha2 _
          have hnn2 : 0 ≤ (cnsNorm n a pq : ℝ) := by
            exact_mod_cast cnsNorm_nonneg hn ha2 _
          rw [← Real.sq_sqrt hnn1, ← Real.sq_sqrt hnn2]
          exact pow_lt_pow_left₀ hstep_lt (Real.sqrt_nonneg _) (by norm_num)
        exact_mod_cast hlt_r
      have hlt_nat : (cnsNorm n a (cnsStep n a pq)).toNat < N := by
        have hnn1 := cnsNorm_nonneg hn ha2 (cnsStep n a pq)
        have hnn2 := cnsNorm_nonneg hn ha2 pq
        omega
      obtain ⟨k, hk⟩ := ih _ hlt_nat (cnsStep n a pq) rfl
      exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩

private lemma katai_szabo_cns {n : ℕ} {a : ℤ} {w : ℂ} (hn : 2 ≤ n) (ha : a ≤ 1)
    (ha2 : a ^ 2 < 4 * (n : ℤ)) (hw : w ^ 2 = (a : ℂ) * w - (n : ℂ)) :
    ∀ p q : ℤ, (p : ℂ) + (q : ℂ) * w ∈ integers n w := by
  intro p q
  obtain ⟨k, hk⟩ := cnsStep_terminates hn ha ha2 (p, q)
  exact cnsStep_iter_mem_integers hn hw k (p, q) hk

private lemma words_subset_lattice {n : ℕ} {a : ℤ} {z : ℂ} (hquad : z ^ 2 = (a : ℂ) * z - (n : ℂ)) :
    ∀ k : ℕ, ∀ y ∈ words n z k, ∃ p q : ℤ, y = (p : ℂ) + (q : ℂ) * z
  | 0, y, hy => ⟨0, 0, by have : y = 0 := hy; simp [this]⟩
  | k + 1, y, ⟨w, hw, d, _, hy⟩ => by
    subst hy
    obtain ⟨p, q, rfl⟩ := words_subset_lattice hquad k w hw
    refine ⟨(d : ℤ) - (n : ℤ) * q, p + a * q, ?_⟩
    push_cast
    linear_combination (q : ℂ) * hquad

private lemma tile_neg_eq_translate {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n) :
    ∃ c₀ : ℂ, tile n (-z) = (fun t => c₀ + t) '' tile n z := by
  have hz_neg : ‖-z‖ ^ 2 = n := by simpa using hz
  have hsum_c : Summable (fun j : ℕ =>
      (if j % 2 = 0 then (-(n - 1 : ℕ) : ℂ) else 0) * (z⁻¹) ^ (j + 1)) := by
    have hr : ‖z⁻¹‖ < 1 := norm_z_inv_lt_one hn hz
    refine Summable.of_norm_bounded (g := fun j : ℕ => (n : ℝ) * ‖z⁻¹‖ ^ (j + 1)) ?_ ?_
    · have hgeo : Summable (fun j : ℕ => ‖z⁻¹‖ ^ j) :=
        summable_geometric_of_lt_one (norm_nonneg _) hr
      simpa [pow_succ, mul_assoc] using (hgeo.mul_right ‖z⁻¹‖).mul_left (n : ℝ)
    · intro j
      rw [norm_mul, norm_pow]
      split_ifs
      · rw [norm_neg, Complex.norm_natCast]
        have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
        exact mul_le_mul_of_nonneg_right hle (pow_nonneg (norm_nonneg _) _)
      · simp; positivity
  let c₀ : ℂ := ∑' j : ℕ, (if j % 2 = 0 then (-(n - 1 : ℕ) : ℂ) else 0) * (z⁻¹) ^ (j + 1)
  let flip : (ℕ → Fin n) → (ℕ → Fin n) := fun d j =>
    if j % 2 = 0 then ⟨n - 1 - (d j).val, by omega⟩ else d j
  have hflip_inv : ∀ d, flip (flip d) = d := by
    intro d; ext j; dsimp [flip]; split_ifs <;> simp; omega
  have hdigits_flip : ∀ d : ℕ → Fin n, digits (-z) (flip d) = c₀ + digits z d := by
    intro d
    unfold digits
    have hs1 := digits_summable hn hz_neg (flip d)
    have hs2 := digits_summable hn hz d
    rw [← hsum_c.tsum_add hs2]
    congr 1
    ext j
    have hpow : ((-z)⁻¹) ^ (j + 1) = (if j % 2 = 0 then -1 else 1) * (z⁻¹) ^ (j + 1) := by
      rw [inv_neg, neg_eq_neg_one_mul, mul_pow]
      congr 1
      rcases Nat.even_or_odd j with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hmod : j % 2 = 0 := by omega
        rw [if_pos hmod, hk]
        have : k + k + 1 = 2 * k + 1 := by omega
        rw [this, pow_add, pow_mul]; norm_num
      · have hmod : ¬ (j % 2 = 0) := by omega
        rw [if_neg hmod, hk]
        have : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
        rw [this, pow_mul]; norm_num
    rw [hpow]
    dsimp only [flip]
    split_ifs with hj
    · have hsub : ((n - 1 - (d j).val : ℕ) : ℂ) = ((n - 1 : ℕ) : ℂ) - ((d j).val : ℂ) := by
        have hle : (d j).val ≤ n - 1 := by have := (d j).isLt; omega
        rw [Nat.cast_sub hle]
      rw [hsub]
      ring
    · ring
  refine ⟨c₀, ?_⟩
  ext x
  constructor
  · rintro ⟨d, rfl⟩
    refine ⟨digits z (flip d), ⟨flip d, rfl⟩, ?_⟩
    have := hdigits_flip (flip d)
    rw [hflip_inv d] at this
    exact this.symm
  · rintro ⟨_, ⟨d, rfl⟩, rfl⟩
    exact ⟨flip d, hdigits_flip d⟩

private lemma period_from_quad_int {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n)
    (hc : Covers n z) (him : z.im ≠ 0) (hvol : 0 < volume (tile n z))
    (hdisj : ∀ a ∈ integers n z, ∀ b ∈ integers n z, a ≠ b →
      volume (((fun t => a + t) '' tile n z) ∩ ((fun t => b + t) '' tile n z)) = 0)
    (a : ℤ) (hquad : z ^ 2 = (a : ℂ) * z - (n : ℂ)) :
    ∃ v : ℂ, v.im ≠ 0 ∧ (fun x => v + x) '' U0 n z = U0 n z := by
  have ha2 : a ^ 2 < 4 * (n : ℤ) := by
    have hre : 2 * z.re = (a : ℝ) := by
      have him_q := congrArg Complex.im hquad
      simp only [sq, Complex.mul_im, Complex.sub_im, Complex.intCast_re, Complex.intCast_im,
        Complex.natCast_im, zero_mul, add_zero, sub_zero] at him_q
      have h1 : (2 * z.re - (a : ℝ)) * z.im = 0 := by linarith
      linarith [(mul_eq_zero.mp h1).resolve_right him]
    have hnormSq : z.re ^ 2 + z.im ^ 2 = (n : ℝ) := by
      have h1 : Complex.normSq z = ‖z‖ ^ 2 := Complex.normSq_eq_norm_sq z
      rw [hz] at h1
      simpa [Complex.normSq_apply, sq] using h1
    have hlt_r : (a : ℝ) ^ 2 < 4 * (n : ℝ) := by
      have him2 : 0 < z.im ^ 2 := sq_pos_of_ne_zero him
      have h4 : 4 * (z.re ^ 2 + z.im ^ 2) = (2 * z.re) ^ 2 + 4 * z.im ^ 2 := by ring
      rw [hre, hnormSq] at h4
      linarith
    exact_mod_cast hlt_r
  -- Prove integers n z = {p + q * z | p q : ℤ}
  have hint_eq : ∀ p q : ℤ, (p : ℂ) + (q : ℂ) * z ∈ integers n z := by
    by_cases ha1 : a ≤ 1
    · exact katai_szabo_cns hn ha1 ha2 hquad
    · -- a ≥ 2: apply Kátai-Szabó to -z, and transfer a.e. disjointness
      have hneg_a : -a ≤ 1 := by omega
      have hneg_a2 : (-a) ^ 2 < 4 * (n : ℤ) := by simpa using ha2
      have hneg_quad : (-z) ^ 2 = ((-a : ℤ) : ℂ) * (-z) - (n : ℂ) := by
        push_cast; linear_combination hquad
      have hz_neg : ‖-z‖ ^ 2 = n := by simpa using hz
      have hneg_cns : ∀ p q : ℤ, (p : ℂ) + (q : ℂ) * z ∈ integers n (-z) := by
        intro p q
        have h := katai_szabo_cns hn hneg_a hneg_a2 hneg_quad p (-q)
        convert h using 1
        push_cast; ring
      obtain ⟨c₀, hc₀⟩ := tile_neg_eq_translate hn hz
      -- Pairwise a.e. disjointness of words n (-z) k + tile n (-z) by induction on k
      have hneg_words_disj : ∀ k : ℕ, ∀ u ∈ words n (-z) k, ∀ v ∈ words n (-z) k, u ≠ v →
          volume (((fun t => u + t) '' tile n (-z)) ∩ ((fun t => v + t) '' tile n (-z))) = 0 := by
        intro k
        induction k with
        | zero =>
          intro u hu v hv huv
          have hu0 : u = 0 := hu
          have hv0 : v = 0 := hv
          exact False.elim (huv (hu0.trans hv0.symm))
        | succ k ih =>
          rintro u ⟨u', hu', d₁, hd₁, rfl⟩ v ⟨v', hv', d₂, hd₂, rfl⟩ huv
          by_cases hu'v' : u' = v'
          · subst hu'v'
            have hdne : (d₁ : ℂ) ≠ (d₂ : ℂ) := fun h => huv (by rw [h])
            -- Translate of ((d₁ + tile n z) ∩ (d₂ + tile n z)) by (-z)*u' + c₀
            have htrans : ((fun t => (-z) * u' + (d₁ : ℂ) + t) '' tile n (-z)) ∩
                ((fun t => (-z) * u' + (d₂ : ℂ) + t) '' tile n (-z)) =
                (fun x => (-z) * u' + c₀ + x) ''
                  (((fun t => (d₁ : ℂ) + t) '' tile n z) ∩ ((fun t => (d₂ : ℂ) + t) '' tile n z)) := by
              rw [hc₀]
              ext x
              simp only [mem_inter_iff, mem_image]
              constructor
              · rintro ⟨⟨_, ⟨t₁, ht₁, rfl⟩, hx₁⟩, ⟨_, ⟨t₂, ht₂, rfl⟩, hx₂⟩⟩
                refine ⟨(d₁ : ℂ) + t₁, ⟨⟨t₁, ht₁, rfl⟩, ⟨t₂, ht₂, ?_⟩⟩, ?_⟩
                · linear_combination hx₂ - hx₁
                · linear_combination hx₁
              · rintro ⟨y, ⟨⟨t₁, ht₁, rfl⟩, ⟨t₂, ht₂, hy⟩⟩, rfl⟩
                refine ⟨⟨c₀ + t₁, ⟨t₁, ht₁, rfl⟩, by ring⟩, ⟨c₀ + t₂, ⟨t₂, ht₂, ?_⟩, ?_⟩⟩
                · rfl
                · linear_combination hy
            rw [htrans]
            have hinv : volume ((fun x => (-z) * u' + c₀ + x) ''
                (((fun t => (d₁ : ℂ) + t) '' tile n z) ∩ ((fun t => (d₂ : ℂ) + t) '' tile n z))) =
                volume (((fun t => (d₁ : ℂ) + t) '' tile n z) ∩ ((fun t => (d₂ : ℂ) + t) '' tile n z)) := by
              have hpre : (fun x => (-z) * u' + c₀ + x) ''
                  (((fun t => (d₁ : ℂ) + t) '' tile n z) ∩ ((fun t => (d₂ : ℂ) + t) '' tile n z)) =
                  (fun x => (-((-z) * u' + c₀)) + x) ⁻¹'
                    (((fun t => (d₁ : ℂ) + t) '' tile n z) ∩ ((fun t => (d₂ : ℂ) + t) '' tile n z)) := by
                ext x; simp only [mem_image, mem_preimage]
                constructor
                · rintro ⟨y, hy, rfl⟩; convert hy using 1; ring
                · intro hx; exact ⟨-((-z) * u' + c₀) + x, hx, by ring⟩
              rw [hpre, measure_preimage_add]
            rw [hinv]
            have hd₁_int : (d₁ : ℂ) ∈ integers n z := by
              simpa using mul_z_add_mem_integers (n := n) (z := z) zero_mem_integers hd₁
            have hd₂_int : (d₂ : ℂ) ∈ integers n z := by
              simpa using mul_z_add_mem_integers (n := n) (z := z) zero_mem_integers hd₂
            exact hdisj (d₁ : ℂ) hd₁_int (d₂ : ℂ) hd₂_int hdne
          · -- u' ≠ v': subset of (-z) * ((u' + tile n (-z)) ∩ (v' + tile n (-z)))
            let f : ℂ →ₗ[ℝ] ℂ := (LinearMap.mulLeft ℂ (-z)).restrictScalars ℝ
            have hsub : ((fun t => (-z) * u' + (d₁ : ℂ) + t) '' tile n (-z)) ∩
                ((fun t => (-z) * v' + (d₂ : ℂ) + t) '' tile n (-z)) ⊆
                f '' (((fun t => u' + t) '' tile n (-z)) ∩ ((fun t => v' + t) '' tile n (-z))) := by
              rintro x ⟨⟨t₁, ht₁, rfl⟩, ⟨t₂, ht₂, hx₂⟩⟩
              have h1 : (d₁ : ℂ) + t₁ ∈ (fun s => (-z) * s) '' tile n (-z) := by
                rw [tile_mul_z_eq hn hz_neg]
                exact mem_iUnion.mpr ⟨⟨d₁, hd₁⟩, t₁, ht₁, rfl⟩
              obtain ⟨s₁, hs₁, hs₁_eq⟩ := h1
              dsimp only at hs₁_eq
              have h2 : (d₂ : ℂ) + t₂ ∈ (fun s => (-z) * s) '' tile n (-z) := by
                rw [tile_mul_z_eq hn hz_neg]
                exact mem_iUnion.mpr ⟨⟨d₂, hd₂⟩, t₂, ht₂, rfl⟩
              obtain ⟨s₂, hs₂, hs₂_eq⟩ := h2
              dsimp only at hs₂_eq
              have hzne : -z ≠ 0 := neg_ne_zero.mpr (z_ne_zero hn hz)
              have heq_s : u' + s₁ = v' + s₂ := by
                apply mul_left_cancel₀ hzne
                calc (-z) * (u' + s₁) = (-z) * u' + (-z) * s₁ := by ring
                  _ = (-z) * u' + ((d₁ : ℂ) + t₁) := by rw [hs₁_eq]
                  _ = (-z) * v' + ((d₂ : ℂ) + t₂) := by linear_combination -hx₂
                  _ = (-z) * v' + (-z) * s₂ := by rw [← hs₂_eq]
                  _ = (-z) * (v' + s₂) := by ring
              refine ⟨u' + s₁, ⟨⟨s₁, hs₁, rfl⟩, ⟨s₂, hs₂, heq_s.symm⟩⟩, ?_⟩
              change (-z) * (u' + s₁) = (-z) * u' + (d₁ : ℂ) + t₁
              calc (-z) * (u' + s₁) = (-z) * u' + (-z) * s₁ := by ring
                _ = (-z) * u' + ((d₁ : ℂ) + t₁) := by rw [hs₁_eq]
                _ = (-z) * u' + (d₁ : ℂ) + t₁ := by ring
            have hnull : volume (f '' (((fun t => u' + t) '' tile n (-z)) ∩
                ((fun t => v' + t) '' tile n (-z)))) = 0 := by
              rw [Measure.addHaar_image_linearMap, ih u' hu' v' hv' hu'v', mul_zero]
            exact measure_mono_null hsub hnull
      have hlat_disj : ∀ u v : ℂ, (∃ p q : ℤ, u = (p : ℂ) + (q : ℂ) * z) →
          (∃ p q : ℤ, v = (p : ℂ) + (q : ℂ) * z) → u ≠ v →
          volume (((fun t => u + t) '' tile n z) ∩ ((fun t => v + t) '' tile n z)) = 0 := by
        rintro u v ⟨p₁, q₁, rfl⟩ ⟨p₂, q₂, rfl⟩ huv
        obtain ⟨k₁, hk₁⟩ := mem_iUnion.mp (hneg_cns p₁ q₁)
        obtain ⟨k₂, hk₂⟩ := mem_iUnion.mp (hneg_cns p₂ q₂)
        have hwords_le : ∀ {j₁ j₂ : ℕ}, j₁ ≤ j₂ → words n (-z) j₁ ⊆ words n (-z) j₂ := by
          intro j₁ j₂ hle
          induction hle with
          | refl => exact Subset.rfl
          | step _ ih => exact ih.trans (words_mono hn _)
        let K := max k₁ k₂
        have huK : (p₁ : ℂ) + (q₁ : ℂ) * z ∈ words n (-z) K := hwords_le (le_max_left k₁ k₂) hk₁
        have hvK : (p₂ : ℂ) + (q₂ : ℂ) * z ∈ words n (-z) K := hwords_le (le_max_right k₁ k₂) hk₂
        have hnull_neg := hneg_words_disj K _ huK _ hvK huv
        have htrans : ((fun t => (p₁ : ℂ) + (q₁ : ℂ) * z + t) '' tile n (-z)) ∩
            ((fun t => (p₂ : ℂ) + (q₂ : ℂ) * z + t) '' tile n (-z)) =
            (fun x => (-c₀) + x) ⁻¹'
              (((fun t => (p₁ : ℂ) + (q₁ : ℂ) * z + t) '' tile n z) ∩
               ((fun t => (p₂ : ℂ) + (q₂ : ℂ) * z + t) '' tile n z)) := by
          rw [hc₀]
          ext x
          simp only [mem_inter_iff, mem_image, mem_preimage]
          constructor
          · rintro ⟨⟨_, ⟨t₁, ht₁, rfl⟩, hx₁⟩, ⟨_, ⟨t₂, ht₂, rfl⟩, hx₂⟩⟩
            exact ⟨⟨t₁, ht₁, by linear_combination hx₁⟩, ⟨t₂, ht₂, by linear_combination hx₂⟩⟩
          · rintro ⟨⟨t₁, ht₁, hx₁⟩, ⟨t₂, ht₂, hx₂⟩⟩
            exact ⟨⟨c₀ + t₁, ⟨t₁, ht₁, rfl⟩, by linear_combination hx₁⟩,
              ⟨c₀ + t₂, ⟨t₂, ht₂, rfl⟩, by linear_combination hx₂⟩⟩
        rw [htrans, measure_preimage_add] at hnull_neg
        exact hnull_neg
      -- Now Covers n z + hlat_disj forces every lattice point to lie in integers n z!
      intro p q
      by_contra hnot
      let u : ℂ := (p : ℂ) + (q : ℂ) * z
      have hsub : (fun t => u + t) '' tile n z ⊆
          ⋃ w ∈ integers n z, ((fun t => u + t) '' tile n z) ∩ ((fun t => w + t) '' tile n z) := by
        intro x hx
        obtain ⟨w, hw, hxw⟩ := hc x
        exact mem_iUnion₂.mpr ⟨w, hw, hx, ⟨x - w, hxw, by ring⟩⟩
      have hnull : volume (⋃ w ∈ integers n z,
          ((fun t => u + t) '' tile n z) ∩ ((fun t => w + t) '' tile n z)) = 0 := by
        refine (measure_biUnion_null_iff (integers_countable n z)).mpr fun w hw => ?_
        obtain ⟨k, hk⟩ := mem_iUnion.mp hw
        have hw_lat := words_subset_lattice hquad k w hk
        have hne : u ≠ w := fun h => hnot (show u ∈ integers n z from h ▸ hw)
        exact hlat_disj u w ⟨p, q, rfl⟩ hw_lat hne
      have hvol_shift : volume ((fun t => u + t) '' tile n z) = volume (tile n z) := by
        have hpre : (fun t => u + t) '' tile n z = (fun x => (-u) + x) ⁻¹' tile n z := by
          ext x; simp only [mem_image, mem_preimage]
          exact ⟨fun ⟨t, ht, hx⟩ => by convert ht using 1; linear_combination -hx,
            fun hx => ⟨-u + x, hx, by ring⟩⟩
        rw [hpre, measure_preimage_add]
      have hle : volume ((fun t => u + t) '' tile n z) ≤ _ := measure_mono hsub
      rw [hnull, hvol_shift] at hle
      exact not_lt_of_ge hle hvol
  -- Since integers n z = ℤ + ℤ z, z * integers n z is invariant under + z!
  have hshift_zI : ∀ w ∈ (fun y => z * y) '' integers n z,
      z + w ∈ (fun y => z * y) '' integers n z := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨k, hk⟩ := mem_iUnion.mp hy
    obtain ⟨p, q, rfl⟩ := words_subset_lattice hquad k y hk
    refine ⟨(p + 1 : ℤ) + (q : ℤ) * z, hint_eq (p + 1) q, ?_⟩
    push_cast; ring
  have hshift_neg_zI : ∀ w ∈ (fun y => z * y) '' integers n z,
      w - z ∈ (fun y => z * y) '' integers n z := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨k, hk⟩ := mem_iUnion.mp hy
    obtain ⟨p, q, rfl⟩ := words_subset_lattice hquad k y hk
    refine ⟨(p - 1 : ℤ) + (q : ℤ) * z, hint_eq (p - 1) q, ?_⟩
    push_cast; ring
  refine ⟨z, him, ?_⟩
  ext x
  constructor
  · rintro ⟨_, hx, rfl⟩
    obtain ⟨w, hw, t, ht, rfl⟩ := mem_iUnion₂.mp hx
    refine mem_iUnion₂.mpr ⟨z + w, hshift_zI w hw, t, ht, by ring⟩
  · intro hx
    obtain ⟨w, hw, t, ht, rfl⟩ := mem_iUnion₂.mp hx
    refine ⟨(w - z) + t, mem_iUnion₂.mpr ⟨w - z, hshift_neg_zI w hw, t, ht, rfl⟩, by ring⟩

end OMA.P_mo_295430_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_295430_R1_H2_R1.H1 := by
  intro n z hn hz hc him hvol hdisj hsep hzero hper
  have hloc := OMA.P_mo_295430_R1_H2_R1_H1.local_periodicity_strip hn hz hdisj hsep hzero hper
  by_cases hsmall : ∃ M : ℝ, 0 < M ∧ ∀ K : ℕ, ∃ k ≥ K,
      ∃ y₁ ∈ OMA.S_mo_295430.integers n z, ∃ y₂ ∈ OMA.S_mo_295430.integers n z,
        0 < |(z ^ k * (y₁ - y₂)).im| ∧ |(z ^ k * (y₁ - y₂)).im| ≤ M
  · exact OMA.P_mo_295430_R1_H2_R1_H1.case_small_gap hn hz hsep hzero hper hloc hsmall
  · push Not at hsmall
    have hdiv : ∀ M : ℝ, 0 < M → ∃ K : ℕ, ∀ k ≥ K,
        ∀ y₁ ∈ OMA.S_mo_295430.integers n z, ∀ y₂ ∈ OMA.S_mo_295430.integers n z,
          (z ^ k * y₁).im ≠ (z ^ k * y₂).im → M < |(z ^ k * (y₁ - y₂)).im| := by
      intro M hM
      obtain ⟨K, hK⟩ := hsmall M hM
      refine ⟨K, fun k hk y₁ hy₁ y₂ hy₂ hne => hK k hk y₁ hy₁ y₂ hy₂ ?_⟩
      rw [mul_sub, Complex.sub_im]
      exact abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨q, hq⟩ :=
      OMA.P_mo_295430_R1_H2_R1_H1.two_re_rational hn hz hc him hdisj hsep hzero hper hloc hdiv
    obtain ⟨a, hquad⟩ :=
      OMA.P_mo_295430_R1_H2_R1_H1.denom_eq_one hn hz hc him hdisj hsep hzero hper hloc hdiv q hq
    exact OMA.P_mo_295430_R1_H2_R1_H1.period_from_quad_int hn hz hc him hvol hdisj a hquad


