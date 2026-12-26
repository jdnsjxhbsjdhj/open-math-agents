import OMAReductions.R_mo_295430_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_295430_R1_H2_R1_H1_R1_H3

open OMA.S_mo_295430 Set MeasureTheory Filter

private lemma norm_z_gt_one {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n) :
    (1 : ℝ) < ‖z‖ := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h0 : 0 ≤ ‖z‖ := norm_nonneg z
  nlinarith

private lemma z_ne_zero {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n) : z ≠ 0 := by
  have h1 := norm_z_gt_one hn hz
  intro h0
  rw [h0, norm_zero] at h1
  linarith

private lemma summable_digits {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n)
    (d : ℕ → Fin n) :
    Summable (fun j : ℕ => ((d j).val : ℂ) * (z⁻¹) ^ (j + 1)) := by
  have h1 : (1 : ℝ) < ‖z‖ := norm_z_gt_one hn hz
  have hinv_nonneg : 0 ≤ ‖z‖⁻¹ := inv_nonneg.mpr (by linarith)
  have hinv_lt : ‖z‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
  have hgeom : Summable (fun j : ℕ => (n : ℝ) * ‖z‖⁻¹ * (‖z‖⁻¹) ^ j) :=
    (summable_geometric_of_lt_one hinv_nonneg hinv_lt).mul_left ((n : ℝ) * ‖z‖⁻¹)
  refine Summable.of_norm_bounded hgeom (fun j => ?_)
  rw [norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
  have hd : ((d j).val : ℝ) ≤ (n : ℝ) := by exact_mod_cast (d j).isLt.le
  have hp : (‖z‖⁻¹) ^ (j + 1) = ‖z‖⁻¹ * (‖z‖⁻¹) ^ j := by rw [pow_succ']
  rw [hp]
  have hnn : 0 ≤ ‖z‖⁻¹ * (‖z‖⁻¹) ^ j := by positivity
  calc ((d j).val : ℝ) * (‖z‖⁻¹ * (‖z‖⁻¹) ^ j)
      ≤ (n : ℝ) * (‖z‖⁻¹ * (‖z‖⁻¹) ^ j) := mul_le_mul_of_nonneg_right hd hnn
    _ = (n : ℝ) * ‖z‖⁻¹ * (‖z‖⁻¹) ^ j := by ring

private lemma tile_mul_z {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n) :
    (fun t => z * t) '' tile n z =
      ⋃ d : Fin n, (fun t => (d.val : ℂ) + t) '' tile n z := by
  have hz0 : z ≠ 0 := z_ne_zero hn hz
  ext x
  simp only [mem_image, tile, mem_range, mem_iUnion]
  constructor
  · rintro ⟨t, ⟨d, rfl⟩, rfl⟩
    refine ⟨d 0, digits z (fun j => d (j + 1)), ⟨fun j => d (j + 1), rfl⟩, ?_⟩
    have hs := summable_digits hn hz d
    have h0 := hs.tsum_eq_zero_add
    have h1 : digits z d = ((d 0).val : ℂ) * z⁻¹ + z⁻¹ * digits z (fun j => d (j + 1)) := by
      unfold digits
      rw [h0]
      have hterm : (fun j : ℕ => ((d (j + 1)).val : ℂ) * (z⁻¹) ^ (j + 1 + 1)) =
          (fun j : ℕ => z⁻¹ * (((d (j + 1)).val : ℂ) * (z⁻¹) ^ (j + 1))) := by
        ext j
        rw [pow_succ]
        ring
      rw [hterm, tsum_mul_left]
      simp
    rw [h1]
    field_simp [hz0]
  · rintro ⟨d₀, t, ⟨d, rfl⟩, rfl⟩
    let d' : ℕ → Fin n := fun j => match j with
      | 0 => d₀
      | j + 1 => d j
    refine ⟨digits z d', ⟨d', rfl⟩, ?_⟩
    have hs := summable_digits hn hz d'
    have h0 := hs.tsum_eq_zero_add
    have h1 : digits z d' = (d₀.val : ℂ) * z⁻¹ + z⁻¹ * digits z d := by
      unfold digits
      rw [h0]
      have hterm : (fun j : ℕ => ((d' (j + 1)).val : ℂ) * (z⁻¹) ^ (j + 1 + 1)) =
          (fun j : ℕ => z⁻¹ * (((d j).val : ℂ) * (z⁻¹) ^ (j + 1))) := by
        ext j
        change ((d j).val : ℂ) * (z⁻¹) ^ (j + 1 + 1) = _
        rw [pow_succ]
        ring
      rw [hterm, tsum_mul_left]
      simp [d']
    rw [h1]
    field_simp [hz0]

private lemma words_finite (n : ℕ) (z : ℂ) : ∀ k : ℕ, (words n z k).Finite
  | 0 => Set.finite_singleton 0
  | k + 1 => by
    have hsub : words n z (k + 1) =
        ⋃ d : Fin n, (fun y => z * y + (d.val : ℂ)) '' words n z k := by
      ext x
      simp only [words, mem_ofPred_eq, mem_iUnion, mem_image]
      constructor
      · rintro ⟨y, hy, d, hd, rfl⟩
        exact ⟨⟨d, hd⟩, y, hy, rfl⟩
      · rintro ⟨d, y, hy, rfl⟩
        exact ⟨y, hy, d.val, d.isLt, rfl⟩
    rw [hsub]
    exact Set.finite_iUnion fun _ => (words_finite n z k).image _

private lemma integers_countable (n : ℕ) (z : ℂ) : (integers n z).Countable :=
  Set.countable_iUnion fun k => (words_finite n z k).countable

private lemma tile_isCompact {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n) :
    IsCompact (tile n z) := by
  have h1 : (1 : ℝ) < ‖z‖ := norm_z_gt_one hn hz
  have hinv_nonneg : 0 ≤ ‖z‖⁻¹ := inv_nonneg.mpr (by linarith)
  have hinv_lt : ‖z‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
  have hgeom : Summable (fun j : ℕ => (n : ℝ) * ‖z‖⁻¹ * (‖z‖⁻¹) ^ j) :=
    (summable_geometric_of_lt_one hinv_nonneg hinv_lt).mul_left ((n : ℝ) * ‖z‖⁻¹)
  have hcont : Continuous (digits (n := n) z) := by
    refine continuous_tsum (fun j => ?_) hgeom (fun j d => ?_)
    · exact ((continuous_of_discreteTopology (f := fun a : Fin n => (a.val : ℂ))).comp
        (continuous_apply j)).mul continuous_const
    · rw [norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
      have hd : ((d j).val : ℝ) ≤ (n : ℝ) := by exact_mod_cast (d j).isLt.le
      have hp : (‖z‖⁻¹) ^ (j + 1) = ‖z‖⁻¹ * (‖z‖⁻¹) ^ j := by rw [pow_succ']
      rw [hp]
      have hnn : 0 ≤ ‖z‖⁻¹ * (‖z‖⁻¹) ^ j := by positivity
      calc ((d j).val : ℝ) * (‖z‖⁻¹ * (‖z‖⁻¹) ^ j)
          ≤ (n : ℝ) * (‖z‖⁻¹ * (‖z‖⁻¹) ^ j) := mul_le_mul_of_nonneg_right hd hnn
        _ = (n : ℝ) * ‖z‖⁻¹ * (‖z‖⁻¹) ^ j := by ring
  exact isCompact_range hcont

private lemma disj_mul_z_add_one {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n)
    (hvol : 0 < volume (tile n z))
    (hdisj : ∀ a ∈ integers n z, ∀ b ∈ integers n z, a ≠ b →
      volume (((fun t => a + t) '' tile n z) ∩ ((fun t => b + t) '' tile n z)) = 0)
    {y : ℂ} (hy : y ∈ integers n z) :
    (1 : ℂ) ≠ z * y := by
  have hz0 : z ≠ 0 := z_ne_zero hn hz
  have h0_int : (0 : ℂ) ∈ integers n z := mem_iUnion.mpr ⟨0, by simp [words]⟩
  intro heq
  by_cases hyeq : (0 : ℂ) = y
  · rw [← hyeq, mul_zero] at heq
    exact one_ne_zero heq
  · have hzero_vol := hdisj 0 h0_int y hy hyeq
    let L : ℂ →ₗ[ℝ] ℂ :=
      { toFun := fun x => z * x
        map_add' := mul_add z
        map_smul' := fun c x => by
          simp only [Complex.real_smul, RingHom.id_apply]
          ring }
    have hLvol : volume (L '' (((fun t => (0 : ℂ) + t) '' tile n z) ∩
        ((fun t => y + t) '' tile n z))) = 0 := by
      rw [Measure.addHaar_image_linearMap, hzero_vol, mul_zero]
    have hsub : (fun t => z * y + t) '' tile n z ⊆
        L '' (((fun t => (0 : ℂ) + t) '' tile n z) ∩ ((fun t => y + t) '' tile n z)) := by
      rintro _ ⟨t, ht, rfl⟩
      have hn0 : 0 < n := by omega
      have hn1 : 1 < n := by omega
      have ht0 : (0 : ℂ) + t ∈ (fun s => z * s) '' tile n z := by
        rw [tile_mul_z hn hz]
        exact mem_iUnion.mpr ⟨⟨0, hn0⟩, t, ht, by simp⟩
      rcases ht0 with ⟨t₂, ht₂, hzt₂⟩
      dsimp only at hzt₂
      have ht1 : (1 : ℂ) + t ∈ (fun s => z * s) '' tile n z := by
        rw [tile_mul_z hn hz]
        exact mem_iUnion.mpr ⟨⟨1, hn1⟩, t, ht, by simp⟩
      rcases ht1 with ⟨t₁, ht₁, hzt₁⟩
      dsimp only at hzt₁
      have hsame : (0 : ℂ) + t₁ = y + t₂ := by
        apply mul_left_cancel₀ hz0
        calc z * ((0 : ℂ) + t₁) = z * t₁ := by ring
          _ = (1 : ℂ) + t := hzt₁
          _ = z * y + t := by rw [heq]
          _ = z * y + ((0 : ℂ) + t) := by simp
          _ = z * y + z * t₂ := by rw [← hzt₂]
          _ = z * (y + t₂) := by ring
      refine ⟨y + t₂, ⟨?_, ⟨t₂, ht₂, rfl⟩⟩, ?_⟩
      · rw [← hsame]
        exact ⟨t₁, ht₁, rfl⟩
      · change z * (y + t₂) = z * y + t
        calc z * (y + t₂) = z * y + z * t₂ := by ring
          _ = z * y + ((0 : ℂ) + t) := by rw [hzt₂]
          _ = z * y + t := by simp
    have hle : volume ((fun t => z * y + t) '' tile n z) ≤ 0 := by
      calc volume ((fun t => z * y + t) '' tile n z)
          ≤ volume (L '' (((fun t => (0 : ℂ) + t) '' tile n z) ∩
              ((fun t => y + t) '' tile n z))) := measure_mono hsub
        _ = 0 := hLvol
    have hshift : volume ((fun t => z * y + t) '' tile n z) = volume (tile n z) := by
      have himg : (fun t => z * y + t) '' tile n z = (fun t => (-(z * y)) + t) ⁻¹' tile n z := by
        ext x
        simp only [mem_image, mem_preimage]
        constructor
        · rintro ⟨t, ht, rfl⟩; simpa using ht
        · intro hx; exact ⟨-(z * y) + x, hx, by ring⟩
      rw [himg, measure_preimage_add]
    rw [hshift] at hle
    exact not_lt.mpr hle hvol

private lemma z_period_int {S : Set ℂ} {p : ℂ} (hp : (fun x => p + x) '' S = S) :
    ∀ m : ℤ, ∀ x : ℂ, x ∈ S ↔ (m : ℂ) * p + x ∈ S := by
  have hstep : ∀ x : ℂ, x ∈ S ↔ p + x ∈ S := by
    intro x
    constructor
    · intro hx; rw [← hp]; exact ⟨x, hx, rfl⟩
    · intro hpx
      rw [← hp] at hpx
      rcases hpx with ⟨y, hy, hyx⟩
      have : y = x := add_left_cancel hyx
      rwa [← this]
  have hnat : ∀ k : ℕ, ∀ x : ℂ, x ∈ S ↔ (k : ℂ) * p + x ∈ S := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      have h1 : ((k + 1 : ℕ) : ℂ) * p + x = p + ((k : ℂ) * p + x) := by push_cast; ring
      rw [h1, ← hstep, ← ih]
  intro m x
  cases m with
  | ofNat k => simpa using hnat k x
  | negSucc k =>
    have h1 := hnat (k + 1) ((-(k + 1 : ℕ) : ℂ) * p + x)
    have h2 : ((k + 1 : ℕ) : ℂ) * p + ((-(k + 1 : ℕ) : ℂ) * p + x) = x := by ring
    rw [h2] at h1
    have hcast : ((Int.negSucc k : ℤ) : ℂ) = -((k + 1 : ℕ) : ℂ) := by simp [Int.negSucc_eq]
    rw [hcast]
    exact h1.symm

private lemma same_im_rational {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n)
    (hvol : 0 < volume (tile n z))
    (hdisj : ∀ a ∈ integers n z, ∀ b ∈ integers n z, a ≠ b →
      volume (((fun t => a + t) '' tile n z) ∩ ((fun t => b + t) '' tile n z)) = 0)
    (hzero : (0 : ℂ) ∈ interior (tile n z))
    (hper : ((fun x => (n : ℂ) + x) ''
        (⋃ w ∈ (fun y => z * y) '' integers n z, (fun t => w + t) '' tile n z)) =
      (⋃ w ∈ (fun y => z * y) '' integers n z, (fun t => w + t) '' tile n z))
    {r : ℝ}
    (hloc : ∀ k : ℕ, 1 ≤ k → ∀ y ∈ integers n z, ∀ x : ℂ,
      |x.im| + (n : ℝ) < r * ‖z‖ ^ k →
      (x ∈ (⋃ w ∈ (fun y => z * y) '' integers n z, (fun t => w + t) '' tile n z) ↔
        z ^ k * y + x ∈ (⋃ w ∈ (fun y => z * y) '' integers n z, (fun t => w + t) '' tile n z)))
    {k : ℕ} (hk1 : 1 ≤ k) (hk_rad : (n : ℝ) + 2 < r * ‖z‖ ^ k)
    {y₁ y₂ : ℂ} (hy₁ : y₁ ∈ integers n z) (hy₂ : y₂ ∈ integers n z)
    (him_eq : (z ^ k * y₁).im = (z ^ k * y₂).im) :
    ∃ q : ℚ, ((q : ℝ) : ℂ) = z ^ k * (y₁ - y₂) := by
  set U₀ : Set ℂ := ⋃ w ∈ (fun y => z * y) '' integers n z, (fun t => w + t) '' tile n z
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let u : ℝ := (z ^ k * (y₁ - y₂)).re
  have hu_eq : z ^ k * (y₁ - y₂) = (u : ℂ) := by
    apply Complex.ext
    · simp [u]
    · simp [mul_sub, him_eq]
  suffices hq : ∃ q : ℚ, (q : ℝ) = u by
    rcases hq with ⟨q, hq⟩
    exact ⟨q, by rw [hq, hu_eq]⟩
  have hstep_u : ∀ x : ℂ, |x.im| + (n : ℝ) < r * ‖z‖ ^ k → (x ∈ U₀ ↔ (u : ℂ) + x ∈ U₀) := by
    intro x hx
    have hxim : |((u : ℂ) + x).im| + (n : ℝ) < r * ‖z‖ ^ k := by simpa using hx
    have h1 := hloc k hk1 y₁ hy₁ x hx
    have h2 := hloc k hk1 y₂ hy₂ ((u : ℂ) + x) hxim
    have hrew : z ^ k * y₂ + ((u : ℂ) + x) = z ^ k * y₁ + x := by
      rw [← hu_eq]; ring
    rw [hrew] at h2
    exact h1.trans h2.symm
  have hnat_u : ∀ m : ℕ, ∀ x : ℂ, |x.im| + (n : ℝ) < r * ‖z‖ ^ k →
      (x ∈ U₀ ↔ ((m : ℝ) * u : ℂ) + x ∈ U₀) := by
    intro m
    induction m with
    | zero => intro x _; simp
    | succ m ih =>
      intro x hx
      have hxim : |(((m : ℝ) * u : ℂ) + x).im| + (n : ℝ) < r * ‖z‖ ^ k := by simpa using hx
      have hrew : (((m + 1 : ℕ) : ℝ) * u : ℂ) + x = (u : ℂ) + (((m : ℝ) * u : ℂ) + x) := by
        push_cast; ring
      rw [hrew, ← hstep_u _ hxim, ← ih x hx]
  have hint_u : ∀ a : ℤ, ∀ x : ℂ, |x.im| + (n : ℝ) < r * ‖z‖ ^ k →
      (x ∈ U₀ ↔ ((a : ℝ) * u : ℂ) + x ∈ U₀) := by
    intro a x hx
    cases a with
    | ofNat m => simpa using hnat_u m x hx
    | negSucc m =>
      have hxim : |(((-(m + 1 : ℕ) : ℝ) * u : ℂ) + x).im| + (n : ℝ) < r * ‖z‖ ^ k := by
        simpa using hx
      have h1 := hnat_u (m + 1) (((-(m + 1 : ℕ) : ℝ) * u : ℂ) + x) hxim
      have h2 : (((m + 1 : ℕ) : ℝ) * u : ℂ) + (((-(m + 1 : ℕ) : ℝ) * u : ℂ) + x) = x := by
        push_cast; ring
      rw [h2] at h1
      have hcast : ((Int.negSucc m : ℤ) : ℝ) = -((m + 1 : ℕ) : ℝ) := by
        simp [Int.negSucc_eq]
      rw [hcast]
      simpa using h1.symm
  have hcomb : ∀ a b : ℤ, ∀ x : ℂ, |x.im| + (n : ℝ) < r * ‖z‖ ^ k →
      (x ∈ U₀ ↔ (((a : ℝ) * u + (b : ℝ) * (n : ℝ) : ℝ) : ℂ) + x ∈ U₀) := by
    intro a b x hx
    have hrew : (((a : ℝ) * u + (b : ℝ) * (n : ℝ) : ℝ) : ℂ) + x =
        (b : ℂ) * (n : ℂ) + (((a : ℝ) * u : ℂ) + x) := by
      push_cast; ring
    rw [hrew, ← z_period_int hper b _, ← hint_u a x hx]
  by_contra hnotq
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hzero
  rcases hzero with ⟨r₀', hr₀', hball'⟩
  let r₀ : ℝ := min r₀' 1
  have hr₀_pos : 0 < r₀ := lt_min hr₀' zero_lt_one
  have hr₀_le1 : r₀ ≤ 1 := min_le_right r₀' 1
  have hball : Metric.ball (0 : ℂ) r₀ ⊆ tile n z :=
    Subset.trans (Metric.ball_subset_ball (min_le_left r₀' 1)) hball'
  let N : ℕ := Nat.ceil ((n : ℝ) / r₀) + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_pos_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hN_gt : (n : ℝ) / (N : ℝ) < r₀ := by
    have hceil : (n : ℝ) / r₀ ≤ (Nat.ceil ((n : ℝ) / r₀) : ℝ) := Nat.le_ceil _
    have hlt : (n : ℝ) / r₀ < (N : ℝ) := by
      have : (N : ℝ) = (Nat.ceil ((n : ℝ) / r₀) : ℝ) + 1 := by simp [N]
      linarith
    rw [div_lt_iff₀ hN_pos_r]
    have := (div_lt_iff₀ hr₀_pos).mp hlt
    linarith
  let frac : Fin (N + 1) → ℝ := fun j =>
    (j.val : ℝ) * u / (n : ℝ) - (⌊(j.val : ℝ) * u / (n : ℝ)⌋ : ℝ)
  have hfrac_nonneg : ∀ j, 0 ≤ frac j := fun j => sub_nonneg.mpr (Int.floor_le _)
  have hfrac_lt1 : ∀ j, frac j < 1 := fun j => sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)
  let bucket : Fin (N + 1) → Fin N := fun j =>
    ⟨Nat.floor ((N : ℝ) * frac j), by
      have hlt : (N : ℝ) * frac j < (N : ℝ) := by
        calc (N : ℝ) * frac j < (N : ℝ) * 1 := mul_lt_mul_of_pos_left (hfrac_lt1 j) hN_pos_r
          _ = (N : ℝ) := mul_one _
      exact (Nat.floor_lt (mul_nonneg hN_pos_r.le (hfrac_nonneg j))).mpr hlt⟩
  have hcard : Fintype.card (Fin N) < Fintype.card (Fin (N + 1)) := by simp
  rcases Fintype.exists_ne_map_eq_of_card_lt bucket hcard with ⟨j₁, j₂, hjne, hbeq⟩
  have hfl_eq : Nat.floor ((N : ℝ) * frac j₁) = Nat.floor ((N : ℝ) * frac j₂) :=
    congr_arg Fin.val hbeq
  have hdiff_lt : |frac j₁ - frac j₂| < 1 / (N : ℝ) := by
    have h1_le := Nat.floor_le (mul_nonneg hN_pos_r.le (hfrac_nonneg j₁))
    have h1_lt := Nat.lt_floor_add_one ((N : ℝ) * frac j₁)
    have h2_le := Nat.floor_le (mul_nonneg hN_pos_r.le (hfrac_nonneg j₂))
    have h2_lt := Nat.lt_floor_add_one ((N : ℝ) * frac j₂)
    rw [hfl_eq] at h1_le h1_lt
    have habs : |(N : ℝ) * (frac j₁ - frac j₂)| < 1 := by
      rw [mul_sub, abs_lt]
      constructor <;> linarith
    rw [abs_mul, abs_of_pos hN_pos_r] at habs
    rw [lt_div_iff₀ hN_pos_r]
    linarith
  let a₀ : ℤ := (j₁.val : ℤ) - (j₂.val : ℤ)
  let b₀ : ℤ := ⌊(j₂.val : ℝ) * u / (n : ℝ)⌋ - ⌊(j₁.val : ℝ) * u / (n : ℝ)⌋
  let t₀ : ℝ := (a₀ : ℝ) * u + (b₀ : ℝ) * (n : ℝ)
  have ht₀_eq : t₀ = (n : ℝ) * (frac j₁ - frac j₂) := by
    dsimp only [t₀, a₀, b₀, frac]
    push_cast
    field_simp [hn_pos.ne']
    ring
  have ht₀_abs : |t₀| < r₀ := by
    rw [ht₀_eq, abs_mul, abs_of_pos hn_pos]
    calc (n : ℝ) * |frac j₁ - frac j₂| < (n : ℝ) * (1 / (N : ℝ)) :=
          mul_lt_mul_of_pos_left hdiff_lt hn_pos
      _ = (n : ℝ) / (N : ℝ) := by ring
      _ < r₀ := hN_gt
  have ht₀_ne : t₀ ≠ 0 := by
    intro h0
    have ha₀_ne : a₀ ≠ 0 := by
      intro ha0
      have hval : j₁.val = j₂.val := by omega
      exact hjne (Fin.ext hval)
    have ha₀_r : (a₀ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha₀_ne
    apply hnotq
    refine ⟨-(b₀ : ℚ) * (n : ℚ) / (a₀ : ℚ), ?_⟩
    push_cast
    rw [div_eq_iff ha₀_r]
    dsimp only [t₀] at h0
    linarith
  let a : ℤ := if 0 < t₀ then a₀ else -a₀
  let b : ℤ := if 0 < t₀ then b₀ else -b₀
  let t : ℝ := (a : ℝ) * u + (b : ℝ) * (n : ℝ)
  have ht_pos : 0 < t := by
    dsimp only [t, a, b]
    split_ifs with hpos
    · exact hpos
    · push_cast
      have hlt : t₀ < 0 := lt_of_le_of_ne (not_lt.mp hpos) ht₀_ne
      dsimp only [t₀] at hlt
      linarith
  have ht_lt : t < r₀ := by
    dsimp only [t, a, b]
    split_ifs with hpos
    · exact lt_of_le_of_lt (le_abs_self t₀) ht₀_abs
    · push_cast
      have : -t₀ ≤ |t₀| := neg_le_abs t₀
      dsimp only [t₀] at this ht₀_abs
      linarith
  let m : ℕ := Nat.floor (1 / t)
  have hmt_le1 : (m : ℝ) * t ≤ 1 := by
    have hfl := Nat.floor_le (div_nonneg zero_le_one ht_pos.le)
    have := mul_le_mul_of_nonneg_right hfl ht_pos.le
    rwa [div_mul_cancel₀ _ ht_pos.ne'] at this
  have h1_sub_mt : 1 - (m : ℝ) * t < t := by
    have hfl := Nat.lt_floor_add_one (1 / t)
    have hmul := mul_lt_mul_of_pos_right hfl ht_pos
    rw [one_div_mul_cancel ht_pos.ne'] at hmul
    change 1 < ((m : ℝ) + 1) * t at hmul
    linarith
  let mid : ℂ := (((m : ℝ) * t + 1) / 2 : ℝ)
  let ρ : ℝ := (r₀ - (1 - (m : ℝ) * t)) / 2
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; linarith
  have hρ_le : ρ ≤ r₀ / 2 := by dsimp only [ρ]; linarith
  have hball_sub : Metric.ball mid ρ ⊆ U₀ ∩ ((fun s => (1 : ℂ) + s) '' tile n z) := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    constructor
    · let y : ℂ := x - (((m : ℝ) * t : ℝ) : ℂ)
      have hy_ball : y ∈ Metric.ball (0 : ℂ) r₀ := by
        rw [Metric.mem_ball, dist_zero_right]
        have hmid_dist : ‖mid - (((m : ℝ) * t : ℝ) : ℂ)‖ = (1 - (m : ℝ) * t) / 2 := by
          have hsub : mid - (((m : ℝ) * t : ℝ) : ℂ) = (((1 - (m : ℝ) * t) / 2 : ℝ) : ℂ) := by
            dsimp only [mid]; push_cast; ring
          rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
        have htri : ‖y‖ ≤ ‖x - mid‖ + ‖mid - (((m : ℝ) * t : ℝ) : ℂ)‖ := by
          have : y = (x - mid) + (mid - (((m : ℝ) * t : ℝ) : ℂ)) := by dsimp only [y]; ring
          rw [this]
          exact norm_add_le _ _
        dsimp only [ρ] at hx
        linarith
      have hy_U₀ : y ∈ U₀ := by
        have h0_int : (0 : ℂ) ∈ integers n z := mem_iUnion.mpr ⟨0, by simp [words]⟩
        refine mem_iUnion₂.mpr ⟨0, ⟨0, h0_int, by ring⟩, y, hball hy_ball, by simp⟩
      have hy_im : |y.im| + (n : ℝ) < r * ‖z‖ ^ k := by
        have him1 : |y.im| ≤ ‖y‖ := Complex.abs_im_le_norm y
        have hyn : ‖y‖ < r₀ := by simpa [Metric.mem_ball] using hy_ball
        linarith
      have hx_eq : x = ((((m : ℤ) * a : ℤ) : ℝ) * u + (((m : ℤ) * b : ℤ) : ℝ) * (n : ℝ) : ℝ) + y := by
        dsimp only [y, t]
        push_cast
        ring
      rw [hx_eq]
      exact (hcomb ((m : ℤ) * a) ((m : ℤ) * b) y hy_im).mp hy_U₀
    · refine ⟨x - 1, hball ?_, by ring⟩
      rw [Metric.mem_ball, dist_zero_right]
      have hmid_dist : ‖mid - 1‖ = (1 - (m : ℝ) * t) / 2 := by
        have hsub : mid - 1 = (-(((1 - (m : ℝ) * t) / 2 : ℝ)) : ℂ) := by
          dsimp only [mid]; push_cast; ring
        rw [hsub, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      have htri : ‖x - 1‖ ≤ ‖x - mid‖ + ‖mid - 1‖ := by
        have : x - 1 = (x - mid) + (mid - 1) := by ring
        rw [this]
        exact norm_add_le _ _
      dsimp only [ρ] at hx
      linarith
  have hpos_ball : 0 < volume (Metric.ball mid ρ) :=
    Metric.isOpen_ball.measure_pos volume ⟨mid, Metric.mem_ball_self hρ_pos⟩
  have hnull_inter : volume (U₀ ∩ ((fun s => (1 : ℂ) + s) '' tile n z)) = 0 := by
    have h1_int : (1 : ℂ) ∈ integers n z := by
      refine mem_iUnion.mpr ⟨1, 0, by simp [words], 1, by omega, by simp⟩
    have hrew : U₀ ∩ ((fun s => (1 : ℂ) + s) '' tile n z) =
        ⋃ w ∈ (fun y => z * y) '' integers n z,
          (((fun t => w + t) '' tile n z) ∩ ((fun s => (1 : ℂ) + s) '' tile n z)) := by
      ext x
      simp only [U₀, mem_inter_iff, mem_iUnion]
      constructor
      · rintro ⟨⟨w, hw, hxw⟩, hx1⟩
        exact ⟨w, hw, hxw, hx1⟩
      · rintro ⟨w, hw, hxw, hx1⟩
        exact ⟨⟨w, hw, hxw⟩, hx1⟩
    rw [hrew, measure_biUnion_null_iff ((integers_countable n z).image _)]
    rintro w ⟨y, hy, rfl⟩
    have hzw_int : z * y ∈ integers n z := by
      rcases mem_iUnion.mp hy with ⟨j, hj⟩
      exact mem_iUnion.mpr ⟨j + 1, y, hj, 0, by omega, by simp⟩
    have hne : z * y ≠ 1 := (disj_mul_z_add_one hn hz hvol hdisj hy).symm
    exact hdisj (z * y) hzw_int 1 h1_int hne
  have hle : volume (Metric.ball mid ρ) ≤ 0 := by
    calc volume (Metric.ball mid ρ)
        ≤ volume (U₀ ∩ ((fun s => (1 : ℂ) + s) '' tile n z)) := measure_mono hball_sub
      _ = 0 := hnull_inter
  exact not_lt.mpr hle hpos_ball

private lemma separated_card_le (S : Finset ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hbdd : ∀ x ∈ S, |x| ≤ B)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (1 : ℝ) < |x - y|) :
    (S.card : ℝ) ≤ 2 * B + 5 := by
  let M : ℤ := ⌈B⌉ + 1
  have hM_nonneg : 0 ≤ M := by
    have : (0 : ℤ) ≤ ⌈B⌉ := Int.ceil_nonneg hB
    omega
  have hmap : ∀ x ∈ S, ⌊x⌋ ∈ Finset.Icc (-M) M := by
    intro x hx
    rw [Finset.mem_Icc]
    have hab := abs_le.mp (hbdd x hx)
    have hceil : B ≤ (⌈B⌉ : ℝ) := Int.le_ceil B
    have hfl1 : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
    have hfl2 : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
    constructor
    · have : (-M : ℝ) ≤ (⌊x⌋ : ℝ) := by
        have hM_r : (M : ℝ) = (⌈B⌉ : ℝ) + 1 := by simp [M]
        linarith
      exact_mod_cast this
    · have : (⌊x⌋ : ℝ) ≤ (M : ℝ) := by
        have hM_r : (M : ℝ) = (⌈B⌉ : ℝ) + 1 := by simp [M]
        linarith
      exact_mod_cast this
  have hinj : Set.InjOn (fun x : ℝ => ⌊x⌋) (S : Set ℝ) := by
    intro x hx y hy hfeq
    by_contra hne
    have hgt := hsep x hx y hy hne
    have h1 := Int.floor_le x
    have h2 := Int.lt_floor_add_one x
    have h3 := Int.floor_le y
    have h4 := Int.lt_floor_add_one y
    dsimp only at hfeq
    rw [hfeq] at h1 h2
    have hlt : |x - y| < 1 := by rw [abs_lt]; constructor <;> linarith
    linarith
  have hcard : S.card ≤ (Finset.Icc (-M) M).card :=
    Finset.card_le_card_of_injOn (fun x : ℝ => ⌊x⌋) hmap hinj
  have hicc : ((Finset.Icc (-M) M).card : ℝ) = 2 * (M : ℝ) + 1 := by
    rw [Int.card_Icc]
    have hnn : (0 : ℤ) ≤ M + 1 - -M := by omega
    have hto : ((M + 1 - -M).toNat : ℤ) = M + 1 - -M := Int.toNat_of_nonneg hnn
    have hr : ((M + 1 - -M).toNat : ℝ) = (M : ℝ) + 1 - -(M : ℝ) := by
      exact_mod_cast hto
    linarith
  have hceil_lt : (⌈B⌉ : ℝ) < B + 1 := Int.ceil_lt_add_one B
  have hM_r : (M : ℝ) = (⌈B⌉ : ℝ) + 1 := by simp [M]
  have hcard_r : (S.card : ℝ) ≤ ((Finset.Icc (-M) M).card : ℝ) := by exact_mod_cast hcard
  linarith

private lemma exists_large_eqv_class (P : Finset ℂ) (hPne : P.Nonempty)
    (f g : ℂ → ℝ)
    (hinj : ∀ a ∈ P, ∀ b ∈ P, f a = f b → g a = g b → a = b) :
    ∃ S : Finset ℂ, S ⊆ P ∧ S.Nonempty ∧
      (∀ a ∈ S, ∀ b ∈ S, Relation.EqvGen (fun x y => x ∈ P ∧ y ∈ P ∧ (f x = f y ∨ g x = g y)) a b) ∧
      4 * (P.card : ℝ) ^ 2 ≤ (S.card : ℝ) * (((P.image f).card : ℝ) + ((P.image g).card : ℝ)) ^ 2 := by
  classical
  let step : ℂ → ℂ → Prop := fun x y => x ∈ P ∧ y ∈ P ∧ (f x = f y ∨ g x = g y)
  let rel : ℂ → ℂ → Prop := Relation.EqvGen step
  let cls : ℂ → Finset ℂ := fun x => P.filter (fun y => rel x y)
  let Cl : Finset (Finset ℂ) := P.image cls
  have hCl_ne : Cl.Nonempty := hPne.image cls
  have hcls_sub : ∀ S ∈ Cl, S ⊆ P := by
    rintro S hS
    rcases Finset.mem_image.mp hS with ⟨x, _, rfl⟩
    exact Finset.filter_subset _ P
  have hcls_rel : ∀ S ∈ Cl, ∀ a ∈ S, ∀ b ∈ S, rel a b := by
    rintro S hS a ha b hb
    rcases Finset.mem_image.mp hS with ⟨x, _, rfl⟩
    have hxa : rel x a := (Finset.mem_filter.mp ha).2
    have hxb : rel x b := (Finset.mem_filter.mp hb).2
    exact Relation.EqvGen.trans a x b (Relation.EqvGen.symm x a hxa) hxb
  have hcls_ne : ∀ S ∈ Cl, S.Nonempty := by
    rintro S hS
    rcases Finset.mem_image.mp hS with ⟨x, hx, rfl⟩
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, Relation.EqvGen.refl x⟩⟩
  have hCl_disj : (Cl : Set (Finset ℂ)).PairwiseDisjoint id := by
    intro S₁ hS₁ S₂ hS₂ hne
    rw [Function.onFun, id_eq, Finset.disjoint_left]
    intro y hy₁ hy₂
    rcases Finset.mem_image.mp hS₁ with ⟨x₁, _, rfl⟩
    rcases Finset.mem_image.mp hS₂ with ⟨x₂, _, rfl⟩
    have h1 : rel x₁ y := (Finset.mem_filter.mp hy₁).2
    have h2 : rel x₂ y := (Finset.mem_filter.mp hy₂).2
    have h12 : rel x₁ x₂ := Relation.EqvGen.trans x₁ y x₂ h1 (Relation.EqvGen.symm x₂ y h2)
    apply hne
    ext u
    simp only [cls, Finset.mem_filter]
    constructor
    · rintro ⟨hu, h1u⟩
      exact ⟨hu, Relation.EqvGen.trans x₂ x₁ u (Relation.EqvGen.symm x₁ x₂ h12) h1u⟩
    · rintro ⟨hu, h2u⟩
      exact ⟨hu, Relation.EqvGen.trans x₁ x₂ u h12 h2u⟩
  have hsum_P : ∑ S ∈ Cl, S.card = P.card := by
    have hcard_eq : (Cl.biUnion id).card = ∑ S ∈ Cl, S.card := Finset.card_biUnion hCl_disj
    rw [← hcard_eq]
    congr 1
    ext x
    simp only [Finset.mem_biUnion, id_eq]
    constructor
    · rintro ⟨S, hS, hxS⟩
      exact hcls_sub S hS hxS
    · intro hx
      exact ⟨cls x, Finset.mem_image_of_mem cls hx,
        Finset.mem_filter.mpr ⟨hx, Relation.EqvGen.refl x⟩⟩
  have hdisj_f : (Cl : Set (Finset ℂ)).PairwiseDisjoint (fun S => S.image f) := by
    intro S₁ hS₁ S₂ hS₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv₁ hv₂
    rcases Finset.mem_image.mp hv₁ with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hv₂ with ⟨b, hb, hfab⟩
    rcases Finset.mem_image.mp hS₁ with ⟨x₁, _, rfl⟩
    rcases Finset.mem_image.mp hS₂ with ⟨x₂, _, rfl⟩
    have hab : rel a b :=
      Relation.EqvGen.rel a b ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp hb).1,
        Or.inl hfab.symm⟩
    have h12 : rel x₁ x₂ :=
      Relation.EqvGen.trans x₁ a x₂ (Finset.mem_filter.mp ha).2
        (Relation.EqvGen.trans a b x₂ hab (Relation.EqvGen.symm x₂ b (Finset.mem_filter.mp hb).2))
    apply hne
    ext u
    simp only [cls, Finset.mem_filter]
    constructor
    · rintro ⟨hu, h1u⟩
      exact ⟨hu, Relation.EqvGen.trans x₂ x₁ u (Relation.EqvGen.symm x₁ x₂ h12) h1u⟩
    · rintro ⟨hu, h2u⟩
      exact ⟨hu, Relation.EqvGen.trans x₁ x₂ u h12 h2u⟩
  have hdisj_g : (Cl : Set (Finset ℂ)).PairwiseDisjoint (fun S => S.image g) := by
    intro S₁ hS₁ S₂ hS₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv₁ hv₂
    rcases Finset.mem_image.mp hv₁ with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hv₂ with ⟨b, hb, hgab⟩
    rcases Finset.mem_image.mp hS₁ with ⟨x₁, _, rfl⟩
    rcases Finset.mem_image.mp hS₂ with ⟨x₂, _, rfl⟩
    have hab : rel a b :=
      Relation.EqvGen.rel a b ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp hb).1,
        Or.inr hgab.symm⟩
    have h12 : rel x₁ x₂ :=
      Relation.EqvGen.trans x₁ a x₂ (Finset.mem_filter.mp ha).2
        (Relation.EqvGen.trans a b x₂ hab (Relation.EqvGen.symm x₂ b (Finset.mem_filter.mp hb).2))
    apply hne
    ext u
    simp only [cls, Finset.mem_filter]
    constructor
    · rintro ⟨hu, h1u⟩
      exact ⟨hu, Relation.EqvGen.trans x₂ x₁ u (Relation.EqvGen.symm x₁ x₂ h12) h1u⟩
    · rintro ⟨hu, h2u⟩
      exact ⟨hu, Relation.EqvGen.trans x₁ x₂ u h12 h2u⟩
  have hsum_f : ∑ S ∈ Cl, (S.image f).card ≤ (P.image f).card := by
    rw [← Finset.card_biUnion hdisj_f]
    refine Finset.card_le_card ?_
    intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨S, hS, hvS⟩
    rcases Finset.mem_image.mp hvS with ⟨a, ha, rfl⟩
    exact Finset.mem_image_of_mem f (hcls_sub S hS ha)
  have hsum_g : ∑ S ∈ Cl, (S.image g).card ≤ (P.image g).card := by
    rw [← Finset.card_biUnion hdisj_g]
    refine Finset.card_le_card ?_
    intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨S, hS, hvS⟩
    rcases Finset.mem_image.mp hvS with ⟨a, ha, rfl⟩
    exact Finset.mem_image_of_mem g (hcls_sub S hS ha)
  have hprod_le : ∀ S ∈ Cl, S.card ≤ (S.image f).card * (S.image g).card := by
    intro S hS
    rw [← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun a => (f a, g a)) ?_ ?_
    · intro a ha
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem f ha, Finset.mem_image_of_mem g ha⟩
    · intro a ha b hb heq
      have hfeq : f a = f b := congr_arg Prod.fst heq
      have hgeq : g a = g b := congr_arg Prod.snd heq
      exact hinj a (hcls_sub S hS ha) b (hcls_sub S hS hb) hfeq hgeq
  rcases Finset.exists_max_image Cl Finset.card hCl_ne with ⟨Sstar, hSstar_mem, hSstar_max⟩
  refine ⟨Sstar, hcls_sub Sstar hSstar_mem, hcls_ne Sstar hSstar_mem,
    hcls_rel Sstar hSstar_mem, ?_⟩
  have hsqrt_le : ∀ S ∈ Cl,
      2 * Real.sqrt (S.card : ℝ) ≤ ((S.image f).card : ℝ) + ((S.image g).card : ℝ) := by
    intro S hS
    have hprod : (S.card : ℝ) ≤ ((S.image f).card : ℝ) * ((S.image g).card : ℝ) := by
      exact_mod_cast hprod_le S hS
    have hsq : (2 * Real.sqrt (S.card : ℝ)) ^ 2 ≤
        (((S.image f).card : ℝ) + ((S.image g).card : ℝ)) ^ 2 := by
      have h0 : 0 ≤ (S.card : ℝ) := Nat.cast_nonneg _
      have hsq_s : Real.sqrt (S.card : ℝ) ^ 2 = (S.card : ℝ) := Real.sq_sqrt h0
      nlinarith [sq_nonneg (((S.image f).card : ℝ) - ((S.image g).card : ℝ))]
    have hnn1 : 0 ≤ 2 * Real.sqrt (S.card : ℝ) := by positivity
    have hnn2 : 0 ≤ ((S.image f).card : ℝ) + ((S.image g).card : ℝ) := by positivity
    nlinarith
  have hsum_card : (P.card : ℝ) ≤
      Real.sqrt (Sstar.card : ℝ) * ∑ S ∈ Cl, Real.sqrt (S.card : ℝ) := by
    have hP_eq : (P.card : ℝ) = ∑ S ∈ Cl, (S.card : ℝ) := by exact_mod_cast hsum_P.symm
    rw [hP_eq, Finset.mul_sum]
    refine Finset.sum_le_sum (fun S hS => ?_)
    have hle : Real.sqrt (S.card : ℝ) ≤ Real.sqrt (Sstar.card : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hSstar_max S hS)
    calc (S.card : ℝ) = Real.sqrt (S.card : ℝ) * Real.sqrt (S.card : ℝ) :=
          (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm
      _ ≤ Real.sqrt (Sstar.card : ℝ) * Real.sqrt (S.card : ℝ) :=
          mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _)
  have hsum_sqrt : 2 * ∑ S ∈ Cl, Real.sqrt (S.card : ℝ) ≤
      ((P.image f).card : ℝ) + ((P.image g).card : ℝ) := by
    rw [Finset.mul_sum]
    calc ∑ S ∈ Cl, 2 * Real.sqrt (S.card : ℝ)
        ≤ ∑ S ∈ Cl, (((S.image f).card : ℝ) + ((S.image g).card : ℝ)) :=
          Finset.sum_le_sum hsqrt_le
      _ = (∑ S ∈ Cl, ((S.image f).card : ℝ)) + (∑ S ∈ Cl, ((S.image g).card : ℝ)) :=
          Finset.sum_add_distrib
      _ ≤ ((P.image f).card : ℝ) + ((P.image g).card : ℝ) := by
          have hf_r : (∑ S ∈ Cl, ((S.image f).card : ℝ)) ≤ ((P.image f).card : ℝ) := by
            exact_mod_cast hsum_f
          have hg_r : (∑ S ∈ Cl, ((S.image g).card : ℝ)) ≤ ((P.image g).card : ℝ) := by
            exact_mod_cast hsum_g
          linarith
  have hlin : 2 * (P.card : ℝ) ≤
      Real.sqrt (Sstar.card : ℝ) * (((P.image f).card : ℝ) + ((P.image g).card : ℝ)) := by
    calc 2 * (P.card : ℝ)
        ≤ 2 * (Real.sqrt (Sstar.card : ℝ) * ∑ S ∈ Cl, Real.sqrt (S.card : ℝ)) := by linarith
      _ = Real.sqrt (Sstar.card : ℝ) * (2 * ∑ S ∈ Cl, Real.sqrt (S.card : ℝ)) := by ring
      _ ≤ Real.sqrt (Sstar.card : ℝ) * (((P.image f).card : ℝ) + ((P.image g).card : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_sqrt (Real.sqrt_nonneg _)
  have hnn : 0 ≤ 2 * (P.card : ℝ) := by positivity
  have hsq_s : Real.sqrt (Sstar.card : ℝ) ^ 2 = (Sstar.card : ℝ) :=
    Real.sq_sqrt (Nat.cast_nonneg _)
  nlinarith

private lemma card_gt_of_bounds {C1 C2 C3 L Pcard Scard Fcard Gcard Hcard : ℝ}
    (hC1 : 0 < C1) (hC2 : 0 < C2) (hL : 0 < L)
    (hL_big : C3 * C2 ^ 2 / (4 * C1 ^ 2) < L)
    (hP : C1 * L ^ 2 ≤ Pcard)
    (hFG : Fcard + Gcard ≤ C2 * L)
    (hFnn : 0 ≤ Fcard) (hGnn : 0 ≤ Gcard) (hSnn : 0 ≤ Scard)
    (hS : 4 * Pcard ^ 2 ≤ Scard * (Fcard + Gcard) ^ 2)
    (hH : Hcard ≤ C3 * L) :
    Hcard < Scard := by
  have h1_sq : (C1 * L ^ 2) ^ 2 ≤ Pcard ^ 2 :=
    pow_le_pow_left₀ (by positivity) hP 2
  have h2_sq : (Fcard + Gcard) ^ 2 ≤ (C2 * L) ^ 2 :=
    pow_le_pow_left₀ (by linarith) hFG 2
  have hS_lb : 4 * (C1 * L ^ 2) ^ 2 ≤ Scard * (C2 * L) ^ 2 := by
    calc 4 * (C1 * L ^ 2) ^ 2 ≤ 4 * Pcard ^ 2 := by linarith
      _ ≤ Scard * (Fcard + Gcard) ^ 2 := hS
      _ ≤ Scard * (C2 * L) ^ 2 := mul_le_mul_of_nonneg_left h2_sq hSnn
  have h4C1 : 0 < 4 * C1 ^ 2 := by positivity
  have hmul : C3 * C2 ^ 2 < L * (4 * C1 ^ 2) := (div_lt_iff₀ h4C1).mp hL_big
  have hL3 : 0 < L ^ 3 := by positivity
  have h1_lt : C3 * L * (C2 * L) ^ 2 < 4 * (C1 * L ^ 2) ^ 2 := by
    calc C3 * L * (C2 * L) ^ 2 = (C3 * C2 ^ 2) * L ^ 3 := by ring
      _ < (L * (4 * C1 ^ 2)) * L ^ 3 := mul_lt_mul_of_pos_right hmul hL3
      _ = 4 * (C1 * L ^ 2) ^ 2 := by ring
  have hC2L : 0 < (C2 * L) ^ 2 := by positivity
  have hS_gt : C3 * L < Scard := by
    by_contra hle
    push Not at hle
    have := mul_le_mul_of_nonneg_right hle hC2L.le
    linarith
  linarith

private lemma rat_trace_of_quad {n : ℕ} {z : ℂ} (hz : ‖z‖ ^ 2 = n) (him : z.im ≠ 0)
    (hz0 : z ≠ 0) {r₁ r₂ r₃ : ℚ}
    (hne : ((r₁ : ℝ) : ℂ) + ((r₂ : ℝ) : ℂ) * z⁻¹ ≠ 0)
    (hmul : z ^ 2 * (((r₁ : ℝ) : ℂ) + ((r₂ : ℝ) : ℂ) * z⁻¹) = ((r₃ : ℝ) : ℂ)) :
    ∃ q : ℚ, (q : ℝ) = 2 * z.re := by
  have hquad : ((r₁ : ℝ) : ℂ) * z ^ 2 + ((r₂ : ℝ) : ℂ) * z = ((r₃ : ℝ) : ℂ) := by
    have hz2inv : z ^ 2 * z⁻¹ = z := by
      rw [sq, mul_assoc, mul_inv_cancel₀ hz0, mul_one]
    calc ((r₁ : ℝ) : ℂ) * z ^ 2 + ((r₂ : ℝ) : ℂ) * z
        = z ^ 2 * (((r₁ : ℝ) : ℂ) + ((r₂ : ℝ) : ℂ) * z⁻¹) := by
          rw [mul_add]
          have : z ^ 2 * (((r₂ : ℝ) : ℂ) * z⁻¹) = ((r₂ : ℝ) : ℂ) * (z ^ 2 * z⁻¹) := by ring
          rw [this, hz2inv]
          ring
      _ = ((r₃ : ℝ) : ℂ) := hmul
  have hr₁_ne : (r₁ : ℝ) ≠ 0 := by
    intro hr10
    rw [hr10, Complex.ofReal_zero, zero_mul, zero_add] at hquad
    have hr2_ne : (r₂ : ℝ) ≠ 0 := by
      intro hr20
      apply hne
      rw [hr10, hr20]
      simp
    have him_q := congr_arg Complex.im hquad
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at him_q
    rcases mul_eq_zero.mp him_q with h0 | h0
    · exact hr2_ne h0
    · exact him h0
  have hz_sq : z ^ 2 = ((2 * z.re : ℝ) : ℂ) * z - (n : ℂ) := by
    have hsqn : z.re ^ 2 + z.im ^ 2 = (n : ℝ) := by
      have hcsq := Complex.sq_norm z
      rw [Complex.normSq_apply] at hcsq
      linarith
    apply Complex.ext
    · simp only [sq, Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.natCast_re, zero_mul, sub_zero]
      nlinarith
    · simp only [sq, Complex.mul_im, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.natCast_im, zero_mul, add_zero, sub_zero]
      ring
  rw [hz_sq] at hquad
  have him_q := congr_arg Complex.im hquad
  simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.natCast_re, Complex.natCast_im, zero_mul, mul_zero, add_zero, sub_zero] at him_q
  have hlin_im : ((r₁ : ℝ) * (2 * z.re) + (r₂ : ℝ)) * z.im = 0 := by linarith
  rcases mul_eq_zero.mp hlin_im with h0 | h0
  · refine ⟨-r₂ / r₁, ?_⟩
    push_cast
    rw [div_eq_iff hr₁_ne]
    linarith
  · exact absurd h0 him

end OMA.P_mo_295430_R1_H2_R1_H1_R1_H3

theorem OMA.solution : OMA.R_mo_295430_R1_H2_R1_H1_R1.H3 := by
  open OMA.S_mo_295430 OMA.P_mo_295430_R1_H2_R1_H1_R1_H3 Set MeasureTheory Filter in
  intro n z hn hz hc him hvol hdisj hsep hzero hper hloc hB
  have h1 : (1 : ℝ) < ‖z‖ := norm_z_gt_one hn hz
  have hz0 : z ≠ 0 := z_ne_zero hn hz
  rcases hloc with ⟨r, hr, hloc⟩
  rcases hB 1 zero_lt_one with ⟨K₁, hK₁⟩
  have htend_pow : Tendsto (fun j : ℕ => r * ‖z‖ ^ j) atTop atTop :=
    Tendsto.const_mul_atTop hr (tendsto_pow_atTop_atTop_of_one_lt h1)
  rcases (tendsto_atTop.mp htend_pow ((n : ℝ) + 3)).exists_forall_of_atTop with ⟨K₂, hK₂⟩
  let k : ℕ := max (max K₁ K₂) 1
  have hk_K₁ : K₁ ≤ k := le_trans (le_max_left K₁ K₂) (le_max_left _ 1)
  have hk_K₂ : K₂ ≤ k := le_trans (le_max_right K₁ K₂) (le_max_left _ 1)
  have hk1 : 1 ≤ k := le_max_right _ 1
  have hrat_k : ∀ j : ℕ, k ≤ j → ∀ y₁ ∈ integers n z, ∀ y₂ ∈ integers n z,
      (z ^ j * y₁).im = (z ^ j * y₂).im → ∃ q : ℚ, ((q : ℝ) : ℂ) = z ^ j * (y₁ - y₂) := by
    intro j hj y₁ hy₁ y₂ hy₂ heq
    have hj1 : 1 ≤ j := le_trans hk1 hj
    have hj_rad : (n : ℝ) + 2 < r * ‖z‖ ^ j := by
      have := hK₂ j (le_trans hk_K₂ hj)
      linarith
    exact same_im_rational hn hz hvol hdisj hzero hper hloc hj1 hj_rad hy₁ hy₂ heq
  have hsep_k : ∀ j : ℕ, k ≤ j → ∀ y₁ ∈ integers n z, ∀ y₂ ∈ integers n z,
      (z ^ j * y₁).im ≠ (z ^ j * y₂).im → (1 : ℝ) < |(z ^ j * (y₁ - y₂)).im| :=
    fun j hj => hK₁ j (le_trans hk_K₁ hj)
  have hcomp_tile : IsCompact (tile n z) := tile_isCompact hn hz
  rcases hcomp_tile.isBounded.subset_closedBall (0 : ℂ) with ⟨R₀, hR₀⟩
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hR_bound : ∀ t ∈ tile n z, ‖t‖ ≤ R := by
    intro t ht
    have hmem : t ∈ Metric.closedBall (0 : ℂ) R₀ := hR₀ ht
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact le_trans hmem (le_max_left R₀ 1)
  let Rk : ℝ := R * ‖z‖ ^ k
  have hRk_pos : 0 < Rk := mul_pos hR_pos (pow_pos (by linarith) k)
  let T_k : Set ℂ := (fun t => z ^ k * t) '' tile n z
  have hTk_comp : IsCompact T_k :=
    hcomp_tile.image (continuous_const.mul continuous_id)
  have hTk_lt_top : volume T_k < ⊤ := hTk_comp.measure_lt_top
  let V : ℝ := (volume T_k).toReal + 1
  have hV_pos : 0 < V := by
    have : 0 ≤ (volume T_k).toReal := ENNReal.toReal_nonneg
    dsimp only [V]; linarith
  rcases hsep with ⟨δ, hδ, hδ_sep⟩
  -- Choose L large enough so that S*.card > C_L.card
  let C1 : ℝ := 1 / (4 * V)
  have hC1_pos : 0 < C1 := by positivity
  let C2 : ℝ := 2 + 2 * ‖z‖ + 10
  have hC2_pos : 0 < C2 := by positivity
  let C3 : ℝ := 2 * ‖z‖ ^ 2 + 5
  have hC3_pos : 0 < C3 := by positivity
  let L : ℝ := max (max (2 * Rk + 1) 1) (C3 * C2 ^ 2 / (4 * C1 ^ 2) + 1)
  have hL_ge1 : 1 ≤ L := le_trans (le_max_right _ 1) (le_max_left _ _)
  have hL_pos : 0 < L := by linarith
  have hL_2Rk : 2 * Rk + 1 ≤ L := le_trans (le_max_left _ 1) (le_max_left _ _)
  have hL_big : C3 * C2 ^ 2 / (4 * C1 ^ 2) < L := by
    have : C3 * C2 ^ 2 / (4 * C1 ^ 2) + 1 ≤ L := le_max_right _ _
    linarith
  let W' : Set ℂ := (fun y => z ^ k * y) '' integers n z
  let Pset : Set ℂ := {w | w ∈ W' ∧ ‖w‖ ≤ L}
  have hP_fin : Pset.Finite := by
    have hP_sub : Pset ⊆ Metric.closedBall (0 : ℂ) L := by
      rintro w ⟨_, hwL⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hwL
    have hP_sep : ∀ w₁ ∈ Pset, ∀ w₂ ∈ Pset, w₁ ≠ w₂ → δ ≤ ‖w₁ - w₂‖ := by
      rintro w₁ ⟨⟨y₁, hy₁, rfl⟩, _⟩ w₂ ⟨⟨y₂, hy₂, rfl⟩, _⟩ hne
      have hyne : y₁ ≠ y₂ := fun h => hne (by rw [h])
      have hdy := hδ_sep y₁ hy₁ y₂ hy₂ hyne
      have hpow1 : (1 : ℝ) ≤ ‖z‖ ^ k := one_le_pow₀ h1.le
      calc δ = 1 * δ := by ring
        _ ≤ ‖z‖ ^ k * ‖y₁ - y₂‖ := mul_le_mul hpow1 hdy hδ.le (by positivity)
        _ = ‖z ^ k‖ * ‖y₁ - y₂‖ := by rw [norm_pow]
        _ = ‖z ^ k * (y₁ - y₂)‖ := (norm_mul _ _).symm
        _ = ‖z ^ k * y₁ - z ^ k * y₂‖ := by ring_nf
    have hcov : Metric.closedBall (0 : ℂ) L ⊆
        ⋃ c ∈ Metric.closedBall (0 : ℂ) L, Metric.ball c (δ / 2) := by
      intro c hc
      exact mem_biUnion hc (Metric.mem_ball_self (by linarith))
    rcases (isCompact_closedBall (0 : ℂ) L).elim_finite_subcover_image
        (fun c _ => Metric.isOpen_ball) hcov with ⟨C, _, hCfin, hCcov⟩
    have hchoice : ∀ w : Pset, ∃ c : C, w.1 ∈ Metric.ball c.1 (δ / 2) := by
      intro w
      have hw : w.1 ∈ ⋃ c ∈ C, Metric.ball c (δ / 2) := hCcov (hP_sub w.2)
      rcases mem_iUnion₂.mp hw with ⟨c, hc, hball⟩
      exact ⟨⟨c, hc⟩, hball⟩
    let fn : Pset → C := fun w => Classical.choose (hchoice w)
    have hfn_inj : Function.Injective fn := by
      intro w₁ w₂ hfeq
      by_contra hne
      have h1_ball : w₁.1 ∈ Metric.ball (fn w₁).1 (δ / 2) := Classical.choose_spec (hchoice w₁)
      have h2_ball : w₂.1 ∈ Metric.ball (fn w₁).1 (δ / 2) := by
        rw [hfeq]
        exact Classical.choose_spec (hchoice w₂)
      have hlt : dist w₁.1 w₂.1 < δ := by
        calc dist w₁.1 w₂.1 ≤ dist w₁.1 (fn w₁).1 + dist (fn w₁).1 w₂.1 := dist_triangle _ _ _
          _ = dist w₁.1 (fn w₁).1 + dist w₂.1 (fn w₁).1 := by rw [dist_comm (fn w₁).1 w₂.1]
          _ < δ / 2 + δ / 2 := add_lt_add (Metric.mem_ball.mp h1_ball) (Metric.mem_ball.mp h2_ball)
          _ = δ := by ring
      rw [dist_eq_norm] at hlt
      have hge := hP_sep w₁.1 w₁.2 w₂.1 w₂.2 (fun h => hne (Subtype.ext h))
      linarith
    have : Finite C := hCfin.to_subtype
    exact Set.finite_coe_iff.mp (Finite.of_injective fn hfn_inj)
  let P : Finset ℂ := hP_fin.toFinset
  have hP_mem : ∀ w : ℂ, w ∈ P ↔ w ∈ W' ∧ ‖w‖ ≤ L := fun w => by
    simp [P, Pset]
  -- Lower bound on P.card via covering of the square [-s, s]^2
  let s : ℝ := (L - Rk) / 2
  have hs_pos : 0 < s := by dsimp only [s]; linarith
  let Q : Set ℂ := Complex.equivRealProd ⁻¹' (Icc (-s) s ×ˢ Icc (-s) s)
  have hQ_sub : Q ⊆ ⋃ w ∈ P, (fun t => w + t) '' T_k := by
    intro x hx
    rw [mem_preimage, mem_prod, mem_Icc, mem_Icc] at hx
    have hx_norm : ‖x‖ ≤ L - Rk := by
      have hle := Complex.norm_le_abs_re_add_abs_im x
      have hre : |x.re| ≤ s := abs_le.mpr hx.1
      have him_x : |x.im| ≤ s := abs_le.mpr hx.2
      dsimp only [s] at hre him_x
      linarith
    rcases hc ((z ^ k)⁻¹ * x) with ⟨y, hy, ht⟩
    have hzk_ne : z ^ k ≠ 0 := pow_ne_zero k hz0
    let t : ℂ := (z ^ k)⁻¹ * x - y
    have htx : x = z ^ k * y + z ^ k * t := by
      dsimp only [t]
      calc x = z ^ k * ((z ^ k)⁻¹ * x) := by rw [← mul_assoc, mul_inv_cancel₀ hzk_ne, one_mul]
        _ = z ^ k * y + z ^ k * ((z ^ k)⁻¹ * x - y) := by ring
    have hw_norm : ‖z ^ k * y‖ ≤ L := by
      have hzt : ‖z ^ k * t‖ ≤ Rk := by
        rw [norm_mul, norm_pow]
        have htR : ‖t‖ ≤ R := hR_bound t ht
        dsimp only [Rk]
        nlinarith [pow_nonneg (norm_nonneg z) k]
      have htri : ‖z ^ k * y‖ ≤ ‖x‖ + ‖z ^ k * t‖ := by
        have : z ^ k * y = x - z ^ k * t := by rw [htx]; ring
        rw [this]
        exact norm_sub_le _ _
      linarith
    refine mem_iUnion₂.mpr ⟨z ^ k * y, (hP_mem _).mpr ⟨⟨y, hy, rfl⟩, hw_norm⟩,
      z ^ k * t, ⟨t, ht, rfl⟩, htx.symm⟩
  have hQ_vol : volume Q = ENNReal.ofReal ((L - Rk) ^ 2) := by
    have hmp := Complex.volume_preserving_equiv_real_prod
    have hmeas : MeasurableSet (Icc (-s) s ×ˢ Icc (-s) s) :=
      measurableSet_Icc.prod measurableSet_Icc
    have h1_vol : volume Q = volume (Icc (-s) s ×ˢ Icc (-s) s) := by
      change volume (Complex.measurableEquivRealProd ⁻¹' (Icc (-s) s ×ˢ Icc (-s) s)) = _
      exact hmp.measure_preimage hmeas.nullMeasurableSet
    rw [h1_vol, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    have h2s : s - -s = L - Rk := by dsimp only [s]; ring
    rw [h2s, ← ENNReal.ofReal_mul (by linarith), sq]
  have hvol_le : volume Q ≤ (P.card : ENNReal) * volume T_k := by
    calc volume Q
        ≤ volume (⋃ w ∈ P, (fun t => w + t) '' T_k) := measure_mono hQ_sub
      _ ≤ ∑ w ∈ P, volume ((fun t => w + t) '' T_k) := measure_biUnion_finset_le P _
      _ = ∑ _w ∈ P, volume T_k := by
          refine Finset.sum_congr rfl (fun w _ => ?_)
          have himg : (fun t => w + t) '' T_k = (fun t => -w + t) ⁻¹' T_k := by
            ext u
            simp only [mem_image, mem_preimage]
            constructor
            · rintro ⟨t, ht, rfl⟩; simpa using ht
            · intro hu; exact ⟨-w + u, hu, by ring⟩
          rw [himg, measure_preimage_add]
      _ = (P.card : ENNReal) * volume T_k := by simp
  have hP_card_lb : C1 * L ^ 2 ≤ (P.card : ℝ) := by
    have hfin : (P.card : ENNReal) * volume T_k ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top P.card) hTk_lt_top.ne
    have hto := ENNReal.toReal_mono hfin hvol_le
    rw [hQ_vol, ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_mul,
      ENNReal.toReal_natCast] at hto
    have hLR : L / 2 ≤ L - Rk := by linarith
    have hsq : L ^ 2 / 4 ≤ (L - Rk) ^ 2 := by nlinarith
    have hleV : (P.card : ℝ) * (volume T_k).toReal ≤ (P.card : ℝ) * V := by
      have : (volume T_k).toReal ≤ V := by dsimp only [V]; linarith
      exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
    have h4 : L ^ 2 / 4 ≤ (P.card : ℝ) * V := by linarith
    dsimp only [C1]
    have hdiv : L ^ 2 / (4 * V) ≤ (P.card : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    calc 1 / (4 * V) * L ^ 2 = L ^ 2 / (4 * V) := by ring
      _ ≤ (P.card : ℝ) := hdiv
  have hP_ne : P.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, Finset.card_empty, Nat.cast_zero] at hP_card_lb
    have : 0 < C1 * L ^ 2 := by positivity
    linarith
  -- Upper bounds on the 3 line families
  let f : ℂ → ℝ := fun w => w.im
  let g : ℂ → ℝ := fun w => (z * w).im
  let h : ℂ → ℝ := fun w => (z ^ 2 * w).im
  have hf_card : ((P.image f).card : ℝ) ≤ 2 * L + 5 := by
    refine separated_card_le (P.image f) L hL_pos.le ?_ ?_
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨w, hw, rfl⟩
      exact le_trans (Complex.abs_im_le_norm w) ((hP_mem w).mp hw).2
    · intro x hx y hy hxy
      rcases Finset.mem_image.mp hx with ⟨w₁, hw₁, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨w₂, hw₂, rfl⟩
      rcases ((hP_mem w₁).mp hw₁).1 with ⟨y₁, hy₁, rfl⟩
      rcases ((hP_mem w₂).mp hw₂).1 with ⟨y₂, hy₂, rfl⟩
      have hsub : f (z ^ k * y₁) - f (z ^ k * y₂) = (z ^ k * (y₁ - y₂)).im := by
        dsimp only [f]; rw [mul_sub, Complex.sub_im]
      rw [hsub]
      exact hsep_k k le_rfl y₁ hy₁ y₂ hy₂ hxy
  have hg_card : ((P.image g).card : ℝ) ≤ 2 * (‖z‖ * L) + 5 := by
    refine separated_card_le (P.image g) (‖z‖ * L) (by positivity) ?_ ?_
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨w, hw, rfl⟩
      calc |(z * w).im| ≤ ‖z * w‖ := Complex.abs_im_le_norm _
        _ = ‖z‖ * ‖w‖ := norm_mul z w
        _ ≤ ‖z‖ * L := mul_le_mul_of_nonneg_left ((hP_mem w).mp hw).2 (norm_nonneg z)
    · intro x hx y hy hxy
      rcases Finset.mem_image.mp hx with ⟨w₁, hw₁, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨w₂, hw₂, rfl⟩
      rcases ((hP_mem w₁).mp hw₁).1 with ⟨y₁, hy₁, rfl⟩
      rcases ((hP_mem w₂).mp hw₂).1 with ⟨y₂, hy₂, rfl⟩
      have h1_eq : z * (z ^ k * y₁) = z ^ (k + 1) * y₁ := by rw [pow_succ']; ring
      have h2_eq : z * (z ^ k * y₂) = z ^ (k + 1) * y₂ := by rw [pow_succ']; ring
      have hsub : g (z ^ k * y₁) - g (z ^ k * y₂) = (z ^ (k + 1) * (y₁ - y₂)).im := by
        dsimp only [g]; rw [h1_eq, h2_eq, mul_sub, Complex.sub_im]
      rw [hsub]
      apply hsep_k (k + 1) (Nat.le_succ k) y₁ hy₁ y₂ hy₂
      rw [← h1_eq, ← h2_eq]
      exact hxy
  have hh_card : ((P.image h).card : ℝ) ≤ 2 * (‖z‖ ^ 2 * L) + 5 := by
    refine separated_card_le (P.image h) (‖z‖ ^ 2 * L) (by positivity) ?_ ?_
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨w, hw, rfl⟩
      calc |(z ^ 2 * w).im| ≤ ‖z ^ 2 * w‖ := Complex.abs_im_le_norm _
        _ = ‖z‖ ^ 2 * ‖w‖ := by rw [norm_mul, norm_pow]
        _ ≤ ‖z‖ ^ 2 * L := mul_le_mul_of_nonneg_left ((hP_mem w).mp hw).2 (sq_nonneg _)
    · intro x hx y hy hxy
      rcases Finset.mem_image.mp hx with ⟨w₁, hw₁, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨w₂, hw₂, rfl⟩
      rcases ((hP_mem w₁).mp hw₁).1 with ⟨y₁, hy₁, rfl⟩
      rcases ((hP_mem w₂).mp hw₂).1 with ⟨y₂, hy₂, rfl⟩
      have h1_eq : z ^ 2 * (z ^ k * y₁) = z ^ (k + 2) * y₁ := by
        rw [← mul_assoc, ← pow_add, add_comm]
      have h2_eq : z ^ 2 * (z ^ k * y₂) = z ^ (k + 2) * y₂ := by
        rw [← mul_assoc, ← pow_add, add_comm]
      have hsub : h (z ^ k * y₁) - h (z ^ k * y₂) = (z ^ (k + 2) * (y₁ - y₂)).im := by
        dsimp only [h]; rw [h1_eq, h2_eq, mul_sub, Complex.sub_im]
      rw [hsub]
      apply hsep_k (k + 2) (by omega) y₁ hy₁ y₂ hy₂
      rw [← h1_eq, ← h2_eq]
      exact hxy
  have hfg_inj : ∀ a ∈ P, ∀ b ∈ P, f a = f b → g a = g b → a = b := by
    intro a _ b _ hf_eq hg_eq
    have him_ab : a.im = b.im := hf_eq
    have hzim_ab : z.re * a.im + z.im * a.re = z.re * b.im + z.im * b.re := by
      simpa [g, Complex.mul_im] using hg_eq
    have hre_ab : a.re = b.re := by
      rw [him_ab] at hzim_ab
      have : z.im * (a.re - b.re) = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 him
      · linarith
    exact Complex.ext hre_ab him_ab
  rcases exists_large_eqv_class P hP_ne f g hfg_inj with ⟨S, hS_sub, _hS_ne, hS_rel, hS_card⟩
  have hfg_sum : ((P.image f).card : ℝ) + ((P.image g).card : ℝ) ≤ C2 * L := by
    dsimp only [C2]
    nlinarith
  have hh_bound : ((P.image h).card : ℝ) ≤ C3 * L := by
    dsimp only [C3]
    nlinarith
  have hS_gt_h : (S.image h).card < S.card := by
    have hS_im_le : ((S.image h).card : ℝ) ≤ C3 * L := by
      have hsub_le : ((S.image h).card : ℝ) ≤ ((P.image h).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card (Finset.image_subset_image hS_sub))
      exact le_trans hsub_le hh_bound
    have hlt_r : ((S.image h).card : ℝ) < (S.card : ℝ) :=
      card_gt_of_bounds hC1_pos hC2_pos hL_pos hL_big hP_card_lb hfg_sum
        (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hS_card hS_im_le
    exact Nat.cast_lt.mp hlt_r
  rcases Finset.exists_ne_map_eq_of_card_image_lt hS_gt_h with ⟨w₁, hw₁, w₂, hw₂, hwne, hheq⟩
  -- Express w₁ - w₂ via EqvGen induction as r₁ + r₂ * z⁻¹
  have hdiff_eqv : ∀ a b : ℂ,
      Relation.EqvGen (fun x y => x ∈ P ∧ y ∈ P ∧ (f x = f y ∨ g x = g y)) a b →
      ∃ r₁ r₂ : ℚ, a - b = ((r₁ : ℝ) : ℂ) + ((r₂ : ℝ) : ℂ) * z⁻¹ := by
    intro a b hrel
    induction hrel with
    | rel x y hxy =>
      rcases hxy with ⟨hxP, hyP, hfg⟩
      rcases ((hP_mem x).mp hxP).1 with ⟨u₁, hu₁, rfl⟩
      rcases ((hP_mem y).mp hyP).1 with ⟨u₂, hu₂, rfl⟩
      rcases hfg with hfeq | hgeq
      · rcases hrat_k k le_rfl u₁ hu₁ u₂ hu₂ hfeq with ⟨r₁, hr₁⟩
        refine ⟨r₁, 0, ?_⟩
        rw [← mul_sub, ← hr₁]
        simp
      · have h1_eq : z * (z ^ k * u₁) = z ^ (k + 1) * u₁ := by rw [pow_succ']; ring
        have h2_eq : z * (z ^ k * u₂) = z ^ (k + 1) * u₂ := by rw [pow_succ']; ring
        have hgeq' : (z ^ (k + 1) * u₁).im = (z ^ (k + 1) * u₂).im := by
          rw [← h1_eq, ← h2_eq]
          exact hgeq
        rcases hrat_k (k + 1) (Nat.le_succ k) u₁ hu₁ u₂ hu₂ hgeq' with ⟨r₂, hr₂⟩
        refine ⟨0, r₂, ?_⟩
        have hmul : z * (z ^ k * u₁ - z ^ k * u₂) = ((r₂ : ℝ) : ℂ) := by
          rw [hr₂]
          rw [pow_succ']
          ring
        calc z ^ k * u₁ - z ^ k * u₂
            = z⁻¹ * (z * (z ^ k * u₁ - z ^ k * u₂)) := by
              rw [← mul_assoc, inv_mul_cancel₀ hz0, one_mul]
          _ = z⁻¹ * ((r₂ : ℝ) : ℂ) := by rw [hmul]
          _ = ((0 : ℚ) : ℝ) + ((r₂ : ℝ) : ℂ) * z⁻¹ := by simp [mul_comm]
    | refl x =>
      exact ⟨0, 0, by simp⟩
    | symm x y _ ih =>
      rcases ih with ⟨r₁, r₂, hxy⟩
      refine ⟨-r₁, -r₂, ?_⟩
      simp only [Rat.cast_neg, Complex.ofReal_neg]
      have : y - x = -(x - y) := by ring
      rw [this, hxy]
      ring
    | trans x y w _ _ ih1 ih2 =>
      rcases ih1 with ⟨r₁, r₂, h1⟩
      rcases ih2 with ⟨s₁, s₂, h2⟩
      refine ⟨r₁ + s₁, r₂ + s₂, ?_⟩
      simp only [Rat.cast_add, Complex.ofReal_add]
      have : x - w = (x - y) + (y - w) := by ring
      rw [this, h1, h2]
      ring
  rcases hdiff_eqv w₁ w₂ (hS_rel w₁ hw₁ w₂ hw₂) with ⟨r₁, r₂, hdiff12⟩
  -- Also w₁, w₂ have the same h-value, so z^2 * (w₁ - w₂) = r₃ ∈ ℚ
  rcases ((hP_mem w₁).mp (hS_sub hw₁)).1 with ⟨u₁, hu₁, rfl⟩
  rcases ((hP_mem w₂).mp (hS_sub hw₂)).1 with ⟨u₂, hu₂, rfl⟩
  have h1_eq : z ^ 2 * (z ^ k * u₁) = z ^ (k + 2) * u₁ := by
    rw [← mul_assoc, ← pow_add, add_comm]
  have h2_eq : z ^ 2 * (z ^ k * u₂) = z ^ (k + 2) * u₂ := by
    rw [← mul_assoc, ← pow_add, add_comm]
  have hheq' : (z ^ (k + 2) * u₁).im = (z ^ (k + 2) * u₂).im := by
    rw [← h1_eq, ← h2_eq]
    exact hheq
  rcases hrat_k (k + 2) (by omega) u₁ hu₁ u₂ hu₂ hheq' with ⟨r₃, hr₃⟩
  have hne : ((r₁ : ℝ) : ℂ) + ((r₂ : ℝ) : ℂ) * z⁻¹ ≠ 0 := by
    rw [← hdiff12]
    exact sub_ne_zero.mpr hwne
  have hmul : z ^ 2 * (((r₁ : ℝ) : ℂ) + ((r₂ : ℝ) : ℂ) * z⁻¹) = ((r₃ : ℝ) : ℂ) := by
    rw [← hdiff12, hr₃, ← mul_sub, ← mul_assoc, ← pow_add, add_comm]
  exact rat_trace_of_quad hz him hz0 hne hmul
