import OMAReductions.R_mo_295430_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_295430_R1_H2_R1_H1_R1_H1

open OMA.S_mo_295430 Set MeasureTheory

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

private lemma tsum_split {f : ℕ → ℂ} (hf : Summable f) :
    ∀ m : ℕ, ∑' j : ℕ, f j = (∑ j ∈ Finset.range m, f j) + ∑' j : ℕ, f (j + m)
  | 0 => by simp
  | m + 1 => by
    rw [tsum_split hf m, Finset.sum_range_succ, add_assoc]
    congr 1
    have hshift : Summable (fun j : ℕ => f (j + m)) :=
      hf.comp_injective (add_left_injective m)
    have h0 := hshift.tsum_eq_zero_add
    simpa [Nat.zero_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h0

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

private lemma tile_mul_z_pow {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n) :
    ∀ k : ℕ, (fun t => z ^ k * t) '' tile n z =
      ⋃ a ∈ words n z k, (fun t => a + t) '' tile n z
  | 0 => by
    ext x
    simp [words]
  | k + 1 => by
    have ih := tile_mul_z_pow hn hz k
    have hmul : (fun t => z ^ (k + 1) * t) '' tile n z =
        (fun u => z * u) '' ((fun t => z ^ k * t) '' tile n z) := by
      ext x
      simp only [mem_image]
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨z ^ k * t, ⟨t, ht, rfl⟩, by rw [pow_succ']; ring⟩
      · rintro ⟨u, ⟨t, ht, rfl⟩, rfl⟩
        exact ⟨t, ht, by rw [pow_succ']; ring⟩
    rw [hmul, ih]
    ext x
    simp only [mem_image, mem_iUnion]
    constructor
    · rintro ⟨u, ⟨a, ha, t, ht, rfl⟩, rfl⟩
      have hzt : z * t ∈ (fun s => z * s) '' tile n z := ⟨t, ht, rfl⟩
      rw [tile_mul_z hn hz] at hzt
      rcases mem_iUnion.mp hzt with ⟨d, t', ht', hdt⟩
      dsimp only at hdt
      refine ⟨z * a + (d.val : ℂ), ⟨a, ha, d.val, d.isLt, rfl⟩, t', ht', ?_⟩
      calc (z * a + (d.val : ℂ)) + t' = z * a + ((d.val : ℂ) + t') := by ring
        _ = z * a + z * t := by rw [hdt]
        _ = z * (a + t) := by ring
    · rintro ⟨w, hw, t', ht', rfl⟩
      rcases hw with ⟨a, ha, d, hd, rfl⟩
      have hdt : (d : ℂ) + t' ∈ ⋃ c : Fin n, (fun s => (c.val : ℂ) + s) '' tile n z :=
        mem_iUnion.mpr ⟨⟨d, hd⟩, t', ht', rfl⟩
      rw [← tile_mul_z hn hz] at hdt
      rcases hdt with ⟨t, ht, hzt⟩
      dsimp only at hzt
      refine ⟨a + t, ⟨a, ha, t, ht, rfl⟩, ?_⟩
      calc z * (a + t) = z * a + z * t := by ring
        _ = z * a + ((d : ℂ) + t') := by rw [hzt]
        _ = z * a + (d : ℂ) + t' := by ring

private lemma words_finite (n : ℕ) (z : ℂ) : ∀ k : ℕ, (words n z k).Finite
  | 0 => Set.finite_singleton 0
  | k + 1 => by
    have hsub : words n z (k + 1) =
        ⋃ d : Fin n, (fun y => z * y + (d.val : ℂ)) '' words n z k := by
      ext x
      simp only [words, mem_setOf_eq, mem_iUnion, mem_image]
      constructor
      · rintro ⟨y, hy, d, hd, rfl⟩
        exact ⟨⟨d, hd⟩, y, hy, rfl⟩
      · rintro ⟨d, y, hy, rfl⟩
        exact ⟨y, hy, d.val, d.isLt, rfl⟩
    rw [hsub]
    exact Set.finite_iUnion fun _ => (words_finite n z k).image _

private lemma add_word_mem_integers {n : ℕ} {z : ℂ} {y : ℂ} (hy : y ∈ integers n z) :
    ∀ {k : ℕ} {a : ℂ}, a ∈ words n z k → z ^ k * y + a ∈ integers n z
  | 0, a, ha => by
    simp only [words, mem_singleton_iff] at ha
    simpa [ha] using hy
  | k + 1, a, ha => by
    rcases ha with ⟨a', ha', d, hd, rfl⟩
    have hprev := add_word_mem_integers hy ha'
    rcases mem_iUnion.mp hprev with ⟨m, hm⟩
    refine mem_iUnion.mpr ⟨m + 1, z ^ k * y + a', hm, d, hd, ?_⟩
    rw [pow_succ']
    ring

private lemma tile_subset_closure_interior {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n)
    (hzero : (0 : ℂ) ∈ interior (tile n z)) :
    tile n z ⊆ closure (interior (tile n z)) := by
  have hz0 : z ≠ 0 := z_ne_zero hn hz
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hzero
  rcases hzero with ⟨r, hr, hball⟩
  rintro _ ⟨d, rfl⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hs := summable_digits hn hz d
  have htend := hs.tendsto_sum_tsum_nat
  rw [Metric.tendsto_atTop] at htend
  rcases htend ε hε with ⟨m, hm⟩
  let p : ℂ := ∑ j ∈ Finset.range m, ((d j).val : ℂ) * (z⁻¹) ^ (j + 1)
  refine ⟨p, ?_, ?_⟩
  · have hrad : 0 < r * ‖(z⁻¹) ^ m‖ := by
      have hzinv : z⁻¹ ≠ 0 := inv_ne_zero hz0
      exact mul_pos hr (norm_pos_iff.mpr (pow_ne_zero m hzinv))
    have hsub : Metric.ball p (r * ‖(z⁻¹) ^ m‖) ⊆ tile n z := by
      intro u hu
      rw [Metric.mem_ball, dist_eq_norm] at hu
      let t₀ : ℂ := z ^ m * (u - p)
      have ht₀ : t₀ ∈ Metric.ball (0 : ℂ) r := by
        rw [Metric.mem_ball, dist_zero_right]
        calc ‖t₀‖ = ‖z ^ m‖ * ‖u - p‖ := norm_mul _ _
          _ < ‖z ^ m‖ * (r * ‖(z⁻¹) ^ m‖) :=
              mul_lt_mul_of_pos_left hu (norm_pos_iff.mpr (pow_ne_zero m hz0))
          _ = r * (‖z ^ m‖ * ‖(z⁻¹) ^ m‖) := by ring
          _ = r * ‖z ^ m * (z⁻¹) ^ m‖ := by rw [norm_mul]
          _ = r := by
              rw [← mul_pow, mul_inv_cancel₀ hz0, one_pow, norm_one, mul_one]
      rcases hball ht₀ with ⟨d', hd'⟩
      let d'' : ℕ → Fin n := fun j => if h : j < m then d j else d' (j - m)
      refine ⟨d'', ?_⟩
      have hsplit := tsum_split (summable_digits hn hz d'') m
      have hpref : ∑ j ∈ Finset.range m, ((d'' j).val : ℂ) * (z⁻¹) ^ (j + 1) = p := by
        refine Finset.sum_congr rfl (fun j hj => ?_)
        have hlt : j < m := Finset.mem_range.mp hj
        simp [d'', hlt]
      have htail : (∑' j : ℕ, ((d'' (j + m)).val : ℂ) * (z⁻¹) ^ (j + m + 1)) =
          (z⁻¹) ^ m * digits z d' := by
        have hterm : (fun j : ℕ => ((d'' (j + m)).val : ℂ) * (z⁻¹) ^ (j + m + 1)) =
            (fun j : ℕ => (z⁻¹) ^ m * (((d' j).val : ℂ) * (z⁻¹) ^ (j + 1))) := by
          ext j
          have hnot : ¬ j + m < m := by omega
          simp only [d'', hnot, ↓reduceDIte, Nat.add_sub_cancel]
          have hpow : (z⁻¹) ^ (j + m + 1) = (z⁻¹) ^ m * (z⁻¹) ^ (j + 1) := by
            rw [← pow_add]
            congr 1
            omega
          rw [hpow]
          ring
        rw [hterm, tsum_mul_left]
        rfl
      have hdig : digits z d'' = p + (z⁻¹) ^ m * t₀ := by
        unfold digits
        rw [hsplit, hpref, htail, hd']
      rw [hdig]
      dsimp only [t₀]
      have hcancel : (z⁻¹) ^ m * (z ^ m * (u - p)) = u - p := by
        rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hz0, one_pow, one_mul]
      rw [hcancel]
      ring
    exact mem_interior.mpr ⟨Metric.ball p (r * ‖(z⁻¹) ^ m‖), hsub, Metric.isOpen_ball,
      Metric.mem_ball_self hrad⟩
  · rw [dist_comm]
    exact hm m le_rfl

private lemma disj_mul_z_add_digit {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n)
    (hvol : 0 < volume (tile n z))
    (hdisj : ∀ a ∈ integers n z, ∀ b ∈ integers n z, a ≠ b →
      volume (((fun t => a + t) '' tile n z) ∩ ((fun t => b + t) '' tile n z)) = 0)
    {y₁ y₂ : ℂ} (hy₁ : y₁ ∈ integers n z) (hy₂ : y₂ ∈ integers n z)
    {d : ℕ} (hd0 : 0 < d) (hd : d < n) :
    z * y₁ + (d : ℂ) ≠ z * y₂ := by
  have hz0 : z ≠ 0 := z_ne_zero hn hz
  intro heq
  by_cases hyeq : y₁ = y₂
  · rw [hyeq] at heq
    have hdzero : (d : ℂ) = 0 := by
      have := congr_arg (fun x => x - z * y₂) heq
      simpa using this
    have : d = 0 := by exact_mod_cast hdzero
    omega
  · have hzero_vol := hdisj y₁ hy₁ y₂ hy₂ hyeq
    let L : ℂ →ₗ[ℝ] ℂ :=
      { toFun := fun x => z * x
        map_add' := mul_add z
        map_smul' := fun c x => by
          simp only [Complex.real_smul, RingHom.id_apply]
          ring }
    have hLvol : volume (L '' (((fun t => y₁ + t) '' tile n z) ∩
        ((fun t => y₂ + t) '' tile n z))) = 0 := by
      rw [Measure.addHaar_image_linearMap, hzero_vol, mul_zero]
    have hsub : (fun t => z * y₂ + t) '' tile n z ⊆
        L '' (((fun t => y₁ + t) '' tile n z) ∩ ((fun t => y₂ + t) '' tile n z)) := by
      rintro _ ⟨t, ht, rfl⟩
      have hn0 : 0 < n := by omega
      have ht0 : (0 : ℂ) + t ∈ (fun s => z * s) '' tile n z := by
        rw [tile_mul_z hn hz]
        exact mem_iUnion.mpr ⟨⟨0, hn0⟩, t, ht, by simp⟩
      rcases ht0 with ⟨t₂, ht₂, hzt₂⟩
      dsimp only at hzt₂
      have htd : (d : ℂ) + t ∈ (fun s => z * s) '' tile n z := by
        rw [tile_mul_z hn hz]
        exact mem_iUnion.mpr ⟨⟨d, hd⟩, t, ht, rfl⟩
      rcases htd with ⟨t₁, ht₁, hzt₁⟩
      dsimp only at hzt₁
      have hsame : y₁ + t₁ = y₂ + t₂ := by
        apply mul_left_cancel₀ hz0
        calc z * (y₁ + t₁) = z * y₁ + z * t₁ := by ring
          _ = z * y₁ + ((d : ℂ) + t) := by rw [hzt₁]
          _ = (z * y₁ + (d : ℂ)) + t := by ring
          _ = z * y₂ + t := by rw [heq]
          _ = z * y₂ + ((0 : ℂ) + t) := by simp
          _ = z * y₂ + z * t₂ := by rw [hzt₂]
          _ = z * (y₂ + t₂) := by ring
      refine ⟨y₂ + t₂, ⟨?_, ⟨t₂, ht₂, rfl⟩⟩, ?_⟩
      · rw [← hsame]
        exact ⟨t₁, ht₁, rfl⟩
      · change z * (y₂ + t₂) = z * y₂ + t
        calc z * (y₂ + t₂) = z * y₂ + z * t₂ := by ring
          _ = z * y₂ + ((0 : ℂ) + t) := by rw [hzt₂]
          _ = z * y₂ + t := by simp
    have hle : volume ((fun t => z * y₂ + t) '' tile n z) ≤ 0 := by
      calc volume ((fun t => z * y₂ + t) '' tile n z)
          ≤ volume (L '' (((fun t => y₁ + t) '' tile n z) ∩
              ((fun t => y₂ + t) '' tile n z))) := measure_mono hsub
        _ = 0 := hLvol
    have hshift : volume ((fun t => z * y₂ + t) '' tile n z) = volume (tile n z) := by
      have himg : (fun t => z * y₂ + t) '' tile n z = (fun t => (- (z * y₂)) + t) ⁻¹' tile n z := by
        ext x
        simp only [mem_image, mem_preimage]
        constructor
        · rintro ⟨t, ht, rfl⟩
          simpa using ht
        · intro hx
          exact ⟨-(z * y₂) + x, hx, by ring⟩
      rw [himg, measure_preimage_add]
    rw [hshift] at hle
    exact not_lt.mpr hle hvol

private lemma disjoint_outside_interior_macro {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n)
    (hdisj : ∀ a ∈ integers n z, ∀ b ∈ integers n z, a ≠ b →
      volume (((fun t => a + t) '' tile n z) ∩ ((fun t => b + t) '' tile n z)) = 0)
    (hzero : (0 : ℂ) ∈ interior (tile n z))
    {k : ℕ} {y w : ℂ} (hy : y ∈ integers n z) (hw : w ∈ integers n z)
    (hnot : ∀ a ∈ words n z k, w ≠ z ^ k * y + a) :
    Disjoint ((fun t => w + t) '' tile n z)
      (interior ((fun t => z ^ k * y + z ^ k * t) '' tile n z)) := by
  rw [Set.disjoint_left]
  intro x hxw hxint
  have hcl : (fun t => w + t) '' tile n z ⊆
      closure ((fun t => w + t) '' interior (tile n z)) := by
    have hcont : Continuous (fun t : ℂ => w + t) := continuous_const.add continuous_id
    calc (fun t => w + t) '' tile n z
        ⊆ (fun t => w + t) '' closure (interior (tile n z)) :=
            image_mono (tile_subset_closure_interior hn hz hzero)
      _ ⊆ closure ((fun t => w + t) '' interior (tile n z)) :=
            image_closure_subset_closure_image hcont
  have hxcl : x ∈ closure ((fun t => w + t) '' interior (tile n z)) := hcl hxw
  have hopen1 : IsOpen ((fun t => w + t) '' interior (tile n z)) :=
    (isOpenMap_add_left w) _ isOpen_interior
  have hopen2 : IsOpen (interior ((fun t => z ^ k * y + z ^ k * t) '' tile n z)) :=
    isOpen_interior
  have hne : (((fun t => w + t) '' interior (tile n z)) ∩
      interior ((fun t => z ^ k * y + z ^ k * t) '' tile n z)).Nonempty :=
    mem_closure_iff.mp hxcl _ hopen2 hxint |>.imp fun u hu => ⟨hu.2, hu.1⟩
  have hpos : 0 < volume (((fun t => w + t) '' interior (tile n z)) ∩
      interior ((fun t => z ^ k * y + z ^ k * t) '' tile n z)) :=
    (hopen1.inter hopen2).measure_pos volume hne
  have hmacro : (fun t => z ^ k * y + z ^ k * t) '' tile n z =
      ⋃ a ∈ words n z k, (fun t => (z ^ k * y + a) + t) '' tile n z := by
    have h1 : (fun t => z ^ k * y + z ^ k * t) '' tile n z =
        (fun u => z ^ k * y + u) '' ((fun t => z ^ k * t) '' tile n z) := by
      ext u
      simp only [mem_image]
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨z ^ k * t, ⟨t, ht, rfl⟩, rfl⟩
      · rintro ⟨v, ⟨t, ht, rfl⟩, rfl⟩
        exact ⟨t, ht, rfl⟩
    rw [h1, tile_mul_z_pow hn hz k]
    ext u
    simp only [mem_image, mem_iUnion]
    constructor
    · rintro ⟨v, ⟨a, ha, t, ht, rfl⟩, rfl⟩
      exact ⟨a, ha, t, ht, by ring⟩
    · rintro ⟨a, ha, t, ht, rfl⟩
      exact ⟨a + t, ⟨a, ha, t, ht, rfl⟩, by ring⟩
  have hsub : ((fun t => w + t) '' interior (tile n z)) ∩
      interior ((fun t => z ^ k * y + z ^ k * t) '' tile n z) ⊆
      ⋃ a ∈ words n z k,
        (((fun t => w + t) '' tile n z) ∩ ((fun t => (z ^ k * y + a) + t) '' tile n z)) := by
    intro u ⟨hu1, hu2⟩
    have hu1' : u ∈ (fun t => w + t) '' tile n z := image_mono interior_subset hu1
    have hu2' : u ∈ (fun t => z ^ k * y + z ^ k * t) '' tile n z := interior_subset hu2
    rw [hmacro] at hu2'
    rcases mem_iUnion₂.mp hu2' with ⟨a, ha, hua⟩
    exact mem_iUnion₂.mpr ⟨a, ha, hu1', hua⟩
  have hnull : volume (⋃ a ∈ words n z k,
      (((fun t => w + t) '' tile n z) ∩ ((fun t => (z ^ k * y + a) + t) '' tile n z))) = 0 := by
    rw [measure_biUnion_null_iff (words_finite n z k).countable]
    intro a ha
    exact hdisj w hw (z ^ k * y + a) (add_word_mem_integers hy ha) (hnot a ha)
  have hle : volume (((fun t => w + t) '' interior (tile n z)) ∩
      interior ((fun t => z ^ k * y + z ^ k * t) '' tile n z)) ≤ 0 := by
    calc _ ≤ volume (⋃ a ∈ words n z k,
            (((fun t => w + t) '' tile n z) ∩ ((fun t => (z ^ k * y + a) + t) '' tile n z))) :=
            measure_mono hsub
      _ = 0 := hnull
  exact not_lt.mpr hle hpos

private lemma z_period_int {S : Set ℂ} {p : ℂ} (hp : (fun x => p + x) '' S = S) :
    ∀ m : ℤ, ∀ x : ℂ, x ∈ S ↔ (m : ℂ) * p + x ∈ S := by
  have hstep : ∀ x : ℂ, x ∈ S ↔ p + x ∈ S := by
    intro x
    constructor
    · intro hx
      rw [← hp]
      exact ⟨x, hx, rfl⟩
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
      have h1 : ((k + 1 : ℕ) : ℂ) * p + x = p + ((k : ℂ) * p + x) := by
        push_cast; ring
      rw [h1, ← hstep, ← ih]
  intro m x
  cases m with
  | ofNat k =>
    simpa using hnat k x
  | negSucc k =>
    have h1 := hnat (k + 1) ((-(k + 1 : ℕ) : ℂ) * p + x)
    have h2 : ((k + 1 : ℕ) : ℂ) * p + ((-(k + 1 : ℕ) : ℂ) * p + x) = x := by ring
    rw [h2] at h1
    have hcast : ((Int.negSucc k : ℤ) : ℂ) = -((k + 1 : ℕ) : ℂ) := by
      simp [Int.negSucc_eq]
    rw [hcast]
    exact h1.symm

end OMA.P_mo_295430_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_mo_295430_R1_H2_R1_H1_R1.H1 := by
  open OMA.S_mo_295430 OMA.P_mo_295430_R1_H2_R1_H1_R1_H1 Set in
  intro n z hn hz _hc _him hvol hdisj _hsep hzero hper
  have hz0 : z ≠ 0 := z_ne_zero hn hz
  have hzero' := hzero
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hzero'
  rcases hzero' with ⟨r, hr, hball⟩
  refine ⟨r, hr, ?_⟩
  intro k hk y hy x hx
  set U₀ : Set ℂ := ⋃ w ∈ (fun u => z * u) '' integers n z, (fun t => w + t) '' tile n z
  have hzero_int : (0 : ℂ) ∈ integers n z := mem_iUnion.mpr ⟨0, by simp [words]⟩
  have hball_macro : ∀ u ∈ integers n z,
      Metric.ball (z ^ k * u) (r * ‖z‖ ^ k) ⊆
        interior ((fun t => z ^ k * u + z ^ k * t) '' tile n z) := by
    intro u _hu
    refine interior_maximal ?_ Metric.isOpen_ball
    intro v hv
    rw [Metric.mem_ball, dist_eq_norm] at hv
    let t : ℂ := (z ^ k)⁻¹ * (v - z ^ k * u)
    have ht : t ∈ Metric.ball (0 : ℂ) r := by
      rw [Metric.mem_ball, dist_zero_right]
      have hzk : 0 < ‖z ^ k‖ := norm_pos_iff.mpr (pow_ne_zero k hz0)
      have hzk_eq : ‖z ^ k‖ = ‖z‖ ^ k := norm_pow z k
      calc ‖t‖ = ‖(z ^ k)⁻¹‖ * ‖v - z ^ k * u‖ := norm_mul _ _
        _ = (‖z‖ ^ k)⁻¹ * ‖v - z ^ k * u‖ := by rw [norm_inv, hzk_eq]
        _ < (‖z‖ ^ k)⁻¹ * (r * ‖z‖ ^ k) :=
            mul_lt_mul_of_pos_left hv (inv_pos.mpr (by rw [← hzk_eq]; exact hzk))
        _ = r := by
            have hne : (‖z‖ ^ k) ≠ 0 := by rw [← hzk_eq]; exact ne_of_gt hzk
            field_simp [hne]
    refine ⟨t, hball ht, ?_⟩
    dsimp only [t]
    have hzk_ne : z ^ k ≠ 0 := pow_ne_zero k hz0
    calc z ^ k * u + z ^ k * ((z ^ k)⁻¹ * (v - z ^ k * u))
        = z ^ k * u + (z ^ k * (z ^ k)⁻¹) * (v - z ^ k * u) := by ring
      _ = z ^ k * u + 1 * (v - z ^ k * u) := by rw [mul_inv_cancel₀ hzk_ne]
      _ = v := by ring
  have hlocal_ball : ∀ x' : ℂ, ‖x'‖ < r * ‖z‖ ^ k → (x' ∈ U₀ ↔ z ^ k * y + x' ∈ U₀) := by
    intro x' hx'
    have hx'0 : x' ∈ interior ((fun t => z ^ k * 0 + z ^ k * t) '' tile n z) := by
      apply hball_macro 0 hzero_int
      rw [mul_zero, Metric.mem_ball, dist_zero_right]
      exact hx'
    have hx'y : z ^ k * y + x' ∈ interior ((fun t => z ^ k * y + z ^ k * t) '' tile n z) := by
      apply hball_macro y hy
      rw [Metric.mem_ball, dist_eq_norm]
      simpa using hx'
    have hcoeff : ∀ a ∈ words n z k,
        (a ∈ (fun u => z * u) '' integers n z ↔ z ^ k * y + a ∈ (fun u => z * u) '' integers n z) := by
      intro a ha
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rcases ha with ⟨a', ha', d, hd, rfl⟩
      have ha'_int : a' ∈ integers n z := mem_iUnion.mpr ⟨k', ha'⟩
      have hya'_int : z ^ k' * y + a' ∈ integers n z := add_word_mem_integers hy ha'
      have hrew : z ^ (k' + 1) * y + (z * a' + (d : ℂ)) = z * (z ^ k' * y + a') + (d : ℂ) := by
        rw [pow_succ']; ring
      rw [hrew]
      by_cases hd0 : d = 0
      · subst hd0
        simp only [Nat.cast_zero, add_zero]
        exact ⟨fun _ => ⟨z ^ k' * y + a', hya'_int, rfl⟩, fun _ => ⟨a', ha'_int, rfl⟩⟩
      · have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
        constructor
        · rintro ⟨u, hu, hu_eq⟩
          exact absurd hu_eq.symm (disj_mul_z_add_digit hn hz hvol hdisj ha'_int hu hdpos hd)
        · rintro ⟨u, hu, hu_eq⟩
          exact absurd hu_eq.symm (disj_mul_z_add_digit hn hz hvol hdisj hya'_int hu hdpos hd)
    constructor
    · intro hmem
      rcases mem_iUnion₂.mp hmem with ⟨w, hw, hw_mem⟩
      rcases hw with ⟨u, hu, rfl⟩
      have hw_int : z * u ∈ integers n z := by
        rcases mem_iUnion.mp hu with ⟨m, hm⟩
        exact mem_iUnion.mpr ⟨m + 1, u, hm, 0, by omega, by simp⟩
      have hnot_not : ∃ a ∈ words n z k, z * u = z ^ k * 0 + a := by
        by_contra hno
        push_neg at hno
        exact Set.disjoint_left.mp
          (disjoint_outside_interior_macro hn hz hdisj hzero hzero_int hw_int hno) hw_mem hx'0
      rcases hnot_not with ⟨a, ha, haeq⟩
      rw [mul_zero, zero_add] at haeq
      have haz : z ^ k * y + a ∈ (fun v => z * v) '' integers n z :=
        (hcoeff a ha).mp (haeq ▸ ⟨u, hu, rfl⟩)
      refine mem_iUnion₂.mpr ⟨z ^ k * y + a, haz, ?_⟩
      rcases hw_mem with ⟨t, ht, hxt⟩
      dsimp only at hxt
      refine ⟨t, ht, ?_⟩
      dsimp only
      rw [← hxt, haeq]
      ring
    · intro hmem
      rcases mem_iUnion₂.mp hmem with ⟨w, hw, hw_mem⟩
      rcases hw with ⟨u, hu, rfl⟩
      have hw_int : z * u ∈ integers n z := by
        rcases mem_iUnion.mp hu with ⟨m, hm⟩
        exact mem_iUnion.mpr ⟨m + 1, u, hm, 0, by omega, by simp⟩
      have hnot_not : ∃ a ∈ words n z k, z * u = z ^ k * y + a := by
        by_contra hno
        push Not at hno
        exact Set.disjoint_left.mp
          (disjoint_outside_interior_macro hn hz hdisj hzero hy hw_int hno) hw_mem hx'y
      rcases hnot_not with ⟨a, ha, haeq⟩
      have haz : a ∈ (fun v => z * v) '' integers n z :=
        (hcoeff a ha).mpr (haeq ▸ ⟨u, hu, rfl⟩)
      refine mem_iUnion₂.mpr ⟨a, haz, ?_⟩
      rcases hw_mem with ⟨t, ht, hxt⟩
      dsimp only at hxt
      refine ⟨t, ht, ?_⟩
      dsimp only
      have : z ^ k * y + (a + t) = z ^ k * y + x' := by
        calc z ^ k * y + (a + t) = (z ^ k * y + a) + t := by ring
          _ = z * u + t := by rw [← haeq]
          _ = z ^ k * y + x' := hxt
      exact add_left_cancel this
  -- Reduce real part of x modulo n using hper
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let m : ℤ := -⌊x.re / (n : ℝ)⌋
  let x' : ℂ := (m : ℂ) * (n : ℂ) + x
  have hx're_nonneg : 0 ≤ x'.re := by
    have hre : x'.re = x.re - (⌊x.re / (n : ℝ)⌋ : ℝ) * (n : ℝ) := by
      simp [x', m]
      ring
    rw [hre]
    have hfl := Int.floor_le (x.re / (n : ℝ))
    have := mul_le_mul_of_nonneg_right hfl hn_pos.le
    rw [div_mul_cancel₀ _ hn_pos.ne'] at this
    linarith
  have hx're_lt : x'.re < (n : ℝ) := by
    have hre : x'.re = x.re - (⌊x.re / (n : ℝ)⌋ : ℝ) * (n : ℝ) := by
      simp [x', m]
      ring
    rw [hre]
    have hfl := Int.lt_floor_add_one (x.re / (n : ℝ))
    have := mul_lt_mul_of_pos_right hfl hn_pos
    rw [div_mul_cancel₀ _ hn_pos.ne'] at this
    linarith
  have hx'im : x'.im = x.im := by simp [x']
  have hx'norm : ‖x'‖ < r * ‖z‖ ^ k := by
    have hle : ‖x'‖ ≤ |x'.re| + |x'.im| := Complex.norm_le_abs_re_add_abs_im x'
    rw [abs_of_nonneg hx're_nonneg, hx'im] at hle
    linarith
  have h1 : x ∈ U₀ ↔ x' ∈ U₀ := z_period_int hper m x
  have h2 : z ^ k * y + x ∈ U₀ ↔ z ^ k * y + x' ∈ U₀ := by
    have heq : z ^ k * y + x' = (m : ℂ) * (n : ℂ) + (z ^ k * y + x) := by
      dsimp only [x']
      ring
    rw [heq]
    exact z_period_int hper m (z ^ k * y + x)
  rw [h1, h2]
  exact hlocal_ball x' hx'norm
