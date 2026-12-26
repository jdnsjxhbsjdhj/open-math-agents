import OMAReductions.R_mo_295430_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_295430_R1_H2_R1_H2

open OMA.S_mo_295430 Set MeasureTheory

private lemma norm_z_gt_one {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n) : 1 < ‖z‖ := by
  have h1 : (1 : ℝ) < ‖z‖ ^ 2 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  nlinarith [norm_nonneg z]

private lemma z_ne_zero {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n) : z ≠ 0 := by
  have h := norm_z_gt_one hn hz
  intro h0
  rw [h0, norm_zero] at h
  linarith

private lemma norm_inv_z_lt_one {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n) : ‖z⁻¹‖ < 1 := by
  rw [norm_inv]
  exact inv_lt_one_of_one_lt₀ (norm_z_gt_one hn hz)

private lemma mem_integers_of_words {n : ℕ} {z x : ℂ} {k : ℕ} (hx : x ∈ words n z k) :
    x ∈ integers n z :=
  mem_iUnion.mpr ⟨k, hx⟩

private lemma zero_mem_integers (n : ℕ) (z : ℂ) : (0 : ℂ) ∈ integers n z :=
  mem_integers_of_words (k := 0) rfl

private lemma step_mem_integers {n : ℕ} {z y : ℂ} {d : ℕ} (hy : y ∈ integers n z) (hd : d < n) :
    z * y + (d : ℂ) ∈ integers n z := by
  rcases mem_iUnion.mp hy with ⟨k, hk⟩
  exact mem_integers_of_words (k := k + 1) ⟨y, hk, d, hd, rfl⟩

private lemma mul_z_mem_integers {n : ℕ} {z y : ℂ} (hn : 2 ≤ n) (hy : y ∈ integers n z) :
    z * y ∈ integers n z := by
  simpa using step_mem_integers hy (d := 0) (by omega)

private lemma mul_pow_z_mem_integers {n : ℕ} {z y : ℂ} (hn : 2 ≤ n) (hy : y ∈ integers n z) :
    ∀ k : ℕ, z ^ k * y ∈ integers n z
  | 0 => by simpa using hy
  | k + 1 => by
    rw [pow_succ', mul_assoc]
    exact mul_z_mem_integers hn (mul_pow_z_mem_integers hn hy k)

private lemma words_add_pow_z_mem_integers {n : ℕ} {z : ℂ} :
    ∀ k : ℕ, ∀ w ∈ words n z k, ∀ u ∈ integers n z, w + z ^ k * u ∈ integers n z
  | 0, w, hw, u, hu => by
    have hw0 : w = 0 := by simpa [words] using hw
    subst hw0
    simpa using hu
  | k + 1, w, hw, u, hu => by
    rcases hw with ⟨y, hy, d, hd, rfl⟩
    have ih := words_add_pow_z_mem_integers k y hy u hu
    have heq : z * y + (d : ℂ) + z ^ (k + 1) * u = z * (y + z ^ k * u) + (d : ℂ) := by ring
    rw [heq]
    exact step_mem_integers ih hd

private lemma integers_decomp {n : ℕ} {z x : ℂ} (hn : 2 ≤ n) (hx : x ∈ integers n z) :
    ∃ y ∈ integers n z, ∃ d : ℕ, d < n ∧ x = z * y + (d : ℂ) := by
  rcases mem_iUnion.mp hx with ⟨k, hk⟩
  cases k with
  | zero =>
    have hx0 : x = 0 := by simpa [words] using hk
    subst hx0
    exact ⟨0, zero_mem_integers n z, 0, by omega, by ring⟩
  | succ k =>
    rcases hk with ⟨y, hy, d, hd, rfl⟩
    exact ⟨y, mem_integers_of_words hy, d, hd, rfl⟩

private lemma summable_digits {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n) (f : ℕ → Fin n) :
    Summable (fun j : ℕ => ((f j).val : ℂ) * (z⁻¹) ^ (j + 1)) := by
  have hinv_lt := norm_inv_z_lt_one hn hz
  have hs_geom : Summable (fun j : ℕ => (n : ℝ) * ‖z⁻¹‖ ^ j) :=
    (summable_geometric_of_lt_one (norm_nonneg _) hinv_lt).mul_left (n : ℝ)
  refine Summable.of_norm_bounded (g := fun j => (n : ℝ) * ‖z⁻¹‖ ^ j) hs_geom ?_
  intro j
  rw [norm_mul, norm_pow, Complex.norm_natCast]
  have hfj : ((f j).val : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_of_lt (f j).isLt)
  have hpow : ‖z⁻¹‖ ^ (j + 1) ≤ ‖z⁻¹‖ ^ j := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) j) (le_of_lt hinv_lt)
  calc ((f j).val : ℝ) * ‖z⁻¹‖ ^ (j + 1)
      ≤ (n : ℝ) * ‖z⁻¹‖ ^ (j + 1) := mul_le_mul_of_nonneg_right hfj (pow_nonneg (norm_nonneg _) _)
    _ ≤ (n : ℝ) * ‖z⁻¹‖ ^ j := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg n)

private lemma tile_bounded {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n) :
    ∀ t ∈ tile n z, ‖t‖ ≤ (n : ℝ) / (‖z‖ - 1) := by
  have hz_gt := norm_z_gt_one hn hz
  have hz_ne := z_ne_zero hn hz
  have hinv_lt := norm_inv_z_lt_one hn hz
  rintro t ⟨f, rfl⟩
  unfold digits
  have hs : Summable (fun j : ℕ => (n : ℝ) * ‖z⁻¹‖ ^ (j + 1)) := by
    have h1 : (fun j : ℕ => (n : ℝ) * ‖z⁻¹‖ ^ (j + 1)) =
        (fun j : ℕ => ((n : ℝ) * ‖z⁻¹‖) * ‖z⁻¹‖ ^ j) := by ext j; ring
    rw [h1]
    exact (summable_geometric_of_lt_one (norm_nonneg _) hinv_lt).mul_left _
  have hle : ‖∑' j : ℕ, ((f j).val : ℂ) * (z⁻¹) ^ (j + 1)‖ ≤
      ∑' j : ℕ, (n : ℝ) * ‖z⁻¹‖ ^ (j + 1) := by
    refine le_trans (norm_tsum_le_tsum_norm (summable_digits hn hz f).norm) ?_
    refine (summable_digits hn hz f).norm.tsum_le_tsum (fun j => ?_) hs
    rw [norm_mul, norm_pow, Complex.norm_natCast]
    have hfj : ((f j).val : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_of_lt (f j).isLt)
    exact mul_le_mul_of_nonneg_right hfj (pow_nonneg (norm_nonneg _) _)
  have hsum_eq : (∑' j : ℕ, (n : ℝ) * ‖z⁻¹‖ ^ (j + 1)) = (n : ℝ) / (‖z‖ - 1) := by
    have h1 : (fun j : ℕ => (n : ℝ) * ‖z⁻¹‖ ^ (j + 1)) =
        (fun j : ℕ => ((n : ℝ) * ‖z⁻¹‖) * ‖z⁻¹‖ ^ j) := by ext j; ring
    rw [h1, tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg _) hinv_lt, norm_inv]
    have hzne : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz_ne
    have hz1 : ‖z‖ - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hz_gt)
    field_simp [hzne, hz1]
  linarith

private lemma tile_isCompact {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n) :
    IsCompact (tile n z) := by
  have hinv_lt := norm_inv_z_lt_one hn hz
  have hcont : Continuous (digits (n := n) z) := by
    refine continuous_tsum (u := fun j : ℕ => (n : ℝ) * ‖z⁻¹‖ ^ j) ?_ ?_ ?_
    · intro j
      have h1 : Continuous (fun d : ℕ → Fin n => ((d j).val : ℂ)) :=
        (continuous_of_discreteTopology (f := fun a : Fin n => (a.val : ℂ))).comp (continuous_apply j)
      exact h1.mul continuous_const
    · exact (summable_geometric_of_lt_one (norm_nonneg _) hinv_lt).mul_left (n : ℝ)
    · intro j d
      rw [norm_mul, norm_pow, Complex.norm_natCast]
      have hfj : ((d j).val : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_of_lt (d j).isLt)
      have hpow : ‖z⁻¹‖ ^ (j + 1) ≤ ‖z⁻¹‖ ^ j := by
        rw [pow_succ]
        exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) j) (le_of_lt hinv_lt)
      calc ((d j).val : ℝ) * ‖z⁻¹‖ ^ (j + 1)
          ≤ (n : ℝ) * ‖z⁻¹‖ ^ (j + 1) := mul_le_mul_of_nonneg_right hfj (pow_nonneg (norm_nonneg _) _)
        _ ≤ (n : ℝ) * ‖z⁻¹‖ ^ j := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg n)
  exact isCompact_range hcont

private lemma digits_concat {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n)
    (d e : ℕ → Fin n) (k : ℕ) :
    digits z (fun j => if j < k then d j else e (j - k)) =
      (∑ j ∈ Finset.range k, ((d j).val : ℂ) * (z⁻¹) ^ (j + 1)) + (z⁻¹) ^ k * digits z e := by
  let c : ℕ → Fin n := fun j => if j < k then d j else e (j - k)
  unfold digits
  rw [← (summable_digits hn hz c).sum_add_tsum_nat_add k]
  congr 1
  · refine Finset.sum_congr rfl ?_
    intro j hj
    have hjk : j < k := Finset.mem_range.mp hj
    simp [c, hjk]
  · rw [← tsum_mul_left]
    refine tsum_congr ?_
    intro j
    have hnot : ¬ (j + k < k) := by omega
    simp only [c, hnot, ite_false, Nat.add_sub_cancel]
    ring

private lemma z_mul_digits {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n) (d : ℕ → Fin n) :
    z * digits z d = ((d 0).val : ℂ) + digits z (fun j => d (j + 1)) := by
  have hz_ne := z_ne_zero hn hz
  unfold digits
  rw [← (summable_digits hn hz d).sum_add_tsum_nat_add 1]
  simp only [Finset.sum_range_one, zero_add, pow_one, mul_add]
  congr 1
  · field_simp [hz_ne]
  · rw [← tsum_mul_left]
    refine tsum_congr ?_
    intro j
    have hpow : z * (z⁻¹) ^ (j + 1 + 1) = (z⁻¹) ^ (j + 1) := by
      rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hz_ne, one_mul]
    calc z * (((d (j + 1)).val : ℂ) * (z⁻¹) ^ (j + 1 + 1))
        = ((d (j + 1)).val : ℂ) * (z * (z⁻¹) ^ (j + 1 + 1)) := by ring
      _ = ((d (j + 1)).val : ℂ) * (z⁻¹) ^ (j + 1) := by rw [hpow]

private lemma z_mul_tile {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n) :
    (fun t => z * t) '' tile n z = ⋃ (d : ℕ) (_ : d < n), (fun t => (d : ℂ) + t) '' tile n z := by
  have hz_ne := z_ne_zero hn hz
  ext x
  constructor
  · rintro ⟨t, ⟨f, rfl⟩, rfl⟩
    refine mem_iUnion.mpr ⟨(f 0).val, mem_iUnion.mpr ⟨(f 0).isLt, ?_⟩⟩
    exact ⟨digits z (fun j => f (j + 1)), ⟨fun j => f (j + 1), rfl⟩, (z_mul_digits hn hz f).symm⟩
  · intro hx
    rcases mem_iUnion.mp hx with ⟨d, hx⟩
    rcases mem_iUnion.mp hx with ⟨hd, t, ⟨f, rfl⟩, rfl⟩
    let g : ℕ → Fin n := fun j => match j with | 0 => ⟨d, hd⟩ | j + 1 => f j
    refine ⟨digits z g, ⟨g, rfl⟩, ?_⟩
    show z * digits z g = (d : ℂ) + digits z f
    rw [z_mul_digits hn hz g]

private lemma pow_z_mul_tile {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n) :
    ∀ k : ℕ, (fun t => z ^ k * t) '' tile n z = ⋃ w ∈ words n z k, (fun t => w + t) '' tile n z
  | 0 => by
    ext x
    simp [words]
  | k + 1 => by
    have ih := pow_z_mul_tile hn hz k
    have hmul : (fun t => z ^ (k + 1) * t) '' tile n z =
        (fun x => z * x) '' ((fun t => z ^ k * t) '' tile n z) := by
      ext x
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨z ^ k * t, ⟨t, ht, rfl⟩, by ring⟩
      · rintro ⟨y, ⟨t, ht, rfl⟩, rfl⟩
        exact ⟨t, ht, by ring⟩
    rw [hmul, ih]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rcases mem_iUnion₂.mp hy with ⟨w, hw, t, ht, rfl⟩
      have hzt : z * t ∈ (fun t => z * t) '' tile n z := ⟨t, ht, rfl⟩
      rw [z_mul_tile hn hz] at hzt
      rcases mem_iUnion₂.mp hzt with ⟨d, hd, s, hs, hds⟩
      dsimp only at hds
      refine mem_iUnion₂.mpr ⟨z * w + (d : ℂ), ⟨w, hw, d, hd, rfl⟩, s, hs, ?_⟩
      calc z * w + (d : ℂ) + s = z * w + ((d : ℂ) + s) := by ring
        _ = z * w + z * t := by rw [hds]
        _ = z * (w + t) := by ring
    · intro hx
      rcases mem_iUnion₂.mp hx with ⟨w', ⟨w, hw, d, hd, rfl⟩, s, hs, rfl⟩
      have hds : (d : ℂ) + s ∈ ⋃ (d : ℕ) (_ : d < n), (fun t => (d : ℂ) + t) '' tile n z :=
        mem_iUnion₂.mpr ⟨d, hd, s, hs, rfl⟩
      rw [← z_mul_tile hn hz] at hds
      rcases hds with ⟨t, ht, hzt⟩
      dsimp only at hzt
      refine ⟨w + t, mem_iUnion₂.mpr ⟨w, hw, t, ht, rfl⟩, ?_⟩
      calc z * (w + t) = z * w + z * t := by ring
        _ = z * w + ((d : ℂ) + s) := by rw [hzt]
        _ = z * w + (d : ℂ) + s := by ring

private lemma sep_bounded_finite {B : Set ℂ} {δ M : ℝ} (hδ : 0 < δ)
    (hsep : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → δ ≤ ‖a - b‖)
    (hbdd : ∀ a ∈ B, ‖a‖ ≤ M) : B.Finite := by
  have hcomp : IsCompact (Metric.closedBall (0 : ℂ) M) := isCompact_closedBall (0 : ℂ) M
  rcases Metric.totallyBounded_iff.mp hcomp.totallyBounded (δ / 2) (half_pos hδ) with ⟨t, ht_fin, hcov⟩
  have hsub : B ⊆ ⋃ c ∈ t, Metric.ball c (δ / 2) := by
    intro a ha
    have haM : a ∈ Metric.closedBall (0 : ℂ) M := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hbdd a ha
    exact hcov haM
  have hf_exists : ∀ a : B, ∃ c : t, a.1 ∈ Metric.ball c.1 (δ / 2) := by
    intro a
    rcases mem_iUnion₂.mp (hsub a.2) with ⟨c, hc, hac⟩
    exact ⟨⟨c, hc⟩, hac⟩
  choose f hf using hf_exists
  have hfinj : Function.Injective f := by
    intro a b hab
    by_contra hne
    have hne' : a.1 ≠ b.1 := fun h => hne (Subtype.ext h)
    have h1 : ‖a.1 - (f a).1‖ < δ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hf a
    have h2 : ‖b.1 - (f a).1‖ < δ / 2 := by
      rw [hab]; simpa [Metric.mem_ball, dist_eq_norm] using hf b
    have h3 : ‖a.1 - b.1‖ < δ := by
      calc ‖a.1 - b.1‖ = ‖(a.1 - (f a).1) - (b.1 - (f a).1)‖ := by ring_nf
        _ ≤ ‖a.1 - (f a).1‖ + ‖b.1 - (f a).1‖ := norm_sub_le _ _
        _ < δ / 2 + δ / 2 := add_lt_add h1 h2
        _ = δ := add_halves δ
    linarith [hsep a.1 a.2 b.1 b.2 hne']
  haveI : Finite t := ht_fin.to_subtype
  haveI : Finite B := Finite.of_injective f hfinj
  exact Set.toFinite B

private lemma union_tiles_isClosed {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n)
    (hsep : ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ integers n z, ∀ b ∈ integers n z, a ≠ b → δ ≤ ‖a - b‖)
    {L : Set ℂ} (hL : L ⊆ integers n z) :
    IsClosed (⋃ w ∈ L, (fun t => w + t) '' tile n z) := by
  rcases hsep with ⟨δ, hδ, hsep⟩
  have hT_closed : IsClosed (tile n z) := (tile_isCompact hn hz).isClosed
  refine IsSeqClosed.isClosed ?_
  intro u x hu hlim
  have hchoice : ∀ k : ℕ, ∃ w ∈ L, u k - w ∈ tile n z := by
    intro k
    rcases mem_iUnion₂.mp (hu k) with ⟨w, hw, t, ht, heq⟩
    refine ⟨w, hw, ?_⟩
    have : u k - w = t := by linear_combination -heq
    rwa [this]
  choose w hwL hwt using hchoice
  have hbdd_u : ∃ M : ℝ, ∀ k : ℕ, ‖u k‖ ≤ M := by
    rcases Metric.tendsto_atTop.mp hlim 1 zero_lt_one with ⟨N, hN⟩
    refine ⟨(‖x‖ + 1) + ∑ j ∈ Finset.range N, ‖u j‖, fun k => ?_⟩
    by_cases hk : k < N
    · have hle : ‖u k‖ ≤ ∑ j ∈ Finset.range N, ‖u j‖ :=
        Finset.single_le_sum (fun j _ => norm_nonneg (u j)) (Finset.mem_range.mpr hk)
      linarith [norm_nonneg x]
    · have hk' : N ≤ k := by omega
      have hdist : ‖u k - x‖ < 1 := by simpa [dist_eq_norm] using hN k hk'
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.range N, ‖u j‖ := Finset.sum_nonneg (fun j _ => norm_nonneg (u j))
      have htri : ‖u k‖ ≤ ‖u k - x‖ + ‖x‖ := by
        calc ‖u k‖ = ‖(u k - x) + x‖ := by ring_nf
          _ ≤ ‖u k - x‖ + ‖x‖ := norm_add_le _ _
      linarith
  rcases hbdd_u with ⟨M, hM⟩
  let R_T : ℝ := (n : ℝ) / (‖z‖ - 1)
  have hW_fin : (Set.range w).Finite := by
    refine sep_bounded_finite (M := M + R_T) hδ ?_ ?_
    · rintro a ⟨k, rfl⟩ b ⟨l, rfl⟩ hne
      exact hsep _ (hL (hwL k)) _ (hL (hwL l)) hne
    · rintro a ⟨k, rfl⟩
      have ht_le := tile_bounded hn hz (u k - w k) (hwt k)
      calc ‖w k‖ = ‖u k - (u k - w k)‖ := by ring_nf
        _ ≤ ‖u k‖ + ‖u k - w k‖ := norm_sub_le _ _
        _ ≤ M + R_T := add_le_add (hM k) ht_le
  have : Finite (Set.range w) := hW_fin.to_subtype
  rcases Finite.exists_infinite_fiber (fun k : ℕ => (⟨w k, ⟨k, rfl⟩⟩ : Set.range w)) with ⟨⟨w0, k0, rfl⟩, hinf⟩
  have hinf_set : {k : ℕ | w k = w k0}.Infinite := by
    have h1 := Set.infinite_coe_iff.mp hinf
    convert h1 using 1
    ext k
    simp [Subtype.ext_iff]
  have hfreq : ∃ᶠ k in Filter.atTop, w k = w k0 := by
    rw [Filter.frequently_atTop]
    intro N
    have hsub_inf : ({k : ℕ | w k = w k0} \ (Finset.range N : Set ℕ)).Infinite :=
      hinf_set.diff (Finset.finite_toSet _)
    rcases hsub_inf.nonempty with ⟨k, hk1, hk2⟩
    refine ⟨k, ?_, hk1⟩
    simp only [Finset.coe_range, mem_Iio, not_lt] at hk2
    exact hk2
  have hlim_sub : Filter.Tendsto (fun k => u k - w k0) Filter.atTop (nhds (x - w k0)) :=
    hlim.sub tendsto_const_nhds
  have hmem_T : x - w k0 ∈ tile n z := by
    refine hT_closed.mem_of_frequently_of_tendsto ?_ hlim_sub
    exact Filter.Frequently.mono hfreq (fun k hk => by show u k - w k0 ∈ tile n z; rw [← hk]; exact hwt k)
  exact mem_iUnion₂.mpr ⟨w k0, hwL k0, x - w k0, hmem_T, by ring⟩

private lemma pos_vol_open_inter_tile {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n)
    (hzero : (0 : ℂ) ∈ interior (tile n z))
    {t : ℂ} (ht : t ∈ tile n z) {U : Set ℂ} (hU : IsOpen U) (htU : t ∈ U) :
    0 < volume (U ∩ tile n z) := by
  have hz_ne := z_ne_zero hn hz
  have hinv_lt := norm_inv_z_lt_one hn hz
  have hinv_pos : 0 < ‖z⁻¹‖ := norm_pos_iff.mpr (inv_ne_zero hz_ne)
  rcases Metric.isOpen_iff.mp isOpen_interior (0 : ℂ) hzero with ⟨r, hr, hball_r0⟩
  have hball_r : Metric.ball (0 : ℂ) r ⊆ tile n z := hball_r0.trans interior_subset
  rcases Metric.isOpen_iff.mp hU t htU with ⟨ε, hε, hball_ε⟩
  rcases ht with ⟨d, rfl⟩
  have htend1 : Filter.Tendsto (fun k => ∑ j ∈ Finset.range k, ((d j).val : ℂ) * (z⁻¹) ^ (j + 1))
      Filter.atTop (nhds (digits z d)) := (summable_digits hn hz d).hasSum.tendsto_sum_nat
  have htend2 : Filter.Tendsto (fun k => r * ‖z⁻¹‖ ^ k) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun k => ‖z⁻¹‖ ^ k) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hinv_lt
    simpa using h0.const_mul r
  have hev1 : ∀ᶠ k in Filter.atTop,
      ‖(∑ j ∈ Finset.range k, ((d j).val : ℂ) * (z⁻¹) ^ (j + 1)) - digits z d‖ < ε / 2 := by
    have h := Metric.tendsto_atTop.mp htend1 (ε / 2) (half_pos hε)
    filter_upwards [Filter.eventually_ge_atTop h.choose] with k hk
    simpa [dist_eq_norm] using h.choose_spec k hk
  have hev2 : ∀ᶠ k in Filter.atTop, r * ‖z⁻¹‖ ^ k < ε / 2 := by
    have h := Metric.tendsto_atTop.mp htend2 (ε / 2) (half_pos hε)
    filter_upwards [Filter.eventually_ge_atTop h.choose] with k hk
    have hspec := h.choose_spec k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (le_of_lt hr) (pow_nonneg (norm_nonneg _) k))] at hspec
    exact hspec
  rcases (hev1.and hev2).exists with ⟨k, hk1, hk2⟩
  let p : ℂ := ∑ j ∈ Finset.range k, ((d j).val : ℂ) * (z⁻¹) ^ (j + 1)
  let ρ : ℝ := r * ‖z⁻¹‖ ^ k
  have hρ_pos : 0 < ρ := mul_pos hr (pow_pos hinv_pos k)
  have hsub_tile : Metric.ball p ρ ⊆ tile n z := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    let s : ℂ := z ^ k * (x - p)
    have hs_ball : s ∈ Metric.ball (0 : ℂ) r := by
      rw [Metric.mem_ball, dist_zero_right]
      have hnorm_s : ‖s‖ = ‖z‖ ^ k * ‖x - p‖ := by simp [s, norm_mul, norm_pow]
      rw [hnorm_s]
      have hmul : ‖z‖ ^ k * ρ = r := by
        dsimp [ρ]
        rw [norm_inv, inv_pow]
        have hzn : ‖z‖ ^ k ≠ 0 := pow_ne_zero k (norm_ne_zero_iff.mpr hz_ne)
        field_simp [hzn]
      calc ‖z‖ ^ k * ‖x - p‖ < ‖z‖ ^ k * ρ :=
            mul_lt_mul_of_pos_left hx (pow_pos (norm_pos_iff.mpr hz_ne) k)
        _ = r := hmul
    rcases hball_r hs_ball with ⟨e, he⟩
    refine ⟨fun j => if j < k then d j else e (j - k), ?_⟩
    rw [digits_concat hn hz d e k, he]
    dsimp [s, p]
    have hzk : (z⁻¹) ^ k * z ^ k = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hz_ne, one_pow]
    calc p + (z⁻¹) ^ k * (z ^ k * (x - p))
        = p + ((z⁻¹) ^ k * z ^ k) * (x - p) := by ring
      _ = p + 1 * (x - p) := by rw [hzk]
      _ = x := by ring
  have hsub_U : Metric.ball p ρ ⊆ U := by
    intro x hx
    apply hball_ε
    rw [Metric.mem_ball, dist_eq_norm] at hx ⊢
    calc ‖x - digits z d‖ = ‖(x - p) + (p - digits z d)‖ := by ring_nf
      _ ≤ ‖x - p‖ + ‖p - digits z d‖ := norm_add_le _ _
      _ < ρ + ε / 2 := add_lt_add hx hk1
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := add_halves ε
  exact lt_of_lt_of_le (Metric.measure_ball_pos volume p hρ_pos) (measure_mono (subset_inter hsub_U hsub_tile))

private lemma tile_subset_closure_interior {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n)
    (hzero : (0 : ℂ) ∈ interior (tile n z)) :
    tile n z ⊆ closure (interior (tile n z)) := by
  have hz_ne := z_ne_zero hn hz
  have hinv_lt := norm_inv_z_lt_one hn hz
  have hinv_pos : 0 < ‖z⁻¹‖ := norm_pos_iff.mpr (inv_ne_zero hz_ne)
  rcases Metric.isOpen_iff.mp isOpen_interior (0 : ℂ) hzero with ⟨r, hr, hball_r0⟩
  have hball_r : Metric.ball (0 : ℂ) r ⊆ tile n z := hball_r0.trans interior_subset
  intro t ht
  rw [Metric.mem_closure_iff]
  intro ε hε
  rcases ht with ⟨d, rfl⟩
  have htend1 : Filter.Tendsto (fun k => ∑ j ∈ Finset.range k, ((d j).val : ℂ) * (z⁻¹) ^ (j + 1))
      Filter.atTop (nhds (digits z d)) := (summable_digits hn hz d).hasSum.tendsto_sum_nat
  rcases Metric.tendsto_atTop.mp htend1 ε hε with ⟨k, hk⟩
  let p : ℂ := ∑ j ∈ Finset.range k, ((d j).val : ℂ) * (z⁻¹) ^ (j + 1)
  let ρ : ℝ := r * ‖z⁻¹‖ ^ k
  have hρ_pos : 0 < ρ := mul_pos hr (pow_pos hinv_pos k)
  have hsub_tile : Metric.ball p ρ ⊆ tile n z := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    let s : ℂ := z ^ k * (x - p)
    have hs_ball : s ∈ Metric.ball (0 : ℂ) r := by
      rw [Metric.mem_ball, dist_zero_right]
      have hnorm_s : ‖s‖ = ‖z‖ ^ k * ‖x - p‖ := by simp [s, norm_mul, norm_pow]
      rw [hnorm_s]
      have hmul : ‖z‖ ^ k * ρ = r := by
        dsimp [ρ]
        rw [norm_inv, inv_pow]
        have hzn : ‖z‖ ^ k ≠ 0 := pow_ne_zero k (norm_ne_zero_iff.mpr hz_ne)
        field_simp [hzn]
      calc ‖z‖ ^ k * ‖x - p‖ < ‖z‖ ^ k * ρ :=
            mul_lt_mul_of_pos_left hx (pow_pos (norm_pos_iff.mpr hz_ne) k)
        _ = r := hmul
    rcases hball_r hs_ball with ⟨e, he⟩
    refine ⟨fun j => if j < k then d j else e (j - k), ?_⟩
    rw [digits_concat hn hz d e k, he]
    dsimp [s, p]
    have hzk : (z⁻¹) ^ k * z ^ k = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hz_ne, one_pow]
    calc p + (z⁻¹) ^ k * (z ^ k * (x - p))
        = p + ((z⁻¹) ^ k * z ^ k) * (x - p) := by ring
      _ = p + 1 * (x - p) := by rw [hzk]
      _ = x := by ring
  refine ⟨p, ?_, ?_⟩
  · exact mem_interior.mpr ⟨Metric.ball p ρ, hsub_tile, Metric.isOpen_ball, Metric.mem_ball_self hρ_pos⟩
  · rw [dist_comm]
    exact hk k le_rfl

private lemma eq_of_mem_translate_tile {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n)
    (hdisj : ∀ a ∈ integers n z, ∀ b ∈ integers n z, a ≠ b →
      volume (((fun t => a + t) '' tile n z) ∩ ((fun t => b + t) '' tile n z)) = 0)
    (hzero : (0 : ℂ) ∈ interior (tile n z))
    {a b : ℂ} (ha : a ∈ integers n z) (hb : b ∈ integers n z)
    (hmem : a ∈ (fun t => b + t) '' tile n z) : a = b := by
  by_contra hne
  rcases hmem with ⟨t, ht, hbt⟩
  let U : Set ℂ := (fun x => x - b) '' ((fun s => a + s) '' interior (tile n z))
  have hU_open : IsOpen U := by
    have h1 : IsOpen ((fun s => a + s) '' interior (tile n z)) :=
      (isOpenMap_add_left a) _ isOpen_interior
    have h2 : IsOpen ((fun x => -b + x) '' ((fun s => a + s) '' interior (tile n z))) :=
      (isOpenMap_add_left (-b)) _ h1
    convert h2 using 1
    ext x
    simp [U, sub_eq_add_neg, add_comm]
  have htU : t ∈ U := by
    refine ⟨a, ⟨0, hzero, by simp⟩, ?_⟩
    linear_combination -hbt
  have hpos : 0 < volume (U ∩ tile n z) := pos_vol_open_inter_tile hn hz hzero ht hU_open htU
  have hsub : (fun s => b + s) '' (U ∩ tile n z) ⊆
      ((fun s => a + s) '' tile n z) ∩ ((fun s => b + s) '' tile n z) := by
    rintro x ⟨s, ⟨hsU, hsT⟩, rfl⟩
    refine ⟨?_, ⟨s, hsT, rfl⟩⟩
    rcases hsU with ⟨y, ⟨w, hw, rfl⟩, hyw⟩
    exact ⟨w, interior_subset hw, by linear_combination hyw⟩
  have hvol_eq : volume ((fun s => b + s) '' (U ∩ tile n z)) = volume (U ∩ tile n z) := by
    simpa [image_add_left] using MeasureTheory.measure_preimage_add volume (-b) (U ∩ tile n z)
  have hle : volume (U ∩ tile n z) ≤ 0 := by
    rw [← hvol_eq, ← hdisj a ha b hb hne]
    exact measure_mono hsub
  exact absurd (lt_of_lt_of_le hpos hle) (lt_irrefl 0)

private lemma mul_z_measure_zero {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n)
    {s : Set ℂ} (hs : volume s = 0) : volume ((fun x => z * x) '' s) = 0 := by
  have hz_ne := z_ne_zero hn hz
  let e : ℂ ≃ₗ[ℝ] ℂ :=
    { toFun := fun x => z⁻¹ * x
      map_add' := fun x y => mul_add _ _ _
      map_smul' := fun r x => by simp only [Complex.real_smul, RingHom.id_apply]; ring
      invFun := fun x => z * x
      left_inv := fun x => by simp [hz_ne]
      right_inv := fun x => by simp [hz_ne] }
  have himg : (fun x => z * x) '' s = e ⁻¹' s := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      show z⁻¹ * (z * y) ∈ s
      simpa [hz_ne] using hy
    · intro hx
      refine ⟨z⁻¹ * x, hx, ?_⟩
      simp [hz_ne]
  rw [himg, Measure.addHaar_preimage_linearEquiv volume e s, hs, mul_zero]

private lemma mul_z_add_inj {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n)
    (hvol : 0 < volume (tile n z))
    (hdisj : ∀ a ∈ integers n z, ∀ b ∈ integers n z, a ≠ b →
      volume (((fun t => a + t) '' tile n z) ∩ ((fun t => b + t) '' tile n z)) = 0)
    {y1 y2 : ℂ} (hy1 : y1 ∈ integers n z) (hy2 : y2 ∈ integers n z)
    {d1 d2 : ℕ} (hd1 : d1 < n) (hd2 : d2 < n)
    (heq : z * y1 + (d1 : ℂ) = z * y2 + (d2 : ℂ)) : y1 = y2 ∧ d1 = d2 := by
  have hy_eq : y1 = y2 := by
    by_contra hne
    have hsub : (fun t => (z * y1 + (d1 : ℂ)) + t) '' tile n z ⊆
        (fun x => z * x) '' (((fun t => y1 + t) '' tile n z) ∩ ((fun t => y2 + t) '' tile n z)) := by
      rintro x ⟨t, ht, rfl⟩
      have h1 : (d1 : ℂ) + t ∈ (fun s => z * s) '' tile n z := by
        rw [z_mul_tile hn hz]
        exact mem_iUnion₂.mpr ⟨d1, hd1, t, ht, rfl⟩
      rcases h1 with ⟨s1, hs1, hs1_eq⟩
      dsimp only at hs1_eq
      have h2 : (d2 : ℂ) + t ∈ (fun s => z * s) '' tile n z := by
        rw [z_mul_tile hn hz]
        exact mem_iUnion₂.mpr ⟨d2, hd2, t, ht, rfl⟩
      rcases h2 with ⟨s2, hs2, hs2_eq⟩
      dsimp only at hs2_eq
      have hsame : y1 + s1 = y2 + s2 := by
        have hmul : z * (y1 + s1) = z * (y2 + s2) := by
          calc z * (y1 + s1) = z * y1 + z * s1 := by ring
            _ = z * y1 + ((d1 : ℂ) + t) := by rw [hs1_eq]
            _ = (z * y1 + (d1 : ℂ)) + t := by ring
            _ = (z * y2 + (d2 : ℂ)) + t := by rw [heq]
            _ = z * y2 + ((d2 : ℂ) + t) := by ring
            _ = z * y2 + z * s2 := by rw [← hs2_eq]
            _ = z * (y2 + s2) := by ring
        exact mul_left_cancel₀ (z_ne_zero hn hz) hmul
      refine ⟨y1 + s1, ⟨⟨s1, hs1, rfl⟩, ?_⟩, ?_⟩
      · rw [hsame]; exact ⟨s2, hs2, rfl⟩
      · calc z * (y1 + s1) = z * y1 + z * s1 := by ring
          _ = z * y1 + ((d1 : ℂ) + t) := by rw [hs1_eq]
          _ = z * y1 + (d1 : ℂ) + t := by ring
    have hvol_lhs : volume ((fun t => (z * y1 + (d1 : ℂ)) + t) '' tile n z) = volume (tile n z) := by
      simpa [image_add_left] using MeasureTheory.measure_preimage_add volume (-(z * y1 + (d1 : ℂ))) (tile n z)
    have hvol_rhs : volume ((fun x => z * x) '' (((fun t => y1 + t) '' tile n z) ∩ ((fun t => y2 + t) '' tile n z))) = 0 :=
      mul_z_measure_zero hn hz (hdisj y1 hy1 y2 hy2 hne)
    have hle : volume (tile n z) ≤ 0 := by
      rw [← hvol_lhs, ← hvol_rhs]
      exact measure_mono hsub
    exact absurd (lt_of_lt_of_le hvol hle) (lt_irrefl 0)
  subst hy_eq
  have hd_c : (d1 : ℂ) = (d2 : ℂ) := by linear_combination heq
  exact ⟨rfl, Nat.cast_injective hd_c⟩

private lemma mem_words_of_norm_lt {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n)
    (hdisj : ∀ a ∈ integers n z, ∀ b ∈ integers n z, a ≠ b →
      volume (((fun t => a + t) '' tile n z) ∩ ((fun t => b + t) '' tile n z)) = 0)
    (hzero : (0 : ℂ) ∈ interior (tile n z))
    {r : ℝ} (hr : 0 < r) (hball : Metric.ball (0 : ℂ) r ⊆ tile n z)
    {k : ℕ} {a : ℂ} (ha : a ∈ integers n z) (hnorm : ‖a‖ < r * ‖z‖ ^ k) :
    a ∈ words n z k := by
  have hz_ne := z_ne_zero hn hz
  have hzk_ne : z ^ k ≠ 0 := pow_ne_zero k hz_ne
  have ht_ball : (z ^ k)⁻¹ * a ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right, norm_mul, norm_inv, norm_pow]
    have hpos : 0 < ‖z‖ ^ k := pow_pos (norm_pos_iff.mpr hz_ne) k
    rw [inv_mul_lt_iff₀ hpos]
    linarith
  have ha_mem : a ∈ (fun t => z ^ k * t) '' tile n z :=
    ⟨(z ^ k)⁻¹ * a, hball ht_ball, by simp [hzk_ne]⟩
  rw [pow_z_mul_tile hn hz k] at ha_mem
  rcases mem_iUnion₂.mp ha_mem with ⟨w, hw, t, ht, hwt⟩
  have hwa : a = w := eq_of_mem_translate_tile hn hz hdisj hzero ha (mem_integers_of_words hw) ⟨t, ht, hwt⟩
  rwa [hwa]

private lemma local_shift_A0 {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n)
    (hvol : 0 < volume (tile n z))
    (hdisj : ∀ a ∈ integers n z, ∀ b ∈ integers n z, a ≠ b →
      volume (((fun t => a + t) '' tile n z) ∩ ((fun t => b + t) '' tile n z)) = 0)
    (hzero : (0 : ℂ) ∈ interior (tile n z))
    {r : ℝ} (hr : 0 < r) (hball : Metric.ball (0 : ℂ) r ⊆ tile n z)
    {k : ℕ} (hk : 1 ≤ k) {u : ℂ} (hu : u ∈ integers n z) {x : ℂ}
    (hx : ‖x‖ < r * ‖z‖ ^ k - (n : ℝ) / (‖z‖ - 1)) :
    (x ∈ ⋃ w ∈ (fun y => z * y) '' integers n z, (fun t => w + t) '' tile n z) ↔
    (x + z ^ k * u ∈ ⋃ w ∈ (fun y => z * y) '' integers n z, (fun t => w + t) '' tile n z) := by
  have hRT : ∀ t ∈ tile n z, ‖t‖ ≤ (n : ℝ) / (‖z‖ - 1) := tile_bounded hn hz
  have hz_ne := z_ne_zero hn hz
  constructor
  · intro hmem
    rcases mem_iUnion₂.mp hmem with ⟨w, ⟨y, hy, rfl⟩, t, ht, rfl⟩
    have hwnorm : ‖z * y‖ < r * ‖z‖ ^ k := by
      have ht_le := hRT t ht
      calc ‖z * y‖ = ‖(z * y + t) - t‖ := by ring_nf
        _ ≤ ‖z * y + t‖ + ‖t‖ := norm_sub_le _ _
        _ < (r * ‖z‖ ^ k - (n : ℝ) / (‖z‖ - 1)) + (n : ℝ) / (‖z‖ - 1) := add_lt_add_of_lt_of_le hx ht_le
        _ = r * ‖z‖ ^ k := by ring
    have hzy_w : z * y ∈ words n z k :=
      mem_words_of_norm_lt hn hz hdisj hzero hr hball (mul_z_mem_integers hn hy) hwnorm
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rcases hzy_w with ⟨y', hy', d, hd, hzy_eq⟩
    have hrel_zy : z * y + ((0 : ℕ) : ℂ) = z * y' + (d : ℂ) := by
      simp only [Nat.cast_zero, add_zero]; exact hzy_eq
    have ⟨hy_eq, hd0⟩ := mul_z_add_inj hn hz hvol hdisj hy (mem_integers_of_words hy') (by omega) hd hrel_zy
    subst hy_eq; subst hd0
    have hsum : y + z ^ k' * u ∈ integers n z := words_add_pow_z_mem_integers k' y hy' u hu
    refine mem_iUnion₂.mpr ⟨z * (y + z ^ k' * u), ⟨y + z ^ k' * u, hsum, rfl⟩, t, ht, ?_⟩
    ring
  · intro hmem
    rcases mem_iUnion₂.mp hmem with ⟨w', ⟨y', hy', rfl⟩, t', ht', hwt'⟩
    dsimp only at hwt'
    have hxt : ‖x - t'‖ < r * ‖z‖ ^ k := by
      have ht_le := hRT t' ht'
      calc ‖x - t'‖ ≤ ‖x‖ + ‖t'‖ := norm_sub_le _ _
        _ < (r * ‖z‖ ^ k - (n : ℝ) / (‖z‖ - 1)) + (n : ℝ) / (‖z‖ - 1) := add_lt_add_of_lt_of_le hx ht_le
        _ = r * ‖z‖ ^ k := by ring
    have hzk_ne : z ^ k ≠ 0 := pow_ne_zero k hz_ne
    have hball_mem : (z ^ k)⁻¹ * (x - t') ∈ Metric.ball (0 : ℂ) r := by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, norm_inv, norm_pow]
      rw [inv_mul_lt_iff₀ (pow_pos (norm_pos_iff.mpr hz_ne) k)]
      linarith
    have hxt_mem : x - t' ∈ (fun t => z ^ k * t) '' tile n z :=
      ⟨(z ^ k)⁻¹ * (x - t'), hball hball_mem, by simp [hzk_ne]⟩
    rw [pow_z_mul_tile hn hz k] at hxt_mem
    rcases mem_iUnion₂.mp hxt_mem with ⟨w, hw, s, hs, hws⟩
    dsimp only at hws
    have hzy'_mem : z * y' ∈ (fun t => (w + z ^ k * u) + t) '' tile n z := by
      refine ⟨s, hs, ?_⟩
      show (w + z ^ k * u) + s = z * y'
      linear_combination hws - hwt'
    have hzy'_eq : z * y' = w + z ^ k * u :=
      eq_of_mem_translate_tile hn hz hdisj hzero (mul_z_mem_integers hn hy')
        (words_add_pow_z_mem_integers k w hw u hu) hzy'_mem
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rcases hw with ⟨y, hy, d, hd, rfl⟩
    have hrel : z * y' + ((0 : ℕ) : ℂ) = z * (y + z ^ k' * u) + (d : ℂ) := by
      simp only [Nat.cast_zero, add_zero]
      linear_combination hzy'_eq
    have ⟨_, hd0⟩ := mul_z_add_inj hn hz hvol hdisj hy'
      (words_add_pow_z_mem_integers k' y hy u hu) (by omega) hd hrel
    subst hd0
    refine mem_iUnion₂.mpr ⟨z * y, ⟨y, mem_integers_of_words hy, rfl⟩, t', ht', ?_⟩
    show z * y + t' = x
    simp only [Nat.cast_zero, add_zero] at hzy'_eq
    linear_combination hwt' - hzy'_eq

private lemma local_shift_B2 {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n)
    (hvol : 0 < volume (tile n z))
    (hdisj : ∀ a ∈ integers n z, ∀ b ∈ integers n z, a ≠ b →
      volume (((fun t => a + t) '' tile n z) ∩ ((fun t => b + t) '' tile n z)) = 0)
    (hzero : (0 : ℂ) ∈ interior (tile n z))
    {r : ℝ} (hr : 0 < r) (hball : Metric.ball (0 : ℂ) r ⊆ tile n z)
    {k : ℕ} (hk : 2 ≤ k) {u : ℂ} (hu : u ∈ integers n z) {x : ℂ}
    (hx : ‖x‖ < r * ‖z‖ ^ k - (n : ℝ) / (‖z‖ - 1)) :
    (x ∈ ⋃ w ∈ (fun y => z ^ 2 * y) '' integers n z, (fun t => w + t) '' tile n z) ↔
    (x + z ^ k * u ∈ ⋃ w ∈ (fun y => z ^ 2 * y) '' integers n z, (fun t => w + t) '' tile n z) := by
  have hRT : ∀ t ∈ tile n z, ‖t‖ ≤ (n : ℝ) / (‖z‖ - 1) := tile_bounded hn hz
  have hz_ne := z_ne_zero hn hz
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  constructor
  · intro hmem
    rcases mem_iUnion₂.mp hmem with ⟨w, ⟨y, hy, rfl⟩, t, ht, rfl⟩
    have hwnorm : ‖z ^ 2 * y‖ < r * ‖z‖ ^ (k' + 2) := by
      have ht_le := hRT t ht
      calc ‖z ^ 2 * y‖ = ‖(z ^ 2 * y + t) - t‖ := by ring_nf
        _ ≤ ‖z ^ 2 * y + t‖ + ‖t‖ := norm_sub_le _ _
        _ < (r * ‖z‖ ^ (k' + 2) - (n : ℝ) / (‖z‖ - 1)) + (n : ℝ) / (‖z‖ - 1) := add_lt_add_of_lt_of_le hx ht_le
        _ = r * ‖z‖ ^ (k' + 2) := by ring
    have hz2y_w : z ^ 2 * y ∈ words n z (k' + 2) :=
      mem_words_of_norm_lt hn hz hdisj hzero hr hball (mul_pow_z_mem_integers hn hy 2) hwnorm
    rcases hz2y_w with ⟨w1, hw1, d0, hd0, hw0_eq⟩
    have hrel0 : z * (z * y) + ((0 : ℕ) : ℂ) = z * w1 + (d0 : ℂ) := by
      simp only [Nat.cast_zero, add_zero]; linear_combination hw0_eq
    have ⟨hw1_eq, hd0_zero⟩ := mul_z_add_inj hn hz hvol hdisj (mul_z_mem_integers hn hy)
      (mem_integers_of_words hw1) (by omega) hd0 hrel0
    subst hd0_zero
    rw [← hw1_eq] at hw1
    rcases hw1 with ⟨y1, hy1, d1, hd1, hw1_eq'⟩
    have hrel1 : z * y + ((0 : ℕ) : ℂ) = z * y1 + (d1 : ℂ) := by
      simp only [Nat.cast_zero, add_zero]; linear_combination hw1_eq'
    have ⟨hy_eq, _⟩ := mul_z_add_inj hn hz hvol hdisj hy (mem_integers_of_words hy1) (by omega) hd1 hrel1
    subst hy_eq
    have hsum : y + z ^ k' * u ∈ integers n z := words_add_pow_z_mem_integers k' y hy1 u hu
    refine mem_iUnion₂.mpr ⟨z ^ 2 * (y + z ^ k' * u), ⟨y + z ^ k' * u, hsum, rfl⟩, t, ht, ?_⟩
    ring
  · intro hmem
    rcases mem_iUnion₂.mp hmem with ⟨w', ⟨y', hy', rfl⟩, t', ht', hwt'⟩
    dsimp only at hwt'
    have hxt : ‖x - t'‖ < r * ‖z‖ ^ (k' + 2) := by
      have ht_le := hRT t' ht'
      calc ‖x - t'‖ ≤ ‖x‖ + ‖t'‖ := norm_sub_le _ _
        _ < (r * ‖z‖ ^ (k' + 2) - (n : ℝ) / (‖z‖ - 1)) + (n : ℝ) / (‖z‖ - 1) := add_lt_add_of_lt_of_le hx ht_le
        _ = r * ‖z‖ ^ (k' + 2) := by ring
    have hzk_ne : z ^ (k' + 2) ≠ 0 := pow_ne_zero (k' + 2) hz_ne
    have hball_mem : (z ^ (k' + 2))⁻¹ * (x - t') ∈ Metric.ball (0 : ℂ) r := by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, norm_inv, norm_pow]
      rw [inv_mul_lt_iff₀ (pow_pos (norm_pos_iff.mpr hz_ne) (k' + 2))]
      linarith
    have hxt_mem : x - t' ∈ (fun t => z ^ (k' + 2) * t) '' tile n z :=
      ⟨(z ^ (k' + 2))⁻¹ * (x - t'), hball hball_mem, by simp [hzk_ne]⟩
    rw [pow_z_mul_tile hn hz (k' + 2)] at hxt_mem
    rcases mem_iUnion₂.mp hxt_mem with ⟨w, hw, s, hs, hws⟩
    dsimp only at hws
    have hzy'_mem : z ^ 2 * y' ∈ (fun t => (w + z ^ (k' + 2) * u) + t) '' tile n z :=
      ⟨s, hs, by show (w + z ^ (k' + 2) * u) + s = z ^ 2 * y'; linear_combination hws - hwt'⟩
    have hzy'_eq : z ^ 2 * y' = w + z ^ (k' + 2) * u :=
      eq_of_mem_translate_tile hn hz hdisj hzero (mul_pow_z_mem_integers hn hy' 2)
        (words_add_pow_z_mem_integers (k' + 2) w hw u hu) hzy'_mem
    rcases hw with ⟨w1, hw1, d0, hd0, rfl⟩
    have hrel0 : z * (z * y') + ((0 : ℕ) : ℂ) = z * (w1 + z ^ (k' + 1) * u) + (d0 : ℂ) := by
      simp only [Nat.cast_zero, add_zero]; linear_combination hzy'_eq
    have ⟨hw1_eq, hd0_zero⟩ := mul_z_add_inj hn hz hvol hdisj (mul_z_mem_integers hn hy')
      (words_add_pow_z_mem_integers (k' + 1) w1 hw1 u hu) (by omega) hd0 hrel0
    subst hd0_zero
    rcases hw1 with ⟨y, hy, d1, hd1, rfl⟩
    have hrel1 : z * y' + ((0 : ℕ) : ℂ) = z * (y + z ^ k' * u) + (d1 : ℂ) := by
      simp only [Nat.cast_zero, add_zero]; linear_combination hw1_eq
    have ⟨_, hd1_zero⟩ := mul_z_add_inj hn hz hvol hdisj hy'
      (words_add_pow_z_mem_integers k' y hy u hu) (by omega) hd1 hrel1
    subst hd1_zero
    refine mem_iUnion₂.mpr ⟨z ^ 2 * y, ⟨y, mem_integers_of_words hy, rfl⟩, t', ht', ?_⟩
    simp only [Nat.cast_zero, add_zero] at hzy'_eq
    linear_combination hwt' - hzy'_eq

private lemma period_B2_of_period_A0 {n : ℕ} {z t : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n)
    (hc : Covers n z) (hvol : 0 < volume (tile n z))
    (hdisj : ∀ a ∈ integers n z, ∀ b ∈ integers n z, a ≠ b →
      volume (((fun s => a + s) '' tile n z) ∩ ((fun s => b + s) '' tile n z)) = 0)
    (hsep : ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ integers n z, ∀ b ∈ integers n z, a ≠ b → δ ≤ ‖a - b‖)
    (hzero : (0 : ℂ) ∈ interior (tile n z))
    (hA0 : (fun x => t + x) '' (⋃ w ∈ (fun y => z * y) '' integers n z, (fun s => w + s) '' tile n z) =
      (⋃ w ∈ (fun y => z * y) '' integers n z, (fun s => w + s) '' tile n z))
    (hzA0 : (fun x => t + x) '' ((fun x => z * x) '' (⋃ w ∈ (fun y => z * y) '' integers n z, (fun s => w + s) '' tile n z)) =
      ((fun x => z * x) '' (⋃ w ∈ (fun y => z * y) '' integers n z, (fun s => w + s) '' tile n z))) :
    (fun x => t + x) '' (⋃ w ∈ (fun y => z ^ 2 * y) '' integers n z, (fun s => w + s) '' tile n z) =
      (⋃ w ∈ (fun y => z ^ 2 * y) '' integers n z, (fun s => w + s) '' tile n z) := by
  let A0 : Set ℂ := ⋃ w ∈ (fun y => z * y) '' integers n z, (fun s => w + s) '' tile n z
  let B2 : Set ℂ := ⋃ w ∈ (fun y => z ^ 2 * y) '' integers n z, (fun s => w + s) '' tile n z
  have hB2_closed : IsClosed B2 :=
    union_tiles_isClosed hn hz hsep (by rintro _ ⟨y, hy, rfl⟩; exact mul_pow_z_mem_integers hn hy 2)
  have hS_cnt : (integers n z).Countable := by
    refine Set.countable_iUnion (fun k => ?_)
    induction k with
    | zero => simp [words]
    | succ k ih =>
      have hsub : words n z (k + 1) ⊆ ⋃ d : Fin n, (fun y => z * y + (d.val : ℂ)) '' words n z k := by
        rintro x ⟨y, hy, d, hd, rfl⟩
        exact mem_iUnion.mpr ⟨⟨d, hd⟩, y, hy, rfl⟩
      exact (Set.countable_iUnion (fun d => ih.image _)).mono hsub
  have hdir : ∀ s : ℂ, (fun x => s + x) '' A0 = A0 →
      (fun x => s + x) '' ((fun x => z * x) '' A0) = ((fun x => z * x) '' A0) →
      (fun x => s + x) '' B2 ⊆ B2 := by
    intro s hsA0 hszA0
    rintro x ⟨x0, hx0, rfl⟩
    rcases mem_iUnion₂.mp hx0 with ⟨w, ⟨y, hy, rfl⟩, q, hq, rfl⟩
    have hsub_int : (fun r => (s + z ^ 2 * y) + r) '' interior (tile n z) ⊆ B2 := by
      rintro p ⟨r, hr, rfl⟩
      rcases hc (s + z ^ 2 * y + r) with ⟨b, hb, hbt⟩
      have hp_in_b : s + z ^ 2 * y + r ∈ (fun u => b + u) '' tile n z := ⟨_, hbt, by ring⟩
      have hU_open : IsOpen ((fun r => (s + z ^ 2 * y) + r) '' interior (tile n z)) :=
        (isOpenMap_add_left (s + z ^ 2 * y)) _ isOpen_interior
      have hU_sub_A0 : (fun r => (s + z ^ 2 * y) + r) '' interior (tile n z) ⊆ A0 := by
        rintro v ⟨r', hr', rfl⟩
        rw [← hsA0]
        refine ⟨z ^ 2 * y + r', ?_, by ring⟩
        refine mem_iUnion₂.mpr ⟨z * (z * y), ⟨z * y, mul_z_mem_integers hn hy, rfl⟩, r', interior_subset hr', by ring⟩
      have hU_sub_zA0 : (fun r => (s + z ^ 2 * y) + r) '' interior (tile n z) ⊆ (fun u => z * u) '' A0 := by
        rintro v ⟨r', hr', rfl⟩
        rw [← hszA0]
        refine ⟨z ^ 2 * y + r', ?_, by ring⟩
        have hr'_zt : r' ∈ (fun u => z * u) '' tile n z := by
          rw [z_mul_tile hn hz]
          exact mem_iUnion₂.mpr ⟨0, by omega, r', interior_subset hr', by simp⟩
        rcases hr'_zt with ⟨t0, ht0, ht0_eq⟩
        dsimp only at ht0_eq
        refine ⟨z * y + t0, mem_iUnion₂.mpr ⟨z * y, ⟨y, hy, rfl⟩, t0, ht0, rfl⟩, ?_⟩
        calc z * (z * y + t0) = z ^ 2 * y + z * t0 := by ring
          _ = z ^ 2 * y + r' := by rw [ht0_eq]
      let U0 : Set ℂ := (fun u => u - b) '' ((fun r => (s + z ^ 2 * y) + r) '' interior (tile n z))
      have hU0_open : IsOpen U0 := by
        have h2 := (isOpenMap_add_left (-b)) _ hU_open
        convert h2 using 1
        ext u; simp [U0, sub_eq_add_neg, add_comm]
      have hpos : 0 < volume (U0 ∩ tile n z) :=
        pos_vol_open_inter_tile hn hz hzero hbt hU0_open ⟨s + z ^ 2 * y + r, ⟨r, hr, rfl⟩, rfl⟩
      have hpos_b : 0 < volume (((fun r => (s + z ^ 2 * y) + r) '' interior (tile n z)) ∩
          ((fun u => b + u) '' tile n z)) := by
        have heq : (fun u => b + u) '' (U0 ∩ tile n z) ⊆
            (((fun r => (s + z ^ 2 * y) + r) '' interior (tile n z)) ∩ ((fun u => b + u) '' tile n z)) := by
          rintro v ⟨u, ⟨⟨w0, hw0, rfl⟩, huT⟩, rfl⟩
          refine ⟨?_, ⟨w0 - b, huT, rfl⟩⟩
          show b + (w0 - b) ∈ (fun r => (s + z ^ 2 * y) + r) '' interior (tile n z)
          have : b + (w0 - b) = w0 := by ring
          rwa [this]
        have hvol_eq : volume ((fun u => b + u) '' (U0 ∩ tile n z)) = volume (U0 ∩ tile n z) := by
          simpa [image_add_left] using MeasureTheory.measure_preimage_add volume (-b) (U0 ∩ tile n z)
        exact lt_of_lt_of_le (hvol_eq ▸ hpos) (measure_mono heq)
      rcases integers_decomp hn hb with ⟨b1, hb1, d0, hd0, hb_eq⟩
      have hd0_zero : d0 = 0 := by
        by_contra hd0_ne
        have hzero_A0 : volume (A0 ∩ ((fun u => b + u) '' tile n z)) = 0 := by
          have hsub : A0 ∩ ((fun u => b + u) '' tile n z) ⊆
              ⋃ u ∈ integers n z, (((fun v => z * u + v) '' tile n z) ∩ ((fun v => b + v) '' tile n z)) := by
            rintro v ⟨hvA, hvb⟩
            rcases mem_iUnion₂.mp hvA with ⟨w0, ⟨u, hu, rfl⟩, s0, hs0, rfl⟩
            exact mem_iUnion₂.mpr ⟨u, hu, ⟨s0, hs0, rfl⟩, hvb⟩
          refine measure_mono_null hsub ?_
          refine (measure_biUnion_null_iff hS_cnt).mpr ?_
          intro u hu
          have hne : z * u ≠ b := by
            intro h
            have hrel : z * u + ((0 : ℕ) : ℂ) = z * b1 + (d0 : ℂ) := by
              simp only [Nat.cast_zero, add_zero]; linear_combination h + hb_eq
            have ⟨_, h0⟩ := mul_z_add_inj hn hz hvol hdisj hu hb1 (by omega) hd0 hrel
            exact hd0_ne h0.symm
          exact hdisj (z * u) (mul_z_mem_integers hn hu) b hb hne
        have hle : volume (((fun r => (s + z ^ 2 * y) + r) '' interior (tile n z)) ∩
            ((fun u => b + u) '' tile n z)) ≤ 0 := by
          rw [← hzero_A0]
          exact measure_mono (inter_subset_inter_left _ hU_sub_A0)
        exact absurd (lt_of_lt_of_le hpos_b hle) (lt_irrefl 0)
      subst hd0_zero
      simp only [Nat.cast_zero, add_zero] at hb_eq
      rcases integers_decomp hn hb1 with ⟨b2, hb2, d1, hd1, hb1_eq⟩
      have hd1_zero : d1 = 0 := by
        by_contra hd1_ne
        have hzero_zA0 : volume (((fun u => z * u) '' A0) ∩ ((fun u => b + u) '' tile n z)) = 0 := by
          have hsub : ((fun u => z * u) '' A0) ∩ ((fun u => b + u) '' tile n z) ⊆
              ⋃ p ∈ (integers n z ×ˢ (Finset.range n : Set ℕ)),
                (((fun v => (z ^ 2 * p.1 + (p.2 : ℂ)) + v) '' tile n z) ∩ ((fun v => b + v) '' tile n z)) := by
            rintro v ⟨⟨w0, hw0, rfl⟩, hvb⟩
            rcases mem_iUnion₂.mp hw0 with ⟨u0, ⟨u, hu, rfl⟩, s0, hs0, rfl⟩
            have hzs : z * s0 ∈ (fun r => z * r) '' tile n z := ⟨s0, hs0, rfl⟩
            rw [z_mul_tile hn hz] at hzs
            rcases mem_iUnion₂.mp hzs with ⟨d, hd, s1, hs1, hs1_eq⟩
            dsimp only at hs1_eq
            refine mem_iUnion₂.mpr ⟨(u, d), ⟨hu, Finset.mem_range.mpr hd⟩, ⟨s1, hs1, ?_⟩, hvb⟩
            show z ^ 2 * u + (d : ℂ) + s1 = z * (z * u + s0)
            calc z ^ 2 * u + (d : ℂ) + s1 = z * (z * u) + ((d : ℂ) + s1) := by ring
              _ = z * (z * u) + z * s0 := by rw [hs1_eq]
              _ = z * (z * u + s0) := by ring
          refine measure_mono_null hsub ?_
          refine (measure_biUnion_null_iff (hS_cnt.prod (Finset.finite_toSet _).countable)).mpr ?_
          rintro ⟨u, d⟩ ⟨hu, hd⟩
          have hd' : d < n := Finset.mem_range.mp hd
          have hu_mem : z ^ 2 * u + (d : ℂ) ∈ integers n z := by
            rw [sq, mul_assoc]
            exact step_mem_integers (mul_z_mem_integers hn hu) hd'
          have hne : z ^ 2 * u + (d : ℂ) ≠ b := by
            intro h
            have hrel0 : z * (z * u) + (d : ℂ) = z * b1 + ((0 : ℕ) : ℂ) := by
              simp only [Nat.cast_zero, add_zero]; linear_combination h + hb_eq
            have ⟨hzu_eq, _⟩ := mul_z_add_inj hn hz hvol hdisj (mul_z_mem_integers hn hu) hb1 hd' (by omega) hrel0
            have hrel1 : z * u + ((0 : ℕ) : ℂ) = z * b2 + (d1 : ℂ) := by
              simp only [Nat.cast_zero, add_zero]; linear_combination hzu_eq + hb1_eq
            have ⟨_, h0⟩ := mul_z_add_inj hn hz hvol hdisj hu hb2 (by omega) hd1 hrel1
            exact hd1_ne h0.symm
          exact hdisj _ hu_mem b hb hne
        have hle : volume (((fun r => (s + z ^ 2 * y) + r) '' interior (tile n z)) ∩
            ((fun u => b + u) '' tile n z)) ≤ 0 := by
          rw [← hzero_zA0]
          exact measure_mono (inter_subset_inter_left _ hU_sub_zA0)
        exact absurd (lt_of_lt_of_le hpos_b hle) (lt_irrefl 0)
      subst hd1_zero
      simp only [Nat.cast_zero, add_zero] at hb1_eq
      refine mem_iUnion₂.mpr ⟨z ^ 2 * b2, ⟨b2, hb2, rfl⟩, s + z ^ 2 * y + r - b, hbt, ?_⟩
      rw [hb_eq, hb1_eq]; ring
    have hq_cl : q ∈ closure (interior (tile n z)) := tile_subset_closure_interior hn hz hzero hq
    have hcl_mem : (s + z ^ 2 * y) + q ∈ closure ((fun r => (s + z ^ 2 * y) + r) '' interior (tile n z)) :=
      image_closure_subset_closure_image (continuous_const.add continuous_id) ⟨q, hq_cl, rfl⟩
    have hfin : (s + z ^ 2 * y) + q ∈ B2 := hB2_closed.closure_subset_iff.mpr hsub_int hcl_mem
    show s + (z ^ 2 * y + q) ∈ B2
    have hre : s + (z ^ 2 * y + q) = (s + z ^ 2 * y) + q := by ring
    rwa [hre]
  have hA0' : (fun x => t + x) '' A0 = A0 := hA0
  have hzA0' : (fun x => t + x) '' ((fun x => z * x) '' A0) = (fun x => z * x) '' A0 := hzA0
  have hnegA0 : (fun x => -t + x) '' A0 = A0 := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [← hA0'] at hy
      rcases hy with ⟨w, hw, hwy⟩
      show -t + y ∈ A0
      have hre : -t + y = w := by linear_combination -hwy
      rwa [hre]
    · intro hx
      refine ⟨t + x, ?_, by ring⟩
      rw [← hA0']
      exact ⟨x, hx, rfl⟩
  have hnegzA0 : (fun x => -t + x) '' ((fun x => z * x) '' A0) = (fun x => z * x) '' A0 := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [← hzA0'] at hy
      rcases hy with ⟨w, hw, hwy⟩
      show -t + y ∈ (fun x => z * x) '' A0
      have hre : -t + y = w := by linear_combination -hwy
      rwa [hre]
    · intro hx
      refine ⟨t + x, ?_, by ring⟩
      rw [← hzA0']
      exact ⟨x, hx, rfl⟩
  refine subset_antisymm (hdir t hA0 hzA0) ?_
  intro x hx
  have hmx : -t + x ∈ B2 := hdir (-t) hnegA0 hnegzA0 ⟨x, hx, rfl⟩
  exact ⟨-t + x, hmx, by ring⟩

private lemma local_to_global_discrete {E : Set ℂ} (hE_closed : IsClosed E)
    (hno_line : ∀ u : ℂ, u ≠ 0 → ∃ α : ℝ, (fun x => (α : ℂ) * u + x) '' E ≠ E) :
    ∃ R0 : ℝ, 0 < R0 ∧ ∃ ε0 : ℝ, 0 < ε0 ∧
      ∀ η : ℂ, ‖η‖ < ε0 → (∀ x : ℂ, ‖x‖ < R0 → (x ∈ E ↔ x + η ∈ E)) → η = 0 := by
  by_contra hall
  push_neg at hall
  have hseq : ∀ k : ℕ, ∃ η : ℂ, ‖η‖ < 1 / ((k : ℝ) + 1) ∧
      (∀ x : ℂ, ‖x‖ < (k : ℝ) + 1 → (x ∈ E ↔ x + η ∈ E)) ∧ η ≠ 0 := by
    intro k
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    exact hall ((k : ℝ) + 1) hk (1 / ((k : ℝ) + 1)) (by positivity)
  choose η hη_norm hη_loc hη_ne using hseq
  let u_seq : ℕ → ℂ := fun k => (((‖η k‖)⁻¹ : ℝ) : ℂ) * η k
  have hu_sphere : ∀ k : ℕ, u_seq k ∈ Metric.sphere (0 : ℂ) 1 := by
    intro k
    rw [Metric.mem_sphere, dist_zero_right]
    dsimp [u_seq]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hη_ne k))
  have hsphere_comp : IsCompact (Metric.sphere (0 : ℂ) 1) := isCompact_sphere (0 : ℂ) 1
  rcases hsphere_comp.tendsto_subseq hu_sphere with ⟨u, hu_mem, φ, hφ_mono, hφ_lim⟩
  have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu_mem
  have hu_ne : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu_norm; linarith
  have hstep_int : ∀ k : ℕ, ∀ m : ℤ, ∀ x : ℂ,
      ‖x‖ + 2 * (|m| : ℝ) * ‖η k‖ < (k : ℝ) + 1 → (x ∈ E ↔ x + (m : ℂ) * η k ∈ E) := by
    intro k m
    have hnat : ∀ j : ℕ, ∀ x : ℂ, ‖x‖ + (j : ℝ) * ‖η k‖ < (k : ℝ) + 1 → (x ∈ E ↔ x + (j : ℂ) * η k ∈ E) := by
      intro j
      induction j with
      | zero => intro x _; simp
      | succ j ih =>
        intro x hx
        have hx1 : ‖x‖ + (j : ℝ) * ‖η k‖ < (k : ℝ) + 1 := by
          have : (0 : ℝ) ≤ ‖η k‖ := norm_nonneg _
          push_cast at hx; linarith
        have hx2 : ‖x + (j : ℂ) * η k‖ < (k : ℝ) + 1 := by
          calc ‖x + (j : ℂ) * η k‖ ≤ ‖x‖ + ‖(j : ℂ) * η k‖ := norm_add_le _ _
            _ = ‖x‖ + (j : ℝ) * ‖η k‖ := by rw [norm_mul, Complex.norm_natCast]
            _ < (k : ℝ) + 1 := hx1
        have hstep := hη_loc k (x + (j : ℂ) * η k) hx2
        have heq : x + (j : ℂ) * η k + η k = x + ((j + 1 : ℕ) : ℂ) * η k := by push_cast; ring
        rw [heq] at hstep
        exact (ih x hx1).trans hstep
    intro x hx
    rcases Int.eq_nat_or_neg m with ⟨j, rfl | rfl⟩
    · have habs : (|(j : ℤ)| : ℝ) = (j : ℝ) := by simp
      rw [habs] at hx
      have hx' : ‖x‖ + (j : ℝ) * ‖η k‖ < (k : ℝ) + 1 := by
        have : (0 : ℝ) ≤ (j : ℝ) * ‖η k‖ := mul_nonneg (Nat.cast_nonneg j) (norm_nonneg _)
        linarith
      simpa using hnat j x hx'
    · have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      have habs : |((-(j : ℤ) : ℤ) : ℝ)| = (j : ℝ) := by
        rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg hj_nn]
      rw [habs] at hx
      let y : ℂ := x + (-(j : ℤ) : ℂ) * η k
      have hy : ‖y‖ + (j : ℝ) * ‖η k‖ < (k : ℝ) + 1 := by
        have h1 : ‖y‖ ≤ ‖x‖ + (j : ℝ) * ‖η k‖ := by
          dsimp [y]
          calc ‖x + (-(j : ℤ) : ℂ) * η k‖ ≤ ‖x‖ + ‖(-(j : ℤ) : ℂ) * η k‖ := norm_add_le _ _
            _ = ‖x‖ + (j : ℝ) * ‖η k‖ := by simp [norm_mul]
        linarith
      have hback := hnat j y hy
      have heq : y + (j : ℂ) * η k = x := by dsimp [y]; push_cast; ring
      rw [heq] at hback
      simpa [y] using hback.symm
  have hline : ∀ α : ℝ, (fun x => (α : ℂ) * u + x) '' E = E := by
    have hsub : ∀ α : ℝ, (fun x => (α : ℂ) * u + x) '' E ⊆ E := by
      rintro α _ ⟨x, hx, rfl⟩
      let m : ℕ → ℤ := fun j => ⌊α / ‖η (φ j)‖⌋
      have hη_lim : Filter.Tendsto (fun j => ‖η (φ j)‖) Filter.atTop (nhds 0) := by
        refine squeeze_zero (fun j => norm_nonneg _) (fun j => le_of_lt (hη_norm (φ j))) ?_
        have h1 : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        exact h1.comp hφ_mono.tendsto_atTop
      have hm_lim : Filter.Tendsto (fun j => ((m j : ℝ) : ℂ) * η (φ j)) Filter.atTop (nhds ((α : ℂ) * u)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        have h1 := Metric.tendsto_atTop.mp hη_lim (ε / 2) (half_pos hε)
        have h2 := Metric.tendsto_atTop.mp hφ_lim (ε / (2 * (|α| + 1))) (by positivity)
        rcases h1 with ⟨N1, hN1⟩
        rcases h2 with ⟨N2, hN2⟩
        refine ⟨max N1 N2, fun j hj => ?_⟩
        have hj1 : N1 ≤ j := le_trans (le_max_left _ _) hj
        have hj2 : N2 ≤ j := le_trans (le_max_right _ _) hj
        have hη_pos : 0 < ‖η (φ j)‖ := norm_pos_iff.mpr (hη_ne (φ j))
        have hη_lt : ‖η (φ j)‖ < ε / 2 := by
          have := hN1 j hj1
          rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at this
        have hu_lt : ‖u_seq (φ j) - u‖ < ε / (2 * (|α| + 1)) := by
          simpa [dist_eq_norm] using hN2 j hj2
        have hfloor1 : (m j : ℝ) ≤ α / ‖η (φ j)‖ := Int.floor_le _
        have hfloor2 : α / ‖η (φ j)‖ - 1 < (m j : ℝ) := by linarith [Int.lt_floor_add_one (α / ‖η (φ j)‖)]
        have hdiff_r : |(m j : ℝ) * ‖η (φ j)‖ - α| ≤ ‖η (φ j)‖ := by
          have hle1 : (m j : ℝ) * ‖η (φ j)‖ ≤ α := (le_div_iff₀ hη_pos).mp hfloor1
          have hle2 : α - ‖η (φ j)‖ < (m j : ℝ) * ‖η (φ j)‖ := by
            have := (sub_lt_iff_lt_add.mp hfloor2)
            have hmul := mul_lt_mul_of_pos_right hfloor2 hη_pos
            have hdiv : (α / ‖η (φ j)‖ - 1) * ‖η (φ j)‖ = α - ‖η (φ j)‖ := by
              field_simp [ne_of_gt hη_pos]
            linarith
          rw [abs_le]
          constructor <;> linarith
        have hrew : ((m j : ℝ) : ℂ) * η (φ j) = (((m j : ℝ) * ‖η (φ j)‖ : ℝ) : ℂ) * u_seq (φ j) := by
          dsimp [u_seq]
          have hne_c : ((‖η (φ j)‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hη_pos)
          push_cast
          field_simp [hne_c]
        rw [dist_eq_norm, hrew]
        have hsplit : (((m j : ℝ) * ‖η (φ j)‖ : ℝ) : ℂ) * u_seq (φ j) - (α : ℂ) * u =
            ((((m j : ℝ) * ‖η (φ j)‖ - α : ℝ) : ℂ) * u_seq (φ j)) + (α : ℂ) * (u_seq (φ j) - u) := by
          push_cast; ring
        rw [hsplit]
        have hu1 : ‖u_seq (φ j)‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu_sphere (φ j)
        have hterm1 : ‖((((m j : ℝ) * ‖η (φ j)‖ - α : ℝ) : ℂ) * u_seq (φ j))‖ < ε / 2 := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hu1, mul_one]
          exact lt_of_le_of_lt hdiff_r hη_lt
        have hterm2 : ‖(α : ℂ) * (u_seq (φ j) - u)‖ < ε / 2 := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hle_a : |α| < |α| + 1 := by linarith
          calc |α| * ‖u_seq (φ j) - u‖ ≤ (|α| + 1) * ‖u_seq (φ j) - u‖ :=
                mul_le_mul_of_nonneg_right (le_of_lt hle_a) (norm_nonneg _)
            _ < (|α| + 1) * (ε / (2 * (|α| + 1))) := mul_lt_mul_of_pos_left hu_lt (by positivity)
            _ = ε / 2 := by field_simp
        calc ‖((((m j : ℝ) * ‖η (φ j)‖ - α : ℝ) : ℂ) * u_seq (φ j)) + (α : ℂ) * (u_seq (φ j) - u)‖
            ≤ ‖((((m j : ℝ) * ‖η (φ j)‖ - α : ℝ) : ℂ) * u_seq (φ j))‖ + ‖(α : ℂ) * (u_seq (φ j) - u)‖ := norm_add_le _ _
          _ < ε / 2 + ε / 2 := add_lt_add hterm1 hterm2
          _ = ε := add_halves ε
      have hev_mem : ∀ᶠ j in Filter.atTop, x + ((m j : ℤ) : ℂ) * η (φ j) ∈ E := by
        have hφ_inf : Filter.Tendsto (fun j => (φ j : ℝ) + 1) Filter.atTop Filter.atTop :=
          (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
        have hev1 := hφ_inf.eventually_gt_atTop (‖x‖ + 2 * (|α| + 1))
        filter_upwards [hev1] with j hj
        have hη_pos : 0 < ‖η (φ j)‖ := norm_pos_iff.mpr (hη_ne (φ j))
        have hη_le1 : ‖η (φ j)‖ ≤ 1 := by
          have := hη_norm (φ j)
          have h1 : (1 : ℝ) / ((φ j : ℝ) + 1) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) (φ j)]
          linarith
        have hm_bound : (|m j| : ℝ) * ‖η (φ j)‖ ≤ |α| + 1 := by
          have hfloor1 : (m j : ℝ) ≤ α / ‖η (φ j)‖ := Int.floor_le _
          have hfloor2 : α / ‖η (φ j)‖ - 1 < (m j : ℝ) := by linarith [Int.lt_floor_add_one (α / ‖η (φ j)‖)]
          have hle1 : (m j : ℝ) * ‖η (φ j)‖ ≤ α := (le_div_iff₀ hη_pos).mp hfloor1
          have hle2 : α - ‖η (φ j)‖ < (m j : ℝ) * ‖η (φ j)‖ := by
            have hmul := mul_lt_mul_of_pos_right hfloor2 hη_pos
            have hdiv : (α / ‖η (φ j)‖ - 1) * ‖η (φ j)‖ = α - ‖η (φ j)‖ := by field_simp [ne_of_gt hη_pos]
            linarith
          have habs_m : (|m j| : ℝ) * ‖η (φ j)‖ = |(m j : ℝ) * ‖η (φ j)‖| := by
            rw [abs_mul, abs_of_pos hη_pos]
          rw [habs_m, abs_le]
          constructor
          · linarith [neg_abs_le α]
          · linarith [le_abs_self α]
        exact (hstep_int (φ j) (m j) x (by linarith)).mp hx
      have hlim_x : Filter.Tendsto (fun j => x + ((m j : ℤ) : ℂ) * η (φ j)) Filter.atTop (nhds ((α : ℂ) * u + x)) := by
        have h := tendsto_const_nhds (x := x).add hm_lim
        have heq : (fun j => x + ((m j : ℤ) : ℂ) * η (φ j)) = (fun j => x + ((m j : ℝ) : ℂ) * η (φ j)) := by
          ext j; simp
        rw [heq, add_comm ((α : ℂ) * u) x]
        exact h
      exact hE_closed.mem_of_tendsto hlim_x hev_mem
    intro α
    refine subset_antisymm (hsub α) ?_
    intro x hx
    have hmx : ((-α : ℝ) : ℂ) * u + x ∈ E := hsub (-α) ⟨x, hx, rfl⟩
    refine ⟨((-α : ℝ) : ℂ) * u + x, hmx, ?_⟩
    push_cast; ring
  rcases hno_line u hu_ne with ⟨α, hα⟩
  exact hα (hline α)

private lemma two_re_int_of_trace_denom {n K : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n) (hK : 0 < K)
    (htr : ∀ j : ℕ, ∃ m : ℤ, (K : ℝ) * (2 * (z ^ j).re) = (m : ℝ)) :
    ∃ a : ℤ, z ^ 2 = (a : ℂ) * z - (n : ℂ) := by
  have hz_quad_real : z ^ 2 = ((2 * z.re : ℝ) : ℂ) * z - (n : ℂ) := by
    have hnorm : z.re ^ 2 + z.im ^ 2 = (n : ℝ) := by
      have hns : Complex.normSq z = ‖z‖ ^ 2 := Complex.normSq_eq_norm_sq z
      rw [Complex.normSq_apply] at hns
      nlinarith
    apply Complex.ext
    · simp only [sq, Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.natCast_re, zero_mul, sub_zero]
      linarith
    · simp only [sq, Complex.mul_im, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.natCast_im, zero_mul, add_zero, sub_zero]
      ring
  rcases htr 1 with ⟨m1, hm1⟩
  simp only [pow_one] at hm1
  let r_q : ℚ := (m1 : ℚ) / (K : ℚ)
  let p : ℤ := r_q.num
  let q : ℕ := r_q.den
  have hq_pos : 0 < q := r_q.pos
  have hcop : Nat.Coprime p.natAbs q := r_q.reduced
  have h2re_eq : 2 * z.re = (p : ℝ) / (q : ℝ) := by
    have h1 : 2 * z.re = (m1 : ℝ) / (K : ℝ) := by
      have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hK)
      field_simp [hK'] at hm1 ⊢
      linarith
    have h2 : (r_q : ℝ) = (m1 : ℝ) / (K : ℝ) := by push_cast [r_q]; rfl
    have h3 : (r_q : ℝ) = (p : ℝ) / (q : ℝ) := Rat.cast_def r_q
    linarith
  let u : ℕ → ℤ := Nat.rec 2 (fun j prev =>
    match j with
    | 0 => p
    | _ => 0)
  -- Use explicit two-step recurrence via pair
  let upair : ℕ → ℤ × ℤ := fun j => Nat.rec (2, p) (fun _ pr => (pr.2, p * pr.2 - (n : ℤ) * (q : ℤ) ^ 2 * pr.1)) j
  have hu_val : ∀ j : ℕ, ((upair j).1 : ℝ) = (q : ℝ) ^ j * (2 * (z ^ j).re) ∧
      ((upair j).2 : ℝ) = (q : ℝ) ^ (j + 1) * (2 * (z ^ (j + 1)).re) := by
    intro j
    induction j with
    | zero =>
      refine ⟨by dsimp [upair]; norm_num, ?_⟩
      dsimp [upair]
      simp only [zero_add, pow_one]
      have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hq_pos)
      rw [h2re_eq]
      field_simp [hq_ne]
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      show ((p * (upair j).2 - (n : ℤ) * (q : ℤ) ^ 2 * (upair j).1 : ℤ) : ℝ) =
        (q : ℝ) ^ (j + 1 + 1) * (2 * (z ^ (j + 1 + 1)).re)
      have hz_rec : z ^ (j + 1 + 1) = ((2 * z.re : ℝ) : ℂ) * z ^ (j + 1) - (n : ℂ) * z ^ j := by
        calc z ^ (j + 1 + 1) = z ^ 2 * z ^ j := by ring
          _ = (((2 * z.re : ℝ) : ℂ) * z - (n : ℂ)) * z ^ j := by rw [hz_quad_real]
          _ = ((2 * z.re : ℝ) : ℂ) * z ^ (j + 1) - (n : ℂ) * z ^ j := by ring
      have hre_rec : (z ^ (j + 1 + 1)).re = (2 * z.re) * (z ^ (j + 1)).re - (n : ℝ) * (z ^ j).re := by
        rw [hz_rec]
        simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
      push_cast
      rw [ih.1, ih.2, hre_rec, h2re_eq]
      have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hq_pos)
      field_simp [hq_ne]
      ring
  have hq_eq_one : q = 1 := by
    by_contra hq_ne1
    rcases Nat.exists_prime_and_dvd hq_ne1 with ⟨ℓ, hℓ_prime, hℓ_dvd_q⟩
    have hℓ_not_dvd_p : ¬ ((ℓ : ℤ) ∣ p) := by
      intro hd
      have hd_nat : ℓ ∣ p.natAbs := Int.natCast_dvd.mp hd
      have h1 : ℓ ∣ Nat.gcd p.natAbs q := Nat.dvd_gcd hd_nat hℓ_dvd_q
      rw [hcop.gcd_eq_one] at h1
      exact hℓ_prime.not_dvd_one h1
    have hℓ_prime_int : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ_prime
    have hnot_dvd : ∀ j : ℕ, ¬ ((ℓ : ℤ) ∣ (upair j).2) := by
      intro j
      induction j with
      | zero => exact hℓ_not_dvd_p
      | succ j ih =>
        intro hd
        have hq_dvd_int : (ℓ : ℤ) ∣ (q : ℤ) := by exact_mod_cast hℓ_dvd_q
        have hterm2 : (ℓ : ℤ) ∣ (n : ℤ) * (q : ℤ) ^ 2 * (upair j).1 :=
          dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow hq_dvd_int (by norm_num)) _) _
        have hprod : (ℓ : ℤ) ∣ p * (upair j).2 := by
          have : p * (upair j).2 = (upair (j + 1)).2 + (n : ℤ) * (q : ℤ) ^ 2 * (upair j).1 := by
            show p * (upair j).2 = (p * (upair j).2 - (n : ℤ) * (q : ℤ) ^ 2 * (upair j).1) + _
            ring
          rw [this]
          exact dvd_add hd hterm2
        rcases hℓ_prime_int.dvd_or_dvd hprod with hp | hu
        · exact hℓ_not_dvd_p hp
        · exact ih hu
    let J : ℕ := K + 1
    rcases htr (J + 1) with ⟨mJ, hmJ⟩
    have hreal_eq : ((K : ℤ) * (upair J).2 : ℝ) = (mJ * (q : ℤ) ^ (J + 1) : ℝ) := by
      push_cast
      rw [(hu_val J).2]
      calc (K : ℝ) * ((q : ℝ) ^ (J + 1) * (2 * (z ^ (J + 1)).re))
          = ((K : ℝ) * (2 * (z ^ (J + 1)).re)) * (q : ℝ) ^ (J + 1) := by ring
        _ = (mJ : ℝ) * (q : ℝ) ^ (J + 1) := by rw [hmJ]
    have hint_eq : (K : ℤ) * (upair J).2 = mJ * (q : ℤ) ^ (J + 1) := by exact_mod_cast hreal_eq
    have hdvd_pow : ((ℓ : ℤ) ^ (J + 1)) ∣ (K : ℤ) * (upair J).2 := by
      rw [hint_eq]
      have hq_dvd_int : (ℓ : ℤ) ∣ (q : ℤ) := by exact_mod_cast hℓ_dvd_q
      exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hq_dvd_int (J + 1)) mJ
    have hcop_pow : IsCoprime ((ℓ : ℤ) ^ (J + 1)) (upair J).2 := by
      refine IsCoprime.pow_left ?_
      exact (hℓ_prime_int.irreducible.coprime_iff_not_dvd.mpr (hnot_dvd J))
    have hdvd_K_int : ((ℓ : ℤ) ^ (J + 1)) ∣ (K : ℤ) :=
      hcop_pow.dvd_of_dvd_mul_right hdvd_pow
    have hdvd_K : ℓ ^ (J + 1) ∣ K := by exact_mod_cast hdvd_K_int
    have hle_K : ℓ ^ (J + 1) ≤ K := Nat.le_of_dvd hK hdvd_K
    have h2_le_l : 2 ≤ ℓ := hℓ_prime.two_le
    have hpow_gt : K < 2 ^ (J + 1) := by
      have h1 : K + 1 < 2 ^ (K + 1) := Nat.lt_two_pow_self
      have h2 : 2 ^ (K + 1) ≤ 2 ^ (J + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hpow_le : 2 ^ (J + 1) ≤ ℓ ^ (J + 1) := Nat.pow_le_pow_left h2_le_l (J + 1)
    omega
  rw [hq_eq_one, Nat.cast_one, div_one] at h2re_eq
  refine ⟨p, ?_⟩
  rw [hz_quad_real, h2re_eq]
  push_cast; rfl

private lemma lattice_coset_cover {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n)
    {r : ℝ} (hr : 0 < r)
    (E : Set ℂ) (hE_closed : IsClosed E) (m_deg : ℕ)
    (hE_shift : ∀ k ≥ m_deg, ∀ u ∈ integers n z, ∀ x : ℂ,
      ‖x‖ < r * ‖z‖ ^ k - (n : ℝ) / (‖z‖ - 1) → (x ∈ E ↔ x + z ^ k * u ∈ E))
    (g1 g2 : ℂ) (hdet : g1.re * g2.im - g1.im * g2.re ≠ 0)
    (hg1 : (fun x => g1 + x) '' E = E) (hg2 : (fun x => g2 + x) '' E = E)
    (hno_line : ∀ u : ℂ, u ≠ 0 → ∃ α : ℝ, (fun x => (α : ℂ) * u + x) '' E ≠ E) :
    ∃ F' : Finset ℂ, F'.Nonempty ∧
      ∀ w ∈ integers n z, ∃ q ∈ F', ∃ a b : ℤ, w = q + (a : ℂ) * g1 + (b : ℂ) * g2 := by
  let D : ℝ := g1.re * g2.im - g1.im * g2.re
  have hD : D ≠ 0 := hdet
  let c1 : ℂ → ℝ := fun x => (x.re * g2.im - x.im * g2.re) / D
  let c2 : ℂ → ℝ := fun x => (g1.re * x.im - g1.im * x.re) / D
  have hdecomp : ∀ x : ℂ, (c1 x : ℂ) * g1 + (c2 x : ℂ) * g2 = x := by
    intro x
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      dsimp only [c1, c2]
      field_simp [hD]
      dsimp only [D]; ring
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      dsimp only [c1, c2]
      field_simp [hD]
      dsimp only [D]; ring
  let Γ : Set ℂ := { x : ℂ | ∃ a b : ℤ, x = (a : ℂ) * g1 + (b : ℂ) * g2 }
  have hΓ_per : ∀ γ ∈ Γ, (fun x => γ + x) '' E = E := by
    have hmul_int : ∀ g : ℂ, (fun x => g + x) '' E = E → ∀ m : ℤ, (fun x => (m : ℂ) * g + x) '' E = E := by
      intro g hg
      have hneg : (fun x => -g + x) '' E = E := by
        ext x
        constructor
        · rintro ⟨y, hy, rfl⟩
          rw [← hg] at hy
          rcases hy with ⟨w, hw, hwy⟩
          show -g + y ∈ E
          have hre : -g + y = w := by linear_combination -hwy
          rwa [hre]
        · intro hx
          refine ⟨g + x, ?_, by ring⟩
          rw [← hg]; exact ⟨x, hx, rfl⟩
      have hnat : ∀ k : ℕ, (fun x => (k : ℂ) * g + x) '' E = E := by
        intro k
        induction k with
        | zero => ext x; simp
        | succ k ih =>
          have hcomp : (fun x => ((k + 1 : ℕ) : ℂ) * g + x) '' E =
              (fun x => g + x) '' ((fun x => (k : ℂ) * g + x) '' E) := by
            ext x
            constructor
            · rintro ⟨y, hy, rfl⟩
              exact ⟨(k : ℂ) * g + y, ⟨y, hy, rfl⟩, by push_cast; ring⟩
            · rintro ⟨w, ⟨y, hy, rfl⟩, rfl⟩
              exact ⟨y, hy, by push_cast; ring⟩
          rw [hcomp, ih, hg]
      intro m
      rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
      · simpa using hnat k
      · have hneg_nat : ∀ k : ℕ, (fun x => (-(k : ℤ) : ℂ) * g + x) '' E = E := by
          intro k
          induction k with
          | zero => ext x; simp
          | succ k ih =>
            have hcomp : (fun x => (-((k + 1 : ℕ) : ℤ) : ℂ) * g + x) '' E =
                (fun x => -g + x) '' ((fun x => (-(k : ℤ) : ℂ) * g + x) '' E) := by
              ext x
              constructor
              · rintro ⟨y, hy, rfl⟩
                exact ⟨(-(k : ℤ) : ℂ) * g + y, ⟨y, hy, rfl⟩, by push_cast; ring⟩
              · rintro ⟨w, ⟨y, hy, rfl⟩, rfl⟩
                exact ⟨y, hy, by push_cast; ring⟩
            rw [hcomp, ih, hneg]
        simpa using hneg_nat k
    rintro γ ⟨a, b, rfl⟩
    have hcomp : (fun x => ((a : ℂ) * g1 + (b : ℂ) * g2) + x) '' E =
        (fun x => (a : ℂ) * g1 + x) '' ((fun x => (b : ℂ) * g2 + x) '' E) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨(b : ℂ) * g2 + y, ⟨y, hy, rfl⟩, by ring⟩
      · rintro ⟨w, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨y, hy, by ring⟩
    rw [hcomp, hmul_int g2 hg2 b, hmul_int g1 hg1 a]
  rcases local_to_global_discrete hE_closed hno_line with ⟨R0, hR0, ε0, hε0, hdisc_loc⟩
  let R_T : ℝ := (n : ℝ) / (‖z‖ - 1)
  have hnorm_gt := norm_z_gt_one hn hz
  have htend_pow : Filter.Tendsto (fun k : ℕ => r * ‖z‖ ^ k) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hr (tendsto_pow_atTop_atTop_of_one_lt hnorm_gt)
  rcases ((htend_pow.eventually_gt_atTop (R0 + ε0 + R_T)).and (Filter.eventually_ge_atTop m_deg)).exists with ⟨k0, hk0_big, hk0_ge⟩
  have hsep_X : ∀ u1 ∈ integers n z, ∀ u2 ∈ integers n z, ∀ γ ∈ Γ,
      ‖z ^ k0 * (u2 - u1) - γ‖ < ε0 → z ^ k0 * (u2 - u1) = γ := by
    intro u1 hu1 u2 hu2 γ hγ hlt
    let η : ℂ := z ^ k0 * (u2 - u1) - γ
    have hη_zero : η = 0 := by
      refine hdisc_loc η hlt ?_
      intro x hx
      have hx1 : ‖x‖ < r * ‖z‖ ^ k0 - R_T := by linarith
      have hx2 : ‖x + η‖ < r * ‖z‖ ^ k0 - R_T := by
        calc ‖x + η‖ ≤ ‖x‖ + ‖η‖ := norm_add_le _ _
          _ < R0 + ε0 := add_lt_add hx hlt
          _ < r * ‖z‖ ^ k0 - R_T := by linarith
      have h1 : x ∈ E ↔ x + z ^ k0 * u2 ∈ E := hE_shift k0 hk0_ge u2 hu2 x hx1
      have h2 : x + η ∈ E ↔ (x + η) + z ^ k0 * u1 ∈ E := hE_shift k0 hk0_ge u1 hu1 (x + η) hx2
      have h3 : (x + η) + z ^ k0 * u1 ∈ E ↔ x + z ^ k0 * u2 ∈ E := by
        have heq : x + z ^ k0 * u2 = γ + ((x + η) + z ^ k0 * u1) := by dsimp [η]; ring
        rw [heq]
        have hper_γ := hΓ_per γ hγ
        constructor
        · intro h; rw [← hper_γ]; exact ⟨_, h, rfl⟩
        · intro h; rw [← hper_γ] at h; rcases h with ⟨y, hy, hy_eq⟩
          have : y = (x + η) + z ^ k0 * u1 := by linear_combination hy_eq
          rwa [← this]
      exact h1.trans (h3.symm.trans h2.symm)
    exact sub_eq_zero.mp hη_zero
  let P_set : Set ℂ := { y : ℂ | ∃ u ∈ integers n z, ∃ γ ∈ Γ, y = z ^ k0 * u + γ ∧ ‖y‖ ≤ ‖g1‖ + ‖g2‖ }
  have hP_fin : P_set.Finite := by
    refine sep_bounded_finite (M := ‖g1‖ + ‖g2‖) hε0 ?_ (fun y hy => by rcases hy with ⟨_, _, _, _, _, h⟩; exact h)
    rintro y1 ⟨u1, hu1, γ1, ⟨a1, b1, rfl⟩, rfl, _⟩ y2 ⟨u2, hu2, γ2, ⟨a2, b2, rfl⟩, rfl, _⟩ hne
    by_contra hlt
    push_neg at hlt
    have hγ_mem : ((a2 - a1 : ℤ) : ℂ) * g1 + ((b2 - b1 : ℤ) : ℂ) * g2 ∈ Γ := ⟨a2 - a1, b2 - b1, rfl⟩
    have hdiff : z ^ k0 * (u1 - u2) - (((a2 - a1 : ℤ) : ℂ) * g1 + ((b2 - b1 : ℤ) : ℂ) * g2) =
        (z ^ k0 * u1 + ((a1 : ℂ) * g1 + (b1 : ℂ) * g2)) - (z ^ k0 * u2 + ((a2 : ℂ) * g1 + (b2 : ℂ) * g2)) := by
      push_cast; ring
    rw [← hdiff] at hlt
    have heq := hsep_X u2 hu2 u1 hu1 _ hγ_mem hlt
    apply hne
    push_cast at heq
    linear_combination heq
  let F : Finset ℂ := hP_fin.toFinset
  have hzk0_cov : ∀ u ∈ integers n z, ∃ q ∈ F, ∃ γ ∈ Γ, z ^ k0 * u = q + γ := by
    intro u hu
    let x := z ^ k0 * u
    let a : ℤ := ⌊c1 x⌋
    let b : ℤ := ⌊c2 x⌋
    let q : ℂ := x - ((a : ℂ) * g1 + (b : ℂ) * g2)
    have hq_norm : ‖q‖ ≤ ‖g1‖ + ‖g2‖ := by
      have hq_eq : q = (((c1 x - (a : ℝ)) : ℝ) : ℂ) * g1 + (((c2 x - (b : ℝ)) : ℝ) : ℂ) * g2 := by
        dsimp [q]
        conv_lhs => rw [← hdecomp x]
        push_cast; ring
      rw [hq_eq]
      have h1_nonneg : 0 ≤ c1 x - (a : ℝ) := sub_nonneg.mpr (Int.floor_le _)
      have h1_le : c1 x - (a : ℝ) ≤ 1 := by linarith [Int.lt_floor_add_one (c1 x)]
      have h2_nonneg : 0 ≤ c2 x - (b : ℝ) := sub_nonneg.mpr (Int.floor_le _)
      have h2_le : c2 x - (b : ℝ) ≤ 1 := by linarith [Int.lt_floor_add_one (c2 x)]
      calc ‖(((c1 x - (a : ℝ)) : ℝ) : ℂ) * g1 + (((c2 x - (b : ℝ)) : ℝ) : ℂ) * g2‖
          ≤ ‖(((c1 x - (a : ℝ)) : ℝ) : ℂ) * g1‖ + ‖(((c2 x - (b : ℝ)) : ℝ) : ℂ) * g2‖ := norm_add_le _ _
        _ = |c1 x - (a : ℝ)| * ‖g1‖ + |c2 x - (b : ℝ)| * ‖g2‖ := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        _ = (c1 x - (a : ℝ)) * ‖g1‖ + (c2 x - (b : ℝ)) * ‖g2‖ := by
            rw [abs_of_nonneg h1_nonneg, abs_of_nonneg h2_nonneg]
        _ ≤ 1 * ‖g1‖ + 1 * ‖g2‖ := add_le_add (mul_le_mul_of_nonneg_right h1_le (norm_nonneg _))
            (mul_le_mul_of_nonneg_right h2_le (norm_nonneg _))
        _ = ‖g1‖ + ‖g2‖ := by ring
    have hq_mem : q ∈ F := by
      rw [Set.Finite.mem_toFinset]
      refine ⟨u, hu, ((-a : ℤ) : ℂ) * g1 + ((-b : ℤ) : ℂ) * g2, ⟨-a, -b, rfl⟩, ?_, hq_norm⟩
      dsimp [q, x]; push_cast; ring
    exact ⟨q, hq_mem, (a : ℂ) * g1 + (b : ℂ) * g2, ⟨a, b, rfl⟩, by dsimp [q, x]; ring⟩
  have hWk0_fin : (words n z k0).Finite := by
    have hrec : ∀ k : ℕ, (words n z k).Finite := by
      intro k
      induction k with
      | zero => simp [words]
      | succ k ih =>
        have hsub : words n z (k + 1) ⊆ ⋃ d : Fin n, (fun y => z * y + (d.val : ℂ)) '' words n z k := by
          rintro x ⟨y, hy, d, hd, rfl⟩
          exact mem_iUnion.mpr ⟨⟨d, hd⟩, y, hy, rfl⟩
        exact (Set.finite_iUnion (fun d => ih.image _)).subset hsub
    exact hrec k0
  have hS_decomp_k0 : ∀ w ∈ integers n z, ∃ u ∈ integers n z, ∃ r0 ∈ words n z k0, w = z ^ k0 * u + r0 := by
    have hrec : ∀ k : ℕ, ∀ w ∈ integers n z, ∃ u ∈ integers n z, ∃ r0 ∈ words n z k, w = z ^ k * u + r0 := by
      intro k
      induction k with
      | zero =>
        intro w hw
        exact ⟨w, hw, 0, rfl, by ring⟩
      | succ k ih =>
        intro w hw
        rcases integers_decomp hn hw with ⟨y, hy, d, hd, rfl⟩
        rcases ih y hy with ⟨u, hu, r0, hr0, rfl⟩
        exact ⟨u, hu, z * r0 + (d : ℂ), ⟨r0, hr0, d, hd, rfl⟩, by ring⟩
    exact hrec k0
  let F' : Finset ℂ := (F ×ˢ hWk0_fin.toFinset).image (fun p => p.1 + p.2)
  have hS_in_F' : ∀ w ∈ integers n z, ∃ q ∈ F', ∃ a b : ℤ, w = q + (a : ℂ) * g1 + (b : ℂ) * g2 := by
    intro w hw
    rcases hS_decomp_k0 w hw with ⟨u, hu, r0, hr0, rfl⟩
    rcases hzk0_cov u hu with ⟨q0, hq0, γ, ⟨a, b, rfl⟩, hqu⟩
    refine ⟨q0 + r0, Finset.mem_image.mpr ⟨(q0, r0), Finset.mem_product.mpr ⟨hq0, hWk0_fin.mem_toFinset.mpr hr0⟩, rfl⟩, a, b, ?_⟩
    rw [hqu]; ring
  have hF'_ne : F'.Nonempty := by
    rcases hS_in_F' 0 (zero_mem_integers n z) with ⟨q, hq, _⟩
    exact ⟨q, hq⟩
  exact ⟨F', hF'_ne, hS_in_F'⟩

private lemma box_lower_bound {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n)
    (hc : Covers n z) (g1 g2 : ℂ) (hdet : g1.re * g2.im - g1.im * g2.re ≠ 0)
    (F' : Finset ℂ) (hF'_ne : F'.Nonempty)
    (hS_in_F' : ∀ w ∈ integers n z, ∃ q ∈ F', ∃ a b : ℤ, w = q + (a : ℂ) * g1 + (b : ℂ) * g2) :
    ∃ c_dens : ℝ, 0 < c_dens ∧ ∃ L0 : ℕ, ∀ L : ℕ, L0 ≤ L →
      ∃ S_L : Finset ℂ,
        (∀ x ∈ S_L, x ∈ integers n z ∧ ∃ q ∈ F',
          ∃ p ∈ Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ),
            x = q + ((p.1 : ℂ) * g1 + (p.2 : ℂ) * g2)) ∧
        c_dens * (L : ℝ) ^ 2 ≤ (S_L.card : ℝ) := by
  classical
  let D : ℝ := g1.re * g2.im - g1.im * g2.re
  have hD : D ≠ 0 := hdet
  let c1 : ℂ → ℝ := fun x => (x.re * g2.im - x.im * g2.re) / D
  let c2 : ℂ → ℝ := fun x => (g1.re * x.im - g1.im * x.re) / D
  have hc1_lin : ∀ a b : ℝ, c1 ((a : ℂ) * g1 + (b : ℂ) * g2) = a := by
    intro a b
    dsimp only [c1]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    field_simp [hD]
    dsimp only [D]; ring
  have hc2_lin : ∀ a b : ℝ, c2 ((a : ℂ) * g1 + (b : ℂ) * g2) = b := by
    intro a b
    dsimp only [c2]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    field_simp [hD]
    dsimp only [D]; ring
  let C_coord : ℝ := (2 * ‖g1‖ + 2 * ‖g2‖ + 1) / |D|
  have hC_pos : 0 < C_coord := by
    have : 0 < |D| := abs_pos.mpr hD
    have : 0 < 2 * ‖g1‖ + 2 * ‖g2‖ + 1 := by linarith [norm_nonneg g1, norm_nonneg g2]
    positivity
  have hc_bound : ∀ x : ℂ, |c1 x| ≤ C_coord * ‖x‖ ∧ |c2 x| ≤ C_coord * ‖x‖ := by
    intro x
    have hre : |x.re| ≤ ‖x‖ := Complex.abs_re_le_norm x
    have him : |x.im| ≤ ‖x‖ := Complex.abs_im_le_norm x
    have hg1re : |g1.re| ≤ ‖g1‖ := Complex.abs_re_le_norm g1
    have hg1im : |g1.im| ≤ ‖g1‖ := Complex.abs_im_le_norm g1
    have hg2re : |g2.re| ≤ ‖g2‖ := Complex.abs_re_le_norm g2
    have hg2im : |g2.im| ≤ ‖g2‖ := Complex.abs_im_le_norm g2
    have hD_pos : 0 < |D| := abs_pos.mpr hD
    constructor
    · dsimp only [c1, C_coord]
      rw [abs_div, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hD_pos)
      calc |x.re * g2.im - x.im * g2.re| ≤ |x.re * g2.im| + |x.im * g2.re| := abs_sub _ _
        _ = |x.re| * |g2.im| + |x.im| * |g2.re| := by rw [abs_mul, abs_mul]
        _ ≤ ‖x‖ * ‖g2‖ + ‖x‖ * ‖g2‖ := add_le_add (mul_le_mul hre hg2im (abs_nonneg _) (norm_nonneg _))
            (mul_le_mul him hg2re (abs_nonneg _) (norm_nonneg _))
        _ ≤ (2 * ‖g1‖ + 2 * ‖g2‖ + 1) * ‖x‖ := by nlinarith [norm_nonneg x, norm_nonneg g1, norm_nonneg g2]
    · dsimp only [c2, C_coord]
      rw [abs_div, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hD_pos)
      calc |g1.re * x.im - g1.im * x.re| ≤ |g1.re * x.im| + |g1.im * x.re| := abs_sub _ _
        _ = |g1.re| * |x.im| + |g1.im| * |x.re| := by rw [abs_mul, abs_mul]
        _ ≤ ‖g1‖ * ‖x‖ + ‖g1‖ * ‖x‖ := add_le_add (mul_le_mul hg1re him (abs_nonneg _) (norm_nonneg _))
            (mul_le_mul hg1im hre (abs_nonneg _) (norm_nonneg _))
        _ ≤ (2 * ‖g1‖ + 2 * ‖g2‖ + 1) * ‖x‖ := by nlinarith [norm_nonneg x, norm_nonneg g1, norm_nonneg g2]
  let R_T : ℝ := (n : ℝ) / (‖z‖ - 1)
  let M_F : ℝ := F'.sup' hF'_ne (fun q => ‖q‖)
  have hMF_bound : ∀ q ∈ F', ‖q‖ ≤ M_F := fun q hq => Finset.le_sup' (f := fun q => ‖q‖) hq
  have hT_vol_lt_top : volume (tile n z) < ⊤ := by
    refine lt_of_le_of_lt (measure_mono (t := Metric.closedBall (0 : ℂ) R_T) ?_) measure_closedBall_lt_top
    intro t ht
    rw [Metric.mem_closedBall, dist_zero_right]
    exact tile_bounded hn hz t ht
  let volT1 : ℝ := (volume (tile n z)).toReal + 1
  have hvolT1_pos : 0 < volT1 := by linarith [ENNReal.toReal_nonneg (a := volume (tile n z))]
  let c_in : ℝ := 1 / (2 * C_coord)
  have hcin_pos : 0 < c_in := by positivity
  let c_dens : ℝ := (Real.pi * c_in ^ 2) / volT1
  have hcdens_pos : 0 < c_dens := by
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  let L0 : ℕ := Nat.ceil (2 * C_coord * (R_T + M_F + 1)) + 1
  refine ⟨c_dens, hcdens_pos, L0, fun L hL => ?_⟩
  let boxL : Finset (ℤ × ℤ) := Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)
  let cand : Finset ℂ := (F' ×ˢ boxL).image (fun qp => qp.1 + ((qp.2.1 : ℂ) * g1 + (qp.2.2 : ℂ) * g2))
  let S_L : Finset ℂ := cand.filter (fun x => x ∈ integers n z)
  refine ⟨S_L, ?_, ?_⟩
  · intro x hx
    dsimp only [S_L] at hx
    rw [Finset.mem_filter] at hx
    rcases Finset.mem_image.mp hx.1 with ⟨⟨q, p⟩, hqp, rfl⟩
    rcases Finset.mem_product.mp hqp with ⟨hq, hp⟩
    exact ⟨hx.2, q, hq, p, hp, rfl⟩
  · have hcov_ball : Metric.ball (0 : ℂ) (c_in * (L : ℝ)) ⊆ ⋃ x ∈ (S_L : Set ℂ), (fun t => x + t) '' tile n z := by
      intro y hy
      rw [Metric.mem_ball, dist_zero_right] at hy
      rcases hc y with ⟨a, ha, hat⟩
      rcases hS_in_F' a ha with ⟨q, hq, a1, a2, ha_eq⟩
      have ht_le : ‖y - a‖ ≤ R_T := tile_bounded hn hz (y - a) hat
      have hq_le : ‖q‖ ≤ M_F := hMF_bound q hq
      have hlat_norm : ‖(a1 : ℂ) * g1 + (a2 : ℂ) * g2‖ ≤ c_in * (L : ℝ) + R_T + M_F := by
        have h1 : (a1 : ℂ) * g1 + (a2 : ℂ) * g2 = y - (y - a) - q := by linear_combination -ha_eq
        rw [h1]
        linarith [norm_sub_le (y - (y - a)) q, norm_sub_le y (y - a), hy, ht_le, hq_le]
      have hc12 := hc_bound ((a1 : ℂ) * g1 + (a2 : ℂ) * g2)
      have ha1_eq : c1 ((a1 : ℂ) * g1 + (a2 : ℂ) * g2) = (a1 : ℝ) := by
        simpa using hc1_lin (a1 : ℝ) (a2 : ℝ)
      have ha2_eq : c2 ((a1 : ℂ) * g1 + (a2 : ℂ) * g2) = (a2 : ℝ) := by
        simpa using hc2_lin (a1 : ℝ) (a2 : ℝ)
      rw [ha1_eq, ha2_eq] at hc12
      have hL0_le : 2 * C_coord * (R_T + M_F + 1) ≤ (L : ℝ) := by
        have h1 : 2 * C_coord * (R_T + M_F + 1) ≤ (Nat.ceil (2 * C_coord * (R_T + M_F + 1)) : ℝ) :=
          Nat.le_ceil _
        have h2 : (Nat.ceil (2 * C_coord * (R_T + M_F + 1)) : ℝ) ≤ (L0 : ℝ) := by
          dsimp [L0]; push_cast; linarith
        have h3 : (L0 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
        linarith
      have hCmul : C_coord * (c_in * (L : ℝ) + R_T + M_F) ≤ (L : ℝ) := by
        have hcin_mul : C_coord * c_in = 1 / 2 := by
          dsimp [c_in]; field_simp [ne_of_gt hC_pos]
        have h1 : C_coord * (c_in * (L : ℝ)) = (L : ℝ) / 2 := by
          calc C_coord * (c_in * (L : ℝ)) = (C_coord * c_in) * (L : ℝ) := by ring
            _ = (1 / 2) * (L : ℝ) := by rw [hcin_mul]
            _ = (L : ℝ) / 2 := by ring
        have h2 : C_coord * (R_T + M_F) ≤ (L : ℝ) / 2 := by
          have : C_coord * (R_T + M_F) ≤ C_coord * (R_T + M_F + 1) := by nlinarith [hC_pos]
          linarith
        nlinarith
      have ha1_abs : |(a1 : ℝ)| ≤ (L : ℝ) := le_trans hc12.1 (le_trans (mul_le_mul_of_nonneg_left hlat_norm (le_of_lt hC_pos)) hCmul)
      have ha2_abs : |(a2 : ℝ)| ≤ (L : ℝ) := le_trans hc12.2 (le_trans (mul_le_mul_of_nonneg_left hlat_norm (le_of_lt hC_pos)) hCmul)
      have ha1_mem : a1 ∈ Finset.Icc (-(L : ℤ)) (L : ℤ) := by
        rw [Finset.mem_Icc]; rw [abs_le] at ha1_abs
        exact ⟨by exact_mod_cast ha1_abs.1, by exact_mod_cast ha1_abs.2⟩
      have ha2_mem : a2 ∈ Finset.Icc (-(L : ℤ)) (L : ℤ) := by
        rw [Finset.mem_Icc]; rw [abs_le] at ha2_abs
        exact ⟨by exact_mod_cast ha2_abs.1, by exact_mod_cast ha2_abs.2⟩
      have ha_in_SL : a ∈ S_L := by
        dsimp only [S_L]
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_image.mpr ⟨(q, (a1, a2)), Finset.mem_product.mpr ⟨hq, Finset.mem_product.mpr ⟨ha1_mem, ha2_mem⟩⟩, ?_⟩, ha⟩
        linear_combination -ha_eq
      exact mem_iUnion₂.mpr ⟨a, ha_in_SL, y - a, hat, by ring⟩
    have hvol_le : volume (Metric.ball (0 : ℂ) (c_in * (L : ℝ))) ≤ (S_L.card : ENNReal) * volume (tile n z) := by
      calc volume (Metric.ball (0 : ℂ) (c_in * (L : ℝ)))
          ≤ volume (⋃ x ∈ (S_L : Set ℂ), (fun t => x + t) '' tile n z) := measure_mono hcov_ball
        _ ≤ ∑ x ∈ S_L, volume ((fun t => x + t) '' tile n z) := measure_biUnion_finset_le S_L _
        _ = ∑ _x ∈ S_L, volume (tile n z) := by
            refine Finset.sum_congr rfl (fun x _ => ?_)
            simpa [image_add_left] using MeasureTheory.measure_preimage_add volume (-x) (tile n z)
        _ = (S_L.card : ENNReal) * volume (tile n z) := by simp
    rw [Complex.volume_ball] at hvol_le
    have hfin_rhs : (S_L.card : ENNReal) * volume (tile n z) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ne_of_lt hT_vol_lt_top)
    have hreal_le := ENNReal.toReal_mono hfin_rhs hvol_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (mul_nonneg (le_of_lt hcin_pos) (Nat.cast_nonneg L)),
      ENNReal.coe_toReal, ENNReal.toReal_mul, ENNReal.toReal_natCast] at hreal_le
    change (c_in * (L : ℝ)) ^ 2 * Real.pi ≤ (S_L.card : ℝ) * (volume (tile n z)).toReal at hreal_le
    have h1 : (c_in * (L : ℝ)) ^ 2 * Real.pi ≤ (S_L.card : ℝ) * volT1 := by
      dsimp [volT1]
      have hcard_nn : (0 : ℝ) ≤ (S_L.card : ℝ) := Nat.cast_nonneg _
      nlinarith
    dsimp [c_dens]
    rw [div_mul_eq_mul_div, div_le_iff₀ hvolT1_pos]
    nlinarith

private lemma quad_of_coset_cover {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n)
    (hc : Covers n z) (g1 g2 : ℂ) (hdet : g1.re * g2.im - g1.im * g2.re ≠ 0)
    (F' : Finset ℂ) (hF'_ne : F'.Nonempty)
    (hS_in_F' : ∀ w ∈ integers n z, ∃ q ∈ F', ∃ a b : ℤ, w = q + (a : ℂ) * g1 + (b : ℂ) * g2) :
    ∃ a : ℤ, z ^ 2 = (a : ℂ) * z - (n : ℂ) := by
  classical
  let D : ℝ := g1.re * g2.im - g1.im * g2.re
  have hD : D ≠ 0 := hdet
  let c1 : ℂ → ℝ := fun x => (x.re * g2.im - x.im * g2.re) / D
  let c2 : ℂ → ℝ := fun x => (g1.re * x.im - g1.im * x.re) / D
  have hc1_lin : ∀ a b : ℝ, c1 ((a : ℂ) * g1 + (b : ℂ) * g2) = a := by
    intro a b
    dsimp only [c1]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    field_simp [hD]
    dsimp only [D]; ring
  have hc2_lin : ∀ a b : ℝ, c2 ((a : ℂ) * g1 + (b : ℂ) * g2) = b := by
    intro a b
    dsimp only [c2]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    field_simp [hD]
    dsimp only [D]; ring
  have htr_formula : ∀ w : ℂ, c1 (w * g1) + c2 (w * g2) = 2 * w.re := by
    intro w
    dsimp only [c1, c2]
    simp only [Complex.mul_re, Complex.mul_im]
    field_simp [hD]
    dsimp only [D]; ring
  let Γ : Set ℂ := { x : ℂ | ∃ a b : ℤ, x = (a : ℂ) * g1 + (b : ℂ) * g2 }
  let box (L : ℕ) : Finset (ℤ × ℤ) := Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)
  have hbox_card : ∀ L : ℕ, ((box L).card : ℝ) = (2 * (L : ℝ) + 1) ^ 2 := by
    intro L
    dsimp [box]
    rw [Finset.card_product, Int.card_Icc]
    have h1 : (L : ℤ) + 1 - -(L : ℤ) = 2 * (L : ℤ) + 1 := by ring
    rw [h1]
    have h2 : (2 * (L : ℤ) + 1).toNat = 2 * L + 1 := by omega
    rw [h2]
    push_cast; ring
  let lat_pt (p : ℤ × ℤ) : ℂ := (p.1 : ℂ) * g1 + (p.2 : ℂ) * g2
  rcases box_lower_bound hn hz hc g1 g2 hdet F' hF'_ne hS_in_F' with ⟨c_dens, hcdens_pos, L0, hS_box_lower⟩
  let K_bound : ℕ := Nat.ceil (6 * (F'.card : ℝ) ^ 2 / c_dens) + 1
  have hK_pos : 0 < K_bound.factorial := Nat.factorial_pos K_bound
  have hmul_pow_in_Γ : ∀ j : ℕ, ∀ p : ℤ × ℤ,
      ((K_bound.factorial : ℂ) * (z ^ j * lat_pt p)) ∈ Γ := by
    intro j
    have hindex_bound : ∀ reps : Finset (ℤ × ℤ),
        (∀ r1 ∈ reps, ∀ r2 ∈ reps, r1 ≠ r2 → z ^ j * lat_pt (r1 - r2) ∉ Γ) →
        reps.card ≤ K_bound := by
      intro reps hreps
      let D_max : ℕ := reps.sup (fun p => max p.1.natAbs p.2.natAbs)
      let L : ℕ := max L0 (max (10 * D_max) 10)
      have hL_ge0 : L0 ≤ L := le_max_left _ _
      have hL_geD : 10 * D_max ≤ L := le_trans (le_max_left _ _) (le_max_right _ _)
      have hL_ge10 : 10 ≤ L := le_trans (le_max_right _ _) (le_max_right _ _)
      rcases hS_box_lower L hL_ge0 with ⟨S_L, hSL_mem, hSL_card⟩
      have hassign : ∀ x : S_L, ∃ pr : ℂ × ℂ, pr ∈ F' ×ˢ F' ∧
          (∃ p ∈ box L, x.1 = pr.1 + lat_pt p) ∧ (∃ γ ∈ Γ, z ^ j * x.1 = pr.2 + γ) := by
        intro x
        rcases hSL_mem x.1 x.2 with ⟨hxS, q1, hq1, p, hp, hxq1⟩
        have hzxS : z ^ j * x.1 ∈ integers n z := mul_pow_z_mem_integers hn hxS j
        rcases hS_in_F' (z ^ j * x.1) hzxS with ⟨q2, hq2, b1, b2, hzq2⟩
        exact ⟨(q1, q2), Finset.mem_product.mpr ⟨hq1, hq2⟩, ⟨p, hp, hxq1⟩,
          ⟨(b1 : ℂ) * g1 + (b2 : ℂ) * g2, ⟨b1, b2, rfl⟩, by linear_combination hzq2⟩⟩
      choose bucket hbucket_mem hbucket1 hbucket2 using hassign
      have hF'2_ne : (F' ×ˢ F').Nonempty := hF'_ne.product hF'_ne
      have hsum_card : ∑ pr ∈ F' ×ˢ F', (S_L.attach.filter (fun x => bucket x = pr)).card = S_L.card := by
        have h1 := Finset.card_eq_sum_card_fiberwise (s := S_L.attach) (t := F' ×ˢ F')
          (f := bucket) (fun x _ => hbucket_mem x)
        rw [Finset.card_attach] at h1
        exact h1.symm
      have hex_big : ∃ pr ∈ F' ×ˢ F',
          (S_L.card : ℝ) / ((F'.card : ℝ) ^ 2) ≤ ((S_L.attach.filter (fun x => bucket x = pr)).card : ℝ) := by
        by_contra hno
        push_neg at hno
        have hsum_lt : (∑ pr ∈ F' ×ˢ F', ((S_L.attach.filter (fun x => bucket x = pr)).card : ℝ)) <
            ∑ _pr ∈ F' ×ˢ F', (S_L.card : ℝ) / ((F'.card : ℝ) ^ 2) :=
          Finset.sum_lt_sum_of_nonempty hF'2_ne hno
        have hlhs : (∑ pr ∈ F' ×ˢ F', ((S_L.attach.filter (fun x => bucket x = pr)).card : ℝ)) = (S_L.card : ℝ) := by
          exact_mod_cast hsum_card
        have hrhs : (∑ _pr ∈ F' ×ˢ F', (S_L.card : ℝ) / ((F'.card : ℝ) ^ 2)) = (S_L.card : ℝ) := by
          rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul]
          have hF'pos : (0 : ℝ) < (F'.card : ℝ) := by exact_mod_cast hF'_ne.card_pos
          push_cast; field_simp [ne_of_gt hF'pos]
        linarith
      rcases hex_big with ⟨pr0, _, hC_big⟩
      let C : Finset S_L := S_L.attach.filter (fun x => bucket x = pr0)
      have hC_p : ∀ x : C, ∃ p ∈ box L, x.1.1 = pr0.1 + lat_pt p := by
        intro x
        have hxC := (Finset.mem_filter.mp x.2).2
        rcases hbucket1 x.1 with ⟨p, hp, hxp⟩
        rw [hxC] at hxp
        exact ⟨p, hp, hxp⟩
      choose pC hpC_box hpC_eq using hC_p
      have hC_diff : ∀ x y : C, z ^ j * lat_pt (pC x - pC y) ∈ Γ := by
        intro x y
        have hxC := (Finset.mem_filter.mp x.2).2
        have hyC := (Finset.mem_filter.mp y.2).2
        rcases hbucket2 x.1 with ⟨γ1, ⟨a1, b1, rfl⟩, hzx⟩
        rcases hbucket2 y.1 with ⟨γ2, ⟨a2, b2, rfl⟩, hzy⟩
        rw [hxC] at hzx
        rw [hyC] at hzy
        refine ⟨a1 - a2, b1 - b2, ?_⟩
        have hdiff : lat_pt (pC x - pC y) = x.1.1 - y.1.1 := by
          rw [hpC_eq x, hpC_eq y]; dsimp [lat_pt]; push_cast; ring
        rw [hdiff, mul_sub, hzx, hzy]
        push_cast; ring
      let phi : C × reps → ℤ × ℤ := fun xr => pC xr.1 + xr.2.1
      have hphi_inj : Function.Injective phi := by
        rintro ⟨x1, r1⟩ ⟨x2, r2⟩ heq
        dsimp only [phi] at heq
        have hr_eq : r1 = r2 := by
          by_contra hne
          have hne' : r1.1 ≠ r2.1 := fun h => hne (Subtype.ext h)
          have hdiff : r1.1 - r2.1 = pC x2 - pC x1 := by
            ext <;> simp only [Prod.fst_sub, Prod.snd_sub] <;>
            have h1 := congrArg Prod.fst heq <;> have h2 := congrArg Prod.snd heq <;>
            simp only [Prod.fst_add, Prod.snd_add] at h1 h2 <;> omega
          have hmem : z ^ j * lat_pt (r1.1 - r2.1) ∈ Γ := by
            rw [hdiff]; exact hC_diff x2 x1
          exact hreps r1.1 r1.2 r2.1 r2.2 hne' hmem
        subst hr_eq
        have hp_eq : pC x1 = pC x2 := add_right_cancel heq
        have hx_eq : x1.1.1 = x2.1.1 := by rw [hpC_eq x1, hpC_eq x2, hp_eq]
        exact Prod.ext (Subtype.ext (Subtype.ext hx_eq)) rfl
      have hphi_box : ∀ xr : C × reps, phi xr ∈ box (L + D_max) := by
        rintro ⟨x, r⟩
        have hpx := hpC_box x
        dsimp only [box] at hpx ⊢
        rcases Finset.mem_product.mp hpx with ⟨hp1, hp2⟩
        rw [Finset.mem_Icc] at hp1 hp2
        have hr_le : max r.1.1.natAbs r.1.2.natAbs ≤ D_max :=
          Finset.le_sup (f := fun p : ℤ × ℤ => max p.1.natAbs p.2.natAbs) r.2
        have hr1 : -(D_max : ℤ) ≤ r.1.1 ∧ r.1.1 ≤ (D_max : ℤ) := by
          have : r.1.1.natAbs ≤ D_max := le_trans (le_max_left _ _) hr_le
          omega
        have hr2 : -(D_max : ℤ) ≤ r.1.2 ∧ r.1.2 ≤ (D_max : ℤ) := by
          have : r.1.2.natAbs ≤ D_max := le_trans (le_max_right _ _) hr_le
          omega
        refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ?_, Finset.mem_Icc.mpr ?_⟩
        · simp only [phi, Prod.fst_add]; constructor <;> omega
        · simp only [phi, Prod.snd_add]; constructor <;> omega
      have hcard_le : C.card * reps.card ≤ (box (L + D_max)).card := by
        let psi : C × reps → box (L + D_max) := fun xr => ⟨phi xr, hphi_box xr⟩
        have hpsi_inj : Function.Injective psi := fun a b h => hphi_inj (congrArg Subtype.val h)
        have h1 := Fintype.card_le_of_injective psi hpsi_inj
        simpa [Fintype.card_prod, Fintype.card_coe] using h1
      have hcard_real : (C.card : ℝ) * (reps.card : ℝ) ≤ (2 * ((L + D_max : ℕ) : ℝ) + 1) ^ 2 := by
        rw [← hbox_card (L + D_max)]
        exact_mod_cast hcard_le
      have hbox_lt6 : (2 * ((L + D_max : ℕ) : ℝ) + 1) ^ 2 ≤ 6 * (L : ℝ) ^ 2 := by
        have h1 : (D_max : ℝ) ≤ (L : ℝ) / 10 := by
          have : (10 : ℝ) * (D_max : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_geD
          linarith
        have h2 : (1 : ℝ) ≤ (L : ℝ) / 10 := by
          have : (10 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge10
          linarith
        push_cast
        have h3 : 2 * ((L : ℝ) + (D_max : ℝ)) + 1 ≤ 2.3 * (L : ℝ) := by linarith
        have h4 : 0 ≤ 2 * ((L : ℝ) + (D_max : ℝ)) + 1 := by positivity
        nlinarith
      have hF'pos : (0 : ℝ) < (F'.card : ℝ) := by exact_mod_cast hF'_ne.card_pos
      have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
      have hC_lb : (c_dens / (F'.card : ℝ) ^ 2) * (L : ℝ) ^ 2 ≤ (C.card : ℝ) := by
        calc (c_dens / (F'.card : ℝ) ^ 2) * (L : ℝ) ^ 2
            = (c_dens * (L : ℝ) ^ 2) / (F'.card : ℝ) ^ 2 := by ring
          _ ≤ (S_L.card : ℝ) / (F'.card : ℝ) ^ 2 := div_le_div_of_nonneg_right hSL_card (by positivity)
          _ ≤ (C.card : ℝ) := hC_big
      have hreps_real : (reps.card : ℝ) ≤ 6 * (F'.card : ℝ) ^ 2 / c_dens := by
        have h1 : (c_dens / (F'.card : ℝ) ^ 2) * (L : ℝ) ^ 2 * (reps.card : ℝ) ≤ 6 * (L : ℝ) ^ 2 := by
          calc (c_dens / (F'.card : ℝ) ^ 2) * (L : ℝ) ^ 2 * (reps.card : ℝ)
              ≤ (C.card : ℝ) * (reps.card : ℝ) := mul_le_mul_of_nonneg_right hC_lb (Nat.cast_nonneg _)
            _ ≤ (2 * ((L + D_max : ℕ) : ℝ) + 1) ^ 2 := hcard_real
            _ ≤ 6 * (L : ℝ) ^ 2 := hbox_lt6
        have h2 : (c_dens / (F'.card : ℝ) ^ 2) * (reps.card : ℝ) ≤ 6 := by
          nlinarith [sq_pos_of_pos hLpos]
        rw [le_div_iff₀ hcdens_pos]
        have h3 : c_dens * (reps.card : ℝ) ≤ 6 * (F'.card : ℝ) ^ 2 := by
          have := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ (F'.card : ℝ) ^ 2)
          have hcancel : (c_dens / (F'.card : ℝ) ^ 2) * (reps.card : ℝ) * (F'.card : ℝ) ^ 2 = c_dens * (reps.card : ℝ) := by
            field_simp [ne_of_gt hF'pos]
          linarith
        linarith
      have hceil : 6 * (F'.card : ℝ) ^ 2 / c_dens ≤ (K_bound : ℝ) := by
        dsimp [K_bound]
        have := Nat.le_ceil (6 * (F'.card : ℝ) ^ 2 / c_dens)
        push_cast; linarith
      exact_mod_cast le_trans hreps_real hceil
    intro p
    by_cases hp0 : p = (0, 0)
    · subst hp0
      refine ⟨0, 0, ?_⟩
      simp [lat_pt]
    · have hex_coll : ∃ i1 i2 : ℕ, i1 < i2 ∧ i2 ≤ K_bound ∧ z ^ j * lat_pt ((i2 : ℤ) • p - (i1 : ℤ) • p) ∈ Γ := by
        by_contra hno
        push_neg at hno
        let reps : Finset (ℤ × ℤ) := (Finset.range (K_bound + 1)).image (fun i : ℕ => (i : ℤ) • p)
        have hinj_smul : Function.Injective (fun i : ℕ => (i : ℤ) • p) := by
          intro i1 i2 heq
          have h1 : (i1 : ℤ) * p.1 = (i2 : ℤ) * p.1 := congrArg Prod.fst heq
          have h2 : (i1 : ℤ) * p.2 = (i2 : ℤ) * p.2 := congrArg Prod.snd heq
          by_cases hp1 : p.1 ≠ 0
          · exact Nat.cast_injective (mul_right_cancel₀ hp1 h1)
          · push_neg at hp1
            have hp2 : p.2 ≠ 0 := by intro h; exact hp0 (Prod.ext hp1 h)
            exact Nat.cast_injective (mul_right_cancel₀ hp2 h2)
        have hreps_card : reps.card = K_bound + 1 := by
          rw [Finset.card_image_of_injective _ hinj_smul, Finset.card_range]
        have hreps_ineq : ∀ r1 ∈ reps, ∀ r2 ∈ reps, r1 ≠ r2 → z ^ j * lat_pt (r1 - r2) ∉ Γ := by
          intro r1 hr1 r2 hr2 hne
          rcases Finset.mem_image.mp hr1 with ⟨i1, hi1, rfl⟩
          rcases Finset.mem_image.mp hr2 with ⟨i2, hi2, rfl⟩
          rw [Finset.mem_range] at hi1 hi2
          have hi_ne : i1 ≠ i2 := fun h => hne (by rw [h])
          rcases lt_or_gt_of_ne hi_ne with hlt | hgt
          · intro hmem
            rcases hmem with ⟨a, b, hab⟩
            apply hno i1 i2 hlt (by omega)
            refine ⟨-a, -b, ?_⟩
            have hneg : lat_pt ((i2 : ℤ) • p - (i1 : ℤ) • p) = -lat_pt ((i1 : ℤ) • p - (i2 : ℤ) • p) := by
              dsimp [lat_pt]; push_cast; ring
            rw [hneg, mul_neg, hab]; push_cast; ring
          · exact hno i2 i1 hgt (by omega)
        have hle := hindex_bound reps hreps_ineq
        omega
      rcases hex_coll with ⟨i1, i2, hlt, hle, hmem⟩
      let d : ℕ := i2 - i1
      have hd_pos : 0 < d := by omega
      have hd_le : d ≤ K_bound := by omega
      have hd_dvd : d ∣ K_bound.factorial := Nat.dvd_factorial hd_pos hd_le
      rcases hd_dvd with ⟨m, hm⟩
      rcases hmem with ⟨a, b, hab⟩
      refine ⟨(m : ℤ) * a, (m : ℤ) * b, ?_⟩
      have hd_eq : lat_pt ((i2 : ℤ) • p - (i1 : ℤ) • p) = (d : ℂ) * lat_pt p := by
        dsimp [lat_pt, d]
        have hsub : ((i2 - i1 : ℕ) : ℂ) = (i2 : ℂ) - (i1 : ℂ) := by rw [Nat.cast_sub (le_of_lt hlt)]
        rw [hsub]; push_cast; ring
      rw [hd_eq] at hab
      have hK_eq : (K_bound.factorial : ℂ) = (m : ℂ) * (d : ℂ) := by
        rw [hm]; push_cast; ring
      rw [hK_eq]
      calc (m : ℂ) * (d : ℂ) * (z ^ j * lat_pt p)
          = (m : ℂ) * (z ^ j * ((d : ℂ) * lat_pt p)) := by ring
        _ = (m : ℂ) * ((a : ℂ) * g1 + (b : ℂ) * g2) := by rw [hab]
        _ = (((m : ℤ) * a : ℤ) : ℂ) * g1 + (((m : ℤ) * b : ℤ) : ℂ) * g2 := by push_cast; ring
  have htr : ∀ j : ℕ, ∃ m : ℤ, (K_bound.factorial : ℝ) * (2 * (z ^ j).re) = (m : ℝ) := by
    intro j
    rcases hmul_pow_in_Γ j (1, 0) with ⟨a1, b1, h1⟩
    rcases hmul_pow_in_Γ j (0, 1) with ⟨a2, b2, h2⟩
    have hlat1 : lat_pt (1, 0) = g1 := by simp [lat_pt]
    have hlat2 : lat_pt (0, 1) = g2 := by simp [lat_pt]
    rw [hlat1] at h1
    rw [hlat2] at h2
    refine ⟨a1 + b2, ?_⟩
    have hc1_eq : c1 ((K_bound.factorial : ℂ) * (z ^ j * g1)) = (a1 : ℝ) := by
      rw [h1]; simpa using hc1_lin (a1 : ℝ) (b1 : ℝ)
    have hc2_eq : c2 ((K_bound.factorial : ℂ) * (z ^ j * g2)) = (b2 : ℝ) := by
      rw [h2]; simpa using hc2_lin (a2 : ℝ) (b2 : ℝ)
    have hscale1 : c1 ((K_bound.factorial : ℂ) * (z ^ j * g1)) = (K_bound.factorial : ℝ) * c1 (z ^ j * g1) := by
      dsimp only [c1]
      simp only [Complex.mul_re, Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, add_zero]
      ring
    have hscale2 : c2 ((K_bound.factorial : ℂ) * (z ^ j * g2)) = (K_bound.factorial : ℝ) * c2 (z ^ j * g2) := by
      dsimp only [c2]
      simp only [Complex.mul_re, Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, add_zero]
      ring
    rw [← htr_formula (z ^ j), mul_add, ← hscale1, ← hscale2, hc1_eq, hc2_eq]
    push_cast; rfl
  exact two_re_int_of_trace_denom hn hz hK_pos htr

private lemma quad_of_discrete_lattice_period {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n)
    (hc : Covers n z)
    (_hsep : ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ integers n z, ∀ b ∈ integers n z, a ≠ b → δ ≤ ‖a - b‖)
    {r : ℝ} (hr : 0 < r)
    (E : Set ℂ) (hE_closed : IsClosed E) (m_deg : ℕ)
    (hE_shift : ∀ k ≥ m_deg, ∀ u ∈ integers n z, ∀ x : ℂ,
      ‖x‖ < r * ‖z‖ ^ k - (n : ℝ) / (‖z‖ - 1) → (x ∈ E ↔ x + z ^ k * u ∈ E))
    (g1 g2 : ℂ) (hdet : g1.re * g2.im - g1.im * g2.re ≠ 0)
    (hg1 : (fun x => g1 + x) '' E = E) (hg2 : (fun x => g2 + x) '' E = E)
    (hno_line : ∀ u : ℂ, u ≠ 0 → ∃ α : ℝ, (fun x => (α : ℂ) * u + x) '' E ≠ E) :
    ∃ a : ℤ, z ^ 2 = (a : ℂ) * z - (n : ℂ) := by
  rcases lattice_coset_cover hn hz hr E hE_closed m_deg hE_shift g1 g2 hdet hg1 hg2 hno_line with ⟨F', hF'_ne, hS_in_F'⟩
  exact quad_of_coset_cover hn hz hc g1 g2 hdet F' hF'_ne hS_in_F'

end OMA.P_mo_295430_R1_H2_R1_H2

theorem OMA.solution : OMA.R_mo_295430_R1_H2_R1.H2 := by
  open OMA.S_mo_295430 OMA.P_mo_295430_R1_H2_R1_H2 Set MeasureTheory in
  intro n z hn hz hc him hvol hdisj hsep hzero hper ⟨v, hvim, hvper⟩
  let A0 : Set ℂ := ⋃ w ∈ (fun y => z * y) '' integers n z, (fun t => w + t) '' tile n z
  let B2 : Set ℂ := ⋃ w ∈ (fun y => z ^ 2 * y) '' integers n z, (fun t => w + t) '' tile n z
  rcases Metric.isOpen_iff.mp isOpen_interior (0 : ℂ) hzero with ⟨r, hr, hball_r0⟩
  have hball_r : Metric.ball (0 : ℂ) r ⊆ tile n z := hball_r0.trans interior_subset
  have hA0_closed : IsClosed A0 :=
    union_tiles_isClosed hn hz hsep (by rintro _ ⟨y, hy, rfl⟩; exact mul_z_mem_integers hn hy)
  have hB2_closed : IsClosed B2 :=
    union_tiles_isClosed hn hz hsep (by rintro _ ⟨y, hy, rfl⟩; exact mul_pow_z_mem_integers hn hy 2)
  have hS_cnt : (integers n z).Countable := by
    refine Set.countable_iUnion (fun k => ?_)
    induction k with
    | zero => simp [words]
    | succ k ih =>
      have hsub : words n z (k + 1) ⊆ ⋃ d : Fin n, (fun y => z * y + (d.val : ℂ)) '' words n z k := by
        rintro x ⟨y, hy, d, hd, rfl⟩
        exact mem_iUnion.mpr ⟨⟨d, hd⟩, y, hy, rfl⟩
      exact (Set.countable_iUnion (fun d => ih.image _)).mono hsub
  have hone_not_per : (fun x => (1 : ℂ) + x) '' A0 ≠ A0 := by
    intro h1
    have hT_sub_A0 : tile n z ⊆ A0 := by
      intro t ht
      exact mem_iUnion₂.mpr ⟨0, ⟨0, zero_mem_integers n z, by ring⟩, t, ht, by ring⟩
    have h1T_sub_A0 : (fun t => (1 : ℂ) + t) '' tile n z ⊆ A0 := by
      rw [← h1]
      exact image_mono hT_sub_A0
    have hzero_inter : volume (A0 ∩ ((fun t => (1 : ℂ) + t) '' tile n z)) = 0 := by
      have hsub : A0 ∩ ((fun t => (1 : ℂ) + t) '' tile n z) ⊆
          ⋃ u ∈ integers n z, (((fun t => z * u + t) '' tile n z) ∩ ((fun t => (1 : ℂ) + t) '' tile n z)) := by
        rintro x ⟨hxA, hx1⟩
        rcases mem_iUnion₂.mp hxA with ⟨w, ⟨u, hu, rfl⟩, t, ht, rfl⟩
        exact mem_iUnion₂.mpr ⟨u, hu, ⟨t, ht, rfl⟩, hx1⟩
      refine measure_mono_null hsub ?_
      refine (measure_biUnion_null_iff hS_cnt).mpr ?_
      intro u hu
      have h1_mem : (1 : ℂ) ∈ integers n z := by
        simpa using step_mem_integers (zero_mem_integers n z) (d := 1) (by omega)
      have hne : z * u ≠ (1 : ℂ) := by
        intro h
        have hrel : z * u + ((0 : ℕ) : ℂ) = z * 0 + ((1 : ℕ) : ℂ) := by
          simp only [Nat.cast_zero, Nat.cast_one, add_zero, mul_zero, zero_add]; exact h
        have ⟨_, h01⟩ := mul_z_add_inj hn hz hvol hdisj hu (zero_mem_integers n z) (by omega) (by omega) hrel
        omega
      exact hdisj (z * u) (mul_z_mem_integers hn hu) 1 h1_mem hne
    have hvol1 : volume ((fun t => (1 : ℂ) + t) '' tile n z) = volume (tile n z) := by
      simpa [image_add_left] using MeasureTheory.measure_preimage_add volume (-(1 : ℂ)) (tile n z)
    have hle : volume (tile n z) ≤ 0 := by
      rw [← hvol1, ← hzero_inter]
      exact measure_mono (subset_inter h1T_sub_A0 Subset.rfl)
    exact absurd (lt_of_lt_of_le hvol hle) (lt_irrefl 0)
  by_cases hline : ∃ u : ℂ, u ≠ 0 ∧ ∀ α : ℝ, (fun x => (α : ℂ) * u + x) '' A0 = A0
  · rcases hline with ⟨u, hu_ne, hu_line⟩
    have hu_im : u.im ≠ 0 := by
      intro him0
      have hre_ne : u.re ≠ 0 := by
        intro hre0; exact hu_ne (Complex.ext hre0 him0)
      have heq : (((u.re)⁻¹ : ℝ) : ℂ) * u = 1 := by
        apply Complex.ext
        · simp [hre_ne]
        · simp [him0]
      have h1 := hu_line (u.re)⁻¹
      rw [heq] at h1
      exact hone_not_per h1
    have hdet_uz : u.re * (z * u).im - u.im * (z * u).re ≠ 0 := by
      have hcalc : u.re * (z * u).im - u.im * (z * u).re = (u.re ^ 2 + u.im ^ 2) * z.im := by
        simp only [Complex.mul_re, Complex.mul_im]; ring
      rw [hcalc]
      have hu2 : 0 < u.re ^ 2 + u.im ^ 2 := by nlinarith [sq_pos_of_ne_zero hu_im]
      exact mul_ne_zero (ne_of_gt hu2) him
    let zu : ℂ := z * u
    let nz : ℂ := (n : ℂ) * z
    have hdet_uz' : u.re * zu.im - u.im * zu.re ≠ 0 := hdet_uz
    let t1 : ℝ := ((n : ℝ) * u.im) / (u.re * zu.im - u.im * zu.re)
    let s1 : ℝ := ((n : ℝ) * zu.im) / (u.re * zu.im - u.im * zu.re)
    let s2 : ℝ := (nz.re * zu.im - nz.im * zu.re) / (u.re * zu.im - u.im * zu.re)
    let t2 : ℝ := (u.re * nz.im - u.im * nz.re) / (u.re * zu.im - u.im * zu.re)
    let g1 : ℂ := -(t1 : ℂ) * zu
    let g2 : ℂ := (s2 : ℂ) * u
    have hg1_eq : g1 = (n : ℂ) - (s1 : ℂ) * u := by
      rw [eq_sub_iff_add_eq]
      apply Complex.ext
      · simp only [g1, Complex.add_re, Complex.neg_re, Complex.neg_im, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, neg_zero, zero_mul, sub_zero]
        dsimp only [t1, s1]
        rw [neg_mul, div_mul_eq_mul_div, div_mul_eq_mul_div, ← neg_div, ← add_div, div_eq_iff hdet_uz']
        ring
      · simp only [g1, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_im, neg_zero, zero_mul, add_zero]
        dsimp only [t1, s1]
        rw [neg_mul, div_mul_eq_mul_div, div_mul_eq_mul_div, ← neg_div, ← add_div, div_eq_iff hdet_uz']
        ring
    have hg2_eq : g2 = nz - (t2 : ℂ) * zu := by
      rw [eq_sub_iff_add_eq]
      apply Complex.ext
      · simp only [g2, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        dsimp only [s2, t2]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet_uz']
        ring
      · simp only [g2, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero]
        dsimp only [s2, t2]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet_uz']
        ring
    have ht1_ne : t1 ≠ 0 := by
      dsimp only [t1]
      have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      exact div_ne_zero (mul_ne_zero hn_ne hu_im) hdet_uz'
    have hs2_ne : s2 ≠ 0 := by
      dsimp only [s2]
      have hnum : nz.re * zu.im - nz.im * zu.re = (n : ℝ) * (z.re ^ 2 + z.im ^ 2) * u.im := by
        dsimp only [nz, zu]
        simp only [Complex.mul_re, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
          zero_mul, sub_zero, add_zero]; ring
      rw [hnum]
      have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      have hz2 : 0 < z.re ^ 2 + z.im ^ 2 := by nlinarith [sq_pos_of_ne_zero him]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero hn_ne (ne_of_gt hz2)) hu_im) hdet_uz'
    have hdet_g : g1.re * g2.im - g1.im * g2.re ≠ 0 := by
      have hcalc : g1.re * g2.im - g1.im * g2.re =
          t1 * s2 * (u.re * zu.im - u.im * zu.re) := by
        dsimp only [g1, g2]
        simp only [Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
        ring
      rw [hcalc]
      exact mul_ne_zero (mul_ne_zero ht1_ne hs2_ne) hdet_uz'
    have hmul_z_per : ∀ a : ℂ, (fun x => a + x) '' A0 = A0 →
        (fun x => (z * a) + x) '' ((fun x => z * x) '' A0) = (fun x => z * x) '' A0 := by
      intro a ha
      ext x
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        refine ⟨a + y, ?_, by ring⟩
        rw [← ha]; exact ⟨y, hy, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        rw [← ha] at hy
        rcases hy with ⟨w, hw, rfl⟩
        exact ⟨z * w, ⟨w, hw, rfl⟩, by ring⟩
    have hg1_A0 : (fun x => g1 + x) '' A0 = A0 := by
      rw [hg1_eq]
      have hcomp : (fun x => ((n : ℂ) - (s1 : ℂ) * u) + x) '' A0 =
          (fun x => (n : ℂ) + x) '' ((fun x => ((-s1 : ℝ) : ℂ) * u + x) '' A0) := by
        ext x
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact ⟨((-s1 : ℝ) : ℂ) * u + y, ⟨y, hy, rfl⟩, by push_cast; ring⟩
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          exact ⟨y, hy, by push_cast; ring⟩
      rw [hcomp, hu_line (-s1), hper]
    have hg1_zA0 : (fun x => g1 + x) '' ((fun x => z * x) '' A0) = (fun x => z * x) '' A0 := by
      have h1 : g1 = z * (((-t1 : ℝ) : ℂ) * u) := by dsimp [g1]; push_cast; ring
      rw [h1]
      exact hmul_z_per _ (hu_line (-t1))
    have hg2_A0 : (fun x => g2 + x) '' A0 = A0 := hu_line s2
    have hg2_zA0 : (fun x => g2 + x) '' ((fun x => z * x) '' A0) = (fun x => z * x) '' A0 := by
      have h1 : g2 = z * ((n : ℂ) + ((-t2 : ℝ) : ℂ) * u) := by rw [hg2_eq]; push_cast; ring
      rw [h1]
      refine hmul_z_per _ ?_
      have hcomp : (fun x => ((n : ℂ) + ((-t2 : ℝ) : ℂ) * u) + x) '' A0 =
          (fun x => (n : ℂ) + x) '' ((fun x => ((-t2 : ℝ) : ℂ) * u + x) '' A0) := by
        ext x
        constructor
        · rintro ⟨y, hy, rfl⟩; exact ⟨((-t2 : ℝ) : ℂ) * u + y, ⟨y, hy, rfl⟩, by ring⟩
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, by ring⟩
      rw [hcomp, hu_line (-t2), hper]
    have hg1_B2 : (fun x => g1 + x) '' B2 = B2 :=
      period_B2_of_period_A0 hn hz hc hvol hdisj hsep hzero hg1_A0 hg1_zA0
    have hg2_B2 : (fun x => g2 + x) '' B2 = B2 :=
      period_B2_of_period_A0 hn hz hc hvol hdisj hsep hzero hg2_A0 hg2_zA0
    have hA0_eq_B2 : A0 = ⋃ (d : ℕ) (_ : d < n), (fun x => (d : ℂ) * z + x) '' B2 := by
      ext x
      constructor
      · intro hx
        rcases mem_iUnion₂.mp hx with ⟨_, ⟨y, hy, rfl⟩, t, ht, rfl⟩
        rcases integers_decomp hn hy with ⟨y', hy', d, hd, rfl⟩
        refine mem_iUnion₂.mpr ⟨d, hd, z ^ 2 * y' + t, mem_iUnion₂.mpr ⟨z ^ 2 * y', ⟨y', hy', rfl⟩, t, ht, rfl⟩, ?_⟩
        ring
      · intro hx
        rcases mem_iUnion₂.mp hx with ⟨d, hd, _, hmem, rfl⟩
        rcases mem_iUnion₂.mp hmem with ⟨_, ⟨y', hy', rfl⟩, t, ht, rfl⟩
        refine mem_iUnion₂.mpr ⟨z * (z * y' + (d : ℂ)), ⟨z * y' + (d : ℂ), step_mem_integers hy' hd, rfl⟩, t, ht, ?_⟩
        ring
    have hzA0_eq_B2 : (fun x => z * x) '' A0 = ⋃ (d : ℕ) (_ : d < n), (fun x => (d : ℂ) + x) '' B2 := by
      ext x
      constructor
      · rintro ⟨_, hx, rfl⟩
        rcases mem_iUnion₂.mp hx with ⟨_, ⟨y, hy, rfl⟩, t, ht, rfl⟩
        have hzt : z * t ∈ (fun s => z * s) '' tile n z := ⟨t, ht, rfl⟩
        rw [z_mul_tile hn hz] at hzt
        rcases mem_iUnion₂.mp hzt with ⟨d, hd, s, hs, hds⟩
        dsimp only at hds
        refine mem_iUnion₂.mpr ⟨d, hd, z ^ 2 * y + s, mem_iUnion₂.mpr ⟨z ^ 2 * y, ⟨y, hy, rfl⟩, s, hs, rfl⟩, ?_⟩
        show (d : ℂ) + (z ^ 2 * y + s) = z * (z * y + t)
        calc (d : ℂ) + (z ^ 2 * y + s) = z ^ 2 * y + ((d : ℂ) + s) := by ring
          _ = z ^ 2 * y + z * t := by rw [hds]
          _ = z * (z * y + t) := by ring
      · intro hx
        rcases mem_iUnion₂.mp hx with ⟨d, hd, _, hmem, rfl⟩
        rcases mem_iUnion₂.mp hmem with ⟨_, ⟨y, hy, rfl⟩, s, hs, rfl⟩
        have hds : (d : ℂ) + s ∈ (fun t => z * t) '' tile n z := by
          rw [z_mul_tile hn hz]
          exact mem_iUnion₂.mpr ⟨d, hd, s, hs, rfl⟩
        rcases hds with ⟨t, ht, hzt⟩
        dsimp only at hzt
        refine ⟨z * y + t, mem_iUnion₂.mpr ⟨z * y, ⟨y, hy, rfl⟩, t, ht, rfl⟩, ?_⟩
        show z * (z * y + t) = (d : ℂ) + (z ^ 2 * y + s)
        calc z * (z * y + t) = z ^ 2 * y + z * t := by ring
          _ = z ^ 2 * y + ((d : ℂ) + s) := by rw [hzt]
          _ = (d : ℂ) + (z ^ 2 * y + s) := by ring
    have hno_line_B2 : ∀ w : ℂ, w ≠ 0 → ∃ α : ℝ, (fun x => (α : ℂ) * w + x) '' B2 ≠ B2 := by
      intro w hw_ne
      by_contra hall
      push_neg at hall
      have hw_A0 : ∀ α : ℝ, (fun x => (α : ℂ) * w + x) '' A0 = A0 := by
        intro α
        rw [hA0_eq_B2]
        ext x
        simp only [mem_image, mem_iUnion]
        constructor
        · rintro ⟨_, ⟨d, hd, y, hy, rfl⟩, rfl⟩
          refine ⟨d, hd, (α : ℂ) * w + y, ?_, by ring⟩
          rw [← hall α]; exact ⟨y, hy, rfl⟩
        · rintro ⟨d, hd, y, hy, rfl⟩
          rw [← hall α] at hy
          rcases hy with ⟨y0, hy0, rfl⟩
          exact ⟨(d : ℂ) * z + y0, ⟨d, hd, y0, hy0, rfl⟩, by ring⟩
      have hw_zA0 : ∀ α : ℝ, (fun x => (α : ℂ) * w + x) '' ((fun x => z * x) '' A0) = (fun x => z * x) '' A0 := by
        intro α
        rw [hzA0_eq_B2]
        ext x
        simp only [mem_image, mem_iUnion]
        constructor
        · rintro ⟨_, ⟨d, hd, y, hy, rfl⟩, rfl⟩
          refine ⟨d, hd, (α : ℂ) * w + y, ?_, by ring⟩
          rw [← hall α]; exact ⟨y, hy, rfl⟩
        · rintro ⟨d, hd, y, hy, rfl⟩
          rw [← hall α] at hy
          rcases hy with ⟨y0, hy0, rfl⟩
          exact ⟨(d : ℂ) + y0, ⟨d, hd, y0, hy0, rfl⟩, by ring⟩
      have hdep1 : w.re * u.im - w.im * u.re = 0 := by
        by_contra hdet1
        let α : ℝ := u.im / (w.re * u.im - w.im * u.re)
        let β : ℝ := -w.im / (w.re * u.im - w.im * u.re)
        have h1_eq : (1 : ℂ) = (α : ℂ) * w + (β : ℂ) * u := by
          apply Complex.ext
          · simp only [Complex.one_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
            dsimp only [α, β]
            rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hdet1]
            ring
          · simp only [Complex.one_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
            dsimp only [α, β]
            rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hdet1]
            ring
        apply hone_not_per
        rw [h1_eq]
        have hcomp : (fun x => ((α : ℂ) * w + (β : ℂ) * u) + x) '' A0 =
            (fun x => (α : ℂ) * w + x) '' ((fun x => (β : ℂ) * u + x) '' A0) := by
          ext x
          constructor
          · rintro ⟨y, hy, rfl⟩; exact ⟨(β : ℂ) * u + y, ⟨y, hy, rfl⟩, by ring⟩
          · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, by ring⟩
        rw [hcomp, hu_line β, hw_A0 α]
      have hdep2 : w.re * (z * u).im - w.im * (z * u).re = 0 := by
        by_contra hdet2
        let zu : ℂ := z * u
        have hdet2' : w.re * zu.im - w.im * zu.re ≠ 0 := hdet2
        let α : ℝ := (z.re * zu.im - z.im * zu.re) / (w.re * zu.im - w.im * zu.re)
        let β : ℝ := (w.re * z.im - w.im * z.re) / (w.re * zu.im - w.im * zu.re)
        have hz_eq : z = (α : ℂ) * w + (β : ℂ) * zu := by
          apply Complex.ext
          · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
            dsimp only [α, β]
            rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hdet2']
            ring
          · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
            dsimp only [α, β]
            rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hdet2']
            ring
        have hz_per_zA0 : (fun x => z + x) '' ((fun x => z * x) '' A0) = (fun x => z * x) '' A0 := by
          have hfun : (fun x => z + x) = (fun x => ((α : ℂ) * w + (β : ℂ) * zu) + x) := by
            ext x; exact congrArg (· + x) hz_eq
          rw [hfun]
          have hcomp : (fun x => ((α : ℂ) * w + (β : ℂ) * zu) + x) '' ((fun x => z * x) '' A0) =
              (fun x => (α : ℂ) * w + x) '' ((fun x => (β : ℂ) * zu + x) '' ((fun x => z * x) '' A0)) := by
            ext x
            constructor
            · rintro ⟨y, hy, rfl⟩; exact ⟨(β : ℂ) * zu + y, ⟨y, hy, rfl⟩, by ring⟩
            · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, by ring⟩
          have hβzu : (fun x => (β : ℂ) * zu + x) '' ((fun x => z * x) '' A0) = (fun x => z * x) '' A0 := by
            have : (β : ℂ) * zu = z * ((β : ℂ) * u) := by dsimp only [zu]; ring
            rw [this]; exact hmul_z_per _ (hu_line β)
          rw [hcomp, hβzu, hw_zA0 α]
        apply hone_not_per
        have hzne := z_ne_zero hn hz
        ext x
        constructor
        · rintro ⟨y, hy, rfl⟩
          have hzy : z + z * y ∈ (fun x => z * x) '' A0 := by
            rw [← hz_per_zA0]; exact ⟨z * y, ⟨y, hy, rfl⟩, rfl⟩
          rcases hzy with ⟨w0, hw0, hw0_eq⟩
          have h1y : 1 + y = w0 := mul_left_cancel₀ hzne (by linear_combination -hw0_eq)
          show 1 + y ∈ A0
          rwa [h1y]
        · intro hx
          have hzx : z * x ∈ (fun x => z + x) '' ((fun x => z * x) '' A0) := by
            rw [hz_per_zA0]; exact ⟨x, hx, rfl⟩
          rcases hzx with ⟨_, ⟨y, hy, rfl⟩, hy_eq⟩
          exact ⟨y, hy, mul_left_cancel₀ hzne (by linear_combination hy_eq)⟩
      have hw_re : w.re = 0 := by
        have h1 : w.re * (u.re * (z * u).im - u.im * (z * u).re) =
            u.re * (w.re * (z * u).im - w.im * (z * u).re) - (z * u).re * (w.re * u.im - w.im * u.re) := by ring
        rw [hdep1, hdep2] at h1
        have h2 : w.re * (u.re * (z * u).im - u.im * (z * u).re) = 0 := by linarith
        exact (mul_eq_zero.mp h2).resolve_right hdet_uz
      have hw_im : w.im = 0 := by
        have h1 : w.im * (u.re * (z * u).im - u.im * (z * u).re) =
            u.im * (w.re * (z * u).im - w.im * (z * u).re) - (z * u).im * (w.re * u.im - w.im * u.re) := by ring
        rw [hdep1, hdep2] at h1
        have h2 : w.im * (u.re * (z * u).im - u.im * (z * u).re) = 0 := by linarith
        exact (mul_eq_zero.mp h2).resolve_right hdet_uz
      exact hw_ne (Complex.ext hw_re hw_im)
    exact quad_of_discrete_lattice_period hn hz hc hsep hr B2 hB2_closed 2
      (fun k hk u hu x hx => local_shift_B2 hn hz hvol hdisj hzero hr hball_r hk hu hx)
      g1 g2 hdet_g hg1_B2 hg2_B2 hno_line_B2
  · push_neg at hline
    have hdet_nv : ((n : ℂ)).re * v.im - ((n : ℂ)).im * v.re ≠ 0 := by
      simp only [Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
      have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      exact mul_ne_zero hn_ne hvim
    exact quad_of_discrete_lattice_period hn hz hc hsep hr A0 hA0_closed 1
      (fun k hk u hu x hx => local_shift_A0 hn hz hvol hdisj hzero hr hball_r hk hu hx)
      (n : ℂ) v hdet_nv hper hvper hline



