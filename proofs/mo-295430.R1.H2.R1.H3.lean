import OMAReductions.R_mo_295430_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_295430_R1_H2_R1_H3

open OMA.S_mo_295430 Set MeasureTheory

private lemma mem_integers_of_words {n : ℕ} {z x : ℂ} {k : ℕ} (hx : x ∈ words n z k) :
    x ∈ integers n z :=
  mem_iUnion.mpr ⟨k, hx⟩

private lemma zero_mem_integers (n : ℕ) (z : ℂ) : (0 : ℂ) ∈ integers n z :=
  mem_integers_of_words (k := 0) rfl

private lemma step_mem_integers {n : ℕ} {z y : ℂ} {d : ℕ} (hy : y ∈ integers n z) (hd : d < n) :
    z * y + (d : ℂ) ∈ integers n z := by
  rcases mem_iUnion.mp hy with ⟨k, hk⟩
  exact mem_integers_of_words (k := k + 1) ⟨y, hk, d, hd, rfl⟩

private lemma nat_mem_integers {n : ℕ} {z : ℂ} {d : ℕ} (hd : d < n) :
    (d : ℂ) ∈ integers n z := by
  have h := step_mem_integers (zero_mem_integers n z) hd
  simpa using h

private lemma add_closed_of_carry_set {n : ℕ} {z : ℂ} (V : Set ℂ)
    (hV_sub : V ⊆ integers n z)
    (hV_step : ∀ u ∈ V, ∀ d : ℕ, d < n → ∃ u' ∈ V, ∃ d' : ℕ, d' < n ∧ u + d = z * u' + d') :
    ∀ u ∈ V, ∀ w ∈ integers n z, w + u ∈ integers n z := by
  have hwords : ∀ k : ℕ, ∀ w ∈ words n z k, ∀ u ∈ V, w + u ∈ integers n z := by
    intro k
    induction k with
    | zero =>
      intro w hw u hu
      have hw0 : w = 0 := by simpa [words] using hw
      subst hw0
      simpa using hV_sub hu
    | succ k ih =>
      intro w hw u hu
      rcases hw with ⟨y, hy, d, hd, rfl⟩
      rcases hV_step u hu d hd with ⟨u', hu', d', hd', heq⟩
      have h1 : z * y + (d : ℂ) + u = z * (y + u') + (d' : ℂ) := by
        calc z * y + (d : ℂ) + u = z * y + (u + (d : ℂ)) := by ring
          _ = z * y + (z * u' + (d' : ℂ)) := by rw [heq]
          _ = z * (y + u') + (d' : ℂ) := by ring
      rw [h1]
      exact step_mem_integers (ih y hy u' hu') hd'
  intro u hu w hw
  rcases mem_iUnion.mp hw with ⟨k, hk⟩
  exact hwords k w hk u hu

private lemma two_re_eq_and_disc {n : ℕ} {z : ℂ} {a : ℤ}
    (hz : ‖z‖ ^ 2 = n) (him : z.im ≠ 0) (hza : z ^ 2 = (a : ℂ) * z - (n : ℂ)) :
    2 * z.re = (a : ℝ) ∧ (a : ℤ) ^ 2 < 4 * (n : ℤ) := by
  have him_eq : (z ^ 2).im = ((a : ℂ) * z - (n : ℂ)).im := congrArg Complex.im hza
  simp only [sq, Complex.mul_im, Complex.sub_im, Complex.intCast_re, Complex.intCast_im,
    Complex.natCast_im, zero_mul, add_zero, sub_zero] at him_eq
  have h2re : 2 * z.re = (a : ℝ) := by
    have h1 : (2 * z.re - (a : ℝ)) * z.im = 0 := by linarith
    rcases mul_eq_zero.mp h1 with h2 | h2
    · linarith
    · exact absurd h2 him
  have hnorm : z.re ^ 2 + z.im ^ 2 = (n : ℝ) := by
    have hns : Complex.normSq z = ‖z‖ ^ 2 := Complex.normSq_eq_norm_sq z
    rw [Complex.normSq_apply] at hns
    nlinarith
  have him2 : 0 < z.im ^ 2 := sq_pos_of_ne_zero him
  have ha2 : (a : ℝ) ^ 2 = 4 * z.re ^ 2 := by rw [← h2re]; ring
  have hreal : ((a : ℝ)) ^ 2 < 4 * (n : ℝ) := by linarith
  have hint : (a : ℤ) ^ 2 < 4 * (n : ℤ) := by
    exact_mod_cast hreal
  exact ⟨h2re, hint⟩

private lemma digits_const_eq {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n) (him : z.im ≠ 0)
    (d : Fin n) :
    digits z (fun _ => d) = (d.val : ℂ) / (z - 1) := by
  have hz_norm_gt : 1 < ‖z‖ := by
    have h1 : (1 : ℝ) < ‖z‖ ^ 2 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    nlinarith [norm_nonneg z]
  have hz_ne : z ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hz_norm_gt
    linarith
  have hinv_lt : ‖z⁻¹‖ < 1 := by
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ hz_norm_gt
  have hz_sub_ne : z - 1 ≠ 0 := by
    intro h0
    have h1 : z = 1 := sub_eq_zero.mp h0
    rw [h1, Complex.one_im] at him
    exact him rfl
  unfold digits
  have hrew : (fun j : ℕ => ((d.val : ℂ)) * (z⁻¹) ^ (j + 1)) =
      (fun j : ℕ => ((d.val : ℂ) * z⁻¹) * (z⁻¹) ^ j) := by
    ext j
    ring
  rw [hrew, tsum_mul_left, tsum_geometric_of_norm_lt_one hinv_lt]
  field_simp [hz_ne, hz_sub_ne]

private lemma digits_concat {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n)
    (d e : ℕ → Fin n) (k : ℕ) :
    digits z (fun j => if j < k then d j else e (j - k)) =
      (∑ j ∈ Finset.range k, ((d j).val : ℂ) * (z⁻¹) ^ (j + 1)) + (z⁻¹) ^ k * digits z e := by
  have hz_norm_gt : 1 < ‖z‖ := by
    have h1 : (1 : ℝ) < ‖z‖ ^ 2 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    nlinarith [norm_nonneg z]
  have hinv_lt : ‖z⁻¹‖ < 1 := by
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ hz_norm_gt
  have hs_geom : Summable (fun j : ℕ => (n : ℝ) * ‖z⁻¹‖ ^ j) :=
    (summable_geometric_of_lt_one (norm_nonneg _) hinv_lt).mul_left (n : ℝ)
  have hsumm : ∀ f : ℕ → Fin n, Summable (fun j : ℕ => ((f j).val : ℂ) * (z⁻¹) ^ (j + 1)) := by
    intro f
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
  let c : ℕ → Fin n := fun j => if j < k then d j else e (j - k)
  unfold digits
  rw [← (hsumm c).sum_add_tsum_nat_add k]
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

private lemma pos_vol_open_inter_tile {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n)
    (hzero : (0 : ℂ) ∈ interior (tile n z))
    {t : ℂ} (ht : t ∈ tile n z) {U : Set ℂ} (hU : IsOpen U) (htU : t ∈ U) :
    0 < volume (U ∩ tile n z) := by
  have hz_norm_gt : 1 < ‖z‖ := by
    have h1 : (1 : ℝ) < ‖z‖ ^ 2 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    nlinarith [norm_nonneg z]
  have hz_ne : z ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hz_norm_gt
    linarith
  have hinv_lt : ‖z⁻¹‖ < 1 := by
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ hz_norm_gt
  have hinv_pos : 0 < ‖z⁻¹‖ := norm_pos_iff.mpr (inv_ne_zero hz_ne)
  rcases Metric.isOpen_iff.mp isOpen_interior (0 : ℂ) hzero with ⟨r, hr, hball_r0⟩
  have hball_r : Metric.ball (0 : ℂ) r ⊆ tile n z := hball_r0.trans interior_subset
  rcases Metric.isOpen_iff.mp hU t htU with ⟨ε, hε, hball_ε⟩
  rcases ht with ⟨d, rfl⟩
  have hs_geom : Summable (fun j : ℕ => (n : ℝ) * ‖z⁻¹‖ ^ j) :=
    (summable_geometric_of_lt_one (norm_nonneg _) hinv_lt).mul_left (n : ℝ)
  have hsumm : Summable (fun j : ℕ => ((d j).val : ℂ) * (z⁻¹) ^ (j + 1)) := by
    refine Summable.of_norm_bounded (g := fun j => (n : ℝ) * ‖z⁻¹‖ ^ j) hs_geom ?_
    intro j
    rw [norm_mul, norm_pow, Complex.norm_natCast]
    have hfj : ((d j).val : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_of_lt (d j).isLt)
    have hpow : ‖z⁻¹‖ ^ (j + 1) ≤ ‖z⁻¹‖ ^ j := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) j) (le_of_lt hinv_lt)
    calc ((d j).val : ℝ) * ‖z⁻¹‖ ^ (j + 1)
        ≤ (n : ℝ) * ‖z⁻¹‖ ^ (j + 1) := mul_le_mul_of_nonneg_right hfj (pow_nonneg (norm_nonneg _) _)
      _ ≤ (n : ℝ) * ‖z⁻¹‖ ^ j := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg n)
  have htend1 : Filter.Tendsto (fun k => ∑ j ∈ Finset.range k, ((d j).val : ℂ) * (z⁻¹) ^ (j + 1))
      Filter.atTop (nhds (digits z d)) := hsumm.hasSum.tendsto_sum_nat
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
  have hsub : Metric.ball p ρ ⊆ U ∩ tile n z := subset_inter hsub_U hsub_tile
  exact lt_of_lt_of_le (Metric.measure_ball_pos volume p hρ_pos) (measure_mono hsub)

private lemma not_two_le_a {n : ℕ} {z : ℂ} {a : ℤ}
    (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n) (him : z.im ≠ 0)
    (hdisj : ∀ a ∈ integers n z, ∀ b ∈ integers n z, a ≠ b →
      volume (((fun t => a + t) '' tile n z) ∩ ((fun t => b + t) '' tile n z)) = 0)
    (hzero : (0 : ℂ) ∈ interior (tile n z))
    (hza : z ^ 2 = (a : ℂ) * z - (n : ℂ)) (ha2 : 2 ≤ a) : False := by
  have ⟨_, hdisc⟩ := two_re_eq_and_disc hz him hza
  have ha_le_n : a ≤ (n : ℤ) := by
    by_cases hn4 : 4 ≤ n
    · have h1 : (n : ℤ) ≥ 4 := by exact_mod_cast hn4
      nlinarith
    · have : n = 2 ∨ n = 3 := by omega
      rcases this with rfl | rfl <;> (norm_num at hdisc ⊢; nlinarith)
  let ka : ℕ := (a - 1).toNat
  have hka_eq : (ka : ℤ) = a - 1 := Int.toNat_of_nonneg (by omega)
  have hka_lt : ka < n := by omega
  let dn : ℕ := ((n : ℤ) + 1 - a).toNat
  have hdn_eq : (dn : ℤ) = (n : ℤ) + 1 - a := Int.toNat_of_nonneg (by omega)
  have hdn_lt : dn < n := by omega
  have hka_mem : (ka : ℂ) ∈ integers n z := nat_mem_integers hka_lt
  have hz_mem : z ∈ integers n z := by
    have h1 : (1 : ℂ) ∈ integers n z := by
      simpa using nat_mem_integers (n := n) (z := z) (d := 1) (by omega)
    have h2 := step_mem_integers h1 (d := 0) (by omega)
    simpa using h2
  have hne : (ka : ℂ) ≠ z := by
    intro heq
    have := congrArg Complex.im heq
    simp at this
    exact him this.symm
  have ht_mem : (ka : ℂ) - z ∈ tile n z := by
    refine ⟨fun _ => ⟨dn, hdn_lt⟩, ?_⟩
    rw [digits_const_eq hn hz him ⟨dn, hdn_lt⟩]
    have hz_sub_ne : z - 1 ≠ 0 := by
      intro h0
      have h1 : z = 1 := sub_eq_zero.mp h0
      rw [h1, Complex.one_im] at him
      exact him rfl
    have hka_c : (ka : ℂ) = (a : ℂ) - 1 := by exact_mod_cast hka_eq
    have hdn_c : (dn : ℂ) = (n : ℂ) + 1 - (a : ℂ) := by exact_mod_cast hdn_eq
    rw [div_eq_iff hz_sub_ne, hka_c, hdn_c]
    linear_combination hza
  let U : Set ℂ := (fun x => x - z) '' ((fun t => (ka : ℂ) + t) '' interior (tile n z))
  have hU_open : IsOpen U := by
    have h1 : IsOpen ((fun t => (ka : ℂ) + t) '' interior (tile n z)) :=
      (isOpenMap_add_left (ka : ℂ)) _ isOpen_interior
    have h2 : IsOpen ((fun x => -z + x) '' ((fun t => (ka : ℂ) + t) '' interior (tile n z))) :=
      (isOpenMap_add_left (-z)) _ h1
    convert h2 using 1
    ext x
    simp [U, sub_eq_add_neg, add_comm]
  have ht_in_U : (ka : ℂ) - z ∈ U := by
    refine ⟨(ka : ℂ), ⟨0, hzero, by simp⟩, rfl⟩
  have hpos : 0 < volume (U ∩ tile n z) := pos_vol_open_inter_tile hn hz hzero ht_mem hU_open ht_in_U
  have hsub : (fun t => z + t) '' (U ∩ tile n z) ⊆
      ((fun t => (ka : ℂ) + t) '' tile n z) ∩ ((fun t => z + t) '' tile n z) := by
    rintro x ⟨t, ⟨htU, htT⟩, rfl⟩
    refine ⟨?_, ⟨t, htT, rfl⟩⟩
    rcases htU with ⟨y, ⟨s, hs, rfl⟩, hyt⟩
    refine ⟨s, interior_subset hs, ?_⟩
    linear_combination hyt
  have hvol_eq : volume ((fun t => z + t) '' (U ∩ tile n z)) = volume (U ∩ tile n z) := by
    simpa [image_add_left] using MeasureTheory.measure_preimage_add volume (-z) (U ∩ tile n z)
  have hzero_vol : volume (((fun t => (ka : ℂ) + t) '' tile n z) ∩ ((fun t => z + t) '' tile n z)) = 0 :=
    hdisj (ka : ℂ) hka_mem z hz_mem hne
  have hle : volume (U ∩ tile n z) ≤ 0 := by
    rw [← hvol_eq, ← hzero_vol]
    exact measure_mono hsub
  exact absurd (lt_of_lt_of_le hpos hle) (lt_irrefl 0)

private lemma add_one_of_a_eq_zero {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hza : z ^ 2 = -(n : ℂ)) :
    ∀ w ∈ integers n z, w + 1 ∈ integers n z := by
  let V : Set ℂ := {0, 1, -1, z, -z}
  have h0 : (0 : ℂ) ∈ integers n z := zero_mem_integers n z
  have h1 : (1 : ℂ) ∈ integers n z := by simpa using nat_mem_integers (n := n) (z := z) (d := 1) (by omega)
  have hz1 : z ∈ integers n z := by simpa using step_mem_integers h1 (d := 0) (by omega)
  have hm1 : (-1 : ℂ) ∈ integers n z := by
    have h := step_mem_integers hz1 (d := n - 1) (by omega)
    have heq : z * z + ((n - 1 : ℕ) : ℂ) = -1 := by
      have hn1 : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
      rw [hn1]; linear_combination hza
    rwa [heq] at h
  have hmz : -z ∈ integers n z := by
    have h := step_mem_integers hm1 (d := 0) (by omega)
    simpa using h
  have hV_sub : V ⊆ integers n z := by
    intro u hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact hm1
    · exact hz1
    · exact hmz
  have hV_step : ∀ u ∈ V, ∀ d : ℕ, d < n → ∃ u' ∈ V, ∃ d' : ℕ, d' < n ∧ u + d = z * u' + d' := by
    intro u hu d hd
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by simp [V], d, hd, by ring⟩
    · by_cases hd1 : d + 1 < n
      · exact ⟨0, by simp [V], d + 1, hd1, by push_cast; ring⟩
      · have hdeq : (d : ℂ) = (n : ℂ) - 1 := by
          have : d = n - 1 := by omega
          rw [this, Nat.cast_sub (by omega : 1 ≤ n)]; simp
        exact ⟨-z, by simp [V], 0, by omega, by rw [hdeq]; simp only [Nat.cast_zero, add_zero]; linear_combination hza⟩
    · by_cases hd0 : d = 0
      · subst hd0
        exact ⟨z, by simp [V], n - 1, by omega, by
          have hn1 : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
          rw [hn1]; linear_combination -hza⟩
      · exact ⟨0, by simp [V], d - 1, by omega, by
          have hd1 : ((d - 1 : ℕ) : ℂ) = (d : ℂ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ d)]; simp
          rw [hd1]; ring⟩
    · exact ⟨1, by simp [V], d, hd, by ring⟩
    · exact ⟨-1, by simp [V], d, hd, by ring⟩
  exact add_closed_of_carry_set V hV_sub hV_step 1 (by simp [V])

private lemma add_one_of_a_eq_one {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hza : z ^ 2 = z - (n : ℂ)) :
    ∀ w ∈ integers n z, w + 1 ∈ integers n z := by
  let V : Set ℂ := {0, 1, -1, z, -1 + z, -z, 1 - z}
  have h0 : (0 : ℂ) ∈ integers n z := zero_mem_integers n z
  have h1 : (1 : ℂ) ∈ integers n z := by simpa using nat_mem_integers (n := n) (z := z) (d := 1) (by omega)
  have hz1 : z ∈ integers n z := by simpa using step_mem_integers h1 (d := 0) (by omega)
  have hn1_c : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
  have hm1z : (-1 + z : ℂ) ∈ integers n z := by
    have h := step_mem_integers hz1 (d := n - 1) (by omega)
    have heq : z * z + ((n - 1 : ℕ) : ℂ) = -1 + z := by rw [hn1_c]; linear_combination hza
    rwa [heq] at h
  have hm1 : (-1 : ℂ) ∈ integers n z := by
    have h := step_mem_integers hm1z (d := n - 1) (by omega)
    have heq : z * (-1 + z) + ((n - 1 : ℕ) : ℂ) = -1 := by rw [hn1_c]; linear_combination hza
    rwa [heq] at h
  have hmz : -z ∈ integers n z := by
    have h := step_mem_integers hm1 (d := 0) (by omega)
    simpa using h
  have h1mz : (1 - z : ℂ) ∈ integers n z := by
    have h := step_mem_integers hm1 (d := 1) (by omega)
    have heq : z * (-1 : ℂ) + ((1 : ℕ) : ℂ) = 1 - z := by push_cast; ring
    rwa [heq] at h
  have hV_sub : V ⊆ integers n z := by
    intro u hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact hm1
    · exact hz1
    · exact hm1z
    · exact hmz
    · exact h1mz
  have hV_step : ∀ u ∈ V, ∀ d : ℕ, d < n → ∃ u' ∈ V, ∃ d' : ℕ, d' < n ∧ u + d = z * u' + d' := by
    intro u hu d hd
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by simp [V], d, hd, by ring⟩
    · by_cases hd1 : d + 1 < n
      · exact ⟨0, by simp [V], d + 1, hd1, by push_cast; ring⟩
      · have hdeq : (d : ℂ) = (n : ℂ) - 1 := by
          have : d = n - 1 := by omega
          rw [this, hn1_c]
        exact ⟨1 - z, by simp [V], 0, by omega, by rw [hdeq]; simp only [Nat.cast_zero, add_zero]; linear_combination hza⟩
    · by_cases hd0 : d = 0
      · subst hd0
        exact ⟨-1 + z, by simp [V], n - 1, by omega, by rw [hn1_c]; linear_combination -hza⟩
      · exact ⟨0, by simp [V], d - 1, by omega, by
          have hd1 : ((d - 1 : ℕ) : ℂ) = (d : ℂ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ d)]; simp
          rw [hd1]; ring⟩
    · exact ⟨1, by simp [V], d, hd, by ring⟩
    · by_cases hd0 : d = 0
      · subst hd0
        exact ⟨z, by simp [V], n - 1, by omega, by rw [hn1_c]; linear_combination -hza⟩
      · exact ⟨1, by simp [V], d - 1, by omega, by
          have hd1 : ((d - 1 : ℕ) : ℂ) = (d : ℂ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ d)]; simp
          rw [hd1]; ring⟩
    · exact ⟨-1, by simp [V], d, hd, by ring⟩
    · by_cases hd1 : d + 1 < n
      · exact ⟨-1, by simp [V], d + 1, hd1, by push_cast; ring⟩
      · have hdeq : (d : ℂ) = (n : ℂ) - 1 := by
          have : d = n - 1 := by omega
          rw [this, hn1_c]
        exact ⟨-z, by simp [V], 0, by omega, by rw [hdeq]; simp only [Nat.cast_zero, add_zero]; linear_combination hza⟩
  exact add_closed_of_carry_set V hV_sub hV_step 1 (by simp [V])

private lemma add_one_of_a_le_neg_one {n : ℕ} {z : ℂ} {a : ℤ}
    (hn : 2 ≤ n) (hza : z ^ 2 = (a : ℂ) * z - (n : ℂ)) (ha_neg : a ≤ -1) (hdisc : a ^ 2 < 4 * (n : ℤ)) :
    ∀ w ∈ integers n z, w + 1 ∈ integers n z := by
  have hna : -a ≤ (n : ℤ) := by
    by_cases hn4 : 4 ≤ n
    · have h1 : (n : ℤ) ≥ 4 := by exact_mod_cast hn4
      nlinarith
    · have : n = 2 ∨ n = 3 := by omega
      rcases this with rfl | rfl <;> (norm_num at hdisc ⊢; nlinarith)
  let V : Set ℂ := {0, 1, -1, (a : ℂ) - z, (a : ℂ) + 1 - z, -(a : ℂ) + z, -(a : ℂ) - 1 + z}
  have h0 : (0 : ℂ) ∈ integers n z := zero_mem_integers n z
  have h1 : (1 : ℂ) ∈ integers n z := by simpa using nat_mem_integers (n := n) (z := z) (d := 1) (by omega)
  have hn1_c : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
  let d1 : ℕ := (-a - 1).toNat
  have hd1_eq : (d1 : ℤ) = -a - 1 := Int.toNat_of_nonneg (by omega)
  have hd1_lt : d1 < n := by omega
  have hma1z : (-(a : ℂ) - 1 + z : ℂ) ∈ integers n z := by
    have h := step_mem_integers h1 (d := d1) hd1_lt
    have hd1_c : (d1 : ℂ) = -(a : ℂ) - 1 := by exact_mod_cast hd1_eq
    have heq : z * 1 + (d1 : ℂ) = -(a : ℂ) - 1 + z := by rw [hd1_c]; ring
    rwa [heq] at h
  let d2 : ℕ := (a + (n : ℤ)).toNat
  have hd2_eq : (d2 : ℤ) = a + (n : ℤ) := Int.toNat_of_nonneg (by omega)
  have hd2_lt : d2 < n := by omega
  have haz : ((a : ℂ) - z : ℂ) ∈ integers n z := by
    have h := step_mem_integers hma1z (d := d2) hd2_lt
    have hd2_c : (d2 : ℂ) = (a : ℂ) + (n : ℂ) := by exact_mod_cast hd2_eq
    have heq : z * (-(a : ℂ) - 1 + z) + (d2 : ℂ) = (a : ℂ) - z := by
      rw [hd2_c]; linear_combination hza
    rwa [heq] at h
  have ha1z_and_maz : ((a : ℂ) + 1 - z ∈ integers n z) ∧ (-(a : ℂ) + z ∈ integers n z) := by
    by_cases ha_eq : a = -1
    · subst ha_eq
      have hmaz : (1 + z : ℂ) ∈ integers n z := by
        have h := step_mem_integers h1 (d := 1) (by omega)
        have heq : z * 1 + ((1 : ℕ) : ℂ) = 1 + z := by push_cast; ring
        rwa [heq] at h
      have hm1 : (-1 : ℂ) ∈ integers n z := by
        have h := step_mem_integers hmaz (d := n - 1) (by omega)
        have heq : z * (1 + z) + ((n - 1 : ℕ) : ℂ) = -1 := by
          rw [hn1_c]; push_cast at hza; linear_combination hza
        rwa [heq] at h
      have h0mz : (0 - z : ℂ) ∈ integers n z := by
        have h := step_mem_integers hm1 (d := 0) (by omega)
        simpa using h
      refine ⟨?_, ?_⟩
      · simpa using h0mz
      · simpa using hmaz
    · have ha_le2 : a ≤ -2 := by omega
      let d3 : ℕ := (a + 1 + (n : ℤ)).toNat
      have hd3_eq : (d3 : ℤ) = a + 1 + (n : ℤ) := Int.toNat_of_nonneg (by omega)
      have hd3_lt : d3 < n := by omega
      have ha1z : ((a : ℂ) + 1 - z : ℂ) ∈ integers n z := by
        have h := step_mem_integers hma1z (d := d3) hd3_lt
        have hd3_c : (d3 : ℂ) = (a : ℂ) + 1 + (n : ℂ) := by exact_mod_cast hd3_eq
        have heq : z * (-(a : ℂ) - 1 + z) + (d3 : ℂ) = (a : ℂ) + 1 - z := by
          rw [hd3_c]; linear_combination hza
        rwa [heq] at h
      have hmaz : (-(a : ℂ) + z : ℂ) ∈ integers n z := by
        by_cases hlt : -a < (n : ℤ)
        · let d4 : ℕ := (-a).toNat
          have hd4_eq : (d4 : ℤ) = -a := Int.toNat_of_nonneg (by omega)
          have hd4_lt : d4 < n := by omega
          have h := step_mem_integers h1 (d := d4) hd4_lt
          have hd4_c : (d4 : ℂ) = -(a : ℂ) := by exact_mod_cast hd4_eq
          have heq : z * 1 + (d4 : ℂ) = -(a : ℂ) + z := by rw [hd4_c]; ring
          rwa [heq] at h
        · have hneq : -a = (n : ℤ) := by omega
          have h := step_mem_integers ha1z (d := 0) (by omega)
          have hna_c : -(a : ℂ) = (n : ℂ) := by exact_mod_cast hneq
          have heq : z * ((a : ℂ) + 1 - z) + ((0 : ℕ) : ℂ) = -(a : ℂ) + z := by
            simp only [Nat.cast_zero, add_zero]
            linear_combination -hza - hna_c
          rwa [heq] at h
      exact ⟨ha1z, hmaz⟩
  have ha1z : (a : ℂ) + 1 - z ∈ integers n z := ha1z_and_maz.1
  have hmaz : -(a : ℂ) + z ∈ integers n z := ha1z_and_maz.2
  have hm1 : (-1 : ℂ) ∈ integers n z := by
    have h := step_mem_integers hmaz (d := n - 1) (by omega)
    have heq : z * (-(a : ℂ) + z) + ((n - 1 : ℕ) : ℂ) = -1 := by
      rw [hn1_c]; linear_combination hza
    rwa [heq] at h
  have hV_sub : V ⊆ integers n z := by
    intro u hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact hm1
    · exact haz
    · exact ha1z
    · exact hmaz
    · exact hma1z
  have hV_step : ∀ u ∈ V, ∀ d : ℕ, d < n → ∃ u' ∈ V, ∃ d' : ℕ, d' < n ∧ u + d = z * u' + d' := by
    intro u hu d hd
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by simp [V], d, hd, by ring⟩
    · by_cases hd1 : d + 1 < n
      · exact ⟨0, by simp [V], d + 1, hd1, by push_cast; ring⟩
      · have hdeq : (d : ℂ) = (n : ℂ) - 1 := by
          have : d = n - 1 := by omega
          rw [this, hn1_c]
        exact ⟨(a : ℂ) - z, by simp [V], 0, by omega, by rw [hdeq]; simp only [Nat.cast_zero, add_zero]; linear_combination hza⟩
    · by_cases hd0 : d = 0
      · subst hd0
        exact ⟨-(a : ℂ) + z, by simp [V], n - 1, by omega, by rw [hn1_c]; linear_combination -hza⟩
      · exact ⟨0, by simp [V], d - 1, by omega, by
          have hd1 : ((d - 1 : ℕ) : ℂ) = (d : ℂ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ d)]; simp
          rw [hd1]; ring⟩
    · by_cases hlt : a + (d : ℤ) < 0
      · let dp : ℕ := (a + (d : ℤ) + (n : ℤ)).toNat
        have hdp_eq : (dp : ℤ) = a + (d : ℤ) + (n : ℤ) := Int.toNat_of_nonneg (by omega)
        have hdp_lt : dp < n := by omega
        have hdp_c : (dp : ℂ) = (a : ℂ) + (d : ℂ) + (n : ℂ) := by exact_mod_cast hdp_eq
        exact ⟨-(a : ℂ) - 1 + z, by simp [V], dp, hdp_lt, by rw [hdp_c]; linear_combination -hza⟩
      · let dp : ℕ := (a + (d : ℤ)).toNat
        have hdp_eq : (dp : ℤ) = a + (d : ℤ) := Int.toNat_of_nonneg (by omega)
        have hdp_lt : dp < n := by omega
        have hdp_c : (dp : ℂ) = (a : ℂ) + (d : ℂ) := by exact_mod_cast hdp_eq
        exact ⟨-1, by simp [V], dp, hdp_lt, by rw [hdp_c]; ring⟩
    · by_cases hlt : a + 1 + (d : ℤ) < 0
      · let dp : ℕ := (a + 1 + (d : ℤ) + (n : ℤ)).toNat
        have hdp_eq : (dp : ℤ) = a + 1 + (d : ℤ) + (n : ℤ) := Int.toNat_of_nonneg (by omega)
        have hdp_lt : dp < n := by omega
        have hdp_c : (dp : ℂ) = (a : ℂ) + 1 + (d : ℂ) + (n : ℂ) := by exact_mod_cast hdp_eq
        exact ⟨-(a : ℂ) - 1 + z, by simp [V], dp, hdp_lt, by rw [hdp_c]; linear_combination -hza⟩
      · let dp : ℕ := (a + 1 + (d : ℤ)).toNat
        have hdp_eq : (dp : ℤ) = a + 1 + (d : ℤ) := Int.toNat_of_nonneg (by omega)
        have hdp_lt : dp < n := by omega
        have hdp_c : (dp : ℂ) = (a : ℂ) + 1 + (d : ℂ) := by exact_mod_cast hdp_eq
        exact ⟨-1, by simp [V], dp, hdp_lt, by rw [hdp_c]; ring⟩
    · by_cases hlt : -a + (d : ℤ) < (n : ℤ)
      · let dp : ℕ := (-a + (d : ℤ)).toNat
        have hdp_eq : (dp : ℤ) = -a + (d : ℤ) := Int.toNat_of_nonneg (by omega)
        have hdp_lt : dp < n := by omega
        have hdp_c : (dp : ℂ) = -(a : ℂ) + (d : ℂ) := by exact_mod_cast hdp_eq
        exact ⟨1, by simp [V], dp, hdp_lt, by rw [hdp_c]; ring⟩
      · let dp : ℕ := (-a + (d : ℤ) - (n : ℤ)).toNat
        have hdp_eq : (dp : ℤ) = -a + (d : ℤ) - (n : ℤ) := Int.toNat_of_nonneg (by omega)
        have hdp_lt : dp < n := by omega
        have hdp_c : (dp : ℂ) = -(a : ℂ) + (d : ℂ) - (n : ℂ) := by exact_mod_cast hdp_eq
        exact ⟨(a : ℂ) + 1 - z, by simp [V], dp, hdp_lt, by rw [hdp_c]; linear_combination hza⟩
    · by_cases hlt : -a - 1 + (d : ℤ) < (n : ℤ)
      · let dp : ℕ := (-a - 1 + (d : ℤ)).toNat
        have hdp_eq : (dp : ℤ) = -a - 1 + (d : ℤ) := Int.toNat_of_nonneg (by omega)
        have hdp_lt : dp < n := by omega
        have hdp_c : (dp : ℂ) = -(a : ℂ) - 1 + (d : ℂ) := by exact_mod_cast hdp_eq
        exact ⟨1, by simp [V], dp, hdp_lt, by rw [hdp_c]; ring⟩
      · let dp : ℕ := (-a - 1 + (d : ℤ) - (n : ℤ)).toNat
        have hdp_eq : (dp : ℤ) = -a - 1 + (d : ℤ) - (n : ℤ) := Int.toNat_of_nonneg (by omega)
        have hdp_lt : dp < n := by omega
        have hdp_c : (dp : ℂ) = -(a : ℂ) - 1 + (d : ℂ) - (n : ℂ) := by exact_mod_cast hdp_eq
        exact ⟨(a : ℂ) + 1 - z, by simp [V], dp, hdp_lt, by rw [hdp_c]; linear_combination hza⟩
  exact add_closed_of_carry_set V hV_sub hV_step 1 (by simp [V])

end OMA.P_mo_295430_R1_H2_R1_H3

theorem OMA.solution : OMA.R_mo_295430_R1_H2_R1.H3 := by
  intro n z hn hz _hc him _hvol hdisj _hsep hzero _hper ⟨a, hza⟩
  refine ⟨1, one_ne_zero, ?_⟩
  have ⟨_, hdisc⟩ := OMA.P_mo_295430_R1_H2_R1_H3.two_re_eq_and_disc hz him hza
  by_cases ha2 : 2 ≤ a
  · exact False.elim (OMA.P_mo_295430_R1_H2_R1_H3.not_two_le_a hn hz him hdisj hzero hza ha2)
  · by_cases ha1 : a = 1
    · subst ha1
      have hza' : z ^ 2 = z - (n : ℂ) := by simpa using hza
      exact OMA.P_mo_295430_R1_H2_R1_H3.add_one_of_a_eq_one hn hza'
    · by_cases ha0 : a = 0
      · subst ha0
        have hza' : z ^ 2 = -(n : ℂ) := by simpa using hza
        exact OMA.P_mo_295430_R1_H2_R1_H3.add_one_of_a_eq_zero hn hza'
      · have ha_neg : a ≤ -1 := by omega
        exact OMA.P_mo_295430_R1_H2_R1_H3.add_one_of_a_le_neg_one hn hza ha_neg hdisc
