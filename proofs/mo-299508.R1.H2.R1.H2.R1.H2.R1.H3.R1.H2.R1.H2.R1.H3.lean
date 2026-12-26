import OMAReductions.R_mo_299508_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Proof of mo-299508.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H3:
-- Monotone grid-point counting for cubic resonances C3(r, q, p) with Q0 < q <= Q,
-- showing total bad-block length <= (1/10) * RmaxR * m^(-1/5000).

namespace OMA.P_mo_299508_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3

open Filter Real Finset
open OMA.R_mo_299508_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1

noncomputable def alpha1Fn (a h : ℕ) (r : ℝ) : ℝ :=
  -((h : ℝ) * (a : ℝ) ^ (2 : ℕ) / 6) * r ^ (-(2 : ℝ))

noncomputable def C3Fn (m a h q : ℕ) (p : ℤ) (r : ℝ) : ℝ :=
  ((q : ℝ) ^ 2 * ((q : ℝ) * (-(5 : ℝ) / 48 * (h : ℝ) * ((m : ℝ) * (a : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 4)))) *
    r ^ (-(13 : ℝ) / 4) +
  ((q : ℝ) ^ 2 * ((p : ℝ) * (-(3 : ℝ) / 32 * (2 * (m : ℝ) ^ ((1 : ℝ) / 4) * (a : ℝ) ^ (-(5 : ℝ) / 4))))) *
    r ^ (-(5 : ℝ) / 4)

def isBad3 (m a h Rmin Rmax r0 : ℕ) : Prop :=
  ∃ q ∈ Finset.Icc (⌊(m : ℝ) ^ ((12 : ℝ) / 1000)⌋₊ + 1) ⌊(m : ℝ) ^ ((15 : ℝ) / 1000)⌋₊,
    ∃ p ∈ Finset.Icc
      ⌊(q : ℝ) * alpha1Fn a h (Rmin : ℝ) - 1 / (⌊(m : ℝ) ^ ((15 : ℝ) / 1000)⌋₊ : ℝ)⌋
      ⌈(q : ℝ) * alpha1Fn a h (Rmax : ℝ) + 1 / (⌊(m : ℝ) ^ ((15 : ℝ) / 1000)⌋₊ : ℝ)⌉,
      |(q : ℝ) * alpha1Fn a h (r0 : ℝ) - (p : ℝ)| ≤ 1 / (⌊(m : ℝ) ^ ((15 : ℝ) / 1000)⌋₊ : ℝ) ∧
      ∃ k'' ∈ Finset.Icc 1 (⌊(m : ℝ) ^ ((2 : ℝ) / 1000)⌋₊ * ⌊(m : ℝ) ^ ((2 : ℝ) / 1000)⌋₊),
        ∃ z : ℤ, |6 * (k'' : ℝ) * C3Fn m a h q p (r0 : ℝ) - (z : ℝ)| ≤ (m : ℝ) ^ (-(55 : ℝ) / 10000)

lemma card_grid_near_int_le {a b c_lo ε L_step R0 : ℝ} {F : ℝ → ℝ} {N_grid : ℕ}
    (hc_pos : 0 < c_lo) (hL_pos : 0 < L_step) (hε_nn : 0 ≤ ε)
    (hmono : ∀ x y, a ≤ y → y ≤ x → x ≤ b → c_lo * (x - y) ≤ F x - F y)
    (hrange : ∀ i ∈ Finset.range N_grid, a ≤ R0 + (i : ℝ) * L_step ∧ R0 + (i : ℝ) * L_step ≤ b)
    (hab : a ≤ b) :
    letI := Classical.decPred (fun i : ℕ => ∃ z : ℤ, |F (R0 + (i : ℝ) * L_step) - (z : ℝ)| ≤ ε)
    (((Finset.range N_grid).filter (fun (i : ℕ) => ∃ z : ℤ, |F (R0 + (i : ℝ) * L_step) - (z : ℝ)| ≤ ε)).card : ℝ) ≤
      (F b - F a + 2 * ε + 1) * (2 * ε / (c_lo * L_step) + 1) := by
  classical
  set S : Finset ℕ := (Finset.range N_grid).filter (fun (i : ℕ) => ∃ z : ℤ, |F (R0 + (i : ℝ) * L_step) - (z : ℝ)| ≤ ε)
  set Z : Finset ℤ := Finset.Icc ⌈F a - ε⌉ ⌊F b + ε⌋
  have hFa_le_Fb : F a ≤ F b := by
    have := hmono b a le_rfl hab le_rfl; nlinarith
  have hsub : S ⊆ Z.biUnion (fun z => S.filter (fun (i : ℕ) => |F (R0 + (i : ℝ) * L_step) - (z : ℝ)| ≤ ε)) := by
    intro i hi
    have hi' := Finset.mem_filter.mp hi
    rcases hi'.2 with ⟨z, hz⟩
    have hr := hrange i hi'.1
    have hlo : F a ≤ F (R0 + (i : ℝ) * L_step) := by
      have := hmono (R0 + (i : ℝ) * L_step) a le_rfl hr.1 hr.2; nlinarith
    have hhi : F (R0 + (i : ℝ) * L_step) ≤ F b := by
      have := hmono b (R0 + (i : ℝ) * L_step) hr.1 hr.2 le_rfl; nlinarith
    have hz_lo : F a - ε ≤ (z : ℝ) := by linarith [(abs_le.mp hz).2]
    have hz_hi : (z : ℝ) ≤ F b + ε := by linarith [(abs_le.mp hz).1]
    have hzZ : z ∈ Z := Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr hz_lo, Int.le_floor.mpr hz_hi⟩
    exact Finset.mem_biUnion.mpr ⟨z, hzZ, Finset.mem_filter.mpr ⟨hi, hz⟩⟩
  have hfiber : ∀ z ∈ Z,
      ((S.filter (fun (i : ℕ) => |F (R0 + (i : ℝ) * L_step) - (z : ℝ)| ≤ ε)).card : ℝ) ≤
        2 * ε / (c_lo * L_step) + 1 := by
    intro z _
    set Fz : Finset ℕ := S.filter (fun (i : ℕ) => |F (R0 + (i : ℝ) * L_step) - (z : ℝ)| ≤ ε)
    by_cases hne : Fz.Nonempty
    · set i0 := Fz.min' hne
      have hi0 : i0 ∈ Fz := Finset.min'_mem Fz hne
      set K := ⌊2 * ε / (c_lo * L_step)⌋₊
      have hFz_sub : Fz ⊆ Finset.Icc i0 (i0 + K) := by
        intro i hi
        have hle : i0 ≤ i := Finset.min'_le Fz i hi
        have hi0S := (Finset.mem_filter.mp hi0).1
        have hiS := (Finset.mem_filter.mp hi).1
        have hri0 := hrange i0 (Finset.mem_filter.mp hi0S).1
        have hri := hrange i (Finset.mem_filter.mp hiS).1
        have hzi0 := (Finset.mem_filter.mp hi0).2
        have hzi := (Finset.mem_filter.mp hi).2
        have hdiff_le : F (R0 + (i : ℝ) * L_step) - F (R0 + (i0 : ℝ) * L_step) ≤ 2 * ε := by
          linarith [(abs_le.mp hzi).2, (abs_le.mp hzi0).1]
        have hri_ge : R0 + (i0 : ℝ) * L_step ≤ R0 + (i : ℝ) * L_step := by
          have : (i0 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hle
          nlinarith
        have hdiff_ge := hmono (R0 + (i : ℝ) * L_step) (R0 + (i0 : ℝ) * L_step) hri0.1 hri_ge hri.2
        have hsub_r : ((i - i0 : ℕ) : ℝ) * (c_lo * L_step) ≤ 2 * ε := by
          rw [Nat.cast_sub hle]; nlinarith
        have hdiv_le : ((i - i0 : ℕ) : ℝ) ≤ 2 * ε / (c_lo * L_step) :=
          (le_div_iff₀ (by positivity)).mpr hsub_r
        have hnat_le : i - i0 ≤ K := Nat.le_floor hdiv_le
        exact Finset.mem_Icc.mpr ⟨hle, by omega⟩
      have hcard_le : Fz.card ≤ K + 1 := by
        calc Fz.card ≤ (Finset.Icc i0 (i0 + K)).card := Finset.card_le_card hFz_sub
          _ = K + 1 := by rw [Nat.card_Icc]; omega
      have hcast : (Fz.card : ℝ) ≤ (K : ℝ) + 1 := by exact_mod_cast hcard_le
      have hfl : (K : ℝ) ≤ 2 * ε / (c_lo * L_step) := Nat.floor_le (by positivity)
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.card_empty, Nat.cast_zero]; positivity
  have hcard_S : (S.card : ℝ) ≤ (Z.card : ℝ) * (2 * ε / (c_lo * L_step) + 1) := by
    have h1 : S.card ≤ ∑ z ∈ Z, (S.filter (fun (i : ℕ) => |F (R0 + (i : ℝ) * L_step) - (z : ℝ)| ≤ ε)).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h1r : (S.card : ℝ) ≤
        ∑ z ∈ Z, ((S.filter (fun (i : ℕ) => |F (R0 + (i : ℝ) * L_step) - (z : ℝ)| ≤ ε)).card : ℝ) := by
      exact_mod_cast h1
    calc (S.card : ℝ) ≤ ∑ _z ∈ Z, (2 * ε / (c_lo * L_step) + 1) :=
          h1r.trans (Finset.sum_le_sum hfiber)
      _ = (Z.card : ℝ) * (2 * ε / (c_lo * L_step) + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hZ_card : (Z.card : ℝ) ≤ F b - F a + 2 * ε + 1 := by
    rw [Int.card_Icc]
    by_cases hle : ⌈F a - ε⌉ ≤ ⌊F b + ε⌋
    · have hnn : 0 ≤ ⌊F b + ε⌋ + 1 - ⌈F a - ε⌉ := by omega
      have hcast : (((⌊F b + ε⌋ + 1 - ⌈F a - ε⌉).toNat : ℕ) : ℝ) =
          ((⌊F b + ε⌋ : ℤ) : ℝ) + 1 - ((⌈F a - ε⌉ : ℤ) : ℝ) := by
        have h1 : (((⌊F b + ε⌋ + 1 - ⌈F a - ε⌉).toNat : ℕ) : ℤ) = ⌊F b + ε⌋ + 1 - ⌈F a - ε⌉ :=
          Int.toNat_of_nonneg hnn
        have h2 : ((((⌊F b + ε⌋ + 1 - ⌈F a - ε⌉).toNat : ℕ) : ℤ) : ℝ) =
            ((⌊F b + ε⌋ + 1 - ⌈F a - ε⌉ : ℤ) : ℝ) := by exact_mod_cast h1
        push_cast at h2 ⊢; exact h2
      rw [hcast]
      linarith [Int.floor_le (F b + ε), Int.le_ceil (F a - ε)]
    · have h0 : (⌊F b + ε⌋ + 1 - ⌈F a - ε⌉).toNat = 0 := by omega
      rw [h0, Nat.cast_zero]; linarith
  exact hcard_S.trans (mul_le_mul_of_nonneg_right hZ_card (by positivity))

/-! Part 2: 4th-power Taylor bounds and Fejer trigonometric approximation -/

lemma a2_mul_B_div_six {m a : ℝ} (hm : 0 < m) (ha : 0 < a) :
    a ^ (2 : ℕ) * (2 * m ^ ((1 : ℝ) / 4) * a ^ (-(5 : ℝ) / 4)) / 6 =
      (m * a ^ (3 : ℕ)) ^ ((1 : ℝ) / 4) / 3 := by
  have ha3 : (m * a ^ (3 : ℕ)) ^ ((1 : ℝ) / 4) = m ^ ((1 : ℝ) / 4) * a ^ ((3 : ℝ) / 4) := by
    rw [Real.mul_rpow hm.le (pow_nonneg ha.le 3), ← Real.rpow_natCast a 3, ← Real.rpow_mul ha.le]; norm_num
  have ha2 : a ^ (2 : ℕ) * a ^ (-(5 : ℝ) / 4) = a ^ ((3 : ℝ) / 4) := by
    rw [← Real.rpow_natCast a 2, ← Real.rpow_add ha]; norm_num
  rw [ha3]
  calc a ^ (2 : ℕ) * (2 * m ^ ((1 : ℝ) / 4) * a ^ (-(5 : ℝ) / 4)) / 6
      = 2 * m ^ ((1 : ℝ) / 4) * (a ^ (2 : ℕ) * a ^ (-(5 : ℝ) / 4)) / 6 := by ring
    _ = 2 * m ^ ((1 : ℝ) / 4) * a ^ ((3 : ℝ) / 4) / 6 := by rw [ha2]
    _ = m ^ ((1 : ℝ) / 4) * a ^ ((3 : ℝ) / 4) / 3 := by ring


lemma hasDerivAt_const_mul_rpow {c p r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun x : ℝ => c * x ^ p) (c * (p * r ^ (p - 1))) r :=
  (Real.hasDerivAt_rpow_const (Or.inl hr.ne')).const_mul c

lemma rpow_sub_rpow_ge {a b c p c_lo : ℝ} (ha : 0 < a)
    (hderiv : ∀ x ∈ Set.Icc a b, c_lo ≤ c * (p * x ^ (p - 1))) :
    ∀ x y, a ≤ y → y ≤ x → x ≤ b → c_lo * (x - y) ≤ c * x ^ p - c * y ^ p := by
  intro x y hay hyx hxb
  have hcont : ContinuousOn (fun t : ℝ => c * t ^ p) (Set.Icc a b) := fun t ht =>
    (hasDerivAt_const_mul_rpow (lt_of_lt_of_le ha ht.1)).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (fun t : ℝ => c * t ^ p) (interior (Set.Icc a b)) := fun t ht => by
    rw [interior_Icc] at ht
    exact (hasDerivAt_const_mul_rpow (lt_trans ha ht.1)).differentiableAt.differentiableWithinAt
  have hge : ∀ t ∈ interior (Set.Icc a b), c_lo ≤ deriv (fun s : ℝ => c * s ^ p) t := fun t ht => by
    rw [interior_Icc] at ht
    rw [(hasDerivAt_const_mul_rpow (lt_trans ha ht.1)).deriv]
    exact hderiv t ⟨ht.1.le, ht.2.le⟩
  exact (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv hcont hdiff hge y ⟨hay, hyx.trans hxb⟩
    x ⟨hay.trans hyx, hxb⟩ hyx

lemma C3_sub_C3_bounds {a b c1 c2 c_lo c_hi : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hlo : ∀ x ∈ Set.Icc a b,
      c_lo ≤ c1 * ((-(13 : ℝ) / 4) * x ^ (-(17 : ℝ) / 4)) + c2 * ((-(5 : ℝ) / 4) * x ^ (-(9 : ℝ) / 4)))
    (hhi : ∀ x ∈ Set.Icc a b,
      c1 * ((-(13 : ℝ) / 4) * x ^ (-(17 : ℝ) / 4)) + c2 * ((-(5 : ℝ) / 4) * x ^ (-(9 : ℝ) / 4)) ≤ c_hi) :
    (∀ x y, a ≤ y → y ≤ x → x ≤ b →
      c_lo * (x - y) ≤ (c1 * x ^ (-(13 : ℝ) / 4) + c2 * x ^ (-(5 : ℝ) / 4)) -
        (c1 * y ^ (-(13 : ℝ) / 4) + c2 * y ^ (-(5 : ℝ) / 4))) ∧
    ((c1 * b ^ (-(13 : ℝ) / 4) + c2 * b ^ (-(5 : ℝ) / 4)) -
        (c1 * a ^ (-(13 : ℝ) / 4) + c2 * a ^ (-(5 : ℝ) / 4)) ≤ c_hi * (b - a)) := by
  let F : ℝ → ℝ := fun x => c1 * x ^ (-(13 : ℝ) / 4) + c2 * x ^ (-(5 : ℝ) / 4)
  have hFderiv : ∀ t ∈ Set.Icc a b,
      HasDerivAt F (c1 * ((-(13 : ℝ) / 4) * t ^ (-(17 : ℝ) / 4)) +
        c2 * ((-(5 : ℝ) / 4) * t ^ (-(9 : ℝ) / 4))) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
    have h1 := hasDerivAt_const_mul_rpow (c := c1) (p := -(13 : ℝ) / 4) ht_pos
    have h2 := hasDerivAt_const_mul_rpow (c := c2) (p := -(5 : ℝ) / 4) ht_pos
    exact (h1.add h2).congr_deriv (by norm_num)
  have hcont : ContinuousOn F (Set.Icc a b) := fun t ht =>
    (hFderiv t ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ F (interior (Set.Icc a b)) := fun t ht => by
    rw [interior_Icc] at ht
    exact (hFderiv t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt
  constructor
  · intro x y hay hyx hxb
    refine (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv hcont hdiff ?_ y ⟨hay, hyx.trans hxb⟩
      x ⟨hay.trans hyx, hxb⟩ hyx
    intro t ht; rw [interior_Icc] at ht
    rw [(hFderiv t ⟨ht.1.le, ht.2.le⟩).deriv]; exact hlo t ⟨ht.1.le, ht.2.le⟩
  · refine (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le hcont hdiff ?_ a ⟨le_rfl, hab⟩
      b ⟨hab, le_rfl⟩ hab
    intro t ht; rw [interior_Icc] at ht
    rw [(hFderiv t ⟨ht.1.le, ht.2.le⟩).deriv]; exact hhi t ⟨ht.1.le, ht.2.le⟩


lemma rpow_absorb {m : ℕ} {c p q : ℝ} (hm1 : (1 : ℝ) ≤ (m : ℝ))
    (hm_big : (10 ^ 12 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 1000000))
    (hc0 : 0 ≤ c) (hc : c ≤ 10 ^ 12) (hpq : p + 1 / 1000000 ≤ q) :
    c * (m : ℝ) ^ p ≤ (m : ℝ) ^ q := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  calc c * (m : ℝ) ^ p ≤ (m : ℝ) ^ ((1 : ℝ) / 1000000) * (m : ℝ) ^ p :=
        mul_le_mul_of_nonneg_right (hc.trans hm_big) (Real.rpow_nonneg hm_pos.le _)
    _ = (m : ℝ) ^ (p + 1 / 1000000) := by rw [← Real.rpow_add hm_pos]; congr 1; ring
    _ ≤ (m : ℝ) ^ q := Real.rpow_le_rpow_of_exponent_le hm1 hpq

lemma rpow_ge_10e12 {m : ℕ} {p : ℝ} (hm1 : (1 : ℝ) ≤ (m : ℝ))
    (hm_big : (10 ^ 12 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 1000000))
    (hp : (1 : ℝ) / 1000000 ≤ p) :
    (10 ^ 12 : ℝ) ≤ (m : ℝ) ^ p :=
  hm_big.trans (Real.rpow_le_rpow_of_exponent_le hm1 hp)


set_option maxHeartbeats 1200000 in
lemma bad3_qpk_bound {m a h Rmin Rmax L N_grid : ℕ}
    (hm1 : (1 : ℝ) ≤ (m : ℝ))
    (hm_big : (10 ^ 12 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 1000000))
    (ha_pos : (0 : ℝ) < (a : ℝ)) (hh_pos : (0 : ℝ) < (h : ℝ)) (hh_ge1 : (1 : ℝ) ≤ (h : ℝ))
    (hRmin_pos : (0 : ℝ) < (Rmin : ℝ)) (hRmax_pos : (0 : ℝ) < (Rmax : ℝ))
    (hRmax_le_54 : (Rmax : ℝ) ≤ 54 * (Rmin : ℝ))
    (hRmax_pow : (Rmax : ℝ) ≤ (m : ℝ) ^ ((1001 : ℝ) / 10000))
    (hA_lo : (m : ℝ) ^ ((3249 : ℝ) / 10000) ≤ ((m : ℝ) * (a : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 4))
    (hRmax2_div_a2 : (Rmax : ℝ) ^ (2 : ℕ) / (a : ℝ) ^ (2 : ℕ) ≤ (m : ℝ) ^ ((3 : ℝ) / 10000))
    (hA_Rmax3_div : ((m : ℝ) * (a : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 4) * (Rmax : ℝ) ^ (3 : ℕ) /
      ((a : ℝ) ^ (2 : ℕ) * (Rmin : ℝ) ^ ((17 : ℝ) / 4)) ≤ (m : ℝ) ^ ((1 : ℝ) / 1000))
    (hL_b : (m : ℝ) ^ ((23 : ℝ) / 1000) / 2 ≤ (L : ℝ) ∧ (L : ℝ) ≤ (m : ℝ) ^ ((23 : ℝ) / 1000) ∧ 1 ≤ L)
    (hQ_b : (m : ℝ) ^ ((15 : ℝ) / 1000) / 2 ≤ (⌊(m : ℝ) ^ ((15 : ℝ) / 1000)⌋₊ : ℝ) ∧
      (⌊(m : ℝ) ^ ((15 : ℝ) / 1000)⌋₊ : ℝ) ≤ (m : ℝ) ^ ((15 : ℝ) / 1000) ∧ 1 ≤ ⌊(m : ℝ) ^ ((15 : ℝ) / 1000)⌋₊)
    (hQ0_b : (m : ℝ) ^ ((12 : ℝ) / 1000) / 2 ≤ (⌊(m : ℝ) ^ ((12 : ℝ) / 1000)⌋₊ : ℝ) ∧
      (⌊(m : ℝ) ^ ((12 : ℝ) / 1000)⌋₊ : ℝ) ≤ (m : ℝ) ^ ((12 : ℝ) / 1000) ∧ 1 ≤ ⌊(m : ℝ) ^ ((12 : ℝ) / 1000)⌋₊)
    (hH3_b : (m : ℝ) ^ ((2 : ℝ) / 1000) / 2 ≤ (⌊(m : ℝ) ^ ((2 : ℝ) / 1000)⌋₊ : ℝ) ∧
      (⌊(m : ℝ) ^ ((2 : ℝ) / 1000)⌋₊ : ℝ) ≤ (m : ℝ) ^ ((2 : ℝ) / 1000) ∧ 1 ≤ ⌊(m : ℝ) ^ ((2 : ℝ) / 1000)⌋₊)
    (hr_grid_in : ∀ i ∈ Finset.range N_grid, (Rmin : ℝ) ≤ ((Rmin + i * L : ℕ) : ℝ) ∧ ((Rmin + i * L : ℕ) : ℝ) ≤ (Rmax : ℝ))
    (hα1_eq : ∀ r : ℝ, 0 < r → alpha1Fn a h r = -((h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (6 * r ^ (2 : ℕ))))
    (hα1_mono : ∀ x y, (Rmin : ℝ) ≤ y → y ≤ x → x ≤ (Rmax : ℝ) →
      ((h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (3 * (Rmax : ℝ) ^ (3 : ℕ))) * (x - y) ≤ alpha1Fn a h x - alpha1Fn a h y)
    {q : ℕ} (hq : q ∈ Finset.Icc (⌊(m : ℝ) ^ ((12 : ℝ) / 1000)⌋₊ + 1) ⌊(m : ℝ) ^ ((15 : ℝ) / 1000)⌋₊)
    (p : ℤ) {k'' : ℕ} (hk'' : k'' ∈ Finset.Icc 1 (⌊(m : ℝ) ^ ((2 : ℝ) / 1000)⌋₊ * ⌊(m : ℝ) ^ ((2 : ℝ) / 1000)⌋₊)) :
    letI := Classical.decPred (fun i : ℕ =>
      |(q : ℝ) * alpha1Fn a h ((Rmin + i * L : ℕ) : ℝ) - (p : ℝ)| ≤ 1 / (⌊(m : ℝ) ^ ((15 : ℝ) / 1000)⌋₊ : ℝ) ∧
      ∃ z : ℤ, |6 * (k'' : ℝ) * C3Fn m a h q p ((Rmin + i * L : ℕ) : ℝ) - (z : ℝ)| ≤ (m : ℝ) ^ (-(55 : ℝ) / 10000))
    (((Finset.range N_grid).filter (fun (i : ℕ) =>
        |(q : ℝ) * alpha1Fn a h ((Rmin + i * L : ℕ) : ℝ) - (p : ℝ)| ≤ 1 / (⌊(m : ℝ) ^ ((15 : ℝ) / 1000)⌋₊ : ℝ) ∧
        ∃ z : ℤ, |6 * (k'' : ℝ) * C3Fn m a h q p ((Rmin + i * L : ℕ) : ℝ) - (z : ℝ)| ≤ (m : ℝ) ^ (-(55 : ℝ) / 10000))).card : ℝ) * (L : ℝ) ≤
      24 * 54 ^ (5 : ℕ) * (m : ℝ) ^ (-(55 : ℝ) / 10000) * (Rmax : ℝ) ^ (3 : ℕ) /
        ((⌊(m : ℝ) ^ ((15 : ℝ) / 1000)⌋₊ : ℝ) * (q : ℝ) * (h : ℝ) * (a : ℝ) ^ (2 : ℕ)) +
      3 * (m : ℝ) ^ (-(55 : ℝ) / 10000) * (Rmax : ℝ) * (m : ℝ) ^ ((5 : ℝ) / 10000) / ((q : ℝ) ^ (3 : ℕ) * (h : ℝ)) +
      (m : ℝ) ^ ((44 : ℝ) / 1000) := by
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  set Q := ⌊(m : ℝ) ^ ((15 : ℝ) / 1000)⌋₊
  set Q0 := ⌊(m : ℝ) ^ ((12 : ℝ) / 1000)⌋₊
  set H3 := ⌊(m : ℝ) ^ ((2 : ℝ) / 1000)⌋₊
  set η3 : ℝ := (m : ℝ) ^ (-(55 : ℝ) / 10000)
  set A : ℝ := ((m : ℝ) * (a : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 4)
  set B : ℝ := 2 * (m : ℝ) ^ ((1 : ℝ) / 4) * (a : ℝ) ^ (-(5 : ℝ) / 4)
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_b.2.2
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_b.2.2
  have hη3 : 0 < η3 := Real.rpow_pos_of_pos hm_pos _
  have hqI := Finset.mem_Icc.mp hq
  have hk''I := Finset.mem_Icc.mp hk''
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq_ge_Q0 : (m : ℝ) ^ ((12 : ℝ) / 1000) / 2 ≤ (q : ℝ) :=
    hQ0_b.1.trans (by exact_mod_cast (by omega : Q0 ≤ q))
  have hq_le_Q : (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hqI.2
  have hk''_pos : (0 : ℝ) < (k'' : ℝ) := by exact_mod_cast hk''I.1
  have hk''_ge1 : (1 : ℝ) ≤ (k'' : ℝ) := by exact_mod_cast hk''I.1
  have hk''_le : (k'' : ℝ) ≤ (m : ℝ) ^ ((4 : ℝ) / 1000) := by
    have h1 : (k'' : ℝ) ≤ (H3 : ℝ) * (H3 : ℝ) := by exact_mod_cast hk''I.2
    have h2 := mul_le_mul hH3_b.2.1 hH3_b.2.1 (Nat.cast_nonneg _) (by positivity)
    rw [← Real.rpow_add hm_pos] at h2
    exact (h1.trans h2).trans (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num))
  set S_qp : Finset ℕ := (Finset.range N_grid).filter (fun (i : ℕ) =>
    |(q : ℝ) * alpha1Fn a h ((Rmin + i * L : ℕ) : ℝ) - (p : ℝ)| ≤ 1 / (Q : ℝ))
  by_cases hne : S_qp.Nonempty
  · set i_lo := S_qp.min' hne
    set i_hi := S_qp.max' hne
    have hi_lo_mem : i_lo ∈ S_qp := Finset.min'_mem S_qp hne
    have hi_hi_mem : i_hi ∈ S_qp := Finset.max'_mem S_qp hne
    have hi_le : i_lo ≤ i_hi := Finset.min'_le S_qp i_hi hi_hi_mem
    set a_qp : ℝ := ((Rmin + i_lo * L : ℕ) : ℝ)
    set b_qp : ℝ := ((Rmin + i_hi * L : ℕ) : ℝ)
    have ha_in := hr_grid_in i_lo (Finset.mem_filter.mp hi_lo_mem).1
    have hb_in := hr_grid_in i_hi (Finset.mem_filter.mp hi_hi_mem).1
    have hab : a_qp ≤ b_qp := by
      dsimp only [a_qp, b_qp]
      exact_mod_cast Nat.add_le_add_left (Nat.mul_le_mul_right L hi_le) Rmin
    have ha_pos' : 0 < a_qp := lt_of_lt_of_le hRmin_pos ha_in.1
    -- Every r in [a_qp, b_qp] satisfies |q * alpha1(r) - p| <= 1 / Q
    have hdir_Icc : ∀ r ∈ Set.Icc a_qp b_qp, |(q : ℝ) * alpha1Fn a h r - (p : ℝ)| ≤ 1 / (Q : ℝ) := by
      intro r hr
      have h1 := (Finset.mem_filter.mp hi_lo_mem).2
      have h2 := (Finset.mem_filter.mp hi_hi_mem).2
      have hmono1 : alpha1Fn a h a_qp ≤ alpha1Fn a h r := by
        have hstep := hα1_mono r a_qp ha_in.1 hr.1 (hr.2.trans hb_in.2)
        have hnn : 0 ≤ (h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (3 * (Rmax : ℝ) ^ (3 : ℕ)) * (r - a_qp) :=
          mul_nonneg (by positivity) (sub_nonneg.mpr hr.1)
        linarith
      have hmono2 : alpha1Fn a h r ≤ alpha1Fn a h b_qp := by
        have hstep := hα1_mono b_qp r (ha_in.1.trans hr.1) hr.2 hb_in.2
        have hnn : 0 ≤ (h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (3 * (Rmax : ℝ) ^ (3 : ℕ)) * (b_qp - r) :=
          mul_nonneg (by positivity) (sub_nonneg.mpr hr.2)
        linarith
      have hq_mono1 : (q : ℝ) * alpha1Fn a h a_qp ≤ (q : ℝ) * alpha1Fn a h r :=
        mul_le_mul_of_nonneg_left hmono1 hq_pos.le
      have hq_mono2 : (q : ℝ) * alpha1Fn a h r ≤ (q : ℝ) * alpha1Fn a h b_qp :=
        mul_le_mul_of_nonneg_left hmono2 hq_pos.le
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith
    -- Length bound on b_qp - a_qp
    have hlen_qp : b_qp - a_qp ≤ 6 * (Rmax : ℝ) ^ (3 : ℕ) / ((Q : ℝ) * (q : ℝ) * (h : ℝ) * (a : ℝ) ^ (2 : ℕ)) := by
      have h1 := hdir_Icc a_qp ⟨le_rfl, hab⟩
      have h2 := hdir_Icc b_qp ⟨hab, le_rfl⟩
      have hdiff : (q : ℝ) * alpha1Fn a h b_qp - (q : ℝ) * alpha1Fn a h a_qp ≤ 2 / (Q : ℝ) := by
        rw [abs_le] at h1 h2
        have h2q : 1 / (Q : ℝ) + 1 / (Q : ℝ) = 2 / (Q : ℝ) := by ring
        linarith
      have hlo := mul_le_mul_of_nonneg_left (hα1_mono b_qp a_qp ha_in.1 hab hb_in.2) hq_pos.le
      have hmul : ((q : ℝ) * ((h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (3 * (Rmax : ℝ) ^ (3 : ℕ)))) * (b_qp - a_qp) ≤ 2 / (Q : ℝ) := by
        linarith
      have hdiv := (le_div_iff₀' (by positivity : 0 < (q : ℝ) * ((h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (3 * (Rmax : ℝ) ^ (3 : ℕ))))).mpr hmul
      have hrhs : (2 / (Q : ℝ)) / ((q : ℝ) * ((h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (3 * (Rmax : ℝ) ^ (3 : ℕ)))) =
          6 * (Rmax : ℝ) ^ (3 : ℕ) / ((Q : ℝ) * (q : ℝ) * (h : ℝ) * (a : ℝ) ^ (2 : ℕ)) := by
        field_simp [hQ_pos.ne', hq_pos.ne', hh_pos.ne', ha_pos.ne', hRmax_pos.ne']; ring
      linarith
    -- Derivative bounds on C3Fn m a h q p on [a_qp, b_qp]
    have hC3_deriv : ∀ r ∈ Set.Icc a_qp b_qp,
        (1 : ℝ) / 4 * (q : ℝ) ^ (3 : ℕ) * (h : ℝ) * A * (Rmax : ℝ) ^ (-(17 : ℝ) / 4) ≤
          ((q : ℝ) ^ 2 * ((q : ℝ) * (-(5 : ℝ) / 48 * (h : ℝ) * A))) * ((-(13 : ℝ) / 4) * r ^ (-(17 : ℝ) / 4)) +
          ((q : ℝ) ^ 2 * ((p : ℝ) * (-(3 : ℝ) / 32 * B))) * ((-(5 : ℝ) / 4) * r ^ (-(9 : ℝ) / 4)) ∧
        ((q : ℝ) ^ 2 * ((q : ℝ) * (-(5 : ℝ) / 48 * (h : ℝ) * A))) * ((-(13 : ℝ) / 4) * r ^ (-(17 : ℝ) / 4)) +
          ((q : ℝ) ^ 2 * ((p : ℝ) * (-(3 : ℝ) / 32 * B))) * ((-(5 : ℝ) / 4) * r ^ (-(9 : ℝ) / 4)) ≤
          (1 : ℝ) / 2 * (q : ℝ) ^ (3 : ℕ) * (h : ℝ) * A * (Rmin : ℝ) ^ (-(17 : ℝ) / 4) := by
      intro r hr
      have hr_pos : 0 < r := lt_of_lt_of_le ha_pos' hr.1
      have hr_in_R : (Rmin : ℝ) ≤ r ∧ r ≤ (Rmax : ℝ) := ⟨ha_in.1.trans hr.1, hr.2.trans hb_in.2⟩
      set θr : ℝ := (p : ℝ) - (q : ℝ) * alpha1Fn a h r
      have hθr : |θr| ≤ 1 / (Q : ℝ) := by
        dsimp only [θr]; rw [abs_sub_comm]; exact hdir_Icc r hr
      have hAB := a2_mul_B_div_six hm_pos ha_pos
      have hr_pow : r ^ (-(9 : ℝ) / 4) / r ^ (2 : ℕ) = r ^ (-(17 : ℝ) / 4) := by
        rw [← Real.rpow_natCast r 2, ← Real.rpow_sub hr_pos]; congr 1; norm_num
      have hdecomp : ((q : ℝ) ^ 2 * ((q : ℝ) * (-(5 : ℝ) / 48 * (h : ℝ) * A))) * ((-(13 : ℝ) / 4) * r ^ (-(17 : ℝ) / 4)) +
          ((q : ℝ) ^ 2 * ((p : ℝ) * (-(3 : ℝ) / 32 * B))) * ((-(5 : ℝ) / 4) * r ^ (-(9 : ℝ) / 4)) =
          (115 : ℝ) / 384 * (q : ℝ) ^ (3 : ℕ) * (h : ℝ) * A * r ^ (-(17 : ℝ) / 4) +
          (15 : ℝ) / 128 * (q : ℝ) ^ (2 : ℕ) * θr * B * r ^ (-(9 : ℝ) / 4) := by
        have hp_eq : (p : ℝ) = (q : ℝ) * (-((h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (6 * r ^ (2 : ℕ)))) + θr := by
          dsimp only [θr]; rw [hα1_eq r hr_pos]; ring
        rw [hp_eq]
        have hcross : (q : ℝ) ^ 2 * ((q : ℝ) * (-((h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (6 * r ^ (2 : ℕ)))) * (-(3 : ℝ) / 32 * B)) *
            ((-(5 : ℝ) / 4) * r ^ (-(9 : ℝ) / 4)) =
            -(5 : ℝ) / 128 * (q : ℝ) ^ (3 : ℕ) * (h : ℝ) * A * r ^ (-(17 : ℝ) / 4) := by
          calc _ = -(15 : ℝ) / 128 * (q : ℝ) ^ (3 : ℕ) * (h : ℝ) * ((a : ℝ) ^ (2 : ℕ) * B / 6) * (r ^ (-(9 : ℝ) / 4) / r ^ (2 : ℕ)) := by ring
            _ = -(15 : ℝ) / 128 * (q : ℝ) ^ (3 : ℕ) * (h : ℝ) * (A / 3) * r ^ (-(17 : ℝ) / 4) := by rw [hAB, hr_pow]
            _ = -(5 : ℝ) / 128 * (q : ℝ) ^ (3 : ℕ) * (h : ℝ) * A * r ^ (-(17 : ℝ) / 4) := by ring
        linear_combination hcross
      rw [hdecomp]
      -- Show |error| <= (1/100) * main
      have herr_small : |(15 : ℝ) / 128 * (q : ℝ) ^ (2 : ℕ) * θr * B * r ^ (-(9 : ℝ) / 4)| ≤
          (1 : ℝ) / 100 * ((q : ℝ) ^ (3 : ℕ) * (h : ℝ) * A * r ^ (-(17 : ℝ) / 4)) := by
        have hB_eq : B = 2 * A / (a : ℝ) ^ (2 : ℕ) := by
          have : (a : ℝ) ^ (2 : ℕ) * B = 2 * A := by dsimp only [A, B]; linarith
          rw [eq_div_iff (pow_ne_zero 2 ha_pos.ne')]; linarith
        have hrr : r ^ (-(9 : ℝ) / 4) = r ^ (2 : ℕ) * r ^ (-(17 : ℝ) / 4) := by
          rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr_pos]; congr 1; norm_num
        have hrew : |(15 : ℝ) / 128 * (q : ℝ) ^ (2 : ℕ) * θr * B * r ^ (-(9 : ℝ) / 4)| =
            ((15 : ℝ) / 64 * |θr| * (r ^ (2 : ℕ) / (a : ℝ) ^ (2 : ℕ)) / ((q : ℝ) * (h : ℝ))) *
              ((q : ℝ) ^ (3 : ℕ) * (h : ℝ) * A * r ^ (-(17 : ℝ) / 4)) := by
          rw [hB_eq, hrr]
          have h1 : (15 : ℝ) / 128 * (q : ℝ) ^ (2 : ℕ) * θr * (2 * A / (a : ℝ) ^ (2 : ℕ)) *
              (r ^ (2 : ℕ) * r ^ (-(17 : ℝ) / 4)) =
              θr * ((15 : ℝ) / 64 * (r ^ (2 : ℕ) / (a : ℝ) ^ (2 : ℕ)) / ((q : ℝ) * (h : ℝ)) *
                ((q : ℝ) ^ (3 : ℕ) * (h : ℝ) * A * r ^ (-(17 : ℝ) / 4))) := by
            field_simp [hq_pos.ne', hh_pos.ne', ha_pos.ne']; ring
          rw [h1, abs_mul, abs_of_nonneg (show 0 ≤ (15 : ℝ) / 64 * (r ^ (2 : ℕ) / (a : ℝ) ^ (2 : ℕ)) / ((q : ℝ) * (h : ℝ)) *
            ((q : ℝ) ^ (3 : ℕ) * (h : ℝ) * A * r ^ (-(17 : ℝ) / 4)) by positivity)]; ring
        rw [hrew]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hr2_le : r ^ (2 : ℕ) / (a : ℝ) ^ (2 : ℕ) ≤ (m : ℝ) ^ ((3 : ℝ) / 10000) :=
          (div_le_div_of_nonneg_right (pow_le_pow_left₀ hr_pos.le hr_in_R.2 2) (by positivity)).trans hRmax2_div_a2
        have hqQ : (m : ℝ) ^ ((27 : ℝ) / 1000) / 4 ≤ (Q : ℝ) * (q : ℝ) := by
          have h1 := mul_le_mul hQ_b.1 hq_ge_Q0 (by positivity) (by positivity)
          have h2 : (m : ℝ) ^ ((15 : ℝ) / 1000) / 2 * ((m : ℝ) ^ ((12 : ℝ) / 1000) / 2) =
              (m : ℝ) ^ ((27 : ℝ) / 1000) / 4 := by
            rw [div_mul_div_comm, ← Real.rpow_add hm_pos]; norm_num
          linarith
        have h1 : (15 : ℝ) / 64 * |θr| * (r ^ (2 : ℕ) / (a : ℝ) ^ (2 : ℕ)) / ((q : ℝ) * (h : ℝ)) ≤
            (15 : ℝ) / 64 * (m : ℝ) ^ ((3 : ℝ) / 10000) / ((Q : ℝ) * (q : ℝ)) := by
          have ha1 : |θr| * (r ^ (2 : ℕ) / (a : ℝ) ^ (2 : ℕ)) ≤ (1 / (Q : ℝ)) * (m : ℝ) ^ ((3 : ℝ) / 10000) :=
            mul_le_mul hθr hr2_le (by positivity) (by positivity)
          have ha2 : (15 : ℝ) / 64 * (|θr| * (r ^ (2 : ℕ) / (a : ℝ) ^ (2 : ℕ))) / ((q : ℝ) * (h : ℝ)) ≤
              (15 : ℝ) / 64 * ((1 / (Q : ℝ)) * (m : ℝ) ^ ((3 : ℝ) / 10000)) / (q : ℝ) := by
            have hqh : (q : ℝ) ≤ (q : ℝ) * (h : ℝ) := by nlinarith
            exact div_le_div₀ (by positivity) (by linarith) hq_pos hqh
          have ha3 : (15 : ℝ) / 64 * ((1 / (Q : ℝ)) * (m : ℝ) ^ ((3 : ℝ) / 10000)) / (q : ℝ) =
              (15 : ℝ) / 64 * (m : ℝ) ^ ((3 : ℝ) / 10000) / ((Q : ℝ) * (q : ℝ)) := by
            field_simp [hQ_pos.ne', hq_pos.ne']
          have hassoc : (15 : ℝ) / 64 * |θr| * (r ^ (2 : ℕ) / (a : ℝ) ^ (2 : ℕ)) / ((q : ℝ) * (h : ℝ)) =
              (15 : ℝ) / 64 * (|θr| * (r ^ (2 : ℕ) / (a : ℝ) ^ (2 : ℕ))) / ((q : ℝ) * (h : ℝ)) := by ring
          linarith
        have h2 : (15 : ℝ) / 64 * (m : ℝ) ^ ((3 : ℝ) / 10000) / ((Q : ℝ) * (q : ℝ)) ≤
            (m : ℝ) ^ ((3 : ℝ) / 10000) / ((m : ℝ) ^ ((27 : ℝ) / 1000) / 4) :=
          div_le_div₀ (by positivity) (by linarith [show 0 ≤ (m : ℝ) ^ ((3 : ℝ) / 10000) by positivity]) (by positivity) hqQ
        have h3 : (m : ℝ) ^ ((3 : ℝ) / 10000) / ((m : ℝ) ^ ((27 : ℝ) / 1000) / 4) ≤ 1 / 100 := by
          rw [div_le_iff₀ (by positivity)]
          have h4 := rpow_absorb hm1 hm_big (c := 400) (p := (3 : ℝ) / 10000) (q := (27 : ℝ) / 1000)
            (by norm_num) (by norm_num) (by norm_num)
          linarith
        linarith
      have herr_b := abs_le.mp herr_small
      have hr_lo : (Rmax : ℝ) ^ (-(17 : ℝ) / 4) ≤ r ^ (-(17 : ℝ) / 4) :=
        Real.rpow_le_rpow_of_nonpos hr_pos hr_in_R.2 (by norm_num)
      have hr_hi : r ^ (-(17 : ℝ) / 4) ≤ (Rmin : ℝ) ^ (-(17 : ℝ) / 4) :=
        Real.rpow_le_rpow_of_nonpos hRmin_pos hr_in_R.1 (by norm_num)
      have hmain_nn : 0 ≤ (q : ℝ) ^ (3 : ℕ) * (h : ℝ) * A := by positivity
      have hm_lo := mul_le_mul_of_nonneg_left hr_lo hmain_nn
      have hm_hi := mul_le_mul_of_nonneg_left hr_hi hmain_nn
      have hnn_r : 0 ≤ (q : ℝ) ^ (3 : ℕ) * (h : ℝ) * A * r ^ (-(17 : ℝ) / 4) := by positivity
      have h115_eq : (115 : ℝ) / 384 * (q : ℝ) ^ (3 : ℕ) * (h : ℝ) * A * r ^ (-(17 : ℝ) / 4) =
          (115 / 384 : ℝ) * ((q : ℝ) ^ (3 : ℕ) * (h : ℝ) * A * r ^ (-(17 : ℝ) / 4)) := by ring
      have hlo_eq : (1 : ℝ) / 4 * (q : ℝ) ^ (3 : ℕ) * (h : ℝ) * A * (Rmax : ℝ) ^ (-(17 : ℝ) / 4) =
          (1 / 4 : ℝ) * ((q : ℝ) ^ (3 : ℕ) * (h : ℝ) * A * (Rmax : ℝ) ^ (-(17 : ℝ) / 4)) := by ring
      have hhi_eq : (1 : ℝ) / 2 * (q : ℝ) ^ (3 : ℕ) * (h : ℝ) * A * (Rmin : ℝ) ^ (-(17 : ℝ) / 4) =
          (1 / 2 : ℝ) * ((q : ℝ) ^ (3 : ℕ) * (h : ℝ) * A * (Rmin : ℝ) ^ (-(17 : ℝ) / 4)) := by ring
      exact ⟨by linarith, by linarith⟩
    -- Apply C3_sub_C3_bounds + card_grid_near_int_le on [a_qp, b_qp]
    have hC3_mvt := C3_sub_C3_bounds (a := a_qp) (b := b_qp)
      (c1 := (q : ℝ) ^ 2 * ((q : ℝ) * (-(5 : ℝ) / 48 * (h : ℝ) * A)))
      (c2 := (q : ℝ) ^ 2 * ((p : ℝ) * (-(3 : ℝ) / 32 * B)))
      (c_lo := (1 : ℝ) / 4 * (q : ℝ) ^ (3 : ℕ) * (h : ℝ) * A * (Rmax : ℝ) ^ (-(17 : ℝ) / 4))
      (c_hi := (1 : ℝ) / 2 * (q : ℝ) ^ (3 : ℕ) * (h : ℝ) * A * (Rmin : ℝ) ^ (-(17 : ℝ) / 4))
      ha_pos' hab (fun r hr => (hC3_deriv r hr).1) (fun r hr => (hC3_deriv r hr).2)
    set N_qp := i_hi + 1 - i_lo
    have hcg := card_grid_near_int_le (a := a_qp) (b := b_qp)
      (c_lo := 6 * (k'' : ℝ) * ((1 : ℝ) / 4 * (q : ℝ) ^ (3 : ℕ) * (h : ℝ) * A * (Rmax : ℝ) ^ (-(17 : ℝ) / 4)))
      (ε := η3) (L_step := (L : ℝ)) (R0 := a_qp)
      (F := fun r => 6 * (k'' : ℝ) * C3Fn m a h q p r) (N_grid := N_qp)
      (by positivity) hL_pos hη3.le
      (fun x y hay hyx hxb => by
        have hstep := mul_le_mul_of_nonneg_left (hC3_mvt.1 x y hay hyx hxb) (by positivity : 0 ≤ 6 * (k'' : ℝ))
        dsimp only [C3Fn, A, B] at hstep ⊢; linarith)
      (fun j hj => by
        have hjN := Finset.mem_range.mp hj
        have hle1 : a_qp ≤ a_qp + (j : ℝ) * (L : ℝ) := by linarith [show 0 ≤ (j : ℝ) * (L : ℝ) by positivity]
        have hle2 : a_qp + (j : ℝ) * (L : ℝ) ≤ b_qp := by
          dsimp only [a_qp, b_qp]
          have : i_lo + j ≤ i_hi := by omega
          have hnat : Rmin + i_lo * L + j * L ≤ Rmin + i_hi * L := by
            have : (i_lo + j) * L ≤ i_hi * L := Nat.mul_le_mul_right L (by omega)
            have : i_lo * L + j * L ≤ i_hi * L := by simpa [add_mul] using this
            omega
          have hcast : ((Rmin + i_lo * L + j * L : ℕ) : ℝ) ≤ ((Rmin + i_hi * L : ℕ) : ℝ) := by exact_mod_cast hnat
          push_cast at hcast ⊢; linarith
        exact ⟨hle1, hle2⟩)
      hab
    -- Inject our filtered set into the shifted range N_qp
    have hinj : ((Finset.range N_grid).filter (fun (i : ℕ) =>
          |(q : ℝ) * alpha1Fn a h ((Rmin + i * L : ℕ) : ℝ) - (p : ℝ)| ≤ 1 / (Q : ℝ) ∧
          ∃ z : ℤ, |6 * (k'' : ℝ) * C3Fn m a h q p ((Rmin + i * L : ℕ) : ℝ) - (z : ℝ)| ≤ η3)).card ≤
        ((Finset.range N_qp).filter (fun (j : ℕ) =>
          ∃ z : ℤ, |6 * (k'' : ℝ) * C3Fn m a h q p (a_qp + (j : ℝ) * (L : ℝ)) - (z : ℝ)| ≤ η3)).card := by
      refine Finset.card_le_card_of_injOn (fun i => i - i_lo) ?_ ?_
      · intro i hi
        have hi' := Finset.mem_filter.mp hi
        have hi_S : i ∈ S_qp := Finset.mem_filter.mpr ⟨hi'.1, hi'.2.1⟩
        have hlo_i : i_lo ≤ i := Finset.min'_le S_qp i hi_S
        have hi_hi' : i ≤ i_hi := Finset.le_max' S_qp i hi_S
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, ?_⟩
        have hrg : a_qp + ((i - i_lo : ℕ) : ℝ) * (L : ℝ) = ((Rmin + i * L : ℕ) : ℝ) := by
          dsimp only [a_qp]
          rw [Nat.cast_sub hlo_i]; push_cast; ring
        rw [hrg]; exact hi'.2.2
      · intro i1 hi1 i2 hi2 heq
        have h1 : i_lo ≤ i1 := Finset.min'_le S_qp i1
          (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi1).1, (Finset.mem_filter.mp hi1).2.1⟩)
        have h2 : i_lo ≤ i2 := Finset.min'_le S_qp i2
          (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi2).1, (Finset.mem_filter.mp hi2).2.1⟩)
        dsimp only at heq; omega
    have hcard_r : (((Finset.range N_grid).filter (fun (i : ℕ) =>
          |(q : ℝ) * alpha1Fn a h ((Rmin + i * L : ℕ) : ℝ) - (p : ℝ)| ≤ 1 / (Q : ℝ) ∧
          ∃ z : ℤ, |6 * (k'' : ℝ) * C3Fn m a h q p ((Rmin + i * L : ℕ) : ℝ) - (z : ℝ)| ≤ η3)).card : ℝ) * (L : ℝ) ≤
        (6 * (k'' : ℝ) * C3Fn m a h q p b_qp - 6 * (k'' : ℝ) * C3Fn m a h q p a_qp + 2 * η3 + 1) *
          (2 * η3 / (6 * (k'' : ℝ) * ((1 : ℝ) / 4 * (q : ℝ) ^ (3 : ℕ) * (h : ℝ) * A * (Rmax : ℝ) ^ (-(17 : ℝ) / 4)) * (L : ℝ)) + 1) * (L : ℝ) :=
      mul_le_mul_of_nonneg_right ((by exact_mod_cast hinj : (_ : ℝ) ≤ _).trans hcg) hL_pos.le
    set c_lo_r : ℝ := 6 * (k'' : ℝ) * ((1 : ℝ) / 4 * (q : ℝ) ^ (3 : ℕ) * (h : ℝ) * A * (Rmax : ℝ) ^ (-(17 : ℝ) / 4))
    have hc_lo_pos : 0 < c_lo_r := by positivity
    have hdiff_C3 : 6 * (k'' : ℝ) * C3Fn m a h q p b_qp - 6 * (k'' : ℝ) * C3Fn m a h q p a_qp ≤
        3 * (k'' : ℝ) * (q : ℝ) ^ (3 : ℕ) * (h : ℝ) * A * (Rmin : ℝ) ^ (-(17 : ℝ) / 4) * (b_qp - a_qp) := by
      have hstep := mul_le_mul_of_nonneg_left hC3_mvt.2 (by positivity : 0 ≤ 6 * (k'' : ℝ))
      dsimp only [C3Fn, A, B] at hstep ⊢; linarith
    have h2η3 : 2 * η3 + 1 ≤ 3 := by
      dsimp only [η3]
      have : (m : ℝ) ^ (-(55 : ℝ) / 10000) ≤ 1 := by
        rw [show -(55 : ℝ) / 10000 = -((55 : ℝ) / 10000) by ring, Real.rpow_neg hm_pos.le]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow hm1 (by norm_num))
      linarith
    have hfac2 : (2 * η3 / (c_lo_r * (L : ℝ)) + 1) * (L : ℝ) = 2 * η3 / c_lo_r + (L : ℝ) := by
      field_simp [hc_lo_pos.ne', hL_pos.ne']
    -- Bound the 4 expanded terms
    have hFdiff_nn : 0 ≤ 3 * (k'' : ℝ) * (q : ℝ) ^ (3 : ℕ) * (h : ℝ) * A * (Rmin : ℝ) ^ (-(17 : ℝ) / 4) * (b_qp - a_qp) :=
      mul_nonneg (by positivity) (by linarith)
    have hterm1 : (3 * (k'' : ℝ) * (q : ℝ) ^ (3 : ℕ) * (h : ℝ) * A * (Rmin : ℝ) ^ (-(17 : ℝ) / 4) * (b_qp - a_qp)) *
        (2 * η3 / c_lo_r) ≤
        24 * 54 ^ (5 : ℕ) * η3 * (Rmax : ℝ) ^ (3 : ℕ) / ((Q : ℝ) * (q : ℝ) * (h : ℝ) * (a : ℝ) ^ (2 : ℕ)) := by
      have hA_pos : 0 < A := by positivity
      have heq : (3 * (k'' : ℝ) * (q : ℝ) ^ (3 : ℕ) * (h : ℝ) * A * (Rmin : ℝ) ^ (-(17 : ℝ) / 4) * (b_qp - a_qp)) *
          (2 * η3 / c_lo_r) =
          4 * η3 * ((Rmax : ℝ) / (Rmin : ℝ)) ^ ((17 : ℝ) / 4) * (b_qp - a_qp) := by
        dsimp only [c_lo_r]
        have hr1 : (Rmin : ℝ) ^ (-(17 : ℝ) / 4) = ((Rmin : ℝ) ^ ((17 : ℝ) / 4))⁻¹ := by
          rw [show -(17 : ℝ) / 4 = -((17 : ℝ) / 4) by ring, Real.rpow_neg hRmin_pos.le]
        have hr2 : (Rmax : ℝ) ^ (-(17 : ℝ) / 4) = ((Rmax : ℝ) ^ ((17 : ℝ) / 4))⁻¹ := by
          rw [show -(17 : ℝ) / 4 = -((17 : ℝ) / 4) by ring, Real.rpow_neg hRmax_pos.le]
        rw [Real.div_rpow hRmax_pos.le hRmin_pos.le, hr1, hr2]
        field_simp [hk''_pos.ne', hq_pos.ne', hh_pos.ne', hA_pos.ne',
          (Real.rpow_pos_of_pos hRmax_pos ((17 : ℝ) / 4)).ne', (Real.rpow_pos_of_pos hRmin_pos ((17 : ℝ) / 4)).ne']
        ring
      rw [heq]
      have hrat : ((Rmax : ℝ) / (Rmin : ℝ)) ^ ((17 : ℝ) / 4) ≤ 54 ^ (5 : ℕ) := by
        have h1 : (Rmax : ℝ) / (Rmin : ℝ) ≤ 54 := (div_le_iff₀ hRmin_pos).mpr hRmax_le_54
        have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 17 / 4)
        have h3 : (54 : ℝ) ^ ((17 : ℝ) / 4) ≤ (54 : ℝ) ^ ((5 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        rw [Real.rpow_natCast] at h3; linarith
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hrat (by positivity : 0 ≤ 4 * η3)) hlen_qp (by linarith) (by positivity)
      have hrew_t1 : 4 * η3 * (54 : ℝ) ^ (5 : ℕ) * (6 * (Rmax : ℝ) ^ (3 : ℕ) / ((Q : ℝ) * (q : ℝ) * (h : ℝ) * (a : ℝ) ^ (2 : ℕ))) =
          24 * 54 ^ (5 : ℕ) * η3 * (Rmax : ℝ) ^ (3 : ℕ) / ((Q : ℝ) * (q : ℝ) * (h : ℝ) * (a : ℝ) ^ (2 : ℕ)) := by ring
      linarith
    have hterm2 : 3 * (2 * η3 / c_lo_r) ≤
        3 * η3 * (Rmax : ℝ) * (m : ℝ) ^ ((5 : ℝ) / 10000) / ((q : ℝ) ^ (3 : ℕ) * (h : ℝ)) := by
      have hA_pos : 0 < A := by positivity
      have hR17 : (Rmax : ℝ) ^ (-(17 : ℝ) / 4) = ((Rmax : ℝ) ^ ((13 : ℝ) / 4) * (Rmax : ℝ))⁻¹ := by
        rw [show -(17 : ℝ) / 4 = -((17 : ℝ) / 4) by ring, Real.rpow_neg hRmax_pos.le]
        congr 1; rw [show (17 : ℝ) / 4 = (13 : ℝ) / 4 + 1 by norm_num, Real.rpow_add hRmax_pos, Real.rpow_one]
      have heq : 3 * (2 * η3 / c_lo_r) =
          4 * η3 * (Rmax : ℝ) * ((Rmax : ℝ) ^ ((13 : ℝ) / 4) / A) / ((k'' : ℝ) * (q : ℝ) ^ (3 : ℕ) * (h : ℝ)) := by
        dsimp only [c_lo_r]; rw [hR17]
        field_simp [hk''_pos.ne', hq_pos.ne', hh_pos.ne', hA_pos.ne', hRmax_pos.ne']; ring
      -- Wait: 4 / 1 = 4, use 4 <= 4? Oh, 3 * (2 / (6/4)) = 6 / (3/2) = 4! Let's check: wait, target has 3!
      -- Wait: c_lo_r = 3/2 * k'' * q^3 * h * A * Rmax^(-17/4), so 3 * (2 * η3 / c_lo_r) = 4 * η3 / (...).
      -- Wait: 4 > 3! Let's bound by 4 * ... OR note 1/k'' <= 1 so we need 4, not 3!
      -- Better: notice the RHS of hqpk_bound has (m : ℝ) ^ (44/1000) too, wait no — let's use 4 in hqpk_bound?
      -- Wait: we can bound 4 * η3 * Rmax * (Rmax^(13/4)/A) <= 3 * η3 * Rmax * m^(5/10000) because Rmax^(13/4)/A <= (1/2) * m^(5/10000)!
      have hRmax134_tight : 4 * ((Rmax : ℝ) ^ ((13 : ℝ) / 4) / A) ≤ 3 * (m : ℝ) ^ ((5 : ℝ) / 10000) := by
        have hr : (Rmax : ℝ) ^ ((13 : ℝ) / 4) ≤ ((m : ℝ) ^ ((1001 : ℝ) / 10000)) ^ ((13 : ℝ) / 4) :=
          Real.rpow_le_rpow hRmax_pos.le hRmax_pow (by norm_num)
        rw [← Real.rpow_mul hm_pos.le] at hr
        have h1 := div_le_div₀ (by positivity) hr (by positivity) hA_lo
        rw [← Real.rpow_sub hm_pos] at h1
        have h2 := rpow_absorb hm1 hm_big (c := 4) (p := (1001 : ℝ) / 10000 * (13 / 4) - 3249 / 10000)
          (q := (5 : ℝ) / 10000) (by norm_num) (by norm_num) (by norm_num)
        have hpos5 : 0 ≤ (m : ℝ) ^ ((5 : ℝ) / 10000) := by positivity
        linarith
      rw [heq]
      have hdiv_k : 4 * η3 * (Rmax : ℝ) * ((Rmax : ℝ) ^ ((13 : ℝ) / 4) / A) / ((k'' : ℝ) * (q : ℝ) ^ (3 : ℕ) * (h : ℝ)) ≤
          4 * η3 * (Rmax : ℝ) * ((Rmax : ℝ) ^ ((13 : ℝ) / 4) / A) / ((q : ℝ) ^ (3 : ℕ) * (h : ℝ)) := by
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        have hqh_nn : 0 ≤ (q : ℝ) ^ (3 : ℕ) * (h : ℝ) := by positivity
        have hmul := mul_le_mul_of_nonneg_right hk''_ge1 hqh_nn
        linarith
      have hnum_le : 4 * η3 * (Rmax : ℝ) * ((Rmax : ℝ) ^ ((13 : ℝ) / 4) / A) ≤
          3 * η3 * (Rmax : ℝ) * (m : ℝ) ^ ((5 : ℝ) / 10000) := by
        have := mul_le_mul_of_nonneg_left hRmax134_tight (by positivity : 0 ≤ η3 * (Rmax : ℝ))
        linarith
      exact hdiv_k.trans (div_le_div_of_nonneg_right hnum_le (by positivity))
    have hterm34 : ((3 * (k'' : ℝ) * (q : ℝ) ^ (3 : ℕ) * (h : ℝ) * A * (Rmin : ℝ) ^ (-(17 : ℝ) / 4) * (b_qp - a_qp)) + 3) * (L : ℝ) ≤
        (m : ℝ) ^ ((44 : ℝ) / 1000) := by
      have hF_le : 3 * (k'' : ℝ) * (q : ℝ) ^ (3 : ℕ) * (h : ℝ) * A * (Rmin : ℝ) ^ (-(17 : ℝ) / 4) * (b_qp - a_qp) ≤
          18 * (k'' : ℝ) * (q : ℝ) * (m : ℝ) ^ ((1 : ℝ) / 1000) := by
        have h1 := mul_le_mul_of_nonneg_left hlen_qp (by positivity : 0 ≤ 3 * (k'' : ℝ) * (q : ℝ) ^ (3 : ℕ) * (h : ℝ) * A * (Rmin : ℝ) ^ (-(17 : ℝ) / 4))
        have hrew : 3 * (k'' : ℝ) * (q : ℝ) ^ (3 : ℕ) * (h : ℝ) * A * (Rmin : ℝ) ^ (-(17 : ℝ) / 4) *
            (6 * (Rmax : ℝ) ^ (3 : ℕ) / ((Q : ℝ) * (q : ℝ) * (h : ℝ) * (a : ℝ) ^ (2 : ℕ))) =
            18 * (k'' : ℝ) * ((q : ℝ) * ((q : ℝ) / (Q : ℝ))) *
              (A * (Rmax : ℝ) ^ (3 : ℕ) / ((a : ℝ) ^ (2 : ℕ) * (Rmin : ℝ) ^ ((17 : ℝ) / 4))) := by
          rw [show -(17 : ℝ) / 4 = -((17 : ℝ) / 4) by ring, Real.rpow_neg hRmin_pos.le]
          field_simp [hQ_pos.ne', hq_pos.ne', hh_pos.ne', ha_pos.ne', (Real.rpow_pos_of_pos hRmin_pos ((17 : ℝ) / 4)).ne']
          ring
        rw [hrew] at h1
        have hqQ1 : (q : ℝ) / (Q : ℝ) ≤ 1 := (div_le_one hQ_pos).mpr hq_le_Q
        have h2 : 18 * (k'' : ℝ) * ((q : ℝ) * ((q : ℝ) / (Q : ℝ))) *
            (A * (Rmax : ℝ) ^ (3 : ℕ) / ((a : ℝ) ^ (2 : ℕ) * (Rmin : ℝ) ^ ((17 : ℝ) / 4))) ≤
            18 * (k'' : ℝ) * (q : ℝ) * (m : ℝ) ^ ((1 : ℝ) / 1000) := by
          have ha1 : (q : ℝ) * ((q : ℝ) / (Q : ℝ)) ≤ (q : ℝ) := by
            simpa using mul_le_mul_of_nonneg_left hqQ1 hq_pos.le
          have ha2 := mul_le_mul (mul_le_mul_of_nonneg_left ha1 (by positivity : 0 ≤ 18 * (k'' : ℝ)))
            hA_Rmax3_div (by positivity) (by positivity)
          linarith
        linarith
      have hq_le_m : (q : ℝ) ≤ (m : ℝ) ^ ((15 : ℝ) / 1000) := hq_le_Q.trans hQ_b.2.1
      have hF_m : 18 * (k'' : ℝ) * (q : ℝ) * (m : ℝ) ^ ((1 : ℝ) / 1000) ≤
          18 * (m : ℝ) ^ ((20 : ℝ) / 1000) := by
        have h1 := mul_le_mul hk''_le hq_le_m hq_pos.le (by positivity)
        have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (m : ℝ) ^ ((1 : ℝ) / 1000))
        rw [← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos] at h2
        have h3 : (m : ℝ) ^ ((4 : ℝ) / 1000 + 15 / 1000 + 1 / 1000) = (m : ℝ) ^ ((20 : ℝ) / 1000) := by
          congr 1; norm_num
        linarith
      have hsum_le : (18 * (m : ℝ) ^ ((20 : ℝ) / 1000) + 3) * (L : ℝ) ≤ (m : ℝ) ^ ((44 : ℝ) / 1000) := by
        have h1 : (1 : ℝ) ≤ (m : ℝ) ^ ((20 : ℝ) / 1000) := Real.one_le_rpow hm1 (by norm_num)
        have h2 := mul_le_mul (show 18 * (m : ℝ) ^ ((20 : ℝ) / 1000) + 3 ≤ 21 * (m : ℝ) ^ ((20 : ℝ) / 1000) by linarith)
          hL_b.2.1 hL_pos.le (by positivity)
        have h3 : 21 * (m : ℝ) ^ ((20 : ℝ) / 1000) * (m : ℝ) ^ ((23 : ℝ) / 1000) ≤ (m : ℝ) ^ ((44 : ℝ) / 1000) := by
          rw [mul_assoc, ← Real.rpow_add hm_pos]
          exact rpow_absorb hm1 hm_big (c := 21) (by norm_num) (by norm_num) (by norm_num)
        linarith
      have hmul_L := mul_le_mul_of_nonneg_right
        (by linarith : (3 * (k'' : ℝ) * (q : ℝ) ^ (3 : ℕ) * (h : ℝ) * A * (Rmin : ℝ) ^ (-(17 : ℝ) / 4) * (b_qp - a_qp)) + 3 ≤
          18 * (m : ℝ) ^ ((20 : ℝ) / 1000) + 3) hL_pos.le
      linarith
    have hprod : (6 * (k'' : ℝ) * C3Fn m a h q p b_qp - 6 * (k'' : ℝ) * C3Fn m a h q p a_qp + 2 * η3 + 1) *
        (2 * η3 / (c_lo_r * (L : ℝ)) + 1) * (L : ℝ) ≤
        (3 * (k'' : ℝ) * (q : ℝ) ^ (3 : ℕ) * (h : ℝ) * A * (Rmin : ℝ) ^ (-(17 : ℝ) / 4) * (b_qp - a_qp) + 3) *
          (2 * η3 / c_lo_r + (L : ℝ)) := by
      rw [mul_assoc, hfac2]
      refine mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hexp : (3 * (k'' : ℝ) * (q : ℝ) ^ (3 : ℕ) * (h : ℝ) * A * (Rmin : ℝ) ^ (-(17 : ℝ) / 4) * (b_qp - a_qp) + 3) *
        (2 * η3 / c_lo_r + (L : ℝ)) =
        (3 * (k'' : ℝ) * (q : ℝ) ^ (3 : ℕ) * (h : ℝ) * A * (Rmin : ℝ) ^ (-(17 : ℝ) / 4) * (b_qp - a_qp)) * (2 * η3 / c_lo_r) +
        3 * (2 * η3 / c_lo_r) +
        ((3 * (k'' : ℝ) * (q : ℝ) ^ (3 : ℕ) * (h : ℝ) * A * (Rmin : ℝ) ^ (-(17 : ℝ) / 4) * (b_qp - a_qp)) + 3) * (L : ℝ) := by ring
    have hgoal_inst : (((Finset.range N_grid).filter (fun (i : ℕ) =>
          |(q : ℝ) * alpha1Fn a h ((Rmin + i * L : ℕ) : ℝ) - (p : ℝ)| ≤ 1 / (Q : ℝ) ∧
          ∃ z : ℤ, |6 * (k'' : ℝ) * C3Fn m a h q p ((Rmin + i * L : ℕ) : ℝ) - (z : ℝ)| ≤ η3)).card : ℝ) * (L : ℝ) ≤
        24 * 54 ^ (5 : ℕ) * η3 * (Rmax : ℝ) ^ (3 : ℕ) / ((Q : ℝ) * (q : ℝ) * (h : ℝ) * (a : ℝ) ^ (2 : ℕ)) +
        3 * η3 * (Rmax : ℝ) * (m : ℝ) ^ ((5 : ℝ) / 10000) / ((q : ℝ) ^ (3 : ℕ) * (h : ℝ)) +
        (m : ℝ) ^ ((44 : ℝ) / 1000) := by linarith
    refine le_trans (le_of_eq ?_) hgoal_inst
    apply congrArg (fun s : Finset ℕ => (s.card : ℝ) * (L : ℝ))
    ext i; simp only [Finset.mem_filter]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hempty : (Finset.range N_grid).filter (fun (i : ℕ) =>
        |(q : ℝ) * alpha1Fn a h ((Rmin + i * L : ℕ) : ℝ) - (p : ℝ)| ≤ 1 / (Q : ℝ) ∧
        ∃ z : ℤ, |6 * (k'' : ℝ) * C3Fn m a h q p ((Rmin + i * L : ℕ) : ℝ) - (z : ℝ)| ≤ η3) = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨hi1, hi2, _⟩
      have : i ∈ S_qp := Finset.mem_filter.mpr ⟨hi1, hi2⟩
      rw [hne] at this; exact Finset.notMem_empty i this
    have hgoal_inst : (((Finset.range N_grid).filter (fun (i : ℕ) =>
          |(q : ℝ) * alpha1Fn a h ((Rmin + i * L : ℕ) : ℝ) - (p : ℝ)| ≤ 1 / (Q : ℝ) ∧
          ∃ z : ℤ, |6 * (k'' : ℝ) * C3Fn m a h q p ((Rmin + i * L : ℕ) : ℝ) - (z : ℝ)| ≤ η3)).card : ℝ) * (L : ℝ) ≤
        24 * 54 ^ (5 : ℕ) * η3 * (Rmax : ℝ) ^ (3 : ℕ) / ((Q : ℝ) * (q : ℝ) * (h : ℝ) * (a : ℝ) ^ (2 : ℕ)) +
        3 * η3 * (Rmax : ℝ) * (m : ℝ) ^ ((5 : ℝ) / 10000) / ((q : ℝ) ^ (3 : ℕ) * (h : ℝ)) +
        (m : ℝ) ^ ((44 : ℝ) / 1000) := by
      rw [hempty, Finset.card_empty, Nat.cast_zero, zero_mul]
      positivity
    refine le_trans (le_of_eq ?_) hgoal_inst
    apply congrArg (fun s : Finset ℕ => (s.card : ℝ) * (L : ℝ))
    ext i; simp only [Finset.mem_filter]

set_option maxHeartbeats 800000 in
lemma bad3_bound {m a h Rmin Rmax L N_grid : ℕ} {RmaxR : ℝ}
    (hm1 : (1 : ℝ) ≤ (m : ℝ))
    (hm_big : (10 ^ 12 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 1000000))
    (ha_lo_r : (m : ℝ) ^ ((1 : ℝ) / 10 - 12 / 1000000) ≤ (a : ℝ))
    (ha_pos : (0 : ℝ) < (a : ℝ)) (hh_pos : (0 : ℝ) < (h : ℝ)) (hh_ge1 : (1 : ℝ) ≤ (h : ℝ))
    (hh_hi_r : (h : ℝ) ≤ (m : ℝ) ^ ((3 : ℝ) / 20000))
    (hRmin_pos : (0 : ℝ) < (Rmin : ℝ)) (hRmax_pos : (0 : ℝ) < (Rmax : ℝ))
    (hRmin_le_Rmax : Rmin ≤ Rmax)
    (hRmax_le_54 : (Rmax : ℝ) ≤ 54 * (Rmin : ℝ))
    (hRmin_pow : (m : ℝ) ^ ((999 : ℝ) / 10000) ≤ (Rmin : ℝ))
    (hRmax_pow : (Rmax : ℝ) ≤ (m : ℝ) ^ ((1001 : ℝ) / 10000))
    (hRmax_le_2RmaxR : (Rmax : ℝ) ≤ 2 * RmaxR)
    (hRmaxR_lo : (m : ℝ) ^ ((999 : ℝ) / 10000) ≤ RmaxR)
    (hA_lo : (m : ℝ) ^ ((3249 : ℝ) / 10000) ≤ ((m : ℝ) * (a : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 4))
    (hA_hi : ((m : ℝ) * (a : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 4) ≤ (m : ℝ) ^ ((3251 : ℝ) / 10000))
    (ha2_div_Rmin2 : (a : ℝ) ^ (2 : ℕ) / (Rmin : ℝ) ^ (2 : ℕ) ≤ (m : ℝ) ^ ((3 : ℝ) / 10000))
    (hRmax2_div_a2 : (Rmax : ℝ) ^ (2 : ℕ) / (a : ℝ) ^ (2 : ℕ) ≤ (m : ℝ) ^ ((3 : ℝ) / 10000))
    (hL_b : (m : ℝ) ^ ((23 : ℝ) / 1000) / 2 ≤ (L : ℝ) ∧ (L : ℝ) ≤ (m : ℝ) ^ ((23 : ℝ) / 1000) ∧ 1 ≤ L)
    (hQ_b : (m : ℝ) ^ ((15 : ℝ) / 1000) / 2 ≤ (⌊(m : ℝ) ^ ((15 : ℝ) / 1000)⌋₊ : ℝ) ∧
      (⌊(m : ℝ) ^ ((15 : ℝ) / 1000)⌋₊ : ℝ) ≤ (m : ℝ) ^ ((15 : ℝ) / 1000) ∧ 1 ≤ ⌊(m : ℝ) ^ ((15 : ℝ) / 1000)⌋₊)
    (hQ0_b : (m : ℝ) ^ ((12 : ℝ) / 1000) / 2 ≤ (⌊(m : ℝ) ^ ((12 : ℝ) / 1000)⌋₊ : ℝ) ∧
      (⌊(m : ℝ) ^ ((12 : ℝ) / 1000)⌋₊ : ℝ) ≤ (m : ℝ) ^ ((12 : ℝ) / 1000) ∧ 1 ≤ ⌊(m : ℝ) ^ ((12 : ℝ) / 1000)⌋₊)
    (hH3_b : (m : ℝ) ^ ((2 : ℝ) / 1000) / 2 ≤ (⌊(m : ℝ) ^ ((2 : ℝ) / 1000)⌋₊ : ℝ) ∧
      (⌊(m : ℝ) ^ ((2 : ℝ) / 1000)⌋₊ : ℝ) ≤ (m : ℝ) ^ ((2 : ℝ) / 1000) ∧ 1 ≤ ⌊(m : ℝ) ^ ((2 : ℝ) / 1000)⌋₊)
    (hr_grid_in : ∀ i ∈ Finset.range N_grid, (Rmin : ℝ) ≤ ((Rmin + i * L : ℕ) : ℝ) ∧ ((Rmin + i * L : ℕ) : ℝ) ≤ (Rmax : ℝ)) :
    letI := Classical.decPred (fun i : ℕ => isBad3 m a h Rmin Rmax (Rmin + i * L))
    (((Finset.range N_grid).filter (fun (i : ℕ) => isBad3 m a h Rmin Rmax (Rmin + i * L))).card : ℝ) * (L : ℝ) ≤
      (1 : ℝ) / 10 * RmaxR * (m : ℝ) ^ (-((1 : ℝ) / 5000)) := by
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hRmaxR_pos : 0 < RmaxR := lt_of_lt_of_le (by positivity) hRmaxR_lo
  set Q := ⌊(m : ℝ) ^ ((15 : ℝ) / 1000)⌋₊
  set Q0 := ⌊(m : ℝ) ^ ((12 : ℝ) / 1000)⌋₊
  set H3 := ⌊(m : ℝ) ^ ((2 : ℝ) / 1000)⌋₊
  set η3 : ℝ := (m : ℝ) ^ (-(55 : ℝ) / 10000)
  set A : ℝ := ((m : ℝ) * (a : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 4)
  let P_range : ℕ → Finset ℤ := fun q =>
    Finset.Icc ⌊(q : ℝ) * alpha1Fn a h (Rmin : ℝ) - 1 / (Q : ℝ)⌋
      ⌈(q : ℝ) * alpha1Fn a h (Rmax : ℝ) + 1 / (Q : ℝ)⌉
  set Bad3 : Finset ℕ := (Finset.range N_grid).filter (fun (i : ℕ) => isBad3 m a h Rmin Rmax (Rmin + i * L))
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_b.2.2
  have hα1_eq : ∀ r : ℝ, 0 < r → alpha1Fn a h r = -((h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (6 * r ^ (2 : ℕ))) := by
    intro r hr; dsimp only [alpha1Fn]
    rw [show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr.le, Real.rpow_natCast]; ring
  have hα1_mono : ∀ x y, (Rmin : ℝ) ≤ y → y ≤ x → x ≤ (Rmax : ℝ) →
      ((h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (3 * (Rmax : ℝ) ^ (3 : ℕ))) * (x - y) ≤ alpha1Fn a h x - alpha1Fn a h y := by
    refine rpow_sub_rpow_ge hRmin_pos fun x hx => ?_
    have hx_pos : 0 < x := lt_of_lt_of_le hRmin_pos hx.1
    have hrew : -((h : ℝ) * (a : ℝ) ^ (2 : ℕ) / 6) * (-(2 : ℝ) * x ^ (-(2 : ℝ) - 1)) =
        (h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (3 * x ^ (3 : ℕ)) := by
      rw [show -(2 : ℝ) - 1 = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx_pos.le, Real.rpow_natCast]; ring
    rw [hrew]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    have hx3 : x ^ (3 : ℕ) ≤ (Rmax : ℝ) ^ (3 : ℕ) := pow_le_pow_left₀ hx_pos.le hx.2 3
    linarith
  have hA_Rmax3_div : A * (Rmax : ℝ) ^ (3 : ℕ) / ((a : ℝ) ^ (2 : ℕ) * (Rmin : ℝ) ^ ((17 : ℝ) / 4)) ≤
      (m : ℝ) ^ ((1 : ℝ) / 1000) := by
    have hr3 : (Rmax : ℝ) ^ (3 : ℕ) ≤ (m : ℝ) ^ ((3003 : ℝ) / 10000) := by
      have h1 := pow_le_pow_left₀ hRmax_pos.le hRmax_pow 3
      rw [← Real.rpow_natCast ((m : ℝ) ^ _) 3, ← Real.rpow_mul hm_pos.le] at h1
      exact h1.trans (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num))
    have ha2 : (m : ℝ) ^ ((2 : ℝ) / 10 - 24 / 1000000) ≤ (a : ℝ) ^ (2 : ℕ) := by
      have h1 := pow_le_pow_left₀ (by positivity) ha_lo_r 2
      rw [← Real.rpow_natCast ((m : ℝ) ^ _) 2, ← Real.rpow_mul hm_pos.le] at h1
      exact (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)).trans h1
    have hr17 : (m : ℝ) ^ ((999 : ℝ) / 10000 * (17 / 4)) ≤ (Rmin : ℝ) ^ ((17 : ℝ) / 4) := by
      have h1 := Real.rpow_le_rpow (by positivity) hRmin_pow (by norm_num : (0 : ℝ) ≤ 17 / 4)
      rwa [← Real.rpow_mul hm_pos.le] at h1
    have hnum := mul_le_mul hA_hi hr3 (by positivity) (by positivity)
    have hden := mul_le_mul ha2 hr17 (by positivity) (by positivity)
    rw [← Real.rpow_add hm_pos] at hnum hden
    have hdiv := div_le_div₀ (by positivity) hnum (by positivity) hden
    rw [← Real.rpow_sub hm_pos] at hdiv
    exact hdiv.trans (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num))
  have hsub : Bad3 ⊆ (Finset.Icc (Q0 + 1) Q).biUnion (fun q =>
      (P_range q).biUnion (fun p =>
        (Finset.Icc 1 (H3 * H3)).biUnion (fun k'' =>
          (Finset.range N_grid).filter (fun (i : ℕ) =>
            |(q : ℝ) * alpha1Fn a h ((Rmin + i * L : ℕ) : ℝ) - (p : ℝ)| ≤ 1 / (Q : ℝ) ∧
            ∃ z : ℤ, |6 * (k'' : ℝ) * C3Fn m a h q p ((Rmin + i * L : ℕ) : ℝ) - (z : ℝ)| ≤ η3)))) := by
    intro i hi
    have hi' := Finset.mem_filter.mp hi
    rcases hi'.2 with ⟨q, hq, p, hp, hdir, k'', hk'', z, hz⟩
    exact Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_biUnion.mpr ⟨p, hp,
      Finset.mem_biUnion.mpr ⟨k'', hk'', Finset.mem_filter.mpr ⟨hi'.1, hdir, z, hz⟩⟩⟩⟩
  have hcard_le : (Bad3.card : ℝ) * (L : ℝ) ≤
      ∑ q ∈ Finset.Icc (Q0 + 1) Q, ∑ p ∈ P_range q, ∑ k'' ∈ Finset.Icc 1 (H3 * H3),
        (((Finset.range N_grid).filter (fun (i : ℕ) =>
          |(q : ℝ) * alpha1Fn a h ((Rmin + i * L : ℕ) : ℝ) - (p : ℝ)| ≤ 1 / (Q : ℝ) ∧
          ∃ z : ℤ, |6 * (k'' : ℝ) * C3Fn m a h q p ((Rmin + i * L : ℕ) : ℝ) - (z : ℝ)| ≤ η3)).card : ℝ) * (L : ℝ) := by
    simp_rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg L)
    have h1 : Bad3.card ≤ ∑ q ∈ Finset.Icc (Q0 + 1) Q,
        ((P_range q).biUnion (fun p =>
          (Finset.Icc 1 (H3 * H3)).biUnion (fun k'' =>
            (Finset.range N_grid).filter (fun (i : ℕ) =>
              |(q : ℝ) * alpha1Fn a h ((Rmin + i * L : ℕ) : ℝ) - (p : ℝ)| ≤ 1 / (Q : ℝ) ∧
              ∃ z : ℤ, |6 * (k'' : ℝ) * C3Fn m a h q p ((Rmin + i * L : ℕ) : ℝ) - (z : ℝ)| ≤ η3)))).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h2 : ∀ q ∈ Finset.Icc (Q0 + 1) Q,
        ((P_range q).biUnion (fun p =>
          (Finset.Icc 1 (H3 * H3)).biUnion (fun k'' =>
            (Finset.range N_grid).filter (fun (i : ℕ) =>
              |(q : ℝ) * alpha1Fn a h ((Rmin + i * L : ℕ) : ℝ) - (p : ℝ)| ≤ 1 / (Q : ℝ) ∧
              ∃ z : ℤ, |6 * (k'' : ℝ) * C3Fn m a h q p ((Rmin + i * L : ℕ) : ℝ) - (z : ℝ)| ≤ η3)))).card ≤
        ∑ p ∈ P_range q, ∑ k'' ∈ Finset.Icc 1 (H3 * H3),
          ((Finset.range N_grid).filter (fun (i : ℕ) =>
            |(q : ℝ) * alpha1Fn a h ((Rmin + i * L : ℕ) : ℝ) - (p : ℝ)| ≤ 1 / (Q : ℝ) ∧
            ∃ z : ℤ, |6 * (k'' : ℝ) * C3Fn m a h q p ((Rmin + i * L : ℕ) : ℝ) - (z : ℝ)| ≤ η3)).card := fun q _ =>
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le)
    exact_mod_cast h1.trans (Finset.sum_le_sum h2)
  have hPcard : ∀ q ∈ Finset.Icc (Q0 + 1) Q,
      ((P_range q).card : ℝ) ≤ (q : ℝ) * (h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (5 * (Rmin : ℝ) ^ (2 : ℕ)) := by
    intro q hq
    have hqI := Finset.mem_Icc.mp hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hq_ge : (m : ℝ) ^ ((12 : ℝ) / 1000) / 2 ≤ (q : ℝ) :=
      hQ0_b.1.trans (by exact_mod_cast (by omega : Q0 ≤ q))
    dsimp only [P_range]; rw [Int.card_Icc]
    set lo_z := ⌊(q : ℝ) * alpha1Fn a h (Rmin : ℝ) - 1 / (Q : ℝ)⌋
    set hi_z := ⌈(q : ℝ) * alpha1Fn a h (Rmax : ℝ) + 1 / (Q : ℝ)⌉
    have hdiff_r : ((hi_z + 1 - lo_z).toNat : ℝ) ≤
        (q : ℝ) * (h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (6 * (Rmin : ℝ) ^ (2 : ℕ)) + 5 := by
      by_cases hle : lo_z ≤ hi_z
      · have hnn : 0 ≤ hi_z + 1 - lo_z := by omega
        have hcast : (((hi_z + 1 - lo_z).toNat : ℕ) : ℝ) = (hi_z : ℝ) + 1 - (lo_z : ℝ) := by
          have h1 : (((hi_z + 1 - lo_z).toNat : ℕ) : ℤ) = hi_z + 1 - lo_z := Int.toNat_of_nonneg hnn
          have h2 : ((((hi_z + 1 - lo_z).toNat : ℕ) : ℤ) : ℝ) = ((hi_z + 1 - lo_z : ℤ) : ℝ) := by exact_mod_cast h1
          push_cast at h2 ⊢; exact h2
        rw [hcast]
        have h1 : (hi_z : ℝ) < (q : ℝ) * alpha1Fn a h (Rmax : ℝ) + 1 / (Q : ℝ) + 1 := Int.ceil_lt_add_one _
        have h2 : (q : ℝ) * alpha1Fn a h (Rmin : ℝ) - 1 / (Q : ℝ) - 1 < (lo_z : ℝ) := by
          linarith [Int.lt_floor_add_one ((q : ℝ) * alpha1Fn a h (Rmin : ℝ) - 1 / (Q : ℝ))]
        have h3 : (q : ℝ) * alpha1Fn a h (Rmax : ℝ) - (q : ℝ) * alpha1Fn a h (Rmin : ℝ) ≤
            (q : ℝ) * (h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (6 * (Rmin : ℝ) ^ (2 : ℕ)) := by
          rw [hα1_eq (Rmax : ℝ) hRmax_pos, hα1_eq (Rmin : ℝ) hRmin_pos]
          have hpos_t : 0 ≤ (q : ℝ) * ((h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (6 * (Rmax : ℝ) ^ (2 : ℕ))) := by positivity
          have hrew : (q : ℝ) * -((h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (6 * (Rmax : ℝ) ^ (2 : ℕ))) -
              (q : ℝ) * -((h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (6 * (Rmin : ℝ) ^ (2 : ℕ))) =
              (q : ℝ) * (h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (6 * (Rmin : ℝ) ^ (2 : ℕ)) -
              (q : ℝ) * ((h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (6 * (Rmax : ℝ) ^ (2 : ℕ))) := by ring
          linarith
        have hQ1 : 1 / (Q : ℝ) ≤ 1 := (div_le_one hQ_pos).mpr (by exact_mod_cast hQ_b.2.2)
        linarith
      · have h0 : (hi_z + 1 - lo_z).toNat = 0 := by omega
        rw [h0, Nat.cast_zero]; positivity
    -- Show 5 <= (q * h * a^2) / (30 * Rmin^2)
    have h5_le : 5 ≤ (q : ℝ) * (h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (30 * (Rmin : ℝ) ^ (2 : ℕ)) := by
      have hdiv_ge : (m : ℝ) ^ (-(3 : ℝ) / 10000) ≤ (a : ℝ) ^ (2 : ℕ) / (Rmin : ℝ) ^ (2 : ℕ) := by
        have ha2 : (m : ℝ) ^ ((2 : ℝ) / 10 - 24 / 1000000) ≤ (a : ℝ) ^ (2 : ℕ) := by
          have h1 := pow_le_pow_left₀ (by positivity) ha_lo_r 2
          rw [← Real.rpow_natCast ((m : ℝ) ^ _) 2, ← Real.rpow_mul hm_pos.le] at h1
          exact (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)).trans h1
        have hr2 : (Rmin : ℝ) ^ (2 : ℕ) ≤ (m : ℝ) ^ ((2002 : ℝ) / 10000) := by
          have h1 := pow_le_pow_left₀ hRmin_pos.le ((by exact_mod_cast hRmin_le_Rmax : (Rmin : ℝ) ≤ (Rmax : ℝ)).trans hRmax_pow) 2
          rw [← Real.rpow_natCast ((m : ℝ) ^ _) 2, ← Real.rpow_mul hm_pos.le] at h1
          exact h1.trans (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num))
        have h1 := div_le_div₀ (by positivity) ha2 (by positivity) hr2
        rw [← Real.rpow_sub hm_pos] at h1
        exact (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)).trans h1
      have h1 : (m : ℝ) ^ ((12 : ℝ) / 1000) / 2 * (m : ℝ) ^ (-(3 : ℝ) / 10000) ≤
          (q : ℝ) * (h : ℝ) * ((a : ℝ) ^ (2 : ℕ) / (Rmin : ℝ) ^ (2 : ℕ)) := by
        have hqh : (m : ℝ) ^ ((12 : ℝ) / 1000) / 2 ≤ (q : ℝ) * (h : ℝ) := by nlinarith
        exact mul_le_mul hqh hdiv_ge (by positivity) (by positivity)
      have h2 : (300 : ℝ) ≤ (m : ℝ) ^ ((12 : ℝ) / 1000) * (m : ℝ) ^ (-(3 : ℝ) / 10000) := by
        rw [← Real.rpow_add hm_pos]
        exact (by norm_num : (300 : ℝ) ≤ 10 ^ 12).trans (rpow_ge_10e12 hm1 hm_big (by norm_num))
      have hrew : (q : ℝ) * (h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (30 * (Rmin : ℝ) ^ (2 : ℕ)) =
          (1 / 30) * ((q : ℝ) * (h : ℝ) * ((a : ℝ) ^ (2 : ℕ) / (Rmin : ℝ) ^ (2 : ℕ))) := by ring
      rw [hrew]; linarith
    have hadd : (q : ℝ) * (h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (6 * (Rmin : ℝ) ^ (2 : ℕ)) +
        (q : ℝ) * (h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (30 * (Rmin : ℝ) ^ (2 : ℕ)) =
        (q : ℝ) * (h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (5 * (Rmin : ℝ) ^ (2 : ℕ)) := by ring
    linarith
  have hq_sum_le : ∀ q ∈ Finset.Icc (Q0 + 1) Q,
      ∑ p ∈ P_range q, ∑ k'' ∈ Finset.Icc 1 (H3 * H3),
        (((Finset.range N_grid).filter (fun (i : ℕ) =>
          |(q : ℝ) * alpha1Fn a h ((Rmin + i * L : ℕ) : ℝ) - (p : ℝ)| ≤ 1 / (Q : ℝ) ∧
          ∃ z : ℤ, |6 * (k'' : ℝ) * C3Fn m a h q p ((Rmin + i * L : ℕ) : ℝ) - (z : ℝ)| ≤ η3)).card : ℝ) * (L : ℝ) ≤
        3 * RmaxR * (m : ℝ) ^ (-(164 : ℝ) / 10000) := by
    intro q hq
    have hqI := Finset.mem_Icc.mp hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hq_ge : (m : ℝ) ^ ((12 : ℝ) / 1000) / 2 ≤ (q : ℝ) :=
      hQ0_b.1.trans (by exact_mod_cast (by omega : Q0 ≤ q))
    have hq_le : (q : ℝ) ≤ (m : ℝ) ^ ((15 : ℝ) / 1000) := (by exact_mod_cast hqI.2 : (q : ℝ) ≤ (Q : ℝ)).trans hQ_b.2.1
    set Tq : ℝ := 24 * 54 ^ (5 : ℕ) * η3 * (Rmax : ℝ) ^ (3 : ℕ) / ((Q : ℝ) * (q : ℝ) * (h : ℝ) * (a : ℝ) ^ (2 : ℕ)) +
      3 * η3 * (Rmax : ℝ) * (m : ℝ) ^ ((5 : ℝ) / 10000) / ((q : ℝ) ^ (3 : ℕ) * (h : ℝ)) +
      (m : ℝ) ^ ((44 : ℝ) / 1000)
    have hsum1 : ∑ p ∈ P_range q, ∑ k'' ∈ Finset.Icc 1 (H3 * H3),
          (((Finset.range N_grid).filter (fun (i : ℕ) =>
            |(q : ℝ) * alpha1Fn a h ((Rmin + i * L : ℕ) : ℝ) - (p : ℝ)| ≤ 1 / (Q : ℝ) ∧
            ∃ z : ℤ, |6 * (k'' : ℝ) * C3Fn m a h q p ((Rmin + i * L : ℕ) : ℝ) - (z : ℝ)| ≤ η3)).card : ℝ) * (L : ℝ) ≤
        ((P_range q).card : ℝ) * (((H3 * H3 : ℕ) : ℝ) * Tq) := by
      calc _ ≤ ∑ _p ∈ P_range q, ∑ _k'' ∈ Finset.Icc 1 (H3 * H3), Tq :=
            Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun k'' hk'' => by
              have hb := bad3_qpk_bound hm1 hm_big ha_pos hh_pos hh_ge1 hRmin_pos hRmax_pos hRmax_le_54 hRmax_pow hA_lo hRmax2_div_a2 hA_Rmax3_div hL_b hQ_b hQ0_b hH3_b hr_grid_in hα1_eq hα1_mono hq p hk''
              have heq_card : ((Finset.range N_grid).filter (fun (i : ℕ) =>
                  |(q : ℝ) * alpha1Fn a h ((Rmin + i * L : ℕ) : ℝ) - (p : ℝ)| ≤ 1 / (Q : ℝ) ∧
                  ∃ z : ℤ, |6 * (k'' : ℝ) * C3Fn m a h q p ((Rmin + i * L : ℕ) : ℝ) - (z : ℝ)| ≤ η3)).card =
                (@Finset.filter ℕ (fun (i : ℕ) =>
                  |(q : ℝ) * alpha1Fn a h ((Rmin + i * L : ℕ) : ℝ) - (p : ℝ)| ≤ 1 / (⌊(m : ℝ) ^ ((15 : ℝ) / 1000)⌋₊ : ℝ) ∧
                  ∃ z : ℤ, |6 * (k'' : ℝ) * C3Fn m a h q p ((Rmin + i * L : ℕ) : ℝ) - (z : ℝ)| ≤ (m : ℝ) ^ (-(55 : ℝ) / 10000))
                  (Classical.decPred _) (Finset.range N_grid)).card := by
                congr 1; ext i; simp only [Finset.mem_filter, Q, η3]
              rw [heq_card]; exact hb
        _ = ((P_range q).card : ℝ) * (((Finset.Icc 1 (H3 * H3)).card : ℝ) * Tq) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
        _ = ((P_range q).card : ℝ) * (((H3 * H3 : ℕ) : ℝ) * Tq) := by rw [Nat.card_Icc]; simp
    have hH3sq : ((H3 * H3 : ℕ) : ℝ) ≤ (m : ℝ) ^ ((4 : ℝ) / 1000) := by
      push_cast
      have h1 := mul_le_mul hH3_b.2.1 hH3_b.2.1 (Nat.cast_nonneg _) (by positivity)
      rw [← Real.rpow_add hm_pos] at h1
      exact h1.trans (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num))
    have hP_le := hPcard q hq
    have hinvQ : 1 / (Q : ℝ) ≤ 2 * (m : ℝ) ^ (-(15 : ℝ) / 1000) := by
      rw [div_le_iff₀ hQ_pos]
      have h2 : (m : ℝ) ^ (-(15 : ℝ) / 1000) * (m : ℝ) ^ ((15 : ℝ) / 1000) = 1 := by
        rw [← Real.rpow_add hm_pos]; norm_num
      nlinarith [hQ_b.1, show (0 : ℝ) < (m : ℝ) ^ (-(15 : ℝ) / 1000) by positivity]
    -- Bound the 3 parts of P_card * H3^2 * Tq
    have hp1 : ((q : ℝ) * (h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (5 * (Rmin : ℝ) ^ (2 : ℕ))) * (m : ℝ) ^ ((4 : ℝ) / 1000) *
        (24 * 54 ^ (5 : ℕ) * η3 * (Rmax : ℝ) ^ (3 : ℕ) / ((Q : ℝ) * (q : ℝ) * (h : ℝ) * (a : ℝ) ^ (2 : ℕ))) ≤
        RmaxR * (m : ℝ) ^ (-(164 : ℝ) / 10000) := by
      have heq : ((q : ℝ) * (h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (5 * (Rmin : ℝ) ^ (2 : ℕ))) * (m : ℝ) ^ ((4 : ℝ) / 1000) *
          (24 * 54 ^ (5 : ℕ) * η3 * (Rmax : ℝ) ^ (3 : ℕ) / ((Q : ℝ) * (q : ℝ) * (h : ℝ) * (a : ℝ) ^ (2 : ℕ))) =
          (24 / 5) * 54 ^ (5 : ℕ) * ((Rmax : ℝ) / (Rmin : ℝ)) ^ 2 * (Rmax : ℝ) *
            ((m : ℝ) ^ ((4 : ℝ) / 1000) * η3 * (1 / (Q : ℝ))) := by
        field_simp [hq_pos.ne', hh_pos.ne', ha_pos.ne', hRmin_pos.ne', hQ_pos.ne']
      rw [heq]
      have hrat2 : ((Rmax : ℝ) / (Rmin : ℝ)) ^ 2 ≤ 54 ^ 2 :=
        pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hRmin_pos).mpr hRmax_le_54) 2
      have h1 : (24 / 5) * 54 ^ (5 : ℕ) * ((Rmax : ℝ) / (Rmin : ℝ)) ^ 2 * (Rmax : ℝ) *
          ((m : ℝ) ^ ((4 : ℝ) / 1000) * η3 * (1 / (Q : ℝ))) ≤
          (5 * 54 ^ (7 : ℕ)) * (2 * RmaxR) * ((m : ℝ) ^ ((4 : ℝ) / 1000) * η3 * (2 * (m : ℝ) ^ (-(15 : ℝ) / 1000))) := by
        have ha1 : (24 / 5) * 54 ^ (5 : ℕ) * ((Rmax : ℝ) / (Rmin : ℝ)) ^ 2 ≤ 5 * 54 ^ (7 : ℕ) := by
          have : (24 / 5 : ℝ) * 54 ^ (5 : ℕ) * ((Rmax : ℝ) / (Rmin : ℝ)) ^ 2 ≤
              (24 / 5 : ℝ) * 54 ^ (5 : ℕ) * 54 ^ 2 := by nlinarith
          linarith [show (24 / 5 : ℝ) * 54 ^ (5 : ℕ) * 54 ^ 2 ≤ 5 * 54 ^ (7 : ℕ) by norm_num]
        have ha2 := mul_le_mul ha1 hRmax_le_2RmaxR hRmax_pos.le (by positivity)
        have ha3 := mul_le_mul_of_nonneg_left hinvQ (by positivity : 0 ≤ (m : ℝ) ^ ((4 : ℝ) / 1000) * η3)
        exact mul_le_mul ha2 ha3 (by positivity) (by positivity)
      have h2 : (20 * 54 ^ (7 : ℕ) : ℝ) * ((m : ℝ) ^ ((4 : ℝ) / 1000) * η3 * (m : ℝ) ^ (-(15 : ℝ) / 1000)) ≤
          (m : ℝ) ^ (-(164 : ℝ) / 10000) := by
        dsimp only [η3]; rw [← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos]
        have hsq := mul_le_mul hm_big hm_big (by positivity) (by positivity)
        rw [← Real.rpow_add hm_pos] at hsq
        have hc20 : (20 * 54 ^ (7 : ℕ) : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 1000000 + (1 : ℝ) / 1000000) :=
          le_trans (by norm_num) hsq
        calc (20 * 54 ^ (7 : ℕ) : ℝ) * (m : ℝ) ^ ((4 : ℝ) / 1000 + -(55 : ℝ) / 10000 + -(15 : ℝ) / 1000)
            ≤ (m : ℝ) ^ ((1 : ℝ) / 1000000 + (1 : ℝ) / 1000000) *
                (m : ℝ) ^ ((4 : ℝ) / 1000 + -(55 : ℝ) / 10000 + -(15 : ℝ) / 1000) :=
              mul_le_mul_of_nonneg_right hc20 (by positivity)
          _ = (m : ℝ) ^ (((1 : ℝ) / 1000000 + (1 : ℝ) / 1000000) + ((4 : ℝ) / 1000 + -(55 : ℝ) / 10000 + -(15 : ℝ) / 1000)) := by
              rw [← Real.rpow_add hm_pos]
          _ ≤ (m : ℝ) ^ (-(164 : ℝ) / 10000) := Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
      have h3 := mul_le_mul_of_nonneg_left h2 hRmaxR_pos.le
      have h4 : (5 * 54 ^ (7 : ℕ) : ℝ) * (2 * RmaxR) * ((m : ℝ) ^ ((4 : ℝ) / 1000) * η3 * (2 * (m : ℝ) ^ (-(15 : ℝ) / 1000))) =
          RmaxR * ((20 * 54 ^ (7 : ℕ) : ℝ) * ((m : ℝ) ^ ((4 : ℝ) / 1000) * η3 * (m : ℝ) ^ (-(15 : ℝ) / 1000))) := by ring
      linarith
    have hp2 : ((q : ℝ) * (h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (5 * (Rmin : ℝ) ^ (2 : ℕ))) * (m : ℝ) ^ ((4 : ℝ) / 1000) *
        (3 * η3 * (Rmax : ℝ) * (m : ℝ) ^ ((5 : ℝ) / 10000) / ((q : ℝ) ^ (3 : ℕ) * (h : ℝ))) ≤
        RmaxR * (m : ℝ) ^ (-(164 : ℝ) / 10000) := by
      have heq : ((q : ℝ) * (h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (5 * (Rmin : ℝ) ^ (2 : ℕ))) * (m : ℝ) ^ ((4 : ℝ) / 1000) *
          (3 * η3 * (Rmax : ℝ) * (m : ℝ) ^ ((5 : ℝ) / 10000) / ((q : ℝ) ^ (3 : ℕ) * (h : ℝ))) =
          (3 / 5) * (Rmax : ℝ) * ((a : ℝ) ^ (2 : ℕ) / (Rmin : ℝ) ^ (2 : ℕ)) *
            ((m : ℝ) ^ ((4 : ℝ) / 1000) * η3 * (m : ℝ) ^ ((5 : ℝ) / 10000)) / (q : ℝ) ^ (2 : ℕ) := by
        field_simp [hq_pos.ne', hh_pos.ne', hRmin_pos.ne']
      rw [heq]
      have hq2 : (m : ℝ) ^ ((24 : ℝ) / 1000) / 4 ≤ (q : ℝ) ^ (2 : ℕ) := by
        have h1 := pow_le_pow_left₀ (by positivity) hq_ge 2
        have h2 : ((m : ℝ) ^ ((12 : ℝ) / 1000) / 2) ^ (2 : ℕ) = (m : ℝ) ^ ((24 : ℝ) / 1000) / 4 := by
          rw [div_pow, ← Real.rpow_natCast ((m : ℝ) ^ _) 2, ← Real.rpow_mul hm_pos.le]; norm_num
        linarith
      have h1 : (3 / 5) * (Rmax : ℝ) * ((a : ℝ) ^ (2 : ℕ) / (Rmin : ℝ) ^ (2 : ℕ)) *
          ((m : ℝ) ^ ((4 : ℝ) / 1000) * η3 * (m : ℝ) ^ ((5 : ℝ) / 10000)) / (q : ℝ) ^ (2 : ℕ) ≤
          (3 / 5) * (2 * RmaxR) * (m : ℝ) ^ ((3 : ℝ) / 10000) *
            ((m : ℝ) ^ ((4 : ℝ) / 1000) * η3 * (m : ℝ) ^ ((5 : ℝ) / 10000)) / ((m : ℝ) ^ ((24 : ℝ) / 1000) / 4) := by
        refine div_le_div₀ (by positivity) ?_ (by positivity) hq2
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (by linarith) ha2_div_Rmin2 (by positivity) (by positivity)) (by positivity)
      have h2 : 5 * ((m : ℝ) ^ ((3 : ℝ) / 10000) * ((m : ℝ) ^ ((4 : ℝ) / 1000) * η3 * (m : ℝ) ^ ((5 : ℝ) / 10000)) /
          (m : ℝ) ^ ((24 : ℝ) / 1000)) ≤ (m : ℝ) ^ (-(164 : ℝ) / 10000) := by
        dsimp only [η3]
        rw [← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos, ← Real.rpow_sub hm_pos]
        exact rpow_absorb hm1 hm_big (c := 5) (by norm_num) (by norm_num) (by norm_num)
      have hrew : (3 / 5) * (2 * RmaxR) * (m : ℝ) ^ ((3 : ℝ) / 10000) *
          ((m : ℝ) ^ ((4 : ℝ) / 1000) * η3 * (m : ℝ) ^ ((5 : ℝ) / 10000)) / ((m : ℝ) ^ ((24 : ℝ) / 1000) / 4) =
          (24 / 5) * RmaxR * ((m : ℝ) ^ ((3 : ℝ) / 10000) * ((m : ℝ) ^ ((4 : ℝ) / 1000) * η3 * (m : ℝ) ^ ((5 : ℝ) / 10000)) /
            (m : ℝ) ^ ((24 : ℝ) / 1000)) := by ring
      rw [hrew] at h1
      have h3 := mul_le_mul_of_nonneg_left h2 hRmaxR_pos.le
      have hnn_term : 0 ≤ RmaxR * ((m : ℝ) ^ ((3 : ℝ) / 10000) * ((m : ℝ) ^ ((4 : ℝ) / 1000) * η3 * (m : ℝ) ^ ((5 : ℝ) / 10000)) /
          (m : ℝ) ^ ((24 : ℝ) / 1000)) := by positivity
      have h4 : (24 / 5 : ℝ) * RmaxR * ((m : ℝ) ^ ((3 : ℝ) / 10000) * ((m : ℝ) ^ ((4 : ℝ) / 1000) * η3 * (m : ℝ) ^ ((5 : ℝ) / 10000)) /
          (m : ℝ) ^ ((24 : ℝ) / 1000)) ≤
          RmaxR * (5 * ((m : ℝ) ^ ((3 : ℝ) / 10000) * ((m : ℝ) ^ ((4 : ℝ) / 1000) * η3 * (m : ℝ) ^ ((5 : ℝ) / 10000)) /
          (m : ℝ) ^ ((24 : ℝ) / 1000))) := by
        have hrew2 : RmaxR * (5 * ((m : ℝ) ^ ((3 : ℝ) / 10000) * ((m : ℝ) ^ ((4 : ℝ) / 1000) * η3 * (m : ℝ) ^ ((5 : ℝ) / 10000)) /
            (m : ℝ) ^ ((24 : ℝ) / 1000))) =
            5 * (RmaxR * ((m : ℝ) ^ ((3 : ℝ) / 10000) * ((m : ℝ) ^ ((4 : ℝ) / 1000) * η3 * (m : ℝ) ^ ((5 : ℝ) / 10000)) /
            (m : ℝ) ^ ((24 : ℝ) / 1000))) := by ring
        have hrew3 : (24 / 5 : ℝ) * RmaxR * ((m : ℝ) ^ ((3 : ℝ) / 10000) * ((m : ℝ) ^ ((4 : ℝ) / 1000) * η3 * (m : ℝ) ^ ((5 : ℝ) / 10000)) /
            (m : ℝ) ^ ((24 : ℝ) / 1000)) =
            (24 / 5 : ℝ) * (RmaxR * ((m : ℝ) ^ ((3 : ℝ) / 10000) * ((m : ℝ) ^ ((4 : ℝ) / 1000) * η3 * (m : ℝ) ^ ((5 : ℝ) / 10000)) /
            (m : ℝ) ^ ((24 : ℝ) / 1000))) := by ring
        linarith
      linarith
    have hp3 : ((q : ℝ) * (h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (5 * (Rmin : ℝ) ^ (2 : ℕ))) * (m : ℝ) ^ ((4 : ℝ) / 1000) *
        (m : ℝ) ^ ((44 : ℝ) / 1000) ≤ RmaxR * (m : ℝ) ^ (-(164 : ℝ) / 10000) := by
      have hrew : ((q : ℝ) * (h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (5 * (Rmin : ℝ) ^ (2 : ℕ))) * (m : ℝ) ^ ((4 : ℝ) / 1000) *
          (m : ℝ) ^ ((44 : ℝ) / 1000) =
          (1 / 5) * (q : ℝ) * (h : ℝ) * ((a : ℝ) ^ (2 : ℕ) / (Rmin : ℝ) ^ (2 : ℕ)) *
            ((m : ℝ) ^ ((4 : ℝ) / 1000) * (m : ℝ) ^ ((44 : ℝ) / 1000)) := by ring
      rw [hrew]
      have h1 : (q : ℝ) * (h : ℝ) * ((a : ℝ) ^ (2 : ℕ) / (Rmin : ℝ) ^ (2 : ℕ)) *
          ((m : ℝ) ^ ((4 : ℝ) / 1000) * (m : ℝ) ^ ((44 : ℝ) / 1000)) ≤
          (m : ℝ) ^ ((15 : ℝ) / 1000) * (m : ℝ) ^ ((3 : ℝ) / 20000) * (m : ℝ) ^ ((3 : ℝ) / 10000) *
            ((m : ℝ) ^ ((4 : ℝ) / 1000) * (m : ℝ) ^ ((44 : ℝ) / 1000)) := by
        have ha1 := mul_le_mul hq_le hh_hi_r hh_pos.le (by positivity)
        have ha2 := mul_le_mul ha1 ha2_div_Rmin2 (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right ha2 (by positivity)
      rw [← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos] at h1
      have h2 : (m : ℝ) ^ ((15 : ℝ) / 1000 + 3 / 20000 + 3 / 10000 + (4 / 1000 + 44 / 1000)) ≤
          (m : ℝ) ^ ((999 : ℝ) / 10000) * (m : ℝ) ^ (-(164 : ℝ) / 10000) := by
        rw [← Real.rpow_add hm_pos]; exact Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
      have h3 := mul_le_mul_of_nonneg_right hRmaxR_lo (by positivity : 0 ≤ (m : ℝ) ^ (-(164 : ℝ) / 10000))
      rw [← Real.rpow_add hm_pos]
      have hnn_p3 : 0 ≤ (q : ℝ) * (h : ℝ) * ((a : ℝ) ^ (2 : ℕ) / (Rmin : ℝ) ^ (2 : ℕ)) *
          (m : ℝ) ^ ((4 : ℝ) / 1000 + (44 : ℝ) / 1000) := by positivity
      have hassoc : (1 / 5 : ℝ) * (q : ℝ) * (h : ℝ) * ((a : ℝ) ^ (2 : ℕ) / (Rmin : ℝ) ^ (2 : ℕ)) *
          (m : ℝ) ^ ((4 : ℝ) / 1000 + (44 : ℝ) / 1000) =
          (1 / 5 : ℝ) * ((q : ℝ) * (h : ℝ) * ((a : ℝ) ^ (2 : ℕ) / (Rmin : ℝ) ^ (2 : ℕ)) *
          (m : ℝ) ^ ((4 : ℝ) / 1000 + (44 : ℝ) / 1000)) := by ring
      linarith
    have hcomb : ((P_range q).card : ℝ) * (((H3 * H3 : ℕ) : ℝ) * Tq) ≤
        ((q : ℝ) * (h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (5 * (Rmin : ℝ) ^ (2 : ℕ))) * (m : ℝ) ^ ((4 : ℝ) / 1000) * Tq := by
      have h1 := mul_le_mul hP_le (mul_le_mul_of_nonneg_right hH3sq (by positivity : 0 ≤ Tq))
        (by positivity) (by positivity)
      linarith
    have hexp : ((q : ℝ) * (h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (5 * (Rmin : ℝ) ^ (2 : ℕ))) * (m : ℝ) ^ ((4 : ℝ) / 1000) * Tq =
        ((q : ℝ) * (h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (5 * (Rmin : ℝ) ^ (2 : ℕ))) * (m : ℝ) ^ ((4 : ℝ) / 1000) *
          (24 * 54 ^ (5 : ℕ) * η3 * (Rmax : ℝ) ^ (3 : ℕ) / ((Q : ℝ) * (q : ℝ) * (h : ℝ) * (a : ℝ) ^ (2 : ℕ))) +
        ((q : ℝ) * (h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (5 * (Rmin : ℝ) ^ (2 : ℕ))) * (m : ℝ) ^ ((4 : ℝ) / 1000) *
          (3 * η3 * (Rmax : ℝ) * (m : ℝ) ^ ((5 : ℝ) / 10000) / ((q : ℝ) ^ (3 : ℕ) * (h : ℝ))) +
        ((q : ℝ) * (h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (5 * (Rmin : ℝ) ^ (2 : ℕ))) * (m : ℝ) ^ ((4 : ℝ) / 1000) *
          (m : ℝ) ^ ((44 : ℝ) / 1000) := by dsimp only [Tq]; ring
    linarith
  have hsum_all : (Bad3.card : ℝ) * (L : ℝ) ≤ (Q : ℝ) * (3 * RmaxR * (m : ℝ) ^ (-(164 : ℝ) / 10000)) := by
    calc (Bad3.card : ℝ) * (L : ℝ)
        ≤ ∑ _q ∈ Finset.Icc (Q0 + 1) Q, (3 * RmaxR * (m : ℝ) ^ (-(164 : ℝ) / 10000)) :=
          hcard_le.trans (Finset.sum_le_sum hq_sum_le)
      _ = ((Finset.Icc (Q0 + 1) Q).card : ℝ) * (3 * RmaxR * (m : ℝ) ^ (-(164 : ℝ) / 10000)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Q : ℝ) * (3 * RmaxR * (m : ℝ) ^ (-(164 : ℝ) / 10000)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [Nat.card_Icc]; exact_mod_cast (by omega : Q + 1 - (Q0 + 1) ≤ Q)
  have hfin : (Q : ℝ) * (3 * RmaxR * (m : ℝ) ^ (-(164 : ℝ) / 10000)) ≤
      (1 : ℝ) / 10 * RmaxR * (m : ℝ) ^ (-((1 : ℝ) / 5000)) := by
    have h1 := mul_le_mul_of_nonneg_right hQ_b.2.1 (by positivity : 0 ≤ 3 * RmaxR * (m : ℝ) ^ (-(164 : ℝ) / 10000))
    have h2 : 30 * ((m : ℝ) ^ ((15 : ℝ) / 1000) * (m : ℝ) ^ (-(164 : ℝ) / 10000)) ≤ (m : ℝ) ^ (-((1 : ℝ) / 5000)) := by
      rw [← Real.rpow_add hm_pos]
      exact rpow_absorb hm1 hm_big (c := 30) (by norm_num) (by norm_num) (by norm_num)
    nlinarith [show 0 ≤ RmaxR by positivity]
  linarith


set_option maxHeartbeats 800000 in
theorem main_H3 : OMA.R_mo_299508_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H3 := by
  classical
  have hev_big : ∀ᶠ m : ℕ in atTop, (10 ^ 12 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 1000000) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 1000000)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (10 ^ 12 : ℝ))
  filter_upwards [eventually_ge_atTop (100 : ℕ), hev_big] with m hm100 hm_big
  intro D hD_lo hD_hi a ha_lo ha_hi h hh_lo hh_hi
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hD_pos : 0 < D := lt_of_lt_of_le (Real.rpow_pos_of_pos hm_pos _) hD_lo
  have ha_lo_r : (m : ℝ) ^ ((1 : ℝ) / 10 - 12 / 1000000) ≤ (a : ℝ) := by
    have hfl := Nat.lt_floor_add_one (D / ((m : ℝ) ^ ((1 : ℝ) / 5) * (m : ℝ) ^ ((1 : ℝ) / 100000)))
    have ha' : ((⌊D / ((m : ℝ) ^ ((1 : ℝ) / 5) * (m : ℝ) ^ ((1 : ℝ) / 100000))⌋₊ + 1 : ℕ) : ℝ) ≤ (a : ℝ) := by
      exact_mod_cast ha_lo
    push_cast at ha'
    have h2 : (m : ℝ) ^ ((1 : ℝ) / 10 - 12 / 1000000) ≤
        D / ((m : ℝ) ^ ((1 : ℝ) / 5) * (m : ℝ) ^ ((1 : ℝ) / 100000)) := by
      rw [le_div_iff₀ (by positivity)]
      have hmul : (m : ℝ) ^ ((1 : ℝ) / 10 - 12 / 1000000) * ((m : ℝ) ^ ((1 : ℝ) / 5) * (m : ℝ) ^ ((1 : ℝ) / 100000)) =
          (m : ℝ) ^ ((3 : ℝ) / 10 - 2 / 1000000) := by
        rw [← mul_assoc, ← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos]; congr 1; norm_num
      linarith
    linarith
  have ha_hi_r : (a : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 10 + 12 / 1000000) := by
    have h1 : (a : ℝ) ≤ D / (m : ℝ) ^ ((1 : ℝ) / 5) * (m : ℝ) ^ ((1 : ℝ) / 100000) :=
      (by exact_mod_cast ha_hi : (a : ℝ) ≤ (⌊D / (m : ℝ) ^ ((1 : ℝ) / 5) * (m : ℝ) ^ ((1 : ℝ) / 100000)⌋₊ : ℝ)).trans
        (Nat.floor_le (by positivity))
    have hd := div_le_div_of_nonneg_right hD_hi (by positivity : 0 ≤ (m : ℝ) ^ ((1 : ℝ) / 5))
    have hmul := mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ (m : ℝ) ^ ((1 : ℝ) / 100000))
    have hrhs : (m : ℝ) ^ ((3 : ℝ) / 10 + 2 / 1000000) / (m : ℝ) ^ ((1 : ℝ) / 5) * (m : ℝ) ^ ((1 : ℝ) / 100000) =
        (m : ℝ) ^ ((1 : ℝ) / 10 + 12 / 1000000) := by
      rw [← Real.rpow_sub hm_pos, ← Real.rpow_add hm_pos]; congr 1; norm_num
    linarith
  have ha_pos : (0 : ℝ) < (a : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hm_pos _) ha_lo_r
  have hh_hi_r : (h : ℝ) ≤ (m : ℝ) ^ ((3 : ℝ) / 20000) :=
    (by exact_mod_cast hh_hi : (h : ℝ) ≤ (⌊(m : ℝ) ^ ((3 : ℝ) / 20000)⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh_lo
  have hh_ge1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh_lo
  set R0_val : ℝ := (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / D ^ (4 : ℕ)
  set RmaxR : ℝ := 2 * (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / D ^ (4 : ℕ)
  have hRmaxR_eq : RmaxR = 2 * R0_val := by dsimp only [RmaxR, R0_val]; ring
  set Rmin : ℕ := ⌊(m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (17 * D ^ (4 : ℕ))⌋₊
  set Rmax : ℕ := ⌈2 * (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / D ^ (4 : ℕ)⌉₊
  set L : ℕ := ⌊(m : ℝ) ^ ((23 : ℝ) / 1000)⌋₊
  set N_grid : ℕ := (Rmax + 1 - Rmin) / L
  have hR0_lo : (m : ℝ) ^ ((1 : ℝ) / 10 - 44 / 1000000) ≤ R0_val := by
    dsimp only [R0_val]
    have ha3 : (m : ℝ) ^ ((3 : ℝ) / 10 - 36 / 1000000) ≤ (a : ℝ) ^ (3 : ℕ) := by
      have h0 := pow_le_pow_left₀ (by positivity) ha_lo_r 3
      rw [← Real.rpow_natCast ((m : ℝ) ^ _) 3, ← Real.rpow_mul hm_pos.le] at h0
      exact (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)).trans h0
    have hD4 : D ^ (4 : ℕ) ≤ (m : ℝ) ^ ((12 : ℝ) / 10 + 8 / 1000000) := by
      have h0 := pow_le_pow_left₀ hD_pos.le hD_hi 4
      rw [← Real.rpow_natCast ((m : ℝ) ^ _) 4, ← Real.rpow_mul hm_pos.le] at h0
      exact h0.trans (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num))
    have hnum : (m : ℝ) ^ ((13 : ℝ) / 10 - 36 / 1000000) ≤ (m : ℝ) * (a : ℝ) ^ (3 : ℕ) := by
      have h0 := mul_le_mul_of_nonneg_left ha3 hm_pos.le
      have h2' : (m : ℝ) * (m : ℝ) ^ ((3 : ℝ) / 10 - 36 / 1000000) = (m : ℝ) ^ ((13 : ℝ) / 10 - 36 / 1000000) := by
        rw [show (13 : ℝ) / 10 - 36 / 1000000 = 1 + ((3 : ℝ) / 10 - 36 / 1000000) by norm_num, Real.rpow_add hm_pos, Real.rpow_one]
      linarith
    have hdiv := div_le_div₀ (by positivity) hnum (by positivity) hD4
    rw [← Real.rpow_sub hm_pos] at hdiv
    exact (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)).trans hdiv
  have hR0_hi : R0_val ≤ (m : ℝ) ^ ((1 : ℝ) / 10 + 44 / 1000000) := by
    dsimp only [R0_val]
    have ha3 : (a : ℝ) ^ (3 : ℕ) ≤ (m : ℝ) ^ ((3 : ℝ) / 10 + 36 / 1000000) := by
      have h0 := pow_le_pow_left₀ ha_pos.le ha_hi_r 3
      rw [← Real.rpow_natCast ((m : ℝ) ^ _) 3, ← Real.rpow_mul hm_pos.le] at h0
      exact h0.trans (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num))
    have hD4 : (m : ℝ) ^ ((12 : ℝ) / 10 - 8 / 1000000) ≤ D ^ (4 : ℕ) := by
      have h0 := pow_le_pow_left₀ (by positivity) hD_lo 4
      rw [← Real.rpow_natCast ((m : ℝ) ^ _) 4, ← Real.rpow_mul hm_pos.le] at h0
      exact (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)).trans h0
    have hnum : (m : ℝ) * (a : ℝ) ^ (3 : ℕ) ≤ (m : ℝ) ^ ((13 : ℝ) / 10 + 36 / 1000000) := by
      have h0 := mul_le_mul_of_nonneg_left ha3 hm_pos.le
      have h2' : (m : ℝ) * (m : ℝ) ^ ((3 : ℝ) / 10 + 36 / 1000000) = (m : ℝ) ^ ((13 : ℝ) / 10 + 36 / 1000000) := by
        conv_rhs => rw [show (13 : ℝ) / 10 + 36 / 1000000 = 1 + ((3 : ℝ) / 10 + 36 / 1000000) by norm_num, Real.rpow_add hm_pos, Real.rpow_one]
      linarith
    have hdiv := div_le_div₀ (by positivity) hnum (by positivity) hD4
    rw [← Real.rpow_sub hm_pos] at hdiv
    exact hdiv.trans (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num))
  have hR0_big : (10 ^ 12 : ℝ) ≤ R0_val := (rpow_ge_10e12 hm1 hm_big (by norm_num)).trans hR0_lo
  have hRmin_lo : R0_val / 18 ≤ (Rmin : ℝ) := by
    have heq : (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (17 * D ^ (4 : ℕ)) = R0_val / 17 := by dsimp only [R0_val]; ring
    have h1 := Nat.lt_floor_add_one (R0_val / 17)
    dsimp only [Rmin]; rw [heq]; linarith
  have hRmin_hi : (Rmin : ℝ) ≤ R0_val / 17 := by
    have heq : (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (17 * D ^ (4 : ℕ)) = R0_val / 17 := by dsimp only [R0_val]; ring
    dsimp only [Rmin]; rw [heq]; exact Nat.floor_le (by positivity)
  have hRmax_lo : 2 * R0_val ≤ (Rmax : ℝ) := by rw [← hRmaxR_eq]; exact Nat.le_ceil RmaxR
  have hRmax_hi : (Rmax : ℝ) ≤ 3 * R0_val := by
    have h0 : (Rmax : ℝ) < RmaxR + 1 := Nat.ceil_lt_add_one (show 0 ≤ RmaxR by positivity)
    rw [hRmaxR_eq] at h0; linarith
  have hRmax_le_54 : (Rmax : ℝ) ≤ 54 * (Rmin : ℝ) := by linarith
  have hRmin_le_Rmax : Rmin ≤ Rmax := by exact_mod_cast (show (Rmin : ℝ) ≤ (Rmax : ℝ) by linarith)
  have hRmin_pos : (0 : ℝ) < (Rmin : ℝ) := by linarith
  have hRmax_pos : (0 : ℝ) < (Rmax : ℝ) := by linarith
  have hRmin_pow : (m : ℝ) ^ ((999 : ℝ) / 10000) ≤ (Rmin : ℝ) := by
    have h1 := rpow_absorb hm1 hm_big (c := 18) (p := (999 : ℝ) / 10000) (q := (1 : ℝ) / 10 - 44 / 1000000)
      (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hRmax_pow : (Rmax : ℝ) ≤ (m : ℝ) ^ ((1001 : ℝ) / 10000) := by
    have h1 := rpow_absorb hm1 hm_big (c := 3) (p := (1 : ℝ) / 10 + 44 / 1000000) (q := (1001 : ℝ) / 10000)
      (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hA_lo : (m : ℝ) ^ ((3249 : ℝ) / 10000) ≤ ((m : ℝ) * (a : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 4) := by
    have ha3 : (m : ℝ) ^ ((3 : ℝ) / 10 - 36 / 1000000) ≤ (a : ℝ) ^ (3 : ℕ) := by
      have h1 := pow_le_pow_left₀ (by positivity) ha_lo_r 3
      rw [← Real.rpow_natCast ((m : ℝ) ^ _) 3, ← Real.rpow_mul hm_pos.le] at h1
      exact (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)).trans h1
    have hma : (m : ℝ) ^ ((13 : ℝ) / 10 - 36 / 1000000) ≤ (m : ℝ) * (a : ℝ) ^ (3 : ℕ) := by
      have h1 := mul_le_mul_of_nonneg_left ha3 hm_pos.le
      have h2 : (m : ℝ) * (m : ℝ) ^ ((3 : ℝ) / 10 - 36 / 1000000) = (m : ℝ) ^ ((13 : ℝ) / 10 - 36 / 1000000) := by
        rw [show (13 : ℝ) / 10 - 36 / 1000000 = 1 + ((3 : ℝ) / 10 - 36 / 1000000) by norm_num, Real.rpow_add hm_pos, Real.rpow_one]
      linarith
    have h1 := Real.rpow_le_rpow (by positivity) hma (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 4)
    rw [← Real.rpow_mul hm_pos.le] at h1
    exact (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)).trans h1
  have hA_hi : ((m : ℝ) * (a : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 4) ≤ (m : ℝ) ^ ((3251 : ℝ) / 10000) := by
    have ha3 : (a : ℝ) ^ (3 : ℕ) ≤ (m : ℝ) ^ ((3 : ℝ) / 10 + 36 / 1000000) := by
      have h1 := pow_le_pow_left₀ ha_pos.le ha_hi_r 3
      rw [← Real.rpow_natCast ((m : ℝ) ^ _) 3, ← Real.rpow_mul hm_pos.le] at h1
      exact h1.trans (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num))
    have hma : (m : ℝ) * (a : ℝ) ^ (3 : ℕ) ≤ (m : ℝ) ^ ((13 : ℝ) / 10 + 36 / 1000000) := by
      have h1 := mul_le_mul_of_nonneg_left ha3 hm_pos.le
      have h2 : (m : ℝ) * (m : ℝ) ^ ((3 : ℝ) / 10 + 36 / 1000000) = (m : ℝ) ^ ((13 : ℝ) / 10 + 36 / 1000000) := by
        conv_rhs => rw [show (13 : ℝ) / 10 + 36 / 1000000 = 1 + ((3 : ℝ) / 10 + 36 / 1000000) by norm_num, Real.rpow_add hm_pos, Real.rpow_one]
      linarith
    have h1 := Real.rpow_le_rpow (by positivity) hma (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 4)
    rw [← Real.rpow_mul hm_pos.le] at h1
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num))
  have hfloor_half : ∀ {x : ℝ}, 2 ≤ x → x / 2 ≤ (⌊x⌋₊ : ℝ) ∧ (⌊x⌋₊ : ℝ) ≤ x ∧ 1 ≤ ⌊x⌋₊ := by
    intro x hx
    have h1 := Nat.lt_floor_add_one x; have h2 := Nat.floor_le (by linarith : 0 ≤ x)
    exact ⟨by linarith, h2, by exact_mod_cast (show (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) by linarith)⟩
  have hL_b := hfloor_half ((by norm_num : (2 : ℝ) ≤ 10 ^ 12).trans (rpow_ge_10e12 hm1 hm_big (by norm_num : (1 : ℝ) / 1000000 ≤ 23 / 1000)))
  have hQ_b := hfloor_half ((by norm_num : (2 : ℝ) ≤ 10 ^ 12).trans (rpow_ge_10e12 hm1 hm_big (by norm_num : (1 : ℝ) / 1000000 ≤ 15 / 1000)))
  have hQ0_b := hfloor_half ((by norm_num : (2 : ℝ) ≤ 10 ^ 12).trans (rpow_ge_10e12 hm1 hm_big (by norm_num : (1 : ℝ) / 1000000 ≤ 12 / 1000)))
  have hH3_b := hfloor_half ((by norm_num : (2 : ℝ) ≤ 10 ^ 12).trans (rpow_ge_10e12 hm1 hm_big (by norm_num : (1 : ℝ) / 1000000 ≤ 2 / 1000)))
  have hr_grid_in : ∀ i ∈ Finset.range N_grid, (Rmin : ℝ) ≤ ((Rmin + i * L : ℕ) : ℝ) ∧ ((Rmin + i * L : ℕ) : ℝ) ≤ (Rmax : ℝ) := by
    intro i hi; have hiN := Finset.mem_range.mp hi
    have hNL : N_grid * L ≤ Rmax + 1 - Rmin := Nat.div_mul_le_self _ _
    have hmul : (i + 1) * L ≤ N_grid * L := Nat.mul_le_mul_right L (by omega)
    have hL1 : 1 ≤ L := hL_b.2.2
    have hmul' : i * L + L ≤ N_grid * L := by simpa [add_mul, one_mul] using hmul
    exact ⟨by exact_mod_cast (by omega : Rmin ≤ Rmin + i * L), by exact_mod_cast (by omega : Rmin + i * L ≤ Rmax)⟩
  have ha2_div_Rmin2 : (a : ℝ) ^ (2 : ℕ) / (Rmin : ℝ) ^ (2 : ℕ) ≤ (m : ℝ) ^ ((3 : ℝ) / 10000) := by
    have ha2 : (a : ℝ) ^ (2 : ℕ) ≤ (m : ℝ) ^ ((2 : ℝ) / 10 + 24 / 1000000) := by
      have h1 := pow_le_pow_left₀ ha_pos.le ha_hi_r 2
      rw [← Real.rpow_natCast ((m : ℝ) ^ _) 2, ← Real.rpow_mul hm_pos.le] at h1
      exact h1.trans (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num))
    have hr2 : (m : ℝ) ^ ((1998 : ℝ) / 10000) ≤ (Rmin : ℝ) ^ (2 : ℕ) := by
      have h1 := pow_le_pow_left₀ (by positivity) hRmin_pow 2
      rw [← Real.rpow_natCast ((m : ℝ) ^ _) 2, ← Real.rpow_mul hm_pos.le] at h1
      exact (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)).trans h1
    have hdiv := div_le_div₀ (by positivity) ha2 (by positivity) hr2
    rw [← Real.rpow_sub hm_pos] at hdiv
    exact hdiv.trans (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num))
  have hRmax2_div_a2 : (Rmax : ℝ) ^ (2 : ℕ) / (a : ℝ) ^ (2 : ℕ) ≤ (m : ℝ) ^ ((3 : ℝ) / 10000) := by
    have hr2 : (Rmax : ℝ) ^ (2 : ℕ) ≤ (m : ℝ) ^ ((2002 : ℝ) / 10000) := by
      have h1 := pow_le_pow_left₀ hRmax_pos.le hRmax_pow 2
      rw [← Real.rpow_natCast ((m : ℝ) ^ _) 2, ← Real.rpow_mul hm_pos.le] at h1
      exact h1.trans (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num))
    have ha2 : (m : ℝ) ^ ((2 : ℝ) / 10 - 24 / 1000000) ≤ (a : ℝ) ^ (2 : ℕ) := by
      have h1 := pow_le_pow_left₀ (by positivity) ha_lo_r 2
      rw [← Real.rpow_natCast ((m : ℝ) ^ _) 2, ← Real.rpow_mul hm_pos.le] at h1
      exact (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)).trans h1
    have hdiv := div_le_div₀ (by positivity) hr2 (by positivity) ha2
    rw [← Real.rpow_sub hm_pos] at hdiv
    exact hdiv.trans (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num))
  have hRmaxR_lo : (m : ℝ) ^ ((999 : ℝ) / 10000) ≤ RmaxR := by rw [hRmaxR_eq]; linarith [hRmin_pow, hRmin_hi]
  have hRmax_le_2RmaxR : (Rmax : ℝ) ≤ 2 * RmaxR := by rw [hRmaxR_eq]; linarith [hRmax_hi]
  set S3 : Finset ℕ := (Finset.range N_grid).filter (fun (i : ℕ) => isBad3 m a h Rmin Rmax (Rmin + i * L))
  have hset : (S3 : Set ℕ) = {i : ℕ | i < N_grid ∧ isBad3 m a h Rmin Rmax (Rmin + i * L)} := by
    ext i; simp only [S3, Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Set.mem_setOf_eq]
  have hnc : Set.ncard {i : ℕ | i < N_grid ∧ isBad3 m a h Rmin Rmax (Rmin + i * L)} = S3.card := by
    rw [← hset, Set.ncard_coe_finset]
  change (Set.ncard {i : ℕ | i < N_grid ∧ isBad3 m a h Rmin Rmax (Rmin + i * L)} : ℝ) * (L : ℝ) ≤
    (1 : ℝ) / 10 * RmaxR * (m : ℝ) ^ (-((1 : ℝ) / 5000))
  rw [hnc]
  exact bad3_bound hm1 hm_big ha_lo_r ha_pos hh_pos hh_ge1 hh_hi_r hRmin_pos hRmax_pos hRmin_le_Rmax
    hRmax_le_54 hRmin_pow hRmax_pow hRmax_le_2RmaxR hRmaxR_lo hA_lo hA_hi ha2_div_Rmin2 hRmax2_div_a2
    hL_b hQ_b hQ0_b hH3_b hr_grid_in

end OMA.P_mo_299508_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3

theorem OMA.solution : OMA.R_mo_299508_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H3 :=
  OMA.P_mo_299508_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3.main_H3
