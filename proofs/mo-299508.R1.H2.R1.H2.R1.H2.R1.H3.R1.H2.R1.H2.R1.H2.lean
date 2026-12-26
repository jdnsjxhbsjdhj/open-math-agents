import OMAReductions.R_mo_299508_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Proof of mo-299508.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2:
-- Monotone grid-point counting for small Dirichlet denominators (isBad1) and quadratic
-- resonances (isBad2), showing total bad-block length <= (2/10) * RmaxR * m^(-1/5000).

namespace OMA.P_mo_299508_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2

open Filter Real Finset
open OMA.R_mo_299508_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1

noncomputable def alpha1Fn (a h : ℕ) (r : ℝ) : ℝ :=
  -((h : ℝ) * (a : ℝ) ^ (2 : ℕ) / 6) * r ^ (-(2 : ℝ))

noncomputable def g2Fn (m a : ℕ) (r : ℝ) : ℝ :=
  (-(3 : ℝ) / 32 * (2 * (m : ℝ) ^ ((1 : ℝ) / 4) * (a : ℝ) ^ (-(5 : ℝ) / 4))) * r ^ (-(5 : ℝ) / 4)

def isBad1 (m a h r0 : ℕ) : Prop :=
  ∃ q ∈ Finset.Icc 1 ⌊(m : ℝ) ^ ((12 : ℝ) / 1000)⌋₊,
    ∃ p : ℤ, |(q : ℝ) * alpha1Fn a h (r0 : ℝ) - (p : ℝ)| ≤ 1 / (⌊(m : ℝ) ^ ((15 : ℝ) / 1000)⌋₊ : ℝ)

def isBad2 (m a r0 : ℕ) : Prop :=
  ∃ k' ∈ Finset.Icc 1 (⌊(m : ℝ) ^ ((4 : ℝ) / 10000) / 12⌋₊ * ⌊(m : ℝ) ^ ((2 : ℝ) / 1000)⌋₊),
    ∃ z : ℤ, |2 * (k' : ℝ) * g2Fn m a (r0 : ℝ) - (z : ℝ)| ≤ (m : ℝ) ^ (-(5 : ℝ) / 1000)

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

set_option maxHeartbeats 800000 in
lemma bad1_bound {m a h Rmin Rmax L Q Q0 N_grid : ℕ} {RmaxR : ℝ}
    (hm1 : (1 : ℝ) ≤ (m : ℝ)) (hm_big : (10 ^ 12 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 1000000))
    (ha_pos : (0 : ℝ) < (a : ℝ)) (hh_pos : (0 : ℝ) < (h : ℝ)) (hh_ge1 : (1 : ℝ) ≤ (h : ℝ))
    (hh_hi_r : (h : ℝ) ≤ (m : ℝ) ^ ((3 : ℝ) / 20000))
    (hRmin_pos : (0 : ℝ) < (Rmin : ℝ)) (hRmax_pos : (0 : ℝ) < (Rmax : ℝ))
    (hRmin_le_Rmax : Rmin ≤ Rmax) (hRmax_le_54 : (Rmax : ℝ) ≤ 54 * (Rmin : ℝ))
    (hRmax_le_2RmaxR : (Rmax : ℝ) ≤ 2 * RmaxR) (hRmaxR_lo : (m : ℝ) ^ ((999 : ℝ) / 10000) ≤ RmaxR)
    (ha2_div_Rmin2 : (a : ℝ) ^ (2 : ℕ) / (Rmin : ℝ) ^ (2 : ℕ) ≤ (m : ℝ) ^ ((3 : ℝ) / 10000))
    (hRmax2_div_a2 : (Rmax : ℝ) ^ (2 : ℕ) / (a : ℝ) ^ (2 : ℕ) ≤ (m : ℝ) ^ ((3 : ℝ) / 10000))
    (hL_b : (m : ℝ) ^ ((23 : ℝ) / 1000) / 2 ≤ (L : ℝ) ∧ (L : ℝ) ≤ (m : ℝ) ^ ((23 : ℝ) / 1000) ∧ 1 ≤ L)
    (hQ_b : (m : ℝ) ^ ((15 : ℝ) / 1000) / 2 ≤ (Q : ℝ) ∧ (Q : ℝ) ≤ (m : ℝ) ^ ((15 : ℝ) / 1000) ∧ 1 ≤ Q)
    (hQ0_b : (m : ℝ) ^ ((12 : ℝ) / 1000) / 2 ≤ (Q0 : ℝ) ∧ (Q0 : ℝ) ≤ (m : ℝ) ^ ((12 : ℝ) / 1000) ∧ 1 ≤ Q0)
    (hr_grid_in : ∀ i ∈ Finset.range N_grid, (Rmin : ℝ) ≤ ((Rmin + i * L : ℕ) : ℝ) ∧ ((Rmin + i * L : ℕ) : ℝ) ≤ (Rmax : ℝ)) :
    letI := Classical.decPred (fun i : ℕ => ∃ q ∈ Finset.Icc 1 Q0, ∃ p : ℤ,
      |(q : ℝ) * alpha1Fn a h ((Rmin + i * L : ℕ) : ℝ) - (p : ℝ)| ≤ 1 / (Q : ℝ))
    (((Finset.range N_grid).filter (fun (i : ℕ) => ∃ q ∈ Finset.Icc 1 Q0, ∃ p : ℤ,
      |(q : ℝ) * alpha1Fn a h ((Rmin + i * L : ℕ) : ℝ) - (p : ℝ)| ≤ 1 / (Q : ℝ))).card : ℝ) * (L : ℝ) ≤
      (1 : ℝ) / 10 * RmaxR * (m : ℝ) ^ (-((1 : ℝ) / 5000)) := by
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hRmaxR_pos : 0 < RmaxR := lt_of_lt_of_le (by positivity) hRmaxR_lo
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_b.2.2
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_b.2.2
  have hα1_eq : ∀ r : ℝ, 0 < r → alpha1Fn a h r = -((h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (6 * r ^ (2 : ℕ))) := by
    intro r hr; unfold alpha1Fn
    rw [show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr.le, Real.rpow_natCast]; ring
  have hα1_mono : ∀ x y, (Rmin : ℝ) ≤ y → y ≤ x → x ≤ (Rmax : ℝ) →
      ((h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (3 * (Rmax : ℝ) ^ (3 : ℕ))) * (x - y) ≤ alpha1Fn a h x - alpha1Fn a h y := by
    unfold alpha1Fn
    refine rpow_sub_rpow_ge hRmin_pos fun x hx => ?_
    have hx_pos : 0 < x := lt_of_lt_of_le hRmin_pos hx.1
    have hrew : -((h : ℝ) * (a : ℝ) ^ (2 : ℕ) / 6) * (-(2 : ℝ) * x ^ (-(2 : ℝ) - 1)) =
        (h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (3 * x ^ (3 : ℕ)) := by
      rw [show -(2 : ℝ) - 1 = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx_pos.le, Real.rpow_natCast]; ring
    rw [hrew]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    have hx3 : x ^ (3 : ℕ) ≤ (Rmax : ℝ) ^ (3 : ℕ) := pow_le_pow_left₀ hx_pos.le hx.2 3
    linarith
  set Bad1 : Finset ℕ := (Finset.range N_grid).filter (fun (i : ℕ) =>
    ∃ q ∈ Finset.Icc 1 Q0, ∃ p : ℤ, |(q : ℝ) * alpha1Fn a h ((Rmin + i * L : ℕ) : ℝ) - (p : ℝ)| ≤ 1 / (Q : ℝ))
  have hsub : Bad1 ⊆ (Finset.Icc 1 Q0).biUnion (fun q =>
      (Finset.range N_grid).filter (fun (i : ℕ) => ∃ p : ℤ,
        |(q : ℝ) * alpha1Fn a h ((Rmin + i * L : ℕ) : ℝ) - (p : ℝ)| ≤ 1 / (Q : ℝ))) := by
    intro i hi; simp only [Bad1, Finset.mem_filter] at hi
    rcases hi.2 with ⟨q, hq, p, hp⟩
    exact Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_filter.mpr ⟨hi.1, ⟨p, hp⟩⟩⟩
  have hinvQ : 1 / (Q : ℝ) ≤ 2 * (m : ℝ) ^ (-(15 : ℝ) / 1000) := by
    rw [div_le_iff₀ hQ_pos]
    have h2 : (m : ℝ) ^ (-(15 : ℝ) / 1000) * (m : ℝ) ^ ((15 : ℝ) / 1000) = 1 := by
      rw [← Real.rpow_add hm_pos]; norm_num
    nlinarith [hQ_b.1, show (0 : ℝ) < (m : ℝ) ^ (-(15 : ℝ) / 1000) by positivity]
  have hq_bound : ∀ q ∈ Finset.Icc 1 Q0,
      (((Finset.range N_grid).filter (fun (i : ℕ) => ∃ p : ℤ,
        |(q : ℝ) * alpha1Fn a h ((Rmin + i * L : ℕ) : ℝ) - (p : ℝ)| ≤ 1 / (Q : ℝ))).card : ℝ) * (L : ℝ) ≤
        4 * RmaxR * (m : ℝ) ^ (-(14 : ℝ) / 1000) := by
    intro q hq
    have hqI := Finset.mem_Icc.mp hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqI.1
    have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqI.1
    have hq_le_Q0 : (q : ℝ) ≤ (m : ℝ) ^ ((12 : ℝ) / 1000) := (by exact_mod_cast hqI.2 : (q : ℝ) ≤ (Q0 : ℝ)).trans hQ0_b.2.1
    have hcg := card_grid_near_int_le (a := (Rmin : ℝ)) (b := (Rmax : ℝ))
      (c_lo := (q : ℝ) * ((h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (3 * (Rmax : ℝ) ^ (3 : ℕ))))
      (ε := 1 / (Q : ℝ)) (L_step := (L : ℝ)) (R0 := (Rmin : ℝ))
      (F := fun r => (q : ℝ) * alpha1Fn a h r) (N_grid := N_grid)
      (by positivity) hL_pos (by positivity)
      (fun x y hay hyx hxb => by
        have := mul_le_mul_of_nonneg_left (hα1_mono x y hay hyx hxb) hq_pos.le; linarith)
      (fun i hi => by have := hr_grid_in i hi; push_cast at this; exact this)
      (by exact_mod_cast hRmin_le_Rmax)
    have hcard_eq : ((Finset.range N_grid).filter (fun (i : ℕ) => ∃ p : ℤ,
        |(q : ℝ) * alpha1Fn a h ((Rmin + i * L : ℕ) : ℝ) - (p : ℝ)| ≤ 1 / (Q : ℝ))).card =
        ((Finset.range N_grid).filter (fun (i : ℕ) => ∃ z : ℤ,
          |(q : ℝ) * alpha1Fn a h ((Rmin : ℝ) + (i : ℝ) * (L : ℝ)) - (z : ℝ)| ≤ 1 / (Q : ℝ))).card := by
      congr 1; ext i; simp only [Finset.mem_filter]; push_cast; rfl
    rw [hcard_eq]
    have hmulL := mul_le_mul_of_nonneg_right hcg hL_pos.le
    have hdiff_le : (q : ℝ) * alpha1Fn a h (Rmax : ℝ) - (q : ℝ) * alpha1Fn a h (Rmin : ℝ) ≤
        (q : ℝ) * (h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (6 * (Rmin : ℝ) ^ (2 : ℕ)) := by
      rw [hα1_eq (Rmax : ℝ) hRmax_pos, hα1_eq (Rmin : ℝ) hRmin_pos]
      have hpos_t : 0 ≤ (q : ℝ) * ((h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (6 * (Rmax : ℝ) ^ (2 : ℕ))) := by positivity
      have hrew : (q : ℝ) * -((h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (6 * (Rmax : ℝ) ^ (2 : ℕ))) -
          (q : ℝ) * -((h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (6 * (Rmin : ℝ) ^ (2 : ℕ))) =
          (q : ℝ) * (h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (6 * (Rmin : ℝ) ^ (2 : ℕ)) -
          (q : ℝ) * ((h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (6 * (Rmax : ℝ) ^ (2 : ℕ))) := by ring
      linarith
    have h2Q : 2 * (1 / (Q : ℝ)) + 1 ≤ 3 := by
      have : 1 / (Q : ℝ) ≤ 1 := (div_le_one hQ_pos).mpr (by exact_mod_cast hQ_b.2.2)
      linarith
    have hfactor2 : (2 * (1 / (Q : ℝ)) / ((q : ℝ) * ((h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (3 * (Rmax : ℝ) ^ (3 : ℕ))) * (L : ℝ)) + 1) * (L : ℝ) =
        6 * (Rmax : ℝ) ^ (3 : ℕ) / ((Q : ℝ) * (q : ℝ) * (h : ℝ) * (a : ℝ) ^ (2 : ℕ)) + (L : ℝ) := by
      field_simp [hQ_pos.ne', hq_pos.ne', hh_pos.ne', ha_pos.ne', hL_pos.ne', hRmax_pos.ne']; ring
    have hprod : ((q : ℝ) * alpha1Fn a h (Rmax : ℝ) - (q : ℝ) * alpha1Fn a h (Rmin : ℝ) + 2 * (1 / (Q : ℝ)) + 1) *
        (2 * (1 / (Q : ℝ)) / ((q : ℝ) * ((h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (3 * (Rmax : ℝ) ^ (3 : ℕ))) * (L : ℝ)) + 1) * (L : ℝ) ≤
        ((q : ℝ) * (h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (6 * (Rmin : ℝ) ^ (2 : ℕ)) + 3) *
          (6 * (Rmax : ℝ) ^ (3 : ℕ) / ((Q : ℝ) * (q : ℝ) * (h : ℝ) * (a : ℝ) ^ (2 : ℕ)) + (L : ℝ)) := by
      rw [mul_assoc, hfactor2]; refine mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have ht1 : (q : ℝ) * (h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (6 * (Rmin : ℝ) ^ (2 : ℕ)) *
        (6 * (Rmax : ℝ) ^ (3 : ℕ) / ((Q : ℝ) * (q : ℝ) * (h : ℝ) * (a : ℝ) ^ (2 : ℕ))) ≤
        RmaxR * (m : ℝ) ^ (-(14 : ℝ) / 1000) := by
      have heq : (q : ℝ) * (h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (6 * (Rmin : ℝ) ^ (2 : ℕ)) *
          (6 * (Rmax : ℝ) ^ (3 : ℕ) / ((Q : ℝ) * (q : ℝ) * (h : ℝ) * (a : ℝ) ^ (2 : ℕ))) =
          (Rmax : ℝ) * ((Rmax : ℝ) / (Rmin : ℝ)) ^ 2 * (1 / (Q : ℝ)) := by
        field_simp [hq_pos.ne', hh_pos.ne', ha_pos.ne', hRmin_pos.ne', hQ_pos.ne']
      rw [heq]
      have hrat2 : ((Rmax : ℝ) / (Rmin : ℝ)) ^ 2 ≤ 54 ^ 2 :=
        pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hRmin_pos).mpr hRmax_le_54) 2
      have h1 := mul_le_mul (mul_le_mul hRmax_le_2RmaxR hrat2 (by positivity) (by positivity)) hinvQ (by positivity) (by positivity)
      have h2 := rpow_absorb hm1 hm_big (c := 4 * 54 ^ 2) (p := -(15 : ℝ) / 1000) (q := -(14 : ℝ) / 1000)
        (by norm_num) (by norm_num) (by norm_num)
      nlinarith [show 0 ≤ RmaxR by positivity]
    have ht2 : 3 * (6 * (Rmax : ℝ) ^ (3 : ℕ) / ((Q : ℝ) * (q : ℝ) * (h : ℝ) * (a : ℝ) ^ (2 : ℕ))) ≤
        RmaxR * (m : ℝ) ^ (-(14 : ℝ) / 1000) := by
      have h1 : 3 * (6 * (Rmax : ℝ) ^ (3 : ℕ) / ((Q : ℝ) * (q : ℝ) * (h : ℝ) * (a : ℝ) ^ (2 : ℕ))) ≤
          18 * (Rmax : ℝ) * ((Rmax : ℝ) ^ (2 : ℕ) / (a : ℝ) ^ (2 : ℕ)) * (1 / (Q : ℝ)) := by
        have hqh : 1 ≤ (q : ℝ) * (h : ℝ) := by nlinarith
        have hrew : 3 * (6 * (Rmax : ℝ) ^ (3 : ℕ) / ((Q : ℝ) * (q : ℝ) * (h : ℝ) * (a : ℝ) ^ (2 : ℕ))) =
            18 * (Rmax : ℝ) * ((Rmax : ℝ) ^ (2 : ℕ) / (a : ℝ) ^ (2 : ℕ)) * (1 / (Q : ℝ)) / ((q : ℝ) * (h : ℝ)) := by
          field_simp [hQ_pos.ne', hq_pos.ne', hh_pos.ne', ha_pos.ne']; ring
        rw [hrew]; exact div_le_self (by positivity) hqh
      have h2 := mul_le_mul (mul_le_mul (show 18 * (Rmax : ℝ) ≤ 18 * (2 * RmaxR) by linarith)
        hRmax2_div_a2 (by positivity) (by positivity)) hinvQ (by positivity) (by positivity)
      have h3 : 72 * ((m : ℝ) ^ ((3 : ℝ) / 10000) * (m : ℝ) ^ (-(15 : ℝ) / 1000)) ≤ (m : ℝ) ^ (-(14 : ℝ) / 1000) := by
        rw [← Real.rpow_add hm_pos]
        exact rpow_absorb hm1 hm_big (c := 72) (by norm_num) (by norm_num) (by norm_num)
      nlinarith [show 0 ≤ RmaxR by positivity]
    have ht3 : (q : ℝ) * (h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (6 * (Rmin : ℝ) ^ (2 : ℕ)) * (L : ℝ) ≤
        RmaxR * (m : ℝ) ^ (-(14 : ℝ) / 1000) := by
      have hrew : (q : ℝ) * (h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (6 * (Rmin : ℝ) ^ (2 : ℕ)) * (L : ℝ) =
          (1 / 6) * (q : ℝ) * (h : ℝ) * ((a : ℝ) ^ (2 : ℕ) / (Rmin : ℝ) ^ (2 : ℕ)) * (L : ℝ) := by ring
      rw [hrew]
      have h1 : (1 / 6) * (q : ℝ) * (h : ℝ) * ((a : ℝ) ^ (2 : ℕ) / (Rmin : ℝ) ^ (2 : ℕ)) * (L : ℝ) ≤
          (m : ℝ) ^ ((12 : ℝ) / 1000) * (m : ℝ) ^ ((3 : ℝ) / 20000) * (m : ℝ) ^ ((3 : ℝ) / 10000) * (m : ℝ) ^ ((23 : ℝ) / 1000) := by
        have ha1 := mul_le_mul hq_le_Q0 hh_hi_r hh_pos.le (by positivity)
        have ha2 := mul_le_mul ha1 ha2_div_Rmin2 (by positivity) (by positivity)
        have ha3 := mul_le_mul ha2 hL_b.2.1 hL_pos.le (by positivity)
        have hnn : 0 ≤ (q : ℝ) * (h : ℝ) * ((a : ℝ) ^ (2 : ℕ) / (Rmin : ℝ) ^ (2 : ℕ)) * (L : ℝ) := by positivity
        have hassoc : (1 / 6 : ℝ) * (q : ℝ) * (h : ℝ) * ((a : ℝ) ^ (2 : ℕ) / (Rmin : ℝ) ^ (2 : ℕ)) * (L : ℝ) =
            (1 / 6 : ℝ) * ((q : ℝ) * (h : ℝ) * ((a : ℝ) ^ (2 : ℕ) / (Rmin : ℝ) ^ (2 : ℕ)) * (L : ℝ)) := by ring
        linarith
      rw [← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos] at h1
      have h2 : (m : ℝ) ^ ((12 : ℝ) / 1000 + 3 / 20000 + 3 / 10000 + 23 / 1000) ≤
          (m : ℝ) ^ ((999 : ℝ) / 10000) * (m : ℝ) ^ (-(14 : ℝ) / 1000) := by
        rw [← Real.rpow_add hm_pos]; exact Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
      have h3 := mul_le_mul_of_nonneg_right hRmaxR_lo (by positivity : 0 ≤ (m : ℝ) ^ (-(14 : ℝ) / 1000))
      linarith
    have ht4 : 3 * (L : ℝ) ≤ RmaxR * (m : ℝ) ^ (-(14 : ℝ) / 1000) := by
      have h1 := rpow_absorb hm1 hm_big (c := 3) (p := (23 : ℝ) / 1000) (q := (999 : ℝ) / 10000 + (-(14 : ℝ) / 1000))
        (by norm_num) (by norm_num) (by norm_num)
      rw [Real.rpow_add hm_pos] at h1
      have h2 := mul_le_mul_of_nonneg_right hRmaxR_lo (by positivity : 0 ≤ (m : ℝ) ^ (-(14 : ℝ) / 1000))
      linarith [hL_b.2.1]
    have hexp : ((q : ℝ) * (h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (6 * (Rmin : ℝ) ^ (2 : ℕ)) + 3) *
        (6 * (Rmax : ℝ) ^ (3 : ℕ) / ((Q : ℝ) * (q : ℝ) * (h : ℝ) * (a : ℝ) ^ (2 : ℕ)) + (L : ℝ)) =
        (q : ℝ) * (h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (6 * (Rmin : ℝ) ^ (2 : ℕ)) *
          (6 * (Rmax : ℝ) ^ (3 : ℕ) / ((Q : ℝ) * (q : ℝ) * (h : ℝ) * (a : ℝ) ^ (2 : ℕ))) +
        3 * (6 * (Rmax : ℝ) ^ (3 : ℕ) / ((Q : ℝ) * (q : ℝ) * (h : ℝ) * (a : ℝ) ^ (2 : ℕ))) +
        (q : ℝ) * (h : ℝ) * (a : ℝ) ^ (2 : ℕ) / (6 * (Rmin : ℝ) ^ (2 : ℕ)) * (L : ℝ) + 3 * (L : ℝ) := by ring
    linarith
  have hcard_le : (Bad1.card : ℝ) * (L : ℝ) ≤
      ∑ q ∈ Finset.Icc 1 Q0,
        (((Finset.range N_grid).filter (fun (i : ℕ) => ∃ p : ℤ,
          |(q : ℝ) * alpha1Fn a h ((Rmin + i * L : ℕ) : ℝ) - (p : ℝ)| ≤ 1 / (Q : ℝ))).card : ℝ) * (L : ℝ) := by
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg L)
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hsum_le : (Bad1.card : ℝ) * (L : ℝ) ≤ (Q0 : ℝ) * (4 * RmaxR * (m : ℝ) ^ (-(14 : ℝ) / 1000)) := by
    calc (Bad1.card : ℝ) * (L : ℝ)
        ≤ ∑ _q ∈ Finset.Icc 1 Q0, (4 * RmaxR * (m : ℝ) ^ (-(14 : ℝ) / 1000)) :=
          hcard_le.trans (Finset.sum_le_sum hq_bound)
      _ = ((Finset.Icc 1 Q0).card : ℝ) * (4 * RmaxR * (m : ℝ) ^ (-(14 : ℝ) / 1000)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (Q0 : ℝ) * (4 * RmaxR * (m : ℝ) ^ (-(14 : ℝ) / 1000)) := by rw [Nat.card_Icc]; simp
  have hfin : (Q0 : ℝ) * (4 * RmaxR * (m : ℝ) ^ (-(14 : ℝ) / 1000)) ≤
      (1 : ℝ) / 10 * RmaxR * (m : ℝ) ^ (-((1 : ℝ) / 5000)) := by
    have h1 := mul_le_mul_of_nonneg_right hQ0_b.2.1 (by positivity : 0 ≤ 4 * RmaxR * (m : ℝ) ^ (-(14 : ℝ) / 1000))
    have h2 : 40 * ((m : ℝ) ^ ((12 : ℝ) / 1000) * (m : ℝ) ^ (-(14 : ℝ) / 1000)) ≤ (m : ℝ) ^ (-((1 : ℝ) / 5000)) := by
      rw [← Real.rpow_add hm_pos]
      exact rpow_absorb hm1 hm_big (c := 40) (by norm_num) (by norm_num) (by norm_num)
    nlinarith [show 0 ≤ RmaxR by positivity]
  linarith

set_option maxHeartbeats 800000 in
lemma bad2_bound {m a Rmin Rmax L M_ET H2 N_grid : ℕ} {RmaxR : ℝ}
    (hm1 : (1 : ℝ) ≤ (m : ℝ)) (hm_big : (10 ^ 12 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 1000000))
    (ha_pos : (0 : ℝ) < (a : ℝ))
    (hRmin_pos : (0 : ℝ) < (Rmin : ℝ)) (hRmax_pos : (0 : ℝ) < (Rmax : ℝ))
    (hRmin_le_Rmax : Rmin ≤ Rmax) (hRmax_le_54 : (Rmax : ℝ) ≤ 54 * (Rmin : ℝ))
    (hRmin_pow : (m : ℝ) ^ ((999 : ℝ) / 10000) ≤ (Rmin : ℝ))
    (hRmax_pow : (Rmax : ℝ) ≤ (m : ℝ) ^ ((1001 : ℝ) / 10000))
    (hRmax_le_2RmaxR : (Rmax : ℝ) ≤ 2 * RmaxR) (hRmaxR_lo : (m : ℝ) ^ ((999 : ℝ) / 10000) ≤ RmaxR)
    (hB_lo : (m : ℝ) ^ ((1249 : ℝ) / 10000) ≤ 2 * (m : ℝ) ^ ((1 : ℝ) / 4) * (a : ℝ) ^ (-(5 : ℝ) / 4))
    (hB_hi : 2 * (m : ℝ) ^ ((1 : ℝ) / 4) * (a : ℝ) ^ (-(5 : ℝ) / 4) ≤ (m : ℝ) ^ ((1251 : ℝ) / 10000))
    (hL_b : (m : ℝ) ^ ((23 : ℝ) / 1000) / 2 ≤ (L : ℝ) ∧ (L : ℝ) ≤ (m : ℝ) ^ ((23 : ℝ) / 1000) ∧ 1 ≤ L)
    (hMET_b : (m : ℝ) ^ ((4 : ℝ) / 10000) / 12 / 2 ≤ (M_ET : ℝ) ∧ (M_ET : ℝ) ≤ (m : ℝ) ^ ((4 : ℝ) / 10000) / 12 ∧ 1 ≤ M_ET)
    (hH2_b : (m : ℝ) ^ ((2 : ℝ) / 1000) / 2 ≤ (H2 : ℝ) ∧ (H2 : ℝ) ≤ (m : ℝ) ^ ((2 : ℝ) / 1000) ∧ 1 ≤ H2)
    (hr_grid_in : ∀ i ∈ Finset.range N_grid, (Rmin : ℝ) ≤ ((Rmin + i * L : ℕ) : ℝ) ∧ ((Rmin + i * L : ℕ) : ℝ) ≤ (Rmax : ℝ)) :
    letI := Classical.decPred (fun i : ℕ => ∃ k' ∈ Finset.Icc 1 (M_ET * H2), ∃ z : ℤ,
      |2 * (k' : ℝ) * g2Fn m a ((Rmin + i * L : ℕ) : ℝ) - (z : ℝ)| ≤ (m : ℝ) ^ (-(5 : ℝ) / 1000))
    (((Finset.range N_grid).filter (fun (i : ℕ) => ∃ k' ∈ Finset.Icc 1 (M_ET * H2), ∃ z : ℤ,
      |2 * (k' : ℝ) * g2Fn m a ((Rmin + i * L : ℕ) : ℝ) - (z : ℝ)| ≤ (m : ℝ) ^ (-(5 : ℝ) / 1000))).card : ℝ) * (L : ℝ) ≤
      (1 : ℝ) / 10 * RmaxR * (m : ℝ) ^ (-((1 : ℝ) / 5000)) := by
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_b.2.2
  set B : ℝ := 2 * (m : ℝ) ^ ((1 : ℝ) / 4) * (a : ℝ) ^ (-(5 : ℝ) / 4)
  set η2 : ℝ := (m : ℝ) ^ (-(5 : ℝ) / 1000)
  have hη2 : 0 < η2 := Real.rpow_pos_of_pos hm_pos _
  have hB_pos : 0 < B := by positivity
  have hRmaxR_pos : 0 < RmaxR := lt_of_lt_of_le (by positivity) hRmaxR_lo
  set Bad2 : Finset ℕ := (Finset.range N_grid).filter (fun (i : ℕ) =>
    ∃ k' ∈ Finset.Icc 1 (M_ET * H2), ∃ z : ℤ, |2 * (k' : ℝ) * g2Fn m a ((Rmin + i * L : ℕ) : ℝ) - (z : ℝ)| ≤ η2)
  have hsub : Bad2 ⊆ (Finset.Icc 1 (M_ET * H2)).biUnion (fun k' =>
      (Finset.range N_grid).filter (fun (i : ℕ) => ∃ z : ℤ,
        |2 * (k' : ℝ) * g2Fn m a ((Rmin + i * L : ℕ) : ℝ) - (z : ℝ)| ≤ η2)) := by
    intro i hi; simp only [Bad2, Finset.mem_filter] at hi
    rcases hi.2 with ⟨k', hk', z, hz⟩
    exact Finset.mem_biUnion.mpr ⟨k', hk', Finset.mem_filter.mpr ⟨hi.1, ⟨z, hz⟩⟩⟩
  have hg2_mono : ∀ x y, (Rmin : ℝ) ≤ y → y ≤ x → x ≤ (Rmax : ℝ) →
      ((15 : ℝ) / 128 * B * (Rmax : ℝ) ^ (-(9 : ℝ) / 4)) * (x - y) ≤ g2Fn m a x - g2Fn m a y := by
    unfold g2Fn
    refine rpow_sub_rpow_ge hRmin_pos fun x hx => ?_
    have hx_pos : 0 < x := lt_of_lt_of_le hRmin_pos hx.1
    have hrew : -(3 : ℝ) / 32 * B * (-(5 : ℝ) / 4 * x ^ (-(5 : ℝ) / 4 - 1)) =
        (15 : ℝ) / 128 * B * x ^ (-(9 : ℝ) / 4) := by
      rw [show -(5 : ℝ) / 4 - 1 = -(9 : ℝ) / 4 by norm_num]; ring
    rw [hrew]
    have hr_le : (Rmax : ℝ) ^ (-(9 : ℝ) / 4) ≤ x ^ (-(9 : ℝ) / 4) :=
      Real.rpow_le_rpow_of_nonpos hx_pos hx.2 (by norm_num)
    exact mul_le_mul_of_nonneg_left hr_le (by positivity)
  have hB_Rmin : B * (Rmin : ℝ) ^ (-(5 : ℝ) / 4) ≤ (m : ℝ) ^ ((3 : ℝ) / 10000) := by
    have hr : (Rmin : ℝ) ^ (-(5 : ℝ) / 4) ≤ ((m : ℝ) ^ ((999 : ℝ) / 10000)) ^ (-(5 : ℝ) / 4) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hRmin_pow (by norm_num)
    rw [← Real.rpow_mul hm_pos.le] at hr
    have h1 := mul_le_mul hB_hi hr (by positivity) (by positivity)
    rw [← Real.rpow_add hm_pos] at h1
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num))
  have hRmax_div_B : (Rmax : ℝ) ^ ((5 : ℝ) / 4) / B ≤ (m : ℝ) ^ ((3 : ℝ) / 10000) := by
    have hr : (Rmax : ℝ) ^ ((5 : ℝ) / 4) ≤ ((m : ℝ) ^ ((1001 : ℝ) / 10000)) ^ ((5 : ℝ) / 4) :=
      Real.rpow_le_rpow hRmax_pos.le hRmax_pow (by norm_num)
    rw [← Real.rpow_mul hm_pos.le] at hr
    have h1 := div_le_div₀ (by positivity) hr (by positivity) hB_lo
    rw [← Real.rpow_sub hm_pos] at h1
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num))
  have hMH_le : ((M_ET * H2 : ℕ) : ℝ) ≤ (m : ℝ) ^ ((24 : ℝ) / 10000) := by
    push_cast
    have h1 := mul_le_mul hMET_b.2.1 hH2_b.2.1 (Nat.cast_nonneg _) (by positivity)
    have h2 : (m : ℝ) ^ ((4 : ℝ) / 10000) / 12 * (m : ℝ) ^ ((2 : ℝ) / 1000) ≤
        (m : ℝ) ^ ((4 : ℝ) / 10000) * (m : ℝ) ^ ((2 : ℝ) / 1000) :=
      mul_le_mul_of_nonneg_right (div_le_self (by positivity) (by norm_num)) (by positivity)
    rw [← Real.rpow_add hm_pos] at h2
    exact h1.trans (h2.trans (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)))
  have hk'_bound : ∀ k' ∈ Finset.Icc 1 (M_ET * H2),
      (((Finset.range N_grid).filter (fun (i : ℕ) => ∃ z : ℤ,
        |2 * (k' : ℝ) * g2Fn m a ((Rmin + i * L : ℕ) : ℝ) - (z : ℝ)| ≤ η2)).card : ℝ) * (L : ℝ) ≤
        4 * RmaxR * (m : ℝ) ^ (-(45 : ℝ) / 10000) := by
    intro k' hk'
    have hk'I := Finset.mem_Icc.mp hk'
    have hk'_pos : (0 : ℝ) < (k' : ℝ) := by exact_mod_cast hk'I.1
    have hk'_ge1 : (1 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hk'I.1
    have hk'_le : (k' : ℝ) ≤ (m : ℝ) ^ ((24 : ℝ) / 10000) :=
      (by exact_mod_cast hk'I.2 : (k' : ℝ) ≤ ((M_ET * H2 : ℕ) : ℝ)).trans hMH_le
    have hcg := card_grid_near_int_le (a := (Rmin : ℝ)) (b := (Rmax : ℝ))
      (c_lo := 2 * (k' : ℝ) * ((15 : ℝ) / 128 * B * (Rmax : ℝ) ^ (-(9 : ℝ) / 4)))
      (ε := η2) (L_step := (L : ℝ)) (R0 := (Rmin : ℝ))
      (F := fun r => 2 * (k' : ℝ) * g2Fn m a r) (N_grid := N_grid)
      (by positivity) hL_pos hη2.le
      (fun x y hay hyx hxb => by
        have := mul_le_mul_of_nonneg_left (hg2_mono x y hay hyx hxb) (by positivity : 0 ≤ 2 * (k' : ℝ)); linarith)
      (fun i hi => by have := hr_grid_in i hi; push_cast at this; exact this)
      (by exact_mod_cast hRmin_le_Rmax)
    have hcard_eq : ((Finset.range N_grid).filter (fun (i : ℕ) => ∃ z : ℤ,
        |2 * (k' : ℝ) * g2Fn m a ((Rmin + i * L : ℕ) : ℝ) - (z : ℝ)| ≤ η2)).card =
        ((Finset.range N_grid).filter (fun (i : ℕ) => ∃ z : ℤ,
          |2 * (k' : ℝ) * g2Fn m a ((Rmin : ℝ) + (i : ℝ) * (L : ℝ)) - (z : ℝ)| ≤ η2)).card := by
      congr 1; ext i; simp only [Finset.mem_filter]; push_cast; rfl
    rw [hcard_eq]
    have hmulL := mul_le_mul_of_nonneg_right hcg hL_pos.le
    have hdiff_le : 2 * (k' : ℝ) * g2Fn m a (Rmax : ℝ) - 2 * (k' : ℝ) * g2Fn m a (Rmin : ℝ) ≤
        (3 : ℝ) / 16 * (k' : ℝ) * B * (Rmin : ℝ) ^ (-(5 : ℝ) / 4) := by
      unfold g2Fn
      have hB_def : 2 * (m : ℝ) ^ ((1 : ℝ) / 4) * (a : ℝ) ^ (-(5 : ℝ) / 4) = B := rfl
      rw [hB_def]
      have hpos_t : 0 ≤ 2 * (k' : ℝ) * ((3 : ℝ) / 32 * B * (Rmax : ℝ) ^ (-(5 : ℝ) / 4)) := by positivity
      have hrew : 2 * (k' : ℝ) * (-(3 : ℝ) / 32 * B * (Rmax : ℝ) ^ (-(5 : ℝ) / 4)) -
          2 * (k' : ℝ) * (-(3 : ℝ) / 32 * B * (Rmin : ℝ) ^ (-(5 : ℝ) / 4)) =
          (3 : ℝ) / 16 * (k' : ℝ) * B * (Rmin : ℝ) ^ (-(5 : ℝ) / 4) -
          2 * (k' : ℝ) * ((3 : ℝ) / 32 * B * (Rmax : ℝ) ^ (-(5 : ℝ) / 4)) := by ring
      linarith
    have h2η : 2 * η2 + 1 ≤ 3 := by
      dsimp only [η2]
      have : (m : ℝ) ^ (-(5 : ℝ) / 1000) ≤ 1 := by
        rw [show -(5 : ℝ) / 1000 = -((5 : ℝ) / 1000) by ring, Real.rpow_neg hm_pos.le]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow hm1 (by norm_num))
      linarith
    have hRmax94 : (Rmax : ℝ) ^ (-(9 : ℝ) / 4) = ((Rmax : ℝ) ^ ((5 : ℝ) / 4) * (Rmax : ℝ))⁻¹ := by
      rw [show -(9 : ℝ) / 4 = -((9 : ℝ) / 4) by ring, Real.rpow_neg hRmax_pos.le]
      congr 1; rw [show (9 : ℝ) / 4 = (5 : ℝ) / 4 + 1 by norm_num, Real.rpow_add hRmax_pos, Real.rpow_one]
    have hfactor2 : (2 * η2 / (2 * (k' : ℝ) * ((15 : ℝ) / 128 * B * (Rmax : ℝ) ^ (-(9 : ℝ) / 4)) * (L : ℝ)) + 1) * (L : ℝ) =
        128 / 15 * η2 * (Rmax : ℝ) * ((Rmax : ℝ) ^ ((5 : ℝ) / 4) / B) / (k' : ℝ) + (L : ℝ) := by
      rw [hRmax94]; field_simp [hk'_pos.ne', hB_pos.ne', hL_pos.ne', hRmax_pos.ne']
    have hprod : (2 * (k' : ℝ) * g2Fn m a (Rmax : ℝ) - 2 * (k' : ℝ) * g2Fn m a (Rmin : ℝ) + 2 * η2 + 1) *
        (2 * η2 / (2 * (k' : ℝ) * ((15 : ℝ) / 128 * B * (Rmax : ℝ) ^ (-(9 : ℝ) / 4)) * (L : ℝ)) + 1) * (L : ℝ) ≤
        ((3 : ℝ) / 16 * (k' : ℝ) * B * (Rmin : ℝ) ^ (-(5 : ℝ) / 4) + 3) *
          (128 / 15 * η2 * (Rmax : ℝ) * ((Rmax : ℝ) ^ ((5 : ℝ) / 4) / B) / (k' : ℝ) + (L : ℝ)) := by
      rw [mul_assoc, hfactor2]; refine mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have ht1 : (3 : ℝ) / 16 * (k' : ℝ) * B * (Rmin : ℝ) ^ (-(5 : ℝ) / 4) *
        (128 / 15 * η2 * (Rmax : ℝ) * ((Rmax : ℝ) ^ ((5 : ℝ) / 4) / B) / (k' : ℝ)) ≤
        RmaxR * (m : ℝ) ^ (-(45 : ℝ) / 10000) := by
      have heq : (3 : ℝ) / 16 * (k' : ℝ) * B * (Rmin : ℝ) ^ (-(5 : ℝ) / 4) *
          (128 / 15 * η2 * (Rmax : ℝ) * ((Rmax : ℝ) ^ ((5 : ℝ) / 4) / B) / (k' : ℝ)) =
          (8 / 5) * η2 * (Rmax : ℝ) * ((Rmax : ℝ) / (Rmin : ℝ)) ^ ((5 : ℝ) / 4) := by
        have hrmin_neg : (Rmin : ℝ) ^ (-(5 : ℝ) / 4) = ((Rmin : ℝ) ^ ((5 : ℝ) / 4))⁻¹ := by
          rw [show -(5 : ℝ) / 4 = -((5 : ℝ) / 4) by ring, Real.rpow_neg hRmin_pos.le]
        rw [Real.div_rpow hRmax_pos.le hRmin_pos.le, hrmin_neg]
        field_simp [hk'_pos.ne', hB_pos.ne', (Real.rpow_pos_of_pos hRmin_pos ((5 : ℝ) / 4)).ne']; ring
      rw [heq]
      have hrat : ((Rmax : ℝ) / (Rmin : ℝ)) ^ ((5 : ℝ) / 4) ≤ 54 ^ (2 : ℕ) := by
        have h1 : (Rmax : ℝ) / (Rmin : ℝ) ≤ 54 := (div_le_iff₀ hRmin_pos).mpr hRmax_le_54
        have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 5 / 4)
        have h3 : (54 : ℝ) ^ ((5 : ℝ) / 4) ≤ (54 : ℝ) ^ ((2 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        rw [Real.rpow_natCast] at h3; linarith
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hRmax_le_2RmaxR (by positivity : 0 ≤ (8 / 5) * η2))
        hrat (by positivity) (by positivity)
      have h2 := rpow_absorb hm1 hm_big (c := 4 * 54 ^ 2) (p := -(5 : ℝ) / 1000) (q := -(45 : ℝ) / 10000)
        (by norm_num) (by norm_num) (by norm_num)
      dsimp only [η2] at h1 ⊢
      have h3 := mul_le_mul_of_nonneg_left h2 hRmaxR_pos.le
      have h4 : 8 / 5 * (m : ℝ) ^ (-(5 : ℝ) / 1000) * (2 * RmaxR) * (54 : ℝ) ^ (2 : ℕ) ≤
          RmaxR * (4 * 54 ^ 2 * (m : ℝ) ^ (-(5 : ℝ) / 1000)) := by
        have hnn : 0 ≤ RmaxR * (m : ℝ) ^ (-(5 : ℝ) / 1000) := by positivity
        linarith
      linarith
    have ht2 : 3 * (128 / 15 * η2 * (Rmax : ℝ) * ((Rmax : ℝ) ^ ((5 : ℝ) / 4) / B) / (k' : ℝ)) ≤
        RmaxR * (m : ℝ) ^ (-(45 : ℝ) / 10000) := by
      have hd : 128 / 15 * η2 * (Rmax : ℝ) * ((Rmax : ℝ) ^ ((5 : ℝ) / 4) / B) / (k' : ℝ) ≤
          128 / 15 * η2 * (Rmax : ℝ) * ((Rmax : ℝ) ^ ((5 : ℝ) / 4) / B) := div_le_self (by positivity) hk'_ge1
      have hm1' := mul_le_mul (mul_le_mul_of_nonneg_left hRmax_le_2RmaxR (by positivity : 0 ≤ 128 / 15 * η2))
        hRmax_div_B (by positivity) (by positivity)
      have h2 : 60 * (η2 * (m : ℝ) ^ ((3 : ℝ) / 10000)) ≤ (m : ℝ) ^ (-(45 : ℝ) / 10000) := by
        dsimp only [η2]; rw [← Real.rpow_add hm_pos]
        exact rpow_absorb hm1 hm_big (c := 60) (by norm_num) (by norm_num) (by norm_num)
      nlinarith [show 0 ≤ RmaxR by positivity, show 0 ≤ η2 * RmaxR * (m : ℝ) ^ ((3 : ℝ) / 10000) by positivity]
    have ht3 : (3 : ℝ) / 16 * (k' : ℝ) * B * (Rmin : ℝ) ^ (-(5 : ℝ) / 4) * (L : ℝ) ≤
        RmaxR * (m : ℝ) ^ (-(45 : ℝ) / 10000) := by
      have h1 : (3 : ℝ) / 16 * (k' : ℝ) * (B * (Rmin : ℝ) ^ (-(5 : ℝ) / 4)) * (L : ℝ) ≤
          (m : ℝ) ^ ((24 : ℝ) / 10000) * (m : ℝ) ^ ((3 : ℝ) / 10000) * (m : ℝ) ^ ((23 : ℝ) / 1000) := by
        have ha1 := mul_le_mul hk'_le hB_Rmin (by positivity) (by positivity)
        have ha2 := mul_le_mul ha1 hL_b.2.1 hL_pos.le (by positivity)
        have hnn : 0 ≤ (k' : ℝ) * (B * (Rmin : ℝ) ^ (-(5 : ℝ) / 4)) * (L : ℝ) := by positivity
        have hassoc : (3 : ℝ) / 16 * (k' : ℝ) * (B * (Rmin : ℝ) ^ (-(5 : ℝ) / 4)) * (L : ℝ) =
            (3 / 16 : ℝ) * ((k' : ℝ) * (B * (Rmin : ℝ) ^ (-(5 : ℝ) / 4)) * (L : ℝ)) := by ring
        linarith
      rw [← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos] at h1
      have h2 : (m : ℝ) ^ ((24 : ℝ) / 10000 + 3 / 10000 + 23 / 1000) ≤
          (m : ℝ) ^ ((999 : ℝ) / 10000) * (m : ℝ) ^ (-(45 : ℝ) / 10000) := by
        rw [← Real.rpow_add hm_pos]; exact Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
      have h3 := mul_le_mul_of_nonneg_right hRmaxR_lo (by positivity : 0 ≤ (m : ℝ) ^ (-(45 : ℝ) / 10000))
      linarith
    have ht4 : 3 * (L : ℝ) ≤ RmaxR * (m : ℝ) ^ (-(45 : ℝ) / 10000) := by
      have h1 := rpow_absorb hm1 hm_big (c := 3) (p := (23 : ℝ) / 1000) (q := (999 : ℝ) / 10000 + (-(45 : ℝ) / 10000))
        (by norm_num) (by norm_num) (by norm_num)
      rw [Real.rpow_add hm_pos] at h1
      have h2 := mul_le_mul_of_nonneg_right hRmaxR_lo (by positivity : 0 ≤ (m : ℝ) ^ (-(45 : ℝ) / 10000))
      linarith [hL_b.2.1]
    have hexp : ((3 : ℝ) / 16 * (k' : ℝ) * B * (Rmin : ℝ) ^ (-(5 : ℝ) / 4) + 3) *
        (128 / 15 * η2 * (Rmax : ℝ) * ((Rmax : ℝ) ^ ((5 : ℝ) / 4) / B) / (k' : ℝ) + (L : ℝ)) =
        (3 : ℝ) / 16 * (k' : ℝ) * B * (Rmin : ℝ) ^ (-(5 : ℝ) / 4) *
          (128 / 15 * η2 * (Rmax : ℝ) * ((Rmax : ℝ) ^ ((5 : ℝ) / 4) / B) / (k' : ℝ)) +
        3 * (128 / 15 * η2 * (Rmax : ℝ) * ((Rmax : ℝ) ^ ((5 : ℝ) / 4) / B) / (k' : ℝ)) +
        (3 : ℝ) / 16 * (k' : ℝ) * B * (Rmin : ℝ) ^ (-(5 : ℝ) / 4) * (L : ℝ) + 3 * (L : ℝ) := by ring
    linarith
  have hcard_le : (Bad2.card : ℝ) * (L : ℝ) ≤
      ∑ k' ∈ Finset.Icc 1 (M_ET * H2),
        (((Finset.range N_grid).filter (fun (i : ℕ) => ∃ z : ℤ,
          |2 * (k' : ℝ) * g2Fn m a ((Rmin + i * L : ℕ) : ℝ) - (z : ℝ)| ≤ η2)).card : ℝ) * (L : ℝ) := by
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg L)
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hsum_le : (Bad2.card : ℝ) * (L : ℝ) ≤
      ((M_ET * H2 : ℕ) : ℝ) * (4 * RmaxR * (m : ℝ) ^ (-(45 : ℝ) / 10000)) := by
    calc (Bad2.card : ℝ) * (L : ℝ)
        ≤ ∑ _k' ∈ Finset.Icc 1 (M_ET * H2), (4 * RmaxR * (m : ℝ) ^ (-(45 : ℝ) / 10000)) :=
          hcard_le.trans (Finset.sum_le_sum hk'_bound)
      _ = ((Finset.Icc 1 (M_ET * H2)).card : ℝ) * (4 * RmaxR * (m : ℝ) ^ (-(45 : ℝ) / 10000)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((M_ET * H2 : ℕ) : ℝ) * (4 * RmaxR * (m : ℝ) ^ (-(45 : ℝ) / 10000)) := by rw [Nat.card_Icc]; simp
  have hfin : ((M_ET * H2 : ℕ) : ℝ) * (4 * RmaxR * (m : ℝ) ^ (-(45 : ℝ) / 10000)) ≤
      (1 : ℝ) / 10 * RmaxR * (m : ℝ) ^ (-((1 : ℝ) / 5000)) := by
    have h1 := mul_le_mul_of_nonneg_right hMH_le (by positivity : 0 ≤ 4 * RmaxR * (m : ℝ) ^ (-(45 : ℝ) / 10000))
    have h2 : 40 * ((m : ℝ) ^ ((24 : ℝ) / 10000) * (m : ℝ) ^ (-(45 : ℝ) / 10000)) ≤ (m : ℝ) ^ (-((1 : ℝ) / 5000)) := by
      rw [← Real.rpow_add hm_pos]
      exact rpow_absorb hm1 hm_big (c := 40) (by norm_num) (by norm_num) (by norm_num)
    nlinarith [show 0 ≤ RmaxR by positivity]
  linarith

set_option maxHeartbeats 800000 in
theorem main_H2 : OMA.R_mo_299508_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  set Q : ℕ := ⌊(m : ℝ) ^ ((15 : ℝ) / 1000)⌋₊
  set Q0 : ℕ := ⌊(m : ℝ) ^ ((12 : ℝ) / 1000)⌋₊
  set M_ET : ℕ := ⌊(m : ℝ) ^ ((4 : ℝ) / 10000) / 12⌋₊
  set H2 : ℕ := ⌊(m : ℝ) ^ ((2 : ℝ) / 1000)⌋₊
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
  have hB_lo : (m : ℝ) ^ ((1249 : ℝ) / 10000) ≤ 2 * (m : ℝ) ^ ((1 : ℝ) / 4) * (a : ℝ) ^ (-(5 : ℝ) / 4) := by
    have h1 : ((m : ℝ) ^ ((1 : ℝ) / 10 + 12 / 1000000)) ^ (-(5 : ℝ) / 4) ≤ (a : ℝ) ^ (-(5 : ℝ) / 4) :=
      Real.rpow_le_rpow_of_nonpos ha_pos ha_hi_r (by norm_num)
    rw [← Real.rpow_mul hm_pos.le] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (m : ℝ) ^ ((1 : ℝ) / 4))
    rw [← Real.rpow_add hm_pos] at h2
    have h3 : (m : ℝ) ^ ((1249 : ℝ) / 10000) ≤ (m : ℝ) ^ ((1 : ℝ) / 4 + ((1 : ℝ) / 10 + 12 / 1000000) * (-(5 : ℝ) / 4)) :=
      Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
    linarith [show 0 ≤ (m : ℝ) ^ ((1 : ℝ) / 4) * (a : ℝ) ^ (-(5 : ℝ) / 4) by positivity]
  have hB_hi : 2 * (m : ℝ) ^ ((1 : ℝ) / 4) * (a : ℝ) ^ (-(5 : ℝ) / 4) ≤ (m : ℝ) ^ ((1251 : ℝ) / 10000) := by
    have h1 : (a : ℝ) ^ (-(5 : ℝ) / 4) ≤ ((m : ℝ) ^ ((1 : ℝ) / 10 - 12 / 1000000)) ^ (-(5 : ℝ) / 4) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) ha_lo_r (by norm_num)
    rw [← Real.rpow_mul hm_pos.le] at h1
    have h2 : 2 * (m : ℝ) ^ ((1 : ℝ) / 4) * (a : ℝ) ^ (-(5 : ℝ) / 4) ≤
        2 * ((m : ℝ) ^ ((1 : ℝ) / 4) * (m : ℝ) ^ (((1 : ℝ) / 10 - 12 / 1000000) * (-(5 : ℝ) / 4))) := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * (m : ℝ) ^ ((1 : ℝ) / 4)); linarith
    rw [← Real.rpow_add hm_pos] at h2
    have h3 := rpow_absorb hm1 hm_big (c := 2) (p := (1 : ℝ) / 4 + ((1 : ℝ) / 10 - 12 / 1000000) * (-(5 : ℝ) / 4))
      (q := (1251 : ℝ) / 10000) (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hfloor_half : ∀ {x : ℝ}, 2 ≤ x → x / 2 ≤ (⌊x⌋₊ : ℝ) ∧ (⌊x⌋₊ : ℝ) ≤ x ∧ 1 ≤ ⌊x⌋₊ := by
    intro x hx
    have h1 := Nat.lt_floor_add_one x; have h2 := Nat.floor_le (by linarith : 0 ≤ x)
    exact ⟨by linarith, h2, by exact_mod_cast (show (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) by linarith)⟩
  have hL_b := hfloor_half ((by norm_num : (2 : ℝ) ≤ 10 ^ 12).trans (rpow_ge_10e12 hm1 hm_big (by norm_num : (1 : ℝ) / 1000000 ≤ 23 / 1000)))
  have hQ_b := hfloor_half ((by norm_num : (2 : ℝ) ≤ 10 ^ 12).trans (rpow_ge_10e12 hm1 hm_big (by norm_num : (1 : ℝ) / 1000000 ≤ 15 / 1000)))
  have hQ0_b := hfloor_half ((by norm_num : (2 : ℝ) ≤ 10 ^ 12).trans (rpow_ge_10e12 hm1 hm_big (by norm_num : (1 : ℝ) / 1000000 ≤ 12 / 1000)))
  have hMET_b := hfloor_half (show (2 : ℝ) ≤ (m : ℝ) ^ ((4 : ℝ) / 10000) / 12 by
    have := rpow_ge_10e12 hm1 hm_big (by norm_num : (1 : ℝ) / 1000000 ≤ 4 / 10000); linarith)
  have hH2_b := hfloor_half ((by norm_num : (2 : ℝ) ≤ 10 ^ 12).trans (rpow_ge_10e12 hm1 hm_big (by norm_num : (1 : ℝ) / 1000000 ≤ 2 / 1000)))
  have hr_grid_in : ∀ i ∈ Finset.range N_grid, (Rmin : ℝ) ≤ ((Rmin + i * L : ℕ) : ℝ) ∧ ((Rmin + i * L : ℕ) : ℝ) ≤ (Rmax : ℝ) := by
    intro i hi; have hiN := Finset.mem_range.mp hi
    have hNL : N_grid * L ≤ Rmax + 1 - Rmin := Nat.div_mul_le_self _ _
    have hmul : (i + 1) * L ≤ N_grid * L := Nat.mul_le_mul_right L (by omega)
    have hL1 := hL_b.2.2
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
  have hb1 := bad1_bound hm1 hm_big ha_pos hh_pos hh_ge1 hh_hi_r hRmin_pos hRmax_pos hRmin_le_Rmax
    hRmax_le_54 hRmax_le_2RmaxR hRmaxR_lo ha2_div_Rmin2 hRmax2_div_a2 hL_b hQ_b hQ0_b hr_grid_in
  have hb2 := bad2_bound hm1 hm_big ha_pos hRmin_pos hRmax_pos hRmin_le_Rmax hRmax_le_54
    hRmin_pow hRmax_pow hRmax_le_2RmaxR hRmaxR_lo hB_lo hB_hi hL_b hMET_b hH2_b hr_grid_in
  set S1 : Finset ℕ := (Finset.range N_grid).filter (fun (i : ℕ) => isBad1 m a h (Rmin + i * L))
  set S2 : Finset ℕ := (Finset.range N_grid).filter (fun (i : ℕ) => isBad2 m a (Rmin + i * L))
  set S12 : Finset ℕ := (Finset.range N_grid).filter (fun (i : ℕ) => isBad1 m a h (Rmin + i * L) ∨ isBad2 m a (Rmin + i * L))
  have hset : (S12 : Set ℕ) = {i : ℕ | i < N_grid ∧ (isBad1 m a h (Rmin + i * L) ∨ isBad2 m a (Rmin + i * L))} := by
    ext i; simp only [S12, Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Set.mem_setOf_eq]
  have hnc : Set.ncard {i : ℕ | i < N_grid ∧ (isBad1 m a h (Rmin + i * L) ∨ isBad2 m a (Rmin + i * L))} = S12.card := by
    rw [← hset, Set.ncard_coe_finset]
  have hsub12 : S12 ⊆ S1 ∪ S2 := by
    intro i hi; have hi' := Finset.mem_filter.mp hi
    rcases hi'.2 with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi'.1, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi'.1, h2⟩)
  have hcard12 : S12.card ≤ S1.card + S2.card :=
    (Finset.card_le_card hsub12).trans (Finset.card_union_le S1 S2)
  have hcard12_r : (S12.card : ℝ) ≤ (S1.card : ℝ) + (S2.card : ℝ) := by exact_mod_cast hcard12
  change (Set.ncard {i : ℕ | i < N_grid ∧ (isBad1 m a h (Rmin + i * L) ∨ isBad2 m a (Rmin + i * L))} : ℝ) * (L : ℝ) ≤
    (2 : ℝ) / 10 * RmaxR * (m : ℝ) ^ (-((1 : ℝ) / 5000))
  rw [hnc]
  have hmulL := mul_le_mul_of_nonneg_right hcard12_r (Nat.cast_nonneg L)
  have hb1' : (S1.card : ℝ) * (L : ℝ) ≤ (1 : ℝ) / 10 * RmaxR * (m : ℝ) ^ (-((1 : ℝ) / 5000)) := hb1
  have hb2' : (S2.card : ℝ) * (L : ℝ) ≤ (1 : ℝ) / 10 * RmaxR * (m : ℝ) ^ (-((1 : ℝ) / 5000)) := hb2
  linarith

end OMA.P_mo_299508_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_mo_299508_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 :=
  OMA.P_mo_299508_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2.main_H2
