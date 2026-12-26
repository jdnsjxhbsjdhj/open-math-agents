import OMAReductions.R_mo_299508_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Proof of mo-299508.R1.H2.R1.H1:
-- For k >= 2 and m >= 1, with h = floor(m^(1/k)) and Q = floor(m^(1/(k+1))),
-- we have h^2 <= m, so for any fixed cofactor q >= 1 at most one integer p satisfies
-- m <= p^2 * q <= m + h. Thus the map sending each n in the small-cofactor set to
-- its cofactor q = n / p^2 in [1, Q] is injective, yielding ncard <= Q <= m^(1/(k+1))
-- and ratio <= m^(-1/(k*(k+1))) -> 0.

open Filter Real
open scoped Topology

namespace OMA.P_mo_299508_R1_H2_R1_H1

private lemma floor_rpow_inv_sq_le {m k : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k) :
    ⌊(m : ℝ) ^ ((1 : ℝ) / (k : ℝ))⌋₊ ^ 2 ≤ m := by
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hexp : (1 : ℝ) / (k : ℝ) ≤ (1 : ℝ) / 2 :=
    one_div_le_one_div_of_le (by norm_num) hk_ge2
  have h1 : (m : ℝ) ^ ((1 : ℝ) / (k : ℝ)) ≤ (m : ℝ) ^ ((1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hm_ge1 hexp
  have hfl : (⌊(m : ℝ) ^ ((1 : ℝ) / (k : ℝ))⌋₊ : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 2) :=
    (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg m) _)).trans h1
  have hsq : (⌊(m : ℝ) ^ ((1 : ℝ) / (k : ℝ))⌋₊ : ℝ) ^ 2 ≤ (m : ℝ) := by
    have hsq1 : (⌊(m : ℝ) ^ ((1 : ℝ) / (k : ℝ))⌋₊ : ℝ) ^ 2 ≤ ((m : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hfl 2
    have hsq2 : ((m : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = (m : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m)]
      norm_num
    linarith
  exact_mod_cast hsq

private lemma unique_sq_mul_in_short_interval {m h q p1 p2 : ℕ} (hm : 1 ≤ m) (hh : h ^ 2 ≤ m)
    (hq : 1 ≤ q)
    (h1lo : m ≤ p1 ^ 2 * q) (h1hi : p1 ^ 2 * q ≤ m + h)
    (h2lo : m ≤ p2 ^ 2 * q) (h2hi : p2 ^ 2 * q ≤ m + h) : p1 = p2 := by
  rcases lt_trichotomy p1 p2 with hlt | rfl | hgt
  · have hp : p1 + 1 ≤ p2 := hlt
    have hsq_diff : (2 * p1 + 1) * q ≤ h := by
      have h1 : (p1 + 1) ^ 2 ≤ p2 ^ 2 := Nat.pow_le_pow_left hp 2
      have h2 : (p1 + 1) ^ 2 * q ≤ p2 ^ 2 * q := Nat.mul_le_mul_right q h1
      nlinarith
    have hsq_bound : ((2 * p1 + 1) * q) ^ 2 ≤ h ^ 2 := Nat.pow_le_pow_left hsq_diff 2
    have hbig : 4 * m < ((2 * p1 + 1) * q) ^ 2 := by
      have hq2 : q ≤ q ^ 2 := Nat.le_self_pow (by decide) q
      have hq_pos : 1 ≤ q ^ 2 := by nlinarith
      nlinarith
    omega
  · rfl
  · have hp : p2 + 1 ≤ p1 := hgt
    have hsq_diff : (2 * p2 + 1) * q ≤ h := by
      have h1 : (p2 + 1) ^ 2 ≤ p1 ^ 2 := Nat.pow_le_pow_left hp 2
      have h2 : (p2 + 1) ^ 2 * q ≤ p1 ^ 2 * q := Nat.mul_le_mul_right q h1
      nlinarith
    have hsq_bound : ((2 * p2 + 1) * q) ^ 2 ≤ h ^ 2 := Nat.pow_le_pow_left hsq_diff 2
    have hbig : 4 * m < ((2 * p2 + 1) * q) ^ 2 := by
      have hq2 : q ≤ q ^ 2 := Nat.le_self_pow (by decide) q
      have hq_pos : 1 ≤ q ^ 2 := by nlinarith
      nlinarith
    omega

end OMA.P_mo_299508_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_299508_R1_H2_R1.H1 := by
  intro k hk
  have hexp_pos : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) := by positivity
  refine squeeze_zero' ?_ ?_
    (show Tendsto (fun m : ℕ => (m : ℝ) ^ (- ((1 : ℝ) / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)))))
        atTop (𝓝 0) from
      (tendsto_rpow_neg_atTop hexp_pos).comp tendsto_natCast_atTop_atTop)
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    positivity
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    set h := ⌊(m : ℝ) ^ ((1 : ℝ) / (k : ℝ))⌋₊
    set Q := ⌊(m : ℝ) ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ))⌋₊
    set S := {n : ℕ | m ≤ n ∧ n ≤ m + h ∧
      ∃ p : ℕ, p.Prime ∧ h < p ^ 2 ∧ p ^ 2 ∣ n ∧ n / p ^ 2 ≤ Q}
    have hh : h ^ 2 ≤ m := OMA.P_mo_299508_R1_H2_R1_H1.floor_rpow_inv_sq_le hm hk
    classical
    let f : ℕ → ℕ := fun n =>
      if hn : n ∈ S then n / (Classical.choose hn.2.2) ^ 2 else 0
    have hmaps : Set.MapsTo f S (Set.Icc 1 Q) := by
      intro n hn
      dsimp only [f]
      rw [dif_pos hn]
      set p := Classical.choose hn.2.2
      have hp_spec := Classical.choose_spec hn.2.2
      rcases hp_spec with ⟨hp_prime, _, hdvd, hq_le⟩
      have hn_pos : 0 < n := by
        have := hn.1
        omega
      have hq_pos : 1 ≤ n / p ^ 2 := by
        have hmul : p ^ 2 * (n / p ^ 2) = n := Nat.mul_div_cancel' hdvd
        by_contra h0
        have hq0 : n / p ^ 2 = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp h0)
        rw [hq0, mul_zero] at hmul
        omega
      exact ⟨hq_pos, hq_le⟩
    have hinj : Set.InjOn f S := by
      intro n1 hn1 n2 hn2 hfeq
      dsimp only [f] at hfeq
      rw [dif_pos hn1, dif_pos hn2] at hfeq
      set p1 := Classical.choose hn1.2.2
      set p2 := Classical.choose hn2.2.2
      have hp1 := Classical.choose_spec hn1.2.2
      have hp2 := Classical.choose_spec hn2.2.2
      set q := n1 / p1 ^ 2
      have hq_eq : n2 / p2 ^ 2 = q := hfeq.symm
      have hn1_eq : p1 ^ 2 * q = n1 := Nat.mul_div_cancel' hp1.2.2.1
      have hn2_eq : p2 ^ 2 * q = n2 := by
        rw [← hq_eq]
        exact Nat.mul_div_cancel' hp2.2.2.1
      have hq_pos : 1 ≤ q := by
        have hn1_pos : 0 < n1 := by
          have := hn1.1
          omega
        by_contra h0
        have hq0 : q = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp h0)
        rw [hq0, mul_zero] at hn1_eq
        omega
      have hp_eq : p1 = p2 :=
        OMA.P_mo_299508_R1_H2_R1_H1.unique_sq_mul_in_short_interval hm hh hq_pos
          (hn1_eq ▸ hn1.1) (hn1_eq ▸ hn1.2.1)
          (hn2_eq ▸ hn2.1) (hn2_eq ▸ hn2.2.1)
      rw [← hn1_eq, ← hn2_eq, hp_eq]
    have hcard_le : S.ncard ≤ Q := by
      have h1 : S.ncard ≤ (Set.Icc 1 Q).ncard :=
        Set.ncard_le_ncard_of_injOn f hmaps hinj (Set.finite_Icc 1 Q)
      have h2 : (Set.Icc 1 Q).ncard = Q := by
        have hcoe : ((Finset.Icc 1 Q : Finset ℕ) : Set ℕ) = Set.Icc 1 Q := by
          ext x
          simp
        rw [← hcoe, Set.ncard_coe_finset, Nat.card_Icc]
        omega
      omega
    have hcard_r : (S.ncard : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
      have h1 : (S.ncard : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hcard_le
      have h2 : (Q : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) :=
        Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg m) _)
      linarith
    have hpow_eq : (m : ℝ) ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) / (m : ℝ) ^ ((1 : ℝ) / (k : ℝ)) =
        (m : ℝ) ^ (- ((1 : ℝ) / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)))) := by
      rw [← Real.rpow_sub hm_pos]
      congr 1
      have hk_ne : (k : ℝ) ≠ 0 := by positivity
      have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hk1_cast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [hk1_cast] at hk1_ne ⊢
      field_simp [hk_ne, hk1_ne]
      ring
    rw [← hpow_eq]
    exact div_le_div_of_nonneg_right hcard_r (Real.rpow_nonneg (Nat.cast_nonneg m) _)
