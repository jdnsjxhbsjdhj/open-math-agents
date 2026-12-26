import OMAReductions.R_oeis_a055030_R1_H2_R1
import Mathlib

private lemma sum_Icc_one : ∀ k : ℕ, 2 * (∑ m ∈ Finset.Icc 1 k, m) = k * (k + 1)
  | 0 => rfl
  | k + 1 => by
      have hEq : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : k + 1 ∉ Finset.Icc 1 k := by
        simp only [Finset.mem_Icc]
        omega
      rw [hEq, Finset.sum_insert hnot, Nat.mul_add, sum_Icc_one k]
      ring

private lemma pow_two_prime_sub_one {q : ℕ} [Fact q.Prime] (hq3 : 3 ≤ q) (x : ZMod q) :
    x ^ (2 * q - 1) = x := by
  by_cases hx : x = 0
  · subst hx
    exact zero_pow (by omega)
  · have hexp : 2 * q - 1 = q + (q - 1) := by omega
    rw [hexp, pow_add, ZMod.pow_card, ZMod.pow_card_sub_one_eq_one hx, mul_one]

theorem OMA.solution : OMA.R_oeis_a055030_R1_H2_R1.H1 := by
  intro q hqp hq3 hdvd
  have : Fact q.Prime := ⟨hqp⟩
  have hqdvd : q ∣ (∑ m ∈ Finset.Icc 1 (2 * q - 1), m ^ (2 * q - 1) + 1) :=
    (dvd_mul_left q 2).trans hdvd
  have hz : (((∑ m ∈ Finset.Icc 1 (2 * q - 1), m ^ (2 * q - 1) + 1 : ℕ) : ZMod q)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ q).mpr hqdvd
  push_cast at hz
  have hcongr :
      ∑ x ∈ Finset.Icc 1 (2 * q - 1), (x : ZMod q) ^ (2 * q - 1) =
      ∑ x ∈ Finset.Icc 1 (2 * q - 1), (x : ZMod q) :=
    Finset.sum_congr rfl fun x _ => pow_two_prime_sub_one hq3 (x : ZMod q)
  rw [hcongr] at hz
  have hsum_nat : ∑ m ∈ Finset.Icc 1 (2 * q - 1), m = (2 * q - 1) * q := by
    have h2 := sum_Icc_one (2 * q - 1)
    have hsub : 2 * q - 1 + 1 = 2 * q := by omega
    rw [hsub, show (2 * q - 1) * (2 * q) = 2 * ((2 * q - 1) * q) by ring] at h2
    exact Nat.mul_left_cancel (by decide : 0 < 2) h2
  have hsum_zmod : (∑ x ∈ Finset.Icc 1 (2 * q - 1), (x : ZMod q)) = 0 := by
    rw [← Nat.cast_sum, hsum_nat, Nat.cast_mul, ZMod.natCast_self, mul_zero]
  rw [hsum_zmod, zero_add] at hz
  exact one_ne_zero hz
