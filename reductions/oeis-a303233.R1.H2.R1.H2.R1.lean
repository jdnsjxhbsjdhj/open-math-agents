import OMAReductions.R_oeis_a303233_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a303233.R1.H2.R1 at n = 190 (cases in [41, 190]). -/

namespace OMA.R_oeis_a303233_R1_H2_R1_H2_R1

private lemma no_mod3_prime_factor {m : ℕ} (hv : 4 * m + 1 = 1 ∨ (4 * m + 1).Prime) :
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  intro q hq hq3
  exfalso
  rcases hv with h1 | hp
  · rw [h1] at hq
    simp at hq
  · have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqd : q ∣ 4 * m + 1 := Nat.dvd_of_mem_primeFactors hq
    have heq : q = 4 * m + 1 := (Nat.prime_dvd_prime_iff_eq hqp hp).mp hqd
    omega

private theorem exists_41 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 41 ∧ let m := 41 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 0, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_42 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 42 ∧ let m := 42 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 1, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_43 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 43 ∧ let m := 43 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 3, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_44 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 44 ∧ let m := 44 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 2, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_45 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 45 ∧ let m := 45 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 0, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_46 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 46 ∧ let m := 46 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 1, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_47 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 47 ∧ let m := 47 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 0, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_48 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 48 ∧ let m := 48 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 1, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_49 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 49 ∧ let m := 49 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨1, 1, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_50 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 50 ∧ let m := 50 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 0, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_51 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 51 ∧ let m := 51 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 0, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_52 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 52 ∧ let m := 52 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 1, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_53 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 53 ∧ let m := 53 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 2, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_54 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 54 ∧ let m := 54 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 2, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_55 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 55 ∧ let m := 55 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 5, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_56 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 56 ∧ let m := 56 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 4, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_57 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 57 ∧ let m := 57 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 3, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_58 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 58 ∧ let m := 58 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 3, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_59 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 59 ∧ let m := 59 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 0, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_60 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 60 ∧ let m := 60 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 0, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_61 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 61 ∧ let m := 61 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 1, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_62 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 62 ∧ let m := 62 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 0, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_63 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 63 ∧ let m := 63 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 1, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_64 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 64 ∧ let m := 64 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨1, 1, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_65 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 65 ∧ let m := 65 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 2, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_66 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 66 ∧ let m := 66 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 0, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_67 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 67 ∧ let m := 67 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 1, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_68 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 68 ∧ let m := 68 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 6, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_69 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 69 ∧ let m := 69 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 0, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_70 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 70 ∧ let m := 70 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 1, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_71 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 71 ∧ let m := 71 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 0, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_72 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 72 ∧ let m := 72 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 0, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_73 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 73 ∧ let m := 73 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 1, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_74 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 74 ∧ let m := 74 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 2, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_75 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 75 ∧ let m := 75 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 0, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_76 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 76 ∧ let m := 76 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 1, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_77 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 77 ∧ let m := 77 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 4, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_78 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 78 ∧ let m := 78 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 2, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_79 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 79 ∧ let m := 79 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 3, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_80 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 80 ∧ let m := 80 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 0, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_81 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 81 ∧ let m := 81 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 0, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_82 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 82 ∧ let m := 82 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 1, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_83 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 83 ∧ let m := 83 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 2, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_84 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 84 ∧ let m := 84 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 2, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_85 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 85 ∧ let m := 85 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨1, 2, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_86 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 86 ∧ let m := 86 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 0, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_87 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 87 ∧ let m := 87 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 1, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_88 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 88 ∧ let m := 88 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 3, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_89 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 89 ∧ let m := 89 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 0, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_90 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 90 ∧ let m := 90 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 0, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_91 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 91 ∧ let m := 91 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 1, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_92 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 92 ∧ let m := 92 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 2, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_93 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 93 ∧ let m := 93 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 2, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_94 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 94 ∧ let m := 94 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨1, 2, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_95 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 95 ∧ let m := 95 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 0, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_96 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 96 ∧ let m := 96 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 1, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_97 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 97 ∧ let m := 97 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 3, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_98 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 98 ∧ let m := 98 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 2, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_99 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 99 ∧ let m := 99 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 0, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_100 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 100 ∧ let m := 100 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 1, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_101 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 101 ∧ let m := 101 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 0, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_102 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 102 ∧ let m := 102 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 0, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_103 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 103 ∧ let m := 103 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 1, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_104 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 104 ∧ let m := 104 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 0, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_105 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 105 ∧ let m := 105 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 1, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_106 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 106 ∧ let m := 106 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 3, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_107 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 107 ∧ let m := 107 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 0, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_108 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 108 ∧ let m := 108 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 1, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_109 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 109 ∧ let m := 109 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 3, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_110 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 110 ∧ let m := 110 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 0, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_111 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 111 ∧ let m := 111 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 1, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_112 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 112 ∧ let m := 112 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 5, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_113 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 113 ∧ let m := 113 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 2, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_114 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 114 ∧ let m := 114 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 0, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_115 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 115 ∧ let m := 115 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 1, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_116 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 116 ∧ let m := 116 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 0, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_117 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 117 ∧ let m := 117 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 0, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_118 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 118 ∧ let m := 118 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 1, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_119 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 119 ∧ let m := 119 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 2, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_120 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 120 ∧ let m := 120 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 2, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_121 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 121 ∧ let m := 121 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 3, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_122 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 122 ∧ let m := 122 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 4, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_123 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 123 ∧ let m := 123 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 3, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_124 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 124 ∧ let m := 124 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 3, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_125 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 125 ∧ let m := 125 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 4, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_126 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 126 ∧ let m := 126 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 5, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_127 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 127 ∧ let m := 127 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨1, 5, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_128 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 128 ∧ let m := 128 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨2, 4, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_129 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 129 ∧ let m := 129 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 0, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_130 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 130 ∧ let m := 130 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 1, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_131 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 131 ∧ let m := 131 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 4, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_132 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 132 ∧ let m := 132 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 0, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_133 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 133 ∧ let m := 133 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 1, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_134 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 134 ∧ let m := 134 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 6, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_135 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 135 ∧ let m := 135 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 2, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_136 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 136 ∧ let m := 136 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 3, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_137 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 137 ∧ let m := 137 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 0, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_138 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 138 ∧ let m := 138 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 1, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_139 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 139 ∧ let m := 139 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 3, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_140 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 140 ∧ let m := 140 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 2, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_141 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 141 ∧ let m := 141 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 0, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_142 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 142 ∧ let m := 142 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 1, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_143 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 143 ∧ let m := 143 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 6, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_144 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 144 ∧ let m := 144 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 0, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_145 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 145 ∧ let m := 145 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 1, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_146 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 146 ∧ let m := 146 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 0, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_147 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 147 ∧ let m := 147 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 1, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_148 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 148 ∧ let m := 148 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 3, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_149 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 149 ∧ let m := 149 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 2, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_150 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 150 ∧ let m := 150 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 0, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_151 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 151 ∧ let m := 151 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 1, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_152 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 152 ∧ let m := 152 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 0, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_153 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 153 ∧ let m := 153 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 1, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_154 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 154 ∧ let m := 154 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 7, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_155 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 155 ∧ let m := 155 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 0, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_156 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 156 ∧ let m := 156 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 0, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_157 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 157 ∧ let m := 157 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 1, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_158 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 158 ∧ let m := 158 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 2, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_159 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 159 ∧ let m := 159 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 2, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_160 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 160 ∧ let m := 160 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 5, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_161 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 161 ∧ let m := 161 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 4, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_162 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 162 ∧ let m := 162 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 0, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_163 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 163 ∧ let m := 163 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 1, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_164 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 164 ∧ let m := 164 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 6, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_165 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 165 ∧ let m := 165 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 0, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_166 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 166 ∧ let m := 166 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 1, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_167 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 167 ∧ let m := 167 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 0, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_168 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 168 ∧ let m := 168 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 1, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_169 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 169 ∧ let m := 169 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 3, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_170 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 170 ∧ let m := 170 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 0, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_171 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 171 ∧ let m := 171 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 0, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_172 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 172 ∧ let m := 172 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 1, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_173 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 173 ∧ let m := 173 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 2, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_174 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 174 ∧ let m := 174 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 2, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_175 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 175 ∧ let m := 175 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 5, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_176 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 176 ∧ let m := 176 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨1, 5, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_177 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 177 ∧ let m := 177 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 0, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_178 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 178 ∧ let m := 178 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 1, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_179 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 179 ∧ let m := 179 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 0, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_180 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 180 ∧ let m := 180 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 1, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_181 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 181 ∧ let m := 181 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 5, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_182 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 182 ∧ let m := 182 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 2, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_183 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 183 ∧ let m := 183 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 5, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_184 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 184 ∧ let m := 184 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 3, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_185 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 185 ∧ let m := 185 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 0, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_186 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 186 ∧ let m := 186 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 1, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_187 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 187 ∧ let m := 187 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 5, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_188 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 188 ∧ let m := 188 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 2, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_189 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 189 ∧ let m := 189 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨0, 7, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
private theorem exists_190 :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ 190 ∧ let m := 190 - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  ⟨1, 7, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩

private theorem block_41_65 (n : ℕ) (hlo : 41 ≤ n) (hhi : n ≤ 65) :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ n ∧ let m := n - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  interval_cases n
  · exact exists_41
  · exact exists_42
  · exact exists_43
  · exact exists_44
  · exact exists_45
  · exact exists_46
  · exact exists_47
  · exact exists_48
  · exact exists_49
  · exact exists_50
  · exact exists_51
  · exact exists_52
  · exact exists_53
  · exact exists_54
  · exact exists_55
  · exact exists_56
  · exact exists_57
  · exact exists_58
  · exact exists_59
  · exact exists_60
  · exact exists_61
  · exact exists_62
  · exact exists_63
  · exact exists_64
  · exact exists_65
private theorem block_66_90 (n : ℕ) (hlo : 66 ≤ n) (hhi : n ≤ 90) :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ n ∧ let m := n - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  interval_cases n
  · exact exists_66
  · exact exists_67
  · exact exists_68
  · exact exists_69
  · exact exists_70
  · exact exists_71
  · exact exists_72
  · exact exists_73
  · exact exists_74
  · exact exists_75
  · exact exists_76
  · exact exists_77
  · exact exists_78
  · exact exists_79
  · exact exists_80
  · exact exists_81
  · exact exists_82
  · exact exists_83
  · exact exists_84
  · exact exists_85
  · exact exists_86
  · exact exists_87
  · exact exists_88
  · exact exists_89
  · exact exists_90
private theorem block_91_115 (n : ℕ) (hlo : 91 ≤ n) (hhi : n ≤ 115) :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ n ∧ let m := n - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  interval_cases n
  · exact exists_91
  · exact exists_92
  · exact exists_93
  · exact exists_94
  · exact exists_95
  · exact exists_96
  · exact exists_97
  · exact exists_98
  · exact exists_99
  · exact exists_100
  · exact exists_101
  · exact exists_102
  · exact exists_103
  · exact exists_104
  · exact exists_105
  · exact exists_106
  · exact exists_107
  · exact exists_108
  · exact exists_109
  · exact exists_110
  · exact exists_111
  · exact exists_112
  · exact exists_113
  · exact exists_114
  · exact exists_115
private theorem block_116_140 (n : ℕ) (hlo : 116 ≤ n) (hhi : n ≤ 140) :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ n ∧ let m := n - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  interval_cases n
  · exact exists_116
  · exact exists_117
  · exact exists_118
  · exact exists_119
  · exact exists_120
  · exact exists_121
  · exact exists_122
  · exact exists_123
  · exact exists_124
  · exact exists_125
  · exact exists_126
  · exact exists_127
  · exact exists_128
  · exact exists_129
  · exact exists_130
  · exact exists_131
  · exact exists_132
  · exact exists_133
  · exact exists_134
  · exact exists_135
  · exact exists_136
  · exact exists_137
  · exact exists_138
  · exact exists_139
  · exact exists_140
private theorem block_141_165 (n : ℕ) (hlo : 141 ≤ n) (hhi : n ≤ 165) :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ n ∧ let m := n - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  interval_cases n
  · exact exists_141
  · exact exists_142
  · exact exists_143
  · exact exists_144
  · exact exists_145
  · exact exists_146
  · exact exists_147
  · exact exists_148
  · exact exists_149
  · exact exists_150
  · exact exists_151
  · exact exists_152
  · exact exists_153
  · exact exists_154
  · exact exists_155
  · exact exists_156
  · exact exists_157
  · exact exists_158
  · exact exists_159
  · exact exists_160
  · exact exists_161
  · exact exists_162
  · exact exists_163
  · exact exists_164
  · exact exists_165
private theorem block_166_190 (n : ℕ) (hlo : 166 ≤ n) (hhi : n ≤ 190) :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ n ∧ let m := n - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  interval_cases n
  · exact exists_166
  · exact exists_167
  · exact exists_168
  · exact exists_169
  · exact exists_170
  · exact exists_171
  · exact exists_172
  · exact exists_173
  · exact exists_174
  · exact exists_175
  · exact exists_176
  · exact exists_177
  · exact exists_178
  · exact exists_179
  · exact exists_180
  · exact exists_181
  · exact exists_182
  · exact exists_183
  · exact exists_184
  · exact exists_185
  · exact exists_186
  · exact exists_187
  · exact exists_188
  · exact exists_189
  · exact exists_190

private theorem of_range (n : ℕ) (hlo : 41 ≤ n) (hN : n ≤ 190) :
    ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ n ∧ let m := n - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  rcases Nat.lt_or_ge n 66 with h66 | h66
  · exact block_41_65 n hlo (Nat.lt_succ_iff.mp h66)
  rcases Nat.lt_or_ge n 91 with h91 | h91
  · exact block_66_90 n h66 (Nat.lt_succ_iff.mp h91)
  rcases Nat.lt_or_ge n 116 with h116 | h116
  · exact block_91_115 n h91 (Nat.lt_succ_iff.mp h116)
  rcases Nat.lt_or_ge n 141 with h141 | h141
  · exact block_116_140 n h116 (Nat.lt_succ_iff.mp h141)
  rcases Nat.lt_or_ge n 166 with h166 | h166
  · exact block_141_165 n h141 (Nat.lt_succ_iff.mp h166)
  exact block_166_190 n h166 hN

def H1 : Prop := ∀ n : ℕ, 40 < n → n ≤ 190 → ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ n ∧ let m := n - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1))

def H2 : Prop := ∀ n : ℕ, 190 < n → ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ n ∧ let m := n - (2 ^ c + 2 ^ d); ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1))

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 41 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a303233_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 190
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a303233_R1_H2_R1_H2_R1
