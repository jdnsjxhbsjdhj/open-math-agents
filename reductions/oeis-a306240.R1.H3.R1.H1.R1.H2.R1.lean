import OMAReductions.R_oeis_a306240_R1_H3_R1_H1_R1
import Mathlib

/-! Threshold split for H2 of oeis-a306240.R1.H3.R1.H1.R1 at n = 192 (cases in [43, 192]). -/

namespace OMA.R_oeis_a306240_R1_H3_R1_H1_R1_H2_R1

private lemma even_fac_one : ∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((1 : ℕ).factorization p) := by
  intro p _ _; simp

private lemma even_fac_sq (k : ℕ) : ∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((k ^ 2).factorization p) := by
  intro p _ _
  rw [Nat.factorization_pow]
  exact ⟨k.factorization p, by simp [two_mul]⟩

private lemma even_fac_prime_mod4_one {q : ℕ} (hq : q.Prime) (hq4 : q % 4 = 1) :
    ∀ p : ℕ, p.Prime → p % 4 = 3 → Even (q.factorization p) := by
  intro p _ hp4
  have hne : p ≠ q := by omega
  rw [hq.factorization, Finsupp.single_eq_of_ne hne]
  exact ⟨0, rfl⟩

private lemma even_fac_pp {a b : ℕ} (ha : a.Prime) (ha4 : a % 4 = 1) (hb : b.Prime) (hb4 : b % 4 = 1) (_hab : a ≠ b) :
    ∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((a * b).factorization p) := by
  intro p hp hp4
  rw [Nat.factorization_mul ha.ne_zero hb.ne_zero, Finsupp.add_apply]
  have h1 : (a.factorization p) = 0 := by
    rw [ha.factorization]; apply Finsupp.single_eq_of_ne; omega
  have h2 : (b.factorization p) = 0 := by
    rw [hb.factorization]; apply Finsupp.single_eq_of_ne; omega
  rw [h1, h2]; exact ⟨0, rfl⟩

private theorem exists_43 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 43 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (43 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 1, by norm_num, by norm_num, by rw [show 2 * (43 - (0^6 + 1^3)) + 1 = 5 * 17 by norm_num]; exact even_fac_pp (by norm_num : (5 : ℕ).Prime) (by norm_num) (by norm_num : (17 : ℕ).Prime) (by norm_num) (by norm_num)⟩
private theorem exists_44 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 44 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (44 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 0, by norm_num, by norm_num, by rw [show 2 * (44 - (0^6 + 0^3)) + 1 = 89 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (89 : ℕ).Prime) (by norm_num)⟩
private theorem exists_45 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 45 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (45 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 1, by norm_num, by norm_num, by rw [show 2 * (45 - (0^6 + 1^3)) + 1 = 89 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (89 : ℕ).Prime) (by norm_num)⟩
private theorem exists_46 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 46 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (46 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨1, 1, by norm_num, by norm_num, by rw [show 2 * (46 - (1^6 + 1^3)) + 1 = 89 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (89 : ℕ).Prime) (by norm_num)⟩
private theorem exists_47 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 47 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (47 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 3, by norm_num, by norm_num, by rw [show 2 * (47 - (0^6 + 3^3)) + 1 = 41 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (41 : ℕ).Prime) (by norm_num)⟩
private theorem exists_48 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 48 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (48 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 0, by norm_num, by norm_num, by rw [show 2 * (48 - (0^6 + 0^3)) + 1 = 97 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (97 : ℕ).Prime) (by norm_num)⟩
private theorem exists_49 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 49 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (49 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 1, by norm_num, by norm_num, by rw [show 2 * (49 - (0^6 + 1^3)) + 1 = 97 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (97 : ℕ).Prime) (by norm_num)⟩
private theorem exists_50 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 50 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (50 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 0, by norm_num, by norm_num, by rw [show 2 * (50 - (0^6 + 0^3)) + 1 = 101 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (101 : ℕ).Prime) (by norm_num)⟩
private theorem exists_51 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 51 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (51 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 1, by norm_num, by norm_num, by rw [show 2 * (51 - (0^6 + 1^3)) + 1 = 101 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (101 : ℕ).Prime) (by norm_num)⟩
private theorem exists_52 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 52 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (52 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 2, by norm_num, by norm_num, by rw [show 2 * (52 - (0^6 + 2^3)) + 1 = 89 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (89 : ℕ).Prime) (by norm_num)⟩
private theorem exists_53 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 53 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (53 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 3, by norm_num, by norm_num, by rw [show 2 * (53 - (0^6 + 3^3)) + 1 = 53 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (53 : ℕ).Prime) (by norm_num)⟩
private theorem exists_54 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 54 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (54 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 0, by norm_num, by norm_num, by rw [show 2 * (54 - (0^6 + 0^3)) + 1 = 109 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (109 : ℕ).Prime) (by norm_num)⟩
private theorem exists_55 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 55 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (55 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 1, by norm_num, by norm_num, by rw [show 2 * (55 - (0^6 + 1^3)) + 1 = 109 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (109 : ℕ).Prime) (by norm_num)⟩
private theorem exists_56 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 56 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (56 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 0, by norm_num, by norm_num, by rw [show 2 * (56 - (0^6 + 0^3)) + 1 = 113 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (113 : ℕ).Prime) (by norm_num)⟩
private theorem exists_57 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 57 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (57 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 1, by norm_num, by norm_num, by rw [show 2 * (57 - (0^6 + 1^3)) + 1 = 113 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (113 : ℕ).Prime) (by norm_num)⟩
private theorem exists_58 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 58 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (58 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 2, by norm_num, by norm_num, by rw [show 2 * (58 - (0^6 + 2^3)) + 1 = 101 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (101 : ℕ).Prime) (by norm_num)⟩
private theorem exists_59 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 59 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (59 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 3, by norm_num, by norm_num, by rw [show 2 * (59 - (0^6 + 3^3)) + 1 = 5 * 13 by norm_num]; exact even_fac_pp (by norm_num : (5 : ℕ).Prime) (by norm_num) (by norm_num : (13 : ℕ).Prime) (by norm_num) (by norm_num)⟩
private theorem exists_60 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 60 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (60 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 0, by norm_num, by norm_num, by rw [show 2 * (60 - (0^6 + 0^3)) + 1 = 11 ^ 2 by norm_num]; exact even_fac_sq 11⟩
private theorem exists_61 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 61 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (61 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 1, by norm_num, by norm_num, by rw [show 2 * (61 - (0^6 + 1^3)) + 1 = 11 ^ 2 by norm_num]; exact even_fac_sq 11⟩
private theorem exists_62 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 62 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (62 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 2, by norm_num, by norm_num, by rw [show 2 * (62 - (0^6 + 2^3)) + 1 = 109 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (109 : ℕ).Prime) (by norm_num)⟩
private theorem exists_63 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 63 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (63 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 3, by norm_num, by norm_num, by rw [show 2 * (63 - (0^6 + 3^3)) + 1 = 73 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (73 : ℕ).Prime) (by norm_num)⟩
private theorem exists_64 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 64 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (64 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 2, by norm_num, by norm_num, by rw [show 2 * (64 - (0^6 + 2^3)) + 1 = 113 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (113 : ℕ).Prime) (by norm_num)⟩
private theorem exists_65 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 65 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (65 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨1, 2, by norm_num, by norm_num, by rw [show 2 * (65 - (1^6 + 2^3)) + 1 = 113 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (113 : ℕ).Prime) (by norm_num)⟩
private theorem exists_66 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 66 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (66 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 4, by norm_num, by norm_num, by rw [show 2 * (66 - (0^6 + 4^3)) + 1 = 5 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (5 : ℕ).Prime) (by norm_num)⟩
private theorem exists_67 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 67 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (67 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 3, by norm_num, by norm_num, by rw [show 2 * (67 - (0^6 + 3^3)) + 1 = 9 ^ 2 by norm_num]; exact even_fac_sq 9⟩
private theorem exists_68 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 68 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (68 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 0, by norm_num, by norm_num, by rw [show 2 * (68 - (0^6 + 0^3)) + 1 = 137 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (137 : ℕ).Prime) (by norm_num)⟩
private theorem exists_69 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 69 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (69 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 1, by norm_num, by norm_num, by rw [show 2 * (69 - (0^6 + 1^3)) + 1 = 137 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (137 : ℕ).Prime) (by norm_num)⟩
private theorem exists_70 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 70 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (70 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 4, by norm_num, by norm_num, by rw [show 2 * (70 - (0^6 + 4^3)) + 1 = 13 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (13 : ℕ).Prime) (by norm_num)⟩
private theorem exists_71 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 71 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (71 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 3, by norm_num, by norm_num, by rw [show 2 * (71 - (0^6 + 3^3)) + 1 = 89 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (89 : ℕ).Prime) (by norm_num)⟩
private theorem exists_72 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 72 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (72 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 0, by norm_num, by norm_num, by rw [show 2 * (72 - (0^6 + 0^3)) + 1 = 5 * 29 by norm_num]; exact even_fac_pp (by norm_num : (5 : ℕ).Prime) (by norm_num) (by norm_num : (29 : ℕ).Prime) (by norm_num) (by norm_num)⟩
private theorem exists_73 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 73 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (73 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 1, by norm_num, by norm_num, by rw [show 2 * (73 - (0^6 + 1^3)) + 1 = 5 * 29 by norm_num]; exact even_fac_pp (by norm_num : (5 : ℕ).Prime) (by norm_num) (by norm_num : (29 : ℕ).Prime) (by norm_num) (by norm_num)⟩
private theorem exists_74 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 74 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (74 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 0, by norm_num, by norm_num, by rw [show 2 * (74 - (0^6 + 0^3)) + 1 = 149 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (149 : ℕ).Prime) (by norm_num)⟩
private theorem exists_75 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 75 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (75 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 1, by norm_num, by norm_num, by rw [show 2 * (75 - (0^6 + 1^3)) + 1 = 149 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (149 : ℕ).Prime) (by norm_num)⟩
private theorem exists_76 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 76 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (76 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 2, by norm_num, by norm_num, by rw [show 2 * (76 - (0^6 + 2^3)) + 1 = 137 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (137 : ℕ).Prime) (by norm_num)⟩
private theorem exists_77 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 77 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (77 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 3, by norm_num, by norm_num, by rw [show 2 * (77 - (0^6 + 3^3)) + 1 = 101 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (101 : ℕ).Prime) (by norm_num)⟩
private theorem exists_78 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 78 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (78 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 0, by norm_num, by norm_num, by rw [show 2 * (78 - (0^6 + 0^3)) + 1 = 157 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (157 : ℕ).Prime) (by norm_num)⟩
private theorem exists_79 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 79 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (79 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 1, by norm_num, by norm_num, by rw [show 2 * (79 - (0^6 + 1^3)) + 1 = 157 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (157 : ℕ).Prime) (by norm_num)⟩
private theorem exists_80 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 80 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (80 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 2, by norm_num, by norm_num, by rw [show 2 * (80 - (0^6 + 2^3)) + 1 = 5 * 29 by norm_num]; exact even_fac_pp (by norm_num : (5 : ℕ).Prime) (by norm_num) (by norm_num : (29 : ℕ).Prime) (by norm_num) (by norm_num)⟩
private theorem exists_81 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 81 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (81 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 3, by norm_num, by norm_num, by rw [show 2 * (81 - (0^6 + 3^3)) + 1 = 109 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (109 : ℕ).Prime) (by norm_num)⟩
private theorem exists_82 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 82 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (82 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 2, by norm_num, by norm_num, by rw [show 2 * (82 - (0^6 + 2^3)) + 1 = 149 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (149 : ℕ).Prime) (by norm_num)⟩
private theorem exists_83 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 83 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (83 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 3, by norm_num, by norm_num, by rw [show 2 * (83 - (0^6 + 3^3)) + 1 = 113 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (113 : ℕ).Prime) (by norm_num)⟩
private theorem exists_84 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 84 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (84 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 0, by norm_num, by norm_num, by rw [show 2 * (84 - (0^6 + 0^3)) + 1 = 13 ^ 2 by norm_num]; exact even_fac_sq 13⟩
private theorem exists_85 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 85 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (85 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 1, by norm_num, by norm_num, by rw [show 2 * (85 - (0^6 + 1^3)) + 1 = 13 ^ 2 by norm_num]; exact even_fac_sq 13⟩
private theorem exists_86 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 86 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (86 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 0, by norm_num, by norm_num, by rw [show 2 * (86 - (0^6 + 0^3)) + 1 = 173 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (173 : ℕ).Prime) (by norm_num)⟩
private theorem exists_87 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 87 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (87 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 1, by norm_num, by norm_num, by rw [show 2 * (87 - (0^6 + 1^3)) + 1 = 173 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (173 : ℕ).Prime) (by norm_num)⟩
private theorem exists_88 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 88 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (88 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 4, by norm_num, by norm_num, by rw [show 2 * (88 - (0^6 + 4^3)) + 1 = 7 ^ 2 by norm_num]; exact even_fac_sq 7⟩
private theorem exists_89 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 89 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (89 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨1, 4, by norm_num, by norm_num, by rw [show 2 * (89 - (1^6 + 4^3)) + 1 = 7 ^ 2 by norm_num]; exact even_fac_sq 7⟩
private theorem exists_90 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 90 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (90 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 0, by norm_num, by norm_num, by rw [show 2 * (90 - (0^6 + 0^3)) + 1 = 181 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (181 : ℕ).Prime) (by norm_num)⟩
private theorem exists_91 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 91 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (91 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 1, by norm_num, by norm_num, by rw [show 2 * (91 - (0^6 + 1^3)) + 1 = 181 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (181 : ℕ).Prime) (by norm_num)⟩
private theorem exists_92 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 92 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (92 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 0, by norm_num, by norm_num, by rw [show 2 * (92 - (0^6 + 0^3)) + 1 = 5 * 37 by norm_num]; exact even_fac_pp (by norm_num : (5 : ℕ).Prime) (by norm_num) (by norm_num : (37 : ℕ).Prime) (by norm_num) (by norm_num)⟩
private theorem exists_93 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 93 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (93 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 1, by norm_num, by norm_num, by rw [show 2 * (93 - (0^6 + 1^3)) + 1 = 5 * 37 by norm_num]; exact even_fac_pp (by norm_num : (5 : ℕ).Prime) (by norm_num) (by norm_num : (37 : ℕ).Prime) (by norm_num) (by norm_num)⟩
private theorem exists_94 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 94 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (94 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 2, by norm_num, by norm_num, by rw [show 2 * (94 - (0^6 + 2^3)) + 1 = 173 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (173 : ℕ).Prime) (by norm_num)⟩
private theorem exists_95 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 95 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (95 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 3, by norm_num, by norm_num, by rw [show 2 * (95 - (0^6 + 3^3)) + 1 = 137 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (137 : ℕ).Prime) (by norm_num)⟩
private theorem exists_96 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 96 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (96 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 0, by norm_num, by norm_num, by rw [show 2 * (96 - (0^6 + 0^3)) + 1 = 193 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (193 : ℕ).Prime) (by norm_num)⟩
private theorem exists_97 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 97 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (97 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 1, by norm_num, by norm_num, by rw [show 2 * (97 - (0^6 + 1^3)) + 1 = 193 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (193 : ℕ).Prime) (by norm_num)⟩
private theorem exists_98 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 98 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (98 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 0, by norm_num, by norm_num, by rw [show 2 * (98 - (0^6 + 0^3)) + 1 = 197 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (197 : ℕ).Prime) (by norm_num)⟩
private theorem exists_99 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 99 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (99 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 1, by norm_num, by norm_num, by rw [show 2 * (99 - (0^6 + 1^3)) + 1 = 197 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (197 : ℕ).Prime) (by norm_num)⟩
private theorem exists_100 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 100 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (100 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 2, by norm_num, by norm_num, by rw [show 2 * (100 - (0^6 + 2^3)) + 1 = 5 * 37 by norm_num]; exact even_fac_pp (by norm_num : (5 : ℕ).Prime) (by norm_num) (by norm_num : (37 : ℕ).Prime) (by norm_num) (by norm_num)⟩
private theorem exists_101 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 101 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (101 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 3, by norm_num, by norm_num, by rw [show 2 * (101 - (0^6 + 3^3)) + 1 = 149 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (149 : ℕ).Prime) (by norm_num)⟩
private theorem exists_102 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 102 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (102 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 0, by norm_num, by norm_num, by rw [show 2 * (102 - (0^6 + 0^3)) + 1 = 5 * 41 by norm_num]; exact even_fac_pp (by norm_num : (5 : ℕ).Prime) (by norm_num) (by norm_num : (41 : ℕ).Prime) (by norm_num) (by norm_num)⟩
private theorem exists_103 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 103 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (103 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 1, by norm_num, by norm_num, by rw [show 2 * (103 - (0^6 + 1^3)) + 1 = 5 * 41 by norm_num]; exact even_fac_pp (by norm_num : (5 : ℕ).Prime) (by norm_num) (by norm_num : (41 : ℕ).Prime) (by norm_num) (by norm_num)⟩
private theorem exists_104 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 104 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (104 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 2, by norm_num, by norm_num, by rw [show 2 * (104 - (0^6 + 2^3)) + 1 = 193 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (193 : ℕ).Prime) (by norm_num)⟩
private theorem exists_105 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 105 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (105 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 3, by norm_num, by norm_num, by rw [show 2 * (105 - (0^6 + 3^3)) + 1 = 157 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (157 : ℕ).Prime) (by norm_num)⟩
private theorem exists_106 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 106 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (106 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 2, by norm_num, by norm_num, by rw [show 2 * (106 - (0^6 + 2^3)) + 1 = 197 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (197 : ℕ).Prime) (by norm_num)⟩
private theorem exists_107 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 107 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (107 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨1, 2, by norm_num, by norm_num, by rw [show 2 * (107 - (1^6 + 2^3)) + 1 = 197 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (197 : ℕ).Prime) (by norm_num)⟩
private theorem exists_108 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 108 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (108 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 4, by norm_num, by norm_num, by rw [show 2 * (108 - (0^6 + 4^3)) + 1 = 89 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (89 : ℕ).Prime) (by norm_num)⟩
private theorem exists_109 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 109 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (109 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨1, 4, by norm_num, by norm_num, by rw [show 2 * (109 - (1^6 + 4^3)) + 1 = 89 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (89 : ℕ).Prime) (by norm_num)⟩
private theorem exists_110 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 110 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (110 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 0, by norm_num, by norm_num, by rw [show 2 * (110 - (0^6 + 0^3)) + 1 = 13 * 17 by norm_num]; exact even_fac_pp (by norm_num : (13 : ℕ).Prime) (by norm_num) (by norm_num : (17 : ℕ).Prime) (by norm_num) (by norm_num)⟩
private theorem exists_111 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 111 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (111 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 1, by norm_num, by norm_num, by rw [show 2 * (111 - (0^6 + 1^3)) + 1 = 13 * 17 by norm_num]; exact even_fac_pp (by norm_num : (13 : ℕ).Prime) (by norm_num) (by norm_num : (17 : ℕ).Prime) (by norm_num) (by norm_num)⟩
private theorem exists_112 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 112 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (112 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 0, by norm_num, by norm_num, by rw [show 2 * (112 - (0^6 + 0^3)) + 1 = 15 ^ 2 by norm_num]; exact even_fac_sq 15⟩
private theorem exists_113 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 113 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (113 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 1, by norm_num, by norm_num, by rw [show 2 * (113 - (0^6 + 1^3)) + 1 = 15 ^ 2 by norm_num]; exact even_fac_sq 15⟩
private theorem exists_114 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 114 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (114 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 0, by norm_num, by norm_num, by rw [show 2 * (114 - (0^6 + 0^3)) + 1 = 229 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (229 : ℕ).Prime) (by norm_num)⟩
private theorem exists_115 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 115 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (115 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 1, by norm_num, by norm_num, by rw [show 2 * (115 - (0^6 + 1^3)) + 1 = 229 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (229 : ℕ).Prime) (by norm_num)⟩
private theorem exists_116 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 116 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (116 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 0, by norm_num, by norm_num, by rw [show 2 * (116 - (0^6 + 0^3)) + 1 = 233 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (233 : ℕ).Prime) (by norm_num)⟩
private theorem exists_117 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 117 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (117 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 1, by norm_num, by norm_num, by rw [show 2 * (117 - (0^6 + 1^3)) + 1 = 233 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (233 : ℕ).Prime) (by norm_num)⟩
private theorem exists_118 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 118 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (118 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 2, by norm_num, by norm_num, by rw [show 2 * (118 - (0^6 + 2^3)) + 1 = 13 * 17 by norm_num]; exact even_fac_pp (by norm_num : (13 : ℕ).Prime) (by norm_num) (by norm_num : (17 : ℕ).Prime) (by norm_num) (by norm_num)⟩
private theorem exists_119 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 119 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (119 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 3, by norm_num, by norm_num, by rw [show 2 * (119 - (0^6 + 3^3)) + 1 = 5 * 37 by norm_num]; exact even_fac_pp (by norm_num : (5 : ℕ).Prime) (by norm_num) (by norm_num : (37 : ℕ).Prime) (by norm_num) (by norm_num)⟩
private theorem exists_120 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 120 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (120 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 0, by norm_num, by norm_num, by rw [show 2 * (120 - (0^6 + 0^3)) + 1 = 241 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (241 : ℕ).Prime) (by norm_num)⟩
private theorem exists_121 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 121 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (121 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 1, by norm_num, by norm_num, by rw [show 2 * (121 - (0^6 + 1^3)) + 1 = 241 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (241 : ℕ).Prime) (by norm_num)⟩
private theorem exists_122 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 122 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (122 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 2, by norm_num, by norm_num, by rw [show 2 * (122 - (0^6 + 2^3)) + 1 = 229 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (229 : ℕ).Prime) (by norm_num)⟩
private theorem exists_123 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 123 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (123 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 3, by norm_num, by norm_num, by rw [show 2 * (123 - (0^6 + 3^3)) + 1 = 193 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (193 : ℕ).Prime) (by norm_num)⟩
private theorem exists_124 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 124 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (124 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 2, by norm_num, by norm_num, by rw [show 2 * (124 - (0^6 + 2^3)) + 1 = 233 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (233 : ℕ).Prime) (by norm_num)⟩
private theorem exists_125 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 125 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (125 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 3, by norm_num, by norm_num, by rw [show 2 * (125 - (0^6 + 3^3)) + 1 = 197 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (197 : ℕ).Prime) (by norm_num)⟩
private theorem exists_126 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 126 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (126 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨1, 3, by norm_num, by norm_num, by rw [show 2 * (126 - (1^6 + 3^3)) + 1 = 197 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (197 : ℕ).Prime) (by norm_num)⟩
private theorem exists_127 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 127 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (127 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 5, by norm_num, by norm_num, by rw [show 2 * (127 - (0^6 + 5^3)) + 1 = 5 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (5 : ℕ).Prime) (by norm_num)⟩
private theorem exists_128 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 128 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (128 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 0, by norm_num, by norm_num, by rw [show 2 * (128 - (0^6 + 0^3)) + 1 = 257 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (257 : ℕ).Prime) (by norm_num)⟩
private theorem exists_129 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 129 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (129 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 1, by norm_num, by norm_num, by rw [show 2 * (129 - (0^6 + 1^3)) + 1 = 257 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (257 : ℕ).Prime) (by norm_num)⟩
private theorem exists_130 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 130 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (130 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨1, 1, by norm_num, by norm_num, by rw [show 2 * (130 - (1^6 + 1^3)) + 1 = 257 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (257 : ℕ).Prime) (by norm_num)⟩
private theorem exists_131 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 131 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (131 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 5, by norm_num, by norm_num, by rw [show 2 * (131 - (0^6 + 5^3)) + 1 = 13 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (13 : ℕ).Prime) (by norm_num)⟩
private theorem exists_132 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 132 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (132 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 0, by norm_num, by norm_num, by rw [show 2 * (132 - (0^6 + 0^3)) + 1 = 5 * 53 by norm_num]; exact even_fac_pp (by norm_num : (5 : ℕ).Prime) (by norm_num) (by norm_num : (53 : ℕ).Prime) (by norm_num) (by norm_num)⟩
private theorem exists_133 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 133 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (133 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 1, by norm_num, by norm_num, by rw [show 2 * (133 - (0^6 + 1^3)) + 1 = 5 * 53 by norm_num]; exact even_fac_pp (by norm_num : (5 : ℕ).Prime) (by norm_num) (by norm_num : (53 : ℕ).Prime) (by norm_num) (by norm_num)⟩
private theorem exists_134 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 134 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (134 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 0, by norm_num, by norm_num, by rw [show 2 * (134 - (0^6 + 0^3)) + 1 = 269 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (269 : ℕ).Prime) (by norm_num)⟩
private theorem exists_135 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 135 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (135 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 1, by norm_num, by norm_num, by rw [show 2 * (135 - (0^6 + 1^3)) + 1 = 269 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (269 : ℕ).Prime) (by norm_num)⟩
private theorem exists_136 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 136 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (136 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 2, by norm_num, by norm_num, by rw [show 2 * (136 - (0^6 + 2^3)) + 1 = 257 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (257 : ℕ).Prime) (by norm_num)⟩
private theorem exists_137 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 137 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (137 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 3, by norm_num, by norm_num, by rw [show 2 * (137 - (0^6 + 3^3)) + 1 = 13 * 17 by norm_num]; exact even_fac_pp (by norm_num : (13 : ℕ).Prime) (by norm_num) (by norm_num : (17 : ℕ).Prime) (by norm_num) (by norm_num)⟩
private theorem exists_138 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 138 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (138 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 0, by norm_num, by norm_num, by rw [show 2 * (138 - (0^6 + 0^3)) + 1 = 277 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (277 : ℕ).Prime) (by norm_num)⟩
private theorem exists_139 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 139 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (139 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 1, by norm_num, by norm_num, by rw [show 2 * (139 - (0^6 + 1^3)) + 1 = 277 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (277 : ℕ).Prime) (by norm_num)⟩
private theorem exists_140 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 140 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (140 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 0, by norm_num, by norm_num, by rw [show 2 * (140 - (0^6 + 0^3)) + 1 = 281 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (281 : ℕ).Prime) (by norm_num)⟩
private theorem exists_141 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 141 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (141 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 1, by norm_num, by norm_num, by rw [show 2 * (141 - (0^6 + 1^3)) + 1 = 281 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (281 : ℕ).Prime) (by norm_num)⟩
private theorem exists_142 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 142 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (142 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 2, by norm_num, by norm_num, by rw [show 2 * (142 - (0^6 + 2^3)) + 1 = 269 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (269 : ℕ).Prime) (by norm_num)⟩
private theorem exists_143 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 143 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (143 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 3, by norm_num, by norm_num, by rw [show 2 * (143 - (0^6 + 3^3)) + 1 = 233 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (233 : ℕ).Prime) (by norm_num)⟩
private theorem exists_144 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 144 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (144 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 0, by norm_num, by norm_num, by rw [show 2 * (144 - (0^6 + 0^3)) + 1 = 17 ^ 2 by norm_num]; exact even_fac_sq 17⟩
private theorem exists_145 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 145 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (145 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 1, by norm_num, by norm_num, by rw [show 2 * (145 - (0^6 + 1^3)) + 1 = 17 ^ 2 by norm_num]; exact even_fac_sq 17⟩
private theorem exists_146 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 146 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (146 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 0, by norm_num, by norm_num, by rw [show 2 * (146 - (0^6 + 0^3)) + 1 = 293 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (293 : ℕ).Prime) (by norm_num)⟩
private theorem exists_147 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 147 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (147 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 1, by norm_num, by norm_num, by rw [show 2 * (147 - (0^6 + 1^3)) + 1 = 293 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (293 : ℕ).Prime) (by norm_num)⟩
private theorem exists_148 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 148 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (148 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 2, by norm_num, by norm_num, by rw [show 2 * (148 - (0^6 + 2^3)) + 1 = 281 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (281 : ℕ).Prime) (by norm_num)⟩
private theorem exists_149 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 149 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (149 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 5, by norm_num, by norm_num, by rw [show 2 * (149 - (0^6 + 5^3)) + 1 = 7 ^ 2 by norm_num]; exact even_fac_sq 7⟩
private theorem exists_150 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 150 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (150 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 4, by norm_num, by norm_num, by rw [show 2 * (150 - (0^6 + 4^3)) + 1 = 173 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (173 : ℕ).Prime) (by norm_num)⟩
private theorem exists_151 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 151 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (151 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 5, by norm_num, by norm_num, by rw [show 2 * (151 - (0^6 + 5^3)) + 1 = 53 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (53 : ℕ).Prime) (by norm_num)⟩
private theorem exists_152 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 152 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (152 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 0, by norm_num, by norm_num, by rw [show 2 * (152 - (0^6 + 0^3)) + 1 = 5 * 61 by norm_num]; exact even_fac_pp (by norm_num : (5 : ℕ).Prime) (by norm_num) (by norm_num : (61 : ℕ).Prime) (by norm_num) (by norm_num)⟩
private theorem exists_153 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 153 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (153 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 1, by norm_num, by norm_num, by rw [show 2 * (153 - (0^6 + 1^3)) + 1 = 5 * 61 by norm_num]; exact even_fac_pp (by norm_num : (5 : ℕ).Prime) (by norm_num) (by norm_num : (61 : ℕ).Prime) (by norm_num) (by norm_num)⟩
private theorem exists_154 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 154 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (154 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 2, by norm_num, by norm_num, by rw [show 2 * (154 - (0^6 + 2^3)) + 1 = 293 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (293 : ℕ).Prime) (by norm_num)⟩
private theorem exists_155 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 155 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (155 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 3, by norm_num, by norm_num, by rw [show 2 * (155 - (0^6 + 3^3)) + 1 = 257 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (257 : ℕ).Prime) (by norm_num)⟩
private theorem exists_156 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 156 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (156 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 0, by norm_num, by norm_num, by rw [show 2 * (156 - (0^6 + 0^3)) + 1 = 313 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (313 : ℕ).Prime) (by norm_num)⟩
private theorem exists_157 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 157 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (157 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 1, by norm_num, by norm_num, by rw [show 2 * (157 - (0^6 + 1^3)) + 1 = 313 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (313 : ℕ).Prime) (by norm_num)⟩
private theorem exists_158 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 158 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (158 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 0, by norm_num, by norm_num, by rw [show 2 * (158 - (0^6 + 0^3)) + 1 = 317 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (317 : ℕ).Prime) (by norm_num)⟩
private theorem exists_159 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 159 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (159 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 1, by norm_num, by norm_num, by rw [show 2 * (159 - (0^6 + 1^3)) + 1 = 317 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (317 : ℕ).Prime) (by norm_num)⟩
private theorem exists_160 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 160 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (160 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 2, by norm_num, by norm_num, by rw [show 2 * (160 - (0^6 + 2^3)) + 1 = 5 * 61 by norm_num]; exact even_fac_pp (by norm_num : (5 : ℕ).Prime) (by norm_num) (by norm_num : (61 : ℕ).Prime) (by norm_num) (by norm_num)⟩
private theorem exists_161 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 161 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (161 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 3, by norm_num, by norm_num, by rw [show 2 * (161 - (0^6 + 3^3)) + 1 = 269 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (269 : ℕ).Prime) (by norm_num)⟩
private theorem exists_162 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 162 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (162 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 4, by norm_num, by norm_num, by rw [show 2 * (162 - (0^6 + 4^3)) + 1 = 197 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (197 : ℕ).Prime) (by norm_num)⟩
private theorem exists_163 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 163 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (163 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨1, 4, by norm_num, by norm_num, by rw [show 2 * (163 - (1^6 + 4^3)) + 1 = 197 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (197 : ℕ).Prime) (by norm_num)⟩
private theorem exists_164 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 164 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (164 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 2, by norm_num, by norm_num, by rw [show 2 * (164 - (0^6 + 2^3)) + 1 = 313 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (313 : ℕ).Prime) (by norm_num)⟩
private theorem exists_165 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 165 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (165 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 3, by norm_num, by norm_num, by rw [show 2 * (165 - (0^6 + 3^3)) + 1 = 277 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (277 : ℕ).Prime) (by norm_num)⟩
private theorem exists_166 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 166 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (166 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 2, by norm_num, by norm_num, by rw [show 2 * (166 - (0^6 + 2^3)) + 1 = 317 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (317 : ℕ).Prime) (by norm_num)⟩
private theorem exists_167 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 167 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (167 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 3, by norm_num, by norm_num, by rw [show 2 * (167 - (0^6 + 3^3)) + 1 = 281 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (281 : ℕ).Prime) (by norm_num)⟩
private theorem exists_168 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 168 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (168 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 0, by norm_num, by norm_num, by rw [show 2 * (168 - (0^6 + 0^3)) + 1 = 337 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (337 : ℕ).Prime) (by norm_num)⟩
private theorem exists_169 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 169 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (169 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 1, by norm_num, by norm_num, by rw [show 2 * (169 - (0^6 + 1^3)) + 1 = 337 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (337 : ℕ).Prime) (by norm_num)⟩
private theorem exists_170 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 170 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (170 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨1, 1, by norm_num, by norm_num, by rw [show 2 * (170 - (1^6 + 1^3)) + 1 = 337 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (337 : ℕ).Prime) (by norm_num)⟩
private theorem exists_171 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 171 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (171 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 3, by norm_num, by norm_num, by rw [show 2 * (171 - (0^6 + 3^3)) + 1 = 17 ^ 2 by norm_num]; exact even_fac_sq 17⟩
private theorem exists_172 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 172 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (172 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨1, 3, by norm_num, by norm_num, by rw [show 2 * (172 - (1^6 + 3^3)) + 1 = 17 ^ 2 by norm_num]; exact even_fac_sq 17⟩
private theorem exists_173 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 173 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (173 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 3, by norm_num, by norm_num, by rw [show 2 * (173 - (0^6 + 3^3)) + 1 = 293 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (293 : ℕ).Prime) (by norm_num)⟩
private theorem exists_174 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 174 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (174 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 0, by norm_num, by norm_num, by rw [show 2 * (174 - (0^6 + 0^3)) + 1 = 349 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (349 : ℕ).Prime) (by norm_num)⟩
private theorem exists_175 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 175 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (175 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 1, by norm_num, by norm_num, by rw [show 2 * (175 - (0^6 + 1^3)) + 1 = 349 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (349 : ℕ).Prime) (by norm_num)⟩
private theorem exists_176 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 176 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (176 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 0, by norm_num, by norm_num, by rw [show 2 * (176 - (0^6 + 0^3)) + 1 = 353 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (353 : ℕ).Prime) (by norm_num)⟩
private theorem exists_177 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 177 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (177 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 1, by norm_num, by norm_num, by rw [show 2 * (177 - (0^6 + 1^3)) + 1 = 353 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (353 : ℕ).Prime) (by norm_num)⟩
private theorem exists_178 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 178 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (178 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 4, by norm_num, by norm_num, by rw [show 2 * (178 - (0^6 + 4^3)) + 1 = 229 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (229 : ℕ).Prime) (by norm_num)⟩
private theorem exists_179 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 179 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (179 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 3, by norm_num, by norm_num, by rw [show 2 * (179 - (0^6 + 3^3)) + 1 = 5 * 61 by norm_num]; exact even_fac_pp (by norm_num : (5 : ℕ).Prime) (by norm_num) (by norm_num : (61 : ℕ).Prime) (by norm_num) (by norm_num)⟩
private theorem exists_180 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 180 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (180 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 0, by norm_num, by norm_num, by rw [show 2 * (180 - (0^6 + 0^3)) + 1 = 19 ^ 2 by norm_num]; exact even_fac_sq 19⟩
private theorem exists_181 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 181 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (181 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 1, by norm_num, by norm_num, by rw [show 2 * (181 - (0^6 + 1^3)) + 1 = 19 ^ 2 by norm_num]; exact even_fac_sq 19⟩
private theorem exists_182 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 182 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (182 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 0, by norm_num, by norm_num, by rw [show 2 * (182 - (0^6 + 0^3)) + 1 = 5 * 73 by norm_num]; exact even_fac_pp (by norm_num : (5 : ℕ).Prime) (by norm_num) (by norm_num : (73 : ℕ).Prime) (by norm_num) (by norm_num)⟩
private theorem exists_183 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 183 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (183 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 1, by norm_num, by norm_num, by rw [show 2 * (183 - (0^6 + 1^3)) + 1 = 5 * 73 by norm_num]; exact even_fac_pp (by norm_num : (5 : ℕ).Prime) (by norm_num) (by norm_num : (73 : ℕ).Prime) (by norm_num) (by norm_num)⟩
private theorem exists_184 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 184 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (184 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 2, by norm_num, by norm_num, by rw [show 2 * (184 - (0^6 + 2^3)) + 1 = 353 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (353 : ℕ).Prime) (by norm_num)⟩
private theorem exists_185 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 185 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (185 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 3, by norm_num, by norm_num, by rw [show 2 * (185 - (0^6 + 3^3)) + 1 = 317 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (317 : ℕ).Prime) (by norm_num)⟩
private theorem exists_186 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 186 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (186 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 0, by norm_num, by norm_num, by rw [show 2 * (186 - (0^6 + 0^3)) + 1 = 373 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (373 : ℕ).Prime) (by norm_num)⟩
private theorem exists_187 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 187 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (187 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 1, by norm_num, by norm_num, by rw [show 2 * (187 - (0^6 + 1^3)) + 1 = 373 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (373 : ℕ).Prime) (by norm_num)⟩
private theorem exists_188 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 188 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (188 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 0, by norm_num, by norm_num, by rw [show 2 * (188 - (0^6 + 0^3)) + 1 = 13 * 29 by norm_num]; exact even_fac_pp (by norm_num : (13 : ℕ).Prime) (by norm_num) (by norm_num : (29 : ℕ).Prime) (by norm_num) (by norm_num)⟩
private theorem exists_189 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 189 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (189 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 1, by norm_num, by norm_num, by rw [show 2 * (189 - (0^6 + 1^3)) + 1 = 13 * 29 by norm_num]; exact even_fac_pp (by norm_num : (13 : ℕ).Prime) (by norm_num) (by norm_num : (29 : ℕ).Prime) (by norm_num) (by norm_num)⟩
private theorem exists_190 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 190 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (190 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 2, by norm_num, by norm_num, by rw [show 2 * (190 - (0^6 + 2^3)) + 1 = 5 * 73 by norm_num]; exact even_fac_pp (by norm_num : (5 : ℕ).Prime) (by norm_num) (by norm_num : (73 : ℕ).Prime) (by norm_num) (by norm_num)⟩
private theorem exists_191 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 191 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (191 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨1, 2, by norm_num, by norm_num, by rw [show 2 * (191 - (1^6 + 2^3)) + 1 = 5 * 73 by norm_num]; exact even_fac_pp (by norm_num : (5 : ℕ).Prime) (by norm_num) (by norm_num : (73 : ℕ).Prime) (by norm_num) (by norm_num)⟩
private theorem exists_192 : ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ 192 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (192 - (x^6 + y^3)) + 1).factorization p)) :=
  ⟨0, 4, by norm_num, by norm_num, by rw [show 2 * (192 - (0^6 + 4^3)) + 1 = 257 by norm_num]; exact even_fac_prime_mod4_one (by norm_num : (257 : ℕ).Prime) (by norm_num)⟩

private theorem exists_block_43_67 (n : ℕ) (hlo : 43 ≤ n) (hhi : n ≤ 67) :
    ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ n ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (n - (x^6 + y^3)) + 1).factorization p)) := by
  interval_cases n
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
  · exact exists_66
  · exact exists_67
private theorem exists_block_68_92 (n : ℕ) (hlo : 68 ≤ n) (hhi : n ≤ 92) :
    ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ n ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (n - (x^6 + y^3)) + 1).factorization p)) := by
  interval_cases n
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
  · exact exists_91
  · exact exists_92
private theorem exists_block_93_117 (n : ℕ) (hlo : 93 ≤ n) (hhi : n ≤ 117) :
    ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ n ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (n - (x^6 + y^3)) + 1).factorization p)) := by
  interval_cases n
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
  · exact exists_116
  · exact exists_117
private theorem exists_block_118_142 (n : ℕ) (hlo : 118 ≤ n) (hhi : n ≤ 142) :
    ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ n ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (n - (x^6 + y^3)) + 1).factorization p)) := by
  interval_cases n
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
  · exact exists_141
  · exact exists_142
private theorem exists_block_143_167 (n : ℕ) (hlo : 143 ≤ n) (hhi : n ≤ 167) :
    ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ n ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (n - (x^6 + y^3)) + 1).factorization p)) := by
  interval_cases n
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
  · exact exists_166
  · exact exists_167
private theorem exists_block_168_192 (n : ℕ) (hlo : 168 ≤ n) (hhi : n ≤ 192) :
    ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ n ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (n - (x^6 + y^3)) + 1).factorization p)) := by
  interval_cases n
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
  · exact exists_191
  · exact exists_192

def H1 : Prop := ∀ n : ℕ, 42 < n → n ≤ 192 → ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ n ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (n - (x^6 + y^3)) + 1).factorization p))

def H2 : Prop := ∀ n : ℕ, 192 < n → ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ n ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (n - (x^6 + y^3)) + 1).factorization p))

theorem H1_holds : H1 := by
  intro n hlo hhi
  have h1 : 43 ≤ n := by omega
  rcases Nat.lt_or_ge n 68 with h68 | h68
  · exact exists_block_43_67 n h1 (Nat.lt_succ_iff.mp h68)
  rcases Nat.lt_or_ge n 93 with h93 | h93
  · exact exists_block_68_92 n h68 (Nat.lt_succ_iff.mp h93)
  rcases Nat.lt_or_ge n 118 with h118 | h118
  · exact exists_block_93_117 n h93 (Nat.lt_succ_iff.mp h118)
  rcases Nat.lt_or_ge n 143 with h143 | h143
  · exact exists_block_118_142 n h118 (Nat.lt_succ_iff.mp h143)
  rcases Nat.lt_or_ge n 168 with h168 | h168
  · exact exists_block_143_167 n h143 (Nat.lt_succ_iff.mp h168)
  exact exists_block_168_192 n h168 hhi

theorem main : H1 → H2 → OMA.R_oeis_a306240_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 192
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a306240_R1_H3_R1_H1_R1_H2_R1
