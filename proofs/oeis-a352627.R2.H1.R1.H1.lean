-- Credit: @ordinarybob
import OMAReductions.R_oeis_a352627_R2_H1_R1
import Mathlib

namespace OMA.P_oeis_a352627_R2_H1_R1_H1

open Nat

lemma legendreSym_neg_two_eq_neg_one {p : ℕ} [Fact p.Prime]
    (hp8 : p % 8 = 5 ∨ p % 8 = 7) :
    legendreSym p (-2) = -1 := by
  have hp2 : p ≠ 2 := by omega
  have hmul : legendreSym p (-2) = legendreSym p (-1) * legendreSym p 2 := by
    rw [show (-2 : ℤ) = (-1) * 2 by norm_num, legendreSym.mul]
  rw [hmul, legendreSym.at_neg_one hp2, legendreSym.at_two hp2]
  have hp4 : (p : ZMod 4) = ((p % 4 : ℕ) : ZMod 4) := by
    rw [ZMod.natCast_mod]
  have hp8z : (p : ZMod 8) = ((p % 8 : ℕ) : ZMod 8) := by
    rw [ZMod.natCast_mod]
  rcases hp8 with h5 | h7
  · have h4 : p % 4 = 1 := by omega
    rw [hp4, h4, hp8z, h5]
    decide
  · have h4 : p % 4 = 3 := by omega
    rw [hp4, h4, hp8z, h7]
    decide

lemma dvd_of_dvd_sq_add_two_mul_sq {p a b : ℕ} (hp : p.Prime)
    (hp8 : p % 8 = 5 ∨ p % 8 = 7) (hdvd : p ∣ a ^ 2 + 2 * b ^ 2) :
    p ∣ a ∧ p ∣ b := by
  have : Fact p.Prime := ⟨hp⟩
  have hzero : ((a : ZMod p) ^ 2 + 2 * (b : ZMod p) ^ 2) = 0 := by
    have h := (ZMod.natCast_eq_zero_iff (a ^ 2 + 2 * b ^ 2) p).mpr hdvd
    push_cast at h
    exact h
  have hpb : p ∣ b := by
    by_contra hnb
    have hb0 : (b : ZMod p) ≠ 0 := by
      intro hb0
      exact hnb ((ZMod.natCast_eq_zero_iff b p).mp hb0)
    have hsq : IsSquare ((-2 : ℤ) : ZMod p) := by
      refine ⟨(a : ZMod p) * (b : ZMod p)⁻¹, ?_⟩
      have h1 : (a : ZMod p) ^ 2 = -2 * (b : ZMod p) ^ 2 := by
        linear_combination hzero
      have h2 : ((a : ZMod p) * (b : ZMod p)⁻¹) * ((a : ZMod p) * (b : ZMod p)⁻¹) =
          (a : ZMod p) ^ 2 * ((b : ZMod p) ^ 2)⁻¹ := by
        ring
      rw [h2, h1, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hb0), mul_one]
      push_cast
      rfl
    have hleg : legendreSym p (-2) = -1 := legendreSym_neg_two_eq_neg_one hp8
    have hnsq : ¬ IsSquare ((-2 : ℤ) : ZMod p) := (legendreSym.eq_neg_one_iff p).mp hleg
    exact hnsq hsq
  have hpa : p ∣ a := by
    have h2b : p ∣ 2 * b ^ 2 := dvd_mul_of_dvd_right (dvd_pow hpb (by norm_num)) 2
    have ha2 : p ∣ a ^ 2 := (Nat.dvd_add_left h2b).mp hdvd
    exact hp.dvd_of_dvd_pow ha2
  exact ⟨hpa, hpb⟩

lemma even_padicValNat_of_sq_add_two_mul_sq {p : ℕ} (hp : p.Prime)
    (hp8 : p % 8 = 5 ∨ p % 8 = 7) :
    ∀ m a b : ℕ, a ^ 2 + 2 * b ^ 2 = m → Even (padicValNat p m) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro a b hab
    have : Fact p.Prime := ⟨hp⟩
    by_cases hm0 : m = 0
    · subst hm0
      simp
    · by_cases hdvd : p ∣ m
      · have hdv : p ∣ a ^ 2 + 2 * b ^ 2 := hab.symm ▸ hdvd
        obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ := dvd_of_dvd_sq_add_two_mul_sq hp hp8 hdv
        set m' := a' ^ 2 + 2 * b' ^ 2
        have hm_eq : m = p ^ 2 * m' := by
          rw [← hab]
          dsimp [m']
          ring
        have hm'0 : m' ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at hm_eq
          exact hm0 hm_eq
        have hp1 : 1 < p ^ 2 := by
          have := hp.two_le
          nlinarith
        have hm'_lt : m' < m := by
          rw [hm_eq]
          nlinarith [Nat.pos_of_ne_zero hm'0]
        have hev' : Even (padicValNat p m') := ih m' hm'_lt a' b' rfl
        rw [hm_eq, padicValNat.mul (pow_ne_zero 2 hp.ne_zero) hm'0, padicValNat.prime_pow]
        obtain ⟨r, hr⟩ := hev'
        exact ⟨r + 1, by omega⟩
      · rw [padicValNat.eq_zero_of_not_dvd hdvd]
        exact ⟨0, rfl⟩

def checkFrom : ℕ → List (ℕ × ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | n, (a, b, c, d) :: rest =>
    (a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 == n) && checkFrom (n + 4) rest

lemma checkFrom_getD : ∀ (l : List (ℕ × ℕ × ℕ × ℕ)) (base k : ℕ),
    k < l.length → checkFrom base l = true →
    let w := l.getD k (0, 0, 0, 0)
    w.1 ^ 2 + 2 * w.2.1 ^ 2 + w.2.2.1 ^ 4 + 4 * w.2.2.2 ^ 4 + w.2.2.1 ^ 2 * w.2.2.2 ^ 2 =
      base + 4 * k
  | [], _, _, hlt, _ => by simp at hlt
  | (a, b, c, d) :: rest, base, 0, _, h => by
    simp only [checkFrom, Bool.and_eq_true, beq_iff_eq] at h
    simpa using h.1
  | _ :: rest, base, k + 1, hlt, h => by
    simp only [checkFrom, Bool.and_eq_true] at h
    have ih := checkFrom_getD rest (base + 4) k (by simpa using hlt) h.2
    simpa [List.getD, show base + 4 + 4 * k = base + 4 * (k + 1) by omega] using ih

def w0 : List (ℕ × ℕ × ℕ × ℕ) := [
  (917, 282, 0, 2),
  (959, 200, 0, 3),
  (1000, 2, 1, 0),
  (351, 662, 0, 3),
  (729, 484, 0, 2),
  (893, 318, 0, 3),
  (437, 636, 0, 2),
  (994, 74, 1, 4),
  (625, 552, 0, 0),
  (625, 552, 0, 1),
  (721, 490, 0, 0),
  (721, 490, 0, 1),
  (999, 32, 0, 0),
  (999, 32, 0, 1),
  (985, 122, 0, 2),
  (827, 396, 0, 5),
  (991, 80, 0, 6),
  (991, 88, 0, 5),
  (749, 468, 0, 4),
  (991, 94, 0, 3),
  (359, 660, 0, 0),
  (359, 660, 0, 1),
  (983, 130, 0, 0),
  (983, 130, 0, 1),
  (625, 552, 0, 2),
  (993, 76, 0, 5),
  (721, 490, 0, 2),
  (803, 420, 0, 5),
  (999, 32, 0, 2),
  (845, 378, 0, 3),
  (57, 706, 0, 0),
  (57, 706, 0, 1),
  (1000, 8, 1, 0),
  (747, 470, 0, 3),
  (883, 332, 0, 0),
  (883, 332, 0, 1),
  (359, 660, 0, 2),
  (995, 70, 0, 3),
  (983, 130, 0, 2),
  (978, 146, 1, 4),
  (993, 84, 0, 0),
  (993, 84, 0, 1),
  (990, 100, 1, 2),
  (707, 500, 0, 3),
  (999, 24, 0, 4),
  (691, 510, 0, 5),
  (57, 706, 0, 2),
  (917, 280, 0, 5),
  (639, 544, 0, 0),
  (639, 544, 0, 1)
]
theorem check_w0 : checkFrom 1000001 w0 = true := by decide +kernel
theorem len_w0 : w0.length = 50 := by decide +kernel

def w1 : List (ℕ × ℕ × ℕ × ℕ) := [
  (883, 332, 0, 2),
  (141, 700, 0, 3),
  (995, 50, 0, 6),
  (967, 180, 0, 3),
  (949, 204, 0, 8),
  (923, 272, 0, 3),
  (955, 210, 0, 0),
  (955, 210, 0, 1),
  (989, 92, 0, 6),
  (979, 144, 0, 3),
  (903, 304, 0, 0),
  (903, 304, 0, 1),
  (121, 702, 0, 0),
  (121, 702, 0, 1),
  (907, 298, 0, 0),
  (907, 298, 0, 1),
  (963, 184, 0, 6),
  (801, 422, 0, 5),
  (889, 324, 0, 0),
  (889, 324, 0, 1),
  (997, 56, 0, 0),
  (997, 56, 0, 1),
  (783, 440, 0, 0),
  (783, 440, 0, 1),
  (995, 68, 0, 4),
  (465, 626, 0, 3),
  (903, 304, 0, 2),
  (850, 372, 1, 4),
  (999, 34, 0, 0),
  (999, 34, 0, 1),
  (907, 298, 0, 2),
  (944, 228, 1, 6),
  (929, 262, 0, 0),
  (929, 262, 0, 1),
  (889, 324, 0, 2),
  (963, 178, 0, 7),
  (997, 56, 0, 2),
  (990, 98, 1, 4),
  (961, 196, 0, 0),
  (961, 196, 0, 1),
  (687, 514, 0, 0),
  (687, 514, 0, 1),
  (916, 284, 1, 0),
  (999, 32, 0, 3),
  (999, 34, 0, 2),
  (997, 44, 0, 5),
  (501, 610, 0, 6),
  (831, 392, 0, 5),
  (995, 72, 0, 0),
  (995, 72, 0, 1)
]
theorem check_w1 : checkFrom 1000201 w1 = true := by decide +kernel
theorem len_w1 : w1.length = 50 := by decide +kernel

def w2 : List (ℕ × ℕ × ℕ × ℕ) := [
  (899, 310, 0, 0),
  (899, 310, 0, 1),
  (681, 518, 0, 0),
  (681, 518, 0, 1),
  (965, 186, 0, 0),
  (965, 186, 0, 1),
  (815, 410, 0, 0),
  (815, 410, 0, 1),
  (819, 406, 0, 0),
  (819, 406, 0, 1),
  (997, 52, 0, 4),
  (57, 706, 0, 3),
  (981, 138, 0, 0),
  (981, 138, 0, 1),
  (813, 412, 0, 0),
  (813, 412, 0, 1),
  (899, 310, 0, 2),
  (510, 608, 1, 4),
  (821, 404, 0, 0),
  (821, 404, 0, 1),
  (965, 186, 0, 2),
  (993, 84, 0, 3),
  (815, 410, 0, 2),
  (751, 462, 0, 7),
  (819, 406, 0, 2),
  (999, 0, 0, 5),
  (761, 450, 0, 8),
  (999, 2, 0, 5),
  (991, 96, 0, 0),
  (991, 96, 0, 1),
  (973, 164, 0, 0),
  (973, 164, 0, 1),
  (999, 1, 1, 5),
  (999, 4, 0, 5),
  (823, 402, 0, 0),
  (823, 402, 0, 1),
  (933, 254, 0, 4),
  (955, 210, 0, 3),
  (975, 158, 0, 0),
  (975, 158, 0, 1),
  (947, 222, 0, 6),
  (903, 304, 0, 3),
  (975, 158, 2, 0),
  (121, 702, 0, 3),
  (207, 692, 0, 0),
  (207, 692, 0, 1),
  (973, 164, 0, 2),
  (959, 198, 0, 5),
  (999, 36, 0, 0),
  (999, 36, 0, 1)
]
theorem check_w2 : checkFrom 1000401 w2 = true := by decide +kernel
theorem len_w2 : w2.length = 50 := by decide +kernel

def w3 : List (ℕ × ℕ × ℕ × ℕ) := [
  (823, 402, 0, 2),
  (997, 56, 0, 3),
  (401, 648, 0, 0),
  (401, 648, 0, 1),
  (755, 464, 0, 0),
  (755, 464, 0, 1),
  (825, 400, 0, 0),
  (825, 400, 0, 1),
  (887, 327, 1, 1),
  (999, 34, 0, 3),
  (971, 170, 0, 0),
  (971, 170, 0, 1),
  (1000, 18, 1, 0),
  (929, 262, 0, 3),
  (999, 36, 0, 2),
  (797, 426, 0, 5),
  (837, 384, 0, 6),
  (220, 690, 1, 2),
  (945, 232, 0, 0),
  (945, 232, 0, 1),
  (941, 240, 0, 0),
  (941, 240, 0, 1),
  (781, 442, 0, 0),
  (781, 442, 0, 1),
  (807, 418, 0, 0),
  (807, 418, 0, 1),
  (971, 170, 0, 2),
  (819, 406, 4, 1),
  (351, 662, 0, 4),
  (995, 72, 0, 3),
  (957, 206, 0, 0),
  (957, 206, 0, 1),
  (996, 66, 1, 0),
  (681, 518, 0, 3),
  (997, 58, 0, 0),
  (997, 58, 0, 1),
  (941, 240, 0, 2),
  (815, 410, 0, 3),
  (781, 442, 0, 2),
  (819, 406, 0, 3),
  (807, 418, 0, 2),
  (981, 120, 0, 7),
  (435, 637, 1, 1),
  (981, 138, 0, 3),
  (947, 228, 0, 0),
  (947, 228, 0, 1),
  (957, 206, 0, 2),
  (999, 12, 0, 5),
  (939, 244, 0, 0),
  (939, 244, 0, 1)
]
theorem check_w3 : checkFrom 1000601 w3 = true := by decide +kernel
theorem len_w3 : w3.length = 50 := by decide +kernel

def w4 : List (ℕ × ℕ × ℕ × ℕ) := [
  (997, 58, 0, 2),
  (799, 420, 0, 7),
  (975, 150, 0, 6),
  (835, 388, 0, 5),
  (915, 286, 0, 0),
  (915, 286, 0, 1),
  (805, 420, 0, 0),
  (805, 420, 0, 1),
  (747, 470, 0, 4),
  (991, 96, 0, 3),
  (993, 86, 0, 0),
  (993, 86, 0, 1),
  (871, 348, 0, 0),
  (871, 348, 0, 1),
  (939, 244, 0, 2),
  (823, 402, 0, 3),
  (997, 54, 0, 4),
  (987, 110, 0, 5),
  (829, 396, 0, 0),
  (829, 396, 0, 1),
  (915, 286, 0, 2),
  (941, 230, 0, 7),
  (999, 38, 0, 0),
  (999, 38, 0, 1),
  (895, 312, 0, 6),
  (207, 692, 0, 3),
  (993, 86, 0, 2),
  (641, 542, 0, 5),
  (969, 176, 0, 0),
  (969, 176, 0, 1),
  (727, 486, 0, 0),
  (727, 486, 0, 1),
  (931, 259, 1, 1),
  (401, 648, 0, 3),
  (829, 396, 0, 2),
  (755, 464, 0, 3),
  (731, 483, 1, 1),
  (825, 400, 0, 3),
  (949, 224, 0, 0),
  (949, 224, 0, 1),
  (917, 282, 0, 4),
  (971, 170, 0, 3),
  (851, 372, 0, 0),
  (851, 372, 0, 1),
  (995, 74, 0, 0),
  (995, 74, 0, 1),
  (727, 486, 0, 2),
  (990, 102, 3, 0),
  (859, 362, 0, 4),
  (945, 232, 0, 3)
]
theorem check_w4 : checkFrom 1000801 w4 = true := by decide +kernel
theorem len_w4 : w4.length = 50 := by decide +kernel


lemma exists_of_eq {n a b c d : ℕ}
    (heq : a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = n) :
    ∃ c d : ℕ, c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 ≤ n ∧
      (∀ p ∈ (n - (c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2)).primeFactors,
        p % 8 = 5 ∨ p % 8 = 7 →
        Even (padicValNat p (n - (c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2)))) := by
  refine ⟨c, d, by omega, fun p hp_mem hp8 => ?_⟩
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hsub : n - (c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2) = a ^ 2 + 2 * b ^ 2 := by omega
  rw [hsub]
  exact even_padicValNat_of_sq_add_two_mul_sq hp hp8 (a ^ 2 + 2 * b ^ 2) a b rfl

theorem h1_proof : OMA.R_oeis_a352627_R2_H1_R1.H1 := by
  intro n hlo hhi hmod _ _
  set k := (n - 1000001) / 4
  have hk : k < 250 := by omega
  by_cases h0 : k < 50
  · have h := checkFrom_getD w0 1000001 k (by rw [len_w0]; exact h0) check_w0
    exact exists_of_eq (by rw [h]; omega)
  · by_cases h1 : k < 100
    · have h := checkFrom_getD w1 1000201 (k - 50) (by rw [len_w1]; omega) check_w1
      exact exists_of_eq (by rw [h]; omega)
    · by_cases h2 : k < 150
      · have h := checkFrom_getD w2 1000401 (k - 100) (by rw [len_w2]; omega) check_w2
        exact exists_of_eq (by rw [h]; omega)
      · by_cases h3 : k < 200
        · have h := checkFrom_getD w3 1000601 (k - 150) (by rw [len_w3]; omega) check_w3
          exact exists_of_eq (by rw [h]; omega)
        · have h := checkFrom_getD w4 1000801 (k - 200) (by rw [len_w4]; omega) check_w4
          exact exists_of_eq (by rw [h]; omega)

end OMA.P_oeis_a352627_R2_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a352627_R2_H1_R1.H1 :=
  OMA.P_oeis_a352627_R2_H1_R1_H1.h1_proof
