import OMAStatements.S_oeis_a126236
import Mathlib

open OMA.S_oeis_a126236

namespace A126236P

lemma step (m : ℕ) :
    (Nat.log 2 (m + 1) = Nat.log 2 m ∧ ∀ k, m + 1 ≠ 2 ^ (k + 1)) ∨
    (Nat.log 2 (m + 1) = Nat.log 2 m + 1 ∧ ∃ k, m + 1 = 2 ^ (k + 1)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · left
    refine ⟨by simp, fun k hk => ?_⟩
    have : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · have h1 : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 (by omega)
    have h2 : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
    by_cases h : m + 1 = 2 ^ (Nat.log 2 m + 1)
    · right
      refine ⟨?_, Nat.log 2 m, h⟩
      rw [h, Nat.log_pow (by norm_num)]
    · left
      have h3 : m + 1 < 2 ^ (Nat.log 2 m + 1) := by omega
      refine ⟨Nat.log_eq_of_pow_le_of_lt_pow (by omega) h3, fun k hk => ?_⟩
      have e1 : 2 ^ Nat.log 2 m < 2 ^ (k + 1) := by omega
      have e2 : 2 ^ (k + 1) < 2 ^ (Nat.log 2 m + 1) := by omega
      rw [pow_lt_pow_iff_right₀ (by norm_num)] at e1 e2
      omega

lemma three_mul_pow_ne_pow : ∀ j k : ℕ, 3 * 2 ^ j ≠ 2 ^ k
  | 0, 0 => by norm_num
  | 0, k + 1 => by rw [pow_succ, pow_zero]; omega
  | j + 1, 0 => by
    have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    rw [pow_succ, pow_zero]; omega
  | j + 1, k + 1 => by
    intro h
    rw [pow_succ, pow_succ] at h
    exact three_mul_pow_ne_pow j k (by omega)

lemma part2 (n : ℕ) (hn : 2 ≤ n) :
    (conjFormula n = conjFormula (n - 1) + 1 ↔ ∃ k : ℕ, n = 2 ^ k ∨ n = 3 * 2 ^ k) ∧
    (conjFormula n = conjFormula (n - 1) ∨ conjFormula n = conjFormula (n - 1) + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [conjFormula, Nat.add_sub_cancel]
  have hv : 2 * (m + 1) / 3 = 2 * m / 3 ∨ 2 * (m + 1) / 3 = 2 * m / 3 + 1 := by omega
  rcases step m with ⟨hA, nA⟩ | ⟨hA, k, hk⟩
  · rcases hv with hv | hv
    · rw [hA, hv]
      refine ⟨⟨fun h => by omega, ?_⟩, Or.inl rfl⟩
      rintro ⟨k, hk | hk⟩
      · rcases k with _ | k
        · rw [pow_zero] at hk; omega
        · exact absurd hk (nA k)
      · have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        omega
    · rcases step (2 * m / 3) with ⟨hB, nB⟩ | ⟨hB, j, hj⟩
      · rw [hA, hv, hB]
        refine ⟨⟨fun h => by omega, ?_⟩, Or.inl rfl⟩
        rintro ⟨k, hk | hk⟩
        · rcases k with _ | k
          · rw [pow_zero] at hk; omega
          · exact absurd hk (nA k)
        · exfalso
          apply nB k
          have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
          rw [pow_succ]
          omega
      · rw [hA, hv, hB]
        refine ⟨⟨fun _ => ⟨j, Or.inr ?_⟩, fun _ => by omega⟩, Or.inr (by omega)⟩
        rw [pow_succ] at hj
        omega
  · rcases hv with hv | hv
    · rw [hA, hv]
      exact ⟨⟨fun _ => ⟨k + 1, Or.inl hk⟩, fun _ => by omega⟩, Or.inr (by omega)⟩
    · rcases step (2 * m / 3) with ⟨hB, nB⟩ | ⟨hB, j, hj⟩
      · rw [hA, hv, hB]
        exact ⟨⟨fun _ => ⟨k + 1, Or.inl hk⟩, fun _ => by omega⟩, Or.inr (by omega)⟩
      · exfalso
        rw [pow_succ] at hj
        have h3 : m + 1 = 3 * 2 ^ j := by omega
        exact three_mul_pow_ne_pow j (k + 1) (by rw [← h3]; exact hk)

/-- Structural binary logarithm with fuel. -/
def lg : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, m => if m < 2 then 0 else lg f (m / 2) + 1

lemma lg_eq : ∀ f m : ℕ, m ≤ f → lg f m = Nat.log 2 m
  | 0, m, h => by
    obtain rfl : m = 0 := by omega
    simp [lg]
  | f + 1, m, h => by
    simp only [lg]
    split_ifs with hm
    · exact (Nat.log_of_lt hm).symm
    · have e : Nat.log 2 m = Nat.log 2 (m / 2) + 1 :=
        Nat.log_of_one_lt_of_le (by norm_num) (by omega : 2 ≤ m)
      rw [lg_eq f (m / 2) (by omega), e]

def check (n : ℕ) : Bool :=
  decide (n < 2) ||
    ((maxCodewordLength true n == lg n n + lg (2 * n / 3) (2 * n / 3)) &&
      (maxCodewordLength false n == lg n n + lg (2 * n / 3) (2 * n / 3)))

lemma check_all : (List.range 101).all check = true := by decide +kernel

lemma part1 (n : ℕ) (h2 : 2 ≤ n) (h : n ≤ 100) :
    maxCodewordLength true n = conjFormula n ∧ maxCodewordLength false n = conjFormula n := by
  have hc := List.all_eq_true.1 check_all n (List.mem_range.2 (by omega))
  have hn2 : decide (n < 2) = false := by rw [decide_eq_false_iff_not]; omega
  simp only [check, hn2, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hc
  rw [lg_eq n n le_rfl, lg_eq (2 * n / 3) (2 * n / 3) le_rfl] at hc
  exact hc

end A126236P

theorem OMA.solution : type_of% @OMA.S_oeis_a126236.main :=
  ⟨fun n h2 h => A126236P.part1 n h2 h, fun n hn => A126236P.part2 n hn⟩
