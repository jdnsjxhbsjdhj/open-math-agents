import OMAReductions.R_Erdos1029_erdos_1029_R3_H2_R1

namespace OMA.R_Erdos1029_erdos_1029_R3_H2_R1_H2_R1

open SimpleGraph

/-!
Write D(k) = R(k,k). The normalized squares D(k)^2 / 2^k must have
arbitrarily late increases if they are unbounded on every tail.
A one-sided persistence condition then gives growth at every later index.
The geometric mean comparison splits this diagonal gain between the two
half-steps without requiring any fixed amount of slack.
-/

/-- Unbounded normalized squares on each tail. This follows from the
classical Spencer lower bound D(k) ≥ c k 2^(k/2) for a fixed c > 0. -/
def H1 : Prop :=
  ∀ M N : ℕ, ∃ n : ℕ, N ≤ n ∧ M * 2 ^ n < classicalRamsey n n ^ 2

/-- Eventually the diagonal ratio cannot cross down through √2.
This would follow from eventual log-convexity of the diagonal sequence. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    2 * classicalRamsey n n ^ 2 ≤ classicalRamsey (n+1) (n+1) ^ 2 →
    2 * classicalRamsey (n+1) (n+1) ^ 2 ≤ classicalRamsey (n+2) (n+2) ^ 2

/-- Local log-supermodularity at the diagonal squares of the Ramsey table. -/
def H3 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    classicalRamsey (n+1) n ^ 2 ≤ classicalRamsey n n * classicalRamsey (n+1) (n+1)

lemma find_increase (h : H1) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧
      2 * classicalRamsey n n ^ 2 ≤ classicalRamsey (n+1) (n+1) ^ 2 := by
  by_contra! bad
  obtain ⟨m, hm, hgt⟩ := h (classicalRamsey N N ^ 2) N
  revert hgt
  apply not_lt_of_ge
  induction m, hm using Nat.le_induction with
  | base => exact Nat.le_mul_of_pos_right _ (by positivity)
  | succ n hn ih =>
    calc
      _ ≤ 2 * classicalRamsey n n ^ 2 := (bad n hn).le
      _ ≤ 2 * (classicalRamsey N N ^ 2 * 2 ^ n) := Nat.mul_le_mul_left 2 ih
      _ = _ := by rw [pow_succ]; ring

theorem main : H1 → H2 → H3 → OMA.R_Erdos1029_erdos_1029_R3_H2_R1.H2 := by
  rintro h ⟨N, step⟩ ⟨L, mid⟩
  obtain ⟨K, hK, start⟩ := find_increase h (max N L)
  obtain ⟨hn, hl⟩ := max_le_iff.mp hK
  refine ⟨K, fun k hk => ?_⟩
  have growth : 2 * classicalRamsey k k ^ 2 ≤ classicalRamsey (k+1) (k+1) ^ 2 := by
    induction k, hk using Nat.le_induction with
    | base => exact start
    | succ n hn' ih => exact step n (hn.trans hn') ih
  calc
    _ = 2 * (classicalRamsey (k+1) k ^ 2) ^ 2 := by ring
    _ ≤ 2 * (classicalRamsey k k * classicalRamsey (k+1) (k+1)) ^ 2 :=
      Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (mid k (hl.trans hk)) 2)
    _ = 2 * classicalRamsey k k ^ 2 * classicalRamsey (k+1) (k+1) ^ 2 := by ring
    _ ≤ classicalRamsey (k+1) (k+1) ^ 2 * classicalRamsey (k+1) (k+1) ^ 2 :=
      Nat.mul_le_mul_right _ growth
    _ = _ := by ring

end OMA.R_Erdos1029_erdos_1029_R3_H2_R1_H2_R1
