import OMAReductions.R_Erdos1052_erdos_1052_R26

namespace OMA.R_Erdos1052_erdos_1052_R26_H2_R1

open Finset

/-- At most D distinct prime divisors lie below D. -/
def H1 : Prop :=
  ∀ m D : ℕ, 0 < m → D ^ (m.primeFactors.card - D) ≤ m

theorem prime_count : H1 := by
  intro m D hm
  let S := m.primeFactors.filter (fun p => D ≤ p)
  have small : (m.primeFactors.filter (fun p => ¬ D ≤ p)).card ≤ D := by
    exact (card_le_card (show m.primeFactors.filter (fun p => ¬ D ≤ p) ⊆ range D from
      fun p hp => mem_range.mpr (lt_of_not_ge (mem_filter.mp hp).2))).trans (card_range D).le
  have count : m.primeFactors.card - D ≤ S.card := by
    unfold S
    have := card_filter_add_card_filter_not (s := m.primeFactors) (fun p => D ≤ p)
    omega
  by_cases hD : D = 0
  · subst D
    cases m.primeFactors.card <;> simp <;> omega
  calc
    _ ≤ D ^ S.card := Nat.pow_le_pow_right (by omega) count
    _ = ∏ _p ∈ S, D := (prod_const _).symm
    _ ≤ ∏ p ∈ S, p := prod_le_prod' fun p hp => (mem_filter.mp hp).2
    _ ≤ m := Nat.le_of_dvd hm ((prod_dvd_prod_of_subset _ _ _
      (filter_subset (fun p => D ≤ p) m.primeFactors)).trans (Nat.prod_primeFactors_dvd m))

/-- Bounded average two-adic contribution per odd prime divisor. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n m : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ padicValNat 2 n → 2 ^ padicValNat 2 n * m = n → Odd m →
    padicValNat 2 n ≤ C * m.primeFactors.card

/-- The bridge quotient grows at most polynomially in the two-part. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ padicValNat 2 n →
    2 ^ padicValNat 2 n * ((1 + 2 ^ padicValNat 2 n) * q) = n →
    Odd q → q ≤ 2 ^ (B * padicValNat 2 n)

/-- Together the estimates give an exponential upper bound in the number
of odd primes. The lower bound with twice the exponential rate caps that count. -/
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R26.H2 := by
  rintro lower ⟨C, avg⟩ ⟨B, growth⟩
  let L := (2 + B) * C + 1
  let D := 2 ^ (2 * L)
  refine ⟨C * (2 * D), ?_⟩
  intro n m q hn ha _ split oddm _ hq oddq bridge _ _ _
  let a := padicValNat 2 n
  let k := m.primeFactors.card
  have ac : a ≤ C * k := avg n m hn ha split oddm
  have qb : q ≤ 2 ^ (B * a) := growth n q hn ha (by rw [bridge, split]) oddq
  have mp : 0 < m := by rw [← bridge]; positivity
  have fa : 1 + 2 ^ a ≤ 2 ^ (2 * a) := by
    have h : 0 < 2 ^ a := by positivity
    have h' : a + 1 ≤ 2 * a := by unfold a; omega
    exact le_trans (by rw [pow_succ]; omega : 1 + 2 ^ a ≤ 2 ^ (a + 1))
      (Nat.pow_le_pow_right (by decide) h')
  have bound : 2 ^ (2 * L * (k - D)) ≤ 2 ^ (L * k) := by
    calc
      _ = D ^ (k - D) := pow_mul _ _ _
      _ ≤ m := lower m D mp
      _ = (1 + 2 ^ a) * q := bridge.symm
      _ ≤ 2 ^ (2 * a) * 2 ^ (B * a) := Nat.mul_le_mul fa qb
      _ ≤ 2 ^ (L * k) := by
        rw [← pow_add, ← add_mul]
        apply Nat.pow_le_pow_right (by decide)
        exact (Nat.mul_le_mul_left (2 + B) ac).trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right k (Nat.le_succ _))
  have e := (pow_le_pow_iff_right₀ (by decide : (1 : ℕ) < 2)).mp bound
  rw [mul_comm 2 L, mul_assoc] at e
  have t := Nat.le_of_mul_le_mul_left e (by unfold L; omega : 0 < L)
  exact ac.trans (Nat.mul_le_mul_left C (by omega))

end OMA.R_Erdos1052_erdos_1052_R26_H2_R1
