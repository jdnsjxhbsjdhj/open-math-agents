import OMAReductions.R_Erdos647_erdos_647_variants_infinite_R1_H1_R1

namespace OMA.R_Erdos647_erdos_647_variants_infinite_R1_H1_R1_H2_R1

/-- Dickson's conjecture for the forms a*x - 1. At zero all forms are
units modulo every prime, so there is no local obstruction. -/
def H1 : Prop := ∀ N L : ℕ, ∃ x : ℕ, L < x ∧
    ∀ a : ℕ, 0 < a → a ≤ N → (a*x - 1).Prime

/-- Every proper divisor of a positive integer lies in its lower half. -/
def H2 : Prop := ∀ j : ℕ, 0 < j → j.properDivisors.card ≤ j / 2

theorem main : H1 → H2 → OMA.R_Erdos647_erdos_647_variants_infinite_R1_H1_R1.H2 := by
  intro primes half K
  let F := Nat.factorial (K+12)
  have hf : 0 < F := Nat.factorial_pos _
  obtain ⟨x, hx, hp⟩ := primes (2520*F) (K+13)
  have aux : ∀ j : ℕ, 0 < j → j ≤ K+12 →
      ∃ q : ℕ, q.Prime ∧ j < q ∧ 2520*(F*x) = j*(q+1) := by
    intro j hj hle
    have hd : j ∣ 2520*F := dvd_mul_of_dvd_right (Nat.dvd_factorial hj hle) _
    let a := 2520*F / j
    have ha : j*a = 2520*F := Nat.mul_div_cancel' hd
    have apos : 0 < a := Nat.div_pos (Nat.le_of_dvd (by omega) hd) hj
    have hax : x ≤ a*x := Nat.le_mul_of_pos_left x apos
    refine ⟨a*x-1, hp a apos (Nat.div_le_self _ _), by omega, ?_⟩
    rw [Nat.sub_add_cancel (by omega : 1 ≤ a*x), ← mul_assoc j, ha, mul_assoc]
  refine ⟨F*x, lt_of_lt_of_le (by omega : K < x) (Nat.le_mul_of_pos_left x hf), ?_, ?_⟩
  · intro j hj
    have hd : j ∣ 2520 ∧ 0 < j ∧ j ≤ 12 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    obtain ⟨q, hq, _, he⟩ := aux j hd.2.1 (by omega)
    have eq : 2520 / j * (F*x) = q+1 := by
      apply Nat.eq_of_mul_eq_mul_left hd.2.1
      rw [← mul_assoc, Nat.mul_div_cancel' hd.1, he]
    rwa [eq, Nat.add_sub_cancel]
  · intro j hj hjK _
    obtain ⟨q, hq, hjq, he⟩ := aux j hj (by omega)
    dsimp only
    rw [he, Nat.mul_add, mul_one, Nat.add_sub_cancel]
    let s := (j*q).primeFactors
    refine ⟨s.sup id, ?_⟩
    have hs : ∀ p ∈ s, p ≤ s.sup id := fun p h => Finset.le_sup (f := id) h
    have big : s.filter (s.sup id < ·) = ∅ := by
      exact Finset.filter_eq_empty_iff.mpr fun p h => Nat.not_lt.mpr (hs p h)
    have small : s.filter (· ≤ s.sup id) = s := Finset.filter_true_of_mem hs
    have hc : j.Coprime q := (hq.coprime_iff_not_dvd.mpr
      (fun h => (Nat.le_of_dvd hj h).not_gt hjq)).symm
    rw [big, small, Finset.sum_empty, pow_zero, mul_one]
    unfold s
    rw [← Nat.card_divisors (Nat.mul_ne_zero hj.ne' hq.ne_zero), hc.card_divisors_mul,
      hq.divisors, Finset.card_pair (Ne.symm hq.ne_one), ← Nat.insert_self_properDivisors hj.ne',
      Finset.card_insert_of_notMem Nat.self_notMem_properDivisors]
    have := half j hj
    omega

end OMA.R_Erdos647_erdos_647_variants_infinite_R1_H1_R1_H2_R1
