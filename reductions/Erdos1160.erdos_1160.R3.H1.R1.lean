import OMAReductions.R_Erdos1160_erdos_1160_R3

namespace OMA.R_Erdos1160_erdos_1160_R3_H1_R1

open Erdos1160

/-- Adjacent powers. A route to this inequality is to take the direct product
with a cyclic group of order two and use finite group cancellation. -/
def H1 : Prop :=
  ∀ k : ℕ, g (2 ^ k) ≤ g (2 ^ (k + 1))

/-- The odd-order range of Pantelidakis, at the first admissible exponent. -/
def H2 : Prop :=
  ∀ q : ℕ, Odd q → 1 < q → g q ≤ g (2 ^ max 3619 (Nat.clog 2 q))

/-- Mixed orders. The odd part determines the extra exponents needed beyond
the two-adic valuation, subject to the lower cutoff. -/
def H3 : Prop :=
  ∀ a q : ℕ, 0 < a → Odd q → 1 < q →
    g (2 ^ a * q) ≤ g (2 ^ max 3619 (a + Nat.clog 2 q))

theorem main : H1 → H2 → H3 → OMA.R_Erdos1160_erdos_1160_R3.H1 := by
  intro hstep hodd hmixed n m hm hn hnm
  have mono : Monotone (fun k : ℕ => g (2 ^ k)) :=
    monotone_nat_of_le_succ hstep
  obtain ⟨a, q, hq, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have hqpos : 0 < q := Nat.pos_of_ne_zero (by
    intro he
    simp [he] at hn)
  have ha : a ≤ m := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    exact le_trans (Nat.le_mul_of_pos_right _ hqpos) hnm
  by_cases hone : q = 1
  · rw [hone, mul_one]
    exact mono ha
  have hlarge : 1 < q := by omega
  have hbudget : Nat.clog 2 q ≤ m - a := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2 ^ a)
    rw [← pow_add, Nat.add_sub_of_le ha]
    exact hnm
  have hb : max 3619 (a + Nat.clog 2 q) ≤ m := max_le hm (by omega)
  refine le_trans ?_ (mono hb)
  by_cases hz : a = 0
  · simpa [hz] using hodd q hq hlarge
  · exact hmixed a q (Nat.pos_of_ne_zero hz) hq hlarge

end OMA.R_Erdos1160_erdos_1160_R3_H1_R1
