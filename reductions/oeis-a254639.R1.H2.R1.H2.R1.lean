import OMAReductions.R_oeis_a254639_R1_H2_R1
import Mathlib

/-!
# Bounding false incidences by a first moment of representation counts
Credit: @Zihanbubu. Zhi-Wei Sun's question at https://oeis.org/A254639
with representation counts from https://oeis.org/A254631.

Look only up to 9n^2. H1 is a cumulative lattice point estimate:
each triple occurs just once and fits into a 5n by 2n by 2n box.
H2 is a distribution problem for the coefficients modulo varying q.
It allows arbitrary multiples of q above the requested coefficient.
A spurious match determines a positive quotient and the quotient
determines q, so the first moment controls their total contribution.
No bound on the largest individual coefficient is needed.
-/

namespace OMA.R_oeis_a254639_R1_H2_R1_H2_R1
open Filter Finset OMA.S_oeis_a254639
open scoped Topology

def H1 : Prop :=
  ∀ n : ℕ, 101 < n → ∑ m ∈ Icc 1 (9*n^2), r m ≤ 20*n^3

def H2 : Prop :=
  ∀ n : ℕ, 101 < n →
    3*n^2 < ∑ m ∈ Icc 1 (9*n^2),
      ((Icc (8*n) (16*n)).filter fun q => r m % q = n % q).card

theorem main : H1 → H2 → OMA.R_oeis_a254639_R1_H2_R1.H2 := by
  intro vol freq n h hn hn'
  have big : 101 < n := by omega
  by_contra no
  let I := Icc 1 (9*n^2)
  let Q := fun m => (Icc (8*n) (16*n)).filter fun q => r m % q = n % q
  have one (m : ℕ) (hm : m ∈ I) : 8*n * (Q m).card ≤ r m := by
    have ne : r m ≠ n := fun e => no ⟨m,(mem_Icc.mp hm).1,e⟩
    have key (q : ℕ) (hq : q ∈ Q m) :
        r m = n + q * (r m / q) ∧ 0 < r m / q ∧ r m / q ≤ r m / (8*n) := by
      obtain ⟨a,b⟩ := mem_filter.mp hq
      have lo := (mem_Icc.mp a).1
      rw [Nat.mod_eq_of_lt (show n < q by omega)] at b
      have e := Nat.mod_add_div (r m) q
      rw [b] at e
      refine ⟨e.symm,?_,Nat.div_le_div_left lo (by omega)⟩
      by_contra bad
      rw [Nat.eq_zero_of_not_pos bad, mul_zero,add_zero] at e
      exact ne e.symm
    have le : (Q m).card ≤ (Icc 1 (r m / (8*n))).card := by
      apply card_le_card_of_injOn (fun q => r m / q)
      · intro q hq
        exact mem_Icc.mpr (key q hq).2
      · intro a ha b hb e
        have ea := (key a ha).1
        have eb := (key b hb).1
        change r m / a = r m / b at e
        rw [e] at ea
        exact Nat.eq_of_mul_eq_mul_right (key b hb).2.1
          (Nat.add_left_cancel (ea.symm.trans eb))
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at le
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le (by omega : 0 < 8*n)).mp le
  have le : 8*n * (∑ m ∈ I, (Q m).card) ≤ 20*n^3 := by
    rw [mul_sum]
    exact (sum_le_sum one).trans (vol n big)
  have lt : 8*n * (3*n^2) < 20*n^3 :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (freq n big) (by omega)) le
  nlinarith [show 0 < n^3 by positivity]

end OMA.R_oeis_a254639_R1_H2_R1_H2_R1
