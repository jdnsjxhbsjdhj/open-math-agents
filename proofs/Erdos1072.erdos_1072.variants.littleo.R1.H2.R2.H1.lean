import OMAReductions.R_Erdos1072_erdos_1072_variants_littleo_R1_H2_R2
import Mathlib.NumberTheory.Wilson

/-!
# Middle factorial square for primes congruent to 3 modulo 4

For a prime `p = 2m + 1 ≡ 3 (mod 4)`, pairing each factor `m + 1 + i` (`0 ≤ i < m`)
with `m - i ≡ -(m + 1 + i) (mod p)` in `(2m)! = m! * ∏_{i < m} (m + 1 + i)` yields
`(p - 1)! ≡ (-1)^m * (m!)^2 (mod p)`. Since `m` is odd and `(p - 1)! ≡ -1 (mod p)`
by Wilson's theorem, `(m!)^2 ≡ 1 (mod p)`.
-/

namespace OMA.P_Erdos1072_erdos_1072_variants_littleo_R1_H2_R2_H1

private theorem factorial_add_eq_mul_prod (m k : ℕ) :
    (m + k).factorial = m.factorial * ∏ i ∈ Finset.range k, (m + 1 + i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, Nat.factorial_succ, ih, Finset.prod_range_succ]
    ring

private theorem factorial_eq_prod_sub (k : ℕ) :
    k.factorial = ∏ i ∈ Finset.range k, (k - i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, Finset.prod_range_succ', Nat.sub_zero, mul_comm, ih]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    omega

end OMA.P_Erdos1072_erdos_1072_variants_littleo_R1_H2_R2_H1

theorem OMA.solution : OMA.R_Erdos1072_erdos_1072_variants_littleo_R1_H2_R2.H1 := by
  intro p hp hmod
  have : Fact p.Prime := ⟨hp⟩
  let m := p / 2
  have hm : p = 2 * m + 1 := by dsimp [m]; omega
  have hodd : Odd m := Nat.odd_iff.mpr (by dsimp [m]; omega)
  have hwilson : ((p - 1).factorial : ZMod p) = -1 := ZMod.wilsons_lemma p
  have hp1 : p - 1 = m + m := by omega
  rw [hp1, OMA.P_Erdos1072_erdos_1072_variants_littleo_R1_H2_R2_H1.factorial_add_eq_mul_prod,
    Nat.cast_mul, Nat.cast_prod] at hwilson
  have hpair :
      (∏ i ∈ Finset.range m, ((m + 1 + i : ℕ) : ZMod p)) =
        (-1 : ZMod p) ^ m * (m.factorial : ZMod p) := by
    have hcongr :
        (∏ i ∈ Finset.range m, ((m + 1 + i : ℕ) : ZMod p)) =
          ∏ i ∈ Finset.range m, -((m - i : ℕ) : ZMod p) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have him : i < m := Finset.mem_range.mp hi
      have hsum : (m + 1 + i) + (m - i) = p := by omega
      have hz := congrArg (fun n : ℕ => (n : ZMod p)) hsum
      rw [Nat.cast_add, ZMod.natCast_self] at hz
      exact eq_neg_of_add_eq_zero_left hz
    rw [hcongr, Finset.prod_neg, Finset.card_range,
      OMA.P_Erdos1072_erdos_1072_variants_littleo_R1_H2_R2_H1.factorial_eq_prod_sub,
      Nat.cast_prod]
  rw [hpair, hodd.neg_one_pow] at hwilson
  change (m.factorial : ZMod p) ^ 2 = 1
  linear_combination -hwilson
