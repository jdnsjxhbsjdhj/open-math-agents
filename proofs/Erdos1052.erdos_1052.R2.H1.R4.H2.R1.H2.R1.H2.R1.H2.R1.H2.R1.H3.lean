import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H1.R4.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3: write a = q^k * m with k = v_q(a)
-- and y = p^m, so 1 + p^a = 1 + y^(q^k). If q | 1 + y, lifting the exponent for sums (Mathlib
-- padicValNat.pow_add_pow, q^k odd) gives equality. If not, y^(q^k) = y in ZMod q (Fermat), so q does
-- not divide 1 + p^a and the left side is 0.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  show ∀ q p a : ℕ, q.Prime → q ≠ 2 → 0 < a →
    (1 + p ^ a).factorization q ≤
      (1 + p ^ (a / q ^ a.factorization q)).factorization q + a.factorization q
  intro q p a hq hq2 ha
  haveI := Fact.mk hq
  set k := a.factorization q with hk
  set m := a / q ^ k with hm
  have ham : q ^ k * m = a := Nat.mul_div_cancel' (Nat.ordProj_dvd a q)
  have hpa : p ^ a = (p ^ m) ^ (q ^ k) := by
    rw [← pow_mul, Nat.mul_comm m (q ^ k), ham]
  rw [hpa]
  set y := p ^ m with hy
  by_cases hdy : q ∣ 1 + y
  · have hny : ¬ q ∣ y := by
      intro h
      have h1 : q ∣ 1 := (Nat.dvd_add_left h).mp hdy
      exact hq.one_lt.ne' (Nat.dvd_one.mp h1)
    have hodd : Odd (q ^ k) := (hq.odd_of_ne_two hq2).pow
    have h := padicValNat.pow_add_pow (p := q) (hq.odd_of_ne_two hq2) (x := y) (y := 1)
      (by rw [add_comm]; exact hdy) hny hodd
    rw [one_pow] at h
    have e1 : (1 + y ^ q ^ k).factorization q = padicValNat q (y + 1) + k := by
      rw [add_comm 1 (y ^ q ^ k), Nat.factorization_def _ hq, h, padicValNat.prime_pow]
    have e2 : (1 + y).factorization q = padicValNat q (y + 1) := by
      rw [add_comm 1 y, Nat.factorization_def _ hq]
    omega
  · have hz : ¬ q ∣ 1 + y ^ q ^ k := by
      intro h
      apply hdy
      have hfix : ∀ j : ℕ, (y : ZMod q) ^ q ^ j = (y : ZMod q) := by
        intro j
        induction j with
        | zero => simp
        | succ j ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
      rw [← ZMod.natCast_eq_zero_iff] at h ⊢
      push_cast at h ⊢
      rwa [hfix k] at h
    rw [Nat.factorization_eq_zero_of_not_dvd hz]
    exact Nat.zero_le _
