import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1_H1_R2_H2_R1
import Mathlib

-- Credit: @ordinarybob

-- Step Erdos1052.erdos_1052.R2.H2.R4.H1.R1.H1.R2.H2.R1.H1: put phi m = prod over odd p^k || m of (p+1)^k
-- (completely multiplicative on nonzero numbers). By strong induction n * phi (T n) = T n and T n /= 0:
-- for n = p * m (p = minFac n) use T (p m) = T p * T m; for p = 2, T 2 = 2 and phi 2 = 1; for an odd
-- prime p, 1 + p = 2 q with q < p, T p = p * 2 * T q and phi (T p) = (p + 1) * phi (T q). The left
-- product of the step is phi (T n) and the right side is T n.

namespace OMA.Step_E1052_R2H2R4H1R1H1R2H2R1H1

noncomputable def phi (m : ℕ) : ℕ := m.factorization.prod (fun p k => if p = 2 then 1 else (p + 1) ^ k)

theorem phi_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : phi (a * b) = phi a * phi b := by
  unfold phi
  rw [Nat.factorization_mul ha hb, Finsupp.prod_add_index']
  · intro p
    split_ifs <;> simp
  · intro p b1 b2
    split_ifs <;> simp [pow_add]

theorem phi_one : phi 1 = 1 := by simp [phi]

theorem phi_two : phi 2 = 1 := by
  unfold phi
  rw [Nat.prime_two.factorization, Finsupp.prod_single_index] <;> simp

theorem phi_prime_odd {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) : phi p = p + 1 := by
  unfold phi
  rw [hp.factorization, Finsupp.prod_single_index] <;> simp [h2]

theorem key (T : ℕ →* ℕ) (hT2 : T 2 = 2)
    (hTp : ∀ p, Nat.Prime p → 3 ≤ p → T p = p * T (1 + p)) :
    ∀ n, 0 < n → T n ≠ 0 ∧ n * phi (T n) = T n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.lt_or_ge n 2 with h1 | h1
    · have h1' : n = 1 := by omega
      subst h1'
      simp [phi_one]
    · have hpp : n.minFac.Prime := Nat.minFac_prime (by omega)
      obtain ⟨m, hm⟩ := Nat.minFac_dvd n
      have hp2 := hpp.two_le
      have hpn : n.minFac ≤ n := Nat.minFac_le (by omega)
      have hm0 : 0 < m := by
        rcases Nat.eq_zero_or_pos m with h | h
        · rw [h, mul_zero] at hm
          omega
        · exact h
      have hmn : m < n := by
        have e : n = n.minFac * m := hm
        nlinarith
      have hP : T n.minFac ≠ 0 ∧ n.minFac * phi (T n.minFac) = T n.minFac := by
        rcases hpp.eq_two_or_odd' with h | h
        · rw [h, hT2, phi_two]
          exact ⟨by norm_num, by norm_num⟩
        · have hp3 : 3 ≤ n.minFac := by
            rcases h with ⟨j, hj⟩
            omega
          have hne2 : n.minFac ≠ 2 := by omega
          set q := (n.minFac + 1) / 2 with hqdef
          have hq2 : 1 + n.minFac = 2 * q := by
            rcases h with ⟨j, hj⟩
            omega
          have hq2' : n.minFac + 1 = 2 * q := by omega
          obtain ⟨hq0, hqe⟩ := ih q (by omega) (by omega)
          have hT1p : T (1 + n.minFac) = 2 * T q := by rw [hq2, map_mul, hT2]
          have hTp' : T n.minFac = n.minFac * (2 * T q) := by rw [hTp _ hpp hp3, hT1p]
          have hTq2 : 2 * T q ≠ 0 := mul_ne_zero two_ne_zero hq0
          refine ⟨by rw [hTp']; exact mul_ne_zero hpp.ne_zero hTq2, ?_⟩
          rw [hTp', phi_mul hpp.ne_zero hTq2, phi_mul two_ne_zero hq0, phi_prime_odd hpp hne2,
            phi_two, hq2']
          generalize phi (T q) = X at hqe ⊢
          generalize T q = Y at hqe ⊢
          subst hqe
          ring
      obtain ⟨hm0', hme⟩ := ih m hmn hm0
      refine ⟨by rw [hm, map_mul]; exact mul_ne_zero hP.1 hm0', ?_⟩
      rw [hm, map_mul, phi_mul hP.1 hm0']
      calc n.minFac * m * (phi (T n.minFac) * phi (T m))
          = (n.minFac * phi (T n.minFac)) * (m * phi (T m)) := by ring
        _ = T n.minFac * T m := by rw [hP.2, hme]

end OMA.Step_E1052_R2H2R4H1R1H1R2H2R1H1

open OMA.Step_E1052_R2H2R4H1R1H1R2H2R1H1 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1_H1_R2_H2_R1.H1 := by
  show ∀ (T : ℕ →* ℕ), T 2 = 2 →
    (∀ p, Nat.Prime p → 3 ≤ p → T p = p * T (1+p)) →
    ∀ n : ℕ, 0 < n →
      let S := (T n).primeFactors.erase 2
      n * (∏ p ∈ S, (p+1)^(T n).factorization p) =
        2^(T n).factorization 2 * (∏ p ∈ S, p^(T n).factorization p)
  intro T hT2 hTp n hn S
  obtain ⟨h0, he⟩ := key T hT2 hTp n hn
  have hphi : phi (T n) = ∏ p ∈ S, (p+1)^(T n).factorization p := by
    simp only [phi, Finsupp.prod, Nat.support_factorization]
    rw [← Finset.prod_erase (f := fun p => if p = 2 then 1 else (p + 1) ^ (T n).factorization p)
      (T n).primeFactors (a := 2) (by simp)]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [if_neg (Finset.ne_of_mem_erase hp)]
  have hfull : ∏ p ∈ (T n).primeFactors, p ^ (T n).factorization p = T n := by
    have h := Nat.prod_factorization_pow_eq_self h0
    simp only [Finsupp.prod, Nat.support_factorization] at h
    exact h
  have hTn : 2^(T n).factorization 2 * (∏ p ∈ S, p^(T n).factorization p) = T n := by
    by_cases h2 : 2 ∈ (T n).primeFactors
    · exact (Finset.mul_prod_erase _ (fun p => p ^ (T n).factorization p) h2).trans hfull
    · have hv : (T n).factorization 2 = 0 :=
        Finsupp.notMem_support_iff.mp (by rw [Nat.support_factorization]; exact h2)
      have hS : S = (T n).primeFactors := Finset.erase_eq_of_notMem h2
      rw [hv, pow_zero, one_mul, hS]
      exact hfull
  rw [hTn, ← hphi]
  exact he
