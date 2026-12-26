import OMAReductions.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of `OMA.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R1_H1_R1.H2`:
for every natural number `p`, at most `Nat.log 2 (p + 2 * p.sqrt)` proper prime powers
lie in `(p, p + 2 * p.sqrt]`, because each exponent `k ≥ 2` occurs at most once.
-/

namespace OMA.P_LegendreConjecture_legendre_conjecture_ferreira_large_n_R1_H1_R1_H2

private lemma pow_succ_ge_add_three_mul (a : ℕ) :
    ∀ k : ℕ, 3 ≤ k → a ^ k + 3 * a ^ (k - 1) ≤ (a + 1) ^ k := by
  intro k hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  induction m with
  | zero =>
    have hcub : (a + 1) ^ 3 = a ^ 3 + 3 * a ^ 2 + 3 * a + 1 := by ring
    simp only [Nat.zero_add, show 3 - 1 = 2 from rfl]
    omega
  | succ m ih =>
    have h1 : a ^ (m + 3) + 3 * a ^ (m + 2) ≤ (a + 1) ^ (m + 3) := by
      simpa [show m + 3 - 1 = m + 2 from rfl] using ih (by omega)
    have h2 : (a + 1) ^ (m + 1 + 3) = (a + 1) * (a + 1) ^ (m + 3) := by
      rw [show m + 1 + 3 = (m + 3) + 1 by omega, pow_succ']
    have h3 : a ^ (m + 1 + 3) = a * a ^ (m + 3) := by
      rw [show m + 1 + 3 = (m + 3) + 1 by omega, pow_succ']
    have h4 : m + 1 + 3 - 1 = m + 3 := by omega
    have hstep : (a + 1) * (a ^ (m + 3) + 3 * a ^ (m + 2)) ≤ (a + 1) * (a + 1) ^ (m + 3) :=
      Nat.mul_le_mul_left (a + 1) h1
    have hpow : a * a ^ (m + 2) = a ^ (m + 3) := by rw [← pow_succ']
    have hexp : (a + 1) * (a ^ (m + 3) + 3 * a ^ (m + 2)) =
        a * a ^ (m + 3) + a ^ (m + 3) + 3 * (a * a ^ (m + 2)) + 3 * a ^ (m + 2) := by ring
    rw [h2, h3, h4]
    omega

private lemma no_two_same_exp (p a b k : ℕ) (ha : 1 ≤ a) (hab : a < b) (hk : 2 ≤ k)
    (h1 : p < a ^ k) (h2 : b ^ k ≤ p + 2 * p.sqrt) : False := by
  rcases Nat.lt_or_ge k 3 with hk3 | hk3
  · obtain rfl : k = 2 := by omega
    have hsq : p.sqrt < a := by
      by_contra hc
      push Not at hc
      have hle : a ^ 2 ≤ p.sqrt ^ 2 := Nat.pow_le_pow_left hc 2
      have hle2 : p.sqrt ^ 2 ≤ p := Nat.sqrt_le' p
      omega
    have hb2 : (a + 1) ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left (by omega) 2
    nlinarith
  · have hba : (a + 1) ^ k ≤ b ^ k := Nat.pow_le_pow_left (by omega) k
    have hgap : a ^ k + 3 * a ^ (k - 1) ≤ (a + 1) ^ k := pow_succ_ge_add_three_mul a k hk3
    have hlt : 3 * a ^ (k - 1) ≤ 2 * p.sqrt := by omega
    have hsq1 : (3 * a ^ (k - 1)) ^ 2 ≤ (2 * p.sqrt) ^ 2 := Nat.pow_le_pow_left hlt 2
    have hsq2 : (2 * p.sqrt) ^ 2 = 4 * p.sqrt ^ 2 := by ring
    have hsq3 : p.sqrt ^ 2 ≤ p := Nat.sqrt_le' p
    have hsq4 : (3 * a ^ (k - 1)) ^ 2 = 9 * a ^ (2 * (k - 1)) := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm (k - 1) 2]
      norm_num
    have hpow : a ^ k ≤ a ^ (2 * (k - 1)) := Nat.pow_le_pow_right ha (by omega)
    omega

theorem main :
    OMA.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R1_H1_R1.H2 := by
  intro p
  have fval : ∀ {q k : ℕ}, q.Prime → k ≠ 0 → (q ^ k).factorization (q ^ k).minFac = k := by
    intro q k hq hk
    rw [Nat.pow_minFac hk, hq.minFac_eq, hq.factorization_pow]
    simp
  have dest : ∀ m ∈ (Finset.Ioc p (p + 2 * p.sqrt)).filter (fun k => IsPrimePow k ∧ ¬ k.Prime),
      ∃ q k, q.Prime ∧ 2 ≤ k ∧ q ^ k = m ∧ p < m ∧ m ≤ p + 2 * p.sqrt := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hm
    obtain ⟨⟨hlo, hhi⟩, hpp, hnp⟩ := hm
    obtain ⟨q, k, hq, hk, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
    refine ⟨q, k, hq, ?_, rfl, hlo, hhi⟩
    by_contra hc
    obtain rfl : k = 1 := by omega
    exact hnp (by simpa using hq)
  calc
    ((Finset.Ioc p (p + 2 * p.sqrt)).filter (fun k => IsPrimePow k ∧ ¬ k.Prime)).card
        ≤ (Finset.Icc 2 (Nat.log 2 (p + 2 * p.sqrt))).card := by
          apply Finset.card_le_card_of_injOn (fun m => m.factorization m.minFac)
          · intro m hm
            obtain ⟨q, k, hq, hk, rfl, _, hhi⟩ := dest m hm
            show (q ^ k).factorization (q ^ k).minFac ∈ Finset.Icc 2 _
            rw [Finset.mem_Icc, fval hq (by omega)]
            refine ⟨hk, Nat.le_log_of_pow_le (by norm_num) ?_⟩
            calc 2 ^ k ≤ q ^ k := Nat.pow_le_pow_left hq.two_le _
              _ ≤ p + 2 * p.sqrt := hhi
          · intro m1 hm1 m2 hm2 he
            obtain ⟨q1, k1, hq1, hk1, rfl, h1, h2⟩ := dest m1 hm1
            obtain ⟨q2, k2, hq2, hk2, rfl, h3, h4⟩ := dest m2 hm2
            simp only at he
            rw [fval hq1 (by omega), fval hq2 (by omega)] at he
            subst he
            rcases lt_trichotomy q1 q2 with hlt | rfl | hlt
            · exact (no_two_same_exp p q1 q2 k1 hq1.one_lt.le hlt hk1 h1 h4).elim
            · rfl
            · exact (no_two_same_exp p q2 q1 k1 hq2.one_lt.le hlt hk1 h3 h2).elim
    _ ≤ Nat.log 2 (p + 2 * p.sqrt) := by
          rw [Nat.card_Icc]
          omega

end OMA.P_LegendreConjecture_legendre_conjecture_ferreira_large_n_R1_H1_R1_H2

theorem OMA.solution :
    OMA.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R1_H1_R1.H2 :=
  OMA.P_LegendreConjecture_legendre_conjecture_ferreira_large_n_R1_H1_R1_H2.main
