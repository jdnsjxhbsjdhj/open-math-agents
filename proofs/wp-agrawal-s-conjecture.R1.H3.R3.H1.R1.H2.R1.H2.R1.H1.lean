import OMAReductions.R_wp_agrawal_s_conjecture_R1_H3_R3_H1_R1_H2_R1_H2_R1

namespace WpAgrawalH2R1H1Proof

private def powMod (base exp m : ℕ) : ℕ :=
  match exp with
  | 0 => 1 % m
  | e + 1 => (powMod base e m * base) % m

private lemma powMod_eq (base exp m : ℕ) : powMod base exp m = base ^ exp % m := by
  induction exp with
  | zero => simp [powMod]
  | succ e ih =>
    simp only [powMod, ih, pow_succ, Nat.mul_mod, Nat.mod_mod]

private def noSmallDiv (q d : ℕ) : Bool :=
  match d with
  | 0 => true
  | 1 => true
  | k + 1 => if k + 1 < q ∧ q % (k + 1) = 0 then false else noSmallDiv q k

private lemma noSmallDiv_of_prime {q : ℕ} (hq : q.Prime) (d : ℕ) : noSmallDiv q d = true := by
  induction d with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ m =>
      have hne : ¬ (m + 2 < q ∧ q % (m + 2) = 0) := by
        rintro ⟨hlt, hmod⟩
        have hdiv : m + 2 ∣ q := Nat.dvd_of_mod_eq_zero hmod
        rcases hq.eq_one_or_self_of_dvd (m + 2) hdiv with h1 | h2 <;> omega
      simp only [noSmallDiv, hne, ite_false]
      exact ih

private def checkOne (q : ℕ) : Bool :=
  if q < 3 ∨ q % 5 = 0 ∨ !noSmallDiv q 18 then true
  else decide (powMod 5 (q - 1) (q * q) ≠ 1)

private def checkRange (n : ℕ) : Bool :=
  match n with
  | 0 => true
  | k + 1 => checkOne (k + 1) && checkRange k

private lemma checkRange_true : checkRange 300 = true := by decide +kernel

private lemma checkOne_of_le {n q : ℕ} (h : checkRange n = true) (hq : q ≤ n) (hq1 : 1 ≤ q) :
    checkOne q = true := by
  induction n with
  | zero => omega
  | succ k ih =>
    unfold checkRange at h
    rw [Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hq with rfl | hlt
    · exact h.1
    · exact ih h.2 (by omega)

theorem main_proof : OMA.R_wp_agrawal_s_conjecture_R1_H3_R3_H1_R1_H2_R1_H2_R1.H1 := by
  intro q hle hq hmod5 hfib hwie
  by_cases hq2 : q = 2
  · subst hq2
    revert hfib
    decide
  · have hq3 : 3 ≤ q := by
      have := hq.two_le
      omega
    have hok := checkOne_of_le checkRange_true hle (by omega)
    have hnd : noSmallDiv q 18 = true := noSmallDiv_of_prime hq 18
    simp only [checkOne, hnd, Bool.not_true, Bool.false_eq_true, or_false] at hok
    rw [if_neg (by omega), decide_eq_true_eq] at hok
    rw [powMod_eq] at hok
    have hsq : q ^ 2 = q * q := by ring
    have h1 : 1 % (q * q) = 1 := Nat.mod_eq_of_lt (by nlinarith)
    change 5 ^ (q - 1) % q ^ 2 = 1 % q ^ 2 at hwie
    rw [hsq, h1] at hwie
    exact hok hwie

end WpAgrawalH2R1H1Proof

theorem OMA.solution : OMA.R_wp_agrawal_s_conjecture_R1_H3_R3_H1_R1_H2_R1_H2_R1.H1 :=
  WpAgrawalH2R1H1Proof.main_proof
