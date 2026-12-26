import OMAReductions.R_oeis_a056777_R1_H2_R1_H1_R1
import Mathlib

namespace OMA.Proof_oeis_a056777_R1_H2_R1_H1_R1_H1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

private def sigAux (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sigAux n k + if n % (k + 1) = 0 then k + 1 else 0

private def sigFast (n : ℕ) : ℕ := sigAux n n

private lemma sigAux_eq (n k : ℕ) :
    sigAux n k = ∑ d ∈ Finset.range (k + 1), if d ∣ n then d else 0 := by
  induction k with
  | zero => simp [sigAux]
  | succ k ih =>
    simp only [sigAux, ih, Finset.sum_range_succ, Nat.dvd_iff_mod_eq_zero]

private lemma sigFast_eq_sigma {n : ℕ} (hn : n ≠ 0) :
    sigFast n = sigma 1 n := by
  rw [sigFast, sigAux_eq, ← Finset.sum_filter, ArithmeticFunction.sigma_apply]
  have hdiv : (Finset.range (n + 1)).filter (· ∣ n) = n.divisors := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_divisors, hn, ne_eq, not_false_eq_true,
      and_true]
    exact ⟨fun h => h.2, fun hd => ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd), hd⟩⟩
  rw [hdiv]
  simp

private def phiAux (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => phiAux n k + if Nat.gcd n k = 1 then 1 else 0

private def phiFast (n : ℕ) : ℕ := phiAux n n

private lemma phiAux_eq (n k : ℕ) :
    phiAux n k = ∑ i ∈ Finset.range k, if n.Coprime i then 1 else 0 := by
  induction k with
  | zero => simp [phiAux]
  | succ k ih =>
    rw [phiAux, ih, Finset.sum_range_succ]

private lemma phiFast_eq_totient (n : ℕ) :
    phiFast n = n.totient := by
  rw [phiFast, phiAux_eq, Nat.totient_eq_card_coprime, Finset.card_filter]

private def checkOdd (v : ℕ) : Bool :=
  (sigFast (v + 6) != sigFast v + 4) || (phiFast (v + 6) != phiFast v + 12)

private def checkAll : ℕ → Bool
  | 0 => true
  | k + 1 => checkOdd (2 * k + 3) && checkAll k

private lemma checkAll_spec : ∀ N k, k < N → checkAll N = true → checkOdd (2 * k + 3) = true
  | 0, _, hk, _ => by omega
  | N + 1, k, hk, h => by
    simp only [checkAll, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact checkAll_spec N k hlt h.2
    · exact h.1

private lemma checkAll_150 : checkAll 150 = true := by decide +kernel

end OMA.Proof_oeis_a056777_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a056777_R1_H2_R1_H1_R1.H1 := by
  intro v hgt hle hodd _ _ hphi hsig
  rcases hodd with ⟨m, rfl⟩
  have hm1 : 1 ≤ m := by omega
  have hk : m - 1 < 150 := by omega
  have hv : 2 * (m - 1) + 3 = 2 * m + 1 := by omega
  have hchk := OMA.Proof_oeis_a056777_R1_H2_R1_H1_R1_H1.checkAll_spec 150 (m - 1) hk
    OMA.Proof_oeis_a056777_R1_H2_R1_H1_R1_H1.checkAll_150
  rw [hv] at hchk
  simp only [OMA.Proof_oeis_a056777_R1_H2_R1_H1_R1_H1.checkOdd, Bool.or_eq_true, bne_iff_ne,
    ne_eq] at hchk
  rw [OMA.Proof_oeis_a056777_R1_H2_R1_H1_R1_H1.sigFast_eq_sigma (by omega),
      OMA.Proof_oeis_a056777_R1_H2_R1_H1_R1_H1.sigFast_eq_sigma (by omega),
      OMA.Proof_oeis_a056777_R1_H2_R1_H1_R1_H1.phiFast_eq_totient,
      OMA.Proof_oeis_a056777_R1_H2_R1_H1_R1_H1.phiFast_eq_totient] at hchk
  rcases hchk with hne | hne
  · exact hne hsig
  · exact hne hphi
