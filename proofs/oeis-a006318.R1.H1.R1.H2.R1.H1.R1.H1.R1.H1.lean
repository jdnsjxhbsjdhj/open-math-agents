-- Source: https://oeis.org/A006318
-- Credit: @caa1982

import OMAReductions.R_oeis_a006318_R1_H1_R1_H2_R1_H1_R1_H1_R1

open Finset OMA.S_oeis_a006318

namespace OeisA006318B

private def isPrimeB (n : ℕ) : Bool :=
  2 ≤ n && (List.range n).all (fun d => d < 2 || n % d != 0)

private lemma isPrimeB_of_prime {n : ℕ} (hp : n.Prime) : isPrimeB n = true := by
  unfold isPrimeB
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨hp.two_le, fun d hd => ?_⟩
  have hdn : d < n := List.mem_range.mp hd
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne]
  by_cases hd2 : d < 2
  · left; exact hd2
  · right
    intro hmod
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl <;> omega

private lemma term_mul_fac (n k : ℕ) (hk : k ≤ n) :
    (n + k).choose (2 * k) * catalan k * ((n - k).factorial * k.factorial * (k + 1).factorial) =
      (n + k).factorial := by
  have hcat : (k + 1) * catalan k = (2 * k).choose k := by
    rw [catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose]
    exact Nat.mul_div_cancel' (Nat.centralBinom_eq_two_mul_choose k ▸ Nat.succ_dvd_centralBinom k)
  have h2k : catalan k * k.factorial * (k + 1).factorial = (2 * k).factorial := by
    have hcb := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
    rw [show 2 * k - k = k by omega, ← hcat] at hcb
    have hfac : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
    calc catalan k * k.factorial * (k + 1).factorial
        = (k + 1) * catalan k * k.factorial * k.factorial := by rw [hfac]; ring
      _ = (2 * k).factorial := hcb
  have hnk := Nat.choose_mul_factorial_mul_factorial (show 2 * k ≤ n + k by omega)
  rw [show n + k - 2 * k = n - k by omega] at hnk
  calc (n + k).choose (2 * k) * catalan k * ((n - k).factorial * k.factorial * (k + 1).factorial)
      = (n + k).choose (2 * k) * (catalan k * k.factorial * (k + 1).factorial) * (n - k).factorial := by ring
    _ = (n + k).choose (2 * k) * (2 * k).factorial * (n - k).factorial := by rw [h2k]
    _ = (n + k).factorial := hnk

private lemma term_succ (n k : ℕ) (hk : k < n) :
    (n + (k + 1)).choose (2 * (k + 1)) * catalan (k + 1) =
      ((n + k).choose (2 * k) * catalan k) * ((n + k + 1) * (n - k)) / ((k + 1) * (k + 2)) := by
  have h1 := term_mul_fac n k (by omega)
  have h2 := term_mul_fac n (k + 1) (by omega)
  have hpos : 0 < (n - k).factorial * k.factorial * (k + 1).factorial :=
    Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)
  have hsub : (n - k).factorial = (n - k) * (n - (k + 1)).factorial := by
    have heq : n - k = (n - (k + 1)) + 1 := by omega
    conv_lhs => rw [heq, Nat.factorial_succ, ← heq]
  have hfk1 : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
  have hfk2 : (k + 2).factorial = (k + 2) * (k + 1).factorial := Nat.factorial_succ (k + 1)
  have hfnk : (n + (k + 1)).factorial = (n + k + 1) * (n + k).factorial := by
    rw [show n + (k + 1) = (n + k) + 1 by omega, Nat.factorial_succ]
  have hmul : ((n + (k + 1)).choose (2 * (k + 1)) * catalan (k + 1)) * ((k + 1) * (k + 2)) =
      ((n + k).choose (2 * k) * catalan k) * ((n + k + 1) * (n - k)) := by
    apply Nat.eq_of_mul_eq_mul_right hpos
    calc ((n + (k + 1)).choose (2 * (k + 1)) * catalan (k + 1)) * ((k + 1) * (k + 2)) *
          ((n - k).factorial * k.factorial * (k + 1).factorial)
        = (n - k) * ((n + (k + 1)).choose (2 * (k + 1)) * catalan (k + 1) *
            ((n - (k + 1)).factorial * (k + 1).factorial * (k + 2).factorial)) := by
          rw [hsub, hfk2, hfk1]; ring
      _ = (n - k) * (n + (k + 1)).factorial := by rw [h2]
      _ = (n + k + 1) * (n - k) * (n + k).factorial := by rw [hfnk]; ring
      _ = ((n + k).choose (2 * k) * catalan k) * ((n + k + 1) * (n - k)) *
          ((n - k).factorial * k.factorial * (k + 1).factorial) := by rw [← h1]; ring
  rw [← hmul, Nat.mul_div_cancel _ (by positivity)]

private def schroderLoop (n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | steps + 1, k, t, acc =>
    let t' := t * ((n + k + 1) * (n - k)) / ((k + 1) * (k + 2))
    schroderLoop n steps (k + 1) t' (acc + t')

private def schroderFast (n : ℕ) : ℕ :=
  schroderLoop n n 0 1 1

private lemma schroderLoop_eq (n : ℕ) :
    ∀ steps k acc, k + steps ≤ n →
      schroderLoop n steps k ((n + k).choose (2 * k) * catalan k) acc =
        acc + ∑ j ∈ Finset.Ico (k + 1) (k + steps + 1), (n + j).choose (2 * j) * catalan j := by
  intro steps
  induction steps with
  | zero =>
    intro k acc _
    simp [schroderLoop]
  | succ steps ih =>
    intro k acc hle
    unfold schroderLoop
    rw [← term_succ n k (by omega)]
    rw [ih (k + 1) _ (by omega)]
    rw [show Finset.Ico (k + 1) (k + (steps + 1) + 1) =
          insert (k + 1) (Finset.Ico (k + 1 + 1) (k + 1 + steps + 1)) by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega]
    rw [Finset.sum_insert (by simp)]
    omega

private lemma schroderFast_eq (n : ℕ) : schroderFast n = schroder n := by
  unfold schroderFast schroder
  have h0 : (n + 0).choose (2 * 0) * catalan 0 = 1 := by simp [catalan_zero]
  have hloop := schroderLoop_eq n n 0 1 (by omega)
  rw [h0] at hloop
  rw [hloop, zero_add, zero_add]
  have hrange : Finset.range (n + 1) = insert 0 (Finset.Ico 1 (n + 1)) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hrange, Finset.sum_insert (by simp), h0]

private lemma all_vacuous :
    (List.range 338).all (fun n =>
      n < 37 || !isPrimeB n || !isPrimeB (2 * n - 1) ||
      schroderFast n % (2 * n - 1) != 0) = true := by
  decide +kernel

end OeisA006318B

open OeisA006318B

theorem OMA.solution : OMA.R_oeis_a006318_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro n hlo hhi hpn hp2 hzero
  exfalso
  have hrow := List.all_eq_true.mp all_vacuous n (List.mem_range.mpr (by omega))
  simp only [show ¬ n < 37 by omega, decide_false, isPrimeB_of_prime hpn,
    isPrimeB_of_prime hp2, Bool.not_true, Bool.false_or, bne_iff_ne] at hrow
  rw [schroderFast_eq] at hrow
  exact hrow (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff (schroder n) (2 * n - 1)).mp hzero))
