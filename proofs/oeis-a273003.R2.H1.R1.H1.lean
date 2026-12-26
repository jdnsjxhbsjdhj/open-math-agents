import OMAReductions.R_oeis_a273003_R2_H1_R1
import Mathlib

private def isNonDecr : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a ≤ b) && isNonDecr (b :: rest)

private lemma isNonDecr_of_pairwise : ∀ l : List ℕ, List.Pairwise (· ≤ ·) l → isNonDecr l = true
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: rest, h => by
    rw [List.pairwise_cons] at h
    simp only [isNonDecr, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h.1 b List.mem_cons_self, isNonDecr_of_pairwise (b :: rest) h.2⟩

private lemma not_desc_of_not_nonDecr {m : ℕ} (h : isNonDecr (Nat.digits 10 m) = false) :
    ¬ OMA.S_oeis_a273003.IsDescendingDigits m := by
  intro hd
  have hp : List.Pairwise (· ≤ ·) (Nat.digits 10 m) := List.pairwise_reverse.mp hd
  have ht := isNonDecr_of_pairwise (Nat.digits 10 m) hp
  rw [h] at ht
  exact Bool.false_ne_true ht

private def checkFrom : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | steps + 1, n, a, b =>
    let ok := if 356 ≤ n ∧ n % 2 = 0 then !isNonDecr (Nat.digits 10 a) else true
    ok && checkFrom steps (n + 1) b (a + b)

private lemma checkFrom_spec :
    ∀ steps n k : ℕ,
      checkFrom steps n (Nat.fib n) (Nat.fib (n + 1)) = true →
      n ≤ k → k < n + steps → 356 ≤ k → k % 2 = 0 →
      isNonDecr (Nat.digits 10 (Nat.fib k)) = false := by
  intro steps
  induction steps with
  | zero => intro n k _ _ hk _ _; omega
  | succ s ih =>
    intro n k h hnk hks hk356 hkeven
    unfold checkFrom at h
    rw [Bool.and_eq_true] at h
    by_cases heq : k = n
    · subst heq
      have hcond : 356 ≤ k ∧ k % 2 = 0 := ⟨hk356, hkeven⟩
      simpa [hcond] using h.1
    · have h2 := h.2
      have hfib : Nat.fib n + Nat.fib (n + 1) = Nat.fib (n + 2) := (Nat.fib_add_two (n := n)).symm
      rw [hfib] at h2
      exact ih (n + 1) k h2 (by omega) (by omega) hk356 hkeven

private lemma checkFrom_656 : checkFrom 656 0 (Nat.fib 0) (Nat.fib 1) = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a273003_R2_H1_R1.H1 := by
  intro n hlo hhi he
  have heven : n % 2 = 0 := by rcases he with ⟨t, rfl⟩; omega
  exact not_desc_of_not_nonDecr (checkFrom_spec 656 0 n checkFrom_656 (by omega) (by omega) (by omega) heven)
