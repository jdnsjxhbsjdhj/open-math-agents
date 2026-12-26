import OMAReductions.R_OeisA230241_conjecture_R2_H1_R1
import Mathlib

/-! Proof of `OeisA230241.conjecture.R2.H1.R1.H1` via explicit 100-entry witness array. -/

private def noDivBelow (n : ℕ) : ℕ → Bool
  | 0 => true
  | d + 1 => (decide (d < 2 ∨ n ≤ d) || (n % d != 0)) && noDivBelow n d

private lemma noDivBelow_spec (n : ℕ) :
    ∀ m d : ℕ, noDivBelow n m = true → 2 ≤ d → d < m → d < n → n % d ≠ 0 := by
  intro m
  induction m with
  | zero => intro d _ _ hd _; omega
  | succ k ih =>
    intro d h hd2 hdk hdn
    simp only [noDivBelow, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
    by_cases heq : d = k
    · subst heq
      rcases h.1 with hbad | hne
      · omega
      · exact hne
    · exact ih d h.2 hd2 (by omega) hdn

private def isPrimeLt15129 (n : ℕ) : Bool :=
  decide (2 ≤ n) && noDivBelow n 123

private lemma prime_of_isPrimeLt15129 {n : ℕ} (h : isPrimeLt15129 n = true) (hb : n < 15129) : n.Prime := by
  simp only [isPrimeLt15129, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hn2, hnd⟩
  by_contra hnp
  have hmf_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hmf_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hmf_lt : n.minFac < 123 := by nlinarith
  have hmf_ltn : n.minFac < n := by nlinarith [hmf_prime.two_le]
  exact noDivBelow_spec n 123 n.minFac hnd hmf_prime.two_le hmf_lt hmf_ltn (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))

private def wits : Array ℕ := #[7, 7, 7, 13, 7, 7, 13, 7, 13, 7, 7, 13, 7, 13, 7, 7, 19, 7, 13, 7, 37, 7, 13, 19, 7, 7, 7, 19, 79, 31, 13, 7, 7, 19, 31, 7, 7, 7, 13, 37, 19, 13, 19, 13, 31, 7, 7, 7, 19, 37, 7, 7, 7, 151, 7, 13, 7, 13, 13, 31, 7, 7, 19, 19, 7, 7, 31, 7, 13, 67, 31, 7, 7, 13, 37, 7, 13, 31, 31, 7, 7, 97, 7, 13, 7, 13, 7, 13, 13, 7, 13, 19, 7, 13, 61, 7, 13, 31, 61, 61]

private def checkOne (i : ℕ) : Bool :=
  let n := 9 + 3 * i
  let p := wits.getD i 0
  decide (1 ≤ p ∧ p < n ∧ p < 15129 ∧ 3 * p - 10 < 15129 ∧ (p - 1) * (n - p) - 1 < 15129) &&
    isPrimeLt15129 p && isPrimeLt15129 (3 * p - 10) && isPrimeLt15129 ((p - 1) * (n - p) - 1)

private def checkAll : ℕ → Bool
  | 0 => true
  | k + 1 => checkOne k && checkAll k

private lemma checkAll_spec : ∀ m i : ℕ, checkAll m = true → i < m → checkOne i = true := by
  intro m
  induction m with
  | zero => intro i _ hi; omega
  | succ k ih =>
    intro i h hi
    simp only [checkAll, Bool.and_eq_true] at h
    by_cases heq : i = k
    · subst heq; exact h.1
    · exact ih i h.2 (by omega)

private lemma checkAll_100 : checkAll 100 = true := by decide +kernel

theorem OMA.solution : OMA.R_OeisA230241_conjecture_R2_H1_R1.H1 := by
  intro n hlo hhi hmod _
  have hi : (n - 9) / 3 < 100 := by omega
  have h1 := checkAll_spec 100 ((n - 9) / 3) checkAll_100 hi
  simp only [checkOne, Bool.and_eq_true, decide_eq_true_eq] at h1
  rcases h1 with ⟨⟨⟨⟨hp1, hpn, hbp, hb3, hbq⟩, hpp⟩, hp3⟩, hpq⟩
  have hn_eq : 9 + 3 * ((n - 9) / 3) = n := by omega
  rw [hn_eq] at hpn hbq hpq
  set p := wits.getD ((n - 9) / 3) 0
  have hcond : p.Prime ∧ (3 * p - 10).Prime ∧ ((p - 1) * (n - p) - 1).Prime :=
    ⟨prime_of_isPrimeLt15129 hpp hbp, prime_of_isPrimeLt15129 hp3 hb3, prime_of_isPrimeLt15129 hpq hbq⟩
  have hmem : p ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨hp1, hpn⟩
  unfold OeisA230241.a
  calc
    0 < 1 := by decide
    _ = (if p.Prime ∧ (3 * p - 10).Prime ∧ ((p - 1) * (n - p) - 1).Prime then 1 else 0) := by
        rw [if_pos hcond]
    _ ≤ ∑ x ∈ Finset.Ico 1 n,
          (if x.Prime ∧ (3 * x - 10).Prime ∧ ((x - 1) * (n - x) - 1).Prime then 1 else 0) :=
        Finset.single_le_sum
          (f := fun x => if x.Prime ∧ (3 * x - 10).Prime ∧ ((x - 1) * (n - x) - 1).Prime then 1 else 0)
          (fun _ _ => Nat.zero_le _) hmem
