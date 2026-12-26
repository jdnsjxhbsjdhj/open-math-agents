import OMAReductions.R_oeis_a387947_R2_H2_R3_H1_R1_H2_R1
import Mathlib

private def noDivBelow (n : ℕ) : ℕ → Bool
  | 0 => true
  | d + 1 => (decide (d < 2 ∨ n ≤ d) || (n % d != 0)) && noDivBelow n d

private lemma noDivBelow_spec (n : ℕ) : ∀ m d : ℕ, noDivBelow n m = true → 2 ≤ d → d < m → d < n → n % d ≠ 0 := by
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

private def isPrimeLt1024 (n : ℕ) : Bool :=
  decide (2 ≤ n) && noDivBelow n 32

private lemma prime_of_isPrimeLt1024 {n : ℕ} (h : isPrimeLt1024 n = true) (hbound : n < 1024) : n.Prime := by
  simp only [isPrimeLt1024, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hn2, hnd⟩
  by_contra hnp
  have hmf_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hmf_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hmf_lt32 : n.minFac < 32 := by nlinarith
  have hmf_ltn : n.minFac < n := by nlinarith [hmf_prime.two_le]
  have hmod : n % n.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)
  exact noDivBelow_spec n 32 n.minFac hnd hmf_prime.two_le hmf_lt32 hmf_ltn hmod

private def wits : Array ℕ :=
  #[3, 5, 7, 13, 3, 5, 7, 17, 11, 3, 3, 5, 7, 11, 11, 3, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5,
    3, 3, 5, 3, 5, 7, 13, 11, 13, 3, 5, 7, 31, 3, 5, 3, 5, 7, 13, 3, 5, 3, 5, 7, 3, 5, 7, 19, 11, 13,
    3, 3, 5, 7, 11, 11, 13, 17, 17, 19, 3, 5, 7, 3, 5, 7, 47, 11, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5,
    7, 17, 11, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 7, 3, 5, 3, 3, 5, 7, 11, 11, 13, 3, 5, 7, 23, 11,
    3, 3, 5, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 11, 11, 13, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 7, 17, 11,
    3, 5, 7, 19, 3, 5, 7, 17, 11, 3, 5, 7, 19, 3, 5, 7, 3, 5, 7, 3, 5, 3, 5, 7, 13, 3, 5, 7, 3, 5,
    3, 5, 7, 13, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 7, 23, 11, 3, 5, 7, 19, 11, 13, 3, 3, 5, 7, 11, 11,
    3, 3, 5, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 11, 13, 31, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5,
    3, 3, 5, 3, 5, 7, 13, 11, 13, 19, 17, 19, 31, 3, 5, 3, 5, 7, 13, 3, 5, 7, 17, 11, 3, 5, 7, 19, 3, 5,
    3, 5, 7, 3, 5, 7, 3, 5, 7, 43, 11, 13, 31, 3, 5, 3, 5, 7, 3, 5, 7, 3, 5, 7, 73, 3, 5, 7, 3, 5]

private def checkOne (i : ℕ) : Bool :=
  let p := 201 + i
  let s := wits.getD i 0
  let r := 2 * p + 2 - s
  decide (s < r ∧ r + s = 2 * p + 2 ∧ r < 1024 ∧ s < 1024) && isPrimeLt1024 r && isPrimeLt1024 s

private def checkAll : ℕ → Bool
  | 0 => true
  | k + 1 => checkOne k && checkAll k

private lemma checkAll_spec : ∀ n i : ℕ, checkAll n = true → i < n → checkOne i = true := by
  intro n
  induction n with
  | zero => intro i _ hi; omega
  | succ k ih =>
    intro i h hi
    simp only [checkAll, Bool.and_eq_true] at h
    by_cases heq : i = k
    · subst heq; exact h.1
    · exact ih i h.2 (by omega)

private lemma checkAll_300 : checkAll 300 = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a387947_R2_H2_R3_H1_R1_H2_R1.H1 := by
  intro p hlo hhi _
  have hi : p - 201 < 300 := by omega
  have h1 := checkAll_spec 300 (p - 201) checkAll_300 hi
  simp only [checkOne, Bool.and_eq_true, decide_eq_true_eq] at h1
  rcases h1 with ⟨⟨⟨hslt, hsum, hrlt, hslt'⟩, hrp⟩, hsp⟩
  have hp_eq : 201 + (p - 201) = p := by omega
  rw [hp_eq] at hslt hsum hrlt hrp
  exact ⟨2 * p + 2 - wits.getD (p - 201) 0, wits.getD (p - 201) 0,
    prime_of_isPrimeLt1024 hrp hrlt, prime_of_isPrimeLt1024 hsp hslt', hslt, hsum⟩
