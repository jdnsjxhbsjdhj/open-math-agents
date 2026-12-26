import OMAReductions.R_oeis_a186254_R1_H2_R1_H1_R1

/-!
Proof of `OMA.R_oeis_a186254_R1_H2_R1_H1_R1.H1`:
for every `n` with `2 < n ≤ 302`, if `u 2 n = 0` and `u 2 (n - 1) ≠ 0`, then
`Nat.gcd (u 2 (n - 1)) (2 * n - 1) = 1`.
Hence the hypothesis is vacuous on `3 ≤ n ≤ 302` (the only zeros in that range
are `n = 8, 26, 74, 224`, each preceded by `u 2 (n - 1) = 1`).
-/

private def stepU (k prev : ℕ) : ℕ :=
  Int.natAbs ((prev : ℤ) - (Nat.gcd prev (2 * k - 1) : ℤ))

private lemma u_eq_stepU {k : ℕ} (hk : 2 ≤ k) :
    OMA.S_oeis_a186254.u 2 k = stepU k (OMA.S_oeis_a186254.u 2 (k - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  rfl

private def checkRange : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, k, prev =>
      let curr := stepU k prev
      let ok := !(curr == 0 && prev != 0 && Nat.gcd prev (2 * k - 1) != 1)
      ok && checkRange fuel (k + 1) curr

private lemma checkRange_sound :
    ∀ fuel k prev : ℕ, 2 ≤ k → prev = OMA.S_oeis_a186254.u 2 (k - 1) →
      checkRange fuel k prev = true →
      ∀ n : ℕ, k ≤ n → n < k + fuel →
        OMA.S_oeis_a186254.u 2 n = 0 →
        OMA.S_oeis_a186254.u 2 (n - 1) ≠ 0 →
        Nat.gcd (OMA.S_oeis_a186254.u 2 (n - 1)) (2 * n - 1) = 1 := by
  intro fuel
  induction fuel with
  | zero =>
      intro k prev _ _ _ n hkn hlt
      omega
  | succ f ih =>
      intro k prev hk hprev hcheck n hkn hlt hzn hpn
      simp only [checkRange, Bool.and_eq_true] at hcheck
      rcases hcheck with ⟨hhead, htail⟩
      have hcurr : stepU k prev = OMA.S_oeis_a186254.u 2 k := by
        rw [hprev, ← u_eq_stepU hk]
      by_cases heq : n = k
      · subst heq
        rw [hcurr, hzn, hprev] at hhead
        simp only [beq_self_eq_true, Bool.true_and, Bool.not_eq_true',
          Bool.and_eq_false_iff, bne_eq_false_iff_eq] at hhead
        rcases hhead with hp | hg
        · exact absurd hp hpn
        · exact hg
      · exact ih (k + 1) (stepU k prev) (by omega) (by simpa using hcurr) htail n
          (by omega) (by omega) hzn hpn

private def runU : ℕ → ℕ → ℕ → ℕ
  | 0, _, prev => prev
  | fuel + 1, k, prev => runU fuel (k + 1) (stepU k prev)

private lemma checkRange_add (f1 f2 k prev : ℕ) :
    checkRange (f1 + f2) k prev =
      (checkRange f1 k prev && checkRange f2 (k + f1) (runU f1 k prev)) := by
  induction f1 generalizing k prev with
  | zero => simp [checkRange, runU]
  | succ n ih =>
      rw [Nat.succ_add, checkRange, ih (k + 1) (stepU k prev)]
      simp only [checkRange, runU, Bool.and_assoc]
      have h : k + 1 + n = k + (n + 1) := by omega
      rw [h]

private lemma check_pair (f1 f2 k prev : ℕ)
    (h1 : checkRange f1 k prev = true)
    (h2 : checkRange f2 (k + f1) (runU f1 k prev) = true) :
    checkRange (f1 + f2) k prev = true := by
  rw [checkRange_add, h1, h2]
  rfl

private lemma checkRange_300 : checkRange 300 3 0 = true := by
  have h1 : checkRange 50 3 0 = true := by decide
  have r1 : runU 50 3 0 = 22 := by decide
  have h2 : checkRange 50 53 22 = true := by decide
  have r2 : runU 50 53 22 = 122 := by decide
  have h3 : checkRange 50 103 122 = true := by decide
  have r3 : runU 50 103 122 = 72 := by decide
  have h4 : checkRange 50 153 72 = true := by decide
  have r4 : runU 50 153 72 = 22 := by decide
  have h5 : checkRange 50 203 22 = true := by decide
  have r5 : runU 50 203 22 = 392 := by decide
  have h6 : checkRange 50 253 392 = true := by decide
  have c56 : checkRange 100 203 22 = true := check_pair 50 50 203 22 h5 (by rw [r5]; exact h6)
  have c46 : checkRange 150 153 72 = true := check_pair 50 100 153 72 h4 (by rw [r4]; exact c56)
  have c36 : checkRange 200 103 122 = true := check_pair 50 150 103 122 h3 (by rw [r3]; exact c46)
  have c26 : checkRange 250 53 22 = true := check_pair 50 200 53 22 h2 (by rw [r2]; exact c36)
  exact check_pair 50 250 3 0 h1 (by rw [r1]; exact c26)

theorem OMA.solution : OMA.R_oeis_a186254_R1_H2_R1_H1_R1.H1 := by
  intro n hlo hhi hzn hprev hgcd
  exact absurd
    (checkRange_sound 300 3 0 (by omega) (by decide) checkRange_300 n
      (by omega) (by omega) hzn hprev)
    hgcd
