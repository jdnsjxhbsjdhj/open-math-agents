import OMAReductions.R_oeis_a066023_R2_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
# Proof of `oeis-a066023.R2.H2.R1.H2.R1.H1.R1.H1`

For every `50 < n ≤ 350` and every `n < m < n ^ 2`, we prove `¬ (n ^ 7 + 1 ∣ m ^ 7 + 1)`.
Since `n + 1 ∣ n ^ 7 + 1`, any solution must satisfy `(m % (n + 1)) ^ 7 + 1 ≡ 0 [MOD n + 1]`.
Enumerating only the roots `r < n + 1` of `r ^ 7 + 1 ≡ 0 [MOD n + 1]` and the lifts
`m = q * (n + 1) + r` with `q < n` checks all candidates directly in the kernel.
-/

private def pow7Mod (x M : ℕ) : ℕ :=
  let a := x % M
  let a2 := (a * a) % M
  let a4 := (a2 * a2) % M
  (((a4 * a2) % M) * a) % M

private theorem pow7Mod_eq (x M : ℕ) : pow7Mod x M = (x ^ 7) % M := by
  unfold pow7Mod
  simp only [Nat.mod_mul_mod, Nat.mul_mod_mod]
  congr 1
  ring

private def checkQ (n r : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, q =>
    (if n < q * (n + 1) + r ∧ q * (n + 1) + r < n * n then
      (pow7Mod (q * (n + 1) + r) (n ^ 7 + 1) + 1) % (n ^ 7 + 1) != 0
    else true) && checkQ n r fuel (q + 1)

private theorem checkQ_spec (n r : ℕ) :
    ∀ fuel lo, checkQ n r fuel lo = true →
      ∀ q, lo ≤ q → q < lo + fuel →
        n < q * (n + 1) + r → q * (n + 1) + r < n * n →
          (pow7Mod (q * (n + 1) + r) (n ^ 7 + 1) + 1) % (n ^ 7 + 1) ≠ 0 := by
  intro fuel
  induction fuel with
  | zero => intro lo _ q h1 h2; omega
  | succ fuel ih =>
    intro lo h q h1 h2 hnm hmn
    unfold checkQ at h
    simp only [Bool.and_eq_true] at h
    by_cases hq : q = lo
    · subst hq
      have h1' := h.1
      simp only [hnm, hmn, and_self, ↓reduceIte, bne_iff_ne, ne_eq] at h1'
      exact h1'
    · exact ih (lo + 1) h.2 q (by omega) (by omega) hnm hmn

private def checkR (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, r =>
    (if (pow7Mod r (n + 1) + 1) % (n + 1) != 0 then true else checkQ n r n 0) &&
      checkR n fuel (r + 1)

private theorem checkR_spec (n : ℕ) :
    ∀ fuel lo, checkR n fuel lo = true →
      ∀ r, lo ≤ r → r < lo + fuel →
        (pow7Mod r (n + 1) + 1) % (n + 1) = 0 →
        ∀ q, q < n →
          n < q * (n + 1) + r → q * (n + 1) + r < n * n →
            (pow7Mod (q * (n + 1) + r) (n ^ 7 + 1) + 1) % (n ^ 7 + 1) ≠ 0 := by
  intro fuel
  induction fuel with
  | zero => intro lo _ r h1 h2; omega
  | succ fuel ih =>
    intro lo h r h1 h2 hroot q hq hnm hmn
    unfold checkR at h
    simp only [Bool.and_eq_true] at h
    by_cases hr : r = lo
    · subst hr
      have h1' := h.1
      simp only [hroot, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h1'
      exact checkQ_spec n r n 0 h1' q (Nat.zero_le q) (by omega) hnm hmn
    · exact ih (lo + 1) h.2 r (by omega) (by omega) hroot q hq hnm hmn

private def checkN : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, n => checkR n (n + 1) 0 && checkN fuel (n + 1)

private theorem checkN_spec :
    ∀ fuel lo, checkN fuel lo = true →
      ∀ n, lo ≤ n → n < lo + fuel → checkR n (n + 1) 0 = true := by
  intro fuel
  induction fuel with
  | zero => intro lo _ n h1 h2; omega
  | succ fuel ih =>
    intro lo h n h1 h2
    unfold checkN at h
    simp only [Bool.and_eq_true] at h
    by_cases hn : n = lo
    · subst hn; exact h.1
    · exact ih (lo + 1) h.2 n (by omega) (by omega)

private theorem ok_51_81 : checkN 30 51 = true := by decide +kernel
private theorem ok_81_111 : checkN 30 81 = true := by decide +kernel
private theorem ok_111_141 : checkN 30 111 = true := by decide +kernel
private theorem ok_141_171 : checkN 30 141 = true := by decide +kernel
private theorem ok_171_201 : checkN 30 171 = true := by decide +kernel
private theorem ok_201_231 : checkN 30 201 = true := by decide +kernel
private theorem ok_231_261 : checkN 30 231 = true := by decide +kernel
private theorem ok_261_291 : checkN 30 261 = true := by decide +kernel
private theorem ok_291_321 : checkN 30 291 = true := by decide +kernel
private theorem ok_321_351 : checkN 30 321 = true := by decide +kernel

private theorem checkR_all (n : ℕ) (h1 : 50 < n) (h2 : n ≤ 350) : checkR n (n + 1) 0 = true := by
  by_cases c1 : n < 81
  · exact checkN_spec 30 51 ok_51_81 n (by omega) c1
  · by_cases c2 : n < 111
    · exact checkN_spec 30 81 ok_81_111 n (by omega) c2
    · by_cases c3 : n < 141
      · exact checkN_spec 30 111 ok_111_141 n (by omega) c3
      · by_cases c4 : n < 171
        · exact checkN_spec 30 141 ok_141_171 n (by omega) c4
        · by_cases c5 : n < 201
          · exact checkN_spec 30 171 ok_171_201 n (by omega) c5
          · by_cases c6 : n < 231
            · exact checkN_spec 30 201 ok_201_231 n (by omega) c6
            · by_cases c7 : n < 261
              · exact checkN_spec 30 231 ok_231_261 n (by omega) c7
              · by_cases c8 : n < 291
                · exact checkN_spec 30 261 ok_261_291 n (by omega) c8
                · by_cases c9 : n < 321
                  · exact checkN_spec 30 291 ok_291_321 n (by omega) c9
                  · exact checkN_spec 30 321 ok_321_351 n (by omega) (by omega)

private theorem succ_dvd_pow7_succ (n : ℕ) : n + 1 ∣ n ^ 7 + 1 := by
  rw [← Int.ofNat_dvd]
  push_cast
  refine ⟨(n : ℤ) ^ 6 - (n : ℤ) ^ 5 + (n : ℤ) ^ 4 - (n : ℤ) ^ 3 + (n : ℤ) ^ 2 - (n : ℤ) + 1, ?_⟩
  ring

theorem OMA.solution : OMA.R_oeis_a066023_R2_H2_R1_H2_R1_H1_R1.H1 := by
  intro n hlo hhi m hnm hmn _ _ hdvd
  have hcheck := checkR_all n hlo hhi
  set q := m / (n + 1)
  set r := m % (n + 1)
  have hqr : q * (n + 1) + r = m := by
    dsimp [q, r]
    rw [mul_comm]
    exact Nat.div_add_mod m (n + 1)
  have hrlt : r < n + 1 := Nat.mod_lt m (by omega)
  have hqlt : q < n := by
    have hmn2 : m < n * n := by simpa [sq] using hmn
    have : q * (n + 1) < n * (n + 1) := by nlinarith
    exact (Nat.mul_lt_mul_right (by omega : 0 < n + 1)).mp this
  have hdvd1 : n + 1 ∣ m ^ 7 + 1 := (succ_dvd_pow7_succ n).trans hdvd
  have hroot : (pow7Mod r (n + 1) + 1) % (n + 1) = 0 := by
    rw [pow7Mod_eq, Nat.mod_add_mod]
    have hpow : (r ^ 7) % (n + 1) = (m ^ 7) % (n + 1) := by
      dsimp [r]
      exact (Nat.pow_mod m 7 (n + 1)).symm
    rw [Nat.add_mod, hpow, ← Nat.add_mod]
    exact Nat.mod_eq_zero_of_dvd hdvd1
  have hne := checkR_spec n (n + 1) 0 hcheck r (Nat.zero_le r) (by omega) hroot q hqlt
    (by rw [hqr]; exact hnm) (by rw [hqr]; simpa [sq] using hmn)
  apply hne
  rw [hqr, pow7Mod_eq, Nat.mod_add_mod]
  exact Nat.mod_eq_zero_of_dvd hdvd
