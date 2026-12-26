import OMAReductions.R_WieferichMirimanoffPrime_isMirimanoffPrime_iff_R1_H1_R1

/-!
Proof of `WieferichMirimanoffPrime.isMirimanoffPrime_iff.R1.H1.R1.H1`:
for all `p ∈ [2, 300]` with `p ≠ 11`, `3 ^ (p - 1) % p ^ 2 ≠ 1`, so `p = 11`
is the unique Mirimanoff prime `≤ 300`.
-/

namespace Mirimanoff300Proof

private def powMod3 (m : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | k + 1 => (3 * powMod3 m k) % m

private theorem powMod3_eq (m : ℕ) : ∀ k, powMod3 m k = 3 ^ k % m
  | 0 => rfl
  | k + 1 => by
      rw [powMod3, powMod3_eq m k, pow_succ', Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private def checkOne (p : ℕ) : Bool :=
  if p ≤ 1 || 300 < p || p == 11 then true
  else decide (powMod3 (p * p) (p - 1) ≠ 1)

private def checkPow2 (lo : ℕ) : ℕ → Bool
  | 0 => checkOne lo
  | d + 1 => checkPow2 lo d && checkPow2 (lo + 2 ^ d) d

private theorem checkPow2_sound :
    ∀ d lo, checkPow2 lo d = true → ∀ p, lo ≤ p → p < lo + 2 ^ d → checkOne p = true
  | 0, lo, h, p, hlo, hhi => by
      have : p = lo := by omega
      subst this; exact h
  | d + 1, lo, h, p, hlo, hhi => by
      simp only [checkPow2, Bool.and_eq_true] at h
      by_cases hmid : p < lo + 2 ^ d
      · exact checkPow2_sound d lo h.1 p hlo hmid
      · exact checkPow2_sound d (lo + 2 ^ d) h.2 p (by omega) (by rw [Nat.pow_succ] at hhi; omega)

private theorem check_all : checkPow2 0 9 = true := by decide +kernel

private theorem mod_ne_one (p : ℕ) (hge : 2 ≤ p) (hle : p ≤ 300) (hne : p ≠ 11) :
    3 ^ (p - 1) % (p * p) ≠ 1 := by
  have hc := checkPow2_sound 9 0 check_all p (Nat.zero_le p) (by omega)
  have hcond : (p ≤ 1 || 300 < p || p == 11) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
    omega
  simp only [checkOne, hcond, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hc
  rwa [powMod3_eq] at hc

end Mirimanoff300Proof

theorem OMA.solution : OMA.R_WieferichMirimanoffPrime_isMirimanoffPrime_iff_R1_H1_R1.H1 := by
  intro p hle _ hmir
  by_cases h11 : p = 11
  · exact Or.inl h11
  · exfalso
    have hp : p.Prime := hmir.1
    have hge : 2 ≤ p := hp.two_le
    have hdvd : p ^ 2 ∣ 3 ^ (p - 1) - 1 := hmir.sq_dvd_pow_sub_one
    have hpow_pos : 1 ≤ 3 ^ (p - 1) := Nat.one_le_pow _ _ (by omega)
    have hmod_sub : (3 ^ (p - 1) - 1) % (p * p) = 0 := by
      have : p * p ∣ 3 ^ (p - 1) - 1 := by simpa [sq] using hdvd
      exact Nat.dvd_iff_mod_eq_zero.mp this
    have hmod_one : 3 ^ (p - 1) % (p * p) = 1 := by
      have hpp : 1 < p * p := by nlinarith
      have h1 : 3 ^ (p - 1) = (3 ^ (p - 1) - 1) + 1 := by omega
      rw [h1, Nat.add_mod, hmod_sub, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hpp]
    exact Mirimanoff300Proof.mod_ne_one p hge hle h11 hmod_one
