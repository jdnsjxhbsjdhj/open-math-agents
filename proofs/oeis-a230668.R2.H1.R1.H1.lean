import OMAReductions.R_oeis_a230668_R2_H1_R1

/-!
Proof of `oeis-a230668.R2.H1.R1.H1`: no odd `m ≤ 300` has all five consecutive
odd integers `m, m + 2, m + 4, m + 6, m + 8` satisfying `Good`.
-/

namespace A230668R2Proof

open OMA.S_oeis_a230668

private def powMod2 (m : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | k + 1 => (2 * powMod2 m k) % m

private theorem powMod2_eq (m : ℕ) : ∀ k, powMod2 m k = 2 ^ k % m
  | 0 => rfl
  | k + 1 => by
      rw [powMod2, powMod2_eq m k, pow_succ', Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private def hasSmallOddDiv (k : ℕ) : ℕ → Bool
  | 0 => false
  | j + 1 => decide (2 * j + 3 < k ∧ k % (2 * j + 3) = 0) || hasSmallOddDiv k j

private theorem hasSmallOddDiv_not_prime (k : ℕ) :
    ∀ n, hasSmallOddDiv k n = true → ¬ k.Prime
  | 0, h => by simp [hasSmallOddDiv] at h
  | n + 1, h => by
      simp only [hasSmallOddDiv, Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨hlt, hmod⟩ | hrest
      · intro hp
        have hdvd : (2 * n + 3) ∣ k := Nat.dvd_iff_mod_eq_zero.mpr hmod
        rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hs <;> omega
      · exact hasSmallOddDiv_not_prime k n hrest

private def isNotGood (k : ℕ) : Bool :=
  if k ≤ 1 then true
  else hasSmallOddDiv k 8 && decide (powMod2 k (k - 1) ≠ 1)

private theorem isNotGood_sound (k : ℕ) (h : isNotGood k = true) : ¬ Good k := by
  unfold isNotGood at h
  split at h
  next hle =>
    intro hg
    rcases hg with hp | ⟨hgt, _⟩
    · have := hp.two_le; omega
    · omega
  next hgt =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    intro hg
    rcases hg with hp | ⟨_, hpow⟩
    · exact hasSmallOddDiv_not_prime k 8 h.1 hp
    · rw [powMod2_eq] at h
      exact h.2 hpow

private def checkOddIdx (j : ℕ) : Bool :=
  if 150 ≤ j then true
  else
    let m := 2 * j + 1
    isNotGood m || isNotGood (m + 2) || isNotGood (m + 4) || isNotGood (m + 6) || isNotGood (m + 8)

private def checkPow2 (lo : ℕ) : ℕ → Bool
  | 0 => checkOddIdx lo
  | d + 1 => checkPow2 lo d && checkPow2 (lo + 2 ^ d) d

private theorem checkPow2_sound :
    ∀ d lo, checkPow2 lo d = true → ∀ j, lo ≤ j → j < lo + 2 ^ d → checkOddIdx j = true
  | 0, lo, h, j, hlo, hhi => by
      have : j = lo := by omega
      subst this; exact h
  | d + 1, lo, h, j, hlo, hhi => by
      simp only [checkPow2, Bool.and_eq_true] at h
      by_cases hmid : j < lo + 2 ^ d
      · exact checkPow2_sound d lo h.1 j hlo hmid
      · exact checkPow2_sound d (lo + 2 ^ d) h.2 j (by omega) (by rw [Nat.pow_succ] at hhi; omega)

private theorem check_all : checkPow2 0 8 = true := by decide +kernel

end A230668R2Proof

theorem OMA.solution : OMA.R_oeis_a230668_R2_H1_R1.H1 := by
  intro m hle hodd _ hgood
  exfalso
  rcases hodd with ⟨j, rfl⟩
  have hj : j < 150 := by omega
  have hnotge : ¬ 150 ≤ j := by omega
  have hc := A230668R2Proof.checkPow2_sound 8 0 A230668R2Proof.check_all j (Nat.zero_le j) (by omega)
  simp only [A230668R2Proof.checkOddIdx, hnotge, ↓reduceIte, Bool.or_eq_true] at hc
  rcases hc with ((((h0 | h1) | h2) | h3) | h4)
  · exact A230668R2Proof.isNotGood_sound _ h0 (by simpa using hgood 0 (by omega))
  · exact A230668R2Proof.isNotGood_sound _ h1 (by simpa using hgood 1 (by omega))
  · exact A230668R2Proof.isNotGood_sound _ h2 (by simpa using hgood 2 (by omega))
  · exact A230668R2Proof.isNotGood_sound _ h3 (by simpa using hgood 3 (by omega))
  · exact A230668R2Proof.isNotGood_sound _ h4 (by simpa using hgood 4 (by omega))
