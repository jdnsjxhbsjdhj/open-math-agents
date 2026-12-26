import OMAReductions.R_Erdos398_erdos_398_R2_H1_R1
import Mathlib

/-!
# Proof of `Erdos398.erdos_398.R2.H1.R1.H1`

For `8 < p ≤ 308`, direct modular factorial verification shows that `p = 13` is the unique
integer in `(8, 308]` satisfying `p ^ 2 ∣ (p - 1)! + 1`, and for `p = 13` the quotient
`(12! + 1) / 169 = 2834329` lies strictly between `1683 ^ 2` and `1684 ^ 2`, so it is not a square.
-/

private def factMod : ℕ → ℕ → ℕ
  | 0, m => 1 % m
  | n + 1, m => ((n + 1) * factMod n m) % m

private theorem factMod_eq (n m : ℕ) : factMod n m = n.factorial % m := by
  induction n with
  | zero => simp [factMod]
  | succ n ih =>
    simp only [factMod, Nat.factorial_succ, ih, Nat.mul_mod_mod]

private def okWilson (p : ℕ) : Bool :=
  p == 13 || (factMod (p - 1) (p * p) + 1) % (p * p) != 0

private def checkRange : ℕ → ℕ → ℕ → Bool
  | 0, lo, hi => lo >= hi
  | d + 1, lo, hi =>
    if lo >= hi then true
    else if lo + 1 = hi then okWilson lo
    else
      let mid := (lo + hi) / 2
      checkRange d lo mid && checkRange d mid hi

private theorem checkRange_spec :
    ∀ d lo hi, checkRange d lo hi = true → ∀ p, lo ≤ p → p < hi → okWilson p = true := by
  intro d
  induction d with
  | zero =>
    intro lo hi h p hlo hhi
    simp [checkRange] at h
    omega
  | succ d ih =>
    intro lo hi h p hlo hhi
    unfold checkRange at h
    split_ifs at h with h1 h2
    · omega
    · have hp : p = lo := by omega
      subst hp
      exact h
    · simp only [Bool.and_eq_true] at h
      by_cases hlt : p < (lo + hi) / 2
      · exact ih lo ((lo + hi) / 2) h.1 p hlo hlt
      · exact ih ((lo + hi) / 2) hi h.2 p (by omega) hhi

private theorem check_9_69 : checkRange 7 9 69 = true := by decide +kernel
private theorem check_69_129 : checkRange 7 69 129 = true := by decide +kernel
private theorem check_129_189 : checkRange 7 129 189 = true := by decide +kernel
private theorem check_189_249 : checkRange 7 189 249 = true := by decide +kernel
private theorem check_249_309 : checkRange 7 249 309 = true := by decide +kernel

private theorem ok_all (p : ℕ) (hlo : 8 < p) (hhi : p ≤ 308) : okWilson p = true := by
  by_cases h1 : p < 69
  · exact checkRange_spec 7 9 69 check_9_69 p (by omega) h1
  · by_cases h2 : p < 129
    · exact checkRange_spec 7 69 129 check_69_129 p (by omega) h2
    · by_cases h3 : p < 189
      · exact checkRange_spec 7 129 189 check_129_189 p (by omega) h3
      · by_cases h4 : p < 249
        · exact checkRange_spec 7 189 249 check_189_249 p (by omega) h4
        · exact checkRange_spec 7 249 309 check_249_309 p (by omega) (by omega)

theorem OMA.solution : OMA.R_Erdos398_erdos_398_R2_H1_R1.H1 := by
  intro p hlo hhi _hp hdvd k
  have hok := ok_all p hlo hhi
  unfold okWilson at hok
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hok
  rcases hok with rfl | hne
  · have hval : ((13 - 1).factorial + 1) / 13 ^ 2 = 2834329 := by decide +kernel
    rw [hval]
    by_cases hk : k ≤ 1683
    · nlinarith
    · nlinarith
  · exfalso
    apply hne
    have hsq : p * p ∣ (p - 1).factorial + 1 := by simpa [sq] using hdvd
    rw [factMod_eq, Nat.mod_add_mod]
    exact Nat.mod_eq_zero_of_dvd hsq
