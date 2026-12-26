import OMAReductions.R_Selfridge_selfridge_conjecture_R1_H2_R2_H1_R1

/-!
# Proof of `Selfridge.selfridge_conjecture.R1.H2.R2.H1.R1.H1`

No odd prime `p ≤ 300` satisfies the Wieferich-cube congruence `2 ^ (p - 1) ≡ 1 [MOD p ^ 3]`
(indeed, the smallest Wieferich prime is `1093`). Using a linear-step modular exponentiation
helper proved equivalent to `b ^ e % m`, kernel decision eliminates all odd primes `p ≤ 300`.
-/

namespace OMA.P_Selfridge_selfridge_conjecture_R1_H2_R2_H1_R1_H1

private def modPow (b : ℕ) : ℕ → ℕ → ℕ
  | 0, m => 1 % m
  | e + 1, m => (b * modPow b e m) % m

private lemma modPow_eq (b e m : ℕ) : modPow b e m = b ^ e % m := by
  induction e with
  | zero => simp [modPow]
  | succ e ih =>
    simp only [modPow, ih, pow_succ', Nat.mul_mod, Nat.mod_mod]

private lemma no_wieferich_cube : ∀ p : Fin 301,
    p.val.Prime → p.val ≠ 2 → modPow 2 (p.val - 1) (p.val ^ 3) ≠ 1 % (p.val ^ 3) := by
  decide +kernel

end OMA.P_Selfridge_selfridge_conjecture_R1_H2_R2_H1_R1_H1

theorem OMA.solution : OMA.R_Selfridge_selfridge_conjecture_R1_H2_R2_H1_R1.H1 := by
  intro prime hle hprime hne2 _ hcong
  have hneq := OMA.P_Selfridge_selfridge_conjecture_R1_H2_R2_H1_R1_H1.no_wieferich_cube
    ⟨prime, by omega⟩ hprime hne2
  rw [OMA.P_Selfridge_selfridge_conjecture_R1_H2_R2_H1_R1_H1.modPow_eq] at hneq
  exact absurd hcong hneq
