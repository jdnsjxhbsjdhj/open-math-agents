import OMAReductions.R_OeisA103662_conjecture_variants_a_40_R1_H1_R1

/-!
Split H1 at k = 300.
-/

namespace OMA.R_OeisA103662_conjecture_variants_a_40_R1_H1_R1_H1_R1

open OMA.R_OeisA103662_conjecture_variants_a_40_R1 (zero_mem_digits_of_div_mod_zero)

def H1 : Prop :=
  ∀ k s : ℕ, k ≤ 300 → 1024 ≤ k → ¬ 5 ∣ k →
    s < 10 ^ 229 → 2 ^ 229 ∣ s →
    s ≡ 2 ^ (40 * (k % 5 ^ 227)) [MOD 5 ^ 229] →
    (∀ i < 229, (s / 10 ^ i) % 10 ≠ 0) →
    0 ∈ Nat.digits 10 (2 ^ (40 * k))

def H2 : Prop :=
  ∀ k s : ℕ, 300 < k → 1024 ≤ k → ¬ 5 ∣ k →
    s < 10 ^ 229 → 2 ^ 229 ∣ s →
    s ≡ 2 ^ (40 * (k % 5 ^ 227)) [MOD 5 ^ 229] →
    (∀ i < 229, (s / 10 ^ i) % 10 ≠ 0) →
    0 ∈ Nat.digits 10 (2 ^ (40 * k))

theorem main : H1 → H2 → OMA.R_OeisA103662_conjecture_variants_a_40_R1_H1_R1.H1 := by
  intro h1 h2 k s
  by_cases hle : k ≤ 300
  · exact h1 k s hle
  · exact h2 k s (by omega)

end OMA.R_OeisA103662_conjecture_variants_a_40_R1_H1_R1_H1_R1
