import OMAReductions.R_wp_szymanski_s_conjecture_R1_H2_R1

/-!
Split tail 5 ≤ n at n = 305.
-/

namespace OMA.R_wp_szymanski_s_conjecture_R1_H2_R1_H2_R1

open OMA.S_wp_szymanski_s_conjecture

def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → n ≤ 305 → ∀ σ : Equiv.Perm (Fin n → Bool),
    ¬ (∀ v, hammingDist v (σ v) ≤ 1) →
    ¬ (∃ c : Fin n → Bool, ∀ v i, σ v i = xor (v i) (c i)) →
    IsRoutable n σ

def H2 : Prop :=
  ∀ n : ℕ, 305 < n → ∀ σ : Equiv.Perm (Fin n → Bool),
    ¬ (∀ v, hammingDist v (σ v) ≤ 1) →
    ¬ (∃ c : Fin n → Bool, ∀ v i, σ v i = xor (v i) (c i)) →
    IsRoutable n σ

theorem main : H1 → H2 → OMA.R_wp_szymanski_s_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 305
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_wp_szymanski_s_conjecture_R1_H2_R1_H2_R1
