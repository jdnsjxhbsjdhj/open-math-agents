import OMAReductions.R_Erdos398_erdos_398_R1_H3_R2

/-!
Split tail 128 ≤ n at n = 400.
-/

namespace OMA.R_Erdos398_erdos_398_R1_H3_R2_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 128 ≤ n → n ≤ 400 → ∃ p k : ℕ, p.Prime ∧ n + k + 1 = p ∧ k ≤ n ∧ ¬ IsSquare ((k.factorial : ZMod p) * (k.factorial - (-1 : ZMod p) ^ k))

def H2 : Prop :=
  ∀ n : ℕ, 400 < n → ∃ p k : ℕ, p.Prime ∧ n + k + 1 = p ∧ k ≤ n ∧ ¬ IsSquare ((k.factorial : ZMod p) * (k.factorial - (-1 : ZMod p) ^ k))

theorem main : H1 → H2 → OMA.R_Erdos398_erdos_398_R1_H3_R2.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 400
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_Erdos398_erdos_398_R1_H3_R2_H2_R1
