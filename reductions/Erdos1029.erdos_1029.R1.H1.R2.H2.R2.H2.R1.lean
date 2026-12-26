import OMAReductions.R_Erdos1029_erdos_1029_R1_H1_R2_H2_R2

/-!
Split tail 2 ≤ a at a = 302.
-/

namespace OMA.R_Erdos1029_erdos_1029_R1_H1_R2_H2_R2_H2_R1

open SimpleGraph

def H1 : Prop :=
  ∀ a : ℕ, 2 ≤ a → a ≤ 302 → ∃ M : ℕ, ∀ s : ℕ, M ≤ s →
    let k := 2 * (2 * s)
    let n := a * (k * 2 ^ (2 * s))
    ∃ (N : ℕ) (G : SimpleGraph (Fin N)) (ℋ : Finset (Finset (Fin N))) (q : ℝ),
      0 ≤ q ∧ q ≤ 1 ∧
      (∀ S ∈ ℋ, S.card = k) ∧
      (∀ S : Finset (Fin N), (G.IsNClique k S ∨ Gᶜ.IsNClique k S) → S ∈ ℋ) ∧
      (n : ℝ) ≤ (N : ℝ) * q - (ℋ.card : ℝ) * q ^ k

def H2 : Prop :=
  ∀ a : ℕ, 302 < a → ∃ M : ℕ, ∀ s : ℕ, M ≤ s →
    let k := 2 * (2 * s)
    let n := a * (k * 2 ^ (2 * s))
    ∃ (N : ℕ) (G : SimpleGraph (Fin N)) (ℋ : Finset (Finset (Fin N))) (q : ℝ),
      0 ≤ q ∧ q ≤ 1 ∧
      (∀ S ∈ ℋ, S.card = k) ∧
      (∀ S : Finset (Fin N), (G.IsNClique k S ∨ Gᶜ.IsNClique k S) → S ∈ ℋ) ∧
      (n : ℝ) ≤ (N : ℝ) * q - (ℋ.card : ℝ) * q ^ k

theorem main : H1 → H2 → OMA.R_Erdos1029_erdos_1029_R1_H1_R2_H2_R2.H2 := by
  intro h1 h2 a hlo
  by_cases hle : a ≤ 302
  · exact h1 a hlo hle
  · exact h2 a (by omega)

end OMA.R_Erdos1029_erdos_1029_R1_H1_R2_H2_R2_H2_R1
