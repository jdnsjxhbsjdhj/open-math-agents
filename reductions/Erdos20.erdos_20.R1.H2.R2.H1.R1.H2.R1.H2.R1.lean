import OMAReductions.R_Erdos20_erdos_20_R1_H2_R2_H1_R1_H2_R1

/-!
Split tail 3 ≤ r at r = 303.
-/

namespace OMA.R_Erdos20_erdos_20_R1_H2_R2_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ r : ℕ, 3 ≤ r → r ≤ 303 → ∃ D : ℕ, 1 ≤ D ∧ ∀ L : ℕ, ∃ N : ℕ, L ≤ N ∧
    ∀ μ : Fin N → ℕ, Antitone μ → (∑ a : Fin N, μ a = N) →
      ∀ V : Finset (Fin N → Fin N),
        (∀ v ∈ V, ∀ a : Fin N,
          (Finset.univ.filter (fun j : Fin N => v j = a)).card = μ a) →
        (∀ w : Fin r → Fin N → Fin N, (∀ i, w i ∈ V) →
          (∀ j, (∀ a b, w a j = w b j) ∨ Function.Injective (fun i => w i j)) →
          ∀ a b, w a = w b) → V.card ≤ D ^ N

def H2 : Prop :=
  ∀ r : ℕ, 303 < r → ∃ D : ℕ, 1 ≤ D ∧ ∀ L : ℕ, ∃ N : ℕ, L ≤ N ∧
    ∀ μ : Fin N → ℕ, Antitone μ → (∑ a : Fin N, μ a = N) →
      ∀ V : Finset (Fin N → Fin N),
        (∀ v ∈ V, ∀ a : Fin N,
          (Finset.univ.filter (fun j : Fin N => v j = a)).card = μ a) →
        (∀ w : Fin r → Fin N → Fin N, (∀ i, w i ∈ V) →
          (∀ j, (∀ a b, w a j = w b j) ∨ Function.Injective (fun i => w i j)) →
          ∀ a b, w a = w b) → V.card ≤ D ^ N

theorem main : H1 → H2 → OMA.R_Erdos20_erdos_20_R1_H2_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 r hlo
  by_cases hle : r ≤ 303
  · exact h1 r hlo hle
  · exact h2 r (by omega)

end OMA.R_Erdos20_erdos_20_R1_H2_R2_H1_R1_H2_R1_H2_R1
