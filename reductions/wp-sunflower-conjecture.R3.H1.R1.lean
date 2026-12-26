import OMAReductions.R_wp_sunflower_conjecture_R3

/-!
Split H1 interval 2 < r at r = 302.
-/

namespace OMA.R_wp_sunflower_conjecture_R3_H1_R1

def H1 : Prop :=
  ∀ r : ℕ, 2 < r → r ≤ 302 → ∃ C₀ K : ℕ, ∀ C : ℕ, C₀ ≤ C → ∀ k n : ℕ, K ≤ k →
    ∀ F : Finset (Finset (Fin n)), (∀ A ∈ F, A.card = k) → C ^ k < F.card →
      (∀ S : Finset (Fin n), S.Nonempty →
        (F.filter (fun A => S ⊆ A)).card ≤ C ^ (k - S.card)) →
        ∃ G : Finset (Finset (Fin n)), G ⊆ F ∧ G.card = r ∧
          ∃ Y : Finset (Fin n), ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = Y

def H2 : Prop :=
  ∀ r : ℕ, 302 < r → ∃ C₀ K : ℕ, ∀ C : ℕ, C₀ ≤ C → ∀ k n : ℕ, K ≤ k →
    ∀ F : Finset (Finset (Fin n)), (∀ A ∈ F, A.card = k) → C ^ k < F.card →
      (∀ S : Finset (Fin n), S.Nonempty →
        (F.filter (fun A => S ⊆ A)).card ≤ C ^ (k - S.card)) →
        ∃ G : Finset (Finset (Fin n)), G ⊆ F ∧ G.card = r ∧
          ∃ Y : Finset (Fin n), ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = Y

theorem main : H1 → H2 → OMA.R_wp_sunflower_conjecture_R3.H1 := by
  intro h1 h2 r hlo
  by_cases hle : r ≤ 302
  · exact h1 r hlo hle
  · exact h2 r (by omega)

end OMA.R_wp_sunflower_conjecture_R3_H1_R1
