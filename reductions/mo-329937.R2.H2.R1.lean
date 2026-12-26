import OMAReductions.R_mo_329937_R2

/-!
Split tail 1 < n at n = 301.
-/

namespace OMA.R_mo_329937_R2_H2_R1

open OMA.S_mo_329937

def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 301 → ∀ T : Finset (Finset (Fin n)),
    IsLinear T → (∀ L ∈ T, 2 < L.card) →
    (∃ A ∈ T, ∃ B ∈ T, A.card ≠ B.card) →
    (∀ W : Finset (Fin n), W.card = 3 → ∃ A ∈ T, 2 ≤ (W ∩ A).card) →
    2 ≤ (T.filter (fun L => 3 < L.card)).card →
    (∀ L ∈ T, 3 < L.card → ∀ P : Finset (Finset (Fin n)),
      P.Nonempty → (∀ A ∈ P, A.card = 3) →
      IsLinear (T.erase L ∪ P) →
      ∃ c : Finset (Fin n) → Fin (n - 1),
      (∀ A ∈ (T.erase L ∪ P), ∀ B ∈ (T.erase L ∪ P), A ≠ B →
        (A ∩ B).Nonempty → c A ≠ c B) ∧
      ∀ i : Fin (n - 1), ∃ B ∈ T.erase L, (L ∩ B).Nonempty ∧ c B = i) →
    IsColorable T (n - 1)

def H2 : Prop :=
  ∀ n : ℕ, 301 < n → ∀ T : Finset (Finset (Fin n)),
    IsLinear T → (∀ L ∈ T, 2 < L.card) →
    (∃ A ∈ T, ∃ B ∈ T, A.card ≠ B.card) →
    (∀ W : Finset (Fin n), W.card = 3 → ∃ A ∈ T, 2 ≤ (W ∩ A).card) →
    2 ≤ (T.filter (fun L => 3 < L.card)).card →
    (∀ L ∈ T, 3 < L.card → ∀ P : Finset (Finset (Fin n)),
      P.Nonempty → (∀ A ∈ P, A.card = 3) →
      IsLinear (T.erase L ∪ P) →
      ∃ c : Finset (Fin n) → Fin (n - 1),
      (∀ A ∈ (T.erase L ∪ P), ∀ B ∈ (T.erase L ∪ P), A ≠ B →
        (A ∩ B).Nonempty → c A ≠ c B) ∧
      ∀ i : Fin (n - 1), ∃ B ∈ T.erase L, (L ∩ B).Nonempty ∧ c B = i) →
    IsColorable T (n - 1)

theorem main : H1 → H2 → OMA.R_mo_329937_R2.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 301
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_mo_329937_R2_H2_R1
