import Mathlib

/- The algebra behind the use of Wu classes to obstruct smooth structures on closed 4 manifolds. The intersection form is a unimodular symmetric integer matrix Q and the Wu class v2 is the class with x Q x = x Q v mod 2 for all x. It exists, is unique mod 2, is determined by the form alone (hence a homotopy invariant, natural under change of basis), and vanishes mod 2 exactly when the form is even, so that w2 = v2 = 0 for a simply connected manifold with even form. The E8 matrix is even, unimodular and positive definite, so its Wu class vanishes and its signature is 8, which is not divisible by 16. Freedman realises E8 by a closed topological manifold and Rokhlin forbids a smooth one; these two theorems are cited and are not formalised. -/
namespace OMA.S_mo_229159

open Matrix

def IsWu {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ℤ) : Prop :=
  ∀ x : Fin n → ℤ, (2 : ℤ) ∣ x ⬝ᵥ Q *ᵥ x - x ⬝ᵥ Q *ᵥ v

def E8 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![2, -1, 0, 0, 0, 0, 0, 0;
    -1, 2, -1, 0, 0, 0, 0, 0;
    0, -1, 2, -1, 0, 0, 0, 0;
    0, 0, -1, 2, -1, 0, 0, 0;
    0, 0, 0, -1, 2, -1, 0, -1;
    0, 0, 0, 0, -1, 2, -1, 0;
    0, 0, 0, 0, 0, -1, 2, 0;
    0, 0, 0, 0, -1, 0, 0, 2]

theorem main :
    (∀ (n : ℕ) (Q : Matrix (Fin n) (Fin n) ℤ), Q.IsSymm → IsUnit Q.det →
      (∃ v, IsWu Q v) ∧
      (∀ v v', IsWu Q v → IsWu Q v' → ∀ i, (2 : ℤ) ∣ v i - v' i) ∧
      (∀ v, IsWu Q v → ((∀ i, (2 : ℤ) ∣ v i) ↔ ∀ x : Fin n → ℤ, (2 : ℤ) ∣ x ⬝ᵥ Q *ᵥ x)) ∧
      (∀ (P : Matrix (Fin n) (Fin n) ℤ) v, IsWu Q (P *ᵥ v) → IsUnit P.det → IsWu (Pᵀ * Q * P) v)) ∧
    E8.IsSymm ∧ E8.det = 1 ∧ (∀ x : Fin 8 → ℤ, x ≠ 0 → 0 < x ⬝ᵥ E8 *ᵥ x) ∧
    (∀ x : Fin 8 → ℤ, (2 : ℤ) ∣ x ⬝ᵥ E8 *ᵥ x) ∧ IsWu E8 0 ∧ ¬ (16 : ℤ) ∣ 8 ∧
    (∀ P : Matrix (Fin 8) (Fin 8) ℤ, Pᵀ * P ≠ E8) := by
  sorry

end OMA.S_mo_229159
