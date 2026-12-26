import Mathlib

namespace OMA.S_mo_110728

def IsCurv {n : ℕ} (R : Fin n → Fin n → Fin n → Fin n → ℝ) : Prop :=
  (∀ a b c d, R a b c d = -R b a c d) ∧ (∀ a b c d, R a b c d = -R a b d c) ∧
  (∀ a b c d, R a b c d = R c d a b) ∧ (∀ a b c d, R a b c d + R b c a d + R c a b d = 0)

def Ric {n : ℕ} (R : Fin n → Fin n → Fin n → Fin n → ℝ) (b d : Fin n) : ℝ := ∑ a, R a b a d

theorem main : (∀ R : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ, IsCurv R → (∀ b d, Ric R b d = 0) → ∀ a b c d, R a b c d = 0) ∧
    (∀ n : ℕ, 4 ≤ n → ∃ R : Fin n → Fin n → Fin n → Fin n → ℝ, IsCurv R ∧ (∀ b d, Ric R b d = 0) ∧ ∃ a b c d, R a b c d ≠ 0) := by
  sorry

end OMA.S_mo_110728
