import Mathlib

/- Zariski's lemma for a reducible special fiber and resulting non-injectivity of the vertical divisor quotient map into the generic fiber, modeling the kernel of Pic(X) tensor Q to Pic(X_K) tensor Q for a regular proper arithmetic surface with a reducible special fiber (mo-245700). Higher motivic cohomology groups H^i_mot(-, Q(j)) are not formalized here. -/
namespace OMA.S_mo_245700

def quadForm {n : ℕ} (M : Fin n → Fin n → ℚ) (x : Fin n → ℚ) : ℚ :=
  ∑ i : Fin n, ∑ j : Fin n, x i * M i j * x j

theorem main :
    ∀ (n : ℕ) (hn : 2 ≤ n) (m : Fin n → ℚ) (M : Fin n → Fin n → ℚ),
      (∀ i, 0 < m i) →
      (∀ i j, M i j = M j i) →
      (∀ i j, i ≠ j → 0 ≤ M i j) →
      (∀ i, ∑ j : Fin n, M i j * m j = 0) →
      (∀ x : Fin n → ℚ,
        quadForm M x = -(1 / 2 : ℚ) * ∑ i : Fin n, ∑ j : Fin n,
          M i j * m i * m j * (x i / m i - x j / m j) ^ 2) ∧
      (∀ x : Fin n → ℚ, quadForm M x ≤ 0) ∧
      (∃ i : Fin n,
        Submodule.Quotient.mk (p := Submodule.span ℚ {m}) (Pi.single i (1 : ℚ)) ≠ 0) := by
  sorry

end OMA.S_mo_245700
