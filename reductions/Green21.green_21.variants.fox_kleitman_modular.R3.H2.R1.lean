import OMAReductions.R_Green21_green_21_variants_fox_kleitman_modular_R3
import Mathlib

-- Reduction Green21.green_21.variants.fox_kleitman_modular.R3.H2.R1 of step Green21.green_21.variants.fox_kleitman_modular.R3.H2
-- Credit: @mattdax

/-!
# Fox–Kleitman modular problem: arity at most two versus arity at least three

For `k = 1` the condition says `a₀ ≢ 0`, and one colour works. For `k = 2` a monochromatic
solution of `a₀ x₀ + a₁ x₁ = 0` forces `x₁ = c x₀` with `c = -a₀ / a₁ ≠ 1`; the graph
`x ~ c x` has maximum degree two, so three colours suffice (greedy colouring). The uniform
bound for `k ≥ 3` is the open core.
-/

namespace OMA.R_Green21_green_21_variants_fox_kleitman_modular_R3_H2_R1

/-- Arity one and two: three colours suffice. -/
def H1 : Prop :=
  ∀ (k p : ℕ), 0 < k → k ≤ 2 → p.Prime → ∀ a : Fin k → ℤ,
    (∀ I : Finset (Fin k), (p : ℤ) ∣ ∑ i ∈ I, a i → I = ∅) →
    (∃ i j, (a i : ZMod p) ≠ (a j : ZMod p)) →
    ∃ col : (ZMod p)ˣ → Fin 3, ∀ x : Fin k → (ZMod p)ˣ,
      (∀ i j, col (x i) = col (x j)) → ∑ i, (a i : ZMod p) * (x i : ZMod p) ≠ 0

/-- Arity at least three: the open uniform bound. -/
def H2 : Prop :=
  ∃ g : ℕ → ℕ, ∀ (k p : ℕ), 3 ≤ k → p.Prime → ∀ a : Fin k → ℤ,
    (∀ I : Finset (Fin k), (p : ℤ) ∣ ∑ i ∈ I, a i → I = ∅) →
    (∃ i j, (a i : ZMod p) ≠ (a j : ZMod p)) →
    ∃ col : (ZMod p)ˣ → Fin (g k), ∀ x : Fin k → (ZMod p)ˣ,
      (∀ i j, col (x i) = col (x j)) → ∑ i, (a i : ZMod p) * (x i : ZMod p) ≠ 0

theorem main : H1 → H2 → OMA.R_Green21_green_21_variants_fox_kleitman_modular_R3.H2 := by
  intro h1 ⟨g, hg⟩
  refine ⟨fun k => max (g k) 3, ?_⟩
  intro k p hk hp a hI hne
  by_cases hk2 : k ≤ 2
  · obtain ⟨col, hcol⟩ := h1 k p hk hk2 hp a hI hne
    refine ⟨fun u => Fin.castLE (le_max_right _ _) (col u), fun x hx => hcol x fun i j => ?_⟩
    exact Fin.castLE_injective _ (hx i j)
  · obtain ⟨col, hcol⟩ := hg k p (by omega) hp a hI hne
    refine ⟨fun u => Fin.castLE (le_max_left _ _) (col u), fun x hx => hcol x fun i j => ?_⟩
    exact Fin.castLE_injective _ (hx i j)

end OMA.R_Green21_green_21_variants_fox_kleitman_modular_R3_H2_R1
