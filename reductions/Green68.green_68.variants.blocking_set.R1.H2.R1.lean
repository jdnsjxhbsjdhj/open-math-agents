import OMAReductions.R_Green68_green_68_variants_blocking_set_R1

/-!
Split H2 at d = 300.
-/

namespace OMA.R_Green68_green_68_variants_blocking_set_R1_H2_R1

def H1 : Prop :=
  ∀ d : ℕ, d ≤ 300 → ∃ δ : ℝ, 0 < δ ∧ ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
    ∀ (F : MvPolynomial (Fin 3) (ZMod p)) (e : ℕ),
      F ≠ 0 → e ≤ d → F.IsHomogeneous e →
      (∀ W : Submodule (ZMod p) (Fin 3 → ZMod p), Module.finrank (ZMod p) W = 2 →
        ∃ x : Projectivization (ZMod p) (Fin 3 → ZMod p),
          x.submodule ≤ W ∧ MvPolynomial.eval x.rep F ≠ 0) →
      δ * (p : ℝ) ^ 2 ≤
        (Set.ncard {W : Submodule (ZMod p) (Fin 3 → ZMod p) |
          Module.finrank (ZMod p) W = 2 ∧
          ∀ x : Projectivization (ZMod p) (Fin 3 → ZMod p),
            x.submodule ≤ W → MvPolynomial.eval x.rep F ≠ 0} : ℝ)

def H2 : Prop :=
  ∀ d : ℕ, 300 < d → ∃ δ : ℝ, 0 < δ ∧ ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
    ∀ (F : MvPolynomial (Fin 3) (ZMod p)) (e : ℕ),
      F ≠ 0 → e ≤ d → F.IsHomogeneous e →
      (∀ W : Submodule (ZMod p) (Fin 3 → ZMod p), Module.finrank (ZMod p) W = 2 →
        ∃ x : Projectivization (ZMod p) (Fin 3 → ZMod p),
          x.submodule ≤ W ∧ MvPolynomial.eval x.rep F ≠ 0) →
      δ * (p : ℝ) ^ 2 ≤
        (Set.ncard {W : Submodule (ZMod p) (Fin 3 → ZMod p) |
          Module.finrank (ZMod p) W = 2 ∧
          ∀ x : Projectivization (ZMod p) (Fin 3 → ZMod p),
            x.submodule ≤ W → MvPolynomial.eval x.rep F ≠ 0} : ℝ)

theorem main : H1 → H2 → OMA.R_Green68_green_68_variants_blocking_set_R1.H2 := by
  intro h1 h2 d
  by_cases hle : d ≤ 300
  · exact h1 d hle
  · exact h2 d (by omega)

end OMA.R_Green68_green_68_variants_blocking_set_R1_H2_R1
