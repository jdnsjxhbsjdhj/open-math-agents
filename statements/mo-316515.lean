import Mathlib

/- Pointwise Kaluza Klein reduction in an orthonormal frame. The scalar curvature computed from the Levi Civita connection of the frame with flat base, field strength F and fibre structure constants f equals minus one quarter F squared plus one quarter f squared. The extra constant vanishes exactly for abelian fibres. -/
namespace OMA.S_mo_316515

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Structure constants of the adapted frame: component k of the bracket of e_i and e_j. -/
def c (F : κ → ι → ι → ℝ) (f : κ → κ → κ → ℝ) : ι ⊕ κ → ι ⊕ κ → ι ⊕ κ → ℝ
  | .inl μ, .inl ν, .inr a => -F a μ ν
  | .inr a, .inr b, .inr d => f a b d
  | _, _, _ => 0

/-- Levi Civita coefficients from the Koszul formula for an orthonormal frame. -/
noncomputable def Γ {n : Type*} (C : n → n → n → ℝ) (i j k : n) : ℝ :=
  (C i j k - C j k i + C k i j) / 2

/-- Scalar curvature for constant structure constants. -/
noncomputable def scalar {n : Type*} [Fintype n] (C : n → n → n → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ m, (Γ C j j m * Γ C i m i - Γ C i j m * Γ C j m i - C i j m * Γ C m j i)

theorem main : ∀ (F : κ → ι → ι → ℝ) (f : κ → κ → κ → ℝ)
    (hF : ∀ a μ ν, F a μ ν = -F a ν μ)
    (hf1 : ∀ a b d, f a b d = -f b a d) (hf2 : ∀ a b d, f a b d = -f a d b),
    scalar (c F f) = -(1/4) * (∑ a, ∑ μ, ∑ ν, F a μ ν ^ 2)
        + (1/4) * (∑ a, ∑ b, ∑ d, f a b d ^ 2) ∧
    (scalar (c F f) = -(1/4) * (∑ a, ∑ μ, ∑ ν, F a μ ν ^ 2) ↔ ∀ a b d, f a b d = 0) := by
  sorry

end OMA.S_mo_316515
