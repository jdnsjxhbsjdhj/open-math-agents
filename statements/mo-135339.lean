import Mathlib

/-!
# Self-Dual / Anti-Self-Dual Splitting in 4D, BPS Bound, and CP^2 Instanton Dims

Source: https://mathoverflow.net/q/135339 (question body and answer comments).

The question asks about anti-self-dual (ASD) connections on principal `SU(2)`
bundles over `CP^2`, and the comments cite Donaldson-Kronheimer's computation
of the moduli space dimensions and `c_2 = 1` emptiness on `CP^2`.

We formalize the exact 4-dimensional Hodge-star splitting, Yang-Mills BPS
energy inequality, and Donaldson-Kronheimer dimension formula on `CP^2`:
1. Hodge star `⋆ : (Fin 6 → ℝ) → (Fin 6 → ℝ)` on `Λ^2(ℝ^4)` (in the basis
   `e_12, e_13, e_14, e_34, e_42, e_23`): `⋆` is an involution (`⋆ (⋆ F) = F`)
   and an isometry (`normSq (⋆ F) = normSq F`).
2. Orthogonal self-dual / anti-self-dual decomposition: setting
   `F_+ = (F + ⋆F)/2` and `F_- = (F - ⋆F)/2`, we have `F = F_+ + F_-`,
   `⋆ F_+ = F_+`, `⋆ F_- = -F_-`, orthogonality `dot F_+ F_- = 0`,
   Yang-Mills energy `normSq F = normSq F_+ + normSq F_-`, and topological
   charge `charge F = normSq F_- - normSq F_+` (matching `∫ tr(F ∧ F)`).
3. BPS energy bound: `|charge F| ≤ normSq F`, with equality
   `normSq F = charge F ↔ F_+ = 0` (i.e. `⋆ F = -F`, anti-self-dual!) and
   `normSq F = -charge F ↔ F_- = 0` (i.e. `⋆ F = F`, self-dual!).
4. Donaldson-Kronheimer virtual dimension `dkDim b₁ b₂p k = 8k - 3(1 - b₁ + b₂p)`:
   on `S^4` (`b₁ = 0, b₂p = 0`), `dkDim 0 0 k = 8k - 3` (`k = 1 → 5`);
   on `CP^2` (`b₁ = 0, b₂p = 1`), `dkDim 0 1 k = 8k - 6` (`k = 0 → -6`, `k = 1 → 2`,
   `k = 2 → 10`), and `dkDim 0 1 k ≥ 0 ↔ k ≥ 1` for `k : ℤ`.

Not stated: infinite-dimensional gauge orbit spaces, ADHM/twistor description
of ASD instantons on `CP^2`, and Donaldson-Kronheimer's proof that the `k = 1`
moduli space on `CP^2` is empty.

Credit: @yhay81
-/

namespace OMA.S_mo_135339

/-- Hodge star on `Λ²(ℝ⁴)` in basis `(e₁₂, e₁₃, e₁₄, e₃₄, e₄₂, e₂₃)`. -/
def hodgeStar4 (F : Fin 6 → ℝ) : Fin 6 → ℝ
  | 0 => F 3
  | 1 => F 4
  | 2 => F 5
  | 3 => F 0
  | 4 => F 1
  | 5 => F 2

/-- Euclidean inner product on `Λ²(ℝ⁴)`. -/
def dot6 (F G : Fin 6 → ℝ) : ℝ :=
  ∑ i : Fin 6, F i * G i

/-- Squared Euclidean norm (Yang-Mills energy density) on `Λ²(ℝ⁴)`. -/
def normSq6 (F : Fin 6 → ℝ) : ℝ :=
  dot6 F F

/-- Self-dual projection `F_+ = (F + ⋆F)/2`. -/
noncomputable def sdPart (F : Fin 6 → ℝ) : Fin 6 → ℝ :=
  fun i => (F i + hodgeStar4 F i) / 2

/-- Anti-self-dual projection `F_- = (F - ⋆F)/2`. -/
noncomputable def asdPart (F : Fin 6 → ℝ) : Fin 6 → ℝ :=
  fun i => (F i - hodgeStar4 F i) / 2

/-- Donaldson-Kronheimer virtual dimension `8k - 3(1 - b₁ + b₂⁺)` of `SU(2)` ASD moduli. -/
def dkDim (b1 b2p k : ℤ) : ℤ :=
  8 * k - 3 * (1 - b1 + b2p)

theorem main : (∀ F : Fin 6 → ℝ, hodgeStar4 (hodgeStar4 F) = F ∧ normSq6 (hodgeStar4 F) = normSq6 F) ∧ (∀ F : Fin 6 → ℝ, sdPart F + asdPart F = F ∧ hodgeStar4 (sdPart F) = sdPart F ∧ hodgeStar4 (asdPart F) = -asdPart F ∧ dot6 (sdPart F) (asdPart F) = 0 ∧ normSq6 F = normSq6 (sdPart F) + normSq6 (asdPart F) ∧ 0 ≤ normSq6 (sdPart F) ∧ 0 ≤ normSq6 (asdPart F)) ∧ (∀ F : Fin 6 → ℝ, |normSq6 (asdPart F) - normSq6 (sdPart F)| ≤ normSq6 F ∧ (normSq6 F = normSq6 (asdPart F) - normSq6 (sdPart F) ↔ hodgeStar4 F = -F) ∧ (normSq6 F = -(normSq6 (asdPart F) - normSq6 (sdPart F)) ↔ hodgeStar4 F = F)) ∧ (dkDim 0 0 1 = 5 ∧ dkDim 0 1 0 = -6 ∧ dkDim 0 1 1 = 2 ∧ dkDim 0 1 2 = 10 ∧ ∀ k : ℤ, 0 ≤ dkDim 0 1 k ↔ 1 ≤ k) := by sorry

end OMA.S_mo_135339
