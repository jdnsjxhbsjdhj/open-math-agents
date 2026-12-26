import Mathlib

/-!
# Veblen Fixed-Point Hierarchies, Simultaneous Fixed Points, and Iterated Critical Ordinals

Source: https://mathoverflow.net/questions/371129

We formalize the foundational fixed-point machinery underlying Veblen functions and their
iterated diagonalizations on ordinals (`Ordinal.{0}`):
1. Normal ordinal functions (`IsNormalFun`) and closed unbounded (club) classes (`IsClub`),
   together with the canonical enumeration `enumClub` of any club class.
2. The binary Veblen hierarchy `veblen f₀ α β` starting from any normal base function `f₀`
   with `0 < f₀ 0`, where `veblen f₀ 0 = f₀` and for `α > 0`, `veblen f₀ α` enumerates the
   simultaneous fixed points of `{veblen f₀ δ | δ < α}`.
3. The diagonal critical function `veblenDiag f₀ α = veblen f₀ α 0`, the strongly critical
   enumeration `gammaFn f₀` (generalizing the Feferman–Schütte function `Γ`), and the
   iterated Veblen diagonal hierarchy `metaVeblen f₀ n`.
-/

namespace OMA.S_mo_371129

noncomputable section

/-- A function `f : Ordinal.{0} → Ordinal.{0}` is normal if it is strictly monotone and
continuous at every limit ordinal. -/
def IsNormalFun (f : Ordinal.{0} → Ordinal.{0}) : Prop :=
  StrictMono f ∧
    ∀ o : Ordinal.{0}, o ≠ 0 → (∀ a < o, a + 1 < o) →
      ∀ y : Ordinal.{0}, (∀ a < o, f a ≤ y) → f o ≤ y

/-- A predicate on `Ordinal.{0}` is closed unbounded (club) if it holds for arbitrarily large
ordinals and is closed under suprema of small nonempty sets. -/
def IsClub (P : Ordinal.{0} → Prop) : Prop :=
  (∀ α : Ordinal.{0}, ∃ γ : Ordinal.{0}, α ≤ γ ∧ P γ) ∧
    (∀ s : Set Ordinal.{0}, s.Nonempty → Small.{0} s → (∀ x ∈ s, P x) → P (sSup s))

/-- The canonical strictly increasing enumeration of a predicate `P` on `Ordinal.{0}`. -/
def enumClub (P : Ordinal.{0} → Prop) : Ordinal.{0} → Ordinal.{0} :=
  WellFoundedLT.fix fun α ih =>
    sInf {γ : Ordinal.{0} | P γ ∧ ∀ β (h : β < α), ih β h < γ}

/-- The binary Veblen hierarchy `φ_α(β)` generated from a base ordinal function `f₀`. -/
def veblen (f₀ : Ordinal.{0} → Ordinal.{0}) : Ordinal.{0} → Ordinal.{0} → Ordinal.{0} :=
  WellFoundedLT.fix fun α ih =>
    if α = 0 then f₀
    else enumClub (fun γ => ∀ δ (h : δ < α), ih δ h γ = γ)

/-- The diagonal (critical-point) function `α ↦ φ_α(0)` of the Veblen hierarchy. -/
def veblenDiag (f₀ : Ordinal.{0} → Ordinal.{0}) : Ordinal.{0} → Ordinal.{0} :=
  fun α => veblen f₀ α 0

/-- The enumeration of strongly critical ordinals `Γ_β` satisfying `φ_γ(0) = γ`. -/
def gammaFn (f₀ : Ordinal.{0} → Ordinal.{0}) : Ordinal.{0} → Ordinal.{0} :=
  enumClub (fun γ => veblenDiag f₀ γ = γ)

/-- Iterated Veblen diagonalization: `metaVeblen f₀ 0 = f₀` and
`metaVeblen f₀ (n + 1) = veblenDiag (metaVeblen f₀ n)`. -/
def metaVeblen (f₀ : Ordinal.{0} → Ordinal.{0}) : ℕ → Ordinal.{0} → Ordinal.{0}
  | 0 => f₀
  | n + 1 => veblenDiag (metaVeblen f₀ n)

/-- Main theorem on Veblen hierarchies and iterated fixed points of normal ordinal functions:
1. Every club class is enumerated by a normal function `enumClub P` whose exact range is `P`.
2. For any initial segment of normal functions, their simultaneous fixed points form a club class.
3. For any normal `f₀` with `0 < f₀ 0`:
   - Every `veblen f₀ α` is normal, and for `δ < α`, `veblen f₀ δ (veblen f₀ α β) = veblen f₀ α β`.
   - The diagonal `veblenDiag f₀` is itself normal with `0 < veblenDiag f₀ 0`.
   - The strongly critical enumeration `gammaFn f₀` is normal and enumerates all fixed points
     of `veblenDiag f₀`.
   - Every finite iterate `metaVeblen f₀ n` is normal with `0 < metaVeblen f₀ n 0` and has
     arbitrarily large fixed points. -/
theorem main :
    (∀ P : Ordinal.{0} → Prop, IsClub P →
      IsNormalFun (enumClub P) ∧
      (∀ α, P (enumClub P α)) ∧
      (∀ γ, P γ → ∃ α, enumClub P α = γ)) ∧
    (∀ (α : Ordinal.{0}) (F : Ordinal.{0} → Ordinal.{0} → Ordinal.{0}),
      (∀ δ < α, IsNormalFun (F δ)) →
      IsClub (fun γ => ∀ δ < α, F δ γ = γ)) ∧
    (∀ f₀ : Ordinal.{0} → Ordinal.{0}, IsNormalFun f₀ → 0 < f₀ 0 →
      (∀ α, IsNormalFun (veblen f₀ α)) ∧
      (∀ δ α β, δ < α → veblen f₀ δ (veblen f₀ α β) = veblen f₀ α β) ∧
      (IsNormalFun (veblenDiag f₀) ∧ 0 < veblenDiag f₀ 0) ∧
      (IsNormalFun (gammaFn f₀) ∧
        (∀ β, veblenDiag f₀ (gammaFn f₀ β) = gammaFn f₀ β) ∧
        (∀ γ, veblenDiag f₀ γ = γ → ∃ β, gammaFn f₀ β = γ)) ∧
      (∀ n : ℕ, IsNormalFun (metaVeblen f₀ n) ∧ 0 < metaVeblen f₀ n 0 ∧
        ∀ α : Ordinal.{0}, ∃ γ : Ordinal.{0}, α ≤ γ ∧ metaVeblen f₀ n γ = γ)) := by
  sorry

end

end OMA.S_mo_371129
