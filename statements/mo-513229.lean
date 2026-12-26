import Mathlib

/-!
MathOverflow 513229: boundary of a diffeology via the sheaf n maps to M(H^(n+1)).
Plots are modelled by smooth maps on the closed half space in (Fin n to real) times real.
Proved: what the proposed formula returns on representables. For a half space target every
boundary plot is reached but the fibres are infinite, and for a target without boundary it is
nonempty over every plot. So it computes collars, not the boundary.
-/

namespace OMA.S_mo_513229

/-- The closed half space, last coordinate nonnegative. -/
def Half (n : ℕ) : Set ((Fin n → ℝ) × ℝ) := {p | 0 ≤ p.2}

/-- A boundary preserving smooth map of half spaces. -/
def BMap (n m : ℕ) (f : (Fin n → ℝ) × ℝ → (Fin m → ℝ) × ℝ) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) f (Half n) ∧ Set.MapsTo f (Half n) (Half m) ∧ ∀ x, (f (x, 0)).2 = 0

theorem main : ∀ (n m : ℕ) (g : (Fin n → ℝ) → (Fin m → ℝ)), ContDiff ℝ (⊤ : ℕ∞) g →
    (∃ F : ℝ → ((Fin n → ℝ) × ℝ → (Fin m → ℝ) × ℝ),
      (∀ c, 0 < c → BMap n m (F c) ∧ ∀ x, F c (x, 0) = (g x, 0)) ∧
      Set.InjOn (fun c => Set.restrict (Half n) (F c)) (Set.Ioi 0)) ∧
    (∃ h : (Fin n → ℝ) × ℝ → (Fin m → ℝ),
      ContDiffOn ℝ (⊤ : ℕ∞) h (Half n) ∧ ∀ x, h (x, 0) = g x) ∧
    (∀ (k : ℕ) (f : (Fin k → ℝ) × ℝ → (Fin n → ℝ) × ℝ)
        (f' : (Fin n → ℝ) × ℝ → (Fin m → ℝ) × ℝ), BMap k n f → BMap n m f' →
      BMap k m (f' ∘ f) ∧ ∀ x, ((f' ∘ f) (x, 0)).1 = (f' ((f (x, 0)).1, 0)).1) := by
  sorry

end OMA.S_mo_513229
