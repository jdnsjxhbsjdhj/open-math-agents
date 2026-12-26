import Mathlib

/- MathOverflow 309920. A germ of a smooth path geometry embeds, after dilation, in a projective plane obtained by a compactly supported perturbation of the straight lines. -/
namespace OMA.S_mo_309920

/-- Points: affine points (x, y), the point at infinity of slope s, and the vertical point at infinity (none). Lines: curves (m, c), vertical lines x = a, and the line at infinity (none). -/
def Inc (F : ℝ → ℝ → ℝ → ℝ) : (ℝ × ℝ) ⊕ Option ℝ → (ℝ × ℝ) ⊕ Option ℝ → Prop
  | .inl p, .inl l => p.2 = F p.1 l.1 l.2
  | .inl p, .inr (some a) => p.1 = a
  | .inl _, .inr none => False
  | .inr (some s), .inl l => s = l.1
  | .inr (some _), .inr (some _) => False
  | .inr none, .inl _ => False
  | .inr none, .inr (some _) => True
  | .inr (some _), .inr none => True
  | .inr none, .inr none => True

def IsPlane (F : ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∀ P Q, P ≠ Q → ∃! l, Inc F P l ∧ Inc F Q l) ∧
  (∀ l k, l ≠ k → ∃! P, Inc F P l ∧ Inc F P k)

theorem main : ∀ ψ : ℝ → ℝ → ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : ℝ × ℝ × ℝ => ψ z.1 z.2.1 z.2.2) →
    ∃ ε > (0:ℝ), ∃ G : ℝ → ℝ → ℝ → ℝ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : ℝ × ℝ × ℝ => G z.1 z.2.1 z.2.2) ∧
      HasCompactSupport (fun z : ℝ × ℝ × ℝ => G z.1 z.2.1 z.2.2) ∧
      IsPlane (fun x m c => m * x + c + G x m c) ∧
      ∀ x m c : ℝ, |x| ≤ ε → |m| ≤ 1 → |c| ≤ ε →
        (m * x + c + x ^ 2 * ψ x m c) / ε
          = m * (x / ε) + c / ε + G (x / ε) m (c / ε) := by
  sorry

end OMA.S_mo_309920
