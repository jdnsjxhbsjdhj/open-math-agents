import Mathlib

/-! Role of the Euler system: field theory of Weierstrass, Hilbert and Caratheodory for one
independent and one dependent variable. L(x, u, q) is the Lagrangian on triples (x, u, q), p is a
slope field on the (x, u) plane. Lq is the q partial derivative of L, hilbA dx + hilbB du is the
Hilbert form of the field, excess is the Weierstrass excess function. -/

namespace OMA.S_mo_81597

noncomputable def Lq (L : ℝ × ℝ × ℝ → ℝ) (w : ℝ × ℝ × ℝ) : ℝ := fderiv ℝ L w (0, 0, 1)

noncomputable def hilbA (L : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  L (z.1, z.2, p z) - p z * Lq L (z.1, z.2, p z)

noncomputable def hilbB (L : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  Lq L (z.1, z.2, p z)

noncomputable def excess (L : ℝ × ℝ × ℝ → ℝ) (x y p q : ℝ) : ℝ :=
  L (x, y, q) - L (x, y, p) - (q - p) * Lq L (x, y, p)

theorem main :
    (∀ (L : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ → ℝ),
      Differentiable ℝ L → Differentiable ℝ (Lq L) → Differentiable ℝ p →
      ∀ z : ℝ × ℝ, fderiv ℝ (hilbA L p) z (0, 1) - fderiv ℝ (hilbB L p) z (1, 0) =
        fderiv ℝ L (z.1, z.2, p z) (0, 1, 0) - fderiv ℝ (Lq L) (z.1, z.2, p z) (1, 0, 0)
        - p z * fderiv ℝ (Lq L) (z.1, z.2, p z) (0, 1, 0)
        - fderiv ℝ (Lq L) (z.1, z.2, p z) (0, 0, 1) * fderiv ℝ p z (1, p z)) ∧
    (∀ (L : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ → ℝ),
      Differentiable ℝ L → Differentiable ℝ (Lq L) → Differentiable ℝ p →
      (∀ z : ℝ × ℝ, ∃ u : ℝ → ℝ, u z.1 = z.2 ∧ ∀ x, HasDerivAt u (p (x, u x)) x) →
      ((∀ z : ℝ × ℝ, fderiv ℝ (hilbA L p) z (0, 1) = fderiv ℝ (hilbB L p) z (1, 0)) ↔
        ∀ u : ℝ → ℝ, (∀ x, HasDerivAt u (p (x, u x)) x) → ∀ x,
          HasDerivAt (fun t => Lq L (t, u t, p (t, u t)))
            (fderiv ℝ L (x, u x, p (x, u x)) (0, 1, 0)) x)) ∧
    (∀ (L : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ → ℝ) (S : ℝ × ℝ → ℝ),
      Continuous L → Continuous p →
      (∀ z : ℝ × ℝ, HasFDerivAt S (hilbA L p z • ContinuousLinearMap.fst ℝ ℝ ℝ +
        hilbB L p z • ContinuousLinearMap.snd ℝ ℝ ℝ) z) →
      (∀ x y q : ℝ, 0 ≤ excess L x y (p (x, y)) q) →
      ∀ (u v v' : ℝ → ℝ) (a b : ℝ), a ≤ b →
        (∀ x, HasDerivAt u (p (x, u x)) x) → (∀ x, HasDerivAt v (v' x) x) → Continuous v' →
        v a = u a → v b = u b →
        ∫ x in a..b, L (x, u x, p (x, u x)) ≤ ∫ x in a..b, L (x, v x, v' x)) := by
  sorry

end OMA.S_mo_81597
