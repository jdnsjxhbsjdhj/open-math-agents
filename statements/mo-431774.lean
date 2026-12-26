import Mathlib

namespace OMA.S_mo_431774

open scoped Manifold ContDiff

abbrev S2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1

noncomputable abbrev productModel := (𝓡 2).prod (𝓡 2)

/-- 在 S² × S² 中，若两个光滑图像球面都与第三个光滑截面不相交，
则存在逐纤维等距的光滑环境同痕将前者送到后者。
在两个图像相交的每条纤维上，同痕始终为恒等映射。 -/
theorem main :
    ∀ f g h : S2 → S2,
      ContMDiff (𝓡 2) (𝓡 2) ∞ f →
      ContMDiff (𝓡 2) (𝓡 2) ∞ g →
      ContMDiff (𝓡 2) (𝓡 2) ∞ h →
      (∀ x, h x ≠ f x) → (∀ x, h x ≠ g x) →
      ∃ Φ : ℝ → Diffeomorph productModel productModel (S2 × S2) (S2 × S2) ∞,
        ContMDiff (𝓘(ℝ, ℝ).prod productModel) productModel ∞
          (fun p : ℝ × S2 × S2 => Φ p.1 p.2) ∧
        ContMDiff (𝓘(ℝ, ℝ).prod productModel) productModel ∞
          (fun p : ℝ × S2 × S2 => (Φ p.1).symm p.2) ∧
        (∀ p, Φ 0 p = p) ∧
        (∀ x, Φ 1 (x, f x) = (x, g x)) ∧
        (∀ t x y, (Φ t (x, y)).1 = x) ∧
        (∀ t x y z, dist (Φ t (x, y)).2 (Φ t (x, z)).2 = dist y z) ∧
        (∀ x, f x = g x → ∀ t y, Φ t (x, y) = (x, y)) := by sorry

end OMA.S_mo_431774
