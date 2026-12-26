import Mathlib

/- How the ambient metric compares with a product metric in the local semistable degeneration x y = t with t in (0,1), the model of the singular fibre of a normal crossing degeneration and of the Tate curve. The smooth fibres are trivialised by x = t^a e^(i p), y = t^(1-a) e^(-i p) with a in [0,1] and p an angle. The pull back of the euclidean metric of C^2 is diagonal in (a, p) with coefficients Ga and Gp. Compared with the metric of a fixed fibre the neck a = 1/2 collapses in both directions, the end a = 0 is stretched without bound in the a direction, so no uniform bi Lipschitz constant exists. Independently of the trivialisation, every loop x = r(s) e^(i q(s)) on the fibre has length at least sqrt(2t) times its total angle change, attained on the circle r = sqrt t, so the vanishing cycle has length 2 pi sqrt(2t). -/
namespace OMA.S_mo_302471

open Real Complex Filter Topology

noncomputable def X (t a p : ℝ) : ℂ := (t ^ a : ℝ) * exp (p * I)

noncomputable def Y (t a p : ℝ) : ℂ := (t ^ (1 - a) : ℝ) * exp (-(p * I))

noncomputable def Gp (t a : ℝ) : ℝ := (t ^ a) ^ 2 + (t ^ (1 - a)) ^ 2

noncomputable def Ga (t a : ℝ) : ℝ := Real.log t ^ 2 * Gp t a

theorem main :
    (∀ t a p : ℝ, 0 < t → X t a p * Y t a p = t) ∧
    (∀ t a p : ℝ, 0 < t → ∃ xa ya xp yp : ℂ,
      HasDerivAt (fun a => X t a p) xa a ∧ HasDerivAt (fun a => Y t a p) ya a ∧
      HasDerivAt (fun p => X t a p) xp p ∧ HasDerivAt (fun p => Y t a p) yp p ∧
      normSq xa + normSq ya = Ga t a ∧ normSq xp + normSq yp = Gp t a ∧
      (xa * (starRingEnd ℂ) xp + ya * (starRingEnd ℂ) yp).re = 0) ∧
    (∀ t0 : ℝ, 0 < t0 → t0 < 1 →
      Tendsto (fun t => Gp t (1 / 2) / Gp t0 (1 / 2)) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun t => Ga t (1 / 2) / Ga t0 (1 / 2)) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun t => Ga t 0 / Ga t0 0) (𝓝[>] 0) atTop ∧
      ¬ ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ t, 0 < t → t < δ → ∀ a ∈ Set.Icc (0 : ℝ) 1,
        Gp t0 a ≤ C * Gp t a) ∧
    (∀ (t : ℝ) (r r1 q q1 : ℝ → ℝ) (b c : ℝ), 0 < t → b ≤ c →
      (∀ s, HasDerivAt r (r1 s) s) → (∀ s, HasDerivAt q (q1 s) s) →
      Continuous r1 → Continuous q1 → (∀ s, 0 < r s) →
      (∀ s, ∃ dx dy : ℂ,
        HasDerivAt (fun s => (r s : ℂ) * exp (q s * I)) dx s ∧
        HasDerivAt (fun s => ((t / r s : ℝ) : ℂ) * exp (-(q s * I))) dy s ∧
        normSq dx + normSq dy =
          r1 s ^ 2 * (1 + t ^ 2 / r s ^ 4) + q1 s ^ 2 * (r s ^ 2 + t ^ 2 / r s ^ 2)) ∧
      Real.sqrt (2 * t) * |q c - q b| ≤
        ∫ s in b..c, Real.sqrt (r1 s ^ 2 * (1 + t ^ 2 / r s ^ 4) +
          q1 s ^ 2 * (r s ^ 2 + t ^ 2 / r s ^ 2))) ∧
    (∀ t : ℝ, 0 < t → Real.sqrt ((Real.sqrt t) ^ 2 + t ^ 2 / (Real.sqrt t) ^ 2) = Real.sqrt (2 * t)) := by
  sorry

end OMA.S_mo_302471
