import Mathlib

namespace OMA.S_mo_108383

open MeasureTheory

/-- 严格满足所有坐标绝对值小于 R 的整数向量。 -/
noncomputable def cube (n R : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun _ : Fin n => Finset.Ioo (-(R : ℤ)) (R : ℤ)

/-- 对行列式为一的正定二次型，这是直线型极大抛物 Eisenstein 级数的格点项。
原始向量 v 和 -v 表示同一直线，故各取一半。 -/
noncomputable def eisTerm {n : ℕ} (Q : QuadraticForm ℝ (Fin n → ℝ)) (s : ℂ)
    (v : Fin n → ℤ) : ℂ :=
  if Finset.univ.gcd (fun i => (v i).natAbs) = 1 then
    (Q (fun i => (v i : ℝ)) : ℂ) ^ (-s) / 2
  else 0

/-- 二次型下界常数为一时的截断误差上界。 -/
noncomputable def tailBound (n : ℕ) (σ : ℝ) (R : ℕ) : ℝ :=
  (4 : ℝ) ^ n / 2 * (R : ℝ) ^ ((n : ℝ) - 2 * σ) /
    (1 - (2 : ℝ) ^ ((n : ℝ) - 2 * σ))

/-- 绝对收敛区域内的格点截断。允许二次型和下界随积分变量变化，
只需相应的加权控制函数可积。 -/
theorem main :
    ∀ (n : ℕ) (s : ℂ) (R : ℕ), (n : ℝ) < 2 * s.re → 0 < R →
    (∀ (Q : QuadraticForm ℝ (Fin n → ℝ)) (c : ℝ), 0 < c →
      (∀ (v : Fin n → ℤ) (i : Fin n), c * (v i : ℝ) ^ 2 ≤ Q (fun j => (v j : ℝ))) →
      Summable (fun v => ‖eisTerm Q s v‖) ∧
      ‖(∑' v, eisTerm Q s v) - ∑ v ∈ cube n R, eisTerm Q s v‖ ≤
        c ^ (-s.re) * tailBound n s.re R) ∧
    (∀ (X : Type) [MeasurableSpace X] (μ : Measure X)
      (Q : X → QuadraticForm ℝ (Fin n → ℝ)) (c : X → ℝ) (w : X → ℂ),
      (∀ v : Fin n → ℤ, Measurable fun x => Q x (fun i => (v i : ℝ))) →
      (∀ x, 0 < c x) →
      (∀ x (v : Fin n → ℤ) (i : Fin n), c x * (v i : ℝ) ^ 2 ≤ Q x (fun j => (v j : ℝ))) →
      AEStronglyMeasurable w μ → Integrable (fun x => ‖w x‖ * c x ^ (-s.re)) μ →
      Integrable (fun x => w x * ∑' v, eisTerm (Q x) s v) μ ∧
      HasSum (fun v => ∫ x, w x * eisTerm (Q x) s v ∂μ)
        (∫ x, w x * ∑' v, eisTerm (Q x) s v ∂μ) ∧
      ‖(∫ x, w x * ∑' v, eisTerm (Q x) s v ∂μ) -
        ∑ v ∈ cube n R, ∫ x, w x * eisTerm (Q x) s v ∂μ‖ ≤
        (∫ x, ‖w x‖ * c x ^ (-s.re) ∂μ) * tailBound n s.re R) := by sorry

end OMA.S_mo_108383
