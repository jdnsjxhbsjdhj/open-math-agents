import Mathlib

namespace OMA.S_mo_413670

open MvPolynomial

variable {R : Type} [CommRing R]

/-- 两个节点的乘积中，取 (x₁,y₁,x₂,y₂) = (x,yt,xt,y) 的半稳定图。 -/
noncomputable def chartEquation (π : R) : MvPolynomial (Fin 3) R :=
  X 0 * X 1 * X 2 - C π

/-- 对角缩放使 x 和 y 的权重互逆，例外参数 t 保持不变。 -/
noncomputable def diagonal (d : Rˣ) :
    MvPolynomial (Fin 3) R →ₐ[R] MvPolynomial (Fin 3) R :=
  aeval ![C (d : R) * X 0, C (↑(d⁻¹) : R) * X 1, X 2]

/-- 商坐标 (u,v,w,t) 拉回为 (xⁿ,yⁿ,xy,t)。 -/
noncomputable def pull (R : Type) [CommRing R] (n : ℕ) :
    MvPolynomial (Fin 4) R →ₐ[R] MvPolynomial (Fin 3) R :=
  aeval ![X 0 ^ n, X 1 ^ n, X 0 * X 1, X 2]

/-- 对角循环商的局部方程（diamond 作用对应 n = p - 1）。
前两项刻画模 xyt - π 的全部不变量及其全部关系。
最后一项给出赋值环上商方程的半稳定图分解。 -/
theorem main :
    ∀ (R : Type) [CommRing R] [IsDomain R] (π : R) (n : ℕ) (d : Rˣ),
      0 < n → IsUnit (n : R) → IsPrimitiveRoot d n →
      (∀ f : MvPolynomial (Fin 3) R,
        chartEquation π ∣ diagonal d f - f ↔
          ∃ F : MvPolynomial (Fin 4) R, chartEquation π ∣ pull R n F - f) ∧
      (∀ F : MvPolynomial (Fin 4) R,
        chartEquation π ∣ pull R n F ↔
          F ∈ Ideal.span {X 0 * X 1 - X 2 ^ n, X 2 * X 3 - C π}) ∧
      (∀ (B : Type) [CommRing B] [IsDomain B] [ValuationRing B] [Algebra R B]
          (u v w t : B),
        u * v = w ^ n ∧ w * t = algebraMap R B π ↔
          ∃ (i j : ℕ) (a b : B), i + j + 1 = n ∧
            a * b * t = algebraMap R B π ∧ w = a * b ∧
            u = a * w ^ i ∧ v = b * w ^ j) := by sorry

end OMA.S_mo_413670
