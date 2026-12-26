import Mathlib

/-!
# A direct map from Clifford modules to stable stems: the Clifford-Hopf construction

Source: https://mathoverflow.net/questions/441331

The post asks for a direct homomorphism from the Atiyah-Bott-Shapiro group of Clifford modules
A_k to the stable stem pi_(k-1)^s, without vector bundles and the J-homomorphism.

Direct construction. A real Cl_(k-1)-module is a Euclidean space V with k - 1 skew-adjoint
operators J_i with J_i^2 = -1 that pairwise anticommute (IsCliffordModule). Clifford
multiplication cliff (x0, x) v = x0 v + sum x_i J_i v is then norm multiplicative, so it is a map
S^(k-1) x S(V) to S(V), and its Hopf construction
hopfCon (x0, x, v) = (|x|^2 - |v|^2, 2 cliff (x0, x) v) maps the unit sphere S^(k-1+n) of
R^k + V onto the unit sphere S^n of R + V (n = dim V). Its stable class is the proposed beta.
If the module structure extends to Cl_k by a further operator J', the deformation
cos t cliff + sin t J' stays norm preserving on the unit sphere and ends at the map J', which
does not depend on the sphere coordinate; this null-homotopy is why beta kills restrictions of
Cl_k-modules, i.e. why it is defined on the quotient A_k. Finally the quaternions with left
multiplication by i, j, k form a Cl_3-module (giving the classical Hopf map S^7 to S^4).

main proves these four statements for every finite family of operators on every real inner
product space.
-/

namespace OMA.S_mo_441331

/-- Clifford relations: skew-adjoint, square minus one, pairwise anticommuting. -/
def IsCliffordModule {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (m : ℕ)
    (J : Fin m → V →ₗ[ℝ] V) : Prop :=
  (∀ i v w, inner ℝ (J i v) w = -inner ℝ v (J i w)) ∧
  (∀ i v, J i (J i v) = -v) ∧
  (∀ i j, i ≠ j → ∀ v, J i (J j v) = -(J j (J i v)))

/-- Clifford multiplication by x0 + sum x_i e_i. -/
def cliff {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {m : ℕ}
    (J : Fin m → V →ₗ[ℝ] V) (x0 : ℝ) (x : Fin m → ℝ) (v : V) : V :=
  x0 • v + ∑ i, x i • J i v

/-- Hopf construction of Clifford multiplication. -/
noncomputable def hopfCon {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {m : ℕ}
    (J : Fin m → V →ₗ[ℝ] V) (x0 : ℝ) (x : Fin m → ℝ) (v : V) : ℝ × V :=
  (x0 ^ 2 + ∑ i, x i ^ 2 - ‖v‖ ^ 2, (2 : ℝ) • cliff J x0 x v)

/-- Unit imaginary quaternions i, j, k. -/
def qunit : Fin 3 → Quaternion ℝ :=
  ![⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]

/-- Left multiplication by i, j, k on the quaternions. -/
def quatJ : Fin 3 → Quaternion ℝ →ₗ[ℝ] Quaternion ℝ :=
  fun i => LinearMap.mulLeft ℝ (qunit i)

theorem main :
    (∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (m : ℕ)
        (J : Fin m → V →ₗ[ℝ] V), IsCliffordModule m J →
      (∀ (x0 : ℝ) (x : Fin m → ℝ) (v : V),
        ‖cliff J x0 x v‖ ^ 2 = (x0 ^ 2 + ∑ i, x i ^ 2) * ‖v‖ ^ 2) ∧
      (∀ (x0 : ℝ) (x : Fin m → ℝ) (v : V),
        (hopfCon J x0 x v).1 ^ 2 + ‖(hopfCon J x0 x v).2‖ ^ 2 =
          (x0 ^ 2 + ∑ i, x i ^ 2 + ‖v‖ ^ 2) ^ 2) ∧
      (∀ J' : V →ₗ[ℝ] V, (∀ v w, inner ℝ (J' v) w = -inner ℝ v (J' w)) →
        (∀ v, J' (J' v) = -v) → (∀ i v, J i (J' v) = -(J' (J i v))) →
        ∀ (t x0 : ℝ) (x : Fin m → ℝ) (v : V), x0 ^ 2 + ∑ i, x i ^ 2 = 1 →
          ‖Real.cos t • cliff J x0 x v + Real.sin t • J' v‖ ^ 2 = ‖v‖ ^ 2)) ∧
    IsCliffordModule 3 quatJ := by
  sorry

end OMA.S_mo_441331
