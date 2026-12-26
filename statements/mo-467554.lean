import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.Data.Fin.VecNotation

/-!
# Differential operators and monodromy for monomial-subalgebra fibrations over cusp curves

Source: https://mathoverflow.net/questions/467554

This statement captures two complementary phenomena for the question:

1. **Unit-torus contraction for monomial morphisms.** Every monomial morphism
   $\Phi_E : (\mathbb{C}^*)^n \to (\mathbb{C}^*)^k$ determined by an integer exponent
   matrix $E \in M_{k \times n}(\mathbb{Z})$ preserves the unit torus $T^n$ and commutes
   with the canonical exponential radial deformation retraction
   $H_n(s, x)_j = \|x_j\|^{-s} x_j$ onto $T^n$. In particular, every fiber over a point
   of $T^k$ is preserved by the contraction onto its unit-torus intersection.

2. **Non-permutation monodromy over the cusp deformation $y^2 = x^3 + z$.** The elliptic
   curve family $E_z : y^2 = x^3 + z$ deforming the cuspidal cubic $y^2 = x^3$ is
   trivialized along $z(\theta) = e^{i\theta}$ by
   $\varphi_\theta(u, v) = (e^{i\theta/3} u, e^{i\theta/2} v)$. Its monodromy automorphism
   $\mu = \varphi_{2\pi}$ has exact order $6$ and scales the holomorphic $1$-form $dx / y$
   by $e^{-i\pi/3}$, matching the monodromy of the Picard–Fuchs operator
   $6 z \frac{d}{dz} + 1$. On the hexagonal period lattice basis $(1, e^{i\pi/3})$, this
   monodromy acts by the matrix $M = \begin{pmatrix} 0 & -1 \\ 1 & 1 \end{pmatrix} \in
   \mathrm{SL}_2(\mathbb{Z})$, which has exact order $6$, trace $1$, and is not conjugate
   in $\mathrm{GL}_2(\mathbb{C})$ to any $2 \times 2$ permutation matrix.
-/

open scoped BigOperators Matrix

namespace OMA.S_mo_467554

/-- The complex algebraic torus $(\mathbb{C}^*)^n$. -/
abbrev AlgTorus (n : ℕ) := Fin n → ℂˣ

/-- The compact unit torus $T^n = \{x \in (\mathbb{C}^*)^n : \forall j,\, \|x_j\| = 1\}$. -/
def unitTorus (n : ℕ) : Set (AlgTorus n) :=
  {x | ∀ j, ‖(x j : ℂ)‖ = 1}

/-- The monomial morphism $(\mathbb{C}^*)^n \to (\mathbb{C}^*)^k$ given by an integer
exponent matrix $E$. -/
def monomialMap {n k : ℕ} (E : Matrix (Fin k) (Fin n) ℤ) (x : AlgTorus n) : AlgTorus k :=
  fun i => ∏ j, x j ^ E i j

/-- The positive real scaling factor $r^{-s}$ as a unit in $\mathbb{C}^*$. -/
noncomputable def radialFactor (r s : ℝ) (hr : 0 < r) : ℂˣ :=
  Units.mk0 ((r ^ (-s) : ℝ) : ℂ) (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hr (-s)).ne')

/-- The canonical exponential radial homotopy $H_n(s, x)_j = \|x_j\|^{-s} x_j$ on
$(\mathbb{C}^*)^n$. -/
noncomputable def radialHomotopy (n : ℕ) (s : ℝ) (x : AlgTorus n) : AlgTorus n :=
  fun j => radialFactor ‖(x j : ℂ)‖ s (norm_pos_iff.mpr (x j).ne_zero) * x j

/-- The affine elliptic curve fiber $E_z : y^2 = x^3 + z$. -/
def cuspFiber (z : ℂ) : Set (ℂ × ℂ) :=
  {p | p.2 ^ 2 = p.1 ^ 3 + z}

/-- The explicit trivialization lift $\varphi_\theta(u, v) = (e^{i\theta/3} u, e^{i\theta/2} v)$
along the loop $z(\theta) = e^{i\theta}$. -/
noncomputable def cuspLift (θ : ℝ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (Complex.exp (Complex.I * ((θ : ℂ) / 3)) * p.1,
   Complex.exp (Complex.I * ((θ : ℂ) / 2)) * p.2)

/-- The primitive sixth root of unity $\zeta_6 = e^{i\pi/3}$. -/
noncomputable def zeta6 : ℂ :=
  Complex.exp (Complex.I * ((Real.pi : ℂ) / 3))

/-- The monodromy matrix $\begin{pmatrix} 0 & -1 \\ 1 & 1 \end{pmatrix} \in \mathrm{SL}_2(\mathbb{Z})$
of the family $y^2 = x^3 + z$ around $z = 0$. -/
def monodromyMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  !![0, -1; 1, 1]

/-- A matrix over $\mathbb{C}$ is a permutation matrix if it corresponds to some permutation
$\sigma \in S_n$. -/
def isPermutationMatrix {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ i j, P i j = if σ i = j then 1 else 0

theorem main :
    (∀ (n k : ℕ) (E : Matrix (Fin k) (Fin n) ℤ),
      (∀ x ∈ unitTorus n, monomialMap E x ∈ unitTorus k) ∧
      (∀ x : AlgTorus n, radialHomotopy n 0 x = x) ∧
      (∀ x : AlgTorus n, radialHomotopy n 1 x ∈ unitTorus n) ∧
      (∀ s : ℝ, ∀ x ∈ unitTorus n, radialHomotopy n s x = x) ∧
      (∀ s : ℝ, ∀ x : AlgTorus n,
        monomialMap E (radialHomotopy n s x) = radialHomotopy k s (monomialMap E x)) ∧
      (∀ y ∈ unitTorus k, ∀ s : ℝ, ∀ x : AlgTorus n,
        monomialMap E x = y → monomialMap E (radialHomotopy n s x) = y)) ∧
    ((∀ (θ : ℝ) (p : ℂ × ℂ),
        p ∈ cuspFiber 1 → cuspLift θ p ∈ cuspFiber (Complex.exp (Complex.I * (θ : ℂ)))) ∧
      (∀ p : ℂ × ℂ, cuspLift 0 p = p) ∧
      (∀ (θ₁ θ₂ : ℝ) (p : ℂ × ℂ), cuspLift (θ₁ + θ₂) p = cuspLift θ₁ (cuspLift θ₂ p)) ∧
      (∀ p : ℂ × ℂ, p ∈ cuspFiber 1 → cuspLift (2 * Real.pi) p ∈ cuspFiber 1) ∧
      (∀ p : ℂ × ℂ, (cuspLift (2 * Real.pi))^[6] p = p) ∧
      (∀ m : ℕ, 1 ≤ m → m < 6 → (cuspLift (2 * Real.pi))^[m] ≠ id) ∧
      (∀ z : ℝ, 0 < z →
        6 * z * deriv (fun t : ℝ => t ^ (-(1 : ℝ) / 6)) z + z ^ (-(1 : ℝ) / 6) = 0) ∧
      (Complex.exp (Complex.I * (2 * (Real.pi : ℂ) / 3)) /
          Complex.exp (Complex.I * (Real.pi : ℂ)) =
        Complex.exp (-Complex.I * ((Real.pi : ℂ) / 3))) ∧
      (Complex.exp (-Complex.I * ((Real.pi : ℂ) / 3)) ≠ 1) ∧
      monodromyMatrix.det = 1 ∧
      monodromyMatrix.trace = 1 ∧
      monodromyMatrix ^ 6 = 1 ∧
      (∀ m : ℕ, 1 ≤ m → m < 6 → monodromyMatrix ^ m ≠ 1) ∧
      (¬ ∃ (g : GL (Fin 2) ℂ) (P : Matrix (Fin 2) (Fin 2) ℂ),
        isPermutationMatrix P ∧
        (g.val : Matrix (Fin 2) (Fin 2) ℂ) * P * ((g⁻¹).val : Matrix (Fin 2) (Fin 2) ℂ) =
          monodromyMatrix.map (Int.castRingHom ℂ)) ∧
      (zeta6 * 1 =
          (monodromyMatrix 0 0 : ℂ) * 1 + (monodromyMatrix 1 0 : ℂ) * zeta6 ∧
       zeta6 * zeta6 =
          (monodromyMatrix 0 1 : ℂ) * 1 + (monodromyMatrix 1 1 : ℂ) * zeta6)) := by
  sorry

end OMA.S_mo_467554
