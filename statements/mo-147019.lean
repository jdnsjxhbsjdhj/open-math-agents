import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.Irreducible

/-!
# Changing the Hilbert scheme of curves by adding the hyperplane section

Source: https://mathoverflow.net/questions/147019 (Naga Venkata, CC BY-SA)
Credit: @PianothShaveck

The question asks for a sufficient assumption, not a prescribed conjecture.
We give a rank test at D alone. It works for any Hilbert point D, in particular
for a general member of |C+H| under the hypotheses about X and C. No lifting
of deformations of C is needed. P below denotes the question's P' (of D).

Use the classical homogeneous-coordinate description on geometric points.
A Hilbert point is a saturated homogeneous ideal with the given eventual
Hilbert function. In uniformly high degrees the Hilbert topology is the
Grassmannian topology of the quotient spaces. We use its determinantal
opens: fixed columns in a finite sum of copies of the quotient remain
independent. Single-copy maximal minors include the usual Plücker charts.
The flag projection image is incidence with a nonzero degree d equation,
since the surfaces have the Hilbert polynomial of a degree d hypersurface.
Scalar multiples give the same surface. Dominance only concerns the
underlying topology. We exhibit an entire open neighborhood in the image.
-/

open MvPolynomial Module

namespace OMA.S_mo_147019

noncomputable section

variable (K : Type*) [Field K]

abbrev R := MvPolynomial (Fin 4) K
abbrev Forms (n : ℕ) := homogeneousSubmodule (Fin 4) K n

def piece (I : Ideal (R K)) (n : ℕ) : Submodule K (R K ⧸ I.restrictScalars K) :=
  (Forms K n).map (I.restrictScalars K).mkQ

/-- Saturation is tested on the four standard affine charts. -/
def Hilb (P : ℕ → ℕ) :=
  {I : Ideal (R K) //
    (∀ f ∈ I, ∀ n : ℕ, homogeneousComponent n f ∈ I) ∧
    (∀ f : R K, (∀ i : Fin 4, ∃ t : ℕ, f * X i ^ t ∈ I) → f ∈ I) ∧
    ∃ b : ℕ, ∀ n ≥ b, finrank K (piece K I n) = P n}

variable {K} {P : ℕ → ℕ}

def high (K : Type*) [Field K] (P : ℕ → ℕ) (m : ℕ) : Prop :=
  ∀ Y : Hilb K P, ∀ n ≥ m, finrank K (piece K Y.val n) = P n

def chart {e L : ℕ} (B : Fin e → Fin e → (Fin L → K) →ₗ[K] R K) :
    Set (Hilb K P) :=
  {Y | ∀ z, (∀ i j, B i j z ∈ Y.val) → z = 0}

def hilbTopology (K : Type*) [Field K] (P : ℕ → ℕ) : TopologicalSpace (Hilb K P) :=
  TopologicalSpace.generateFrom {U | ∃ n e L : ℕ, high K P n ∧
    ∃ B : Fin e → Fin e → (Fin L → K) →ₗ[K] R K,
      (∀ i j z, B i j z ∈ Forms K n) ∧ U = chart B}

/-- Columns of four degree d+t forms are tested after taking skew differences. -/
def skew {L : ℕ} (t : ℕ) (A : Fin 4 → (Fin L → K) →ₗ[K] R K)
    (i j : Fin 4) : (Fin L → K) →ₗ[K] R K :=
  (LinearMap.mulRight K (X j ^ t)).comp (A i) -
    (LinearMap.mulRight K (X i ^ t)).comp (A j)

def flagImage (K : Type*) [Field K] (P : ℕ → ℕ) (d : ℕ) : Set (Hilb K P) :=
  {Y | ∃ f : R K, f ≠ 0 ∧ f ∈ Forms K d ∧ f ∈ Y.val}

theorem main :
    ∀ (K : Type*) [Field K] (P : ℕ → ℕ) (D : Hilb K P) (d t L : ℕ),
      letI := hilbTopology K P
      4 < d → 0 < t → high K P (d + t) →
      ∀ A : Fin 4 → (Fin L → K) →ₗ[K] R K,
      (∀ i z, A i z ∈ Forms K (d + t)) →
      D ∈ chart (skew t A) → 4 * P (d + t) < L + finrank K (Forms K d) →
      (∃ U : Set (Hilb K P), IsOpen U ∧ D ∈ U ∧ U ⊆ flagImage K P d) ∧
      ∀ Z : Set (Hilb K P), IsIrreducible Z → D ∈ Z →
        Z ⊆ closure (Z ∩ flagImage K P d) := by
  sorry

end

end OMA.S_mo_147019
