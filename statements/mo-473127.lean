import Mathlib

/-!
MathOverflow 473127, by L19: unique continuation for div(A grad u) with a_ij in W^{1,d}.
https://mathoverflow.net/questions/473127

UCP is stated for real weak H^1_loc solutions, with equality understood almost
everywhere. Uniform positive definiteness is expressed by the uniform positive
quadratic-form lower bound. The source does not impose an upper bound or extra
coefficient smoothness. Sobolev first derivatives are distributional derivatives,
tested against all smooth functions with compact support inside the domain.
-/

namespace OMA.S_mo_473127

open MeasureTheory
open scoped BigOperators ENNReal ContDiff

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Coordinate vector in Euclidean space. -/
def coordinateVector {d : ℕ} (i : Fin d) : E d :=
  WithLp.toLp 2 (Pi.single i (1 : ℝ))

noncomputable def partialDerivative {d : ℕ} (f : E d → ℝ)
    (i : Fin d) (x : E d) : ℝ :=
  fderiv ℝ f x (coordinateVector i)

def IsTestFunction {d : ℕ} (Omega : Set (E d)) (phi : E d → ℝ) : Prop :=
  ContDiff ℝ ∞ phi ∧ HasCompactSupport phi ∧ tsupport phi ⊆ Omega

/-- A locally integrable vector field is the distributional gradient of f. -/
def IsWeakGradient {d : ℕ} (Omega : Set (E d)) (f : E d → ℝ)
    (g : E d → Fin d → ℝ) : Prop :=
  LocallyIntegrableOn f Omega ∧
    (∀ i, LocallyIntegrableOn (fun x => g x i) Omega) ∧
    ∀ i phi, IsTestFunction Omega phi →
      (∫ x in Omega, f x * partialDerivative phi i x) =
        -(∫ x in Omega, g x i * phi x)

/-- Global W^{1,p} on the domain, using the ordinary Lebesgue measure. -/
def MemW1p {d : ℕ} (Omega : Set (E d)) (p : ℝ≥0∞) (f : E d → ℝ) : Prop :=
  MemLp f p (volume.restrict Omega) ∧
    ∃ g : E d → Fin d → ℝ, IsWeakGradient Omega f g ∧
      ∀ i, MemLp (fun x => g x i) p (volume.restrict Omega)

def LocallyMemLp {d : ℕ} (Omega : Set (E d)) (p : ℝ≥0∞)
    (f : E d → ℝ) : Prop :=
  ∀ K : Set (E d), IsCompact K → K ⊆ Omega → MemLp f p (volume.restrict K)

def UniformlyPositive {d : ℕ} (Omega : Set (E d))
    (A : E d → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᵐ x ∂volume.restrict Omega,
    ∀ v : Fin d → ℝ,
      c * (∑ i, (v i) ^ 2) ≤ ∑ i, ∑ j, A x i j * v i * v j

/-- The divergence-form equation, including the local H^1 requirements. -/
def IsWeakSolution {d : ℕ} (Omega : Set (E d))
    (A : E d → Matrix (Fin d) (Fin d) ℝ) (u : E d → ℝ) : Prop :=
  LocallyMemLp Omega 2 u ∧
    ∃ g : E d → Fin d → ℝ,
      IsWeakGradient Omega u g ∧
      (∀ i, LocallyMemLp Omega 2 (fun x => g x i)) ∧
      ∀ phi, IsTestFunction Omega phi →
        (∫ x in Omega, ∑ i, ∑ j, A x i j * g x j * partialDerivative phi i x) = 0

theorem main :
    ∀ (d : ℕ), 2 < d →
      ∀ (Omega : Set (E d)), IsOpen Omega → IsConnected Omega →
        ∀ (A : E d → Matrix (Fin d) (Fin d) ℝ),
          UniformlyPositive Omega A →
          (∀ i j, MemW1p Omega (d : ℝ≥0∞) (fun x => A x i j)) →
          ∀ u : E d → ℝ, IsWeakSolution Omega A u →
            (∃ V : Set (E d), IsOpen V ∧ V.Nonempty ∧ V ⊆ Omega ∧
              ∀ᵐ x ∂volume.restrict V, u x = 0) →
            ∀ᵐ x ∂volume.restrict Omega, u x = 0 := by
  sorry

end OMA.S_mo_473127
