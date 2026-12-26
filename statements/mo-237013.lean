import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Data.Matrix.Mul

/-!
# Reverse-time insertions in a bundle heat kernel
Source: https://mathoverflow.net/questions/237013

Suppose s₂ ≤ s₁. Disintegrate the unnormalized Brownian bridge at
its two intermediate positions, in chronological order. For fixed
intermediate positions take the three independent unnormalized segment
bridge measures μ,ν,ρ. In orthonormal frames write the forward transports
as A,B,C. Backward transport is Bᵀ. The integrand in the question is
therefore (CB) F Bᵀ G (BA), with the *same* B three times.

We evaluate the entire inner bridge integral, leaving only integration
over the two positions against Riemannian volume (for strictly spaced
times). The two outside means are the usual bundle heat kernels.
Use the heat kernel of the tensor cube bundle for the middle segment:
its (i,c,d),(a,b,j) entry is exactly third below by parallel transport
on tensor products and the Feynman–Kac–Itô formula in the post. Contract
against F and G as indicated. Integrability of the entries and cubic
monomials is automatic for orthogonal transports on finite bridge
measures. At coincident times take the zero-length transport to be the
identity at a common position, with a Dirac transition.
-/

open MeasureTheory Matrix

namespace OMA.S_mo_237013

abbrev Mat (ι : Type) := Matrix ι ι ℝ

variable {ι Ω : Type} [MeasurableSpace Ω]

noncomputable def avg (μ : Measure Ω) (A : Ω → Mat ι) : Mat ι :=
  Matrix.of fun i j => ∫ ω, A ω i j ∂μ

def entries (μ : Measure Ω) (A : Ω → Mat ι) : Prop :=
  ∀ i j, Integrable (fun ω => A ω i j) μ

noncomputable def third (ν : Measure Ω) (B : Ω → Mat ι) (i c d a b j : ι) :=
  ∫ ω, B ω i a * B ω c b * B ω d j ∂ν

noncomputable def middle [Fintype ι] (ν : Measure Ω) (B : Ω → Mat ι) (F G : Mat ι) : Mat ι :=
  Matrix.of fun i j => ∑ a, ∑ b, ∑ c, ∑ d, third ν B i c d a b j * (F a b * G c d)

theorem main : ∀ {ι X Y Z : Type} [Fintype ι] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (μ : Measure X) (ν : Measure Y) (ρ : Measure Z)
    (A : X → Mat ι) (B : Y → Mat ι) (C : Z → Mat ι) (F G : Mat ι),
    entries μ A → entries ρ C →
    (∀ i c d a b j, Integrable (fun y => B y i a * B y c b * B y d j) ν) →
    (avg μ fun x => avg ν fun y => avg ρ fun z =>
      (C z * B y) * F * (B y)ᵀ * G * (B y * A x)) =
    avg ρ C * middle ν B F G * avg μ A := by
  sorry

end OMA.S_mo_237013
