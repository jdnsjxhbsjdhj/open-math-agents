import OMAReductions.R_wp_convergence_of_the_flint_hills_series_R1_H1_R1_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, "The irrationality exponent of pi is 2" (2026),
repo https://github.com/openai/math, commit 3344da59991ed94f9ba711217b29c1d760badfa6,
path lean/OAI/NumberTheory/PiExponent, license Apache-2.0.
Statement H1 of wp-convergence-of-the-flint-hills-series.R1 credited to @mucoucah.
This closed atomic reduction tree partitions the 839-module (4.1 MB) formal proof of
`GlobalInterpolationStatement` into 9 reductions and 10 leaf proofs (each <= 460 KB).
-/

universe u
namespace OAI.PiExponentSeshadri.Projective
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open PiExponentSeshadri.Frames
noncomputable local instance {σ R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
variable {K σ : Type u} [CommRing K] {X : Scheme.{u}}

private theorem _proof_2 {M : X.Modules} (k : K →+* Γ(X,⊤))
    (s : σ → (O X ⟶ M)) (hcover : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
    (U : Scheme.OpenCover.{u,u} X) (e : ∀ i, M.restrict (U.f i) ≅ O (U.X i))
    (a : U.I₀ → σ)
    (ha : ∀ i, coefficient (e i) (restrictSection (U.f i) (s (a i))) = 1)
    (g : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K))
    (hg : ∀ i, coordinatesMap (U.X i) ((U.f i).appTop.hom.comp k)
      (fun j => coefficient (e i) (restrictSection (U.f i) (s j))) (a i) (ha i) = U.f i ≫ g) : sectionsMorphism k s hcover = g := by

  refine (sectionsMorphism_eq_framedAtlas k s hcover U e a ha).trans ?_
  apply U.hom_ext
  intro i
  exact (CoordinateAtlas.cover_morphism (atlasOfFramedSections k s U e a ha) i).trans (hg i)

end OAI.PiExponentSeshadri.Projective

theorem OMA.solution : OMA.R_wp_convergence_of_the_flint_hills_series_R1_H1_R1_H2_R1.H1 := by
  exact @OAI.PiExponentSeshadri.Projective._proof_2.{0}
