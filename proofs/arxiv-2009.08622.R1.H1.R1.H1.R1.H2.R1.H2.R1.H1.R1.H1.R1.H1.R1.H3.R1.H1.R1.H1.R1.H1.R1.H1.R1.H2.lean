import OMAReductions.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Norm integrality for any free finite algebra over a field: the norm is the product of the
eigenvalues of the left multiplication matrix over the algebraic closure, and each eigenvalue is a
root of the monic relation of `x` (spectral mapping); `ℤ[T]` is integrally closed in `ℚ(T)`. -/

namespace OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2

open Polynomial
open OMA.S_arxiv_2009_08622

lemma clear (F : ℚ[X]) : ∃ m : ℤ, m ≠ 0 ∧ ∃ F₀ : ℤ[X], F₀.map (Int.castRingHom ℚ) = C (m : ℚ) * F := by
  obtain ⟨m, hm, h⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) F
  refine ⟨m, nonZeroDivisors.ne_zero hm, IsLocalization.integerNormalization (nonZeroDivisors ℤ) F, ?_⟩
  rw [← algebraMap_int_eq, h]
  simp

lemma iota_inj : Function.Injective
    ((algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))) := by
  rw [RingHom.coe_comp]
  exact (IsFractionRing.injective ℚ[X] (RatFunc ℚ)).comp
    (Polynomial.map_injective _ (Int.castRingHom ℚ).injective_int)

lemma frac (alg : Algebra ℤ[X] (RatFunc ℚ))
    (halg : algebraMap ℤ[X] (RatFunc ℚ) =
      (algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))) :
    IsFractionRing ℤ[X] (RatFunc ℚ) where
  map_units y := by
    rw [halg]
    exact IsUnit.mk0 _ (fun h0 => nonZeroDivisors.ne_zero y.2 (iota_inj (h0.trans (map_zero _).symm)))
  surj z := by
    obtain ⟨m₁, hm₁, N₀, hN₀⟩ := clear z.num
    obtain ⟨m₂, hm₂, D₀, hD₀'⟩ := clear z.denom
    have hD : z.denom ≠ 0 := RatFunc.denom_ne_zero z
    have hD₀ : C (m₁ : ℤ) * D₀ ≠ 0 := by
      intro h0
      have := congrArg (Polynomial.map (Int.castRingHom ℚ)) h0
      rw [Polynomial.map_mul, Polynomial.map_C, hD₀', Polynomial.map_zero] at this
      simp only [eq_intCast] at this
      rcases mul_eq_zero.mp this with h | h
      · rw [Polynomial.C_eq_zero, Int.cast_eq_zero] at h; exact hm₁ h
      · rcases mul_eq_zero.mp h with h | h
        · rw [Polynomial.C_eq_zero, Int.cast_eq_zero] at h; exact hm₂ h
        · exact hD h
    refine ⟨⟨C m₂ * N₀, ⟨C m₁ * D₀, mem_nonZeroDivisors_of_ne_zero hD₀⟩⟩, ?_⟩
    have hDa : algebraMap ℚ[X] (RatFunc ℚ) z.denom ≠ 0 := by
      intro h0; exact hD (IsFractionRing.injective ℚ[X] (RatFunc ℚ) (h0.trans (map_zero _).symm))
    simp only [halg, RingHom.coe_comp, Function.comp_apply, Polynomial.coe_mapRingHom,
      Polynomial.map_mul, Polynomial.map_C, hN₀, hD₀', Int.coe_castRingHom, map_mul]
    nth_rewrite 1 [← RatFunc.num_div_denom z]
    field_simp
  exists_of_eq {x y} h := ⟨1, by rw [halg] at h; simp [iota_inj h]⟩


theorem norm_int {R K L : Type*} [CommRing R] [Field K] [CommRing L] [Algebra R K] [Algebra K L]
    [Algebra R L] [IsScalarTower R K L] {n : Type*} [Fintype n] [DecidableEq n]
    (b : Module.Basis n K L) (x : L) (hx : IsIntegral R x) :
    IsIntegral R (Algebra.norm K x) := by
  classical
  obtain ⟨m, hm, hmx⟩ := hx
  set Ω := AlgebraicClosure K
  set ψ := algebraMap K Ω
  set M := Algebra.leftMulMatrix b x
  set M' := ψ.mapMatrix M
  have hdet : ψ (Algebra.norm K x) = M'.det := by
    rw [Algebra.norm_eq_matrix_det b x, RingHom.map_det]
  rw [← isIntegral_algebraMap_iff ψ.injective, hdet,
    Matrix.det_eq_prod_roots_charpoly_of_splits (IsAlgClosed.splits _)]
  refine IsIntegral.multiset_prod (fun r hr => ?_)
  have hroot : IsRoot M'.charpoly r := (mem_roots (Matrix.charpoly_monic _).ne_zero).mp hr
  rcases isEmpty_or_nonempty n with hn | hn
  · exfalso
    simp [Matrix.charpoly, Matrix.det_isEmpty] at hroot
  have hspec := Matrix.mem_spectrum_of_isRoot_charpoly hroot
  set mΩ := m.map (algebraMap R Ω) with hmΩ
  have h0 : aeval M' mΩ = 0 := by
    have hK : aeval x (m.map (algebraMap R K)) = 0 := by
      rw [aeval_map_algebraMap]; exact hmx
    have hM : aeval M (m.map (algebraMap R K)) = 0 := by
      rw [show M = Algebra.leftMulMatrix b x from rfl, aeval_algHom_apply, hK, map_zero]
    have : aeval M' mΩ = ψ.mapMatrix (aeval M (m.map (algebraMap R K))) := by
      rw [hmΩ, IsScalarTower.algebraMap_eq R K Ω, ← Polynomial.map_map, aeval_map_algebraMap]
      simp only [aeval_def, M']
      rw [Polynomial.hom_eval₂]
      congr 1
      ext a i j
      simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply, ψ]
      split_ifs <;> simp
    rw [this, hM, map_zero]
  have hev := spectrum.subset_polynomial_aeval M' mΩ ⟨r, hspec, rfl⟩
  rw [h0, spectrum.zero_eq] at hev
  refine ⟨m, hm, ?_⟩
  show eval₂ (algebraMap R Ω) r m = 0
  rw [← eval_map]
  exact hev

theorem root_case : ∀ P : Model, (genericCurve P).Δ ≠ 0 →
    let g : (RatFunc ℚ)[X] :=
      X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆
    g.roots ≠ 0 →
    let φ : ℤ[X] →+* AdjoinRoot g := (AdjoinRoot.of g).comp
      ((algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ)))
    ∀ x : AdjoinRoot g, φ.IsIntegralElem x →
      ∃ f : ℤ[X], Algebra.norm (RatFunc ℚ) x =
        (algebraMap ℚ[X] (RatFunc ℚ)) (f.map (Int.castRingHom ℚ)) := by
  intro P hP g h0 φ x hx
  have hmon : g.Monic := by
    show (X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆ : (RatFunc ℚ)[X]).Monic
    monicity!
  letI alg1 : Algebra ℤ[X] (RatFunc ℚ) :=
    ((algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))).toAlgebra
  haveI := frac alg1 rfl
  have hxi : IsIntegral ℤ[X] x := by
    have hφ : algebraMap ℤ[X] (AdjoinRoot g) = φ := by
      ext y
      · rfl
      · rfl
    unfold IsIntegral; rw [hφ]; exact hx
  have hn := norm_int (AdjoinRoot.powerBasis' hmon).basis x hxi
  obtain ⟨f, hf⟩ := IsIntegrallyClosed.isIntegral_iff.mp hn
  exact ⟨f, hf.symm⟩

end OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 :=
  OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2.root_case
