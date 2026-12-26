import OMAReductions.R_wp_convergence_of_the_flint_hills_series_R1_H1_R1_H2_R1_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, "The irrationality exponent of pi is 2" (2026),
repo https://github.com/openai/math, commit 3344da59991ed94f9ba711217b29c1d760badfa6,
path lean/OAI/NumberTheory/PiExponent, license Apache-2.0.
Statement H1 of wp-convergence-of-the-flint-hills-series.R1 credited to @mucoucah.
This closed atomic reduction tree partitions the 839-module (4.1 MB) formal proof of
`GlobalInterpolationStatement` into 9 reductions and 10 leaf proofs (each <= 460 KB).
-/

-- === MOD 232: OAI.NumberTheory.PiExponent.Geometry.FiniteNormalizationGrowth ===
section
namespace OAI
namespace PiExponentJets.W29
open MvPolynomial Submodule
open scoped BigOperators
section CoefficientPieces
variable {k R τ : Type*} [Field k] [CommRing R] [Algebra k R]
  [Fintype τ] {m : ℕ}
public noncomputable def boundedCoefficientMap (g : MvPolynomial τ k →ₐ[k] R)
    (e : Fin m → R) (n : ℕ) :
    (Fin m → restrictTotalDegree τ k n) →ₗ[k] R where
  toFun p := ∑ j, g (p j) * e j
  map_add' p q := by simp [map_add, add_mul, Finset.sum_add_distrib]
  map_smul' c p := by simp [map_smul, Finset.smul_sum]
public noncomputable def generatorPiece (g : MvPolynomial τ k →ₐ[k] R)
    (e : Fin m → R) (n : ℕ) : Submodule k R :=
  LinearMap.range (boundedCoefficientMap g e n)
omit [Fintype τ] in
lemma mem_generatorPiece (g : MvPolynomial τ k →ₐ[k] R) (e : Fin m → R)
    (n : ℕ) (r : R) : r ∈ generatorPiece g e n ↔
      ∃ p : Fin m → MvPolynomial τ k,
        (∀ j, (p j).totalDegree ≤ n) ∧ (∑ j, g (p j) * e j) = r := by
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨fun j => p j, fun j => (mem_restrictTotalDegree τ _ _).mp (p j).property, rfl⟩
  · rintro ⟨p, hp, hpr⟩
    exact ⟨fun j => ⟨p j, (mem_restrictTotalDegree τ _ _).mpr (hp j)⟩, hpr⟩
omit [Fintype τ] in
lemma generatorPiece_mono (g : MvPolynomial τ k →ₐ[k] R) (e : Fin m → R) :
    Monotone (generatorPiece g e) := by
  intro a b hab r hr
  obtain ⟨p, hp, hpr⟩ := (mem_generatorPiece g e a r).mp hr
  exact (mem_generatorPiece g e b r).mpr ⟨p, fun j => (hp j).trans hab, hpr⟩
public noncomputable instance generatorPiece_finite (g : MvPolynomial τ k →ₐ[k] R)
    (e : Fin m → R) (n : ℕ) : Module.Finite k (generatorPiece g e n) := by
  unfold generatorPiece
  infer_instance
lemma finrank_generatorPiece_le (g : MvPolynomial τ k →ₐ[k] R)
    (e : Fin m → R) (n : ℕ) :
    Module.finrank k (generatorPiece g e n) ≤
      m * Module.finrank k (restrictTotalDegree τ k n) := by
  calc
    Module.finrank k (generatorPiece g e n) ≤
        Module.finrank k (Fin m → restrictTotalDegree τ k n) :=
      LinearMap.finrank_range_le (boundedCoefficientMap g e n)
    _ = m * Module.finrank k (restrictTotalDegree τ k n) := by
      rw [Module.finrank_pi_fintype]
      simp
omit [Fintype τ] in
lemma mul_mem_generatorPiece (g : MvPolynomial τ k →ₐ[k] R) (e : Fin m → R)
    (x : R) (A : Fin m → Fin m → MvPolynomial τ k) (D : ℕ)
    (hA : ∀ j, x * e j = ∑ l, g (A j l) * e l)
    (hD : ∀ j l, (A j l).totalDegree ≤ D)
    {n : ℕ} {r : R} (hr : r ∈ generatorPiece g e n) :
    x * r ∈ generatorPiece g e (n + D) := by
  classical
  obtain ⟨p, hp, rfl⟩ := (mem_generatorPiece g e n r).mp hr
  apply (mem_generatorPiece g e (n + D) _).mpr
  refine ⟨fun l => ∑ j, p j * A j l, ?_, ?_⟩
  · intro l
    exact totalDegree_finsetSum_le fun j _ =>
      (totalDegree_mul (p j) (A j l)).trans (Nat.add_le_add (hp j) (hD j l))
  · simp only [map_sum, map_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    calc
      (∑ l, g (p j) * g (A j l) * e l) =
          g (p j) * (∑ l, g (A j l) * e l) := by
            simp only [Finset.mul_sum, mul_assoc]
      _ = x * (g (p j) * e j) := by rw [← hA j]; ring
end CoefficientPieces
section FiniteMatrices
variable {k R σ τ : Type*} [Field k] [CommRing R] [Algebra k R]
  [Fintype σ]
theorem finite_multiplication_matrices (g : MvPolynomial τ k →ₐ[k] R)
    (hfin : g.Finite) (x : σ → R) :
    ∃ (m D E : ℕ) (e : Fin m → R)
      (A : σ → Fin m → Fin m → MvPolynomial τ k),
      (∀ i j, x i * e j = ∑ l, g (A i j l) * e l) ∧
      (∀ i j l, (A i j l).totalDegree ≤ D) ∧
      (1 : R) ∈ generatorPiece g e E := by
  classical
  let : Algebra (MvPolynomial τ k) R := g.toRingHom.toAlgebra
  let : Module.Finite (MvPolynomial τ k) R := hfin
  obtain ⟨m, e, he⟩ := Module.Finite.exists_fin (R := MvPolynomial τ k) (M := R)
  have hex (r : R) : ∃ p : Fin m → MvPolynomial τ k, ∑ j, g (p j) * e j = r := by
    have hr : r ∈ Submodule.span (MvPolynomial τ k) (Set.range e) := by rw [he]; trivial
    obtain ⟨p, hp⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hr
    refine ⟨p, ?_⟩
    change (∑ j, g (p j) * e j) = r at hp
    exact hp
  choose A hA using fun i j => hex (x i * e j)
  obtain ⟨p, hp⟩ := hex 1
  let D := Finset.univ.sup fun i => Finset.univ.sup fun j =>
    Finset.univ.sup fun l => (A i j l).totalDegree
  let E := Finset.univ.sup fun j => (p j).totalDegree
  refine ⟨m, D, E, e, A, fun i j => (hA i j).symm, ?_, ?_⟩
  · intro i j l
    calc
      (A i j l).totalDegree
          ≤ Finset.univ.sup (fun l => (A i j l).totalDegree) :=
            Finset.le_sup (f := fun l => (A i j l).totalDegree) (Finset.mem_univ l)
      _ ≤ Finset.univ.sup (fun j => Finset.univ.sup (fun l => (A i j l).totalDegree)) :=
            Finset.le_sup (f := fun j => Finset.univ.sup
              (fun l => (A i j l).totalDegree)) (Finset.mem_univ j)
      _ ≤ D := Finset.le_sup (f := fun i => Finset.univ.sup
          (fun j => Finset.univ.sup (fun l => (A i j l).totalDegree)))
          (Finset.mem_univ i)
  · exact (mem_generatorPiece g e E 1).mpr
      ⟨p, fun j => Finset.le_sup (f := fun j => (p j).totalDegree)
        (Finset.mem_univ j), hp⟩
end FiniteMatrices
section Propagation
variable {k R σ τ : Type*} [Field k] [CommRing R] [Algebra k R]
  {m D E : ℕ}
lemma variable_pow_mem_generatorPiece (g : MvPolynomial τ k →ₐ[k] R)
    (e : Fin m → R) (f : MvPolynomial σ k →ₐ[k] R)
    (A : σ → Fin m → Fin m → MvPolynomial τ k)
    (hA : ∀ i j, f (X i) * e j = ∑ l, g (A i j l) * e l)
    (hD : ∀ i j l, (A i j l).totalDegree ≤ D)
    {n : ℕ} {r : R} (hr : r ∈ generatorPiece g e n) (i : σ) (a : ℕ) :
    r * f (X i) ^ a ∈ generatorPiece g e (n + a * D) := by
  induction a with
  | zero => simpa using hr
  | succ a ih =>
    have h := mul_mem_generatorPiece g e (f (X i)) (A i) D (hA i) (hD i) ih
    have hdeg : n + (a + 1) * D = n + a * D + D := by ring
    rw [hdeg]
    simpa only [pow_succ, mul_assoc, mul_comm, mul_left_comm] using h
lemma monomial_mem_generatorPiece (g : MvPolynomial τ k →ₐ[k] R)
    (e : Fin m → R) (f : MvPolynomial σ k →ₐ[k] R)
    (A : σ → Fin m → Fin m → MvPolynomial τ k)
    (hA : ∀ i j, f (X i) * e j = ∑ l, g (A i j l) * e l)
    (hD : ∀ i j l, (A i j l).totalDegree ≤ D)
    (h1 : (1 : R) ∈ generatorPiece g e E) (a : σ →₀ ℕ) (c : k) :
    f (monomial a c) ∈ generatorPiece g e (E + (a.sum fun _ e => e) * D) := by
  classical
  induction a using Finsupp.induction with
  | zero =>
    have h := (generatorPiece g e E).smul_mem c h1
    simpa only [Finsupp.sum_zero_index, zero_mul, add_zero, ← C_apply,
      ← MvPolynomial.algebraMap_eq, AlgHom.commutes, Algebra.smul_def, mul_one] using h
  | single_add i a b hbi ha ih =>
    have h := variable_pow_mem_generatorPiece g e f A hA hD ih i a
    have hsum : (Finsupp.single i a + b).sum (fun _ e => e) =
        a + b.sum (fun _ e => e) := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index (by rfl)]
    have hdeg : E + ((Finsupp.single i a + b).sum fun _ e => e) * D =
        E + (b.sum fun _ e => e) * D + a * D := by
      rw [hsum]
      ring
    rw [hdeg, monomial_single_add, map_mul, map_pow]
    simpa only [mul_comm] using h
lemma polynomial_mem_generatorPiece (g : MvPolynomial τ k →ₐ[k] R)
    (e : Fin m → R) (f : MvPolynomial σ k →ₐ[k] R)
    (A : σ → Fin m → Fin m → MvPolynomial τ k)
    (hA : ∀ i j, f (X i) * e j = ∑ l, g (A i j l) * e l)
    (hD : ∀ i j l, (A i j l).totalDegree ≤ D)
    (h1 : (1 : R) ∈ generatorPiece g e E) (p : MvPolynomial σ k) :
    f p ∈ generatorPiece g e (E + p.totalDegree * D) := by
  classical
  have he : f p = ∑ a ∈ p.support, f (monomial a (p.coeff a)) := by
    conv_lhs => rw [p.as_sum, map_sum]
  rw [he]
  apply Submodule.sum_mem
  intro a ha
  exact generatorPiece_mono g e
    (Nat.add_le_add_left (Nat.mul_le_mul_right D (le_totalDegree ha)) E)
    (monomial_mem_generatorPiece g e f A hA hD h1 a (p.coeff a))
end Propagation
variable {k σ τ : Type*} [Field k] [Fintype σ] [Fintype τ]
theorem finite_normalization_upper_growth
    (I : Ideal (MvPolynomial σ k))
    (g : MvPolynomial τ k →ₐ[k] (MvPolynomial σ k ⧸ I)) (hfin : g.Finite) :
    ∃ C E : ℕ, 0 < C ∧ ∀ n : ℕ,
      Module.finrank k (W24.quotientDegreeFiltration I n) ≤
        C * Module.finrank k (restrictTotalDegree τ k (C * n + E)) := by
  classical
  let f := Ideal.Quotient.mkₐ k I
  obtain ⟨m, D, E, e, A, hA, hD, h1⟩ :=
    finite_multiplication_matrices g hfin (fun i : σ => f (X i))
  let C := max (max m D) 1
  have hmC : m ≤ C := (le_max_left m D).trans (le_max_left _ _)
  have hDC : D ≤ C := (le_max_right m D).trans (le_max_left _ _)
  refine ⟨C, E, lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _), fun n => ?_⟩
  have hle : W24.quotientDegreeFiltration I n ≤ generatorPiece g e (C * n + E) := by
    rintro r ⟨p, hp, rfl⟩
    have hpdeg := (mem_restrictTotalDegree σ n p).mp hp
    apply generatorPiece_mono g e
      (show E + p.totalDegree * D ≤ C * n + E by
        have hmul := Nat.mul_le_mul hpdeg hDC
        simpa only [Nat.mul_comm, Nat.add_comm] using Nat.add_le_add_left hmul E)
    exact polynomial_mem_generatorPiece g e f A hA hD h1 p
  calc
    Module.finrank k (W24.quotientDegreeFiltration I n)
        ≤ Module.finrank k (generatorPiece g e (C * n + E)) :=
          Submodule.finrank_mono hle
    _ ≤ m * Module.finrank k (restrictTotalDegree τ k (C * n + E)) :=
      finrank_generatorPiece_le g e _
    _ ≤ C * Module.finrank k (restrictTotalDegree τ k (C * n + E)) :=
      Nat.mul_le_mul_right _ hmC
end PiExponentJets.W29
end OAI
end

-- === MOD 233: OAI.NumberTheory.PiExponent.Polynomials.HomogeneousQuotientDimension ===
section
namespace OAI
noncomputable section
namespace PiExponentJets.W25
open MvPolynomial
open PiExponentJets.W64
open DirectSum
noncomputable local instance {σ R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
variable {k σ : Type*} [Field k]
public def quotientDegreeProjection (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)) (n : ℕ) :
    (MvPolynomial σ k ⧸ I) →ₗ[k] (MvPolynomial σ k ⧸ I) :=
  (I.restrictScalars k).liftQ
    ((Ideal.Quotient.mkₐ k I).toLinearMap.comp
      (GradedAlgebra.proj (MvPolynomial.homogeneousSubmodule σ k) n)) (by
    intro p hp
    change Ideal.Quotient.mk I
      (GradedAlgebra.proj (MvPolynomial.homogeneousSubmodule σ k) n p) = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact (Ideal.IsHomogeneous.mem_iff
      (MvPolynomial.homogeneousSubmodule σ k) hI).mp hp n)
@[simp] theorem quotientDegreeProjection_mk (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)) (n : ℕ)
    (p : MvPolynomial σ k) :
    quotientDegreeProjection I hI n (Ideal.Quotient.mk I p) =
      Ideal.Quotient.mk I
        (GradedAlgebra.proj (MvPolynomial.homogeneousSubmodule σ k) n p) := rfl
theorem quotientDegreeProjection_of_mem (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (n m : ℕ) (x : MvPolynomial σ k ⧸ I) (hx : x ∈ quotientSection I m) :
    quotientDegreeProjection I hI n x = if n = m then x else 0 := by
  obtain ⟨p, hp, rfl⟩ := hx
  change quotientDegreeProjection I hI n (Ideal.Quotient.mk I p) = _
  rw [quotientDegreeProjection_mk, GradedAlgebra.proj_apply]
  by_cases hnm : n = m
  · subst n
    rw [DirectSum.decompose_of_mem_same (MvPolynomial.homogeneousSubmodule σ k) hp]
    simp
  · rw [DirectSum.decompose_of_mem_ne (MvPolynomial.homogeneousSubmodule σ k) hp
      (Ne.symm hnm)]
    simp [hnm]
theorem quotientSection_iSupIndep (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)) :
    iSupIndep (quotientSection I) := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s v hv hsum i hi
  have hcalc : quotientDegreeProjection I hI i (∑ j ∈ s, v j) = v i := by
    rw [map_sum]
    calc
      ∑ j ∈ s, quotientDegreeProjection I hI i (v j) =
          ∑ j ∈ s, if i = j then v j else 0 := by
        apply Finset.sum_congr rfl
        intro j hj
        exact quotientDegreeProjection_of_mem I hI i j (v j) (hv j hj)
      _ = v i := by simp [hi]
  rw [hsum, map_zero] at hcalc
  exact hcalc.symm
theorem quotientSection_iSup_eq_top (I : Ideal (MvPolynomial σ k)) :
    (⨆ n, quotientSection I n) = ⊤ := by
  simp only [quotientSection, ← Submodule.map_iSup]
  rw [(DirectSum.Decomposition.isInternal
    (MvPolynomial.homogeneousSubmodule σ k)).submodule_iSup_eq_top]
  rw [Submodule.map_top]
  exact LinearMap.range_eq_top.mpr (Ideal.Quotient.mkₐ_surjective k I)
theorem quotientSection_isInternal (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)) :
    DirectSum.IsInternal (quotientSection I) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (quotientSection_iSupIndep I hI) (quotientSection_iSup_eq_top I)
public def homogeneousQuotientDirectSumEquiv (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)) :
    (⨁ n : ℕ, quotientSection I n) ≃ₗ[k] (MvPolynomial σ k ⧸ I) :=
  LinearEquiv.ofBijective (DirectSum.coeLinearMap (quotientSection I))
    (quotientSection_isInternal I hI)
theorem quotientSection_bounded_iSup_eq_top (I : Ideal (MvPolynomial σ k)) (B : ℕ)
    (hzero : ∀ n, B < n → quotientSection I n = ⊥) :
    (⨆ n : Fin (B+1), quotientSection I n.val) = ⊤ := by
  rw [← quotientSection_iSup_eq_top I]
  apply le_antisymm
  · exact iSup_le fun n => le_iSup (quotientSection I) n.val
  · apply iSup_le
    intro n
    by_cases hn : n < B+1
    · exact le_iSup (fun j : Fin (B+1) => quotientSection I j.val) ⟨n, hn⟩
    · rw [hzero n (Nat.lt_of_succ_le (Nat.le_of_not_lt hn))]
      exact bot_le
public def boundedHomogeneousQuotientEquiv (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)) (B : ℕ)
    (hzero : ∀ n, B < n → quotientSection I n = ⊥) :
    (⨁ n : Fin (B+1), quotientSection I n.val) ≃ₗ[k] (MvPolynomial σ k ⧸ I) :=
  LinearEquiv.ofBijective
    (DirectSum.coeLinearMap (fun n : Fin (B+1) => quotientSection I n.val))
    (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      ((quotientSection_iSupIndep I hI).comp Fin.val_injective)
      (quotientSection_bounded_iSup_eq_top I B hzero))
variable [Finite σ]
theorem homogeneousQuotient_finite (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)) (B : ℕ)
    (hzero : ∀ n, B < n → quotientSection I n = ⊥) :
    Module.Finite k (MvPolynomial σ k ⧸ I) :=
  Module.Finite.equiv (boundedHomogeneousQuotientEquiv I hI B hzero)
theorem homogeneousQuotient_finrank_eq_sum (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)) (B : ℕ)
    (hzero : ∀ n, B < n → quotientSection I n = ⊥) :
    Module.finrank k (MvPolynomial σ k ⧸ I) =
      ∑ n : Fin (B+1), Module.finrank k (quotientSection I n.val) := by
  rw [← (boundedHomogeneousQuotientEquiv I hI B hzero).finrank_eq,
    Module.finrank_directSum]
end PiExponentJets.W25
end
end OAI
end

-- === MOD 234: OAI.NumberTheory.PiExponent.LocalAlgebra.CumulativeHilbertSections ===
section
namespace OAI
noncomputable section
namespace PiExponentJets.W25
open MvPolynomial DirectSum
open PiExponentJets.W24 PiExponentJets.W64
noncomputable local instance {σ R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
variable {k σ : Type*} [Field k]
theorem restrictTotalDegree_eq_iSup_homogeneous (n : ℕ) :
    restrictTotalDegree σ k n =
      ⨆ j : Fin (n + 1), homogeneousSubmodule σ k j.val := by
  classical
  apply le_antisymm
  · intro p hp
    have hpdegree : p.totalDegree ≤ n := (mem_restrictTotalDegree σ _ _).mp hp
    have hsum : (∑ j ∈ Finset.range (p.totalDegree + 1), homogeneousComponent j p) ∈
        ⨆ j : Fin (n + 1), homogeneousSubmodule σ k j.val := by
      apply Submodule.sum_mem
      intro j hj
      have hjdegree : j ≤ n :=
        (Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hpdegree
      exact (le_iSup (fun a : Fin (n + 1) => homogeneousSubmodule σ k a.val)
        ⟨j, Nat.lt_succ_of_le hjdegree⟩) (homogeneousComponent_mem j p)
    simpa only [sum_homogeneousComponent] using hsum
  · apply iSup_le
    intro j p hp
    apply (mem_restrictTotalDegree σ _ _).mpr
    exact (show p.IsHomogeneous j.val from hp).totalDegree_le.trans
      (Nat.le_of_lt_succ j.isLt)
theorem quotientDegreeFiltration_eq_iSup_sections
    (I : Ideal (MvPolynomial σ k)) (n : ℕ) :
    quotientDegreeFiltration I n =
      ⨆ j : Fin (n + 1), quotientSection I j.val := by
  unfold quotientDegreeFiltration quotientSection
  rw [restrictTotalDegree_eq_iSup_homogeneous, Submodule.map_iSup]
theorem cumulativeSectionMap_injective (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (homogeneousSubmodule σ k)) (n : ℕ) :
    Function.Injective
      (DirectSum.coeLinearMap (fun j : Fin (n + 1) => quotientSection I j.val)) :=
  ((quotientSection_iSupIndep I hI).comp Fin.val_injective).dfinsupp_lsum_injective
theorem cumulativeSectionMap_range (I : Ideal (MvPolynomial σ k)) (n : ℕ) :
    LinearMap.range
        (DirectSum.coeLinearMap (fun j : Fin (n + 1) => quotientSection I j.val)) =
      quotientDegreeFiltration I n := by
  rw [DirectSum.range_coeLinearMap, quotientDegreeFiltration_eq_iSup_sections]
public def cumulativeHomogeneousQuotientEquiv (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (homogeneousSubmodule σ k)) (n : ℕ) :
    (⨁ j : Fin (n + 1), quotientSection I j.val) ≃ₗ[k]
      quotientDegreeFiltration I n :=
  (LinearEquiv.ofInjective
    (DirectSum.coeLinearMap (fun j : Fin (n + 1) => quotientSection I j.val))
    (cumulativeSectionMap_injective I hI n)).trans
      (LinearEquiv.ofEq _ _ (cumulativeSectionMap_range I n))
@[simp] theorem cumulativeHomogeneousQuotientEquiv_apply
    (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (homogeneousSubmodule σ k)) (n : ℕ)
    (x : ⨁ j : Fin (n + 1), quotientSection I j.val) :
    (cumulativeHomogeneousQuotientEquiv I hI n x : MvPolynomial σ k ⧸ I) =
      DirectSum.coeLinearMap (fun j : Fin (n + 1) => quotientSection I j.val) x := rfl
variable [Finite σ]
theorem quotientDegreeFiltration_finrank_eq_sum_fin
    (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (homogeneousSubmodule σ k)) (n : ℕ) :
    Module.finrank k (quotientDegreeFiltration I n) =
      ∑ j : Fin (n + 1), Module.finrank k (quotientSection I j.val) := by
  rw [← (cumulativeHomogeneousQuotientEquiv I hI n).finrank_eq,
    Module.finrank_directSum]
theorem quotientDegreeFiltration_finrank_eq_sum
    (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (homogeneousSubmodule σ k)) (n : ℕ) :
    Module.finrank k (quotientDegreeFiltration I n) =
      ∑ j ∈ Finset.range (n + 1), Module.finrank k (quotientSection I j) := by
  rw [quotientDegreeFiltration_finrank_eq_sum_fin I hI n]
  exact Fin.sum_univ_eq_sum_range
    (fun j : ℕ => Module.finrank k (quotientSection I j)) (n + 1)
end PiExponentJets.W25
end
end OAI
end

-- === MOD 235: OAI.NumberTheory.PiExponent.Polynomials.PolynomialCumulative ===
section
namespace OAI
namespace PiExponentJets.W24
open Polynomial Finset
public noncomputable def powerPrefixPolynomial (d : ℕ) : Polynomial ℚ :=
  C ((d + 1 : ℚ)⁻¹) * (Polynomial.bernoulli (d + 1) - C (_root_.bernoulli (d + 1)))
theorem powerPrefixPolynomial_eval (d n : ℕ) :
    (powerPrefixPolynomial d).eval (n : ℚ) = ∑ j ∈ range n, (j : ℚ) ^ d := by
  rw [powerPrefixPolynomial, eval_mul, eval_C, eval_sub, eval_C]
  rw [← Polynomial.sum_range_pow_eq_bernoulli_sub n d]
  have hd : (d + 1 : ℚ) ≠ 0 := by positivity
  exact inv_mul_cancel_left₀ hd _
theorem powerPrefixPolynomial_degree_le (d : ℕ) :
    (powerPrefixPolynomial d).natDegree ≤ d + 1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  have hj0 : j ≠ 0 := by omega
  simp only [powerPrefixPolynomial, coeff_C_mul, coeff_sub,
    Polynomial.coeff_bernoulli, if_neg (by omega : ¬j ≤ d + 1),
    coeff_C, if_neg hj0, sub_zero, mul_zero]
theorem powerPrefixPolynomial_top_coefficient (d : ℕ) :
    (powerPrefixPolynomial d).coeff (d + 1) = (d + 1 : ℚ)⁻¹ := by
  simp [powerPrefixPolynomial, coeff_C_mul, Polynomial.coeff_bernoulli]
public noncomputable def polynomialPrefix (p : Polynomial ℚ) : Polynomial ℚ :=
  ∑ i ∈ range (p.natDegree + 1), C (p.coeff i) * powerPrefixPolynomial i
theorem polynomialPrefix_eval (p : Polynomial ℚ) (n : ℕ) :
    (polynomialPrefix p).eval (n : ℚ) = ∑ j ∈ range n, p.eval (j : ℚ) := by
  simp only [polynomialPrefix, eval_finsetSum, eval_mul, eval_C,
    powerPrefixPolynomial_eval, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  exact (Polynomial.eval_eq_sum_range (p := p) (j : ℚ)).symm
theorem polynomialPrefix_degree_le (p : Polynomial ℚ) :
    (polynomialPrefix p).natDegree ≤ p.natDegree + 1 := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_C_mul_le _ _).trans
    ((powerPrefixPolynomial_degree_le i).trans (by
      have hii := Finset.mem_range.mp hi
      omega))
theorem polynomialPrefix_top_coefficient (p : Polynomial ℚ) :
    (polynomialPrefix p).coeff (p.natDegree + 1) =
      p.leadingCoeff * (p.natDegree + 1 : ℚ)⁻¹ := by
  rw [polynomialPrefix, finsetSum_coeff]
  rw [Finset.sum_eq_single p.natDegree]
  · rw [coeff_C_mul, powerPrefixPolynomial_top_coefficient, coeff_natDegree]
  · intro i hi hne
    have hz : (powerPrefixPolynomial i).coeff (p.natDegree + 1) = 0 :=
      coeff_eq_zero_of_natDegree_lt ((powerPrefixPolynomial_degree_le i).trans_lt (by
        have hii := Finset.mem_range.mp hi
        omega))
    rw [coeff_C_mul, hz, mul_zero]
  · intro h
    exact (h (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim
theorem polynomialPrefix_natDegree (p : Polynomial ℚ) (hp : p ≠ 0) :
    (polynomialPrefix p).natDegree = p.natDegree + 1 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero (polynomialPrefix_degree_le p)
  rw [polynomialPrefix_top_coefficient]
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr hp) (inv_ne_zero (by positivity))
theorem exists_eventual_cumulative_polynomial
    (values : ℕ → ℕ) (p : Polynomial ℚ) (hp0 : p ≠ 0) (N : ℕ)
    (hp : ∀ n : ℕ, N ≤ n → p.eval (n : ℚ) = (values n : ℚ)) :
    ∃ q : Polynomial ℚ, q.natDegree = p.natDegree + 1 ∧
      ∀ n : ℕ, N ≤ n → q.eval (n : ℚ) =
        ((∑ j ∈ range (n + 1), values j : ℕ) : ℚ) := by
  let c : ℚ := (∑ j ∈ range N, (values j : ℚ)) - (polynomialPrefix p).eval (N : ℚ)
  let q : Polynomial ℚ := (polynomialPrefix p).comp (X + C 1) + C c
  have hsum (m : ℕ) (hm : N ≤ m) :
      (polynomialPrefix p).eval (m : ℚ) + c = ∑ j ∈ range m, (values j : ℚ) := by
    induction m, hm using Nat.le_induction with
    | base => simp [c]
    | succ m hm ih =>
        rw [polynomialPrefix_eval, Finset.sum_range_succ,
          ← polynomialPrefix_eval, hp m hm, Finset.sum_range_succ]
        linarith
  refine ⟨q, ?_, ?_⟩
  · simp only [q, natDegree_add_C, natDegree_comp, natDegree_X, mul_one,
      polynomialPrefix_natDegree p hp0]
  · intro n hn
    simpa only [q, eval_add, eval_comp, eval_X, eval_C, Nat.cast_add, Nat.cast_one,
      Nat.cast_sum] using hsum (n + 1) (by omega)
end PiExponentJets.W24
end OAI
end

-- === MOD 236: OAI.NumberTheory.PiExponent.Polynomials.PolynomialGrowthRanks ===
section
namespace OAI
open scoped BigOperators
namespace PiExponentJets.W32
public def exponentBall (d n : ℕ) : Finset (Fin d →₀ ℕ) :=
  (Finset.range (n + 1)).biUnion fun m => (Finset.univ : Finset (Fin d)).finsuppAntidiag m
@[simp] theorem mem_exponentBall (d n : ℕ) (a : Fin d →₀ ℕ) :
    a ∈ exponentBall d n ↔ a.sum (fun _ e => e) ≤ n := by
  simp only [exponentBall, Finset.mem_biUnion, Finset.mem_range,
    Finset.mem_finsuppAntidiag', Finset.subset_univ, and_true]
  constructor
  · rintro ⟨m, hm, hsum⟩
    omega
  · intro h
    exact ⟨a.sum (fun _ e => e), by omega, rfl⟩
theorem card_exponentBall (d n : ℕ) : (exponentBall d n).card = (n + d).choose d := by
  classical
  have hdis : (↑(Finset.range (n + 1)) : Set ℕ).PairwiseDisjoint
      (fun m => (Finset.univ : Finset (Fin d)).finsuppAntidiag m) := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro a hai haj
    have hi' := (Finset.mem_finsuppAntidiag'.mp hai).1
    have hj' := (Finset.mem_finsuppAntidiag'.mp haj).1
    exact hij (hi'.symm.trans hj')
  rw [exponentBall, Finset.card_biUnion hdis]
  simp_rw [Finset.card_finsuppAntidiag_nat_eq_multichoose, Finset.card_univ, Fintype.card_fin]
  exact Nat.sum_range_multichoose n d
theorem finrank_restrictTotalDegree (k : Type*) [Field k] (d n : ℕ) :
    Module.finrank k (MvPolynomial.restrictTotalDegree (Fin d) k n) = (n + d).choose d := by
  classical
  have hs : {a : Fin d →₀ ℕ | a.sum (fun _ e => e) ≤ n} =
      (↑(exponentBall d n) : Set (Fin d →₀ ℕ)) := by
    ext a
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, mem_exponentBall]
  change Module.finrank k (MvPolynomial.restrictSupport k
    {a : Fin d →₀ ℕ | a.sum (fun _ e => e) ≤ n}) = _
  rw [hs, ← card_exponentBall]
  let b : Module.Basis (exponentBall d n) k
      (MvPolynomial.restrictSupport k
        (↑(exponentBall d n) : Set (Fin d →₀ ℕ))) :=
    MvPolynomial.basisRestrictSupport k
      (↑(exponentBall d n) : Set (Fin d →₀ ℕ))
  exact Module.finrank_eq_card_finset_basis b
public noncomputable def polynomialGrowth (d : ℕ) : Polynomial ℚ :=
  Polynomial.preHilbertPoly ℚ d 0
@[simp] theorem polynomialGrowth_eval (d n : ℕ) :
    (polynomialGrowth d).eval (n : ℚ) = ((n + d).choose d : ℚ) := by
  simpa [polynomialGrowth] using
    OAI.preHilbertPoly_eq_choose_add_sub_oai ℚ d (k := 0) (n := n) (Nat.zero_le (n + d))
theorem polynomialGrowth_eval_finrank (k : Type*) [Field k] (d n : ℕ) :
    (polynomialGrowth d).eval (n : ℚ) =
      (Module.finrank k (MvPolynomial.restrictTotalDegree (Fin d) k n) : ℚ) := by
  rw [polynomialGrowth_eval, finrank_restrictTotalDegree]
@[simp] theorem polynomialGrowth_natDegree (d : ℕ) :
    (polynomialGrowth d).natDegree = d :=
  Polynomial.natDegree_preHilbertPoly ℚ d 0
theorem polynomialGrowth_leadingCoeff (d : ℕ) :
    (polynomialGrowth d).leadingCoeff = (d.factorial : ℚ)⁻¹ :=
  Polynomial.leadingCoeff_preHilbertPoly ℚ d 0
theorem polynomialGrowth_leadingCoeff_pos (d : ℕ) :
    0 < (polynomialGrowth d).leadingCoeff := by
  rw [polynomialGrowth_leadingCoeff]
  positivity
theorem exists_polynomialGrowth (k : Type*) [Field k] (d : ℕ) :
    ∃ b : Polynomial ℚ,
      (∀ n : ℕ, b.eval (n : ℚ) =
        (Module.finrank k (MvPolynomial.restrictTotalDegree (Fin d) k n) : ℚ)) ∧
      b.natDegree = d ∧ 0 < b.leadingCoeff := by
  exact ⟨polynomialGrowth d, polynomialGrowth_eval_finrank k d,
    polynomialGrowth_natDegree d, polynomialGrowth_leadingCoeff_pos d⟩
public noncomputable def scaledPolynomialGrowth (c d : ℕ) : Polynomial ℚ :=
  Polynomial.C (c : ℚ) * polynomialGrowth d
theorem scaledPolynomialGrowth_natDegree_le (c d : ℕ) :
    (scaledPolynomialGrowth c d).natDegree ≤ d := by
  exact (Polynomial.natDegree_C_mul_le _ _).trans_eq (polynomialGrowth_natDegree d)
theorem scaledPolynomialGrowth_eval_finrank (k : Type*) [Field k]
    (c d n : ℕ) :
    (scaledPolynomialGrowth c d).eval (n : ℚ) =
      (c : ℚ) * (Module.finrank k
        (MvPolynomial.restrictTotalDegree (Fin d) k n) : ℚ) := by
  rw [scaledPolynomialGrowth, Polynomial.eval_C_mul, polynomialGrowth_eval_finrank k]
end PiExponentJets.W32
end OAI
end

-- === MOD 237: OAI.NumberTheory.PiExponent.LocalAlgebra.PrimeHilbertComparison ===
section
namespace OAI
namespace PiExponentJets.W24
open MvPolynomial Polynomial Finset
open PiExponentJets.W64
noncomputable local instance {σ R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
variable {k σ : Type*} [Field k] [Fintype σ]
theorem normalization_binomial_lower_bound (s : ℕ)
    (I : Ideal (MvPolynomial σ k))
    (g : MvPolynomial (Fin s) k →ₐ[k] (MvPolynomial σ k ⧸ I))
    (hg : Function.Injective g) (F : Fin s → MvPolynomial σ k)
    (hF : ∀ i, Ideal.Quotient.mk I (F i) = g (MvPolynomial.X i))
    (D : ℕ) (hD : ∀ i, (F i).totalDegree ≤ D) (m : ℕ) :
    (m + s).choose s ≤ Module.finrank k (quotientDegreeFiltration I (D * m)) := by
  let L : restrictTotalDegree (Fin s) k m →ₗ[k]
      quotientDegreeFiltration I (D * m) :=
    { toFun := fun p => ⟨g p, by
        simpa only [Nat.mul_comm D m] using
          normalization_mem_quotientDegreeFiltration I g F hF D hD m p
            ((mem_restrictTotalDegree _ _ _).mp p.property)⟩
      map_add' := fun p q => Subtype.ext (g.map_add p q)
      map_smul' := fun c p => Subtype.ext (g.toLinearMap.map_smul c p) }
  rw [← W32.finrank_restrictTotalDegree k s m]
  exact LinearMap.finrank_le_finrank_of_injective (f := L)
    (fun p q h => Subtype.ext (hg (congrArg Subtype.val h)))
theorem normalization_binomial_lower_growth (s : ℕ)
    (I : Ideal (MvPolynomial σ k))
    (g : MvPolynomial (Fin s) k →ₐ[k] (MvPolynomial σ k ⧸ I))
    (hg : Function.Injective g) :
    ∃ D : ℕ, 0 < D ∧ ∀ m : ℕ,
      (m + s).choose s ≤ Module.finrank k (quotientDegreeFiltration I (D * m)) := by
  classical
  choose F hF using fun i : Fin s => Ideal.Quotient.mk_surjective (g (MvPolynomial.X i))
  let D := max (Finset.univ.sup fun i => (F i).totalDegree) 1
  have hD : ∀ i, (F i).totalDegree ≤ D := fun i =>
    (Finset.le_sup (f := fun j : Fin s => (F j).totalDegree)
      (Finset.mem_univ i)).trans (le_max_left _ _)
  exact ⟨D, lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _),
    normalization_binomial_lower_bound s I g hg F hF D hD⟩
theorem prime_quotientDegreeFiltration_finrank_pos
    (P : Ideal (MvPolynomial σ k)) [P.IsPrime]
    (hP : P.IsHomogeneous (homogeneousSubmodule σ k))
    (i : σ) (hi : MvPolynomial.X i ∉ P) (n : ℕ) :
    0 < Module.finrank k (quotientDegreeFiltration P n) := by
  rw [W25.quotientDegreeFiltration_finrank_eq_sum P hP n]
  exact (W27.prime_quotientSection_finrank_pos P i hi 0).trans_le
    (Finset.single_le_sum (s := Finset.range (n + 1)) (a := 0)
      (f := fun j => Module.finrank k (quotientSection P j))
      (fun j _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.zero_lt_succ n)))
theorem prime_hilbert_natDegree_add_one_eq_krullDim
    (P : Ideal (MvPolynomial σ k)) [P.IsPrime]
    (hP : P.IsHomogeneous (homogeneousSubmodule σ k))
    (i : σ) (hi : MvPolynomial.X i ∉ P)
    (p : Polynomial ℚ) (N : ℕ)
    (hp : ∀ n : ℕ, N ≤ n → p.eval (n : ℚ) =
      (Module.finrank k (quotientSection P n) : ℚ)) :
    (p.natDegree + 1 : WithBot ℕ∞) = ringKrullDim (MvPolynomial σ k ⧸ P) := by
  have hpl : 0 < p.leadingCoeff :=
    W27.polynomial_leadingCoeff_pos_of_eventually_pos p N (by
      intro n hn
      rw [hp n hn]
      exact_mod_cast W27.prime_quotientSection_finrank_pos P i hi n)
  have hp0 : p ≠ 0 := leadingCoeff_ne_zero.mp (ne_of_gt hpl)
  obtain ⟨q, hqd, hq⟩ := exists_eventual_cumulative_polynomial
    (fun n => Module.finrank k (quotientSection P n)) p hp0 N hp
  have hqv (n : ℕ) (hn : N ≤ n) :
      q.eval (n : ℚ) = (Module.finrank k (quotientDegreeFiltration P n) : ℚ) := by
    rw [hq n hn, W25.quotientDegreeFiltration_finrank_eq_sum P hP n]
  have hql : 0 < q.leadingCoeff :=
    W27.polynomial_leadingCoeff_pos_of_eventually_pos q N (by
      intro n hn
      rw [hqv n hn]
      exact_mod_cast prime_quotientDegreeFiltration_finrank_pos P hP i hi n)
  obtain ⟨s, g, hg, hfin, hdim⟩ :=
    exists_finite_normalization_with_dimension k (MvPolynomial σ k ⧸ P)
  obtain ⟨D, hD, hlo⟩ := normalization_binomial_lower_growth s P g hg
  obtain ⟨C, E, hC, hup⟩ := W29.finite_normalization_upper_growth P g hfin
  have hdeg : q.natDegree = s := natDegree_eq_of_polynomial_growth_bounds
      q (W32.polynomialGrowth s) (W32.scaledPolynomialGrowth C s) s
      hql (W32.polynomialGrowth_leadingCoeff_pos s)
      (W32.polynomialGrowth_natDegree s) (W32.scaledPolynomialGrowth_natDegree_le C s)
      (D : ℚ) 0 (C : ℚ) (E : ℚ) N (by
        intro n hn
        have hDn : N ≤ D * n := hn.trans (by nlinarith)
        rw [add_zero, ← Nat.cast_mul, hqv (D * n) hDn, W32.polynomialGrowth_eval]
        exact_mod_cast hlo n) (by
        intro n hn
        rw [hqv n hn, ← Nat.cast_mul, ← Nat.cast_add,
          W32.scaledPolynomialGrowth_eval_finrank k C s (C * n + E)]
        exact_mod_cast hup n)
  rw [hdim, ← hdeg, hqd]
  norm_cast
theorem exists_prime_hilbert_polynomial_with_dimension
    (P : Ideal (MvPolynomial σ k)) [P.IsPrime]
    (hP : P.IsHomogeneous (homogeneousSubmodule σ k))
    (i : σ) (hi : MvPolynomial.X i ∉ P) :
    ∃ p : Polynomial ℚ,
      (∃ N : ℕ, ∀ n : ℕ, N ≤ n → p.eval (n : ℚ) =
        (Module.finrank k (quotientSection P n) : ℚ)) ∧
      (p.natDegree + 1 : WithBot ℕ∞) = ringKrullDim (MvPolynomial σ k ⧸ P) := by
  obtain ⟨p, N, hp⟩ := exists_homogeneous_hilbert_polynomial σ P hP
  have hp' (n : ℕ) (hn : N + 1 ≤ n) := (hp n (by omega)).symm
  exact ⟨p, ⟨N + 1, hp'⟩,
    prime_hilbert_natDegree_add_one_eq_krullDim P hP i hi p (N + 1) hp'⟩
end PiExponentJets.W24
end OAI
end

-- === MOD 238: OAI.NumberTheory.PiExponent.LocalAlgebra.CompleteIntersectionComponentBound ===
section
namespace OAI
namespace PiExponentJets.W22
open PiExponentJets.W64
open scoped BigOperators
noncomputable local instance {σ R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
variable {k σ : Type*} [Field k] [Fintype σ]
theorem actualHP_regular_sequence
    (rs : List (MvPolynomial σ k)) (degrees : Fin rs.length → ℕ)
    (hhom : ∀ i : Fin rs.length, rs[i].IsHomogeneous (degrees i))
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial σ k) rs)
    (hlen : rs.length < Fintype.card σ)
    (hI : (Ideal.ofList rs).IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)) :
    actualHP (Ideal.ofList rs) hI = regularSequenceHilbertPolynomial rs degrees := by
  apply actualHP_unique _ hI _
    (rationalDegreePolynomial (degreeAt degrees) rs.length).natDegree
  intro n hn
  exact regularSequenceHilbertPolynomial_eventually_exact
    (lt_of_le_of_lt (Nat.zero_le _) hlen) rs degrees hhom hreg hlen.le n hn
omit [Fintype σ] in
theorem regular_degreeAt_product_ne_zero
    (rs : List (MvPolynomial σ k)) (degrees : Fin rs.length → ℕ)
    (hhom : ∀ i : Fin rs.length, rs[i].IsHomogeneous (degrees i))
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial σ k) rs) :
    (∏ i ∈ Finset.range rs.length, degreeAt degrees i : ℕ) ≠ 0 := by
  classical
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  have hi' := Finset.mem_range.mp hi
  simp only [degreeAt, dif_pos hi']
  exact Nat.ne_of_gt (PiExponentSiegel.W20.regular_homogeneous_degrees_pos
    rs degrees hhom hreg ⟨i, hi'⟩)
theorem actualHP_regular_sequence_natDegree
    (rs : List (MvPolynomial σ k)) (degrees : Fin rs.length → ℕ)
    (hhom : ∀ i : Fin rs.length, rs[i].IsHomogeneous (degrees i))
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial σ k) rs)
    (hlen : rs.length < Fintype.card σ)
    (hI : (Ideal.ofList rs).IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)) :
    (actualHP (Ideal.ofList rs) hI).natDegree = Fintype.card σ - rs.length - 1 := by
  rw [actualHP_regular_sequence rs degrees hhom hreg hlen hI]
  have hp : (rationalDegreePolynomial (degreeAt degrees) rs.length).eval 1 ≠ 0 := by
    rw [rationalDegreePolynomial_eval_one]
    exact_mod_cast regular_degreeAt_product_ne_zero rs degrees hhom hreg
  exact (hilbertPolynomial_degree_and_leading _ _ (Nat.sub_pos_of_lt hlen) hp).1
theorem actualMultiplicity_regular_sequence
    (rs : List (MvPolynomial σ k)) (degrees : Fin rs.length → ℕ)
    (hhom : ∀ i : Fin rs.length, rs[i].IsHomogeneous (degrees i))
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial σ k) rs)
    (hlen : rs.length < Fintype.card σ)
    (hI : (Ideal.ofList rs).IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)) :
    actualMultiplicity (Ideal.ofList rs) hI (actualHP (Ideal.ofList rs) hI).natDegree =
      (∏ i ∈ Finset.range rs.length, degreeAt degrees i : ℕ) := by
  rw [actualHP_regular_sequence_natDegree rs degrees hhom hreg hlen hI]
  unfold actualMultiplicity
  rw [actualHP_regular_sequence rs degrees hhom hreg hlen hI]
  exact regularSequenceHilbertPolynomial_multiplicity rs degrees hlen
theorem regular_sequence_component_length_le_degree_product
    (rs : List (MvPolynomial σ k)) (degrees : Fin rs.length → ℕ)
    (hhom : ∀ i : Fin rs.length, rs[i].IsHomogeneous (degrees i))
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial σ k) rs)
    (hlen : rs.length < Fintype.card σ)
    (Q : Ideal (MvPolynomial σ k)) [Q.IsPrime]
    (hQhom : Q.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (hQ : Q ∈ (Ideal.ofList rs).minimalPrimes)
    (v : σ) (hv : MvPolynomial.X v ∉ Q)
    (hdim : ringKrullDim (MvPolynomial σ k ⧸ Q) =
      (Fintype.card σ - rs.length : ℕ)) :
    ∃ m : ℕ,
      Module.length (Localization.AtPrime Q)
        (Localization.AtPrime Q ⧸ (Ideal.ofList rs).map
          (algebraMap (MvPolynomial σ k) (Localization.AtPrime Q))) = m ∧
      m ≤ ∏ i ∈ Finset.range rs.length, degreeAt degrees i := by
  have hI : (Ideal.ofList rs).IsHomogeneous
      (MvPolynomial.homogeneousSubmodule σ k) := by
    simpa only [List.take_length] using
      PiExponentSiegel.W20.prefixIdeal_homogeneous rs degrees hhom rs.length
  obtain ⟨N, hN⟩ := actualHP_eventually Q hQhom
  have hQdim := W24.prime_hilbert_natDegree_add_one_eq_krullDim
    Q hQhom v hv (actualHP Q hQhom) (N+1) (fun n hn => (hN n (by omega)).symm)
  have hQdeg : (actualHP Q hQhom).natDegree + 1 = Fintype.card σ - rs.length := by
    exact_mod_cast hQdim.trans hdim
  have hdegree : (actualHP Q hQhom).natDegree =
      (actualHP (Ideal.ofList rs) hI).natDegree := by
    rw [actualHP_regular_sequence_natDegree rs degrees hhom hreg hlen hI]
    omega
  obtain ⟨m, hm, hpositive, hbound⟩ :=
    component_multiplicity_bound (Ideal.ofList rs) Q hI hQhom hQ v hv hdegree
  refine ⟨m, hm, ?_⟩
  have hprod := actualMultiplicity_regular_sequence rs degrees hhom hreg hlen hI
  rw [hprod] at hbound
  have hsmall : (m : ℚ) ≤ (∏ i ∈ Finset.range rs.length, degreeAt degrees i : ℕ) := by
    have hmpos : (0 : ℚ) ≤ m := Nat.cast_nonneg m
    nlinarith
  exact_mod_cast hsmall
end PiExponentJets.W22
end OAI
end

-- === MOD 239: OAI.NumberTheory.PiExponent.LocalAlgebra.PrimeHypersurfaceDimension ===
section
namespace OAI
namespace PiExponentJets.W24
open scoped nonZeroDivisors
section QuotientDimension
variable {R : Type*} [CommRing R]
theorem proper_prime_cut_dimension_succ_le
    (P Q : Ideal R) [P.IsPrime] (f : R)
    (hfP : f ∉ P) (hPQ : P ≤ Q) (hfQ : f ∈ Q) :
    ringKrullDim (R ⧸ Q) + 1 ≤ ringKrullDim (R ⧸ P) := by
  let g : (R ⧸ P) →+* (R ⧸ Q) := Ideal.Quotient.factor hPQ
  have hf0 : Ideal.Quotient.mk P f ≠ 0 := by
    exact fun h => hfP (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hreg : Ideal.Quotient.mk P f ∈ (R ⧸ P)⁰ :=
    mem_nonZeroDivisors_iff_ne_zero.mpr hf0
  apply ringKrullDim_succ_le_of_surjective g (Ideal.Quotient.factor_surjective hPQ) hreg
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hfQ
theorem proper_prime_cut_dimension_le
    (P Q : Ideal R) [P.IsPrime] (f : R)
    (hfP : f ∉ P) (hPQ : P ≤ Q) (hfQ : f ∈ Q)
    (s : ℕ) (hdim : ringKrullDim (R ⧸ P) = (s : WithBot ℕ∞) + 2) :
    ringKrullDim (R ⧸ Q) ≤ (s : WithBot ℕ∞) + 1 := by
  apply ENat.WithBot.add_le_add_one_right_iff.mp
  have h := proper_prime_cut_dimension_succ_le P Q f hfP hPQ hfQ
  simpa only [hdim, add_assoc, one_add_one_eq_two] using h
end QuotientDimension
variable {R : Type*} [CommRing R] [IsNoetherianRing R]
theorem proper_prime_cut_relative_height_eq_one
    (P Q : Ideal R) [P.IsPrime] (f : R) (hfP : f ∉ P)
    (hQ : Q ∈ (P ⊔ Ideal.span {f}).minimalPrimes) :
    (Q.map (Ideal.Quotient.mk P)).height = 1 := by
  have : Q.IsPrime := hQ.1.1
  have hPQ : P ≤ Q := le_sup_left.trans hQ.1.2
  have hfQ : f ∈ Q :=
    (Ideal.span_singleton_le_iff_mem Q).mp (le_sup_right.trans hQ.1.2)
  have : (Q.map (Ideal.Quotient.mk P)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
      rwa [Ideal.mk_ker])
  have hne : Q.map (Ideal.Quotient.mk P) ≠ ⊥ := by
    intro h
    have hQP : Q ≤ P := by
      simpa only [Ideal.mk_ker] using
        (Ideal.map_eq_bot_iff_le_ker (Ideal.Quotient.mk P)).mp h
    exact hfP (hQP hfQ)
  have hlo : 1 ≤ (Q.map (Ideal.Quotient.mk P)).height := by
    have hlt : (⊥ : Ideal (R ⧸ P)) < Q.map (Ideal.Quotient.mk P) :=
      bot_lt_iff_ne_bot.mpr hne
    have h := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    simpa only [Ideal.height_bot, zero_add] using h
  exact le_antisymm (Ideal.map_height_le_one_of_mem_minimalPrimes hQ) hlo
theorem proper_prime_cut_relative_local_dimension
    (P Q : Ideal R) [P.IsPrime] (f : R) (hfP : f ∉ P)
    (hQ : Q ∈ (P ⊔ Ideal.span {f}).minimalPrimes) :
    letI : Q.IsPrime := hQ.1.1
    letI : (Q.map (Ideal.Quotient.mk P)).IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
        (by rw [Ideal.mk_ker]; exact le_sup_left.trans hQ.1.2)
    ringKrullDim (Localization.AtPrime (Q.map (Ideal.Quotient.mk P))) = 1 := by
  let : Q.IsPrime := hQ.1.1
  let : (Q.map (Ideal.Quotient.mk P)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker]; exact le_sup_left.trans hQ.1.2)
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height
      (Q.map (Ideal.Quotient.mk P))
      (Localization.AtPrime (Q.map (Ideal.Quotient.mk P))),
    proper_prime_cut_relative_height_eq_one P Q f hfP hQ]
  rfl
omit [IsNoetherianRing R] in
theorem minimal_proper_prime_cut_dimension_le
    (P Q : Ideal R) [P.IsPrime] (f : R) (hfP : f ∉ P)
    (hQ : Q ∈ (P ⊔ Ideal.span {f}).minimalPrimes)
    (s : ℕ) (hdim : ringKrullDim (R ⧸ P) = (s : WithBot ℕ∞) + 2) :
    ringKrullDim (R ⧸ Q) ≤ (s : WithBot ℕ∞) + 1 :=
  proper_prime_cut_dimension_le P Q f hfP (le_sup_left.trans hQ.1.2)
    ((Ideal.span_singleton_le_iff_mem Q).mp (le_sup_right.trans hQ.1.2)) s hdim
end PiExponentJets.W24
end OAI
end

-- === MOD 240: OAI.NumberTheory.PiExponent.LocalAlgebra.QuotientLocalizedLength ===
section
namespace OAI
noncomputable section
namespace PiExponentSiegel.W23
theorem intrinsic_length_eq_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) : Module.length R R = Module.length S S := by
  let : RingHomSurjective e.toRingHom := ⟨e.surjective⟩
  let f : R →ₛₗ[e.toRingHom] S :=
    { toFun := e
      map_add' := e.map_add'
      map_smul' := by
        intro r x
        exact e.map_mul' r x }
  exact PiExponentJets.W22.length_eq_of_semilinear_bijective
    e.toRingHom f e.bijective
theorem quotient_module_length_eq_intrinsic {R : Type*} [CommRing R] (I : Ideal R) :
    Module.length R (R ⧸ I) = Module.length (R ⧸ I) (R ⧸ I) := by
  have hq : Function.Surjective (algebraMap R (R ⧸ I)) := Ideal.Quotient.mk_surjective
  exact Module.length_eq_of_surjective (M := R ⧸ I) hq
variable {A : Type*} [CommRing A] (I P : Ideal A) [P.IsPrime] (hI : I ≤ P)
theorem parameterLocalizationMap_surjective :
    Function.Surjective (parameterLocalizationMap I P hI) := by
  intro y
  obtain ⟨x, hx⟩ := (localizationQuotientParametersEquiv I P hI).surjective y
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨z, hx⟩
theorem quotient_localized_length_eq :
    Module.length (Localization.AtPrime P)
      (Localization.AtPrime P ⧸ parameterLocalizedIdeal I P) =
    Module.length (Localization.AtPrime (quotientParameterPrime I P hI))
      (Localization.AtPrime (quotientParameterPrime I P hI)) := by
  calc
    Module.length (Localization.AtPrime P)
        (Localization.AtPrime P ⧸ parameterLocalizedIdeal I P) =
      Module.length (Localization.AtPrime P ⧸ parameterLocalizedIdeal I P)
        (Localization.AtPrime P ⧸ parameterLocalizedIdeal I P) :=
      quotient_module_length_eq_intrinsic (parameterLocalizedIdeal I P)
    _ = Module.length (Localization.AtPrime (quotientParameterPrime I P hI))
        (Localization.AtPrime (quotientParameterPrime I P hI)) :=
      intrinsic_length_eq_of_ringEquiv (localizationQuotientParametersEquiv I P hI)
theorem quotient_localized_length_eq_explicit :
    Module.length (Localization.AtPrime P)
      (Localization.AtPrime P ⧸ I.map (algebraMap A (Localization.AtPrime P))) =
    Module.length (Localization.AtPrime (quotientParameterPrime I P hI))
      (Localization.AtPrime (quotientParameterPrime I P hI)) :=
  quotient_localized_length_eq I P hI
end PiExponentSiegel.W23
end
end OAI
end

-- === MOD 241: OAI.NumberTheory.PiExponent.LocalAlgebra.AffineClosedPointLocalization ===
section
namespace OAI
noncomputable section
namespace PiExponentSiegel.W23
open PiExponentSiegelAux.W09
open PiExponentJets.PolynomialLocalResidueResolution
variable (K α β : Type*) [Field K]
public def affineCoefficientAlgHom :
    SplitPolynomial K α β →ₐ[K] FractionCoefficientPolynomial K α β :=
  (polynomialCoefficientLocalizationEquiv K α β).toAlgHom.comp
    (IsScalarTower.toAlgHom K (SplitPolynomial K α β)
      (PolynomialCoefficientLocalization K α β))
public abbrev affineCoefficientMap :
    SplitPolynomial K α β →+* FractionCoefficientPolynomial K α β :=
  (affineCoefficientAlgHom K α β).toRingHom
noncomputable local instance affineCoefficientAlgebra :
    Algebra (SplitPolynomial K α β) (FractionCoefficientPolynomial K α β) :=
  (affineCoefficientMap K α β).toAlgebra
public instance affineCoefficient_isLocalization :
    IsLocalization (coefficientDenominators K α β) (FractionCoefficientPolynomial K α β) := by
  exact (IsLocalization.isLocalization_iff_of_ringEquiv
    (coefficientDenominators K α β)
    (polynomialCoefficientLocalizationEquiv K α β).toRingEquiv).mp inferInstance
public def affineMappedIdeal (P : Ideal (SplitPolynomial K α β)) :
    Ideal (FractionCoefficientPolynomial K α β) :=
  P.map (affineCoefficientMap K α β)
variable (Q : Ideal (SplitPolynomial K α β)) [Q.IsPrime]
variable (hB : IsTranscendenceBasis K (splitResidueBeta K α β Q))
theorem affineCoefficientMap_comap_closedPoint :
    (closedPolynomialIdeal K α β Q hB).comap (affineCoefficientMap K α β) = Q := by
  change ((coefficientClosedPoint K α β Q hB).map
      (polynomialCoefficientLocalizationEquiv K α β).toRingHom).comap
      ((polynomialCoefficientLocalizationEquiv K α β).toRingHom.comp
        (algebraMap (SplitPolynomial K α β) (PolynomialCoefficientLocalization K α β))) = Q
  rw [← Ideal.comap_comap, ← atPrimeImage_comap]
  exact coefficientClosedPoint_comap K α β Q hB
include hB in
theorem affineDenominators_disjoint (P : Ideal (SplitPolynomial K α β)) (hPQ : P ≤ Q) :
    Disjoint (coefficientDenominators K α β : Set (SplitPolynomial K α β)) (P : Set _) := by
  have hd : Disjoint (coefficientDenominators K α β : Set (SplitPolynomial K α β))
      (Q : Set _) := by
    rw [← affineCoefficientMap_comap_closedPoint K α β Q hB]
    exact (IsLocalization.disjoint_under_iff (coefficientDenominators K α β)
      (FractionCoefficientPolynomial K α β) (closedPolynomialIdeal K α β Q hB)).mpr
      (Ideal.IsMaximal.ne_top inferInstance)
  exact Set.disjoint_left.mpr fun x hx hxP => Set.disjoint_left.mp hd hx (hPQ hxP)
include hB in
theorem affineMappedIdeal_isPrime (P : Ideal (SplitPolynomial K α β)) [P.IsPrime]
    (hPQ : P ≤ Q) : (affineMappedIdeal K α β P).IsPrime := by
  exact IsLocalization.isPrime_of_isPrime_disjoint (coefficientDenominators K α β)
    (FractionCoefficientPolynomial K α β) P inferInstance
    (affineDenominators_disjoint K α β Q hB P hPQ)
theorem affineMappedIdeal_le_closedPoint (P : Ideal (SplitPolynomial K α β)) (hPQ : P ≤ Q) :
    affineMappedIdeal K α β P ≤ closedPolynomialIdeal K α β Q hB := by
  apply Ideal.map_le_iff_le_comap.mpr
  rw [affineCoefficientMap_comap_closedPoint]
  exact hPQ
include hB in
theorem affineMappedIdeal_comap (P : Ideal (SplitPolynomial K α β)) [P.IsPrime]
    (hPQ : P ≤ Q) :
    (affineMappedIdeal K α β P).comap (affineCoefficientMap K α β) = P :=
  IsLocalization.under_map_of_isPrime_disjoint (coefficientDenominators K α β)
    (FractionCoefficientPolynomial K α β) inferInstance
    (affineDenominators_disjoint K α β Q hB P hPQ)
theorem originalLocalCoefficientLocalEquiv_algebraMap (a : SplitPolynomial K α β) :
    originalLocalCoefficientLocalEquiv K α β Q hB
      (algebraMap (SplitPolynomial K α β) (Localization.AtPrime Q) a) =
      algebraMap (SplitPolynomial K α β) (CoefficientClosedLocal K α β Q hB) a := by
  let := closedLocal_isLocalizationAtOriginal K α β Q hB
  exact (IsLocalization.algEquiv Q.primeCompl (Localization.AtPrime Q)
    (CoefficientClosedLocal K α β Q hB)).commutes a
theorem closedPointLocalEquiv_algebraMap (a : SplitPolynomial K α β) :
    polynomialPrimeClosedPointEquiv K α β Q hB
      (algebraMap (SplitPolynomial K α β) (Localization.AtPrime Q) a) =
      algebraMap (FractionCoefficientPolynomial K α β)
        (Localization.AtPrime (closedPolynomialIdeal K α β Q hB))
        (affineCoefficientMap K α β a) := by
  change atPrimeEquivOfRingEquiv
    (polynomialCoefficientLocalizationEquiv K α β).toRingEquiv
    (coefficientClosedPoint K α β Q hB)
    (originalLocalCoefficientLocalEquiv K α β Q hB
      (algebraMap (SplitPolynomial K α β) (Localization.AtPrime Q) a)) = _
  exact (congrArg (atPrimeEquivOfRingEquiv
    (polynomialCoefficientLocalizationEquiv K α β).toRingEquiv
    (coefficientClosedPoint K α β Q hB))
    (originalLocalCoefficientLocalEquiv_algebraMap K α β Q hB a)).trans
    (atPrimeEquivOfRingEquiv_algebraMap
      (polynomialCoefficientLocalizationEquiv K α β).toRingEquiv
      (coefficientClosedPoint K α β Q hB)
      (algebraMap (SplitPolynomial K α β) (PolynomialCoefficientLocalization K α β) a))
theorem closedPointLocalEquiv_map_ideal (P : Ideal (SplitPolynomial K α β)) :
    (parameterLocalizedIdeal P Q).map
      (polynomialPrimeClosedPointEquiv K α β Q hB).toRingHom =
    parameterLocalizedIdeal (affineMappedIdeal K α β P)
      (closedPolynomialIdeal K α β Q hB) := by
  unfold parameterLocalizedIdeal affineMappedIdeal
  rw [Ideal.map_map, Ideal.map_map]
  congr 1
  apply RingHom.ext
  intro a
  exact closedPointLocalEquiv_algebraMap K α β Q hB a
public def affineLocalQuotientEquiv (P : Ideal (SplitPolynomial K α β)) :
    (Localization.AtPrime Q ⧸ parameterLocalizedIdeal P Q) ≃+*
      (Localization.AtPrime (closedPolynomialIdeal K α β Q hB) ⧸
        parameterLocalizedIdeal (affineMappedIdeal K α β P)
          (closedPolynomialIdeal K α β Q hB)) :=
  Ideal.quotientEquiv _ _ (polynomialPrimeClosedPointEquiv K α β Q hB)
    (closedPointLocalEquiv_map_ideal K α β Q hB P).symm
public def affineClosedQuotientLocalEquiv (P : Ideal (SplitPolynomial K α β)) (hPQ : P ≤ Q) :
    Localization.AtPrime (quotientParameterPrime P Q hPQ) ≃+*
      Localization.AtPrime
        (R := FractionCoefficientPolynomial K α β ⧸ affineMappedIdeal K α β P)
        (quotientParameterPrime (affineMappedIdeal K α β P)
        (closedPolynomialIdeal K α β Q hB)
        (affineMappedIdeal_le_closedPoint K α β Q hB P hPQ)) :=
  ((localizationQuotientParametersEquiv P Q hPQ).symm.trans
    (affineLocalQuotientEquiv K α β Q hB P)).trans
    (localizationQuotientParametersEquiv (affineMappedIdeal K α β P)
      (closedPolynomialIdeal K α β Q hB)
      (affineMappedIdeal_le_closedPoint K α β Q hB P hPQ))
public def affineQuotientMap (P : Ideal (SplitPolynomial K α β)) :
    (SplitPolynomial K α β ⧸ P) →+*
      (FractionCoefficientPolynomial K α β ⧸ affineMappedIdeal K α β P) :=
  Ideal.quotientMap _ (affineCoefficientMap K α β) Ideal.le_comap_map
noncomputable local instance affineQuotientAlgebra (P : Ideal (SplitPolynomial K α β)) :
    Algebra (SplitPolynomial K α β ⧸ P)
      (FractionCoefficientPolynomial K α β ⧸ affineMappedIdeal K α β P) :=
  RingHom.toAlgebra'
    (R := SplitPolynomial K α β ⧸ P)
    (S := FractionCoefficientPolynomial K α β ⧸ affineMappedIdeal K α β P)
    (affineQuotientMap K α β P) (fun x y =>
      (Ideal.Quotient.commSemiring (affineMappedIdeal K α β P)).mul_comm
        (affineQuotientMap K α β P x) y)
@[simp] theorem affineQuotientMap_mk (P : Ideal (SplitPolynomial K α β))
    (a : SplitPolynomial K α β) :
    affineQuotientMap K α β P (Ideal.Quotient.mk P a) =
      Ideal.Quotient.mk _ (affineCoefficientMap K α β a) := rfl
public instance affineQuotient_scalarTower (P : Ideal (SplitPolynomial K α β)) :
    IsScalarTower K (SplitPolynomial K α β ⧸ P)
      (FractionCoefficientPolynomial K α β ⧸ affineMappedIdeal K α β P) := by
  apply IsScalarTower.of_algebraMap_eq
    (R := K) (S := SplitPolynomial K α β ⧸ P)
    (A := FractionCoefficientPolynomial K α β ⧸ affineMappedIdeal K α β P)
  intro k
  change Ideal.Quotient.mk _ (algebraMap K (FractionCoefficientPolynomial K α β) k) =
    affineQuotientMap K α β P (Ideal.Quotient.mk P (algebraMap K (SplitPolynomial K α β) k))
  rw [affineQuotientMap_mk]
  exact congrArg (Ideal.Quotient.mk (affineMappedIdeal K α β P))
    ((affineCoefficientAlgHom K α β).commutes k).symm
include hB in
theorem affineQuotientMap_injective (P : Ideal (SplitPolynomial K α β)) [P.IsPrime]
    (hPQ : P ≤ Q) : Function.Injective (affineQuotientMap K α β P) :=
  Ideal.quotientMap_injective' (affineMappedIdeal_comap K α β Q hB P hPQ).le
include hB in
theorem affineQuotient_faithfulSMul (P : Ideal (SplitPolynomial K α β)) [P.IsPrime]
    (hPQ : P ≤ Q) :
    FaithfulSMul (SplitPolynomial K α β ⧸ P)
      (FractionCoefficientPolynomial K α β ⧸ affineMappedIdeal K α β P) :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (affineQuotientMap_injective K α β Q hB P hPQ)
include hB in
theorem affineQuotient_isDomain (P : Ideal (SplitPolynomial K α β)) [P.IsPrime]
    (hPQ : P ≤ Q) :
    IsDomain (FractionCoefficientPolynomial K α β ⧸ affineMappedIdeal K α β P) := by
  let := affineMappedIdeal_isPrime K α β Q hB P hPQ
  infer_instance
theorem affineQuotient_finiteType [Finite α] (P : Ideal (SplitPolynomial K α β)) :
    Algebra.FiniteType (SplitCoefficientField K β)
      (FractionCoefficientPolynomial K α β ⧸ affineMappedIdeal K α β P) :=
  Algebra.FiniteType.of_surjective
    (Ideal.Quotient.mkₐ (SplitCoefficientField K β) (affineMappedIdeal K α β P))
    Ideal.Quotient.mk_surjective
include hB in
theorem affineQuotient_isLocalization (P : Ideal (SplitPolynomial K α β)) [P.IsPrime]
    (hPQ : P ≤ Q) :
    IsLocalization ((coefficientDenominators K α β).map (Ideal.Quotient.mk P))
      (FractionCoefficientPolynomial K α β ⧸ affineMappedIdeal K α β P) := by
  apply (isLocalization_iff
    ((coefficientDenominators K α β).map (Ideal.Quotient.mk P))
    (FractionCoefficientPolynomial K α β ⧸ affineMappedIdeal K α β P)).mpr
  refine ⟨?_, ?_, ?_⟩
  · intro s
    obtain ⟨a, ha, he⟩ := s.property
    change IsUnit (affineQuotientMap K α β P (s : SplitPolynomial K α β ⧸ P))
    rw [← he, affineQuotientMap_mk]
    exact (IsLocalization.map_units (FractionCoefficientPolynomial K α β)
      (⟨a, ha⟩ : coefficientDenominators K α β)).map
        (Ideal.Quotient.mk (affineMappedIdeal K α β P))
  · intro z
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (coefficientDenominators K α β) t
    refine ⟨⟨Ideal.Quotient.mk P a,
      ⟨Ideal.Quotient.mk P (s : SplitPolynomial K α β),
        Submonoid.mem_map_of_mem (Ideal.Quotient.mk P) s.property⟩⟩, ?_⟩
    change Ideal.Quotient.mk _ t *
      affineQuotientMap K α β P (Ideal.Quotient.mk P (s : SplitPolynomial K α β)) =
      affineQuotientMap K α β P (Ideal.Quotient.mk P a)
    rw [affineQuotientMap_mk, affineQuotientMap_mk, ← map_mul]
    exact congrArg (Ideal.Quotient.mk (affineMappedIdeal K α β P)) hs
  · intro x y hxy
    refine ⟨1, ?_⟩
    simpa only [Submonoid.coe_one, one_mul] using
      (affineQuotientMap_injective K α β Q hB P hPQ hxy)
theorem affineClosedQuotientLocalEquiv_mk_algebraMap
    (P : Ideal (SplitPolynomial K α β)) (hPQ : P ≤ Q) (a : SplitPolynomial K α β) :
    affineClosedQuotientLocalEquiv K α β Q hB P hPQ
      (algebraMap (SplitPolynomial K α β ⧸ P)
        (Localization.AtPrime (quotientParameterPrime P Q hPQ)) (Ideal.Quotient.mk P a)) =
      algebraMap
        (self := (inferInstance : Algebra
          (FractionCoefficientPolynomial K α β ⧸ affineMappedIdeal K α β P)
          (Localization.AtPrime (R := FractionCoefficientPolynomial K α β ⧸ affineMappedIdeal K α β P)
            (quotientParameterPrime (affineMappedIdeal K α β P)
              (closedPolynomialIdeal K α β Q hB)
              (affineMappedIdeal_le_closedPoint K α β Q hB P hPQ)))))
        (FractionCoefficientPolynomial K α β ⧸ affineMappedIdeal K α β P)
        (Localization.AtPrime
        (R := FractionCoefficientPolynomial K α β ⧸ affineMappedIdeal K α β P)
        (hp := quotientParameterPrime_isPrime (affineMappedIdeal K α β P)
          (closedPolynomialIdeal K α β Q hB)
          (affineMappedIdeal_le_closedPoint K α β Q hB P hPQ))
        (quotientParameterPrime (affineMappedIdeal K α β P)
          (closedPolynomialIdeal K α β Q hB)
          (affineMappedIdeal_le_closedPoint K α β Q hB P hPQ)))
        (affineQuotientMap K α β P (Ideal.Quotient.mk P a)) := by
  have hleft : (localizationQuotientParametersEquiv P Q hPQ).symm
      (algebraMap (SplitPolynomial K α β ⧸ P)
        (Localization.AtPrime (quotientParameterPrime P Q hPQ)) (Ideal.Quotient.mk P a)) =
      Ideal.Quotient.mk (parameterLocalizedIdeal P Q)
        (algebraMap (SplitPolynomial K α β) (Localization.AtPrime Q) a) := by
    apply (localizationQuotientParametersEquiv P Q hPQ).injective
    rw [RingEquiv.apply_symm_apply]
    exact (localizationQuotientParametersEquiv_mk_algebraMap P Q hPQ a).symm
  simp only [affineClosedQuotientLocalEquiv, RingEquiv.trans_apply]
  rw [hleft]
  change localizationQuotientParametersEquiv (affineMappedIdeal K α β P)
      (closedPolynomialIdeal K α β Q hB)
      (affineMappedIdeal_le_closedPoint K α β Q hB P hPQ)
      (Ideal.Quotient.mk _ (polynomialPrimeClosedPointEquiv K α β Q hB
        (algebraMap (SplitPolynomial K α β) (Localization.AtPrime Q) a))) = _
  rw [closedPointLocalEquiv_algebraMap,
    localizationQuotientParametersEquiv_mk_algebraMap, affineQuotientMap_mk]
end PiExponentSiegel.W23
end
end OAI
end

-- === MOD 242: OAI.NumberTheory.PiExponent.LocalAlgebra.AffineTranscendenceDimension ===
section
namespace OAI
namespace PiExponentJets.W24
section Normalization
variable (k B : Type*) [Field k] [CommRing B] [IsDomain B] [Algebra k B]
theorem normalization_trdeg_toNat (s : ℕ)
    (g : MvPolynomial (Fin s) k →ₐ[k] B)
    (hg : Function.Injective g) (hi : g.IsIntegral) :
    (Algebra.trdeg k B).toNat = s := by
  let : Algebra (MvPolynomial (Fin s) k) B := g.toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin s) k) B :=
    IsScalarTower.of_algebraMap_eq fun x => (g.commutes x).symm
  have : FaithfulSMul (MvPolynomial (Fin s) k) B :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hg
  have : Algebra.IsIntegral (MvPolynomial (Fin s) k) B := ⟨hi⟩
  have : Algebra.IsAlgebraic (MvPolynomial (Fin s) k) B :=
    ⟨fun x => (Algebra.IsIntegral.isIntegral x).isAlgebraic⟩
  have ht := congrArg Cardinal.toNat
    (lift_trdeg_add_eq k (MvPolynomial (Fin s) k) B)
  simpa [trdeg_eq_zero] using ht.symm
theorem finiteType_domain_krullDim_eq_trdeg [Algebra.FiniteType k B] :
    ringKrullDim B = ((Algebra.trdeg k B).toNat : WithBot ℕ∞) := by
  obtain ⟨s, g, hg, hfin, hdim⟩ := exists_finite_normalization_with_dimension k B
  rw [hdim, normalization_trdeg_toNat k B s g hg hfin.to_isIntegral]
end Normalization
section AlgebraicTower
variable (k B C : Type*) [Field k] [CommRing B] [IsDomain B]
  [CommRing C] [IsDomain C] [Algebra k B] [Algebra k C] [Algebra B C]
  [IsScalarTower k B C] [FaithfulSMul B C]
theorem trdeg_toNat_eq_of_algebraic_tower [Algebra.IsAlgebraic B C] :
    (Algebra.trdeg k B).toNat = (Algebra.trdeg k C).toNat := by
  have ht := congrArg Cardinal.toNat (lift_trdeg_add_eq k B C)
  simpa only [trdeg_eq_zero, Cardinal.lift_zero, add_zero, Cardinal.toNat_lift] using ht
theorem localization_trdeg_toNat_eq (M : Submonoid B) [IsLocalization M C] :
    (Algebra.trdeg k B).toNat = (Algebra.trdeg k C).toNat := by
  have : Algebra.IsAlgebraic B C := IsLocalization.isAlgebraic C M
  exact trdeg_toNat_eq_of_algebraic_tower k B C
end AlgebraicTower
variable (k F B C : Type*) [Field k] [Field F] [CommRing B] [IsDomain B]
  [CommRing C] [IsDomain C] [Algebra k F] [Algebra k B] [Algebra k C]
  [Algebra B C] [Algebra F C] [IsScalarTower k B C] [IsScalarTower k F C]
  [FaithfulSMul B C] [Algebra.FiniteType k B] [Algebra.FiniteType F C]
theorem coefficient_localization_dimension
    (M : Submonoid B) [IsLocalization M C]
    (hF : Algebra.trdeg k F < Cardinal.aleph0) :
    ringKrullDim C + ((Algebra.trdeg k F).toNat : WithBot ℕ∞) = ringKrullDim B := by
  have hFC : Algebra.trdeg F C < Cardinal.aleph0 := trdeg_lt_aleph0_of_finiteType (R := F) (S := C)
  have ht := congrArg Cardinal.toNat (lift_trdeg_add_eq k F C)
  rw [Cardinal.toNat_lift_add_lift hF hFC, Cardinal.toNat_lift] at ht
  have hl := localization_trdeg_toNat_eq k B C M
  rw [finiteType_domain_krullDim_eq_trdeg F C,
    finiteType_domain_krullDim_eq_trdeg k B, hl, ← ht, Nat.cast_add]
  exact add_comm _ _
end PiExponentJets.W24
end OAI
end

-- === MOD 243: OAI.NumberTheory.PiExponent.LocalAlgebra.AffineResidueTranscendence ===
section
namespace OAI
noncomputable section
namespace PiExponentJets.W24
open scoped nonZeroDivisors
theorem trdeg_lt_aleph0_of_algebraic_tower
    (k B C : Type*) [Field k] [CommRing B] [IsDomain B]
    [CommRing C] [IsDomain C] [Algebra k B] [Algebra k C] [Algebra B C]
    [IsScalarTower k B C] [FaithfulSMul B C] [Algebra.IsAlgebraic B C]
    (hB : Algebra.trdeg k B < Cardinal.aleph0) :
    Algebra.trdeg k C < Cardinal.aleph0 := by
  have ht := lift_trdeg_add_eq k B C
  simp only [trdeg_eq_zero, Cardinal.lift_zero, add_zero] at ht
  have hlt := Cardinal.lift_lt_aleph0.mpr hB
  rw [ht] at hlt
  exact Cardinal.lift_lt_aleph0.mp hlt
theorem affine_prime_quotient_dimension_eq_residue_trdeg
    (k A : Type*) [Field k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] (Q : Ideal A) [Q.IsPrime] :
    ringKrullDim (A ⧸ Q) = ((Algebra.trdeg k Q.ResidueField).toNat : WithBot ℕ∞) := by
  have : FaithfulSMul (A ⧸ Q) Q.ResidueField :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr
      Q.injective_algebraMap_quotient_residueField
  rw [finiteType_domain_krullDim_eq_trdeg k (A ⧸ Q),
    localization_trdeg_toNat_eq k (A ⧸ Q) Q.ResidueField (nonZeroDivisors (A ⧸ Q))]
theorem affine_prime_quotient_dimension_eq_basis_card
    (k A β : Type*) [Field k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] (Q : Ideal A) [Q.IsPrime]
    (b : β → Q.ResidueField) (hb : IsTranscendenceBasis k b) :
    ringKrullDim (A ⧸ Q) = (Nat.card β : WithBot ℕ∞) := by
  have ht := congrArg Cardinal.toNat hb.lift_cardinalMk_eq_trdeg
  simp only [Cardinal.toNat_lift] at ht
  rw [affine_prime_quotient_dimension_eq_residue_trdeg k A Q, ← ht]
  rfl
theorem rational_coefficient_trdeg_toNat (k β : Type*) [Field k] :
    (Algebra.trdeg k (FractionRing (MvPolynomial β k))).toNat = Nat.card β := by
  rw [← localization_trdeg_toNat_eq k (MvPolynomial β k)
    (FractionRing (MvPolynomial β k)) (nonZeroDivisors (MvPolynomial β k))]
  simp only [MvPolynomial.trdeg_of_isDomain, Cardinal.toNat_lift, Nat.card]
theorem rational_coefficient_trdeg_lt_aleph0
    (k β : Type*) [Field k] [Finite β] :
    Algebra.trdeg k (FractionRing (MvPolynomial β k)) < Cardinal.aleph0 := by
  have : Algebra.IsAlgebraic (MvPolynomial β k) (FractionRing (MvPolynomial β k)) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors (MvPolynomial β k))
  apply trdeg_lt_aleph0_of_algebraic_tower k (MvPolynomial β k)
    (FractionRing (MvPolynomial β k))
  simp only [MvPolynomial.trdeg_of_isDomain, Cardinal.lift_lt_aleph0,
    Cardinal.mk_lt_aleph0]
theorem coefficient_trdeg_eq_prime_quotient_dimension
    (k A β : Type*) [Field k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] (Q : Ideal A) [Q.IsPrime]
    (b : β → Q.ResidueField) (hb : IsTranscendenceBasis k b) :
    ((Algebra.trdeg k (FractionRing (MvPolynomial β k))).toNat : WithBot ℕ∞) =
      ringKrullDim (A ⧸ Q) := by
  rw [rational_coefficient_trdeg_toNat k β,
    affine_prime_quotient_dimension_eq_basis_card k A β Q b hb]
end PiExponentJets.W24
end
end OAI
end

-- === MOD 244: OAI.NumberTheory.PiExponent.Polynomials.PolynomialMaximalHeight ===
section
namespace OAI
noncomputable section
namespace PiExponentSiegelAux.W09
variable (K : Type*) [Field K]
theorem polynomialMaximal_height (n : ℕ)
    (m : Ideal (MvPolynomial (Fin n) K)) [m.IsMaximal] :
    m.height = (n : ℕ∞) := by
  induction n with
  | zero =>
      let e := MvPolynomial.isEmptyAlgEquiv K (Fin 0)
      let p : Ideal K := m.comap e.symm.toRingHom
      let : p.IsMaximal := Ideal.comap_isMaximal_of_equiv e.symm
      have hp : p = ⊥ := p.eq_bot_or_top.resolve_right (Ideal.IsMaximal.ne_top (inferInstance : p.IsMaximal))
      calc
        m.height = p.height := (e.symm.toRingEquiv.height_comap m).symm
        _ = (0 : ℕ∞) := by rw [hp, Ideal.height_bot]
  | succ n ih =>
      let e := MvPolynomial.finSuccEquiv K n
      let P : Ideal (Polynomial (MvPolynomial (Fin n) K)) :=
        m.comap e.symm.toRingHom
      let : P.IsMaximal := Ideal.comap_isMaximal_of_equiv e.symm
      let p : Ideal (MvPolynomial (Fin n) K) := P.comap Polynomial.C
      let : p.IsMaximal := Polynomial.isMaximal_comap_C_of_isJacobsonRing P
      let : P.LiesOver p := ⟨rfl⟩
      calc
        m.height = P.height := (e.symm.toRingEquiv.height_comap m).symm
        _ = p.height + 1 := Polynomial.height_eq_height_add_one p P
        _ = ((n + 1 : ℕ) : ℕ∞) := by rw [ih p]; simp
theorem maximal_height_of_polynomial_equiv {A : Type*} [CommRing A]
    (n : ℕ) (e : A ≃+* MvPolynomial (Fin n) K)
    (m : Ideal A) [m.IsMaximal] : m.height = (n : ℕ∞) := by
  let : (m.map e).IsMaximal := Ideal.map_isMaximal_of_equiv e
  calc
    m.height = (m.map e).height := (e.height_map m).symm
    _ = (n : ℕ∞) := polynomialMaximal_height K n (m.map e)
theorem localized_maximal_comap_height {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (S : Submonoid R) [IsLocalization S A]
    (n : ℕ) (e : A ≃+* MvPolynomial (Fin n) K)
    (m : Ideal A) [m.IsMaximal] :
    (m.comap (algebraMap R A)).height = (n : ℕ∞) := by
  rw [IsLocalization.height_under S m]
  exact maximal_height_of_polynomial_equiv K n e m
theorem prime_height_of_localized_polynomial_maximal {R A : Type*}
    [CommRing R] [CommRing A] [Algebra R A]
    (S : Submonoid R) [IsLocalization S A]
    (n : ℕ) (e : A ≃+* MvPolynomial (Fin n) K)
    (p : Ideal R) [p.IsPrime]
    (hdisj : Disjoint (S : Set R) (p : Set R))
    [(p.map (algebraMap R A)).IsMaximal] : p.height = (n : ℕ∞) := by
  calc
    p.height = (p.map (algebraMap R A)).height :=
      (IsLocalization.height_map_of_disjoint S p hdisj).symm
    _ = (n : ℕ∞) := maximal_height_of_polynomial_equiv K n e _
end PiExponentSiegelAux.W09
end
end OAI
end

-- === MOD 245: OAI.NumberTheory.PiExponent.LocalAlgebra.ClosedPointLocalDimension ===
section
namespace OAI
namespace PiExponentJets.W29
section GoingDownHeight
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
  [Algebra.HasGoingDown A B]
theorem under_height_le_of_goingDown (P : Ideal B) [P.IsPrime] :
    (P.under A).height ≤ P.height := by
  rw [PrimeSpectrum.height_eq_orderHeight (⟨P.under A, inferInstance⟩ : PrimeSpectrum A),
    PrimeSpectrum.height_eq_orderHeight (⟨P, inferInstance⟩ : PrimeSpectrum B)]
  apply Order.height_le
  intro l hl
  let : P.LiesOver l.last.asIdeal := ⟨congrArg PrimeSpectrum.asIdeal hl⟩
  obtain ⟨L, hlen, hlast, _⟩ := Ideal.exists_ltSeries_of_hasGoingDown l P
  have h : (L.length : ℕ∞) ≤ Order.height (⟨P, inferInstance⟩ : PrimeSpectrum B) :=
    Order.length_le_height (le_of_eq hlast)
  simpa only [hlen] using h
end GoingDownHeight
variable (k B : Type*) [Field k] [CommRing B] [IsDomain B]
  [Algebra k B] [Algebra.FiniteType k B]
include k
theorem affineDomain_maximal_height (m : Ideal B) [m.IsMaximal] :
    (m.height : WithBot ℕ∞) = ringKrullDim B := by
  obtain ⟨d, g, hg, hfin, hdim⟩ := W24.exists_finite_normalization_with_dimension k B
  let A := MvPolynomial (Fin d) k
  let : Algebra A B := g.toRingHom.toAlgebra
  have : Algebra.IsIntegral A B := ⟨hfin.to_isIntegral⟩
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr hg
  have : IsIntegrallyClosed A := inferInstance
  have : Algebra.HasGoingDown A B := inferInstance
  let p : Ideal A := m.under A
  have : p.IsMaximal := by
    dsimp [p]
    infer_instance
  have hp : p.height = (d : ℕ∞) :=
    PiExponentSiegelAux.W09.polynomialMaximal_height k d p
  have hlo : (d : ℕ∞) ≤ m.height := by
    rw [← hp]
    exact under_height_le_of_goingDown m
  apply le_antisymm
  · exact Ideal.height_le_ringKrullDim_of_ne_top
      (Ideal.IsMaximal.ne_top (inferInstance : m.IsMaximal))
  · rw [hdim]
    exact WithBot.coe_le_coe.mpr hlo
theorem closedPoint_local_dimension (m : Ideal B) [m.IsMaximal] :
    ringKrullDim (Localization.AtPrime m) = ringKrullDim B := by
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height m (Localization.AtPrime m)]
  exact affineDomain_maximal_height k B m
end PiExponentJets.W29
end OAI
end

-- === MOD 246: OAI.NumberTheory.PiExponent.LocalAlgebra.AffinePrimeDimensionBridge ===
section
namespace OAI
noncomputable section
namespace PiExponentJets.W24
theorem affine_prime_dimension_of_closedPoint_presentation
    (k B β C : Type*) [Field k] [CommRing B] [IsDomain B]
    [Algebra k B] [Algebra.FiniteType k B] [Finite β]
    [CommRing C] [IsDomain C] [Algebra k C] [Algebra B C]
    [Algebra (FractionRing (MvPolynomial β k)) C]
    [IsScalarTower k B C]
    [IsScalarTower k (FractionRing (MvPolynomial β k)) C]
    [FaithfulSMul B C]
    [Algebra.FiniteType (FractionRing (MvPolynomial β k)) C]
    (q : Ideal B) [q.IsPrime]
    (b : β → q.ResidueField) (hb : IsTranscendenceBasis k b)
    (M : Submonoid B) [IsLocalization M C]
    (m : Ideal C) [m.IsMaximal]
    (e : Localization.AtPrime q ≃+* Localization.AtPrime m) :
    (q.height : WithBot ℕ∞) + ringKrullDim (B ⧸ q) = ringKrullDim B := by
  have he : (q.height : WithBot ℕ∞) = ringKrullDim C := by
    rw [← IsLocalization.AtPrime.ringKrullDim_eq_height q (Localization.AtPrime q),
      e.ringKrullDim, W29.closedPoint_local_dimension (FractionRing (MvPolynomial β k)) C m]
  have hd := coefficient_localization_dimension k (FractionRing (MvPolynomial β k)) B C M
    (rational_coefficient_trdeg_lt_aleph0 k β)
  rw [coefficient_trdeg_eq_prime_quotient_dimension k B β q b hb] at hd
  exact he.symm ▸ hd
end PiExponentJets.W24
end
end OAI
end

-- === MOD 247: OAI.NumberTheory.PiExponent.LocalAlgebra.CoordinateBasisSplitting ===
section
namespace OAI
noncomputable section
namespace PiExponentJets.PolynomialLocalResidueResolution
variable {n : ℕ} {T : Type*} (j : T → Fin n) (hj : Function.Injective j)
public abbrev RemainingCoordinate := {i : Fin n // i ∉ Set.range j}
public def coordinateIndexSplitting : RemainingCoordinate j ⊕ T ≃ Fin n := by
  classical
  exact (Equiv.sumCongr (Equiv.refl _) (Equiv.ofInjective j hj)).trans
    ((Equiv.sumComm _ _).trans (Equiv.sumCompl (fun i : Fin n => i ∈ Set.range j)))
@[simp] theorem coordinateIndexSplitting_inr (a : T) :
    coordinateIndexSplitting j hj (Sum.inr a) = j a := rfl
@[simp] theorem coordinateIndexSplitting_symm_selected (a : T) :
    (coordinateIndexSplitting j hj).symm (j a) = Sum.inr a := by
  rw [← coordinateIndexSplitting_inr j hj a, Equiv.symm_apply_apply]
public def coordinateBasisRenaming (K : Type*) [Field K] : MvPolynomial (Fin n) K ≃ₐ[K]
    MvPolynomial (RemainingCoordinate j ⊕ T) K :=
  MvPolynomial.renameEquiv K (coordinateIndexSplitting j hj).symm
variable (K : Type*) [Field K] (Q : Ideal (MvPolynomial (Fin n) K)) [Q.IsPrime]
variable (t : Set Q.ResidueField) (j : t → Fin n) (hj : Function.Injective j)
variable (hcoord : ∀ a, residueCoordinate K n Q (j a) = (a : Q.ResidueField))
variable (ht : IsTranscendenceBasis K ((↑) : t → Q.ResidueField))
public abbrev coordinateSplitPrime := Q.map (coordinateBasisRenaming j hj K).toRingHom
include hcoord ht in
theorem coordinateSplitPrime_basis :
    IsTranscendenceBasis K
      (splitResidueBeta K (RemainingCoordinate j) t (coordinateSplitPrime K Q t j hj)) := by
  have hb := primeResidueAlgEquiv_transcendenceBasis
    (coordinateBasisRenaming j hj K) Q ((↑) : t → Q.ResidueField) ht
  have he : splitResidueBeta K (RemainingCoordinate j) t (coordinateSplitPrime K Q t j hj) =
      fun a : t => primeResidueAlgEquiv (coordinateBasisRenaming j hj K) Q (a : Q.ResidueField) := by
    funext a
    rw [← hcoord a]
    change algebraMap (MvPolynomial (RemainingCoordinate j ⊕ t) K)
      (coordinateSplitPrime K Q t j hj).ResidueField (MvPolynomial.X (Sum.inr a)) =
      primeResidueAlgEquiv (coordinateBasisRenaming j hj K) Q
        (algebraMap (MvPolynomial (Fin n) K) Q.ResidueField (MvPolynomial.X (j a)))
    rw [primeResidueAlgEquiv_algebraMap]
    change algebraMap _ (coordinateSplitPrime K Q t j hj).ResidueField (MvPolynomial.X (Sum.inr a)) =
      algebraMap _ (coordinateSplitPrime K Q t j hj).ResidueField
        (MvPolynomial.rename (coordinateIndexSplitting j hj).symm (MvPolynomial.X (j a)))
    rw [MvPolynomial.rename_X, coordinateIndexSplitting_symm_selected]
  rw [he]
  exact hb
public def coordinateBasisLocalEquiv : Localization.AtPrime Q ≃+*
    Localization.AtPrime (coordinateSplitPrime K Q t j hj) :=
  PiExponentSiegel.W23.atPrimeEquivOfRingEquiv (coordinateBasisRenaming j hj K).toRingEquiv Q
public def coordinateBasisClosedPointEquiv : Localization.AtPrime Q ≃+*
    Localization.AtPrime
      (closedPolynomialIdeal K (RemainingCoordinate j) t (coordinateSplitPrime K Q t j hj)
        (coordinateSplitPrime_basis K Q t j hj hcoord ht)) :=
  (coordinateBasisLocalEquiv K Q t j hj).trans
    (polynomialPrimeClosedPointEquiv K (RemainingCoordinate j) t
      (coordinateSplitPrime K Q t j hj)
      (coordinateSplitPrime_basis K Q t j hj hcoord ht))
end PiExponentJets.PolynomialLocalResidueResolution
end
end OAI
end

-- === MOD 248: OAI.NumberTheory.PiExponent.LocalAlgebra.QuotientPrimeResidueBasis ===
section
namespace OAI
noncomputable section
namespace PiExponentJets.W24
section Surjective
variable {k A B : Type*} [CommRing k] [CommRing A] [CommRing B]
  [Algebra k A] [Algebra k B]
public def surjective_prime_residueAlgEquiv
    (f : A →ₐ[k] B) (hf : Function.Surjective f)
    (P : Ideal A) [P.IsPrime] (Q : Ideal B) [Q.IsPrime]
    (hPQ : P = Q.comap f.toRingHom) : P.ResidueField ≃ₐ[k] Q.ResidueField :=
  AlgEquiv.ofBijective (Ideal.ResidueField.mapₐ P Q f hPQ)
    ((RingHom.surjectiveOnStalks_of_surjective hf).residueFieldMap_bijective P Q hPQ)
@[simp] theorem surjective_prime_residueAlgEquiv_algebraMap
    (f : A →ₐ[k] B) (hf : Function.Surjective f)
    (P : Ideal A) [P.IsPrime] (Q : Ideal B) [Q.IsPrime]
    (hPQ : P = Q.comap f.toRingHom) (a : A) :
    surjective_prime_residueAlgEquiv f hf P Q hPQ (algebraMap A P.ResidueField a) =
      algebraMap B Q.ResidueField (f a) :=
  Ideal.ResidueField.map_algebraMap P Q f.toRingHom hPQ a
theorem surjective_prime_residueAlgEquiv_basis
    (f : A →ₐ[k] B) (hf : Function.Surjective f)
    (P : Ideal A) [P.IsPrime] (Q : Ideal B) [Q.IsPrime]
    (hPQ : P = Q.comap f.toRingHom)
    {ι : Type*} (b : ι → P.ResidueField) (hb : IsTranscendenceBasis k b) :
    IsTranscendenceBasis k (fun i => surjective_prime_residueAlgEquiv f hf P Q hPQ (b i)) :=
  (surjective_prime_residueAlgEquiv f hf P Q hPQ).isTranscendenceBasis hb
end Surjective
variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
theorem quotient_prime_comap (P Q : Ideal A) (hPQ : P ≤ Q) :
    (Q.map (Ideal.Quotient.mk P)).comap (Ideal.Quotient.mk P) = Q := by
  rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
  change Q ⊔ RingHom.ker (Ideal.Quotient.mk P) = Q
  rw [Ideal.mk_ker, sup_eq_left.mpr hPQ]
public def quotientPrimeResidueAlgEquiv
    (P Q : Ideal A) [Q.IsPrime] (hPQ : P ≤ Q) :
    letI : (Q.map (Ideal.Quotient.mk P)).IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
        (by rw [Ideal.mk_ker]; exact hPQ)
    Q.ResidueField ≃ₐ[k] (Q.map (Ideal.Quotient.mk P)).ResidueField := by
  letI : (Q.map (Ideal.Quotient.mk P)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker]; exact hPQ)
  exact surjective_prime_residueAlgEquiv (Ideal.Quotient.mkₐ k P)
    Ideal.Quotient.mk_surjective Q (Q.map (Ideal.Quotient.mk P))
    (quotient_prime_comap P Q hPQ).symm
theorem quotientPrimeResidueAlgEquiv_basis
    (P Q : Ideal A) [Q.IsPrime] (hPQ : P ≤ Q)
    {ι : Type*} (b : ι → Q.ResidueField) (hb : IsTranscendenceBasis k b) :
    letI : (Q.map (Ideal.Quotient.mk P)).IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
        (by rw [Ideal.mk_ker]; exact hPQ)
    IsTranscendenceBasis k (fun i => quotientPrimeResidueAlgEquiv (k := k) P Q hPQ (b i)) := by
  exact (quotientPrimeResidueAlgEquiv (k := k) P Q hPQ).isTranscendenceBasis hb
end PiExponentJets.W24
end
end OAI
end

-- === MOD 249: OAI.NumberTheory.PiExponent.Polynomials.PolynomialPrimeDimension ===
section
namespace OAI
noncomputable section
namespace PiExponentJets.W24
open PiExponentSiegel.W23 PiExponentSiegelAux.W09
open PiExponentJets.PolynomialLocalResidueResolution
section Equivalence
variable {A B : Type*} [CommRing A] [CommRing B]
noncomputable local instance imagePrime_isPrime (e : A ≃+* B) (Q : Ideal A) [Q.IsPrime] :
    (Q.map e.toRingHom).IsPrime := Ideal.map_isPrime_of_equiv e
theorem ringEquiv_localizedIdeal_map (e : A ≃+* B)
    (P Q : Ideal A) [Q.IsPrime] :
    (parameterLocalizedIdeal P Q).map (atPrimeEquivOfRingEquiv e Q).toRingHom =
      parameterLocalizedIdeal (P.map e.toRingHom) (Q.map e.toRingHom) := by
  unfold parameterLocalizedIdeal
  rw [Ideal.map_map, Ideal.map_map]
  congr 1
  apply RingHom.ext
  intro a
  exact atPrimeEquivOfRingEquiv_algebraMap e Q a
public def ringEquiv_localQuotient (e : A ≃+* B) (P Q : Ideal A) [Q.IsPrime] :
    (Localization.AtPrime Q ⧸ parameterLocalizedIdeal P Q) ≃+*
      (Localization.AtPrime (Q.map e.toRingHom) ⧸
        parameterLocalizedIdeal (P.map e.toRingHom) (Q.map e.toRingHom)) :=
  Ideal.quotientEquiv _ _ (atPrimeEquivOfRingEquiv e Q)
    (ringEquiv_localizedIdeal_map e P Q).symm
end Equivalence
section Split
variable (k α β : Type*) [Field k] [Finite α] [Finite β]
variable (P Q : Ideal (SplitPolynomial k α β)) [P.IsPrime] [Q.IsPrime]
theorem split_polynomial_prime_pair_local_dimension
    (hPQ : P ≤ Q)
    (hB : IsTranscendenceBasis k (splitResidueBeta k α β Q)) :
    ringKrullDim (Localization.AtPrime Q ⧸ parameterLocalizedIdeal P Q) +
      ringKrullDim (SplitPolynomial k α β ⧸ Q) =
        ringKrullDim (SplitPolynomial k α β ⧸ P) := by
  let C := FractionCoefficientPolynomial k α β ⧸ affineMappedIdeal k α β P
  let q := quotientParameterPrime P Q hPQ
  let m := quotientParameterPrime (affineMappedIdeal k α β P)
    (closedPolynomialIdeal k α β Q hB)
    (affineMappedIdeal_le_closedPoint k α β Q hB P hPQ)
  let := affineCoefficientAlgebra k α β
  let := affineQuotientAlgebra k α β P
  let := affineQuotient_scalarTower k α β P
  let := affineQuotient_faithfulSMul k α β Q hB P hPQ
  let := affineQuotient_isDomain k α β Q hB P hPQ
  let := affineQuotient_finiteType k α β P
  let := affineQuotient_isLocalization k α β Q hB P hPQ
  let b : β → q.ResidueField :=
    fun i => quotientPrimeResidueAlgEquiv (k := k) P Q hPQ (splitResidueBeta k α β Q i)
  have hb : IsTranscendenceBasis k b :=
    quotientPrimeResidueAlgEquiv_basis P Q hPQ (splitResidueBeta k α β Q) hB
  have hd := affine_prime_dimension_of_closedPoint_presentation k
    (SplitPolynomial k α β ⧸ P) β C q b hb
    ((coefficientDenominators k α β).map (Ideal.Quotient.mk P)) m
    (affineClosedQuotientLocalEquiv k α β Q hB P hPQ)
  have hlocal := (localizationQuotientParametersEquiv P Q hPQ).ringKrullDim
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height
    (quotientParameterPrime P Q hPQ) (Localization.AtPrime (quotientParameterPrime P Q hPQ))] at hlocal
  have hquot := @ringKrullDim_eq_of_ringEquiv
    ((SplitPolynomial k α β ⧸ P) ⧸ Q.map (Ideal.Quotient.mk P))
    (SplitPolynomial k α β ⧸ Q)
    (inferInstance : CommRing ((SplitPolynomial k α β ⧸ P) ⧸
      Q.map (Ideal.Quotient.mk P))).toCommSemiring
    (inferInstance : CommRing (SplitPolynomial k α β ⧸ Q)).toCommSemiring
    (DoubleQuot.quotQuotEquivQuotOfLE hPQ)
  change ringKrullDim ((SplitPolynomial k α β ⧸ P) ⧸ q) =
    ringKrullDim (SplitPolynomial k α β ⧸ Q) at hquot
  rw [← hlocal, hquot] at hd
  exact hd
end Split
section FinVariables
variable (k : Type*) [Field k] (n : ℕ)
variable (P Q : Ideal (MvPolynomial (Fin n) k)) [P.IsPrime] [Q.IsPrime]
theorem fin_polynomial_prime_pair_local_dimension (hPQ : P ≤ Q) :
    ringKrullDim (Localization.AtPrime Q ⧸ parameterLocalizedIdeal P Q) +
      ringKrullDim (MvPolynomial (Fin n) k ⧸ Q) =
        ringKrullDim (MvPolynomial (Fin n) k ⧸ P) := by
  classical
  obtain ⟨t, j, hfin, hj, hcoord, ht⟩ := exists_coordinate_basis_indices k n Q
  let : Finite t := hfin.to_subtype
  let e := coordinateBasisRenaming j hj k
  let P' := P.map e.toRingHom
  let Q' := Q.map e.toRingHom
  have : P'.IsPrime := Ideal.map_isPrime_of_equiv e
  have : Q'.IsPrime := Ideal.map_isPrime_of_equiv e
  have hpq : P' ≤ Q' := Ideal.map_mono hPQ
  have hb : IsTranscendenceBasis k (splitResidueBeta k (RemainingCoordinate j) t Q') :=
    coordinateSplitPrime_basis k Q t j hj hcoord ht
  have hd := split_polynomial_prime_pair_local_dimension k (RemainingCoordinate j) t P' Q' hpq hb
  have hl := (ringEquiv_localQuotient e.toRingEquiv P Q).ringKrullDim
  have hp := (Ideal.quotientEquiv P P' e.toRingEquiv rfl).ringKrullDim
  have hq := (Ideal.quotientEquiv Q Q' e.toRingEquiv rfl).ringKrullDim
  rw [← hl, ← hp, ← hq] at hd
  exact hd
end FinVariables
variable (k σ : Type*) [Field k] [Finite σ]
variable (P Q : Ideal (MvPolynomial σ k)) [P.IsPrime] [Q.IsPrime]
theorem polynomial_prime_pair_local_dimension (hPQ : P ≤ Q) :
    ringKrullDim (Localization.AtPrime Q ⧸ parameterLocalizedIdeal P Q) +
      ringKrullDim (MvPolynomial σ k ⧸ Q) = ringKrullDim (MvPolynomial σ k ⧸ P) := by
  classical
  let := Fintype.ofFinite σ
  let e : MvPolynomial σ k ≃ₐ[k] MvPolynomial (Fin (Fintype.card σ)) k :=
    MvPolynomial.renameEquiv k (Fintype.equivFin σ)
  let P' := P.map e.toRingHom
  let Q' := Q.map e.toRingHom
  have : P'.IsPrime := Ideal.map_isPrime_of_equiv e
  have : Q'.IsPrime := Ideal.map_isPrime_of_equiv e
  have hd := fin_polynomial_prime_pair_local_dimension k (Fintype.card σ) P' Q'
    (Ideal.map_mono hPQ)
  have hl := (ringEquiv_localQuotient e.toRingEquiv P Q).ringKrullDim
  have hp := (Ideal.quotientEquiv P P' e.toRingEquiv rfl).ringKrullDim
  have hq := (Ideal.quotientEquiv Q Q' e.toRingEquiv rfl).ringKrullDim
  rw [← hl, ← hp, ← hq] at hd
  exact hd
theorem polynomial_prime_pair_dimension (hPQ : P ≤ Q) :
    ((Q.map (Ideal.Quotient.mk P)).height : WithBot ℕ∞) +
      ringKrullDim (MvPolynomial σ k ⧸ Q) = ringKrullDim (MvPolynomial σ k ⧸ P) := by
  have hd := polynomial_prime_pair_local_dimension k σ P Q hPQ
  have hl := (localizationQuotientParametersEquiv P Q hPQ).ringKrullDim
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height
    (quotientParameterPrime P Q hPQ) (Localization.AtPrime (quotientParameterPrime P Q hPQ))] at hl
  rw [hl] at hd
  exact hd
end PiExponentJets.W24
end
end OAI
end

-- === MOD 250: OAI.NumberTheory.PiExponent.LocalAlgebra.PrimeHypersurfaceEquidimension ===
section
namespace OAI
namespace PiExponentJets.W24
variable (k σ : Type*) [Field k] [Finite σ]
theorem minimal_prime_hypersurface_dimension
    (P Q : Ideal (MvPolynomial σ k)) [P.IsPrime]
    (f : MvPolynomial σ k) (hfP : f ∉ P)
    (hQ : Q ∈ (P ⊔ Ideal.span {f}).minimalPrimes)
    (s : ℕ)
    (hdim : ringKrullDim (MvPolynomial σ k ⧸ P) = ((s + 2 : ℕ) : WithBot ℕ∞)) :
    ringKrullDim (MvPolynomial σ k ⧸ Q) = ((s + 1 : ℕ) : WithBot ℕ∞) := by
  let : Q.IsPrime := hQ.1.1
  have hd := polynomial_prime_pair_dimension k σ P Q (le_sup_left.trans hQ.1.2)
  rw [proper_prime_cut_relative_height_eq_one P Q f hfP hQ] at hd
  have he : ringKrullDim (MvPolynomial σ k ⧸ Q) + 1 =
      ((s + 1 : ℕ) : WithBot ℕ∞) + 1 := by
    calc
      ringKrullDim (MvPolynomial σ k ⧸ Q) + 1 =
          1 + ringKrullDim (MvPolynomial σ k ⧸ Q) := add_comm _ _
      _ = ringKrullDim (MvPolynomial σ k ⧸ P) := hd
      _ = ((s + 2 : ℕ) : WithBot ℕ∞) := hdim
      _ = ((s + 1 : ℕ) : WithBot ℕ∞) + 1 := by
        rw [show s + 2 = (s + 1) + 1 by omega, Nat.cast_add, Nat.cast_one]
  exact ENat.WithBot.add_one_cancel.mp he
end PiExponentJets.W24
end OAI
end

-- === MOD 251: OAI.NumberTheory.PiExponent.LocalAlgebra.HilbertDifferenceDegree ===
section
namespace OAI
namespace PiExponentJets.W27
open Polynomial
theorem difference_taylor_coefficient (p : Polynomial ℚ) (s : ℕ)
    (hp : p.natDegree = s+1) (a : ℚ) :
    (p - Polynomial.taylor a p).coeff s = -a * (s+1 : ℚ) * p.leadingCoeff := by
  have hd : (Polynomial.hasseDeriv s p).natDegree ≤ 1 := by
    simpa [hp] using Polynomial.natDegree_hasseDeriv_le p s
  have hlin := Polynomial.eq_X_add_C_of_natDegree_le_one hd
  have h0 : (Polynomial.hasseDeriv s p).coeff 0 = p.coeff s := by
    simp [Polynomial.hasseDeriv_coeff]
  have h1 : (Polynomial.hasseDeriv s p).coeff 1 = (s+1 : ℚ) * p.leadingCoeff := by
    rw [Polynomial.hasseDeriv_coeff]
    simp only [Nat.add_comm 1 s, Nat.choose_succ_self_right, Nat.cast_add, Nat.cast_one]
    rw [← hp, Polynomial.coeff_natDegree]
  rw [Polynomial.coeff_sub, Polynomial.taylor_coeff, hlin]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  rw [h0, h1]
  ring
theorem difference_taylor_natDegree_le (p : Polynomial ℚ) (s : ℕ)
    (hp : p.natDegree = s+1) (a : ℚ) :
    (p - Polynomial.taylor a p).natDegree ≤ s := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [Polynomial.coeff_sub]
  by_cases he : n = s+1
  · subst n
    rw [← hp, Polynomial.coeff_natDegree, Polynomial.coeff_taylor_natDegree, sub_self]
  · have hlt : p.natDegree < n := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using hlt), sub_self]
theorem backward_difference_degree_and_leading
    (p : Polynomial ℚ) (s : ℕ) (hp : p.natDegree = s+1)
    (d : ℚ) (hd : d ≠ 0) :
    (p - Polynomial.taylor (-d) p).natDegree = s ∧
      (p - Polynomial.taylor (-d) p).leadingCoeff = d * (s+1 : ℚ) * p.leadingCoeff := by
  have hp0 : p ≠ 0 := by
    intro hz
    simp [hz] at hp
  have hs : (s+1 : ℚ) ≠ 0 := by positivity
  have hc : (p - Polynomial.taylor (-d) p).coeff s =
      d * (s+1 : ℚ) * p.leadingCoeff := by
    simpa using difference_taylor_coefficient p s hp (-d)
  have hcn : (p - Polynomial.taylor (-d) p).coeff s ≠ 0 := by
    rw [hc]
    exact mul_ne_zero (mul_ne_zero hd hs) (Polynomial.leadingCoeff_ne_zero.mpr hp0)
  have hdeg := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (difference_taylor_natDegree_le p s hp (-d)) hcn
  refine ⟨hdeg, ?_⟩
  simpa only [Polynomial.leadingCoeff, hdeg] using hc
theorem backward_difference_multiplicity
    (p : Polynomial ℚ) (s : ℕ) (hp : p.natDegree = s+1)
    (d : ℚ) (hd : d ≠ 0) :
    (p - Polynomial.taylor (-d) p).leadingCoeff *
        ((p - Polynomial.taylor (-d) p).natDegree.factorial : ℚ) =
      d * (p.leadingCoeff * (p.natDegree.factorial : ℚ)) := by
  obtain ⟨hdeg, hl⟩ := backward_difference_degree_and_leading p s hp d hd
  rw [hl, hdeg, hp, Nat.factorial_succ]
  push_cast
  ring
theorem backward_difference_eq_comp (p : Polynomial ℚ) (d : ℚ) :
    p - Polynomial.taylor (-d) p = p - p.comp (Polynomial.X - Polynomial.C d) := by
  simp only [Polynomial.taylor_apply, Polynomial.C_neg, sub_eq_add_neg]
end PiExponentJets.W27
end OAI
end

-- === MOD 252: OAI.NumberTheory.PiExponent.Geometry.ProperHypersurfaceHilbert ===
section
namespace OAI
namespace PiExponentJets.W64
noncomputable local instance {σ R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
variable {k σ : Type*} [Field k] [Finite σ]
omit [Finite σ] in
theorem prime_quotient_right_regular (P : Ideal (MvPolynomial σ k)) [P.IsPrime]
    (f : MvPolynomial σ k) (hfP : f ∉ P) :
    IsRightRegular (Ideal.Quotient.mk P f) := by
  have hf0 : Ideal.Quotient.mk P f ≠ 0 := by
    intro hz
    exact hfP (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  intro x y hxy
  exact mul_right_cancel₀ hf0 hxy
theorem regular_hypersurface_polynomial_eventually
    (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    {d : ℕ} (f : MvPolynomial σ k) (hf : f.IsHomogeneous d)
    (hreg : IsRightRegular (Ideal.Quotient.mk I f))
    (p : Polynomial ℚ) (N : ℕ)
    (hP : ∀ n : ℕ, N < n →
      (Module.finrank k (quotientSection I n) : ℚ) = p.eval (n : ℚ)) :
    ∀ n : ℕ, N+d < n →
      (Module.finrank k (quotientSection (Ideal.span {f} ⊔ I) n) : ℚ) =
        (p-shiftHilbertPolynomial p d).eval (n : ℚ) := by
  intro n hn
  have hdn : d ≤ n := by omega
  have hnP : N < n := by omega
  have hnshift : N < n-d := by omega
  have h := regular_hilbert_step I hI f hf hreg (n-d)
  rw [Nat.sub_add_cancel hdn] at h
  have hc : (Module.finrank k (quotientSection (Ideal.span {f} ⊔ I) n) : ℚ) +
      (Module.finrank k (quotientSection I (n-d)) : ℚ) =
      (Module.finrank k (quotientSection I n) : ℚ) := by
    exact_mod_cast h
  rw [hP n hnP, hP (n-d) hnshift] at hc
  rw [Polynomial.eval_sub, shiftHilbertPolynomial_eval p d n hdn]
  exact eq_sub_of_add_eq hc
theorem prime_hypersurface_actual_hilbert_degree
    (P : Ideal (MvPolynomial σ k)) [P.IsPrime]
    (hP : P.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    {d : ℕ} (f : MvPolynomial σ k) (hf : f.IsHomogeneous d)
    (hfP : f ∉ P) (hd : 0 < d)
    (p : Polynomial ℚ) (N s : ℕ)
    (hp : ∀ n : ℕ, N < n →
      (Module.finrank k (quotientSection P n) : ℚ) = p.eval (n : ℚ))
    (hdegree : p.natDegree = s+1) :
    ∃ q : Polynomial ℚ,
      (∃ M : ℕ, ∀ n : ℕ, M < n →
        (Module.finrank k (quotientSection (Ideal.span {f} ⊔ P) n) : ℚ) = q.eval (n : ℚ)) ∧
      q.natDegree = s ∧
      q.leadingCoeff * (q.natDegree.factorial : ℚ) =
        (d : ℚ) * (p.leadingCoeff * (p.natDegree.factorial : ℚ)) := by
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hd
  refine ⟨p-Polynomial.taylor (-(d : ℚ)) p, ⟨N+d, ?_⟩,
    (PiExponentJets.W27.backward_difference_degree_and_leading p s hdegree (d : ℚ) hdq).1,
    PiExponentJets.W27.backward_difference_multiplicity p s hdegree (d : ℚ) hdq⟩
  intro n hn
  rw [PiExponentJets.W27.backward_difference_eq_comp]
  exact regular_hypersurface_polynomial_eventually P hP f hf
    (prime_quotient_right_regular P f hfP) p N hp n hn
end PiExponentJets.W64
end OAI
end

-- === MOD 253: OAI.NumberTheory.PiExponent.LocalAlgebra.ComponentMultiplicitySum ===
section
namespace OAI
namespace PiExponentJets.W22
open PiExponentJets.W64
open scoped BigOperators Classical
noncomputable local instance {σ R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
theorem distinct_selected_factor_weight_le
    {τ β : Type*} [Fintype τ] (Q : τ → β) (hQinj : Function.Injective Q)
    (P : β) (W : τ → ℚ) (V : ℚ) (hV : 0 ≤ V)
    (hmatch : ∀ a, P = Q a → W a = V) :
    (∑ a, if P = Q a then W a else 0) ≤ V := by
  classical
  by_cases hex : ∃ a, P = Q a
  · obtain ⟨a, ha⟩ := hex
    have hsum : (∑ b, if P = Q b then W b else 0) = W a := by
      rw [Finset.sum_eq_single a]
      · simp only [if_pos ha]
      · intro b _ hba
        have hb : P ≠ Q b := by
          intro hb
          exact hba (hQinj (hb.symm.trans ha))
        exact if_neg hb
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ a))
    rw [hsum, hmatch a ha]
  · have hzero : (∑ a, if P = Q a then W a else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro a _
      exact if_neg (fun ha => hex ⟨a, ha⟩)
    rw [hzero]
    exact hV
theorem grouped_count_weighted_sum_eq
    {τ β : Type*} [Fintype τ] (n : ℕ) (P : ℕ → β) (Q : τ → β) (W : τ → ℚ) :
    (∑ a, ((∑ i ∈ Finset.range n, if P i = Q a then 1 else 0 : ℕ) : ℚ) * W a) =
      ∑ i ∈ Finset.range n, ∑ a, if P i = Q a then W a else 0 := by
  classical
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    Finset.sum_mul, ite_mul, one_mul, zero_mul]
  exact Finset.sum_comm
variable {k σ τ : Type*} [Field k] [Fintype σ] [Fintype τ]
theorem component_multiplicity_sum_bound
    (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (Q : τ → Ideal (MvPolynomial σ k)) [∀ a, (Q a).IsPrime]
    (hQinj : Function.Injective Q)
    (hQhom : ∀ a, (Q a).IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (hQ : ∀ a, Q a ∈ I.minimalPrimes)
    (v : τ → σ) (hv : ∀ a, MvPolynomial.X (v a) ∉ Q a)
    (hdegree : ∀ a, (actualHP (Q a) (hQhom a)).natDegree = (actualHP I hI).natDegree) :
    ∃ m : τ → ℕ,
      (∀ a, Module.length (Localization.AtPrime (Q a))
        (Localization.AtPrime (Q a) ⧸ I.map
          (algebraMap (MvPolynomial σ k) (Localization.AtPrime (Q a)))) = m a) ∧
      (∀ a, 1 ≤ actualMultiplicity (Q a) (hQhom a) (actualHP I hI).natDegree) ∧
      (∑ a, (m a : ℚ) * actualMultiplicity (Q a) (hQhom a)
        (actualHP I hI).natDegree) ≤ actualMultiplicity I hI (actualHP I hI).natDegree := by
  classical
  obtain ⟨n, J, f, degrees, hmono, hstart, hend, hdata⟩ :=
    exists_homogeneous_cyclic_filtration_nat I hI
  let D := (actualHP I hI).natDegree
  have hJ : ∀ i, (J i).IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k) := by
    intro i
    by_cases hi : i < n
    · exact (hdata i hi).1
    · have heq : J i = ⊤ := by
        apply top_unique
        rw [← hend]
        exact (monotone_nat_of_le_succ hmono) (Nat.le_of_not_gt hi)
      rw [heq]
      exact Ideal.IsHomogeneous.top (MvPolynomial.homogeneousSubmodule σ k)
  have hIle : ∀ i, I ≤ J i := fun i =>
    hstart.symm.le.trans ((monotone_nat_of_le_succ hmono) (Nat.zero_le i))
  let P : Fin n → Ideal (MvPolynomial σ k) := fun i => (J i).colon {f i}
  have hP : ∀ i : Fin n, (P i).IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k) :=
    fun i => homogeneous_colon_singleton (J i) (hJ i) (hdata i i.isLt).2.1
  have hIP : ∀ i : Fin n, I ≤ P i := fun i =>
    (hIle i).trans (ideal_le_colon_singleton (J i) (f i))
  have hPdeg : ∀ i : Fin n, (actualHP (P i) (hP i)).natDegree ≤ D :=
    fun i => actualHP_natDegree_antitone hI (hP i) (hIP i)
  let U : ℕ → ℚ := fun i => actualMultiplicity (J i) (hJ i) D
  let V : ℕ → ℚ := fun i =>
    if hi : i < n then actualMultiplicity (P ⟨i, hi⟩) (hP ⟨i, hi⟩) D else 0
  have hUstep : ∀ i < n, U i = U (i+1) + V i := by
    intro i hi
    simp only [U, V, dif_pos hi]
    exact actualMultiplicity_cyclic_step (J i) (J (i+1)) (hJ i) (hJ (i+1))
      (f i) (hdata i hi).2.1 (hdata i hi).2.2.2.2 (hP ⟨i, hi⟩) D (hPdeg ⟨i, hi⟩)
  have hUzero : U 0 = actualMultiplicity I hI D :=
    actualMultiplicity_congr (hJ 0) hI hstart D
  have hUend : U n = 0 := by
    have htop := Ideal.IsHomogeneous.top (MvPolynomial.homogeneousSubmodule σ k)
    exact (actualMultiplicity_congr (hJ n) htop hend D).trans (actualMultiplicity_top htop D)
  have hsum : actualMultiplicity I hI D = ∑ i ∈ Finset.range n, V i := by
    have ht := rational_filtration_telescope U V n hUstep
    rw [hUzero, hUend, add_zero] at ht
    exact ht
  let m : τ → ℕ := fun a =>
    ∑ i ∈ Finset.range n, if (J i).colon {f i} = Q a then 1 else 0
  have hm : ∀ a, Module.length (Localization.AtPrime (Q a))
      (Localization.AtPrime (Q a) ⧸ I.map
        (algebraMap (MvPolynomial σ k) (Localization.AtPrime (Q a)))) = m a := by
    intro a
    have hlength := localized_cyclic_filtration_length I (Q a) (hQ a)
      J hmono hstart n hend f
      (fun i hi => (hdata i hi).2.2.2.2) (fun i hi => (hdata i hi).2.2.2.1)
    rw [hlength]
    simp only [m, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hpositive : ∀ a, 1 ≤ actualMultiplicity (Q a) (hQhom a) D := by
    intro a
    obtain ⟨N, hN⟩ := actualHP_eventually (Q a) (hQhom a)
    exact W27.prime_eventual_hilbert_coefficient_ge_one (Q a) (v a) (hv a)
      (actualHP (Q a) (hQhom a)) (N+1) D
      (fun t ht => (hN t (by omega)).symm) (hdegree a)
  refine ⟨m, hm, hpositive, ?_⟩
  change (∑ a, (m a : ℚ) * actualMultiplicity (Q a) (hQhom a) D) ≤
    actualMultiplicity I hI D
  rw [hsum]
  have hgroup := grouped_count_weighted_sum_eq n
    (fun i => (J i).colon {f i}) Q (fun a => actualMultiplicity (Q a) (hQhom a) D)
  change (∑ a, (m a : ℚ) * actualMultiplicity (Q a) (hQhom a) D) = _ at hgroup
  rw [hgroup]
  apply Finset.sum_le_sum
  intro i hi
  have hin : i < n := Finset.mem_range.mp hi
  have hnonneg : 0 ≤ V i := by
    simp only [V, dif_pos hin]
    exact actualMultiplicity_nonneg (P ⟨i, hin⟩) (hP ⟨i, hin⟩) D (hPdeg ⟨i, hin⟩)
  apply distinct_selected_factor_weight_le Q hQinj ((J i).colon {f i})
    (fun a => actualMultiplicity (Q a) (hQhom a) D) (V i) hnonneg
  intro a heq
  simp only [V, dif_pos hin]
  exact (actualMultiplicity_congr (hP ⟨i, hin⟩) (hQhom a) heq D).symm
end PiExponentJets.W22
end OAI
end

-- === MOD 254: OAI.NumberTheory.PiExponent.LocalAlgebra.PrimeCutBudget ===
section
namespace OAI
namespace PiExponentJets.W22
open PiExponentJets.W64
open scoped BigOperators Classical
noncomputable local instance {σ R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
variable {k σ τ : Type*} [Field k] [Fintype σ] [Fintype τ]
public noncomputable def actualLocalLength (I Q : Ideal (MvPolynomial σ k)) [Q.IsPrime] : ℕ :=
  (Module.length (Localization.AtPrime Q)
    (Localization.AtPrime Q ⧸ I.map
      (algebraMap (MvPolynomial σ k) (Localization.AtPrime Q)))).toNat
theorem actualLocalLength_spec
    (I Q : Ideal (MvPolynomial σ k)) [Q.IsPrime]
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (hQ : Q ∈ I.minimalPrimes) :
    Module.length (Localization.AtPrime Q)
      (Localization.AtPrime Q ⧸ I.map
        (algebraMap (MvPolynomial σ k) (Localization.AtPrime Q))) = actualLocalLength I Q := by
  obtain ⟨n, J, f, d, hmono, hstart, hend, hdata, hlength⟩ :=
    exists_homogeneous_component_length_count I Q hI hQ
  let m : ℕ := ∑ i ∈ Finset.range n, if (J i).colon {f i} = Q then 1 else 0
  have hm : Module.length (Localization.AtPrime Q)
      (Localization.AtPrime Q ⧸ I.map
        (algebraMap (MvPolynomial σ k) (Localization.AtPrime Q))) = m := by
    rw [hlength]
    simp only [m, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  simp only [actualLocalLength, hm, ENat.toNat_natCast]
omit [Fintype σ] in
theorem primeCut_isHomogeneous
    (P : Ideal (MvPolynomial σ k))
    (hP : P.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    {d : ℕ} (f : MvPolynomial σ k) (hf : f.IsHomogeneous d) :
    (Ideal.span {f} ⊔ P).IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k) := by
  have hsingle : (Ideal.span {f}).IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k) := by
    apply Ideal.homogeneous_span (MvPolynomial.homogeneousSubmodule σ k)
    intro x hx
    have hxf : x = f := Set.mem_singleton_iff.mp hx
    subst x
    exact ⟨d, hf⟩
  exact hsingle.sup hP
theorem actualHP_prime_cut_degree_multiplicity
    (P : Ideal (MvPolynomial σ k)) [P.IsPrime]
    (hP : P.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    {d : ℕ} (f : MvPolynomial σ k) (hf : f.IsHomogeneous d)
    (hfP : f ∉ P) (hd : 0 < d) (s : ℕ)
    (hdegree : (actualHP P hP).natDegree = s+1) :
    (actualHP (Ideal.span {f} ⊔ P) (primeCut_isHomogeneous P hP f hf)).natDegree = s ∧
      actualMultiplicity (Ideal.span {f} ⊔ P) (primeCut_isHomogeneous P hP f hf) s =
        (d : ℚ) * actualMultiplicity P hP (s+1) := by
  obtain ⟨N, hN⟩ := actualHP_eventually P hP
  obtain ⟨q, ⟨M, hM⟩, hqdegree, hqmult⟩ :=
    prime_hypersurface_actual_hilbert_degree P hP f hf hfP hd
      (actualHP P hP) N s hN hdegree
  have hq : actualHP (Ideal.span {f} ⊔ P) (primeCut_isHomogeneous P hP f hf) = q :=
    actualHP_unique _ _ q M hM
  refine ⟨by rw [hq]; exact hqdegree, ?_⟩
  unfold actualMultiplicity
  rw [hq]
  simpa only [Polynomial.leadingCoeff, hqdegree, hdegree] using hqmult
theorem prime_cut_component_budget
    (P : Ideal (MvPolynomial σ k)) [P.IsPrime]
    (hP : P.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    {d : ℕ} (f : MvPolynomial σ k) (hf : f.IsHomogeneous d)
    (hfP : f ∉ P) (hd : 0 < d) (s : ℕ)
    (hdegree : (actualHP P hP).natDegree = s+1)
    (Q : τ → Ideal (MvPolynomial σ k)) [∀ a, (Q a).IsPrime]
    (hQinj : Function.Injective Q)
    (hQhom : ∀ a, (Q a).IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (hQ : ∀ a, Q a ∈ (Ideal.span {f} ⊔ P).minimalPrimes)
    (v : τ → σ) (hv : ∀ a, MvPolynomial.X (v a) ∉ Q a)
    (hchildDegree : ∀ a, (actualHP (Q a) (hQhom a)).natDegree = s) :
    (∑ a, (actualLocalLength (Ideal.span {f} ⊔ P) (Q a) : ℚ) *
      actualMultiplicity (Q a) (hQhom a) s) ≤
      (d : ℚ) * actualMultiplicity P hP (s+1) := by
  have hI := primeCut_isHomogeneous P hP f hf
  obtain ⟨hIdegree, hImult⟩ := actualHP_prime_cut_degree_multiplicity
    P hP f hf hfP hd s hdegree
  obtain ⟨m, hm, hpositive, hbudget⟩ := component_multiplicity_sum_bound
    (Ideal.span {f} ⊔ P) hI Q hQinj hQhom hQ v hv
      (fun a => (hchildDegree a).trans hIdegree.symm)
  have hmactual : ∀ a, actualLocalLength (Ideal.span {f} ⊔ P) (Q a) = m a := by
    intro a
    unfold actualLocalLength
    rw [hm a, ENat.toNat_natCast]
  simpa only [hIdegree, hmactual, hImult] using hbudget
theorem actualHP_natDegree_of_prime_dimension
    (Q : Ideal (MvPolynomial σ k)) [Q.IsPrime]
    (hQ : Q.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (v : σ) (hv : MvPolynomial.X v ∉ Q) (s : ℕ)
    (hdim : ringKrullDim (MvPolynomial σ k ⧸ Q) = (s+1 : ℕ)) :
    (actualHP Q hQ).natDegree = s := by
  obtain ⟨N, hN⟩ := actualHP_eventually Q hQ
  have h := W24.prime_hilbert_natDegree_add_one_eq_krullDim Q hQ v hv
    (actualHP Q hQ) (N+1) (fun n hn => (hN n (by omega)).symm)
  have heq : (actualHP Q hQ).natDegree + 1 = s+1 := by exact_mod_cast h.trans hdim
  omega
end PiExponentJets.W22
end OAI
end

-- === MOD 255: OAI.NumberTheory.PiExponent.LocalAlgebra.RetainedIntersectionCycles ===
section
namespace OAI
namespace PiExponentJets.W22
open scoped BigOperators Classical
noncomputable local instance {σ R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
universe u v w
public def ProjectiveComponent (k : Type u) (σ : Type v) [Field k] :=
  {P : Ideal (MvPolynomial σ k) // P.IsPrime ∧
    P.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k) ∧
    ∃ i : σ, MvPolynomial.X i ∉ P}
namespace ProjectiveComponent
variable {k : Type u} {σ : Type v} [Field k]
public instance (P : ProjectiveComponent k σ) : P.val.IsPrime := P.property.1
theorem homogeneous (P : ProjectiveComponent k σ) :
    P.val.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k) := P.property.2.1
public noncomputable def coordinate (P : ProjectiveComponent k σ) : σ :=
  P.property.2.2.choose
theorem coordinate_not_mem (P : ProjectiveComponent k σ) :
    MvPolynomial.X P.coordinate ∉ P.val := P.property.2.2.choose_spec
variable [Fintype σ]
public noncomputable def hilbertDegree (P : ProjectiveComponent k σ) : ℚ :=
  actualMultiplicity P.val P.homogeneous (actualHP P.val P.homogeneous).natDegree
theorem hilbertDegree_ge_one (P : ProjectiveComponent k σ) : 1 ≤ P.hilbertDegree := by
  obtain ⟨N, hN⟩ := actualHP_eventually P.val P.homogeneous
  exact W27.prime_eventual_hilbert_coefficient_ge_one P.val P.coordinate P.coordinate_not_mem
    (actualHP P.val P.homogeneous) (N+1) (actualHP P.val P.homogeneous).natDegree
    (fun n hn => (hN n (by omega)).symm) rfl
end ProjectiveComponent
public structure RetainedPrimeCycle (k : Type u) (σ : Type v) [Field k] where
  Index : Type w
  finiteIndex : Fintype Index
  component : Index → ProjectiveComponent k σ
  coefficient : Index → ℕ
namespace RetainedPrimeCycle
variable {k : Type u} {σ : Type v} [Field k] [Fintype σ]
public instance (C : RetainedPrimeCycle.{u,v,w} k σ) : Fintype C.Index := C.finiteIndex
public noncomputable def degree (C : RetainedPrimeCycle.{u,v,w} k σ) : ℚ :=
  ∑ a, (C.coefficient a : ℚ) * (C.component a).hilbertDegree
public noncomputable def coefficientAt (C : RetainedPrimeCycle.{u,v,w} k σ)
    (P : ProjectiveComponent k σ) : ℕ :=
  ∑ a, if C.component a = P then C.coefficient a else 0
theorem degree_nonneg (C : RetainedPrimeCycle.{u,v,w} k σ) : 0 ≤ C.degree := by
  apply Finset.sum_nonneg
  intro a _
  exact mul_nonneg (Nat.cast_nonneg _) (le_trans (by norm_num)
    (ProjectiveComponent.hilbertDegree_ge_one (C.component a)))
theorem coefficientAt_le_degree (C : RetainedPrimeCycle.{u,v,w} k σ)
    (P : ProjectiveComponent k σ) : (C.coefficientAt P : ℚ) ≤ C.degree := by
  unfold coefficientAt degree
  rw [Nat.cast_sum]
  apply Finset.sum_le_sum
  intro a _
  by_cases h : C.component a = P
  · simp only [if_pos h]
    have hc : (0 : ℚ) ≤ C.coefficient a := Nat.cast_nonneg _
    have hd := (C.component a).hilbertDegree_ge_one
    nlinarith
  · simp only [if_neg h, Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (le_trans (by norm_num)
      (C.component a).hilbertDegree_ge_one)
public structure ProperCut (C : RetainedPrimeCycle.{u,v,w} k σ) where
  polynomial : MvPolynomial σ k
  polynomialDegree : ℕ
  positiveDegree : 0 < polynomialDegree
  homogeneous : polynomial.IsHomogeneous polynomialDegree
  avoidsParent : ∀ a, polynomial ∉ (C.component a).val
  dimensionIndex : ℕ
  parentDegree : ∀ a,
    (actualHP (C.component a).val (C.component a).homogeneous).natDegree = dimensionIndex+1
  Child : C.Index → Type w
  finiteChild : ∀ a, Fintype (Child a)
  child : ∀ a, Child a → ProjectiveComponent k σ
  distinctChild : ∀ a, Function.Injective (child a)
  minimalChild : ∀ a b,
    (child a b).val ∈ (Ideal.span {polynomial} ⊔ (C.component a).val).minimalPrimes
  childDegree : ∀ a b,
    (actualHP (child a b).val (child a b).homogeneous).natDegree = dimensionIndex
namespace ProperCut
variable {C : RetainedPrimeCycle.{u,v,w} k σ}
public instance (F : ProperCut C) (a : C.Index) : Fintype (F.Child a) := F.finiteChild a
public noncomputable def cutLength (F : ProperCut C) (a : C.Index) (b : F.Child a) : ℕ :=
  actualLocalLength (Ideal.span {F.polynomial} ⊔ (C.component a).val) (F.child a b).val
theorem cutLength_spec (F : ProperCut C) (a : C.Index) (b : F.Child a) :
    Module.length (Localization.AtPrime (F.child a b).val)
      (Localization.AtPrime (F.child a b).val ⧸
        (Ideal.span {F.polynomial} ⊔ (C.component a).val).map
          (algebraMap (MvPolynomial σ k) (Localization.AtPrime (F.child a b).val))) =
      F.cutLength a b :=
  actualLocalLength_spec _ _
    (primeCut_isHomogeneous _ (C.component a).homogeneous F.polynomial F.homogeneous)
    (F.minimalChild a b)
public noncomputable def next (F : ProperCut C) : RetainedPrimeCycle.{u,v,w} k σ where
  Index := Σ a : C.Index, F.Child a
  finiteIndex := inferInstance
  component := fun x => F.child x.1 x.2
  coefficient := fun x => C.coefficient x.1 * F.cutLength x.1 x.2
@[simp] theorem next_component (F : ProperCut C) (a : C.Index) (b : F.Child a) :
    F.next.component ⟨a,b⟩ = F.child a b := rfl
@[simp] theorem next_coefficient (F : ProperCut C) (a : C.Index) (b : F.Child a) :
    F.next.coefficient ⟨a,b⟩ = C.coefficient a * F.cutLength a b := rfl
public def CoversBelow (F : ProperCut C) (T : Ideal (MvPolynomial σ k)) : Prop :=
  ∀ a Q, Q ∈ (Ideal.span {F.polynomial} ⊔ (C.component a).val).minimalPrimes →
    Q ≤ T → ∃ b, (F.child a b).val = Q
theorem parent_budget (F : ProperCut C) (a : C.Index) :
    (∑ b, (F.cutLength a b : ℚ) * (F.child a b).hilbertDegree) ≤
      (F.polynomialDegree : ℚ) * (C.component a).hilbertDegree := by
  have hinj : Function.Injective (fun b : F.Child a => (F.child a b).val) := by
    intro b c h
    exact F.distinctChild a (Subtype.ext h)
  have h := prime_cut_component_budget (C.component a).val (C.component a).homogeneous
    F.polynomial F.homogeneous (F.avoidsParent a) F.positiveDegree F.dimensionIndex
    (F.parentDegree a) (fun b : F.Child a => (F.child a b).val) hinj
    (fun b => (F.child a b).homogeneous) (F.minimalChild a)
    (fun b => (F.child a b).coordinate) (fun b => (F.child a b).coordinate_not_mem)
    (F.childDegree a)
  simpa only [cutLength, ProjectiveComponent.hilbertDegree, F.childDegree, F.parentDegree] using h
theorem degree_next_le (F : ProperCut C) :
    F.next.degree ≤ (F.polynomialDegree : ℚ) * C.degree := by
  change (∑ x : Σ a : C.Index, F.Child a,
    ((C.coefficient x.1 * F.cutLength x.1 x.2 : ℕ) : ℚ) *
      (F.child x.1 x.2).hilbertDegree) ≤ _
  rw [Fintype.sum_sigma]
  calc
    _ ≤ ∑ a, (C.coefficient a : ℚ) *
        ((F.polynomialDegree : ℚ) * (C.component a).hilbertDegree) := by
      apply Finset.sum_le_sum
      intro a _
      simpa only [Nat.cast_mul, mul_assoc, Finset.mul_sum] using
        mul_le_mul_of_nonneg_left (F.parent_budget a) (Nat.cast_nonneg (C.coefficient a))
    _ = (F.polynomialDegree : ℚ) * C.degree := by
      rw [degree, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring
end ProperCut
public inductive ProperCutHistory (C₀ : RetainedPrimeCycle.{u,v,w} k σ) :
    RetainedPrimeCycle.{u,v,w} k σ → ℕ → Prop
  | nil : ProperCutHistory C₀ C₀ 1
  | step {C : RetainedPrimeCycle.{u,v,w} k σ} {e : ℕ}
      (previous : ProperCutHistory C₀ C e) (F : ProperCut C) :
      ProperCutHistory C₀ F.next (e * F.polynomialDegree)
theorem ProperCutHistory.degree_bound
    {C₀ C : RetainedPrimeCycle.{u,v,w} k σ} {e : ℕ}
    (h : ProperCutHistory C₀ C e) : C.degree ≤ (e : ℚ) * C₀.degree := by
  induction h with
  | nil => simp
  | @step C e previous F ih =>
    calc
      F.next.degree ≤ (F.polynomialDegree : ℚ) * C.degree := F.degree_next_le
      _ ≤ (F.polynomialDegree : ℚ) * ((e : ℚ) * C₀.degree) :=
        mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg F.polynomialDegree)
      _ = ((e * F.polynomialDegree : ℕ) : ℚ) * C₀.degree := by
        rw [Nat.cast_mul]
        ring
theorem ProperCutHistory.coefficient_bound
    {C₀ C : RetainedPrimeCycle.{u,v,w} k σ} {e : ℕ}
    (h : ProperCutHistory C₀ C e) (P : ProjectiveComponent k σ) :
    (C.coefficientAt P : ℚ) ≤ (e : ℚ) * C₀.degree :=
  (C.coefficientAt_le_degree P).trans h.degree_bound
end RetainedPrimeCycle
end PiExponentJets.W22
end OAI
end

-- === MOD 256: OAI.NumberTheory.PiExponent.LocalAlgebra.RetainedMinimalPrimeFamily ===
section
namespace OAI
namespace PiExponentJets.W22
open scoped Classical
noncomputable local instance {σ R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
universe u
variable {k σ : Type u} [Field k] [Fintype σ]
public def RetainedMinimalPrime (I T : Ideal (MvPolynomial σ k)) :=
  {Q : Ideal (MvPolynomial σ k) // Q ∈ I.minimalPrimes ∧ Q ≤ T}
namespace RetainedMinimalPrime
variable {I T : Ideal (MvPolynomial σ k)}
public noncomputable instance finiteFamily (I T : Ideal (MvPolynomial σ k)) :
    Fintype (RetainedMinimalPrime I T) := by
  have hfinite : {Q : Ideal (MvPolynomial σ k) | Q ∈ I.minimalPrimes ∧ Q ≤ T}.Finite :=
    (Ideal.finite_minimalPrimes_of_isNoetherianRing (MvPolynomial σ k) I).subset
      (fun _ h => h.1)
  exact hfinite.fintype
public instance (Q : RetainedMinimalPrime I T) : Q.val.IsPrime := Q.property.1.1.1
public noncomputable def toComponent
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (v : σ) (hv : MvPolynomial.X v ∉ T) (Q : RetainedMinimalPrime I T) :
    ProjectiveComponent k σ :=
  ⟨Q.val, Q.property.1.1.1,
    PiExponentSiegel.W17.ConeLocalLength.minimalPrime_isHomogeneous I Q.val hI Q.property.1,
    v, fun h => hv (Q.property.2 h)⟩
omit [Fintype σ] in
@[simp] theorem toComponent_val
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (v : σ) (hv : MvPolynomial.X v ∉ T) (Q : RetainedMinimalPrime I T) :
    (toComponent hI v hv Q).val = Q.val := rfl
omit [Fintype σ] in
theorem toComponent_injective
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (v : σ) (hv : MvPolynomial.X v ∉ T) :
    Function.Injective (toComponent hI v hv : RetainedMinimalPrime I T → ProjectiveComponent k σ) := by
  intro Q R h
  exact Subtype.ext (congrArg (fun P : ProjectiveComponent k σ => P.val) h)
end RetainedMinimalPrime
namespace RetainedPrimeCycle
public noncomputable def canonicalRetainedCut
    (C : RetainedPrimeCycle.{u,u,u} k σ)
    (f : MvPolynomial σ k) (d : ℕ) (hd : 0 < d) (hf : f.IsHomogeneous d)
    (havoid : ∀ a, f ∉ (C.component a).val)
    (s : ℕ) (hparent : ∀ a,
      (actualHP (C.component a).val (C.component a).homogeneous).natDegree = s+1)
    (T : Ideal (MvPolynomial σ k)) (v : σ) (hv : MvPolynomial.X v ∉ T)
    (hchildDim : ∀ a
      (Q : RetainedMinimalPrime (Ideal.span {f} ⊔ (C.component a).val) T),
      ringKrullDim (MvPolynomial σ k ⧸ Q.val) = (s+1 : ℕ)) : ProperCut C where
  polynomial := f
  polynomialDegree := d
  positiveDegree := hd
  homogeneous := hf
  avoidsParent := havoid
  dimensionIndex := s
  parentDegree := hparent
  Child := fun a => RetainedMinimalPrime (Ideal.span {f} ⊔ (C.component a).val) T
  finiteChild := fun _ => inferInstance
  child := fun a => RetainedMinimalPrime.toComponent
    (primeCut_isHomogeneous _ (C.component a).homogeneous f hf) v hv
  distinctChild := fun a => RetainedMinimalPrime.toComponent_injective
    (primeCut_isHomogeneous _ (C.component a).homogeneous f hf) v hv
  minimalChild := fun _ Q => Q.property.1
  childDegree := fun a Q => actualHP_natDegree_of_prime_dimension Q.val
    (RetainedMinimalPrime.toComponent
      (primeCut_isHomogeneous _ (C.component a).homogeneous f hf) v hv Q).homogeneous
    v (fun h => hv (Q.property.2 h)) s (hchildDim a Q)
theorem canonicalRetainedCut_covers
    (C : RetainedPrimeCycle.{u,u,u} k σ)
    (f : MvPolynomial σ k) (d : ℕ) (hd : 0 < d) (hf : f.IsHomogeneous d)
    (havoid : ∀ a, f ∉ (C.component a).val)
    (s : ℕ) (hparent : ∀ a,
      (actualHP (C.component a).val (C.component a).homogeneous).natDegree = s+1)
    (T : Ideal (MvPolynomial σ k)) (v : σ) (hv : MvPolynomial.X v ∉ T)
    (hchildDim : ∀ a
      (Q : RetainedMinimalPrime (Ideal.span {f} ⊔ (C.component a).val) T),
      ringKrullDim (MvPolynomial σ k ⧸ Q.val) = (s+1 : ℕ)) :
    (canonicalRetainedCut C f d hd hf havoid s hparent T v hv hchildDim).CoversBelow T := by
  intro a Q hQ hQT
  exact ⟨⟨Q, hQ, hQT⟩, rfl⟩
theorem canonicalRetainedCut_next_le_target
    (C : RetainedPrimeCycle.{u,u,u} k σ)
    (f : MvPolynomial σ k) (d : ℕ) (hd : 0 < d) (hf : f.IsHomogeneous d)
    (havoid : ∀ a, f ∉ (C.component a).val)
    (s : ℕ) (hparent : ∀ a,
      (actualHP (C.component a).val (C.component a).homogeneous).natDegree = s+1)
    (T : Ideal (MvPolynomial σ k)) (v : σ) (hv : MvPolynomial.X v ∉ T)
    (hchildDim : ∀ a
      (Q : RetainedMinimalPrime (Ideal.span {f} ⊔ (C.component a).val) T),
      ringKrullDim (MvPolynomial σ k ⧸ Q.val) = (s+1 : ℕ)) :
    ∀ x, ((canonicalRetainedCut C f d hd hf havoid s hparent T v hv hchildDim).next.component x).val ≤ T := by
  intro x
  exact x.2.property.2
end RetainedPrimeCycle
end PiExponentJets.W22
end OAI
end

-- === MOD 257: OAI.NumberTheory.PiExponent.LocalAlgebra.EquidimensionalRetainedCut ===
section
namespace OAI
namespace PiExponentJets.W22.RetainedPrimeCycle
noncomputable local instance {σ R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
universe u
variable {k σ : Type u} [Field k] [Fintype σ]
theorem retainedChild_dimension
    (C : RetainedPrimeCycle.{u,u,u} k σ) (f : MvPolynomial σ k)
    (havoid : ∀ a, f ∉ (C.component a).val) (s : ℕ)
    (hparent : ∀ a,
      (actualHP (C.component a).val (C.component a).homogeneous).natDegree = s+1)
    (T : Ideal (MvPolynomial σ k)) (a : C.Index)
    (Q : RetainedMinimalPrime (Ideal.span {f} ⊔ (C.component a).val) T) :
    ringKrullDim (MvPolynomial σ k ⧸ Q.val) = (s+1 : ℕ) := by
  obtain ⟨N, hN⟩ := actualHP_eventually (C.component a).val (C.component a).homogeneous
  have hPdim := W24.prime_hilbert_natDegree_add_one_eq_krullDim (C.component a).val
    (C.component a).homogeneous (C.component a).coordinate (C.component a).coordinate_not_mem
    (actualHP (C.component a).val (C.component a).homogeneous) (N+1)
    (fun n hn => (hN n (by omega)).symm)
  have hdim : ringKrullDim (MvPolynomial σ k ⧸ (C.component a).val) = (s+2 : ℕ) := by
    calc
      _ = ((actualHP (C.component a).val (C.component a).homogeneous).natDegree + 1 :
          WithBot ℕ∞) := hPdim.symm
      _ = ((s+2 : ℕ) : WithBot ℕ∞) := by
        rw [← Nat.cast_one, ← Nat.cast_add]
        exact congrArg (fun n : ℕ => (n : WithBot ℕ∞)) (by rw [hparent a])
  exact W24.minimal_prime_hypersurface_dimension k σ (C.component a).val Q.val f
    (havoid a) (by simpa only [sup_comm] using Q.property.1) s hdim
public noncomputable def equidimensionalRetainedCut
    (C : RetainedPrimeCycle.{u,u,u} k σ)
    (f : MvPolynomial σ k) (d : ℕ) (hd : 0 < d) (hf : f.IsHomogeneous d)
    (havoid : ∀ a, f ∉ (C.component a).val)
    (s : ℕ) (hparent : ∀ a,
      (actualHP (C.component a).val (C.component a).homogeneous).natDegree = s+1)
    (T : Ideal (MvPolynomial σ k)) (v : σ) (hv : MvPolynomial.X v ∉ T) : ProperCut C :=
  canonicalRetainedCut C f d hd hf havoid s hparent T v hv
    (retainedChild_dimension C f havoid s hparent T)
theorem equidimensionalRetainedCut_covers
    (C : RetainedPrimeCycle.{u,u,u} k σ)
    (f : MvPolynomial σ k) (d : ℕ) (hd : 0 < d) (hf : f.IsHomogeneous d)
    (havoid : ∀ a, f ∉ (C.component a).val)
    (s : ℕ) (hparent : ∀ a,
      (actualHP (C.component a).val (C.component a).homogeneous).natDegree = s+1)
    (T : Ideal (MvPolynomial σ k)) (v : σ) (hv : MvPolynomial.X v ∉ T) :
    (equidimensionalRetainedCut C f d hd hf havoid s hparent T v hv).CoversBelow T :=
  canonicalRetainedCut_covers C f d hd hf havoid s hparent T v hv
    (retainedChild_dimension C f havoid s hparent T)
end PiExponentJets.W22.RetainedPrimeCycle
end OAI
end

-- === MOD 258: OAI.NumberTheory.PiExponent.Cohomology.EndomorphismEulerAdditivity ===
section
namespace OAI
namespace PiExponentJets.EndomorphismEuler
section InducedMaps
variable {A M N : Type*} [CommRing A]
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
public def kernelMap (u : M →ₗ[A] M) (v : N →ₗ[A] N) (f : M →ₗ[A] N)
    (comm : f.comp u = v.comp f) : LinearMap.ker u →ₗ[A] LinearMap.ker v :=
  (f.domRestrict (LinearMap.ker u)).codRestrict (LinearMap.ker v) (by
    intro x
    change v (f x) = 0
    rw [← show f (u x) = v (f x) from DFunLike.congr_fun comm (x : M),
      show u x = 0 from x.property, map_zero])
@[simp] theorem kernelMap_apply (u : M →ₗ[A] M) (v : N →ₗ[A] N)
    (f : M →ₗ[A] N) (comm : f.comp u = v.comp f) (x : LinearMap.ker u) :
    (kernelMap u v f comm x : N) = f x := rfl
theorem kernelMap_injective (u : M →ₗ[A] M) (v : N →ₗ[A] N)
    (f : M →ₗ[A] N) (comm : f.comp u = v.comp f) (hf : Function.Injective f) :
    Function.Injective (kernelMap u v f comm) := by
  intro x y h
  apply Subtype.ext
  apply hf
  exact congrArg Subtype.val h
public def cokernelMap (u : M →ₗ[A] M) (v : N →ₗ[A] N) (f : M →ₗ[A] N)
    (comm : f.comp u = v.comp f) :
    (M ⧸ LinearMap.range u) →ₗ[A] (N ⧸ LinearMap.range v) :=
  Submodule.mapQ (LinearMap.range u) (LinearMap.range v) f (by
    rintro x ⟨y, rfl⟩
    exact ⟨f y, (DFunLike.congr_fun comm y).symm⟩)
@[simp] theorem cokernelMap_mk (u : M →ₗ[A] M) (v : N →ₗ[A] N)
    (f : M →ₗ[A] N) (comm : f.comp u = v.comp f) (x : M) :
    cokernelMap u v f comm ((LinearMap.range u).mkQ x) =
      (LinearMap.range v).mkQ (f x) := rfl
theorem cokernelMap_surjective (u : M →ₗ[A] M) (v : N →ₗ[A] N)
    (f : M →ₗ[A] N) (comm : f.comp u = v.comp f) (hf : Function.Surjective f) :
    Function.Surjective (cokernelMap u v f comm) := by
  intro y
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective (LinearMap.range v) y
  obtain ⟨x, rfl⟩ := hf y
  exact ⟨(LinearMap.range u).mkQ x, rfl⟩
end InducedMaps
section ActualSnake
variable {A M₁ M₂ M₃ : Type*} [CommRing A]
  [AddCommGroup M₁] [Module A M₁] [AddCommGroup M₂] [Module A M₂]
  [AddCommGroup M₃] [Module A M₃]
variable (u₁ : M₁ →ₗ[A] M₁) (u₂ : M₂ →ₗ[A] M₂) (u₃ : M₃ →ₗ[A] M₃)
  (f : M₁ →ₗ[A] M₂) (g : M₂ →ₗ[A] M₃) (hExact : Function.Exact f g)
  (hleft : f.comp u₁ = u₂.comp f) (hright : g.comp u₂ = u₃.comp g)
  (hf : Function.Injective f) (hg : Function.Surjective g)
include hExact hf in
theorem kernelMap_exact :
    Function.Exact (kernelMap u₁ u₂ f hleft) (kernelMap u₂ u₃ g hright) := by
  intro x
  constructor
  · intro hx
    have hgx : g x = 0 := congrArg Subtype.val hx
    obtain ⟨y, hy⟩ := (hExact x).mp hgx
    have huy : u₁ y = 0 := by
      apply hf
      calc
        f (u₁ y) = u₂ (f y) := DFunLike.congr_fun hleft y
        _ = 0 := by rw [hy]; exact x.property
        _ = f 0 := (map_zero f).symm
    exact ⟨⟨y, huy⟩, Subtype.ext hy⟩
  · rintro ⟨y, rfl⟩
    apply Subtype.ext
    exact hExact.apply_apply_eq_zero (y : M₁)
include hExact hg in
theorem cokernelMap_exact :
    Function.Exact (cokernelMap u₁ u₂ f hleft) (cokernelMap u₂ u₃ g hright) := by
  intro x
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (LinearMap.range u₂) x
  constructor
  · intro hx
    change (LinearMap.range u₃).mkQ (g x) = 0 at hx
    have hmem : g x ∈ LinearMap.range u₃ := (Submodule.Quotient.mk_eq_zero (LinearMap.range u₃)).mp hx
    obtain ⟨z, hz⟩ := hmem
    obtain ⟨y, hy⟩ := hg z
    have hxy : g (x - u₂ y) = 0 := by
      rw [map_sub, show g (u₂ y) = u₃ (g y) from DFunLike.congr_fun hright y,
        hy, hz, sub_self]
    obtain ⟨w, hw⟩ := (hExact (x - u₂ y)).mp hxy
    refine ⟨(LinearMap.range u₁).mkQ w, ?_⟩
    change (LinearMap.range u₂).mkQ (f w) = (LinearMap.range u₂).mkQ x
    rw [hw, map_sub]
    have hz₂ : (LinearMap.range u₂).mkQ (u₂ y) = 0 :=
      (Submodule.Quotient.mk_eq_zero (LinearMap.range u₂)).mpr ⟨y, rfl⟩
    rw [hz₂, sub_zero]
  · rintro ⟨y, hy⟩
    rw [← hy]
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective (LinearMap.range u₁) y
    change (LinearMap.range u₃).mkQ (g (f y)) = 0
    rw [hExact.apply_apply_eq_zero, map_zero]
public noncomputable def connecting :
    LinearMap.ker u₃ →ₗ[A] (M₁ ⧸ LinearMap.range u₁) :=
  SnakeLemma.δ' u₁ u₂ u₃ f g hExact f g hExact hleft hright
    (LinearMap.ker u₃).subtype (LinearMap.exact_subtype_ker_map u₃)
    (LinearMap.range u₁).mkQ (LinearMap.exact_map_mkQ_range u₁) hg hf
theorem exact_kernel_connecting :
    Function.Exact (kernelMap u₂ u₃ g hright)
      (connecting u₁ u₂ u₃ f g hExact hleft hright hf hg) := by
  exact SnakeLemma.exact_δ'_right
    (i₁ := u₁) (i₂ := u₂) (i₃ := u₃)
    (f₁ := f) (f₂ := g) (hf := hExact) (g₁ := f) (g₂ := g) (hg := hExact)
    (h₁ := hleft) (h₂ := hright)
    (ι₂ := (LinearMap.ker u₂).subtype) (hι₂ := LinearMap.exact_subtype_ker_map u₂)
    (ι₃ := (LinearMap.ker u₃).subtype) (hι₃ := LinearMap.exact_subtype_ker_map u₃)
    (π₁ := (LinearMap.range u₁).mkQ) (hπ₁ := LinearMap.exact_map_mkQ_range u₁)
    hg hf (kernelMap u₂ u₃ g hright) (by ext x; rfl)
    (Submodule.subtype_injective _)
theorem exact_connecting_cokernel :
    Function.Exact (connecting u₁ u₂ u₃ f g hExact hleft hright hf hg)
      (cokernelMap u₁ u₂ f hleft) := by
  exact SnakeLemma.exact_δ'_left
    (i₁ := u₁) (i₂ := u₂) (i₃ := u₃)
    (f₁ := f) (f₂ := g) (hf := hExact) (g₁ := f) (g₂ := g) (hg := hExact)
    (h₁ := hleft) (h₂ := hright)
    (ι₃ := (LinearMap.ker u₃).subtype) (hι₃ := LinearMap.exact_subtype_ker_map u₃)
    (π₁ := (LinearMap.range u₁).mkQ) (hπ₁ := LinearMap.exact_map_mkQ_range u₁)
    (π₂ := (LinearMap.range u₂).mkQ) (hπ₂ := LinearMap.exact_map_mkQ_range u₂)
    hg hf (cokernelMap u₁ u₂ f hleft) (by ext x; rfl)
    (Submodule.mkQ_surjective _)
end ActualSnake
section LengthAlgebra
variable {A M N : Type*} [CommRing A]
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
theorem length_eq_kernel_add_range (f : M →ₗ[A] N) :
    Module.length A M = Module.length A (LinearMap.ker f) +
      Module.length A (LinearMap.range f) := by
  calc
    Module.length A M = Module.length A (LinearMap.ker f) +
        Module.length A (M ⧸ LinearMap.ker f) :=
      Module.length_eq_add_of_exact (LinearMap.ker f).subtype (LinearMap.ker f).mkQ
        (Submodule.subtype_injective _) (Submodule.mkQ_surjective _)
        (LinearMap.exact_subtype_mkQ _)
    _ = _ := by rw [(LinearMap.quotKerEquivRange f).length_eq]
end LengthAlgebra
section SixTerm
variable {A X₁ X₂ X₃ X₄ X₅ X₆ : Type*} [CommRing A]
  [AddCommGroup X₁] [Module A X₁] [AddCommGroup X₂] [Module A X₂]
  [AddCommGroup X₃] [Module A X₃] [AddCommGroup X₄] [Module A X₄]
  [AddCommGroup X₅] [Module A X₅] [AddCommGroup X₆] [Module A X₆]
theorem six_term_length_cross_add
    (a : X₁ →ₗ[A] X₂) (b : X₂ →ₗ[A] X₃) (c : X₃ →ₗ[A] X₄)
    (d : X₄ →ₗ[A] X₅) (e : X₅ →ₗ[A] X₆)
    (ha : Function.Injective a) (he : Function.Surjective e)
    (hab : Function.Exact a b) (hbc : Function.Exact b c)
    (hcd : Function.Exact c d) (hde : Function.Exact d e) :
    Module.length A X₅ + Module.length A X₁ + Module.length A X₃ =
      Module.length A X₂ + Module.length A X₄ + Module.length A X₆ := by
  have h₁ : Module.length A X₁ = Module.length A (LinearMap.range a) :=
    (LinearEquiv.ofInjective a ha).length_eq
  have h₂ : Module.length A X₂ = Module.length A (LinearMap.range a) +
      Module.length A (LinearMap.range b) := by
    rw [length_eq_kernel_add_range b, ← LinearMap.exact_iff.mp hab]
  have h₃ : Module.length A X₃ = Module.length A (LinearMap.range b) +
      Module.length A (LinearMap.range c) := by
    rw [length_eq_kernel_add_range c, ← LinearMap.exact_iff.mp hbc]
  have h₄ : Module.length A X₄ = Module.length A (LinearMap.range c) +
      Module.length A (LinearMap.range d) := by
    rw [length_eq_kernel_add_range d, ← LinearMap.exact_iff.mp hcd]
  have h₅ : Module.length A X₅ = Module.length A (LinearMap.range d) +
      Module.length A (LinearMap.range e) := by
    rw [length_eq_kernel_add_range e, ← LinearMap.exact_iff.mp hde]
  have h₆ : Module.length A (LinearMap.range e) = Module.length A X₆ := by
    rw [LinearMap.range_eq_top.mpr he]
    exact Module.length_top
  rw [h₁, h₂, h₃, h₄, h₅, ← h₆]
  ac_rfl
end SixTerm
section Euler
variable {A M₁ M₂ M₃ : Type*} [CommRing A]
  [AddCommGroup M₁] [Module A M₁] [AddCommGroup M₂] [Module A M₂]
  [AddCommGroup M₃] [Module A M₃]
theorem endomorphism_euler_cross_add
    (u₁ : M₁ →ₗ[A] M₁) (u₂ : M₂ →ₗ[A] M₂) (u₃ : M₃ →ₗ[A] M₃)
    (f : M₁ →ₗ[A] M₂) (g : M₂ →ₗ[A] M₃) (hExact : Function.Exact f g)
    (hleft : f.comp u₁ = u₂.comp f) (hright : g.comp u₂ = u₃.comp g)
    (hf : Function.Injective f) (hg : Function.Surjective g) :
    Module.length A (M₂ ⧸ LinearMap.range u₂) +
        Module.length A (LinearMap.ker u₁) + Module.length A (LinearMap.ker u₃) =
      Module.length A (LinearMap.ker u₂) + Module.length A (M₁ ⧸ LinearMap.range u₁) +
        Module.length A (M₃ ⧸ LinearMap.range u₃) := by
  exact six_term_length_cross_add
    (kernelMap u₁ u₂ f hleft) (kernelMap u₂ u₃ g hright)
    (connecting u₁ u₂ u₃ f g hExact hleft hright hf hg)
    (cokernelMap u₁ u₂ f hleft) (cokernelMap u₂ u₃ g hright)
    (kernelMap_injective u₁ u₂ f hleft hf) (cokernelMap_surjective u₂ u₃ g hright hg)
    (kernelMap_exact (u₁ := u₁) (u₂ := u₂) (u₃ := u₃) (f := f) (g := g)
      (hExact := hExact) (hleft := hleft) (hright := hright) (hf := hf))
    (exact_kernel_connecting u₁ u₂ u₃ f g hExact hleft hright hf hg)
    (exact_connecting_cokernel u₁ u₂ u₃ f g hExact hleft hright hf hg)
    (cokernelMap_exact (u₁ := u₁) (u₂ := u₂) (u₃ := u₃) (f := f) (g := g)
      (hExact := hExact) (hleft := hleft) (hright := hright) (hg := hg))
end Euler
end PiExponentJets.EndomorphismEuler
end OAI
end

-- === MOD 259: OAI.NumberTheory.PiExponent.LocalAlgebra.LocalIntersectionTransport ===
section
namespace OAI
namespace PiExponentJets.W28.LocalIntersection
variable {A M N : Type*} [CommRing A]
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
theorem map_scalar_kernel (e : M ≃ₗ[A] N) (x : A) :
    (LinearMap.ker (x • (LinearMap.id : M →ₗ[A] M))).map e.toLinearMap =
      LinearMap.ker (x • (LinearMap.id : N →ₗ[A] N)) := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    change x • e z = 0
    change x • z = 0 at hz
    rw [← map_smul, hz, map_zero]
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    change x • e.symm y = 0
    change x • y = 0 at hy
    rw [← map_smul, hy, map_zero]
theorem map_scalar_range (e : M ≃ₗ[A] N) (x : A) :
    (LinearMap.range (x • (LinearMap.id : M →ₗ[A] M))).map e.toLinearMap =
      LinearMap.range (x • (LinearMap.id : N →ₗ[A] N)) := by
  ext y
  constructor
  · rintro ⟨z, ⟨w, rfl⟩, rfl⟩
    refine ⟨e w, ?_⟩
    change x • e w = e (x • w)
    exact (map_smul e x w).symm
  · rintro ⟨z, rfl⟩
    refine ⟨x • e.symm z, ⟨e.symm z, rfl⟩, ?_⟩
    change e (x • e.symm z) = x • z
    rw [map_smul, e.apply_symm_apply]
public noncomputable def scalarKernelEquiv (e : M ≃ₗ[A] N) (x : A) :
    LinearMap.ker (x • (LinearMap.id : M →ₗ[A] M)) ≃ₗ[A]
      LinearMap.ker (x • (LinearMap.id : N →ₗ[A] N)) :=
  e.ofSubmodules _ _ (map_scalar_kernel e x)
public noncomputable def scalarCokernelEquiv (e : M ≃ₗ[A] N) (x : A) :
    (M ⧸ LinearMap.range (x • (LinearMap.id : M →ₗ[A] M))) ≃ₗ[A]
      (N ⧸ LinearMap.range (x • (LinearMap.id : N →ₗ[A] N))) :=
  Submodule.Quotient.equiv _ _ e (map_scalar_range e x)
theorem scalar_kernel_length_eq (e : M ≃ₗ[A] N) (x : A) :
    Module.length A (LinearMap.ker (x • (LinearMap.id : M →ₗ[A] M))) =
      Module.length A (LinearMap.ker (x • (LinearMap.id : N →ₗ[A] N))) :=
  (scalarKernelEquiv e x).length_eq
theorem scalar_cokernel_length_eq (e : M ≃ₗ[A] N) (x : A) :
    Module.length A (M ⧸ LinearMap.range (x • (LinearMap.id : M →ₗ[A] M))) =
      Module.length A (N ⧸ LinearMap.range (x • (LinearMap.id : N →ₗ[A] N))) :=
  (scalarCokernelEquiv e x).length_eq
theorem cyclic_factor_kernel_length (I : Ideal A) (f x : A) :
    Module.length A (LinearMap.ker (x • (LinearMap.id :
      (↥(I ⊔ Ideal.span {f}) ⧸ I.submoduleOf (I ⊔ Ideal.span {f})) →ₗ[A]
      (↥(I ⊔ Ideal.span {f}) ⧸ I.submoduleOf (I ⊔ Ideal.span {f}))))) =
    Module.length A (((I.colon {f}).colon {x}) ⧸
      (I.colon {f}).submoduleOf ((I.colon {f}).colon {x})) := by
  rw [scalar_kernel_length_eq (W22.cyclicFactorEquiv I f).symm x]
  exact kernel_length_eq_colon (I.colon {f}) x
theorem cyclic_factor_cokernel_length (I : Ideal A) (f x : A) :
    Module.length A
      ((↥(I ⊔ Ideal.span {f}) ⧸ I.submoduleOf (I ⊔ Ideal.span {f})) ⧸
        LinearMap.range (x • (LinearMap.id :
          (↥(I ⊔ Ideal.span {f}) ⧸ I.submoduleOf (I ⊔ Ideal.span {f})) →ₗ[A]
          (↥(I ⊔ Ideal.span {f}) ⧸ I.submoduleOf (I ⊔ Ideal.span {f}))))) =
      Module.length A (A ⧸ ((I.colon {f}) ⊔ Ideal.span {x})) := by
  rw [scalar_cokernel_length_eq (W22.cyclicFactorEquiv I f).symm x]
  exact cokernel_length_eq_cut (I.colon {f}) x
end PiExponentJets.W28.LocalIntersection
end OAI
end

-- === MOD 260: OAI.NumberTheory.PiExponent.LocalAlgebra.LocalIntersectionExactStep ===
section
namespace OAI
namespace PiExponentJets.W28.LocalIntersection
variable {A M₁ M₂ M₃ : Type*} [CommRing A]
  [AddCommGroup M₁] [Module A M₁] [AddCommGroup M₂] [Module A M₂]
  [AddCommGroup M₃] [Module A M₃]
theorem scalar_euler_cross_add (x : A)
    (f : M₁ →ₗ[A] M₂) (g : M₂ →ₗ[A] M₃)
    (hExact : Function.Exact f g) (hf : Function.Injective f)
    (hg : Function.Surjective g) :
    Module.length A (M₂ ⧸ LinearMap.range (x • (LinearMap.id : M₂ →ₗ[A] M₂))) +
        Module.length A (LinearMap.ker (x • (LinearMap.id : M₁ →ₗ[A] M₁))) +
        Module.length A (LinearMap.ker (x • (LinearMap.id : M₃ →ₗ[A] M₃))) =
      Module.length A (LinearMap.ker (x • (LinearMap.id : M₂ →ₗ[A] M₂))) +
        Module.length A (M₁ ⧸ LinearMap.range (x • (LinearMap.id : M₁ →ₗ[A] M₁))) +
        Module.length A (M₃ ⧸ LinearMap.range (x • (LinearMap.id : M₃ →ₗ[A] M₃))) := by
  apply EndomorphismEuler.endomorphism_euler_cross_add
    (x • LinearMap.id) (x • LinearMap.id) (x • LinearMap.id) f g hExact
  · ext m
    exact map_smul f x m
  · ext m
    exact map_smul g x m
  · exact hf
  · exact hg
theorem cyclic_ideal_step_cross_add (I : Ideal A) (f x : A) :
    Module.length A (A ⧸ (I ⊔ Ideal.span {x})) +
        Module.length A (((I.colon {f}).colon {x}) ⧸
          (I.colon {f}).submoduleOf ((I.colon {f}).colon {x})) +
        Module.length A (((I ⊔ Ideal.span {f}).colon {x}) ⧸
          (I ⊔ Ideal.span {f}).submoduleOf ((I ⊔ Ideal.span {f}).colon {x})) =
      Module.length A ((I.colon {x}) ⧸ I.submoduleOf (I.colon {x})) +
        Module.length A (A ⧸ ((I.colon {f}) ⊔ Ideal.span {x})) +
        Module.length A (A ⧸ ((I ⊔ Ideal.span {f}) ⊔ Ideal.span {x})) := by
  let J : Ideal A := I ⊔ Ideal.span {f}
  let T : Submodule A (A ⧸ I) := Submodule.map I.mkQ J
  let eT : (A ⧸ I.colon {f}) ≃ₗ[A] T :=
    (W22.cyclicFactorEquiv I f).trans (W22.subquotientEquivImage I J)
  let eQ : ((A ⧸ I) ⧸ T) ≃ₗ[A] (A ⧸ J) :=
    Submodule.quotientQuotientEquivQuotient I J le_sup_left
  have h := scalar_euler_cross_add x T.subtype T.mkQ
    (LinearMap.exact_subtype_mkQ T) (Submodule.subtype_injective T)
    (Submodule.mkQ_surjective T)
  rw [scalar_kernel_length_eq eT.symm x, scalar_kernel_length_eq eQ x,
    scalar_cokernel_length_eq eT.symm x, scalar_cokernel_length_eq eQ x] at h
  change Module.length A ((A ⧸ I) ⧸ LinearMap.range (quotientMul I x)) +
      Module.length A (LinearMap.ker (quotientMul (I.colon {f}) x)) +
      Module.length A (LinearMap.ker (quotientMul J x)) =
    Module.length A (LinearMap.ker (quotientMul I x)) +
      Module.length A ((A ⧸ I.colon {f}) ⧸ LinearMap.range (quotientMul (I.colon {f}) x)) +
      Module.length A ((A ⧸ J) ⧸ LinearMap.range (quotientMul J x)) at h
  simpa only [cokernel_length_eq_cut, kernel_length_eq_colon, J] using h
end PiExponentJets.W28.LocalIntersection
end OAI
end

-- === MOD 261: OAI.NumberTheory.PiExponent.LocalAlgebra.LocalIntersectionPrimeFiltration ===
section
namespace OAI
namespace PiExponentJets.W28.LocalIntersection
open scoped BigOperators
variable {A : Type*} [CommRing A] [IsNoetherianRing A]
omit [IsNoetherianRing A] in
theorem quotient_annihilator_eq_colon (J : Ideal A) (f : A) :
    (⊥ : Submodule A (A ⧸ J)).colon {J.mkQ f} = J.colon {f} := by
  ext a
  simp only [Submodule.mem_colon_singleton, Submodule.mem_bot]
  change a • J.mkQ f = 0 ↔ a * f ∈ J
  rw [← J.mkQ.map_smul, smul_eq_mul, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
theorem exists_cyclic_prime_filtration_nat :
    ∃ (n : ℕ) (J : ℕ → Ideal A) (f : ℕ → A),
      (∀ i, J i ≤ J (i + 1)) ∧ J 0 = ⊥ ∧ J n = ⊤ ∧
      ∀ i < n, ((J i).colon {f i}).IsPrime ∧
        J (i + 1) = J i ⊔ Ideal.span {f i} := by
  classical
  obtain ⟨s, hshead, hslast⟩ :=
    IsNoetherianRing.exists_relSeries_isQuotientEquivQuotientPrime A A
  have hsmono : Monotone s := Fin.monotone_iff_le_succ.mpr fun i => (s.step i).1
  let J : ℕ → Ideal A := fun i =>
    s ⟨min i s.length, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hd : ∀ i : Fin s.length, ∃ f : A,
      ((s i.castSucc).colon {f}).IsPrime ∧
        s i.succ = s i.castSucc ⊔ Ideal.span {f} := by
    intro i
    obtain ⟨f, hp, hf⟩ :=
      Submodule.isQuotientEquivQuotientPrime_iff.mp (s.step i)
    exact ⟨f, by simpa only [quotient_annihilator_eq_colon] using hp, hf⟩
  let generators : Fin s.length → A := fun i => (hd i).choose
  let f : ℕ → A := fun i => if hi : i < s.length then generators ⟨i, hi⟩ else 0
  refine ⟨s.length, J, f, ?_, ?_, ?_, ?_⟩
  · intro i
    apply hsmono
    exact min_le_min_right s.length (Nat.le_succ i)
  · change s.head = (⊥ : Submodule A A)
    exact hshead
  · simpa only [J, min_self, RelSeries.last, Fin.last] using hslast
  · intro i hi
    have hleft : J i = s (Fin.castSucc ⟨i, hi⟩) := by
      apply congrArg s
      apply Fin.ext
      exact min_eq_left (Nat.le_of_lt hi)
    have hright : J (i + 1) = s (Fin.succ ⟨i, hi⟩) := by
      apply congrArg s
      apply Fin.ext
      exact min_eq_left (Nat.succ_le_of_lt hi)
    simpa only [f, dif_pos hi, generators, hleft, hright] using (hd ⟨i, hi⟩).choose_spec
theorem exists_cyclic_filtration_all_local_counts :
    ∃ (n : ℕ) (J : ℕ → Ideal A) (f : ℕ → A),
      (∀ i, J i ≤ J (i + 1)) ∧ J 0 = ⊥ ∧ J n = ⊤ ∧
      (∀ i < n, ((J i).colon {f i}).IsPrime ∧
        J (i + 1) = J i ⊔ Ideal.span {f i}) ∧
      ∀ (P : Ideal A) [P.IsPrime], P ∈ minimalPrimes A →
        Module.length (Localization.AtPrime P)
          (Localization.AtPrime P ⧸ (⊥ : Ideal A).map
            (algebraMap A (Localization.AtPrime P))) =
          ∑ i ∈ Finset.range n, if (J i).colon {f i} = P then 1 else 0 := by
  obtain ⟨n, J, f, hmono, hstart, hend, hstep⟩ :=
    exists_cyclic_prime_filtration_nat (A := A)
  refine ⟨n, J, f, hmono, hstart, hend, hstep, ?_⟩
  intro P hP hp
  exact W22.localized_cyclic_filtration_length ⊥ P hp J hmono hstart n hend f
    (fun i hi => (hstep i hi).2) (fun i hi => (hstep i hi).1)
end PiExponentJets.W28.LocalIntersection
end OAI
end

-- === MOD 262: OAI.NumberTheory.PiExponent.Cohomology.LocalIntersectionEulerFiltration ===
section
namespace OAI
namespace PiExponentJets.W28.LocalIntersection
open scoped BigOperators
variable {A : Type*} [CommRing A]
public noncomputable def cutEuler (I : Ideal A) (x : A) : ℤ :=
  ((Module.length A (A ⧸ (I ⊔ Ideal.span {x}))).toNat : ℤ) -
    (Module.length A ((I.colon {x}) ⧸ I.submoduleOf (I.colon {x}))).toNat
private theorem finite_cross_add_to_integer
    (a b c d e f : ℕ∞) (ha : a ≠ ⊤) (hb : b ≠ ⊤) (hc : c ≠ ⊤)
    (hd : d ≠ ⊤) (he : e ≠ ⊤) (hf : f ≠ ⊤)
    (h : a + b + c = d + e + f) :
    (a.toNat : ℤ) - d.toNat =
      ((e.toNat : ℤ) - b.toNat) + ((f.toNat : ℤ) - c.toNat) := by
  lift a to ℕ using ha
  lift b to ℕ using hb
  lift c to ℕ using hc
  lift d to ℕ using hd
  lift e to ℕ using he
  lift f to ℕ using hf
  have hn : a + b + c = d + e + f := by exact_mod_cast h
  simp only [ENat.toNat_natCast]
  omega
theorem cutEuler_cyclic_step (I : Ideal A) (f x : A)
    (hcut : ∀ J : Ideal A, Module.length A (A ⧸ (J ⊔ Ideal.span {x})) ≠ ⊤)
    (hker : ∀ J : Ideal A,
      Module.length A ((J.colon {x}) ⧸ J.submoduleOf (J.colon {x})) ≠ ⊤) :
    cutEuler I x = cutEuler (I.colon {f}) x + cutEuler (I ⊔ Ideal.span {f}) x := by
  exact finite_cross_add_to_integer _ _ _ _ _ _
    (hcut I) (hker (I.colon {f})) (hker (I ⊔ Ideal.span {f}))
    (hker I) (hcut (I.colon {f})) (hcut (I ⊔ Ideal.span {f}))
    (cyclic_ideal_step_cross_add I f x)
@[simp] theorem cutEuler_top (x : A) : cutEuler (⊤ : Ideal A) x = 0 := by
  simp [cutEuler, Module.length_eq_zero]
theorem cutEuler_filtration (J : ℕ → Ideal A) (f : ℕ → A) (x : A) (n : ℕ)
    (hstep : ∀ i < n, J (i + 1) = J i ⊔ Ideal.span {f i})
    (hcut : ∀ I : Ideal A, Module.length A (A ⧸ (I ⊔ Ideal.span {x})) ≠ ⊤)
    (hker : ∀ I : Ideal A,
      Module.length A ((I.colon {x}) ⧸ I.submoduleOf (I.colon {x})) ≠ ⊤) :
    cutEuler (J 0) x = (∑ i ∈ Finset.range n, cutEuler ((J i).colon {f i}) x) +
      cutEuler (J n) x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih (fun i hi => hstep i (Nat.lt_succ_of_lt hi)),
      cutEuler_cyclic_step (J n) (f n) x hcut hker,
      ← hstep n (Nat.lt_succ_self n), Finset.sum_range_succ, add_assoc]
theorem exists_prime_factor_euler_sum [IsNoetherianRing A] (x : A)
    (hcut : ∀ I : Ideal A, Module.length A (A ⧸ (I ⊔ Ideal.span {x})) ≠ ⊤)
    (hker : ∀ I : Ideal A,
      Module.length A ((I.colon {x}) ⧸ I.submoduleOf (I.colon {x})) ≠ ⊤) :
    ∃ (n : ℕ) (J : ℕ → Ideal A) (f : ℕ → A),
      (∀ i, J i ≤ J (i + 1)) ∧ J 0 = ⊥ ∧ J n = ⊤ ∧
      (∀ i < n, ((J i).colon {f i}).IsPrime ∧
        J (i + 1) = J i ⊔ Ideal.span {f i}) ∧
      cutEuler (⊥ : Ideal A) x = ∑ i ∈ Finset.range n, cutEuler ((J i).colon {f i}) x := by
  obtain ⟨n, J, f, hm, h0, hn, hs⟩ := exists_cyclic_prime_filtration_nat (A := A)
  refine ⟨n, J, f, hm, h0, hn, hs, ?_⟩
  simpa only [h0, hn, cutEuler_top, add_zero] using
    cutEuler_filtration J f x n (fun i hi => (hs i hi).2) hcut hker
end PiExponentJets.W28.LocalIntersection
end OAI
end

-- === MOD 263: OAI.NumberTheory.PiExponent.LocalAlgebra.LocalIntersectionPrimeFactors ===
section
namespace OAI
namespace PiExponentJets.W28.LocalIntersection
variable {A : Type*} [CommRing A]
theorem prime_quotientMul_injective (P : Ideal A) [P.IsPrime]
    (x : A) (hx : x ∉ P) : Function.Injective (quotientMul P x) := by
  have hx0 : Ideal.Quotient.mk P x ≠ 0 := by
    simpa only [ne_eq, Ideal.Quotient.eq_zero_iff_mem] using hx
  intro y z hyz
  change x • y = x • z at hyz
  simp only [Algebra.smul_def] at hyz
  exact mul_left_cancel₀ hx0 hyz
theorem prime_colon_length_zero (P : Ideal A) [P.IsPrime]
    (x : A) (hx : x ∉ P) :
    Module.length A ((P.colon {x}) ⧸ P.submoduleOf (P.colon {x})) = 0 :=
  regular_colon_length_zero P x (prime_quotientMul_injective P x hx)
theorem quotientMul_eq_zero_of_mem (P : Ideal A) (x : A) (hx : x ∈ P) :
    quotientMul P x = 0 := by
  apply LinearMap.ext
  intro y
  obtain ⟨a, rfl⟩ := P.mkQ_surjective y
  change quotientMul P x (P.mkQ a) = 0
  rw [quotientMul_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact P.mul_mem_left a hx
public noncomputable def minimalPrimeCutSum [IsNoetherianRing A]
    (I : Ideal A) (x : A) : ℕ∞ := by
  classical
  letI : Fintype I.minimalPrimes :=
    (I.finite_minimalPrimes_of_isNoetherianRing A).fintype
  exact ∑ P : I.minimalPrimes,
    letI : P.val.IsPrime := P.property.1.1
    Module.length (Localization.AtPrime P.val)
      (Localization.AtPrime P.val ⧸
        I.map (algebraMap A (Localization.AtPrime P.val))) *
      Module.length A (A ⧸ (P.val ⊔ Ideal.span {x}))
public def LocalOneCutLengthStatement (A : Type*) [CommRing A]
    [IsNoetherianRing A] [IsLocalRing A] : Prop :=
  ∀ (I : Ideal A) (x : A),
    ringKrullDim (A ⧸ I) = 1 →
    Function.Injective (quotientMul I x) →
    (I ⊔ Ideal.span {x}).IsPrimary →
    (I ⊔ Ideal.span {x}).radical = IsLocalRing.maximalIdeal A →
    Module.length A (A ⧸ (I ⊔ Ideal.span {x})) = minimalPrimeCutSum I x
end PiExponentJets.W28.LocalIntersection
end OAI
end

-- === MOD 264: OAI.NumberTheory.PiExponent.LocalAlgebra.LocalIntersectionDimensionOne ===
section
namespace OAI
namespace PiExponentJets.W28.LocalIntersection
variable {A : Type*} [CommRing A]
theorem maximal_factor_cut_eq_colon (P : Ideal A) [P.IsMaximal] (x : A) :
    Module.length A (A ⧸ (P ⊔ Ideal.span {x})) =
      Module.length A ((P.colon {x}) ⧸ P.submoduleOf (P.colon {x})) := by
  let : IsSimpleModule A (A ⧸ P) :=
    isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp inferInstance)
  apply finite_length_cut_eq_colon P x
  apply Module.length_ne_top_iff.mp
  rw [Module.length_eq_one A (A ⧸ P)]
  exact ENat.one_ne_top
theorem regular_not_mem_minimalPrime (x : A) (hx : x ∈ nonZeroDivisors A)
    (P : Ideal A) (hP : P ∈ minimalPrimes A) : x ∉ P := by
  exact fun hxP => Set.disjoint_left.mp
    (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hP) hxP hx
theorem dimension_one_prime_factor_dichotomy
    [Ring.KrullDimLE 1 A] [IsLocalRing A]
    (x : A) (hx : x ∈ nonZeroDivisors A)
    (P : Ideal A) [P.IsPrime] :
    (P ∈ minimalPrimes A ∧ Function.Injective (quotientMul P x)) ∨
    (P = IsLocalRing.maximalIdeal A ∧
      Module.length A (A ⧸ (P ⊔ Ideal.span {x})) =
        Module.length A ((P.colon {x}) ⧸ P.submoduleOf (P.colon {x}))) := by
  rcases (Ring.krullDimLE_one_iff.mp inferInstance) P inferInstance with hP | hP
  · exact Or.inl ⟨hP,
      prime_quotientMul_injective P x (regular_not_mem_minimalPrime x hx P hP)⟩
  · let : P.IsMaximal := hP
    exact Or.inr ⟨IsLocalRing.eq_maximalIdeal hP, maximal_factor_cut_eq_colon P x⟩
end PiExponentJets.W28.LocalIntersection
end OAI
end

-- === MOD 265: OAI.NumberTheory.PiExponent.LocalAlgebra.ParameterKilledFiniteLength ===
section
namespace OAI
namespace PiExponentJets.W06
variable {A : Type*} [CommRing A] [IsNoetherianRing A] [Ring.KrullDimLE 1 A]
theorem isArtinianRing_quotient_parameter {x : A} (hx : x ∈ nonZeroDivisors A) :
    IsArtinianRing (A ⧸ Ideal.span {x}) := by
  have hlength : IsFiniteLength A (A ⧸ Ideal.span {x}) :=
    isFiniteLength_quotient_span_singleton A hx
  have hart : IsArtinian A (A ⧸ Ideal.span {x}) :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp hlength).2
  exact isArtinian_of_tower A hart
variable {M : Type*} [AddCommGroup M] [Module A M]
theorem isFiniteLength_of_parameter_killed [Module.Finite A M]
    {x : A} (hx : x ∈ nonZeroDivisors A) (hkill : ∀ m : M, x • m = 0) :
    IsFiniteLength A M := by
  have ht : Module.IsTorsionBy A M x := fun {m} => hkill m
  have hs : Module.IsTorsionBySet A M (Ideal.span {x}) :=
    (Module.isTorsionBySet_span_singleton_iff x).mpr ht
  let : Module (A ⧸ Ideal.span {x}) M := hs.module
  let : IsScalarTower A (A ⧸ Ideal.span {x}) M := hs.isScalarTower
  let : IsArtinianRing (A ⧸ Ideal.span {x}) := isArtinianRing_quotient_parameter hx
  let : Module.Finite (A ⧸ Ideal.span {x}) M :=
    Module.Finite.of_restrictScalars_finite A (A ⧸ Ideal.span {x}) M
  let : IsArtinian (A ⧸ Ideal.span {x}) M := inferInstance
  have hart : IsArtinian A M :=
    isArtinian_of_surjective_algebraMap (R := A ⧸ Ideal.span {x}) (S := A)
      (M := M) (Ideal.Quotient.mk_surjective (I := Ideal.span {x}))
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, hart⟩
theorem length_ne_top_of_parameter_killed [Module.Finite A M]
    {x : A} (hx : x ∈ nonZeroDivisors A) (hkill : ∀ m : M, x • m = 0) :
    Module.length A M ≠ ⊤ :=
  Module.length_ne_top_iff.mpr (isFiniteLength_of_parameter_killed hx hkill)
omit [IsNoetherianRing A] [Ring.KrullDimLE 1 A] in
theorem parameter_kills_mul_kernel (x : A) :
    ∀ m : LinearMap.ker (x • (LinearMap.id : M →ₗ[A] M)), x • m = 0 := by
  intro m
  apply Subtype.ext
  change x • (m : M) = 0
  simpa only [LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.id_apply] using m.property
omit [IsNoetherianRing A] [Ring.KrullDimLE 1 A] in
theorem parameter_kills_mul_cokernel (x : A) :
    ∀ m : M ⧸ LinearMap.range (x • (LinearMap.id : M →ₗ[A] M)), x • m = 0 := by
  have ht : Module.IsTorsionBy A
      (M ⧸ LinearMap.range (x • (LinearMap.id : M →ₗ[A] M))) x :=
    (Module.isTorsionBy_quotient_iff _ x).mpr (fun m => ⟨m, rfl⟩)
  exact fun m => @ht m
theorem isFiniteLength_ker_parameter_mul [Module.Finite A M]
    {x : A} (hx : x ∈ nonZeroDivisors A) :
    IsFiniteLength A (LinearMap.ker (x • (LinearMap.id : M →ₗ[A] M))) := by
  let : IsNoetherian A M := inferInstance
  let : Module.Finite A (LinearMap.ker (x • (LinearMap.id : M →ₗ[A] M))) := inferInstance
  exact isFiniteLength_of_parameter_killed hx (parameter_kills_mul_kernel x)
theorem isFiniteLength_coker_parameter_mul [Module.Finite A M]
    {x : A} (hx : x ∈ nonZeroDivisors A) :
    IsFiniteLength A (M ⧸ LinearMap.range (x • (LinearMap.id : M →ₗ[A] M))) := by
  exact isFiniteLength_of_parameter_killed hx (parameter_kills_mul_cokernel x)
theorem kernel_cokernel_parameter_lengths_ne_top [Module.Finite A M]
    {x : A} (hx : x ∈ nonZeroDivisors A) :
    Module.length A (LinearMap.ker (x • (LinearMap.id : M →ₗ[A] M))) ≠ ⊤ ∧
    Module.length A (M ⧸ LinearMap.range (x • (LinearMap.id : M →ₗ[A] M))) ≠ ⊤ :=
  ⟨Module.length_ne_top_iff.mpr (isFiniteLength_ker_parameter_mul hx),
    Module.length_ne_top_iff.mpr (isFiniteLength_coker_parameter_mul hx)⟩
end PiExponentJets.W06
end OAI
end

-- === MOD 266: OAI.NumberTheory.PiExponent.Cohomology.LocalIntersectionRegularEuler ===
section
namespace OAI
namespace PiExponentJets.W28.LocalIntersection
open scoped BigOperators Classical
variable {A : Type*} [CommRing A] [IsNoetherianRing A] [Ring.KrullDimLE 1 A]
theorem regular_cut_length_ne_top (x : A) (hx : x ∈ nonZeroDivisors A) (I : Ideal A) :
    Module.length A (A ⧸ (I ⊔ Ideal.span {x})) ≠ ⊤ := by
  rw [← cokernel_length_eq_cut]
  exact Module.length_ne_top_iff.mpr
    (W06.isFiniteLength_coker_parameter_mul (M := A ⧸ I) hx)
theorem regular_colon_length_ne_top (x : A) (hx : x ∈ nonZeroDivisors A) (I : Ideal A) :
    Module.length A ((I.colon {x}) ⧸ I.submoduleOf (I.colon {x})) ≠ ⊤ := by
  rw [← kernel_length_eq_colon]
  exact Module.length_ne_top_iff.mpr
    (W06.isFiniteLength_ker_parameter_mul (M := A ⧸ I) hx)
omit [IsNoetherianRing A] [Ring.KrullDimLE 1 A] in
theorem regular_colon_bot (x : A) (hx : x ∈ nonZeroDivisors A) :
    (⊥ : Ideal A).colon {x} = ⊥ := by
  ext a
  simp only [Submodule.mem_colon_singleton, smul_eq_mul, Submodule.mem_bot]
  exact mul_right_mem_nonZeroDivisors_eq_zero_iff hx
omit [IsNoetherianRing A] [Ring.KrullDimLE 1 A] in
theorem cutEuler_bot_regular (x : A) (hx : x ∈ nonZeroDivisors A) :
    cutEuler (⊥ : Ideal A) x =
      ((Module.length A (A ⧸ Ideal.span {x})).toNat : ℤ) := by
  have hz : Module.length A
      (((⊥ : Ideal A).colon {x}) ⧸ (⊥ : Ideal A).submoduleOf ((⊥ : Ideal A).colon {x})) = 0 := by
    rw [regular_colon_bot x hx]
    exact Module.length_eq_zero
  have hlen : Module.length A (A ⧸ ((⊥ : Ideal A) ⊔ Ideal.span {x})) =
      Module.length A (A ⧸ Ideal.span {x}) :=
    (Submodule.quotEquivOfEq _ _ (bot_sup_eq (Ideal.span {x}))).length_eq
  simp only [cutEuler, hz, ENat.toNat_zero, Nat.cast_zero, sub_zero]
  exact congrArg (fun n : ℕ∞ => (n.toNat : ℤ)) hlen
omit [IsNoetherianRing A] in
theorem cutEuler_prime_regular [IsLocalRing A]
    (x : A) (hx : x ∈ nonZeroDivisors A) (P : Ideal A) [P.IsPrime] :
    cutEuler P x = if P ∈ minimalPrimes A then
      ((Module.length A (A ⧸ (P ⊔ Ideal.span {x}))).toNat : ℤ) else 0 := by
  classical
  by_cases hp : P ∈ minimalPrimes A
  · have hz := prime_colon_length_zero P x (regular_not_mem_minimalPrime x hx P hp)
    simp [cutEuler, hp, hz]
  · rcases dimension_one_prime_factor_dichotomy x hx P with hmin | hmax
    · exact False.elim (hp hmin.1)
    · simp only [hp, ↓reduceIte, cutEuler, hmax.2, sub_self]
theorem exists_regular_onecut_sum_and_local_counts [IsLocalRing A]
    (x : A) (hx : x ∈ nonZeroDivisors A) :
    ∃ (n : ℕ) (J : ℕ → Ideal A) (f : ℕ → A),
      (∀ i < n, ((J i).colon {f i}).IsPrime) ∧
      (((Module.length A (A ⧸ Ideal.span {x})).toNat : ℤ) =
        ∑ i ∈ Finset.range n, if (J i).colon {f i} ∈ minimalPrimes A then
          ((Module.length A (A ⧸ ((J i).colon {f i} ⊔ Ideal.span {x}))).toNat : ℤ) else 0) ∧
      ∀ (P : Ideal A) [P.IsPrime], P ∈ minimalPrimes A →
        Module.length (Localization.AtPrime P)
          (Localization.AtPrime P ⧸ (⊥ : Ideal A).map
            (algebraMap A (Localization.AtPrime P))) =
          ∑ i ∈ Finset.range n, if (J i).colon {f i} = P then 1 else 0 := by
  classical
  obtain ⟨n, J, f, hm, h0, hn, hs, hcounts⟩ :=
    exists_cyclic_filtration_all_local_counts (A := A)
  refine ⟨n, J, f, (fun i hi => (hs i hi).1), ?_, hcounts⟩
  have he := cutEuler_filtration J f x n (fun i hi => (hs i hi).2)
    (regular_cut_length_ne_top x hx) (regular_colon_length_ne_top x hx)
  rw [h0, hn, cutEuler_top, add_zero, cutEuler_bot_regular x hx] at he
  refine he.trans (Finset.sum_congr rfl ?_)
  intro i hi
  let : ((J i).colon {f i}).IsPrime := (hs i (Finset.mem_range.mp hi)).1
  exact cutEuler_prime_regular x hx ((J i).colon {f i})
end PiExponentJets.W28.LocalIntersection
end OAI
end

-- === MOD 267: OAI.NumberTheory.PiExponent.LocalAlgebra.LocalIntersectionMinimalSum ===
section
namespace OAI
namespace PiExponentJets.W28.LocalIntersection
open scoped BigOperators Classical
variable {A : Type*} [CommRing A] [IsNoetherianRing A]
  [Ring.KrullDimLE 1 A] [IsLocalRing A]
omit [IsNoetherianRing A] [Ring.KrullDimLE 1 A] [IsLocalRing A] in
private theorem subtype_indicator_sum
    (S : Set (Ideal A)) [Fintype S] (P : Ideal A) (w : Ideal A → ℕ∞) :
    (∑ Q : S, if P = Q.val then w Q.val else 0) =
      if P ∈ S then w P else 0 := by
  classical
  by_cases hp : P ∈ S
  · rw [if_pos hp]
    calc
      (∑ Q : S, if P = Q.val then w Q.val else 0) =
          (if P = P then w P else 0) := by
        apply Finset.sum_eq_single (⟨P, hp⟩ : S)
        · intro Q hQ hne
          have hne' : P ≠ Q.val := by
            intro h
            apply hne
            exact Subtype.ext h.symm
          simp only [hne', ↓reduceIte]
        · simp
      _ = w P := if_pos rfl
  · rw [if_neg hp]
    apply Finset.sum_eq_zero
    intro Q hQ
    have hne : P ≠ Q.val := fun h => hp (h.symm ▸ Q.property)
    simp only [hne, ↓reduceIte]
theorem regular_ring_onecut_length (x : A) (hx : x ∈ nonZeroDivisors A) :
    Module.length A (A ⧸ Ideal.span {x}) =
      minimalPrimeCutSum (⊥ : Ideal A) x := by
  classical
  obtain ⟨n, J, f, hp, he, hcounts⟩ := exists_regular_onecut_sum_and_local_counts x hx
  let ps : ℕ → Ideal A := fun i => (J i).colon {f i}
  let w : Ideal A → ℕ∞ := fun P => Module.length A (A ⧸ (P ⊔ Ideal.span {x}))
  have hsumNat : (Module.length A (A ⧸ Ideal.span {x})).toNat =
      ∑ i ∈ Finset.range n, if ps i ∈ minimalPrimes A then (w (ps i)).toNat else 0 := by
    exact_mod_cast he
  have hsumENat : ((Module.length A (A ⧸ Ideal.span {x})).toNat : ℕ∞) =
      ∑ i ∈ Finset.range n, if ps i ∈ minimalPrimes A then ((w (ps i)).toNat : ℕ∞) else 0 := by
    exact_mod_cast hsumNat
  have hzeroCut : Module.length A (A ⧸ Ideal.span {x}) ≠ ⊤ := by
    exact Module.length_ne_top_iff.mpr (isFiniteLength_quotient_span_singleton A hx)
  rw [ENat.natCast_toNat hzeroCut] at hsumENat
  have hsum : Module.length A (A ⧸ Ideal.span {x}) =
      ∑ i ∈ Finset.range n, if ps i ∈ minimalPrimes A then w (ps i) else 0 := by
    refine hsumENat.trans (Finset.sum_congr rfl ?_)
    intro i hi
    split_ifs with hmin
    · exact ENat.natCast_toNat (regular_cut_length_ne_top x hx (ps i))
    · rfl
  let : Fintype ((⊥ : Ideal A).minimalPrimes) :=
    ((⊥ : Ideal A).finite_minimalPrimes_of_isNoetherianRing A).fintype
  have hterm (P : (⊥ : Ideal A).minimalPrimes) :
      (letI : P.val.IsPrime := P.property.1.1
       Module.length (Localization.AtPrime P.val)
          (Localization.AtPrime P.val ⧸ (⊥ : Ideal A).map
            (algebraMap A (Localization.AtPrime P.val))) * w P.val) =
        ∑ i ∈ Finset.range n, if ps i = P.val then w P.val else 0 := by
    let : P.val.IsPrime := P.property.1.1
    rw [hcounts P.val P.property, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : ps i = P.val
    · simp only [ps] at h
      simp only [h, ↓reduceIte, one_mul, ps]
    · simp only [ps] at h
      simp only [h, ↓reduceIte, zero_mul, ps]
  calc
    Module.length A (A ⧸ Ideal.span {x}) =
        ∑ i ∈ Finset.range n, if ps i ∈ minimalPrimes A then w (ps i) else 0 := hsum
    _ = ∑ i ∈ Finset.range n, ∑ P : (⊥ : Ideal A).minimalPrimes,
        if ps i = P.val then w P.val else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      exact (subtype_indicator_sum ((⊥ : Ideal A).minimalPrimes) (ps i) w).symm
    _ = ∑ P : (⊥ : Ideal A).minimalPrimes, ∑ i ∈ Finset.range n,
        if ps i = P.val then w P.val else 0 := Finset.sum_comm
    _ = minimalPrimeCutSum (⊥ : Ideal A) x := by
      unfold minimalPrimeCutSum
      apply Finset.sum_congr rfl
      intro P hP
      exact (hterm P).symm
end PiExponentJets.W28.LocalIntersection
end OAI
end

-- === MOD 268: OAI.NumberTheory.PiExponent.LocalAlgebra.LocalIntersectionQuotientTransport ===
section
namespace OAI
namespace PiExponentJets.W28.LocalIntersection
variable {A : Type*} [CommRing A]
theorem quotient_cut_length (I J : Ideal A) :
    Module.length A (A ⧸ (I ⊔ J)) =
      Module.length (A ⧸ I) ((A ⧸ I) ⧸ J.map (Ideal.Quotient.mk I)) := by
  calc
    Module.length A (A ⧸ (I ⊔ J)) =
        Module.length (A ⧸ (I ⊔ J)) (A ⧸ (I ⊔ J)) :=
      PiExponentSiegel.W23.quotient_module_length_eq_intrinsic _
    _ = Module.length ((A ⧸ I) ⧸ J.map (Ideal.Quotient.mk I))
        ((A ⧸ I) ⧸ J.map (Ideal.Quotient.mk I)) :=
      (PiExponentSiegel.W23.intrinsic_length_eq_of_ringEquiv
        (DoubleQuot.quotQuotEquivQuotSup I J)).symm
    _ = Module.length (A ⧸ I) ((A ⧸ I) ⧸ J.map (Ideal.Quotient.mk I)) :=
      (PiExponentSiegel.W23.quotient_module_length_eq_intrinsic _).symm
theorem quotient_principal_cut_length (I : Ideal A) (x : A) :
    Module.length A (A ⧸ (I ⊔ Ideal.span {x})) =
      Module.length (A ⧸ I) ((A ⧸ I) ⧸ Ideal.span {Ideal.Quotient.mk I x}) := by
  have hmap : (Ideal.span {x}).map (Ideal.Quotient.mk I) =
      Ideal.span {Ideal.Quotient.mk I x} := by
    simp only [Ideal.map_span, Set.image_singleton]
  exact (quotient_cut_length I (Ideal.span {x})).trans
    (Submodule.quotEquivOfEq _ _ hmap).length_eq
theorem quotient_prime_cut_length (I P : Ideal A) (hIP : I ≤ P) (x : A) :
    Module.length A (A ⧸ (P ⊔ Ideal.span {x})) =
      Module.length (A ⧸ I) ((A ⧸ I) ⧸
        (P.map (Ideal.Quotient.mk I) ⊔ Ideal.span {Ideal.Quotient.mk I x})) := by
  have hleft : I ⊔ (P ⊔ Ideal.span {x}) = P ⊔ Ideal.span {x} :=
    sup_eq_right.mpr (hIP.trans le_sup_left)
  have hright : (P ⊔ Ideal.span {x}).map (Ideal.Quotient.mk I) =
      P.map (Ideal.Quotient.mk I) ⊔ Ideal.span {Ideal.Quotient.mk I x} := by
    simp only [Ideal.map_sup, Ideal.map_span, Set.image_singleton]
  calc
    Module.length A (A ⧸ (P ⊔ Ideal.span {x})) =
        Module.length A (A ⧸ (I ⊔ (P ⊔ Ideal.span {x}))) :=
      (Submodule.quotEquivOfEq _ _ hleft).length_eq.symm
    _ = Module.length (A ⧸ I) ((A ⧸ I) ⧸
        (P ⊔ Ideal.span {x}).map (Ideal.Quotient.mk I)) :=
      quotient_cut_length I (P ⊔ Ideal.span {x})
    _ = Module.length (A ⧸ I) ((A ⧸ I) ⧸
        (P.map (Ideal.Quotient.mk I) ⊔ Ideal.span {Ideal.Quotient.mk I x})) :=
      (Submodule.quotEquivOfEq _ _ hright).length_eq
public noncomputable def quotientMinimalPrimesEquiv (I : Ideal A) :
    minimalPrimes (A ⧸ I) ≃ I.minimalPrimes := by
  classical
  let f : minimalPrimes (A ⧸ I) → I.minimalPrimes := fun Q =>
    ⟨Q.val.comap (Ideal.Quotient.mk I), by
      rw [I.minimalPrimes_eq_comap]
      exact ⟨Q.val, Q.property, rfl⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro Q R h
    apply Subtype.ext
    apply Ideal.comap_injective_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    exact congrArg Subtype.val h
  · intro P
    have hmem : P.val ∈ Ideal.comap (Ideal.Quotient.mk I) '' minimalPrimes (A ⧸ I) :=
      Eq.mp (congrArg (fun S : Set (Ideal A) => P.val ∈ S) I.minimalPrimes_eq_comap) P.property
    obtain ⟨Q, hQ, hQP⟩ := hmem
    exact ⟨⟨Q, hQ⟩, Subtype.ext hQP⟩
@[simp] theorem quotientMinimalPrimesEquiv_apply (I : Ideal A)
    (Q : minimalPrimes (A ⧸ I)) :
    (quotientMinimalPrimesEquiv I Q).val = Q.val.comap (Ideal.Quotient.mk I) := rfl
theorem quotient_minimal_local_length (I : Ideal A)
    (Q : minimalPrimes (A ⧸ I)) :
    (letI : (quotientMinimalPrimesEquiv I Q).val.IsPrime :=
       (quotientMinimalPrimesEquiv I Q).property.1.1
     Module.length (Localization.AtPrime (quotientMinimalPrimesEquiv I Q).val)
       (Localization.AtPrime (quotientMinimalPrimesEquiv I Q).val ⧸
        I.map (algebraMap A (Localization.AtPrime (quotientMinimalPrimesEquiv I Q).val)))) =
    (letI : Q.val.IsPrime := Q.property.1.1
     Module.length (Localization.AtPrime Q.val)
       (Localization.AtPrime Q.val ⧸ (⊥ : Ideal (A ⧸ I)).map
        (algebraMap (A ⧸ I) (Localization.AtPrime Q.val)))) := by
  let P := (quotientMinimalPrimesEquiv I Q).val
  let : P.IsPrime := (quotientMinimalPrimesEquiv I Q).property.1.1
  let : Q.val.IsPrime := Q.property.1.1
  have hIP : I ≤ P := (quotientMinimalPrimesEquiv I Q).property.1.2
  have hmap : PiExponentSiegel.W23.quotientParameterPrime I P hIP = Q.val := by
    exact Ideal.map_comap_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective Q.val
  have hlocal := PiExponentSiegel.W23.quotient_localized_length_eq_explicit I P hIP
  have hprime :
      (⟨PiExponentSiegel.W23.quotientParameterPrime I P hIP,
        PiExponentSiegel.W23.quotientParameterPrime_isPrime I P hIP⟩ : PrimeSpectrum (A ⧸ I)) =
      ⟨Q.val, Q.property.1.1⟩ := PrimeSpectrum.ext hmap
  have hlength := congrArg (fun p : PrimeSpectrum (A ⧸ I) =>
    Module.length (Localization.AtPrime p.asIdeal) (Localization.AtPrime p.asIdeal)) hprime
  refine (hlocal.trans hlength).trans ?_
  rw [Ideal.map_bot]
  exact ((⊥ : Submodule (Localization.AtPrime Q.val) (Localization.AtPrime Q.val)).quotEquivOfEqBot
    rfl).length_eq.symm
end PiExponentJets.W28.LocalIntersection
end OAI
end

-- === MOD 269: OAI.NumberTheory.PiExponent.LocalAlgebra.LocalIntersectionFormula ===
section
namespace OAI
namespace PiExponentJets.W28.LocalIntersection
open scoped BigOperators
variable {A : Type*} [CommRing A] [IsNoetherianRing A]
theorem minimalPrimeCutSum_quotient (I : Ideal A) (x : A) :
    minimalPrimeCutSum I x =
      minimalPrimeCutSum (⊥ : Ideal (A ⧸ I)) (Ideal.Quotient.mk I x) := by
  classical
  let : Fintype I.minimalPrimes :=
    (I.finite_minimalPrimes_of_isNoetherianRing A).fintype
  let : Fintype (minimalPrimes (A ⧸ I)) :=
    ((⊥ : Ideal (A ⧸ I)).finite_minimalPrimes_of_isNoetherianRing (A ⧸ I)).fintype
  symm
  unfold minimalPrimeCutSum
  apply Fintype.sum_equiv (quotientMinimalPrimesEquiv I)
  intro Q
  let P := (quotientMinimalPrimesEquiv I Q).val
  let : P.IsPrime := (quotientMinimalPrimesEquiv I Q).property.1.1
  let : Q.val.IsPrime := Q.property.1.1
  have hIP : I ≤ P := (quotientMinimalPrimesEquiv I Q).property.1.2
  have hmap : P.map (Ideal.Quotient.mk I) = Q.val :=
    Ideal.map_comap_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective Q.val
  have hc := quotient_prime_cut_length I P hIP x
  rw [hmap] at hc
  exact congrArg₂ HMul.hMul (quotient_minimal_local_length I Q).symm hc.symm
omit [IsNoetherianRing A] in
theorem quotient_parameter_mem_nonZeroDivisors (I : Ideal A) (x : A)
    (hregular : Function.Injective (quotientMul I x)) :
    Ideal.Quotient.mk I x ∈ nonZeroDivisors (A ⧸ I) := by
  apply mem_nonZeroDivisors_iff_left.mpr
  intro y hy
  apply hregular
  change x • y = x • (0 : A ⧸ I)
  rw [smul_zero, Algebra.smul_def]
  exact hy
theorem local_onecut_length [IsLocalRing A]
    (I : Ideal A) (x : A) (hdim : ringKrullDim (A ⧸ I) = 1)
    (hregular : Function.Injective (quotientMul I x)) :
    Module.length A (A ⧸ (I ⊔ Ideal.span {x})) = minimalPrimeCutSum I x := by
  have hnot : ¬ Subsingleton (A ⧸ I) := by
    intro hsub
    let := hsub
    have hbot : ringKrullDim (A ⧸ I) = ⊥ := ringKrullDim_eq_bot_of_subsingleton
    rw [hdim] at hbot
    exact WithBot.one_ne_bot hbot
  let : Nontrivial (A ⧸ I) := not_subsingleton_iff_nontrivial.mp hnot
  let : IsLocalRing (A ⧸ I) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  let : Ring.KrullDimLE 1 (A ⧸ I) := Ring.krullDimLE_iff.mpr hdim.le
  calc
    Module.length A (A ⧸ (I ⊔ Ideal.span {x})) =
        Module.length (A ⧸ I) ((A ⧸ I) ⧸ Ideal.span {Ideal.Quotient.mk I x}) :=
      quotient_principal_cut_length I x
    _ = minimalPrimeCutSum (⊥ : Ideal (A ⧸ I)) (Ideal.Quotient.mk I x) :=
      regular_ring_onecut_length _ (quotient_parameter_mem_nonZeroDivisors I x hregular)
    _ = minimalPrimeCutSum I x := (minimalPrimeCutSum_quotient I x).symm
theorem localOneCutLengthStatement_proved [IsLocalRing A] :
    LocalOneCutLengthStatement A := by
  intro I x hdim hregular _hprimary _hradical
  exact local_onecut_length I x hdim hregular
end PiExponentJets.W28.LocalIntersection
end OAI
end

-- === MOD 270: OAI.NumberTheory.PiExponent.LocalAlgebra.LocalPrimeTower ===
section
namespace OAI
namespace PiExponentJets.W22
variable {A : Type*} [CommRing A]
public noncomputable def localPrimeTowerEquiv
    (Q : Ideal A) [Q.IsPrime] (p : Ideal (Localization.AtPrime Q)) [p.IsPrime] :
    Localization.AtPrime (p.comap (algebraMap A (Localization.AtPrime Q))) ≃ₐ[A]
      Localization.AtPrime p :=
  IsLocalization.localizationLocalizationAtPrimeIsoLocalization Q.primeCompl p
@[simp] theorem localPrimeTowerEquiv_algebraMap
    (Q : Ideal A) [Q.IsPrime] (p : Ideal (Localization.AtPrime Q)) [p.IsPrime] (a : A) :
    localPrimeTowerEquiv Q p
      (algebraMap A (Localization.AtPrime (p.comap (algebraMap A (Localization.AtPrime Q)))) a) =
      algebraMap A (Localization.AtPrime p) a :=
  (localPrimeTowerEquiv Q p).commutes a
theorem localPrimeTower_map_ideal
    (Q : Ideal A) [Q.IsPrime] (p : Ideal (Localization.AtPrime Q)) [p.IsPrime] (I : Ideal A) :
    (I.map (algebraMap A (Localization.AtPrime Q))).map
      (algebraMap (Localization.AtPrime Q) (Localization.AtPrime p)) =
    (I.map (algebraMap A
      (Localization.AtPrime (p.comap (algebraMap A (Localization.AtPrime Q)))))).map
        (localPrimeTowerEquiv Q p).toRingEquiv.toRingHom := by
  have he : (localPrimeTowerEquiv Q p).toRingEquiv.toRingHom.comp
      (algebraMap A (Localization.AtPrime (p.comap (algebraMap A (Localization.AtPrime Q))))) =
      algebraMap A (Localization.AtPrime p) := by
    ext a
    exact localPrimeTowerEquiv_algebraMap Q p a
  rw [Ideal.map_map, Ideal.map_map, he,
    ← IsScalarTower.algebraMap_eq A (Localization.AtPrime Q) (Localization.AtPrime p)]
theorem localPrimeTower_quotient_length
    (Q : Ideal A) [Q.IsPrime] (p : Ideal (Localization.AtPrime Q)) [p.IsPrime] (I : Ideal A) :
    Module.length (Localization.AtPrime (p.comap (algebraMap A (Localization.AtPrime Q))))
      (Localization.AtPrime (p.comap (algebraMap A (Localization.AtPrime Q))) ⧸
        I.map (algebraMap A
          (Localization.AtPrime (p.comap (algebraMap A (Localization.AtPrime Q)))))) =
    Module.length (Localization.AtPrime p)
      (Localization.AtPrime p ⧸ (I.map (algebraMap A (Localization.AtPrime Q))).map
        (algebraMap (Localization.AtPrime Q) (Localization.AtPrime p))) :=
  quotient_length_eq_of_ringEquiv (localPrimeTowerEquiv Q p).toRingEquiv _ _
    (localPrimeTower_map_ideal Q p I)
end PiExponentJets.W22
end OAI
end

-- === MOD 271: OAI.NumberTheory.PiExponent.LocalAlgebra.LocalizedMinimalPrimeFamily ===
section
namespace OAI
namespace PiExponentJets.W22
variable {A : Type*} [CommRing A]
public def MinimalParentsBelow (I Q : Ideal A) := {P : Ideal A // P ∈ I.minimalPrimes ∧ P ≤ Q}
public noncomputable instance minimalParentsBelow_fintype [IsNoetherianRing A] (I Q : Ideal A) :
    Fintype (MinimalParentsBelow I Q) := by
  have hfinite : {P : Ideal A | P ∈ I.minimalPrimes ∧ P ≤ Q}.Finite :=
    (I.finite_minimalPrimes_of_isNoetherianRing A).subset (fun _ h => h.1)
  exact hfinite.fintype
public instance {I Q : Ideal A} (P : MinimalParentsBelow I Q) : P.val.IsPrime := P.property.1.1.1
public noncomputable def localizedMinimalPrimesEquiv (I Q : Ideal A) [Q.IsPrime] :
    (I.map (algebraMap A (Localization.AtPrime Q))).minimalPrimes ≃ MinimalParentsBelow I Q := by
  classical
  let L := Localization.AtPrime Q
  let e := IsLocalization.AtPrime.orderIsoOfPrime L Q
  let f : (I.map (algebraMap A L)).minimalPrimes → MinimalParentsBelow I Q := fun p =>
    ⟨p.val.comap (algebraMap A L), by
      have hmin : p.val.comap (algebraMap A L) ∈ I.minimalPrimes :=
        (Set.ext_iff.mp (IsLocalization.minimalPrimes_map Q.primeCompl L I) p.val).mp p.property
      exact ⟨hmin, (e ⟨p.val, p.property.1.1⟩).property.2⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro p q h
    apply Subtype.ext
    apply (IsLocalization.orderEmbedding Q.primeCompl L).injective
    exact congrArg Subtype.val h
  · intro P
    let p := e.symm ⟨P.val, P.property.1.1.1, P.property.2⟩
    have heq : p.val.comap (algebraMap A L) = P.val :=
      congrArg Subtype.val (e.apply_symm_apply ⟨P.val, P.property.1.1.1, P.property.2⟩)
    have hp : p.val ∈ (I.map (algebraMap A L)).minimalPrimes := by
      rw [IsLocalization.minimalPrimes_map Q.primeCompl L I]
      change p.val.comap (algebraMap A L) ∈ I.minimalPrimes
      rw [heq]
      exact P.property.1
    exact ⟨⟨p.val, hp⟩, Subtype.ext heq⟩
@[simp] theorem localizedMinimalPrimesEquiv_apply
    (I Q : Ideal A) [Q.IsPrime]
    (p : (I.map (algebraMap A (Localization.AtPrime Q))).minimalPrimes) :
    (localizedMinimalPrimesEquiv I Q p).val =
      p.val.comap (algebraMap A (Localization.AtPrime Q)) := rfl
end PiExponentJets.W22
end OAI
end

-- === MOD 272: OAI.NumberTheory.PiExponent.LocalAlgebra.LocalizedOneCutPropagation ===
section
namespace OAI
namespace PiExponentJets.W22
open PiExponentJets.W28.LocalIntersection
open scoped BigOperators Classical
variable {A : Type*} [CommRing A] [IsNoetherianRing A]
public noncomputable def globalParentCutSum (I Q : Ideal A) [Q.IsPrime] (x : A) : ℕ∞ :=
  ∑ P : MinimalParentsBelow I Q,
    Module.length (Localization.AtPrime P.val)
      (Localization.AtPrime P.val ⧸ I.map (algebraMap A (Localization.AtPrime P.val))) *
    Module.length (Localization.AtPrime Q)
      (Localization.AtPrime Q ⧸ (P.val ⊔ Ideal.span {x}).map
        (algebraMap A (Localization.AtPrime Q)))
omit [IsNoetherianRing A] in
theorem localization_map_cut (I Q : Ideal A) [Q.IsPrime] (x : A) :
    (I ⊔ Ideal.span {x}).map (algebraMap A (Localization.AtPrime Q)) =
      I.map (algebraMap A (Localization.AtPrime Q)) ⊔
        Ideal.span {algebraMap A (Localization.AtPrime Q) x} := by
  rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton]
theorem minimalPrimeCutSum_localization (I Q : Ideal A) [Q.IsPrime] (x : A) :
    minimalPrimeCutSum (I.map (algebraMap A (Localization.AtPrime Q)))
      (algebraMap A (Localization.AtPrime Q) x) = globalParentCutSum I Q x := by
  classical
  let : Fintype (I.map (algebraMap A (Localization.AtPrime Q))).minimalPrimes :=
    ((I.map (algebraMap A (Localization.AtPrime Q))).finite_minimalPrimes_of_isNoetherianRing
      (Localization.AtPrime Q)).fintype
  unfold minimalPrimeCutSum globalParentCutSum
  apply Fintype.sum_equiv (localizedMinimalPrimesEquiv I Q)
  intro p
  let : p.val.IsPrime := p.property.1.1
  have htower := localPrimeTower_quotient_length Q p.val I
  have hcut :
      ((p.val.comap (algebraMap A (Localization.AtPrime Q))) ⊔ Ideal.span {x}).map
        (algebraMap A (Localization.AtPrime Q)) =
      p.val ⊔ Ideal.span {algebraMap A (Localization.AtPrime Q) x} := by
    rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton,
      IsLocalization.map_under Q.primeCompl (Localization.AtPrime Q) p.val]
  have hcutlen := congrArg
    (fun K : Ideal (Localization.AtPrime Q) =>
      Module.length (Localization.AtPrime Q) (Localization.AtPrime Q ⧸ K)) hcut
  exact congrArg₂ HMul.hMul htower.symm hcutlen.symm
theorem localized_onecut_parent_recurrence
    (I Q : Ideal A) [Q.IsPrime] (x : A)
    (hdim : ringKrullDim (Localization.AtPrime Q ⧸
      I.map (algebraMap A (Localization.AtPrime Q))) = 1)
    (hregular : Function.Injective
      (quotientMul (I.map (algebraMap A (Localization.AtPrime Q)))
        (algebraMap A (Localization.AtPrime Q) x))) :
    Module.length (Localization.AtPrime Q)
      (Localization.AtPrime Q ⧸ (I ⊔ Ideal.span {x}).map
        (algebraMap A (Localization.AtPrime Q))) = globalParentCutSum I Q x := by
  rw [localization_map_cut]
  exact (local_onecut_length _ _ hdim hregular).trans
    (minimalPrimeCutSum_localization I Q x)
end PiExponentJets.W22
end OAI
end

-- === MOD 273: OAI.NumberTheory.PiExponent.LocalAlgebra.NaturalMultiplicityPropagation ===
section
namespace OAI
namespace PiExponentJets.W22
open scoped BigOperators Classical
noncomputable local instance {σ R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
theorem minimal_cut_of_intermediate_parent
    {A : Type*} [CommRing A] (I P Q : Ideal A) (x : A)
    (hQ : Q ∈ (I ⊔ Ideal.span {x}).minimalPrimes) (hIP : I ≤ P) (hPQ : P ≤ Q) :
    Q ∈ (P ⊔ Ideal.span {x}).minimalPrimes := by
  refine ⟨⟨hQ.1.1, sup_le hPQ (le_sup_right.trans hQ.1.2)⟩, ?_⟩
  intro K hK hKQ
  exact hQ.2 ⟨hK.1, (sup_le_sup hIP le_rfl).trans hK.2⟩ hKQ
universe u
variable {k σ : Type u} [Field k] [Fintype σ]
omit [Fintype σ] in
theorem cut_ideal_homogeneous
    (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    {d : ℕ} (x : MvPolynomial σ k) (hx : x.IsHomogeneous d) :
    (I ⊔ Ideal.span {x}).IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k) := by
  simpa only [sup_comm] using primeCut_isHomogeneous I hI x hx
theorem natural_local_onecut_recurrence
    (I Q : Ideal (MvPolynomial σ k)) [Q.IsPrime]
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    {d : ℕ} (x : MvPolynomial σ k) (hx : x.IsHomogeneous d)
    (hQ : Q ∈ (I ⊔ Ideal.span {x}).minimalPrimes)
    (hdim : ringKrullDim (Localization.AtPrime Q ⧸
      I.map (algebraMap (MvPolynomial σ k) (Localization.AtPrime Q))) = 1)
    (hregular : Function.Injective
      (W28.LocalIntersection.quotientMul
        (I.map (algebraMap (MvPolynomial σ k) (Localization.AtPrime Q)))
        (algebraMap (MvPolynomial σ k) (Localization.AtPrime Q) x))) :
    actualLocalLength (I ⊔ Ideal.span {x}) Q =
      ∑ P : MinimalParentsBelow I Q, actualLocalLength I P.val *
        actualLocalLength (P.val ⊔ Ideal.span {x}) Q := by
  have hrec := localized_onecut_parent_recurrence I Q x hdim hregular
  have hsum : globalParentCutSum I Q x =
      ((∑ P : MinimalParentsBelow I Q, actualLocalLength I P.val *
        actualLocalLength (P.val ⊔ Ideal.span {x}) Q : ℕ) : ℕ∞) := by
    unfold globalParentCutSum
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro P _
    have hP := PiExponentSiegel.W17.ConeLocalLength.minimalPrime_isHomogeneous
      I P.val hI P.property.1
    have hQP := minimal_cut_of_intermediate_parent I P.val Q x hQ
      P.property.1.1.2 P.property.2
    rw [actualLocalLength_spec I P.val hI P.property.1,
      actualLocalLength_spec (P.val ⊔ Ideal.span {x}) Q
        (cut_ideal_homogeneous P.val hP x hx) hQP, Nat.cast_mul]
  rw [actualLocalLength_spec (I ⊔ Ideal.span {x}) Q
    (cut_ideal_homogeneous I hI x hx) hQ, hsum] at hrec
  exact_mod_cast hrec
public noncomputable def parentChildIncidenceEquiv
    (I T : Ideal (MvPolynomial σ k)) (x : MvPolynomial σ k) :
    (Σ Q : RetainedMinimalPrime (I ⊔ Ideal.span {x}) T, MinimalParentsBelow I Q.val) ≃
      (Σ P : RetainedMinimalPrime I T,
        {Q : RetainedMinimalPrime (I ⊔ Ideal.span {x}) T // P.val ≤ Q.val}) where
  toFun z := ⟨⟨z.2.val, z.2.property.1, z.2.property.2.trans z.1.property.2⟩,
    z.1, z.2.property.2⟩
  invFun z := ⟨z.2.val, z.1.val, z.1.property.1, z.2.property⟩
  left_inv := by rintro ⟨Q,P⟩; rfl
  right_inv := by rintro ⟨P,Q⟩; rfl
end PiExponentJets.W22
end OAI
end

-- === MOD 274: OAI.NumberTheory.PiExponent.LocalAlgebra.MultiplicityCycles ===
section
namespace OAI
namespace PiExponentJets.W22
open scoped BigOperators Classical
noncomputable local instance {σ R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
universe u
variable {k σ : Type u} [Field k] [Fintype σ]
public noncomputable def actualMultiplicityCycle
    (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (T : Ideal (MvPolynomial σ k)) (v : σ) (hv : MvPolynomial.X v ∉ T) :
    RetainedPrimeCycle.{u,u,u} k σ where
  Index := RetainedMinimalPrime I T
  finiteIndex := inferInstance
  component := RetainedMinimalPrime.toComponent hI v hv
  coefficient := fun P => actualLocalLength I P.val
theorem actualMultiplicityCycle_coefficient
    (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (T : Ideal (MvPolynomial σ k)) (v : σ) (hv : MvPolynomial.X v ∉ T)
    (P : RetainedMinimalPrime I T) :
    (actualMultiplicityCycle I hI T v hv).coefficientAt
      (RetainedMinimalPrime.toComponent hI v hv P) = actualLocalLength I P.val := by
  unfold RetainedPrimeCycle.coefficientAt
  change (∑ Q : RetainedMinimalPrime I T,
    if RetainedMinimalPrime.toComponent hI v hv Q = RetainedMinimalPrime.toComponent hI v hv P
      then actualLocalLength I Q.val else 0) = _
  rw [Finset.sum_eq_single P]
  · exact if_pos rfl
  · intro Q _ hQP
    exact if_neg (fun heq => hQP (RetainedMinimalPrime.toComponent_injective hI v hv heq))
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ P))
theorem actualMultiplicityCycle_cut_expansion
    (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    {d : ℕ} (x : MvPolynomial σ k) (hx : x.IsHomogeneous d)
    (T : Ideal (MvPolynomial σ k)) (v : σ) (hv : MvPolynomial.X v ∉ T)
    (hdim : ∀ Q : RetainedMinimalPrime (I ⊔ Ideal.span {x}) T,
      ringKrullDim (Localization.AtPrime Q.val ⧸
        I.map (algebraMap (MvPolynomial σ k) (Localization.AtPrime Q.val))) = 1)
    (hregular : ∀ Q : RetainedMinimalPrime (I ⊔ Ideal.span {x}) T,
      Function.Injective (W28.LocalIntersection.quotientMul
        (I.map (algebraMap (MvPolynomial σ k) (Localization.AtPrime Q.val)))
        (algebraMap (MvPolynomial σ k) (Localization.AtPrime Q.val) x))) :
    (actualMultiplicityCycle (I ⊔ Ideal.span {x}) (cut_ideal_homogeneous I hI x hx) T v hv).degree =
      ∑ P : RetainedMinimalPrime I T, (actualLocalLength I P.val : ℚ) *
        ∑ Q : {Q : RetainedMinimalPrime (I ⊔ Ideal.span {x}) T // P.val ≤ Q.val},
          (actualLocalLength (P.val ⊔ Ideal.span {x}) Q.val.val : ℚ) *
          (RetainedMinimalPrime.toComponent (cut_ideal_homogeneous I hI x hx) v hv Q.val).hilbertDegree := by
  let D := actualMultiplicityCycle (I ⊔ Ideal.span {x}) (cut_ideal_homogeneous I hI x hx) T v hv
  have hrec (Q : RetainedMinimalPrime (I ⊔ Ideal.span {x}) T) :=
    natural_local_onecut_recurrence I Q.val hI x hx Q.property.1 (hdim Q) (hregular Q)
  calc
    D.degree = ∑ Q : RetainedMinimalPrime (I ⊔ Ideal.span {x}) T,
        ∑ P : MinimalParentsBelow I Q.val,
          (actualLocalLength I P.val : ℚ) *
            (actualLocalLength (P.val ⊔ Ideal.span {x}) Q.val : ℚ) *
              (D.component Q).hilbertDegree := by
      unfold RetainedPrimeCycle.degree
      apply Finset.sum_congr rfl
      intro Q _
      let : Q.val.IsPrime := Q.property.1.1.1
      change (actualLocalLength (I ⊔ Ideal.span {x}) Q.val : ℚ) * (D.component Q).hilbertDegree = _
      rw [hrec Q, Nat.cast_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro P _
      rw [Nat.cast_mul]
    _ = ∑ z : (Σ Q : RetainedMinimalPrime (I ⊔ Ideal.span {x}) T,
        MinimalParentsBelow I Q.val),
          (actualLocalLength I z.2.val : ℚ) *
            (actualLocalLength (z.2.val ⊔ Ideal.span {x}) z.1.val : ℚ) *
              (D.component z.1).hilbertDegree := by rw [Fintype.sum_sigma]
    _ = ∑ z : (Σ P : RetainedMinimalPrime I T,
        {Q : RetainedMinimalPrime (I ⊔ Ideal.span {x}) T // P.val ≤ Q.val}),
          (actualLocalLength I z.1.val : ℚ) *
            (actualLocalLength (z.1.val ⊔ Ideal.span {x}) z.2.val.val : ℚ) *
              (D.component z.2.val).hilbertDegree := by
      apply Fintype.sum_equiv (parentChildIncidenceEquiv I T x)
      intro z
      rfl
    _ = _ := by
      rw [Fintype.sum_sigma]
      simp only [Finset.mul_sum, mul_assoc, D, actualMultiplicityCycle]
theorem actualMultiplicityCycle_parent_budget
    (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (x : MvPolynomial σ k) (d : ℕ) (hd : 0 < d) (hx : x.IsHomogeneous d)
    (T : Ideal (MvPolynomial σ k)) (v : σ) (hv : MvPolynomial.X v ∉ T)
    (havoid : ∀ P : RetainedMinimalPrime I T, x ∉ P.val)
    (s : ℕ) (hparent : ∀ P : RetainedMinimalPrime I T,
      (actualHP P.val (RetainedMinimalPrime.toComponent hI v hv P).homogeneous).natDegree = s+1)
    (P : RetainedMinimalPrime I T) :
    (∑ Q : {Q : RetainedMinimalPrime (I ⊔ Ideal.span {x}) T // P.val ≤ Q.val},
      (actualLocalLength (P.val ⊔ Ideal.span {x}) Q.val.val : ℚ) *
        (RetainedMinimalPrime.toComponent (cut_ideal_homogeneous I hI x hx) v hv Q.val).hilbertDegree) ≤
      (d : ℚ) * (RetainedMinimalPrime.toComponent hI v hv P).hilbertDegree := by
  let C := actualMultiplicityCycle I hI T v hv
  let Qs := {Q : RetainedMinimalPrime (I ⊔ Ideal.span {x}) T // P.val ≤ Q.val}
  let Q : Qs → Ideal (MvPolynomial σ k) := fun q => q.val.val
  let E : Qs → ProjectiveComponent k σ := fun q =>
    RetainedMinimalPrime.toComponent (cut_ideal_homogeneous I hI x hx) v hv q.val
  have hQmin : ∀ q : Qs, Q q ∈ (Ideal.span {x} ⊔ P.val).minimalPrimes := by
    intro q
    simpa only [sup_comm] using minimal_cut_of_intermediate_parent I P.val q.val.val x
      q.val.property.1 P.property.1.1.2 q.property
  have hQdegree : ∀ q : Qs, (actualHP (Q q) (E q).homogeneous).natDegree = s := by
    intro q
    have hdim := RetainedPrimeCycle.retainedChild_dimension C x havoid s hparent T P
      ⟨Q q, hQmin q, q.val.property.2⟩
    exact actualHP_natDegree_of_prime_dimension (Q q) (E q).homogeneous
      (E q).coordinate (E q).coordinate_not_mem s hdim
  have hinj : Function.Injective Q := by
    intro q r h
    exact Subtype.ext (Subtype.ext h)
  have hb := prime_cut_component_budget P.val (C.component P).homogeneous x hx
    (havoid P) hd s (hparent P) Q hinj (fun q => (E q).homogeneous) hQmin
    (fun q => (E q).coordinate) (fun q => (E q).coordinate_not_mem) hQdegree
  change (∑ q : Qs,
    (actualLocalLength (P.val ⊔ Ideal.span {x}) (Q q) : ℚ) *
      actualMultiplicity (Q q) (E q).homogeneous
        (actualHP (Q q) (E q).homogeneous).natDegree) ≤
    (d : ℚ) * actualMultiplicity P.val (C.component P).homogeneous
      (actualHP P.val (C.component P).homogeneous).natDegree
  simp only [hQdegree, hparent]
  simpa only [sup_comm] using hb
theorem actualMultiplicityCycle_cut_degree_le
    (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (x : MvPolynomial σ k) (d : ℕ) (hd : 0 < d) (hx : x.IsHomogeneous d)
    (T : Ideal (MvPolynomial σ k)) (v : σ) (hv : MvPolynomial.X v ∉ T)
    (havoid : ∀ P : RetainedMinimalPrime I T, x ∉ P.val)
    (s : ℕ) (hparent : ∀ P : RetainedMinimalPrime I T,
      (actualHP P.val (RetainedMinimalPrime.toComponent hI v hv P).homogeneous).natDegree = s+1)
    (hdim : ∀ Q : RetainedMinimalPrime (I ⊔ Ideal.span {x}) T,
      ringKrullDim (Localization.AtPrime Q.val ⧸
        I.map (algebraMap (MvPolynomial σ k) (Localization.AtPrime Q.val))) = 1)
    (hregular : ∀ Q : RetainedMinimalPrime (I ⊔ Ideal.span {x}) T,
      Function.Injective (W28.LocalIntersection.quotientMul
        (I.map (algebraMap (MvPolynomial σ k) (Localization.AtPrime Q.val)))
        (algebraMap (MvPolynomial σ k) (Localization.AtPrime Q.val) x))) :
    (actualMultiplicityCycle (I ⊔ Ideal.span {x}) (cut_ideal_homogeneous I hI x hx) T v hv).degree ≤
      (d : ℚ) * (actualMultiplicityCycle I hI T v hv).degree := by
  rw [actualMultiplicityCycle_cut_expansion I hI x hx T v hv hdim hregular]
  calc
    _ ≤ ∑ P : RetainedMinimalPrime I T, (actualLocalLength I P.val : ℚ) *
        ((d : ℚ) * (RetainedMinimalPrime.toComponent hI v hv P).hilbertDegree) := by
      apply Finset.sum_le_sum
      intro P _
      exact mul_le_mul_of_nonneg_left
        (actualMultiplicityCycle_parent_budget I hI x d hd hx T v hv havoid s hparent P)
        (Nat.cast_nonneg _)
    _ = _ := by
      rw [RetainedPrimeCycle.degree, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro P _
      dsimp only [actualMultiplicityCycle]
      ring
end PiExponentJets.W22
end OAI
end

-- === MOD 275: OAI.NumberTheory.PiExponent.LocalAlgebra.RegularCutHistory ===
section
namespace OAI
namespace PiExponentJets.W22
open scoped BigOperators Classical
noncomputable local instance {σ R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
universe u
variable {k σ : Type u} [Field k] [Fintype σ]
public abbrev HomogeneousPolynomialIdeal (k σ : Type u) [Field k] :=
  {I : Ideal (MvPolynomial σ k) // I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)}
public noncomputable def zeroHomogeneousIdeal : HomogeneousPolynomialIdeal k σ :=
  ⟨⊥, Ideal.IsHomogeneous.bot (MvPolynomial.homogeneousSubmodule σ k)⟩
public structure RegularPrefixCut
    (T : Ideal (MvPolynomial σ k)) (v : σ) (hv : MvPolynomial.X v ∉ T)
    (S : HomogeneousPolynomialIdeal k σ) where
  polynomial : MvPolynomial σ k
  polynomialDegree : ℕ
  positiveDegree : 0 < polynomialDegree
  homogeneous : polynomial.IsHomogeneous polynomialDegree
  avoidsParent : ∀ P : RetainedMinimalPrime S.val T, polynomial ∉ P.val
  dimensionIndex : ℕ
  parentDegree : ∀ P : RetainedMinimalPrime S.val T,
    (actualHP P.val (RetainedMinimalPrime.toComponent S.property v hv P).homogeneous).natDegree =
      dimensionIndex+1
  localDimension : ∀ Q : RetainedMinimalPrime (S.val ⊔ Ideal.span {polynomial}) T,
    ringKrullDim (Localization.AtPrime Q.val ⧸
      S.val.map (algebraMap (MvPolynomial σ k) (Localization.AtPrime Q.val))) = 1
  regularAtChild : ∀ Q : RetainedMinimalPrime (S.val ⊔ Ideal.span {polynomial}) T,
    Function.Injective (W28.LocalIntersection.quotientMul
      (S.val.map (algebraMap (MvPolynomial σ k) (Localization.AtPrime Q.val)))
      (algebraMap (MvPolynomial σ k) (Localization.AtPrime Q.val) polynomial))
namespace RegularPrefixCut
variable {T : Ideal (MvPolynomial σ k)} {v : σ} {hv : MvPolynomial.X v ∉ T}
  {S : HomogeneousPolynomialIdeal k σ}
public noncomputable def next (F : RegularPrefixCut T v hv S) : HomogeneousPolynomialIdeal k σ :=
  ⟨S.val ⊔ Ideal.span {F.polynomial}, cut_ideal_homogeneous S.val S.property F.polynomial F.homogeneous⟩
theorem degree_step (F : RegularPrefixCut T v hv S) :
    (actualMultiplicityCycle F.next.val F.next.property T v hv).degree ≤
      (F.polynomialDegree : ℚ) * (actualMultiplicityCycle S.val S.property T v hv).degree :=
  actualMultiplicityCycle_cut_degree_le S.val S.property F.polynomial F.polynomialDegree
    F.positiveDegree F.homogeneous T v hv F.avoidsParent F.dimensionIndex F.parentDegree
    F.localDimension F.regularAtChild
end RegularPrefixCut
public inductive ActualRegularCutHistory
    (T : Ideal (MvPolynomial σ k)) (v : σ) (hv : MvPolynomial.X v ∉ T)
    (S₀ : HomogeneousPolynomialIdeal k σ) : HomogeneousPolynomialIdeal k σ → ℕ → Prop
  | nil : ActualRegularCutHistory T v hv S₀ S₀ 1
  | step {S : HomogeneousPolynomialIdeal k σ} {e : ℕ}
      (previous : ActualRegularCutHistory T v hv S₀ S e)
      (F : RegularPrefixCut T v hv S) :
      ActualRegularCutHistory T v hv S₀ F.next (e * F.polynomialDegree)
theorem ActualRegularCutHistory.degree_bound
    {T : Ideal (MvPolynomial σ k)} {v : σ} {hv : MvPolynomial.X v ∉ T}
    {S₀ S : HomogeneousPolynomialIdeal k σ} {e : ℕ}
    (h : ActualRegularCutHistory T v hv S₀ S e) :
    (actualMultiplicityCycle S.val S.property T v hv).degree ≤
      (e : ℚ) * (actualMultiplicityCycle S₀.val S₀.property T v hv).degree := by
  induction h with
  | nil => simp
  | @step S e previous F ih =>
    calc
      _ ≤ (F.polynomialDegree : ℚ) *
          (actualMultiplicityCycle S.val S.property T v hv).degree := F.degree_step
      _ ≤ (F.polynomialDegree : ℚ) * ((e : ℚ) *
          (actualMultiplicityCycle S₀.val S₀.property T v hv).degree) :=
        mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg _)
      _ = _ := by rw [Nat.cast_mul]; ring
theorem actualMultiplicityCycle_zero_degree
    (T : Ideal (MvPolynomial σ k)) (v : σ) (hv : MvPolynomial.X v ∉ T) :
    (actualMultiplicityCycle (⊥ : Ideal (MvPolynomial σ k))
      (Ideal.IsHomogeneous.bot (MvPolynomial.homogeneousSubmodule σ k)) T v hv).degree = 1 := by
  let hbot := Ideal.IsHomogeneous.bot (MvPolynomial.homogeneousSubmodule σ k)
  have hminimal : (⊥ : Ideal (MvPolynomial σ k)) ∈ (⊥ : Ideal (MvPolynomial σ k)).minimalPrimes :=
    ⟨⟨inferInstance, le_rfl⟩, fun _ _ _ => bot_le⟩
  let B : RetainedMinimalPrime (⊥ : Ideal (MvPolynomial σ k)) T := ⟨⊥, hminimal, bot_le⟩
  have hevery (P : RetainedMinimalPrime (⊥ : Ideal (MvPolynomial σ k)) T) : P = B := by
    apply Subtype.ext
    exact le_antisymm (P.property.1.2 ⟨inferInstance, le_rfl⟩ bot_le) bot_le
  have hlength : actualLocalLength (⊥ : Ideal (MvPolynomial σ k)) ⊥ = 1 := by
    unfold actualLocalLength
    rw [localized_prime_factor_length_one]
    exact ENat.toNat_natCast 1
  let degrees : Fin ([] : List (MvPolynomial σ k)).length → ℕ := fun i => Fin.elim0 i
  have hhom : ∀ i : Fin ([] : List (MvPolynomial σ k)).length,
      ([] : List (MvPolynomial σ k))[i].IsHomogeneous (degrees i) := fun i => Fin.elim0 i
  have hreg := RingTheory.Sequence.IsRegular.nil (MvPolynomial σ k) (MvPolynomial σ k)
  have hlen : ([] : List (MvPolynomial σ k)).length < Fintype.card σ :=
    Fintype.card_pos_iff.mpr ⟨v⟩
  have hnilhom : (Ideal.ofList ([] : List (MvPolynomial σ k))).IsHomogeneous
      (MvPolynomial.homogeneousSubmodule σ k) := by simpa only [Ideal.ofList_nil] using hbot
  have hdegree : actualMultiplicity (⊥ : Ideal (MvPolynomial σ k)) hbot
      (actualHP ⊥ hbot).natDegree = 1 := by
    simpa only [Ideal.ofList_nil, List.length_nil, Finset.range_zero, Finset.prod_empty,
      Nat.cast_one] using actualMultiplicity_regular_sequence [] degrees hhom hreg hlen hnilhom
  unfold RetainedPrimeCycle.degree
  change (∑ P : RetainedMinimalPrime (⊥ : Ideal (MvPolynomial σ k)) T,
    (actualLocalLength (⊥ : Ideal (MvPolynomial σ k)) P.val : ℚ) *
      (RetainedMinimalPrime.toComponent hbot v hv P).hilbertDegree) = 1
  rw [Finset.sum_eq_single B]
  · change (actualLocalLength (⊥ : Ideal (MvPolynomial σ k)) ⊥ : ℚ) *
      actualMultiplicity (⊥ : Ideal (MvPolynomial σ k)) hbot (actualHP ⊥ hbot).natDegree = 1
    rw [hlength, Nat.cast_one, hdegree, one_mul]
  · intro P _ hne
    exact False.elim (hne (hevery P))
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ B))
theorem ActualRegularCutHistory.local_length_bound
    {T : Ideal (MvPolynomial σ k)} {v : σ} {hv : MvPolynomial.X v ∉ T}
    {S : HomogeneousPolynomialIdeal k σ} {e : ℕ}
    (h : ActualRegularCutHistory T v hv (zeroHomogeneousIdeal (k := k) (σ := σ)) S e)
    (Q : RetainedMinimalPrime S.val T) :
    Module.length (Localization.AtPrime Q.val)
      (Localization.AtPrime Q.val ⧸ S.val.map
        (algebraMap (MvPolynomial σ k) (Localization.AtPrime Q.val))) ≤ (e : ℕ∞) := by
  let C := actualMultiplicityCycle S.val S.property T v hv
  have hc := C.coefficientAt_le_degree (RetainedMinimalPrime.toComponent S.property v hv Q)
  rw [actualMultiplicityCycle_coefficient S.val S.property T v hv Q] at hc
  have hd := h.degree_bound
  dsimp only [zeroHomogeneousIdeal] at hd
  rw [actualMultiplicityCycle_zero_degree T v hv, mul_one] at hd
  have hn : actualLocalLength S.val Q.val ≤ e := by exact_mod_cast hc.trans hd
  rw [actualLocalLength_spec S.val Q.val S.property Q.property.1]
  exact_mod_cast hn
end PiExponentJets.W22
end OAI
end

-- === MOD 276: OAI.NumberTheory.PiExponent.Polynomials.HomogeneousListHistory ===
section
namespace OAI
namespace PiExponentJets.W22
open PiExponentJets.W64
open scoped BigOperators Classical
noncomputable local instance {σ R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
universe u
variable {k σ : Type u} [Field k]
public noncomputable def homogeneousListPrefix
    (gs : List (MvPolynomial σ k)) (degrees : Fin gs.length → ℕ)
    (hhom : ∀ i : Fin gs.length, gs[i].IsHomogeneous (degrees i)) (j : ℕ) :
    HomogeneousPolynomialIdeal k σ :=
  ⟨Ideal.ofList (gs.take j), PiExponentSiegel.W20.prefixIdeal_homogeneous gs degrees hhom j⟩
theorem homogeneousListPrefix_succ
    (gs : List (MvPolynomial σ k)) (degrees : Fin gs.length → ℕ)
    (hhom : ∀ i : Fin gs.length, gs[i].IsHomogeneous (degrees i))
    (j : ℕ) (hj : j < gs.length) :
    (homogeneousListPrefix gs degrees hhom (j+1)).val =
      (homogeneousListPrefix gs degrees hhom j).val ⊔ Ideal.span {gs[j]} := by
  simpa only [homogeneousListPrefix, Fin.getElem_fin, sup_comm] using
    PiExponentSiegel.W20.prefixIdeal_succ gs ⟨j,hj⟩
theorem local_regular_list_avoids_parent
    (T : Ideal (MvPolynomial σ k)) [T.IsPrime]
    (gs : List (MvPolynomial σ k))
    (hreg : RingTheory.Sequence.IsRegular (Localization.AtPrime T)
      (gs.map (algebraMap (MvPolynomial σ k) (Localization.AtPrime T))))
    (j : ℕ) (hj : j < gs.length)
    (P : Ideal (MvPolynomial σ k))
    (hP : P ∈ (Ideal.ofList (gs.take j)).minimalPrimes) (hPT : P ≤ T) : gs[j] ∉ P := by
  have hregular : IsSMulRegular
      (Localization.AtPrime T ⧸ (Ideal.ofList (gs.take j)).map
        (algebraMap (MvPolynomial σ k) (Localization.AtPrime T)))
      (algebraMap (MvPolynomial σ k) (Localization.AtPrime T) gs[j]) :=
    W16.regularPrefix_quotientMul_injective T T le_rfl gs hreg j hj
  exact PiExponentSiegel.W17.IsolatedIntersection.local_regular_avoids_retained_minimalPrime
    (Ideal.ofList (gs.take j)) T hP hPT hregular
variable [Fintype σ]
theorem actualHP_zero_natDegree
    (v : σ) (hbot : (⊥ : Ideal (MvPolynomial σ k)).IsHomogeneous
      (MvPolynomial.homogeneousSubmodule σ k)) :
    (actualHP ⊥ hbot).natDegree = Fintype.card σ - 1 := by
  let degrees : Fin ([] : List (MvPolynomial σ k)).length → ℕ := fun i => Fin.elim0 i
  have hhom : ∀ i : Fin ([] : List (MvPolynomial σ k)).length,
      ([] : List (MvPolynomial σ k))[i].IsHomogeneous (degrees i) := fun i => Fin.elim0 i
  have hreg := RingTheory.Sequence.IsRegular.nil (MvPolynomial σ k) (MvPolynomial σ k)
  have hlen : ([] : List (MvPolynomial σ k)).length < Fintype.card σ :=
    Fintype.card_pos_iff.mpr ⟨v⟩
  have hnil : (Ideal.ofList ([] : List (MvPolynomial σ k))).IsHomogeneous
      (MvPolynomial.homogeneousSubmodule σ k) := by simpa only [Ideal.ofList_nil] using hbot
  simpa only [Ideal.ofList_nil, List.length_nil, Nat.sub_zero] using
    actualHP_regular_sequence_natDegree [] degrees hhom hreg hlen hnil
theorem homogeneous_prefix_hilbert_degree
    (T : Ideal (MvPolynomial σ k)) [T.IsPrime] (v : σ) (hv : MvPolynomial.X v ∉ T)
    (gs : List (MvPolynomial σ k)) (degrees : Fin gs.length → ℕ)
    (hhom : ∀ i : Fin gs.length, gs[i].IsHomogeneous (degrees i))
    (hreg : RingTheory.Sequence.IsRegular (Localization.AtPrime T)
      (gs.map (algebraMap (MvPolynomial σ k) (Localization.AtPrime T))))
    (hlen : gs.length < Fintype.card σ) (j : ℕ) (hj : j ≤ gs.length) :
    ∀ P : RetainedMinimalPrime (homogeneousListPrefix gs degrees hhom j).val T,
      (actualHP P.val (RetainedMinimalPrime.toComponent
        (homogeneousListPrefix gs degrees hhom j).property v hv P).homogeneous).natDegree =
          Fintype.card σ - j - 1 := by
  induction j with
  | zero =>
    intro P
    have hPbot : P.val ∈ (⊥ : Ideal (MvPolynomial σ k)).minimalPrimes := by
      simpa only [homogeneousListPrefix, List.take_zero, Ideal.ofList_nil] using P.property.1
    have heq : P.val = ⊥ := le_antisymm (hPbot.2 ⟨inferInstance,le_rfl⟩ bot_le) bot_le
    have hbot := Ideal.IsHomogeneous.bot (MvPolynomial.homogeneousSubmodule σ k)
    exact (congrArg Polynomial.natDegree (actualHP_congr _ hbot heq)).trans
      (by simpa only [Nat.sub_zero] using actualHP_zero_natDegree v hbot)
  | succ j ih =>
    intro Q
    have hjlt : j < gs.length := by omega
    have hprev := ih (by omega)
    let S := homogeneousListPrefix gs degrees hhom j
    let C := actualMultiplicityCycle S.val S.property T v hv
    let s := Fintype.card σ - j - 2
    have hparent : ∀ P : RetainedMinimalPrime S.val T,
        (actualHP P.val (C.component P).homogeneous).natDegree = s+1 := by
      intro P
      rw [hprev P]
      dsimp [s]
      omega
    have havoid : ∀ P : RetainedMinimalPrime S.val T, gs[j] ∉ P.val := fun P =>
      local_regular_list_avoids_parent T gs hreg j hjlt P.val P.property.1 P.property.2
    have hQcut : Q.val ∈ (S.val ⊔ Ideal.span {gs[j]}).minimalPrimes := by
      have heq := homogeneousListPrefix_succ gs degrees hhom j hjlt
      simpa only [heq] using Q.property.1
    obtain ⟨P, hP, hPQ⟩ := Ideal.exists_minimalPrimes_le (le_sup_left.trans hQcut.1.2)
    let P' : RetainedMinimalPrime S.val T := ⟨P,hP,hPQ.trans Q.property.2⟩
    have hQP : Q.val ∈ (Ideal.span {gs[j]} ⊔ P).minimalPrimes := by
      simpa only [sup_comm] using minimal_cut_of_intermediate_parent S.val P Q.val gs[j]
        hQcut hP.1.2 hPQ
    have hdim := RetainedPrimeCycle.retainedChild_dimension C gs[j] havoid s hparent T P'
      ⟨Q.val,hQP,Q.property.2⟩
    have hdeg := actualHP_natDegree_of_prime_dimension Q.val
      (RetainedMinimalPrime.toComponent
        (homogeneousListPrefix gs degrees hhom (j+1)).property v hv Q).homogeneous
      v (fun hx => hv (Q.property.2 hx)) s hdim
    have hs : s = Fintype.card σ - (j+1) - 1 := by dsimp [s]; omega
    exact hs ▸ hdeg
theorem homogeneous_list_actual_history
    (T : Ideal (MvPolynomial σ k)) [T.IsPrime] (v : σ) (hv : MvPolynomial.X v ∉ T)
    (gs : List (MvPolynomial σ k)) (degrees : Fin gs.length → ℕ)
    (hhom : ∀ i : Fin gs.length, gs[i].IsHomogeneous (degrees i))
    (hreg : RingTheory.Sequence.IsRegular (Localization.AtPrime T)
      (gs.map (algebraMap (MvPolynomial σ k) (Localization.AtPrime T))))
    (hlen : gs.length < Fintype.card σ) (j : ℕ) (hj : j ≤ gs.length) :
    ActualRegularCutHistory T v hv (zeroHomogeneousIdeal (k := k) (σ := σ))
      (homogeneousListPrefix gs degrees hhom j)
      (∏ i ∈ Finset.range j, degreeAt degrees i) := by
  induction j with
  | zero =>
    have hzero : homogeneousListPrefix gs degrees hhom 0 = zeroHomogeneousIdeal := by
      apply Subtype.ext
      simp only [homogeneousListPrefix, zeroHomogeneousIdeal, List.take_zero, Ideal.ofList_nil]
    rw [hzero]
    simpa only [Finset.range_zero, Finset.prod_empty] using
      (ActualRegularCutHistory.nil (T := T) (v := v) (hv := hv)
        (S₀ := zeroHomogeneousIdeal (k := k) (σ := σ)))
  | succ j ih =>
    have hjlt : j < gs.length := by omega
    let S := homogeneousListPrefix gs degrees hhom j
    let F : RegularPrefixCut T v hv S :=
      { polynomial := gs[j]
        polynomialDegree := degrees ⟨j,hjlt⟩
        positiveDegree := homogeneous_degrees_pos_of_local_regular T gs degrees hhom hreg ⟨j,hjlt⟩
        homogeneous := by simpa only [Fin.getElem_fin] using hhom ⟨j,hjlt⟩
        avoidsParent := fun P =>
          local_regular_list_avoids_parent T gs hreg j hjlt P.val P.property.1 P.property.2
        dimensionIndex := Fintype.card σ - j - 2
        parentDegree := by
          intro P
          rw [homogeneous_prefix_hilbert_degree T v hv gs degrees hhom hreg hlen j (by omega) P]
          omega
        localDimension := fun Q => W29.regularPrefix_local_cut_dimension_one T Q.val Q.property.2
          gs hreg j hjlt Q.property.1
        regularAtChild := fun Q => W16.regularPrefix_quotientMul_injective T Q.val Q.property.2
          gs hreg j hjlt }
    have hnext : F.next = homogeneousListPrefix gs degrees hhom (j+1) := by
      apply Subtype.ext
      exact (homogeneousListPrefix_succ gs degrees hhom j hjlt).symm
    have hs := ActualRegularCutHistory.step (ih (by omega)) F
    rw [hnext] at hs
    simpa only [Finset.prod_range_succ, degreeAt, dif_pos hjlt] using hs
theorem homogeneous_local_regular_bezout
    (T : Ideal (MvPolynomial σ k)) [T.IsPrime] (v : σ) (hv : MvPolynomial.X v ∉ T)
    (gs : List (MvPolynomial σ k)) (degrees : Fin gs.length → ℕ)
    (hhom : ∀ i : Fin gs.length, gs[i].IsHomogeneous (degrees i))
    (hreg : RingTheory.Sequence.IsRegular (Localization.AtPrime T)
      (gs.map (algebraMap (MvPolynomial σ k) (Localization.AtPrime T))))
    (hlen : gs.length < Fintype.card σ)
    (hT : T ∈ (Ideal.ofList gs).minimalPrimes) :
    Module.length (Localization.AtPrime T)
      (Localization.AtPrime T ⧸ (Ideal.ofList gs).map
        (algebraMap (MvPolynomial σ k) (Localization.AtPrime T))) ≤
      ((∏ i ∈ Finset.range gs.length, degreeAt degrees i : ℕ) : ℕ∞) := by
  have hh := homogeneous_list_actual_history T v hv gs degrees hhom hreg hlen gs.length le_rfl
  have hT' : T ∈ (homogeneousListPrefix gs degrees hhom gs.length).val.minimalPrimes := by
    simpa only [homogeneousListPrefix, List.take_length] using hT
  have hbound := hh.local_length_bound (⟨T,hT',le_rfl⟩ :
    RetainedMinimalPrime (homogeneousListPrefix gs degrees hhom gs.length).val T)
  change Module.length (Localization.AtPrime T)
    (Localization.AtPrime T ⧸ (Ideal.ofList (gs.take gs.length)).map
      (algebraMap (MvPolynomial σ k) (Localization.AtPrime T))) ≤
      ((∏ i ∈ Finset.range gs.length, degreeAt degrees i : ℕ) : ℕ∞) at hbound
  have hlength := congrArg
    (fun js : List (MvPolynomial σ k) =>
      Module.length (Localization.AtPrime T)
        (Localization.AtPrime T ⧸ (Ideal.ofList js).map
          (algebraMap (MvPolynomial σ k) (Localization.AtPrime T))))
    (List.take_length (l := gs))
  exact hlength.symm.le.trans hbound
end PiExponentJets.W22
end OAI
end

-- === MOD 277: OAI.NumberTheory.PiExponent.LocalAlgebra.AffineLocalRegularBezout ===
section
namespace OAI
namespace PiExponentJets.W22
open PiExponentJets.W64
open PiExponentSiegel.W17.ConeLocalLength
open scoped BigOperators Classical
theorem span_range_list_get {R : Type*} [CommSemiring R] (gs : List R) :
    Ideal.span (Set.range gs.get) = Ideal.ofList gs := by
  congr 1
  ext x
  exact List.mem_iff_get.symm
theorem span_range_map_list_get {R S : Type*} [CommSemiring S]
    (gs : List R) (f : R → S) :
    Ideal.span (Set.range (fun i => f (gs.get i))) = Ideal.ofList (gs.map f) := by
  congr 1
  ext x
  change (∃ i, f (gs.get i) = x) ↔ x ∈ gs.map f
  constructor
  · rintro ⟨i,rfl⟩
    exact List.mem_map.mpr ⟨gs.get i,List.mem_iff_get.mpr ⟨i,rfl⟩,rfl⟩
  · intro hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
    exact ⟨i,rfl⟩
theorem finiteLength_localized_minimal_quotient
    {R : Type*} [CommRing R] [IsNoetherianRing R]
    (I P : Ideal R) [P.IsPrime] (hP : P ∈ I.minimalPrimes) :
    IsFiniteLength (Localization.AtPrime P)
      (Localization.AtPrime P ⧸ I.map (algebraMap R (Localization.AtPrime P))) := by
  let L := Localization.AtPrime P
  let J := I.map (algebraMap R L)
  have hrad : J.radical = IsLocalRing.maximalIdeal L :=
    localized_radical_eq_maximal_of_mem_minimalPrimes I P hP
  let : J.radical.IsPrime := by rw [hrad]; infer_instance
  have hmin : IsLocalRing.maximalIdeal L ∈ J.minimalPrimes := by
    rw [← hrad]
    exact radical_mem_minimalPrimes J
  let : IsArtinianRing (L ⧸ J) :=
    IsLocalRing.quotient_artinian_of_mem_minimalPrimes_of_isLocalRing J hmin
  apply Module.length_ne_top_iff.mp
  rw [Module.length_eq_of_surjective (M := L ⧸ J)
    (show Function.Surjective (algebraMap L (L ⧸ J)) from Ideal.Quotient.mk_surjective)]
  exact Module.length_ne_top
theorem affine_local_regular_list_bezout
    {k : Type} [Field k] (n : ℕ)
    (P : Ideal (MvPolynomial (Fin n) k)) [P.IsPrime]
    (gs : List (MvPolynomial (Fin n) k)) (D : ℕ)
    (hdegree : ∀ g ∈ gs, g.totalDegree ≤ D)
    (hreg : RingTheory.Sequence.IsRegular (Localization.AtPrime P)
      (gs.map (algebraMap (MvPolynomial (Fin n) k) (Localization.AtPrime P))))
    (hlen : gs.length ≤ n) (hP : P ∈ (Ideal.ofList gs).minimalPrimes) :
    Module.length (Localization.AtPrime P)
      (Localization.AtPrime P ⧸ (Ideal.ofList gs).map
        (algebraMap (MvPolynomial (Fin n) k) (Localization.AtPrime P))) ≤
      ((D ^ gs.length : ℕ) : ℕ∞) := by
  let hs := gs.map homogenize
  let degrees : Fin hs.length → ℕ := fun i =>
    (gs[i.val]'(by simpa only [hs,List.length_map] using i.isLt)).totalDegree
  have hhom : ∀ i : Fin hs.length, hs[i].IsHomogeneous (degrees i) := by
    intro i
    simpa only [hs, List.getElem_map, Fin.getElem_fin, degrees] using
      homogenize_isHomogeneous (gs[i.val]'(by simpa only [hs,List.length_map] using i.isLt))
  have hconeReg := homogenized_list_regular_at_cone k (Fin n) P gs hreg
  have hget : P ∈ (Ideal.span (Set.range gs.get)).minimalPrimes := by
    simpa only [span_range_list_get] using hP
  have hconeMin := conePrime_minimal_over_homogenized k (Fin n) P gs.get hget
  rw [span_range_map_list_get] at hconeMin
  have hconeLen : hs.length < Fintype.card (Option (Fin n)) := by
    simp only [hs,List.length_map,Fintype.card_option,Fintype.card_fin]
    omega
  have hbound := homogeneous_local_regular_bezout (conePrime k (Fin n) P) none
    (homogenizing_coordinate_not_mem_conePrime k (Fin n) P)
    hs degrees hhom hconeReg hconeLen hconeMin
  have hfinite := finiteLength_localized_minimal_quotient
    (Ideal.span (Set.range gs.get)) P hget
  have hlength := homogenized_cone_local_length_eq k (Fin n) P gs.get hfinite
  rw [span_range_list_get, span_range_map_list_get] at hlength
  have hprod : (∏ i ∈ Finset.range hs.length, degreeAt degrees i) ≤ D ^ gs.length := by
    calc
      _ ≤ ∏ _i ∈ Finset.range hs.length, D := by
        apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
        intro i hi
        have hi' : i < hs.length := Finset.mem_range.mp hi
        simp only [degreeAt,dif_pos hi',degrees]
        exact hdegree _ (List.getElem_mem _)
      _ = D ^ gs.length := by simp only [Finset.prod_const,Finset.card_range,hs,List.length_map]
  calc
    _ = Module.length (Localization.AtPrime (conePrime k (Fin n) P))
      (Localization.AtPrime (conePrime k (Fin n) P) ⧸ (Ideal.ofList hs).map
        (algebraMap (MvPolynomial (Option (Fin n)) k)
          (Localization.AtPrime (conePrime k (Fin n) P)))) := hlength.symm
    _ ≤ ((∏ i ∈ Finset.range hs.length, degreeAt degrees i : ℕ) : ℕ∞) := hbound
    _ ≤ _ := by exact_mod_cast hprod
end PiExponentJets.W22
end OAI
end

-- === MOD 278: OAI.NumberTheory.PiExponent.LocalAlgebra.ParameterCombinations ===
section
namespace OAI
namespace PiExponentJets.W22
open scoped BigOperators
variable {k σ ι : Type*} [CommRing k]
public noncomputable def parameterCombination (s : Finset ι) (c : ι → k)
    (f : ι → MvPolynomial σ k) : MvPolynomial σ k :=
  ∑ i ∈ s, MvPolynomial.C (c i) * f i
theorem parameterCombination_totalDegree_le (s : Finset ι) (c : ι → k)
    (f : ι → MvPolynomial σ k) {d : ℕ}
    (hf : ∀ i ∈ s, (f i).totalDegree ≤ d) :
    (parameterCombination s c f).totalDegree ≤ d := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i hi
  calc
    (MvPolynomial.C (c i) * f i).totalDegree ≤
        (MvPolynomial.C (c i) : MvPolynomial σ k).totalDegree + (f i).totalDegree :=
      MvPolynomial.totalDegree_mul _ _
    _ = (f i).totalDegree := by rw [MvPolynomial.totalDegree_C, zero_add]
    _ ≤ d := hf i hi
theorem parameterCombination_mem (s : Finset ι) (c : ι → k)
    (f : ι → MvPolynomial σ k) (J : Ideal (MvPolynomial σ k))
    (hf : ∀ i ∈ s, f i ∈ J) : parameterCombination s c f ∈ J := by
  apply J.sum_mem
  intro i hi
  exact J.mul_mem_left _ (hf i hi)
theorem parameterCandidates_span_le {κ : Type*} (s : Finset ι) (c : κ → ι → k)
    (f : ι → MvPolynomial σ k) (J : Ideal (MvPolynomial σ k))
    (hf : ∀ i ∈ s, f i ∈ J) :
    Ideal.span (Set.range (fun j => parameterCombination s (c j) f)) ≤ J := by
  apply Ideal.span_le.mpr
  rintro p ⟨j, rfl⟩
  exact parameterCombination_mem s (c j) f J hf
end PiExponentJets.W22
end OAI
end

-- === MOD 279: OAI.NumberTheory.PiExponent.LocalAlgebra.FinsuppCandidates ===
section
namespace OAI
namespace PiExponentJets.W22
variable {k σ ι : Type*} [CommRing k]
theorem linearCombination_eq_parameterCombination (f : ι → MvPolynomial σ k) (c : ι →₀ k) :
    Finsupp.linearCombination k f c = parameterCombination c.support c f := by
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, parameterCombination,
    MvPolynomial.C_mul']
theorem linearCombination_totalDegree_le (f : ι → MvPolynomial σ k) (c : ι →₀ k)
    {d : ℕ} (hf : ∀ i, (f i).totalDegree ≤ d) :
    (Finsupp.linearCombination k f c).totalDegree ≤ d := by
  rw [linearCombination_eq_parameterCombination]
  exact parameterCombination_totalDegree_le c.support c f (fun i _ => hf i)
theorem linearCombination_mem_ideal (f : ι → MvPolynomial σ k) (c : ι →₀ k)
    (J : Ideal (MvPolynomial σ k)) (hf : ∀ i, f i ∈ J) :
    Finsupp.linearCombination k f c ∈ J := by
  rw [linearCombination_eq_parameterCombination]
  exact parameterCombination_mem c.support c f J (fun i _ => hf i)
end PiExponentJets.W22
end OAI
end

-- === MOD 280: OAI.NumberTheory.PiExponent.LocalAlgebra.RegularParameterAvoidance ===
section
namespace OAI
noncomputable section
open IsLocalRing RingTheory.Sequence
namespace PiExponentSiegel.W58
variable {R : Type*} [CommRing R] [IsNoetherianRing R]
theorem isSMulRegular_of_avoids_associatedPrimes
    (M : Type*) [AddCommGroup M] [Module R M] (x : R)
    (hx : ∀ P : Ideal R, IsAssociatedPrime P M → x ∉ P) :
    IsSMulRegular M x := by
  apply IsSMulRegular.of_right_eq_zero_of_smul
  intro y hy
  by_contra hne
  have hzero : x ∈ {r : R | ∃ z : M, z ≠ 0 ∧ r • z = 0} := ⟨y, hne, hy⟩
  rw [← biUnion_associatedPrimes_eq_zero_divisors R M] at hzero
  obtain ⟨P, hP, hxP⟩ := Set.mem_iUnion₂.mp hzero
  exact hx P hP hxP
variable [IsLocalRing R]
omit [IsNoetherianRing R] in
theorem regular_append_singleton_of_quotient_smulRegular
    (rs : List R) (hreg : IsRegular R rs) (x : R)
    (hx : x ∈ maximalIdeal R)
    (hregular : IsSMulRegular (R ⧸ Ideal.ofList rs) x) :
    IsRegular R (rs ++ [x]) := by
  apply (IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal
    (M := R) (rs := rs ++ [x]) ?_).mpr
  · apply (isWeaklyRegular_append_iff R rs [x]).mpr
    refine ⟨hreg.toIsWeaklyRegular, ?_⟩
    have heq : (Ideal.ofList rs • (⊤ : Submodule R R)) = Ideal.ofList rs :=
      (Ideal.ofList rs).mul_top
    rw [heq, isWeaklyRegular_singleton_iff]
    exact hregular
  · intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact (le_maximalIdeal (PiExponentSiegel.W20.regular_sequence_ideal_ne_top rs hreg))
        (Ideal.subset_span hy)
    · have heq : y = x := List.mem_singleton.mp hy
      simpa only [heq] using hx
variable {k J : Type*} [Field k] [Infinite k] [Algebra k R]
theorem exists_constant_regular_extension
    (generators : J → R)
    (hrad : (Ideal.span (Set.range generators)).radical = maximalIdeal R)
    (rs : List R) (hreg : IsRegular R rs)
    (hnot : ¬ IsAssociatedPrime (maximalIdeal R) (R ⧸ Ideal.ofList rs)) :
    ∃ c : J →₀ k,
      Finsupp.linearCombination k generators c ∈ Ideal.span (Set.range generators) ∧
      IsRegular R (rs ++ [Finsupp.linearCombination k generators c]) := by
  classical
  let ass := associatedPrimes R (R ⧸ Ideal.ofList rs)
  let : Fintype ass := (associatedPrimes.finite R (R ⧸ Ideal.ofList rs)).fintype
  have hbelow (P : ass) : P.val < maximalIdeal R := by
    refine lt_iff_le_and_ne.mpr ⟨le_maximalIdeal P.property.isPrime.ne_top, ?_⟩
    intro heq
    exact hnot (heq ▸ P.property)
  obtain ⟨c, hc⟩ := PiExponentSiegel.W20.exists_linearCombination_avoiding_primes_below_radical
    (K := k) generators (maximalIdeal R) hrad (fun P : ass => P.val)
    (fun P => P.property.isPrime) hbelow
  have hlin : Finsupp.linearCombination k generators c ∈
      Submodule.span k (Set.range generators) := by
    rw [← Finsupp.range_linearCombination]
    exact ⟨c, rfl⟩
  have hspan : Submodule.span k (Set.range generators) ≤
      (Ideal.span (Set.range generators)).restrictScalars k := by
    apply Submodule.span_le.mpr
    exact fun _ h => Ideal.subset_span h
  have hin : Finsupp.linearCombination k generators c ∈
      Ideal.span (Set.range generators) := hspan hlin
  refine ⟨c, hin, regular_append_singleton_of_quotient_smulRegular rs hreg _ ?_ ?_⟩
  · rw [← hrad]
    exact Ideal.le_radical hin
  · apply isSMulRegular_of_avoids_associatedPrimes
    intro P hP
    exact hc ⟨P, hP⟩
end PiExponentSiegel.W58
end
end OAI
end

-- === MOD 281: OAI.NumberTheory.PiExponent.LocalAlgebra.RegularParameterSelection2 ===
section
namespace OAI
noncomputable section
open IsLocalRing RingTheory.Sequence
namespace PiExponentSiegel.W58
variable {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
theorem regular_full_length_radical_eq_maximalIdeal (rs : List R)
    (hreg : IsRegular R rs) (hdim : ringKrullDim R = rs.length) :
    (Ideal.ofList rs).radical = maximalIdeal R := by
  let I := Ideal.ofList rs
  have hproper : I ≠ ⊤ := PiExponentSiegel.W20.regular_sequence_ideal_ne_top rs hreg
  let : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hproper
  let : IsLocalRing (R ⧸ I) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  let : IsLocalHom (Ideal.Quotient.mk I) :=
    IsLocalHom.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have hzero : ringKrullDim (R ⧸ I) = 0 := by
    apply (ENat.WithBot.add_natCast_cancel (c := rs.length)).mp
    simpa only [zero_add, hdim] using
      ringKrullDim_add_length_eq_ringKrullDim_of_isRegular rs hreg
  let : Ring.KrullDimLE 0 (R ⧸ I) :=
    ringKrullDimZero_iff_ringKrullDim_eq_zero.mpr hzero
  have hnil := Ring.KrullDimLE.radical_eq_maximalIdeal
    (⊥ : Ideal (R ⧸ I)) bot_ne_top
  have hc := congrArg (Ideal.comap (Ideal.Quotient.mk I)) hnil
  rw [Ideal.comap_radical, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
    IsLocalRing.maximalIdeal_comap] at hc
  exact hc
variable {k J : Type*} [Field k] [Infinite k] [Algebra k R]
omit [IsNoetherianRing R] [IsLocalRing R] [Infinite k] in
theorem constant_linearCombination_mem_ideal (generators : J → R) (c : J →₀ k) :
    Finsupp.linearCombination k generators c ∈ Ideal.span (Set.range generators) := by
  have hspan : Submodule.span k (Set.range generators) ≤
      (Ideal.span (Set.range generators)).restrictScalars k :=
    Submodule.span_le.mpr (fun _ h => Ideal.subset_span h)
  apply hspan
  rw [← Finsupp.range_linearCombination]
  exact ⟨c, rfl⟩
theorem exists_constant_regular_parameters_of_no_maximal_associated
    (generators : J → R)
    (hrad : (Ideal.span (Set.range generators)).radical = maximalIdeal R)
    (h : ℕ) (hdim : ringKrullDim R = h)
    (hnot : ∀ rs : List R, IsRegular R rs → rs.length < h →
      ¬ IsAssociatedPrime (maximalIdeal R) (R ⧸ Ideal.ofList rs)) :
    ∃ cs : List (J →₀ k), cs.length = h ∧
      IsRegular R (cs.map (Finsupp.linearCombination k generators)) ∧
      Ideal.ofList (cs.map (Finsupp.linearCombination k generators)) ≤
        Ideal.span (Set.range generators) ∧
      (Ideal.ofList (cs.map (Finsupp.linearCombination k generators))).radical =
        maximalIdeal R := by
  have build : ∀ t : ℕ, t ≤ h → ∃ cs : List (J →₀ k), cs.length = t ∧
      IsRegular R (cs.map (Finsupp.linearCombination k generators)) := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨[], rfl, IsRegular.nil R R⟩
    | succ t ih =>
      intro ht
      obtain ⟨cs, hlen, hreg⟩ := ih (Nat.le_trans (Nat.le_succ t) ht)
      have hshort : (cs.map (Finsupp.linearCombination k generators)).length < h := by
        simpa only [List.length_map, hlen] using (Nat.lt_of_succ_le ht)
      obtain ⟨c, _, hc⟩ := exists_constant_regular_extension (k := k) generators hrad _ hreg
        (hnot _ hreg hshort)
      refine ⟨cs ++ [c], by simp [hlen], ?_⟩
      simpa only [List.map_append, List.map_cons, List.map_nil] using hc
  obtain ⟨cs, hlen, hreg⟩ := build h le_rfl
  refine ⟨cs, hlen, hreg, ?_, regular_full_length_radical_eq_maximalIdeal _ hreg ?_⟩
  · apply Ideal.span_le.mpr
    intro x hx
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
    exact constant_linearCombination_mem_ideal generators c
  · simpa only [List.length_map, hlen] using hdim
end PiExponentSiegel.W58
end
end OAI
end

-- === MOD 282: OAI.NumberTheory.PiExponent.LocalAlgebra.FiniteFreeResolutionExt ===
section
namespace OAI
noncomputable section
universe w v u
namespace PiExponentSiegelAux.W31
open Module
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open HomologicalComplex
section General
variable {C : Type u} [Category.{v} C] [Abelian C]
public def projectiveResolutionOfExact (P : ChainComplex C ℕ) (M : C)
    (ε : P.X 0 ⟶ M) (hε : P.d 1 0 ≫ ε = 0)
    (hzero : (ShortComplex.mk (P.d 1 0) ε hε).Exact)
    (hepi : Epi ε) (hexact : ∀ n : ℕ, P.ExactAt (n + 1))
    (hproj : ∀ n : ℕ, CategoryTheory.Projective (P.X n)) :
    CategoryTheory.ProjectiveResolution M where
  complex := P
  projective := hproj
  π := (ChainComplex.toSingle₀Equiv P M).symm ⟨ε, hε⟩
  quasiIso := ⟨fun n => by
    cases n with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff,
        ShortComplex.quasiIso_iff_of_zeros' _ (by simp; rfl) (by simp; rfl)
          (by simp; rfl)]
      simpa [ChainComplex.toSingle₀Equiv] using! And.intro hzero hepi
    | succ n =>
      rw [quasiIsoAt_iff_exactAt' (hL := ChainComplex.exactAt_succ_single_obj ..)]
      exact hexact n⟩
theorem projectiveResolutionOfExact_complex (P : ChainComplex C ℕ) (M : C)
    (ε : P.X 0 ⟶ M) (hε : P.d 1 0 ≫ ε = 0)
    (hzero : (ShortComplex.mk (P.d 1 0) ε hε).Exact)
    (hepi : Epi ε) (hexact : ∀ n : ℕ, P.ExactAt (n + 1))
    (hproj : ∀ n : ℕ, CategoryTheory.Projective (P.X n)) :
    (projectiveResolutionOfExact P M ε hε hzero hepi hexact hproj).complex = P := rfl
variable [HasExt.{w} C]
public def resolutionExtAddEquiv (M Y : C) (P : ProjectiveResolution M) (n : ℕ) :
    Ext M Y n ≃+
      CochainComplex.HomComplex.CohomologyClass P.cochainComplex
        ((CochainComplex.singleFunctor C 0).obj Y) n :=
  P.extAddEquivCohomologyClass
theorem ext_subsingleton_iff_cocycles_are_boundaries
    (M Y : C) (P : ProjectiveResolution M) (n : ℕ) :
    Subsingleton (Ext M Y (n + 1)) ↔
      ∀ (f : P.complex.X (n + 1) ⟶ Y),
        P.complex.d (n + 2) (n + 1) ≫ f = 0 →
        ∃ g : P.complex.X n ⟶ Y, P.complex.d (n + 1) n ≫ g = f := by
  constructor
  · intro h f hf
    exact (P.extMk_eq_zero_iff f (n + 2) rfl hf n rfl).mp
      (h.elim _ 0)
  · intro h
    apply subsingleton_of_forall_eq 0
    intro e
    obtain ⟨f, hf, rfl⟩ := P.extMk_surjective e (n + 2) rfl
    exact (P.extMk_eq_zero_iff f (n + 2) rfl hf n rfl).mpr (h f hf)
theorem ext_subsingleton_of_isZero_resolution_term
    (M Y : C) (P : ProjectiveResolution M) (n : ℕ)
    (hterm : IsZero (P.complex.X n)) : Subsingleton (Ext M Y n) := by
  apply subsingleton_of_forall_eq 0
  intro e
  obtain ⟨f, hf, rfl⟩ := P.extMk_surjective e (n + 1) rfl
  have hfzero : f = 0 := hterm.eq_of_src f 0
  subst f
  exact P.extMk_zero (n + 1) rfl
end General
variable {R : Type u} [CommRing R]
theorem module_exactAt_succ_of_range_eq_ker (P : ChainComplex (ModuleCat.{u} R) ℕ)
    (n : ℕ)
    (h : LinearMap.range (P.d (n + 2) (n + 1)).hom =
      LinearMap.ker (P.d (n + 1) n).hom) : P.ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp)]
  rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
  exact h
public def finiteFreeResolutionOfExact (P : ChainComplex (ModuleCat.{u} R) ℕ)
    (M : ModuleCat.{u} R) (ε : P.X 0 ⟶ M) (hε : P.d 1 0 ≫ ε = 0)
    (hzero : LinearMap.range (P.d 1 0).hom = LinearMap.ker ε.hom)
    (hepi : Function.Surjective ε.hom)
    (hexact : ∀ n : ℕ, LinearMap.range (P.d (n + 2) (n + 1)).hom =
      LinearMap.ker (P.d (n + 1) n).hom)
    (rank : ℕ → ℕ) (basis : ∀ n : ℕ, Basis (Fin (rank n)) R (P.X n)) :
    ProjectiveResolution M :=
  projectiveResolutionOfExact P M ε hε
    ((ShortComplex.moduleCat_exact_iff_range_eq_ker _).mpr hzero)
    ((ModuleCat.epi_iff_surjective ε).mpr hepi)
    (fun n => module_exactAt_succ_of_range_eq_ker P n (hexact n))
    (fun n => ModuleCat.projective_of_free (basis n))
public def moduleFreeResolutionOfExact (P : ChainComplex (ModuleCat.{u} R) ℕ)
    (M : ModuleCat.{u} R) (ε : P.X 0 ⟶ M) (hε : P.d 1 0 ≫ ε = 0)
    (hzero : LinearMap.range (P.d 1 0).hom = LinearMap.ker ε.hom)
    (hepi : Function.Surjective ε.hom)
    (hexact : ∀ n : ℕ, LinearMap.range (P.d (n + 2) (n + 1)).hom =
      LinearMap.ker (P.d (n + 1) n).hom)
    (hfree : ∀ n : ℕ, Module.Free R (P.X n)) : ProjectiveResolution M :=
  projectiveResolutionOfExact P M ε hε
    ((ShortComplex.moduleCat_exact_iff_range_eq_ker _).mpr hzero)
    ((ModuleCat.epi_iff_surjective ε).mpr hepi)
    (fun n => module_exactAt_succ_of_range_eq_ker P n (hexact n))
    (fun n => by
      let := hfree n
      exact ModuleCat.projective_of_free (Module.Free.chooseBasis R (P.X n)))
end PiExponentSiegelAux.W31
end
end OAI
end

-- === MOD 283: OAI.NumberTheory.PiExponent.LocalAlgebra.RegularSequenceResolution ===
section
namespace OAI
namespace PiExponentSiegelAux.W30
variable {R X Y Z W Q : Type*} [CommRing R]
variable [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
variable [AddCommGroup W] [AddCommGroup Q]
variable [Module R X] [Module R Y] [Module R Z] [Module R W] [Module R Q]
public def coneDifferential (f : X →ₗ[R] Y) (g : Y →ₗ[R] Z) (r : R) :
    (X × Y) →ₗ[R] (Y × Z) :=
  ((f.comp (LinearMap.fst R X Y)) + r • LinearMap.snd R X Y).prod
    (-(g.comp (LinearMap.snd R X Y)))
@[simp] theorem coneDifferential_apply (f : X →ₗ[R] Y) (g : Y →ₗ[R] Z)
    (r : R) (x : X) (y : Y) :
    coneDifferential f g r (x, y) = (f x + r • y, -g y) := rfl
public def coneBottom (g : Y →ₗ[R] Z) (r : R) : (Y × Z) →ₗ[R] Z :=
  g.comp (LinearMap.fst R Y Z) + r • LinearMap.snd R Y Z
@[simp] theorem coneBottom_apply (g : Y →ₗ[R] Z) (r : R) (y : Y) (z : Z) :
    coneBottom g r (y, z) = g y + r • z := rfl
lemma comp_zero_of_range_eq_ker (f : X →ₗ[R] Y) (g : Y →ₗ[R] Z)
    (h : LinearMap.range f = LinearMap.ker g) : g.comp f = 0 := by
  apply LinearMap.ext
  intro x
  change g (f x) = 0
  apply LinearMap.mem_ker.mp
  rw [← h]
  exact LinearMap.mem_range_self f x
theorem coneDifferential_comp (f : X →ₗ[R] Y) (g : Y →ₗ[R] Z)
    (h : Z →ₗ[R] W) (r : R) (hgf : g.comp f = 0) (hhg : h.comp g = 0) :
    (coneDifferential g h r).comp (coneDifferential f g r) = 0 := by
  apply LinearMap.ext
  intro x
  apply Prod.ext
  · change g (f x.1 + r • x.2) + r • (-g x.2) = 0
    have hz : g (f x.1) = 0 := LinearMap.congr_fun hgf x.1
    simp [map_add, map_smul, hz]
  · change -h (-g x.2) = 0
    have hz : h (g x.2) = 0 := LinearMap.congr_fun hhg x.2
    simp [hz]
theorem coneDifferential_exact (f : X →ₗ[R] Y) (g : Y →ₗ[R] Z)
    (h : Z →ₗ[R] W) (r : R)
    (hfg : LinearMap.range f = LinearMap.ker g)
    (hgh : LinearMap.range g = LinearMap.ker h) :
    LinearMap.range (coneDifferential f g r) =
      LinearMap.ker (coneDifferential g h r) := by
  ext yz
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨xy, rfl⟩
    exact LinearMap.congr_fun
      (coneDifferential_comp f g h r (comp_zero_of_range_eq_ker f g hfg)
        (comp_zero_of_range_eq_ker g h hgh)) xy
  · intro hyz
    have hfirst : g yz.1 + r • yz.2 = 0 := congrArg Prod.fst hyz
    have hsecond : h yz.2 = 0 := by
      have hn : -h yz.2 = 0 := congrArg Prod.snd hyz
      exact neg_eq_zero.mp hn
    have hzrange : yz.2 ∈ LinearMap.range g := by
      rw [hgh]
      exact hsecond
    obtain ⟨t, ht⟩ := LinearMap.mem_range.mp hzrange
    have hcycle : g (yz.1 + r • t) = 0 := by
      simpa only [map_add, map_smul, ht] using hfirst
    have hyrange : yz.1 + r • t ∈ LinearMap.range f := by
      rw [hfg]
      exact hcycle
    obtain ⟨x, hx⟩ := LinearMap.mem_range.mp hyrange
    refine ⟨(x, -t), ?_⟩
    apply Prod.ext
    · change f x + r • (-t) = yz.1
      rw [hx, smul_neg]
      abel
    · change -g (-t) = yz.2
      simp [ht]
theorem coneBottom_exact (f : X →ₗ[R] Y) (g : Y →ₗ[R] Z)
    (π : Z →ₗ[R] Q) (r : R)
    (hfg : LinearMap.range f = LinearMap.ker g)
    (hgπ : LinearMap.range g = LinearMap.ker π)
    (hr : IsSMulRegular Q r) :
    LinearMap.range (coneDifferential f g r) = LinearMap.ker (coneBottom g r) := by
  ext yz
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨⟨x, y⟩, rfl⟩
    have hz : g (f x) = 0 := LinearMap.congr_fun (comp_zero_of_range_eq_ker f g hfg) x
    change g (f x + r • y) + r • (-g y) = 0
    simp [map_add, map_smul, hz]
  · intro hyz
    have hfirst : g yz.1 + r • yz.2 = 0 := hyz
    have hπg : π (g yz.1) = 0 :=
      LinearMap.congr_fun (comp_zero_of_range_eq_ker g π hgπ) yz.1
    have hrπ : r • π yz.2 = 0 := by
      have heq := congrArg π hfirst
      simpa only [map_add, map_smul, hπg, zero_add, map_zero] using heq
    have hz : π yz.2 = 0 := hr (by simpa only [smul_zero] using hrπ)
    have hzrange : yz.2 ∈ LinearMap.range g := by
      rw [hgπ]
      exact hz
    obtain ⟨t, ht⟩ := LinearMap.mem_range.mp hzrange
    have hcycle : g (yz.1 + r • t) = 0 := by
      simpa only [map_add, map_smul, ht] using hfirst
    have hyrange : yz.1 + r • t ∈ LinearMap.range f := by
      rw [hfg]
      exact hcycle
    obtain ⟨x, hx⟩ := LinearMap.mem_range.mp hyrange
    refine ⟨(x, -t), ?_⟩
    apply Prod.ext
    · change f x + r • (-t) = yz.1
      rw [hx, smul_neg]
      abel
    · change -g (-t) = yz.2
      simp [ht]
end PiExponentSiegelAux.W30
end OAI
end

-- === MOD 284: OAI.NumberTheory.PiExponent.LocalAlgebra.ConeQuotientAugmentation ===
section
namespace OAI
namespace PiExponentSiegelAux.W30
open scoped Pointwise
variable {R Y Z Q : Type*} [CommRing R] [AddCommGroup Y] [AddCommGroup Z]
  [AddCommGroup Q] [Module R Y] [Module R Z] [Module R Q]
public def coneQuotientAugmentation (π : Z →ₗ[R] Q) (r : R) : Z →ₗ[R] QuotSMulTop r Q :=
  (r • (⊤ : Submodule R Q)).mkQ.comp π
theorem coneQuotientAugmentation_exact (g : Y →ₗ[R] Z) (π : Z →ₗ[R] Q) (r : R)
    (hπ : Function.Surjective π) (hg : LinearMap.range g = LinearMap.ker π) :
    LinearMap.range (coneBottom g r) = LinearMap.ker (coneQuotientAugmentation π r) := by
  ext z
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨⟨y, w⟩, rfl⟩
    have hz : π (g y) = 0 := LinearMap.congr_fun (comp_zero_of_range_eq_ker g π hg) y
    change (Submodule.Quotient.mk (π (g y + r • w)) : QuotSMulTop r Q) = 0
    apply (Submodule.Quotient.mk_eq_zero (r • (⊤ : Submodule R Q))).mpr
    simp only [map_add, map_smul, hz, zero_add]
    exact Submodule.smul_mem_pointwise_smul (π w) r ⊤ (Submodule.mem_top)
  · intro hz
    have hmem : π z ∈ r • (⊤ : Submodule R Q) :=
      (Submodule.Quotient.mk_eq_zero (r • (⊤ : Submodule R Q))).mp hz
    obtain ⟨q, _, hq⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hmem
    obtain ⟨w, hw⟩ := hπ q
    have hcycle : π (z - r • w) = 0 := by
      simp only [map_sub, map_smul, hw, hq, sub_self]
    have hrange : z - r • w ∈ LinearMap.range g := by
      rw [hg]
      exact hcycle
    obtain ⟨y, hy⟩ := LinearMap.mem_range.mp hrange
    refine ⟨(y, w), ?_⟩
    change g y + r • w = z
    rw [hy]
    abel
theorem coneQuotientAugmentation_surjective (π : Z →ₗ[R] Q) (r : R)
    (hπ : Function.Surjective π) : Function.Surjective (coneQuotientAugmentation π r) :=
  (Submodule.mkQ_surjective _).comp hπ
end PiExponentSiegelAux.W30
end OAI
end

-- === MOD 285: OAI.NumberTheory.PiExponent.LocalAlgebra.ConeComplex ===
section
namespace OAI
namespace PiExponentSiegelAux.W30
open CategoryTheory
universe u
variable {R : Type u} [CommRing R]
lemma coneBottom_comp {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup Z] [Module R X] [Module R Y] [Module R Z]
    (f : X →ₗ[R] Y) (g : Y →ₗ[R] Z) (r : R) (hgf : g.comp f = 0) :
    (coneBottom g r).comp (coneDifferential f g r) = 0 := by
  apply LinearMap.ext
  intro xy
  have hz : g (f xy.1) = 0 := LinearMap.congr_fun hgf xy.1
  change g (f xy.1 + r • xy.2) + r • (-g xy.2) = 0
  simp [map_add, map_smul, hz]
public def scalarConeObject (C : ChainComplex (ModuleCat.{u} R) ℕ) : ℕ → ModuleCat.{u} R
  | 0 => C.X 0
  | n + 1 => ModuleCat.of R (C.X (n + 1) × C.X n)
public def scalarConeMap (C : ChainComplex (ModuleCat.{u} R) ℕ) (r : R) :
    ∀ n, scalarConeObject C (n + 1) ⟶ scalarConeObject C n
  | 0 => ModuleCat.ofHom (coneBottom (C.d 1 0).hom r)
  | n + 1 => ModuleCat.ofHom
      (coneDifferential (C.d (n + 2) (n + 1)).hom (C.d (n + 1) n).hom r)
lemma chain_linear_comp_zero (C : ChainComplex (ModuleCat.{u} R) ℕ) (n : ℕ) :
    (C.d (n + 1) n).hom.comp (C.d (n + 2) (n + 1)).hom = 0 := by
  simpa only [ModuleCat.hom_comp, ModuleCat.hom_zero] using
    congrArg (fun f => f.hom) (C.d_comp_d (n + 2) (n + 1) n)
theorem scalarConeMap_comp (C : ChainComplex (ModuleCat.{u} R) ℕ) (r : R) (n : ℕ) :
    scalarConeMap C r (n + 1) ≫ scalarConeMap C r n = 0 := by
  cases n with
  | zero =>
    apply ModuleCat.hom_ext
    exact coneBottom_comp _ _ r (chain_linear_comp_zero C 0)
  | succ n =>
    apply ModuleCat.hom_ext
    exact coneDifferential_comp _ _ _ r
      (chain_linear_comp_zero C (n + 1)) (chain_linear_comp_zero C n)
public def scalarConeComplex (C : ChainComplex (ModuleCat.{u} R) ℕ) (r : R) :
    ChainComplex (ModuleCat.{u} R) ℕ :=
  ChainComplex.of (scalarConeObject C) (scalarConeMap C r) (scalarConeMap_comp C r)
theorem scalarCone_interior_exact (C : ChainComplex (ModuleCat.{u} R) ℕ) (r : R)
    (n : ℕ)
    (hnext : LinearMap.range (C.d (n + 3) (n + 2)).hom =
      LinearMap.ker (C.d (n + 2) (n + 1)).hom)
    (hprev : LinearMap.range (C.d (n + 2) (n + 1)).hom =
      LinearMap.ker (C.d (n + 1) n).hom) :
    LinearMap.range (scalarConeMap C r (n + 2)).hom =
      LinearMap.ker (scalarConeMap C r (n + 1)).hom :=
  coneDifferential_exact _ _ _ r hnext hprev
end PiExponentSiegelAux.W30
end OAI
end

-- === MOD 286: OAI.NumberTheory.PiExponent.LocalAlgebra.KoszulFiniteFree ===
section
namespace OAI
namespace PiExponentSiegelAux.W30
universe u
variable {R : Type u} [CommRing R]
public def emptyKoszulObject : ℕ → ModuleCat.{u} R
  | 0 => ModuleCat.of R R
  | _ + 1 => ModuleCat.of R (Fin 0 → R)
public def emptyKoszulComplex : ChainComplex (ModuleCat.{u} R) ℕ :=
  ChainComplex.of emptyKoszulObject (fun _ => 0) (fun _ => by simp)
public def iterateScalarCones (C : ChainComplex (ModuleCat.{u} R) ℕ) :
    List R → ChainComplex (ModuleCat.{u} R) ℕ
  | [] => C
  | r :: rs => iterateScalarCones (scalarConeComplex C r) rs
public def regularSequenceComplex (rs : List R) : ChainComplex (ModuleCat.{u} R) ℕ :=
  iterateScalarCones emptyKoszulComplex rs
lemma scalarCone_free (C : ChainComplex (ModuleCat.{u} R) ℕ) (r : R)
    (hfree : ∀ n, Module.Free R (C.X n)) (n : ℕ) :
    Module.Free R ((scalarConeComplex C r).X n) := by
  cases n with
  | zero => exact hfree 0
  | succ n =>
    let := hfree (n + 1)
    let := hfree n
    change Module.Free R (C.X (n + 1) × C.X n)
    infer_instance
lemma scalarCone_finite (C : ChainComplex (ModuleCat.{u} R) ℕ) (r : R)
    (hfinite : ∀ n, Module.Finite R (C.X n)) (n : ℕ) :
    Module.Finite R ((scalarConeComplex C r).X n) := by
  cases n with
  | zero => exact hfinite 0
  | succ n =>
    let := hfinite (n + 1)
    let := hfinite n
    change Module.Finite R (C.X (n + 1) × C.X n)
    infer_instance
lemma iterateScalarCones_free (rs : List R) (C : ChainComplex (ModuleCat.{u} R) ℕ)
    (hfree : ∀ n, Module.Free R (C.X n)) (n : ℕ) :
    Module.Free R ((iterateScalarCones C rs).X n) := by
  induction rs generalizing C with
  | nil => exact hfree n
  | cons r rs ih => exact ih (scalarConeComplex C r) (scalarCone_free C r hfree)
lemma iterateScalarCones_finite (rs : List R) (C : ChainComplex (ModuleCat.{u} R) ℕ)
    (hfinite : ∀ n, Module.Finite R (C.X n)) (n : ℕ) :
    Module.Finite R ((iterateScalarCones C rs).X n) := by
  induction rs generalizing C with
  | nil => exact hfinite n
  | cons r rs ih => exact ih (scalarConeComplex C r) (scalarCone_finite C r hfinite)
theorem regularSequenceComplex_free (rs : List R) (n : ℕ) :
    Module.Free R ((regularSequenceComplex rs).X n) := by
  apply iterateScalarCones_free
  intro k
  cases k with
  | zero =>
    change Module.Free R R
    exact Module.Free.self R
  | succ k =>
    change Module.Free R (Fin 0 → R)
    infer_instance
theorem regularSequenceComplex_finite (rs : List R) (n : ℕ) :
    Module.Finite R ((regularSequenceComplex rs).X n) := by
  apply iterateScalarCones_finite
  intro k
  cases k with
  | zero =>
    change Module.Finite R R
    exact Module.Finite.self R
  | succ k =>
    change Module.Finite R (Fin 0 → R)
    infer_instance
end PiExponentSiegelAux.W30
end OAI
end

-- === MOD 287: OAI.NumberTheory.PiExponent.LocalAlgebra.KoszulBounded ===
section
namespace OAI
namespace PiExponentSiegelAux.W30
universe u
variable {R : Type u} [CommRing R]
lemma scalarCone_bounded (C : ChainComplex (ModuleCat.{u} R) ℕ) (r : R) (d : ℕ)
    (hbound : ∀ n, d < n → Subsingleton (C.X n)) (n : ℕ) (hn : d + 1 < n) :
    Subsingleton ((scalarConeComplex C r).X n) := by
  cases n with
  | zero => omega
  | succ n =>
    let := hbound n (by omega)
    let := hbound (n + 1) (by omega)
    change Subsingleton (C.X (n + 1) × C.X n)
    infer_instance
lemma iterateScalarCones_bounded (rs : List R) (C : ChainComplex (ModuleCat.{u} R) ℕ)
    (d : ℕ) (hbound : ∀ n, d < n → Subsingleton (C.X n))
    (n : ℕ) (hn : d + rs.length < n) :
    Subsingleton ((iterateScalarCones C rs).X n) := by
  induction rs generalizing C d with
  | nil => exact hbound n (by simpa using hn)
  | cons r rs ih =>
    apply ih (scalarConeComplex C r) (d + 1) (scalarCone_bounded C r d hbound)
    simp only [List.length_cons] at hn
    omega
theorem regularSequenceComplex_bounded (rs : List R) (n : ℕ) (hn : rs.length < n) :
    Subsingleton ((regularSequenceComplex rs).X n) := by
  apply iterateScalarCones_bounded rs emptyKoszulComplex 0 ?_ n (by simpa using hn)
  intro k hk
  cases k with
  | zero => omega
  | succ k =>
    change Subsingleton (Fin 0 → R)
    infer_instance
theorem iterateScalarCones_zero (rs : List R) (C : ChainComplex (ModuleCat.{u} R) ℕ) :
    (iterateScalarCones C rs).X 0 = C.X 0 := by
  induction rs generalizing C with
  | nil => rfl
  | cons r rs ih => exact (ih (scalarConeComplex C r)).trans rfl
@[simp] theorem regularSequenceComplex_zero (rs : List R) :
    (regularSequenceComplex rs).X 0 = ModuleCat.of R R :=
  iterateScalarCones_zero rs emptyKoszulComplex
end PiExponentSiegelAux.W30
end OAI
end

-- === MOD 288: OAI.NumberTheory.PiExponent.LocalAlgebra.IteratedKoszulExactness ===
section
namespace OAI
namespace PiExponentSiegelAux.W30
universe u
variable {R : Type u} [CommRing R]
theorem scalarCone_positive_exact (C : ChainComplex (ModuleCat.{u} R) ℕ)
    {Q : Type u} [AddCommGroup Q] [Module R Q] (π : C.X 0 →ₗ[R] Q) (r : R)
    (hzero : LinearMap.range (C.d 1 0).hom = LinearMap.ker π)
    (hexact : ∀ n, LinearMap.range (C.d (n + 2) (n + 1)).hom =
      LinearMap.ker (C.d (n + 1) n).hom)
    (hr : IsSMulRegular Q r) (n : ℕ) :
    LinearMap.range ((scalarConeComplex C r).d (n + 2) (n + 1)).hom =
      LinearMap.ker ((scalarConeComplex C r).d (n + 1) n).hom := by
  cases n with
  | zero =>
    change LinearMap.range (coneDifferential (C.d 2 1).hom (C.d 1 0).hom r) =
      LinearMap.ker (coneBottom (C.d 1 0).hom r)
    exact coneBottom_exact (C.d 2 1).hom (C.d 1 0).hom π r (hexact 0) hzero hr
  | succ n =>
    have hd₁ : (scalarConeComplex C r).d (n + 1 + 2) (n + 1 + 1) =
        scalarConeMap C r (n + 1 + 1) := ChainComplex.of_d _ _ (n + 1 + 1)
    have hd₀ : (scalarConeComplex C r).d (n + 1 + 1) (n + 1) =
        scalarConeMap C r (n + 1) := ChainComplex.of_d _ _ (n + 1)
    rw [hd₁, hd₀]
    exact scalarCone_interior_exact C r n (hexact (n + 1)) (hexact n)
theorem iterateScalarCones_exact (rs : List R) {Q : Type u}
    [AddCommGroup Q] [Module R Q] (C : ChainComplex (ModuleCat.{u} R) ℕ)
    (π : C.X 0 →ₗ[R] Q) (hπ : Function.Surjective π)
    (hzero : LinearMap.range (C.d 1 0).hom = LinearMap.ker π)
    (hexact : ∀ n, LinearMap.range (C.d (n + 2) (n + 1)).hom =
      LinearMap.ker (C.d (n + 1) n).hom)
    (hreg : RingTheory.Sequence.IsRegular Q rs) :
    ∃ ε : (iterateScalarCones C rs).X 0 →ₗ[R]
        (Q ⧸ (Ideal.ofList rs • ⊤ : Submodule R Q)),
      Function.Surjective ε ∧
      LinearMap.range ((iterateScalarCones C rs).d 1 0).hom = LinearMap.ker ε ∧
      ∀ n, LinearMap.range ((iterateScalarCones C rs).d (n + 2) (n + 1)).hom =
        LinearMap.ker ((iterateScalarCones C rs).d (n + 1) n).hom := by
  induction rs generalizing Q C with
  | nil =>
    let e := (Ideal.ofList ([] : List R) • (⊤ : Submodule R Q)).quotEquivOfEqBot
      (by simp)
    refine ⟨e.symm.toLinearMap.comp π, e.symm.surjective.comp hπ, ?_, hexact⟩
    calc
      _ = LinearMap.ker π := hzero
      _ = _ := by
        ext x
        change π x = 0 ↔ e.symm (π x) = 0
        exact ⟨fun h => by rw [h, map_zero], fun h => e.symm.injective (by simpa using h)⟩
  | cons r rs ih =>
    obtain ⟨hr, htail⟩ := (RingTheory.Sequence.isRegular_cons_iff Q r rs).mp hreg
    let C' := scalarConeComplex C r
    let π' : C'.X 0 →ₗ[R] QuotSMulTop r Q := coneQuotientAugmentation π r
    have hπ' : Function.Surjective π' := coneQuotientAugmentation_surjective π r hπ
    have hz' : LinearMap.range (C'.d 1 0).hom = LinearMap.ker π' := by
      change LinearMap.range (coneBottom (C.d 1 0).hom r) =
        LinearMap.ker (coneQuotientAugmentation π r)
      exact coneQuotientAugmentation_exact (C.d 1 0).hom π r hπ hzero
    have he' : ∀ n, LinearMap.range (C'.d (n + 2) (n + 1)).hom =
        LinearMap.ker (C'.d (n + 1) n).hom :=
      scalarCone_positive_exact C π r hzero hexact hr
    obtain ⟨ε, hε, hzε, heε⟩ := ih C' π' hπ' hz' he' htail
    let e := Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner Q r rs
    refine ⟨e.symm.toLinearMap.comp ε, e.symm.surjective.comp hε, ?_, heε⟩
    calc
      _ = LinearMap.ker ε := hzε
      _ = _ := by
        ext x
        change ε x = 0 ↔ e.symm (ε x) = 0
        exact ⟨fun h => by rw [h, map_zero], fun h => e.symm.injective (by simpa using h)⟩
theorem regularSequenceComplex_exact (rs : List R)
    (hreg : RingTheory.Sequence.IsRegular R rs) :
    ∃ ε : (regularSequenceComplex rs).X 0 →ₗ[R] (R ⧸ Ideal.ofList rs),
      Function.Surjective ε ∧
      LinearMap.range ((regularSequenceComplex rs).d 1 0).hom = LinearMap.ker ε ∧
      ∀ n, LinearMap.range ((regularSequenceComplex rs).d (n + 2) (n + 1)).hom =
        LinearMap.ker ((regularSequenceComplex rs).d (n + 1) n).hom := by
  have hzero : LinearMap.range (emptyKoszulComplex.d 1 0).hom =
      LinearMap.ker (LinearMap.id : R →ₗ[R] R) := by
    have hd : (emptyKoszulComplex (R := R)).d 1 0 = 0 :=
      ChainComplex.of_d (emptyKoszulObject (R := R)) (fun _ => 0) 0
    rw [hd]
    change LinearMap.range (0 : (Fin 0 → R) →ₗ[R] R) =
      LinearMap.ker (LinearMap.id : R →ₗ[R] R)
    exact LinearMap.range_zero.trans LinearMap.ker_id.symm
  have hexact : ∀ n : ℕ,
      LinearMap.range ((emptyKoszulComplex (R := R)).d (n + 2) (n + 1)).hom =
      LinearMap.ker ((emptyKoszulComplex (R := R)).d (n + 1) n).hom := by
    intro n
    let : Subsingleton ((emptyKoszulComplex (R := R)).X (n + 1)) := by
      change Subsingleton (Fin 0 → R)
      infer_instance
    exact Subsingleton.elim _ _
  have h := iterateScalarCones_exact rs emptyKoszulComplex
    (LinearMap.id : R →ₗ[R] R) Function.surjective_id hzero hexact hreg
  have hI : (Ideal.ofList rs • (⊤ : Submodule R R)) = Ideal.ofList rs := by
    change Ideal.ofList rs * ⊤ = Ideal.ofList rs
    exact Ideal.mul_top _
  rw [hI] at h
  exact h
end PiExponentSiegelAux.W30
end OAI
end

-- === MOD 289: OAI.NumberTheory.PiExponent.LocalAlgebra.RegularSequenceExt ===
section
namespace OAI
noncomputable section
universe u
namespace PiExponentSiegelAux.W31
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
variable {R : Type u} [CommRing R]
public def regularSequenceAugmentation (rs : List R)
    (hreg : RingTheory.Sequence.IsRegular R rs) :
    (W30.regularSequenceComplex rs).X 0 →ₗ[R] (R ⧸ Ideal.ofList rs) :=
  (W30.regularSequenceComplex_exact rs hreg).choose
theorem regularSequenceAugmentation_spec (rs : List R)
    (hreg : RingTheory.Sequence.IsRegular R rs) :
    Function.Surjective (regularSequenceAugmentation rs hreg) ∧
    LinearMap.range ((W30.regularSequenceComplex rs).d 1 0).hom =
      LinearMap.ker (regularSequenceAugmentation rs hreg) ∧
    ∀ n, LinearMap.range ((W30.regularSequenceComplex rs).d (n + 2) (n + 1)).hom =
      LinearMap.ker ((W30.regularSequenceComplex rs).d (n + 1) n).hom :=
  (W30.regularSequenceComplex_exact rs hreg).choose_spec
public def regularSequenceResolution (rs : List R)
    (hreg : RingTheory.Sequence.IsRegular R rs) :
    ProjectiveResolution (ModuleCat.of R (R ⧸ Ideal.ofList rs)) :=
  moduleFreeResolutionOfExact (W30.regularSequenceComplex rs)
    (ModuleCat.of R (R ⧸ Ideal.ofList rs))
    (ModuleCat.ofHom (regularSequenceAugmentation rs hreg))
    (by
      apply ModuleCat.hom_ext
      exact LinearMap.range_le_ker_iff.mp (regularSequenceAugmentation_spec rs hreg).2.1.le)
    (regularSequenceAugmentation_spec rs hreg).2.1
    (regularSequenceAugmentation_spec rs hreg).1
    (regularSequenceAugmentation_spec rs hreg).2.2
    (W30.regularSequenceComplex_free rs)
theorem regularSequenceResolution_complex (rs : List R)
    (hreg : RingTheory.Sequence.IsRegular R rs) :
    (regularSequenceResolution rs hreg).complex = W30.regularSequenceComplex rs := rfl
public def regularSequenceQuotientExtAddEquiv (rs : List R)
    (hreg : RingTheory.Sequence.IsRegular R rs) (Y : ModuleCat.{u} R) (n : ℕ) :
    Ext (ModuleCat.of R (R ⧸ Ideal.ofList rs)) Y n ≃+
      CochainComplex.HomComplex.CohomologyClass
        (regularSequenceResolution rs hreg).cochainComplex
        ((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj Y) n :=
  (regularSequenceResolution rs hreg).extAddEquivCohomologyClass
theorem regularSequenceQuotientExt_iff_boundaries (rs : List R)
    (hreg : RingTheory.Sequence.IsRegular R rs) (Y : ModuleCat.{u} R) (n : ℕ) :
    Subsingleton (Ext (ModuleCat.of R (R ⧸ Ideal.ofList rs)) Y (n + 1)) ↔
      ∀ f : (W30.regularSequenceComplex rs).X (n + 1) ⟶ Y,
        (W30.regularSequenceComplex rs).d (n + 2) (n + 1) ≫ f = 0 →
        ∃ g : (W30.regularSequenceComplex rs).X n ⟶ Y,
          (W30.regularSequenceComplex rs).d (n + 1) n ≫ g = f :=
  ext_subsingleton_iff_cocycles_are_boundaries _ Y (regularSequenceResolution rs hreg) n
theorem regularSequenceQuotientExt_above_length (rs : List R)
    (hreg : RingTheory.Sequence.IsRegular R rs) (Y : ModuleCat.{u} R)
    (n : ℕ) (hn : rs.length < n) :
    Subsingleton (Ext (ModuleCat.of R (R ⧸ Ideal.ofList rs)) Y n) := by
  apply ext_subsingleton_of_isZero_resolution_term _ Y (regularSequenceResolution rs hreg) n
  change IsZero ((W30.regularSequenceComplex rs).X n)
  exact ModuleCat.isZero_iff_subsingleton.mpr (W30.regularSequenceComplex_bounded rs n hn)
theorem regularSequenceQuotientExt_of_dual_exact (rs : List R)
    (hreg : RingTheory.Sequence.IsRegular R rs) (n : ℕ)
    (hdual : LinearMap.range (((W30.regularSequenceComplex rs).d (n + 1) n).hom.dualMap) =
      LinearMap.ker (((W30.regularSequenceComplex rs).d (n + 2) (n + 1)).hom.dualMap)) :
    Subsingleton (Ext (ModuleCat.of R (R ⧸ Ideal.ofList rs)) (ModuleCat.of R R) (n + 1)) := by
  apply (regularSequenceQuotientExt_iff_boundaries rs hreg (ModuleCat.of R R) n).mpr
  intro f hf
  have hfker : f.hom ∈
      LinearMap.ker (((W30.regularSequenceComplex rs).d (n + 2) (n + 1)).hom.dualMap) := by
    change f.hom.comp ((W30.regularSequenceComplex rs).d (n + 2) (n + 1)).hom = 0
    exact ModuleCat.hom_ext_iff.mp hf
  rw [← hdual] at hfker
  obtain ⟨g, hg⟩ := hfker
  refine ⟨ModuleCat.ofHom g, ?_⟩
  apply ModuleCat.hom_ext
  exact hg
public def residueFieldExtAddEquiv [IsLocalRing R] (rs : List R)
    (hreg : RingTheory.Sequence.IsRegular R rs)
    (hmax : Ideal.ofList rs = IsLocalRing.maximalIdeal R)
    (Y : ModuleCat.{u} R) (n : ℕ) :
    Ext (ModuleCat.of R (IsLocalRing.ResidueField R)) Y n ≃+
      CochainComplex.HomComplex.CohomologyClass
        (regularSequenceResolution rs hreg).cochainComplex
        ((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj Y) n := by
  change Ext (ModuleCat.of R (R ⧸ IsLocalRing.maximalIdeal R)) Y n ≃+ _
  rw [← hmax]
  exact regularSequenceQuotientExtAddEquiv rs hreg Y n
end PiExponentSiegelAux.W31
end
end OAI
end

-- === MOD 290: OAI.NumberTheory.PiExponent.LocalAlgebra.RegularSequenceExtObstruction ===
section
namespace OAI
noncomputable section
universe u
namespace PiExponentJets.W18
open CategoryTheory CategoryTheory.Abelian
open PiExponentSiegelAux
variable {R : Type u} [CommRing R]
section RangeSequences
variable {L M N : Type u} [AddCommGroup L] [AddCommGroup M] [AddCommGroup N]
  [Module R L] [Module R M] [Module R N]
public def differentialRangeShortComplex (f : L →ₗ[R] M) (g : M →ₗ[R] N)
    (hex : LinearMap.range f = LinearMap.ker g) : ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.moduleCatMk (LinearMap.range f).subtype g.rangeRestrict (by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact (show x.val ∈ LinearMap.ker g from hex ▸ x.property))
theorem differentialRangeShortComplex_shortExact
    (f : L →ₗ[R] M) (g : M →ₗ[R] N)
    (hex : LinearMap.range f = LinearMap.ker g) :
    (differentialRangeShortComplex f g hex).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
    change LinearMap.range (LinearMap.range f).subtype = LinearMap.ker g.rangeRestrict
    rw [Submodule.range_subtype, LinearMap.ker_rangeRestrict, hex]
  · exact (ModuleCat.mono_iff_injective _).mpr (LinearMap.range f).injective_subtype
  · exact (ModuleCat.epi_iff_surjective _).mpr (LinearMap.surjective_rangeRestrict g)
public def augmentationRangeShortComplex (f : L →ₗ[R] M) (g : M →ₗ[R] N)
    (hex : LinearMap.range f = LinearMap.ker g) : ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.moduleCatMk (LinearMap.range f).subtype g (by
    apply LinearMap.ext
    intro x
    exact (show x.val ∈ LinearMap.ker g from hex ▸ x.property))
theorem augmentationRangeShortComplex_shortExact
    (f : L →ₗ[R] M) (g : M →ₗ[R] N)
    (hex : LinearMap.range f = LinearMap.ker g) (hg : Function.Surjective g) :
    (augmentationRangeShortComplex f g hex).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
    change LinearMap.range (LinearMap.range f).subtype = LinearMap.ker g
    rw [Submodule.range_subtype, hex]
  · exact (ModuleCat.mono_iff_injective _).mpr (LinearMap.range f).injective_subtype
  · exact (ModuleCat.epi_iff_surjective _).mpr hg
end RangeSequences
theorem ext_subsingleton_of_subsingleton_module
    {M : Type u} [AddCommGroup M] [Module R M] [Subsingleton M]
    (X : ModuleCat.{u} R) (n : ℕ) :
    Subsingleton (Ext X (ModuleCat.of R M) n) := by
  have hid : 𝟙 (ModuleCat.of R M) = 0 := by
    ext x
    exact Subsingleton.elim _ _
  apply subsingleton_of_forall_eq 0
  intro e
  have he := Ext.comp_mk₀_id e
  rw [hid, Ext.mk₀_zero, Ext.comp_zero] at he
  exact he.symm
public def regularSequenceDifferentialRange (rs : List R) (n : ℕ) : ModuleCat.{u} R :=
  ModuleCat.of R (LinearMap.range ((W30.regularSequenceComplex rs).d (n + 1) n).hom)
theorem regularSequenceDifferentialRange_top_subsingleton (rs : List R) :
    Subsingleton (regularSequenceDifferentialRange rs rs.length) := by
  let := W30.regularSequenceComplex_bounded rs (rs.length + 1) (Nat.lt_succ_self _)
  apply subsingleton_of_forall_eq 0
  intro x
  apply Subtype.ext
  obtain ⟨y, hy⟩ := x.property
  rw [Subsingleton.elim y 0, map_zero] at hy
  exact hy.symm
theorem regular_sequence_ext_zero (rs : List R)
    (hreg : RingTheory.Sequence.IsRegular R rs) (X : ModuleCat.{u} R)
    (hv : ∀ i ≤ rs.length, Subsingleton (Ext X (ModuleCat.of R R) i)) :
    Subsingleton (Ext X (ModuleCat.of R (R ⧸ Ideal.ofList rs)) 0) := by
  have hfree (n : ℕ) (hn : n ≤ rs.length) :
      Subsingleton (Ext X ((W30.regularSequenceComplex rs).X n) n) := by
    let := W30.regularSequenceComplex_free rs n
    let := W30.regularSequenceComplex_finite rs n
    exact W31.ext_subsingleton_of_finite_free X n (hv n hn)
  have hend : Subsingleton
      (Ext X (regularSequenceDifferentialRange rs rs.length) (rs.length + 1)) := by
    let : Subsingleton (LinearMap.range
        ((W30.regularSequenceComplex rs).d (rs.length + 1) rs.length).hom) :=
      regularSequenceDifferentialRange_top_subsingleton rs
    exact ext_subsingleton_of_subsingleton_module X (rs.length + 1)
  have hrange : Subsingleton (Ext X (regularSequenceDifferentialRange rs 0) 1) := by
    apply Nat.decreasingInduction
      (motive := fun n _ =>
        Subsingleton (Ext X (regularSequenceDifferentialRange rs n) (n + 1)))
      (fun n hn ih => ?_) hend (Nat.zero_le rs.length)
    let f := ((W30.regularSequenceComplex rs).d (n + 2) (n + 1)).hom
    let g := ((W30.regularSequenceComplex rs).d (n + 1) n).hom
    have hex : LinearMap.range f = LinearMap.ker g :=
      (W31.regularSequenceAugmentation_spec rs hreg).2.2 n
    exact ext_subsingleton_of_shortExact X (differentialRangeShortComplex f g hex)
      (differentialRangeShortComplex_shortExact f g hex) (n + 1)
      (hfree (n + 1) (Nat.succ_le_of_lt hn)) ih
  let f := ((W30.regularSequenceComplex rs).d 1 0).hom
  let g := W31.regularSequenceAugmentation rs hreg
  have hex : LinearMap.range f = LinearMap.ker g :=
    (W31.regularSequenceAugmentation_spec rs hreg).2.1
  exact ext_subsingleton_of_shortExact X (augmentationRangeShortComplex f g hex)
    (augmentationRangeShortComplex_shortExact f g hex
      (W31.regularSequenceAugmentation_spec rs hreg).1) 0
    (hfree 0 (Nat.zero_le _)) hrange
theorem regular_sequence_associatedPrime_ext_obstruction [IsNoetherianRing R]
    (rs : List R) (hreg : RingTheory.Sequence.IsRegular R rs)
    (P : Ideal R) (hP : IsAssociatedPrime P (R ⧸ Ideal.ofList rs)) :
    ∃ i : ℕ, i ≤ rs.length ∧
      ¬ Subsingleton (Ext (ModuleCat.of R (R ⧸ P)) (ModuleCat.of R R) i) := by
  classical
  by_contra h
  have hv (i : ℕ) (hi : i ≤ rs.length) :
      Subsingleton (Ext (ModuleCat.of R (R ⧸ P)) (ModuleCat.of R R) i) := by
    by_contra hv
    exact h ⟨i, hi, hv⟩
  exact not_isAssociatedPrime_of_ext_zero P
    (regular_sequence_ext_zero rs hreg (ModuleCat.of R (R ⧸ P)) hv) hP
end PiExponentJets.W18
end
end OAI
end

-- === MOD 291: OAI.NumberTheory.PiExponent.LocalAlgebra.KoszulDualCone ===
section
namespace OAI
namespace PiExponentSiegelAux.W30
open Module
variable {R X Y Z W : Type*} [CommRing R]
variable [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] [AddCommGroup W]
variable [Module R X] [Module R Y] [Module R Z] [Module R W]
public def dualConeDifferential (f : X →ₗ[R] Y) (g : Y →ₗ[R] Z) (r : R) :
    (Dual R Y × Dual R Z) →ₗ[R] (Dual R X × Dual R Y) :=
  (f.dualMap.comp (LinearMap.fst R _ _)).prod
    (r • LinearMap.fst R _ _ - g.dualMap.comp (LinearMap.snd R _ _))
@[simp] theorem dualConeDifferential_apply (f : X →ₗ[R] Y) (g : Y →ₗ[R] Z)
    (r : R) (α : Dual R Y) (β : Dual R Z) :
    dualConeDifferential f g r (α, β) = (α.comp f, r • α - β.comp g) := rfl
theorem coneDifferential_dual_precomposition (f : X →ₗ[R] Y) (g : Y →ₗ[R] Z)
    (r : R) (α : Dual R Y) (β : Dual R Z) :
    (α.coprod β).comp (coneDifferential f g r) =
      (α.comp f).coprod (r • α - β.comp g) := by
  apply LinearMap.ext
  rintro ⟨x, y⟩
  change α (f x + r • y) + β (-g y) = α (f x) + (r • α - β.comp g) y
  change α (f x + r • y) + β (-g y) =
    α (f x) + (r • α y - β (g y))
  simp only [map_add, map_smul, map_neg, sub_eq_add_neg]
  abel
theorem coneDifferential_dual_equiv (f : X →ₗ[R] Y) (g : Y →ₗ[R] Z) (r : R) :
    (dualProdDualEquivDual R X Y).toLinearMap.comp (dualConeDifferential f g r) =
      (coneDifferential f g r).dualMap.comp (dualProdDualEquivDual R Y Z).toLinearMap := by
  apply LinearMap.ext
  rintro ⟨α, β⟩
  exact (coneDifferential_dual_precomposition f g r α β).symm
theorem dualConeDifferential_exact (f : X →ₗ[R] Y) (g : Y →ₗ[R] Z)
    (h : Z →ₗ[R] W) (r : R)
    (hhg : LinearMap.range h.dualMap = LinearMap.ker g.dualMap)
    (hgf : LinearMap.range g.dualMap = LinearMap.ker f.dualMap) :
    LinearMap.range (dualConeDifferential g h r) =
      LinearMap.ker (dualConeDifferential f g r) := by
  ext ab
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨⟨α, β⟩, rfl⟩
    have hfg : f.dualMap (g.dualMap α) = 0 :=
      LinearMap.congr_fun (comp_zero_of_range_eq_ker g.dualMap f.dualMap hgf) α
    have hgh : g.dualMap (h.dualMap β) = 0 :=
      LinearMap.congr_fun (comp_zero_of_range_eq_ker h.dualMap g.dualMap hhg) β
    apply Prod.ext
    · exact hfg
    · change r • g.dualMap α - g.dualMap (r • α - h.dualMap β) = 0
      simp only [map_sub, map_smul, hgh, sub_zero, sub_self]
  · intro hab
    have ha : f.dualMap ab.1 = 0 := congrArg Prod.fst hab
    have hb : r • ab.1 - g.dualMap ab.2 = 0 := congrArg Prod.snd hab
    have hamem : ab.1 ∈ LinearMap.range g.dualMap := by
      rw [hgf]
      exact ha
    obtain ⟨t, ht⟩ := LinearMap.mem_range.mp hamem
    have hcycle : g.dualMap (r • t - ab.2) = 0 := by
      simpa only [map_sub, map_smul, ht] using hb
    have hbmem : r • t - ab.2 ∈ LinearMap.range h.dualMap := by
      rw [hhg]
      exact hcycle
    obtain ⟨a, ha⟩ := LinearMap.mem_range.mp hbmem
    refine ⟨(t, a), ?_⟩
    apply Prod.ext
    · exact ht
    · change r • t - h.dualMap a = ab.2
      rw [ha]
      abel
end PiExponentSiegelAux.W30
end OAI
end

-- === MOD 292: OAI.NumberTheory.PiExponent.LocalAlgebra.KoszulDualTransport ===
section
namespace OAI
namespace PiExponentSiegelAux.W30
open Module
variable {R A B C A' B' C' : Type*} [CommRing R]
variable [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
variable [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup C']
variable [Module R A] [Module R B] [Module R C]
variable [Module R A'] [Module R B'] [Module R C']
theorem exact_of_equivalences (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (f' : A' →ₗ[R] B') (g' : B' →ₗ[R] C')
    (eA : A' ≃ₗ[R] A) (eB : B' ≃ₗ[R] B) (eC : C' ≃ₗ[R] C)
    (hf : eB.toLinearMap.comp f' = f.comp eA.toLinearMap)
    (hg : eC.toLinearMap.comp g' = g.comp eB.toLinearMap)
    (hex : LinearMap.range f' = LinearMap.ker g') :
    LinearMap.range f = LinearMap.ker g := by
  have hf_apply (a : A') : eB (f' a) = f (eA a) := LinearMap.congr_fun hf a
  have hg_apply (b : B') : eC (g' b) = g (eB b) := LinearMap.congr_fun hg b
  ext b
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨a', rfl⟩ := eA.surjective a
    change g (f (eA a')) = 0
    rw [← hf_apply a', ← hg_apply (f' a')]
    have hz : g' (f' a') = 0 := by
      have hm : f' a' ∈ LinearMap.range f' := ⟨a', rfl⟩
      rw [hex] at hm
      exact hm
    rw [hz, map_zero]
  · intro hb
    obtain ⟨b', rfl⟩ := eB.surjective b
    have hz : g' b' = 0 := by
      apply eC.injective
      rw [map_zero, hg_apply b']
      exact hb
    have hm : b' ∈ LinearMap.range f' := by
      rw [hex]
      exact hz
    obtain ⟨a', ha'⟩ := hm
    refine ⟨eA a', ?_⟩
    rw [← hf_apply a', ha']
universe u
variable {S : Type u} [CommRing S]
theorem scalarCone_dual_interior_exact
    (P : ChainComplex (ModuleCat.{u} S) ℕ) (r : S) (n : ℕ)
    (hlo : LinearMap.range (P.d (n + 1) n).hom.dualMap =
      LinearMap.ker (P.d (n + 2) (n + 1)).hom.dualMap)
    (hhi : LinearMap.range (P.d (n + 2) (n + 1)).hom.dualMap =
      LinearMap.ker (P.d (n + 3) (n + 2)).hom.dualMap) :
    LinearMap.range ((scalarConeComplex P r).d (n + 2) (n + 1)).hom.dualMap =
      LinearMap.ker ((scalarConeComplex P r).d (n + 3) (n + 2)).hom.dualMap := by
  apply exact_of_equivalences
    (((scalarConeComplex P r).d (n + 2) (n + 1)).hom.dualMap)
    (((scalarConeComplex P r).d (n + 3) (n + 2)).hom.dualMap)
    (dualConeDifferential (P.d (n + 2) (n + 1)).hom (P.d (n + 1) n).hom r)
    (dualConeDifferential (P.d (n + 3) (n + 2)).hom (P.d (n + 2) (n + 1)).hom r)
    (dualProdDualEquivDual S (P.X (n + 1)) (P.X n))
    (dualProdDualEquivDual S (P.X (n + 2)) (P.X (n + 1)))
    (dualProdDualEquivDual S (P.X (n + 3)) (P.X (n + 2)))
  · have hd : (scalarConeComplex P r).d (n + 2) (n + 1) = scalarConeMap P r (n + 1) := by
      exact ChainComplex.of_d _ _ (n + 1)
    rw [hd]
    exact coneDifferential_dual_equiv (P.d (n + 2) (n + 1)).hom (P.d (n + 1) n).hom r
  · have hd : (scalarConeComplex P r).d (n + 3) (n + 2) = scalarConeMap P r (n + 2) := by
      exact ChainComplex.of_d _ _ (n + 2)
    rw [hd]
    exact coneDifferential_dual_equiv (P.d (n + 3) (n + 2)).hom (P.d (n + 2) (n + 1)).hom r
  · exact dualConeDifferential_exact _ _ _ r hlo hhi
end PiExponentSiegelAux.W30
end OAI
end

-- === MOD 293: OAI.NumberTheory.PiExponent.LocalAlgebra.KoszulDualBottom ===
section
namespace OAI
namespace PiExponentSiegelAux.W30
open Module
variable {R X Y Z : Type*} [CommRing R]
variable [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
variable [Module R X] [Module R Y] [Module R Z]
public def dualConeBottom (g : Y →ₗ[R] Z) (r : R) :
    Dual R Z →ₗ[R] (Dual R Y × Dual R Z) :=
  g.dualMap.prod (r • LinearMap.id)
@[simp] theorem dualConeBottom_apply (g : Y →ₗ[R] Z) (r : R) (α : Dual R Z) :
    dualConeBottom g r α = (α.comp g, r • α) := rfl
theorem coneBottom_dual_equiv (g : Y →ₗ[R] Z) (r : R) :
    (dualProdDualEquivDual R Y Z).toLinearMap.comp (dualConeBottom g r) =
      (coneBottom g r).dualMap := by
  apply LinearMap.ext
  intro α
  apply LinearMap.ext
  rintro ⟨y, z⟩
  change α (g y) + r • α z = α (g y + r • z)
  rw [map_add, map_smul]
theorem dualConeBottom_exact (f : X →ₗ[R] Y) (g : Y →ₗ[R] Z) (r : R)
    (hex : LinearMap.range g.dualMap = LinearMap.ker f.dualMap)
    (hinj : Function.Injective g.dualMap) :
    LinearMap.range (dualConeBottom g r) = LinearMap.ker (dualConeDifferential f g r) := by
  ext ab
  constructor
  · rintro ⟨α, rfl⟩
    apply Prod.ext
    · exact LinearMap.congr_fun (comp_zero_of_range_eq_ker g.dualMap f.dualMap hex) α
    · change r • g.dualMap α - g.dualMap (r • α) = 0
      rw [map_smul, sub_self]
  · intro hab
    have ha : f.dualMap ab.1 = 0 := congrArg Prod.fst hab
    have hb : r • ab.1 - g.dualMap ab.2 = 0 := congrArg Prod.snd hab
    have hm : ab.1 ∈ LinearMap.range g.dualMap := by
      rw [hex]
      exact ha
    obtain ⟨t, ht⟩ := hm
    refine ⟨t, ?_⟩
    apply Prod.ext
    · exact ht
    · change r • t = ab.2
      apply hinj
      rw [map_smul, ht]
      exact sub_eq_zero.mp hb
theorem dualConeBottom_injective (g : Y →ₗ[R] Z) (r : R)
    (hinj : Function.Injective g.dualMap) : Function.Injective (dualConeBottom g r) := by
  intro α β h
  exact hinj (congrArg Prod.fst h)
theorem dualConeBottom_injective_of_regular (g : Y →ₗ[R] Z) (r : R)
    (hr : IsSMulRegular (Dual R Z) r) : Function.Injective (dualConeBottom g r) := by
  intro α β h
  exact hr (congrArg Prod.snd h)
theorem dualConeBottom_endpoint_exact {Q : Type*} [AddCommGroup Q] [Module R Q]
    (f : X →ₗ[R] Y) (g : Y →ₗ[R] Z) (r : R) (π : Dual R Y →ₗ[R] Q)
    (hfg : f.dualMap.comp g.dualMap = 0)
    (hgπ : LinearMap.range g.dualMap = LinearMap.ker π)
    (hinj : Function.Injective g.dualMap) (hr : IsSMulRegular Q r) :
    LinearMap.range (dualConeBottom g r) = LinearMap.ker (dualConeDifferential f g r) := by
  ext ab
  constructor
  · rintro ⟨α, rfl⟩
    apply Prod.ext
    · exact LinearMap.congr_fun hfg α
    · change r • g.dualMap α - g.dualMap (r • α) = 0
      rw [map_smul, sub_self]
  · intro hab
    have hb : r • ab.1 - g.dualMap ab.2 = 0 := congrArg Prod.snd hab
    have hπg : π (g.dualMap ab.2) = 0 :=
      LinearMap.congr_fun (comp_zero_of_range_eq_ker g.dualMap π hgπ) ab.2
    have hrπ : r • π ab.1 = 0 := by
      have h := congrArg π hb
      simpa only [map_sub, map_smul, hπg, sub_zero, map_zero] using h
    have hπa : π ab.1 = 0 := hr (by simpa only [smul_zero] using hrπ)
    have hm : ab.1 ∈ LinearMap.range g.dualMap := by
      rw [hgπ]
      exact hπa
    obtain ⟨t, ht⟩ := hm
    refine ⟨t, ?_⟩
    apply Prod.ext
    · exact ht
    · change r • t = ab.2
      apply hinj
      rw [map_smul, ht]
      exact sub_eq_zero.mp hb
universe u
variable {S : Type u} [CommRing S]
theorem scalarCone_dual_one_exact (P : ChainComplex (ModuleCat.{u} S) ℕ) (r : S)
    (hex : LinearMap.range (P.d 1 0).hom.dualMap =
      LinearMap.ker (P.d 2 1).hom.dualMap)
    (hinj : Function.Injective (P.d 1 0).hom.dualMap) :
    LinearMap.range ((scalarConeComplex P r).d 1 0).hom.dualMap =
      LinearMap.ker ((scalarConeComplex P r).d 2 1).hom.dualMap := by
  apply exact_of_equivalences
    (((scalarConeComplex P r).d 1 0).hom.dualMap)
    (((scalarConeComplex P r).d 2 1).hom.dualMap)
    (dualConeBottom (P.d 1 0).hom r)
    (dualConeDifferential (P.d 2 1).hom (P.d 1 0).hom r)
    (LinearEquiv.refl S (Dual S (P.X 0)))
    (dualProdDualEquivDual S (P.X 1) (P.X 0))
    (dualProdDualEquivDual S (P.X 2) (P.X 1))
  · have hd : (scalarConeComplex P r).d 1 0 = scalarConeMap P r 0 :=
      ChainComplex.of_d (scalarConeObject P) (scalarConeMap P r) 0
    rw [hd]
    exact coneBottom_dual_equiv (P.d 1 0).hom r
  · have hd : (scalarConeComplex P r).d 2 1 = scalarConeMap P r 1 :=
      ChainComplex.of_d (scalarConeObject P) (scalarConeMap P r) 1
    rw [hd]
    exact coneDifferential_dual_equiv (P.d 2 1).hom (P.d 1 0).hom r
  · exact dualConeBottom_exact _ _ r hex hinj
end PiExponentSiegelAux.W30
end OAI
end

-- === MOD 294: OAI.NumberTheory.PiExponent.LocalAlgebra.KoszulTopTerm ===
section
namespace OAI
noncomputable section
universe u
namespace PiExponentSiegelAux.W31
variable {R : Type u} [CommRing R]
public def scalarConeTopEquiv (C : ChainComplex (ModuleCat.{u} R) ℕ) (r : R) (d : ℕ)
    (hbound : ∀ n, d < n → Subsingleton (C.X n)) :
    (W30.scalarConeComplex C r).X (d + 1) ≃ₗ[R] C.X d := by
  letI := hbound (d + 1) (Nat.lt_succ_self d)
  letI : Unique (C.X (d + 1)) :=
    { default := 0, uniq := fun x => Subsingleton.elim x 0 }
  exact LinearEquiv.uniqueProd (R := R) (M := C.X d) (M₂ := C.X (d + 1))
public def iterateScalarConesTopEquiv (rs : List R) (C : ChainComplex (ModuleCat.{u} R) ℕ)
    (d : ℕ) (hbound : ∀ n, d < n → Subsingleton (C.X n)) :
    (W30.iterateScalarCones C rs).X (d + rs.length) ≃ₗ[R] C.X d := by
  induction rs generalizing C d with
  | nil =>
    exact LinearEquiv.refl R (C.X d)
  | cons r rs ih =>
    have e := ih (W30.scalarConeComplex C r) (d + 1)
      (W30.scalarCone_bounded C r d hbound)
    let K := W30.iterateScalarCones (W30.scalarConeComplex C r) rs
    have hidx : d + (r :: rs).length = (d + 1) + rs.length := by
      simp only [List.length_cons]
      exact (Nat.add_assoc d rs.length 1).symm.trans (Nat.add_right_comm d rs.length 1)
    exact (K.XIsoOfEq hidx).toLinearEquiv.trans
      (e.trans (scalarConeTopEquiv C r d hbound))
public def regularSequenceTopEquiv (rs : List R) :
    (W30.regularSequenceComplex rs).X rs.length ≃ₗ[R] R := by
  have hbound : ∀ n, 0 < n → Subsingleton (W30.emptyKoszulComplex (R := R) |>.X n) :=
    fun n hn => W30.regularSequenceComplex_bounded ([] : List R) n hn
  let K := W30.iterateScalarCones (W30.emptyKoszulComplex (R := R)) rs
  exact (K.XIsoOfEq (Nat.zero_add rs.length).symm).toLinearEquiv.trans
    (iterateScalarConesTopEquiv rs W30.emptyKoszulComplex 0 hbound)
public def regularSequenceTopDualEquiv (rs : List R) :
    Module.Dual R ((W30.regularSequenceComplex rs).X rs.length) ≃ₗ[R] R :=
  (regularSequenceTopEquiv rs).dualMap.symm.trans (LinearMap.ringLmapEquivSelf R R R)
theorem regularSequenceTopDualEquiv_apply (rs : List R)
    (φ : Module.Dual R ((W30.regularSequenceComplex rs).X rs.length)) :
    regularSequenceTopDualEquiv rs φ = φ ((regularSequenceTopEquiv rs).symm 1) := rfl
end PiExponentSiegelAux.W31
end
end OAI
end

-- === MOD 295: OAI.NumberTheory.PiExponent.Jets.KoszulTopDifferential ===
section
namespace OAI
noncomputable section
universe u
namespace PiExponentSiegelAux.W31
open Module
variable {R : Type u} [CommRing R]
public def topDualCoordinate {T : Type u} [AddCommGroup T] [Module R T]
    (e : T ≃ₗ[R] R) : Module.Dual R T ≃ₗ[R] R :=
  e.dualMap.symm.trans (LinearMap.ringLmapEquivSelf R R R)
@[simp] theorem topDualCoordinate_apply {T : Type u} [AddCommGroup T] [Module R T]
    (e : T ≃ₗ[R] R) (φ : Module.Dual R T) :
    topDualCoordinate e φ = φ (e.symm 1) := rfl
public def scalarConeTopDualCoordinate (C : ChainComplex (ModuleCat.{u} R) ℕ)
    (r : R) (d : ℕ) (hbound : ∀ n, d < n → Subsingleton (C.X n))
    (e : C.X d ≃ₗ[R] R) :
    Module.Dual R ((W30.scalarConeComplex C r).X (d + 1)) ≃ₗ[R] R :=
  topDualCoordinate ((scalarConeTopEquiv C r d hbound).trans e)
@[simp] theorem scalarConeTopDualCoordinate_apply
    (C : ChainComplex (ModuleCat.{u} R) ℕ) (r : R) (d : ℕ)
    (hbound : ∀ n, d < n → Subsingleton (C.X n)) (e : C.X d ≃ₗ[R] R)
    (φ : Module.Dual R ((W30.scalarConeComplex C r).X (d + 1))) :
    scalarConeTopDualCoordinate C r d hbound e φ = φ (0, e.symm 1) := rfl
theorem scalarConeTopBoundary_eval (C : ChainComplex (ModuleCat.{u} R) ℕ)
    (r : R) (n : ℕ) (α : Module.Dual R (C.X (n + 1)))
    (β : Module.Dual R (C.X n)) (t : C.X (n + 1)) :
    (((W30.scalarConeComplex C r).d (n + 2) (n + 1)).hom.dualMap (α.coprod β)) (0, t) =
      r * α t - ((C.d (n + 1) n).hom.dualMap β) t := by
  have hd : (W30.scalarConeComplex C r).d (n + 2) (n + 1) =
      W30.scalarConeMap C r (n + 1) :=
    ChainComplex.of_d _ _ (n + 1)
  rw [hd]
  change α ((C.d (n + 2) (n + 1)).hom 0 + r • t) +
      β (-((C.d (n + 1) n).hom t)) = r * α t - β ((C.d (n + 1) n).hom t)
  simp only [map_zero, zero_add, map_smul, map_neg, smul_eq_mul, sub_eq_add_neg]
theorem scalarConeTopDualCoordinate_boundary
    (C : ChainComplex (ModuleCat.{u} R) ℕ) (r : R) (n : ℕ)
    (hbound : ∀ k, n + 1 < k → Subsingleton (C.X k))
    (e : C.X (n + 1) ≃ₗ[R] R)
    (α : Module.Dual R (C.X (n + 1))) (β : Module.Dual R (C.X n)) :
    scalarConeTopDualCoordinate C r (n + 1) hbound e
      (((W30.scalarConeComplex C r).d (n + 2) (n + 1)).hom.dualMap (α.coprod β)) =
      r * topDualCoordinate e α -
        topDualCoordinate e ((C.d (n + 1) n).hom.dualMap β) := by
  rw [scalarConeTopDualCoordinate_apply]
  exact scalarConeTopBoundary_eval C r n α β (e.symm 1)
theorem scalarConeFirstTopBoundary_eval
    (C : ChainComplex (ModuleCat.{u} R) ℕ) (r : R)
    (α : Module.Dual R (C.X 0)) (t : C.X 0) :
    (((W30.scalarConeComplex C r).d 1 0).hom.dualMap α) (0, t) = r * α t := by
  change α ((C.d 1 0).hom 0 + r • t) = r * α t
  simp only [map_zero, zero_add, map_smul, smul_eq_mul]
end PiExponentSiegelAux.W31
end
end OAI
end

-- === MOD 296: OAI.NumberTheory.PiExponent.LocalAlgebra.RegularSequenceAugmentation ===
section
namespace OAI
namespace PiExponentSiegelAux.W30
variable {R X Y : Type*} [CommRing R]
variable [AddCommGroup X] [AddCommGroup Y] [Module R X] [Module R Y]
theorem coneBottom_range_eq_sup (g : Y →ₗ[R] R) (r : R) (I : Ideal R)
    (hg : LinearMap.range g = I) :
    LinearMap.range (coneBottom g r) = I ⊔ Ideal.span {r} := by
  have heq : coneBottom g r = g.coprod (r • LinearMap.id) := rfl
  rw [heq, LinearMap.range_coprod, hg]
  congr 1
  ext z
  simp only [LinearMap.mem_range, LinearMap.smul_apply, LinearMap.id_apply,
    smul_eq_mul, Ideal.mem_span_singleton, dvd_def]
  exact exists_congr (fun _ => eq_comm)
theorem coneBottom_range_eq_append_quotient_kernel (g : Y →ₗ[R] R)
    (xs : List R) (r : R) (hg : LinearMap.range g = Ideal.ofList xs) :
    LinearMap.range (coneBottom g r) = LinearMap.ker (Ideal.ofList (xs ++ [r])).mkQ := by
  rw [Submodule.ker_mkQ, coneBottom_range_eq_sup g r _ hg,
    Ideal.ofList_append, Ideal.ofList_singleton]
theorem regular_sequence_prefix_quotient (xs : List R)
    (hreg : RingTheory.Sequence.IsRegular R xs) (i : ℕ) (hi : i < xs.length) :
    IsSMulRegular (R ⧸ Ideal.ofList (xs.take i)) xs[i] := by
  have hI : (Ideal.ofList (xs.take i) • (⊤ : Submodule R R)) =
      Ideal.ofList (xs.take i) := by
    change Ideal.ofList (xs.take i) * ⊤ = Ideal.ofList (xs.take i)
    exact Ideal.mul_top _
  have h := hreg.toIsWeaklyRegular.regular_mod_prev i hi
  rw [hI] at h
  exact h
theorem regular_sequence_cone_bottom_exact (xs : List R)
    (hreg : RingTheory.Sequence.IsRegular R xs) (i : ℕ) (hi : i < xs.length)
    (f : X →ₗ[R] Y) (g : Y →ₗ[R] R)
    (hfg : LinearMap.range f = LinearMap.ker g)
    (hg : LinearMap.range g = Ideal.ofList (xs.take i)) :
    LinearMap.range (coneDifferential f g xs[i]) =
      LinearMap.ker (coneBottom g xs[i]) := by
  apply coneBottom_exact f g (Ideal.ofList (xs.take i)).mkQ xs[i] hfg
  · simpa only [Submodule.ker_mkQ] using hg
  · exact regular_sequence_prefix_quotient xs hreg i hi
theorem appended_augmentation_surjective (xs : List R) (r : R) :
    Function.Surjective (Ideal.ofList (xs ++ [r])).mkQ :=
  Submodule.mkQ_surjective _
end PiExponentSiegelAux.W30
end OAI
end

-- === MOD 297: OAI.NumberTheory.PiExponent.LocalAlgebra.KoszulTopAugmentation ===
section
namespace OAI
namespace PiExponentSiegelAux.W30
open Module
variable {R A B C : Type*} [CommRing R]
variable [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
variable [Module R A] [Module R B] [Module R C]
lemma range_comp_eq_of_surjective (f : B →ₗ[R] C) (g : A →ₗ[R] B)
    (hg : Function.Surjective g) : LinearMap.range (f.comp g) = LinearMap.range f := by
  ext c
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨g a, rfl⟩
  · rintro ⟨b, rfl⟩
    obtain ⟨a, rfl⟩ := hg b
    exact ⟨a, rfl⟩
theorem scalar_sub_range (e : A ≃ₗ[R] R) (g : B →ₗ[R] R) (r : R)
    (I : Ideal R) (hg : LinearMap.range g = I) :
    LinearMap.range
      (r • e.toLinearMap.comp (LinearMap.fst R A B) -
        g.comp (LinearMap.snd R A B)) = I ⊔ Ideal.span {r} := by
  let T : (A × B) →ₗ[R] (B × R) :=
    (-(LinearMap.snd R A B)).prod (e.toLinearMap.comp (LinearMap.fst R A B))
  have hT : Function.Surjective T := by
    rintro ⟨b, z⟩
    refine ⟨(e.symm z, -b), ?_⟩
    change (-(-b), e (e.symm z)) = (b, z)
    simp only [neg_neg, e.apply_symm_apply]
  have hmap : r • e.toLinearMap.comp (LinearMap.fst R A B) -
      g.comp (LinearMap.snd R A B) = (coneBottom g r).comp T := by
    apply LinearMap.ext
    rintro ⟨a, b⟩
    change r • e a - g b = g (-b) + r • e a
    rw [map_neg]
    abel
  rw [hmap, range_comp_eq_of_surjective _ _ hT, coneBottom_range_eq_sup g r I hg]
universe u
variable {S : Type u} [CommRing S]
theorem scalarCone_top_dual_image
    (P : ChainComplex (ModuleCat.{u} S) ℕ) (r : S) (n : ℕ)
    (hbound : ∀ k, n + 1 < k → Subsingleton (P.X k))
    (e : P.X (n + 1) ≃ₗ[S] S) (I : Ideal S)
    (hI : LinearMap.range
      ((W31.topDualCoordinate e).toLinearMap.comp (P.d (n + 1) n).hom.dualMap) = I) :
    LinearMap.range
      ((W31.scalarConeTopDualCoordinate P r (n + 1) hbound e).toLinearMap.comp
        ((scalarConeComplex P r).d (n + 2) (n + 1)).hom.dualMap) =
      I ⊔ Ideal.span {r} := by
  let E := dualProdDualEquivDual S (P.X (n + 1)) (P.X n)
  let F := (W31.scalarConeTopDualCoordinate P r (n + 1) hbound e).toLinearMap.comp
    ((scalarConeComplex P r).d (n + 2) (n + 1)).hom.dualMap
  have hmap : F.comp E.toLinearMap =
      r • (W31.topDualCoordinate e).toLinearMap.comp
          (LinearMap.fst S (Dual S (P.X (n + 1))) (Dual S (P.X n))) -
        ((W31.topDualCoordinate e).toLinearMap.comp (P.d (n + 1) n).hom.dualMap).comp
          (LinearMap.snd S (Dual S (P.X (n + 1))) (Dual S (P.X n))) := by
    apply LinearMap.ext
    rintro ⟨α, β⟩
    exact W31.scalarConeTopDualCoordinate_boundary P r n hbound e α β
  change LinearMap.range F = _
  rw [← range_comp_eq_of_surjective F E.toLinearMap E.surjective, hmap]
  exact scalar_sub_range (W31.topDualCoordinate e) _ r I hI
end PiExponentSiegelAux.W30
end OAI
end

-- === MOD 298: OAI.NumberTheory.PiExponent.LocalAlgebra.KoszulDualInitial ===
section
namespace OAI
namespace PiExponentSiegelAux.W30
open Module
variable {R A B : Type*} [CommRing R]
variable [AddCommGroup A] [AddCommGroup B] [Module R A] [Module R B]
theorem regular_on_dual (r : R) (hr : IsSMulRegular R r) :
    IsSMulRegular (Dual R A) r := by
  intro α β h
  apply LinearMap.ext
  intro a
  apply hr
  exact congrArg (fun φ : Dual R A => φ a) h
theorem coordinate_quotient_exact (f : A →ₗ[R] B) (e : B ≃ₗ[R] R)
    (I : Ideal R) (hI : LinearMap.range (e.toLinearMap.comp f) = I) :
    LinearMap.range f = LinearMap.ker (I.mkQ.comp e.toLinearMap) := by
  ext b
  constructor
  · rintro ⟨a, rfl⟩
    change I.mkQ (e (f a)) = 0
    apply (Submodule.Quotient.mk_eq_zero I).mpr
    rw [← hI]
    exact ⟨a, rfl⟩
  · intro hb
    have hm : e b ∈ I := (Submodule.Quotient.mk_eq_zero I).mp hb
    rw [← hI] at hm
    obtain ⟨a, ha⟩ := hm
    exact ⟨a, e.injective ha⟩
theorem coordinate_quotient_surjective (e : B ≃ₗ[R] R) (I : Ideal R) :
    Function.Surjective (I.mkQ.comp e.toLinearMap) :=
  I.mkQ_surjective.comp e.surjective
universe u
variable {S : Type u} [CommRing S]
theorem scalarCone_dual_zero_injective_of_regular
    (P : ChainComplex (ModuleCat.{u} S) ℕ) (r : S) (hr : IsSMulRegular S r) :
    Function.Injective ((scalarConeComplex P r).d 1 0).hom.dualMap := by
  have hd : (scalarConeComplex P r).d 1 0 = scalarConeMap P r 0 :=
    ChainComplex.of_d (scalarConeObject P) (scalarConeMap P r) 0
  rw [hd]
  change Function.Injective (coneBottom (P.d 1 0).hom r).dualMap
  intro α β h
  apply dualConeBottom_injective_of_regular (P.d 1 0).hom r (regular_on_dual r hr)
  apply (dualProdDualEquivDual S (P.X 1) (P.X 0)).injective
  have he (φ : Dual S (P.X 0)) :
      (dualProdDualEquivDual S (P.X 1) (P.X 0)) (dualConeBottom (P.d 1 0).hom r φ) =
        (coneBottom (P.d 1 0).hom r).dualMap φ :=
    LinearMap.congr_fun (coneBottom_dual_equiv (P.d 1 0).hom r) φ
  rw [he, he]
  exact h
theorem scalarCone_dual_zero_injective
    (P : ChainComplex (ModuleCat.{u} S) ℕ) (r : S)
    (hinj : Function.Injective (P.d 1 0).hom.dualMap) :
    Function.Injective ((scalarConeComplex P r).d 1 0).hom.dualMap := by
  have hd : (scalarConeComplex P r).d 1 0 = scalarConeMap P r 0 :=
    ChainComplex.of_d (scalarConeObject P) (scalarConeMap P r) 0
  rw [hd]
  change Function.Injective (coneBottom (P.d 1 0).hom r).dualMap
  intro α β h
  apply dualConeBottom_injective (P.d 1 0).hom r hinj
  apply (dualProdDualEquivDual S (P.X 1) (P.X 0)).injective
  have he (φ : Dual S (P.X 0)) :
      (dualProdDualEquivDual S (P.X 1) (P.X 0)) (dualConeBottom (P.d 1 0).hom r φ) =
        (coneBottom (P.d 1 0).hom r).dualMap φ :=
    LinearMap.congr_fun (coneBottom_dual_equiv (P.d 1 0).hom r) φ
  rw [he, he]
  exact h
theorem scalarCone_first_top_dual_image
    (P : ChainComplex (ModuleCat.{u} S) ℕ) (r : S)
    (hbound : ∀ k, 0 < k → Subsingleton (P.X k)) (e : P.X 0 ≃ₗ[S] S) :
    LinearMap.range
      ((W31.scalarConeTopDualCoordinate P r 0 hbound e).toLinearMap.comp
        ((scalarConeComplex P r).d 1 0).hom.dualMap) = Ideal.span {r} := by
  have he (α : Dual S (P.X 0)) :
      W31.scalarConeTopDualCoordinate P r 0 hbound e
        (((scalarConeComplex P r).d 1 0).hom.dualMap α) =
          r * W31.topDualCoordinate e α := by
    rw [W31.scalarConeTopDualCoordinate_apply]
    exact W31.scalarConeFirstTopBoundary_eval P r α (e.symm 1)
  ext z
  rw [LinearMap.mem_range, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨α, hα⟩
    refine ⟨W31.topDualCoordinate e α, ?_⟩
    exact hα.symm.trans (he α)
  · rintro ⟨a, ha⟩
    refine ⟨(W31.topDualCoordinate e).symm a, ?_⟩
    change W31.scalarConeTopDualCoordinate P r 0 hbound e
      (((scalarConeComplex P r).d 1 0).hom.dualMap ((W31.topDualCoordinate e).symm a)) = z
    rw [he, LinearEquiv.apply_symm_apply]
    exact ha.symm
end PiExponentSiegelAux.W30
end OAI
end

-- === MOD 299: OAI.NumberTheory.PiExponent.LocalAlgebra.KoszulDualEndpoint ===
section
namespace OAI
namespace PiExponentSiegelAux.W30
open Module
variable {R X Y Z W Q : Type*} [CommRing R]
variable [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] [AddCommGroup W]
variable [AddCommGroup Q]
variable [Module R X] [Module R Y] [Module R Z] [Module R W] [Module R Q]
theorem dualCone_endpoint_exact (f : X →ₗ[R] Y) (g : Y →ₗ[R] Z)
    (h : Z →ₗ[R] W) (r : R) (π : Dual R Y →ₗ[R] Q)
    (hfg : f.dualMap.comp g.dualMap = 0)
    (hgh : g.dualMap.comp h.dualMap = 0)
    (hhg : LinearMap.range h.dualMap = LinearMap.ker g.dualMap)
    (hgπ : LinearMap.range g.dualMap = LinearMap.ker π)
    (hr : IsSMulRegular Q r) :
    LinearMap.range (dualConeDifferential g h r) =
      LinearMap.ker (dualConeDifferential f g r) := by
  ext ab
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨⟨α, β⟩, rfl⟩
    apply Prod.ext
    · exact LinearMap.congr_fun hfg α
    · change r • g.dualMap α - g.dualMap (r • α - h.dualMap β) = 0
      have hz : g.dualMap (h.dualMap β) = 0 := LinearMap.congr_fun hgh β
      simp only [map_sub, map_smul, hz, sub_zero, sub_self]
  · intro hab
    have hb : r • ab.1 - g.dualMap ab.2 = 0 := congrArg Prod.snd hab
    have hπg : π (g.dualMap ab.2) = 0 :=
      LinearMap.congr_fun (comp_zero_of_range_eq_ker g.dualMap π hgπ) ab.2
    have hrπ : r • π ab.1 = 0 := by
      have h := congrArg π hb
      simpa only [map_sub, map_smul, hπg, sub_zero, map_zero] using h
    have hπa : π ab.1 = 0 := hr (by simpa only [smul_zero] using hrπ)
    have hamem : ab.1 ∈ LinearMap.range g.dualMap := by
      rw [hgπ]
      exact hπa
    obtain ⟨t, ht⟩ := LinearMap.mem_range.mp hamem
    have hcycle : g.dualMap (r • t - ab.2) = 0 := by
      simpa only [map_sub, map_smul, ht] using hb
    have hbmem : r • t - ab.2 ∈ LinearMap.range h.dualMap := by
      rw [hhg]
      exact hcycle
    obtain ⟨a, ha⟩ := LinearMap.mem_range.mp hbmem
    refine ⟨(t, a), ?_⟩
    apply Prod.ext
    · exact ht
    · change r • t - h.dualMap a = ab.2
      rw [ha]
      abel
end PiExponentSiegelAux.W30
end OAI
end

-- === MOD 300: OAI.NumberTheory.PiExponent.LocalAlgebra.KoszulDualStep ===
section
namespace OAI
namespace PiExponentSiegelAux.W30
open Module
universe u
variable {R : Type u} [CommRing R]
theorem chain_dual_comp_zero (P : ChainComplex (ModuleCat.{u} R) ℕ) (n : ℕ) :
    (P.d (n + 2) (n + 1)).hom.dualMap.comp (P.d (n + 1) n).hom.dualMap = 0 := by
  apply LinearMap.ext
  intro α
  apply LinearMap.ext
  intro x
  change α ((P.d (n + 1) n).hom ((P.d (n + 2) (n + 1)).hom x)) = 0
  have hz : (P.d (n + 1) n).hom ((P.d (n + 2) (n + 1)).hom x) = 0 :=
    LinearMap.congr_fun (chain_linear_comp_zero P n) x
  rw [hz, map_zero]
theorem scalarCone_dual_endpoint_exact
    {Q : Type u} [AddCommGroup Q] [Module R Q]
    (P : ChainComplex (ModuleCat.{u} R) ℕ) (r : R) (n : ℕ)
    (π : Dual R (P.X (n + 2)) →ₗ[R] Q)
    (hlo : LinearMap.range (P.d (n + 1) n).hom.dualMap =
      LinearMap.ker (P.d (n + 2) (n + 1)).hom.dualMap)
    (hπ : LinearMap.range (P.d (n + 2) (n + 1)).hom.dualMap = LinearMap.ker π)
    (hr : IsSMulRegular Q r) :
    LinearMap.range ((scalarConeComplex P r).d (n + 2) (n + 1)).hom.dualMap =
      LinearMap.ker ((scalarConeComplex P r).d (n + 3) (n + 2)).hom.dualMap := by
  apply exact_of_equivalences
    (((scalarConeComplex P r).d (n + 2) (n + 1)).hom.dualMap)
    (((scalarConeComplex P r).d (n + 3) (n + 2)).hom.dualMap)
    (dualConeDifferential (P.d (n + 2) (n + 1)).hom (P.d (n + 1) n).hom r)
    (dualConeDifferential (P.d (n + 3) (n + 2)).hom (P.d (n + 2) (n + 1)).hom r)
    (dualProdDualEquivDual R (P.X (n + 1)) (P.X n))
    (dualProdDualEquivDual R (P.X (n + 2)) (P.X (n + 1)))
    (dualProdDualEquivDual R (P.X (n + 3)) (P.X (n + 2)))
  · have hd : (scalarConeComplex P r).d (n + 2) (n + 1) = scalarConeMap P r (n + 1) :=
      ChainComplex.of_d (scalarConeObject P) (scalarConeMap P r) (n + 1)
    rw [hd]
    exact coneDifferential_dual_equiv (P.d (n + 2) (n + 1)).hom (P.d (n + 1) n).hom r
  · have hd : (scalarConeComplex P r).d (n + 3) (n + 2) = scalarConeMap P r (n + 2) :=
      ChainComplex.of_d (scalarConeObject P) (scalarConeMap P r) (n + 2)
    rw [hd]
    exact coneDifferential_dual_equiv (P.d (n + 3) (n + 2)).hom (P.d (n + 2) (n + 1)).hom r
  · exact dualCone_endpoint_exact _ _ _ r π
      (chain_dual_comp_zero P (n + 1)) (chain_dual_comp_zero P n) hlo hπ hr
theorem scalarCone_dual_one_endpoint_exact
    {Q : Type u} [AddCommGroup Q] [Module R Q]
    (P : ChainComplex (ModuleCat.{u} R) ℕ) (r : R)
    (π : Dual R (P.X 1) →ₗ[R] Q)
    (hπ : LinearMap.range (P.d 1 0).hom.dualMap = LinearMap.ker π)
    (hinj : Function.Injective (P.d 1 0).hom.dualMap)
    (hr : IsSMulRegular Q r) :
    LinearMap.range ((scalarConeComplex P r).d 1 0).hom.dualMap =
      LinearMap.ker ((scalarConeComplex P r).d 2 1).hom.dualMap := by
  apply exact_of_equivalences
    (((scalarConeComplex P r).d 1 0).hom.dualMap)
    (((scalarConeComplex P r).d 2 1).hom.dualMap)
    (dualConeBottom (P.d 1 0).hom r)
    (dualConeDifferential (P.d 2 1).hom (P.d 1 0).hom r)
    (LinearEquiv.refl R (Dual R (P.X 0)))
    (dualProdDualEquivDual R (P.X 1) (P.X 0))
    (dualProdDualEquivDual R (P.X 2) (P.X 1))
  · have hd : (scalarConeComplex P r).d 1 0 = scalarConeMap P r 0 :=
      ChainComplex.of_d (scalarConeObject P) (scalarConeMap P r) 0
    rw [hd]
    exact coneBottom_dual_equiv (P.d 1 0).hom r
  · have hd : (scalarConeComplex P r).d 2 1 = scalarConeMap P r 1 :=
      ChainComplex.of_d (scalarConeObject P) (scalarConeMap P r) 1
    rw [hd]
    exact coneDifferential_dual_equiv (P.d 2 1).hom (P.d 1 0).hom r
  · exact dualConeBottom_endpoint_exact _ _ r π (chain_dual_comp_zero P 0) hπ hinj hr
theorem scalarCone_dual_low_exact
    {Q : Type u} [AddCommGroup Q] [Module R Q]
    (P : ChainComplex (ModuleCat.{u} R) ℕ) (r : R) (n : ℕ)
    (π : Dual R (P.X (n + 1)) →ₗ[R] Q)
    (hinj : Function.Injective (P.d 1 0).hom.dualMap)
    (hlow : ∀ k, k < n → LinearMap.range (P.d (k + 1) k).hom.dualMap =
      LinearMap.ker (P.d (k + 2) (k + 1)).hom.dualMap)
    (hπ : LinearMap.range (P.d (n + 1) n).hom.dualMap = LinearMap.ker π)
    (hr : IsSMulRegular Q r) :
    ∀ k, k < n + 1 →
      LinearMap.range ((scalarConeComplex P r).d (k + 1) k).hom.dualMap =
        LinearMap.ker ((scalarConeComplex P r).d (k + 2) (k + 1)).hom.dualMap := by
  intro k hk
  by_cases hkn : k < n
  · cases k with
    | zero => exact scalarCone_dual_one_exact P r (hlow 0 hkn) hinj
    | succ k =>
      exact scalarCone_dual_interior_exact P r k (hlow k (by omega))
        (hlow (k + 1) hkn)
  · have hkn : k = n := by omega
    subst k
    cases n with
    | zero => exact scalarCone_dual_one_endpoint_exact P r π hπ hinj hr
    | succ n =>
      exact scalarCone_dual_endpoint_exact P r n π (hlow n (by omega)) hπ hr
end PiExponentSiegelAux.W30
end OAI
end

-- === MOD 301: OAI.NumberTheory.PiExponent.LocalAlgebra.RegularSequenceQuotientTail ===
section
namespace OAI
noncomputable section
namespace PiExponentJets.RegularSequenceQuotientTail
open RingTheory.Sequence
open scoped Pointwise
variable {R : Type*} [CommRing R]
theorem principal_image_eq_scalar_top (I : Ideal R) (r : R) :
    Submodule.map I.mkQ (Ideal.span ({r} : Set R)) = r • (⊤ : Submodule R (R ⧸ I)) := by
  have h : r • (⊤ : Ideal R) = Ideal.span ({r} : Set R) := by
    rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top]
  rw [← h, Submodule.map_pointwise_smul, Submodule.map_top, Submodule.range_mkQ]
public def quotientTailEquiv (I : Ideal R) (r : R) :
    QuotSMulTop r (R ⧸ I) ≃ₗ[R] R ⧸ (I ⊔ Ideal.span ({r} : Set R)) :=
  (Submodule.quotEquivOfEq _ _ (principal_image_eq_scalar_top I r).symm).trans
    (Submodule.quotientQuotientEquivQuotientSup I (Ideal.span ({r} : Set R)))
@[simp] theorem quotientTailEquiv_mk (I : Ideal R) (r a : R) :
    quotientTailEquiv I r (Submodule.Quotient.mk (Ideal.Quotient.mk I a)) =
      Ideal.Quotient.mk (I ⊔ Ideal.span ({r} : Set R)) a := rfl
theorem regular_quotient_cons_iff (I : Ideal R) (r : R) (rs : List R) :
    IsRegular (R ⧸ I) (r :: rs) ↔
      IsSMulRegular (R ⧸ I) r ∧
        IsRegular (R ⧸ (I ⊔ Ideal.span ({r} : Set R))) rs := by
  rw [isRegular_cons_iff]
  exact and_congr_right' ((quotientTailEquiv I r).isRegular_congr rs)
theorem regular_quotient_tail (I : Ideal R) (r : R) (rs : List R)
    (h : IsRegular (R ⧸ I) (r :: rs)) :
    IsRegular (R ⧸ (I ⊔ Ideal.span ({r} : Set R))) rs :=
  ((regular_quotient_cons_iff I r rs).mp h).2
theorem weaklyRegular_quotient_tail (I : Ideal R) (r : R) (rs : List R)
    (h : IsWeaklyRegular (R ⧸ I) (r :: rs)) :
    IsWeaklyRegular (R ⧸ (I ⊔ Ideal.span ({r} : Set R))) rs := by
  exact ((quotientTailEquiv I r).isWeaklyRegular_congr rs).mp
    ((isWeaklyRegular_cons_iff (R ⧸ I) r rs).mp h).2
theorem regular_map_quotient_iff (I : Ideal R) (rs : List R) :
    IsRegular (R ⧸ I) (rs.map (Ideal.Quotient.mk I)) ↔
      IsRegular (R ⧸ I) rs := by
  symm
  apply (AddEquiv.refl (R ⧸ I)).isRegular_congr
  apply List.forall₂_map_right_iff.mpr
  apply List.forall₂_same.mpr
  intro a _ z
  induction z using Submodule.Quotient.induction_on with
  | H z => rfl
theorem regular_mapped_quotient_tail (I : Ideal R) (r : R) (rs : List R)
    (h : IsRegular (R ⧸ I) ((r :: rs).map (Ideal.Quotient.mk I))) :
    IsRegular (R ⧸ (I ⊔ Ideal.span ({r} : Set R)))
      (rs.map (Ideal.Quotient.mk (I ⊔ Ideal.span ({r} : Set R)))) := by
  apply (regular_map_quotient_iff _ _).mpr
  exact regular_quotient_tail I r rs ((regular_map_quotient_iff I (r :: rs)).mp h)
end PiExponentJets.RegularSequenceQuotientTail
end
end OAI
end

-- === MOD 302: OAI.NumberTheory.PiExponent.LocalAlgebra.RegularSequenceDualExactness ===
section
namespace OAI
noncomputable section
namespace PiExponentSiegelAux.W30
open Module
open scoped Pointwise
universe u
variable {R : Type u} [CommRing R]
theorem iterateScalarCones_dual_low_exact (rs : List R) (n : ℕ)
    (P : ChainComplex (ModuleCat.{u} R) ℕ) (I : Ideal R)
    (e : P.X (n + 1) ≃ₗ[R] R)
    (hbound : ∀ k, n + 1 < k → Subsingleton (P.X k))
    (hinj : Function.Injective (P.d 1 0).hom.dualMap)
    (hlow : ∀ k, k < n → LinearMap.range (P.d (k + 1) k).hom.dualMap =
      LinearMap.ker (P.d (k + 2) (k + 1)).hom.dualMap)
    (hI : LinearMap.range
      ((W31.topDualCoordinate e).toLinearMap.comp (P.d (n + 1) n).hom.dualMap) = I)
    (hreg : RingTheory.Sequence.IsRegular (R ⧸ I) rs) :
    ∀ k, k + 1 < n + 1 + rs.length →
      LinearMap.range ((iterateScalarCones P rs).d (k + 1) k).hom.dualMap =
        LinearMap.ker ((iterateScalarCones P rs).d (k + 2) (k + 1)).hom.dualMap := by
  induction rs generalizing n P I with
  | nil =>
    intro k hk
    exact hlow k (by simpa using hk)
  | cons r rs ih =>
    let P' := scalarConeComplex P r
    let I' := I ⊔ Ideal.span {r}
    let e' : P'.X (n + 2) ≃ₗ[R] R :=
      (W31.scalarConeTopEquiv P r (n + 1) hbound).trans e
    let π : Dual R (P.X (n + 1)) →ₗ[R] (R ⧸ I) :=
      I.mkQ.comp (W31.topDualCoordinate e).toLinearMap
    have hπ : LinearMap.range (P.d (n + 1) n).hom.dualMap = LinearMap.ker π :=
      coordinate_quotient_exact _ (W31.topDualCoordinate e) I hI
    have hr : IsSMulRegular (R ⧸ I) r :=
      ((RingTheory.Sequence.isRegular_cons_iff (R ⧸ I) r rs).mp hreg).1
    have htail : RingTheory.Sequence.IsRegular (R ⧸ I') rs :=
      PiExponentJets.RegularSequenceQuotientTail.regular_quotient_tail I r rs hreg
    have hbound' : ∀ k, n + 2 < k → Subsingleton (P'.X k) :=
      scalarCone_bounded P r (n + 1) hbound
    have hinj' : Function.Injective (P'.d 1 0).hom.dualMap :=
      scalarCone_dual_zero_injective P r hinj
    have hlow' : ∀ k, k < n + 1 → LinearMap.range (P'.d (k + 1) k).hom.dualMap =
        LinearMap.ker (P'.d (k + 2) (k + 1)).hom.dualMap :=
      scalarCone_dual_low_exact P r n π hinj hlow hπ hr
    have hI' : LinearMap.range
        ((W31.topDualCoordinate e').toLinearMap.comp (P'.d (n + 2) (n + 1)).hom.dualMap) = I' :=
      scalarCone_top_dual_image P r n hbound e I hI
    have h := ih (n + 1) P' I' e' hbound' hinj' hlow' hI' htail
    intro k hk
    exact h k (by simp only [List.length_cons] at hk; omega)
theorem regularSequenceComplex_dual_low_exact (rs : List R)
    (hreg : RingTheory.Sequence.IsRegular R rs) (n : ℕ) (hn : n + 1 < rs.length) :
    LinearMap.range ((regularSequenceComplex rs).d (n + 1) n).hom.dualMap =
      LinearMap.ker ((regularSequenceComplex rs).d (n + 2) (n + 1)).hom.dualMap := by
  cases rs with
  | nil => simp at hn
  | cons r rs =>
    obtain ⟨hr, htail⟩ := (RingTheory.Sequence.isRegular_cons_iff R r rs).mp hreg
    have hJ : r • (⊤ : Submodule R R) = Ideal.span ({r} : Set R) := by
      rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul]
      exact Ideal.mul_top _
    change RingTheory.Sequence.IsRegular (R ⧸ (r • (⊤ : Submodule R R))) rs at htail
    rw [hJ] at htail
    let E := emptyKoszulComplex (R := R)
    have hb : ∀ k, 0 < k → Subsingleton (E.X k) :=
      fun k hk => regularSequenceComplex_bounded ([] : List R) k hk
    let P := scalarConeComplex E r
    let e : P.X 1 ≃ₗ[R] R :=
      (W31.scalarConeTopEquiv E r 0 hb).trans (LinearEquiv.refl R R)
    have hbound : ∀ k, 1 < k → Subsingleton (P.X k) :=
      scalarCone_bounded E r 0 hb
    have hinj : Function.Injective (P.d 1 0).hom.dualMap :=
      scalarCone_dual_zero_injective_of_regular E r hr
    have hlow : ∀ k, k < 0 → LinearMap.range (P.d (k + 1) k).hom.dualMap =
        LinearMap.ker (P.d (k + 2) (k + 1)).hom.dualMap := by
      intro k hk
      omega
    have hI : LinearMap.range
        ((W31.topDualCoordinate e).toLinearMap.comp (P.d 1 0).hom.dualMap) =
          Ideal.span ({r} : Set R) :=
      scalarCone_first_top_dual_image E r hb (LinearEquiv.refl R R)
    have h := iterateScalarCones_dual_low_exact rs 0 P (Ideal.span {r})
      e hbound hinj hlow hI htail
    exact h n (by simp only [List.length_cons] at hn; omega)
end PiExponentSiegelAux.W30
end
end OAI
end

-- === MOD 303: OAI.NumberTheory.PiExponent.LocalAlgebra.RegularSequenceHomZero ===
section
namespace OAI
namespace PiExponentSiegelAux.W30
open Module
variable {R : Type*} [CommRing R]
theorem quotient_dual_eq_zero_of_regular (I : Ideal R) (r : R) (hrI : r ∈ I)
    (hr : IsSMulRegular R r) (φ : Dual R (R ⧸ I)) : φ = 0 := by
  apply LinearMap.ext
  intro x
  apply hr
  change r • φ x = r • (0 : R)
  rw [smul_zero, ← φ.map_smul]
  have hx : r • x = 0 := by
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective I x
    change r • (Submodule.Quotient.mk a : R ⧸ I) = 0
    rw [← Submodule.Quotient.mk_smul I]
    apply (Submodule.Quotient.mk_eq_zero I).mpr
    simpa only [smul_eq_mul, mul_comm] using I.smul_mem a hrI
  rw [hx, map_zero]
theorem regularSequenceQuotient_dual_subsingleton (rs : List R)
    (hreg : RingTheory.Sequence.IsRegular R rs) (hne : rs ≠ []) :
    Subsingleton (Dual R (R ⧸ Ideal.ofList rs)) := by
  cases rs with
  | nil => exact (hne rfl).elim
  | cons r rs =>
    apply subsingleton_of_forall_eq 0
    intro φ
    apply quotient_dual_eq_zero_of_regular (Ideal.ofList (r :: rs)) r
    · exact Ideal.subset_span (by simp)
    · exact ((RingTheory.Sequence.isRegular_cons_iff R r rs).mp hreg).1
end PiExponentSiegelAux.W30
end OAI
end

-- === MOD 304: OAI.NumberTheory.PiExponent.LocalAlgebra.RegularSequenceLowExt ===
section
namespace OAI
noncomputable section
namespace PiExponentSiegelAux.W30
open CategoryTheory CategoryTheory.Abelian
universe u
variable {R : Type u} [CommRing R]
theorem regularSequenceQuotientExt_positive_below_length (rs : List R)
    (hreg : RingTheory.Sequence.IsRegular R rs) (n : ℕ) (hn : n + 1 < rs.length) :
    Subsingleton (Ext (ModuleCat.of R (R ⧸ Ideal.ofList rs)) (ModuleCat.of R R) (n + 1)) :=
  W31.regularSequenceQuotientExt_of_dual_exact rs hreg n
    (regularSequenceComplex_dual_low_exact rs hreg n hn)
theorem regularSequenceQuotientExt_zero (rs : List R)
    (hreg : RingTheory.Sequence.IsRegular R rs) (hne : rs ≠ []) :
    Subsingleton (Ext (ModuleCat.of R (R ⧸ Ideal.ofList rs)) (ModuleCat.of R R) 0) := by
  let := regularSequenceQuotient_dual_subsingleton rs hreg hne
  refine ⟨fun a b => Ext.homEquiv₀.injective ?_⟩
  apply ModuleCat.hom_ext
  exact Subsingleton.elim _ _
theorem regularSequenceQuotientExt_below_length (rs : List R)
    (hreg : RingTheory.Sequence.IsRegular R rs) (n : ℕ) (hn : n < rs.length) :
    Subsingleton (Ext (ModuleCat.of R (R ⧸ Ideal.ofList rs)) (ModuleCat.of R R) n) := by
  cases n with
  | zero =>
    apply regularSequenceQuotientExt_zero rs hreg
    intro h
    simp [h] at hn
  | succ n => exact regularSequenceQuotientExt_positive_below_length rs hreg n hn
theorem residueFieldExt_below_regular_length [IsLocalRing R] (rs : List R)
    (hreg : RingTheory.Sequence.IsRegular R rs)
    (hmax : Ideal.ofList rs = IsLocalRing.maximalIdeal R)
    (n : ℕ) (hn : n < rs.length) :
    Subsingleton (Ext (ModuleCat.of R (IsLocalRing.ResidueField R)) (ModuleCat.of R R) n) := by
  change Subsingleton (Ext (ModuleCat.of R (R ⧸ IsLocalRing.maximalIdeal R)) (ModuleCat.of R R) n)
  rw [← hmax]
  exact regularSequenceQuotientExt_below_length rs hreg n hn
end PiExponentSiegelAux.W30
end
end OAI
end

-- === MOD 305: OAI.NumberTheory.PiExponent.Polynomials.PolynomialCoordinateMinpolyQuotient ===
section
namespace OAI
namespace PiExponentSiegel.W08
open Polynomial
variable {K : Type*} [Field K]
public noncomputable def coordinatePolynomialSplit (n : ℕ) :
    MvPolynomial (Fin (n + 1)) K ≃ₐ[K] Polynomial (MvPolynomial (Fin n) K) :=
  MvPolynomial.finSuccEquiv K n
public noncomputable def coordinateCoefficientSplit (n : ℕ) :
    MvPolynomial (Fin (n + 1)) K ≃ₐ[K] MvPolynomial (Fin n) K[X] :=
  (MvPolynomial.renameEquiv K (_root_.finSuccEquiv n)).trans
    (MvPolynomial.optionEquivRight K (Fin n))
@[simp] theorem coordinateCoefficientSplit_X_zero (n : ℕ) :
    coordinateCoefficientSplit (K := K) n (MvPolynomial.X 0) = MvPolynomial.C Polynomial.X := by
  simp [coordinateCoefficientSplit]
@[simp] theorem coordinateCoefficientSplit_X_succ (n : ℕ) (i : Fin n) :
    coordinateCoefficientSplit (K := K) n (MvPolynomial.X i.succ) = MvPolynomial.X i := by
  simp [coordinateCoefficientSplit]
@[simp] theorem coordinateCoefficientSplit_C (n : ℕ) (a : K) :
    coordinateCoefficientSplit n (MvPolynomial.C a) = MvPolynomial.C (Polynomial.C a) := by
  simp [coordinateCoefficientSplit]
theorem coordinateCoefficientSplit_aeval (n : ℕ) (f : K[X]) :
    coordinateCoefficientSplit n (Polynomial.aeval (MvPolynomial.X (0 : Fin (n+1))) f) =
      MvPolynomial.C f := by
  have h : (coordinateCoefficientSplit (K := K) n).toAlgHom.comp
      (Polynomial.aeval (MvPolynomial.X (0 : Fin (n+1)))) =
      IsScalarTower.toAlgHom K K[X] (MvPolynomial (Fin n) K[X]) := by
    apply Polynomial.algHom_ext
    change coordinateCoefficientSplit n
      (Polynomial.aeval (MvPolynomial.X (0 : Fin (n+1))) Polynomial.X) =
      MvPolynomial.C Polynomial.X
    rw [Polynomial.aeval_X, coordinateCoefficientSplit_X_zero]
  exact AlgHom.congr_fun h f
public noncomputable def coordinateMinpolyIdeal (n : ℕ) (f : K[X]) :
    Ideal (MvPolynomial (Fin (n + 1)) K) :=
  Ideal.span {Polynomial.aeval (MvPolynomial.X (0 : Fin (n+1))) f}
theorem coordinateMinpolyIdeal_map (n : ℕ) (f : K[X]) :
    (coordinateMinpolyIdeal n f).map (coordinateCoefficientSplit n).toRingEquiv.toRingHom =
      (Ideal.span {f}).map (MvPolynomial.C : K[X] →+* MvPolynomial (Fin n) K[X]) := by
  simp only [coordinateMinpolyIdeal, Ideal.map_span, Set.image_singleton]
  congr 1
  exact congrArg Set.singleton (coordinateCoefficientSplit_aeval n f)
public noncomputable def coefficientAdjoinRootQuotientEquiv (n : ℕ) (f : K[X]) :
    (MvPolynomial (Fin n) K[X] ⧸
      (Ideal.span {f}).map (MvPolynomial.C : K[X] →+* MvPolynomial (Fin n) K[X])) ≃ₐ[K]
      MvPolynomial (Fin n) (AdjoinRoot f) :=
  ((MvPolynomial.quotientEquivQuotientMvPolynomial
    (σ := Fin n) (Ideal.span {f} : Ideal K[X])).symm).restrictScalars K
@[simp] theorem coefficientAdjoinRootQuotientEquiv_mk (n : ℕ) (f : K[X])
    (p : MvPolynomial (Fin n) K[X]) :
    coefficientAdjoinRootQuotientEquiv n f (Ideal.Quotient.mk _ p) =
      MvPolynomial.map (AdjoinRoot.mk f) p := by
  rw [MvPolynomial.map_eq_eval₂Hom_C_comp]
  rfl
public noncomputable def coordinateMinpolyQuotientEquiv (n : ℕ) (f : K[X]) :
    (MvPolynomial (Fin (n + 1)) K ⧸ coordinateMinpolyIdeal n f) ≃ₐ[K]
      MvPolynomial (Fin n) (AdjoinRoot f) :=
  (Ideal.quotientEquivAlg (coordinateMinpolyIdeal n f) _
    (coordinateCoefficientSplit n) (coordinateMinpolyIdeal_map n f).symm).trans
      (coefficientAdjoinRootQuotientEquiv n f)
theorem coordinateMinpolyQuotientEquiv_mk (n : ℕ) (f : K[X])
    (p : MvPolynomial (Fin (n+1)) K) :
    coordinateMinpolyQuotientEquiv n f (Ideal.Quotient.mk _ p) =
      MvPolynomial.map (AdjoinRoot.mk f) (coordinateCoefficientSplit n p) := by
  change coefficientAdjoinRootQuotientEquiv n f
    (Ideal.Quotient.mk _ (coordinateCoefficientSplit n p)) = _
  exact coefficientAdjoinRootQuotientEquiv_mk n f (coordinateCoefficientSplit n p)
@[simp] theorem coordinateMinpolyQuotientEquiv_X_zero (n : ℕ) (f : K[X]) :
    coordinateMinpolyQuotientEquiv n f (Ideal.Quotient.mk _ (MvPolynomial.X 0)) =
      MvPolynomial.C (AdjoinRoot.root f) := by
  rw [coordinateMinpolyQuotientEquiv_mk, coordinateCoefficientSplit_X_zero]
  simp
@[simp] theorem coordinateMinpolyQuotientEquiv_X_succ (n : ℕ) (f : K[X]) (i : Fin n) :
    coordinateMinpolyQuotientEquiv n f (Ideal.Quotient.mk _ (MvPolynomial.X i.succ)) =
      MvPolynomial.X i := by
  rw [coordinateMinpolyQuotientEquiv_mk, coordinateCoefficientSplit_X_succ]
  simp
@[simp] theorem coordinateMinpolyQuotientEquiv_C (n : ℕ) (f : K[X]) (a : K) :
    coordinateMinpolyQuotientEquiv n f (Ideal.Quotient.mk _ (MvPolynomial.C a)) =
      MvPolynomial.C (algebraMap K (AdjoinRoot f) a) := by
  rw [coordinateMinpolyQuotientEquiv_mk, coordinateCoefficientSplit_C]
  simp
theorem coordinateMinpolyIdeal_le_of_mem_contraction (n : ℕ) (f : K[X])
    (m : Ideal (MvPolynomial (Fin (n+1)) K))
    (hf : f ∈ m.comap (Polynomial.aeval (MvPolynomial.X (0 : Fin (n+1)))).toRingHom) :
    coordinateMinpolyIdeal n f ≤ m := by
  apply Ideal.span_le.mpr
  intro p hp
  obtain rfl := Set.mem_singleton_iff.mp hp
  exact hf
end PiExponentSiegel.W08
end OAI
end

-- === MOD 306: OAI.NumberTheory.PiExponent.LocalAlgebra.TriangularLocalParameters ===
section
namespace OAI
noncomputable section
namespace PiExponentSiegel.W10.TriangularLocalParameters
open RingTheory.Sequence
open scoped Pointwise
variable {R S : Type*} [CommRing R] [CommRing S]
theorem scalar_top_eq_principal (r : R) :
    r • (⊤ : Ideal R) = Ideal.span {r} := by
  rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top]
public def principalModuleQuotientEquiv (π : R →+* S) (hπ : Function.Surjective π)
    (r : R) (hker : RingHom.ker π = Ideal.span {r}) : QuotSMulTop r R ≃+* S :=
  (Ideal.quotEquivOfEq ((scalar_top_eq_principal r).trans hker.symm)).trans
    (RingHom.quotientKerEquivOfSurjective hπ)
@[simp] theorem principalModuleQuotientEquiv_mk (π : R →+* S)
    (hπ : Function.Surjective π) (r : R) (hker : RingHom.ker π = Ideal.span {r}) (x : R) :
    principalModuleQuotientEquiv π hπ r hker (Submodule.Quotient.mk x) = π x := by
  change (RingHom.quotientKerEquivOfSurjective hπ)
    ((Ideal.quotEquivOfEq ((scalar_top_eq_principal r).trans hker.symm))
      (Ideal.Quotient.mk (r • (⊤ : Ideal R)) x)) = π x
  rw [Ideal.quotEquivOfEq_mk, RingHom.quotientKerEquivOfSurjective_apply_mk]
theorem regular_cons_of_principal_kernel (π : R →+* S) (hπ : Function.Surjective π)
    (r : R) (hker : RingHom.ker π = Ideal.span {r}) (hr : IsSMulRegular R r)
    (xs : List R) (hxs : IsRegular S (xs.map π)) : IsRegular R (r :: xs) := by
  let e := principalModuleQuotientEquiv π hπ r hker
  apply IsRegular.cons hr
  apply (e.toAddEquiv.isRegular_congr ?_).mpr hxs
  apply List.forall₂_map_right_iff.mpr
  apply List.forall₂_same.mpr
  intro a _ z
  induction z using Submodule.Quotient.induction_on with
  | H z =>
    change e (Submodule.Quotient.mk (a * z)) = π a * e (Submodule.Quotient.mk z)
    calc
      e (Submodule.Quotient.mk (a * z)) = π (a * z) :=
        principalModuleQuotientEquiv_mk π hπ r hker (a * z)
      _ = π a * π z := π.map_mul a z
      _ = π a * e (Submodule.Quotient.mk z) :=
        congrArg (fun y : S => π a * y)
          (principalModuleQuotientEquiv_mk π hπ r hker z).symm
theorem ofList_cons_eq_comap (π : R →+* S) (hπ : Function.Surjective π)
    (r : R) (hker : RingHom.ker π = Ideal.span {r}) (xs : List R) :
    Ideal.ofList (r :: xs) = Ideal.comap π (Ideal.ofList (xs.map π)) := by
  rw [← Ideal.map_ofList, Ideal.comap_map_of_surjective π hπ, Ideal.ofList_cons]
  change Ideal.span {r} ⊔ Ideal.ofList xs = Ideal.ofList xs ⊔ RingHom.ker π
  rw [hker, sup_comm]
theorem lift_parameters [IsLocalRing R] [IsLocalRing S]
    (π : R →+* S) (hπ : Function.Surjective π)
    (r : R) (hker : RingHom.ker π = Ideal.span {r}) (hr : IsSMulRegular R r)
    (ys : List S) (hys : IsRegular S ys)
    (hspan : Ideal.ofList ys = IsLocalRing.maximalIdeal S) :
    ∃ xs : List R, xs.length = ys.length + 1 ∧ IsRegular R xs ∧
      Ideal.ofList xs = IsLocalRing.maximalIdeal R := by
  obtain ⟨xs, hxs⟩ := (List.map_surjective_iff.mpr hπ) ys
  refine ⟨r :: xs, ?_, ?_, ?_⟩
  · simpa using congrArg (fun zs : List S => zs.length + 1) hxs
  · apply regular_cons_of_principal_kernel π hπ r hker hr xs
    simpa [hxs] using hys
  · rw [ofList_cons_eq_comap π hπ r hker xs, hxs, hspan]
    let : IsLocalHom π := IsLocalHom.of_surjective π hπ
    exact IsLocalRing.maximalIdeal_comap π
theorem regular_element_of_ne_zero [IsDomain R] (r : R) (hr : r ≠ 0) : IsSMulRegular R r :=
  fun _ _ h => mul_left_cancel₀ hr h
theorem singleton_parameter_regular [IsDomain R] [IsLocalRing R]
    (r : R) (hr : r ≠ 0) (hspan : Ideal.span {r} = IsLocalRing.maximalIdeal R) :
    IsRegular R [r] := by
  apply (IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal (M := R) ?_).mpr
  · exact (isWeaklyRegular_singleton_iff R r).mpr (regular_element_of_ne_zero r hr)
  · intro a ha
    have har : a = r := by simpa using ha
    subst a
    rw [← hspan]
    exact Ideal.subset_span (by simp)
section OneVariable
variable (K : Type*) [Field K] (m : Ideal (Polynomial K)) [m.IsMaximal]
public def firstPolynomial : Polynomial K := Submodule.IsPrincipal.generator m
theorem firstPolynomial_ne_zero : firstPolynomial K m ≠ 0 := by
  apply mt (Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero m).mpr
  exact Ring.ne_bot_of_isMaximal_of_not_isField (inferInstance : m.IsMaximal)
    (Polynomial.not_isField K)
public def firstLocalParameter : Localization.AtPrime m :=
  algebraMap (Polynomial K) (Localization.AtPrime m) (firstPolynomial K m)
theorem firstLocalParameter_ne_zero : firstLocalParameter K m ≠ 0 := by
  exact (FaithfulSMul.algebraMap_eq_zero_iff (Polynomial K) (Localization.AtPrime m)).not.mpr
    (firstPolynomial_ne_zero K m)
theorem firstLocalParameter_span :
    Ideal.span {firstLocalParameter K m} = IsLocalRing.maximalIdeal (Localization.AtPrime m) := by
  calc
    Ideal.span {firstLocalParameter K m} =
        (Ideal.span {Submodule.IsPrincipal.generator m}).map
          (algebraMap (Polynomial K) (Localization.AtPrime m)) := by
      rw [Ideal.map_span, Set.image_singleton]
      rfl
    _ = m.map (algebraMap (Polynomial K) (Localization.AtPrime m)) :=
      congrArg (Ideal.map (algebraMap (Polynomial K) (Localization.AtPrime m)))
        (Ideal.span_singleton_generator m)
    _ = IsLocalRing.maximalIdeal (Localization.AtPrime m) :=
      Localization.AtPrime.map_eq_maximalIdeal
theorem oneVariable_parameters :
    ∃ xs : List (Localization.AtPrime m), xs.length = 1 ∧
      IsRegular (Localization.AtPrime m) xs ∧
      Ideal.ofList xs = IsLocalRing.maximalIdeal (Localization.AtPrime m) := by
  refine ⟨[firstLocalParameter K m], rfl, ?_, ?_⟩
  · exact singleton_parameter_regular (firstLocalParameter K m)
      (firstLocalParameter_ne_zero K m) (firstLocalParameter_span K m)
  · rw [Ideal.ofList_singleton]
    exact firstLocalParameter_span K m
end OneVariable
section ZeroVariables
variable (K : Type*) [Field K] (m : Ideal (MvPolynomial (Fin 0) K)) [m.IsMaximal]
theorem zeroVariable_maximal_eq_bot : m = ⊥ := by
  apply le_antisymm
  · intro p hp
    obtain ⟨c, rfl⟩ := MvPolynomial.C_surjective (Fin 0) p
    by_cases hc : c = 0
    · simp [hc]
    · have hu : IsUnit (MvPolynomial.C c : MvPolynomial (Fin 0) K) :=
        (isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C
      exact False.elim ((inferInstance : m.IsMaximal).ne_top (m.eq_top_of_isUnit_mem hp hu))
  · exact bot_le
theorem zeroVariable_parameters :
    ∃ xs : List (Localization.AtPrime m), xs.length = 0 ∧
      IsRegular (Localization.AtPrime m) xs ∧
      Ideal.ofList xs = IsLocalRing.maximalIdeal (Localization.AtPrime m) := by
  refine ⟨[], rfl, IsRegular.nil _ _, ?_⟩
  rw [Ideal.ofList_nil, ← Localization.AtPrime.map_eq_maximalIdeal]
  simpa only [Ideal.map_bot] using
    (congrArg (Ideal.map
      (algebraMap (MvPolynomial (Fin 0) K) (Localization.AtPrime m)))
      (zeroVariable_maximal_eq_bot K m)).symm
end ZeroVariables
variable (K : Type*) [Field K] (n : ℕ)
    (m : Ideal (MvPolynomial (Fin (n + 1)) K)) [m.IsMaximal]
theorem maximal_coefficient_contraction {A : Type*} [CommRing A] [IsJacobsonRing A]
    (j : ℕ) (q : Ideal (MvPolynomial (Fin j) A)) [q.IsMaximal] :
    (q.comap (MvPolynomial.C : A →+* MvPolynomial (Fin j) A)).IsMaximal := by
  rw [← @Ideal.mk_ker _ _ q, RingHom.ker_eq_comap_bot, Ideal.comap_comap]
  let := (Ideal.bot_quotient_isMaximal_iff _).mpr (inferInstance : q.IsMaximal)
  exact Ideal.isMaximal_comap_of_isIntegral_of_isMaximal' _
    (MvPolynomial.quotient_mk_comp_C_isIntegral_of_isJacobsonRing q) ⊥
public def firstCoordinateContraction : Ideal (Polynomial K) :=
  m.comap (Polynomial.aeval (MvPolynomial.X (0 : Fin (n + 1)))).toRingHom
theorem firstCoordinateContraction_isMaximal : (firstCoordinateContraction K n m).IsMaximal := by
  let e := PiExponentSiegel.W08.coordinateCoefficientSplit (K := K) n
  let q := m.comap e.symm.toRingEquiv.toRingHom
  let : q.IsMaximal := Ideal.comap_isMaximal_of_surjective _ e.symm.surjective
  have he : e.symm.toRingEquiv.toRingHom.comp MvPolynomial.C =
      (Polynomial.aeval (MvPolynomial.X (0 : Fin (n + 1)))).toRingHom := by
    apply RingHom.ext
    intro f
    change e.symm (MvPolynomial.C f) =
      Polynomial.aeval (MvPolynomial.X (0 : Fin (n + 1))) f
    apply e.symm_apply_eq.mpr
    exact (PiExponentSiegel.W08.coordinateCoefficientSplit_aeval n f).symm
  have hq := maximal_coefficient_contraction n q
  simpa only [q, Ideal.comap_comap, he, firstCoordinateContraction] using hq
public def firstCoordinatePolynomial : Polynomial K :=
  Submodule.IsPrincipal.generator (firstCoordinateContraction K n m)
theorem firstCoordinatePolynomial_irreducible : Irreducible (firstCoordinatePolynomial K n m) := by
  let := firstCoordinateContraction_isMaximal K n m
  apply (Submodule.IsPrincipal.prime_generator_of_isPrime
    (firstCoordinateContraction K n m) ?_).irreducible
  exact Ring.ne_bot_of_isMaximal_of_not_isField
    (firstCoordinateContraction_isMaximal K n m) (Polynomial.not_isField K)
omit [m.IsMaximal] in
theorem firstCoordinatePolynomial_mem :
    firstCoordinatePolynomial K n m ∈ firstCoordinateContraction K n m :=
  Submodule.IsPrincipal.generator_mem _
omit [m.IsMaximal] in
theorem firstCoordinateIdeal_le :
    PiExponentSiegel.W08.coordinateMinpolyIdeal n (firstCoordinatePolynomial K n m) ≤ m :=
  PiExponentSiegel.W08.coordinateMinpolyIdeal_le_of_mem_contraction n
    (firstCoordinatePolynomial K n m) m (firstCoordinatePolynomial_mem K n m)
theorem firstCoordinateRelation_ne_zero :
    Polynomial.aeval (MvPolynomial.X (0 : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) K)
      (firstCoordinatePolynomial K n m) ≠ 0 := by
  intro h
  have h' := congrArg (PiExponentSiegel.W08.coordinateCoefficientSplit (K := K) n) h
  rw [PiExponentSiegel.W08.coordinateCoefficientSplit_aeval, map_zero] at h'
  apply (firstCoordinatePolynomial_irreducible K n m).ne_zero
  simpa using h'
end PiExponentSiegel.W10.TriangularLocalParameters
end
end OAI
end

-- === MOD 307: OAI.NumberTheory.PiExponent.LocalAlgebra.TriangularLocalParametersAssembly ===
section
namespace OAI
noncomputable section
namespace PiExponentSiegel.W10.TriangularLocalParameters
open RingTheory.Sequence
universe u
theorem polynomialMaximal_regularParameters (n : ℕ) :
    ∀ (K : Type u) [Field K] (m : Ideal (MvPolynomial (Fin n) K)) [m.IsMaximal],
      ∃ xs : List (Localization.AtPrime m), xs.length = n ∧
        IsRegular (Localization.AtPrime m) xs ∧
        Ideal.ofList xs = IsLocalRing.maximalIdeal (Localization.AtPrime m) := by
  induction n with
  | zero =>
    intro K _ m _
    exact zeroVariable_parameters K m
  | succ n ih =>
    intro K _ m _
    let A := MvPolynomial (Fin (n + 1)) K
    let f : Polynomial K := firstCoordinatePolynomial K n m
    let : Fact (Irreducible f) := ⟨firstCoordinatePolynomial_irreducible K n m⟩
    let I : Ideal A := PiExponentSiegel.W08.coordinateMinpolyIdeal n f
    have hI : I ≤ m := firstCoordinateIdeal_le K n m
    let e := (PiExponentSiegel.W08.coordinateMinpolyQuotientEquiv n f).toRingEquiv
    let qm := PiExponentSiegel.W23.quotientParameterPrime I m hI
    let p : Ideal (MvPolynomial (Fin n) (AdjoinRoot f)) := qm.map e.toRingHom
    let : p.IsMaximal := Ideal.IsMaximal.map_of_surjective_of_ker_le
      (f := e.toRingHom) (m := qm) e.surjective (by simp)
    obtain ⟨ys, hylen, hyreg, hyspan⟩ := ih (AdjoinRoot f) p
    let J : Ideal (Localization.AtPrime m) := PiExponentSiegel.W23.parameterLocalizedIdeal I m
    let E : (Localization.AtPrime m ⧸ J) ≃+* Localization.AtPrime p :=
      PiExponentSiegel.W23.localizationQuotientParametersEquivTrans I m hI e
    let π : Localization.AtPrime m →+* Localization.AtPrime p :=
      E.toRingHom.comp (Ideal.Quotient.mk J)
    have hπ : Function.Surjective π := E.surjective.comp Ideal.Quotient.mk_surjective
    let g : A := Polynomial.aeval (MvPolynomial.X (0 : Fin (n + 1))) f
    let r : Localization.AtPrime m := algebraMap A (Localization.AtPrime m) g
    have hg : g ≠ 0 := firstCoordinateRelation_ne_zero K n m
    have hr : r ≠ 0 :=
      (FaithfulSMul.algebraMap_eq_zero_iff A (Localization.AtPrime m)).not.mpr hg
    have hker : RingHom.ker π = Ideal.span {r} := by
      rw [show π = E.toRingHom.comp (Ideal.Quotient.mk J) from rfl,
        RingHom.ker_comp_of_injective _ E.injective, Ideal.mk_ker]
      change (Ideal.span {g}).map (algebraMap A (Localization.AtPrime m)) = Ideal.span {r}
      rw [Ideal.map_span, Set.image_singleton]
    obtain ⟨xs, hxlen, hxreg, hxspan⟩ := lift_parameters π hπ r hker
      (regular_element_of_ne_zero r hr) ys hyreg hyspan
    refine ⟨xs, ?_, hxreg, hxspan⟩
    simpa [hylen] using hxlen
end PiExponentSiegel.W10.TriangularLocalParameters
end
end OAI
end

-- === MOD 308: OAI.NumberTheory.PiExponent.LocalAlgebra.TriangularLocalParametersTransport ===
section
namespace OAI
noncomputable section
namespace PiExponentSiegel.W10.TriangularLocalParameters
open RingTheory.Sequence
variable {R S : Type*} [CommRing R] [CommRing S]
theorem regular_map_ringEquiv (e : R ≃+* S) (xs : List R)
    (hxs : IsRegular R xs) : IsRegular S (xs.map e.toRingHom) := by
  apply (e.toAddEquiv.isRegular_congr ?_).mp hxs
  apply List.forall₂_map_right_iff.mpr
  apply List.forall₂_same.mpr
  intro a _ z
  exact e.map_mul a z
theorem regularParameters_transport [IsLocalRing R] [IsLocalRing S]
    (e : R ≃+* S) (n : ℕ)
    (h : ∃ xs : List R, xs.length = n ∧ IsRegular R xs ∧
      Ideal.ofList xs = IsLocalRing.maximalIdeal R) :
    ∃ ys : List S, ys.length = n ∧ IsRegular S ys ∧
      Ideal.ofList ys = IsLocalRing.maximalIdeal S := by
  obtain ⟨xs, hlen, hreg, hspan⟩ := h
  refine ⟨xs.map e.toRingHom, ?_, regular_map_ringEquiv e xs hreg, ?_⟩
  · simpa using hlen
  · rw [← Ideal.map_ofList, hspan]
    exact IsLocalRing.map_maximalIdeal_of_surjective e.toRingHom e.surjective
theorem polynomialMaximal_regularParameters_of_ringEquiv (n : ℕ) (K : Type*) [Field K]
    (m : Ideal (MvPolynomial (Fin n) K)) [m.IsMaximal]
    [IsLocalRing R] (e : R ≃+* Localization.AtPrime m) :
    ∃ xs : List R, xs.length = n ∧ IsRegular R xs ∧
      Ideal.ofList xs = IsLocalRing.maximalIdeal R :=
  regularParameters_transport e.symm n (polynomialMaximal_regularParameters n K m)
end PiExponentSiegel.W10.TriangularLocalParameters
end
end OAI
end

-- === MOD 309: OAI.NumberTheory.PiExponent.Polynomials.PolynomialLocalRegularParameters ===
section
namespace OAI
noncomputable section
namespace PiExponentJets.PolynomialLocalResidueResolution
variable (K : Type*) [Field K] (n : ℕ)
variable (Q : Ideal (MvPolynomial (Fin n) K)) [Q.IsPrime]
theorem exists_regularParameters_actual_height :
    ∃ h : ℕ, Q.height = (h : ℕ∞) ∧
      ∃ xs : List (Localization.AtPrime Q),
        xs.length = h ∧ RingTheory.Sequence.IsRegular (Localization.AtPrime Q) xs ∧
        Ideal.ofList xs = IsLocalRing.maximalIdeal (Localization.AtPrime Q) := by
  classical
  obtain ⟨t, j, htfinite, hj, hcoord, ht⟩ := exists_coordinate_basis_indices K n Q
  let A := RemainingCoordinate j
  let F := SplitCoefficientField K t
  let Qs := coordinateSplitPrime K Q t j hj
  let hB := coordinateSplitPrime_basis K Q t j hj hcoord ht
  let m₀ := closedPolynomialIdeal K A t Qs hB
  let : m₀.IsMaximal := closedPolynomialIdeal_isMaximal K A t Qs hB
  let e₀ : Localization.AtPrime Q ≃+* Localization.AtPrime m₀ :=
    coordinateBasisClosedPointEquiv K Q t j hj hcoord ht
  let h := Fintype.card A
  let eFin : MvPolynomial A F ≃ₐ[F] MvPolynomial (Fin h) F :=
    MvPolynomial.renameEquiv F (Fintype.equivFin A)
  let m : Ideal (MvPolynomial (Fin h) F) := m₀.map eFin.toRingHom
  let : m.IsMaximal := (inferInstance : m₀.IsMaximal).map_bijective eFin.toRingHom eFin.bijective
  let e : Localization.AtPrime Q ≃+* Localization.AtPrime m :=
    e₀.trans (PiExponentSiegel.W23.atPrimeEquivOfRingEquiv eFin.toRingEquiv m₀)
  have hheight : Q.height = (h : ℕ∞) := by
    have he := ringKrullDim_eq_of_ringEquiv e
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q (Localization.AtPrime Q),
      IsLocalization.AtPrime.ringKrullDim_eq_height m (Localization.AtPrime m),
      PiExponentSiegelAux.W09.polynomialMaximal_height F h m] at he
    exact WithBot.coe_injective he
  refine ⟨h, hheight, ?_⟩
  exact PiExponentSiegel.W10.TriangularLocalParameters.polynomialMaximal_regularParameters_of_ringEquiv
    h F m e
end PiExponentJets.PolynomialLocalResidueResolution
end
end OAI
end

-- === MOD 310: OAI.NumberTheory.PiExponent.Polynomials.PolynomialLocalLowExt ===
section
namespace OAI
noncomputable section
namespace PiExponentSiegelAux.W30
open CategoryTheory CategoryTheory.Abelian
universe u
theorem polynomialLocal_residueExt_below_height
    (K : Type u) [Field K] (n : ℕ)
    (Q : Ideal (MvPolynomial (Fin n) K)) [Q.IsPrime]
    (i : ℕ) (hi : (i : ℕ∞) < Q.height) :
    Subsingleton (Ext
      (ModuleCat.of (Localization.AtPrime Q)
        (IsLocalRing.ResidueField (Localization.AtPrime Q)))
      (ModuleCat.of (Localization.AtPrime Q) (Localization.AtPrime Q)) i) := by
  obtain ⟨h, hh, xs, hlen, hreg, hmax⟩ :=
    PiExponentJets.PolynomialLocalResidueResolution.exists_regularParameters_actual_height K n Q
  apply residueFieldExt_below_regular_length xs hreg hmax i
  rw [hlen]
  exact ENat.natCast_lt_natCast.mp (by simpa only [hh] using hi)
end PiExponentSiegelAux.W30
end
end OAI
end

-- === MOD 311: OAI.NumberTheory.PiExponent.LocalAlgebra.RegularParameterSelection ===
section
namespace OAI
noncomputable section
universe u
open IsLocalRing RingTheory.Sequence CategoryTheory CategoryTheory.Abelian
namespace PiExponentSiegel.W58
variable (k : Type u) [Field k] (n : ℕ)
variable (P : Ideal (MvPolynomial (Fin n) k)) [P.IsPrime]
theorem polynomialLocal_regular_prefix_maximal_not_associated
    (rs : List (Localization.AtPrime P))
    (hreg : IsRegular (Localization.AtPrime P) rs)
    (hshort : (rs.length : ℕ∞) < P.height) :
    ¬ IsAssociatedPrime (maximalIdeal (Localization.AtPrime P))
      (Localization.AtPrime P ⧸ Ideal.ofList rs) := by
  intro hass
  obtain ⟨i, hi, hnonzero⟩ :=
    PiExponentJets.W18.regular_sequence_associatedPrime_ext_obstruction
      rs hreg (maximalIdeal (Localization.AtPrime P)) hass
  have hile : (i : ℕ∞) ≤ rs.length := by exact_mod_cast hi
  have hvanish := PiExponentSiegelAux.W30.polynomialLocal_residueExt_below_height
    k n P i (hile.trans_lt hshort)
  change Subsingleton (Ext
    (ModuleCat.of (Localization.AtPrime P)
      (Localization.AtPrime P ⧸ maximalIdeal (Localization.AtPrime P)))
    (ModuleCat.of (Localization.AtPrime P) (Localization.AtPrime P)) i) at hvanish
  exact hnonzero hvanish
variable [Infinite k]
theorem polynomialLocal_exists_constant_regular_parameters
    {J : Type*} (generators : J → Localization.AtPrime P)
    (hrad : (Ideal.span (Set.range generators)).radical =
      maximalIdeal (Localization.AtPrime P))
    (h : ℕ) (hheight : P.height = (h : ℕ∞)) :
    ∃ cs : List (J →₀ k), cs.length = h ∧
      IsRegular (Localization.AtPrime P)
        (cs.map (Finsupp.linearCombination k generators)) ∧
      Ideal.ofList (cs.map (Finsupp.linearCombination k generators)) ≤
        Ideal.span (Set.range generators) ∧
      (Ideal.ofList (cs.map (Finsupp.linearCombination k generators))).radical =
        maximalIdeal (Localization.AtPrime P) := by
  apply exists_constant_regular_parameters_of_no_maximal_associated
    (k := k) generators hrad h
  · rw [IsLocalization.AtPrime.ringKrullDim_eq_height P (Localization.AtPrime P), hheight]
    rfl
  · intro rs hreg hshort
    apply polynomialLocal_regular_prefix_maximal_not_associated k n P rs hreg
    rw [hheight]
    exact_mod_cast hshort
theorem polynomialLocal_exists_constant_regular_parameters_actual_height
    {J : Type*} (generators : J → Localization.AtPrime P)
    (hrad : (Ideal.span (Set.range generators)).radical =
      maximalIdeal (Localization.AtPrime P)) :
    ∃ h : ℕ, P.height = (h : ℕ∞) ∧
      ∃ cs : List (J →₀ k), cs.length = h ∧
        IsRegular (Localization.AtPrime P)
          (cs.map (Finsupp.linearCombination k generators)) ∧
        Ideal.ofList (cs.map (Finsupp.linearCombination k generators)) ≤
          Ideal.span (Set.range generators) ∧
        (Ideal.ofList (cs.map (Finsupp.linearCombination k generators))).radical =
          maximalIdeal (Localization.AtPrime P) := by
  obtain ⟨h, hh, _⟩ :=
    PiExponentJets.PolynomialLocalResidueResolution.exists_regularParameters_actual_height k n P
  exact ⟨h, hh, polynomialLocal_exists_constant_regular_parameters k n P generators hrad h hh⟩
theorem polynomialLocal_exists_degree_bounded_regular_parameters
    {J : Type*} (f : J → MvPolynomial (Fin n) k) (d h : ℕ)
    (hdegree : ∀ j, (f j).totalDegree ≤ d)
    (hheight : P.height = (h : ℕ∞))
    (hrad : ((Ideal.span (Set.range f)).map
      (algebraMap (MvPolynomial (Fin n) k) (Localization.AtPrime P))).radical =
        maximalIdeal (Localization.AtPrime P)) :
    ∃ cs : List (J →₀ k), cs.length = h ∧
      let gs := cs.map (Finsupp.linearCombination k f)
      gs.length = h ∧
      (∀ g ∈ gs, g.totalDegree ≤ d) ∧
      Ideal.ofList gs ≤ Ideal.span (Set.range f) ∧
      IsRegular (Localization.AtPrime P)
        (gs.map (algebraMap (MvPolynomial (Fin n) k) (Localization.AtPrime P))) ∧
      ((Ideal.ofList gs).map
        (algebraMap (MvPolynomial (Fin n) k) (Localization.AtPrime P))).radical =
          maximalIdeal (Localization.AtPrime P) := by
  let φ : MvPolynomial (Fin n) k →ₐ[k] Localization.AtPrime P :=
    IsScalarTower.toAlgHom k (MvPolynomial (Fin n) k) (Localization.AtPrime P)
  have hgen : (Ideal.span (Set.range (φ ∘ f))).radical =
      maximalIdeal (Localization.AtPrime P) := by
    change (Ideal.span (Set.range
      (algebraMap (MvPolynomial (Fin n) k) (Localization.AtPrime P) ∘ f))).radical = _
    simpa only [Ideal.map_span, ← Set.range_comp] using hrad
  obtain ⟨cs, hlen, hreg, _, hmax⟩ :=
    polynomialLocal_exists_constant_regular_parameters k n P (φ ∘ f) hgen h hheight
  have hmap : (cs.map (Finsupp.linearCombination k f)).map
      (algebraMap (MvPolynomial (Fin n) k) (Localization.AtPrime P)) =
      cs.map (Finsupp.linearCombination k (φ ∘ f)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro c _
    exact Finsupp.apply_linearCombination k φ.toLinearMap f c
  refine ⟨cs, hlen, by simpa only [List.length_map] using hlen, ?_, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hg
    exact PiExponentJets.W22.linearCombination_totalDegree_le f c hdegree
  · apply Ideal.span_le.mpr
    intro g hg
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hg
    exact PiExponentJets.W22.linearCombination_mem_ideal f c _
      (fun j => Ideal.subset_span (Set.mem_range_self j))
  · rwa [hmap]
  · rwa [Ideal.map_ofList, hmap]
end PiExponentSiegel.W58
end
end OAI
end

-- === MOD 312: OAI.NumberTheory.PiExponent.LocalAlgebra.LocalBezout ===
section
namespace OAI
namespace PiExponent
open PiExponentJets.W22
theorem localIsolatedBezout
    (k : Type) [Field k] [Infinite k] (n : ℕ)
    {J : Type*} (f : J → MvPolynomial (Fin n) k) (D h : ℕ)
    (hdegree : ∀ j, (f j).totalDegree ≤ D)
    (P : Ideal (MvPolynomial (Fin n) k)) [P.IsPrime]
    (hminimal : P ∈ (Ideal.span (Set.range f)).minimalPrimes)
    (hheight : P.height = (h : ℕ∞)) (hbound : h ≤ n) :
    Module.length (Localization.AtPrime P)
      (Localization.AtPrime P ⧸ (Ideal.span (Set.range f)).map
        (algebraMap (MvPolynomial (Fin n) k) (Localization.AtPrime P))) ≤
      ((D ^ h : ℕ) : ℕ∞) := by
  have hrad := localized_radical_eq_maximal_of_mem_minimalPrimes
    (Ideal.span (Set.range f)) P hminimal
  obtain ⟨cs, _hcslength, hgslen, hgsdegree, hgscontained, hgsreg, hgsrad⟩ :=
    PiExponentSiegel.W58.polynomialLocal_exists_degree_bounded_regular_parameters
      k n P f D h hdegree hheight hrad
  let gs := cs.map (Finsupp.linearCombination k f)
  have hlen : gs.length = h := hgslen
  have hgsmin : P ∈ (Ideal.ofList gs).minimalPrimes :=
    mem_minimalPrimes_of_localized_radical (Ideal.ofList gs) P hgsrad
  have hselected := affine_local_regular_list_bezout n P gs D
    hgsdegree hgsreg (hlen.le.trans hbound) hgsmin
  have htransfer := ideal_quotient_length_le_of_bound
    (Ideal.map_mono hgscontained) hselected
  simpa only [hlen] using htransfer
end PiExponent
end OAI
end

-- === MOD 313: OAI.NumberTheory.PiExponent.LocalAlgebra.RamifiedLocalization ===
section
namespace OAI
namespace PiExponent.RamifiedLocalLength
open IsLocalRing
theorem scalarLocalization_isAtPrime_of_unique_fibre
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (p : Ideal R) [p.IsPrime] (P : Ideal S) [P.IsMaximal] [P.LiesOver p]
    (Rₚ Sₚ : Type*) [CommRing Rₚ] [CommRing Sₚ]
    [Algebra R Rₚ] [IsLocalization.AtPrime Rₚ p] [IsLocalRing Rₚ]
    [Algebra S Sₚ] [IsLocalization (Algebra.algebraMapSubmonoid S p.primeCompl) Sₚ]
    [Algebra R Sₚ] [Algebra Rₚ Sₚ]
    [IsScalarTower R S Sₚ] [IsScalarTower R Rₚ Sₚ]
    [Algebra.IsIntegral Rₚ Sₚ]
    (hunique : ∀ Q : Ideal S, Q.IsPrime → p ≤ Q.under R → Q = P) :
    IsLocalization.AtPrime Sₚ P := by
  let M := Algebra.algebraMapSubmonoid S p.primeCompl
  have hdisj : Disjoint (M : Set S) (P : Set S) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨r, hr, rfl⟩ hrP
    have hmem : r ∈ P.under R := hrP
    rw [← Ideal.over_def P p] at hmem
    exact hr hmem
  have hmapmax : (P.map (algebraMap S Sₚ)).IsMaximal := by
    refine Ideal.isMaximal_iff.mpr ⟨?_, ?_⟩
    · intro h1
      rw [IsLocalization.mem_map_algebraMap_iff M Sₚ] at h1
      obtain ⟨⟨⟨a, ha⟩, s⟩, heq⟩ := h1
      have h' : algebraMap S Sₚ (s : S) = algebraMap S Sₚ a := by simpa using heq
      obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists M Sₚ).mp h'
      exact Set.disjoint_left.mp hdisj (M.mul_mem c.2 s.2) (hc ▸ P.mul_mem_left c ha)
    · intro J x hPJ hxP hxJ
      obtain ⟨⟨a, s⟩, hsx⟩ := IsLocalization.surj M x
      have haP : a ∉ P := by
        intro ha
        apply hxP
        obtain ⟨u, hu⟩ := IsLocalization.map_units Sₚ s
        have hx_eq : x = (u⁻¹ : Sₚˣ) * algebraMap S Sₚ a := by
          calc x = x * ((u : Sₚ) * (u⁻¹ : Sₚˣ)) := by simp
            _ = (x * algebraMap S Sₚ s) * (u⁻¹ : Sₚˣ) := by rw [hu, mul_assoc]
            _ = (u⁻¹ : Sₚˣ) * algebraMap S Sₚ a := by rw [hsx, mul_comm]
        rw [hx_eq]
        exact (P.map (algebraMap S Sₚ)).mul_mem_left _ (Ideal.mem_map_of_mem _ ha)
      have htop : P ⊔ Ideal.span {a} = ⊤ :=
        (inferInstance : P.IsMaximal).1.2 (P ⊔ Ideal.span {a})
          (lt_of_le_of_ne le_sup_left (fun h => haP (h ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self a))))
      have h1mem : (1 : S) ∈ P ⊔ Ideal.span {a} := htop.symm ▸ Submodule.mem_top
      obtain ⟨b, hb, c, hc, hbc⟩ := Submodule.mem_sup.mp h1mem
      rw [Ideal.mem_span_singleton'] at hc
      obtain ⟨d, rfl⟩ := hc
      have hmap1 : algebraMap S Sₚ b + algebraMap S Sₚ d * (x * algebraMap S Sₚ s) = 1 := by
        rw [hsx, ← map_mul, ← map_add, hbc, map_one]
      rw [← hmap1]
      exact J.add_mem (hPJ (Ideal.mem_map_of_mem _ hb)) (J.mul_mem_left _ (J.mul_mem_right _ hxJ))
  have huniqueMax : ∀ Q : Ideal Sₚ, Q.IsMaximal → Q = P.map (algebraMap S Sₚ) := by
    intro Q hQ
    let : Q.IsMaximal := hQ
    have hQP : Q.LiesOver (maximalIdeal Rₚ) :=
      (IsLocalization.AtPrime.mem_primesOver_of_isPrime Rₚ Sₚ).2
    let : Q.LiesOver (maximalIdeal Rₚ) := hQP
    have hQp : (Q.under S).LiesOver p :=
      IsLocalization.AtPrime.liesOver_comap_of_liesOver p Rₚ Q
    let : (Q.under S).LiesOver p := hQp
    have hEq : Q.under S = P :=
      hunique (Q.under S) inferInstance (Ideal.over_def (Q.under S) p).le
    calc
      Q = (Q.under S).map (algebraMap S Sₚ) := (IsLocalization.map_under M Sₚ Q).symm
      _ = P.map (algebraMap S Sₚ) := by rw [hEq]
  let : IsLocalRing Sₚ := IsLocalRing.of_unique_max_ideal
    ⟨P.map (algebraMap S Sₚ), hmapmax, huniqueMax⟩
  have hmax : maximalIdeal Sₚ = P.map (algebraMap S Sₚ) :=
    (IsLocalRing.eq_maximalIdeal hmapmax).symm
  have hcomap : (maximalIdeal Sₚ).under S = P := by
    rw [hmax]
    exact IsLocalization.AtPrime.under_map_of_isMaximal S p Sₚ P
  apply IsLocalization.of_le M P.primeCompl
  · intro x hx
    exact fun hmem => Set.disjoint_left.mp (Ideal.disjoint_primeCompl_of_liesOver P p) hx hmem
  · intro r hr
    by_contra hu
    have hm : algebraMap S Sₚ r ∈ maximalIdeal Sₚ := hu
    have hrmem : r ∈ P := by
      rw [← hcomap]
      exact hm
    exact hr hrmem
public noncomputable def basis_atPrime_of_unique_fibre
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (p : Ideal R) [p.IsPrime] (P : Ideal S) [P.IsMaximal] [P.LiesOver p]
    [Algebra (Localization.AtPrime p) (Localization.AtPrime P)]
    [IsScalarTower R (Localization.AtPrime p) (Localization.AtPrime P)]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι R S)
    (hunique : ∀ Q : Ideal S, Q.IsPrime → p ≤ Q.under R → Q = P) :
    Module.Basis ι (Localization.AtPrime p) (Localization.AtPrime P) := by
  let : Module.Finite R S := Module.Finite.of_basis b
  let T := Localization (Algebra.algebraMapSubmonoid S p.primeCompl)
  let : IsLocalization.AtPrime T P :=
    scalarLocalization_isAtPrime_of_unique_fibre p P (Localization.AtPrime p) T hunique
  let e : T ≃ₐ[Localization.AtPrime p] Localization.AtPrime P :=
    ((IsLocalization.algEquiv P.primeCompl T (Localization.AtPrime P)).restrictScalars R).extendScalarsOfIsLocalization
       (Localization.AtPrime p) p.primeCompl
  exact (b.localizationLocalization (Localization.AtPrime p) p.primeCompl T).map e.toLinearEquiv
theorem finrank_atPrime_of_unique_fibre
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (p : Ideal R) [p.IsPrime] (P : Ideal S) [P.IsMaximal] [P.LiesOver p]
    [Algebra (Localization.AtPrime p) (Localization.AtPrime P)]
    [IsScalarTower R (Localization.AtPrime p) (Localization.AtPrime P)]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι R S)
    (hunique : ∀ Q : Ideal S, Q.IsPrime → p ≤ Q.under R → Q = P) :
    Module.finrank (Localization.AtPrime p) (Localization.AtPrime P) = Fintype.card ι :=
  Module.finrank_eq_card_basis (basis_atPrime_of_unique_fibre p P b hunique)
end PiExponent.RamifiedLocalLength
end OAI
end

-- === MOD 314: OAI.NumberTheory.PiExponent.LocalAlgebra.RamifiedLocalLength ===
section
namespace OAI
open IsLocalRing TensorProduct
namespace PiExponent.RamifiedLocalLength
theorem residueField_map_surjective_of_mod_surjective
    {R S : Type*} [CommRing R] [CommRing S]
    (P : Ideal R) [P.IsPrime] (Q : Ideal S) [Q.IsMaximal]
    (f : R →+* S) (hPQ : P = Q.comap f)
    (hs : ∀ y : S, ∃ x : R, y - f x ∈ Q) :
    Function.Surjective (Ideal.ResidueField.map P Q f hPQ) := by
  intro z
  obtain ⟨y, rfl⟩ := Q.algebraMap_residueField_surjective z
  obtain ⟨x, hx⟩ := hs y
  refine ⟨algebraMap R P.ResidueField x, ?_⟩
  rw [Ideal.ResidueField.map_algebraMap]
  have hz := (Ideal.algebraMap_residueField_eq_zero (I := Q)).mpr hx
  rw [map_sub, sub_eq_zero] at hz
  exact hz.symm
variable {A B : Type*} [CommRing A] [CommRing B]
  [IsLocalRing A] [IsLocalRing B] [Algebra A B]
  [IsLocalHom (algebraMap A B)] [Module.Free A B] [Module.Finite A B]
theorem closed_fibre_length_eq_finrank
    (hres : Function.Surjective (algebraMap (ResidueField A) (ResidueField B))) :
    Module.length B (B ⧸ (maximalIdeal A).map (algebraMap A B)) =
      (Module.finrank A B : ℕ∞) := by
  let I : Ideal B := (maximalIdeal A).map (algebraMap A B)
  have hreslen : Module.length (ResidueField A) (ResidueField B) = 1 := by
    rw [Module.length_eq_of_surjective hres]
    exact Module.length_eq_one _ _
  have hrestrict := IsLocalRing.length_restrictScalars A B (B ⧸ I)
  rw [hreslen, mul_one] at hrestrict
  rw [← hrestrict]
  let : Field (A ⧸ maximalIdeal A) := Ideal.Quotient.field (maximalIdeal A)
  let : Module.Finite (A ⧸ maximalIdeal A) (B ⧸ I) :=
    Module.Finite.of_restrictScalars_finite A _ _
  calc
    Module.length A (B ⧸ I) = Module.length (A ⧸ maximalIdeal A) (B ⧸ I) :=
      Module.length_eq_of_surjective Ideal.Quotient.mk_surjective
    _ = (Module.finrank (A ⧸ maximalIdeal A) (B ⧸ I) : ℕ∞) :=
      Module.length_eq_finrank _ _
    _ = (Module.finrank A B : ℕ∞) := by
      rw [IsLocalRing.finrank_quotient_map]
theorem length_baseChange_eq_finrank_mul
    (hres : Function.Surjective (algebraMap (ResidueField A) (ResidueField B)))
    (M : Type*) [AddCommGroup M] [Module A M] :
    Module.length B (B ⊗[A] M) =
      Module.length A M * (Module.finrank A B : ℕ∞) := by
  rw [IsLocalRing.length_baseChange, closed_fibre_length_eq_finrank hres]
theorem length_quotient_map_eq_finrank_mul
    (hres : Function.Surjective (algebraMap (ResidueField A) (ResidueField B)))
    (I : Ideal A) :
    Module.length B (B ⧸ I.map (algebraMap A B)) =
      Module.length A (A ⧸ I) * (Module.finrank A B : ℕ∞) := by
  rw [(Algebra.TensorProduct.quotIdealMapEquivTensorQuot B I).toLinearEquiv.length_eq]
  exact length_baseChange_eq_finrank_mul hres (A ⧸ I)
end PiExponent.RamifiedLocalLength
end OAI
end

-- === MOD 315: OAI.NumberTheory.PiExponent.LocalAlgebra.RamifiedPointMap ===
section
namespace OAI
namespace PiExponent.RamifiedLocalLength
open IsLocalRing WeightedBezout
variable {k σ : Type*} [Field k]
public noncomputable def translatedPowerLocalMap (w : σ → ℕ) (a : σ → k)
    (hw : ∀ i, 0 < w i) :
    Localization.AtPrime (pointIdeal a) →ₐ[k]
      Localization.AtPrime (pointIdeal (0 : σ → k)) :=
  Localization.localAlgHom (pointIdeal a) (pointIdeal (0 : σ → k))
    (translatedPowerSubstitution w a)
    (translatedPowerSubstitution_comap_origin w a hw).symm
public instance translatedPowerLocalMap_isLocalHom (w : σ → ℕ) (a : σ → k)
    (hw : ∀ i, 0 < w i) :
    IsLocalHom (translatedPowerLocalMap w a hw).toRingHom :=
  Localization.isLocalHom_localRingHom _ _ _
    (translatedPowerSubstitution_comap_origin w a hw).symm
@[simp] theorem translatedPowerLocalMap_algebraMap (w : σ → ℕ) (a : σ → k)
    (hw : ∀ i, 0 < w i) (p : MvPolynomial σ k) :
    translatedPowerLocalMap w a hw
      (algebraMap _ (Localization.AtPrime (pointIdeal a)) p) =
      algebraMap _ (Localization.AtPrime (pointIdeal (0 : σ → k)))
        (translatedPowerSubstitution w a p) :=
  Localization.localRingHom_to_map _ _ _
    (translatedPowerSubstitution_comap_origin w a hw).symm p
theorem translatedPowerLocalResidue_surjective (w : σ → ℕ) (a : σ → k)
    (hw : ∀ i, 0 < w i) :
    Function.Surjective (IsLocalRing.ResidueField.map
      (translatedPowerLocalMap w a hw).toRingHom) := by
  apply residueField_map_surjective_of_mod_surjective
    (pointIdeal a) (pointIdeal (0 : σ → k))
    (translatedPowerSubstitution w a).toRingHom
    (translatedPowerSubstitution_comap_origin w a hw).symm
  intro p
  refine ⟨MvPolynomial.C (MvPolynomial.aeval (0 : σ → k) p), ?_⟩
  simp [mem_pointIdeal]
theorem translatedPowerLocalMap_ideal_map (w : σ → ℕ) (a : σ → k)
    (hw : ∀ i, 0 < w i) (I : Ideal (MvPolynomial σ k)) :
    (I.map (algebraMap _ (Localization.AtPrime (pointIdeal a)))).map
        (translatedPowerLocalMap w a hw).toRingHom =
      (I.map (translatedPowerSubstitution w a).toRingHom).map
        (algebraMap _ (Localization.AtPrime (pointIdeal (0 : σ → k)))) := by
  rw [Ideal.map_map, Ideal.map_map]
  congr 1
  apply RingHom.ext
  intro p
  exact translatedPowerLocalMap_algebraMap w a hw p
public noncomputable abbrev translatedPowerLocalAlgebra (w : σ → ℕ) (a : σ → k)
    (hw : ∀ i, 0 < w i) :
    Algebra (Localization.AtPrime (pointIdeal a))
      (Localization.AtPrime (pointIdeal (0 : σ → k))) :=
  (translatedPowerLocalMap w a hw).toRingHom.toAlgebra
end PiExponent.RamifiedLocalLength
end OAI
end

-- === MOD 316: OAI.NumberTheory.PiExponent.Polynomials.PowerCoverExponents ===
section
namespace OAI
namespace PiExponent.PowerCover
noncomputable section
variable {σ : Type*} [Fintype σ]
public def scale (w : σ → ℕ) (q : σ →₀ ℕ) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => w i * q i)
public def quotient (w : σ → ℕ) (a : σ →₀ ℕ) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => a i / w i)
public def residue (w : σ → ℕ) (hw : ∀ i, 0 < w i) (a : σ →₀ ℕ) :
    ∀ i, Fin (w i) :=
  fun i => ⟨a i % w i, Nat.mod_lt _ (hw i)⟩
public def combine (w : σ → ℕ) (p : (σ →₀ ℕ) × (∀ i, Fin (w i))) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => w i * p.1 i + (p.2 i).val)
@[simp] theorem scale_apply (w : σ → ℕ) (q : σ →₀ ℕ) (i : σ) :
    scale w q i = w i * q i := by simp [scale]
@[simp] theorem quotient_apply (w : σ → ℕ) (a : σ →₀ ℕ) (i : σ) :
    quotient w a i = a i / w i := by simp [quotient]
omit [Fintype σ] in
@[simp] theorem residue_apply (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    (a : σ →₀ ℕ) (i : σ) :
    (residue w hw a i).val = a i % w i := rfl
@[simp] theorem combine_apply (w : σ → ℕ)
    (p : (σ →₀ ℕ) × (∀ i, Fin (w i))) (i : σ) :
    combine w p i = w i * p.1 i + (p.2 i).val := by simp [combine]
@[simp] theorem combine_quotient_residue (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    (a : σ →₀ ℕ) :
    combine w (quotient w a, residue w hw a) = a := by
  ext i
  simp only [combine_apply, quotient_apply, residue_apply]
  exact Nat.div_add_mod (a i) (w i)
@[simp] theorem quotient_combine (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    (p : (σ →₀ ℕ) × (∀ i, Fin (w i))) :
    quotient w (combine w p) = p.1 := by
  ext i
  simp only [quotient_apply, combine_apply]
  rw [Nat.mul_add_div (hw i)]
  simp [Nat.div_eq_of_lt (p.2 i).isLt]
@[simp] theorem residue_combine (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    (p : (σ →₀ ℕ) × (∀ i, Fin (w i))) :
    residue w hw (combine w p) = p.2 := by
  funext i
  apply Fin.ext
  simp [Nat.add_mod, Nat.mod_eq_of_lt (p.2 i).isLt]
public def exponentEquiv (w : σ → ℕ) (hw : ∀ i, 0 < w i) :
    (σ →₀ ℕ) ≃ ((σ →₀ ℕ) × (∀ i, Fin (w i))) where
  toFun a := (quotient w a, residue w hw a)
  invFun := combine w
  left_inv := combine_quotient_residue w hw
  right_inv p := by simp [quotient_combine w hw]
@[simp] theorem exponentEquiv_apply (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    (a : σ →₀ ℕ) : exponentEquiv w hw a = (quotient w a, residue w hw a) := rfl
@[simp] theorem exponentEquiv_symm_apply (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    (p : (σ →₀ ℕ) × (∀ i, Fin (w i))) :
    (exponentEquiv w hw).symm p = combine w p := rfl
@[simp] theorem quotient_add_scale (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    (a q : σ →₀ ℕ) :
    quotient w (a + scale w q) = quotient w a + q := by
  ext i
  simp only [quotient_apply, Finsupp.add_apply, scale_apply]
  simp [Nat.add_mul_div_left, hw i]
@[simp] theorem residue_add_scale (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    (a q : σ →₀ ℕ) :
    residue w hw (a + scale w q) = residue w hw a := by
  funext i
  apply Fin.ext
  simp [Nat.add_mod]
@[simp] theorem exponentEquiv_add_scale (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    (a q : σ →₀ ℕ) :
    exponentEquiv w hw (a + scale w q) = (quotient w a + q, residue w hw a) := by
  simp [quotient_add_scale w hw]
@[simp] theorem combine_add (w : σ → ℕ) (q q' : σ →₀ ℕ)
    (r : ∀ i, Fin (w i)) :
    combine w (q + q', r) = combine w (q, r) + scale w q' := by
  ext i
  simp [Nat.mul_add, Nat.add_assoc, Nat.add_comm]
@[simp] theorem scale_zero (w : σ → ℕ) : scale w 0 = 0 := by
  ext i
  simp
@[simp] theorem scale_add (w : σ → ℕ) (q q' : σ →₀ ℕ) :
    scale w (q + q') = scale w q + scale w q' := by
  ext i
  simp [Nat.mul_add]
end
end PiExponent.PowerCover
end OAI
end

-- === MOD 317: OAI.NumberTheory.PiExponent.Polynomials.PowerCoverSubstitution ===
section
namespace OAI
namespace PiExponent.PowerCover
noncomputable section
variable {σ k : Type*} [Fintype σ] [CommSemiring k]
public def scaleHom (w : σ → ℕ) : (σ →₀ ℕ) →+ (σ →₀ ℕ) where
  toFun := scale w
  map_zero' := scale_zero w
  map_add' := scale_add w
@[simp] theorem scaleHom_apply (w : σ → ℕ) (a : σ →₀ ℕ) :
    scaleHom w a = scale w a := rfl
@[simp] theorem scale_single (w : σ → ℕ) (i : σ) (n : ℕ) :
    scale w (Finsupp.single i n) = Finsupp.single i (w i * n) := by
  classical
  ext j
  by_cases h : i = j
  · subst j; simp
  · simp [h]
theorem scale_injective (w : σ → ℕ) (hw : ∀ i, 0 < w i) :
    Function.Injective (scale w) := by
  intro a b hab
  ext i
  have h := congrArg (fun c : σ →₀ ℕ => c i) hab
  simp only [scale_apply] at h
  exact Nat.eq_of_mul_eq_mul_left (hw i) h
public def powerSubstitution (w : σ → ℕ) :
    MvPolynomial σ k →ₐ[k] MvPolynomial σ k :=
  MvPolynomial.aeval (fun i => MvPolynomial.X i ^ w i)
omit [Fintype σ] in
@[simp] theorem powerSubstitution_X (w : σ → ℕ) (i : σ) :
    powerSubstitution (k := k) w (MvPolynomial.X i) = MvPolynomial.X i ^ w i := by
  simp [powerSubstitution]
theorem powerSubstitution_eq_mapDomainAlgHom (w : σ → ℕ) :
    powerSubstitution (k := k) w = AddMonoidAlgebra.mapDomainAlgHom k k (scaleHom w) := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [powerSubstitution_X, MvPolynomial.X_pow_eq_monomial]
  change MvPolynomial.monomial (Finsupp.single i (w i)) (1 : k) =
    AddMonoidAlgebra.mapDomain (scaleHom w) (AddMonoidAlgebra.single (Finsupp.single i 1) 1)
  rw [AddMonoidAlgebra.mapDomain_single]
  simp [MvPolynomial.single_eq_monomial]
@[simp] theorem powerSubstitution_monomial (w : σ → ℕ) (a : σ →₀ ℕ) (c : k) :
    powerSubstitution w (MvPolynomial.monomial a c) =
      MvPolynomial.monomial (scale w a) c := by
  rw [powerSubstitution_eq_mapDomainAlgHom]
  change AddMonoidAlgebra.mapDomain (scaleHom w) (AddMonoidAlgebra.single a c) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  rfl
public def _milestoneProp_4 : Prop := ∀ {σ k : Type*} [Fintype σ] [CommSemiring k] (w : σ → ℕ) (hw : ∀ i, 0 < w i), Function.Injective (powerSubstitution (k := k) w)
end
end PiExponent.PowerCover
end OAI
end

-- === MOD 318: OAI.NumberTheory.PiExponent.Polynomials.PowerCoverBasis ===
section
namespace OAI
namespace PiExponent.PowerCover
noncomputable section
variable {σ : Type*} [Fintype σ] {k : Type*} [CommSemiring k]
public def decompositionAddEquiv (w : σ → ℕ) (hw : ∀ i, 0 < w i) :
    MvPolynomial σ k ≃+ ((∀ i, Fin (w i)) →₀ MvPolynomial σ k) :=
  (AddMonoidAlgebra.coeffAddEquiv : MvPolynomial σ k ≃+ ((σ →₀ ℕ) →₀ k)).trans <|
    (Finsupp.domCongr ((exponentEquiv w hw).trans (Equiv.prodComm _ _))).trans <|
      Finsupp.curryAddEquiv.trans <|
        Finsupp.mapRange.addEquiv AddMonoidAlgebra.coeffAddEquiv.symm
@[simp] theorem decompositionAddEquiv_monomial (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    (a : σ →₀ ℕ) (c : k) :
    decompositionAddEquiv w hw (MvPolynomial.monomial a c) =
      Finsupp.single (residue w hw a) (MvPolynomial.monomial (quotient w a) c) := by
  classical
  simp [decompositionAddEquiv, MvPolynomial.monomial, Finsupp.curry_single]
theorem decompositionAddEquiv_power_mul (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    (p q : MvPolynomial σ k) :
    decompositionAddEquiv w hw (powerSubstitution w p * q) =
      p • decompositionAddEquiv w hw q := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial a c =>
    induction q using MvPolynomial.induction_on' with
    | monomial b d =>
      simp only [powerSubstitution_monomial, MvPolynomial.monomial_mul,
        decompositionAddEquiv_monomial]
      rw [add_comm (scale w a) b, quotient_add_scale w hw, residue_add_scale]
      simp [Finsupp.smul_single, smul_eq_mul, MvPolynomial.monomial_mul, add_comm]
    | add q r hq hr =>
      simp only [mul_add, map_add, smul_add, hq, hr]
  | add p r hp hr =>
    simp only [map_add, add_mul, add_smul, hp, hr]
public def PowerModule (_weights : σ → ℕ) (k : Type*) [CommSemiring k] := MvPolynomial σ k
public instance (w : σ → ℕ) : CommSemiring (PowerModule w k) :=
  inferInstanceAs (CommSemiring (MvPolynomial σ k))
public def toPolynomial (w : σ → ℕ) : PowerModule w k ≃+* MvPolynomial σ k :=
  RingEquiv.refl _
public instance powerAlgebra (w : σ → ℕ) : Algebra (MvPolynomial σ k) (PowerModule w k) :=
  ((toPolynomial w).symm.toRingHom.comp
    (powerSubstitution w).toRingHom).toAlgebra
omit [Fintype σ] in
@[simp] theorem toPolynomial_smul (w : σ → ℕ) (p : MvPolynomial σ k)
    (q : PowerModule w k) :
    toPolynomial w (p • q) =
      powerSubstitution w p * toPolynomial w q := rfl
public def decomposition (w : σ → ℕ) (hw : ∀ i, 0 < w i) :
    PowerModule w k ≃ₗ[MvPolynomial σ k] ((∀ i, Fin (w i)) →₀ MvPolynomial σ k) :=
  ((toPolynomial w).toAddEquiv.trans (decompositionAddEquiv w hw)).toLinearEquiv <| by
    intro p q
    exact decompositionAddEquiv_power_mul w hw p (toPolynomial w q)
public def basis (w : σ → ℕ) (hw : ∀ i, 0 < w i) :
    Module.Basis (∀ i, Fin (w i)) (MvPolynomial σ k) (PowerModule w k) where
  repr := decomposition w hw
theorem basis_toPolynomial (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    (r : ∀ i, Fin (w i)) :
    toPolynomial w (basis (k := k) w hw r) = MvPolynomial.monomial (combine w (0, r)) 1 := by
  apply (decompositionAddEquiv w hw).injective
  rw [decompositionAddEquiv_monomial, quotient_combine w hw, residue_combine]
  change (basis (k := k) w hw).repr (basis w hw r) = _
  simp
theorem module_free (w : σ → ℕ) (hw : ∀ i, 0 < w i) :
    Module.Free (MvPolynomial σ k) (PowerModule w k) :=
  Module.Free.of_basis (basis w hw)
theorem module_finite (w : σ → ℕ) (hw : ∀ i, 0 < w i) :
    Module.Finite (MvPolynomial σ k) (PowerModule w k) := by
  classical
  exact Module.Finite.of_basis (basis w hw)
theorem finrank (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    [StrongRankCondition (MvPolynomial σ k)] :
    Module.finrank (MvPolynomial σ k) (PowerModule w k) = ∏ i, w i := by
  classical
  rw [Module.finrank_eq_card_basis (basis w hw)]
  simp [Fintype.card_pi]
end
public noncomputable instance {σ k : Type*} [CommRing k] (w : σ → ℕ) :
    CommRing (PowerModule w k) :=
  inferInstanceAs (CommRing (MvPolynomial σ k))
end PiExponent.PowerCover
end OAI
end

-- === MOD 319: OAI.NumberTheory.PiExponent.Polynomials.TranslatedPowerCover ===
section
namespace OAI
namespace PiExponent.TranslatedPowerCover
open WeightedBezout
open scoped BigOperators
noncomputable section
variable {σ k : Type*} [Fintype σ] [Field k]
public def Ring (_weights : σ → ℕ) (_center : σ → k) := MvPolynomial σ k
public instance (w : σ → ℕ) (a : σ → k) : CommRing (Ring w a) :=
  inferInstanceAs (CommRing (MvPolynomial σ k))
public def toPolynomial (w : σ → ℕ) (a : σ → k) : Ring w a ≃+* MvPolynomial σ k :=
  RingEquiv.refl _
public instance (w : σ → ℕ) (a : σ → k) : Algebra (MvPolynomial σ k) (Ring w a) :=
  ((toPolynomial w a).symm.toRingHom.comp
    (translatedPowerSubstitution w a).toRingHom).toAlgebra
public def decomposition (w : σ → ℕ) (a : σ → k) (hw : ∀ i, 0 < w i) :
    Ring w a ≃ₗ[MvPolynomial σ k] ((∀ i, Fin (w i)) →₀ MvPolynomial σ k) :=
  (((toPolynomial w a).toAddEquiv.trans (PowerCover.decompositionAddEquiv w hw)).trans
    (Finsupp.mapRange.addEquiv (translationEquiv a).symm.toAddEquiv)).toLinearEquiv <| by
      intro p q
      have hsub : translatedPowerSubstitution w a p =
          PowerCover.powerSubstitution w (translationEquiv a p) := by
        rw [translatedPowerSubstitution_factor]
        rfl
      change (Finsupp.mapRange.addEquiv (translationEquiv a).symm.toAddEquiv)
          (PowerCover.decompositionAddEquiv w hw
            (translatedPowerSubstitution w a p * toPolynomial w a q)) = _
      rw [hsub, PowerCover.decompositionAddEquiv_power_mul]
      ext r
      simp [Finsupp.smul_apply, smul_eq_mul]
public def basis (w : σ → ℕ) (a : σ → k) (hw : ∀ i, 0 < w i) :
    Module.Basis (∀ i, Fin (w i)) (MvPolynomial σ k) (Ring w a) where
  repr := decomposition w a hw
theorem module_free (w : σ → ℕ) (a : σ → k) (hw : ∀ i, 0 < w i) :
    Module.Free (MvPolynomial σ k) (Ring w a) :=
  Module.Free.of_basis (basis w a hw)
theorem module_finite (w : σ → ℕ) (a : σ → k) (hw : ∀ i, 0 < w i) :
    Module.Finite (MvPolynomial σ k) (Ring w a) := by
  classical
  exact Module.Finite.of_basis (basis w a hw)
theorem finrank (w : σ → ℕ) (a : σ → k) (hw : ∀ i, 0 < w i) :
    Module.finrank (MvPolynomial σ k) (Ring w a) = ∏ i, w i := by
  classical
  rw [Module.finrank_eq_card_basis (basis w a hw)]
  simp [Fintype.card_pi]
end
end PiExponent.TranslatedPowerCover
end OAI
end

-- === MOD 320: OAI.NumberTheory.PiExponent.LocalAlgebra.RamifiedPowerLength ===
section
namespace OAI
namespace PiExponent.RamifiedLocalLength
open WeightedBezout
open scoped BigOperators
noncomputable section
variable {σ k : Type*} [Fintype σ] [Field k]
public abbrev coverOriginIdeal (w : σ → ℕ) (a : σ → k) :
    Ideal (TranslatedPowerCover.Ring w a) :=
  (pointIdeal (0 : σ → k)).comap (TranslatedPowerCover.toPolynomial w a).toRingHom
public instance coverOriginIdeal_isMaximal (w : σ → ℕ) (a : σ → k) :
    (coverOriginIdeal w a).IsMaximal :=
  Ideal.comap_isMaximal_of_surjective _ (TranslatedPowerCover.toPolynomial w a).surjective
omit [Fintype σ] in
theorem coverOriginIdeal_liesOver (w : σ → ℕ) (a : σ → k) (hw : ∀ i, 0 < w i) :
    (coverOriginIdeal w a).LiesOver (pointIdeal a) := by
  constructor
  change pointIdeal a =
    ((pointIdeal (0 : σ → k)).comap (TranslatedPowerCover.toPolynomial w a).toRingHom).comap
      (algebraMap (MvPolynomial σ k) (TranslatedPowerCover.Ring w a))
  rw [Ideal.comap_comap]
  exact (translatedPowerSubstitution_comap_origin w a hw).symm
omit [Fintype σ] in
theorem coverOriginIdeal_unique (w : σ → ℕ) (a : σ → k) (hw : ∀ i, 0 < w i)
    (Q : Ideal (TranslatedPowerCover.Ring w a)) (hQ : Q.IsPrime)
    (hQa : pointIdeal a ≤ Q.under (MvPolynomial σ k)) : Q = coverOriginIdeal w a := by
  let e := TranslatedPowerCover.toPolynomial w a
  let : Q.IsPrime := hQ
  have hmap : (Q.map e.toRingHom).IsPrime := Ideal.map_isPrime_of_equiv e
  let : (Q.map e.toRingHom).IsPrime := hmap
  have hcont : pointIdeal a ≤ (Q.map e.toRingHom).comap (translatedPowerSubstitution w a).toRingHom := by
    intro p hp
    exact Ideal.mem_map_of_mem e.toRingHom (hQa hp)
  have hle : pointIdeal (0 : σ → k) ≤ Q.map e.toRingHom := by
    rw [pointIdeal_eq_span]
    apply Ideal.span_le.mpr
    rintro polynomial ⟨index, rfl⟩
    have hcoordinate : MvPolynomial.X index - MvPolynomial.C (a index) ∈ pointIdeal a := by
      simp
    have hpower := hcont hcoordinate
    change translatedPowerSubstitution w a
      (MvPolynomial.X index - MvPolynomial.C (a index)) ∈ Q.map e.toRingHom at hpower
    have hvariable : MvPolynomial.X index ∈ Q.map e.toRingHom :=
      (hmap.pow_mem_iff_mem (w index) (hw index)).mp (by
        simpa only [map_sub, translatedPowerSubstitution_X, translatedPowerSubstitution_C,
          add_sub_cancel_left] using hpower)
    simpa using hvariable
  have hEq := ((inferInstance : (pointIdeal (0 : σ → k)).IsMaximal).eq_of_le
    hmap.ne_top hle).symm
  have hc := congrArg (Ideal.comap e.toRingHom) hEq
  rw [Ideal.comap_map_of_bijective e.toRingHom e.bijective] at hc
  exact hc
public def coverOriginLocalEquiv (w : σ → ℕ) (a : σ → k) :
    Localization.AtPrime (coverOriginIdeal w a) ≃+*
      Localization.AtPrime (pointIdeal (0 : σ → k)) :=
  Localization.localRingEquiv (coverOriginIdeal w a) (pointIdeal (0 : σ → k))
    (TranslatedPowerCover.toPolynomial w a) rfl
public def translatedPowerLocalBasis (w : σ → ℕ) (a : σ → k) (hw : ∀ i, 0 < w i) :
    letI := translatedPowerLocalAlgebra w a hw
    Module.Basis (∀ i, Fin (w i)) (Localization.AtPrime (pointIdeal a))
      (Localization.AtPrime (pointIdeal (0 : σ → k))) := by
  classical
  letI := translatedPowerLocalAlgebra w a hw
  let : (coverOriginIdeal w a).LiesOver (pointIdeal a) := coverOriginIdeal_liesOver w a hw
  letI := Localization.AtPrime.algebraOfLiesOver (pointIdeal a) (coverOriginIdeal w a)
  have hcomm : (coverOriginLocalEquiv w a).toRingHom.comp
        (algebraMap (Localization.AtPrime (pointIdeal a))
          (Localization.AtPrime (coverOriginIdeal w a))) =
      (translatedPowerLocalMap w a hw).toRingHom := by
    change (Localization.localRingHom (coverOriginIdeal w a) (pointIdeal (0 : σ → k))
      (TranslatedPowerCover.toPolynomial w a).toRingHom rfl).comp
        (Localization.localRingHom (pointIdeal a) (coverOriginIdeal w a)
          (algebraMap (MvPolynomial σ k) (TranslatedPowerCover.Ring w a))
          (Ideal.over_def (coverOriginIdeal w a) (pointIdeal a))) = _
    exact (Localization.localRingHom_comp (pointIdeal a) (coverOriginIdeal w a)
      (pointIdeal (0 : σ → k))
      (algebraMap (MvPolynomial σ k) (TranslatedPowerCover.Ring w a))
      (Ideal.over_def (coverOriginIdeal w a) (pointIdeal a))
      (TranslatedPowerCover.toPolynomial w a).toRingHom rfl).symm
  let e : Localization.AtPrime (coverOriginIdeal w a) ≃ₐ[Localization.AtPrime (pointIdeal a)]
      Localization.AtPrime (pointIdeal (0 : σ → k)) :=
    { __ := coverOriginLocalEquiv w a
      commutes' := fun x => RingHom.congr_fun hcomm x }
  exact (basis_atPrime_of_unique_fibre (pointIdeal a) (coverOriginIdeal w a)
    (TranslatedPowerCover.basis w a hw) (coverOriginIdeal_unique w a hw)).map e.toLinearEquiv
theorem translatedPowerLocal_finrank (w : σ → ℕ) (a : σ → k) (hw : ∀ i, 0 < w i) :
    letI := translatedPowerLocalAlgebra w a hw
    Module.finrank (Localization.AtPrime (pointIdeal a))
      (Localization.AtPrime (pointIdeal (0 : σ → k))) = ∏ i, w i := by
  classical
  let := translatedPowerLocalAlgebra w a hw
  rw [Module.finrank_eq_card_basis (translatedPowerLocalBasis w a hw)]
  simp [Fintype.card_pi]
theorem translatedPowerLocal_quotient_length (w : σ → ℕ) (a : σ → k)
    (hw : ∀ i, 0 < w i) (I : Ideal (MvPolynomial σ k)) :
    Module.length (Localization.AtPrime (pointIdeal (0 : σ → k)))
      (Localization.AtPrime (pointIdeal (0 : σ → k)) ⧸
        (I.map (translatedPowerSubstitution w a).toRingHom).map
          (algebraMap _ (Localization.AtPrime (pointIdeal (0 : σ → k))))) =
    Module.length (Localization.AtPrime (pointIdeal a))
      (Localization.AtPrime (pointIdeal a) ⧸
        I.map (algebraMap _ (Localization.AtPrime (pointIdeal a)))) *
      ((∏ i, w i : ℕ) : ℕ∞) := by
  classical
  let A := Localization.AtPrime (pointIdeal a)
  let B := Localization.AtPrime (pointIdeal (0 : σ → k))
  let := translatedPowerLocalAlgebra w a hw
  let : IsLocalHom (algebraMap A B) := translatedPowerLocalMap_isLocalHom w a hw
  let : Module.Free A B := Module.Free.of_basis (translatedPowerLocalBasis w a hw)
  let : Module.Finite A B := Module.Finite.of_basis (translatedPowerLocalBasis w a hw)
  have hres : Function.Surjective (algebraMap (IsLocalRing.ResidueField A)
      (IsLocalRing.ResidueField B)) := translatedPowerLocalResidue_surjective w a hw
  have h := length_quotient_map_eq_finrank_mul hres (I.map (algebraMap _ A))
  rw [translatedPowerLocal_finrank w a hw] at h
  change Module.length B (B ⧸ (I.map (algebraMap _ A)).map
    (translatedPowerLocalMap w a hw).toRingHom) = _ at h
  rw [translatedPowerLocalMap_ideal_map] at h
  exact h
end
end PiExponent.RamifiedLocalLength
end OAI
end

-- === MOD 321: OAI.NumberTheory.PiExponent.LocalAlgebra.WeightedBezoutBound ===
section
namespace OAI
open scoped BigOperators
namespace PiExponent.WeightedBezout
public noncomputable def pointLength {k : Type*} [Field k] {n : ℕ}
    (a : Fin n → k) (I : Ideal (MvPolynomial (Fin n) k)) : ℕ∞ :=
  Module.length (Localization.AtPrime (pointIdeal a))
    (Localization.AtPrime (pointIdeal a) ⧸ I.map
      (algebraMap (MvPolynomial (Fin n) k) (Localization.AtPrime (pointIdeal a))))
theorem pointLength_translatedPowerSubstitution {k : Type*} [Field k] {n : ℕ}
    (a : Fin n → k) (w : Fin n → ℕ) (hw : ∀ i, 0 < w i)
    (I : Ideal (MvPolynomial (Fin n) k)) :
    pointLength (0 : Fin n → k) (I.map (translatedPowerSubstitution w a).toRingHom) =
      pointLength a I * ((∏ i, w i : ℕ) : ℕ∞) :=
  RamifiedLocalLength.translatedPowerLocal_quotient_length w a hw I
theorem finite_length_of_rank_bound {L : ℕ∞} {r B : ℕ}
    (hr : 0 < r) (h : L * (r : ℕ∞) ≤ (B : ℕ∞)) :
    ∃ l : ℕ, L = (l : ℕ∞) ∧ l * r ≤ B := by
  have hfin : L ≠ ⊤ := by
    intro ht
    have hr0 : (r : ℕ∞) ≠ 0 := by exact_mod_cast hr.ne'
    rw [ht, ENat.top_mul hr0] at h
    exact (ENat.natCast_ne_top B) (top_le_iff.mp h)
  refine ⟨L.toNat, (ENat.natCast_toNat hfin).symm, ?_⟩
  have hn : ((L.toNat * r : ℕ) : ℕ∞) ≤ B := by
    simpa only [Nat.cast_mul, ENat.natCast_toNat hfin] using h
  exact_mod_cast hn
theorem weighted_bound_of_scaled_natural {n M L B : ℕ}
    (ρ : Fin n → ℝ) (w : Fin n → ℕ) (N : ℝ)
    (hM : 0 < M) (hρ : ∀ i, 0 < ρ i)
    (hw : ∀ i, (w i : ℝ) = (M : ℝ) * ρ i)
    (hbound : L * ∏ i, w i ≤ B ^ n)
    (hdegree : (B : ℝ) ≤ (M : ℝ) * N) :
    (L : ℝ) ≤ N ^ n / ∏ i, ρ i := by
  have hp : 0 < ∏ i, ρ i := Finset.prod_pos (fun i _ => hρ i)
  have hscale : 0 < (M : ℝ) ^ n := pow_pos (by exact_mod_cast hM) _
  have hprod : (∏ i, (w i : ℝ)) = (M : ℝ) ^ n * ∏ i, ρ i := by
    simp_rw [hw]
    rw [Finset.prod_mul_distrib]
    simp
  apply (le_div_iff₀ hp).mpr
  apply (mul_le_mul_iff_right₀ hscale).mp
  calc
    (M : ℝ) ^ n * ((L : ℝ) * ∏ i, ρ i) = (L : ℝ) * ∏ i, (w i : ℝ) := by
      rw [hprod]
      ring
    _ ≤ (B : ℝ) ^ n := by exact_mod_cast hbound
    _ ≤ ((M : ℝ) * N) ^ n := pow_le_pow_left₀ (Nat.cast_nonneg B) hdegree n
    _ = (M : ℝ) ^ n * N ^ n := by rw [mul_pow]
theorem weight_product_comparison {n : ℕ} (ρ κ : Fin n → ℝ) (ε N L : ℝ)
    (hρ : ∀ i, 0 < ρ i) (hκ : ∀ i, 0 < κ i) (hε : 0 < ε) (hN : 0 < N)
    (hlower : (ε * N) ^ n / ((n.factorial : ℝ) * ∏ i, κ i) ≤ L)
    (hupper : L ≤ N ^ n / ∏ i, ρ i) :
    (∏ i, ρ i) ≤ (n.factorial : ℝ) * (∏ i, κ i) / ε ^ n := by
  have hA : 0 < ∏ i, ρ i := Finset.prod_pos (fun i _ => hρ i)
  have hB : 0 < (n.factorial : ℝ) * ∏ i, κ i :=
    mul_pos (by exact_mod_cast Nat.factorial_pos n) (Finset.prod_pos (fun i _ => hκ i))
  have h := (div_le_div_iff₀ hB hA).mp (hlower.trans hupper)
  rw [mul_pow] at h
  apply (le_div_iff₀ (pow_pos hε n)).mpr
  apply (mul_le_mul_iff_right₀ (pow_pos hN n)).mp
  calc
    N ^ n * ((∏ i, ρ i) * ε ^ n) = ε ^ n * N ^ n * ∏ i, ρ i := by ring
    _ ≤ N ^ n * ((n.factorial : ℝ) * ∏ i, κ i) := h
theorem pointLength_mul_le_of_substituted_degree
    (k : Type) [Field k] [Infinite k] {n : ℕ} {J : Type*}
    (f : J → MvPolynomial (Fin n) k) (a : Fin n → k)
    (w : Fin n → ℕ) (hw : ∀ i, 0 < w i) (D : ℕ)
    (hdegree : ∀ j, (translatedPowerSubstitution w a (f j)).totalDegree ≤ D)
    (hminimal : pointIdeal a ∈ (Ideal.span (Set.range f)).minimalPrimes) :
    pointLength a (Ideal.span (Set.range f)) * (∏ i, w i : ℕ) ≤ (D ^ n : ℕ) := by
  let I := Ideal.span (Set.range f)
  let g : J → MvPolynomial (Fin n) k := fun j => translatedPowerSubstitution w a (f j)
  have hmap : I.map (translatedPowerSubstitution w a).toRingHom =
      Ideal.span (Set.range g) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  have hminimal0 := origin_minimalPrimes_map w a hw I hminimal
  rw [hmap] at hminimal0
  have hheight := PiExponentSiegelAux.W09.polynomialMaximal_height k n
    (pointIdeal (0 : Fin n → k))
  have hb := PiExponent.localIsolatedBezout k n g D n hdegree
    (pointIdeal (0 : Fin n → k)) hminimal0 hheight le_rfl
  rw [← hmap] at hb
  rw [RamifiedLocalLength.translatedPowerLocal_quotient_length w a hw I] at hb
  exact hb
theorem pointLength_mul_le
    (k : Type) [Field k] [Infinite k] {n : ℕ} {J : Type*}
    (f : J → MvPolynomial (Fin n) k) (a : Fin n → k)
    (w : Fin n → ℕ) (hw : ∀ i, 0 < w i) (D : ℕ)
    (hdegree : ∀ j, (f j).weightedTotalDegree w ≤ D)
    (hminimal : pointIdeal a ∈ (Ideal.span (Set.range f)).minimalPrimes) :
    pointLength a (Ideal.span (Set.range f)) * (∏ i, w i : ℕ) ≤ (D ^ n : ℕ) :=
  pointLength_mul_le_of_substituted_degree k f a w hw D
    (fun j => (translatedPowerSubstitution_totalDegree w a (f j)).trans (hdegree j))
    hminimal
theorem rational_pointLength_bound
    (k : Type) [Field k] [Infinite k] {n : ℕ} {J : Type*}
    (f : J → MvPolynomial (Fin n) k) (a : Fin n → k)
    (ρ : Fin n → ℚ) (hρ : ∀ i, 0 < ρ i) (N : ℝ) (hN : 0 ≤ N)
    (hdegree : ∀ j, ∀ d ∈ (f j).support,
      (∑ i ∈ d.support, (d i : ℝ) * (ρ i : ℝ)) ≤ N)
    (hminimal : pointIdeal a ∈ (Ideal.span (Set.range f)).minimalPrimes) :
    ∃ L : ℕ, pointLength a (Ideal.span (Set.range f)) = (L : ℕ∞) ∧
      (L : ℝ) ≤ N ^ n / ∏ i, (ρ i : ℝ) := by
  classical
  obtain ⟨M, hM, w, hw, hweights⟩ := positive_rational_weights_common_denominator ρ hρ
  have hMreal : (0 : ℝ) < M := by exact_mod_cast hM
  have hscale : ∀ i, (w i : ℝ) = (M : ℝ) * (ρ i : ℝ) := by
    intro i
    rw [hweights i]
    field_simp
  have hMN : 0 ≤ (M : ℝ) * N := mul_nonneg hMreal.le hN
  let D : ℕ := ⌊(M : ℝ) * N⌋₊
  have hD : ∀ j, (translatedPowerSubstitution w a (f j)).totalDegree ≤ D := by
    intro j
    apply (Nat.le_floor_iff hMN).mpr
    exact translatedPowerSubstitution_totalDegree_real w a
      (fun i => (ρ i : ℝ)) M N hMreal.le hMN hscale (f j) (hdegree j)
  have hbound := pointLength_mul_le_of_substituted_degree k f a w hw D hD hminimal
  have hprod : 0 < ∏ i, w i := Finset.prod_pos (fun i _ => hw i)
  obtain ⟨L, hL, hLbound⟩ := finite_length_of_rank_bound hprod hbound
  refine ⟨L, hL, ?_⟩
  exact weighted_bound_of_scaled_natural (fun i => (ρ i : ℝ)) w N hM
    (fun i => by exact_mod_cast hρ i) hscale hLbound (Nat.floor_le hMN)
end PiExponent.WeightedBezout
end OAI
end

-- === MOD 322: OAI.NumberTheory.PiExponent.LocalAlgebra.PrimeWeightedBezout ===
section
namespace OAI
noncomputable section
namespace PiExponent.PrimeWeightedBezout
open scoped BigOperators
open CoordinateFiniteSlice CoordinateSliceComparison NormalBasisRigidity WeightedSliceDegree
theorem weighted_prime_length_bound {n : ℕ}
    (Q : Ideal (MvPolynomial (Fin n) ℂ)) [Q.IsPrime]
    (A : Finset (Fin n))
    (hA : IsNormalBasis (K := Q.ResidueField)
      (fun i => (polynomialTangent (primeResidueMap Q) Q).mkQ
        (Pi.basisFun Q.ResidueField _ i)) A)
    {J : Type*} (f : J → MvPolynomial (Fin n) ℂ)
    (hQ : Q ∈ (Ideal.span (Set.range f)).minimalPrimes)
    (rho : Fin n → ℚ) (hrho : ∀ i, 0 < rho i)
    (N : ℝ) (hN : 0 ≤ N)
    (hdegree : ∀ j, ∀ d ∈ (f j).support,
      (∑ i ∈ d.support, (d i : ℝ) * (rho i : ℝ)) ≤ N) :
    ∃ L : ℕ, primeLength Q (Ideal.span (Set.range f)) = L ∧
      (L : ℝ) ≤ N ^ A.card / ∏ i ∈ A, (rho i : ℝ) := by
  let : Infinite Q.ResidueField := Infinite.of_injective
    (algebraMap ℂ Q.ResidueField) (algebraMap ℂ Q.ResidueField).injective
  have hminimal := sliceFamily_mem_minimalPrimes_of_normalBasis Q A hA f hQ
  have hlength := length_eq_sliceFamily_of_normalBasis Q A hA f
  have hrhoR (i : Fin n) : (0 : ℝ) < rho i := by exact_mod_cast hrho i
  have hsliceDegree : ∀ j, ∀ d ∈
      (enumeratedSliceMap A (residueCoordinates Q) (f j)).support,
      (∑ i ∈ d.support, (d i : ℝ) * (rho (A.equivFin.symm i) : ℝ)) ≤ N := by
    intro j
    exact supportBound_enumeratedSliceMap_sum A (residueCoordinates Q)
      (fun i => (rho i : ℝ)) (fun i => (hrhoR i).le) N (f j) (hdegree j)
  obtain ⟨L, hL, hupper⟩ := WeightedBezout.rational_pointLength_bound
    Q.ResidueField (fun j => enumeratedSliceMap A (residueCoordinates Q) (f j))
    (slicePoint Q A) (fun i => rho (A.equivFin.symm i)) (fun i => hrho _) N hN
    hsliceDegree hminimal
  refine ⟨L, hlength.trans hL, ?_⟩
  have hp : (∏ i : Fin A.card, (rho (A.equivFin.symm i) : ℝ)) =
      ∏ i ∈ A, (rho i : ℝ) := by
    calc
      _ = ∏ i : A, (rho i : ℝ) :=
        Fintype.prod_equiv A.equivFin.symm _ _ (fun _ => rfl)
      _ = _ := Finset.prod_coe_sort A (fun i => (rho i : ℝ))
  simpa only [hp] using hupper
end PiExponent.PrimeWeightedBezout
end
end OAI
end

-- === MOD 323: OAI.NumberTheory.PiExponent.Approximation.OrdinarySliceComparison ===
section
namespace OAI
noncomputable section
namespace PiExponent.OrdinarySliceComparison
open scoped BigOperators
open NormalBasisRigidity NormalBasisProducts TransverseWeightedMultiplicity
open OrdinaryDerivatives DerivativeIdeals
theorem comparison_of_normal_basis {n : ℕ}
    (Q : Ideal (OrdinaryDerivatives.Polynomial n)) [Q.IsPrime]
    (A : Finset (Fin n)) (hk : 0 < A.card)
    (hA : IsNormalBasis (K := Q.ResidueField)
      (fun i => (polynomialTangent (primeResidueMap Q) Q).mkQ
        (Pi.basisFun Q.ResidueField _ i)) A)
    (B : Fin A.card → Fin n)
    (hB : LinearIndependent Q.ResidueField
      (fun j => (polynomialTangent (primeResidueMap Q) Q).mkQ
        (Pi.basisFun Q.ResidueField _ (B j))))
    {J : Type*} (f : J → OrdinaryDerivatives.Polynomial n)
    (hQ : Q ∈ (Ideal.span (Set.range f)).minimalPrimes)
    (rho : Fin n → ℚ) (hrho : ∀ i, 0 < rho i)
    (cost : Fin n → ℝ) (hcost : ∀ i, 0 < cost i)
    (epsilon N : ℝ) (hepsilon : 0 < epsilon) (hN : 0 < N)
    (hdegree : ∀ j, ∀ d ∈ (f j).support,
      (∑ i ∈ d.support, (d i : ℝ) * (rho i : ℝ)) ≤ N)
    (hn : ∀ i, 2 ≤ rectangularCutoff (fun j => cost (B j)) (epsilon * N) i)
    (hvanish : ∀ p ∈ Ideal.span (Set.range f), ∀ l : List (Fin n),
      wordCost cost l ≤ epsilon * N → OrdinaryDerivatives.word n l p ∈ Q) :
    (∏ i ∈ A, (rho i : ℝ)) ≤
      (A.card : ℝ) ^ A.card * (∏ i, cost (B i)) / epsilon ^ A.card := by
  obtain ⟨L, hL, hupper⟩ := PrimeWeightedBezout.weighted_prime_length_bound
    Q A hA f hQ rho hrho N hN.le hdegree
  have hlower := OrdinaryMultiplicity.prime_rectangular_length_lower n A.card Q B hB
    (Ideal.span (Set.range f)) cost
    (rectangularCutoff (fun j => cost (B j)) (epsilon * N)) (epsilon * N) hn
    (fun i => (hcost i).le)
    (rectangularCutoff_budget hk (fun j => cost (B j)) (fun j => hcost _)
      (epsilon * N) (mul_pos hepsilon hN)) hvanish
  change (∏ i, rectangularCutoff (fun j => cost (B j)) (epsilon * N) i : ℕ) ≤
    CoordinateSliceComparison.primeLength Q (Ideal.span (Set.range f)) at hlower
  rw [hL] at hlower
  have hrhoR (i : Fin n) : (0 : ℝ) < rho i := by exact_mod_cast hrho i
  have h := weight_comparison_of_rectangular_count hk
    (fun i => (rho (A.equivFin.symm i) : ℝ)) (fun j => cost (B j)) epsilon N L
    (fun i => hrhoR _) (fun j => hcost _) hepsilon hN (by exact_mod_cast hlower)
    (by simpa only [prod_equivFin A (fun i => (rho i : ℝ))] using hupper)
  simpa only [prod_equivFin A (fun i => (rho i : ℝ))] using h
end PiExponent.OrdinarySliceComparison
end
end OAI
end

-- === MOD 324: OAI.NumberTheory.PiExponent.Geometry.CurveComponentRigidity ===
section
namespace OAI
noncomputable section
namespace PiExponent.CurveComponentRigidity
open scoped BigOperators
open PiExponentApprox NormalBasisRigidity
theorem residueY_ne_zero {m : ℕ} (Q : Ideal (FramePolynomial m)) [Q.IsPrime]
    (hY : MvPolynomial.X (0 : Fin (m + 1)) ∉ Q) :
    primeResidueMap Q (MvPolynomial.X (0 : Fin (m + 1))) ≠ 0 := by
  intro h
  exact hY (Ideal.algebraMap_residueField_eq_zero.mp h)
public def NormalProductComparison {m : ℕ} (Q : Ideal (FramePolynomial m)) [Q.IsPrime]
    (hY : MvPolynomial.X (0 : Fin (m + 1)) ∉ Q)
    (w cost : Fin (m + 1) → ℝ) (M : ℝ) : Prop :=
  ∀ A B : Finset (Fin (m + 1)),
    IsNormalBasis (K := Q.ResidueField)
      (fun j => (polynomialTangent (primeResidueMap Q) Q).mkQ
        (Pi.basisFun Q.ResidueField _ j)) A →
    IsNormalBasis (K := Q.ResidueField)
      (fun j => (polynomialTangent (primeResidueMap Q) Q).mkQ
        (frameBasis m (primeResidueMap Q (MvPolynomial.X 0)) (residueY_ne_zero Q hY) j)) B →
    (∏ j ∈ A, w j) ≤ M * ∏ j ∈ B, cost j
public def PersistentNormalComparison {m : ℕ} (w cost : Fin (m + 1) → ℝ)
    (M delta : ℝ) (F : FramePolynomial m) (P : Ideal (FramePolynomial m))
    (hY : MvPolynomial.X (0 : Fin (m + 1)) ∉ P) : Prop :=
  ∀ r : ℕ, r < m + 2 → ∀ Q : Ideal (FramePolynomial m), ∀ hQ : Q.IsPrime,
    ∀ hQP : Q ≤ P,
    Q ∈ (frameDerivativeIdeal cost ((r : ℝ) * delta) F).minimalPrimes →
    Q ∈ (frameDerivativeIdeal cost (((r : ℝ) + 1) * delta) F).minimalPrimes →
    1 ≤ Q.height → Q.height ≤ m →
    (∀ p ∈ frameDerivativeIdeal cost ((r : ℝ) * delta) F,
      ∀ word : List (Fin (m + 1)), frameWordCost cost word ≤ delta →
        polynomialFrameWord m word p ∈ Q) →
    @NormalProductComparison m Q hQ (fun h => hY (hQP h)) w cost M
theorem coordinate_constant_of_persistent_comparison {m : ℕ}
    (w cost : Fin (m + 1) → ℝ) (M delta : ℝ)
    (hcost : ∀ i, 0 ≤ cost i) (hdelta : 0 ≤ delta)
    (F : FramePolynomial m) (hF : F ≠ 0)
    (P : Ideal (FramePolynomial m)) (hP : P.IsPrime) (hheight : P.height ≤ m)
    (hY : MvPolynomial.X (0 : Fin (m + 1)) ∉ P)
    (hvanish : ∀ word : List (Fin (m + 1)),
      frameWordCost cost word ≤ ((m : ℝ) + 2) * delta → polynomialFrameWord m word F ∈ P)
    (hcomparison : PersistentNormalComparison w cost M delta F P hY)
    (hseparated : ∀ A B : Finset (Fin (m + 1)), A.card = B.card →
      ∀ i, i ≠ 0 → i ∈ A → i ∉ B →
      (∀ j, i < j → (j ∈ A ↔ j ∈ B)) →
      M * (∏ j ∈ B, cost j) < ∏ j ∈ A, w j) :
    ∃ c : ℂ, MvPolynomial.X (0 : Fin (m + 1)) - MvPolynomial.C c ∈ P := by
  obtain ⟨r, hr, Q, hQr, hQnext, hQP, hQlo, hQhi, hpersist⟩ :=
    exists_persistent_frame_component cost hcost delta hdelta F hF P hP hheight hvanish
  let : Q.IsPrime := hQr.isPrime
  have hYQ : MvPolynomial.X (0 : Fin (m + 1)) ∉ Q := fun h => hY (hQP h)
  have hFQ : F ∈ Q := hQr.le
    (polynomial_mem_frameDerivativeIdeal cost ((r : ℝ) * delta) F
      (mul_nonneg (Nat.cast_nonneg r) hdelta))
  have hQ0 : Q ≠ ⊥ := by
    intro h
    exact hF (by simpa only [h, Ideal.mem_bot] using hFQ)
  have hcomp := hcomparison r hr Q inferInstance hQP hQr hQnext hQlo hQhi hpersist
  let : Algebra.EssFiniteType ℂ Q.ResidueField :=
    Algebra.EssFiniteType.comp ℂ (FramePolynomial m) Q.ResidueField
  have hker (p : FramePolynomial m) : primeResidueMap Q p = 0 ↔ p ∈ Q :=
    Ideal.algebraMap_residueField_eq_zero
  obtain ⟨c, hc⟩ := constant_zeroth_coordinate_of_generic_normal_separation
    (primeResidueMap Q) Q hker hQ0 (residueY_ne_zero Q hYQ)
    (weighted_normalBasis_exclusion _ _ w cost M hcomp hseparated)
  exact ⟨c, hQP hc⟩
theorem coordinate_eq_one_of_persistent_comparison {m : ℕ}
    (w cost : Fin (m + 1) → ℝ) (M delta : ℝ)
    (hcost : ∀ i, 0 ≤ cost i) (hdelta : 0 ≤ delta)
    (F : FramePolynomial m) (hF : F ≠ 0)
    (P : Ideal (FramePolynomial m)) (hP : P.IsPrime) (hheight : P.height ≤ m)
    (hY : MvPolynomial.X (0 : Fin (m + 1)) ∉ P)
    (hvanish : ∀ word : List (Fin (m + 1)),
      frameWordCost cost word ≤ ((m : ℝ) + 2) * delta → polynomialFrameWord m word F ∈ P)
    (hcomparison : PersistentNormalComparison w cost M delta F P hY)
    (hseparated : ∀ A B : Finset (Fin (m + 1)), A.card = B.card →
      ∀ i, i ≠ 0 → i ∈ A → i ∉ B →
      (∀ j, i < j → (j ∈ A ↔ j ∈ B)) →
      M * (∏ j ∈ B, cost j) < ∏ j ∈ A, w j)
    (a : Fin (m + 1) → ℂ) (ha : a 0 = 1)
    (hcenter : ∀ p ∈ P, MvPolynomial.eval a p = 0) :
    MvPolynomial.X (0 : Fin (m + 1)) - 1 ∈ P :=
  constant_coordinate_eq_one_of_center P a ha hcenter
    (coordinate_constant_of_persistent_comparison w cost M delta hcost hdelta
      F hF P hP hheight hY hvanish hcomparison hseparated)
end PiExponent.CurveComponentRigidity
end
end OAI
end

-- === MOD 325: OAI.NumberTheory.PiExponent.Approximation.FrameResidueDirections ===
section
namespace OAI
noncomputable section
namespace PiExponent
open scoped BigOperators
open PiExponentApprox NormalBasisRigidity
theorem residue_polynomialFrame_eq_frameBasis_dot {E : Type*} [Field E]
    (m : ℕ) (phi : FramePolynomial m →+* E)
    (hy : phi (MvPolynomial.X (0 : Fin (m + 1))) ≠ 0)
    (j : Fin (m + 1)) (p : FramePolynomial m) :
    phi (polynomialFrame m j p) =
      ∑ i, frameBasis m (phi (MvPolynomial.X 0)) hy j i *
        phi (MvPolynomial.pderiv i p) := by
  refine Fin.cases ?_ (fun l => ?_) j
  · rw [polynomialFrame_zero, logarithmicDerivation_apply, map_add, map_mul,
      map_sum, Fin.sum_univ_succ]
    simp only [frameBasis_zero_zero, frameBasis_zero_succ, one_mul]
  · rw [polynomialFrame_pos m l.succ (Fin.succ_ne_zero l), frameBasis_succ]
    simp [Pi.basisFun_apply, Pi.single_apply]
end PiExponent
end
end OAI
end

-- === MOD 326: OAI.NumberTheory.PiExponent.Jets.FrameTransverseMultiplicity ===
section
namespace OAI
noncomputable section
namespace PiExponent.FrameTransverseMultiplicity
open scoped BigOperators
open PiExponentApprox
open CommutingTaylor TaylorRectangular
open TransverseMultiplicity
variable {L K : Type*} [CommRing L] [Field K]
public def frameTaylor (m k : ℕ) (B : Fin k → Fin (m + 1))
    [Algebra (FramePolynomial m) L] (rho : L →+* K) :
    FramePolynomial m →+* MvPowerSeries (Fin k) K :=
  residueTaylorFin k (fun i => rationalFrame m (B i))
    (rho.comp (algebraMap (FramePolynomial m) L))
@[simp] theorem frameTaylor_constant (m k : ℕ) (B : Fin k → Fin (m + 1))
    [Algebra (FramePolynomial m) L] (rho : L →+* K) (a : FramePolynomial m) :
    MvPowerSeries.constantCoeff (frameTaylor m k B rho a) =
      rho (algebraMap (FramePolynomial m) L a) := by
  exact constantCoeff_residueTaylorFin _ _ _ _
public def localizedFrameTaylor (m k : ℕ) (B : Fin k → Fin (m + 1))
    [Algebra (FramePolynomial m) L] (M : Submonoid (FramePolynomial m)) [IsLocalization M L]
    (rho : L →+* K) : L →+* MvPowerSeries (Fin k) K :=
  localizedTaylorMap M (frameTaylor m k B rho) rho (frameTaylor_constant m k B rho)
@[simp] theorem localizedFrameTaylor_algebraMap (m k : ℕ) (B : Fin k → Fin (m + 1))
    [Algebra (FramePolynomial m) L] (M : Submonoid (FramePolynomial m)) [IsLocalization M L]
    (rho : L →+* K) (a : FramePolynomial m) :
    localizedFrameTaylor m k B M rho (algebraMap (FramePolynomial m) L a) =
      frameTaylor m k B rho a := by
  exact localizedTaylorMap_algebraMap M _ rho _ a
@[simp] theorem localizedFrameTaylor_constant (m k : ℕ) (B : Fin k → Fin (m + 1))
    [Algebra (FramePolynomial m) L] (M : Submonoid (FramePolynomial m)) [IsLocalization M L]
    (rho : L →+* K) (a : L) :
    MvPowerSeries.constantCoeff (localizedFrameTaylor m k B M rho a) = rho a := by
  exact RingHom.congr_fun (localizedTaylorMap_constant M (frameTaylor m k B rho) rho
    (frameTaylor_constant m k B rho)) a
@[simp] theorem frameTaylor_firstCoefficient (m k : ℕ) (B : Fin k → Fin (m + 1))
    [Algebra (FramePolynomial m) L] (rho : L →+* K) (i : Fin k) (a : FramePolynomial m) :
    MvPowerSeries.coeff (Finsupp.single i 1) (frameTaylor m k B rho a) =
      rho (algebraMap (FramePolynomial m) L (polynomialFrame m (B i) a)) := by
  exact coeff_single_residueTaylorFin _ _ _ i a
variable [Algebra ℚ K]
theorem localizedFrameTaylor_ideal_le (m k : ℕ) (B : Fin k → Fin (m + 1))
    [Algebra (FramePolynomial m) L] (M : Submonoid (FramePolynomial m)) [IsLocalization M L]
    (rho : L →+* K) (I : Ideal (FramePolynomial m))
    (cost : Fin (m + 1) → ℝ) (n : Fin k → ℕ) (δ : ℝ)
    (hcost : ∀ i, 0 ≤ cost i)
    (hn : ∑ i, ((n i - 1 : ℕ) : ℝ) * cost (B i) ≤ δ)
    (hvanish : ∀ a ∈ I, ∀ word : List (Fin (m + 1)), frameWordCost cost word ≤ δ →
      rho (algebraMap (FramePolynomial m) L (polynomialFrameWord m word a)) = 0) :
    I.map (algebraMap (FramePolynomial m) L) ≤
      (rectangularIdeal (K := K) n).comap (localizedFrameTaylor m k B M rho) := by
  apply localizedTaylorMap_ideal_le M (frameTaylor m k B rho) rho (frameTaylor_constant m k B rho)
  exact frame_residueTaylor_ideal_le m k B (rho.comp (algebraMap (FramePolynomial m) L))
    I cost n δ hcost hn hvanish
public def frameRectangularHom (m k : ℕ) (B : Fin k → Fin (m + 1))
    [Algebra ℚ L] [Algebra (FramePolynomial m) L]
    (M : Submonoid (FramePolynomial m)) [IsLocalization M L]
    (rho : L →+* K) (n : Fin k → ℕ) :
    L →ₐ[ℚ] (MvPowerSeries (Fin k) K ⧸ rectangularIdeal (K := K) n) :=
  rectangularTaylorAlgHom n (localizedFrameTaylor m k B M rho)
theorem frameRectangularHom_maps_residueIdeal (m k : ℕ) (B : Fin k → Fin (m + 1))
    [Algebra ℚ L] [Algebra (FramePolynomial m) L]
    (M : Submonoid (FramePolynomial m)) [IsLocalization M L]
    (rho : L →+* K) (n : Fin k → ℕ) (hn : ∀ i, 0 < n i)
    (P : Ideal L) (hP : P ≤ RingHom.ker rho) :
    P ≤ (RingHom.ker (rectangularAugmentation (K := K) n hn)).comap
      (frameRectangularHom m k B M rho n) :=
  rectangularTaylorAlgHom_maps_residueIdeal n hn _ rho
    (localizedFrameTaylor_constant m k B M rho) P hP
theorem frame_rectangular_length_lower (m k : ℕ) (B : Fin k → Fin (m + 1))
    [Algebra ℚ L] [Algebra (FramePolynomial m) L]
    (M : Submonoid (FramePolynomial m)) [IsLocalization M L]
    (rho : L →+* K) (hrho : Function.Surjective rho)
    (P : Ideal L) (hP : P ≤ RingHom.ker rho) (I : Ideal (FramePolynomial m))
    (cost : Fin (m + 1) → ℝ) (n : Fin k → ℕ) (δ : ℝ)
    (hn : ∀ i, 0 < n i) (hcost : ∀ i, 0 ≤ cost i)
    (hbudget : ∑ i, ((n i - 1 : ℕ) : ℝ) * cost (B i) ≤ δ)
    (hCot : Function.Surjective
      (Ideal.mapCotangent P (RingHom.ker (rectangularAugmentation (K := K) n hn))
        (frameRectangularHom m k B M rho n)
        (frameRectangularHom_maps_residueIdeal m k B M rho n hn P hP)))
    (hvanish : ∀ a ∈ I, ∀ word : List (Fin (m + 1)), frameWordCost cost word ≤ δ →
      rho (algebraMap (FramePolynomial m) L (polynomialFrameWord m word a)) = 0) :
    (∏ i, n i : ℕ) ≤
      Module.length L (L ⧸ I.map (algebraMap (FramePolynomial m) L)) := by
  apply rectangularTaylor_length_lower n hn (localizedFrameTaylor m k B M rho) rho hrho
    (localizedFrameTaylor_constant m k B M rho) P _ hP hCot
  exact localizedFrameTaylor_ideal_le m k B M rho I cost n δ hcost hbudget hvanish
end PiExponent.FrameTransverseMultiplicity
end
end OAI
end

-- === MOD 327: OAI.NumberTheory.PiExponent.LocalAlgebra.PrimeFrameMultiplicity ===
section
namespace OAI
noncomputable section
namespace PiExponent
open scoped BigOperators
open PiExponentApprox PiExponentApprox.TransverseMultiplicity
open FrameTransverseMultiplicity NormalBasisRigidity
theorem prime_frame_rectangular_length_lower (m k : ℕ)
    (Q : Ideal (FramePolynomial m)) [Q.IsPrime]
    (hy : primeResidueMap Q (MvPolynomial.X (0 : Fin (m + 1))) ≠ 0)
    (B : Fin k → Fin (m + 1))
    (hB : LinearIndependent Q.ResidueField
      (fun j => (polynomialTangent (primeResidueMap Q) Q).mkQ
        (frameBasis m (primeResidueMap Q (MvPolynomial.X 0)) hy (B j))))
    (I : Ideal (FramePolynomial m)) (cost : Fin (m + 1) → ℝ)
    (n : Fin k → ℕ) (delta : ℝ) (hn : ∀ i, 2 ≤ n i)
    (hcost : ∀ i, 0 ≤ cost i)
    (hbudget : ∑ i, ((n i - 1 : ℕ) : ℝ) * cost (B i) ≤ delta)
    (hvanish : ∀ p ∈ I, ∀ word : List (Fin (m + 1)),
      frameWordCost cost word ≤ delta → polynomialFrameWord m word p ∈ Q) :
    (∏ i, n i : ℕ) ≤
      Module.length (Localization.AtPrime Q)
        (Localization.AtPrime Q ⧸ I.map
          (algebraMap (FramePolynomial m) (Localization.AtPrime Q))) := by
  let rho := algebraMap (Localization.AtPrime Q) Q.ResidueField
  let tau := localizedFrameTaylor m k B Q.primeCompl rho
  have hzero : ∀ x, MvPowerSeries.constantCoeff (tau x) = rho x :=
    localizedFrameTaylor_constant m k B Q.primeCompl rho
  have hfirst : ∀ j x, MvPowerSeries.coeff (Finsupp.single j 1) (tau x) =
      primeLocalDirectional Q
        (frameBasis m (primeResidueMap Q (MvPolynomial.X 0)) hy (B j)) x := by
    intro j x
    apply prime_localizedTaylor_firstCoefficient Q
      (frameTaylor m k B rho) (frameTaylor_constant m k B rho)
      (fun j => frameBasis m (primeResidueMap Q (MvPolynomial.X 0)) hy (B j))
    intro l p
    rw [frameTaylor_firstCoefficient]
    dsimp only [rho]
    rw [← IsScalarTower.algebraMap_apply]
    exact residue_polynomialFrame_eq_frameBasis_dot m (primeResidueMap Q).toRingHom hy (B l) p
  have hCot := prime_rectangular_mapCotangent_surjective Q tau hzero
    (fun j => frameBasis m (primeResidueMap Q (MvPolynomial.X 0)) hy (B j)) hB hfirst n hn
  have hP : IsLocalRing.maximalIdeal (Localization.AtPrime Q) ≤ RingHom.ker rho := by
    rw [show RingHom.ker rho = IsLocalRing.maximalIdeal (Localization.AtPrime Q)
      from IsLocalRing.ker_residue]
  apply frame_rectangular_length_lower m k B Q.primeCompl rho
    IsLocalRing.residue_surjective (IsLocalRing.maximalIdeal (Localization.AtPrime Q)) hP
    I cost n delta (rectangularPositive n hn) hcost hbudget hCot
  intro p hp word hword
  dsimp only [rho]
  rw [← IsScalarTower.algebraMap_apply]
  exact Ideal.algebraMap_residueField_eq_zero.mpr (hvanish p hp word hword)
end PiExponent
end
end OAI
end

-- === MOD 328: OAI.NumberTheory.PiExponent.Jets.TransverseSliceComparison ===
section
namespace OAI
noncomputable section
namespace PiExponent.TransverseSliceComparison
open scoped BigOperators
open PiExponentApprox NormalBasisRigidity
open TransverseWeightedMultiplicity WeightedSliceDegree
public def residueCoordinates {m : ℕ} (Q : Ideal (FramePolynomial m)) [Q.IsPrime]
    (i : Fin (m + 1)) : Q.ResidueField := primeResidueMap Q (MvPolynomial.X i)
public def sliceEquations {m : ℕ} (Q : Ideal (FramePolynomial m)) [Q.IsPrime]
    (A : Finset (Fin (m + 1))) {J : Type*} (f : J → FramePolynomial m) :
    J → MvPolynomial (Fin A.card) Q.ResidueField :=
  fun j => enumeratedSliceMap A (residueCoordinates Q) (f j)
public def slicePoint {m : ℕ} (Q : Ideal (FramePolynomial m)) [Q.IsPrime]
    (A : Finset (Fin (m + 1))) : Fin A.card → Q.ResidueField :=
  fun i => residueCoordinates Q (A.equivFin.symm i)
theorem comparison_of_actual_slice {m : ℕ}
    (Q : Ideal (FramePolynomial m)) [Q.IsPrime]
    (hy : primeResidueMap Q (MvPolynomial.X (0 : Fin (m + 1))) ≠ 0)
    (A : Finset (Fin (m + 1))) (hk : 0 < A.card)
    (B : Fin A.card → Fin (m + 1))
    (hB : LinearIndependent Q.ResidueField
      (fun j => (polynomialTangent (primeResidueMap Q) Q).mkQ
        (frameBasis m (primeResidueMap Q (MvPolynomial.X 0)) hy (B j))))
    {J : Type*} (f : J → FramePolynomial m)
    (rho : Fin (m + 1) → ℚ) (hrho : ∀ i, 0 < rho i)
    (cost : Fin (m + 1) → ℝ) (hcost : ∀ i, 0 < cost i)
    (epsilon N : ℝ) (hepsilon : 0 < epsilon) (hN : 0 < N)
    (hdegree : ∀ j, ∀ d ∈ (f j).support,
      (∑ i ∈ d.support, (d i : ℝ) * (rho i : ℝ)) ≤ N)
    (hn : ∀ i, 2 ≤ rectangularCutoff (fun j => cost (B j)) (epsilon * N) i)
    (hvanish : ∀ p ∈ Ideal.span (Set.range f), ∀ word : List (Fin (m + 1)),
      frameWordCost cost word ≤ epsilon * N → polynomialFrameWord m word p ∈ Q)
    (hminimal : WeightedBezout.pointIdeal (slicePoint Q A) ∈
      (Ideal.span (Set.range (sliceEquations Q A f))).minimalPrimes)
    (hlength : Module.length (Localization.AtPrime Q)
        (Localization.AtPrime Q ⧸ (Ideal.span (Set.range f)).map
          (algebraMap (FramePolynomial m) (Localization.AtPrime Q))) =
      WeightedBezout.pointLength (slicePoint Q A)
        (Ideal.span (Set.range (sliceEquations Q A f)))) :
    (∏ i : Fin A.card, (rho (A.equivFin.symm i) : ℝ)) ≤
      (A.card : ℝ) ^ A.card * (∏ i, cost (B i)) / epsilon ^ A.card := by
  let : Infinite Q.ResidueField := Infinite.of_injective
    (algebraMap ℂ Q.ResidueField) (algebraMap ℂ Q.ResidueField).injective
  have hrhoR (i : Fin (m + 1)) : (0 : ℝ) < rho i := by exact_mod_cast hrho i
  have hsliceDegree : ∀ j, ∀ d ∈ (sliceEquations Q A f j).support,
      (∑ i ∈ d.support, (d i : ℝ) * (rho (A.equivFin.symm i) : ℝ)) ≤ N := by
    intro j
    exact supportBound_enumeratedSliceMap_sum A (residueCoordinates Q)
      (fun i => (rho i : ℝ)) (fun i => (hrhoR i).le) N (f j) (hdegree j)
  obtain ⟨L, hL, hupper⟩ := WeightedBezout.rational_pointLength_bound
    Q.ResidueField (sliceEquations Q A f) (slicePoint Q A)
    (fun i => rho (A.equivFin.symm i)) (fun i => hrho _) N hN.le hsliceDegree hminimal
  have hlower := prime_frame_rectangular_length_lower m A.card Q hy B hB
    (Ideal.span (Set.range f)) cost
    (rectangularCutoff (fun j => cost (B j)) (epsilon * N)) (epsilon * N) hn
    (fun i => (hcost i).le)
    (rectangularCutoff_budget hk (fun j => cost (B j)) (fun j => hcost _)
      (epsilon * N) (mul_pos hepsilon hN)) hvanish
  rw [hlength, hL] at hlower
  apply weight_comparison_of_rectangular_count hk
    (fun i => (rho (A.equivFin.symm i) : ℝ)) (fun j => cost (B j)) epsilon N L
    (fun i => hrhoR _) (fun j => hcost _) hepsilon hN _ hupper
  exact_mod_cast hlower
theorem comparison_of_normal_basis {m : ℕ}
    (Q : Ideal (FramePolynomial m)) [Q.IsPrime]
    (hy : primeResidueMap Q (MvPolynomial.X (0 : Fin (m + 1))) ≠ 0)
    (A : Finset (Fin (m + 1))) (hk : 0 < A.card)
    (hA : IsNormalBasis (K := Q.ResidueField)
      (fun i => (polynomialTangent (primeResidueMap Q) Q).mkQ
        (Pi.basisFun Q.ResidueField _ i)) A)
    (B : Fin A.card → Fin (m + 1))
    (hB : LinearIndependent Q.ResidueField
      (fun j => (polynomialTangent (primeResidueMap Q) Q).mkQ
        (frameBasis m (primeResidueMap Q (MvPolynomial.X 0)) hy (B j))))
    {J : Type*} (f : J → FramePolynomial m)
    (hQ : Q ∈ (Ideal.span (Set.range f)).minimalPrimes)
    (rho : Fin (m + 1) → ℚ) (hrho : ∀ i, 0 < rho i)
    (cost : Fin (m + 1) → ℝ) (hcost : ∀ i, 0 < cost i)
    (epsilon N : ℝ) (hepsilon : 0 < epsilon) (hN : 0 < N)
    (hdegree : ∀ j, ∀ d ∈ (f j).support,
      (∑ i ∈ d.support, (d i : ℝ) * (rho i : ℝ)) ≤ N)
    (hn : ∀ i, 2 ≤ rectangularCutoff (fun j => cost (B j)) (epsilon * N) i)
    (hvanish : ∀ p ∈ Ideal.span (Set.range f), ∀ word : List (Fin (m + 1)),
      frameWordCost cost word ≤ epsilon * N → polynomialFrameWord m word p ∈ Q) :
    (∏ i ∈ A, (rho i : ℝ)) ≤
      (A.card : ℝ) ^ A.card * (∏ i, cost (B i)) / epsilon ^ A.card := by
  obtain ⟨L, hL, hupper⟩ := PrimeWeightedBezout.weighted_prime_length_bound
    Q A hA f hQ rho hrho N hN.le hdegree
  have hlower := prime_frame_rectangular_length_lower m A.card Q hy B hB
    (Ideal.span (Set.range f)) cost
    (rectangularCutoff (fun j => cost (B j)) (epsilon * N)) (epsilon * N) hn
    (fun i => (hcost i).le)
    (rectangularCutoff_budget hk (fun j => cost (B j)) (fun j => hcost _)
      (epsilon * N) (mul_pos hepsilon hN)) hvanish
  change (∏ i, rectangularCutoff (fun j => cost (B j)) (epsilon * N) i : ℕ) ≤
    CoordinateSliceComparison.primeLength Q (Ideal.span (Set.range f)) at hlower
  rw [hL] at hlower
  have hrhoR (i : Fin (m + 1)) : (0 : ℝ) < rho i := by exact_mod_cast hrho i
  have h := weight_comparison_of_rectangular_count hk
    (fun i => (rho (A.equivFin.symm i) : ℝ)) (fun j => cost (B j)) epsilon N L
    (fun i => hrhoR _) (fun j => hcost _) hepsilon hN (by exact_mod_cast hlower)
    (by simpa only [NormalBasisProducts.prod_equivFin A (fun i => (rho i : ℝ))] using hupper)
  simpa only [NormalBasisProducts.prod_equivFin A (fun i => (rho i : ℝ))] using h
end PiExponent.TransverseSliceComparison
end
end OAI
end

-- === MOD 329: OAI.NumberTheory.PiExponent.Approximation.PersistentWeightComparison ===
section
namespace OAI
noncomputable section
namespace PiExponent.PersistentWeightComparison
open scoped BigOperators
open PiExponentApprox NormalBasisRigidity NormalBasisProducts
public def comparisonConstant (m : ℕ) (sigma : ℝ) : ℝ :=
  2 * ((m : ℝ) + 2) ^ (m + 2) * (1 + ((m : ℝ) + 2) / sigma) ^ (m + 2)
public def UniformRectangles (n : ℕ) (cost : Fin n → ℝ) (epsilon N : ℝ) : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ n → ∀ B : Fin k → Fin n, ∀ i,
    2 ≤ rectangularCutoff (fun j => cost (B j)) (epsilon * N) i
theorem eventually_uniformRectangles (n : ℕ) (cost : Fin n → ℝ)
    (hcost : ∀ i, 0 < cost i) (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∀ᶠ N : ℝ in Filter.atTop, UniformRectangles n cost epsilon N :=
  eventually_uniform_cutoff n cost hcost epsilon hepsilon
theorem logarithmic_normal_comparison {m : ℕ}
    (rho : Fin (m + 1) → ℚ) (hrho : ∀ i, 0 < rho i)
    (cost : Fin (m + 1) → ℝ) (hcost : ∀ i, 0 < cost i)
    (sigma N : ℝ) (hsigma : 0 < sigma) (hN : 0 < N)
    (hrect : UniformRectangles (m + 1) cost (sigma / ((m : ℝ) + 2)) N)
    (F : FramePolynomial m) (hF : HasWeightedDegreeLE (fun i => (rho i : ℝ)) N F)
    (bound : ℝ) (Q : Ideal (FramePolynomial m)) [Q.IsPrime]
    (hY : MvPolynomial.X (0 : Fin (m + 1)) ∉ Q)
    (hQ : Q ∈ (frameDerivativeIdeal cost bound F).minimalPrimes)
    (hvanish : ∀ p ∈ frameDerivativeIdeal cost bound F,
      ∀ word : List (Fin (m + 1)),
        frameWordCost cost word ≤ (sigma / ((m : ℝ) + 2)) * N →
          polynomialFrameWord m word p ∈ Q) :
    CurveComponentRigidity.NormalProductComparison Q hY
      (fun i => (rho i : ℝ)) cost (comparisonConstant m sigma) := by
  intro A B hA hB
  have hcard : A.card = B.card := hA.card_eq.trans hB.card_eq.symm
  by_cases hk0 : A.card = 0
  · have hA0 : A = ∅ := Finset.card_eq_zero.mp hk0
    have hB0 : B = ∅ := Finset.card_eq_zero.mp (hcard.symm.trans hk0)
    have hc := rectangular_factor_le_constant m 0 sigma hsigma (by omega)
    simpa [hA0, hB0, comparisonConstant] using hc
  have hk : 0 < A.card := Nat.pos_of_ne_zero hk0
  have hka : A.card ≤ m + 1 := by simpa using Finset.card_le_univ A
  have hepsilon : 0 < sigma / ((m : ℝ) + 2) := by positivity
  have hrhoR (i : Fin (m + 1)) : (0 : ℝ) < rho i := by exact_mod_cast hrho i
  have hdegree : ∀ j, ∀ d ∈ (FrameEquationFamily.equations cost bound F j).support,
      (∑ i ∈ d.support, (d i : ℝ) * (rho i : ℝ)) ≤ N := by
    intro j
    have h := FrameEquationFamily.equation_supportBound cost (fun i => (rho i : ℝ))
      bound N F hF (fun i => (hrhoR i).le) j
    simpa only [WeightedSliceDegree.SupportBound, Finsupp.weight_apply, Finsupp.sum,
      nsmul_eq_mul] using h
  have hcomp := TransverseSliceComparison.comparison_of_normal_basis Q
    (CurveComponentRigidity.residueY_ne_zero Q hY) A hk hA
    (enumeration A B hcard) (enumeration_linearIndependent A B hcard hB)
    (FrameEquationFamily.equations cost bound F)
    (by simpa only [FrameEquationFamily.span_equations] using hQ)
    rho hrho cost hcost (sigma / ((m : ℝ) + 2)) N hepsilon hN hdegree
    (hrect A.card hk hka (enumeration A B hcard))
    (by simpa only [FrameEquationFamily.span_equations] using hvanish)
  exact hcomp.trans (by
    have hc := rectangular_comparison_le_constant (m := m) (k := A.card)
      (by omega) (fun i => cost (enumeration A B hcard i)) sigma hsigma
      (fun i => (hcost _).le)
    simpa only [prod_enumeration A B hcard cost, comparisonConstant] using hc)
theorem logarithmic_persistent_comparison {m : ℕ}
    (rho : Fin (m + 1) → ℚ) (hrho : ∀ i, 0 < rho i)
    (cost : Fin (m + 1) → ℝ) (hcost : ∀ i, 0 < cost i)
    (sigma N : ℝ) (hsigma : 0 < sigma) (hN : 0 < N)
    (hrect : UniformRectangles (m + 1) cost (sigma / ((m : ℝ) + 2)) N)
    (F : FramePolynomial m) (hF : HasWeightedDegreeLE (fun i => (rho i : ℝ)) N F)
    (P : Ideal (FramePolynomial m)) (hY : MvPolynomial.X (0 : Fin (m + 1)) ∉ P) :
    CurveComponentRigidity.PersistentNormalComparison (fun i => (rho i : ℝ)) cost
      (comparisonConstant m sigma) ((sigma / ((m : ℝ) + 2)) * N) F P hY := by
  intro r hr Q hQ hQP hQr hQnext hQlo hQhi hvanish
  let := hQ
  exact logarithmic_normal_comparison rho hrho cost hcost sigma N hsigma hN hrect
    F hF _ Q (fun h => hY (hQP h)) hQr hvanish
theorem ordinary_normal_comparison {m n : ℕ} (hn : n ≤ m + 2)
    (rho : Fin n → ℚ) (hrho : ∀ i, 0 < rho i)
    (cost : Fin n → ℝ) (hcost : ∀ i, 0 < cost i)
    (sigma N : ℝ) (hsigma : 0 < sigma) (hN : 0 < N)
    (hrect : UniformRectangles n cost (sigma / ((m : ℝ) + 2)) N)
    (F : OrdinaryDerivatives.Polynomial n)
    (hF : WeightedSliceDegree.SupportBound (fun i => (rho i : ℝ)) N F)
    (bound : ℝ) (Q : Ideal (OrdinaryDerivatives.Polynomial n)) [Q.IsPrime]
    (hQ : Q ∈ (OrdinaryDerivatives.ideal n cost bound F).minimalPrimes)
    (hvanish : ∀ p ∈ OrdinaryDerivatives.ideal n cost bound F,
      ∀ word : List (Fin n),
        DerivativeIdeals.wordCost cost word ≤ (sigma / ((m : ℝ) + 2)) * N →
          OrdinaryDerivatives.word n word p ∈ Q) :
    OrdinaryComponentRigidity.NormalProductComparison Q
      (fun i => (rho i : ℝ)) cost (comparisonConstant m sigma) := by
  intro A B hA hB
  have hcard : A.card = B.card := hA.card_eq.trans hB.card_eq.symm
  by_cases hk0 : A.card = 0
  · have hA0 : A = ∅ := Finset.card_eq_zero.mp hk0
    have hB0 : B = ∅ := Finset.card_eq_zero.mp (hcard.symm.trans hk0)
    have hc := rectangular_factor_le_constant m 0 sigma hsigma (by omega)
    simpa [hA0, hB0, comparisonConstant] using hc
  have hk : 0 < A.card := Nat.pos_of_ne_zero hk0
  have hka : A.card ≤ n := by simpa using Finset.card_le_univ A
  have hepsilon : 0 < sigma / ((m : ℝ) + 2) := by positivity
  have hrhoR (i : Fin n) : (0 : ℝ) < rho i := by exact_mod_cast hrho i
  have hdegree : ∀ j, ∀ d ∈ (OrdinaryDerivatives.equations cost bound F j).support,
      (∑ i ∈ d.support, (d i : ℝ) * (rho i : ℝ)) ≤ N := by
    intro j
    have h := OrdinaryDerivatives.equation_supportBound cost (fun i => (rho i : ℝ))
      bound N F hF (fun i => (hrhoR i).le) j
    simpa only [WeightedSliceDegree.SupportBound, Finsupp.weight_apply, Finsupp.sum,
      nsmul_eq_mul] using h
  have hcomp := OrdinarySliceComparison.comparison_of_normal_basis Q A hk hA
    (enumeration A B hcard) (enumeration_linearIndependent A B hcard hB)
    (OrdinaryDerivatives.equations cost bound F)
    (by simpa only [OrdinaryDerivatives.span_equations] using hQ)
    rho hrho cost hcost (sigma / ((m : ℝ) + 2)) N hepsilon hN hdegree
    (hrect A.card hk hka (enumeration A B hcard))
    (by simpa only [OrdinaryDerivatives.span_equations] using hvanish)
  exact hcomp.trans (by
    have hc := rectangular_comparison_le_constant (m := m) (k := A.card)
      (hka.trans hn) (fun i => cost (enumeration A B hcard i)) sigma hsigma
      (fun i => (hcost _).le)
    simpa only [prod_enumeration A B hcard cost, comparisonConstant] using hc)
theorem ordinary_persistent_comparison {m n : ℕ} (hn : n ≤ m + 2)
    (rho : Fin n → ℚ) (hrho : ∀ i, 0 < rho i)
    (cost : Fin n → ℝ) (hcost : ∀ i, 0 < cost i)
    (sigma N : ℝ) (hsigma : 0 < sigma) (hN : 0 < N)
    (hrect : UniformRectangles n cost (sigma / ((m : ℝ) + 2)) N)
    (F : OrdinaryDerivatives.Polynomial n)
    (hF : WeightedSliceDegree.SupportBound (fun i => (rho i : ℝ)) N F)
    (d : ℕ) (P : Ideal (OrdinaryDerivatives.Polynomial n)) :
    OrdinaryComponentRigidity.PersistentNormalComparison (fun i => (rho i : ℝ)) cost
      (comparisonConstant m sigma) ((sigma / ((m : ℝ) + 2)) * N) F d P := by
  intro r hr Q hQ hQP hQr hQnext hQlo hQhi hvanish
  let := hQ
  exact ordinary_normal_comparison hn rho hrho cost hcost sigma N hsigma hN hrect
    F hF _ Q hQr hvanish
end PiExponent.PersistentWeightComparison
end
end OAI
end

-- === MOD 330: OAI.NumberTheory.PiExponent.Geometry.AdmissibleCurveWeights ===
section
namespace OAI
namespace PiExponent.AdmissibleParameters
noncomputable section
open scoped BigOperators
variable {nu Lambda c : ℝ} (d : AdmissibleParameters nu Lambda c)
public def curveDegreeWeights : Fin (d.m + 1) → ℚ :=
  Fin.cases d.w0 (fun i => d.rationalWeight (i.val + 1))
public def curveJetWeights : Fin (d.m + 1) → ℚ :=
  Fin.cases d.v0 (fun i => d.rationalWeight (i.val + 1) / d.base.theta)
@[simp] lemma curveDegreeWeights_zero : d.curveDegreeWeights 0 = d.w0 := rfl
@[simp] lemma curveDegreeWeights_succ (i : Fin d.m) :
    d.curveDegreeWeights i.succ = d.rationalWeight (i.val + 1) := rfl
@[simp] lemma curveJetWeights_zero : d.curveJetWeights 0 = d.v0 := rfl
@[simp] lemma curveJetWeights_succ (i : Fin d.m) :
    d.curveJetWeights i.succ = d.rationalWeight (i.val + 1) / d.base.theta := rfl
lemma curveDegreeWeights_pos (i : Fin (d.m + 1)) : 0 < d.curveDegreeWeights i := by
  refine Fin.cases ?_ (fun i => ?_) i
  · exact_mod_cast d.w0_pos
  · simpa only [curveDegreeWeights_succ] using d.rationalWeight_pos (i.val + 1)
lemma curveJetWeights_pos (i : Fin (d.m + 1)) : 0 < d.curveJetWeights i := by
  refine Fin.cases ?_ (fun i => ?_) i
  · exact_mod_cast d.v0_pos
  · exact div_pos (d.rationalWeight_pos _) (by exact_mod_cast d.base.theta_pos)
lemma curveDegreeWeights_cast (i : Fin (d.m + 1)) :
    (d.curveDegreeWeights i : ℝ) = PiExponentApprox.geometricDegreeWeight d.w0 d.x i.val := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [PiExponentApprox.geometricDegreeWeight]
  · simp [PiExponentApprox.geometricDegreeWeight, d.cast_rationalWeight]
lemma curveJetWeights_cast (i : Fin (d.m + 1)) :
    (d.curveJetWeights i : ℝ) = PiExponentApprox.geometricJetWeight d.v0 d.base.theta d.x i.val := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [PiExponentApprox.geometricJetWeight]
  · simp [PiExponentApprox.geometricJetWeight, d.cast_rationalWeight]
lemma curve_fibre_product_ratio :
    (∏ i : Fin d.m, (d.curveDegreeWeights i.succ : ℝ)) /
      (∏ i : Fin d.m, (d.curveJetWeights i.succ : ℝ)) = (d.base.theta : ℝ) ^ d.m := by
  have hp : (∏ i : Fin d.m, (d.rationalWeight (i.val + 1) : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => by exact_mod_cast ne_of_gt (d.rationalWeight_pos _))
  simp only [curveDegreeWeights_succ, curveJetWeights_succ, Rat.cast_div,
    Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  field_simp [hp]
lemma curve_product_ratio :
    (∏ i : Fin (d.m + 1), (d.curveDegreeWeights i : ℝ)) /
      (∏ i : Fin (d.m + 1), (d.curveJetWeights i : ℝ)) =
      ((d.w0 : ℝ) / d.v0) * (d.base.theta : ℝ) ^ d.m := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ, mul_div_mul_comm, d.curve_fibre_product_ratio]
  rfl
lemma curve_volume :
    (d.K : ℝ) * (1 + 3 * (d.sigma : ℝ)) ^ (d.m + 1) *
      (∏ i, (d.curveDegreeWeights i : ℝ)) / (∏ i, (d.curveJetWeights i : ℝ)) < 1 := by
  calc
    _ = (1 + 3 * (d.sigma : ℝ)) ^ (d.m + 1) *
        ((d.K : ℝ) * ((∏ i, (d.curveDegreeWeights i : ℝ)) /
          (∏ i, (d.curveJetWeights i : ℝ)))) := by ring
    _ = (1 + 3 * (d.sigma : ℝ)) ^ (d.m + 1) *
        ((d.K : ℝ) * ((d.w0 : ℝ) / d.v0) * (d.base.theta : ℝ) ^ d.m) := by
      rw [d.curve_product_ratio]
      ring
    _ < 1 := d.sigma_volume
lemma curve_fibre_volume :
    (d.K : ℝ) * (1 + 3 * (d.sigma : ℝ)) ^ d.m *
      (∏ i : Fin d.m, (d.curveDegreeWeights i.succ : ℝ)) /
      (∏ i : Fin d.m, (d.curveJetWeights i.succ : ℝ)) < 1 := by
  calc
    _ = (1 + 3 * (d.sigma : ℝ)) ^ d.m *
        ((d.K : ℝ) * ((∏ i : Fin d.m, (d.curveDegreeWeights i.succ : ℝ)) /
          (∏ i : Fin d.m, (d.curveJetWeights i.succ : ℝ)))) := by ring
    _ = (1 + 3 * (d.sigma : ℝ)) ^ d.m *
        ((d.K : ℝ) * (d.base.theta : ℝ) ^ d.m) := by rw [d.curve_fibre_product_ratio]
    _ < 1 := d.sigma_centers
lemma curve_coordinate_ratio (i : Fin d.m) :
    (1 + (d.sigma : ℝ)) * (d.curveDegreeWeights i.succ : ℝ) <
      (d.curveJetWeights i.succ : ℝ) := by
  simp only [curveDegreeWeights_succ, curveJetWeights_succ, Rat.cast_div]
  apply (lt_div_iff₀ d.base.theta_pos).mpr
  have hi : (0 : ℝ) < d.rationalWeight (i.val + 1) := by exact_mod_cast d.rationalWeight_pos _
  nlinarith [mul_lt_mul_of_pos_right d.sigma_theta hi]
lemma curve_separated_weight_products (A B : Finset (Fin (d.m + 1)))
    (hcard : A.card = B.card) (i : Fin (d.m + 1)) (hi : i ≠ 0)
    (hiA : i ∈ A) (hiB : i ∉ B)
    (hhigh : ∀ j, i < j → (j ∈ A ↔ j ∈ B)) :
    PersistentWeightComparison.comparisonConstant d.m d.sigma *
      (∏ j ∈ B, (d.curveJetWeights j : ℝ)) <
      ∏ j ∈ A, (d.curveDegreeWeights j : ℝ) := by
  classical
  let e : Fin (d.m + 1) ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  have hbound (S : Finset (Fin (d.m + 1))) : S.map e ⊆ Finset.range (d.m + 1) := by
    intro j hj
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hj
    exact Finset.mem_range.mpr k.isLt
  have hbelow : ∀ j ∈ B.map e \ A.map e, j < i.val := by
    intro j hj
    obtain ⟨hjB, hjA⟩ := Finset.mem_sdiff.mp hj
    obtain ⟨k, hkB, rfl⟩ := Finset.mem_map.mp hjB
    by_contra hnot
    have hik : i ≤ k := Fin.le_iff_val_le_val.mpr (Nat.le_of_not_gt hnot)
    have hne : i ≠ k := fun h => hiB (h.symm ▸ hkB)
    have hkA := (hhigh k (lt_of_le_of_ne hik hne)).mpr hkB
    exact hjA (Finset.mem_map.mpr ⟨k, hkA, rfl⟩)
  have hn : 0 < i.val := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
  have h := d.separated_weight_products (A.map e) (B.map e)
    (by simpa using hcard) (hbound A) (hbound B) i.val hn
    (Finset.mem_map.mpr ⟨i, hiA, rfl⟩)
    (by
      intro hmem
      obtain ⟨a, haB, hai⟩ := Finset.mem_map.mp hmem
      have hai' : a = i := Fin.ext hai
      exact hiB (hai' ▸ haB))
    hbelow
  simpa only [Finset.prod_map, e, Function.Embedding.coeFn_mk,
    ← d.curveJetWeights_cast, ← d.curveDegreeWeights_cast,
    PersistentWeightComparison.comparisonConstant, interpolationSeparationConstant] using h
end
end PiExponent.AdmissibleParameters
end OAI
end

-- === MOD 331: OAI.NumberTheory.PiExponent.Approximation.FibreWeightSeparation ===
section
namespace OAI
noncomputable section
open scoped BigOperators
namespace PiExponent.FibreWeightSeparation
theorem positive_indices {m : ℕ} (w cost : Fin (m+1) → ℝ) (C : ℝ)
    (hsep : ∀ A B : Finset (Fin (m+1)), A.card = B.card →
      ∀ i, i ≠ 0 → i ∈ A → i ∉ B →
      (∀ j, i < j → (j ∈ A ↔ j ∈ B)) →
      C * (∏ j ∈ B, cost j) < ∏ j ∈ A, w j) :
    ∀ A B : Finset (Fin m), A.card = B.card →
      ∀ i, i ∈ A → i ∉ B → (∀ j, i < j → (j ∈ A ↔ j ∈ B)) →
      C * (∏ j ∈ B, cost j.succ) < ∏ j ∈ A, w j.succ := by
  intro A B hcard i hiA hiB hlarge
  have h := hsep (A.map (Fin.succEmb m)) (B.map (Fin.succEmb m))
    (by simpa only [Finset.card_map] using hcard) i.succ (Fin.succ_ne_zero i)
    (by simpa using hiA) (by simpa using hiB) (by
      intro j hij
      cases j using Fin.cases with
      | zero => exact (not_lt_of_ge (Fin.zero_le _) hij).elim
      | succ j => simpa using hlarge j (Fin.succ_lt_succ_iff.mp hij))
  simpa only [Finset.prod_map, Fin.coe_succEmb] using h
end PiExponent.FibreWeightSeparation
end
end OAI
end

-- === MOD 332: OAI.NumberTheory.PiExponent.Geometry.CurveParameterFinite ===
section
namespace OAI
namespace PiExponent.CurveParameterFinite
theorem finiteDimensional_adjoin_singleton
    (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Algebra.EssFiniteType F E] (htrdeg : Algebra.trdeg F E ≤ 1)
    {g : E} (hg : Transcendental F g) :
    FiniteDimensional (IntermediateField.adjoin F {g}) E := by
  have hind : AlgebraicIndependent F (fun z : ({g} : Set E) => (z : E)) := by
    rw [algebraicIndependent_singleton_iff ⟨g, rfl⟩]
    exact hg
  have hb := hind.isTranscendenceBasis_of_trdeg_le_of_finite (by simpa using htrdeg)
  have hrange : Set.range (fun z : ({g} : Set E) => (z : E)) = {g} :=
    Subtype.range_coe
  let : Algebra.IsAlgebraic (IntermediateField.adjoin F {g}) E := by
    have ha := hb.isAlgebraic_field
    rw [hrange] at ha
    exact ha
  let : Algebra.EssFiniteType (IntermediateField.adjoin F {g}) E :=
    Algebra.EssFiniteType.of_comp F (IntermediateField.adjoin F {g}) E
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic
theorem finite_over_every_parameter
    (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Algebra.EssFiniteType F E] (htrdeg : Algebra.trdeg F E = 1) :
    ∀ g : E, Transcendental F g →
      FiniteDimensional (IntermediateField.adjoin F {g}) E :=
  fun _ hg => finiteDimensional_adjoin_singleton F E htrdeg.le hg
end PiExponent.CurveParameterFinite
end OAI
end

-- === MOD 333: OAI.NumberTheory.PiExponent.Geometry.WeightedCurveDegree ===
section
namespace OAI
open scoped BigOperators
namespace PiExponent.WeightedCurveDegree
public noncomputable def integerOrder {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) (x : Kˣ) : ℤ :=
  (v (x : K)).untop ((AddValuation.top_iff v).not.mpr x.ne_zero)
@[simp] theorem coe_integerOrder {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) (x : Kˣ) :
    (integerOrder v x : WithTop ℤ) = v (x : K) := WithTop.coe_untop _ _
@[simp] theorem integerOrder_one {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) : integerOrder v 1 = 0 := by
  apply WithTop.coe_injective
  simp
@[simp] theorem integerOrder_mul {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) (x y : Kˣ) :
    integerOrder v (x * y) = integerOrder v x + integerOrder v y := by
  apply WithTop.coe_injective
  simp
@[simp] theorem integerOrder_pow {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) (x : Kˣ) (n : ℕ) :
    integerOrder v (x ^ n) = n * integerOrder v x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, integerOrder_mul, ih]; push_cast; ring
@[simp] theorem integerOrder_prod {K ι : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) (s : Finset ι) (x : ι → Kˣ) :
    integerOrder v (∏ i ∈ s, x i) = ∑ i ∈ s, integerOrder v (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, ih]
theorem integerOrder_monomial {K ι : Type*} [Field K] [Fintype ι]
    (v : AddValuation K (WithTop ℤ)) (x : ι → Kˣ) (a : ι → ℕ) :
    integerOrder v (∏ i, x i ^ a i) = ∑ i, (a i : ℤ) * integerOrder v (x i) := by
  simp
public noncomputable def weightedPole {ι : Type*} [Fintype ι]
    (w z : ι → ℚ) : ℚ :=
  (Finset.univ : Finset (Option ι)).sup' Finset.univ_nonempty
    (fun i => i.elim 0 (fun j => -z j / w j))
theorem weightedPole_nonneg {ι : Type*} [Fintype ι] (w z : ι → ℚ) :
    0 ≤ weightedPole w z := by
  exact Finset.le_sup' (fun i : Option ι => i.elim 0 (fun j => -z j / w j))
    (Finset.mem_univ (none : Option ι))
theorem div_le_weightedPole {ι : Type*} [Fintype ι] (w z : ι → ℚ) (i : ι) :
    -z i / w i ≤ weightedPole w z := by
  exact Finset.le_sup' (fun o : Option ι => o.elim 0 (fun j => -z j / w j))
    (Finset.mem_univ (some i))
theorem monomial_pole_le {ι : Type*} [Fintype ι]
    (w z : ι → ℚ) (hw : ∀ i, 0 < w i) (a : ι → ℕ) {R : ℚ}
    (ha : (∑ i, w i * (a i : ℚ)) ≤ R) :
    -(∑ i, (a i : ℚ) * z i) ≤ R * weightedPole w z := by
  have hcoord (i : ι) : -z i ≤ w i * weightedPole w z := by
    have h := (div_le_iff₀ (hw i)).mp (div_le_weightedPole w z i)
    simpa [mul_comm] using h
  calc
    _ = ∑ i, (a i : ℚ) * (-z i) := by simp [Finset.sum_neg_distrib]
    _ ≤ ∑ i, (a i : ℚ) * (w i * weightedPole w z) := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (hcoord i) (Nat.cast_nonneg _)
    _ = (∑ i, w i * (a i : ℚ)) * weightedPole w z := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ R * weightedPole w z :=
      mul_le_mul_of_nonneg_right ha (weightedPole_nonneg w z)
theorem monomial_max_pole_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w z : ι → ℚ) (hw : ∀ i, 0 < w i) {R : ℚ} (_hR : 0 < R)
    (powers : ι → ℕ) (hpowers : ∀ i, w i * (powers i : ℚ) = R)
    (monomials : Finset (ι → ℕ)) (hzero : 0 ∈ monomials)
    (hpure : ∀ i, Pi.single i (powers i) ∈ monomials)
    (hbudget : ∀ a ∈ monomials, (∑ i, w i * (a i : ℚ)) ≤ R) :
    monomials.sup' ⟨0, hzero⟩ (fun a => -(∑ i, (a i : ℚ) * z i)) =
      R * weightedPole w z := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro a ha
    exact monomial_pole_le w z hw a (hbudget a ha)
  · obtain ⟨o, _, ho⟩ := Finset.exists_mem_eq_sup'
      (s := (Finset.univ : Finset (Option ι))) Finset.univ_nonempty
      (fun i => i.elim 0 (fun j => -z j / w j))
    change weightedPole w z = _ at ho
    rw [ho]
    cases o with
    | none =>
      simpa using Finset.le_sup' (fun a => -(∑ i, (a i : ℚ) * z i)) hzero
    | some i =>
      have hp := Finset.le_sup' (fun a => -(∑ j, (a j : ℚ) * z j)) (hpure i)
      have hs : (∑ j, (((Pi.single i (powers i) : ι → ℕ) j) : ℚ) * z j) = (powers i : ℚ) * z i := by
        simp [Pi.single_apply]
      rw [hs] at hp
      change R * (-z i / w i) ≤ _
      have he : R * (-z i / w i) = -(powers i : ℚ) * z i := by
        rw [← hpowers i]
        field_simp [ne_of_gt (hw i)]
      rw [he]
      simpa using hp
theorem valuation_monomial_max_pole_eq
    {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (v : AddValuation K (WithTop ℤ)) (x : ι → Kˣ)
    (w : ι → ℚ) (hw : ∀ i, 0 < w i) {R : ℚ} (hR : 0 < R)
    (powers : ι → ℕ) (hpowers : ∀ i, w i * (powers i : ℚ) = R)
    (monomials : Finset (ι → ℕ)) (hzero : 0 ∈ monomials)
    (hpure : ∀ i, Pi.single i (powers i) ∈ monomials)
    (hbudget : ∀ a ∈ monomials, (∑ i, w i * (a i : ℚ)) ≤ R) :
    monomials.sup' ⟨0, hzero⟩
        (fun a => -(integerOrder v (∏ i, x i ^ a i) : ℚ)) =
      R * weightedPole w (fun i => (integerOrder v (x i) : ℚ)) := by
  simpa only [integerOrder_monomial, Int.cast_sum, Int.cast_mul, Int.cast_natCast] using
    monomial_max_pole_eq w (fun i => (integerOrder v (x i) : ℚ)) hw hR
      powers hpowers monomials hzero hpure hbudget
public noncomputable def monomialPoleCoefficient
    {K ι : Type*} [Field K] [Fintype ι]
    (v : AddValuation K (WithTop ℤ)) (x : ι → Kˣ)
    (monomials : Finset (ι → ℕ)) (hzero : 0 ∈ monomials) : ℤ :=
  monomials.sup' ⟨0, hzero⟩ (fun a => -integerOrder v (∏ i, x i ^ a i))
theorem monomialPoleCoefficient_nonneg
    {K ι : Type*} [Field K] [Fintype ι]
    (v : AddValuation K (WithTop ℤ)) (x : ι → Kˣ)
    (monomials : Finset (ι → ℕ)) (hzero : 0 ∈ monomials) :
    0 ≤ monomialPoleCoefficient v x monomials hzero := by
  have h := Finset.le_sup' (fun a => -integerOrder v (∏ i, x i ^ a i)) hzero
  simpa [monomialPoleCoefficient] using h
theorem monomialPoleCoefficient_eq
    {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (v : AddValuation K (WithTop ℤ)) (x : ι → Kˣ)
    (w : ι → ℚ) (hw : ∀ i, 0 < w i) {R : ℚ} (hR : 0 < R)
    (powers : ι → ℕ) (hpowers : ∀ i, w i * (powers i : ℚ) = R)
    (monomials : Finset (ι → ℕ)) (hzero : 0 ∈ monomials)
    (hpure : ∀ i, Pi.single i (powers i) ∈ monomials)
    (hbudget : ∀ a ∈ monomials, (∑ i, w i * (a i : ℚ)) ≤ R) :
    (monomialPoleCoefficient v x monomials hzero : ℚ) =
      R * weightedPole w (fun i => (integerOrder v (x i) : ℚ)) := by
  unfold monomialPoleCoefficient
  rw [Finset.apply_sup'_eq_sup'_comp ⟨0, hzero⟩ (fun n : ℤ => (n : ℚ))
    (by intro a b; exact_mod_cast (show max a b = max a b from rfl))]
  simpa only [Function.comp_def, Int.cast_neg] using
    valuation_monomial_max_pole_eq v x w hw hR powers hpowers monomials hzero hpure hbudget
theorem monomialPoleCoefficient_eq_zero
    {K ι : Type*} [Field K] [Fintype ι]
    (v : AddValuation K (WithTop ℤ)) (x : ι → Kˣ)
    (monomials : Finset (ι → ℕ)) (hzero : 0 ∈ monomials)
    (hx : ∀ i, integerOrder v (x i) = 0) :
    monomialPoleCoefficient v x monomials hzero = 0 := by
  unfold monomialPoleCoefficient
  simp only [integerOrder_prod, integerOrder_pow, hx, mul_zero, Finset.sum_const_zero, neg_zero]
  exact Finset.sup'_const _ _
public noncomputable def monomialPoleDivisor
    {K ι P : Type*} [Field K] [Fintype ι]
    (v : P → AddValuation K (WithTop ℤ)) (x : ι → Kˣ)
    (monomials : Finset (ι → ℕ)) (hzero : 0 ∈ monomials)
    (support : Finset P)
    (hsupport : ∀ p ∉ support, ∀ i, integerOrder (v p) (x i) = 0) : P →₀ ℤ :=
  Finsupp.onFinset support (fun p => monomialPoleCoefficient (v p) x monomials hzero)
    (by
      intro p hp
      by_contra hnot
      exact hp (monomialPoleCoefficient_eq_zero (v p) x monomials hzero (hsupport p hnot)))
@[simp] theorem monomialPoleDivisor_apply
    {K ι P : Type*} [Field K] [Fintype ι]
    (v : P → AddValuation K (WithTop ℤ)) (x : ι → Kˣ)
    (monomials : Finset (ι → ℕ)) (hzero : 0 ∈ monomials)
    (support : Finset P)
    (hsupport : ∀ p ∉ support, ∀ i, integerOrder (v p) (x i) = 0) (p : P) :
    monomialPoleDivisor v x monomials hzero support hsupport p =
      monomialPoleCoefficient (v p) x monomials hzero := by
  unfold monomialPoleDivisor
  exact Finsupp.onFinset_apply
theorem monomialPoleDivisor_effective
    {K ι P : Type*} [Field K] [Fintype ι]
    (v : P → AddValuation K (WithTop ℤ)) (x : ι → Kˣ)
    (monomials : Finset (ι → ℕ)) (hzero : 0 ∈ monomials)
    (support : Finset P)
    (hsupport : ∀ p ∉ support, ∀ i, integerOrder (v p) (x i) = 0) :
    0 ≤ monomialPoleDivisor v x monomials hzero support hsupport := by
  intro p
  exact monomialPoleCoefficient_nonneg (v p) x monomials hzero
theorem monomialPoleDivisor_degree_eq
    {K ι P : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (v : P → AddValuation K (WithTop ℤ)) (x : ι → Kˣ)
    (w : ι → ℚ) (hw : ∀ i, 0 < w i) {R : ℚ} (hR : 0 < R)
    (powers : ι → ℕ) (hpowers : ∀ i, w i * (powers i : ℚ) = R)
    (monomials : Finset (ι → ℕ)) (hzero : 0 ∈ monomials)
    (hpure : ∀ i, Pi.single i (powers i) ∈ monomials)
    (hbudget : ∀ a ∈ monomials, (∑ i, w i * (a i : ℚ)) ≤ R)
    (support : Finset P)
    (hsupport : ∀ p ∉ support, ∀ i, integerOrder (v p) (x i) = 0) :
    ((monomialPoleDivisor v x monomials hzero support hsupport).sum (fun _ n => n) : ℚ) =
      R * ∑ p ∈ support, weightedPole w (fun i => (integerOrder (v p) (x i) : ℚ)) := by
  unfold monomialPoleDivisor
  rw [Finsupp.sum_onFinset _ _ _ _ (by intro p _; rfl)]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  exact monomialPoleCoefficient_eq (v p) x w hw hR powers hpowers monomials hzero hpure hbudget
@[simp] theorem integerOrder_inv {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) (x : Kˣ) :
    integerOrder v x⁻¹ = -integerOrder v x := by
  apply WithTop.coe_injective
  simp
@[simp] theorem integerOrder_div {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) (x y : Kˣ) :
    integerOrder v (x / y) = integerOrder v x - integerOrder v y := by
  simp [div_eq_mul_inv, sub_eq_add_neg]
theorem mem_valuationSubring_iff_order_nonneg {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) (x : Kˣ) :
    (x : K) ∈ v.toValuation.valuationSubring ↔ 0 ≤ integerOrder v x := by
  change (0 : WithTop ℤ) ≤ v (x : K) ↔ 0 ≤ integerOrder v x
  rw [← coe_integerOrder]
  exact WithTop.coe_le_coe
theorem exists_regular_monomial_chart
    {K ι : Type*} [Field K] [Fintype ι]
    (v : AddValuation K (WithTop ℤ)) (x : ι → Kˣ)
    (monomials : Finset (ι → ℕ)) (hzero : 0 ∈ monomials) :
    ∃ a ∈ monomials,
      integerOrder v (∏ i, x i ^ a i) = -monomialPoleCoefficient v x monomials hzero ∧
      (∀ b ∈ monomials,
        (((∏ i, x i ^ b i) / (∏ i, x i ^ a i) : Kˣ) : K) ∈
          v.toValuation.valuationSubring) ∧
      (((∏ i, x i ^ a i) / (∏ i, x i ^ a i) : Kˣ) : K) = 1 := by
  obtain ⟨a, ha, hmax⟩ := Finset.exists_mem_eq_sup' ⟨0, hzero⟩
    (fun a => -integerOrder v (∏ i, x i ^ a i))
  change monomialPoleCoefficient v x monomials hzero = _ at hmax
  refine ⟨a, ha, by linarith, ?_, ?_⟩
  · intro b hb
    apply (mem_valuationSubring_iff_order_nonneg v _).mpr
    rw [integerOrder_div]
    have h := Finset.le_sup' (fun a => -integerOrder v (∏ i, x i ^ a i)) hb
    change -integerOrder v (∏ i, x i ^ b i) ≤ monomialPoleCoefficient v x monomials hzero at h
    linarith
  · simp
end PiExponent.WeightedCurveDegree
end OAI
end

-- === MOD 334: OAI.NumberTheory.PiExponent.Geometry.CurveLocalOrder ===
section
namespace OAI
open scoped BigOperators nonZeroDivisors
open IsLocalRing IsDiscreteValuationRing
namespace PiExponent.CurveLocalOrder
theorem length_quotient_span_eq_addVal
    {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    {a : A} (ha : a ≠ 0) :
    Module.length A (A ⧸ Ideal.span {a}) = IsDiscreteValuationRing.addVal A a := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible A
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hϖ
  rw [IsDiscreteValuationRing.addVal_def' u hϖ]
  rw [Ideal.span_singleton_mul_left_unit u.isUnit,
    ← Ideal.span_singleton_pow, ← hϖ.maximalIdeal_eq]
  exact IsDiscreteValuationRing.length_quotient_pow_maximalIdeal A n
public def enatToIntegerOrder : ℕ∞ →+ WithTop ℤ where
  toFun := ENat.map (fun n : ℕ => (n : ℤ))
  map_zero' := by simp
  map_add' a b := ENat.map_add (Nat.castAddMonoidHom ℤ) a b
@[simp] theorem enatToIntegerOrder_top : enatToIntegerOrder ⊤ = ⊤ := rfl
@[simp] theorem enatToIntegerOrder_natCast (n : ℕ) :
    enatToIntegerOrder n = (n : WithTop ℤ) := rfl
@[simp] theorem enatToIntegerOrder_eq_top_iff (n : ℕ∞) :
    enatToIntegerOrder n = ⊤ ↔ n = ⊤ := ENat.map_eq_top_iff
theorem enatToIntegerOrder_monotone : Monotone enatToIntegerOrder := by
  apply ENat.monotone_map_iff.mpr
  intro m n h
  change (m : ℤ) ≤ (n : ℤ)
  exact_mod_cast h
public noncomputable def localAddValuation
    (A : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] :
    AddValuation A (WithTop ℤ) :=
  (IsDiscreteValuationRing.addVal A).map enatToIntegerOrder
    enatToIntegerOrder_top enatToIntegerOrder_monotone
@[simp] theorem localAddValuation_apply
    {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] (a : A) :
    localAddValuation A a = enatToIntegerOrder (IsDiscreteValuationRing.addVal A a) := rfl
@[simp] theorem localAddValuation_eq_top_iff
    {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] (a : A) :
    localAddValuation A a = ⊤ ↔ a = 0 := by
  rw [localAddValuation_apply, enatToIntegerOrder_eq_top_iff,
    IsDiscreteValuationRing.addVal_eq_top_iff]
theorem nonZeroDivisors_le_primeCompl
    (A : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] :
    nonZeroDivisors A ≤ (localAddValuation A).toValuation.supp.primeCompl := by
  intro a ha
  change localAddValuation A a ≠ ⊤
  rw [ne_eq, localAddValuation_eq_top_iff]
  exact mem_nonZeroDivisors_iff_ne_zero.mp ha
public noncomputable def fractionAddValuation
    (A K : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [Algebra A K] [IsFractionRing A K] : AddValuation K (WithTop ℤ) :=
  AddValuation.ofValuation
    ((localAddValuation A).toValuation.extendToLocalization
      (nonZeroDivisors_le_primeCompl A) K)
@[simp] theorem fractionAddValuation_algebraMap
    {A K : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [Algebra A K] [IsFractionRing A K] (a : A) :
    fractionAddValuation A K (algebraMap A K a) = localAddValuation A a := by
  exact Valuation.extendToLocalization_apply_map_apply
    (localAddValuation A).toValuation (nonZeroDivisors_le_primeCompl A) K a
theorem fraction_order_eq_principal_colength
    {A K : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [Algebra A K] [IsFractionRing A K] {a : A} (ha : a ≠ 0) :
    fractionAddValuation A K (algebraMap A K a) =
      enatToIntegerOrder (Module.length A (A ⧸ Ideal.span {a})) := by
  rw [fractionAddValuation_algebraMap, localAddValuation_apply,
    length_quotient_span_eq_addVal ha]
theorem principal_colength_ne_top
    {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    {a : A} (ha : a ≠ 0) : Module.length A (A ⧸ Ideal.span {a}) ≠ ⊤ := by
  rw [length_quotient_span_eq_addVal ha]
  exact IsDiscreteValuationRing.addVal_eq_top_iff.not.mpr ha
theorem integerOrder_field_image_eq_length
    {A K : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [Algebra A K] [IsFractionRing A K] {a : A} (ha : a ≠ 0) :
    WeightedCurveDegree.integerOrder (fractionAddValuation A K)
      (Units.mk0 (algebraMap A K a) ((map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr ha)) =
        ((Module.length A (A ⧸ Ideal.span {a})).toNat : ℤ) := by
  apply WithTop.coe_injective
  rw [WeightedCurveDegree.coe_integerOrder]
  change fractionAddValuation A K (algebraMap A K a) = _
  rw [fraction_order_eq_principal_colength ha]
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (principal_colength_ne_top ha)
  rw [← hn]
  simp
theorem atPrime_principal_colength
    {S : Type*} [CommRing S] [IsDedekindDomain S]
    (q : IsDedekindDomain.HeightOneSpectrum S) {a : S} (ha : a ≠ 0) :
    let A := Localization.AtPrime q.asIdeal
    letI : IsDiscreteValuationRing A :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain S q.ne_bot A
    Module.length A (A ⧸ Ideal.span {algebraMap S A a}) =
      IsDiscreteValuationRing.addVal A (algebraMap S A a) := by
  dsimp only
  let : IsDiscreteValuationRing (Localization.AtPrime q.asIdeal) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain S q.ne_bot _
  apply length_quotient_span_eq_addVal
  exact (map_ne_zero_iff _ (IsLocalization.injective
    (Localization.AtPrime q.asIdeal) q.asIdeal.primeCompl_le_nonZeroDivisors)).mpr ha
theorem ramificationIdx_eq_local_order
    {R S : Type*} [CommRing R] [CommRing S] [IsDedekindDomain S]
    [Algebra R S] (t : R) (q : Ideal S) [q.IsPrime]
    [q.LiesOver (Ideal.span {t})] (hq : q ≠ ⊥)
    (ht : algebraMap R (Localization.AtPrime q) t ≠ 0) :
    letI : IsDiscreteValuationRing (Localization.AtPrime q) :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain S hq _
    q.ramificationIdx R =
      (IsDiscreteValuationRing.addVal (Localization.AtPrime q)
        (algebraMap R (Localization.AtPrime q) t)).toNat := by
  let : IsDiscreteValuationRing (Localization.AtPrime q) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain S hq _
  rw [Ideal.ramificationIdx_eq (Ideal.span {t}) q,
    Ideal.map_span, Set.image_singleton, length_quotient_span_eq_addVal ht]
theorem finite_over_coefficient_field_of_finite_length
    {F A M : Type*} [Field F] [CommRing A] [Algebra F A] [IsLocalRing A]
    [AddCommGroup M] [Module A M] [Module F M] [IsScalarTower F A M]
    (ε : A →+* F) (hε : ∀ c : F, ε (algebraMap F A c) = c)
    (hM : IsFiniteLength A M) : Module.Finite F M := by
  have hlength := PiExponentJets.W24.length_eq_coefficient_length ε hε hM
  have hF : IsFiniteLength F M := Module.length_ne_top_iff.mp (by
    rw [← hlength]
    exact Module.length_ne_top_iff.mpr hM)
  let : IsNoetherian F M := (isFiniteLength_iff_isNoetherian_isArtinian.mp hF).1
  infer_instance
theorem principal_quotient_finite_over_coefficient_field
    {F A : Type*} [Field F] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Algebra F A] (ε : A →+* F) (hε : ∀ c : F, ε (algebraMap F A c) = c)
    {a : A} (ha : a ≠ 0) : Module.Finite F (A ⧸ Ideal.span {a}) := by
  exact finite_over_coefficient_field_of_finite_length ε hε
    (Module.length_ne_top_iff.mp (principal_colength_ne_top ha))
theorem principal_quotient_finrank_eq_order
    {F A : Type*} [Field F] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Algebra F A] (ε : A →+* F) (hε : ∀ c : F, ε (algebraMap F A c) = c)
    {a : A} (ha : a ≠ 0) :
    (Module.finrank F (A ⧸ Ideal.span {a}) : ℕ∞) = IsDiscreteValuationRing.addVal A a := by
  let := principal_quotient_finite_over_coefficient_field ε hε ha
  rw [← PiExponentJets.W24.module_length_eq_finrank_of_augmentation ε hε]
  exact length_quotient_span_eq_addVal ha
public noncomputable def residueCoefficientEquiv
    (F A : Type*) [Field F] [IsAlgClosed F] [CommRing A] [Algebra F A]
    [IsLocalRing A] [Algebra.IsIntegral F (IsLocalRing.ResidueField A)] :
    F ≃ₐ[F] IsLocalRing.ResidueField A :=
  AlgEquiv.ofBijective (Algebra.ofId F (IsLocalRing.ResidueField A))
    IsAlgClosed.algebraMap_bijective_of_isIntegral
public noncomputable def residueAugmentation
    (F A : Type*) [Field F] [IsAlgClosed F] [CommRing A] [Algebra F A]
    [IsLocalRing A] [Algebra.IsIntegral F (IsLocalRing.ResidueField A)] : A →+* F :=
  (residueCoefficientEquiv F A).symm.toRingHom.comp (IsLocalRing.residue A)
@[simp] theorem residueAugmentation_algebraMap
    (F A : Type*) [Field F] [IsAlgClosed F] [CommRing A] [Algebra F A]
    [IsLocalRing A] [Algebra.IsIntegral F (IsLocalRing.ResidueField A)] (c : F) :
    residueAugmentation F A (algebraMap F A c) = c := by
  change (residueCoefficientEquiv F A).symm
    (algebraMap A (IsLocalRing.ResidueField A) (algebraMap F A c)) = c
  rw [← IsScalarTower.algebraMap_apply F A (IsLocalRing.ResidueField A)]
  exact (residueCoefficientEquiv F A).symm.commutes c
theorem principal_quotient_finrank_eq_order_of_algClosed
    {F A : Type*} [Field F] [IsAlgClosed F] [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Algebra F A]
    [Algebra.IsIntegral F (IsLocalRing.ResidueField A)] {a : A} (ha : a ≠ 0) :
    (Module.finrank F (A ⧸ Ideal.span {a}) : ℕ∞) = IsDiscreteValuationRing.addVal A a :=
  principal_quotient_finrank_eq_order (residueAugmentation F A)
    (residueAugmentation_algebraMap F A) ha
end PiExponent.CurveLocalOrder
end OAI
end

namespace OMA.R_wp_convergence_of_the_flint_hills_series_R1_H1_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := OAI.PiExponent.PowerCover._milestoneProp_4.{0, 0}

def H2 : Prop := OAI.PiExponent.PowerCover._milestoneProp_4.{0, 0} → ∀ ν : ℝ, 2 < ν → ∀ d : OAI.PiExponent.DeterminantContradiction.FixedData ν, ∀ L : ℝ, ∃ H : ℝ, L ≤ H ∧ Function.Surjective (OAI.PiExponent.DeterminantContradiction.actualMatrix d H).mulVecLin

theorem main : H1 → H2 → OMA.R_wp_convergence_of_the_flint_hills_series_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 _
  exact h2 h1

end OMA.R_wp_convergence_of_the_flint_hills_series_R1_H1_R1_H2_R1_H2_R1_H2_R1
