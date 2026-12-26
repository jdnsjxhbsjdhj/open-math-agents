import OMAReductions.R_wp_convergence_of_the_flint_hills_series_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, "The irrationality exponent of pi is 2" (2026),
repo https://github.com/openai/math, commit 3344da59991ed94f9ba711217b29c1d760badfa6,
path lean/OAI/NumberTheory/PiExponent, license Apache-2.0.
Statement H1 of wp-convergence-of-the-flint-hills-series.R1 credited to @mucoucah.
This closed atomic reduction tree partitions the 839-module (4.1 MB) formal proof of
`GlobalInterpolationStatement` into 9 reductions and 10 leaf proofs (each <= 460 KB).
-/

-- === MOD 593: OAI.NumberTheory.PiExponent.Ampleness.AmpleThresholdPolynomial ===
section
namespace OAI
namespace PiExponent.NumericalAmpleness
open Set
open scoped Topology
theorem polynomial_pos_at_left_of_margin
    (P : Polynomial ℝ) (d : ℕ) (r ε b : ℝ) (hr : 0 ≤ r) (hε : 0 < ε)
    (hrb : r < b) (hpositive : 0 < P.eval b)
    (hderivative : ∀ t : ℝ, r < t →
      (t + ε) * P.derivative.eval t ≤ (d : ℝ) * P.eval t) :
    0 < P.eval r := by
  let Q : ℝ → ℝ := fun t => P.eval t / (t+ε)^d
  have hbase (x : ℝ) (hx : x ∈ Icc r b) : 0 < x+ε := by
    have := hx.1
    linarith
  have hderiv (x : ℝ) (hx : x ∈ Icc r b) :
      HasDerivAt Q
        ((P.derivative.eval x * (x+ε)^d -
          P.eval x * ((d:ℝ) * (x+ε)^(d-1))) / ((x+ε)^d)^2) x := by
    convert! (P.hasDerivAt x).div (((hasDerivAt_id x).add_const ε).pow d)
      (pow_ne_zero d (ne_of_gt (hbase x hx))) using 1
    simp
  have hanti : AntitoneOn Q (Icc r b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc r b)
    · exact P.continuousOn.div ((continuous_id.add continuous_const).pow d).continuousOn
        (fun x hx => pow_ne_zero d (ne_of_gt (hbase x hx)))
    · intro x hx
      exact (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : r < x := (show x ∈ Ioo r b by simpa only [interior_Icc] using hx).1
      have h := hderivative x hx'
      rw [(hderiv x (interior_subset hx)).deriv]
      apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
      cases d with
      | zero =>
        simp only [Nat.cast_zero, zero_mul, pow_zero, mul_one, mul_zero, sub_zero] at h ⊢
        exact nonpos_of_mul_nonpos_left (by simpa only [mul_comm] using h)
          (hbase x (interior_subset hx))
      | succ n =>
        have he : P.derivative.eval x * (x+ε)^(n+1) -
            P.eval x * ((n+1:ℕ):ℝ) * (x+ε)^n =
            (x+ε)^n * ((x+ε)*P.derivative.eval x - ((n+1:ℕ):ℝ)*P.eval x) := by
          rw [pow_succ]
          ring
        have hn : (x+ε)^n * ((x+ε)*P.derivative.eval x -
            ((n+1:ℕ):ℝ)*P.eval x) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (le_of_lt (pow_pos (hbase x (interior_subset hx)) n))
            (sub_nonpos.mpr h)
        simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel, ← mul_assoc, he] using hn
  have hle : Q b ≤ Q r := hanti ⟨le_rfl,hrb.le⟩ ⟨hrb.le,le_rfl⟩ hrb.le
  have hq : 0 < Q b := div_pos hpositive
    (pow_pos (by linarith) d)
  exact (div_pos_iff_of_pos_right (pow_pos (by linarith : 0 < r+ε) d)).mp (hq.trans_le hle)
theorem polynomial_pos_at_boundary_of_margin
    (P : Polynomial ℝ) (d : ℕ) (r ε : ℝ) (hr : 0 ≤ r) (hε : 0 < ε)
    (hpositive : ∀ t : ℝ, r < t → 0 < P.eval t)
    (hderivative : ∀ t : ℝ, r < t →
      (t+ε) * P.derivative.eval t ≤ (d:ℝ) * P.eval t) : 0 < P.eval r :=
  polynomial_pos_at_left_of_margin P d r ε (r+1) hr hε (by linarith)
    (hpositive (r+1) (by linarith)) hderivative
theorem polynomial_pos_at_boundary_of_rational_margin
    (P : Polynomial ℝ) (d : ℕ) (r ε : ℝ) (hr : 0 ≤ r) (hε : 0 < ε)
    (hpositive : ∀ t : ℚ, r < (t:ℝ) → 0 < P.eval (t:ℝ))
    (hderivative : ∀ t : ℚ, r < (t:ℝ) →
      ((t:ℝ)+ε) * P.derivative.eval (t:ℝ) ≤ (d:ℝ) * P.eval (t:ℝ)) :
    0 < P.eval r := by
  have hreal (x : ℝ) : x ≤ r ∨ (x+ε)*P.derivative.eval x ≤ (d:ℝ)*P.eval x := by
    refine DenseRange.induction_on
      (Rat.denseRange_cast : DenseRange (fun q : ℚ => (q:ℝ))) x ?_ ?_
    · exact isClosed_le continuous_id continuous_const |>.union
        (isClosed_le ((continuous_id.add continuous_const).mul P.derivative.continuous)
          (continuous_const.mul P.continuous))
    · intro q
      by_cases hq : (q:ℝ) ≤ r
      · exact Or.inl hq
      · exact Or.inr (hderivative q (lt_of_not_ge hq))
  obtain ⟨b,hrb,hb⟩ := exists_rat_btwn (show r < r+1 by linarith)
  exact polynomial_pos_at_left_of_margin P d r ε (b:ℝ) hr hε hrb (hpositive b hrb)
    (fun x hx => (hreal x).resolve_left (not_le_of_gt hx))
theorem nonnegative_rat_nat_ratio (q : ℚ) (hq : 0 ≤ q) :
    ∃ a b : ℕ, 0 < b ∧ (q:ℝ) = (a:ℝ)/b := by
  refine ⟨q.num.natAbs,q.den,q.pos,?_⟩
  have hn : 0 ≤ q.num := Rat.num_nonneg.mpr hq
  rw [Rat.cast_def, Nat.cast_natAbs, abs_of_nonneg hn]
theorem exists_positive_rational_below_of_polynomial_pos
    (P : Polynomial ℝ) (r : ℝ) (hr : 0 < r) (hP : 0 < P.eval r) :
    ∃ q : ℚ, 0 < (q:ℝ) ∧ (q:ℝ) < r ∧ 0 < P.eval (q:ℝ) := by
  have hn : {t : ℝ | 0 < P.eval t} ∈ 𝓝 r :=
    P.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hP)
  obtain ⟨a,ha,hsub⟩ := exists_Ioc_subset_of_mem_nhds' hn hr
  obtain ⟨q,haq,hqr⟩ := exists_rat_btwn ha.2
  exact ⟨q,ha.1.trans_lt haq,hqr,hsub ⟨haq,hqr.le⟩⟩
end PiExponent.NumericalAmpleness
end OAI
end

-- === MOD 594: OAI.NumberTheory.PiExponent.Approximation.SectionImageSupport ===
section
namespace OAI
namespace PiExponent.SectionImageSupport
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
open PiExponent.SectionImageIdeal
variable {X : Scheme.{0}} {M : X.Modules}
lemma isoOpen_preimage_on_frame (φ : M ⟶ structureSheaf X) (U : X.Opens)
    (e : M.restrict U.ι ≅ structureSheaf U.toScheme) :
    U.ι ⁻¹ᵁ SectionOpens.isoOpen φ = U.toScheme.basicOpen
      (endValue (e.inv ≫ (Scheme.Modules.restrictFunctor U.ι).map φ ≫
        (Scheme.Modules.restrictUnitIso U.ι).hom)) := by
  rw [← SectionOpens.isoOpen_restrict φ U.ι]
  let ψ := (Scheme.Modules.restrictFunctor U.ι).map φ
  calc
    SectionOpens.isoOpen ψ = SectionOpens.isoOpen
        (ψ ≫ (Scheme.Modules.restrictUnitIso U.ι).hom) :=
      (SectionOpens.isoOpen_postcomp ψ (Scheme.Modules.restrictUnitIso U.ι)).symm
    _ = SectionOpens.isoOpen (e.inv ≫ ψ ≫ (Scheme.Modules.restrictUnitIso U.ι).hom) :=
      (SectionOpens.isoOpen_precomp e.symm _).symm
    _ = _ := by
      simpa only [coefficient, Iso.refl_hom, Category.comp_id] using!
        (isoOpen_eq_basicOpen (Iso.refl (O U.toScheme))
          (e.inv ≫ ψ ≫ (Scheme.Modules.restrictUnitIso U.ι).hom))
lemma preimage_basicOpen_topIso_hom (U : X.Opens) (a : Γ(U.toScheme,⊤)) :
    U.ι ⁻¹ᵁ X.basicOpen (U.topIso.hom a) = U.toScheme.basicOpen a := by
  rw [← U.ι_image_basicOpen_topIso_inv (U.topIso.hom a), U.ι.preimage_image_eq]
  rw [Iso.hom_inv_id_apply]
theorem imageIdealSheaf_support (L : LineBundle X)
    (φ : L.sheaf ⟶ structureSheaf X) :
    letI := PiExponent.GeometrySupport.LineBundleCoherent.lineBundle_isFinitePresentation L
    letI : SheafOfModules.IsQuasicoherent L.sheaf :=
      (SheafOfModules.IsFinitePresentation.exists_quasicoherentData L.sheaf).choose.isQuasicoherent
    ((imageIdealSheaf φ).support : Set X) = (SectionOpens.isoOpen φ : Set X)ᶜ := by
  let := PiExponent.GeometrySupport.LineBundleCoherent.lineBundle_isFinitePresentation L
  let : SheafOfModules.IsQuasicoherent L.sheaf :=
    (SheafOfModules.IsFinitePresentation.exists_quasicoherentData L.sheaf).choose.isQuasicoherent
  ext x
  obtain ⟨V, hxV, ⟨eV⟩⟩ := L.locallyRankOne x
  obtain ⟨W, hW, hxW, hWV⟩ := exists_isAffineOpen_mem_and_subset hxV
  let A : X.affineOpens := ⟨W, hW⟩
  let e : L.sheaf.restrict W.ι ≅ structureSheaf W.toScheme := restrictOpenFrame hWV eV
  change x ∈ (imageIdealSheaf φ).support ↔ x ∉ SectionOpens.isoOpen φ
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := A) hxW,
    imageIdealSheaf_on_frame φ A e, X.zeroLocus_span, X.zeroLocus_singleton]
  apply not_congr
  change (⟨x, hxW⟩ : W.toScheme) ∈ W.ι ⁻¹ᵁ X.basicOpen
      (W.topIso.hom (endValue (e.inv ≫ (Scheme.Modules.restrictFunctor W.ι).map φ ≫
        (Scheme.Modules.restrictUnitIso W.ι).hom))) ↔
    (⟨x, hxW⟩ : W.toScheme) ∈ W.ι ⁻¹ᵁ SectionOpens.isoOpen φ
  rw [preimage_basicOpen_topIso_hom, isoOpen_preimage_on_frame φ W e]
end
end PiExponent.SectionImageSupport
end OAI
end

-- === MOD 595: OAI.NumberTheory.PiExponent.Approximation.SectionZeroSupport ===
section
namespace OAI
namespace PiExponent.SectionZeroIdeal
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
open PiExponent.InverseFrames PiExponent.SectionImageSupport
variable {X : Scheme.{0}}
theorem dualSection_isoOpen (L : LineBundle X) (s : GlobalSections X L.sheaf) :
    PiExponentSeshadri.SectionOpens.isoOpen (L.dualSection s) = sectionOpen X s := by
  ext x
  obtain ⟨U,hx,⟨e⟩⟩ := L.locallyRankOne x
  change (⟨x,hx⟩ : U.toScheme) ∈ U.ι ⁻¹ᵁ PiExponentSeshadri.SectionOpens.isoOpen (L.dualSection s) ↔
    (⟨x,hx⟩ : U.toScheme) ∈ U.ι ⁻¹ᵁ PiExponentSeshadri.SectionOpens.isoOpen s
  erw [isoOpen_preimage_on_frame (L.dualSection s) U
    (inverseOpenFrame (lineTensorInverseIso L) U e), dualSection_restrict_coefficient,
    preimage_isoOpen s U.ι e]
theorem zeroIdeal_support (L : LineBundle X) (s : GlobalSections X L.sheaf) :
    ((zeroIdeal L s).support : Set X) = (sectionOpen X s : Set X)ᶜ := by
  let := PiExponent.GeometrySupport.LineBundleCoherent.lineBundle_isFinitePresentation L.inverse
  let : SheafOfModules.IsQuasicoherent L.inverse.sheaf :=
    (SheafOfModules.IsFinitePresentation.exists_quasicoherentData L.inverse.sheaf).choose.isQuasicoherent
  change ((PiExponent.SectionImageIdeal.imageIdealSheaf (L.dualSection s)).support : Set X) = _
  rw [imageIdealSheaf_support, dualSection_isoOpen]
end
end PiExponent.SectionZeroIdeal
end OAI
end

-- === MOD 596: OAI.NumberTheory.PiExponent.Approximation.RegularSectionMono ===
section
namespace OAI
namespace PiExponent.NumericalAmpleness
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
variable {X : Scheme.{0}}
theorem affine_scalar_regular_on_open [IsAffine X] (r : Γ(X, ⊤))
    (hr : r ∈ nonZeroDivisors Γ(X, ⊤)) (U : X.Opens) :
    Function.Injective (fun a : Γ(X, U) =>
      X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op r * a) := by
  intro a b hab
  apply TopCat.Presheaf.section_ext X.sheaf U a b
  intro x hx
  let : Algebra Γ(X, ⊤) (X.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, trivial⟩ : (⊤ : X.Opens))
  have : IsLocalization.AtPrime (X.presheaf.stalk x)
      ((isAffineOpen_top X).primeIdealOf ⟨x, trivial⟩).asIdeal :=
    (isAffineOpen_top X).isLocalization_stalk ⟨x, trivial⟩
  have hreg : X.presheaf.germ ⊤ x trivial r ∈ nonZeroDivisors (X.presheaf.stalk x) :=
    IsLocalization.nonZeroDivisors_le_comap
      (((isAffineOpen_top X).primeIdealOf ⟨x, trivial⟩).asIdeal.primeCompl) (X.presheaf.stalk x) hr
  have h := congrArg (fun v : Γ(X, U) => X.presheaf.germ U x hx v) hab
  simp only [map_mul, TopCat.Presheaf.germ_res_apply] at h
  exact (isRegular_iff_mem_nonZeroDivisors.mpr hreg).left h
theorem scalarEnd_mono_of_regular [IsAffine X] (r : Γ(X, ⊤))
    (hr : r ∈ nonZeroDivisors Γ(X, ⊤)) : Mono (scalarEnd r) := by
  have hm : Mono (scalarEnd r).val := by
    apply PresheafOfModules.mono_of_injective
    intro U
    exact affine_scalar_regular_on_open r hr U.unop
  exact (SheafOfModules.forget X.ringCatSheaf).mono_of_mono_map hm
theorem framed_section_mono_of_regular [IsAffine X] {M : X.Modules}
    (e : M ≅ O X) (s : O X ⟶ M)
    (hr : coefficient e s ∈ nonZeroDivisors Γ(X, ⊤)) : Mono s := by
  have he : s ≫ e.hom = scalarEnd (coefficient e s) := by
    apply endValue_injective
    rw [endValue_scalarEnd]
    rfl
  have hm : Mono (s ≫ e.hom) := by
    rw [he]
    exact scalarEnd_mono_of_regular _ hr
  exact (mono_comp_iff_of_mono s e.hom).mp hm
theorem section_mono_of_regular_affine_frames (L : LineBundle X)
    (s : GlobalSections X L.sheaf)
    (H : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧
      ∃ e : L.sheaf.restrict U.1.ι ≅ O U.1.toScheme,
        coefficient e (restrictSection U.1.ι s) ∈
          nonZeroDivisors Γ(U.1.toScheme, ⊤)) : Mono s := by
  apply CoherentTwist.mono_of_local
  intro x
  obtain ⟨U, hx, e, he⟩ := H x
  have : IsAffine U.1.toScheme := U.2
  have hm : Mono (restrictSection U.1.ι s) := framed_section_mono_of_regular e _ he
  refine ⟨U.1, hx, ?_⟩
  let : IsIso (Scheme.Modules.restrictUnitIso U.1.ι).inv :=
    (Scheme.Modules.restrictUnitIso U.1.ι).isIso_inv
  exact (mono_comp_iff_of_isIso (Scheme.Modules.restrictUnitIso U.1.ι).inv _).mp hm
end
end PiExponent.NumericalAmpleness
end OAI
end

-- === MOD 597: OAI.NumberTheory.PiExponent.LocalAlgebra.AssociatedPrimeAvoidance ===
section
namespace OAI
namespace PiExponent.GeometrySupport.AssociatedPrimeAvoidance
noncomputable section
open scoped BigOperators
theorem exists_regular_combination
    {K ι J : Type*} [Field K] [Infinite K] [Finite ι] [Fintype J]
    (R : ι → Type*) [∀ i, CommRing (R i)] [∀ i, Algebra K (R i)]
    [∀ i, IsNoetherianRing (R i)] (a : ∀ i, J → R i)
    (hspan : ∀ i, Ideal.span (Set.range (a i)) = ⊤) :
    ∃ c : J → K, ∀ i, (∑ j, c j • a i j) ∈ nonZeroDivisors (R i) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let (i : ι) : Fintype (associatedPrimes (R i) (R i)) :=
    (associatedPrimes.finite (R i) (R i)).fintype
  let B := (i : ι) × associatedPrimes (R i) (R i)
  let L (i : ι) : (J → K) →ₗ[K] R i := Fintype.linearCombination K (a i)
  let bad (b : B) : Submodule K (J → K) :=
    (b.2.val.restrictScalars K).comap (L b.1)
  have hbad : ∀ b : B, bad b ≠ ⊤ := by
    intro b hb
    apply b.2.property.isPrime.ne_top
    apply top_unique
    rw [← hspan b.1]
    apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    have hm : Pi.single j (1 : K) ∈ bad b := by
      rw [hb]
      trivial
    change Fintype.linearCombination K (a b.1) (Pi.single j 1) ∈ b.2.val at hm
    rw [Fintype.linearCombination_apply_single, one_smul] at hm
    exact hm
  obtain ⟨c, hc⟩ := Submodule.exists_forall_notMem_of_forall_ne_top bad hbad
  refine ⟨c, fun i => ?_⟩
  by_contra hn
  have hz : (∑ j, c j • a i j) ∈ (nonZeroDivisors (R i) : Set (R i))ᶜ := hn
  rw [← biUnion_associatedPrimes_eq_compl_nonZeroDivisors (R i)] at hz
  obtain ⟨P, hP, hmem⟩ := Set.mem_iUnion₂.mp hz
  apply hc ⟨i, ⟨P, hP⟩⟩
  change (∑ j, c j • a i j) ∈ P
  exact hmem
end
end PiExponent.GeometrySupport.AssociatedPrimeAvoidance
end OAI
end

-- === MOD 598: OAI.NumberTheory.PiExponent.Approximation.RegularSectionChoice ===
section
namespace OAI
namespace PiExponent.NumericalAmpleness
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
variable {X : Scheme.{0}}
theorem finite_affine_frame_cover [CompactSpace X] (L : LineBundle X) :
    ∃ l : ℕ, ∃ U : Fin l → X.affineOpens,
      (⨆ i, (U i).1) = ⊤ ∧
      Nonempty (∀ i, L.sheaf.restrict (U i).1.ι ≅ O (U i).1.toScheme) := by
  classical
  have h (x : X) : ∃ U : X.affineOpens, x ∈ U.1 ∧
      Nonempty (L.sheaf.restrict U.1.ι ≅ O U.1.toScheme) := by
    obtain ⟨U, hx, he, _⟩ := common_affine_frames L L x
    exact ⟨U, hx, he⟩
  choose U hx e using h
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover
    (fun x => ((U x).1 : Set X)) (fun x => (U x).1.isOpen)
    (by intro x _; exact Set.mem_iUnion.mpr ⟨x,hx x⟩)
  let E := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I, fun j => U (E j).val, ?_, ?_⟩
  · apply top_unique
    intro x _
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hI (show x ∈ Set.univ from trivial))
    obtain ⟨hi,hx⟩ := Set.mem_iUnion.mp hi
    apply Opens.mem_iSup.mpr
    refine ⟨E.symm ⟨i,hi⟩,?_⟩
    change x ∈ (U (E (E.symm ⟨i,hi⟩)).val).1
    rw [Equiv.apply_symm_apply]
    exact hx
  · exact ⟨fun j => (e (E j).val).some⟩
theorem coefficients_span_top_of_section_cover (L : LineBundle X) {k : ℕ}
    (s : Fin k → GlobalSections X L.sheaf)
    (hs : (⨆ j, sectionOpen X (s j)) = ⊤)
    (U : X.affineOpens) (e : L.sheaf.restrict U.1.ι ≅ O U.1.toScheme) :
    Ideal.span (Set.range (fun j => coefficient e (restrictSection U.1.ι (s j)))) = ⊤ := by
  have : IsAffine U.1.toScheme := U.2
  have hc : (⨆ j, U.1.toScheme.basicOpen (coefficient e (restrictSection U.1.ι (s j)))) = ⊤ := by
    exact (iSup_congr fun j => (preimage_isoOpen (s j) U.1.ι e).symm).trans
      (U.1.ι.iSup_preimage_eq_top hs)
  apply (isAffineOpen_top U.1.toScheme).iSup_basicOpen_eq_self_iff.mp
  apply top_unique
  intro x _
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (show x ∈ ⨆ j,
    U.1.toScheme.basicOpen (coefficient e (restrictSection U.1.ι (s j))) by rw [hc]; trivial)
  exact Opens.mem_iSup.mpr ⟨⟨_, Set.mem_range_self j⟩, hj⟩
public def localCoefficientAddHom (L : LineBundle X) (U : X.Opens)
    (e : L.sheaf.restrict U.ι ≅ O U.toScheme) :
    GlobalSections X L.sheaf →+ Γ(U.toScheme, ⊤) where
  toFun s := coefficient e (restrictSection U.ι s)
  map_zero' := by
    exact (congrArg (coefficient e) (restrictSection_zero U.ι)).trans (coefficient_zero e)
  map_add' s t := by
    simp only [coefficient, restrictSection]
    erw [(Scheme.Modules.restrictFunctor U.ι).map_add (f := s) (g := t),
      Preadditive.comp_add, Preadditive.add_comp]
    rfl
private theorem iso_inv_map_comp {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {A B : C} {T : D} (e : F.obj A ≅ T) (f : A ⟶ A) (s : A ⟶ B) :
    e.inv ≫ F.map (f ≫ s) = ((e.inv ≫ F.map f) ≫ e.hom) ≫ e.inv ≫ F.map s := by
  simp only [Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]
theorem localCoefficient_scalar (L : LineBundle X) (U : X.Opens)
    (e : L.sheaf.restrict U.ι ≅ O U.toScheme)
    (r : Γ(X, ⊤)) (s : GlobalSections X L.sheaf) :
    coefficient e (restrictSection U.ι (scalarEnd r ≫ s)) =
      U.ι.appTop r * coefficient e (restrictSection U.ι s) := by
  have hscalar : restrictSection U.ι (scalarEnd r) ≫
      (Scheme.Modules.restrictUnitIso U.ι).hom = scalarEnd (U.ι.appTop r) := by
    apply endValue_injective
    erw [endValue_restrict U.ι (scalarEnd r), endValue_scalarEnd, endValue_scalarEnd]
  have hrestrict : restrictSection U.ι (scalarEnd r ≫ s) =
      scalarEnd (U.ι.appTop r) ≫ restrictSection U.ι s := by
    rw [← hscalar]
    exact iso_inv_map_comp (Scheme.Modules.restrictFunctor U.ι)
      (Scheme.Modules.restrictUnitIso U.ι) (scalarEnd r) s
  rw [hrestrict]
  change endValue (scalarEnd (U.ι.appTop r) ≫ restrictSection U.ι s ≫ e.hom) = _
  rw [endValue_comp, endValue_scalarEnd]
  rfl
public def sectionLinearCombination (L : LineBundle X) {k : ℕ}
    (a : ℂ →+* Γ(X, ⊤)) (s : Fin k → GlobalSections X L.sheaf) (c : Fin k → ℂ) :
    GlobalSections X L.sheaf := ∑ j, scalarEnd (a (c j)) ≫ s j
theorem localCoefficient_linearCombination (L : LineBundle X) {k : ℕ}
    (a : ℂ →+* Γ(X, ⊤)) (s : Fin k → GlobalSections X L.sheaf) (c : Fin k → ℂ)
    (U : X.Opens) (e : L.sheaf.restrict U.ι ≅ O U.toScheme) :
    coefficient e (restrictSection U.ι (sectionLinearCombination L a s c)) =
      ∑ j, U.ι.appTop (a (c j)) * coefficient e (restrictSection U.ι (s j)) := by
  change localCoefficientAddHom L U e (∑ j, scalarEnd (a (c j)) ≫ s j) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact localCoefficient_scalar L U e _ _
theorem exists_mono_linearCombination_of_finite_cover [IsNoetherian X]
    (L : LineBundle X) {k : ℕ} (a : ℂ →+* Γ(X, ⊤))
    (s : Fin k → GlobalSections X L.sheaf)
    (hs : (⨆ j, sectionOpen X (s j)) = ⊤) :
    ∃ c : Fin k → ℂ, Mono (sectionLinearCombination L a s c) := by
  classical
  obtain ⟨l, U, hU, ⟨e⟩⟩ := finite_affine_frame_cover L
  let R (i : Fin l) : Type := Γ((U i).1.toScheme, ⊤)
  have hAff (i : Fin l) : IsAffine (U i).1.toScheme := (U i).2
  let alg (i : Fin l) : Algebra ℂ (R i) := ((U i).1.ι.appTop.hom.comp a).toAlgebra
  let (i : Fin l) : Algebra ℂ (R i) := alg i
  have hNoeth (i : Fin l) : IsNoetherianRing (R i) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top (U i).1.toScheme⟩
  let b (i : Fin l) (j : Fin k) : R i := coefficient (e i) (restrictSection (U i).1.ι (s j))
  have hb (i : Fin l) : Ideal.span (Set.range (b i)) = ⊤ :=
    coefficients_span_top_of_section_cover L s hs (U i) (e i)
  obtain ⟨c, hc⟩ := GeometrySupport.AssociatedPrimeAvoidance.exists_regular_combination (K := ℂ) (ι := Fin l) (J := Fin k) R b hb
  refine ⟨c, section_mono_of_regular_affine_frames L _ ?_⟩
  intro x
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (show x ∈ ⨆ i, (U i).1 by rw [hU]; trivial)
  refine ⟨U i, hi, e i, ?_⟩
  rw [localCoefficient_linearCombination]
  simpa only [R, b, Algebra.smul_def, RingHom.algebraMap_toAlgebra, RingHom.comp_apply] using hc i
theorem exists_mono_section_of_finite_cover [IsNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (L : LineBundle X) {k : ℕ}
    (s : Fin k → GlobalSections X L.sheaf)
    (hs : (⨆ j, sectionOpen X (s j)) = ⊤) :
    ∃ t : GlobalSections X L.sheaf, Mono t := by
  obtain ⟨c, hc⟩ := exists_mono_linearCombination_of_finite_cover L (baseScalars p) s hs
  exact ⟨sectionLinearCombination L (baseScalars p) s c, hc⟩
end
end PiExponent.NumericalAmpleness
end OAI
end

-- === MOD 599: OAI.NumberTheory.PiExponent.Cohomology.CartierMixedEuler ===
section
namespace OAI
namespace PiExponent.NumericalAmpleness
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
open PiExponent.SectionZeroIdeal PiExponent.CartierPowerFrames
variable {X : Scheme.{0}}
private lemma framed_map {C : Type*} [Category C] {A B P Q T O : C}
    (r : A ≅ P) (r' : B ≅ Q) (e : P ≅ T) (e' : Q ≅ T) (u : T ≅ O)
    (m : A ⟶ B) (p : P ⟶ Q) (b : T ⟶ T) (a : O ⟶ O)
    (hn : m ≫ r'.hom = r.hom ≫ p) (ht : p ≫ e'.hom = e.hom ≫ b)
    (hs : b ≫ u.hom = u.hom ≫ a) :
    (r ≪≫ e ≪≫ u).inv ≫ m ≫ (r' ≪≫ e' ≪≫ u).hom = a := by
  simp only [Iso.trans_hom, Iso.trans_inv, Category.assoc]
  rw [← Category.assoc m r'.hom, hn]
  simp only [Category.assoc]
  rw [← Category.assoc p e'.hom, ht]
  simp only [Category.assoc]
  rw [hs]
  simp
lemma tensorMap_framed (A B M : X.Modules) (φ : A ⟶ B) (U : X.Opens)
    (e : A.restrict U.ι ≅ O U.toScheme)
    (e' : B.restrict U.ι ≅ O U.toScheme)
    (f : M.restrict U.ι ≅ O U.toScheme) :
    (tensorFrame A M U e f).inv ≫
      (Scheme.Modules.restrictFunctor U.ι).map (moduleTensorMap φ (𝟙 M)) ≫
        (tensorFrame B M U e' f).hom =
      e.inv ≫ (Scheme.Modules.restrictFunctor U.ι).map φ ≫ e'.hom := by
  let F := Scheme.Modules.restrictFunctor U.ι
  let R := moduleTensorRestrict U A M
  let R' := moduleTensorRestrict U B M
  let E := moduleTensorIso e f
  let E' := moduleTensorIso e' f
  let T := moduleTensorUnit (O U.toScheme)
  let c := e.inv ≫ F.map φ ≫ e'.hom
  let p := moduleTensorMap (F.map φ) (𝟙 (M.restrict U.ι))
  have he : F.map φ ≫ e'.hom = e.hom ≫ c := by
    simp [c]
  have hn : F.map (moduleTensorMap φ (𝟙 M)) ≫ R'.hom = R.hom ≫ p :=
    (moduleTensorRestrict_natural U φ (𝟙 M)).trans
      (congrArg (fun q => R.hom ≫ moduleTensorMap (F.map φ) q) (F.map_id M))
  have h₁ := (moduleTensorMap_comp (F.map φ) e'.hom (𝟙 (M.restrict U.ι)) f.hom).symm.trans
    (congrArg (moduleTensorMap (F.map φ ≫ e'.hom)) (Category.id_comp f.hom))
  have h₂ := (moduleTensorMap_comp e.hom c f.hom (𝟙 (O U.toScheme))).symm.trans
    (congrArg (moduleTensorMap (e.hom ≫ c)) (Category.comp_id f.hom))
  have ht : p ≫ E'.hom = E.hom ≫ moduleTensorMap c (𝟙 (O U.toScheme)) :=
    h₁.trans ((congrArg (fun q : F.obj A ⟶ O U.toScheme => moduleTensorMap q f.hom)
      he).trans h₂.symm)
  have hs : moduleTensorMap c (𝟙 (O U.toScheme)) ≫ T.hom = T.hom ≫ c :=
    (moduleTensorUnit_scalar (X := U.toScheme) c (𝟙 (O U.toScheme))).trans
      (congrArg (fun q => T.hom ≫ q) (Category.comp_id c))
  simpa only [PiExponentSeshadri.Geometry.tensorFrame] using!
    framed_map R R' E E' T (F.map (moduleTensorMap φ (𝟙 M))) p _ c hn ht hs
public def mixedCartierPowerMultiply (L M : LineBundle X)
    (s : GlobalSections X L.sheaf) (n : ℕ) :
    ((L.pow n).tensor M).sheaf ⟶ ((L.pow (n+1)).tensor M).sheaf :=
  moduleTensorMap (cartierPowerMultiply L s n) (𝟙 M.sheaf)
theorem mixedCartierPowerMultiply_mono (L M : LineBundle X)
    (s : GlobalSections X L.sheaf) [Mono s] (n : ℕ) :
    Mono (mixedCartierPowerMultiply L M s n) := by
  let := cartierPowerMultiply_mono_of_mono L s n
  exact moduleTensorMap_mono (cartierPowerMultiply L s n) M
theorem mixedCartierPower_zeroIdeal_frames (L M : LineBundle X)
    (s : GlobalSections X L.sheaf) (n : ℕ) :
    ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧
      ∃ e : ((L.pow n).tensor M).sheaf.restrict U.1.ι ≅ O U.1.toScheme,
      ∃ e' : ((L.pow (n+1)).tensor M).sheaf.restrict U.1.ι ≅ O U.1.toScheme,
        (zeroIdeal L s).ideal U = Ideal.span {U.1.topIso.hom
          (endValue (e.inv ≫ (Scheme.Modules.restrictFunctor U.1.ι).map
            (mixedCartierPowerMultiply L M s n) ≫ e'.hom))} := by
  intro x
  obtain ⟨U, hx, ⟨e⟩, ⟨f⟩⟩ := common_affine_frames L M x
  refine ⟨U, hx,
    tensorFrame (L.pow n).sheaf M.sheaf U.1 (modulePowFrame U.1 e n) f,
    tensorFrame (L.pow (n+1)).sheaf M.sheaf U.1 (modulePowFrame U.1 e (n+1)) f, ?_⟩
  simp only [mixedCartierPowerMultiply]
  have hframe := tensorMap_framed (L.pow n).sheaf (L.pow (n+1)).sheaf M.sheaf
    (cartierPowerMultiply L s n) U.1 (modulePowFrame U.1 e n)
    (modulePowFrame U.1 e (n+1)) f
  exact ((zeroIdeal_on_frame L s U e).trans (cartierPowerMultiply_ideal L s n U e).symm).trans
    (congrArg (fun g : O U.1.toScheme ⟶ O U.1.toScheme =>
      Ideal.span {U.1.topIso.hom (endValue g)}) hframe.symm)
theorem regular_mixedCartierPower_restriction_shortExact
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (L M : LineBundle X)
    (s : GlobalSections X L.sheaf) [Mono s] (n : ℕ) :
    ∃ hz : mixedCartierPowerMultiply L M s n ≫
        PiExponentSeshadri.LineClosedUnit.map (zeroIdeal L s).subschemeι ((L.pow (n+1)).tensor M) = 0,
      (ShortComplex.mk (mixedCartierPowerMultiply L M s n)
        (PiExponentSeshadri.LineClosedUnit.map (zeroIdeal L s).subschemeι
          ((L.pow (n+1)).tensor M)) hz).ShortExact := by
  let := mixedCartierPowerMultiply_mono L M s n
  exact PiExponentSeshadri.CartierSequence.exact p ((L.pow n).tensor M) ((L.pow (n+1)).tensor M)
    (mixedCartierPowerMultiply L M s n) (zeroIdeal L s)
    (mixedCartierPower_zeroIdeal_frames L M s n)
theorem regular_mixedCartierPower_euler_difference_same_truncation
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (L M : LineBundle X)
    (s : GlobalSections X L.sheaf) [Mono s] (n d : ℕ)
    (hfiniteSource : ∀ q ≤ d,
      letI := Module.compHom (cohomology ((L.pow n).tensor M).sheaf q) (baseScalars p)
      FiniteDimensional ℂ (cohomology ((L.pow n).tensor M).sheaf q))
    (hfiniteTarget : ∀ q ≤ d,
      letI := Module.compHom (cohomology ((L.pow (n+1)).tensor M).sheaf q) (baseScalars p)
      FiniteDimensional ℂ (cohomology ((L.pow (n+1)).tensor M).sheaf q))
    (hfiniteRestricted : ∀ q ≤ d,
      letI := Module.compHom
        (cohomology ((Scheme.Modules.pullback (zeroIdeal L s).subschemeι).obj
          ((L.pow (n+1)).tensor M).sheaf) q)
        (baseScalars ((zeroIdeal L s).subschemeι ≫ p))
      FiniteDimensional ℂ
        (cohomology ((Scheme.Modules.pullback (zeroIdeal L s).subschemeι).obj
          ((L.pow (n+1)).tensor M).sheaf) q))
    (hzeroSource : ∀ z : cohomology ((L.pow n).tensor M).sheaf (d+1), z = 0) :
    eulerCharacteristic p d ((L.pow (n+1)).tensor M).sheaf -
        eulerCharacteristic p d ((L.pow n).tensor M).sheaf =
      eulerCharacteristic ((zeroIdeal L s).subschemeι ≫ p) d
        ((Scheme.Modules.pullback (zeroIdeal L s).subschemeι).obj
          ((L.pow (n+1)).tensor M).sheaf) := by
  obtain ⟨hz, hS⟩ := regular_mixedCartierPower_restriction_shortExact p L M s n
  let I := zeroIdeal L s
  let N := ((L.pow (n+1)).tensor M).sheaf
  let R := (Scheme.Modules.pullback I.subschemeι).obj N
  let : Subsingleton (cohomology ((L.pow n).tensor M).sheaf (d+1)) :=
    ⟨fun a b => (hzeroSource a).trans (hzeroSource b).symm⟩
  have hfinitePushforward (q : ℕ) (hq : q ≤ d) :
      letI := Module.compHom
        (cohomology ((Scheme.Modules.pushforward I.subschemeι).obj R) q) (baseScalars p)
      FiniteDimensional ℂ
        (cohomology ((Scheme.Modules.pushforward I.subschemeι).obj R) q) := by
    let := Module.compHom (cohomology R q) (baseScalars (I.subschemeι ≫ p))
    let := Module.compHom
      (cohomology ((Scheme.Modules.pushforward I.subschemeι).obj R) q) (baseScalars p)
    let := hfiniteRestricted q hq
    let e := PiExponent.ClosedImmersionSerreTransfer.cohomologyLinearEquiv I.subschemeι p R q
    exact FiniteDimensional.of_surjective e.toLinearMap e.surjective
  have hEuler := eulerCharacteristic_add p hS d hfiniteSource hfiniteTarget hfinitePushforward
  change eulerCharacteristic p d N =
    eulerCharacteristic p d ((L.pow n).tensor M).sheaf +
      eulerCharacteristic p d ((Scheme.Modules.pushforward I.subschemeι).obj R) at hEuler
  rw [PiExponent.ClosedImmersionSerreTransfer.euler_pushforward] at hEuler
  exact sub_eq_iff_eq_add.mpr (by simpa only [add_comm] using hEuler)
theorem regular_mixedCartierPower_euler_difference
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (L M : LineBundle X)
    (s : GlobalSections X L.sheaf) [Mono s] (n d : ℕ)
    (hfiniteSource : ∀ q ≤ d,
      letI := Module.compHom (cohomology ((L.pow n).tensor M).sheaf q) (baseScalars p)
      FiniteDimensional ℂ (cohomology ((L.pow n).tensor M).sheaf q))
    (hfiniteTarget : ∀ q ≤ d,
      letI := Module.compHom (cohomology ((L.pow (n+1)).tensor M).sheaf q) (baseScalars p)
      FiniteDimensional ℂ (cohomology ((L.pow (n+1)).tensor M).sheaf q))
    (hfiniteRestricted : ∀ q ≤ d,
      letI := Module.compHom
        (cohomology ((Scheme.Modules.pullback (zeroIdeal L s).subschemeι).obj
          ((L.pow (n+1)).tensor M).sheaf) q)
        (baseScalars ((zeroIdeal L s).subschemeι ≫ p))
      FiniteDimensional ℂ
        (cohomology ((Scheme.Modules.pullback (zeroIdeal L s).subschemeι).obj
          ((L.pow (n+1)).tensor M).sheaf) q))
    (hzeroSource : ∀ z : cohomology ((L.pow n).tensor M).sheaf (d+1), z = 0)
    (hzeroRestricted : ∀ z :
      cohomology ((Scheme.Modules.pullback (zeroIdeal L s).subschemeι).obj
        ((L.pow (n+1)).tensor M).sheaf) d, z = 0) :
    eulerCharacteristic p d ((L.pow (n+1)).tensor M).sheaf -
        eulerCharacteristic p d ((L.pow n).tensor M).sheaf =
      eulerCharacteristic ((zeroIdeal L s).subschemeι ≫ p) (d-1)
        ((Scheme.Modules.pullback (zeroIdeal L s).subschemeι).obj
          ((L.pow (n+1)).tensor M).sheaf) := by
  let := mixedCartierPowerMultiply_mono L M s n
  exact cartier_euler_difference p ((L.pow n).tensor M) ((L.pow (n+1)).tensor M)
    (mixedCartierPowerMultiply L M s n) (zeroIdeal L s)
    (mixedCartierPower_zeroIdeal_frames L M s n) d hfiniteSource hfiniteTarget
    hfiniteRestricted hzeroSource hzeroRestricted
end
end PiExponent.NumericalAmpleness
end OAI
end

-- === MOD 600: OAI.NumberTheory.PiExponent.Cohomology.EulerSupportDimension ===
section
namespace OAI
namespace PiExponent.NumericalAmpleness
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
open PiExponent.SectionZeroIdeal
open scoped nonZeroDivisors
theorem dimension_le_of_local_bound {T : Type*} [TopologicalSpace T] (d : ℕ)
    (h : ∀ x : T, ∃ U : Opens T, x ∈ U ∧ topologicalKrullDim U ≤ d) :
    topologicalKrullDim T ≤ d := by
  rw [← ENat.WithBot.lt_add_one_iff]
  suffices topologicalKrullDim T < ((d+1 : ℕ) : WithBot ℕ∞) by
    simpa only [Nat.cast_add, Nat.cast_one] using this
  apply Order.krullDim_lt_coe_iff.mpr
  intro c
  obtain ⟨x, hx⟩ := c.head.isIrreducible.nonempty
  obtain ⟨U, hxU, hU⟩ := h x
  let e := IrreducibleCloseds.orderIsoOfIsOpenEmbedding
    (Subtype.val : U → T) U.isOpen.isOpenEmbedding_subtypeVal
  have hm (i : Fin (c.length + 1)) :
      ((Subtype.val : U → T) ⁻¹' (c i : Set T)).Nonempty := by
    refine ⟨⟨x, hxU⟩, ?_⟩
    exact c.strictMono.monotone (Fin.zero_le i) hx
  let c' : LTSeries {Z : IrreducibleCloseds T |
      ((Subtype.val : U → T) ⁻¹' (Z : Set T)).Nonempty} :=
    ⟨c.length, fun i => ⟨c i, hm i⟩, fun i => c.step i⟩
  have hc := (Order.LTSeries.length_le_krullDim (c'.map e.symm e.symm.strictMono)).trans hU
  have hc' : c.length ≤ d := by exact_mod_cast hc
  omega
variable {X : Scheme.{0}}
private theorem mono_comp_iso_m600 {C : Type*} [Category C] {A B D : C}
    (g : A ⟶ B) (e : B ≅ D) (hg : Mono g) : Mono (g ≫ e.hom) := by
  let : Mono g := hg
  infer_instance
private theorem mono_iso_inv_comp_m600 {C : Type*} [Category C] {A B D : C}
    (e : A ≅ B) (g : A ⟶ D) (hg : Mono g) : Mono (e.inv ≫ g) := by
  let : Mono g := hg
  infer_instance
theorem section_coefficient_regular (L : LineBundle X)
    (s : GlobalSections X L.sheaf) [Mono s] (U : X.Opens)
    (e : L.sheaf.restrict U.ι ≅ structureSheaf U.toScheme) :
    IsRegular (coefficient e (restrictSection U.ι s)) := by
  let g : PiExponentSeshadri.UnitEndomorphism.unit U.toScheme ⟶
      PiExponentSeshadri.UnitEndomorphism.unit U.toScheme := restrictSection U.ι s ≫ e.hom
  have hmap : Mono ((Scheme.Modules.restrictFunctor U.ι).map s) :=
    @Functor.map_mono _ _ _ _ (Scheme.Modules.restrictFunctor U.ι)
      inferInstance _ _ s ‹Mono s›
  have hrestrict : Mono (restrictSection U.ι s) :=
    mono_iso_inv_comp_m600 (C := U.toScheme.Modules) (Scheme.Modules.restrictUnitIso U.ι)
      ((Scheme.Modules.restrictFunctor U.ι).map s) hmap
  have : Mono g := mono_comp_iso_m600 (C := U.toScheme.Modules) (restrictSection U.ι s) e hrestrict
  exact PiExponentSeshadri.UnitEndomorphism.equation_regular g ⊤
theorem section_affine_coefficient_nonZeroDivisor (L : LineBundle X)
    (s : GlobalSections X L.sheaf) [Mono s] (U : X.affineOpens)
    (e : L.sheaf.restrict U.1.ι ≅ structureSheaf U.1.toScheme) :
    U.1.topIso.hom (coefficient e (restrictSection U.1.ι s)) ∈ (Γ(X, U))⁰ := by
  let f := U.1.topIso.commRingCatIsoToRingEquiv
  rw [← MulEquivClass.map_nonZeroDivisors f]
  exact Submonoid.mem_map.mpr ⟨_,
    isRegular_iff_mem_nonZeroDivisors.mp (section_coefficient_regular L s U.1 e), rfl⟩
theorem regular_sectionZero_dimension_le (L : LineBundle X)
    (s : GlobalSections X L.sheaf) [Mono s] (d : ℕ)
    (hdim : topologicalKrullDim X ≤ d + 1) :
    topologicalKrullDim (zeroIdeal L s).subscheme ≤ d := by
  let I := zeroIdeal L s
  apply dimension_le_of_local_bound d
  intro y
  obtain ⟨V, hxV, ⟨eV⟩⟩ := L.locallyRankOne (I.subschemeι y)
  obtain ⟨W, hW, hxW, hWV⟩ := exists_isAffineOpen_mem_and_subset hxV
  let U : X.affineOpens := ⟨W, hW⟩
  let e := restrictOpenFrame hWV eV
  let : IsOpenImmersion (I.subschemeCover.f U) := I.subschemeCover.map_prop U
  let f := I.subschemeCover.f U
  refine ⟨f.opensRange, ?_, ?_⟩
  · change y ∈ (I.subschemeCover.f U).opensRange
    rw [Scheme.IdealSheafData.opensRange_subschemeCover_map]
    exact hxW
  · have hr := section_affine_coefficient_nonZeroDivisor L s U e
    have hdrop := ringKrullDim_quotient_succ_le_of_nonZeroDivisor hr
    rw [← zeroIdeal_on_frame L s U e] at hdrop
    have hring : ringKrullDim Γ(X,U) ≤ d + 1 := by
      rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
      change topologicalKrullDim (Spec Γ(X,U)) ≤ d+1
      rw [← IsHomeomorph.topologicalKrullDim_eq _ U.2.isoSpec.hom.homeomorph.isHomeomorph]
      exact (topologicalKrullDim_subspace_le X U).trans hdim
    have hquot : ringKrullDim (Γ(X,U) ⧸ I.ideal U) ≤ d := by
      have hbound := hdrop.trans hring
      exact ENat.WithBot.add_le_add_one_right_iff.mp hbound
    have hsource : topologicalKrullDim (Spec (I.subschemeCover.X U)) ≤ d := by
      exact (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).le.trans hquot
    change topologicalKrullDim f.opensRange.toScheme ≤ d
    exact (IsHomeomorph.topologicalKrullDim_eq _
      f.isoOpensRange.hom.homeomorph.isHomeomorph).symm.le.trans hsource
end
end PiExponent.NumericalAmpleness
end OAI
end

-- === MOD 601: OAI.NumberTheory.PiExponent.Cohomology.EulerZeroDimensional ===
section
namespace OAI
namespace PiExponent.NumericalAmpleness
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry
variable {X : Scheme.{0}}
theorem discreteTopology_of_dim_le_zero [IsLocallyNoetherian X]
    (hdim : topologicalKrullDim X ≤ 0) : DiscreteTopology X := by
  let : IsLocallyArtinian X := IsLocallyArtinian.of_topologicalKrullDim_le_zero hdim
  infer_instance
theorem finite_of_dim_le_zero [IsNoetherian X]
    (hdim : topologicalKrullDim X ≤ 0) : Finite X := by
  let : DiscreteTopology X := discreteTopology_of_dim_le_zero hdim
  exact finite_of_compact_of_discrete
theorem lineBundle_trivial_of_dim_le_zero [IsLocallyNoetherian X]
    (hdim : topologicalKrullDim X ≤ 0) (L : LineBundle X) :
    Nonempty (L.sheaf ≅ structureSheaf X) := by
  let : DiscreteTopology X := discreteTopology_of_dim_le_zero hdim
  exact PiExponentSeshadri.FiniteSupport.lineBundle_trivial L
theorem eulerCharacteristic_tensor_pow_eq_of_dim_le_zero [IsNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (L : LineBundle X) (M : X.Modules) (d : ℕ)
    (hdim : topologicalKrullDim X ≤ 0) (n : ℕ) :
    eulerCharacteristic p d (moduleTensor X M (L.pow n).sheaf) =
      eulerCharacteristic p d M := by
  obtain ⟨e⟩ := lineBundle_trivial_of_dim_le_zero hdim (L.pow n)
  exact eulerCharacteristic_iso p
    (moduleTensorIso (Iso.refl M) e ≪≫ moduleTensorRightUnit M) d
theorem eulerCharacteristic_pow_eq_of_dim_le_zero [IsNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (L : LineBundle X) (d : ℕ)
    (hdim : topologicalKrullDim X ≤ 0) (n : ℕ) :
    eulerCharacteristic p d (L.pow n).sheaf =
      eulerCharacteristic p d (structureSheaf X) := by
  obtain ⟨e⟩ := lineBundle_trivial_of_dim_le_zero hdim (L.pow n)
  exact eulerCharacteristic_iso p e d
theorem fwdDiff_eulerCharacteristic_tensor_pow_eq_zero [IsNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (L : LineBundle X) (M : X.Modules) (d : ℕ)
    (hdim : topologicalKrullDim X ≤ 0) :
    fwdDiff (1 : ℕ) (fun n =>
      eulerCharacteristic p d (moduleTensor X M (L.pow n).sheaf)) = 0 := by
  funext n
  simp only [fwdDiff, eulerCharacteristic_tensor_pow_eq_of_dim_le_zero p L M d hdim,
    sub_self, Pi.zero_apply]
theorem fwdDiff_eulerCharacteristic_pow_eq_zero [IsNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (L : LineBundle X) (d : ℕ)
    (hdim : topologicalKrullDim X ≤ 0) :
    fwdDiff (1 : ℕ) (fun n => eulerCharacteristic p d (L.pow n).sheaf) = 0 := by
  funext n
  simp only [fwdDiff, eulerCharacteristic_pow_eq_of_dim_le_zero p L d hdim,
    sub_self, Pi.zero_apply]
end
end PiExponent.NumericalAmpleness
end OAI
end

-- === MOD 602: OAI.NumberTheory.PiExponent.Cohomology.LineCohomologyDimension ===
section
namespace OAI
namespace PiExponent.NumericalAmpleness
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open PiExponentSeshadri.Geometry
open PiExponent.SectionZeroIdeal
theorem lineBundle_cohomology_zero_of_dimension_le (d : ℕ) :
    ∀ {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
      (H : LineBundle X), H.IsAmple → ∀ (M : LineBundle X),
      topologicalKrullDim X ≤ d → ∀ q : ℕ, d < q →
      ∀ z : cohomology M.sheaf q, z = 0 := by
  induction d with
  | zero =>
    intro X p hp H hH M hdim q hq
    let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
    let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
    let : IsNoetherian X := {}
    let : Finite X := finite_of_dim_le_zero hdim
    let : IsAffine X := proper_finite_scheme_isAffine p
    let := PiExponent.GeometrySupport.LineBundleCoherent.lineBundle_isFinitePresentation M
    let : M.sheaf.IsQuasicoherent :=
      (SheafOfModules.IsFinitePresentation.exists_quasicoherentData M.sheaf).choose.isQuasicoherent
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hq)
    exact PiExponentSeshadri.AffineSchemeCohomology.affine_ext_zero X M.sheaf k
  | succ d ih =>
    intro X p hp H hH M hdim q hq
    let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
    let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
    let : IsNoetherian X := {}
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    have hk : d < k := by omega
    obtain ⟨N,hN⟩ := GeneratorsSectionCover.ample_eventual_fin_section_cover H hH
    let a := N+1
    obtain ⟨l,t,ht⟩ := hN a (by omega)
    let A := H.pow a
    have hA : A.IsAmple := hH.pow a (by omega)
    obtain ⟨s,hs⟩ := exists_mono_section_of_finite_cover p A t ht
    let : Mono s := hs
    let i := (zeroIdeal A s).subschemeι
    have hdimD : topologicalKrullDim (zeroIdeal A s).subscheme ≤ d :=
      regular_sectionZero_dimension_le A s d (by simpa only [Nat.cast_add,Nat.cast_one] using hdim)
    let F : ℕ → X.Modules := fun n => ((A.pow n).tensor M).sheaf
    let Q : ℕ → X.Modules := fun n => (Scheme.Modules.pushforward i).obj
      ((Scheme.Modules.pullback i).obj ((A.pow (n+1)).tensor M).sheaf)
    have hQ (n j : ℕ) (hj : d < j) : ∀ z : cohomology (Q n) j, z = 0 := by
      have hD := ih (i ≫ p) (H.pullback i) (hH.pullback_closedImmersion H i)
        ((((A.pow (n+1)).tensor M).pullback i)) hdimD j hj
      let e := ClosedImmersionSerreTransfer.cohomologyLinearEquiv i p
        ((Scheme.Modules.pullback i).obj ((A.pow (n+1)).tensor M).sheaf) j
      intro z
      obtain ⟨w,rfl⟩ := e.surjective z
      exact (congrArg e (hD w)).trans e.map_zero
    have hstep (n : ℕ) : Function.Bijective
        (cohomologyMap p (mixedCartierPowerMultiply A M s n) (k+1)) := by
      obtain ⟨hz,hS⟩ := regular_mixedCartierPower_restriction_shortExact p A M s n
      exact cohomologyMap_bijective_of_quotient_vanishing p _ hS k
        (hQ n k hk) (hQ n (k+1) (by omega))
    let := PiExponent.GeometrySupport.LineBundleCoherent.lineBundle_isFinitePresentation M
    obtain ⟨K,hK⟩ := GeometrySupport.NoetherianAmpleSerreVanishing.ample_serre_tensor_vanishing
      p A hA M.sheaf
    have hzeroK : ∀ z : cohomology (F K) (k+1), z = 0 :=
      GeometrySupport.SerrePowerDescent.ext_zero_of_iso
        (moduleTensorComm M.sheaf (A.pow K).sheaf) (k+1) (hK K le_rfl (k+1) (by omega))
    have hback : ∀ n : ℕ, (∀ z : cohomology (F n) (k+1), z = 0) →
        ∀ z : cohomology (F 0) (k+1), z = 0 := by
      intro n
      induction n with
      | zero => exact fun h => h
      | succ n ihn =>
        intro hn
        apply ihn
        intro z
        apply (hstep n).injective
        rw [map_zero]
        exact hn _
    exact GeometrySupport.SerrePowerDescent.ext_zero_of_iso (moduleTensorUnit M.sheaf)
      (k+1) (hback K hzeroK)
end
end PiExponent.NumericalAmpleness
end OAI
end

-- === MOD 603: OAI.NumberTheory.PiExponent.Geometry.CartierDegreeLength ===
section
namespace OAI
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
namespace PiExponent.CartierDegreeLength
theorem cartier_euler_difference_eq_sum_local_lengths
    {X : Scheme.{0}} [IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (hd : topologicalKrullDim X ≤ 1)
    (M N : LineBundle X) (φ : M.sheaf ⟶ N.sheaf) [Mono φ]
    (I : X.IdealSheafData) (hI : I ≠ ⊥)
    (heq : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧
      ∃ e : M.sheaf.restrict U.1.ι ≅ O U.1.toScheme,
      ∃ d : N.sheaf.restrict U.1.ι ≅ O U.1.toScheme,
        I.ideal U = Ideal.span {U.1.topIso.hom
          (endValue (e.inv ≫ (Scheme.Modules.restrictFunctor U.1.ι).map φ ≫ d.hom))})
    (hfiniteM : ∀ n ≤ 1, letI := Module.compHom (cohomology M.sheaf n) (baseScalars p)
      FiniteDimensional ℂ (cohomology M.sheaf n))
    (hfiniteN : ∀ n ≤ 1, letI := Module.compHom (cohomology N.sheaf n) (baseScalars p)
      FiniteDimensional ℂ (cohomology N.sheaf n))
    [Subsingleton (cohomology M.sheaf 2)] :
    letI : Finite I.subscheme := finite_subscheme_of_curve p hd I hI
    letI : Fintype I.subscheme := Fintype.ofFinite _
    eulerCharacteristic p 1 N.sheaf - eulerCharacteristic p 1 M.sheaf =
      ∑ x : I.subscheme,
        ((Module.length (I.subscheme.presheaf.stalk x)
          (I.subscheme.presheaf.stalk x)).toNat : ℤ) := by
  let : Finite I.subscheme := finite_subscheme_of_curve p hd I hI
  let : Fintype I.subscheme := Fintype.ofFinite _
  obtain ⟨hz, hseq⟩ := PiExponentSeshadri.CartierSequence.exact p M N φ I heq
  have hfiniteZ (n : ℕ) (_hn : n ≤ 1) :=
    PiExponentSeshadri.FiniteSupport.finite_line_pushforward_finiteDimensional
      I.subschemeι p (N.pullback I.subschemeι) n
  have h := eulerCharacteristic_add p hseq 1 hfiniteM hfiniteN hfiniteZ
  have hdiff : eulerCharacteristic p 1 N.sheaf - eulerCharacteristic p 1 M.sheaf =
      eulerCharacteristic p 1
        ((Scheme.Modules.pushforward I.subschemeι).obj
          ((Scheme.Modules.pullback I.subschemeι).obj N.sheaf)) := by
    exact sub_eq_iff_eq_add.mpr (by simpa [add_comm] using h)
  exact hdiff.trans
    (PiExponentSeshadri.FiniteSupport.finite_line_euler_eq_sum_stalk_lengths
      I.subschemeι p (N.pullback I.subschemeι) 1)
end PiExponent.CartierDegreeLength
end
end OAI
end

-- === MOD 604: OAI.NumberTheory.PiExponent.Geometry.CurveEffectiveTwist ===
section
namespace OAI
namespace PiExponent.CurveDegree
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames PiExponentSeshadri.SectionOpens
variable {X : Scheme.{0}} [IsIntegral X]
private theorem id_eq_zero_of_iso {C : Type*} [Category C] [Preadditive C]
    {A B : C} (e : A ≅ B) (h : 𝟙 A = 0) : 𝟙 B = 0 := by
  have he := congrArg (fun f : A ⟶ A => e.inv ≫ f ≫ e.hom) h
  simpa only [Category.id_comp, comp_zero, zero_comp, Iso.inv_hom_id] using he
private theorem generators_isZero {T : TopCat.{0}} (R : Sheaf (Opens.grothendieckTopology T) RingCat.{0})
    (M : SheafOfModules.{0} R) (G : M.GeneratingSections)
    (h : ∀ s : SheafOfModules.unit.{0} R ⟶ M, s = 0) : IsZero M := by
  have hπ : G.π = 0 := by
    apply M.freeHomEquiv.injective
    funext i
    apply M.unitHomEquiv.symm.injective
    rw [SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply,
      SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply]
    simpa only [comp_zero] using h (SheafOfModules.ιFree i ≫ G.π)
  let : Epi G.π := G.epi
  exact IsZero.of_epi_eq_zero G.π hπ
theorem lineBundle_not_isZero (L : LineBundle X) : ¬ IsZero L.sheaf := by
  intro h
  obtain ⟨x⟩ : Nonempty X := inferInstance
  obtain ⟨U, hx, ⟨e⟩⟩ := L.locallyRankOne x
  let : Nonempty U := ⟨⟨x, hx⟩⟩
  let : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  have hL : (𝟙 L.sheaf) = 0 := h.eq_of_src _ _
  have hr := congrArg (Scheme.Modules.restrictFunctor U.ι).map hL
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero] at hr
  have hid : (𝟙 (O U.toScheme)) = 0 := by
    simpa only [O] using! id_eq_zero_of_iso e hr
  have hh := congrArg (endValue (X := U.toScheme)) hid
  simp only [endValue] at hh
  exact one_ne_zero (show (1 : Γ(U.toScheme, ⊤)) = 0 from hh)
omit [IsIntegral X] in
theorem section_ne_zero_of_mem_isoOpen (L : LineBundle X) (s : O X ⟶ L.sheaf)
    (x : X) (hx : x ∈ isoOpen s) : s ≠ 0 := by
  obtain ⟨U, hxU, ⟨e⟩⟩ := L.locallyRankOne x
  have hm : (⟨x, hxU⟩ : U.toScheme) ∈ U.ι ⁻¹ᵁ isoOpen s := hx
  rw [preimage_isoOpen s U.ι e] at hm
  intro hz
  subst s
  have hrestrict : restrictSection U.ι (0 : O X ⟶ L.sheaf) = 0 := by
    simpa only [restrictSection] using restrictSection_zero (M := L.sheaf) U.ι
  have hz := (congrArg (coefficient e) hrestrict).trans (coefficient_zero e)
  erw [hz, Scheme.basicOpen_zero] at hm
  exact hm
theorem nonzero_section_of_generators (L : LineBundle X) (G : L.sheaf.GeneratingSections) :
    ∃ s : GlobalSections X L.sheaf, s ≠ 0 := by
  classical
  by_contra h
  push Not at h
  exact lineBundle_not_isZero L (generators_isZero X.ringCatSheaf L.sheaf G h)
public def twistLineIso (H L : LineBundle X) (n : ℕ) :
    (moduleTwistFunctor H n).obj L.sheaf ≅ ((H.pow n).tensor L).sheaf :=
  moduleTwistPowerIso H L.sheaf n ≪≫
    moduleTensorComm L.sheaf (modulePow X H.sheaf n)
theorem exists_effective_twist [NoetherianSpace X]
    (H : LineBundle X) (hH : H.IsAmple) (L : LineBundle X) :
    ∃ A : LineBundle X,
      (∃ t : GlobalSections X A.sheaf, t ≠ 0) ∧
      (∃ u : GlobalSections X (A.tensor L).sheaf, u ≠ 0) := by
  obtain ⟨d, hd, k, s, hcover, haffine, hcoverData⟩ := H.ample_common_degree_cover hH
  let := PiExponent.GeometrySupport.LineBundleCoherent.lineBundle_isFinitePresentation L
  obtain ⟨N, hN⟩ := AmpleGlobalGeneration.eventual_global_generators_of_section_cover
    (H.pow d) L.sheaf s hcover haffine
  obtain ⟨G, hG⟩ := hN N le_rfl
  let A := (H.pow d).pow N
  obtain ⟨x⟩ : Nonempty X := inferInstance
  have hx : x ∈ ⨆ i, sectionOpen X (s i) := by rw [hcover]; trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  let t := powerSection (s i) N
  have ht : t ≠ 0 := section_ne_zero_of_mem_isoOpen A t x
    (sectionOpen_le_powerSection (s i) N hi)
  have hu := nonzero_section_of_generators (A.tensor L)
    (SheafOfModules.GeneratingSections.equivOfIso (twistLineIso (H.pow d) L N) G)
  exact ⟨A, ⟨t, ht⟩, hu⟩
end
end PiExponent.CurveDegree
end OAI
end

-- === MOD 605: OAI.NumberTheory.PiExponent.Geometry.CurveDegreeAdditivity ===
section
namespace OAI
namespace PiExponent.CurveDegree
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
open PiExponent.SectionZeroIdeal PiExponent.CartierPowerFrames
variable {X : Scheme.{0}}
public def FiniteLineCohomology (p : X ⟶ Spec (CommRingCat.of ℂ)) : Prop :=
  ∀ L : LineBundle X, ∀ n ≤ 1,
    let := Module.compHom (cohomology L.sheaf n) (baseScalars p)
    FiniteDimensional ℂ (cohomology L.sheaf n)
public def LineCohomologyTwoZero (X : Scheme.{0}) : Prop :=
  ∀ L : LineBundle X, Subsingleton (cohomology L.sheaf 2)
theorem section_tensor_euler_add [IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (hd : topologicalKrullDim X ≤ 1)
    (hfinite : FiniteLineCohomology p) (hH2 : LineCohomologyTwoZero X)
    (L M : LineBundle X) (s : GlobalSections X L.sheaf) (hs : s ≠ 0) :
    eulerCharacteristic p 1 (L.tensor M).sheaf - eulerCharacteristic p 1 M.sheaf =
      eulerCharacteristic p 1 L.sheaf - eulerCharacteristic p 1 (structureSheaf X) := by
  let hsMono : Mono s := L.mono_section s hs
  let I := zeroIdeal L s
  have hI : I ≠ ⊥ := zeroIdeal_ne_bot L s hs
  let φ := sectionMultiplyLeft L.sheaf M.sheaf s
  let : Mono (moduleTensorMap s (𝟙 M.sheaf)) := moduleTensorMap_mono s M
  let hφMono : Mono φ := mono_comp _ _
  have heqTensor : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧
      ∃ f : M.sheaf.restrict U.1.ι ≅ O U.1.toScheme,
      ∃ e : (L.tensor M).sheaf.restrict U.1.ι ≅ O U.1.toScheme,
        I.ideal U = Ideal.span {U.1.topIso.hom
          (endValue (f.inv ≫ (Scheme.Modules.restrictFunctor U.1.ι).map φ ≫ e.hom))} := by
    intro x
    obtain ⟨U, hx, ⟨e⟩, ⟨f⟩⟩ := common_affine_frames L M x
    refine ⟨U, hx, f, tensorFrame L.sheaf M.sheaf U.1 e f, ?_⟩
    exact (zeroIdeal_on_frame L s U e).trans
      (tensor_multiply_ideal L.sheaf M.sheaf s U e f).symm
  have heqSection : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧
      ∃ f : (L.pow 0).sheaf.restrict U.1.ι ≅ O U.1.toScheme,
      ∃ e : L.sheaf.restrict U.1.ι ≅ O U.1.toScheme,
        I.ideal U = Ideal.span {U.1.topIso.hom
          (endValue (f.inv ≫ (Scheme.Modules.restrictFunctor U.1.ι).map s ≫ e.hom))} := by
    intro x
    obtain ⟨U, hx, ⟨e⟩, ⟨f⟩⟩ := common_affine_frames L M x
    refine ⟨U, hx, Scheme.Modules.restrictUnitIso U.1.ι, e, ?_⟩
    simpa only [coefficient, restrictSection, Category.assoc] using! zeroIdeal_on_frame L s U e
  let : Subsingleton (cohomology M.sheaf 2) := hH2 M
  let : Subsingleton (cohomology (L.pow 0).sheaf 2) := hH2 (L.pow 0)
  have hTensor := @CartierDegreeLength.cartier_euler_difference_eq_sum_local_lengths
    X inferInstance p inferInstance hd M (L.tensor M) φ hφMono I hI heqTensor (hfinite M) (hfinite (L.tensor M))
  have hSection := @CartierDegreeLength.cartier_euler_difference_eq_sum_local_lengths
    X inferInstance p inferInstance hd (L.pow 0) L s hsMono I hI heqSection (hfinite (L.pow 0)) (hfinite L)
  exact hTensor.trans hSection.symm
theorem tensor_euler_add [IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (hd : topologicalKrullDim X ≤ 1) (H : LineBundle X) (hH : H.IsAmple)
    (hfinite : FiniteLineCohomology p) (hH2 : LineCohomologyTwoZero X)
    (L M : LineBundle X) :
    eulerCharacteristic p 1 (L.tensor M).sheaf - eulerCharacteristic p 1 M.sheaf =
      eulerCharacteristic p 1 L.sheaf - eulerCharacteristic p 1 (structureSheaf X) := by
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  let : IsNoetherian X := ⟨⟩
  obtain ⟨A, ⟨t, ht⟩, ⟨u, hu⟩⟩ := exists_effective_twist H hH L
  have h₀ := section_tensor_euler_add p hd hfinite hH2 A L t ht
  have h₁ := section_tensor_euler_add p hd hfinite hH2 (A.tensor L) M u hu
  have h₂ := section_tensor_euler_add p hd hfinite hH2 A (L.tensor M) t ht
  have he := eulerCharacteristic_iso p (lineTensorAssoc A L M) 1
  change eulerCharacteristic p 1 ((A.tensor L).tensor M).sheaf =
    eulerCharacteristic p 1 (A.tensor (L.tensor M)).sheaf at he
  omega
theorem power_euler [IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (hd : topologicalKrullDim X ≤ 1) (H : LineBundle X) (hH : H.IsAmple)
    (hfinite : FiniteLineCohomology p) (hH2 : LineCohomologyTwoZero X)
    (L : LineBundle X) (n : ℕ) :
    eulerCharacteristic p 1 (L.pow n).sheaf - eulerCharacteristic p 1 (structureSheaf X) =
      (n : ℤ) * (eulerCharacteristic p 1 L.sheaf - eulerCharacteristic p 1 (structureSheaf X)) := by
  induction n with
  | zero => simp [LineBundle.pow, modulePow, structureSheaf]
  | succ n ih =>
    have he := tensor_euler_add p hd H hH hfinite hH2 L (L.pow n)
    change eulerCharacteristic p 1 (L.pow (n+1)).sheaf -
      eulerCharacteristic p 1 (L.pow n).sheaf = _ at he
    push_cast
    nlinarith
theorem inverse_euler [IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (hd : topologicalKrullDim X ≤ 1) (H : LineBundle X) (hH : H.IsAmple)
    (hfinite : FiniteLineCohomology p) (hH2 : LineCohomologyTwoZero X)
    (L : LineBundle X) :
    eulerCharacteristic p 1 L.inverse.sheaf - eulerCharacteristic p 1 (structureSheaf X) =
      -(eulerCharacteristic p 1 L.sheaf - eulerCharacteristic p 1 (structureSheaf X)) := by
  have h := tensor_euler_add p hd H hH hfinite hH2 L L.inverse
  have he := eulerCharacteristic_iso p (lineTensorInverseIso L) 1
  change eulerCharacteristic p 1 (L.tensor L.inverse).sheaf =
    eulerCharacteristic p 1 (structureSheaf X) at he
  omega
end
end PiExponent.CurveDegree
namespace PiExponent.NumericalAmpleness
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry
variable {X : Scheme.{0}}
theorem curveDegree_tensor (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H : LineBundle X) (hH : H.IsAmple) (L M : LineBundle X) (C : IntegralCurve X)
    (hfinite : CurveDegree.FiniteLineCohomology (C.embedding ≫ p))
    (hH2 : CurveDegree.LineCohomologyTwoZero C.scheme) :
    curveDegree p (L.tensor M) C = curveDegree p L C + curveDegree p M C := by
  have he := CurveDegree.tensor_euler_add (C.embedding ≫ p) C.dimension.le
    (H.pullback C.embedding) (LineBundle.IsAmple.pullback_closedImmersion H hH C.embedding)
    hfinite hH2 (L.pullback C.embedding) (M.pullback C.embedding)
  have hi := eulerCharacteristic_iso (C.embedding ≫ p)
    (PiExponentSeshadri.PullbackTensor.iso C.embedding L M) 1
  unfold curveDegree
  rw [hi]
  change _ - _ = (_ - _) + (_ - _)
  dsimp only [LineBundle.pullback, LineBundle.tensor] at he ⊢
  omega
theorem curveDegree_pow (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H : LineBundle X) (hH : H.IsAmple) (L : LineBundle X) (C : IntegralCurve X)
    (hfinite : CurveDegree.FiniteLineCohomology (C.embedding ≫ p))
    (hH2 : CurveDegree.LineCohomologyTwoZero C.scheme) (n : ℕ) :
    curveDegree p (L.pow n) C = (n : ℤ) * curveDegree p L C := by
  have hi := eulerCharacteristic_iso (C.embedding ≫ p)
    (PiExponentSeshadri.PullbackTensor.powIso C.embedding L n) 1
  unfold curveDegree
  rw [hi]
  exact CurveDegree.power_euler (C.embedding ≫ p) C.dimension.le
    (H.pullback C.embedding) (LineBundle.IsAmple.pullback_closedImmersion H hH C.embedding)
    hfinite hH2 (L.pullback C.embedding) n
theorem curveDegree_iso (p : X ⟶ Spec (CommRingCat.of ℂ))
    (L M : LineBundle X) (C : IntegralCurve X) (e : L.sheaf ≅ M.sheaf) :
    curveDegree p L C = curveDegree p M C := by
  unfold curveDegree
  rw [eulerCharacteristic_iso (C.embedding ≫ p)
    ((Scheme.Modules.pullback C.embedding).mapIso e) 1]
theorem curveDegree_inverse (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H : LineBundle X) (hH : H.IsAmple) (L : LineBundle X) (C : IntegralCurve X)
    (hfinite : CurveDegree.FiniteLineCohomology (C.embedding ≫ p))
    (hH2 : CurveDegree.LineCohomologyTwoZero C.scheme) :
    curveDegree p L.inverse C = -curveDegree p L C := by
  have h := curveDegree_tensor p H hH L L.inverse C hfinite hH2
  have hi := eulerCharacteristic_iso (C.embedding ≫ p)
    (((Scheme.Modules.pullback C.embedding).mapIso (lineTensorInverseIso L)) ≪≫
      PiExponentSeshadri.Geometry.pullbackUnitIso C.embedding) 1
  change eulerCharacteristic (C.embedding ≫ p) 1
    ((Scheme.Modules.pullback C.embedding).obj (L.tensor L.inverse).sheaf) =
      eulerCharacteristic (C.embedding ≫ p) 1 (structureSheaf C.scheme) at hi
  have hz : curveDegree p (L.tensor L.inverse) C = 0 := by
    unfold curveDegree
    rw [hi]
    exact sub_self _
  omega
theorem curveDegree_eq_rat_of_power_iso
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H : LineBundle X) (hH : H.IsAmple) (L A B : LineBundle X) (C : IntegralCurve X)
    (hfinite : CurveDegree.FiniteLineCohomology (C.embedding ≫ p))
    (hH2 : CurveDegree.LineCohomologyTwoZero C.scheme)
    (n a b : ℕ) (hn : 0 < n)
    (e : (L.pow n).sheaf ≅ ((A.pow a).tensor (B.inverse.pow b)).sheaf) :
    (curveDegree p L C : ℚ) =
      ((a : ℚ) / n) * (curveDegree p A C : ℚ) -
        ((b : ℚ) / n) * (curveDegree p B C : ℚ) := by
  have hd := curveDegree_iso p (L.pow n) ((A.pow a).tensor (B.inverse.pow b)) C e
  rw [curveDegree_pow p H hH L C hfinite hH2 n,
    curveDegree_tensor p H hH (A.pow a) (B.inverse.pow b) C hfinite hH2,
    curveDegree_pow p H hH A C hfinite hH2 a,
    curveDegree_pow p H hH B.inverse C hfinite hH2 b,
    curveDegree_inverse p H hH B C hfinite hH2] at hd
  have hq := congrArg (fun z : ℤ => (z : ℚ)) hd
  push_cast at hq
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  calc
    (curveDegree p L C : ℚ) =
        ((a : ℚ) * (curveDegree p A C : ℚ) - (b : ℚ) * (curveDegree p B C : ℚ)) / n :=
      (eq_div_iff hnq).mpr (by nlinarith [hq])
    _ = _ := by ring
end
end PiExponent.NumericalAmpleness
end OAI
end

-- === MOD 606: OAI.NumberTheory.PiExponent.Geometry.CurveMorphismFinite ===
section
namespace OAI
noncomputable section
namespace PiExponent.CurveMorphismFinite
open CategoryTheory AlgebraicGeometry TopologicalSpace Set
universe u
noncomputable local instance (X : Type*) [TopologicalSpace X] [T0Space X] : PartialOrder X := specializationOrder X
theorem isClosed_singleton_of_ne_genericPoint (X : Scheme.{u}) [IsIntegral X]
    (hdim : topologicalKrullDim X ≤ 1) (x : X) (hx : x ≠ genericPoint X) :
    IsClosed ({x} : Set X) := by
  apply closure_subset_iff_isClosed.mp
  intro y hy
  have hyx : y ≤ x := specializes_iff_mem_closure.mpr hy
  by_contra hne
  have hylt : y < x := lt_of_le_of_ne hyx (by simpa using hne)
  have hdim' : Order.krullDim X ≤ 1 := by
    change Order.krullDim (IrreducibleCloseds X) ≤ 1 at hdim
    rwa [Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X))] at hdim
  have hyco : Order.coheight y ≤ (1 : ℕ∞) := by
    exact_mod_cast (Order.coheight_le_krullDim y).trans hdim'
  have hxco : Order.coheight x < (1 : ℕ∞) :=
    Order.coheight_le_coe_iff.mp hyco x hylt
  have hxmax : IsMax x := Order.coheight_eq_zero.mp (Order.lt_one_iff.mp hxco)
  exact hx hxmax.eq_top
theorem finite_closed_avoiding_genericPoint (X : Scheme.{u}) [IsIntegral X]
    [NoetherianSpace X] (hdim : topologicalKrullDim X ≤ 1)
    {Z : Set X} (hZ : IsClosed Z) (hη : genericPoint X ∉ Z) : Z.Finite := by
  obtain ⟨S, hS, hclosed, hirr, hcover⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible hZ
  rw [hcover]
  apply hS.sUnion
  intro C hC
  obtain ⟨x, hx⟩ := QuasiSober.sober (hirr C hC) (hclosed C hC)
  have hxne : x ≠ genericPoint X := by
    intro heq
    apply hη
    rw [hcover, ← heq]
    exact mem_sUnion.mpr ⟨C, hC, hx.mem⟩
  have hxc := isClosed_singleton_of_ne_genericPoint X hdim x hxne
  have heq : C = {x} := hx.def.symm.trans hxc.closure_eq
  rw [heq]
  exact finite_singleton x
theorem finite_fibers {X Y : Scheme.{u}} [IsIntegral X] [NoetherianSpace X]
    [Nontrivial Y] (f : X ⟶ Y) [IsProper f] [IsDominant f]
    (hdim : topologicalKrullDim X ≤ 1) (y : Y) : (f ⁻¹' {y}).Finite := by
  by_cases hy : IsClosed ({y} : Set Y)
  · have hZ : IsClosed (f ⁻¹' {y}) := hy.preimage f.continuous
    apply finite_closed_avoiding_genericPoint X hdim hZ
    intro hη
    have hall : (Set.univ : Set X) ⊆ f ⁻¹' {y} :=
      ((genericPoint_spec X).mem_closed_set_iff hZ).mp hη
    obtain ⟨z, hz⟩ := exists_ne y
    obtain ⟨x, hx⟩ := f.surjective z
    apply hz
    have hh := hall (show x ∈ (Set.univ : Set X) from trivial)
    change f x = y at hh
    exact hx.symm.trans hh
  · apply (finite_singleton (genericPoint X)).subset
    intro x hx
    change f x = y at hx
    by_cases hxe : x = genericPoint X
    · exact hxe
    · exfalso
      apply hy
      have hclosed := f.isClosedMap {x} (isClosed_singleton_of_ne_genericPoint X hdim x hxe)
      simpa only [Set.image_singleton, hx] using hclosed
theorem isFinite_of_proper_dominant {X Y : Scheme.{u}} [IsIntegral X] [NoetherianSpace X]
    [Nontrivial Y] (f : X ⟶ Y) [IsProper f] [IsDominant f]
    (hdim : topologicalKrullDim X ≤ 1) : IsFinite f := by
  let : LocallyQuasiFinite f := LocallyQuasiFinite.of_finite_preimage_singleton f (finite_fibers f hdim)
  exact IsFinite.of_isProper_of_locallyQuasiFinite f
end PiExponent.CurveMorphismFinite
end
end OAI
end

-- === MOD 607: OAI.NumberTheory.PiExponent.Ampleness.AmpleCurveDegreePositive ===
section
namespace OAI
noncomputable section
namespace PiExponent.CurveDegree
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
open PiExponent.SectionZeroIdeal
variable {X : Scheme.{0}}
theorem exists_ample_section_with_zero [IsIntegral X]
    (hdim : topologicalKrullDim X = 1) (L : LineBundle X) (hL : L.IsAmple) :
    ∃ n : ℕ, 0 < n ∧ ∃ s : GlobalSections X (L.pow n).sheaf,
      s ≠ 0 ∧ ∃ y : X, y ∉ sectionOpen X s := by
  classical
  have : Nontrivial X := by
    by_contra h
    have : Subsingleton X := not_nontrivial_iff_subsingleton.mp h
    have hz := topologicalKrullDim_zero_of_discreteTopology X
    rw [hdim] at hz
    norm_num at hz
  obtain ⟨y, hy⟩ := exists_ne (genericPoint X)
  have hclosed := CurveMorphismFinite.isClosed_singleton_of_ne_genericPoint X hdim.le y hy
  let U : X.Opens := ⟨({y} : Set X)ᶜ, hclosed.isOpen_compl⟩
  have hη : genericPoint X ∈ U := by
    change genericPoint X ≠ y
    exact Ne.symm hy
  obtain ⟨n, hn, s, hsη, hsub, -⟩ := hL (genericPoint X) U hη
  refine ⟨n, hn, s, section_ne_zero_of_mem_isoOpen (L.pow n) s (genericPoint X) hsη,
    y, ?_⟩
  intro hys
  exact hsub hys rfl
theorem finite_nonempty_euler_pos [Finite X] [Nonempty X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p] (d : ℕ) :
    0 < eulerCharacteristic p d (structureSheaf X) := by
  classical
  let : Algebra ℂ Γ(X, ⊤) := (baseScalars p).toAlgebra
  have : FiniteDimensional ℂ Γ(X, ⊤) := proper_finite_functions p
  obtain ⟨x⟩ : Nonempty X := inferInstance
  have : Nontrivial Γ(X, ⊤) := (X.presheaf.germ ⊤ x trivial).hom.domain_nontrivial
  rw [proper_finite_euler]
  change (0 : ℤ) < (Module.finrank ℂ Γ(X, ⊤) : ℤ)
  exact_mod_cast (Module.finrank_pos (R := ℂ) (M := Γ(X, ⊤)))
theorem section_euler_degree_pos [IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (hdim : topologicalKrullDim X ≤ 1)
    (L : LineBundle X) (s : GlobalSections X L.sheaf) (hs : s ≠ 0)
    (hzero : ∃ y : X, y ∉ sectionOpen X s)
    (hfiniteO : ∀ n ≤ 1,
      letI := Module.compHom (cohomology (structureSheaf X) n) (baseScalars p)
      FiniteDimensional ℂ (cohomology (structureSheaf X) n))
    (hfiniteL : ∀ n ≤ 1,
      letI := Module.compHom (cohomology L.sheaf n) (baseScalars p)
      FiniteDimensional ℂ (cohomology L.sheaf n))
    [Subsingleton (cohomology (structureSheaf X) 2)] :
    0 < eulerCharacteristic p 1 L.sheaf -
      eulerCharacteristic p 1 (structureSheaf X) := by
  classical
  have hsMono : Mono s := L.mono_section s hs
  let I := zeroIdeal L s
  have hI : I ≠ ⊥ := zeroIdeal_ne_bot L s hs
  let : Finite I.subscheme := finite_subscheme_of_curve p hdim I hI
  let : Fintype I.subscheme := Fintype.ofFinite _
  obtain ⟨y, hy⟩ := hzero
  have hyI : y ∈ I.support := by
    change y ∈ ((zeroIdeal L s).support : Set X)
    rw [zeroIdeal_support]
    exact hy
  have hyrange : y ∈ Set.range I.subschemeι := by
    rw [Scheme.IdealSheafData.range_subschemeι]
    exact hyI
  obtain ⟨z, -⟩ := hyrange
  have : Nonempty I.subscheme := ⟨z⟩
  have heq : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧
      ∃ f : (L.pow 0).sheaf.restrict U.1.ι ≅ O U.1.toScheme,
      ∃ e : L.sheaf.restrict U.1.ι ≅ O U.1.toScheme,
        I.ideal U = Ideal.span {U.1.topIso.hom
          (endValue (f.inv ≫ (Scheme.Modules.restrictFunctor U.1.ι).map s ≫ e.hom))} := by
    intro x
    obtain ⟨U, hx, ⟨e⟩, -⟩ := common_affine_frames L L x
    refine ⟨U, hx, Scheme.Modules.restrictUnitIso U.1.ι, e, ?_⟩
    simpa only [coefficient, restrictSection, Category.assoc] using! zeroIdeal_on_frame L s U e
  have : Subsingleton (cohomology (L.pow 0).sheaf 2) := by
    change Subsingleton (cohomology (structureSheaf X) 2)
    infer_instance
  have hdegree := @CartierDegreeLength.cartier_euler_difference_eq_sum_local_lengths
    X inferInstance p inferInstance hdim (L.pow 0) L s hsMono I hI heq hfiniteO hfiniteL inferInstance
  change eulerCharacteristic p 1 L.sheaf -
    eulerCharacteristic p 1 (structureSheaf X) = _ at hdegree
  have hsum := proper_finite_euler_eq_sum_stalk_lengths (I.subschemeι ≫ p) 1
  have hpos := finite_nonempty_euler_pos (I.subschemeι ≫ p) 1
  rw [hdegree]
  rwa [hsum] at hpos
theorem ample_euler_degree_pos [IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (hdim : topologicalKrullDim X = 1)
    (L : LineBundle X) (hL : L.IsAmple)
    (hfinite : FiniteLineCohomology p) :
    0 < eulerCharacteristic p 1 L.sheaf -
      eulerCharacteristic p 1 (structureSheaf X) := by
  have hH2 : LineCohomologyTwoZero X := by
    intro M
    exact ⟨fun a b =>
      (NumericalAmpleness.lineBundle_cohomology_zero_of_dimension_le 1 p L hL M
        hdim.le 2 (by omega) a).trans
      (NumericalAmpleness.lineBundle_cohomology_zero_of_dimension_le 1 p L hL M
        hdim.le 2 (by omega) b).symm⟩
  obtain ⟨n, hn, s, hs, hzero⟩ := exists_ample_section_with_zero hdim L hL
  have : Subsingleton (cohomology (structureSheaf X) 2) := hH2 (L.pow 0)
  have hpos := section_euler_degree_pos p hdim.le (L.pow n) s hs hzero
    (hfinite (L.pow 0)) (hfinite (L.pow n))
  rw [power_euler p hdim.le L hL hfinite hH2 L n] at hpos
  have hnz : (0 : ℤ) < n := by exact_mod_cast hn
  exact (mul_pos_iff_of_pos_left hnz).mp hpos
theorem finite_line_cohomology_of_ample [IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H : LineBundle X) (hH : H.IsAmple) : FiniteLineCohomology p := by
  intro M q _
  let := GeometrySupport.LineBundleCoherent.lineBundle_isFinitePresentation M
  exact AmpleCohomologyFinite.cohomology_finite_of_ample p H hH M.sheaf q
theorem euler_degree_pos_of_ample [IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (hdim : topologicalKrullDim X = 1) (L : LineBundle X) (hL : L.IsAmple) :
    0 < eulerCharacteristic p 1 L.sheaf -
      eulerCharacteristic p 1 (structureSheaf X) :=
  ample_euler_degree_pos p hdim L hL (finite_line_cohomology_of_ample p L hL)
end PiExponent.CurveDegree
namespace PiExponent.NumericalAmpleness
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry
theorem curveDegree_pos_of_ample
    {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (L : LineBundle X) (hL : L.IsAmple) (C : IntegralCurve X) :
    0 < curveDegree p L C := by
  exact CurveDegree.euler_degree_pos_of_ample (C.embedding ≫ p) C.dimension
    (L.pullback C.embedding) (LineBundle.IsAmple.pullback_closedImmersion L hL C.embedding)
end PiExponent.NumericalAmpleness
end
end OAI
end

-- === MOD 608: OAI.NumberTheory.PiExponent.Ampleness.NakaiBasepointFree ===
section
namespace OAI
namespace PiExponent.NumericalAmpleness
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open PiExponentSeshadri.Geometry
open PiExponent.SectionZeroIdeal
variable {X : Scheme.{0}}
theorem power_nonvanishing_sections_of_divisor_lifts
    (L : LineBundle X) (s : GlobalSections X L.sheaf) (n : ℕ)
    (hlift : Function.Surjective
      (fun t : GlobalSections X (L.pow n).sheaf =>
        pullbackSection (zeroIdeal L s).subschemeι t))
    (hgenerate : ∀ y : (zeroIdeal L s).subscheme, ∃ σ :
      GlobalSections (zeroIdeal L s).subscheme
        ((Scheme.Modules.pullback (zeroIdeal L s).subschemeι).obj (L.pow n).sheaf),
      y ∈ sectionOpen (zeroIdeal L s).subscheme σ) :
    ∀ x : X, ∃ t : GlobalSections X (L.pow n).sheaf, x ∈ sectionOpen X t := by
  intro x
  by_cases hx : x ∈ sectionOpen X s
  · exact ⟨powerSection s n, sectionOpen_le_powerSection s n hx⟩
  · have hxI : x ∈ (zeroIdeal L s).support := by
      change x ∈ ((zeroIdeal L s).support : Set X)
      rw [zeroIdeal_support]
      exact hx
    have hr : x ∈ Set.range (zeroIdeal L s).subschemeι := by
      rwa [Scheme.IdealSheafData.range_subschemeι]
    obtain ⟨y,rfl⟩ := hr
    obtain ⟨σ,hσ⟩ := hgenerate y
    obtain ⟨t,ht⟩ := hlift σ
    change pullbackSection (zeroIdeal L s).subschemeι t = σ at ht
    refine ⟨t,?_⟩
    have he := pullback_isoOpen_eq (L.pow n) t (zeroIdeal L s).subschemeι
    rw [ht] at he
    change y ∈ (zeroIdeal L s).subschemeι ⁻¹ᵁ PiExponentSeshadri.SectionOpens.isoOpen t
    exact he.le hσ
theorem finite_section_cover_of_pointwise [CompactSpace X] (L : LineBundle X)
    (h : ∀ x : X, ∃ t : GlobalSections X L.sheaf, x ∈ sectionOpen X t) :
    ∃ l : ℕ, ∃ t : Fin l → GlobalSections X L.sheaf,
      (⨆ j, sectionOpen X (t j)) = ⊤ := by
  classical
  choose t ht using h
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover
    (fun x => (sectionOpen X (t x) : Set X)) (fun x => (sectionOpen X (t x)).isOpen)
    (by intro x _; exact Set.mem_iUnion.mpr ⟨x,ht x⟩)
  let e := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I,fun j => t (e j).val,?_⟩
  apply top_unique
  intro x _
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hI (show x ∈ Set.univ from trivial))
  obtain ⟨hi,hx⟩ := Set.mem_iUnion.mp hi
  apply Opens.mem_iSup.mpr
  refine ⟨e.symm ⟨i,hi⟩,?_⟩
  change x ∈ sectionOpen X (t (e (e.symm ⟨i,hi⟩)).val)
  rw [Equiv.apply_symm_apply]
  exact hx
theorem eventual_power_section_cover_of_divisor [CompactSpace X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (L : LineBundle X)
    (s : GlobalSections X L.sheaf) [Mono s]
    (hfinite : ∀ n, letI := Module.compHom (cohomology (L.pow n).sheaf 1) (baseScalars p)
      FiniteDimensional ℂ (cohomology (L.pow n).sheaf 1))
    (hzero : ∃ N, ∀ n, N ≤ n → ∀ z :
      cohomology ((Scheme.Modules.pullback (zeroIdeal L s).subschemeι).obj (L.pow (n+1)).sheaf) 1,
      z = 0)
    (hgenerate : ∃ N, ∀ n, N ≤ n → ∀ y : (zeroIdeal L s).subscheme, ∃ σ :
      GlobalSections (zeroIdeal L s).subscheme
        ((Scheme.Modules.pullback (zeroIdeal L s).subschemeι).obj (L.pow (n+1)).sheaf),
      y ∈ sectionOpen (zeroIdeal L s).subscheme σ) :
    ∃ N, ∀ n, N ≤ n → ∃ l : ℕ, ∃ t : Fin l → GlobalSections X (L.pow (n+1)).sheaf,
      (⨆ j, sectionOpen X (t j)) = ⊤ := by
  obtain ⟨N,hN⟩ := eventual_cartier_restriction_section_lifting p L s hfinite hzero
  obtain ⟨K,hK⟩ := hgenerate
  refine ⟨max N K,fun n hn => ?_⟩
  apply finite_section_cover_of_pointwise (L.pow (n+1))
  exact power_nonvanishing_sections_of_divisor_lifts L s (n+1)
    (hN n ((le_max_left N K).trans hn)) (hK n ((le_max_right N K).trans hn))
end
end PiExponent.NumericalAmpleness
end OAI
end

-- === MOD 609: OAI.NumberTheory.PiExponent.Ampleness.NakaiDivisorAmple ===
section
namespace OAI
namespace PiExponent.NumericalAmpleness
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open PiExponentSeshadri.Geometry
open PiExponent.SectionZeroIdeal
variable {X : Scheme.{0}}
theorem eventual_zeroDivisor_power_generation
    (L : LineBundle X) (s : GlobalSections X L.sheaf)
    [NoetherianSpace (zeroIdeal L s).subscheme]
    (hD : (L.pullback (zeroIdeal L s).subschemeι).IsAmple) :
    ∃ N, ∀ n, N ≤ n → ∀ y : (zeroIdeal L s).subscheme, ∃ σ :
      GlobalSections (zeroIdeal L s).subscheme
        ((Scheme.Modules.pullback (zeroIdeal L s).subschemeι).obj (L.pow (n+1)).sheaf),
      y ∈ sectionOpen (zeroIdeal L s).subscheme σ := by
  let i := (zeroIdeal L s).subschemeι
  obtain ⟨N,hN⟩ := GeneratorsSectionCover.ample_eventual_fin_section_cover (L.pullback i) hD
  refine ⟨N,fun n hn y => ?_⟩
  obtain ⟨k,t,ht⟩ := hN (n+1) (by omega)
  have hy : y ∈ ⨆ j, sectionOpen (zeroIdeal L s).subscheme (t j) := by rw [ht]; trivial
  obtain ⟨j,hj⟩ := Opens.mem_iSup.mp hy
  let e := PiExponentSeshadri.PullbackTensor.powIso i L (n+1)
  refine ⟨t j ≫ e.inv,?_⟩
  change y ∈ PiExponentSeshadri.SectionOpens.isoOpen (t j ≫ e.symm.hom)
  exact (PiExponentSeshadri.SectionOpens.isoOpen_postcomp (t j) e.symm).ge hj
theorem eventual_zeroDivisor_power_cohomology_zero
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (L : LineBundle X) (s : GlobalSections X L.sheaf)
    (hD : (L.pullback (zeroIdeal L s).subschemeι).IsAmple) :
    ∃ N, ∀ n, N ≤ n → ∀ q, 0 < q → ∀ z :
      cohomology ((Scheme.Modules.pullback (zeroIdeal L s).subschemeι).obj (L.pow (n+1)).sheaf) q,
      z = 0 := by
  let i := (zeroIdeal L s).subschemeι
  obtain ⟨N,hN⟩ := GeometrySupport.NoetherianAmpleSerreVanishing.ample_power_cohomology_zero
    (i ≫ p) (L.pullback i) hD
  refine ⟨N,fun n hn q hq => ?_⟩
  exact GeometrySupport.SerrePowerDescent.ext_zero_of_iso
    (PiExponentSeshadri.PullbackTensor.powIso i L (n+1)).symm q (hN (n+1) (by omega) q hq)
theorem eventual_power_section_cover_of_ample_zeroDivisor
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (L : LineBundle X) (s : GlobalSections X L.sheaf) [Mono s]
    (hfinite : ∀ n, letI := Module.compHom (cohomology (L.pow n).sheaf 1) (baseScalars p)
      FiniteDimensional ℂ (cohomology (L.pow n).sheaf 1))
    (hD : (L.pullback (zeroIdeal L s).subschemeι).IsAmple) :
    ∃ N, ∀ n, N ≤ n → ∃ l : ℕ, ∃ t : Fin l → GlobalSections X (L.pow (n+1)).sheaf,
      (⨆ j, sectionOpen X (t j)) = ⊤ := by
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  let i := (zeroIdeal L s).subschemeι
  let : IsLocallyNoetherian (zeroIdeal L s).subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian (i ≫ p)
  let : CompactSpace (zeroIdeal L s).subscheme :=
    QuasiCompact.compactSpace_of_compactSpace (i ≫ p)
  let : IsNoetherian (zeroIdeal L s).subscheme := {}
  obtain ⟨N,hN⟩ := eventual_zeroDivisor_power_cohomology_zero p L s hD
  exact eventual_power_section_cover_of_divisor p L s hfinite
    ⟨N,fun n hn => hN n hn 1 (by decide)⟩
    (eventual_zeroDivisor_power_generation L s hD)
end
end PiExponent.NumericalAmpleness
end OAI
end

-- === MOD 610: OAI.NumberTheory.PiExponent.Cohomology.CartierEulerPair ===
section
namespace OAI
namespace PiExponent.NumericalAmpleness
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
open PiExponent.SectionZeroIdeal PiExponent.CartierPowerFrames
variable {X : Scheme.{0}}
theorem regular_tensorSection_restriction_shortExact
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (A F : LineBundle X)
    (s : GlobalSections X A.sheaf) [Mono s] :
    ∃ hz : sectionMultiplyLeft A.sheaf F.sheaf s ≫
        PiExponentSeshadri.LineClosedUnit.map (zeroIdeal A s).subschemeι (A.tensor F) = 0,
      (ShortComplex.mk (sectionMultiplyLeft A.sheaf F.sheaf s)
        (PiExponentSeshadri.LineClosedUnit.map (zeroIdeal A s).subschemeι (A.tensor F)) hz).ShortExact := by
  let : Mono (moduleTensorMap s (𝟙 F.sheaf)) := moduleTensorMap_mono s F
  have hm : Mono (sectionMultiplyLeft A.sheaf F.sheaf s) := mono_comp _ _
  refine @PiExponentSeshadri.CartierSequence.exact X p F (A.tensor F)
    (sectionMultiplyLeft A.sheaf F.sheaf s) hm (zeroIdeal A s) ?_
  intro x
  obtain ⟨U, hx, ⟨a⟩, ⟨f⟩⟩ := common_affine_frames A F x
  refine ⟨U, hx, f, tensorFrame A.sheaf F.sheaf U.1 a f, ?_⟩
  exact (zeroIdeal_on_frame A s U a).trans
    (tensor_multiply_ideal A.sheaf F.sheaf s U a f).symm
public def tensorSectionComplex (p : X ⟶ Spec (CommRingCat.of ℂ)) (A F : LineBundle X)
    (s : GlobalSections X A.sheaf) [Mono s] : ShortComplex X.Modules :=
  ShortComplex.mk (sectionMultiplyLeft A.sheaf F.sheaf s)
    (PiExponentSeshadri.LineClosedUnit.map (zeroIdeal A s).subschemeι (A.tensor F))
    (regular_tensorSection_restriction_shortExact p A F s).choose
theorem tensorSectionComplex_shortExact (p : X ⟶ Spec (CommRingCat.of ℂ))
    (A F : LineBundle X) (s : GlobalSections X A.sheaf) [Mono s] :
    (tensorSectionComplex p A F s).ShortExact :=
  (regular_tensorSection_restriction_shortExact p A F s).choose_spec
namespace CartierEulerPair
public def source (L M : LineBundle X) (n : ℕ) : LineBundle X := (L.pow n).tensor M
public def middle (L B M : LineBundle X) (n : ℕ) : LineBundle X :=
  (L.tensor B).tensor (source L M n)
public def middleIso (L B M : LineBundle X) (n : ℕ) :
    (middle L B M n).sheaf ≅ (B.tensor (source L M (n+1))).sheaf :=
  moduleTensorIso (moduleTensorComm L.sheaf B.sheaf) (Iso.refl (source L M n).sheaf) ≪≫
    lineTensorAssoc B L (source L M n) ≪≫
    moduleTensorIso (Iso.refl B.sheaf) (lineTensorAssoc L (L.pow n) M).symm
public def leftComplex (p : X ⟶ Spec (CommRingCat.of ℂ)) (L B M : LineBundle X)
    (s : GlobalSections X (L.tensor B).sheaf) [Mono s] (n : ℕ) : ShortComplex X.Modules :=
  tensorSectionComplex p (L.tensor B) (source L M n) s
public def rightComplex (p : X ⟶ Spec (CommRingCat.of ℂ)) (L B M : LineBundle X)
    (t : GlobalSections X B.sheaf) [Mono t] (n : ℕ) : ShortComplex X.Modules :=
  let T := tensorSectionComplex p B (source L M (n+1)) t
  ShortComplex.mk (T.f ≫ (middleIso L B M n).inv)
    ((middleIso L B M n).hom ≫ T.g) (by
      exact (Category.assoc T.f (middleIso L B M n).inv
        ((middleIso L B M n).hom ≫ T.g)).trans
        ((congrArg (fun q => T.f ≫ q) ((middleIso L B M n).inv_hom_id_assoc T.g)).trans
          T.zero))
private lemma iso_middle_comm {C : Type*} [Category C] {A B D : C}
    (f : A ⟶ B) (e : D ≅ B) : 𝟙 A ≫ f = (f ≫ e.inv) ≫ e.hom := by
  simp
public def rightComplexIso (p : X ⟶ Spec (CommRingCat.of ℂ)) (L B M : LineBundle X)
    (t : GlobalSections X B.sheaf) [Mono t] (n : ℕ) :
    rightComplex p L B M t n ≅ tensorSectionComplex p B (source L M (n+1)) t :=
  ShortComplex.isoMk (Iso.refl _) (middleIso L B M n) (Iso.refl _)
    (by simpa only [rightComplex] using!
      iso_middle_comm (tensorSectionComplex p B (source L M (n+1)) t).f (middleIso L B M n))
    (by simpa only [rightComplex] using!
      (Category.comp_id ((middleIso L B M n).hom ≫
        (tensorSectionComplex p B (source L M (n+1)) t).g)).symm)
theorem left_shortExact (p : X ⟶ Spec (CommRingCat.of ℂ)) (L B M : LineBundle X)
    (s : GlobalSections X (L.tensor B).sheaf) [Mono s] (n : ℕ) :
    (leftComplex p L B M s n).ShortExact :=
  tensorSectionComplex_shortExact p (L.tensor B) (source L M n) s
theorem right_shortExact (p : X ⟶ Spec (CommRingCat.of ℂ)) (L B M : LineBundle X)
    (t : GlobalSections X B.sheaf) [Mono t] (n : ℕ) :
    (rightComplex p L B M t n).ShortExact :=
  ShortComplex.shortExact_of_iso (rightComplexIso p L B M t n).symm
    (tensorSectionComplex_shortExact p B (source L M (n+1)) t)
public abbrev FiniteThrough (p : X ⟶ Spec (CommRingCat.of ℂ)) (N : X.Modules) (d : ℕ) : Prop :=
  ∀ q ≤ d, letI := Module.compHom (cohomology N q) (baseScalars p)
    FiniteDimensional ℂ (cohomology N q)
theorem finiteThrough_closedPushforward {Y : Scheme.{0}} (f : Y ⟶ X)
    [IsClosedImmersion f] (p : X ⟶ Spec (CommRingCat.of ℂ)) (N : Y.Modules) (d : ℕ)
    (hfinite : FiniteThrough (f ≫ p) N d) :
    FiniteThrough p ((Scheme.Modules.pushforward f).obj N) d := by
  intro q hq
  let := Module.compHom (cohomology N q) (baseScalars (f ≫ p))
  let := Module.compHom
    (cohomology ((Scheme.Modules.pushforward f).obj N) q) (baseScalars p)
  let := hfinite q hq
  let e := PiExponent.ClosedImmersionSerreTransfer.cohomologyLinearEquiv f p N q
  exact FiniteDimensional.of_surjective e.toLinearMap e.surjective
theorem euler_difference (p : X ⟶ Spec (CommRingCat.of ℂ)) (L B M : LineBundle X)
    (s : GlobalSections X (L.tensor B).sheaf) (t : GlobalSections X B.sheaf)
    [Mono s] [Mono t] (n d : ℕ)
    (hfinitePrev : FiniteThrough p (source L M n).sheaf d)
    (hfiniteNext : FiniteThrough p (source L M (n+1)).sheaf d)
    (hfiniteMiddle : FiniteThrough p (middle L B M n).sheaf d)
    (hfiniteD : FiniteThrough ((zeroIdeal (L.tensor B) s).subschemeι ≫ p)
      ((Scheme.Modules.pullback (zeroIdeal (L.tensor B) s).subschemeι).obj
        (middle L B M n).sheaf) d)
    (hfiniteE : FiniteThrough ((zeroIdeal B t).subschemeι ≫ p)
      ((Scheme.Modules.pullback (zeroIdeal B t).subschemeι).obj
        (B.tensor (source L M (n+1))).sheaf) d)
    (hzeroPrev : ∀ z : cohomology (source L M n).sheaf (d+1), z = 0)
    (hzeroNext : ∀ z : cohomology (source L M (n+1)).sheaf (d+1), z = 0) :
    eulerCharacteristic p d (source L M (n+1)).sheaf -
        eulerCharacteristic p d (source L M n).sheaf =
      eulerCharacteristic ((zeroIdeal (L.tensor B) s).subschemeι ≫ p) d
        ((Scheme.Modules.pullback (zeroIdeal (L.tensor B) s).subschemeι).obj
          (middle L B M n).sheaf) -
      eulerCharacteristic ((zeroIdeal B t).subschemeι ≫ p) d
        ((Scheme.Modules.pullback (zeroIdeal B t).subschemeι).obj
          (B.tensor (source L M (n+1))).sheaf) := by
  let D := zeroIdeal (L.tensor B) s
  let E := zeroIdeal B t
  let Q := (Scheme.Modules.pullback D.subschemeι).obj (middle L B M n).sheaf
  let R := (Scheme.Modules.pullback E.subschemeι).obj (B.tensor (source L M (n+1))).sheaf
  let : Subsingleton (cohomology (leftComplex p L B M s n).X₁ (d+1)) :=
    ⟨fun a b => (hzeroPrev a).trans (hzeroPrev b).symm⟩
  let : Subsingleton (cohomology (rightComplex p L B M t n).X₁ (d+1)) :=
    ⟨fun a b => (hzeroNext a).trans (hzeroNext b).symm⟩
  have hleft := eulerCharacteristic_add p (left_shortExact p L B M s n) d
    hfinitePrev hfiniteMiddle (finiteThrough_closedPushforward D.subschemeι p Q d hfiniteD)
  have hright := eulerCharacteristic_add p (right_shortExact p L B M t n) d
    hfiniteNext hfiniteMiddle (finiteThrough_closedPushforward E.subschemeι p R d hfiniteE)
  change eulerCharacteristic p d (middle L B M n).sheaf =
    eulerCharacteristic p d (source L M n).sheaf +
      eulerCharacteristic p d ((Scheme.Modules.pushforward D.subschemeι).obj Q) at hleft
  change eulerCharacteristic p d (middle L B M n).sheaf =
    eulerCharacteristic p d (source L M (n+1)).sheaf +
      eulerCharacteristic p d ((Scheme.Modules.pushforward E.subschemeι).obj R) at hright
  rw [PiExponent.ClosedImmersionSerreTransfer.euler_pushforward] at hleft hright
  change eulerCharacteristic p d (source L M (n+1)).sheaf -
    eulerCharacteristic p d (source L M n).sheaf =
      eulerCharacteristic (D.subschemeι ≫ p) d Q - eulerCharacteristic (E.subschemeι ≫ p) d R
  omega
end CartierEulerPair
end
end PiExponent.NumericalAmpleness
end OAI
end

-- === MOD 611: OAI.NumberTheory.PiExponent.Cohomology.EulerTwistTransport ===
section
namespace OAI
namespace PiExponent.NumericalAmpleness
noncomputable section
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry
variable {X Y : Scheme.{0}}
public def pullbackMixedPowerIso (f : Y ⟶ X) (L M : LineBundle X) (n : ℕ) :
    (Scheme.Modules.pullback f).obj ((L.pow n).tensor M).sheaf ≅
      (((L.pullback f).pow n).tensor (M.pullback f)).sheaf :=
  PiExponentSeshadri.PullbackTensor.iso f (L.pow n) M ≪≫
    moduleTensorIso (PiExponentSeshadri.PullbackTensor.powIso f L n) (Iso.refl _)
public def cartierMiddlePowerIso (A L M : LineBundle X) (n : ℕ) :
    (A.tensor ((L.pow n).tensor M)).sheaf ≅
      ((L.pow n).tensor (A.tensor M)).sheaf :=
  (lineTensorAssoc A (L.pow n) M).symm ≪≫
    moduleTensorIso (moduleTensorComm A.sheaf (L.pow n).sheaf) (Iso.refl M.sheaf) ≪≫
      lineTensorAssoc (L.pow n) A M
public def pullbackCartierMiddleIso (f : Y ⟶ X) (A L M : LineBundle X) (n : ℕ) :
    (Scheme.Modules.pullback f).obj (A.tensor ((L.pow n).tensor M)).sheaf ≅
      (((L.pullback f).pow n).tensor ((A.pullback f).tensor (M.pullback f))).sheaf :=
  PiExponentSeshadri.PullbackTensor.iso f A ((L.pow n).tensor M) ≪≫
    moduleTensorIso (Iso.refl _) (pullbackMixedPowerIso f L M n) ≪≫
      cartierMiddlePowerIso (A.pullback f) (L.pullback f) (M.pullback f) n
theorem eulerCharacteristic_pullback_cartierMiddle
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (f : Y ⟶ X)
    (A L M : LineBundle X) (n r : ℕ) :
    eulerCharacteristic (f ≫ p) r
      ((Scheme.Modules.pullback f).obj (A.tensor ((L.pow n).tensor M)).sheaf) =
    eulerCharacteristic (f ≫ p) r
      (((L.pullback f).pow n).tensor ((A.pullback f).tensor (M.pullback f))).sheaf :=
  eulerCharacteristic_iso (f ≫ p) (pullbackCartierMiddleIso f A L M n) r
theorem fwdDiff_eulerCharacteristic_left_pow_eq_zero [IsNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (L M : LineBundle X) (r : ℕ)
    (hdim : topologicalKrullDim X ≤ 0) :
    fwdDiff (1 : ℕ) (fun n => eulerCharacteristic p r ((L.pow n).tensor M).sheaf) = 0 := by
  have he (n : ℕ) : eulerCharacteristic p r ((L.pow n).tensor M).sheaf =
      eulerCharacteristic p r M.sheaf := by
    obtain ⟨e⟩ := lineBundle_trivial_of_dim_le_zero hdim (L.pow n)
    exact eulerCharacteristic_iso p
      (moduleTensorIso e (Iso.refl M.sheaf) ≪≫ moduleTensorUnit M.sheaf) r
  funext n
  simp only [fwdDiff, he, sub_self, Pi.zero_apply]
end
end PiExponent.NumericalAmpleness
end OAI
end

-- === MOD 612: OAI.NumberTheory.PiExponent.Ampleness.NakaiStationarity ===
section
namespace OAI
namespace PiExponent.NumericalAmpleness
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Filter
open PiExponentSeshadri.Geometry
open PiExponent.SectionZeroIdeal
variable {X Y : Scheme.{0}}
theorem eventual_closed_cartierMiddle_cohomology_zero
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (f : Y ⟶ X) [IsClosedImmersion f] (A L M : LineBundle X)
    (hL : (L.pullback f).IsAmple) :
    ∃ N, ∀ n, N ≤ n → ∀ q, 0 < q → ∀ z : cohomology
      ((Scheme.Modules.pushforward f).obj
        ((Scheme.Modules.pullback f).obj (A.tensor ((L.pow n).tensor M)).sheaf)) q, z = 0 := by
  let T := (A.pullback f).tensor (M.pullback f)
  let := PiExponent.GeometrySupport.LineBundleCoherent.lineBundle_isFinitePresentation T
  obtain ⟨N,hN⟩ := GeometrySupport.NoetherianAmpleSerreVanishing.ample_serre_tensor_vanishing
    (f ≫ p) (L.pullback f) hL T.sheaf
  refine ⟨N,fun n hn q hq => ?_⟩
  apply (ClosedImmersionSerreTransfer.ext_zero_iff f
    ((Scheme.Modules.pullback f).obj (A.tensor ((L.pow n).tensor M)).sheaf) q).mp
  let e := pullbackCartierMiddleIso f A L M n ≪≫
    moduleTensorComm ((L.pullback f).pow n).sheaf T.sheaf
  exact GeometrySupport.SerrePowerDescent.ext_zero_of_iso e.symm q (hN n hn q hq)
theorem eventual_mixedPower_cohomology_stationary
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (L B M : LineBundle X)
    (s : GlobalSections X (L.tensor B).sheaf) (t : GlobalSections X B.sheaf)
    [Mono s] [Mono t]
    (hD : (L.pullback (zeroIdeal (L.tensor B) s).subschemeι).IsAmple)
    (hE : (L.pullback (zeroIdeal B t).subschemeι).IsAmple)
    (q : ℕ) (hq : 0 < q) :
    ∃ N, ∀ n, N ≤ n →
      cohomologyDimension p ((L.pow n).tensor M).sheaf (q+1) =
        cohomologyDimension p ((L.pow N).tensor M).sheaf (q+1) := by
  obtain ⟨D,hDN⟩ := eventual_closed_cartierMiddle_cohomology_zero p
    (zeroIdeal (L.tensor B) s).subschemeι (L.tensor B) L M hD
  obtain ⟨E,hEN⟩ := eventual_closed_cartierMiddle_cohomology_zero p
    (zeroIdeal B t).subschemeι B L M hE
  let N := max D E
  have hstep (n : ℕ) (hn : N ≤ n) :
      cohomologyDimension p ((L.pow n).tensor M).sheaf (q+1) =
        cohomologyDimension p ((L.pow (n+1)).tensor M).sheaf (q+1) := by
    have hnD : D ≤ n := (le_max_left D E).trans hn
    have hnE : E ≤ n+1 := (le_max_right D E).trans (hn.trans (Nat.le_succ n))
    have hleft := cohomologyDimension_eq_of_quotient_vanishing p
      (CartierEulerPair.leftComplex p L B M s n)
      (CartierEulerPair.left_shortExact p L B M s n) q
      (hDN n hnD q hq) (hDN n hnD (q+1) (by omega))
    have hright := cohomologyDimension_eq_of_quotient_vanishing p
      (CartierEulerPair.rightComplex p L B M t n)
      (CartierEulerPair.right_shortExact p L B M t n) q
      (hEN (n+1) hnE q hq) (hEN (n+1) hnE (q+1) (by omega))
    exact hleft.trans hright.symm
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  induction j with
  | zero => simp
  | succ j ih =>
    exact (hstep (N+j) (by omega)).symm.trans (ih (by omega))
theorem eventually_nonzero_mixedPower_sections_of_growth
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (L B M : LineBundle X)
    (s : GlobalSections X (L.tensor B).sheaf) (t : GlobalSections X B.sheaf)
    [Mono s] [Mono t]
    (hD : (L.pullback (zeroIdeal (L.tensor B) s).subschemeι).IsAmple)
    (hE : (L.pullback (zeroIdeal B t).subschemeι).IsAmple)
    (d : ℕ) (hd : 1 ≤ d)
    (hgrowth : Tendsto (fun n => eulerCharacteristic p d ((L.pow n).tensor M).sheaf) atTop atTop) :
    ∀ᶠ n in atTop, ∃ s : GlobalSections X ((L.pow n).tensor M).sheaf, s ≠ 0 := by
  apply eventually_nonzero_globalSection_of_eventually_stationary p
    (fun n => ((L.pow n).tensor M).sheaf) d hd hgrowth
  intro j hj hjd
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  exact eventual_mixedPower_cohomology_stationary p L B M s t hD hE q (by omega)
end
end PiExponent.NumericalAmpleness
end OAI
end

-- === MOD 613: OAI.NumberTheory.PiExponent.Cohomology.EulerRegularTwists ===
section
namespace OAI
namespace PiExponent.NumericalAmpleness
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry
variable {X : Scheme.{0}}
theorem exists_common_tensor_generators [IsNoetherian X]
    (H L : LineBundle X) (hH : H.IsAmple) :
    ∃ n : ℕ, ∃ G : (H.pow n).sheaf.GeneratingSections, G.IsFiniteType ∧
      ∃ G' : (L.tensor (H.pow n)).sheaf.GeneratingSections, G'.IsFiniteType := by
  let : L.sheaf.IsFinitePresentation :=
    PiExponent.GeometrySupport.LineBundleCoherent.lineBundle_isFinitePresentation L
  obtain ⟨N, hN⟩ := PiExponent.AmpleGlobalGeneration.ample_eventual_power_global_generators H hH
  obtain ⟨N', hN'⟩ := PiExponent.AmpleGlobalGeneration.ample_eventual_global_generators H hH L.sheaf
  let n := max N N'
  obtain ⟨G, hG⟩ := hN n (le_max_left _ _)
  obtain ⟨G', hG'⟩ := hN' n (le_max_right _ _)
  exact ⟨n, G, hG,
    SheafOfModules.GeneratingSections.equivOfIso (moduleTwistPowerIso H L.sheaf n) G',
    ⟨hG'.finite⟩⟩
end
end PiExponent.NumericalAmpleness
end OAI
end

-- === MOD 614: OAI.NumberTheory.PiExponent.Geometry.ProjectiveSpaceFinite ===
section
namespace OAI
namespace PiExponent.ProjectiveSpaceFinite
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Projective
open ProjectiveO1 CohomologyFiniteness
noncomputable local instance {σ R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
variable {X : Scheme.{0}}
theorem projectiveSpace_cohomology_finite (r : ℕ)
    (M : (projectiveSpace ℂ (Fin (r+1))).Modules) [M.IsFinitePresentation] (q : ℕ) :
    CohomologyFinite (polynomialProjectiveProjection ℂ (Fin (r+1))) M q := by
  have hid : sectionsMorphism
      (X := projectiveSpace ℂ (Fin (r+1))) (K := ℂ) (σ := Fin (r+1))
      (M := (lineBundle (R := ℂ) (σ := Fin (r+1))).sheaf)
      (baseScalars (polynomialProjectiveProjection ℂ (Fin (r+1))))
      (coordinateSection (R := ℂ) (σ := Fin (r+1))) coordinateSection_cover =
      (Iso.refl (projectiveSpace ℂ (Fin (r+1)))).hom := by
    change sectionsMorphism
      (M := (lineBundle (R := ℂ) (σ := Fin (r+1))).sheaf)
      (baseScalars (polynomialProjectiveProjection ℂ (Fin (r+1))))
      (coordinateSection (R := ℂ) (σ := Fin (r+1)))
      (coordinateSection_cover (R := ℂ) (σ := Fin (r+1))) =
        𝟙 (projectiveSpace ℂ (Fin (r+1)))
    exact coordinate_sectionsMorphism_identity (R := ℂ) (σ := Fin (r+1))
  exact coordinateBundle_finite (X := projectiveSpace ℂ (Fin (r+1)))
    (polynomialProjectiveProjection ℂ (Fin (r+1)))
    (lineBundle (R := ℂ) (σ := Fin (r+1))) (r+1) (Nat.succ_pos r)
    (coordinateSection (R := ℂ) (σ := Fin (r+1)))
    (coordinateSection_cover (R := ℂ) (σ := Fin (r+1)))
    (Iso.refl (projectiveSpace ℂ (Fin (r+1)))) hid M q
theorem projectiveEmbedding_cohomology_finite (r : ℕ)
    (i : X ⟶ projectiveSpace ℂ (Fin (r+1))) [IsClosedImmersion i]
    (M : X.Modules) [M.IsFinitePresentation] (q : ℕ) :
    letI := Module.compHom (cohomology M q)
      (baseScalars (i ≫ polynomialProjectiveProjection ℂ (Fin (r+1))))
    FiniteDimensional ℂ (cohomology M q) := by
  exact finiteDimensional (i ≫ polynomialProjectiveProjection ℂ (Fin (r+1))) M q
    (closedPushforward_finite i (polynomialProjectiveProjection ℂ (Fin (r+1))) M q
      (projectiveSpace_cohomology_finite r ((Scheme.Modules.pushforward i).obj M) q))
theorem projectiveOver_cohomology_finite (p : X ⟶ Spec (CommRingCat.of ℂ)) (r : ℕ)
    (i : X ⟶ projectiveSpace ℂ (Fin (r+1))) [IsClosedImmersion i]
    (hi : i ≫ polynomialProjectiveProjection ℂ (Fin (r+1)) = p)
    (M : X.Modules) [M.IsFinitePresentation] (q : ℕ) :
    letI := Module.compHom (cohomology M q) (baseScalars p)
    FiniteDimensional ℂ (cohomology M q) := by
  subst p
  exact projectiveEmbedding_cohomology_finite r i M q
end
end PiExponent.ProjectiveSpaceFinite
end OAI
end

-- === MOD 615: OAI.NumberTheory.PiExponent.Ampleness.NakaiEffectivity ===
section
namespace OAI
namespace PiExponent.NumericalAmpleness
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Filter
open PiExponentSeshadri.Geometry
open PiExponent.SectionZeroIdeal
variable {X : Scheme.{0}}
theorem exists_nonzero_power_section_of_euler_growth
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H L : LineBundle X) (hH : H.IsAmple) (d : ℕ)
    (hdim : topologicalKrullDim X ≤ d+1)
    (hlower : ∀ I : X.IdealSheafData, topologicalKrullDim I.subscheme ≤ d →
      (L.pullback I.subschemeι).IsAmple)
    (hgrowth : Tendsto (fun n => eulerCharacteristic p (d+1) (L.pow n).sheaf) atTop atTop) :
    ∃ a : ℕ, 0 < a ∧ ∃ s : GlobalSections X (L.pow a).sheaf, s ≠ 0 := by
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  let : IsNoetherian X := {}
  obtain ⟨b,G,hG,G',hG'⟩ := exists_common_tensor_generators H L hH
  let := hG
  let := hG'
  let B := H.pow b
  obtain ⟨k,u,hu⟩ := GeneratorsSectionCover.exists_fin_section_cover B G
  obtain ⟨k',v,hv⟩ := GeneratorsSectionCover.exists_fin_section_cover (L.tensor B) G'
  obtain ⟨s,hs⟩ := exists_mono_section_of_finite_cover p (L.tensor B) v hv
  obtain ⟨t,ht⟩ := exists_mono_section_of_finite_cover p B u hu
  let := hs
  let := ht
  have hD := hlower (zeroIdeal (L.tensor B) s)
    (regular_sectionZero_dimension_le (L.tensor B) s d hdim)
  have hE := hlower (zeroIdeal B t) (regular_sectionZero_dimension_le B t d hdim)
  have heuler (n : ℕ) : eulerCharacteristic p (d+1) ((L.pow n).tensor (H.pow 0)).sheaf =
      eulerCharacteristic p (d+1) (L.pow n).sheaf :=
    eulerCharacteristic_iso p (moduleTensorRightUnit (L.pow n).sheaf) (d+1)
  have hgrowth' : Tendsto
      (fun n => eulerCharacteristic p (d+1) ((L.pow n).tensor (H.pow 0)).sheaf) atTop atTop := by
    simpa only [heuler] using hgrowth
  have hsections := eventually_nonzero_mixedPower_sections_of_growth p L B (H.pow 0)
    s t hD hE (d+1) (by omega) hgrowth'
  obtain ⟨N,hN⟩ := eventually_atTop.mp hsections
  obtain ⟨σ,hσ⟩ := hN (N+1) (by omega)
  let e := moduleTensorRightUnit (L.pow (N+1)).sheaf
  refine ⟨N+1,by omega,σ ≫ e.hom,?_⟩
  intro hz
  apply hσ
  apply (cancel_mono e.hom).mp
  exact hz.trans (zero_comp (C := X.Modules) (f := e.hom)).symm
theorem exists_power_section_cover_of_euler_growth [IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (r : ℕ) (i : X ⟶ ProjectiveO1.projectiveSpace ℂ (Fin (r+1))) [IsClosedImmersion i]
    (hi : i ≫ PiExponent.polynomialProjectiveProjection ℂ (Fin (r+1)) = p)
    (H L : LineBundle X) (hH : H.IsAmple) (d : ℕ)
    (hdim : topologicalKrullDim X ≤ d+1)
    (hlower : ∀ I : X.IdealSheafData, topologicalKrullDim I.subscheme ≤ d →
      (L.pullback I.subschemeι).IsAmple)
    (hgrowth : Tendsto (fun n => eulerCharacteristic p (d+1) (L.pow n).sheaf) atTop atTop) :
    ∃ a : ℕ, 0 < a ∧ ∃ k : ℕ, ∃ s : Fin k → GlobalSections X (L.pow a).sheaf,
      (⨆ j, sectionOpen X (s j)) = ⊤ := by
  obtain ⟨a,ha,s,hs⟩ := exists_nonzero_power_section_of_euler_growth p H L hH d hdim hlower hgrowth
  let A := L.pow a
  let := A.mono_section s hs
  let j := (zeroIdeal A s).subschemeι
  have hL := hlower (zeroIdeal A s) (regular_sectionZero_dimension_le A s d hdim)
  have hA : (A.pullback j).IsAmple :=
    PiExponent.AmpleIso.isAmple_of_sheaf_iso ((L.pullback j).pow a) (A.pullback j)
      (PiExponentSeshadri.PullbackTensor.powIso j L a).symm (hL.pow a ha)
  have hfinite (n : ℕ) : letI := Module.compHom (cohomology (A.pow n).sheaf 1) (baseScalars p)
      FiniteDimensional ℂ (cohomology (A.pow n).sheaf 1) := by
    let := PiExponent.GeometrySupport.LineBundleCoherent.lineBundle_isFinitePresentation (A.pow n)
    exact ProjectiveSpaceFinite.projectiveOver_cohomology_finite p r i hi (A.pow n).sheaf 1
  obtain ⟨N,hN⟩ := eventual_power_section_cover_of_ample_zeroDivisor p A s hfinite hA
  obtain ⟨k,t,ht⟩ := hN N le_rfl
  let e := linePowerMul L a (N+1)
  refine ⟨a*(N+1),Nat.mul_pos ha (by omega),k,fun z => t z ≫ e.hom,?_⟩
  exact (iSup_congr fun j =>
    PiExponent.AmpleIso.sectionOpen_postcomp_iso (t j) e).trans ht
end
end PiExponent.NumericalAmpleness
end OAI
end

-- === MOD 616: OAI.NumberTheory.PiExponent.Approximation.ConstantPullbackDegree ===
section
namespace OAI
namespace PiExponent.ConstantPullbackDegree
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
variable {X Y : Scheme.{0}}
public def pullbackFrame_of_range_subset (K : LineBundle Y) (g : X ⟶ Y)
    (U : Y.Opens) (h : Set.range g ⊆ (U : Set Y))
    (e : K.sheaf.restrict U.ι ≅ structureSheaf U.toScheme) :
    (K.pullback g).sheaf ≅ structureSheaf X := by
  have hr : Set.range g ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    exact h
  let l := IsOpenImmersion.lift U.ι g hr
  have hl : l ≫ U.ι = g := IsOpenImmersion.lift_fac U.ι g hr
  exact (Scheme.Modules.pullbackCongr hl.symm).app K.sheaf ≪≫
    ((Scheme.Modules.pullbackComp l U.ι).app K.sheaf).symm ≪≫
      (Scheme.Modules.pullback l).mapIso ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app
        K.sheaf).symm ≪≫ (Scheme.Modules.pullback l).mapIso e ≪≫ pullbackUnitIso l
public def constantPullbackIso (K : LineBundle Y) (g : X ⟶ Y) (y : Y)
    (hg : Set.range g ⊆ ({y} : Set Y)) :
    (K.pullback g).sheaf ≅ structureSheaf X := by
  apply Classical.choice
  obtain ⟨U, hy, ⟨e⟩⟩ := K.locallyRankOne y
  refine ⟨pullbackFrame_of_range_subset K g U ?_ e⟩
  intro z hz
  have hz' : z = y := hg hz
  exact hz'.symm ▸ hy
theorem euler_difference_eq_zero (p : X ⟶ Spec (CommRingCat.of ℂ))
    (K : LineBundle Y) (g : X ⟶ Y) (y : Y)
    (hg : Set.range g ⊆ ({y} : Set Y)) (d : ℕ) :
    eulerCharacteristic p d (K.pullback g).sheaf -
      eulerCharacteristic p d (structureSheaf X) = 0 := by
  rw [eulerCharacteristic_iso p (constantPullbackIso K g y hg) d]
  exact sub_self _
theorem euler_difference_eq_zero_of_constant (p : X ⟶ Spec (CommRingCat.of ℂ))
    (K : LineBundle Y) (g : X ⟶ Y) (y : Y)
    (hg : ∀ x, g x = y) (d : ℕ) :
    eulerCharacteristic p d (K.pullback g).sheaf -
      eulerCharacteristic p d (structureSheaf X) = 0 :=
  euler_difference_eq_zero p K g y (by rintro z ⟨x,rfl⟩; exact hg x) d
theorem curveDegree_eq_zero_of_contracted
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (K : LineBundle Y)
    (g : X ⟶ Y) (C : NumericalAmpleness.IntegralCurve X) (y : Y)
    (hg : Set.range (C.embedding ≫ g) ⊆ ({y} : Set Y)) :
    NumericalAmpleness.curveDegree p (K.pullback g) C = 0 := by
  have he := eulerCharacteristic_iso (C.embedding ≫ p)
    ((Scheme.Modules.pullbackComp C.embedding g).app K.sheaf) 1
  simp only [CategoryTheory.Functor.comp_obj] at he
  unfold NumericalAmpleness.curveDegree
  change eulerCharacteristic (C.embedding ≫ p) 1
      ((Scheme.Modules.pullback C.embedding).obj ((Scheme.Modules.pullback g).obj K.sheaf)) -
    eulerCharacteristic (C.embedding ≫ p) 1 (structureSheaf C.scheme) = 0
  rw [he]
  exact euler_difference_eq_zero (C.embedding ≫ p) K (C.embedding ≫ g) y hg 1
end
end PiExponent.ConstantPullbackDegree
end OAI
end

-- === MOD 617: OAI.NumberTheory.PiExponent.LocalAlgebra.FiniteFromClosedFibers ===
section
namespace OAI
noncomputable section
namespace PiExponent.NumericalAmpleness
open CategoryTheory AlgebraicGeometry TopologicalSpace Set
universe u
theorem isFinite_of_proper_finite_closed_fibers {X Y : Scheme.{u}}
    (f : X ⟶ Y) [IsProper f] [JacobsonSpace Y]
    (hfinite : ∀ y : Y, IsClosed ({y} : Set Y) → (f ⁻¹' {y}).Finite) : IsFinite f := by
  have htop : f.quasiFiniteLocus = ⊤ := by
    apply top_unique
    intro x _
    by_contra hx
    have hclosed : IsClosed (f '' ((f.quasiFiniteLocus : Set X)ᶜ)) :=
      f.isClosedMap _ f.quasiFiniteLocus.isOpen.isClosed_compl
    obtain ⟨y, ⟨z, hz, hzy⟩, hy⟩ :=
      nonempty_inter_closedPoints (Z := f '' ((f.quasiFiniteLocus : Set X)ᶜ))
        ⟨f x, x, hx, rfl⟩ hclosed.isLocallyClosed
    have hfin : (f ⁻¹' {f z}).Finite := by rw [hzy]; exact hfinite y hy
    let : Finite (f.fiber (f z)) := (f.fiberHomeo (f z)).finite_iff.mpr hfin
    have hq : f.QuasiFiniteAt z :=
      Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mpr (isOpen_discrete _)
    exact hz hq
  let : LocallyQuasiFinite f := (Scheme.Hom.quasiFiniteLocus_eq_top_iff f).mp htop
  exact IsFinite.of_isProper_of_locallyQuasiFinite f
end PiExponent.NumericalAmpleness
end
end OAI
end

-- === MOD 618: OAI.NumberTheory.PiExponent.Geometry.FiniteOfNoContractedCurves ===
section
namespace OAI
noncomputable section
namespace PiExponent.NumericalAmpleness
open CategoryTheory AlgebraicGeometry TopologicalSpace Set
private theorem positive_dimension_eq_nat {D : WithBot ℕ∞} (d : ℕ)
    (hD : D ≤ d) (hpos : 0 < D) : ∃ n : ℕ, D = n ∧ 0 < n := by
  have hbot : D ≠ ⊥ := by
    intro h
    rw [h] at hpos
    exact not_lt_bot hpos
  obtain ⟨e, rfl⟩ := WithBot.ne_bot_iff_exists.mp hbot
  have he : e ≤ (d : ℕ∞) := by exact_mod_cast hD
  have hetop : e ≠ ⊤ := ne_of_lt (he.trans_lt (by simp))
  obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp hetop
  exact ⟨n, rfl, by exact_mod_cast hpos⟩
public def integralCurveFromClosedFiber {X Y : Scheme.{0}} (f : X ⟶ Y) (y : Y)
    (hy : IsClosed ({y} : Set Y)) (C : IntegralCurve (f.fiber y)) : IntegralCurve X := by
  let : IsClosedImmersion (Y.fromSpecResidueField y) :=
    isClosed_singleton_iff_isClosedImmersion.mp hy
  let : IsClosedImmersion (f.fiberι y) := by
    unfold Scheme.Hom.fiberι
    let : MorphismProperty.IsStableUnderBaseChange (@IsClosedImmersion.{0}) :=
      IsClosedImmersion.isStableUnderBaseChange
    exact MorphismProperty.of_isPullback (P := @IsClosedImmersion.{0})
      (IsPullback.of_hasPullback f (Y.fromSpecResidueField y)).flip
      (show IsClosedImmersion (Y.fromSpecResidueField y) from inferInstance)
  exact {
    scheme := C.scheme
    embedding := C.embedding ≫ f.fiberι y
    closedImmersion := inferInstance
    integral := C.integral
    dimension := C.dimension }
theorem finite_closed_fiber_of_no_integralCurve {X Y : Scheme.{0}}
    (f : X ⟶ Y) [IsProper f] (d : ℕ) (hdim : topologicalKrullDim X ≤ d)
    (y : Y) (hno : IsEmpty (IntegralCurve (f.fiber y))) : (f ⁻¹' {y}).Finite := by
  have hbound : topologicalKrullDim (f.fiber y) ≤ d :=
    (f.fiberι y).isEmbedding.topologicalKrullDim_le.trans hdim
  have hzero : topologicalKrullDim (f.fiber y) ≤ 0 := by
    by_contra h
    obtain ⟨n, hn, hpos⟩ := positive_dimension_eq_nat d hbound (lt_of_not_ge h)
    obtain ⟨C⟩ := nonempty_integralCurve_of_dimension_pos (f.fiber y) n hn hpos
    exact hno.false C
  let : IsLocallyNoetherian (f.fiber y) := by
    unfold Scheme.Hom.fiber
    infer_instance
  let : IsLocallyArtinian (f.fiber y) := IsLocallyArtinian.of_topologicalKrullDim_le_zero hzero
  let : Finite (f.fiber y) := finite_of_compact_of_discrete
  exact (f.fiberHomeo y).finite_iff.mp inferInstance
theorem isFinite_of_no_contracted_integralCurves {X Y : Scheme.{0}}
    (f : X ⟶ Y) [IsProper f] [JacobsonSpace Y]
    (d : ℕ) (hdim : topologicalKrullDim X ≤ d)
    (hno : ∀ (C : IntegralCurve X) (y : Y) (_hy : IsClosed ({y} : Set Y))
      (j : C.scheme ⟶ f.fiber y), j ≫ f.fiberι y = C.embedding → False) : IsFinite f := by
  apply isFinite_of_proper_finite_closed_fibers f
  intro y hy
  apply finite_closed_fiber_of_no_integralCurve f d hdim y
  refine ⟨fun C => ?_⟩
  exact hno (integralCurveFromClosedFiber f y hy C) y hy C.embedding rfl
end PiExponent.NumericalAmpleness
end
end OAI
end

-- === MOD 619: OAI.NumberTheory.PiExponent.Ampleness.NakaiAmpleFromSections ===
section
namespace OAI
namespace PiExponent.NumericalAmpleness
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Projective PiExponentSeshadri.Frames
noncomputable local instance {σ R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
variable {X : Scheme.{0}}
theorem curveDegree_eq_zero_of_sectionsMorphism_contracted
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (L : LineBundle X)
    (k : ℕ) (s : Fin k → GlobalSections X L.sheaf)
    (hs : (⨆ z, sectionOpen X (s z)) = ⊤)
    (C : IntegralCurve X)
    (y : ProjectiveO1.projectiveSpace ℂ (Fin k))
    (hconstant : ∀ c : C.scheme, sectionsMorphism (baseScalars p) s hs (C.embedding c) = y) :
    curveDegree p L C = 0 := by
  classical
  obtain ⟨c⟩ : Nonempty C.scheme := inferInstance
  have hc : C.embedding c ∈ ⨆ z, sectionOpen X (s z) := by rw [hs]; trivial
  obtain ⟨z,hz⟩ := Opens.mem_iSup.mp hc
  have hpre : sectionsMorphism (baseScalars p) s hs ⁻¹ᵁ
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin k) ℂ) (MvPolynomial.X z) =
      sectionOpen X (s z) := sectionsMorphism_preimage (baseScalars p) s hs z
  have hy : y ∈ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin k) ℂ)
      (MvPolynomial.X z) := by
    rw [← hpre] at hz
    change sectionsMorphism (baseScalars p) s hs (C.embedding c) ∈
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin k) ℂ) (MvPolynomial.X z) at hz
    rwa [hconstant c] at hz
  have hrange : Set.range C.embedding ⊆ (sectionOpen X (s z) : Set X) := by
    rintro x ⟨c',rfl⟩
    rw [← hpre]
    change sectionsMorphism (baseScalars p) s hs (C.embedding c') ∈
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin k) ℂ) (MvPolynomial.X z)
    rwa [hconstant c']
  let e := ConstantPullbackDegree.pullbackFrame_of_range_subset L C.embedding
    (sectionOpen X (s z)) hrange (sectionFrame (s z))
  change eulerCharacteristic (C.embedding ≫ p) 1 (L.pullback C.embedding).sheaf -
    eulerCharacteristic (C.embedding ≫ p) 1 (structureSheaf C.scheme) = 0
  rw [eulerCharacteristic_iso (C.embedding ≫ p) e 1]
  exact sub_self _
theorem isAmple_of_section_cover_of_curveDegree_pos [IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (L : LineBundle X) (d : ℕ) (hdim : topologicalKrullDim X ≤ d)
    (k : ℕ) (s : Fin k → GlobalSections X L.sheaf)
    (hs : (⨆ z, sectionOpen X (s z)) = ⊤)
    (hpositive : ∀ C : IntegralCurve X, 0 < curveDegree p L C) : L.IsAmple := by
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  let : IsProper (X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (baseScalars p))) := by
    change IsProper (X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
      (p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom)))
    rw [toSpec_scalarMap p]
    infer_instance
  let f : X ⟶ ProjectiveO1.projectiveSpace ℂ (Fin k) :=
    sectionsMorphism (baseScalars p) s hs
  let : IsProper f := sectionsMorphism_proper (baseScalars p) s hs
  let : JacobsonSpace (ProjectiveO1.projectiveSpace ℂ (Fin k)) :=
    LocallyOfFiniteType.jacobsonSpace (polynomialProjectiveProjection ℂ (Fin k))
  let : IsFinite f := isFinite_of_no_contracted_integralCurves f d hdim (by
    intro C y hy j hj
    have hconstant (c : C.scheme) : f (C.embedding c) = y := by
      have hc : f.fiberι y (j c) ∈ Set.range (f.fiberι y) := ⟨j c,rfl⟩
      rw [f.range_fiberι] at hc
      change f (f.fiberι y (j c)) = y at hc
      have he := congrArg (fun g : C.scheme ⟶ X => g c) hj
      simpa only [Scheme.Hom.comp_apply] using he ▸ hc
    have hz := curveDegree_eq_zero_of_sectionsMorphism_contracted p L k s hs C y hconstant
    have hp := hpositive C
    omega)
  apply L.ample_of_affine_section_cover s hs
  intro z
  change IsAffineOpen (PiExponentSeshadri.SectionOpens.isoOpen (s z))
  exact (sectionsMorphism_preimage (baseScalars p) s hs z) ▸
    (standardChart_isAffineOpen (R := ℂ) z).preimage f
end
end PiExponent.NumericalAmpleness
end OAI
end

-- === MOD 620: OAI.NumberTheory.PiExponent.Cohomology.EulerDifferencePolynomial ===
section
namespace OAI
namespace PiExponent.NumericalAmpleness
open Filter Finset Function
open scoped Topology BigOperators
theorem forwardDifference_eq_zero_of_le {G : Type*} [AddCommGroup G]
    (f : ℕ → G) (d : ℕ) (hzero : (fwdDiff (1 : ℕ))^[d] f = 0)
    (k : ℕ) (hk : d ≤ k) : (fwdDiff (1 : ℕ))^[k] f = 0 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm d r, Function.iterate_add_apply, hzero]
  ext n
  simp [fwdDiff_iter_eq_sum_shift]
theorem newton_sum_of_forwardDifference_eq_zero {G : Type*} [AddCommGroup G]
    (f : ℕ → G) (d : ℕ) (hzero : (fwdDiff (1 : ℕ))^[d+1] f = 0) (n : ℕ) :
    f n = ∑ k ∈ Finset.range (d+1), n.choose k • (fwdDiff (1 : ℕ))^[k] f 0 := by
  have hNewton : f n = ∑ k ∈ Finset.range (n+1),
      n.choose k • (fwdDiff (1 : ℕ))^[k] f 0 := by
    simpa using shift_eq_sum_fwdDiff_iter (1 : ℕ) f n 0
  rw [hNewton]
  by_cases hnd : n ≤ d
  · apply Finset.sum_subset (Finset.range_mono (by omega : n+1 ≤ d+1))
    intro k hk hkn
    have hnk : n < k := by simp only [Finset.mem_range] at hkn; omega
    rw [Nat.choose_eq_zero_of_lt hnk, zero_smul]
  · symm
    apply Finset.sum_subset (Finset.range_mono (by omega : d+1 ≤ n+1))
    intro k hk hkd
    have hdk : d+1 ≤ k := by simp only [Finset.mem_range] at hkd; omega
    rw [forwardDifference_eq_zero_of_le f (d+1) hzero k hdk]
    simp
theorem integer_newton_sum_of_forwardDifference_eq_zero
    (f : ℕ → ℤ) (d : ℕ) (hzero : (fwdDiff (1 : ℕ))^[d+1] f = 0) (n : ℕ) :
    f n = ∑ k ∈ Finset.range (d+1),
      (n.choose k : ℤ) * (fwdDiff (1 : ℕ))^[k] f 0 := by
  simpa only [nsmul_eq_mul] using newton_sum_of_forwardDifference_eq_zero f d hzero n
theorem tendsto_choose_div_pow (k d : ℕ) (hkd : k ≤ d) :
    Tendsto (fun n : ℕ => (n.choose k : ℝ) / (n : ℝ)^d) atTop
      (𝓝 (if k = d then 1 / (d.factorial : ℝ) else 0)) := by
  have he := (isEquivalent_choose k).div
    (Asymptotics.IsEquivalent.refl (u := fun n : ℕ => (n : ℝ)^d) (l := atTop))
  apply he.symm.tendsto_nhds
  by_cases h : k = d
  · subst k
    simp only [ite_true]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    dsimp
    field_simp
  · simp only [h, ite_false]
    have ht := (tendsto_pow_div_pow_atTop_zero (𝕜 := ℝ) (lt_of_le_of_ne hkd h)).comp
      tendsto_natCast_atTop_atTop
    have ht' := ht.div_const (k.factorial : ℝ)
    change Tendsto (fun n : ℕ => (n : ℝ)^k / (k.factorial : ℝ) / (n : ℝ)^d) _ _
    convert ht' using 1
    · funext n
      simp only [Function.comp_apply]
      ring
    · simp
theorem tendsto_normalized_of_forwardDifference_eq_zero
    (f : ℕ → ℤ) (d : ℕ) (hzero : (fwdDiff (1 : ℕ))^[d+1] f = 0) :
    Tendsto (fun n : ℕ => (f n : ℝ) / (n : ℝ)^d) atTop
      (𝓝 ((((fwdDiff (1 : ℕ))^[d] f 0 : ℤ) : ℝ) / (d.factorial : ℝ))) := by
  have hterm (k : ℕ) (hk : k ∈ Finset.range (d+1)) :=
    (tendsto_choose_div_pow k d (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hk)).mul_const
      (((fwdDiff (1 : ℕ))^[k] f 0 : ℤ) : ℝ)
  have hs := tendsto_finsetSum (Finset.range (d+1)) hterm
  have hreal (n : ℕ) : (f n : ℝ) = ∑ k ∈ Finset.range (d+1),
      (n.choose k : ℝ) * (((fwdDiff (1 : ℕ))^[k] f 0 : ℤ) : ℝ) := by
    exact_mod_cast integer_newton_sum_of_forwardDifference_eq_zero f d hzero n
  convert hs using 1
  · funext n
    rw [hreal, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    ring
  · congr 1
    rw [Finset.sum_eq_single d]
    · simp only [ite_true]
      ring
    · intro k hk hkd
      simp [hkd]
    · simp
theorem tendsto_atTop_of_forwardDifference_eq_zero
    (f : ℕ → ℤ) (d : ℕ) (hd : 0 < d)
    (hzero : (fwdDiff (1 : ℕ))^[d+1] f = 0)
    (hpositive : 0 < (fwdDiff (1 : ℕ))^[d] f 0) :
    Tendsto f atTop atTop := by
  have hlead : (0 : ℝ) <
      (((fwdDiff (1 : ℕ))^[d] f 0 : ℤ) : ℝ) / (d.factorial : ℝ) :=
    div_pos (by exact_mod_cast hpositive) (by exact_mod_cast Nat.factorial_pos d)
  have hpow : Tendsto (fun n : ℕ => (n : ℝ)^d) atTop atTop :=
    (tendsto_pow_atTop (Nat.ne_of_gt hd)).comp tendsto_natCast_atTop_atTop
  have ht := (tendsto_normalized_of_forwardDifference_eq_zero f d hzero).pos_mul_atTop
    hlead hpow
  apply (tendsto_intCast_atTop_iff (R := ℝ)).mp
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (n : ℝ)^d ≠ 0 := pow_ne_zero _ (by exact_mod_cast Nat.ne_of_gt hn)
  exact div_mul_cancel₀ _ hn'
end PiExponent.NumericalAmpleness
end OAI
end

-- === MOD 621: OAI.NumberTheory.PiExponent.Cohomology.ProjectiveEmbeddingCohomologyBound ===
section
namespace OAI
namespace PiExponent.NumericalAmpleness
noncomputable section
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry PiExponentSeshadri.Projective
open PiExponent.ProjectiveO1
theorem projectiveSpace_cohomology_eq_zero (r : ℕ)
    (M : (projectiveSpace ℂ (Fin (r+1))).Modules) [M.IsQuasicoherent]
    (q : ℕ) (hq : r+1 ≤ q) (z : cohomology M q) : z = 0 := by
  exact PiExponent.SerreVanishing.ext_eq_zero_of_affine_cover (r+1) (by omega)
    (coordinateOpen (R := ℂ) (σ := Fin (r+1)))
    (fun j => standardChart_isAffineOpen j) standardChart_cover M q hq z
theorem cohomology_eq_zero_of_projective_embedding {X : Scheme.{0}} (r : ℕ)
    (i : X ⟶ projectiveSpace ℂ (Fin (r+1))) [IsClosedImmersion i]
    (M : X.Modules) [M.IsFinitePresentation] (q : ℕ) (hq : r+1 ≤ q)
    (z : cohomology M q) : z = 0 := by
  let N := (Scheme.Modules.pushforward i).obj M
  let : N.IsFinitePresentation := PiExponentSeshadri.ClosedPushforward.pushforward_isFinitePresentation i M
  let : N.IsQuasicoherent :=
    (SheafOfModules.IsFinitePresentation.exists_quasicoherentData N).choose.isQuasicoherent
  let e := PiExponent.ClosedImmersionSerreTransfer.closedCohomologyEquiv i M q
  apply e.injective
  exact (projectiveSpace_cohomology_eq_zero r N q hq (e z)).trans e.map_zero.symm
theorem lineBundle_cohomology_eq_zero_of_projective_embedding {X : Scheme.{0}} (r : ℕ)
    (i : X ⟶ projectiveSpace ℂ (Fin (r+1))) [IsClosedImmersion i]
    (L : LineBundle X) (q : ℕ) (hq : r+1 ≤ q) (z : cohomology L.sheaf q) : z = 0 := by
  let : L.sheaf.IsFinitePresentation :=
    PiExponent.GeometrySupport.LineBundleCoherent.lineBundle_isFinitePresentation L
  exact cohomology_eq_zero_of_projective_embedding r i L.sheaf q hq z
end
end PiExponent.NumericalAmpleness
end OAI
end

-- === MOD 622: OAI.NumberTheory.PiExponent.Cohomology.EulerCutoff ===
section
namespace OAI
namespace PiExponent.NumericalAmpleness
noncomputable section
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry PiExponentSeshadri.Projective
open PiExponent.ProjectiveO1
variable {X : Scheme.{0}}
theorem eulerCharacteristic_eq_of_le_of_cohomology_zero
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (M : X.Modules) (d e : ℕ) (hde : d ≤ e)
    (hzero : ∀ q : ℕ, d < q → ∀ z : cohomology M q, z = 0) :
    eulerCharacteristic p e M = eulerCharacteristic p d M := by
  induction e, hde using Nat.le_induction with
  | base => rfl
  | succ e hde ih =>
    calc
      eulerCharacteristic p (e+1) M = eulerCharacteristic p e M := by
        simpa only [Nat.add_sub_cancel] using
          eulerCharacteristic_eq_pred_of_cohomology_zero p M (e+1)
            (hzero (e+1) (by omega))
      _ = eulerCharacteristic p d M := ih
theorem eulerCharacteristic_projective_eq_dimension
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (r : ℕ)
    (i : X ⟶ projectiveSpace ℂ (Fin (r+1))) [IsClosedImmersion i]
    (hi : i ≫ polynomialProjectiveProjection ℂ (Fin (r+1)) = p)
    (H : LineBundle X) (hH : H.IsAmple) (M : LineBundle X)
    (d : ℕ) (hdim : topologicalKrullDim X ≤ d) :
    eulerCharacteristic p r M.sheaf = eulerCharacteristic p d M.sheaf := by
  let : IsProper p := by rw [← hi]; infer_instance
  rcases le_total d r with h | h
  · exact eulerCharacteristic_eq_of_le_of_cohomology_zero p M.sheaf d r h
      (lineBundle_cohomology_zero_of_dimension_le d p H hH M hdim)
  · symm
    apply eulerCharacteristic_eq_of_le_of_cohomology_zero p M.sheaf r d h
    intro q hq z
    exact lineBundle_cohomology_eq_zero_of_projective_embedding r i M q (by omega) z
end
end PiExponent.NumericalAmpleness
end OAI
end

-- === MOD 623: OAI.NumberTheory.PiExponent.Cohomology.EulerPolynomialInterpolation ===
section
namespace OAI
namespace PiExponent.NumericalAmpleness
noncomputable section
open scoped BigOperators
public def newtonPolynomial (f : ℕ → ℤ) (d : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range (d+1),
    Polynomial.C (((fwdDiff (1 : ℕ))^[k] f 0 : ℤ) : ℚ) *
      Polynomial.preHilbertPoly ℚ k k
theorem newtonPolynomial_natDegree_le (f : ℕ → ℤ) (d : ℕ) :
    (newtonPolynomial f d).natDegree ≤ d := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k hk
  apply (Polynomial.natDegree_mul_le).trans
  simpa only [Polynomial.natDegree_C, Polynomial.natDegree_preHilbertPoly, zero_add] using
    (show k ≤ d by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hk)
theorem newtonPolynomial_eval (f : ℕ → ℤ) (d : ℕ)
    (hzero : (fwdDiff (1 : ℕ))^[d+1] f = 0) (n : ℕ) :
    (newtonPolynomial f d).eval (n : ℚ) = (f n : ℚ) := by
  have h := integer_newton_sum_of_forwardDifference_eq_zero f d hzero n
  have hq : (f n : ℚ) = ∑ k ∈ Finset.range (d+1),
      (n.choose k : ℚ) * (((fwdDiff (1 : ℕ))^[k] f 0 : ℤ) : ℚ) := by
    exact_mod_cast h
  rw [hq]
  simp only [newtonPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
  apply Finset.sum_congr rfl
  intro k _
  rw [OAI.preHilbertPoly_eq_choose_add_sub_oai ℚ k (Nat.le_add_left k n)]
  simp only [Nat.add_sub_cancel]
  ring
end
end PiExponent.NumericalAmpleness
end OAI
end

-- === MOD 624: OAI.NumberTheory.PiExponent.Cohomology.EulerRegularSections ===
section
namespace OAI
namespace PiExponent.NumericalAmpleness
noncomputable section
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry
variable {X : Scheme.{0}}
theorem exists_mono_section_of_generators [IsNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (L : LineBundle X)
    (G : L.sheaf.GeneratingSections) [G.IsFiniteType] :
    ∃ s : GlobalSections X L.sheaf, Mono s := by
  obtain ⟨k, s, hs⟩ := PiExponent.GeneratorsSectionCover.exists_fin_section_cover L G
  exact exists_mono_section_of_finite_cover p L s hs
theorem exists_regular_twist_pair [IsNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (H L : LineBundle X) (hH : H.IsAmple) :
    ∃ B : LineBundle X, ∃ s : GlobalSections X (L.tensor B).sheaf,
      ∃ t : GlobalSections X B.sheaf, Mono s ∧ Mono t := by
  obtain ⟨n, G, hG, G', hG'⟩ := exists_common_tensor_generators H L hH
  let : G.IsFiniteType := hG
  let : G'.IsFiniteType := hG'
  obtain ⟨s, hs⟩ := exists_mono_section_of_generators p (L.tensor (H.pow n)) G'
  obtain ⟨t, ht⟩ := exists_mono_section_of_generators p (H.pow n) G
  exact ⟨H.pow n, s, t, hs, ht⟩
end
end PiExponent.NumericalAmpleness
end OAI
end

-- === MOD 625: OAI.NumberTheory.PiExponent.Cohomology.EulerPolynomialDegree ===
section
namespace OAI
namespace PiExponent.NumericalAmpleness
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Projective
open PiExponent.SectionZeroIdeal PiExponent.ProjectiveO1
lemma iterate_fwdDiff_sub {G : Type*} [AddCommGroup G] (f g : ℕ → G) (k : ℕ) :
    (fwdDiff (1 : ℕ))^[k] (f-g) = (fwdDiff (1 : ℕ))^[k] f - (fwdDiff (1 : ℕ))^[k] g := by
  simpa only [fwdDiff_aux.coe_fwdDiffₗ_pow] using
    map_sub (fwdDiff_aux.fwdDiffₗ ℕ G (1 : ℕ) ^ k) f g
private lemma difference_step {G : Type*} [AddCommGroup G] (f g h : ℕ → G) (k : ℕ)
    (hd : fwdDiff (1 : ℕ) f = g - fun n => h (n+1))
    (hg : (fwdDiff (1 : ℕ))^[k] g=0) (hh : (fwdDiff (1 : ℕ))^[k] h=0) :
    (fwdDiff (1 : ℕ))^[k+1] f=0 := by
  rw [Function.iterate_succ_apply, hd, iterate_fwdDiff_sub, hg]
  have hz : (fwdDiff (1 : ℕ))^[k] (fun n => h (n+1))=0 := by
    funext n
    rw [fwdDiff_iter_comp_add, hh]
    rfl
  rw [hz, sub_self]
theorem projective_line_cohomology_finite {X : Scheme.{0}}
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (r : ℕ)
    (i : X ⟶ projectiveSpace ℂ (Fin (r+1))) [IsClosedImmersion i]
    (hi : i ≫ polynomialProjectiveProjection ℂ (Fin (r+1)) = p)
    (L : LineBundle X) (q : ℕ) :
    letI := Module.compHom (cohomology L.sheaf q) (baseScalars p)
    FiniteDimensional ℂ (cohomology L.sheaf q) := by
  let : L.sheaf.IsFinitePresentation :=
    PiExponent.GeometrySupport.LineBundleCoherent.lineBundle_isFinitePresentation L
  exact PiExponent.ProjectiveSpaceFinite.projectiveOver_cohomology_finite p r i hi L.sheaf q
theorem euler_tensor_power_difference_aux (d : ℕ) :
    ∀ {X : Scheme.{0}} [IsNoetherian X]
      (p : X ⟶ Spec (CommRingCat.of ℂ)) (r : ℕ)
      (i : X ⟶ projectiveSpace ℂ (Fin (r+1))) [IsClosedImmersion i]
      (_hi : i ≫ polynomialProjectiveProjection ℂ (Fin (r+1)) = p)
      (H : LineBundle X), H.IsAmple → ∀ (L M : LineBundle X),
      topologicalKrullDim X ≤ d →
      (fwdDiff (1 : ℕ))^[d+1]
        (fun n => eulerCharacteristic p r ((L.pow n).tensor M).sheaf) = 0 := by
  induction d with
  | zero =>
    intro X _ p r i _ hi H hH L M hdim
    simpa only [Nat.zero_add, Function.iterate_one] using
      fwdDiff_eulerCharacteristic_left_pow_eq_zero p L M r hdim
  | succ d ih =>
    intro X _ p r i _ hi H hH L M hdim
    obtain ⟨B, s, t, hs, ht⟩ := exists_regular_twist_pair p H L hH
    let : Mono s := hs
    let : Mono t := ht
    let A := L.tensor B
    let D := zeroIdeal A s
    let E := zeroIdeal B t
    let jD := D.subschemeι
    let jE := E.subschemeι
    let : IsLocallyNoetherian D.subscheme := LocallyOfFiniteType.isLocallyNoetherian jD
    let : CompactSpace D.subscheme := QuasiCompact.compactSpace_of_compactSpace jD
    let : IsNoetherian D.subscheme := {}
    let : IsLocallyNoetherian E.subscheme := LocallyOfFiniteType.isLocallyNoetherian jE
    let : CompactSpace E.subscheme := QuasiCompact.compactSpace_of_compactSpace jE
    let : IsNoetherian E.subscheme := {}
    have hdD : topologicalKrullDim D.subscheme ≤ d :=
      regular_sectionZero_dimension_le A s d (by
        simpa only [Nat.cast_add, Nat.cast_one] using hdim)
    have hdE : topologicalKrullDim E.subscheme ≤ d :=
      regular_sectionZero_dimension_le B t d (by
        simpa only [Nat.cast_add, Nat.cast_one] using hdim)
    have hiD : (jD ≫ i) ≫ polynomialProjectiveProjection ℂ (Fin (r+1)) = jD ≫ p := by
      rw [Category.assoc, hi]
    have hiE : (jE ≫ i) ≫ polynomialProjectiveProjection ℂ (Fin (r+1)) = jE ≫ p := by
      rw [Category.assoc, hi]
    let f (n : ℕ) := eulerCharacteristic p r ((L.pow n).tensor M).sheaf
    let g (n : ℕ) := eulerCharacteristic (jD ≫ p) r
      (((L.pullback jD).pow n).tensor ((A.pullback jD).tensor (M.pullback jD))).sheaf
    let h (n : ℕ) := eulerCharacteristic (jE ≫ p) r
      (((L.pullback jE).pow n).tensor ((B.pullback jE).tensor (M.pullback jE))).sheaf
    have hg : (fwdDiff (1 : ℕ))^[d+1] g = 0 :=
      ih (jD ≫ p) r (jD ≫ i) hiD (H.pullback jD)
        (LineBundle.IsAmple.pullback_closedImmersion H hH jD)
        (L.pullback jD) ((A.pullback jD).tensor (M.pullback jD)) hdD
    have hh : (fwdDiff (1 : ℕ))^[d+1] h = 0 :=
      ih (jE ≫ p) r (jE ≫ i) hiE (H.pullback jE)
        (LineBundle.IsAmple.pullback_closedImmersion H hH jE)
        (L.pullback jE) ((B.pullback jE).tensor (M.pullback jE)) hdE
    have hd : fwdDiff (1 : ℕ) f = g - fun n => h (n+1) := by
      funext n
      have hv := CartierEulerPair.euler_difference p L B M s t n r
        (fun q _ => projective_line_cohomology_finite p r i hi ((L.pow n).tensor M) q)
        (fun q _ => projective_line_cohomology_finite p r i hi ((L.pow (n+1)).tensor M) q)
        (fun q _ => projective_line_cohomology_finite p r i hi
          (A.tensor ((L.pow n).tensor M)) q)
        (fun q _ => projective_line_cohomology_finite (jD ≫ p) r (jD ≫ i) hiD
          ((A.tensor ((L.pow n).tensor M)).pullback jD) q)
        (fun q _ => projective_line_cohomology_finite (jE ≫ p) r (jE ≫ i) hiE
          ((B.tensor ((L.pow (n+1)).tensor M)).pullback jE) q)
        (lineBundle_cohomology_eq_zero_of_projective_embedding r i
          ((L.pow n).tensor M) (r+1) le_rfl)
        (lineBundle_cohomology_eq_zero_of_projective_embedding r i
          ((L.pow (n+1)).tensor M) (r+1) le_rfl)
      dsimp only [CartierEulerPair.source, CartierEulerPair.middle] at hv
      rw [eulerCharacteristic_pullback_cartierMiddle,
        eulerCharacteristic_pullback_cartierMiddle] at hv
      exact hv
    exact difference_step f g h (d+1) hd hg hh
theorem euler_tensor_power_difference_eq_zero {X : Scheme.{0}} [IsNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (r : ℕ)
    (i : X ⟶ projectiveSpace ℂ (Fin (r+1))) [IsClosedImmersion i]
    (hi : i ≫ polynomialProjectiveProjection ℂ (Fin (r+1)) = p)
    (L M : LineBundle X) (d : ℕ) (hdim : topologicalKrullDim X ≤ d) :
    (fwdDiff (1 : ℕ))^[d+1]
      (fun n => eulerCharacteristic p r ((L.pow n).tensor M).sheaf) = 0 := by
  let H := (PiExponent.ProjectiveO1.lineBundle (R := ℂ) (σ := Fin (r+1))).pullback i
  have hH : H.IsAmple := LineBundle.IsAmple.pullback_closedImmersion _
    PiExponent.ProjectiveO1.lineBundle_ample i
  exact euler_tensor_power_difference_aux d p r i hi H hH L M hdim
theorem euler_power_difference_eq_zero {X : Scheme.{0}} [IsNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (r : ℕ)
    (i : X ⟶ projectiveSpace ℂ (Fin (r+1))) [IsClosedImmersion i]
    (hi : i ≫ polynomialProjectiveProjection ℂ (Fin (r+1)) = p)
    (L : LineBundle X) (d : ℕ) (hdim : topologicalKrullDim X ≤ d) :
    (fwdDiff (1 : ℕ))^[d+1]
      (fun n => eulerCharacteristic p r (L.pow n).sheaf) = 0 := by
  have h := euler_tensor_power_difference_eq_zero p r i hi L (L.pow 0) d hdim
  have he : (fun n => eulerCharacteristic p r ((L.pow n).tensor (L.pow 0)).sheaf) =
      (fun n => eulerCharacteristic p r (L.pow n).sheaf) := by
    funext n
    exact eulerCharacteristic_iso p (moduleTensorRightUnit (L.pow n).sheaf) r
  rwa [he] at h
theorem euler_tensor_power_dimension_difference_eq_zero
    {X : Scheme.{0}} [IsNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (r : ℕ)
    (i : X ⟶ projectiveSpace ℂ (Fin (r+1))) [IsClosedImmersion i]
    (hi : i ≫ polynomialProjectiveProjection ℂ (Fin (r+1)) = p)
    (L M : LineBundle X) (d : ℕ) (hdim : topologicalKrullDim X ≤ d) :
    (fwdDiff (1 : ℕ))^[d+1]
      (fun n => eulerCharacteristic p d ((L.pow n).tensor M).sheaf) = 0 := by
  let H := (PiExponent.ProjectiveO1.lineBundle (R := ℂ) (σ := Fin (r+1))).pullback i
  have hH : H.IsAmple := LineBundle.IsAmple.pullback_closedImmersion _
    PiExponent.ProjectiveO1.lineBundle_ample i
  have he : (fun n => eulerCharacteristic p r ((L.pow n).tensor M).sheaf) =
      (fun n => eulerCharacteristic p d ((L.pow n).tensor M).sheaf) := by
    funext n
    exact eulerCharacteristic_projective_eq_dimension p r i hi H hH
      ((L.pow n).tensor M) d hdim
  have h := euler_tensor_power_difference_eq_zero p r i hi L M d hdim
  rwa [he] at h
theorem euler_power_dimension_difference_eq_zero
    {X : Scheme.{0}} [IsNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (r : ℕ)
    (i : X ⟶ projectiveSpace ℂ (Fin (r+1))) [IsClosedImmersion i]
    (hi : i ≫ polynomialProjectiveProjection ℂ (Fin (r+1)) = p)
    (L : LineBundle X) (d : ℕ) (hdim : topologicalKrullDim X ≤ d) :
    (fwdDiff (1 : ℕ))^[d+1]
      (fun n => eulerCharacteristic p d (L.pow n).sheaf) = 0 := by
  have h := euler_tensor_power_dimension_difference_eq_zero p r i hi L (L.pow 0) d hdim
  have he : (fun n => eulerCharacteristic p d ((L.pow n).tensor (L.pow 0)).sheaf) =
      (fun n => eulerCharacteristic p d (L.pow n).sheaf) := by
    funext n
    exact eulerCharacteristic_iso p (moduleTensorRightUnit (L.pow n).sheaf) d
  rwa [he] at h
theorem exists_euler_tensor_polynomial {X : Scheme.{0}} [IsNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (r : ℕ)
    (i : X ⟶ projectiveSpace ℂ (Fin (r+1))) [IsClosedImmersion i]
    (hi : i ≫ polynomialProjectiveProjection ℂ (Fin (r+1)) = p)
    (L M : LineBundle X) (d : ℕ) (hdim : topologicalKrullDim X ≤ d) :
    ∃ P : Polynomial ℚ, P.natDegree ≤ d ∧ ∀ n : ℕ,
      P.eval (n : ℚ) = (eulerCharacteristic p d ((L.pow n).tensor M).sheaf : ℚ) := by
  let f (n : ℕ) := eulerCharacteristic p d ((L.pow n).tensor M).sheaf
  refine ⟨newtonPolynomial f d, newtonPolynomial_natDegree_le f d, ?_⟩
  exact newtonPolynomial_eval f d
    (euler_tensor_power_dimension_difference_eq_zero p r i hi L M d hdim)
theorem exists_euler_polynomial {X : Scheme.{0}} [IsNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (r : ℕ)
    (i : X ⟶ projectiveSpace ℂ (Fin (r+1))) [IsClosedImmersion i]
    (hi : i ≫ polynomialProjectiveProjection ℂ (Fin (r+1)) = p)
    (L : LineBundle X) (d : ℕ) (hdim : topologicalKrullDim X ≤ d) :
    ∃ P : Polynomial ℚ, P.natDegree ≤ d ∧ ∀ n : ℕ,
      P.eval (n : ℚ) = (eulerCharacteristic p d (L.pow n).sheaf : ℚ) := by
  let f (n : ℕ) := eulerCharacteristic p d (L.pow n).sheaf
  refine ⟨newtonPolynomial f d, newtonPolynomial_natDegree_le f d, ?_⟩
  exact newtonPolynomial_eval f d
    (euler_power_dimension_difference_eq_zero p r i hi L d hdim)
end
end PiExponent.NumericalAmpleness
end OAI
end

-- === MOD 626: OAI.NumberTheory.PiExponent.Geometry.CurveDegreeLaws ===
section
namespace OAI
namespace PiExponent.NumericalAmpleness
noncomputable section
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry
variable {X : Scheme.{0}}
theorem curveLineCohomologyTwoZero_of_ample
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H : LineBundle X) (hH : H.IsAmple) (C : IntegralCurve X) :
    CurveDegree.LineCohomologyTwoZero C.scheme := by
  intro M
  have hz := lineBundle_cohomology_zero_of_dimension_le 1 (C.embedding ≫ p)
    (H.pullback C.embedding) (hH.pullback_closedImmersion H C.embedding) M
    C.dimension.le 2 (by omega)
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩
theorem curveDegree_pow_of_ample
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H : LineBundle X) (hH : H.IsAmple) (L : LineBundle X) (C : IntegralCurve X) (n : ℕ) :
    curveDegree p (L.pow n) C = (n : ℤ) * curveDegree p L C :=
  curveDegree_pow p H hH L C
    (CurveDegree.finite_line_cohomology_of_ample (C.embedding ≫ p) (H.pullback C.embedding)
      (hH.pullback_closedImmersion H C.embedding))
    (curveLineCohomologyTwoZero_of_ample p H hH C) n
theorem curveDegree_tensor_of_ample
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H : LineBundle X) (hH : H.IsAmple) (L M : LineBundle X) (C : IntegralCurve X) :
    curveDegree p (L.tensor M) C = curveDegree p L C + curveDegree p M C :=
  curveDegree_tensor p H hH L M C
    (CurveDegree.finite_line_cohomology_of_ample (C.embedding ≫ p) (H.pullback C.embedding)
      (hH.pullback_closedImmersion H C.embedding))
    (curveLineCohomologyTwoZero_of_ample p H hH C)
theorem curveDegree_inverse_of_ample
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H : LineBundle X) (hH : H.IsAmple) (L : LineBundle X) (C : IntegralCurve X) :
    curveDegree p L.inverse C = -curveDegree p L C :=
  curveDegree_inverse p H hH L C
    (CurveDegree.finite_line_cohomology_of_ample (C.embedding ≫ p) (H.pullback C.embedding)
      (hH.pullback_closedImmersion H C.embedding))
    (curveLineCohomologyTwoZero_of_ample p H hH C)
theorem curveDegree_pos_of_uniform_margin
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H L : LineBundle X) (hH : H.IsAmple) (ε : ℝ) (hε : 0 < ε)
    (hmargin : ∀ C : IntegralCurve X,
      ε * (curveDegree p H C : ℝ) ≤ (curveDegree p L C : ℝ))
    (C : IntegralCurve X) : 0 < curveDegree p L C := by
  have hHpos : (0 : ℝ) < (curveDegree p H C : ℝ) := by
    exact_mod_cast curveDegree_pos_of_ample p H hH C
  have hpos : (0 : ℝ) < (curveDegree p L C : ℝ) := (mul_pos hε hHpos).trans_le (hmargin C)
  exact_mod_cast hpos
theorem uniform_margin_tensor_powers
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H L : LineBundle X) (hH : H.IsAmple) (ε : ℝ)
    (hmargin : ∀ C : IntegralCurve X,
      ε * (curveDegree p H C : ℝ) ≤ (curveDegree p L C : ℝ))
    (a b : ℕ) (C : IntegralCurve X) :
    ((b:ℝ)*ε+a) * (curveDegree p H C : ℝ) ≤
      (curveDegree p ((L.pow b).tensor (H.pow a)) C : ℝ) := by
  rw [curveDegree_tensor_of_ample p H hH,
    curveDegree_pow_of_ample p H hH L C b, curveDegree_pow_of_ample p H hH H C a]
  push_cast
  have h := mul_le_mul_of_nonneg_left (hmargin C) (Nat.cast_nonneg b : (0:ℝ) ≤ b)
  nlinarith
end
end PiExponent.NumericalAmpleness
end OAI
end

-- === MOD 627: OAI.NumberTheory.PiExponent.Ampleness.NakaiInductionStep ===
section
namespace OAI
namespace PiExponent.NumericalAmpleness
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open PiExponentSeshadri.Geometry
variable {X : Scheme.{0}}
theorem isAmple_of_lower_ampleness_of_euler_growth [IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (r : ℕ) (i : X ⟶ ProjectiveO1.projectiveSpace ℂ (Fin (r+1))) [IsClosedImmersion i]
    (hi : i ≫ polynomialProjectiveProjection ℂ (Fin (r+1)) = p)
    (H L : LineBundle X) (hH : H.IsAmple) (d : ℕ)
    (hdim : topologicalKrullDim X ≤ d+1)
    (hlower : ∀ I : X.IdealSheafData, topologicalKrullDim I.subscheme ≤ d →
      (L.pullback I.subschemeι).IsAmple)
    (hgrowth : Tendsto (fun n => eulerCharacteristic p (d+1) (L.pow n).sheaf) atTop atTop)
    (hpositive : ∀ C : IntegralCurve X, 0 < curveDegree p L C) : L.IsAmple := by
  obtain ⟨a,ha,k,s,hs⟩ := exists_power_section_cover_of_euler_growth
    p r i hi H L hH d hdim hlower hgrowth
  apply LineBundle.IsAmple.of_pow L ha
  apply isAmple_of_section_cover_of_curveDegree_pos p (L.pow a) (d+1) (by
    simpa only [Nat.cast_add, Nat.cast_one] using hdim) k s hs
  intro C
  rw [curveDegree_pow_of_ample p H hH L C a]
  exact mul_pos (by exact_mod_cast ha) (hpositive C)
theorem isAmple_of_lower_ampleness_of_topEuler_pos [IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (r : ℕ) (i : X ⟶ ProjectiveO1.projectiveSpace ℂ (Fin (r+1))) [IsClosedImmersion i]
    (hi : i ≫ polynomialProjectiveProjection ℂ (Fin (r+1)) = p)
    (H L : LineBundle X) (hH : H.IsAmple) (d : ℕ)
    (hdim : topologicalKrullDim X ≤ d+1)
    (hlower : ∀ I : X.IdealSheafData, topologicalKrullDim I.subscheme ≤ d →
      (L.pullback I.subschemeι).IsAmple)
    (htop : 0 < (fwdDiff (1 : ℕ))^[d+1]
      (fun n => eulerCharacteristic p (d+1) (L.pow n).sheaf) 0)
    (hpositive : ∀ C : IntegralCurve X, 0 < curveDegree p L C) : L.IsAmple := by
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  let : IsNoetherian X := {}
  have hzero := euler_power_dimension_difference_eq_zero p r i hi L (d+1) (by
    simpa only [Nat.cast_add, Nat.cast_one] using hdim)
  have hgrowth := tendsto_atTop_of_forwardDifference_eq_zero
    (fun n => eulerCharacteristic p (d+1) (L.pow n).sheaf) (d+1) (by omega) hzero htop
  exact isAmple_of_lower_ampleness_of_euler_growth p r i hi H L hH d hdim hlower hgrowth hpositive
theorem isAmple_of_lower_ampleness_of_topEuler_pos_of_margin [IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (r : ℕ) (i : X ⟶ ProjectiveO1.projectiveSpace ℂ (Fin (r+1))) [IsClosedImmersion i]
    (hi : i ≫ polynomialProjectiveProjection ℂ (Fin (r+1)) = p)
    (H L : LineBundle X) (hH : H.IsAmple) (d : ℕ)
    (hdim : topologicalKrullDim X ≤ d+1)
    (hlower : ∀ I : X.IdealSheafData, topologicalKrullDim I.subscheme ≤ d →
      (L.pullback I.subschemeι).IsAmple)
    (htop : 0 < (fwdDiff (1 : ℕ))^[d+1]
      (fun n => eulerCharacteristic p (d+1) (L.pow n).sheaf) 0)
    (ε : ℝ) (hε : 0 < ε)
    (hmargin : ∀ C : IntegralCurve X,
      ε * (curveDegree p H C : ℝ) ≤ (curveDegree p L C : ℝ)) : L.IsAmple :=
  isAmple_of_lower_ampleness_of_topEuler_pos p r i hi H L hH d hdim hlower htop
    (curveDegree_pos_of_uniform_margin p H L hH ε hε hmargin)
end
end PiExponent.NumericalAmpleness
end OAI
end

-- === MOD 628: OAI.NumberTheory.PiExponent.Approximation.NumericalSlopeInduction ===
section
namespace OAI
namespace PiExponent.NumericalAmpleness
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry
variable {X : Scheme.{0}}
public def LowerClosedNumericalCriterion (p : X ⟶ Spec (CommRingCat.of ℂ))
    (H : LineBundle X) (d : ℕ) : Prop :=
  ∀ (I : X.IdealSheafData), topologicalKrullDim I.subscheme ≤ d →
    ∀ (M : LineBundle I.subscheme) (δ : ℝ), 0 < δ →
      (∀ C : IntegralCurve I.subscheme,
        δ * (curveDegree (I.subschemeι ≫ p) (H.pullback I.subschemeι) C : ℝ) ≤
          (curveDegree (I.subschemeι ≫ p) M C : ℝ)) → M.IsAmple
theorem slope_lower_closed_ampleness
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H L : LineBundle X) (hH : H.IsAmple) (d : ℕ)
    (hlower : LowerClosedNumericalCriterion p H d)
    (ε : ℝ) (hε : 0 < ε)
    (hmargin : ∀ C : IntegralCurve X,
      ε * (curveDegree p H C : ℝ) ≤ (curveDegree p L C : ℝ))
    (a b : ℕ) (hb : 0 < b) :
    ∀ I : X.IdealSheafData, topologicalKrullDim I.subscheme ≤ d →
      ((slopeBundle L H a b).pullback I.subschemeι).IsAmple := by
  intro I hI
  have hδ : (0:ℝ) < (b:ℝ)*ε+a :=
    add_pos_of_pos_of_nonneg (mul_pos (by exact_mod_cast hb) hε) (Nat.cast_nonneg a)
  apply hlower I hI ((slopeBundle L H a b).pullback I.subschemeι) ((b:ℝ)*ε+a) hδ
  exact uniform_curve_margin_restrict p (slopeBundle L H a b) H ((b:ℝ)*ε+a)
    (uniform_margin_tensor_powers p H L hH ε hmargin a b) I.subschemeι
theorem ample_slope_of_topEuler_pos_of_lower_criterion [IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (r : ℕ) (i : X ⟶ ProjectiveO1.projectiveSpace ℂ (Fin (r+1))) [IsClosedImmersion i]
    (hi : i ≫ polynomialProjectiveProjection ℂ (Fin (r+1)) = p)
    (H L : LineBundle X) (hH : H.IsAmple) (d : ℕ)
    (hdim : topologicalKrullDim X ≤ d+1)
    (hlower : LowerClosedNumericalCriterion p H d)
    (ε : ℝ) (hε : 0 < ε)
    (hmargin : ∀ C : IntegralCurve X,
      ε * (curveDegree p H C : ℝ) ≤ (curveDegree p L C : ℝ))
    (a b : ℕ) (hb : 0 < b)
    (htop : 0 < (fwdDiff (1:ℕ))^[d+1]
      (fun n => eulerCharacteristic p (d+1) ((slopeBundle L H a b).pow n).sheaf) 0) :
    (slopeBundle L H a b).IsAmple := by
  have hδ : (0:ℝ) < (b:ℝ)*ε+a :=
    add_pos_of_pos_of_nonneg (mul_pos (by exact_mod_cast hb) hε) (Nat.cast_nonneg a)
  exact isAmple_of_lower_ampleness_of_topEuler_pos_of_margin p r i hi H
    (slopeBundle L H a b) hH d hdim
    (slope_lower_closed_ampleness p H L hH d hlower ε hε hmargin a b hb)
    htop ((b:ℝ)*ε+a) hδ (uniform_margin_tensor_powers p H L hH ε hmargin a b)
theorem ample_slope_of_polynomial_pos_of_lower_criterion [IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (r : ℕ) (i : X ⟶ ProjectiveO1.projectiveSpace ℂ (Fin (r+1))) [IsClosedImmersion i]
    (hi : i ≫ polynomialProjectiveProjection ℂ (Fin (r+1)) = p)
    (H L : LineBundle X) (hH : H.IsAmple) (d : ℕ)
    (hdim : topologicalKrullDim X ≤ d+1)
    (hlower : LowerClosedNumericalCriterion p H d)
    (ε : ℝ) (hε : 0 < ε)
    (hmargin : ∀ C : IntegralCurve X,
      ε * (curveDegree p H C : ℝ) ≤ (curveDegree p L C : ℝ))
    (P : Polynomial ℝ)
    (hP : ∀ a b : ℕ, 0 < b →
      (((fwdDiff (1:ℕ))^[d+1]
        (fun n => eulerCharacteristic p (d+1) ((slopeBundle L H a b).pow n).sheaf) 0 : ℤ):ℝ) =
        (b:ℝ)^(d+1) * P.eval ((a:ℝ)/b))
    (a b : ℕ) (hb : 0 < b) (hpos : 0 < P.eval ((a:ℝ)/b)) :
    (slopeBundle L H a b).IsAmple := by
  apply ample_slope_of_topEuler_pos_of_lower_criterion p r i hi H L hH d hdim hlower ε hε hmargin a b hb
  have hreal : (0:ℝ) <
      (((fwdDiff (1:ℕ))^[d+1]
        (fun n => eulerCharacteristic p (d+1) ((slopeBundle L H a b).pow n).sheaf) 0 : ℤ):ℝ) := by
    rw [hP a b hb]
    exact mul_pos (pow_pos (by exact_mod_cast hb) _) hpos
  exact_mod_cast hreal
end
end PiExponent.NumericalAmpleness
end OAI
end

-- === MOD 629: OAI.NumberTheory.PiExponent.Approximation.NumericalThresholdStep ===
section
namespace OAI
namespace PiExponent.NumericalAmpleness
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry
variable {X : Scheme.{0}}
theorem isAmple_of_lower_criterion_of_euler_slope_polynomial [IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (r : ℕ) (i : X ⟶ ProjectiveO1.projectiveSpace ℂ (Fin (r+1))) [IsClosedImmersion i]
    (hi : i ≫ polynomialProjectiveProjection ℂ (Fin (r+1)) = p)
    (H L : LineBundle X) (hH : H.IsAmple) (d : ℕ)
    (hdim : topologicalKrullDim X ≤ d+1)
    (hlower : LowerClosedNumericalCriterion p H d)
    (ε : ℝ) (hε : 0 < ε)
    (hmargin : ∀ C : IntegralCurve X,
      ε * (curveDegree p H C : ℝ) ≤ (curveDegree p L C : ℝ))
    (P : Polynomial ℝ)
    (hP : ∀ a b : ℕ, 0 < b →
      (((fwdDiff (1:ℕ))^[d+1]
        (fun n => eulerCharacteristic p (d+1) ((slopeBundle L H a b).pow n).sheaf) 0 : ℤ):ℝ) =
        (b:ℝ)^(d+1) * P.eval ((a:ℝ)/b))
    (hPample : ∀ a b : ℕ, 0 < b → (slopeBundle L H a b).IsAmple →
      0 < P.eval ((a:ℝ)/b))
    (hPderivative : ∀ a b : ℕ, 0 < b → (slopeBundle L H a b).IsAmple →
      ((a:ℝ)/b+ε) * P.derivative.eval ((a:ℝ)/b) ≤
        ((d+1:ℕ):ℝ) * P.eval ((a:ℝ)/b)) : L.IsAmple := by
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  let t := ampleThreshold L H
  have ht : 0 ≤ t := ampleThreshold_nonneg L H hH
  have hrat (q : ℚ) (hq : t < (q:ℝ)) : ∃ a b : ℕ, 0 < b ∧
      (q:ℝ) = (a:ℝ)/b ∧ (slopeBundle L H a b).IsAmple := by
    have hqnonneg : (0:ℚ) ≤ q := by exact_mod_cast (ht.trans hq.le)
    obtain ⟨a,b,hb,hab⟩ := nonnegative_rat_nat_ratio q hqnonneg
    exact ⟨a,b,hb,hab,ample_of_threshold_lt L H hH a b hb (hab ▸ hq)⟩
  have hpositive : ∀ q : ℚ, t < (q:ℝ) → 0 < P.eval (q:ℝ) := by
    intro q hq
    obtain ⟨a,b,hb,hab,hamp⟩ := hrat q hq
    rw [hab]
    exact hPample a b hb hamp
  have hderivative : ∀ q : ℚ, t < (q:ℝ) →
      ((q:ℝ)+ε) * P.derivative.eval (q:ℝ) ≤ ((d+1:ℕ):ℝ)*P.eval (q:ℝ) := by
    intro q hq
    obtain ⟨a,b,hb,hab,hamp⟩ := hrat q hq
    rw [hab]
    exact hPderivative a b hb hamp
  have hPt : 0 < P.eval t :=
    polynomial_pos_at_boundary_of_rational_margin P (d+1) t ε ht hε hpositive hderivative
  by_cases htzero : t = 0
  · have hpzero : 0 < P.eval ((0:ℝ)/1) := by simpa only [htzero,zero_div] using hPt
    exact (slope_zero_isAmple_iff L H 1 (by decide)).mp
      (ample_slope_of_polynomial_pos_of_lower_criterion p r i hi H L hH d hdim hlower ε hε
        hmargin P hP 0 1 (by decide) (by simpa using hpzero))
  · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm htzero)
    obtain ⟨q,hq0,hqt,hPq⟩ := exists_positive_rational_below_of_polynomial_pos P t htpos hPt
    have hqnonneg : (0:ℚ) ≤ q := by exact_mod_cast hq0.le
    obtain ⟨a,b,hb,hab⟩ := nonnegative_rat_nat_ratio q hqnonneg
    have ha : 0 < a := by
      have hnum : (0:ℝ) < a :=
        (div_pos_iff_of_pos_right (by exact_mod_cast hb : (0:ℝ)<b)).mp (hab ▸ hq0)
      exact_mod_cast hnum
    have hamp := ample_slope_of_polynomial_pos_of_lower_criterion p r i hi H L hH d hdim
      hlower ε hε hmargin P hP a b hb (hab ▸ hPq)
    have habove := threshold_lt_of_ample L H a b ha hb hamp
    have hbelow : (a:ℝ)/b < ampleThreshold L H := hab ▸ hqt
    exact False.elim (lt_asymm habove hbelow)
end
end PiExponent.NumericalAmpleness
end OAI
end

-- === MOD 630: OAI.NumberTheory.PiExponent.Ampleness.AmpleDivisorDimensionBase ===
section
namespace OAI
namespace PiExponent.NumericalAmpleness
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Order
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames PiExponentSeshadri.SectionOpens
open PiExponent.SectionZeroIdeal
theorem exists_irreducibleClosed_full_dimension (T : Type*) [TopologicalSpace T]
    (n : ℕ) (hdim : topologicalKrullDim T = n) :
    ∃ Z : IrreducibleCloseds T, topologicalKrullDim (Z : Set T) = n := by
  have hdim' : Order.krullDim (IrreducibleCloseds T) = n := hdim
  obtain ⟨p, hp⟩ := Order.le_krullDim_iff.mp (le_of_eq hdim'.symm)
  have hlast : (p.length : ℕ∞) = Order.height p.last := by
    apply le_antisymm (Order.length_le_height_last (p := p))
    have hh := Order.height_le_krullDim p.last
    rw [hdim', ← hp] at hh
    exact_mod_cast hh
  refine ⟨p.last, ?_⟩
  rw [topologicalKrullDim_irreducibleClosed, ← hlast, hp]
  rfl
theorem exists_integral_closed_full_dimension (X : Scheme.{0})
    (n : ℕ) (hdim : topologicalKrullDim X = n) :
    ∃ Y : Scheme.{0}, ∃ i : Y ⟶ X,
      IsClosedImmersion i ∧ IsIntegral Y ∧ topologicalKrullDim Y = n := by
  obtain ⟨Z, hZ⟩ := exists_irreducibleClosed_full_dimension X n hdim
  let C : Closeds X := ⟨Z, Z.isClosed⟩
  let I := Scheme.IdealSheafData.vanishingIdeal C
  have hs : (I.support : Set X) = (Z : Set X) := by
    simp only [I, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have : IsReduced I.subscheme := isReduced_vanishingIdeal_subscheme C
  have : IrreducibleSpace I.subscheme := by
    change IrreducibleSpace (I.support : Set X)
    rw [hs]
    exact Subtype.irreducibleSpace Z.isIrreducible
  refine ⟨I.subscheme, I.subschemeι, inferInstance,
    isIntegral_of_irreducibleSpace_of_isReduced _, ?_⟩
  change topologicalKrullDim (I.support : Set X) = n
  rw [hs]
  exact hZ
variable {X : Scheme.{0}}
theorem ample_section_has_zero
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H : LineBundle X) (hH : H.IsAmple)
    (s : GlobalSections X H.sheaf) (n : ℕ)
    (hdim : topologicalKrullDim X = n) (hn : 0 < n) :
    ∃ y : X, y ∉ sectionOpen X s := by
  by_contra h
  push Not at h
  have : IsIso s := isIso_of_locally_isIso s (by
    intro x
    exact ⟨isoOpen s, h x, isIso_restrict_isoOpen s⟩)
  obtain ⟨C⟩ := nonempty_integralCurve_of_dimension_pos X n hdim hn
  have hpos := curveDegree_pos_of_ample p H hH C
  let e : H.sheaf ≅ structureSheaf X := (asIso s).symm
  have he := eulerCharacteristic_iso (C.embedding ≫ p)
    ((Scheme.Modules.pullback C.embedding).mapIso e ≪≫ pullbackUnitIso C.embedding) 1
  have hz : curveDegree p H C = 0 := by
    unfold curveDegree
    change eulerCharacteristic (C.embedding ≫ p) 1
      ((Scheme.Modules.pullback C.embedding).obj H.sheaf) =
      eulerCharacteristic (C.embedding ≫ p) 1 (structureSheaf C.scheme) at he
    rw [he]
    exact sub_self _
  omega
theorem ample_section_zero_nonempty
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H : LineBundle X) (hH : H.IsAmple)
    (s : GlobalSections X H.sheaf) (n : ℕ)
    (hdim : topologicalKrullDim X = n) (hn : 0 < n) :
    Nonempty (zeroIdeal H s).subscheme := by
  obtain ⟨y, hy⟩ := ample_section_has_zero p H hH s n hdim hn
  have hm : y ∈ Set.range (zeroIdeal H s).subschemeι := by
    rw [Scheme.IdealSheafData.range_subschemeι, zeroIdeal_support]
    exact hy
  obtain ⟨z, -⟩ := hm
  exact ⟨z⟩
end
end PiExponent.NumericalAmpleness
end OAI
end

-- === MOD 631: OAI.NumberTheory.PiExponent.LocalAlgebra.IntegralAffineOpenDimension ===
section
namespace OAI
noncomputable section
namespace PiExponent.IntegralAffineOpenDimension
open CategoryTheory AlgebraicGeometry TopologicalSpace
universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
variable (p : X ⟶ Spec (.of k))
public def chartConstants (U : X.affineOpens) : k →+* Γ(X, U.1) :=
  (Spec.preimage (U.2.fromSpec ≫ p)).hom
public noncomputable abbrev chartAlgebra (U : X.affineOpens) : Algebra k Γ(X, U.1) :=
  (chartConstants p U).toAlgebra
public noncomputable abbrev functionFieldAlgebra : Algebra k X.functionField :=
  (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ p)).hom.toAlgebra
theorem germToFunctionField_fromSpec (U : X.affineOpens) [Nonempty U.1] :
    Spec.map (X.germToFunctionField U.1) ≫ U.2.fromSpec =
      X.fromSpecStalk (genericPoint X) :=
  U.2.fromSpecStalk_eq_fromSpecStalk _
theorem chart_functionField_scalarTower (U : X.affineOpens) [Nonempty U.1] :
    letI := chartAlgebra p U
    letI := functionFieldAlgebra p
    IsScalarTower k Γ(X, U.1) X.functionField := by
  let := chartAlgebra p U
  let := functionFieldAlgebra p
  have h : Spec.preimage (U.2.fromSpec ≫ p) ≫ X.germToFunctionField U.1 =
      Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ p) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, ← Category.assoc,
      germToFunctionField_fromSpec, Spec.map_preimage]
  exact IsScalarTower.of_algebraMap_eq' (CommRingCat.hom_ext_iff.mp h).symm
omit [IsIntegral X] in
theorem chart_finiteType [LocallyOfFiniteType p] (U : X.affineOpens) :
    letI := chartAlgebra p U
    Algebra.FiniteType k Γ(X, U.1) := by
  let := chartAlgebra p U
  have h : LocallyOfFiniteType (Spec.map (Spec.preimage (U.2.fromSpec ≫ p))) := by
    rw [Spec.map_preimage]
    let hOpen : IsOpenImmersion U.2.fromSpec := U.2.isOpenImmersion_fromSpec
    let : LocallyOfFiniteType U.2.fromSpec :=
      @locallyOfFiniteType_of_isOpenImmersion _ _ U.2.fromSpec hOpen
    exact locallyOfFiniteType_comp U.2.fromSpec p
  have h' : RingHom.FiniteType (chartConstants p U) := HasRingHomProperty.Spec_iff.mp h
  exact RingHom.finiteType_algebraMap.mp h'
theorem chart_ring_dimension [LocallyOfFiniteType p] (U : X.affineOpens) [Nonempty U.1] :
    letI := functionFieldAlgebra p
    ringKrullDim Γ(X, U.1) = ((Algebra.trdeg k X.functionField).toNat : WithBot ℕ∞) := by
  let := chartAlgebra p U
  let := functionFieldAlgebra p
  let := chart_functionField_scalarTower p U
  let := chart_finiteType p U
  let := functionField_isFractionRing_of_isAffineOpen X U.1 U.2
  let : FaithfulSMul Γ(X, U.1) X.functionField :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (IsFractionRing.injective _ _)
  rw [PiExponentJets.W24.finiteType_domain_krullDim_eq_trdeg k Γ(X, U.1),
    PiExponentJets.W24.localization_trdeg_toNat_eq k Γ(X, U.1) X.functionField
      (nonZeroDivisors Γ(X, U.1))]
omit [IsIntegral X] in
theorem affine_dimension_eq_ring (U : X.affineOpens) :
    topologicalKrullDim U.1 = ringKrullDim Γ(X, U.1) := by
  have h := U.2.isoSpec.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq
  change topologicalKrullDim U.1 = topologicalKrullDim (PrimeSpectrum Γ(X, U.1)) at h
  exact h.trans (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _)
theorem affine_open_dimension_eq [LocallyOfFiniteType p] (U : X.affineOpens) [Nonempty U.1] :
    topologicalKrullDim U.1 = topologicalKrullDim X := by
  let := functionFieldAlgebra p
  have hU : topologicalKrullDim U.1 =
      ((Algebra.trdeg k X.functionField).toNat : WithBot ℕ∞) :=
    (affine_dimension_eq_ring U).trans (chart_ring_dimension p U)
  apply le_antisymm (topologicalKrullDim_subspace_le X U.1)
  change topologicalKrullDim X ≤ topologicalKrullDim U.1
  rw [hU]
  apply PiExponent.NumericalAmpleness.dimension_le_of_local_bound
  intro x
  obtain ⟨V, hV, hxV, _⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  let : Nonempty V := ⟨⟨x, hxV⟩⟩
  exact ⟨V, hxV, ((affine_dimension_eq_ring ⟨V, hV⟩).trans
    (chart_ring_dimension p ⟨V, hV⟩)).le⟩
theorem affine_ring_dimension_eq [LocallyOfFiniteType p] (U : X.affineOpens) [Nonempty U.1] :
    ringKrullDim Γ(X, U.1) = topologicalKrullDim X :=
  (affine_dimension_eq_ring U).symm.trans (affine_open_dimension_eq p U)
end PiExponent.IntegralAffineOpenDimension
end
end OAI
end

-- === MOD 632: OAI.NumberTheory.PiExponent.LocalAlgebra.PrincipalQuotientDimension ===
section
namespace OAI
namespace PiExponent.GeometrySupport.PrincipalQuotientDimension
variable (k R : Type*) [Field k] [CommRing R] [IsDomain R]
  [Algebra k R] [Algebra.FiniteType k R]
include k
theorem le_quotient_succ (a : R) (hu : ¬ IsUnit a) :
    ringKrullDim R ≤ ringKrullDim (R ⧸ Ideal.span {a}) + 1 := by
  let : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  obtain ⟨m, hm, ham⟩ := Ideal.exists_le_maximal (Ideal.span {a})
    (Ideal.span_singleton_ne_top hu)
  let : m.IsMaximal := hm
  rw [← PiExponentJets.W29.affineDomain_maximal_height k R m]
  exact Ideal.height_le_ringKrullDim_quotient_add_one
    (ham (Ideal.subset_span (by simp)))
theorem quotient_succ_eq (a : R) (ha : a ≠ 0) (hu : ¬ IsUnit a) :
    ringKrullDim (R ⧸ Ideal.span {a}) + 1 = ringKrullDim R := by
  exact le_antisymm
    (ringKrullDim_quotient_succ_le_of_nonZeroDivisor
      (mem_nonZeroDivisors_of_ne_zero ha))
    (le_quotient_succ k R a hu)
end PiExponent.GeometrySupport.PrincipalQuotientDimension
end OAI
end

-- === MOD 633: OAI.NumberTheory.PiExponent.Ampleness.AmpleDivisorDimension ===
section
namespace OAI
namespace PiExponent.NumericalAmpleness
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames PiExponentSeshadri.SectionOpens
open PiExponent.SectionZeroIdeal
variable {X Y : Scheme.{0}}
theorem sectionZero_pullback_dimension_le (H : LineBundle X)
    (s : GlobalSections X H.sheaf) (i : Y ⟶ X) [IsClosedImmersion i] :
    topologicalKrullDim (zeroIdeal (H.pullback i) (pullbackSection i s)).subscheme ≤
      topologicalKrullDim (zeroIdeal H s).subscheme := by
  let I := zeroIdeal H s
  let J := zeroIdeal (H.pullback i) (pullbackSection i s)
  have hmap (z : J.subscheme) : i (J.subschemeι z) ∈ (I.support : Set X) := by
    have hz := z.property
    change J.subschemeι z ∈ (J.support : Set Y) at hz
    erw [zeroIdeal_support] at hz ⊢
    change J.subschemeι z ∉ isoOpen (pullbackSection i s) at hz
    rw [pullback_isoOpen_eq H s i] at hz
    exact hz
  have he := (i.isEmbedding.comp J.subschemeι.isEmbedding).codRestrict
    (I.support : Set X) hmap
  exact he.isInducing.topologicalKrullDim_le
theorem sectionZero_dimension_succ_ge_of_zero [IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [LocallyOfFiniteType p]
    (H : LineBundle X) (s : GlobalSections X H.sheaf)
    (y : X) (hy : y ∉ sectionOpen X s) :
    topologicalKrullDim X ≤ topologicalKrullDim (zeroIdeal H s).subscheme + 1 := by
  obtain ⟨V, hyV, ⟨eV⟩⟩ := H.locallyRankOne y
  obtain ⟨W, hW, hyW, hWV⟩ := exists_isAffineOpen_mem_and_subset hyV
  let U : X.affineOpens := ⟨W, hW⟩
  let e := restrictOpenFrame hWV eV
  let : Nonempty U.1 := ⟨⟨y, hyW⟩⟩
  let a : Γ(X,U) := U.1.topIso.hom (coefficient e (restrictSection U.1.ι s))
  have ha : ¬ IsUnit a := by
    intro ha
    have hc : IsUnit (coefficient e (restrictSection U.1.ι s)) := by
      have hh := ha.map U.1.topIso.inv.hom
      simpa only [a, ← CommRingCat.comp_apply, Iso.hom_inv_id,
        CommRingCat.id_apply] using hh
    have hopen := preimage_isoOpen s U.1.ι e
    rw [U.1.toScheme.basicOpen_of_isUnit hc] at hopen
    have hm : (⟨y,hyW⟩ : U.1.toScheme) ∈ U.1.ι ⁻¹ᵁ isoOpen s :=
      hopen.ge trivial
    exact hy hm
  let := IntegralAffineOpenDimension.chartAlgebra p U
  let := IntegralAffineOpenDimension.chart_finiteType p U
  have hdrop := GeometrySupport.PrincipalQuotientDimension.le_quotient_succ
    ℂ Γ(X,U) a ha
  rw [← zeroIdeal_on_frame H s U e] at hdrop
  rw [IntegralAffineOpenDimension.affine_ring_dimension_eq p U] at hdrop
  let I := zeroIdeal H s
  have hquot : ringKrullDim (Γ(X,U) ⧸ I.ideal U) ≤
      topologicalKrullDim I.subscheme := by
    rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    let : IsOpenImmersion (I.subschemeCover.f U) := I.subschemeCover.map_prop U
    exact (I.subschemeCover.f U).isOpenEmbedding.isEmbedding.isInducing.topologicalKrullDim_le
  exact hdrop.trans (add_le_add hquot le_rfl)
theorem regular_ample_sectionZero_dimension
    [IsNoetherian X] [Nonempty X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H : LineBundle X) (hH : H.IsAmple)
    (s : GlobalSections X H.sheaf) [Mono s] (d : ℕ)
    (hdim : topologicalKrullDim X = ((d+1 : ℕ) : WithBot ℕ∞)) :
    Nonempty (zeroIdeal H s).subscheme ∧
      topologicalKrullDim (zeroIdeal H s).subscheme = d := by
  refine ⟨ample_section_zero_nonempty p H hH s (d+1) hdim (Nat.succ_pos d), ?_⟩
  apply le_antisymm
  · apply regular_sectionZero_dimension_le H s d
    simpa only [Nat.cast_add, Nat.cast_one] using hdim.le
  · obtain ⟨Y, i, hi, hY, hdimY⟩ := exists_integral_closed_full_dimension X (d+1) hdim
    let := hi
    let := hY
    have hample := LineBundle.IsAmple.pullback_closedImmersion H hH i
    obtain ⟨y, hy⟩ := ample_section_has_zero (i ≫ p) (H.pullback i) hample
      (pullbackSection i s) (d+1) hdimY (Nat.succ_pos d)
    have hlow := sectionZero_dimension_succ_ge_of_zero (i ≫ p)
      (H.pullback i) (pullbackSection i s) y hy
    rw [hdimY] at hlow
    have hbound := hlow.trans (add_le_add (sectionZero_pullback_dimension_le H s i) le_rfl)
    apply ENat.WithBot.add_le_add_one_right_iff.mp
    simpa only [Nat.cast_add, Nat.cast_one] using hbound
end
end PiExponent.NumericalAmpleness
end OAI
end

-- === MOD 634: OAI.NumberTheory.PiExponent.Cohomology.AmpleLineCohomology ===
section
namespace OAI
namespace PiExponent.NumericalAmpleness
noncomputable section
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry
variable {X : Scheme.{0}}
theorem line_cohomology_finite_of_ample_all
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H : LineBundle X) (hH : H.IsAmple) (L : LineBundle X) (q : ℕ) :
    letI := Module.compHom (cohomology L.sheaf q) (baseScalars p)
    FiniteDimensional ℂ (cohomology L.sheaf q) := by
  cases isEmpty_or_nonempty X with
  | inr hX =>
    let := hX
    let := GeometrySupport.LineBundleCoherent.lineBundle_isFinitePresentation L
    exact AmpleCohomologyFinite.cohomology_finite_of_ample p H hH L.sheaf q
  | inl hX =>
    let := hX
    let := Module.compHom (cohomology L.sheaf q) (baseScalars p)
    let M := (Scheme.Modules.pushforward (𝟙 X)).obj L.sheaf
    let := Module.compHom (cohomology M q) (baseScalars p)
    let : FiniteDimensional ℂ (cohomology M q) :=
      PiExponentSeshadri.FiniteSupport.finite_line_pushforward_finiteDimensional (𝟙 X) p L q
    let e := PiExponent.ClosedImmersionSerreTransfer.cohomologyLinearEquiv (𝟙 X) p L.sheaf q
    exact FiniteDimensional.of_surjective e.symm.toLinearMap e.symm.surjective
end
end PiExponent.NumericalAmpleness
end OAI
end

-- === MOD 635: OAI.NumberTheory.PiExponent.Cohomology.MixedEulerCartier ===
section
namespace OAI
namespace PiExponent.NumericalAmpleness
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Projective
open PiExponent.SectionZeroIdeal PiExponent.ProjectiveO1
variable {X : Scheme.{0}}
theorem tensor_euler_difference_cartier_pair
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (r : ℕ)
    (i : X ⟶ projectiveSpace ℂ (Fin (r+1))) [IsClosedImmersion i]
    (hi : i ≫ polynomialProjectiveProjection ℂ (Fin (r+1)) = p)
    (L B M : LineBundle X)
    (s : GlobalSections X (L.tensor B).sheaf) (t : GlobalSections X B.sheaf)
    [Mono s] [Mono t] :
    eulerCharacteristic p r (L.tensor M).sheaf - eulerCharacteristic p r M.sheaf =
      eulerCharacteristic ((zeroIdeal (L.tensor B) s).subschemeι ≫ p) r
        (((L.tensor B).pullback (zeroIdeal (L.tensor B) s).subschemeι).tensor
          (M.pullback (zeroIdeal (L.tensor B) s).subschemeι)).sheaf -
      eulerCharacteristic ((zeroIdeal B t).subschemeι ≫ p) r
        (((B.tensor L).pullback (zeroIdeal B t).subschemeι).tensor
          (M.pullback (zeroIdeal B t).subschemeι)).sheaf := by
  let D := zeroIdeal (L.tensor B) s
  let E := zeroIdeal B t
  let jD := D.subschemeι
  let jE := E.subschemeι
  have hiD : (jD ≫ i) ≫ polynomialProjectiveProjection ℂ (Fin (r+1)) = jD ≫ p := by
    rw [Category.assoc, hi]
  have hiE : (jE ≫ i) ≫ polynomialProjectiveProjection ℂ (Fin (r+1)) = jE ≫ p := by
    rw [Category.assoc, hi]
  let e0 : (CartierEulerPair.source L M 0).sheaf ≅ M.sheaf :=
    moduleTensorUnit M.sheaf
  let e1 : (CartierEulerPair.source L M 1).sheaf ≅ (L.tensor M).sheaf :=
    moduleTensorIso (moduleTensorRightUnit L.sheaf) (Iso.refl M.sheaf)
  let em : (CartierEulerPair.middle L B M 0).sheaf ≅
      ((L.tensor B).tensor M).sheaf :=
    moduleTensorIso (Iso.refl _) e0
  let ee : (B.tensor (CartierEulerPair.source L M 1)).sheaf ≅
      ((B.tensor L).tensor M).sheaf :=
    moduleTensorIso (Iso.refl _) e1 ≪≫ (lineTensorAssoc B L M).symm
  have hv := CartierEulerPair.euler_difference p L B M s t 0 r
    (fun q _ => projective_line_cohomology_finite p r i hi (CartierEulerPair.source L M 0) q)
    (fun q _ => projective_line_cohomology_finite p r i hi (CartierEulerPair.source L M 1) q)
    (fun q _ => projective_line_cohomology_finite p r i hi (CartierEulerPair.middle L B M 0) q)
    (fun q _ => projective_line_cohomology_finite (jD ≫ p) r (jD ≫ i) hiD
      ((CartierEulerPair.middle L B M 0).pullback jD) q)
    (fun q _ => projective_line_cohomology_finite (jE ≫ p) r (jE ≫ i) hiE
      ((B.tensor (CartierEulerPair.source L M 1)).pullback jE) q)
    (lineBundle_cohomology_eq_zero_of_projective_embedding r i
      (CartierEulerPair.source L M 0) (r+1) le_rfl)
    (lineBundle_cohomology_eq_zero_of_projective_embedding r i
      (CartierEulerPair.source L M 1) (r+1) le_rfl)
  rw [eulerCharacteristic_iso p e0 r, eulerCharacteristic_iso p e1 r] at hv
  have hD := eulerCharacteristic_iso (jD ≫ p)
    ((Scheme.Modules.pullback jD).mapIso em ≪≫
      PiExponentSeshadri.PullbackTensor.iso jD (L.tensor B) M) r
  have hE := eulerCharacteristic_iso (jE ≫ p)
    ((Scheme.Modules.pullback jE).mapIso ee ≪≫
      PiExponentSeshadri.PullbackTensor.iso jE (B.tensor L) M) r
  rw [hD, hE] at hv
  exact hv
end
end PiExponent.NumericalAmpleness
end OAI
end

-- === MOD 636: OAI.NumberTheory.PiExponent.Cohomology.MixedEulerCartierAmple ===
section
namespace OAI
namespace PiExponent.NumericalAmpleness
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Projective
open PiExponent.SectionZeroIdeal PiExponent.ProjectiveO1
variable {X : Scheme.{0}}
theorem tensor_euler_difference_cartier_pair_of_ample
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H : LineBundle X) (hH : H.IsAmple) (r : ℕ)
    (hdim : topologicalKrullDim X ≤ r)
    (L B M : LineBundle X)
    (s : GlobalSections X (L.tensor B).sheaf) (t : GlobalSections X B.sheaf)
    [Mono s] [Mono t] :
    eulerCharacteristic p r (L.tensor M).sheaf - eulerCharacteristic p r M.sheaf =
      eulerCharacteristic ((zeroIdeal (L.tensor B) s).subschemeι ≫ p) r
        (((L.tensor B).pullback (zeroIdeal (L.tensor B) s).subschemeι).tensor
          (M.pullback (zeroIdeal (L.tensor B) s).subschemeι)).sheaf -
      eulerCharacteristic ((zeroIdeal B t).subschemeι ≫ p) r
        (((B.tensor L).pullback (zeroIdeal B t).subschemeι).tensor
          (M.pullback (zeroIdeal B t).subschemeι)).sheaf := by
  let D := zeroIdeal (L.tensor B) s
  let E := zeroIdeal B t
  let jD := D.subschemeι
  let jE := E.subschemeι
  have hHD := LineBundle.IsAmple.pullback_closedImmersion H hH jD
  have hHE := LineBundle.IsAmple.pullback_closedImmersion H hH jE
  let e0 : (CartierEulerPair.source L M 0).sheaf ≅ M.sheaf :=
    moduleTensorUnit M.sheaf
  let e1 : (CartierEulerPair.source L M 1).sheaf ≅ (L.tensor M).sheaf :=
    moduleTensorIso (moduleTensorRightUnit L.sheaf) (Iso.refl M.sheaf)
  let em : (CartierEulerPair.middle L B M 0).sheaf ≅
      ((L.tensor B).tensor M).sheaf :=
    moduleTensorIso (Iso.refl _) e0
  let ee : (B.tensor (CartierEulerPair.source L M 1)).sheaf ≅
      ((B.tensor L).tensor M).sheaf :=
    moduleTensorIso (Iso.refl _) e1 ≪≫ (lineTensorAssoc B L M).symm
  have hv := CartierEulerPair.euler_difference p L B M s t 0 r
    (fun q _ => line_cohomology_finite_of_ample_all p H hH (CartierEulerPair.source L M 0) q)
    (fun q _ => line_cohomology_finite_of_ample_all p H hH (CartierEulerPair.source L M 1) q)
    (fun q _ => line_cohomology_finite_of_ample_all p H hH (CartierEulerPair.middle L B M 0) q)
    (fun q _ => line_cohomology_finite_of_ample_all (jD ≫ p) (H.pullback jD) hHD
      ((CartierEulerPair.middle L B M 0).pullback jD) q)
    (fun q _ => line_cohomology_finite_of_ample_all (jE ≫ p) (H.pullback jE) hHE
      ((B.tensor (CartierEulerPair.source L M 1)).pullback jE) q)
    (lineBundle_cohomology_zero_of_dimension_le r p H hH
      (CartierEulerPair.source L M 0) hdim (r+1) (by omega))
    (lineBundle_cohomology_zero_of_dimension_le r p H hH
      (CartierEulerPair.source L M 1) hdim (r+1) (by omega))
  rw [eulerCharacteristic_iso p e0 r, eulerCharacteristic_iso p e1 r] at hv
  have hD := eulerCharacteristic_iso (jD ≫ p)
    ((Scheme.Modules.pullback jD).mapIso em ≪≫
      PiExponentSeshadri.PullbackTensor.iso jD (L.tensor B) M) r
  have hE := eulerCharacteristic_iso (jE ≫ p)
    ((Scheme.Modules.pullback jE).mapIso ee ≪≫
      PiExponentSeshadri.PullbackTensor.iso jE (B.tensor L) M) r
  rw [hD, hE] at hv
  exact hv
end
end PiExponent.NumericalAmpleness
end OAI
end

-- === MOD 637: OAI.NumberTheory.PiExponent.Cohomology.MixedEulerAlgebra ===
section
namespace OAI
namespace PiExponent.NumericalAmpleness
noncomputable section
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry
variable {X Y : Scheme.{0}}
public def LineIsoInvariant (f : LineBundle X → ℤ) : Prop :=
  ∀ L M, (L.sheaf ≅ M.sheaf) → f L = f M
public def tensorDifference (L : LineBundle X) (f : LineBundle X → ℤ) : LineBundle X → ℤ :=
  fun M => f (L.tensor M) - f M
public def mixedDifference : List (LineBundle X) → (LineBundle X → ℤ) → (LineBundle X → ℤ)
  | [], f => f
  | L :: ls, f => tensorDifference L (mixedDifference ls f)
@[simp] theorem mixedDifference_nil (f : LineBundle X → ℤ) : mixedDifference [] f = f := rfl
@[simp] theorem mixedDifference_cons (L : LineBundle X) (ls : List (LineBundle X))
    (f : LineBundle X → ℤ) :
    mixedDifference (L :: ls) f = tensorDifference L (mixedDifference ls f) := rfl
public def tensorTwistSwapIso (L B M : LineBundle X) :
    (L.tensor (B.tensor M)).sheaf ≅ (B.tensor (L.tensor M)).sheaf :=
  (lineTensorAssoc L B M).symm ≪≫
    moduleTensorIso (moduleTensorComm L.sheaf B.sheaf) (Iso.refl M.sheaf) ≪≫
      lineTensorAssoc B L M
theorem tensorDifference_sub (L : LineBundle X) (f g : LineBundle X → ℤ) :
    tensorDifference L (f - g) = tensorDifference L f - tensorDifference L g := by
  funext M
  simp only [tensorDifference, Pi.sub_apply]
  ring
theorem mixedDifference_sub (ls : List (LineBundle X)) (f g : LineBundle X → ℤ) :
    mixedDifference ls (f - g) = mixedDifference ls f - mixedDifference ls g := by
  induction ls with
  | nil => rfl
  | cons L ls ih => rw [mixedDifference_cons, ih, tensorDifference_sub]; rfl
theorem tensorDifference_add (L : LineBundle X) (f g : LineBundle X → ℤ) :
    tensorDifference L (f + g) = tensorDifference L f + tensorDifference L g := by
  funext M
  simp only [tensorDifference, Pi.add_apply]
  ring
theorem mixedDifference_add (ls : List (LineBundle X)) (f g : LineBundle X → ℤ) :
    mixedDifference ls (f + g) = mixedDifference ls f + mixedDifference ls g := by
  induction ls with
  | nil => rfl
  | cons L ls ih => rw [mixedDifference_cons, ih, tensorDifference_add]; rfl
@[simp] theorem mixedDifference_zero (ls : List (LineBundle X)) :
    mixedDifference ls (0 : LineBundle X → ℤ) = 0 := by
  induction ls with
  | nil => rfl
  | cons L ls ih =>
      rw [mixedDifference_cons, ih]
      funext M
      exact sub_self _
theorem LineIsoInvariant.tensorDifference {f : LineBundle X → ℤ} (hf : LineIsoInvariant f)
    (L : LineBundle X) : LineIsoInvariant (tensorDifference L f) := by
  intro M N e
  change f (L.tensor M) - f M = f (L.tensor N) - f N
  rw [hf (L.tensor M) (L.tensor N) (moduleTensorIso (Iso.refl L.sheaf) e), hf M N e]
theorem LineIsoInvariant.mixedDifference {f : LineBundle X → ℤ} (hf : LineIsoInvariant f)
    (ls : List (LineBundle X)) : LineIsoInvariant (mixedDifference ls f) := by
  induction ls with
  | nil => exact hf
  | cons L ls ih => exact ih.tensorDifference L
theorem LineIsoInvariant.tensorShift {f : LineBundle X → ℤ} (hf : LineIsoInvariant f)
    (B : LineBundle X) : LineIsoInvariant (fun M => f (B.tensor M)) := by
  intro M N e
  exact hf _ _ (moduleTensorIso (Iso.refl B.sheaf) e)
theorem LineIsoInvariant.pullback {g : LineBundle Y → ℤ} (hg : LineIsoInvariant g)
    (i : Y ⟶ X) : LineIsoInvariant (fun M => g (M.pullback i)) := by
  intro M N e
  exact hg _ _ ((Scheme.Modules.pullback i).mapIso e)
theorem tensorDifference_commute (L B : LineBundle X) (f : LineBundle X → ℤ)
    (hf : LineIsoInvariant f) :
    tensorDifference L (tensorDifference B f) = tensorDifference B (tensorDifference L f) := by
  funext M
  simp only [tensorDifference]
  rw [hf _ _ (tensorTwistSwapIso B L M)]
  ring
theorem mixedDifference_cons_commute (L : LineBundle X) (ls : List (LineBundle X))
    (f : LineBundle X → ℤ) (hf : LineIsoInvariant f) :
    mixedDifference (L :: ls) f = mixedDifference ls (tensorDifference L f) := by
  induction ls with
  | nil => rfl
  | cons B ls ih =>
      change tensorDifference L (tensorDifference B (mixedDifference ls f)) =
        tensorDifference B (mixedDifference ls (tensorDifference L f))
      rw [tensorDifference_commute L B _ (hf.mixedDifference ls)]
      exact congrArg (tensorDifference B) ih
theorem mixedDifference_tensorShift (ls : List (LineBundle X))
    (g : LineBundle X → ℤ) (hg : LineIsoInvariant g) (B M : LineBundle X) :
    mixedDifference ls (fun N => g (B.tensor N)) M = mixedDifference ls g (B.tensor M) := by
  induction ls generalizing M with
  | nil => rfl
  | cons L ls ih =>
      change mixedDifference ls (fun N => g (B.tensor N)) (L.tensor M) -
        mixedDifference ls (fun N => g (B.tensor N)) M =
          mixedDifference ls g (L.tensor (B.tensor M)) - mixedDifference ls g (B.tensor M)
      rw [ih, ih, (hg.mixedDifference ls) _ _ (tensorTwistSwapIso B L M)]
theorem mixedDifference_pullback (ls : List (LineBundle X)) (i : Y ⟶ X)
    (g : LineBundle Y → ℤ) (hg : LineIsoInvariant g) (M : LineBundle X) :
    mixedDifference ls (fun N => g (N.pullback i)) M =
      mixedDifference (ls.map (fun L => L.pullback i)) g (M.pullback i) := by
  induction ls generalizing M with
  | nil => rfl
  | cons L ls ih =>
      change mixedDifference ls (fun N => g (N.pullback i)) (L.tensor M) -
        mixedDifference ls (fun N => g (N.pullback i)) M =
          mixedDifference (ls.map (fun N => N.pullback i)) g
            ((L.pullback i).tensor (M.pullback i)) -
          mixedDifference (ls.map (fun N => N.pullback i)) g (M.pullback i)
      rw [ih, ih, (hg.mixedDifference _) _ _ (PiExponentSeshadri.PullbackTensor.iso i L M)]
theorem mixedDifference_append (ls ks : List (LineBundle X)) (f : LineBundle X → ℤ) :
    mixedDifference (ls ++ ks) f = mixedDifference ls (mixedDifference ks f) := by
  induction ls with
  | nil => rfl
  | cons L ls ih => simp only [List.cons_append, mixedDifference_cons, ih]
theorem tensorDifference_tensor (A B : LineBundle X) (f : LineBundle X → ℤ)
    (hf : LineIsoInvariant f) :
    tensorDifference (A.tensor B) f =
      tensorDifference A f + tensorDifference B f + mixedDifference [A,B] f := by
  funext M
  simp only [tensorDifference, mixedDifference, Pi.add_apply]
  rw [hf ((A.tensor B).tensor M) (A.tensor (B.tensor M)) (lineTensorAssoc A B M),
    hf _ _ (tensorTwistSwapIso A B M)]
  ring
theorem mixedDifference_tensor_cons (A B : LineBundle X) (ls : List (LineBundle X))
    (f : LineBundle X → ℤ) (hf : LineIsoInvariant f) :
    mixedDifference (A.tensor B :: ls) f =
      mixedDifference (A :: ls) f + mixedDifference (B :: ls) f +
        mixedDifference (A :: B :: ls) f :=
  tensorDifference_tensor A B (mixedDifference ls f) (hf.mixedDifference ls)
theorem mixedDifference_tensor_cons_of_next_eq_zero (A B : LineBundle X)
    (ls : List (LineBundle X)) (f : LineBundle X → ℤ) (hf : LineIsoInvariant f)
    (hzero : mixedDifference (A :: B :: ls) f = 0) :
    mixedDifference (A.tensor B :: ls) f =
      mixedDifference (A :: ls) f + mixedDifference (B :: ls) f := by
  rw [mixedDifference_tensor_cons A B ls f hf, hzero, add_zero]
end
end PiExponent.NumericalAmpleness
end OAI
end

-- === MOD 638: OAI.NumberTheory.PiExponent.Cohomology.MixedEulerDimension ===
section
namespace OAI
namespace PiExponent.NumericalAmpleness
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Projective
open PiExponent.SectionZeroIdeal PiExponent.ProjectiveO1
public def lineEuler {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of ℂ)) (r : ℕ)
    (M : LineBundle X) : ℤ := eulerCharacteristic p r M.sheaf
theorem lineEuler_isoInvariant {X : Scheme.{0}}
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (r : ℕ) :
    LineIsoInvariant (lineEuler p r) := by
  intro L M e
  exact eulerCharacteristic_iso p e r
theorem mixedDifference_pullback_tensorShift_zero {X Y : Scheme.{0}}
    (ls : List (LineBundle X)) (i : Y ⟶ X) (g : LineBundle Y → ℤ)
    (hg : LineIsoInvariant g) (B : LineBundle Y)
    (hz : mixedDifference (ls.map (fun L => L.pullback i)) g = 0) :
    mixedDifference ls (fun M => g (B.tensor (M.pullback i))) = 0 := by
  funext M
  rw [mixedDifference_pullback ls i (fun N => g (B.tensor N)) (hg.tensorShift B) M,
    mixedDifference_tensorShift _ g hg B (M.pullback i), hz]
  rfl
theorem mixedDifference_lineEuler_aux (d : ℕ) :
    ∀ {X : Scheme.{0}} [IsNoetherian X]
      (p : X ⟶ Spec (CommRingCat.of ℂ)) (r : ℕ)
      (i : X ⟶ projectiveSpace ℂ (Fin (r+1))) [IsClosedImmersion i]
      (_hi : i ≫ polynomialProjectiveProjection ℂ (Fin (r+1)) = p)
      (H : LineBundle X), H.IsAmple →
      topologicalKrullDim X ≤ d → ∀ ls : List (LineBundle X), ls.length = d+1 →
      mixedDifference ls (lineEuler p r) = 0 := by
  induction d with
  | zero =>
    intro X _ p r i _ hi H hH hdim ls hlen
    cases ls with
    | nil => simp at hlen
    | cons L ls =>
      have hz : ls = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
      subst ls
      funext M
      obtain ⟨e⟩ := lineBundle_trivial_of_dim_le_zero hdim L
      have he := eulerCharacteristic_iso p
        (moduleTensorIso e (Iso.refl M.sheaf) ≪≫ moduleTensorUnit M.sheaf) r
      change eulerCharacteristic p r (L.tensor M).sheaf - eulerCharacteristic p r M.sheaf = 0
      exact sub_eq_zero.mpr he
  | succ d ih =>
    intro X _ p r i _ hi H hH hdim ls hlen
    cases ls with
    | nil => simp at hlen
    | cons L ls =>
      have hlen' : ls.length = d+1 := by simpa using hlen
      obtain ⟨B, s, t, hs, ht⟩ := exists_regular_twist_pair p H L hH
      let := hs
      let := ht
      let A := L.tensor B
      let D := zeroIdeal A s
      let E := zeroIdeal B t
      let jD := D.subschemeι
      let jE := E.subschemeι
      let : IsLocallyNoetherian D.subscheme := LocallyOfFiniteType.isLocallyNoetherian jD
      let : CompactSpace D.subscheme := QuasiCompact.compactSpace_of_compactSpace jD
      let : IsNoetherian D.subscheme := {}
      let : IsLocallyNoetherian E.subscheme := LocallyOfFiniteType.isLocallyNoetherian jE
      let : CompactSpace E.subscheme := QuasiCompact.compactSpace_of_compactSpace jE
      let : IsNoetherian E.subscheme := {}
      have hdD : topologicalKrullDim D.subscheme ≤ d :=
        regular_sectionZero_dimension_le A s d (by
          simpa only [Nat.cast_add, Nat.cast_one] using hdim)
      have hdE : topologicalKrullDim E.subscheme ≤ d :=
        regular_sectionZero_dimension_le B t d (by
          simpa only [Nat.cast_add, Nat.cast_one] using hdim)
      have hiD : (jD ≫ i) ≫ polynomialProjectiveProjection ℂ (Fin (r+1)) = jD ≫ p := by
        rw [Category.assoc, hi]
      have hiE : (jE ≫ i) ≫ polynomialProjectiveProjection ℂ (Fin (r+1)) = jE ≫ p := by
        rw [Category.assoc, hi]
      let g := lineEuler (jD ≫ p) r
      let h := lineEuler (jE ≫ p) r
      let g' (M : LineBundle D.subscheme) := g ((A.pullback jD).tensor M)
      let h' (M : LineBundle E.subscheme) := h (((B.tensor L).pullback jE).tensor M)
      have hg := lineEuler_isoInvariant (jD ≫ p) r
      have hh := lineEuler_isoInvariant (jE ≫ p) r
      have hDz : mixedDifference (ls.map (fun L => L.pullback jD)) g = 0 :=
        ih (jD ≫ p) r (jD ≫ i) hiD (H.pullback jD)
          (LineBundle.IsAmple.pullback_closedImmersion H hH jD) hdD _
          (by simpa using hlen')
      have hEz : mixedDifference (ls.map (fun L => L.pullback jE)) h = 0 :=
        ih (jE ≫ p) r (jE ≫ i) hiE (H.pullback jE)
          (LineBundle.IsAmple.pullback_closedImmersion H hH jE) hdE _
          (by simpa using hlen')
      have heq : tensorDifference L (lineEuler p r) =
          (fun M => g' (M.pullback jD)) - fun M => h' (M.pullback jE) := by
        funext M
        exact tensor_euler_difference_cartier_pair p r i hi L B M s t
      have hDzero := mixedDifference_pullback_tensorShift_zero ls jD g hg (A.pullback jD) hDz
      have hEzero := mixedDifference_pullback_tensorShift_zero ls jE h hh
        ((B.tensor L).pullback jE) hEz
      rw [mixedDifference_cons_commute L ls _ (lineEuler_isoInvariant p r),
        heq, mixedDifference_sub, hDzero, hEzero, sub_self]
end
end PiExponent.NumericalAmpleness
end OAI
end

-- === MOD 639: OAI.NumberTheory.PiExponent.Cohomology.MixedEulerAmpleDimension ===
section
namespace OAI
namespace PiExponent.NumericalAmpleness
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Projective
open PiExponent.SectionZeroIdeal PiExponent.ProjectiveO1
theorem mixedDifference_lineEuler_of_ample_aux (d : ℕ) :
    ∀ {X : Scheme.{0}} [IsNoetherian X]
      (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
      (H : LineBundle X), H.IsAmple → ∀ r : ℕ, d ≤ r →
      topologicalKrullDim X ≤ d → ∀ ls : List (LineBundle X), ls.length = d+1 →
      mixedDifference ls (lineEuler p r) = 0 := by
  induction d with
  | zero =>
    intro X _ p _ H hH r hr hdim ls hlen
    cases ls with
    | nil => simp at hlen
    | cons L ls =>
      have hz : ls = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
      subst ls
      funext M
      obtain ⟨e⟩ := lineBundle_trivial_of_dim_le_zero hdim L
      have he := eulerCharacteristic_iso p
        (moduleTensorIso e (Iso.refl M.sheaf) ≪≫ moduleTensorUnit M.sheaf) r
      change eulerCharacteristic p r (L.tensor M).sheaf - eulerCharacteristic p r M.sheaf = 0
      exact sub_eq_zero.mpr he
  | succ d ih =>
    intro X _ p _ H hH r hr hdim ls hlen
    cases ls with
    | nil => simp at hlen
    | cons L ls =>
      have hlen' : ls.length = d+1 := by simpa using hlen
      obtain ⟨B, s, t, hs, ht⟩ := exists_regular_twist_pair p H L hH
      let := hs
      let := ht
      let A := L.tensor B
      let D := zeroIdeal A s
      let E := zeroIdeal B t
      let jD := D.subschemeι
      let jE := E.subschemeι
      let : IsLocallyNoetherian D.subscheme := LocallyOfFiniteType.isLocallyNoetherian jD
      let : CompactSpace D.subscheme := QuasiCompact.compactSpace_of_compactSpace jD
      let : IsNoetherian D.subscheme := {}
      let : IsLocallyNoetherian E.subscheme := LocallyOfFiniteType.isLocallyNoetherian jE
      let : CompactSpace E.subscheme := QuasiCompact.compactSpace_of_compactSpace jE
      let : IsNoetherian E.subscheme := {}
      have hdD : topologicalKrullDim D.subscheme ≤ d :=
        regular_sectionZero_dimension_le A s d (by
          simpa only [Nat.cast_add, Nat.cast_one] using hdim)
      have hdE : topologicalKrullDim E.subscheme ≤ d :=
        regular_sectionZero_dimension_le B t d (by
          simpa only [Nat.cast_add, Nat.cast_one] using hdim)
      let g := lineEuler (jD ≫ p) r
      let h := lineEuler (jE ≫ p) r
      let g' (M : LineBundle D.subscheme) := g ((A.pullback jD).tensor M)
      let h' (M : LineBundle E.subscheme) := h (((B.tensor L).pullback jE).tensor M)
      have hg := lineEuler_isoInvariant (jD ≫ p) r
      have hh := lineEuler_isoInvariant (jE ≫ p) r
      have hDz : mixedDifference (ls.map (fun L => L.pullback jD)) g = 0 :=
        ih (jD ≫ p) (H.pullback jD)
          (LineBundle.IsAmple.pullback_closedImmersion H hH jD) r (by omega) hdD _
          (by simpa using hlen')
      have hEz : mixedDifference (ls.map (fun L => L.pullback jE)) h = 0 :=
        ih (jE ≫ p) (H.pullback jE)
          (LineBundle.IsAmple.pullback_closedImmersion H hH jE) r (by omega) hdE _
          (by simpa using hlen')
      have heq : tensorDifference L (lineEuler p r) =
          (fun M => g' (M.pullback jD)) - fun M => h' (M.pullback jE) := by
        funext M
        exact tensor_euler_difference_cartier_pair_of_ample p H hH r
          (hdim.trans (by exact_mod_cast hr)) L B M s t
      have hDzero := mixedDifference_pullback_tensorShift_zero ls jD g hg (A.pullback jD) hDz
      have hEzero := mixedDifference_pullback_tensorShift_zero ls jE h hh
        ((B.tensor L).pullback jE) hEz
      rw [mixedDifference_cons_commute L ls _ (lineEuler_isoInvariant p r),
        heq, mixedDifference_sub, hDzero, hEzero, sub_self]
theorem mixedDifference_lineEuler_of_ample {X : Scheme.{0}} [IsNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H : LineBundle X) (hH : H.IsAmple) (d : ℕ)
    (hdim : topologicalKrullDim X ≤ d)
    (ls : List (LineBundle X)) (hlen : ls.length = d+1) :
    mixedDifference ls (lineEuler p d) = 0 :=
  mixedDifference_lineEuler_of_ample_aux d p H hH d le_rfl hdim ls hlen
end
end PiExponent.NumericalAmpleness
end OAI
end

-- === MOD 640: OAI.NumberTheory.PiExponent.Cohomology.MixedEulerPolarization ===
section
namespace OAI
namespace PiExponent.NumericalAmpleness
noncomputable section
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry
variable {X : Scheme.{0}}
public def structureLineBundle (X : Scheme.{0}) : LineBundle X where
  sheaf := structureSheaf X
  locallyRankOne _x :=
    ⟨⊤, trivial, ⟨Scheme.Modules.restrictUnitIso (⊤ : X.Opens).ι⟩⟩
public def MixedDegreeLE (d : ℕ) (f : LineBundle X → ℤ) : Prop :=
  ∀ ls : List (LineBundle X), ls.length = d+1 → mixedDifference ls f = 0
theorem mixedDifference_perm {ls ks : List (LineBundle X)} (h : ls.Perm ks)
    (f : LineBundle X → ℤ) (hf : LineIsoInvariant f) :
    mixedDifference ls f = mixedDifference ks f := by
  induction h with
  | nil => rfl
  | cons L h ih => exact congrArg (tensorDifference L) ih
  | swap A B ls => exact tensorDifference_commute B A _ (hf.mixedDifference ls)
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂
theorem mixedDifference_iso_cons (A B : LineBundle X) (e : A.sheaf ≅ B.sheaf)
    (ls : List (LineBundle X)) (f : LineBundle X → ℤ) (hf : LineIsoInvariant f) :
    mixedDifference (A :: ls) f = mixedDifference (B :: ls) f := by
  funext M
  change mixedDifference ls f (A.tensor M) - mixedDifference ls f M =
    mixedDifference ls f (B.tensor M) - mixedDifference ls f M
  rw [(hf.mixedDifference ls) (A.tensor M) (B.tensor M)
    (moduleTensorIso e (Iso.refl M.sheaf))]
theorem MixedDegreeLE.eq_zero_of_length_lt {d : ℕ} {f : LineBundle X → ℤ}
    (hf : MixedDegreeLE d f) (ls : List (LineBundle X)) (hlen : d < ls.length) :
    mixedDifference ls f = 0 := by
  have ht : (ls.take (ls.length - (d+1))).length + (d+1) = ls.length := by
    rw [List.length_take, Nat.min_eq_left (Nat.sub_le _ _)]
    omega
  have hd : (ls.drop (ls.length - (d+1))).length = d+1 := by
    rw [List.length_drop]
    omega
  rw [← List.take_append_drop (ls.length - (d+1)) ls, mixedDifference_append, hf _ hd,
    mixedDifference_zero]
theorem mixedDifference_tensor_base_of_degree {d : ℕ} {f : LineBundle X → ℤ}
    (hf : MixedDegreeLE d f) (ls : List (LineBundle X)) (hlen : ls.length = d)
    (A M : LineBundle X) :
    mixedDifference ls f (A.tensor M) = mixedDifference ls f M := by
  have hz := congrFun (hf (A :: ls) (by simp [hlen])) M
  exact sub_eq_zero.mp hz
theorem mixedDifference_eq_structure_of_degree {d : ℕ} {f : LineBundle X → ℤ}
    (hf : LineIsoInvariant f) (hdegree : MixedDegreeLE d f)
    (ls : List (LineBundle X)) (hlen : ls.length = d) (M : LineBundle X) :
    mixedDifference ls f M = mixedDifference ls f (structureLineBundle X) := by
  have he := (hf.mixedDifference ls) (M.tensor (structureLineBundle X)) M
    (moduleTensorRightUnit M.sheaf)
  exact he.symm.trans
    (mixedDifference_tensor_base_of_degree hdegree ls hlen M (structureLineBundle X))
theorem mixedDifference_tensor_cons_of_degree {d : ℕ} {f : LineBundle X → ℤ}
    (hf : LineIsoInvariant f) (hdegree : MixedDegreeLE d f)
    (A B : LineBundle X) (ls : List (LineBundle X)) (hlen : ls.length + 1 = d) :
    mixedDifference (A.tensor B :: ls) f =
      mixedDifference (A :: ls) f + mixedDifference (B :: ls) f := by
  apply mixedDifference_tensor_cons_of_next_eq_zero A B ls f hf
  apply hdegree
  simp only [List.length_cons]
  omega
theorem mixedDifference_pow_zero_cons (L : LineBundle X) (ls : List (LineBundle X))
    (f : LineBundle X → ℤ) (hf : LineIsoInvariant f) :
    mixedDifference (L.pow 0 :: ls) f = 0 := by
  funext M
  change mixedDifference ls f ((L.pow 0).tensor M) - mixedDifference ls f M = 0
  rw [(hf.mixedDifference ls) ((L.pow 0).tensor M) M (moduleTensorUnit M.sheaf)]
  exact sub_self _
theorem mixedDifference_pow_cons_of_degree {d : ℕ} {f : LineBundle X → ℤ}
    (hf : LineIsoInvariant f) (hdegree : MixedDegreeLE d f)
    (L : LineBundle X) (n : ℕ) (ls : List (LineBundle X)) (hlen : ls.length + 1 = d) :
    mixedDifference (L.pow n :: ls) f = n • mixedDifference (L :: ls) f := by
  induction n with
  | zero => simpa only [zero_nsmul] using mixedDifference_pow_zero_cons L ls f hf
  | succ n ih =>
      rw [mixedDifference_iso_cons (L.pow (n+1)) (L.tensor (L.pow n)) (Iso.refl _) ls f hf,
        mixedDifference_tensor_cons_of_degree hf hdegree L (L.pow n) ls hlen, ih]
      rw [add_comm, succ_nsmul]
theorem mixedDifference_replicate_pow (L : LineBundle X) (f : LineBundle X → ℤ)
    (hf : LineIsoInvariant f) (k n : ℕ) :
    mixedDifference (List.replicate k L) f (L.pow n) =
      (fwdDiff (1 : ℕ))^[k] (fun j => f (L.pow j)) n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
      rw [List.replicate_succ]
      change mixedDifference (List.replicate k L) f (L.tensor (L.pow n)) -
        mixedDifference (List.replicate k L) f (L.pow n) = _
      rw [(hf.mixedDifference _) (L.tensor (L.pow n)) (L.pow (n+1)) (Iso.refl _), ih, ih]
      rw [Function.iterate_succ_apply']
      rfl
public def mixedTop (f : LineBundle X → ℤ) (ls : List (LineBundle X)) : ℤ :=
  mixedDifference ls f (structureLineBundle X)
theorem mixedTop_replicate (L : LineBundle X) (f : LineBundle X → ℤ)
    (hf : LineIsoInvariant f) (d : ℕ) :
    mixedTop f (List.replicate d L) =
      (fwdDiff (1 : ℕ))^[d] (fun n => f (L.pow n)) 0 := by
  rw [mixedTop, (hf.mixedDifference _) (structureLineBundle X) (L.pow 0) (Iso.refl _)]
  exact mixedDifference_replicate_pow L f hf d 0
theorem mixedDifference_replicate_tensor_append {d : ℕ} {f : LineBundle X → ℤ}
    (hf : LineIsoInvariant f) (hdegree : MixedDegreeLE d f)
    (A B : LineBundle X) (n : ℕ) (ls : List (LineBundle X))
    (hlen : n + ls.length = d) :
    mixedDifference (List.replicate n (A.tensor B) ++ ls) f =
      ∑ k ∈ Finset.range (n+1), n.choose k •
        mixedDifference (List.replicate k A ++ List.replicate (n-k) B ++ ls) f := by
  induction n generalizing ls with
  | zero => simp
  | succ n ih =>
      have hm (L : LineBundle X) :
          mixedDifference (L :: (List.replicate n (A.tensor B) ++ ls)) f =
            mixedDifference (List.replicate n (A.tensor B) ++ L :: ls) f :=
        mixedDifference_perm List.perm_middle.symm f hf
      rw [List.replicate_succ, List.cons_append,
        mixedDifference_tensor_cons_of_degree hf hdegree A B _ (by
          simp only [List.length_append, List.length_replicate]; omega), hm A, hm B,
        ih (A :: ls) (by simp only [List.length_cons]; omega),
        ih (B :: ls) (by simp only [List.length_cons]; omega)]
      rw [Finset.sum_choose_succ_nsmul
        (fun a b => mixedDifference (List.replicate a A ++ List.replicate b B ++ ls) f) n,
        add_comm]
      congr 1
      · apply Finset.sum_congr rfl
        intro k hk
        have hk' : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
        have he : n+1-k = (n-k)+1 := by omega
        congr 1
        apply mixedDifference_perm _ f hf
        rw [he, List.replicate_succ]
        simpa only [List.append_assoc, List.cons_append] using
          (List.perm_middle (a := B) (l₁ := List.replicate (n-k) B) (l₂ := ls)).append_left
            (List.replicate k A)
      · apply Finset.sum_congr rfl
        intro k hk
        congr 1
        apply mixedDifference_perm _ f hf
        simpa only [List.replicate_succ, List.cons_append, List.append_assoc] using
          (List.perm_middle (a := A)
            (l₁ := List.replicate k A ++ List.replicate (n-k) B) (l₂ := ls))
theorem mixedTop_tensor_binomial {d : ℕ} {f : LineBundle X → ℤ}
    (hf : LineIsoInvariant f) (hdegree : MixedDegreeLE d f) (A B : LineBundle X) :
    mixedTop f (List.replicate d (A.tensor B)) =
      ∑ k ∈ Finset.range (d+1), (d.choose k : ℤ) *
        mixedTop f (List.replicate k A ++ List.replicate (d-k) B) := by
  have he := congrFun (mixedDifference_replicate_tensor_append hf hdegree A B d [] (by simp))
    (structureLineBundle X)
  simpa only [List.append_nil, Finset.sum_apply, Pi.smul_apply, mixedTop, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply] using he
theorem mixedDifference_replicate_pow_append {d : ℕ} {f : LineBundle X → ℤ}
    (hf : LineIsoInvariant f) (hdegree : MixedDegreeLE d f)
    (L : LineBundle X) (n k : ℕ) (ls : List (LineBundle X)) (hlen : k + ls.length = d) :
    mixedDifference (List.replicate k (L.pow n) ++ ls) f =
      n^k • mixedDifference (List.replicate k L ++ ls) f := by
  induction k generalizing ls with
  | zero => simp
  | succ k ih =>
      rw [List.replicate_succ, List.cons_append,
        mixedDifference_pow_cons_of_degree hf hdegree L n _ (by
          simp only [List.length_append, List.length_replicate]; omega)]
      rw [mixedDifference_perm
        (List.perm_middle (a := L) (l₁ := List.replicate k (L.pow n)) (l₂ := ls)).symm f hf,
        ih (L :: ls) (by simp only [List.length_cons]; omega)]
      rw [mixedDifference_perm
        (List.perm_middle (a := L) (l₁ := List.replicate k L) (l₂ := ls)) f hf,
        smul_smul, pow_succ']
      rfl
theorem mixedTop_two_powers {d : ℕ} {f : LineBundle X → ℤ}
    (hf : LineIsoInvariant f) (hdegree : MixedDegreeLE d f)
    (A B : LineBundle X) (a b k l : ℕ) (hlen : k+l=d) :
    mixedTop f (List.replicate k (A.pow a) ++ List.replicate l (B.pow b)) =
      (a : ℤ)^k * (b : ℤ)^l * mixedTop f (List.replicate k A ++ List.replicate l B) := by
  have he : mixedDifference (List.replicate k (A.pow a) ++ List.replicate l (B.pow b)) f =
      (a^k * b^l) • mixedDifference (List.replicate k A ++ List.replicate l B) f := by
    rw [mixedDifference_replicate_pow_append hf hdegree A a k _ (by simpa using hlen),
      mixedDifference_perm List.perm_append_comm f hf,
      mixedDifference_replicate_pow_append hf hdegree B b l _ (by
        simp only [List.length_replicate]; omega),
      mixedDifference_perm List.perm_append_comm f hf, smul_smul]
  have hev := congrFun he (structureLineBundle X)
  simpa only [Pi.smul_apply, mixedTop, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply,
    Nat.cast_mul, Nat.cast_pow, mul_assoc] using hev
theorem mixedTop_tensor_powers_binomial {d : ℕ} {f : LineBundle X → ℤ}
    (hf : LineIsoInvariant f) (hdegree : MixedDegreeLE d f)
    (A B : LineBundle X) (a b : ℕ) :
    mixedTop f (List.replicate d ((A.pow a).tensor (B.pow b))) =
      ∑ k ∈ Finset.range (d+1), (d.choose k : ℤ) * (a : ℤ)^k * (b : ℤ)^(d-k) *
        mixedTop f (List.replicate k A ++ List.replicate (d-k) B) := by
  rw [mixedTop_tensor_binomial hf hdegree]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [mixedTop_two_powers hf hdegree A B a b k (d-k) (by omega)]
  ring
theorem mixedDifference_two_powers_append {d : ℕ} {f : LineBundle X → ℤ}
    (hf : LineIsoInvariant f) (hdegree : MixedDegreeLE d f)
    (A B : LineBundle X) (a b k l : ℕ) (ls : List (LineBundle X))
    (hlen : k+l+ls.length=d) :
    mixedDifference (List.replicate k (A.pow a) ++ List.replicate l (B.pow b) ++ ls) f =
      (a^k * b^l) • mixedDifference (List.replicate k A ++ List.replicate l B ++ ls) f := by
  have hswap (as bs : List (LineBundle X)) :
      mixedDifference (as ++ bs ++ ls) f = mixedDifference (bs ++ as ++ ls) f :=
    mixedDifference_perm (List.perm_append_comm.append_right ls) f hf
  rw [List.append_assoc,
    mixedDifference_replicate_pow_append hf hdegree A a k _ (by
      simp only [List.length_append, List.length_replicate]; omega),
    ← List.append_assoc, hswap,
    List.append_assoc,
    mixedDifference_replicate_pow_append hf hdegree B b l _ (by
      simp only [List.length_append, List.length_replicate]; omega),
    ← List.append_assoc, hswap, smul_smul]
theorem mixedTop_tensor_powers_binomial_append {d : ℕ} {f : LineBundle X → ℤ}
    (hf : LineIsoInvariant f) (hdegree : MixedDegreeLE d f)
    (A B : LineBundle X) (a b n : ℕ) (ls : List (LineBundle X))
    (hlen : n+ls.length=d) :
    mixedTop f (List.replicate n ((A.pow a).tensor (B.pow b)) ++ ls) =
      ∑ k ∈ Finset.range (n+1), (n.choose k : ℤ) * (a : ℤ)^k * (b : ℤ)^(n-k) *
        mixedTop f (List.replicate k A ++ List.replicate (n-k) B ++ ls) := by
  have hsum := congrFun
    (mixedDifference_replicate_tensor_append hf hdegree (A.pow a) (B.pow b) n ls hlen)
    (structureLineBundle X)
  change mixedDifference _ f (structureLineBundle X) = _
  rw [hsum]
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [mixedDifference_two_powers_append hf hdegree A B a b k (n-k) ls (by omega)]
  simp only [Pi.smul_apply, mixedTop, nsmul_eq_mul, Pi.mul_apply, Nat.cast_mul, Nat.cast_pow,
    Pi.pow_apply, Pi.natCast_apply]
  ring
end
end PiExponent.NumericalAmpleness
end OAI
end

-- === MOD 641: OAI.NumberTheory.PiExponent.Cohomology.MixedEulerRestriction ===
section
namespace OAI
namespace PiExponent.NumericalAmpleness
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry
open PiExponent.SectionZeroIdeal
variable {X : Scheme.{0}}
theorem tensor_euler_difference_regular_section
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H : LineBundle X) (hH : H.IsAmple) (d : ℕ)
    (hdim : topologicalKrullDim X ≤ d+1)
    (A M : LineBundle X) (s : GlobalSections X A.sheaf) [Mono s] :
    lineEuler p (d+1) (A.tensor M) - lineEuler p (d+1) M =
      lineEuler ((zeroIdeal A s).subschemeι ≫ p) d
        ((A.pullback (zeroIdeal A s).subschemeι).tensor
          (M.pullback (zeroIdeal A s).subschemeι)) := by
  let D := zeroIdeal A s
  let j := D.subschemeι
  have hHD := LineBundle.IsAmple.pullback_closedImmersion H hH j
  have hdimD := regular_sectionZero_dimension_le A s d hdim
  let e0 : ((A.pow 0).tensor M).sheaf ≅ M.sheaf := moduleTensorUnit M.sheaf
  let e1 : ((A.pow 1).tensor M).sheaf ≅ (A.tensor M).sheaf :=
    moduleTensorIso (moduleTensorRightUnit A.sheaf) (Iso.refl M.sheaf)
  have he := regular_mixedCartierPower_euler_difference p A M s 0 (d+1)
    (fun q _ => line_cohomology_finite_of_ample_all p H hH ((A.pow 0).tensor M) q)
    (fun q _ => line_cohomology_finite_of_ample_all p H hH ((A.pow 1).tensor M) q)
    (fun q _ => line_cohomology_finite_of_ample_all (j ≫ p) (H.pullback j) hHD
      (((A.pow 1).tensor M).pullback j) q)
    (lineBundle_cohomology_zero_of_dimension_le (d+1) p H hH ((A.pow 0).tensor M)
      (by simpa only [Nat.cast_add, Nat.cast_one] using hdim) (d+1+1) (by omega))
    (lineBundle_cohomology_zero_of_dimension_le d (j ≫ p) (H.pullback j) hHD
      (((A.pow 1).tensor M).pullback j) hdimD (d+1) (by omega))
  rw [eulerCharacteristic_iso p e0 (d+1), eulerCharacteristic_iso p e1 (d+1)] at he
  have hR := eulerCharacteristic_iso (j ≫ p)
    ((Scheme.Modules.pullback j).mapIso e1 ≪≫ PiExponentSeshadri.PullbackTensor.iso j A M) d
  simp only [Nat.add_sub_cancel, Nat.zero_add] at he
  exact he.trans hR
theorem mixedDifference_cartier_restriction
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H : LineBundle X) (hH : H.IsAmple) (d : ℕ)
    (hdim : topologicalKrullDim X ≤ d+1)
    (A : LineBundle X) (s : GlobalSections X A.sheaf) [Mono s]
    (ls : List (LineBundle X)) (M : LineBundle X) :
    mixedDifference (A :: ls) (lineEuler p (d+1)) M =
      mixedDifference (ls.map (fun L => L.pullback (zeroIdeal A s).subschemeι))
        (lineEuler ((zeroIdeal A s).subschemeι ≫ p) d)
        ((A.pullback (zeroIdeal A s).subschemeι).tensor
          (M.pullback (zeroIdeal A s).subschemeι)) := by
  let j := (zeroIdeal A s).subschemeι
  let g := lineEuler (j ≫ p) d
  have hg := lineEuler_isoInvariant (j ≫ p) d
  have he : tensorDifference A (lineEuler p (d+1)) =
      fun N => g ((A.pullback j).tensor (N.pullback j)) := by
    funext N
    exact tensor_euler_difference_regular_section p H hH d hdim A N s
  rw [mixedDifference_cons_commute A ls _ (lineEuler_isoInvariant p (d+1)), he,
    mixedDifference_pullback ls j _ (hg.tensorShift (A.pullback j)) M,
    mixedDifference_tensorShift _ g hg (A.pullback j) (M.pullback j)]
theorem mixedTop_cartier_restriction [IsNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H : LineBundle X) (hH : H.IsAmple) (d : ℕ)
    (hdim : topologicalKrullDim X ≤ d+1)
    (A : LineBundle X) (s : GlobalSections X A.sheaf) [Mono s]
    (ls : List (LineBundle X)) (hlen : ls.length = d) :
    mixedTop (lineEuler p (d+1)) (A :: ls) =
      mixedTop (lineEuler ((zeroIdeal A s).subschemeι ≫ p) d)
        (ls.map (fun L => L.pullback (zeroIdeal A s).subschemeι)) := by
  let D := zeroIdeal A s
  let j := D.subschemeι
  let : IsLocallyNoetherian D.subscheme := LocallyOfFiniteType.isLocallyNoetherian j
  let : CompactSpace D.subscheme := QuasiCompact.compactSpace_of_compactSpace j
  let : IsNoetherian D.subscheme := {}
  have hHD := LineBundle.IsAmple.pullback_closedImmersion H hH j
  have hdimD := regular_sectionZero_dimension_le A s d hdim
  have hdeg : MixedDegreeLE d (lineEuler (j ≫ p) d) :=
    mixedDifference_lineEuler_of_ample (j ≫ p) (H.pullback j) hHD d hdimD
  unfold mixedTop
  rw [mixedDifference_cartier_restriction p H hH d hdim A s ls]
  exact mixedDifference_eq_structure_of_degree (lineEuler_isoInvariant (j ≫ p) d)
    hdeg _ (by simpa using hlen) _
theorem mixedTop_power_cartier_restriction [IsNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H : LineBundle X) (hH : H.IsAmple) (d : ℕ)
    (hdim : topologicalKrullDim X ≤ d+1)
    (A : LineBundle X) (n : ℕ) (s : GlobalSections X (A.pow n).sheaf) [Mono s]
    (ls : List (LineBundle X)) (hlen : ls.length = d) :
    (n : ℤ) * mixedTop (lineEuler p (d+1)) (A :: ls) =
      mixedTop (lineEuler ((zeroIdeal (A.pow n) s).subschemeι ≫ p) d)
        (ls.map (fun L => L.pullback (zeroIdeal (A.pow n) s).subschemeι)) := by
  have hdegree : MixedDegreeLE (d+1) (lineEuler p (d+1)) :=
    mixedDifference_lineEuler_of_ample p H hH (d+1)
      (by simpa only [Nat.cast_add, Nat.cast_one] using hdim)
  have he := congrFun (mixedDifference_pow_cons_of_degree (lineEuler_isoInvariant p (d+1))
    hdegree A n ls (by omega)) (structureLineBundle X)
  have hscale : mixedTop (lineEuler p (d+1)) (A.pow n :: ls) =
      (n : ℤ) * mixedTop (lineEuler p (d+1)) (A :: ls) := by
    simpa only [Pi.smul_apply, nsmul_eq_mul, mixedTop, Pi.mul_apply, Pi.natCast_apply] using he
  rw [← hscale]
  exact mixedTop_cartier_restriction p H hH d hdim (A.pow n) s ls hlen
end
end PiExponent.NumericalAmpleness
end OAI
end

-- === MOD 642: OAI.NumberTheory.PiExponent.Cohomology.MixedEulerPositivity ===
section
namespace OAI
namespace PiExponent.NumericalAmpleness
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry
open PiExponent.SectionZeroIdeal
theorem exists_positive_power_regular_section {X : Scheme.{0}} [IsNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (A : LineBundle X) (hA : A.IsAmple) :
    ∃ n : ℕ, 0 < n ∧ ∃ s : GlobalSections X (A.pow n).sheaf, Mono s := by
  obtain ⟨N, hN⟩ := GeneratorsSectionCover.ample_eventual_fin_section_cover A hA
  obtain ⟨k, s, hs⟩ := hN (N+1) (by omega)
  obtain ⟨t, ht⟩ := exists_mono_section_of_finite_cover p (A.pow (N+1)) s hs
  exact ⟨N+1, by omega, t, ht⟩
theorem mixedTop_pos_of_ample_aux (d : ℕ) :
    ∀ {X : Scheme.{0}} [IsNoetherian X] [Nonempty X]
      (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
      (H : LineBundle X), H.IsAmple → topologicalKrullDim X = d →
      ∀ ls : List (LineBundle X), ls.length = d →
      (∀ L ∈ ls, L.IsAmple) → 0 < mixedTop (lineEuler p d) ls := by
  induction d with
  | zero =>
    intro X _ _ p _ H hH hdim ls hlen hamp
    have hz : ls = [] := List.length_eq_zero_iff.mp hlen
    subst ls
    let : Finite X := finite_of_dim_le_zero hdim.le
    exact CurveDegree.finite_nonempty_euler_pos p 0
  | succ d ih =>
    intro X _ _ p _ H hH hdim ls hlen hamp
    cases ls with
    | nil => simp at hlen
    | cons A ls =>
      have hlen' : ls.length = d := by simpa using hlen
      have hA : A.IsAmple := hamp A (by simp)
      obtain ⟨n, hn, s, hs⟩ := exists_positive_power_regular_section p A hA
      let := hs
      have hAn : (A.pow n).IsAmple := hA.pow n hn
      let D := zeroIdeal (A.pow n) s
      let j := D.subschemeι
      have hd := regular_ample_sectionZero_dimension p (A.pow n) hAn s d hdim
      let : Nonempty D.subscheme := hd.1
      let : IsLocallyNoetherian D.subscheme := LocallyOfFiniteType.isLocallyNoetherian j
      let : CompactSpace D.subscheme := QuasiCompact.compactSpace_of_compactSpace j
      let : IsNoetherian D.subscheme := {}
      have hHD := LineBundle.IsAmple.pullback_closedImmersion H hH j
      have hpos := ih (j ≫ p) (H.pullback j) hHD hd.2
        (ls.map (fun L => L.pullback j)) (by simpa using hlen') (by
          intro L hL
          obtain ⟨M, hM, rfl⟩ := List.mem_map.mp hL
          exact LineBundle.IsAmple.pullback_closedImmersion M (hamp M (by simp [hM])) j)
      have hrestrict := mixedTop_cartier_restriction p H hH d
        (by simpa only [Nat.cast_add, Nat.cast_one] using hdim.le)
        (A.pow n) s ls hlen'
      have hdeg : MixedDegreeLE (d+1) (lineEuler p (d+1)) :=
        mixedDifference_lineEuler_of_ample p H hH (d+1) hdim.le
      have hscale := congrFun (mixedDifference_pow_cons_of_degree
        (lineEuler_isoInvariant p (d+1)) hdeg A n ls (by omega)) (structureLineBundle X)
      have he : mixedTop (lineEuler p (d+1)) (A.pow n :: ls) =
          (n : ℤ) * mixedTop (lineEuler p (d+1)) (A :: ls) := by
        simpa only [Pi.smul_apply, nsmul_eq_mul, mixedTop, Pi.mul_apply, Pi.natCast_apply] using hscale
      have hmul : 0 < (n : ℤ) * mixedTop (lineEuler p (d+1)) (A :: ls) := by
        rw [← he, hrestrict]
        exact hpos
      exact (mul_pos_iff_of_pos_left (by exact_mod_cast hn : (0 : ℤ) < n)).mp hmul
theorem mixedTop_pos_of_ample {X : Scheme.{0}} [IsNoetherian X] [Nonempty X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H : LineBundle X) (hH : H.IsAmple) (d : ℕ)
    (hdim : topologicalKrullDim X = d)
    (ls : List (LineBundle X)) (hlen : ls.length = d) (hamp : ∀ L ∈ ls, L.IsAmple) :
    0 < mixedTop (lineEuler p d) ls :=
  mixedTop_pos_of_ample_aux d p H hH hdim ls hlen hamp
theorem topEuler_pos_of_ample {X : Scheme.{0}} [IsNoetherian X] [Nonempty X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (A : LineBundle X) (hA : A.IsAmple) (d : ℕ)
    (hdim : topologicalKrullDim X = d) :
    0 < (fwdDiff (1 : ℕ))^[d] (fun n => eulerCharacteristic p d (A.pow n).sheaf) 0 := by
  have h := mixedTop_pos_of_ample p A hA d hdim (List.replicate d A) (by simp)
    (by intro L hL; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hL; exact hA)
  rwa [mixedTop_replicate A _ (lineEuler_isoInvariant p d) d] at h
end
end PiExponent.NumericalAmpleness
end OAI
end

-- === MOD 643: OAI.NumberTheory.PiExponent.Geometry.GeneralCartierDegreeLength ===
section
namespace OAI
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
namespace PiExponent.GeneralCartierDegreeLength
theorem cartier_euler_difference_eq_sum_local_lengths
    {X : Scheme.{0}}
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (M N : LineBundle X) (φ : M.sheaf ⟶ N.sheaf) [Mono φ]
    (I : X.IdealSheafData) [Finite I.subscheme]
    (heq : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧
      ∃ e : M.sheaf.restrict U.1.ι ≅ O U.1.toScheme,
      ∃ d : N.sheaf.restrict U.1.ι ≅ O U.1.toScheme,
        I.ideal U = Ideal.span {U.1.topIso.hom
          (endValue (e.inv ≫ (Scheme.Modules.restrictFunctor U.1.ι).map φ ≫ d.hom))})
    (hfiniteM : ∀ n ≤ 1, letI := Module.compHom (cohomology M.sheaf n) (baseScalars p)
      FiniteDimensional ℂ (cohomology M.sheaf n))
    (hfiniteN : ∀ n ≤ 1, letI := Module.compHom (cohomology N.sheaf n) (baseScalars p)
      FiniteDimensional ℂ (cohomology N.sheaf n))
    [Subsingleton (cohomology M.sheaf 2)] :
    letI : Fintype I.subscheme := Fintype.ofFinite _
    eulerCharacteristic p 1 N.sheaf - eulerCharacteristic p 1 M.sheaf =
      ∑ x : I.subscheme,
        ((Module.length (I.subscheme.presheaf.stalk x)
          (I.subscheme.presheaf.stalk x)).toNat : ℤ) := by
  let : Fintype I.subscheme := Fintype.ofFinite _
  obtain ⟨hz, hseq⟩ := PiExponentSeshadri.CartierSequence.exact p M N φ I heq
  have hfiniteZ (n : ℕ) (_hn : n ≤ 1) :=
    PiExponentSeshadri.FiniteSupport.finite_line_pushforward_finiteDimensional
      I.subschemeι p (N.pullback I.subschemeι) n
  have h := eulerCharacteristic_add p hseq 1 hfiniteM hfiniteN hfiniteZ
  have hdiff : eulerCharacteristic p 1 N.sheaf - eulerCharacteristic p 1 M.sheaf =
      eulerCharacteristic p 1
        ((Scheme.Modules.pushforward I.subschemeι).obj
          ((Scheme.Modules.pullback I.subschemeι).obj N.sheaf)) := by
    exact sub_eq_iff_eq_add.mpr (by simpa [add_comm] using h)
  exact hdiff.trans
    (PiExponentSeshadri.FiniteSupport.finite_line_euler_eq_sum_stalk_lengths
      I.subschemeι p (N.pullback I.subschemeι) 1)
theorem finite_zeroIdeal_of_mono {X : Scheme.{0}}
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (hd : topologicalKrullDim X ≤ 1)
    (L : LineBundle X) (s : GlobalSections X L.sheaf) [Mono s] :
    Finite (PiExponent.SectionZeroIdeal.zeroIdeal L s).subscheme := by
  let I := PiExponent.SectionZeroIdeal.zeroIdeal L s
  let q := I.subschemeι ≫ p
  let : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian q
  let : CompactSpace I.subscheme := QuasiCompact.compactSpace_of_compactSpace q
  let : IsNoetherian I.subscheme := {}
  exact PiExponent.NumericalAmpleness.finite_of_dim_le_zero
    (PiExponent.NumericalAmpleness.regular_sectionZero_dimension_le L s 0 (by simpa using hd))
theorem regular_section_tensor_euler_eq_sum_local_lengths {X : Scheme.{0}}
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (hd : topologicalKrullDim X ≤ 1)
    (L M : LineBundle X) (s : GlobalSections X L.sheaf) [Mono s]
    (hfiniteM : ∀ n ≤ 1, letI := Module.compHom (cohomology M.sheaf n) (baseScalars p)
      FiniteDimensional ℂ (cohomology M.sheaf n))
    (hfiniteLM : ∀ n ≤ 1, letI := Module.compHom (cohomology (L.tensor M).sheaf n) (baseScalars p)
      FiniteDimensional ℂ (cohomology (L.tensor M).sheaf n))
    [Subsingleton (cohomology M.sheaf 2)] :
    letI : Finite (PiExponent.SectionZeroIdeal.zeroIdeal L s).subscheme :=
      finite_zeroIdeal_of_mono p hd L s
    letI : Fintype (PiExponent.SectionZeroIdeal.zeroIdeal L s).subscheme := Fintype.ofFinite _
    eulerCharacteristic p 1 (L.tensor M).sheaf - eulerCharacteristic p 1 M.sheaf =
      ∑ x : (PiExponent.SectionZeroIdeal.zeroIdeal L s).subscheme,
        ((Module.length
          ((PiExponent.SectionZeroIdeal.zeroIdeal L s).subscheme.presheaf.stalk x)
          ((PiExponent.SectionZeroIdeal.zeroIdeal L s).subscheme.presheaf.stalk x)).toNat : ℤ) := by
  let I := PiExponent.SectionZeroIdeal.zeroIdeal L s
  let : Finite I.subscheme := finite_zeroIdeal_of_mono p hd L s
  let : Fintype I.subscheme := Fintype.ofFinite _
  let φ := PiExponent.CartierPowerFrames.sectionMultiplyLeft L.sheaf M.sheaf s
  let : Mono (moduleTensorMap s (𝟙 M.sheaf)) := moduleTensorMap_mono s M
  have hmono : Mono φ := mono_comp _ _
  refine @cartier_euler_difference_eq_sum_local_lengths X p inferInstance M (L.tensor M)
    φ hmono I inferInstance ?_ hfiniteM hfiniteLM inferInstance
  intro x
  obtain ⟨U,hx,⟨e⟩,⟨f⟩⟩ := common_affine_frames L M x
  refine ⟨U,hx,f,PiExponent.CartierPowerFrames.tensorFrame L.sheaf M.sheaf U.1 e f,?_⟩
  exact (PiExponent.SectionZeroIdeal.zeroIdeal_on_frame L s U e).trans
    (PiExponent.CartierPowerFrames.tensor_multiply_ideal L.sheaf M.sheaf s U e f).symm
end PiExponent.GeneralCartierDegreeLength
end
end OAI
end

-- === MOD 644: OAI.NumberTheory.PiExponent.Cohomology.CurveRegularEuler ===
section
namespace OAI
namespace PiExponent.CurveCycle
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry
theorem regular_section_tensor_euler_eq_lengths {X : Scheme.{0}} [Nonempty X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (hd : topologicalKrullDim X ≤ 1)
    (H : LineBundle X) (hH : H.IsAmple)
    (L M : LineBundle X) (s : GlobalSections X L.sheaf) [Mono s] :
    letI : Finite (SectionZeroIdeal.zeroIdeal L s).subscheme :=
      GeneralCartierDegreeLength.finite_zeroIdeal_of_mono p hd L s
    letI : Fintype (SectionZeroIdeal.zeroIdeal L s).subscheme := Fintype.ofFinite _
    eulerCharacteristic p 1 (L.tensor M).sheaf - eulerCharacteristic p 1 M.sheaf =
      ∑ x : (SectionZeroIdeal.zeroIdeal L s).subscheme,
        ((Module.length
          ((SectionZeroIdeal.zeroIdeal L s).subscheme.presheaf.stalk x)
          ((SectionZeroIdeal.zeroIdeal L s).subscheme.presheaf.stalk x)).toNat : ℤ) := by
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  let := GeometrySupport.LineBundleCoherent.lineBundle_isFinitePresentation M
  let := GeometrySupport.LineBundleCoherent.lineBundle_isFinitePresentation (L.tensor M)
  let : Subsingleton (cohomology M.sheaf 2) := ⟨fun a b =>
    (NumericalAmpleness.lineBundle_cohomology_zero_of_dimension_le 1 p H hH M hd
      2 (by omega) a).trans
    (NumericalAmpleness.lineBundle_cohomology_zero_of_dimension_le 1 p H hH M hd
      2 (by omega) b).symm⟩
  exact GeneralCartierDegreeLength.regular_section_tensor_euler_eq_sum_local_lengths
    p hd L M s
    (fun q _ => AmpleCohomologyFinite.cohomology_finite_of_ample p H hH M.sheaf q)
    (fun q _ => AmpleCohomologyFinite.cohomology_finite_of_ample p H hH (L.tensor M).sheaf q)
end
end PiExponent.CurveCycle
end OAI
end

-- === MOD 645: OAI.NumberTheory.PiExponent.Cohomology.CurveTensorEuler ===
section
namespace OAI
namespace PiExponent.CurveCycle
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry
theorem regular_tensor_euler_add {X : Scheme.{0}} [Nonempty X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (hd : topologicalKrullDim X ≤ 1) (H : LineBundle X) (hH : H.IsAmple)
    (L M : LineBundle X) (s : GlobalSections X L.sheaf) [Mono s] :
    eulerCharacteristic p 1 (L.tensor M).sheaf - eulerCharacteristic p 1 M.sheaf =
      eulerCharacteristic p 1 L.sheaf - eulerCharacteristic p 1 (structureSheaf X) := by
  have hM := regular_section_tensor_euler_eq_lengths p hd H hH L M s
  have hO := regular_section_tensor_euler_eq_lengths p hd H hH L (L.pow 0) s
  have he := eulerCharacteristic_iso p (moduleTensorRightUnit L.sheaf) 1
  change eulerCharacteristic p 1 (L.tensor (L.pow 0)).sheaf =
    eulerCharacteristic p 1 L.sheaf at he
  rw [he] at hO
  exact hM.trans hO.symm
theorem tensor_euler_add {X : Scheme.{0}} [IsNoetherian X] [Nonempty X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (hd : topologicalKrullDim X ≤ 1) (H : LineBundle X) (hH : H.IsAmple)
    (L M : LineBundle X) :
    eulerCharacteristic p 1 (L.tensor M).sheaf - eulerCharacteristic p 1 M.sheaf =
      eulerCharacteristic p 1 L.sheaf - eulerCharacteristic p 1 (structureSheaf X) := by
  obtain ⟨B,s,t,hs,ht⟩ := NumericalAmpleness.exists_regular_twist_pair p H L hH
  let : Mono s := hs
  let : Mono t := ht
  have h₁ := regular_tensor_euler_add p hd H hH (L.tensor B) M s
  have h₂ := regular_tensor_euler_add p hd H hH B L t
  have h₃ := regular_tensor_euler_add p hd H hH B (L.tensor M) t
  have hc := eulerCharacteristic_iso p (moduleTensorComm L.sheaf B.sheaf) 1
  change eulerCharacteristic p 1 (L.tensor B).sheaf =
    eulerCharacteristic p 1 (B.tensor L).sheaf at hc
  have ha := eulerCharacteristic_iso p
    (moduleTensorIso (moduleTensorComm L.sheaf B.sheaf) (Iso.refl M.sheaf) ≪≫
      lineTensorAssoc B L M) 1
  change eulerCharacteristic p 1 ((L.tensor B).tensor M).sheaf =
    eulerCharacteristic p 1 (B.tensor (L.tensor M)).sheaf at ha
  omega
end
end PiExponent.CurveCycle
end OAI
end

-- === MOD 646: OAI.NumberTheory.PiExponent.Geometry.SectionZeroStalk ===
section
namespace OAI
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
namespace PiExponent.SectionZeroStalk
theorem stalkMap_ker_eq_map_affine_ker
    {X Y : Scheme} (f : Y ⟶ X) [IsClosedImmersion f]
    (U : X.Opens) (hU : IsAffineOpen U) (y : Y) (hy : f y ∈ U) :
    RingHom.ker (f.stalkMap y).hom =
      (RingHom.ker (f.app U).hom).map (X.presheaf.germ U (f y) hy).hom := by
  let V := f ⁻¹ᵁ U
  have hV : IsAffineOpen V := hU.preimage f
  let q := hU.primeIdealOf ⟨f y, hy⟩
  let p := hV.primeIdealOf ⟨y, hy⟩
  let φ := (f.app U).hom
  let := X.presheaf.algebra_section_stalk ⟨f y, hy⟩
  let := Y.presheaf.algebra_section_stalk (⟨y, hy⟩ : V)
  let := hU.isLocalization_stalk ⟨f y, hy⟩
  let := hV.isLocalization_stalk ⟨y, hy⟩
  have hqp : p.asIdeal.comap φ = q.asIdeal := by
    have h := IsAffineOpen.comap_primeIdealOf_appLE U hU V hV le_rfl hy (f := f)
    simpa only [V, Scheme.Hom.appLE_eq_app, PrimeSpectrum.comap_asIdeal, φ, p, q] using congrArg PrimeSpectrum.asIdeal h
  have hmon : q.asIdeal.primeCompl.map φ = p.asIdeal.primeCompl := by
    simpa only [hqp] using p.asIdeal.map_primeCompl_comap_of_surjective φ (f.app_surjective U hU)
  have hf : (f.stalkMap y).hom =
      (IsLocalization.map (Y.presheaf.stalk y) φ
        (hmon.symm ▸ q.asIdeal.primeCompl.le_comap_map) : X.presheaf.stalk (f y) →+* Y.presheaf.stalk y) := by
    apply IsLocalization.ringHom_ext q.asIdeal.primeCompl
    ext a
    rw [RingHom.comp_apply, RingHom.comp_apply, IsLocalization.map_eq]
    exact Scheme.Hom.germ_stalkMap_apply f U y hy a
  rw [hf, IsLocalization.ker_map (Y.presheaf.stalk y) φ hmon]
  rfl
variable {X : Scheme.{0}}
theorem zero_stalk_kernel (L : LineBundle X) (s : GlobalSections X L.sheaf)
    (U : X.affineOpens) (e : L.sheaf.restrict U.1.ι ≅ O U.1.toScheme)
    (y : (SectionZeroIdeal.zeroIdeal L s).subscheme)
    (hy : (SectionZeroIdeal.zeroIdeal L s).subschemeι y ∈ U.1) :
    RingHom.ker ((SectionZeroIdeal.zeroIdeal L s).subschemeι.stalkMap y).hom =
      Ideal.span {(X.presheaf.germ U.1 _ hy)
        (U.1.topIso.hom (coefficient e (restrictSection U.1.ι s)))} := by
  rw [stalkMap_ker_eq_map_affine_ker _ U.1 U.2 y hy,
    (SectionZeroIdeal.zeroIdeal L s).ker_subschemeι_app U,
    SectionZeroIdeal.zeroIdeal_on_frame L s U e,
    Ideal.map_span, Set.image_singleton]
public def sectionGerm (L : LineBundle X) (s : GlobalSections X L.sheaf)
    (U : X.affineOpens) (e : L.sheaf.restrict U.1.ι ≅ O U.1.toScheme)
    (x : X) (hx : x ∈ U.1) : X.presheaf.stalk x :=
  (X.presheaf.germ U.1 x hx) (U.1.topIso.hom (coefficient e (restrictSection U.1.ι s)))
public def zeroStalkQuotientEquiv (L : LineBundle X) (s : GlobalSections X L.sheaf)
    (U : X.affineOpens) (e : L.sheaf.restrict U.1.ι ≅ O U.1.toScheme)
    (y : (SectionZeroIdeal.zeroIdeal L s).subscheme)
    (hy : (SectionZeroIdeal.zeroIdeal L s).subschemeι y ∈ U.1) :
    (X.presheaf.stalk ((SectionZeroIdeal.zeroIdeal L s).subschemeι y) ⧸
      Ideal.span {sectionGerm L s U e _ hy}) ≃+*
      (SectionZeroIdeal.zeroIdeal L s).subscheme.presheaf.stalk y :=
  (Ideal.quotEquivOfEq (zero_stalk_kernel L s U e y hy).symm).trans
    (RingHom.quotientKerEquivOfSurjective
      ((SectionZeroIdeal.zeroIdeal L s).subschemeι.stalkMap_surjective y))
theorem intrinsic_length_eq_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) : Module.length A A = Module.length B B := by
  apply WithBot.coe_injective
  rw [Module.coe_length, Module.coe_length]
  exact Order.krullDim_eq_of_orderIso e.idealComapOrderIso.symm
theorem sectionGerm_ne_zero [IsIntegral X]
    (L : LineBundle X) (s : GlobalSections X L.sheaf) (hs : s ≠ 0)
    (U : X.affineOpens) (e : L.sheaf.restrict U.1.ι ≅ O U.1.toScheme)
    (x : X) (hx : x ∈ U.1) : sectionGerm L s U e x hx ≠ 0 := by
  let : Nonempty U.1.toScheme := ⟨⟨x,hx⟩⟩
  intro h
  have hg : U.1.topIso.hom (coefficient e (restrictSection U.1.ι s)) = 0 :=
    (map_eq_zero_iff _ (germ_injective_of_isIntegral X x hx)).mp h
  have hc : coefficient e (restrictSection U.1.ι s) = 0 :=
    (map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso U.1.topIso.hom).injective).mp hg
  apply hs
  apply L.restricted_coefficient_injective U.1.ι e
  exact hc.trans ((congrArg (coefficient e)
    (restrictSection_zero (M := L.sheaf) U.1.ι)).trans (coefficient_zero e)).symm
theorem zero_stalk_length_eq_order [IsIntegral X]
    (L : LineBundle X) (s : GlobalSections X L.sheaf) (hs : s ≠ 0)
    (U : X.affineOpens) (e : L.sheaf.restrict U.1.ι ≅ O U.1.toScheme)
    (y : (SectionZeroIdeal.zeroIdeal L s).subscheme)
    (hy : (SectionZeroIdeal.zeroIdeal L s).subschemeι y ∈ U.1)
    [IsDiscreteValuationRing (X.presheaf.stalk ((SectionZeroIdeal.zeroIdeal L s).subschemeι y))] :
    Module.length ((SectionZeroIdeal.zeroIdeal L s).subscheme.presheaf.stalk y)
      ((SectionZeroIdeal.zeroIdeal L s).subscheme.presheaf.stalk y) =
      IsDiscreteValuationRing.addVal
        (X.presheaf.stalk ((SectionZeroIdeal.zeroIdeal L s).subschemeι y))
        (sectionGerm L s U e _ hy) := by
  let A := X.presheaf.stalk ((SectionZeroIdeal.zeroIdeal L s).subschemeι y)
  let c : A := sectionGerm L s U e _ hy
  have hlen := intrinsic_length_eq_of_ringEquiv (zeroStalkQuotientEquiv L s U e y hy)
  have hsc : Module.length A (A ⧸ Ideal.span {c}) =
      Module.length (A ⧸ Ideal.span {c}) (A ⧸ Ideal.span {c}) :=
    Module.length_eq_of_surjective (M := A ⧸ Ideal.span {c}) Ideal.Quotient.mk_surjective
  exact hlen.symm.trans (hsc.symm.trans
    (CurveLocalOrder.length_quotient_span_eq_addVal (sectionGerm_ne_zero L s hs U e _ hy)))
end PiExponent.SectionZeroStalk
end
end OAI
end

-- === MOD 647: OAI.NumberTheory.PiExponent.Geometry.CurveLocalAssociativity ===
section
namespace OAI
namespace PiExponent.CurveCycle
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
open PiExponentJets.W28.LocalIntersection
open scoped nonZeroDivisors
theorem stalk_krullDimLE_one (X : Scheme.{0})
    (hd : topologicalKrullDim X ≤ 1) (x : X) :
    Ring.KrullDimLE 1 (X.presheaf.stalk x) := by
  apply Ring.krullDimLE_iff.mpr
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  exact (X.fromSpecStalk x).isEmbedding.isInducing.topologicalKrullDim_le.trans hd
theorem sectionGerm_nonZeroDivisor {X : Scheme.{0}}
    (L : LineBundle X) (s : GlobalSections X L.sheaf) [Mono s]
    (U : X.affineOpens) (e : L.sheaf.restrict U.1.ι ≅ O U.1.toScheme)
    (x : X) (hx : x ∈ U.1) :
    SectionZeroStalk.sectionGerm L s U e x hx ∈ nonZeroDivisors (X.presheaf.stalk x) := by
  let := X.presheaf.algebra_section_stalk (⟨x,hx⟩ : U.1)
  let := U.2.isLocalization_stalk (⟨x,hx⟩ : U.1)
  exact IsLocalization.nonZeroDivisors_le_comap
    ((U.2.primeIdealOf ⟨x,hx⟩).asIdeal.primeCompl) (X.presheaf.stalk x)
    (NumericalAmpleness.section_affine_coefficient_nonZeroDivisor L s U e)
theorem zero_stalk_length_eq_minimalPrimeCutSum {X : Scheme.{0}}
    [IsLocallyNoetherian X] (hd : topologicalKrullDim X ≤ 1)
    (L : LineBundle X) (s : GlobalSections X L.sheaf) [Mono s]
    (U : X.affineOpens) (e : L.sheaf.restrict U.1.ι ≅ O U.1.toScheme)
    (y : (SectionZeroIdeal.zeroIdeal L s).subscheme)
    (hy : (SectionZeroIdeal.zeroIdeal L s).subschemeι y ∈ U.1) :
    Module.length ((SectionZeroIdeal.zeroIdeal L s).subscheme.presheaf.stalk y)
      ((SectionZeroIdeal.zeroIdeal L s).subscheme.presheaf.stalk y) =
    minimalPrimeCutSum (⊥ : Ideal
      (X.presheaf.stalk ((SectionZeroIdeal.zeroIdeal L s).subschemeι y)))
      (SectionZeroStalk.sectionGerm L s U e _ hy) := by
  let x := (SectionZeroIdeal.zeroIdeal L s).subschemeι y
  let A := X.presheaf.stalk x
  let c : A := SectionZeroStalk.sectionGerm L s U e x hy
  let := stalk_krullDimLE_one X hd x
  have hlen := SectionZeroStalk.intrinsic_length_eq_of_ringEquiv
    (SectionZeroStalk.zeroStalkQuotientEquiv L s U e y hy)
  have hsc : Module.length A (A ⧸ Ideal.span {c}) =
      Module.length (A ⧸ Ideal.span {c}) (A ⧸ Ideal.span {c}) :=
    Module.length_eq_of_surjective (M := A ⧸ Ideal.span {c}) Ideal.Quotient.mk_surjective
  exact hlen.symm.trans (hsc.symm.trans
    (regular_ring_onecut_length c (sectionGerm_nonZeroDivisor L s U e x hy)))
theorem zero_stalk_length_ne_top {X : Scheme.{0}} [IsLocallyNoetherian X]
    (hd : topologicalKrullDim X ≤ 1)
    (L : LineBundle X) (s : GlobalSections X L.sheaf) [Mono s]
    (y : (SectionZeroIdeal.zeroIdeal L s).subscheme) :
    Module.length ((SectionZeroIdeal.zeroIdeal L s).subscheme.presheaf.stalk y)
      ((SectionZeroIdeal.zeroIdeal L s).subscheme.presheaf.stalk y) ≠ ⊤ := by
  let x := (SectionZeroIdeal.zeroIdeal L s).subschemeι y
  obtain ⟨V,hxV,⟨eV⟩⟩ := L.locallyRankOne x
  obtain ⟨W,hW,hxW,hWV⟩ := exists_isAffineOpen_mem_and_subset hxV
  let U : X.affineOpens := ⟨W,hW⟩
  let e := restrictOpenFrame hWV eV
  let A := X.presheaf.stalk x
  let c : A := SectionZeroStalk.sectionGerm L s U e x hxW
  let := stalk_krullDimLE_one X hd x
  have hfinite : IsFiniteLength A (A ⧸ Ideal.span {c}) :=
    isFiniteLength_quotient_span_singleton A (sectionGerm_nonZeroDivisor L s U e x hxW)
  have hsc : Module.length A (A ⧸ Ideal.span {c}) =
      Module.length (A ⧸ Ideal.span {c}) (A ⧸ Ideal.span {c}) :=
    Module.length_eq_of_surjective (M := A ⧸ Ideal.span {c}) Ideal.Quotient.mk_surjective
  have hlen := SectionZeroStalk.intrinsic_length_eq_of_ringEquiv
    (SectionZeroStalk.zeroStalkQuotientEquiv L s U e y hxW)
  rw [← hlen,← hsc]
  exact Module.length_ne_top_iff.mpr hfinite
end
end PiExponent.CurveCycle
end OAI
end

-- === MOD 648: OAI.NumberTheory.PiExponent.Geometry.CurveComponentStalks ===
section
namespace OAI
namespace PiExponent.CurveCycle
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Topology
theorem generic_iff_no_proper_generalization {T : Type*} [TopologicalSpace T] [QuasiSober T]
    (x : T) : x ∈ genericPoints T ↔ ∀ y : T, y ⤳ x → x ⤳ y := by
  constructor
  · intro hx y hy
    apply specializes_iff_closure_subset.mpr
    exact hx.2 isIrreducible_singleton.closure hy.closure_subset
  · intro hx
    let C : irreducibleComponents T :=
      ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩
    let y := (genericPoints.ofComponent C).val
    have hy : y ⤳ x := (genericPoints.isGenericPoint_ofComponent C).specializes
      mem_irreducibleComponent
    have he : closure ({x} : Set T) = C.val := by
      apply Set.Subset.antisymm
      · exact closure_minimal (Set.singleton_subset_iff.mpr mem_irreducibleComponent)
          (isClosed_of_mem_irreducibleComponents C.val C.property)
      · rw [← (genericPoints.isGenericPoint_ofComponent C).def]
        exact (hx y hy).closure_subset
    change closure ({x} : Set T) ∈ irreducibleComponents T
    rw [he]
    exact C.property
theorem generic_embedding_iff {T S : Type*} [TopologicalSpace T] [QuasiSober T]
    [TopologicalSpace S] [QuasiSober S] {f : S → T} (hf : IsEmbedding f)
    (hstable : ∀ y : S, ∀ x : T, x ⤳ f y → x ∈ Set.range f) (y : S) :
    y ∈ genericPoints S ↔ f y ∈ genericPoints T := by
  rw [generic_iff_no_proper_generalization, generic_iff_no_proper_generalization]
  constructor
  · intro hy x hx
    obtain ⟨z,rfl⟩ := hstable y x hx
    exact (hy z (hf.isInducing.specializes_iff.mp hx)).map hf.continuous
  · intro hy z hz
    exact hf.isInducing.specializes_iff.mp (hy (f z) (hz.map hf.continuous))
public def genericPointsEmbeddingEquiv {T S : Type*} [TopologicalSpace T] [QuasiSober T]
    [TopologicalSpace S] [QuasiSober S] {f : S → T} (hf : IsEmbedding f)
    (hstable : ∀ y : S, ∀ x : T, x ⤳ f y → x ∈ Set.range f) :
    genericPoints S ≃ {x : genericPoints T // x.val ∈ Set.range f} := by
  let g : genericPoints S → {x : genericPoints T // x.val ∈ Set.range f} := fun y =>
    ⟨⟨f y.val, (generic_embedding_iff hf hstable y.val).mp y.property⟩, ⟨y.val,rfl⟩⟩
  apply Equiv.ofBijective g
  constructor
  · intro x y h
    exact Subtype.ext (hf.injective (congrArg (fun z => z.val.val) h))
  · intro x
    obtain ⟨y,hy⟩ := x.property
    have hgen : y ∈ genericPoints S :=
      (generic_embedding_iff hf hstable y).mpr (hy ▸ x.val.property)
    exact ⟨⟨y,hgen⟩, Subtype.ext (Subtype.ext hy)⟩
public def minimalPrimesGenericEquiv (A : CommRingCat) :
    minimalPrimes A ≃ genericPoints (Spec A) where
  toFun P := ⟨⟨P.val,P.property.1.1⟩, by
    change closure ({⟨P.val,P.property.1.1⟩} : Set (PrimeSpectrum A)) ∈
      irreducibleComponents (PrimeSpectrum A)
    rw [← PrimeSpectrum.vanishingIdeal_mem_minimalPrimes,
      PrimeSpectrum.vanishingIdeal_singleton]
    exact P.property⟩
  invFun y := ⟨y.val.asIdeal, by
    rw [← PrimeSpectrum.vanishingIdeal_singleton y.val]
    exact PrimeSpectrum.vanishingIdeal_mem_minimalPrimes.mpr y.property⟩
  left_inv P := rfl
  right_inv y := by rfl
theorem fromSpecStalk_generizing (X : Scheme.{0}) (x : X)
    (y : Spec (X.presheaf.stalk x)) (z : X) (hz : z ⤳ X.fromSpecStalk x y) :
    z ∈ Set.range (X.fromSpecStalk x) := by
  rw [Scheme.range_fromSpecStalk]
  have hy : X.fromSpecStalk x y ⤳ x := by
    have hmem : X.fromSpecStalk x y ∈ Set.range (X.fromSpecStalk x) := ⟨y,rfl⟩
    rw [Scheme.range_fromSpecStalk] at hmem
    exact hmem
  exact hz.trans hy
public def genericPointsThroughEquiv (X : Scheme.{0}) (x : X) :
    {y : genericPoints X // y.val ∈ Set.range (X.fromSpecStalk x)} ≃
      {C : irreducibleComponents X // x ∈ C.val} where
  toFun y := ⟨genericPoints.component y.val, by
    have hmem : y.val.val ⤳ x :=
      (congrArg (fun S : Set X => y.val.val ∈ S)
        (Scheme.range_fromSpecStalk (X := X) (x := x))).mp y.property
    exact hmem.mem_closure⟩
  invFun C := ⟨genericPoints.ofComponent C.val, by
    rw [Scheme.range_fromSpecStalk]
    exact (genericPoints.isGenericPoint_ofComponent C.val).specializes C.property⟩
  left_inv y := by
    apply Subtype.ext
    exact genericPoints.ofComponent_component y.val
  right_inv C := by
    apply Subtype.ext
    exact genericPoints.component_ofComponent C.val
public def stalkMinimalPrimesEquivComponentsThrough (X : Scheme.{0}) (x : X) :
    minimalPrimes (X.presheaf.stalk x) ≃
      {C : irreducibleComponents X // x ∈ C.val} :=
  (minimalPrimesGenericEquiv (X.presheaf.stalk x)).trans
    ((genericPointsEmbeddingEquiv (X.fromSpecStalk x).isEmbedding
      (fromSpecStalk_generizing X x)).trans (genericPointsThroughEquiv X x))
theorem stalkMinimalPrimesEquivComponentsThrough_point (X : Scheme.{0}) (x : X)
    (P : minimalPrimes (X.presheaf.stalk x)) :
    X.fromSpecStalk x (⟨P.val,P.property.1.1⟩ : Spec (X.presheaf.stalk x)) =
      (genericPoints.ofComponent
        (stalkMinimalPrimesEquivComponentsThrough X x P).val).val := by
  symm
  exact congrArg Subtype.val (genericPoints.ofComponent_component
    ((genericPointsEmbeddingEquiv (X.fromSpecStalk x).isEmbedding
      (fromSpecStalk_generizing X x))
        (minimalPrimesGenericEquiv (X.presheaf.stalk x) P)).val)
end
end PiExponent.CurveCycle
end OAI
end

-- === MOD 649: OAI.NumberTheory.PiExponent.Geometry.ReducedComponentStalk ===
section
namespace OAI
namespace PiExponent.CurveCycle
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Topology
theorem reducedComponentι_range (X : Scheme.{0}) (C : irreducibleComponents X) :
    Set.range (reducedComponentι X C) = C.val := by
  let Z : Closeds X := ⟨C.val, isClosed_of_mem_irreducibleComponents C.val C.property⟩
  let I : X.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal Z
  exact I.range_subschemeι.trans (Scheme.IdealSheafData.coe_support_vanishingIdeal Z)
theorem reducedComponentι_mem (X : Scheme.{0}) (C : irreducibleComponents X)
    (z : reducedComponent X C) : reducedComponentι X C z ∈ C.val := by
  rw [← reducedComponentι_range]
  exact ⟨z,rfl⟩
theorem reducedComponentι_genericPoint (X : Scheme.{0}) (C : irreducibleComponents X) :
    reducedComponentι X C (genericPoint (reducedComponent X C)) =
      (genericPoints.ofComponent C).val := by
  have hgen : IsGenericPoint
      (reducedComponentι X C (genericPoint (reducedComponent X C))) C.val := by
    change closure {_} = C.val
    rw [← Set.image_singleton, (reducedComponentι X C).isClosedEmbedding.closure_image_eq,
      genericPoint_closure, Set.image_univ, reducedComponentι_range]
  exact hgen.eq (genericPoints.isGenericPoint_ofComponent C)
theorem fromSpecStalk_bot_eq_genericPoint (Y : Scheme.{0}) [IsIntegral Y] (z : Y) :
    Y.fromSpecStalk z (⟨⊥,inferInstance⟩ : Spec (Y.presheaf.stalk z)) = genericPoint Y := by
  have hbot : (⊥ : Ideal (Y.presheaf.stalk z)) ∈ minimalPrimes (Y.presheaf.stalk z) := by
    rw [IsDomain.minimalPrimes_eq_singleton_bot]
    exact Set.mem_singleton _
  have hgen := (generic_embedding_iff (Y.fromSpecStalk z).isEmbedding
    (fromSpecStalk_generizing Y z) (⟨⊥,inferInstance⟩ : Spec (Y.presheaf.stalk z))).mp
      (minimalPrimesGenericEquiv (Y.presheaf.stalk z) ⟨⊥,hbot⟩).property
  rwa [genericPoints_eq_singleton, Set.mem_singleton_iff] at hgen
public def reducedComponentStalkPrime (X : Scheme.{0}) (C : irreducibleComponents X)
    (z : reducedComponent X C) : minimalPrimes (X.presheaf.stalk (reducedComponentι X C z)) :=
  (stalkMinimalPrimesEquivComponentsThrough X (reducedComponentι X C z)).symm
    ⟨C,reducedComponentι_mem X C z⟩
theorem reducedComponentι_stalkMap_ker (X : Scheme.{0}) (C : irreducibleComponents X)
    (z : reducedComponent X C) :
    RingHom.ker ((reducedComponentι X C).stalkMap z).hom =
      (reducedComponentStalkPrime X C z).val := by
  let i := reducedComponentι X C
  let q : Spec (X.presheaf.stalk (i z)) :=
    ⟨RingHom.ker (i.stalkMap z).hom, RingHom.ker_isPrime _⟩
  let P := reducedComponentStalkPrime X C z
  have hq : X.fromSpecStalk (i z) q = (genericPoints.ofComponent C).val := by
    have hnat := congrArg (fun f : Spec ((reducedComponent X C).presheaf.stalk z) ⟶ X =>
      f (⟨⊥,inferInstance⟩ : Spec ((reducedComponent X C).presheaf.stalk z)))
      (Scheme.SpecMap_stalkMap_fromSpecStalk (f := i) (x := z))
    change X.fromSpecStalk (i z) q =
      i ((reducedComponent X C).fromSpecStalk z (⟨⊥,inferInstance⟩ :
        Spec ((reducedComponent X C).presheaf.stalk z))) at hnat
    rw [hnat, fromSpecStalk_bot_eq_genericPoint]
    exact reducedComponentι_genericPoint X C
  have hP : X.fromSpecStalk (i z) (⟨P.val,P.property.1.1⟩ : Spec (X.presheaf.stalk (i z))) =
      (genericPoints.ofComponent C).val := by
    simpa only [P,i,reducedComponentStalkPrime,Equiv.apply_symm_apply] using
      stalkMinimalPrimesEquivComponentsThrough_point X (i z) P
  exact congrArg PrimeSpectrum.asIdeal
    ((X.fromSpecStalk (i z)).isEmbedding.injective (hq.trans hP.symm))
public def reducedComponentStalkQuotientEquiv (X : Scheme.{0}) (C : irreducibleComponents X)
    (z : reducedComponent X C) :
    (X.presheaf.stalk (reducedComponentι X C z)) ⧸
      (reducedComponentStalkPrime X C z).val ≃+*
        (reducedComponent X C).presheaf.stalk z :=
  (Ideal.quotEquivOfEq (reducedComponentι_stalkMap_ker X C z).symm).trans
    (((reducedComponentι X C).stalkMap z).hom.quotientKerEquivOfSurjective
      ((reducedComponentι X C).stalkMap_surjective z))
@[simp]
theorem reducedComponentStalkQuotientEquiv_mk (X : Scheme.{0})
    (C : irreducibleComponents X) (z : reducedComponent X C)
    (a : X.presheaf.stalk (reducedComponentι X C z)) :
    reducedComponentStalkQuotientEquiv X C z
      (Ideal.Quotient.mk (reducedComponentStalkPrime X C z).val a) =
        (reducedComponentι X C).stalkMap z a := by
  simp only [reducedComponentStalkQuotientEquiv, RingEquiv.trans_apply,
    Ideal.quotEquivOfEq_mk, RingHom.quotientKerEquivOfSurjective_apply_mk]
theorem reducedComponentι_stalkMap_ne_zero (X : Scheme.{0})
    (C : irreducibleComponents X) (z : reducedComponent X C)
    (a : X.presheaf.stalk (reducedComponentι X C z)) (ha : a ∈ nonZeroDivisors _) :
    (reducedComponentι X C).stalkMap z a ≠ 0 := by
  intro h
  have hmem : a ∈ (reducedComponentStalkPrime X C z).val := by
    rw [← reducedComponentι_stalkMap_ker]
    exact h
  exact notMem_nonZeroDivisors_of_mem_mem_minimalPrimes
    hmem (reducedComponentStalkPrime X C z).property ha
end
end PiExponent.CurveCycle
end OAI
end

-- === MOD 650: OAI.NumberTheory.PiExponent.Approximation.RegularComponentSection ===
section
namespace OAI
namespace PiExponent.CurveCycle
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Topology
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
open PiExponent.SectionZeroStalk
variable {X Y : Scheme.{0}}
theorem exists_pullback_frame_sectionGerm (f : Y ⟶ X) [IsAffineHom f]
    (L : LineBundle X) (s : GlobalSections X L.sheaf) (U : X.affineOpens)
    (e : L.sheaf.restrict U.1.ι ≅ O U.1.toScheme) :
    ∃ eF : (L.pullback f).sheaf.restrict (f ⁻¹ᵁ U.1).ι ≅ O (f ⁻¹ᵁ U.1).toScheme,
      ∀ (y : Y) (hy : f y ∈ U.1),
        sectionGerm (L.pullback f) (pullbackSection f s)
          ⟨f ⁻¹ᵁ U.1, U.2.preimage f⟩ eF y hy =
        f.stalkMap y (sectionGerm L s U e (f y) hy) := by
  obtain ⟨eF, he⟩ := exists_restricted_pullback_frame f U.1 e s
  refine ⟨eF, ?_⟩
  intro y hy
  have hr (a : Γ(U.1.toScheme, ⊤)) :
      (f ⁻¹ᵁ U.1).topIso.hom ((f ∣_ U.1).appTop a) =
        f.app U.1 (U.1.topIso.hom a) := by
    change (f ⁻¹ᵁ U.1).topIso.hom ((f ∣_ U.1).app ⊤ a) = _
    rw [← Scheme.Hom.resLE_eq_morphismRestrict, Scheme.Hom.resLE_app_top]
    simp only [Scheme.Hom.appLE_eq_app]
    exact CategoryTheory.congr_fun (f ⁻¹ᵁ U.1).topIso.inv_hom_id _
  unfold sectionGerm
  erw [he, hr, Scheme.Hom.germ_stalkMap_apply]
private theorem sectionGerm_zero (L : LineBundle X) (U : X.affineOpens)
    (e : L.sheaf.restrict U.1.ι ≅ O U.1.toScheme) (x : X) (hx : x ∈ U.1) :
    sectionGerm L 0 U e x hx = 0 := by
  simp only [sectionGerm]
  erw [restrictSection_zero, coefficient, CategoryTheory.Limits.zero_comp]
  simp only [endValue]
  change X.presheaf.germ U.1 x hx (U.1.topIso.hom 0) = 0
  simp only [map_zero]
theorem regular_component_section_ne_zero (X : Scheme.{0}) (C : irreducibleComponents X)
    (L : LineBundle X) (s : GlobalSections X L.sheaf) [Mono s] :
    pullbackSection (reducedComponentι X C) s ≠ 0 := by
  let f := reducedComponentι X C
  let z : reducedComponent X C := genericPoint (reducedComponent X C)
  obtain ⟨U, hz, ⟨e⟩, _⟩ := common_affine_frames L L (f z)
  obtain ⟨eF, heF⟩ := exists_pullback_frame_sectionGerm f L s U e
  have hne := reducedComponentι_stalkMap_ne_zero X C z
    (sectionGerm L s U e (f z) hz) (sectionGerm_nonZeroDivisor L s U e (f z) hz)
  intro hs
  apply hne
  rw [← heF z hz, hs]
  exact sectionGerm_zero _ _ _ _ _
theorem regular_component_section_mono (X : Scheme.{0}) (C : irreducibleComponents X)
    (L : LineBundle X) (s : GlobalSections X L.sheaf) [Mono s] :
    Mono (pullbackSection (reducedComponentι X C) s) :=
  (L.pullback (reducedComponentι X C)).mono_section _
    (regular_component_section_ne_zero X C L s)
end
end PiExponent.CurveCycle
end OAI
end

-- === MOD 651: OAI.NumberTheory.PiExponent.Geometry.FromSpecStalkLocalIso ===
section
namespace OAI
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace PiExponent
universe u
theorem specMap_stalkMap_isIso_of_isLocalization
    (R S : CommRingCat.{u}) [Algebra R S] (M : Submonoid R)
    [IsLocalization M S] (y : Spec S) :
    IsIso ((Spec.map (CommRingCat.ofHom (algebraMap R S))).stalkMap y) := by
  let e := IsLocalization.algEquiv M (Localization M) S
  have he : IsIso (CommRingCat.ofHom e.toRingHom) :=
    inferInstanceAs (IsIso e.toRingEquiv.toCommRingCatIso.hom)
  have hmap : IsIso (Spec.map (CommRingCat.ofHom e.toRingHom)) := inferInstance
  have hstalk : IsIso ((Spec.map (CommRingCat.ofHom e.toRingHom)).stalkMap y) :=
    inferInstance
  have h : Spec.map (CommRingCat.ofHom (algebraMap R S)) =
      Spec.map (CommRingCat.ofHom e.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R (Localization M))) := by
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    exact e.toAlgHom.comp_algebraMap.symm
  rw [h, Scheme.Hom.stalkMap_comp]
  have hloc : IsIso ((Spec.map (CommRingCat.ofHom
      (algebraMap R (Localization M)))).stalkMap
        (Spec.map (CommRingCat.ofHom e.toRingHom) y)) :=
    isIso_SpecMap_stakMap_localization R M _
  exact (asIso ((Spec.map (CommRingCat.ofHom
      (algebraMap R (Localization M)))).stalkMap
        (Spec.map (CommRingCat.ofHom e.toRingHom) y)) ≪≫
    asIso ((Spec.map (CommRingCat.ofHom e.toRingHom)).stalkMap y)).isIso_hom
public instance fromSpecStalk_stalkMap_isIso (X : Scheme.{u}) (x : X)
    (y : Spec (X.presheaf.stalk x)) :
    IsIso ((X.fromSpecStalk x).stalkMap y) := by
  obtain ⟨U, hU, hxU, _⟩ := exists_isAffineOpen_mem_and_subset
    (TopologicalSpace.Opens.mem_top x)
  rw [← hU.fromSpecStalk_eq_fromSpecStalk hxU, IsAffineOpen.fromSpecStalk,
    Scheme.Hom.stalkMap_comp]
  let : Algebra Γ(X, U) (X.presheaf.stalk x) :=
    (X.presheaf.germ U x hxU).hom.toAlgebra
  have := hU.isLocalization_stalk ⟨x, hxU⟩
  have : IsIso ((Spec.map (X.presheaf.germ U x hxU)).stalkMap y) :=
    specMap_stalkMap_isIso_of_isLocalization Γ(X, U) (X.presheaf.stalk x)
      (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl y
  exact (asIso (hU.fromSpec.stalkMap ((Spec.map (X.presheaf.germ U x hxU)) y)) ≪≫
    asIso ((Spec.map (X.presheaf.germ U x hxU)).stalkMap y)).isIso_hom
public def fromSpecStalkStalkIso (X : Scheme.{u}) (x : X)
    (y : Spec (X.presheaf.stalk x)) :
    X.presheaf.stalk (X.fromSpecStalk x y) ≅
      (Spec (X.presheaf.stalk x)).presheaf.stalk y :=
  asIso ((X.fromSpecStalk x).stalkMap y)
end PiExponent
end
end OAI
end

-- === MOD 652: OAI.NumberTheory.PiExponent.Geometry.CurveLocalMultiplicity ===
section
namespace OAI
namespace PiExponent.CurveCycle
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
theorem componentMultiplicity_cast {X : Scheme.{0}} [IsLocallyNoetherian X]
    (C : irreducibleComponents X) :
    (componentMultiplicity X C : ℕ∞) =
      Module.length (X.presheaf.stalk (genericPoints.ofComponent C).val)
        (X.presheaf.stalk (genericPoints.ofComponent C).val) := by
  let x := (genericPoints.ofComponent C).val
  let : IsArtinianRing (X.presheaf.stalk x) :=
    generic_stalk_isArtinian x (genericPoints.ofComponent C).property
  exact ENat.natCast_toNat Module.length_ne_top
public def localMinimalPrimeGenericStalkIso (X : Scheme.{0}) (x : X)
    (P : minimalPrimes (X.presheaf.stalk x)) :
    letI : P.val.IsPrime := P.property.1.1
    X.presheaf.stalk (genericPoints.ofComponent
      (stalkMinimalPrimesEquivComponentsThrough X x P).val).val ≅
      CommRingCat.of (Localization.AtPrime P.val) := by
  let y : Spec (X.presheaf.stalk x) := ⟨P.val,P.property.1.1⟩
  let e := (PiExponent.fromSpecStalkStalkIso X x y) ≪≫
    (Spec.stalkIso (X.presheaf.stalk x) y)
  simpa only [y,stalkMinimalPrimesEquivComponentsThrough_point] using e
theorem localMinimalPrime_length_eq_componentMultiplicity
    {X : Scheme.{0}} [IsLocallyNoetherian X] (x : X)
    (P : minimalPrimes (X.presheaf.stalk x)) :
    letI : P.val.IsPrime := P.property.1.1
    Module.length (Localization.AtPrime P.val) (Localization.AtPrime P.val) =
      (componentMultiplicity X (stalkMinimalPrimesEquivComponentsThrough X x P).val : ℕ∞) := by
  let : P.val.IsPrime := P.property.1.1
  rw [componentMultiplicity_cast]
  exact (SectionZeroStalk.intrinsic_length_eq_of_ringEquiv
    (localMinimalPrimeGenericStalkIso X x P).commRingCatIsoToRingEquiv).symm
end
end PiExponent.CurveCycle
end OAI
end

-- === MOD 653: OAI.NumberTheory.PiExponent.Geometry.CurveComponentLocalLengths ===
section
namespace OAI
namespace PiExponent.CurveCycle
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentJets.W28.LocalIntersection
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
public instance finite_componentsThrough {X : Scheme.{0}} [IsLocallyNoetherian X] (x : X) :
    Finite {C : irreducibleComponents X // x ∈ C.val} := by
  let : Finite (minimalPrimes (X.presheaf.stalk x)) :=
    ((⊥ : Ideal (X.presheaf.stalk x)).finite_minimalPrimes_of_isNoetherianRing _).to_subtype
  exact Finite.of_equiv _ (stalkMinimalPrimesEquivComponentsThrough X x)
public def componentLocalPrime (X : Scheme.{0}) (x : X)
    (C : {C : irreducibleComponents X // x ∈ C.val}) :
    Ideal (X.presheaf.stalk x) :=
  ((stalkMinimalPrimesEquivComponentsThrough X x).symm C).val
public def componentLocalCutLength (X : Scheme.{0}) (x : X)
    (C : {C : irreducibleComponents X // x ∈ C.val})
    (c : X.presheaf.stalk x) : ℕ∞ :=
  Module.length (X.presheaf.stalk x)
    ((X.presheaf.stalk x) ⧸ (componentLocalPrime X x C ⊔ Ideal.span {c}))
theorem minimalPrimeCutSum_eq_component_sum {X : Scheme.{0}} [IsLocallyNoetherian X]
    (x : X) (c : X.presheaf.stalk x) :
    letI : Fintype {C : irreducibleComponents X // x ∈ C.val} := Fintype.ofFinite _
    minimalPrimeCutSum (⊥ : Ideal (X.presheaf.stalk x)) c =
      ∑ C : {C : irreducibleComponents X // x ∈ C.val},
        (componentMultiplicity X C.val : ℕ∞) * componentLocalCutLength X x C c := by
  classical
  let : Fintype {C : irreducibleComponents X // x ∈ C.val} := Fintype.ofFinite _
  let : Fintype (minimalPrimes (X.presheaf.stalk x)) :=
    ((⊥ : Ideal (X.presheaf.stalk x)).finite_minimalPrimes_of_isNoetherianRing _).fintype
  unfold minimalPrimeCutSum
  apply Fintype.sum_equiv (stalkMinimalPrimesEquivComponentsThrough X x)
  intro P
  let : P.val.IsPrime := P.property.1.1
  rw [Ideal.map_bot]
  have hlength := SectionZeroStalk.intrinsic_length_eq_of_ringEquiv
    (RingEquiv.quotientBot (Localization.AtPrime P.val))
  have hsc : Module.length (Localization.AtPrime P.val)
      (Localization.AtPrime P.val ⧸ (⊥ : Ideal (Localization.AtPrime P.val))) =
      Module.length (Localization.AtPrime P.val ⧸ (⊥ : Ideal (Localization.AtPrime P.val)))
        (Localization.AtPrime P.val ⧸ (⊥ : Ideal (Localization.AtPrime P.val))) :=
    Module.length_eq_of_surjective (M := Localization.AtPrime P.val ⧸
      (⊥ : Ideal (Localization.AtPrime P.val))) Ideal.Quotient.mk_surjective
  rw [hsc,hlength,localMinimalPrime_length_eq_componentMultiplicity x P]
  congr 1
  exact (congrArg (fun Q : minimalPrimes (X.presheaf.stalk x) =>
    Module.length (X.presheaf.stalk x)
      ((X.presheaf.stalk x) ⧸ (Q.val ⊔ Ideal.span {c})))
    ((stalkMinimalPrimesEquivComponentsThrough X x).symm_apply_apply P)).symm
theorem zero_stalk_length_eq_component_sum {X : Scheme.{0}} [IsLocallyNoetherian X]
    (hd : topologicalKrullDim X ≤ 1)
    (L : LineBundle X) (s : GlobalSections X L.sheaf) [Mono s]
    (U : X.affineOpens) (e : L.sheaf.restrict U.1.ι ≅ O U.1.toScheme)
    (y : (SectionZeroIdeal.zeroIdeal L s).subscheme)
    (hy : (SectionZeroIdeal.zeroIdeal L s).subschemeι y ∈ U.1) :
    let x := (SectionZeroIdeal.zeroIdeal L s).subschemeι y
    letI : Fintype {C : irreducibleComponents X // x ∈ C.val} := Fintype.ofFinite _
    Module.length ((SectionZeroIdeal.zeroIdeal L s).subscheme.presheaf.stalk y)
      ((SectionZeroIdeal.zeroIdeal L s).subscheme.presheaf.stalk y) =
      ∑ C : {C : irreducibleComponents X // x ∈ C.val},
        (componentMultiplicity X C.val : ℕ∞) * componentLocalCutLength X x C
          (SectionZeroStalk.sectionGerm L s U e x hy) := by
  exact (zero_stalk_length_eq_minimalPrimeCutSum hd L s U e y hy).trans
    (minimalPrimeCutSum_eq_component_sum _ _)
end
end PiExponent.CurveCycle
end OAI
end

-- === MOD 654: OAI.NumberTheory.PiExponent.Geometry.CurveComponentZeroPoints ===
section
namespace OAI
namespace PiExponent.CurveCycle
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.SectionOpens
open PiExponent.SectionZeroIdeal
public def componentZeroToGlobal {X : Scheme.{0}} (L : LineBundle X)
    (s : GlobalSections X L.sheaf) (C : irreducibleComponents X)
    (z : (zeroIdeal (L.pullback (reducedComponentι X C))
      (pullbackSection (reducedComponentι X C) s)).subscheme) :
    (zeroIdeal L s).subscheme := by
  let i := reducedComponentι X C
  let J := zeroIdeal (L.pullback i) (pullbackSection i s)
  refine ⟨i (J.subschemeι z), ?_⟩
  have hz := z.property
  change J.subschemeι z ∈ (J.support : Set (reducedComponent X C)) at hz
  change i (J.subschemeι z) ∈ ((zeroIdeal L s).support : Set X)
  erw [zeroIdeal_support (L.pullback i) (pullbackSection i s)] at hz
  erw [zeroIdeal_support L s]
  change J.subschemeι z ∉ isoOpen (pullbackSection i s) at hz
  rw [pullback_isoOpen_eq L s i] at hz
  exact hz
theorem componentZeroToGlobal_mem {X : Scheme.{0}} (L : LineBundle X)
    (s : GlobalSections X L.sheaf) (C : irreducibleComponents X)
    (z : (zeroIdeal (L.pullback (reducedComponentι X C))
      (pullbackSection (reducedComponentι X C) s)).subscheme) :
    (zeroIdeal L s).subschemeι (componentZeroToGlobal L s C z) ∈ C.val :=
  reducedComponentι_mem X C _
public def componentZeroPointEquiv {X : Scheme.{0}} (L : LineBundle X)
    (s : GlobalSections X L.sheaf) (C : irreducibleComponents X) :
    (zeroIdeal (L.pullback (reducedComponentι X C))
      (pullbackSection (reducedComponentι X C) s)).subscheme ≃
    {y : (zeroIdeal L s).subscheme // (zeroIdeal L s).subschemeι y ∈ C.val} := by
  let i := reducedComponentι X C
  let I := zeroIdeal L s
  let J := zeroIdeal (L.pullback i) (pullbackSection i s)
  let g : J.subscheme → {y : I.subscheme // I.subschemeι y ∈ C.val} :=
    fun z => ⟨componentZeroToGlobal L s C z,componentZeroToGlobal_mem L s C z⟩
  apply Equiv.ofBijective g
  constructor
  · intro z w h
    apply J.subschemeι.isEmbedding.injective
    apply i.isEmbedding.injective
    exact congrArg (fun q => I.subschemeι q.val) h
  · intro y
    have hymem : I.subschemeι y.val ∈ Set.range i := by
      rw [reducedComponentι_range]
      exact y.property
    obtain ⟨z,hz⟩ := hymem
    have hzJ : z ∈ (J.support : Set (reducedComponent X C)) := by
      erw [zeroIdeal_support (L.pullback i) (pullbackSection i s)]
      change z ∉ isoOpen (pullbackSection i s)
      rw [pullback_isoOpen_eq L s i]
      change i z ∉ isoOpen s
      rw [hz]
      have hy := y.val.property
      change I.subschemeι y.val ∈ (I.support : Set X) at hy
      erw [zeroIdeal_support L s] at hy
      exact hy
    refine ⟨⟨z,hzJ⟩, ?_⟩
    apply Subtype.ext
    apply I.subschemeι.isEmbedding.injective
    exact hz
public instance finite_componentZero {X : Scheme.{0}} (L : LineBundle X)
    (s : GlobalSections X L.sheaf) (C : irreducibleComponents X)
    [Finite (zeroIdeal L s).subscheme] :
    Finite (zeroIdeal (L.pullback (reducedComponentι X C))
      (pullbackSection (reducedComponentι X C) s)).subscheme :=
  Finite.of_equiv _ (componentZeroPointEquiv L s C).symm
end
end PiExponent.CurveCycle
end OAI
end

-- === MOD 655: OAI.NumberTheory.PiExponent.Geometry.CurveCutQuotient ===
section
namespace OAI
namespace PiExponent.CurveCycle
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
public def cutQuotientEquivOfSurjective {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : Function.Surjective f) (a : A) :
    A ⧸ (RingHom.ker f ⊔ Ideal.span {a}) ≃+* B ⧸ Ideal.span {f a} := by
  let g := (Ideal.Quotient.mk (Ideal.span {f a})).comp f
  have hg : Function.Surjective g := Ideal.Quotient.mk_surjective.comp hf
  have hk : RingHom.ker g = RingHom.ker f ⊔ Ideal.span {a} := by
    have he : RingHom.ker g = (Ideal.span {f a}).comap f := by
      ext b
      change Ideal.Quotient.mk (Ideal.span {f a}) (f b) = 0 ↔ f b ∈ Ideal.span {f a}
      exact Ideal.Quotient.eq_zero_iff_mem
    rw [he]
    rw [← Set.image_singleton, ← Ideal.map_span, Ideal.comap_map_of_surjective f hf]
    rw [← RingHom.ker_eq_comap_bot,sup_comm]
  exact (Ideal.quotEquivOfEq hk.symm).trans (g.quotientKerEquivOfSurjective hg)
theorem cut_length_eq_of_surjective {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : Function.Surjective f) (a : A) :
    Module.length A (A ⧸ (RingHom.ker f ⊔ Ideal.span {a})) =
      Module.length B (B ⧸ Ideal.span {f a}) := by
  have hA : Module.length A (A ⧸ (RingHom.ker f ⊔ Ideal.span {a})) =
      Module.length (A ⧸ (RingHom.ker f ⊔ Ideal.span {a}))
        (A ⧸ (RingHom.ker f ⊔ Ideal.span {a})) :=
    Module.length_eq_of_surjective
      (M := A ⧸ (RingHom.ker f ⊔ Ideal.span {a})) Ideal.Quotient.mk_surjective
  have hB : Module.length B (B ⧸ Ideal.span {f a}) =
      Module.length (B ⧸ Ideal.span {f a}) (B ⧸ Ideal.span {f a}) :=
    Module.length_eq_of_surjective
      (M := B ⧸ Ideal.span {f a}) Ideal.Quotient.mk_surjective
  exact hA.trans ((SectionZeroStalk.intrinsic_length_eq_of_ringEquiv
    (cutQuotientEquivOfSurjective f hf a)).trans hB.symm)
theorem reducedComponent_cut_length (X : Scheme.{0}) (C : irreducibleComponents X)
    (z : reducedComponent X C) (a : X.presheaf.stalk (reducedComponentι X C z)) :
    Module.length (X.presheaf.stalk (reducedComponentι X C z))
      ((X.presheaf.stalk (reducedComponentι X C z)) ⧸
        ((reducedComponentStalkPrime X C z).val ⊔ Ideal.span {a})) =
      Module.length ((reducedComponent X C).presheaf.stalk z)
        (((reducedComponent X C).presheaf.stalk z) ⧸
          Ideal.span {(reducedComponentι X C).stalkMap z a}) := by
  rw [← reducedComponentι_stalkMap_ker]
  exact cut_length_eq_of_surjective ((reducedComponentι X C).stalkMap z).hom
    ((reducedComponentι X C).stalkMap_surjective z) a
end
end PiExponent.CurveCycle
end OAI
end

-- === MOD 656: OAI.NumberTheory.PiExponent.Geometry.CurveComponentCutLengths ===
section
namespace OAI
namespace PiExponent.CurveCycle
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
open PiExponent.SectionZeroIdeal PiExponent.SectionZeroStalk
theorem componentLocalCutLength_eq_zero_stalk {X : Scheme.{0}}
    (L : LineBundle X) (s : GlobalSections X L.sheaf) (C : irreducibleComponents X)
    (z : (zeroIdeal (L.pullback (reducedComponentι X C))
      (pullbackSection (reducedComponentι X C) s)).subscheme)
    (U : X.affineOpens) (e : L.sheaf.restrict U.1.ι ≅ O U.1.toScheme)
    (hy : (zeroIdeal L s).subschemeι (componentZeroToGlobal L s C z) ∈ U.1) :
    componentLocalCutLength X ((zeroIdeal L s).subschemeι (componentZeroToGlobal L s C z))
      ⟨C,componentZeroToGlobal_mem L s C z⟩
      (sectionGerm L s U e _ hy) =
    Module.length ((zeroIdeal (L.pullback (reducedComponentι X C))
      (pullbackSection (reducedComponentι X C) s)).subscheme.presheaf.stalk z)
      ((zeroIdeal (L.pullback (reducedComponentι X C))
        (pullbackSection (reducedComponentι X C) s)).subscheme.presheaf.stalk z) := by
  let i := reducedComponentι X C
  let J := zeroIdeal (L.pullback i) (pullbackSection i s)
  let y := J.subschemeι z
  let a := sectionGerm L s U e (i y) hy
  obtain ⟨eF,heF⟩ := exists_pullback_frame_sectionGerm i L s U e
  let V : (reducedComponent X C).affineOpens := ⟨i ⁻¹ᵁ U.1,U.2.preimage i⟩
  let b := sectionGerm (L.pullback i) (pullbackSection i s) V eF y hy
  have hb : b = i.stalkMap y a := heF y hy
  have hcut := reducedComponent_cut_length X C y a
  change componentLocalCutLength X (i y) ⟨C,reducedComponentι_mem X C y⟩ a =
    Module.length (J.subscheme.presheaf.stalk z) (J.subscheme.presheaf.stalk z)
  change Module.length (X.presheaf.stalk (i y))
    ((X.presheaf.stalk (i y)) ⧸ ((reducedComponentStalkPrime X C y).val ⊔ Ideal.span {a})) = _
  rw [hcut,← hb]
  have hsc : Module.length ((reducedComponent X C).presheaf.stalk y)
      (((reducedComponent X C).presheaf.stalk y) ⧸ Ideal.span {b}) =
    Module.length (((reducedComponent X C).presheaf.stalk y) ⧸ Ideal.span {b})
      (((reducedComponent X C).presheaf.stalk y) ⧸ Ideal.span {b}) :=
    Module.length_eq_of_surjective (M := ((reducedComponent X C).presheaf.stalk y) ⧸
      Ideal.span {b}) Ideal.Quotient.mk_surjective
  exact hsc.trans (intrinsic_length_eq_of_ringEquiv
    (zeroStalkQuotientEquiv (L.pullback i) (pullbackSection i s) V eF z hy))
theorem componentLocalCutLength_eq_zero_stalk_at {X : Scheme.{0}}
    (L : LineBundle X) (s : GlobalSections X L.sheaf) (C : irreducibleComponents X)
    (t : {y : (zeroIdeal L s).subscheme // (zeroIdeal L s).subschemeι y ∈ C.val})
    (U : X.affineOpens) (e : L.sheaf.restrict U.1.ι ≅ O U.1.toScheme)
    (hy : (zeroIdeal L s).subschemeι t.val ∈ U.1) :
    componentLocalCutLength X ((zeroIdeal L s).subschemeι t.val) ⟨C,t.property⟩
      (sectionGerm L s U e _ hy) =
    Module.length ((zeroIdeal (L.pullback (reducedComponentι X C))
      (pullbackSection (reducedComponentι X C) s)).subscheme.presheaf.stalk
        ((componentZeroPointEquiv L s C).symm t))
      ((zeroIdeal (L.pullback (reducedComponentι X C))
        (pullbackSection (reducedComponentι X C) s)).subscheme.presheaf.stalk
          ((componentZeroPointEquiv L s C).symm t)) := by
  obtain ⟨z,rfl⟩ := (componentZeroPointEquiv L s C).surjective t
  exact (componentLocalCutLength_eq_zero_stalk L s C z U e hy).trans
    (congrArg (fun w : (zeroIdeal (L.pullback (reducedComponentι X C))
        (pullbackSection (reducedComponentι X C) s)).subscheme =>
      Module.length ((zeroIdeal (L.pullback (reducedComponentι X C))
          (pullbackSection (reducedComponentι X C) s)).subscheme.presheaf.stalk w)
        ((zeroIdeal (L.pullback (reducedComponentι X C))
          (pullbackSection (reducedComponentι X C) s)).subscheme.presheaf.stalk w))
      ((componentZeroPointEquiv L s C).symm_apply_apply z)).symm
end
end PiExponent.CurveCycle
end OAI
end

-- === MOD 657: OAI.NumberTheory.PiExponent.Geometry.CurveComponentIncidence ===
section
namespace OAI
namespace PiExponent.CurveCycle
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry
open PiExponent.SectionZeroIdeal
public def sectionZeroIncidenceEquiv {X : Scheme.{0}} (L : LineBundle X)
    (s : GlobalSections X L.sheaf) :
    (Σ y : (zeroIdeal L s).subscheme,
      {C : irreducibleComponents X // (zeroIdeal L s).subschemeι y ∈ C.val}) ≃
    (Σ C : irreducibleComponents X,
      (zeroIdeal (L.pullback (reducedComponentι X C))
        (pullbackSection (reducedComponentι X C) s)).subscheme) where
  toFun p := ⟨p.2.val, (componentZeroPointEquiv L s p.2.val).symm ⟨p.1,p.2.property⟩⟩
  invFun q := ⟨(componentZeroPointEquiv L s q.1 q.2).val,
    ⟨q.1,(componentZeroPointEquiv L s q.1 q.2).property⟩⟩
  left_inv p := by
    rcases p with ⟨y,C,hC⟩
    dsimp only
    have h := (componentZeroPointEquiv L s C).apply_symm_apply ⟨y,hC⟩
    exact congrArg (fun t : {y : (zeroIdeal L s).subscheme //
      (zeroIdeal L s).subschemeι y ∈ C.val} =>
      (⟨t.val,⟨C,t.property⟩⟩ : Σ y : (zeroIdeal L s).subscheme,
        {C : irreducibleComponents X // (zeroIdeal L s).subschemeι y ∈ C.val})) h
  right_inv q := by
    rcases q with ⟨C,z⟩
    dsimp only
    exact congrArg (Sigma.mk C) ((componentZeroPointEquiv L s C).symm_apply_apply z)
theorem sum_component_zero_incidence {X : Scheme.{0}} (L : LineBundle X)
    (s : GlobalSections X L.sheaf) [Fintype (irreducibleComponents X)]
    [Fintype (zeroIdeal L s).subscheme]
    {R : Type*} [AddCommMonoid R]
    (w : ∀ C : irreducibleComponents X,
      (zeroIdeal (L.pullback (reducedComponentι X C))
        (pullbackSection (reducedComponentι X C) s)).subscheme → R) :
    letI : ∀ y : (zeroIdeal L s).subscheme,
      Fintype {C : irreducibleComponents X // (zeroIdeal L s).subschemeι y ∈ C.val} :=
        fun _ => Fintype.ofFinite _
    letI : ∀ C : irreducibleComponents X,
      Fintype (zeroIdeal (L.pullback (reducedComponentι X C))
        (pullbackSection (reducedComponentι X C) s)).subscheme :=
        fun _ => Fintype.ofFinite _
    (∑ y : (zeroIdeal L s).subscheme,
      ∑ C : {C : irreducibleComponents X // (zeroIdeal L s).subschemeι y ∈ C.val},
        w C.val ((componentZeroPointEquiv L s C.val).symm ⟨y,C.property⟩)) =
      ∑ C : irreducibleComponents X, ∑ z, w C z := by
  classical
  let : ∀ y : (zeroIdeal L s).subscheme,
    Fintype {C : irreducibleComponents X // (zeroIdeal L s).subschemeι y ∈ C.val} :=
      fun _ => Fintype.ofFinite _
  let : ∀ C : irreducibleComponents X,
    Fintype (zeroIdeal (L.pullback (reducedComponentι X C))
      (pullbackSection (reducedComponentι X C) s)).subscheme :=
        fun _ => Fintype.ofFinite _
  let a : (Σ y : (zeroIdeal L s).subscheme,
      {C : irreducibleComponents X // (zeroIdeal L s).subschemeι y ∈ C.val}) → R :=
    fun p => w p.2.val ((componentZeroPointEquiv L s p.2.val).symm ⟨p.1,p.2.property⟩)
  let b : (Σ C : irreducibleComponents X,
      (zeroIdeal (L.pullback (reducedComponentι X C))
        (pullbackSection (reducedComponentι X C) s)).subscheme) → R :=
    fun q => w q.1 q.2
  exact (Fintype.sum_sigma a).symm.trans
    ((Fintype.sum_equiv (sectionZeroIncidenceEquiv L s) a b (fun _ => rfl)).trans
      (Fintype.sum_sigma b))
end
end PiExponent.CurveCycle
end OAI
end

-- === MOD 658: OAI.NumberTheory.PiExponent.Geometry.CurveCycleLengths ===
section
namespace OAI
namespace PiExponent.CurveCycle
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
open PiExponent.SectionZeroIdeal
public def stalkLength (Y : Scheme.{0}) (y : Y) : ℕ∞ :=
  Module.length (Y.presheaf.stalk y) (Y.presheaf.stalk y)
theorem zero_stalk_lengthNat_eq_component_sum {X : Scheme.{0}} [IsLocallyNoetherian X]
    (hd : topologicalKrullDim X ≤ 1)
    (L : LineBundle X) (s : GlobalSections X L.sheaf) [Mono s]
    (y : (zeroIdeal L s).subscheme) :
    letI : Fintype {C : irreducibleComponents X // (zeroIdeal L s).subschemeι y ∈ C.val} :=
      Fintype.ofFinite _
    (stalkLength (zeroIdeal L s).subscheme y).toNat =
      ∑ C : {C : irreducibleComponents X // (zeroIdeal L s).subschemeι y ∈ C.val},
        componentMultiplicity X C.val *
          (stalkLength (zeroIdeal (L.pullback (reducedComponentι X C.val))
            (pullbackSection (reducedComponentι X C.val) s)).subscheme
              ((componentZeroPointEquiv L s C.val).symm ⟨y,C.property⟩)).toNat := by
  classical
  let : Fintype {C : irreducibleComponents X // (zeroIdeal L s).subschemeι y ∈ C.val} :=
    Fintype.ofFinite _
  let f := fun C : {C : irreducibleComponents X // (zeroIdeal L s).subschemeι y ∈ C.val} =>
    (componentMultiplicity X C.val : ℕ∞) *
      stalkLength (zeroIdeal (L.pullback (reducedComponentι X C.val))
        (pullbackSection (reducedComponentι X C.val) s)).subscheme
          ((componentZeroPointEquiv L s C.val).symm ⟨y,C.property⟩)
  have hlocal : stalkLength (zeroIdeal L s).subscheme y = ∑ C, f C := by
    obtain ⟨U,hy,⟨e⟩,_⟩ := common_affine_frames L L ((zeroIdeal L s).subschemeι y)
    refine (zero_stalk_length_eq_component_sum hd L s U e y hy).trans ?_
    apply Finset.sum_congr rfl
    intro C _
    exact congrArg (fun n : ℕ∞ => (componentMultiplicity X C.val : ℕ∞) * n)
      (componentLocalCutLength_eq_zero_stalk_at L s C.val ⟨y,C.property⟩ U e hy)
  have hsum : ∑ C, f C ≠ ⊤ := by
    rw [← hlocal]
    exact zero_stalk_length_ne_top hd L s y
  have hn := congrArg ENat.toNat hlocal
  rw [ENat.toNat_sum (ENat.sum_ne_top.mp hsum)] at hn
  simpa only [f,ENat.toNat_mul,ENat.toNat_natCast] using hn
theorem zero_lengthNat_eq_component_sum {X : Scheme.{0}} [IsLocallyNoetherian X]
    [Fintype (irreducibleComponents X)] (hd : topologicalKrullDim X ≤ 1)
    (L : LineBundle X) (s : GlobalSections X L.sheaf) [Mono s]
    [Fintype (zeroIdeal L s).subscheme] :
    letI : ∀ C : irreducibleComponents X,
      Fintype (zeroIdeal (L.pullback (reducedComponentι X C))
        (pullbackSection (reducedComponentι X C) s)).subscheme := fun _ => Fintype.ofFinite _
    (∑ y : (zeroIdeal L s).subscheme, (stalkLength (zeroIdeal L s).subscheme y).toNat) =
      ∑ C : irreducibleComponents X, componentMultiplicity X C *
        ∑ z, (stalkLength (zeroIdeal (L.pullback (reducedComponentι X C))
          (pullbackSection (reducedComponentι X C) s)).subscheme z).toNat := by
  classical
  let : ∀ C : irreducibleComponents X,
    Fintype (zeroIdeal (L.pullback (reducedComponentι X C))
      (pullbackSection (reducedComponentι X C) s)).subscheme := fun _ => Fintype.ofFinite _
  let : ∀ y : (zeroIdeal L s).subscheme,
    Fintype {C : irreducibleComponents X // (zeroIdeal L s).subschemeι y ∈ C.val} :=
      fun _ => Fintype.ofFinite _
  calc
    (∑ y : (zeroIdeal L s).subscheme, (stalkLength (zeroIdeal L s).subscheme y).toNat) =
        ∑ y : (zeroIdeal L s).subscheme,
          ∑ C : {C : irreducibleComponents X // (zeroIdeal L s).subschemeι y ∈ C.val},
            componentMultiplicity X C.val *
              (stalkLength (zeroIdeal (L.pullback (reducedComponentι X C.val))
                (pullbackSection (reducedComponentι X C.val) s)).subscheme
                  ((componentZeroPointEquiv L s C.val).symm ⟨y,C.property⟩)).toNat :=
      Finset.sum_congr rfl (fun y _ => zero_stalk_lengthNat_eq_component_sum hd L s y)
    _ = ∑ C : irreducibleComponents X, ∑ z,
        componentMultiplicity X C *
          (stalkLength (zeroIdeal (L.pullback (reducedComponentι X C))
            (pullbackSection (reducedComponentι X C) s)).subscheme z).toNat :=
      sum_component_zero_incidence L s (fun C z => componentMultiplicity X C *
        (stalkLength (zeroIdeal (L.pullback (reducedComponentι X C))
          (pullbackSection (reducedComponentι X C) s)).subscheme z).toNat)
    _ = _ := Finset.sum_congr rfl (fun C _ => (Finset.mul_sum _ _ _).symm)
end
end PiExponent.CurveCycle
end OAI
end

-- === MOD 659: OAI.NumberTheory.PiExponent.Cohomology.CurveCycleEuler ===
section
namespace OAI
namespace PiExponent.CurveCycle
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry
open PiExponent.SectionZeroIdeal
public def componentEulerDegree {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of ℂ))
    (L : LineBundle X) (C : irreducibleComponents X) : ℤ :=
  eulerCharacteristic (reducedComponentι X C ≫ p) 1
    (L.pullback (reducedComponentι X C)).sheaf -
  eulerCharacteristic (reducedComponentι X C ≫ p) 1 (structureSheaf (reducedComponent X C))
public def cycleEulerDegree {X : Scheme.{0}} [NoetherianSpace X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (L : LineBundle X) : ℤ := by
  classical
  letI : Fintype (irreducibleComponents X) :=
    NoetherianSpace.finite_irreducibleComponents.fintype
  exact ∑ C : irreducibleComponents X,
    (componentMultiplicity X C : ℤ) * componentEulerDegree p L C
theorem componentEulerDegree_tensor {X : Scheme.{0}} [IsNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (hd : topologicalKrullDim X ≤ 1) (H : LineBundle X) (hH : H.IsAmple)
    (L M : LineBundle X) (C : irreducibleComponents X) :
    componentEulerDegree p (L.tensor M) C =
      componentEulerDegree p L C + componentEulerDegree p M C := by
  let i := reducedComponentι X C
  let : IsLocallyNoetherian (reducedComponent X C) :=
    LocallyOfFiniteType.isLocallyNoetherian (i ≫ p)
  let : CompactSpace (reducedComponent X C) :=
    QuasiCompact.compactSpace_of_compactSpace (i ≫ p)
  let : IsNoetherian (reducedComponent X C) := {}
  have hdim : topologicalKrullDim (reducedComponent X C) ≤ 1 :=
    i.isEmbedding.isInducing.topologicalKrullDim_le.trans hd
  have h := tensor_euler_add (i ≫ p) hdim (H.pullback i)
    (hH.pullback_closedImmersion H i) (L.pullback i) (M.pullback i)
  have he := eulerCharacteristic_iso (i ≫ p) (PiExponentSeshadri.PullbackTensor.iso i L M) 1
  unfold componentEulerDegree
  change eulerCharacteristic (i ≫ p) 1 ((L.tensor M).pullback i).sheaf =
    eulerCharacteristic (i ≫ p) 1 ((L.pullback i).tensor (M.pullback i)).sheaf at he
  rw [he]
  dsimp only [i] at h he ⊢
  omega
theorem cycleEulerDegree_tensor {X : Scheme.{0}} [IsNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (hd : topologicalKrullDim X ≤ 1) (H : LineBundle X) (hH : H.IsAmple)
    (L M : LineBundle X) :
    cycleEulerDegree p (L.tensor M) = cycleEulerDegree p L + cycleEulerDegree p M := by
  classical
  unfold cycleEulerDegree
  simp only [componentEulerDegree_tensor p hd H hH L M,mul_add,Finset.sum_add_distrib]
theorem componentEulerDegree_zero_of_dimension_le_zero {X : Scheme.{0}}
    [IsLocallyNoetherian X] (p : X ⟶ Spec (CommRingCat.of ℂ))
    (L : LineBundle X) (C : irreducibleComponents X)
    (hdim : topologicalKrullDim (reducedComponent X C) ≤ 0) :
    componentEulerDegree p L C = 0 := by
  let : IsLocallyNoetherian (reducedComponent X C) :=
    LocallyOfFiniteType.isLocallyNoetherian (reducedComponentι X C)
  obtain ⟨e⟩ := NumericalAmpleness.lineBundle_trivial_of_dim_le_zero hdim
    (L.pullback (reducedComponentι X C))
  exact sub_eq_zero.mpr (eulerCharacteristic_iso (reducedComponentι X C ≫ p) e 1)
theorem regular_section_tensor_euler_eq_cycle {X : Scheme.{0}}
    [IsNoetherian X] [Nonempty X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (hd : topologicalKrullDim X ≤ 1) (H : LineBundle X) (hH : H.IsAmple)
    (L M : LineBundle X) (s : GlobalSections X L.sheaf) [Mono s] :
    eulerCharacteristic p 1 (L.tensor M).sheaf - eulerCharacteristic p 1 M.sheaf =
      cycleEulerDegree p L := by
  classical
  let : Fintype (irreducibleComponents X) :=
    NoetherianSpace.finite_irreducibleComponents.fintype
  let : Finite (zeroIdeal L s).subscheme :=
    GeneralCartierDegreeLength.finite_zeroIdeal_of_mono p hd L s
  let : Fintype (zeroIdeal L s).subscheme := Fintype.ofFinite _
  let : ∀ C : irreducibleComponents X,
    Fintype (zeroIdeal (L.pullback (reducedComponentι X C))
      (pullbackSection (reducedComponentι X C) s)).subscheme := fun _ => Fintype.ofFinite _
  have hcomponent (C : irreducibleComponents X) :
      componentEulerDegree p L C =
        ∑ z, ((stalkLength (zeroIdeal (L.pullback (reducedComponentι X C))
          (pullbackSection (reducedComponentι X C) s)).subscheme z).toNat : ℤ) := by
    let i := reducedComponentι X C
    let LC := L.pullback i
    let sC := pullbackSection i s
    have hsC : Mono sC := regular_component_section_mono X C L s
    have hdim : topologicalKrullDim (reducedComponent X C) ≤ 1 :=
      i.isEmbedding.isInducing.topologicalKrullDim_le.trans hd
    have hc := @regular_section_tensor_euler_eq_lengths _ inferInstance (i ≫ p)
      inferInstance hdim (H.pullback i) (hH.pullback_closedImmersion H i)
      LC (LC.pow 0) sC hsC
    have he := eulerCharacteristic_iso (i ≫ p) (moduleTensorRightUnit LC.sheaf) 1
    change eulerCharacteristic (i ≫ p) 1 (LC.tensor (LC.pow 0)).sheaf =
      eulerCharacteristic (i ≫ p) 1 LC.sheaf at he
    rw [he] at hc
    exact hc
  have hlength := zero_lengthNat_eq_component_sum hd L s
  have hlengthZ :
      (∑ y : (zeroIdeal L s).subscheme, ((stalkLength (zeroIdeal L s).subscheme y).toNat : ℤ)) =
        ∑ C : irreducibleComponents X, (componentMultiplicity X C : ℤ) *
          ∑ z, ((stalkLength (zeroIdeal (L.pullback (reducedComponentι X C))
            (pullbackSection (reducedComponentι X C) s)).subscheme z).toNat : ℤ) := by
    exact_mod_cast hlength
  calc
    eulerCharacteristic p 1 (L.tensor M).sheaf - eulerCharacteristic p 1 M.sheaf =
        ∑ y : (zeroIdeal L s).subscheme, ((stalkLength (zeroIdeal L s).subscheme y).toNat : ℤ) :=
      regular_section_tensor_euler_eq_lengths p hd H hH L M s
    _ = ∑ C : irreducibleComponents X, (componentMultiplicity X C : ℤ) *
          ∑ z, ((stalkLength (zeroIdeal (L.pullback (reducedComponentι X C))
            (pullbackSection (reducedComponentι X C) s)).subscheme z).toNat : ℤ) := hlengthZ
    _ = cycleEulerDegree p L := by
      unfold cycleEulerDegree
      apply Finset.sum_congr rfl
      intro C _
      exact congrArg (fun n : ℤ => (componentMultiplicity X C : ℤ) * n) (hcomponent C).symm
theorem tensor_euler_eq_cycle {X : Scheme.{0}} [IsNoetherian X] [Nonempty X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (hd : topologicalKrullDim X ≤ 1) (H : LineBundle X) (hH : H.IsAmple)
    (L M : LineBundle X) :
    eulerCharacteristic p 1 (L.tensor M).sheaf - eulerCharacteristic p 1 M.sheaf =
      cycleEulerDegree p L := by
  obtain ⟨B,s,t,hs,ht⟩ := NumericalAmpleness.exists_regular_twist_pair p H L hH
  let : Mono s := hs
  let : Mono t := ht
  have h₁ := regular_section_tensor_euler_eq_cycle p hd H hH (L.tensor B) M s
  have h₂ := regular_section_tensor_euler_eq_cycle p hd H hH B (L.tensor M) t
  have hcycle := cycleEulerDegree_tensor p hd H hH L B
  have ha := eulerCharacteristic_iso p
    (moduleTensorIso (moduleTensorComm L.sheaf B.sheaf) (Iso.refl M.sheaf) ≪≫
      lineTensorAssoc B L M) 1
  change eulerCharacteristic p 1 ((L.tensor B).tensor M).sheaf =
    eulerCharacteristic p 1 (B.tensor (L.tensor M)).sheaf at ha
  omega
end
end PiExponent.CurveCycle
end OAI
end

-- === MOD 660: OAI.NumberTheory.PiExponent.Geometry.CurveComponentsDimension ===
section
namespace OAI
namespace PiExponent.CurveCycle
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
theorem reducedComponent_dimension (X : Scheme.{0}) (C : irreducibleComponents X) :
    topologicalKrullDim (reducedComponent X C) = topologicalKrullDim (C.val : Set X) := by
  change topologicalKrullDim
    ((Scheme.IdealSheafData.vanishingIdeal
      (⟨C.val,isClosed_of_mem_irreducibleComponents C.val C.property⟩ : Closeds X)).support : Set X) = _
  have he : ((Scheme.IdealSheafData.vanishingIdeal
      (⟨C.val,isClosed_of_mem_irreducibleComponents C.val C.property⟩ : Closeds X)).support : Set X) = C.val := by
    simp only [Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  rw [he]
public def componentIntegralCurve {X : Scheme.{0}} (C : irreducibleComponents X)
    (hd : topologicalKrullDim (reducedComponent X C) = 1) :
    NumericalAmpleness.IntegralCurve X where
  scheme := reducedComponent X C
  embedding := reducedComponentι X C
  closedImmersion := inferInstance
  integral := inferInstance
  dimension := hd
theorem exists_component_dimension_one (X : Scheme.{0})
    (hd : topologicalKrullDim X = 1) :
    ∃ C : irreducibleComponents X, topologicalKrullDim (reducedComponent X C) = 1 := by
  obtain ⟨Z,hZ⟩ := NumericalAmpleness.exists_irreducibleClosed_full_dimension X 1 hd
  have hZ' : topologicalKrullDim (Z : Set X) = 1 := by simpa using hZ
  obtain ⟨S,hS,hZS⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
    (Z : Set X) Z.isIrreducible
  let C : irreducibleComponents X := ⟨S,hS⟩
  refine ⟨C, ?_⟩
  rw [reducedComponent_dimension]
  apply le_antisymm
  · exact (topologicalKrullDim_subspace_le X C.val).trans hd.le
  · rw [← hZ']
    exact (Topology.IsEmbedding.inclusion hZS).isInducing.topologicalKrullDim_le
theorem component_dimension_one_or_zero {X : Scheme.{0}}
    (hd : topologicalKrullDim X ≤ 1) (C : irreducibleComponents X) :
    topologicalKrullDim (reducedComponent X C) = 1 ∨
      topologicalKrullDim (reducedComponent X C) ≤ 0 := by
  have hdim := (reducedComponentι X C).isEmbedding.isInducing.topologicalKrullDim_le.trans hd
  by_cases h : topologicalKrullDim (reducedComponent X C) = 1
  · exact Or.inl h
  · right
    change topologicalKrullDim (reducedComponent X C) ≤ ((0 : ℕ) : WithBot ℕ∞)
    rw [← ENat.WithBot.lt_add_one_iff]
    simpa using lt_of_le_of_ne hdim h
end
end PiExponent.CurveCycle
end OAI
end

-- === MOD 661: OAI.NumberTheory.PiExponent.Geometry.CurveCycleNumerical ===
section
namespace OAI
namespace PiExponent.CurveCycle
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry
theorem componentEulerDegree_eq_curveDegree {X : Scheme.{0}}
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (L : LineBundle X)
    (C : irreducibleComponents X) (hd : topologicalKrullDim (reducedComponent X C) = 1) :
    componentEulerDegree p L C = NumericalAmpleness.curveDegree p L (componentIntegralCurve C hd) := rfl
theorem componentEulerDegree_nonneg_of_ample {X : Scheme.{0}} [IsNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (hd : topologicalKrullDim X ≤ 1) (L : LineBundle X) (hL : L.IsAmple)
    (C : irreducibleComponents X) : 0 ≤ componentEulerDegree p L C := by
  rcases component_dimension_one_or_zero hd C with hC | hC
  · rw [componentEulerDegree_eq_curveDegree p L C hC]
    exact le_of_lt (NumericalAmpleness.curveDegree_pos_of_ample p L hL _)
  · rw [componentEulerDegree_zero_of_dimension_le_zero p L C hC]
theorem cycleEulerDegree_pos_of_ample {X : Scheme.{0}} [IsNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (hd : topologicalKrullDim X = 1) (L : LineBundle X) (hL : L.IsAmple) :
    0 < cycleEulerDegree p L := by
  classical
  let : Fintype (irreducibleComponents X) :=
    NoetherianSpace.finite_irreducibleComponents.fintype
  unfold cycleEulerDegree
  apply Finset.sum_pos'
  · intro C _
    exact mul_nonneg (Int.natCast_nonneg _) (componentEulerDegree_nonneg_of_ample p hd.le L hL C)
  · obtain ⟨C,hC⟩ := exists_component_dimension_one X hd
    refine ⟨C,Finset.mem_univ _,mul_pos ?_ ?_⟩
    · exact_mod_cast componentMultiplicity_pos C
    · rw [componentEulerDegree_eq_curveDegree p L C hC]
      exact NumericalAmpleness.curveDegree_pos_of_ample p L hL _
theorem cycleEulerDegree_margin {X : Scheme.{0}} [IsNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (hd : topologicalKrullDim X ≤ 1)
    (L H : LineBundle X) (ε : ℝ)
    (hmargin : ∀ C : NumericalAmpleness.IntegralCurve X,
      ε * (NumericalAmpleness.curveDegree p H C : ℝ) ≤
        (NumericalAmpleness.curveDegree p L C : ℝ)) :
    ε * (cycleEulerDegree p H : ℝ) ≤ (cycleEulerDegree p L : ℝ) := by
  classical
  have hc (C : irreducibleComponents X) :
      ε * (componentEulerDegree p H C : ℝ) ≤ (componentEulerDegree p L C : ℝ) := by
    rcases component_dimension_one_or_zero hd C with hC | hC
    · exact hmargin (componentIntegralCurve C hC)
    · rw [componentEulerDegree_zero_of_dimension_le_zero p H C hC,
        componentEulerDegree_zero_of_dimension_le_zero p L C hC]
      simp
  unfold cycleEulerDegree
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_natCast]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro C _
  calc
    ε * ((componentMultiplicity X C : ℝ) * (componentEulerDegree p H C : ℝ)) =
        (componentMultiplicity X C : ℝ) * (ε * (componentEulerDegree p H C : ℝ)) := by ring
    _ ≤ (componentMultiplicity X C : ℝ) * (componentEulerDegree p L C : ℝ) :=
      mul_le_mul_of_nonneg_left (hc C) (Nat.cast_nonneg _)
theorem tensor_euler_margin {X : Scheme.{0}} [IsNoetherian X] [Nonempty X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (hd : topologicalKrullDim X ≤ 1) (A : LineBundle X) (hA : A.IsAmple)
    (L H M N : LineBundle X) (ε : ℝ)
    (hmargin : ∀ C : NumericalAmpleness.IntegralCurve X,
      ε * (NumericalAmpleness.curveDegree p H C : ℝ) ≤
        (NumericalAmpleness.curveDegree p L C : ℝ)) :
    ε * ((eulerCharacteristic p 1 (H.tensor M).sheaf - eulerCharacteristic p 1 M.sheaf : ℤ) : ℝ) ≤
      ((eulerCharacteristic p 1 (L.tensor N).sheaf - eulerCharacteristic p 1 N.sheaf : ℤ) : ℝ) := by
  rw [tensor_euler_eq_cycle p hd A hA H M,tensor_euler_eq_cycle p hd A hA L N]
  exact cycleEulerDegree_margin p hd L H ε hmargin
theorem euler_degree_pos_of_ample_curve {X : Scheme.{0}} [IsNoetherian X] [Nonempty X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (hd : topologicalKrullDim X = 1) (L : LineBundle X) (hL : L.IsAmple) :
    0 < eulerCharacteristic p 1 L.sheaf - eulerCharacteristic p 1 (structureSheaf X) := by
  have h := tensor_euler_eq_cycle p hd.le L hL L (L.pow 0)
  have he := eulerCharacteristic_iso p (moduleTensorRightUnit L.sheaf) 1
  change eulerCharacteristic p 1 (L.tensor (L.pow 0)).sheaf =
    eulerCharacteristic p 1 L.sheaf at he
  rw [he] at h
  change eulerCharacteristic p 1 L.sheaf -
    eulerCharacteristic p 1 (structureSheaf X) = cycleEulerDegree p L at h
  rw [h]
  exact cycleEulerDegree_pos_of_ample p hd L hL
end
end PiExponent.CurveCycle
end OAI
end

-- === MOD 662: OAI.NumberTheory.PiExponent.Cohomology.MixedEulerCurveMargin ===
section
namespace OAI
namespace PiExponent.NumericalAmpleness
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry
open PiExponent.SectionZeroIdeal
theorem mixedTop_curve_margin_aux (d : ℕ) :
    ∀ {X : Scheme.{0}} [IsNoetherian X] [Nonempty X]
      (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
      (H L : LineBundle X), H.IsAmple →
      topologicalKrullDim X = ((d+1 : ℕ) : WithBot ℕ∞) →
      ∀ ε : ℝ, (∀ C : IntegralCurve X,
        ε * (curveDegree p H C : ℝ) ≤ (curveDegree p L C : ℝ)) →
      ∀ ls : List (LineBundle X), ls.length = d →
      (∀ A ∈ ls, A.IsAmple) →
      ε * (mixedTop (lineEuler p (d+1)) (H :: ls) : ℝ) ≤
        (mixedTop (lineEuler p (d+1)) (L :: ls) : ℝ) := by
  induction d with
  | zero =>
    intro X _ _ p _ H L hH hdim ε hmargin ls hlen hamp
    have hz : ls = [] := List.length_eq_zero_iff.mp hlen
    subst ls
    exact CurveCycle.tensor_euler_margin p hdim.le H hH L H
      (structureLineBundle X) (structureLineBundle X) ε hmargin
  | succ d ih =>
    intro X _ _ p _ H L hH hdim ε hmargin ls hlen hamp
    cases ls with
    | nil => simp at hlen
    | cons A ls =>
      have hlen' : ls.length = d := by simpa using hlen
      have hA : A.IsAmple := hamp A (by simp)
      obtain ⟨n, hn, s, hs⟩ := exists_positive_power_regular_section p A hA
      let := hs
      let D := zeroIdeal (A.pow n) s
      let j := D.subschemeι
      have hd := regular_ample_sectionZero_dimension p (A.pow n) (hA.pow n hn) s (d+1) hdim
      let : Nonempty D.subscheme := hd.1
      let : IsLocallyNoetherian D.subscheme := LocallyOfFiniteType.isLocallyNoetherian j
      let : CompactSpace D.subscheme := QuasiCompact.compactSpace_of_compactSpace j
      let : IsNoetherian D.subscheme := {}
      have hHD := LineBundle.IsAmple.pullback_closedImmersion H hH j
      have hm := ih (j ≫ p) (H.pullback j) (L.pullback j) hHD hd.2 ε
        (uniform_curve_margin_restrict p L H ε hmargin j)
        (ls.map (fun B => B.pullback j)) (by simpa using hlen') (by
          intro B hB
          obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hB
          exact LineBundle.IsAmple.pullback_closedImmersion C (hamp C (by simp [hC])) j)
      have hrestrict (B : LineBundle X) :
          (n : ℤ) * mixedTop (lineEuler p (d+1+1)) (B :: A :: ls) =
            mixedTop (lineEuler (j ≫ p) (d+1))
              (B.pullback j :: ls.map (fun C => C.pullback j)) := by
        have he := mixedTop_power_cartier_restriction p H hH (d+1)
          (by simpa only [Nat.cast_add, Nat.cast_one] using hdim.le)
          A n s (B :: ls) (by simp [hlen'])
        have hswap := congrFun
          (mixedDifference_perm (List.Perm.swap B A ls) (lineEuler p (d+1+1))
            (lineEuler_isoInvariant p (d+1+1))) (structureLineBundle X)
        change mixedTop (lineEuler p (d+1+1)) (A :: B :: ls) =
          mixedTop (lineEuler p (d+1+1)) (B :: A :: ls) at hswap
        rw [hswap] at he
        exact he
      rw [← hrestrict H, ← hrestrict L] at hm
      push_cast at hm
      have hnR : (0 : ℝ) < n := by exact_mod_cast hn
      apply (mul_le_mul_iff_right₀ hnR).mp
      nlinarith [hm]
theorem mixedTop_curve_margin {X : Scheme.{0}} [IsNoetherian X] [Nonempty X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H L : LineBundle X) (hH : H.IsAmple) (d : ℕ)
    (hdim : topologicalKrullDim X = ((d+1 : ℕ) : WithBot ℕ∞))
    (ε : ℝ) (hmargin : ∀ C : IntegralCurve X,
      ε * (curveDegree p H C : ℝ) ≤ (curveDegree p L C : ℝ))
    (ls : List (LineBundle X)) (hlen : ls.length = d) (hamp : ∀ A ∈ ls, A.IsAmple) :
    ε * (mixedTop (lineEuler p (d+1)) (H :: ls) : ℝ) ≤
      (mixedTop (lineEuler p (d+1)) (L :: ls) : ℝ) :=
  mixedTop_curve_margin_aux d p H L hH hdim ε hmargin ls hlen hamp
end
end PiExponent.NumericalAmpleness
end OAI
end

-- === MOD 663: OAI.NumberTheory.PiExponent.Cohomology.MixedEulerTop ===
section
namespace OAI
namespace PiExponent.NumericalAmpleness
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry
variable {X : Scheme.{0}}
public def topEuler (p : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ) (L : LineBundle X) : ℤ :=
  (fwdDiff (1 : ℕ))^[d] (fun n => eulerCharacteristic p d (L.pow n).sheaf) 0
public def mixedEuler (p : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)
    (ls : List (LineBundle X)) : ℤ := mixedTop (lineEuler p d) ls
theorem mixedEuler_replicate (p : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)
    (L : LineBundle X) : mixedEuler p d (List.replicate d L) = topEuler p d L :=
  mixedTop_replicate L _ (lineEuler_isoInvariant p d) d
theorem mixedEuler_perm (p : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)
    {ls ks : List (LineBundle X)} (h : ls.Perm ks) :
    mixedEuler p d ls = mixedEuler p d ks :=
  congrFun (mixedDifference_perm h _ (lineEuler_isoInvariant p d)) (structureLineBundle X)
theorem lineEuler_mixedDegreeLE [IsNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H : LineBundle X) (hH : H.IsAmple) (d : ℕ)
    (hdim : topologicalKrullDim X ≤ d) : MixedDegreeLE d (lineEuler p d) :=
  mixedDifference_lineEuler_of_ample p H hH d hdim
theorem mixedEuler_tensor_cons [IsNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H : LineBundle X) (hH : H.IsAmple) (d : ℕ)
    (hdim : topologicalKrullDim X ≤ d)
    (A B : LineBundle X) (ls : List (LineBundle X)) (hlen : ls.length+1=d) :
    mixedEuler p d (A.tensor B :: ls) = mixedEuler p d (A :: ls) + mixedEuler p d (B :: ls) :=
  congrFun (mixedDifference_tensor_cons_of_degree (lineEuler_isoInvariant p d)
    (lineEuler_mixedDegreeLE p H hH d hdim) A B ls hlen) (structureLineBundle X)
theorem topEuler_pow [IsNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H : LineBundle X) (hH : H.IsAmple) (d : ℕ)
    (hdim : topologicalKrullDim X ≤ d) (L : LineBundle X) (n : ℕ) :
    topEuler p d (L.pow n) = (n : ℤ)^d * topEuler p d L := by
  rw [← mixedEuler_replicate p d (L.pow n), ← mixedEuler_replicate p d L]
  have he := mixedTop_two_powers (lineEuler_isoInvariant p d)
    (lineEuler_mixedDegreeLE p H hH d hdim) L L n 0 d 0 (by omega)
  simpa only [List.replicate_zero, List.append_nil, pow_zero, mul_one, mixedEuler] using he
theorem topEuler_tensor_powers_binomial [IsNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H : LineBundle X) (hH : H.IsAmple) (d : ℕ)
    (hdim : topologicalKrullDim X ≤ d) (A B : LineBundle X) (a b : ℕ) :
    topEuler p d ((A.pow a).tensor (B.pow b)) =
      ∑ k ∈ Finset.range (d+1), (d.choose k : ℤ) * (a : ℤ)^k * (b : ℤ)^(d-k) *
        mixedEuler p d (List.replicate k A ++ List.replicate (d-k) B) := by
  rw [← mixedEuler_replicate]
  exact mixedTop_tensor_powers_binomial (lineEuler_isoInvariant p d)
    (lineEuler_mixedDegreeLE p H hH d hdim) A B a b
theorem mixedEuler_tensor_powers_binomial_append [IsNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H : LineBundle X) (hH : H.IsAmple) (d : ℕ)
    (hdim : topologicalKrullDim X ≤ d) (A B : LineBundle X) (a b n : ℕ)
    (ls : List (LineBundle X)) (hlen : n+ls.length=d) :
    mixedEuler p d (List.replicate n ((A.pow a).tensor (B.pow b)) ++ ls) =
      ∑ k ∈ Finset.range (n+1), (n.choose k : ℤ) * (a : ℤ)^k * (b : ℤ)^(n-k) *
        mixedEuler p d (List.replicate k A ++ List.replicate (n-k) B ++ ls) :=
  mixedTop_tensor_powers_binomial_append (lineEuler_isoInvariant p d)
    (lineEuler_mixedDegreeLE p H hH d hdim) A B a b n ls hlen
end
end PiExponent.NumericalAmpleness
end OAI
end

-- === MOD 664: OAI.NumberTheory.PiExponent.Polynomials.MixedSlopePolynomial ===
section
namespace OAI
namespace PiExponent.NumericalAmpleness
noncomputable section
open Polynomial Finset
public def mixedSlopePolynomial (d : ℕ) (c : ℕ → ℝ) : Polynomial ℝ :=
  ∑ k ∈ range (d+1), C ((d.choose k : ℝ) * c k) * X^k
lemma mixedSlopePolynomial_eval (d : ℕ) (c : ℕ → ℝ) (t : ℝ) :
    (mixedSlopePolynomial d c).eval t =
      ∑ k ∈ range (d+1), (d.choose k : ℝ) * c k * t^k := by
  simp only [mixedSlopePolynomial, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
lemma mixedSlopePolynomial_eval_zero (d : ℕ) (c : ℕ → ℝ) :
    (mixedSlopePolynomial d c).eval 0 = c 0 := by
  rw [mixedSlopePolynomial_eval, Finset.sum_range_succ']
  simp
theorem mixedSlopePolynomial_derivative (d : ℕ) (c : ℕ → ℝ) :
    (mixedSlopePolynomial (d+1) c).derivative =
      C ((d+1 : ℕ) : ℝ) * mixedSlopePolynomial d (fun k => c (k+1)) := by
  unfold mixedSlopePolynomial
  rw [Polynomial.derivative_sum, Finset.sum_range_succ']
  simp only [Polynomial.derivative_C_mul_X_pow, Nat.cast_zero, mul_zero,
    C_0, zero_mul, add_zero, Nat.add_sub_cancel]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have h : (((d+1).choose (k+1) : ℕ) : ℝ) * ((k+1 : ℕ) : ℝ) =
      ((d+1 : ℕ) : ℝ) * (d.choose k : ℝ) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq d k).symm
  rw [← mul_assoc, ← C_mul]
  congr 2
  calc
    _ = (((d+1).choose (k+1) : ℝ) * ((k+1 : ℕ) : ℝ)) * c (k+1) := by ring
    _ = _ := by rw [h]; ring
lemma mixedSlopePolynomial_derivative_eval (d : ℕ) (c : ℕ → ℝ) (t : ℝ) :
    (mixedSlopePolynomial (d+1) c).derivative.eval t =
      (d+1 : ℕ) * (mixedSlopePolynomial d (fun k => c (k+1))).eval t := by
  rw [mixedSlopePolynomial_derivative]
  simp
theorem mixedSlopePolynomial_eval_div (d : ℕ) (c : ℕ → ℝ)
    (a b : ℝ) (hb : b ≠ 0) :
    b^d * (mixedSlopePolynomial d c).eval (a/b) =
      ∑ k ∈ range (d+1), (d.choose k : ℝ) * c k * b^(d-k) * a^k := by
  rw [mixedSlopePolynomial_eval, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hp : b^d = b^(d-k) * b^k := by
    rw [← pow_add, Nat.sub_add_cancel hk']
  rw [div_pow, hp]
  field_simp
lemma mixedSlopePolynomial_natDegree_le (d : ℕ) (c : ℕ → ℝ) :
    (mixedSlopePolynomial d c).natDegree ≤ d := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k hk
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
end
end PiExponent.NumericalAmpleness
end OAI
end

-- === MOD 665: OAI.NumberTheory.PiExponent.Cohomology.MixedEulerSlope ===
section
namespace OAI
namespace PiExponent.NumericalAmpleness
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry
variable {X : Scheme.{0}}
public def eulerSlopeCoefficient (p : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)
    (L H : LineBundle X) (k : ℕ) : ℝ :=
  mixedEuler p d (List.replicate k H ++ List.replicate (d-k) L)
public def eulerSlopePolynomial (p : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)
    (L H : LineBundle X) : Polynomial ℝ :=
  mixedSlopePolynomial d (eulerSlopeCoefficient p d L H)
theorem topEuler_iso (p : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)
    (L M : LineBundle X) (e : L.sheaf ≅ M.sheaf) : topEuler p d L = topEuler p d M := by
  have he : (fun n => eulerCharacteristic p d (L.pow n).sheaf) =
      fun n => eulerCharacteristic p d (M.pow n).sheaf := by
    funext n
    exact eulerCharacteristic_iso p ((modulePowFunctor n).mapIso e) d
  unfold topEuler
  rw [he]
theorem mixedEuler_replicate_iso_append (p : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)
    (L M : LineBundle X) (e : L.sheaf ≅ M.sheaf) (n : ℕ) (ls : List (LineBundle X)) :
    mixedEuler p d (List.replicate n L ++ ls) =
      mixedEuler p d (List.replicate n M ++ ls) := by
  have he : mixedDifference (List.replicate n L ++ ls) (lineEuler p d) =
      mixedDifference (List.replicate n M ++ ls) (lineEuler p d) := by
    induction n with
    | zero => rfl
    | succ n ih =>
        simp only [List.replicate_succ, List.cons_append]
        rw [mixedDifference_iso_cons L M e _ _ (lineEuler_isoInvariant p d)]
        exact congrArg (tensorDifference M) ih
  exact congrFun he (structureLineBundle X)
theorem eulerSlopePolynomial_natDegree_le (p : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)
    (L H : LineBundle X) : (eulerSlopePolynomial p d L H).natDegree ≤ d :=
  mixedSlopePolynomial_natDegree_le d _
theorem eulerSlopePolynomial_eval_zero (p : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)
    (L H : LineBundle X) : (eulerSlopePolynomial p d L H).eval 0 = (topEuler p d L : ℝ) := by
  rw [eulerSlopePolynomial, mixedSlopePolynomial_eval_zero]
  simp only [eulerSlopeCoefficient, List.replicate_zero, Nat.sub_zero, List.nil_append,
    mixedEuler_replicate]
theorem topEuler_slopeBundle_eq [IsNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H : LineBundle X) (hH : H.IsAmple) (L : LineBundle X) (d : ℕ)
    (hdim : topologicalKrullDim X ≤ d) (a b : ℕ) (hb : 0 < b) :
    (topEuler p d (slopeBundle L H a b) : ℝ) =
      (b : ℝ)^d * (eulerSlopePolynomial p d L H).eval ((a : ℝ)/b) := by
  have he := topEuler_iso p d (slopeBundle L H a b) ((H.pow a).tensor (L.pow b))
    (moduleTensorComm (L.pow b).sheaf (H.pow a).sheaf)
  rw [he, topEuler_tensor_powers_binomial p H hH d hdim H L a b,
    eulerSlopePolynomial, mixedSlopePolynomial_eval_div d _ _ _ (by exact_mod_cast (Nat.ne_of_gt hb))]
  push_cast
  apply Finset.sum_congr rfl
  intro k hk
  dsimp only [eulerSlopeCoefficient]
  ring
theorem mixedEuler_slopeBundle_eq_append [IsNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H : LineBundle X) (hH : H.IsAmple) (L : LineBundle X) (d : ℕ)
    (hdim : topologicalKrullDim X ≤ d) (a b n : ℕ) (hb : 0 < b)
    (ls : List (LineBundle X)) (hlen : n+ls.length=d) :
    (mixedEuler p d (List.replicate n (slopeBundle L H a b) ++ ls) : ℝ) =
      (b : ℝ)^n * (mixedSlopePolynomial n (fun k =>
        (mixedEuler p d (List.replicate k H ++ List.replicate (n-k) L ++ ls) : ℝ))).eval
          ((a : ℝ)/b) := by
  rw [mixedEuler_replicate_iso_append p d (slopeBundle L H a b)
      ((H.pow a).tensor (L.pow b))
      (moduleTensorComm (L.pow b).sheaf (H.pow a).sheaf),
    mixedEuler_tensor_powers_binomial_append p H hH d hdim H L a b n ls hlen,
    mixedSlopePolynomial_eval_div n _ _ _ (by exact_mod_cast (Nat.ne_of_gt hb))]
  push_cast
  apply Finset.sum_congr rfl
  intro k hk
  ring
theorem eulerSlopeCoefficient_succ (p : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)
    (L H : LineBundle X) (k : ℕ) :
    eulerSlopeCoefficient p (d+1) L H (k+1) =
      (mixedEuler p (d+1) (List.replicate k H ++ List.replicate (d-k) L ++ [H]) : ℝ) := by
  dsimp only [eulerSlopeCoefficient]
  congr 1
  apply mixedEuler_perm
  simpa only [List.replicate_succ, List.cons_append, Nat.add_sub_add_right,
    List.append_nil] using
    (List.perm_middle (a := H)
      (l₁ := List.replicate k H ++ List.replicate (d-k) L) (l₂ := [])).symm
theorem eulerSlopePolynomial_derivative_eval_nat_div [IsNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H : LineBundle X) (hH : H.IsAmple) (L : LineBundle X) (d : ℕ)
    (hdim : topologicalKrullDim X ≤ d+1) (a b : ℕ) (hb : 0 < b) :
    (b : ℝ)^d * (eulerSlopePolynomial p (d+1) L H).derivative.eval ((a : ℝ)/b) =
      (d+1 : ℕ) *
        (mixedEuler p (d+1) (H :: List.replicate d (slopeBundle L H a b)) : ℝ) := by
  rw [eulerSlopePolynomial, mixedSlopePolynomial_derivative_eval]
  have hc : (fun k => eulerSlopeCoefficient p (d+1) L H (k+1)) =
      fun k => (mixedEuler p (d+1)
        (List.replicate k H ++ List.replicate (d-k) L ++ [H]) : ℝ) := by
    funext k
    exact eulerSlopeCoefficient_succ p d L H k
  rw [hc]
  have he := mixedEuler_slopeBundle_eq_append p H hH L (d+1)
    (by simpa only [Nat.cast_add, Nat.cast_one] using hdim) a b d hb [H] (by simp)
  have hp : mixedEuler p (d+1) (List.replicate d (slopeBundle L H a b) ++ [H]) =
      mixedEuler p (d+1) (H :: List.replicate d (slopeBundle L H a b)) := by
    apply mixedEuler_perm
    simpa only [List.append_nil] using
      (List.perm_middle (a := H) (l₁ := List.replicate d (slopeBundle L H a b)) (l₂ := []))
  rw [hp] at he
  calc
    _ = (d+1 : ℕ) * ((b : ℝ)^d * (mixedSlopePolynomial d (fun k =>
        (mixedEuler p (d+1) (List.replicate k H ++ List.replicate (d-k) L ++ [H]) : ℝ))).eval
          ((a : ℝ)/b)) := by ring
    _ = _ := by rw [← he]
theorem mixedEuler_pow_cons [IsNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H : LineBundle X) (hH : H.IsAmple) (d : ℕ)
    (hdim : topologicalKrullDim X ≤ d) (L : LineBundle X) (n : ℕ)
    (ls : List (LineBundle X)) (hlen : ls.length+1=d) :
    mixedEuler p d (L.pow n :: ls) = (n : ℤ) * mixedEuler p d (L :: ls) := by
  have he := congrFun (mixedDifference_pow_cons_of_degree (lineEuler_isoInvariant p d)
    (lineEuler_mixedDegreeLE p H hH d hdim) L n ls hlen) (structureLineBundle X)
  simpa only [mixedEuler, mixedTop, Pi.smul_apply, nsmul_eq_mul,
    Pi.mul_apply, Pi.natCast_apply] using he
theorem topEuler_slopeBundle_split [IsNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H : LineBundle X) (hH : H.IsAmple) (L : LineBundle X) (d : ℕ)
    (hdim : topologicalKrullDim X ≤ d+1) (a b : ℕ) :
    topEuler p (d+1) (slopeBundle L H a b) =
      (b : ℤ) * mixedEuler p (d+1) (L :: List.replicate d (slopeBundle L H a b)) +
      (a : ℤ) * mixedEuler p (d+1) (H :: List.replicate d (slopeBundle L H a b)) := by
  have hd : topologicalKrullDim X ≤ ((d+1 : ℕ) : WithBot ℕ∞) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hdim
  rw [← mixedEuler_replicate p (d+1), List.replicate_succ]
  change mixedEuler p (d+1) (((L.pow b).tensor (H.pow a)) ::
    List.replicate d (slopeBundle L H a b)) = _
  rw [mixedEuler_tensor_cons p H hH (d+1) hd _ _ _ (by simp),
    mixedEuler_pow_cons p H hH (d+1) hd L b _ (by simp),
    mixedEuler_pow_cons p H hH (d+1) hd H a _ (by simp)]
end
end PiExponent.NumericalAmpleness
end OAI
end

-- === MOD 666: OAI.NumberTheory.PiExponent.Cohomology.NumericalEulerSlopeInputs ===
section
namespace OAI
namespace PiExponent.NumericalAmpleness
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry
variable {X : Scheme.{0}}
theorem eulerSlopePolynomial_pos_of_ample [IsNoetherian X] [Nonempty X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H L : LineBundle X) (hH : H.IsAmple) (d : ℕ)
    (hdim : topologicalKrullDim X = d) (a b : ℕ) (hb : 0 < b)
    (hamp : (slopeBundle L H a b).IsAmple) :
    0 < (eulerSlopePolynomial p d L H).eval ((a:ℝ)/b) := by
  have hp : (0:ℝ) < (topEuler p d (slopeBundle L H a b) : ℝ) := by
    exact_mod_cast topEuler_pos_of_ample p (slopeBundle L H a b) hamp d hdim
  rw [topEuler_slopeBundle_eq p H hH L d hdim.le a b hb] at hp
  exact (mul_pos_iff_of_pos_left (pow_pos (by exact_mod_cast hb : (0:ℝ)<b) d)).mp hp
theorem eulerSlopePolynomial_derivative_margin [IsNoetherian X] [Nonempty X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H L : LineBundle X) (hH : H.IsAmple) (d : ℕ)
    (hdim : topologicalKrullDim X = ((d+1:ℕ):WithBot ℕ∞))
    (ε : ℝ) (hmargin : ∀ C : IntegralCurve X,
      ε * (curveDegree p H C : ℝ) ≤ (curveDegree p L C : ℝ))
    (a b : ℕ) (hb : 0 < b) (hamp : (slopeBundle L H a b).IsAmple) :
    ((a:ℝ)/b+ε) * (eulerSlopePolynomial p (d+1) L H).derivative.eval ((a:ℝ)/b) ≤
      ((d+1:ℕ):ℝ) * (eulerSlopePolynomial p (d+1) L H).eval ((a:ℝ)/b) := by
  let M := slopeBundle L H a b
  let TL : ℝ := mixedEuler p (d+1) (L :: List.replicate d M)
  let TH : ℝ := mixedEuler p (d+1) (H :: List.replicate d M)
  let P := eulerSlopePolynomial p (d+1) L H
  have hdimle : topologicalKrullDim X ≤ d+1 := by
    simpa only [Nat.cast_add, Nat.cast_one] using hdim.le
  have hvolume := topEuler_slopeBundle_eq p H hH L (d+1) hdim.le a b hb
  have hsplit : (topEuler p (d+1) M : ℝ) = (b:ℝ)*TL+(a:ℝ)*TH := by
    dsimp only [M, TL, TH]
    exact_mod_cast topEuler_slopeBundle_split p H hH L d hdimle a b
  have heq : (b:ℝ)*TL+(a:ℝ)*TH = (b:ℝ)^(d+1)*P.eval ((a:ℝ)/b) :=
    hsplit.symm.trans hvolume
  have hderivative : (b:ℝ)^d * P.derivative.eval ((a:ℝ)/b) = ((d+1:ℕ):ℝ)*TH :=
    eulerSlopePolynomial_derivative_eval_nat_div p H hH L d hdimle a b hb
  have hmix : ε*TH ≤ TL := mixedTop_curve_margin p H L hH d hdim ε hmargin
    (List.replicate d M) (by simp) (by
      intro A hA
      obtain ⟨_,rfl⟩ := List.mem_replicate.mp hA
      exact hamp)
  have hbR : (0:ℝ) < b := by exact_mod_cast hb
  have hm : ((a:ℝ)+(b:ℝ)*ε)*TH ≤ (b:ℝ)*TL+(a:ℝ)*TH := by
    have h := mul_le_mul_of_nonneg_left hmix hbR.le
    nlinarith
  apply (mul_le_mul_iff_right₀ (pow_pos hbR (d+1))).mp
  change (b:ℝ)^(d+1) * (((a:ℝ)/b+ε)*P.derivative.eval ((a:ℝ)/b)) ≤
    (b:ℝ)^(d+1) * (((d+1:ℕ):ℝ)*P.eval ((a:ℝ)/b))
  calc
    _ = ((a:ℝ)+(b:ℝ)*ε) * ((b:ℝ)^d * P.derivative.eval ((a:ℝ)/b)) := by
      rw [pow_succ]
      field_simp [ne_of_gt hbR]
    _ = ((d+1:ℕ):ℝ) * (((a:ℝ)+(b:ℝ)*ε)*TH) := by rw [hderivative]; ring
    _ ≤ ((d+1:ℕ):ℝ) * ((b:ℝ)*TL+(a:ℝ)*TH) :=
      mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)
    _ = _ := by rw [heq]; ring
theorem isAmple_of_lower_numerical_criterion [IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (r : ℕ) (i : X ⟶ ProjectiveO1.projectiveSpace ℂ (Fin (r+1))) [IsClosedImmersion i]
    (hi : i ≫ polynomialProjectiveProjection ℂ (Fin (r+1)) = p)
    (H L : LineBundle X) (hH : H.IsAmple) (d : ℕ)
    (hdim : topologicalKrullDim X = ((d+1:ℕ):WithBot ℕ∞))
    (hlower : LowerClosedNumericalCriterion p H d)
    (ε : ℝ) (hε : 0 < ε)
    (hmargin : ∀ C : IntegralCurve X,
      ε * (curveDegree p H C : ℝ) ≤ (curveDegree p L C : ℝ)) : L.IsAmple := by
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  let : IsNoetherian X := {}
  exact isAmple_of_lower_criterion_of_euler_slope_polynomial p r i hi H L hH d
    (by simpa only [Nat.cast_add, Nat.cast_one] using hdim.le) hlower ε hε hmargin
    (eulerSlopePolynomial p (d+1) L H)
    (fun a b hb => topEuler_slopeBundle_eq p H hH L (d+1) hdim.le a b hb)
    (eulerSlopePolynomial_pos_of_ample p H L hH (d+1) hdim)
    (eulerSlopePolynomial_derivative_margin p H L hH d hdim ε hmargin)
end
end PiExponent.NumericalAmpleness
end OAI
end

-- === MOD 667: OAI.NumberTheory.PiExponent.Ampleness.NumericalAmplenessTheorem ===
section
namespace OAI
namespace PiExponent.NumericalAmpleness
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry
theorem isAmple_of_uniform_curve_margin_dimension (d : ℕ) :
    ∀ {X : Scheme.{0}} [IsNoetherian X]
      (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
      (H L : LineBundle X), H.IsAmple → topologicalKrullDim X ≤ d →
      ∀ ε : ℝ, 0 < ε →
        (∀ C : IntegralCurve X,
          ε * (curveDegree p H C : ℝ) ≤ (curveDegree p L C : ℝ)) → L.IsAmple := by
  induction d with
  | zero =>
    intro X _ p _ H L hH hdim ε hε hmargin
    exact isAmple_of_proper_dimension_zero p (by simpa using hdim) L
  | succ d ih =>
    have hintegral : ∀ {Y : Scheme.{0}} [IsNoetherian Y] [IsIntegral Y]
        (p : Y ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
        (H L : LineBundle Y), H.IsAmple → topologicalKrullDim Y ≤ ((d+1:ℕ):WithBot ℕ∞) →
        ∀ ε : ℝ, 0 < ε →
          (∀ C : IntegralCurve Y,
            ε * (curveDegree p H C : ℝ) ≤ (curveDegree p L C : ℝ)) → L.IsAmple := by
      intro Y _ _ p _ H L hH hdim ε hε hmargin
      by_cases hsmall : topologicalKrullDim Y ≤ d
      · exact ih p H L hH hsmall ε hε hmargin
      have heq : topologicalKrullDim Y = ((d+1:ℕ):WithBot ℕ∞) := by
        apply le_antisymm hdim
        have hnot : ¬ topologicalKrullDim Y < (d:WithBot ℕ∞)+1 := by
          simpa only [ENat.WithBot.lt_add_one_iff] using hsmall
        simpa only [Nat.cast_add, Nat.cast_one] using le_of_not_gt hnot
      obtain ⟨r, i, hiClosed, hi⟩ := ample_finite_projective_embedding p H hH
      let : IsClosedImmersion i := hiClosed
      apply isAmple_of_lower_numerical_criterion p r i hi H L hH d heq _ ε hε hmargin
      intro I hI M δ hδ hM
      let : IsLocallyNoetherian I.subscheme :=
        LocallyOfFiniteType.isLocallyNoetherian I.subschemeι
      let : CompactSpace I.subscheme := QuasiCompact.compactSpace_of_compactSpace I.subschemeι
      let : IsNoetherian I.subscheme := {}
      exact ih (I.subschemeι ≫ p) (H.pullback I.subschemeι) M
        (hH.pullback_closedImmersion H I.subschemeι) hI δ hδ hM
    intro X _ p _ H L hH hdim ε hε hmargin
    apply isAmple_of_integral_closed_restrictions p L H hH
    intro Y _ j _
    let : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian j
    let : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace j
    let : IsNoetherian Y := {}
    apply hintegral (j ≫ p) (H.pullback j) (L.pullback j)
      (hH.pullback_closedImmersion H j)
      ((ProperAmpleFiniteDimension.closedImmersion_dimension_le j).trans hdim) ε hε
    exact uniform_curve_margin_restrict p L H ε hmargin j
theorem isAmple_of_uniform_curve_margin {X : Scheme.{0}}
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H L : LineBundle X) (hH : H.IsAmple) (ε : ℝ) (hε : 0 < ε)
    (hmargin : ∀ C : IntegralCurve X,
      ε * (curveDegree p H C : ℝ) ≤ (curveDegree p L C : ℝ)) : L.IsAmple := by
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  let : IsNoetherian X := {}
  obtain ⟨d,hd⟩ := ProperAmpleFiniteDimension.exists_dimension_bound_of_proper_ample p H hH
  exact isAmple_of_uniform_curve_margin_dimension d p H L hH hd ε hε hmargin
end
end PiExponent.NumericalAmpleness
end OAI
end

-- === MOD 668: OAI.NumberTheory.PiExponent.Ampleness.NefAmple ===
section
namespace OAI
open Set
open scoped Pointwise
namespace PiExponent.NefAmple
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousConstSMul ℝ E]
public def nonnegativeCone {ι : Type*} (degree : ι → E →L[ℝ] ℝ) : ConvexCone ℝ E where
  carrier := {x | ∀ i, 0 ≤ degree i x}
  smul_mem' := by
    intro c hc x hx i
    simpa only [map_smul, smul_eq_mul] using mul_nonneg hc.le (hx i)
  add_mem' := by
    intro x hx y hy i
    simpa only [map_add] using add_nonneg (hx i) (hy i)
omit [IsTopologicalAddGroup E] [ContinuousConstSMul ℝ E] in
@[simp] theorem mem_nonnegativeCone {ι : Type*} (degree : ι → E →L[ℝ] ℝ) (x : E) :
    x ∈ nonnegativeCone degree ↔ ∀ i, 0 ≤ degree i x := Iff.rfl
omit [IsTopologicalAddGroup E] [ContinuousConstSMul ℝ E] in
theorem isClosed_nonnegativeCone {ι : Type*} (degree : ι → E →L[ℝ] ℝ) :
    IsClosed (nonnegativeCone degree : Set E) := by
  have heq : (nonnegativeCone degree : Set E) = ⋂ i, {x | 0 ≤ degree i x} := by
    ext x
    simp
  rw [heq]
  exact isClosed_iInter (fun i => isClosed_le continuous_const (degree i).continuous)
omit [IsTopologicalAddGroup E] in
theorem pos_smul_mem_interior (C : ConvexCone ℝ E) {x : E}
    (hx : x ∈ interior (C : Set E)) {c : ℝ} (hc : 0 < c) :
    c • x ∈ interior (C : Set E) := by
  have hs : c • (C : Set E) ⊆ (C : Set E) := by
    rintro _ ⟨y, hy, rfl⟩
    exact C.smul_mem hc hy
  apply interior_mono hs
  rw [interior_smul₀ hc.ne']
  exact smul_mem_smul_set hx
omit [ContinuousConstSMul ℝ E] in
theorem add_mem_interior (C : ConvexCone ℝ E) {x y : E}
    (hx : x ∈ C) (hy : y ∈ interior (C : Set E)) :
    x + y ∈ interior (C : Set E) := by
  have hm : x + y ∈ (C : Set E) + interior (C : Set E) := add_mem_add hx hy
  have hi : x + y ∈ interior ((C : Set E) + (C : Set E)) :=
    subset_interior_add_right hm
  apply interior_mono (s := (C : Set E) + (C : Set E)) ?_ hi
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact C.add_mem ha hb
theorem positive_combination_mem_interior (C : ConvexCone ℝ E) {x y : E}
    (hx : x ∈ C) (hy : y ∈ interior (C : Set E)) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    a • x + b • y ∈ interior (C : Set E) :=
  add_mem_interior C (C.smul_mem ha hx) (pos_smul_mem_interior C hy hb)
theorem combination_denominator_pos {a σ : ℝ} (ha : 1 < a) (hσ : 0 < σ) :
    0 < a * (1 + σ) - 1 := by
  have hp : 0 < a * σ := mul_pos (zero_lt_one.trans ha) hσ
  nlinarith
omit [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousConstSMul ℝ E] in
theorem interpolation_divisor_identity (A F : E) {a σ : ℝ}
    (ha : 1 < a) (hσ : 0 < σ) :
    ((a - 1) / (a * (1 + σ) - 1)) • (A - (1 + σ) • F) +
      (σ / (a * (1 + σ) - 1)) • (a • A - F) = A - F := by
  have hd : a * (1 + σ) - 1 ≠ 0 := (combination_denominator_pos ha hσ).ne'
  have hA : (a - 1) / (a * (1 + σ) - 1) +
      σ / (a * (1 + σ) - 1) * a = 1 := by field_simp; ring
  have hF : ((a - 1) / (a * (1 + σ) - 1)) * (1 + σ) +
      σ / (a * (1 + σ) - 1) = 1 := by field_simp; ring
  calc
    _ = ((a - 1) / (a * (1 + σ) - 1) + σ / (a * (1 + σ) - 1) * a) • A -
        (((a - 1) / (a * (1 + σ) - 1)) * (1 + σ) + σ / (a * (1 + σ) - 1)) • F := by
          simp only [smul_sub, smul_smul]
          rw [add_smul, add_smul]
          abel
    _ = A - F := by rw [hA, hF, one_smul, one_smul]
theorem interpolation_divisor_mem_interior (C : ConvexCone ℝ E) (A F : E)
    {a σ : ℝ} (ha : 1 < a) (hσ : 0 < σ)
    (hne : A - (1 + σ) • F ∈ C)
    (hin : a • A - F ∈ interior (C : Set E)) :
    A - F ∈ interior (C : Set E) := by
  have hd := combination_denominator_pos ha hσ
  rw [← interpolation_divisor_identity A F ha hσ]
  exact positive_combination_mem_interior C hne hin
    (div_pos (sub_pos.mpr ha) hd) (div_pos hσ hd)
omit [IsTopologicalAddGroup E] [ContinuousConstSMul ℝ E] in
theorem interpolation_degree_margin (degree : E →L[ℝ] ℝ) (A F : E)
    {a σ : ℝ} (ha : 1 < a) (hσ : 0 < σ)
    (hne : 0 ≤ degree (A - (1 + σ) • F)) :
    (σ / (a * (1 + σ) - 1)) * degree (a • A - F) ≤ degree (A - F) := by
  have hcoef : 0 < (a - 1) / (a * (1 + σ) - 1) :=
    div_pos (sub_pos.mpr ha) (combination_denominator_pos ha hσ)
  have he := congrArg degree (interpolation_divisor_identity A F ha hσ)
  simp only [map_add, map_smul, smul_eq_mul] at he
  have hn := mul_nonneg hcoef.le hne
  linarith
omit [IsTopologicalAddGroup E] [ContinuousConstSMul ℝ E] in
theorem interpolation_degree_pos (degree : E →L[ℝ] ℝ) (A F : E)
    {a σ : ℝ} (ha : 1 < a) (hσ : 0 < σ)
    (hne : 0 ≤ degree (A - (1 + σ) • F))
    (hpos : 0 < degree (a • A - F)) : 0 < degree (A - F) :=
  (mul_pos (div_pos hσ (combination_denominator_pos ha hσ)) hpos).trans_le
    (interpolation_degree_margin degree A F ha hσ hne)
end PiExponent.NefAmple
end OAI
end

-- === MOD 669: OAI.NumberTheory.PiExponent.LocalAlgebra.InvertibleIdealAway ===
section
namespace OAI
noncomputable section
namespace PiExponent.InvertibleIdealAway
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.Geometry PiExponentSeshadri.InvertibleLocal
variable {X B C : Scheme.{0}}
private theorem isIso_of_comp_iso_hom {D : Type*} [Category D]
    {A B C : D} (f : A ⟶ B) (e : B ≅ C) (h : IsIso (f ≫ e.hom)) : IsIso f :=
  (isIso_comp_right_iff f e.hom).mp h
theorem restrictedInclusion_isIso_of_unit
    (I : X.IdealSheafData) (p : B ⟶ X)
    (J : LineBundle B) (ι : J.sheaf ⟶ structureSheaf B)
    (hJ : PresentsPullbackIdeal I p J ι)
    (U : B.Opens) (V : X.affineOpens) (hUV : U ≤ p ⁻¹ᵁ V.1)
    (hunit : (I.comap p).comap U.ι = ⊤) :
    IsIso (restrictedInclusion J ι U.ι) := by
  have : Mono ι := hJ.1
  let φ := restrictedInclusion J ι U.ι
  have : Mono φ := inferInstance
  apply PiExponentSeshadri.IdealModule.isIso_of_affine_app
  intro W
  have himage : ((φ.val.app (op W.1)).hom).range = ⊤ := by
    change ((restrictedInclusion J ι U.ι).val.app (op W.1)).hom.range = _
    rw [restricted_image_on_chart J ι hJ U.ι W V
      ((U.ι_image_le W.1).trans hUV), hunit]
    rfl
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · have : Mono φ.val := inferInstanceAs
      (Mono ((Scheme.Modules.toPresheafOfModules U.toScheme).map φ))
    exact PresheafOfModules.injective_of_mono φ.val (op W.1)
  · intro r
    have hr : r ∈ ((φ.val.app (op W.1)).hom).range := by
      rw [himage]
      trivial
    exact hr
theorem inclusion_isIso_of_comap_top
    (I : X.IdealSheafData) (p : B ⟶ X)
    (J : LineBundle B) (ι : J.sheaf ⟶ structureSheaf B)
    (hJ : PresentsPullbackIdeal I p J ι) (hunit : I.comap p = ⊤) : IsIso ι := by
  apply PiExponentSeshadri.SectionOpens.isIso_of_locally_isIso
  intro b
  obtain ⟨V, hV, hbV, -⟩ := exists_isAffineOpen_mem_and_subset
    (show p b ∈ (⊤ : X.Opens) from trivial)
  let U := p ⁻¹ᵁ V
  have hi : IsIso (restrictedInclusion J ι U.ι) :=
    restrictedInclusion_isIso_of_unit I p J ι hJ U ⟨V, hV⟩ le_rfl (by
      rw [hunit, Scheme.IdealSheafData.comap_top])
  refine ⟨U, hbV, ?_⟩
  exact isIso_of_comp_iso_hom ((Scheme.Modules.restrictFunctor U.ι).map ι)
    (Scheme.Modules.restrictUnitIso U.ι) hi
theorem pullback_map_isIso_of_factors
    {M N : B.Modules} (ι : M ⟶ N) (g : C ⟶ B)
    (U : B.Opens) (h : C ⟶ U.toScheme) (hfac : h ≫ U.ι = g)
    [IsIso ((Scheme.Modules.restrictFunctor U.ι).map ι)] :
    IsIso ((Scheme.Modules.pullback g).map ι) := by
  have : IsIso ((Scheme.Modules.pullback U.ι).map ι) :=
    (NatIso.isIso_map_iff (Scheme.Modules.restrictFunctorIsoPullback U.ι) ι).mp inferInstance
  have : IsIso ((Scheme.Modules.pullback h).map ((Scheme.Modules.pullback U.ι).map ι)) :=
    inferInstance
  have hcomp : IsIso ((Scheme.Modules.pullback (h ≫ U.ι)).map ι) :=
    (NatIso.isIso_map_iff (Scheme.Modules.pullbackComp h U.ι) ι).mp (by
      change IsIso ((Scheme.Modules.pullback h).map ((Scheme.Modules.pullback U.ι).map ι))
      infer_instance)
  exact hfac ▸ hcomp
theorem pullback_inclusion_isIso_of_avoids
    (I : X.IdealSheafData) (p : B ⟶ X)
    (J : LineBundle B) (ι : J.sheaf ⟶ structureSheaf B)
    (hJ : PresentsPullbackIdeal I p J ι) (g : C ⟶ B)
    (havoid : ∀ c, (g ≫ p) c ∉ I.support) :
    IsIso ((Scheme.Modules.pullback g).map ι) := by
  let V : X.Opens := ⟨(I.support : Set X)ᶜ, I.support.isClosed.isOpen_compl⟩
  let U : B.Opens := p ⁻¹ᵁ V
  have hunit : I.comap (U.ι ≫ p) = ⊤ :=
    CompactJetIdeal.restrict_eq_top_of_disjoint I (U.ι ≫ p) (fun u => u.property)
  have hpresent := presents_restrict_general I p J ι hJ U.ι
  have hinc : IsIso (restrictedInclusion J ι U.ι) :=
    inclusion_isIso_of_comap_top I (U.ι ≫ p) (restrictLineBundle J U.ι)
      (restrictedInclusion J ι U.ι) hpresent hunit
  have : IsIso ((Scheme.Modules.restrictFunctor U.ι).map ι) :=
    isIso_of_comp_iso_hom ((Scheme.Modules.restrictFunctor U.ι).map ι)
      (Scheme.Modules.restrictUnitIso U.ι) hinc
  have hrange : Set.range g ⊆ Set.range U.ι := by
    rintro _ ⟨c, rfl⟩
    exact ⟨⟨g c, havoid c⟩, rfl⟩
  let h : C ⟶ U.toScheme := IsOpenImmersion.lift U.ι g hrange
  exact pullback_map_isIso_of_factors ι g U h (IsOpenImmersion.lift_fac _ _ _)
public def pullbackInclusion (J : LineBundle B) (ι : J.sheaf ⟶ structureSheaf B)
    (g : C ⟶ B) : (J.pullback g).sheaf ⟶ structureSheaf C :=
  (Scheme.Modules.pullback g).map ι ≫ (pullbackUnitIso g).hom
public def pullbackIsoOfAvoids
    (I : X.IdealSheafData) (p : B ⟶ X)
    (J : LineBundle B) (ι : J.sheaf ⟶ structureSheaf B)
    (hJ : PresentsPullbackIdeal I p J ι) (g : C ⟶ B)
    (havoid : ∀ c, (g ≫ p) c ∉ I.support) :
    (J.pullback g).sheaf ≅ structureSheaf C := by
  exact @asIso C.Modules _ _ _ ((Scheme.Modules.pullback g).map ι)
    (pullback_inclusion_isIso_of_avoids I p J ι hJ g havoid) ≪≫ pullbackUnitIso g
public def pullbackIsoOfComapTop
    (I : X.IdealSheafData) (p : B ⟶ X)
    (J : LineBundle B) (ι : J.sheaf ⟶ structureSheaf B)
    (hJ : PresentsPullbackIdeal I p J ι) (g : C ⟶ B)
    (hunit : I.comap (g ≫ p) = ⊤) :
    (J.pullback g).sheaf ≅ structureSheaf C := by
  apply pullbackIsoOfAvoids I p J ι hJ g
  intro c hc
  have hm : c ∈ (I.comap (g ≫ p)).support := by
    rw [Scheme.IdealSheafData.support_comap]
    exact hc
  rw [hunit] at hm
  exact hm
end PiExponent.InvertibleIdealAway
end
end OAI
end

-- === MOD 670: OAI.NumberTheory.PiExponent.Ampleness.BlowupCurveMargin ===
section
namespace OAI
noncomputable section
namespace PiExponent.BlowupCurveMargin
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry
open NumericalAmpleness
variable {B X : Scheme.{0}}
theorem curve_degree_laws (p : B ⟶ Spec (.of ℂ)) [IsProper p]
    (H : LineBundle B) (hH : H.IsAmple) (C : IntegralCurve B) :
    (∀ L M : LineBundle B, curveDegree p (L.tensor M) C =
      curveDegree p L C + curveDegree p M C) ∧
    (∀ (L : LineBundle B) (n : ℕ), curveDegree p (L.pow n) C =
      (n : ℤ) * curveDegree p L C) := by
  let HC := H.pullback C.embedding
  have hHC : HC.IsAmple := LineBundle.IsAmple.pullback_closedImmersion H hH C.embedding
  have hfinite := CurveDegree.finite_line_cohomology_of_ample (C.embedding ≫ p) HC hHC
  have hH2 : CurveDegree.LineCohomologyTwoZero C.scheme := by
    intro M
    exact ⟨fun a b =>
      (lineBundle_cohomology_zero_of_dimension_le 1 (C.embedding ≫ p) HC hHC M
        C.dimension.le 2 (by omega) a).trans
      (lineBundle_cohomology_zero_of_dimension_le 1 (C.embedding ≫ p) HC hHC M
        C.dimension.le 2 (by omega) b).symm⟩
  exact ⟨fun L M => curveDegree_tensor p H hH L M C hfinite hH2,
    fun L n => curveDegree_pow p H hH L C hfinite hH2 n⟩
public def marginCoefficient (a : ℕ) (σ : ℝ) : ℝ := σ / ((a : ℝ) * (1 + σ) - 1)
theorem marginCoefficient_pos {a : ℕ} (ha : 1 < a) {σ : ℝ} (hσ : 0 < σ) :
    0 < marginCoefficient a σ := by
  apply div_pos hσ
  exact NefAmple.combination_denominator_pos (by exact_mod_cast ha) hσ
theorem margin_of_nonnegative_degree
    (p : B ⟶ Spec (.of ℂ)) [IsProper p] (A J : LineBundle B)
    (a : ℕ) (ha : 1 < a) (hample : ((A.pow a).tensor J).IsAmple)
    (σ : ℝ) (hσ : 0 < σ) (C : IntegralCurve B)
    (hn : 0 ≤ (curveDegree p A C : ℝ) + (1 + σ) * (curveDegree p J C : ℝ)) :
    marginCoefficient a σ * (curveDegree p ((A.pow a).tensor J) C : ℝ) ≤
      (curveDegree p (A.tensor J) C : ℝ) := by
  obtain ⟨ht,hp⟩ := curve_degree_laws p ((A.pow a).tensor J) hample C
  rw [ht, hp, ht]
  push_cast
  unfold marginCoefficient
  have ha' : 1 < (a : ℝ) := by exact_mod_cast ha
  have hd := NefAmple.combination_denominator_pos ha' hσ
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hd).mpr
  have hn' := mul_nonneg (sub_pos.mpr ha').le hn
  nlinarith
theorem curveDegree_zero_of_frame (p : B ⟶ Spec (.of ℂ))
    (J : LineBundle B) (C : IntegralCurve B)
    (e : (J.pullback C.embedding).sheaf ≅ structureSheaf C.scheme) :
    curveDegree p J C = 0 := by
  unfold curveDegree
  change eulerCharacteristic (C.embedding ≫ p) 1 (J.pullback C.embedding).sheaf - _ = 0
  rw [eulerCharacteristic_iso (C.embedding ≫ p) e 1]
  exact sub_self _
theorem margin_of_exceptional_frame
    (p : B ⟶ Spec (.of ℂ)) [IsProper p] (A J : LineBundle B)
    (a : ℕ) (ha : 1 < a) (hample : ((A.pow a).tensor J).IsAmple)
    (σ : ℝ) (hσ : 0 < σ) (C : IntegralCurve B)
    (e : (J.pullback C.embedding).sheaf ≅ structureSheaf C.scheme) :
    marginCoefficient a σ * (curveDegree p ((A.pow a).tensor J) C : ℝ) ≤
      (curveDegree p (A.tensor J) C : ℝ) := by
  have hj := curveDegree_zero_of_frame p J C e
  have hpos := curveDegree_pos_of_ample p ((A.pow a).tensor J) hample C
  obtain ⟨ht,hp⟩ := curve_degree_laws p ((A.pow a).tensor J) hample C
  rw [ht, hp, hj, add_zero] at hpos
  have ha' : (0 : ℤ) < a := by exact_mod_cast (Nat.zero_lt_of_lt ha)
  have hA := (mul_pos_iff_of_pos_left ha').mp hpos
  apply margin_of_nonnegative_degree p A J a ha hample σ hσ C
  rw [hj]
  simpa using (show (0 : ℝ) ≤ (curveDegree p A C : ℝ) by exact_mod_cast hA.le)
theorem margin_of_avoids_center
    (p : B ⟶ Spec (.of ℂ)) [IsProper p]
    (I : X.IdealSheafData) (π : B ⟶ X) (A J : LineBundle B)
    (ι : J.sheaf ⟶ structureSheaf B) (hJ : PresentsPullbackIdeal I π J ι)
    (a : ℕ) (ha : 1 < a) (hample : ((A.pow a).tensor J).IsAmple)
    (σ : ℝ) (hσ : 0 < σ) (C : IntegralCurve B)
    (havoid : ∀ c : C.scheme, (C.embedding ≫ π) c ∉ I.support) :
    marginCoefficient a σ * (curveDegree p ((A.pow a).tensor J) C : ℝ) ≤
      (curveDegree p (A.tensor J) C : ℝ) :=
  margin_of_exceptional_frame p A J a ha hample σ hσ C
    (InvertibleIdealAway.pullbackIsoOfAvoids I π J ι hJ C.embedding havoid)
theorem margin_of_image_outside_chart
    (p : B ⟶ Spec (.of ℂ)) [IsProper p]
    (I : X.IdealSheafData) (π : B ⟶ X) (A J : LineBundle B)
    (ι : J.sheaf ⟶ structureSheaf B) (hJ : PresentsPullbackIdeal I π J ι)
    (a : ℕ) (ha : 1 < a) (hample : ((A.pow a).tensor J).IsAmple)
    (σ : ℝ) (hσ : 0 < σ) (C : IntegralCurve B)
    (U : X.Opens) (hsupport : (I.support : Set X) ⊆ U)
    (hmiss : ∀ c : C.scheme, (C.embedding ≫ π) c ∉ U) :
    marginCoefficient a σ * (curveDegree p ((A.pow a).tensor J) C : ℝ) ≤
      (curveDegree p (A.tensor J) C : ℝ) :=
  margin_of_avoids_center p I π A J ι hJ a ha hample σ hσ C
    (fun c hc => hmiss c (hsupport hc))
theorem margin_of_contracted
    (p : B ⟶ Spec (.of ℂ)) [IsProper p] (π : B ⟶ X)
    (L : LineBundle X) (J : LineBundle B)
    (a : ℕ) (ha : 1 < a) (hample : (((L.pullback π).pow a).tensor J).IsAmple)
    (σ : ℝ) (hσ : 0 < σ) (C : IntegralCurve B)
    (x : X) (hc : Set.range (C.embedding ≫ π) ⊆ ({x} : Set X)) :
    marginCoefficient a σ * (curveDegree p (((L.pullback π).pow a).tensor J) C : ℝ) ≤
      (curveDegree p ((L.pullback π).tensor J) C : ℝ) := by
  have hA := ConstantPullbackDegree.curveDegree_eq_zero_of_contracted p L π C x hc
  have hpos := curveDegree_pos_of_ample p (((L.pullback π).pow a).tensor J) hample C
  obtain ⟨ht,hp⟩ := curve_degree_laws p (((L.pullback π).pow a).tensor J) hample C
  rw [ht, hp, hA, mul_zero, zero_add] at hpos
  apply margin_of_nonnegative_degree p (L.pullback π) J a ha hample σ hσ C
  rw [hA]
  exact add_nonneg (by norm_num) (mul_nonneg (by linarith)
    (by exact_mod_cast hpos.le))
variable {ν Λ D : ℝ} (d : AdmissibleParameters ν Λ D)
variable {E : Type*} [Field E] [Algebra ℂ E] [Algebra.EssFiniteType ℂ E]
public def contactSum (y : E) (x : Fin d.m → E)
    (hgen : IntermediateField.adjoin ℂ
      (Set.range (Fin.cases y x : Fin (d.m+1) → E)) = ⊤)
    (htrdeg : Algebra.trdeg ℂ E = 1) : ℝ :=
  let hres := PlaceLocalRing.residue_integral htrdeg.le
  let hfinite := CurveParameterFinite.finite_over_every_parameter ℂ E htrdeg
  let z : Fin (d.m+1) → E := Fin.cases y x
  let hz := CurveInequality.nonconstant_coordinates z hgen htrdeg
  ∑ q ∈ CurveContactFamily.places hfinite z d.curveCenters hz,
    (CurveContactFamily.contact hres hfinite z d.curveCenters hz d.curveJetWeights q : ℝ)
public def poleDegree (y : E) (x : Fin d.m → E) (htrdeg : Algebra.trdeg ℂ E = 1) : ℝ :=
  CurveContactSum.weightedDegree
    (CurveParameterFinite.finite_over_every_parameter ℂ E htrdeg)
    (Fin.cases y x : Fin (d.m+1) → E) d.curveDegreeWeights
theorem actual_contact_bound (y : E) (x : Fin d.m → E)
    (hgen : IntermediateField.adjoin ℂ
      (Set.range (Fin.cases y x : Fin (d.m+1) → E)) = ⊤)
    (htrdeg : Algebra.trdeg ℂ E = 1) :
    (1 + (d.sigma : ℝ)) * contactSum d y x hgen htrdeg ≤ poleDegree d y x htrdeg :=
  d.exact_weighted_curve_inequality y x hgen htrdeg
theorem margin_of_actual_contact_degrees
    (p : B ⟶ Spec (.of ℂ)) [IsProper p] (A J : LineBundle B)
    (a : ℕ) (ha : 1 < a) (hample : ((A.pow a).tensor J).IsAmple)
    (C : IntegralCurve B) (y : E) (x : Fin d.m → E)
    (hgen : IntermediateField.adjoin ℂ
      (Set.range (Fin.cases y x : Fin (d.m+1) → E)) = ⊤)
    (htrdeg : Algebra.trdeg ℂ E = 1) (R : ℚ) (hR : 0 < R)
    (hA : (curveDegree p A C : ℝ) = (R : ℝ) * poleDegree d y x htrdeg)
    (hJ : (curveDegree p J C : ℝ) = -(R : ℝ) * contactSum d y x hgen htrdeg) :
    marginCoefficient a d.sigma * (curveDegree p ((A.pow a).tensor J) C : ℝ) ≤
      (curveDegree p (A.tensor J) C : ℝ) := by
  apply margin_of_nonnegative_degree p A J a ha hample d.sigma d.sigma_pos C
  rw [hA, hJ]
  have hR' : (0 : ℝ) ≤ R := by exact_mod_cast hR.le
  have h := mul_le_mul_of_nonneg_left (actual_contact_bound d y x hgen htrdeg) hR'
  nlinarith
end PiExponent.BlowupCurveMargin
end
end OAI
end

-- === MOD 671: OAI.NumberTheory.PiExponent.Geometry.CurveNormalizationDimension ===
section
namespace OAI
noncomputable section
namespace PiExponent.CurveNormalizationModel
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponent.CurveZeroPole
open scoped Polynomial
universe u
variable {F E : Type u} [Field F] [Field E] [Algebra F E]
variable (f : E) (hf : Transcendental F f)
public def parameterCurveOpenCover : (parameterCurve f hf).OpenCover where
  I₀ := Bool
  X b := if b then Spec (.of (parameterChart f⁻¹ (transcendental_inverse f hf)))
    else Spec (.of (parameterChart f hf))
  f b := by
    cases b
    · exact zeroChartInclusion f hf
    · exact infinityChartInclusion f hf
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    constructor
    · intro x
      rcases parameterCurve_twoChartCover f hf x with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · exact ⟨false, q, rfl⟩
      · exact ⟨true, q, rfl⟩
    · intro b
      cases b <;> infer_instance
public instance parameterChart_noetherian [CharZero F]
    [FiniteDimensional (IntermediateField.adjoin F {f}) E] :
    IsNoetherianRing (parameterChart f hf) := by
  let := parameterAlgebra f hf
  let := parameterPolynomialAlgebra f hf
  let := parameter_scalarTower f hf
  let := parameter_finite f hf
  infer_instance
public instance parameterCurve_noetherian [CharZero F]
    [FiniteDimensional (IntermediateField.adjoin F {f}) E] :
    IsNoetherian (parameterCurve f hf) := by
  let : FiniteDimensional (IntermediateField.adjoin F {f⁻¹}) E :=
    (adjoin_inverse_eq (F := F) f).symm ▸ inferInstance
  have hlocal : ∀ b, IsLocallyNoetherian ((parameterCurveOpenCover f hf).X b) := by
    intro b
    cases b <;> dsimp [parameterCurveOpenCover] <;> infer_instance
  have : IsLocallyNoetherian (parameterCurve f hf) :=
    (isLocallyNoetherian_iff_openCover (parameterCurveOpenCover f hf)).mpr hlocal
  exact ⟨⟩
noncomputable local instance (X : Type*) [TopologicalSpace X] [T0Space X] : PartialOrder X := specializationOrder X
theorem parameterCurve_dimension_le_one [CharZero F]
    [FiniteDimensional (IntermediateField.adjoin F {f}) E] :
    topologicalKrullDim (parameterCurve f hf) ≤ 1 := by
  have hs (x : parameterCurve f hf) :
      ringKrullDim ((parameterCurve f hf).presheaf.stalk x) ≤ 1 := by
    by_cases hx : x = genericPoint (parameterCurve f hf)
    · subst x
      change ringKrullDim (parameterCurve f hf).functionField ≤ 1
      have h : Ring.KrullDimLE 1 (parameterCurve f hf).functionField := inferInstance
      exact (Ring.krullDimLE_iff.mp h)
    · let := parameterCurve_stalkDVR f hf x hx
      exact (Ring.krullDimLE_iff.mp (inferInstance :
        Ring.KrullDimLE 1 ((parameterCurve f hf).presheaf.stalk x)))
  change Order.krullDim (IrreducibleCloseds (parameterCurve f hf)) ≤ 1
  rw [Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := parameterCurve f hf)),
    Order.krullDim_eq_iSup_coheight]
  exact iSup_le fun x => by simpa only [ringKrullDim_stalk_eq_coheight] using hs x
theorem parameterCurve_isClosed_of_ne_generic [CharZero F]
    [FiniteDimensional (IntermediateField.adjoin F {f}) E]
    (x : parameterCurve f hf) (hx : x ≠ genericPoint (parameterCurve f hf)) :
    IsClosed ({x} : Set (parameterCurve f hf)) := by
  apply closure_subset_iff_isClosed.mp
  intro y hy
  have hyx : y ≤ x := specializes_iff_mem_closure.mpr hy
  by_contra hne
  have hylt : y < x := lt_of_le_of_ne hyx (by simpa using hne)
  have hdim : Order.krullDim (parameterCurve f hf) ≤ 1 := by
    have h := parameterCurve_dimension_le_one f hf
    change Order.krullDim (IrreducibleCloseds (parameterCurve f hf)) ≤ 1 at h
    rwa [Order.krullDim_eq_of_orderIso
      (irreducibleSetEquivPoints (α := parameterCurve f hf))] at h
  have hyco : Order.coheight y ≤ (1 : ℕ∞) := by
    exact_mod_cast (Order.coheight_le_krullDim y).trans hdim
  have hxco : Order.coheight x < (1 : ℕ∞) :=
    Order.coheight_le_coe_iff.mp hyco x hylt
  have hxmax : IsMax x := Order.coheight_eq_zero.mp (Order.lt_one_iff.mp hxco)
  exact hx hxmax.eq_top
theorem parameterCurve_exists_nongeneric [CharZero F]
    [FiniteDimensional (IntermediateField.adjoin F {f}) E] :
    ∃ x : parameterCurve f hf, x ≠ genericPoint (parameterCurve f hf) := by
  let := parameterAlgebra f hf
  let := parameterPolynomialAlgebra f hf
  let := parameter_scalarTower f hf
  let := parameter_finite f hf
  let S := parameterChart f hf
  let : Module.IsTorsionFree F[X] S :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr
      (FunctionField.ringOfIntegers.algebraMap_injective F E)
  obtain ⟨q⟩ := (inferInstance : Nonempty ((zeroPrime F).primesOver S))
  let z : PrimeSpectrum S := ⟨q.val, q.property.1⟩
  have hz : z.asIdeal ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver (zeroPrime_ne_bot F) q.property
  refine ⟨zeroChartInclusion f hf z, ?_⟩
  intro heq
  have hgen := genericPoint_eq_of_isOpenImmersion (zeroChartInclusion f hf)
  have he : z = genericPoint (Spec (.of S)) :=
    (zeroChartInclusion f hf).isOpenEmbedding.injective (heq.trans hgen.symm)
  apply hz
  rw [he, genericPoint_eq_bot_of_affine]
  rfl
theorem parameterCurve_isClosed_iff_ne_generic [CharZero F]
    [FiniteDimensional (IntermediateField.adjoin F {f}) E]
    (x : parameterCurve f hf) :
    IsClosed ({x} : Set (parameterCurve f hf)) ↔
      x ≠ genericPoint (parameterCurve f hf) := by
  constructor
  · intro hclosed heq
    subst x
    obtain ⟨y, hy⟩ := parameterCurve_exists_nongeneric f hf
    have hy' : y ∈ closure ({genericPoint (parameterCurve f hf)} :
        Set (parameterCurve f hf)) := by rw [genericPoint_closure]; trivial
    rw [hclosed.closure_eq] at hy'
    exact hy hy'
  · exact parameterCurve_isClosed_of_ne_generic f hf x
end PiExponent.CurveNormalizationModel
end
end OAI
end

-- === MOD 672: OAI.NumberTheory.PiExponent.Geometry.CurveNormalizationOverlap ===
section
namespace OAI
noncomputable section
namespace PiExponent.CurveNormalizationModel
open scoped Polynomial
open AlgebraicGeometry CategoryTheory
open PiExponent.CurveZeroPole
universe u
variable {F E : Type u} [Field F] [Field E] [Algebra F E]
variable (f : E) (hf : Transcendental F f)
theorem zeroOverlap_range :
    letI := parameterPolynomialAlgebra f hf
    Set.range (zeroOverlap f hf) =
      (PrimeSpectrum.basicOpen (algebraMap F[X] (parameterChart f hf) Polynomial.X) :
        Set (PrimeSpectrum (parameterChart f hf))) := by
  let := parameterPolynomialAlgebra f hf
  let := parameterLaurentAlgebra f hf
  let := parameterLaurent_scalarTower f hf
  let : Algebra (parameterChart f hf) (parameterLaurentChart f hf) :=
    (parameterChartOverlapHom f hf).toAlgebra
  have hX : algebraMap F[X] E Polynomial.X = f := by
    rw [parameterPolynomialAlgebra_map]; simp
  have : IsLocalization.Away f E := IsLocalization.of_le_isUnit (by
    rintro x ⟨n, rfl⟩
    exact (isUnit_iff_ne_zero.mpr (show f ≠ 0 from fun h0 => hf (h0 ▸ isAlgebraic_zero))).pow n)
  have : IsLocalization.Away (algebraMap F[X] E Polynomial.X) E := by
    simpa only [hX] using (inferInstance : IsLocalization.Away f E)
  have : IsLocalization.Away (algebraMap F[X] (parameterChart f hf) Polynomial.X)
      (parameterLaurentChart f hf) :=
    integralClosureTower_isLocalizationAway (S := LaurentPolynomial F) (E := E) Polynomial.X
  exact PrimeSpectrum.localization_away_comap_range _ _
theorem infinityOverlap_range :
    letI := parameterPolynomialAlgebra f⁻¹ (transcendental_inverse f hf)
    Set.range (infinityOverlap f hf) =
      (PrimeSpectrum.basicOpen
        (algebraMap F[X] (parameterChart f⁻¹ (transcendental_inverse f hf)) Polynomial.X) :
        Set (PrimeSpectrum (parameterChart f⁻¹ (transcendental_inverse f hf)))) := by
  let e := (reciprocalLaurentChartEquiv f hf).symm
  have : IsIso (CommRingCat.ofHom e.toRingHom) :=
    inferInstanceAs (IsIso e.toCommRingCatIso.hom)
  let g := Spec.map (CommRingCat.ofHom e.toRingHom)
  have : IsIso g :=
    inferInstanceAs (IsIso (Scheme.Spec.mapIso e.toCommRingCatIso.op).hom)
  have hfac : infinityOverlap f hf =
      g ≫ zeroOverlap f⁻¹ (transcendental_inverse f hf) := by
    unfold infinityOverlap zeroOverlap
    rw [CommRingCat.ofHom_comp, Spec.map_comp]
  have hrange : Set.range (infinityOverlap f hf) =
      Set.range (zeroOverlap f⁻¹ (transcendental_inverse f hf)) := by
    rw [hfac]
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨g z, rfl⟩
    · rintro ⟨z, rfl⟩
      obtain ⟨w, rfl⟩ := g.surjective z
      exact ⟨w, rfl⟩
  exact hrange.trans (zeroOverlap_range f⁻¹ (transcendental_inverse f hf))
theorem infinityChart_mem_zero_iff
    (x : Spec (.of (parameterChart f⁻¹ (transcendental_inverse f hf)))) :
    infinityChartInclusion f hf x ∈ Set.range (zeroChartInclusion f hf) ↔
      x ∈ Set.range (infinityOverlap f hf) := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨k, fi, fj, z, hzi, hzj⟩ :=
      (Scheme.IsLocallyDirected.ι_eq_ι_iff
        (Limits.span (zeroOverlap f hf) (infinityOverlap f hf))).mp hy
    cases k with
    | none =>
      refine ⟨z, ?_⟩
      have he : fj = Limits.WalkingSpan.Hom.snd := Subsingleton.elim _ _
      have h' : (infinityOverlap f hf) z = x := by rw [he, Limits.span_map_snd] at hzj; exact hzj
      exact h'
    | some k =>
      cases k with
      | left =>
        cases (show Limits.WidePushoutShape.Hom
          (some Limits.WalkingPair.left) (some Limits.WalkingPair.right) from fj)
      | right =>
        cases (show Limits.WidePushoutShape.Hom
          (some Limits.WalkingPair.right) (some Limits.WalkingPair.left) from fi)
  · rintro ⟨z, rfl⟩
    refine ⟨zeroOverlap f hf z, ?_⟩
    exact congrArg (fun g => g z) (parameterCurve_overlap_compatibility f hf)
theorem zeroChart_mem_infinity_iff
    (x : Spec (.of (parameterChart f hf))) :
    zeroChartInclusion f hf x ∈ Set.range (infinityChartInclusion f hf) ↔
      x ∈ Set.range (zeroOverlap f hf) := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨k, fi, fj, z, hzi, hzj⟩ :=
      (Scheme.IsLocallyDirected.ι_eq_ι_iff
        (Limits.span (zeroOverlap f hf) (infinityOverlap f hf))).mp hy.symm
    cases k with
    | none =>
      refine ⟨z, ?_⟩
      have he : fi = Limits.WalkingSpan.Hom.fst := Subsingleton.elim _ _
      have h' : (zeroOverlap f hf) z = x := by rw [he, Limits.span_map_fst] at hzi; exact hzi
      exact h'
    | some k =>
      cases k with
      | left =>
        cases (show Limits.WidePushoutShape.Hom
          (some Limits.WalkingPair.left) (some Limits.WalkingPair.right) from fj)
      | right =>
        cases (show Limits.WidePushoutShape.Hom
          (some Limits.WalkingPair.right) (some Limits.WalkingPair.left) from fi)
  · rintro ⟨z, rfl⟩
    refine ⟨infinityOverlap f hf z, ?_⟩
    exact congrArg (fun g => g z) (parameterCurve_overlap_compatibility f hf).symm
end PiExponent.CurveNormalizationModel
end
end OAI
end

-- === MOD 673: OAI.NumberTheory.PiExponent.Cohomology.ProjectiveLineLaurent ===
section
namespace OAI
noncomputable section
namespace PiExponent.ProjectiveLine
open CategoryTheory AlgebraicGeometry
universe u
variable (F : Type u) [CommRing F]
public def zeroPolynomialMap : Polynomial F →+* LaurentPolynomial F :=
  Polynomial.toLaurent
public def infinityPolynomialMap : Polynomial F →+* LaurentPolynomial F :=
  Polynomial.eval₂RingHom LaurentPolynomial.C (LaurentPolynomial.T (-1))
@[simp] theorem zeroPolynomialMap_C (r : F) :
    zeroPolynomialMap F (Polynomial.C r) = LaurentPolynomial.C r := by
  simp [zeroPolynomialMap]
@[simp] theorem zeroPolynomialMap_X :
    zeroPolynomialMap F Polynomial.X = LaurentPolynomial.T 1 := by
  simp [zeroPolynomialMap]
@[simp] theorem infinityPolynomialMap_C (r : F) :
    infinityPolynomialMap F (Polynomial.C r) = LaurentPolynomial.C r := by
  simp [infinityPolynomialMap]
@[simp] theorem infinityPolynomialMap_X :
    infinityPolynomialMap F Polynomial.X = LaurentPolynomial.T (-1) := by
  simp [infinityPolynomialMap]
theorem infinityPolynomialMap_eq_invert_comp :
    infinityPolynomialMap F =
      (LaurentPolynomial.invert (R := F)).toRingHom.comp (zeroPolynomialMap F) := by
  apply Polynomial.ringHom_ext
  · intro r
    simp
  · simp
public def laurentInversion :
    Spec (CommRingCat.of (LaurentPolynomial F)) ⟶
      Spec (CommRingCat.of (LaurentPolynomial F)) :=
  Spec.map (CommRingCat.ofHom (LaurentPolynomial.invert (R := F)).toRingHom)
public instance laurentInversion_isIso : IsIso (laurentInversion F) := by
  have : IsIso (CommRingCat.ofHom (LaurentPolynomial.invert (R := F)).toRingHom) :=
    (LaurentPolynomial.invert (R := F)).toRingEquiv.toCommRingCatIso.isIso_hom
  unfold laurentInversion
  infer_instance
public def zeroChartOverlap :
    Spec (CommRingCat.of (LaurentPolynomial F)) ⟶ Spec (CommRingCat.of (Polynomial F)) :=
  Spec.map (CommRingCat.ofHom (zeroPolynomialMap F))
public def infinityChartOverlap :
    Spec (CommRingCat.of (LaurentPolynomial F)) ⟶ Spec (CommRingCat.of (Polynomial F)) :=
  Spec.map (CommRingCat.ofHom (infinityPolynomialMap F))
theorem infinityChartOverlap_eq :
    infinityChartOverlap F = laurentInversion F ≫ zeroChartOverlap F := by
  unfold infinityChartOverlap laurentInversion zeroChartOverlap
  rw [infinityPolynomialMap_eq_invert_comp, CommRingCat.ofHom_comp, Spec.map_comp]
public instance zeroChartOverlap_isOpenImmersion : IsOpenImmersion (zeroChartOverlap F) :=
  IsOpenImmersion.of_isLocalization (S := LaurentPolynomial F) (Polynomial.X : Polynomial F)
public instance infinityChartOverlap_isOpenImmersion : IsOpenImmersion (infinityChartOverlap F) := by
  rw [infinityChartOverlap_eq]
  infer_instance
theorem zeroChartOverlap_opensRange :
    (zeroChartOverlap F).opensRange = PrimeSpectrum.basicOpen (Polynomial.X : Polynomial F) := by
  exact TopologicalSpace.Opens.ext
    (PrimeSpectrum.localization_away_comap_range (LaurentPolynomial F) Polynomial.X)
public def _milestoneProp_8 : Prop := ∀ (F : Type u) [CommRing F], (infinityChartOverlap F).opensRange = PrimeSpectrum.basicOpen (Polynomial.X : Polynomial F)
end PiExponent.ProjectiveLine
end
end OAI
end

-- === MOD 674: OAI.NumberTheory.PiExponent.Geometry.ProjectiveLineProper ===
section
namespace OAI
noncomputable section
namespace PiExponent.ProjectiveLine
open CategoryTheory AlgebraicGeometry
noncomputable local instance {σ R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
universe u
public abbrev projectiveLine (F : Type u) [CommRing F] : Scheme.{u} :=
  Proj (MvPolynomial.homogeneousSubmodule Bool F)
public def constantsInDegreeZero (F : Type u) [CommRing F] :
    F →+* (MvPolynomial.homogeneousSubmodule Bool F 0) where
  toFun r := ⟨MvPolynomial.C r, MvPolynomial.isHomogeneous_C _ r⟩
  map_one' := Subtype.ext MvPolynomial.C_1
  map_mul' a b := Subtype.ext (MvPolynomial.C_mul (a := a) (a' := b))
  map_zero' := Subtype.ext MvPolynomial.C_0
  map_add' a b := Subtype.ext (MvPolynomial.C_add (a := a) (a' := b))
theorem constantsInDegreeZero_bijective (F : Type u) [CommRing F] :
    Function.Bijective (constantsInDegreeZero F) := by
  constructor
  · intro a b h
    exact MvPolynomial.C_injective _ _ (congrArg Subtype.val h)
  · intro p
    have h : p.val.totalDegree = 0 :=
      (MvPolynomial.totalDegree_zero_iff_isHomogeneous _).mpr p.property
    refine ⟨p.val.coeff 0, ?_⟩
    apply Subtype.ext
    exact (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h).symm
public def degreeZeroEquiv (F : Type u) [CommRing F] :
    F ≃+* (MvPolynomial.homogeneousSubmodule Bool F 0) :=
  RingEquiv.ofBijective (constantsInDegreeZero F) (constantsInDegreeZero_bijective F)
public instance constantsInDegreeZero_isIso (F : Type u) [CommRing F] :
    IsIso (CommRingCat.ofHom (constantsInDegreeZero F)) :=
  (degreeZeroEquiv F).toCommRingCatIso.isIso_hom
public def structureMap (F : Type u) [CommRing F] :
    projectiveLine F ⟶ Spec (CommRingCat.of F) :=
  Proj.toSpecZero (MvPolynomial.homogeneousSubmodule Bool F) ≫
    Spec.map (CommRingCat.ofHom (constantsInDegreeZero F))
public instance structureMap_isProper (F : Type u) [CommRing F] :
    IsProper (structureMap F) := by
  let A := MvPolynomial Bool F
  let 𝒜 := MvPolynomial.homogeneousSubmodule Bool F
  let : Algebra F (𝒜 0) := SetLike.GradeZero.instAlgebra 𝒜
  let : IsScalarTower F (𝒜 0) A := ⟨fun a b c => by
    change (a • (b : A)) * c = a • ((b : A) * c)
    exact smul_mul_assoc a (b : A) c⟩
  let : Algebra.FiniteType (𝒜 0) A :=
    Algebra.FiniteType.of_restrictScalars_finiteType F (𝒜 0) A
  have hp : IsProper (Proj.toSpecZero 𝒜) := inferInstance
  have : IsIso (Spec.map (CommRingCat.ofHom (constantsInDegreeZero F))) := inferInstance
  unfold structureMap
  exact IsProper.stableUnderComposition.comp_mem _ _ hp inferInstance
end PiExponent.ProjectiveLine
end
end OAI
end

-- === MOD 675: OAI.NumberTheory.PiExponent.Geometry.ProjectiveLineCharts ===
section
namespace OAI
noncomputable section
namespace PiExponent.ProjectiveLine
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
open PiExponentSeshadri.Projective
noncomputable local instance {σ R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
universe u
variable (F : Type u) [CommRing F]
public instance boolChartVariablesUnique (i : Bool) : Unique (ChartVariables i) where
  default := ⟨!i, by cases i <;> decide⟩
  uniq j := by
    apply Subtype.ext
    rcases j with ⟨j, hj⟩
    cases i <;> cases j <;> simp_all
public def lineEvaluation (i : Bool) : MvPolynomial Bool F →+* Polynomial F :=
  MvPolynomial.eval₂Hom Polynomial.C (fun j => if j = i then 1 else Polynomial.X)
@[simp] theorem lineEvaluation_X (i j : Bool) :
    lineEvaluation F i (MvPolynomial.X j) = if j = i then 1 else Polynomial.X := by
  simp [lineEvaluation]
@[simp] theorem lineEvaluation_C (i : Bool) (r : F) :
    lineEvaluation F i (MvPolynomial.C r) = Polynomial.C r := by
  simp [lineEvaluation]
public def chartRingEquiv (i : Bool) : PolyChart (R := F) i ≃+* Polynomial F :=
  (polynomialChartEquiv i).trans
    (MvPolynomial.uniqueAlgEquiv F (ChartVariables i)).toRingEquiv
lemma unique_dehomogenize (i : Bool) :
    (MvPolynomial.uniqueAlgEquiv F (ChartVariables i)).toRingHom.comp
      (dehomogenize (R := F) i) = lineEvaluation F i := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [dehomogenize, MvPolynomial.uniqueAlgEquiv_apply]
  · intro j
    by_cases h : j = i
    · subst j
      simp
    · simp [dehomogenize, h, MvPolynomial.uniqueAlgEquiv_apply]
lemma chartRingEquiv_eq_evalAway (i : Bool) :
    (chartRingEquiv F i).toRingHom =
      evalAway (𝒜 := PolyGrade F Bool) (lineEvaluation F i) (MvPolynomial.X i)
        (by simp) := by
  apply RingHom.ext
  intro x
  obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective _ (poly_X_mem (R := F) i) x
  change (MvPolynomial.uniqueAlgEquiv F (ChartVariables i))
    (chartToPoly i (Away.mk _ (poly_X_mem (R := F) i) n p hp)) = _
  rw [chartToPoly_mk]
  have h := RingHom.congr_fun (unique_dehomogenize F i) p
  change (MvPolynomial.uniqueAlgEquiv F (ChartVariables i)) (dehomogenize i p) = _ at h
  rw [h]
  symm
  simpa using evalAway_mk_clear (lineEvaluation F i) (poly_X_mem (R := F) i)
    (by simp) n p hp
public def chartMap (i : Bool) : Spec (CommRingCat.of (Polynomial F)) ⟶ projectiveLine F :=
  Spec.map (CommRingCat.ofHom (chartRingEquiv F i).toRingHom) ≫
    Proj.awayι (PolyGrade F Bool) (MvPolynomial.X i) (poly_X_mem i) (by decide)
public instance chartRingEquiv_isIso (i : Bool) :
    IsIso (CommRingCat.ofHom (chartRingEquiv F i).toRingHom) :=
  (chartRingEquiv F i).toCommRingCatIso.isIso_hom
public instance chartMap_isOpenImmersion (i : Bool) : IsOpenImmersion (chartMap F i) := by
  unfold chartMap
  infer_instance
lemma chartMap_eq_fromUnitCoordinate (i : Bool) :
    chartMap F i = fromUnitCoordinate (𝒜 := PolyGrade F Bool)
      (lineEvaluation F i) (by decide) (poly_X_mem i) (by simp) := by
  unfold chartMap fromUnitCoordinate
  rw [chartRingEquiv_eq_evalAway]
@[simp] lemma chartMap_opensRange (i : Bool) :
    (chartMap F i).opensRange = Proj.basicOpen (PolyGrade F Bool) (MvPolynomial.X i) := by
  unfold chartMap
  rw [Scheme.Hom.opensRange_comp_of_isIso, Proj.opensRange_awayι]
lemma chartMap_cover : (⨆ i : Bool, (chartMap F i).opensRange) = ⊤ := by
  simp only [chartMap_opensRange]
  exact standardChart_cover
lemma chartMap_preimage (i j : Bool) :
    chartMap F i ⁻¹ᵁ Proj.basicOpen (PolyGrade F Bool) (MvPolynomial.X j) =
      PrimeSpectrum.basicOpen (if j = i then (1 : Polynomial F) else Polynomial.X) := by
  rw [chartMap_eq_fromUnitCoordinate, fromUnitCoordinate_preimage _ (poly_X_mem i)
    (by simp) (by simp) (by decide) (poly_X_mem j), lineEvaluation_X]
lemma chartMap_preimage_other (i : Bool) :
    chartMap F i ⁻¹ᵁ (chartMap F (!i)).opensRange =
      PrimeSpectrum.basicOpen (Polynomial.X : Polynomial F) := by
  rw [chartMap_opensRange, chartMap_preimage]
  cases i <;> simp <;> rfl
lemma chartMap_structureMap (i : Bool) :
    chartMap F i ≫ structureMap F = Spec.map (CommRingCat.ofHom Polynomial.C) := by
  unfold chartMap structureMap
  rw [Category.assoc, Proj.awayι_toSpecZero_assoc]
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  change (chartRingEquiv F i) (chartConstants i r) = Polynomial.C r
  change (MvPolynomial.uniqueAlgEquiv F (ChartVariables i))
    (chartToPoly i (chartConstants i r)) = _
  simp [MvPolynomial.uniqueAlgEquiv_apply]
end PiExponent.ProjectiveLine
end
end OAI
end

-- === MOD 676: OAI.NumberTheory.PiExponent.Geometry.ProjectiveLineReciprocal ===
section
namespace OAI
noncomputable section
namespace PiExponent.ProjectiveLine
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
open PiExponentSeshadri.Projective
noncomputable local instance {σ R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
universe u
variable (F : Type u) [CommRing F]
private def inverseCoordinateUnit : (LaurentPolynomial F)ˣ where
  val := LaurentPolynomial.T (-1)
  inv := LaurentPolynomial.T 1
  val_inv := by rw [← LaurentPolynomial.T_add]; norm_num
  inv_val := by rw [← LaurentPolynomial.T_add]; norm_num
private lemma zeroEvaluation_eq :
    (zeroPolynomialMap F).comp (lineEvaluation F false) =
      MvPolynomial.eval₂Hom LaurentPolynomial.C
        (fun j : Bool => if j = false then 1 else LaurentPolynomial.T 1) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [zeroPolynomialMap]
  · intro j
    cases j <;> simp [zeroPolynomialMap]
private lemma infinityEvaluation_eq :
    (infinityPolynomialMap F).comp (lineEvaluation F true) =
      MvPolynomial.eval₂Hom LaurentPolynomial.C
        (fun j : Bool => LaurentPolynomial.T (-1) *
          (if j = false then 1 else LaurentPolynomial.T 1)) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, lineEvaluation_C, infinityPolynomialMap_C, MvPolynomial.eval₂Hom_C]
  · intro j
    simp only [RingHom.comp_apply, lineEvaluation_X, MvPolynomial.eval₂Hom_X']
    cases j with
    | false =>
      change infinityPolynomialMap F Polynomial.X = LaurentPolynomial.T (-1) * 1
      rw [infinityPolynomialMap_X, mul_one]
    | true =>
      change infinityPolynomialMap F 1 = LaurentPolynomial.T (-1) * LaurentPolynomial.T 1
      rw [map_one, ← LaurentPolynomial.T_add]
      norm_num
theorem reciprocalChart_compatibility :
    zeroChartOverlap F ≫ chartMap F false =
      infinityChartOverlap F ≫ chartMap F true := by
  unfold zeroChartOverlap infinityChartOverlap
  rw [chartMap_eq_fromUnitCoordinate, chartMap_eq_fromUnitCoordinate,
    fromUnitCoordinate_natural, fromUnitCoordinate_natural]
  let f := (zeroPolynomialMap F).comp (lineEvaluation F false)
  let g := (infinityPolynomialMap F).comp (lineEvaluation F true)
  have hf : IsUnit (f (MvPolynomial.X false)) := by simp [f, zeroPolynomialMap]
  have hg : IsUnit (g (MvPolynomial.X false)) := by
    simpa [g, infinityPolynomialMap] using LaurentPolynomial.isUnit_T (R := F) (-1)
  have hg' : IsUnit (g (MvPolynomial.X true)) := by simp [g, infinityPolynomialMap]
  have H : ∀ n p, p ∈ PolyGrade F Bool n →
      g p = (inverseCoordinateUnit F : LaurentPolynomial F) ^ n * f p := by
    intro n p hp
    change ((infinityPolynomialMap F).comp (lineEvaluation F true)) p = _
    rw [infinityEvaluation_eq]
    change MvPolynomial.eval₂ _ _ p = _
    rw [homogeneous_eval₂_scale hp]
    congr 1
    exact (RingHom.congr_fun (zeroEvaluation_eq F) p).symm
  exact (fromUnitCoordinate_scale (𝒜 := PolyGrade F Bool) f (by decide)
    (poly_X_mem false) hf g hg (inverseCoordinateUnit F) H).trans
      (fromUnitCoordinate_eq (𝒜 := PolyGrade F Bool) g (by decide) (by decide)
        (poly_X_mem false) (poly_X_mem true) hg hg')
theorem reciprocalChart_isPullback :
    CategoryTheory.IsPullback (infinityChartOverlap F) (zeroChartOverlap F)
      (chartMap F true) (chartMap F false) := by
  apply IsOpenImmersion.isPullback
  · exact reciprocalChart_compatibility F
  · rw [← show (!false) = true from rfl, chartMap_preimage_other,
      zeroChartOverlap_opensRange]
public def affineChartCover : (projectiveLine F).OpenCover where
  I₀ := Bool
  X _ := Spec (CommRingCat.of (Polynomial F))
  f := chartMap F
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨?_, fun i => inferInstance⟩
    intro x
    have hx : x ∈ (⨆ i : Bool, (chartMap F i).opensRange) := by
      rw [chartMap_cover]
      trivial
    rcases TopologicalSpace.Opens.mem_iSup.mp hx with ⟨i, hi⟩
    exact ⟨i, hi⟩
end PiExponent.ProjectiveLine
end
end OAI
end

-- === MOD 677: OAI.NumberTheory.PiExponent.Geometry.CurveNormalizationProper ===
section
namespace OAI
noncomputable section
namespace PiExponent.CurveNormalizationModel
open scoped Polynomial
open AlgebraicGeometry CategoryTheory
open PiExponent.CurveZeroPole
universe u
variable {F E : Type u} [Field F] [Field E] [Algebra F E]
variable (f : E) (hf : Transcendental F f)
public def parameterOverlapProjection : Spec (.of (parameterLaurentChart f hf)) ⟶
    Spec (.of (LaurentPolynomial F)) :=
  letI := parameterLaurentAlgebra f hf
  Spec.map (CommRingCat.ofHom (algebraMap (LaurentPolynomial F) (parameterLaurentChart f hf)))
theorem zeroOverlap_projection :
    zeroOverlap f hf ≫ parameterChartProjection f hf =
      parameterOverlapProjection f hf ≫ ProjectiveLine.zeroChartOverlap F := by
  let := parameterPolynomialAlgebra f hf
  let := parameterLaurentAlgebra f hf
  let := parameterLaurent_scalarTower f hf
  unfold zeroOverlap parameterChartProjection parameterOverlapProjection
    ProjectiveLine.zeroChartOverlap
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro p
  apply Subtype.ext
  exact IsScalarTower.algebraMap_apply F[X] (LaurentPolynomial F) E p
theorem infinityOverlap_projection :
    infinityOverlap f hf ≫ parameterChartProjection f⁻¹ (transcendental_inverse f hf) =
      parameterOverlapProjection f hf ≫ ProjectiveLine.infinityChartOverlap F := by
  let := parameterPolynomialAlgebra f⁻¹ (transcendental_inverse f hf)
  let := parameterLaurentAlgebra f hf
  unfold infinityOverlap parameterChartProjection parameterOverlapProjection
    ProjectiveLine.infinityChartOverlap
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro c
    apply Subtype.ext
    change algebraMap F[X] E (Polynomial.C c) =
      parameterLaurentMap f hf (ProjectiveLine.infinityPolynomialMap F (Polynomial.C c))
    rw [parameterPolynomialAlgebra_map]
    simp [parameterLaurentMap, LaurentPolynomial.eval₂_C]
  · apply Subtype.ext
    change algebraMap F[X] E Polynomial.X =
      parameterLaurentMap f hf (ProjectiveLine.infinityPolynomialMap F Polynomial.X)
    rw [parameterPolynomialAlgebra_map]
    simp
public def parameterCurveProjection : parameterCurve f hf ⟶ ProjectiveLine.projectiveLine F :=
  Limits.pushout.desc
    (parameterChartProjection f hf ≫ ProjectiveLine.chartMap F false)
    (parameterChartProjection f⁻¹ (transcendental_inverse f hf) ≫
      ProjectiveLine.chartMap F true) (by
      rw [← Category.assoc, zeroOverlap_projection, ← Category.assoc, infinityOverlap_projection, Category.assoc, Category.assoc]
      rw [ProjectiveLine.reciprocalChart_compatibility])
theorem zeroChart_projection :
    zeroChartInclusion f hf ≫ parameterCurveProjection f hf =
      parameterChartProjection f hf ≫ ProjectiveLine.chartMap F false :=
  Limits.pushout.inl_desc _ _ _
theorem infinityChart_projection :
    infinityChartInclusion f hf ≫ parameterCurveProjection f hf =
      parameterChartProjection f⁻¹ (transcendental_inverse f hf) ≫
        ProjectiveLine.chartMap F true :=
  Limits.pushout.inr_desc _ _ _
theorem parameterCurveProjection_preimage_zero :
    parameterCurveProjection f hf ⁻¹ᵁ (ProjectiveLine.chartMap F false).opensRange =
      (zeroChartInclusion f hf).opensRange := by
  ext x
  rcases parameterCurve_twoChartCover f hf x with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · change parameterCurveProjection f hf (zeroChartInclusion f hf q) ∈
      (ProjectiveLine.chartMap F false).opensRange ↔
        zeroChartInclusion f hf q ∈ Set.range (zeroChartInclusion f hf)
    rw [← Scheme.Hom.comp_apply, zeroChart_projection, Scheme.Hom.comp_apply]
    exact iff_of_true ⟨_, rfl⟩ ⟨q, rfl⟩
  · change parameterCurveProjection f hf (infinityChartInclusion f hf q) ∈
      (ProjectiveLine.chartMap F false).opensRange ↔
        infinityChartInclusion f hf q ∈ Set.range (zeroChartInclusion f hf)
    rw [← Scheme.Hom.comp_apply, infinityChart_projection, Scheme.Hom.comp_apply,
      infinityChart_mem_zero_iff]
    change parameterChartProjection f⁻¹ (transcendental_inverse f hf) q ∈
      (ProjectiveLine.chartMap F true ⁻¹ᵁ (ProjectiveLine.chartMap F (!true)).opensRange) ↔ _
    rw [ProjectiveLine.chartMap_preimage_other]
    let := parameterPolynomialAlgebra f⁻¹ (transcendental_inverse f hf)
    change q ∈ PrimeSpectrum.basicOpen
      (algebraMap F[X] (parameterChart f⁻¹ (transcendental_inverse f hf)) Polynomial.X) ↔ _
    rw [infinityOverlap_range]
    rfl
theorem parameterCurveProjection_preimage_infinity :
    parameterCurveProjection f hf ⁻¹ᵁ (ProjectiveLine.chartMap F true).opensRange =
      (infinityChartInclusion f hf).opensRange := by
  ext x
  rcases parameterCurve_twoChartCover f hf x with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · change parameterCurveProjection f hf (zeroChartInclusion f hf q) ∈
      (ProjectiveLine.chartMap F true).opensRange ↔
        zeroChartInclusion f hf q ∈ Set.range (infinityChartInclusion f hf)
    rw [← Scheme.Hom.comp_apply, zeroChart_projection, Scheme.Hom.comp_apply,
      zeroChart_mem_infinity_iff]
    change parameterChartProjection f hf q ∈
      (ProjectiveLine.chartMap F false ⁻¹ᵁ (ProjectiveLine.chartMap F (!false)).opensRange) ↔ _
    rw [ProjectiveLine.chartMap_preimage_other]
    let := parameterPolynomialAlgebra f hf
    change q ∈ PrimeSpectrum.basicOpen
      (algebraMap F[X] (parameterChart f hf) Polynomial.X) ↔ _
    rw [zeroOverlap_range]
    rfl
  · change parameterCurveProjection f hf (infinityChartInclusion f hf q) ∈
      (ProjectiveLine.chartMap F true).opensRange ↔
        infinityChartInclusion f hf q ∈ Set.range (infinityChartInclusion f hf)
    rw [← Scheme.Hom.comp_apply, infinityChart_projection, Scheme.Hom.comp_apply]
    exact iff_of_true ⟨_, rfl⟩ ⟨q, rfl⟩
theorem zeroChartProjection_isPullback :
    IsPullback (zeroChartInclusion f hf) (parameterChartProjection f hf)
      (parameterCurveProjection f hf) (ProjectiveLine.chartMap F false) :=
  (IsOpenImmersion.isPullback _ _ _ _ (zeroChart_projection f hf)
    (parameterCurveProjection_preimage_zero f hf)).flip
theorem infinityChartProjection_isPullback :
    IsPullback (infinityChartInclusion f hf)
      (parameterChartProjection f⁻¹ (transcendental_inverse f hf))
      (parameterCurveProjection f hf) (ProjectiveLine.chartMap F true) :=
  (IsOpenImmersion.isPullback _ _ _ _ (infinityChart_projection f hf)
    (parameterCurveProjection_preimage_infinity f hf)).flip
public instance parameterCurveProjection_isFinite [CharZero F]
    [FiniteDimensional (IntermediateField.adjoin F {f}) E] :
    IsFinite (parameterCurveProjection f hf) := by
  let : FiniteDimensional (IntermediateField.adjoin F {f⁻¹}) E :=
    (adjoin_inverse_eq (F := F) f).symm ▸ inferInstance
  let hAffine := AlgebraicGeometry.IsFinite.instHasAffinePropertyAndIsAffineFiniteCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTopHomAppTop.{u}
  let : IsZariskiLocalAtTarget (@AlgebraicGeometry.IsFinite.{u}) :=
    @HasAffineProperty.instIsZariskiLocalAtTarget _ _ hAffine
  apply IsZariskiLocalAtTarget.of_openCover (P := @AlgebraicGeometry.IsFinite.{u})
    (ProjectiveLine.affineChartCover F)
  intro i
  cases i
  · change IsFinite (Limits.pullback.snd (parameterCurveProjection f hf)
      (ProjectiveLine.chartMap F false))
    rw [← (zeroChartProjection_isPullback f hf).isoPullback_inv_snd]
    infer_instance
  · change IsFinite (Limits.pullback.snd (parameterCurveProjection f hf)
      (ProjectiveLine.chartMap F true))
    rw [← (infinityChartProjection_isPullback f hf).isoPullback_inv_snd]
    infer_instance
public def parameterCurveStructureMap : parameterCurve f hf ⟶ Spec (.of F) :=
  parameterCurveProjection f hf ≫ ProjectiveLine.structureMap F
public instance parameterCurveStructureMap_isProper [CharZero F]
    [FiniteDimensional (IntermediateField.adjoin F {f}) E] :
    IsProper (parameterCurveStructureMap f hf) := by
  unfold parameterCurveStructureMap
  infer_instance
end PiExponent.CurveNormalizationModel
end
end OAI
end

-- === MOD 678: OAI.NumberTheory.PiExponent.Cohomology.CurveNormalizationCohomology ===
section
namespace OAI
noncomputable section
namespace PiExponent.CurveNormalizationModel
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open PiExponent.CurveZeroPole
open PiExponentSeshadri.Geometry
variable {F E : Type} [Field F] [Field E] [Algebra F E]
variable (f : E) (hf : Transcendental F f)
variable [CharZero F] [FiniteDimensional (IntermediateField.adjoin F {f}) E]
noncomputable local instance : HasExt.{1} (parameterCurve f hf).Modules := HasExt.standard _
private def parameterCurveUnit : (parameterCurve f hf).Modules :=
  SheafOfModules.unit (parameterCurve f hf).ringCatSheaf
public instance parameterCurve_isSeparated : (parameterCurve f hf).IsSeparated := by
  rw [Scheme.isSeparated_iff]
  rw [← terminal.comp_from (parameterCurveStructureMap f hf)]
  infer_instance
public def parameterCurveAffineOpens (i : Fin 2) : (parameterCurve f hf).Opens :=
  if i = 0 then (zeroChartInclusion f hf).opensRange
  else (infinityChartInclusion f hf).opensRange
omit [CharZero F] [FiniteDimensional (IntermediateField.adjoin F {f}) E] in
theorem parameterCurveAffineOpens_affine (i : Fin 2) :
    IsAffineOpen (parameterCurveAffineOpens f hf i) := by
  unfold parameterCurveAffineOpens
  split <;> exact isAffineOpen_opensRange _
omit [CharZero F] [FiniteDimensional (IntermediateField.adjoin F {f}) E] in
theorem parameterCurveAffineOpens_cover :
    (⨆ i, parameterCurveAffineOpens f hf i) = ⊤ := by
  apply top_le_iff.mp
  intro x _
  rcases parameterCurve_twoChartCover f hf x with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · apply TopologicalSpace.Opens.mem_iSup.mpr
    exact ⟨0, by simp [parameterCurveAffineOpens, Scheme.Hom.mem_opensRange]⟩
  · apply TopologicalSpace.Opens.mem_iSup.mpr
    exact ⟨1, by simp [parameterCurveAffineOpens, Scheme.Hom.mem_opensRange]⟩
theorem parameterCurve_ext_zero
    (M : (parameterCurve f hf).Modules) [M.IsQuasicoherent]
    (q : ℕ) (hq : 2 ≤ q)
    (x : Ext.{1} (C := (parameterCurve f hf).Modules)
      (parameterCurveUnit f hf) M q) : x = 0 := by
  exact PiExponent.SerreVanishing.ext_eq_zero_of_affine_cover 2 (by omega)
    (parameterCurveAffineOpens f hf) (parameterCurveAffineOpens_affine f hf)
    (parameterCurveAffineOpens_cover f hf) M q hq x
theorem parameterCurve_lineBundle_ext_zero
    (L : LineBundle (parameterCurve f hf)) (q : ℕ) (hq : 2 ≤ q)
    (x : Ext.{1} (C := (parameterCurve f hf).Modules)
      (parameterCurveUnit f hf) L.sheaf q) :
    x = 0 := by
  let : L.sheaf.IsFinitePresentation :=
    PiExponent.GeometrySupport.LineBundleCoherent.lineBundle_isFinitePresentation L
  let : L.sheaf.IsQuasicoherent :=
    (SheafOfModules.IsFinitePresentation.exists_quasicoherentData L.sheaf).choose.isQuasicoherent
  exact parameterCurve_ext_zero f hf L.sheaf q hq x
end PiExponent.CurveNormalizationModel
end
end OAI
end

-- === MOD 679: OAI.NumberTheory.PiExponent.Geometry.CurveNormalizationNonaffine ===
section
namespace OAI
noncomputable section
namespace PiExponent.CurveNormalizationModel
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponent.CurveZeroPole
universe u
variable {F E : Type u} [Field F] [Field E] [Algebra F E]
variable (f : E) (hf : Transcendental F f)
variable [CharZero F] [FiniteDimensional (IntermediateField.adjoin F {f}) E]
theorem parameterCurve_not_isAffine : ¬ IsAffine (parameterCurve f hf) := by
  intro haff
  let X := parameterCurve f hf
  let p := parameterCurveStructureMap f hf
  have : IsAffine X := haff
  have : IsFinite p := IsFinite.iff_isProper_and_isAffineHom.mpr
    ⟨inferInstance, inferInstance⟩
  let : Algebra F Γ(X,⊤) :=
    (p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom).toAlgebra
  have : Module.Finite F Γ(X,⊤) :=
    p.finite_appTop.comp (RingHom.Finite.of_surjective
      (Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom
      (Scheme.ΓSpecIso (CommRingCat.of F)).symm.commRingCatIsoToRingEquiv.surjective)
  have : IsArtinianRing Γ(X,⊤) := IsArtinianRing.of_finite F Γ(X,⊤)
  have : IsLocallyArtinian (Spec Γ(X,⊤)) :=
    Scheme.isLocallyArtinianScheme_Spec.mpr inferInstance
  have : T1Space (Spec Γ(X,⊤)) := inferInstance
  have : T1Space X := X.isoSpec.hom.isEmbedding.t1Space
  exact (parameterCurve_isClosed_iff_ne_generic f hf
    (genericPoint (parameterCurve f hf))).mp isClosed_singleton rfl
end PiExponent.CurveNormalizationModel
end
end OAI
end

-- === MOD 680: OAI.NumberTheory.PiExponent.Cohomology.PencilCohomologySections ===
section
namespace OAI
noncomputable section
namespace PiExponentSeshadri.Geometry
section
open AlgebraicGeometry CategoryTheory TopologicalSpace
variable {X Y : Scheme.{0}}
public instance LineBundle.quasicoherent (L : LineBundle X) : L.sheaf.IsQuasicoherent := by
  let : L.sheaf.IsFinitePresentation :=
    PiExponent.GeometrySupport.LineBundleCoherent.lineBundle_isFinitePresentation L
  exact ⟨⟨(SheafOfModules.IsFinitePresentation.exists_quasicoherentData L.sheaf).choose⟩⟩
theorem LineBundle.affine_sections_finite [IsAffine X] (L : LineBundle X) :
    Module.Finite Γ(X,⊤) Γ(L.sheaf,⊤) := by
  let := PiExponent.GeometrySupport.LineBundleCoherent.lineBundle_isFinitePresentation L
  exact PiExponent.CoherentAffineFinite.affine_sections_finite L.sheaf
public def LineBundle.restrict (L : LineBundle Y) (f : X ⟶ Y) [IsOpenImmersion f] : LineBundle X where
  sheaf := L.sheaf.restrict f
  locallyRankOne x := by
    obtain ⟨U,hxU,⟨e⟩⟩ := L.locallyRankOne (f x)
    let V := f ⁻¹ᵁ U
    refine ⟨V,hxU,⟨?_⟩⟩
    let e' := (Scheme.Modules.restrictFunctorComp (f ∣_ U) U.ι).app L.sheaf ≪≫
      (Scheme.Modules.restrictFunctor (f ∣_ U)).mapIso e ≪≫
      Scheme.Modules.restrictUnitIso (f ∣_ U)
    have e'' : L.sheaf.restrict (V.ι ≫ f) ≅ structureSheaf V.toScheme := by
      simpa only [V, morphismRestrict_ι, structureSheaf] using e'
    exact ((Scheme.Modules.restrictFunctorComp V.ι f).app L.sheaf).symm ≪≫ e''
end
section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open ModuleFlasque
variable {X : Scheme.{0}}
public def OpenSections (M : X.Modules) (U : X.Opens) := Γ(M,U)
public instance (M : X.Modules) (U : X.Opens) : AddCommGroup (OpenSections M U) :=
  inferInstanceAs (AddCommGroup Γ(M,U))
public instance (M : X.Modules) (U : X.Opens) : Module Γ(X,⊤) (OpenSections M U) :=
  Module.compHom Γ(M,U) (restrictScalar X U)
private abbrev schemeFreeOpen_m680 (U : X.Opens) : X.Modules :=
  freeOpen X.ringCatSheaf U
noncomputable local instance freeOpenHomAddCommGroup_pcs (U : X.Opens) (M : X.Modules) :
    AddCommGroup (freeOpen X.ringCatSheaf U ⟶ M) :=
  inferInstanceAs (AddCommGroup (schemeFreeOpen_m680 U ⟶ M))
local instance (M : X.Modules) (U : X.Opens) :
    Module Γ(X,⊤) (freeOpen X.ringCatSheaf U ⟶ M) := sheafHomModule X _ _
public def freeOpenLinearEquiv (M : X.Modules) (U : X.Opens) :
    (freeOpen X.ringCatSheaf U ⟶ M) ≃ₗ[Γ(X,⊤)] OpenSections M U where
  toEquiv := freeOpenEquiv X.ringCatSheaf M U
  map_add' := by intro f g; rfl
  map_smul' := by intro r f; rfl
public def openRestriction (M : X.Modules) {U V : X.Opens} (h : U ≤ V) :
    OpenSections M V →ₗ[Γ(X,⊤)] OpenSections M U where
  toFun := M.val.map (homOfLE h).op
  map_add' := map_add _
  map_smul' := by
    intro r m
    let : Module Γ(X,V) (OpenSections M V) := (M.val.obj (op V)).isModule
    let : Module Γ(X,U) (OpenSections M U) := (M.val.obj (op U)).isModule
    change M.presheaf.map (homOfLE h).op (restrictScalar X V r • (m : Γ(M,V))) =
      restrictScalar X U r • M.presheaf.map (homOfLE h).op m
    erw [M.map_smul, restrictScalar_naturality]
lemma freeOpenLinearEquiv_naturality (M : X.Modules) {U V : X.Opens} (h : U ≤ V)
    (f : freeOpen X.ringCatSheaf V ⟶ M) :
    freeOpenLinearEquiv M U (freeOpenMap X.ringCatSheaf (homOfLE h) ≫ f) =
      openRestriction M h (freeOpenLinearEquiv M V f) :=
  freeOpenEquiv_naturality X.ringCatSheaf M _ f
end
section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
variable {X Y : Scheme.{0}}
theorem quasicoherent_pushforward_iso (e : X ≅ Y) (M : X.Modules) [M.IsQuasicoherent] :
    ((Scheme.Modules.pushforward e.hom).obj M).IsQuasicoherent := by
  let N := (Scheme.Modules.pushforward e.hom).obj M
  let q : (Scheme.Modules.pushforward e.inv).obj N ≅ M :=
    (Scheme.Modules.pushforwardComp e.hom e.inv).app M ≪≫
      (Scheme.Modules.pushforwardCongr e.hom_inv_id).app M ≪≫
      (Scheme.Modules.pushforwardId X).app M
  let j : N ≅ M.restrict e.inv :=
    ((Scheme.Modules.restrictFunctorAdjCounitIso e.inv).app N).symm ≪≫
      (Scheme.Modules.restrictFunctor e.inv).mapIso q
  exact (SheafOfModules.isQuasicoherent Y.ringCatSheaf).prop_of_iso j.symm inferInstance
public abbrev affineToSpecModule [IsAffine X] (M : X.Modules) :=
  (Scheme.Modules.pushforward X.toSpecΓ).obj M
public instance affineToSpecModule_quasicoherent [IsAffine X] (M : X.Modules)
    [M.IsQuasicoherent] : (affineToSpecModule M).IsQuasicoherent :=
  quasicoherent_pushforward_iso X.isoSpec M
theorem affine_sections_localize [IsAffine X] (M : X.Modules) [M.IsQuasicoherent]
    (r : Γ(X,⊤)) :
    IsLocalizedModule.Away r
      (((modulesSpecToSheaf.obj (affineToSpecModule M)).obj.map
        (PrimeSpectrum.basicOpen r).leTop.op).hom) :=
  ((isIso_fromTildeΓ_iff_isLocalizing (affineToSpecModule M)).mp inferInstance) r
public def affineSpecSections [IsAffine X] (M : X.Modules)
    (U : (Spec Γ(X,⊤)).Opens) :
    ((modulesSpecToSheaf.obj (affineToSpecModule M)).obj.obj (op U)) ≃ₗ[Γ(X,⊤)]
      OpenSections M (X.toSpecΓ ⁻¹ᵁ U) where
  toFun := fun x => x
  invFun := fun x => x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r m := by
    let : Module Γ(X,X.toSpecΓ ⁻¹ᵁ U) Γ(M,X.toSpecΓ ⁻¹ᵁ U) :=
      (M.val.obj (op (X.toSpecΓ ⁻¹ᵁ U))).isModule
    change @SMul.smul Γ(X,X.toSpecΓ ⁻¹ᵁ U) Γ(M,X.toSpecΓ ⁻¹ᵁ U) _
      ((X.toSpecΓ.app U).hom
        ((Spec Γ(X,⊤)).presheaf.map U.leTop.op ((Scheme.ΓSpecIso Γ(X,⊤)).inv r))) m =
      @SMul.smul Γ(X,X.toSpecΓ ⁻¹ᵁ U) Γ(M,X.toSpecΓ ⁻¹ᵁ U) _
        (restrictScalar X (X.toSpecΓ ⁻¹ᵁ U) r) m
    congr 1
    have h := congrArg (fun f : Γ(Spec Γ(X,⊤),⊤) ⟶ Γ(X,X.toSpecΓ ⁻¹ᵁ U) =>
      f ((Scheme.ΓSpecIso Γ(X,⊤)).inv r)) (X.toSpecΓ.naturality U.leTop.op)
    simp only [CommRingCat.comp_apply, Scheme.toSpecΓ_appTop] at h
    change _ = restrictScalar X (X.toSpecΓ ⁻¹ᵁ U)
      ((Scheme.ΓSpecIso Γ(X,⊤)).hom ((Scheme.ΓSpecIso Γ(X,⊤)).inv r)) at h
    rw [(Scheme.ΓSpecIso Γ(X,⊤)).inv_hom_id_apply r] at h
    exact h
public def openSectionsCongr (M : X.Modules) {U V : X.Opens} (h : U = V) :
    OpenSections M U ≃ₗ[Γ(X,⊤)] OpenSections M V := by
  subst V
  exact LinearEquiv.refl _ _
lemma openSectionsCongr_restriction (M : X.Modules) {U V : X.Opens} (h : U = V)
    (m : OpenSections M ⊤) :
    openSectionsCongr M h (openRestriction M (show U ≤ ⊤ from le_top) m) = openRestriction M (show V ≤ ⊤ from le_top) m := by
  subst V
  rfl
theorem affine_openRestriction_localize [IsAffine X] (M : X.Modules) [M.IsQuasicoherent]
    (r : Γ(X,⊤)) :
    IsLocalizedModule.Away r (openRestriction M (X.basicOpen_le r)) := by
  let F := modulesSpecToSheaf.obj (affineToSpecModule M)
  let f := (F.obj.map (PrimeSpectrum.basicOpen r).leTop.op).hom
  let e0 : (F.obj.obj (op ⊤)) ≃ₗ[Γ(X,⊤)] OpenSections M ⊤ := affineSpecSections M ⊤
  let e1 := (affineSpecSections M (PrimeSpectrum.basicOpen r)).trans
    (openSectionsCongr M (Scheme.toSpecΓ_preimage_basicOpen X r))
  have hf : IsLocalizedModule.Away r f := affine_sections_localize M r
  have hq : IsLocalizedModule.Away r (e1.toLinearMap ∘ₗ f ∘ₗ e0.symm.toLinearMap) := by
    let := hf
    let := IsLocalizedModule.of_linearEquiv (.powers r) f e1
    exact IsLocalizedModule.of_linearEquiv_right (.powers r) (e1.toLinearMap ∘ₗ f) e0.symm
  have he : e1.toLinearMap ∘ₗ f ∘ₗ e0.symm.toLinearMap =
      openRestriction M (X.basicOpen_le r) := by
    ext m
    exact openSectionsCongr_restriction M (Scheme.toSpecΓ_preimage_basicOpen X r) m
  rwa [he] at hq
theorem affine_basicOpen_denominators [IsAffine X] (M : X.Modules) [M.IsQuasicoherent]
    (r : Γ(X,⊤)) (x : OpenSections M (X.basicOpen r)) :
    ∃ n : ℕ, ∃ y : OpenSections M ⊤,
      openRestriction M (X.basicOpen_le r) y = r^n • x := by
  let f := openRestriction M (X.basicOpen_le r)
  let : IsLocalizedModule.Away r f := affine_openRestriction_localize M r
  obtain ⟨n,y,hy⟩ := (inferInstance : IsLocalizedModule.Away r f).surj _ _ x
  exact ⟨n,y,hy.symm⟩
public def openTopSections (M : X.Modules) :
    letI : Module Γ(X,⊤) Γ(M,⊤) := (M.val.obj (op ⊤)).isModule
    OpenSections M ⊤ ≃ₗ[Γ(X,⊤)] Γ(M,⊤) := by
  letI : Module Γ(X,⊤) Γ(M,⊤) := (M.val.obj (op ⊤)).isModule
  refine { toFun := fun x => x
           invFun := fun x => x
           left_inv := fun _ => rfl
           right_inv := fun _ => rfl
           map_add' := fun _ _ => rfl
           map_smul' := ?_ }
  intro r m
  change @SMul.smul Γ(X,⊤) Γ(M,⊤) _ (restrictScalar X ⊤ r) m =
    @SMul.smul Γ(X,⊤) Γ(M,⊤) _ r m
  congr 1
  change (X.presheaf.map (𝟙 (op ⊤))) r = r
  rw [X.presheaf.map_id]
  rfl
theorem LineBundle.affine_openSections_finite [IsAffine X] (L : LineBundle X) :
    Module.Finite Γ(X,⊤) (OpenSections L.sheaf ⊤) := by
  let : Module Γ(X,⊤) Γ(L.sheaf,⊤) := (L.sheaf.val.obj (op ⊤)).isModule
  let := L.affine_sections_finite
  exact Module.Finite.of_surjective (openTopSections L.sheaf).symm.toLinearMap
    (openTopSections L.sheaf).symm.surjective
theorem affine_sections_denominators [IsAffine X] (M : X.Modules) [M.IsQuasicoherent]
    (r : Γ(X,⊤))
    (x : (modulesSpecToSheaf.obj (affineToSpecModule M)).obj.obj
      (op (PrimeSpectrum.basicOpen r))) :
    ∃ n : ℕ, ∃ y : (modulesSpecToSheaf.obj (affineToSpecModule M)).obj.obj (op ⊤),
      ((modulesSpecToSheaf.obj (affineToSpecModule M)).obj.map
        (PrimeSpectrum.basicOpen r).leTop.op) y = r^n • x := by
  let f := ((modulesSpecToSheaf.obj (affineToSpecModule M)).obj.map
    (PrimeSpectrum.basicOpen r).leTop.op).hom
  let : IsLocalizedModule.Away r f := affine_sections_localize M r
  obtain ⟨n,y,hy⟩ := (inferInstance : IsLocalizedModule.Away r f).surj _ _ x
  exact ⟨n,y,hy.symm⟩
lemma restrictScalar_appIso (f : Y ⟶ X) [IsOpenImmersion f] (U : Y.Opens)
    (r : Γ(X,⊤)) :
    (f.appIso U).inv (restrictScalar Y U (f.appTop r)) =
      restrictScalar X (f ''ᵁ U) r := by
  have h := congrArg (fun g : Γ(X,⊤) ⟶ Γ(X,f ''ᵁ U) => g r)
    (Scheme.Hom.appLE_appIso_inv f (U := ⊤) (V := U) (by simp))
  change (f.appIso U).inv ((f.appLE ⊤ U (by simp)) r) = _ at h
  have he : f.appLE ⊤ U (by simp) = f.appTop ≫ Y.presheaf.map U.leTop.op := by
    erw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_map]
  rw [he] at h
  exact h
public def restrictedOpenSections (M : X.Modules) (f : Y ⟶ X) [IsOpenImmersion f]
    (U : Y.Opens) :
    letI := Module.compHom (OpenSections (M.restrict f) U) f.appTop.hom
    OpenSections (M.restrict f) U ≃ₗ[Γ(X,⊤)] OpenSections M (f ''ᵁ U) := by
  letI := Module.compHom (OpenSections (M.restrict f) U) f.appTop.hom
  letI : Module Γ(X,f ''ᵁ U) Γ(M,f ''ᵁ U) := (M.val.obj (op (f ''ᵁ U))).isModule
  refine { toFun := fun x => x
           invFun := fun x => x
           left_inv := fun _ => rfl
           right_inv := fun _ => rfl
           map_add' := fun _ _ => rfl
           map_smul' := ?_ }
  intro r m
  change @SMul.smul Γ(X,f ''ᵁ U) Γ(M,f ''ᵁ U) _
      ((f.appIso U).inv (restrictScalar Y U (f.appTop r))) m =
    @SMul.smul Γ(X,f ''ᵁ U) Γ(M,f ''ᵁ U) _ (restrictScalar X (f ''ᵁ U) r) m
  rw [restrictScalar_appIso]
lemma restrictedOpenSections_naturality (M : X.Modules) (f : Y ⟶ X) [IsOpenImmersion f]
    {U V : Y.Opens} (h : U ≤ V) (m : OpenSections (M.restrict f) V) :
    restrictedOpenSections M f U (openRestriction (M.restrict f) h m) =
      openRestriction M (f.image_mono h) (restrictedOpenSections M f V m) := rfl
end
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
variable {X Y Z : Scheme.{0}}
public def moduleIsoSections {M N : X.Modules} (e : M ≅ N) (U : X.Opens) :
    OpenSections M U ≃ₗ[Γ(X,⊤)] OpenSections N U where
  toFun := e.hom.val.app (op U)
  invFun := e.inv.val.app (op U)
  left_inv m := by
    have h := congrArg (fun f : M ⟶ M => f.val.app (op U) m) e.hom_inv_id
    exact h
  right_inv m := by
    have h := congrArg (fun f : N ⟶ N => f.val.app (op U) m) e.inv_hom_id
    exact h
  map_add' := map_add _
  map_smul' r m := (e.hom.val.app (op U)).hom.map_smul (restrictScalar X U r) m
public def openImmersionTop (M : X.Modules) (f : Y ⟶ X) [IsOpenImmersion f] :
    letI := Module.compHom (OpenSections (M.restrict f) ⊤) f.appTop.hom
    OpenSections M ⊤ →ₗ[Γ(X,⊤)] OpenSections (M.restrict f) ⊤ := by
  letI := Module.compHom (OpenSections (M.restrict f) ⊤) f.appTop.hom
  exact (restrictedOpenSections M f ⊤).symm.toLinearMap ∘ₗ
    openRestriction M (show f ''ᵁ ⊤ ≤ ⊤ from le_top)
theorem openImmersionTop_localize [IsAffine X] (M : X.Modules) [M.IsQuasicoherent]
    (f : Y ⟶ X) [IsOpenImmersion f] (t : Γ(X,⊤))
    (hf : f.opensRange = X.basicOpen t) :
    letI := Module.compHom (OpenSections (M.restrict f) ⊤) f.appTop.hom
    IsLocalizedModule.Away t (openImmersionTop M f) := by
  let := Module.compHom (OpenSections (M.restrict f) ⊤) f.appTop.hom
  have he : X.basicOpen t = f ''ᵁ (⊤ : Y.Opens) :=
    hf.symm.trans (Scheme.Hom.image_top_eq_opensRange f).symm
  let e := (openSectionsCongr M he).trans (restrictedOpenSections M f ⊤).symm
  let g := openRestriction M (X.basicOpen_le t)
  let : IsLocalizedModule.Away t g := affine_openRestriction_localize M t
  have h := IsLocalizedModule.of_linearEquiv (.powers t) g e
  have hp : e.toLinearMap ∘ₗ g = openImmersionTop M f := by
    ext m
    change (restrictedOpenSections M f ⊤).symm
      (openSectionsCongr M he (openRestriction M (X.basicOpen_le t) m)) = _
    rw [openSectionsCongr_restriction]
    rfl
  rwa [hp] at h
theorem openImmersionTop_denominators [IsAffine X] (M : X.Modules) [M.IsQuasicoherent]
    (f : Y ⟶ X) [IsOpenImmersion f] (t : Γ(X,⊤))
    (hf : f.opensRange = X.basicOpen t) (x : OpenSections (M.restrict f) ⊤) :
    ∃ n : ℕ, ∃ y : OpenSections M ⊤,
      openImmersionTop M f y = (f.appTop (t^n)) • x := by
  let := Module.compHom (OpenSections (M.restrict f) ⊤) f.appTop.hom
  let : IsLocalizedModule.Away t (openImmersionTop M f) :=
    openImmersionTop_localize M f t hf
  obtain ⟨n,y,hy⟩ := (inferInstance : IsLocalizedModule.Away t (openImmersionTop M f)).surj _ _ x
  exact ⟨n,y,hy.symm⟩
end PiExponentSeshadri.Geometry
end
end OAI
end

-- === MOD 681: OAI.NumberTheory.PiExponent.Cohomology.PencilCohomologyCharts ===
section
namespace OAI
noncomputable section
namespace PiExponentSeshadri.Geometry.BaseSections
section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
variable {K : Type} [CommRing K] {X Y : Scheme.{0}}
public def Sections (_k : K →+* Γ(X,⊤)) (M : X.Modules) (U : X.Opens) := OpenSections M U
public instance (k : K →+* Γ(X,⊤)) (M : X.Modules) (U : X.Opens) :
    AddCommGroup (Sections k M U) := inferInstanceAs (AddCommGroup (OpenSections M U))
public instance globalModule (k : K →+* Γ(X,⊤)) (M : X.Modules) (U : X.Opens) :
    Module Γ(X,⊤) (Sections k M U) := inferInstanceAs (Module Γ(X,⊤) (OpenSections M U))
public instance baseModule (k : K →+* Γ(X,⊤)) (M : X.Modules) (U : X.Opens) :
    Module K (Sections k M U) := Module.compHom (OpenSections M U) k
public def res (k : K →+* Γ(X,⊤)) (M : X.Modules) {U V : X.Opens} (h : U ≤ V) :
    Sections k M V →ₗ[K] Sections k M U where
  toFun := openRestriction M h
  map_add' := map_add _
  map_smul' r m := (openRestriction M h).map_smul (k r) m
public def congr (k : K →+* Γ(X,⊤)) (M : X.Modules) {U V : X.Opens} (h : U = V) :
    Sections k M U ≃ₗ[K] Sections k M V := by
  subst V
  exact LinearEquiv.refl K _
lemma congr_res (k : K →+* Γ(X,⊤)) (M : X.Modules) {U V : X.Opens} (h : U = V)
    (m : Sections k M ⊤) : congr k M h (res k M (show U ≤ ⊤ from le_top) m) = res k M (show V ≤ ⊤ from le_top) m := by
  subst V
  rfl
lemma congr_naturality (k : K →+* Γ(X,⊤)) (M : X.Modules)
    {U V U' V' : X.Opens} (eU : U = U') (eV : V = V')
    (h : U ≤ V) (h' : U' ≤ V') (m : Sections k M V) :
    congr k M eU (res k M h m) = res k M h' (congr k M eV m) := by
  subst U' V'
  rfl
public def restrictEquiv (k : K →+* Γ(X,⊤)) (M : X.Modules)
    (f : Y ⟶ X) [IsOpenImmersion f] (U : Y.Opens) :
    Sections (f.appTop.hom.comp k) (M.restrict f) U ≃ₗ[K]
      Sections k M (f ''ᵁ U) where
  toFun := fun x => x
  invFun := fun x => x
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_add' := fun _ _ => rfl
  map_smul' r m := (restrictedOpenSections M f U).map_smul (k r) m
lemma restrictEquiv_res (k : K →+* Γ(X,⊤)) (M : X.Modules)
    (f : Y ⟶ X) [IsOpenImmersion f] {U V : Y.Opens} (h : U ≤ V)
    (m : Sections (f.appTop.hom.comp k) (M.restrict f) V) :
    restrictEquiv k M f U (res _ _ h m) =
      res k M (f.image_mono h) (restrictEquiv k M f V m) := rfl
lemma chart_image_top (U : X.Opens) : U.ι ''ᵁ (⊤ : U.toScheme.Opens) = U := by
  rw [Scheme.Hom.image_top_eq_opensRange, Scheme.Opens.opensRange_ι]
lemma chart_image_preimage (U V : X.Opens) : U.ι ''ᵁ U.ι ⁻¹ᵁ V = U ⊓ V := by
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
public def chartTop (k : K →+* Γ(X,⊤)) (M : X.Modules) (U : X.Opens) :
    Sections (U.ι.appTop.hom.comp k) (M.restrict U.ι) ⊤ ≃ₗ[K] Sections k M U :=
  (restrictEquiv k M U.ι ⊤).trans (congr k M (chart_image_top U))
public def chartOverlap (k : K →+* Γ(X,⊤)) (M : X.Modules) (U V : X.Opens) :
    Sections (U.ι.appTop.hom.comp k) (M.restrict U.ι) (U.ι ⁻¹ᵁ V) ≃ₗ[K]
      Sections k M (U ⊓ V) :=
  (restrictEquiv k M U.ι (U.ι ⁻¹ᵁ V)).trans
    (congr k M (chart_image_preimage U V))
lemma chartRestriction (k : K →+* Γ(X,⊤)) (M : X.Modules) (U V : X.Opens)
    (m : Sections (U.ι.appTop.hom.comp k) (M.restrict U.ι) ⊤) :
    chartOverlap k M U V (res _ _ le_top m) =
      res k M (show U ⊓ V ≤ U from inf_le_left) (chartTop k M U m) := by
  change congr k M (chart_image_preimage U V)
    (restrictEquiv k M U.ι (U.ι ⁻¹ᵁ V) (res _ _ le_top m)) = _
  rw [restrictEquiv_res]
  exact congr_naturality k M (chart_image_preimage U V) (chart_image_top U)
    _ _ _
end
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Polynomial
variable {K : Type} [CommRing K] {X : Scheme.{0}}
public noncomputable abbrev polynomialModule (k : K →+* Γ(X,⊤)) (t : Γ(X,⊤)) (M : X.Modules) (U : X.Opens) :
    Module K[X] (Sections k M U) :=
  Module.compHom (Sections k M U) (Polynomial.eval₂RingHom k t)
theorem polynomialTower (k : K →+* Γ(X,⊤)) (t : Γ(X,⊤)) (M : X.Modules) (U : X.Opens) :
    letI := polynomialModule k t M U
    IsScalarTower K K[X] (Sections k M U) := by
  let := polynomialModule k t M U
  apply IsScalarTower.of_algebraMap_smul
  intro r m
  change (Polynomial.eval₂RingHom k t) (Polynomial.C r) • (m : OpenSections M U) =
    k r • (m : OpenSections M U)
  simp
public def polynomialRes (k : K →+* Γ(X,⊤)) (t : Γ(X,⊤)) (M : X.Modules)
    {U V : X.Opens} (h : U ≤ V) :
    letI := polynomialModule k t M U
    letI := polynomialModule k t M V
    Sections k M V →ₗ[K[X]] Sections k M U := by
  letI := polynomialModule k t M U
  letI := polynomialModule k t M V
  exact { toFun := openRestriction M h
          map_add' := map_add _
          map_smul' := fun r m => (openRestriction M h).map_smul _ m }
theorem polynomial_localization [IsAffine X] (k : K →+* Γ(X,⊤))
    (t : Γ(X,⊤)) (M : X.Modules) [M.IsQuasicoherent] :
    letI := polynomialModule k t M ⊤
    letI := polynomialModule k t M (X.basicOpen t)
    IsLocalizedModule.Away (Polynomial.X : K[X])
      (polynomialRes k t M (X.basicOpen_le t)) := by
  let e := Polynomial.eval₂RingHom k t
  let : Algebra K[X] Γ(X,⊤) := e.toAlgebra
  let := polynomialModule k t M ⊤
  let := polynomialModule k t M (X.basicOpen t)
  let : IsScalarTower K[X] Γ(X,⊤) (Sections k M ⊤) :=
    .of_algebraMap_smul (fun _ _ => rfl)
  let : IsScalarTower K[X] Γ(X,⊤) (Sections k M (X.basicOpen t)) :=
    .of_algebraMap_smul (fun _ _ => rfl)
  let f : Sections k M ⊤ →ₗ[Γ(X,⊤)] Sections k M (X.basicOpen t) :=
    openRestriction M (X.basicOpen_le t)
  have he : algebraMap K[X] Γ(X,⊤) Polynomial.X = t := by
    change (Polynomial.eval₂RingHom k t) Polynomial.X = t
    simp
  let : IsLocalizedModule (.powers (algebraMap K[X] Γ(X,⊤) Polynomial.X)) f := by
    rw [he]
    exact affine_openRestriction_localize M t
  exact IsLocalizedModule.restrictScalars_powers (Polynomial.X : K[X]) f
theorem polynomial_finite [IsAffine X] (k : K →+* Γ(X,⊤))
    (t : Γ(X,⊤)) (L : LineBundle X)
    (h : (Polynomial.eval₂RingHom k t).Finite) :
    letI := polynomialModule k t L.sheaf ⊤
    Module.Finite K[X] (Sections k L.sheaf ⊤) := by
  let : Algebra K[X] Γ(X,⊤) := (Polynomial.eval₂RingHom k t).toAlgebra
  let : Module.Finite K[X] Γ(X,⊤) := h
  let := polynomialModule k t L.sheaf ⊤
  let : Module.Finite Γ(X,⊤) (Sections k L.sheaf ⊤) := L.affine_openSections_finite
  let : IsScalarTower K[X] Γ(X,⊤) (Sections k L.sheaf ⊤) :=
    .of_algebraMap_smul (fun _ _ => rfl)
  exact Module.Finite.trans Γ(X,⊤) (Sections k L.sheaf ⊤)
end PiExponentSeshadri.Geometry.BaseSections
namespace PiExponentSeshadri.Geometry
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
variable {X Y : Scheme.{0}}
public def chartModuleEquiv (M : X.Modules) (f : Y ⟶ X) [IsOpenImmersion f]
    {N : Y.Modules} (e : M.restrict f ≅ N) :
    letI := Module.compHom (OpenSections (M.restrict f) ⊤) f.appTop.hom
    letI := Module.compHom (OpenSections N ⊤) f.appTop.hom
    OpenSections (M.restrict f) ⊤ ≃ₗ[Γ(X,⊤)] OpenSections N ⊤ := by
  letI := Module.compHom (OpenSections (M.restrict f) ⊤) f.appTop.hom
  letI := Module.compHom (OpenSections N ⊤) f.appTop.hom
  let E := moduleIsoSections e ⊤
  exact { E.toEquiv with
    map_add' := E.map_add
    map_smul' := fun r m => E.map_smul (f.appTop r) m }
public def chartModuleMap (M : X.Modules) (f : Y ⟶ X) [IsOpenImmersion f]
    {N : Y.Modules} (e : M.restrict f ≅ N) :
    letI := Module.compHom (OpenSections N ⊤) f.appTop.hom
    OpenSections M ⊤ →ₗ[Γ(X,⊤)] OpenSections N ⊤ := by
  letI := Module.compHom (OpenSections N ⊤) f.appTop.hom
  letI := Module.compHom (OpenSections (M.restrict f) ⊤) f.appTop.hom
  exact (chartModuleEquiv M f e).toLinearMap ∘ₗ openImmersionTop M f
theorem chartModuleMap_localize [IsAffine X] (M : X.Modules) [M.IsQuasicoherent]
    (f : Y ⟶ X) [IsOpenImmersion f] {N : Y.Modules} (e : M.restrict f ≅ N)
    (t : Γ(X,⊤)) (ht : f.opensRange = X.basicOpen t) :
    letI := Module.compHom (OpenSections N ⊤) f.appTop.hom
    IsLocalizedModule.Away t (chartModuleMap M f e) := by
  let := Module.compHom (OpenSections (M.restrict f) ⊤) f.appTop.hom
  let := Module.compHom (OpenSections N ⊤) f.appTop.hom
  let : IsLocalizedModule.Away t (openImmersionTop M f) :=
    openImmersionTop_localize M f t ht
  exact IsLocalizedModule.of_linearEquiv (.powers t) (openImmersionTop M f)
    (chartModuleEquiv M f e)
namespace BaseSections
variable {K : Type} [CommRing K]
public def chartMap (kX : K →+* Γ(X,⊤)) (kY : K →+* Γ(Y,⊤))
    (f : Y ⟶ X) [IsOpenImmersion f] (hk : f.appTop.hom.comp kX = kY)
    (M : X.Modules) {N : Y.Modules} (e : M.restrict f ≅ N) :
    Sections kX M ⊤ →ₗ[K] Sections kY N ⊤ := by
  letI := Module.compHom (OpenSections N ⊤) f.appTop.hom
  refine { toFun := chartModuleMap M f e
           map_add' := (chartModuleMap M f e).map_add
           map_smul' := ?_ }
  intro r m
  have h := (chartModuleMap M f e).map_smul (kX r) m
  change _ = (f.appTop (kX r)) • (chartModuleMap M f e m) at h
  exact h.trans (congrArg (fun c : Γ(Y,⊤) => c • chartModuleMap M f e m)
    (RingHom.congr_fun hk r))
lemma chartMap_smul (kX : K →+* Γ(X,⊤)) (kY : K →+* Γ(Y,⊤))
    (f : Y ⟶ X) [IsOpenImmersion f] (hk : f.appTop.hom.comp kX = kY)
    (M : X.Modules) {N : Y.Modules} (e : M.restrict f ≅ N)
    (r : Γ(X,⊤)) (m : Sections kX M ⊤) :
    chartMap kX kY f hk M e (r • m) = f.appTop r • chartMap kX kY f hk M e m := by
  let := Module.compHom (OpenSections N ⊤) f.appTop.hom
  exact (chartModuleMap M f e).map_smul r m
end BaseSections
end PiExponentSeshadri.Geometry
namespace PiExponentSeshadri.Geometry.BaseSections
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Polynomial
variable {K : Type} [CommRing K] {X Y : Scheme.{0}}
lemma eval_transport (kX : K →+* Γ(X,⊤)) (kY : K →+* Γ(Y,⊤))
    (f : Y ⟶ X) (hk : f.appTop.hom.comp kX = kY) (t : Γ(X,⊤))
    (p : K[X]) : f.appTop ((Polynomial.eval₂RingHom kX t) p) =
      (Polynomial.eval₂RingHom kY (f.appTop t)) p := by
  have h : f.appTop.hom.comp (Polynomial.eval₂RingHom kX t) =
      Polynomial.eval₂RingHom kY (f.appTop t) := by
    apply Polynomial.ringHom_ext
    · intro r
      simpa using RingHom.congr_fun hk r
    · simp
  exact RingHom.congr_fun h p
public def chartPolynomialMap (kX : K →+* Γ(X,⊤)) (kY : K →+* Γ(Y,⊤))
    (f : Y ⟶ X) [IsOpenImmersion f] (hk : f.appTop.hom.comp kX = kY)
    (M : X.Modules) {N : Y.Modules} (e : M.restrict f ≅ N) (t : Γ(X,⊤)) :
    letI := polynomialModule kX t M ⊤
    letI := polynomialModule kY (f.appTop t) N ⊤
    Sections kX M ⊤ →ₗ[K[X]] Sections kY N ⊤ := by
  letI := polynomialModule kX t M ⊤
  letI := polynomialModule kY (f.appTop t) N ⊤
  refine { toFun := chartMap kX kY f hk M e
           map_add' := (chartMap kX kY f hk M e).map_add
           map_smul' := ?_ }
  intro p m
  change chartMap kX kY f hk M e ((Polynomial.eval₂RingHom kX t) p • m) =
    (Polynomial.eval₂RingHom kY (f.appTop t)) p • chartMap kX kY f hk M e m
  rw [chartMap_smul, eval_transport kX kY f hk]
theorem chartPolynomialMap_localize [IsAffine X]
    (kX : K →+* Γ(X,⊤)) (kY : K →+* Γ(Y,⊤))
    (f : Y ⟶ X) [IsOpenImmersion f] (hk : f.appTop.hom.comp kX = kY)
    (M : X.Modules) [M.IsQuasicoherent] {N : Y.Modules} (e : M.restrict f ≅ N)
    (t : Γ(X,⊤)) (ht : f.opensRange = X.basicOpen t) :
    letI := polynomialModule kX t M ⊤
    letI := polynomialModule kY (f.appTop t) N ⊤
    IsLocalizedModule.Away (Polynomial.X : K[X])
      (chartPolynomialMap kX kY f hk M e t) := by
  let : Algebra K[X] Γ(X,⊤) := (Polynomial.eval₂RingHom kX t).toAlgebra
  let := polynomialModule kX t M ⊤
  let := polynomialModule kY (f.appTop t) N ⊤
  let : Module Γ(X,⊤) (Sections kY N ⊤) :=
    Module.compHom (OpenSections N ⊤) f.appTop.hom
  let : IsScalarTower K[X] Γ(X,⊤) (Sections kX M ⊤) :=
    .of_algebraMap_smul (fun _ _ => rfl)
  let : IsScalarTower K[X] Γ(X,⊤) (Sections kY N ⊤) :=
    .of_algebraMap_smul (fun p m => by
      change f.appTop ((Polynomial.eval₂RingHom kX t) p) • (m : OpenSections N ⊤) =
        (Polynomial.eval₂RingHom kY (f.appTop t)) p • (m : OpenSections N ⊤)
      rw [eval_transport kX kY f hk])
  let F : Sections kX M ⊤ →ₗ[Γ(X,⊤)] Sections kY N ⊤ := chartModuleMap M f e
  have he : algebraMap K[X] Γ(X,⊤) Polynomial.X = t := by
    change (Polynomial.eval₂RingHom kX t) Polynomial.X = t
    simp
  let : IsLocalizedModule (.powers (algebraMap K[X] Γ(X,⊤) Polynomial.X)) F := by
    rw [he]
    exact chartModuleMap_localize M f e t ht
  have h := IsLocalizedModule.restrictScalars_powers (Polynomial.X : K[X]) F
  exact h
end PiExponentSeshadri.Geometry.BaseSections
end
end OAI
end

-- === MOD 682: OAI.NumberTheory.PiExponent.Cohomology.PencilCohomologyLaurent ===
section
namespace OAI
noncomputable section
namespace PiExponentSeshadri.LaurentTails
open LaurentPolynomial
open scoped LaurentPolynomial
variable {K M : Type*} [Field K] [AddCommGroup M]
  [Module K M] [Module K[T;T⁻¹] M] [IsScalarTower K K[T;T⁻¹] M]
omit [IsScalarTower K K[T;T⁻¹] M] in
lemma positive_tail (A : Submodule K M)
    (hA : ∀ x ∈ A, (T 1 : K[T;T⁻¹]) • x ∈ A) {x : M} (hx : x ∈ A) :
    ∀ n : ℕ, (T (n : ℤ) : K[T;T⁻¹]) • x ∈ A := by
  intro n
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    simpa only [Nat.cast_add, Nat.cast_one, add_comm (n : ℤ) 1, T_add, mul_smul]
      using hA _ ih
omit [IsScalarTower K K[T;T⁻¹] M] in
lemma negative_tail (B : Submodule K M)
    (hB : ∀ x ∈ B, (T (-1) : K[T;T⁻¹]) • x ∈ B) {x : M} (hx : x ∈ B) :
    ∀ n : ℕ, (T (-(n : ℤ)) : K[T;T⁻¹]) • x ∈ B := by
  intro n
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    have he : -((n + 1 : ℕ) : ℤ) = -1 + -(n : ℤ) := by omega
    simpa only [he, T_add, mul_smul] using hB _ ih
theorem quotient_finite [Module.Finite K[T;T⁻¹] M]
    (A B : Submodule K M)
    (hA : ∀ x ∈ A, (T 1 : K[T;T⁻¹]) • x ∈ A)
    (hB : ∀ x ∈ B, (T (-1) : K[T;T⁻¹]) • x ∈ B)
    (locA : ∀ x : M, ∃ n : ℕ, (T (n : ℤ) : K[T;T⁻¹]) • x ∈ A)
    (locB : ∀ x : M, ∃ n : ℕ, (T (-(n : ℤ)) : K[T;T⁻¹]) • x ∈ B) :
    Module.Finite K (M ⧸ (A ⊔ B)) := by
  classical
  obtain ⟨n,s,hs⟩ := Module.Finite.exists_fin (R := K[T;T⁻¹]) (M := M)
  choose a ha using fun i : Fin n => locA (s i)
  choose b hb using fun i : Fin n => locB (s i)
  let q := (A ⊔ B).mkQ
  let J := (i : Fin n) × ↥(Finset.Icc (-(b i : ℤ)) (a i : ℤ))
  let g : J → M ⧸ (A ⊔ B) := fun v => q ((T v.2.val : K[T;T⁻¹]) • s v.1)
  let W := Submodule.span K (Set.range g)
  have monomial (i : Fin n) (z : ℤ) : q ((T z : K[T;T⁻¹]) • s i) ∈ W := by
    by_cases hzA : (a i : ℤ) ≤ z
    · have he : z = ((z - a i).toNat : ℤ) + a i := by omega
      have hm : (T z : K[T;T⁻¹]) • s i ∈ A := by
        rw [he, T_add, mul_smul]
        exact positive_tail A hA (ha i) _
      have hq : q ((T z : K[T;T⁻¹]) • s i) = 0 :=
        (Submodule.Quotient.mk_eq_zero (A ⊔ B)).mpr ((show A ≤ A ⊔ B from le_sup_left) hm)
      rw [hq]; exact W.zero_mem
    · by_cases hzB : z ≤ -(b i : ℤ)
      · have he : z = -((-(b i : ℤ) - z).toNat : ℤ) + -(b i : ℤ) := by omega
        have hm : (T z : K[T;T⁻¹]) • s i ∈ B := by
          rw [he, T_add, mul_smul]
          exact negative_tail B hB (hb i) _
        have hq : q ((T z : K[T;T⁻¹]) • s i) = 0 :=
          (Submodule.Quotient.mk_eq_zero (A ⊔ B)).mpr ((show B ≤ A ⊔ B from le_sup_right) hm)
        rw [hq]; exact W.zero_mem
      · exact Submodule.subset_span ⟨⟨i,⟨z,Finset.mem_Icc.mpr (by omega)⟩⟩,rfl⟩
  have scalar_monomial (i : Fin n) (p : K[T;T⁻¹]) : q (p • s i) ∈ W := by
    induction p using LaurentPolynomial.induction_on' with
    | add p p' hp hp' => simpa only [add_smul, map_add] using W.add_mem hp hp'
    | C_mul_T z c =>
      rw [mul_smul, C_eq_algebraMap, algebraMap_smul, map_smul]
      exact W.smul_mem c (monomial i z)
  have spans : W = ⊤ := by
    apply top_unique
    intro x hx
    clear hx
    obtain ⟨m,rfl⟩ := (A ⊔ B).mkQ_surjective x
    have hm : m ∈ Submodule.span K[T;T⁻¹] (Set.range s) := hs ▸ Submodule.mem_top
    have hp : ∀ p : K[T;T⁻¹], q (p • m) ∈ W := by
      induction hm using Submodule.span_induction with
      | mem m hm => obtain ⟨i,rfl⟩ := hm; exact scalar_monomial i
      | zero => intro p; simp
      | add x y hx hy ihx ihy =>
        intro p
        simpa only [smul_add, map_add] using W.add_mem (ihx p) (ihy p)
      | smul a x hx ih => intro p; simpa only [smul_smul] using ih (p * a)
    change q m ∈ W
    simpa only [one_smul] using hp 1
  exact Module.Finite.of_fg_top (spans ▸ Submodule.fg_span (Set.finite_range g))
end PiExponentSeshadri.LaurentTails
namespace PiExponentSeshadri.LaurentCech
open LaurentPolynomial
open scoped LaurentPolynomial Polynomial
variable {K N P Q : Type*} [Field K]
  [AddCommGroup N] [AddCommGroup P] [AddCommGroup Q]
  [Module K N] [Module K P] [Module K Q]
  [Module K[X] N] [Module K[X] P] [Module K[X] Q]
  [IsScalarTower K K[X] N] [IsScalarTower K K[X] P] [IsScalarTower K K[X] Q]
omit [IsScalarTower K K[X] P] in
theorem cokernel_finite [Module.Finite K[X] N]
    (f : N →ₗ[K[X]] Q) [IsLocalizedModule.Away (Polynomial.X : K[X]) f]
    (g : P →ₗ[K] Q)
    (inverse_coordinate : ∀ y : P,
      (Polynomial.X : K[X]) • g ((Polynomial.X : K[X]) • y) = g y)
    (opposite_denominators : ∀ x : Q, ∃ n : ℕ, ∃ y : P,
      ((Polynomial.X : K[X])^n) • g y = x) :
    Module.Finite K (Q ⧸ ((f.restrictScalars K).range ⊔ g.range)) := by
  let : Module K[T;T⁻¹] Q := IsLocalizedModule.module
    (.powers (Polynomial.X : K[X])) f
  let : IsScalarTower K[X] K[T;T⁻¹] Q :=
    IsLocalizedModule.isScalarTower_module (.powers (Polynomial.X : K[X])) f
  let : IsScalarTower K K[T;T⁻¹] Q := .of_algebraMap_smul (fun c x => by
    rw [← C_eq_algebraMap, ← Polynomial.toLaurent_C,
      ← algebraMap_eq_toLaurent, algebraMap_smul]
    exact algebraMap_smul K[X] c x)
  let : Module.Finite K[T;T⁻¹] Q :=
    Module.Finite.of_isLocalizedModule (.powers (Polynomial.X : K[X])) f
  have pos (n : ℕ) (x : Q) : (T (n : ℤ) : K[T;T⁻¹]) • x =
      ((Polynomial.X : K[X])^n) • x := by
    rw [← Polynomial.toLaurent_X_pow, ← algebraMap_eq_toLaurent, algebraMap_smul]
  have pos1 (x : Q) : (T 1 : K[T;T⁻¹]) • x = (Polynomial.X : K[X]) • x := by
    simpa only [Nat.cast_one, pow_one] using pos 1 x
  have cancel (n : ℕ) (x : Q) : (T (-(n : ℤ)) : K[T;T⁻¹]) •
      ((T (n : ℤ) : K[T;T⁻¹]) • x) = x := by
    rw [← mul_smul, ← T_add, neg_add_cancel, T_zero, one_smul]
  apply LaurentTails.quotient_finite (A := (f.restrictScalars K).range) (B := g.range)
  · rintro _ ⟨y,rfl⟩
    refine ⟨(Polynomial.X : K[X]) • y, ?_⟩
    change f ((Polynomial.X : K[X]) • y) = (T 1 : K[T;T⁻¹]) • f y
    rw [map_smul, pos1]
  · rintro _ ⟨y,rfl⟩
    refine ⟨(Polynomial.X : K[X]) • y, ?_⟩
    have h := congrArg (fun z : Q => (T (-1) : K[T;T⁻¹]) • z)
      (inverse_coordinate y)
    rw [← pos1] at h
    have hc (z : Q) : (T (-1) : K[T;T⁻¹]) • ((T 1 : K[T;T⁻¹]) • z) = z := by
      simpa only [Nat.cast_one] using cancel 1 z
    rw [hc] at h
    exact h
  · intro x
    obtain ⟨n,y,hy⟩ := (inferInstance : IsLocalizedModule.Away (Polynomial.X : K[X]) f).surj _ _ x
    refine ⟨n, y, ?_⟩
    change f y = (T (n : ℤ) : K[T;T⁻¹]) • x
    rw [pos]
    exact hy.symm
  · intro x
    obtain ⟨n,y,hy⟩ := opposite_denominators x
    refine ⟨n,y,?_⟩
    rw [← hy, ← pos n, cancel n]
end PiExponentSeshadri.LaurentCech
namespace PiExponentSeshadri.LaurentLattices
section
open LaurentPolynomial Polynomial Module
open scoped LaurentPolynomial
variable {K : Type*} [Field K]
public instance : IsPrincipalIdealRing K[T;T⁻¹] where
  principal I := by
    obtain ⟨a,ha⟩ := (IsPrincipalIdealRing.principal (I.under K[X])).principal
    refine ⟨⟨algebraMap K[X] K[T;T⁻¹] a, ?_⟩⟩
    rw [← IsLocalization.map_under (Submonoid.powers (Polynomial.X : K[X]))
      K[T;T⁻¹] I, ha, Ideal.map_span, Set.image_singleton]
public def boundedBelow {ι M : Type*} [AddCommGroup M] [Module K[T;T⁻¹] M]
    [Module K M] [IsScalarTower K K[T;T⁻¹] M]
    (b : Basis ι K[T;T⁻¹] M) (l : ℤ) : Submodule K M :=
  ⨅ i, (AddMonoidAlgebra.supported K K (Set.Ici l)).comap
    (((Finsupp.lapply i).comp b.repr.toLinearMap).restrictScalars K)
public def boundedAbove {ι M : Type*} [AddCommGroup M] [Module K[T;T⁻¹] M]
    [Module K M] [IsScalarTower K K[T;T⁻¹] M]
    (b : Basis ι K[T;T⁻¹] M) (u : ℤ) : Submodule K M :=
  ⨅ i, (AddMonoidAlgebra.supported K K (Set.Iic u)).comap
    (((Finsupp.lapply i).comp b.repr.toLinearMap).restrictScalars K)
variable {ι M : Type*} [AddCommGroup M] [Module K[T;T⁻¹] M]
  [Module K M] [IsScalarTower K K[T;T⁻¹] M]
lemma mem_boundedBelow (b : Basis ι K[T;T⁻¹] M) (l : ℤ) (x : M) :
    x ∈ boundedBelow b l ↔ ∀ i z, z < l → ((b.repr x) i).coeff z = 0 := by
  simp only [boundedBelow, Submodule.mem_iInf, Submodule.mem_comap,
    LinearMap.coe_restrictScalars, LinearMap.coe_comp, LinearEquiv.coe_coe,
    Function.comp_apply, Finsupp.lapply_apply, AddMonoidAlgebra.mem_supported',
    Set.mem_Ici, not_le]
lemma mem_boundedAbove (b : Basis ι K[T;T⁻¹] M) (u : ℤ) (x : M) :
    x ∈ boundedAbove b u ↔ ∀ i z, u < z → ((b.repr x) i).coeff z = 0 := by
  simp only [boundedAbove, Submodule.mem_iInf, Submodule.mem_comap,
    LinearMap.coe_restrictScalars, LinearMap.coe_comp, LinearEquiv.coe_coe,
    Function.comp_apply, Finsupp.lapply_apply, AddMonoidAlgebra.mem_supported',
    Set.mem_Iic, not_le]
lemma coeff_T_mul (p : K[T;T⁻¹]) (n z : ℤ) :
    (T n * p).coeff z = p.coeff (z-n) := by
  simp only [T, AddMonoidAlgebra.coeff_single_mul_apply, one_mul]
  congr 1
  omega
lemma below_shift (b : Basis ι K[T;T⁻¹] M) (l : ℤ) {x : M}
    (hx : x ∈ boundedBelow b l) (n : ℕ) :
    (T (n : ℤ) : K[T;T⁻¹]) • x ∈ boundedBelow b l := by
  rw [mem_boundedBelow] at hx ⊢
  intro i z hz
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, coeff_T_mul]
  exact hx i _ (by omega)
lemma above_shift (b : Basis ι K[T;T⁻¹] M) (u : ℤ) {x : M}
    (hx : x ∈ boundedAbove b u) (n : ℕ) :
    (T (-(n : ℤ)) : K[T;T⁻¹]) • x ∈ boundedAbove b u := by
  rw [mem_boundedAbove] at hx ⊢
  intro i z hz
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, coeff_T_mul]
  exact hx i _ (by omega)
theorem band_finite [Fintype ι] (b : Basis ι K[T;T⁻¹] M) (l u : ℤ) :
    Module.Finite K ↥(boundedBelow b l ⊓ boundedAbove b u) := by
  classical
  let W := boundedBelow b l ⊓ boundedAbove b u
  let J := ι × ↥(Finset.Icc l u)
  let φ : W →ₗ[K] (J → K) := LinearMap.pi (fun j =>
    (Finsupp.lapply j.2.val).comp ((AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap.comp
      ((((Finsupp.lapply j.1).comp b.repr.toLinearMap).restrictScalars K).comp W.subtype)))
  apply Module.Finite.of_injective φ
  intro x y hxy
  apply Subtype.ext
  apply b.repr.injective
  ext i z
  by_cases hzL : z < l
  · rw [(mem_boundedBelow b l x.val).mp x.property.1 i z hzL,
      (mem_boundedBelow b l y.val).mp y.property.1 i z hzL]
  · by_cases hzU : u < z
    · rw [(mem_boundedAbove b u x.val).mp x.property.2 i z hzU,
        (mem_boundedAbove b u y.val).mp y.property.2 i z hzU]
    · exact congrFun hxy (i,⟨z,Finset.mem_Icc.mpr (by omega)⟩)
lemma finite_generators_bounded [Fintype ι] {κ : Type*} [Fintype κ]
    (b : Basis ι K[T;T⁻¹] M) (s : κ → M) :
    ∃ l u : ℤ, ∀ j, s j ∈ boundedBelow b l ∧ s j ∈ boundedAbove b u := by
  classical
  let S : Set ℤ := ⋃ i, ⋃ j, (↑((b.repr (s j)) i).coeff.support : Set ℤ)
  have hS : S.Finite := Set.finite_iUnion fun i => Set.finite_iUnion fun j =>
    Finset.finite_toSet _
  obtain ⟨l,hl⟩ := hS.bddBelow
  obtain ⟨u,hu⟩ := hS.bddAbove
  refine ⟨l,u,fun j => ⟨?_,?_⟩⟩
  · rw [mem_boundedBelow]
    intro i z hz
    by_contra hn
    have hm : z ∈ S := Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr
      ⟨j,Finsupp.mem_support_iff.mpr hn⟩⟩
    exact (not_le.mpr hz) (hl hm)
  · rw [mem_boundedAbove]
    intro i z hz
    by_contra hn
    have hm : z ∈ S := Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr
      ⟨j,Finsupp.mem_support_iff.mpr hn⟩⟩
    exact (not_le.mpr hz) (hu hm)
theorem intersection_finite [Module.Finite K[T;T⁻¹] M]
    [Module.IsTorsionFree K[T;T⁻¹] M]
    (A B : Submodule K M) {κ τ : Type*} [Fintype κ] [Fintype τ]
    (s : κ → M) (t : τ → M)
    (hA : A ≤ Submodule.span K (Set.range (fun j : κ × ℕ =>
      (T (j.2 : ℤ) : K[T;T⁻¹]) • s j.1)))
    (hB : B ≤ Submodule.span K (Set.range (fun j : τ × ℕ =>
      (T (-(j.2 : ℤ)) : K[T;T⁻¹]) • t j.1))) :
    Module.Finite K ↥(A ⊓ B) := by
  let b := Module.Free.chooseBasis K[T;T⁻¹] M
  obtain ⟨l,_,hs⟩ := finite_generators_bounded b s
  obtain ⟨_,u,ht⟩ := finite_generators_bounded b t
  have hbelow : A ≤ boundedBelow b l := hA.trans (Submodule.span_le.mpr (by
    rintro _ ⟨⟨j,n⟩,rfl⟩
    exact below_shift b l (hs j).1 n))
  have habove : B ≤ boundedAbove b u := hB.trans (Submodule.span_le.mpr (by
    rintro _ ⟨⟨j,n⟩,rfl⟩
    exact above_shift b u (ht j).2 n))
  let := band_finite b l u
  exact Module.Finite.of_injective (Submodule.inclusion (inf_le_inf hbelow habove))
    (Submodule.inclusion_injective _)
end
section
open LaurentPolynomial Polynomial Module
open scoped LaurentPolynomial
variable {K : Type*} [Field K]
public instance laurent_finiteType : Algebra.FiniteType K K[T;T⁻¹] := by
  let : IsScalarTower K K[X] K[T;T⁻¹] := IsScalarTower.of_algebraMap_eq (fun c => by
    simp only [Polynomial.algebraMap_eq, algebraMap_eq_toLaurent, Polynomial.toLaurent_C,
      ← LaurentPolynomial.C_eq_algebraMap])
  let : Algebra.FinitePresentation K[X] K[T;T⁻¹] :=
    IsLocalization.Away.finitePresentation (Polynomial.X : K[X])
  let : Algebra.FiniteType K[X] K[T;T⁻¹] := inferInstance
  exact Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType K K[X]) inferInstance
lemma quotient_finite (a : K[T;T⁻¹]) (ha : a ≠ 0) :
    Module.Finite K (K[T;T⁻¹] ⧸ Ideal.span {a}) := by
  have hlen := isFiniteLength_quotient_span_singleton K[T;T⁻¹]
    (mem_nonZeroDivisors_of_ne_zero ha)
  let := (isFiniteLength_iff_isNoetherian_isArtinian.mp hlen).2
  let : IsArtinianRing (K[T;T⁻¹] ⧸ Ideal.span {a}) :=
    isArtinian_of_tower K[T;T⁻¹] inferInstance
  exact Module.finite_of_isArtinianRing K _
theorem torsion_finite {M : Type*} [AddCommGroup M] [Module K[T;T⁻¹] M]
    [Module K M] [IsScalarTower K K[T;T⁻¹] M] [Module.Finite K[T;T⁻¹] M]
    (hM : Module.IsTorsion K[T;T⁻¹] M) : Module.Finite K M := by
  obtain ⟨a,ha,hn⟩ := Submodule.annihilator_top_inter_nonZeroDivisors hM
  have hkill : Module.IsTorsionBy K[T;T⁻¹] M a := fun x =>
    Submodule.mem_annihilator.mp ha x trivial
  let hset : Module.IsTorsionBySet K[T;T⁻¹] M (Ideal.span {a}) :=
    (Module.isTorsionBySet_span_singleton_iff a).mpr hkill
  let := hset.module
  let : IsScalarTower K[T;T⁻¹] (K[T;T⁻¹] ⧸ Ideal.span {a}) M := hset.isScalarTower
  let : IsScalarTower K (K[T;T⁻¹] ⧸ Ideal.span {a}) M := hset.isScalarTower
  let : Module.Finite (K[T;T⁻¹] ⧸ Ideal.span {a}) M :=
    Module.Finite.of_restrictScalars_finite K[T;T⁻¹] _ M
  let := quotient_finite a (nonZeroDivisors.ne_zero hn)
  exact Module.Finite.trans (K[T;T⁻¹] ⧸ Ideal.span {a}) M
end
section
open LaurentPolynomial Polynomial Module
open scoped LaurentPolynomial
variable {K : Type*} [Field K]
variable {M : Type*} [AddCommGroup M] [Module K[T;T⁻¹] M]
  [Module K M] [IsScalarTower K K[T;T⁻¹] M]
theorem intersection_finite_general [Module.Finite K[T;T⁻¹] M]
    (A B : Submodule K M) {κ τ : Type*} [Fintype κ] [Fintype τ]
    (s : κ → M) (t : τ → M)
    (hA : A ≤ Submodule.span K (Set.range (fun j : κ × ℕ =>
      (T (j.2 : ℤ) : K[T;T⁻¹]) • s j.1)))
    (hB : B ≤ Submodule.span K (Set.range (fun j : τ × ℕ =>
      (T (-(j.2 : ℤ)) : K[T;T⁻¹]) • t j.1))) :
    Module.Finite K ↥(A ⊓ B) := by
  let D := Submodule.torsion K[T;T⁻¹] M
  let q := D.mkQ.restrictScalars K
  let : Module.Finite K D := torsion_finite Submodule.torsion_isTorsion
  have ha : A.map q ≤ Submodule.span K (Set.range (fun j : κ × ℕ =>
      (T (j.2 : ℤ) : K[T;T⁻¹]) • q (s j.1))) := by
    apply (Submodule.map_mono hA).trans
    rw [Submodule.map_span]
    apply Submodule.span_mono
    rintro _ ⟨_, ⟨j,rfl⟩,rfl⟩
    exact ⟨j, (D.mkQ.map_smul _ _).symm⟩
  have hb : B.map q ≤ Submodule.span K (Set.range (fun j : τ × ℕ =>
      (T (-(j.2 : ℤ)) : K[T;T⁻¹]) • q (t j.1))) := by
    apply (Submodule.map_mono hB).trans
    rw [Submodule.map_span]
    apply Submodule.span_mono
    rintro _ ⟨_, ⟨j,rfl⟩,rfl⟩
    exact ⟨j, (D.mkQ.map_smul _ _).symm⟩
  let := intersection_finite (A.map q) (B.map q) (fun i => q (s i))
    (fun i => q (t i)) ha hb
  let f : ↥(A ⊓ B) →ₗ[K] ↥(A.map q ⊓ B.map q) :=
    (q.comp (A ⊓ B).subtype).codRestrict _ (fun x =>
      ⟨Submodule.mem_map.mpr ⟨x.val,x.property.1,rfl⟩,
        Submodule.mem_map.mpr ⟨x.val,x.property.2,rfl⟩⟩)
  let g : f.ker →ₗ[K] D :=
    (((A ⊓ B).subtype.comp f.ker.subtype).codRestrict (D.restrictScalars K)
      (fun x => by
        have h : q x.val.val = 0 := congrArg Subtype.val x.property
        exact (Submodule.Quotient.mk_eq_zero D).mp h))
  let : Module.Finite K f.ker := Module.Finite.of_injective g (by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : D => (z : M)) h)
  let : Module.Finite K (↥(A ⊓ B) ⧸ f.ker) :=
    Module.Finite.equiv f.quotKerEquivRange.symm
  exact Module.Finite.of_submodule_quotient f.ker
end
open LaurentPolynomial Polynomial Module
open scoped LaurentPolynomial
variable {K N Q : Type*} [Field K] [AddCommGroup N] [AddCommGroup Q]
  [Module K N] [Module K Q] [Module K[X] N] [IsScalarTower K K[X] N]
  [Module K[T;T⁻¹] Q] [IsScalarTower K K[T;T⁻¹] Q]
omit [IsScalarTower K K[T;T⁻¹] Q] in
lemma range_le_lattice {ι : Type*} [Fintype ι] (s : ι → N)
    (hs : Submodule.span K[X] (Set.range s) = ⊤) (g : N →ₗ[K] Q) (d : ℤ)
    (hpow : ∀ (n : ℕ) (x : N), g ((Polynomial.X : K[X])^n • x) =
      (T (d*n) : K[T;T⁻¹]) • g x) :
    g.range ≤ Submodule.span K (Set.range (fun j : ι × ℕ =>
      (T (d*j.2) : K[T;T⁻¹]) • g (s j.1))) := by
  classical
  rintro _ ⟨x,rfl⟩
  obtain ⟨f,hf⟩ := (Submodule.mem_span_range_iff_exists_fun K[X]).mp
    (show x ∈ Submodule.span K[X] (Set.range s) from hs ▸ trivial)
  rw [← hf, map_sum]
  apply Submodule.sum_mem
  intro i hi
  rw [← Polynomial.sum_C_mul_X_pow_eq (f i), Polynomial.sum, Finset.sum_smul, map_sum]
  apply Submodule.sum_mem
  intro n hn
  rw [mul_smul, ← Polynomial.algebraMap_eq, algebraMap_smul, map_smul, hpow]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i,n),rfl⟩)
theorem range_intersection_finite [Module.Finite K[X] N]
    {P : Type*} [AddCommGroup P] [Module K P] [Module K[X] P]
    [IsScalarTower K K[X] P] [Module.Finite K[X] P]
    [Module.Finite K[T;T⁻¹] Q]
    (f : N →ₗ[K] Q) (g : P →ₗ[K] Q)
    (hf : ∀ x, f ((Polynomial.X : K[X]) • x) = (T 1 : K[T;T⁻¹]) • f x)
    (hg : ∀ x, g ((Polynomial.X : K[X]) • x) = (T (-1) : K[T;T⁻¹]) • g x) :
    Module.Finite K ↥(f.range ⊓ g.range) := by
  obtain ⟨n,s,hs⟩ := Module.Finite.exists_fin (R := K[X]) (M := N)
  obtain ⟨m,t,ht⟩ := Module.Finite.exists_fin (R := K[X]) (M := P)
  have hp (j : ℕ) (x : N) : f ((Polynomial.X : K[X])^j • x) =
      (T (1*(j : ℤ)) : K[T;T⁻¹]) • f x := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', mul_smul, hf, ih, ← mul_smul, ← T_add]
      congr 2
      omega
  have hn (j : ℕ) (x : P) : g ((Polynomial.X : K[X])^j • x) =
      (T ((-1)*(j : ℤ)) : K[T;T⁻¹]) • g x := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', mul_smul, hg, ih, ← mul_smul, ← T_add]
      congr 2
      omega
  apply intersection_finite_general f.range g.range (fun i => f (s i)) (fun i => g (t i))
  · simpa only [one_mul] using range_le_lattice s hs f 1 hp
  · simpa only [neg_one_mul] using range_le_lattice t ht g (-1) hn
end PiExponentSeshadri.LaurentLattices
namespace PiExponentSeshadri.LaurentCech
open LaurentPolynomial
open scoped LaurentPolynomial Polynomial
variable {K N P Q : Type*} [Field K]
  [AddCommGroup N] [AddCommGroup P] [AddCommGroup Q]
  [Module K N] [Module K P] [Module K Q]
  [Module K[X] N] [Module K[X] P] [Module K[X] Q]
  [IsScalarTower K K[X] N] [IsScalarTower K K[X] P] [IsScalarTower K K[X] Q]
theorem intersection_finite [Module.Finite K[X] N] [Module.Finite K[X] P]
    (f : N →ₗ[K[X]] Q) [IsLocalizedModule.Away (Polynomial.X : K[X]) f]
    (g : P →ₗ[K] Q)
    (inverse_coordinate : ∀ y : P,
      (Polynomial.X : K[X]) • g ((Polynomial.X : K[X]) • y) = g y) :
    Module.Finite K ↥((f.restrictScalars K).range ⊓ g.range) := by
  let : Module K[T;T⁻¹] Q := IsLocalizedModule.module
    (.powers (Polynomial.X : K[X])) f
  let : IsScalarTower K[X] K[T;T⁻¹] Q :=
    IsLocalizedModule.isScalarTower_module (.powers (Polynomial.X : K[X])) f
  let : IsScalarTower K K[T;T⁻¹] Q := .of_algebraMap_smul (fun c x => by
    rw [← C_eq_algebraMap, ← Polynomial.toLaurent_C,
      ← algebraMap_eq_toLaurent, algebraMap_smul]
    exact algebraMap_smul K[X] c x)
  let : Module.Finite K[T;T⁻¹] Q :=
    Module.Finite.of_isLocalizedModule (.powers (Polynomial.X : K[X])) f
  have pos (n : ℕ) (x : Q) : (T (n : ℤ) : K[T;T⁻¹]) • x =
      ((Polynomial.X : K[X])^n) • x := by
    rw [← Polynomial.toLaurent_X_pow, ← algebraMap_eq_toLaurent, algebraMap_smul]
  have pos1 (x : Q) : (T 1 : K[T;T⁻¹]) • x = (Polynomial.X : K[X]) • x := by
    simpa only [Nat.cast_one, pow_one] using pos 1 x
  have cancel (n : ℕ) (x : Q) : (T (-(n : ℤ)) : K[T;T⁻¹]) •
      ((T (n : ℤ) : K[T;T⁻¹]) • x) = x := by
    rw [← mul_smul, ← T_add, neg_add_cancel, T_zero, one_smul]
  apply LaurentLattices.range_intersection_finite (f.restrictScalars K) g
  · intro x
    change f ((Polynomial.X : K[X]) • x) = (T 1 : K[T;T⁻¹]) • f x
    rw [map_smul, pos1]
  · intro y
    have h := congrArg (fun z : Q => (T (-1) : K[T;T⁻¹]) • z)
      (inverse_coordinate y)
    rw [← pos1] at h
    have hc (z : Q) : (T (-1) : K[T;T⁻¹]) • ((T 1 : K[T;T⁻¹]) • z) = z := by
      simpa only [Nat.cast_one] using cancel 1 z
    rw [hc] at h
    exact h
end PiExponentSeshadri.LaurentCech
end
end OAI
end

-- === MOD 683: OAI.NumberTheory.PiExponent.Cohomology.PencilCohomologyCech ===
section
namespace OAI
noncomputable section
namespace PiExponentSeshadri.ExtCokernel
open CategoryTheory CategoryTheory.Abelian
universe w v u t
variable {K : Type t} [CommRing K] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear K C] [HasExt.{w} C] {S : ShortComplex C}
public def quotientEquiv (hS : S.ShortExact) (M : C)
    (hvan : ∀ x : Ext S.X₂ M 1, x = 0) :
    ((S.X₁ ⟶ M) ⧸ (LinearMap.range
      (Linear.leftComp K M S.f))) ≃ₗ[K] Ext S.X₃ M 1 := by
  let d : (S.X₁ ⟶ M) →ₗ[K] Ext S.X₃ M 1 :=
    (hS.extClass.precompOfLinear K M (add_zero 1)).comp Ext.linearEquiv₀.symm.toLinearMap
  have hd : Function.Surjective d := by
    intro x
    obtain ⟨y,hy⟩ := Ext.contravariant_sequence_exact₃ hS M x (hvan _) (n₀ := 0) rfl
    refine ⟨Ext.linearEquiv₀ (R := K) y, ?_⟩
    change hS.extClass.comp (Ext.mk₀ (Ext.linearEquiv₀ (R := K) y)) (add_zero 1) = x
    rwa [Ext.mk₀_linearEquiv₀_apply]
  have hk : LinearMap.range (Linear.leftComp K M S.f) = d.ker := by
    ext f
    constructor
    · rintro ⟨g,rfl⟩
      change hS.extClass.comp (Ext.mk₀ (S.f ≫ g)) (add_zero 1) = 0
      rw [← Ext.mk₀_comp_mk₀]
      exact ShortComplex.ShortExact.extClass_comp_assoc hS _
    · intro hf
      change hS.extClass.comp (Ext.mk₀ f) (add_zero 1) = 0 at hf
      obtain ⟨y,hy⟩ := Ext.contravariant_sequence_exact₁ hS M (Ext.mk₀ f) rfl hf
      refine ⟨Ext.linearEquiv₀ (R := K) y, ?_⟩
      apply (Ext.linearEquiv₀ (R := K)).symm.injective
      change Ext.mk₀ (S.f ≫ Ext.linearEquiv₀ (R := K) y) = Ext.mk₀ f
      simpa only [← Ext.mk₀_comp_mk₀,
        Ext.mk₀_linearEquiv₀_apply] using hy
  exact (Submodule.quotEquivOfEq _ _ hk).trans (d.quotKerEquivOfSurjective hd)
end PiExponentSeshadri.ExtCokernel
namespace PiExponentSeshadri.Geometry
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Abelian
open ModuleFlasque
variable {X : Scheme.{0}}
noncomputable local instance : Linear Γ(X,⊤) (SheafOfModules X.ringCatSheaf) := sheafLinear X
noncomputable local instance : HasExt.{1} (SheafOfModules X.ringCatSheaf) := schemeHasExt
private abbrev schemeFreeOpen_m683 (U : X.Opens) : X.Modules :=
  freeOpen X.ringCatSheaf U
private abbrev schemeShortComplex (U V : X.Opens) : ShortComplex X.Modules :=
  ModuleMayerVietoris.shortComplex X.ringCatSheaf U V
private abbrev schemeFreeOpenEquiv (M : X.Modules) (U : X.Opens) :
    (schemeFreeOpen_m683 U ⟶ M) ≃ₗ[Γ(X,⊤)] OpenSections M U :=
  freeOpenLinearEquiv M U
public def twoChartImage (M : X.Modules) (U V : X.Opens) :
    Submodule Γ(X,⊤) (OpenSections M (U ⊓ V)) :=
  (openRestriction M (show U ⊓ V ≤ U from inf_le_left)).range ⊔
  (openRestriction M (show U ⊓ V ≤ V from inf_le_right)).range
lemma twoChartImage_eq (M : X.Modules) (U V : X.Opens) :
    (LinearMap.range (Linear.leftComp (C := X.Modules) (X := schemeFreeOpen_m683 (U ⊓ V))
      (Y := schemeFreeOpen_m683 U ⊞ schemeFreeOpen_m683 V) Γ(X,⊤) M
      (schemeShortComplex U V).f)).map
      (schemeFreeOpenEquiv M (U ⊓ V)).toLinearMap = twoChartImage M U V := by
  simp only [schemeShortComplex, ModuleMayerVietoris.shortComplex]
  let P := twoChartImage M U V
  let l : schemeFreeOpen_m683 (U ⊓ V) ⟶ schemeFreeOpen_m683 U :=
    freeOpenMap X.ringCatSheaf (homOfLE (show U ⊓ V ≤ U from inf_le_left))
  let r : schemeFreeOpen_m683 (U ⊓ V) ⟶ schemeFreeOpen_m683 V :=
    freeOpenMap X.ringCatSheaf (homOfLE (show U ⊓ V ≤ V from inf_le_right))
  have hl (f : schemeFreeOpen_m683 U ⟶ M) :
      schemeFreeOpenEquiv M (U ⊓ V) (l ≫ f) =
        openRestriction M inf_le_left (schemeFreeOpenEquiv M U f) :=
    freeOpenLinearEquiv_naturality M inf_le_left f
  have hr (f : schemeFreeOpen_m683 V ⟶ M) :
      schemeFreeOpenEquiv M (U ⊓ V) (r ≫ f) =
        openRestriction M inf_le_right (schemeFreeOpenEquiv M V f) :=
    freeOpenLinearEquiv_naturality M inf_le_right f
  apply le_antisymm
  · rintro x ⟨f,⟨g,rfl⟩,rfl⟩
    have he : biprod.lift l (-r) ≫ g =
        l ≫ (biprod.inl ≫ g) - r ≫ (biprod.inr ≫ g) := by
      rw [biprod.lift_eq]
      simp only [Preadditive.add_comp, Category.assoc, Preadditive.neg_comp,
        sub_eq_add_neg]
    change schemeFreeOpenEquiv M (U ⊓ V)
      (biprod.lift l (-r) ≫ g) ∈ P
    rw [he, map_sub, hl, hr]
    exact P.sub_mem
      ((show (openRestriction M inf_le_left).range ≤ P from le_sup_left)
        ((openRestriction M inf_le_left).mem_range_self _))
      ((show (openRestriction M inf_le_right).range ≤ P from le_sup_right)
        ((openRestriction M inf_le_right).mem_range_self _))
  · apply sup_le
    · rintro x ⟨a,rfl⟩
      refine ⟨_, ⟨biprod.desc ((schemeFreeOpenEquiv M U).symm a) 0,rfl⟩, ?_⟩
      change schemeFreeOpenEquiv M (U ⊓ V)
        (biprod.lift l (-r) ≫ biprod.desc ((schemeFreeOpenEquiv M U).symm a) 0) = _
      rw [biprod.lift_desc, comp_zero, add_zero, hl, LinearEquiv.apply_symm_apply]
    · rintro x ⟨b,rfl⟩
      refine ⟨_, ⟨biprod.desc 0 (-((schemeFreeOpenEquiv M V).symm b)),rfl⟩, ?_⟩
      change schemeFreeOpenEquiv M (U ⊓ V)
        (biprod.lift l (-r) ≫ biprod.desc 0 (-((schemeFreeOpenEquiv M V).symm b))) = _
      rw [biprod.lift_desc, comp_zero, zero_add, Preadditive.neg_comp,
        Preadditive.comp_neg, neg_neg, hr, LinearEquiv.apply_symm_apply]
public def twoAffineUnionExtOne [IsNoetherian X] (M : X.Modules) [M.IsQuasicoherent]
    (U V : X.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    ((OpenSections M (U ⊓ V)) ⧸ twoChartImage M U V) ≃ₗ[Γ(X,⊤)]
      Ext.{1} (C := X.Modules) (schemeFreeOpen_m683 (U ⊔ V)) M 1 := by
  have hmid (y : Ext.{1} (C := X.Modules) (schemeFreeOpen_m683 U ⊞ schemeFreeOpen_m683 V) M 1) :
      y = 0 := by
    apply Ext.biprodAddEquiv.injective
    apply Prod.ext
    · simpa only [map_zero, Ext.biprodAddEquiv_apply_fst, Prod.fst_zero] using
        FiniteCoverCohomology.affine_open_ext_zero U hU M 0
          ((Ext.mk₀ biprod.inl).comp y (zero_add _))
    · simpa only [map_zero, Ext.biprodAddEquiv_apply_snd, Prod.snd_zero] using
        FiniteCoverCohomology.affine_open_ext_zero V hV M 0
          ((Ext.mk₀ biprod.inr).comp y (zero_add _))
  let e := Submodule.Quotient.equiv _ _ (schemeFreeOpenEquiv M (U ⊓ V))
    (twoChartImage_eq M U V)
  exact e.symm.trans (ExtCokernel.quotientEquiv
    (ModuleMayerVietoris.shortComplex_shortExact X.ringCatSheaf U V) M hmid)
public def extSourceIso {E F : X.Modules} (e : E ≅ F) (M : X.Modules) (n : ℕ) :
    Ext.{1} (C := X.Modules) E M n ≃ₗ[Γ(X,⊤)] Ext.{1} (C := X.Modules) F M n where
  toFun := (Ext.mk₀ e.inv).precompOfLinear Γ(X,⊤) M (zero_add n)
  invFun := (Ext.mk₀ e.hom).precompOfLinear Γ(X,⊤) M (zero_add n)
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv x := by
    change (Ext.mk₀ e.hom).comp ((Ext.mk₀ e.inv).comp x (zero_add n)) (zero_add n) = x
    rw [Ext.mk₀_comp_mk₀_assoc, e.hom_inv_id, Ext.mk₀_id_comp]
  right_inv x := by
    change (Ext.mk₀ e.inv).comp ((Ext.mk₀ e.hom).comp x (zero_add n)) (zero_add n) = x
    rw [Ext.mk₀_comp_mk₀_assoc, e.inv_hom_id, Ext.mk₀_id_comp]
public def twoAffineCohomologyOne [IsNoetherian X] (M : X.Modules) [M.IsQuasicoherent]
    (U V : X.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hcover : U ⊔ V = ⊤) :
    ((OpenSections M (U ⊓ V)) ⧸ twoChartImage M U V) ≃ₗ[Γ(X,⊤)] cohomology M 1 := by
  let e := twoAffineUnionExtOne M U V hU hV
  rw [hcover] at e
  exact e.trans (extSourceIso (FreeOpenUnit.freeTopIso X.ringCatSheaf) M 1)
end PiExponentSeshadri.Geometry
namespace PiExponentSeshadri.Geometry.BaseSections
section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Polynomial
variable {K : Type} [Field K] {U V W : Scheme.{0}} [IsAffine U] [IsAffine V]
theorem two_chart_cokernel_finite
    (kU : K →+* Γ(U,⊤)) (kV : K →+* Γ(V,⊤)) (kW : K →+* Γ(W,⊤))
    (a : W ⟶ U) (b : W ⟶ V) [IsOpenImmersion a] [IsOpenImmersion b]
    (hka : a.appTop.hom.comp kU = kW) (hkb : b.appTop.hom.comp kV = kW)
    (u : Γ(U,⊤)) (v : Γ(V,⊤))
    (ha : a.opensRange = U.basicOpen u) (hb : b.opensRange = V.basicOpen v)
    (huv : a.appTop u * b.appTop v = 1)
    (hu : (Polynomial.eval₂RingHom kU u).Finite)
    (L : LineBundle U) (P : LineBundle V) (N : W.Modules)
    (e : L.sheaf.restrict a ≅ N) (d : P.sheaf.restrict b ≅ N) :
    Module.Finite K (Sections kW N ⊤ ⧸
      ((chartMap kU kW a hka L.sheaf e).range ⊔
        (chartMap kV kW b hkb P.sheaf d).range)) := by
  let := polynomialModule kU u L.sheaf ⊤
  let := polynomialModule kV v P.sheaf ⊤
  let := polynomialModule kW (a.appTop u) N ⊤
  let := polynomialTower kU u L.sheaf ⊤
  let := polynomialTower kV v P.sheaf ⊤
  let := polynomialTower kW (a.appTop u) N ⊤
  let : Module.Finite K[X] (Sections kU L.sheaf ⊤) := polynomial_finite kU u L hu
  let F := chartPolynomialMap kU kW a hka L.sheaf e u
  let G := chartMap kV kW b hkb P.sheaf d
  let : IsLocalizedModule.Away (Polynomial.X : K[X]) F :=
    chartPolynomialMap_localize kU kW a hka L.sheaf e u ha
  have hInv (y : Sections kV P.sheaf ⊤) :
      (Polynomial.X : K[X]) • G ((Polynomial.X : K[X]) • y) = G y := by
    change (Polynomial.eval₂RingHom kW (a.appTop u)) Polynomial.X •
      G ((Polynomial.eval₂RingHom kV v) Polynomial.X • y) = G y
    simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    rw [chartMap_smul, ← mul_smul, huv, one_smul]
  have hDen (x : Sections kW N ⊤) : ∃ n : ℕ, ∃ y : Sections kV P.sheaf ⊤,
      (Polynomial.X : K[X])^n • G y = x := by
    let : Module Γ(V,⊤) (OpenSections N ⊤) :=
      Module.compHom (OpenSections N ⊤) b.appTop.hom
    let G' := chartModuleMap P.sheaf b d
    let : IsLocalizedModule.Away v G' := chartModuleMap_localize P.sheaf b d v hb
    obtain ⟨n,y,hy⟩ := (inferInstance : IsLocalizedModule.Away v G').surj _ _ x
    refine ⟨n,y,?_⟩
    change (Polynomial.eval₂RingHom kW (a.appTop u)) (Polynomial.X^n) • G y = x
    simp only [map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    change b.appTop (v^n) • (x : OpenSections N ⊤) = G' y at hy
    change (a.appTop u)^n • (G' y : OpenSections N ⊤) = x
    erw [← hy, map_pow, ← mul_smul, ← mul_pow, huv, one_pow, one_smul]
  exact LaurentCech.cokernel_finite F G hInv hDen
end
section
open AlgebraicGeometry CategoryTheory TopologicalSpace
variable {K : Type} [Field K] {X : Scheme.{0}}
public def twoBaseImage (k : K →+* Γ(X,⊤)) (M : X.Modules) (U V : X.Opens) :
    Submodule K (Sections k M (U ⊓ V)) :=
  (res k M (show U ⊓ V ≤ U from inf_le_left)).range ⊔
    (res k M (show U ⊓ V ≤ V from inf_le_right)).range
end
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
variable {K : Type} [Field K] {X : Scheme.{0}}
public def twoBaseCohomologyOne [IsNoetherian X] (k : K →+* Γ(X,⊤))
    (M : X.Modules) [M.IsQuasicoherent] (U V : X.Opens)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hc : U ⊔ V = ⊤) :
    letI := Module.compHom (cohomology M 1) k
    (Sections k M (U ⊓ V) ⧸ twoBaseImage k M U V) ≃ₗ[K] cohomology M 1 := by
  letI : Algebra K Γ(X,⊤) := k.toAlgebra
  letI := Module.compHom (cohomology M 1) k
  letI : IsScalarTower K Γ(X,⊤) (cohomology M 1) :=
    .of_algebraMap_smul (fun _ _ => rfl)
  letI : Module K (OpenSections M (U ⊓ V)) := Module.compHom _ k
  letI : IsScalarTower K Γ(X,⊤) (OpenSections M (U ⊓ V)) :=
    .of_algebraMap_smul (fun _ _ => rfl)
  have he : twoBaseImage k M U V = (twoChartImage M U V).restrictScalars K := by
    apply Submodule.ext
    intro x
    change x ∈ twoBaseImage k M U V ↔
      (x : OpenSections M (U ⊓ V)) ∈ twoChartImage M U V
    simp only [twoBaseImage, twoChartImage]
    constructor
    · intro hx
      obtain ⟨y, hy, z, hz, h⟩ :=
        (Submodule.mem_sup (R := K) (M := Sections k M (U ⊓ V))).mp hx
      exact (Submodule.mem_sup (R := Γ(X,⊤)) (M := OpenSections M (U ⊓ V))).mpr
        ⟨y, hy, z, hz, h⟩
    · intro hx
      obtain ⟨y, hy, z, hz, h⟩ :=
        (Submodule.mem_sup (R := Γ(X,⊤)) (M := OpenSections M (U ⊓ V))).mp hx
      exact (Submodule.mem_sup (R := K) (M := Sections k M (U ⊓ V))).mpr
        ⟨y, hy, z, hz, h⟩
  let E := Submodule.Quotient.restrictScalarsEquiv K (twoChartImage M U V)
  let F := (twoAffineCohomologyOne M U V hU hV hc).restrictScalars K
  rw [he]
  exact E.trans F
end PiExponentSeshadri.Geometry.BaseSections
end
end OAI
end

namespace OMA.R_wp_convergence_of_the_flint_hills_series_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := OAI.PiExponent.ProjectiveLine._milestoneProp_8.{0}

def H2 : Prop := OAI.PiExponent.ProjectiveLine._milestoneProp_8.{0} → ∀ ν : ℝ, 2 < ν → ∀ d : OAI.PiExponent.DeterminantContradiction.FixedData ν, ∀ L : ℝ, ∃ H : ℝ, L ≤ H ∧ Function.Surjective (OAI.PiExponent.DeterminantContradiction.actualMatrix d H).mulVecLin

theorem main : H1 → H2 → OMA.R_wp_convergence_of_the_flint_hills_series_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 _
  exact h2 h1

end OMA.R_wp_convergence_of_the_flint_hills_series_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
