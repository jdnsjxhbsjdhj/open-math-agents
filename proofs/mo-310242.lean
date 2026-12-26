import OMAStatements.S_mo_310242
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Int.Interval
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Disproof of MathOverflow 310242 (Relative amplitude of the exceptional divisor)

We construct a projective birational morphism `f : X' ⟶ X` between complete integral 3-dimensional
algebraic varieties over `ℂ` whose exceptional locus `Exc(f)` is the support of an effective
Cartier divisor, yet admits no `f`-anti-ample effective Cartier divisor with support `Exc(f)`:
`X` is the projective 3-fold quadric cone over an isolated vertex `p₀`, and `X'` is the complete
simplicial projective toric 3-fold on 7 rays and 10 maximal cones contracting two exceptional prime
divisors `D₁, D₂` to `p₀`, where two exceptional projective lines force contradictory inequalities
`2 k₂ < a₁` and `a₁ < 2 k₂` on the divisor orders `(a₁, 2 k₂)` of any `f`-anti-ample effective
Cartier divisor supported on `Exc(f)`.
-/

namespace Mo310242

open AlgebraicGeometry CategoryTheory Opposite HomogeneousLocalization
open OMA.S_mo_310242
open Classical
open scoped Pointwise

/-! ### Section 1: General `Proj` lemmas (closed immersions, integrality, non-affineness of `ℙ¹_ℂ`) -/

lemma irrelevant_le_map_of_surj {A B σ τ : Type} [CommRing A] [CommRing B]
    [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
    (φ : 𝒜 →+*ᵍ ℬ) (hsurj : ∀ d : ℕ, ∀ b ∈ ℬ d, ∃ a ∈ 𝒜 d, φ a = b) :
    HomogeneousIdeal.irrelevant ℬ ≤ HomogeneousIdeal.map φ (HomogeneousIdeal.irrelevant 𝒜) := by
  intro b hb
  change (DirectSum.decompose ℬ b 0 : B) = 0 at hb
  rw [← DirectSum.sum_support_decompose ℬ b]
  refine Ideal.sum_mem _ fun d _ => ?_
  by_cases hd0 : d = 0
  · subst hd0; simp [hb]
  · obtain ⟨a, ha, hφa⟩ := hsurj d (DirectSum.decompose ℬ b d) (Subtype.prop _)
    rw [← hφa]
    refine Ideal.mem_map_of_mem φ ?_
    change (DirectSum.decompose 𝒜 a 0 : A) = 0
    rw [DirectSum.decompose_of_mem_ne 𝒜 ha hd0]

lemma proj_iSup_pos_eq_top {A σ : Type} [CommRing A]
    [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] :
    iSup (fun i : {p : ℕ × A // 0 < p.1 ∧ p.2 ∈ 𝒜 p.1} => Proj.basicOpen 𝒜 i.1.2) = ⊤ := by
  apply top_unique; intro p _
  rw [TopologicalSpace.Opens.mem_iSup]
  by_contra hall; push Not at hall
  refine p.not_irrelevant_le fun x hx => ?_
  change (DirectSum.decompose 𝒜 x 0 : A) = 0 at hx
  rw [← DirectSum.sum_support_decompose 𝒜 x]
  refine p.asHomogeneousIdeal.toIdeal.sum_mem fun d _ => ?_
  by_cases hd0 : d = 0
  · subst hd0; simp [hx]
  · have hnot : p ∉ Proj.basicOpen 𝒜 (DirectSum.decompose 𝒜 x d : A) :=
      hall ⟨(d, DirectSum.decompose 𝒜 x d), Nat.pos_of_ne_zero hd0, Subtype.prop _⟩
    change ¬ ((DirectSum.decompose 𝒜 x d : A) ∉ p.asHomogeneousIdeal.toIdeal) at hnot
    exact not_not.mp hnot

lemma isClosedImmersion_proj_map {A B σ τ : Type} [CommRing A] [CommRing B]
    [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
    (φ : 𝒜 →+*ᵍ ℬ) (hsurj : ∀ d : ℕ, ∀ b ∈ ℬ d, ∃ a ∈ 𝒜 d, φ a = b)
    (hirr : HomogeneousIdeal.irrelevant ℬ ≤
      HomogeneousIdeal.map φ (HomogeneousIdeal.irrelevant 𝒜)) :
    IsClosedImmersion (Proj.map φ hirr) := by
  rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsClosedImmersion) _
    (proj_iSup_pos_eq_top 𝒜)]
  rintro ⟨⟨d, s⟩, hd, hs⟩
  have hsurj_away : Function.Surjective (Away.map φ s : Away 𝒜 s →+* Away ℬ (φ s)) := by
    intro y
    obtain ⟨n, b, hb, rfl⟩ := Away.mk_surjective ℬ (φ.map_mem hs) y
    obtain ⟨a, ha, rfl⟩ := hsurj (n • d) b hb
    exact ⟨Away.mk 𝒜 hs n a ha, Away.map_mk φ s hs n a ha⟩
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Away.map φ s))) :=
    IsClosedImmersion.spec_of_surjective _ hsurj_away
  have hpre : (Proj.map φ hirr) ⁻¹ᵁ Proj.basicOpen 𝒜 s = Proj.basicOpen ℬ (φ s) := rfl
  have hci_res : IsClosedImmersion
      ((Proj.basicOpenIsoSpec ℬ (φ s) (φ.map_mem hs) hd).hom ≫
        Spec.map (CommRingCat.ofHom (Away.map φ s)) ≫
        (Proj.basicOpenIsoSpec 𝒜 s hs hd).inv) := inferInstance
  have heq : ((Proj.map φ hirr) ∣_ Proj.basicOpen 𝒜 s) =
      (eqToIso (congrArg Scheme.Opens.toScheme hpre)).hom ≫
        (Proj.basicOpenIsoSpec ℬ (φ s) (φ.map_mem hs) hd).hom ≫
        Spec.map (CommRingCat.ofHom (Away.map φ s)) ≫
        (Proj.basicOpenIsoSpec 𝒜 s hs hd).inv := by
    have hi : (eqToIso (congrArg Scheme.Opens.toScheme hpre)).inv ≫
        ((Proj.map φ hirr) ∣_ Proj.basicOpen 𝒜 s) ≫ (Proj.basicOpen 𝒜 s).ι =
        (Proj.basicOpen ℬ (φ s)).ι ≫ Proj.map φ hirr := by
      rw [morphismRestrict_ι, ← Category.assoc]; congr 1
    rw [← cancel_mono (Proj.basicOpen 𝒜 s).ι,
      ← cancel_epi (eqToIso (congrArg Scheme.Opens.toScheme hpre)).inv,
      ← cancel_epi (Proj.basicOpenIsoSpec ℬ (φ s) (φ.map_mem hs) hd).inv]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, hi]
    simpa [Proj.awayι, Category.assoc] using Proj.awayι_comp_map (f := φ) (hf := hirr) hd s hs
  rw [heq]; infer_instance

lemma proj_map_comp_toSpecZero {A B σ τ : Type} [CommRing A] [CommRing B]
    [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
    (φ : 𝒜 →+*ᵍ ℬ)
    (hirr : HomogeneousIdeal.irrelevant ℬ ≤
      HomogeneousIdeal.map φ (HomogeneousIdeal.irrelevant 𝒜))
    (φ₀ : 𝒜 0 →+* ℬ 0) (hφ₀ : ∀ x : 𝒜 0, (φ₀ x : B) = φ (x : A)) :
    Proj.map φ hirr ≫ Proj.toSpecZero 𝒜 =
      Proj.toSpecZero ℬ ≫ Spec.map (CommRingCat.ofHom φ₀) := by
  have hcov : iSup (fun i : {p : ℕ × A // 0 < p.1 ∧ p.2 ∈ 𝒜 p.1} =>
      Proj.basicOpen ℬ (φ i.1.2)) = ⊤ := by
    apply top_unique; intro q _
    rw [TopologicalSpace.Opens.mem_iSup]
    have hq : Proj.map φ hirr q ∈
        iSup (fun i : {p : ℕ × A // 0 < p.1 ∧ p.2 ∈ 𝒜 p.1} => Proj.basicOpen 𝒜 i.1.2) := by
      rw [proj_iSup_pos_eq_top]; trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hq
    exact ⟨i, hi⟩
  refine Scheme.Cover.hom_ext ((Proj ℬ).openCoverOfIsOpenCover _ hcov) _ _ fun ⟨⟨d, s⟩, hd, hs⟩ => ?_
  change (Proj.basicOpen ℬ (φ s)).ι ≫ _ = (Proj.basicOpen ℬ (φ s)).ι ≫ _
  rw [← cancel_epi (Proj.basicOpenIsoSpec ℬ (φ s) (φ.map_mem hs) hd).inv]
  change Proj.awayι ℬ (φ s) (φ.map_mem hs) hd ≫ (Proj.map φ hirr ≫ Proj.toSpecZero 𝒜) =
    Proj.awayι ℬ (φ s) (φ.map_mem hs) hd ≫ (Proj.toSpecZero ℬ ≫ Spec.map (CommRingCat.ofHom φ₀))
  rw [← Category.assoc, Proj.awayι_comp_map (f := φ) (hf := hirr) hd s hs,
    Category.assoc, Proj.awayι_toSpecZero, ← Category.assoc, Proj.awayι_toSpecZero,
    ← Spec.map_comp, ← Spec.map_comp]
  congr 1; apply CommRingCat.hom_ext; ext x : 1
  rw [HomogeneousLocalization.ext_iff_val]
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp, Function.comp_apply]
  have hfx : HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers s) x =
      Away.mk 𝒜 hs 0 (x : A) (by rw [zero_smul]; exact x.2) := by
    rw [HomogeneousLocalization.ext_iff_val, Away.val_mk]
    exact congrArg (Localization.mk (x : A)) (Subtype.ext (pow_zero s).symm)
  have hfy : HomogeneousLocalization.fromZeroRingHom ℬ (Submonoid.powers (φ s)) (φ₀ x) =
      Away.mk ℬ (φ.map_mem hs) 0 (φ₀ x : B) (by rw [zero_smul]; exact (φ₀ x).2) := by
    rw [HomogeneousLocalization.ext_iff_val, Away.val_mk]
    exact congrArg (Localization.mk (φ₀ x : B)) (Subtype.ext (pow_zero (φ s)).symm)
  rw [hfx, hfy, Away.map_mk, Away.val_mk, Away.val_mk, hφ₀]; rfl

lemma away_mk_mul {A σ : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] {s : A} {d : ℕ} (hs : s ∈ 𝒜 d)
    (nx ny : ℕ) (ax ay : A) (hax : ax ∈ 𝒜 (nx • d)) (hay : ay ∈ 𝒜 (ny • d)) :
    Away.mk 𝒜 hs nx ax hax * Away.mk 𝒜 hs ny ay hay =
      Away.mk 𝒜 hs (nx + ny) (ax * ay) (by rw [add_smul]; exact SetLike.GradedMul.mul_mem hax hay) := by
  rw [HomogeneousLocalization.ext_iff_val]
  simp [HomogeneousLocalization.val_mul, Away.val_mk, Localization.mk_mul, pow_add]

lemma away_isDomain {A σ : Type} [CommRing A] [IsDomain A]
    [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    (s : A) {d : ℕ} (hs : s ∈ 𝒜 d) (hne : ∀ n : ℕ, s ^ n ≠ 0) :
    IsDomain (Away 𝒜 s) := by
  have : Nontrivial (Away 𝒜 s) := ⟨⟨0, 1, fun h01 => by
    have hv : (0 : Localization.Away s) = 1 := by
      simpa using congrArg HomogeneousLocalization.val h01
    rw [← Localization.mk_zero (1 : Submonoid.powers s), ← Localization.mk_one,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hv
    rcases hv with ⟨⟨_, k, rfl⟩, hk⟩
    dsimp at hk
    exact hne k (by simpa using hk.symm)⟩⟩
  have : NoZeroDivisors (Away 𝒜 s) := ⟨fun {x y} hxy => by
    obtain ⟨nx, ax, hax, rfl⟩ := Away.mk_surjective 𝒜 hs x
    obtain ⟨ny, ay, hay, rfl⟩ := Away.mk_surjective 𝒜 hs y
    rw [away_mk_mul] at hxy
    have hmem : ax * ay ∈ 𝒜 ((nx + ny) • d) := by rw [add_smul]; exact SetLike.GradedMul.mul_mem hax hay
    have hv : (Away.mk 𝒜 hs (nx + ny) (ax * ay) hmem).val = (0 : Localization.Away s) := by
      simpa [HomogeneousLocalization.val_zero] using congrArg HomogeneousLocalization.val hxy
    rw [Away.val_mk, ← Localization.mk_zero (1 : Submonoid.powers s),
      Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hv
    rcases hv with ⟨⟨_, k, rfl⟩, hk⟩
    dsimp at hk; simp only [one_mul, mul_zero] at hk
    rcases mul_eq_zero.mp hk with hsk | haxy
    · exact absurd hsk (hne k)
    · rcases mul_eq_zero.mp haxy with rfl | rfl
      · left; rw [HomogeneousLocalization.ext_iff_val, Away.val_mk, HomogeneousLocalization.val_zero]
        exact Localization.mk_zero _
      · right; rw [HomogeneousLocalization.ext_iff_val, Away.val_mk, HomogeneousLocalization.val_zero]
        exact Localization.mk_zero _⟩
  exact NoZeroDivisors.to_isDomain (Away 𝒜 s)

lemma isIntegral_proj_of_domain {A σ : Type} [CommRing A] [IsDomain A]
    [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    (s₀ : A) (hs₀ : s₀ ∈ 𝒜 1) (hs₀_ne : s₀ ≠ 0) :
    IsIntegral (Proj 𝒜) := by
  let idx := {p : ℕ × A // 0 < p.1 ∧ p.2 ∈ 𝒜 p.1}
  have hcov : iSup (fun i : idx => Proj.basicOpen 𝒜 i.1.2) = ⊤ := proj_iSup_pos_eq_top 𝒜
  have hint : ∀ (s : A) {d : ℕ} (hs : s ∈ 𝒜 d) (hd : 0 < d), s ≠ 0 →
      IsIntegral (Proj.basicOpen 𝒜 s : Scheme) := fun s {d} hs hd hne => by
    have : IsDomain (Away 𝒜 s) := away_isDomain 𝒜 s hs (fun n => pow_ne_zero n hne)
    exact IsIntegral.of_isIso (Proj.basicOpenIsoSpec 𝒜 s hs hd).inv
  have : IsReduced (Proj 𝒜) := by
    have hst : ∀ x : Proj 𝒜, _root_.IsReduced ((Proj 𝒜).presheaf.stalk x) := fun x => by
      have hx : x ∈ iSup (fun i : idx => Proj.basicOpen 𝒜 i.1.2) := by rw [hcov]; trivial
      obtain ⟨⟨⟨d, s⟩, hd, hs⟩, hxs⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
      have hs0 : s ≠ 0 := fun h0 => hxs (h0 ▸ Ideal.zero_mem _)
      have : IsIntegral (Proj.basicOpen 𝒜 s : Scheme) := hint s hs hd hs0
      let e := Proj.basicOpenIsoSpec 𝒜 s hs hd
      have : IsDomain (Away 𝒜 s) := away_isDomain 𝒜 s hs (fun n => pow_ne_zero n hs0)
      have : _root_.IsReduced ((Spec (.of (Away 𝒜 s))).presheaf.stalk (e.hom ⟨x, hxs⟩)) := inferInstance
      have hrl : _root_.IsReduced ((Proj.basicOpen 𝒜 s : Scheme).presheaf.stalk (e.inv (e.hom ⟨x, hxs⟩))) := by
        refine ⟨fun a ⟨n, han⟩ => ?_⟩
        have h0 : (e.inv.stalkMap (e.hom ⟨x, hxs⟩)).hom a = 0 :=
          eq_zero_of_pow_eq_zero (n := n) (by rw [← map_pow, han, map_zero])
        have : IsIso (e.inv.stalkMap (e.hom ⟨x, hxs⟩)) := inferInstance
        exact (ConcreteCategory.bijective_of_isIso (e.inv.stalkMap (e.hom ⟨x, hxs⟩))).1
          (h0.trans (map_zero _).symm)
      have hpt : e.inv (e.hom ⟨x, hxs⟩) = ⟨x, hxs⟩ :=
        congrFun (congrArg (fun g => (g.base : _ → _)) e.hom_inv_id) ⟨x, hxs⟩
      have : _root_.IsReduced ((Proj.basicOpen 𝒜 s : Scheme).presheaf.stalk ⟨x, hxs⟩) := hpt ▸ hrl
      let eqv := ((Proj.basicOpen 𝒜 s).stalkIso ⟨x, hxs⟩).symm.commRingCatIsoToRingEquiv
      exact isReduced_of_injective eqv.toRingHom eqv.injective
    exact @isReduced_of_isReduced_stalk (Proj 𝒜) hst
  have : IsDomain (Away 𝒜 s₀) := away_isDomain 𝒜 s₀ hs₀ (fun n => pow_ne_zero n hs₀_ne)
  have hne0 : Nonempty (Spec (.of (Away 𝒜 s₀))) := inferInstance
  have : Nonempty (Proj 𝒜) := ⟨(Proj.awayι 𝒜 s₀ hs₀ Nat.one_pos) hne0.some⟩
  have : PreirreducibleSpace (Proj 𝒜) := ⟨fun U V hU hV ⟨xU, _, hxU⟩ ⟨xV, _, hxV⟩ => by
    obtain ⟨⟨⟨dU, sU⟩, hdU, hsU⟩, hxUs⟩ :=
      TopologicalSpace.Opens.mem_iSup.mp (by rw [hcov]; trivial)
    obtain ⟨⟨⟨dV, sV⟩, hdV, hsV⟩, hxVs⟩ :=
      TopologicalSpace.Opens.mem_iSup.mp (by rw [hcov]; trivial)
    have hsU_ne : sU ≠ 0 := fun h => hxUs (h ▸ Ideal.zero_mem _)
    have hsV_ne : sV ≠ 0 := fun h => hxVs (h ▸ Ideal.zero_mem _)
    have : IsDomain (Away 𝒜 (sU * sV)) :=
      away_isDomain 𝒜 (sU * sV) (SetLike.GradedMul.mul_mem hsU hsV)
        (fun n => pow_ne_zero n (mul_ne_zero hsU_ne hsV_ne))
    have hneUV : Nonempty (Spec (.of (Away 𝒜 (sU * sV)))) := inferInstance
    let xUV : Proj 𝒜 :=
      (Proj.basicOpen 𝒜 (sU * sV)).ι
        ((Proj.basicOpenIsoSpec 𝒜 (sU * sV) (SetLike.GradedMul.mul_mem hsU hsV)
          (add_pos hdU hdV)).inv hneUV.some)
    have hxUV : xUV ∈ Proj.basicOpen 𝒜 sU ∧ xUV ∈ Proj.basicOpen 𝒜 sV := by
      have hm : xUV ∈ Proj.basicOpen 𝒜 (sU * sV) := Subtype.prop _
      exact ⟨fun h => hm (Ideal.mul_mem_right sV _ h), fun h => hm (Ideal.mul_mem_left _ sU h)⟩
    have hIU : IsIntegral (Proj.basicOpen 𝒜 sU : Scheme) := hint sU hsU hdU hsU_ne
    have hIV : IsIntegral (Proj.basicOpen 𝒜 sV : Scheme) := hint sV hsV hdV hsV_ne
    have : IrreducibleSpace (Proj.basicOpen 𝒜 sU : Scheme) := inferInstance
    have : IrreducibleSpace (Proj.basicOpen 𝒜 sV : Scheme) := inferInstance
    obtain ⟨z, _, hz2⟩ := (@PreirreducibleSpace.isPreirreducible_univ (Proj.basicOpen 𝒜 sU : Scheme) _ _)
      (Subtype.val ⁻¹' U : Set (Proj.basicOpen 𝒜 sU : Scheme))
      (Subtype.val ⁻¹' (Proj.basicOpen 𝒜 sV : Set (Proj 𝒜)))
      (hU.preimage continuous_subtype_val)
      ((Proj.basicOpen 𝒜 sV).2.preimage continuous_subtype_val)
      ⟨⟨xU, hxUs⟩, ⟨trivial, hxU⟩⟩ ⟨⟨xUV, hxUV.1⟩, ⟨trivial, hxUV.2⟩⟩
    obtain ⟨w, _, hw2⟩ := (@PreirreducibleSpace.isPreirreducible_univ (Proj.basicOpen 𝒜 sV : Scheme) _ _)
      (Subtype.val ⁻¹' U : Set (Proj.basicOpen 𝒜 sV : Scheme))
      (Subtype.val ⁻¹' V)
      (hU.preimage continuous_subtype_val) (hV.preimage continuous_subtype_val)
      ⟨⟨z.1, hz2.2⟩, ⟨trivial, hz2.1⟩⟩ ⟨⟨xV, hxVs⟩, ⟨trivial, hxV⟩⟩
    exact ⟨w.1, trivial, hw2.1, hw2.2⟩⟩
  have : IrreducibleSpace (Proj 𝒜) := { toPreirreducibleSpace := ‹_›, toNonempty := ‹_› }
  exact isIntegral_of_irreducibleSpace_of_isReduced (Proj 𝒜)

abbrev P1Gr : ℕ → Submodule ℂ (MvPolynomial (Fin 2) ℂ) :=
  MvPolynomial.homogeneousSubmodule (Fin 2) ℂ

noncomputable abbrev P1 : Scheme.{0} :=
  @Proj _ _ _ _ _ P1Gr MvPolynomial.gradedAlgebra

lemma p1_X_mem (i : Fin 2) : MvPolynomial.X i ∈ P1Gr 1 :=
  MvPolynomial.isHomogeneous_X ℂ i

noncomputable def p1Eval (c₀ c₁ : ℂ) : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] Polynomial ℂ :=
  MvPolynomial.aeval ![Polynomial.C c₀ * Polynomial.X, Polynomial.C c₁ * Polynomial.X]

noncomputable def p1Point (c₀ c₁ : ℂ) (hc : c₀ ≠ 0 ∨ c₁ ≠ 0) : P1 :=
  let _ : GradedRing P1Gr := MvPolynomial.gradedAlgebra
  ⟨{ RingHom.ker (p1Eval c₀ c₁).toRingHom with
    is_homogeneous' := by
      intro d f hf
      change p1Eval c₀ c₁ ((DirectSum.decompose P1Gr f d : P1Gr d) : MvPolynomial (Fin 2) ℂ) = 0
      have hhom : ∀ (e : ℕ) (g : MvPolynomial (Fin 2) ℂ), g ∈ P1Gr e →
          p1Eval c₀ c₁ g = Polynomial.C ((MvPolynomial.aeval ![c₀, c₁]) g) * Polynomial.X ^ e := by
        intro e g hg
        conv_lhs => rw [g.as_sum, map_sum]
        conv_rhs => rw [g.as_sum, map_sum, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hse : (s.sum fun _ k => k) = e := by simpa [Finsupp.weight_apply, Finsupp.sum] using hg (MvPolynomial.mem_support_iff.mp hs)
        simp only [p1Eval, MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq]
        rw [Finsupp.prod, Finsupp.prod]
        have hpr : (∏ x ∈ s.support, (![Polynomial.C c₀ * Polynomial.X,
            Polynomial.C c₁ * Polynomial.X] x) ^ s x) =
            Polynomial.C (∏ x ∈ s.support, (![c₀, c₁] x) ^ s x) * Polynomial.X ^ e := by
          have hxp : Polynomial.X ^ (∑ x ∈ s.support, s x) =
              (∏ x ∈ s.support, (Polynomial.X : Polynomial ℂ) ^ s x) :=
            Finset.induction_on s.support (by simp) fun a t hat ih => by
              rw [Finset.sum_insert hat, pow_add, Finset.prod_insert hat, ih]
          rw [← hse, Finsupp.sum, hxp, Polynomial.C_eq_algebraMap, map_prod, ← Finset.prod_mul_distrib]
          simp only [← Polynomial.C_eq_algebraMap]
          exact Finset.prod_congr rfl fun j _ => by fin_cases j <;> simp [mul_pow]
        rw [hpr, ← mul_assoc, ← Polynomial.C_mul]; simp
      have h0 : p1Eval c₀ c₁ f = 0 := hf
      rw [← DirectSum.sum_support_decompose P1Gr f, map_sum] at h0
      rw [hhom d _ (Subtype.prop _)]
      have hcoeff := congrArg (fun p : Polynomial ℂ => p.coeff d) h0
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hcoeff
      have hsingle : (∑ x ∈ (DirectSum.decompose P1Gr f).support,
          (p1Eval c₀ c₁ ((DirectSum.decompose P1Gr f x : P1Gr x) : MvPolynomial (Fin 2) ℂ)).coeff d) =
          (MvPolynomial.aeval ![c₀, c₁]) ((DirectSum.decompose P1Gr f d : P1Gr d) : MvPolynomial (Fin 2) ℂ) := by
        rw [Finset.sum_eq_single d]
        · rw [hhom d _ (Subtype.prop _), Polynomial.coeff_C_mul_X_pow, if_pos rfl]
        · intro b _ hbd
          rw [hhom b _ (Subtype.prop _), Polynomial.coeff_C_mul_X_pow, if_neg hbd.symm]
        · intro hd'
          have hz : ((DirectSum.decompose P1Gr f d : P1Gr d) : MvPolynomial (Fin 2) ℂ) = 0 := by
            rw [DFinsupp.notMem_support_iff.mp hd']; rfl
          simp [hz]
      rw [hsingle] at hcoeff; simp [hcoeff]
  }, RingHom.ker_isPrime _, fun hirr => by
    rcases hc with h0 | h1
    · have hm : MvPolynomial.X (0 : Fin 2) ∈ RingHom.ker (p1Eval c₀ c₁).toRingHom :=
        hirr (by
          change (DirectSum.decompose P1Gr (MvPolynomial.X 0) 0 : MvPolynomial (Fin 2) ℂ) = 0
          rw [DirectSum.decompose_of_mem_ne P1Gr (p1_X_mem 0) one_ne_zero])
      have : p1Eval c₀ c₁ (MvPolynomial.X 0) = 0 := hm
      simp only [p1Eval, MvPolynomial.aeval_X, Matrix.cons_val_zero] at this
      exact h0 (by simpa using congrArg (fun p => p.coeff 1) this)
    · have hm : MvPolynomial.X (1 : Fin 2) ∈ RingHom.ker (p1Eval c₀ c₁).toRingHom :=
        hirr (by
          change (DirectSum.decompose P1Gr (MvPolynomial.X 1) 0 : MvPolynomial (Fin 2) ℂ) = 0
          rw [DirectSum.decompose_of_mem_ne P1Gr (p1_X_mem 1) one_ne_zero])
      have : p1Eval c₀ c₁ (MvPolynomial.X 1) = 0 := hm
      simp only [p1Eval, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_fin_one] at this
      exact h1 (by simpa using congrArg (fun p => p.coeff 1) this)⟩

lemma p1Gr_zero_bijective (n : ℕ) :
    Function.Bijective (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ 0)) := by
  refine ⟨fun a b h => by
      have := congrArg (fun z => MvPolynomial.constantCoeff z.1) h
      simpa using this,
    fun ⟨f, hf⟩ => ⟨MvPolynomial.constantCoeff f, Subtype.ext ?_⟩⟩
  change MvPolynomial.C (MvPolynomial.constantCoeff f) = f
  conv_rhs => rw [f.as_sum]
  have hsub : f.support ⊆ {0} := fun s hs => by
    have := hf (MvPolynomial.mem_support_iff.mp hs)
    rw [Finset.mem_singleton]; ext i
    have hsum : ∑ j ∈ s.support, s j = 0 := by simpa [Finsupp.weight_apply, Finsupp.sum] using this
    change s i = 0; by_contra hi; exact hi ((Finset.sum_eq_zero_iff.mp hsum) i (Finsupp.mem_support_iff.mpr hi))
  by_cases h0 : (0 : Fin (n + 1) →₀ ℕ) ∈ f.support
  · rw [Finset.sum_eq_single 0 (fun b hb hb0 => absurd (Finset.mem_singleton.mp (hsub hb)) hb0)
      (fun h => absurd h0 h)]
    simp [MvPolynomial.constantCoeff_eq]
  · rw [Finset.sum_eq_zero fun s hs => absurd (Finset.mem_singleton.mp (hsub hs) ▸ hs) h0]
    have hz : f.coeff 0 = 0 := MvPolynomial.notMem_support_iff.mp h0
    simp [MvPolynomial.constantCoeff_eq, hz]

lemma p1_not_isAffine : ¬ IsAffine P1 := by
  let _ : GradedRing P1Gr := MvPolynomial.gradedAlgebra
  intro hAff
  have : IsIntegral P1 :=
    isIntegral_proj_of_domain P1Gr (MvPolynomial.X 0) (p1_X_mem 0) (MvPolynomial.X_ne_zero 0)
  let _ : IsScalarTower ℂ (P1Gr 0) (MvPolynomial (Fin 2) ℂ) :=
    ⟨fun r a b => show (r • a.1) * b = r • (a.1 * b) from smul_mul_assoc r a.1 b⟩
  have : Algebra.FiniteType ℂ (MvPolynomial (Fin 2) ℂ) := inferInstance
  have : Algebra.FiniteType (P1Gr 0) (MvPolynomial (Fin 2) ℂ) :=
    Algebra.FiniteType.of_restrictScalars_finiteType ℂ _ _
  have : IsIso (CommRingCat.ofHom (algebraMap ℂ (P1Gr 0))) :=
    (ConcreteCategory.isIso_iff_bijective (CommRingCat.ofHom (algebraMap ℂ (P1Gr 0)))).mpr
      (p1Gr_zero_bijective 1)
  have : IsProper (projSpaceToSpec ℂ 1) := by dsimp [projSpaceToSpec]; infer_instance
  have hf : IsField Γ(P1, ⊤) := isField_of_universallyClosed ℂ (projSpaceToSpec ℂ 1)
  let _ : Field Γ(P1, ⊤) := hf.toField
  have : Subsingleton P1 := ⟨fun a b => by
    have h : P1.isoSpec.hom a = P1.isoSpec.hom b := PrimeSpectrum.ext (by
      have := (P1.isoSpec.hom a).isPrime; have := (P1.isoSpec.hom b).isPrime
      have hbot : ∀ I : Ideal Γ(P1, ⊤), I.IsPrime → I = ⊥ := fun I hI =>
        (Ideal.eq_bot_or_top I).resolve_right hI.ne_top
      exact (hbot _ (P1.isoSpec.hom a).isPrime).trans (hbot _ (P1.isoSpec.hom b).isPrime).symm)
    simpa using congrArg P1.isoSpec.inv h⟩
  have hneq : p1Point 1 0 (Or.inl one_ne_zero) ≠ p1Point 0 1 (Or.inr one_ne_zero) := by
    intro heq
    have hm : MvPolynomial.X (1 : Fin 2) ∈
        (p1Point 1 0 (Or.inl one_ne_zero)).asHomogeneousIdeal.toIdeal := by
      show p1Eval 1 0 (MvPolynomial.X 1) = 0; simp [p1Eval]
    rw [heq] at hm
    have hm' : p1Eval 0 1 (MvPolynomial.X (1 : Fin 2)) = 0 := hm
    have hc1 := congrArg (fun p : Polynomial ℂ => p.coeff 1) hm'
    simp [p1Eval] at hc1
  exact hneq (Subsingleton.elim _ _)

lemma not_range_subset_of_affineOpen {Y : Scheme.{0}} (ι : P1 ⟶ Y) [IsClosedImmersion ι]
    (Ws : Y.Opens) (hWs : IsAffineOpen Ws) :
    ¬ Set.range ι ⊆ (Ws : Set Y) := by
  intro hsub
  have hle : (⊤ : P1.Opens) ≤ ι ⁻¹ᵁ Ws := fun _ _ => hsub ⟨_, rfl⟩
  let j : P1 ⟶ Ws := P1.topIso.inv ≫ ι.resLE Ws ⊤ hle
  have hj : j ≫ Ws.ι = ι := by simp [j]
  have : IsClosedImmersion (j ≫ Ws.ι) := by rw [hj]; infer_instance
  have : IsClosedImmersion j := IsClosedImmersion.of_comp j Ws.ι
  have : IsAffine Ws := hWs
  exact p1_not_isAffine (isAffine_of_isAffineHom j)

/-! ### Section 2: General Lattice-Polytope `Proj` and Cone Monoid Algebra Engine -/

abbrev Vec := Fin 3 → ℤ

def dot (m v : Vec) : ℤ := m 0 * v 0 + m 1 * v 1 + m 2 * v 2

lemma dot_add_left (m₁ m₂ v : Vec) : dot (m₁ + m₂) v = dot m₁ v + dot m₂ v := by
  simp [dot]; ring

lemma dot_sub_left (m₁ m₂ v : Vec) : dot (m₁ - m₂) v = dot m₁ v - dot m₂ v := by
  simp [dot]; ring

lemma dot_add_right (m v₁ v₂ : Vec) : dot m (v₁ + v₂) = dot m v₁ + dot m v₂ := by
  simp [dot]; ring

lemma dot_smul_left (c : ℤ) (m v : Vec) : dot (c • m) v = c * dot m v := by
  simp [dot]; ring

lemma dot_nsmul_left (n : ℕ) (m v : Vec) : dot (n • m) v = (n : ℤ) * dot m v := by
  simp [dot]; ring

lemma dot_zero_left (v : Vec) : dot 0 v = 0 := by simp [dot]

abbrev Laur := AddMonoidAlgebra ℂ Vec
abbrev Amb := AddMonoidAlgebra ℂ (ℕ × Vec)

noncomputable def ambGen (m : Vec) : Amb := AddMonoidAlgebra.single (1, m) 1

noncomputable def PolyAlg (L : Finset Vec) : Subalgebra ℂ Amb :=
  Algebra.adjoin ℂ (ambGen '' (L : Set Vec))

noncomputable def polyGen {L : Finset Vec} (m : Vec) (hm : m ∈ L) : PolyAlg L :=
  ⟨ambGen m, Algebra.subset_adjoin ⟨m, hm, rfl⟩⟩

noncomputable def ambSlice (d : ℕ) : Amb →ₗ[ℂ] Amb where
  toFun f := f.coeff.sum fun p c => if p.1 = d then AddMonoidAlgebra.single p c else 0
  map_add' a b := by
    change (a.coeff + b.coeff).sum _ = a.coeff.sum _ + b.coeff.sum _
    exact Finsupp.sum_add_index' (fun _ => by split_ifs <;> simp)
      (fun _ _ _ => by split_ifs <;> simp [AddMonoidAlgebra.single_add])
  map_smul' r f := by
    change (r • f.coeff).sum _ = r • f.coeff.sum _
    rw [Finsupp.sum_smul_index' (fun _ => by split_ifs <;> simp), Finsupp.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp only; split_ifs <;> simp

lemma ambSlice_coeff (d : ℕ) (f : Amb) (p : ℕ × Vec) :
    (ambSlice d f).coeff p = if p.1 = d then f.coeff p else 0 := by
  change (f.coeff.sum (fun q c => if q.1 = d then AddMonoidAlgebra.single q c else (0 : Amb))).coeff p = _
  dsimp [Finsupp.sum]
  have happ : ∀ (S : Finset (ℕ × Vec)) (g : ℕ × Vec → Amb), (∑ q ∈ S, g q).coeff p = ∑ q ∈ S, (g q).coeff p :=
    fun S g => Finset.induction_on S rfl fun a s has ih => by
      rw [Finset.sum_insert has, Finset.sum_insert has, ← ih]; rfl
  rw [happ]
  by_cases hp : p ∈ f.coeff.support
  · rw [Finset.sum_eq_single p]
    · split_ifs <;> simp
    · intro q _ hqp; split_ifs; · exact Finsupp.single_eq_of_ne (Ne.symm hqp)
      · rfl
    · intro h; exact absurd hp h
  · have hfp : f.coeff p = 0 := Finsupp.notMem_support_iff.mp hp
    rw [hfp, ite_self, Finset.sum_eq_zero]
    intro q hq
    have hqp : q ≠ p := fun h => hp (h ▸ hq)
    split_ifs; · exact Finsupp.single_eq_of_ne (Ne.symm hqp)
    · rfl

lemma ambSlice_support_deg (d : ℕ) (f : Amb) {p : ℕ × Vec} (hp : p ∈ (ambSlice d f).coeff.support) :
    p.1 = d := by
  have hne : (ambSlice d f).coeff p ≠ 0 := Finsupp.mem_support_iff.mp hp
  rw [ambSlice_coeff] at hne
  by_contra h; rw [if_neg h] at hne; exact hne rfl

lemma ambSlice_eq_self_of_deg {d : ℕ} {f : Amb} (hf : ∀ p ∈ f.coeff.support, p.1 = d) :
    ambSlice d f = f := by
  ext p; rw [ambSlice_coeff]
  split_ifs with h
  · rfl
  · symm; by_contra hne; exact h (hf p (Finsupp.mem_support_iff.mpr hne))

lemma ambSlice_eq_zero_of_deg {d e : ℕ} {f : Amb} (hf : ∀ p ∈ f.coeff.support, p.1 = e) (hde : e ≠ d) :
    ambSlice d f = 0 := by
  ext p; rw [ambSlice_coeff]
  split_ifs with h
  · by_contra hne; exact hde ((hf p (Finsupp.mem_support_iff.mpr hne)).symm.trans h)
  · rfl

lemma amb_eq_sum_ambSlice (f : Amb) (S : Finset ℕ) (hS : ∀ p ∈ f.coeff.support, p.1 ∈ S) :
    f = ∑ d ∈ S, ambSlice d f := by
  ext p
  have happ : ∀ (T : Finset ℕ), (∑ d ∈ T, ambSlice d f).coeff p = ∑ d ∈ T, (ambSlice d f).coeff p :=
    fun T => Finset.induction_on T rfl fun a s has ih => by
      rw [Finset.sum_insert has, Finset.sum_insert has, ← ih]; rfl
  rw [happ]; simp_rw [ambSlice_coeff]
  by_cases hp : p ∈ f.coeff.support
  · rw [Finset.sum_eq_single p.1 (fun d _ hd => if_neg hd.symm)
      (fun h => absurd (hS p hp) h), if_pos rfl]
  · rw [Finsupp.notMem_support_iff.mp hp, Finset.sum_eq_zero fun _ _ => ite_self 0]

lemma ambSlice_mul_eq (d : ℕ) (a b : Amb) :
    ambSlice d (a * b) = ∑ ij ∈ Finset.antidiagonal d, ambSlice ij.1 a * ambSlice ij.2 b := by
  let N := d + a.coeff.support.sup Prod.fst + b.coeff.support.sup Prod.fst + 1
  have ha := amb_eq_sum_ambSlice a (Finset.range N) fun p hp =>
    Finset.mem_range.mpr (by have := Finset.le_sup (f := Prod.fst) hp; omega)
  have hb := amb_eq_sum_ambSlice b (Finset.range N) fun p hp =>
    Finset.mem_range.mpr (by have := Finset.le_sup (f := Prod.fst) hp; omega)
  conv_lhs => rw [ha, hb, Finset.sum_mul]
  simp_rw [Finset.mul_sum, map_sum]
  rw [← Finset.sum_product']
  have hsl : ∀ i j : ℕ, ambSlice d (ambSlice i a * ambSlice j b) =
      if i + j = d then ambSlice i a * ambSlice j b else 0 := fun i j => by
    have hs : ∀ p ∈ (ambSlice i a * ambSlice j b).coeff.support, p.1 = i + j := fun p hp => by
      rcases Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset _ _ hp) with ⟨p₁, h₁, p₂, h₂, rfl⟩
      exact congrArg₂ (· + ·) (ambSlice_support_deg i a h₁) (ambSlice_support_deg j b h₂)
    split_ifs with hij
    · exact ambSlice_eq_self_of_deg fun p hp => hij ▸ hs p hp
    · exact ambSlice_eq_zero_of_deg hs hij
  simp_rw [hsl]
  symm
  refine ((Finset.sum_subset (s₁ := Finset.antidiagonal d)
    (s₂ := Finset.range N ×ˢ Finset.range N)
    (f := fun ij : ℕ × ℕ => if ij.1 + ij.2 = d then ambSlice ij.1 a * ambSlice ij.2 b else 0)
    (fun ij hij => by
      have := Finset.mem_antidiagonal.mp hij
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]; omega)
    (fun ij _ hn => if_neg (fun h => hn (Finset.mem_antidiagonal.mpr h)))).symm.trans
    (Finset.sum_congr rfl fun ij hij => if_pos (Finset.mem_antidiagonal.mp hij))).symm

lemma ambSlice_mem_polyAlg_and_span (L : Finset Vec) (z : Amb) (hz : z ∈ PolyAlg L) :
    ∀ d : ℕ, ∃ h : ambSlice d z ∈ PolyAlg L,
      (⟨ambSlice d z, h⟩ : PolyAlg L) ∈ Submodule.span ℂ
        {y : PolyAlg L | ∃ f : Fin d → Vec, (∀ i, f i ∈ L) ∧
          y.1 = AddMonoidAlgebra.single (d, ∑ i, f i) 1} := by
  refine Algebra.adjoin_induction (fun a ha d => ?_) (fun c d => ?_)
    (fun a b _ _ ha hb d => ?_) (fun a b _ _ ha hb d => ?_) hz
  · rcases ha with ⟨m, hm, rfl⟩
    have hdeg : ∀ p ∈ (ambGen m).coeff.support, p.1 = 1 := fun p hp => by
      have : p = (1, m) := Finset.mem_singleton.mp (Finsupp.support_single_subset (hp))
      rw [this]
    by_cases hd : 1 = d
    · subst hd
      rw [ambSlice_eq_self_of_deg hdeg]
      exact ⟨Algebra.subset_adjoin ⟨m, hm, rfl⟩,
        Submodule.subset_span ⟨fun _ => m, fun _ => hm, by simp [ambGen]⟩⟩
    · rw [ambSlice_eq_zero_of_deg hdeg hd]
      exact ⟨(PolyAlg L).zero_mem, Submodule.zero_mem _⟩
  · have hdeg : ∀ p ∈ (algebraMap ℂ Amb c).coeff.support, p.1 = 0 := fun p hp => by
      have : p = 0 := by
        by_contra hne
        exact (Finsupp.mem_support_iff.mp hp) (Finsupp.single_eq_of_ne hne)
      rw [this]; rfl
    by_cases hd : 0 = d
    · subst hd
      rw [ambSlice_eq_self_of_deg hdeg]
      refine ⟨(PolyAlg L).algebraMap_mem c, ?_⟩
      have hsc : (⟨algebraMap ℂ Amb c, (PolyAlg L).algebraMap_mem c⟩ : PolyAlg L) = c • 1 :=
        Algebra.algebraMap_eq_smul_one c
      rw [hsc]
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨Fin.elim0, fun i => i.elim0, by
        simp [AddMonoidAlgebra.one_def]; rfl⟩)
    · rw [ambSlice_eq_zero_of_deg hdeg hd]
      exact ⟨(PolyAlg L).zero_mem, Submodule.zero_mem _⟩
  · obtain ⟨h1, s1⟩ := ha d
    obtain ⟨h2, s2⟩ := hb d
    refine ⟨by rw [map_add]; exact (PolyAlg L).add_mem h1 h2, ?_⟩
    convert Submodule.add_mem _ s1 s2 using 1
    apply Subtype.ext; exact map_add (ambSlice d) a b
  · have hmem : ambSlice d (a * b) ∈ PolyAlg L := by
      rw [ambSlice_mul_eq]
      exact (PolyAlg L).sum_mem fun ij _ =>
        (PolyAlg L).mul_mem (ha ij.1).1 (hb ij.2).1
    refine ⟨hmem, ?_⟩
    have heq : (⟨ambSlice d (a * b), hmem⟩ : PolyAlg L) =
        ∑ ij ∈ Finset.antidiagonal d,
          (⟨ambSlice ij.1 a, (ha ij.1).1⟩ : PolyAlg L) * ⟨ambSlice ij.2 b, (hb ij.2).1⟩ := by
      apply Subtype.ext
      simpa using ambSlice_mul_eq d a b
    rw [heq]
    refine Submodule.sum_mem _ fun ⟨i, j⟩ hij => ?_
    have hijd : i + j = d := Finset.mem_antidiagonal.mp hij
    subst hijd
    refine Submodule.span_induction (fun u hu => ?_) (by simp)
      (fun _ _ _ _ h1 h2 => by rw [add_mul]; exact Submodule.add_mem _ h1 h2)
      (fun r _ _ h => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ r h) (ha i).2
    refine Submodule.span_induction (fun v hv => ?_) (by simp)
      (fun _ _ _ _ h1 h2 => by rw [mul_add]; exact Submodule.add_mem _ h1 h2)
      (fun r _ _ h => by rw [mul_smul_comm]; exact Submodule.smul_mem _ r h) (hb j).2
    rcases hu with ⟨fi, hfi, hxi⟩
    rcases hv with ⟨fj, hfj, hyj⟩
    refine Submodule.subset_span ⟨Fin.addCases (motive := fun _ => Vec) fi fj,
      fun k => Fin.addCases (motive := fun k => Fin.addCases (motive := fun _ => Vec) fi fj k ∈ L)
        (fun a => by simpa using hfi a) (fun b => by simpa using hfj b) k, ?_⟩
    show (u * v).1 = _; rw [Submonoid.coe_mul, hxi, hyj, AddMonoidAlgebra.single_mul_single, mul_one]
    congr 1; refine Prod.ext rfl ?_
    rw [Fin.sum_univ_add]; simp [Fin.addCases_left, Fin.addCases_right]

lemma ambSlice_mem_polyAlg (L : Finset Vec) (x : PolyAlg L) (d : ℕ) :
    ambSlice d x.1 ∈ PolyAlg L :=
  (ambSlice_mem_polyAlg_and_span L x.1 x.2 d).1

noncomputable def PolyGr (L : Finset Vec) (d : ℕ) : Submodule ℂ (PolyAlg L) where
  carrier := {x | ∀ p ∈ x.1.coeff.support, p.1 = d}
  add_mem' {a b} ha hb p hp := by
    rcases Finset.mem_union.mp (Finsupp.support_add hp) with h | h
    · exact ha p h
    · exact hb p h
  zero_mem' p hp := by simp at hp
  smul_mem' _ _ ha p hp := ha p (Finsupp.support_smul hp)

lemma polyAlg_mem_homog (L : Finset Vec) (d : ℕ) (x : PolyAlg L) (hx : x ∈ PolyGr L d) :
    x ∈ Submodule.span ℂ
      {y : PolyAlg L | ∃ f : Fin d → Vec, (∀ i, f i ∈ L) ∧
        y.1 = AddMonoidAlgebra.single (d, ∑ i, f i) 1} := by
  obtain ⟨hm, hs⟩ := ambSlice_mem_polyAlg_and_span L x.1 x.2 d
  have heq : (⟨ambSlice d x.1, hm⟩ : PolyAlg L) = x :=
    Subtype.ext (ambSlice_eq_self_of_deg hx)
  rwa [heq] at hs

noncomputable instance polyGraded (L : Finset Vec) : GradedAlgebra (PolyGr L) where
  one_mem p hp := by
    have : p = 0 := Finset.mem_singleton.mp (Finsupp.support_single_subset hp)
    rw [this]; rfl
  mul_mem {_ _ _ _} ha hb p hp := by
    rcases Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset _ _ hp) with ⟨p₁, h₁, p₂, h₂, rfl⟩
    exact congrArg₂ (· + ·) (ha p₁ h₁) (hb p₂ h₂)
  decompose' x := DFinsupp.mk (x.1.coeff.support.image Prod.fst) fun d =>
    ⟨⟨ambSlice d.1 x.1, ambSlice_mem_polyAlg L x d.1⟩,
      fun _ hp => ambSlice_support_deg d.1 x.1 hp⟩
  left_inv x := by
    apply Subtype.ext
    let g : Π₀ d : ℕ, PolyGr L d := DFinsupp.mk (x.1.coeff.support.image Prod.fst) fun d =>
      ⟨⟨ambSlice d.1 x.1, ambSlice_mem_polyAlg L x d.1⟩,
        fun _ hp => ambSlice_support_deg d.1 x.1 hp⟩
    have hg : (DirectSum.coeAddMonoidHom (PolyGr L) g).1 = ∑ d ∈ g.support, (g d).1.1 := by
      rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum]
      change (PolyAlg L).subtype (∑ k ∈ _, _) = _; rw [map_sum]; rfl
    change (DirectSum.coeAddMonoidHom (PolyGr L) g).1 = x.1
    rw [hg]
    have hss : ∑ d ∈ g.support, (g d).1.1 =
        ∑ d ∈ x.1.coeff.support.image Prod.fst, ambSlice d x.1 := by
      rw [Finset.sum_subset DFinsupp.support_mk_subset fun d _ hnot => by
        rw [DFinsupp.notMem_support_iff.mp hnot]; rfl]
      exact Finset.sum_congr rfl fun d hd => by simp [g, DFinsupp.mk_apply, hd]
    rw [hss]
    exact (amb_eq_sum_ambSlice x.1 _ fun p hp => Finset.mem_image_of_mem Prod.fst hp).symm
  right_inv y := by
    refine DFinsupp.ext fun d => Subtype.ext (Subtype.ext ?_)
    set s : PolyAlg L := DirectSum.coeAddMonoidHom (PolyGr L) y
    have hs : s.1 = ∑ k ∈ y.support, (y k).1.1 := by
      change (DirectSum.coeAddMonoidHom (PolyGr L) y).1 = _
      rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum]
      change (PolyAlg L).subtype (∑ k ∈ _, _) = _; rw [map_sum]; rfl
    have hsl : ambSlice d s.1 = (y d).1.1 := by
      rw [hs, map_sum]
      by_cases hd : d ∈ y.support
      · rw [Finset.sum_eq_single d (fun k _ hkd => ambSlice_eq_zero_of_deg (y k).2 hkd)
          (fun h => absurd hd h)]
        exact ambSlice_eq_self_of_deg (y d).2
      · rw [DFinsupp.notMem_support_iff.mp hd, Finset.sum_eq_zero fun k hk =>
          ambSlice_eq_zero_of_deg (y k).2 (fun h : k = d => hd (h ▸ hk))]; rfl
    simp only [DFinsupp.mk_apply]
    split_ifs with h
    · exact hsl
    · rw [← hsl]; symm; by_contra hne
      have hne' : (ambSlice d s.1).coeff ≠ 0 := fun h0 => hne (by ext q; simp [h0])
      obtain ⟨p, hp⟩ := Finsupp.support_nonempty_iff.mpr hne'
      have hpd := ambSlice_support_deg d s.1 hp
      refine h (Finset.mem_image.mpr ⟨p, Finsupp.mem_support_iff.mpr fun h0 => ?_, hpd⟩)
      exact Finsupp.mem_support_iff.mp hp (by rw [ambSlice_coeff, if_pos hpd, h0])

lemma polyGen_mem {L : Finset Vec} (m : Vec) (hm : m ∈ L) : polyGen m hm ∈ PolyGr L 1 := by
  intro p hp
  have : p = (1, m) := Finset.mem_singleton.mp (Finsupp.support_single_subset (hp))
  rw [this]

lemma polyGen_pow_val {L : Finset Vec} (m₀ : Vec) (hm₀ : m₀ ∈ L) (n : ℕ) :
    ((polyGen m₀ hm₀) ^ n).1 = AddMonoidAlgebra.single (n, n • m₀) 1 := by
  induction n with
  | zero => simp [AddMonoidAlgebra.one_def]; rfl
  | succ k ih =>
    rw [pow_succ, Submonoid.coe_mul, ih]
    change _ * AddMonoidAlgebra.single (1, m₀) 1 = _
    rw [AddMonoidAlgebra.single_mul_single, one_mul, succ_nsmul]; rfl

lemma polyGr_zero_bijective (L : Finset Vec) :
    Function.Bijective (algebraMap ℂ (PolyGr L 0)) := by
  refine ⟨fun a b h => by
      have := congrArg (fun z : PolyGr L 0 => z.1.1.coeff (0, 0)) h
      have h' : (AddMonoidAlgebra.single (0 : ℕ × Vec) a).coeff 0 = (AddMonoidAlgebra.single (0 : ℕ × Vec) b).coeff 0 := this
      simpa using h',
    fun ⟨x, hx⟩ => by
    have hsp := polyAlg_mem_homog L 0 x hx
    have hex : ∃ c : ℂ, x = algebraMap ℂ (PolyAlg L) c :=
      Submodule.span_induction
        (fun y ⟨_, _, hy⟩ => ⟨1, Subtype.ext (by
          rw [hy, map_one]; simp [AddMonoidAlgebra.one_def]; rfl)⟩)
        ⟨0, (map_zero _).symm⟩
        (fun _ _ _ _ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ => ⟨c₁ + c₂, by rw [map_add, h₁, h₂]⟩)
        (fun r _ _ ⟨c, h⟩ => ⟨r * c, by rw [h, Algebra.smul_def, ← map_mul]⟩) hsp
    rcases hex with ⟨c, rfl⟩
    exact ⟨c, Subtype.ext rfl⟩⟩

instance polyAlg_finiteType (L : Finset Vec) : Algebra.FiniteType ℂ (PolyAlg L) := by
  refine ⟨L.attach.image (fun m => polyGen m.1 m.2), top_unique fun x _ => ?_⟩
  let A₀ : Subalgebra ℂ (PolyAlg L) :=
    Algebra.adjoin ℂ (L.attach.image (fun m => polyGen m.1 m.2) : Set (PolyAlg L))
  let B₀ : Subalgebra ℂ Amb := A₀.map (PolyAlg L).val
  have hle : PolyAlg L ≤ B₀ := Algebra.adjoin_le fun a ha => by
    rcases ha with ⟨m, hm, rfl⟩
    exact ⟨polyGen m hm, Algebra.subset_adjoin (Finset.mem_coe.mpr
      (Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨m, hm⟩))), rfl⟩
  rcases hle x.2 with ⟨y, hy, hyx⟩
  exact (show y = x from Subtype.ext hyx) ▸ hy

noncomputable abbrev PolyScheme (L : Finset Vec) : Scheme.{0} := Proj (PolyGr L)

noncomputable def polyToSpec (L : Finset Vec) : PolyScheme L ⟶ Spec (.of ℂ) :=
  Proj.toSpecZero (PolyGr L) ≫
    Spec.map (CommRingCat.ofHom (algebraMap ℂ (PolyGr L 0)))

instance polyToSpec_isProper (L : Finset Vec) : IsProper (polyToSpec L) := by
  let g0 : CommRingCat.of ℂ ⟶ CommRingCat.of (PolyGr L 0) :=
    CommRingCat.ofHom (algebraMap ℂ (PolyGr L 0))
  have : IsIso g0 := (ConcreteCategory.isIso_iff_bijective g0).mpr (polyGr_zero_bijective L)
  have : IsScalarTower ℂ (PolyGr L 0) (PolyAlg L) :=
    ⟨fun r a b => Subtype.ext (smul_mul_assoc r a.1.1 b.1)⟩
  have : Algebra.FiniteType ℂ (PolyAlg L) := inferInstance
  have : Algebra.FiniteType (PolyGr L 0) (PolyAlg L) :=
    Algebra.FiniteType.of_restrictScalars_finiteType ℂ _ _
  change IsProper (Proj.toSpecZero (PolyGr L) ≫ Spec.map g0); infer_instance

lemma polyScheme_isIntegral (L : Finset Vec) (m₀ : Vec) (hm₀ : m₀ ∈ L) :
    IsIntegral (PolyScheme L) :=
  isIntegral_proj_of_domain (PolyGr L) (polyGen m₀ hm₀) (polyGen_mem m₀ hm₀) fun h => by
    have h0 := congrArg (fun z : PolyAlg L => z.1.coeff (1, m₀)) h
    simp [polyGen, ambGen] at h0

lemma polyScheme_closedImmersion_proj (L : Finset Vec) (hL : L.Nonempty) :
    ∃ (n : ℕ) (i : PolyScheme L ⟶
        @Proj _ _ _ _ _ (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
          MvPolynomial.gradedAlgebra),
      IsClosedImmersion i ∧ i ≫ projSpaceToSpec ℂ n = polyToSpec L := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr hL).ne'
  let e : Fin (k + 1) ≃ L := (Fintype.equivFinOfCardEq (by simp [hk])).symm
  let 𝒜M := MvPolynomial.homogeneousSubmodule (Fin (k + 1)) ℂ
  let _ : GradedRing 𝒜M := MvPolynomial.gradedAlgebra
  let φ₀ : MvPolynomial (Fin (k + 1)) ℂ →ₐ[ℂ] PolyAlg L :=
    MvPolynomial.aeval (fun i => polyGen (e i).1 (e i).2)
  let φ : 𝒜M →+*ᵍ PolyGr L :=
    { toRingHom := φ₀.toRingHom
      map_mem := fun {d f} hf => by
        rw [f.as_sum, map_sum]
        refine Submodule.sum_mem (PolyGr L d) fun s hs => ?_
        have hsd : (s.sum fun _ c => c) = d := by simpa [Finsupp.weight_apply, Finsupp.sum] using hf (MvPolynomial.mem_support_iff.mp hs)
        change φ₀ (MvPolynomial.monomial s (f.coeff s)) ∈ PolyGr L d
        rw [MvPolynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
        refine Submodule.smul_mem _ _ ?_
        rw [← hsd, Finsupp.prod, Finsupp.sum]
        have hm : ∀ T : Finset (Fin (k + 1)),
            (∏ i ∈ T, polyGen (e i).1 (e i).2 ^ s i) ∈ PolyGr L (∑ i ∈ T, s i) := fun T =>
          Finset.induction_on T (SetLike.GradedOne.one_mem) fun a t hat ih => by
            rw [Finset.prod_insert hat, Finset.sum_insert hat]
            exact SetLike.GradedMul.mul_mem
              (by simpa using SetLike.pow_mem_graded (s a) (polyGen_mem (e a).1 (e a).2)) ih
        exact hm s.support }
  have hsurj : ∀ d : ℕ, ∀ b ∈ PolyGr L d, ∃ a ∈ 𝒜M d, φ a = b := by
    intro d b hb
    refine Submodule.span_induction (fun y hy => ?_) ⟨0, Submodule.zero_mem _, map_zero _⟩
      (fun _ _ _ _ ⟨a₁, ha₁, h₁⟩ ⟨a₂, ha₂, h₂⟩ =>
        ⟨a₁ + a₂, Submodule.add_mem _ ha₁ ha₂, by rw [map_add, h₁, h₂]⟩)
      (fun c _ _ ⟨a, ha, h⟩ =>
        ⟨c • a, Submodule.smul_mem _ c ha, by change φ₀ (c • a) = c • _; rw [map_smul]; exact congrArg (c • ·) h⟩)
      (polyAlg_mem_homog L d b hb)
    rcases hy with ⟨fn, hfn, hy1⟩
    refine ⟨∏ j : Fin d, MvPolynomial.X (e.symm ⟨fn j, hfn j⟩), ?_, ?_⟩
    · change MvPolynomial.IsHomogeneous _ d
      have hm : ∀ (T : Finset (Fin d)),
          (∏ j ∈ T, MvPolynomial.X (e.symm ⟨fn j, hfn j⟩)) ∈ 𝒜M T.card := fun T =>
        Finset.induction_on T SetLike.GradedOne.one_mem fun a s has ih => by
          rw [Finset.prod_insert has, Finset.card_insert_of_notMem has]
          have h1 : MvPolynomial.X (e.symm ⟨fn a, hfn a⟩) *
              ∏ j ∈ s, MvPolynomial.X (e.symm ⟨fn j, hfn j⟩) ∈ 𝒜M (1 + s.card) :=
            SetLike.GradedMul.mul_mem (MvPolynomial.isHomogeneous_X ℂ _) ih
          exact (add_comm 1 s.card) ▸ h1
      have hmd := hm Finset.univ
      rw [Finset.card_univ, Fintype.card_fin] at hmd
      exact hmd
    · apply Subtype.ext
      change (φ₀ (∏ j : Fin d, MvPolynomial.X (e.symm ⟨fn j, hfn j⟩))).1 = _
      rw [hy1, map_prod]
      have hpr : ∀ S : Finset (Fin d),
          (∏ j ∈ S, polyGen (fn j) (hfn j)).1 =
            AddMonoidAlgebra.single (S.card, ∑ j ∈ S, fn j) 1 := fun S =>
        Finset.induction_on S (by simp [AddMonoidAlgebra.one_def]; rfl) fun a s has ih => by
          rw [Finset.prod_insert has, Submonoid.coe_mul, ih, Finset.card_insert_of_notMem has,
            Finset.sum_insert has]
          change AddMonoidAlgebra.single (1, fn a) 1 * _ = _
          rw [AddMonoidAlgebra.single_mul_single, one_mul]
          exact congrArg (fun p => AddMonoidAlgebra.single p 1) (Prod.ext (add_comm 1 s.card) rfl)
      have hmap : ∀ j : Fin d, φ₀ (MvPolynomial.X (e.symm ⟨fn j, hfn j⟩)) = polyGen (fn j) (hfn j) :=
        fun j => by simp [φ₀]
      simp_rw [hmap]
      simpa using hpr Finset.univ
  have hirr := irrelevant_le_map_of_surj φ hsurj
  let ψ₀ : 𝒜M 0 →+* PolyGr L 0 :=
    { toFun := fun x => ⟨φ x.1, φ.map_mem x.2⟩
      map_one' := Subtype.ext (map_one φ)
      map_mul' := fun x y => Subtype.ext (map_mul φ x.1 y.1)
      map_zero' := Subtype.ext (map_zero φ)
      map_add' := fun x y => Subtype.ext (map_add φ x.1 y.1) }
  refine ⟨k, Proj.map φ hirr, isClosedImmersion_proj_map φ hsurj hirr, ?_⟩
  dsimp [projSpaceToSpec, polyToSpec]
  rw [← Category.assoc, proj_map_comp_toSpecZero φ hirr ψ₀ (fun _ => rfl),
    Category.assoc, ← Spec.map_comp]
  congr 2; apply CommRingCat.hom_ext; ext c : 1; exact Subtype.ext (φ₀.commutes c)

/-! ### Cone monoid subalgebra `ConeAlg S ⊆ Laur` and `Away (PolyGr L) (polyGen m₀) ≃+* ConeAlg S` -/

def InDualCone (S : Finset Vec) (m : Vec) : Prop :=
  ∀ v ∈ S, 0 ≤ dot m v

noncomputable def ConeAlg (S : Finset Vec) : Subalgebra ℂ Laur where
  carrier := {f | ∀ m ∈ f.coeff.support, InDualCone S m}
  mul_mem' {_ _} ha hb m hm v hv := by
    rcases Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset _ _ hm) with ⟨m₁, h₁, m₂, h₂, rfl⟩
    rw [dot_add_left]; exact add_nonneg (ha m₁ h₁ v hv) (hb m₂ h₂ v hv)
  one_mem' m hm _ _ := by
    have : m = 0 := Finset.mem_singleton.mp (Finsupp.support_single_subset hm)
    rw [this, dot_zero_left]
  add_mem' {_ _} ha hb m hm v hv := by
    rcases Finset.mem_union.mp (Finsupp.support_add hm) with h | h
    · exact ha m h v hv
    · exact hb m h v hv
  zero_mem' _ hm := by simp at hm
  algebraMap_mem' c m hm _ _ := by
    have : m = 0 := by
      simpa [Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.one_def,
        AddMonoidAlgebra.smul_single'] using Finsupp.support_single_subset hm
    rw [this, dot_zero_left]

noncomputable def coneMon {S : Finset Vec} (m : Vec) (hm : InDualCone S m) : ConeAlg S :=
  ⟨AddMonoidAlgebra.single m 1, fun m' hm' => by
    have : m' = m := Finset.mem_singleton.mp (Finsupp.support_single_subset hm')
    rwa [this]⟩

noncomputable def ambShift (m₀ : Vec) (d : ℕ) (f : Amb) : Laur :=
  f.coeff.sum fun p c => AddMonoidAlgebra.single (p.2 - d • m₀) c

lemma ambShift_zero (m₀ : Vec) (d : ℕ) : ambShift m₀ d 0 = 0 := by
  simp [ambShift]

lemma ambShift_add (m₀ : Vec) (d : ℕ) (f g : Amb) :
    ambShift m₀ d (f + g) = ambShift m₀ d f + ambShift m₀ d g := by
  change (f.coeff + g.coeff).sum _ = f.coeff.sum _ + g.coeff.sum _
  exact Finsupp.sum_add_index' (fun _ => AddMonoidAlgebra.single_zero _)
    (fun _ _ _ => by simp [AddMonoidAlgebra.single_add])

lemma ambShift_single (m₀ : Vec) (d : ℕ) (p : ℕ × Vec) (c : ℂ) :
    ambShift m₀ d (AddMonoidAlgebra.single p c) = AddMonoidAlgebra.single (p.2 - d • m₀) c := by
  unfold ambShift; rw [AddMonoidAlgebra.coeff_single]
  exact Finsupp.sum_single_index (by simp)

lemma ambShift_mul (m₀ : Vec) (d₁ d₂ : ℕ) (f₁ f₂ : Amb) :
    ambShift m₀ (d₁ + d₂) (f₁ * f₂) = ambShift m₀ d₁ f₁ * ambShift m₀ d₂ f₂ := by
  induction f₁ using AddMonoidAlgebra.induction_linear with
  | zero => simp [ambShift_zero]
  | add a b ha hb => rw [add_mul, ambShift_add, ambShift_add, add_mul, ha, hb]
  | single p₁ c₁ =>
    induction f₂ using AddMonoidAlgebra.induction_linear with
    | zero => simp [ambShift_zero]
    | add a b ha hb => rw [mul_add, ambShift_add, ambShift_add, mul_add, ha, hb]
    | single p₂ c₂ =>
      rw [AddMonoidAlgebra.single_mul_single, ambShift_single, ambShift_single, ambShift_single,
        AddMonoidAlgebra.single_mul_single]
      congr 1
      change (p₁.2 + p₂.2) - (d₁ + d₂) • m₀ = (p₁.2 - d₁ • m₀) + (p₂.2 - d₂ • m₀)
      rw [add_nsmul]; abel_nf

lemma ambShift_polyGen_pow {L : Finset Vec} (m₀ : Vec) (hm₀ : m₀ ∈ L) (n : ℕ) :
    ambShift m₀ n ((polyGen m₀ hm₀) ^ n).1 = 1 := by
  rw [polyGen_pow_val, ambShift_single, sub_self]; rfl

lemma ambShift_injective_on_deg (m₀ : Vec) (d : ℕ) {f g : Amb}
    (hf : ∀ p ∈ f.coeff.support, p.1 = d) (hg : ∀ p ∈ g.coeff.support, p.1 = d)
    (heq : ambShift m₀ d f = ambShift m₀ d g) : f = g := by
  have happ : ∀ h : Amb, (∀ p ∈ h.coeff.support, p.1 = d) → ∀ m : Vec,
      (ambShift m₀ d h).coeff (m - d • m₀) = h.coeff (d, m) := fun h hh m => by
    dsimp [ambShift, Finsupp.sum]
    have hs : ∀ (T : Finset (ℕ × Vec)) (F : ℕ × Vec → Laur),
        (∑ q ∈ T, F q).coeff (m - d • m₀) = ∑ q ∈ T, (F q).coeff (m - d • m₀) := fun T F =>
      Finset.induction_on T rfl fun a s has ih => by
        rw [Finset.sum_insert has, Finset.sum_insert has, ← ih]; rfl
    rw [hs]
    by_cases hm : (d, m) ∈ h.coeff.support
    · rw [Finset.sum_eq_single (d, m) (fun p hp hne => by
        have hsub : m - d • m₀ ≠ p.2 - d • m₀ := fun hs' => hne (by
          rcases p with ⟨p1, p2⟩; have hp1 : p1 = d := hh _ hp; subst hp1
          exact congrArg (p1, ·) (sub_left_injective hs'.symm))
        exact Finsupp.single_eq_of_ne hsub) (fun h' => absurd hm h')]
      simp
    · rw [Finsupp.notMem_support_iff.mp hm, Finset.sum_eq_zero fun p hp => by
        have hsub : m - d • m₀ ≠ p.2 - d • m₀ := fun hs' => hm (by
          rcases p with ⟨p1, p2⟩; have hp1 : p1 = d := hh _ hp; subst hp1
          have hp2 : p2 = m := sub_left_injective hs'.symm; subst hp2; exact hp)
        exact Finsupp.single_eq_of_ne hsub]
  ext ⟨k, m⟩
  by_cases hk : k = d
  · subst hk; rw [← happ f hf m, ← happ g hg m, heq]
  · have hfk : f.coeff (k, m) = 0 := by
      by_contra hne; exact hk (hf (k, m) (Finsupp.mem_support_iff.mpr hne))
    have hgk : g.coeff (k, m) = 0 := by
      by_contra hne; exact hk (hg (k, m) (Finsupp.mem_support_iff.mpr hne))
    rw [hfk, hgk]

lemma awayShift_eq_of_eq_mk {L : Finset Vec} (m₀ : Vec) (hm₀ : m₀ ∈ L)
    (z : Away (PolyGr L) (polyGen m₀ hm₀)) (n : ℕ) (a : PolyAlg L)
    (ha : a ∈ PolyGr L (n • 1))
    (hz : z = Away.mk (PolyGr L) (polyGen_mem m₀ hm₀) n a ha) :
    ambShift m₀ z.deg z.num.1 = ambShift m₀ n a.1 := by
  rcases z.den_mem with ⟨k, hk⟩
  have hmem_k : (k, k • m₀) ∈ ((polyGen m₀ hm₀) ^ k).1.coeff.support := by
    rw [polyGen_pow_val]; simp
  have hkdeg : k = z.deg := z.den_mem_deg (k, k • m₀) (hk ▸ hmem_k)
  have hv : z.val = (Away.mk (PolyGr L) (polyGen_mem m₀ hm₀) n a ha).val := congrArg _ hz
  rw [z.eq_num_div_den, Away.val_mk,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hv
  rcases hv with ⟨⟨_, j, rfl⟩, hj⟩
  dsimp at hj; rw [← hk, hkdeg] at hj
  have hpow_ne : (polyGen m₀ hm₀) ^ j ≠ 0 := fun h0 => by
    have := congrArg (fun w : PolyAlg L => w.1.coeff (j, j • m₀)) h0
    rw [polyGen_pow_val] at this; simp at this
  have heq : z.num * (polyGen m₀ hm₀) ^ n = a * (polyGen m₀ hm₀) ^ z.deg :=
    mul_left_cancel₀ hpow_ne (by linear_combination hj)
  have hs := congrArg (fun w : PolyAlg L => ambShift m₀ (z.deg + n) w.1) heq
  change ambShift m₀ (z.deg + n) (z.num.1 * ((polyGen m₀ hm₀) ^ n).1) =
    ambShift m₀ (z.deg + n) (a.1 * ((polyGen m₀ hm₀) ^ z.deg).1) at hs
  rw [ambShift_mul, add_comm z.deg n, ambShift_mul, ambShift_polyGen_pow,
    ambShift_polyGen_pow, mul_one, mul_one] at hs
  exact hs

noncomputable def awayToLaur {L : Finset Vec} (m₀ : Vec) (hm₀ : m₀ ∈ L) :
    Away (PolyGr L) (polyGen m₀ hm₀) →+* Laur where
  toFun z := ambShift m₀ z.deg z.num.1
  map_one' := by
    have h1 : (1 : Away (PolyGr L) (polyGen m₀ hm₀)) = Away.mk (PolyGr L) (polyGen_mem m₀ hm₀) 0 1 (by simpa using SetLike.GradedOne.one_mem) := by
      rw [HomogeneousLocalization.ext_iff_val, Away.val_mk]; rfl
    rw [awayShift_eq_of_eq_mk m₀ hm₀ 1 0 1 (by simpa using SetLike.GradedOne.one_mem) h1]
    change ambShift m₀ 0 (AddMonoidAlgebra.single (0, 0) 1) = 1
    rw [ambShift_single]; simp; rfl
  map_zero' := by
    have h0 : (0 : Away (PolyGr L) (polyGen m₀ hm₀)) = Away.mk (PolyGr L) (polyGen_mem m₀ hm₀) 0 0 (by simp) := by
      rw [HomogeneousLocalization.ext_iff_val, HomogeneousLocalization.val_zero, Away.val_mk]
      exact (Localization.mk_zero _).symm
    rw [awayShift_eq_of_eq_mk m₀ hm₀ 0 0 0 (by simp) h0]; exact ambShift_zero m₀ 0
  map_mul' x y := by
    obtain ⟨nx, ax, hax, rfl⟩ := Away.mk_surjective (PolyGr L) (polyGen_mem m₀ hm₀) x
    obtain ⟨ny, ay, hay, rfl⟩ := Away.mk_surjective (PolyGr L) (polyGen_mem m₀ hm₀) y
    rw [awayShift_eq_of_eq_mk m₀ hm₀ _ nx ax hax rfl,
      awayShift_eq_of_eq_mk m₀ hm₀ _ ny ay hay rfl,
      awayShift_eq_of_eq_mk m₀ hm₀ _ (nx + ny) (ax * ay)
        (by rw [add_smul]; exact SetLike.GradedMul.mul_mem hax hay)
        (away_mk_mul (PolyGr L) (polyGen_mem m₀ hm₀) nx ny ax ay hax hay),
      ← ambShift_mul]; rfl
  map_add' x y := by
    obtain ⟨nx, ax, hax, rfl⟩ := Away.mk_surjective (PolyGr L) (polyGen_mem m₀ hm₀) x
    obtain ⟨ny, ay, hay, rfl⟩ := Away.mk_surjective (PolyGr L) (polyGen_mem m₀ hm₀) y
    have hsum_mem : ax * (polyGen m₀ hm₀) ^ ny + ay * (polyGen m₀ hm₀) ^ nx ∈
        PolyGr L ((nx + ny) • 1) := by
      simp only [nsmul_eq_mul, mul_one] at hax hay ⊢
      refine Submodule.add_mem _ (SetLike.GradedMul.mul_mem hax ?_)
        (add_comm nx ny ▸ SetLike.GradedMul.mul_mem hay ?_)
      · simpa using SetLike.pow_mem_graded ny (polyGen_mem m₀ hm₀)
      · simpa using SetLike.pow_mem_graded nx (polyGen_mem m₀ hm₀)
    have hadd_mk : Away.mk (PolyGr L) (polyGen_mem m₀ hm₀) nx ax hax +
        Away.mk (PolyGr L) (polyGen_mem m₀ hm₀) ny ay hay =
        Away.mk (PolyGr L) (polyGen_mem m₀ hm₀) (nx + ny) _ hsum_mem := by
      rw [HomogeneousLocalization.ext_iff_val]
      rw [HomogeneousLocalization.val_add, Away.val_mk, Away.val_mk, Away.val_mk,
        Localization.add_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨1, by dsimp; rw [pow_add]; ring⟩
    rw [awayShift_eq_of_eq_mk m₀ hm₀ _ nx ax hax rfl,
      awayShift_eq_of_eq_mk m₀ hm₀ _ ny ay hay rfl,
      awayShift_eq_of_eq_mk m₀ hm₀ _ (nx + ny) _ hsum_mem hadd_mk]
    change ambShift m₀ (nx + ny) (ax.1 * ((polyGen m₀ hm₀) ^ ny).1 +
      ay.1 * ((polyGen m₀ hm₀) ^ nx).1) = _
    rw [ambShift_add, ambShift_mul, ambShift_polyGen_pow, mul_one,
      add_comm nx ny, ambShift_mul, ambShift_polyGen_pow, mul_one]

lemma awayToLaur_mk {L : Finset Vec} (m₀ : Vec) (hm₀ : m₀ ∈ L) (n : ℕ)
    (a : PolyAlg L) (ha : a ∈ PolyGr L (n • 1)) :
    awayToLaur m₀ hm₀ (Away.mk (PolyGr L) (polyGen_mem m₀ hm₀) n a ha) =
      ambShift m₀ n a.1 :=
  awayShift_eq_of_eq_mk m₀ hm₀ _ n a ha rfl

lemma awayToLaur_injective {L : Finset Vec} (m₀ : Vec) (hm₀ : m₀ ∈ L) :
    Function.Injective (awayToLaur m₀ hm₀) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (PolyGr L) (polyGen_mem m₀ hm₀) z
  rw [awayToLaur_mk] at hz
  have ha' : a ∈ PolyGr L n := by simpa using ha
  have ha0 : a = 0 := Subtype.ext (ambShift_injective_on_deg m₀ n
    ha' (by simp) (hz.trans (ambShift_zero m₀ n).symm))
  subst ha0; rw [HomogeneousLocalization.ext_iff_val, HomogeneousLocalization.val_zero, Away.val_mk]
  exact Localization.mk_zero _

lemma exists_awayEquivConeAlg {L : Finset Vec} (m₀ : Vec) (hm₀ : m₀ ∈ L)
    (S : Finset Vec)
    (hcone : ∀ m ∈ L, InDualCone S (m - m₀))
    (hgen : ∀ u : Vec, InDualCone S u →
      ∃ (k : ℕ) (fn : Fin k → Vec), (∀ i, m₀ + fn i ∈ L) ∧ u = ∑ i, fn i) :
    ∃ e : Away (PolyGr L) (polyGen m₀ hm₀) ≃+* ConeAlg S,
      ∀ z, (e z).1 = awayToLaur m₀ hm₀ z := by
  have hmem : ∀ z : Away (PolyGr L) (polyGen m₀ hm₀), awayToLaur m₀ hm₀ z ∈ ConeAlg S := by
    intro z
    obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (PolyGr L) (polyGen_mem m₀ hm₀) z
    rw [awayToLaur_mk]
    refine Submodule.span_induction (fun y hy => ?_) (by change ambShift m₀ n 0 ∈ ConeAlg S; rw [ambShift_zero]; exact (ConeAlg S).zero_mem)
      (fun _ _ _ _ h₁ h₂ => by change ambShift m₀ n (_ + _) ∈ _; rw [ambShift_add]; exact (ConeAlg S).add_mem h₁ h₂)
      (fun c x _ hx => by
        have hsm : ambShift m₀ n (c • x).1 = c • ambShift m₀ n x.1 := by
          unfold ambShift
          have hco : ((c • x).1).coeff = c • x.1.coeff := rfl
          rw [hco, Finsupp.sum_smul_index' (fun _ => by simp), Finsupp.smul_sum]
          exact Finset.sum_congr rfl fun _ _ => by simp
        rw [hsm]; exact (ConeAlg S).smul_mem hx c)
      (polyAlg_mem_homog L n a (by simpa using ha))
    rcases hy with ⟨fn, hfn, hy1⟩
    rw [hy1, ambShift_single]
    have hsub : (∑ i : Fin n, fn i) - n • m₀ = ∑ i : Fin n, (fn i - m₀) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin]
    rw [hsub]
    intro u hu v hv
    have : u = ∑ i : Fin n, (fn i - m₀) := Finset.mem_singleton.mp (Finsupp.support_single_subset hu)
    rw [this]
    have hds : ∀ T : Finset (Fin n), 0 ≤ dot (∑ i ∈ T, (fn i - m₀)) v := fun T =>
      Finset.induction_on T (by simp [dot_zero_left]) fun i s his ih => by
        rw [Finset.sum_insert his, dot_add_left]; exact add_nonneg (hcone _ (hfn i) v hv) ih
    exact hds Finset.univ
  refine ⟨RingEquiv.ofBijective (f := ({
      toFun := fun z => ⟨awayToLaur m₀ hm₀ z, hmem z⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y => Subtype.ext (map_mul _ x y)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ x y) } : Away (PolyGr L) (polyGen m₀ hm₀) →+* ConeAlg S))
    ⟨fun _ _ h => awayToLaur_injective m₀ hm₀ (congrArg Subtype.val h), fun ⟨f, hf⟩ => ?_⟩,
    fun _ => rfl⟩
  have hsingle : ∀ u : Vec, InDualCone S u → ∀ c : ℂ,
      ∃ z, awayToLaur m₀ hm₀ z = AddMonoidAlgebra.single u c := by
    intro u hu c
    obtain ⟨k, fn, hfn, rfl⟩ := hgen u hu
    have hprod_mem : (∏ i : Fin k, polyGen (m₀ + fn i) (hfn i)) ∈ PolyGr L (k • 1) := by
      have hm : ∀ T : Finset (Fin k),
          (∏ i ∈ T, polyGen (m₀ + fn i) (hfn i)) ∈ PolyGr L T.card := fun T =>
        Finset.induction_on T (SetLike.GradedOne.one_mem) fun a t hat ih => by
          rw [Finset.prod_insert hat, Finset.card_insert_of_notMem hat, add_comm t.card 1]
          exact SetLike.GradedMul.mul_mem (polyGen_mem _ _) ih
      simpa using hm Finset.univ
    refine ⟨Away.mk (PolyGr L) (polyGen_mem m₀ hm₀) k
      (c • ∏ i : Fin k, polyGen (m₀ + fn i) (hfn i))
      (Submodule.smul_mem _ c hprod_mem), ?_⟩
    rw [awayToLaur_mk]
    have hpr : ∀ T : Finset (Fin k),
        (∏ i ∈ T, polyGen (m₀ + fn i) (hfn i)).1 =
          AddMonoidAlgebra.single (T.card, T.card • m₀ + ∑ i ∈ T, fn i) 1 := fun T =>
      Finset.induction_on T (by simp [AddMonoidAlgebra.one_def]; rfl) fun i s his ih => by
        rw [Finset.prod_insert his, Submonoid.coe_mul, ih, Finset.card_insert_of_notMem his,
          Finset.sum_insert his]
        change AddMonoidAlgebra.single (1, m₀ + fn i) 1 * _ = _
        rw [AddMonoidAlgebra.single_mul_single, one_mul]
        congr 1; ext; · exact add_comm 1 s.card
        · change ((m₀ + fn i) + (s.card • m₀ + ∑ x ∈ s, fn x)) _ =
            ((s.card + 1) • m₀ + (fn i + ∑ x ∈ s, fn x)) _
          simp only [Pi.add_apply, succ_nsmul]; ring
    change ambShift m₀ k (c • (∏ i : Fin k, polyGen (m₀ + fn i) (hfn i)).1) = _
    rw [hpr Finset.univ, Finset.card_fin, AddMonoidAlgebra.smul_single', mul_one,
      ambShift_single, add_sub_cancel_left]
  have hsum : f = ∑ u ∈ f.coeff.support, AddMonoidAlgebra.single u (f.coeff u) := by
    ext u
    have hs : ∀ T : Finset Vec,
        (∑ w ∈ T, AddMonoidAlgebra.single w (f.coeff w) : Laur).coeff u =
          ∑ w ∈ T, (AddMonoidAlgebra.single w (f.coeff w) : Laur).coeff u := fun T =>
      Finset.induction_on T rfl fun a s has ih => by
        rw [Finset.sum_insert has, Finset.sum_insert has, ← ih]; rfl
    rw [hs]; simp [Finsupp.single_apply]
  choose zFn hzFn using fun u : f.coeff.support => hsingle u.1 (hf u.1 u.2) (f.coeff u.1)
  refine ⟨∑ u : f.coeff.support, zFn u, Subtype.ext ?_⟩
  change awayToLaur m₀ hm₀ (∑ u : f.coeff.support, zFn u) = f
  rw [map_sum, Finset.sum_congr rfl fun u _ => hzFn u]
  conv_rhs => rw [hsum, ← Finset.sum_attach f.coeff.support]
  rfl

noncomputable def awayEquivConeAlg {L : Finset Vec} (m₀ : Vec) (hm₀ : m₀ ∈ L)
    (S : Finset Vec)
    (hcone : ∀ m ∈ L, InDualCone S (m - m₀))
    (hgen : ∀ u : Vec, InDualCone S u →
      ∃ (k : ℕ) (fn : Fin k → Vec), (∀ i, m₀ + fn i ∈ L) ∧ u = ∑ i, fn i) :
    Away (PolyGr L) (polyGen m₀ hm₀) ≃+* ConeAlg S :=
  (exists_awayEquivConeAlg m₀ hm₀ S hcone hgen).choose

lemma awayEquivConeAlg_val {L : Finset Vec} (m₀ : Vec) (hm₀ : m₀ ∈ L)
    (S : Finset Vec)
    (hcone : ∀ m ∈ L, InDualCone S (m - m₀))
    (hgen : ∀ u : Vec, InDualCone S u →
      ∃ (k : ℕ) (fn : Fin k → Vec), (∀ i, m₀ + fn i ∈ L) ∧ u = ∑ i, fn i)
    (z : Away (PolyGr L) (polyGen m₀ hm₀)) :
    (awayEquivConeAlg m₀ hm₀ S hcone hgen z).1 = awayToLaur m₀ hm₀ z :=
  (exists_awayEquivConeAlg m₀ hm₀ S hcone hgen).choose_spec z

lemma awayEquivConeAlg_symm_laur {L : Finset Vec} (m₀ : Vec) (hm₀ : m₀ ∈ L)
    (S : Finset Vec)
    (hcone : ∀ m ∈ L, InDualCone S (m - m₀))
    (hgen : ∀ u : Vec, InDualCone S u →
      ∃ (k : ℕ) (fn : Fin k → Vec), (∀ i, m₀ + fn i ∈ L) ∧ u = ∑ i, fn i)
    (a : ConeAlg S) :
    awayToLaur m₀ hm₀ ((awayEquivConeAlg m₀ hm₀ S hcone hgen).symm a) = a.1 := by
  rw [← awayEquivConeAlg_val m₀ hm₀ S hcone hgen, RingEquiv.apply_symm_apply]
/-! ### Section 3: Explicit 3D Toric Fans `Σ` (5 Cones) and `Σ'` (10 Cones) -/

lemma gen_of_hilb {L : Finset Vec} {m₀ : Vec} {r : ℕ} (H : Fin r → Vec)
    (hH : ∀ s : Fin r, m₀ + H s ∈ L) (c : Fin r → ℕ) :
    ∃ (k : ℕ) (fn : Fin k → Vec), (∀ i, m₀ + fn i ∈ L) ∧ ∑ s, c s • H s = ∑ i, fn i := by
  induction r with
  | zero => exact ⟨0, Fin.elim0, fun i => i.elim0, by simp⟩
  | succ r ih =>
    obtain ⟨k, fn, hfn, hsum⟩ := ih (fun s => H s.castSucc) (fun s => hH s.castSucc)
      (fun s => c s.castSucc)
    refine ⟨k + c (Fin.last r),
      Fin.addCases (motive := fun _ => Vec) fn (fun _ => H (Fin.last r)),
      fun i => Fin.addCases
        (motive := fun i => m₀ + Fin.addCases (motive := fun _ => Vec) fn
          (fun _ => H (Fin.last r)) i ∈ L)
        (fun a => by simpa using hfn a) (fun _ => by simpa using hH (Fin.last r)) i, ?_⟩
    rw [Fin.sum_univ_castSucc, hsum, Fin.sum_univ_add]
    simp [Fin.addCases_left, Fin.addCases_right]

def ray : Fin 7 → Vec :=
  ![![-1, -1, -2], ![0, 0, 1], ![1, 0, 1], ![1, 1, 1], ![0, 1, 1], ![1, 1, 3], ![1, 2, 3]]

def gX : Fin 5 → ℤ := ![-1, 0, 0, 0, 0]

def mX : Fin 5 → Vec :=
  ![![0, 0, 0], ![0, 1, 0], ![-1, 0, 1], ![0, -1, 1], ![1, 0, 0]]

def LX : Finset Vec := Finset.univ.image mX

lemma mX_mem (j : Fin 5) : mX j ∈ LX := Finset.mem_image_of_mem mX (Finset.mem_univ j)

lemma mX_ineq (m : Vec) (hm : m ∈ LX) (j : Fin 5) : gX j ≤ dot m (ray ⟨j.1, by omega⟩) := by
  rcases Finset.mem_image.mp hm with ⟨i, _, rfl⟩
  fin_cases i <;> fin_cases j <;> simp [gX, mX, ray, dot]

def sigSet : Fin 5 → Finset Vec
  | 0 => {ray 1, ray 2, ray 3, ray 4}
  | 1 => {ray 0, ray 2, ray 1}
  | 2 => {ray 0, ray 3, ray 2}
  | 3 => {ray 0, ray 4, ray 3}
  | 4 => {ray 0, ray 1, ray 4}

lemma mX_cone (j : Fin 5) : ∀ m ∈ LX, InDualCone (sigSet j) (m - mX j) := by
  intro m hm v hv
  rcases Finset.mem_image.mp hm with ⟨i, _, rfl⟩
  fin_cases j <;> simp only [sigSet, Finset.mem_insert, Finset.mem_singleton] at hv <;>
    rcases hv with rfl | rfl | rfl | rfl <;> fin_cases i <;> simp [mX, ray, dot]

def sigGen : Fin 5 → Fin 4 → Vec
  | 0 => ![![1, 0, 0], ![0, 1, 0], ![-1, 0, 1], ![0, -1, 1]]
  | 1 => ![![0, -1, 0], ![1, -1, 0], ![-1, -1, 1], ![0, 0, 0]]
  | 2 => ![![1, 0, -1], ![1, 1, -1], ![1, -1, 0], ![0, 0, 0]]
  | 3 => ![![0, 1, -1], ![-1, 1, 0], ![1, 1, -1], ![0, 0, 0]]
  | 4 => ![![-1, 0, 0], ![-1, -1, 1], ![-1, 1, 0], ![0, 0, 0]]

lemma sigGen_add_mem (j : Fin 5) (s : Fin 4) : mX j + sigGen j s ∈ LX := by
  have heq : ∃ k : Fin 5, mX j + sigGen j s = mX k := by
    fin_cases j <;> fin_cases s
    · exact ⟨4, by ext i; fin_cases i <;> simp [mX, sigGen]⟩
    · exact ⟨1, by ext i; fin_cases i <;> simp [mX, sigGen]⟩
    · exact ⟨2, by ext i; fin_cases i <;> simp [mX, sigGen]⟩
    · exact ⟨3, by ext i; fin_cases i <;> simp [mX, sigGen]⟩
    · exact ⟨0, by ext i; fin_cases i <;> simp [mX, sigGen]⟩
    · exact ⟨4, by ext i; fin_cases i <;> simp [mX, sigGen]⟩
    · exact ⟨2, by ext i; fin_cases i <;> simp [mX, sigGen]⟩
    · exact ⟨1, by ext i; fin_cases i <;> simp [mX, sigGen]⟩
    · exact ⟨0, by ext i; fin_cases i <;> simp [mX, sigGen]⟩
    · exact ⟨1, by ext i; fin_cases i <;> simp [mX, sigGen]⟩
    · exact ⟨3, by ext i; fin_cases i <;> simp [mX, sigGen]⟩
    · exact ⟨2, by ext i; fin_cases i <;> simp [mX, sigGen]⟩
    · exact ⟨0, by ext i; fin_cases i <;> simp [mX, sigGen]⟩
    · exact ⟨2, by ext i; fin_cases i <;> simp [mX, sigGen]⟩
    · exact ⟨4, by ext i; fin_cases i <;> simp [mX, sigGen]⟩
    · exact ⟨3, by ext i; fin_cases i <;> simp [mX, sigGen]⟩
    · exact ⟨0, by ext i; fin_cases i <;> simp [mX, sigGen]⟩
    · exact ⟨3, by ext i; fin_cases i <;> simp [mX, sigGen]⟩
    · exact ⟨1, by ext i; fin_cases i <;> simp [mX, sigGen]⟩
    · exact ⟨4, by ext i; fin_cases i <;> simp [mX, sigGen]⟩
  rcases heq with ⟨k, hk⟩; rw [hk]; exact mX_mem k

lemma mX_gen (j : Fin 5) (u : Vec) (hu : InDualCone (sigSet j) u) :
    ∃ (k : ℕ) (fn : Fin k → Vec), (∀ i, mX j + fn i ∈ LX) ∧ u = ∑ i, fn i := by
  suffices ∃ c : Fin 4 → ℕ, u = ∑ s, c s • sigGen j s by
    rcases this with ⟨c, hc⟩
    obtain ⟨k, fn, hfn, hs⟩ := gen_of_hilb (sigGen j) (sigGen_add_mem j) c
    exact ⟨k, fn, hfn, hc.trans hs⟩
  fin_cases j
  · have h1 := hu (ray 1) (by simp [sigSet])
    have h2 := hu (ray 2) (by simp [sigSet])
    have h3 := hu (ray 3) (by simp [sigSet])
    have h4 := hu (ray 4) (by simp [sigSet])
    simp only [dot, ray, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2 h3 h4
    let e2 := (-u 0).toNat
    let e0 := (u 0).toNat
    let e3 := (-u 1).toNat
    let e1 := (u 1).toNat
    let rem := (u 2 - (e2 : ℤ) - (e3 : ℤ)).toNat
    refine ⟨![e0 + rem, e1, e2 + rem, e3], ?_⟩
    ext i; rw [Fin.sum_univ_four]; fin_cases i <;>
      simp [sigGen, e0, e1, e2, e3, rem] <;> omega
  · have h0 := hu (ray 0) (by simp [sigSet])
    have h1 := hu (ray 2) (by simp [sigSet])
    have h2 := hu (ray 1) (by simp [sigSet])
    refine ⟨![(dot u (ray 0)).toNat, (dot u (ray 2)).toNat, (dot u (ray 1)).toNat, 0], ?_⟩
    simp only [dot, ray, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      at h0 h1 h2 ⊢
    ext i; rw [Fin.sum_univ_four]; fin_cases i <;> simp [sigGen] <;> omega
  · have h0 := hu (ray 0) (by simp [sigSet])
    have h1 := hu (ray 3) (by simp [sigSet])
    have h2 := hu (ray 2) (by simp [sigSet])
    refine ⟨![(dot u (ray 0)).toNat, (dot u (ray 3)).toNat, (dot u (ray 2)).toNat, 0], ?_⟩
    simp only [dot, ray, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      at h0 h1 h2 ⊢
    ext i; rw [Fin.sum_univ_four]; fin_cases i <;> simp [sigGen] <;> omega
  · have h0 := hu (ray 0) (by simp [sigSet])
    have h1 := hu (ray 4) (by simp [sigSet])
    have h2 := hu (ray 3) (by simp [sigSet])
    refine ⟨![(dot u (ray 0)).toNat, (dot u (ray 4)).toNat, (dot u (ray 3)).toNat, 0], ?_⟩
    simp only [dot, ray, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      at h0 h1 h2 ⊢
    ext i; rw [Fin.sum_univ_four]; fin_cases i <;> simp [sigGen] <;> omega
  · have h0 := hu (ray 0) (by simp [sigSet])
    have h1 := hu (ray 1) (by simp [sigSet])
    have h2 := hu (ray 4) (by simp [sigSet])
    refine ⟨![(dot u (ray 0)).toNat, (dot u (ray 1)).toNat, (dot u (ray 4)).toNat, 0], ?_⟩
    simp only [dot, ray, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      at h0 h1 h2 ⊢
    ext i; rw [Fin.sum_univ_four]; fin_cases i <;> simp [sigGen] <;> omega

def gP : Fin 7 → ℤ := ![-15, 0, 0, -2, 0, 11, 10]

lemma lp_set_finite : Set.Finite {m : Vec | ∀ j : Fin 7, gP j ≤ dot m (ray j)} := by
  let B : Finset Vec :=
    (((Finset.Icc (-17 : ℤ) 15 ×ˢ Finset.Icc (-17 : ℤ) 15) ×ˢ Finset.Icc (0 : ℤ) 17).image
      (fun t : (ℤ × ℤ) × ℤ => (![t.1.1, t.1.2, t.2] : Vec)))
  refine B.finite_toSet.subset fun m h => ?_
  simp only [B, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
  simp only [gP, ray, dot, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    at h0 h1 h2 h3 h4
  refine ⟨((m 0, m 1), m 2), ?_, by ext i; fin_cases i <;> rfl⟩
  dsimp only
  exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ⟨by omega, by omega⟩⟩

noncomputable def LP : Finset Vec := lp_set_finite.toFinset

lemma mem_LP_iff (m : Vec) : m ∈ LP ↔ ∀ j : Fin 7, gP j ≤ dot m (ray j) :=
  lp_set_finite.mem_toFinset

def mP : Fin 10 → Vec :=
  ![![11, 0, 0], ![0, 11, 0], ![-6, -1, 6], ![-7, -2, 7], ![-2, -12, 12],
    ![9, -1, 1], ![0, 15, 0], ![-17, -2, 17], ![-2, -17, 17], ![15, 0, 0]]

def tau : Fin 10 → Fin 3 → Fin 7 :=
  ![![1, 5, 4], ![1, 2, 5], ![2, 6, 5], ![2, 3, 6], ![3, 4, 6],
    ![4, 5, 6], ![0, 2, 1], ![0, 3, 2], ![0, 4, 3], ![0, 1, 4]]

def tauSet (r : Fin 10) : Finset Vec :=
  {ray (tau r 0), ray (tau r 1), ray (tau r 2)}

lemma mP_mem (r : Fin 10) : mP r ∈ LP := by
  rw [mem_LP_iff]; intro j; fin_cases r <;> fin_cases j <;> simp [gP, mP, ray, dot]

lemma mP_dot_tau (r : Fin 10) (t : Fin 3) : dot (mP r) (ray (tau r t)) = gP (tau r t) := by
  fin_cases r <;> fin_cases t <;> simp [mP, tau, ray, gP, dot]

lemma mP_cone (r : Fin 10) : ∀ m ∈ LP, InDualCone (tauSet r) (m - mP r) := by
  intro m hm v hv
  have hL := (mem_LP_iff m).mp hm
  simp only [tauSet, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · rw [dot_sub_left, mP_dot_tau]; linarith [hL (tau r 0)]
  · rw [dot_sub_left, mP_dot_tau]; linarith [hL (tau r 1)]
  · rw [dot_sub_left, mP_dot_tau]; linarith [hL (tau r 2)]

def tauGen : Fin 10 → Fin 4 → Vec
  | 0 => ![![-2, -1, 1], ![1, 0, 0], ![-1, 1, 0], ![0, 0, 0]]
  | 1 => ![![-1, -2, 1], ![1, -1, 0], ![0, 1, 0], ![0, 0, 0]]
  | 2 => ![![3, 0, -1], ![1, 2, -1], ![2, 1, -1], ![-1, -1, 1]]
  | 3 => ![![1, -2, 1], ![-1, 0, 1], ![0, -1, 1], ![1, 1, -1]]
  | 4 => ![![1, 1, -1], ![-1, 2, -1], ![0, -1, 1], ![0, 0, 0]]
  | 5 => ![![-3, 0, 1], ![-1, -1, 1], ![2, 1, -1], ![0, 0, 0]]
  | 6 => ![![0, -1, 0], ![1, -1, 0], ![-1, -1, 1], ![0, 0, 0]]
  | 7 => ![![1, 0, -1], ![1, 1, -1], ![1, -1, 0], ![0, 0, 0]]
  | 8 => ![![0, 1, -1], ![-1, 1, 0], ![1, 1, -1], ![0, 0, 0]]
  | 9 => ![![-1, 0, 0], ![-1, -1, 1], ![-1, 1, 0], ![0, 0, 0]]

lemma tauGen_add_mem (r : Fin 10) (s : Fin 4) : mP r + tauGen r s ∈ LP := by
  rw [mem_LP_iff]; intro j
  fin_cases r <;> fin_cases s <;> fin_cases j <;> simp [mP, tauGen, gP, ray, dot]

lemma mP_gen_aux (r : Fin 10) (u0 u1 u2 : ℤ)
    (h0 : 0 ≤ u0 * ray (tau r 0) 0 + u1 * ray (tau r 0) 1 + u2 * ray (tau r 0) 2)
    (h1 : 0 ≤ u0 * ray (tau r 1) 0 + u1 * ray (tau r 1) 1 + u2 * ray (tau r 1) 2)
    (h2 : 0 ≤ u0 * ray (tau r 2) 0 + u1 * ray (tau r 2) 1 + u2 * ray (tau r 2) 2) :
    ∃ c0 c1 c2 c3 : ℕ,
      u0 = c0 * tauGen r 0 0 + c1 * tauGen r 1 0 + c2 * tauGen r 2 0 + c3 * tauGen r 3 0 ∧
      u1 = c0 * tauGen r 0 1 + c1 * tauGen r 1 1 + c2 * tauGen r 2 1 + c3 * tauGen r 3 1 ∧
      u2 = c0 * tauGen r 0 2 + c1 * tauGen r 1 2 + c2 * tauGen r 2 2 + c3 * tauGen r 3 2 := by
  match r with
  | ⟨0, _⟩ =>
    simp [tau, ray, tauGen] at h0 h1 h2 ⊢
    exact ⟨u2.toNat, (u0 + u1 + 3 * u2).toNat, (u1 + u2).toNat, by omega⟩
  | ⟨1, _⟩ =>
    simp [tau, ray, tauGen] at h0 h1 h2 ⊢
    exact ⟨u2.toNat, (u0 + u2).toNat, by omega, ⟨(u0 + u1 + 3 * u2).toNat, by omega⟩, by omega⟩
  | ⟨2, _⟩ =>
    simp [tau, ray, tauGen] at h0 h1 h2 ⊢
    let k := min (u0 + u2) (u0 + 2 * u1 + 3 * u2)
    exact ⟨((u0 + u2 - k) / 2).toNat, ((u0 + 2 * u1 + 3 * u2 - k) / 2).toNat,
      k.toNat, (u0 + u1 + 3 * u2).toNat, by omega⟩
  | ⟨3, _⟩ =>
    simp [tau, ray, tauGen] at h0 h1 h2 ⊢
    let k := min (u0 + u2) (u0 + 2 * u1 + 3 * u2)
    exact ⟨((u0 + u2 - k) / 2).toNat, ((u0 + 2 * u1 + 3 * u2 - k) / 2).toNat,
      k.toNat, (u0 + u1 + u2).toNat, by omega⟩
  | ⟨4, _⟩ =>
    simp [tau, ray, tauGen] at h0 h1 h2 ⊢
    exact ⟨(u0 + u1 + u2).toNat, (u1 + u2).toNat, by omega,
      (u0 + 2 * u1 + 3 * u2).toNat, by omega⟩
  | ⟨5, _⟩ =>
    simp [tau, ray, tauGen] at h0 h1 h2 ⊢
    exact ⟨(u1 + u2).toNat, (u0 + u1 + 3 * u2).toNat, (u0 + 2 * u1 + 3 * u2).toNat, by omega⟩
  | ⟨6, _⟩ =>
    simp [tau, ray, tauGen] at h0 h1 h2 ⊢
    exact ⟨(-u0 - u1 - 2 * u2).toNat, (u0 + u2).toNat, u2.toNat, by omega⟩
  | ⟨7, _⟩ =>
    simp [tau, ray, tauGen] at h0 h1 h2 ⊢
    exact ⟨(-u0 - u1 - 2 * u2).toNat, (u0 + u1 + u2).toNat, (u0 + u2).toNat, by omega⟩
  | ⟨8, _⟩ =>
    simp [tau, ray, tauGen] at h0 h1 h2 ⊢
    exact ⟨(-u0 - u1 - 2 * u2).toNat, (u1 + u2).toNat, (u0 + u1 + u2).toNat, by omega⟩
  | ⟨9, _⟩ =>
    simp [tau, ray, tauGen] at h0 h1 h2 ⊢
    exact ⟨(-u0 - u1 - 2 * u2).toNat, u2.toNat, (u1 + u2).toNat, by omega⟩

lemma mP_gen (r : Fin 10) (u : Vec) (hu : InDualCone (tauSet r) u) :
    ∃ (k : ℕ) (fn : Fin k → Vec), (∀ i, mP r + fn i ∈ LP) ∧ u = ∑ i, fn i := by
  obtain ⟨c0, c1, c2, c3, e0, e1, e2⟩ := mP_gen_aux r (u 0) (u 1) (u 2)
    (hu (ray (tau r 0)) (by simp [tauSet]))
    (hu (ray (tau r 1)) (by simp [tauSet]))
    (hu (ray (tau r 2)) (by simp [tauSet]))
  obtain ⟨k, fn, hfn, hs⟩ := gen_of_hilb (tauGen r) (tauGen_add_mem r) ![c0, c1, c2, c3]
  refine ⟨k, fn, hfn, (?_ : u = ∑ s : Fin 4, (![c0, c1, c2, c3] s) • tauGen r s).trans hs⟩
  ext i; rw [Fin.sum_univ_four]
  simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  fin_cases i
  · exact e0
  · exact e1
  · exact e2

/-! ### 5-chart cover of `X` and 9-tetrahedron 10-chart cover of `X'` -/

noncomputable abbrev XScheme : Scheme.{0} := PolyScheme LX
noncomputable abbrev sX : XScheme ⟶ Spec (.of ℂ) := polyToSpec LX
noncomputable abbrev XPScheme : Scheme.{0} := PolyScheme LP
noncomputable abbrev sXP : XPScheme ⟶ Spec (.of ℂ) := polyToSpec LP

instance : IsIntegral XScheme := polyScheme_isIntegral LX (mX 0) (mX_mem 0)
instance : IsIntegral XPScheme := polyScheme_isIntegral LP (mP 0) (mP_mem 0)

noncomputable def VX (j : Fin 5) : XScheme.Opens :=
  Proj.basicOpen (PolyGr LX) (polyGen (mX j) (mX_mem j))

noncomputable def UX (r : Fin 10) : XPScheme.Opens :=
  Proj.basicOpen (PolyGr LP) (polyGen (mP r) (mP_mem r))

lemma poly_iSup_eq_top_of_bary {L : Finset Vec} {ι : Type} (v : ι → Vec) (hv : ∀ i, v i ∈ L)
    (hbary : ∀ m ∈ L, ∃ (D : ℕ) (k : ℕ) (idx : Fin k → ι) (c : Fin k → ℕ),
      0 < D ∧ ∑ s, c s = D ∧ ∑ s, (c s : ℕ) • v (idx s) = D • m) :
    iSup (fun i : ι => Proj.basicOpen (PolyGr L) (polyGen (v i) (hv i))) = ⊤ := by
  apply top_unique; intro p _
  rw [TopologicalSpace.Opens.mem_iSup]
  by_contra hall; push Not at hall
  have hmem_v : ∀ i : ι, polyGen (v i) (hv i) ∈ p.asHomogeneousIdeal.toIdeal := fun i => by
    have h := hall i
    change ¬ (polyGen (v i) (hv i) ∉ p.asHomogeneousIdeal.toIdeal) at h
    exact not_not.mp h
  have hmem_L : ∀ m (hm : m ∈ L), polyGen m hm ∈ p.asHomogeneousIdeal.toIdeal := fun m hm => by
    obtain ⟨D, k, idx, c, hD, hcsum, hvec⟩ := hbary m hm
    have hpow : (polyGen m hm) ^ D = ∏ s : Fin k, (polyGen (v (idx s)) (hv (idx s))) ^ c s := by
      apply Subtype.ext; rw [polyGen_pow_val]
      have hpr : ∀ T : Finset (Fin k),
          (∏ s ∈ T, (polyGen (v (idx s)) (hv (idx s))) ^ c s).1 =
            AddMonoidAlgebra.single (∑ s ∈ T, c s, ∑ s ∈ T, c s • v (idx s)) 1 := fun T =>
        Finset.induction_on T (by simp [AddMonoidAlgebra.one_def]; rfl) fun a t hat ih => by
          rw [Finset.prod_insert hat, Submonoid.coe_mul, polyGen_pow_val, ih,
            AddMonoidAlgebra.single_mul_single, one_mul, Finset.sum_insert hat,
            Finset.sum_insert hat]; rfl
      rw [hpr Finset.univ, hcsum, hvec]
    obtain ⟨s₀, _, hs₀⟩ : ∃ s₀ ∈ (Finset.univ : Finset (Fin k)), 0 < c s₀ := by
      by_contra h0; push Not at h0
      have : ∑ s : Fin k, c s = 0 := Finset.sum_eq_zero fun s hs => Nat.eq_zero_of_le_zero (h0 s hs)
      omega
    have hprod_mem : (∏ s : Fin k, (polyGen (v (idx s)) (hv (idx s))) ^ c s) ∈
        p.asHomogeneousIdeal.toIdeal := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀)]
      exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ (hmem_v (idx s₀)) _ hs₀)
    exact p.isPrime.mem_of_pow_mem D (hpow ▸ hprod_mem)
  refine p.not_irrelevant_le fun x hx => ?_
  change (DirectSum.decompose (PolyGr L) x 0 : PolyAlg L) = 0 at hx
  rw [← DirectSum.sum_support_decompose (PolyGr L) x]
  refine p.asHomogeneousIdeal.toIdeal.sum_mem fun d _ => ?_
  by_cases hd0 : d = 0
  · subst hd0; simp [hx]
  · obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd0
    refine Submodule.span_induction (fun y ⟨fn, hfn, hy⟩ => ?_) (Ideal.zero_mem _)
      (fun _ _ _ _ => Ideal.add_mem _)
      (fun r a _ ha => by rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ ha)
      (polyAlg_mem_homog L (d' + 1) _ (Subtype.prop _))
    have hy_eq : y = ∏ i : Fin (d' + 1), polyGen (fn i) (hfn i) := by
      apply Subtype.ext; rw [hy]
      have hpr : ∀ T : Finset (Fin (d' + 1)),
          (∏ i ∈ T, polyGen (fn i) (hfn i)).1 =
            AddMonoidAlgebra.single (T.card, ∑ i ∈ T, fn i) 1 := fun T =>
        Finset.induction_on T (by simp [AddMonoidAlgebra.one_def]; rfl) fun a t hat ih => by
          rw [Finset.prod_insert hat, Submonoid.coe_mul, ih, Finset.card_insert_of_notMem hat,
            Finset.sum_insert hat]
          change AddMonoidAlgebra.single (1, fn a) 1 * _ = _
          rw [AddMonoidAlgebra.single_mul_single, one_mul]
          exact congrArg (fun q => AddMonoidAlgebra.single q 1) (Prod.ext (add_comm 1 t.card) rfl)
      simpa using (hpr Finset.univ).symm
    rw [hy_eq, Fin.prod_univ_succ]
    exact Ideal.mul_mem_right _ _ (hmem_L (fn 0) (hfn 0))

lemma vxCover : iSup VX = ⊤ :=
  poly_iSup_eq_top_of_bary mX mX_mem fun m hm => by
    rcases Finset.mem_image.mp hm with ⟨j, _, rfl⟩
    exact ⟨1, 1, fun _ => j, fun _ => 1, Nat.one_pos, by simp, by simp⟩

def det3 (a b c : Vec) : ℤ :=
  a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) + a 2 * (b 0 * c 1 - b 1 * c 0)

def pTet : Fin 9 → Fin 4 → Fin 10 :=
  ![![0, 6, 7, 8], ![0, 6, 8, 9], ![0, 1, 2, 3], ![0, 1, 3, 7], ![0, 1, 7, 6],
    ![0, 3, 4, 8], ![0, 3, 8, 7], ![0, 2, 4, 3], ![0, 2, 5, 4]]

def tetBary (t : Fin 9) (m : Vec) : Fin 4 → ℤ :=
  let a := mP (pTet t 0); let b := mP (pTet t 1); let c := mP (pTet t 2); let d := mP (pTet t 3)
  let b1 := det3 (m - a) (c - a) (d - a)
  let b2 := det3 (b - a) (m - a) (d - a)
  let b3 := det3 (b - a) (c - a) (m - a)
  ![det3 (b - a) (c - a) (d - a) - b1 - b2 - b3, b1, b2, b3]

lemma tetBary_id (t : Fin 9) (m : Vec) :
    0 < det3 (mP (pTet t 1) - mP (pTet t 0)) (mP (pTet t 2) - mP (pTet t 0))
      (mP (pTet t 3) - mP (pTet t 0)) ∧
    ∑ s : Fin 4, tetBary t m s =
      det3 (mP (pTet t 1) - mP (pTet t 0)) (mP (pTet t 2) - mP (pTet t 0))
        (mP (pTet t 3) - mP (pTet t 0)) ∧
    ∑ s : Fin 4, tetBary t m s • mP (pTet t s) =
      det3 (mP (pTet t 1) - mP (pTet t 0)) (mP (pTet t 2) - mP (pTet t 0))
        (mP (pTet t 3) - mP (pTet t 0)) • m := by
  refine ⟨by fin_cases t <;> simp [pTet, mP, det3], ?_, ?_⟩
  · rw [Fin.sum_univ_four]; simp only [tetBary, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; ring
  · ext i; fin_cases i <;>
      (rw [Fin.sum_univ_four]
       simp only [tetBary, det3, Pi.sub_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one,
         Fin.reduceFinMk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
         Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
       ring)

lemma lp_in_tet (m : Vec) (hm : m ∈ LP) : ∃ t : Fin 9, ∀ s : Fin 4, 0 ≤ tetBary t m s := by
  have hL := (mem_LP_iff m).mp hm
  have h0 := hL 0; have h1 := hL 1; have h2 := hL 2; have h3 := hL 3
  have h4 := hL 4; have h5 := hL 5; have h6 := hL 6
  simp only [gP, ray, dot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    at h0 h1 h2 h3 h4 h5 h6
  by_contra hall; push Not at hall
  have t0 := hall 0; have t1 := hall 1; have t2 := hall 2; have t3 := hall 3; have t4 := hall 4
  have t5 := hall 5; have t6 := hall 6; have t7 := hall 7; have t8 := hall 8
  have hv4 : ∀ (x0 x1 x2 x3 : ℤ),
      (∃ s : Fin 4, (![x0, x1, x2, x3] : Fin 4 → ℤ) s < 0) ↔
        x0 < 0 ∨ x1 < 0 ∨ x2 < 0 ∨ x3 < 0 := fun x0 x1 x2 x3 => by
    simp [Fin.exists_fin_succ]
  simp only [tetBary, hv4, pTet, mP, det3, Pi.sub_apply, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    at t0 t1 t2 t3 t4 t5 t6 t7 t8
  omega

lemma uxCover : iSup UX = ⊤ :=
  poly_iSup_eq_top_of_bary mP mP_mem fun m hm => by
    obtain ⟨t, ht⟩ := lp_in_tet m hm
    obtain ⟨hD, hsum, hvec⟩ := tetBary_id t m
    set D := det3 (mP (pTet t 1) - mP (pTet t 0)) (mP (pTet t 2) - mP (pTet t 0))
      (mP (pTet t 3) - mP (pTet t 0))
    refine ⟨D.toNat, 4, pTet t, fun s => (tetBary t m s).toNat, by omega, ?_, ?_⟩
    · have : ((∑ s : Fin 4, (tetBary t m s).toNat : ℕ) : ℤ) = (D.toNat : ℤ) := by
        push_cast
        simp_rw [Int.toNat_of_nonneg (ht _), Int.toNat_of_nonneg hD.le]
        exact hsum
      exact Int.ofNat.inj this
    · ext i
      have hi := congrFun hvec i
      simp only [Finset.sum_apply, Pi.smul_apply, nsmul_eq_mul, smul_eq_mul] at hi ⊢
      calc ∑ x : Fin 4, ↑(tetBary t m x).toNat * mP (pTet t x) i
          = ∑ x : Fin 4, tetBary t m x * mP (pTet t x) i :=
            Finset.sum_congr rfl fun x _ => by rw [Int.toNat_of_nonneg (ht x)]
        _ = D * m i := hi
        _ = ↑D.toNat * m i := by rw [Int.toNat_of_nonneg hD.le]

/-! ### Section 4: Projective Birational Morphism `f : X' ⟶ X`, `Exc(f)`, and `E₀` -/

noncomputable def vxRingEquiv (j : Fin 5) :
    Away (PolyGr LX) (polyGen (mX j) (mX_mem j)) ≃+* ConeAlg (sigSet j) :=
  awayEquivConeAlg (mX j) (mX_mem j) (sigSet j) (mX_cone j) (mX_gen j)

noncomputable def uxRingEquiv (r : Fin 10) :
    Away (PolyGr LP) (polyGen (mP r) (mP_mem r)) ≃+* ConeAlg (tauSet r) :=
  awayEquivConeAlg (mP r) (mP_mem r) (tauSet r) (mP_cone r) (mP_gen r)

lemma vxRingEquiv_val (j : Fin 5) (z : Away (PolyGr LX) (polyGen (mX j) (mX_mem j))) :
    (vxRingEquiv j z).1 = awayToLaur (mX j) (mX_mem j) z :=
  awayEquivConeAlg_val (mX j) (mX_mem j) (sigSet j) (mX_cone j) (mX_gen j) z

lemma uxRingEquiv_symm_laur (r : Fin 10) (a : ConeAlg (tauSet r)) :
    awayToLaur (mP r) (mP_mem r) ((uxRingEquiv r).symm a) = a.1 :=
  awayEquivConeAlg_symm_laur (mP r) (mP_mem r) (tauSet r) (mP_cone r) (mP_gen r) a

noncomputable def vxIso (j : Fin 5) : (VX j : Scheme) ≅ Spec (.of (ConeAlg (sigSet j))) :=
  Proj.basicOpenIsoSpec (PolyGr LX) (polyGen (mX j) (mX_mem j)) (polyGen_mem _ _) Nat.one_pos ≪≫
    { hom := Spec.map (CommRingCat.ofHom (vxRingEquiv j).symm.toRingHom)
      inv := Spec.map (CommRingCat.ofHom (vxRingEquiv j).toRingHom)
      hom_inv_id := by
        rw [← Spec.map_comp, ← Spec.map_id]; congr 1; apply CommRingCat.hom_ext; ext; simp
      inv_hom_id := by
        rw [← Spec.map_comp, ← Spec.map_id]; congr 1; apply CommRingCat.hom_ext; ext; simp }

noncomputable def uxIso (r : Fin 10) : (UX r : Scheme) ≅ Spec (.of (ConeAlg (tauSet r))) :=
  Proj.basicOpenIsoSpec (PolyGr LP) (polyGen (mP r) (mP_mem r)) (polyGen_mem _ _) Nat.one_pos ≪≫
    { hom := Spec.map (CommRingCat.ofHom (uxRingEquiv r).symm.toRingHom)
      inv := Spec.map (CommRingCat.ofHom (uxRingEquiv r).toRingHom)
      hom_inv_id := by
        rw [← Spec.map_comp, ← Spec.map_id]; congr 1; apply CommRingCat.hom_ext; ext; simp
      inv_hom_id := by
        rw [← Spec.map_comp, ← Spec.map_id]; congr 1; apply CommRingCat.hom_ext; ext; simp }

def sigOf : Fin 10 → Fin 5 := ![0, 0, 0, 0, 0, 0, 1, 2, 3, 4]

lemma sigOf_dual_sub (r : Fin 10) {u : Vec} (hu : InDualCone (sigSet (sigOf r)) u) :
    InDualCone (tauSet r) u := by
  have hsub0 : InDualCone (sigSet 0) u → ∀ j : Fin 7, j ≠ 0 → 0 ≤ dot u (ray j) := by
    intro h j hj
    have h1 : 0 ≤ u 2 := by simpa [dot, ray] using h (ray 1) (by simp [sigSet])
    have h2 : 0 ≤ u 0 + u 2 := by simpa [dot, ray] using h (ray 2) (by simp [sigSet])
    have h3 : 0 ≤ u 0 + u 1 + u 2 := by simpa [dot, ray] using h (ray 3) (by simp [sigSet])
    have h4 : 0 ≤ u 1 + u 2 := by simpa [dot, ray] using h (ray 4) (by simp [sigSet])
    fin_cases j
    · exact absurd rfl hj
    · exact h (ray 1) (by simp [sigSet])
    · exact h (ray 2) (by simp [sigSet])
    · exact h (ray 3) (by simp [sigSet])
    · exact h (ray 4) (by simp [sigSet])
    · change 0 ≤ u 0 * 1 + u 1 * 1 + u 2 * 3; omega
    · change 0 ≤ u 0 * 1 + u 1 * 2 + u 2 * 3; omega
  intro v hv
  simp only [tauSet, Finset.mem_insert, Finset.mem_singleton] at hv
  fin_cases r
  · rcases hv with rfl | rfl | rfl <;> exact hsub0 hu _ (by simp [tau])
  · rcases hv with rfl | rfl | rfl <;> exact hsub0 hu _ (by simp [tau])
  · rcases hv with rfl | rfl | rfl <;> exact hsub0 hu _ (by simp [tau])
  · rcases hv with rfl | rfl | rfl <;> exact hsub0 hu _ (by simp [tau])
  · rcases hv with rfl | rfl | rfl <;> exact hsub0 hu _ (by simp [tau])
  · rcases hv with rfl | rfl | rfl <;> exact hsub0 hu _ (by simp [tau])
  · rcases hv with rfl | rfl | rfl <;> exact hu _ (by simp [sigOf, sigSet, tau])
  · rcases hv with rfl | rfl | rfl <;> exact hu _ (by simp [sigOf, sigSet, tau])
  · rcases hv with rfl | rfl | rfl <;> exact hu _ (by simp [sigOf, sigSet, tau])
  · rcases hv with rfl | rfl | rfl <;> exact hu _ (by simp [sigOf, sigSet, tau])

noncomputable def coneIncl (r : Fin 10) : ConeAlg (sigSet (sigOf r)) →+* ConeAlg (tauSet r) where
  toFun a := ⟨a.1, fun m hm => sigOf_dual_sub r (a.2 m hm)⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

lemma exists_fRing (r : Fin 10) :
    ∃ f : Away (PolyGr LX) (polyGen (mX (sigOf r)) (mX_mem _)) →+*
        Away (PolyGr LP) (polyGen (mP r) (mP_mem r)),
      f = (uxRingEquiv r).symm.toRingHom.comp
        ((coneIncl r).comp (vxRingEquiv (sigOf r)).toRingHom) ∧
      ∀ z, awayToLaur (mP r) (mP_mem r) (f z) =
        awayToLaur (mX (sigOf r)) (mX_mem _) z :=
  ⟨_, rfl, fun z =>
    (uxRingEquiv_symm_laur r (coneIncl r (vxRingEquiv (sigOf r) z))).trans
      (vxRingEquiv_val (sigOf r) z)⟩

noncomputable def fRing (r : Fin 10) :
    Away (PolyGr LX) (polyGen (mX (sigOf r)) (mX_mem _)) →+*
      Away (PolyGr LP) (polyGen (mP r) (mP_mem r)) :=
  (exists_fRing r).choose

lemma fRing_eq (r : Fin 10) :
    fRing r = (uxRingEquiv r).symm.toRingHom.comp
      ((coneIncl r).comp (vxRingEquiv (sigOf r)).toRingHom) :=
  (exists_fRing r).choose_spec.1

lemma fRing_laur (r : Fin 10) (z : Away (PolyGr LX) (polyGen (mX (sigOf r)) (mX_mem _))) :
    awayToLaur (mP r) (mP_mem r) (fRing r z) =
      awayToLaur (mX (sigOf r)) (mX_mem _) z :=
  (exists_fRing r).choose_spec.2 z

noncomputable def fChart (r : Fin 10) : (UX r : Scheme) ⟶ XScheme :=
  (Proj.basicOpenIsoSpec (PolyGr LP) (polyGen (mP r) (mP_mem r))
      (polyGen_mem _ _) Nat.one_pos).hom ≫
    Spec.map (CommRingCat.ofHom (fRing r)) ≫
    Proj.awayι (PolyGr LX) (polyGen (mX (sigOf r)) (mX_mem _)) (polyGen_mem _ _) Nat.one_pos

lemma proj_fChart_eq_iso {A B σ τ : Type} [CommRing A] [CommRing B]
    [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
    (𝒜 : ℕ → σ) (ℬ : ℕ → τ) [GradedRing 𝒜] [GradedRing ℬ]
    {g : A} (hg : g ∈ 𝒜 1) {h : B} (hh : h ∈ ℬ 1)
    {C D : Type} [CommRing C] [CommRing D]
    (eA : Away 𝒜 g ≃+* C) (eB : Away ℬ h ≃+* D) (φ : D →+* C)
    (f : Away ℬ h →+* Away 𝒜 g)
    (hf : f = eA.symm.toRingHom.comp (φ.comp eB.toRingHom)) :
    (Proj.basicOpenIsoSpec 𝒜 g hg Nat.one_pos).hom ≫
      Spec.map (CommRingCat.ofHom f) ≫ Proj.awayι ℬ h hh Nat.one_pos =
    ((Proj.basicOpenIsoSpec 𝒜 g hg Nat.one_pos).hom ≫
        Spec.map (CommRingCat.ofHom eA.symm.toRingHom)) ≫
      Spec.map (CommRingCat.ofHom φ) ≫
      (Spec.map (CommRingCat.ofHom eB.toRingHom) ≫
        (Proj.basicOpenIsoSpec ℬ h hh Nat.one_pos).inv) ≫
      (Proj.basicOpen ℬ h).ι := by
  subst hf
  have haw : (Proj.basicOpenIsoSpec ℬ h hh Nat.one_pos).inv ≫ (Proj.basicOpen ℬ h).ι =
      Proj.awayι ℬ h hh Nat.one_pos := rfl
  simp only [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, haw]

lemma fChart_eq_iso (r : Fin 10) :
    fChart r = (uxIso r).hom ≫ Spec.map (CommRingCat.ofHom (coneIncl r)) ≫
      (vxIso (sigOf r)).inv ≫ (VX (sigOf r)).ι :=
  proj_fChart_eq_iso (PolyGr LP) (PolyGr LX)
    (polyGen_mem (mP r) (mP_mem r)) (polyGen_mem (mX (sigOf r)) (mX_mem _))
    (uxRingEquiv r) (vxRingEquiv (sigOf r)) (coneIncl r) (fRing r) (fRing_eq r)

/-- Shift homomorphism on a pair chart `Away (PolyGr L) (polyGen m₀ * polyGen m₁) →+* Laur`. -/
lemma polyGen_mul_mem {L : Finset Vec} (m₀ m₁ : Vec) (h₀ : m₀ ∈ L) (h₁ : m₁ ∈ L) :
    polyGen m₀ h₀ * polyGen m₁ h₁ ∈ PolyGr L 2 :=
  SetLike.GradedMul.mul_mem (polyGen_mem m₀ h₀) (polyGen_mem m₁ h₁)

lemma polyGen_mul_pow_val {L : Finset Vec} (m₀ m₁ : Vec) (h₀ : m₀ ∈ L) (h₁ : m₁ ∈ L) (n : ℕ) :
    ((polyGen m₀ h₀ * polyGen m₁ h₁) ^ n).1 =
      AddMonoidAlgebra.single (2 * n, n • (m₀ + m₁)) 1 := by
  rw [mul_pow, Submonoid.coe_mul, polyGen_pow_val, polyGen_pow_val,
    AddMonoidAlgebra.single_mul_single, one_mul, two_mul, smul_add]; rfl

lemma awayPair_toLaur_injective {L : Finset Vec} (m₀ m₁ : Vec) (h₀ : m₀ ∈ L) (h₁ : m₁ ∈ L) :
    ∃ ψ : Away (PolyGr L) (polyGen m₀ h₀ * polyGen m₁ h₁) →+* Laur,
      Function.Injective ψ ∧
      (∀ z, ψ (HomogeneousLocalization.awayMap (PolyGr L) (polyGen_mem m₁ h₁) rfl z) =
        awayToLaur m₀ h₀ z) ∧
      (∀ z, ψ (HomogeneousLocalization.awayMap (PolyGr L) (polyGen_mem m₀ h₀)
          (mul_comm _ _) z) = awayToLaur m₁ h₁ z) ∧
      (∀ (n : ℕ) (a : PolyAlg L) (ha : a ∈ PolyGr L (n • 2)),
        ψ (Away.mk (PolyGr L) (polyGen_mul_mem m₀ m₁ h₀ h₁) n a ha) =
          ambShift (m₀ + m₁) n a.1) := by
  set g := polyGen m₀ h₀ * polyGen m₁ h₁
  have hg : g ∈ PolyGr L 2 := polyGen_mul_mem m₀ m₁ h₀ h₁
  have hwell : ∀ (z : Away (PolyGr L) g) (n : ℕ) (a : PolyAlg L) (ha : a ∈ PolyGr L (n • 2)),
      z = Away.mk (PolyGr L) hg n a ha →
      ambShift (m₀ + m₁) (z.deg / 2) z.num.1 = ambShift (m₀ + m₁) n a.1 := by
    intro z n a ha hz
    rcases z.den_mem with ⟨k, hk⟩
    dsimp only at hk
    have hmk : (2 * k, k • (m₀ + m₁)) ∈ (g ^ k).1.coeff.support := by
      rw [polyGen_mul_pow_val]; simp
    have hkdeg : 2 * k = z.deg := z.den_mem_deg _ (by rwa [hk] at hmk)
    have hkd2 : z.deg / 2 = k := by omega
    have hv : z.val = (Away.mk (PolyGr L) hg n a ha).val := congrArg _ hz
    rw [z.eq_num_div_den, Away.val_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hv
    rcases hv with ⟨⟨_, j, rfl⟩, hj⟩
    dsimp at hj; rw [← hk] at hj
    have hne : g ^ j ≠ 0 := fun h0 => by
      have := congrArg (fun w : PolyAlg L => w.1.coeff (2 * j, j • (m₀ + m₁))) h0
      rw [polyGen_mul_pow_val] at this; simp at this
    have heq : z.num * g ^ n = a * g ^ k := mul_left_cancel₀ hne (by linear_combination hj)
    have hs := congrArg (fun w : PolyAlg L => ambShift (m₀ + m₁) (k + n) w.1) heq
    change ambShift (m₀ + m₁) (k + n) (z.num.1 * (g ^ n).1) =
      ambShift (m₀ + m₁) (k + n) (a.1 * (g ^ k).1) at hs
    have hgp : ∀ t : ℕ, ambShift (m₀ + m₁) t (g ^ t).1 = 1 := fun t => by
      rw [polyGen_mul_pow_val, ambShift_single, sub_self]; rfl
    rw [ambShift_mul, add_comm k n, ambShift_mul, hgp, hgp, mul_one, mul_one, ← hkd2] at hs
    exact hs
  let ψ : Away (PolyGr L) g →+* Laur :=
    { toFun := fun z => ambShift (m₀ + m₁) (z.deg / 2) z.num.1
      map_one' := by
        have h1 : (1 : Away (PolyGr L) g) =
            Away.mk (PolyGr L) hg 0 1 (by simpa using SetLike.GradedOne.one_mem) := by
          rw [HomogeneousLocalization.ext_iff_val, Away.val_mk]; rfl
        rw [hwell 1 0 1 _ h1]
        change ambShift (m₀ + m₁) 0 (AddMonoidAlgebra.single (0, 0) 1) = 1
        rw [ambShift_single]; simp; rfl
      map_zero' := by
        have h0 : (0 : Away (PolyGr L) g) = Away.mk (PolyGr L) hg 0 0 (by simp) := by
          rw [HomogeneousLocalization.ext_iff_val, HomogeneousLocalization.val_zero, Away.val_mk]
          exact (Localization.mk_zero _).symm
        rw [hwell 0 0 0 _ h0]; exact ambShift_zero _ 0
      map_mul' := fun x y => by
        obtain ⟨nx, ax, hax, rfl⟩ := Away.mk_surjective (PolyGr L) hg x
        obtain ⟨ny, ay, hay, rfl⟩ := Away.mk_surjective (PolyGr L) hg y
        rw [hwell _ nx ax hax rfl, hwell _ ny ay hay rfl,
          hwell _ (nx + ny) (ax * ay) (by rw [add_smul]; exact SetLike.GradedMul.mul_mem hax hay)
            (away_mk_mul (PolyGr L) hg nx ny ax ay hax hay), ← ambShift_mul]; rfl
      map_add' := fun x y => by
        obtain ⟨nx, ax, hax, rfl⟩ := Away.mk_surjective (PolyGr L) hg x
        obtain ⟨ny, ay, hay, rfl⟩ := Away.mk_surjective (PolyGr L) hg y
        have hsm : ax * g ^ ny + ay * g ^ nx ∈ PolyGr L ((nx + ny) • 2) := by
          rw [add_smul]
          refine Submodule.add_mem _ (SetLike.GradedMul.mul_mem hax ?_)
            (add_comm (nx • 2) (ny • 2) ▸ SetLike.GradedMul.mul_mem hay ?_)
          · simpa using SetLike.pow_mem_graded ny hg
          · simpa using SetLike.pow_mem_graded nx hg
        have had : Away.mk (PolyGr L) hg nx ax hax + Away.mk (PolyGr L) hg ny ay hay =
            Away.mk (PolyGr L) hg (nx + ny) _ hsm := by
          rw [HomogeneousLocalization.ext_iff_val, HomogeneousLocalization.val_add,
            Away.val_mk, Away.val_mk, Away.val_mk, Localization.add_mk,
            Localization.mk_eq_mk_iff, Localization.r_iff_exists]
          exact ⟨1, by dsimp; rw [pow_add]; ring⟩
        have hgp : ∀ t : ℕ, ambShift (m₀ + m₁) t (g ^ t).1 = 1 := fun t => by
          rw [polyGen_mul_pow_val, ambShift_single, sub_self]; rfl
        rw [hwell _ nx ax hax rfl, hwell _ ny ay hay rfl, hwell _ (nx + ny) _ hsm had]
        change ambShift (m₀ + m₁) (nx + ny) (ax.1 * (g ^ ny).1 + ay.1 * (g ^ nx).1) = _
        rw [ambShift_add, ambShift_mul, hgp, mul_one, add_comm nx ny, ambShift_mul, hgp, mul_one] }
  refine ⟨ψ, ?_, ?_, ?_, fun n a ha => hwell _ n a ha rfl⟩
  · rw [injective_iff_map_eq_zero]; intro z hz
    obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (PolyGr L) hg z
    change ambShift (m₀ + m₁) _ _ = 0 at hz
    rw [hwell _ n a ha rfl] at hz
    have ha0 : a = 0 := Subtype.ext (by
      have h1 : ∀ m : Vec, (ambShift (m₀ + m₁) n a.1).coeff (m - n • (m₀ + m₁)) = 0 :=
        fun m => by rw [hz]; rfl
      ext ⟨k, m⟩
      by_cases hk : k = 2 * n
      · subst hk
        have hz0 : (0 : PolyAlg L).1.coeff (2 * n, m) = 0 := rfl
        rw [hz0, ← h1 m]
        dsimp only [ambShift]
        have hs : ∀ (T : Finset (ℕ × Vec)) (F : ℕ × Vec → Laur),
            (∑ q ∈ T, F q).coeff (m - n • (m₀ + m₁)) =
              ∑ q ∈ T, (F q).coeff (m - n • (m₀ + m₁)) := fun T F =>
          Finset.induction_on T rfl fun u s hus ih => by
            rw [Finset.sum_insert hus, Finset.sum_insert hus, ← ih]; rfl
        change a.1.coeff (2 * n, m) = (∑ q ∈ a.1.coeff.support,
          AddMonoidAlgebra.single (q.2 - n • (m₀ + m₁)) (a.1.coeff q)).coeff
          (m - n • (m₀ + m₁))
        rw [hs]
        have hsc0 : ∀ (u v : Vec) (c : ℂ), v ≠ u →
            (AddMonoidAlgebra.single u c : Laur).coeff v = 0 := fun u v c hne => by
          change Finsupp.single u c v = 0; rw [Finsupp.single_apply, if_neg (Ne.symm hne)]
        by_cases hm : (2 * n, m) ∈ a.1.coeff.support
        · rw [Finset.sum_eq_single (a := (2 * n, m)) (fun p hp hne => hsc0 _ _ _ fun hs' =>
            hne (by rcases p with ⟨p1, p2⟩
                    have hp1 : p1 = 2 * n := by
                      have h2 := ha (p1, p2) hp; simp only [smul_eq_mul] at h2; omega
                    subst hp1; exact congrArg _ (sub_left_injective hs'.symm)))
            (fun h' => absurd hm h')]
          exact Finsupp.single_eq_same.symm
        · rw [Finsupp.notMem_support_iff.mp hm, Finset.sum_eq_zero fun p hp =>
            hsc0 _ _ _ fun hs' => hm (by
              rcases p with ⟨p1, p2⟩
              have hp1 : p1 = 2 * n := by
                have h2 := ha (p1, p2) hp; simp only [smul_eq_mul] at h2; omega
              subst hp1; have hp2 := sub_left_injective hs'.symm; subst hp2; exact hp)]
      · change a.1.coeff (k, m) = 0; by_contra hne
        have : k = n • 2 := ha (k, m) (Finsupp.mem_support_iff.mpr hne)
        simp only [smul_eq_mul] at this; omega)
    subst ha0; rw [HomogeneousLocalization.ext_iff_val, HomogeneousLocalization.val_zero, Away.val_mk]
    exact Localization.mk_zero _
  · intro z
    obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (PolyGr L) (polyGen_mem m₀ h₀) z
    have hmap : HomogeneousLocalization.awayMap (PolyGr L) (polyGen_mem m₁ h₁) rfl
        (Away.mk (PolyGr L) (polyGen_mem m₀ h₀) n a ha) =
        Away.mk (PolyGr L) hg n (a * (polyGen m₁ h₁) ^ n) (by
          have h1 : (polyGen m₁ h₁) ^ n ∈ PolyGr L (n • 1) :=
            SetLike.pow_mem_graded n (polyGen_mem m₁ h₁)
          have h2 := SetLike.GradedMul.mul_mem ha h1
          have he : n • 1 + n • 1 = n • 2 := by simp only [smul_eq_mul]; omega
          exact he ▸ h2) := by
      rw [HomogeneousLocalization.ext_iff_val, HomogeneousLocalization.val_awayMap,
        Away.val_mk, Away.val_mk]
      have hv : (algebraMap (PolyAlg L) (Localization.Away g)) (polyGen m₀ h₀) *
          Localization.mk (polyGen m₁ h₁) (⟨g ^ 1, 1, rfl⟩ : Submonoid.powers g) = 1 := by
        rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, ← Localization.mk_one,
          Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        exact ⟨1, by dsimp [g]; ring⟩
      rw [Localization.awayLift_mk _ _ _ _ hv, ← Localization.mk_one_eq_algebraMap,
        Localization.mk_pow, Localization.mk_mul, Localization.mk_eq_mk_iff,
        Localization.r_iff_exists]
      exact ⟨1, by dsimp [g]; ring⟩
    rw [hmap]; change ambShift (m₀ + m₁) _ _ = _
    rw [hwell _ n _ _ rfl, awayToLaur_mk]
    change ambShift (m₀ + m₁) n (a.1 * ((polyGen m₁ h₁) ^ n).1) = ambShift m₀ n a.1
    induction a.1 using AddMonoidAlgebra.induction_linear with
    | zero => simp [ambShift_zero]
    | add u v hu hv => rw [add_mul, ambShift_add, ambShift_add, hu, hv]
    | single p c =>
      rw [polyGen_pow_val, AddMonoidAlgebra.single_mul_single, mul_one, ambShift_single,
        ambShift_single]
      congr 1; change p.2 + n • m₁ - n • (m₀ + m₁) = p.2 - n • m₀; rw [smul_add]; abel
  · intro z
    obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (PolyGr L) (polyGen_mem m₁ h₁) z
    have hmap : HomogeneousLocalization.awayMap (PolyGr L) (polyGen_mem m₀ h₀) (mul_comm _ _)
        (Away.mk (PolyGr L) (polyGen_mem m₁ h₁) n a ha) =
        Away.mk (PolyGr L) hg n (a * (polyGen m₀ h₀) ^ n) (by
          have h1 : (polyGen m₀ h₀) ^ n ∈ PolyGr L (n • 1) :=
            SetLike.pow_mem_graded n (polyGen_mem m₀ h₀)
          have h2 := SetLike.GradedMul.mul_mem ha h1
          have he : n • 1 + n • 1 = n • 2 := by simp only [smul_eq_mul]; omega
          exact he ▸ h2) := by
      rw [HomogeneousLocalization.ext_iff_val, HomogeneousLocalization.val_awayMap,
        Away.val_mk, Away.val_mk]
      have hv : (algebraMap (PolyAlg L) (Localization.Away g)) (polyGen m₁ h₁) *
          Localization.mk (polyGen m₀ h₀) (⟨g ^ 1, 1, rfl⟩ : Submonoid.powers g) = 1 := by
        rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, ← Localization.mk_one,
          Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        exact ⟨1, by dsimp [g]; ring⟩
      rw [Localization.awayLift_mk _ _ _ _ hv, ← Localization.mk_one_eq_algebraMap,
        Localization.mk_pow, Localization.mk_mul, Localization.mk_eq_mk_iff,
        Localization.r_iff_exists]
      exact ⟨1, by dsimp [g]; ring⟩
    rw [hmap]; change ambShift (m₀ + m₁) _ _ = _
    rw [hwell _ n _ _ rfl, awayToLaur_mk]
    change ambShift (m₀ + m₁) n (a.1 * ((polyGen m₀ h₀) ^ n).1) = ambShift m₁ n a.1
    induction a.1 using AddMonoidAlgebra.induction_linear with
    | zero => simp [ambShift_zero]
    | add u v hu hv => rw [add_mul, ambShift_add, ambShift_add, hu, hv]
    | single p c =>
      rw [polyGen_pow_val, AddMonoidAlgebra.single_mul_single, mul_one, ambShift_single,
        ambShift_single]
      congr 1; change p.2 + n • m₀ - n • (m₀ + m₁) = p.2 - n • m₁; rw [smul_add]; abel

lemma overlap_step_in_dual (r₁ r₂ : Fin 10) :
    InDualCone (tauSet r₁)
      ((mP r₂ - mP r₁) - (mX (sigOf r₂) - mX (sigOf r₁))) := by
  have hdo : ∀ t : Fin 3, 0 ≤ dot ((mP r₂ - mP r₁) - (mX (sigOf r₂) - mX (sigOf r₁)))
      (ray (tau r₁ t)) := fun t => by
    rw [dot_sub_left, dot_sub_left, mP_dot_tau]
    by_cases hs2 : sigOf r₂ = 0
    · rw [hs2]
      by_cases hj0 : tau r₁ t = 0
      · have hd1 : dot (mX 0 - mX (sigOf r₁)) (ray 0) ≤ 1 := by
          fin_cases r₁ <;> simp [sigOf, mX, ray, dot]
        have hd2 : -11 ≤ dot (mP r₂) (ray 0) := by
          fin_cases r₂ <;> simp [sigOf] at hs2 <;> simp [mP, ray, dot]
        rw [hj0]; dsimp [gP]; omega
      · have hd1 : dot (mX 0 - mX (sigOf r₁)) (ray (tau r₁ t)) ≤ 0 := by
          fin_cases r₁ <;> fin_cases t <;> simp [tau] at hj0 <;> simp [sigOf, mX, tau, ray, dot]
        have hd2 : gP (tau r₁ t) ≤ dot (mP r₂) (ray (tau r₁ t)) :=
          (mem_LP_iff (mP r₂)).mp (mP_mem r₂) (tau r₁ t)
        omega
    · have hj : ∀ (j : Fin 5), j ≠ 0 →
          dot (mX j - mX (sigOf r₁)) (ray (tau r₁ t)) ≤
            dot (mP ⟨j.1 + 5, by omega⟩) (ray (tau r₁ t)) - gP (tau r₁ t) := by
        intro j hj
        fin_cases j
        · exact absurd rfl hj
        all_goals fin_cases r₁ <;> fin_cases t <;> simp [sigOf, mX, mP, gP, tau, ray, dot]
      have hr2 : (⟨(sigOf r₂).1 + 5, by omega⟩ : Fin 10) = r₂ := by
        fin_cases r₂ <;> simp [sigOf] at hs2 ⊢
      have h1 := hj (sigOf r₂) hs2; rw [hr2] at h1; exact sub_nonneg.mpr h1
  intro v hv
  simp only [tauSet, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · exact hdo 0
  · exact hdo 1
  · exact hdo 2

lemma awayPair_lift {L : Finset Vec} (m₀ m₁ : Vec) (h₀ : m₀ ∈ L) (h₁ : m₁ ∈ L)
    (hx : polyGen m₀ h₀ * polyGen m₁ h₁ = polyGen m₀ h₀ * polyGen m₁ h₁)
    {R : Type} [CommRing R] (ψR : R →+* Laur)
    (φ : Away (PolyGr L) (polyGen m₀ h₀) →+* R)
    (hφ : ∀ z, ψR (φ z) = awayToLaur m₀ h₀ z)
    (v : R)
    (hv : φ (Away.mk (PolyGr L) (polyGen_mem m₀ h₀) 1 (polyGen m₁ h₁) (polyGen_mem m₁ h₁)) * v = 1)
    (ψX : Away (PolyGr L) (polyGen m₀ h₀ * polyGen m₁ h₁) →+* Laur)
    (hψX_inj : Function.Injective ψX)
    (hψX0 : ∀ z, ψX (HomogeneousLocalization.awayMap (PolyGr L) (polyGen_mem m₁ h₁) hx z) =
      awayToLaur m₀ h₀ z)
    (hψX_mk : ∀ (n : ℕ) (a : PolyAlg L) (ha : a ∈ PolyGr L (n • 2)),
      ψX (Away.mk (PolyGr L) (polyGen_mul_mem m₀ m₁ h₀ h₁) n a ha) =
        ambShift (m₀ + m₁) n a.1) :
    ∃ Φ : Away (PolyGr L) (polyGen m₀ h₀ * polyGen m₁ h₁) →+* R,
      Φ.comp (HomogeneousLocalization.awayMap (PolyGr L) (polyGen_mem m₁ h₁) hx) = φ ∧
      ∀ w, ψR (Φ w) = ψX w := by
  let aX := HomogeneousLocalization.awayMap (PolyGr L) (polyGen_mem m₁ h₁) hx
  let mk1 := Away.mk (PolyGr L) (polyGen_mem m₀ h₀) 1 (polyGen m₁ h₁) (polyGen_mem m₁ h₁)
  let u : Rˣ := ⟨φ mk1, v, hv, by rw [mul_comm]; exact hv⟩
  let uinv : R := ↑(u⁻¹)
  have huv : φ mk1 * uinv = 1 := hv
  have haX_inj : Function.Injective aX := fun x y h =>
    awayToLaur_injective m₀ h₀ (by rw [← hψX0 x, ← hψX0 y, h])
  have hmk : ∀ w : Away (PolyGr L) (polyGen m₀ h₀ * polyGen m₁ h₁),
      ∃ (n : ℕ) (z : Away (PolyGr L) (polyGen m₀ h₀)), aX z = w * aX mk1 ^ n := fun w => by
    obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (PolyGr L) (polyGen_mul_mem m₀ m₁ h₀ h₁) w
    refine ⟨n, Away.mk (PolyGr L) (polyGen_mem m₀ h₀) (2 * n) a
      (by have he : n • 2 = (2 * n) • 1 := by simp only [smul_eq_mul]; omega
          exact he ▸ ha), hψX_inj ?_⟩
    rw [map_mul, hψX0, map_pow ψX, hψX0, hψX_mk, awayToLaur_mk, awayToLaur_mk]
    change ambShift m₀ (2 * n) a.1 =
      ambShift (m₀ + m₁) n a.1 * (ambShift m₀ 1 (AddMonoidAlgebra.single (1, m₁) 1)) ^ n
    rw [ambShift_single, one_smul, AddMonoidAlgebra.single_pow, one_pow]
    induction a.1 using AddMonoidAlgebra.induction_linear with
    | zero => simp [ambShift_zero]
    | add x y ihx ihy => rw [ambShift_add, ambShift_add, add_mul, ihx, ihy]
    | single p c =>
      rw [ambShift_single, ambShift_single, AddMonoidAlgebra.single_mul_single, mul_one]
      congr 1; simp only [two_mul, add_smul, smul_add, smul_sub]; abel
  let fn : Away (PolyGr L) (polyGen m₀ h₀ * polyGen m₁ h₁) → R := fun w =>
    φ (hmk w).choose_spec.choose * v ^ (hmk w).choose
  have hpow_c : ∀ k : ℕ, φ mk1 ^ k * v ^ k = 1 := fun k => by rw [← mul_pow, hv, one_pow]
  have hspec : ∀ w n z, aX z = w * aX mk1 ^ n → fn w = φ z * v ^ n := by
    intro w n z hz
    set n₀ := (hmk w).choose; set z₀ := (hmk w).choose_spec.choose
    have hz₀ : aX z₀ = w * aX mk1 ^ n₀ := (hmk w).choose_spec.choose_spec
    have heq : z₀ * mk1 ^ n = z * mk1 ^ n₀ :=
      haX_inj (by rw [map_mul aX, map_mul aX, map_pow aX, map_pow aX, hz₀, hz]; ring)
    have hm := congrArg (fun t => φ t * v ^ (n₀ + n)) heq
    rw [map_mul φ, map_mul φ, map_pow φ, map_pow φ, pow_add] at hm
    change φ z₀ * v ^ n₀ = φ z * v ^ n
    calc φ z₀ * v ^ n₀
        = φ z₀ * (φ mk1 ^ n * v ^ n) * v ^ n₀ := by rw [hpow_c n, mul_one]
      _ = φ z₀ * φ mk1 ^ n * (v ^ n₀ * v ^ n) := by ring
      _ = φ z * φ mk1 ^ n₀ * (v ^ n₀ * v ^ n) := hm
      _ = φ z * (φ mk1 ^ n₀ * v ^ n₀) * v ^ n := by ring
      _ = φ z * v ^ n := by rw [hpow_c n₀, mul_one]
  let Φ : Away (PolyGr L) (polyGen m₀ h₀ * polyGen m₁ h₁) →+* R :=
    { toFun := fn
      map_one' := by simpa using hspec 1 0 1 (by simp)
      map_zero' := by simpa using hspec 0 0 0 (by simp)
      map_mul' := fun x y => by
        obtain ⟨nx, zx, hzx⟩ := hmk x; obtain ⟨ny, zy, hzy⟩ := hmk y
        rw [hspec x nx zx hzx, hspec y ny zy hzy,
          hspec (x * y) (nx + ny) (zx * zy) (by rw [map_mul aX, hzx, hzy, pow_add]; ring),
          map_mul φ, pow_add]; ring
      map_add' := fun x y => by
        obtain ⟨nx, zx, hzx⟩ := hmk x; obtain ⟨ny, zy, hzy⟩ := hmk y
        rw [hspec x nx zx hzx, hspec y ny zy hzy,
          hspec (x + y) (nx + ny) (zx * mk1 ^ ny + zy * mk1 ^ nx)
            (by rw [map_add aX, map_mul aX, map_mul aX, map_pow aX, map_pow aX, hzx, hzy, pow_add]
                ring)]
        rw [map_add φ, map_mul φ, map_mul φ, map_pow φ, map_pow φ, pow_add]
        linear_combination φ zx * v ^ nx * hpow_c ny + φ zy * v ^ ny * hpow_c nx }
  have hΦaX : ∀ z, Φ (aX z) = φ z := fun z => by simpa [Φ] using hspec (aX z) 0 z (by simp)
  refine ⟨Φ, RingHom.ext hΦaX, fun w => ?_⟩
  obtain ⟨n, z, hz⟩ := hmk w
  have ha : Φ (aX z) = Φ w * φ mk1 ^ n := by
    change fn (aX z) = fn w * φ mk1 ^ n
    rw [hspec (aX z) 0 z (by simp), hspec w n z hz, pow_zero, mul_one, mul_assoc,
      mul_comm (v ^ n), hpow_c n, mul_one]
  have h1 := congrArg ψR ha
  have h2 := congrArg ψX hz
  rw [hΦaX, map_mul ψR, map_pow ψR, hφ, hφ] at h1
  rw [hψX0, map_mul ψX, map_pow ψX, hψX0] at h2
  have hne : awayToLaur m₀ h₀ mk1 ^ n ≠ 0 := pow_ne_zero n fun h0 => by
    have := congrArg (fun f : Laur => f.coeff (m₁ - m₀)) h0
    rw [awayToLaur_mk] at this
    change (ambShift m₀ 1 (AddMonoidAlgebra.single (1, m₁) 1)).coeff (m₁ - m₀) = 0 at this
    rw [ambShift_single, one_smul] at this
    change (Finsupp.single (m₁ - m₀) (1 : ℂ)) (m₁ - m₀) = 0 at this; simp at this
  exact mul_right_cancel₀ hne (h1.symm.trans h2)

lemma awayPair_inv_unit (r₁ r₂ : Fin 10)
    (ψP : Away (PolyGr LP)
      (polyGen (mP r₁) (mP_mem r₁) * polyGen (mP r₂) (mP_mem r₂)) →+* Laur)
    (hψP_inj : Function.Injective ψP)
    (hψP1 : ∀ z, ψP (HomogeneousLocalization.awayMap (PolyGr LP)
      (polyGen_mem (mP r₂) (mP_mem r₂)) rfl z) = awayToLaur (mP r₁) (mP_mem r₁) z) :
    ∃ v : Away (PolyGr LP) (polyGen (mP r₁) (mP_mem r₁) * polyGen (mP r₂) (mP_mem r₂)),
      HomogeneousLocalization.awayMap (PolyGr LP) (polyGen_mem (mP r₂) (mP_mem r₂)) rfl
        (fRing r₁ (Away.mk (PolyGr LX) (polyGen_mem (mX (sigOf r₁)) (mX_mem _)) 1
          (polyGen (mX (sigOf r₂)) (mX_mem _)) (polyGen_mem _ _))) * v = 1 := by
  let g₁ := polyGen (mP r₁) (mP_mem r₁); let g₂ := polyGen (mP r₂) (mP_mem r₂)
  let aP1 := HomogeneousLocalization.awayMap (PolyGr LP) (f := g₁)
    (polyGen_mem (mP r₂) (mP_mem r₂)) (x := g₁ * g₂) rfl
  let η := (mP r₂ - mP r₁) - (mX (sigOf r₂) - mX (sigOf r₁))
  have hη : InDualCone (tauSet r₁) η := overlap_step_in_dual r₁ r₂
  let mkG := Away.mk (PolyGr LP) (polyGen_mul_mem (mP r₁) (mP r₂) (mP_mem r₁) (mP_mem r₂))
    1 (g₁ ^ 2) (by simpa using SetLike.pow_mem_graded 2 (polyGen_mem (mP r₁) (mP_mem r₁)))
  refine ⟨aP1 ((uxRingEquiv r₁).symm (coneMon η hη)) * mkG, hψP_inj ?_⟩
  rw [map_mul, map_one, map_mul, hψP1, hψP1, fRing_laur, awayToLaur_mk]
  have hce : awayToLaur (mP r₁) (mP_mem r₁) ((uxRingEquiv r₁).symm (coneMon η hη)) =
      AddMonoidAlgebra.single η 1 := uxRingEquiv_symm_laur r₁ (coneMon η hη)
  have hmkG : ψP mkG = AddMonoidAlgebra.single (mP r₁ - mP r₂) 1 := by
    have h1 : aP1 (Away.mk (PolyGr LP) (polyGen_mem (mP r₁) (mP_mem r₁)) 1 g₂
        (polyGen_mem _ _)) * mkG = 1 := by
      obtain ⟨ψ', hψ'_inj, hψ'1, _, hψ'_mk⟩ :=
        awayPair_toLaur_injective (mP r₁) (mP r₂) (mP_mem r₁) (mP_mem r₂)
      refine hψ'_inj ?_
      rw [map_mul, map_one, hψ'1, awayToLaur_mk, hψ'_mk]
      change ambShift (mP r₁) 1 (AddMonoidAlgebra.single (1, mP r₂) 1) *
        ambShift (mP r₁ + mP r₂) 1 ((g₁ ^ 2).1) = 1
      rw [polyGen_pow_val, ambShift_single, ambShift_single,
        AddMonoidAlgebra.single_mul_single, one_mul]
      have : (mP r₂ - 1 • mP r₁) + (2 • mP r₁ - 1 • (mP r₁ + mP r₂)) = 0 := by
        simp only [one_smul, two_smul]; abel
      rw [this]; rfl
    have hm := congrArg (fun t => AddMonoidAlgebra.single (mP r₁ - mP r₂) (1 : ℂ) * ψP t) h1
    rw [map_mul, map_one, mul_one, hψP1, awayToLaur_mk] at hm
    change AddMonoidAlgebra.single (mP r₁ - mP r₂) 1 *
      (ambShift (mP r₁) 1 (AddMonoidAlgebra.single (1, mP r₂) 1) * ψP mkG) = _ at hm
    rw [ambShift_single, one_smul, ← mul_assoc, AddMonoidAlgebra.single_mul_single, one_mul,
      sub_add_sub_cancel, sub_self] at hm
    simpa [← AddMonoidAlgebra.one_def] using hm
  change ambShift (mX (sigOf r₁)) 1 (AddMonoidAlgebra.single (1, mX (sigOf r₂)) 1) * _ = 1
  rw [hce, hmkG, ambShift_single, one_smul, AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.single_mul_single, one_mul, one_mul]
  have : mX (sigOf r₂) - mX (sigOf r₁) + (η + (mP r₁ - mP r₂)) = 0 := by dsimp [η]; abel
  rw [this]; rfl

lemma awayPair_swap {L : Finset Vec} (m₀ m₁ : Vec) (h₀ : m₀ ∈ L) (h₁ : m₁ ∈ L) :
    ∃ sw : Away (PolyGr L) (polyGen m₀ h₀ * polyGen m₁ h₁) →+*
        Away (PolyGr L) (polyGen m₁ h₁ * polyGen m₀ h₀),
      (∀ (n : ℕ) (a : PolyAlg L) (ha : a ∈ PolyGr L (n • 2)),
        sw (Away.mk (PolyGr L) (polyGen_mul_mem m₀ m₁ h₀ h₁) n a ha) =
          Away.mk (PolyGr L) (polyGen_mul_mem m₁ m₀ h₁ h₀) n a ha) ∧
      sw.comp (HomogeneousLocalization.awayMap (PolyGr L) (polyGen_mem m₀ h₀) (mul_comm _ _)) =
        HomogeneousLocalization.awayMap (PolyGr L) (polyGen_mem m₀ h₀) rfl := by
  let h₁' := polyGen m₀ h₀; let h₂' := polyGen m₁ h₁
  have h1mem : (1 : PolyAlg L) ∈ PolyGr L 0 := SetLike.GradedOne.one_mem
  have hcomm1 : h₂' * h₁' = h₁' * h₂' * 1 := by ring
  let sw : Away (PolyGr L) (h₁' * h₂') →+* Away (PolyGr L) (h₂' * h₁') :=
    HomogeneousLocalization.awayMap (PolyGr L) h1mem hcomm1
  have hsw : ∀ (n : ℕ) (a : PolyAlg L) (ha : a ∈ PolyGr L (n • 2)),
      sw (Away.mk (PolyGr L) (polyGen_mul_mem m₀ m₁ h₀ h₁) n a ha) =
        Away.mk (PolyGr L) (polyGen_mul_mem m₁ m₀ h₁ h₀) n a ha := fun n a ha => by
    rw [HomogeneousLocalization.ext_iff_val, HomogeneousLocalization.val_awayMap,
      Away.val_mk, Away.val_mk]
    have hvB : (algebraMap (PolyAlg L) (Localization.Away (h₂' * h₁'))) (h₁' * h₂') *
        Localization.mk 1 (⟨(h₂' * h₁') ^ 1, 1, rfl⟩ : Submonoid.powers (h₂' * h₁')) = 1 := by
      rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, ← Localization.mk_one,
        Localization.mk_eq_mk_iff, Localization.r_iff_exists]; exact ⟨1, by dsimp; ring⟩
    rw [Localization.awayLift_mk _ _ _ _ hvB, ← Localization.mk_one_eq_algebraMap,
      Localization.mk_pow, Localization.mk_mul, Localization.mk_eq_mk_iff,
      Localization.r_iff_exists]
    exact ⟨1, by dsimp; ring⟩
  refine ⟨sw, hsw, ?_⟩
  obtain ⟨ψ', hψ'_inj, hψ'1, _, hψ'_mk⟩ := awayPair_toLaur_injective m₁ m₀ h₁ h₀
  let a2 : Away (PolyGr L) h₂' →+* Away (PolyGr L) (h₁' * h₂') :=
    HomogeneousLocalization.awayMap (PolyGr L) (polyGen_mem m₀ h₀) (mul_comm _ _)
  exact RingHom.ext fun z => hψ'_inj (by
    dsimp only [RingHom.coe_comp, Function.comp_apply]
    rw [hψ'1]
    obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (PolyGr L) (polyGen_mem m₁ h₁) z
    have ha2' : a2 (Away.mk (PolyGr L) (polyGen_mem m₁ h₁) n a ha) =
        Away.mk (PolyGr L) (polyGen_mul_mem m₀ m₁ h₀ h₁) n (a * h₁' ^ n) (by
          have h := SetLike.GradedMul.mul_mem ha
            (SetLike.pow_mem_graded n (polyGen_mem m₀ h₀))
          have he : n • 1 + n • 1 = n • 2 := by simp only [smul_eq_mul]; omega
          exact he ▸ h) := by
      rw [HomogeneousLocalization.ext_iff_val, HomogeneousLocalization.val_awayMap,
        Away.val_mk, Away.val_mk]
      have hvA : (algebraMap (PolyAlg L) (Localization.Away (h₁' * h₂'))) h₂' *
          Localization.mk h₁' (⟨(h₁' * h₂') ^ 1, 1, rfl⟩ : Submonoid.powers (h₁' * h₂')) = 1 := by
        rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, ← Localization.mk_one,
          Localization.mk_eq_mk_iff, Localization.r_iff_exists]; exact ⟨1, by dsimp; ring⟩
      rw [Localization.awayLift_mk _ _ _ _ hvA, ← Localization.mk_one_eq_algebraMap,
        Localization.mk_pow, Localization.mk_mul, Localization.mk_eq_mk_iff,
        Localization.r_iff_exists]
      exact ⟨1, by dsimp; ring⟩
    rw [ha2', hsw, hψ'_mk, awayToLaur_mk]
    change ambShift (m₁ + m₀) n (a.1 * (h₁' ^ n).1) = ambShift m₁ n a.1
    induction a.1 using AddMonoidAlgebra.induction_linear with
    | zero => simp [ambShift_zero]
    | add x y ihx ihy => rw [add_mul, ambShift_add, ambShift_add, ihx, ihy]
    | single p c =>
      rw [polyGen_pow_val, AddMonoidAlgebra.single_mul_single, mul_one, ambShift_single,
        ambShift_single]
      congr 1; change p.2 + n • m₀ - n • (m₁ + m₀) = p.2 - n • m₁
      rw [smul_add]; abel)

lemma fChart_ring_overlap (r₁ r₂ : Fin 10) :
    ∃ Φ : Away (PolyGr LX)
        (polyGen (mX (sigOf r₁)) (mX_mem _) * polyGen (mX (sigOf r₂)) (mX_mem _)) →+*
      Away (PolyGr LP) (polyGen (mP r₁) (mP_mem r₁) * polyGen (mP r₂) (mP_mem r₂)),
      Φ.comp (HomogeneousLocalization.awayMap (PolyGr LX)
        (polyGen_mem (mX (sigOf r₂)) (mX_mem _)) rfl) =
        (HomogeneousLocalization.awayMap (PolyGr LP)
          (polyGen_mem (mP r₂) (mP_mem r₂)) rfl).comp (fRing r₁) ∧
      Φ.comp (HomogeneousLocalization.awayMap (PolyGr LX)
        (polyGen_mem (mX (sigOf r₁)) (mX_mem _)) (mul_comm _ _)) =
        (HomogeneousLocalization.awayMap (PolyGr LP)
          (polyGen_mem (mP r₁) (mP_mem r₁)) (mul_comm _ _)).comp (fRing r₂) := by
  let g₁ := polyGen (mP r₁) (mP_mem r₁); let g₂ := polyGen (mP r₂) (mP_mem r₂)
  let j₁ := sigOf r₁; let j₂ := sigOf r₂
  let h₁ := polyGen (mX j₁) (mX_mem j₁); let h₂ := polyGen (mX j₂) (mX_mem j₂)
  let aP1 : Away (PolyGr LP) g₁ →+* Away (PolyGr LP) (g₁ * g₂) :=
    HomogeneousLocalization.awayMap (PolyGr LP) (polyGen_mem (mP r₂) (mP_mem r₂)) rfl
  let aP2 : Away (PolyGr LP) g₂ →+* Away (PolyGr LP) (g₁ * g₂) :=
    HomogeneousLocalization.awayMap (PolyGr LP) (polyGen_mem (mP r₁) (mP_mem r₁)) (mul_comm _ _)
  let aX2 : Away (PolyGr LX) h₂ →+* Away (PolyGr LX) (h₁ * h₂) :=
    HomogeneousLocalization.awayMap (PolyGr LX) (polyGen_mem (mX j₁) (mX_mem j₁)) (mul_comm _ _)
  obtain ⟨ψP, hψP_inj, hψP1, hψP2, hψP_mk⟩ :=
    awayPair_toLaur_injective (mP r₁) (mP r₂) (mP_mem r₁) (mP_mem r₂)
  obtain ⟨ψP', hψP'_inj, hψP'1, _, hψP'_mk⟩ :=
    awayPair_toLaur_injective (mP r₂) (mP r₁) (mP_mem r₂) (mP_mem r₁)
  obtain ⟨ψX, hψX_inj, hψX1, _, hψX_mk⟩ :=
    awayPair_toLaur_injective (mX j₁) (mX j₂) (mX_mem j₁) (mX_mem j₂)
  obtain ⟨ψX', hψX'_inj, hψX'1, _, hψX'_mk⟩ :=
    awayPair_toLaur_injective (mX j₂) (mX j₁) (mX_mem j₂) (mX_mem j₁)
  obtain ⟨swP, hswP, _⟩ := awayPair_swap (mP r₂) (mP r₁) (mP_mem r₂) (mP_mem r₁)
  obtain ⟨swX, hswX, hswapX⟩ := awayPair_swap (mX j₁) (mX j₂) (mX_mem j₁) (mX_mem j₂)
  obtain ⟨v1, hv1⟩ := awayPair_inv_unit r₁ r₂ ψP hψP_inj hψP1
  obtain ⟨v2', hv2'⟩ := awayPair_inv_unit r₂ r₁ ψP' hψP'_inj hψP'1
  have hv2 : aP2 (fRing r₂ (Away.mk (PolyGr LX) (polyGen_mem (mX j₂) (mX_mem j₂))
      1 h₁ (polyGen_mem _ _))) * swP v2' = 1 := hψP_inj (by
    have h2l := congrArg ψP' hv2'
    rw [map_mul, map_one, hψP'1] at h2l
    rw [map_mul, map_one, hψP2, ← h2l]; congr 1
    obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (PolyGr LP) (polyGen_mul_mem _ _ _ _) v2'
    rw [hswP, hψP_mk, hψP'_mk, add_comm (mP r₁) (mP r₂)])
  obtain ⟨Φ₁, hΦ₁, hΦ₁_laur⟩ := awayPair_lift (mX j₁) (mX j₂) (mX_mem j₁) (mX_mem j₂) rfl
    ψP (aP1.comp (fRing r₁)) (fun z => by dsimp; rw [hψP1, fRing_laur]) v1 hv1
    ψX hψX_inj hψX1 hψX_mk
  obtain ⟨Φ₂', hΦ₂', hΦ₂'_laur⟩ := awayPair_lift (mX j₂) (mX j₁) (mX_mem j₂) (mX_mem j₁) rfl
    ψP (aP2.comp (fRing r₂)) (fun z => by dsimp; rw [hψP2, fRing_laur]) (swP v2') hv2
    ψX' hψX'_inj hψX'1 hψX'_mk
  have hΦ₂ : (Φ₂'.comp swX).comp aX2 = aP2.comp (fRing r₂) := by
    rw [RingHom.comp_assoc, hswapX, hΦ₂']
  have hΦ_eq : Φ₁ = Φ₂'.comp swX := RingHom.ext fun w => hψP_inj (by
    dsimp only [RingHom.coe_comp, Function.comp_apply]
    rw [hΦ₁_laur, hΦ₂'_laur]
    obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (PolyGr LX) (polyGen_mul_mem _ _ _ _) w
    rw [hswX, hψX_mk, hψX'_mk, add_comm (mX j₁) (mX j₂)])
  exact ⟨Φ₁, hΦ₁, hΦ_eq ▸ hΦ₂⟩

lemma proj_chart_overlap {A B σ τ : Type} [CommRing A] [CommRing B]
    [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
    (𝒜 : ℕ → σ) (ℬ : ℕ → τ) [GradedRing 𝒜] [GradedRing ℬ]
    {g₁ g₂ : A} (hg₁ : g₁ ∈ 𝒜 1) (hg₂ : g₂ ∈ 𝒜 1)
    {h₁ h₂ : B} (hh₁ : h₁ ∈ ℬ 1) (hh₂ : h₂ ∈ ℬ 1)
    (f₁ : Away ℬ h₁ →+* Away 𝒜 g₁) (f₂ : Away ℬ h₂ →+* Away 𝒜 g₂)
    (Φ : Away ℬ (h₁ * h₂) →+* Away 𝒜 (g₁ * g₂))
    (hΦ₁ : Φ.comp (HomogeneousLocalization.awayMap ℬ hh₂ rfl) =
      (HomogeneousLocalization.awayMap 𝒜 hg₂ rfl).comp f₁)
    (hΦ₂ : Φ.comp (HomogeneousLocalization.awayMap ℬ hh₁ (mul_comm h₁ h₂)) =
      (HomogeneousLocalization.awayMap 𝒜 hg₁ (mul_comm g₁ g₂)).comp f₂) :
    let U₁ := Proj.basicOpen 𝒜 g₁
    let U₂ := Proj.basicOpen 𝒜 g₂
    let c₁ : (U₁ : Scheme) ⟶ Proj ℬ :=
      (Proj.basicOpenIsoSpec 𝒜 g₁ hg₁ Nat.one_pos).hom ≫
        Spec.map (CommRingCat.ofHom f₁) ≫ Proj.awayι ℬ h₁ hh₁ Nat.one_pos
    let c₂ : (U₂ : Scheme) ⟶ Proj ℬ :=
      (Proj.basicOpenIsoSpec 𝒜 g₂ hg₂ Nat.one_pos).hom ≫
        Spec.map (CommRingCat.ofHom f₂) ≫ Proj.awayι ℬ h₂ hh₂ Nat.one_pos
    Limits.pullback.fst U₁.ι U₂.ι ≫ c₁ = Limits.pullback.snd U₁.ι U₂.ι ≫ c₂ := by
  intro U₁ U₂ c₁ c₂
  let e1 := Proj.basicOpenIsoSpec 𝒜 g₁ hg₁ Nat.one_pos
  let e2 := Proj.basicOpenIsoSpec 𝒜 g₂ hg₂ Nat.one_pos
  let aw1 := Proj.awayι 𝒜 g₁ hg₁ Nat.one_pos
  let aw2 := Proj.awayι 𝒜 g₂ hg₂ Nat.one_pos
  let pA := Proj.pullbackAwayιIso 𝒜 hg₁ Nat.one_pos hg₂ Nat.one_pos (x := g₁ * g₂) rfl
  have he1 : e1.hom ≫ aw1 = U₁.ι := e1.hom_inv_id_assoc U₁.ι
  have he2 : e2.hom ≫ aw2 = U₂.ι := e2.hom_inv_id_assoc U₂.ι
  let pbFrom : Limits.pullback U₁.ι U₂.ι ⟶ Limits.pullback aw1 aw2 :=
    Limits.pullback.lift (Limits.pullback.fst U₁.ι U₂.ι ≫ e1.hom)
      (Limits.pullback.snd U₁.ι U₂.ι ≫ e2.hom)
      (by rw [Category.assoc, Category.assoc, he1, he2, Limits.pullback.condition])
  have hi1 : e1.inv ≫ U₁.ι = aw1 := rfl
  have hi2 : e2.inv ≫ U₂.ι = aw2 := rfl
  let pbTo : Limits.pullback aw1 aw2 ⟶ Limits.pullback U₁.ι U₂.ι :=
    Limits.pullback.lift (Limits.pullback.fst aw1 aw2 ≫ e1.inv)
      (Limits.pullback.snd aw1 aw2 ≫ e2.inv)
      (by rw [Category.assoc, Category.assoc, hi1, hi2, Limits.pullback.condition])
  have hpb_id : pbFrom ≫ pbTo = 𝟙 _ := Limits.pullback.hom_ext
    (by rw [Category.assoc, Limits.pullback.lift_fst, ← Category.assoc,
          Limits.pullback.lift_fst, Category.assoc, e1.hom_inv_id, Category.comp_id,
          Category.id_comp])
    (by rw [Category.assoc, Limits.pullback.lift_snd, ← Category.assoc,
          Limits.pullback.lift_snd, Category.assoc, e2.hom_inv_id, Category.comp_id,
          Category.id_comp])
  suffices hspec : pA.inv ≫ pbTo ≫ Limits.pullback.fst U₁.ι U₂.ι ≫ c₁ =
      pA.inv ≫ pbTo ≫ Limits.pullback.snd U₁.ι U₂.ι ≫ c₂ by
    have h0 := pbFrom ≫= pA.hom ≫= hspec
    simpa only [Iso.hom_inv_id_assoc, ← Category.assoc pbFrom pbTo, hpb_id, Category.id_comp,
      Category.assoc] using h0
  have hfst : pA.inv ≫ (pbTo ≫ Limits.pullback.fst U₁.ι U₂.ι) ≫ e1.hom =
      Spec.map (CommRingCat.ofHom (HomogeneousLocalization.awayMap 𝒜 hg₂ rfl)) := by
    rw [Limits.pullback.lift_fst, Category.assoc, e1.inv_hom_id, Category.comp_id]
    exact Proj.pullbackAwayιIso_inv_fst 𝒜 hg₁ Nat.one_pos hg₂ Nat.one_pos rfl
  have hsnd : pA.inv ≫ (pbTo ≫ Limits.pullback.snd U₁.ι U₂.ι) ≫ e2.hom =
      Spec.map (CommRingCat.ofHom
        (HomogeneousLocalization.awayMap 𝒜 hg₁ (mul_comm g₁ g₂))) := by
    rw [Limits.pullback.lift_snd, Category.assoc, e2.inv_hom_id, Category.comp_id]
    exact Proj.pullbackAwayιIso_inv_snd 𝒜 hg₁ Nat.one_pos hg₂ Nat.one_pos rfl
  have hh12 : h₁ * h₂ ∈ ℬ (1 + 1) := SetLike.GradedMul.mul_mem hh₁ hh₂
  have hX1 : Spec.map (CommRingCat.ofHom (HomogeneousLocalization.awayMap ℬ hh₂ rfl)) ≫
      Proj.awayι ℬ h₁ hh₁ Nat.one_pos =
      Proj.awayι ℬ (h₁ * h₂) hh12 (by omega) :=
    Proj.SpecMap_awayMap_awayι ℬ (f_deg := hh₁) (g_deg := hh₂) (hm := Nat.one_pos)
      (x := h₁ * h₂) (hx := rfl)
  have hX2 : Spec.map (CommRingCat.ofHom
        (HomogeneousLocalization.awayMap ℬ hh₁ (mul_comm h₁ h₂))) ≫
      Proj.awayι ℬ h₂ hh₂ Nat.one_pos =
      Proj.awayι ℬ (h₁ * h₂) hh12 (by omega) :=
    Proj.SpecMap_awayMap_awayι ℬ (f_deg := hh₂) (g_deg := hh₁) (hm := Nat.one_pos)
      (x := h₁ * h₂) (hx := mul_comm h₁ h₂)
  have h1eq : pA.inv ≫ pbTo ≫ Limits.pullback.fst U₁.ι U₂.ι ≫ c₁ =
      Spec.map (CommRingCat.ofHom Φ) ≫ Proj.awayι ℬ (h₁ * h₂) hh12 (by omega) := by
    have ha : pA.inv ≫ pbTo ≫ Limits.pullback.fst U₁.ι U₂.ι ≫ c₁ =
        ((pA.inv ≫ (pbTo ≫ Limits.pullback.fst U₁.ι U₂.ι) ≫ e1.hom) ≫
          Spec.map (CommRingCat.ofHom f₁)) ≫ Proj.awayι ℬ h₁ hh₁ Nat.one_pos := by
      simp only [c₁, e1, Category.assoc]
    rw [ha, hfst, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← hΦ₁,
      CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, hX1]
  have h2eq : pA.inv ≫ pbTo ≫ Limits.pullback.snd U₁.ι U₂.ι ≫ c₂ =
      Spec.map (CommRingCat.ofHom Φ) ≫ Proj.awayι ℬ (h₁ * h₂) hh12 (by omega) := by
    have ha : pA.inv ≫ pbTo ≫ Limits.pullback.snd U₁.ι U₂.ι ≫ c₂ =
        ((pA.inv ≫ (pbTo ≫ Limits.pullback.snd U₁.ι U₂.ι) ≫ e2.hom) ≫
          Spec.map (CommRingCat.ofHom f₂)) ≫ Proj.awayι ℬ h₂ hh₂ Nat.one_pos := by
      simp only [c₂, e2, Category.assoc]
    rw [ha, hsnd, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← hΦ₂,
      CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, hX2]
  exact h1eq.trans h2eq.symm

lemma fChart_overlap (r₁ r₂ : Fin 10) :
    Limits.pullback.fst (UX r₁).ι (UX r₂).ι ≫ fChart r₁ =
      Limits.pullback.snd (UX r₁).ι (UX r₂).ι ≫ fChart r₂ := by
  obtain ⟨Φ, hΦ₁, hΦ₂⟩ := fChart_ring_overlap r₁ r₂
  exact proj_chart_overlap (PolyGr LP) (PolyGr LX)
    (polyGen_mem (mP r₁) (mP_mem r₁)) (polyGen_mem (mP r₂) (mP_mem r₂))
    (polyGen_mem (mX (sigOf r₁)) (mX_mem _)) (polyGen_mem (mX (sigOf r₂)) (mX_mem _))
    (fRing r₁) (fRing r₂) Φ hΦ₁ hΦ₂

noncomputable def fMor : XPScheme ⟶ XScheme :=
  (XPScheme.openCoverOfIsOpenCover UX uxCover).glueMorphisms fChart fChart_overlap

lemma ι_fMor (r : Fin 10) : (UX r).ι ≫ fMor = fChart r :=
  (XPScheme.openCoverOfIsOpenCover UX uxCover).ι_glueMorphisms fChart fChart_overlap r

lemma proj_chart_over {k A B σ τ : Type} [CommRing k] [CommRing A] [CommRing B]
    [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
    (𝒜 : ℕ → σ) (ℬ : ℕ → τ) [GradedRing 𝒜] [GradedRing ℬ]
    {g : A} (hg : g ∈ 𝒜 1) {h : B} (hh : h ∈ ℬ 1)
    (φA : k →+* 𝒜 0) (φB : k →+* ℬ 0) (f : Away ℬ h →+* Away 𝒜 g)
    (hcomm : f.comp ((fromZeroRingHom ℬ (Submonoid.powers h)).comp φB) =
      (fromZeroRingHom 𝒜 (Submonoid.powers g)).comp φA) :
    ((Proj.basicOpenIsoSpec 𝒜 g hg Nat.one_pos).hom ≫
      Spec.map (CommRingCat.ofHom f) ≫ Proj.awayι ℬ h hh Nat.one_pos) ≫
      (Proj.toSpecZero ℬ ≫ Spec.map (CommRingCat.ofHom φB)) =
    (Proj.basicOpen 𝒜 g).ι ≫ (Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom φA)) := by
  let e := Proj.basicOpenIsoSpec 𝒜 g hg Nat.one_pos
  rw [← cancel_epi e.inv]
  have htB : Proj.awayι ℬ h hh Nat.one_pos ≫ Proj.toSpecZero ℬ =
      Spec.map (CommRingCat.ofHom (fromZeroRingHom ℬ (Submonoid.powers h))) :=
    Proj.awayι_toSpecZero ℬ (f := h) hh Nat.one_pos
  have htA : Proj.awayι 𝒜 g hg Nat.one_pos ≫ Proj.toSpecZero 𝒜 =
      Spec.map (CommRingCat.ofHom (fromZeroRingHom 𝒜 (Submonoid.powers g))) :=
    Proj.awayι_toSpecZero 𝒜 (f := g) hg Nat.one_pos
  have h1 : e.inv ≫ ((e.hom ≫ Spec.map (CommRingCat.ofHom f) ≫ Proj.awayι ℬ h hh Nat.one_pos) ≫
      (Proj.toSpecZero ℬ ≫ Spec.map (CommRingCat.ofHom φB))) =
      Spec.map (CommRingCat.ofHom
        (f.comp ((fromZeroRingHom ℬ (Submonoid.powers h)).comp φB))) := by
    have ha : e.inv ≫ ((e.hom ≫ Spec.map (CommRingCat.ofHom f) ≫ Proj.awayι ℬ h hh Nat.one_pos) ≫
        (Proj.toSpecZero ℬ ≫ Spec.map (CommRingCat.ofHom φB))) =
        Spec.map (CommRingCat.ofHom f) ≫
          ((Proj.awayι ℬ h hh Nat.one_pos ≫ Proj.toSpecZero ℬ) ≫
            Spec.map (CommRingCat.ofHom φB)) := by
      simp only [Category.assoc, e.inv_hom_id_assoc]
    rw [ha, htB, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have h2 : e.inv ≫ ((Proj.basicOpen 𝒜 g).ι ≫
      (Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom φA))) =
      Spec.map (CommRingCat.ofHom ((fromZeroRingHom 𝒜 (Submonoid.powers g)).comp φA)) := by
    have he : e.inv ≫ (Proj.basicOpen 𝒜 g).ι = Proj.awayι 𝒜 g hg Nat.one_pos := rfl
    have ha : e.inv ≫ ((Proj.basicOpen 𝒜 g).ι ≫
        (Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom φA))) =
        (Proj.awayι 𝒜 g hg Nat.one_pos ≫ Proj.toSpecZero 𝒜) ≫
          Spec.map (CommRingCat.ofHom φA) := by
      rw [← Category.assoc e.inv, he]; simp only [Category.assoc]
    rw [ha, htA, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rw [h1, h2, hcomm]

lemma fromZero_awayToLaur {L : Finset Vec} (m₀ : Vec) (hm₀ : m₀ ∈ L) (c : ℂ) :
    awayToLaur m₀ hm₀ (fromZeroRingHom (PolyGr L) (Submonoid.powers (polyGen m₀ hm₀))
      (algebraMap ℂ (PolyGr L 0) c)) = algebraMap ℂ Laur c := by
  have hmk : fromZeroRingHom (PolyGr L) (Submonoid.powers (polyGen m₀ hm₀))
      (algebraMap ℂ (PolyGr L 0) c) =
      Away.mk (PolyGr L) (polyGen_mem m₀ hm₀) 0 (algebraMap ℂ (PolyGr L 0) c).1
        (by simpa only [zero_smul] using (algebraMap ℂ (PolyGr L 0) c).2) := by
    rw [HomogeneousLocalization.ext_iff_val, Away.val_mk]; rfl
  have hval : (algebraMap ℂ (PolyGr L 0) c).1.1 = AddMonoidAlgebra.single (0, 0) c := by
    have hsm : algebraMap ℂ (PolyGr L 0) c = c • (1 : PolyGr L 0) :=
      Algebra.algebraMap_eq_smul_one c
    rw [hsm]; change (c • (1 : Amb)) = _
    rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.smul_single', mul_one]; rfl
  rw [hmk, awayToLaur_mk, hval, ambShift_single]; simp

lemma fMor_over_ring (r : Fin 10) :
    (fRing r).comp ((fromZeroRingHom (PolyGr LX)
        (Submonoid.powers (polyGen (mX (sigOf r)) (mX_mem _)))).comp
      (algebraMap ℂ (PolyGr LX 0))) =
    (fromZeroRingHom (PolyGr LP) (Submonoid.powers (polyGen (mP r) (mP_mem r)))).comp
      (algebraMap ℂ (PolyGr LP 0)) :=
  RingHom.ext fun c => awayToLaur_injective (mP r) (mP_mem r) (by
    simp only [RingHom.coe_comp, Function.comp_apply, fRing_laur, fromZero_awayToLaur])

lemma fMor_over : fMor ≫ sX = sXP := by
  refine Scheme.Cover.hom_ext (XPScheme.openCoverOfIsOpenCover UX uxCover) _ _ fun r => ?_
  let r' : Fin 10 := r
  exact (Category.assoc (UX r').ι fMor sX).symm.trans
    (((ι_fMor r') =≫ sX).trans (proj_chart_over (PolyGr LP) (PolyGr LX)
      (polyGen_mem (mP r') (mP_mem r')) (polyGen_mem (mX (sigOf r')) (mX_mem _))
      (algebraMap ℂ (PolyGr LP 0)) (algebraMap ℂ (PolyGr LX 0)) (fRing r') (fMor_over_ring r')))

lemma fMor_isProjective : IsProjectiveOver sX fMor := by
  obtain ⟨n, iP, hci, hiP⟩ := polyScheme_closedImmersion_proj LP ⟨mP 0, mP_mem 0⟩
  let ι : XPScheme ⟶ Limits.pullback (projSpaceToSpec ℂ n) sX :=
    Limits.pullback.lift iP fMor (hiP.trans fMor_over.symm)
  have hfst : ι ≫ Limits.pullback.fst (projSpaceToSpec ℂ n) sX = iP :=
    Limits.pullback.lift_fst _ _ _
  have : IsClosedImmersion (ι ≫ Limits.pullback.fst (projSpaceToSpec ℂ n) sX) := hfst.symm ▸ hci
  have : IsClosedImmersion ι :=
    IsClosedImmersion.of_comp ι (Limits.pullback.fst (projSpaceToSpec ℂ n) sX)
  exact ⟨n, ι, inferInstance, Limits.pullback.lift_snd _ _ _⟩

lemma outer_iso (j : Fin 4) :
    let r : Fin 10 := ⟨j.1 + 6, by omega⟩
    let jx : Fin 5 := ⟨j.1 + 1, by omega⟩
    ∃ h : UX r ≤ fMor ⁻¹ᵁ VX jx, IsIso (fMor.resLE (VX jx) (UX r) h) := by
  intro r jx
  have hsig : sigOf r = jx := by fin_cases j <;> rfl
  have hset : sigSet jx = tauSet r := by
    fin_cases j <;> simp [r, jx, sigSet, tauSet, tau]
  have hbi : Function.Bijective (coneIncl r) :=
    ⟨fun a b h => Subtype.ext (congrArg (fun z : ConeAlg (tauSet r) => z.1) h),
     fun b => ⟨⟨b.1, fun m hm => by rw [hsig, hset]; exact b.2 m hm⟩, rfl⟩⟩
  have hle : UX r ≤ fMor ⁻¹ᵁ VX jx := by
    intro x hx
    change ((UX r).ι ≫ fMor) ⟨x, hx⟩ ∈ VX jx
    rw [ι_fMor, fChart_eq_iso]
    rw [← hsig]; exact Subtype.prop _
  refine ⟨hle, ?_⟩
  have : IsIso (CommRingCat.ofHom (coneIncl r)) :=
    (ConcreteCategory.isIso_iff_bijective (CommRingCat.ofHom (coneIncl r))).mpr hbi
  have hres : fMor.resLE (VX jx) (UX r) hle =
      (uxIso r).hom ≫ Spec.map (CommRingCat.ofHom (coneIncl r)) ≫
        (vxIso (sigOf r)).inv ≫ (XScheme.isoOfEq (by rw [hsig])).hom := by
    rw [← cancel_mono (VX jx).ι]
    simp only [Scheme.Hom.resLE_comp_ι, ι_fMor, fChart_eq_iso, Category.assoc,
      Scheme.isoOfEq_hom_ι]
  rw [hres]; infer_instance

lemma fMor_isBirational : IsBirationalMorphism fMor := by
  obtain ⟨hle, hiso⟩ := outer_iso 0
  have hneU : (UX 6 : Set XPScheme).Nonempty := by
    have : Nonempty (Spec (.of (ConeAlg (tauSet 6)))) := inferInstance
    exact ⟨(UX 6).ι ((uxIso 6).inv (Classical.arbitrary _)), Subtype.prop _⟩
  have hneV : (VX 1 : Set XScheme).Nonempty := by
    have : Nonempty (Spec (.of (ConeAlg (sigSet 1)))) := inferInstance
    exact ⟨(VX 1).ι ((vxIso 1).inv (Classical.arbitrary _)), Subtype.prop _⟩
  exact ⟨UX 6, VX 1, hle, hneU, hneV, hiso⟩

/-! ### Section 4b: Vertex `p₀`, `Exc(f) = f⁻¹({p₀})`, and Effective Cartier Divisor `E₀` -/

lemma single_coeff_same {G : Type} [DecidableEq G] (u : G) (c : ℂ) :
    (AddMonoidAlgebra.single u c : AddMonoidAlgebra ℂ G).coeff u = c :=
  Finsupp.single_eq_same

lemma single_coeff_ne {G : Type} [DecidableEq G] {u v : G} (c : ℂ) (h : v ≠ u) :
    (AddMonoidAlgebra.single u c : AddMonoidAlgebra ℂ G).coeff v = 0 := by
  change Finsupp.single u c v = 0; rw [Finsupp.single_apply, if_neg (Ne.symm h)]

lemma laur_as_sum (f : Laur) :
    f = ∑ u ∈ f.coeff.support, AddMonoidAlgebra.single u (f.coeff u) := by
  ext v
  have hcf : ∀ (T : Finset Vec) (F : Vec → Laur),
      (∑ x ∈ T, F x).coeff v = ∑ x ∈ T, (F x).coeff v := fun T F =>
    Finset.induction_on T rfl fun x s hxs ih => by
      rw [Finset.sum_insert hxs, Finset.sum_insert hxs, ← ih]; rfl
  change f.coeff v = (∑ u ∈ f.coeff.support, AddMonoidAlgebra.single u (f.coeff u)).coeff v
  rw [hcf]
  by_cases hv : v ∈ f.coeff.support
  · rw [Finset.sum_eq_single (a := v) (fun u _ huv => single_coeff_ne _ (Ne.symm huv))
      (fun h => absurd hv h), single_coeff_same]
  · rw [Finsupp.notMem_support_iff.mp hv]
    exact (Finset.sum_eq_zero fun u hu =>
      single_coeff_ne _ fun hvu => hv (by have he : v = u := hvu; rwa [he])).symm

lemma single_support_subset {G : Type} [DecidableEq G] {u v : G} {c : ℂ}
    (hv : v ∈ (AddMonoidAlgebra.single u c : AddMonoidAlgebra ℂ G).coeff.support) :
    v ∈ ({u} : Finset G) := by
  rw [Finset.mem_singleton]
  by_contra hne
  exact (Finsupp.mem_support_iff.mp hv) (single_coeff_ne c hne)

lemma laur_support_single_ne_zero (u : Vec) {c : ℂ} (hc : c ≠ 0) :
    (AddMonoidAlgebra.single u c : Laur).coeff.support = {u} := by
  ext v
  rw [Finsupp.mem_support_iff, Finset.mem_singleton]
  by_cases h : v = u
  · subst h; rw [single_coeff_same]; exact ⟨fun _ => rfl, fun _ => hc⟩
  · rw [single_coeff_ne c h]; exact ⟨fun h' => absurd rfl h', fun h' => absurd h' h⟩

lemma inDualCone_add {S : Finset Vec} {u v : Vec} (hu : InDualCone S u) (hv : InDualCone S v) :
    InDualCone S (u + v) := fun w hw => by rw [dot_add_left]; linarith [hu w hw, hv w hw]

lemma inDualCone_nsmul {S : Finset Vec} (n : ℕ) {u : Vec} (hu : InDualCone S u) :
    InDualCone S (n • u) := by
  induction n with
  | zero => intro w _; simp [dot]
  | succ k ih => rw [succ_nsmul]; exact inDualCone_add ih hu

lemma sigSet0_pointed {u : Vec} (h1 : InDualCone (sigSet 0) u) (h2 : InDualCone (sigSet 0) (-u)) :
    u = 0 := by
  have a1 : 0 ≤ u 2 := by simpa [dot, ray] using h1 (ray 1) (by simp [sigSet])
  have a2 : 0 ≤ u 0 + u 2 := by simpa [dot, ray] using h1 (ray 2) (by simp [sigSet])
  have a4 : 0 ≤ u 1 + u 2 := by simpa [dot, ray] using h1 (ray 4) (by simp [sigSet])
  have b1 : 0 ≤ -u 2 := by simpa [dot, ray] using h2 (ray 1) (by simp [sigSet])
  have b2 : 0 ≤ -u 0 - u 2 := by simpa [dot, ray] using h2 (ray 2) (by simp [sigSet])
  have b4 : 0 ≤ -u 1 - u 2 := by simpa [dot, ray] using h2 (ray 4) (by simp [sigSet])
  ext i; fin_cases i
  · change u 0 = 0; omega
  · change u 1 = 0; omega
  · change u 2 = 0; omega

noncomputable def coneAug0 : ConeAlg (sigSet 0) →+* ℂ where
  toFun a := a.1.coeff 0
  map_one' := by change (Finsupp.single (0 : Vec) (1 : ℂ)) 0 = 1; simp
  map_zero' := rfl
  map_add' a b := Finsupp.add_apply a.1.coeff b.1.coeff 0
  map_mul' a b := by
    change (a.1 * b.1).coeff 0 = a.1.coeff 0 * b.1.coeff 0
    have hmul : a.1 * b.1 =
        ∑ u ∈ a.1.coeff.support, ∑ v ∈ b.1.coeff.support,
          AddMonoidAlgebra.single (u + v) (a.1.coeff u * b.1.coeff v) := by
      conv_lhs =>
        rw [show a.1 = ∑ u ∈ a.1.coeff.support, AddMonoidAlgebra.single u (a.1.coeff u) from
              laur_as_sum a.1,
            show b.1 = ∑ v ∈ b.1.coeff.support, AddMonoidAlgebra.single v (b.1.coeff v) from
              laur_as_sum b.1,
            Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by rw [AddMonoidAlgebra.single_mul_single]
    have hcf : ∀ (T : Finset Vec) (F : Vec → Laur),
        (∑ x ∈ T, F x).coeff 0 = ∑ x ∈ T, (F x).coeff 0 := fun T F =>
      Finset.induction_on T rfl fun x s hxs ih => by
        rw [Finset.sum_insert hxs, Finset.sum_insert hxs, ← ih]; rfl
    rw [hmul, hcf]
    simp_rw [hcf]
    have hterm : ∀ u ∈ a.1.coeff.support, ∀ v ∈ b.1.coeff.support,
        (AddMonoidAlgebra.single (u + v) (a.1.coeff u * b.1.coeff v)).coeff 0 =
          if u = 0 ∧ v = 0 then a.1.coeff 0 * b.1.coeff 0 else 0 := by
      intro u hu v hv
      by_cases huv : u + v = 0
      · have hnv : v = -u := eq_neg_of_add_eq_zero_right huv
        have hu0 : u = 0 := sigSet0_pointed (a.2 u hu) (hnv ▸ b.2 v hv)
        have hv0 : v = 0 := by rw [hnv, hu0, neg_zero]
        subst hu0; subst hv0; simp only [and_self, ↓reduceIte, add_zero]
        change (Finsupp.single (0 : Vec) (a.1.coeff 0 * b.1.coeff 0)) 0 = _; simp
      · have hne : ¬ (u = 0 ∧ v = 0) := fun ⟨h1, h2⟩ => huv (by rw [h1, h2, add_zero])
        rw [if_neg hne]
        exact Finsupp.single_eq_of_ne (Ne.symm huv)
    calc ∑ u ∈ a.1.coeff.support, ∑ v ∈ b.1.coeff.support,
            (AddMonoidAlgebra.single (u + v) (a.1.coeff u * b.1.coeff v)).coeff 0
        = ∑ u ∈ a.1.coeff.support, ∑ v ∈ b.1.coeff.support,
            (if u = 0 ∧ v = 0 then a.1.coeff 0 * b.1.coeff 0 else 0) :=
          Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => hterm u hu v hv
      _ = a.1.coeff 0 * b.1.coeff 0 := by
          by_cases ha0 : (0 : Vec) ∈ a.1.coeff.support
          · rw [Finset.sum_eq_single 0 (fun u _ hu => Finset.sum_eq_zero fun v _ => by simp [hu])
              (fun h => absurd ha0 h)]
            by_cases hb0 : (0 : Vec) ∈ b.1.coeff.support
            · rw [Finset.sum_eq_single 0 (fun v _ hv => by simp [hv]) (fun h => absurd hb0 h)]
              simp
            · rw [Finset.sum_eq_zero fun v hv => by
                have hv0 : v ≠ 0 := fun h => hb0 (h ▸ hv); simp [hv0],
                Finsupp.notMem_support_iff.mp hb0, mul_zero]
          · rw [Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v _ => by
                have hu0 : u ≠ 0 := fun h => ha0 (h ▸ hu); simp [hu0],
              Finsupp.notMem_support_iff.mp ha0, zero_mul]

lemma coneAug0_surjective : Function.Surjective coneAug0 := fun c =>
  ⟨algebraMap ℂ (ConeAlg (sigSet 0)) c, by
    change (Finsupp.single (0 : Vec) c) 0 = c; simp⟩

noncomputable def p₀Spec : Spec (.of (ConeAlg (sigSet 0))) :=
  ⟨RingHom.ker coneAug0, RingHom.ker_isPrime coneAug0⟩

noncomputable def p₀ : XScheme := (VX 0).ι ((vxIso 0).inv p₀Spec)

lemma p₀_mem_VX0 : p₀ ∈ VX 0 := Subtype.prop _

lemma coneMon_mul {S : Finset Vec} (u v : Vec) (hu : InDualCone S u) (hv : InDualCone S v) :
    coneMon u hu * coneMon v hv = coneMon (u + v) (inDualCone_add hu hv) :=
  Subtype.ext (by change AddMonoidAlgebra.single u 1 * AddMonoidAlgebra.single v 1 =
                    AddMonoidAlgebra.single (u + v) 1
                  rw [AddMonoidAlgebra.single_mul_single, one_mul])

lemma coneMon_pow {S : Finset Vec} (u : Vec) (hu : InDualCone S u) (n : ℕ) :
    coneMon u hu ^ n = coneMon (n • u) (inDualCone_nsmul n hu) := by
  induction n with
  | zero => apply Subtype.ext; change (1 : Laur) = AddMonoidAlgebra.single (0 • u) 1; rw [zero_smul]; rfl
  | succ k ih =>
    rw [pow_succ, ih, coneMon_mul]; apply Subtype.ext
    change AddMonoidAlgebra.single (k • u + u) 1 = AddMonoidAlgebra.single ((k + 1) • u) 1
    rw [succ_nsmul]

lemma mX_pos_dual (j : Fin 4) : InDualCone (sigSet 0) (mX ⟨j.1 + 1, by omega⟩) := by
  have h := mX_cone 0 (mX ⟨j.1 + 1, by omega⟩) (mX_mem _)
  have hsub : mX ⟨j.1 + 1, by omega⟩ - mX 0 = mX ⟨j.1 + 1, by omega⟩ := by
    ext i; fin_cases i <;> simp [mX]
  rwa [hsub] at h

lemma p₀Spec_iff (q : Spec (.of (ConeAlg (sigSet 0)))) :
    q = p₀Spec ↔ ∀ j : Fin 4, coneMon (mX ⟨j.1 + 1, by omega⟩) (mX_pos_dual j) ∈ q.asIdeal := by
  refine ⟨fun h j => by
    subst h
    refine Finsupp.single_eq_of_ne ?_
    intro h0
    have hne : mX ⟨j.1 + 1, by omega⟩ ≠ 0 := by
      fin_cases j
      · intro hc; have := congrFun hc 1; simp [mX] at this
      · intro hc; have := congrFun hc 0; simp [mX] at this
      · intro hc; have := congrFun hc 1; simp [mX] at this
      · intro hc; have := congrFun hc 0; simp [mX] at this
    exact hne h0.symm, fun hall => ?_⟩
  have hmax : (RingHom.ker coneAug0).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective coneAug0 coneAug0_surjective
  have hle : RingHom.ker coneAug0 ≤ q.asIdeal := by
    intro a ha
    have ha0 : a.1.coeff 0 = 0 := ha
    have hsum' : a = ∑ u ∈ a.1.coeff.support.attach,
        algebraMap ℂ (ConeAlg (sigSet 0)) (a.1.coeff u.1) * coneMon u.1 (a.2 u.1 u.2) := by
      apply Subtype.ext
      have hval : ∀ (T : Finset {x // x ∈ a.1.coeff.support}),
          (∑ u ∈ T, algebraMap ℂ (ConeAlg (sigSet 0)) (a.1.coeff u.1) *
            coneMon u.1 (a.2 u.1 u.2)).1 =
            ∑ u ∈ T, AddMonoidAlgebra.single u.1 (a.1.coeff u.1) := fun T =>
        Finset.induction_on T rfl fun x s hxs ih => by
          rw [Finset.sum_insert hxs, Finset.sum_insert hxs, Subalgebra.coe_add, ih]
          congr 1
          change AddMonoidAlgebra.single 0 (a.1.coeff x.1) * AddMonoidAlgebra.single x.1 1 = _
          rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
      rw [hval, Finset.sum_attach a.1.coeff.support (fun u => AddMonoidAlgebra.single u (a.1.coeff u))]
      exact laur_as_sum a.1
    rw [hsum']
    refine q.asIdeal.sum_mem fun ⟨u, hu⟩ _ => Ideal.mul_mem_left _ _ ?_
    have hu0 : u ≠ 0 := fun h => by subst h; exact (Finsupp.mem_support_iff.mp hu) ha0
    obtain ⟨k, fn, hfn, hufn⟩ := mX_gen 0 u (a.2 u hu)
    have hpos : ∃ i : Fin k, fn i ≠ 0 := by
      by_contra h0; push Not at h0
      exact hu0 (hufn.trans (Finset.sum_eq_zero fun i _ => h0 i))
    rcases hpos with ⟨i₀, hi₀⟩
    have hmem_fn : ∀ i : Fin k, InDualCone (sigSet 0) (fn i) := fun i => by
      have h := mX_cone 0 (mX 0 + fn i) (hfn i)
      have heq : mX 0 + fn i - mX 0 = fn i := by abel
      rwa [heq] at h
    have hj : ∃ j : Fin 4, fn i₀ = mX ⟨j.1 + 1, by omega⟩ := by
      have hm0 : mX 0 = 0 := by ext i; fin_cases i <;> rfl
      have hm : fn i₀ ∈ LX := by have := hfn i₀; rwa [hm0, zero_add] at this
      rcases Finset.mem_image.mp hm with ⟨j, _, hj⟩
      fin_cases j
      · exact absurd (hj.symm.trans hm0) hi₀
      · exact ⟨0, hj.symm⟩
      · exact ⟨1, hj.symm⟩
      · exact ⟨2, hj.symm⟩
      · exact ⟨3, hj.symm⟩
    rcases hj with ⟨j, hj⟩
    set w := ∑ i ∈ Finset.univ.erase i₀, fn i
    have hw : InDualCone (sigSet 0) w := by
      have : ∀ T : Finset (Fin k), InDualCone (sigSet 0) (∑ i ∈ T, fn i) := fun T =>
        Finset.induction_on T (fun _ _ => by simp [dot]) fun x s hxs ih => by
          rw [Finset.sum_insert hxs]; exact inDualCone_add (hmem_fn x) ih
      exact this _
    have hsplit : coneMon u (a.2 u hu) =
        coneMon (mX ⟨j.1 + 1, by omega⟩) (mX_pos_dual j) * coneMon w hw := by
      rw [coneMon_mul]; apply Subtype.ext
      change AddMonoidAlgebra.single u 1 =
        AddMonoidAlgebra.single (mX ⟨j.1 + 1, by omega⟩ + w) 1
      congr 1
      rw [hufn, ← hj, ← Finset.add_sum_erase Finset.univ fn (Finset.mem_univ i₀)]
    rw [hsplit]; exact Ideal.mul_mem_right _ _ (hall j)
  exact PrimeSpectrum.ext (hmax.eq_of_le q.isPrime.ne_top hle).symm

/-- Overlap membership criterion on `PolyScheme L`: for `x ∈ D₊(polyGen m₀)` corresponding to
`q : Spec (ConeAlg S)`, `x ∈ D₊(polyGen m₁)` iff `coneMon (m₁ - m₀) ∉ q.asIdeal`. -/
lemma proj_mem_basicOpen_iff {A σ : Type} [CommRing A]
    [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    {g₀ g₁ : A} (hg₀ : g₀ ∈ 𝒜 1) (hg₁ : g₁ ∈ 𝒜 1)
    (x : Proj 𝒜) (hx : x ∈ Proj.basicOpen 𝒜 g₀) :
    x ∈ Proj.basicOpen 𝒜 g₁ ↔
      HomogeneousLocalization.Away.isLocalizationElem hg₀ hg₁ ∉
        ((Proj.basicOpenIsoSpec 𝒜 g₀ hg₀ Nat.one_pos).hom ⟨x, hx⟩).asIdeal := by
  let eB := Proj.basicOpenIsoSpec 𝒜 g₀ hg₀ Nat.one_pos
  set pA := eB.hom ⟨x, hx⟩
  have hx_eq : x = Proj.awayι 𝒜 g₀ hg₀ Nat.one_pos pA :=
    (congrArg Subtype.val
      (congrFun (congrArg (fun g => (g.base : _ → _)) eB.hom_inv_id) ⟨x, hx⟩)).symm
  have hpre := SetLike.ext_iff.mp
    (Proj.awayι_preimage_basicOpen 𝒜 hg₀ Nat.one_pos hg₁ Nat.one_pos) pA
  have h1 : x ∈ Proj.basicOpen 𝒜 g₁ ↔
      pA ∈ Proj.awayι 𝒜 g₀ hg₀ Nat.one_pos ⁻¹ᵁ Proj.basicOpen 𝒜 g₁ := by
    rw [hx_eq]; exact Iff.rfl
  exact h1.trans hpre

lemma poly_chart_mem_basicOpen {L : Finset Vec} (m₀ m₁ : Vec) (h₀ : m₀ ∈ L) (h₁ : m₁ ∈ L)
    (S : Finset Vec) (hcone : ∀ m ∈ L, InDualCone S (m - m₀))
    (hgen : ∀ u, InDualCone S u → ∃ (k : ℕ) (fn : Fin k → Vec),
      (∀ i, m₀ + fn i ∈ L) ∧ u = ∑ i, fn i)
    (x : PolyScheme L) (hx : x ∈ Proj.basicOpen (PolyGr L) (polyGen m₀ h₀)) :
    let e := awayEquivConeAlg m₀ h₀ S hcone hgen
    let pA := (Proj.basicOpenIsoSpec (PolyGr L) (polyGen m₀ h₀) (polyGen_mem m₀ h₀)
      Nat.one_pos).hom ⟨x, hx⟩
    let q : Spec (.of (ConeAlg S)) := Spec.map (CommRingCat.ofHom e.symm.toRingHom) pA
    x ∈ Proj.basicOpen (PolyGr L) (polyGen m₁ h₁) ↔
      coneMon (m₁ - m₀) (hcone m₁ h₁) ∉ q.asIdeal := by
  intro e pA q
  refine (proj_mem_basicOpen_iff (PolyGr L) (polyGen_mem m₀ h₀) (polyGen_mem m₁ h₁) x hx).trans ?_
  have he : e (HomogeneousLocalization.Away.isLocalizationElem
      (polyGen_mem m₀ h₀) (polyGen_mem m₁ h₁)) = coneMon (m₁ - m₀) (hcone m₁ h₁) := by
    apply Subtype.ext
    rw [awayEquivConeAlg_val]
    have hmk : HomogeneousLocalization.Away.isLocalizationElem
        (polyGen_mem m₀ h₀) (polyGen_mem m₁ h₁) =
        Away.mk (PolyGr L) (polyGen_mem m₀ h₀) 1 (polyGen m₁ h₁)
          (by simpa only [one_smul] using polyGen_mem m₁ h₁) := by
      rw [HomogeneousLocalization.ext_iff_val, Away.val_mk]
      change Localization.mk (polyGen m₁ h₁ ^ 1) _ = Localization.mk (polyGen m₁ h₁) _
      rw [pow_one]
    rw [hmk, awayToLaur_mk]
    change ambShift m₀ 1 (AddMonoidAlgebra.single (1, m₁) 1) = _
    rw [ambShift_single, one_smul]; rfl
  have hsym : e.symm (coneMon (m₁ - m₀) (hcone m₁ h₁)) =
      HomogeneousLocalization.Away.isLocalizationElem (polyGen_mem m₀ h₀) (polyGen_mem m₁ h₁) := by
    rw [← he]; exact e.symm_apply_apply _
  exact not_congr (show _ ∈ pA.asIdeal ↔ e.symm (coneMon (m₁ - m₀) (hcone m₁ h₁)) ∈ pA.asIdeal
    from by rw [hsym])

lemma eq_p₀_iff_not_mem_outer (y : XScheme) :
    y = p₀ ↔ ∀ j : Fin 4, y ∉ VX ⟨j.1 + 1, by omega⟩ := by
  have hcrit : ∀ (z : XScheme) (hz : z ∈ VX 0) (j : Fin 4),
      z ∈ VX ⟨j.1 + 1, by omega⟩ ↔
        coneMon (mX ⟨j.1 + 1, by omega⟩) (mX_pos_dual j) ∉
          ((vxIso 0).hom ⟨z, hz⟩).asIdeal := by
    intro z hz j
    have hc := poly_chart_mem_basicOpen (mX 0) (mX ⟨j.1 + 1, by omega⟩) (mX_mem 0) (mX_mem _)
      (sigSet 0) (mX_cone 0) (mX_gen 0) z hz
    have hsub : coneMon (mX ⟨j.1 + 1, by omega⟩ - mX 0) (mX_cone 0 _ (mX_mem _)) =
        coneMon (mX ⟨j.1 + 1, by omega⟩) (mX_pos_dual j) := by
      apply Subtype.ext; change AddMonoidAlgebra.single _ 1 = AddMonoidAlgebra.single _ 1
      congr 1; ext i; fin_cases i <;> simp [mX]
    dsimp only at hc; rwa [hsub] at hc
  have hp0_hom : (vxIso 0).hom ⟨p₀, p₀_mem_VX0⟩ = p₀Spec := by
    have : (⟨p₀, p₀_mem_VX0⟩ : (VX 0 : Scheme)) = (vxIso 0).inv p₀Spec := rfl
    rw [this]
    exact congrFun (congrArg (fun g => (g.base : _ → _)) (vxIso 0).inv_hom_id) p₀Spec
  refine ⟨fun hy j hmem => ?_, fun hall => ?_⟩
  · subst hy
    exact ((hcrit p₀ p₀_mem_VX0 j).mp hmem) (by rw [hp0_hom]; exact (p₀Spec_iff p₀Spec).mp rfl j)
  · have hy_cov : y ∈ iSup VX := by rw [vxCover]; trivial
    obtain ⟨jx, hyj⟩ := TopologicalSpace.Opens.mem_iSup.mp hy_cov
    have hjx0 : jx = 0 := by
      fin_cases jx
      · rfl
      · exact absurd hyj (hall 0)
      · exact absurd hyj (hall 1)
      · exact absurd hyj (hall 2)
      · exact absurd hyj (hall 3)
    subst hjx0
    have hq : (vxIso 0).hom ⟨y, hyj⟩ = p₀Spec := (p₀Spec_iff _).mpr fun j =>
      not_not.mp (mt (hcrit y hyj j).mpr (hall j))
    have hinv : (⟨y, hyj⟩ : (VX 0 : Scheme)) = (vxIso 0).inv p₀Spec := by
      rw [← hq]
      exact (congrFun (congrArg (fun g => (g.base : _ → _)) (vxIso 0).hom_inv_id) ⟨y, hyj⟩).symm
    exact congrArg (VX 0).ι hinv

lemma outer_preimage_step (j : Fin 4) (r : Fin 10) :
    InDualCone (tauSet r)
      (20 • (mX ⟨j.1 + 1, by omega⟩ - mX (sigOf r)) - (mP ⟨j.1 + 6, by omega⟩ - mP r)) := by
  have hd : ∀ (j : Fin 4) (r : Fin 10) (t : Fin 3),
      dot (mP ⟨j.1 + 6, by omega⟩) (ray (tau r t)) - gP (tau r t) ≤
        20 * (dot (mX ⟨j.1 + 1, by omega⟩) (ray (tau r t)) -
          dot (mX (sigOf r)) (ray (tau r t))) := by
    have h1 : ∀ (j : Fin 4) (i : Fin 7),
        dot (mP ⟨j.1 + 6, by omega⟩) (ray i) - gP i ≤
          20 * max 0 (dot (mX ⟨j.1 + 1, by omega⟩) (ray i)) := by
      intro j i; fin_cases j <;> fin_cases i <;> simp [mP, mX, gP, ray, dot]
    have h2 : ∀ (r : Fin 10) (t : Fin 3),
        (tau r t ≠ 0 ∧ dot (mX (sigOf r)) (ray (tau r t)) = 0) ∨
          (tau r t = 0 ∧ dot (mX (sigOf r)) (ray 0) = -1) := by
      intro r t; fin_cases r <;> fin_cases t <;> simp [sigOf, tau, mX, ray, dot]
    have h3 : ∀ (j : Fin 4), dot (mX ⟨j.1 + 1, by omega⟩) (ray 0) = -1 := by
      intro j; fin_cases j <;> simp [mX, ray, dot]
    have h4 : ∀ (j : Fin 4) (i : Fin 7), i ≠ 0 → 0 ≤ dot (mX ⟨j.1 + 1, by omega⟩) (ray i) := by
      intro j i hi
      fin_cases j <;> fin_cases i <;> first | exact absurd rfl hi | simp [mX, ray, dot]
    have h5 : ∀ (j : Fin 4), dot (mP ⟨j.1 + 6, by omega⟩) (ray 0) - gP 0 = 0 := by
      intro j; fin_cases j <;> simp [mP, gP, ray, dot]
    intro j r t
    rcases h2 r t with ⟨hi0, hz⟩ | ⟨ht0, hm1⟩
    · rw [hz, sub_zero]
      have := h1 j (tau r t); rwa [max_eq_right (h4 j (tau r t) hi0)] at this
    · rw [ht0, h5 j, h3 j, hm1]; norm_num
  have hdo : ∀ t : Fin 3,
      0 ≤ dot (20 • (mX ⟨j.1 + 1, by omega⟩ - mX (sigOf r)) - (mP ⟨j.1 + 6, by omega⟩ - mP r))
        (ray (tau r t)) := fun t => by
    have h20 : ∀ u v : Vec, dot (20 • u) v = 20 * dot u v := fun u v => by simp [dot]; ring
    rw [dot_sub_left, h20, dot_sub_left, dot_sub_left, mP_dot_tau]
    linarith [hd j r t]
  intro v hv
  simp only [tauSet, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · exact hdo 0
  · exact hdo 1
  · exact hdo 2

lemma scheme_iso_inv_hom_apply {Y Z : Scheme.{0}} (e : Y ≅ Z) (z : Z) :
    e.hom (e.inv z) = z := by
  change (e.inv ≫ e.hom) z = z; rw [e.inv_hom_id]; rfl

lemma scheme_open_iso_point {Y Z : Scheme.{0}} {U : Y.Opens} {V : Z.Opens}
    {C D : Type} [CommRing C] [CommRing D]
    (eU : (U : Scheme) ≅ Spec (.of C)) (eV : (V : Scheme) ≅ Spec (.of D))
    (φ : D →+* C) (f : Y ⟶ Z)
    (hf : U.ι ≫ f = eU.hom ≫ Spec.map (CommRingCat.ofHom φ) ≫ eV.inv ≫ V.ι)
    (x : Y) (hx : x ∈ U) :
    ∃ hfx : f x ∈ V,
      eV.hom ⟨f x, hfx⟩ = Spec.map (CommRingCat.ofHom φ) (eU.hom ⟨x, hx⟩) := by
  let pt : Spec (.of D) := Spec.map (CommRingCat.ofHom φ) (eU.hom ⟨x, hx⟩)
  have heq : f x = V.ι (eV.inv pt) := by
    have h : (U.ι ≫ f) ⟨x, hx⟩ =
        (eU.hom ≫ Spec.map (CommRingCat.ofHom φ) ≫ eV.inv ≫ V.ι) ⟨x, hx⟩ := by rw [hf]
    exact h
  refine ⟨heq ▸ Subtype.prop (eV.inv pt), ?_⟩
  have hsub : (⟨f x, heq ▸ Subtype.prop (eV.inv pt)⟩ : (V : Scheme)) = eV.inv pt :=
    Subtype.ext heq
  rw [hsub]; exact scheme_iso_inv_hom_apply eV pt

lemma fMor_chart_point (r : Fin 10) (x : XPScheme) (hx : x ∈ UX r) :
    ∃ hfx : fMor x ∈ VX (sigOf r),
      (vxIso (sigOf r)).hom ⟨fMor x, hfx⟩ =
        Spec.map (CommRingCat.ofHom (coneIncl r)) ((uxIso r).hom ⟨x, hx⟩) :=
  scheme_open_iso_point (uxIso r) (vxIso (sigOf r)) (coneIncl r) fMor
    ((ι_fMor r).trans (fChart_eq_iso r)) x hx

lemma fMor_preimage_outer (j : Fin 4) :
    fMor ⁻¹ᵁ VX ⟨j.1 + 1, by omega⟩ = UX ⟨j.1 + 6, by omega⟩ := by
  apply le_antisymm
  · intro x hfx
    have hcov : x ∈ iSup UX := by rw [uxCover]; trivial
    obtain ⟨r, hxr⟩ := TopologicalSpace.Opens.mem_iSup.mp hcov
    obtain ⟨hfxr, hpt⟩ := fMor_chart_point r x hxr
    have hX := (poly_chart_mem_basicOpen (mX (sigOf r)) (mX ⟨j.1 + 1, by omega⟩)
      (mX_mem _) (mX_mem _) (sigSet (sigOf r)) (mX_cone _) (mX_gen _) (fMor x) hfxr).mp hfx
    change coneMon _ _ ∉ ((vxIso (sigOf r)).hom ⟨fMor x, hfxr⟩).asIdeal at hX
    rw [hpt] at hX
    have hnotin : coneMon (mX ⟨j.1 + 1, by omega⟩ - mX (sigOf r))
        (sigOf_dual_sub r (mX_cone (sigOf r) _ (mX_mem _))) ∉
        ((uxIso r).hom ⟨x, hxr⟩).asIdeal := hX
    have hpow : coneMon (mX ⟨j.1 + 1, by omega⟩ - mX (sigOf r))
        (sigOf_dual_sub r (mX_cone (sigOf r) _ (mX_mem _))) ^ 20 =
        coneMon (mP ⟨j.1 + 6, by omega⟩ - mP r) (mP_cone r _ (mP_mem _)) *
          coneMon _ (outer_preimage_step j r) := by
      rw [coneMon_pow, coneMon_mul]; apply Subtype.ext; congr 1; abel
    have hnotP : coneMon (mP ⟨j.1 + 6, by omega⟩ - mP r) (mP_cone r _ (mP_mem _)) ∉
        ((uxIso r).hom ⟨x, hxr⟩).asIdeal := fun hm =>
      hnotin (((uxIso r).hom ⟨x, hxr⟩).isPrime.mem_of_pow_mem 20
        (hpow ▸ Ideal.mul_mem_right _ _ hm))
    exact (poly_chart_mem_basicOpen (mP r) (mP ⟨j.1 + 6, by omega⟩) (mP_mem r) (mP_mem _)
      (tauSet r) (mP_cone r) (mP_gen r) x hxr).mpr hnotP
  · exact (outer_iso j).choose

lemma fMor_eq_p₀_iff (x : XPScheme) :
    fMor x = p₀ ↔ ∀ j : Fin 4, x ∉ UX ⟨j.1 + 6, by omega⟩ := by
  rw [eq_p₀_iff_not_mem_outer]
  exact forall_congr' fun j => not_congr
    (SetLike.ext_iff.mp (fMor_preimage_outer j) x)

/-! ### Toric divisor ideals `rayIdeal` and `exceptionalLocus fMor = {x | fMor x = p₀}` -/

noncomputable def rayFaceHom (r : Fin 10) (t₀ t₁ t₂ : Fin 3) :
    ConeAlg (tauSet r) →+* MvPolynomial (Fin 2) ℂ where
  toFun a := ∑ u ∈ a.1.coeff.support,
    if dot u (ray (tau r t₀)) = 0 then
      MvPolynomial.C (a.1.coeff u) *
        MvPolynomial.X 0 ^ (dot u (ray (tau r t₁))).toNat *
        MvPolynomial.X 1 ^ (dot u (ray (tau r t₂))).toNat
    else 0
  map_one' := by
    have h1 : (1 : ConeAlg (tauSet r)).1 = AddMonoidAlgebra.single 0 1 := rfl
    rw [h1, laur_support_single_ne_zero _ one_ne_zero]; simp [dot]
  map_zero' := by
    have h0 : (0 : ConeAlg (tauSet r)).1.coeff.support = ∅ := rfl
    rw [h0]; simp
  map_add' a b := by
    let term : Vec → ℂ → MvPolynomial (Fin 2) ℂ := fun u c =>
      if dot u (ray (tau r t₀)) = 0 then
        MvPolynomial.C c * MvPolynomial.X 0 ^ (dot u (ray (tau r t₁))).toNat *
          MvPolynomial.X 1 ^ (dot u (ray (tau r t₂))).toNat
      else 0
    have h0 : ∀ u, term u 0 = 0 := fun u => by simp [term]
    have hadd : ∀ u c₁ c₂, term u (c₁ + c₂) = term u c₁ + term u c₂ := fun u c₁ c₂ => by
      by_cases h : dot u (ray (tau r t₀)) = 0 <;> simp [term, h, map_add, add_mul]
    let T := a.1.coeff.support ∪ b.1.coeff.support
    have hs1 : ∑ u ∈ (a + b).1.coeff.support, term u ((a + b).1.coeff u) =
        ∑ u ∈ T, term u (a.1.coeff u + b.1.coeff u) :=
      Finset.sum_subset Finsupp.support_add fun u _ hu => by
        change term u ((a + b).1.coeff u) = 0
        rw [Finsupp.notMem_support_iff.mp hu, h0]
    have hs2 : ∑ u ∈ a.1.coeff.support, term u (a.1.coeff u) = ∑ u ∈ T, term u (a.1.coeff u) :=
      Finset.sum_subset Finset.subset_union_left fun u _ hu => by
        rw [Finsupp.notMem_support_iff.mp hu, h0]
    have hs3 : ∑ u ∈ b.1.coeff.support, term u (b.1.coeff u) = ∑ u ∈ T, term u (b.1.coeff u) :=
      Finset.sum_subset Finset.subset_union_right fun u _ hu => by
        rw [Finsupp.notMem_support_iff.mp hu, h0]
    change ∑ u ∈ (a + b).1.coeff.support, term u ((a + b).1.coeff u) =
      (∑ u ∈ a.1.coeff.support, term u (a.1.coeff u)) +
      (∑ u ∈ b.1.coeff.support, term u (b.1.coeff u))
    rw [hs1, hs2, hs3, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => hadd u _ _
  map_mul' a b := by
    let lin : ConeAlg (tauSet r) → MvPolynomial (Fin 2) ℂ := fun x =>
      ∑ u ∈ x.1.coeff.support,
        if dot u (ray (tau r t₀)) = 0 then
          MvPolynomial.C (x.1.coeff u) *
            MvPolynomial.X 0 ^ (dot u (ray (tau r t₁))).toNat *
            MvPolynomial.X 1 ^ (dot u (ray (tau r t₂))).toNat
        else 0
    have hlin_add : ∀ x y, lin (x + y) = lin x + lin y := fun x y => by
      let term : Vec → ℂ → MvPolynomial (Fin 2) ℂ := fun u c =>
        if dot u (ray (tau r t₀)) = 0 then
          MvPolynomial.C c * MvPolynomial.X 0 ^ (dot u (ray (tau r t₁))).toNat *
            MvPolynomial.X 1 ^ (dot u (ray (tau r t₂))).toNat
        else 0
      let T := x.1.coeff.support ∪ y.1.coeff.support
      rw [show lin (x + y) = ∑ u ∈ T, term u (x.1.coeff u + y.1.coeff u) from
            Finset.sum_subset Finsupp.support_add fun u _ hu => by
              change term u ((x + y).1.coeff u) = 0; rw [Finsupp.notMem_support_iff.mp hu]; simp [term],
          show lin x = ∑ u ∈ T, term u (x.1.coeff u) from
            Finset.sum_subset Finset.subset_union_left fun u _ hu => by
              rw [Finsupp.notMem_support_iff.mp hu]; split_ifs <;> simp,
          show lin y = ∑ u ∈ T, term u (y.1.coeff u) from
            Finset.sum_subset Finset.subset_union_right fun u _ hu => by
              rw [Finsupp.notMem_support_iff.mp hu]; split_ifs <;> simp,
          ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ => by
        by_cases h : dot u (ray (tau r t₀)) = 0 <;> simp [term, h, map_add, add_mul]
    have hlin_sum : ∀ {α : Type} (T : Finset α) (F : α → ConeAlg (tauSet r)),
        lin (∑ i ∈ T, F i) = ∑ i ∈ T, lin (F i) := fun T F =>
      Finset.induction_on T (by
        have hz : (0 : ConeAlg (tauSet r)).1.coeff.support = ∅ := rfl
        simp only [Finset.sum_empty, lin, hz]) fun x s hxs ih => by
        rw [Finset.sum_insert hxs, hlin_add, ih, Finset.sum_insert hxs]
    have hsingle : ∀ (u : Vec) (hu : InDualCone (tauSet r) u) (c : ℂ),
        lin (algebraMap ℂ (ConeAlg (tauSet r)) c * coneMon u hu) =
          if dot u (ray (tau r t₀)) = 0 then
            MvPolynomial.C c * MvPolynomial.X 0 ^ (dot u (ray (tau r t₁))).toNat *
              MvPolynomial.X 1 ^ (dot u (ray (tau r t₂))).toNat
          else 0 := fun u hu c => by
      have hv : (algebraMap ℂ (ConeAlg (tauSet r)) c * coneMon u hu).1 =
          AddMonoidAlgebra.single u c := by
        change AddMonoidAlgebra.single 0 c * AddMonoidAlgebra.single u 1 = _
        rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
      by_cases hc : c = 0
      · subst hc
        have hz : (0 : ConeAlg (tauSet r)).1.coeff.support = ∅ := rfl
        simp only [map_zero, zero_mul, lin, hz, Finset.sum_empty]
        split_ifs <;> rfl
      · dsimp only [lin]; simp_rw [hv]
        rw [laur_support_single_ne_zero u hc, Finset.sum_singleton]
        have hcu : (AddMonoidAlgebra.single u c : Laur).coeff u = c := Finsupp.single_eq_same
        rw [hcu]
    have hdecomp : ∀ x : ConeAlg (tauSet r),
        x = ∑ u ∈ x.1.coeff.support.attach,
          algebraMap ℂ (ConeAlg (tauSet r)) (x.1.coeff u.1) * coneMon u.1 (x.2 u.1 u.2) := by
      intro x; apply Subtype.ext
      have hv : ∀ T : Finset {u // u ∈ x.1.coeff.support},
          (∑ u ∈ T, algebraMap ℂ (ConeAlg (tauSet r)) (x.1.coeff u.1) *
            coneMon u.1 (x.2 u.1 u.2)).1 =
            ∑ u ∈ T, AddMonoidAlgebra.single u.1 (x.1.coeff u.1) := fun T =>
        Finset.induction_on T rfl fun u s hus ih => by
          rw [Finset.sum_insert hus, Finset.sum_insert hus, Subalgebra.coe_add, ih]
          have hmul1 : (algebraMap ℂ (ConeAlg (tauSet r)) (x.1.coeff u.1) *
              coneMon u.1 (x.2 u.1 u.2)).1 = AddMonoidAlgebra.single u.1 (x.1.coeff u.1) := by
            change AddMonoidAlgebra.single 0 (x.1.coeff u.1) * AddMonoidAlgebra.single u.1 1 = _
            rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
          rw [hmul1]
      rw [hv, Finset.sum_attach x.1.coeff.support (fun u => AddMonoidAlgebra.single u (x.1.coeff u))]
      exact laur_as_sum x.1
    have htau_mem : ∀ t : Fin 3, ray (tau r t) ∈ tauSet r := fun t => by
      fin_cases t <;> simp [tauSet]
    change lin (a * b) = lin a * lin b
    conv_lhs => rw [hdecomp a, hdecomp b, Finset.sum_mul]
    conv_rhs => rw [hdecomp a, hdecomp b]
    rw [hlin_sum, hlin_sum, hlin_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ⟨u, hu⟩ _ => ?_
    rw [Finset.mul_sum, hlin_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ⟨v, hv⟩ _ => ?_
    have huv_dual : InDualCone (tauSet r) (u + v) := inDualCone_add (a.2 u hu) (b.2 v hv)
    have hprod : (algebraMap ℂ (ConeAlg (tauSet r)) (a.1.coeff u) * coneMon u (a.2 u hu)) *
        (algebraMap ℂ (ConeAlg (tauSet r)) (b.1.coeff v) * coneMon v (b.2 v hv)) =
        algebraMap ℂ (ConeAlg (tauSet r)) (a.1.coeff u * b.1.coeff v) *
          coneMon (u + v) huv_dual := by
      rw [map_mul, ← coneMon_mul (u := u) (v := v) (a.2 u hu) (b.2 v hv)]; ring
    rw [hprod, hsingle (u + v) huv_dual, hsingle u (a.2 u hu), hsingle v (b.2 v hv), dot_add_left]
    have hu0 := a.2 u hu _ (htau_mem t₀); have hv0 := b.2 v hv _ (htau_mem t₀)
    have hu1 := a.2 u hu _ (htau_mem t₁); have hv1 := b.2 v hv _ (htau_mem t₁)
    have hu2 := a.2 u hu _ (htau_mem t₂); have hv2 := b.2 v hv _ (htau_mem t₂)
    by_cases h0 : dot u (ray (tau r t₀)) + dot v (ray (tau r t₀)) = 0
    · have h0u : dot u (ray (tau r t₀)) = 0 := by omega
      have h0v : dot v (ray (tau r t₀)) = 0 := by omega
      rw [if_pos h0, if_pos h0u, if_pos h0v, dot_add_left, dot_add_left,
        Int.toNat_add hu1 hv1, Int.toNat_add hu2 hv2, pow_add, pow_add, map_mul]; ring
    · rw [if_neg h0]
      by_cases h0u : dot u (ray (tau r t₀)) = 0
      · have h0v : dot v (ray (tau r t₀)) ≠ 0 := fun h => h0 (by omega)
        rw [if_neg h0v, mul_zero]
      · rw [if_neg h0u, zero_mul]

lemma tau_rays_inj (r : Fin 10) {u v : Vec}
    (h : ∀ t : Fin 3, dot u (ray (tau r t)) = dot v (ray (tau r t))) : u = v := by
  have hd : ∀ (a : Vec) (j : Fin 7), dot a (ray j) =
      a 0 * ray j 0 + a 1 * ray j 1 + a 2 * ray j 2 := fun _ _ => rfl
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  rw [hd, hd] at h0; rw [hd, hd] at h1; rw [hd, hd] at h2
  have heq : u 0 = v 0 ∧ u 1 = v 1 ∧ u 2 = v 2 := by
    fin_cases r <;> simp [tau, ray] at h0 h1 h2 <;> omega
  ext i; fin_cases i
  · exact heq.1
  · exact heq.2.1
  · exact heq.2.2

lemma rayFaceHom_eq_zero_iff (r : Fin 10) (t₀ t₁ t₂ : Fin 3)
    (hperm : ({t₀, t₁, t₂} : Finset (Fin 3)) = Finset.univ) (a : ConeAlg (tauSet r)) :
    rayFaceHom r t₀ t₁ t₂ a = 0 ↔
      ∀ u ∈ a.1.coeff.support, 0 < dot u (ray (tau r t₀)) := by
  have htau : ∀ t : Fin 3, ray (tau r t) ∈ tauSet r := fun t => by fin_cases t <;> simp [tauSet]
  refine ⟨fun h0 u hu => ?_, fun hall => Finset.sum_eq_zero fun u hu => by
    rw [if_neg (ne_of_gt (hall u hu))]⟩
  have hge := a.2 u hu _ (htau t₀)
  by_contra hle
  have heq0 : dot u (ray (tau r t₀)) = 0 := by omega
  let exp : Fin 2 →₀ ℕ :=
    Finsupp.single 0 (dot u (ray (tau r t₁))).toNat +
      Finsupp.single 1 (dot u (ray (tau r t₂))).toNat
  have hmon : ∀ (c : ℂ) (e₀ e₁ : ℕ),
      MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ e₀ * MvPolynomial.X (1 : Fin 2) ^ e₁ =
        MvPolynomial.monomial (Finsupp.single 0 e₀ + Finsupp.single 1 e₁) c := by
    intro c e₀ e₁
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
      mul_one, MvPolynomial.monomial_mul, mul_one]
  have hcf := congrArg (MvPolynomial.coeff exp) h0
  simp only [rayFaceHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    MvPolynomial.coeff_sum, MvPolynomial.coeff_zero] at hcf
  rw [Finset.sum_eq_single u] at hcf
  · rw [if_pos heq0, hmon, MvPolynomial.coeff_monomial, if_pos rfl] at hcf
    exact (Finsupp.mem_support_iff.mp hu) hcf
  · intro v hv hvu
    by_cases hv0 : dot v (ray (tau r t₀)) = 0
    · rw [if_pos hv0, hmon, MvPolynomial.coeff_monomial, if_neg]
      intro hexp
      refine hvu (tau_rays_inj r fun t => ?_)
      have ht : t ∈ ({t₀, t₁, t₂} : Finset (Fin 3)) := by rw [hperm]; exact Finset.mem_univ t
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with ht | ht | ht <;> rw [ht]
      · exact hv0.trans heq0.symm
      · have h1 : (dot v (ray (tau r t₁))).toNat = (dot u (ray (tau r t₁))).toNat := by
          simpa [exp] using congrArg (fun f : Fin 2 →₀ ℕ => f 0) hexp
        have := a.2 v hv _ (htau t₁); have := a.2 u hu _ (htau t₁); omega
      · have h2 : (dot v (ray (tau r t₂))).toNat = (dot u (ray (tau r t₂))).toNat := by
          simpa [exp] using congrArg (fun f : Fin 2 →₀ ℕ => f 1) hexp
        have := a.2 v hv _ (htau t₂); have := a.2 u hu _ (htau t₂); omega
    · simp [hv0]
  · exact fun h => absurd hu h

lemma mvpoly2_exists_two_eval_ne_zero (P : MvPolynomial (Fin 2) ℂ) (hP : P ≠ 0)
    (n : ℕ) (hn : 0 < n) :
    ∃ c d : Fin 2 → ℂ, c 0 ^ n ≠ d 0 ^ n ∧
      MvPolynomial.eval c P ≠ 0 ∧ MvPolynomial.eval d P ≠ 0 := by
  let _ : Infinite ℂ := Infinite.of_injective (fun k : ℕ => (k : ℂ)) Nat.cast_injective
  obtain ⟨s₀, hs₀_mem⟩ := MvPolynomial.support_nonempty.mpr hP
  have hs₀ : P.coeff s₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hs₀_mem
  let Q1 : Polynomial ℂ :=
    ∑ s ∈ P.support.filter (fun s => s 0 = s₀ 0), Polynomial.monomial (s 1) (P.coeff s)
  have hQ1_ne : Q1 ≠ 0 := fun h0 => hs₀ (by
    have := congrArg (fun q : Polynomial ℂ => q.coeff (s₀ 1)) h0
    simp only [Q1, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero]
      at this
    rw [Finset.sum_eq_single s₀] at this
    · simpa using this
    · intro s hs hne
      rw [if_neg]; intro h1
      refine hne (Finsupp.ext fun i => ?_)
      fin_cases i
      · change s 0 = s₀ 0; exact (Finset.mem_filter.mp hs).2
      · change s 1 = s₀ 1; exact h1
    · intro h; exact (h (Finset.mem_filter.mpr ⟨hs₀_mem, rfl⟩)).elim)
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℂ, Q1.eval c₁ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hQ1_ne (Polynomial.funext fun c => by simp [hall c])
  let ev1 : MvPolynomial (Fin 2) ℂ →+* Polynomial ℂ :=
    (MvPolynomial.aeval ![Polynomial.X, Polynomial.C c₁]).toRingHom
  have hmon_ev1 : ∀ s : Fin 2 →₀ ℕ, ∀ a : ℂ,
      ev1 (MvPolynomial.monomial s a) =
        Polynomial.C (a * c₁ ^ s 1) * Polynomial.X ^ s 0 := fun s a => by
    change MvPolynomial.aeval ![Polynomial.X, Polynomial.C c₁] (MvPolynomial.monomial s a) = _
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, Polynomial.algebraMap_eq,
      Finsupp.prod_of_support_subset s (Finset.subset_univ _) _ (fun _ _ => by simp),
      map_prod, Fin.prod_univ_two]
    simp only [map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Polynomial.C_mul]
    ring
  have hev1_eval : ∀ x : ℂ, (ev1 P).eval x = MvPolynomial.eval ![x, c₁] P := fun x => by
    conv_lhs => rw [P.as_sum, map_sum, Polynomial.eval_finsetSum]
    conv_rhs => rw [P.as_sum, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hmon_ev1, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      MvPolynomial.eval_monomial,
      Finsupp.prod_of_support_subset s (Finset.subset_univ _) _ (fun _ _ => by simp),
      Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hev1_ne : ev1 P ≠ 0 := fun h0 => hc₁ (by
    have hcf := congrArg (fun q : Polynomial ℂ => q.coeff (s₀ 0)) h0
    rw [P.as_sum, map_sum, Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hcf
    have hq : Q1.eval c₁ =
        ∑ s ∈ P.support, (ev1 (MvPolynomial.monomial s (P.coeff s))).coeff (s₀ 0) := by
      simp only [Q1, Polynomial.eval_finsetSum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hmon_ev1, Polynomial.coeff_C_mul_X_pow]
      by_cases hs : s 0 = s₀ 0
      · rw [if_pos hs, if_pos hs.symm, Polynomial.eval_monomial]
      · rw [if_neg hs, if_neg (Ne.symm hs), Polynomial.eval_zero]
    exact hq.trans hcf)
  obtain ⟨x₀, hx₀⟩ := Infinite.exists_notMem_finset (ev1 P).roots.toFinset
  have hx₀_ev : (ev1 P).eval x₀ ≠ 0 := fun h0 =>
    hx₀ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hev1_ne).mpr h0))
  let bad : Polynomial ℂ := Polynomial.X ^ n - Polynomial.C (x₀ ^ n)
  have hbad_ne : bad ≠ 0 := fun h0 => by
    have := congrArg (fun q : Polynomial ℂ => q.coeff n) h0
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, if_pos rfl, Polynomial.coeff_C,
      if_neg hn.ne', sub_zero, Polynomial.coeff_zero] at this
    exact one_ne_zero this
  obtain ⟨y₀, hy₀⟩ :=
    Infinite.exists_notMem_finset ((ev1 P).roots.toFinset ∪ bad.roots.toFinset)
  simp only [Finset.mem_union, Multiset.mem_toFinset, Polynomial.mem_roots hev1_ne,
    Polynomial.mem_roots hbad_ne, Polynomial.IsRoot, not_or] at hy₀
  refine ⟨![x₀, c₁], ![y₀, c₁], fun heq => hy₀.2 (by
      simp only [Matrix.cons_val_zero] at heq
      simp only [bad, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, heq, sub_self]),
    by rw [← hev1_eval]; exact hx₀_ev, by rw [← hev1_eval]; exact hy₀.1⟩

def mE : Fin 10 → Vec :=
  ![![2, 0, 0], ![0, 2, 0], ![-1, 0, 1], ![-1, 0, 1], ![0, -2, 2], ![2, 0, 0], 0, 0, 0, 0]

lemma mE_dual (r : Fin 10) : InDualCone (tauSet r) (mE r) := by
  intro v hv
  simp only [tauSet, Finset.mem_insert, Finset.mem_singleton] at hv
  fin_cases r <;> rcases hv with rfl | rfl | rfl <;> simp [mE, tau, ray, dot]

lemma mE_in_exc_ideal (r : Fin 10) (hr : r.1 < 6) (x : XPScheme) (hx : x ∈ UX r)
    (hfx : fMor x = p₀) :
    coneMon (mE r) (mE_dual r) ∈ ((uxIso r).hom ⟨x, hx⟩).asIdeal := by
  have hsig : sigOf r = 0 := by fin_cases r <;> simp at hr <;> rfl
  obtain ⟨hfx0, hpt⟩ := fMor_chart_point r x hx
  have hall : ∀ j : Fin 4,
      coneMon (mX ⟨j.1 + 1, by omega⟩) (sigOf_dual_sub r (hsig ▸ mX_pos_dual j))
        ∈ ((uxIso r).hom ⟨x, hx⟩).asIdeal := by
    intro j
    have hm : coneMon (mX ⟨j.1 + 1, by omega⟩) (mX_pos_dual j) ∈ p₀Spec.asIdeal :=
      (p₀Spec_iff p₀Spec).mp rfl j
    have h0 : ∀ (sr : Fin 5) (hs : sr = 0) (hz : p₀ ∈ VX sr),
        coneMon (mX ⟨j.1 + 1, by omega⟩) (hs ▸ mX_pos_dual j) ∈
          ((vxIso sr).hom ⟨p₀, hz⟩).asIdeal := by
      intro sr hs hz; subst hs
      have heq : (⟨p₀, hz⟩ : (VX 0 : Scheme)) = (vxIso 0).inv p₀Spec := rfl
      rw [heq, show (vxIso 0).hom ((vxIso 0).inv p₀Spec) = p₀Spec from
        congrFun (congrArg (fun g => (g.base : _ → _)) (vxIso 0).inv_hom_id) p₀Spec]
      exact hm
    have h1 := h0 (sigOf r) hsig (hfx ▸ hfx0)
    have hsub : (⟨fMor x, hfx0⟩ : (VX (sigOf r) : Scheme)) = ⟨p₀, hfx ▸ hfx0⟩ := Subtype.ext hfx
    rw [← hsub, hpt] at h1
    exact h1
  have hmon_eq : ∀ {S : Finset Vec} (u v : Vec) (hu : InDualCone S u) (hv : InDualCone S v),
      (∀ i : Fin 3, u i = v i) → coneMon u hu = coneMon v hv := fun u v hu hv h => by
    have heq : u = v := funext h; subst heq; rfl
  fin_cases r <;> simp at hr
  · have h := Ideal.pow_mem_of_mem _ (hall 3) 2 (by norm_num); rw [coneMon_pow] at h
    exact (hmon_eq (2 • mX 4) (mE 0) _ _ fun i => by fin_cases i <;> rfl) ▸ h
  · have h := Ideal.pow_mem_of_mem _ (hall 0) 2 (by norm_num); rw [coneMon_pow] at h
    exact (hmon_eq (2 • mX 1) (mE 1) _ _ fun i => by fin_cases i <;> rfl) ▸ h
  · exact (hmon_eq (mX 2) (mE 2) _ _ fun i => by fin_cases i <;> rfl) ▸ hall 1
  · exact (hmon_eq (mX 2) (mE 3) _ _ fun i => by fin_cases i <;> rfl) ▸ hall 1
  · have h := Ideal.pow_mem_of_mem _ (hall 2) 2 (by norm_num); rw [coneMon_pow] at h
    exact (hmon_eq (2 • mX 3) (mE 4) _ _ fun i => by fin_cases i <;> rfl) ▸ h
  · have h := Ideal.pow_mem_of_mem _ (hall 3) 2 (by norm_num); rw [coneMon_pow] at h
    exact (hmon_eq (2 • mX 4) (mE 5) _ _ fun i => by fin_cases i <;> rfl) ▸ h

lemma mE_iff_exc_ideal (r : Fin 10) (hr : r.1 < 6) (q : Spec (.of (ConeAlg (tauSet r)))) :
    coneMon (mE r) (mE_dual r) ∈ q.asIdeal ↔
      ∃ t₀ t₁ t₂ : Fin 3,
        ({t₀, t₁, t₂} : Finset (Fin 3)) = Finset.univ ∧
        (tau r t₀ = 5 ∨ tau r t₀ = 6) ∧
        RingHom.ker (rayFaceHom r t₀ t₁ t₂) ≤ q.asIdeal := by
  have hker : ∀ (t₀ t₁ t₂ : Fin 3) (hp : ({t₀, t₁, t₂} : Finset (Fin 3)) = Finset.univ),
      RingHom.ker (rayFaceHom r t₀ t₁ t₂) ≤ q.asIdeal ↔
        ∀ (u : Vec) (hu : InDualCone (tauSet r) u),
          0 < dot u (ray (tau r t₀)) → coneMon u hu ∈ q.asIdeal := by
    intro t₀ t₁ t₂ hp
    refine ⟨fun hle u hu hpos => hle ((rayFaceHom_eq_zero_iff r t₀ t₁ t₂ hp _).mpr fun v hv => by
      have : v = u := Finset.mem_singleton.mp
        (single_support_subset hv)
      subst this; exact hpos), fun hall a ha => ?_⟩
    have hpos := (rayFaceHom_eq_zero_iff r t₀ t₁ t₂ hp a).mp ha
    have hdec : a = ∑ u ∈ a.1.coeff.support.attach,
        algebraMap ℂ (ConeAlg (tauSet r)) (a.1.coeff u.1) * coneMon u.1 (a.2 u.1 u.2) := by
      apply Subtype.ext
      have hv : ∀ T : Finset {u // u ∈ a.1.coeff.support},
          (∑ u ∈ T, algebraMap ℂ (ConeAlg (tauSet r)) (a.1.coeff u.1) *
            coneMon u.1 (a.2 u.1 u.2)).1 =
            ∑ u ∈ T, AddMonoidAlgebra.single u.1 (a.1.coeff u.1) := fun T =>
        Finset.induction_on T rfl fun u s hus ih => by
          rw [Finset.sum_insert hus, Finset.sum_insert hus, Subalgebra.coe_add, ih]
          have hmul1 : (algebraMap ℂ (ConeAlg (tauSet r)) (a.1.coeff u.1) *
              coneMon u.1 (a.2 u.1 u.2)).1 = AddMonoidAlgebra.single u.1 (a.1.coeff u.1) := by
            change AddMonoidAlgebra.single 0 (a.1.coeff u.1) * AddMonoidAlgebra.single u.1 1 = _
            rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
          rw [hmul1]
      rw [hv, Finset.sum_attach a.1.coeff.support (fun u => AddMonoidAlgebra.single u (a.1.coeff u))]
      exact laur_as_sum a.1
    rw [hdec]
    exact q.asIdeal.sum_mem fun ⟨u, hu⟩ _ => Ideal.mul_mem_left _ _ (hall u (a.2 u hu) (hpos u hu))
  have hdvd_pow : ∀ (u : Vec) (hu : InDualCone (tauSet r) u),
      InDualCone (tauSet r) (2 • u - mE r) →
      coneMon (mE r) (mE_dual r) ∈ q.asIdeal → coneMon u hu ∈ q.asIdeal := by
    intro u hu hdiff hm
    have hsq : coneMon u hu ^ 2 = coneMon (mE r) (mE_dual r) * coneMon (2 • u - mE r) hdiff := by
      rw [coneMon_pow, coneMon_mul]; apply Subtype.ext
      change AddMonoidAlgebra.single (2 • u) 1 = AddMonoidAlgebra.single (mE r + (2 • u - mE r)) 1
      congr 1; abel
    exact q.isPrime.mem_of_pow_mem 2 (hsq ▸ Ideal.mul_mem_right _ _ hm)
  refine ⟨fun hm => ?_, fun ⟨t₀, t₁, t₂, hp, h56, hle⟩ =>
    (hker t₀ t₁ t₂ hp).mp hle (mE r) (mE_dual r) (by
      have h5p : ∀ k : Fin 10, k.1 < 6 → 0 < dot (mE k) (ray 5) := fun k hk => by
        fin_cases k <;> simp at hk <;> simp [mE, ray, dot]
      have h6p : ∀ k : Fin 10, k.1 < 6 → 0 < dot (mE k) (ray 6) := fun k hk => by
        fin_cases k <;> simp at hk <;> simp [mE, ray, dot]
      rcases h56 with h5 | h6
      · rw [h5]; exact h5p r hr
      · rw [h6]; exact h6p r hr)⟩
  have hlin2 : ∀ (a b c w : Vec),
      dot (2 • (a + b) - c) w = 2 * dot a w + 2 * dot b w - dot c w :=
    fun a b c w => by simp [dot]; ring
  have hsub_pair :
      dot (mE r) (ray (tau r 0)) = 0 →
      dot (mE r) (ray (tau r 1)) ≤ 2 →
      dot (mE r) (ray (tau r 2)) ≤ 2 →
      (∀ u (hu : InDualCone (tauSet r) u), 0 < dot u (ray (tau r 1)) → coneMon u hu ∈ q.asIdeal) ∨
      (∀ u (hu : InDualCone (tauSet r) u), 0 < dot u (ray (tau r 2)) → coneMon u hu ∈ q.asIdeal) := by
    intro hd0 hd1 hd2
    by_contra hnot; push Not at hnot
    obtain ⟨⟨u₁, hu₁, hp1, hn1⟩, ⟨u₂, hu₂, hp2, hn2⟩⟩ := hnot
    have hdiff : InDualCone (tauSet r) (2 • (u₁ + u₂) - mE r) := fun v hv => by
      simp only [tauSet, Finset.mem_insert, Finset.mem_singleton] at hv
      have a0 := hu₁ _ (by simp [tauSet] : ray (tau r 0) ∈ tauSet r)
      have a1 := hu₁ _ (by simp [tauSet] : ray (tau r 1) ∈ tauSet r)
      have a2 := hu₁ _ (by simp [tauSet] : ray (tau r 2) ∈ tauSet r)
      have b0 := hu₂ _ (by simp [tauSet] : ray (tau r 0) ∈ tauSet r)
      have b1 := hu₂ _ (by simp [tauSet] : ray (tau r 1) ∈ tauSet r)
      have b2 := hu₂ _ (by simp [tauSet] : ray (tau r 2) ∈ tauSet r)
      rcases hv with rfl | rfl | rfl <;> rw [hlin2] <;> omega
    have hmem := hdvd_pow (u₁ + u₂) (inDualCone_add hu₁ hu₂) hdiff hm
    rw [← coneMon_mul u₁ u₂ hu₁ hu₂] at hmem
    exact (q.isPrime.mem_or_mem hmem).elim hn1 hn2
  have hsub_single : ∀ (t₀ : Fin 3),
      (∀ t : Fin 3, t ≠ t₀ → dot (mE r) (ray (tau r t)) = 0) →
      dot (mE r) (ray (tau r t₀)) = 2 →
      ∀ (u : Vec), InDualCone (tauSet r) u → 0 < dot u (ray (tau r t₀)) →
        InDualCone (tauSet r) (2 • u - mE r) := by
    intro t₀ hz h2 u hu hpos v hv
    simp only [tauSet, Finset.mem_insert, Finset.mem_singleton] at hv
    have hdo : ∀ t : Fin 3, 0 ≤ dot (2 • u - mE r) (ray (tau r t)) := fun t => by
      have hut : 0 ≤ dot u (ray (tau r t)) := hu _ (by fin_cases t <;> simp [tauSet])
      rw [dot_sub_left, show dot (2 • u) (ray (tau r t)) = 2 * dot u (ray (tau r t)) from by
        simp [dot]; ring]
      by_cases ht : t = t₀
      · subst ht; rw [h2]; omega
      · rw [hz t ht]; omega
    rcases hv with rfl | rfl | rfl
    · exact hdo 0
    · exact hdo 1
    · exact hdo 2
  have hp102 : ({(1 : Fin 3), 0, 2} : Finset (Fin 3)) = Finset.univ := by ext t; fin_cases t <;> simp
  have hp201 : ({(2 : Fin 3), 0, 1} : Finset (Fin 3)) = Finset.univ := by ext t; fin_cases t <;> simp
  fin_cases r <;> (try (simp at hr))
  · refine ⟨1, 0, 2, hp102, Or.inl rfl, (hker 1 0 2 hp102).mpr fun u hu hp =>
      hdvd_pow u hu (hsub_single 1 (by intro t ht; fin_cases t <;> first | exact absurd rfl ht | rfl)
        rfl u hu hp) hm⟩
  · refine ⟨2, 0, 1, hp201, Or.inl rfl, (hker 2 0 1 hp201).mpr fun u hu hp =>
      hdvd_pow u hu (hsub_single 2 (by intro t ht; fin_cases t <;> first | exact absurd rfl ht | rfl)
        rfl u hu hp) hm⟩
  · rcases hsub_pair rfl (by simp [mE, tau, ray, dot])
        (by simp [mE, tau, ray, dot]) with h1 | h2
    · exact ⟨1, 0, 2, hp102, Or.inr rfl, (hker 1 0 2 hp102).mpr h1⟩
    · exact ⟨2, 0, 1, hp201, Or.inl rfl, (hker 2 0 1 hp201).mpr h2⟩
  · refine ⟨2, 0, 1, hp201, Or.inr rfl, (hker 2 0 1 hp201).mpr fun u hu hp =>
      hdvd_pow u hu (hsub_single 2 (by intro t ht; fin_cases t <;> first | exact absurd rfl ht | rfl)
        rfl u hu hp) hm⟩
  · refine ⟨2, 0, 1, hp201, Or.inr rfl, (hker 2 0 1 hp201).mpr fun u hu hp =>
      hdvd_pow u hu (hsub_single 2 (by intro t ht; fin_cases t <;> first | exact absurd rfl ht | rfl)
        rfl u hu hp) hm⟩
  · rcases hsub_pair rfl (by simp [mE, tau, ray, dot])
        (by simp [mE, tau, ray, dot]) with h1 | h2
    · exact ⟨1, 0, 2, hp102, Or.inl rfl, (hker 1 0 2 hp102).mpr h1⟩
    · exact ⟨2, 0, 1, hp201, Or.inr rfl, (hker 2 0 1 hp201).mpr h2⟩

def sepVec : Fin 6 → Vec :=
  ![![-2, -1, 1], ![-1, -2, 1], ![3, 0, -1], ![1, -2, 1], ![1, 1, -1], ![-3, 0, 1]]

lemma sepVec_props (r : Fin 6) :
    let r' : Fin 10 := ⟨r.1, by omega⟩
    InDualCone (tauSet r') (sepVec r) ∧
    0 < dot (sepVec r) (ray (tau r' 0)) ∧
    dot (sepVec r) (ray (tau r' 1)) = 0 ∧
    dot (sepVec r) (ray (tau r' 2)) = 0 := by
  intro r'
  refine ⟨fun v hv => ?_, ?_, ?_, ?_⟩
  · simp only [tauSet, Finset.mem_insert, Finset.mem_singleton] at hv
    fin_cases r <;> rcases hv with rfl | rfl | rfl <;> simp [r', sepVec, tau, ray, dot]
  · fin_cases r <;> simp [r', sepVec, tau, ray, dot]
  · fin_cases r <;> simp [r', sepVec, tau, ray, dot]
  · fin_cases r <;> simp [r', sepVec, tau, ray, dot]

lemma exceptionalLocus_eq : exceptionalLocus fMor = {x : XPScheme | fMor x = p₀} := by
  ext x
  refine ⟨fun hnot => ?_, fun hfx ⟨U', U, hle, hxU', hiso⟩ => ?_⟩
  · by_contra hne
    obtain ⟨j, hxj⟩ : ∃ j : Fin 4, x ∈ UX ⟨j.1 + 6, by omega⟩ := by
      by_contra hall; push Not at hall
      exact hne ((fMor_eq_p₀_iff x).mpr hall)
    exact hnot ⟨UX ⟨j.1 + 6, by omega⟩, VX ⟨j.1 + 1, by omega⟩, (outer_iso j).choose,
      hxj, (outer_iso j).choose_spec⟩
  · have hcov : x ∈ iSup UX := by rw [uxCover]; trivial
    obtain ⟨r, hxr⟩ := TopologicalSpace.Opens.mem_iSup.mp hcov
    have hr6 : r.1 < 6 := by
      by_contra hge
      let j : Fin 4 := ⟨r.1 - 6, by omega⟩
      have hj : (⟨j.1 + 6, by omega⟩ : Fin 10) = r := Fin.ext (by dsimp [j]; omega)
      exact (fMor_eq_p₀_iff x).mp hfx j (hj.symm ▸ hxr)
    set q := (uxIso r).hom ⟨x, hxr⟩
    let W : TopologicalSpace.Opens (Spec (.of (ConeAlg (tauSet r)))) :=
      (uxIso r).inv ⁻¹ᵁ ((UX r).ι ⁻¹ᵁ U')
    have hqW : q ∈ W := by
      change (UX r).ι ((uxIso r).inv ((uxIso r).hom ⟨x, hxr⟩)) ∈ U'
      have : (uxIso r).inv ((uxIso r).hom ⟨x, hxr⟩) = ⟨x, hxr⟩ :=
        congrFun (congrArg (fun g => (g.base : _ → _)) (uxIso r).hom_inv_id) ⟨x, hxr⟩
      rw [this]; exact hxU'
    obtain ⟨b, hbW, hqb⟩ : ∃ b : ConeAlg (tauSet r),
        PrimeSpectrum.basicOpen b ≤ W ∧ q ∈ PrimeSpectrum.basicOpen b := by
      obtain ⟨_, ⟨b, rfl⟩, hqb, hbW⟩ :=
        PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hqW W.2
      exact ⟨b, hbW, hqb⟩
    have hmE := mE_in_exc_ideal r hr6 x hxr hfx
    obtain ⟨t₀, t₁, t₂, hperm, h56, hker_le⟩ := (mE_iff_exc_ideal r hr6 q).mp hmE
    have ht0_ne : t₀ ≠ 0 := by
      intro h0; subst h0
      have hno : ∀ k : Fin 10, k.1 < 6 → ¬ (tau k 0 = 5 ∨ tau k 0 = 6) := fun k hk => by
        fin_cases k <;> simp at hk <;> simp [tau]
      exact hno r hr6 h56
    have ht12 : t₁ = 0 ∨ t₂ = 0 := by
      have h0m : (0 : Fin 3) ∈ ({t₀, t₁, t₂} : Finset (Fin 3)) := by
        rw [hperm]; exact Finset.mem_univ 0
      simp only [Finset.mem_insert, Finset.mem_singleton] at h0m
      rcases h0m with h | h | h
      · exact absurd h.symm ht0_ne
      · exact Or.inl h.symm
      · exact Or.inr h.symm
    obtain ⟨t₂', hperm', hker'⟩ : ∃ t₂' : Fin 3,
        ({t₀, 0, t₂'} : Finset (Fin 3)) = Finset.univ ∧
        RingHom.ker (rayFaceHom r t₀ 0 t₂') ≤ q.asIdeal := by
      rcases ht12 with rfl | rfl
      · exact ⟨t₂, hperm, hker_le⟩
      · have hp' : ({t₀, 0, t₁} : Finset (Fin 3)) = Finset.univ := by
          rw [← hperm]; ext s; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        refine ⟨t₁, hp', fun a ha => hker_le ?_⟩
        rw [RingHom.mem_ker, rayFaceHom_eq_zero_iff r t₀ t₁ 0 hperm]
        exact (rayFaceHom_eq_zero_iff r t₀ 0 t₁ hp' a).mp ha
    have hPb : rayFaceHom r t₀ 0 t₂' b ≠ 0 := fun h0 => hqb (hker' h0)
    let r6 : Fin 6 := ⟨r.1, hr6⟩
    have hr_eq : (⟨r6.1, by omega⟩ : Fin 10) = r := Fin.ext rfl
    obtain ⟨hsep_dual, hsep_pos, hsep1, hsep2⟩ := sepVec_props r6
    rw [hr_eq] at hsep_dual hsep_pos hsep1 hsep2
    set n := (dot (sepVec r6) (ray (tau r 0))).toNat
    have hn : 0 < n := by omega
    obtain ⟨c, d, hcd, hPc, hPd⟩ :=
      mvpoly2_exists_two_eval_ne_zero (rayFaceHom r t₀ 0 t₂' b) hPb n hn
    let mkPt : (Fin 2 → ℂ) → Spec (.of (ConeAlg (tauSet r))) := fun v =>
      ⟨RingHom.ker ((MvPolynomial.eval v).comp (rayFaceHom r t₀ 0 t₂')),
        RingHom.ker_isPrime _⟩
    have hcB : mkPt c ∈ PrimeSpectrum.basicOpen b := hPc
    have hdB : mkPt d ∈ PrimeSpectrum.basicOpen b := hPd
    have hsep_img : rayFaceHom r t₀ 0 t₂' (coneMon (sepVec r6) hsep_dual) =
        MvPolynomial.X 0 ^ n := by
      have ht0_0 : dot (sepVec r6) (ray (tau r t₀)) = 0 := by
        fin_cases t₀
        · exact absurd rfl ht0_ne
        · exact hsep1
        · exact hsep2
      have ht2_0 : dot (sepVec r6) (ray (tau r t₂')) = 0 := by
        have ht2_ne : t₂' ≠ 0 := fun h => by
          subst h
          have h1 : (1 : Fin 3) ∈ ({t₀, (0 : Fin 3), 0} : Finset (Fin 3)) := by rw [hperm']; simp
          have h2 : (2 : Fin 3) ∈ ({t₀, (0 : Fin 3), 0} : Finset (Fin 3)) := by rw [hperm']; simp
          fin_cases t₀ <;> simp at h1 h2
        fin_cases t₂'
        · exact absurd rfl ht2_ne
        · exact hsep1
        · exact hsep2
      dsimp only [rayFaceHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      change ∑ u ∈ (AddMonoidAlgebra.single (sepVec r6) (1 : ℂ)).coeff.support, _ = _
      rw [laur_support_single_ne_zero _ one_ne_zero, Finset.sum_singleton,
        if_pos ht0_0, ht2_0]
      have h1 : (coneMon (sepVec r6) hsep_dual).1.coeff (sepVec r6) = 1 :=
        single_coeff_same (sepVec r6) 1
      rw [h1]; simp [n]
    have hmapc_fn : ∀ w : ℂ, rayFaceHom r t₀ 0 t₂' (algebraMap ℂ (ConeAlg (tauSet r)) w) =
        MvPolynomial.C w := fun w => by
      by_cases hz : w = 0
      · rw [hz, map_zero, map_zero, map_zero]
      · dsimp only [rayFaceHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
        have hsup : (algebraMap ℂ (ConeAlg (tauSet r)) w).1.coeff.support = {0} :=
          laur_support_single_ne_zero 0 hz
        have hcf : (algebraMap ℂ (ConeAlg (tauSet r)) w).1.coeff 0 = w := single_coeff_same 0 w
        rw [hsup, Finset.sum_singleton, hcf]; simp [dot]
    have hq_ne : mkPt c ≠ mkPt d := fun heq => hcd (by
      let el := coneMon (sepVec r6) hsep_dual - algebraMap ℂ (ConeAlg (tauSet r)) (c 0 ^ n)
      have hmc : el ∈ (mkPt c).asIdeal := by
        change MvPolynomial.eval c (rayFaceHom r t₀ 0 t₂' el) = 0
        rw [map_sub, hsep_img, hmapc_fn]; simp
      rw [heq] at hmc
      have hmd : MvPolynomial.eval d (rayFaceHom r t₀ 0 t₂' el) = 0 := hmc
      rw [map_sub, hsep_img, hmapc_fn] at hmd
      simp only [map_sub, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero] at hmd
      exact hmd.symm)
    let xc : XPScheme := (UX r).ι ((uxIso r).inv (mkPt c))
    let xd : XPScheme := (UX r).ι ((uxIso r).inv (mkPt d))
    have hxcU : xc ∈ U' := hbW hcB
    have hxdU : xd ∈ U' := hbW hdB
    have hmaps_p0 : ∀ v : Fin 2 → ℂ, fMor ((UX r).ι ((uxIso r).inv (mkPt v))) = p₀ := fun v => by
      have hsig : sigOf r = 0 := by fin_cases r <;> first | rfl | (simp at hr6)
      have hfeq : fMor ((UX r).ι ((uxIso r).inv (mkPt v))) =
          ((UX r).ι ≫ fMor) ((uxIso r).inv (mkPt v)) := rfl
      rw [ι_fMor, fChart_eq_iso] at hfeq
      have hih : (uxIso r).hom ((uxIso r).inv (mkPt v)) = mkPt v :=
        congrFun (congrArg (fun g => (g.base : _ → _)) (uxIso r).inv_hom_id) (mkPt v)
      have hspec : Spec.map (CommRingCat.ofHom (coneIncl r)) (mkPt v) =
          (hsig ▸ p₀Spec : Spec (.of (ConeAlg (sigSet (sigOf r))))) := by
        have haux : ∀ (sr : Fin 5) (hs : sr = 0) (φ : ConeAlg (sigSet sr) →+* ConeAlg (tauSet r)),
            (∀ j : Fin 4, φ (coneMon (mX ⟨j.1 + 1, by omega⟩) (hs ▸ mX_pos_dual j)) ∈
              (mkPt v).asIdeal) →
            Spec.map (CommRingCat.ofHom φ) (mkPt v) = hs ▸ p₀Spec := by
          intro sr hs φ hφ; subst hs
          exact (p₀Spec_iff _).mpr hφ
        refine haux (sigOf r) hsig (coneIncl r) fun j => ?_
        change MvPolynomial.eval v (rayFaceHom r t₀ 0 t₂'
          (coneMon (mX ⟨j.1 + 1, by omega⟩) (sigOf_dual_sub r (hsig ▸ mX_pos_dual j)))) = 0
        suffices hz : rayFaceHom r t₀ 0 t₂'
            (coneMon (mX ⟨j.1 + 1, by omega⟩) (sigOf_dual_sub r (hsig ▸ mX_pos_dual j))) = 0 by
          rw [hz, map_zero]
        rw [rayFaceHom_eq_zero_iff r t₀ 0 t₂' hperm']
        intro u hu
        have hu' : u = mX ⟨j.1 + 1, by omega⟩ :=
          Finset.mem_singleton.mp (single_support_subset hu)
        subst hu'
        rcases h56 with h5 | h6 <;> [rw [h5]; rw [h6]] <;>
          (fin_cases j <;> simp [mX, ray, dot])
      have hcomp : ((uxIso r).hom ≫ Spec.map (CommRingCat.ofHom (coneIncl r)) ≫
          (vxIso (sigOf r)).inv ≫ (VX (sigOf r)).ι) ((uxIso r).inv (mkPt v)) = p₀ := by
        change (VX (sigOf r)).ι ((vxIso (sigOf r)).inv
          (Spec.map (CommRingCat.ofHom (coneIncl r)) ((uxIso r).hom ((uxIso r).inv (mkPt v))))) = p₀
        have hp0s : ∀ (s : Fin 5) (hs : s = 0) (pt : Spec (.of (ConeAlg (sigSet s)))),
            pt = hs ▸ p₀Spec → (VX s).ι ((vxIso s).inv pt) = p₀ := by
          intro s hs pt hpt; subst hs; subst hpt; rfl
        exact hp0s (sigOf r) hsig _ (by rw [hih, hspec])
      exact hfeq.trans hcomp
    have hfcd : (fMor.resLE U U' hle) ⟨xc, hxcU⟩ = (fMor.resLE U U' hle) ⟨xd, hxdU⟩ := by
      apply Subtype.ext
      change ((fMor.resLE U U' hle) ≫ U.ι) ⟨xc, hxcU⟩ = ((fMor.resLE U U' hle) ≫ U.ι) ⟨xd, hxdU⟩
      rw [Scheme.Hom.resLE_comp_ι]
      change fMor xc = fMor xd
      rw [hmaps_p0 c, hmaps_p0 d]
    have hxcd : (⟨xc, hxcU⟩ : (U' : Scheme)) = ⟨xd, hxdU⟩ := by
      let g := fMor.resLE U U' hle
      have hli : ∀ z : (U' : Scheme), (inv g) (g z) = z := fun z =>
        congrFun (congrArg (fun k => (k.base : _ → _)) (IsIso.hom_inv_id g)) z
      have heq_inv : (inv g) (g ⟨xc, hxcU⟩) = (inv g) (g ⟨xd, hxdU⟩) :=
        congrArg (fun w => (inv g) w) hfcd
      rw [hli ⟨xc, hxcU⟩, hli ⟨xd, hxdU⟩] at heq_inv
      exact heq_inv
    have hsub : (uxIso r).inv (mkPt c) = (uxIso r).inv (mkPt d) :=
      Subtype.ext (congrArg (fun z : ↑U' => z.1) hxcd)
    have hmk := congrArg (uxIso r).hom hsub
    have hih : ∀ z, (uxIso r).hom ((uxIso r).inv z) = z :=
      fun z => congrFun (congrArg (fun g => (g.base : _ → _)) (uxIso r).inv_hom_id) z
    rw [hih, hih] at hmk
    exact hq_ne hmk

/-! ### Effective Cartier divisor `E₀ = 2 D_{u₁} + 2 D_{u₂}` with `E₀.support = Exc(f)` -/

def gE : Fin 7 → ℤ := ![-15, 0, 0, -2, 0, 13, 12]

lemma mPE_mem (r : Fin 10) : mP r + mE r ∈ LP := by
  rw [mem_LP_iff]; intro j; fin_cases r <;> fin_cases j <;> simp [mP, mE, gP, ray, dot]

lemma mPE_ge_gE (r : Fin 10) (j : Fin 7) : gE j ≤ dot (mP r + mE r) (ray j) := by
  fin_cases r <;> fin_cases j <;> simp [mP, mE, gE, ray, dot]

lemma mPE_eq_gE (r : Fin 10) (t : Fin 3) :
    dot (mP r + mE r) (ray (tau r t)) = gE (tau r t) := by
  fin_cases r <;> fin_cases t <;> simp [mP, mE, gE, tau, ray, dot]

lemma mE_overlap_dual (r₁ r₂ : Fin 10) :
    InDualCone (tauSet r₁) ((mP r₂ - mP r₁) + (mE r₂ - mE r₁)) := by
  have hdo : ∀ t : Fin 3,
      0 ≤ dot ((mP r₂ - mP r₁) + (mE r₂ - mE r₁)) (ray (tau r₁ t)) := fun t => by
    have heq : (mP r₂ - mP r₁) + (mE r₂ - mE r₁) = (mP r₂ + mE r₂) - (mP r₁ + mE r₁) := by abel
    rw [heq, dot_sub_left, mPE_eq_gE]
    linarith [mPE_ge_gE r₂ (tau r₁ t)]
  intro v hv
  simp only [tauSet, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · exact hdo 0
  · exact hdo 1
  · exact hdo 2

noncomputable def eAway (r : Fin 10) : Away (PolyGr LP) (polyGen (mP r) (mP_mem r)) :=
  (uxRingEquiv r).symm (coneMon (mE r) (mE_dual r))

noncomputable def eSec (r : Fin 10) : Γ(XPScheme, UX r) :=
  (Proj.awayToSection (PolyGr LP) (polyGen (mP r) (mP_mem r))).hom (eAway r)

lemma spec_toOpen_germ_isUnit {R : Type} [CommRing R] (a : R) (q : Spec (.of R)) :
    IsUnit ((Spec (.of R)).presheaf.germ ⊤ q trivial
      ((Scheme.ΓSpecIso (.of R)).inv.hom a)) ↔ a ∉ q.asIdeal := by
  let _ : q.asIdeal.IsPrime := q.isPrime
  let sTop : Γ(Spec (.of R), ⊤) := (Scheme.ΓSpecIso (.of R)).inv.hom a
  have hsec : ∀ (u : Γ(Spec (.of R), ⊤)) (hq : q ∈ (⊤ : (Spec (.of R)).Opens)),
      IsUnit (u.1 ⟨q, hq⟩) ↔
        IsUnit ((Spec (.of R)).presheaf.germ ⊤ q hq u) := by
    intro u hq
    refine ⟨fun hu => ?_, fun ⟨v, hv⟩ => ?_⟩
    · obtain ⟨V, hqV, _, f, g, hfg⟩ := u.2 ⟨q, hq⟩
      obtain ⟨hgq, hlocq⟩ := hfg ⟨q, hqV⟩
      have hfu : f ∉ q.asIdeal := by
        have hloc : Localization.mk f ⟨g, hgq⟩ = u.1 ⟨q, hq⟩ := hlocq.symm
        rw [← hloc, Localization.mk_eq_mk'] at hu
        intro hfm
        exact (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime q.asIdeal)
          q.asIdeal f).mp (by
            let gs : q.asIdeal.primeCompl := ⟨g, hgq⟩
            have hspec : algebraMap R (Localization.AtPrime q.asIdeal) g *
                IsLocalization.mk' (Localization.AtPrime q.asIdeal) f gs =
                algebraMap R (Localization.AtPrime q.asIdeal) f :=
              IsLocalization.mk'_spec' (Localization.AtPrime q.asIdeal) f gs
            rw [← hspec]
            exact (IsLocalization.map_units (Localization.AtPrime q.asIdeal) gs).mul hu) hfm
      let W : (Spec (.of R)).Opens := V ⊓ PrimeSpectrum.basicOpen f
      have hqW : q ∈ W := ⟨hqV, hfu⟩
      let invW : Γ(Spec (.of R), W) :=
        StructureSheaf.const g f W (fun x hx => hx.2)
      have hmul : (Spec (.of R)).presheaf.map (homOfLE (le_top : W ≤ ⊤)).op u * invW = 1 :=
        Subtype.ext (funext fun ⟨x, hxV, hxf⟩ => by
          obtain ⟨hgx, hlocx⟩ := hfg ⟨x, hxV⟩
          change u.1 ⟨x, trivial⟩ * Localization.mk g ⟨f, hxf⟩ = 1
          have hux : u.1 ⟨x, trivial⟩ = Localization.mk f ⟨g, hgx⟩ := hlocx
          rw [hux, Localization.mk_mul, ← Localization.mk_one,
            Localization.mk_eq_mk_iff, Localization.r_iff_exists]
          exact ⟨1, by dsimp; ring⟩)
      have hgm := congrArg (((Spec (.of R)).presheaf.germ W q hqW).hom) hmul
      rw [map_mul, map_one, (Spec (.of R)).presheaf.germ_res_apply] at hgm
      exact IsUnit.of_mul_eq_one _ hgm
    · obtain ⟨V, hqV, sV, hsV⟩ := (Spec (.of R)).presheaf.exists_germ_eq (x := q) v.inv
      have hgm : (Spec (.of R)).presheaf.germ V q hqV
          ((Spec (.of R)).presheaf.map (homOfLE (le_top : V ≤ ⊤)).op u * sV) =
          (Spec (.of R)).presheaf.germ V q hqV 1 := by
        rw [map_mul, map_one, (Spec (.of R)).presheaf.germ_res_apply, hsV, ← hv]; exact v.val_inv
      obtain ⟨W, hqW, i₁, _, hWeq⟩ :=
        (Spec (.of R)).presheaf.germ_eq q hqV hqV _ 1 hgm
      have hpt := congrFun (congrArg Subtype.val hWeq) ⟨q, hqW⟩
      exact IsUnit.of_mul_eq_one (sV.1 ⟨q, leOfHom i₁ hqW⟩) hpt
  rw [← hsec sTop trivial]
  change IsUnit (algebraMap R (Localization.AtPrime q.asIdeal) a) ↔ a ∉ q.asIdeal
  exact ⟨fun hu hm =>
      (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime q.asIdeal) q.asIdeal a).mp
        hu hm,
    fun hnm => IsLocalization.map_units (Localization.AtPrime q.asIdeal)
      (⟨a, hnm⟩ : q.asIdeal.primeCompl)⟩

lemma iso_germ_isUnit_iff {Y Z : Scheme.{0}} (e : Y ≅ Z) (z : Z) (s : Γ(Z, ⊤)) :
    IsUnit (Y.presheaf.germ ⊤ (e.inv z) trivial (e.hom.appTop s)) ↔
      IsUnit (Z.presheaf.germ ⊤ z trivial s) := by
  have h1 : Y.presheaf.germ ⊤ (e.inv z) trivial (e.hom.appTop s) =
      (e.hom.stalkMap (e.inv z)).hom
        (Z.presheaf.germ ⊤ (e.hom (e.inv z)) trivial s) :=
    (ConcreteCategory.congr_hom (Scheme.Hom.germ_stalkMap e.hom ⊤ (e.inv z) trivial) s).symm
  rw [h1]
  have : IsIso (e.hom.stalkMap (e.inv z)) := inferInstance
  let eqv := (asIso (e.hom.stalkMap (e.inv z))).commRingCatIsoToRingEquiv
  have hu : IsUnit ((e.hom.stalkMap (e.inv z)).hom
      (Z.presheaf.germ ⊤ (e.hom (e.inv z)) trivial s)) ↔
      IsUnit (Z.presheaf.germ ⊤ (e.hom (e.inv z)) trivial s) :=
    MulEquiv.isUnit_map eqv.toMulEquiv
  rw [hu, scheme_iso_inv_hom_apply e z]

lemma open_germ_isUnit_iff {Y : Scheme.{0}} (U : Y.Opens) (x : Y) (hx : x ∈ U) (s : Γ(Y, U)) :
    IsUnit (Y.presheaf.germ U x hx s) ↔
      IsUnit ((U : Scheme).presheaf.germ ⊤ ⟨x, hx⟩ trivial (U.topIso.inv.hom s)) := by
  let pt : (U : Scheme) := ⟨x, hx⟩
  have : IsIso (U.ι.stalkMap pt) := inferInstance
  let eqv := (asIso (U.ι.stalkMap pt)).commRingCatIsoToRingEquiv
  have htop_hom : U.ι.app U = U.topIso.inv ≫
      (U : Scheme).presheaf.map (homOfLE (le_top : U.ι ⁻¹ᵁ U ≤ ⊤)).op :=
    (congrArg Y.presheaf.map (Subsingleton.elim _ _)).trans (Y.presheaf.map_comp _ _)
  have hmap : eqv (Y.presheaf.germ U (U.ι pt) hx s) =
      (U : Scheme).presheaf.germ ⊤ pt trivial (U.topIso.inv.hom s) :=
    (ConcreteCategory.congr_hom (Scheme.Hom.germ_stalkMap U.ι U pt hx) s).trans (by
      change ((U : Scheme).presheaf.germ (U.ι ⁻¹ᵁ U) pt hx).hom ((U.ι.app U).hom s) = _
      rw [ConcreteCategory.congr_hom htop_hom s]
      exact (U : Scheme).presheaf.germ_res_apply
        (homOfLE (le_top : U.ι ⁻¹ᵁ U ≤ ⊤)) pt hx (U.topIso.inv.hom s))
  have hiff : IsUnit (eqv (Y.presheaf.germ U (U.ι pt) hx s)) ↔
      IsUnit (Y.presheaf.germ U (U.ι pt) hx s) :=
    MulEquiv.isUnit_map eqv.toMulEquiv
  rw [hmap] at hiff
  exact hiff.symm

lemma proj_awayToSection_germ_isUnit {A σ : Type} [CommRing A]
    [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    {g : A} (hg : g ∈ 𝒜 1) (a : Away 𝒜 g)
    (x : Proj 𝒜) (hx : x ∈ Proj.basicOpen 𝒜 g) :
    IsUnit ((Proj 𝒜).presheaf.germ (Proj.basicOpen 𝒜 g) x hx
      ((Proj.awayToSection 𝒜 g).hom a)) ↔
      a ∉ ((Proj.basicOpenIsoSpec 𝒜 g hg Nat.one_pos).hom ⟨x, hx⟩).asIdeal := by
  let U := Proj.basicOpen 𝒜 g
  let eB := Proj.basicOpenIsoSpec 𝒜 g hg Nat.one_pos
  have hopen := open_germ_isUnit_iff U x hx ((Proj.awayToSection 𝒜 g).hom a)
  rw [hopen]
  let sTop : Γ(Spec (.of (Away 𝒜 g)), ⊤) := (Scheme.ΓSpecIso (.of (Away 𝒜 g))).inv.hom a
  have htop : U.topIso.inv.hom ((Proj.awayToSection 𝒜 g).hom a) = eB.hom.appTop.hom sTop := by
    have h1 := ConcreteCategory.congr_hom (Proj.basicOpenToSpec_app_top 𝒜 g) sTop
    have h2 : (Scheme.ΓSpecIso (.of (Away 𝒜 g))).hom.hom sTop = a :=
      ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of (Away 𝒜 g))).inv_hom_id a
    change U.topIso.inv.hom ((Proj.awayToSection 𝒜 g).hom a) =
      ((Proj.basicOpenToSpec 𝒜 g).app ⊤).hom sTop
    rw [h1]
    exact congrArg (fun z => U.topIso.inv.hom ((Proj.awayToSection 𝒜 g).hom z)) h2.symm
  rw [htop]
  set pA := eB.hom ⟨x, hx⟩
  have hinv : eB.inv pA = ⟨x, hx⟩ :=
    congrFun (congrArg (fun g => (g.base : _ → _)) eB.hom_inv_id) ⟨x, hx⟩
  rw [← hinv, iso_germ_isUnit_iff eB pA sTop, spec_toOpen_germ_isUnit]

lemma eSec_germ_isUnit_iff (r : Fin 10) (x : XPScheme) (hx : x ∈ UX r) :
    IsUnit (XPScheme.presheaf.germ (UX r) x hx (eSec r)) ↔
      coneMon (mE r) (mE_dual r) ∉ ((uxIso r).hom ⟨x, hx⟩).asIdeal :=
  proj_awayToSection_germ_isUnit (PolyGr LP) (polyGen_mem (mP r) (mP_mem r)) (eAway r) x hx

lemma eSec_ne_zero (r : Fin 10) : eSec r ≠ 0 := by
  intro h0
  have : IsDomain (ConeAlg (tauSet r)) := inferInstance
  let η : Spec (.of (ConeAlg (tauSet r))) := ⟨⊥, Ideal.isPrime_bot⟩
  let x : XPScheme := (UX r).ι ((uxIso r).inv η)
  have hx : x ∈ UX r := Subtype.prop _
  have hq : (uxIso r).hom ⟨x, hx⟩ = η :=
    congrFun (congrArg (fun g => (g.base : _ → _)) (uxIso r).inv_hom_id) η
  have hne : coneMon (mE r) (mE_dual r) ≠ 0 := fun hc =>
    one_ne_zero ((single_coeff_same (mE r) 1).symm.trans
      (congrArg (fun z : ConeAlg (tauSet r) => z.1.coeff (mE r)) hc))
  have hnu : coneMon (mE r) (mE_dual r) ∉ ((uxIso r).hom ⟨x, hx⟩).asIdeal := by
    rw [hq]; exact hne
  have hu := (eSec_germ_isUnit_iff r x hx).mpr hnu
  rw [h0, map_zero] at hu
  have : Nontrivial (XPScheme.presheaf.stalk x) := inferInstance
  exact not_isUnit_zero hu

lemma proj_awayMap_toSection_apply {A σ : Type} [CommRing A]
    [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    {f g x : A} {m : ℕ} (hg : g ∈ 𝒜 m) (hx : x = f * g)
    {W : TopologicalSpace.Opens (Proj 𝒜)}
    (hU : W ≤ Proj.basicOpen 𝒜 x) (hV : W ≤ Proj.basicOpen 𝒜 f)
    (a : Away 𝒜 f) :
    ((Proj.awayToSection 𝒜 x) ≫ (Proj 𝒜).presheaf.map (homOfLE hU).op).hom
      (HomogeneousLocalization.awayMap 𝒜 hg hx a) =
      (Proj 𝒜).presheaf.map (homOfLE hV).op ((Proj.awayToSection 𝒜 f).hom a) := by
  have h1 := ConcreteCategory.congr_hom
    (Proj.awayMap_awayToSection 𝒜 (f := f) (g_deg := hg) (hx := hx)) a
  have h2 := congrArg (((Proj 𝒜).presheaf.map (homOfLE hU).op).hom) h1
  have h3 : ((Proj 𝒜).presheaf.map (homOfLE (Proj.basicOpen_mono 𝒜 f x ⟨g, hx⟩)).op ≫
      (Proj 𝒜).presheaf.map (homOfLE hU).op) = (Proj 𝒜).presheaf.map (homOfLE hV).op := by
    rw [← Functor.map_comp]; rfl
  exact h2.trans (ConcreteCategory.congr_hom h3 ((Proj.awayToSection 𝒜 f).hom a))

noncomputable def E₀ : EffectiveCartierDivisor XPScheme where
  ι := Fin 10
  U := UX
  hcov := uxCover
  f := eSec
  reg := fun r V hV => by
    by_cases hne : Nonempty V
    · have : Nonempty V := hne
      have : IsDomain Γ(XPScheme, V) := inferInstance
      have hres_ne : XPScheme.presheaf.map (homOfLE hV).op (eSec r) ≠ 0 := fun hz => by
        have : IsDomain (ConeAlg (tauSet r)) := inferInstance
        let η : Spec (.of (ConeAlg (tauSet r))) := ⟨⊥, Ideal.isPrime_bot⟩
        let xη : XPScheme := (UX r).ι ((uxIso r).inv η)
        have hxη_V : xη ∈ V := by
          let W0 : Set (Spec (.of (ConeAlg (tauSet r)))) :=
            ((uxIso r).inv ⁻¹ᵁ ((UX r).ι ⁻¹ᵁ V) : TopologicalSpace.Opens _)
          have hW0_open : IsOpen W0 := ((uxIso r).inv ⁻¹ᵁ ((UX r).ι ⁻¹ᵁ V)).isOpen
          have hW0_ne : W0.Nonempty := by
            let y := hne.some
            refine ⟨(uxIso r).hom ⟨y.1, hV y.2⟩, ?_⟩
            change (UX r).ι ((uxIso r).inv ((uxIso r).hom ⟨y.1, hV y.2⟩)) ∈ V
            have hhi : (uxIso r).inv ((uxIso r).hom ⟨y.1, hV y.2⟩) = ⟨y.1, hV y.2⟩ :=
              congrFun (congrArg (fun g => (g.base : _ → _)) (uxIso r).hom_inv_id) _
            rw [hhi]; exact y.2
          obtain ⟨q0, hq0⟩ := hW0_ne
          obtain ⟨_, ⟨b, rfl⟩, hqb, hbW⟩ :=
            PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hq0 hW0_open
          have hb0 : b ≠ 0 := fun h0 => hqb (h0 ▸ Ideal.zero_mem _)
          exact hbW (show b ∉ (⊥ : Ideal (ConeAlg (tauSet r))) from hb0)
        have hgerm : XPScheme.presheaf.germ V xη hxη_V
            (XPScheme.presheaf.map (homOfLE hV).op (eSec r)) =
            XPScheme.presheaf.germ (UX r) xη (hV hxη_V) (eSec r) :=
          XPScheme.presheaf.germ_res_apply (homOfLE hV) xη hxη_V (eSec r)
        rw [hz, map_zero] at hgerm
        have hq : (uxIso r).hom ⟨xη, hV hxη_V⟩ = η :=
          congrFun (congrArg (fun g => (g.base : _ → _)) (uxIso r).inv_hom_id) η
        have hne_mon : coneMon (mE r) (mE_dual r) ≠ 0 := fun hc =>
          one_ne_zero ((single_coeff_same (mE r) 1).symm.trans
            (congrArg (fun z : ConeAlg (tauSet r) => z.1.coeff (mE r)) hc))
        have hu := (eSec_germ_isUnit_iff r xη (hV hxη_V)).mpr (by rw [hq]; exact hne_mon)
        rw [← hgerm] at hu
        have : Nontrivial (XPScheme.presheaf.stalk xη) := inferInstance
        exact not_isUnit_zero hu
      exact mul_right_injective₀ hres_ne
    · intro s₁ s₂ _
      have hemp : IsEmpty V := not_nonempty_iff.mp hne
      exact TopCat.Presheaf.IsSheaf.section_ext XPScheme.sheaf.2 fun y hy =>
        False.elim (hemp.false ⟨y, hy⟩)
  compat := fun r₁ r₂ => by
    let g₁ := polyGen (mP r₁) (mP_mem r₁); let g₂ := polyGen (mP r₂) (mP_mem r₂)
    let aP1 : Away (PolyGr LP) g₁ →+* Away (PolyGr LP) (g₁ * g₂) :=
      HomogeneousLocalization.awayMap (PolyGr LP) (polyGen_mem (mP r₂) (mP_mem r₂)) rfl
    let aP2 : Away (PolyGr LP) g₂ →+* Away (PolyGr LP) (g₁ * g₂) :=
      HomogeneousLocalization.awayMap (PolyGr LP) (polyGen_mem (mP r₁) (mP_mem r₁)) (mul_comm _ _)
    obtain ⟨ψ, hψ_inj, hψ1, hψ2, hψ_mk⟩ :=
      awayPair_toLaur_injective (mP r₁) (mP r₂) (mP_mem r₁) (mP_mem r₂)
    let mkG1 := Away.mk (PolyGr LP) (polyGen_mul_mem (mP r₁) (mP r₂) (mP_mem r₁) (mP_mem r₂))
      1 (g₁ ^ 2) (by simpa using SetLike.pow_mem_graded 2 (polyGen_mem (mP r₁) (mP_mem r₁)))
    let mkG2 := Away.mk (PolyGr LP) (polyGen_mul_mem (mP r₁) (mP r₂) (mP_mem r₁) (mP_mem r₂))
      1 (g₂ ^ 2) (by simpa using SetLike.pow_mem_graded 2 (polyGen_mem (mP r₂) (mP_mem r₂)))
    let u12 : Away (PolyGr LP) (g₁ * g₂) :=
      aP1 ((uxRingEquiv r₁).symm (coneMon _ (mE_overlap_dual r₁ r₂))) * mkG1
    let u21 : Away (PolyGr LP) (g₁ * g₂) :=
      aP2 ((uxRingEquiv r₂).symm (coneMon _ (mE_overlap_dual r₂ r₁))) * mkG2
    have hce : ∀ (r : Fin 10) (w : Vec) (hw : InDualCone (tauSet r) w),
        awayToLaur (mP r) (mP_mem r) ((uxRingEquiv r).symm (coneMon w hw)) =
          AddMonoidAlgebra.single w 1 := fun r w hw => by
      exact uxRingEquiv_symm_laur r (coneMon w hw)
    have hψ_u12 : ψ u12 = AddMonoidAlgebra.single (mE r₂ - mE r₁) 1 := by
      dsimp [u12]; rw [map_mul, hψ1, hce, hψ_mk]
      -- `(g₁ ^ 2).1` shifted by `mP r₁ + mP r₂` is `single (mP r₁ - mP r₂) 1`:
      rw [polyGen_pow_val, ambShift_single, AddMonoidAlgebra.single_mul_single, one_mul]
      congr 1; simp only [one_smul, two_smul]; abel
    have hψ_u21 : ψ u21 = AddMonoidAlgebra.single (mE r₁ - mE r₂) 1 := by
      dsimp [u21]; rw [map_mul, hψ2, hce, hψ_mk]
      -- `(g₂ ^ 2).1` shifted by `mP r₁ + mP r₂` is `single (mP r₂ - mP r₁) 1`:
      rw [polyGen_pow_val, ambShift_single, AddMonoidAlgebra.single_mul_single, one_mul]
      congr 1; simp only [one_smul, two_smul]; abel
    have huv : u12 * u21 = 1 := hψ_inj (by
      rw [map_mul, map_one, hψ_u12, hψ_u21, AddMonoidAlgebra.single_mul_single, one_mul,
        sub_add_sub_cancel, sub_self]; rfl)
    have hrel : aP2 (eAway r₂) = u12 * aP1 (eAway r₁) := hψ_inj (by
      rw [map_mul, hψ2, hψ1, hψ_u12]; dsimp only [eAway]
      rw [hce, hce, AddMonoidAlgebra.single_mul_single, one_mul, sub_add_cancel])
    have hUeq : Proj.basicOpen (PolyGr LP) (g₁ * g₂) = UX r₁ ⊓ UX r₂ :=
      Proj.basicOpen_mul (PolyGr LP) g₁ g₂
    let toΓ : Away (PolyGr LP) (g₁ * g₂) →+* Γ(XPScheme, UX r₁ ⊓ UX r₂) :=
      ((Proj.awayToSection (PolyGr LP) (g₁ * g₂)) ≫
        XPScheme.presheaf.map (homOfLE hUeq.ge).op).hom
    let uUnit : Γ(XPScheme, UX r₁ ⊓ UX r₂)ˣ :=
      ⟨toΓ u12, toΓ u21, by rw [← map_mul toΓ, huv, map_one toΓ],
        by rw [← map_mul toΓ, mul_comm u21 u12, huv, map_one toΓ]⟩
    refine ⟨uUnit, ?_⟩
    have hm1 : toΓ (aP1 (eAway r₁)) =
        XPScheme.presheaf.map (homOfLE inf_le_left).op (eSec r₁) :=
      proj_awayMap_toSection_apply (PolyGr LP) (polyGen_mem (mP r₂) (mP_mem r₂)) rfl
        hUeq.ge (inf_le_left : UX r₁ ⊓ UX r₂ ≤ UX r₁) (eAway r₁)
    have hm2 : toΓ (aP2 (eAway r₂)) =
        XPScheme.presheaf.map (homOfLE inf_le_right).op (eSec r₂) :=
      proj_awayMap_toSection_apply (PolyGr LP) (polyGen_mem (mP r₁) (mP_mem r₁))
        (mul_comm g₁ g₂) hUeq.ge (inf_le_right : UX r₁ ⊓ UX r₂ ≤ UX r₂) (eAway r₂)
    rw [← hm1, ← hm2, ← show toΓ u12 = (uUnit : Γ(XPScheme, UX r₁ ⊓ UX r₂)) from rfl,
      ← map_mul toΓ, hrel]

lemma E₀_support : E₀.support = exceptionalLocus fMor := by
  rw [exceptionalLocus_eq]
  ext x
  refine ⟨fun ⟨r, hxr, hnu⟩ => ?_, fun hfx => ?_⟩
  · let r' : Fin 10 := r
    have hm : coneMon (mE r') (mE_dual r') ∈ ((uxIso r').hom ⟨x, hxr⟩).asIdeal :=
      not_not.mp (mt (eSec_germ_isUnit_iff r' x hxr).mpr hnu)
    have hr6 : r'.1 < 6 := by
      by_contra hge
      have hm0 : mE r' = 0 := by
        have hno : ∀ k : Fin 10, ¬ k.1 < 6 → mE k = 0 := fun k hk => by
          fin_cases k <;> simp at hk <;> rfl
        exact hno r' hge
      have h1 : coneMon (mE r') (mE_dual r') = 1 := by
        apply Subtype.ext; simp [coneMon, hm0]; rfl
      exact ((uxIso r').hom ⟨x, hxr⟩).isPrime.ne_top
        (Ideal.eq_top_of_isUnit_mem _ (h1 ▸ hm) isUnit_one)
    obtain ⟨t₀, t₁, t₂, hperm, h56, hker⟩ := (mE_iff_exc_ideal r' hr6 _).mp hm
    have hsig : sigOf r' = 0 := by
      have hs0 : ∀ k : Fin 10, k.1 < 6 → sigOf k = 0 := fun k hk => by
        fin_cases k <;> simp at hk <;> rfl
      exact hs0 r' hr6
    obtain ⟨hfx0, hpt⟩ := fMor_chart_point r' x hxr
    have hp0_eq : ∀ (sr : Fin 5) (hs : sr = 0) (hz : fMor x ∈ VX sr),
        (∀ j : Fin 4, coneMon (mX ⟨j.1 + 1, by omega⟩) (hs ▸ mX_pos_dual j) ∈
          ((vxIso sr).hom ⟨fMor x, hz⟩).asIdeal) → fMor x = p₀ := by
      intro sr hs hz hall; subst hs
      have hq := (p₀Spec_iff _).mpr hall
      have hinv : (⟨fMor x, hz⟩ : (VX 0 : Scheme)) = (vxIso 0).inv p₀Spec := by
        rw [← hq]
        exact (congrFun (congrArg (fun g => (g.base : _ → _)) (vxIso 0).hom_inv_id) _).symm
      exact congrArg (VX 0).ι hinv
    refine hp0_eq (sigOf r') hsig hfx0 fun j => ?_
    rw [hpt]
    refine hker ((rayFaceHom_eq_zero_iff r' t₀ t₁ t₂ hperm _).mpr fun u hu => ?_)
    have : u = mX ⟨j.1 + 1, by omega⟩ :=
      Finset.mem_singleton.mp (single_support_subset hu)
    subst this
    rcases h56 with h5 | h6 <;> [rw [h5]; rw [h6]] <;> (fin_cases j <;> simp [mX, ray, dot])
  · have hcov : x ∈ iSup UX := by rw [uxCover]; trivial
    obtain ⟨r, hxr⟩ := TopologicalSpace.Opens.mem_iSup.mp hcov
    have hr6 : r.1 < 6 := by
      by_contra hge
      let j : Fin 4 := ⟨r.1 - 6, by omega⟩
      have hj : (⟨j.1 + 6, by omega⟩ : Fin 10) = r := Fin.ext (by dsimp [j]; omega)
      exact (fMor_eq_p₀_iff x).mp hfx j (hj.symm ▸ hxr)
    refine ⟨r, hxr, fun hu =>
      ((eSec_germ_isUnit_iff r x hxr).mp hu) (mE_in_exc_ideal r hr6 x hxr hfx)⟩

/-! ### Section 5: Wall Curves `C₁, C₂`, Monomial Valuations, and `OMA.disproof` -/

/-! #### 5.1 Local fraction representations on toric charts `UX r` -/

noncomputable def chartOpenEmb (r : Fin 10) :
    Spec (.of (ConeAlg (tauSet r))) ⟶ XPScheme :=
  (uxIso r).inv ≫ (UX r).ι

instance (r : Fin 10) : IsOpenImmersion (chartOpenEmb r) := by
  dsimp [chartOpenEmb]; infer_instance

lemma chartOpenEmb_apply (r : Fin 10) (q : Spec (.of (ConeAlg (tauSet r)))) :
    chartOpenEmb r q = (UX r).ι ((uxIso r).inv q) := rfl

lemma chartOpenEmb_hom_inv (r : Fin 10) (q : Spec (.of (ConeAlg (tauSet r)))) :
    (uxIso r).hom ⟨chartOpenEmb r q, Subtype.prop _⟩ = q :=
  congrFun (congrArg (fun g => (g.base : _ → _)) (uxIso r).inv_hom_id) q

def IsLocalRep (W : XPScheme.Opens) (s : Γ(XPScheme, W)) (r : Fin 10)
    (h b : ConeAlg (tauSet r)) : Prop :=
  ∃ hle : PrimeSpectrum.basicOpen b ≤ chartOpenEmb r ⁻¹ᵁ W,
    StructureSheaf.const h b (PrimeSpectrum.basicOpen b) le_rfl =
      ((chartOpenEmb r).appLE W (PrimeSpectrum.basicOpen b) hle).hom s

lemma exists_localRep (W : XPScheme.Opens) (s : Γ(XPScheme, W)) (r : Fin 10)
    (q : Spec (.of (ConeAlg (tauSet r)))) (hqW : chartOpenEmb r q ∈ W) :
    ∃ h b : ConeAlg (tauSet r), b ∉ q.asIdeal ∧ IsLocalRep W s r h b := by
  let U0 := chartOpenEmb r ⁻¹ᵁ W
  let s0 : Γ(Spec (.of (ConeAlg (tauSet r))), U0) :=
    ((chartOpenEmb r).appLE W U0 le_rfl).hom s
  obtain ⟨b, hqb, hle, h, hconst⟩ := StructureSheaf.exists_const U0 s0 q hqW
  refine ⟨h, b, hqb, hle, hconst.trans ?_⟩
  exact ConcreteCategory.congr_hom
    (Scheme.Hom.appLE_map (chartOpenEmb r) (e := le_rfl) (homOfLE hle).op) s

lemma const_germ_isUnit_iff {R : Type} [CommRing R] (h b : R) (q : Spec (.of R))
    (hqb : q ∈ PrimeSpectrum.basicOpen b) :
    IsUnit ((Spec (.of R)).presheaf.germ (PrimeSpectrum.basicOpen b) q hqb
      (StructureSheaf.const h b (PrimeSpectrum.basicOpen b) le_rfl)) ↔
      h ∉ q.asIdeal := by
  let cB : Γ(Spec (.of R), PrimeSpectrum.basicOpen b) :=
    StructureSheaf.const h b (PrimeSpectrum.basicOpen b) le_rfl
  let gB : Γ(Spec (.of R), PrimeSpectrum.basicOpen b) :=
    (Spec (.of R)).presheaf.map (homOfLE le_top).op ((Scheme.ΓSpecIso (.of R)).inv.hom b)
  let hB : Γ(Spec (.of R), PrimeSpectrum.basicOpen b) :=
    (Spec (.of R)).presheaf.map (homOfLE le_top).op ((Scheme.ΓSpecIso (.of R)).inv.hom h)
  have h1top : PrimeSpectrum.basicOpen b ≤ PrimeSpectrum.basicOpen (1 : R) := fun _ _ =>
    by rw [PrimeSpectrum.basicOpen_one]; trivial
  have hmul : cB * gB = hB :=
    Subtype.ext (funext fun x =>
      congrFun (congrArg Subtype.val
        (StructureSheaf.const_mul_cancel h b 1 (PrimeSpectrum.basicOpen b)
          (fun _ hx => hx) h1top)) x)
  have hgm := congrArg (((Spec (.of R)).presheaf.germ (PrimeSpectrum.basicOpen b) q hqb).hom) hmul
  rw [map_mul] at hgm
  have hg_eq : (Spec (.of R)).presheaf.germ (PrimeSpectrum.basicOpen b) q hqb gB =
      (Spec (.of R)).presheaf.germ ⊤ q trivial ((Scheme.ΓSpecIso (.of R)).inv.hom b) :=
    (Spec (.of R)).presheaf.germ_res_apply (homOfLE le_top) q hqb _
  have hh_eq : (Spec (.of R)).presheaf.germ (PrimeSpectrum.basicOpen b) q hqb hB =
      (Spec (.of R)).presheaf.germ ⊤ q trivial ((Scheme.ΓSpecIso (.of R)).inv.hom h) :=
    (Spec (.of R)).presheaf.germ_res_apply (homOfLE le_top) q hqb _
  have hug : IsUnit ((Spec (.of R)).presheaf.germ (PrimeSpectrum.basicOpen b) q hqb gB) := by
    rw [hg_eq, spec_toOpen_germ_isUnit]; exact hqb
  rw [← spec_toOpen_germ_isUnit h q, ← hh_eq, ← hgm]
  exact ⟨fun hu => hu.mul hug, fun hprod => isUnit_of_mul_isUnit_left hprod⟩

lemma const_eq_imp_mul_eq {R : Type} [CommRing R] [IsDomain R]
    {h₁ b₁ h₂ b₂ d : R} (hd : d ≠ 0)
    (hu₁ : PrimeSpectrum.basicOpen d ≤ PrimeSpectrum.basicOpen b₁)
    (hu₂ : PrimeSpectrum.basicOpen d ≤ PrimeSpectrum.basicOpen b₂)
    (heq : StructureSheaf.const h₁ b₁ (PrimeSpectrum.basicOpen d) hu₁ =
      StructureSheaf.const h₂ b₂ (PrimeSpectrum.basicOpen d) hu₂) :
    h₁ * b₂ = h₂ * b₁ := by
  let η : PrimeSpectrum.Top R := ⟨⊥, Ideal.isPrime_bot⟩
  have hη : η ∈ PrimeSpectrum.basicOpen d := hd
  have hval := congrFun (congrArg Subtype.val heq) ⟨η, hη⟩
  have hv1 : (StructureSheaf.const h₁ b₁ (PrimeSpectrum.basicOpen d) hu₁).1 ⟨η, hη⟩ =
      Localization.mk h₁ ⟨b₁, hu₁ hη⟩ := rfl
  have hv2 : (StructureSheaf.const h₂ b₂ (PrimeSpectrum.basicOpen d) hu₂).1 ⟨η, hη⟩ =
      Localization.mk h₂ ⟨b₂, hu₂ hη⟩ := rfl
  rw [hv1, hv2, Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hval
  rcases hval with ⟨⟨c, hc⟩, hceq⟩
  have hc0 : c ≠ 0 := hc
  exact mul_left_cancel₀ hc0 (by linear_combination hceq)

lemma localRep_mem (W : XPScheme.Opens) (s : Γ(XPScheme, W)) (r : Fin 10)
    {h b : ConeAlg (tauSet r)} (hrep : IsLocalRep W s r h b)
    {q : Spec (.of (ConeAlg (tauSet r)))} (hqb : b ∉ q.asIdeal) :
    chartOpenEmb r q ∈ W :=
  hrep.choose hqb

lemma localRep_germ_isUnit_iff (W : XPScheme.Opens) (s : Γ(XPScheme, W)) (r : Fin 10)
    {h b : ConeAlg (tauSet r)} (hrep : IsLocalRep W s r h b)
    {q : Spec (.of (ConeAlg (tauSet r)))} (hqb : b ∉ q.asIdeal) :
    IsUnit (XPScheme.presheaf.germ W (chartOpenEmb r q) (hrep.choose hqb) s) ↔
      h ∉ q.asIdeal := by
  rcases hrep with ⟨hle, hconst⟩
  have hst : ((chartOpenEmb r).stalkMap q).hom
      (XPScheme.presheaf.germ W (chartOpenEmb r q) (hle hqb) s) =
      (Spec (.of (ConeAlg (tauSet r)))).presheaf.germ (PrimeSpectrum.basicOpen b) q hqb
        (StructureSheaf.const h b _ le_rfl) := by
    have hg := ConcreteCategory.congr_hom
      (Scheme.Hom.germ_stalkMap (chartOpenEmb r) W q (hle hqb)) s
    have hres := ((Spec (.of (ConeAlg (tauSet r)))).presheaf.germ_res_apply
      (homOfLE hle) q hqb (((chartOpenEmb r).app W).hom s)).symm
    exact hg.trans (hres.trans (congrArg
      (((Spec (.of (ConeAlg (tauSet r)))).presheaf.germ (PrimeSpectrum.basicOpen b) q hqb).hom)
      hconst.symm))
  have : IsIso ((chartOpenEmb r).stalkMap q) := inferInstance
  let eqv := (asIso ((chartOpenEmb r).stalkMap q)).commRingCatIsoToRingEquiv
  have hu : IsUnit (XPScheme.presheaf.germ W (chartOpenEmb r q) (hle hqb) s) ↔
      IsUnit (((chartOpenEmb r).stalkMap q).hom
        (XPScheme.presheaf.germ W (chartOpenEmb r q) (hle hqb) s)) :=
    (MulEquiv.isUnit_map eqv.toMulEquiv).symm
  rw [hu, hst]; exact const_germ_isUnit_iff h b q hqb

lemma localRep_mul (W : XPScheme.Opens) (s₁ s₂ : Γ(XPScheme, W)) (r : Fin 10)
    {h₁ b₁ h₂ b₂ : ConeAlg (tauSet r)}
    (hr₁ : IsLocalRep W s₁ r h₁ b₁) (hr₂ : IsLocalRep W s₂ r h₂ b₂) :
    IsLocalRep W (s₁ * s₂) r (h₁ * h₂) (b₁ * b₂) := by
  rcases hr₁ with ⟨hle₁, hc₁⟩; rcases hr₂ with ⟨hle₂, hc₂⟩
  have hsub₁ : PrimeSpectrum.basicOpen (b₁ * b₂) ≤ PrimeSpectrum.basicOpen b₁ := by
    rw [PrimeSpectrum.basicOpen_mul]; exact inf_le_left
  have hsub₂ : PrimeSpectrum.basicOpen (b₁ * b₂) ≤ PrimeSpectrum.basicOpen b₂ := by
    rw [PrimeSpectrum.basicOpen_mul]; exact inf_le_right
  refine ⟨hsub₁.trans hle₁, ?_⟩
  rw [map_mul]
  have e1 := congrArg
    (((Spec (.of (ConeAlg (tauSet r)))).presheaf.map (homOfLE hsub₁).op).hom) hc₁
  have e2 := congrArg
    (((Spec (.of (ConeAlg (tauSet r)))).presheaf.map (homOfLE hsub₂).op).hom) hc₂
  have r1 : ((Spec (.of (ConeAlg (tauSet r)))).presheaf.map (homOfLE hsub₁).op).hom
      (((chartOpenEmb r).appLE W _ hle₁).hom s₁) =
      ((chartOpenEmb r).appLE W _ (hsub₁.trans hle₁)).hom s₁ :=
    ConcreteCategory.congr_hom
      (Scheme.Hom.appLE_map (chartOpenEmb r) (e := hle₁) (homOfLE hsub₁).op) s₁
  have r2 : ((Spec (.of (ConeAlg (tauSet r)))).presheaf.map (homOfLE hsub₂).op).hom
      (((chartOpenEmb r).appLE W _ hle₂).hom s₂) =
      ((chartOpenEmb r).appLE W _ (hsub₁.trans hle₁)).hom s₂ :=
    ConcreteCategory.congr_hom
      (Scheme.Hom.appLE_map (chartOpenEmb r) (e := hle₂) (homOfLE hsub₂).op) s₂
  rw [← r1, ← r2, ← e1, ← e2]
  exact (StructureSheaf.const_mul h₁ h₂ b₁ b₂
    (PrimeSpectrum.basicOpen (b₁ * b₂)) hsub₁ hsub₂).symm

lemma localRep_one (W : XPScheme.Opens) (r : Fin 10) (b : ConeAlg (tauSet r))
    (hle : PrimeSpectrum.basicOpen b ≤ chartOpenEmb r ⁻¹ᵁ W) :
    IsLocalRep W 1 r b b :=
  ⟨hle, by rw [map_one]; exact StructureSheaf.const_self b _ le_rfl⟩

lemma localRep_pow (W : XPScheme.Opens) (s : Γ(XPScheme, W)) (r : Fin 10)
    {h b : ConeAlg (tauSet r)} (hr : IsLocalRep W s r h b)
    (m : ℕ) (hm : 1 ≤ m) : IsLocalRep W (s ^ m) r (h ^ m) (b ^ m) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  clear hm
  induction k with
  | zero => rwa [pow_one, pow_one, pow_one]
  | succ k ih =>
    have hmul := @localRep_mul W (s ^ (k + 1)) s r (h ^ (k + 1)) (b ^ (k + 1)) h b ih hr
    simpa only [← pow_succ] using hmul

lemma localRep_res {W₁ W₂ : XPScheme.Opens} (hW : W₁ ≤ W₂) (s : Γ(XPScheme, W₂))
    (r : Fin 10) {h b : ConeAlg (tauSet r)} (hr : IsLocalRep W₂ s r h b)
    (d : ConeAlg (tauSet r)) (hd : PrimeSpectrum.basicOpen d ≤ chartOpenEmb r ⁻¹ᵁ W₁) :
    IsLocalRep W₁ (XPScheme.presheaf.map (homOfLE hW).op s) r (h * d) (b * d) := by
  rcases hr with ⟨hle, hc⟩
  have hsub₁ : PrimeSpectrum.basicOpen (b * d) ≤ PrimeSpectrum.basicOpen b := by
    rw [PrimeSpectrum.basicOpen_mul]; exact inf_le_left
  have hsub₂ : PrimeSpectrum.basicOpen (b * d) ≤ PrimeSpectrum.basicOpen d := by
    rw [PrimeSpectrum.basicOpen_mul]; exact inf_le_right
  refine ⟨hsub₂.trans hd, ?_⟩
  have hm1 : ((chartOpenEmb r).appLE W₁ (PrimeSpectrum.basicOpen (b * d)) (hsub₂.trans hd)).hom
      (XPScheme.presheaf.map (homOfLE hW).op s) =
      ((chartOpenEmb r).appLE W₂ (PrimeSpectrum.basicOpen (b * d)) (hsub₁.trans hle)).hom s :=
    ConcreteCategory.congr_hom
      (Scheme.Hom.map_appLE (chartOpenEmb r) (e := hsub₂.trans hd) (homOfLE hW).op) s
  have hm2 : ((Spec (.of (ConeAlg (tauSet r)))).presheaf.map (homOfLE hsub₁).op).hom
      (((chartOpenEmb r).appLE W₂ (PrimeSpectrum.basicOpen b) hle).hom s) =
      ((chartOpenEmb r).appLE W₂ (PrimeSpectrum.basicOpen (b * d)) (hsub₁.trans hle)).hom s :=
    ConcreteCategory.congr_hom
      (Scheme.Hom.appLE_map (chartOpenEmb r) (e := hle) (homOfLE hsub₁).op) s
  rw [hm1, ← hm2, ← hc]
  have hs := StructureSheaf.const_self d (PrimeSpectrum.basicOpen (b * d)) hsub₂
  have hm := StructureSheaf.const_mul h d b d (PrimeSpectrum.basicOpen (b * d)) hsub₁ hsub₂
  rw [hs, mul_one] at hm
  exact hm.symm

lemma proj_pair_chart_comp {A σ C : Type} [CommRing A] [CommRing C]
    [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    {g₁ g₂ x : A} (hg₁ : g₁ ∈ 𝒜 1) (hg₂ : g₂ ∈ 𝒜 1) (hx : x = g₁ * g₂)
    (e : Away 𝒜 g₁ ≃+* C) :
    Spec.map (CommRingCat.ofHom
        ((HomogeneousLocalization.awayMap 𝒜 hg₂ hx).comp e.symm.toRingHom)) ≫
      ((Spec.map (CommRingCat.ofHom e.toRingHom) ≫
        (Proj.basicOpenIsoSpec 𝒜 g₁ hg₁ Nat.one_pos).inv) ≫
        (Proj.basicOpen 𝒜 g₁).ι) =
    Proj.awayι 𝒜 x (hx ▸ SetLike.GradedMul.mul_mem hg₁ hg₂) (by omega) := by
  have hsc : Spec.map (CommRingCat.ofHom
      ((HomogeneousLocalization.awayMap 𝒜 hg₂ hx).comp e.symm.toRingHom)) =
      Spec.map (CommRingCat.ofHom (HomogeneousLocalization.awayMap 𝒜 hg₂ hx)) ≫
        Spec.map (CommRingCat.ofHom e.symm.toRingHom) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hid : Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫
      Spec.map (CommRingCat.ofHom e.toRingHom) = 𝟙 _ := by
    rw [← Spec.map_comp, ← Spec.map_id]; congr 1; apply CommRingCat.hom_ext; ext; simp
  have haw : (Proj.basicOpenIsoSpec 𝒜 g₁ hg₁ Nat.one_pos).inv ≫ (Proj.basicOpen 𝒜 g₁).ι =
      Proj.awayι 𝒜 g₁ hg₁ Nat.one_pos := rfl
  rw [hsc, Category.assoc, ← Category.assoc (Spec.map (CommRingCat.ofHom e.symm.toRingHom)),
    ← Category.assoc (Spec.map (CommRingCat.ofHom e.symm.toRingHom)), hid, Category.id_comp, haw]
  exact Proj.SpecMap_awayMap_awayι 𝒜 (f_deg := hg₁) (g_deg := hg₂) (hm := Nat.one_pos) (hx := hx)

lemma hom_appLE_comp_eq {S₁ S₂ T : Scheme.{0}} {f : S₁ ⟶ S₂} {c : S₂ ⟶ T} {ι : S₁ ⟶ T}
    (hcomp : f ≫ c = ι) {W W₀ : T.Opens} (h0 : W₀ ≤ W) {U : S₂.Opens} {V : S₁.Opens}
    (hle : U ≤ c ⁻¹ᵁ W) (hVU : V ≤ f ⁻¹ᵁ U) (hV0 : V ≤ ι ⁻¹ᵁ W₀) :
    c.appLE W U hle ≫ f.appLE U V hVU =
      T.presheaf.map (homOfLE h0).op ≫ ι.appLE W₀ V hV0 := by
  subst hcomp
  exact (Scheme.Hom.appLE_comp_appLE f c W U V hle hVU).trans
    (Scheme.Hom.map_appLE (f ≫ c) hV0 (homOfLE h0).op).symm

lemma localRep_cross_eq {W₁ W₂ : XPScheme.Opens} {s₁ : Γ(XPScheme, W₁)} {s₂ : Γ(XPScheme, W₂)}
    {W₀ : XPScheme.Opens} (h01 : W₀ ≤ W₁) (h02 : W₀ ≤ W₂) (hW₀ : (W₀ : Set XPScheme).Nonempty)
    (hs : XPScheme.presheaf.map (homOfLE h01).op s₁ =
      XPScheme.presheaf.map (homOfLE h02).op s₂)
    {r₁ r₂ : Fin 10} {h₁ b₁ : ConeAlg (tauSet r₁)} {h₂ b₂ : ConeAlg (tauSet r₂)}
    (hr₁ : IsLocalRep W₁ s₁ r₁ h₁ b₁) (hr₂ : IsLocalRep W₂ s₂ r₂ h₂ b₂)
    (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) :
    h₁.1 * b₂.1 = h₂.1 * b₁.1 := by
  let g₁ := polyGen (mP r₁) (mP_mem r₁); let g₂ := polyGen (mP r₂) (mP_mem r₂)
  let A12 := Away (PolyGr LP) (g₁ * g₂)
  obtain ⟨ψ, hψ_inj, hψ1, hψ2, _⟩ :=
    awayPair_toLaur_injective (mP r₁) (mP r₂) (mP_mem r₁) (mP_mem r₂)
  have hdomA : IsDomain A12 :=
    away_isDomain (PolyGr LP) (g₁ * g₂) (polyGen_mul_mem _ _ _ _) fun n h0 => by
      have := congrArg (fun z : PolyAlg LP => z.1.coeff (2 * n, n • (mP r₁ + mP r₂))) h0
      rw [polyGen_mul_pow_val] at this
      change (Finsupp.single _ (1 : ℂ)) _ = 0 at this; simp at this
  let φ₁ : ConeAlg (tauSet r₁) →+* A12 :=
    (HomogeneousLocalization.awayMap (PolyGr LP) (polyGen_mem (mP r₂) (mP_mem r₂)) rfl).comp
      (uxRingEquiv r₁).symm.toRingHom
  let φ₂ : ConeAlg (tauSet r₂) →+* A12 :=
    (HomogeneousLocalization.awayMap (PolyGr LP) (polyGen_mem (mP r₁) (mP_mem r₁))
      (mul_comm _ _)).comp (uxRingEquiv r₂).symm.toRingHom
  have hψφ₁ : ∀ a : ConeAlg (tauSet r₁), ψ (φ₁ a) = a.1 := fun a => by
    dsimp [φ₁]; rw [hψ1]; exact uxRingEquiv_symm_laur r₁ a
  have hψφ₂ : ∀ a : ConeAlg (tauSet r₂), ψ (φ₂ a) = a.1 := fun a => by
    dsimp [φ₂]; rw [hψ2]; exact uxRingEquiv_symm_laur r₂ a
  let ι12 : Spec (.of A12) ⟶ XPScheme :=
    Proj.awayι (PolyGr LP) (g₁ * g₂) (polyGen_mul_mem _ _ _ _) (by norm_num)
  have hcomp₁ : Spec.map (CommRingCat.ofHom φ₁) ≫ chartOpenEmb r₁ = ι12 :=
    proj_pair_chart_comp (PolyGr LP) (polyGen_mem (mP r₁) (mP_mem r₁))
      (polyGen_mem (mP r₂) (mP_mem r₂)) rfl (uxRingEquiv r₁)
  have hcomp₂ : Spec.map (CommRingCat.ofHom φ₂) ≫ chartOpenEmb r₂ = ι12 :=
    proj_pair_chart_comp (PolyGr LP) (polyGen_mem (mP r₂) (mP_mem r₂))
      (polyGen_mem (mP r₁) (mP_mem r₁)) (mul_comm _ _) (uxRingEquiv r₂)
  -- Find a nonzero `d₀ : A12` with `basicOpen d₀ ≤ ι12 ⁻¹ᵁ W₀`:
  have hpre_ne : ((ι12 ⁻¹ᵁ W₀ : (Spec (.of A12)).Opens) : Set (Spec (.of A12))).Nonempty := by
    have : Nonempty (Spec (.of A12)) := inferInstance
    let U12 := Proj.basicOpen (PolyGr LP) (g₁ * g₂)
    have hU12_ne : (U12 : Set XPScheme).Nonempty := ⟨ι12 (Classical.arbitrary _), Subtype.prop _⟩
    have : IrreducibleSpace XPScheme := inferInstance
    obtain ⟨z, _, hzW, hzU⟩ :=
      PreirreducibleSpace.isPreirreducible_univ (W₀ : Set XPScheme) (U12 : Set XPScheme) W₀.2 U12.2
        (by rcases hW₀ with ⟨y, hy⟩; exact ⟨y, trivial, hy⟩)
        (by rcases hU12_ne with ⟨y, hy⟩; exact ⟨y, trivial, hy⟩)
    let eU := Proj.basicOpenIsoSpec (PolyGr LP) (g₁ * g₂) (polyGen_mul_mem _ _ _ _) (by norm_num)
    refine ⟨eU.hom ⟨z, hzU⟩, ?_⟩
    have : ι12 (eU.hom ⟨z, hzU⟩) = z :=
      congrArg Subtype.val (scheme_iso_inv_hom_apply eU.symm ⟨z, hzU⟩)
    change ι12 (eU.hom ⟨z, hzU⟩) ∈ W₀; rwa [this]
  obtain ⟨q0, hq0⟩ := hpre_ne
  obtain ⟨_, ⟨d₀, rfl⟩, hqd₀, hd₀W⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hq0 (ι12 ⁻¹ᵁ W₀).2
  have hd₀_ne : d₀ ≠ 0 := fun h0 => hqd₀ (h0 ▸ Ideal.zero_mem _)
  let d : A12 := d₀ * φ₁ b₁ * φ₂ b₂
  have hφb₁ : φ₁ b₁ ≠ 0 := fun h0 => hb₁ (Subtype.ext (by rw [← hψφ₁, h0, map_zero]; rfl))
  have hφb₂ : φ₂ b₂ ≠ 0 := fun h0 => hb₂ (Subtype.ext (by rw [← hψφ₂, h0, map_zero]; rfl))
  have hd_ne : d ≠ 0 := fun h0 =>
    mul_ne_zero (mul_ne_zero (show ψ d₀ ≠ 0 from fun h => hd₀_ne (hψ_inj (h.trans (map_zero ψ).symm)))
      (show ψ (φ₁ b₁) ≠ 0 from fun h => hφb₁ (hψ_inj (h.trans (map_zero ψ).symm))))
      (show ψ (φ₂ b₂) ≠ 0 from fun h => hφb₂ (hψ_inj (h.trans (map_zero ψ).symm)))
      (by have hp0 := congrArg ψ h0; simp only [d, map_zero, map_mul] at hp0; exact hp0)
  have hd_le₀ : PrimeSpectrum.basicOpen d ≤ ι12 ⁻¹ᵁ W₀ := fun q hq =>
    hd₀W fun hm => hq (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ hm))
  have hd_le₁ : PrimeSpectrum.basicOpen d ≤ PrimeSpectrum.basicOpen (φ₁ b₁) := fun q hq hm =>
    hq (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hm))
  have hd_le₂ : PrimeSpectrum.basicOpen d ≤ PrimeSpectrum.basicOpen (φ₂ b₂) := fun q hq hm =>
    hq (Ideal.mul_mem_left _ _ hm)
  rcases hr₁ with ⟨hle₁, hc₁⟩; rcases hr₂ with ⟨hle₂, hc₂⟩
  have hpull₁ : StructureSheaf.const (φ₁ h₁) (φ₁ b₁) (PrimeSpectrum.basicOpen d) hd_le₁ =
      (ι12.appLE W₀ (PrimeSpectrum.basicOpen d) hd_le₀).hom
        (XPScheme.presheaf.map (homOfLE h01).op s₁) := by
    have hmap : ((Spec.map (CommRingCat.ofHom φ₁)).appLE (PrimeSpectrum.basicOpen b₁)
        (PrimeSpectrum.basicOpen d) hd_le₁).hom
        (StructureSheaf.const h₁ b₁ _ le_rfl) =
        StructureSheaf.const (φ₁ h₁) (φ₁ b₁) (PrimeSpectrum.basicOpen d) hd_le₁ :=
      StructureSheaf.comap_const φ₁ (PrimeSpectrum.basicOpen b₁) (PrimeSpectrum.basicOpen d)
        hd_le₁ h₁ b₁ (fun _ hx => hx)
    rw [← hmap, hc₁]
    exact ConcreteCategory.congr_hom
      (hom_appLE_comp_eq hcomp₁ h01 hle₁ hd_le₁ hd_le₀) s₁
  have hpull₂ : StructureSheaf.const (φ₂ h₂) (φ₂ b₂) (PrimeSpectrum.basicOpen d) hd_le₂ =
      (ι12.appLE W₀ (PrimeSpectrum.basicOpen d) hd_le₀).hom
        (XPScheme.presheaf.map (homOfLE h02).op s₂) := by
    have hmap : ((Spec.map (CommRingCat.ofHom φ₂)).appLE (PrimeSpectrum.basicOpen b₂)
        (PrimeSpectrum.basicOpen d) hd_le₂).hom
        (StructureSheaf.const h₂ b₂ _ le_rfl) =
        StructureSheaf.const (φ₂ h₂) (φ₂ b₂) (PrimeSpectrum.basicOpen d) hd_le₂ :=
      StructureSheaf.comap_const φ₂ (PrimeSpectrum.basicOpen b₂) (PrimeSpectrum.basicOpen d)
        hd_le₂ h₂ b₂ (fun _ hx => hx)
    rw [← hmap, hc₂]
    exact ConcreteCategory.congr_hom
      (hom_appLE_comp_eq hcomp₂ h02 hle₂ hd_le₂ hd_le₀) s₂
  have heqA := const_eq_imp_mul_eq hd_ne hd_le₁ hd_le₂ (hpull₁.trans (hs ▸ hpull₂.symm))
  have hψeq := congrArg ψ heqA
  rwa [map_mul, map_mul, hψφ₁, hψφ₂, hψφ₂, hψφ₁] at hψeq

lemma divisor_localRep_ne_zero (D : EffectiveCartierDivisor XPScheme) (i : D.ι)
    (r : Fin 10) {h b : ConeAlg (tauSet r)} (hrep : IsLocalRep (D.U i) (D.f i) r h b)
    (hb : b ≠ 0) : h ≠ 0 := by
  intro hh0; subst hh0
  rcases hrep with ⟨hle, hconst⟩
  have hzero : ((chartOpenEmb r).appLE (D.U i) (PrimeSpectrum.basicOpen b) hle).hom (D.f i) = 0 := by
    rw [← hconst]; exact Subtype.ext (funext fun x => Localization.mk_zero _)
  let V : XPScheme.Opens := (chartOpenEmb r).opensFunctor.obj (PrimeSpectrum.basicOpen b)
  have hV : V ≤ D.U i := by rintro _ ⟨q, hqb, rfl⟩; exact hle hqb
  have hres0 : XPScheme.presheaf.map (homOfLE hV).op (D.f i) = 0 := by
    have hVb : PrimeSpectrum.basicOpen b ≤ chartOpenEmb r ⁻¹ᵁ V := fun q hq => ⟨q, hq, rfl⟩
    let appV := (chartOpenEmb r).appLE V (PrimeSpectrum.basicOpen b) hVb
    have happ0 : appV.hom (XPScheme.presheaf.map (homOfLE hV).op (D.f i)) = 0 :=
      (ConcreteCategory.congr_hom
        (Scheme.Hom.map_appLE (chartOpenEmb r) (e := hVb) (homOfLE hV).op)
        (D.f i)).trans hzero
    refine (show Function.Injective appV.hom from fun s₁ s₂ hs => ?_) (happ0.trans (map_zero _).symm)
    refine TopCat.Presheaf.IsSheaf.section_ext XPScheme.sheaf.2 fun y hy => ?_
    rcases hy with ⟨q, hqb, rfl⟩
    have : IsIso ((chartOpenEmb r).stalkMap q) := inferInstance
    have hgerm : XPScheme.presheaf.germ V (chartOpenEmb r q) ⟨q, hqb, rfl⟩ s₁ =
        XPScheme.presheaf.germ V (chartOpenEmb r q) ⟨q, hqb, rfl⟩ s₂ := by
      apply (ConcreteCategory.bijective_of_isIso ((chartOpenEmb r).stalkMap q)).1
      have hqV' : q ∈ chartOpenEmb r ⁻¹ᵁ V := ⟨q, hqb, rfl⟩
      have h1 := ConcreteCategory.congr_hom
        (Scheme.Hom.germ_stalkMap (chartOpenEmb r) V q hqV') s₁
      have h2 := ConcreteCategory.congr_hom
        (Scheme.Hom.germ_stalkMap (chartOpenEmb r) V q hqV') s₂
      have hsubV : PrimeSpectrum.basicOpen b ≤ chartOpenEmb r ⁻¹ᵁ V := fun q' hq' => ⟨q', hq', rfl⟩
      have r1 : (Spec (.of (ConeAlg (tauSet r)))).presheaf.germ (chartOpenEmb r ⁻¹ᵁ V) q hqV'
          (((chartOpenEmb r).app V).hom s₁) =
          (Spec (.of (ConeAlg (tauSet r)))).presheaf.germ (PrimeSpectrum.basicOpen b) q hqb
            (appV.hom s₁) :=
        ((Spec (.of (ConeAlg (tauSet r)))).presheaf.germ_res_apply
          (homOfLE hsubV) q hqb _).symm
      have r2 : (Spec (.of (ConeAlg (tauSet r)))).presheaf.germ (chartOpenEmb r ⁻¹ᵁ V) q hqV'
          (((chartOpenEmb r).app V).hom s₂) =
          (Spec (.of (ConeAlg (tauSet r)))).presheaf.germ (PrimeSpectrum.basicOpen b) q hqb
            (appV.hom s₂) :=
        ((Spec (.of (ConeAlg (tauSet r)))).presheaf.germ_res_apply
          (homOfLE hsubV) q hqb _).symm
      exact h1.trans (r1.trans ((congrArg
        (((Spec (.of (ConeAlg (tauSet r)))).presheaf.germ (PrimeSpectrum.basicOpen b) q hqb).hom)
        hs).trans (r2.symm.trans h2.symm)))
    have hqV : chartOpenEmb r q ∈ V := ⟨q, hqb, rfl⟩
    obtain ⟨W', hqW', i₁, _, hWeq⟩ :=
      XPScheme.presheaf.germ_eq (chartOpenEmb r q) hqV hqV s₁ s₂ hgerm
    exact ⟨W', leOfHom i₁, hqW', hWeq⟩
  have h10 : (1 : Γ(XPScheme, V)) = 0 :=
    D.reg i V hV (by simp [hres0])
  have : IsDomain (ConeAlg (tauSet r)) := inferInstance
  let η : Spec (.of (ConeAlg (tauSet r))) := ⟨⊥, Ideal.isPrime_bot⟩
  have hηV : chartOpenEmb r η ∈ V := ⟨η, hb, rfl⟩
  have : Nontrivial (XPScheme.presheaf.stalk (chartOpenEmb r η)) := inferInstance
  have hst0 : (1 : XPScheme.presheaf.stalk (chartOpenEmb r η)) = 0 := by
    simpa only [map_one, map_zero] using
      congrArg ((XPScheme.presheaf.germ V (chartOpenEmb r η) hηV).hom) h10
  exact one_ne_zero hst0

/-! #### 5.2 Toric ray valuation `laurOrd` and global divisor orders `a₁, a₂` -/

lemma laur_supp_nonempty {f : Laur} (hf : f ≠ 0) : f.coeff.support.Nonempty :=
  Finsupp.support_nonempty_iff.mpr fun h0 => hf (AddMonoidAlgebra.ext (by rw [h0]; rfl))

noncomputable def laurOrd (v : Vec) (f : Laur) (hf : f ≠ 0) : ℤ :=
  (f.coeff.support.image (fun u => dot u v)).min' ((laur_supp_nonempty hf).image _)

lemma laurOrd_le (v : Vec) {f : Laur} (hf : f ≠ 0) {u : Vec} (hu : u ∈ f.coeff.support) :
    laurOrd v f hf ≤ dot u v :=
  Finset.min'_le _ (dot u v) (Finset.mem_image_of_mem (fun w => dot w v) hu)

lemma le_laurOrd_iff (v : Vec) {f : Laur} (hf : f ≠ 0) (k : ℤ) :
    k ≤ laurOrd v f hf ↔ ∀ u ∈ f.coeff.support, k ≤ dot u v := by
  simp only [laurOrd, Finset.le_min'_iff, Finset.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]

def vecLexLt (a b : Vec) : Prop :=
  a 0 < b 0 ∨ (a 0 = b 0 ∧ (a 1 < b 1 ∨ (a 1 = b 1 ∧ a 2 < b 2)))

lemma exists_vecLex_min (S : Finset Vec) (hS : S.Nonempty) :
    ∃ u ∈ S, ∀ w ∈ S, w ≠ u → vecLexLt u w := by
  let m0 := (S.image (fun u => u 0)).min' (hS.image _)
  let S0 := S.filter (fun u => u 0 = m0)
  have hS0 : S0.Nonempty := by
    obtain ⟨u, hu, hu0⟩ := Finset.mem_image.mp (Finset.min'_mem (S.image (fun u => u 0)) (hS.image _))
    exact ⟨u, Finset.mem_filter.mpr ⟨hu, hu0⟩⟩
  let m1 := (S0.image (fun u => u 1)).min' (hS0.image _)
  let S1 := S0.filter (fun u => u 1 = m1)
  have hS1 : S1.Nonempty := by
    obtain ⟨u, hu, hu1⟩ := Finset.mem_image.mp (Finset.min'_mem (S0.image (fun u => u 1)) (hS0.image _))
    exact ⟨u, Finset.mem_filter.mpr ⟨hu, hu1⟩⟩
  let m2 := (S1.image (fun u => u 2)).min' (hS1.image _)
  obtain ⟨u, hu1, hu2⟩ := Finset.mem_image.mp (Finset.min'_mem (S1.image (fun u => u 2)) (hS1.image _))
  obtain ⟨hu0, hu_m1⟩ := Finset.mem_filter.mp hu1
  obtain ⟨huS, hu_m0⟩ := Finset.mem_filter.mp hu0
  refine ⟨u, huS, fun w hw hne => ?_⟩
  have hw0 : u 0 ≤ w 0 := hu_m0 ▸ Finset.min'_le _ _ (Finset.mem_image_of_mem _ hw)
  by_cases h0 : u 0 = w 0
  · right; refine ⟨h0, ?_⟩
    have hwS0 : w ∈ S0 := Finset.mem_filter.mpr ⟨hw, h0.symm.trans hu_m0⟩
    have hw1 : u 1 ≤ w 1 := hu_m1 ▸ Finset.min'_le _ _ (Finset.mem_image_of_mem _ hwS0)
    by_cases h1 : u 1 = w 1
    · right; refine ⟨h1, ?_⟩
      have hwS1 : w ∈ S1 := Finset.mem_filter.mpr ⟨hwS0, h1.symm.trans hu_m1⟩
      have hw2 : u 2 ≤ w 2 := hu2 ▸ Finset.min'_le _ _ (Finset.mem_image_of_mem _ hwS1)
      have h2 : u 2 ≠ w 2 := fun h2 => hne (by ext i; fin_cases i <;> [exact h0.symm; exact h1.symm; exact h2.symm])
      omega
    · left; omega
  · left; omega

lemma laurOrd_mul (v : Vec) {f g : Laur} (hf : f ≠ 0) (hg : g ≠ 0) :
    laurOrd v (f * g) (mul_ne_zero hf hg) = laurOrd v f hf + laurOrd v g hg := by
  apply le_antisymm
  · let Sf := f.coeff.support.filter (fun u => dot u v = laurOrd v f hf)
    let Sg := g.coeff.support.filter (fun u => dot u v = laurOrd v g hg)
    have hSf : Sf.Nonempty := by
      obtain ⟨u, hu, huv⟩ := Finset.mem_image.mp
        (Finset.min'_mem (f.coeff.support.image (fun u => dot u v))
          ((laur_supp_nonempty hf).image _))
      exact ⟨u, Finset.mem_filter.mpr ⟨hu, huv⟩⟩
    have hSg : Sg.Nonempty := by
      obtain ⟨u, hu, huv⟩ := Finset.mem_image.mp
        (Finset.min'_mem (g.coeff.support.image (fun u => dot u v))
          ((laur_supp_nonempty hg).image _))
      exact ⟨u, Finset.mem_filter.mpr ⟨hu, huv⟩⟩
    obtain ⟨uf, huf, huf_min⟩ := exists_vecLex_min Sf hSf
    obtain ⟨ug, hug, hug_min⟩ := exists_vecLex_min Sg hSg
    obtain ⟨huf_s, huf_d⟩ := Finset.mem_filter.mp huf
    obtain ⟨hug_s, hug_d⟩ := Finset.mem_filter.mp hug
    suffices hmem : uf + ug ∈ (f * g).coeff.support by
      have := laurOrd_le v (mul_ne_zero hf hg) hmem
      rwa [dot_add_left, huf_d, hug_d] at this
    rw [Finsupp.mem_support_iff]
    have hprod : (f * g).coeff (uf + ug) =
        ∑ a ∈ f.coeff.support, ∑ b ∈ g.coeff.support,
          if a + b = uf + ug then f.coeff a * g.coeff b else 0 := by
      have hfg : f * g = ∑ a ∈ f.coeff.support, ∑ b ∈ g.coeff.support,
          AddMonoidAlgebra.single (a + b) (f.coeff a * g.coeff b) := by
        conv_lhs => rw [laur_as_sum f, laur_as_sum g, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by rw [AddMonoidAlgebra.single_mul_single]
      have hcf : ∀ (T : Finset Vec) (F : Vec → Laur),
          (∑ x ∈ T, F x).coeff (uf + ug) = ∑ x ∈ T, (F x).coeff (uf + ug) := fun T F =>
        Finset.induction_on T rfl fun x s hxs ih => by
          rw [Finset.sum_insert hxs, Finset.sum_insert hxs, ← ih]; rfl
      rw [hfg, hcf]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [hcf]; refine Finset.sum_congr rfl fun b _ => ?_
      change (Finsupp.single (a + b) (f.coeff a * g.coeff b)) (uf + ug) = _
      simp [Finsupp.single_apply, eq_comm]
    have huniq : ∀ a ∈ f.coeff.support, ∀ b ∈ g.coeff.support,
        a + b = uf + ug → a = uf ∧ b = ug := fun a ha b hb hab => by
      have hda := laurOrd_le v hf ha; have hdb := laurOrd_le v hg hb
      have hsum : dot a v + dot b v = laurOrd v f hf + laurOrd v g hg := by
        rw [← dot_add_left, hab, dot_add_left, huf_d, hug_d]
      have haS : a ∈ Sf := Finset.mem_filter.mpr ⟨ha, by omega⟩
      have hbS : b ∈ Sg := Finset.mem_filter.mpr ⟨hb, by omega⟩
      have h0 := congrFun hab 0; have h1 := congrFun hab 1; have h2 := congrFun hab 2
      simp only [Pi.add_apply] at h0 h1 h2
      by_cases hauf : a = uf
      · subst hauf; exact ⟨rfl, by ext i; fin_cases i <;> [exact add_left_cancel h0; exact add_left_cancel h1; exact add_left_cancel h2]⟩
      · have hbug : b ≠ ug := fun h => hauf (by subst h; ext i; fin_cases i <;> [exact add_right_cancel h0; exact add_right_cancel h1; exact add_right_cancel h2])
        have la := huf_min a haS hauf; have lb := hug_min b hbS hbug
        dsimp [vecLexLt] at la lb; omega
    rw [hprod, Finset.sum_eq_single uf
      (fun a ha hne => Finset.sum_eq_zero fun b hb => if_neg fun h => hne (huniq a ha b hb h).1)
      (fun h => absurd huf_s h),
      Finset.sum_eq_single ug
      (fun b hb hne => if_neg fun h => hne (huniq uf huf_s b hb h).2)
      (fun h => absurd hug_s h), if_pos rfl]
    exact mul_ne_zero (Finsupp.mem_support_iff.mp huf_s) (Finsupp.mem_support_iff.mp hug_s)
  · rw [le_laurOrd_iff]; intro w hw
    open scoped Pointwise in
    have hsub := AddMonoidAlgebra.support_coeff_mul_subset f g hw
    rcases Finset.mem_add.mp hsub with ⟨a, ha, b, hb, rfl⟩
    rw [dot_add_left]; linarith [laurOrd_le v hf ha, laurOrd_le v hg hb]

lemma laurOrd_cone_nonneg (r : Fin 10) (t : Fin 3) {a : ConeAlg (tauSet r)} (ha : a ≠ 0) :
    0 ≤ laurOrd (ray (tau r t)) a.1 (fun h => ha (Subtype.ext h)) := by
  rw [le_laurOrd_iff]; intro u hu
  exact a.2 u hu _ (by fin_cases t <;> simp [tauSet])

noncomputable def ηSpec (r : Fin 10) (t₀ t₁ t₂ : Fin 3) :
    Spec (.of (ConeAlg (tauSet r))) :=
  ⟨RingHom.ker (rayFaceHom r t₀ t₁ t₂), RingHom.ker_isPrime _⟩

lemma laurOrd_eq_zero_of_notMem_η (r : Fin 10) (t₀ t₁ t₂ : Fin 3)
    (hperm : ({t₀, t₁, t₂} : Finset (Fin 3)) = Finset.univ)
    {a : ConeAlg (tauSet r)} (hnm : a ∉ (ηSpec r t₀ t₁ t₂).asIdeal) :
    ∃ ha : a.1 ≠ 0, laurOrd (ray (tau r t₀)) a.1 ha = 0 := by
  have ha : a ≠ 0 := fun h0 => hnm (h0 ▸ Ideal.zero_mem _)
  have ha1 : a.1 ≠ 0 := fun h0 => ha (Subtype.ext h0)
  refine ⟨ha1, le_antisymm ?_ (laurOrd_cone_nonneg r t₀ ha)⟩
  have hnot : ¬ ∀ u ∈ a.1.coeff.support, 0 < dot u (ray (tau r t₀)) :=
    mt (rayFaceHom_eq_zero_iff r t₀ t₁ t₂ hperm a).mpr hnm
  push Not at hnot
  rcases hnot with ⟨u, hu, hle⟩
  exact (laurOrd_le _ ha1 hu).trans hle

lemma ηSpec_same_point (r₁ r₂ : Fin 10) (t₀ t₁ t₂ s₀ s₁ s₂ : Fin 3)
    (hp1 : ({t₀, t₁, t₂} : Finset (Fin 3)) = Finset.univ)
    (hp2 : ({s₀, s₁, s₂} : Finset (Fin 3)) = Finset.univ)
    (hray : tau r₁ t₀ = tau r₂ s₀) :
    chartOpenEmb r₁ (ηSpec r₁ t₀ t₁ t₂) = chartOpenEmb r₂ (ηSpec r₂ s₀ s₁ s₂) := by
  -- Both equal the image under `Proj.awayι (g₁ * g₂)` of `{z ∈ Away (g₁ * g₂) | z ≠ 0 → 0 < laurOrd (ray j) (ψ z)}`!
  let g₁ := polyGen (mP r₁) (mP_mem r₁); let g₂ := polyGen (mP r₂) (mP_mem r₂)
  let A12 := Away (PolyGr LP) (g₁ * g₂)
  obtain ⟨ψ, hψ_inj, hψ1, hψ2, hψ_mk⟩ :=
    awayPair_toLaur_injective (mP r₁) (mP r₂) (mP_mem r₁) (mP_mem r₂)
  set j := tau r₁ t₀
  have hnonneg : ∀ z : A12, ∀ hz : ψ z ≠ 0, 0 ≤ laurOrd (ray j) (ψ z) hz := fun z hz => by
    rw [le_laurOrd_iff]; intro w hw
    obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (PolyGr LP) (polyGen_mul_mem _ _ _ _) z
    rw [hψ_mk] at hw
    dsimp [ambShift] at hw
    have hsupp : ∃ p ∈ a.1.coeff.support, p.2 - n • (mP r₁ + mP r₂) = w := by
      by_contra hall; push Not at hall
      have hcf : ∀ T : Finset (ℕ × Vec),
          (∑ p ∈ T, AddMonoidAlgebra.single (p.2 - n • (mP r₁ + mP r₂)) (a.1.coeff p)).coeff w =
            ∑ p ∈ T, (AddMonoidAlgebra.single (p.2 - n • (mP r₁ + mP r₂)) (a.1.coeff p)).coeff w :=
        fun T => Finset.induction_on T rfl fun x s hxs ih => by
          rw [Finset.sum_insert hxs, Finset.sum_insert hxs, ← ih]; rfl
      have h0 : (a.1.coeff.sum fun p c =>
          AddMonoidAlgebra.single (p.2 - n • (mP r₁ + mP r₂)) c).coeff w = 0 := by
        change AddMonoidAlgebra.coeff
          (∑ p ∈ a.1.coeff.support,
            AddMonoidAlgebra.single (p.2 - n • (mP r₁ + mP r₂)) (a.1.coeff p)) w = 0
        rw [hcf]
        exact Finset.sum_eq_zero fun p hp => Finsupp.single_eq_of_ne (Ne.symm (hall p hp))
      exact (Finsupp.mem_support_iff.mp hw) h0
    rcases hsupp with ⟨⟨d, m⟩, hpm, rfl⟩
    have hd : d = 2 * n := by
      have : d = n • 2 := ha (d, m) hpm; simp only [smul_eq_mul] at this; omega
    have hdm : (d : ℤ) * gP j ≤ dot m (ray j) := by
      have hmem : a.1 ∈ Submodule.span ℂ
          {x : Amb | ∃ fn : Fin d → Vec, (∀ i, fn i ∈ LP) ∧
            x = AddMonoidAlgebra.single (d, ∑ i, fn i) 1} := by
        have h1 := polyAlg_mem_homog LP d a (by subst hd; simpa [smul_eq_mul, mul_comm] using ha)
        refine Submodule.span_induction (fun y ⟨fn, hfn, hy⟩ => Submodule.subset_span ⟨fn, hfn, hy⟩)
          (Submodule.zero_mem _) (fun _ _ _ _ => Submodule.add_mem _)
          (fun c y _ hy => Submodule.smul_mem _ c hy) h1
      have hall_supp : ∀ x : Amb, x ∈ Submodule.span ℂ
          {x : Amb | ∃ fn : Fin d → Vec, (∀ i, fn i ∈ LP) ∧
            x = AddMonoidAlgebra.single (d, ∑ i, fn i) 1} →
          ∀ q ∈ x.coeff.support, (d : ℤ) * gP j ≤ dot q.2 (ray j) := fun x hx =>
        Submodule.span_induction
          (fun _ ⟨fn, hfn, hy⟩ q hq => by
            subst hy
            have hqe : q = (d, ∑ i, fn i) :=
              Finset.mem_singleton.mp (single_support_subset hq)
            rw [hqe]; dsimp
            have hsd : ∀ T : Finset (Fin d),
                (T.card : ℤ) * gP j ≤ dot (∑ i ∈ T, fn i) (ray j) := fun T =>
              Finset.induction_on T (by simp [dot]) fun i s his ih => by
                rw [Finset.sum_insert his, dot_add_left, Finset.card_insert_of_notMem his]
                push_cast; linarith [(mem_LP_iff (fn i)).mp (hfn i) j, ih]
            simpa using hsd Finset.univ)
          (fun q hq => by simp at hq)
          (fun x y _ _ ihx ihy q hq =>
            (Finset.mem_union.mp (Finsupp.support_add hq)).elim (ihx q) (ihy q))
          (fun c x _ ihx q hq => ihx q (Finsupp.support_smul hq)) hx
      exact hall_supp a.1 hmem (d, m) hpm
    have hd1 : dot (mP r₁) (ray j) = gP j := mP_dot_tau r₁ t₀
    have hd2 : dot (mP r₂) (ray j) = gP j := hray ▸ mP_dot_tau r₂ s₀
    have hns : dot (n • (mP r₁ + mP r₂)) (ray j) = (2 * (n : ℤ)) * gP j := by
      have : ∀ k : ℕ, dot (k • (mP r₁ + mP r₂)) (ray j) = (k : ℤ) * (2 * gP j) := fun k => by
        induction k with
        | zero => simp [dot]
        | succ k ih => rw [succ_nsmul, dot_add_left, dot_add_left, ih, hd1, hd2]; push_cast; ring
      rw [this]; ring
    rw [dot_sub_left, hns]; subst hd; push_cast at hdm; linarith
  let I12 : Ideal A12 :=
    { carrier := {z | ∀ u ∈ (ψ z).coeff.support, 0 < dot u (ray j)}
      add_mem' := fun {x y} hx hy u hu =>
        (Finset.mem_union.mp (by rw [map_add] at hu; exact Finsupp.support_add hu)).elim
          (hx u) (hy u)
      zero_mem' := fun u hu => by rw [map_zero] at hu; exact absurd hu (Finset.notMem_empty u)
      smul_mem' := fun c x hx u hu => by
        rw [smul_eq_mul, map_mul] at hu
        by_cases hc0 : ψ c = 0
        · rw [hc0, zero_mul] at hu; exact absurd hu (Finset.notMem_empty u)
        · open scoped Pointwise in
          rcases Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset _ _ hu) with
            ⟨a, ha, b, hb, rfl⟩
          rw [dot_add_left]
          linarith [laurOrd_le (ray j) hc0 ha, hnonneg c hc0, hx b hb] }
  have hI12_prime : I12.IsPrime := ⟨fun htop => by
      have h1 : (1 : A12) ∈ I12 := htop ▸ Submodule.mem_top
      have h0 : (0 : Vec) ∈ (ψ 1).coeff.support := by
        rw [map_one]; change (0 : Vec) ∈ (AddMonoidAlgebra.single 0 (1 : ℂ) : Laur).coeff.support
        rw [laur_support_single_ne_zero 0 one_ne_zero]; simp
      have := h1 0 h0; simp [dot] at this,
    fun {x y} hxy => by
      by_contra hnot; push Not at hnot
      rcases hnot with ⟨hx, hy⟩
      have hx0 : ψ x ≠ 0 := fun h0 => hx fun u hu => by rw [h0] at hu; simp at hu
      have hy0 : ψ y ≠ 0 := fun h0 => hy fun u hu => by rw [h0] at hu; simp at hu
      have hox : laurOrd (ray j) (ψ x) hx0 = 0 := by
        have hge := hnonneg x hx0
        have hle : ¬ 1 ≤ laurOrd (ray j) (ψ x) hx0 := fun h1 =>
          hx fun u hu => by linarith [(le_laurOrd_iff (ray j) hx0 1).mp h1 u hu]
        omega
      have hoy : laurOrd (ray j) (ψ y) hy0 = 0 := by
        have hge := hnonneg y hy0
        have hle : ¬ 1 ≤ laurOrd (ray j) (ψ y) hy0 := fun h1 =>
          hy fun u hu => by linarith [(le_laurOrd_iff (ray j) hy0 1).mp h1 u hu]
        omega
      have hxy0 : ψ (x * y) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hx0 hy0
      have hoxy : laurOrd (ray j) (ψ (x * y)) hxy0 = 0 := by
        have hmul : ∀ (z : Laur) (hz : z ≠ 0), z = ψ x * ψ y → laurOrd (ray j) z hz = 0 := by
          intro z hz he; subst he; rw [laurOrd_mul (ray j) hx0 hy0, hox, hoy, add_zero]
        exact hmul (ψ (x * y)) hxy0 (map_mul ψ x y)
      have hge1 : 1 ≤ laurOrd (ray j) (ψ (x * y)) hxy0 :=
        (le_laurOrd_iff (ray j) hxy0 1).mpr fun u hu => hxy u hu
      omega⟩
  let q12 : Spec (.of A12) := ⟨I12, hI12_prime⟩
  let φ₁ : ConeAlg (tauSet r₁) →+* A12 :=
    (HomogeneousLocalization.awayMap (PolyGr LP) (polyGen_mem (mP r₂) (mP_mem r₂)) rfl).comp
      (uxRingEquiv r₁).symm.toRingHom
  let φ₂ : ConeAlg (tauSet r₂) →+* A12 :=
    (HomogeneousLocalization.awayMap (PolyGr LP) (polyGen_mem (mP r₁) (mP_mem r₁))
      (mul_comm _ _)).comp (uxRingEquiv r₂).symm.toRingHom
  have hq1 : Spec.map (CommRingCat.ofHom φ₁) q12 = ηSpec r₁ t₀ t₁ t₂ := PrimeSpectrum.ext (by
    ext a
    have hψa : ψ (φ₁ a) = a.1 := by
      dsimp [φ₁]; rw [hψ1]; exact uxRingEquiv_symm_laur r₁ a
    change (∀ u ∈ (ψ (φ₁ a)).coeff.support, 0 < dot u (ray j)) ↔
      rayFaceHom r₁ t₀ t₁ t₂ a = 0
    rw [hψa, rayFaceHom_eq_zero_iff r₁ t₀ t₁ t₂ hp1])
  have hq2 : Spec.map (CommRingCat.ofHom φ₂) q12 = ηSpec r₂ s₀ s₁ s₂ := PrimeSpectrum.ext (by
    ext a
    have hψa : ψ (φ₂ a) = a.1 := by
      dsimp [φ₂]; rw [hψ2]; exact uxRingEquiv_symm_laur r₂ a
    change (∀ u ∈ (ψ (φ₂ a)).coeff.support, 0 < dot u (ray j)) ↔
      rayFaceHom r₂ s₀ s₁ s₂ a = 0
    rw [hψa, rayFaceHom_eq_zero_iff r₂ s₀ s₁ s₂ hp2, hray])
  have hc1 : (Spec.map (CommRingCat.ofHom φ₁) ≫ chartOpenEmb r₁) q12 =
      Proj.awayι (PolyGr LP) (g₁ * g₂) (polyGen_mul_mem _ _ _ _) (by norm_num) q12 := by
    have he := proj_pair_chart_comp (PolyGr LP) (polyGen_mem (mP r₁) (mP_mem r₁))
      (polyGen_mem (mP r₂) (mP_mem r₂)) rfl (uxRingEquiv r₁)
    exact congrArg (fun f : Spec (.of A12) ⟶ XPScheme => f q12) he
  have hc2 : (Spec.map (CommRingCat.ofHom φ₂) ≫ chartOpenEmb r₂) q12 =
      Proj.awayι (PolyGr LP) (g₁ * g₂) (polyGen_mul_mem _ _ _ _) (by norm_num) q12 := by
    have he := proj_pair_chart_comp (PolyGr LP) (polyGen_mem (mP r₂) (mP_mem r₂))
      (polyGen_mem (mP r₁) (mP_mem r₁)) (mul_comm _ _) (uxRingEquiv r₂)
    exact congrArg (fun f : Spec (.of A12) ⟶ XPScheme => f q12) he
  calc chartOpenEmb r₁ (ηSpec r₁ t₀ t₁ t₂)
      = (Spec.map (CommRingCat.ofHom φ₁) ≫ chartOpenEmb r₁) q12 := by rw [← hq1]; rfl
    _ = (Spec.map (CommRingCat.ofHom φ₂) ≫ chartOpenEmb r₂) q12 := hc1.trans hc2.symm
    _ = chartOpenEmb r₂ (ηSpec r₂ s₀ s₁ s₂) := by rw [← hq2]; rfl

lemma unit_localRep_laurOrd_zero {W : XPScheme.Opens} (u : Γ(XPScheme, W)ˣ)
    (r : Fin 10) (t₀ t₁ t₂ : Fin 3) (hp : ({t₀, t₁, t₂} : Finset (Fin 3)) = Finset.univ)
    (hw : chartOpenEmb r (ηSpec r t₀ t₁ t₂) ∈ W) :
    ∃ (hu bu : ConeAlg (tauSet r)) (hhu0 : hu.1 ≠ 0),
      bu ∉ (ηSpec r t₀ t₁ t₂).asIdeal ∧
      IsLocalRep W (u : Γ(XPScheme, W)) r hu bu ∧
      laurOrd (ray (tau r t₀)) hu.1 hhu0 = 0 := by
  obtain ⟨hu, bu, hbu, hru⟩ := exists_localRep W (u : Γ(XPScheme, W)) r _ hw
  obtain ⟨hv, bv, hbv, hrv⟩ := exists_localRep W (↑(u⁻¹) : Γ(XPScheme, W)) r _ hw
  obtain ⟨hbu0, hobu⟩ := laurOrd_eq_zero_of_notMem_η r t₀ t₁ t₂ hp hbu
  obtain ⟨hbv0, hobv⟩ := laurOrd_eq_zero_of_notMem_η r t₀ t₁ t₂ hp hbv
  have hmul_uv := localRep_mul W (u : Γ(XPScheme, W)) (↑(u⁻¹) : Γ(XPScheme, W)) r hru hrv
  have h1s : (u : Γ(XPScheme, W)) * (↑(u⁻¹) : Γ(XPScheme, W)) = 1 := Units.mul_inv u
  rw [h1s] at hmul_uv
  have hone := localRep_one W r bu hru.1
  have huv_eq := localRep_cross_eq (le_refl W) (le_refl W) ⟨_, hw⟩ rfl hmul_uv hone
    (mul_ne_zero (fun h => hbu0 (by rw [h]; rfl)) (fun h => hbv0 (by rw [h]; rfl)))
    (fun h => hbu0 (by rw [h]; rfl))
  have hrm : bu.1 * (bu.1 * bv.1) ≠ 0 := mul_ne_zero hbu0 (mul_ne_zero hbu0 hbv0)
  have he : hu.1 * hv.1 * bu.1 = bu.1 * (bu.1 * bv.1) := by simpa using huv_eq
  have hhu0 : hu.1 ≠ 0 := fun h0 => hrm (by rw [← he, h0, zero_mul, zero_mul])
  have hhv0 : hv.1 ≠ 0 := fun h0 => hrm (by rw [← he, h0, mul_zero, zero_mul])
  refine ⟨hu, bu, hhu0, hbu, hru, ?_⟩
  have h1 : laurOrd (ray (tau r t₀)) (hu.1 * hv.1 * bu.1)
      (mul_ne_zero (mul_ne_zero hhu0 hhv0) hbu0) =
      laurOrd (ray (tau r t₀)) (bu.1 * (bu.1 * bv.1)) hrm := by simp_rw [he]
  rw [laurOrd_mul _ (mul_ne_zero hhu0 hhv0) hbu0, laurOrd_mul _ hhu0 hhv0,
    laurOrd_mul _ hbu0 (mul_ne_zero hbu0 hbv0), laurOrd_mul _ hbu0 hbv0, hobu, hobv] at h1
  have hge1 := laurOrd_cone_nonneg r t₀ (show hu ≠ 0 from fun h => hhu0 (by rw [h]; rfl))
  have hge2 := laurOrd_cone_nonneg r t₀ (show hv ≠ 0 from fun h => hhv0 (by rw [h]; rfl))
  omega

lemma divisor_ray_ord_unique (D : EffectiveCartierDivisor XPScheme)
    (r₁ r₂ : Fin 10) (t₀ t₁ t₂ s₀ s₁ s₂ : Fin 3)
    (hp1 : ({t₀, t₁, t₂} : Finset (Fin 3)) = Finset.univ)
    (hp2 : ({s₀, s₁, s₂} : Finset (Fin 3)) = Finset.univ)
    (hray : tau r₁ t₀ = tau r₂ s₀)
    (i₁ i₂ : D.ι) {h₁ b₁ : ConeAlg (tauSet r₁)} {h₂ b₂ : ConeAlg (tauSet r₂)}
    (hr₁ : IsLocalRep (D.U i₁) (D.f i₁) r₁ h₁ b₁)
    (hr₂ : IsLocalRep (D.U i₂) (D.f i₂) r₂ h₂ b₂)
    (hb₁ : b₁ ∉ (ηSpec r₁ t₀ t₁ t₂).asIdeal)
    (hb₂ : b₂ ∉ (ηSpec r₂ s₀ s₁ s₂).asIdeal) :
    ∃ (hh₁ : h₁.1 ≠ 0) (hh₂ : h₂.1 ≠ 0),
      laurOrd (ray (tau r₁ t₀)) h₁.1 hh₁ = laurOrd (ray (tau r₂ s₀)) h₂.1 hh₂ := by
  obtain ⟨hb₁0, hob₁⟩ := laurOrd_eq_zero_of_notMem_η r₁ t₀ t₁ t₂ hp1 hb₁
  obtain ⟨hb₂0, hob₂⟩ := laurOrd_eq_zero_of_notMem_η r₂ s₀ s₁ s₂ hp2 hb₂
  have hh₁c := divisor_localRep_ne_zero D i₁ r₁ hr₁ (fun h => hb₁0 (by rw [h]; rfl))
  have hh₂c := divisor_localRep_ne_zero D i₂ r₂ hr₂ (fun h => hb₂0 (by rw [h]; rfl))
  have hh₁ : h₁.1 ≠ 0 := fun h => hh₁c (Subtype.ext h)
  have hh₂ : h₂.1 ≠ 0 := fun h => hh₂c (Subtype.ext h)
  refine ⟨hh₁, hh₂, ?_⟩
  let xη := chartOpenEmb r₁ (ηSpec r₁ t₀ t₁ t₂)
  have hxη1 : xη ∈ D.U i₁ := localRep_mem _ _ r₁ hr₁ hb₁
  have hxη2 : xη ∈ D.U i₂ := by
    dsimp only [xη]
    rw [ηSpec_same_point r₁ r₂ t₀ t₁ t₂ s₀ s₁ s₂ hp1 hp2 hray]
    exact localRep_mem _ _ r₂ hr₂ hb₂
  have hxη12 : xη ∈ D.U i₁ ⊓ D.U i₂ := ⟨hxη1, hxη2⟩
  obtain ⟨u, hu_eq⟩ := D.compat i₁ i₂
  obtain ⟨hu, bu, hhu0, hbu, hru, hou⟩ :=
    unit_localRep_laurOrd_zero u r₁ t₀ t₁ t₂ hp1 hxη12
  obtain ⟨hbu0, hobu⟩ := laurOrd_eq_zero_of_notMem_η r₁ t₀ t₁ t₂ hp1 hbu
  have hr₁_res := localRep_res (inf_le_left : D.U i₁ ⊓ D.U i₂ ≤ D.U i₁) (D.f i₁) r₁ hr₁ bu hru.1
  have hr_rhs := localRep_mul (D.U i₁ ⊓ D.U i₂) (u : _) _ r₁ hru hr₁_res
  have hrel := localRep_cross_eq (inf_le_right : D.U i₁ ⊓ D.U i₂ ≤ D.U i₂) (le_refl _)
    ⟨xη, hxη12⟩ hu_eq hr₂ hr_rhs
    (fun h => hb₂0 (by rw [h]; rfl))
    (mul_ne_zero (fun h => hbu0 (by rw [h]; rfl))
      (mul_ne_zero (fun h => hb₁0 (by rw [h]; rfl)) (fun h => hbu0 (by rw [h]; rfl))))
  have he : h₂.1 * (bu.1 * (b₁.1 * bu.1)) = hu.1 * (h₁.1 * bu.1) * b₂.1 := by simpa using hrel
  have ho : laurOrd (ray (tau r₁ t₀)) (h₂.1 * (bu.1 * (b₁.1 * bu.1)))
      (mul_ne_zero hh₂ (mul_ne_zero hbu0 (mul_ne_zero hb₁0 hbu0))) =
      laurOrd (ray (tau r₁ t₀)) (hu.1 * (h₁.1 * bu.1) * b₂.1)
        (mul_ne_zero (mul_ne_zero hhu0 (mul_ne_zero hh₁ hbu0)) hb₂0) := by
    simp_rw [he]
  rw [laurOrd_mul _ hh₂ (mul_ne_zero hbu0 (mul_ne_zero hb₁0 hbu0)),
    laurOrd_mul _ hbu0 (mul_ne_zero hb₁0 hbu0), laurOrd_mul _ hb₁0 hbu0,
    laurOrd_mul _ (mul_ne_zero hhu0 (mul_ne_zero hh₁ hbu0)) hb₂0,
    laurOrd_mul _ hhu0 (mul_ne_zero hh₁ hbu0), laurOrd_mul _ hh₁ hbu0,
    hobu, hob₁, hou] at ho
  have hob₂' : laurOrd (ray (tau r₁ t₀)) b₂.1 hb₂0 = 0 := by simp_rw [hray]; exact hob₂
  rw [hob₂'] at ho
  have hgoal : laurOrd (ray (tau r₁ t₀)) h₁.1 hh₁ = laurOrd (ray (tau r₁ t₀)) h₂.1 hh₂ := by omega
  rw [hgoal]; simp_rw [hray]

/-! #### 5.3 Monomial embedding `conePhi` and UFD + Nullstellensatz local factorization -/

noncomputable def coneExp (r : Fin 10) (u : Vec) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 (dot u (ray (tau r 0))).toNat +
    Finsupp.single 1 (dot u (ray (tau r 1))).toNat +
    Finsupp.single 2 (dot u (ray (tau r 2))).toNat

lemma coneExp_apply (r : Fin 10) (u : Vec) (t : Fin 3) :
    coneExp r u t = (dot u (ray (tau r t))).toNat := by
  fin_cases t <;> simp [coneExp]

lemma coneExp_add (r : Fin 10) {u v : Vec}
    (hu : InDualCone (tauSet r) u) (hv : InDualCone (tauSet r) v) :
    coneExp r (u + v) = coneExp r u + coneExp r v := by
  ext t
  have hut : 0 ≤ dot u (ray (tau r t)) := hu _ (by fin_cases t <;> simp [tauSet])
  have hvt : 0 ≤ dot v (ray (tau r t)) := hv _ (by fin_cases t <;> simp [tauSet])
  simp [coneExp_apply, dot_add_left, Int.toNat_add hut hvt]

lemma coneExp_inj (r : Fin 10) {u v : Vec}
    (hu : InDualCone (tauSet r) u) (hv : InDualCone (tauSet r) v)
    (h : coneExp r u = coneExp r v) : u = v :=
  tau_rays_inj r fun t => by
    have ht := congrArg (fun f : Fin 3 →₀ ℕ => f t) h
    simp only [coneExp_apply] at ht
    have hut : 0 ≤ dot u (ray (tau r t)) := hu _ (by fin_cases t <;> simp [tauSet])
    have hvt : 0 ≤ dot v (ray (tau r t)) := hv _ (by fin_cases t <;> simp [tauSet])
    omega

noncomputable def conePhi (r : Fin 10) : ConeAlg (tauSet r) →+* MvPolynomial (Fin 3) ℂ where
  toFun a := ∑ u ∈ a.1.coeff.support, MvPolynomial.monomial (coneExp r u) (a.1.coeff u)
  map_one' := by
    have h1 : (1 : ConeAlg (tauSet r)).1 = AddMonoidAlgebra.single 0 1 := rfl
    simp_rw [h1]
    rw [laur_support_single_ne_zero 0 one_ne_zero, Finset.sum_singleton]
    have h0 : coneExp r 0 = 0 := by ext t; simp [coneExp_apply, dot]
    have hc : (AddMonoidAlgebra.single (0 : Vec) (1 : ℂ) : Laur).coeff 0 = 1 := by
      change (Finsupp.single (0 : Vec) (1 : ℂ)) 0 = 1; simp
    rw [h0, hc]; rfl
  map_zero' := by
    have h0 : (0 : ConeAlg (tauSet r)).1.coeff.support = ∅ := rfl
    rw [h0, Finset.sum_empty]
  map_add' a b := by
    let T := a.1.coeff.support ∪ b.1.coeff.support
    rw [show ∑ u ∈ (a + b).1.coeff.support, MvPolynomial.monomial (coneExp r u) ((a + b).1.coeff u) =
          ∑ u ∈ T, MvPolynomial.monomial (coneExp r u) (a.1.coeff u + b.1.coeff u) from
          Finset.sum_subset Finsupp.support_add fun u _ hu => by
            change MvPolynomial.monomial _ ((a + b).1.coeff u) = 0
            rw [Finsupp.notMem_support_iff.mp hu, map_zero],
        show ∑ u ∈ a.1.coeff.support, MvPolynomial.monomial (coneExp r u) (a.1.coeff u) =
          ∑ u ∈ T, MvPolynomial.monomial (coneExp r u) (a.1.coeff u) from
          Finset.sum_subset Finset.subset_union_left fun u _ hu => by
            rw [Finsupp.notMem_support_iff.mp hu, map_zero],
        show ∑ u ∈ b.1.coeff.support, MvPolynomial.monomial (coneExp r u) (b.1.coeff u) =
          ∑ u ∈ T, MvPolynomial.monomial (coneExp r u) (b.1.coeff u) from
          Finset.sum_subset Finset.subset_union_right fun u _ hu => by
            rw [Finsupp.notMem_support_iff.mp hu, map_zero],
        ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => map_add _ _ _
  map_mul' a b := by
    have hcf : (a * b).1 = ∑ u ∈ a.1.coeff.support, ∑ v ∈ b.1.coeff.support,
        AddMonoidAlgebra.single (u + v) (a.1.coeff u * b.1.coeff v) := by
      change a.1 * b.1 = _
      conv_lhs => rw [laur_as_sum a.1, laur_as_sum b.1, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by rw [AddMonoidAlgebra.single_mul_single]
    rw [Finset.sum_mul]
    conv_rhs => arg 2; ext u; rw [Finset.mul_sum]
    have hlin : ∀ (x : ConeAlg (tauSet r)) (T : Finset Vec)
        (hsub : x.1.coeff.support ⊆ T) (hT : ∀ w ∈ T, InDualCone (tauSet r) w),
        ∑ w ∈ x.1.coeff.support, MvPolynomial.monomial (coneExp r w) (x.1.coeff w) =
          ∑ w ∈ T, MvPolynomial.monomial (coneExp r w) (x.1.coeff w) := fun x T hsub _ =>
      Finset.sum_subset hsub fun w _ hw => by rw [Finsupp.notMem_support_iff.mp hw, map_zero]
    open scoped Pointwise in
    rw [hlin (a * b) (a.1.coeff.support + b.1.coeff.support)
      (AddMonoidAlgebra.support_coeff_mul_subset a.1 b.1)
      (fun w hw => by rcases Finset.mem_add.mp hw with ⟨u, hu, v, hv, rfl⟩
                      exact inDualCone_add (a.2 u hu) (b.2 v hv))]
    ext e
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, MvPolynomial.monomial_mul]
    rw [hcf]
    have hsum_c : ∀ (w : Vec) (T : Finset Vec) (F : Vec → Laur),
        (∑ x ∈ T, F x).coeff w = ∑ x ∈ T, (F x).coeff w := fun w T F =>
      Finset.induction_on T rfl fun x s hxs ih => by
        rw [Finset.sum_insert hxs, Finset.sum_insert hxs, ← ih]; rfl
    by_cases hex : ∃ w ∈ a.1.coeff.support + b.1.coeff.support, coneExp r w = e
    · rcases hex with ⟨w₀, hw₀, rfl⟩
      have hw₀_d : InDualCone (tauSet r) w₀ := by
        open scoped Pointwise in
        rcases Finset.mem_add.mp hw₀ with ⟨u, hu, v, hv, rfl⟩
        exact inDualCone_add (a.2 u hu) (b.2 v hv)
      rw [Finset.sum_eq_single w₀
        (fun w hw hne => if_neg fun he => hne (coneExp_inj r
          (by open scoped Pointwise in
              rcases Finset.mem_add.mp hw with ⟨u, hu, v, hv, rfl⟩
              exact inDualCone_add (a.2 u hu) (b.2 v hv)) hw₀_d he))
        (fun h => absurd hw₀ h), if_pos rfl, hsum_c]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [hsum_c]; refine Finset.sum_congr rfl fun v hv => ?_
      rw [← coneExp_add r (a.2 u hu) (b.2 v hv)]
      change (Finsupp.single (u + v) (a.1.coeff u * b.1.coeff v)) w₀ = _
      by_cases huv : u + v = w₀
      · subst huv; simp
      · have hne : coneExp r (u + v) ≠ coneExp r w₀ := fun h =>
          huv (coneExp_inj r (inDualCone_add (a.2 u hu) (b.2 v hv)) hw₀_d h)
        rw [if_neg hne, Finsupp.single_eq_of_ne (Ne.symm huv)]
    · push Not at hex
      rw [Finset.sum_eq_zero fun w hw => if_neg (hex w hw),
        Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => if_neg ?_]
      rw [← coneExp_add r (a.2 u hu) (b.2 v hv)]
      open scoped Pointwise in
      exact hex (u + v) (Finset.add_mem_add hu hv)

lemma conePhi_coeff (r : Fin 10) (a : ConeAlg (tauSet r)) (u : Vec)
    (hu : InDualCone (tauSet r) u) :
    (conePhi r a).coeff (coneExp r u) = a.1.coeff u := by
  simp only [conePhi, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hm : u ∈ a.1.coeff.support
  · rw [Finset.sum_eq_single u
      (fun v hv hne => if_neg fun he => hne (coneExp_inj r (a.2 v hv) hu he))
      (fun h => absurd hm h), if_pos rfl]
  · rw [Finsupp.notMem_support_iff.mp hm,
      Finset.sum_eq_zero fun v hv => if_neg fun he => hm (coneExp_inj r (a.2 v hv) hu he ▸ hv)]

lemma conePhi_injective (r : Fin 10) : Function.Injective (conePhi r) := by
  rw [injective_iff_map_eq_zero]; intro a ha
  apply Subtype.ext; ext u
  by_cases hm : u ∈ a.1.coeff.support
  · rw [← conePhi_coeff r a u (a.2 u hm), ha]; rfl
  · exact Finsupp.notMem_support_iff.mp hm

lemma conePhi_mon (r : Fin 10) (u : Vec) (hu : InDualCone (tauSet r) u) :
    conePhi r (coneMon u hu) =
      MvPolynomial.X 0 ^ (dot u (ray (tau r 0))).toNat *
        MvPolynomial.X 1 ^ (dot u (ray (tau r 1))).toNat *
        MvPolynomial.X 2 ^ (dot u (ray (tau r 2))).toNat := by
  dsimp [conePhi]
  change ∑ w ∈ (AddMonoidAlgebra.single u (1 : ℂ) : Laur).coeff.support, _ = _
  rw [laur_support_single_ne_zero u one_ne_zero, Finset.sum_singleton]
  have hc : (coneMon u hu).1.coeff u = 1 := single_coeff_same u 1
  rw [hc, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, MvPolynomial.monomial_mul,
    one_mul, one_mul]; rfl

lemma conePhi_range (r : Fin 10) (P : MvPolynomial (Fin 3) ℂ) :
    ((r = 0 ∨ r = 5) → ∃ a : ConeAlg (tauSet r), conePhi r a = P) ∧
    (r = 3 → (∀ e ∈ P.support, e 0 % 2 = e 2 % 2) →
      ∃ a : ConeAlg (tauSet r), conePhi r a = P) ∧
    (r = 2 → (∀ e ∈ P.support, e 0 % 2 = e 1 % 2) →
      ∃ a : ConeAlg (tauSet r), conePhi r a = P) := by
  have hmk : ∀ (invE : (Fin 3 →₀ ℕ) → Vec),
      (∀ e ∈ P.support, InDualCone (tauSet r) (invE e) ∧ coneExp r (invE e) = e) →
      ∃ a : ConeAlg (tauSet r), conePhi r a = P := fun invE hinv => by
    refine ⟨∑ e ∈ P.support.attach,
      algebraMap ℂ (ConeAlg (tauSet r)) (P.coeff e.1) * coneMon (invE e.1) (hinv e.1 e.2).1, ?_⟩
    rw [map_sum]
    conv_rhs => rw [P.as_sum]
    rw [← Finset.sum_attach P.support]
    refine Finset.sum_congr rfl fun ⟨e, he⟩ _ => ?_
    have h1 : conePhi r (algebraMap ℂ (ConeAlg (tauSet r)) (P.coeff e)) =
        MvPolynomial.C (P.coeff e) := by
      by_cases hc : P.coeff e = 0
      · rw [hc, map_zero, map_zero, map_zero]
      · dsimp only [conePhi]
        have hsup : (algebraMap ℂ (ConeAlg (tauSet r)) (P.coeff e)).1.coeff.support = {0} :=
          laur_support_single_ne_zero 0 hc
        have h0 : coneExp r 0 = 0 := by ext t; simp [coneExp_apply, dot]
        have hcf : (algebraMap ℂ (ConeAlg (tauSet r)) (P.coeff e)).1.coeff 0 = P.coeff e :=
          single_coeff_same 0 (P.coeff e)
        change ∑ u ∈ (algebraMap ℂ (ConeAlg (tauSet r)) (P.coeff e)).1.coeff.support,
          MvPolynomial.monomial (coneExp r u)
            ((algebraMap ℂ (ConeAlg (tauSet r)) (P.coeff e)).1.coeff u) = _
        rw [hsup, Finset.sum_singleton, h0, hcf]; rfl
    rw [map_mul, h1, conePhi_mon, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, MvPolynomial.monomial_mul,
      one_mul, one_mul, MvPolynomial.C_mul_monomial, mul_one]
    change MvPolynomial.monomial (coneExp r (invE e)) (P.coeff e) = _
    rw [(hinv e he).2]
  have hd : ∀ (u : Vec) (j : Fin 7),
      dot u (ray j) = u 0 * ray j 0 + u 1 * ray j 1 + u 2 * ray j 2 := fun _ _ => rfl
  have hv2 : ∀ a b c : ℤ, (![a, b, c] : Vec) 2 = c := fun _ _ _ => rfl
  refine ⟨fun hr => ?_, fun hr hpar => ?_, fun hr hpar => ?_⟩
  · rcases hr with rfl | rfl
    · refine hmk (fun e => (e 0 : ℤ) • ![-2, -1, 1] + (e 1 : ℤ) • ![1, 0, 0] +
        (e 2 : ℤ) • ![-1, 1, 0]) fun e _ => ⟨fun v hv => ?_, ?_⟩
      · simp only [tauSet, tau, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> (rw [hd]; simp [ray, hv2]; try omega)
      · ext t; rw [coneExp_apply, hd]; fin_cases t <;> (simp [tau, ray, hv2]; try omega)
    · refine hmk (fun e => (e 0 : ℤ) • ![-3, 0, 1] + (e 1 : ℤ) • ![-1, -1, 1] +
        (e 2 : ℤ) • ![2, 1, -1]) fun e _ => ⟨fun v hv => ?_, ?_⟩
      · simp only [tauSet, tau, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> (rw [hd]; simp [ray, hv2]; try omega)
      · ext t; rw [coneExp_apply, hd]; fin_cases t <;> (simp [tau, ray, hv2]; try omega)
  · subst hr
    refine hmk (fun e => ![((e 0 : ℤ) + 2 * (e 1 : ℤ) - (e 2 : ℤ)) / 2,
      (e 1 : ℤ) - (e 0 : ℤ), ((e 0 : ℤ) - 2 * (e 1 : ℤ) + (e 2 : ℤ)) / 2]) fun e he => ?_
    have hp : (e 0 : ℤ) % 2 = (e 2 : ℤ) % 2 := by exact_mod_cast hpar e he
    refine ⟨fun v hv => ?_, ?_⟩
    · simp only [tauSet, tau, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> (rw [hd]; simp [ray, hv2]; try omega)
    · ext t; rw [coneExp_apply, hd]
      have htoNat : ∀ (z : ℤ) (n : ℕ), z = (n : ℤ) → z.toNat = n := by
        rintro _ n rfl; exact Int.toNat_natCast n
      fin_cases t <;> apply htoNat <;> simp [tau, ray] <;> omega
  · subst hr
    refine hmk (fun e => ![(e 0 : ℤ) + ((e 0 : ℤ) + (e 1 : ℤ)) / 2 - (e 2 : ℤ),
      (e 1 : ℤ) - (e 2 : ℤ), (e 2 : ℤ) - ((e 0 : ℤ) + (e 1 : ℤ)) / 2]) fun e he => ?_
    have hp : (e 0 : ℤ) % 2 = (e 1 : ℤ) % 2 := by exact_mod_cast hpar e he
    refine ⟨fun v hv => ?_, ?_⟩
    · simp only [tauSet, tau, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> (rw [hd]; simp [ray]; try omega)
    · ext t; rw [coneExp_apply, hd]
      have htoNat : ∀ (z : ℤ) (n : ℕ), z = (n : ℤ) → z.toNat = n := by
        rintro _ n rfl; exact Int.toNat_natCast n
      fin_cases t <;> apply htoNat <;> simp [tau, ray] <;> omega

noncomputable def conePt (r : Fin 10) (c : Fin 3 → ℂ) :
    Spec (.of (ConeAlg (tauSet r))) :=
  ⟨RingHom.ker ((MvPolynomial.eval c).comp (conePhi r)), RingHom.ker_isPrime _⟩

lemma conePt_exc_iff (r : Fin 10) (c : Fin 3 → ℂ) :
    (r = 0 → (fMor (chartOpenEmb r (conePt r c)) = p₀ ↔ c 1 = 0)) ∧
    (r = 3 → (fMor (chartOpenEmb r (conePt r c)) = p₀ ↔ c 2 = 0)) ∧
    (r = 5 → (fMor (chartOpenEmb r (conePt r c)) = p₀ ↔ c 1 = 0 ∨ c 2 = 0)) ∧
    (r = 2 → (fMor (chartOpenEmb r (conePt r c)) = p₀ ↔ c 1 = 0 ∨ c 2 = 0)) := by
  have hmE_iff : ∀ hr : r.1 < 6,
      fMor (chartOpenEmb r (conePt r c)) = p₀ ↔
        MvPolynomial.eval c (conePhi r (coneMon (mE r) (mE_dual r))) = 0 := fun hr => by
    let x := chartOpenEmb r (conePt r c)
    have hx : x ∈ UX r := Subtype.prop _
    have hq : (uxIso r).hom ⟨x, hx⟩ = conePt r c := chartOpenEmb_hom_inv r (conePt r c)
    have hsupp := Set.ext_iff.mp (E₀_support.trans exceptionalLocus_eq) x
    refine ⟨fun hfx => ?_, fun hev => hsupp.mp ⟨r, hx, fun hu => ?_⟩⟩
    · have hm := mE_in_exc_ideal r hr x hx hfx; rwa [hq] at hm
    · have hnm := (eSec_germ_isUnit_iff r x hx).mp hu; rw [hq] at hnm; exact hnm hev
  have hd : ∀ (u : Vec) (j : Fin 7),
      dot u (ray j) = u 0 * ray j 0 + u 1 * ray j 1 + u 2 * ray j 2 := fun _ _ => rfl
  refine ⟨fun hr => ?_, fun hr => ?_, fun hr => ?_, fun hr => ?_⟩ <;> subst hr <;>
    rw [hmE_iff (by norm_num), conePhi_mon, hd, hd, hd] <;>
    simp [mE, tau, ray]

lemma mvpoly3_X_dvd_iff (t : Fin 3) (P : MvPolynomial (Fin 3) ℂ) :
    MvPolynomial.X t ∣ P ↔ ∀ e ∈ P.support, 1 ≤ e t := by
  refine ⟨fun ⟨Q, hQ⟩ e he => ?_, fun hall => ?_⟩
  · subst hQ; rw [mul_comm] at he
    conv_lhs at he => rw [Q.as_sum, Finset.sum_mul]
    have hne : (∑ s ∈ Q.support, MvPolynomial.monomial s (Q.coeff s) * MvPolynomial.X t).coeff e ≠ 0 :=
      MvPolynomial.mem_support_iff.mp he
    rw [MvPolynomial.coeff_sum] at hne
    obtain ⟨s, _, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hXm : (MvPolynomial.X t : MvPolynomial (Fin 3) ℂ) =
        MvPolynomial.monomial (Finsupp.single t 1) 1 :=
      (pow_one (MvPolynomial.X t)).symm.trans MvPolynomial.X_pow_eq_monomial
    change (MvPolynomial.monomial s (Q.coeff s) * MvPolynomial.X t).coeff e ≠ 0 at hs
    rw [hXm, MvPolynomial.monomial_mul, mul_one, MvPolynomial.coeff_monomial] at hs
    by_cases heq : s + Finsupp.single t 1 = e
    · subst heq; simp
    · exact absurd (if_neg heq) hs
  · refine ⟨∑ e ∈ P.support, MvPolynomial.monomial (e - Finsupp.single t 1) (P.coeff e), ?_⟩
    conv_lhs => rw [P.as_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    have h1 := hall e he
    have hadd : Finsupp.single t 1 + (e - Finsupp.single t 1) = e := by
      ext i
      by_cases hit : i = t
      · subst hit; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
      · simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply,
          if_neg (Ne.symm hit), zero_add, Nat.sub_zero]
    change _ = MvPolynomial.monomial (Finsupp.single t 1) 1 * _
    rw [MvPolynomial.monomial_mul, one_mul, hadd]

lemma mvpoly3_X_dvd_mul (t : Fin 3) {A B : MvPolynomial (Fin 3) ℂ}
    (h : MvPolynomial.X t ∣ A * B) : MvPolynomial.X t ∣ A ∨ MvPolynomial.X t ∣ B := by
  let kill : MvPolynomial (Fin 3) ℂ →+* MvPolynomial (Fin 3) ℂ :=
    (MvPolynomial.aeval (fun i : Fin 3 => if i = t then 0 else MvPolynomial.X i)).toRingHom
  have hker : ∀ P : MvPolynomial (Fin 3) ℂ, kill P = 0 ↔ MvPolynomial.X t ∣ P := fun P => by
    refine ⟨fun h0 => (mvpoly3_X_dvd_iff t P).mpr fun e he => ?_, fun ⟨Q, hQ⟩ => by
      rw [hQ, map_mul]
      have : kill (MvPolynomial.X t) = 0 := by simp [kill]
      rw [this, zero_mul]⟩
    by_contra hlt
    have het : e t = 0 := by omega
    have hcf := congrArg (MvPolynomial.coeff e) h0
    rw [P.as_sum, map_sum, MvPolynomial.coeff_sum, MvPolynomial.coeff_zero] at hcf
    have hterm : ∀ s : Fin 3 →₀ ℕ,
        kill (MvPolynomial.monomial s (P.coeff s)) =
          if s t = 0 then MvPolynomial.monomial s (P.coeff s) else 0 := fun s => by
      change MvPolynomial.aeval _ (MvPolynomial.monomial s (P.coeff s)) = _
      rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
        Finsupp.prod_of_support_subset s (Finset.subset_univ _) _ (fun _ _ => by simp)]
      by_cases hst : s t = 0
      · rw [if_pos hst]
        have hpr : ∏ i : Fin 3, (if i = t then (0 : MvPolynomial (Fin 3) ℂ) else MvPolynomial.X i) ^ s i =
            ∏ i : Fin 3, MvPolynomial.X i ^ s i :=
          Finset.prod_congr rfl fun i _ => by
            by_cases hit : i = t
            · subst hit; rw [hst, pow_zero, pow_zero]
            · rw [if_neg hit]
        rw [hpr, ← Finsupp.prod_of_support_subset s (Finset.subset_univ _) _ (fun _ _ => by simp),
          ← MvPolynomial.monomial_eq]
      · rw [if_neg hst]
        have h0p : ∏ i : Fin 3, (if i = t then (0 : MvPolynomial (Fin 3) ℂ) else MvPolynomial.X i) ^ s i = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ t) (by simp [zero_pow hst])
        rw [h0p, mul_zero]
    simp_rw [hterm] at hcf
    rw [Finset.sum_eq_single e
      (fun s _ hne => by
        by_cases hst : s t = 0
        · rw [if_pos hst, MvPolynomial.coeff_monomial, if_neg hne]
        · rw [if_neg hst, MvPolynomial.coeff_zero])
      (fun h => absurd he h), if_pos het, MvPolynomial.coeff_monomial, if_pos rfl] at hcf
    exact (MvPolynomial.mem_support_iff.mp he) hcf
  have h0 : kill A * kill B = 0 := by rw [← map_mul]; exact (hker _).mpr h
  exact (mul_eq_zero.mp h0).imp (hker A).mp (hker B).mp

lemma mvpoly3_dvd_cancel_X_pow (t : Fin 3) {Q R : MvPolynomial (Fin 3) ℂ}
    (hnd : ¬ MvPolynomial.X t ∣ Q) :
    ∀ N : ℕ, Q ∣ MvPolynomial.X t ^ N * R → Q ∣ R
  | 0, h => by simpa using h
  | k + 1, h => mvpoly3_dvd_cancel_X_pow t hnd k <| by
    rcases h with ⟨M, hM⟩
    have hdvd : MvPolynomial.X t ∣ Q * M := ⟨MvPolynomial.X t ^ k * R, by rw [← hM, pow_succ']; ring⟩
    rcases (mvpoly3_X_dvd_mul t hdvd).resolve_left hnd with ⟨M', rfl⟩
    have hX0 : (MvPolynomial.X t : MvPolynomial (Fin 3) ℂ) ≠ 0 := MvPolynomial.X_ne_zero t
    exact ⟨M', mul_left_cancel₀ hX0 (by rw [pow_succ'] at hM; linear_combination hM)⟩

lemma mvpoly3_factor_X (t : Fin 3) :
    ∀ (d : ℕ) (H : MvPolynomial (Fin 3) ℂ), H ≠ 0 → H.totalDegree ≤ d →
      ∃ (e : ℕ) (Q : MvPolynomial (Fin 3) ℂ),
        H = MvPolynomial.X t ^ e * Q ∧ ¬ MvPolynomial.X t ∣ Q
  | 0, H, hH, hd => ⟨0, H, by simp, fun hdvd => by
      obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hH
      have h1 := (mvpoly3_X_dvd_iff t H).mp hdvd s hs
      have h2 : s t ≤ H.totalDegree := by
        have hle1 : s t ≤ s.sum (fun _ n => n) :=
          Finset.single_le_sum (f := fun i => s i) (fun _ _ => Nat.zero_le _)
            (Finsupp.mem_support_iff.mpr (by omega))
        exact hle1.trans (Finset.le_sup (f := fun e : Fin 3 →₀ ℕ => e.sum fun _ n => n) hs)
      omega⟩
  | d + 1, H, hH, hd => by
    by_cases hdvd : MvPolynomial.X t ∣ H
    · rcases hdvd with ⟨H', rfl⟩
      have hH' : H' ≠ 0 := right_ne_zero_of_mul hH
      have hdeg : 1 + H'.totalDegree ≤ (MvPolynomial.X t * H').totalDegree := by
        obtain ⟨s₀, hs₀⟩ := MvPolynomial.support_nonempty.mpr hH'
        obtain ⟨s, hs, hmax⟩ := H'.support.exists_max_image (fun e => e.sum fun _ n => n) ⟨s₀, hs₀⟩
        have htd : H'.totalDegree = s.sum (fun _ n => n) := le_antisymm
          (Finset.sup_le fun e he => hmax e he) (MvPolynomial.le_totalDegree hs)
        have hmem : Finsupp.single t 1 + s ∈ (MvPolynomial.X t * H').support := by
          rw [MvPolynomial.mem_support_iff, show (MvPolynomial.X t : MvPolynomial (Fin 3) ℂ) =
            MvPolynomial.monomial (Finsupp.single t 1) 1 from
              (pow_one _).symm.trans MvPolynomial.X_pow_eq_monomial]
          conv_lhs => rw [H'.as_sum, Finset.mul_sum, MvPolynomial.coeff_sum]
          simp_rw [MvPolynomial.monomial_mul, one_mul, MvPolynomial.coeff_monomial]
          rw [Finset.sum_eq_single s
            (fun s' _ hne => if_neg fun h => hne (add_left_cancel h))
            (fun h => absurd hs h), if_pos rfl]
          exact MvPolynomial.mem_support_iff.mp hs
        have hsum : (Finsupp.single t 1 + s).sum (fun _ n => n) = 1 + s.sum (fun _ n => n) := by
          rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
        rw [htd, ← hsum]; exact MvPolynomial.le_totalDegree hmem
      obtain ⟨e, Q, hQ, hnd⟩ := mvpoly3_factor_X t d H' hH' (by omega)
      exact ⟨e + 1, Q, by rw [hQ, pow_succ']; ring, hnd⟩
    · exact ⟨0, H, by simp, hdvd⟩

lemma conePhi_laurOrd (r : Fin 10) (t : Fin 3) {a : ConeAlg (tauSet r)} (ha : a.1 ≠ 0)
    {e : ℕ} {Q : MvPolynomial (Fin 3) ℂ}
    (hfac : conePhi r a = MvPolynomial.X t ^ e * Q) (hnd : ¬ MvPolynomial.X t ∣ Q) :
    laurOrd (ray (tau r t)) a.1 ha = (e : ℤ) := by
  have hsup : ∀ u ∈ a.1.coeff.support, coneExp r u ∈ (conePhi r a).support := fun u hu => by
    rw [MvPolynomial.mem_support_iff, conePhi_coeff r a u (a.2 u hu)]
    exact Finsupp.mem_support_iff.mp hu
  have hshift : ∀ s : Fin 3 →₀ ℕ,
      (MvPolynomial.X t ^ e * Q).coeff (s + Finsupp.single t e) = Q.coeff s := fun s => by
    rw [MvPolynomial.X_pow_eq_monomial]
    conv_lhs => rw [Q.as_sum, Finset.mul_sum, MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.monomial_mul, one_mul, MvPolynomial.coeff_monomial]
    by_cases hs : s ∈ Q.support
    · rw [Finset.sum_eq_single (a := s)
        (fun s' _ hne => if_neg fun h => hne (add_left_cancel
          (a := Finsupp.single t e) (h.trans (add_comm s (Finsupp.single t e)))))
        (fun h => absurd hs h), if_pos (add_comm _ _)]
    · rw [MvPolynomial.notMem_support_iff.mp hs,
        Finset.sum_eq_zero fun s' _ => if_neg fun h => hs (by
          have heq : s' = s := add_left_cancel
            (a := Finsupp.single t e) (h.trans (add_comm s (Finsupp.single t e)))
          rwa [← heq])]
  apply le_antisymm
  · have hnall := mt (mvpoly3_X_dvd_iff t Q).mpr hnd
    push Not at hnall
    rcases hnall with ⟨s, hs, hlt⟩
    have hst : s t = 0 := by omega
    have hmem : s + Finsupp.single t e ∈ (conePhi r a).support := by
      rw [hfac, MvPolynomial.mem_support_iff, hshift]
      exact MvPolynomial.mem_support_iff.mp hs
    have hcf := MvPolynomial.mem_support_iff.mp hmem
    simp only [conePhi, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hcf
    obtain ⟨u, hu, hunz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcf
    have hue : coneExp r u = s + Finsupp.single t e := by
      by_contra hne; simp [hne] at hunz
    have hdt : (dot u (ray (tau r t))).toNat = e := by
      have := congrArg (fun f : Fin 3 →₀ ℕ => f t) hue
      simpa [coneExp_apply, hst] using this
    have hnn : 0 ≤ dot u (ray (tau r t)) := a.2 u hu _ (by fin_cases t <;> simp [tauSet])
    have hle := laurOrd_le (ray (tau r t)) ha hu
    omega
  · rw [le_laurOrd_iff]; intro u hu
    have hm := hsup u hu; rw [hfac] at hm
    have hcf := MvPolynomial.mem_support_iff.mp hm
    rw [MvPolynomial.X_pow_eq_monomial] at hcf
    conv at hcf => lhs; rw [Q.as_sum, Finset.mul_sum, MvPolynomial.coeff_sum]
    obtain ⟨s, _, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcf
    rw [MvPolynomial.monomial_mul, one_mul, MvPolynomial.coeff_monomial] at hs
    have hue : Finsupp.single t e + s = coneExp r u := by by_contra hne; simp [hne] at hs
    have hdt : e + s t = (dot u (ray (tau r t))).toNat := by
      simpa [coneExp_apply] using congrArg (fun f : Fin 3 →₀ ℕ => f t) hue
    have hnn : 0 ≤ dot u (ray (tau r t)) := a.2 u hu _ (by fin_cases t <;> simp [tauSet])
    omega

lemma mvpoly3_single_exc (t : Fin 3) {B H : MvPolynomial (Fin 3) ℂ} (hH : H ≠ 0)
    (hexc : ∀ c : Fin 3 → ℂ, MvPolynomial.eval c B ≠ 0 →
      (MvPolynomial.eval c H = 0 ↔ c t = 0)) :
    ∃ (e : ℕ) (Q : MvPolynomial (Fin 3) ℂ),
      H = MvPolynomial.X t ^ e * Q ∧ ¬ MvPolynomial.X t ∣ Q ∧
      ∀ c : Fin 3 → ℂ, MvPolynomial.eval c B ≠ 0 → MvPolynomial.eval c Q ≠ 0 := by
  obtain ⟨e, Q, hfac, hnd⟩ := mvpoly3_factor_X t H.totalDegree H hH le_rfl
  refine ⟨e, Q, hfac, hnd, ?_⟩
  have hrad : MvPolynomial.X t * B ∈ (Ideal.span ({H} : Set (MvPolynomial (Fin 3) ℂ))).radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    intro c hc
    have hHc : MvPolynomial.eval c H = 0 := by
      simpa using hc H (Ideal.subset_span (Set.mem_singleton H))
    simp only [MvPolynomial.aeval_eq_eval₂Hom, Algebra.algebraMap_self, MvPolynomial.coe_eval₂Hom]
    change MvPolynomial.eval c (MvPolynomial.X t * B) = 0
    rw [map_mul, MvPolynomial.eval_X]
    by_cases hBc : MvPolynomial.eval c B = 0
    · rw [hBc, mul_zero]
    · rw [(hexc c hBc).mp hHc, zero_mul]
  rcases hrad with ⟨N, hN⟩
  rw [Ideal.mem_span_singleton, mul_pow] at hN
  have hQdvd : Q ∣ MvPolynomial.X t ^ N * B ^ N :=
    (show Q ∣ H from ⟨MvPolynomial.X t ^ e, by rw [hfac, mul_comm]⟩).trans hN
  rcases mvpoly3_dvd_cancel_X_pow t hnd N hQdvd with ⟨R, hR⟩
  intro c hBc hQc
  have : MvPolynomial.eval c (B ^ N) = 0 := by rw [hR, map_mul, hQc, zero_mul]
  rw [map_pow] at this
  exact pow_ne_zero N hBc this

lemma mvpoly3_double_exc (t₁ t₂ : Fin 3) (_hne : t₁ ≠ t₂)
    {B H : MvPolynomial (Fin 3) ℂ} (hH : H ≠ 0)
    (hexc : ∀ c : Fin 3 → ℂ, MvPolynomial.eval c B ≠ 0 →
      (MvPolynomial.eval c H = 0 ↔ c t₁ = 0 ∨ c t₂ = 0)) :
    ∃ (e₁ e₂ : ℕ) (Q : MvPolynomial (Fin 3) ℂ),
      H = MvPolynomial.X t₁ ^ e₁ * (MvPolynomial.X t₂ ^ e₂ * Q) ∧
      ¬ MvPolynomial.X t₁ ∣ Q ∧ ¬ MvPolynomial.X t₂ ∣ Q ∧
      ∀ c : Fin 3 → ℂ, MvPolynomial.eval c B ≠ 0 → MvPolynomial.eval c Q ≠ 0 := by
  obtain ⟨e₁, Q₁, hfac₁, hnd₁⟩ := mvpoly3_factor_X t₁ H.totalDegree H hH le_rfl
  have hQ₁ : Q₁ ≠ 0 := right_ne_zero_of_mul (hfac₁ ▸ hH)
  obtain ⟨e₂, Q, hfac₂, hnd₂⟩ := mvpoly3_factor_X t₂ Q₁.totalDegree Q₁ hQ₁ le_rfl
  have hnd₁' : ¬ MvPolynomial.X t₁ ∣ Q := fun h => hnd₁ (hfac₂ ▸ dvd_mul_of_dvd_right h _)
  refine ⟨e₁, e₂, Q, by rw [hfac₁, hfac₂], hnd₁', hnd₂, ?_⟩
  have hrad : MvPolynomial.X t₁ * MvPolynomial.X t₂ * B ∈
      (Ideal.span ({H} : Set (MvPolynomial (Fin 3) ℂ))).radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    intro c hc
    have hHc : MvPolynomial.eval c H = 0 := by
      simpa using hc H (Ideal.subset_span (Set.mem_singleton H))
    change MvPolynomial.eval c (MvPolynomial.X t₁ * MvPolynomial.X t₂ * B) = 0
    rw [map_mul, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X]
    by_cases hBc : MvPolynomial.eval c B = 0
    · rw [hBc, mul_zero]
    · rcases (hexc c hBc).mp hHc with h1 | h2
      · simp [h1]
      · simp [h2]
  rcases hrad with ⟨N, hN⟩
  rw [Ideal.mem_span_singleton, mul_pow, mul_pow, mul_assoc] at hN
  have hQdvd : Q ∣ MvPolynomial.X t₁ ^ N * (MvPolynomial.X t₂ ^ N * B ^ N) :=
    (show Q ∣ H from ⟨MvPolynomial.X t₁ ^ e₁ * MvPolynomial.X t₂ ^ e₂,
      by rw [hfac₁, hfac₂]; ring⟩).trans hN
  have hQdvd2 := mvpoly3_dvd_cancel_X_pow t₁ hnd₁' N hQdvd
  rcases mvpoly3_dvd_cancel_X_pow t₂ hnd₂ N hQdvd2 with ⟨R, hR⟩
  intro c hBc hQc
  have : MvPolynomial.eval c (B ^ N) = 0 := by rw [hR, map_mul, hQc, zero_mul]
  rw [map_pow] at this
  exact pow_ne_zero N hBc this

lemma conePt_notMem_η (r : Fin 10) (t₀ t₁ t₂ : Fin 3)
    (hperm : ({t₀, t₁, t₂} : Finset (Fin 3)) = Finset.univ)
    {c : Fin 3 → ℂ} (hc0 : c t₀ = 0) {b : ConeAlg (tauSet r)}
    (hb : b ∉ (conePt r c).asIdeal) :
    b ∉ (ηSpec r t₀ t₁ t₂).asIdeal := by
  intro hm
  have hpos := (rayFaceHom_eq_zero_iff r t₀ t₁ t₂ hperm b).mp hm
  refine hb ?_
  change MvPolynomial.eval c (conePhi r b) = 0
  dsimp [conePhi]; rw [map_sum]
  refine Finset.sum_eq_zero fun u hu => ?_
  rw [MvPolynomial.eval_monomial,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => by simp)]
  have h1 : 0 < (coneExp r u) t₀ := by rw [coneExp_apply]; have := hpos u hu; omega
  rw [Finset.prod_eq_zero (Finset.mem_univ t₀) (by rw [hc0, zero_pow h1.ne']), mul_zero]

def wDiv (a₁ k₂ : ℕ) : Fin 4 → Vec
  | 0 => a₁ • ![1, 0, 0]
  | 1 => a₁ • ![-1, -1, 1] + (2 * k₂) • ![2, 1, -1]
  | 2 => k₂ • ![-1, 0, 1]
  | 3 => a₁ • ![-1, -1, 1] + k₂ • ![1, 2, -1]

lemma wDiv_props (a₁ k₂ : ℕ) :
    InDualCone (tauSet 0) (wDiv a₁ k₂ 0) ∧
    InDualCone (tauSet 5) (wDiv a₁ k₂ 1) ∧
    InDualCone (tauSet 3) (wDiv a₁ k₂ 2) ∧
    InDualCone (tauSet 2) (wDiv a₁ k₂ 3) ∧
    wDiv a₁ k₂ 0 - wDiv a₁ k₂ 1 = ((a₁ : ℤ) - (2 * (k₂ : ℤ))) • (mP 0 - mP 5) ∧
    wDiv a₁ k₂ 2 - wDiv a₁ k₂ 3 = ((2 * (k₂ : ℤ)) - (a₁ : ℤ)) • (mP 3 - mP 2) := by
  have h0 : InDualCone (tauSet 0) ![1, 0, 0] := fun v hv => by
    simp only [tauSet, tau, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> simp [ray, dot]
  have h5a : InDualCone (tauSet 5) ![-1, -1, 1] := fun v hv => by
    simp only [tauSet, tau, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> simp [ray, dot]
  have h5b : InDualCone (tauSet 5) ![2, 1, -1] := fun v hv => by
    simp only [tauSet, tau, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> simp [ray, dot]
  have h3 : InDualCone (tauSet 3) ![-1, 0, 1] := fun v hv => by
    simp only [tauSet, tau, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> simp [ray, dot]
  have h2a : InDualCone (tauSet 2) ![-1, -1, 1] := fun v hv => by
    simp only [tauSet, tau, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> simp [ray, dot]
  have h2b : InDualCone (tauSet 2) ![1, 2, -1] := fun v hv => by
    simp only [tauSet, tau, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> simp [ray, dot]
  refine ⟨inDualCone_nsmul a₁ h0,
    inDualCone_add (inDualCone_nsmul a₁ h5a) (inDualCone_nsmul (2 * k₂) h5b),
    inDualCone_nsmul k₂ h3,
    inDualCone_add (inDualCone_nsmul a₁ h2a) (inDualCone_nsmul k₂ h2b), ?_, ?_⟩
  · ext i; fin_cases i <;> (simp [wDiv, mP]; ring)
  · ext i; fin_cases i <;> (simp [wDiv, mP]; ring)

lemma divisor_monomial_factor (D : EffectiveCartierDivisor XPScheme)
    (hD : D.support = exceptionalLocus fMor) :
    ∃ a₁ k₂ : ℕ,
      let hp := wDiv_props a₁ k₂
      (∀ (t : ℂ) (i : D.ι), chartOpenEmb 0 (conePt 0 ![t, 0, 0]) ∈ D.U i →
        ∃ q b : ConeAlg (tauSet 0),
          q ∉ (conePt 0 ![t, 0, 0]).asIdeal ∧ b ∉ (conePt 0 ![t, 0, 0]).asIdeal ∧
          IsLocalRep (D.U i) (D.f i) 0 (coneMon (wDiv a₁ k₂ 0) hp.1 * q) b) ∧
      (∀ i : D.ι, chartOpenEmb 5 (conePt 5 0) ∈ D.U i →
        ∃ q b : ConeAlg (tauSet 5),
          q ∉ (conePt 5 0).asIdeal ∧ b ∉ (conePt 5 0).asIdeal ∧
          IsLocalRep (D.U i) (D.f i) 5 (coneMon (wDiv a₁ k₂ 1) hp.2.1 * q) b) ∧
      (∀ (t : ℂ) (i : D.ι), chartOpenEmb 3 (conePt 3 ![0, t, 0]) ∈ D.U i →
        ∃ q b : ConeAlg (tauSet 3),
          q ∉ (conePt 3 ![0, t, 0]).asIdeal ∧ b ∉ (conePt 3 ![0, t, 0]).asIdeal ∧
          IsLocalRep (D.U i) (D.f i) 3 (coneMon (wDiv a₁ k₂ 2) hp.2.2.1 * q) b) ∧
      (∀ i : D.ι, chartOpenEmb 2 (conePt 2 0) ∈ D.U i →
        ∃ q b : ConeAlg (tauSet 2),
          q ∉ (conePt 2 0).asIdeal ∧ b ∉ (conePt 2 0).asIdeal ∧
          IsLocalRep (D.U i) (D.f i) 2 (coneMon (wDiv a₁ k₂ 3) hp.2.2.2.1 * q) b) := by
  have hsupp_iff : ∀ (r : Fin 10) (i : D.ι) {h b : ConeAlg (tauSet r)}
      (hrep : IsLocalRep (D.U i) (D.f i) r h b) (c : Fin 3 → ℂ),
      MvPolynomial.eval c (conePhi r b) ≠ 0 →
      (MvPolynomial.eval c (conePhi r h) = 0 ↔
        fMor (chartOpenEmb r (conePt r c)) = p₀) := fun r i {h b} hrep c hbc => by
    have hqb : b ∉ (conePt r c).asIdeal := hbc
    have hunit := localRep_germ_isUnit_iff (D.U i) (D.f i) r hrep hqb
    have hmem : chartOpenEmb r (conePt r c) ∈ D.support ↔
        fMor (chartOpenEmb r (conePt r c)) = p₀ :=
      Set.ext_iff.mp (hD.trans exceptionalLocus_eq) _
    rw [← hmem]
    refine ⟨fun h0 => ⟨i, hrep.choose hqb, fun hu => (hunit.mp hu) h0⟩,
      fun ⟨j, hxj, hnuj⟩ => not_not.mp fun hne => hnuj ?_⟩
    have hxi : chartOpenEmb r (conePt r c) ∈ D.U i := hrep.choose hqb
    have hui : IsUnit (XPScheme.presheaf.germ (D.U i) _ hxi (D.f i)) := hunit.mpr hne
    obtain ⟨u, hueq⟩ := D.compat i j
    have hg := congrArg ((XPScheme.presheaf.germ (D.U i ⊓ D.U j) _ ⟨hxi, hxj⟩).hom) hueq
    have hg1 : XPScheme.presheaf.germ (D.U i ⊓ D.U j) _ ⟨hxi, hxj⟩
        (XPScheme.presheaf.map (homOfLE inf_le_right).op (D.f j)) =
        XPScheme.presheaf.germ (D.U j) _ hxj (D.f j) :=
      XPScheme.presheaf.germ_res_apply (homOfLE inf_le_right) _ ⟨hxi, hxj⟩ (D.f j)
    have hg2 : XPScheme.presheaf.germ (D.U i ⊓ D.U j) _ ⟨hxi, hxj⟩
        (XPScheme.presheaf.map (homOfLE inf_le_left).op (D.f i)) =
        XPScheme.presheaf.germ (D.U i) _ hxi (D.f i) :=
      XPScheme.presheaf.germ_res_apply (homOfLE inf_le_left) _ ⟨hxi, hxj⟩ (D.f i)
    rw [map_mul, hg1, hg2] at hg
    rw [hg]
    exact (u.isUnit.map (XPScheme.presheaf.germ (D.U i ⊓ D.U j) _ ⟨hxi, hxj⟩).hom).mul hui
  have hp102 : ({(1 : Fin 3), 0, 2} : Finset (Fin 3)) = Finset.univ := by
    ext t; fin_cases t <;> simp
  have hp201 : ({(2 : Fin 3), 0, 1} : Finset (Fin 3)) = Finset.univ := by
    ext t; fin_cases t <;> simp
  -- Reference reps at `(r=0, c=0)` (giving `a₁`) and `(r=3, c=0)` (giving `a₂ = 2 * k₂`):
  obtain ⟨i₁, hi₁⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (show chartOpenEmb 0 (conePt 0 0) ∈ iSup D.U by rw [D.hcov]; trivial)
  obtain ⟨h₁, b₁, hb₁, hr₁⟩ := exists_localRep (D.U i₁) (D.f i₁) 0 (conePt 0 0) hi₁
  have hh₁c := divisor_localRep_ne_zero D i₁ 0 hr₁ (fun h => hb₁ (h ▸ Ideal.zero_mem _))
  obtain ⟨a₁, _, hfac₁, hnd₁, _⟩ := mvpoly3_single_exc 1
    (fun h => hh₁c (conePhi_injective 0 (h.trans (map_zero _).symm)))
    (fun c hbc => (hsupp_iff 0 i₁ hr₁ c hbc).trans ((conePt_exc_iff 0 c).1 rfl))
  have ha₁_ord : laurOrd (ray (tau 0 1)) h₁.1 (fun h => hh₁c (Subtype.ext h)) = (a₁ : ℤ) :=
    conePhi_laurOrd 0 1 _ hfac₁ hnd₁
  have hb₁_η : b₁ ∉ (ηSpec 0 1 0 2).asIdeal := conePt_notMem_η 0 1 0 2 hp102 rfl hb₁
  obtain ⟨i₃, hi₃⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (show chartOpenEmb 3 (conePt 3 0) ∈ iSup D.U by rw [D.hcov]; trivial)
  obtain ⟨h₃, b₃, hb₃, hr₃⟩ := exists_localRep (D.U i₃) (D.f i₃) 3 (conePt 3 0) hi₃
  have hh₃c := divisor_localRep_ne_zero D i₃ 3 hr₃ (fun h => hb₃ (h ▸ Ideal.zero_mem _))
  obtain ⟨a₂, Q₃, hfac₃, hnd₃, hQ₃_nz⟩ := mvpoly3_single_exc 2
    (fun h => hh₃c (conePhi_injective 3 (h.trans (map_zero _).symm)))
    (fun c hbc => (hsupp_iff 3 i₃ hr₃ c hbc).trans ((conePt_exc_iff 3 c).2.1 rfl))
  have ha₂_ord : laurOrd (ray (tau 3 2)) h₃.1 (fun h => hh₃c (Subtype.ext h)) = (a₂ : ℤ) :=
    conePhi_laurOrd 3 2 _ hfac₃ hnd₃
  have hb₃_η : b₃ ∉ (ηSpec 3 2 0 1).asIdeal := conePt_notMem_η 3 2 0 1 hp201 rfl hb₃
  -- Prove `a₂ = 2 * k₂` is even using `Q₃(0) ≠ 0` and parity of `conePhi 3 h₃`:
  have ha₂_even : a₂ % 2 = 0 := by
    have hQ0 : Q₃.coeff 0 ≠ 0 := by
      have hnz : MvPolynomial.eval (0 : Fin 3 → ℂ) Q₃ ≠ 0 := hQ₃_nz 0 hb₃
      rwa [MvPolynomial.eval_eq',
        Finset.sum_eq_single (a := (0 : Fin 3 →₀ ℕ))
          (fun s _ hs0 => by
            obtain ⟨i, hi⟩ : ∃ i : Fin 3, s i ≠ 0 := by
              by_contra hall; push Not at hall; exact hs0 (Finsupp.ext hall)
            rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zero_pow hi]), mul_zero])
          (fun h0 => by rw [MvPolynomial.notMem_support_iff.mp h0, zero_mul]),
        Finset.prod_eq_one (fun i _ => by simp), mul_one] at hnz
    have hmem : Finsupp.single (2 : Fin 3) a₂ ∈ (conePhi 3 h₃).support := by
      rw [hfac₃, MvPolynomial.mem_support_iff, MvPolynomial.X_pow_eq_monomial]
      conv_lhs => rw [Q₃.as_sum, Finset.mul_sum, MvPolynomial.coeff_sum]
      simp_rw [MvPolynomial.monomial_mul, one_mul, MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_single (0 : Fin 3 →₀ ℕ)
        (fun s _ hne => if_neg fun h => hne (add_left_cancel (a := Finsupp.single (2 : Fin 3) a₂)
          (by simpa using h)))
        (fun h => absurd (MvPolynomial.mem_support_iff.mpr hQ0) h), if_pos (by simp)]
      exact hQ0
    have hcf := MvPolynomial.mem_support_iff.mp hmem
    simp only [conePhi, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hcf
    obtain ⟨u, hu, hunz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcf
    have hue : coneExp 3 u = Finsupp.single 2 a₂ := by by_contra hne; simp [hne] at hunz
    have he0 : (dot u (ray (tau 3 0))).toNat = 0 := by
      simpa [coneExp_apply] using congrArg (fun f : Fin 3 →₀ ℕ => f 0) hue
    have he2 : (dot u (ray (tau 3 2))).toNat = a₂ := by
      simpa [coneExp_apply] using congrArg (fun f : Fin 3 →₀ ℕ => f 2) hue
    have hn0 : 0 ≤ dot u (ray (tau 3 0)) := h₃.2 u hu _ (by simp [tauSet])
    have hn2 : 0 ≤ dot u (ray (tau 3 2)) := h₃.2 u hu _ (by simp [tauSet])
    have hd0 : dot u (ray (tau 3 0)) = u 0 + u 2 := by change u 0 * 1 + u 1 * 0 + u 2 * 1 = _; ring
    have hd2 : dot u (ray (tau 3 2)) = u 0 + 2 * u 1 + 3 * u 2 := by
      change u 0 * 1 + u 1 * 2 + u 2 * 3 = _; ring
    rw [hd0] at he0 hn0; rw [hd2] at he2 hn2; omega
  let k₂ : ℕ := a₂ / 2
  have ha₂_eq : a₂ = 2 * k₂ := by omega
  have hshift_par : ∀ (t : Fin 3) (n : ℕ) (Q : MvPolynomial (Fin 3) ℂ) (s : Fin 3 →₀ ℕ),
      s ∈ Q.support → Finsupp.single t n + s ∈ (MvPolynomial.X t ^ n * Q).support := by
    intro t n Q s hs
    rw [MvPolynomial.mem_support_iff, MvPolynomial.X_pow_eq_monomial]
    conv_lhs => rw [Q.as_sum, Finset.mul_sum, MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.monomial_mul, one_mul, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single (a := s)
      (fun s' _ hne => if_neg fun h => hne (add_left_cancel h))
      (fun h => absurd hs h), if_pos rfl]
    exact MvPolynomial.mem_support_iff.mp hs
  have hphi_par : ∀ (r : Fin 10) (a : ConeAlg (tauSet r)) (e : Fin 3 →₀ ℕ),
      e ∈ (conePhi r a).support →
      (r = 3 → e 0 % 2 = e 2 % 2) ∧ (r = 2 → e 0 % 2 = e 1 % 2) := fun r a e he => by
    have hcf := MvPolynomial.mem_support_iff.mp he
    simp only [conePhi, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hcf
    obtain ⟨u, hu, hunz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcf
    have hue : coneExp r u = e := by by_contra hne; simp [hne] at hunz
    subst hue
    refine ⟨fun hr => ?_, fun hr => ?_⟩ <;> subst hr
    · simp only [coneExp_apply]
      have h0 : 0 ≤ dot u (ray (tau 3 0)) := a.2 u hu _ (by simp [tauSet])
      have h2 : 0 ≤ dot u (ray (tau 3 2)) := a.2 u hu _ (by simp [tauSet])
      have d0 : dot u (ray (tau 3 0)) = u 0 + u 2 := by change u 0 * 1 + u 1 * 0 + u 2 * 1 = _; ring
      have d2 : dot u (ray (tau 3 2)) = u 0 + 2 * u 1 + 3 * u 2 := by
        change u 0 * 1 + u 1 * 2 + u 2 * 3 = _; ring
      rw [d0] at h0 ⊢; rw [d2] at h2 ⊢; omega
    · simp only [coneExp_apply]
      have h0 : 0 ≤ dot u (ray (tau 2 0)) := a.2 u hu _ (by simp [tauSet])
      have h1 : 0 ≤ dot u (ray (tau 2 1)) := a.2 u hu _ (by simp [tauSet])
      have d0 : dot u (ray (tau 2 0)) = u 0 + u 2 := by change u 0 * 1 + u 1 * 0 + u 2 * 1 = _; ring
      have d1 : dot u (ray (tau 2 1)) = u 0 + 2 * u 1 + 3 * u 2 := by
        change u 0 * 1 + u 1 * 2 + u 2 * 3 = _; ring
      rw [d0] at h0 ⊢; rw [d1] at h1 ⊢; omega
  have hnsmul_dot : ∀ (n : ℕ) (u v : Vec), dot (n • u) v = (n : ℤ) * dot u v := fun n u v => by
    induction n with
    | zero => simp [dot]
    | succ k ih => rw [succ_nsmul, dot_add_left, ih]; push_cast; ring
  have hnd_Xpow : ∀ (t₁ t₂ : Fin 3), t₁ ≠ t₂ → ∀ (k : ℕ) (Q : MvPolynomial (Fin 3) ℂ),
      ¬ MvPolynomial.X t₁ ∣ Q → ¬ MvPolynomial.X t₁ ∣ MvPolynomial.X t₂ ^ k * Q := by
    intro t₁ t₂ hne k Q hnd
    induction k with
    | zero => simpa using hnd
    | succ k ih =>
      intro hk; rw [pow_succ', mul_assoc] at hk
      refine ih ((mvpoly3_X_dvd_mul t₁ hk).resolve_left fun hc => ?_)
      have h1 := (mvpoly3_X_dvd_iff t₁ (MvPolynomial.X t₂)).mp hc (Finsupp.single t₂ 1)
        (by simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X])
      rw [Finsupp.single_apply, if_neg hne.symm] at h1; omega
  refine ⟨a₁, k₂, ?_, ?_, ?_, ?_⟩
  · -- Chart `r = 0` at `c = ![t, 0, 0]`:
    intro t i hxi
    obtain ⟨h, b, hb, hr⟩ := exists_localRep (D.U i) (D.f i) 0 _ hxi
    have hhc := divisor_localRep_ne_zero D i 0 hr (fun h0 => hb (h0 ▸ Ideal.zero_mem _))
    obtain ⟨e, Q, hfac, hnd, hQnz⟩ := mvpoly3_single_exc 1
      (fun h0 => hhc (conePhi_injective 0 (h0.trans (map_zero _).symm)))
      (fun c hbc => (hsupp_iff 0 i hr c hbc).trans ((conePt_exc_iff 0 c).1 rfl))
    have hbη := conePt_notMem_η 0 1 0 2 hp102 (by simp) hb
    obtain ⟨_, _, hord⟩ := divisor_ray_ord_unique D 0 0 1 0 2 1 0 2 hp102 hp102 rfl
      i₁ i hr₁ hr hb₁_η hbη
    have he : e = a₁ := Int.ofNat.inj ((conePhi_laurOrd 0 1 _ hfac hnd).symm.trans
      (hord.symm.trans ha₁_ord))
    rw [he] at hfac
    obtain ⟨q, hq⟩ := (conePhi_range 0 Q).1 (Or.inl rfl)
    have hmon : conePhi 0 (coneMon (wDiv a₁ k₂ 0) (wDiv_props a₁ k₂).1) =
        MvPolynomial.X 1 ^ a₁ := by
      rw [conePhi_mon]; dsimp only [wDiv]; simp only [hnsmul_dot]
      have z0 : dot ![1, 0, 0] (ray (tau 0 0)) = 0 := rfl
      have z1 : dot ![1, 0, 0] (ray (tau 0 1)) = 1 := rfl
      have z2 : dot ![1, 0, 0] (ray (tau 0 2)) = 0 := rfl
      rw [z0, z1, z2]; simp
    have hhq : h = coneMon (wDiv a₁ k₂ 0) (wDiv_props a₁ k₂).1 * q :=
      conePhi_injective 0 (by rw [map_mul, hmon, hq, hfac])
    exact ⟨q, b, by change MvPolynomial.eval _ (conePhi 0 q) ≠ 0; rw [hq]; exact hQnz _ hb,
      hb, hhq ▸ hr⟩
  · -- Chart `r = 5` at `c = 0`:
    intro i hxi
    obtain ⟨h, b, hb, hr⟩ := exists_localRep (D.U i) (D.f i) 5 _ hxi
    have hhc := divisor_localRep_ne_zero D i 5 hr (fun h0 => hb (h0 ▸ Ideal.zero_mem _))
    obtain ⟨e₁, e₂, Q, hfac, hnd₁, hnd₂, hQnz⟩ := mvpoly3_double_exc 1 2 (by simp)
      (fun h0 => hhc (conePhi_injective 5 (h0.trans (map_zero _).symm)))
      (fun c hbc => (hsupp_iff 5 i hr c hbc).trans ((conePt_exc_iff 5 c).2.2.1 rfl))
    have hbη1 := conePt_notMem_η 5 1 0 2 hp102 rfl hb
    have hbη2 := conePt_notMem_η 5 2 0 1 hp201 rfl hb
    obtain ⟨_, _, ho1⟩ := divisor_ray_ord_unique D 0 5 1 0 2 1 0 2 hp102 hp102 rfl
      i₁ i hr₁ hr hb₁_η hbη1
    obtain ⟨_, _, ho2⟩ := divisor_ray_ord_unique D 3 5 2 0 1 2 0 1 hp201 hp201 rfl
      i₃ i hr₃ hr hb₃_η hbη2
    have he1 : e₁ = a₁ := Int.ofNat.inj
      ((conePhi_laurOrd 5 1 _ hfac (hnd_Xpow 1 2 (by simp) e₂ Q hnd₁)).symm.trans
        (ho1.symm.trans ha₁_ord))
    have he2 : e₂ = 2 * k₂ := ha₂_eq ▸ Int.ofNat.inj
      ((conePhi_laurOrd 5 2 _ (by rw [hfac]; ring)
        (hnd_Xpow 2 1 (by simp) e₁ Q hnd₂)).symm.trans (ho2.symm.trans ha₂_ord))
    rw [he1, he2] at hfac
    obtain ⟨q, hq⟩ := (conePhi_range 5 Q).1 (Or.inr rfl)
    have hmon : conePhi 5 (coneMon (wDiv a₁ k₂ 1) (wDiv_props a₁ k₂).2.1) =
        MvPolynomial.X 1 ^ a₁ * MvPolynomial.X 2 ^ (2 * k₂) := by
      rw [conePhi_mon]; dsimp only [wDiv]; simp only [dot_add_left, hnsmul_dot]
      have z0 : dot ![-1, -1, 1] (ray (tau 5 0)) = 0 ∧ dot ![2, 1, -1] (ray (tau 5 0)) = 0 := ⟨rfl, rfl⟩
      have z1 : dot ![-1, -1, 1] (ray (tau 5 1)) = 1 ∧ dot ![2, 1, -1] (ray (tau 5 1)) = 0 := ⟨rfl, rfl⟩
      have z2 : dot ![-1, -1, 1] (ray (tau 5 2)) = 0 ∧ dot ![2, 1, -1] (ray (tau 5 2)) = 1 := ⟨rfl, rfl⟩
      rw [z0.1, z0.2, z1.1, z1.2, z2.1, z2.2]
      have ht2 : ((2 * (k₂ : ℤ)).toNat) = 2 * k₂ := by omega
      simp [ht2]
    have hhq : h = coneMon (wDiv a₁ k₂ 1) (wDiv_props a₁ k₂).2.1 * q :=
      conePhi_injective 5 (by rw [map_mul, hmon, hq, hfac, mul_assoc])
    exact ⟨q, b, by change MvPolynomial.eval _ (conePhi 5 q) ≠ 0; rw [hq]; exact hQnz _ hb,
      hb, hhq ▸ hr⟩
  · -- Chart `r = 3` at `c = ![0, t, 0]`:
    intro t i hxi
    obtain ⟨h, b, hb, hr⟩ := exists_localRep (D.U i) (D.f i) 3 _ hxi
    have hhc := divisor_localRep_ne_zero D i 3 hr (fun h0 => hb (h0 ▸ Ideal.zero_mem _))
    obtain ⟨e, Q, hfac, hnd, hQnz⟩ := mvpoly3_single_exc 2
      (fun h0 => hhc (conePhi_injective 3 (h0.trans (map_zero _).symm)))
      (fun c hbc => (hsupp_iff 3 i hr c hbc).trans ((conePt_exc_iff 3 c).2.1 rfl))
    have hbη := conePt_notMem_η 3 2 0 1 hp201 (by simp) hb
    obtain ⟨_, _, ho⟩ := divisor_ray_ord_unique D 3 3 2 0 1 2 0 1 hp201 hp201 rfl
      i₃ i hr₃ hr hb₃_η hbη
    have he : e = 2 * k₂ := ha₂_eq ▸ Int.ofNat.inj
      ((conePhi_laurOrd 3 2 _ hfac hnd).symm.trans (ho.symm.trans ha₂_ord))
    rw [he] at hfac
    obtain ⟨q, hq⟩ := (conePhi_range 3 Q).2.1 rfl fun s hs => by
      have hm : Finsupp.single 2 (2 * k₂) + s ∈ (conePhi 3 h).support :=
        hfac ▸ hshift_par 2 (2 * k₂) Q s hs
      have hp := (hphi_par 3 h _ hm).1 rfl
      have h20 : ((Finsupp.single (2 : Fin 3) (2 * k₂)) (0 : Fin 3) : ℕ) = 0 := by
        rw [Finsupp.single_apply]; simp
      have h22 : ((Finsupp.single (2 : Fin 3) (2 * k₂)) (2 : Fin 3) : ℕ) = 2 * k₂ := by
        rw [Finsupp.single_apply]; simp
      simp only [Finsupp.add_apply, h20, h22, zero_add] at hp; omega
    have hmon : conePhi 3 (coneMon (wDiv a₁ k₂ 2) (wDiv_props a₁ k₂).2.2.1) =
        MvPolynomial.X 2 ^ (2 * k₂) := by
      rw [conePhi_mon]; dsimp only [wDiv]; simp only [hnsmul_dot]
      have z0 : dot ![-1, 0, 1] (ray (tau 3 0)) = 0 := rfl
      have z1 : dot ![-1, 0, 1] (ray (tau 3 1)) = 0 := rfl
      have z2 : dot ![-1, 0, 1] (ray (tau 3 2)) = 2 := rfl
      rw [z0, z1, z2]
      have ht2 : (((k₂ : ℤ) * 2).toNat) = 2 * k₂ := by omega
      simp [ht2]
    have hhq : h = coneMon (wDiv a₁ k₂ 2) (wDiv_props a₁ k₂).2.2.1 * q :=
      conePhi_injective 3 (by rw [map_mul, hmon, hq, hfac])
    exact ⟨q, b, by change MvPolynomial.eval _ (conePhi 3 q) ≠ 0; rw [hq]; exact hQnz _ hb,
      hb, hhq ▸ hr⟩
  · -- Chart `r = 2` at `c = 0`:
    intro i hxi
    obtain ⟨h, b, hb, hr⟩ := exists_localRep (D.U i) (D.f i) 2 _ hxi
    have hhc := divisor_localRep_ne_zero D i 2 hr (fun h0 => hb (h0 ▸ Ideal.zero_mem _))
    obtain ⟨e₂, e₁, Q, hfac, hnd₂, hnd₁, hQnz⟩ := mvpoly3_double_exc 1 2 (by simp)
      (fun h0 => hhc (conePhi_injective 2 (h0.trans (map_zero _).symm)))
      (fun c hbc => (hsupp_iff 2 i hr c hbc).trans ((conePt_exc_iff 2 c).2.2.2 rfl))
    have hbη2 := conePt_notMem_η 2 1 0 2 hp102 rfl hb
    have hbη1 := conePt_notMem_η 2 2 0 1 hp201 rfl hb
    obtain ⟨_, _, ho1⟩ := divisor_ray_ord_unique D 0 2 1 0 2 2 0 1 hp102 hp201 rfl
      i₁ i hr₁ hr hb₁_η hbη1
    obtain ⟨_, _, ho2⟩ := divisor_ray_ord_unique D 3 2 2 0 1 1 0 2 hp201 hp102 rfl
      i₃ i hr₃ hr hb₃_η hbη2
    have he1 : e₁ = a₁ := Int.ofNat.inj
      ((conePhi_laurOrd 2 2 _ (by rw [hfac]; ring)
        (hnd_Xpow 2 1 (by simp) e₂ Q hnd₁)).symm.trans (ho1.symm.trans ha₁_ord))
    have he2 : e₂ = 2 * k₂ := ha₂_eq ▸ Int.ofNat.inj
      ((conePhi_laurOrd 2 1 _ hfac (hnd_Xpow 1 2 (by simp) e₁ Q hnd₂)).symm.trans
        (ho2.symm.trans ha₂_ord))
    rw [he1, he2] at hfac
    obtain ⟨q, hq⟩ := (conePhi_range 2 Q).2.2 rfl fun s hs => by
      have hm1 : Finsupp.single 2 a₁ + s ∈ (MvPolynomial.X 2 ^ a₁ * Q).support :=
        hshift_par 2 a₁ Q s hs
      have hm2 : Finsupp.single 1 (2 * k₂) + (Finsupp.single 2 a₁ + s) ∈ (conePhi 2 h).support :=
        hfac ▸ hshift_par 1 (2 * k₂) _ _ hm1
      have hp := (hphi_par 2 h _ hm2).2 rfl
      have h10 : ((Finsupp.single (1 : Fin 3) (2 * k₂)) (0 : Fin 3) : ℕ) = 0 := by
        rw [Finsupp.single_apply]; simp
      have h11 : ((Finsupp.single (1 : Fin 3) (2 * k₂)) (1 : Fin 3) : ℕ) = 2 * k₂ := by
        rw [Finsupp.single_apply]; simp
      have h20 : ((Finsupp.single (2 : Fin 3) a₁) (0 : Fin 3) : ℕ) = 0 := by
        rw [Finsupp.single_apply]; simp
      have h21 : ((Finsupp.single (2 : Fin 3) a₁) (1 : Fin 3) : ℕ) = 0 := by
        rw [Finsupp.single_apply]; simp
      simp only [Finsupp.add_apply, h10, h11, h20, h21, zero_add] at hp; omega
    have hmon : conePhi 2 (coneMon (wDiv a₁ k₂ 3) (wDiv_props a₁ k₂).2.2.2.1) =
        MvPolynomial.X 1 ^ (2 * k₂) * MvPolynomial.X 2 ^ a₁ := by
      rw [conePhi_mon]; dsimp only [wDiv]; simp only [dot_add_left, hnsmul_dot]
      have z0 : dot ![-1, -1, 1] (ray (tau 2 0)) = 0 ∧ dot ![1, 2, -1] (ray (tau 2 0)) = 0 := ⟨rfl, rfl⟩
      have z1 : dot ![-1, -1, 1] (ray (tau 2 1)) = 0 ∧ dot ![1, 2, -1] (ray (tau 2 1)) = 2 := ⟨rfl, rfl⟩
      have z2 : dot ![-1, -1, 1] (ray (tau 2 2)) = 1 ∧ dot ![1, 2, -1] (ray (tau 2 2)) = 0 := ⟨rfl, rfl⟩
      rw [z0.1, z0.2, z1.1, z1.2, z2.1, z2.2]
      have ht2 : (((k₂ : ℤ) * 2).toNat) = 2 * k₂ := by omega
      simp [ht2]
    have hhq : h = coneMon (wDiv a₁ k₂ 3) (wDiv_props a₁ k₂).2.2.2.1 * q :=
      conePhi_injective 2 (by rw [map_mul, hmon, hq, hfac, mul_assoc])
    exact ⟨q, b, by change MvPolynomial.eval _ (conePhi 2 q) ≠ 0; rw [hq]; exact hQnz _ hb,
      hb, hhq ▸ hr⟩

/-! #### 5.4 Closed-immersion wall curves `C₁, C₂ : P1 ⟶ XPScheme` -/

lemma polyAlg_LP_ineq {a : PolyAlg LP} {p : ℕ × Vec} (hp : p ∈ a.1.coeff.support) (j : Fin 7) :
    (p.1 : ℤ) * gP j ≤ dot p.2 (ray j) := by
  have hmem : ∀ x : Amb, x ∈ PolyAlg LP →
      ∀ q ∈ x.coeff.support, (q.1 : ℤ) * gP j ≤ dot q.2 (ray j) := fun x hx =>
    Algebra.adjoin_induction
      (fun y hy q hq => by
        rcases hy with ⟨m, hm, rfl⟩
        have hqe : q = (1, m) :=
          Finset.mem_singleton.mp (single_support_subset hq)
        rw [hqe]; simpa using (mem_LP_iff m).mp hm j)
      (fun c q hq => by
        by_cases hc : c = 0
        · subst hc; simp at hq
        · have hqe : q = (0, 0) :=
            Finset.mem_singleton.mp (single_support_subset hq)
          rw [hqe]; simp [dot])
      (fun x y _ _ ihx ihy q hq =>
        (Finset.mem_union.mp (Finsupp.support_add hq)).elim (ihx q) (ihy q))
      (fun x y _ _ ihx ihy q hq => by
        open scoped Pointwise in
        rcases Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset x y hq) with
          ⟨q₁, hq₁, q₂, hq₂, rfl⟩
        change ((q₁.1 + q₂.1 : ℕ) : ℤ) * gP j ≤ dot (q₁.2 + q₂.2) (ray j)
        push_cast; rw [add_mul, dot_add_left]; linarith [ihx q₁ hq₁, ihy q₂ hq₂]) hx
  exact hmem a.1 a.2 p hp

lemma build_wall_curve (jA jB : Fin 7) (kFn : ℕ × Vec → ℤ) (r₀ r₁ : Fin 10) (t₀ : Fin 3)
    (hk_zero : kFn (0, 0) = 0)
    (hk_add : ∀ p q, kFn (p + q) = kFn p + kFn q)
    (hk_bounds : ∀ p : ℕ × Vec, (∀ j : Fin 7, (p.1 : ℤ) * gP j ≤ dot p.2 (ray j)) →
      dot p.2 (ray jA) = (p.1 : ℤ) * gP jA → dot p.2 (ray jB) = (p.1 : ℤ) * gP jB →
      0 ≤ kFn p ∧ kFn p ≤ p.1)
    (hr₀ : dot (mP r₀) (ray jA) = gP jA ∧ dot (mP r₀) (ray jB) = gP jB ∧ kFn (1, mP r₀) = 0)
    (hr₁ : dot (mP r₁) (ray jA) = gP jA ∧ dot (mP r₁) (ray jB) = gP jB ∧ kFn (1, mP r₁) = 1)
    (ht₀_step : ∀ t : Fin 3, dot (mP r₁ - mP r₀) (ray (tau r₀ t)) = if t = t₀ then 1 else 0)
    (ht₀_uni : ∀ u : Vec, InDualCone (tauSet r₀) u →
      ((∃ k : ℕ, u = k • (mP r₁ - mP r₀)) ↔
        ∀ t : Fin 3, t ≠ t₀ → dot u (ray (tau r₀ t)) = 0))
    (htau_AB : ∀ t : Fin 3, t ≠ t₀ → tau r₀ t = jA ∨ tau r₀ t = jB)
    (huniq1 : ∀ m : Vec, m ∈ LP → dot m (ray jA) = gP jA → dot m (ray jB) = gP jB →
      kFn (1, m) = 1 → m = mP r₁)
    (houter_not : ∀ j : Fin 4,
      ¬ (dot (mP ⟨j.1 + 6, by omega⟩) (ray jA) = gP jA ∧
         dot (mP ⟨j.1 + 6, by omega⟩) (ray jB) = gP jB)) :
    ∃ ι : P1 ⟶ XPScheme,
      IsClosedImmersion ι ∧
      (∀ y : P1, fMor (ι y) = p₀) ∧
      (∀ t : ℂ, ι (p1Point 1 t (Or.inl one_ne_zero)) =
        chartOpenEmb r₀ (conePt r₀ (fun i => if i = t₀ then t else 0))) ∧
      ι (p1Point 0 1 (Or.inr one_ne_zero)) = chartOpenEmb r₁ (conePt r₁ 0) := by
  let _ : GradedRing P1Gr := MvPolynomial.gradedAlgebra
  let onFace : ℕ × Vec → Prop := fun p =>
    dot p.2 (ray jA) = (p.1 : ℤ) * gP jA ∧ dot p.2 (ray jB) = (p.1 : ℤ) * gP jB
  let term : ℕ × Vec → ℂ → MvPolynomial (Fin 2) ℂ := fun p c =>
    if onFace p then
      MvPolynomial.C c *
        MvPolynomial.X 0 ^ (p.1 - (kFn p).toNat) *
        MvPolynomial.X 1 ^ (kFn p).toNat
    else 0
  have hamb_supp : ∀ (p : ℕ × Vec) (c : ℂ), c ≠ 0 →
      (AddMonoidAlgebra.single p c : Amb).coeff.support = {p} := fun p c hc => by
    ext q; rw [Finsupp.mem_support_iff, Finset.mem_singleton]
    by_cases h : q = p
    · subst h; rw [single_coeff_same]; exact ⟨fun _ => rfl, fun _ => hc⟩
    · rw [single_coeff_ne c h]; exact ⟨fun h' => absurd rfl h', fun h' => absurd h' h⟩
  let π : PolyAlg LP →+* MvPolynomial (Fin 2) ℂ :=
    { toFun := fun a => ∑ p ∈ a.1.coeff.support, term p (a.1.coeff p)
      map_one' := by
        have h1 : (1 : PolyAlg LP).1 = AddMonoidAlgebra.single (0, 0) 1 := rfl
        have hsup : (1 : PolyAlg LP).1.coeff.support = {(0, 0)} := hamb_supp (0, 0) 1 one_ne_zero
        have hf : onFace (0, 0) := by simp [onFace, dot]
        have hc : (1 : PolyAlg LP).1.coeff (0, 0) = 1 := single_coeff_same (0, 0) 1
        rw [hsup, Finset.sum_singleton, hc]; simp [term, hf, hk_zero]
      map_zero' := by
        have h0 : (0 : PolyAlg LP).1.coeff.support = ∅ := rfl
        rw [h0, Finset.sum_empty]
      map_add' := fun a b => by
        let T := a.1.coeff.support ∪ b.1.coeff.support
        rw [show ∑ p ∈ (a + b).1.coeff.support, term p ((a + b).1.coeff p) =
              ∑ p ∈ T, term p (a.1.coeff p + b.1.coeff p) from
              Finset.sum_subset Finsupp.support_add fun p _ hp => by
                change term p ((a + b).1.coeff p) = 0
                rw [Finsupp.notMem_support_iff.mp hp]; simp [term],
            show ∑ p ∈ a.1.coeff.support, term p (a.1.coeff p) =
              ∑ p ∈ T, term p (a.1.coeff p) from
              Finset.sum_subset Finset.subset_union_left fun p _ hp => by
                rw [Finsupp.notMem_support_iff.mp hp]; simp [term],
            show ∑ p ∈ b.1.coeff.support, term p (b.1.coeff p) =
              ∑ p ∈ T, term p (b.1.coeff p) from
              Finset.sum_subset Finset.subset_union_right fun p _ hp => by
                rw [Finsupp.notMem_support_iff.mp hp]; simp [term],
            ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p _ => by
          by_cases hf : onFace p <;> simp [term, hf, map_add, add_mul]
      map_mul' := fun a b => by
        have hmul_ab : (a * b).1 = ∑ p ∈ a.1.coeff.support, ∑ q ∈ b.1.coeff.support,
            AddMonoidAlgebra.single (p + q) (a.1.coeff p * b.1.coeff q) := by
          have has : ∀ z : Amb, z = ∑ p ∈ z.coeff.support, AddMonoidAlgebra.single p (z.coeff p) :=
            fun z => by
              ext r
              have hc : ∀ (T : Finset (ℕ × Vec)) (F : ℕ × Vec → Amb),
                  (∑ x ∈ T, F x).coeff r = ∑ x ∈ T, (F x).coeff r := fun T F =>
                Finset.induction_on T rfl fun x s hxs ih => by
                  rw [Finset.sum_insert hxs, Finset.sum_insert hxs, ← ih]; rfl
              change z.coeff r = (∑ p ∈ z.coeff.support, AddMonoidAlgebra.single p (z.coeff p)).coeff r
              rw [hc]
              by_cases hr : r ∈ z.coeff.support
              · rw [Finset.sum_eq_single (a := r)
                  (fun p _ hne => single_coeff_ne _ (Ne.symm hne))
                  (fun h => absurd hr h), single_coeff_same]
              · rw [Finsupp.notMem_support_iff.mp hr]
                exact (Finset.sum_eq_zero fun p hp =>
                  single_coeff_ne _ fun h => hr (by have he : r = p := h; rwa [he])).symm
          change a.1 * b.1 = _
          conv_lhs => rw [has a.1, has b.1, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun q _ => by rw [AddMonoidAlgebra.single_mul_single]
        open scoped Pointwise in
        let T := a.1.coeff.support + b.1.coeff.support
        have hsub_ab : (a * b).1.coeff.support ⊆ T :=
          AddMonoidAlgebra.support_coeff_mul_subset a.1 b.1
        rw [Finset.sum_subset hsub_ab
              (fun r _ hr => by
                rw [Finsupp.notMem_support_iff.mp hr]; simp [term]),
            Finset.sum_mul]
        have hterm_add : ∀ r c₁ c₂, term r (c₁ + c₂) = term r c₁ + term r c₂ := fun r c₁ c₂ => by
          by_cases hf : onFace r <;> simp [term, hf, map_add, add_mul]
        have hterm_sum : ∀ {α : Type} (r : ℕ × Vec) (S : Finset α) (F : α → ℂ),
            term r (∑ x ∈ S, F x) = ∑ x ∈ S, term r (F x) := fun r S F =>
          Finset.induction_on S (by simp [term]) fun x s hxs ih => by
            rw [Finset.sum_insert hxs, hterm_add, ih, Finset.sum_insert hxs]
        have hcf : ∀ (r : ℕ × Vec) (S : Finset (ℕ × Vec)) (F : ℕ × Vec → Amb),
            (∑ x ∈ S, F x).coeff r = ∑ x ∈ S, (F x).coeff r := fun r S F =>
          Finset.induction_on S rfl fun x s hxs ih => by
            rw [Finset.sum_insert hxs, Finset.sum_insert hxs, ← ih]; rfl
        have hlhs : ∑ r ∈ T, term r ((a * b).1.coeff r) =
            ∑ p ∈ a.1.coeff.support, ∑ q ∈ b.1.coeff.support,
              term (p + q) (a.1.coeff p * b.1.coeff q) := by
          simp_rw [hmul_ab, hcf, hterm_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q hq => ?_
          open scoped Pointwise in
          rw [Finset.sum_eq_single (p + q)
            (fun r _ hne => by
              change term r ((Finsupp.single (p + q) _) r) = 0
              rw [Finsupp.single_apply, if_neg (Ne.symm hne)]; simp [term])
            (fun h => absurd (Finset.add_mem_add hp hq) h)]
          change term (p + q) ((Finsupp.single (p + q) _) (p + q)) = _; simp
        rw [hlhs]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hpA := polyAlg_LP_ineq hp jA; have hpB := polyAlg_LP_ineq hp jB
        have hqA := polyAlg_LP_ineq hq jA; have hqB := polyAlg_LP_ineq hq jB
        have hface_iff : onFace (p + q) ↔ onFace p ∧ onFace q := by
          change (dot (p.2 + q.2) (ray jA) = ((p.1 + q.1 : ℕ) : ℤ) * gP jA ∧
            dot (p.2 + q.2) (ray jB) = ((p.1 + q.1 : ℕ) : ℤ) * gP jB) ↔ _
          dsimp [onFace]; rw [dot_add_left, dot_add_left, add_mul, add_mul]
          constructor <;> intro h <;> omega
        by_cases hfpq : onFace (p + q)
        · obtain ⟨hfp, hfq⟩ := hface_iff.mp hfpq
          obtain ⟨hkp0, hkp1⟩ := hk_bounds p (polyAlg_LP_ineq hp) hfp.1 hfp.2
          obtain ⟨hkq0, hkq1⟩ := hk_bounds q (polyAlg_LP_ineq hq) hfq.1 hfq.2
          simp only [term, if_pos hfpq, if_pos hfp, if_pos hfq, hk_add,
            Int.toNat_add hkp0 hkq0, map_mul]
          have hsub : (p + q).1 - ((kFn p).toNat + (kFn q).toNat) =
              (p.1 - (kFn p).toNat) + (q.1 - (kFn q).toNat) := by
            change p.1 + q.1 - _ = _; omega
          rw [hsub, pow_add, pow_add]; ring
        · rw [show term (p + q) _ = 0 from if_neg hfpq]
          by_cases hfp : onFace p
          · have hfq : ¬ onFace q := fun h => hfpq (hface_iff.mpr ⟨hfp, h⟩)
            simp [term, hfq]
          · simp [term, hfp] }
  let πg : PolyGr LP →+*ᵍ P1Gr :=
    { π with
      map_mem := fun {d} a ha => by
        change π a ∈ P1Gr d
        dsimp [π]
        refine Submodule.sum_mem _ fun p hp => ?_
        have hpd : p.1 = d := ha p hp
        by_cases hf : onFace p
        · obtain ⟨hk0, hk1⟩ := hk_bounds p (polyAlg_LP_ineq hp) hf.1 hf.2
          simp only [term, if_pos hf]
          have hdeg : (p.1 - (kFn p).toNat) + (kFn p).toNat = d := by omega
          have h1 : MvPolynomial.C (a.1.coeff p) * MvPolynomial.X (0 : Fin 2) ^ (p.1 - (kFn p).toNat) *
              MvPolynomial.X 1 ^ (kFn p).toNat ∈ P1Gr ((p.1 - (kFn p).toNat) + (kFn p).toNat) := by
            rw [mul_assoc]
            have h0h : (MvPolynomial.X (0 : Fin 2) ^ (p.1 - (kFn p).toNat) :
                MvPolynomial (Fin 2) ℂ).IsHomogeneous (p.1 - (kFn p).toNat) := by
              have h := MvPolynomial.IsHomogeneous.pow
                (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 2)) (p.1 - (kFn p).toNat)
              rwa [one_mul] at h
            have h1h : (MvPolynomial.X (1 : Fin 2) ^ (kFn p).toNat :
                MvPolynomial (Fin 2) ℂ).IsHomogeneous (kFn p).toNat := by
              have h := MvPolynomial.IsHomogeneous.pow
                (MvPolynomial.isHomogeneous_X ℂ (1 : Fin 2)) (kFn p).toNat
              rwa [one_mul] at h
            have hxy : MvPolynomial.X (0 : Fin 2) ^ (p.1 - (kFn p).toNat) *
                MvPolynomial.X (1 : Fin 2) ^ (kFn p).toNat ∈
                P1Gr ((p.1 - (kFn p).toNat) + (kFn p).toNat) := h0h.mul h1h
            have hsm := Submodule.smul_mem (P1Gr ((p.1 - (kFn p).toNat) + (kFn p).toNat))
              (a.1.coeff p) hxy
            rwa [Algebra.smul_def, MvPolynomial.algebraMap_eq] at hsm
          exact hdeg ▸ h1
        · simp [term, hf] }
  have hπ_gen : ∀ (m : Vec) (hm : m ∈ LP),
      πg (polyGen m hm) =
        if dot m (ray jA) = gP jA ∧ dot m (ray jB) = gP jB then
          MvPolynomial.X 0 ^ (1 - (kFn (1, m)).toNat) * MvPolynomial.X 1 ^ (kFn (1, m)).toNat
        else 0 := fun m hm => by
    change ∑ p ∈ (AddMonoidAlgebra.single (1, m) (1 : ℂ) : Amb).coeff.support,
      term p ((AddMonoidAlgebra.single (1, m) (1 : ℂ) : Amb).coeff p) = _
    have hsup : (AddMonoidAlgebra.single (1, m) (1 : ℂ) : Amb).coeff.support = {(1, m)} :=
      hamb_supp (1, m) 1 one_ne_zero
    have hcf : (AddMonoidAlgebra.single (1, m) (1 : ℂ) : Amb).coeff (1, m) = 1 :=
      single_coeff_same (1, m) 1
    rw [hsup, Finset.sum_singleton, hcf]
    simp [term, onFace]
  have hπ_r₀ : πg (polyGen (mP r₀) (mP_mem r₀)) = MvPolynomial.X 0 := by
    rw [hπ_gen, if_pos ⟨hr₀.1, hr₀.2.1⟩, hr₀.2.2]; simp
  have hπ_r₁ : πg (polyGen (mP r₁) (mP_mem r₁)) = MvPolynomial.X 1 := by
    rw [hπ_gen, if_pos ⟨hr₁.1, hr₁.2.1⟩, hr₁.2.2]; simp
  have hπ_surj : Function.Surjective πg.toRingHom := fun P =>
    MvPolynomial.induction_on (motive := fun Q => ∃ a : PolyAlg LP, πg a = Q) P
      (fun c => ⟨algebraMap ℂ (PolyAlg LP) c, by
        by_cases hc : c = 0
        · subst hc; simp
        · change ∑ p ∈ (AddMonoidAlgebra.single (0, 0) c : Amb).coeff.support,
            term p ((AddMonoidAlgebra.single (0, 0) c : Amb).coeff p) = MvPolynomial.C c
          rw [hamb_supp (0, 0) c hc, Finset.sum_singleton, single_coeff_same (0, 0) c]
          have hf : onFace (0, 0) := by simp [onFace, dot]
          simp [term, hf, hk_zero]⟩)
      (fun f g ⟨af, hf⟩ ⟨ag, hg⟩ => ⟨af + ag, by rw [map_add, hf, hg]⟩)
      (fun f i ⟨af, hf⟩ => ⟨af * polyGen (mP (if i = 0 then r₀ else r₁)) (mP_mem _), by
        rw [map_mul, hf]; fin_cases i <;> simp [hπ_r₀, hπ_r₁]⟩)
  have hπ_hsurj : ∀ (d : ℕ), ∀ b ∈ P1Gr d, ∃ a ∈ PolyGr LP d, πg a = b := fun d b hb => by
    obtain ⟨a, rfl⟩ := hπ_surj b
    refine ⟨(DirectSum.decompose (PolyGr LP) a d : PolyAlg LP), Subtype.prop _, ?_⟩
    have hsum : a = ∑ k ∈ (DirectSum.decompose (PolyGr LP) a).support,
        (DirectSum.decompose (PolyGr LP) a k : PolyAlg LP) :=
      (DirectSum.sum_support_decompose (PolyGr LP) a).symm
    have hmap_sum : πg a = ∑ k ∈ (DirectSum.decompose (PolyGr LP) a).support,
        πg (DirectSum.decompose (PolyGr LP) a k : PolyAlg LP) := by
      conv_lhs => rw [hsum]; rw [map_sum]
    have hdec_b : (DirectSum.decompose P1Gr (πg.toRingHom a) d : MvPolynomial (Fin 2) ℂ) =
        πg.toRingHom a :=
      DirectSum.decompose_of_mem_same P1Gr hb
    change πg.toRingHom _ = πg.toRingHom a
    rw [← hdec_b]
    have hmap_sum' : πg.toRingHom a = ∑ k ∈ (DirectSum.decompose (PolyGr LP) a).support,
        πg (DirectSum.decompose (PolyGr LP) a k : PolyAlg LP) := hmap_sum
    have hdec_sum : ∀ (S : Finset ℕ) (F : ℕ → MvPolynomial (Fin 2) ℂ),
        DirectSum.decompose P1Gr (∑ k ∈ S, F k) =
          ∑ k ∈ S, DirectSum.decompose P1Gr (F k) :=
      fun S F => Finset.induction_on S (DirectSum.decompose_zero P1Gr)
        fun i t hit ih => by
          rw [Finset.sum_insert hit, Finset.sum_insert hit, DirectSum.decompose_add, ih]
    rw [hmap_sum', hdec_sum]
    have hcoe : ∀ (S : Finset ℕ) (F : ℕ → DirectSum ℕ fun i => P1Gr i),
        ((∑ k ∈ S, F k) d : MvPolynomial (Fin 2) ℂ) =
          ∑ k ∈ S, (F k d : MvPolynomial (Fin 2) ℂ) :=
      fun S F => Finset.induction_on S rfl fun i t hit ih => by
        rw [Finset.sum_insert hit, Finset.sum_insert hit, ← ih]; rfl
    rw [hcoe]
    by_cases hd : d ∈ (DirectSum.decompose (PolyGr LP) a).support
    · refine Eq.symm ((Finset.sum_eq_single d
        (fun k _ hne => DirectSum.decompose_of_mem_ne P1Gr
          (πg.map_mem (DirectSum.decompose (PolyGr LP) a k).2) hne)
        (fun h => absurd hd h)).trans
        (DirectSum.decompose_of_mem_same P1Gr
          (πg.map_mem (DirectSum.decompose (PolyGr LP) a d).2)))
    · have h0 : (DirectSum.decompose (PolyGr LP) a d : PolyAlg LP) = 0 := by
        rw [DFinsupp.notMem_support_iff.mp hd]; rfl
      rw [h0, map_zero]
      exact Eq.symm (Finset.sum_eq_zero fun k hk =>
        DirectSum.decompose_of_mem_ne P1Gr
          (πg.map_mem (DirectSum.decompose (PolyGr LP) a k).2)
          (fun h : k = d => hd (h ▸ hk)))
  have hirr := irrelevant_le_map_of_surj πg hπ_hsurj
  let ι : P1 ⟶ XPScheme := Proj.map πg hirr
  have hci : IsClosedImmersion ι := isClosedImmersion_proj_map πg hπ_hsurj hirr
  have hι_mem : ∀ (y : P1) (a : PolyAlg LP),
      a ∈ (ι y).asHomogeneousIdeal.toIdeal ↔ πg a ∈ y.asHomogeneousIdeal.toIdeal :=
    fun _ _ => Iff.rfl
  have hι_p₀ : ∀ y : P1, fMor (ι y) = p₀ := fun y => by
    rw [fMor_eq_p₀_iff]; intro j hmem
    have hnm : polyGen (mP ⟨j.1 + 6, by omega⟩) (mP_mem _) ∉ (ι y).asHomogeneousIdeal.toIdeal := hmem
    rw [hι_mem, hπ_gen, if_neg (houter_not j)] at hnm
    exact hnm (Ideal.zero_mem _)
  refine ⟨ι, hci, hι_p₀, fun t => ?_, ?_⟩
  · -- Compute `ι (p1Point 1 t _)` on `UX r₀`:
    let y := p1Point 1 t (Or.inl one_ne_zero)
    have hιy : ι y ∈ UX r₀ := by
      change polyGen (mP r₀) (mP_mem r₀) ∉ (ι y).asHomogeneousIdeal.toIdeal
      rw [hι_mem, hπ_r₀]
      intro hm
      have : p1Eval 1 t (MvPolynomial.X 0) = 0 := hm
      have hc := congrArg (fun q : Polynomial ℂ => q.coeff 1) this
      simp [p1Eval] at hc
    let c : Fin 3 → ℂ := fun i => if i = t₀ then t else 0
    suffices hq : (uxIso r₀).hom ⟨ι y, hιy⟩ = conePt r₀ c by
      have : (⟨ι y, hιy⟩ : (UX r₀ : Scheme)) = (uxIso r₀).inv (conePt r₀ c) := by
        rw [← hq]
        exact (congrFun (congrArg (fun g => (g.base : _ → _)) (uxIso r₀).hom_inv_id) _).symm
      exact congrArg Subtype.val this
    -- Both ideals in `ConeAlg (tauSet r₀)` are kernels of ring homs `ConeAlg (tauSet r₀) →+* ℂ`
    -- (namely `(eval c).comp (conePhi r₀)`, which is surjective hence has maximal kernel!),
    -- so it suffices to check `ker ((eval c).comp (conePhi r₀)) ≤ ((uxIso r₀).hom ⟨ι y, hιy⟩).asIdeal`!
    let evC : ConeAlg (tauSet r₀) →+* ℂ := (MvPolynomial.eval c).comp (conePhi r₀)
    have hevC_surj : Function.Surjective evC := fun z =>
      ⟨algebraMap ℂ _ z, by
        by_cases hz : z = 0
        · subst hz; simp
        · change MvPolynomial.eval c (conePhi r₀ (algebraMap ℂ _ z)) = z
          dsimp [conePhi]
          change MvPolynomial.eval c
            (∑ w ∈ (AddMonoidAlgebra.single (0 : Vec) z : Laur).coeff.support, _) = z
          rw [laur_support_single_ne_zero 0 hz, Finset.sum_singleton]
          have h0 : coneExp r₀ 0 = 0 := by ext s; simp [coneExp_apply, dot]
          rw [h0]; simp⟩
    have hmax : (RingHom.ker evC).IsMaximal := RingHom.ker_isMaximal_of_surjective evC hevC_surj
    let qy := (uxIso r₀).hom ⟨ι y, hιy⟩
    have hmem_qy : ∀ z : ConeAlg (tauSet r₀),
        z ∈ qy.asIdeal ↔ ∀ (n : ℕ) (a : PolyAlg LP) (ha : a ∈ PolyGr LP (n • 1)),
          (uxRingEquiv r₀).symm z = Away.mk (PolyGr LP) (polyGen_mem (mP r₀) (mP_mem r₀)) n a ha →
          p1Eval 1 t (πg a) = 0 := by
      intro z
      let pA := (Proj.basicOpenIsoSpec (PolyGr LP) (polyGen (mP r₀) (mP_mem r₀))
        (polyGen_mem _ _) Nat.one_pos).hom ⟨ι y, hιy⟩
      have hpA_mem : ∀ w : Away (PolyGr LP) (polyGen (mP r₀) (mP_mem r₀)),
          w ∈ pA.asIdeal ↔ ∀ (n : ℕ) (a : PolyAlg LP) (ha : a ∈ PolyGr LP (n • 1)),
            w = Away.mk (PolyGr LP) (polyGen_mem (mP r₀) (mP_mem r₀)) n a ha →
            a ∈ (ι y).asHomogeneousIdeal.toIdeal := by
        intro w
        -- Use `Proj.awayι_preimage_basicOpen`! For any `a ∈ PolyGr LP (n • 1)` (`n ≥ 1`):
        -- `Away.mk n a ∈ pA.asIdeal ↔ ι y ∉ Proj.basicOpen a ↔ a ∈ (ι y).asHomogeneousIdeal`!
        refine ⟨fun hw n a ha hwa => ?_, fun hall => ?_⟩
        · subst hwa
          have hι_eq : ι y = Proj.awayι (PolyGr LP) (polyGen (mP r₀) (mP_mem r₀))
              (polyGen_mem _ _) Nat.one_pos pA := by
            let eB := Proj.basicOpenIsoSpec (PolyGr LP) (polyGen (mP r₀) (mP_mem r₀))
              (polyGen_mem _ _) Nat.one_pos
            exact (congrArg Subtype.val
              (congrFun (congrArg (fun g => (g.base : _ → _)) eB.hom_inv_id) ⟨ι y, hιy⟩)).symm
          have hisLoc : ∀ (k : ℕ) (b : PolyAlg LP) (hb : b ∈ PolyGr LP k)
              (hbk : b ∈ PolyGr LP (k • 1)),
              Away.mk (PolyGr LP) (polyGen_mem (mP r₀) (mP_mem r₀)) k b hbk =
                HomogeneousLocalization.Away.isLocalizationElem
                  (polyGen_mem (mP r₀) (mP_mem r₀)) hb := fun k b hb hbk => by
            rw [HomogeneousLocalization.ext_iff_val, Away.val_mk]
            change Localization.mk b _ = Localization.mk (b ^ 1) _; simp only [pow_one]
          by_cases hn : n = 0
          · subst hn
            have hm1 : Away.mk (PolyGr LP) (polyGen_mem (mP r₀) (mP_mem r₀)) 1
                (a * polyGen (mP r₀) (mP_mem r₀))
                (by simpa using SetLike.GradedMul.mul_mem ha (polyGen_mem (mP r₀) (mP_mem r₀)))
                ∈ pA.asIdeal := by
              convert hw using 1
              rw [HomogeneousLocalization.ext_iff_val, Away.val_mk, Away.val_mk,
                Localization.mk_eq_mk_iff, Localization.r_iff_exists]
              exact ⟨1, by dsimp; ring⟩
            have hb1 : a * polyGen (mP r₀) (mP_mem r₀) ∈ PolyGr LP 1 := by
              simpa using SetLike.GradedMul.mul_mem ha (polyGen_mem (mP r₀) (mP_mem r₀))
            rw [hisLoc 1 _ hb1 _] at hm1
            have hpre := SetLike.ext_iff.mp
              (Proj.awayι_preimage_basicOpen (PolyGr LP) (polyGen_mem (mP r₀) (mP_mem r₀))
                Nat.one_pos hb1 Nat.one_pos) pA
            have hnb := mt hpre.mp (not_not.mpr hm1)
            have hmem_prod : a * polyGen (mP r₀) (mP_mem r₀) ∈ (ι y).asHomogeneousIdeal.toIdeal :=
              not_not.mp fun hnm => hnb (by
                change Proj.awayι (PolyGr LP) (polyGen (mP r₀) (mP_mem r₀))
                  (polyGen_mem _ _) Nat.one_pos pA ∈
                  Proj.basicOpen (PolyGr LP) (a * polyGen (mP r₀) (mP_mem r₀))
                rw [← hι_eq]; exact hnm)
            exact ((ι y).isPrime.mem_or_mem hmem_prod).resolve_right hιy
          · have hbn : a ∈ PolyGr LP n := by simpa using ha
            rw [hisLoc n a hbn ha] at hw
            have hpre := SetLike.ext_iff.mp
              (Proj.awayι_preimage_basicOpen (PolyGr LP) (polyGen_mem (mP r₀) (mP_mem r₀))
                Nat.one_pos hbn (Nat.pos_of_ne_zero hn)) pA
            have hnb := mt hpre.mp (not_not.mpr hw)
            exact not_not.mp fun hnm => hnb (by
              change Proj.awayι (PolyGr LP) (polyGen (mP r₀) (mP_mem r₀))
                (polyGen_mem _ _) Nat.one_pos pA ∈ Proj.basicOpen (PolyGr LP) a
              rw [← hι_eq]; exact hnm)
        · obtain ⟨n, a, ha, hwa⟩ :=
            Away.mk_surjective (PolyGr LP) (polyGen_mem (mP r₀) (mP_mem r₀)) w
          have ham := hall n a ha hwa.symm
          subst hwa
          have hι_eq : ι y = Proj.awayι (PolyGr LP) (polyGen (mP r₀) (mP_mem r₀))
              (polyGen_mem _ _) Nat.one_pos pA :=
            (congrArg Subtype.val (scheme_iso_inv_hom_apply
              (Proj.basicOpenIsoSpec (PolyGr LP) (polyGen (mP r₀) (mP_mem r₀))
                (polyGen_mem _ _) Nat.one_pos).symm ⟨ι y, hιy⟩)).symm
          have hbn1 : a * polyGen (mP r₀) (mP_mem r₀) ∈ PolyGr LP (n + 1) := by
            simpa [add_smul] using SetLike.GradedMul.mul_mem ha (polyGen_mem (mP r₀) (mP_mem r₀))
          have hm1 : HomogeneousLocalization.Away.isLocalizationElem
              (polyGen_mem (mP r₀) (mP_mem r₀)) hbn1 =
              Away.mk (PolyGr LP) (polyGen_mem (mP r₀) (mP_mem r₀)) n a ha := by
            rw [HomogeneousLocalization.ext_iff_val]
            have hvl : (HomogeneousLocalization.Away.isLocalizationElem
                (polyGen_mem (mP r₀) (mP_mem r₀)) hbn1).val =
                Localization.mk ((a * polyGen (mP r₀) (mP_mem r₀)) ^ 1)
                  (⟨polyGen (mP r₀) (mP_mem r₀) ^ (n + 1), n + 1, rfl⟩ :
                    Submonoid.powers (polyGen (mP r₀) (mP_mem r₀))) := rfl
            rw [hvl, Away.val_mk, pow_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
            exact ⟨(1 : Submonoid.powers (polyGen (mP r₀) (mP_mem r₀))),
              by dsimp; rw [pow_succ]; ring⟩
          rw [← hm1]
          have hpre := SetLike.ext_iff.mp
            (Proj.awayι_preimage_basicOpen (PolyGr LP) (polyGen_mem (mP r₀) (mP_mem r₀))
              Nat.one_pos hbn1 (Nat.succ_pos n)) pA
          by_contra hnm
          have hb : pA ∈ Proj.awayι (PolyGr LP) (polyGen (mP r₀) (mP_mem r₀))
              (polyGen_mem _ _) Nat.one_pos ⁻¹ᵁ
              Proj.basicOpen (PolyGr LP) (a * polyGen (mP r₀) (mP_mem r₀)) :=
            hpre.mpr (show pA ∈ PrimeSpectrum.basicOpen _ from hnm)
          have hnb : ι y ∈ Proj.basicOpen (PolyGr LP) (a * polyGen (mP r₀) (mP_mem r₀)) :=
            hι_eq.symm ▸ hb
          exact hnb (Ideal.mul_mem_right _ _ ham)
      exact hpA_mem ((uxRingEquiv r₀).symm z)
    have hstep_ev : ∀ z : ConeAlg (tauSet r₀), z ∈ qy.asIdeal ↔ evC z = 0 := by
      -- Prove the reverse `evC z = 0 → z ∈ qy.asIdeal` and conclude by maximality!
      suffices hle : RingHom.ker evC ≤ qy.asIdeal from
        SetLike.ext_iff.mp (hmax.eq_of_le qy.isPrime.ne_top hle).symm
      have hmon_val : ∀ (u : Vec) (hu : InDualCone (tauSet r₀) u),
          coneMon u hu - algebraMap ℂ _ (evC (coneMon u hu)) ∈ qy.asIdeal := fun u hu => by
        by_cases hline : ∃ k : ℕ, u = k • (mP r₁ - mP r₀)
        · rcases hline with ⟨k, rfl⟩
          have hev_k : evC (coneMon (k • (mP r₁ - mP r₀)) hu) = t ^ k := by
            change MvPolynomial.eval c (conePhi r₀ _) = t ^ k
            rw [conePhi_mon]
            have hns : ∀ s : Fin 3,
                (dot (k • (mP r₁ - mP r₀)) (ray (tau r₀ s))).toNat =
                  if s = t₀ then k else 0 := fun s => by
              have : ∀ m : ℕ, dot (m • (mP r₁ - mP r₀)) (ray (tau r₀ s)) =
                  (m : ℤ) * dot (mP r₁ - mP r₀) (ray (tau r₀ s)) := fun m => by
                induction m with
                | zero => simp [dot]
                | succ m ih => rw [succ_nsmul, dot_add_left, ih]; push_cast; ring
              rw [this, ht₀_step s]; by_cases hs : s = t₀ <;> simp [hs]
            rw [hns 0, hns 1, hns 2]
            fin_cases t₀ <;> simp [c]
          rw [hev_k]
          let a : PolyAlg LP :=
            polyGen (mP r₁) (mP_mem r₁) ^ k -
              algebraMap ℂ _ (t ^ k) * polyGen (mP r₀) (mP_mem r₀) ^ k
          have ha : a ∈ PolyGr LP (k • 1) := by
            refine Submodule.sub_mem _ (SetLike.pow_mem_graded k (polyGen_mem _ _)) ?_
            rw [← Algebra.smul_def]
            exact Submodule.smul_mem _ _ (SetLike.pow_mem_graded k (polyGen_mem _ _))
          refine (hmem_qy _).mpr fun n a' ha' heq => ?_
          have hmk_eq : (uxRingEquiv r₀).symm
              (coneMon (k • (mP r₁ - mP r₀)) hu - algebraMap ℂ _ (t ^ k)) =
              Away.mk (PolyGr LP) (polyGen_mem (mP r₀) (mP_mem r₀)) k a ha := by
            apply awayToLaur_injective (mP r₀) (mP_mem r₀)
            rw [uxRingEquiv_symm_laur r₀
              (coneMon (k • (mP r₁ - mP r₀)) hu - algebraMap ℂ _ (t ^ k)), awayToLaur_mk]
            change AddMonoidAlgebra.single (k • (mP r₁ - mP r₀)) 1 - AddMonoidAlgebra.single 0 (t ^ k) =
              ambShift (mP r₀) k ((polyGen (mP r₁) (mP_mem r₁) ^ k).1 -
                AddMonoidAlgebra.single (0, 0) (t ^ k) * (polyGen (mP r₀) (mP_mem r₀) ^ k).1)
            rw [polyGen_pow_val, polyGen_pow_val, AddMonoidAlgebra.single_mul_single,
              show ((0, 0) : ℕ × Vec) + (k, k • mP r₀) = (k, k • mP r₀) from zero_add _, mul_one,
              sub_eq_add_neg (AddMonoidAlgebra.single (k, k • mP r₁) (1 : ℂ)),
              ambShift_add, ambShift_single, ← AddMonoidAlgebra.single_neg, ambShift_single,
              sub_self, AddMonoidAlgebra.single_neg, ← sub_eq_add_neg, smul_sub]
          have hpa : p1Eval 1 t (πg a) = 0 := by
            have hπc : πg (algebraMap ℂ (PolyAlg LP) (t ^ k)) = MvPolynomial.C (t ^ k) := by
              by_cases hz : t ^ k = 0
              · rw [hz, map_zero, map_zero, map_zero]
              · change ∑ p ∈ (AddMonoidAlgebra.single (0, 0) (t ^ k) : Amb).coeff.support,
                  term p ((AddMonoidAlgebra.single (0, 0) (t ^ k) : Amb).coeff p) = _
                rw [hamb_supp (0, 0) (t ^ k) hz, Finset.sum_singleton, single_coeff_same (0, 0) (t ^ k)]
                have hf : onFace (0, 0) := by simp [onFace, dot]
                simp [term, hf, hk_zero]
            have hπa : πg a = MvPolynomial.X 1 ^ k - MvPolynomial.C (t ^ k) * MvPolynomial.X 0 ^ k := by
              rw [map_sub πg, map_pow πg, map_mul πg, map_pow πg, hπ_r₁, hπ_r₀, hπc]
            rw [hπa, map_sub, map_pow, map_mul, map_pow, map_pow]
            have he1 : p1Eval 1 t (MvPolynomial.X 1) = Polynomial.C t * Polynomial.X := by simp [p1Eval]
            have he0 : p1Eval 1 t (MvPolynomial.X 0) = Polynomial.X := by simp [p1Eval]
            have hec : p1Eval 1 t (MvPolynomial.C t) = Polynomial.C t := by simp [p1Eval]
            rw [he1, hec, show p1Eval 1 t (MvPolynomial.X 0 ^ k) =
              (p1Eval 1 t (MvPolynomial.X 0)) ^ k from map_pow _ _ _, he0, mul_pow, sub_self]
          have hv := congrArg HomogeneousLocalization.val (hmk_eq.symm.trans heq)
          rw [Away.val_mk, Away.val_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hv
          rcases hv with ⟨⟨_, m, rfl⟩, hm⟩
          have hmul_eq : πg (polyGen (mP r₀) (mP_mem r₀)) ^ (m + k) * πg a' =
              πg (polyGen (mP r₀) (mP_mem r₀)) ^ (m + n) * πg a := by
            have hpm := congrArg πg hm
            simp only [map_mul πg, map_pow πg] at hpm
            rw [pow_add, pow_add]; linear_combination -hpm
          have hev := congrArg (p1Eval 1 t) hmul_eq
          rw [map_mul, map_mul, map_pow, hpa, mul_zero, hπ_r₀] at hev
          have hX0 : p1Eval 1 t (MvPolynomial.X 0) ≠ 0 := by
            simp [p1Eval, Polynomial.X_ne_zero]
          exact (mul_eq_zero.mp hev).resolve_left (pow_ne_zero _ hX0)
        · -- `u ∉ ℕ • (mP r₁ - mP r₀)`: some `t' ≠ t₀` has `dot u (ray (tau r₀ t')) > 0`,
          -- so `evC (coneMon u hu) = 0` AND `coneMon u hu ∈ qy.asIdeal`!
          have hnall := mt (ht₀_uni u hu).mpr hline
          push Not at hnall
          rcases hnall with ⟨t', ht'ne, ht'nz⟩
          have ht'pos : 0 < dot u (ray (tau r₀ t')) := by
            have := hu (ray (tau r₀ t')) (by fin_cases t' <;> simp [tauSet]); omega
          have hev0 : evC (coneMon u hu) = 0 := by
            change MvPolynomial.eval c (conePhi r₀ (coneMon u hu)) = 0
            rw [conePhi_mon, map_mul, map_mul, map_pow, map_pow, map_pow,
              MvPolynomial.eval_X, MvPolynomial.eval_X, MvPolynomial.eval_X]
            have hpos_nat : (dot u (ray (tau r₀ t'))).toNat ≠ 0 := by omega
            have hct' : c t' = 0 := if_neg ht'ne
            fin_cases t'
            · have hp0 : (dot u (ray (tau r₀ 0))).toNat ≠ 0 := hpos_nat
              rw [show c 0 = 0 from hct', zero_pow hp0, zero_mul, zero_mul]
            · have hp1 : (dot u (ray (tau r₀ 1))).toNat ≠ 0 := hpos_nat
              rw [show c 1 = 0 from hct', zero_pow hp1, mul_zero, zero_mul]
            · have hp2 : (dot u (ray (tau r₀ 2))).toNat ≠ 0 := hpos_nat
              rw [show c 2 = 0 from hct', zero_pow hp2, mul_zero]
          rw [hev0, map_zero, sub_zero]
          obtain ⟨k, fn, hfn, hufn⟩ := mP_gen r₀ u hu
          have hex_i : ∃ i : Fin k, ¬ onFace (1, mP r₀ + fn i) := by
            by_contra hall; push Not at hall
            have hsum_pos : 0 < dot (∑ i : Fin k, fn i) (ray (tau r₀ t')) := hufn ▸ ht'pos
            have hzero : ∀ i : Fin k, dot (fn i) (ray (tau r₀ t')) = 0 := fun i => by
              obtain ⟨hiA, hiB⟩ := hall i
              simp only [one_mul, Nat.cast_one] at hiA hiB
              have hA0 : dot (fn i) (ray jA) = 0 := by rw [dot_add_left, hr₀.1] at hiA; omega
              have hB0 : dot (fn i) (ray jB) = 0 := by rw [dot_add_left, hr₀.2.1] at hiB; omega
              rcases htau_AB t' ht'ne with h | h <;> rw [h] <;> [exact hA0; exact hB0]
            have hsz : ∀ T : Finset (Fin k), dot (∑ i ∈ T, fn i) (ray (tau r₀ t')) = 0 := fun T =>
              Finset.induction_on T (by simp [dot]) fun i s his ih => by
                rw [Finset.sum_insert his, dot_add_left, hzero i, ih, add_zero]
            rw [hsz Finset.univ] at hsum_pos; omega
          rcases hex_i with ⟨i₀, hi₀⟩
          let a : PolyAlg LP := ∏ i : Fin k, polyGen (mP r₀ + fn i) (hfn i)
          have ha : a ∈ PolyGr LP (k • 1) := by
            have : ∀ T : Finset (Fin k),
                (∏ i ∈ T, polyGen (mP r₀ + fn i) (hfn i)) ∈ PolyGr LP (T.card • 1) := fun T =>
              Finset.induction_on T (by simpa using SetLike.GradedOne.one_mem) fun i s his ih => by
                rw [Finset.prod_insert his, Finset.card_insert_of_notMem his, add_comm s.card 1,
                  add_smul, one_smul]
                exact SetLike.GradedMul.mul_mem (polyGen_mem _ _) ih
            simpa using this Finset.univ
          have hmk_u : (uxRingEquiv r₀).symm (coneMon u hu) =
              Away.mk (PolyGr LP) (polyGen_mem (mP r₀) (mP_mem r₀)) k a ha := by
            apply awayToLaur_injective (mP r₀) (mP_mem r₀)
            have hl : awayToLaur (mP r₀) (mP_mem r₀) ((uxRingEquiv r₀).symm (coneMon u hu)) =
                AddMonoidAlgebra.single u 1 := by
              exact uxRingEquiv_symm_laur r₀ (coneMon u hu)
            rw [hl, awayToLaur_mk]
            have hpr : ∀ T : Finset (Fin k),
                (∏ i ∈ T, polyGen (mP r₀ + fn i) (hfn i)).1 =
                  AddMonoidAlgebra.single (T.card, T.card • mP r₀ + ∑ i ∈ T, fn i) 1 := fun T =>
              Finset.induction_on T (by simp [AddMonoidAlgebra.one_def]; rfl) fun i s his ih => by
                rw [Finset.prod_insert his, Submonoid.coe_mul, ih,
                  Finset.card_insert_of_notMem his, Finset.sum_insert his]
                change AddMonoidAlgebra.single (1, mP r₀ + fn i) 1 * _ = _
                rw [AddMonoidAlgebra.single_mul_single, one_mul]
                refine congrArg (fun p => AddMonoidAlgebra.single p (1 : ℂ))
                  (Prod.ext (add_comm 1 s.card) ?_)
                change mP r₀ + fn i + (s.card • mP r₀ + ∑ i ∈ s, fn i) = _
                rw [add_comm s.card 1, add_smul, one_smul]; abel_nf
            change _ = ambShift (mP r₀) k (∏ i : Fin k, polyGen (mP r₀ + fn i) (hfn i)).1
            rw [hpr Finset.univ, Finset.card_univ, Fintype.card_fin, ambShift_single,
              add_sub_cancel_left, hufn]
          have hπa : πg a = 0 := by
            change π (∏ i : Fin k, polyGen (mP r₀ + fn i) (hfn i)) = 0
            rw [map_prod]
            refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
            change πg (polyGen (mP r₀ + fn i₀) (hfn i₀)) = 0
            rw [hπ_gen, if_neg (by simpa [onFace] using hi₀)]
          refine (hmem_qy _).mpr fun n a' ha' heq => ?_
          have hv := congrArg HomogeneousLocalization.val (hmk_u.symm.trans heq)
          rw [Away.val_mk, Away.val_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hv
          rcases hv with ⟨⟨_, m, rfl⟩, hm⟩
          have hmul_eq : πg (polyGen (mP r₀) (mP_mem r₀)) ^ (m + k) * πg a' =
              πg (polyGen (mP r₀) (mP_mem r₀)) ^ (m + n) * πg a := by
            have := congrArg π hm
            simp only [map_mul, map_pow] at this
            change πg _ ^ m * (πg _ ^ n * πg a) = πg _ ^ m * (πg _ ^ k * πg a') at this
            rw [pow_add, pow_add]; linear_combination -this
          rw [hπa, mul_zero, hπ_r₀] at hmul_eq
          have hev := congrArg (p1Eval 1 t) hmul_eq
          rw [map_mul, map_pow, map_zero] at hev
          exact (mul_eq_zero.mp hev).resolve_left
            (pow_ne_zero _ (by simp [p1Eval, Polynomial.X_ne_zero]))
      intro z hz
      have hze : evC z = 0 := hz
      have hdec : z = ∑ u ∈ z.1.coeff.support.attach,
          algebraMap ℂ (ConeAlg (tauSet r₀)) (z.1.coeff u.1) *
            (coneMon u.1 (z.2 u.1 u.2) - algebraMap ℂ _ (evC (coneMon u.1 (z.2 u.1 u.2)))) := by
        have hsum_z : z = ∑ u ∈ z.1.coeff.support.attach,
            algebraMap ℂ (ConeAlg (tauSet r₀)) (z.1.coeff u.1) * coneMon u.1 (z.2 u.1 u.2) := by
          apply Subtype.ext
          have hv : ∀ T : Finset {u // u ∈ z.1.coeff.support},
              (∑ u ∈ T, algebraMap ℂ (ConeAlg (tauSet r₀)) (z.1.coeff u.1) *
                coneMon u.1 (z.2 u.1 u.2)).1 =
                ∑ u ∈ T, AddMonoidAlgebra.single u.1 (z.1.coeff u.1) := fun T =>
            Finset.induction_on T (by simp only [Finset.sum_empty, ZeroMemClass.coe_zero])
              fun u s hus ih => by
              rw [Finset.sum_insert hus, Finset.sum_insert hus, Subalgebra.coe_add, ih]; congr 1
              change AddMonoidAlgebra.single 0 _ * AddMonoidAlgebra.single u.1 1 = _
              rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]; rfl
          rw [hv, Finset.sum_attach z.1.coeff.support
            (fun u => AddMonoidAlgebra.single u (z.1.coeff u))]
          exact laur_as_sum z.1
        have hev_c : ∀ c₀ : ℂ, evC (algebraMap ℂ _ c₀) = c₀ := fun c₀ => by
          by_cases hc₀ : c₀ = 0
          · subst hc₀; simp
          · change MvPolynomial.eval c (conePhi r₀ (algebraMap ℂ _ c₀)) = c₀
            dsimp [conePhi]
            change MvPolynomial.eval c (∑ w ∈ (AddMonoidAlgebra.single (0 : Vec) c₀ : Laur).coeff.support, _) = c₀
            rw [laur_support_single_ne_zero 0 hc₀, Finset.sum_singleton]
            have h0 : coneExp r₀ 0 = 0 := by ext s; simp [coneExp_apply, dot]
            rw [h0]; simp
        have hsum0 : ∑ u ∈ z.1.coeff.support.attach,
            z.1.coeff u.1 * evC (coneMon u.1 (z.2 u.1 u.2)) = 0 := by
          have := congrArg evC hsum_z
          rw [hze, map_sum] at this
          simpa [map_mul, hev_c] using this.symm
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← hsum_z, ← map_mul, ← map_sum, hsum0,
          map_zero, sub_zero]
      rw [hdec]
      exact qy.asIdeal.sum_mem fun ⟨u, hu⟩ _ => Ideal.mul_mem_left _ _ (hmon_val u (z.2 u hu))
    exact PrimeSpectrum.ext (SetLike.ext hstep_ev)
  · -- Compute `ι (p1Point 0 1 _)` = `chartOpenEmb r₁ (conePt r₁ 0)`:
    let y := p1Point 0 1 (Or.inr one_ne_zero)
    have hιy : ι y ∈ UX r₁ := by
      change polyGen (mP r₁) (mP_mem r₁) ∉ (ι y).asHomogeneousIdeal.toIdeal
      rw [hι_mem, hπ_r₁]; intro hm
      have : p1Eval 0 1 (MvPolynomial.X 1) = 0 := hm
      have hc := congrArg (fun q : Polynomial ℂ => q.coeff 1) this
      simp [p1Eval] at hc
    suffices hq : (uxIso r₁).hom ⟨ι y, hιy⟩ = conePt r₁ 0 by
      have : (⟨ι y, hιy⟩ : (UX r₁ : Scheme)) = (uxIso r₁).inv (conePt r₁ 0) := by
        rw [← hq]
        exact (congrFun (congrArg (fun g => (g.base : _ → _)) (uxIso r₁).hom_inv_id) _).symm
      exact congrArg Subtype.val this
    let ev0 : ConeAlg (tauSet r₁) →+* ℂ := (MvPolynomial.eval 0).comp (conePhi r₁)
    have hev0_surj : Function.Surjective ev0 := fun z =>
      ⟨algebraMap ℂ _ z, by
        by_cases hz : z = 0
        · subst hz; simp
        · change MvPolynomial.eval 0 (conePhi r₁ (algebraMap ℂ _ z)) = z
          dsimp [conePhi]
          change MvPolynomial.eval 0 (∑ w ∈ (AddMonoidAlgebra.single (0 : Vec) z : Laur).coeff.support, _) = z
          rw [laur_support_single_ne_zero 0 hz, Finset.sum_singleton]
          have h0 : coneExp r₁ 0 = 0 := by ext s; simp [coneExp_apply, dot]
          rw [h0]; simp⟩
    have hmax : (RingHom.ker ev0).IsMaximal := RingHom.ker_isMaximal_of_surjective ev0 hev0_surj
    let qy := (uxIso r₁).hom ⟨ι y, hιy⟩
    suffices hle : RingHom.ker ev0 ≤ qy.asIdeal from
      PrimeSpectrum.ext (hmax.eq_of_le qy.isPrime.ne_top hle).symm
    have hmon0 : ∀ (u : Vec) (hu : InDualCone (tauSet r₁) u), u ≠ 0 → coneMon u hu ∈ qy.asIdeal := by
      intro u hu hu0
      obtain ⟨k, fn, hfn, hufn⟩ := mP_gen r₁ u hu
      have hex_i : ∃ i : Fin k, fn i ≠ 0 := by
        by_contra h0; push Not at h0
        exact hu0 (hufn.trans (Finset.sum_eq_zero fun i _ => h0 i))
      rcases hex_i with ⟨i₀, hi₀⟩
      let a : PolyAlg LP := ∏ i : Fin k, polyGen (mP r₁ + fn i) (hfn i)
      have ha : a ∈ PolyGr LP (k • 1) := by
        have : ∀ T : Finset (Fin k),
            (∏ i ∈ T, polyGen (mP r₁ + fn i) (hfn i)) ∈ PolyGr LP (T.card • 1) := fun T =>
          Finset.induction_on T (by simpa using SetLike.GradedOne.one_mem) fun i s his ih => by
            rw [Finset.prod_insert his, Finset.card_insert_of_notMem his, add_comm s.card 1,
              add_smul, one_smul]
            exact SetLike.GradedMul.mul_mem (polyGen_mem _ _) ih
        simpa using this Finset.univ
      have hmk_u : (uxRingEquiv r₁).symm (coneMon u hu) =
          Away.mk (PolyGr LP) (polyGen_mem (mP r₁) (mP_mem r₁)) k a ha := by
        apply awayToLaur_injective (mP r₁) (mP_mem r₁)
        have hl : awayToLaur (mP r₁) (mP_mem r₁) ((uxRingEquiv r₁).symm (coneMon u hu)) =
            AddMonoidAlgebra.single u 1 := by
          exact uxRingEquiv_symm_laur r₁ (coneMon u hu)
        rw [hl, awayToLaur_mk]
        have hpr : ∀ T : Finset (Fin k),
            (∏ i ∈ T, polyGen (mP r₁ + fn i) (hfn i)).1 =
              AddMonoidAlgebra.single (T.card, T.card • mP r₁ + ∑ i ∈ T, fn i) 1 := fun T =>
          Finset.induction_on T (by simp [AddMonoidAlgebra.one_def]; rfl) fun i s his ih => by
            rw [Finset.prod_insert his, Submonoid.coe_mul, ih,
              Finset.card_insert_of_notMem his, Finset.sum_insert his]
            change AddMonoidAlgebra.single (1, mP r₁ + fn i) 1 * _ = _
            rw [AddMonoidAlgebra.single_mul_single, one_mul]
            refine congrArg (fun p => AddMonoidAlgebra.single p (1 : ℂ))
              (Prod.ext (add_comm 1 s.card) ?_)
            change mP r₁ + fn i + (s.card • mP r₁ + ∑ i ∈ s, fn i) = _
            rw [add_comm s.card 1, add_smul, one_smul]; abel_nf
        change _ = ambShift (mP r₁) k (∏ i : Fin k, polyGen (mP r₁ + fn i) (hfn i)).1
        rw [hpr Finset.univ, Finset.card_univ, Fintype.card_fin, ambShift_single,
          add_sub_cancel_left, hufn]
      have hay : a ∈ (ι y).asHomogeneousIdeal.toIdeal := by
        change p1Eval 0 1 (π (∏ i : Fin k, polyGen (mP r₁ + fn i) (hfn i))) = 0
        rw [map_prod, map_prod]
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        change p1Eval 0 1 (πg (polyGen (mP r₁ + fn i₀) (hfn i₀))) = 0
        rw [hπ_gen]
        by_cases hf : dot (mP r₁ + fn i₀) (ray jA) = gP jA ∧ dot (mP r₁ + fn i₀) (ray jB) = gP jB
        · rw [if_pos hf]
          -- If `kFn (1, mP r₁ + fn i₀) = 0`, we get `X 0`, and `p1Eval 0 1 (X 0) = 0`!
          -- We only need `kFn (1, mP r₁ + fn i₀) ≠ 1` (since `m = mP r₁` is unique with `kFn = 1`)!
          have hk0 : (kFn (1, mP r₁ + fn i₀)).toNat = 0 := by
            obtain ⟨hge, hle⟩ := hk_bounds (1, mP r₁ + fn i₀)
              (fun j => by simpa using (mem_LP_iff _).mp (hfn i₀) j)
              (by simpa using hf.1) (by simpa using hf.2)
            by_contra hne0
            have hk1 : kFn (1, mP r₁ + fn i₀) = 1 := by omega
            have heq := huniq1 (mP r₁ + fn i₀) (hfn i₀) hf.1 hf.2 hk1
            exact hi₀ (add_left_cancel (heq.trans (add_zero _).symm))
          rw [hk0]; simp [p1Eval]
        · rw [if_neg hf, map_zero]
      -- From `a ∈ (ι y).asHomogeneousIdeal`, `Away.mk k a ∈ pA.asIdeal = qy`:
      change (uxRingEquiv r₁).symm (coneMon u hu) ∈
        ((Proj.basicOpenIsoSpec (PolyGr LP) (polyGen (mP r₁) (mP_mem r₁))
          (polyGen_mem _ _) Nat.one_pos).hom ⟨ι y, hιy⟩).asIdeal
      rw [hmk_u]
      have hkpos : 0 < k := Nat.pos_of_ne_zero fun hk0 => by subst hk0; exact Fin.elim0 i₀
      have hak : a ∈ PolyGr LP k := by simpa using ha
      have hisLoc : Away.mk (PolyGr LP) (polyGen_mem (mP r₁) (mP_mem r₁)) k a ha =
          HomogeneousLocalization.Away.isLocalizationElem
            (polyGen_mem (mP r₁) (mP_mem r₁)) hak := by
        rw [HomogeneousLocalization.ext_iff_val, Away.val_mk]
        change Localization.mk a _ = Localization.mk (a ^ 1) _; simp only [pow_one]
      rw [hisLoc]
      have hpre := SetLike.ext_iff.mp
        (Proj.awayι_preimage_basicOpen (PolyGr LP) (polyGen_mem (mP r₁) (mP_mem r₁))
          Nat.one_pos hak hkpos)
        ((Proj.basicOpenIsoSpec (PolyGr LP) (polyGen (mP r₁) (mP_mem r₁))
          (polyGen_mem _ _) Nat.one_pos).hom ⟨ι y, hιy⟩)
      by_contra hnm
      have hb := hpre.mpr (show _ ∈ PrimeSpectrum.basicOpen _ from hnm)
      have hι_eq : Proj.awayι (PolyGr LP) (polyGen (mP r₁) (mP_mem r₁))
          (polyGen_mem _ _) Nat.one_pos
          ((Proj.basicOpenIsoSpec (PolyGr LP) (polyGen (mP r₁) (mP_mem r₁))
            (polyGen_mem _ _) Nat.one_pos).hom ⟨ι y, hιy⟩) = ι y := by
        let eB := Proj.basicOpenIsoSpec (PolyGr LP) (polyGen (mP r₁) (mP_mem r₁))
          (polyGen_mem _ _) Nat.one_pos
        exact congrArg Subtype.val
          (congrFun (congrArg (fun g => (g.base : _ → _)) eB.hom_inv_id) ⟨ι y, hιy⟩)
      have hba : ι y ∈ Proj.basicOpen (PolyGr LP) a := hι_eq ▸ hb
      exact hba hay
    intro z hz
    have hze : ev0 z = 0 := hz
    have hz0 : z.1.coeff 0 = 0 := by
      change MvPolynomial.eval 0 (conePhi r₁ z) = 0 at hze
      dsimp [conePhi] at hze; rw [map_sum] at hze
      by_cases hm : (0 : Vec) ∈ z.1.coeff.support
      · rw [Finset.sum_eq_single 0
          (fun u hu hne => by
            have hexp : coneExp r₁ u ≠ 0 := fun h0 =>
              hne (coneExp_inj r₁ (z.2 u hu) (fun _ _ => by simp [dot])
                (h0.trans (by ext s; simp [coneExp_apply, dot])))
            obtain ⟨s, hs⟩ : ∃ s : Fin 3, coneExp r₁ u s ≠ 0 := by
              by_contra hall; push Not at hall; exact hexp (by ext s; exact hall s)
            rw [MvPolynomial.eval_monomial,
              Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => by simp),
              Finset.prod_eq_zero (Finset.mem_univ s) (by simp [zero_pow hs]), mul_zero])
          (fun h => absurd hm h)] at hze
        have h0 : coneExp r₁ 0 = 0 := by ext s; simp [coneExp_apply, dot]
        rw [h0] at hze; simpa using hze
      · exact Finsupp.notMem_support_iff.mp hm
    have hdec : z = ∑ u ∈ z.1.coeff.support.attach,
        algebraMap ℂ (ConeAlg (tauSet r₁)) (z.1.coeff u.1) * coneMon u.1 (z.2 u.1 u.2) := by
      apply Subtype.ext
      have hv : ∀ T : Finset {u // u ∈ z.1.coeff.support},
          (∑ u ∈ T, algebraMap ℂ (ConeAlg (tauSet r₁)) (z.1.coeff u.1) *
            coneMon u.1 (z.2 u.1 u.2)).1 =
            ∑ u ∈ T, AddMonoidAlgebra.single u.1 (z.1.coeff u.1) := fun T =>
        Finset.induction_on T (by simp only [Finset.sum_empty, ZeroMemClass.coe_zero])
          fun u s hus ih => by
          rw [Finset.sum_insert hus, Finset.sum_insert hus, Subalgebra.coe_add, ih]; congr 1
          change AddMonoidAlgebra.single 0 _ * AddMonoidAlgebra.single u.1 1 = _
          rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]; rfl
      rw [hv, Finset.sum_attach z.1.coeff.support
        (fun u => AddMonoidAlgebra.single u (z.1.coeff u))]
      exact laur_as_sum z.1
    rw [hdec]
    refine qy.asIdeal.sum_mem fun ⟨u, hu⟩ _ => Ideal.mul_mem_left _ _ (hmon0 u (z.2 u hu) ?_)
    intro h0; subst h0; exact (Finsupp.mem_support_iff.mp hu) hz0

lemma wall1_exists :
    ∃ ι : P1 ⟶ XPScheme,
      IsClosedImmersion ι ∧
      (∀ y : P1, fMor (ι y) = p₀) ∧
      (∀ t : ℂ, ι (p1Point 1 t (Or.inl one_ne_zero)) =
        chartOpenEmb 0 (conePt 0 (fun i => if i = 0 then t else 0))) ∧
      ι (p1Point 0 1 (Or.inr one_ne_zero)) = chartOpenEmb 5 (conePt 5 0) :=
  build_wall_curve 4 5 (fun p => -p.2 1) 0 5 0
    (by simp)
    (fun p q => by change -(p.2 1 + q.2 1) = -p.2 1 + -q.2 1; ring)
    (fun ⟨d, m⟩ hall hA hB => by
      have h1 := hall 1; have h6 := hall 6
      simp [gP, dot, ray] at h1 h6 hA hB ⊢; omega)
    (by simp [mP, ray, gP, dot])
    (by simp [mP, ray, gP, dot])
    (fun t => by fin_cases t <;> simp [mP, tau, ray, dot])
    (fun u hu => ⟨fun ⟨k, hk⟩ t ht => by
        subst hk
        have hns : ∀ (n : ℕ) (v w : Vec), dot (n • v) w = (n : ℤ) * dot v w := fun n v w => by
          induction n with
          | zero => simp [dot]
          | succ n ih => rw [succ_nsmul, dot_add_left, ih]; push_cast; ring
        rw [hns]
        fin_cases t
        · exact absurd rfl ht
        · simp [mP, tau, ray, dot]
        · simp [mP, tau, ray, dot],
      fun hz => by
        have h0 := hu (ray (tau 0 0)) (by simp [tauSet])
        have h1 := hz 1 (by simp); have h2 := hz 2 (by simp)
        simp [tau, ray, dot] at h0 h1 h2
        refine ⟨(u 2).toNat, ?_⟩
        ext i; fin_cases i <;> (simp [mP]; omega)⟩)
    (fun t ht => by fin_cases t <;> [exact absurd rfl ht; exact Or.inr rfl; exact Or.inl rfl])
    (fun m _ hA hB hk => by
      simp [gP, dot, ray] at hA hB
      have hk' : -m 1 = 1 := hk
      ext i; fin_cases i <;> (simp [mP]; omega))
    (fun j => by fin_cases j <;> simp [mP, ray, gP, dot])

lemma wall2_exists :
    ∃ ι : P1 ⟶ XPScheme,
      IsClosedImmersion ι ∧
      (∀ y : P1, fMor (ι y) = p₀) ∧
      (∀ t : ℂ, ι (p1Point 1 t (Or.inl one_ne_zero)) =
        chartOpenEmb 3 (conePt 3 (fun i => if i = 1 then t else 0))) ∧
      ι (p1Point 0 1 (Or.inr one_ne_zero)) = chartOpenEmb 2 (conePt 2 0) :=
  build_wall_curve 2 6 (fun p => 7 * (p.1 : ℤ) - p.2 2) 3 2 1
    (by simp)
    (fun p q => by change 7 * ((p.1 + q.1 : ℕ) : ℤ) - (p.2 2 + q.2 2) = _; push_cast; ring)
    (fun ⟨d, m⟩ hall hA hB => by
      have h3 := hall 3; have h5 := hall 5
      simp [gP, dot, ray] at h3 h5 hA hB ⊢; omega)
    (by simp [mP, ray, gP, dot])
    (by simp [mP, ray, gP, dot])
    (fun t => by fin_cases t <;> simp [mP, tau, ray, dot])
    (fun u hu => ⟨fun ⟨k, hk⟩ t ht => by
        subst hk
        have hns : ∀ (n : ℕ) (v w : Vec), dot (n • v) w = (n : ℤ) * dot v w := fun n v w => by
          induction n with
          | zero => simp [dot]
          | succ n ih => rw [succ_nsmul, dot_add_left, ih]; push_cast; ring
        rw [hns]
        fin_cases t
        · simp [mP, tau, ray, dot]
        · exact absurd rfl ht
        · simp [mP, tau, ray, dot],
      fun hz => by
        have h1 := hu (ray (tau 3 1)) (by simp [tauSet])
        have h0 := hz 0 (by simp); have h2 := hz 2 (by simp)
        simp [tau, ray, dot] at h1 h0 h2
        refine ⟨(u 1).toNat, ?_⟩
        ext i; fin_cases i <;> (simp [mP]; omega)⟩)
    (fun t ht => by fin_cases t <;> [exact Or.inl rfl; exact absurd rfl ht; exact Or.inr rfl])
    (fun m _ hA hB hk => by
      simp [gP, dot, ray] at hA hB
      have hk' : 7 * (1 : ℤ) - m 2 = 1 := hk
      ext i; fin_cases i <;> (simp [mP]; omega))
    (fun j => by fin_cases j <;> simp [mP, ray, gP, dot])

/-! #### 5.5 Polynomial degree positivity along a wall curve & final contradiction -/

lemma wall_poly_degree_pos (P₀ G₀ F₁ G₁ : Polynomial ℂ) (d : ℤ)
    (hP₀ : P₀.eval 0 ≠ 0) (hG₀ : G₀.eval 0 ≠ 0) (hG₁ : G₁.eval 0 ≠ 0)
    (hreg : ∀ c : ℂ, ∃ Fc Gc : Polynomial ℂ, Gc.eval c ≠ 0 ∧ Fc * G₀ = P₀ * Gc)
    (hzero : (∃ c : ℂ, ∀ Fc Gc : Polynomial ℂ,
      Gc.eval c ≠ 0 → Fc * G₀ = P₀ * Gc → Fc.eval c = 0) ∨ F₁.eval 0 = 0)
    (htrans : ∀ s : ℂ, s ≠ 0 →
      F₁.eval s * G₀.eval s⁻¹ * s ^ (-d).toNat =
        P₀.eval s⁻¹ * G₁.eval s * s ^ d.toNat) :
    0 < d := by
  let _ : Infinite ℂ := Infinite.of_injective (fun k : ℕ => (k : ℂ)) Nat.cast_injective
  have hP₀_ne : P₀ ≠ 0 := fun h => hP₀ (by simp [h])
  have hG₀_ne : G₀ ≠ 0 := fun h => hG₀ (by simp [h])
  let g := EuclideanDomain.gcd P₀ G₀
  obtain ⟨P, hP⟩ := EuclideanDomain.gcd_dvd_left P₀ G₀
  obtain ⟨G, hG⟩ := EuclideanDomain.gcd_dvd_right P₀ G₀
  change P₀ = g * P at hP; change G₀ = g * G at hG
  have hg_ne : g ≠ 0 := fun h => hP₀_ne (by rw [hP, h, zero_mul])
  have hcop : IsCoprime P G := by
    refine ⟨EuclideanDomain.gcdA P₀ G₀, EuclideanDomain.gcdB P₀ G₀, ?_⟩
    have hbez : g = P₀ * EuclideanDomain.gcdA P₀ G₀ + G₀ * EuclideanDomain.gcdB P₀ G₀ :=
      EuclideanDomain.gcd_eq_gcd_ab P₀ G₀
    exact mul_left_cancel₀ hg_ne (by
      calc g * (EuclideanDomain.gcdA P₀ G₀ * P + EuclideanDomain.gcdB P₀ G₀ * G)
          = (g * P) * EuclideanDomain.gcdA P₀ G₀ + (g * G) * EuclideanDomain.gcdB P₀ G₀ := by ring
        _ = g * 1 := by rw [← hP, ← hG, ← hbez, mul_one])
  have hG_nz : ∀ c : ℂ, G.eval c ≠ 0 := fun c => by
    obtain ⟨Fc, Gc, hGc, hrel⟩ := hreg c
    have hrel' : G * Fc = P * Gc := mul_left_cancel₀ hg_ne (by
      calc g * (G * Fc) = Fc * (g * G) := by ring
        _ = (g * P) * Gc := by rw [← hG, hrel, hP]
        _ = g * (P * Gc) := by ring)
    have hdvd : G ∣ Gc := hcop.symm.dvd_of_dvd_mul_left ⟨Fc, hrel'.symm⟩
    rcases hdvd with ⟨H, hH⟩
    intro h0; exact hGc (by rw [hH, Polynomial.eval_mul, h0, zero_mul])
  have hG_deg : G.degree = 0 := by
    by_contra hne
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root G hne
    exact hG_nz c hc
  set γ : ℂ := G.coeff 0
  have hG_eq : G = Polynomial.C γ := Polynomial.eq_C_of_degree_eq_zero hG_deg
  have hγ : γ ≠ 0 := by have := hG_nz 0; rwa [hG_eq, Polynomial.eval_C] at this
  have hP0 : P.eval 0 ≠ 0 := fun h0 => hP₀ (by rw [hP, Polynomial.eval_mul, h0, mul_zero])
  have hP_ne : P ≠ 0 := fun h => hP0 (by simp [h])
  let revP : Polynomial ℂ :=
    ∑ i ∈ Finset.range (P.natDegree + 1),
      Polynomial.C (P.coeff i) * Polynomial.X ^ (P.natDegree - i)
  have hrevP_eval : ∀ s : ℂ, s ≠ 0 → s ^ P.natDegree * P.eval s⁻¹ = revP.eval s := fun s hs => by
    rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
    simp only [revP, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hle : i ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsp : s ^ P.natDegree * (s⁻¹) ^ i = s ^ (P.natDegree - i) := by
      have : s ^ (P.natDegree - i) * s ^ i = s ^ P.natDegree := by rw [← pow_add, Nat.sub_add_cancel hle]
      rw [← this, mul_assoc, ← mul_pow, mul_inv_cancel₀ hs, one_pow, mul_one]
    calc s ^ P.natDegree * (P.coeff i * s⁻¹ ^ i)
        = P.coeff i * (s ^ P.natDegree * s⁻¹ ^ i) := by ring
      _ = P.coeff i * s ^ (P.natDegree - i) := by rw [hsp]
  have hrevP_0 : revP.eval 0 ≠ 0 := by
    simp only [revP, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    rw [Finset.sum_eq_single P.natDegree
      (fun i hi hne => by
        have hlt : i < P.natDegree := by have := Finset.mem_range.mp hi; omega
        rw [zero_pow (by omega), mul_zero])
      (fun h => absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h),
      Nat.sub_self, pow_zero, mul_one]
    exact Polynomial.leadingCoeff_ne_zero.mpr hP_ne
  by_contra hd_le
  have hd_zero : d.toNat = 0 := by omega
  let lhs : Polynomial ℂ :=
    Polynomial.C γ * F₁ * Polynomial.X ^ (P.natDegree + (-d).toNat)
  let rhs : Polynomial ℂ := revP * G₁
  have hpoly_eq : lhs = rhs := by
    by_contra hne
    let diff := lhs - rhs
    have hdiff : diff ≠ 0 := sub_ne_zero.mpr hne
    let bad : Finset ℂ := insert 0 (diff.roots.toFinset ∪ g.roots.toFinset.image Inv.inv)
    obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset bad
    have hs0 : s ≠ 0 := fun h => hs (h ▸ Finset.mem_insert_self 0 _)
    have hs_diff : diff.eval s ≠ 0 := fun h0 =>
      hs (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hdiff).mpr h0))))
    have hs_g : g.eval s⁻¹ ≠ 0 := fun h0 =>
      hs (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨s⁻¹, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hg_ne).mpr h0),
          inv_inv s⟩)))
    have ht := htrans s hs0
    rw [hd_zero, pow_zero, mul_one, hP, hG, hG_eq, Polynomial.eval_mul, Polynomial.eval_mul,
      Polynomial.eval_C] at ht
    have ht' : F₁.eval s * γ * s ^ (-d).toNat = P.eval s⁻¹ * G₁.eval s :=
      mul_left_cancel₀ hs_g (by
        calc g.eval s⁻¹ * (F₁.eval s * γ * s ^ (-d).toNat)
            = F₁.eval s * (g.eval s⁻¹ * γ) * s ^ (-d).toNat := by ring
          _ = g.eval s⁻¹ * P.eval s⁻¹ * G₁.eval s := ht
          _ = g.eval s⁻¹ * (P.eval s⁻¹ * G₁.eval s) := by ring)
    have ht'' := congrArg (s ^ P.natDegree * ·) ht'
    have hrev := hrevP_eval s hs0
    have hev_eq : lhs.eval s = rhs.eval s := by
      simp only [lhs, rhs, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, pow_add]
      calc γ * F₁.eval s * (s ^ P.natDegree * s ^ (-d).toNat)
          = s ^ P.natDegree * (F₁.eval s * γ * s ^ (-d).toNat) := by ring
        _ = (s ^ P.natDegree * P.eval s⁻¹) * G₁.eval s := by rw [ht'']; ring
        _ = revP.eval s * G₁.eval s := by rw [hrev]
    exact hs_diff (by simp [diff, hev_eq])
  have hev0 := congrArg (Polynomial.eval 0) hpoly_eq
  have hrhs0 : rhs.eval 0 ≠ 0 := by
    dsimp only [rhs]; rw [Polynomial.eval_mul]; exact mul_ne_zero hrevP_0 hG₁
  simp only [lhs, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X] at hev0
  have hexp0 : P.natDegree + (-d).toNat = 0 := by
    by_contra hne; rw [zero_pow hne, mul_zero] at hev0; exact hrhs0 hev0.symm
  have hF₁0 : F₁.eval 0 ≠ 0 := fun h0 => hrhs0 (by rw [← hev0, h0, mul_zero, zero_mul])
  have hPdeg : P.natDegree = 0 := by omega
  have hP_const : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hPdeg
  have hPc0 : P.coeff 0 ≠ 0 := by rwa [hP_const, Polynomial.eval_C] at hP0
  rcases hzero with ⟨c, hcz⟩ | hF0
  · obtain ⟨Fc, Gc, hGc, hrel⟩ := hreg c
    have hFc0 := hcz Fc Gc hGc hrel
    have hrel' : γ * Fc.eval c = P.coeff 0 * Gc.eval c := by
      have h1 : G * Fc = P * Gc := mul_left_cancel₀ hg_ne (by
        calc g * (G * Fc) = Fc * (g * G) := by ring
          _ = (g * P) * Gc := by rw [← hG, hrel, hP]
          _ = g * (P * Gc) := by ring)
      have h2 := congrArg (Polynomial.eval c) h1
      rwa [hG_eq, hP_const, Polynomial.eval_mul, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_C] at h2
    rw [hFc0, mul_zero] at hrel'
    exact mul_ne_zero hPc0 hGc hrel'.symm
  · exact hF₁0 hF0

noncomputable def coneLineHom (r : Fin 10) (t₀ : Fin 3) :
    ConeAlg (tauSet r) →+* Polynomial ℂ :=
  (MvPolynomial.aeval (fun i : Fin 3 => if i = t₀ then Polynomial.X else 0)).toRingHom.comp
    (conePhi r)

lemma coneLineHom_eval (r : Fin 10) (t₀ : Fin 3) (a : ConeAlg (tauSet r)) (t : ℂ) :
    (coneLineHom r t₀ a).eval t =
      MvPolynomial.eval (fun i : Fin 3 => if i = t₀ then t else 0) (conePhi r a) := by
  change (Polynomial.eval t) (MvPolynomial.aeval _ (conePhi r a)) = _
  induction (conePhi r a) using MvPolynomial.induction_on with
  | C z => simp
  | add f g ihf ihg => rw [map_add, Polynomial.eval_add, map_add, ihf, ihg]
  | mul_X f i ih =>
    rw [map_mul, Polynomial.eval_mul, map_mul, ih, MvPolynomial.aeval_X, MvPolynomial.eval_X]
    by_cases hi : i = t₀ <;> simp [hi]

lemma laur_line_eval_eq (r₀ r₁ : Fin 10) (t₀ t₁ : Fin 3) (w₀ w₁ : Vec) (d : ℤ)
    (_hw₀ : InDualCone (tauSet r₀) w₀) (_hw₁ : InDualCone (tauSet r₁) w₁)
    (hdiff : w₀ - w₁ = d • (mP r₀ - mP r₁))
    (hstep₀ : ∀ t : Fin 3, dot (mP r₁ - mP r₀) (ray (tau r₀ t)) = if t = t₀ then 1 else 0)
    (hstep₁ : ∀ t : Fin 3, dot (mP r₀ - mP r₁) (ray (tau r₁ t)) = if t = t₁ then 1 else 0)
    (huni₀ : ∀ u : Vec, InDualCone (tauSet r₀) u →
      (∀ t : Fin 3, t ≠ t₀ → dot u (ray (tau r₀ t)) = 0) →
      u = (dot u (ray (tau r₀ t₀))) • (mP r₁ - mP r₀))
    (huni₁ : ∀ u : Vec, InDualCone (tauSet r₁) u →
      (∀ t : Fin 3, t ≠ t₁ → dot u (ray (tau r₁ t)) = 0) →
      u = (dot u (ray (tau r₁ t₁))) • (mP r₀ - mP r₁))
    (hsum_rays : ∀ (u₀ u₁ : Vec), InDualCone (tauSet r₀) u₀ → InDualCone (tauSet r₁) u₁ →
      (∃ t : Fin 3, t ≠ t₀ ∧ 0 < dot u₀ (ray (tau r₀ t))) ∨
      (∃ t : Fin 3, t ≠ t₁ ∧ 0 < dot u₁ (ray (tau r₁ t))) →
      ∀ k : ℤ, u₀ + u₁ ≠ k • (mP r₀ - mP r₁))
    (f₀ g₀ : ConeAlg (tauSet r₀)) (f₁ g₁ : ConeAlg (tauSet r₁))
    (heq : (AddMonoidAlgebra.single w₁ 1 * f₁.1) * g₀.1 =
      (AddMonoidAlgebra.single w₀ 1 * f₀.1) * g₁.1)
    (s : ℂ) (hs : s ≠ 0) :
    (coneLineHom r₁ t₁ f₁).eval s * (coneLineHom r₀ t₀ g₀).eval s⁻¹ * s ^ (-d).toNat =
      (coneLineHom r₀ t₀ f₀).eval s⁻¹ * (coneLineHom r₁ t₁ g₁).eval s * s ^ d.toNat := by
  -- Extract the line sum `∑_{k : ℤ} coeff (k • step) * s^k` from `f₁.1 * g₀.1 = single (d • step) 1 * (f₀.1 * g₁.1)`!
  set step := mP r₀ - mP r₁
  have hrel : f₁.1 * g₀.1 = AddMonoidAlgebra.single (d • step) 1 * (f₀.1 * g₁.1) := by
    have hm := congrArg (AddMonoidAlgebra.single (-w₁) (1 : ℂ) * ·) heq
    have hl : AddMonoidAlgebra.single (-w₁) (1 : ℂ) *
        (AddMonoidAlgebra.single w₁ 1 * f₁.1 * g₀.1) = f₁.1 * g₀.1 := by
      simp only [← mul_assoc, AddMonoidAlgebra.single_mul_single, one_mul, neg_add_cancel]
      rw [← AddMonoidAlgebra.one_def, one_mul]
    have hr : AddMonoidAlgebra.single (-w₁) (1 : ℂ) *
        (AddMonoidAlgebra.single w₀ 1 * f₀.1 * g₁.1) =
        AddMonoidAlgebra.single (d • step) 1 * (f₀.1 * g₁.1) := by
      simp only [← mul_assoc, AddMonoidAlgebra.single_mul_single, one_mul]
      have : -w₁ + w₀ = d • step := by rw [← hdiff]; abel
      rw [this, mul_assoc]
    exact hl.symm.trans (hm.trans hr)
  have hstep_ne : step ≠ 0 := fun h0 => by
    have := hstep₁ t₁; rw [h0, if_pos rfl] at this; simp [dot] at this
  have hstep_inj : Function.Injective (fun k : ℤ => k • step) := fun k₁ k₂ h => by
    by_contra hne
    have hsub : (k₁ - k₂) • step = 0 := by
      have hk : k₁ • step = k₂ • step := h
      rw [sub_smul, hk, sub_self]
    have hex : ∃ i : Fin 3, step i ≠ 0 := by
      by_contra hall; push Not at hall; exact hstep_ne (by ext i; exact hall i)
    rcases hex with ⟨i, hi⟩
    have := congrFun hsub i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    exact (mul_eq_zero.mp this).elim (fun h => hne (sub_eq_zero.mp h)) hi
  let lineEval : Laur → ℂ := fun L =>
    ∑ u ∈ L.coeff.support,
      if h : ∃ k : ℤ, u = k • step then L.coeff u * s ^ h.choose else 0
  have hline_prod : ∀ (a₀ : ConeAlg (tauSet r₀)) (a₁ : ConeAlg (tauSet r₁)),
      lineEval (a₁.1 * a₀.1) =
        (coneLineHom r₁ t₁ a₁).eval s * (coneLineHom r₀ t₀ a₀).eval s⁻¹ := fun a₀ a₁ => by
    have h0_ev : ∀ a : ConeAlg (tauSet r₀),
        (coneLineHom r₀ t₀ a).eval s⁻¹ =
          ∑ u ∈ a.1.coeff.support,
            if ∀ t : Fin 3, t ≠ t₀ → dot u (ray (tau r₀ t)) = 0 then
              a.1.coeff u * (s⁻¹) ^ (dot u (ray (tau r₀ t₀))).toNat
            else 0 := fun a => by
      rw [coneLineHom_eval]; dsimp [conePhi]; rw [map_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [MvPolynomial.eval_monomial,
        Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => by simp)]
      by_cases hz : ∀ t : Fin 3, t ≠ t₀ → dot u (ray (tau r₀ t)) = 0
      · rw [if_pos hz]; congr 1
        rw [Finset.prod_eq_single t₀
          (fun t _ hne => by rw [coneExp_apply, hz t hne]; simp)
          (fun h => absurd (Finset.mem_univ t₀) h), if_pos rfl, coneExp_apply]
      · rw [if_neg hz]; push Not at hz; rcases hz with ⟨t, hne, hnz⟩
        have hpos : (coneExp r₀ u) t ≠ 0 := by
          rw [coneExp_apply]
          have hnn : 0 ≤ dot u (ray (tau r₀ t)) := a.2 u hu _ (by fin_cases t <;> simp [tauSet])
          omega
        rw [Finset.prod_eq_zero (Finset.mem_univ t) (by rw [if_neg hne, zero_pow hpos]), mul_zero]
    have h1_ev : ∀ a : ConeAlg (tauSet r₁),
        (coneLineHom r₁ t₁ a).eval s =
          ∑ u ∈ a.1.coeff.support,
            if ∀ t : Fin 3, t ≠ t₁ → dot u (ray (tau r₁ t)) = 0 then
              a.1.coeff u * s ^ (dot u (ray (tau r₁ t₁))).toNat
            else 0 := fun a => by
      rw [coneLineHom_eval]; dsimp [conePhi]; rw [map_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [MvPolynomial.eval_monomial,
        Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => by simp)]
      by_cases hz : ∀ t : Fin 3, t ≠ t₁ → dot u (ray (tau r₁ t)) = 0
      · rw [if_pos hz]; congr 1
        rw [Finset.prod_eq_single t₁
          (fun t _ hne => by rw [coneExp_apply, hz t hne]; simp)
          (fun h => absurd (Finset.mem_univ t₁) h), if_pos rfl, coneExp_apply]
      · rw [if_neg hz]; push Not at hz; rcases hz with ⟨t, hne, hnz⟩
        have hpos : (coneExp r₁ u) t ≠ 0 := by
          rw [coneExp_apply]
          have hnn : 0 ≤ dot u (ray (tau r₁ t)) := a.2 u hu _ (by fin_cases t <;> simp [tauSet])
          omega
        rw [Finset.prod_eq_zero (Finset.mem_univ t) (by rw [if_neg hne, zero_pow hpos]), mul_zero]
    have hlin_add : ∀ x y : Laur, lineEval (x + y) = lineEval x + lineEval y := fun x y => by
      let T := x.coeff.support ∪ y.coeff.support
      rw [show lineEval (x + y) = ∑ u ∈ T,
            if h : ∃ k : ℤ, u = k • step then (x.coeff u + y.coeff u) * s ^ h.choose else 0 from
            Finset.sum_subset Finsupp.support_add fun u _ hu => by
              change (if h : _ then (x + y).coeff u * _ else 0) = 0
              rw [Finsupp.notMem_support_iff.mp hu]; simp,
          show lineEval x = ∑ u ∈ T,
            if h : ∃ k : ℤ, u = k • step then x.coeff u * s ^ h.choose else 0 from
            Finset.sum_subset Finset.subset_union_left fun u _ hu => by
              rw [Finsupp.notMem_support_iff.mp hu]; simp,
          show lineEval y = ∑ u ∈ T,
            if h : ∃ k : ℤ, u = k • step then y.coeff u * s ^ h.choose else 0 from
            Finset.sum_subset Finset.subset_union_right fun u _ hu => by
              rw [Finsupp.notMem_support_iff.mp hu]; simp,
          ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ => by
        by_cases h : ∃ k : ℤ, u = k • step
        · rw [dif_pos h, dif_pos h, dif_pos h, add_mul]
        · rw [dif_neg h, dif_neg h, dif_neg h, add_zero]
    have hlin_sum : ∀ (T : Finset Vec) (F : Vec → Laur),
        lineEval (∑ x ∈ T, F x) = ∑ x ∈ T, lineEval (F x) := fun T F =>
      Finset.induction_on T (by simp [lineEval]) fun x t hxt ih => by
        rw [Finset.sum_insert hxt, hlin_add, ih, Finset.sum_insert hxt]
    have hprod_sum : a₁.1 * a₀.1 = ∑ u₁ ∈ a₁.1.coeff.support, ∑ u₀ ∈ a₀.1.coeff.support,
        AddMonoidAlgebra.single (u₁ + u₀) (a₁.1.coeff u₁ * a₀.1.coeff u₀) := by
      conv_lhs => rw [laur_as_sum a₁.1, laur_as_sum a₀.1, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u₁ _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun u₀ _ => by rw [AddMonoidAlgebra.single_mul_single]
    rw [hprod_sum, hlin_sum, h1_ev, h0_ev, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u₁ hu₁ => ?_
    rw [hlin_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u₀ hu₀ => ?_
    have hsingle_ev : ∀ (w : Vec) (c : ℂ),
        lineEval (AddMonoidAlgebra.single w c) =
          if h : ∃ k : ℤ, w = k • step then c * s ^ h.choose else 0 := fun w c => by
      by_cases hc : c = 0
      · subst hc; simp [lineEval]
      · dsimp only [lineEval]
        rw [laur_support_single_ne_zero w hc, Finset.sum_singleton]
        have hcf : (AddMonoidAlgebra.single w c : Laur).coeff w = c := by
          change (Finsupp.single w c) w = c; simp
        rw [hcf]
    rw [hsingle_ev]
    by_cases hz1 : ∀ t : Fin 3, t ≠ t₁ → dot u₁ (ray (tau r₁ t)) = 0
    · by_cases hz0 : ∀ t : Fin 3, t ≠ t₀ → dot u₀ (ray (tau r₀ t)) = 0
      · rw [if_pos hz1, if_pos hz0]
        set k₁ := dot u₁ (ray (tau r₁ t₁))
        set k₀ := dot u₀ (ray (tau r₀ t₀))
        have hk₁ : 0 ≤ k₁ := a₁.2 u₁ hu₁ _ (by fin_cases t₁ <;> simp [tauSet])
        have hk₀ : 0 ≤ k₀ := a₀.2 u₀ hu₀ _ (by fin_cases t₀ <;> simp [tauSet])
        have heq_w : u₁ + u₀ = (k₁ - k₀) • step := by
          rw [huni₁ u₁ (a₁.2 u₁ hu₁) hz1, huni₀ u₀ (a₀.2 u₀ hu₀) hz0]
          have hneg : mP r₁ - mP r₀ = -step := by dsimp [step]; abel
          rw [hneg, smul_neg, sub_smul]; rfl
        have hex : ∃ k : ℤ, u₁ + u₀ = k • step := ⟨k₁ - k₀, heq_w⟩
        rw [dif_pos hex, show hex.choose = k₁ - k₀ from hstep_inj (hex.choose_spec.symm.trans heq_w),
          zpow_sub₀ hs, div_eq_mul_inv,
          show s ^ k₁ = s ^ k₁.toNat from by rw [← zpow_natCast, Int.toNat_of_nonneg hk₁],
          show (s ^ k₀)⁻¹ = (s⁻¹) ^ k₀.toNat from by
            rw [← inv_zpow, ← zpow_natCast, Int.toNat_of_nonneg hk₀]]
        ring
      · rw [if_neg hz0, mul_zero, dif_neg]
        rintro ⟨k, hk⟩; push Not at hz0; rcases hz0 with ⟨t, hne, hnz⟩
        have hpos : 0 < dot u₀ (ray (tau r₀ t)) := by
          have hnn : 0 ≤ dot u₀ (ray (tau r₀ t)) :=
            a₀.2 u₀ hu₀ _ (by fin_cases t <;> simp [tauSet])
          omega
        exact hsum_rays u₀ u₁ (a₀.2 u₀ hu₀) (a₁.2 u₁ hu₁) (Or.inl ⟨t, hne, hpos⟩) k
          (by rw [add_comm]; exact hk)
    · rw [if_neg hz1, zero_mul, dif_neg]
      rintro ⟨k, hk⟩; push Not at hz1; rcases hz1 with ⟨t, hne, hnz⟩
      have hpos : 0 < dot u₁ (ray (tau r₁ t)) := by
        have hnn : 0 ≤ dot u₁ (ray (tau r₁ t)) :=
          a₁.2 u₁ hu₁ _ (by fin_cases t <;> simp [tauSet])
        omega
      exact hsum_rays u₀ u₁ (a₀.2 u₀ hu₀) (a₁.2 u₁ hu₁) (Or.inr ⟨t, hne, hpos⟩) k
        (by rw [add_comm]; exact hk)
  have hshift : ∀ L : Laur,
      lineEval (AddMonoidAlgebra.single (d • step) 1 * L) = s ^ d * lineEval L := fun L => by
    have hmul_s : AddMonoidAlgebra.single (d • step) 1 * L =
        ∑ u ∈ L.coeff.support, AddMonoidAlgebra.single (d • step + u) (L.coeff u) := by
      conv_lhs => rw [laur_as_sum L, Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => by rw [AddMonoidAlgebra.single_mul_single, one_mul]
    dsimp only [lineEval]
    rw [Finset.mul_sum]
    have hsup : (AddMonoidAlgebra.single (d • step) 1 * L).coeff.support =
        L.coeff.support.image (fun u => d • step + u) := by
      ext w; simp only [Finsupp.mem_support_iff, Finset.mem_image]
      have hcf : (AddMonoidAlgebra.single (d • step) 1 * L).coeff w =
          L.coeff (w - d • step) := by
        rw [hmul_s]
        have hs' : ∀ T : Finset Vec,
            (∑ u ∈ T, AddMonoidAlgebra.single (d • step + u) (L.coeff u)).coeff w =
              ∑ u ∈ T, (AddMonoidAlgebra.single (d • step + u) (L.coeff u)).coeff w := fun T =>
          Finset.induction_on T rfl fun x t hxt ih => by
            rw [Finset.sum_insert hxt, Finset.sum_insert hxt, ← ih]; rfl
        rw [hs']
        by_cases hm : w - d • step ∈ L.coeff.support
        · rw [Finset.sum_eq_single (a := w - d • step)
            (fun u _ hne => single_coeff_ne (L.coeff u) fun he =>
              hne (eq_sub_of_add_eq' he.symm))
            (fun h => absurd hm h)]
          have hws : d • step + (w - d • step) = w := add_sub_cancel _ _
          rw [hws, single_coeff_same]
        · rw [Finsupp.notMem_support_iff.mp hm]
          exact (Finset.sum_eq_zero fun u hu => single_coeff_ne _ fun he =>
            hm (by have huw : w - d • step = u := (eq_sub_of_add_eq' he.symm).symm; rwa [huw]))
      rw [hcf]
      exact ⟨fun h => ⟨w - d • step, h, add_sub_cancel _ _⟩,
        fun ⟨u, hu, hwu⟩ => by rwa [← hwu, add_sub_cancel_left]⟩
    rw [hsup, Finset.sum_image (fun a _ b _ h => add_left_cancel h)]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hcf : (AddMonoidAlgebra.single (d • step) 1 * L).coeff (d • step + u) = L.coeff u := by
      rw [hmul_s]
      have hs' : ∀ T : Finset Vec,
          (∑ x ∈ T, AddMonoidAlgebra.single (d • step + x) (L.coeff x)).coeff (d • step + u) =
            ∑ x ∈ T, (AddMonoidAlgebra.single (d • step + x) (L.coeff x)).coeff (d • step + u) :=
        fun T => Finset.induction_on T rfl fun x t hxt ih => by
          rw [Finset.sum_insert hxt, Finset.sum_insert hxt, ← ih]; rfl
      rw [hs', Finset.sum_eq_single (a := u)
        (fun x _ hne => single_coeff_ne _ fun h => hne (add_left_cancel h).symm)
        (fun h => absurd hu h), single_coeff_same]
    rw [hcf]
    by_cases hk : ∃ k : ℤ, u = k • step
    · set k₀ : ℤ := hk.choose
      have hks : u = k₀ • step := hk.choose_spec
      have hdk : d • step + u = (d + k₀) • step := by rw [hks, add_smul]
      have hk' : ∃ k' : ℤ, d • step + u = k' • step := ⟨d + k₀, hdk⟩
      have hch : hk'.choose = d + k₀ := hstep_inj (hk'.choose_spec.symm.trans hdk)
      rw [dif_pos hk, dif_pos hk', hch, zpow_add₀ hs]; ring
    · have hk' : ¬ ∃ k' : ℤ, d • step + u = k' • step := fun ⟨k', hk'⟩ =>
        hk ⟨k' - d, by rw [sub_smul, ← hk']; abel⟩
      rw [dif_neg hk, dif_neg hk', mul_zero]
  have hev := congrArg lineEval hrel
  rw [hline_prod g₀ f₁, hshift, mul_comm f₀.1 g₁.1, hline_prod f₀ g₁] at hev
  have hsd : s ^ d * s ^ (-d).toNat = s ^ d.toNat := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hs]
    congr 1; omega
  calc (coneLineHom r₁ t₁ f₁).eval s * (coneLineHom r₀ t₀ g₀).eval s⁻¹ * s ^ (-d).toNat
      = (coneLineHom r₀ t₀ f₀).eval s⁻¹ * (coneLineHom r₁ t₁ g₁).eval s *
          (s ^ d * s ^ (-d).toNat) := by rw [hev]; ring
    _ = (coneLineHom r₀ t₀ f₀).eval s⁻¹ * (coneLineHom r₁ t₁ g₁).eval s * s ^ d.toNat := by
          rw [hsd]

lemma wall_forces_delta_pos (D : EffectiveCartierDivisor XPScheme)
    (W : XPScheme.Opens) (hp₀W : ∀ x : XPScheme, fMor x = p₀ → x ∈ W)
    (r₀ r₁ : Fin 10) (t₀ t₁ : Fin 3) (w₀ w₁ : Vec) (δ : ℤ)
    (hw₀ : InDualCone (tauSet r₀) w₀) (hw₁ : InDualCone (tauSet r₁) w₁)
    (hdiff : w₀ - w₁ = δ • (mP r₀ - mP r₁))
    (ι : P1 ⟶ XPScheme) (hci : IsClosedImmersion ι)
    (hι_p₀ : ∀ y : P1, fMor (ι y) = p₀)
    (hι₀ : ∀ t : ℂ, ι (p1Point 1 t (Or.inl one_ne_zero)) =
      chartOpenEmb r₀ (conePt r₀ (fun i => if i = t₀ then t else 0)))
    (hι₁ : ι (p1Point 0 1 (Or.inr one_ne_zero)) = chartOpenEmb r₁ (conePt r₁ 0))
    (hD₀ : ∀ (t : ℂ) (i : D.ι),
      chartOpenEmb r₀ (conePt r₀ (fun i => if i = t₀ then t else 0)) ∈ D.U i →
      ∃ q b : ConeAlg (tauSet r₀),
        q ∉ (conePt r₀ (fun i => if i = t₀ then t else 0)).asIdeal ∧
        b ∉ (conePt r₀ (fun i => if i = t₀ then t else 0)).asIdeal ∧
        IsLocalRep (D.U i) (D.f i) r₀ (coneMon w₀ hw₀ * q) b)
    (hD₁ : ∀ i : D.ι, chartOpenEmb r₁ (conePt r₁ 0) ∈ D.U i →
      ∃ q b : ConeAlg (tauSet r₁),
        q ∉ (conePt r₁ 0).asIdeal ∧ b ∉ (conePt r₁ 0).asIdeal ∧
        IsLocalRep (D.U i) (D.f i) r₁ (coneMon w₁ hw₁ * q) b)
    (hstep₀ : ∀ t : Fin 3, dot (mP r₁ - mP r₀) (ray (tau r₀ t)) = if t = t₀ then 1 else 0)
    (hstep₁ : ∀ t : Fin 3, dot (mP r₀ - mP r₁) (ray (tau r₁ t)) = if t = t₁ then 1 else 0)
    (huni₀ : ∀ u : Vec, InDualCone (tauSet r₀) u →
      (∀ t : Fin 3, t ≠ t₀ → dot u (ray (tau r₀ t)) = 0) →
      u = (dot u (ray (tau r₀ t₀))) • (mP r₁ - mP r₀))
    (huni₁ : ∀ u : Vec, InDualCone (tauSet r₁) u →
      (∀ t : Fin 3, t ≠ t₁ → dot u (ray (tau r₁ t)) = 0) →
      u = (dot u (ray (tau r₁ t₁))) • (mP r₀ - mP r₁))
    (hsum_rays : ∀ (u₀ u₁ : Vec), InDualCone (tauSet r₀) u₀ → InDualCone (tauSet r₁) u₁ →
      (∃ t : Fin 3, t ≠ t₀ ∧ 0 < dot u₀ (ray (tau r₀ t))) ∨
      (∃ t : Fin 3, t ≠ t₁ ∧ 0 < dot u₁ (ray (tau r₁ t))) →
      ∀ k : ℤ, u₀ + u₁ ≠ k • (mP r₀ - mP r₁))
    (m : ℕ) (hm : 1 ≤ m) (s : Γ(XPScheme, W)) (Ws : XPScheme.Opens)
    (hsec : IsSectionOfNegMul D m W s)
    (hWs : (Ws : Set XPScheme) = negMulNonvanishing D m W s)
    (hx₀_Ws : ι (p1Point 1 0 (Or.inl one_ne_zero)) ∈ Ws)
    (hWs_aff : IsAffineOpen Ws) :
    0 < δ := by
  let pt₀ : ℂ → Spec (.of (ConeAlg (tauSet r₀))) := fun t =>
    conePt r₀ (fun i => if i = t₀ then t else 0)
  let pt₁ : Spec (.of (ConeAlg (tauSet r₁))) := conePt r₁ 0
  -- Helper extracting local quotient `(f, g)` of `s / coneMon (m • w)` at any `pt₀ t`:
  have hrep₀ : ∀ t : ℂ, ∃ f g : ConeAlg (tauSet r₀),
      g ∉ (pt₀ t).asIdeal ∧
      (chartOpenEmb r₀ (pt₀ t) ∈ Ws ↔ f ∉ (pt₀ t).asIdeal) ∧
      ∃ (W' : XPScheme.Opens) (hW' : W' ≤ W), chartOpenEmb r₀ (pt₀ t) ∈ W' ∧
        IsLocalRep W' (XPScheme.presheaf.map (homOfLE hW').op s) r₀
          (coneMon (m • w₀) (inDualCone_nsmul m hw₀) * f) g := fun t => by
    let x := chartOpenEmb r₀ (pt₀ t)
    have hxW : x ∈ W := hp₀W x (by dsimp only [x, pt₀]; rw [← hι₀ t]; exact hι_p₀ _)
    obtain ⟨i, hxi⟩ := TopologicalSpace.Opens.mem_iSup.mp
      (show x ∈ iSup D.U by rw [D.hcov]; trivial)
    obtain ⟨tsec, htsec⟩ := hsec i
    obtain ⟨q, b, hq, hb, hDrep⟩ := hD₀ t i hxi
    obtain ⟨ht, bt, hbt, htrep⟩ := exists_localRep (W ⊓ D.U i) tsec r₀ (pt₀ t) ⟨hxW, hxi⟩
    have hDres := localRep_res (inf_le_right : W ⊓ D.U i ≤ D.U i) (D.f i) r₀ hDrep bt htrep.choose
    have hDpow := localRep_pow _ _ r₀ hDres m hm
    have hprod := localRep_mul _ _ _ r₀ hDpow htrep
    have hsec_eq : (XPScheme.presheaf.map (homOfLE (inf_le_right : W ⊓ D.U i ≤ D.U i)).op
        (D.f i)) ^ m * tsec =
        XPScheme.presheaf.map (homOfLE (inf_le_left : W ⊓ D.U i ≤ W)).op s := htsec.symm
    rw [hsec_eq] at hprod
    have hnum : (coneMon w₀ hw₀ * q * bt) ^ m * ht =
        coneMon (m • w₀) (inDualCone_nsmul m hw₀) * (q ^ m * bt ^ m * ht) := by
      rw [mul_pow, mul_pow, coneMon_pow]; ring
    rw [hnum] at hprod
    refine ⟨q ^ m * bt ^ m * ht, (b * bt) ^ m * bt, ?_, ?_, W ⊓ D.U i, inf_le_left, ⟨hxW, hxi⟩, hprod⟩
    · intro hm'
      rcases (pt₀ t).isPrime.mem_or_mem hm' with h1 | h2
      · rcases (pt₀ t).isPrime.mem_or_mem ((pt₀ t).isPrime.mem_of_pow_mem m h1) with h3 | h4
        · exact hb h3
        · exact hbt h4
      · exact hbt h2
    · have hqu : q ^ m * bt ^ m * ht ∉ (pt₀ t).asIdeal ↔ ht ∉ (pt₀ t).asIdeal :=
        ⟨fun h hm' => h (Ideal.mul_mem_left _ _ hm'), fun h hm' => by
          rcases (pt₀ t).isPrime.mem_or_mem hm' with h1 | h2
          · rcases (pt₀ t).isPrime.mem_or_mem h1 with h3 | h4
            · exact hq ((pt₀ t).isPrime.mem_of_pow_mem m h3)
            · exact hbt ((pt₀ t).isPrime.mem_of_pow_mem m h4)
          · exact h h2⟩
      rw [hqu, ← localRep_germ_isUnit_iff _ tsec r₀ htrep hbt]
      change x ∈ (Ws : Set XPScheme) ↔ _
      rw [hWs]
      refine ⟨fun ⟨_, j, hxj, tsec', htsec', hu'⟩ => ?_,
        fun hu => ⟨hxW, i, hxi, tsec, htsec, hu⟩⟩
      -- Compare `tsec` and `tsec'` via `D.compat i j` and `D.reg`:
      obtain ⟨u, hueq⟩ := D.compat i j
      let Wij := W ⊓ (D.U i ⊓ D.U j)
      have hxij : x ∈ Wij := ⟨hxW, hxi, hxj⟩
      have h1 : XPScheme.presheaf.map (homOfLE (show Wij ≤ D.U i from inf_le_right.trans inf_le_left)).op (D.f i) ^ m *
          (XPScheme.presheaf.map (homOfLE (show Wij ≤ D.U i ⊓ D.U j from inf_le_right)).op (u : _) ^ m *
            XPScheme.presheaf.map (homOfLE (show Wij ≤ W ⊓ D.U j from inf_le_inf_left W inf_le_right)).op tsec') =
          XPScheme.presheaf.map (homOfLE (show Wij ≤ D.U i from inf_le_right.trans inf_le_left)).op (D.f i) ^ m *
            XPScheme.presheaf.map (homOfLE (show Wij ≤ W ⊓ D.U i from inf_le_inf_left W inf_le_left)).op tsec := by
        have hres : ∀ {U₁ U₂ U₃ : XPScheme.Opens} (h12 : U₁ ≤ U₂) (h23 : U₂ ≤ U₃) (z : Γ(XPScheme, U₃)),
            XPScheme.presheaf.map (homOfLE h12).op (XPScheme.presheaf.map (homOfLE h23).op z) =
              XPScheme.presheaf.map (homOfLE (h12.trans h23)).op z := fun h12 h23 z => by
          rw [← CommRingCat.comp_apply, ← Functor.map_comp]; rfl
        have ea := congrArg ((XPScheme.presheaf.map (homOfLE (show Wij ≤ W ⊓ D.U i from inf_le_inf_left W inf_le_left)).op).hom) htsec
        have eb := congrArg ((XPScheme.presheaf.map (homOfLE (show Wij ≤ W ⊓ D.U j from inf_le_inf_left W inf_le_right)).op).hom) htsec'
        have eu := congrArg ((XPScheme.presheaf.map (homOfLE (show Wij ≤ D.U i ⊓ D.U j from inf_le_right)).op).hom) hueq
        simp only [map_mul, map_pow, hres] at ea eb eu
        have hiu : Wij ≤ D.U i ⊓ D.U j := inf_le_right
        have hii : Wij ≤ D.U i := inf_le_right.trans inf_le_left
        have hij' : Wij ≤ D.U j := inf_le_right.trans inf_le_right
        have hwi : Wij ≤ W ⊓ D.U i := inf_le_inf_left W inf_le_left
        have hwj : Wij ≤ W ⊓ D.U j := inf_le_inf_left W inf_le_right
        calc XPScheme.presheaf.map (homOfLE hii).op (D.f i) ^ m *
              (XPScheme.presheaf.map (homOfLE hiu).op (u : Γ(XPScheme, D.U i ⊓ D.U j)) ^ m *
                XPScheme.presheaf.map (homOfLE hwj).op tsec')
            = (XPScheme.presheaf.map (homOfLE hiu).op (u : Γ(XPScheme, D.U i ⊓ D.U j)) *
                XPScheme.presheaf.map (homOfLE hii).op (D.f i)) ^ m *
                XPScheme.presheaf.map (homOfLE hwj).op tsec' := by rw [mul_pow]; ring
          _ = XPScheme.presheaf.map (homOfLE hij').op (D.f j) ^ m *
                XPScheme.presheaf.map (homOfLE hwj).op tsec' := by rw [← eu]
          _ = XPScheme.presheaf.map (homOfLE (inf_le_left : Wij ≤ W)).op s := eb.symm
          _ = _ := ea
      have hreg_pow : ∀ k : ℕ, Function.Injective (fun z : Γ(XPScheme, Wij) =>
          XPScheme.presheaf.map (homOfLE (show Wij ≤ D.U i from inf_le_right.trans inf_le_left)).op (D.f i) ^ k * z) :=
        fun k => by
          induction k with
          | zero => intro a b h; simpa using h
          | succ k ih =>
            intro a b h; apply ih; apply D.reg i Wij
            simpa [pow_succ', mul_assoc] using h
      have hteq := hreg_pow m h1
      have hg := congrArg ((XPScheme.presheaf.germ Wij x hxij).hom) hteq
      rw [map_mul, map_pow, XPScheme.presheaf.germ_res_apply,
        XPScheme.presheaf.germ_res_apply, XPScheme.presheaf.germ_res_apply] at hg
      rw [← hg]
      have hxij' : x ∈ D.U i ⊓ D.U j := ⟨hxi, hxj⟩
      exact ((u.isUnit.map (XPScheme.presheaf.germ (D.U i ⊓ D.U j) x hxij').hom).pow m).mul hu'
  -- Similarly at `pt₁ = conePt r₁ 0`:
  have hrep₁ : ∃ f₁ g₁ : ConeAlg (tauSet r₁),
      g₁ ∉ pt₁.asIdeal ∧
      (chartOpenEmb r₁ pt₁ ∈ Ws → f₁ ∉ pt₁.asIdeal) ∧
      ∃ (W' : XPScheme.Opens) (hW' : W' ≤ W), chartOpenEmb r₁ pt₁ ∈ W' ∧
        IsLocalRep W' (XPScheme.presheaf.map (homOfLE hW').op s) r₁
          (coneMon (m • w₁) (inDualCone_nsmul m hw₁) * f₁) g₁ := by
    let x := chartOpenEmb r₁ pt₁
    have hxW : x ∈ W := hp₀W x (by dsimp only [x, pt₁]; rw [← hι₁]; exact hι_p₀ _)
    obtain ⟨i, hxi⟩ := TopologicalSpace.Opens.mem_iSup.mp
      (show x ∈ iSup D.U by rw [D.hcov]; trivial)
    obtain ⟨tsec, htsec⟩ := hsec i
    obtain ⟨q, b, hq, hb, hDrep⟩ := hD₁ i hxi
    obtain ⟨ht, bt, hbt, htrep⟩ := exists_localRep (W ⊓ D.U i) tsec r₁ pt₁ ⟨hxW, hxi⟩
    have hDres := localRep_res (inf_le_right : W ⊓ D.U i ≤ D.U i) (D.f i) r₁ hDrep bt htrep.choose
    have hDpow := localRep_pow _ _ r₁ hDres m hm
    have hprod := localRep_mul _ _ _ r₁ hDpow htrep
    have hsec_eq : (XPScheme.presheaf.map (homOfLE (inf_le_right : W ⊓ D.U i ≤ D.U i)).op
        (D.f i)) ^ m * tsec =
        XPScheme.presheaf.map (homOfLE (inf_le_left : W ⊓ D.U i ≤ W)).op s := htsec.symm
    rw [hsec_eq] at hprod
    have hnum : (coneMon w₁ hw₁ * q * bt) ^ m * ht =
        coneMon (m • w₁) (inDualCone_nsmul m hw₁) * (q ^ m * bt ^ m * ht) := by
      rw [mul_pow, mul_pow, coneMon_pow]; ring
    rw [hnum] at hprod
    refine ⟨q ^ m * bt ^ m * ht, (b * bt) ^ m * bt, ?_, ?_, W ⊓ D.U i, inf_le_left, ⟨hxW, hxi⟩, hprod⟩
    · intro hm'
      rcases pt₁.isPrime.mem_or_mem hm' with h1 | h2
      · rcases pt₁.isPrime.mem_or_mem (pt₁.isPrime.mem_of_pow_mem m h1) with h3 | h4
        · exact hb h3
        · exact hbt h4
      · exact hbt h2
    · intro hxWs
      have hxWs' : x ∈ negMulNonvanishing D m W s := hWs ▸ hxWs
      rcases hxWs' with ⟨_, j, hxj, tsec', htsec', hu'⟩
      obtain ⟨u, hueq⟩ := D.compat i j
      let Wij := W ⊓ (D.U i ⊓ D.U j)
      have hxij : x ∈ Wij := ⟨hxW, hxi, hxj⟩
      have hres : ∀ {U₁ U₂ U₃ : XPScheme.Opens} (h12 : U₁ ≤ U₂) (h23 : U₂ ≤ U₃) (z : Γ(XPScheme, U₃)),
          XPScheme.presheaf.map (homOfLE h12).op (XPScheme.presheaf.map (homOfLE h23).op z) =
            XPScheme.presheaf.map (homOfLE (h12.trans h23)).op z := fun h12 h23 z => by
        rw [← CommRingCat.comp_apply, ← Functor.map_comp]; rfl
      have ea := congrArg ((XPScheme.presheaf.map (homOfLE (show Wij ≤ W ⊓ D.U i from inf_le_inf_left W inf_le_left)).op).hom) htsec
      have eb := congrArg ((XPScheme.presheaf.map (homOfLE (show Wij ≤ W ⊓ D.U j from inf_le_inf_left W inf_le_right)).op).hom) htsec'
      have eu := congrArg ((XPScheme.presheaf.map (homOfLE (show Wij ≤ D.U i ⊓ D.U j from inf_le_right)).op).hom) hueq
      simp only [map_mul, map_pow, hres] at ea eb eu
      have h1 : XPScheme.presheaf.map (homOfLE (show Wij ≤ D.U i from inf_le_right.trans inf_le_left)).op (D.f i) ^ m *
          (XPScheme.presheaf.map (homOfLE (show Wij ≤ D.U i ⊓ D.U j from inf_le_right)).op (u : _) ^ m *
            XPScheme.presheaf.map (homOfLE (show Wij ≤ W ⊓ D.U j from inf_le_inf_left W inf_le_right)).op tsec') =
          XPScheme.presheaf.map (homOfLE (show Wij ≤ D.U i from inf_le_right.trans inf_le_left)).op (D.f i) ^ m *
            XPScheme.presheaf.map (homOfLE (show Wij ≤ W ⊓ D.U i from inf_le_inf_left W inf_le_left)).op tsec := by
        have hiu : Wij ≤ D.U i ⊓ D.U j := inf_le_right
        have hii : Wij ≤ D.U i := inf_le_right.trans inf_le_left
        have hij' : Wij ≤ D.U j := inf_le_right.trans inf_le_right
        have hwi : Wij ≤ W ⊓ D.U i := inf_le_inf_left W inf_le_left
        have hwj : Wij ≤ W ⊓ D.U j := inf_le_inf_left W inf_le_right
        calc XPScheme.presheaf.map (homOfLE hii).op (D.f i) ^ m *
              (XPScheme.presheaf.map (homOfLE hiu).op (u : Γ(XPScheme, D.U i ⊓ D.U j)) ^ m *
                XPScheme.presheaf.map (homOfLE hwj).op tsec')
            = (XPScheme.presheaf.map (homOfLE hiu).op (u : Γ(XPScheme, D.U i ⊓ D.U j)) *
                XPScheme.presheaf.map (homOfLE hii).op (D.f i)) ^ m *
                XPScheme.presheaf.map (homOfLE hwj).op tsec' := by rw [mul_pow]; ring
          _ = XPScheme.presheaf.map (homOfLE hij').op (D.f j) ^ m *
                XPScheme.presheaf.map (homOfLE hwj).op tsec' := by rw [← eu]
          _ = XPScheme.presheaf.map (homOfLE (inf_le_left : Wij ≤ W)).op s := eb.symm
          _ = _ := ea
      have hreg_pow : ∀ k : ℕ, Function.Injective (fun z : Γ(XPScheme, Wij) =>
          XPScheme.presheaf.map (homOfLE (show Wij ≤ D.U i from inf_le_right.trans inf_le_left)).op (D.f i) ^ k * z) :=
        fun k => by
          induction k with
          | zero => intro a b h; simpa using h
          | succ k ih =>
            intro a b h; apply ih; apply D.reg i Wij; simpa [pow_succ', mul_assoc] using h
      have hg := congrArg ((XPScheme.presheaf.germ Wij x hxij).hom) (hreg_pow m h1)
      rw [map_mul, map_pow, XPScheme.presheaf.germ_res_apply,
        XPScheme.presheaf.germ_res_apply, XPScheme.presheaf.germ_res_apply] at hg
      have hu : IsUnit (XPScheme.presheaf.germ (W ⊓ D.U i) x ⟨hxW, hxi⟩ tsec) := by
        have hxij' : x ∈ D.U i ⊓ D.U j := ⟨hxi, hxj⟩
        rw [← hg]
        exact ((u.isUnit.map (XPScheme.presheaf.germ (D.U i ⊓ D.U j) x hxij').hom).pow m).mul hu'
      have hht := (localRep_germ_isUnit_iff _ tsec r₁ htrep hbt).mp hu
      intro hm'
      rcases pt₁.isPrime.mem_or_mem hm' with ha | hb'
      · rcases pt₁.isPrime.mem_or_mem ha with ha1 | ha2
        · exact hq (pt₁.isPrime.mem_of_pow_mem m ha1)
        · exact hbt (pt₁.isPrime.mem_of_pow_mem m ha2)
      · exact hht hb'
  obtain ⟨f₀, g₀, hg₀, hf₀_iff, W₀, hW₀, hxW₀, hr₀⟩ := hrep₀ 0
  obtain ⟨f₁, g₁, hg₁, hf₁_imp, W₁, hW₁, hxW₁, hr₁⟩ := hrep₁
  have hf₀ : f₀ ∉ (pt₀ 0).asIdeal := hf₀_iff.mp (by dsimp only [pt₀]; rw [← hι₀ 0]; exact hx₀_Ws)
  let P₀ := coneLineHom r₀ t₀ f₀; let G₀ := coneLineHom r₀ t₀ g₀
  let F₁ := coneLineHom r₁ t₁ f₁; let G₁ := coneLineHom r₁ t₁ g₁
  have hnot0 : ∀ (r : Fin 10) (tr : Fin 3) (a : ConeAlg (tauSet r)),
      (coneLineHom r tr a).eval 0 = MvPolynomial.eval 0 (conePhi r a) := fun r tr a => by
    rw [coneLineHom_eval,
      show (fun i : Fin 3 => if i = tr then (0 : ℂ) else 0) = 0 by ext i; split_ifs <;> rfl]
  have hP₀_0 : P₀.eval 0 ≠ 0 := by rw [coneLineHom_eval]; exact hf₀
  have hG₀_0 : G₀.eval 0 ≠ 0 := by rw [coneLineHom_eval]; exact hg₀
  have hG₁_0 : G₁.eval 0 ≠ 0 := by rw [hnot0]; exact hg₁
  have hcross_same : ∀ (t : ℂ) (fc gc : ConeAlg (tauSet r₀)) (Wc : XPScheme.Opens)
      (hWc : Wc ≤ W) (hxc : chartOpenEmb r₀ (pt₀ t) ∈ Wc),
      gc ∉ (pt₀ t).asIdeal →
      IsLocalRep Wc (XPScheme.presheaf.map (homOfLE hWc).op s) r₀
        (coneMon (m • w₀) (inDualCone_nsmul m hw₀) * fc) gc →
      coneLineHom r₀ t₀ fc * G₀ = P₀ * coneLineHom r₀ t₀ gc := by
    intro t fc gc Wc hWc hxc hgc hrc
    have : IrreducibleSpace XPScheme := inferInstance
    obtain ⟨z, _, hz1, hz2⟩ :=
      PreirreducibleSpace.isPreirreducible_univ (Wc : Set XPScheme) (W₀ : Set XPScheme)
        Wc.2 W₀.2 ⟨_, trivial, hxc⟩ ⟨_, trivial, hxW₀⟩
    have hres_eq : XPScheme.presheaf.map (homOfLE (inf_le_left : Wc ⊓ W₀ ≤ Wc)).op
        (XPScheme.presheaf.map (homOfLE hWc).op s) =
        XPScheme.presheaf.map (homOfLE (inf_le_right : Wc ⊓ W₀ ≤ W₀)).op
          (XPScheme.presheaf.map (homOfLE hW₀).op s) := by
      rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Functor.map_comp,
        ← Functor.map_comp]; rfl
    have hlaur := localRep_cross_eq (inf_le_left : Wc ⊓ W₀ ≤ Wc) (inf_le_right : Wc ⊓ W₀ ≤ W₀)
      ⟨z, hz1, hz2⟩ hres_eq hrc hr₀
      (fun h => hgc (h ▸ Ideal.zero_mem _)) (fun h => hg₀ (h ▸ Ideal.zero_mem _))
    have hmon_ne : (AddMonoidAlgebra.single (m • w₀) (1 : ℂ) : Laur) ≠ 0 := fun h0 => by
      have := congrArg (fun f : Laur => f.coeff (m • w₀)) h0
      change (Finsupp.single _ (1 : ℂ)) _ = 0 at this; simp at this
    have hfc_eq : fc * g₀ = f₀ * gc := Subtype.ext (mul_left_cancel₀ hmon_ne (by
      change AddMonoidAlgebra.single (m • w₀) 1 * (fc.1 * g₀.1) =
        AddMonoidAlgebra.single (m • w₀) 1 * (f₀.1 * gc.1)
      have hl : (AddMonoidAlgebra.single (m • w₀) 1 * fc.1) * g₀.1 =
          (AddMonoidAlgebra.single (m • w₀) 1 * f₀.1) * gc.1 := hlaur
      simpa only [mul_assoc] using hl))
    have := congrArg (coneLineHom r₀ t₀) hfc_eq
    simpa only [map_mul, P₀, G₀] using this
  -- Every point of `P1` is either `p1Point 1 c _` or `p1Point 0 1 _`:
  have hrange_miss : (∃ c : ℂ, chartOpenEmb r₀ (pt₀ c) ∉ Ws) ∨ chartOpenEmb r₁ pt₁ ∉ Ws := by
    by_contra hall; push Not at hall
    let _ : IsClosedImmersion ι := hci
    refine not_range_subset_of_affineOpen ι Ws hWs_aff ?_
    rintro _ ⟨y, rfl⟩
    -- Note `y` is a homogeneous prime in `ℂ[X 0, X 1]`: either `y = p1Point 1 c`, `y = p1Point 0 1`,
    -- or `y` is the generic point `⟨⊥, _⟩` (which specializes to `p1Point 1 0 ∈ Ws`, so `y ∈ Ws` as `Ws` is open!!)!
    let _ : GradedRing P1Gr := MvPolynomial.gradedAlgebra
    by_cases hX0 : MvPolynomial.X (0 : Fin 2) ∈ y.asHomogeneousIdeal.toIdeal
    · -- `X 0 ∈ y`, `X 1 ∉ y`: `y = p1Point 0 1`!
      have hy_eq : y = p1Point 0 1 (Or.inr one_ne_zero) := ProjectiveSpectrum.ext <|
        HomogeneousIdeal.ext <| Ideal.ext fun P => by
          have hX1 : MvPolynomial.X (1 : Fin 2) ∉ y.asHomogeneousIdeal.toIdeal := fun hX1 =>
            y.not_irrelevant_le fun Q hQ => by
              -- decompose `Q` into `X 0, X 1`:
              have h0c : MvPolynomial.constantCoeff Q = 0 := by
                have hd0 : (DirectSum.decompose P1Gr Q 0 : MvPolynomial (Fin 2) ℂ) = 0 := hQ
                have hsum := (DirectSum.sum_support_decompose P1Gr Q).symm
                have hcc := congrArg MvPolynomial.constantCoeff hsum
                rw [map_sum] at hcc; rw [hcc]
                refine Finset.sum_eq_zero fun k _ => ?_
                by_cases hk : k = 0
                · subst hk; simp [hd0]
                · set R := ((DirectSum.decompose P1Gr Q k : P1Gr k) : MvPolynomial (Fin 2) ℂ)
                  rw [MvPolynomial.constantCoeff_eq]
                  by_contra hnz
                  have := (DirectSum.decompose P1Gr Q k).2 hnz
                  simp [Finsupp.weight_apply, Finsupp.sum] at this; omega
              have hgen : ∀ R : MvPolynomial (Fin 2) ℂ,
                  R - MvPolynomial.C (MvPolynomial.constantCoeff R) ∈
                    y.asHomogeneousIdeal.toIdeal := fun R =>
                MvPolynomial.induction_on
                  (motive := fun S => S - MvPolynomial.C (MvPolynomial.constantCoeff S) ∈
                    y.asHomogeneousIdeal.toIdeal) R
                  (fun z => by simp [MvPolynomial.constantCoeff_C])
                  (fun a b ha hb => by
                    have : a + b - MvPolynomial.C (MvPolynomial.constantCoeff (a + b)) =
                        (a - MvPolynomial.C (MvPolynomial.constantCoeff a)) +
                        (b - MvPolynomial.C (MvPolynomial.constantCoeff b)) := by
                      simp [map_add]; ring
                    rw [this]; exact Ideal.add_mem _ ha hb)
                  (fun a i _ => by
                    have hc0 : MvPolynomial.constantCoeff (a * MvPolynomial.X i) = 0 := by simp
                    rw [hc0, map_zero, sub_zero]
                    fin_cases i
                    · exact Ideal.mul_mem_left _ _ hX0
                    · exact Ideal.mul_mem_left _ _ hX1)
              simpa [h0c] using hgen Q
          -- Expand `P` in `X 0` and `X 1`: `P = X 0 * Q + ∑ k, C c_k * X 1 ^ k`!
          have hmod : ∃ q : Polynomial ℂ,
              P - Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) q ∈
                Ideal.span ({MvPolynomial.X 0} : Set (MvPolynomial (Fin 2) ℂ)) :=
            MvPolynomial.induction_on
              (motive := fun S => ∃ q : Polynomial ℂ,
                S - Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) q ∈
                  Ideal.span ({MvPolynomial.X 0} : Set (MvPolynomial (Fin 2) ℂ))) P
              (fun z => ⟨Polynomial.C z, by simp [MvPolynomial.algebraMap_eq]⟩)
              (fun a b ⟨qa, ha⟩ ⟨qb, hb⟩ => ⟨qa + qb, by
                have : a + b - Polynomial.aeval (MvPolynomial.X 1) (qa + qb) =
                    (a - Polynomial.aeval (MvPolynomial.X 1) qa) +
                    (b - Polynomial.aeval (MvPolynomial.X 1) qb) := by rw [map_add]; ring
                rw [this]; exact Ideal.add_mem _ ha hb⟩)
              (fun a i ⟨qa, ha⟩ => by
                fin_cases i
                · exact ⟨0, by simp [Ideal.mem_span_singleton]⟩
                · refine ⟨qa * Polynomial.X, ?_⟩
                  have : a * MvPolynomial.X 1 - Polynomial.aeval (MvPolynomial.X 1) (qa * Polynomial.X) =
                      (a - Polynomial.aeval (MvPolynomial.X 1) qa) * MvPolynomial.X 1 := by
                    rw [map_mul, Polynomial.aeval_X]; ring
                  change a * MvPolynomial.X 1 -
                    Polynomial.aeval (MvPolynomial.X 1) (qa * Polynomial.X) ∈ _
                  rw [this]; exact Ideal.mul_mem_right _ _ ha)
          obtain ⟨q, hq⟩ := hmod
          have hsub_y : P - Polynomial.aeval (MvPolynomial.X 1) q ∈ y.asHomogeneousIdeal.toIdeal := by
            rw [Ideal.mem_span_singleton] at hq; rcases hq with ⟨R, hR⟩
            rw [hR]; exact Ideal.mul_mem_right _ _ hX0
          have hsub_p : P - Polynomial.aeval (MvPolynomial.X 1) q ∈
              (p1Point 0 1 (Or.inr one_ne_zero)).asHomogeneousIdeal.toIdeal := by
            rw [Ideal.mem_span_singleton] at hq; rcases hq with ⟨R, hR⟩
            change p1Eval 0 1 (P - _) = 0; rw [hR, map_mul]
            have : p1Eval 0 1 (MvPolynomial.X 0) = 0 := by simp [p1Eval]
            rw [this, zero_mul]
          have hq_iff : Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) q ∈
              y.asHomogeneousIdeal.toIdeal ↔ q = 0 := by
            refine ⟨fun hm => ?_, fun h0 => by simp [h0]⟩
            by_contra hq0
            have hhom : ∀ k : ℕ,
                ((DirectSum.decompose P1Gr
                  (Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) q) k : P1Gr k) :
                  MvPolynomial (Fin 2) ℂ) =
                  MvPolynomial.C (q.coeff k) * MvPolynomial.X 1 ^ k := by
              intro k
              have hsum : Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) q =
                  ∑ j ∈ Finset.range (q.natDegree + 1),
                    MvPolynomial.C (q.coeff j) * MvPolynomial.X 1 ^ j := by
                conv_lhs => rw [q.as_sum_range, map_sum]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C,
                  MvPolynomial.algebraMap_eq, map_pow, Polynomial.aeval_X]
              rw [hsum]
              have hdec_sum : ∀ (S : Finset ℕ) (F : ℕ → MvPolynomial (Fin 2) ℂ),
                  DirectSum.decompose P1Gr (∑ j ∈ S, F j) =
                    ∑ j ∈ S, DirectSum.decompose P1Gr (F j) :=
                fun S F => Finset.induction_on S (DirectSum.decompose_zero P1Gr)
                  fun a t hat ih => by
                    rw [Finset.sum_insert hat, Finset.sum_insert hat,
                      DirectSum.decompose_add, ih]
              rw [hdec_sum]
              have hmem_j : ∀ j : ℕ,
                  MvPolynomial.C (q.coeff j) * MvPolynomial.X (1 : Fin 2) ^ j ∈ P1Gr j := fun j => by
                have hj : (MvPolynomial.X (1 : Fin 2) ^ j :
                    MvPolynomial (Fin 2) ℂ).IsHomogeneous j := by
                  have h := MvPolynomial.IsHomogeneous.pow
                    (MvPolynomial.isHomogeneous_X ℂ (1 : Fin 2)) j
                  rwa [one_mul] at h
                have hsm := Submodule.smul_mem (P1Gr j) (q.coeff j) hj
                rwa [Algebra.smul_def, MvPolynomial.algebraMap_eq] at hsm
              have hcoe : ∀ (S : Finset ℕ) (F : ℕ → DirectSum ℕ fun i => P1Gr i),
                  ((∑ j ∈ S, F j) k : MvPolynomial (Fin 2) ℂ) =
                    ∑ j ∈ S, (F j k : MvPolynomial (Fin 2) ℂ) :=
                fun S F => Finset.induction_on S rfl fun a t hat ih => by
                  rw [Finset.sum_insert hat, Finset.sum_insert hat, ← ih]; rfl
              rw [hcoe]
              by_cases hkr : k ∈ Finset.range (q.natDegree + 1)
              · rw [Finset.sum_eq_single k
                  (fun j _ hne => DirectSum.decompose_of_mem_ne P1Gr (hmem_j j) hne)
                  (fun h => absurd hkr h),
                  DirectSum.decompose_of_mem_same P1Gr (hmem_j k)]
              · rw [Finset.sum_eq_zero fun j hj =>
                  DirectSum.decompose_of_mem_ne P1Gr (hmem_j j) (fun h => hkr (by rwa [← h]))]
                have hgt : q.natDegree < k := by simp at hkr; omega
                rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, map_zero, zero_mul]
            obtain ⟨k, hqk⟩ : ∃ k, q.coeff k ≠ 0 :=
              ⟨q.natDegree, Polynomial.leadingCoeff_ne_zero.mpr hq0⟩
            have hkm : MvPolynomial.C (q.coeff k) * MvPolynomial.X 1 ^ k ∈
                y.asHomogeneousIdeal.toIdeal := by
              have := y.asHomogeneousIdeal.2 k hm
              rwa [hhom k] at this
            have hX1k : MvPolynomial.X (1 : Fin 2) ^ k ∈ y.asHomogeneousIdeal.toIdeal := by
              have := Ideal.mul_mem_left _ (MvPolynomial.C (q.coeff k)⁻¹) hkm
              rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hqk, map_one, one_mul] at this
            by_cases hk0 : k = 0
            · subst hk0; rw [pow_zero] at hX1k
              exact y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hX1k isUnit_one)
            · exact hX1 (y.isPrime.mem_of_pow_mem k hX1k)
          have hq_p : Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) q ∈
              (p1Point 0 1 (Or.inr one_ne_zero)).asHomogeneousIdeal.toIdeal ↔ q = 0 := by
            change p1Eval 0 1 (Polynomial.aeval (MvPolynomial.X 1) q) = 0 ↔ q = 0
            have heq : p1Eval 0 1 (Polynomial.aeval (MvPolynomial.X 1) q) = q := by
              conv_lhs => rw [q.as_sum_range, map_sum, map_sum]
              conv_rhs => rw [q.as_sum_range]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
                Polynomial.aeval_X, map_mul, map_pow, MvPolynomial.algebraMap_eq]
              simp [p1Eval, Polynomial.algebraMap_eq]
            rw [heq]
          calc P ∈ y.asHomogeneousIdeal.toIdeal
              ↔ Polynomial.aeval (MvPolynomial.X 1) q ∈ y.asHomogeneousIdeal.toIdeal :=
                ⟨fun h => by simpa using Ideal.sub_mem _ h hsub_y,
                 fun h => by simpa using Ideal.add_mem _ hsub_y h⟩
            _ ↔ q = 0 := hq_iff
            _ ↔ Polynomial.aeval (MvPolynomial.X 1) q ∈
                  (p1Point 0 1 (Or.inr one_ne_zero)).asHomogeneousIdeal.toIdeal := hq_p.symm
            _ ↔ P ∈ (p1Point 0 1 (Or.inr one_ne_zero)).asHomogeneousIdeal.toIdeal :=
                ⟨fun h => by simpa using Ideal.add_mem _ hsub_p h,
                 fun h => by simpa using Ideal.sub_mem _ h hsub_p⟩
      rw [hy_eq, hι₁]; exact hall.2
    · -- `y ∈ D₊(X 0) ≅ Spec (Polynomial ℂ)`: PID! Either `J = ⊥` or `J = span (X - C c)`!
      let eP := Proj.basicOpenIsoSpec P1Gr (MvPolynomial.X 0) (p1_X_mem 0) Nat.one_pos
      let py := eP.hom ⟨y, hX0⟩
      let cToP1Away : ℂ →+* Away P1Gr (MvPolynomial.X 0) :=
        (fromZeroRingHom P1Gr (Submonoid.powers (MvPolynomial.X (0 : Fin 2)))).comp
          (algebraMap ℂ (P1Gr 0))
      let x1Away : Away P1Gr (MvPolynomial.X 0) :=
        Away.mk P1Gr (p1_X_mem 0) 1 (MvPolynomial.X 1) (by simpa using p1_X_mem 1)
      let toPoly : Polynomial ℂ →+* Away P1Gr (MvPolynomial.X 0) :=
        Polynomial.eval₂RingHom cToP1Away x1Away
      let J : Ideal (Polynomial ℂ) := Ideal.comap toPoly py.asIdeal
      let _ : py.asIdeal.IsPrime := py.isPrime
      have hJp : J.IsPrime := Ideal.IsPrime.comap toPoly
      have hwt_eq : ∀ (k : ℕ) {R : MvPolynomial (Fin 2) ℂ}, R ∈ P1Gr k →
          ∀ {s : Fin 2 →₀ ℕ}, s ∈ R.support → s 0 + s 1 = k := fun k R hRk s hs => by
        have hw := hRk (MvPolynomial.mem_support_iff.mp hs)
        rw [Finsupp.weight_apply,
          Finsupp.sum_of_support_subset s (Finset.subset_univ _) _ (fun _ _ => rfl),
          Fin.sum_univ_two] at hw
        simpa using hw
      have hsub_le : ∀ c : ℂ, J ≤ RingHom.ker (Polynomial.evalRingHom c) →
          y.asHomogeneousIdeal.toIdeal ≤
            (p1Point 1 c (Or.inl one_ne_zero)).asHomogeneousIdeal.toIdeal := by
        intro c hJc P hP
        rw [← DirectSum.sum_support_decompose P1Gr P]
        refine Ideal.sum_mem _ fun k _ => ?_
        have hPk : ((DirectSum.decompose P1Gr P k : P1Gr k) : MvPolynomial (Fin 2) ℂ) ∈
            y.asHomogeneousIdeal.toIdeal := y.asHomogeneousIdeal.2 k hP
        set R := ((DirectSum.decompose P1Gr P k : P1Gr k) : MvPolynomial (Fin 2) ℂ)
        have hRk : R ∈ P1Gr k := (DirectSum.decompose P1Gr P k).2
        let qR : Polynomial ℂ :=
          ∑ s ∈ R.support, Polynomial.C (R.coeff s) * Polynomial.X ^ s 1
        have hR_eq : R = ∑ s ∈ R.support,
            MvPolynomial.C (R.coeff s) * MvPolynomial.X 0 ^ (k - s 1) * MvPolynomial.X 1 ^ s 1 := by
          conv_lhs => rw [R.as_sum]
          refine Finset.sum_congr rfl fun s hs => ?_
          have hwt : s 0 + s 1 = k := hwt_eq k hRk hs
          rw [MvPolynomial.monomial_eq,
            Finsupp.prod_of_support_subset s (Finset.subset_univ _) _ (fun _ _ => by simp),
            Fin.prod_univ_two, show k - s 1 = s 0 by omega, mul_assoc]
        have hval_sum : ∀ (S : Finset (Fin 2 →₀ ℕ))
            (F : (Fin 2 →₀ ℕ) → Away P1Gr (MvPolynomial.X 0)),
            (∑ s ∈ S, F s).val = ∑ s ∈ S, (F s).val := fun S F =>
          Finset.induction_on S HomogeneousLocalization.val_zero fun s t hst ih => by
            rw [Finset.sum_insert hst, Finset.sum_insert hst, HomogeneousLocalization.val_add, ih]
        have hto_qR : toPoly qR = Away.mk P1Gr (p1_X_mem 0) k R (by simpa using hRk) := by
          dsimp [qR]; rw [map_sum]
          rw [HomogeneousLocalization.ext_iff_val, hval_sum, Away.val_mk]
          conv_rhs => rw [hR_eq]
          let mkPow : (m : ℕ) → Submonoid.powers (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) :=
            fun m => ⟨(MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) ^ m, m, rfl⟩
          have hmk_sum : ∀ S : Finset (Fin 2 →₀ ℕ),
              (∑ s ∈ S, (toPoly (Polynomial.C (R.coeff s) * Polynomial.X ^ s 1)).val) =
              Localization.mk (∑ s ∈ S,
                MvPolynomial.C (R.coeff s) * MvPolynomial.X 0 ^ (k - s 1) *
                  MvPolynomial.X 1 ^ s 1) (mkPow k) := fun S =>
            Finset.induction_on S (by simp [Localization.mk_zero]) fun s t hst ih => by
              by_cases hsR : s ∈ R.support
              · have hle : s 1 ≤ k := by have := hwt_eq k hRk hsR; omega
                rw [Finset.sum_insert hst, Finset.sum_insert hst, ih, ← Localization.add_mk_self]
                congr 1
                have htp : toPoly (Polynomial.C (R.coeff s) * Polynomial.X ^ s 1) =
                    cToP1Away (R.coeff s) * x1Away ^ s 1 := by
                  simp [toPoly, Polynomial.eval₂_C]
                rw [htp, HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow]
                have hx1v : x1Away.val = Localization.mk (MvPolynomial.X 1) (mkPow 1) := rfl
                have halg : (cToP1Away (R.coeff s)).val =
                    Localization.mk (MvPolynomial.C (R.coeff s)) 1 := rfl
                rw [hx1v, halg, Localization.mk_pow, Localization.mk_mul,
                  Localization.mk_eq_mk_iff, Localization.r_iff_exists]
                refine ⟨1, ?_⟩
                change (1 : MvPolynomial (Fin 2) ℂ) *
                    (MvPolynomial.X 0 ^ k * (MvPolynomial.C (R.coeff s) * MvPolynomial.X 1 ^ s 1)) =
                  1 * ((1 * (MvPolynomial.X 0 ^ 1) ^ s 1) * (MvPolynomial.C (R.coeff s) *
                    MvPolynomial.X 0 ^ (k - s 1) * MvPolynomial.X 1 ^ s 1))
                have hxp : ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) ^ 1) ^ s 1 *
                    MvPolynomial.X 0 ^ (k - s 1) = MvPolynomial.X 0 ^ k := by
                  rw [pow_one, ← pow_add, Nat.add_sub_of_le hle]
                linear_combination MvPolynomial.C (R.coeff s) * MvPolynomial.X 1 ^ s 1 * hxp.symm
              · rw [Finset.sum_insert hst, Finset.sum_insert hst, ih,
                  MvPolynomial.notMem_support_iff.mp hsR, map_zero, zero_mul, map_zero,
                  HomogeneousLocalization.val_zero, zero_add, map_zero, zero_mul, zero_mul,
                  zero_add]
          exact hmk_sum R.support
        have hqJ : qR ∈ J := by
          change toPoly qR ∈ py.asIdeal; rw [hto_qR]
          have hRk1 : R * MvPolynomial.X 0 ∈ P1Gr (k + 1) :=
            SetLike.GradedMul.mul_mem hRk (p1_X_mem 0)
          have h1 : HomogeneousLocalization.Away.isLocalizationElem (p1_X_mem 0) hRk1 =
              Away.mk P1Gr (p1_X_mem 0) k R (by simpa using hRk) := by
            rw [HomogeneousLocalization.ext_iff_val]
            have hvl : (HomogeneousLocalization.Away.isLocalizationElem (p1_X_mem 0) hRk1).val =
                Localization.mk ((R * MvPolynomial.X 0) ^ 1)
                  (⟨(MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) ^ (k + 1), k + 1, rfl⟩ :
                    Submonoid.powers (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ)) := rfl
            rw [hvl, Away.val_mk, pow_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
            exact ⟨(1 : Submonoid.powers (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ)),
              by dsimp; rw [pow_succ]; ring⟩
          rw [← h1]
          have hpre := SetLike.ext_iff.mp
            (Proj.awayι_preimage_basicOpen P1Gr (p1_X_mem 0) Nat.one_pos hRk1 (Nat.succ_pos k)) py
          by_contra hnm
          have hy_eq : Proj.awayι P1Gr (MvPolynomial.X 0) (p1_X_mem 0) Nat.one_pos py = y :=
            congrArg Subtype.val (scheme_iso_inv_hom_apply eP.symm ⟨y, hX0⟩)
          have hb : y ∈ Proj.basicOpen P1Gr (R * MvPolynomial.X 0) :=
            hy_eq ▸ hpre.mpr (show py ∈ PrimeSpectrum.basicOpen _ from hnm)
          exact hb (Ideal.mul_mem_right _ _ hPk)
        have hqc : qR.eval c = 0 := hJc hqJ
        change p1Eval 1 c R = 0
        rw [hR_eq, map_sum]
        have hevR : ∑ s ∈ R.support, p1Eval 1 c
            (MvPolynomial.C (R.coeff s) * MvPolynomial.X 0 ^ (k - s 1) * MvPolynomial.X 1 ^ s 1) =
            Polynomial.C (qR.eval c) * Polynomial.X ^ k := by
          simp only [qR, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun s hs => ?_
          have hle : s 1 ≤ k := by have := hwt_eq k hRk hs; omega
          have he0 : p1Eval 1 c (MvPolynomial.X 0) = Polynomial.X := by simp [p1Eval]
          have he1 : p1Eval 1 c (MvPolynomial.X 1) = Polynomial.C c * Polynomial.X := by simp [p1Eval]
          have hec : p1Eval 1 c (MvPolynomial.C (R.coeff s)) = Polynomial.C (R.coeff s) := by
            simp [p1Eval, Polynomial.algebraMap_eq]
          rw [map_mul, map_mul, map_pow, map_pow, hec, he0, he1, mul_pow, ← Polynomial.C_pow]
          have hxp : (Polynomial.X : Polynomial ℂ) ^ (k - s 1) * Polynomial.X ^ s 1 =
              Polynomial.X ^ k := by rw [← pow_add, Nat.sub_add_cancel hle]
          rw [Polynomial.C_mul]; linear_combination
            Polynomial.C (R.coeff s) * Polynomial.C (c ^ s 1) * hxp
        rw [hevR, hqc, map_zero, zero_mul]
      obtain ⟨c, hJc⟩ : ∃ c : ℂ, J ≤ RingHom.ker (Polynomial.evalRingHom c) := by
        by_cases hbot : J = ⊥
        · exact ⟨0, by rw [hbot]; exact bot_le⟩
        · obtain ⟨p, hp⟩ := (IsPrincipalIdealRing.principal J).principal
          have hp0 : p ≠ 0 := fun h => hbot (by simp [hp, h])
          have hpd : p.degree ≠ 0 := fun hd => by
            rw [Polynomial.eq_C_of_degree_eq_zero hd] at hp hp0
            have hc0 : p.coeff 0 ≠ 0 := fun h => hp0 (by simp [h])
            exact hJp.ne_top (by
              rw [hp, Ideal.span_singleton_eq_top]
              exact IsUnit.map Polynomial.C (Units.mk0 _ hc0).isUnit)
          obtain ⟨c, hc⟩ := IsAlgClosed.exists_root p hpd
          refine ⟨c, ?_⟩
          rw [hp, Ideal.span_singleton_le_iff_mem]; exact hc
      have hle_y := hsub_le c hJc
      -- `y` specializes to `p1Point 1 c`, hence `p1Point 1 c ∈ ι ⁻¹ᵁ Ws ⟹ y ∈ ι ⁻¹ᵁ Ws`!
      have hpc_in : p1Point 1 c (Or.inl one_ne_zero) ∈ ι ⁻¹ᵁ Ws := by
        change ι _ ∈ Ws; rw [hι₀ c]; exact hall.1 c
      have hspec : y ⤳ p1Point 1 c (Or.inl one_ne_zero) := by
        rw [specializes_iff_forall_closed]
        intro Z hZ hyZ
        obtain ⟨I, rfl⟩ := (ProjectiveSpectrum.isClosed_iff_zeroLocus _ Z).mp hZ
        exact (show (I : Set (MvPolynomial (Fin 2) ℂ)) ⊆ y.asHomogeneousIdeal.toIdeal from hyZ).trans hle_y
      exact hspec.mem_open (ι ⁻¹ᵁ Ws).2 hpc_in
  have hd_pos : 0 < (m : ℤ) * δ := by
    refine wall_poly_degree_pos P₀ G₀ F₁ G₁ ((m : ℤ) * δ) hP₀_0 hG₀_0 hG₁_0
      (fun c => by
        obtain ⟨fc, gc, hgc, _, Wc, hWc, hxc, hrc⟩ := hrep₀ c
        exact ⟨coneLineHom r₀ t₀ fc, coneLineHom r₀ t₀ gc,
          by rw [coneLineHom_eval]; exact hgc, hcross_same c fc gc Wc hWc hxc hgc hrc⟩)
      (?_) (fun u hu => ?_)
    · rcases hrange_miss with ⟨c, hcn⟩ | h1n
      · left; refine ⟨c, fun Fc Gc hGc hrel => ?_⟩
        obtain ⟨fc, gc, hgc, hfc_iff, Wc, hWc, hxc, hrc⟩ := hrep₀ c
        have hfc0 : (coneLineHom r₀ t₀ fc).eval c = 0 := by
          rw [coneLineHom_eval]; exact not_not.mp (mt hfc_iff.mpr hcn)
        have hgc_nz : (coneLineHom r₀ t₀ gc).eval c ≠ 0 := by rw [coneLineHom_eval]; exact hgc
        have hrel2 := hcross_same c fc gc Wc hWc hxc hgc hrc
        have hcross : Fc * coneLineHom r₀ t₀ gc = coneLineHom r₀ t₀ fc * Gc :=
          mul_right_cancel₀ (show G₀ ≠ 0 from fun h => hG₀_0 (by simp [h])) (by
            calc Fc * coneLineHom r₀ t₀ gc * G₀ = (Fc * G₀) * coneLineHom r₀ t₀ gc := by ring
              _ = (P₀ * coneLineHom r₀ t₀ gc) * Gc := by rw [hrel]; ring
              _ = coneLineHom r₀ t₀ fc * Gc * G₀ := by rw [← hrel2]; ring)
        have hev := congrArg (Polynomial.eval c) hcross
        rw [Polynomial.eval_mul, Polynomial.eval_mul, hfc0, zero_mul] at hev
        exact (mul_eq_zero.mp hev).resolve_right hgc_nz
      · right
        by_contra hF1_nz
        rw [hnot0] at hF1_nz
        -- actually prove `f₁ ∉ pt₁.asIdeal → chartOpenEmb r₁ pt₁ ∈ Ws`:
        exact h1n (by
          -- We also know `f₁ = q^m * bt^m * ht`, so `f₁ ∉ pt₁ ⟹ ht ∉ pt₁ ⟹ germ isUnit ⟹ ∈ Ws`!
          let x := chartOpenEmb r₁ pt₁
          have hxW : x ∈ W := hp₀W x (by dsimp only [x, pt₁]; rw [← hι₁]; exact hι_p₀ _)
          obtain ⟨i, hxi⟩ := TopologicalSpace.Opens.mem_iSup.mp
            (show x ∈ iSup D.U by rw [D.hcov]; trivial)
          obtain ⟨tsec, htsec⟩ := hsec i
          obtain ⟨q, b, hq, hb, hDrep⟩ := hD₁ i hxi
          obtain ⟨ht, bt, hbt, htrep⟩ := exists_localRep (W ⊓ D.U i) tsec r₁ pt₁ ⟨hxW, hxi⟩
          have hDres := localRep_res (inf_le_right : W ⊓ D.U i ≤ D.U i) (D.f i) r₁ hDrep bt htrep.choose
          have hDpow := localRep_pow _ _ r₁ hDres m hm
          have hprod := localRep_mul _ _ _ r₁ hDpow htrep
          have hsec_eq : (XPScheme.presheaf.map (homOfLE (inf_le_right : W ⊓ D.U i ≤ D.U i)).op
              (D.f i)) ^ m * tsec =
              XPScheme.presheaf.map (homOfLE (inf_le_left : W ⊓ D.U i ≤ W)).op s := htsec.symm
          rw [hsec_eq] at hprod
          have hnum : (coneMon w₁ hw₁ * q * bt) ^ m * ht =
              coneMon (m • w₁) (inDualCone_nsmul m hw₁) * (q ^ m * bt ^ m * ht) := by
            rw [mul_pow, mul_pow, coneMon_pow]; ring
          rw [hnum] at hprod
          have hres_eq : XPScheme.presheaf.map (homOfLE (inf_le_left : (W ⊓ D.U i) ⊓ W₁ ≤ W ⊓ D.U i)).op
              (XPScheme.presheaf.map (homOfLE (inf_le_left : W ⊓ D.U i ≤ W)).op s) =
              XPScheme.presheaf.map (homOfLE (inf_le_right : (W ⊓ D.U i) ⊓ W₁ ≤ W₁)).op
                (XPScheme.presheaf.map (homOfLE hW₁).op s) := by
            rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Functor.map_comp,
              ← Functor.map_comp]; rfl
          have hg'_nm : (b * bt) ^ m * bt ∉ pt₁.asIdeal := fun hm' => by
            rcases pt₁.isPrime.mem_or_mem hm' with ha | hb'
            · rcases pt₁.isPrime.mem_or_mem (pt₁.isPrime.mem_of_pow_mem m ha) with h1 | h2
              · exact hb h1
              · exact hbt h2
            · exact hbt hb'
          have hlaur := localRep_cross_eq (inf_le_left : (W ⊓ D.U i) ⊓ W₁ ≤ W ⊓ D.U i)
            (inf_le_right : (W ⊓ D.U i) ⊓ W₁ ≤ W₁) ⟨x, ⟨hxW, hxi⟩, hxW₁⟩ hres_eq hprod hr₁
            (fun h => hg'_nm (h ▸ Ideal.zero_mem _)) (fun h => hg₁ (h ▸ Ideal.zero_mem _))
          have hmon_ne : (AddMonoidAlgebra.single (m • w₁) (1 : ℂ) : Laur) ≠ 0 := fun h0 => by
            have := congrArg (fun f : Laur => f.coeff (m • w₁)) h0
            change (Finsupp.single _ (1 : ℂ)) _ = 0 at this; simp at this
          have hfeq : (q ^ m * bt ^ m * ht) * g₁ = f₁ * ((b * bt) ^ m * bt) :=
            Subtype.ext (mul_left_cancel₀ hmon_ne (by
              have hl : (AddMonoidAlgebra.single (m • w₁) 1 * (q ^ m * bt ^ m * ht).1) * g₁.1 =
                  (AddMonoidAlgebra.single (m • w₁) 1 * f₁.1) * ((b * bt) ^ m * bt).1 := hlaur
              change AddMonoidAlgebra.single (m • w₁) 1 * ((q ^ m * bt ^ m * ht).1 * g₁.1) =
                AddMonoidAlgebra.single (m • w₁) 1 * (f₁.1 * ((b * bt) ^ m * bt).1)
              simpa only [mul_assoc] using hl))
          have hht_nm : ht ∉ pt₁.asIdeal := fun hhtm => by
            have : f₁ * ((b * bt) ^ m * bt) ∈ pt₁.asIdeal :=
              hfeq ▸ Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hhtm)
            exact (pt₁.isPrime.mem_or_mem this).elim hF1_nz hg'_nm
          change x ∈ (Ws : Set XPScheme); rw [hWs]
          exact ⟨hxW, i, hxi, tsec, htsec, (localRep_germ_isUnit_iff _ tsec r₁ htrep hbt).mpr hht_nm⟩)
    · have : IrreducibleSpace XPScheme := inferInstance
      obtain ⟨z, _, hz1, hz0⟩ :=
        PreirreducibleSpace.isPreirreducible_univ (W₁ : Set XPScheme) (W₀ : Set XPScheme)
          W₁.2 W₀.2 ⟨_, trivial, hxW₁⟩ ⟨_, trivial, hxW₀⟩
      have hres_eq : XPScheme.presheaf.map (homOfLE (inf_le_left : W₁ ⊓ W₀ ≤ W₁)).op
          (XPScheme.presheaf.map (homOfLE hW₁).op s) =
          XPScheme.presheaf.map (homOfLE (inf_le_right : W₁ ⊓ W₀ ≤ W₀)).op
            (XPScheme.presheaf.map (homOfLE hW₀).op s) := by
        rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Functor.map_comp,
          ← Functor.map_comp]; rfl
      have hlaur := localRep_cross_eq (inf_le_left : W₁ ⊓ W₀ ≤ W₁) (inf_le_right : W₁ ⊓ W₀ ≤ W₀)
        ⟨z, hz1, hz0⟩ hres_eq hr₁ hr₀
        (fun h => hg₁ (h ▸ Ideal.zero_mem _)) (fun h => hg₀ (h ▸ Ideal.zero_mem _))
      have hm_diff : m • w₀ - m • w₁ = ((m : ℤ) * δ) • (mP r₀ - mP r₁) := by
        have hns : ∀ (k : ℕ) (v : Vec), k • v = (k : ℤ) • v := fun k v => natCast_zsmul v k
        rw [hns, hns, ← smul_sub, hdiff, smul_smul]
      exact laur_line_eval_eq r₀ r₁ t₀ t₁ (m • w₀) (m • w₁) ((m : ℤ) * δ)
        (inDualCone_nsmul m hw₀) (inDualCone_nsmul m hw₁) hm_diff
        hstep₀ hstep₁ huni₀ huni₁ hsum_rays f₀ g₀ f₁ g₁ hlaur u hu
  have hm_pos : (0 : ℤ) < (m : ℤ) := by omega
  exact pos_of_mul_pos_right hd_pos hm_pos.le

end Mo310242

/-- Disproof of the conjecture: the projective birational toric contraction `fMor : X' ⟶ X` onto
the projective quadric cone `X` over `ℂ` has pure divisorial exceptional locus `Exc(fMor)` equal to
the support of the effective Cartier divisor `E₀`, yet no effective Cartier divisor `D` with support
`Exc(fMor)` is `fMor`-anti-ample. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_310242.main) := by
  intro hmain
  open AlgebraicGeometry CategoryTheory Opposite OMA.S_mo_310242 Mo310242 in
  obtain ⟨D, hD_supp, α, V, hVcov, _, hVamp⟩ :=
    hmain ℂ XPScheme XScheme sXP sX fMor fMor_over inferInstance inferInstance
      (polyToSpec_isProper LP) (polyToSpec_isProper LX) fMor_isProjective fMor_isBirational
      ⟨E₀, E₀_support⟩
  obtain ⟨a, hp₀a⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (show p₀ ∈ iSup V by rw [hVcov]; trivial)
  have hp₀W : ∀ x : XPScheme, fMor x = p₀ → x ∈ fMor ⁻¹ᵁ V a := fun x hx => by
    change fMor x ∈ V a; rwa [hx]
  obtain ⟨a₁, k₂, hD0, hD5, hD3, hD2⟩ := divisor_monomial_factor D hD_supp
  obtain ⟨hw0, hw5, hw3, hw2, hdiff1, hdiff2⟩ := wDiv_props a₁ k₂
  obtain ⟨ι₁, hci₁, hι₁_p₀, hι₁_0, hι₁_5⟩ := wall1_exists
  obtain ⟨ι₂, hci₂, hι₂_p₀, hι₂_3, hι₂_2⟩ := wall2_exists
  have hfn0 : ∀ t : ℂ, (fun i : Fin 3 => if i = 0 then t else 0) = ![t, 0, 0] := fun t => by
    ext i; fin_cases i <;> simp
  have hfn1 : ∀ t : ℂ, (fun i : Fin 3 => if i = 1 then t else 0) = ![0, t, 0] := fun t => by
    ext i; fin_cases i <;> simp
  -- Wall curve `C₁` forces `2 * k₂ < a₁`:
  obtain ⟨m₁, s₁, Ws₁, hm₁, hsec₁, hWs₁, hx₁, haff₁⟩ :=
    hVamp a (ι₁ (p1Point 1 0 (Or.inl one_ne_zero))) (hp₀W _ (hι₁_p₀ _))
  have hd1 : 0 < (a₁ : ℤ) - 2 * (k₂ : ℤ) :=
    wall_forces_delta_pos D (fMor ⁻¹ᵁ V a) hp₀W 0 5 0 2 (wDiv a₁ k₂ 0) (wDiv a₁ k₂ 1)
      ((a₁ : ℤ) - 2 * (k₂ : ℤ)) hw0 hw5 hdiff1 ι₁ hci₁ hι₁_p₀ hι₁_0 hι₁_5
      (fun t i hxi => by rw [hfn0] at hxi ⊢; exact hD0 t i hxi) hD5
      (fun t => by fin_cases t <;> simp [mP, tau, ray, dot])
      (fun t => by fin_cases t <;> simp [mP, tau, ray, dot])
      (fun u _ hz => by
        have h1 := hz 1 (by simp); have h2 := hz 2 (by simp)
        simp [tau, ray, dot] at h1 h2 ⊢
        ext i; fin_cases i <;> (simp [mP]; try omega))
      (fun u _ hz => by
        have h0 := hz 0 (by simp); have h1 := hz 1 (by simp)
        simp [tau, ray, dot] at h0 h1 ⊢
        ext i; fin_cases i <;> (simp [mP]; try omega))
      (fun u₀ u₁ hu₀ hu₁ hor k hk => by
        have a1 := hu₀ (ray (tau 0 1)) (by simp [tauSet])
        have a2 := hu₀ (ray (tau 0 2)) (by simp [tauSet])
        have b0 := hu₁ (ray (tau 5 0)) (by simp [tauSet])
        have b1 := hu₁ (ray (tau 5 1)) (by simp [tauSet])
        have h4 : dot (u₀ + u₁) (ray 4) = 0 := by rw [hk]; simp [mP, ray, dot]
        have h5 : dot (u₀ + u₁) (ray 5) = 0 := by rw [hk]; simp [mP, ray, dot]; ring
        rw [dot_add_left] at h4 h5
        change 0 ≤ dot u₀ (ray 5) at a1; change 0 ≤ dot u₀ (ray 4) at a2
        change 0 ≤ dot u₁ (ray 4) at b0; change 0 ≤ dot u₁ (ray 5) at b1
        rcases hor with ⟨t, hne, hp⟩ | ⟨t, hne, hp⟩
        · fin_cases t
          · exact hne rfl
          · change 0 < dot u₀ (ray 5) at hp; omega
          · change 0 < dot u₀ (ray 4) at hp; omega
        · fin_cases t
          · change 0 < dot u₁ (ray 4) at hp; omega
          · change 0 < dot u₁ (ray 5) at hp; omega
          · exact hne rfl)
      m₁ hm₁ s₁ Ws₁ hsec₁ hWs₁ hx₁ haff₁
  -- Wall curve `C₂` forces `a₁ < 2 * k₂`:
  obtain ⟨m₂, s₂, Ws₂, hm₂, hsec₂, hWs₂, hx₂, haff₂⟩ :=
    hVamp a (ι₂ (p1Point 1 0 (Or.inl one_ne_zero))) (hp₀W _ (hι₂_p₀ _))
  have hd2 : 0 < 2 * (k₂ : ℤ) - (a₁ : ℤ) :=
    wall_forces_delta_pos D (fMor ⁻¹ᵁ V a) hp₀W 3 2 1 2 (wDiv a₁ k₂ 2) (wDiv a₁ k₂ 3)
      (2 * (k₂ : ℤ) - (a₁ : ℤ)) hw3 hw2 hdiff2 ι₂ hci₂ hι₂_p₀ hι₂_3 hι₂_2
      (fun t i hxi => by rw [hfn1] at hxi ⊢; exact hD3 t i hxi) hD2
      (fun t => by fin_cases t <;> simp [mP, tau, ray, dot])
      (fun t => by fin_cases t <;> simp [mP, tau, ray, dot])
      (fun u _ hz => by
        have h0 := hz 0 (by simp); have h2 := hz 2 (by simp)
        simp [tau, ray, dot] at h0 h2 ⊢
        ext i; fin_cases i <;> (simp [mP]; try omega))
      (fun u _ hz => by
        have h0 := hz 0 (by simp); have h1 := hz 1 (by simp)
        simp [tau, ray, dot] at h0 h1 ⊢
        ext i; fin_cases i <;> (simp [mP]; try omega))
      (fun u₀ u₁ hu₀ hu₁ hor k hk => by
        have a0 := hu₀ (ray (tau 3 0)) (by simp [tauSet])
        have a2 := hu₀ (ray (tau 3 2)) (by simp [tauSet])
        have b0 := hu₁ (ray (tau 2 0)) (by simp [tauSet])
        have b1 := hu₁ (ray (tau 2 1)) (by simp [tauSet])
        have h2 : dot (u₀ + u₁) (ray 2) = 0 := by rw [hk]; simp [mP, ray, dot]
        have h6 : dot (u₀ + u₁) (ray 6) = 0 := by rw [hk]; simp [mP, ray, dot]; ring
        rw [dot_add_left] at h2 h6
        change 0 ≤ dot u₀ (ray 2) at a0; change 0 ≤ dot u₀ (ray 6) at a2
        change 0 ≤ dot u₁ (ray 2) at b0; change 0 ≤ dot u₁ (ray 6) at b1
        rcases hor with ⟨t, hne, hp⟩ | ⟨t, hne, hp⟩
        · fin_cases t
          · change 0 < dot u₀ (ray 2) at hp; omega
          · exact hne rfl
          · change 0 < dot u₀ (ray 6) at hp; omega
        · fin_cases t
          · change 0 < dot u₁ (ray 2) at hp; omega
          · change 0 < dot u₁ (ray 6) at hp; omega
          · exact hne rfl)
      m₂ hm₂ s₂ Ws₂ hsec₂ hWs₂ hx₂ haff₂
  omega
