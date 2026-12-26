import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R3_H4_R1
import Mathlib

/-! Bound the first-cohomology kernel by rational two-torsion via fixed primary points. -/

-- Credit: @bigdegenenergy
-- The cocycle and short Weierstrass calculations follow the related R3 descent proofs.

namespace OMA.P_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R3_H4_R1_H1

open CategoryTheory Limits ContinuousCohomology TopRep ContRepresentation EllipticCurveRank
open WeierstrassCurve Filter
open scoped Classical Topology

noncomputable section

private abbrev GalQ := Field.absoluteGaloisGroup ℚ

local instance (W : Affine ℚ) : DiscreteTopology W.galoisRepresentation.V := ⟨rfl⟩

private abbrev idG := ContinuousMonoidHom.id (Field.absoluteGaloisGroup ℚ)
private abbrev ρ (W : Affine ℚ) := W.galoisRepresentation.ρ
private abbrev K (W : Affine ℚ) (m : ℕ) : AddSubgroup W.galoisRepresentation.V := (nsmulAddMonoidHom m).ker
private abbrev rep (W : Affine ℚ) (m : ℕ) : TopRep ℤ (Field.absoluteGaloisGroup ℚ) := of <| ContRepresentation.ofMonoidHom
    (MonoidHom.mk ⟨fun σ ↦ ⟨(AddMonoidHom.mk ⟨fun P ↦ ⟨ρ W σ P.1,
      (by change m • ρ W σ P.1 = 0; rw [← map_nsmul, show m • P.1 = 0 from P.2, map_zero])⟩,
      Subtype.ext (map_zero _)⟩ (fun _ _ ↦ Subtype.ext (map_add _ _ _)) : K W m →+ K W m).toIntLinearMap,
      continuous_of_discreteTopology⟩,
      (by ext P; change ρ W 1 P.1 = P.1; simp)⟩
      (fun σ τ ↦ by ext P; change ρ W (σ * τ) P.1 = ρ W σ (ρ W τ P.1); simp))

private def primaryTwoRep (W : Affine ℚ) : TopRep ℤ (Field.absoluteGaloisGroup ℚ) :=
  let V := W.galoisRepresentation
  letI : DiscreteTopology V.V := ⟨rfl⟩
  let I : Ideal ℤ := Ideal.span {(2 : ℤ)}
  of <| ContRepresentation.ofMonoidHom
    (MonoidHom.mk ⟨fun σ ↦ ⟨Ideal.primaryComponent.map I (V.ρ σ).toLinearMap,
      continuous_of_discreteTopology⟩,
      (by ext P; change V.ρ 1 P.1 = P.1; simp)⟩
      (fun σ τ ↦ by ext P; change V.ρ (σ * τ) P.1 = V.ρ σ (V.ρ τ P.1); simp))

private abbrev primary (W : Affine ℚ) :=
  Ideal.primaryComponent W.galoisRepresentation.V (Ideal.span {(2 : ℤ)})

private lemma mem_primary_of_killed (W : Affine ℚ) (n : ℕ)
    (x : W.galoisRepresentation.V) (hx : (2 ^ n : ℕ) • x = 0) :
    x ∈ primary W := by
  apply (Ideal.primaryComponent_mem _ _ x).2
  refine ⟨n, ?_⟩
  rw [Submodule.mem_torsionBySet_iff]
  intro a
  have ha : a.1 ∈ Ideal.span {(2 : ℤ) ^ n} := by
    rw [← Ideal.span_singleton_pow]
    exact a.2
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp ha
  change a.1 • x = 0
  rw [hb, mul_comm, mul_smul]
  have hz : (2 : ℤ) ^ n • x = 0 := by exact_mod_cast hx
  rw [hz, smul_zero]

private def toPrimary (W : Affine ℚ) (n : ℕ) : res idG (rep W (2 ^ n)) ⟶ primaryTwoRep W :=
  ofHom ⟨⟨(AddMonoidHom.mk ⟨fun P ↦ ⟨P.1, mem_primary_of_killed W n P.1 P.2⟩,
    Subtype.ext rfl⟩ (fun _ _ ↦ Subtype.ext rfl) :
    K W (2 ^ n) →+ primary W).toIntLinearMap, continuous_of_discreteTopology⟩,
    fun _ ↦ by ext P; rfl⟩

private abbrev toPrimaryH1 (W : Affine ℚ) (n : ℕ) :=
  (map idG (toPrimary W n) 1).hom.toAddMonoidHom

private def shortModel (A B : ℚ) : Affine ℚ := ⟨0, 0, 0, A, B⟩

private lemma y_eq_zero_of_two_nsmul_eq_zero {A B x y : ℚ}
    {h : (shortModel A B).Nonsingular x y}
    (h2 : (2 : ℕ) • Affine.Point.some x y h = 0) : y = 0 := by
  rw [two_nsmul, add_eq_zero_iff_eq_neg, Affine.Point.neg_some, Affine.Point.some.injEq] at h2
  have hy : y = -y := by
    simpa [shortModel, Affine.negY] using h2.2
  linarith

private lemma nonsingular_zero_scale {A B C D u x : ℚ} (hu : u ≠ 0)
    (hC : C = u ^ 2 * A) (hD : D = u ^ 3 * B)
    (h : (shortModel A B).Nonsingular x 0) :
    (shortModel C D).Nonsingular (u * x) 0 := by
  rw [Affine.nonsingular_iff', Affine.equation_iff] at h ⊢
  simp only [shortModel, zero_mul, add_zero, zero_sub, sq, mul_zero] at h ⊢
  rw [hC, hD]
  constructor
  · linear_combination u ^ 3 * h.1
  · rcases h.2 with hx | hy
    · left
      have hne := mul_ne_zero (pow_ne_zero 2 hu) hx
      convert hne using 1
      ring
    · exfalso
      exact hy (by ring)

private lemma two_nsmul_some_zero {A B x : ℚ} (h : (shortModel A B).Nonsingular x 0) :
    (2 : ℕ) • Affine.Point.some x 0 h = 0 := by
  rw [two_nsmul, add_eq_zero_iff_eq_neg, Affine.Point.neg_some, Affine.Point.some.injEq]
  exact ⟨rfl, by simp [shortModel, Affine.negY]⟩

private def twoTorsionMap {A B C D u : ℚ} (hu : u ≠ 0)
    (hC : C = u ^ 2 * A) (hD : D = u ^ 3 * B) :
    {P : (shortModel A B).Point // (2 : ℕ) • P = 0} →
      {P : (shortModel C D).Point // (2 : ℕ) • P = 0}
  | ⟨.zero, _⟩ => ⟨.zero, nsmul_zero 2⟩
  | ⟨.some x y h, h2⟩ =>
      have hy : y = 0 := y_eq_zero_of_two_nsmul_eq_zero h2
      ⟨.some (u * x) 0 (nonsingular_zero_scale hu hC hD (hy ▸ h)), two_nsmul_some_zero _⟩

private def twoTorsionEquiv {A B C D u : ℚ} (hu : u ≠ 0)
    (hC : C = u ^ 2 * A) (hD : D = u ^ 3 * B) :
    {P : (shortModel A B).Point // (2 : ℕ) • P = 0} ≃
      {P : (shortModel C D).Point // (2 : ℕ) • P = 0} :=
  have hA : A = u⁻¹ ^ 2 * C := by rw [hC]; field_simp [hu]
  have hB : B = u⁻¹ ^ 3 * D := by rw [hD]; field_simp [hu]
  { toFun := twoTorsionMap hu hC hD
    invFun := twoTorsionMap (inv_ne_zero hu) hA hB
    left_inv := by
      rintro ⟨P, h2⟩
      cases P with
      | zero => rfl
      | some x y h =>
        have hy : y = 0 := y_eq_zero_of_two_nsmul_eq_zero h2
        apply Subtype.ext
        simp only [twoTorsionMap, Affine.Point.some.injEq]
        exact ⟨by field_simp [hu], hy.symm⟩
    right_inv := by
      rintro ⟨P, h2⟩
      cases P with
      | zero => rfl
      | some x y h =>
        have hy : y = 0 := y_eq_zero_of_two_nsmul_eq_zero h2
        apply Subtype.ext
        simp only [twoTorsionMap, Affine.Point.some.injEq]
        exact ⟨by field_simp [hu], hy.symm⟩ }

private lemma card_twoTorsion_quadraticTwist (E : RatEllipticCurve) (d : ℤ) (hd : d ≠ 0) :
    Nat.card {P : (E.quadraticTwist d).Point // (2 : ℕ) • P = 0} =
      Nat.card {P : E.toWeierstrass.Point // (2 : ℕ) • P = 0} := by
  have hu : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  unfold RatEllipticCurve.quadraticTwist RatEllipticCurve.toWeierstrass
  exact (Nat.card_congr (twoTorsionEquiv (A := (E.A : ℚ)) (B := (E.B : ℚ))
    (u := (d : ℚ)) hu (by ring) (by ring))).symm

private lemma torsion_finite (E : RatEllipticCurve) :
    Finite {P : E.toWeierstrass.Point // (2 : ℕ) • P = 0} := by
  let W := E.toWeierstrass
  let f : Polynomial ℚ := Polynomial.X ^ 3 + Polynomial.C (E.A : ℚ) * Polynomial.X +
    Polynomial.C (E.B : ℚ)
  have hf : f ≠ 0 := by
    intro h
    have hc := congrArg (fun p : Polynomial ℚ ↦ p.coeff 3) h
    simp only [f, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero] at hc
    norm_num at hc
  haveI : Finite {x : ℚ // f.eval x = 0} :=
    (f.finite_setOfPred_isRoot hf).to_subtype
  have hy {x y : ℚ} {h : W.Nonsingular x y}
      (ht : (2 : ℕ) • Affine.Point.some x y h = 0) : y = 0 := by
    rw [two_nsmul, add_eq_zero_iff_eq_neg, Affine.Point.neg_some, Affine.Point.some.injEq] at ht
    have hyy : y = -y := by
      simpa [W, RatEllipticCurve.toWeierstrass, Affine.negY] using ht.2
    linarith
  have hr {x : ℚ} (h : W.Nonsingular x 0) : f.eval x = 0 := by
    have he := (W.equation_iff x 0).mp h.1
    simp [W, RatEllipticCurve.toWeierstrass] at he
    simpa [f] using he.symm
  let emb : {P : W.Point // (2 : ℕ) • P = 0} → Option {x : ℚ // f.eval x = 0} :=
    fun
    | ⟨.zero, _⟩ => none
    | ⟨.some x y h, ht⟩ => some ⟨x, hr ((hy ht) ▸ h)⟩
  refine Finite.of_injective emb ?_
  rintro ⟨_ | ⟨x, y, h⟩, hx⟩ ⟨_ | ⟨x', y', h'⟩, hx'⟩ he
  · rfl
  · cases he
  · cases he
  · apply Subtype.ext
    rw [Affine.Point.some.injEq]
    exact ⟨congrArg Subtype.val (Option.some.inj he), (hy hx).trans (hy hx').symm⟩

section Complex

variable {k : Type u} [Ring k] [TopologicalSpace k]
  (K : CochainComplex (TopModuleCat.{w} k) ℕ) (i : ℕ)

theorem iCycles_injective : Function.Injective (K.iCycles i) := by
  let e := IsLimit.conePointUniqueUpToIso (K.cyclesIsKernel i (i + 1) (by simp))
    (TopModuleCat.isLimitKer (K.d i (i + 1)))
  have he : CategoryStruct.comp e.hom (TopModuleCat.kerι (K.d i (i + 1))) = K.iCycles i :=
    IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero
  intro a b h
  have key (a) : (e.hom a).1 = K.iCycles i a :=
    (TopModuleCat.kerι_apply _ _).symm.trans
      ((ConcreteCategory.comp_apply _ _ _).symm.trans (ConcreteCategory.congr_hom he a))
  have h1 : e.hom a = e.hom b := Subtype.ext ((key a).trans (h.trans (key b).symm))
  calc a = e.inv (e.hom a) := by
        rw [← ConcreteCategory.comp_apply, e.hom_inv_id, ConcreteCategory.id_apply]
    _ = e.inv (e.hom b) := by rw [h1]
    _ = b := by rw [← ConcreteCategory.comp_apply, e.hom_inv_id, ConcreteCategory.id_apply]

theorem d_iCycles (z : K.cycles i) : K.d i (i + 1) (K.iCycles i z) = 0 :=
  ConcreteCategory.congr_hom (K.iCycles_d i (i + 1)) z

theorem iCycles_toCycles (b : K.X i) :
    K.iCycles (i + 1) (K.toCycles i (i + 1) b) = K.d i (i + 1) b :=
  ConcreteCategory.congr_hom (K.toCycles_i i (i + 1)) b

theorem homologyπ_toCycles (b : K.X i) : K.homologyπ (i + 1) (K.toCycles i (i + 1) b) = 0 :=
  ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ i (i + 1)) b

section

variable (e' : K.homology (i + 1) ≅ TopModuleCat.coker (K.toCycles i (i + 1)))
  (he' : CategoryStruct.comp (K.homologyπ (i + 1)) e'.hom =
    TopModuleCat.cokerπ (K.toCycles i (i + 1)))

include he' in
private theorem surj_aux : Function.Surjective (K.homologyπ (i + 1)) := by
  intro x
  obtain ⟨z, hz⟩ := TopModuleCat.cokerπ_surjective (K.toCycles i (i + 1)) (e'.hom x)
  refine ⟨z, ?_⟩
  have h1 : e'.hom (K.homologyπ (i + 1) z) = e'.hom x := (ConcreteCategory.congr_hom he' z).trans hz
  calc K.homologyπ (i + 1) z = e'.inv (e'.hom (K.homologyπ (i + 1) z)) := by
        rw [← ConcreteCategory.comp_apply e'.hom, e'.hom_inv_id, ConcreteCategory.id_apply]
    _ = e'.inv (e'.hom x) := by rw [h1]
    _ = x := by rw [← ConcreteCategory.comp_apply, e'.hom_inv_id, ConcreteCategory.id_apply]

include he' in
private theorem zero_aux (z : K.cycles (i + 1)) (h : K.homologyπ (i + 1) z = 0) :
    ∃ b : K.X i, K.toCycles i (i + 1) b = z := by
  have h1 : (K.toCycles i (i + 1)).hom.range.mkQ z = e'.hom (K.homologyπ (i + 1) z) :=
    (ConcreteCategory.congr_hom he' z).symm
  rw [h, map_zero] at h1
  have h2 : z ∈ (K.toCycles i (i + 1)).hom.range := (Submodule.Quotient.mk_eq_zero _).mp h1
  exact h2

end

private noncomputable def cokerIso :
    K.homology (i + 1) ≅ TopModuleCat.coker (K.toCycles i (i + 1)) :=
  IsColimit.coconePointUniqueUpToIso (K.homologyIsCokernel i (i + 1) (by simp))
    (TopModuleCat.isColimitCoker (K.toCycles i (i + 1)))

private theorem cokerIso_spec :
    CategoryStruct.comp (K.homologyπ (i + 1)) (cokerIso K i).hom =
      TopModuleCat.cokerπ (K.toCycles i (i + 1)) :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (K.homologyIsCokernel i (i + 1) (by simp))
    (TopModuleCat.isColimitCoker (K.toCycles i (i + 1))) WalkingParallelPair.one

theorem homologyπ_surjective : Function.Surjective (K.homologyπ (i + 1)) :=
  surj_aux K i _ (cokerIso_spec K i)

theorem exists_toCycles_of_homologyπ_eq_zero (z : K.cycles (i + 1))
    (h : K.homologyπ (i + 1) z = 0) : ∃ b : K.X i, K.toCycles i (i + 1) b = z :=
  zero_aux K i _ (cokerIso_spec K i) z h

end Complex

section Rep

open TopRep ContRepresentation ContinuousCohomology

variable {k : Type u} {G H : Type v} [Ring k] [TopologicalSpace k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

variable (X : TopRep k G)

theorem inv₀ (b : (homogeneousCochains X).X 0) (g x : G) :
    X.ρ g (b.1 (g⁻¹ * x)) = b.1 x :=
  DFunLike.congr_fun (b.2 g) x

theorem d₀_apply (b : (homogeneousCochains X).X 0) (x y : G) :
    (((homogeneousCochains X).d 0 1).hom b).1 x y = b.1 y - b.1 x := by
  rw [homogeneousCochains.d_apply]
  rfl

theorem d₁_apply (s : (homogeneousCochains X).X 1) (x y z : G) :
    (((homogeneousCochains X).d 1 2).hom s).1 x y z = s.1 y z - (s.1 x z - s.1 x y) := by
  rw [homogeneousCochains.d_apply]
  rfl

/-- The inhomogeneous cocycle `σ ↦ F(1)(σ)` attached to a degree-one cycle. -/
private noncomputable def inhom (z : cocycles X 1) : G → X :=
  fun σ ↦ ((homogeneousCochains X).iCycles 1 z).1 1 σ

variable {X}

theorem cochain_eq (z : cocycles X 1) (x y : G) :
    ((homogeneousCochains X).iCycles 1 z).1 x y = inhom X z y - inhom X z x := by
  have h := d_iCycles (homogeneousCochains X) 1 z
  have h2 := d₁_apply X ((homogeneousCochains X).iCycles 1 z) 1 x y
  have h3 : (((homogeneousCochains X).d 1 2).hom ((homogeneousCochains X).iCycles 1 z)).1 1 x y
      = 0 := congrArg (fun t ↦ t.1 1 x y) h
  rw [h3] at h2
  show _ = ((homogeneousCochains X).iCycles 1 z).1 1 y - ((homogeneousCochains X).iCycles 1 z).1 1 x
  exact (sub_eq_zero.mp h2.symm)

theorem inhom_sub (z z' : cocycles X 1) (σ : G) :
    inhom X (z - z') σ = inhom X z σ - inhom X z' σ := by
  show ((homogeneousCochains X).iCycles 1 (z - z')).1 1 σ = _
  rw [map_sub]
  rfl

theorem inhom_zero (σ : G) : inhom X (0 : cocycles X 1) σ = 0 := by
  show ((homogeneousCochains X).iCycles 1 0).1 1 σ = _
  rw [map_zero]
  rfl

theorem inhom_nsmul (n : ℕ) (z : cocycles X 1) (σ : G) :
    inhom X (n • z) σ = n • inhom X z σ := by
  show ((homogeneousCochains X).iCycles 1 (n • z)).1 1 σ = _
  rw [map_nsmul]
  rfl

/-- A cycle whose class vanishes has a principal inhomogeneous cocycle. -/
theorem inhom_of_π_eq_zero (z : cocycles X 1) (h : π X 1 z = 0) :
    ∃ a : X, ∀ σ, inhom X z σ = X.ρ σ a - a := by
  obtain ⟨b, hb⟩ := exists_toCycles_of_homologyπ_eq_zero (homogeneousCochains X) 0 z h
  refine ⟨b.1 1, fun σ ↦ ?_⟩
  have h1 : (homogeneousCochains X).iCycles 1 z = (homogeneousCochains X).d 0 1 b := by
    rw [← hb]
    exact iCycles_toCycles _ 0 b
  have h2 := inv₀ X b σ σ
  rw [inv_mul_cancel] at h2
  show ((homogeneousCochains X).iCycles 1 z).1 1 σ = _
  rw [h1, h2]
  exact d₀_apply X b 1 σ

/-- A cycle with principal inhomogeneous cocycle has vanishing class. The degree-zero cochain
`σ ↦ σ a` is continuous because it equals `inhom z + a`. -/
theorem π_eq_zero_of_inhom (z : cocycles X 1) (a : X) (h : ∀ σ, inhom X z σ = X.ρ σ a - a) :
    π X 1 z = 0 := by
  let f : C(G, X) := ((homogeneousCochains X).iCycles 1 z).1 1 + ContinuousMap.const G a
  have hf (σ : G) : f σ = X.ρ σ a := by
    show inhom X z σ + a = _
    rw [h σ]
    abel
  have hmem : f ∈ ((resolution' X).X 0).ρ.invariants := by
    intro g
    ext x
    show X.ρ g (f (g⁻¹ * x)) = f x
    have hm : X.ρ g (X.ρ (g⁻¹ * x) a) = X.ρ (g * (g⁻¹ * x)) a := by
      rw [map_mul X.ρ g (g⁻¹ * x)]; rfl
    rw [hf, hf, hm, mul_inv_cancel_left]
  let b : (homogeneousCochains X).X 0 := ⟨f, hmem⟩
  have hb : (homogeneousCochains X).toCycles 0 1 b = z := by
    apply iCycles_injective
    rw [iCycles_toCycles (homogeneousCochains X) 0 b]
    apply Subtype.ext
    ext x y
    rw [cochain_eq z x y, h, h]
    refine (d₀_apply X b x y).trans ?_
    show f y - f x = _
    rw [hf, hf]
    abel
  rw [← hb]
  exact homologyπ_toCycles _ 0 b

theorem π_one_surjective (X : TopRep k G) (x : continuousCohomology 1 X) :
    ∃ z : cocycles X 1, π X 1 z = x :=
  homologyπ_surjective (homogeneousCochains X) 0 x

end Rep

private lemma inhom_cocyclesMap_id {k G : Type} [Ring k] [TopologicalSpace k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {X Y : TopRep k G}
    (f : TopRep.res (ContinuousMonoidHom.id G : G →* G) X ⟶ Y)
    (z : cocycles X 1) (σ : G) :
    inhom Y (cocyclesMap (ContinuousMonoidHom.id G) f 1 z) σ = f.hom (inhom X z σ) := by
  have h := ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i (cochainsMap (ContinuousMonoidHom.id G) f) 1) z
  show ((homogeneousCochains Y).iCycles 1
    (cocyclesMap (ContinuousMonoidHom.id G) f 1 z)).1 1 σ = _
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
  rw [h]
  rfl

private lemma map_π_id {k G : Type} [Ring k] [TopologicalSpace k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {X Y : TopRep k G}
    (f : TopRep.res (ContinuousMonoidHom.id G : G →* G) X ⟶ Y)
    (z : cocycles X 1) :
    ContinuousCohomology.map (ContinuousMonoidHom.id G) f 1 (π X 1 z) =
      π Y 1 (cocyclesMap (ContinuousMonoidHom.id G) f 1 z) :=
  ConcreteCategory.congr_hom (π_map (ContinuousMonoidHom.id G) f 1) z

section Orbit

variable {K : Type*} [Field K] {E : Affine K}

private theorem coordinate_locallyConstant (x : AlgebraicClosure K) :
    IsLocallyConstant (fun σ : Gal(AlgebraicClosure K/K) ↦ σ x) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro σ
  have ho := stabilizer_isOpen_of_isIntegral (K := K) x
  have hc : Continuous (fun τ : Gal(AlgebraicClosure K/K) ↦ σ⁻¹ * τ) := continuous_const.mul continuous_id
  have h := (ho.preimage hc).mem_nhds (x := σ) (by simp)
  filter_upwards [h] with τ ht
  change ((σ⁻¹ * τ) x) = x at ht
  simpa using congrArg σ ht

theorem geometricOrbit_locallyConstant (P : Affine.Point (E⁄(AlgebraicClosure K))) :
    IsLocallyConstant (fun σ : Field.absoluteGaloisGroup K ↦ Affine.Point.map (W' := E) σ.toAlgHom P) := by
  cases P with
  | zero => exact IsLocallyConstant.const _
  | some x y h =>
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro σ
    filter_upwards [(coordinate_locallyConstant x).eventually_eq σ,(coordinate_locallyConstant y).eventually_eq σ] with τ hx hy
    simp only [Affine.Point.map_some,Affine.Point.some.injEq]
    exact ⟨hx,hy⟩

end Orbit

private def cycleKernelIso (X : TopRep ℤ GalQ) :
    cocycles X 1 ≅ TopModuleCat.ker ((homogeneousCochains X).d 1 2) :=
  IsLimit.conePointUniqueUpToIso ((homogeneousCochains X).cyclesIsKernel 1 2 (by simp))
    (TopModuleCat.isLimitKer ((homogeneousCochains X).d 1 2))

private lemma cycleKernelIso_inv (X : TopRep ℤ GalQ)
    (p : TopModuleCat.ker ((homogeneousCochains X).d 1 2)) :
    (homogeneousCochains X).iCycles 1 ((cycleKernelIso X).inv p) = p.1 := by
  have h := IsLimit.conePointUniqueUpToIso_inv_comp
    ((homogeneousCochains X).cyclesIsKernel 1 2 (by simp))
    (TopModuleCat.isLimitKer ((homogeneousCochains X).d 1 2)) WalkingParallelPair.zero
  exact ConcreteCategory.congr_hom h p

private lemma inhom_injective (X : TopRep ℤ GalQ) : Function.Injective (inhom X) := by
  intro z z' h
  apply iCycles_injective (homogeneousCochains X) 1
  apply Subtype.ext
  ext σ τ
  rw [cochain_eq, cochain_eq, h]

private lemma inhom_add (X : TopRep ℤ GalQ) (z z' : cocycles X 1) (σ : GalQ) :
    inhom X (z + z') σ = inhom X z σ + inhom X z' σ := by
  show ((homogeneousCochains X).iCycles 1 (z + z')).1 1 σ = _
  rw [map_add]
  rfl

private abbrev FixedMultiple (W : Affine ℚ) (m : ℕ) (q : W.galoisRepresentation.V) :=
  ∀ σ : GalQ, ρ W σ (m • q) = m • q

private def divCochain (W : Affine ℚ) (m : ℕ) (q : W.galoisRepresentation.V)
    (hq : FixedMultiple W m q) : (homogeneousCochains (rep W m)).X 1 := by
  have hc : Continuous (fun σ : GalQ => ρ W σ q) :=
    (IsLocallyConstant.continuous (geometricOrbit_locallyConstant (E := W) q) :
      Continuous (fun σ : GalQ => (ρ W σ q : W.galoisRepresentation.V)))
  have hmem (st : GalQ × GalQ) : ρ W st.2 q - ρ W st.1 q ∈ K W m := by
    change m • (ρ W st.2 q - ρ W st.1 q) = 0
    rw [smul_sub, ← map_nsmul, hq, ← map_nsmul, hq, sub_self]
  let F : C(GalQ × GalQ, K W m) :=
    ⟨fun st => ⟨ρ W st.2 q - ρ W st.1 q, hmem st⟩,
      ((hc.comp continuous_snd).sub (hc.comp continuous_fst)).subtype_mk hmem⟩
  refine ⟨F.curry, fun g => ?_⟩
  apply ContinuousMap.ext
  intro s
  apply ContinuousMap.ext
  intro t
  apply Subtype.ext
  change ρ W g (ρ W (g⁻¹ * t) q - ρ W (g⁻¹ * s) q) = ρ W t q - ρ W s q
  rw [map_sub]
  have hm (x : GalQ) : ρ W g (ρ W (g⁻¹ * x) q) = ρ W x q := by
    have e := congrArg (fun f => f q) (map_mul (ρ W) g (g⁻¹ * x))
    rw [mul_inv_cancel_left] at e
    exact e.symm
  rw [hm, hm]

private def divCycle (W : Affine ℚ) (m : ℕ) (q : W.galoisRepresentation.V)
    (hq : FixedMultiple W m q) : cocycles (rep W m) 1 := by
  let b := divCochain W m q hq
  refine (cycleKernelIso (rep W m)).inv ⟨b, ?_⟩
  apply Subtype.ext
  ext r s t
  refine (congrArg Subtype.val (d₁_apply (rep W m) b r s t)).trans ?_
  change (ρ W t q - ρ W s q) - ((ρ W t q - ρ W r q) - (ρ W s q - ρ W r q)) = 0
  abel

private lemma inhom_divCycle (W : Affine ℚ) (m : ℕ) (q : W.galoisRepresentation.V)
    (hq : FixedMultiple W m q) (σ : GalQ) :
    (inhom (rep W m) (divCycle W m q hq) σ).1 = ρ W σ q - q := by
  change (((homogeneousCochains (rep W m)).iCycles 1 (divCycle W m q hq)).1 1 σ).1 = _
  unfold divCycle
  rw [cycleKernelIso_inv]
  change ρ W σ q - ρ W 1 q = _
  simp

private abbrev divClass (W : Affine ℚ) (m : ℕ) (q : W.galoisRepresentation.V)
    (hq : FixedMultiple W m q) := π (rep W m) 1 (divCycle W m q hq)

private lemma divClass_eq (W : Affine ℚ) {m : ℕ} {q r : W.galoisRepresentation.V}
    (hq : FixedMultiple W m q) (hr : FixedMultiple W m r) (he : m • q = m • r) :
    divClass W m q hq = divClass W m r hr := by
  let a : K W m := ⟨q - r, by change m • (q - r) = 0; rw [smul_sub, he, sub_self]⟩
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply π_eq_zero_of_inhom _ a
  intro σ
  apply Subtype.ext
  rw [inhom_sub]
  change (inhom (rep W m) (divCycle W m q hq) σ).1 -
    (inhom (rep W m) (divCycle W m r hr) σ).1 = ρ W σ (q - r) - (q - r)
  rw [inhom_divCycle, inhom_divCycle, map_sub]
  abel

private lemma divClass_add (W : Affine ℚ) {m : ℕ} {q r : W.galoisRepresentation.V}
    (hq : FixedMultiple W m q) (hr : FixedMultiple W m r)
    (hs : FixedMultiple W m (q + r)) :
    divClass W m (q + r) hs = divClass W m q hq + divClass W m r hr := by
  rw [← map_add]
  apply congrArg (π (rep W m) 1)
  apply inhom_injective
  funext σ
  apply Subtype.ext
  rw [inhom_add]
  change (inhom (rep W m) (divCycle W m (q + r) hs) σ).1 =
    (inhom (rep W m) (divCycle W m q hq) σ).1 +
      (inhom (rep W m) (divCycle W m r hr) σ).1
  rw [inhom_divCycle, inhom_divCycle, inhom_divCycle, map_add]
  abel

def rationalMap (W : Affine ℚ) : W.Point →+ W.galoisRepresentation.V :=
  Affine.Point.baseChange (W' := W) ℚ (AlgebraicClosure ℚ)

theorem rationalMap_injective (W : Affine ℚ) : Function.Injective (rationalMap W) :=
  Affine.Point.map_injective (W' := W) (Algebra.ofId ℚ (AlgebraicClosure ℚ))

private theorem coordinate_of_fixed {F : Type*} [Field F] [CharZero F] (x : AlgebraicClosure F)
    (h : ∀ σ : Field.absoluteGaloisGroup F, σ.toAlgHom x = x) :
    ∃ a : F, algebraMap F (AlgebraicClosure F) a = x := by
  have : IsGalois F (AlgebraicClosure F) := IsGalois.mk
  exact (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr h

theorem rationalMap_of_fixed (W : Affine ℚ) (P : W.galoisRepresentation.V)
    (h : ∀ σ : GalQ, W.galoisRepresentation.ρ σ P = P) :
    ∃ Q, rationalMap W Q = P := by
  change (W.baseChange (AlgebraicClosure ℚ)).Point at P
  cases P with
  | zero => exact ⟨0, map_zero _⟩
  | some x y hxy =>
    have hxyσ (σ : GalQ) : σ.toAlgHom x = x ∧ σ.toAlgHom y = y := by
      exact Affine.Point.some.inj (h σ)
    obtain ⟨a, rfl⟩ := coordinate_of_fixed x
      (fun σ => (hxyσ σ).1)
    obtain ⟨b, rfl⟩ := coordinate_of_fixed y
      (fun σ => (hxyσ σ).2)
    let hom := Algebra.ofId ℚ (AlgebraicClosure ℚ)
    have hQ : W.Nonsingular a b :=
      (W.baseChange_nonsingular hom.injective a b).mp hxy
    exact ⟨.some a b hQ, rfl⟩

private theorem torsion_image_bound {G A : Type*} [AddCommGroup G] [AddCommGroup A]
    (f : G →+ A) (hsurj : Function.Surjective f) (hG : IsAddTorsion G)
    (hA : ∀ a : A, (2 : ℕ) • a = 0)
    [Finite (nsmulAddMonoidHom (α := G) 2).ker] :
    Finite A ∧ Nat.card A ≤ Nat.card (nsmulAddMonoidHom (α := G) 2).ker := by
  classical
  let T := (nsmulAddMonoidHom (α := G) 2).ker
  have bound {n : ℕ} (e : Fin n ↪ A) : n ≤ Nat.card T := by
    choose lift hlift using fun i : Fin n ↦ hsurj (e i)
    let S := AddSubgroup.closure (Set.range lift)
    haveI : AddGroup.FG S := AddGroup.closure_finite_fg (Set.range lift)
    haveI : Finite S := AddCommGroup.finite_of_fg_isAddTorsion S fun x ↦ by
      obtain ⟨m, hm, hx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (hG x.1)
      exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m, hm, Subtype.ext hx⟩
    let g := f.comp S.subtype
    let dbl : S →+ S := nsmulAddMonoidHom 2
    have hle : dbl.range ≤ g.ker := by
      rintro _ ⟨x, rfl⟩
      change g (2 • x) = 0
      rw [map_nsmul]
      exact hA _
    let gq := QuotientAddGroup.lift dbl.range g.rangeRestrict
      (fun x hx ↦ Subtype.ext (hle hx))
    have hgq : Function.Surjective gq := by
      intro x
      obtain ⟨y, hy⟩ := x.2
      exact ⟨QuotientAddGroup.mk y, Subtype.ext hy⟩
    have hidx := Nat.card_le_card_of_surjective gq hgq
    change Nat.card g.range ≤ dbl.range.index at hidx
    rw [AddSubgroup.index_range] at hidx
    have hcard : Nat.card g.range ≤ Nat.card T :=
      hidx.trans (Nat.card_le_card_of_injective
        (fun x : dbl.ker ↦ (⟨x.1.1, congrArg Subtype.val x.2⟩ : T))
        (fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun t : T ↦ t.1) h))))
    let j (i : Fin n) : g.range :=
      ⟨e i, ⟨⟨lift i, AddSubgroup.subset_closure (Set.mem_range_self i)⟩, hlift i⟩⟩
    have hj : Function.Injective j := fun _ _ h ↦ e.injective (congrArg Subtype.val h)
    haveI : Finite g.range := Finite.of_surjective g.rangeRestrict g.rangeRestrict_surjective
    exact (by simpa using Nat.card_le_card_of_injective j hj : n ≤ Nat.card g.range).trans hcard
  haveI : Finite A := by
    by_contra h
    letI := not_finite_iff_infinite.mp h
    exact (Nat.not_succ_le_self (Nat.card T)) (bound (Fin.valEmbedding.trans (Infinite.natEmbedding A)))
  exact ⟨inferInstance, bound (Finite.equivFin A).symm.toEmbedding⟩

private def fixedPrimary (W : Affine ℚ) : AddSubgroup (primary W) where
  carrier := {x | ∀ σ : GalQ, ρ W σ x.1 = x.1}
  zero_mem' := fun σ ↦ map_zero (ρ W σ)
  add_mem' {a b} ha hb := fun σ ↦ by
    change ρ W σ (a.1 + b.1) = a.1 + b.1
    rw [map_add, ha σ, hb σ]
  neg_mem' {a} ha := fun σ ↦ by
    change ρ W σ (-a.1) = -a.1
    rw [map_neg, ha σ]

private abbrev liftable (W : Affine ℚ) :=
  (nsmulAddMonoidHom (α := primary W) 2).range ⊓ fixedPrimary W

private def liftPt (W : Affine ℚ) (x : liftable W) : primary W :=
  x.2.1.choose

private lemma liftPt_spec (W : Affine ℚ) (x : liftable W) :
    (2 : ℕ) • (liftPt W x).1 = x.1.1 :=
  congrArg Subtype.val x.2.1.choose_spec

private lemma liftPt_fixed (W : Affine ℚ) (x : liftable W) :
    FixedMultiple W 2 (liftPt W x).1 := by
  intro σ
  rw [liftPt_spec]
  exact x.2.2 σ

private lemma class_of_primary (W : Affine ℚ) (q : primary W)
    (hq : FixedMultiple W 2 q.1) : toPrimaryH1 W 1 (divClass W 2 q.1 hq) = 0 := by
  change map idG (toPrimary W 1) 1 (π _ 1 _) = 0
  rw [map_π_id]
  apply π_eq_zero_of_inhom _ q
  intro σ
  rw [inhom_cocyclesMap_id]
  apply Subtype.ext
  exact inhom_divCycle W 2 q.1 hq σ

private def liftableToKernel (W : Affine ℚ) : liftable W →+ (toPrimaryH1 W 1).ker where
  toFun x := ⟨divClass W 2 (liftPt W x).1 (liftPt_fixed W x),
    class_of_primary W (liftPt W x) (liftPt_fixed W x)⟩
  map_zero' := by
    apply Subtype.ext
    have hzero : FixedMultiple W 2 0 := by simp [FixedMultiple]
    change divClass W 2 (liftPt W 0).1 (liftPt_fixed W 0) = 0
    rw [divClass_eq W (liftPt_fixed W 0) hzero (by rw [liftPt_spec, nsmul_zero]; rfl)]
    apply π_eq_zero_of_inhom _ 0
    intro σ
    apply Subtype.ext
    rw [inhom_divCycle]
    simp
  map_add' x y := by
    apply Subtype.ext
    have ha : FixedMultiple W 2 ((liftPt W x).1 + (liftPt W y).1) := by
      intro σ
      rw [nsmul_add, map_add, liftPt_fixed, liftPt_fixed]
    change divClass W 2 (liftPt W (x + y)).1 (liftPt_fixed W (x + y)) = _
    rw [divClass_eq W (liftPt_fixed W (x + y)) ha (by
          rw [nsmul_add, liftPt_spec, liftPt_spec, liftPt_spec]
          rfl)]
    exact divClass_add W (liftPt_fixed W x) (liftPt_fixed W y) ha

private lemma liftableToKernel_surjective (W : Affine ℚ) :
    Function.Surjective (liftableToKernel W) := by
  intro a
  obtain ⟨z, hz⟩ := π_one_surjective (rep W 2) a.1
  have h0 : π (primaryTwoRep W) 1 (cocyclesMap idG (toPrimary W 1) 1 z) = 0 := by
    rw [← map_π_id]
    exact (congrArg (toPrimaryH1 W 1) hz).trans a.2
  obtain ⟨q, hq⟩ := inhom_of_π_eq_zero _ h0
  have he (σ : GalQ) : (inhom (rep W 2) z σ).1 = ρ W σ q.1 - q.1 := by
    specialize hq σ
    rw [inhom_cocyclesMap_id] at hq
    exact congrArg Subtype.val hq
  have hp : FixedMultiple W 2 q.1 := by
    intro σ
    have hh : (2 : ℕ) • (inhom (rep W 2) z σ).1 = 0 := (inhom (rep W 2) z σ).2
    rw [he, nsmul_sub, ← map_nsmul] at hh
    exact sub_eq_zero.mp hh
  let q' : primary W := q
  let x : liftable W := ⟨(2 : ℕ) • q', ⟨⟨q', rfl⟩, by
    change FixedMultiple W 2 q'.1
    exact hp⟩⟩
  refine ⟨x, Subtype.ext ?_⟩
  change divClass W 2 (liftPt W x).1 (liftPt_fixed W x) = a.1
  rw [divClass_eq W (liftPt_fixed W x) hp (by rw [liftPt_spec]; rfl), ← hz]
  apply congrArg (π (rep W 2) 1)
  apply inhom_injective
  funext σ
  apply Subtype.ext
  rw [inhom_divCycle, he]

private lemma cohom_two_torsion (W : Affine ℚ) (a : continuousCohomology 1 (rep W 2)) :
    (2 : ℕ) • a = 0 := by
  obtain ⟨z, rfl⟩ := π_one_surjective (rep W 2) a
  rw [← map_nsmul]
  suffices h : (2 : ℕ) • z = 0 by rw [h, map_zero]
  apply inhom_injective
  funext σ
  rw [inhom_nsmul, inhom_zero]
  exact Subtype.ext (inhom (rep W 2) z σ).2

private lemma liftable_torsion (W : Affine ℚ) : IsAddTorsion (liftable W) := by
  intro x
  obtain ⟨n, hn⟩ := (Ideal.primaryComponent_mem _ _ x.1.1).mp x.1.2
  have hm : (2 : ℤ) ^ n ∈ (Ideal.span {(2 : ℤ)}) ^ n := by
    rw [Ideal.span_singleton_pow]
    exact Ideal.subset_span rfl
  have hx := (Submodule.mem_torsionBySet_iff _ _).mp hn ⟨_, hm⟩
  have hx' : (2 ^ n : ℕ) • x.1.1 = 0 := by exact_mod_cast hx
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2 ^ n, by positivity,
    Subtype.ext (Subtype.ext hx')⟩

private theorem kernel_bound (E : RatEllipticCurve) (d : ℤ) (hd : d ≠ 0) :
    Finite (toPrimaryH1 (E.quadraticTwist d) 1).ker ∧
    Nat.card (toPrimaryH1 (E.quadraticTwist d) 1).ker ≤
      Nat.card {P : E.toWeierstrass.Point // (2 : ℕ) • P = 0} := by
  let W := E.quadraticTwist d
  let T := (nsmulAddMonoidHom (α := liftable W) 2).ker
  let U := {P : W.Point // (2 : ℕ) • P = 0}
  have hcard_eq : Nat.card U =
      Nat.card {P : E.toWeierstrass.Point // (2 : ℕ) • P = 0} :=
    card_twoTorsion_quadraticTwist E d hd
  haveI : Finite U := Nat.finite_of_card_ne_zero (by
    haveI := torsion_finite E
    letI : Nonempty {P : E.toWeierstrass.Point // (2 : ℕ) • P = 0} := ⟨⟨0, nsmul_zero 2⟩⟩
    rw [hcard_eq]
    exact Nat.card_pos.ne')
  have hRat (t : T) : ∃ P : U, rationalMap W P.1 = t.1.1.1 := by
    obtain ⟨P, hP⟩ := rationalMap_of_fixed W t.1.1.1 t.1.2.2
    have hp : (2 : ℕ) • P = 0 := rationalMap_injective W (by
      rw [map_nsmul, hP, map_zero]
      exact congrArg (fun t : liftable W ↦ t.1.1) t.2)
    exact ⟨⟨P, hp⟩, hP⟩
  choose f hf using hRat
  have hf_inj : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    rw [← hf x, ← hf y, h]
  haveI := Finite.of_injective f hf_inj
  obtain ⟨hfinite, hle⟩ := torsion_image_bound (liftableToKernel W)
    (liftableToKernel_surjective W) (liftable_torsion W) (fun a ↦ Subtype.ext (cohom_two_torsion W a.1))
  exact ⟨hfinite, hle.trans ((Nat.card_le_card_of_injective f hf_inj).trans_eq hcard_eq)⟩

end
end OMA.P_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R3_H4_R1_H1

theorem OMA.solution : OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R3_H4_R1.H1 := by
  intro E d hd
  exact OMA.P_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R3_H4_R1_H1.kernel_bound E d hd
