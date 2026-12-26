import OMAStatements.S_mo_259123

namespace OMA.S_mo_259123.Proof

open CategoryTheory Rep groupCohomology

-- ============================================================================
-- Part 1: Existence of a normalized S-equivariant retraction ρ : G → S
-- ============================================================================

private def rightCosetSetoid {G : Type} [Group G] (S : Subgroup G) : Setoid G where
  r g₁ g₂ := g₁ * g₂⁻¹ ∈ S
  iseqv :=
    { refl := fun g => by
        rw [mul_inv_cancel]
        exact S.one_mem
      symm := fun {g₁ g₂} h => by
        have h' := S.inv_mem h
        simpa [mul_inv_rev, inv_inv] using h'
      trans := fun {g₁ g₂ g₃} h₁ h₂ => by
        have h' := S.mul_mem h₁ h₂
        simpa [mul_assoc] using h' }

private lemma exists_normalized_retraction {G : Type} [Group G] (S : Subgroup G) :
    ∃ ρ : G → S, ρ 1 = 1 ∧ ∀ (s : S) (g : G), ρ (s.1 * g) = s * ρ g := by
  classical
  let _ : Setoid G := rightCosetSetoid S
  let q : G → Quotient (rightCosetSetoid S) := Quotient.mk (rightCosetSetoid S)
  let rep : Quotient (rightCosetSetoid S) → G := fun c =>
    if c = q 1 then 1 else Quotient.out c
  have hrep : ∀ c, q (rep c) = c := by
    intro c
    by_cases hc : c = q 1
    · simp [rep, hc]
    · simp only [rep, hc, ↓reduceIte]
      exact Quotient.out_eq c
  have hmem : ∀ g : G, g * (rep (q g))⁻¹ ∈ S := by
    intro g
    have hq : q g = q (rep (q g)) := (hrep (q g)).symm
    exact Quotient.exact hq
  refine ⟨fun g => ⟨g * (rep (q g))⁻¹, hmem g⟩, ?_, ?_⟩
  · apply Subtype.ext
    simp [rep]
  · intro s g
    apply Subtype.ext
    have hq : q (s.1 * g) = q g := by
      apply Quotient.sound
      change (s.1 * g) * g⁻¹ ∈ S
      rw [mul_assoc, mul_inv_cancel, mul_one]
      exact s.2
    change (s.1 * g) * (rep (q (s.1 * g)))⁻¹ = s.1 * (g * (rep (q g))⁻¹)
    rw [hq, mul_assoc]

-- ============================================================================
-- Part 2: Canonical inclusion of bar resolutions & resEval = coindIso.hom
-- ============================================================================

private noncomputable def barIncComponent {k G : Type} [CommRing k] [Group G]
    (S : Subgroup G) (m : ℕ) :
    (Rep.barComplex k S).X m ⟶
      (((Rep.resFunctor S.subtype).mapHomologicalComplex _).obj (Rep.barComplex k G)).X m :=
  Rep.freeLift k S ((Rep.resFunctor S.subtype).obj (Rep.free k G (Fin m → G)))
    (fun s : Fin m → S => Finsupp.single (fun i => (s i : G)) (MonoidAlgebra.single (1 : G) (1 : k)))

private lemma barIncComponent_single {k G : Type} [CommRing k] [Group G]
    (S : Subgroup G) (m : ℕ) (s : Fin m → S) (t : S) (r : k) :
    (barIncComponent (k := k) S m).hom (Finsupp.single s (MonoidAlgebra.single t r)) =
      Finsupp.single (fun i => (s i : G)) (MonoidAlgebra.single (t : G) r) := by
  have h1 := Representation.freeLift_single_single
    (((Rep.resFunctor S.subtype).obj (Rep.free k G (Fin m → G))).ρ) s t r
    (fun s : Fin m → S =>
      Finsupp.single (fun i => (s i : G)) (MonoidAlgebra.single (1 : G) (1 : k)))
  refine h1.trans ?_
  change r • (Representation.free k G (Fin m → G) (t : G))
      (Finsupp.single (fun i => (s i : G)) (MonoidAlgebra.single (1 : G) (1 : k))) = _
  rw [Representation.free_single_single, mul_one, Finsupp.smul_single, MonoidAlgebra.smul_single,
    smul_eq_mul, mul_one]

private noncomputable def barInc {k G : Type} [CommRing k] [Group G] (S : Subgroup G) :
    Rep.barComplex k S ⟶
      ((Rep.resFunctor S.subtype).mapHomologicalComplex _).obj (Rep.barComplex k G) where
  f := barIncComponent S
  comm' := by
    intro i j hij
    have hji : j + 1 = i := hij
    subst hji
    simp only [Functor.mapHomologicalComplex_obj_d, ChainComplex.of_d]
    refine Rep.free_ext k S _ _ _ fun s => ?_
    change ((Rep.resFunctor S.subtype).map (Rep.barComplex.d k G j)).hom
        ((barIncComponent (k := k) S (j + 1)).hom
          (Finsupp.single s (MonoidAlgebra.single (1 : S) (1 : k)))) =
      (barIncComponent (k := k) S j).hom
        ((Rep.barComplex.d k S j).hom
          (Finsupp.single s (MonoidAlgebra.single (1 : S) (1 : k))))
    rw [barIncComponent_single, Rep.barComplex.d_single, map_add, map_sum, barIncComponent_single]
    have hcomp : ∀ (x : Fin (j + 1) → S) (t : Fin (j + 1)),
        (fun i => ((Fin.contractNth t (· * ·) x i : S) : G)) =
          Fin.contractNth t (· * ·) (fun i => (x i : G)) := by
      intro x t
      ext i
      simp only [Fin.contractNth]
      split_ifs <;> rfl
    have hsum : (∑ t : Fin (j + 1),
        (barIncComponent (k := k) S j).hom
          (Finsupp.single (Fin.contractNth t (· * ·) s)
            (MonoidAlgebra.single (1 : S) ((-1 : k) ^ (t.val + 1))))) =
        ∑ t : Fin (j + 1),
          Finsupp.single (Fin.contractNth t (· * ·) (fun i => (s i : G)))
            (MonoidAlgebra.single (1 : G) ((-1 : k) ^ (t.val + 1))) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [barIncComponent_single, hcomp]
      rfl
    rw [hsum]
    change (Rep.barComplex.d k G j).hom
      (Finsupp.single (fun i => (s i : G)) (MonoidAlgebra.single (1 : G) (1 : k))) = _
    rw [Rep.barComplex.d_single]
    rfl

private lemma diagonalSuccIsoFree_inv_single {k H : Type} [CommRing k] [Group H]
    (m : ℕ) (f : Fin m → H) (g : H) (r : k) :
    (Rep.diagonalSuccIsoFree k H m).inv.hom
      (Finsupp.single f (MonoidAlgebra.single g r)) =
      MonoidAlgebra.single (g • Fin.partialProd f) r := by
  simp only [Rep.diagonalSuccIsoFree, Rep.diagonalSuccIsoTensorTrivial, Iso.trans_inv,
    Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
  have step1 : (Rep.Hom.hom (Rep.leftRegularTensorTrivialIsoFree k H (Fin m → H)).inv)
      (Finsupp.single f (.single g r)) =
      .single g (1 : k) ⊗ₜ[k] .single f r :=
    Representation.leftRegularTensorTrivialIsoFree_symm_apply_single_single f g r
  rw [step1]
  have key₁ := Representation.linearizeMap_single (k := k)
    (Action.diagonalSuccIsoTensorTrivial H m).inv (g, f) ((1 : k) * r)
  have key₂ := Representation.LinearizeMonoidal.μ_apply_single_single (k := k)
    (X := Action.leftRegular H) (Y := Action.trivial H (Fin m → H)) g f (1 : k) r
  have htriv : (Action.diagonalSuccIsoTensorTrivial H m).inv.hom (g, f) = g • Fin.partialProd f :=
    Action.diagonalSuccIsoTensorTrivial_inv_hom_apply g f
  exact ((congrArg (fun z => (Representation.linearizeMap
    (Action.diagonalSuccIsoTensorTrivial H m).inv) z) key₂).trans key₁).trans
      (by rw [htriv, one_mul])

private lemma barInc_comm_π {k G : Type} [CommRing k] [Group G] (S : Subgroup G) :
    barInc (k := k) S ≫
        ((Rep.resFunctor S.subtype).mapProjectiveResolution (Rep.barResolution k G)).π =
      (Rep.barResolution k S).π := by
  apply HomologicalComplex.hom_ext
  intro m
  cases m with
  | zero =>
    refine Rep.free_ext k S _ _ _ fun s => ?_
    change (((Rep.standardComplex.εToSingle₀ k G).f 0).hom
      ((Rep.diagonalSuccIsoFree k G 0).inv.hom
        ((barIncComponent (k := k) S 0).hom
          (Finsupp.single s (MonoidAlgebra.single (1 : S) (1 : k)))))) =
      ((Rep.standardComplex.εToSingle₀ k S).f 0).hom
        ((Rep.diagonalSuccIsoFree k S 0).inv.hom
          (Finsupp.single s (MonoidAlgebra.single (1 : S) (1 : k))))
    rw [barIncComponent_single]
    simp only [OneMemClass.coe_one]
    rw [diagonalSuccIsoFree_inv_single, diagonalSuccIsoFree_inv_single]
    have hε : ∀ (H : Type) [Group H],
        (Rep.standardComplex.εToSingle₀ k H).f 0 = Rep.standardComplex.ε k H :=
      fun H _ => ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _
    have hε_single : ∀ (H : Type) [Group H] (x : Fin 1 → H),
        (Rep.standardComplex.ε k H).hom (MonoidAlgebra.single x (1 : k)) = (1 : k) := by
      intro H _ x
      change (Finsupp.linearCombination k fun _ : Fin 1 → H => (1 : k))
        ((MonoidAlgebra.coeffLinearEquiv k) (MonoidAlgebra.single x (1 : k))) = 1
      simp
    rw [hε G, hε S]
    exact (hε_single G _).trans (hε_single S _).symm
  | succ m =>
    exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0
      (Rep.trivial k S k) (m + 1) (by simp)).eq_of_tgt _ _

private noncomputable def barIncLinearYoneda {k G : Type} [CommRing k] [Group G]
    (S : Subgroup G) (A : Rep.{0} k S) :
    (((Rep.resFunctor S.subtype).mapProjectiveResolution (Rep.barResolution k G)).complex).linearYonedaObj k A ⟶
      (Rep.barResolution k S).complex.linearYonedaObj k A :=
  (HomologicalComplex.unopFunctor (ModuleCat k) (ComplexShape.down ℕ)).map
    (Quiver.Hom.op ((((linearYoneda k (Rep k S)).obj A).rightOp.mapHomologicalComplex _).map
      (barInc (k := k) S)))

private noncomputable def resEvalCochainMap {k G : Type} [CommRing k] [Group G]
    (S : Subgroup G) (A : Rep.{0} k S) :
    inhomogeneousCochains (Rep.coind S.subtype A) ⟶ inhomogeneousCochains A :=
  (inhomogeneousCochainsIso (Rep.coind S.subtype A)).hom ≫
    (linearYonedaObjResProjectiveResolutionIso (Rep.barResolution k G) A).inv ≫
    barIncLinearYoneda S A ≫
    (inhomogeneousCochainsIso A).inv

private lemma resEvalCochainMap_f_apply {k G : Type} [CommRing k] [Group G]
    (S : Subgroup G) (A : Rep.{0} k S) (n : ℕ)
    (f : (Fin n → G) → Rep.coind S.subtype A) :
    (resEvalCochainMap S A).f n f = resEval S A n f := by
  ext s
  change (((Rep.freeLift k G (Rep.coind S.subtype A) f).hom
      ((barIncComponent (k := k) S n).hom
        (Finsupp.single s (MonoidAlgebra.single (1 : S) (1 : k))))).1) 1 =
      (f fun i => (s i : G)).1 1
  rw [barIncComponent_single]
  change (Representation.freeLift (Rep.coind S.subtype A).ρ f
      (Finsupp.single (fun i => (s i : G)) (MonoidAlgebra.single (1 : G) (1 : k)))).1 1 =
      (f fun i => (s i : G)).1 1
  rw [Representation.freeLift_single_single, one_smul, map_one, Module.End.one_apply]

private lemma resEvalCochainMap_homology {k G : Type} [CommRing k] [Group G]
    (S : Subgroup G) (A : Rep.{0} k S) (n : ℕ) :
    HomologicalComplex.homologyMap (resEvalCochainMap S A) n =
      (groupCohomology.coindIso A n).hom := by
  let P := Rep.barResolution k S
  let Q := (Rep.resFunctor S.subtype).mapProjectiveResolution (Rep.barResolution k G)
  let F := ((linearYoneda k (Rep k S)).obj A).rightOp
  let ψ := (F.mapHomologicalComplex (ComplexShape.down ℕ)).map (barInc (k := k) S)
  have hcomm : (barInc (k := k) S).f 0 ≫ Q.π.f 0 = P.π.f 0 ≫ 𝟙 (Rep.trivial k S k) := by
    erw [Category.comp_id]
    exact HomologicalComplex.congr_hom (barInc_comm_π (k := k) S) 0
  have hnat := ProjectiveResolution.isoLeftDerivedObj_hom_naturality (𝟙 (Rep.trivial k S k))
    P Q (barInc (k := k) S) hcomm F n
  have hnat_unop :
      (Q.isoExt n A).inv ≫ (P.isoExt n A).hom =
        HomologicalComplex.homologyMap (barIncLinearYoneda S A) n := by
    have h1 : (F.leftDerived n).map (𝟙 (Rep.trivial k S k)) = 𝟙 _ :=
      CategoryTheory.Functor.map_id _ _
    rw [h1, Category.id_comp] at hnat
    have h2 : (Q.isoLeftDerivedObj F n).hom.unop =
        (HomologicalComplex.homologyMap ψ n).unop ≫ (P.isoLeftDerivedObj F n).hom.unop := by
      have h' := congrArg Quiver.Hom.unop hnat
      rw [unop_comp] at h'
      exact h'
    have h3 : (Q.isoLeftDerivedObj F n).hom.unop ≫ (P.isoLeftDerivedObj F n).inv.unop =
        (HomologicalComplex.homologyMap ψ n).unop := by
      have hinv : (P.isoLeftDerivedObj F n).hom.unop ≫ (P.isoLeftDerivedObj F n).inv.unop = 𝟙 _ := by
        rw [← unop_comp, Iso.inv_hom_id, unop_id]
      rw [h2]
      erw [Category.assoc, hinv, Category.comp_id]
    have hop := HomologicalComplex.homologyOp_hom_naturality (barIncLinearYoneda S A) n
    have hop_unop :
        (HomologicalComplex.homologyUnop
          ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj Q.complex) n).hom ≫
          (HomologicalComplex.homologyMap ψ n).unop =
        HomologicalComplex.homologyMap (barIncLinearYoneda S A) n ≫
          (HomologicalComplex.homologyUnop
            ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex) n).hom := by
      have hop_eq : (HomologicalComplex.opFunctor (ModuleCat k) (ComplexShape.up ℕ)).map
          (barIncLinearYoneda S A).op = ψ := by
        apply HomologicalComplex.hom_ext
        intro i
        rfl
      rw [hop_eq] at hop
      exact congrArg Quiver.Hom.unop hop
    change ((HomologicalComplex.homologyUnop _ n).hom ≫ (Q.isoLeftDerivedObj F n).hom.unop) ≫
        ((P.isoLeftDerivedObj F n).inv.unop ≫ (HomologicalComplex.homologyUnop _ n).inv) = _
    erw [Category.assoc, ← Category.assoc ((Q.isoLeftDerivedObj F n).hom.unop), h3,
      ← Category.assoc, hop_unop, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hiso : HomologicalComplex.homologyMap (inhomogeneousCochainsIso A).inv n =
      (isoOfQuasiIsoAt (HomotopyEquiv.ofIso (inhomogeneousCochainsIso A)).hom n).inv := by
    rw [← cancel_epi (isoOfQuasiIsoAt (HomotopyEquiv.ofIso (inhomogeneousCochainsIso A)).hom n).hom,
      Iso.hom_inv_id, isoOfQuasiIsoAt_hom]
    change HomologicalComplex.homologyMap (inhomogeneousCochainsIso A).hom n ≫
      HomologicalComplex.homologyMap (inhomogeneousCochainsIso A).inv n = 𝟙 _
    rw [← HomologicalComplex.homologyMap_comp, Iso.hom_inv_id, HomologicalComplex.homologyMap_id]
  have hlhs : HomologicalComplex.homologyMap (resEvalCochainMap S A) n =
      HomologicalComplex.homologyMap (inhomogeneousCochainsIso (Rep.coind S.subtype A)).hom n ≫
      HomologicalComplex.homologyMap
        (linearYonedaObjResProjectiveResolutionIso (Rep.barResolution k G) A).inv n ≫
      HomologicalComplex.homologyMap (barIncLinearYoneda S A) n ≫
      HomologicalComplex.homologyMap (inhomogeneousCochainsIso A).inv n := by
    let f1 := (inhomogeneousCochainsIso (Rep.coind S.subtype A)).hom
    let f2 := (linearYonedaObjResProjectiveResolutionIso (Rep.barResolution k G) A).inv
    let f3 := barIncLinearYoneda S A
    let f4 := (inhomogeneousCochainsIso A).inv
    calc HomologicalComplex.homologyMap (f1 ≫ f2 ≫ f3 ≫ f4) n
        = HomologicalComplex.homologyMap f1 n ≫ HomologicalComplex.homologyMap (f2 ≫ f3 ≫ f4) n :=
          HomologicalComplex.homologyMap_comp f1 (f2 ≫ f3 ≫ f4) n
      _ = HomologicalComplex.homologyMap f1 n ≫
          (HomologicalComplex.homologyMap f2 n ≫ HomologicalComplex.homologyMap (f3 ≫ f4) n) :=
          congrArg (HomologicalComplex.homologyMap f1 n ≫ ·)
            (HomologicalComplex.homologyMap_comp f2 (f3 ≫ f4) n)
      _ = HomologicalComplex.homologyMap f1 n ≫
          (HomologicalComplex.homologyMap f2 n ≫
            (HomologicalComplex.homologyMap f3 n ≫ HomologicalComplex.homologyMap f4 n)) :=
          congrArg (fun m => HomologicalComplex.homologyMap f1 n ≫
            HomologicalComplex.homologyMap f2 n ≫ m)
            (HomologicalComplex.homologyMap_comp f3 f4 n)
  have hrhs : (groupCohomology.coindIso A n).hom =
      (HomologicalComplex.homologyMap (inhomogeneousCochainsIso (Rep.coind S.subtype A)).hom n ≫
      HomologicalComplex.homologyMap
        (linearYonedaObjResProjectiveResolutionIso (Rep.barResolution k G) A).inv n) ≫
      ((Q.isoExt n A).inv ≫ ((P.isoExt n A).hom ≫
        (isoOfQuasiIsoAt (HomotopyEquiv.ofIso (inhomogeneousCochainsIso A)).hom n).inv)) := by
    let f1 := (inhomogeneousCochainsIso (Rep.coind S.subtype A)).hom
    let f2 := (linearYonedaObjResProjectiveResolutionIso (Rep.barResolution k G) A).inv
    exact congrArg (· ≫ _) (HomologicalComplex.homologyMap_comp f1 f2 n)
  rw [hlhs, hrhs, ← hnat_unop, hiso]
  exact (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.assoc _ _ _))).trans
    (Category.assoc _ _ _).symm

-- ============================================================================
-- Part 3: shapiroLift properties (retraction & cocycle preservation)
-- ============================================================================

private lemma partialProd_subtype {G : Type} [Group G] (S : Subgroup G) {n : ℕ}
    (s : Fin n → S) (j : Fin (n + 1)) :
    Fin.partialProd (fun i => (s i : G)) j = ((Fin.partialProd s j : S) : G) := by
  induction j using Fin.induction with
  | zero => simp [Fin.partialProd_zero]
  | succ i ih =>
    simp [Fin.partialProd_succ, ih]

private lemma resEval_shapiroLift {k G : Type} [CommRing k] [Group G]
    (S : Subgroup G) (A : Rep.{0} k S)
    (ρ : G → S) (hρ1 : ρ 1 = 1) (hρmul : ∀ (s : S) (g : G), ρ (s.1 * g) = s * ρ g)
    (n : ℕ) (φ : (Fin n → S) → A) :
    resEval S A n (shapiroLift S A ρ hρmul n φ) = φ := by
  ext s
  simp only [resEval, shapiroLift, hρ1, map_one, Module.End.one_apply, one_mul]
  congr 1
  ext i
  rw [partialProd_subtype S s i.castSucc, partialProd_subtype S s i.succ]
  have hρs : ∀ t : S, ρ (t : G) = t := by
    intro t
    have h := hρmul t 1
    simpa [mul_one, hρ1] using h
  rw [hρs, hρs, Fin.partialProd_succ, inv_mul_cancel_left]

private lemma contractNth_ratio {G : Type} [Group G] {n : ℕ} (r : Fin (n + 2) → G)
    (j : Fin (n + 1)) (i : Fin n) :
    (r (j.succ.succAbove i.castSucc))⁻¹ * r (j.succ.succAbove i.succ) =
      Fin.contractNth j (· * ·) (fun t : Fin (n + 1) => (r t.castSucc)⁻¹ * r t.succ) i := by
  simp only [Fin.contractNth]
  split_ifs with h1 h2
  · have hlt1 : i.castSucc.castSucc < j.succ := Fin.lt_def.mpr (by simp; omega)
    have hlt2 : i.succ.castSucc < j.succ := Fin.lt_def.mpr (by simp; omega)
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt1, Fin.succAbove_of_castSucc_lt _ _ hlt2]
    rfl
  · have hlt1 : i.castSucc.castSucc < j.succ := Fin.lt_def.mpr (by simp; omega)
    have hge2 : j.succ ≤ i.succ.castSucc := Fin.le_def.mpr (by simp; omega)
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt1, Fin.succAbove_of_le_castSucc _ _ hge2]
    have hj1 : i.castSucc.castSucc = j.castSucc := Fin.ext (by simp; omega)
    have hj2 : i.succ.castSucc = j.succ := Fin.ext (by simp; omega)
    have hj3 : i.castSucc.succ = j.succ := Fin.ext (by simp; omega)
    rw [hj1, hj2, hj3, mul_assoc, ← mul_assoc (r j.succ), mul_inv_cancel, one_mul]
  · have hge1 : j.succ ≤ i.castSucc.castSucc := Fin.le_def.mpr (by simp; omega)
    have hge2 : j.succ ≤ i.succ.castSucc := Fin.le_def.mpr (by simp; omega)
    rw [Fin.succAbove_of_le_castSucc _ _ hge1, Fin.succAbove_of_le_castSucc _ _ hge2]
    have hmid : i.castSucc.succ = i.succ.castSucc := Fin.ext (by simp)
    rw [hmid]

private lemma d_shapiroLift_eq_zero {k G : Type} [CommRing k] [Group G]
    (S : Subgroup G) (A : Rep.{0} k S)
    (ρ : G → S) (hρmul : ∀ (s : S) (g : G), ρ (s.1 * g) = s * ρ g)
    (n : ℕ) (φ : (Fin n → S) → A)
    (hφ : inhomogeneousCochains.d A n φ = 0) :
    inhomogeneousCochains.d (Rep.coind S.subtype A) n (shapiroLift S A ρ hρmul n φ) = 0 := by
  ext g x
  simp only [inhomogeneousCochains.d_hom_apply]
  change ((Rep.coind S.subtype A).ρ (g 0)
      (shapiroLift S A ρ hρmul n φ fun i => g i.succ)).1 x +
      (∑ j : Fin (n + 1),
        (-1 : k) ^ (j.val + 1) • shapiroLift S A ρ hρmul n φ (Fin.contractNth j (· * ·) g)).1 x = 0
  let r : Fin (n + 2) → S := fun t => ρ (x * Fin.partialProd g t)
  let u : Fin (n + 1) → S := fun i => (r i.castSucc)⁻¹ * r i.succ
  have hterm0 : ((Rep.coind S.subtype A).ρ (g 0)
      (shapiroLift S A ρ hρmul n φ fun i => g i.succ)).1 x =
      A.ρ (r 0) (A.ρ (u 0) (φ fun i => u i.succ)) := by
    change A.ρ (ρ (x * g 0)) (φ fun i : Fin n =>
      (ρ (x * g 0 * Fin.partialProd (fun t => g t.succ) i.castSucc))⁻¹ *
        ρ (x * g 0 * Fin.partialProd (fun t => g t.succ) i.succ)) = _
    have hprod : ∀ t : Fin (n + 1),
        x * g 0 * Fin.partialProd (fun i => g i.succ) t = x * Fin.partialProd g t.succ := by
      intro t
      change x * g 0 * Fin.partialProd (Fin.tail g) t = x * Fin.partialProd g t.succ
      rw [mul_assoc, ← Fin.partialProd_succ']
    have hr1 : ρ (x * g 0) = r 0 * u 0 := by
      have h0 : x * g 0 = x * Fin.partialProd g (0 : Fin (n + 1)).succ := by
        rw [Fin.partialProd_succ, Fin.castSucc_zero, Fin.partialProd_zero, one_mul]
      rw [h0]
      change r (0 : Fin (n + 1)).succ = r 0 * ((r 0)⁻¹ * r (0 : Fin (n + 1)).succ)
      rw [mul_inv_cancel_left]
    rw [hr1, map_mul]
    change A.ρ (r 0) (A.ρ (u 0) _) = A.ρ (r 0) (A.ρ (u 0) _)
    congr 1
    congr 1
    congr 1
    ext i
    rw [hprod i.castSucc, hprod i.succ]
    rfl
  have hsum : (∑ j : Fin (n + 1),
      (-1 : k) ^ (j.val + 1) • shapiroLift S A ρ hρmul n φ (Fin.contractNth j (· * ·) g)).1 x =
      A.ρ (r 0) (∑ j : Fin (n + 1), (-1 : k) ^ (j.val + 1) • φ (Fin.contractNth j (· * ·) u)) := by
    rw [Submodule.coe_sum, Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Submodule.coe_smul_of_tower, Pi.smul_apply, map_smul]
    congr 1
    change A.ρ (ρ x) (φ fun i : Fin n =>
      (ρ (x * Fin.partialProd (Fin.contractNth j (· * ·) g) i.castSucc))⁻¹ *
        ρ (x * Fin.partialProd (Fin.contractNth j (· * ·) g) i.succ)) = _
    have hr0 : ρ x = r 0 := by simp [r, Fin.partialProd_zero]
    rw [hr0]
    congr 1
    congr 1
    ext i
    rw [Fin.partialProd_contractNth]
    exact congrArg Subtype.val (contractNth_ratio r j i)
  rw [hterm0, hsum, ← map_add]
  have hzero : A.ρ (u 0) (φ fun i => u i.succ) +
      ∑ j : Fin (n + 1), (-1 : k) ^ (j.val + 1) • φ (Fin.contractNth j (· * ·) u) = 0 := by
    have h := congrFun hφ u
    change inhomogeneousCochains.d A n φ u = 0 at h
    simpa [inhomogeneousCochains.d_hom_apply] using h
  rw [hzero, map_zero]

end OMA.S_mo_259123.Proof

theorem OMA.solution : type_of% @OMA.S_mo_259123.main := by
  intro k G _ _ S A n
  refine ⟨OMA.S_mo_259123.Proof.exists_normalized_retraction S, ?_, ?_⟩
  · intro ψ
    let f := groupCohomology.iCocycles (Rep.coind S.subtype A) n ψ
    have hcomm := HomologicalComplex.Hom.comm (OMA.S_mo_259123.Proof.resEvalCochainMap S A) n (n + 1)
    have hψ : inhomogeneousCochains.d A n (OMA.S_mo_259123.resEval S A n f) = 0 := by
      have h1 : (OMA.S_mo_259123.Proof.resEvalCochainMap S A).f n f =
          OMA.S_mo_259123.resEval S A n f :=
        OMA.S_mo_259123.Proof.resEvalCochainMap_f_apply S A n f
      have h2 := congrArg (fun m => m f) hcomm
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, CochainComplex.of_d] at h2
      have hdz : inhomogeneousCochains.d (Rep.coind S.subtype A) n f = 0 := by
        have hz := (groupCohomology.inhomogeneousCochains (Rep.coind S.subtype A)).iCycles_d n (n + 1)
        have hz' := congrArg (fun m => m ψ) hz
        simpa [f, groupCohomology.inhomogeneousCochains.d_def] using hz'
      rw [← h1, h2, hdz, map_zero]
    refine ⟨hψ, ?_⟩
    have hcyc : HomologicalComplex.cyclesMap (OMA.S_mo_259123.Proof.resEvalCochainMap S A) n ψ =
        groupCohomology.cocyclesMk (OMA.S_mo_259123.resEval S A n f) hψ := by
      have hinj : Function.Injective (groupCohomology.iCocycles A n) :=
        (ModuleCat.mono_iff_injective (groupCohomology.iCocycles A n)).mp inferInstance
      apply hinj
      have hleft := congrArg (fun m => m ψ)
        (HomologicalComplex.cyclesMap_i (OMA.S_mo_259123.Proof.resEvalCochainMap S A) n)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hleft
      rw [hleft, groupCohomology.iCocycles_mk,
        OMA.S_mo_259123.Proof.resEvalCochainMap_f_apply S A n f]
    have hπ := congrArg (fun m => m ψ)
      (HomologicalComplex.homologyπ_naturality (OMA.S_mo_259123.Proof.resEvalCochainMap S A) n)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hπ
    rw [← OMA.S_mo_259123.Proof.resEvalCochainMap_homology S A n]
    change groupCohomology.π A n (groupCohomology.cocyclesMk _ hψ) = _
    rw [← hcyc]
    exact hπ.symm
  · intro ρ hρ1 hρmul φ
    have hres : OMA.S_mo_259123.resEval S A n
        (OMA.S_mo_259123.shapiroLift S A ρ hρmul n (groupCohomology.iCocycles A n φ)) =
        groupCohomology.iCocycles A n φ :=
      OMA.S_mo_259123.Proof.resEval_shapiroLift S A ρ hρ1 hρmul n (groupCohomology.iCocycles A n φ)
    have hdzφ : inhomogeneousCochains.d A n (groupCohomology.iCocycles A n φ) = 0 := by
      have hz := (groupCohomology.inhomogeneousCochains A).iCycles_d n (n + 1)
      have hz' := congrArg (fun m => m φ) hz
      simpa [groupCohomology.inhomogeneousCochains.d_def] using hz'
    have hφ : inhomogeneousCochains.d (Rep.coind S.subtype A) n
        (OMA.S_mo_259123.shapiroLift S A ρ hρmul n (groupCohomology.iCocycles A n φ)) = 0 :=
      OMA.S_mo_259123.Proof.d_shapiroLift_eq_zero S A ρ hρmul n (groupCohomology.iCocycles A n φ) hdzφ
    refine ⟨hres, hφ, ?_⟩
    let ψ := groupCohomology.cocyclesMk
      (OMA.S_mo_259123.shapiroLift S A ρ hρmul n (groupCohomology.iCocycles A n φ)) hφ
    have hcyc : HomologicalComplex.cyclesMap (OMA.S_mo_259123.Proof.resEvalCochainMap S A) n ψ = φ := by
      have hleft := congrArg (fun m => m ψ)
        (HomologicalComplex.cyclesMap_i (OMA.S_mo_259123.Proof.resEvalCochainMap S A) n)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hleft
      have hinj : Function.Injective (groupCohomology.iCocycles A n) :=
        (ModuleCat.mono_iff_injective (groupCohomology.iCocycles A n)).mp inferInstance
      apply hinj
      rw [hleft, OMA.S_mo_259123.Proof.resEvalCochainMap_f_apply, groupCohomology.iCocycles_mk]
      exact hres
    have hπ := congrArg (fun m => m ψ)
      (HomologicalComplex.homologyπ_naturality (OMA.S_mo_259123.Proof.resEvalCochainMap S A) n)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hπ
    rw [OMA.S_mo_259123.Proof.resEvalCochainMap_homology S A n, hcyc] at hπ
    have hinv := congrArg (groupCohomology.coindIso A n).inv hπ.symm
    have hcancel := congrArg (fun m => m (groupCohomology.π (Rep.coind S.subtype A) n ψ))
      (groupCohomology.coindIso A n).hom_inv_id
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply] at hcancel
    exact hinv.trans hcancel
