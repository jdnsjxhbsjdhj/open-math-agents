import OMAStatements.S_mo_264009
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.MonCat.Colimits
import Mathlib.Algebra.Category.MonCat.Limits
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Model Structures on `Grp`, `Mon`, `Vect_K`, and `Pos` (MathOverflow 264009)

We answer MathOverflow question 264009 across all four named categories:
1. `GrpCat.{0}` is interesting: the perfect-core orthogonal factorization system (surjections with
   perfect kernel against homomorphisms with hypoabelian kernel) defines a Quillen model structure
   whose fibrations separate `ZMod 60 ⟶ 1` from `A_5 ⟶ 1`, which have isomorphic underlying maps
   of `60`-element sets, preventing transfer from any model structure on `Type`.
2. `MonCat.{0}` is interesting: the prime-face orthogonal factorization system (maps whose range
   is contained in no proper prime face against injective maps with prime-face range) defines a
   Quillen model structure separating `1 ⟶ (Bool, &&, true)` from `1 ⟶ C_2`, both on `2`-element
   underlying sets.
3. `ModuleCat.{0} K` is uninteresting for every field `K`: using arbitrary direct sums, linear
   complements, bases, and one-dimensional arrow retracts, we classify all weak factorization
   systems on `ModuleCat.{0} K` (exactly four: `(Iso, All)`, `(Mono, Epi)`, `(Epi, Mono)`, and
   `(All, Iso)`) and deduce via 2-out-of-3 that `ModuleCat.{0} K` carries exactly five Quillen
   model structures, every one of which is right-transferred (and left-transferred) from an
   explicit Goodwillie model structure on `Type`.
4. `PartOrd.{0}` is interesting: after establishing all finite limits and finite colimits in
   `PartOrd.{0}`, the lower-set order-embedding orthogonal factorization system defines a Quillen
   model structure separating the two inclusions `false, true : PUnit ⟶ Bool`, whose underlying
   set maps are arrow-isomorphic via `Bool.not`.
-/

namespace Mathoverflow264009

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra

/-! ## Generic maximal-`W` model structures and set-level arrow-isomorphism obstruction -/

private theorem exists_maximalModelCategory (C : Type 1) [Category.{0} C]
    [HasFiniteLimits C] [HasFiniteColimits C]
    (L R : MorphismProperty C)
    (hlift : ∀ ⦃A B X Y : C⦄ (i : A ⟶ B) (p : X ⟶ Y), L i → R p → HasLiftingProperty i p)
    (hfac : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), ∃ (Z : C) (i : X ⟶ Z) (p : Z ⟶ Y),
      L i ∧ R p ∧ i ≫ p = f)
    (hLret : L.IsStableUnderRetracts)
    (hRret : R.IsStableUnderRetracts) :
    ∃ mc : ModelCategory C,
      @weakEquivalences C _ mc.categoryWithWeakEquivalences = ⊤ ∧
      @fibrations C _ mc.categoryWithFibrations = R :=
  let cFib : CategoryWithFibrations C := { fibrations := R }
  let cCof : CategoryWithCofibrations C := { cofibrations := L }
  let cWE : CategoryWithWeakEquivalences C := { weakEquivalences := ⊤ }
  have hdata : ∀ ⦃X Y : C⦄ (f : X ⟶ Y),
      MorphismProperty.MapFactorizationData (L ⊓ (⊤ : MorphismProperty C)) R f :=
    fun _ _ f =>
      { Z := (hfac f).choose
        i := (hfac f).choose_spec.choose
        p := (hfac f).choose_spec.choose_spec.choose
        hi := ⟨(hfac f).choose_spec.choose_spec.choose_spec.1, trivial⟩
        hp := (hfac f).choose_spec.choose_spec.choose_spec.2.1
        fac := (hfac f).choose_spec.choose_spec.choose_spec.2.2 }
  have hdata' : ∀ ⦃X Y : C⦄ (f : X ⟶ Y),
      MorphismProperty.MapFactorizationData L (R ⊓ (⊤ : MorphismProperty C)) f :=
    fun _ _ f =>
      { Z := (hfac f).choose
        i := (hfac f).choose_spec.choose
        p := (hfac f).choose_spec.choose_spec.choose
        hi := (hfac f).choose_spec.choose_spec.choose_spec.1
        hp := ⟨(hfac f).choose_spec.choose_spec.choose_spec.2.1, trivial⟩
        fac := (hfac f).choose_spec.choose_spec.choose_spec.2.2 }
  ⟨{
    categoryWithFibrations := cFib
    categoryWithCofibrations := cCof
    categoryWithWeakEquivalences := cWE
    cm1a := inferInstance
    cm1b := inferInstance
    cm2 :=
      { comp_mem := fun _ _ _ _ => trivial
        of_precomp := fun _ _ _ _ => trivial
        of_postcomp := fun _ _ _ _ => trivial }
    cm3a := { of_retract := fun _ _ => trivial }
    cm3b := hRret
    cm3c := hLret
    cm4a := fun i p hc _ hf => hlift i p hc.1 hf.1
    cm4b := fun i p hc hf _ => hlift i p hc.1 hf.1
    cm5a := ⟨fun f => ⟨hdata f⟩⟩
    cm5b := ⟨fun f => ⟨hdata' f⟩⟩ }, rfl, rfl⟩

private theorem not_transferred_of_set_equiv {C : Type 1} [Category.{0} C] (U : C ⥤ Type)
    (mc : ModelCategory C) {A₁ B₁ A₂ B₂ : C} (f₁ : A₁ ⟶ B₁) (f₂ : A₂ ⟶ B₂)
    (eA : U.obj A₁ ≃ U.obj A₂) (eB : U.obj B₁ ≃ U.obj B₂)
    (hcomm : ∀ x : U.obj A₁, U.map f₂ (eA x) = eB (U.map f₁ x))
    (hf₁ : (@fibrations C _ mc.categoryWithFibrations) f₁)
    (hf₂ : ¬ (@fibrations C _ mc.categoryWithFibrations) f₂) :
    ¬ OMA.S_mo_264009.IsTransferredFromSet C U mc := by
  rintro ⟨ms, _, hfib⟩
  let F₀ := @fibrations Type _ ms.categoryWithFibrations
  have hF₁ : F₀ (U.map f₁) := by
    have : F₀.inverseImage U f₁ := hfib ▸ hf₁
    exact this
  have hret : RetractArrow (U.map f₂) (U.map f₁) :=
    { i := Arrow.homMk (TypeCat.ofHom eA.symm) (TypeCat.ofHom eB.symm)
        (by ext x; apply eB.injective; simpa using (hcomm (eA.symm x)).symm)
      r := Arrow.homMk (TypeCat.ofHom eA) (TypeCat.ofHom eB)
        (by ext x; exact hcomm x)
      retract := by ext <;> simp }
  have hF₂ : F₀ (U.map f₂) := ms.cm3b.of_retract hret hF₁
  have : (@fibrations C _ mc.categoryWithFibrations) f₂ := hfib.symm ▸ hF₂
  exact hf₂ this

/-! ## Part 1: `GrpCat.{0}` is interesting (perfect-core model structure) -/

private def perfectCore {G : Type} [Group G] (K : Subgroup G) : Subgroup G :=
  sSup {P : Subgroup G | P ≤ K ∧ ⁅P, P⁆ = P}

private theorem perfectCore_le {G : Type} [Group G] (K : Subgroup G) :
    perfectCore K ≤ K :=
  sSup_le fun _ h => h.1

private theorem perfectCore_perfect {G : Type} [Group G] (K : Subgroup G) :
    ⁅perfectCore K, perfectCore K⁆ = perfectCore K := by
  apply le_antisymm
  · rw [Subgroup.commutator_def, Subgroup.closure_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [commutatorElement_def]
    exact mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)
  · exact sSup_le fun P ⟨hPK, hP⟩ => by
      rw [← hP]
      exact Subgroup.commutator_mono (le_sSup ⟨hPK, hP⟩) (le_sSup ⟨hPK, hP⟩)

private theorem perfectCore_normal {G : Type} [Group G] (K : Subgroup G) [hK : K.Normal] :
    (perfectCore K).Normal := by
  refine ⟨fun n hn g => ?_⟩
  have hmap : (perfectCore K).map (MulAut.conj g).toMonoidHom ≤ perfectCore K := by
    rw [Subgroup.map_le_iff_le_comap]
    refine sSup_le fun P ⟨hPK, hP⟩ => ?_
    rw [← Subgroup.map_le_iff_le_comap]
    refine le_sSup ⟨?_, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact hK.conj_mem p (hPK hp) g
    · rw [← Subgroup.map_commutator, hP]
  exact hmap ⟨n, hn, rfl⟩

private def grpL : MorphismProperty GrpCat.{0} :=
  fun _ _ f => Function.Surjective f.hom ∧ ⁅f.hom.ker, f.hom.ker⁆ = f.hom.ker

private def grpR : MorphismProperty GrpCat.{0} :=
  fun _ _ f => ∀ P : Subgroup _, P ≤ f.hom.ker → ⁅P, P⁆ = P → P = ⊥

private theorem grp_lift ⦃A B X Y : GrpCat.{0}⦄ (i : A ⟶ B) (p : X ⟶ Y)
    (hi : grpL i) (hp : grpR p) : HasLiftingProperty i p := by
  refine ⟨fun {u v} sq => ⟨⟨?_⟩⟩⟩
  have hmap_le : i.hom.ker.map u.hom ≤ p.hom.ker := by
    rintro _ ⟨a, ha, rfl⟩
    have hcomm : p.hom (u.hom a) = v.hom (i.hom a) :=
      ConcreteCategory.congr_hom sq.w a
    change p.hom (u.hom a) = 1
    rw [hcomm, ha, map_one]
  have hmap_perf : ⁅i.hom.ker.map u.hom, i.hom.ker.map u.hom⁆ = i.hom.ker.map u.hom := by
    rw [← Subgroup.map_commutator, hi.2]
  have htriv : i.hom.ker.map u.hom = ⊥ := hp _ hmap_le hmap_perf
  have hker : i.hom.ker ≤ u.hom.ker := fun a ha =>
    Subgroup.mem_bot.mp (htriv ▸ ⟨a, ha, rfl⟩)
  let eqv : (A ⧸ i.hom.ker) ≃* B := QuotientGroup.quotientKerEquivOfSurjective i.hom hi.1
  let desc : A ⧸ i.hom.ker →* X := QuotientGroup.lift i.hom.ker u.hom hker
  let lhom : B →* X := desc.comp eqv.symm.toMonoidHom
  have hl_left : ∀ a : A, lhom (i.hom a) = u.hom a := by
    intro a
    have he : eqv.symm (i.hom a) = QuotientGroup.mk a :=
      eqv.injective (by change eqv (eqv.symm (i.hom a)) = i.hom a; simp)
    simp [lhom, he, desc]
  refine
    { l := GrpCat.ofHom lhom
      fac_left := by ext a; exact hl_left a
      fac_right := by
        ext b
        rcases hi.1 b with ⟨a, rfl⟩
        change p.hom (lhom (i.hom a)) = v.hom (i.hom a)
        rw [hl_left a]
        exact ConcreteCategory.congr_hom sq.w a }

private theorem grp_fac ⦃X Y : GrpCat.{0}⦄ (f : X ⟶ Y) :
    ∃ (Z : GrpCat.{0}) (i : X ⟶ Z) (p : Z ⟶ Y), grpL i ∧ grpR p ∧ i ≫ p = f := by
  let N : Subgroup X := perfectCore f.hom.ker
  have _ : N.Normal := perfectCore_normal f.hom.ker
  let π : X →* X ⧸ N := QuotientGroup.mk' N
  let phom : X ⧸ N →* Y := QuotientGroup.lift N f.hom (perfectCore_le f.hom.ker)
  refine ⟨GrpCat.of (X ⧸ N), GrpCat.ofHom π, GrpCat.ofHom phom, ?_, ?_, ?_⟩
  · refine ⟨QuotientGroup.mk'_surjective N, ?_⟩
    change ⁅π.ker, π.ker⁆ = π.ker
    rw [QuotientGroup.ker_mk']
    exact perfectCore_perfect f.hom.ker
  · intro Q hQ hQperf
    let Q' : Subgroup X := Q.comap π
    have hQ'K : Q' ≤ f.hom.ker := fun x hx => hQ hx
    have hNQ' : N ≤ Q' := fun n hn => by
      change π n ∈ Q
      have h0 : π n = 1 := (QuotientGroup.eq_one_iff n).mpr hn
      rw [h0]
      exact Q.one_mem
    have hQ'map : Q'.map π = Q :=
      Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N) Q
    have hNcomm : N ≤ ⁅Q', Q'⁆ := by
      calc N = ⁅N, N⁆ := (perfectCore_perfect f.hom.ker).symm
        _ ≤ ⁅Q', Q'⁆ := Subgroup.commutator_mono hNQ' hNQ'
    have hQ'perf : ⁅Q', Q'⁆ = Q' := by
      apply le_antisymm
      · rw [Subgroup.commutator_def, Subgroup.closure_le]
        rintro _ ⟨a, ha, b, hb, rfl⟩
        rw [commutatorElement_def]
        exact mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)
      · intro x hx
        have hπx : π x ∈ (⁅Q', Q'⁆).map π := by
          rw [Subgroup.map_commutator, hQ'map, hQperf]
          exact hx
        rcases hπx with ⟨c, hc, hcx⟩
        have hdiff : c⁻¹ * x ∈ N := by
          rw [← QuotientGroup.ker_mk' N]
          change π (c⁻¹ * x) = 1
          rw [map_mul, map_inv, hcx, inv_mul_cancel]
        simpa using mul_mem hc (hNcomm hdiff)
    have hQ'N : Q' ≤ N := le_sSup ⟨hQ'K, hQ'perf⟩
    rw [eq_bot_iff]
    intro q hq
    rcases QuotientGroup.mk'_surjective N q with ⟨x, rfl⟩
    exact (QuotientGroup.eq_one_iff x).mpr (hQ'N hq)
  · ext x; rfl

private theorem grp_retract : grpL.IsStableUnderRetracts ∧ grpR.IsStableUnderRetracts := by
  refine ⟨⟨fun {A B A' B' f g} h hg => ?_⟩, ⟨fun {X Y X' Y' f g} h hg => ?_⟩⟩
  · have hrl : ∀ a : A, h.r.left.hom (h.i.left.hom a) = a := fun a =>
      ConcreteCategory.congr_hom (congrArg CommaMorphism.left h.retract) a
    have hrr : ∀ b : B, h.r.right.hom (h.i.right.hom b) = b := fun b =>
      ConcreteCategory.congr_hom (congrArg CommaMorphism.right h.retract) b
    refine ⟨fun b => ?_, ?_⟩
    · rcases hg.1 (h.i.right.hom b) with ⟨a', ha'⟩
      refine ⟨h.r.left.hom a', ?_⟩
      have hw : f.hom (h.r.left.hom a') = h.r.right.hom (g.hom a') :=
        ConcreteCategory.congr_hom (Arrow.w h.r) a'
      rw [hw, ha', hrr]
    · apply le_antisymm
      · rw [Subgroup.commutator_def, Subgroup.closure_le]
        rintro _ ⟨a, ha, b, hb, rfl⟩
        rw [commutatorElement_def]
        exact mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)
      · have hker_map : g.hom.ker.map h.r.left.hom = f.hom.ker := by
          ext a; constructor
          · rintro ⟨a', ha', rfl⟩
            change f.hom (h.r.left.hom a') = 1
            have hwr : f.hom (h.r.left.hom a') = h.r.right.hom (g.hom a') :=
              ConcreteCategory.congr_hom (Arrow.w h.r) a'
            rw [hwr]
            change h.r.right.hom (g.hom a') = 1
            rw [ha', map_one]
          · intro ha
            refine ⟨h.i.left.hom a, ?_, hrl a⟩
            change g.hom (h.i.left.hom a) = 1
            have hwi : g.hom (h.i.left.hom a) = h.i.right.hom (f.hom a) :=
              ConcreteCategory.congr_hom (Arrow.w h.i) a
            rw [hwi]
            change h.i.right.hom (f.hom a) = 1
            rw [ha, map_one]
        exact le_of_eq (calc f.hom.ker = g.hom.ker.map h.r.left.hom := hker_map.symm
          _ = (⁅g.hom.ker, g.hom.ker⁆).map h.r.left.hom := by rw [hg.2]
          _ = ⁅f.hom.ker, f.hom.ker⁆ := by rw [Subgroup.map_commutator, hker_map])
  · intro P hP hPperf
    have hrl : ∀ x : X, h.r.left.hom (h.i.left.hom x) = x := fun x =>
      ConcreteCategory.congr_hom (congrArg CommaMorphism.left h.retract) x
    have hmap_le : P.map h.i.left.hom ≤ g.hom.ker := by
      rintro _ ⟨x, hx, rfl⟩
      change g.hom (h.i.left.hom x) = 1
      have hwi : g.hom (h.i.left.hom x) = h.i.right.hom (f.hom x) :=
        ConcreteCategory.congr_hom (Arrow.w h.i) x
      rw [hwi]
      change h.i.right.hom (f.hom x) = 1
      rw [hP hx, map_one]
    have hmap_perf : ⁅P.map h.i.left.hom, P.map h.i.left.hom⁆ = P.map h.i.left.hom := by
      rw [← Subgroup.map_commutator, hPperf]
    have hbot := hg _ hmap_le hmap_perf
    rw [eq_bot_iff]
    intro x hx
    have h1 : h.i.left.hom x = 1 := Subgroup.mem_bot.mp (hbot ▸ ⟨x, hx, rfl⟩)
    change x = 1; rw [← hrl x, h1, map_one]

private theorem grpCat_hasFiniteColimits : HasFiniteColimits GrpCat.{0} := by
  have _ : ∀ Y : GrpCat.{0}, Unique (GrpCat.of PUnit.{1} ⟶ Y) := fun _ =>
    { default := GrpCat.ofHom 1, uniq := fun m => by ext ⟨⟩; exact map_one m.hom }
  have _ : HasInitial GrpCat.{0} := hasInitial_of_unique (GrpCat.of PUnit.{1})
  have _ : ∀ {X Y : GrpCat.{0}}, HasColimit (pair X Y) := fun {X Y} =>
    ⟨⟨BinaryCofan.mk (P := GrpCat.of (Monoid.Coprod X Y))
        (GrpCat.ofHom Monoid.Coprod.inl) (GrpCat.ofHom Monoid.Coprod.inr),
      BinaryCofan.isColimitMk
        (fun s => GrpCat.ofHom
          (Monoid.Coprod.lift (s.ι.app ⟨.left⟩).hom (s.ι.app ⟨.right⟩).hom))
        (fun s => GrpCat.hom_ext (MonoidHom.ext fun x =>
          Monoid.Coprod.lift_apply_inl (s.ι.app ⟨.left⟩).hom (s.ι.app ⟨.right⟩).hom x))
        (fun s => GrpCat.hom_ext (MonoidHom.ext fun y =>
          Monoid.Coprod.lift_apply_inr (s.ι.app ⟨.left⟩).hom (s.ι.app ⟨.right⟩).hom y))
        (fun _ _ h1 h2 => by
          apply GrpCat.hom_ext
          refine Monoid.Coprod.hom_ext (MonoidHom.ext fun x => ?_) (MonoidHom.ext fun y => ?_)
          · simpa using ConcreteCategory.congr_hom h1 x
          · simpa using ConcreteCategory.congr_hom h2 y)⟩⟩
  have _ : HasBinaryCoproducts GrpCat.{0} := hasBinaryCoproducts_of_hasColimit_pair _
  have _ : ∀ {X Y : GrpCat.{0}} (f g : X ⟶ Y), HasColimit (parallelPair f g) :=
      fun {X Y} f g => by
    let N : Subgroup Y := Subgroup.normalClosure (Set.range fun x : X => f.hom x * (g.hom x)⁻¹)
    let π : Y ⟶ GrpCat.of (Y ⧸ N) := GrpCat.ofHom (QuotientGroup.mk' N)
    have hcond : f ≫ π = g ≫ π := by
      ext x
      have h1 : QuotientGroup.mk' N (f.hom x * (g.hom x)⁻¹) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨x, rfl⟩)
      rw [map_mul, map_inv, mul_inv_eq_one] at h1
      exact h1
    have hker : ∀ s : Cofork f g, N ≤ s.π.hom.ker := fun s => by
      refine Subgroup.normalClosure_le_normal ?_
      rintro _ ⟨x, rfl⟩
      have hsx : s.π.hom (f.hom x) = s.π.hom (g.hom x) :=
        ConcreteCategory.congr_hom s.condition x
      change s.π.hom (f.hom x * (g.hom x)⁻¹) = 1
      rw [map_mul, map_inv, hsx, mul_inv_cancel]
    refine ⟨⟨Cofork.ofπ π hcond, Cofork.IsColimit.mk _
      (fun s => GrpCat.ofHom (QuotientGroup.lift N s.π.hom (hker s)))
      (fun _ => by ext _; rfl) ?_⟩⟩
    · intro _ _ hm
      ext q; rcases QuotientGroup.mk'_surjective N q with ⟨y, rfl⟩
      exact ConcreteCategory.congr_hom hm y
  have _ : HasCoequalizers GrpCat.{0} := hasCoequalizers_of_hasColimit_parallelPair _
  have _ : HasFiniteCoproducts GrpCat.{0} := hasFiniteCoproducts_of_has_binary_and_initial
  exact hasFiniteColimits_of_hasCoequalizers_and_finite_coproducts

private lemma card_alt5 : Fintype.card (alternatingGroup (Fin 5)) = 60 := by
  have hmul : 2 * Fintype.card (alternatingGroup (Fin 5)) =
      Fintype.card (Equiv.Perm (Fin 5)) := by
    have hidx := Subgroup.card_mul_index (alternatingGroup (Fin 5))
    rw [alternatingGroup.index_eq_two, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hidx
    omega
  rw [Fintype.card_perm, Fintype.card_fin] at hmul
  change 2 * Fintype.card (alternatingGroup (Fin 5)) = 120 at hmul
  omega

private lemma alt5_top_perfect_ne_bot :
    ⁅(⊤ : Subgroup (alternatingGroup (Fin 5))), (⊤ : Subgroup (alternatingGroup (Fin 5)))⁆ = ⊤ ∧
      (⊤ : Subgroup (alternatingGroup (Fin 5))) ≠ ⊥ := by
  let T5 : Subgroup (alternatingGroup (Fin 5)) := ⊤
  have hsimple : IsSimpleGroup (alternatingGroup (Fin 5)) :=
    @alternatingGroup.isSimpleGroup (Fin 5) _ _ (by simp)
  let σ₁ : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 1 2
  let σ₂ : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 1 3
  have hs₁ : σ₁ ∈ alternatingGroup (Fin 5) := by
    rw [Equiv.Perm.mem_alternatingGroup, map_mul,
      Equiv.Perm.sign_swap (by simp), Equiv.Perm.sign_swap (by simp)]
    rfl
  have hs₂ : σ₂ ∈ alternatingGroup (Fin 5) := by
    rw [Equiv.Perm.mem_alternatingGroup, map_mul,
      Equiv.Perm.sign_swap (by simp), Equiv.Perm.sign_swap (by simp)]
    rfl
  let g₁ : alternatingGroup (Fin 5) := ⟨σ₁, hs₁⟩
  let g₂ : alternatingGroup (Fin 5) := ⟨σ₂, hs₂⟩
  have hσ₁_0 : σ₁ 0 = 1 :=
    (congrArg (Equiv.swap (0 : Fin 5) 1)
      (show Equiv.swap (1 : Fin 5) 2 0 = 0 from
        Equiv.swap_apply_of_ne_of_ne (by simp) (by simp))).trans (Equiv.swap_apply_left 0 1)
  have hσ₁_1 : σ₁ 1 = 2 :=
    (congrArg (Equiv.swap (0 : Fin 5) 1) (Equiv.swap_apply_left 1 2)).trans
      (Equiv.swap_apply_of_ne_of_ne (by simp) (by simp))
  have hσ₁_3 : σ₁ 3 = 3 :=
    (congrArg (Equiv.swap (0 : Fin 5) 1)
      (show Equiv.swap (1 : Fin 5) 2 3 = 3 from
        Equiv.swap_apply_of_ne_of_ne (by simp) (by simp))).trans
      (Equiv.swap_apply_of_ne_of_ne (by simp) (by simp))
  have hσ₂_1 : σ₂ 1 = 3 :=
    (congrArg (Equiv.swap (0 : Fin 5) 1) (Equiv.swap_apply_left 1 3)).trans
      (Equiv.swap_apply_of_ne_of_ne (by simp) (by simp))
  have hσ₂_2 : σ₂ 2 = 2 :=
    (congrArg (Equiv.swap (0 : Fin 5) 1)
      (show Equiv.swap (1 : Fin 5) 3 2 = 2 from
        Equiv.swap_apply_of_ne_of_ne (by simp) (by simp))).trans
      (Equiv.swap_apply_of_ne_of_ne (by simp) (by simp))
  have hne : T5 ≠ ⊥ := fun hbot => by
    have hg1 : g₁ = 1 := Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_top g₁)
    have h0 : σ₁ 0 = 0 := congrArg (fun g : alternatingGroup (Fin 5) => g.1 0) hg1
    exact absurd (hσ₁_0.symm.trans h0) (by simp)
  refine ⟨?_, hne⟩
  rcases hsimple.eq_bot_or_eq_top_of_normal ⁅T5, T5⁆ (Subgroup.commutator_normal T5 T5) with
    hbot | htop
  · exfalso
    have hmem : g₁ * g₂ * g₁⁻¹ * g₂⁻¹ ∈ ⁅T5, T5⁆ := by
      rw [Subgroup.commutator_def]
      exact Subgroup.subset_closure ⟨g₁, trivial, g₂, trivial, rfl⟩
    have h1 : g₁ * g₂ * g₁⁻¹ * g₂⁻¹ = 1 := Subgroup.mem_bot.mp (hbot ▸ hmem)
    have h2 : g₁ * g₂ * (g₂ * g₁)⁻¹ = 1 := by rwa [mul_inv_rev, ← mul_assoc]
    have hc : g₁ * g₂ = g₂ * g₁ := mul_inv_eq_one.mp h2
    have heq : σ₁ (σ₂ 1) = σ₂ (σ₁ 1) := congrArg (fun g : alternatingGroup (Fin 5) => g.1 1) hc
    rw [hσ₂_1, hσ₁_3, hσ₁_1, hσ₂_2] at heq
    exact absurd heq (by simp)
  · exact htop

private theorem grpCat_interesting :
    OMA.S_mo_264009.IsInteresting GrpCat.{0} (forget GrpCat.{0}) := by
  have _ : HasFiniteColimits GrpCat.{0} := grpCat_hasFiniteColimits
  rcases exists_maximalModelCategory GrpCat.{0} grpL grpR grp_lift grp_fac
    grp_retract.1 grp_retract.2 with ⟨mc, _, hmcF⟩
  intro hunint
  let G₁ := GrpCat.of (Multiplicative (ZMod 60))
  let G₂ := GrpCat.of (alternatingGroup (Fin 5))
  let T := GrpCat.of PUnit.{1}
  let f₁ : G₁ ⟶ T :=
    GrpCat.ofHom { toFun := fun _ => (), map_one' := rfl, map_mul' := fun _ _ => rfl }
  let f₂ : G₂ ⟶ T :=
    GrpCat.ofHom { toFun := fun _ => (), map_one' := rfl, map_mul' := fun _ _ => rfl }
  have hcard₁ : Fintype.card (Multiplicative (ZMod 60)) = 60 := by
    rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]
  let eA : (forget GrpCat.{0}).obj G₁ ≃ (forget GrpCat.{0}).obj G₂ :=
    Fintype.equivOfCardEq (hcard₁.trans card_alt5.symm)
  have hf₁ : grpR f₁ := by
    intro P _ hP
    rw [← hP, Subgroup.commutator_def, eq_bot_iff, Subgroup.closure_le]
    rintro _ ⟨a, _, b, _, rfl⟩
    simp [commutatorElement_def]
  have hf₂ : ¬ grpR f₂ := fun h =>
    alt5_top_perfect_ne_bot.2 (h ⊤ (fun _ _ => rfl) alt5_top_perfect_ne_bot.1)
  exact not_transferred_of_set_equiv (forget GrpCat.{0}) mc f₁ f₂ eA (Equiv.refl _)
    (fun _ => rfl) (hmcF.symm ▸ hf₁) (hmcF.symm ▸ hf₂) (hunint mc)

/-! ## Part 2: `MonCat.{0}` is interesting (prime-face model structure) -/

private def IsPrimeFace {M : Type} [Monoid M] (S : Set M) : Prop :=
  (1 : M) ∈ S ∧ (∀ a b : M, a ∈ S → b ∈ S → a * b ∈ S) ∧
    (∀ a b : M, a * b ∈ S → a ∈ S ∧ b ∈ S)

private def monL : MorphismProperty MonCat.{0} :=
  fun _ _ f => ∀ S : Set _, IsPrimeFace S → Set.range f.hom ⊆ S → S = Set.univ

private def monR : MorphismProperty MonCat.{0} :=
  fun _ _ f => Function.Injective f.hom ∧ IsPrimeFace (Set.range f.hom)

private theorem mon_lift ⦃A B X Y : MonCat.{0}⦄ (i : A ⟶ B) (p : X ⟶ Y)
    (hi : monL i) (hp : monR p) : HasLiftingProperty i p := by
  refine ⟨fun {u v} sq => ⟨⟨?_⟩⟩⟩
  let S : Set B := v.hom ⁻¹' Set.range p.hom
  have hS : IsPrimeFace S :=
    ⟨⟨1, map_one p.hom ▸ (map_one v.hom).symm⟩,
     fun a b ha hb => by
       rcases ha with ⟨xa, hxa⟩; rcases hb with ⟨xb, hxb⟩
       exact ⟨xa * xb, by rw [map_mul, map_mul, hxa, hxb]⟩,
     fun a b hab => by
       change v.hom (a * b) ∈ Set.range p.hom at hab
       rw [map_mul] at hab
       exact hp.2.2.2 _ _ hab⟩
  have hsub : Set.range i.hom ⊆ S := by
    rintro _ ⟨a, rfl⟩
    exact ⟨u.hom a, ConcreteCategory.congr_hom sq.w a⟩
  have huniv : ∀ b : B, ∃ x : X, p.hom x = v.hom b := fun b =>
    Set.eq_univ_iff_forall.mp (hi S hS hsub) b
  let lfn : B → X := fun b => (huniv b).choose
  have hl : ∀ b : B, p.hom (lfn b) = v.hom b := fun b => (huniv b).choose_spec
  let lhom : B →* X :=
    { toFun := lfn
      map_one' := hp.1 (by rw [hl, map_one, map_one])
      map_mul' := fun a b => hp.1 (by rw [hl, map_mul, map_mul, hl, hl]) }
  exact
    { l := MonCat.ofHom lhom
      fac_left := by
        ext a; apply hp.1
        change p.hom (lfn (i.hom a)) = p.hom (u.hom a)
        rw [hl]; exact (ConcreteCategory.congr_hom sq.w a).symm
      fac_right := by ext b; exact hl b }

private theorem mon_fac ⦃X Y : MonCat.{0}⦄ (f : X ⟶ Y) :
    ∃ (Z : MonCat.{0}) (i : X ⟶ Z) (p : Z ⟶ Y), monL i ∧ monR p ∧ i ≫ p = f := by
  let S : Set Y := {y : Y | ∀ F : Set Y, IsPrimeFace F → Set.range f.hom ⊆ F → y ∈ F}
  have hS : IsPrimeFace S :=
    ⟨fun _ hF _ => hF.1,
     fun a b ha hb F hF hsub => hF.2.1 a b (ha F hF hsub) (hb F hF hsub),
     fun a b hab =>
       ⟨fun F hF hsub => (hF.2.2 a b (hab F hF hsub)).1,
        fun F hF hsub => (hF.2.2 a b (hab F hF hsub)).2⟩⟩
  let Ssub : Submonoid Y :=
    { carrier := S, one_mem' := hS.1, mul_mem' := fun ha hb => hS.2.1 _ _ ha hb }
  let ihom : X →* Ssub :=
    { toFun := fun x => ⟨f.hom x, fun _ _ hsub => hsub ⟨x, rfl⟩⟩
      map_one' := Subtype.ext (map_one f.hom)
      map_mul' := fun a b => Subtype.ext (map_mul f.hom a b) }
  refine ⟨MonCat.of Ssub, MonCat.ofHom ihom, MonCat.ofHom Ssub.subtype, ?_, ?_, ?_⟩
  · intro T hT hTsub
    have hTY : IsPrimeFace (Subtype.val '' T) := by
      refine ⟨⟨1, hT.1, rfl⟩, ?_, ?_⟩
      · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a * b, hT.2.1 a b ha hb, rfl⟩
      · rintro a b ⟨c, hc, hcab⟩
        have habS : a * b ∈ S := hcab ▸ c.2
        rcases hS.2.2 a b habS with ⟨haS, hbS⟩
        have hmul : (⟨a, haS⟩ : Ssub) * ⟨b, hbS⟩ = c := Subtype.ext hcab.symm
        rcases hT.2.2 ⟨a, haS⟩ ⟨b, hbS⟩ (hmul.symm ▸ hc) with ⟨haT, hbT⟩
        exact ⟨⟨⟨a, haS⟩, haT, rfl⟩, ⟨⟨b, hbS⟩, hbT, rfl⟩⟩
    have hsubY : Set.range f.hom ⊆ Subtype.val '' T := by
      rintro _ ⟨x, rfl⟩
      exact ⟨ihom x, hTsub ⟨x, rfl⟩, rfl⟩
    ext z
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    rcases z.2 _ hTY hsubY with ⟨w, hw, hwz⟩
    exact Subtype.ext hwz ▸ hw
  · refine ⟨Subtype.val_injective, ?_⟩
    have hr : Set.range (MonCat.ofHom Ssub.subtype).hom = S := Subtype.range_coe
    rwa [hr]
  · ext x; rfl

private theorem mon_retract : monL.IsStableUnderRetracts ∧ monR.IsStableUnderRetracts := by
  refine ⟨⟨fun {A B A' B' f g} h hg => ?_⟩, ⟨fun {X Y X' Y' f g} h hg => ?_⟩⟩
  · intro S hS hsub
    have hrr : ∀ b : B, h.r.right.hom (h.i.right.hom b) = b := fun b =>
      ConcreteCategory.congr_hom (congrArg CommaMorphism.right h.retract) b
    let S' : Set B' := h.r.right.hom ⁻¹' S
    have hS' : IsPrimeFace S' :=
      ⟨by change h.r.right.hom 1 ∈ S; rw [map_one]; exact hS.1,
       fun a b ha hb => by
         change h.r.right.hom (a * b) ∈ S; rw [map_mul]; exact hS.2.1 _ _ ha hb,
       fun a b hab => by
         change h.r.right.hom (a * b) ∈ S at hab; rw [map_mul] at hab; exact hS.2.2 _ _ hab⟩
    have hsub' : Set.range g.hom ⊆ S' := by
      rintro _ ⟨a', rfl⟩
      change h.r.right.hom (g.hom a') ∈ S
      have hwr : h.r.right.hom (g.hom a') = f.hom (h.r.left.hom a') :=
        (ConcreteCategory.congr_hom (Arrow.w h.r) a').symm
      rw [hwr]
      exact hsub ⟨h.r.left.hom a', rfl⟩
    have huniv := Set.eq_univ_iff_forall.mp (hg S' hS' hsub')
    ext b
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    have : h.r.right.hom (h.i.right.hom b) ∈ S := huniv (h.i.right.hom b)
    rwa [hrr] at this
  · have hrl : ∀ x : X, h.r.left.hom (h.i.left.hom x) = x := fun x =>
      ConcreteCategory.congr_hom (congrArg CommaMorphism.left h.retract) x
    have hrr : ∀ y : Y, h.r.right.hom (h.i.right.hom y) = y := fun y =>
      ConcreteCategory.congr_hom (congrArg CommaMorphism.right h.retract) y
    have hinj : Function.Injective f.hom := by
      intro x₁ x₂ hx
      have hg1 : g.hom (h.i.left.hom x₁) = g.hom (h.i.left.hom x₂) := by
        have hw1 : g.hom (h.i.left.hom x₁) = h.i.right.hom (f.hom x₁) :=
          ConcreteCategory.congr_hom (Arrow.w h.i) x₁
        have hw2 : g.hom (h.i.left.hom x₂) = h.i.right.hom (f.hom x₂) :=
          ConcreteCategory.congr_hom (Arrow.w h.i) x₂
        rw [hw1, hw2]
        exact congrArg h.i.right.hom hx
      rw [← hrl x₁, ← hrl x₂, hg.1 hg1]
    have hmem : ∀ y : Y, y ∈ Set.range f.hom ↔ h.i.right.hom y ∈ Set.range g.hom := by
      intro y; constructor
      · rintro ⟨x, rfl⟩
        exact ⟨h.i.left.hom x, ConcreteCategory.congr_hom (Arrow.w h.i) x⟩
      · rintro ⟨x', hx'⟩
        refine ⟨h.r.left.hom x', ?_⟩
        have hwr : f.hom (h.r.left.hom x') = h.r.right.hom (g.hom x') :=
          ConcreteCategory.congr_hom (Arrow.w h.r) x'
        rw [hwr]
        change h.r.right.hom (g.hom x') = y
        rw [hx', hrr]
    refine ⟨hinj, ⟨1, map_one f.hom⟩, ?_, ?_⟩
    · rintro _ _ ⟨x₁, rfl⟩ ⟨x₂, rfl⟩
      exact ⟨x₁ * x₂, map_mul f.hom x₁ x₂⟩
    · intro a b hab
      have hab' : h.i.right.hom a * h.i.right.hom b ∈ Set.range g.hom := by
        rw [← map_mul]; exact (hmem (a * b)).mp hab
      rcases hg.2.2.2 _ _ hab' with ⟨ha, hb⟩
      exact ⟨(hmem a).mpr ha, (hmem b).mpr hb⟩

private instance instMonoidBoolAnd : Monoid Bool where
  mul := Bool.and
  one := true
  mul_assoc := Bool.and_assoc
  one_mul := Bool.true_and
  mul_one := Bool.and_true

private theorem monCat_interesting :
    OMA.S_mo_264009.IsInteresting MonCat.{0} (forget MonCat.{0}) := by
  rcases exists_maximalModelCategory MonCat.{0} monL monR mon_lift mon_fac
    mon_retract.1 mon_retract.2 with ⟨mc, _, hmcF⟩
  intro hunint
  let I := MonCat.of PUnit.{1}
  let M₁ := MonCat.of Bool
  let M₂ := MonCat.of (Multiplicative (ZMod 2))
  let f₁ : I ⟶ M₁ := MonCat.ofHom
    { toFun := fun _ => true, map_one' := rfl, map_mul' := fun _ _ => rfl }
  let f₂ : I ⟶ M₂ := MonCat.ofHom
    { toFun := fun _ => 1, map_one' := rfl, map_mul' := fun _ _ => rfl }
  let eB : Bool ≃ Multiplicative (ZMod 2) :=
    { toFun := fun b => if b then 1 else Multiplicative.ofAdd 1
      invFun := fun z => if z = 1 then true else false
      left_inv := fun b => by
        cases b <;> simp [show Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 from fun h =>
          zero_ne_one (α := ZMod 2) (Multiplicative.ofAdd.injective h).symm]
      right_inv := fun z => by
        by_cases hz : z = 1
        · subst hz; simp
        · simp only [if_neg hz]
          apply Multiplicative.toAdd.injective
          have ha : Multiplicative.toAdd z ≠ 0 := fun h => hz (Multiplicative.toAdd.injective h)
          have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x => by
            fin_cases x
            · exact Or.inl rfl
            · exact Or.inr rfl
          rcases h01 (Multiplicative.toAdd z) with h0 | h1
          · exact absurd h0 ha
          · exact h1.symm }
  have hf₁ : monR f₁ := by
    refine ⟨fun a b _ => Subsingleton.elim a b, ⟨(), rfl⟩, ?_, ?_⟩
    · rintro _ _ ⟨_, rfl⟩ ⟨_, rfl⟩; exact ⟨(), rfl⟩
    · rintro (_ | _) (_ | _) ⟨⟨⟩, h⟩
      · cases h
      · cases h
      · cases h
      · exact ⟨⟨(), rfl⟩, ⟨(), rfl⟩⟩
  have hf₂ : ¬ monR f₂ := by
    rintro ⟨_, _, _, hface⟩
    let g : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
    have hsq : g * g ∈ Set.range f₂.hom :=
      ⟨(), show (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd ((1 : ZMod 2) + 1) from rfl⟩
    rcases (hface g g hsq).1 with ⟨⟨⟩, hg⟩
    exact zero_ne_one (α := ZMod 2) (Multiplicative.ofAdd.injective hg)
  exact not_transferred_of_set_equiv (forget MonCat.{0}) mc f₁ f₂ (Equiv.refl _) eB
    (fun _ => rfl) (hmcF.symm ▸ hf₁) (hmcF.symm ▸ hf₂) (hunint mc)

/-! ## Part 3: `ModuleCat.{0} K` is uninteresting for every field `K` -/

private def setInj : MorphismProperty Type := fun _ _ f => Function.Injective f

private def setSurj : MorphismProperty Type := fun _ _ f => Function.Surjective f

private theorem set_iso_all_mc : ∃ ms : ModelCategory Type,
    @weakEquivalences Type _ ms.categoryWithWeakEquivalences = MorphismProperty.isomorphisms Type ∧
    @fibrations Type _ ms.categoryWithFibrations = ⊤ := by
  let cFib : CategoryWithFibrations Type := { fibrations := ⊤ }
  let cCof : CategoryWithCofibrations Type := { cofibrations := ⊤ }
  let cWE : CategoryWithWeakEquivalences Type :=
    { weakEquivalences := MorphismProperty.isomorphisms Type }
  have hl : ∀ ⦃A B X Y : Type⦄ (i : A ⟶ B) (p : X ⟶ Y),
      MorphismProperty.isomorphisms Type i → HasLiftingProperty i p := fun _ _ _ _ i _ hi => by
    have _ : IsIso i := hi
    exact inferInstance
  have hr : ∀ ⦃A B X Y : Type⦄ (i : A ⟶ B) (p : X ⟶ Y),
      MorphismProperty.isomorphisms Type p → HasLiftingProperty i p := fun _ _ _ _ _ p hp => by
    have _ : IsIso p := hp
    exact inferInstance
  refine ⟨{
    categoryWithFibrations := cFib
    categoryWithCofibrations := cCof
    categoryWithWeakEquivalences := cWE
    cm1a := inferInstance
    cm1b := inferInstance
    cm2 := (inferInstance : (MorphismProperty.isomorphisms Type).HasTwoOutOfThreeProperty)
    cm3a := (inferInstance : (MorphismProperty.isomorphisms Type).IsStableUnderRetracts)
    cm3b := { of_retract := fun _ _ => trivial }
    cm3c := { of_retract := fun _ _ => trivial }
    cm4a := fun i p _ hw _ => hl i p hw.1
    cm4b := fun i p _ _ hw => hr i p hw.1
    cm5a := ⟨fun {X Y} f => ⟨{
      Z := X, i := 𝟙 X, p := f
      hi := ⟨trivial, MorphismProperty.isomorphisms.infer_property (𝟙 X)⟩
      hp := trivial, fac := Category.id_comp f }⟩⟩
    cm5b := ⟨fun {X Y} f => ⟨{
      Z := Y, i := f, p := 𝟙 Y
      hi := trivial
      hp := ⟨trivial, MorphismProperty.isomorphisms.infer_property (𝟙 Y)⟩
      fac := Category.comp_id f }⟩⟩ }, rfl, rfl⟩

private theorem set_top_iso_all_mc : ∃ ms : ModelCategory Type,
    @weakEquivalences Type _ ms.categoryWithWeakEquivalences = ⊤ ∧
    @fibrations Type _ ms.categoryWithFibrations = ⊤ :=
  exists_maximalModelCategory Type (MorphismProperty.isomorphisms Type) ⊤
    (fun _ _ _ _ i _ hi _ => by have _ : IsIso i := hi; exact inferInstance)
    (fun X _ f => ⟨X, 𝟙 X, f, MorphismProperty.isomorphisms.infer_property (𝟙 X),
      trivial, Category.id_comp f⟩)
    inferInstance { of_retract := fun _ _ => trivial }

private theorem set_top_all_iso_mc : ∃ ms : ModelCategory Type,
    @weakEquivalences Type _ ms.categoryWithWeakEquivalences = ⊤ ∧
    @fibrations Type _ ms.categoryWithFibrations = MorphismProperty.isomorphisms Type :=
  exists_maximalModelCategory Type ⊤ (MorphismProperty.isomorphisms Type)
    (fun _ _ _ _ _ p _ hp => by have _ : IsIso p := hp; exact inferInstance)
    (fun _ Y f => ⟨Y, f, 𝟙 Y, trivial, MorphismProperty.isomorphisms.infer_property (𝟙 Y),
      Category.comp_id f⟩)
    { of_retract := fun _ _ => trivial } inferInstance

private theorem setInj_surj_retract :
    setInj.IsStableUnderRetracts ∧ setSurj.IsStableUnderRetracts := by
  refine ⟨⟨fun {A B A' B' f g} h hg a₁ a₂ ha => ?_⟩, ⟨fun {A B A' B' f g} h hg b => ?_⟩⟩
  · have hrl : ∀ a : A, h.r.left (h.i.left a) = a := fun a =>
      congr_fun (congrArg (fun k : A ⟶ A => (k : A → A))
        (congrArg CommaMorphism.left h.retract)) a
    have hw : ∀ a : A, g (h.i.left a) = h.i.right (f a) := fun a =>
      congr_fun (congrArg (fun k : A ⟶ B' => (k : A → B')) (Arrow.w h.i)) a
    have h12 : g (h.i.left a₁) = g (h.i.left a₂) :=
      (hw a₁).trans ((congrArg h.i.right ha).trans (hw a₂).symm)
    exact (hrl a₁).symm.trans ((congrArg h.r.left (hg h12)).trans (hrl a₂))
  · have hrr : h.r.right (h.i.right b) = b :=
      congr_fun (congrArg (fun k : B ⟶ B => (k : B → B))
        (congrArg CommaMorphism.right h.retract)) b
    rcases hg (h.i.right b) with ⟨a', ha'⟩
    have hw : f (h.r.left a') = h.r.right (g a') :=
      congr_fun (congrArg (fun k : A' ⟶ B => (k : A' → B)) (Arrow.w h.r)) a'
    exact ⟨h.r.left a', by rw [hw, ha', hrr]⟩
private theorem set_top_inj_surj_mc : ∃ ms : ModelCategory Type,
    @weakEquivalences Type _ ms.categoryWithWeakEquivalences = ⊤ ∧
    @fibrations Type _ ms.categoryWithFibrations = setSurj := by
  refine exists_maximalModelCategory Type setInj setSurj ?_ ?_
    setInj_surj_retract.1 setInj_surj_retract.2
  · intro A B X Y i p hi hp
    refine ⟨fun {u v} sq => ⟨⟨?_⟩⟩⟩
    classical
    let lfn : B → X := fun b =>
      if h : ∃ a : A, i a = b then u h.choose else (hp (v b)).choose
    exact
      { l := TypeCat.ofHom lfn
        fac_left := by
          ext a
          have hex : ∃ a' : A, i a' = i a := ⟨a, rfl⟩
          change lfn (i a) = u a
          simp only [lfn, dif_pos hex]
          exact congrArg u (hi hex.choose_spec)
        fac_right := by
          ext b
          change p (lfn b) = v b
          by_cases hex : ∃ a : A, i a = b
          · simp only [lfn, dif_pos hex]
            have hw : p (u hex.choose) = v (i hex.choose) :=
              ConcreteCategory.congr_hom sq.w hex.choose
            rw [hw, hex.choose_spec]
          · simp only [lfn, dif_neg hex]
            exact (hp (v b)).choose_spec }
  · intro X Y f
    refine ⟨X ⊕ Y, TypeCat.ofHom Sum.inl, TypeCat.ofHom (Sum.elim f id),
      Sum.inl_injective, fun y => ⟨Sum.inr y, rfl⟩, by ext x; rfl⟩

private theorem set_top_surj_inj_mc : ∃ ms : ModelCategory Type,
    @weakEquivalences Type _ ms.categoryWithWeakEquivalences = ⊤ ∧
    @fibrations Type _ ms.categoryWithFibrations = setInj := by
  refine exists_maximalModelCategory Type setSurj setInj ?_ ?_
    setInj_surj_retract.2 setInj_surj_retract.1
  · intro A B X Y i p hi hp
    refine ⟨fun {u v} sq => ⟨⟨?_⟩⟩⟩
    let lfn : B → X := fun b => u (hi b).choose
    have hl : ∀ b : B, p (lfn b) = v b := fun b => by
      have hw : p (u (hi b).choose) = v (i (hi b).choose) :=
        ConcreteCategory.congr_hom sq.w (hi b).choose
      change p (u (hi b).choose) = v b; rw [hw, (hi b).choose_spec]
    exact
      { l := TypeCat.ofHom lfn
        fac_left := by
          ext a; apply hp
          have hw : p (u a) = v (i a) := ConcreteCategory.congr_hom sq.w a
          change p (lfn (i a)) = p (u a); rw [hl, hw]
        fac_right := by ext b; exact hl b }
  · intro X Y f
    refine ⟨Set.range f, TypeCat.ofHom (Set.rangeFactorization f), TypeCat.ofHom Subtype.val,
      Set.rangeFactorization_surjective, Subtype.val_injective, by ext x; rfl⟩

private theorem mod_wfs_classify (K : Type) [Field K]
    (L R : MorphismProperty (ModuleCat.{0} K))
    [hwfs : MorphismProperty.IsWeakFactorizationSystem L R] :
    (L = MorphismProperty.isomorphisms (ModuleCat.{0} K) ∧ R = ⊤) ∨
    (L = (setInj.inverseImage (forget (ModuleCat.{0} K))) ∧
      R = (setSurj.inverseImage (forget (ModuleCat.{0} K)))) ∨
    (L = (setSurj.inverseImage (forget (ModuleCat.{0} K))) ∧
      R = (setInj.inverseImage (forget (ModuleCat.{0} K)))) ∨
    (L = ⊤ ∧ R = MorphismProperty.isomorphisms (ModuleCat.{0} K)) := by
  let Z : ModuleCat.{0} K := ModuleCat.of K PUnit.{1}
  let K1 : ModuleCat.{0} K := ModuleCat.of K K
  let p₁ : K1 ⟶ Z := ModuleCat.ofHom 0
  let i₁ : Z ⟶ K1 := ModuleCat.ofHom 0
  have hL_iff : ∀ ⦃A B : ModuleCat.{0} K⦄ (f : A ⟶ B), L f ↔ R.llp f := fun _ _ _ => by
    rw [MorphismProperty.llp_eq_of_wfs L R]
  have hR_iff : ∀ ⦃X Y : ModuleCat.{0} K⦄ (f : X ⟶ Y), R f ↔ L.rlp f := fun _ _ _ => by
    rw [MorphismProperty.rlp_eq_of_wfs L R]
  have hL_iso : ∀ ⦃A B : ModuleCat.{0} K⦄ (f : A ⟶ B), IsIso f → L f := fun _ _ f _ =>
    (hL_iff f).mpr fun _ _ _ _ => inferInstance
  have hL_prod : ∀ ⦃A₁ B₁ A₂ B₂ : ModuleCat.{0} K⦄ (f₁ : A₁ ⟶ B₁) (f₂ : A₂ ⟶ B₂),
      L f₁ → L f₂ → L (ModuleCat.ofHom (f₁.hom.prodMap f₂.hom)) := by
    intro A₁ B₁ A₂ B₂ f₁ f₂ hf₁ hf₂
    refine (hL_iff _).mpr fun {X Y} p hp => ⟨fun {u v} sq => ⟨⟨?_⟩⟩⟩
    let ιA₁ : A₁ ⟶ ModuleCat.of K (A₁ × A₂) := ModuleCat.ofHom (LinearMap.inl K A₁ A₂)
    let ιA₂ : A₂ ⟶ ModuleCat.of K (A₁ × A₂) := ModuleCat.ofHom (LinearMap.inr K A₁ A₂)
    let ιB₁ : B₁ ⟶ ModuleCat.of K (B₁ × B₂) := ModuleCat.ofHom (LinearMap.inl K B₁ B₂)
    let ιB₂ : B₂ ⟶ ModuleCat.of K (B₁ × B₂) := ModuleCat.ofHom (LinearMap.inr K B₁ B₂)
    have sq₁ : CommSq (ιA₁ ≫ u) f₁ p (ιB₁ ≫ v) :=
      ⟨by rw [Category.assoc, sq.w, ← Category.assoc, ← Category.assoc]
          refine congrArg (· ≫ v) (ModuleCat.hom_ext (LinearMap.ext fun _ => Prod.ext rfl ?_))
          exact map_zero f₂.hom⟩
    have sq₂ : CommSq (ιA₂ ≫ u) f₂ p (ιB₂ ≫ v) :=
      ⟨by rw [Category.assoc, sq.w, ← Category.assoc, ← Category.assoc]
          refine congrArg (· ≫ v) (ModuleCat.hom_ext (LinearMap.ext fun _ => Prod.ext ?_ rfl))
          exact map_zero f₁.hom⟩
    have _ : HasLiftingProperty f₁ p := (hL_iff f₁).mp hf₁ p hp
    have _ : HasLiftingProperty f₂ p := (hL_iff f₂).mp hf₂ p hp
    exact
      { l := ModuleCat.ofHom (sq₁.lift.hom.coprod sq₂.lift.hom)
        fac_left := ModuleCat.hom_ext <| LinearMap.ext fun ⟨a₁, a₂⟩ => by
          have h1 : sq₁.lift.hom (f₁.hom a₁) = u.hom (a₁, 0) :=
            ConcreteCategory.congr_hom sq₁.fac_left a₁
          have h2 : sq₂.lift.hom (f₂.hom a₂) = u.hom (0, a₂) :=
            ConcreteCategory.congr_hom sq₂.fac_left a₂
          change sq₁.lift.hom (f₁.hom a₁) + sq₂.lift.hom (f₂.hom a₂) = u.hom (a₁, a₂)
          rw [h1, h2]
          rw [← map_add]; simp
        fac_right := ModuleCat.hom_ext <| LinearMap.ext fun ⟨b₁, b₂⟩ => by
          have h1 : p.hom (sq₁.lift.hom b₁) = v.hom (b₁, 0) :=
            ConcreteCategory.congr_hom sq₁.fac_right b₁
          have h2 : p.hom (sq₂.lift.hom b₂) = v.hom (0, b₂) :=
            ConcreteCategory.congr_hom sq₂.fac_right b₂
          change p.hom (sq₁.lift.hom b₁ + sq₂.lift.hom b₂) = v.hom (b₁, b₂)
          rw [map_add, h1, h2]
          rw [← map_add]; simp }
  have hL_toZero : L p₁ →
      ∀ (V : ModuleCat.{0} K), L (ModuleCat.ofHom (0 : V →ₗ[K] PUnit.{1})) := by
    intro hp₁ V
    refine (hL_iff _).mpr fun {X Y} p hp => ⟨fun {u v} sq => ⟨⟨?_⟩⟩⟩
    have _ : HasLiftingProperty p₁ p := (hL_iff p₁).mp hp₁ p hp
    let b := Module.Basis.ofVectorSpace K V
    have hker : ∀ x : V, p.hom (u.hom x) = 0 := fun x => by
      have hw : p.hom (u.hom x) = v.hom 0 := ConcreteCategory.congr_hom sq.w x
      rwa [map_zero] at hw
    have hu0 : ∀ x : V, u.hom x = 0 := by
      intro x
      have sqx : CommSq (ModuleCat.ofHom (LinearMap.toSpanSingleton K X (u.hom x))) p₁ p
          (ModuleCat.ofHom 0) :=
        ⟨ModuleCat.hom_ext (LinearMap.ext fun r => by
          change p.hom (r • u.hom x) = 0; rw [map_smul, hker x, smul_zero])⟩
      have h1 := ConcreteCategory.congr_hom sqx.fac_left (1 : K)
      change sqx.lift.hom 0 = (1 : K) • u.hom x at h1
      rw [map_zero, one_smul] at h1
      exact h1.symm
    let _ := b
    exact
      { l := ModuleCat.ofHom 0
        fac_left := by ext x; exact (hu0 x).symm
        fac_right := ModuleCat.hom_ext (LinearMap.ext fun x => by
          change p.hom 0 = v.hom x; rw [Subsingleton.elim x 0, map_zero, map_zero]) }
  have hL_fromZero : L i₁ → ∀ (W : ModuleCat.{0} K),
      L (ModuleCat.ofHom (0 : PUnit.{1} →ₗ[K] W)) := by
    intro hi₁ W
    refine (hL_iff _).mpr fun {X Y} p hp => ⟨fun {u v} sq => ⟨⟨?_⟩⟩⟩
    have _ : HasLiftingProperty i₁ p := (hL_iff i₁).mp hi₁ p hp
    let b := Module.Basis.ofVectorSpace K W
    have hsurj : ∀ y : Y, ∃ x : X, p.hom x = y := by
      intro y
      have sqy : CommSq (ModuleCat.ofHom 0) i₁ p
          (ModuleCat.ofHom (LinearMap.toSpanSingleton K Y y)) :=
        ⟨ModuleCat.hom_ext (LinearMap.ext fun _ => by change p.hom 0 = (0 : K) • y; simp)⟩
      have h1 : p.hom (sqy.lift.hom 1) = (1 : K) • y :=
        ConcreteCategory.congr_hom sqy.fac_right (1 : K)
      exact ⟨sqy.lift.hom 1, by rwa [one_smul] at h1⟩
    let lhom : W →ₗ[K] X := b.constr K fun idx => (hsurj (v.hom (b idx))).choose
    exact
      { l := ModuleCat.ofHom lhom
        fac_left := ModuleCat.hom_ext (LinearMap.ext fun x => by
          change lhom 0 = u.hom x; rw [Subsingleton.elim x 0, map_zero, map_zero])
        fac_right := by
          apply ModuleCat.hom_ext
          refine b.ext fun idx => ?_
          change p.hom (lhom (b idx)) = v.hom (b idx)
          simp only [lhom, Module.Basis.constr_basis]
          exact (hsurj (v.hom (b idx))).choose_spec }
  have hL_ret : L.IsStableUnderRetracts := by
    rw [← MorphismProperty.llp_eq_of_wfs L R]; exact inferInstance
  have hL_of_not_inj : ∀ ⦃A B : ModuleCat.{0} K⦄ (f : A ⟶ B),
      L f → ¬ Function.Injective f.hom → L p₁ := by
    intro A B f hf hninj
    have hne : ∃ a : A, a ≠ 0 ∧ f.hom a = 0 := by
      by_contra hall; push Not at hall
      exact hninj ((injective_iff_map_eq_zero f.hom).mpr fun a ha =>
        Classical.byContradiction fun h0 => hall a h0 ha)
    rcases hne with ⟨a, ha0, hfa⟩
    let S : Submodule K A := K ∙ a
    rcases S.exists_isCompl with ⟨T, hST⟩
    let eKS : K ≃ₗ[K] S := LinearEquiv.toSpanNonzeroSingleton K A a ha0
    let proj : A →ₗ[K] K := eKS.symm.toLinearMap.comp (S.projectionOnto T hST)
    have hpa : proj a = 1 := by
      have haS : eKS 1 = ⟨a, Submodule.mem_span_singleton_self a⟩ := Subtype.ext (one_smul K a)
      have hp0 : S.projectionOnto T hST a = ⟨a, Submodule.mem_span_singleton_self a⟩ :=
        Submodule.projectionOnto_apply_left hST ⟨a, Submodule.mem_span_singleton_self a⟩
      change eKS.symm (S.projectionOnto T hST a) = 1
      rw [hp0, ← haS, eKS.symm_apply_apply]
    have hret : RetractArrow p₁ f :=
      { i := Arrow.homMk (ModuleCat.ofHom (LinearMap.toSpanSingleton K A a))
          (ModuleCat.ofHom 0) (ModuleCat.hom_ext (LinearMap.ext fun r => by
            change f.hom (r • a) = 0; rw [map_smul, hfa, smul_zero]))
        r := Arrow.homMk (ModuleCat.ofHom proj) (ModuleCat.ofHom 0)
          (ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))
        retract :=
          have hpr : ∀ r : K, proj (r • a) = r := fun r => by
            rw [map_smul, hpa, smul_eq_mul, mul_one]
          CommaMorphism.ext (ModuleCat.hom_ext (LinearMap.ext fun r => hpr r))
          (ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)) }
    exact hL_ret.of_retract hret hf
  have hL_of_not_surj : ∀ ⦃A B : ModuleCat.{0} K⦄ (f : A ⟶ B),
      L f → ¬ Function.Surjective f.hom → L i₁ := by
    intro A B f hf hnsurj
    have hne : ∃ b : B, b ∉ LinearMap.range f.hom := by
      by_contra hall; push Not at hall; exact hnsurj hall
    rcases hne with ⟨b, hb⟩
    let Rng : Submodule K B := LinearMap.range f.hom
    rcases Rng.exists_isCompl with ⟨C, hRC⟩
    let q : B →ₗ[K] C := C.projectionOnto Rng hRC.symm
    have hqb0 : q b ≠ 0 := fun h0 => hb (by
      rcases (Rng.prodEquivOfIsCompl C hRC).surjective b with ⟨⟨r, c⟩, hrc⟩
      have hb' : b = r.1 + c.1 := hrc.symm
      have hqc : q b = c := by
        rw [hb', map_add, Submodule.projectionOnto_apply_right hRC.symm r,
          Submodule.projectionOnto_apply_left hRC.symm c, zero_add]
      have hc0 : (c : B) = 0 := congrArg Subtype.val (hqc.symm.trans h0)
      rw [hb', hc0, add_zero]; exact r.2)
    let S : Submodule K C := K ∙ q b
    rcases S.exists_isCompl with ⟨T, hST⟩
    let eKS : K ≃ₗ[K] S := LinearEquiv.toSpanNonzeroSingleton K C (q b) hqb0
    let lam : B →ₗ[K] K := (eKS.symm.toLinearMap.comp (S.projectionOnto T hST)).comp q
    have hlam_qb : lam (q b : B) = 1 := by
      have hqq : q (q b : B) = q b := Submodule.projectionOnto_apply_left hRC.symm (q b)
      have hS1 : eKS 1 = ⟨q b, Submodule.mem_span_singleton_self (q b)⟩ :=
        Subtype.ext (one_smul K (q b))
      have hp0 : S.projectionOnto T hST (q b) = ⟨q b, Submodule.mem_span_singleton_self (q b)⟩ :=
        Submodule.projectionOnto_apply_left hST ⟨q b, Submodule.mem_span_singleton_self (q b)⟩
      change eKS.symm (S.projectionOnto T hST (q (q b : B))) = 1
      rw [hqq, hp0, ← hS1, eKS.symm_apply_apply]
    have hlam_f : ∀ a : A, lam (f.hom a) = 0 := fun a => by
      have hq0 : q (f.hom a) = 0 :=
        Submodule.projectionOnto_apply_right hRC.symm ⟨f.hom a, ⟨a, rfl⟩⟩
      change eKS.symm (S.projectionOnto T hST (q (f.hom a))) = 0
      rw [hq0, map_zero, map_zero]
    have hret : RetractArrow i₁ f :=
      { i := Arrow.homMk (ModuleCat.ofHom 0)
          (ModuleCat.ofHom (LinearMap.toSpanSingleton K B (q b : B)))
          (ModuleCat.hom_ext (LinearMap.ext fun _ => by
            change f.hom 0 = (0 : K) • (q b : B); simp))
        r := Arrow.homMk (ModuleCat.ofHom 0) (ModuleCat.ofHom lam)
          (ModuleCat.hom_ext (LinearMap.ext fun a => (hlam_f a).symm))
        retract :=
          have hlr : ∀ r : K, lam (r • (q b : B)) = r := fun r => by
            rw [map_smul, hlam_qb, smul_eq_mul, mul_one]
          CommaMorphism.ext (ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))
            (ModuleCat.hom_ext (LinearMap.ext fun r => hlr r)) }
    exact hL_ret.of_retract hret hf
  have hL_decomp : ∀ ⦃A B : ModuleCat.{0} K⦄ (f : A ⟶ B),
      (Function.Injective f.hom ∨ L p₁) → (Function.Surjective f.hom ∨ L i₁) → L f := by
    intro A B f h1 h2
    let Ker : Submodule K A := LinearMap.ker f.hom
    rcases Ker.exists_isCompl with ⟨U, hKU⟩
    let Rng : Submodule K B := LinearMap.range f.hom
    rcases Rng.exists_isCompl with ⟨C, hRC⟩
    let eA : (Ker × U) ≃ₗ[K] A := Ker.prodEquivOfIsCompl U hKU
    let eB : (Rng × C) ≃ₗ[K] B := Rng.prodEquivOfIsCompl C hRC
    have hfU_inj : Function.Injective (f.hom.comp U.subtype) := by
      intro u₁ u₂ hu
      have hsub : (u₁ - u₂ : A) ∈ Ker ⊓ U :=
        ⟨by change f.hom (u₁ - u₂) = 0; rw [map_sub, sub_eq_zero]; exact hu, (u₁ - u₂).2⟩
      rw [hKU.inf_eq_bot, Submodule.mem_bot] at hsub
      exact Subtype.ext (sub_eq_zero.mp hsub)
    have hfU_surj : ∀ y : Rng, ∃ u : U, f.hom u.1 = y.1 := by
      rintro ⟨_, a, rfl⟩
      rcases eA.surjective a with ⟨⟨k, u⟩, hku⟩
      refine ⟨u, ?_⟩
      change f.hom u.1 = f.hom a
      rw [← hku]; change f.hom u.1 = f.hom (k.1 + u.1)
      rw [map_add, k.2, zero_add]
    let eUR : U ≃ₗ[K] Rng := LinearEquiv.ofBijective
      (LinearMap.codRestrict Rng (f.hom.comp U.subtype) fun u => ⟨u.1, rfl⟩)
      ⟨fun u₁ u₂ h => hfU_inj (congrArg Subtype.val h),
       fun y => let ⟨u, hu⟩ := hfU_surj y; ⟨u, Subtype.ext hu⟩⟩
    let gK : ModuleCat.of K Ker ⟶ Z := ModuleCat.ofHom 0
    let gU : ModuleCat.of K U ⟶ ModuleCat.of K Rng := ModuleCat.ofHom eUR.toLinearMap
    let gC : Z ⟶ ModuleCat.of K C := ModuleCat.ofHom 0
    have hgK : L gK := by
      rcases h1 with hinj | hp
      · have hsub : Subsingleton Ker :=
          ⟨fun a b => Subtype.ext (hinj (a.2.trans b.2.symm))⟩
        have heq : LinearEquiv.ofBijective gK.hom
            ⟨fun a b _ => Subsingleton.elim a b, fun ⟨⟩ => ⟨0, rfl⟩⟩ =
            LinearEquiv.ofBijective gK.hom
              ⟨fun a b _ => Subsingleton.elim a b, fun ⟨⟩ => ⟨0, rfl⟩⟩ := rfl
        let _ := heq
        let isoK : ModuleCat.of K Ker ≅ Z :=
          (LinearEquiv.ofBijective gK.hom
            ⟨fun a b _ => Subsingleton.elim a b, fun ⟨⟩ => ⟨0, rfl⟩⟩).toModuleIso
        exact hL_iso isoK.hom inferInstance
      · exact hL_toZero hp (ModuleCat.of K Ker)
    have hgU : L gU := hL_iso eUR.toModuleIso.hom inferInstance
    have hgC : L gC := by
      rcases h2 with hsurj | hi
      · have hsub : Subsingleton C := ⟨fun c₁ c₂ => by
          have hc : ∀ c : C, c = 0 := fun c => by
            rcases hsurj c.1 with ⟨a, ha⟩
            have hmem : (c : B) ∈ Rng ⊓ C := ⟨⟨a, ha⟩, c.2⟩
            rw [hRC.inf_eq_bot, Submodule.mem_bot] at hmem
            exact Subtype.ext hmem
          rw [hc c₁, hc c₂]⟩
        let isoC : Z ≅ ModuleCat.of K C :=
          (LinearEquiv.ofBijective gC.hom
            ⟨fun a b _ => Subsingleton.elim a b, fun c => ⟨(), Subsingleton.elim _ c⟩⟩).toModuleIso
        exact hL_iso isoC.hom inferInstance
      · exact hL_fromZero hi (ModuleCat.of K C)
    let mid : ModuleCat.of K ((Ker × U) × PUnit.{1}) ⟶ ModuleCat.of K ((PUnit.{1} × Rng) × C) :=
      ModuleCat.ofHom ((gK.hom.prodMap gU.hom).prodMap gC.hom)
    have hmid : L mid := hL_prod (ModuleCat.ofHom (gK.hom.prodMap gU.hom)) gC
      (hL_prod gK gU hgK hgU) hgC
    let eDom : ((Ker × U) × PUnit.{1}) ≃ₗ[K] A :=
      { toFun := fun x => eA x.1
        invFun := fun a => (eA.symm a, ())
        map_add' := fun x y => map_add eA x.1 y.1
        map_smul' := fun r x => map_smul eA r x.1
        left_inv := fun ⟨x, ⟨⟩⟩ => by simp
        right_inv := fun a => by simp }
    let eCod : ((PUnit.{1} × Rng) × C) ≃ₗ[K] B :=
      { toFun := fun y => eB (y.1.2, y.2)
        invFun := fun b => (((), (eB.symm b).1), (eB.symm b).2)
        map_add' := fun x y => map_add eB (x.1.2, x.2) (y.1.2, y.2)
        map_smul' := fun r x => map_smul eB r (x.1.2, x.2)
        left_inv := fun ⟨⟨⟨⟩, r⟩, c⟩ => by simp
        right_inv := fun b => by simp }
    have hfac_f : f = eDom.symm.toModuleIso.hom ≫ mid ≫ eCod.toModuleIso.hom :=
      ModuleCat.hom_ext (LinearMap.ext fun a => by
        rcases h : eA.symm a with ⟨k, u⟩
        have ha : a = k.1 + u.1 := by
          have h1 : eA (eA.symm a) = eA (k, u) := congrArg eA h
          rw [eA.apply_symm_apply] at h1; exact h1
        change f.hom a = eB (eUR (eA.symm a).2, 0)
        rw [h]; change f.hom a = (eUR u).1 + (0 : C).1
        rw [ZeroMemClass.coe_zero, add_zero, ha, map_add, k.2, zero_add]; rfl)
    have hret : RetractArrow f mid :=
      { i := Arrow.homMk eDom.symm.toModuleIso.hom eCod.symm.toModuleIso.hom (by
          change eDom.symm.toModuleIso.hom ≫ mid = f ≫ eCod.symm.toModuleIso.hom
          rw [hfac_f, Category.assoc, Category.assoc]
          have h1 : eCod.toModuleIso.hom ≫ eCod.symm.toModuleIso.hom = 𝟙 _ :=
            ModuleCat.hom_ext (LinearMap.ext fun y => eCod.symm_apply_apply y)
          rw [h1, Category.comp_id])
        r := Arrow.homMk eDom.toModuleIso.hom eCod.toModuleIso.hom (by
          change eDom.toModuleIso.hom ≫ f = mid ≫ eCod.toModuleIso.hom
          rw [hfac_f, ← Category.assoc]
          have h1 : eDom.toModuleIso.hom ≫ eDom.symm.toModuleIso.hom = 𝟙 _ :=
            ModuleCat.hom_ext (LinearMap.ext fun x => eDom.symm_apply_apply x)
          rw [h1, Category.id_comp])
        retract := CommaMorphism.ext
          (ModuleCat.hom_ext (LinearMap.ext fun x => eDom.apply_symm_apply x))
          (ModuleCat.hom_ext (LinearMap.ext fun y => eCod.apply_symm_apply y)) }
    exact hL_ret.of_retract hret hmid
  have hR_of_L : ∀ (L' R' : MorphismProperty (ModuleCat.{0} K)),
      L = L' → (∀ ⦃X Y : ModuleCat.{0} K⦄ (p : X ⟶ Y), L'.rlp p ↔ R' p) → R = R' := by
    intro L' R' hLL' hrlp
    ext X Y p; rw [hR_iff, hLL', hrlp]
  have hiso_iff : ∀ ⦃A B : ModuleCat.{0} K⦄ (f : A ⟶ B),
      MorphismProperty.isomorphisms (ModuleCat.{0} K) f ↔ Function.Bijective f.hom := by
    intro A B f; constructor
    · intro hf
      have _ : IsIso f := hf
      exact (asIso f).toLinearEquiv.bijective
    · intro hbij
      exact ⟨(LinearEquiv.ofBijective f.hom hbij).toModuleIso.inv,
        by ext x; exact (LinearEquiv.ofBijective f.hom hbij).left_inv x,
        by ext y; exact (LinearEquiv.ofBijective f.hom hbij).right_inv y⟩
  by_cases hp : L p₁ <;> by_cases hi : L i₁
  · right; right; right
    have hL : L = ⊤ := by
      ext A B f; exact ⟨fun _ => trivial, fun _ => hL_decomp f (Or.inr hp) (Or.inr hi)⟩
    refine ⟨hL, hR_of_L ⊤ (MorphismProperty.isomorphisms _) hL fun {X Y} p => ⟨fun h => ?_, ?_⟩⟩
    · have _ : HasLiftingProperty p p := h p trivial
      have sq : CommSq (𝟙 X) p p (𝟙 Y) := ⟨by simp⟩
      exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩
    · intro hiso _ _ _ _; have _ : IsIso p := hiso; exact inferInstance
  · right; right; left
    have hL : L = setSurj.inverseImage (forget (ModuleCat.{0} K)) := by
      ext A B f
      exact ⟨fun hf => Classical.byContradiction fun hns => hi (hL_of_not_surj f hf hns),
        fun hs => hL_decomp f (Or.inr hp) (Or.inl hs)⟩
    refine ⟨hL, hR_of_L _ _ hL fun {X Y} p => ⟨fun h => ?_, fun hinj A B e he => ?_⟩⟩
    · have _ : HasLiftingProperty p₁ p := h p₁ fun ⟨⟩ => ⟨0, rfl⟩
      refine (injective_iff_map_eq_zero p.hom).mpr fun x hx => ?_
      have sq : CommSq (ModuleCat.ofHom (LinearMap.toSpanSingleton K X x)) p₁ p
          (ModuleCat.ofHom 0) :=
        ⟨ModuleCat.hom_ext (LinearMap.ext fun r => by
          change p.hom (r • x) = 0; rw [map_smul, hx, smul_zero])⟩
      have h1 := ConcreteCategory.congr_hom sq.fac_left (1 : K)
      change sq.lift.hom 0 = (1 : K) • x at h1
      rw [map_zero, one_smul] at h1; exact h1.symm
    · refine ⟨fun {u v} sq => ⟨⟨?_⟩⟩⟩
      have hsurj : Function.Surjective e.hom := he
      have hinj' : Function.Injective p.hom := hinj
      let lfn : B → X := fun b => u.hom (hsurj b).choose
      have hl : ∀ b : B, p.hom (lfn b) = v.hom b := fun b => by
        have hw : p.hom (u.hom (hsurj b).choose) = v.hom (e.hom (hsurj b).choose) :=
          ConcreteCategory.congr_hom sq.w (hsurj b).choose
        change p.hom (u.hom (hsurj b).choose) = v.hom b
        rw [hw, (hsurj b).choose_spec]
      let lhom : B →ₗ[K] X :=
        { toFun := lfn
          map_add' := fun b₁ b₂ => hinj' (by rw [hl, map_add, map_add, hl, hl])
          map_smul' := fun r b => hinj' (by
            change p.hom (lfn (r • b)) = p.hom (r • lfn b)
            rw [hl, map_smul, map_smul, hl]) }
      exact
        { l := ModuleCat.ofHom lhom
          fac_left := ModuleCat.hom_ext (LinearMap.ext fun a => hinj' (by
            have hw : p.hom (u.hom a) = v.hom (e.hom a) := ConcreteCategory.congr_hom sq.w a
            change p.hom (lfn (e.hom a)) = p.hom (u.hom a); rw [hl, hw]))
          fac_right := by ext b; exact hl b }
  · right; left
    have hL : L = setInj.inverseImage (forget (ModuleCat.{0} K)) := by
      ext A B f
      exact ⟨fun hf => Classical.byContradiction fun hni => hp (hL_of_not_inj f hf hni),
        fun hinj => hL_decomp f (Or.inl hinj) (Or.inr hi)⟩
    refine ⟨hL, hR_of_L _ _ hL fun {X Y} p => ⟨fun h y => ?_, fun hsurj A B e he => ?_⟩⟩
    · have _ : HasLiftingProperty i₁ p := h i₁ fun a b _ => Subsingleton.elim a b
      have sq : CommSq (ModuleCat.ofHom 0) i₁ p
          (ModuleCat.ofHom (LinearMap.toSpanSingleton K Y y)) :=
        ⟨ModuleCat.hom_ext (LinearMap.ext fun _ => by change p.hom 0 = (0 : K) • y; simp)⟩
      have h1 : p.hom (sq.lift.hom 1) = (1 : K) • y :=
        ConcreteCategory.congr_hom sq.fac_right (1 : K)
      exact ⟨sq.lift.hom 1, by rwa [one_smul] at h1⟩
    · refine ⟨fun {u v} sq => ⟨⟨?_⟩⟩⟩
      have hinj' : Function.Injective e.hom := he
      have hsurj' : Function.Surjective p.hom := hsurj
      let Rng : Submodule K B := LinearMap.range e.hom
      let C : Submodule K B := Rng.exists_isCompl.choose
      have hRC : IsCompl Rng C := Rng.exists_isCompl.choose_spec
      let eER : A ≃ₗ[K] Rng := LinearEquiv.ofBijective (LinearMap.rangeRestrict e.hom)
        ⟨fun a₁ a₂ h => hinj' (congrArg Subtype.val h), LinearMap.surjective_rangeRestrict e.hom⟩
      let gR : Rng →ₗ[K] X := u.hom.comp eER.symm.toLinearMap
      let bC := Module.Basis.ofVectorSpace K C
      let gC : C →ₗ[K] X := bC.constr K fun idx => (hsurj' (v.hom (bC idx).1)).choose
      let eB : (Rng × C) ≃ₗ[K] B := Rng.prodEquivOfIsCompl C hRC
      let lhom : B →ₗ[K] X := (gR.coprod gC).comp eB.symm.toLinearMap
      have hgR : ∀ a : A, lhom (e.hom a) = u.hom a := by
        intro a
        have heB : eB.symm (e.hom a) = (⟨e.hom a, ⟨a, rfl⟩⟩, 0) :=
          eB.injective (by rw [eB.apply_symm_apply]; change e.hom a = e.hom a + 0; simp)
        have heER : eER.symm ⟨e.hom a, ⟨a, rfl⟩⟩ = a :=
          eER.injective (eER.apply_symm_apply _)
        simp [lhom, heB, gR, heER]
      have hgC : ∀ c : C, p.hom (gC c) = v.hom c.1 := by
        have heq : p.hom.comp gC = v.hom.comp C.subtype := bC.ext fun idx => by
          change p.hom (gC (bC idx)) = v.hom (bC idx).1
          simp only [gC, Module.Basis.constr_basis]
          exact (hsurj' (v.hom (bC idx).1)).choose_spec
        exact fun c => LinearMap.congr_fun heq c
      exact
        { l := ModuleCat.ofHom lhom
          fac_left := by ext a; exact hgR a
          fac_right := by
            ext b
            rcases h : eB.symm b with ⟨⟨_, a, rfl⟩, c⟩
            have hb : b = e.hom a + c.1 := by
              have h1 : eB (eB.symm b) = eB (⟨e.hom a, ⟨a, rfl⟩⟩, c) := congrArg eB h
              rw [eB.apply_symm_apply] at h1; exact h1
            change p.hom (lhom b) = v.hom b
            rw [hb, map_add, map_add, map_add, hgR a]
            have hw : p.hom (u.hom a) = v.hom (e.hom a) :=
              ConcreteCategory.congr_hom sq.w a
            have hlc : lhom c.1 = gC c := by
              have heBc : eB.symm c.1 = (0, c) :=
                eB.injective (by rw [eB.apply_symm_apply]; change c.1 = 0 + c.1; simp)
              simp [lhom, heBc]
            rw [hw, hlc, hgC c] }
  · left
    have hL : L = MorphismProperty.isomorphisms (ModuleCat.{0} K) := by
      ext A B f; rw [hiso_iff]
      exact ⟨fun hf =>
        ⟨Classical.byContradiction fun hni => hp (hL_of_not_inj f hf hni),
         Classical.byContradiction fun hns => hi (hL_of_not_surj f hf hns)⟩,
        fun ⟨h1, h2⟩ => hL_decomp f (Or.inl h1) (Or.inl h2)⟩
    refine ⟨hL, hR_of_L _ ⊤ hL fun {X Y} p => ⟨fun _ => trivial,
      fun _ _ _ i hiso => by have _ : IsIso i := hiso; exact inferInstance⟩⟩

private theorem moduleCat_uninteresting (K : Type) [Field K] :
    OMA.S_mo_264009.IsUninteresting (ModuleCat.{0} K) (forget (ModuleCat.{0} K)) := by
  intro mc
  let _ : ModelCategory (ModuleCat.{0} K) := mc
  let W := weakEquivalences (ModuleCat.{0} K)
  let C := cofibrations (ModuleCat.{0} K)
  let F := fibrations (ModuleCat.{0} K)
  let U := forget (ModuleCat.{0} K)
  let IsoM := MorphismProperty.isomorphisms (ModuleCat.{0} K)
  let InjM := setInj.inverseImage U
  let SurjM := setSurj.inverseImage U
  have hW_iff : ∀ ⦃X Y : ModuleCat.{0} K⦄ (f : X ⟶ Y),
      W f ↔ ∃ (Z : ModuleCat.{0} K) (i : X ⟶ Z) (p : Z ⟶ Y),
        (C ⊓ W) i ∧ (F ⊓ W) p ∧ i ≫ p = f := by
    intro X Y f; constructor
    · intro hf
      let d := MorphismProperty.factorizationData (trivialCofibrations (ModuleCat.{0} K)) F f
      have hpw : W d.p := MorphismProperty.of_precomp W d.i d.p d.hi.2 (d.fac.symm ▸ hf)
      exact ⟨d.Z, d.i, d.p, d.hi, ⟨d.hp, hpw⟩, d.fac⟩
    · rintro ⟨Z, i, p, hi, hp, rfl⟩
      exact MorphismProperty.comp_mem W i p hi.2 hp.2
  have hnot_surj : W ≠ SurjM := by
    intro hW
    let Z : ModuleCat.{0} K := ModuleCat.of K PUnit.{1}
    let K1 : ModuleCat.{0} K := ModuleCat.of K K
    let i : Z ⟶ K1 := ModuleCat.ofHom 0
    let p : K1 ⟶ Z := ModuleCat.ofHom 0
    have hp : W p := hW.symm ▸ (fun ⟨⟩ => ⟨0, rfl⟩ : SurjM p)
    have hcomp : W (i ≫ p) := hW.symm ▸ (fun ⟨⟩ => ⟨(), rfl⟩ : SurjM (i ≫ p))
    have hi : SurjM i := hW ▸ MorphismProperty.of_postcomp W i p hp hcomp
    rcases hi (1 : K) with ⟨⟨⟩, h01⟩
    exact zero_ne_one (α := K) h01
  have hnot_inj : W ≠ InjM := by
    intro hW
    let K1 : ModuleCat.{0} K := ModuleCat.of K K
    let K2 : ModuleCat.{0} K := ModuleCat.of K (K × K)
    let i : K1 ⟶ K2 := ModuleCat.ofHom (LinearMap.inl K K K)
    let p : K2 ⟶ K1 := ModuleCat.ofHom (LinearMap.fst K K K)
    have hi : W i := hW.symm ▸ (fun a b h => congrArg Prod.fst h : InjM i)
    have hcomp : W (i ≫ p) := hW.symm ▸ (fun a b h => h : InjM (i ≫ p))
    have hp : InjM p := hW ▸ MorphismProperty.of_precomp W i p hi hcomp
    have h01 : ((0 : K), (1 : K)) = (0, 0) := hp (rfl : (0 : K) = 0)
    exact one_ne_zero (α := K) (congrArg Prod.snd h01)
  have hW_eq_of : ∀ (P : MorphismProperty (ModuleCat.{0} K)),
      (∀ ⦃X Y : ModuleCat.{0} K⦄ (f : X ⟶ Y),
        (∃ (Z : ModuleCat.{0} K) (i : X ⟶ Z) (p : Z ⟶ Y),
          (C ⊓ W) i ∧ (F ⊓ W) p ∧ i ≫ p = f) ↔ P f) → W = P := by
    intro P hP; ext X Y f; rw [hW_iff, hP]
  have hiso_eq : IsoM = (MorphismProperty.isomorphisms Type).inverseImage U := by
    ext A B f; constructor
    · intro hf; have _ : IsIso f := hf; change IsIso (U.map f); exact inferInstance
    · intro hf
      have _ : IsIso (U.map f) := hf
      have hbij : Function.Bijective f.hom :=
        (isIso_iff_bijective (U.map f)).mp hf
      exact ⟨(LinearEquiv.ofBijective f.hom hbij).toModuleIso.inv,
        by ext x; exact (LinearEquiv.ofBijective f.hom hbij).left_inv x,
        by ext y; exact (LinearEquiv.ofBijective f.hom hbij).right_inv y⟩
  have h1 := mod_wfs_classify K (trivialCofibrations (ModuleCat.{0} K)) F
  have h2 := mod_wfs_classify K C (trivialFibrations (ModuleCat.{0} K))
  change (C ⊓ W = IsoM ∧ F = ⊤) ∨ (C ⊓ W = InjM ∧ F = SurjM) ∨
    (C ⊓ W = SurjM ∧ F = InjM) ∨ (C ⊓ W = ⊤ ∧ F = IsoM) at h1
  change (C = IsoM ∧ F ⊓ W = ⊤) ∨ (C = InjM ∧ F ⊓ W = SurjM) ∨
    (C = SurjM ∧ F ⊓ W = InjM) ∨ (C = ⊤ ∧ F ⊓ W = IsoM) at h2
  have hnot_inj_le_surj : ¬ (InjM ≤ SurjM) := by
    intro hle
    let f : ModuleCat.of K PUnit.{1} ⟶ ModuleCat.of K K := ModuleCat.ofHom 0
    rcases hle f (fun a b _ => Subsingleton.elim a b) (1 : K) with ⟨⟨⟩, h01⟩
    exact zero_ne_one (α := K) h01
  have hnot_surj_le_inj : ¬ (SurjM ≤ InjM) := by
    intro hle
    let f : ModuleCat.of K K ⟶ ModuleCat.of K PUnit.{1} := ModuleCat.ofHom 0
    exact one_ne_zero (α := K) (hle f (fun ⟨⟩ => ⟨0, rfl⟩) (rfl : f.hom 1 = f.hom 0))
  have hnot_top_le_inj : ¬ ((⊤ : MorphismProperty (ModuleCat.{0} K)) ≤ InjM) :=
    fun hle => hnot_surj_le_inj fun _ _ f _ => hle f trivial
  have hnot_top_le_surj : ¬ ((⊤ : MorphismProperty (ModuleCat.{0} K)) ≤ SurjM) :=
    fun hle => hnot_inj_le_surj fun _ _ f _ => hle f trivial
  have hnot_inj_le_iso : ¬ (InjM ≤ IsoM) :=
    fun hle => hnot_inj_le_surj fun _ _ f hf => by
      have _ : IsIso f := hle f hf; exact (asIso f).toLinearEquiv.surjective
  have hnot_surj_le_iso : ¬ (SurjM ≤ IsoM) :=
    fun hle => hnot_surj_le_inj fun _ _ f hf => by
      have _ : IsIso f := hle f hf; exact (asIso f).toLinearEquiv.injective
  have hnot_top_le_iso : ¬ ((⊤ : MorphismProperty (ModuleCat.{0} K)) ≤ IsoM) :=
    fun hle => hnot_inj_le_iso fun _ _ f _ => hle f trivial
  have hleC : C ⊓ W ≤ C := fun _ _ _ h => h.1
  have hleF : F ⊓ W ≤ F := fun _ _ _ h => h.1
  have hW_of_isoL : ∀ (P : MorphismProperty (ModuleCat.{0} K)),
      C ⊓ W = IsoM → F ⊓ W = P →
      (∀ ⦃A B D : ModuleCat.{0} K⦄ (i : A ⟶ B) (p : B ⟶ D), IsoM i → P p → P (i ≫ p)) →
      W = P := fun P hci hfi hcl => hW_eq_of P fun _ _ f =>
    ⟨fun ⟨_, i, p, hi, hp, hfp⟩ => hfp ▸ hcl i p (hci ▸ hi) (hfi ▸ hp),
     fun hf => ⟨_, 𝟙 _, f, hci.symm ▸ MorphismProperty.isomorphisms.infer_property (𝟙 _),
       hfi.symm ▸ hf, Category.id_comp f⟩⟩
  have hW_of_isoR : ∀ (P : MorphismProperty (ModuleCat.{0} K)),
      C ⊓ W = P → F ⊓ W = IsoM →
      (∀ ⦃A B D : ModuleCat.{0} K⦄ (i : A ⟶ B) (p : B ⟶ D), P i → IsoM p → P (i ≫ p)) →
      W = P := fun P hci hfi hcl => hW_eq_of P fun _ _ f =>
    ⟨fun ⟨_, i, p, hi, hp, hfp⟩ => hfp ▸ hcl i p (hci ▸ hi) (hfi ▸ hp),
     fun hf => ⟨_, f, 𝟙 _, hci.symm ▸ hf,
       hfi.symm ▸ MorphismProperty.isomorphisms.infer_property (𝟙 _), Category.comp_id f⟩⟩
  change ∃ ms : ModelCategory Type,
    W = (@weakEquivalences Type _ ms.categoryWithWeakEquivalences).inverseImage U ∧
    F = (@fibrations Type _ ms.categoryWithFibrations).inverseImage U
  rcases h1 with ⟨hcw, hF⟩ | ⟨hcw, hF⟩ | ⟨hcw, hF⟩ | ⟨hcw, hF⟩ <;>
    rcases h2 with ⟨hC, hfw⟩ | ⟨hC, hfw⟩ | ⟨hC, hfw⟩ | ⟨hC, hfw⟩
  · rcases set_top_iso_all_mc with ⟨ms, hw, hf⟩
    exact ⟨ms, by rw [hW_of_isoL ⊤ hcw hfw fun _ _ _ _ _ _ _ => trivial, hw]; rfl,
      by rw [hF, hf]; rfl⟩
  · exfalso; refine hnot_surj (hW_of_isoL SurjM hcw hfw fun _ _ _ i p hi hp => ?_)
    have _ : IsIso i := hi; exact hp.comp (asIso i).toLinearEquiv.surjective
  · exfalso; refine hnot_inj (hW_of_isoL InjM hcw hfw fun _ _ _ i p hi hp => ?_)
    have _ : IsIso i := hi; exact hp.comp (asIso i).toLinearEquiv.injective
  · rcases set_iso_all_mc with ⟨ms, hw, hf⟩
    refine ⟨ms, ?_, by rw [hF, hf]; rfl⟩
    rw [hW_of_isoL IsoM hcw hfw fun _ _ _ i p hi hp => by
      have _ : IsIso i := hi; have _ : IsIso p := hp; exact inferInstance, hw, hiso_eq]
  · exfalso; exact hnot_inj_le_iso (hcw ▸ hC ▸ hleC)
  · rcases set_top_inj_surj_mc with ⟨ms, hw, hf⟩
    refine ⟨ms, ?_, by rw [hF, hf]⟩
    rw [hw]; ext X Y f; refine ⟨fun _ => trivial, fun _ => ?_⟩
    rw [hW_iff]
    let E := ModuleCat.of K (X × Y)
    refine ⟨E, ModuleCat.ofHom (LinearMap.inl K X Y),
      ModuleCat.ofHom (f.hom.coprod LinearMap.id),
      hcw.symm ▸ (fun a b h => congrArg Prod.fst h : InjM _),
      hfw.symm ▸ (fun y => ⟨(0, y), by change f.hom 0 + y = y; simp⟩ : SurjM _),
      by ext x; change f.hom x + 0 = f.hom x; simp⟩
  · exfalso; exact hnot_inj_le_surj (hcw ▸ hC ▸ hleC)
  · exfalso; refine hnot_inj (hW_of_isoR InjM hcw hfw fun _ _ _ i p hi hp => ?_)
    have _ : IsIso p := hp; exact (asIso p).toLinearEquiv.injective.comp hi
  · exfalso; exact hnot_surj_le_iso (hcw ▸ hC ▸ hleC)
  · exfalso; exact hnot_surj_le_inj (hcw ▸ hC ▸ hleC)
  · rcases set_top_surj_inj_mc with ⟨ms, hw, hf⟩
    refine ⟨ms, ?_, by rw [hF, hf]⟩
    rw [hw]; ext X Y f; refine ⟨fun _ => trivial, fun _ => ?_⟩
    rw [hW_iff]
    let E := ModuleCat.of K (LinearMap.range f.hom)
    refine ⟨E, ModuleCat.ofHom (LinearMap.rangeRestrict f.hom),
      ModuleCat.ofHom (LinearMap.range f.hom).subtype,
      hcw.symm ▸ (LinearMap.surjective_rangeRestrict f.hom :
        SurjM (ModuleCat.ofHom (LinearMap.rangeRestrict f.hom))),
      hfw.symm ▸ (Subtype.val_injective :
        InjM (ModuleCat.ofHom (LinearMap.range f.hom).subtype)),
      by ext x; rfl⟩
  · exfalso; refine hnot_surj (hW_of_isoR SurjM hcw hfw fun _ _ _ i p hi hp => ?_)
    have _ : IsIso p := hp; exact (asIso p).toLinearEquiv.surjective.comp hi
  · exfalso; exact hnot_top_le_iso (hcw ▸ hC ▸ hleC)
  · exfalso; exact hnot_top_le_inj (hcw ▸ hC ▸ hleC)
  · exfalso; exact hnot_top_le_surj (hcw ▸ hC ▸ hleC)
  · let _ := hleF; let _ := hnot_top_le_inj; let _ := hnot_top_le_surj
    rcases set_top_all_iso_mc with ⟨ms, hw, hf⟩
    refine ⟨ms, ?_, by rw [hF, hf, hiso_eq]⟩
    rw [hW_of_isoR ⊤ hcw hfw fun _ _ _ _ _ _ _ => trivial, hw]; rfl

/-! ## Part 4: `PartOrd.{0}` is interesting (lower-set order-embedding model structure) -/

private theorem partOrd_hasFiniteLimits : HasFiniteLimits PartOrd.{0} := by
  have _ : ∀ Y : PartOrd.{0}, Unique (Y ⟶ PartOrd.of PUnit.{1}) := fun _ =>
    { default := PartOrd.ofHom ⟨fun _ => (), fun _ _ _ => le_rfl⟩
      uniq := fun _ => by ext _ }
  have _ : HasTerminal PartOrd.{0} := hasTerminal_of_unique (PartOrd.of PUnit.{1})
  have _ : ∀ {X Y : PartOrd.{0}}, HasLimit (pair X Y) := fun {X Y} =>
    ⟨⟨BinaryFan.mk (P := PartOrd.of (X × Y))
        (PartOrd.ofHom ⟨Prod.fst, fun _ _ h => h.1⟩)
        (PartOrd.ofHom ⟨Prod.snd, fun _ _ h => h.2⟩),
      BinaryFan.isLimitMk
        (fun s => PartOrd.ofHom ⟨fun z => ((s.π.app ⟨.left⟩).hom z, (s.π.app ⟨.right⟩).hom z),
          fun _ _ h => ⟨(s.π.app ⟨.left⟩).hom.monotone h, (s.π.app ⟨.right⟩).hom.monotone h⟩⟩)
        (fun _ => by ext _; rfl) (fun _ => by ext _; rfl)
        (fun s m h1 h2 => PartOrd.hom_ext (OrderHom.ext _ _ (funext fun z =>
          Prod.ext (ConcreteCategory.congr_hom h1 z : (m.hom z).1 = (s.π.app ⟨.left⟩).hom z)
            (ConcreteCategory.congr_hom h2 z : (m.hom z).2 = (s.π.app ⟨.right⟩).hom z))))⟩⟩
  have _ : HasBinaryProducts PartOrd.{0} := hasBinaryProducts_of_hasLimit_pair _
  have _ : ∀ {X Y : PartOrd.{0}} (f g : X ⟶ Y), HasLimit (parallelPair f g) :=
      fun {X Y} f g => by
    let E := PartOrd.of {x : X // f.hom x = g.hom x}
    let ι : E ⟶ X := PartOrd.ofHom ⟨Subtype.val, fun _ _ h => h⟩
    exact ⟨⟨Fork.ofι ι (by ext z; exact z.2),
      Fork.IsLimit.mk _
        (fun s => PartOrd.ofHom ⟨fun z => ⟨s.ι.hom z, ConcreteCategory.congr_hom s.condition z⟩,
          fun _ _ h => s.ι.hom.monotone h⟩)
        (fun _ => by ext _; rfl)
        (fun _ _ hm => by ext z; exact Subtype.ext (ConcreteCategory.congr_hom hm z))⟩⟩
  have _ : HasEqualizers PartOrd.{0} := hasEqualizers_of_hasLimit_parallelPair _
  have _ : HasFiniteProducts PartOrd.{0} := hasFiniteProducts_of_has_binary_and_terminal
  exact hasFiniteLimits_of_hasEqualizers_and_finite_products

private inductive CoeqLE {X Y : PartOrd.{0}} (f g : X ⟶ Y) : Y → Y → Prop
  | base {a b : Y} : a ≤ b → CoeqLE f g a b
  | fwd (x : X) : CoeqLE f g (f.hom x) (g.hom x)
  | bwd (x : X) : CoeqLE f g (g.hom x) (f.hom x)
  | trans {a b c : Y} : CoeqLE f g a b → CoeqLE f g b c → CoeqLE f g a c

private theorem partOrd_hasFiniteColimits : HasFiniteColimits PartOrd.{0} := by
  have _ : ∀ Y : PartOrd.{0}, Unique (PartOrd.of PEmpty.{1} ⟶ Y) := fun _ =>
    { default := PartOrd.ofHom ⟨PEmpty.elim, fun a => a.elim⟩
      uniq := fun _ => by ext a; exact a.elim }
  have _ : HasInitial PartOrd.{0} := hasInitial_of_unique (PartOrd.of PEmpty.{1})
  have _ : ∀ {X Y : PartOrd.{0}}, HasColimit (pair X Y) := fun {X Y} => by
    let po : PartialOrder (X ⊕ Y) :=
      { le := Sum.LiftRel (· ≤ ·) (· ≤ ·)
        lt := fun a b => Sum.LiftRel (· ≤ ·) (· ≤ ·) a b ∧ ¬ Sum.LiftRel (· ≤ ·) (· ≤ ·) b a
        lt_iff_le_not_ge := fun _ _ => Iff.rfl
        le_refl := fun z => by cases z with
          | inl x => exact Sum.LiftRel.inl le_rfl
          | inr y => exact Sum.LiftRel.inr le_rfl
        le_trans := fun _ _ _ h1 h2 => by
          cases h1 with
          | inl h1 => cases h2 with | inl h2 => exact Sum.LiftRel.inl (le_trans h1 h2)
          | inr h1 => cases h2 with | inr h2 => exact Sum.LiftRel.inr (le_trans h1 h2)
        le_antisymm := fun _ _ h1 h2 => by
          cases h1 with
          | inl h1 => cases h2 with | inl h2 => exact congrArg Sum.inl (le_antisymm h1 h2)
          | inr h1 => cases h2 with | inr h2 => exact congrArg Sum.inr (le_antisymm h1 h2) }
    let S : PartOrd.{0} := @PartOrd.of (X ⊕ Y) po
    exact ⟨⟨BinaryCofan.mk
        (P := S)
        (PartOrd.ofHom (@OrderHom.mk X S _ _ Sum.inl fun _ _ h => Sum.LiftRel.inl h))
        (PartOrd.ofHom (@OrderHom.mk Y S _ _ Sum.inr fun _ _ h => Sum.LiftRel.inr h)),
      BinaryCofan.isColimitMk
        (fun s => PartOrd.ofHom (@OrderHom.mk S s.pt _ _
          (Sum.elim (s.ι.app ⟨.left⟩).hom (s.ι.app ⟨.right⟩).hom)
          (fun _ _ h => by cases h with
            | inl h => exact (s.ι.app ⟨.left⟩).hom.monotone h
            | inr h => exact (s.ι.app ⟨.right⟩).hom.monotone h)))
        (fun _ => rfl) (fun _ => rfl)
        (fun _ _ h1 h2 => PartOrd.hom_ext (DFunLike.ext _ _ fun z => by
          cases z with
          | inl x => exact ConcreteCategory.congr_hom h1 x
          | inr y => exact ConcreteCategory.congr_hom h2 y))⟩⟩
  have _ : HasBinaryCoproducts PartOrd.{0} := hasBinaryCoproducts_of_hasColimit_pair _
  have _ : ∀ {X Y : PartOrd.{0}} (f g : X ⟶ Y), HasColimit (parallelPair f g) :=
      fun {X Y} f g => by
    let rel : Y → Y → Prop := fun a b => CoeqLE f g a b ∧ CoeqLE f g b a
    let qle : Quot rel → Quot rel → Prop := fun q1 q2 =>
      Quot.lift (fun a : Y => Quot.lift (fun b : Y => CoeqLE f g a b)
        (fun _ _ hb => propext ⟨fun h => CoeqLE.trans h hb.1, fun h => CoeqLE.trans h hb.2⟩) q2)
        (fun _ _ ha => by
          rcases Quot.exists_rep q2 with ⟨_, rfl⟩
          exact propext ⟨fun h => CoeqLE.trans ha.2 h, fun h => CoeqLE.trans ha.1 h⟩) q1
    let poQ : PartialOrder (Quot rel) :=
      { le := qle
        lt := fun q1 q2 => qle q1 q2 ∧ ¬ qle q2 q1
        lt_iff_le_not_ge := fun _ _ => Iff.rfl
        le_refl := fun q => by
          rcases Quot.exists_rep q with ⟨_, rfl⟩; exact CoeqLE.base le_rfl
        le_trans := fun q1 q2 q3 h1 h2 => by
          rcases Quot.exists_rep q1 with ⟨_, rfl⟩
          rcases Quot.exists_rep q2 with ⟨_, rfl⟩
          rcases Quot.exists_rep q3 with ⟨_, rfl⟩
          exact CoeqLE.trans h1 h2
        le_antisymm := fun q1 q2 h1 h2 => by
          rcases Quot.exists_rep q1 with ⟨_, rfl⟩
          rcases Quot.exists_rep q2 with ⟨_, rfl⟩
          exact Quot.sound ⟨h1, h2⟩ }
    let Q : PartOrd.{0} := @PartOrd.of (Quot rel) poQ
    let π : Y ⟶ Q := PartOrd.ofHom
      (@OrderHom.mk Y Q _ _ (Quot.mk rel) fun _ _ h => CoeqLE.base h)
    have hcond : f ≫ π = g ≫ π := by
      ext x; exact Quot.sound ⟨CoeqLE.fwd x, CoeqLE.bwd x⟩
    have hle : ∀ (s : Cofork f g) {a b : Y}, CoeqLE f g a b → s.π.hom a ≤ s.π.hom b := by
      intro s a b h; induction h with
      | base h => exact s.π.hom.monotone h
      | fwd x => exact le_of_eq (ConcreteCategory.congr_hom s.condition x)
      | bwd x => exact le_of_eq (ConcreteCategory.congr_hom s.condition x).symm
      | trans _ _ ih1 ih2 => exact le_trans ih1 ih2
    refine ⟨⟨Cofork.ofπ π hcond, Cofork.IsColimit.mk _
      (fun s => PartOrd.ofHom (@OrderHom.mk Q s.pt _ _
        (Quot.lift s.π.hom fun _ _ h => le_antisymm (hle s h.1) (hle s h.2))
        (fun q1 q2 h => by
          rcases Quot.exists_rep q1 with ⟨_, rfl⟩
          rcases Quot.exists_rep q2 with ⟨_, rfl⟩
          exact hle s h)))
      (fun _ => by ext _; rfl) ?_⟩⟩
    · intro _ _ hm
      ext q; rcases Quot.exists_rep q with ⟨y, rfl⟩
      exact ConcreteCategory.congr_hom hm y
  have _ : HasCoequalizers PartOrd.{0} := hasCoequalizers_of_hasColimit_parallelPair _
  have _ : HasFiniteCoproducts PartOrd.{0} := hasFiniteCoproducts_of_has_binary_and_initial
  exact hasFiniteColimits_of_hasCoequalizers_and_finite_coproducts

private def posL : MorphismProperty PartOrd.{0} :=
  fun _ _ f => ∀ b, ∃ a, b ≤ f.hom a

private def posR : MorphismProperty PartOrd.{0} :=
  fun _ _ f => (∀ x₁ x₂, f.hom x₁ ≤ f.hom x₂ ↔ x₁ ≤ x₂) ∧
    (∀ y₁ y₂, y₁ ≤ y₂ → y₂ ∈ Set.range f.hom → y₁ ∈ Set.range f.hom)

private theorem pos_lift ⦃A B X Y : PartOrd.{0}⦄ (i : A ⟶ B) (p : X ⟶ Y)
    (hi : posL i) (hp : posR p) : HasLiftingProperty i p := by
  refine ⟨fun {u v} sq => ⟨⟨?_⟩⟩⟩
  have hinj : Function.Injective p.hom := fun x₁ x₂ h =>
    le_antisymm ((hp.1 x₁ x₂).mp (le_of_eq h)) ((hp.1 x₂ x₁).mp (le_of_eq h.symm))
  have hmem : ∀ b : B, ∃ x : X, p.hom x = v.hom b := fun b => by
    rcases hi b with ⟨a, hba⟩
    exact hp.2 (v.hom b) (v.hom (i.hom a)) (v.hom.monotone hba)
      ⟨u.hom a, ConcreteCategory.congr_hom sq.w a⟩
  let lfn : B → X := fun b => (hmem b).choose
  have hl : ∀ b : B, p.hom (lfn b) = v.hom b := fun b => (hmem b).choose_spec
  exact
    { l := PartOrd.ofHom ⟨lfn, fun b₁ b₂ h =>
        (hp.1 _ _).mp (by rw [hl, hl]; exact v.hom.monotone h)⟩
      fac_left := by
        ext a; apply hinj
        change p.hom (lfn (i.hom a)) = p.hom (u.hom a)
        rw [hl]; exact (ConcreteCategory.congr_hom sq.w a).symm
      fac_right := by ext b; exact hl b }

private theorem pos_fac ⦃X Y : PartOrd.{0}⦄ (f : X ⟶ Y) :
    ∃ (Z : PartOrd.{0}) (i : X ⟶ Z) (p : Z ⟶ Y), posL i ∧ posR p ∧ i ≫ p = f := by
  let Z := PartOrd.of {y : Y // ∃ x : X, y ≤ f.hom x}
  let i : X ⟶ Z := PartOrd.ofHom ⟨fun x => ⟨f.hom x, x, le_rfl⟩, fun _ _ h => f.hom.monotone h⟩
  let p : Z ⟶ Y := PartOrd.ofHom ⟨Subtype.val, fun _ _ h => h⟩
  refine ⟨Z, i, p, fun ⟨_, x, h⟩ => ⟨x, h⟩, ⟨fun _ _ => Iff.rfl, ?_⟩, by ext x; rfl⟩
  rintro y₁ y₂ hle ⟨⟨_, x, hx⟩, rfl⟩
  exact ⟨⟨y₁, x, le_trans hle hx⟩, rfl⟩

private theorem pos_retract : posL.IsStableUnderRetracts ∧ posR.IsStableUnderRetracts := by
  refine ⟨⟨fun {A B A' B' f g} h hg b => ?_⟩, ⟨fun {X Y X' Y' f g} h hg => ?_⟩⟩
  · have hrr : ∀ y : B, h.r.right.hom (h.i.right.hom y) = y := fun y =>
      ConcreteCategory.congr_hom (congrArg CommaMorphism.right h.retract) y
    rcases hg (h.i.right.hom b) with ⟨a', ha'⟩
    refine ⟨h.r.left.hom a', ?_⟩
    calc b = h.r.right.hom (h.i.right.hom b) := (hrr b).symm
      _ ≤ h.r.right.hom (g.hom a') := h.r.right.hom.monotone ha'
      _ = f.hom (h.r.left.hom a') := (ConcreteCategory.congr_hom (Arrow.w h.r) a').symm
  · have hrl : ∀ x : X, h.r.left.hom (h.i.left.hom x) = x := fun x =>
      ConcreteCategory.congr_hom (congrArg CommaMorphism.left h.retract) x
    have hrr : ∀ y : Y, h.r.right.hom (h.i.right.hom y) = y := fun y =>
      ConcreteCategory.congr_hom (congrArg CommaMorphism.right h.retract) y
    refine ⟨fun x₁ x₂ => ⟨fun hle => ?_, fun hle => f.hom.monotone hle⟩, ?_⟩
    · have hg_le : g.hom (h.i.left.hom x₁) ≤ g.hom (h.i.left.hom x₂) := by
        have hw1 : g.hom (h.i.left.hom x₁) = h.i.right.hom (f.hom x₁) :=
          ConcreteCategory.congr_hom (Arrow.w h.i) x₁
        have hw2 : g.hom (h.i.left.hom x₂) = h.i.right.hom (f.hom x₂) :=
          ConcreteCategory.congr_hom (Arrow.w h.i) x₂
        rw [hw1, hw2]
        exact h.i.right.hom.monotone hle
      rw [← hrl x₁, ← hrl x₂]
      exact h.r.left.hom.monotone ((hg.1 _ _).mp hg_le)
    · rintro y₁ y₂ hle ⟨x, rfl⟩
      have hmem : h.i.right.hom y₁ ∈ Set.range g.hom :=
        hg.2 _ _ (h.i.right.hom.monotone hle)
          ⟨h.i.left.hom x, ConcreteCategory.congr_hom (Arrow.w h.i) x⟩
      rcases hmem with ⟨x', hx'⟩
      refine ⟨h.r.left.hom x', ?_⟩
      have hwr : f.hom (h.r.left.hom x') = h.r.right.hom (g.hom x') :=
        ConcreteCategory.congr_hom (Arrow.w h.r) x'
      rw [hwr]
      change h.r.right.hom (g.hom x') = y₁
      rw [hx', hrr]

private theorem partOrd_interesting :
    OMA.S_mo_264009.IsInteresting PartOrd.{0} (forget PartOrd.{0}) := by
  have _ : HasFiniteLimits PartOrd.{0} := partOrd_hasFiniteLimits
  have _ : HasFiniteColimits PartOrd.{0} := partOrd_hasFiniteColimits
  rcases exists_maximalModelCategory PartOrd.{0} posL posR pos_lift pos_fac
    pos_retract.1 pos_retract.2 with ⟨mc, _, hmcF⟩
  intro hunint
  let I := PartOrd.of PUnit.{1}
  let B := PartOrd.of Bool
  let f₁ : I ⟶ B := PartOrd.ofHom ⟨fun _ => false, fun _ _ _ => le_rfl⟩
  let f₂ : I ⟶ B := PartOrd.ofHom ⟨fun _ => true, fun _ _ _ => le_rfl⟩
  have hf₁ : posR f₁ :=
    ⟨fun _ _ => ⟨fun _ => le_rfl, fun _ => le_rfl⟩,
     fun y₁ y₂ hle ⟨⟨⟩, hy₂⟩ => by
       subst hy₂; cases y₁ with
       | false => exact ⟨(), rfl⟩
       | true => exact absurd hle (not_le_of_gt Bool.false_lt_true)⟩
  have hf₂ : ¬ posR f₂ := by
    rintro ⟨_, hlow⟩
    rcases hlow false true (Bool.false_le true) ⟨(), rfl⟩ with ⟨⟨⟩, h⟩
    cases h
  let eNot : Bool ≃ Bool :=
    { toFun := Bool.not, invFun := Bool.not, left_inv := Bool.not_not, right_inv := Bool.not_not }
  exact not_transferred_of_set_equiv (forget PartOrd.{0}) mc f₁ f₂ (Equiv.refl _) eNot
    (fun _ => rfl) (hmcF.symm ▸ hf₁) (hmcF.symm ▸ hf₂) (hunint mc)

end Mathoverflow264009

/-- Complete proof of the four-category model-structure classification for MathOverflow 264009:
`GrpCat.{0}`, `MonCat.{0}`, and `PartOrd.{0}` are interesting, while `ModuleCat.{0} K` is
uninteresting for every field `K`. -/
theorem OMA.solution : type_of% @OMA.S_mo_264009.main :=
  ⟨Mathoverflow264009.grpCat_interesting,
   Mathoverflow264009.monCat_interesting,
   Mathoverflow264009.moduleCat_uninteresting,
   Mathoverflow264009.partOrd_interesting⟩
