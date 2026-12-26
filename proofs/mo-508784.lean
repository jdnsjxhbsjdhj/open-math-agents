import OMAStatements.S_mo_508784
import Mathlib

open CategoryTheory CategoryTheory.Limits HomologicalComplex

private noncomputable def quotEquivOfEq {G : Type*} [AddCommGroup G]
    {H₁ H₂ : AddSubgroup G} (h : H₁ = H₂) : (G ⧸ H₁) ≃+ (G ⧸ H₂) :=
  AddEquiv.ofBijective
    (QuotientAddGroup.map H₁ H₂ (AddMonoidHom.id G) (by rw [h]; exact le_rfl))
    ⟨by
      intro a b hab
      rw [← sub_eq_zero] at hab ⊢
      rw [← map_sub] at hab
      induction he : a - b using QuotientAddGroup.induction_on with
      | H x =>
        rw [he] at hab
        change QuotientAddGroup.mk x = 0 at hab ⊢
        rw [QuotientAddGroup.eq_zero_iff] at hab ⊢
        rw [h]; exact hab,
     by
      intro y
      induction y using QuotientAddGroup.induction_on with
      | H x => exact ⟨QuotientAddGroup.mk x, rfl⟩⟩

private noncomputable def h0Equiv (C : CochainComplex AddCommGrpCat.{u} ℕ) :
    C.homology 0 ≃+ AddMonoidHom.ker (C.d 0 1).hom :=
  ((C.isoHomologyπ 0 0 (by simp) (by simp)).symm.trans
    ((C.cyclesIsoSc' 0 0 1 (by simp) (by simp)).trans
      (ShortComplex.abCyclesIso (C.sc' 0 0 1)))).addCommGroupIsoToAddEquiv

private noncomputable def hSuccEquiv (C : CochainComplex AddCommGrpCat.{u} ℕ) (k : ℕ) :
    C.homology (k + 1) ≃+
      (AddMonoidHom.ker (C.d (k + 1) (k + 2)).hom ⧸
        (C.d k (k + 1)).hom.range.comap (AddMonoidHom.ker (C.d (k + 1) (k + 2)).hom).subtype) :=
  let S : ShortComplex AddCommGrpCat.{u} := C.sc' k (k + 1) (k + 2)
  let hS : C.homology (k + 1) ≅ S.homology :=
    C.homologyIsoSc' k (k + 1) (k + 2) (by simp) (by simp)
  have hQ : (S.abToCycles.range : AddSubgroup (AddMonoidHom.ker S.g.hom)) =
      (C.d k (k + 1)).hom.range.comap (AddMonoidHom.ker (C.d (k + 1) (k + 2)).hom).subtype := by
    ext ⟨z, hz⟩
    constructor
    · rintro ⟨w, hw⟩; exact ⟨w, congrArg Subtype.val hw⟩
    · rintro ⟨w, hw⟩; exact ⟨w, Subtype.ext hw⟩
  ((hS.trans S.abHomologyIso).addCommGroupIsoToAddEquiv).trans (quotEquivOfEq hQ)

private lemma h0Equiv_naturality {C D : CochainComplex AddCommGrpCat.{u} ℕ} (φ : C ⟶ D)
    (z : C.homology 0) :
    (h0Equiv D (homologyMap φ 0 z)).1 = φ.f 0 (h0Equiv C z).1 := by
  let SC := C.sc' 0 0 1
  let SD := D.sc' 0 0 1
  let φS : SC ⟶ SD :=
    { τ₁ := φ.f 0, τ₂ := φ.f 0, τ₃ := φ.f 1,
      comm₁₂ := φ.comm 0 0, comm₂₃ := φ.comm 0 1 }
  let eC : C.homology 0 ≅ SC.cycles :=
    (C.isoHomologyπ 0 0 (by simp) (by simp)).symm.trans (C.cyclesIsoSc' 0 0 1 (by simp) (by simp))
  let eD : D.homology 0 ≅ SD.cycles :=
    (D.isoHomologyπ 0 0 (by simp) (by simp)).symm.trans (D.cyclesIsoSc' 0 0 1 (by simp) (by simp))
  have hcomm : homologyMap φ 0 ≫ eD.hom = eC.hom ≫ ShortComplex.cyclesMap φS := by
    rw [← cancel_mono SD.iCycles]
    rw [Category.assoc, Category.assoc, ShortComplex.cyclesMap_i]
    rw [← cancel_epi (C.homologyπ 0)]
    dsimp [eC, eD]
    rw [HomologicalComplex.homologyπ_naturality_assoc]
    simp only [Category.assoc, HomologicalComplex.isoHomologyπ_hom_inv_id_assoc]
    rw [HomologicalComplex.cyclesIsoSc'_hom_iCycles, HomologicalComplex.cyclesIsoSc'_hom_iCycles_assoc]
    exact HomologicalComplex.cyclesMap_i φ 0
  have hval : ∀ {K : CochainComplex AddCommGrpCat.{u} ℕ} (w : (K.sc' 0 0 1).cycles),
      ((ShortComplex.abCyclesIso (K.sc' 0 0 1)).hom w).1 = (K.sc' 0 0 1).iCycles w := fun {K} w => by
    have h1 := ConcreteCategory.congr_hom (ShortComplex.abCyclesIso (K.sc' 0 0 1)).hom_inv_id w
    have h2 := ShortComplex.abCyclesIso_inv_apply_iCycles (K.sc' 0 0 1)
      ((ShortComplex.abCyclesIso (K.sc' 0 0 1)).hom w)
    rw [← h2]
    exact congrArg (K.sc' 0 0 1).iCycles (by
      change ((ShortComplex.abCyclesIso (K.sc' 0 0 1)).hom ≫ (ShortComplex.abCyclesIso (K.sc' 0 0 1)).inv) w = w
      exact h1)
  change ((ShortComplex.abCyclesIso SD).hom (eD.hom (homologyMap φ 0 z))).1 =
    φ.f 0 ((ShortComplex.abCyclesIso SC).hom (eC.hom z)).1
  rw [hval, hval]
  have hfin := congrArg (fun m : C.homology 0 ⟶ SD.X₂ => m z) (congrArg (· ≫ SD.iCycles) hcomm)
  rw [Category.assoc, Category.assoc, ShortComplex.cyclesMap_i] at hfin
  exact hfin

private lemma hSuccEquiv_mk {C D : CochainComplex AddCommGrpCat.{u} ℕ} (φ : C ⟶ D) (k : ℕ)
    (x : AddMonoidHom.ker (C.d (k + 1) (k + 2)).hom) :
    hSuccEquiv D k (homologyMap φ (k + 1) ((hSuccEquiv C k).symm (QuotientAddGroup.mk x))) =
      QuotientAddGroup.mk ⟨φ.f (k + 1) x.1, by
        change (D.d (k + 1) (k + 2)) (φ.f (k + 1) x.1) = 0
        have hx0 : (C.d (k + 1) (k + 2)) x.1 = 0 := x.2
        have h := congrArg (fun m => m x.1) (φ.comm (k + 1) (k + 2))
        exact h.trans (by rw [ConcreteCategory.comp_apply, hx0, map_zero])⟩ := by
  let SC := C.sc' k (k + 1) (k + 2)
  let SD := D.sc' k (k + 1) (k + 2)
  let φS : SC ⟶ SD :=
    { τ₁ := φ.f k, τ₂ := φ.f (k + 1), τ₃ := φ.f (k + 2),
      comm₁₂ := φ.comm k (k + 1), comm₂₃ := φ.comm (k + 1) (k + 2) }
  let eC : C.homology (k + 1) ≅ SC.homology := C.homologyIsoSc' k (k + 1) (k + 2) (by simp) (by simp)
  let eD : D.homology (k + 1) ≅ SD.homology := D.homologyIsoSc' k (k + 1) (k + 2) (by simp) (by simp)
  have hnat : homologyMap φ (k + 1) ≫ eD.hom = eC.hom ≫ ShortComplex.homologyMap φS := by
    rw [← cancel_epi (C.homologyπ (k + 1))]
    rw [HomologicalComplex.homologyπ_naturality_assoc]
    have hcy : cyclesMap φ (k + 1) ≫ (D.cyclesIsoSc' k (k + 1) (k + 2) (by simp) (by simp)).hom =
        (C.cyclesIsoSc' k (k + 1) (k + 2) (by simp) (by simp)).hom ≫ ShortComplex.cyclesMap φS := by
      rw [← cancel_mono SD.iCycles]
      rw [Category.assoc, Category.assoc, ShortComplex.cyclesMap_i,
        HomologicalComplex.cyclesIsoSc'_hom_iCycles, HomologicalComplex.cyclesIsoSc'_hom_iCycles_assoc]
      exact HomologicalComplex.cyclesMap_i φ (k + 1)
    dsimp [eC, eD]
    rw [HomologicalComplex.π_homologyIsoSc'_hom, HomologicalComplex.π_homologyIsoSc'_hom_assoc,
      ← Category.assoc (cyclesMap φ (k + 1)), hcy, Category.assoc, ShortComplex.homologyπ_naturality]
  have hq : ∀ (z : AddMonoidHom.ker SC.g.hom),
      SD.abHomologyIso.hom (ShortComplex.homologyMap φS (SC.abHomologyIso.inv (QuotientAddGroup.mk z))) =
        QuotientAddGroup.mk ⟨φ.f (k + 1) z.1, by
          change (D.d (k + 1) (k + 2)) (φ.f (k + 1) z.1) = 0
          have hz0 : (C.d (k + 1) (k + 2)) z.1 = 0 := z.2
          have h := ConcreteCategory.congr_hom (φ.comm (k + 1) (k + 2)) z.1
          exact h.trans (by change (φ.f (k + 2)) ((C.d (k + 1) (k + 2)) z.1) = 0; rw [hz0, map_zero])⟩ := by
    intro z
    have h1 := ConcreteCategory.congr_hom (ShortComplex.homologyπ_naturality φS) ((ShortComplex.abCyclesIso SC).inv z)
    have h2 : ShortComplex.cyclesMap φS ((ShortComplex.abCyclesIso SC).inv z) =
        (ShortComplex.abCyclesIso SD).inv ⟨φ.f (k + 1) z.1, by
          change (D.d (k + 1) (k + 2)) (φ.f (k + 1) z.1) = 0
          have hz0 : (C.d (k + 1) (k + 2)) z.1 = 0 := z.2
          have h := ConcreteCategory.congr_hom (φ.comm (k + 1) (k + 2)) z.1
          exact h.trans (by change (φ.f (k + 2)) ((C.d (k + 1) (k + 2)) z.1) = 0; rw [hz0, map_zero])⟩ := by
      apply (AddCommGrpCat.mono_iff_injective SD.iCycles).1 inferInstance
      have hm := congrArg (fun m : SC.cycles ⟶ SD.X₂ => m ((ShortComplex.abCyclesIso SC).inv z))
        (ShortComplex.cyclesMap_i φS)
      change SD.iCycles (ShortComplex.cyclesMap φS ((ShortComplex.abCyclesIso SC).inv z)) =
        φS.τ₂ (SC.iCycles ((ShortComplex.abCyclesIso SC).inv z)) at hm
      rw [hm, ShortComplex.abCyclesIso_inv_apply_iCycles, ShortComplex.abCyclesIso_inv_apply_iCycles]; rfl
    change SD.abHomologyIso.hom (ShortComplex.homologyMap φS (SC.homologyπ ((ShortComplex.abCyclesIso SC).inv z))) = _
    have h1' : ShortComplex.homologyMap φS (SC.homologyπ ((ShortComplex.abCyclesIso SC).inv z)) =
        SD.homologyπ (ShortComplex.cyclesMap φS ((ShortComplex.abCyclesIso SC).inv z)) := h1
    rw [h1', h2]
    have hπ := ConcreteCategory.congr_hom SD.abLeftHomologyData.homologyπ_comp_homologyIso_hom
      ((ShortComplex.abCyclesIso SD).inv ⟨φ.f (k + 1) z.1, by
        change (D.d (k + 1) (k + 2)) (φ.f (k + 1) z.1) = 0
        have hz0 : (C.d (k + 1) (k + 2)) z.1 = 0 := z.2
        have h := ConcreteCategory.congr_hom (φ.comm (k + 1) (k + 2)) z.1
        exact h.trans (by change (φ.f (k + 2)) ((C.d (k + 1) (k + 2)) z.1) = 0; rw [hz0, map_zero])⟩)
    change (SD.homologyπ ≫ SD.abHomologyIso.hom) _ = _
    exact hπ.trans (by
      change SD.abLeftHomologyData.π (SD.abLeftHomologyData.cyclesIso.hom ((ShortComplex.abCyclesIso SD).inv _)) = _
      have hid : SD.abLeftHomologyData.cyclesIso.hom ((ShortComplex.abCyclesIso SD).inv
          ⟨φ.f (k + 1) z.1, by
            change (D.d (k + 1) (k + 2)) (φ.f (k + 1) z.1) = 0
            have hz0 : (C.d (k + 1) (k + 2)) z.1 = 0 := z.2
            have h := ConcreteCategory.congr_hom (φ.comm (k + 1) (k + 2)) z.1
            exact h.trans (by change (φ.f (k + 2)) ((C.d (k + 1) (k + 2)) z.1) = 0; rw [hz0, map_zero])⟩) =
          ⟨φ.f (k + 1) z.1, by
            change (D.d (k + 1) (k + 2)) (φ.f (k + 1) z.1) = 0
            have hz0 : (C.d (k + 1) (k + 2)) z.1 = 0 := z.2
            have h := ConcreteCategory.congr_hom (φ.comm (k + 1) (k + 2)) z.1
            exact h.trans (by change (φ.f (k + 2)) ((C.d (k + 1) (k + 2)) z.1) = 0; rw [hz0, map_zero])⟩ :=
        ConcreteCategory.congr_hom (ShortComplex.abCyclesIso SD).inv_hom_id _
      rw [hid]; rfl)
  have hcomp := ConcreteCategory.congr_hom
    (show eC.inv ≫ homologyMap φ (k + 1) ≫ eD.hom = ShortComplex.homologyMap φS by
      rw [hnat, Iso.inv_hom_id_assoc])
    (SC.abHomologyIso.inv (QuotientAddGroup.mk x))
  have hQeq : (SC.abToCycles.range : AddSubgroup (AddMonoidHom.ker SC.g.hom)) =
      (C.d k (k + 1)).hom.range.comap (AddMonoidHom.ker SC.g.hom).subtype := by
    ext ⟨z, hz⟩; exact ⟨fun ⟨w, hw⟩ => ⟨w, congrArg Subtype.val hw⟩, fun ⟨w, hw⟩ => ⟨w, Subtype.ext hw⟩⟩
  have hQeqD : (SD.abToCycles.range : AddSubgroup (AddMonoidHom.ker SD.g.hom)) =
      (D.d k (k + 1)).hom.range.comap (AddMonoidHom.ker SD.g.hom).subtype := by
    ext ⟨z, hz⟩; exact ⟨fun ⟨w, hw⟩ => ⟨w, congrArg Subtype.val hw⟩, fun ⟨w, hw⟩ => ⟨w, Subtype.ext hw⟩⟩
  have hcomp' : eD.hom (homologyMap φ (k + 1) (eC.inv (SC.abHomologyIso.inv (QuotientAddGroup.mk x)))) =
      ShortComplex.homologyMap φS (SC.abHomologyIso.inv (QuotientAddGroup.mk x)) := hcomp
  change (quotEquivOfEq hQeqD) (SD.abHomologyIso.hom (eD.hom (homologyMap φ (k + 1)
    (eC.inv (SC.abHomologyIso.inv ((quotEquivOfEq hQeq).symm (QuotientAddGroup.mk x))))))) = _
  rw [show (quotEquivOfEq hQeq).symm (QuotientAddGroup.mk x) = QuotientAddGroup.mk x from
    (quotEquivOfEq hQeq).injective (by rw [(quotEquivOfEq hQeq).apply_symm_apply]; rfl)]
  exact (congrArg (fun u => (quotEquivOfEq hQeqD) (SD.abHomologyIso.hom u)) hcomp').trans
    (congrArg (quotEquivOfEq hQeqD) (hq x))

set_option maxHeartbeats 400000 in
theorem OMA.solution : type_of% @OMA.S_mo_508784.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Degree-0 iso and Milnor exact sequence in all degrees k + 1
    intro C t hsurj
    dsimp only
    let subX : ∀ q : ℕ, AddSubgroup (∀ n, (C n).X q) := fun q =>
      { carrier := { a | ∀ n, (t n).f q (a (n + 1)) = a n }
        zero_mem' := fun _ => map_zero _
        add_mem' := fun ha hb n => (map_add _ _ _).trans (congrArg₂ (· + ·) (ha n) (hb n))
        neg_mem' := fun ha n => (map_neg _ _).trans (congrArg Neg.neg (ha n)) }
    let Cinf : CochainComplex AddCommGrpCat ℕ :=
      { X := fun q => AddCommGrpCat.of (subX q)
        d := fun p q => AddCommGrpCat.ofHom
          { toFun := fun a => ⟨fun n => (C n).d p q (a.1 n),
              fun n => (congrArg (fun k => k (a.1 (n + 1))) ((t n).comm p q)).symm.trans
                (congrArg ((C n).d p q) (a.2 n))⟩
            map_zero' := Subtype.ext (funext fun _ => map_zero _)
            map_add' := fun _ _ => Subtype.ext (funext fun _ => map_add _ _ _) }
        shape := fun p q h => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun a =>
          Subtype.ext (funext fun n => congrArg (fun k => k (a.1 n)) ((C n).shape p q h)))
        d_comp_d' := fun p q r _ _ => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun a =>
          Subtype.ext (funext fun n => congrArg (fun k => k (a.1 n)) ((C n).d_comp_d p q r))) }
    let limH : ∀ q : ℕ, AddSubgroup (∀ n, (C n).homology q) := fun q =>
      { carrier := { a | ∀ n, HomologicalComplex.homologyMap (t n) q (a (n + 1)) = a n }
        zero_mem' := fun _ => map_zero _
        add_mem' := fun ha hb n => (map_add _ _ _).trans (congrArg₂ (· + ·) (ha n) (hb n))
        neg_mem' := fun ha n => (map_neg _ _).trans (congrArg Neg.neg (ha n)) }
    let ΔH : ∀ q : ℕ, (∀ n, (C n).homology q) →+ (∀ n, (C n).homology q) := fun q =>
      { toFun := fun a n => a n - HomologicalComplex.homologyMap (t n) q (a (n + 1))
        map_zero' := funext fun _ => by simp
        map_add' := fun _ _ => funext fun _ => by simp [map_add]; abel }
    let lim1H : ∀ q : ℕ, Type _ := fun q => (∀ n, (C n).homology q) ⧸ (ΔH q).range
    let proj : ∀ n : ℕ, Cinf ⟶ C n := fun n =>
      { f := fun q => AddCommGrpCat.ofHom { toFun := fun a => a.1 n, map_zero' := rfl, map_add' := fun _ _ => rfl }
        comm' := fun _ _ _ => rfl }
    let comp : ∀ q : ℕ, Cinf.homology q →+ AddCommGrpCat.of (limH q) := fun q =>
      { toFun := fun z => ⟨fun n => HomologicalComplex.homologyMap (proj n) q z, fun n => by
          have hcomp : proj (n + 1) ≫ t n = proj n :=
            HomologicalComplex.hom_ext _ _ fun r => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun a => a.2 n)
          exact congrArg (fun φ => φ z) ((HomologicalComplex.homologyMap_comp (proj (n + 1)) (t n) q).symm.trans (by rw [hcomp]))⟩
        map_zero' := Subtype.ext (funext fun _ => map_zero _)
        map_add' := fun _ _ => Subtype.ext (funext fun _ => map_add _ _ _) }
    -- Helper: lift along degreewise surjections Δ : ∏_n C_n^q → ∏_n C_n^q
    have hΔ_surj : ∀ (q : ℕ) (b : ∀ n, (C n).X q),
        ∃ a : ∀ n, (C n).X q, ∀ n, a n - (t n).f q (a (n + 1)) = b n := by
      intro q b
      let recseq : ∀ n : ℕ, (C n).X q := fun n =>
        Nat.rec 0 (fun m prev => (hsurj m q (prev - b m)).choose) n
      refine ⟨recseq, fun n => ?_⟩
      have hspec : (t n).f q (recseq (n + 1)) = recseq n - b n :=
        (hsurj n q (recseq n - b n)).choose_spec
      rw [hspec]; abel
    -- Degree 0 isomorphism: H^0(Cinf) ≃+ limH 0
    have hdeg0 : Nonempty (Cinf.homology 0 ≃+ limH 0) := by
      refine ⟨AddEquiv.ofBijective (comp 0) ⟨?_, ?_⟩⟩
      · intro z1 z2 hz
        apply (h0Equiv Cinf).injective
        apply Subtype.ext; apply Subtype.ext; funext n
        have hn := congrFun (congrArg Subtype.val hz) n
        have h1 := h0Equiv_naturality (proj n) z1
        have h2 := h0Equiv_naturality (proj n) z2
        change ((h0Equiv Cinf z1).1.1 n) = ((h0Equiv Cinf z2).1.1 n)
        rw [show (h0Equiv Cinf z1).1.1 n = (proj n).f 0 (h0Equiv Cinf z1).1 from rfl,
          show (h0Equiv Cinf z2).1.1 n = (proj n).f 0 (h0Equiv Cinf z2).1 from rfl,
          ← h1, ← h2]
        exact congrArg (fun u => (h0Equiv (C n) u).1) hn
      · intro ⟨a, ha⟩
        let x0 : ∀ n, (C n).X 0 := fun n => (h0Equiv (C n) (a n)).1
        have hx0_compat : ∀ n, (t n).f 0 (x0 (n + 1)) = x0 n := fun n => by
          have := h0Equiv_naturality (t n) (a (n + 1))
          rw [ha n] at this
          exact this.symm
        have hx0_ker : (Cinf.d 0 1) ⟨x0, hx0_compat⟩ = 0 :=
          Subtype.ext (funext fun n => (h0Equiv (C n) (a n)).2)
        refine ⟨(h0Equiv Cinf).symm ⟨⟨x0, hx0_compat⟩, hx0_ker⟩, ?_⟩
        apply Subtype.ext; funext n
        apply (h0Equiv (C n)).injective
        apply Subtype.ext
        have := h0Equiv_naturality (proj n) ((h0Equiv Cinf).symm ⟨⟨x0, hx0_compat⟩, hx0_ker⟩)
        rw [(h0Equiv Cinf).apply_symm_apply] at this
        exact this
    refine ⟨hdeg0, fun k => ?_⟩
    -- Helper: lift a sequence of cocycles in C_n^k to C_n^{k+1} via Δ
    let toKer : ∀ q (n : ℕ), AddMonoidHom.ker ((C n).d q (q + 1)).hom →+ (C n).homology q :=
      fun q n => match q with
        | 0 => (h0Equiv (C n)).symm.toAddMonoidHom
        | m + 1 => ((hSuccEquiv (C n) m).symm.toAddMonoidHom).comp (QuotientAddGroup.mk' _)
    have htoKer_nat : ∀ q (n : ℕ) (x : AddMonoidHom.ker ((C (n + 1)).d q (q + 1)).hom),
        homologyMap (t n) q (toKer q (n + 1) x) =
          toKer q n ⟨(t n).f q x.1, by
            change (C n).d q (q + 1) ((t n).f q x.1) = 0
            have hx0 : (C (n + 1)).d q (q + 1) x.1 = 0 := x.2
            have h := ConcreteCategory.congr_hom ((t n).comm q (q + 1)) x.1
            exact h.trans (by change ((t n).f (q + 1)) (((C (n + 1)).d q (q + 1)) x.1) = 0; rw [hx0, map_zero])⟩ := by
      intro q n x
      cases q with
      | zero =>
        apply (h0Equiv (C n)).injective; apply Subtype.ext
        change ((h0Equiv (C n)) (homologyMap (t n) 0 ((h0Equiv (C (n + 1))).symm x))).1 =
          ((h0Equiv (C n)) ((h0Equiv (C n)).symm _)).1
        rw [h0Equiv_naturality, (h0Equiv (C (n + 1))).apply_symm_apply, (h0Equiv (C n)).apply_symm_apply]
      | succ m =>
        apply (hSuccEquiv (C n) m).injective
        change (hSuccEquiv (C n) m) (homologyMap (t n) (m + 1) ((hSuccEquiv (C (n + 1)) m).symm (QuotientAddGroup.mk x))) =
          (hSuccEquiv (C n) m) ((hSuccEquiv (C n) m).symm (QuotientAddGroup.mk _))
        rw [hSuccEquiv_mk, (hSuccEquiv (C n) m).apply_symm_apply]
    have htoKer_surj : ∀ q n, Function.Surjective (toKer q n) := fun q n => by
      cases q with
      | zero => exact (h0Equiv (C n)).symm.surjective
      | succ m =>
        intro z
        induction h : hSuccEquiv (C n) m z using QuotientAddGroup.induction_on with
        | H x =>
          refine ⟨x, (hSuccEquiv (C n) m).injective ?_⟩
          change (hSuccEquiv (C n) m) ((hSuccEquiv (C n) m).symm (QuotientAddGroup.mk x)) = _
          rw [(hSuccEquiv (C n) m).apply_symm_apply, h]
    have htoKer_zero : ∀ q n (x : AddMonoidHom.ker ((C n).d q (q + 1)).hom),
        toKer q n x = 0 ↔ (match q with
          | 0 => x.1 = 0
          | m + 1 => ∃ w : (C n).X m, (C n).d m (m + 1) w = x.1) := by
      intro q n x
      cases q with
      | zero =>
        change (h0Equiv (C n)).symm x = 0 ↔ x.1 = 0
        rw [AddEquiv.map_eq_zero_iff]
        exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
      | succ m =>
        change (hSuccEquiv (C n) m).symm (QuotientAddGroup.mk x) = 0 ↔ _
        rw [AddEquiv.map_eq_zero_iff, QuotientAddGroup.eq_zero_iff]
        rfl
    have hcomp_mk : ∀ (n : ℕ) (x : AddMonoidHom.ker (Cinf.d (k + 1) (k + 2)).hom),
        (comp (k + 1) ((hSuccEquiv Cinf k).symm (QuotientAddGroup.mk x))).1 n =
          toKer (k + 1) n ⟨x.1.1 n, congrFun (congrArg Subtype.val (show (Cinf.d (k + 1) (k + 2)) x.1 = 0 from x.2)) n⟩ := by
      intro n x
      apply (hSuccEquiv (C n) k).injective
      change hSuccEquiv (C n) k (homologyMap (proj n) (k + 1) ((hSuccEquiv Cinf k).symm (QuotientAddGroup.mk x))) =
        (hSuccEquiv (C n) k) ((hSuccEquiv (C n) k).symm (QuotientAddGroup.mk _))
      rw [hSuccEquiv_mk, (hSuccEquiv (C n) k).apply_symm_apply]; rfl
    -- 1. Surjectivity of comp (k + 1)
    have hsurj_comp : Function.Surjective (comp (k + 1)) := by
      intro ⟨a, ha⟩
      choose z hz using fun n => htoKer_surj (k + 1) n (a n)
      -- For each n, t n (z (n+1)) - z n is a coboundary d(w n)
      have hdiff : ∀ n, ∃ w : (C n).X k, (C n).d k (k + 1) w = (t n).f (k + 1) (z (n + 1)).1 - (z n).1 := by
        intro n
        have hker : toKer (k + 1) n ⟨(t n).f (k + 1) (z (n + 1)).1 - (z n).1, by
          change (C n).d (k + 1) (k + 2) _ = 0
          rw [map_sub]
          have hz1 : (C (n + 1)).d (k + 1) (k + 2) (z (n + 1)).1 = 0 := (z (n + 1)).2
          have hz0 : (C n).d (k + 1) (k + 2) (z n).1 = 0 := (z n).2
          have h1 := ConcreteCategory.congr_hom ((t n).comm (k + 1) (k + 2)) (z (n + 1)).1
          rw [show (C n).d (k + 1) (k + 2) ((t n).f (k + 1) (z (n + 1)).1) =
            (t n).f (k + 2) ((C (n + 1)).d (k + 1) (k + 2) (z (n + 1)).1) from h1,
            hz1, hz0, map_zero, sub_self]⟩ = 0 := by
          have hker_eq : (⟨(t n).f (k + 1) (z (n + 1)).1 - (z n).1, by
            change (C n).d (k + 1) (k + 2) _ = 0
            rw [map_sub]
            have hz1 : (C (n + 1)).d (k + 1) (k + 2) (z (n + 1)).1 = 0 := (z (n + 1)).2
            have hz0 : (C n).d (k + 1) (k + 2) (z n).1 = 0 := (z n).2
            have h1 := ConcreteCategory.congr_hom ((t n).comm (k + 1) (k + 2)) (z (n + 1)).1
            rw [show (C n).d (k + 1) (k + 2) ((t n).f (k + 1) (z (n + 1)).1) =
              (t n).f (k + 2) ((C (n + 1)).d (k + 1) (k + 2) (z (n + 1)).1) from h1,
              hz1, hz0, map_zero, sub_self]⟩ : AddMonoidHom.ker ((C n).d (k + 1) (k + 2)).hom) =
              ⟨(t n).f (k + 1) (z (n + 1)).1, by
                change (C n).d (k + 1) (k + 2) _ = 0
                have hz1 : (C (n + 1)).d (k + 1) (k + 2) (z (n + 1)).1 = 0 := (z (n + 1)).2
                have h1 := ConcreteCategory.congr_hom ((t n).comm (k + 1) (k + 2)) (z (n + 1)).1
                exact h1.trans (by change ((t n).f (k + 2)) (((C (n + 1)).d (k + 1) (k + 2)) (z (n + 1)).1) = 0; rw [hz1, map_zero])⟩ - z n := rfl
          rw [hker_eq, map_sub, ← htoKer_nat (k + 1) n (z (n + 1)), hz (n + 1), hz n, ha n, sub_self]
        exact (htoKer_zero (k + 1) n _).1 hker
      choose w hw using hdiff
      obtain ⟨v, hv⟩ := hΔ_surj k w
      let z' : ∀ n, (C n).X (k + 1) := fun n => (z n).1 + (C n).d k (k + 1) (v n)
      have hz'_compat : ∀ n, (t n).f (k + 1) (z' (n + 1)) = z' n := fun n => by
        dsimp [z']
        rw [map_add]
        have h1 : (t n).f (k + 1) ((C (n + 1)).d k (k + 1) (v (n + 1))) =
            (C n).d k (k + 1) ((t n).f k (v (n + 1))) :=
          (ConcreteCategory.congr_hom ((t n).comm k (k + 1)) (v (n + 1))).symm
        rw [h1]
        have h2 : (t n).f k (v (n + 1)) = v n - w n := eq_sub_of_add_eq (by
          have := hv n; rw [← this]; abel)
        rw [h2, map_sub, hw n]
        abel
      have hz'_ker : (Cinf.d (k + 1) (k + 2)) ⟨z', hz'_compat⟩ = 0 :=
        Subtype.ext (funext fun n => by
          change (C n).d (k + 1) (k + 2) ((z n).1 + (C n).d k (k + 1) (v n)) = 0
          have hz0 : (C n).d (k + 1) (k + 2) (z n).1 = 0 := (z n).2
          rw [map_add, hz0, ← ConcreteCategory.comp_apply, (C n).d_comp_d]; simp)
      refine ⟨(hSuccEquiv Cinf k).symm (QuotientAddGroup.mk ⟨⟨z', hz'_compat⟩, hz'_ker⟩), ?_⟩
      apply Subtype.ext; funext n
      change (comp (k + 1) ((hSuccEquiv Cinf k).symm (QuotientAddGroup.mk ⟨⟨z', hz'_compat⟩, hz'_ker⟩))).1 n = a n
      rw [hcomp_mk, ← hz n]
      apply eq_of_sub_eq_zero
      rw [← map_sub]
      rw [htoKer_zero (k + 1) n]
      exact ⟨v n, by change (C n).d k (k + 1) (v n) = (z n).1 + (C n).d k (k + 1) (v n) - (z n).1; abel⟩
    -- 2. Connecting homomorphism ι : lim1H k →+ H^{k+1}(Cinf)
    let δRaw : (∀ n, AddMonoidHom.ker ((C n).d k (k + 1)).hom) →+ Cinf.homology (k + 1) :=
      { toFun := fun b =>
          let u := (hΔ_surj k (fun n => (b n).1)).choose
          have hu : ∀ n, u n - (t n).f k (u (n + 1)) = (b n).1 := (hΔ_surj k (fun n => (b n).1)).choose_spec
          let c : ∀ n, (C n).X (k + 1) := fun n => (C n).d k (k + 1) (u n)
          have hc_compat : ∀ n, (t n).f (k + 1) (c (n + 1)) = c n := fun n => by
            dsimp [c]
            have h1 : (t n).f (k + 1) ((C (n + 1)).d k (k + 1) (u (n + 1))) =
                (C n).d k (k + 1) ((t n).f k (u (n + 1))) :=
              (ConcreteCategory.congr_hom ((t n).comm k (k + 1)) (u (n + 1))).symm
            rw [h1]
            have h2 : (t n).f k (u (n + 1)) = u n - (b n).1 := by
              have := hu n; rw [← this]; abel
            have hb0 : (C n).d k (k + 1) (b n).1 = 0 := (b n).2
            rw [h2, map_sub, hb0, sub_zero]
          have hc_ker : (Cinf.d (k + 1) (k + 2)) ⟨c, hc_compat⟩ = 0 :=
            Subtype.ext (funext fun n => by
              change (C n).d (k + 1) (k + 2) ((C n).d k (k + 1) (u n)) = 0
              rw [← ConcreteCategory.comp_apply, (C n).d_comp_d]; rfl)
          (hSuccEquiv Cinf k).symm (QuotientAddGroup.mk ⟨⟨c, hc_compat⟩, hc_ker⟩)
        map_zero' := by
          dsimp only
          have h0 : ∀ (u : ∀ n, (C n).X k) (hu : ∀ n, u n - (t n).f k (u (n + 1)) = 0)
              (hcompat : ∀ n, (t n).f (k + 1) ((C (n + 1)).d k (k + 1) (u (n + 1))) = (C n).d k (k + 1) (u n))
              (hker : (Cinf.d (k + 1) (k + 2)) ⟨fun n => (C n).d k (k + 1) (u n), hcompat⟩ = 0),
              (hSuccEquiv Cinf k).symm (QuotientAddGroup.mk ⟨⟨fun n => (C n).d k (k + 1) (u n), hcompat⟩, hker⟩) = 0 := by
            intro u hu hcompat hker
            rw [AddEquiv.map_eq_zero_iff, QuotientAddGroup.eq_zero_iff]
            exact ⟨⟨u, fun n => (eq_of_sub_eq_zero (hu n)).symm⟩, rfl⟩
          exact h0 _ (hΔ_surj k _).choose_spec _ _
        map_add' := fun b1 b2 => by
          dsimp only
          have hadd : ∀ (u1 u2 u12 : ∀ n, (C n).X k)
              (h1 : ∀ n, u1 n - (t n).f k (u1 (n + 1)) = (b1 n).1)
              (h2 : ∀ n, u2 n - (t n).f k (u2 (n + 1)) = (b2 n).1)
              (h12 : ∀ n, u12 n - (t n).f k (u12 (n + 1)) = (b1 n).1 + (b2 n).1)
              (hc1 : ∀ n, (t n).f (k + 1) ((C (n + 1)).d k (k + 1) (u1 (n + 1))) = (C n).d k (k + 1) (u1 n))
              (hc2 : ∀ n, (t n).f (k + 1) ((C (n + 1)).d k (k + 1) (u2 (n + 1))) = (C n).d k (k + 1) (u2 n))
              (hc12 : ∀ n, (t n).f (k + 1) ((C (n + 1)).d k (k + 1) (u12 (n + 1))) = (C n).d k (k + 1) (u12 n))
              (hk1 : (Cinf.d (k + 1) (k + 2)) ⟨fun n => (C n).d k (k + 1) (u1 n), hc1⟩ = 0)
              (hk2 : (Cinf.d (k + 1) (k + 2)) ⟨fun n => (C n).d k (k + 1) (u2 n), hc2⟩ = 0)
              (hk12 : (Cinf.d (k + 1) (k + 2)) ⟨fun n => (C n).d k (k + 1) (u12 n), hc12⟩ = 0),
              (hSuccEquiv Cinf k).symm (QuotientAddGroup.mk ⟨⟨fun n => (C n).d k (k + 1) (u12 n), hc12⟩, hk12⟩) =
              (hSuccEquiv Cinf k).symm (QuotientAddGroup.mk ⟨⟨fun n => (C n).d k (k + 1) (u1 n), hc1⟩, hk1⟩) +
              (hSuccEquiv Cinf k).symm (QuotientAddGroup.mk ⟨⟨fun n => (C n).d k (k + 1) (u2 n), hc2⟩, hk2⟩) := by
            intro u1 u2 u12 h1 h2 h12 hc1 hc2 hc12 hk1 hk2 hk12
            apply eq_of_sub_eq_zero
            rw [← AddEquiv.map_add, ← AddEquiv.map_sub]
            change (hSuccEquiv Cinf k).symm (QuotientAddGroup.mk _) = 0
            rw [AddEquiv.map_eq_zero_iff, QuotientAddGroup.eq_zero_iff]
            refine ⟨⟨fun n => u12 n - u1 n - u2 n, fun n => ?_⟩, Subtype.ext (funext fun n => by
              change (C n).d k (k + 1) (u12 n - u1 n - u2 n) =
                (C n).d k (k + 1) (u12 n) - ((C n).d k (k + 1) (u1 n) + (C n).d k (k + 1) (u2 n))
              simp [map_sub]; abel)⟩
            simp only [map_sub]
            have heq : (u12 n - u1 n - u2 n) - ((t n).f k (u12 (n + 1)) - (t n).f k (u1 (n + 1)) - (t n).f k (u2 (n + 1))) = 0 := by
              have ha := congrArg₂ (· - ·) (h12 n) (congrArg₂ (· + ·) (h1 n) (h2 n))
              rw [sub_self] at ha; rw [← ha]; abel
            exact (eq_of_sub_eq_zero heq).symm
          exact hadd _ _ _ (hΔ_surj k _).choose_spec (hΔ_surj k _).choose_spec (hΔ_surj k _).choose_spec _ _ _ _ _ _ }
    -- Well-definedness: δRaw b = 0 iff fun n => toKer k n (b n) ∈ (ΔH k).range!
    have hδ_zero_iff : ∀ b : ∀ n, AddMonoidHom.ker ((C n).d k (k + 1)).hom,
        δRaw b = 0 ↔ (fun n => toKer k n (b n)) ∈ (ΔH k).range := by
      intro b
      set u := (hΔ_surj k (fun n => (b n).1)).choose
      have hu : ∀ n, u n - (t n).f k (u (n + 1)) = (b n).1 := (hΔ_surj k (fun n => (b n).1)).choose_spec
      change (hSuccEquiv Cinf k).symm (QuotientAddGroup.mk _) = 0 ↔ _
      rw [AddEquiv.map_eq_zero_iff, QuotientAddGroup.eq_zero_iff]
      constructor
      · rintro ⟨v, hv⟩
        let z : ∀ n, AddMonoidHom.ker ((C n).d k (k + 1)).hom := fun n =>
          ⟨u n - v.1 n, by
            change (C n).d k (k + 1) (u n - v.1 n) = 0
            have hvn := congrFun (congrArg Subtype.val hv) n
            rw [map_sub]; exact sub_eq_zero.mpr hvn.symm⟩
        refine ⟨fun n => toKer k n (z n), funext fun n => ?_⟩
        change toKer k n (z n) - homologyMap (t n) k (toKer k (n + 1) (z (n + 1))) = toKer k n (b n)
        rw [htoKer_nat, ← map_sub]
        congr 1; apply Subtype.ext
        change (u n - v.1 n) - (t n).f k (u (n + 1) - v.1 (n + 1)) = (b n).1
        rw [map_sub, v.2 n, ← hu n]; abel
      · rintro ⟨α, hα⟩
        choose z hz using fun n => htoKer_surj k n (α n)
        have hdiff : ∀ n, ∃ y : (C n).X k, (y = u n - (z n).1) → True := fun n => ⟨0, fun _ => trivial⟩
        have hstep : ∀ n, (z n).1 - (t n).f k (z (n + 1)).1 - (b n).1 =
            (match k with
              | 0 => 0
              | m + 1 => (C n).d m (m + 1) (by exact 0)) → True := fun _ _ => trivial
        cases k with
        | zero =>
          have heq : ∀ n, (z n).1 - (t n).f 0 (z (n + 1)).1 = (b n).1 := fun n => by
            apply eq_of_sub_eq_zero
            have hk0 : toKer 0 n (z n - ⟨(t n).f 0 (z (n + 1)).1, by
              change (C n).d 0 1 ((t n).f 0 (z (n + 1)).1) = 0
              have hz1 : (C (n + 1)).d 0 1 (z (n + 1)).1 = 0 := (z (n + 1)).2
              have h1 := ConcreteCategory.congr_hom ((t n).comm 0 1) (z (n + 1)).1
              exact h1.trans (by change ((t n).f 1) (((C (n + 1)).d 0 1) (z (n + 1)).1) = 0; rw [hz1, map_zero])⟩ - b n) = 0 := by
              have := congrFun hα n
              change α n - homologyMap (t n) 0 (α (n + 1)) = toKer 0 n (b n) at this
              rw [← hz n, ← hz (n + 1), htoKer_nat] at this
              rw [map_sub, map_sub]
              exact sub_eq_zero.mpr this
            exact (htoKer_zero 0 n _).1 hk0
          refine ⟨⟨fun n => u n - (z n).1, fun n => ?_⟩, Subtype.ext (funext fun n => by
            change (C n).d 0 1 (u n - (z n).1) = (C n).d 0 1 (u n)
            rw [map_sub, (z n).2, sub_zero])⟩
          rw [map_sub]
          have h1 := hu n; have h2 := heq n
          exact (eq_of_sub_eq_zero (by rw [show u n - (z n).1 - ((t n).f 0 (u (n + 1)) - (t n).f 0 (z (n + 1)).1) =
            (u n - (t n).f 0 (u (n + 1))) - ((z n).1 - (t n).f 0 (z (n + 1)).1) by abel, h1, h2, sub_self])).symm
        | succ m =>
          have hbd : ∀ n, ∃ w : (C n).X m,
              (C n).d m (m + 1) w = (z n).1 - (t n).f (m + 1) (z (n + 1)).1 - (b n).1 := fun n => by
            have hk0 : toKer (m + 1) n (z n - ⟨(t n).f (m + 1) (z (n + 1)).1, by
              change (C n).d (m + 1) (m + 2) ((t n).f (m + 1) (z (n + 1)).1) = 0
              have hz1 : (C (n + 1)).d (m + 1) (m + 2) (z (n + 1)).1 = 0 := (z (n + 1)).2
              have h1 := ConcreteCategory.congr_hom ((t n).comm (m + 1) (m + 2)) (z (n + 1)).1
              exact h1.trans (by change ((t n).f (m + 2)) (((C (n + 1)).d (m + 1) (m + 2)) (z (n + 1)).1) = 0; rw [hz1, map_zero])⟩ - b n) = 0 := by
              have := congrFun hα n
              change α n - homologyMap (t n) (m + 1) (α (n + 1)) = toKer (m + 1) n (b n) at this
              rw [← hz n, ← hz (n + 1), htoKer_nat] at this
              rw [map_sub, map_sub]
              exact sub_eq_zero.mpr this
            exact (htoKer_zero (m + 1) n _).1 hk0
          choose w hw using hbd
          obtain ⟨y, hy⟩ := hΔ_surj m w
          refine ⟨⟨fun n => u n - (z n).1 + (C n).d m (m + 1) (y n), fun n => ?_⟩,
            Subtype.ext (funext fun n => by
              change (C n).d (m + 1) (m + 2) (u n - (z n).1 + (C n).d m (m + 1) (y n)) = (C n).d (m + 1) (m + 2) (u n)
              rw [map_add, map_sub, (z n).2, sub_zero, ← ConcreteCategory.comp_apply, (C n).d_comp_d]; simp)⟩
          rw [map_add, map_sub]
          have hcom : (t n).f (m + 1) ((C (n + 1)).d m (m + 1) (y (n + 1))) =
              (C n).d m (m + 1) ((t n).f m (y (n + 1))) :=
            (ConcreteCategory.congr_hom ((t n).comm m (m + 1)) (y (n + 1))).symm
          rw [hcom]
          have hyn : (t n).f m (y (n + 1)) = y n - w n := eq_sub_of_add_eq (by rw [← hy n]; abel)
          rw [hyn, map_sub, hw n]
          have hun := hu n
          exact (eq_of_sub_eq_zero (by
            have : (u n - (z n).1 + (C n).d m (m + 1) (y n)) -
                ((t n).f (m + 1) (u (n + 1)) - (t n).f (m + 1) (z (n + 1)).1 +
                  ((C n).d m (m + 1) (y n) - ((z n).1 - (t n).f (m + 1) (z (n + 1)).1 - (b n).1))) =
                (u n - (t n).f (m + 1) (u (n + 1))) - (b n).1 := by abel
            rw [this, hun, sub_self])).symm
    -- Descend δRaw to ι : lim1H k →+ H^{k+1}(Cinf) using choice of cocycle lifts
    let liftK : (∀ n, (C n).homology k) → ∀ n, AddMonoidHom.ker ((C n).d k (k + 1)).hom :=
      fun β n => (htoKer_surj k n (β n)).choose
    have hliftK : ∀ β n, toKer k n (liftK β n) = β n := fun β n => (htoKer_surj k n (β n)).choose_spec
    let ιPre : (∀ n, (C n).homology k) →+ Cinf.homology (k + 1) :=
      { toFun := fun β => δRaw (liftK β)
        map_zero' := (hδ_zero_iff (liftK 0)).2 (by
          simp only [hliftK]; exact ⟨0, map_zero _⟩)
        map_add' := fun β1 β2 => by
          apply eq_of_sub_eq_zero
          change δRaw (liftK (β1 + β2)) - (δRaw (liftK β1) + δRaw (liftK β2)) = 0
          rw [← map_add, ← map_sub, hδ_zero_iff]
          refine ⟨0, ?_⟩
          funext n
          simp only [map_zero, Pi.zero_apply, Pi.sub_apply, map_sub, map_add, hliftK, Pi.add_apply, sub_self] }
    let ι : lim1H k →+ Cinf.homology (k + 1) :=
      QuotientAddGroup.lift (ΔH k).range ιPre (fun β hβ => by
        change δRaw (liftK β) = 0
        rw [hδ_zero_iff]
        simpa [hliftK] using hβ)
    have hι_inj : Function.Injective ι := by
      intro x1 x2 hx
      rw [← sub_eq_zero] at hx ⊢
      rw [← map_sub] at hx
      induction h : x1 - x2 using QuotientAddGroup.induction_on with
      | H β =>
        rw [h] at hx
        change δRaw (liftK β) = 0 at hx
        rw [hδ_zero_iff] at hx
        change QuotientAddGroup.mk β = 0
        rw [QuotientAddGroup.eq_zero_iff]
        simpa [hliftK] using hx
    have hι_range : ι.range = (comp (k + 1)).ker := by
      ext z
      constructor
      · rintro ⟨x, rfl⟩
        induction x using QuotientAddGroup.induction_on with
        | H β =>
          change comp (k + 1) (δRaw (liftK β)) = 0
          apply Subtype.ext; funext n
          change (comp (k + 1) ((hSuccEquiv Cinf k).symm (QuotientAddGroup.mk _))).1 n = 0
          rw [hcomp_mk, htoKer_zero (k + 1) n]
          exact ⟨(hΔ_surj k _).choose n, rfl⟩
      · intro hz
        induction h : hSuccEquiv Cinf k z using QuotientAddGroup.induction_on with
        | H c =>
          have hz_eq : z = (hSuccEquiv Cinf k).symm (QuotientAddGroup.mk c) :=
            (hSuccEquiv Cinf k).injective (by rw [(hSuccEquiv Cinf k).apply_symm_apply, h])
          have hbd : ∀ n, ∃ u : (C n).X k, (C n).d k (k + 1) u = c.1.1 n := fun n => by
            have hn := congrFun (congrArg Subtype.val hz) n
            change (comp (k + 1) z).1 n = 0 at hn
            rw [hz_eq, hcomp_mk, htoKer_zero (k + 1) n] at hn
            exact hn
          choose u hu using hbd
          let b : ∀ n, AddMonoidHom.ker ((C n).d k (k + 1)).hom := fun n =>
            ⟨u n - (t n).f k (u (n + 1)), by
              change (C n).d k (k + 1) (u n - (t n).f k (u (n + 1))) = 0
              rw [map_sub, hu n]
              have h1 := ConcreteCategory.congr_hom ((t n).comm k (k + 1)) (u (n + 1))
              rw [show (C n).d k (k + 1) ((t n).f k (u (n + 1))) = (t n).f (k + 1) ((C (n + 1)).d k (k + 1) (u (n + 1))) from h1,
                hu (n + 1), c.1.2 n, sub_self]⟩
          refine ⟨QuotientAddGroup.mk (fun n => toKer k n (b n)), ?_⟩
          change δRaw (liftK (fun n => toKer k n (b n))) = z
          apply eq_of_sub_eq_zero
          have hsame : δRaw (liftK (fun n => toKer k n (b n))) = δRaw b :=
            eq_of_sub_eq_zero (by
              rw [← map_sub, hδ_zero_iff]
              exact ⟨0, by funext n; simp [map_sub, hliftK]⟩)
          rw [hsame, hz_eq]
          -- Compare δRaw b with [c] using u!
          set u' := (hΔ_surj k (fun n => (b n).1)).choose
          have hu' : ∀ n, u' n - (t n).f k (u' (n + 1)) = (b n).1 := (hΔ_surj k (fun n => (b n).1)).choose_spec
          change (hSuccEquiv Cinf k).symm (QuotientAddGroup.mk _) -
            (hSuccEquiv Cinf k).symm (QuotientAddGroup.mk c) = 0
          rw [← AddEquiv.map_sub]
          change (hSuccEquiv Cinf k).symm (QuotientAddGroup.mk (_ - c)) = 0
          rw [AddEquiv.map_eq_zero_iff, QuotientAddGroup.eq_zero_iff]
          refine ⟨⟨fun n => u' n - u n, fun n => ?_⟩, Subtype.ext (funext fun n => by
            change (C n).d k (k + 1) (u' n - u n) = (C n).d k (k + 1) (u' n) - c.1.1 n
            rw [map_sub, hu n])⟩
          rw [map_sub]
          have h1 := hu' n
          have h2 : u n - (t n).f k (u (n + 1)) = (b n).1 := rfl
          exact (eq_of_sub_eq_zero (by
            have : (u' n - u n) - ((t n).f k (u' (n + 1)) - (t n).f k (u (n + 1))) =
              (u' n - (t n).f k (u' (n + 1))) - (u n - (t n).f k (u (n + 1))) := by abel
            rw [this, h1, h2, sub_self])).symm
    have hbij_iff : Function.Bijective (comp (k + 1)) ↔ Subsingleton (lim1H k) := by
      constructor
      · intro hb
        refine ⟨fun x1 x2 => hι_inj (hb.1 ?_)⟩
        have h1 : comp (k + 1) (ι x1) = 0 := by rw [← AddMonoidHom.mem_ker, ← hι_range]; exact ⟨x1, rfl⟩
        have h2 : comp (k + 1) (ι x2) = 0 := by rw [← AddMonoidHom.mem_ker, ← hι_range]; exact ⟨x2, rfl⟩
        exact h1.trans h2.symm
      · intro hsub
        refine ⟨fun x1 x2 hx => ?_, hsurj_comp⟩
        apply eq_of_sub_eq_zero
        have hmem : x1 - x2 ∈ (comp (k + 1)).ker := by
          change comp (k + 1) (x1 - x2) = 0; rw [map_sub, hx, sub_self]
        rw [← hι_range] at hmem
        obtain ⟨y, hy⟩ := hmem
        rw [← hy, Subsingleton.elim y 0, map_zero]
    exact ⟨hsurj_comp, ⟨ι, hι_inj, hι_range⟩, hbij_iff⟩
  · -- Part 2: Mittag-Leffler ⇒ Δ is surjective (Stacks Project Tag 0598)
    intro A _ f
    dsimp only
    let compF : ∀ {m k : ℕ}, m ≤ k → (A k →+ A m) :=
      fun {m k} h => Nat.leRec (AddMonoidHom.id (A m)) (fun {j} _ g => g.comp (f j)) h
    have hcomp_self : ∀ m, compF (le_refl m) = AddMonoidHom.id (A m) := fun m => by
      simp [compF]
    have hcomp_succ : ∀ {m k : ℕ} (h : m ≤ k), compF (Nat.le_succ_of_le h) = (compF h).comp (f k) :=
      fun h => Nat.leRec_succ _ _ h
    have hcomp_step : ∀ {m k : ℕ} (h : m + 1 ≤ k), compF (Nat.le_of_succ_le h) = (f m).comp (compF h) := by
      intro m k h
      induction k with
      | zero => omega
      | succ k' ih =>
        by_cases he : m + 1 = k' + 1
        · obtain rfl : m = k' := Nat.succ.inj he; simp [hcomp_succ, hcomp_self]
        · have hle : m + 1 ≤ k' := by omega
          have h1 := hcomp_succ (Nat.le_of_succ_le hle)
          have h2 := hcomp_succ hle
          rw [h1, h2, ih hle, AddMonoidHom.comp_assoc]
    intro hML b
    choose N hleN hstab using hML
    let S : ∀ m, AddSubgroup (A m) := fun m => (compF (hleN m)).range
    -- Key property 1: for all k ≥ N m, range (compF hmk) = S m
    have hrange_eq : ∀ {m k : ℕ} (hmk : m ≤ k), N m ≤ k → (compF hmk).range = S m :=
      fun hmk hnk => hstab _ _ hmk hnk
    -- Key property 2: f m maps S (m + 1) SURJECTIVELY onto S m!
    have hS_surj : ∀ m, ∀ x ∈ S m, ∃ y ∈ S (m + 1), f m y = x := by
      intro m x hx
      let k := max (N m) (N (m + 1))
      have hmk : m ≤ k := (hleN m).trans (le_max_left _ _)
      have hm1k : m + 1 ≤ k := (hleN (m + 1)).trans (le_max_right _ _)
      rw [← hrange_eq hmk (le_max_left _ _)] at hx
      obtain ⟨z, hz⟩ := hx
      rw [← hz]
      refine ⟨compF hm1k z, ?_, ?_⟩
      · rw [← hrange_eq hm1k (le_max_right _ _)]; exact ⟨z, rfl⟩
      · exact (congrArg (fun φ => φ z) (hcomp_step hm1k)).symm
    -- Key property 3: finite sum q m = ∑_{j ∈ Ico m (N m)} compF_{m, j}(b j) satisfies
    -- q m - f m (q (m + 1)) - b m ∈ S m!
    let q : ∀ m, A m := fun m =>
      ∑ j ∈ Finset.Ico m (N m),
        if h : m ≤ j then compF h (b j) else 0
    have hb'_mem : ∀ m, b m - (q m - f m (q (m + 1))) ∈ S m := by
      intro m
      let M := max (N m) (N (m + 1))
      have hq_ext : ∀ (r : ℕ) (M' : ℕ), N r ≤ M' →
          (∑ j ∈ Finset.Ico r M', if h : r ≤ j then compF h (b j) else 0) - q r ∈ S r := by
        intro r M' hM'
        have hsub : Finset.Ico r (N r) ⊆ Finset.Ico r M' := Finset.Ico_subset_Ico_right hM'
        rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
        refine AddSubgroup.sum_mem _ fun j hj => ?_
        have hge : N r ≤ j := by
          have := Finset.mem_sdiff.1 hj
          have h1 := Finset.mem_Ico.1 this.1
          have h2 := this.2
          rw [Finset.mem_Ico] at h2; omega
        have hrj : r ≤ j := (hleN r).trans hge
        rw [dif_pos hrj, ← hrange_eq hrj hge]
        exact ⟨b j, rfl⟩
      have hM_m : N m ≤ M := le_max_left _ _
      have hM_m1 : N (m + 1) ≤ M := le_max_right _ _
      have h1 := hq_ext m M hM_m
      have h2_raw := hq_ext (m + 1) M hM_m1
      have h2 : f m ((∑ j ∈ Finset.Ico (m + 1) M, if h : m + 1 ≤ j then compF h (b j) else 0) - q (m + 1)) ∈ S m := by
        obtain ⟨y, hy, rfl⟩ := (by
          -- f m maps S (m + 1) into S m!
          have : ∀ w ∈ S (m + 1), f m w ∈ S m := fun w hw => by
            let K := max (N m) (N (m + 1))
            have hK1 : m + 1 ≤ K := (hleN (m + 1)).trans (le_max_right _ _)
            have hK0 : m ≤ K := (hleN m).trans (le_max_left _ _)
            rw [← hrange_eq hK1 (le_max_right _ _)] at hw
            obtain ⟨z, hz⟩ := hw
            rw [← hrange_eq hK0 (le_max_left _ _)]
            exact ⟨z, (congrArg (fun φ => φ z) (hcomp_step hK1)).trans (congrArg (f m) hz)⟩
          exact ⟨_, this _ h2_raw, rfl⟩ : ∃ y, y ∈ S m ∧ y = f m _)
        exact hy
      have htel : (∑ j ∈ Finset.Ico m M, if h : m ≤ j then compF h (b j) else 0) -
          f m (∑ j ∈ Finset.Ico (m + 1) M, if h : m + 1 ≤ j then compF h (b j) else 0) = b m := by
        by_cases hmM : m < M
        · rw [Finset.sum_eq_sum_Ico_succ_bot hmM]
          rw [dif_pos (le_refl m), hcomp_self, AddMonoidHom.id_apply, map_sum]
          have hsum_eq : ∑ j ∈ Finset.Ico (m + 1) M,
              (if h : m ≤ j then compF h (b j) else 0) =
              ∑ j ∈ Finset.Ico (m + 1) M,
              f m (if h : m + 1 ≤ j then compF h (b j) else 0) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hj1 : m + 1 ≤ j := (Finset.mem_Ico.1 hj).1
            rw [dif_pos (Nat.le_of_succ_le hj1), dif_pos hj1]
            exact congrArg (fun φ => φ (b j)) (hcomp_step hj1)
          rw [hsum_eq, add_sub_cancel_right]
        · have he : M = m := by have := hleN m; omega
          -- Since N m ≤ M = m, N m = m, so S m = range id = ⊤!
          have : False := by
            have := hleN (m + 1); omega
          exact absurd this id
      have heq : b m - (q m - f m (q (m + 1))) =
          ((∑ j ∈ Finset.Ico m M, if h : m ≤ j then compF h (b j) else 0) - q m) -
          f m ((∑ j ∈ Finset.Ico (m + 1) M, if h : m + 1 ≤ j then compF h (b j) else 0) - q (m + 1)) := by
        rw [← htel, map_sub]; abel
      rw [heq]
      exact AddSubgroup.sub_mem _ h1 h2
    -- Solve a₂ m - f m (a₂ (m + 1)) = b' m inside S m!
    let b' : ∀ m, A m := fun m => b m - (q m - f m (q (m + 1)))
    have hrec : ∀ m, ∃ s : { x : A m // x ∈ S m }, True := fun m => ⟨⟨0, AddSubgroup.zero_mem _⟩, trivial⟩
    let a2 : ∀ m, { x : A m // x ∈ S m } := fun m =>
      Nat.rec ⟨0, AddSubgroup.zero_mem _⟩
        (fun k prev =>
          have hmem : prev.1 - b' k ∈ S k := AddSubgroup.sub_mem _ prev.2 (hb'_mem k)
          ⟨(hS_surj k _ hmem).choose, (hS_surj k _ hmem).choose_spec.1⟩) m
    refine ⟨fun m => q m + (a2 m).1, fun m => ?_⟩
    have hspec : f m (a2 (m + 1)).1 = (a2 m).1 - b' m :=
      (hS_surj m _ (AddSubgroup.sub_mem _ (a2 m).2 (hb'_mem m))).choose_spec.2
    rw [map_add, hspec]
    dsimp [b']; abel
  · -- Part 3: Explicit counterexample C_n = [ℤ → ZMod (2^n)]
    let obj : ℕ → ℕ → AddCommGrpCat.{0} := fun n q =>
      match q with
      | 0 => AddCommGrpCat.of ℤ
      | 1 => AddCommGrpCat.of (ZMod (2 ^ n))
      | _ + 2 => AddCommGrpCat.of PUnit.{1}
    let diff : ∀ n p : ℕ, obj n p ⟶ obj n (p + 1) := fun n p =>
      match p with
      | 0 => AddCommGrpCat.ofHom (Int.castAddHom (ZMod (2 ^ n)))
      | _ + 1 => 0
    let C : ℕ → CochainComplex AddCommGrpCat.{0} ℕ := fun n =>
      CochainComplex.of (obj n) (diff n) (fun p => by
        cases p with
        | zero => simp [diff]
        | succ p' => simp [diff])
    let t : ∀ n : ℕ, C (n + 1) ⟶ C n := fun n =>
      { f := fun q =>
          match q with
          | 0 => 𝟙 (AddCommGrpCat.of ℤ)
          | 1 => AddCommGrpCat.ofHom (ZMod.castHom (pow_dvd_pow 2 n.le_succ) (ZMod (2 ^ n))).toAddMonoidHom
          | _ + 2 => 𝟙 (AddCommGrpCat.of PUnit.{1})
        comm' := fun p q h => by
          change p + 1 = q at h; subst h
          cases p with
          | zero =>
            apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro x
            change (x : ZMod (2 ^ n)) = ((x : ZMod (2 ^ (n + 1))).cast : ZMod (2 ^ n))
            simp [ZMod.cast_intCast (pow_dvd_pow 2 n.le_succ)]
          | succ p' =>
            simp [C, obj, diff] }
    have hsurj : ∀ n q, Function.Surjective ((t n).f q) := by
      intro n q; cases q with
      | zero => exact Function.surjective_id
      | succ q' =>
        cases q' with
        | zero =>
          intro y
          refine ⟨(y.val : ZMod (2 ^ (n + 1))), ?_⟩
          change (ZMod.castHom (pow_dvd_pow 2 n.le_succ) (ZMod (2 ^ n))) (y.val : ZMod (2 ^ (n + 1))) = y
          simp
        | succ q'' => exact Function.surjective_id
    have hH1_sub : ∀ n : ℕ, Subsingleton ((C n).homology 1) := by
      intro n
      have hsubQ : Subsingleton (AddMonoidHom.ker ((C n).d 1 2).hom ⧸
          ((C n).d 0 1).hom.range.comap (AddMonoidHom.ker ((C n).d 1 2).hom).subtype) :=
        ⟨fun a b => by
          induction a using QuotientAddGroup.induction_on with
          | H x =>
            induction b using QuotientAddGroup.induction_on with
            | H y =>
              rw [QuotientAddGroup.eq]
              have hsurj_d : Function.Surjective ((C n).d 0 1).hom := by
                intro z
                refine ⟨(z.val : ℤ), ?_⟩
                change ((z.val : ℤ) : ZMod (2 ^ n)) = z
                simp
              obtain ⟨w, hw⟩ := hsurj_d (-x.1 + y.1)
              exact ⟨w, hw⟩⟩
      exact ⟨fun a b => (hSuccEquiv (C n) 0).injective (hsubQ.elim _ _)⟩
    refine ⟨C, t, hsurj, hH1_sub, ?_⟩
    intro hsub_inf
    dsimp only at hsub_inf
    let subX : ∀ q : ℕ, AddSubgroup (∀ n, (C n).X q) := fun q =>
      { carrier := { a | ∀ n, (t n).f q (a (n + 1)) = a n }
        zero_mem' := fun _ => map_zero _
        add_mem' := fun ha hb n => (map_add _ _ _).trans (congrArg₂ (· + ·) (ha n) (hb n))
        neg_mem' := fun ha n => (map_neg _ _).trans (congrArg Neg.neg (ha n)) }
    let Cinf : CochainComplex AddCommGrpCat.{0} ℕ :=
      { X := fun q => AddCommGrpCat.of (subX q)
        d := fun p q => AddCommGrpCat.ofHom
          { toFun := fun a => ⟨fun n => (C n).d p q (a.1 n),
              fun n => (congrArg (fun k => k (a.1 (n + 1))) ((t n).comm p q)).symm.trans
                (congrArg ((C n).d p q) (a.2 n))⟩
            map_zero' := Subtype.ext (funext fun _ => map_zero _)
            map_add' := fun _ _ => Subtype.ext (funext fun _ => map_add _ _ _) }
        shape := fun p q h => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun a =>
          Subtype.ext (funext fun n => congrArg (fun k => k (a.1 n)) ((C n).shape p q h)))
        d_comp_d' := fun p q r _ _ => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun a =>
          Subtype.ext (funext fun n => congrArg (fun k => k (a.1 n)) ((C n).d_comp_d p q r))) }
    -- Construct z = ∑_{j, 2 ∣ j} 2^j mod 2^n (so 3 * z (2k) = -1 in ZMod (2^(2k))!)
    let partialNat : ℕ → ℕ := fun n =>
      ∑ j ∈ Finset.range n, if j % 2 = 0 then 2 ^ j else 0
    have hpart_step : ∀ n : ℕ, partialNat (n + 1) = partialNat n + if n % 2 = 0 then 2 ^ n else 0 :=
      fun n => Finset.sum_range_succ _ n
    have hpart_even : ∀ k : ℕ, 3 * partialNat (2 * k) + 1 = 4 ^ k := by
      intro k
      induction k with
      | zero => simp [partialNat]
      | succ k' ih =>
        have h1 : partialNat (2 * (k' + 1)) = partialNat (2 * k') + 4 ^ k' := by
          rw [show 2 * (k' + 1) = (2 * k' + 1) + 1 by omega, hpart_step, hpart_step]
          have he : (2 * k') % 2 = 0 := by omega
          have ho : ¬ ((2 * k' + 1) % 2 = 0) := by omega
          simp [he, pow_mul]
        rw [h1]; omega
    let z : Cinf.X 1 :=
      ⟨fun n => (partialNat n : ZMod (2 ^ n)), fun n => by
        change (ZMod.castHom (pow_dvd_pow 2 n.le_succ) (ZMod (2 ^ n))) (partialNat (n + 1) : ZMod (2 ^ (n + 1))) =
          (partialNat n : ZMod (2 ^ n))
        rw [ZMod.castHom_apply, ZMod.cast_natCast (pow_dvd_pow 2 n.le_succ), hpart_step]
        push_cast
        split_ifs
        · have h2n : ((2 ^ n : ℕ) : ZMod (2 ^ n)) = 0 := ZMod.natCast_self _
          push_cast at h2n; rw [h2n, add_zero]
        · simp⟩
    have hz_ker : (Cinf.d 1 2) z = 0 := Subtype.ext (funext fun n => by
      change (C n).d 1 2 (z.1 n) = 0
      rw [show (C n).d 1 2 = 0 from rfl])
    have hq_zero : (hSuccEquiv Cinf 0).symm (QuotientAddGroup.mk ⟨z, hz_ker⟩) = 0 :=
      Subsingleton.elim _ _
    rw [AddEquiv.map_eq_zero_iff, QuotientAddGroup.eq_zero_iff] at hq_zero
    obtain ⟨x, hx⟩ := hq_zero
    let x0 : ℤ := x.1 0
    have hx_const : ∀ n : ℕ, x.1 n = x0 := fun n => by
      induction n with
      | zero => rfl
      | succ n' ih =>
        have hc : x.1 (n' + 1) = x.1 n' := x.2 n'
        exact hc.trans ih
    have hdvd : ∀ k : ℕ, (2 ^ (2 * k) : ℤ) ∣ 3 * x0 + 1 := by
      intro k
      have hk := congrFun (congrArg Subtype.val hx) (2 * k)
      have hx2k : (x0 : ZMod (2 ^ (2 * k))) = (partialNat (2 * k) : ZMod (2 ^ (2 * k))) := by
        change ((C (2 * k)).d 0 1) (x.1 (2 * k)) = (partialNat (2 * k) : ZMod (2 ^ (2 * k))) at hk
        rw [hx_const (2 * k)] at hk
        exact hk
      have hcast : ((3 * x0 + 1 : ℤ) : ZMod (2 ^ (2 * k))) = 0 := by
        push_cast; rw [hx2k]
        have h1 : ((3 : ZMod (2 ^ (2 * k))) * (partialNat (2 * k) : ZMod (2 ^ (2 * k))) + 1) =
            ((3 * partialNat (2 * k) + 1 : ℕ) : ZMod (2 ^ (2 * k))) := by push_cast; rfl
        rw [h1, hpart_even k, show 4 ^ k = 2 ^ (2 * k) by rw [pow_mul]; norm_num, ZMod.natCast_self]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (3 * x0 + 1) (2 ^ (2 * k))).1 hcast
    have hne : (3 * x0 + 1 : ℤ) ≠ 0 := by omega
    let k := (3 * x0 + 1).natAbs + 1
    have hpos : 0 < (3 * x0 + 1).natAbs := Int.natAbs_pos.2 hne
    have hle : 2 ^ (2 * k) ≤ (3 * x0 + 1).natAbs :=
      Nat.le_of_dvd hpos (Int.natCast_dvd_natCast.1 (by simpa [Int.dvd_natAbs] using hdvd k))
    have hgt : (3 * x0 + 1).natAbs < 2 ^ (2 * k) := by
      have h1 : k < 2 ^ k := Nat.lt_two_pow_self
      have h2 : 2 ^ k ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    omega
