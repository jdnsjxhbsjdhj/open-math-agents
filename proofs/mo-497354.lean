import OMAStatements.S_mo_497354

noncomputable section

open CategoryTheory CategoryTheory.Limits OMA.S_mo_497354

namespace Mo497354

universe u

private lemma castAddEquiv_apply_castAddEquiv {α : ℤ → Type u} [∀ n, AddCommGroup (α n)]
    {i j k : ℤ} (h1 : i = j) (h2 : j = k) (x : α i) :
    castAddEquiv (α := α) h2 (castAddEquiv (α := α) h1 x) =
      castAddEquiv (α := α) (h1.trans h2) x := by
  subst h1; subst h2; rfl

private lemma castAddEquiv_refl {α : ℤ → Type u} [∀ n, AddCommGroup (α n)]
    {i : ℤ} (h : i = i) (x : α i) :
    castAddEquiv (α := α) h x = x := by
  rfl

private lemma map_castAddEquiv {C D : ZComplex.{u}} (f : ZComplexHom C D)
    {i j : ℤ} (h : i = j) (x : C.X i) :
    f.map j (castAddEquiv (α := C.X) h x) = castAddEquiv (α := D.X) h (f.map i x) := by
  subst h; rfl

private lemma map_dPrev {C D : ZComplex.{u}} (f : ZComplexHom C D) (n : ℤ) (x : C.X (n - 1)) :
    f.map n (C.dPrev n x) = D.dPrev n (f.map (n - 1) x) := by
  unfold ZComplex.dPrev
  simp only [AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom, Function.comp_apply]
  rw [map_castAddEquiv f (sub_add_cancel n 1) (C.d (n - 1) x), f.comm (n - 1) x]

private lemma d_dPrev {C : ZComplex.{u}} (n : ℤ) (x : C.X (n - 1)) :
    C.d n (C.dPrev n x) = 0 := by
  unfold ZComplex.dPrev
  simp only [AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom, Function.comp_apply]
  have hc : ∀ (k : ℤ) (hk : n - 1 + 1 = k) (y : C.X (n - 1 + 1)),
      C.d k (castAddEquiv (α := C.X) hk y) =
        castAddEquiv (α := C.X) (congrArg (· + 1) hk) (C.d (n - 1 + 1) y) := by
    rintro _ rfl y; rfl
  rw [hc n (sub_add_cancel n 1) (C.d (n - 1) x), C.d_sq (n - 1) x, map_zero]

private lemma dPrev_dPrev {C : ZComplex.{u}} (n : ℤ) (x : C.X (n - 1 - 1)) :
    C.dPrev n (C.dPrev (n - 1) x) = 0 := by
  change castAddEquiv (α := C.X) (sub_add_cancel n 1) (C.d (n - 1) (C.dPrev (n - 1) x)) = 0
  rw [d_dPrev (n - 1) x, map_zero]

-- Basic filtered-colimit helpers for ComplexDiagram
private def ιD {I : Type u} [SmallCategory I] [IsFiltered I]
    (D : ComplexDiagram.{u} I) (i : I) (n : ℤ) : (D.obj i).X n →+ (colimComplex D).X n :=
  ((D.colimCocone n).ι.app i).hom

private def isColimit_forget {I : Type u} [SmallCategory I] [IsFiltered I]
    (D : ComplexDiagram.{u} I) (n : ℤ) :
    IsColimit ((forget AddCommGrpCat.{u}).mapCocone (D.colimCocone n)) :=
  isColimitOfPreserves (forget AddCommGrpCat.{u})
    (AddCommGrpCat.FilteredColimits.colimitCoconeIsColimit.{u, u} (D.degreeFunctor n))

private lemma colim_exists_rep {I : Type u} [SmallCategory I] [IsFiltered I]
    (D : ComplexDiagram.{u} I) (n : ℤ) (x : (colimComplex D).X n) :
    ∃ (i : I) (y : (D.obj i).X n), ιD D i n y = x := by
  obtain ⟨i, y, hy⟩ := Types.jointly_surjective_of_isColimit (isColimit_forget D n) x
  exact ⟨i, y, hy⟩

private lemma colim_eq_iff {I : Type u} [SmallCategory I] [IsFiltered I]
    (D : ComplexDiagram.{u} I) (n : ℤ) {i j : I} (x : (D.obj i).X n) (y : (D.obj j).X n) :
    ιD D i n x = ιD D j n y ↔
      ∃ (k : I) (α : i ⟶ k) (β : j ⟶ k), (D.map α).map n x = (D.map β).map n y := by
  exact Types.FilteredColimit.isColimit_eq_iff
    (D.degreeFunctor n ⋙ forget AddCommGrpCat.{u}) (isColimit_forget D n) (xi := x) (xj := y)

private lemma colim_eq_zero_iff {I : Type u} [SmallCategory I] [IsFiltered I]
    (D : ComplexDiagram.{u} I) (n : ℤ) {i : I} (x : (D.obj i).X n) :
    ιD D i n x = 0 ↔ ∃ (j : I) (α : i ⟶ j), (D.map α).map n x = 0 := by
  have h0 : (0 : (colimComplex D).X n) = ιD D i n 0 := (map_zero _).symm
  rw [h0]
  have h : ιD D i n x = ιD D i n 0 ↔
      ∃ (j : I) (α : i ⟶ j), (D.map α).map n x = (D.map α).map n 0 :=
    Types.FilteredColimit.isColimit_eq_iff' (isColimit_forget D n) x (0 : (D.obj i).X n)
  simpa [map_zero] using h

private lemma ιD_naturality {I : Type u} [SmallCategory I] [IsFiltered I]
    (D : ComplexDiagram.{u} I) {i j : I} (α : i ⟶ j) (n : ℤ) (x : (D.obj i).X n) :
    ιD D j n ((D.map α).map n x) = ιD D i n x :=
  ConcreteCategory.congr_hom ((D.colimCocone n).ι.naturality α) x

private lemma colimComplex_d_ιD {I : Type u} [SmallCategory I] [IsFiltered I]
    (D : ComplexDiagram.{u} I) (i : I) (n : ℤ) (x : (D.obj i).X n) :
    (colimComplex D).d n (ιD D i n x) = ιD D i (n + 1) ((D.obj i).d n x) := by
  change (colimLift D D n (n + 1) (fun i => (D.obj i).d n)
      (fun α y => ((D.map α).comm n y).symm)) (((D.colimCocone n).ι.app i) x) = _
  have hfac :=
    (AddCommGrpCat.FilteredColimits.colimitCoconeIsColimit.{u, u} (D.degreeFunctor n)).fac
      { pt := (D.colimCocone (n + 1)).pt
        ι := {
          app := fun j => AddCommGrpCat.ofHom ((D.obj j).d n) ≫ (D.colimCocone (n + 1)).ι.app j
          naturality := fun j k α => by
            dsimp
            have hnat := (D.colimCocone (n + 1)).ι.naturality α
            ext y
            change (D.colimCocone (n + 1)).ι.app k ((D.obj k).d n ((D.map α).map n y)) =
              (D.colimCocone (n + 1)).ι.app j ((D.obj j).d n y)
            rw [← (D.map α).comm n y]
            exact ConcreteCategory.congr_hom hnat ((D.obj j).d n y) } } i
  exact ConcreteCategory.congr_hom hfac x

private def colimIn {I : Type u} [SmallCategory I] [IsFiltered I]
    (D : ComplexDiagram.{u} I) (i : I) : ZComplexHom (D.obj i) (colimComplex D) where
  map n := ιD D i n
  comm n x := (colimComplex_d_ιD D i n x).symm

private lemma colimComplex_dPrev_ιD {I : Type u} [SmallCategory I] [IsFiltered I]
    (D : ComplexDiagram.{u} I) (i : I) (n : ℤ) (x : (D.obj i).X (n - 1)) :
    (colimComplex D).dPrev n (ιD D i (n - 1) x) = ιD D i n ((D.obj i).dPrev n x) :=
  (map_dPrev (colimIn D i) n x).symm

private lemma colimMap_ιD {I : Type u} [SmallCategory I] [IsFiltered I]
    {D E : ComplexDiagram.{u} I} (ψ : DiagramHom D E) (i : I) (n : ℤ) (x : (D.obj i).X n) :
    (colimMap ψ).map n (ιD D i n x) = ιD E i n ((ψ.app i).map n x) := by
  have hfac :=
    (AddCommGrpCat.FilteredColimits.colimitCoconeIsColimit.{u, u} (D.degreeFunctor n)).fac
      { pt := (E.colimCocone n).pt
        ι := {
          app := fun j => AddCommGrpCat.ofHom ((ψ.app j).map n) ≫ (E.colimCocone n).ι.app j
          naturality := fun j k α => by
            dsimp
            have hnat := (E.colimCocone n).ι.naturality α
            ext y
            change (E.colimCocone n).ι.app k ((ψ.app k).map n ((D.map α).map n y)) =
              (E.colimCocone n).ι.app j ((ψ.app j).map n y)
            rw [ψ.naturality α n y]
            exact ConcreteCategory.congr_hom hnat ((ψ.app j).map n y) } } i
  exact ConcreteCategory.congr_hom hfac x

private lemma coneShift_dPrev {A B : ZComplex.{u}} (f : ZComplexHom A B) (n : ℤ)
    (u : A.X (n - 1)) (v : B.X (n - 1 - 1)) :
    (coneShiftComplex f).dPrev n (u, v) =
      (A.dPrev n u, f.map (n - 1) u - B.dPrev (n - 1) v) := by
  have hcast : ∀ (k : ℤ) (hk : n - 1 + 1 = k) (a : A.X (n - 1 + 1)) (b : B.X (n - 1 + 1 - 1)),
      castAddEquiv (α := (coneShiftComplex f).X) hk (a, b) =
        (castAddEquiv (α := A.X) hk a,
          castAddEquiv (α := B.X) (congrArg (· - 1) hk) b) := by
    rintro _ rfl a b; rfl
  change castAddEquiv (α := (coneShiftComplex f).X) (sub_add_cancel n 1)
      (A.d (n - 1) u,
        castAddEquiv (α := B.X) (add_sub_cancel_right (n - 1) 1).symm
          (f.map (n - 1) u - B.dPrev (n - 1) v)) =
      (castAddEquiv (α := A.X) (sub_add_cancel n 1) (A.d (n - 1) u),
        f.map (n - 1) u - B.dPrev (n - 1) v)
  rw [hcast n (sub_add_cancel n 1), castAddEquiv_apply_castAddEquiv, castAddEquiv_refl]

private lemma cohomologyMap_eq_zero_iff {C D : ZComplex.{u}} (f : ZComplexHom C D) (n : ℤ)
    (z : C.cocycles n) :
    f.cohomologyMap n (QuotientAddGroup.mk z) = 0 ↔
      ∃ y : D.X (n - 1), D.dPrev n y = f.map n z.1 := by
  change QuotientAddGroup.mk (⟨f.map n z.1, _⟩ : D.cocycles n) = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
  rfl

private lemma cohomologyMap_mk_eq_iff {C : ZComplex.{u}} (n : ℤ) (z₁ z₂ : C.cocycles n) :
    (QuotientAddGroup.mk z₁ : C.Cohomology n) = QuotientAddGroup.mk z₂ ↔
      ∃ y : C.X (n - 1), C.dPrev n y = z₁.1 - z₂.1 := by
  rw [← sub_eq_zero]
  have hsub : (QuotientAddGroup.mk z₁ : C.Cohomology n) - QuotientAddGroup.mk z₂ =
      QuotientAddGroup.mk (z₁ - z₂) := rfl
  rw [hsub, QuotientAddGroup.eq_zero_iff]
  rfl

-- Part 1: colimMap (kerToConeShiftDiagram φ) is a quasi-isomorphism under Lemma 1.9
private lemma kerToConeShift_colim_isQuasiIso {I : Type u} [SmallCategory I] [IsFiltered I]
    (A B : ComplexDiagram.{u} I) (φ : DiagramHom A B)
    (h19 : ∀ (i : I) (j : ℤ) (x : (B.obj i).X j),
      ∃ (i' : I) (α : i ⟶ i') (y : (A.obj i').X j),
        (φ.app i').map j y = (B.map α).map j x) :
    IsQuasiIso (colimMap (kerToConeShiftDiagram φ)) := by
  intro n
  let K := kerDiagram φ
  let C := coneShiftDiagram φ
  let f := colimMap (kerToConeShiftDiagram φ)
  constructor
  · -- Injective
    rw [injective_iff_map_eq_zero]
    intro q hq
    induction q using QuotientAddGroup.induction_on with
    | H z =>
      rw [cohomologyMap_eq_zero_iff] at hq
      rcases hq with ⟨y, hy⟩
      obtain ⟨i, a, ha⟩ := colim_exists_rep K n z.1
      obtain ⟨j, p, hp⟩ := colim_exists_rep C (n - 1) y
      have heq : ιD C i n (a.1, 0) = ιD C j n ((C.obj j).dPrev n p) := by
        calc ιD C i n (a.1, 0)
            = f.map n (ιD K i n a) := (colimMap_ιD (kerToConeShiftDiagram φ) i n a).symm
          _ = f.map n z.1 := by rw [ha]
          _ = (colimComplex C).dPrev n y := hy.symm
          _ = (colimComplex C).dPrev n (ιD C j (n - 1) p) := by rw [hp]
          _ = ιD C j n ((C.obj j).dPrev n p) := colimComplex_dPrev_ιD C j n p
      obtain ⟨k, α, β, hαβ⟩ := (colim_eq_iff C n _ _).mp heq
      rw [map_dPrev (C.map β) n p] at hαβ
      let u' : (A.obj k).X (n - 1) := (A.map β).map (n - 1) p.1
      let v' : (B.obj k).X (n - 1 - 1) := (B.map β).map (n - 1 - 1) p.2
      have hpair : ((A.map α).map n a.1, (0 : (B.obj k).X (n - 1))) =
          ((A.obj k).dPrev n u', (φ.app k).map (n - 1) u' - (B.obj k).dPrev (n - 1) v') := by
        change ((A.map α).map n a.1, (B.map α).map (n - 1) 0) =
            (coneShiftComplex (φ.app k)).dPrev n (u', v') at hαβ
        rw [map_zero, coneShift_dPrev] at hαβ
        exact hαβ
      have hfst : (A.map α).map n a.1 = (A.obj k).dPrev n u' := congrArg Prod.fst hpair
      have hsnd : (φ.app k).map (n - 1) u' = (B.obj k).dPrev (n - 1) v' :=
        (sub_eq_zero.mp (congrArg Prod.snd hpair).symm)
      obtain ⟨k', γ, w, hw⟩ := h19 k (n - 1 - 1) v'
      let u'' : (A.obj k').X (n - 1) := (A.map γ).map (n - 1) u' - (A.obj k').dPrev (n - 1) w
      have hu''_ker : (φ.app k').map (n - 1) u'' = 0 := by
        dsimp only [u'']
        rw [map_sub, φ.naturality γ (n - 1) u', hsnd, map_dPrev (φ.app k') (n - 1) w,
          hw, map_dPrev (B.map γ) (n - 1) v', sub_self]
      let uKer : (K.obj k').X (n - 1) := ⟨u'', hu''_ker⟩
      rw [QuotientAddGroup.eq_zero_iff]
      refine ⟨ιD K k' (n - 1) uKer, ?_⟩
      change (colimComplex K).dPrev n (ιD K k' (n - 1) uKer) = z.1
      rw [colimComplex_dPrev_ιD K k' n uKer, ← ha]
      have hdKer : (K.obj k').dPrev n uKer = (K.map (α ≫ γ)).map n a := by
        apply Subtype.ext
        have h1 : ((K.obj k').dPrev n uKer).1 = (A.obj k').dPrev n u'' := by
          unfold ZComplex.dPrev
          simp only [AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom, Function.comp_apply]
          have hc : ∀ (m : ℤ) (hm : n - 1 + 1 = m) (x : (K.obj k').X (n - 1 + 1)),
              (castAddEquiv (α := (K.obj k').X) hm x).1 =
                castAddEquiv (α := (A.obj k').X) hm x.1 := by
            rintro _ rfl x; rfl
          exact hc n (sub_add_cancel n 1) ((K.obj k').d (n - 1) uKer)
        rw [h1]
        dsimp only [u'']
        rw [map_sub, dPrev_dPrev, sub_zero, ← map_dPrev (A.map γ) n u', ← hfst]
        exact (A.map_comp α γ n a.1).symm
      rw [hdKer, ιD_naturality K (α ≫ γ) n a]
  · -- Surjective
    intro q
    induction q using QuotientAddGroup.induction_on with
    | H c =>
      obtain ⟨i, p, hp⟩ := colim_exists_rep C n c.1
      have hd0 : ιD C i (n + 1) ((C.obj i).d n p) = 0 := by
        rw [← colimComplex_d_ιD C i n p, hp]
        exact c.2
      obtain ⟨j, α, hα⟩ := (colim_eq_zero_iff C (n + 1) _).mp hd0
      rw [(C.map α).comm n p] at hα
      let a' : (A.obj j).X n := (A.map α).map n p.1
      let b' : (B.obj j).X (n - 1) := (B.map α).map (n - 1) p.2
      have hda' : (A.obj j).d n a' = 0 := congrArg Prod.fst hα
      have hφa' : (φ.app j).map n a' = (B.obj j).dPrev n b' := by
        have h2 := congrArg Prod.snd hα
        change castAddEquiv (α := (B.obj j).X) (add_sub_cancel_right n 1).symm
            ((φ.app j).map n a' - (B.obj j).dPrev n b') = 0 at h2
        have h3 : (φ.app j).map n a' - (B.obj j).dPrev n b' = 0 :=
          (castAddEquiv (α := (B.obj j).X) (add_sub_cancel_right n 1).symm).injective
            (by simpa using h2)
        exact sub_eq_zero.mp h3
      obtain ⟨k, β, w, hw⟩ := h19 j (n - 1) b'
      let a'' : (A.obj k).X n := (A.map β).map n a' - (A.obj k).dPrev n w
      have ha''_ker : (φ.app k).map n a'' = 0 := by
        dsimp only [a'']
        rw [map_sub, φ.naturality β n a', hφa', map_dPrev (φ.app k) n w,
          hw, map_dPrev (B.map β) n b', sub_self]
      let aKer : (K.obj k).X n := ⟨a'', ha''_ker⟩
      have haKer_cocyc : (K.obj k).d n aKer = 0 := by
        apply Subtype.ext
        change (A.obj k).d n a'' = 0
        dsimp only [a'']
        rw [map_sub, ← (A.map β).comm n a', hda', map_zero, d_dPrev, sub_self]
      let z : (colimComplex K).cocycles n :=
        ⟨ιD K k n aKer, by
          change (colimComplex K).d n (ιD K k n aKer) = 0
          rw [colimComplex_d_ιD K k n aKer, haKer_cocyc, map_zero]⟩
      refine ⟨QuotientAddGroup.mk z, ?_⟩
      change (QuotientAddGroup.mk ⟨f.map n z.1, _⟩ : (colimComplex C).Cohomology n) =
        QuotientAddGroup.mk c
      rw [cohomologyMap_mk_eq_iff]
      refine ⟨ιD C k (n - 1) (-w, 0), ?_⟩
      rw [colimComplex_dPrev_ιD C k n (-w, 0)]
      have hfz : f.map n z.1 = ιD C k n (a'', 0) :=
        colimMap_ιD (kerToConeShiftDiagram φ) k n aKer
      have hc1 : c.1 = ιD C k n ((A.map β).map n a', (B.map β).map (n - 1) b') := by
        calc c.1 = ιD C i n p := hp.symm
          _ = ιD C j n ((C.map α).map n p) := (ιD_naturality C α n p).symm
          _ = ιD C k n ((C.map β).map n ((C.map α).map n p)) := (ιD_naturality C β n _).symm
          _ = ιD C k n ((A.map β).map n a', (B.map β).map (n - 1) b') := rfl
      let p1 : (C.obj k).X n := (a'', 0)
      let p2 : (C.obj k).X n := ((A.map β).map n a', (B.map β).map (n - 1) b')
      let q0 : (C.obj k).X (n - 1) := (-w, 0)
      change ιD C k n ((C.obj k).dPrev n q0) = f.map n z.1 - c.1
      rw [hfz, hc1]
      change ιD C k n ((C.obj k).dPrev n q0) = ιD C k n p1 - ιD C k n p2
      rw [← (ιD C k n).map_sub p1 p2]
      congr 1
      change (coneShiftComplex (φ.app k)).dPrev n (-w, 0) =
        (a'', 0) - ((A.map β).map n a', (B.map β).map (n - 1) b')
      rw [coneShift_dPrev]
      apply Prod.ext
      · change (A.obj k).dPrev n (-w) = a'' - (A.map β).map n a'
        dsimp only [a'']
        rw [map_neg]
        abel
      · change (φ.app k).map (n - 1) (-w) - (B.obj k).dPrev (n - 1) 0 = 0 - (B.map β).map (n - 1) b'
        rw [map_neg, map_zero, sub_zero, hw, zero_sub]

-- Part 2: colimIn is a quasi-isomorphism when all transition maps are quasi-isomorphisms
private lemma colimIn_isQuasiIso {I : Type u} [SmallCategory I] [IsFiltered I]
    (D : ComplexDiagram.{u} I)
    (hqi : ∀ {i j : I} (α : i ⟶ j), IsQuasiIso (D.map α)) (i₀ : I) :
    IsQuasiIso (colimIn D i₀) := by
  intro n
  have hcomp_coh : ∀ {i j : I} (α : i ⟶ j) (q : (D.obj i).Cohomology n),
      (colimIn D j).cohomologyMap n ((D.map α).cohomologyMap n q) =
        (colimIn D i).cohomologyMap n q := by
    intro i j α q
    induction q using QuotientAddGroup.induction_on with
    | H z =>
      change (QuotientAddGroup.mk ⟨ιD D j n ((D.map α).map n z.1), _⟩ : (colimComplex D).Cohomology n) =
        QuotientAddGroup.mk ⟨ιD D i n z.1, _⟩
      congr 1
      apply Subtype.ext
      exact ιD_naturality D α n z.1
  constructor
  · -- Injective
    rw [injective_iff_map_eq_zero]
    intro q hq
    induction q using QuotientAddGroup.induction_on with
    | H z =>
      rw [cohomologyMap_eq_zero_iff] at hq
      rcases hq with ⟨y, hy⟩
      obtain ⟨j, y₀, hy₀⟩ := colim_exists_rep D (n - 1) y
      have heq : ιD D i₀ n z.1 = ιD D j n ((D.obj j).dPrev n y₀) := by
        calc ιD D i₀ n z.1 = (colimComplex D).dPrev n y := hy.symm
          _ = (colimComplex D).dPrev n (ιD D j (n - 1) y₀) := by rw [hy₀]
          _ = ιD D j n ((D.obj j).dPrev n y₀) := colimComplex_dPrev_ιD D j n y₀
      obtain ⟨k, α, β, hαβ⟩ := (colim_eq_iff D n _ _).mp heq
      have h0 : (D.map α).cohomologyMap n (QuotientAddGroup.mk z) = 0 := by
        rw [cohomologyMap_eq_zero_iff]
        refine ⟨(D.map β).map (n - 1) y₀, ?_⟩
        rw [← map_dPrev (D.map β) n y₀, ← hαβ]
      exact (hqi α n).1 (by rw [h0, map_zero])
  · -- Surjective
    intro q
    induction q using QuotientAddGroup.induction_on with
    | H c =>
      obtain ⟨i, x, hx⟩ := colim_exists_rep D n c.1
      have hd0 : ιD D i (n + 1) ((D.obj i).d n x) = 0 := by
        rw [← colimComplex_d_ιD D i n x, hx]
        exact c.2
      obtain ⟨j, α, hα⟩ := (colim_eq_zero_iff D (n + 1) _).mp hd0
      rw [(D.map α).comm n x] at hα
      let x' : (D.obj j).cocycles n := ⟨(D.map α).map n x, hα⟩
      let k : I := IsFiltered.max i₀ j
      let β₁ : i₀ ⟶ k := IsFiltered.leftToMax i₀ j
      let β₂ : j ⟶ k := IsFiltered.rightToMax i₀ j
      obtain ⟨q₀, hq₀⟩ := (hqi β₁ n).2 ((D.map β₂).cohomologyMap n (QuotientAddGroup.mk x'))
      refine ⟨q₀, ?_⟩
      calc (colimIn D i₀).cohomologyMap n q₀
          = (colimIn D k).cohomologyMap n ((D.map β₁).cohomologyMap n q₀) := (hcomp_coh β₁ q₀).symm
        _ = (colimIn D k).cohomologyMap n ((D.map β₂).cohomologyMap n (QuotientAddGroup.mk x')) := by rw [hq₀]
        _ = (colimIn D j).cohomologyMap n (QuotientAddGroup.mk x') := hcomp_coh β₂ _
        _ = QuotientAddGroup.mk c := by
            change (QuotientAddGroup.mk ⟨ιD D j n ((D.map α).map n x), _⟩ : (colimComplex D).Cohomology n) =
              QuotientAddGroup.mk c
            congr 1
            apply Subtype.ext
            change ιD D j n ((D.map α).map n x) = c.1
            rw [ιD_naturality D α n x, hx]

end Mo497354

theorem OMA.solution : type_of% @OMA.S_mo_497354.main := by
  intro I _ _ A B φ h19 hqi i₀
  have h1 : IsQuasiIso (colimMap (kerToConeShiftDiagram φ)) :=
    Mo497354.kerToConeShift_colim_isQuasiIso A B φ h19
  have h2 : IsQuasiIso (Mo497354.colimIn (coneShiftDiagram φ) i₀) :=
    Mo497354.colimIn_isQuasiIso (coneShiftDiagram φ) hqi i₀
  refine ⟨h1, fun n => ?_⟩
  let e1 : (coneShiftComplex (φ.app i₀)).Cohomology n ≃+
      (colimComplex (coneShiftDiagram φ)).Cohomology n :=
    AddEquiv.ofBijective ((Mo497354.colimIn (coneShiftDiagram φ) i₀).cohomologyMap n) (h2 n)
  let e2 : (colimComplex (kerDiagram φ)).Cohomology n ≃+
      (colimComplex (coneShiftDiagram φ)).Cohomology n :=
    AddEquiv.ofBijective ((colimMap (kerToConeShiftDiagram φ)).cohomologyMap n) (h1 n)
  exact ⟨e1.trans e2.symm⟩
