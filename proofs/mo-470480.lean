import OMAStatements.S_mo_470480

/-!
Source: https://mathoverflow.net/questions/470480
Credit: @Student, @Kay0k1

Conduche fibrations, Grothendieck (Cartesian) fibrations, discrete Conduche
fibrations, and their stability under composition and base change.

Proved:
1. Every identity functor is a discrete Conduche fibration.
2. Every discrete Conduche fibration is a Conduche fibration.
3. Closure of discrete Conduche fibrations under functor composition.
4. Closure of discrete Conduche fibrations under strict pullback along any
   functor F : C -> B.
5. Every Cartesian (Grothendieck) fibration is a Conduche fibration (length-1
   zigzag in the middle fiber).

Scope caveat: Formalizes the categorical Conduche, discrete Conduche, and
Cartesian fibration foundations. Does not construct full pseudo-double
limits or colimits from Grandis-Pare (2007).
-/

open CategoryTheory OMA.S_mo_470480

universe v₁ v₂ v₃ u₁ u₂ u₃

private lemma strictFactLift_ext {E : Type u₁} [Category.{v₁} E] {B : Type u₂} [Category.{v₂} B]
    {p : E ⥤ B} {x z : E} {e : x ⟶ z} {b : B}
    {f : p.obj x ⟶ b} {g : b ⟶ p.obj z}
    {L₁ L₂ : StrictFactLift p e f g}
    (hm : L₁.mid = L₂.mid)
    (hl : L₁.left ≫ eqToHom hm = L₂.left)
    (hr : eqToHom hm.symm ≫ L₁.right = L₂.right) :
    L₁ = L₂ := by
  cases L₁ with
  | mk m₁ eq₁ l₁ r₁ c₁ ml₁ mr₁ =>
    cases L₂ with
    | mk m₂ eq₂ l₂ r₂ c₂ ml₂ mr₂ =>
      dsimp at hm hl hr
      subst hm
      simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hl hr
      subst hl; subst hr
      rfl

private lemma strictFactLift_left_eq {E : Type u₁} [Category.{v₁} E] {B : Type u₂} [Category.{v₂} B]
    {p : E ⥤ B} {x z : E} {e : x ⟶ z} {b : B}
    {f : p.obj x ⟶ b} {g : b ⟶ p.obj z}
    {L₁ L₂ : StrictFactLift p e f g} (h : L₁ = L₂) :
    L₁.left ≫ eqToHom (congrArg StrictFactLift.mid h) = L₂.left := by
  subst h; simp

private lemma strictFactLift_right_eq {E : Type u₁} [Category.{v₁} E] {B : Type u₂} [Category.{v₂} B]
    {p : E ⥤ B} {x z : E} {e : x ⟶ z} {b : B}
    {f : p.obj x ⟶ b} {g : b ⟶ p.obj z}
    {L₁ L₂ : StrictFactLift p e f g} (h : L₁ = L₂) :
    eqToHom (congrArg StrictFactLift.mid h.symm) ≫ L₁.right = L₂.right := by
  subst h; simp

theorem OMA.solution : type_of% @OMA.S_mo_470480.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro B _ x z e b f g he
    dsimp at he f g
    refine ⟨⟨⟨b, rfl, f, g, ?_, ?_, ?_⟩⟩, ?_⟩
    · simpa using he.symm
    · simp
    · simp
    · intro L₁ L₂
      have hm1 : L₁.mid = b := L₁.obj_eq
      have hm2 : L₂.mid = b := L₂.obj_eq
      have hm : L₁.mid = L₂.mid := hm1.trans hm2.symm
      refine strictFactLift_ext hm ?_ ?_
      · have h1 := L₁.map_left
        have h2 := L₂.map_left
        dsimp at h1 h2
        rw [h1, h2]
        simp
      · have h1 := L₁.map_right
        have h2 := L₂.map_right
        dsimp at h1 h2
        rw [h1, h2]
        simp
  · intro E _ B _ p hd x z e b f g he
    obtain ⟨hne, huniq⟩ := hd e f g he
    refine ⟨hne, fun L₁ L₂ => ?_⟩
    rw [huniq L₁ L₂]
    exact Relation.EqvGen.refl L₂
  · intro E _ D _ B _ p q hdp hdq x z e b f g he
    dsimp at he
    have he' : q.map (p.map e) = f ≫ g := by simpa using he
    obtain ⟨⟨Lq⟩, hLq_uniq⟩ := hdq (p.map e) f g he'
    obtain ⟨⟨Lp⟩, hLp_uniq⟩ := hdp e Lq.left Lq.right Lq.comp_eq.symm
    have hobj : (p ⋙ q).obj Lp.mid = b := by
      change q.obj (p.obj Lp.mid) = b
      rw [Lp.obj_eq, Lq.obj_eq]
    refine ⟨⟨⟨Lp.mid, hobj, Lp.left, Lp.right, Lp.comp_eq, ?_, ?_⟩⟩, ?_⟩
    · change q.map (p.map Lp.left) = f ≫ eqToHom hobj.symm
      rw [Lp.map_left, Functor.map_comp, Lq.map_left, eqToHom_map]
      simp [Category.assoc]
    · change q.map (p.map Lp.right) = eqToHom hobj ≫ g
      rw [Lp.map_right, Functor.map_comp, Lq.map_right, eqToHom_map]
      simp [Category.assoc]
    · intro L₁ L₂
      let Q₁ : StrictFactLift q (p.map e) f g :=
        { mid := p.obj L₁.mid
          obj_eq := L₁.obj_eq
          left := p.map L₁.left
          right := p.map L₁.right
          comp_eq := by rw [← Functor.map_comp, L₁.comp_eq]
          map_left := L₁.map_left
          map_right := L₁.map_right }
      let Q₂ : StrictFactLift q (p.map e) f g :=
        { mid := p.obj L₂.mid
          obj_eq := L₂.obj_eq
          left := p.map L₂.left
          right := p.map L₂.right
          comp_eq := by rw [← Functor.map_comp, L₂.comp_eq]
          map_left := L₂.map_left
          map_right := L₂.map_right }
      have hQ : Q₁ = Q₂ := hLq_uniq Q₁ Q₂
      have hmD : p.obj L₁.mid = p.obj L₂.mid := congrArg StrictFactLift.mid hQ
      let L₁' : StrictFactLift p e Q₁.left Q₁.right :=
        { mid := L₁.mid
          obj_eq := rfl
          left := L₁.left
          right := L₁.right
          comp_eq := L₁.comp_eq
          map_left := by simp [Q₁]
          map_right := by simp [Q₁] }
      let L₂' : StrictFactLift p e Q₁.left Q₁.right :=
        { mid := L₂.mid
          obj_eq := hmD.symm
          left := L₂.left
          right := L₂.right
          comp_eq := L₂.comp_eq
          map_left := by
            have h1 : p.map L₁.left ≫ eqToHom hmD = p.map L₂.left := strictFactLift_left_eq hQ
            exact h1.symm
          map_right := by
            have h1 : eqToHom hmD.symm ≫ p.map L₁.right = p.map L₂.right := strictFactLift_right_eq hQ
            exact h1.symm }
      obtain ⟨_, hLp_uniq'⟩ := hdp e Q₁.left Q₁.right Q₁.comp_eq.symm
      have hP : L₁' = L₂' := hLp_uniq' L₁' L₂'
      have hmE : L₁.mid = L₂.mid := congrArg (fun L : StrictFactLift p e Q₁.left Q₁.right => L.mid) hP
      refine strictFactLift_ext hmE ?_ ?_
      · exact strictFactLift_left_eq hP
      · exact strictFactLift_right_eq hP
  · intro E _ B _ C _ p F hdp x z e b f g he
    let f' : x.c ⟶ b := f
    let g' : b ⟶ z.c := g
    have hpe : p.map e.he =
        (eqToHom x.eq ≫ F.map f') ≫ (F.map g' ≫ eqToHom z.eq.symm) := by
      have hc := e.comm
      have he' : e.hc = f' ≫ g' := he
      have hf : F.map e.hc = F.map f' ≫ F.map g' := by
        rw [he']
        exact F.map_comp f' g'
      rw [hf] at hc
      have h := congrArg (fun t => t ≫ eqToHom z.eq.symm) hc
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at h
      exact h.trans (Category.assoc _ _ _).symm
    obtain ⟨⟨Lp⟩, hLp_uniq⟩ := hdp e.he (eqToHom x.eq ≫ F.map f') (F.map g' ≫ eqToHom z.eq.symm) hpe
    let midObj : PullbackObj p F := ⟨Lp.mid, b, Lp.obj_eq⟩
    let lHom : x ⟶ midObj :=
      { he := Lp.left
        hc := f'
        comm := by
          dsimp [midObj]
          rw [Lp.map_left]
          simp [Category.assoc] }
    let rHom : midObj ⟶ z :=
      { he := Lp.right
        hc := g'
        comm := by
          dsimp [midObj]
          rw [Lp.map_right]
          rw [Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] }
    refine ⟨⟨⟨midObj, rfl, lHom, rHom, ?_, ?_, ?_⟩⟩, ?_⟩
    · have hhe : (lHom ≫ rHom).he = e.he := Lp.comp_eq
      have hhc : (lHom ≫ rHom).hc = e.hc := he.symm
      change PullbackHom.mk (lHom ≫ rHom).he (lHom ≫ rHom).hc (lHom ≫ rHom).comm =
        PullbackHom.mk e.he e.hc e.comm
      congr 1
    · change f = f ≫ eqToHom rfl; simp
    · change g = eqToHom rfl ≫ g; simp
    · intro L₁ L₂
      have hc1 : L₁.mid.c = b := L₁.obj_eq
      have hc2 : L₂.mid.c = b := L₂.obj_eq
      have hl1 : L₁.left.hc = f' ≫ eqToHom hc1.symm := L₁.map_left
      have hl2 : L₂.left.hc = f' ≫ eqToHom hc2.symm := L₂.map_left
      have hr1 : L₁.right.hc = eqToHom hc1 ≫ g' := L₁.map_right
      have hr2 : L₂.right.hc = eqToHom hc2 ≫ g' := L₂.map_right
      let E₁ : StrictFactLift p e.he (eqToHom x.eq ≫ F.map f') (F.map g' ≫ eqToHom z.eq.symm) :=
        { mid := L₁.mid.e
          obj_eq := L₁.mid.eq.trans (congrArg F.obj hc1)
          left := L₁.left.he
          right := L₁.right.he
          comp_eq := congrArg PullbackHom.he L₁.comp_eq
          map_left := by
            have hc := L₁.left.comm
            rw [hl1, Functor.map_comp] at hc
            have h := congrArg (fun t => t ≫ eqToHom L₁.mid.eq.symm) hc
            simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, eqToHom_map] at h
            rw [h, Category.assoc]
          map_right := by
            have hc := L₁.right.comm
            rw [hr1, Functor.map_comp] at hc
            have := congrArg (fun t => t ≫ eqToHom z.eq.symm) hc
            simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at this
            simpa [eqToHom_map, Category.assoc] using this }
      let E₂ : StrictFactLift p e.he (eqToHom x.eq ≫ F.map f') (F.map g' ≫ eqToHom z.eq.symm) :=
        { mid := L₂.mid.e
          obj_eq := L₂.mid.eq.trans (congrArg F.obj hc2)
          left := L₂.left.he
          right := L₂.right.he
          comp_eq := congrArg PullbackHom.he L₂.comp_eq
          map_left := by
            have hc := L₂.left.comm
            rw [hl2, Functor.map_comp] at hc
            have h := congrArg (fun t => t ≫ eqToHom L₂.mid.eq.symm) hc
            simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, eqToHom_map] at h
            rw [h, Category.assoc]
          map_right := by
            have hc := L₂.right.comm
            rw [hr2, Functor.map_comp] at hc
            have := congrArg (fun t => t ≫ eqToHom z.eq.symm) hc
            simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at this
            simpa [eqToHom_map, Category.assoc] using this }
      have hE : E₁ = E₂ := hLp_uniq E₁ E₂
      have hm_e : L₁.mid.e = L₂.mid.e := congrArg StrictFactLift.mid hE
      have hm_c : L₁.mid.c = L₂.mid.c := hc1.trans hc2.symm
      have hm : L₁.mid = L₂.mid := by
        cases h1 : L₁.mid with
        | mk e₁ c₁' q₁ =>
          cases h2 : L₂.mid with
          | mk e₂ c₂' q₂ =>
            rw [h1, h2] at hm_e hm_c
            dsimp at hm_e hm_c
            subst hm_e; subst hm_c
            rfl
      have hleft_he := strictFactLift_left_eq hE
      have hright_he := strictFactLift_right_eq hE
      refine strictFactLift_ext hm ?_ ?_
      · cases L₁ with
        | mk m₁ eq₁ l₁ r₁ c₁ ml₁ mr₁ =>
          cases L₂ with
          | mk m₂ eq₂ l₂ r₂ c₂ ml₂ mr₂ =>
            dsimp at hm
            subst hm
            simp only [eqToHom_refl, Category.comp_id] at hleft_he ⊢
            change PullbackHom.mk l₁.he l₁.hc l₁.comm = PullbackHom.mk l₂.he l₂.hc l₂.comm
            have hhc : l₁.hc = l₂.hc := by rw [hl1, hl2]
            congr 1
      · cases L₁ with
        | mk m₁ eq₁ l₁ r₁ c₁ ml₁ mr₁ =>
          cases L₂ with
          | mk m₂ eq₂ l₂ r₂ c₂ ml₂ mr₂ =>
            dsimp at hm
            subst hm
            simp only [eqToHom_refl, Category.id_comp] at hright_he ⊢
            change PullbackHom.mk r₁.he r₁.hc r₁.comm = PullbackHom.mk r₂.he r₂.hc r₂.comm
            have hhc : r₁.hc = r₂.hc := by rw [hr1, hr2]
            congr 1
  · intro E _ B _ p hcart x z e b f g he
    obtain ⟨y, hy, u, hu, hucart⟩ := hcart (z := z) g
    have hfac : p.map e = (f ≫ eqToHom hy.symm) ≫ p.map u := by
      rw [he, hu]
      simp [Category.assoc]
    obtain ⟨w, ⟨hw_comp, hw_map⟩, _⟩ := hucart e (f ≫ eqToHom hy.symm) hfac
    let L0 : StrictFactLift p e f g :=
      { mid := y
        obj_eq := hy
        left := w
        right := u
        comp_eq := hw_comp
        map_left := hw_map
        map_right := hu }
    refine ⟨⟨L0⟩, ?_⟩
    have hto : ∀ L : StrictFactLift p e f g,
        FiberStep (p := p) (e := e) (f := f) (g := g) L L0 := by
      intro L
      have hfacL : p.map L.right = eqToHom (L.obj_eq.trans hy.symm) ≫ p.map u := by
        rw [L.map_right, hu]
        simp [Category.assoc]
      obtain ⟨v, ⟨hv_comp, hv_map⟩, _⟩ :=
        hucart L.right (eqToHom (L.obj_eq.trans hy.symm)) hfacL
      have hlv_eq : L.left ≫ v = w := by
        have hcomp_eq : (L.left ≫ v) ≫ u = e := by
          rw [Category.assoc, hv_comp, L.comp_eq]
        have hmap_eq : p.map (L.left ≫ v) = f ≫ eqToHom hy.symm := by
          rw [Functor.map_comp, L.map_left, hv_map]
          simp [Category.assoc]
        obtain ⟨w', _, hw'_uniq⟩ := hucart e (f ≫ eqToHom hy.symm) hfac
        exact (hw'_uniq (L.left ≫ v) ⟨hcomp_eq, hmap_eq⟩).trans
          (hw'_uniq w ⟨hw_comp, hw_map⟩).symm
      exact ⟨v, hv_map, hlv_eq, hv_comp⟩
    intro L₁ L₂
    exact Relation.EqvGen.trans L₁ L0 L₂
      (Relation.EqvGen.rel L₁ L0 (hto L₁))
      (Relation.EqvGen.symm L₂ L0 (Relation.EqvGen.rel L₂ L0 (hto L₂)))
