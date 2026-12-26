import OMAStatements.S_mo_420005
import Mathlib

open CategoryTheory OMA.S_mo_420005

private lemma oneHomFunctor_ext {ObC ObD : Type u} {C : OneHomCat.{u, v} ObC} {D : OneHomCat.{u, v} ObD}
    {F G : OneHomFunctor C D} (h0 : F.F0 = G.F0) (h1 : F.F1 = G.F1) : F = G := by
  cases F; cases G; cases h0; cases h1; rfl

private lemma oneHomNatTrans_ext {ObC ObD : Type u} {C : OneHomCat.{u, v} ObC} {D : OneHomCat.{u, v} ObD}
    {F G : OneHomFunctor C D} {α β : OneHomNatTrans F G} (h : α.app = β.app) : α = β := by
  cases α; cases β; cases h; rfl

theorem OMA.solution : type_of% @OMA.S_mo_420005.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ObC ObD C D
    letI := toCategory C
    letI := toCategory D
    refine ⟨
      { toFun := fun F =>
          { obj := F.F0
            map := fun f => ⟨F.F1 f.1,
              (F.map_src _).trans (congrArg F.F0 f.2.1),
              (F.map_tgt _).trans (congrArg F.F0 f.2.2)⟩
            map_id := fun X => Subtype.ext (F.map_id X)
            map_comp := fun f g => Subtype.ext (F.map_comp f.1 g.1 _) }
        invFun := fun F =>
          { F0 := F.obj
            F1 := fun f => (F.map (⟨f, rfl, rfl⟩ : C.src f ⟶ C.tgt f)).1
            map_src := fun f => (F.map (⟨f, rfl, rfl⟩ : C.src f ⟶ C.tgt f)).2.1
            map_tgt := fun f => (F.map (⟨f, rfl, rfl⟩ : C.src f ⟶ C.tgt f)).2.2
            map_id := fun X => by
              have := congrArg Subtype.val (F.map_id X)
              have hsrc : C.src (C.id X) = X := C.src_id X
              have htgt : C.tgt (C.id X) = X := C.tgt_id X
              have heq : (⟨C.id X, rfl, rfl⟩ : C.src (C.id X) ⟶ C.tgt (C.id X)) =
                  eqToHom hsrc ≫ 𝟙 X ≫ eqToHom htgt.symm := by
                apply Subtype.ext
                change C.id X = (eqToHom hsrc ≫ 𝟙 X ≫ eqToHom htgt.symm).1
                have hc : ∀ {A B : ObC} (h1 : A = X) (h2 : X = B),
                    (eqToHom h1 ≫ 𝟙 X ≫ eqToHom h2).1 = C.id X := by
                  rintro A B rfl rfl
                  simp only [eqToHom_refl, Category.id_comp]; rfl
                exact (hc hsrc htgt.symm).symm
              rw [heq, F.map_comp, F.map_comp, F.map_id]
              have hcd : ∀ {A B : ObD} (h1 : A = F.obj X) (h2 : F.obj X = B),
                  (eqToHom h1 ≫ 𝟙 (F.obj X) ≫ eqToHom h2).1 = D.id (F.obj X) := by
                rintro A B rfl rfl
                simp only [eqToHom_refl, Category.id_comp]; rfl
              rw [eqToHom_map, eqToHom_map]
              exact hcd _ _
            map_comp := fun f g h => by
              have hsrc : C.src (C.comp f g h) = C.src f := C.src_comp f g h
              have htgt : C.tgt (C.comp f g h) = C.tgt g := C.tgt_comp f g h
              let fm : C.src f ⟶ C.tgt f := ⟨f, rfl, rfl⟩
              let gm : C.tgt f ⟶ C.tgt g := ⟨g, h.symm, rfl⟩
              have heq : (⟨C.comp f g h, rfl, rfl⟩ : C.src (C.comp f g h) ⟶ C.tgt (C.comp f g h)) =
                  eqToHom hsrc ≫ (fm ≫ gm) ≫ eqToHom htgt.symm := by
                apply Subtype.ext
                have hc : ∀ {A B : ObC} (h1 : A = C.src f) (h2 : C.tgt g = B) (m : C.src f ⟶ C.tgt g),
                    (eqToHom h1 ≫ m ≫ eqToHom h2).1 = m.1 := by
                  rintro A B rfl rfl m
                  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
                exact (hc hsrc htgt.symm (fm ≫ gm)).symm
              rw [heq, F.map_comp, F.map_comp, F.map_comp, eqToHom_map, eqToHom_map]
              have hcd : ∀ {A B : ObD} (h1 : A = F.obj (C.src f)) (h2 : F.obj (C.tgt g) = B)
                  (m : F.obj (C.src f) ⟶ F.obj (C.tgt g)),
                  (eqToHom h1 ≫ m ≫ eqToHom h2).1 = m.1 := by
                rintro A B rfl rfl m
                simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
              rw [hcd _ _ (F.map fm ≫ F.map gm)]
              have hgm : (F.map gm).1 = (F.map (⟨g, rfl, rfl⟩ : C.src g ⟶ C.tgt g)).1 := by
                let g0 : C.src g ⟶ C.tgt g := ⟨g, rfl, rfl⟩
                have hg : gm = eqToHom h ≫ g0 := by
                  apply Subtype.ext
                  have hcl : ∀ {A : ObC} (h1 : A = C.src g) (m : C.src g ⟶ C.tgt g),
                      (eqToHom h1 ≫ m).1 = m.1 := by
                    rintro A rfl m; simp only [eqToHom_refl, Category.id_comp]
                  exact (hcl h g0).symm
                change (F.map gm).1 = (F.map g0).1
                rw [hg, F.map_comp, eqToHom_map]
                have hcl : ∀ {A : ObD} (h1 : A = F.obj (C.src g)) (m : F.obj (C.src g) ⟶ F.obj (C.tgt g)),
                    (eqToHom h1 ≫ m).1 = m.1 := by
                  rintro A rfl m; simp only [eqToHom_refl, Category.id_comp]
                exact hcl _ _
              change D.comp (F.map fm).1 (F.map gm).1 _ = D.comp (F.map fm).1 (F.map ⟨g, rfl, rfl⟩).1 _
              congr 1 }
        left_inv := fun F => oneHomFunctor_ext rfl rfl
        right_inv := fun F => by
          refine CategoryTheory.Functor.ext (fun _ => rfl) (fun X Y f => ?_)
          rcases f with ⟨f, hf1, hf2⟩
          subst hf1; subst hf2
          apply Subtype.ext
          have hc : ∀ {A B : ObD} (h1 : A = F.obj (C.src f)) (h2 : F.obj (C.tgt f) = B)
              (m : F.obj (C.src f) ⟶ F.obj (C.tgt f)),
              (eqToHom h1 ≫ m ≫ eqToHom h2).1 = m.1 := by
            rintro A B rfl rfl m
            simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
          exact (hc _ _ _).symm }⟩
  · intro ObC ObD C D F G
    letI := toCategory C
    letI := toCategory D
    refine ⟨
      { toFun := fun α =>
          { app := fun X => ⟨α.app X, α.app_src X, α.app_tgt X⟩
            naturality := fun X Y f => by
              rcases f with ⟨f, hf1, hf2⟩
              subst hf1; subst hf2
              exact Subtype.ext (α.nat f) }
        invFun := fun η =>
          { app := fun X => (η.app X).1
            app_src := fun X => (η.app X).2.1
            app_tgt := fun X => (η.app X).2.2
            nat := fun f => congrArg Subtype.val (η.naturality (⟨f, rfl, rfl⟩ : C.src f ⟶ C.tgt f)) }
        left_inv := fun α => oneHomNatTrans_ext rfl
        right_inv := fun η => by ext X; rfl }⟩
  · intro ObC ObD ObE C D E F₁ G₁ H₁ F₂ G₂ H₂ α₁ β₁ α₂ β₂
    apply oneHomNatTrans_ext
    funext X
    change E.comp (F₂.F1 (D.comp (α₁.app X) (β₁.app X) _))
        (E.comp (α₂.app (H₁.F0 X)) (β₂.app (H₁.F0 X)) _) _ =
      E.comp (E.comp (F₂.F1 (α₁.app X)) (α₂.app (G₁.F0 X)) _)
        (E.comp (G₂.F1 (β₁.app X)) (β₂.app (H₁.F0 X)) _) _
    have hstep0 : ∀ (a b c : E.Hom) (ha : E.tgt a = E.src c) (hb : E.tgt b = E.src c),
        a = b → E.comp a c ha = E.comp b c hb := by
      rintro a b c ha hb rfl; rfl
    refine (hstep0 _ (E.comp (F₂.F1 (α₁.app X)) (F₂.F1 (β₁.app X)) _) _ _
      (by rw [E.tgt_comp, E.src_comp, F₂.map_tgt, β₁.app_tgt, α₂.app_src])
      (F₂.map_comp (α₁.app X) (β₁.app X) _)).trans ?_
    have hnat_gen : ∀ (u v : ObD) (hu : u = G₁.F0 X) (hv : v = H₁.F0 X)
        (h1 : E.tgt (F₂.F1 (β₁.app X)) = E.src (α₂.app v))
        (h2 : E.tgt (α₂.app u) = E.src (G₂.F1 (β₁.app X))),
        E.comp (F₂.F1 (β₁.app X)) (α₂.app v) h1 = E.comp (α₂.app u) (G₂.F1 (β₁.app X)) h2 →
        E.comp (F₂.F1 (β₁.app X)) (α₂.app (H₁.F0 X)) (by rw [← hv]; exact h1) =
          E.comp (α₂.app (G₁.F0 X)) (G₂.F1 (β₁.app X)) (by rw [← hu]; exact h2) := by
      rintro _ _ rfl rfl h1 h2 hh; exact hh
    have hnat : E.comp (F₂.F1 (β₁.app X)) (α₂.app (H₁.F0 X)) _ =
        E.comp (α₂.app (G₁.F0 X)) (G₂.F1 (β₁.app X)) _ :=
      hnat_gen _ _ (β₁.app_src X) (β₁.app_tgt X) _ _ (α₂.nat (β₁.app X))
    have hstepL : ∀ (a b c : E.Hom) (ha : E.tgt a = E.src b) (hb : E.tgt a = E.src c),
        b = c → E.comp a b ha = E.comp a c hb := by rintro a b c ha hb rfl; rfl
    have hstepR : ∀ (a b c : E.Hom) (ha : E.tgt a = E.src c) (hb : E.tgt b = E.src c),
        a = b → E.comp a c ha = E.comp b c hb := by rintro a b c ha hb rfl; rfl
    have ht_a1_b1 : E.tgt (F₂.F1 (α₁.app X)) = E.src (F₂.F1 (β₁.app X)) := by
      rw [F₂.map_tgt, F₂.map_src, α₁.app_tgt, β₁.app_src]
    have ht_b1_a2 : E.tgt (F₂.F1 (β₁.app X)) = E.src (α₂.app (H₁.F0 X)) := by
      rw [F₂.map_tgt, β₁.app_tgt, α₂.app_src]
    have ht_a2_b2 : E.tgt (α₂.app (H₁.F0 X)) = E.src (β₂.app (H₁.F0 X)) := by
      rw [α₂.app_tgt, β₂.app_src]
    have ht_a1_a2 : E.tgt (F₂.F1 (α₁.app X)) = E.src (α₂.app (G₁.F0 X)) := by
      rw [F₂.map_tgt, α₁.app_tgt, α₂.app_src]
    have ht_a2_g2 : E.tgt (α₂.app (G₁.F0 X)) = E.src (G₂.F1 (β₁.app X)) := by
      rw [α₂.app_tgt, G₂.map_src, β₁.app_src]
    have ht_g2_b2 : E.tgt (G₂.F1 (β₁.app X)) = E.src (β₂.app (H₁.F0 X)) := by
      rw [G₂.map_tgt, β₁.app_tgt, β₂.app_src]
    have h1 := E.assoc (F₂.F1 (α₁.app X)) (F₂.F1 (β₁.app X))
      (E.comp (α₂.app (H₁.F0 X)) (β₂.app (H₁.F0 X)) ht_a2_b2)
      ht_a1_b1 (by rw [E.src_comp]; exact ht_b1_a2)
    have h2 := hstepL (F₂.F1 (α₁.app X)) _ _
      (by rw [E.src_comp]; exact ht_a1_b1)
      (by rw [E.src_comp, E.src_comp]; exact ht_a1_b1)
      (E.assoc (F₂.F1 (β₁.app X)) (α₂.app (H₁.F0 X)) (β₂.app (H₁.F0 X)) ht_b1_a2 ht_a2_b2).symm
    have h3 := hstepL (F₂.F1 (α₁.app X)) _ _
      (by rw [E.src_comp, E.src_comp]; exact ht_a1_b1)
      (by rw [E.src_comp, E.src_comp]; exact ht_a1_a2)
      (hstepR _ _ (β₂.app (H₁.F0 X))
        (by rw [E.tgt_comp, α₂.app_tgt, β₂.app_src])
        (by rw [E.tgt_comp, G₂.map_tgt, β₁.app_tgt, β₂.app_src])
        hnat)
    have h4 := hstepL (F₂.F1 (α₁.app X)) _ _
      (by rw [E.src_comp, E.src_comp]; exact ht_a1_a2)
      (by rw [E.src_comp]; exact ht_a1_a2)
      (E.assoc (α₂.app (G₁.F0 X)) (G₂.F1 (β₁.app X)) (β₂.app (H₁.F0 X)) ht_a2_g2 ht_g2_b2)
    have h5 := (E.assoc (F₂.F1 (α₁.app X)) (α₂.app (G₁.F0 X))
      (E.comp (G₂.F1 (β₁.app X)) (β₂.app (H₁.F0 X)) ht_g2_b2)
      ht_a1_a2 (by rw [E.src_comp]; exact ht_a2_g2)).symm
    exact h1.trans (h2.trans (h3.trans (h4.trans h5)))
  · intro Ob inst X Y
    letI : Category Ob := inst
    refine ⟨
      { toFun := fun (f : { m : Σ (A B : Ob), A ⟶ B // m.1 = X ∧ m.2.1 = Y }) =>
          eqToHom f.2.1.symm ≫ f.1.2.2 ≫ eqToHom f.2.2
        invFun := fun (g : X ⟶ Y) => ⟨⟨X, Y, g⟩, rfl, rfl⟩
        left_inv := fun x => by
          rcases x with ⟨⟨A, B, f⟩, h1, h2⟩
          subst h1; subst h2
          apply Subtype.ext
          change (⟨A, B, eqToHom rfl ≫ f ≫ eqToHom rfl⟩ : Σ (X Y : Ob), X ⟶ Y) = ⟨A, B, f⟩
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        right_inv := fun (g : X ⟶ Y) => by
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id] }⟩
