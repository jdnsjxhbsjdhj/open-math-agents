import OMAStatements.S_mo_100645
import Mathlib

open CategoryTheory OMA.S_mo_100645
open scoped commutatorElement

private lemma aut_abelian_part (G : Type u) [Groupoid.{v} G] :
    HasAbelianAut (AbGpd G) ∧
    (IsConnectedGpd (AbGpd G) ↔ IsConnectedGpd G) ∧
    ∀ (x : G), Nonempty (Aut (AbGpd.mk x) ≃* (Aut x ⧸ commutator (Aut x))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x a b
    induction a using Quotient.inductionOn with | h a =>
    induction b using Quotient.inductionOn with | h b =>
    apply Quotient.sound
    change diffAut (a ≫ b) (b ≫ a) ∈ commutator (Aut (AbGpd.val x))
    let ua : Aut (AbGpd.val x) := ⟨a, Groupoid.inv a, by simp, by simp⟩
    let ub : Aut (AbGpd.val x) := ⟨b, Groupoid.inv b, by simp, by simp⟩
    have heq : diffAut (a ≫ b) (b ≫ a) = ⁅ub⁻¹, ua⁻¹⁆ := by
      ext
      rw [commutatorElement_def]
      change (a ≫ b) ≫ Groupoid.inv (b ≫ a) = ua.hom ≫ ub.hom ≫ ua.inv ≫ ub.inv
      simp [ua, ub, Category.assoc]
    rw [heq]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  · constructor
    · intro hc x y
      rcases hc (AbGpd.mk x) (AbGpd.mk y) with ⟨f⟩
      induction f using Quotient.inductionOn with | h f => exact ⟨f⟩
    · intro hc x y
      rcases hc (AbGpd.val x) (AbGpd.val y) with ⟨f⟩
      exact ⟨Quotient.mk _ f⟩
  · intro x
    let mkAut (f : x ⟶ x) : Aut x := ⟨f, Groupoid.inv f, by simp, by simp⟩
    let q : Aut x →* Aut (AbGpd.mk x) := autMap (abProj G) x
    have hker : commutator (Aut x) ≤ q.ker := by
      intro a ha
      change q a = 1
      ext
      change Quotient.mk (abSetoid G x x) a.hom = Quotient.mk (abSetoid G x x) (𝟙 x)
      apply Quotient.sound
      change diffAut a.hom (𝟙 x) ∈ commutator (Aut x)
      have heq : diffAut a.hom (𝟙 x) = a := by
        ext; change a.hom ≫ Groupoid.inv (𝟙 x) = a.hom; simp
      rwa [heq]
    let inv : Aut x ⧸ commutator (Aut x) →* Aut (AbGpd.mk x) :=
      QuotientGroup.lift (commutator (Aut x)) q hker
    let fwd : Aut (AbGpd.mk x) →* Aut x ⧸ commutator (Aut x) :=
      { toFun := fun α =>
          Quotient.liftOn (α.hom : Quotient (abSetoid G x x))
            (fun f : x ⟶ x => QuotientGroup.mk (mkAut f))
            (by
              intro f g hfg
              apply QuotientGroup.eq.mpr
              change (mkAut f)⁻¹ * mkAut g ∈ commutator (Aut x)
              have heq : (mkAut f)⁻¹ * mkAut g = (diffAut f g)⁻¹ := by
                ext; change g ≫ Groupoid.inv f = g ≫ Groupoid.inv f; rfl
              rw [heq]; exact (commutator (Aut x)).inv_mem hfg)
        map_one' := by
          change QuotientGroup.mk (mkAut (𝟙 x)) = 1
          have : mkAut (𝟙 x) = 1 := by ext; change 𝟙 x = 𝟙 x; rfl
          rw [this]; rfl
        map_mul' := fun α β => by
          rcases α with ⟨ah, ai, h1, h2⟩
          rcases β with ⟨bh, bi, h3, h4⟩
          change Quotient.liftOn (bh ≫ ah : Quotient (abSetoid G x x))
            (fun f : x ⟶ x => QuotientGroup.mk (mkAut f)) _ =
            Quotient.liftOn (ah : Quotient (abSetoid G x x))
              (fun f : x ⟶ x => QuotientGroup.mk (mkAut f)) _ *
            Quotient.liftOn (bh : Quotient (abSetoid G x x))
              (fun f : x ⟶ x => QuotientGroup.mk (mkAut f)) _
          induction ah using Quotient.inductionOn with | h f =>
          induction bh using Quotient.inductionOn with | h g =>
          change QuotientGroup.mk (mkAut (g ≫ f)) =
            QuotientGroup.mk (mkAut f) * QuotientGroup.mk (mkAut g)
          apply QuotientGroup.eq.mpr
          have heq' : (mkAut (g ≫ f))⁻¹ * (mkAut f * mkAut g) = 1 := by
            apply Iso.ext
            change (g ≫ f) ≫ Groupoid.inv (g ≫ f) = 𝟙 x
            exact Groupoid.comp_inv (g ≫ f)
          rw [heq']; exact (commutator (Aut x)).one_mem }
    refine ⟨{ toFun := fwd
              invFun := inv
              left_inv := fun α => by
                rcases α with ⟨ah, ai, h1, h2⟩
                induction ah using Quotient.inductionOn with | h f =>
                ext; rfl
              right_inv := fun z => by
                induction z using QuotientGroup.induction_on with | H a =>
                change QuotientGroup.mk (mkAut a.hom) = QuotientGroup.mk a
                congr 1; ext; rfl
              map_mul' := fwd.map_mul }⟩

private lemma univ_part {G H : Type u} [Groupoid.{v} G] [Groupoid.{v} H]
    (hH : HasAbelianAut H) (F : G ⥤ H) :
    ∃! Fbar : AbGpd G ⥤ H, abProj G ⋙ Fbar = F := by
  let Fbar : AbGpd G ⥤ H :=
    { obj := fun x => F.obj (AbGpd.val x)
      map := fun {X Y} => Quotient.lift (fun f => F.map f) (by
        intro f g hfg
        have htriv : commutator (Aut (F.obj X.val)) = ⊥ := by
          rw [eq_bot_iff, commutator_eq_closure, Subgroup.closure_le]
          rintro _ ⟨a, b, rfl⟩
          change ⁅a, b⁆ = 1
          ext
          rw [commutatorElement_def]
          change b.inv ≫ (a.inv ≫ (b.hom ≫ a.hom)) = 𝟙 (F.obj X.val)
          rw [hH _ b.hom a.hom, ← Category.assoc a.inv a.hom b.hom, a.inv_hom_id,
            Category.id_comp, b.inv_hom_id]
        have hle : commutator (Aut X.val) ≤
            (commutator (Aut (F.obj X.val))).comap (autMap F X.val) := by
          rw [commutator_eq_closure, Subgroup.closure_le]
          rintro _ ⟨a, b, rfl⟩
          change autMap F X.val ⁅a, b⁆ ∈ commutator (Aut (F.obj X.val))
          rw [map_commutatorElement]
          exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
        have hmem : autMap F X.val (diffAut f g) = 1 := by
          have := hle hfg
          rw [Subgroup.mem_comap, htriv, Subgroup.mem_bot] at this
          exact this
        have hm := congrArg Iso.hom hmem
        change F.map (f ≫ Groupoid.inv g) = 𝟙 _ at hm
        rw [F.map_comp] at hm
        have hinv_eq : F.map (Groupoid.inv g) = Groupoid.inv (F.map g) := by
          calc F.map (Groupoid.inv g)
              = F.map (Groupoid.inv g) ≫ (F.map g ≫ Groupoid.inv (F.map g)) := by simp
            _ = (F.map (Groupoid.inv g) ≫ F.map g) ≫ Groupoid.inv (F.map g) := by rw [Category.assoc]
            _ = F.map (Groupoid.inv g ≫ g) ≫ Groupoid.inv (F.map g) := by rw [F.map_comp]
            _ = Groupoid.inv (F.map g) := by simp
        rw [hinv_eq] at hm
        calc F.map f = (F.map f ≫ Groupoid.inv (F.map g)) ≫ F.map g := by simp [Category.assoc]
          _ = 𝟙 _ ≫ F.map g := by rw [hm]
          _ = F.map g := Category.id_comp _)
      map_id := fun x => F.map_id (AbGpd.val x)
      map_comp := fun f g => by
        induction f using Quotient.inductionOn with | h f =>
        induction g using Quotient.inductionOn with | h g =>
        exact F.map_comp f g }
  refine ⟨Fbar, ?_, ?_⟩
  · have htr : ∀ {A B : H} (h1 : A = A) (h2 : B = B) (m : A ⟶ B),
        eqToHom h1 ≫ m ≫ eqToHom h2 = m := by rintro A B _ _ m; simp
    refine CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ f =>
      (htr _ _ (F.map f)).symm)
  · intro E hE
    refine CategoryTheory.Functor.ext (fun x => ?_) (fun x y f => ?_)
    · have := congrArg (fun K : G ⥤ H => K.obj (AbGpd.val x)) hE
      exact this
    · induction f using Quotient.inductionOn with | h f =>
      have := Functor.congr_hom hE f
      dsimp only [Functor.comp_map, abProj, Fbar] at this ⊢
      exact this

private lemma prod_part (G H : Type u) [Groupoid.{v} G] [Groupoid.{v} H] :
    ∃ (Φ : AbGpd (G × H) ⥤ AbGpd G × AbGpd H),
      (∀ x, Φ.obj x = (AbGpd.mk (AbGpd.val x).1, AbGpd.mk (AbGpd.val x).2)) ∧
      ∀ x y : AbGpd (G × H), Function.Bijective (Φ.map : (x ⟶ y) → (Φ.obj x ⟶ Φ.obj y)) := by
  let Φ : AbGpd (G × H) ⥤ AbGpd G × AbGpd H :=
    { obj := fun x => (AbGpd.mk (AbGpd.val x).1, AbGpd.mk (AbGpd.val x).2)
      map := fun f =>
        ((abFunctor (CategoryTheory.Prod.fst G H)).map f,
         (abFunctor (CategoryTheory.Prod.snd G H)).map f)
      map_id := fun x => Prod.ext
        ((abFunctor (CategoryTheory.Prod.fst G H)).map_id x)
        ((abFunctor (CategoryTheory.Prod.snd G H)).map_id x)
      map_comp := fun f g => Prod.ext
        ((abFunctor (CategoryTheory.Prod.fst G H)).map_comp f g)
        ((abFunctor (CategoryTheory.Prod.snd G H)).map_comp f g) }
  refine ⟨Φ, fun _ => rfl, fun x y => ?_⟩
  let inl : Aut (AbGpd.val x).1 →* Aut (AbGpd.val x) :=
    { toFun := fun a => ⟨(a.hom, 𝟙 _), (a.inv, 𝟙 _),
        Prod.ext a.hom_inv_id (Category.id_comp _), Prod.ext a.inv_hom_id (Category.id_comp _)⟩
      map_one' := by apply Iso.ext; apply Prod.ext <;> rfl
      map_mul' := fun a b => by
        apply Iso.ext; apply Prod.ext
        · rfl
        · change 𝟙 (AbGpd.val x).2 = 𝟙 (AbGpd.val x).2 ≫ 𝟙 (AbGpd.val x).2; simp }
  have h1 : ∀ (a : Aut (AbGpd.val x).1), a ∈ commutator (Aut (AbGpd.val x).1) →
      inl a ∈ commutator (Aut (AbGpd.val x)) := by
    have hle : commutator (Aut (AbGpd.val x).1) ≤ (commutator (Aut (AbGpd.val x))).comap inl := by
      rw [commutator_eq_closure, Subgroup.closure_le]
      rintro _ ⟨u, v, rfl⟩
      change inl ⁅u, v⁆ ∈ commutator (Aut (AbGpd.val x))
      rw [map_commutatorElement]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    exact fun a ha => hle ha
  let inr : Aut (AbGpd.val x).2 →* Aut (AbGpd.val x) :=
    { toFun := fun b => ⟨(𝟙 _, b.hom), (𝟙 _, b.inv),
        Prod.ext (Category.id_comp _) b.hom_inv_id, Prod.ext (Category.id_comp _) b.inv_hom_id⟩
      map_one' := by apply Iso.ext; apply Prod.ext <;> rfl
      map_mul' := fun a b => by
        apply Iso.ext; apply Prod.ext
        · change 𝟙 (AbGpd.val x).1 = 𝟙 (AbGpd.val x).1 ≫ 𝟙 (AbGpd.val x).1; simp
        · rfl }
  have h2 : ∀ (b : Aut (AbGpd.val x).2), b ∈ commutator (Aut (AbGpd.val x).2) →
      inr b ∈ commutator (Aut (AbGpd.val x)) := by
    have hle : commutator (Aut (AbGpd.val x).2) ≤ (commutator (Aut (AbGpd.val x))).comap inr := by
      rw [commutator_eq_closure, Subgroup.closure_le]
      rintro _ ⟨u, v, rfl⟩
      change inr ⁅u, v⁆ ∈ commutator (Aut (AbGpd.val x))
      rw [map_commutatorElement]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    exact fun b hb => hle hb
  constructor
  · intro f g hfg
    induction f using Quotient.inductionOn with | h f =>
    induction g using Quotient.inductionOn with | h g =>
    have hf1 := Quotient.exact (congrArg Prod.fst hfg)
    have hf2 := Quotient.exact (congrArg Prod.snd hfg)
    apply Quotient.sound
    change diffAut f g ∈ commutator (Aut (AbGpd.val x))
    have hm1 := h1 _ hf1
    have hm2 := h2 _ hf2
    have heq : diffAut f g = inl (diffAut f.1 g.1) * inr (diffAut f.2 g.2) := by
      have hg1 : (Groupoid.inv g).1 ≫ g.1 = 𝟙 _ := congrArg Prod.fst (Groupoid.inv_comp g)
      have hg2 : (Groupoid.inv g).2 ≫ g.2 = 𝟙 _ := congrArg Prod.snd (Groupoid.inv_comp g)
      apply Iso.ext; apply Prod.ext
      · change f.1 ≫ (Groupoid.inv g).1 = 𝟙 _ ≫ (f.1 ≫ Groupoid.inv g.1)
        rw [Category.id_comp]
        calc f.1 ≫ (Groupoid.inv g).1
            = f.1 ≫ (Groupoid.inv g).1 ≫ (g.1 ≫ Groupoid.inv g.1) := by simp
          _ = f.1 ≫ ((Groupoid.inv g).1 ≫ g.1) ≫ Groupoid.inv g.1 := by simp only [Category.assoc]
          _ = f.1 ≫ Groupoid.inv g.1 := by rw [hg1, Category.id_comp]
      · change f.2 ≫ (Groupoid.inv g).2 = (f.2 ≫ Groupoid.inv g.2) ≫ 𝟙 _
        rw [Category.comp_id]
        calc f.2 ≫ (Groupoid.inv g).2
            = f.2 ≫ (Groupoid.inv g).2 ≫ (g.2 ≫ Groupoid.inv g.2) := by simp
          _ = f.2 ≫ ((Groupoid.inv g).2 ≫ g.2) ≫ Groupoid.inv g.2 := by simp only [Category.assoc]
          _ = f.2 ≫ Groupoid.inv g.2 := by rw [hg2, Category.id_comp]
    rw [heq]; exact (commutator (Aut (AbGpd.val x))).mul_mem hm1 hm2
  · rintro ⟨f1, f2⟩
    induction f1 using Quotient.inductionOn with | h f1 =>
    induction f2 using Quotient.inductionOn with | h f2 =>
    exact ⟨Quotient.mk _ (f1, f2), rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_100645.main := by
  refine ⟨aut_abelian_part, fun hH F => univ_part hH F, prod_part, ?_, ?_⟩
  · intro G _
    have htr : ∀ {A B : AbGpd G} (h1 : A = A) (h2 : B = B) (m : A ⟶ B),
        eqToHom h1 ≫ m ≫ eqToHom h2 = m := by rintro A B _ _ m; simp
    refine CategoryTheory.Functor.ext (fun _ => rfl) (fun x y f => ?_)
    induction f using Quotient.inductionOn with | h f =>
    exact (htr _ _ (Quotient.mk _ f)).symm
  · intro G H K _ _ _ F E
    have htr : ∀ {A B : AbGpd K} (h1 : A = A) (h2 : B = B) (m : A ⟶ B),
        eqToHom h1 ≫ m ≫ eqToHom h2 = m := by rintro A B _ _ m; simp
    refine CategoryTheory.Functor.ext (fun _ => rfl) (fun x y f => ?_)
    induction f using Quotient.inductionOn with | h f =>
    exact (htr _ _ (Quotient.mk _ (E.map (F.map f)))).symm
