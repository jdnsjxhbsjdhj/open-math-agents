import OMAStatements.S_mo_345951

open OMA.S_mo_345951
open CategoryTheory Bicategory

namespace Twin

variable {B : Type 1} [Bicategory.{0, 0} B] (S : Lang.Substructure (Cell B))

theorem mem1 (o : Op 1) {x : Cell B} (hx : x ∈ S) :
    FirstOrder.Language.Structure.funMap (L := Lang) (M := Cell B) (n := 1) o ![x] ∈ S := by
  refine S.fun_mem (n := 1) o ![x] ?_
  intro i; fin_cases i; exact hx

theorem mem2 (o : Op 2) {x y : Cell B} (hx : x ∈ S) (hy : y ∈ S) :
    FirstOrder.Language.Structure.funMap (L := Lang) (M := Cell B) (n := 2) o ![x, y] ∈ S := by
  refine S.fun_mem (n := 2) o ![x, y] ?_
  intro i; fin_cases i
  · exact hx
  · exact hy

theorem mem3 (o : Op 3) {x y z : Cell B} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) :
    FirstOrder.Language.Structure.funMap (L := Lang) (M := Cell B) (n := 3) o ![x, y, z] ∈ S := by
  refine S.fun_mem (n := 3) o ![x, y, z] ?_
  intro i; fin_cases i
  · exact hx
  · exact hy
  · exact hz

theorem m_src {x : Cell B} (hx : x ∈ S) : x.src ∈ S := mem1 S .src hx
theorem m_tgt {x : Cell B} (hx : x ∈ S) : x.tgt ∈ S := mem1 S .tgt hx
theorem m_one {x : Cell B} (hx : x ∈ S) : x.one ∈ S := mem1 S .one hx
theorem m_lu {x : Cell B} (hx : x ∈ S) : x.lu ∈ S := mem1 S .leftUnitor hx
theorem m_luInv {x : Cell B} (hx : x ∈ S) : x.luInv ∈ S := mem1 S .leftUnitorInv hx
theorem m_ru {x : Cell B} (hx : x ∈ S) : x.ru ∈ S := mem1 S .rightUnitor hx
theorem m_ruInv {x : Cell B} (hx : x ∈ S) : x.ruInv ∈ S := mem1 S .rightUnitorInv hx

theorem comp_eq {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    (Cell.mor f).comp (Cell.mor g) = Cell.mor (f ≫ g) := by simp [Cell.comp]
theorem vcomp_eq {a b : B} {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) :
    (Cell.cell η).vcomp (Cell.cell θ) = Cell.cell (η ≫ θ) := by simp [Cell.vcomp]
theorem wl_eq {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    (Cell.mor f).wl (Cell.cell η) = Cell.cell (f ◁ η) := by simp [Cell.wl]
theorem wr_eq {a b c : B} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    (Cell.cell η).wr (Cell.mor h) = Cell.cell (η ▷ h) := by simp [Cell.wr]
theorem as_eq {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (Cell.mor f).as (Cell.mor g) (Cell.mor h) = Cell.cell (α_ f g h).hom := by
  rw [Cell.as, dif_pos ⟨rfl, rfl⟩]
theorem asInv_eq {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (Cell.mor f).asInv (Cell.mor g) (Cell.mor h) = Cell.cell (α_ f g h).inv := by
  rw [Cell.asInv, dif_pos ⟨rfl, rfl⟩]

theorem m_comp {a b c : B} {f : a ⟶ b} {g : b ⟶ c} (hf : Cell.mor f ∈ S) (hg : Cell.mor g ∈ S) :
    Cell.mor (f ≫ g) ∈ S := comp_eq f g ▸ mem2 S .comp hf hg
theorem m_vcomp {a b : B} {f g h : a ⟶ b} {η : f ⟶ g} {θ : g ⟶ h} (hf : Cell.cell η ∈ S)
    (hg : Cell.cell θ ∈ S) : Cell.cell (η ≫ θ) ∈ S := vcomp_eq η θ ▸ mem2 S .vcomp hf hg
theorem m_wl {a b c : B} {f : a ⟶ b} {g h : b ⟶ c} {η : g ⟶ h} (hf : Cell.mor f ∈ S)
    (hg : Cell.cell η ∈ S) : Cell.cell (f ◁ η) ∈ S := wl_eq f η ▸ mem2 S .whiskerLeft hf hg
theorem m_wr {a b c : B} {f g : a ⟶ b} {η : f ⟶ g} {h : b ⟶ c} (hf : Cell.cell η ∈ S)
    (hg : Cell.mor h ∈ S) : Cell.cell (η ▷ h) ∈ S := wr_eq η h ▸ mem2 S .whiskerRight hf hg
theorem m_as {a b c d : B} {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d} (hf : Cell.mor f ∈ S)
    (hg : Cell.mor g ∈ S) (hh : Cell.mor h ∈ S) : Cell.cell (α_ f g h).hom ∈ S :=
  as_eq f g h ▸ mem3 S .assoc hf hg hh
theorem m_asInv {a b c d : B} {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d} (hf : Cell.mor f ∈ S)
    (hg : Cell.mor g ∈ S) (hh : Cell.mor h ∈ S) : Cell.cell (α_ f g h).inv ∈ S :=
  asInv_eq f g h ▸ mem3 S .assocInv hf hg hh

/-- Objects of the sub-bicategory cut out by a substructure. -/
def Sub : Type 1 := {a : B // Cell.ob a ∈ S}

instance homCat (a b : Sub S) : Category.{0} {f : a.1 ⟶ b.1 // Cell.mor f ∈ S} where
  Hom f g := {η : f.1 ⟶ g.1 // Cell.cell η ∈ S}
  id f := ⟨𝟙 f.1, m_one S f.2⟩
  comp η θ := ⟨η.1 ≫ θ.1, m_vcomp S η.2 θ.2⟩
  id_comp η := Subtype.ext (Category.id_comp η.1)
  comp_id η := Subtype.ext (Category.comp_id η.1)
  assoc η θ κ := Subtype.ext (Category.assoc η.1 θ.1 κ.1)

instance subBicat : Bicategory.{0, 0} (Sub S) where
  Hom a b := {f : a.1 ⟶ b.1 // Cell.mor f ∈ S}
  id a := ⟨𝟙 a.1, m_one S a.2⟩
  comp f g := ⟨f.1 ≫ g.1, m_comp S f.2 g.2⟩
  homCategory a b := homCat S a b
  whiskerLeft f _ _ η := ⟨f.1 ◁ η.1, m_wl S f.2 η.2⟩
  whiskerRight η h := ⟨η.1 ▷ h.1, m_wr S η.2 h.2⟩
  associator f g h :=
    { hom := ⟨(α_ f.1 g.1 h.1).hom, m_as S f.2 g.2 h.2⟩
      inv := ⟨(α_ f.1 g.1 h.1).inv, m_asInv S f.2 g.2 h.2⟩
      hom_inv_id := Subtype.ext (α_ f.1 g.1 h.1).hom_inv_id
      inv_hom_id := Subtype.ext (α_ f.1 g.1 h.1).inv_hom_id }
  leftUnitor f :=
    { hom := ⟨(λ_ f.1).hom, m_lu S f.2⟩
      inv := ⟨(λ_ f.1).inv, m_luInv S f.2⟩
      hom_inv_id := Subtype.ext (λ_ f.1).hom_inv_id
      inv_hom_id := Subtype.ext (λ_ f.1).inv_hom_id }
  rightUnitor f :=
    { hom := ⟨(ρ_ f.1).hom, m_ru S f.2⟩
      inv := ⟨(ρ_ f.1).inv, m_ruInv S f.2⟩
      hom_inv_id := Subtype.ext (ρ_ f.1).hom_inv_id
      inv_hom_id := Subtype.ext (ρ_ f.1).inv_hom_id }
  whiskerLeft_id _ _ := Subtype.ext (Bicategory.whiskerLeft_id _ _)
  whiskerLeft_comp _ _ _ _ _ _ := Subtype.ext (Bicategory.whiskerLeft_comp _ _ _)
  id_whiskerLeft _ := Subtype.ext (Bicategory.id_whiskerLeft _)
  comp_whiskerLeft _ _ _ _ _ := Subtype.ext (Bicategory.comp_whiskerLeft _ _ _)
  id_whiskerRight _ _ := Subtype.ext (Bicategory.id_whiskerRight _ _)
  comp_whiskerRight _ _ _ := Subtype.ext (Bicategory.comp_whiskerRight _ _ _)
  whiskerRight_id _ := Subtype.ext (Bicategory.whiskerRight_id _)
  whiskerRight_comp _ _ _ := Subtype.ext (Bicategory.whiskerRight_comp _ _ _)
  whisker_assoc _ _ _ _ _ := Subtype.ext (Bicategory.whisker_assoc _ _ _)
  whisker_exchange _ _ := Subtype.ext (Bicategory.whisker_exchange _ _)
  pentagon _ _ _ _ := Subtype.ext (Bicategory.pentagon _ _ _ _)
  triangle _ _ := Subtype.ext (Bicategory.triangle _ _)

/-- The inclusion on cells. -/
def incl : Cell (Sub S) → Cell B
  | .ob a => .ob a.1
  | .mor f => .mor f.1
  | .cell η => .cell η.1

theorem incl_mem (x : Cell (Sub S)) : incl S x ∈ S := by
  cases x with
  | ob a => exact a.2
  | mor f => exact f.2
  | cell η => exact η.2

theorem incl_inj : Function.Injective (incl S) := by
  intro x y h
  cases x with
  | ob a =>
    cases y with
    | ob b => simp only [incl, Cell.ob.injEq] at h; rw [Subtype.ext h]
    | mor g => simp [incl] at h
    | cell θ => simp [incl] at h
  | @mor a b f =>
    cases y with
    | ob b => simp [incl] at h
    | @mor a' b' g =>
      obtain ⟨a, ha⟩ := a; obtain ⟨b, hb⟩ := b; obtain ⟨a', ha'⟩ := a'; obtain ⟨b', hb'⟩ := b'
      obtain ⟨f, hf⟩ := f; obtain ⟨g, hg⟩ := g
      simp only [incl] at h
      cases h
      rfl
    | cell θ => simp [incl] at h
  | @cell a b f f' η =>
    cases y with
    | ob b => simp [incl] at h
    | mor g => simp [incl] at h
    | @cell a' b' g g' θ =>
      obtain ⟨a, ha⟩ := a; obtain ⟨b, hb⟩ := b; obtain ⟨a', ha'⟩ := a'; obtain ⟨b', hb'⟩ := b'
      obtain ⟨f, hf⟩ := f; obtain ⟨g, hg⟩ := g; obtain ⟨f', hf'⟩ := f'; obtain ⟨g', hg'⟩ := g'
      obtain ⟨η, hη⟩ := η; obtain ⟨θ, hθ⟩ := θ
      simp only [incl] at h
      cases h
      rfl

theorem incl_surj (x : Cell B) (hx : x ∈ S) : ∃ y, incl S y = x := by
  cases x with
  | ob a => exact ⟨.ob (⟨a, hx⟩ : Sub S), rfl⟩
  | @mor a b f =>
    exact ⟨.mor (a := (⟨a, m_src S hx⟩ : Sub S)) (b := (⟨b, m_tgt S hx⟩ : Sub S)) ⟨f, hx⟩, rfl⟩
  | @cell a b f g η =>
    have hf : Cell.mor f ∈ S := m_src S hx
    have hg : Cell.mor g ∈ S := m_tgt S hx
    exact ⟨.cell (a := (⟨a, m_src S hf⟩ : Sub S)) (b := (⟨b, m_tgt S hf⟩ : Sub S))
      (f := ⟨f, hf⟩) (g := ⟨g, hg⟩) ⟨η, hx⟩, rfl⟩

theorem i_comp (x y : Cell (Sub S)) : incl S (x.comp y) = (incl S x).comp (incl S y) := by
  cases x with
  | ob a => rfl
  | cell η => rfl
  | @mor a b f =>
    cases y with
    | ob a => rfl
    | cell η => rfl
    | @mor b' c g =>
      by_cases h : b = b'
      · subst h
        rw [comp_eq]; exact (comp_eq _ _).symm
      · have h' : ¬ b.1 = b'.1 := fun e => h (Subtype.ext e)
        simp [Cell.comp, incl, h, h']

theorem i_vcomp (x y : Cell (Sub S)) : incl S (x.vcomp y) = (incl S x).vcomp (incl S y) := by
  cases x with
  | ob a => rfl
  | mor η => rfl
  | @cell a b f g η =>
    cases y with
    | ob a => rfl
    | mor η => rfl
    | @cell a' b' g' k θ =>
      by_cases h : Cell.mor g = Cell.mor g'
      · cases h
        rw [vcomp_eq]; exact (vcomp_eq _ _).symm
      · have h' : ¬ Cell.mor g.1 = Cell.mor g'.1 := fun e => h (incl_inj S e)
        simp only [Cell.vcomp, incl, dif_neg h, dif_neg h']

theorem i_wl (x y : Cell (Sub S)) : incl S (x.wl y) = (incl S x).wl (incl S y) := by
  cases x with
  | ob a => rfl
  | cell η => rfl
  | @mor a b f =>
    cases y with
    | ob a => rfl
    | mor η => rfl
    | @cell b' c g k θ =>
      by_cases h : b = b'
      · subst h
        rw [wl_eq]; exact (wl_eq _ _).symm
      · have h' : ¬ b.1 = b'.1 := fun e => h (Subtype.ext e)
        simp only [Cell.wl, incl, dif_neg h, dif_neg h']

theorem i_wr (x y : Cell (Sub S)) : incl S (x.wr y) = (incl S x).wr (incl S y) := by
  cases x with
  | ob a => rfl
  | mor η => rfl
  | @cell a b f g η =>
    cases y with
    | ob a => rfl
    | cell η => rfl
    | @mor b' c k =>
      by_cases h : b = b'
      · subst h
        rw [wr_eq]; exact (wr_eq _ _).symm
      · have h' : ¬ b.1 = b'.1 := fun e => h (Subtype.ext e)
        simp only [Cell.wr, incl, dif_neg h, dif_neg h']

theorem i_as (x y z : Cell (Sub S)) :
    incl S (x.as y z) = (incl S x).as (incl S y) (incl S z) := by
  cases x with
  | ob a => rfl
  | cell η => rfl
  | @mor a b f =>
    cases y with
    | ob a => rfl
    | cell η => rfl
    | @mor b' c g =>
      cases z with
      | ob a => rfl
      | cell η => rfl
      | @mor c' d k =>
        by_cases h : b = b' ∧ c = c'
        · obtain ⟨h, h'⟩ := h
          subst h; subst h'
          rw [as_eq]; exact (as_eq _ _ _).symm
        · have h' : ¬ (b.1 = b'.1 ∧ c.1 = c'.1) := fun e => h ⟨Subtype.ext e.1, Subtype.ext e.2⟩
          simp only [Cell.as, incl, dif_neg h, dif_neg h']

theorem i_asInv (x y z : Cell (Sub S)) :
    incl S (x.asInv y z) = (incl S x).asInv (incl S y) (incl S z) := by
  cases x with
  | ob a => rfl
  | cell η => rfl
  | @mor a b f =>
    cases y with
    | ob a => rfl
    | cell η => rfl
    | @mor b' c g =>
      cases z with
      | ob a => rfl
      | cell η => rfl
      | @mor c' d k =>
        by_cases h : b = b' ∧ c = c'
        · obtain ⟨h, h'⟩ := h
          subst h; subst h'
          rw [asInv_eq]; exact (asInv_eq _ _ _).symm
        · have h' : ¬ (b.1 = b'.1 ∧ c.1 = c'.1) := fun e => h ⟨Subtype.ext e.1, Subtype.ext e.2⟩
          simp only [Cell.asInv, incl, dif_neg h, dif_neg h']

theorem i_fun {n : ℕ} (o : Op n) (v : Fin n → Cell (Sub S)) :
    incl S (FirstOrder.Language.Structure.funMap (L := Lang) (n := n) o v) =
      FirstOrder.Language.Structure.funMap (L := Lang) (n := n) o (fun i => incl S (v i)) := by
  cases o
  · change incl S (v 0).src = (incl S (v 0)).src
    cases v 0 <;> rfl
  · change incl S (v 0).tgt = (incl S (v 0)).tgt
    cases v 0 <;> rfl
  · change incl S (v 0).one = (incl S (v 0)).one
    cases v 0 <;> rfl
  · change incl S (v 0).lu = (incl S (v 0)).lu
    cases v 0 <;> rfl
  · change incl S (v 0).luInv = (incl S (v 0)).luInv
    cases v 0 <;> rfl
  · change incl S (v 0).ru = (incl S (v 0)).ru
    cases v 0 <;> rfl
  · change incl S (v 0).ruInv = (incl S (v 0)).ruInv
    cases v 0 <;> rfl
  · exact i_comp S _ _
  · exact i_vcomp S _ _
  · exact i_wl S _ _
  · exact i_wr S _ _
  · exact i_as S _ _ _
  · exact i_asInv S _ _ _

/-- The cells of the sub-bicategory are the substructure. -/
noncomputable def inclEquiv : Lang.Equiv (Cell (Sub S)) S where
  toEquiv := Equiv.ofBijective (fun x => ⟨incl S x, incl_mem S x⟩)
    ⟨fun _ _ h => incl_inj S (congrArg Subtype.val h), fun y => by
      obtain ⟨x, hx⟩ := incl_surj S y.1 y.2
      exact ⟨x, Subtype.ext hx⟩⟩
  map_fun' o v := Subtype.ext (i_fun S o v)
  map_rel' r _ := nomatch r

theorem coe_eqToHom {a b : Sub S} {f g : a ⟶ b} (h : f = g) :
    (eqToHom h).1 = eqToHom (congrArg Subtype.val h) := by subst h; rfl

theorem strict (h : Bicategory.Strict B) : Bicategory.Strict (Sub S) where
  id_comp f := Subtype.ext (h.id_comp f.1)
  comp_id f := Subtype.ext (h.comp_id f.1)
  assoc f g k := Subtype.ext (h.assoc f.1 g.1 k.1)
  leftUnitor_eqToIso f := by
    ext; refine Subtype.ext ?_
    rw [eqToIso.hom, coe_eqToHom]
    exact congrArg Iso.hom (h.leftUnitor_eqToIso f.1)
  rightUnitor_eqToIso f := by
    ext; refine Subtype.ext ?_
    rw [eqToIso.hom, coe_eqToHom]
    exact congrArg Iso.hom (h.rightUnitor_eqToIso f.1)
  associator_eqToIso f g k := by
    ext; refine Subtype.ext ?_
    rw [eqToIso.hom, coe_eqToHom]
    exact congrArg Iso.hom (h.associator_eqToIso f.1 g.1 k.1)

instance (n : ℕ) : Countable (Op n) := by
  refine ⟨⟨fun o => match o with
    | .src => 0 | .tgt => 1 | .one => 2 | .leftUnitor => 3 | .leftUnitorInv => 4
    | .rightUnitor => 5 | .rightUnitorInv => 6 | .comp => 0 | .vcomp => 1 | .whiskerLeft => 2
    | .whiskerRight => 3 | .assoc => 0 | .assocInv => 1, ?_⟩⟩
  intro x y h
  cases x <;> cases y <;> first | rfl | (exact absurd h (by decide))

theorem lang_card : Lang.card ≤ Cardinal.aleph0 := by
  have : Countable (Σ n, Op n) := inferInstance
  have h2 : Countable (Σ _ : ℕ, Empty) := inferInstance
  have : Countable Lang.Symbols := by
    unfold FirstOrder.Language.Symbols
    exact @instCountableSum _ _ this h2
  exact Cardinal.mk_le_aleph0_iff.2 this

theorem trans' {a b c : B} (h : Nonempty (a ≌ b)) (h' : Nonempty (b ≌ c)) : Nonempty (a ≌ c) := by
  obtain ⟨e⟩ := h; obtain ⟨e'⟩ := h'
  refine ⟨Bicategory.Equivalence.mkOfAdjointifyCounit (f := e.hom ≫ e'.hom) (g := e'.inv ≫ e.inv) ?_ ?_⟩
  · exact e.unit ≪≫ whiskerLeftIso e.hom ((λ_ e.inv).symm ≪≫ whiskerRightIso e'.unit e.inv ≪≫
      α_ _ _ _) ≪≫ (α_ _ _ _).symm
  · exact α_ _ _ _ ≪≫ whiskerLeftIso e'.inv ((α_ _ _ _).symm ≪≫ whiskerRightIso e.counit e'.hom ≪≫
      λ_ _) ≪≫ e'.counit

theorem symm' {a b : B} (h : Nonempty (a ≌ b)) : Nonempty (b ≌ a) := by
  obtain ⟨e⟩ := h
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit e.counit.symm e.unit.symm⟩

theorem general (B : Type 1) [Bicategory.{0, 0} B]
    (hB : ∃ s : Set B, ¬ s.Countable ∧ s.Pairwise fun a b => IsEmpty (a ≌ b)) :
    HasInequivalentTwin B := by
  obtain ⟨s, hs, hp⟩ := hB
  have hinf : Infinite (Cell B) := by
    by_contra hf
    rw [not_infinite_iff_finite] at hf
    have : Finite B := Finite.of_injective (Cell.ob (B := B)) (fun _ _ h => by cases h; rfl)
    exact hs (Set.to_countable s)
  obtain ⟨T, -, hT⟩ := FirstOrder.Language.exists_elementarySubstructure_card_eq Lang (M := Cell B) ∅
    Cardinal.aleph0.{0} le_rfl (by simp) (by simpa using lang_card) (by simp)
  have hTc : Countable T := by
    rw [← Cardinal.mk_le_aleph0_iff]
    simpa using hT.le
  let S : Lang.Substructure (Cell B) := T.toSubstructure
  have hc : Countable (Cell (Sub S)) := by
    have : Countable S := hTc
    exact (inclEquiv S).toEquiv.injective.countable
  have hc' : Countable (Sub S) :=
    Function.Injective.countable (f := Cell.ob (B := Sub S)) (fun _ _ h => by cases h; rfl)
  refine ⟨Sub S, subBicat S, hc, strict S, ?_, ?_, ?_⟩
  · exact (FirstOrder.Language.StrongHomClass.elementarilyEquivalent (inclEquiv S)).trans T.elementarilyEquivalent
  · rintro ⟨F, hF⟩
    choose d hd using hF
    refine hs ?_
    have hi : Function.Injective (fun x : s => d x.1) := by
      intro x y hxy
      by_contra hne
      have h1 := hd x.1
      have h2 := hd y.1
      have hxy' : d x.1 = d y.1 := hxy
      rw [hxy'] at h1
      exact not_nonempty_iff.2 (hp x.2 y.2 fun h => hne (Subtype.ext h)) (trans' (symm' h1) h2)
    exact hi.countable
  · rintro ⟨F, hF⟩
    refine hs ?_
    have hi : Function.Injective (fun x : s => F.obj x.1) := by
      intro x y hxy
      by_contra hne
      have hxy' : F.obj x.1 = F.obj y.1 := hxy
      exact not_nonempty_iff.2 (hp x.2 y.2 fun h => hne (Subtype.ext h))
        (hF _ _ (hxy' ▸ ⟨Bicategory.Equivalence.id _⟩))
    exact hi.countable

/-! ### Quasicategories -/

/-- The nerve of a set regarded as a discrete category. -/
def disc (X : Type) : SSet.QCat.{0} := ⟨nerve (Discrete X), inferInstance⟩

theorem disc_ext {X : Type} {n : ℕ} (s t : ComposableArrows (Discrete X) n)
    (h : ∀ i, s.obj i = t.obj i) : s = t :=
  CategoryTheory.Functor.ext h (fun _ _ _ => Subsingleton.elim _ _)

theorem ho_eq (K : SSet.{0}) (hK : ∀ (x y : K.obj (Opposite.op (SimplexCategory.mk 0)))
      (e : K.obj (Opposite.op (SimplexCategory.mk 1))),
      K.map (SimplexCategory.δ 1).op e = x → K.map (SimplexCategory.δ 0).op e = y → x = y)
    (p q : SSet.hoFunctor.obj K) (m : p ⟶ q) : p = q := by
  let V := (SSet.truncation 2).obj K
  let W : MorphismProperty V.HomotopyCategory := fun x y _ => x = y
  have hW : W.IsMultiplicative :=
    { id_mem := fun _ => rfl
      comp_mem := fun _ _ h h' => Eq.trans h h' }
  have h : W = ⊤ := SSet.Truncated.HomotopyCategory.morphismProperty_eq_top (fun {x y} e => by
    have : x = y := hK x y e.edge e.src_eq e.tgt_eq
    exact congrArg _ this)
  have h2 : W (X := p) (Y := q) m := by rw [h]; trivial
  exact h2

/-- Vertices of the internal hom into a discrete nerve that are joined by an edge are equal. -/
theorem hom_edge (A : SSet.{0}) (X : Type)
    (x y : (CategoryTheory.Functor.functorHom A (nerve (Discrete X))).obj
      (Opposite.op (SimplexCategory.mk 0)))
    (e : (CategoryTheory.Functor.functorHom A (nerve (Discrete X))).obj
      (Opposite.op (SimplexCategory.mk 1)))
    (h1 : (CategoryTheory.Functor.functorHom A (nerve (Discrete X))).map (SimplexCategory.δ 1).op e = x)
    (h0 : (CategoryTheory.Functor.functorHom A (nerve (Discrete X))).map (SimplexCategory.δ 0).op e = y) :
    x = y := by
  subst h1 h0
  have base : ∀ a : A.obj (Opposite.op (SimplexCategory.mk 0)),
      e.app _ (SimplexCategory.δ 1).op a = e.app _ (SimplexCategory.δ 0).op a := by
    intro a
    let a1 := A.map (SimplexCategory.σ 0).op a
    have k : ∀ i : Fin 2, A.map (SimplexCategory.δ i).op a1 = a := by
      intro i
      have hc : SimplexCategory.δ i ≫ SimplexCategory.σ (0 : Fin 1) = 𝟙 (SimplexCategory.mk 0) := by
        ext j; exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
      have := ConcreteCategory.congr_hom (A.map_comp (SimplexCategory.σ (0 : Fin 1)).op
        (SimplexCategory.δ i).op) a
      rw [← op_comp, hc, op_id, A.map_id] at this
      exact this.symm
    let s := e.app _ (𝟙 _) a1
    have k2 : ∀ i : Fin 2, e.app _ (SimplexCategory.δ i).op a =
        (nerve (Discrete X)).map (SimplexCategory.δ i).op s := by
      intro i
      have := ConcreteCategory.congr_hom (e.naturality (SimplexCategory.δ i).op (𝟙 _)) a1
      have h3 : (nerve (Discrete X)).map (SimplexCategory.δ i).op s =
          e.app _ (𝟙 _ ≫ (SimplexCategory.δ i).op) (A.map (SimplexCategory.δ i).op a1) := this.symm
      rw [h3, k i, Category.id_comp]
    rw [k2, k2]
    refine disc_ext _ _ fun i => ?_
    exact Discrete.ext (Discrete.eq_of_hom (s.map (homOfLE (Fin.zero_le _)))).symm |>.trans
      (Discrete.ext (Discrete.eq_of_hom (s.map (homOfLE (Fin.zero_le _)))))
  refine CategoryTheory.Functor.functorHom_ext fun Y f => ?_
  refine ConcreteCategory.hom_ext _ _ fun a => ?_
  refine disc_ext _ _ fun i => ?_
  let ι : SimplexCategory.mk 0 ⟶ Y.unop := SimplexCategory.const _ _ i
  have key : ∀ j : Fin 2, (nerve (Discrete X)).map ι.op (e.app Y ((SimplexCategory.δ j).op ≫ f) a) =
      e.app _ (SimplexCategory.δ j).op (A.map ι.op a) := by
    intro j
    have := ConcreteCategory.congr_hom (e.naturality ι.op ((SimplexCategory.δ j).op ≫ f)) a
    have h3 : (nerve (Discrete X)).map ι.op (e.app Y ((SimplexCategory.δ j).op ≫ f) a) =
        e.app _ (((SimplexCategory.δ j).op ≫ f) ≫ ι.op) (A.map ι.op a) := this.symm
    have h4 : f ≫ ι.op = 𝟙 _ := by
      apply Quiver.Hom.unop_inj
      ext j; exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
    rw [h3, Category.assoc, h4, Category.comp_id]
  have h5 := (key 1).trans ((base _).trans (key 0).symm)
  exact congrArg (fun t : ComposableArrows (Discrete X) 0 => t.obj 0) h5

theorem two_cell_eq {A : SSet.QCat.{0}} {X : Type}
    {p q : (SSet.QCat.bicategory.{0}).toCategoryStruct.toQuiver.Hom A (disc X)}
    (η : p ⟶ q) : p = q :=
  CatEnrichedOrdinary.homEquiv.injective (ho_eq _ (hom_edge A.obj X) _ _ η.base')

/-- The action of a map of quasicategories on vertices. -/
def app0 {A C : SSet.QCat.{0}} (f : (SSet.QCat.bicategory.{0}).toCategoryStruct.toQuiver.Hom A C) :
    A.obj.obj (Opposite.op (SimplexCategory.mk 0)) → C.obj.obj (Opposite.op (SimplexCategory.mk 0)) :=
  fun a => (InducedCategory.Hom.hom f).app _ a

theorem equiv_of (X Y : Type) (e : disc X ≌ disc Y) : Nonempty (X ≃ Y) := by
  have h1 := two_cell_eq e.unit.hom
  have h2 := two_cell_eq e.counit.hom
  let E : (nerve (Discrete X)).obj (Opposite.op (SimplexCategory.mk 0)) ≃
      (nerve (Discrete Y)).obj (Opposite.op (SimplexCategory.mk 0)) :=
    { toFun := app0 e.hom
      invFun := app0 e.inv
      left_inv := fun a => (congrFun (congrArg app0 h1) a).symm
      right_inv := fun a => congrFun (congrArg app0 h2) a }
  exact ⟨discreteEquiv.symm.trans (nerveEquiv.symm.trans (E.trans (nerveEquiv.trans discreteEquiv)))⟩

theorem qcat : ∃ s : Set SSet.QCat.{0}, ¬ s.Countable ∧ s.Pairwise fun a b => IsEmpty (a ≌ b) := by
  have key : ∀ c c' : Cardinal.{0}, Nonempty (disc c.out ≌ disc c'.out) → c = c' := by
    rintro c c' ⟨e⟩
    obtain ⟨f⟩ := equiv_of _ _ e
    rw [← Cardinal.mk_out c, ← Cardinal.mk_out c']
    exact Cardinal.mk_congr f
  refine ⟨Set.range fun c : Cardinal.{0} => disc c.out, ?_, ?_⟩
  · intro h
    have hi : Function.Injective (fun c : Cardinal.{0} => disc c.out) := by
      intro c c' h
      have h' : disc c.out = disc c'.out := h
      exact key c c' (h' ▸ ⟨Bicategory.Equivalence.id _⟩)
    have h3 : Countable Cardinal.{0} := by
      have := h.to_subtype
      exact (Set.rangeFactorization_injective.2 hi).countable
    have : Small.{0} Cardinal.{0} := Countable.toSmall _
    exact not_small_cardinal this
  · rintro _ ⟨c, rfl⟩ _ ⟨c', rfl⟩ hne
    rw [← not_nonempty_iff]
    intro h
    exact hne (by rw [key c c' h])

end Twin

theorem OMA.solution : type_of% @OMA.S_mo_345951.main :=
  ⟨Twin.general _ Twin.qcat, fun B _ h => Twin.general B h⟩
