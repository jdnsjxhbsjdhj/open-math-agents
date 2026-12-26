import OMAStatements.S_mo_455750

namespace OMA.Proof_mo_455750

open CategoryTheory Limits Opposite

/-! ### Closed subsets of a directed poset -/

section Closure

variable {κ : Cardinal.{0}} [Fact κ.IsRegular] {J : Type} [PartialOrder J] [IsCardinalFiltered J κ]

abbrev Idx (κ : Cardinal.{0}) : Type := κ.ord.ToType

/-- Chosen upper bounds of small families. -/
noncomputable def ub (T : Set (Idx κ)) (hT : HasCardinalLT T κ) (g : T → J) : J :=
  IsCardinalFiltered.max g hT

lemma le_ub (T : Set (Idx κ)) (hT : HasCardinalLT T κ) (g : T → J) (t : T) : g t ≤ ub T hT g :=
  leOfHom (IsCardinalFiltered.toMax g hT t)

variable (κ) in
def Closed (B : Set J) : Prop :=
  ∀ (T : Set (Idx κ)) (hT : HasCardinalLT T κ) (g : T → J), (∀ t, g t ∈ B) → ub T hT g ∈ B

lemma exists_emb (S : Type) (hS : HasCardinalLT S κ) : Nonempty (S ↪ Idx κ) := by
  rw [← Cardinal.le_def, Cardinal.mk_ord_toType]
  exact ((hasCardinalLT_iff_cardinal_mk_lt _ _).1 hS).le

lemma Closed.filtered {B : Set J} (hB : Closed κ B) : IsCardinalFiltered B κ := by
  refine isCardinalFiltered_preorder _ _ fun S s hS => ?_
  have hS' : HasCardinalLT S κ := (hasCardinalLT_iff_cardinal_mk_lt _ _).2 hS
  obtain ⟨e⟩ := exists_emb S hS'
  let E : S ≃ Set.range e := Equiv.ofInjective e e.injective
  have hT : HasCardinalLT (Set.range e) κ := (hasCardinalLT_iff_of_equiv E κ).1 hS'
  refine ⟨⟨ub (Set.range e) hT (fun t => (s (E.symm t)).1), hB _ _ _ fun t => (s _).2⟩,
    fun k => ?_⟩
  have h := le_ub (Set.range e) hT (fun t => (s (E.symm t)).1) (E k)
  simp only [Equiv.symm_apply_apply] at h
  exact h

variable (κ) in
def cl (X : Set J) : Set J := {x | ∀ B : Set J, Closed κ B → X ⊆ B → x ∈ B}

lemma cl_closed (X : Set J) : Closed κ (cl κ X) := fun T hT g hg B hB hX =>
  hB T hT g fun t => hg t B hB hX

lemma subset_cl (X : Set J) : X ⊆ cl κ X := fun _ hx _ _ hX => hX hx

lemma cl_min {X B : Set J} (hB : Closed κ B) (h : X ⊆ B) : cl κ X ⊆ B := fun _ hx => hx B hB h

variable (κ) in
def cl2 (b : Set J) (N : J → Set J) : Set J :=
  {x | ∀ B : Set J, Closed κ B → b ⊆ B → (∀ i ∈ B, N i ⊆ B) → x ∈ B}

lemma cl2_closed (b : Set J) (N : J → Set J) : Closed κ (cl2 κ b N) :=
  fun T hT g hg B hB hb hN => hB T hT g fun t => hg t B hB hb hN

lemma subset_cl2 (b : Set J) (N : J → Set J) : b ⊆ cl2 κ b N := fun _ hx _ _ hb _ => hb hx

lemma cl2_step (b : Set J) (N : J → Set J) (i : J) (hi : i ∈ cl2 κ b N) : N i ⊆ cl2 κ b N :=
  fun _ hx B hB hb hN => hN i (hi B hB hb hN) hx

/-- Codes for the elements of a closed set. -/
inductive W (κ : Cardinal.{0}) (A : Type) : Type
  | base (a : A) : W κ A
  | step (s : Idx κ) (x : W κ A) : W κ A
  | sup (T : Set (Idx κ)) (hT : HasCardinalLT T κ) (f : T → W κ A) : W κ A

noncomputable def val {A : Type} (β : A → J) (st : J → Idx κ → J) : W κ A → J
  | .base a => β a
  | .step s x => st (val β st x) s
  | .sup T hT f => ub T hT (fun t => val β st (f t))

lemma cl2_card {A : Type} (β : A → J) (N : J → Set J) (hN : ∀ i, HasCardinalLT (N i) κ)
    (κ' : Cardinal.{0}) (hκ' : HasCardinalLT (W κ A) κ') :
    HasCardinalLT (cl2 κ (Set.range β) N) κ' := by
  have h1 : ∀ i, ∃ h : Idx κ → J, N i ⊆ Set.range h := by
    intro i
    obtain ⟨e⟩ := exists_emb (N i) (hN i)
    refine ⟨Function.extend e Subtype.val (fun _ => i), fun y hy => ⟨e ⟨y, hy⟩, ?_⟩⟩
    rw [e.injective.extend_apply]
  choose st hst using h1
  have h2 : cl2 κ (Set.range β) N ⊆ Set.range (val (κ := κ) β st) := by
    intro x hx
    refine hx _ ?_ ?_ ?_
    · intro T hT g hg
      choose f hf using hg
      refine ⟨.sup T hT f, ?_⟩
      show ub T hT (fun t => val β st (f t)) = _
      congr 1
      funext t
      exact hf t
    · rintro _ ⟨a, rfl⟩
      exact ⟨.base a, rfl⟩
    · rintro _ ⟨x, rfl⟩ y hy
      obtain ⟨s, hs⟩ := hst _ hy
      exact ⟨.step s x, hs⟩
  have h3 : HasCardinalLT (Set.range (val (κ := κ) β st)) κ' :=
    hκ'.of_surjective _ Set.rangeFactorization_surjective
  exact h3.of_injective (Set.inclusion h2) (Set.inclusion_injective h2)

end Closure

/-! ### Colimits over closed subsets -/

section Colim

variable {C : Type 1} [Category.{0} C] {κ : Cardinal.{0}} [Fact κ.IsRegular]
  [HasCardinalFilteredColimits.{0} C κ]
  {J : Type} [PartialOrder J] [IsCardinalFiltered J κ]

def incl (B : Set J) : B ⥤ J where
  obj x := x.1
  map f := homOfLE (leOfHom f)

variable (κ) in
structure Good (b : Set J) where
  S : Set J
  closed : Closed κ S
  sub : b ⊆ S

variable (D : J ⥤ C) {b : Set J}

instance hcE (G : Good κ b) : HasColimit (incl G.S ⋙ D) := by
  have := G.closed.filtered
  have := HasCardinalFilteredColimits.hasColimitsOfShape C κ G.S
  infer_instance

noncomputable def EE (G : Good κ b) : C := colimit (incl G.S ⋙ D)

noncomputable def iE (G : Good κ b) (j : J) (hj : j ∈ G.S) : D.obj j ⟶ EE D G :=
  colimit.ι (incl G.S ⋙ D) ⟨j, hj⟩

lemma iE_w (G : Good κ b) (j j' : J) (hj : j ∈ G.S) (hj' : j' ∈ G.S) (h : j ≤ j') :
    D.map (homOfLE h) ≫ iE D G j' hj' = iE D G j hj :=
  colimit.w (incl G.S ⋙ D) (homOfLE h : (⟨j, hj⟩ : G.S) ⟶ ⟨j', hj'⟩)

lemma E_ext (G : Good κ b) {Z : C} (g h : EE D G ⟶ Z)
    (H : ∀ j hj, iE D G j hj ≫ g = iE D G j hj ≫ h) : g = h :=
  colimit.hom_ext fun j => H j.1 j.2

lemma E_desc (G : Good κ b) {Z : C} (t : ∀ j, j ∈ G.S → (D.obj j ⟶ Z))
    (ht : ∀ j j' hj hj' (h : j ≤ j'), D.map (homOfLE h) ≫ t j' hj' = t j hj) :
    ∃ g : EE D G ⟶ Z, ∀ j hj, iE D G j hj ≫ g = t j hj := by
  let c : Cocone (incl G.S ⋙ D) :=
    { pt := Z
      ι := { app := fun j => t j.1 j.2
             naturality := fun j j' f => by
               exact (ht j.1 j'.1 j.2 j'.2 (leOfHom f)).trans (Category.comp_id _).symm } }
  exact ⟨colimit.desc _ c, fun j hj => colimit.ι_desc c ⟨j, hj⟩⟩

lemma tr_exists (G G' : Good κ b) (h : G.S ⊆ G'.S) :
    ∃ g : EE D G ⟶ EE D G', ∀ j hj, iE D G j hj ≫ g = iE D G' j (h hj) :=
  E_desc D G (fun j hj => iE D G' j (h hj)) fun j j' _ _ hjj => iE_w D G' j j' _ _ hjj

noncomputable def tr (G G' : Good κ b) (h : G.S ⊆ G'.S) : EE D G ⟶ EE D G' :=
  (tr_exists D G G' h).choose

lemma iE_tr (G G' : Good κ b) (h : G.S ⊆ G'.S) (j : J) (hj : j ∈ G.S) :
    iE D G j hj ≫ tr D G G' h = iE D G' j (h hj) :=
  (tr_exists D G G' h).choose_spec j hj

lemma tr_id (G : Good κ b) (h : G.S ⊆ G.S) : tr D G G h = 𝟙 _ :=
  E_ext D G _ _ fun j hj => by rw [iE_tr, Category.comp_id]

lemma tr_comp (G G' G'' : Good κ b) (h : G.S ⊆ G'.S) (h' : G'.S ⊆ G''.S) :
    tr D G G' h ≫ tr D G' G'' h' = tr D G G'' (h.trans h') :=
  E_ext D G _ _ fun j hj => by rw [← Category.assoc, iE_tr, iE_tr, iE_tr]

/-- A factorization of f through the stages of a presentation of its target. -/
structure Fac {A : Type} [SmallCategory A] {K L : C} (pK : ColimitPresentation A K)
    (pL : ColimitPresentation J L) (f : K ⟶ L) where
  i : A → J
  p : ∀ a, pK.diag.obj a ⟶ pL.diag.obj (i a)
  hp : ∀ a, p a ≫ pL.ι.app (i a) = pK.ι.app a ≫ f
  m : (Σ a a' : A, a ⟶ a') → J
  h1 : ∀ x, i x.1 ≤ m x
  h2 : ∀ x, i x.2.1 ≤ m x
  hm : ∀ x, p x.1 ≫ pL.diag.map (homOfLE (h1 x)) =
    pK.diag.map x.2.2 ≫ p x.2.1 ≫ pL.diag.map (homOfLE (h2 x))

variable {A : Type} [SmallCategory A] {K L : C} {pK : ColimitPresentation A K}
  {pL : ColimitPresentation J L} {f : K ⟶ L}

omit [HasCardinalFilteredColimits.{0} C κ] in
variable (κ) in
lemma fac_exists (pK : ColimitPresentation A K) (pL : ColimitPresentation J L) (f : K ⟶ L)
    (hK : ∀ a, IsCardinalPresentable (pK.diag.obj a) κ) : Nonempty (Fac pK pL f) := by
  have h : ∀ a, ∃ (j : J) (g : pK.diag.obj a ⟶ pL.diag.obj j),
      g ≫ pL.ι.app j = pK.ι.app a ≫ f := fun a =>
    IsCardinalPresentable.exists_hom_of_isColimit κ pL.isColimit (pK.ι.app a ≫ f)
  choose i p hp using h
  have h' : ∀ x : (Σ a a' : A, a ⟶ a'), ∃ (j : J) (u : i x.1 ⟶ j) (v : i x.2.1 ⟶ j),
      p x.1 ≫ pL.diag.map u = (pK.diag.map x.2.2 ≫ p x.2.1) ≫ pL.diag.map v := by
    intro x
    refine IsCardinalPresentable.exists_eq_of_isColimit κ pL.isColimit (p x.1)
      (pK.diag.map x.2.2 ≫ p x.2.1) ?_
    show p x.1 ≫ pL.ι.app (i x.1) = (pK.diag.map x.2.2 ≫ p x.2.1) ≫ pL.ι.app (i x.2.1)
    rw [Category.assoc, hp, hp, ← Category.assoc, pK.w]
  choose m u v huv using h'
  exact ⟨⟨i, p, hp, m, fun x => leOfHom (u x), fun x => leOfHom (v x), fun x => by
    rw [← Category.assoc]
    exact huv x⟩⟩

/-- The stages used by a factorization. -/
def Fac.bs (φ : Fac pK pL f) : Set J := Set.range (Sum.elim φ.i φ.m)

lemma Fac.i_mem (φ : Fac pK pL f) (a : A) : φ.i a ∈ φ.bs := ⟨Sum.inl a, rfl⟩
lemma Fac.m_mem (φ : Fac pK pL f) (x) : φ.m x ∈ φ.bs := ⟨Sum.inr x, rfl⟩

lemma K_ext (pK : ColimitPresentation A K) {Z : C} (g h : K ⟶ Z)
    (H : ∀ a, pK.ι.app a ≫ g = pK.ι.app a ≫ h) : g = h :=
  pK.isColimit.hom_ext H

lemma P_desc {A : Type} [SmallCategory A] {K : C} (pK : ColimitPresentation A K) {Z : C}
    (t : ∀ a, pK.diag.obj a ⟶ Z)
    (ht : ∀ a a' (u : a ⟶ a'), pK.diag.map u ≫ t a' = t a) :
    ∃ g : K ⟶ Z, ∀ a, pK.ι.app a ≫ g = t a := by
  let c : Cocone pK.diag :=
    { pt := Z
      ι := { app := t
             naturality := fun a a' u => by
               exact (ht a a' u).trans (Category.comp_id _).symm } }
  exact ⟨pK.isColimit.desc c, fun a => pK.isColimit.fac c a⟩

lemma kE_exists (φ : Fac pK pL f) (G : Good κ φ.bs) :
    ∃ g : K ⟶ EE pL.diag G, ∀ a, pK.ι.app a ≫ g =
      φ.p a ≫ iE pL.diag G (φ.i a) (G.sub (φ.i_mem a)) := by
  refine P_desc pK (fun a => φ.p a ≫ iE pL.diag G (φ.i a) (G.sub (φ.i_mem a))) ?_
  intro a a' u
  have hm := φ.hm ⟨a, a', u⟩
  have h1 := iE_w pL.diag G _ _ (G.sub (φ.i_mem a)) (G.sub (φ.m_mem ⟨a, a', u⟩))
    (φ.h1 ⟨a, a', u⟩)
  have h2 := iE_w pL.diag G _ _ (G.sub (φ.i_mem a')) (G.sub (φ.m_mem ⟨a, a', u⟩))
    (φ.h2 ⟨a, a', u⟩)
  dsimp only at hm h1 h2
  rw [← h1, ← h2, ← Category.assoc (φ.p a), hm]
  simp only [Category.assoc]

noncomputable def kE (φ : Fac pK pL f) (G : Good κ φ.bs) : K ⟶ EE pL.diag G :=
  (kE_exists φ G).choose

lemma kE_spec (φ : Fac pK pL f) (G : Good κ φ.bs) (a : A) :
    pK.ι.app a ≫ kE φ G = φ.p a ≫ iE pL.diag G (φ.i a) (G.sub (φ.i_mem a)) :=
  (kE_exists φ G).choose_spec a

lemma kE_tr (φ : Fac pK pL f) (G G' : Good κ φ.bs) (h : G.S ⊆ G'.S) :
    kE φ G ≫ tr pL.diag G G' h = kE φ G' :=
  K_ext pK _ _ fun a => by
    rw [← Category.assoc, kE_spec, kE_spec, Category.assoc, iE_tr]

lemma piE (φ : Fac pK pL f) (G : Good κ φ.bs) :
    ∃ g : EE pL.diag G ⟶ L, (∀ j hj, iE pL.diag G j hj ≫ g = pL.ι.app j) ∧ kE φ G ≫ g = f := by
  obtain ⟨g, hg⟩ := E_desc pL.diag G (fun j _ => (pL.ι.app j : pL.diag.obj j ⟶ L))
    fun j j' _ _ h => pL.w (homOfLE h)
  refine ⟨g, hg, K_ext pK _ _ fun a => ?_⟩
  rw [← Category.assoc, kE_spec, Category.assoc, hg]
  exact φ.hp a

/-! ### Cokernel pairs -/

variable [∀ (X Y : C) (g : X ⟶ Y), HasPushout g g]

noncomputable def Zo (φ : Fac pK pL f) (G : Good κ φ.bs) : C := pushout (kE φ G) (kE φ G)

noncomputable def leg (φ : Fac pK pL f) (G : Good κ φ.bs) (s : Bool) : EE pL.diag G ⟶ Zo φ G :=
  if s then pushout.inl (kE φ G) (kE φ G) else pushout.inr (kE φ G) (kE φ G)

lemma leg_cond (φ : Fac pK pL f) (G : Good κ φ.bs) (s t : Bool) :
    kE φ G ≫ leg φ G s = kE φ G ≫ leg φ G t := by
  cases s <;> cases t
  · rfl
  · exact pushout.condition.symm
  · exact pushout.condition
  · rfl

lemma Z_ext (φ : Fac pK pL f) (G : Good κ φ.bs) {T : C} (g h : Zo φ G ⟶ T)
    (H : ∀ s, leg φ G s ≫ g = leg φ G s ≫ h) : g = h :=
  pushout.hom_ext (H true) (H false)

lemma Z_desc (φ : Fac pK pL f) (G : Good κ φ.bs) {T : C} (t : Bool → (EE pL.diag G ⟶ T))
    (ht : kE φ G ≫ t true = kE φ G ≫ t false) :
    ∃ g : Zo φ G ⟶ T, ∀ s, leg φ G s ≫ g = t s := by
  refine ⟨pushout.desc (t true) (t false) ht, fun s => ?_⟩
  cases s
  · exact pushout.inr_desc _ _ _
  · exact pushout.inl_desc _ _ _

lemma zm_exists (φ : Fac pK pL f) (G G' : Good κ φ.bs) (h : G.S ⊆ G'.S) :
    ∃ g : Zo φ G ⟶ Zo φ G', ∀ s, leg φ G s ≫ g = tr pL.diag G G' h ≫ leg φ G' s :=
  Z_desc φ G (fun s => tr pL.diag G G' h ≫ leg φ G' s) (by
    rw [← Category.assoc, ← Category.assoc, kE_tr]
    exact leg_cond φ G' _ _)

noncomputable def zm (φ : Fac pK pL f) (G G' : Good κ φ.bs) (h : G.S ⊆ G'.S) :
    Zo φ G ⟶ Zo φ G' := (zm_exists φ G G' h).choose

lemma leg_zm (φ : Fac pK pL f) (G G' : Good κ φ.bs) (h : G.S ⊆ G'.S) (s : Bool) :
    leg φ G s ≫ zm φ G G' h = tr pL.diag G G' h ≫ leg φ G' s :=
  (zm_exists φ G G' h).choose_spec s

/-- The closed set generated by a small set of stages. -/
def gd (φ : Fac pK pL f) (F : CardinalDirectedPoset.SetCardinalLT κ J) : Good κ φ.bs :=
  ⟨cl κ (φ.bs ∪ F.1), cl_closed _, Set.subset_union_left.trans (subset_cl _)⟩

lemma mem_gd (φ : Fac pK pL f) (F : CardinalDirectedPoset.SetCardinalLT κ J) (j : J)
    (hj : j ∈ F.1) : j ∈ (gd φ F).S := subset_cl _ (Or.inr hj)

lemma gd_le (φ : Fac pK pL f) (F : CardinalDirectedPoset.SetCardinalLT κ J) (G : Good κ φ.bs)
    (h : F.1 ⊆ G.S) : (gd φ F).S ⊆ G.S := cl_min G.closed (Set.union_subset G.sub h)

lemma gd_mono (φ : Fac pK pL f) (F F' : CardinalDirectedPoset.SetCardinalLT κ J) (h : F ≤ F') :
    (gd φ F).S ⊆ (gd φ F').S :=
  gd_le φ F (gd φ F') fun j hj => mem_gd φ F' j (h hj)

noncomputable def ZZ (φ : Fac pK pL f) : CardinalDirectedPoset.SetCardinalLT κ J ⥤ C where
  obj F := Zo φ (gd φ F)
  map {F F'} h := zm φ (gd φ F) (gd φ F') (gd_mono φ F F' (leOfHom h))
  map_id F := Z_ext φ _ _ _ fun s => by
    rw [leg_zm, tr_id, Category.id_comp, Category.comp_id]
  map_comp {F F' F''} h h' := Z_ext φ _ _ _ fun s => by
    rw [leg_zm, ← Category.assoc, leg_zm, Category.assoc, leg_zm, ← Category.assoc, tr_comp]

/-- Every stage is equalized in the cokernel pair after adding few further stages. -/
lemma equalize (φ : Fac pK pL f) [Epi f] (hP : ∀ j, IsCardinalPresentable (pL.diag.obj j) κ)
    (j : J) : ∃ F : Set J, HasCardinalLT F κ ∧ ∀ (G : Good κ φ.bs) (hj : j ∈ G.S), F ⊆ G.S →
      iE pL.diag G j hj ≫ leg φ G true = iE pL.diag G j hj ≫ leg φ G false := by
  have := HasCardinalFilteredColimits.hasColimitsOfShape C κ
    (CardinalDirectedPoset.SetCardinalLT κ J)
  let sg : J → CardinalDirectedPoset.SetCardinalLT κ J := fun j =>
    CardinalDirectedPoset.SetCardinalLT.singleton κ j
  obtain ⟨jZ, hjZ⟩ : ∃ jZ : ∀ F, Zo φ (gd (κ := κ) φ F) ⟶ colimit (ZZ (κ := κ) φ),
      ∀ F, jZ F = colimit.ι (ZZ (κ := κ) φ) F := ⟨fun F => colimit.ι (ZZ (κ := κ) φ) F, fun _ => rfl⟩
  have hjw : ∀ F F' (h : F ≤ F'), jZ F =
      zm φ (gd φ F) (gd φ F') (gd_mono φ F F' h) ≫ jZ F' := by
    intro F F' h
    rw [hjZ, hjZ]
    exact (colimit.w (ZZ (κ := κ) φ) (homOfLE h)).symm
  obtain ⟨Q, hQd⟩ : ∃ Q : ∀ (F : CardinalDirectedPoset.SetCardinalLT κ J) (j : J)
      (_ : j ∈ (gd φ F).S) (_ : Bool), pL.diag.obj j ⟶ colimit (ZZ (κ := κ) φ),
      ∀ F j hj s, Q F j hj s = (iE pL.diag (gd φ F) j hj ≫ leg φ (gd φ F) s) ≫ jZ F :=
    ⟨_, fun _ _ _ _ => rfl⟩
  have hstep : ∀ F F' (h : F ≤ F') j hj s, Q F j hj s = Q F' j (gd_mono φ F F' h hj) s := by
    intro F F' h j hj s
    rw [hQd, hQd, hjw F F' h]
    calc (iE pL.diag (gd φ F) j hj ≫ leg φ (gd φ F) s) ≫
          zm φ (gd φ F) (gd φ F') (gd_mono φ F F' h) ≫ jZ F'
        = (iE pL.diag (gd φ F) j hj ≫ leg φ (gd φ F) s ≫
          zm φ (gd φ F) (gd φ F') (gd_mono φ F F' h)) ≫ jZ F' := by simp only [Category.assoc]
      _ = _ := by rw [leg_zm, ← Category.assoc (iE pL.diag (gd φ F) j hj), iE_tr]
  have hun : ∀ F F' : CardinalDirectedPoset.SetCardinalLT κ J, ∃ F'', F ≤ F'' ∧ F' ≤ F'' :=
    fun F F' => ⟨⟨F.1 ∪ F'.1, hasCardinalLT_union (Cardinal.IsRegular.aleph0_le Fact.out)
      F.2 F'.2⟩, Set.subset_union_left, Set.subset_union_right⟩
  have hind : ∀ F F' j hj hj' s, Q F j hj s = Q F' j hj' s := by
    intro F F' j hj hj' s
    obtain ⟨F'', h1, h2⟩ := hun F F'
    rw [hstep F F'' h1, hstep F' F'' h2]
  have hsg : ∀ j, j ∈ (gd φ (sg j)).S := fun j => mem_gd φ _ j (Set.mem_singleton j)
  have hdesc : ∀ s, ∃ g : L ⟶ colimit (ZZ (κ := κ) φ), ∀ j, pL.ι.app j ≫ g = Q (sg j) j (hsg j) s := by
    intro s
    refine P_desc pL (fun j => Q (sg j) j (hsg j) s) ?_
    intro j j' u
    obtain ⟨F, h1, h2⟩ := hun (sg j) (sg j')
    have hj : j ∈ (gd φ F).S := gd_mono φ _ _ h1 (hsg j)
    have hj' : j' ∈ (gd φ F).S := gd_mono φ _ _ h2 (hsg j')
    rw [hind (sg j) F j (hsg j) hj, hind (sg j') F j' (hsg j') hj']
    have hw := iE_w pL.diag (gd φ F) j j' hj hj' (leOfHom u)
    rw [hQd, hQd, ← hw]
    show pL.diag.map (homOfLE (leOfHom u)) ≫ _ = _
    simp only [Category.assoc]
  choose g hg using hdesc
  have hfg : f ≫ g true = f ≫ g false := by
    refine K_ext pK _ _ fun a => ?_
    have h : ∀ s, pK.ι.app a ≫ f ≫ g s = (pK.ι.app a ≫ kE φ (gd φ (sg (φ.i a))) ≫
        leg φ (gd φ (sg (φ.i a))) s) ≫ jZ (sg (φ.i a)) := by
      intro s
      have e1 : pK.ι.app a ≫ f ≫ g s = φ.p a ≫ pL.ι.app (φ.i a) ≫ g s := by
        rw [← Category.assoc, ← φ.hp a, Category.assoc]
      rw [e1, hg, hQd, ← Category.assoc (pK.ι.app a), kE_spec]
      simp only [Category.assoc]
    rw [h, h, leg_cond φ _ true false]
  have hgg : g true = g false := (cancel_epi f).1 hfg
  have hQ : Q (sg j) j (hsg j) true = Q (sg j) j (hsg j) false := by
    rw [← hg, ← hg, hgg]
  rw [hQd, hQd, hjZ] at hQ
  have := hP j
  obtain ⟨F', u, hu⟩ := IsCardinalPresentable.exists_eq_of_isColimit' κ
    (colimit.isColimit (ZZ (κ := κ) φ))
    (iE pL.diag (gd φ (sg j)) j (hsg j) ≫ leg φ (gd φ (sg j)) true)
    (iE pL.diag (gd φ (sg j)) j (hsg j) ≫ leg φ (gd φ (sg j)) false) hQ
  refine ⟨F'.1, F'.2, fun G hj hG => ?_⟩
  have hu' : (iE pL.diag (gd φ (sg j)) j (hsg j) ≫ leg φ (gd φ (sg j)) true) ≫
      zm φ (gd φ (sg j)) (gd φ F') (gd_mono φ _ _ (leOfHom u)) =
      (iE pL.diag (gd φ (sg j)) j (hsg j) ≫ leg φ (gd φ (sg j)) false) ≫
      zm φ (gd φ (sg j)) (gd φ F') (gd_mono φ _ _ (leOfHom u)) := hu
  rw [Category.assoc, Category.assoc, leg_zm, leg_zm, ← Category.assoc, ← Category.assoc,
    iE_tr] at hu'
  have h3 := congrArg (fun q => q ≫ zm φ (gd φ F') G (gd_le φ F' G hG)) hu'
  rw [Category.assoc, Category.assoc, leg_zm, leg_zm, ← Category.assoc, ← Category.assoc,
    iE_tr] at h3
  exact h3

/-- Every stage lies in a closed set of bounded size whose colimit is a quotient of K. -/
lemma small_quotient (φ : Fac pK pL f) [Epi f]
    (hP : ∀ j, IsCardinalPresentable (pL.diag.obj j) κ) (κ' : Cardinal.{0})
    (hκ' : HasCardinalLT (W κ ((A ⊕ (Σ a a' : A, a ⟶ a')) ⊕ Unit)) κ') (j₀ : J) :
    ∃ G : Good κ φ.bs, j₀ ∈ G.S ∧ HasCardinalLT G.S κ' ∧ Epi (kE φ G) := by
  choose N hN1 hN2 using equalize φ hP
  let β : (A ⊕ (Σ a a' : A, a ⟶ a')) ⊕ Unit → J := Sum.elim (Sum.elim φ.i φ.m) fun _ => j₀
  let G : Good κ φ.bs := ⟨cl2 κ (Set.range β) N, cl2_closed _ _, by
    refine Set.Subset.trans ?_ (subset_cl2 _ _)
    rintro _ ⟨x, rfl⟩
    exact ⟨Sum.inl x, rfl⟩⟩
  refine ⟨G, subset_cl2 _ _ ⟨Sum.inr (), rfl⟩, cl2_card β N hN1 κ' hκ', ⟨fun {T} g h hgh => ?_⟩⟩
  refine E_ext _ G _ _ fun j hj => ?_
  have h1 := hN2 j G hj (cl2_step _ _ j hj)
  obtain ⟨q, hq⟩ := Z_desc φ G (fun s => if s then g else h) (by simpa using hgh)
  have h2 := congrArg (fun r => r ≫ q) h1
  simp only [Category.assoc, hq] at h2
  simpa using h2

end Colim

/-! ### Conclusion -/

section Final

variable {C : Type 1} [Category.{0} C]

/-- Codes: pairs of maps from an object in P into quotients of K lying in Q. -/
abbrev Quo (K : C) (Q : ObjectProperty C) : Type 1 := Σ E : Subtype Q, {e : K ⟶ E.1 // Epi e}

abbrev Code (K : C) (P Q : ObjectProperty C) : Type 1 :=
  Σ (D : Subtype P) (x y : Quo K Q), (D.1 ⟶ x.1.1) × (D.1 ⟶ y.1.1)

def Rel {K L : C} (P Q : ObjectProperty C) (f : K ⟶ L) : Set (Code K P Q) :=
  {c | ∃ (p : c.2.1.1.1 ⟶ L) (q : c.2.2.1.1.1 ⟶ L), c.2.1.2.1 ≫ p = f ∧ c.2.2.1.2.1 ≫ q = f ∧
    c.2.2.2.1 ≫ p = c.2.2.2.2 ≫ q}

/-- L has a presentation by objects of P all of whose stages factor through quotients in Q. -/
def Covered (κ : Cardinal.{0}) [Fact κ.IsRegular] {K L : C} (P Q : ObjectProperty C)
    (f : K ⟶ L) : Prop :=
  ∃ (J : Type) (_ : PartialOrder J) (_ : IsCardinalFiltered J κ) (pL : ColimitPresentation J L),
    (∀ j, P (pL.diag.obj j)) ∧ ∀ j, ∃ (x : Quo K Q) (u : pL.diag.obj j ⟶ x.1.1) (p : x.1.1 ⟶ L),
      x.2.1 ≫ p = f ∧ u ≫ p = pL.ι.app j

lemma compare (κ : Cardinal.{0}) [Fact κ.IsRegular] {K L L' : C} (P Q : ObjectProperty C)
    (hP : P ≤ isCardinalPresentable C κ)
    {A : Type} [SmallCategory A] (pK : ColimitPresentation A K) (hK : ∀ a, P (pK.diag.obj a))
    (f : K ⟶ L) (f' : K ⟶ L') (hf : Covered κ P Q f) (h : Rel P Q f ⊆ Rel P Q f') :
    ∃ g : L ⟶ L', f ≫ g = f' := by
  obtain ⟨J, _, _, pL, hpL, hx⟩ := hf
  choose x u p hp hu using hx
  have huniq : ∀ (y : Quo K Q) (q q' : y.1.1 ⟶ L'), y.2.1 ≫ q = f' → y.2.1 ≫ q' = f' → q = q' := by
    intro y q q' h1 h2
    have := y.2.2
    exact (cancel_epi y.2.1).1 (h1.trans h2.symm)
  have h1 : ∀ j, ∃ q : (x j).1.1 ⟶ L', (x j).2.1 ≫ q = f' := by
    intro j
    have hc : (⟨⟨_, hpL j⟩, x j, x j, u j, u j⟩ : Code K P Q) ∈ Rel P Q f :=
      ⟨p j, p j, hp j, hp j, rfl⟩
    obtain ⟨q, _, hq, _, _⟩ := h hc
    exact ⟨q, hq⟩
  choose q hq using h1
  obtain ⟨g, hg⟩ := P_desc pL (fun j => u j ≫ q j) (by
    intro j j' v
    have hc : (⟨⟨_, hpL j⟩, x j', x j, pL.diag.map v ≫ u j', u j⟩ : Code K P Q) ∈ Rel P Q f := by
      refine ⟨p j', p j, hp j', hp j, ?_⟩
      show (pL.diag.map v ≫ u j') ≫ p j' = u j ≫ p j
      rw [Category.assoc, hu, hu]
      exact pL.w v
    obtain ⟨r, r', hr, hr', hrr⟩ := h hc
    have e1 := huniq _ r (q j') hr (hq j')
    have e2 := huniq _ r' (q j) hr' (hq j)
    subst e1 e2
    rw [← Category.assoc]
    exact hrr)
  refine ⟨g, K_ext pK _ _ fun a => ?_⟩
  have := hP _ (hK a)
  have hpres : IsCardinalPresentable (pK.diag.obj a) κ := this
  obtain ⟨j, w, hw⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ pL.isColimit
    (pK.ι.app a ≫ f)
  have hw' : w ≫ pL.ι.app j = pK.ι.app a ≫ f := hw
  have hc : (⟨⟨_, hK a⟩, x j, x j, w ≫ u j, pK.ι.app a ≫ (x j).2.1⟩ : Code K P Q) ∈
      Rel P Q f := by
    refine ⟨p j, p j, hp j, hp j, ?_⟩
    show (w ≫ u j) ≫ p j = (pK.ι.app a ≫ (x j).2.1) ≫ p j
    rw [Category.assoc, Category.assoc, hu, hp, hw']
  obtain ⟨r, r', hr, hr', hrr⟩ := h hc
  have e1 := huniq _ r (q j) hr (hq j)
  have e2 := huniq _ r' (q j) hr' (hq j)
  have hrr' : (w ≫ u j) ≫ r = (pK.ι.app a ≫ (x j).2.1) ≫ r' := hrr
  rw [e1, e2, Category.assoc, Category.assoc, hq] at hrr'
  rw [← hrr', ← Category.assoc, ← hw', Category.assoc, hg]

lemma arrow_card {J : Type} [PartialOrder J] (κ' : Cardinal.{0}) (h0 : Cardinal.aleph0 ≤ κ')
    (h : HasCardinalLT J κ') : HasCardinalLT (Arrow J) κ' := by
  classical
  refine (hasCardinalLT_prod h0 h h).of_surjective
    (fun x : J × J => (if hx : x.1 ≤ x.2 then Arrow.mk (homOfLE hx) else Arrow.mk (𝟙 x.1))) ?_
  intro a
  exact ⟨(a.left, a.right), dif_pos (leOfHom a.hom)⟩

lemma covered [∀ (X Y : C) (g : X ⟶ Y), HasPushout g g] (κ : Cardinal.{0}) [Fact κ.IsRegular]
    [HasCardinalFilteredColimits.{0} C κ] (P : ObjectProperty C)
    (hP : P.IsCardinalFilteredGenerator κ)
    {K : C} {A : Type} [SmallCategory A] (pK : ColimitPresentation A K)
    (hK : ∀ a, P (pK.diag.obj a)) (κ' : Cardinal.{0}) (h0 : Cardinal.aleph0 ≤ κ')
    (hκ' : HasCardinalLT (W κ ((A ⊕ (Σ a a' : A, a ⟶ a')) ⊕ Unit)) κ')
    (Q : ObjectProperty C) (hQ : P.colimitsCardinalClosure κ' ≤ Q.isoClosure)
    {L : C} (f : K ⟶ L) [Epi f] : Covered κ P Q f := by
  obtain ⟨J₀, _, _, ⟨p₀⟩⟩ := hP.exists_colimitsOfShape L
  obtain ⟨J, _, _, F, _⟩ := IsCardinalFiltered.exists_cardinal_directed J₀ κ
  let p₁ := p₀.reindex F
  let pL : ColimitPresentation J L := p₁.toColimitPresentation
  have hpL : ∀ j, P (pL.diag.obj j) := p₁.prop_diag_obj
  refine ⟨J, inferInstance, inferInstance, pL, hpL, fun j => ?_⟩
  obtain ⟨φ⟩ := fac_exists κ pK pL f fun a => hP.le_isCardinalPresentable _ (hK a)
  obtain ⟨G, hj, hG, hepi⟩ := small_quotient φ
    (fun j => hP.le_isCardinalPresentable _ (hpL j)) κ' hκ' j
  obtain ⟨π, hπ, hkπ⟩ := piE φ G
  have hE : P.colimitsCardinalClosure κ' (EE pL.diag G) := by
    have hcl := P.isClosedUnderColimitsOfShape_colimitsCardinalClosure κ' G.S
      (arrow_card κ' h0 hG)
    exact hcl.colimitsOfShape_le _
      ⟨ObjectProperty.ColimitOfShape.colimit (incl G.S ⋙ pL.diag)
        fun j => P.le_colimitsCardinalClosure κ' _ (hpL j.1)⟩
  obtain ⟨E, hEQ, ⟨e⟩⟩ := hQ _ hE
  refine ⟨⟨⟨E, hEQ⟩, ⟨kE φ G ≫ e.hom, epi_comp _ _⟩⟩, iE pL.diag G j hj ≫ e.hom, e.inv ≫ π, ?_, ?_⟩
  · show (kE φ G ≫ e.hom) ≫ e.inv ≫ π = f
    rw [Category.assoc, e.hom_inv_id_assoc, hkπ]
  · show (iE pL.diag G j hj ≫ e.hom) ≫ e.inv ≫ π = _
    rw [Category.assoc, e.hom_inv_id_assoc, hπ]

end Final

end OMA.Proof_mo_455750

open CategoryTheory Limits Opposite OMA.Proof_mo_455750 in
theorem OMA.solution : type_of% @OMA.S_mo_455750.main := by
  intro C _ _ _
  obtain ⟨κ, _, _⟩ := IsAccessibleCategory.exists_cardinal.{0} C
  obtain ⟨P, _, hP⟩ := HasCardinalFilteredGenerator.exists_small_generator C κ
  refine ⟨fun X => ?_⟩
  obtain ⟨A, _, _, ⟨pK⟩⟩ := hP.exists_colimitsOfShape X.unop
  let κ' : Cardinal.{0} := Order.succ (max Cardinal.aleph0
    (Cardinal.mk (W κ ((A ⊕ (Σ a a' : A, a ⟶ a')) ⊕ Unit))))
  have h0 : Cardinal.aleph0 ≤ κ' := (le_max_left _ _).trans (Order.le_succ _)
  have hκ' : HasCardinalLT (W κ ((A ⊕ (Σ a a' : A, a ⟶ a')) ⊕ Unit)) κ' :=
    (hasCardinalLT_iff_cardinal_mk_lt _ _).2 ((le_max_right _ _).trans_lt (Order.lt_succ _))
  obtain ⟨Q, _, _, hQ⟩ := ObjectProperty.EssentiallySmall.exists_small_le.{0}
    (P.colimitsCardinalClosure κ')
  have hcov : ∀ S : Subobject X, Covered κ P Q S.arrow.unop := fun S =>
    covered κ P hP pK.toColimitPresentation pK.prop_diag_obj κ' h0 hκ' Q hQ _
  have hle : ∀ S S' : Subobject X, Rel P Q S.arrow.unop ⊆ Rel P Q S'.arrow.unop → S' ≤ S := by
    intro S S' h
    obtain ⟨g, hg⟩ := compare κ P Q hP.le_isCardinalPresentable pK.toColimitPresentation
      pK.prop_diag_obj _ _ (hcov S) h
    exact Subobject.le_of_comm g.op (Quiver.Hom.unop_inj hg)
  exact small_of_injective (β := Set (Code X.unop P Q))
    (f := fun S : Subobject X => Rel P Q S.arrow.unop)
    fun S S' h => le_antisymm (hle _ _ h.symm.subset) (hle _ _ h.subset)
