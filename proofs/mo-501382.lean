import OMAStatements.S_mo_501382
import Mathlib

namespace OMA_Helpers
open CategoryTheory OMA.S_mo_501382 Relation

theorem map_eq_of_eq {C D : Type} [Category.{0} C] [Category.{0} D] {F G : C ⥤ D} (h : F = G)
    {a b : C} {p q : a ⟶ b} (e : F.map p = F.map q) : G.map p = G.map q := by
  subst h; exact e

theorem part1 (V : Type) [Quiver.{0} V] (r : HomRel (Paths V)) (a b : Paths V) (p q : a ⟶ b) :
    EqvGen (Step r) p q ↔
      ∀ (D : Type) [Category.{0} D] (φ : V ⥤q D), Holds r φ →
        (Paths.lift φ).map p = (Paths.lift φ).map q := by
  constructor
  · intro h D _ φ hφ
    induction h with
    | rel x y h =>
      obtain ⟨_, _, _, _, _, _, h⟩ := h
      simp only [Functor.map_comp, hφ _ _ _ _ h]
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h1 h2 => exact h1.trans h2
  · intro h
    have e : CategoryTheory.Quotient.functor r =
        Paths.lift (Paths.of V ⋙q (CategoryTheory.Quotient.functor r).toPrefunctor) :=
      Paths.lift_unique _ _ rfl
    have h1 := h (CategoryTheory.Quotient r)
      (Paths.of V ⋙q (CategoryTheory.Quotient.functor r).toPrefunctor)
      (fun x y f g hfg => map_eq_of_eq e (CategoryTheory.Quotient.sound r hfg))
    exact (CategoryTheory.Quotient.functor_homRel_eq_compClosure_eqvGen r p q).1
      (map_eq_of_eq e.symm h1)

theorem search_iff {X : Type} [DecidableEq X] (R : X → X → Prop) (nb : X → Finset X)
    (hn : ∀ p q, q ∈ nb p ↔ R p q ∨ R q p) (p q : X) :
    EqvGen R p q ↔ ∃ n, q ∈ search nb p n := by
  have key : ∀ x y, EqvGen R x y → ((∃ n, x ∈ search nb p n) ↔ ∃ n, y ∈ search nb p n) := by
    have st : ∀ x y, y ∈ nb x → (∃ n, x ∈ search nb p n) → ∃ n, y ∈ search nb p n := by
      rintro x y h ⟨n, hx⟩
      exact ⟨n + 1, Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨x, hx, h⟩)⟩
    intro x y h
    induction h with
    | rel x y h => exact ⟨st x y ((hn _ _).2 (Or.inl h)), st y x ((hn _ _).2 (Or.inr h))⟩
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h1 h2 => exact h1.trans h2
  constructor
  · intro h
    exact (key p q h).1 ⟨0, Finset.mem_singleton_self p⟩
  · rintro ⟨n, h⟩
    induction n generalizing q with
    | zero => rw [Finset.mem_singleton.1 h]; exact EqvGen.refl _
    | succ n ih =>
      rcases Finset.mem_union.1 h with h | h
      · exact ih q h
      · obtain ⟨x, hx, h⟩ := Finset.mem_biUnion.1 h
        refine EqvGen.trans _ _ _ (ih x hx) ?_
        rcases (hn _ _).1 h with h | h
        · exact EqvGen.rel _ _ h
        · exact EqvGen.symm _ _ (EqvGen.rel _ _ h)

theorem search_card {X : Type} [DecidableEq X] (nb : X → Finset X) (k : ℕ)
    (hk : ∀ p, (nb p).card ≤ k) (p : X) (n : ℕ) : (search nb p n).card ≤ (k + 1) ^ n := by
  induction n with
  | zero => simp [search]
  | succ n ih =>
    have h1 := Finset.card_union_le (search nb p n) ((search nb p n).biUnion nb)
    have h2 := Finset.card_biUnion_le_card_mul (search nb p n) nb k (fun x _ => hk x)
    have h3 := Nat.mul_le_mul_right (k + 1) ih
    rw [pow_succ]
    change (search nb p n ∪ (search nb p n).biUnion nb).card ≤ _
    linarith

theorem irr_eq {X : Type} {R : X → X → Prop} {x y : X} (h : ReflTransGen R x y)
    (hx : ∀ z, ¬ R x z) : x = y := by
  rcases ReflTransGen.cases_head h with h | ⟨z, h, _⟩
  · exact h
  · exact absurd h (hx z)

theorem newman {X : Type} {R : X → X → Prop} (wf : WellFounded (fun q p => R p q))
    (lc : ∀ p q q', R p q → R p q' → ∃ t, ReflTransGen R q t ∧ ReflTransGen R q' t) (p : X) :
    ∀ q q', ReflTransGen R p q → ReflTransGen R p q' →
      ∃ t, ReflTransGen R q t ∧ ReflTransGen R q' t := by
  induction p using wf.induction with
  | _ p ih =>
    intro q q' h h'
    rcases ReflTransGen.cases_head h with rfl | ⟨x, hx, hxq⟩
    · exact ⟨q', h', .refl⟩
    rcases ReflTransGen.cases_head h' with rfl | ⟨y, hy, hyq⟩
    · exact ⟨q, .refl, h⟩
    obtain ⟨t, h1, h2⟩ := lc p x y hx hy
    obtain ⟨u, h3, h4⟩ := ih x hx q t hxq h1
    obtain ⟨v, h5, h6⟩ := ih y hy q' u hyq (h2.trans h4)
    exact ⟨v, h3.trans h6, h5⟩

theorem rtg_eqv {X : Type} {R : X → X → Prop} {x y : X} (h : ReflTransGen R x y) :
    EqvGen R x y := by
  induction h with
  | refl => exact .refl _
  | tail _ h ih => exact .trans _ _ _ ih (.rel _ _ h)

theorem part3 {X : Type} {R : X → X → Prop} (wf : WellFounded (fun q p => R p q))
    (lc : ∀ p q q', R p q → R p q' → ∃ t, ReflTransGen R q t ∧ ReflTransGen R q' t) :
    (∀ p, ∃ p', ReflTransGen R p p' ∧ ∀ z, ¬ R p' z) ∧
    ∀ p q p' q', ReflTransGen R p p' → (∀ z, ¬ R p' z) → ReflTransGen R q q' → (∀ z, ¬ R q' z) →
      (EqvGen R p q ↔ p' = q') := by
  constructor
  · intro p
    induction p using wf.induction with
    | _ p ih =>
      by_cases h : ∃ z, R p z
      · obtain ⟨z, hz⟩ := h
        obtain ⟨p', h1, h2⟩ := ih z hz
        exact ⟨p', .head hz h1, h2⟩
      · exact ⟨p, .refl, fun z hz => h ⟨z, hz⟩⟩
  · intro p q p' q' hp ip hq iq
    constructor
    · intro h
      have hj : ∃ t, ReflTransGen R p t ∧ ReflTransGen R q t := by
        clear hp hq
        induction h with
        | rel x y h => exact ⟨y, .single h, .refl⟩
        | refl x => exact ⟨x, .refl, .refl⟩
        | symm _ _ _ ih => obtain ⟨t, h1, h2⟩ := ih; exact ⟨t, h2, h1⟩
        | trans x y z _ _ h1 h2 =>
          obtain ⟨t, a1, a2⟩ := h1
          obtain ⟨u, b1, b2⟩ := h2
          obtain ⟨v, c1, c2⟩ := newman wf lc y t u a2 b1
          exact ⟨v, a1.trans c1, b2.trans c2⟩
      obtain ⟨t, h1, h2⟩ := hj
      obtain ⟨u, h3, h4⟩ := newman wf lc p p' t hp h1
      obtain ⟨v, h5, h6⟩ := newman wf lc q q' u hq (h2.trans h4)
      rw [irr_eq (h3.trans h6) ip, irr_eq h5 iq]
    · rintro rfl
      exact .trans _ _ _ (rtg_eqv hp) (.symm _ _ (rtg_eqv hq))

theorem lift_s {D : Type} [Category.{0} D] (φ : Obj ⥤q D) {a b : Obj} (e : Arr a b) :
    (Paths.lift φ).map (s e) = φ.map e := Paths.lift_toPath φ e

theorem lift_s2 {D : Type} [Category.{0} D] (φ : Obj ⥤q D) {a b c : Obj} (e : Arr a b)
    (f : Arr b c) : (Paths.lift φ).map (s e ≫ s f) = φ.map e ≫ φ.map f :=
  ((Paths.lift φ).map_comp _ _).trans (congrArg₂ (· ≫ ·) (lift_s φ e) (lift_s φ f))

theorem lift_s3 {D : Type} [Category.{0} D] (φ : Obj ⥤q D) {a b c d : Obj} (e : Arr a b)
    (f : Arr b c) (g : Arr c d) :
    (Paths.lift φ).map (s e ≫ s f ≫ s g) = φ.map e ≫ φ.map f ≫ φ.map g :=
  ((Paths.lift φ).map_comp _ _).trans (congrArg₂ (· ≫ ·) (lift_s φ e) (lift_s2 φ f g))

theorem hexagon {D : Type} [Category.{0} D] {a b c d e f g h i : D}
    {f1 : a ⟶ b} {ax : b ⟶ c} {ayx : a ⟶ d} {g1 : d ⟶ c} {f2 : a ⟶ e} {ay : e ⟶ f} {g2 : d ⟶ f}
    {dx : c ⟶ g} {h2 : g ⟶ i} {dy : f ⟶ h} {h1 : h ⟶ i}
    (e1 : f1 ≫ ax = ayx ≫ g1) (e2 : f2 ≫ ay = ayx ≫ g2) (e3 : g1 ≫ dx ≫ h2 = g2 ≫ dy ≫ h1) :
    f1 ≫ ax ≫ dx ≫ h2 = f2 ≫ ay ≫ dy ≫ h1 := by
  rw [← Category.assoc f1, e1, Category.assoc, e3, ← Category.assoc, ← e2, Category.assoc]

end OMA_Helpers

open CategoryTheory OMA.S_mo_501382 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_501382.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro V _ r a b p q
    exact part1 V r a b p q
  · intro V _ r a b _ nb hn
    exact ⟨search_iff _ nb hn, fun k hk p n => search_card nb k hk p n⟩
  · intro V _ r a b wf lc
    exact part3 wf lc
  · simpa only [Category.id_comp, Category.assoc] using
      HomRel.CompClosure.intro _ _ (𝟙 _) _ _ (s .δx ≫ s .H2) Rule.nat1
  · simpa only [Category.comp_id, Category.assoc] using
      HomRel.CompClosure.intro _ _ (s .αyx) _ _ (𝟙 _) Rule.dinat
  · simpa only [Category.id_comp, Category.assoc] using
      HomRel.CompClosure.intro _ _ (𝟙 _) _ _ (s .δy ≫ s .H1) Rule.nat2
  · intro D _ φ h
    exact hexagon
      ((lift_s2 φ _ _).symm.trans ((h _ _ _ _ Rule.nat1).trans (lift_s2 φ _ _)))
      ((lift_s2 φ _ _).symm.trans ((h _ _ _ _ Rule.nat2).trans (lift_s2 φ _ _)))
      ((lift_s3 φ _ _ _).symm.trans ((h _ _ _ _ Rule.dinat).trans (lift_s3 φ _ _ _)))
