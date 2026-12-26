import OMAStatements.S_mo_508279
import Mathlib

namespace Aux508279
open OMA.S_mo_508279 CategoryTheory Opposite

lemma partA (D : Type) [SmallCategory D] (F : D ⥤ Cat.{0, 0}) [F.Full] [F.Faithful] :
      F.IsDense ↔ ∃ (L : (Dᵒᵖ ⥤ Type) ⥤ Cat.{0, 0}) (R : Cat.{0, 0} ⥤ (Dᵒᵖ ⥤ Type)) (_ : L ⊣ R),
        R.Full ∧ R.Faithful ∧ Nonempty (yoneda ⋙ L ≅ F) := by
  constructor
  · intro _
    let L := (uliftYoneda.{0} (C := D)).leftKanExtension F
    let α : F ⟶ uliftYoneda.{0} ⋙ L := (uliftYoneda.{0} (C := D)).leftKanExtensionUnit F
    haveI : IsIso α := inferInstance
    refine ⟨L, Presheaf.restrictedULiftYoneda.{0} F, Presheaf.uliftYonedaAdjunction.{0} L α, inferInstance, inferInstance, ⟨?_⟩⟩
    exact Functor.isoWhiskerRight (NatIso.ofComponents (fun X => NatIso.ofComponents (fun Y => Equiv.ulift.symm.toIso))) L ≪≫ (asIso α).symm
  · rintro ⟨L, R, adj, hR, hR', ⟨e⟩⟩
    have iso : R ≅ Presheaf.restrictedULiftYoneda.{0} F := by
      refine NatIso.ofComponents (fun X => NatIso.ofComponents (fun d =>
        Equiv.toIso (yonedaEquiv.symm.trans ((adj.homEquiv _ _).symm.trans (((e.app d.unop).homFromEquiv).trans Equiv.ulift.symm)))) ?_) ?_
      · intro d d' f
        ext x
        apply ULift.down_injective
        change e.inv.app d'.unop ≫ (adj.homEquiv _ _).symm (yonedaEquiv.symm ((R.obj X).map f x)) =
          F.map f.unop ≫ e.inv.app d.unop ≫ (adj.homEquiv _ _).symm (yonedaEquiv.symm x)
        have h1 : yonedaEquiv.symm ((R.obj X).map f x) = yoneda.map f.unop ≫ yonedaEquiv.symm x := yonedaEquiv_symm_map f x
        have h2 := e.inv.naturality f.unop
        rw [h1, Adjunction.homEquiv_naturality_left_symm, ← Category.assoc, ← Category.assoc, h2]
        rfl
      · intro X Y f
        ext d x
        apply ULift.down_injective
        change e.inv.app d.unop ≫ (adj.homEquiv _ _).symm (yonedaEquiv.symm ((R.map f).app d x)) =
          (e.inv.app d.unop ≫ (adj.homEquiv _ _).symm (yonedaEquiv.symm x)) ≫ f
        have h1 : yonedaEquiv.symm ((R.map f).app d x) = yonedaEquiv.symm x ≫ R.map f := by
          apply yonedaEquiv.injective
          rw [yonedaEquiv_comp]
          simp
        rw [h1, Adjunction.homEquiv_naturality_right_symm, Category.assoc]
    have : (Presheaf.restrictedULiftYoneda.{0} F).Full := Functor.Full.of_iso iso
    have : (Presheaf.restrictedULiftYoneda.{0} F).Faithful := Functor.Faithful.of_iso iso
    exact Functor.IsDense.of_fullyFaithful_restrictedULiftYoneda (Functor.FullyFaithful.ofFullyFaithful _)
end Aux508279

namespace Aux508279
open OMA.S_mo_508279 CategoryTheory Opposite CategoryTheory.Nerve

/-- retract of [n], n ≤ 2 -/
def retr (n : ℕ) (hn : n ≤ 2) : Retract (ord n) (ord 2) where
  i := (Monotone.functor (f := fun x : Fin (n + 1) => (⟨x.1, by omega⟩ : Fin 3)) (fun _ _ h => h)).toCatHom
  r := (Monotone.functor (f := fun x : Fin 3 => (⟨min x.1 n, by omega⟩ : Fin (n + 1)))
    (fun a b h => by simp only [Fin.mk_le_mk]; exact min_le_min_right n h)).toCatHom
  retract := by
    apply Cat.Hom.ext
    refine CategoryTheory.Functor.ext (fun x => ?_) (fun _ _ _ => rfl)
    apply Fin.ext
    change min x.1 n = x.1
    have := x.2
    change x.1 < n + 1 at this
    omega

variable {P : ObjectProperty Cat.{0, 0}} {C : Cat.{0, 0}} (hC : P C) (ρ : ∀ n, n ≤ 2 → Retract (ord n) C)

/-- a map as an element of the nerve -/
def up {X d : Cat.{0, 0}} (hd : P d) (h : d ⟶ X) : ((nerveOf P).obj X).obj (op ⟨d, hd⟩) := ULift.up h

/-- value of a map of presheaves -/
def ev {X Y : Cat.{0, 0}} (α : (nerveOf P).obj X ⟶ (nerveOf P).obj Y) {d : Cat.{0, 0}} (hd : P d) (h : d ⟶ X) : d ⟶ Y :=
  (α.app (op ⟨d, hd⟩) (ULift.up h)).down

lemma ev_nat {X Y : Cat.{0, 0}} (α : (nerveOf P).obj X ⟶ (nerveOf P).obj Y) {d e : Cat.{0, 0}} (hd : P d) (he : P e) (g : e ⟶ d) (h : d ⟶ X) :
    ev α he (g ≫ h) = g ≫ ev α hd h := by
  let a : (op ⟨d, hd⟩ : P.FullSubcategoryᵒᵖ) ⟶ op ⟨e, he⟩ := (ObjectProperty.homMk g).op
  have := ConcreteCategory.congr_hom (α.naturality a) (up hd h)
  exact congrArg ULift.down this

include hC ρ in
lemma faithful_aux {X Y : Cat.{0, 0}} (F G : X ⟶ Y) (h : (nerveOf P).map F = (nerveOf P).map G) (n : ℕ) (hn : n ≤ 2) (k : ord n ⟶ X) :
    k ≫ F = k ≫ G := by
  have h1 : ∀ g : C ⟶ X, g ≫ F = g ≫ G := fun g => congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⟨C, hC⟩)) (up hC g))
  have h2 := h1 ((ρ n hn).r ≫ k)
  have h3 := congrArg (fun t => (ρ n hn).i ≫ t) h2
  simpa using h3

lemma ext_nat {X Y : Cat.{0, 0}} (α : (nerveOf P).obj X ⟶ (nerveOf P).obj Y) (m n : ℕ) (hm : m ≤ 2) (hn : n ≤ 2) (p : ord n ⟶ ord m) (k : ord m ⟶ X) :
    (ρ n hn).i ≫ ev α hC ((ρ n hn).r ≫ p ≫ k) = p ≫ (ρ m hm).i ≫ ev α hC ((ρ m hm).r ≫ k) := by
  have h1 : (ρ n hn).r ≫ p ≫ k = ((ρ n hn).r ≫ p ≫ (ρ m hm).i) ≫ (ρ m hm).r ≫ k := by
    simp only [Category.assoc, Retract.retract_assoc]
  rw [h1, ev_nat α hC hC]
  simp only [Category.assoc, Retract.retract_assoc]

/-- extension of a map of presheaves to 2-truncated nerves -/
def ext₂ {X Y : Cat.{0, 0}} (α : (nerveOf P).obj X ⟶ (nerveOf P).obj Y) : nerveFunctor₂.obj X ⟶ nerveFunctor₂.obj Y where
  app n := ↾ fun k => ((ρ n.unop.1.len n.unop.2).i ≫ ev α hC ((ρ n.unop.1.len n.unop.2).r ≫ Functor.toCatHom (C := ord n.unop.1.len) k)).toFunctor
  naturality m n φ := by
    ext k
    exact congrArg Cat.Hom.toFunctor (ext_nat hC ρ α m.unop.1.len n.unop.1.len m.unop.2 n.unop.2 (SimplexCategory.toCat.map φ.unop.hom)
      (Functor.toCatHom (C := ord m.unop.1.len) k))

include hC ρ in
lemma dense_of_retr : P.ι.IsDense := by
  have hf : (nerveOf P).Faithful := ⟨fun {X Y F G} h => by
    apply nerveFunctor₂.map_injective
    ext n k
    exact congrArg Cat.Hom.toFunctor (faithful_aux hC ρ F G h n.unop.1.len n.unop.2 (Functor.toCatHom (C := ord n.unop.1.len) k))⟩
  have hF : (nerveOf P).Full := ⟨fun {X Y} α => by
    obtain ⟨F, hF⟩ := nerveFunctor₂.map_surjective (ext₂ hC ρ α)
    have h1 : ∀ n (hn : n ≤ 2) (k : ord n ⟶ X), k ≫ F = (ρ n hn).i ≫ ev α hC ((ρ n hn).r ≫ k) := by
      intro n hn k
      have := ConcreteCategory.congr_hom (NatTrans.congr_app hF (op ⟨SimplexCategory.mk n, hn⟩)) k.toFunctor
      exact congrArg (Functor.toCatHom (C := ord n)) this
    refine ⟨F, ?_⟩
    ext ⟨d, hd⟩ ⟨h⟩
    apply ULift.down_injective
    change h ≫ F = ev α hd h
    apply nerveFunctor₂.map_injective
    ext n k
    have h2 : ∀ (n : ℕ) (hn : n ≤ 2) (k : ord n ⟶ d) (h : d ⟶ X), k ≫ h ≫ F = k ≫ ev α hd h := by
      intro n hn k h
      rw [← Category.assoc, h1 n hn, ← Category.assoc, ev_nat α hd hC, ← Category.assoc, ← Category.assoc, (ρ n hn).retract, Category.id_comp]
    exact congrArg Cat.Hom.toFunctor (h2 n.unop.1.len n.unop.2 (Functor.toCatHom (C := ord n.unop.1.len) k) h)⟩
  exact Functor.IsDense.of_fullyFaithful_restrictedULiftYoneda (Functor.FullyFaithful.ofFullyFaithful (nerveOf P))

lemma dense_mono (P Q : ObjectProperty Cat.{0, 0}) (hPQ : P ≤ Q) (hP : P.ι.IsDense) : Q.ι.IsDense := by
  have hf : ∀ {X Y : Cat.{0, 0}} (F G : X ⟶ Y), (∀ c (_ : P c) (g : c ⟶ X), g ≫ F = g ≫ G) → F = G := by
    intro X Y F G h
    apply (nerveOf P).map_injective
    ext ⟨c, hc⟩ ⟨g⟩
    exact congrArg ULift.up (h c hc g)
  have h1 : (nerveOf Q).Faithful := ⟨fun {X Y F G} h => hf _ _ fun c hc g =>
    congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⟨c, hPQ _ hc⟩)) (up (hPQ _ hc) g))⟩
  have h2 : (nerveOf Q).Full := ⟨fun {X Y} α => by
    let β : (nerveOf P).obj X ⟶ (nerveOf P).obj Y :=
      { app := fun c => ↾ fun h => ULift.up (ev α (hPQ _ c.unop.2) h.down)
        naturality := fun c c' f => by
          ext h
          exact congrArg ULift.up (ev_nat α (hPQ _ c.unop.2) (hPQ _ c'.unop.2) f.unop.hom h.down) }
    obtain ⟨F, hF⟩ := (nerveOf P).map_surjective β
    have h3 : ∀ c (hc : P c) (g : c ⟶ X), g ≫ F = ev α (hPQ _ hc) g := fun c hc g =>
      congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hF (op ⟨c, hc⟩)) (up hc g))
    have h4 : ∀ (d : Cat.{0, 0}) (hd : Q d) (h : d ⟶ X), h ≫ F = ev α hd h := by
      intro d hd h
      apply hf
      intro c hc g
      rw [← Category.assoc, h3 c hc, ev_nat α hd (hPQ _ hc)]
    refine ⟨F, ?_⟩
    ext ⟨d, hd⟩ ⟨h⟩
    exact congrArg ULift.up (h4 d hd h)⟩
  exact Functor.IsDense.of_fullyFaithful_restrictedULiftYoneda (Functor.FullyFaithful.ofFullyFaithful (nerveOf Q))
end Aux508279

namespace Aux508279
open OMA.S_mo_508279 CategoryTheory Opposite

/-- weight of an edge of [2] : the long edge gets 0 although the two short ones get 1 -/
def wt (a b : Fin 3) : ℕ := if b.1 = a.1 + 1 then 1 else 0

lemma wt_self (a : Fin 3) : wt a a = 0 := by simp [wt]

/-- the graph map from [2] to the monoid, evaluated on a category without chains -/
def bad {d : Cat.{0, 0}} (hd : NoChain d) (h : d ⟶ ord 2) : d ⟶ natCat :=
  Functor.toCatHom (C := d) (D := SingleObj (Multiplicative ℕ))
  { obj := fun _ => SingleObj.star _
    map := fun {x y} _ => Multiplicative.ofAdd (wt (h.toFunctor.obj x) (h.toFunctor.obj y))
    map_id := fun x => congrArg Multiplicative.ofAdd (wt_self _)
    map_comp := fun {x y z} f g => by
      have : wt (h.toFunctor.obj x) (h.toFunctor.obj z) = wt (h.toFunctor.obj y) (h.toFunctor.obj z) + wt (h.toFunctor.obj x) (h.toFunctor.obj y) := by
        rcases hd x y z f g with rfl | rfl
        · exact (by have := wt_self (h.toFunctor.obj x); omega)
        · exact (by have := wt_self (h.toFunctor.obj y); omega)
      exact congrArg Multiplicative.ofAdd this }

def badNat (P : ObjectProperty Cat.{0, 0}) (hP : ∀ C, P C → NoChain C) : (nerveOf P).obj (ord 2) ⟶ (nerveOf P).obj natCat where
  app d := ↾ fun h => ULift.up (bad (hP _ d.unop.2) h.down)
  naturality _ _ _ := rfl

lemma fin_noChain (n : ℕ) (hn : n ≤ 1) (x y z : Fin (n + 1)) (h1 : x ≤ y) (h2 : y ≤ z) : x = y ∨ y = z := by
  rw [Fin.le_def] at h1 h2
  have := z.2
  rw [Fin.ext_iff, Fin.ext_iff]
  omega

lemma ord_noChain (n : ℕ) (hn : n ≤ 1) : NoChain (ord n) := fun x y z f g =>
  fin_noChain n hn x y z (leOfHom (X := Fin (n + 1)) f) (leOfHom (X := Fin (n + 1)) g)

/-- the walking arrow, picking the edge a ≤ b of [2] -/
def edge (a b : Fin 3) (hab : a ≤ b) : ord 1 ⟶ ord 2 :=
  (Monotone.functor (f := fun x : Fin 2 => if x = 0 then a else b) (by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp_all)).toCatHom

/-- the square retracts to [2] -/
def sq : Retract (ord 2) square where
  i := Functor.toCatHom (C := Fin 3) (D := Fin 2 × Fin 2) (Functor.prod' (Monotone.functor (f := (![0, 0, 1] : Fin 3 → Fin 2)) (by decide))
    (Monotone.functor (f := (![0, 1, 1] : Fin 3 → Fin 2)) (by decide)))
  r := Functor.toCatHom (C := Fin 2 × Fin 2) (D := Fin 3)
    { obj := fun p => ⟨p.1.1 + p.2.1, by omega⟩
      map := fun f => homOfLE (Nat.add_le_add (leOfHom f.1) (leOfHom f.2))
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  retract := by
    apply Cat.Hom.ext
    refine CategoryTheory.Functor.ext (fun x => ?_) (fun _ _ _ => rfl)
    exact (by decide : ∀ x : Fin 3, (⟨((![0, 0, 1] : Fin 3 → Fin 2) x).1 + ((![0, 1, 1] : Fin 3 → Fin 2) x).1, by omega⟩ : Fin 3) = x) x

end Aux508279

namespace Aux508279
open OMA.S_mo_508279 CategoryTheory Opposite

/-- weight of the arrow a ⟶ b of [2] under a map to the monoid -/
def wf (F : ord 2 ⟶ natCat) (a b : Fin 3) (h : a ≤ b) : ℕ :=
  Multiplicative.toAdd (F.toFunctor.map (X := (a : Fin 3)) (Y := (b : Fin 3)) (homOfLE (X := Fin 3) h))

lemma wf_add (F : ord 2 ⟶ natCat) : wf F 0 2 (by decide) = wf F 0 1 (by decide) + wf F 1 2 (by decide) := by
  have h := F.toFunctor.map_comp (X := (0 : Fin 3)) (Y := (1 : Fin 3)) (Z := (2 : Fin 3)) (homOfLE (X := Fin 3) (by decide)) (homOfLE (X := Fin 3) (by decide))
  have h2 := congrArg (Multiplicative.toAdd (α := ℕ)) h
  exact h2.trans (Nat.add_comm _ _)

lemma edge_val (P : ObjectProperty Cat.{0, 0}) (hP : ∀ C, P C → NoChain C) (h1 : P (ord 1)) (F : ord 2 ⟶ natCat)
    (hF : (nerveOf P).map F = badNat P hP) (a b : Fin 3) (hab : a ≤ b) : wf F a b hab = wt a b := by
  have := ConcreteCategory.congr_hom (NatTrans.congr_app hF (op ⟨ord 1, h1⟩)) (show ((nerveOf P).obj (ord 2)).obj (op ⟨ord 1, h1⟩) from ULift.up (edge a b hab))
  have h2 : edge a b hab ≫ F = bad (hP _ h1) (edge a b hab) := congrArg ULift.down this
  have h3 := congrArg (fun G : ord 1 ⟶ natCat => Multiplicative.toAdd (α := ℕ) (G.toFunctor.map (X := (0 : Fin 2)) (Y := (1 : Fin 2)) (homOfLE (X := Fin 2) (by decide)))) h2
  exact h3

lemma not_surj (P : ObjectProperty Cat.{0, 0}) (hP : ∀ C, P C → NoChain C) (h1 : P (ord 1)) :
    ¬ Function.Surjective (fun f : ord 2 ⟶ natCat => (nerveOf P).map f) := by
  intro hs
  obtain ⟨F, hF⟩ := hs (badNat P hP)
  have h := wf_add F
  rw [edge_val P hP h1 F hF, edge_val P hP h1 F hF, edge_val P hP h1 F hF] at h
  exact absurd h (by decide)

lemma not_dense (P : ObjectProperty Cat.{0, 0}) (hP : ∀ C, P C → NoChain C) : ¬ P.ι.IsDense := by
  intro hd
  let Q : ObjectProperty Cat.{0, 0} := fun C => P C ∨ C = ord 1
  have hQ : Q.ι.IsDense := dense_mono P Q (fun C hC => Or.inl hC) hd
  refine not_surj Q ?_ (Or.inr rfl) (fun α => (nerveOf Q).map_surjective α)
  rintro C (hC | rfl)
  · exact hP C hC
  · exact ord_noChain 1 le_rfl

lemma dense_of_two (P : ObjectProperty Cat.{0, 0}) (h : ∃ C, P C ∧ Nonempty (Retract (ord 2) C)) : P.ι.IsDense := by
  obtain ⟨C, hC, ⟨ρ⟩⟩ := h
  exact dense_of_retr hC (fun n hn => (retr n hn).trans ρ)
end Aux508279

open OMA.S_mo_508279 Aux508279 CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_508279.main := by
  refine ⟨fun D _ F _ _ => partA D F, fun P => dense_of_two P, fun P h => ?_, dense_mono, fun P hP => ⟨not_surj P hP, not_dense P hP⟩, ?_⟩
  · rcases h with h | h
    · exact dense_of_two P ⟨_, h, ⟨Retract.refl _⟩⟩
    · exact dense_of_two P ⟨_, h, ⟨sq⟩⟩
  · apply not_dense
    rintro C (rfl | rfl)
    · exact ord_noChain 0 (by decide)
    · exact ord_noChain 1 le_rfl
