import OMAStatements.S_mo_350309

open CategoryTheory CategoryTheory.Limits OMA.S_mo_350309
noncomputable section
namespace OMA_Helpers
open WalkingParallelFamily GrothendieckTopology

abbrev W := WalkingParallelFamily ℕ
def proper {C : Type} [SmallCategory C] (J : GrothendieckTopology C) (X : C) :=
  ∃ S : Sieve X, S ∈ J X ∧ S ≠ ⊤

lemma transfer {J K : GrothendieckTopology W} (h : proper J = proper K)
    (X : W) (S : Sieve X) (hs : S ∈ J X) : S ∈ K X := by
  by_cases ht : S = ⊤
  · rw [ht]
    exact K.top_mem _
  have hp : proper K X := h ▸ (show proper J X from ⟨S,hs,ht⟩)
  obtain ⟨R,hr,hn⟩ := hp
  apply K.transitive hr
  intro Y f hf
  change WalkingParallelFamily.Hom ℕ Y X at f
  cases f with
  | id => exact (hn ((R.id_mem_iff_eq_top).mp hf)).elim
  | line n =>
    have t := J.pullback_stable (WalkingParallelFamily.Hom.line n) hs
    by_cases q : S.pullback (WalkingParallelFamily.Hom.line n) = ⊤
    · rw [q]
      exact K.top_mem _
    have p : proper J zero := ⟨_,t,q⟩
    rw [h] at p
    obtain ⟨U,hu,nu⟩ := p
    refine K.superset_covering ?_ hu
    intro Z g hg
    change WalkingParallelFamily.Hom ℕ Z zero at g
    cases g
    exact (nu (U.id_mem_iff_eq_top.mp hg)).elim

instance : Finite (GrothendieckTopology W) := by
  letI : Finite W := Finite.of_surjective (fun b : Bool => if b then (zero : W) else one)
    (by rintro (_|_); exact ⟨true,rfl⟩; exact ⟨false,rfl⟩)
  apply Finite.of_injective (proper (C := W))
  intro J K h
  apply GrothendieckTopology.ext
  funext X
  exact Set.ext fun S => ⟨transfer h X S, transfer h.symm X S⟩

inductive D where | pt
instance : SmallCategory D where
  Hom _ _ := Bool
  id _ := true
  comp f g := f && g
  id_comp := by intros; rfl
  comp_id := by intro X Y f; cases f <;> rfl
  assoc := by intro X Y Z U f g k; cases f <;> rfl

abbrev P (C : Type) [SmallCategory C] := Cᵒᵖ ⥤ Type
universe u v
variable {E : Type u} [Category.{v} E]
def res {C B : Type} [SmallCategory C] [SmallCategory B] (L : C ⥤ B)
    (F : InverseImage (P B) E) : InverseImage (P C) E := by
  have hf := F.property.1
  have ha := F.property.2
  let G : P B ⥤ P C := (Functor.whiskeringLeft _ _ _).obj L.op
  have : G.IsLeftAdjoint := (L.op.ranAdjunction _).isLeftAdjoint
  exact ⟨F.val ⋙ G, inferInstance, inferInstance⟩

def cls {C : Type} [SmallCategory C] (F : InverseImage (P C) E) : Geometric (P C) E :=
  Quotient.mk _ F

def z : D.pt ⟶ D.pt := false
def L (n : ℕ) : W ⥤ D := parallelFamily (fun k => if k = n+1 then z else 𝟙 D.pt)

lemma trivialAction [Finite (Geometric (P W) E)] (F : InverseImage (P D) E) (X : E) :
    (F.val.obj X).map z.op = 𝟙 _ := by
  have hn : ¬ Function.Injective (fun n => cls (res (L n) F)) :=
    fun h => by have := Finite.of_injective _ h; exact not_finite ℕ
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨n,m,h,ne⟩ := hn
  obtain ⟨e⟩ : Nonempty ((res (L n) F).val ≅ (res (L m) F).val) := Quotient.exact h
  let t := (e.app X).hom
  let Y := F.val.obj X
  have eq (k : ℕ) :
      Y.map (if k = n+1 then z else 𝟙 D.pt).op ≫ t.app (Opposite.op zero) =
      t.app (Opposite.op one) ≫ Y.map (if k = m+1 then z else 𝟙 D.pt).op :=
    t.naturality (Quiver.Hom.op (show (zero : W) ⟶ one from WalkingParallelFamily.Hom.line k))
  have a := eq 0
  have b := eq (n+1)
  simp [ne] at a b
  apply (cancel_mono (t.app (Opposite.op zero))).mp
  exact b.trans a.symm

abbrev U := Discrete Unit
def uo : U := Discrete.mk ()
def incl : U ⥤ D := (Functor.const U).obj D.pt

lemma distinguish [Finite (Geometric (P W) E)] (F G : InverseImage (P D) E)
    (h : cls (res incl F) = cls (res incl G)) : cls F = cls G := by
  obtain ⟨e⟩ : Nonempty ((res incl F).val ≅ (res incl G).val) := Quotient.exact h
  apply Quotient.sound
  change Nonempty (F.val ≅ G.val)
  refine ⟨NatIso.ofComponents (fun X => NatIso.ofComponents
    (fun | ⟨D.pt⟩ => (e.app X).app (Opposite.op uo)) ?_) ?_⟩
  · rintro ⟨⟨⟩⟩ ⟨⟨⟩⟩ f
    have alt : f = z.op ∨ f = 𝟙 _ := by
      have hh : f.unop = z ∨ f.unop = 𝟙 _ := by
        change (f.unop : Bool) = false ∨ (f.unop : Bool) = true
        exact (Bool.eq_false_or_eq_true _).symm
      exact hh.imp (fun a => Quiver.Hom.unop_inj a) (fun a => Quiver.Hom.unop_inj a)
    rcases alt with rfl | rfl
    · rw [trivialAction, trivialAction, Category.id_comp, Category.comp_id]
    · rw [(F.val.obj X).map_id, (G.val.obj X).map_id, Category.id_comp, Category.comp_id]
  · intro X Y f
    ext d : 2
    obtain ⟨⟨⟩⟩ := d
    exact NatTrans.congr_app (e.hom.naturality f) (Opposite.op uo)

lemma small (J : GrothendieckTopology U) : J = ⊥ ∨ J = ⊤ := by
  by_cases h : proper J uo
  · right
    apply top_unique
    intro X S _
    obtain ⟨⟨⟩⟩ := X
    obtain ⟨R,hr,hn⟩ := h
    refine J.superset_covering ?_ hr
    rintro ⟨⟨⟩⟩ f hf
    have eq : f = 𝟙 uo := Subsingleton.elim _ _
    rw [eq] at hf
    exact (hn (R.id_mem_iff_eq_top.mp hf)).elim
  · left
    apply bot_unique
    rintro ⟨⟨⟩⟩ S hs
    exact bot_covering.mpr (by by_contra hn; exact h ⟨S,hs,hn⟩)

lemma large (f : GrothendieckTopology D → GrothendieckTopology U)
    (hf : Function.Injective f) : False := by
  let R : Sieve D.pt :=
    { arrows := fun {_} g => (g : Bool) = false
      downward_closed := by
        intro X Y g hg k
        change (k && g) = false
        rw [show (g : Bool) = false from hg]
        simp }
  have nd : (dense : GrothendieckTopology D) ≠ ⊥ := by
    have hr : R ∈ dense D.pt := by
      apply dense_covering.mpr
      rintro ⟨⟩ g
      exact ⟨D.pt,z,rfl⟩
    intro h
    rw [h,bot_covering] at hr
    have a := R.id_mem_iff_eq_top.mpr hr
    cases a
  have nt : (dense : GrothendieckTopology D) ≠ ⊤ := by
    intro h
    have hr : (⊥ : Sieve D.pt) ∈ dense D.pt := by rw [h]; exact top_covering
    obtain ⟨Y,g,hg⟩ := dense_covering.mp hr z
    exact hg
  have a : f dense ≠ f ⊥ := hf.ne nd
  have b : f dense ≠ f ⊤ := hf.ne nt
  have c : f ⊥ ≠ f ⊤ := hf.ne (fun he => nt (top_unique (he ▸ (bot_le : (⊥ : GrothendieckTopology D) ≤ dense))))
  rcases small (f dense) with x|x <;> rcases small (f ⊥) with y|y <;>
    rcases small (f ⊤) with w|w <;> simp_all

end OMA_Helpers
open OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_350309.main) := by
  rintro ⟨E, cat, _, h⟩
  obtain ⟨e⟩ := h W inferInstance
  letI := Finite.of_equiv _ e.symm
  obtain ⟨d⟩ := h D inferInstance
  obtain ⟨u⟩ := h U inferInstance
  choose F hF using fun J => Quotient.exists_rep (d.symm J)
  apply large (fun J => u (cls (res incl (F J))))
  intro J K he
  have eq := distinguish (F J) (F K) (u.injective he)
  apply d.symm.injective
  exact (hF J).symm.trans (eq.trans (hF K))
