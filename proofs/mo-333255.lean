import OMAStatements.S_mo_333255
import Mathlib

namespace OMA_Helpers
open CategoryTheory OMA.S_mo_333255

universe u v

lemma iso_of_local {C : Type u} [Category.{v} C] (W : ∀ {X Y : C}, (X ⟶ Y) → Prop)
    {X Y : C} (f : X ⟶ Y) (hf : W f) (hX : IsLocal W X) (hY : IsLocal W Y) : IsIso f := by
  obtain ⟨r, hr⟩ := (hX f hf).2 (𝟙 X)
  have hr' : f ≫ r = 𝟙 X := hr
  refine ⟨r, hr', (hY f hf).1 ?_⟩
  change f ≫ r ≫ f = f ≫ 𝟙 Y
  rw [← Category.assoc, hr', Category.id_comp, Category.comp_id]

lemma local_of_iso {C : Type u} [Category.{v} C] (W : ∀ {X Y : C}, (X ⟶ Y) → Prop)
    {X Y : C} (e : X ⟶ Y) (he : IsIso e) (hY : IsLocal W Y) : IsLocal W X := by
  intro A B f hf
  constructor
  · intro a b hab
    have hab' : f ≫ a = f ≫ b := hab
    have h : a ≫ e = b ≫ e := (hY f hf).1 (by
      change f ≫ a ≫ e = f ≫ b ≫ e
      rw [← Category.assoc, hab', Category.assoc])
    exact (cancel_mono e).1 h
  · intro g
    obtain ⟨k, hk⟩ := (hY f hf).2 (g ≫ e)
    have hk' : f ≫ k = g ≫ e := hk
    refine ⟨k ≫ inv e, ?_⟩
    change f ≫ k ≫ inv e = g
    rw [← Category.assoc, hk', Category.assoc, IsIso.hom_inv_id, Category.comp_id]

lemma lcs_map {G H : Type u} [Group G] [Group H] (f : G →* H) (hf : Function.Surjective f) :
    ∀ s, lcs H s = (lcs G s).map f
  | 0 => (Subgroup.map_top_of_surjective f hf).symm
  | s + 1 => by
    change ⁅lcs H s, (⊤ : Subgroup H)⁆ = Subgroup.map f ⁅lcs G s, (⊤ : Subgroup G)⁆
    rw [Subgroup.map_commutator, lcs_map f hf s, Subgroup.map_top_of_surjective f hf]

lemma comp_down {G : Type u} [Group G] (x : NilpComp G) (h : G) (t k : ℕ)
    (hx : x.1 (t + k) = QuotientGroup.mk h) : x.1 t = QuotientGroup.mk h := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    apply ih
    rw [← x.2 (t + k)]
    have hx' : x.1 (t + k + 1) = QuotientGroup.mk h := hx
    rw [hx']
    rfl

lemma ker_eq (G : Type u) [Group G] : (toNilpComp G).ker = ⨅ s : ℕ, lcs G s := by
  ext g
  rw [MonoidHom.mem_ker, Subgroup.mem_iInf]
  constructor
  · intro h s
    exact (QuotientGroup.eq_one_iff g).1 (congrFun (congrArg Subtype.val h) s)
  · intro h
    exact Subtype.ext (funext fun s => (QuotientGroup.eq_one_iff g).2 (h s))

end OMA_Helpers

open CategoryTheory OMA.S_mo_333255 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_333255.main := by
  refine ⟨?_, ?_⟩
  · intro C _ W L η hL
    have hU : ∀ {X Z : C}, IsLocal W Z → ∀ f : X ⟶ Z, ∃! g : L X ⟶ Z, η X ≫ g = f :=
      fun {X Z} hZ f => (hZ (η X) (hL.isEquiv X)).existsUnique f
    refine ⟨hU, ?_, ?_, ?_, ?_⟩
    · intro X Z ζ hZ hζ
      obtain ⟨e, he, hu⟩ := hU hZ ζ
      have he' : η X ≫ e = ζ := he
      obtain ⟨r, hr⟩ := (hL.isLocal X ζ hζ).2 (η X)
      have hr' : ζ ≫ r = η X := hr
      refine ⟨e, ⟨⟨r, ?_, ?_⟩, he'⟩, fun y hy => hu y hy.2⟩
      · apply (hL.isLocal X (η X) (hL.isEquiv X)).1
        change η X ≫ e ≫ r = η X ≫ 𝟙 _
        rw [← Category.assoc, he', hr', Category.comp_id]
      · apply (hZ ζ hζ).1
        change ζ ≫ r ≫ e = ζ ≫ 𝟙 _
        rw [← Category.assoc, hr', he', Category.comp_id]
    · exact fun X => ⟨fun h => iso_of_local W _ (hL.isEquiv X) h (hL.isLocal X),
        fun h => local_of_iso W _ h (hL.isLocal X)⟩
    · exact fun X => iso_of_local W _ (hL.isEquiv _) (hL.isLocal X) (hL.isLocal _)
    · rintro ⟨h1, h2, h3, h4⟩
      choose m hm hu using fun (X Y : C) (f : X ⟶ Y) => hU (hL.isLocal Y) (f ≫ η Y)
      have hm' : ∀ (X Y : C) (f : X ⟶ Y), η X ≫ m X Y f = f ≫ η Y := hm
      let F : C ⥤ C :=
        { obj := L
          map := fun {X Y} f => m X Y f
          map_id := fun X => (hu X X (𝟙 X) (𝟙 _) (by simp)).symm
          map_comp := fun {X Y Z} f g => (hu X Z (f ≫ g) (m X Y f ≫ m Y Z g) (by
            change η X ≫ m X Y f ≫ m Y Z g = (f ≫ g) ≫ η Z
            rw [← Category.assoc, hm', Category.assoc, hm', Category.assoc])).symm }
      refine ⟨F, fun _ => rfl, ?_, ?_⟩
      · intro X Y f
        change η X ≫ 𝟙 _ ≫ m X Y f ≫ 𝟙 _ = f ≫ η Y
        rw [Category.id_comp, Category.comp_id, hm']
      · intro X Y f
        change W f ↔ IsIso (m X Y f)
        constructor
        · intro hf
          refine iso_of_local W _ (h2 (η X) _ (hL.isEquiv X) ?_) (hL.isLocal X) (hL.isLocal Y)
          rw [hm']
          exact h1 _ _ hf (hL.isEquiv Y)
        · intro hf
          refine h3 f (η Y) (hL.isEquiv Y) ?_
          rw [← hm']
          exact h1 _ _ (hL.isEquiv X) (h4 _ hf)
  · intro G _
    refine ⟨?_, ?_, ker_eq G, ?_⟩
    · intro s
      haveI := lcsNormal G s
      exact Subgroup.commutator_le_left (lcs G s) ⊤
    · intro s
      rw [lcs_map (QuotientGroup.mk' (lcs G s)) (QuotientGroup.mk'_surjective _) s]
      exact QuotientGroup.map_mk'_self _
    · intro c hc
      constructor
      · rw [← MonoidHom.ker_eq_bot_iff, ker_eq, eq_bot_iff, ← hc]
        exact iInf_le _ c
      · intro x
        obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (x.1 c)
        refine ⟨g, Subtype.ext (funext fun s => ?_)⟩
        change QuotientGroup.mk g = x.1 s
        obtain ⟨h, hh⟩ := QuotientGroup.mk_surjective (x.1 (s + c))
        have hs := comp_down x h s c hh.symm
        have hc' := comp_down x h c s (by rw [Nat.add_comm c s]; exact hh.symm)
        have e : g⁻¹ * h ∈ lcs G c := QuotientGroup.eq.1 (hg.trans hc')
        rw [hc, Subgroup.mem_bot, inv_mul_eq_one] at e
        rw [hs, e]
