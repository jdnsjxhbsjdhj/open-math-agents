import OMAStatements.S_mo_256383
import Mathlib

open OMA.S_mo_256383 CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_256383.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro C _ _ I J K u Y Z g w hw
    refine ⟨⟨w, g.f⟩, ⟨rfl, ?_⟩, ?_⟩
    · change SimpleHom.mk (w ≫ u) (prod.lift (prod.fst ≫ w) g.f ≫ prod.snd) =
        SimpleHom.mk g.u g.f
      rw [hw, prod.lift_snd]
    · rintro ⟨hu, hf⟩ ⟨hw', hcomp⟩
      dsimp only at hw'
      subst hw'
      have hfeq : hf = g.f := by
        have h2 := congrArg SimpleHom.f hcomp
        change (prod.lift (prod.fst ≫ hu) hf ≫ prod.snd) = g.f at h2
        rwa [prod.lift_snd] at h2
      subst hfeq; rfl
  · intro C _ _ A B α; rfl
  · intro C _ _ _ X Y
    let e : ((⊤_ C) ⨯ X) ≅ X :=
      { hom := prod.snd
        inv := prod.lift (terminal.from X) (𝟙 X)
        hom_inv_id := by
          apply prod.hom_ext
          · rw [Category.assoc, prod.lift_fst, Category.id_comp]
            exact terminal.hom_ext _ _
          · rw [Category.assoc, prod.lift_snd, Category.comp_id, Category.id_comp]
        inv_hom_id := prod.lift_snd (terminal.from X) (𝟙 X) }
    exact ⟨{
      toFun := fun α => e.inv ≫ α.f
      invFun := fun g => ⟨𝟙 (⊤_ C), e.hom ≫ g⟩
      left_inv := fun ⟨u, f⟩ => by
        have hu : u = 𝟙 (⊤_ C) := Subsingleton.elim _ _
        subst hu
        change SimpleHom.mk (𝟙 (⊤_ C)) (e.hom ≫ e.inv ≫ f) = SimpleHom.mk (𝟙 (⊤_ C)) f
        rw [← Category.assoc, e.hom_inv_id, Category.id_comp]
      right_inv := fun g => by
        dsimp only
        rw [← Category.assoc, e.inv_hom_id, Category.id_comp]
    }⟩
