import OMAStatements.S_mo_277774

open CategoryTheory Limits

/-- The thin category of a reflexive transitive relation, with morphisms in `Type v`. -/
def thinCat277774 (α : Type u) (le : α → α → Prop) (hrefl : ∀ a, le a a)
    (htrans : ∀ a b c, le a b → le b c → le a c) : Category.{v} α where
  Hom a b := ULift.{v} (PLift (le a b))
  id a := ULift.up (PLift.up (hrefl a))
  comp f g := ULift.up (PLift.up (htrans _ _ _ f.down.down g.down.down))
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Counterexample, as in the merged proof: `A` and `C` are one-object thin categories, `B` is the
two-element chain `false ≤ true`, `G` picks `true`, and `R : B ⥤ C` is the only functor. Then `R` is a
right Kan extension of `F` along `G`, but it sends the non-invertible arrow `false ⟶ true` to an
isomorphism. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_277774.main) := by
  intro h
  letI : Category (ULift Unit) := thinCat277774 _ (fun _ _ => True) (fun _ => trivial) fun _ _ _ _ _ => trivial
  letI : Category (ULift Bool) := thinCat277774 _ (·.down ≤ ·.down) (fun _ => le_rfl) fun _ _ _ => le_trans
  letI : Category (ULift (Fin 1)) := thinCat277774 _ (fun _ _ => True) (fun _ => trivial) fun _ _ _ _ _ => trivial
  let R : ULift Bool ⥤ ULift (Fin 1) := { obj _ := ⟨0⟩, map _ := ⟨⟨trivial⟩⟩ }
  have hR := h _ _ _ ({ obj _ := ⟨0⟩, map _ := ⟨⟨trivial⟩⟩ } : ULift Unit ⥤ ULift (Fin 1)) ({ obj _ := ⟨true⟩, map _ := ⟨⟨le_rfl⟩⟩ } : ULift Unit ⥤ ULift Bool) R { app _ := ⟨⟨trivial⟩⟩ }
    ⟨⟨IsTerminal.ofUniqueHom (fun E => CostructuredArrow.homMk { app _ := ⟨⟨trivial⟩⟩ } rfl) fun E m => CostructuredArrow.hom_ext _ _ rfl⟩⟩
    ⟨fun _ _ => ⟨⟨ULift.up (PLift.up trivial), rfl, rfl⟩⟩⟩ ⟨fun _ _ => ⟨⟨ULift.up (PLift.up trivial), rfl, rfl⟩⟩⟩
  let f : (⟨false⟩ : ULift Bool) ⟶ ⟨true⟩ := ⟨⟨by decide⟩⟩
  have : IsIso (R.map f) := ⟨⟨⟨⟨trivial⟩⟩, rfl, rfl⟩⟩
  obtain ⟨g, -, -⟩ := (hR.reflects f).out
  exact absurd g.down.down (by decide)

