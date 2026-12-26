import OMAStatements.S_mo_326530

open OMA.S_mo_326530

theorem OMA.solution : type_of% @OMA.S_mo_326530.main := by
  intro A F B _ _ _ ψ φ δ i h j k
  have hr : (ψ - AddMonoidHom.id A).range = δ.ker := by
    ext a
    exact (h a).symm
  rw [hr]
  choose s hs using fun b : {b // φ b = b} => (k b.val).mp b.property
  let e := QuotientAddGroup.quotientKerEquivRange δ
  let u : (A ⧸ δ.ker) × {b // φ b = b} → F := fun z => (e z.1).val + s z.2
  have hu (z) : i (u z) = z.2.val := by
    change i ((e z.1).val + s z.2) = _
    rw [map_add, hs, (j _).mpr (e z.1).property, zero_add]
  refine ⟨Equiv.ofBijective u ⟨?_, ?_⟩⟩
  · rintro ⟨a,b⟩ ⟨c,d⟩ he
    have hb : b = d := Subtype.ext ((hu (a,b)).symm.trans ((congrArg i he).trans (hu (c,d))))
    subst d
    have ha : a = c := e.injective (Subtype.ext (add_right_cancel
      (show (e a).val + s b = (e c).val + s b from he)))
    rw [ha]
  · intro f
    let b : {b // φ b = b} := ⟨i f, (k _).mpr ⟨f,rfl⟩⟩
    have hm : f - s b ∈ δ.range := (j _).mp (by rw [map_sub, hs]; exact sub_self _)
    obtain ⟨a, ha⟩ := e.surjective ⟨_, hm⟩
    refine ⟨(a,b), ?_⟩
    change (e a).val + s b = f
    rw [ha]
    exact sub_add_cancel _ _
