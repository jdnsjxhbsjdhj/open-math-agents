import OMAStatements.S_mo_396893

open Set Cardinal

-- W γ is the preimage under some of a countable range; if W ω₁ contained every code,
-- the injective code would make Iio ω₁ countable.
theorem OMA.solution : type_of% @OMA.S_mo_396893.main := fun P _ e =>
  have h γ := (countable_range (e · γ)).preimage (Option.some_injective _)
  have i : ¬Countable (Iio (aleph 1).ord) := by simp [← mk_le_aleph0_iff]
  ⟨h, i, fun c j w => by_contra fun n => i <| countable_univ_iff.1 <| ((h _).preimage j).mono fun b _ =>
    let ⟨_, l, m⟩ := w b; by_contra (n ⟨_, _, l, m, ·⟩)⟩
