import OMAStatements.S_mo_458591

open scoped unitInterval

theorem OMA.solution : type_of% @OMA.S_mo_458591.main := by
  let P := { f : C(I, I) // Monotone f ∧ Function.Surjective f }
  let H : I × P → C(I, I) := fun p =>
    ⟨fun x => (p.2.val x ⊓ (x ⊔ unitInterval.symm p.1)) ⊔ (x ⊓ p.1), by
      exact (p.2.val.continuous.min (continuous_id.max continuous_const)).max
        (continuous_id.min continuous_const)⟩
  have hc : Continuous H := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    unfold Function.uncurry H
    simp only [ContinuousMap.coe_mk]
    unfold P
    fun_prop
  have hp (p : I × P) : Monotone (H p) ∧ Function.Surjective (H p) := by
    constructor
    · intro a b hab
      exact sup_le_sup (inf_le_inf (p.2.property.1 hab) (sup_le_sup hab le_rfl))
        (inf_le_inf hab le_rfl)
    · obtain ⟨a, ha⟩ := p.2.property.2 ⊥
      obtain ⟨b, hb⟩ := p.2.property.2 ⊤
      have h0 : p.2.val ⊥ = ⊥ :=
        le_bot_iff.mp ((p.2.property.1 (bot_le : ⊥ ≤ a)).trans_eq ha)
      have h1 : p.2.val ⊤ = ⊤ :=
        top_le_iff.mp (hb.symm.trans_le (p.2.property.1 (le_top : b ≤ ⊤)))
      intro y
      apply intermediate_value_univ ⊥ ⊤ (H p).continuous
      simp [H, h0, h1]
  apply (contractible_iff_id_nullhomotopic P).mpr
  refine ⟨⟨ContinuousMap.id I, monotone_id, Function.surjective_id⟩,
    ⟨⟨⟨fun p => ⟨H p, hp p⟩, hc.subtype_mk hp⟩, ?_, ?_⟩⟩⟩
  · intro f
    apply Subtype.ext
    apply ContinuousMap.ext
    intro x
    simp only [H, ContinuousMap.coe_mk, ContinuousMap.id_apply, unitInterval.symm_zero]
    rw [show (1 : I) = ⊤ from rfl, show (0 : I) = ⊥ from rfl]
    simp
  · intro f
    apply Subtype.ext
    apply ContinuousMap.ext
    intro x
    simp only [H, ContinuousMap.coe_mk, ContinuousMap.id_apply, ContinuousMap.const_apply,
      unitInterval.symm_one]
    rw [show (1 : I) = ⊤ from rfl, show (0 : I) = ⊥ from rfl]
    simp
