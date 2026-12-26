import OMAStatements.S_mo_444730

open OMA.S_mo_444730

theorem OMA.solution : type_of% @OMA.S_mo_444730.main := by
  intro X Y _ _ q cq oq sq H p cH h0 h1 horb
  obtain ⟨s, hs⟩ := sq.hasRightInverse
  let K := fun z : unitInterval × Y => q (H (z.1, s z.2))
  have hk : ∀ t x, K (t,q x) = q (H (t,x)) := fun t x => horb t _ _ (hs _)
  refine ⟨K, ?_, fun y => (congrArg q (h0 (s y))).trans (hs y),
    fun y => congrArg q (h1 (s y)), hk⟩
  have oi : IsOpenMap (id : unitInterval → unitInterval) := by
    intro U hu
    simpa using hu
  have hq := (oi.prodMap oq).isQuotientMap
    (continuous_id.prodMap cq) (Function.surjective_id.prodMap sq)
  apply hq.continuous_iff.mpr
  have he : K ∘ Prod.map (id : unitInterval → unitInterval) q = q ∘ H :=
    funext fun z => hk z.1 z.2
  rw [he]
  exact cq.comp cH
