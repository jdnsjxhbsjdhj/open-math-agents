import OMAStatements.S_mo_450829

open OMA.S_mo_450829

theorem OMA.solution : type_of% @OMA.S_mo_450829.main := by
  intro F X D _ _ _ _ _ i a c h1 hc hi
  let Z := (F →* D) × D
  let act : X → Function.End Z := fun x z =>
    (z.1.comp (a x⁻¹).toMonoidHom, (z.1 (c x⁻¹))⁻¹ * z.2)
  have one : act 1 = 1 := by
    funext z
    change act 1 z = z
    apply Prod.ext
    · ext f
      simp [act]
    · simp [act, h1]
  have mul : ∀ x y, act (x*y) = act x * act y := by
    intro x y
    funext z
    change act (x*y) z = act x (act y z)
    apply Prod.ext
    · ext f
      simp [act]
    · simp [act, hc, mul_assoc]
  refine ⟨⟨⟨act,one⟩,mul⟩, ?_⟩
  intro f hf h
  have he : act (i f) (h,1) = (h,1) := congrFun hf (h,1)
  have e := congrArg Prod.snd he
  change (h (c (i f)⁻¹))⁻¹ * 1 = 1 at e
  rw [← map_inv i, hi, map_inv, inv_inv, mul_one] at e
  exact e
