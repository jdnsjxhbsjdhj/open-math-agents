import OMAStatements.S_mo_237492

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_237492.main := by
  refine ⟨fun K _ A => ⟨fun h => ?_, fun h c => ⟨A 0 0 * c, by ext i; fin_cases i <;> simp [mulVec, dotProduct, h]⟩⟩, ?_, ?_, ?_⟩
  · obtain ⟨d, hd⟩ := h 1
    simpa [mulVec, dotProduct] using congrFun hd 1
  · intro K _ u w huw F E
    have hdiag (A : Matrix (Fin 2) (Fin 2) K) : A ∈ E ↔ A 0 1 = 0 ∧ A 1 0 = 0 := by
      change (A * F = F * A ∧ A 1 0 = 0) ↔ _
      refine ⟨fun ⟨hc, hz⟩ => ⟨?_, hz⟩, fun ⟨h01, h10⟩ => ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [F, mul_apply, h01, h10, mul_comm], h10⟩⟩
      have he : A 0 1 * w = u * A 0 1 := by simpa [F, mul_apply] using congrFun₂ hc 0 1
      by_contra hn
      exact huw (mul_right_cancel₀ hn (he.symm.trans (mul_comm _ w)))
    refine ⟨hdiag, ?_⟩
    let f : E →ₗ[K] (Fin 2 → K) :=
      { toFun := fun A i => A.1 i i
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    rw [(LinearEquiv.ofBijective f ⟨fun A B h => Subtype.ext (by
      have ha := (hdiag A.1).1 A.2
      have hb := (hdiag B.1).1 B.2
      ext i j
      fin_cases i <;> fin_cases j
      exacts [congrFun h 0, ha.1.trans hb.1.symm, ha.2.trans hb.2.symm, congrFun h 1]), fun v => ⟨⟨diagonal v, (hdiag _).2 (by simp)⟩, funext fun i => diagonal_apply_eq v i⟩⟩).finrank_eq]
    simp
  · intro K _ a d D
    refine ⟨fun ⟨l, hl⟩ => ?_, fun h => ⟨a, by ext i; fin_cases i <;> simp [D, mulVec, dotProduct, h]⟩⟩
    have := congrFun hl 0
    have := congrFun hl 1
    simp_all [D, mulVec, dotProduct]
  · intro K V _ _ _ F W A B hA hB
    have ha (x : V) : A (F x) = F (A x) := LinearMap.congr_fun hA.1 x
    have hb (x : V) : B (F x) = F (B x) := LinearMap.congr_fun hB.1 x
    exact ⟨⟨by ext x; simp [ha, hb], fun x hx => W.add_mem (hA.2 x hx) (hB.2 x hx)⟩, by ext x; simp [ha, hb], fun x hx => hA.2 _ (hB.2 x hx)⟩
