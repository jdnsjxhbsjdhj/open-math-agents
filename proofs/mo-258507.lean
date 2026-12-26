import OMAStatements.S_mo_258507

section
open OMA.S_mo_258507 Polynomial Matrix

theorem OMA.solution : type_of% @OMA.S_mo_258507.main := by
  refine ⟨fun R _ ι _ _ _ _ _ A B g d a => ?_, ?h,
    fun _ K _ p _ _ hs => ?h _ K K p p _ _ (fun _ => RingHom.id _) hs fun _ _ => rfl, ?_⟩
  · have e (M : Matrix ι ι R) : chernWeilPoly M = (-M).charpoly.reverse := by
      simp [reverse_charpoly, charpolyRev, chernWeilPoly, Matrix.map_neg]
    have hb : chernWeilPoly (fromBlocks A 0 0 B) = chernWeilPoly A * chernWeilPoly B := by
      simp [chernWeilPoly, ← fromBlocks_one, fromBlocks_map, fromBlocks_smul, fromBlocks_add]
    refine ⟨by rw [e, e, ← charpoly_units_conj g (-A)]; simp, ?_, ?_, hb,
      fun k => by rw [chernWeilClass, hb, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]; rfl,
      ?_, ?_, ?_, ?_⟩
    all_goals intros; simp only [chernWeilClass, chernWeilPoly]
    any_goals erw [coeff_det_one_add_X_smul_one] <;> simp [trace, diag]
    all_goals erw [coeff_det_one_add_X_smul_eq_sum_minors]
    any_goals erw [Finset.powersetCard_zero, Finset.sum_singleton, det_isEmpty]
    any_goals erw [Finset.powersetCard_eq_empty.2, Finset.sum_empty] <;> simp <;> omega
    simp [submatrix_diagonal _ _ Subtype.val_injective, Finset.prod_attach]
  · intro Ctx _ _ _ _ _ _ T₁ T₂ cyc hs hn hl X E k
    obtain ⟨Y, f, hi, hf⟩ := hs X E
    have eq D (hD : HasLineFiltration Ctx D) : (T₁.c D).map (cyc Y) = T₂.c D := by
      induction hD with
      | zero => simp [T₁.c_zero_obj, T₂.c_zero_obj]
      | line L h => ext (_ | _ | n) <;> simp [T₁.c_coeff_zero, T₂.c_coeff_zero, hl L h,
          T₁.c_coeff_gt_rank, T₂.c_coeff_gt_rank, Ctx.rank_line L h]
      | ext _ _ _ h _ _ ha hd => simp [T₁.c_exact _ _ _ h, T₂.c_exact _ _ _ h, ha, hd]
    apply hi
    simpa only [coeff_map, T₁.c_pull, T₂.c_pull, hn] using congrArg (coeff · k) (eq _ hf)
  · let T (w : TrivSqZeroExt ℤ ℤ) :
        ChernTheory toyCtx (fun _ => TrivSqZeroExt ℤ ℤ) (fun _ => RingHom.id _) :=
      { c E := (C w * X + C 1) ^ toyCtx.rank E
        c_zero_obj _ := pow_zero _
        c_coeff_zero _ := by simp [coeff_zero_eq_eval_zero]
        c_coeff_gt_rank _ _ h := coeff_eq_zero_of_natDegree_lt
          ((natDegree_pow_le_of_le _ natDegree_linear_le).trans_lt (by simpa using h))
        c_pull _ _ := map_id.symm
        c_exact _ _ _ h := by rw [toyCtx.rank_exact _ _ _ h, pow_add] }
    have hc x : toyCycleMap x = .inl x.fst := rfl
    have hall (E : toyCtx.Bun ()) k :
        toyCycleMap (((T (.inr 1)).c E).coeff k) = ((T 0).c E).coeff k := by
      rw [← coeff_map]; simp [T, hc]
    exact ⟨fun h => by simpa [TrivSqZeroExt.ext_iff] using @h (.inr 1) 0 rfl,
      fun h => by simpa [hc, TrivSqZeroExt.ext_iff] using h (.inr 1),
      T (.inr 1), T 0, fun L _ => hall L 1, ⟨[0], rfl, by simp [T, toyCtx, coeff_one, TrivSqZeroExt.ext_iff]⟩, hall⟩

end
