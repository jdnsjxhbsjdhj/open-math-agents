import OMAStatements.S_mo_74255

open AddMonoidAlgebra OMA.S_mo_74255 in
theorem OMA.solution : type_of% @OMA.S_mo_74255.main := by
  classical
  intro K M A W _ _ _ _ w B h
  let s := Function.invFun B
  have hs a ha : B (s a) = a := Function.invFun_eq ((h a).1 ha)
  let f := fun x : A × W => if x.2 = 0 then B (s x.1) else x.1
  refine ⟨fun p => ⟨fun hp => ⟨mapDomain s p, ?_⟩, ?_⟩, le_antisymm (fun q hq => ?_) ?_⟩
  · calc
      _ = mapDomain f (mapDomain (·, 0) p) := by
        ext : 1
        simp [← Finsupp.mapDomain_comp, Function.comp_def, f]
      _ = _ := congrArg (mapDomain f) hp.symm
      _ = p := by
        clear hp h
        induction p using induction_linear <;> simp_all +contextual [mapDomain_add, f]
  · rintro ⟨q, rfl⟩
    ext : 1
    simp [← Finsupp.mapDomain_comp, Function.comp_def, fun u => (h (B u)).2 ⟨u, rfl⟩]
  · rw [show q = q - mapDomain s (mapDomain B q) by simp_all]
    clear hq
    induction q using induction_linear with
    | zero => simp
    | add x y hx hy => simp only [mapDomain_add, add_sub_add_comm, Ideal.add_mem _ hx hy]
    | single u r =>
      simpa [mul_sub] using Ideal.mul_mem_left _ (single 0 r)
        (Ideal.subset_span (s := relations K B) ⟨u, s (B u), (Function.invFun_eq ⟨u, rfl⟩).symm, rfl⟩)
  · rw [Ideal.span_le]
    rintro _ ⟨u, v, h, rfl⟩
    exact (RingHom.sub_mem_ker_iff _).2 (by simp [h])
