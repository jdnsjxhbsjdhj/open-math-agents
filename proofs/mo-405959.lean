import OMAStatements.S_mo_405959

open OMA.S_mo_405959


theorem OMA.solution : type_of% @OMA.S_mo_405959.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A B C _ _ _ f g _ hg he hA hC
    letI := hA
    letI := hC
    exact Module.Finite.of_exact (LinearMap.exact_iff.mpr he.symm) hg
  · intro B _ _ H
    exact ⟨inferInstance, inferInstance⟩
  · intro M _ _
    obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' (R := ℤ) (M := M)
    obtain ⟨m, q, hq⟩ := Module.Finite.exists_fin' (R := ℤ) (M := ↥(LinearMap.ker p))
    refine ⟨n, m, p, (LinearMap.ker p).subtype.comp q, hp, ?_⟩
    ext x
    change (∃ y, (q y : Fin n → ℤ) = x) ↔ x ∈ LinearMap.ker p
    constructor
    · rintro ⟨y, rfl⟩
      exact (q y).property
    · intro hx
      obtain ⟨y, hy⟩ := hq ⟨x, hx⟩
      exact ⟨y, congrArg Subtype.val hy⟩
  · intro X n U h0 hn hs
    have hu : Antitone U := by
      exact Fin.antitone_iff_succ_le.mpr hs
    constructor
    · intro i j hij
      rw [Set.disjoint_left]
      intro x hi hj
      rcases lt_or_gt_of_ne hij with hij | hij
      · have h : i.succ ≤ j.castSucc := by
          change i.val + 1 ≤ j.val
          exact hij
        exact hi.2 (hu h hj.1)
      · have h : j.succ ≤ i.castSucc := by
          change j.val + 1 ≤ i.val
          exact hij
        exact hj.2 (hu h hi.1)
    · apply Set.eq_univ_of_forall
      intro x
      by_contra hx
      have step (i : Fin n) (hi : x ∈ U i.castSucc) : x ∈ U i.succ := by
        by_contra h
        exact hx (Set.mem_iUnion.mpr ⟨i, hi, h⟩)
      have all (i : Fin (n + 1)) : x ∈ U i := by
        induction i using Fin.induction with
        | zero => rw [h0]; exact Set.mem_univ x
        | succ i ih => exact step i ih
      simpa [hn] using all (Fin.last n)
