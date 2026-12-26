import OMAStatements.S_mo_369611

open OMA.S_mo_369611

theorem OMA.solution : type_of% @OMA.S_mo_369611.main := by
  intro k _
  refine ⟨?_, ?_, ?_⟩
  · intro HYn HDn HZn1 HYn1 _ _ _ _ _ _ _ _ iStar delta fStar hi hf
    have hs : Function.Surjective iStar ↔ delta = 0 := by
      constructor
      · intro h
        ext y
        obtain ⟨x, hx⟩ := h y
        have hy : y ∈ iStar.range := ⟨x, hx⟩
        rw [hi] at hy
        simpa only [LinearMap.zero_apply] using LinearMap.mem_ker.mp hy
      · intro h y
        have hy : y ∈ delta.ker := LinearMap.mem_ker.mpr (by simp [h])
        rw [← hi] at hy
        exact hy
    refine ⟨hs, ?_, ?_⟩
    · intro h
      apply hs.mpr
      ext y
      have hy : delta y ∈ delta.range := ⟨y, rfl⟩
      rw [hf] at hy
      have hz := h ((LinearMap.mem_ker.mp hy).trans fStar.map_zero.symm)
      simpa only [LinearMap.zero_apply] using hz
    · intro h
      apply hs.mpr
      ext y
      exact h.elim _ _
  · intro H _ _ r d hd hr
    have dim_eq (i : ℕ) : d i = d 0 + i := by
      induction i with
      | zero => simp
      | succ i ih => rw [hd i, ih, Nat.add_assoc]
    have chain (i n : ℕ) (hn : d i ≤ n) :
        Function.Surjective (chainMap H r n i) := by
      induction i with
      | zero => exact fun x => ⟨x, rfl⟩
      | succ i ih =>
        have hi : d i ≤ n := by
          rw [hd i] at hn
          omega
        exact (ih hi).comp (hr i n hn)
    intro c n hn
    apply chain
    rw [dim_eq (c + 1)]
    omega
  · let f : (Fin 2 → k) →ₗ[k] (Fin 1 → k) :=
      { toFun := fun x _ => x 0
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    refine ⟨0, f, ?_, ?_⟩
    · intro y
      exact ⟨fun _ => y 0, funext fun j => congrArg y (Subsingleton.elim 0 j)⟩
    · intro h
      obtain ⟨x, hx⟩ := h (fun _ => 1)
      have hz : (0 : k) = 1 := by
        simpa [f] using congrFun hx (0 : Fin 1)
      exact zero_ne_one hz
