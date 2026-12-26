import OMAStatements.S_mo_338487

-- Credit: @vavo
open OMA.S_mo_338487

theorem OMA.solution : type_of% @OMA.S_mo_338487.main := by
  intro β m
  let e : ℤ → ℤ →₀ ℂ := fun j => Finsupp.single j 1
  have dx (j : ℤ) : D β (e j) = (β + (j : ℂ)) • e (j - 1) := by
    simp [D, e, Finsupp.lsum_single]
  have up (j : ℤ) : X (e j) = e (j + 1) := by
    simp [X, e, Finsupp.lmapDomain_apply]
  have incl : gen β m ≤ gen β 0 := by
    apply le_sInf
    rintro N ⟨h0, hx, hd⟩
    have raise (i : ℕ) : e i ∈ N := by
      induction i with
      | zero => exact h0
      | succ i ih =>
        have h : X (e i) ∈ N := hx ih
        rwa [up, ← Nat.cast_succ] at h
    exact sInf_le (s := {M : Submodule ℂ (ℤ →₀ ℂ) | e m ∈ M ∧ M ≤ M.comap X ∧ M ≤ M.comap (D β)})
      (show N ∈ _ from ⟨raise m,hx,hd⟩)
  refine ⟨dx, incl, ?_, ?_⟩
  · intro he k hk hkm hz
    let S : Set (ℤ →₀ ℂ) := {v | ∃ j : ℤ, (k : ℤ) ≤ j ∧ v = e j}
    let T := Submodule.span ℂ S
    have mem (j : ℤ) (hj : (k : ℤ) ≤ j) : e j ∈ T := Submodule.subset_span ⟨j,hj,rfl⟩
    have hx : T ≤ T.comap X := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      change X (e j) ∈ T
      rw [up]
      exact mem _ (by omega)
    have hd : T ≤ T.comap (D β) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      change D β (e j) ∈ T
      rw [dx]
      rcases eq_or_lt_of_le hj with rfl|hlt
      · simp [hz]
      · exact T.smul_mem _ (mem _ (by omega))
    have h0 : e 0 ∈ gen β 0 := Submodule.mem_sInf.mpr fun _ h => h.1
    rw [← he] at h0
    have hT : e 0 ∈ T := Submodule.mem_sInf.mp h0 T ⟨mem _ (by omega),hx,hd⟩
    have vanish : T ≤ LinearMap.ker (Finsupp.lapply (R := ℂ) (M := ℂ) (0 : ℤ)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      change e j 0 = 0
      exact Finsupp.single_eq_of_ne (by omega)
    have bad : e 0 0 = 0 := vanish hT
    simp [e] at bad
  · intro hn
    apply le_antisymm incl
    apply le_sInf
    rintro N ⟨h, hx, hd⟩
    have lower (i : ℕ) (hi : i ≤ m) (hmem : e i ∈ N) : e 0 ∈ N := by
      induction i with
      | zero => exact hmem
      | succ i ih =>
        apply ih (by omega)
        have hh : D β (e (i+1 : ℕ)) ∈ N := hd hmem
        rw [dx, Int.cast_natCast, Nat.cast_succ (R := ℤ), add_sub_cancel_right] at hh
        exact (N.smul_mem_iff (hn (i+1) (by omega) hi)).mp hh
    exact sInf_le (s := {M : Submodule ℂ (ℤ →₀ ℂ) | e 0 ∈ M ∧ M ≤ M.comap X ∧ M ≤ M.comap (D β)})
      (show N ∈ _ from ⟨lower m le_rfl h,hx,hd⟩)
