import OMAStatements.S_mo_498241
import Mathlib

open OMA.S_mo_498241

theorem OMA.solution : type_of% @OMA.S_mo_498241.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k _ A _ _ _ n F hmono hlast
    have hstep : ∀ (i : Fin n),
        Module.finrank k (F i.succ) =
        Module.finrank k (F i.castSucc) +
        Module.finrank k (F i.succ ⧸ (F i.castSucc).comap (F i.succ).subtype) := by
      intro i
      have hle : F i.castSucc ≤ F i.succ := hmono (Fin.castSucc_le_succ i)
      let S : Submodule k (F i.succ) := (F i.castSucc).comap (F i.succ).subtype
      have hadd := Submodule.finrank_quotient_add_finrank S
      have heqS : Module.finrank k S = Module.finrank k (F i.castSucc) := by
        let e : S ≃ₗ[k] F i.castSucc :=
          { toFun := fun x => ⟨x.1.1, x.2⟩
            invFun := fun y => ⟨⟨y.1, hle y.2⟩, y.2⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        exact e.finrank_eq
      rw [heqS] at hadd
      dsimp only [S] at hadd
      omega
    have htel : ∀ (m : ℕ) (hm : m ≤ n),
        Module.finrank k (F ⟨m, by omega⟩) =
        Module.finrank k (F 0) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < m),
          Module.finrank k (F i.succ ⧸ (F i.castSucc).comap (F i.succ).subtype) := by
      intro m hm
      induction m with
      | zero =>
        simp
        rfl
      | succ m ih =>
        have hlt : m < n := by omega
        let idx : Fin n := ⟨m, hlt⟩
        have hfilt : Finset.univ.filter (fun i : Fin n => i.1 < m + 1) =
            insert idx (Finset.univ.filter (fun i : Fin n => i.1 < m)) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, idx]
          omega
        have hnot : idx ∉ Finset.univ.filter (fun i : Fin n => i.1 < m) := by
          simp [idx]
        rw [hfilt, Finset.sum_insert hnot]
        have hs := hstep idx
        have hih := ih (by omega)
        change Module.finrank k (F idx.succ) =
          Module.finrank k (F 0) +
          (Module.finrank k (F idx.succ ⧸ (F idx.castSucc).comap (F idx.succ).subtype) +
            ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < m),
              Module.finrank k (F i.succ ⧸ (F i.castSucc).comap (F i.succ).subtype))
        change Module.finrank k (F idx.castSucc) = _ at hih
        omega
    constructor
    · have h := htel n le_rfl
      have hfull : Finset.univ.filter (fun i : Fin n => i.1 < n) = Finset.univ := by
        ext i; simp
      rw [hfull] at h
      have hf : F ⟨n, by omega⟩ = ⊤ := hlast
      rw [hf, finrank_top] at h
      exact h
    · intro hsub
      have hstep_eq : ∀ m (hm : m ≤ n), F ⟨m, by omega⟩ = F 0 := by
        intro m hm
        induction m with
        | zero => rfl
        | succ m ih =>
          let idx : Fin n := ⟨m, by omega⟩
          have hsub_i : Subsingleton (F idx.succ ⧸ (F idx.castSucc).comap (F idx.succ).subtype) :=
            hsub idx
          have heq : F idx.succ = F idx.castSucc := by
            refine le_antisymm ?_ (hmono (Fin.castSucc_le_succ idx))
            intro x hx
            have h0 : (Submodule.Quotient.mk ⟨x, hx⟩ :
                F idx.succ ⧸ (F idx.castSucc).comap (F idx.succ).subtype) = 0 :=
              Subsingleton.elim _ _
            have hmemS : (⟨x, hx⟩ : F idx.succ) ∈ (F idx.castSucc).comap (F idx.succ).subtype :=
              (Submodule.Quotient.mk_eq_zero _).mp h0
            exact hmemS
          exact heq.trans (ih (by omega))
      exact (hstep_eq n le_rfl).symm.trans hlast
  · intro nz hnz n s h
    have := hnz s (n - s) h
    omega
  · intro k _
    dsimp only
    refine ⟨?_, ?_, inferInstance⟩
    · rw [LinearMap.range_zero]
      have e : (k ⧸ (⊥ : Submodule k k)) ≃ₗ[k] k := Submodule.quotEquivOfEqBot ⊥ rfl
      rw [e.finrank_eq, Module.finrank_self]
    · rw [LinearMap.ker_zero, LinearMap.range_zero]
      have hbot : (⊥ : Submodule k k).comap (⊤ : Submodule k k).subtype = ⊥ := by
        ext x; simp
      rw [hbot]
      have e : ((⊤ : Submodule k k) ⧸ (⊥ : Submodule k (⊤ : Submodule k k))) ≃ₗ[k] k :=
        (Submodule.quotEquivOfEqBot ⊥ rfl).trans Submodule.topEquiv
      rw [e.finrank_eq, Module.finrank_self]
