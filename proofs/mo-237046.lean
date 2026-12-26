import OMAStatements.S_mo_237046
import Mathlib

open OMA.S_mo_237046

theorem OMA.solution : type_of% @OMA.S_mo_237046.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro α s B Kdot m a hm hdist hadj hmin heff
    have hnef : ∀ j ∈ s, 0 ≤ Kdot j := by
      intro j hj
      by_contra hneg
      have hKlt : Kdot j < 0 := by omega
      have hmlt : (m : ℤ) * Kdot j < 0 := by nlinarith
      rw [heff j hj] at hmlt
      have hBself : B j j < 0 := by
        by_contra hge
        have hnonneg : 0 ≤ ∑ i ∈ s, (a i : ℤ) * B i j := by
          apply Finset.sum_nonneg
          intro i hi
          by_cases hij : i = j
          · subst hij; exact mul_nonneg (by positivity) (by omega)
          · exact mul_nonneg (by positivity) (hdist i hi j hj hij)
        omega
      obtain ⟨pa, hpa⟩ := hadj j hj
      have hK_eq : Kdot j = -1 := by omega
      have hB_eq : B j j = -1 := by omega
      exact hmin j hj ⟨hK_eq, hB_eq⟩
    refine ⟨hnef, Finset.sum_nonneg fun j hj => mul_nonneg (by positivity) (hnef j hj)⟩
  · intro ρ K2 hρ
    exact ⟨by omega, by omega⟩
  · intro ρ N f hf0 hstep
    have hlin : ∀ i ≤ N, f i + i = ρ := by
      intro i hi
      induction i with
      | zero => simpa using hf0
      | succ i ih =>
        have h1 := hstep i (by omega)
        have h2 := ih (by omega)
        omega
    have := hlin N le_rfl
    omega
  · intro g
    refine ⟨by omega, ?_, ?_⟩
    · constructor
      · intro hg
        refine ⟨1, le_rfl, ?_⟩
        unfold curvePlurigenus
        split_ifs <;> omega
      · rintro ⟨m, hm, hp⟩
        by_contra hg0
        have : g = 0 := by omega
        subst this
        simp [curvePlurigenus] at hp
    · intro hg m hm
      unfold curvePlurigenus
      have h1 : g ≠ 0 := by omega
      have h2 : g ≠ 1 := by omega
      have h3 : m ≠ 1 := by omega
      simp only [h1, h2, h3, ↓reduceIte]
      exact ⟨Nat.mul_pos (by omega) (by omega), trivial⟩
  · intro k _
    have hker0 : Module.finrank k (LinearMap.ker (Matrix.mulVecLin (jumpMat k 0))) = 1 := by
      let e : LinearMap.ker (Matrix.mulVecLin (jumpMat k 0)) ≃ₗ[k] k :=
        { toFun := fun v => v.1 1
          invFun := fun c => ⟨![0, c], by
            rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
            ext i; fin_cases i <;> simp [jumpMat, Matrix.mulVec_diagonal]⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun v => by
            apply Subtype.ext; ext i
            have hv0 : v.1 0 = 0 := by
              have h := v.2
              rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at h
              have := congrArg (fun u : Fin 2 → k => u 0) h
              simpa [jumpMat, Matrix.mulVec_diagonal] using this
            fin_cases i <;> simp [hv0]
          right_inv := fun _ => rfl }
      exact e.finrank_eq.trans (Module.finrank_self k)
    have hker_nz : ∀ t : k, t ≠ 0 →
        Module.finrank k (LinearMap.ker (Matrix.mulVecLin (jumpMat k t))) = 0 := by
      intro t ht
      have hbot : LinearMap.ker (Matrix.mulVecLin (jumpMat k t)) = ⊥ := by
        rw [eq_bot_iff]
        intro v hv
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
        have h0 : v 0 = 0 := by
          have := congrArg (fun u : Fin 2 → k => u 0) hv
          simpa [jumpMat, Matrix.mulVec_diagonal] using this
        have h1 : v 1 = 0 := by
          have := congrArg (fun u : Fin 2 → k => u 1) hv
          simp [jumpMat, Matrix.mulVec_diagonal, ht] at this
          exact this
        ext i; fin_cases i <;> simp [h0, h1]
      rw [hbot, finrank_bot]
    refine ⟨hker0, hker_nz, ?_⟩
    intro t
    by_cases ht : t = 0
    · rw [ht]
    · rw [hker_nz t ht, hker0]; omega
