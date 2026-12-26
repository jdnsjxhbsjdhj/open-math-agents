import OMAStatements.S_mo_160788

open OMA.S_mo_160788

theorem OMA.solution : type_of% @OMA.S_mo_160788.main := by
  intro E ι _ _ U g a ho cover smooth trans
  have frame (i : ι) (x : E) (hi : x ∈ U i) : x ∈ elliptic U a ↔ a i x ≠ 0 := by
    constructor
    · rintro ⟨j, hj, hn⟩
      obtain ⟨hg, ha⟩ := trans i j x hi hj
      rw [ha]
      exact mul_ne_zero hg hn
    · exact fun h => ⟨i, hi, h⟩
  refine ⟨?_, frame, ?_⟩
  · have e : elliptic U a = ⋃ i, U i ∩ (a i) ⁻¹' ({0}ᶜ : Set ℂ) := by
      ext x
      simp [elliptic]
    rw [e]
    exact isOpen_iUnion fun i => (smooth i).continuousOn.isOpen_inter_preimage
      (ho i) isClosed_singleton.isOpen_compl
  · intro S
    constructor
    · intro h
      refine ⟨fun i x => (a i x)⁻¹, ?_, ?_, ?_⟩
      · intro i
        exact ((smooth i).mono Set.inter_subset_right).inv
          (fun x hx => (frame i x hx.2).mp (h hx.1))
      · intro i x hx hi
        exact mul_inv_cancel₀ ((frame i x hi).mp (h hx))
      · intro i j x _ hi hj
        dsimp
        rw [(trans i j x hi hj).2, mul_inv_rev, mul_comm]
    · rintro ⟨b, _, hb, _⟩ x hx
      obtain ⟨i, hi⟩ := cover x
      refine ⟨i, hi, ?_⟩
      intro hz
      have h := hb i x hx hi
      rw [hz, zero_mul] at h
      exact zero_ne_one h
