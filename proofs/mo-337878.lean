import OMAStatements.S_mo_337878

open OMA.S_mo_337878

universe u

private theorem preserves_basis {K : Type u} [Field K]
    (A : Matrix (Fin 2) (Fin 2) K) (i j : Fin 2) (h : j ≠ i) :
    (∀ c : K, ∃ d : K, A.mulVec (c • stdE i) = d • stdE i) ↔ A j i = 0 := by
  have value (c : K) (k : Fin 2) :
      A.mulVec (c • stdE i) k = A k i * c := by
    classical
    simp [Matrix.mulVec, dotProduct, stdE, Pi.smul_apply, smul_eq_mul, mul_ite]
  constructor
  · intro hp
    obtain ⟨d, hd⟩ := hp 1
    have hh := congrFun hd j
    rw [value] at hh
    simpa [stdE, h, Pi.smul_apply, smul_eq_mul] using hh
  · intro ha c
    refine ⟨A i i * c, funext fun k => ?_⟩
    rw [value]
    revert h ha
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp_all [stdE, Pi.smul_apply, smul_eq_mul]

theorem OMA.solution : type_of% @OMA.S_mo_337878.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ V _ _ _ S F
    have dim := Submodule.finrank_sup_add_finrank_inf_eq S F
    have sum_eq (h : S ⊓ F = ⊥) :
        Module.finrank K (↥(S ⊔ F)) = Module.finrank K S + Module.finrank K F := by
      rw [h, finrank_bot, Nat.add_zero] at dim
      exact dim
    constructor
    · constructor
      · rintro ⟨ht, hb⟩
        exact ⟨(sum_eq hb).symm.trans (Submodule.eq_top_iff_finrank_eq.mp ht), hb⟩
      · rintro ⟨hd, hb⟩
        exact ⟨Submodule.eq_top_of_finrank_eq (by rw [sum_eq hb, hd]), hb⟩
    · rintro ⟨ht, hb⟩
      exact ⟨Submodule.prodEquivOfIsCompl S F
        ⟨disjoint_iff_inf_le.mpr hb.le, codisjoint_iff_le_sup.mpr ht.ge⟩⟩
  · intro K _ A
    have h₀ := preserves_basis A 0 1 (by decide)
    have h₁ := preserves_basis A 1 0 (by decide)
    exact ⟨h₀, h₁, and_congr h₀ h₁⟩
  · intro K _
    dsimp
    refine ⟨?_, (preserves_basis _ 0 1 (by decide)).2 ?_, ?_⟩
    · simp [Matrix.det_fin_two]
    · rfl
    · intro h
      exact one_ne_zero ((preserves_basis _ 1 0 (by decide)).1 h)
