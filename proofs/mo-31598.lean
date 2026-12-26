import OMAStatements.S_mo_31598

theorem OMA.solution : type_of% @OMA.S_mo_31598.main := by
  refine ⟨?_, fun d => by rw [Nat.mul_div_cancel' (Nat.even_mul_succ_self d).two_dvd]; ring, ?_, ?_⟩
  · intro K _ d h2 so
    let idx := {p : Fin (2 * d + 1) × Fin (2 * d + 1) // p.1 < p.2}
    let e : so ≃ₗ[K] (idx → K) :=
      { toFun := fun M p ↦ M.1 p.1.1 p.1.2
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun f ↦
          ⟨Matrix.of fun i j ↦
              if h1 : i < j then f ⟨(i, j), h1⟩
              else if h2' : j < i then -f ⟨(j, i), h2'⟩
              else 0,
           by
            ext i j
            simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
            obtain h | h | h := lt_trichotomy i j <;> simp [h, h.not_gt]⟩
        left_inv := fun ⟨M, hM⟩ ↦ by
          ext i j
          have h := congrFun (congrFun hM i) j
          simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
          simp only [Matrix.of_apply]
          obtain h1 | rfl | h1 := lt_trichotomy i j
          · simp [h1]
          · simp only [lt_irrefl, ↓reduceDIte]
            exact ((mul_eq_zero.1 (by linear_combination h : (2 : K) * M i i = 0)).resolve_left h2).symm
          · simp only [h1.not_gt, h1, ↓reduceDIte]
            linear_combination -h
        right_inv := fun f ↦ by
          funext ⟨⟨i, j⟩, hij⟩
          simp [hij] }
    rw [e.finrank_eq, Module.finrank_pi]
    let e2 : idx ≃ Σ j : Fin (2 * d + 1), Fin j.1 :=
      { toFun := fun ⟨⟨i, j⟩, hij⟩ ↦ ⟨j, ⟨i.1, hij⟩⟩
        invFun := fun ⟨j, i⟩ ↦ ⟨(⟨i.1, by omega⟩, j), i.2⟩
        left_inv := fun ⟨⟨i, j⟩, _⟩ ↦ rfl
        right_inv := fun ⟨j, i⟩ ↦ rfl }
    rw [Fintype.card_congr e2, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ k), Finset.sum_range_id]
    exact Nat.div_eq_of_eq_mul_left two_pos (by rw [Nat.add_sub_cancel]; ring)
  · intro K _ M J
    rw [Matrix.trace_fin_two]
    constructor
    · intro h
      simpa [J, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] using
        congrFun (congrFun h 0) 1
    · intro htr
      ext i j
      fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;>
        first | exact htr | linear_combination htr | linear_combination -htr | ring
  · intro K _ h2 Q φ
    have z {a : K} (h : (2 : K) * a = 0) : a = 0 := (mul_eq_zero.1 h).resolve_left h2
    refine ⟨fun u v huv => ?_, fun M => ⟨fun hM => ?_, ?_⟩⟩
    · funext i
      fin_cases i
      · simpa [φ] using congrFun (congrFun huv 1) 0
      · simpa [φ] using congrFun (congrFun huv 0) 2
      · simpa [φ] using congrFun (congrFun huv 1) 2
    · have hent : ∀ i j : Fin 3, (M.transpose * Q + Q * M) i j = 0 :=
        fun i j ↦ congrFun (congrFun hM i) j
      have h00 := hent 0 0; have h11 := hent 1 1; have h22 := hent 2 2
      have h01 := hent 0 1; have h02 := hent 0 2; have h12 := hent 1 2
      simp [Q, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three] at h00 h11 h22 h01 h02 h12
      refine ⟨![M 1 0, M 0 2, M 1 2], ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [φ, z (by linear_combination h00 : (2 : K) * M 0 0 = 0),
          z (by linear_combination h11 : (2 : K) * M 1 1 = 0),
          z (by linear_combination -h22 : (2 : K) * M 2 2 = 0)]
      · linear_combination -h01
      · linear_combination h02
      · linear_combination h12
    · rintro ⟨v, rfl⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [φ, Q, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
