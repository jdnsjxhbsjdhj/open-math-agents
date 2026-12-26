import OMAStatements.S_mo_45548

open OMA.S_mo_45548

namespace OMA.P45548

theorem gcd_dvd_gcd (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (v : Fin 2 → ℤ) :
    Int.gcd (v 0) (v 1) ∣
      Int.gcd ((g : Matrix (Fin 2) (Fin 2) ℤ).mulVec v 0) ((g : Matrix (Fin 2) (Fin 2) ℤ).mulVec v 1) := by
  apply Int.dvd_gcd
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    exact dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) _)
      (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _)
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    exact dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) _)
      (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _)

theorem orbit_rep (v : Fin 2 → ℤ) : ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℤ,
    (g : Matrix (Fin 2) (Fin 2) ℤ).mulVec ![(Int.gcd (v 0) (v 1) : ℤ), 0] = v := by
  by_cases h : Int.gcd (v 0) (v 1) = 0
  · obtain ⟨h0, h1⟩ := Int.gcd_eq_zero_iff.mp h
    refine ⟨1, ?_⟩
    rw [h]
    ext i
    fin_cases i <;> simp [h0, h1]
  · obtain ⟨a, b, hab, ha, hb⟩ := Int.exists_gcd_one (Nat.pos_of_ne_zero h)
    have hb' := Int.gcd_eq_gcd_ab a b
    rw [hab] at hb'
    push_cast at hb'
    refine ⟨⟨!![a, -Int.gcdB a b; b, Int.gcdA a b], ?_⟩, ?_⟩
    · rw [Matrix.det_fin_two_of]
      linear_combination -hb'
    · ext i
      fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        first
          | linear_combination ha
          | linear_combination -ha
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        first
          | linear_combination hb
          | linear_combination -hb

theorem orbit_iff (v w : Fin 2 → ℤ) :
    (∃ g : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      (g : Matrix (Fin 2) (Fin 2) ℤ).mulVec v = w) ↔ Int.gcd (v 0) (v 1) = Int.gcd (w 0) (w 1) := by
  constructor
  · rintro ⟨g, hg⟩
    have h1 := gcd_dvd_gcd g v
    rw [hg] at h1
    have hv : ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ).mulVec w = v := by
      rw [← hg, Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]
    have h2 := gcd_dvd_gcd g⁻¹ w
    rw [hv] at h2
    exact Nat.dvd_antisymm h1 h2
  · intro h
    obtain ⟨gv, hv⟩ := orbit_rep v
    obtain ⟨gw, hw⟩ := orbit_rep w
    rw [h] at hv
    generalize ((Int.gcd (w 0) (w 1) : ℕ) : ℤ) = d at hv hw
    refine ⟨gw * gv⁻¹, ?_⟩
    rw [← hv, ← hw, Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, mul_assoc,
      inv_mul_cancel, mul_one]

theorem stab (d : ℤ) (hd : d ≠ 0) (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    (g : Matrix (Fin 2) (Fin 2) ℤ).mulVec ![d, 0] = ![d, 0] ↔
      ∃ n : ℤ, (g : Matrix (Fin 2) (Fin 2) ℤ) = !![1, n; 0, 1] := by
  have hdet := g.prop
  rw [Matrix.det_fin_two] at hdet
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    have e00 : (g : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 1 := by
      have : ((g : Matrix (Fin 2) (Fin 2) ℤ) 0 0 - 1) * d = 0 := by linear_combination h0
      rcases mul_eq_zero.mp this with h' | h'
      · linarith
      · exact absurd h' hd
    have e10 : (g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := by
      rcases h1 with h' | h'
      · exact h'
      · exact absurd h' hd
    have e11 : (g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 1 := by
      rw [e00, e10] at hdet
      linarith
    refine ⟨(g : Matrix (Fin 2) (Fin 2) ℤ) 0 1, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e00, e10, e11]
  · rintro ⟨n, hn⟩
    rw [hn]
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end OMA.P45548

open OMA.P45548

theorem OMA.solution : type_of% @OMA.S_mo_45548.main :=
  ⟨orbit_iff, orbit_rep, stab⟩
