import OMAStatements.S_mo_244926

open OMA.S_mo_244926
open scoped BigOperators

private theorem shift_weights (r : ℕ) (d : ℤ) (alpha : Fin r → ℚ) (c : ℚ)
    (hr : 1 ≤ r) :
    parDeg d (fun i => alpha i + c) = parDeg d alpha + (r : ℚ) * c ∧
      parSlope d (fun i => alpha i + c) = parSlope d alpha + c := by
  have hd : parDeg d (fun i => alpha i + c) = parDeg d alpha + (r : ℚ) * c := by
    simp [parDeg, Finset.sum_add_distrib, add_assoc]
  have hn : (r : ℚ) ≠ 0 := by positivity
  refine ⟨hd, ?_⟩
  unfold parSlope
  rw [hd, add_div]
  congr 1
  field_simp

theorem OMA.solution : type_of% @OMA.S_mo_244926.main := by
  refine ⟨?_, ?_, shift_weights, ?_, ?_, ?_⟩
  · intro r1 r2 d1 d2 a1 a2
    simp only [parDeg, Int.cast_add, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
    ring
  · intro r1 r2 p1 p2 h1 h2
    have ha : 0 < (r1 : ℚ) := by positivity
    have hb : 0 < (r2 : ℚ) := by positivity
    have hab : 0 < (r1 : ℚ) + (r2 : ℚ) := add_pos ha hb
    dsimp
    rw [div_lt_div_iff₀ ha hab, div_lt_div_iff₀ ha hb, div_lt_div_iff₀ hab hb,
      div_eq_div_iff ha.ne' hab.ne', div_eq_div_iff ha.ne' hb.ne',
      div_eq_div_iff hab.ne' hb.ne']
    exact ⟨⟨by constructor <;> intro h <;> linarith, by constructor <;> intro h <;> linarith⟩,
      ⟨by constructor <;> intro h <;> linarith, by constructor <;> intro h <;> linarith⟩⟩
  · intro r1 r2 d1 d2 a1 a2 c h1 h2
    rw [(shift_weights r1 d1 a1 c h1).2, (shift_weights r2 d2 a2 c h2).2]
    exact add_lt_add_iff_right c
  · intro k rk pk mu h hp
    have hn : ((∑ i, rk i : ℕ) : ℚ) ≠ 0 := by positivity
    apply (div_eq_iff hn).2
    push_cast
    simp only [hp, Finset.mul_sum]
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · norm_num [parDeg, Fin.sum_univ_two]
    · norm_num [parSlope, parDeg, Fin.sum_univ_two]
    · norm_num [parDeg, Fin.sum_univ_two]
    · norm_num [parSlope, parDeg, Fin.sum_univ_two]
    · intro d w hw he
      have ha : (-1 : ℚ) < (d : ℚ) := by rcases hw with h | h <;> linarith
      have hb : (d : ℚ) < 1 := by rcases hw with h | h <;> linarith
      have ha' : (-1 : ℤ) < d := by exact_mod_cast ha
      have hb' : d < (1 : ℤ) := by exact_mod_cast hb
      have hz : d = 0 := by omega
      rcases hw with h | h <;> norm_num [hz, h] at he
