import OMAStatements.S_mo_319560

theorem OMA.solution : type_of% @OMA.S_mo_319560.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n L
    induction L with
    | nil => simp
    | cons p L ih =>
      simp only [List.map_cons, List.prod_cons, map_mul, map_inv, ih, mul_one]
      rw [mul_right_comm (Equiv.Perm.sign p.1)]
      simp
  · intro g n r hg hn hr
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hg
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    obtain ⟨t, rfl⟩ := hr
    have hs : 2 + k - 1 = k + 1 := by omega
    have hd : (t + t) / 2 = t := by omega
    dsimp only
    rw [hs, hd]
    refine ⟨?_, ?_, ?_⟩
    · push_cast
      ring
    · rw [Nat.add_mul, Nat.one_mul]
      omega
    · intro ht
      have hpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
      have hpi : (0 : ℝ) < 4 * Real.pi := by positivity
      push_cast
      calc
        _ = (4 * Real.pi) * ((1 + (m : ℝ)) * ((k : ℝ) + 1)) := by ring
        _ < (4 * Real.pi) * ((1 + (m : ℝ)) * ((k : ℝ) + 1) + (t : ℝ)) :=
          mul_lt_mul_of_pos_left (lt_add_of_pos_right _ hpos) hpi
        _ = _ := by ring
  · intro a b c d z hdet hz
    have hnz : (c : ℂ) * z + (d : ℂ) ≠ 0 := by
      intro he
      have hi := congrArg Complex.im he
      simp [Complex.mul_im, Complex.add_im] at hi
      have hc : c = 0 := hi.resolve_right hz.ne'
      have hd := congrArg Complex.re he
      simp [hc, Complex.mul_re, Complex.add_re] at hd
      simp [hc, hd] at hdet
    have hi : (((a : ℂ) * z + (b : ℂ)) / ((c : ℂ) * z + (d : ℂ))).im =
        z.im / ‖(c : ℂ) * z + (d : ℂ)‖ ^ 2 := by
      rw [Complex.div_im, Complex.sq_norm, ← sub_div]
      congr 1
      simp [Complex.mul_im, Complex.add_im, Complex.mul_re, Complex.add_re]
      linear_combination z.im * hdet
    refine ⟨hnz, hi, ?_, ?_⟩
    · rw [hi]
      exact div_pos hz (pow_pos (norm_pos_iff.mpr hnz) _)
    · push_cast
      simp only [neg_mul, ← neg_add, neg_div_neg_eq]
