import OMAStatements.S_mo_372439

open OMA.S_mo_372439

theorem OMA.solution : type_of% @OMA.S_mo_372439.main := by
  intro p hp hm
  have pp : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have sq := Real.sq_sqrt pp.le
  have hd : 4 * ((((p : ℤ) - 1) / 4 : ℤ) : ℝ) = (p : ℝ) - 1 := by
    have h : (p : ℤ) % 4 = 1 := by exact_mod_cast hm
    exact_mod_cast (show 4 * (((p : ℤ) - 1) / 4) = (p : ℤ) - 1 by omega)
  have i1 : ∀ x y : OF p, emb1 p (x * y) = emb1 p x * emb1 p y := by
    intro x y
    simp only [emb1, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, Int.cast_add,
      Int.cast_mul, Int.cast_one]
    linear_combination (x.im : ℝ) * (y.im : ℝ) / 4 * (hd - sq)
  have i2 : ∀ x y : OF p, emb2 p (x * y) = emb2 p x * emb2 p y := by
    intro x y
    simp only [emb2, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, Int.cast_add,
      Int.cast_mul, Int.cast_one]
    linear_combination (x.im : ℝ) * (y.im : ℝ) / 4 * (hd - sq)
  have co : ∀ x : OF p, emb1 p (galConj x) = emb2 p x := by
    intro x
    simp [emb1, emb2, galConj]
    ring
  have no : ∀ x : OF p, emb1 p x * emb2 p x = (normOF x : ℝ) := by
    intro x
    simp only [emb1, emb2, normOF, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow]
    linear_combination (x.im : ℝ)^2 / 4 * (hd - sq)
  have dif : ∀ x : OF p, emb1 p (x - galConj x) = (x.im : ℝ) * Real.sqrt p := by
    intro x
    simp [emb1, galConj, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub]
    ring
  have cj : ∀ x y : OF p, galConj (x * y) = galConj x * galConj y := by
    intro x y
    ext <;> simp [galConj, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;> ring
  have inv : ∀ x : OF p, galConj (galConj x) = x := by
    intro x
    ext <;> simp [galConj]
  have mulc : ∀ x : OF p, x * galConj x = ⟨normOF x, 0⟩ := by
    intro x
    ext <;> simp [galConj, normOF, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;> ring
  have detH : ∀ a b lam, (hzMat p a b lam).det =
      ((normOF lam + a * b * (p : ℤ) : ℤ) : ℝ) := by
    intro a b lam
    rw [Matrix.det_fin_two]
    change (a : ℝ) * Real.sqrt p * ((b : ℝ) * Real.sqrt p) -
      emb1 p lam * (-emb2 p lam) = _
    push_cast
    linear_combination (a : ℝ) * (b : ℝ) * sq + no lam
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    refine ⟨inv x, ?_, cj x y, mulc x, ?_, i1 x y, i2 x y, co x, no x, dif x⟩
    · ext <;> simp [galConj, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add] <;> ring
    · have h := congrArg QuadraticAlgebra.re (mulc (x * y))
      rw [cj, show (x * y) * (galConj x * galConj y) =
        (x * galConj x) * (y * galConj y) by ring, mulc, mulc] at h
      simpa [QuadraticAlgebra.re_mul] using h.symm
  · intro a b lam
    refine ⟨detH a b lam, ?_⟩
    intro M hM
    let x := M 0 0
    let y := M 0 1
    let z := M 1 0
    let w := M 1 1
    let d : OF p := ⟨-1, 2⟩
    let A : OF p := ⟨a, 0⟩
    let B : OF p := ⟨b, 0⟩
    let U := galConj x * lam * z
    let V := galConj y * lam * w
    let L := galConj x * d * A * y + galConj x * lam * w -
      galConj z * galConj lam * y + galConj z * d * B * w
    let a' := normOF x * a + normOF z * b + U.im
    let b' := normOF y * a + normOF w * b + V.im
    have e1add : ∀ s t : OF p, emb1 p (s + t) = emb1 p s + emb1 p t := by
      intro s t
      simp [emb1, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]
      ring
    have e1sub : ∀ s t : OF p, emb1 p (s - t) = emb1 p s - emb1 p t := by
      intro s t
      simp [emb1, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub]
      ring
    have e2add : ∀ s t : OF p, emb2 p (s + t) = emb2 p s + emb2 p t := by
      intro s t
      simp [emb2, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]
      ring
    have e2sub : ∀ s t : OF p, emb2 p (s - t) = emb2 p s - emb2 p t := by
      intro s t
      simp [emb2, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub]
      ring
    have du : emb1 p d = Real.sqrt p := by simp [d, emb1]; ring
    have dv : emb2 p d = -Real.sqrt p := by simp [d, emb2]; ring
    have hc2 : ∀ s : OF p, emb2 p (galConj s) = emb1 p s := by
      intro s
      rw [← co, inv]
    have unim : (U.im : ℝ) * Real.sqrt p =
      emb2 p x * emb1 p lam * emb1 p z - emb1 p x * emb2 p lam * emb2 p z := by
      rw [← dif U, e1sub, co]
      simp only [U, i1, i2, co, hc2]
    have vnim : (V.im : ℝ) * Real.sqrt p =
      emb2 p y * emb1 p lam * emb1 p w - emb1 p y * emb2 p lam * emb2 p w := by
      rw [← dif V, e1sub, co]
      simp only [V, i1, i2, co, hc2]
    have hmat : (M.map (emb2 p)).transpose * hzMat p a b lam * (M.map (emb1 p)) =
        hzMat p a' b' L := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hzMat]
      · simp only [a', Int.cast_add, Int.cast_mul]
        linear_combination (a : ℝ) * Real.sqrt p * no x + (b : ℝ) * Real.sqrt p * no z - unim
      · simp only [L, e1add, e1sub, i1, co, du, A, B]
        simp [emb1] <;> ring
      · simp only [L, e2add, e2sub, i2, hc2, dv, A, B]
        simp [emb2] <;> ring
      · simp only [b', Int.cast_add, Int.cast_mul]
        linear_combination (a : ℝ) * Real.sqrt p * no y + (b : ℝ) * Real.sqrt p * no w - vnim
    have hm1 : (M.map (emb1 p)).det = 1 := by
      rw [Matrix.det_fin_two] at hM ⊢
      simp only [Matrix.map_apply, ← i1, ← e1sub, hM]
      simp [emb1, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
    have hm2 : (M.map (emb2 p)).det = 1 := by
      rw [Matrix.det_fin_two] at hM ⊢
      simp only [Matrix.map_apply, ← i2, ← e2sub, hM]
      simp [emb2, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
    refine ⟨a', b', L, hmat, ?_, ?_⟩
    · have h := congrArg Matrix.det hmat
      simp only [Matrix.det_mul, Matrix.det_transpose, hm1, hm2, one_mul, mul_one, detH] at h
      exact_mod_cast h.symm
    · intro s t hs ht
      let P := M.map (emb1 p)
      let Q := M.map (emb2 p)
      change (P 1 0 : ℂ) * s + (P 1 1 : ℂ) ≠ 0 at hs
      change (Q 1 0 : ℂ) * t + (Q 1 1 : ℂ) ≠ 0 at ht
      have ent := fun i j => congrArg (fun H : Matrix (Fin 2) (Fin 2) ℝ => H i j) hmat
      have e00 := ent 0 0
      have e01 := ent 0 1
      have e10 := ent 1 0
      have e11 := ent 1 1
      simp [Matrix.mul_apply, Fin.sum_univ_two, hzMat] at e00 e01 e10 e11
      have f00 := congrArg Complex.ofReal e00
      have f01 := congrArg Complex.ofReal e01
      have f10 := congrArg Complex.ofReal e10
      have f11 := congrArg Complex.ofReal e11
      push_cast at f00 f01 f10 f11
      let S := mob P s
      let T := mob Q t
      let ds : ℂ := (P 1 0 : ℂ) * s + (P 1 1 : ℂ)
      let dt : ℂ := (Q 1 0 : ℂ) * t + (Q 1 1 : ℂ)
      let ns : ℂ := (P 0 0 : ℂ) * s + (P 0 1 : ℂ)
      let nt : ℂ := (Q 0 0 : ℂ) * t + (Q 0 1 : ℂ)
      let k : ℂ := (a : ℂ) * (Real.sqrt p : ℂ)
      let l : ℂ := (b : ℂ) * (Real.sqrt p : ℂ)
      have hps : S * ds = ns := div_mul_cancel₀ _ hs
      have hqt : T * dt = nt := div_mul_cancel₀ _ ht
      have hclear :
          (k * S * T + (emb1 p lam : ℂ) * T - (emb2 p lam : ℂ) * S + l) * (ds * dt) =
          k * ns * nt + (emb1 p lam : ℂ) * ds * nt - (emb2 p lam : ℂ) * ns * dt +
            l * ds * dt := by
        calc
          _ = k * (S * ds) * (T * dt) + (emb1 p lam : ℂ) * ds * (T * dt) -
              (emb2 p lam : ℂ) * (S * ds) * dt + l * ds * dt := by ring
          _ = _ := by rw [hps, hqt]
      have hexpand :
          k * ns * nt + (emb1 p lam : ℂ) * ds * nt - (emb2 p lam : ℂ) * ns * dt +
            l * ds * dt =
          (a' : ℂ) * (Real.sqrt p : ℂ) * s * t + (emb1 p L : ℂ) * t -
            (emb2 p L : ℂ) * s + (b' : ℂ) * (Real.sqrt p : ℂ) := by
        simp only [k, l, ns, nt, ds, dt, P, Q, Matrix.map_apply]
        linear_combination s * t * f00 + t * f01 + s * f10 + f11
      change hzEq p a b lam S T ↔ hzEq p a' b' L s t
      unfold hzEq
      rw [← hexpand, ← hclear, mul_eq_zero]
      simp [k, l, show ds ≠ 0 from hs, show dt ≠ 0 from ht]
  · intro a b lam s hs hn
    dsimp only
    let D : ℂ := (a : ℂ) * (Real.sqrt p : ℂ) * s + (emb1 p lam : ℂ)
    have hD : D ≠ 0 := by
      intro hz
      have hi := congrArg Complex.im hz
      have ha : a = 0 := by
        simpa [D, Complex.mul_im, hp.ne_zero, hs.ne'] using hi
      have h1 : emb1 p lam = 0 := by simpa [D, ha] using congrArg Complex.re hz
      have irr : Irrational (Real.sqrt p) := Nat.Prime.irrational_sqrt hp
      have h2 : lam.im = 0 := by
        by_contra h
        have he : (lam.im : ℝ) ≠ 0 := by exact_mod_cast h
        apply irr
        refine ⟨(-2 * (lam.re : ℚ) - lam.im) / lam.im, ?_⟩
        push_cast
        apply (div_eq_iff he).2
        unfold emb1 at h1
        linear_combination -2 * h1
      have hr : lam.re = 0 := by
        unfold emb1 at h1
        simpa [h2] using h1
      exact hn.elim (fun h => h ha) (fun h => h (by ext <;> simp [hr, h2]))
    have him : (((emb2 p lam : ℂ) * s - (b : ℂ) * (Real.sqrt p : ℂ)) /
        ((a : ℂ) * (Real.sqrt p : ℂ) * s + (emb1 p lam : ℂ))).im =
        ((normOF lam + a * b * (p : ℤ) : ℤ) : ℝ) * s.im /
        ‖(a : ℂ) * (Real.sqrt p : ℂ) * s + (emb1 p lam : ℂ)‖ ^ 2 := by
      rw [Complex.div_im, Complex.sq_norm, ← sub_div]
      congr 1
      simp [Complex.mul_im, Complex.mul_re, Complex.sub_im, Complex.sub_re]
      push_cast
      linear_combination s.im * (no lam + (a : ℝ) * (b : ℝ) * sq)
    refine ⟨hD, ?_, him, ?_⟩
    · unfold hzEq
      change _ * _ * s * (_ / D) + _ * (_ / D) - _ * s + _ = 0
      field_simp [hD]
      dsimp [D]
      ring
    · have hnD : 0 < ‖D‖ ^ 2 := pow_pos (norm_pos_iff.mpr hD) _
      rw [him]
      rw [div_pos_iff_of_pos_right hnD, mul_pos_iff_of_pos_right hs, Int.cast_pos]
  · simp [normOF, hzEq, emb1, emb2, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, sub_eq_zero, eq_comm]
  · intro a b lam
    have h (k : ℤ) (hk : k = 2 ∨ k = 3) :
        (normOF lam + a * b * 5) % 5 ≠ k := by
      intro hh
      have e : ((normOF lam + a * b * 5 : ℤ) : ZMod 5) = (k : ZMod 5) := by
        rw [← hh]
        exact (ZMod.intCast_mod _ 5).symm
      norm_num [normOF] at e
      rw [show (5 : ZMod 5) = 0 from ZMod.natCast_self 5, mul_zero, add_zero] at e
      have fin : ∀ r s : ZMod 5, r ^ 2 + r * s - s ^ 2 ≠ 2 ∧
          r ^ 2 + r * s - s ^ 2 ≠ 3 := by decide
      rcases hk with rfl | rfl
      · exact (fin (lam.re : ZMod 5) (lam.im : ZMod 5)).1 e
      · exact (fin (lam.re : ZMod 5) (lam.im : ZMod 5)).2 e
    exact ⟨h 2 (Or.inl rfl), h 3 (Or.inr rfl)⟩
  · exact ⟨⟨0, 0, ⟨1, 0⟩, by decide⟩, ⟨0, 0, ⟨2, 0⟩, by decide⟩,
      ⟨1, 1, ⟨0, 0⟩, by decide⟩⟩
