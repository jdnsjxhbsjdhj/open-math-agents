import OMAStatements.S_mo_343377

theorem OMA.solution : type_of% @OMA.S_mo_343377.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G inst Γ K₁ K₂ g h
    refine ⟨{
      toFun := Quotient.map (fun x => x * g) ?_
      invFun := Quotient.map (fun x => x * g⁻¹) ?_
      left_inv := ?_
      right_inv := ?_ }⟩
    · rintro x y ⟨γ, hγ, k, hk, rfl⟩
      refine ⟨γ, hγ, g⁻¹ * k * g, (h _).2 ?_, ?_⟩
      · convert hk using 1 <;> group
      · group
    · rintro x y ⟨γ, hγ, k, hk, rfl⟩
      refine ⟨γ, hγ, g * k * g⁻¹, (h _).1 hk, ?_⟩
      group
    · intro q
      induction q using Quotient.inductionOn with
      | h x =>
        change Quotient.mk _ ((x * g) * g⁻¹) = Quotient.mk _ x
        congr 1
        group
    · intro q
      induction q using Quotient.inductionOn with
      | h x =>
        change Quotient.mk _ ((x * g⁻¹) * g) = Quotient.mk _ x
        congr 1
        group
  · intro n Q h
    have hd := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hd
    have hz : (Q.det - 1) * (Q.det + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hz with hz | hz
    · left
      linarith
    · right
      linarith
  · intro a b c d z _
    rw [Complex.div_im]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, add_zero, sub_zero]
    congr 1
    ring
