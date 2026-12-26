import OMAStatements.S_mo_219191
open OMA.S_mo_219191 Set Real

private lemma transfer {P : Seq2 → Prop} (hp : CZ P) {U : Seq2} (h : P (lap U)) :
    Hess P U := by
  intro i j
  convert hp _ h i j using 1
  funext k
  unfold D lap
  by_cases hz : (k.1:ℂ)^2 + (k.2:ℂ)^2 = 0
  · have he : (k.1:ℝ)^2 + (k.2:ℝ)^2 = 0 := by exact_mod_cast hz
    have h1 : (k.1:ℝ) = 0 := by nlinarith [sq_nonneg (k.2:ℝ)]
    have h2 : (k.2:ℝ) = 0 := by nlinarith
    have ha : axis i k = 0 := by
      cases i <;> simp only [axis, Bool.false_eq_true, if_false, if_true]
      · exact_mod_cast h2
      · exact_mod_cast h1
    simp [ha]
  field_simp

private lemma commute (U : Seq2) (i : Bool) : D i (lap U) = lap (D i U) := by
  funext k
  unfold D lap
  ring

theorem OMA.solution : type_of% @OMA.S_mo_219191.main := by
  constructor
  · rintro P Q U _ hp hq rfl h
    have h2 : Hess P U := transfer hp (h.elim id fun e => e.2 (transfer hq e.1))
    refine ⟨h2,fun h1 => ?_⟩
    have h3 (i : Bool) : Hess P (D i U) := transfer hp (by rw [← commute]; exact h1 h2 i)
    refine ⟨h3,fun h4 => transfer hp ?_⟩
    rw [← commute,← commute]
    exact h4 h3
  rintro ⟨V,W,Z,M,hM,h⟩
  let G := fun x => W x / x + 2 * V x / x^2
  have hb (x : ℝ) (hx : 0 < x) (hx1 : x ≤ 1) : |G x| ≤ 3*M := by
    obtain ⟨_,_,_,hv,hw⟩ := h x hx hx1
    unfold G
    apply le_trans (abs_add_le _ _)
    rw [abs_div,abs_div,abs_mul,abs_of_pos hx,abs_of_pos (sq_pos_of_pos hx),
      abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [(div_le_iff₀ hx).mpr hw, (div_le_iff₀ (sq_pos_of_pos hx)).mpr
      (show 2 * |V x| ≤ 2*M*x^2 by linarith)]
  let e := exp (-(6*M+1))
  have he : 0 < e := exp_pos _
  have he1 : e ≤ 1 := (exp_lt_one_iff.mpr (by linarith : -(6*M+1) < 0)).le
  let H := fun x => G x + log x
  have hd : ∀ x ∈ Icc e 1, HasDerivWithinAt H ((fun _ : ℝ => (0:ℝ)) x) (Icc e 1) x := by
    intro x hx
    have hx0 := he.trans_le hx.1
    obtain ⟨dV,dW,hz,_,_⟩ := h x hx0 hx.2
    have dx := hasDerivAt_id' x
    have hh := ((dW.div dx hx0.ne').add
      ((dV.const_mul 2).div (dx.pow 2) (by change x^2 ≠ 0; positivity))).add
        (Real.hasDerivAt_log hx0.ne')
    apply HasDerivAt.hasDerivWithinAt
    convert hh using 1 <;> first | rfl | skip
    simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp
    linarith
  have heq := norm_image_sub_le_of_norm_deriv_le_segment' (C := 0) hd
    (by intros; simp) 1 (right_mem_Icc.mpr he1)
  rw [zero_mul,norm_le_zero_iff,sub_eq_zero] at heq
  have hlog : log e = -(6*M+1) := log_exp _
  unfold H at heq
  rw [log_one,hlog] at heq
  linarith [(abs_le.mp (hb 1 zero_lt_one le_rfl)).1,(abs_le.mp (hb e he he1)).2]

