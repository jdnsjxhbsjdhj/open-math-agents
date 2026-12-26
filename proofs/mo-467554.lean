import OMAStatements.S_mo_467554

namespace OMA.S_mo_467554_Proof

open OMA.S_mo_467554
open scoped BigOperators Matrix

private lemma units_val_prod {ι : Type*} (s : Finset ι) (f : ι → ℂˣ) :
    ((∏ i ∈ s, f i : ℂˣ) : ℂ) = ∏ i ∈ s, (f i : ℂ) :=
  map_prod (Units.coeHom ℂ) f s

private lemma cuspLift_iterate (θ : ℝ) (p : ℂ × ℂ) :
    ∀ m : ℕ, (cuspLift θ)^[m] p = cuspLift ((m : ℝ) * θ) p := by
  intro m
  induction m with
  | zero =>
    simp [cuspLift]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [cuspLift, Prod.mk.injEq, Nat.cast_add, Nat.cast_one]
    constructor
    · rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    · rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring

private lemma zeta6_val : zeta6 = 1 / 2 + Complex.I * (Real.sqrt 3 / 2) := by
  unfold zeta6
  rw [show Complex.I * ((Real.pi : ℂ) / 3) = ((Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring]
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast
  ring

private lemma exp_neg_pi_div_three_ne_one :
    Complex.exp (-Complex.I * ((Real.pi : ℂ) / 3)) ≠ 1 := by
  intro h
  have hre := congrArg Complex.re h
  rw [show -Complex.I * ((Real.pi : ℂ) / 3) = ((-(Real.pi / 3) : ℝ) : ℂ) * Complex.I by
    push_cast; ring] at hre
  rw [Complex.exp_mul_I] at hre
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero, Complex.one_re,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.cos_pi_div_three] at hre
  norm_num at hre

private lemma exp_two_pi_i : Complex.exp (Complex.I * (2 * (Real.pi : ℂ))) = 1 := by
  rw [show Complex.I * (2 * (Real.pi : ℂ)) = (2 * (Real.pi : ℂ)) * Complex.I by ring]
  exact Complex.exp_two_pi_mul_I

private lemma exp_pi_i : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
  rw [show Complex.I * (Real.pi : ℂ) = (Real.pi : ℂ) * Complex.I by ring]
  exact Complex.exp_pi_mul_I

end OMA.S_mo_467554_Proof

theorem OMA.solution : type_of% @OMA.S_mo_467554.main := by
  open OMA.S_mo_467554 OMA.S_mo_467554_Proof in
  constructor
  · intro n k E
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx i
      simp only [monomialMap, units_val_prod, Units.val_zpow_eq_zpow_val,
        norm_prod, norm_zpow]
      exact Finset.prod_eq_one fun j _ => by rw [hx j, one_zpow]
    · intro x
      funext j
      apply Units.ext
      simp [radialHomotopy, radialFactor]
    · intro x j
      have hpos : 0 < ‖(x j : ℂ)‖ := norm_pos_iff.mpr (x j).ne_zero
      simp only [radialHomotopy, radialFactor, Units.val_mul, Units.val_mk0, norm_mul,
        Complex.norm_real, Real.rpow_neg_one, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
      exact inv_mul_cancel₀ hpos.ne'
    · intro s x hx
      funext j
      apply Units.ext
      simp [radialHomotopy, radialFactor, hx j]
    · intro s x
      funext i
      apply Units.ext
      simp only [monomialMap, radialHomotopy, radialFactor, units_val_prod,
        Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_mk0]
      rw [Finset.prod_congr rfl fun j _ => mul_zpow _ _ _]
      rw [Finset.prod_mul_distrib]
      congr 1
      have hnorm : ‖∏ j : Fin n, (x j : ℂ) ^ E i j‖ = ∏ j : Fin n, ‖(x j : ℂ)‖ ^ E i j := by
        simp [norm_prod, norm_zpow]
      have hpos : ∀ j : Fin n, 0 < ‖(x j : ℂ)‖ := fun j => norm_pos_iff.mpr (x j).ne_zero
      have hreal : (∏ j : Fin n, ‖(x j : ℂ)‖ ^ E i j) ^ (-s) =
          ∏ j : Fin n, (‖(x j : ℂ)‖ ^ (-s)) ^ E i j := by
        rw [← Real.finsetProd_rpow _ _ (fun j _ => (zpow_pos (hpos j) _).le)]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [← Real.rpow_intCast ‖(x j : ℂ)‖, ← Real.rpow_intCast (‖(x j : ℂ)‖ ^ (-s)),
          ← Real.rpow_mul (hpos j).le, ← Real.rpow_mul (hpos j).le, mul_comm]
      rw [hnorm, hreal, Complex.ofReal_prod]
      exact Finset.prod_congr rfl fun j _ => by push_cast; rfl
    · intro y hy s x hxy
      have hcomm : monomialMap E (radialHomotopy n s x) = radialHomotopy k s (monomialMap E x) := by
        funext i
        apply Units.ext
        simp only [monomialMap, radialHomotopy, radialFactor, units_val_prod,
          Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_mk0]
        rw [Finset.prod_congr rfl fun j _ => mul_zpow _ _ _]
        rw [Finset.prod_mul_distrib]
        congr 1
        have hnorm : ‖∏ j : Fin n, (x j : ℂ) ^ E i j‖ = ∏ j : Fin n, ‖(x j : ℂ)‖ ^ E i j := by
          simp [norm_prod, norm_zpow]
        have hpos : ∀ j : Fin n, 0 < ‖(x j : ℂ)‖ := fun j => norm_pos_iff.mpr (x j).ne_zero
        have hreal : (∏ j : Fin n, ‖(x j : ℂ)‖ ^ E i j) ^ (-s) =
            ∏ j : Fin n, (‖(x j : ℂ)‖ ^ (-s)) ^ E i j := by
          rw [← Real.finsetProd_rpow _ _ (fun j _ => (zpow_pos (hpos j) _).le)]
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [← Real.rpow_intCast ‖(x j : ℂ)‖, ← Real.rpow_intCast (‖(x j : ℂ)‖ ^ (-s)),
            ← Real.rpow_mul (hpos j).le, ← Real.rpow_mul (hpos j).le, mul_comm]
        rw [hnorm, hreal, Complex.ofReal_prod]
        exact Finset.prod_congr rfl fun j _ => by push_cast; rfl
      rw [hcomm, hxy]
      funext i
      apply Units.ext
      simp [radialHomotopy, radialFactor, hy i]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro θ p hp
      simp only [cuspFiber, Set.mem_ofPred_eq, cuspLift] at hp ⊢
      rw [mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
      have h1 : (2 : ℕ) * (Complex.I * ((θ : ℂ) / 2)) = Complex.I * (θ : ℂ) := by push_cast; ring
      have h2 : (3 : ℕ) * (Complex.I * ((θ : ℂ) / 3)) = Complex.I * (θ : ℂ) := by push_cast; ring
      rw [h1, h2, hp]
      ring
    · intro p
      simp [cuspLift]
    · intro θ₁ θ₂ p
      simp only [cuspLift, Prod.mk.injEq]
      constructor
      · rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
      · rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    · intro p hp
      simp only [cuspFiber, Set.mem_ofPred_eq, cuspLift] at hp ⊢
      rw [mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
      have h1 : (2 : ℕ) * (Complex.I * (((2 * Real.pi : ℝ) : ℂ) / 2)) =
          Complex.I * (2 * (Real.pi : ℂ)) := by push_cast; ring
      have h2 : (3 : ℕ) * (Complex.I * (((2 * Real.pi : ℝ) : ℂ) / 3)) =
          Complex.I * (2 * (Real.pi : ℂ)) := by push_cast; ring
      rw [h1, h2, exp_two_pi_i, one_mul, one_mul, hp]
    · intro p
      rw [cuspLift_iterate]
      simp only [cuspLift, Nat.cast_ofNat]
      have h1 : Complex.I * (((6 * (2 * Real.pi) : ℝ) : ℂ) / 3) =
          ((2 : ℕ) : ℂ) * (Complex.I * (2 * (Real.pi : ℂ))) := by push_cast; ring
      have h2 : Complex.I * (((6 * (2 * Real.pi) : ℝ) : ℂ) / 2) =
          ((3 : ℕ) : ℂ) * (Complex.I * (2 * (Real.pi : ℂ))) := by push_cast; ring
      rw [h1, h2, Complex.exp_nat_mul, Complex.exp_nat_mul, exp_two_pi_i]
      simp
    · intro m hm1 hm6 hid
      have hp := congrFun hid (1, 1)
      rw [cuspLift_iterate] at hp
      simp only [cuspLift, id, mul_one, Prod.mk.injEq] at hp
      interval_cases m
      · have h := congrArg Complex.re hp.2
        simp only [Nat.cast_one, one_mul] at h
        have heq : Complex.I * (((2 * Real.pi : ℝ) : ℂ) / 2) = Complex.I * (Real.pi : ℂ) := by
          push_cast; ring
        rw [heq, exp_pi_i] at h; norm_num at h
      · have h := congrArg Complex.im hp.1
        simp only [Nat.cast_ofNat] at h
        have heq : Complex.I * (((2 * (2 * Real.pi) : ℝ) : ℂ) / 3) =
            ((4 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [heq, Complex.exp_mul_I] at h
        have hsin : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
          rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi,
            Real.sin_pi_div_three]
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, add_zero, mul_one,
          Complex.one_im, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hsin] at h
        have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
        linarith
      · have h := congrArg Complex.re hp.2
        simp only [Nat.cast_ofNat] at h
        have heq : Complex.I * (((3 * (2 * Real.pi) : ℝ) : ℂ) / 2) =
            ((3 : ℕ) : ℂ) * (Complex.I * (Real.pi : ℂ)) := by push_cast; ring
        rw [heq, Complex.exp_nat_mul, exp_pi_i] at h; norm_num at h
      · have h := congrArg Complex.im hp.1
        simp only [Nat.cast_ofNat] at h
        have heq : Complex.I * (((4 * (2 * Real.pi) : ℝ) : ℂ) / 3) =
            ((8 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [heq, Complex.exp_mul_I] at h
        have hsin : Real.sin (8 * Real.pi / 3) = Real.sqrt 3 / 2 := by
          rw [show 8 * Real.pi / 3 = 2 * Real.pi / 3 + 2 * Real.pi by ring, Real.sin_add_two_pi,
            show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
            Real.sin_pi_div_three]
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, add_zero, mul_one,
          Complex.one_im, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hsin] at h
        have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
        linarith
      · have h := congrArg Complex.re hp.2
        simp only [Nat.cast_ofNat] at h
        have heq : Complex.I * (((5 * (2 * Real.pi) : ℝ) : ℂ) / 2) =
            ((5 : ℕ) : ℂ) * (Complex.I * (Real.pi : ℂ)) := by push_cast; ring
        rw [heq, Complex.exp_nat_mul, exp_pi_i] at h; norm_num at h
    · intro z hz
      have hd : HasDerivAt (fun t : ℝ => t ^ (-(1 : ℝ) / 6))
          ((-(1 : ℝ) / 6) * z ^ ((-(1 : ℝ) / 6) - 1)) z :=
        Real.hasDerivAt_rpow_const (Or.inl hz.ne')
      rw [hd.deriv, Real.rpow_sub_one hz.ne']
      field_simp [hz.ne']
      ring
    · rw [← Complex.exp_sub]
      congr 1
      ring
    · exact exp_neg_pi_div_three_ne_one
    · unfold monodromyMatrix
      simp [Matrix.det_fin_two]
    · unfold monodromyMatrix
      simp [Matrix.trace_fin_two]
    · decide
    · intro m hm1 hm6
      interval_cases m <;> decide
    · rintro ⟨g, P, ⟨σ, hσ⟩, hconj⟩
      have htr : Matrix.trace (monodromyMatrix.map (Int.castRingHom ℂ)) = Matrix.trace P := by
        rw [← hconj]
        calc Matrix.trace ((g.val : Matrix (Fin 2) (Fin 2) ℂ) * P * ((g⁻¹).val : Matrix (Fin 2) (Fin 2) ℂ))
            = Matrix.trace (((g⁻¹).val : Matrix (Fin 2) (Fin 2) ℂ) *
                (g.val : Matrix (Fin 2) (Fin 2) ℂ) * P) := by
              rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
          _ = Matrix.trace P := by
              have hinv : ((g⁻¹).val : Matrix (Fin 2) (Fin 2) ℂ) * (g.val : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
                by exact_mod_cast Units.inv_mul g
              rw [hinv, Matrix.one_mul]
      have hM : Matrix.trace (monodromyMatrix.map (Int.castRingHom ℂ)) = (1 : ℂ) := by
        simp [monodromyMatrix, Matrix.trace_fin_two]
      have hfin : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a => by fin_cases a <;> simp
      have hP : Matrix.trace P = if σ 0 = 0 then (2 : ℂ) else (0 : ℂ) := by
        simp only [Matrix.trace_fin_two, hσ]
        rcases hfin (σ 0) with h0 | h0
        · rcases hfin (σ 1) with h1 | h1
          · exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
          · simp [h0, h1]; norm_num
        · rcases hfin (σ 1) with h1 | h1
          · simp [h0, h1]
          · exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
      rw [hM, hP] at htr
      split_ifs at htr <;> norm_num at htr
    · constructor
      · simp [monodromyMatrix]
      · rw [zeta6_val]
        simp only [monodromyMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Int.cast_neg,
          Int.cast_one, neg_mul, one_mul]
        have hs : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
          norm_cast
          exact Real.sq_sqrt (by norm_num)
        ring_nf
        rw [Complex.I_sq, hs]
        ring
