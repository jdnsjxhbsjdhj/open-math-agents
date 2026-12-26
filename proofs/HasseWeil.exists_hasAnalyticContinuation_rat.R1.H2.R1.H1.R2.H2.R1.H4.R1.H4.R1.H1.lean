import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @drdedge
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c5324b196306fdeb428b13551b30df65ba7917c/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H3.R1.H2.R1.H4.lean#L19-L157

open scoped MatrixGroups UpperHalfPlane ModularForm Classical
open Matrix UpperHalfPlane CongruenceSubgroup

namespace OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H4_R1_H4_R1_H1

noncomputable section

abbrev G (N : ℕ) := (Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)
variable {p N : ℕ} [NeZero p]

private def Dq (i : Fin p) : GL (Fin 2) ℚ :=
  GeneralLinearGroup.mkOfDetNeZero !![1, (i.val : ℚ); 0, (p : ℚ)]
    (by simp [Matrix.det_fin_two, NeZero.ne p])

private def D (i : Fin p) : GL (Fin 2) ℝ :=
  GeneralLinearGroup.map (Rat.castHom ℝ) (Dq i)

private lemma matrixD (i : Fin p) : (D i).val = !![1, (i.val : ℝ); 0, (p : ℝ)] := by
  ext a b
  rw [D, GeneralLinearGroup.map_apply]
  change Rat.castHom ℝ (!![1, (i.val : ℚ); 0, (p : ℚ)] a b) = _
  fin_cases a <;> fin_cases b <;> simp

private lemma detD (i : Fin p) : ((D i).det.val : ℝ) = (p : ℝ) := by
  change (D i).val.det = _
  rw [matrixD]
  simp [Matrix.det_fin_two]

private lemma actD (i : Fin p) (z : ℍ) : ((D i • z : ℍ) : ℂ) = ((z : ℂ) + i.val) / p := by
  have hd : 0 < (D i).det.val := by rw [detD]; exact_mod_cast NeZero.pos p
  rw [coe_smul_of_det_pos hd]
  simp [num, denom, matrixD]

private lemma slashD (f : ℍ → ℂ) (i : Fin p) (z : ℍ) :
    (f ∣[(2 : ℤ)] D i) z = f (D i • z) / p := by
  have hd : 0 < (D i).det.val := by rw [detD]; exact_mod_cast NeZero.pos p
  rw [ModularForm.slash_def]
  simp [σ, denom, matrixD, Nat.cast_pos, NeZero.pos p]
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  field_simp

private def U (p : ℕ) [NeZero p] (f : ℍ → ℂ) : ℍ → ℂ := ∑ i : Fin p, f ∣[(2 : ℤ)] D i

private lemma zero [NeZero N] (f : CuspForm (G N) 2) {c : OnePoint ℝ} (hc : IsCusp c (G N)) :
    c.IsZeroAt (U p f) 2 := by
  have aux (i : Fin p) : c.IsZeroAt ((f : ℍ → ℂ) ∣[(2 : ℤ)] D i) 2 := by
    apply OnePoint.IsZeroAt.smul_iff.mp
    apply CuspFormClass.zero_at_cusps
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff] at hc ⊢
    obtain ⟨x, rfl⟩ := hc
    exact ⟨Dq i • x, OnePoint.map_smul (Rat.castHom ℝ) (Dq i) x⟩
  unfold U
  induction (Finset.univ : Finset (Fin p)) using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact CuspFormClass.zero_at_cusps (0 : CuspForm (G N) 2) hc
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (aux i).add ih

private lemma permuteLower (A : SL(2, ℤ)) (hA : A ∈ Gamma0 N) (hpN : p ∣ N) :
    ∃ e : Fin p → Fin p, Function.Bijective e ∧ ∀ i,
      ∃ B ∈ G (p * N), D i * Matrix.SpecialLinearGroup.mapGL ℝ A = B * D (e i) := by
  let a : ℤ := A 0 0
  let b : ℤ := A 0 1
  let c : ℤ := A 1 0
  let d : ℤ := A 1 1
  have hd : a * d - b * c = 1 := by
    simpa only [Matrix.det_fin_two] using A.det_coe
  have hc : (c : ZMod N) = 0 := Gamma0_mem.mp hA
  have hc' : (c : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd c p).mpr <|
      dvd_trans (by exact_mod_cast hpN : (p : ℤ) ∣ (N : ℤ))
        ((ZMod.intCast_zmod_eq_zero_iff_dvd c N).mp hc)
  have had : (a : ZMod p) * d = 1 := by
    have h := congrArg (fun x : ℤ => (x : ZMod p)) hd
    simpa [hc'] using h
  let e : Fin p → Fin p := fun i =>
    ⟨(((b : ZMod p) + i.val * d) * d).val, ZMod.val_lt _⟩
  have he (i : Fin p) : ((e i).val : ZMod p) = ((b : ZMod p) + i.val * d) * d :=
    ZMod.natCast_zmod_val _
  have hrel (i : Fin p) : (a : ZMod p) * (e i).val = b + (i.val : ZMod p) * d := by
    rw [he, mul_left_comm, had, mul_one]
  refine ⟨e, Finite.injective_iff_bijective.mp ?_, ?_⟩
  · intro i j hij
    have h := hrel i
    rw [hij, hrel j] at h
    have h' := congrArg (fun x : ZMod p => (a : ZMod p) * x) (add_left_cancel h)
    have heq : (j.val : ZMod p) = i.val := by
      rwa [mul_left_comm, had, mul_one, mul_left_comm, had, mul_one] at h'
    exact Fin.val_injective (Nat.ModEq.eq_of_lt_of_lt
      ((ZMod.natCast_eq_natCast_iff _ _ _).mp heq.symm) i.isLt j.isLt)
  · intro i
    let x : ℤ := i.val
    let y : ℤ := (e i).val
    have divis : (p : ℤ) ∣ b + x * d - (a + x * c) * y := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp [x, y, hc', hrel]
    obtain ⟨t, ht⟩ := divis
    let B : SL(2, ℤ) := ⟨!![a + x * c, t; (p : ℤ) * c, d - c * y], by
      simp [Matrix.det_fin_two]
      linear_combination hd + c * ht⟩
    have hB : B ∈ Gamma0 (p * N) := by
      rw [Gamma0_mem]
      change (((p : ℤ) * c : ℤ) : ZMod (p * N)) = 0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_mul]
      exact mul_dvd_mul_left _ ((ZMod.intCast_zmod_eq_zero_iff_dvd c N).mp hc)
    refine ⟨_, ⟨B, hB, rfl⟩, ?_⟩
    have ht' := congrArg (fun z : ℤ => (z : ℝ)) ht
    dsimp [x, y, a, b, c, d] at ht'
    push_cast at ht'
    apply GeneralLinearGroup.ext
    intro r s
    simp only [GeneralLinearGroup.coe_mul, matrixD, Matrix.mul_apply, Fin.sum_univ_two]
    have cast (C : SL(2, ℤ)) (u v : Fin 2) :
        (Matrix.SpecialLinearGroup.mapGL ℝ C).val u v = (C u v : ℝ) := rfl
    simp only [cast]
    fin_cases r <;> fin_cases s <;> simp [B, a, c, d, x, y] <;>
      first | ring1 | linear_combination ht'

private lemma invariantLower (f : CuspForm (G (p * N)) 2) (hpN : p ∣ N)
    (γ : GL (Fin 2) ℝ) (hγ : γ ∈ G N) :
    (U p f) ∣[(2 : ℤ)] γ = U p f := by
  obtain ⟨A, hA, rfl⟩ := hγ
  obtain ⟨e, he, h⟩ := permuteLower A hA hpN
  unfold U
  rw [SlashAction.sum_slash]
  apply Finset.sum_bijective e he (by simp)
  intro i _
  obtain ⟨B, hB, hAB⟩ := h i
  rw [← SlashAction.slash_mul, hAB, SlashAction.slash_mul,
    SlashInvariantFormClass.slash_action_eq f B hB]

private def lower [NeZero N] (f : CuspForm (G (p * N)) 2) (hpN : p ∣ N) :
    CuspForm (G N) 2 where
  toFun := U p f
  slash_action_eq' := invariantLower f hpN
  holo' := MDifferentiable.sum (t := (Finset.univ : Finset (Fin p)))
    (fun i _ => (CuspFormClass.holo f).slash 2 (D i))
  zero_at_cusps' := by
    intro c hc
    apply zero f
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc ⊢
    exact hc

private lemma lower_apply [NeZero N] (f : CuspForm (G (p * N)) 2) (hpN : p ∣ N) (τ : ℍ) :
    lower f hpN τ =
      ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) := by
  change U p f τ = _
  unfold U
  rw [Finset.sum_apply]
  simp_rw [slashD]
  rw [← Finset.sum_div, div_eq_inv_mul]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun j => f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))))]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  have him : 0 < (((τ : ℂ) + (i.val : ℂ)) / (p : ℂ)).im := by
    rw [div_eq_mul_inv, Complex.mul_im]
    have hinv_im : ((p : ℂ)⁻¹).im = 0 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_im]
    have hinv_re : ((p : ℂ)⁻¹).re = (p : ℝ)⁻¹ := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
    rw [hinv_im, hinv_re, mul_zero, zero_add, Complex.add_im, Complex.natCast_im, add_zero]
    exact mul_pos τ.im_pos (inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos p)))
  ext
  rw [actD, ofComplex_apply_of_im_pos him]

private lemma sum_double_range_comm {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (F : ℕ → ℂ) :
    ∑ k ∈ Finset.range q, ∑ j ∈ Finset.range p, F (k + q * j) =
      ∑ j ∈ Finset.range p, ∑ k ∈ Finset.range q, F (j + p * k) := by
  have h1 : ∑ k ∈ Finset.range q, ∑ j ∈ Finset.range p, F (k + q * j) =
      ∑ m ∈ Finset.range (q * p), F m := by
    rw [← Finset.sum_product']
    refine Finset.sum_nbij (fun x : ℕ × ℕ => x.1 + q * x.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hx ⊢
      nlinarith
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hx hy
      have hmod : (x.1 + q * x.2) % q = (y.1 + q * y.2) % q := congrArg (· % q) hxy
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hx.1, Nat.mod_eq_of_lt hy.1] at hmod
      have hdiv : (x.1 + q * x.2) / q = (y.1 + q * y.2) / q := congrArg (· / q) hxy
      rw [Nat.add_mul_div_left _ _ hq, Nat.add_mul_div_left _ _ hq,
        Nat.div_eq_of_lt hx.1, Nat.div_eq_of_lt hy.1, zero_add, zero_add] at hdiv
      exact Prod.ext hmod hdiv
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_range] at hm
      refine ⟨(m % q, m / q), ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
        exact ⟨Nat.mod_lt m hq, Nat.div_lt_of_lt_mul (by linarith)⟩
      · exact Nat.mod_add_div m q
  have h2 : ∑ j ∈ Finset.range p, ∑ k ∈ Finset.range q, F (j + p * k) =
      ∑ m ∈ Finset.range (p * q), F m := by
    rw [← Finset.sum_product']
    refine Finset.sum_nbij (fun x : ℕ × ℕ => x.1 + p * x.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hx ⊢
      nlinarith
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hx hy
      have hmod : (x.1 + p * x.2) % p = (y.1 + p * y.2) % p := congrArg (· % p) hxy
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hx.1, Nat.mod_eq_of_lt hy.1] at hmod
      have hdiv : (x.1 + p * x.2) / p = (y.1 + p * y.2) / p := congrArg (· / p) hxy
      rw [Nat.add_mul_div_left _ _ hp, Nat.add_mul_div_left _ _ hp,
        Nat.div_eq_of_lt hx.1, Nat.div_eq_of_lt hy.1, zero_add, zero_add] at hdiv
      exact Prod.ext hmod hdiv
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_range] at hm
      refine ⟨(m % p, m / p), ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
        exact ⟨Nat.mod_lt m hp, Nat.div_lt_of_lt_mul (by linarith)⟩
      · exact Nat.mod_add_div m p
  rw [h1, h2, Nat.mul_comm]

private lemma hecke_comm_U {N p q : ℕ} [NeZero N] (hp : p.Prime) (hq : q.Prime) (hcop : p.Coprime q)
    (f : CuspForm (G N) 2) (μ : ℂ)
    (hf : ∀ τ : ℍ,
      (q : ℂ) * f (ofComplex ((q : ℂ) * (τ : ℂ))) +
        ((q : ℂ)⁻¹) * ∑ k ∈ Finset.range q, f (ofComplex (((τ : ℂ) + (k : ℂ)) / (q : ℂ))) =
        μ * f τ)
    (g : ℍ → ℂ)
    (hg : ∀ τ : ℍ, g τ =
      ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))))
    (τ : ℍ) :
    (q : ℂ) * g (ofComplex ((q : ℂ) * (τ : ℂ))) +
      ((q : ℂ)⁻¹) * ∑ k ∈ Finset.range q, g (ofComplex (((τ : ℂ) + (k : ℂ)) / (q : ℂ))) =
      μ * g τ := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  have hper : Function.Periodic ((f : ℍ → ℂ) ∘ ofComplex) (1 : ℂ) := by
    have h1 : (1 : ℝ) ∈ (G N).strictPeriods := by simp [G]
    simpa using SlashInvariantFormClass.periodic_comp_ofComplex f h1
  have him_qτ : 0 < ((q : ℂ) * (τ : ℂ)).im := by
    rw [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
    exact mul_pos hq_pos τ.im_pos
  have him_div_p : ∀ j : ℕ, 0 < (((τ : ℂ) + (j : ℂ)) / (p : ℂ)).im := fun j => by
    rw [div_eq_mul_inv, Complex.mul_im]
    have hinv_im : ((p : ℂ)⁻¹).im = 0 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_im]
    have hinv_re : ((p : ℂ)⁻¹).re = (p : ℝ)⁻¹ := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
    rw [hinv_im, hinv_re, mul_zero, zero_add, Complex.add_im, Complex.natCast_im, add_zero]
    exact mul_pos τ.im_pos (inv_pos.mpr hp_pos)
  have him_div_q : ∀ k : ℕ, 0 < (((τ : ℂ) + (k : ℂ)) / (q : ℂ)).im := fun k => by
    rw [div_eq_mul_inv, Complex.mul_im]
    have hinv_im : ((q : ℂ)⁻¹).im = 0 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_im]
    have hinv_re : ((q : ℂ)⁻¹).re = (q : ℝ)⁻¹ := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
    rw [hinv_im, hinv_re, mul_zero, zero_add, Complex.add_im, Complex.natCast_im, add_zero]
    exact mul_pos τ.im_pos (inv_pos.mpr hq_pos)
  have hterm1 : (q : ℂ) * g (ofComplex ((q : ℂ) * (τ : ℂ))) =
      ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p,
        (q : ℂ) * f (ofComplex ((q : ℂ) * (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ)) : ℂ))) := by
    rw [hg, ofComplex_apply_of_im_pos him_qτ, mul_left_comm, Finset.mul_sum]
    congr 1
    symm
    refine Finset.sum_nbij (fun j : ℕ => (q * j) % p) ?_ ?_ ?_ ?_
    · intro j _
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ hp.pos))
    · intro j₁ hj₁ j₂ hj₂ hmod
      simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
      have hcongr : q * j₁ ≡ q * j₂ [MOD p] := hmod
      have hj : j₁ ≡ j₂ [MOD p] := Nat.ModEq.cancel_left_of_coprime hcop hcongr
      exact Nat.ModEq.eq_of_lt_of_lt hj hj₁ hj₂
    · intro r hr
      simp only [Finset.mem_coe, Finset.mem_range] at hr
      let : NeZero p := ⟨hp.ne_zero⟩
      have hq_unit : IsUnit (q : ZMod p) :=
        (ZMod.isUnit_iff_coprime q p).mpr hcop.symm
      obtain ⟨u, hu⟩ := hq_unit
      let j : ℕ := ((u⁻¹ : (ZMod p)ˣ).val * (r : ZMod p)).val
      refine ⟨j, Finset.mem_coe.mpr (Finset.mem_range.mpr (ZMod.val_lt _)), ?_⟩
      have hj_zmod : (j : ZMod p) = (u⁻¹ : (ZMod p)ˣ).val * (r : ZMod p) :=
        ZMod.natCast_zmod_val _
      have hprod : ((q * j : ℕ) : ZMod p) = (r : ZMod p) := by
        push_cast
        rw [hj_zmod, ← hu, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
      have hmod : q * j ≡ r [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ _).mp hprod
      rw [Nat.ModEq, Nat.mod_eq_of_lt hr] at hmod
      exact hmod
    · intro j _
      congr 1
      rw [ofComplex_apply_of_im_pos (him_div_p j)]
      have hdiv : q * j = p * (q * j / p) + (q * j) % p := (Nat.div_add_mod (q * j) p).symm
      have harg : (q : ℂ) * (((τ : ℂ) + (j : ℂ)) / (p : ℂ)) =
          ((q : ℂ) * (τ : ℂ) + (((q * j) % p : ℕ) : ℂ)) / (p : ℂ) +
            ((q * j / p : ℕ) : ℂ) * (1 : ℂ) := by
        have hdivC : (q : ℂ) * (j : ℂ) =
            (p : ℂ) * ((q * j / p : ℕ) : ℂ) + (((q * j) % p : ℕ) : ℂ) := by
          exact_mod_cast hdiv
        field_simp [hp0]
        linear_combination hdivC
      rw [harg]
      exact hper.nat_mul (q * j / p) _
  have hterm2 :
      ((q : ℂ)⁻¹) * ∑ k ∈ Finset.range q, g (ofComplex (((τ : ℂ) + (k : ℂ)) / (q : ℂ))) =
      ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p,
        ((q : ℂ)⁻¹) * ∑ k ∈ Finset.range q,
          f (ofComplex (((ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ)) : ℂ) + (k : ℂ)) / (q : ℂ))) := by
    simp_rw [hg]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_assoc, mul_comm ((q : ℂ)⁻¹), mul_assoc]
    congr 2
    have hL : ∑ k ∈ Finset.range q, ∑ j ∈ Finset.range p,
        f (ofComplex (((ofComplex (((τ : ℂ) + (k : ℂ)) / (q : ℂ)) : ℂ) + (j : ℂ)) / (p : ℂ))) =
        ∑ k ∈ Finset.range q, ∑ j ∈ Finset.range p,
          f (ofComplex (((τ : ℂ) + ((k + q * j : ℕ) : ℂ)) / ((p : ℂ) * (q : ℂ)))) := by
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
      rw [ofComplex_apply_of_im_pos (him_div_q k)]
      congr 2
      push_cast
      field_simp [hp0, hq0]
      ring
    have hR : ∑ j ∈ Finset.range p, ∑ k ∈ Finset.range q,
        f (ofComplex (((ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ)) : ℂ) + (k : ℂ)) / (q : ℂ))) =
        ∑ j ∈ Finset.range p, ∑ k ∈ Finset.range q,
          f (ofComplex (((τ : ℂ) + ((j + p * k : ℕ) : ℂ)) / ((p : ℂ) * (q : ℂ)))) := by
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [ofComplex_apply_of_im_pos (him_div_p j)]
      congr 2
      push_cast
      field_simp [hp0, hq0]
      ring
    rw [hL, hR]
    exact sum_double_range_comm hp.pos hq.pos
      (fun m => f (ofComplex (((τ : ℂ) + (m : ℂ)) / ((p : ℂ) * (q : ℂ)))))
  rw [hterm1, hterm2, ← mul_add, ← Finset.sum_add_distrib]
  have hsum_eq : ∑ j ∈ Finset.range p,
      ((q : ℂ) * f (ofComplex ((q : ℂ) * (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ)) : ℂ))) +
        ((q : ℂ)⁻¹) * ∑ k ∈ Finset.range q,
          f (ofComplex (((ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ)) : ℂ) + (k : ℂ)) / (q : ℂ)))) =
      ∑ j ∈ Finset.range p, μ * f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) :=
    Finset.sum_congr rfl fun j _ => hf (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ)))
  rw [hsum_eq, ← Finset.mul_sum, hg τ]
  ring

end

end OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H4_R1_H4_R1_H1

theorem OMA.solution :
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H4_R1_H4_R1.H1 := by
  intro N p hN hp hp2 f
  have hpN : p ∣ N := dvd_trans (dvd_pow_self p (by norm_num)) hp2
  have hM_pos : 0 < N / p := Nat.div_pos (Nat.le_of_dvd hN hpN) hp.pos
  have hpM : p ∣ N / p := by
    obtain ⟨k, hk⟩ := hp2
    refine ⟨k, ?_⟩
    rw [hk, sq, mul_assoc, Nat.mul_div_right _ hp.pos]
  have hN_eq : p * (N / p) = N := Nat.mul_div_cancel' hpN
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : NeZero (N / p) := ⟨hM_pos.ne'⟩
  haveI : NeZero N := ⟨hN.ne'⟩
  let f' : CuspForm (OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H4_R1_H4_R1_H1.G (p * (N / p))) 2 :=
    f.copy f rfl (by rw [hN_eq])
  let g : CuspForm (OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H4_R1_H4_R1_H1.G (N / p)) 2 :=
    OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H4_R1_H4_R1_H1.lower f' hpM
  have hg_eq : ∀ τ : ℍ, g τ =
      ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) := fun τ =>
    OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H4_R1_H4_R1_H1.lower_apply f' hpM τ
  refine ⟨g, hg_eq, fun q hq hqN μ hf_eig τ => ?_⟩
  have hcop : p.Coprime q := by
    refine hp.coprime_iff_not_dvd.mpr ?_
    intro hpq
    exact hqN ((Nat.prime_dvd_prime_iff_eq hp hq).mp hpq ▸ hpN)
  exact OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H4_R1_H4_R1_H1.hecke_comm_U
    hp hq hcop f μ hf_eig g hg_eq τ
