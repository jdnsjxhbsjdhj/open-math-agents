import OMAStatements.S_mo_279195

open OMA.S_mo_279195
open Matrix Filter Set
open scoped ComplexOrder MatrixOrder

private theorem sigma_congr (r : ℕ) (H K g : Matrix (Fin r) (Fin r) ℂ)
    (_hH : IsUnit H.det) (_hK : IsUnit K.det) (hg : IsUnit g.det) :
    donSigma r (g.conjTranspose * H * g) (g.conjTranspose * K * g) =
      donSigma r H K := by
  have hs : IsUnit g.conjTranspose.det := by
    rw [Matrix.det_conjTranspose]
    exact isUnit_star.mpr hg
  have tr (A B : Matrix (Fin r) (Fin r) ℂ) :
      ((g.conjTranspose * A * g)⁻¹ * (g.conjTranspose * B * g)).trace =
        (A⁻¹ * B).trace := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev]
    calc
      _ = (g⁻¹ * (A⁻¹ * B) * g).trace := by
        simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hs]
      _ = _ := by
        rw [Matrix.trace_mul_comm (g⁻¹ * (A⁻¹ * B)), ← mul_assoc,
          Matrix.mul_nonsing_inv _ hg, one_mul]
  simp only [donSigma, tr H K, tr K H]

private theorem diagonal_result (r : ℕ) (h k : Fin r → ℝ)
    (hh : ∀ i, 0 < h i) (hk : ∀ i, 0 < k i) :
    let H : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal fun i => (h i : ℂ)
    let K : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal fun i => (k i : ℂ)
    0 ≤ donSigma r H K ∧ (donSigma r H K = 0 ↔ h = k) := by
  have invDiag (a : Fin r → ℝ) (ha : ∀ i, 0 < a i) :
      (diagonal (fun i => (a i : ℂ)))⁻¹ = diagonal (fun i => (↑(a i) : ℂ)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (by exact_mod_cast (ha i).ne')
  simp only [donSigma, invDiag h hh, invDiag k hk, Matrix.diagonal_mul_diagonal,
    Matrix.trace_diagonal, Complex.re_sum, ← Complex.ofReal_inv,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  let d (i : Fin r) := (h i - k i)^2 / (h i * k i)
  have hd (i : Fin r) : 0 ≤ d i := div_nonneg (sq_nonneg _) (mul_pos (hh i) (hk i)).le
  have he : (∑ i, (h i)⁻¹ * k i) + (∑ i, (k i)⁻¹ * h i) - 2 * (r : ℝ) =
      ∑ i, d i := by
    rw [← Finset.sum_add_distrib, show (r : ℝ) = ∑ _i : Fin r, (1 : ℝ) by simp,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [d]
    field_simp [(hh i).ne', (hk i).ne']
    <;> ring
  rw [he]
  refine ⟨Finset.sum_nonneg fun i _ => hd i, ?_⟩
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => hd i]
  constructor
  · intro hz
    funext i
    have hi := hz i (Finset.mem_univ i)
    dsimp [d] at hi
    have hd' : h i * k i ≠ 0 := (mul_pos (hh i) (hk i)).ne'
    rw [div_eq_zero_iff] at hi
    rcases hi with hi | hi
    · nlinarith
    · exact (hd' hi).elim
  · rintro rfl i _
    simp [d]

private theorem decay (σ : ℝ → ℝ) (c : ℝ) (hc : 0 < c)
    (hf : ∀ t : ℝ, 0 ≤ t → DifferentiableAt ℝ σ t ∧ deriv σ t ≤ -c * σ t) :
    (∀ t : ℝ, 0 ≤ t → σ t ≤ σ 0 * Real.exp (-c * t)) ∧
    ((∀ t : ℝ, 0 ≤ t → 0 ≤ σ t) → Tendsto σ atTop (nhds 0)) := by
  let f (t : ℝ) := σ t * Real.exp (c * t)
  have hder (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt f (deriv σ t * Real.exp (c*t) + σ t * (Real.exp (c*t) * c)) t := by
    simpa only [f, id_eq, mul_one] using (hf t ht).1.hasDerivAt.fun_mul
      (((hasDerivAt_id t).const_mul c).exp)
  have hm : AntitoneOn f (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact fun t ht => (hder t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hder t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : 0 ≤ t := interior_subset ht
      rw [(hder t ht').deriv]
      calc
        _ = (deriv σ t + c * σ t) * Real.exp (c*t) := by ring
        _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith [(hf t ht').2])
          (Real.exp_pos _).le
  have hb (t : ℝ) (ht : 0 ≤ t) : σ t ≤ σ 0 * Real.exp (-c * t) := by
    have hh : σ t * Real.exp (c*t) ≤ σ 0 := by
      simpa [f] using hm (mem_Ici.mpr (le_refl (0 : ℝ))) (mem_Ici.mpr ht) ht
    rw [show -c*t = -(c*t) by ring, Real.exp_neg, ← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.exp_pos _)).2 hh
  refine ⟨hb, fun hn => ?_⟩
  have he : Tendsto (fun t : ℝ => Real.exp (-c*t)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hc))
  have hupper : Tendsto (fun t : ℝ => σ 0 * Real.exp (-c*t)) atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := σ 0)).mul he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using hn t ht
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using hb t ht

private theorem toPosDef {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : isPD2 A) :
    A.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos hA.1 fun v hv => Complex.pos_iff.mpr ⟨hA.2 v hv, ?_⟩
  have hs : star (dotProduct (star v) (A.mulVec v)) = dotProduct (star v) (A.mulVec v) := by
    rw [← Matrix.star_dotProduct, Matrix.star_mulVec, hA.1, Matrix.dotProduct_mulVec]
  change (0 : ℝ) = _
  have hi := congrArg Complex.im hs
  change -(dotProduct (star v) (A.mulVec v)).im = _ at hi
  linarith

private theorem pd_result (H K : Matrix (Fin 2) (Fin 2) ℂ) (hH : isPD2 H) (hK : isPD2 K) :
    0 ≤ donSigma 2 H K ∧ (donSigma 2 H K = 0 ↔ H = K) := by
  let S := CFC.sqrt H
  let g := S⁻¹
  have hS : S * S = H := by
    simpa only [pow_two] using CFC.sq_sqrt H (toPosDef hH).posSemidef.nonneg
  have hSu : IsUnit S := isUnit_mul_self_iff.mp (hS.symm ▸ (toPosDef hH).isUnit)
  have hgu : IsUnit g := Matrix.isUnit_nonsing_inv_iff.mpr hSu
  have hgh : g.IsHermitian := ((CFC.sqrt_nonneg H).posSemidef.isHermitian).inv
  have hnorm : g.conjTranspose * H * g = 1 := by
    rw [hgh.eq, ← hS, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul S
      ((Matrix.isUnit_iff_isUnit_det S).mp hSu), one_mul,
      Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hSu)]
  let L := g.conjTranspose * K * g
  have hL : L.PosDef := (toPosDef hK).conjTranspose_mul_mul_same
    (Matrix.mulVec_injective_of_isUnit hgu)
  let u := hL.isHermitian.eigenvectorUnitary
  let U : Matrix (Fin 2) (Fin 2) ℂ := u
  have hdiag : U.conjTranspose * L * U =
      diagonal (fun i => (hL.isHermitian.eigenvalues i : ℂ)) := by
    have hh := hL.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at hh
    exact hh
  have hU1 : U.conjTranspose * 1 * U = 1 := by
    simpa only [U, mul_one, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self u
  have hfirst := sigma_congr 2 H K g ((Matrix.isUnit_iff_isUnit_det H).mp (toPosDef hH).isUnit)
    ((Matrix.isUnit_iff_isUnit_det K).mp (toPosDef hK).isUnit)
    ((Matrix.isUnit_iff_isUnit_det g).mp hgu)
  rw [hnorm] at hfirst
  change donSigma 2 1 L = _ at hfirst
  have hsecond := sigma_congr 2 1 L U (by simp) ((Matrix.isUnit_iff_isUnit_det L).mp hL.isUnit)
    ((Matrix.isUnit_iff_isUnit_det U).mp (Unitary.isUnit_coe (U := u)))
  rw [hU1, hdiag] at hsecond
  have hd := diagonal_result 2 (fun _ => 1) hL.isHermitian.eigenvalues
    (fun _ => zero_lt_one) hL.eigenvalues_pos
  simp only [Complex.ofReal_one, Matrix.diagonal_one, hsecond, hfirst] at hd
  refine ⟨hd.1, hd.2.trans ⟨fun he => ?_, fun he => ?_⟩⟩
  · have hu : IsUnit U := Unitary.isUnit_coe (U := u)
    have he' : U.conjTranspose * 1 * U = U.conjTranspose * L * U := by
      rw [hU1, hdiag, ← he]
      simp
    have hu' : IsUnit U.conjTranspose := isUnit_star.mpr hu
    have hg' : IsUnit g.conjTranspose := isUnit_star.mpr hgu
    have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) = L :=
      hu'.mul_left_cancel (hu.mul_right_cancel he')
    have h2 : g.conjTranspose * H * g = g.conjTranspose * K * g := hnorm.trans h1
    exact hg'.mul_left_cancel (hgu.mul_right_cancel h2)
  · have hz : donSigma 2 H K = 0 := by
      rw [← he]
      unfold donSigma
      rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det H).mp (toPosDef hH).isUnit)]
      norm_num [Matrix.trace_one]
    exact hd.2.mp hz

theorem OMA.solution : type_of% @OMA.S_mo_279195.main := by
  refine ⟨?_, diagonal_result, ?_, decay⟩
  · intro r H K g hH hK hg
    exact ⟨by unfold donSigma; ring, sigma_congr r H K g hH hK hg⟩
  · exact pd_result
