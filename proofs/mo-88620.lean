import OMAStatements.S_mo_88620
import Mathlib
open OMA.S_mo_88620 NormedSpace Filter Asymptotics
open scoped Topology Matrix.Norms.Operator
namespace OMA_Helpers
variable {n : ℕ}
lemma step {X Y : Mat n} (hx : X ∈ su n) (hy : Y ∈ SU n) (h : ℝ) :
    exp (h • X) * Y ∈ SU n := by
  apply (Matrix.specialUnitaryGroup (Fin n) ℂ).mul_mem _ hy
  let Z := h • X
  have hz : Z.conjTranspose = -Z := by simp [Z, hx.1]
  have ht : Z.trace = 0 := by simp [Z, hx.2]
  refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, ?_⟩
  · change exp Z * (exp Z).conjTranspose = 1
    rw [← Matrix.exp_conjTranspose, hz, ← Matrix.exp_add_of_commute _ _ (Commute.refl Z).neg_right, add_neg_cancel, exp_zero]
  have hm : (Complex.I • Z).IsHermitian := by
    show (Complex.I • Z).conjTranspose = _
    simp [hz]
  let U := hm.eigenvectorUnitary
  let v : Fin n → ℂ := -Complex.I • (RCLike.ofReal ∘ hm.eigenvalues : Fin n → ℂ)
  have e : Z = U.val * Matrix.diagonal v * star U.val := by
    have hh := congrArg (fun M : Mat n => -Complex.I • M) hm.spectral_theorem
    simp only [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul,
      Unitary.conjStarAlgAut_apply] at hh
    unfold v
    rw [Matrix.diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]
    exact hh
  rw [e, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, Matrix.trace_diagonal] at ht
  have hu : IsUnit U.val := ⟨⟨_, star U.val, Unitary.coe_mul_star_self U, Unitary.coe_star_mul_self U⟩, rfl⟩
  change (exp Z).det = 1
  rw [e, show star U.val = U.val⁻¹ from (Matrix.inv_eq_left_inv (Unitary.coe_star_mul_self U)).symm,
    Matrix.exp_conj _ _ hu, Matrix.exp_diagonal, Matrix.det_mul,
    Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, Matrix.mul_nonsing_inv _ (hu.map Matrix.detMonoidHom),
    Matrix.det_one, one_mul, Matrix.det_diagonal, Pi.exp_def]
  simpa [Complex.exp_eq_exp_ℂ] using (Complex.exp_sum Finset.univ v).symm.trans (by simp [ht])

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma tay {f : ℝ → E} {k : ℕ} (hf : ContDiff ℝ (↑(k+1 : ℕ)) f) :
    (fun h => f h - taylorWithinEval f k Set.univ 0 h) =O[𝓝 0] fun h => h^(k+1) := by
  have a := (taylor_isLittleO_univ (n := k+1) (x₀ := 0) hf).isBigO
  simp only [taylorWithinEval_succ f k, sub_zero, mul_smul] at a
  have b := (isBigO_refl (fun h : ℝ => h^(k+1)) (𝓝 0)).smul
    (isBigO_const_const (iteratedDerivWithin (k+1) f Set.univ 0) (one_ne_zero : (1:ℝ) ≠ 0) (𝓝 0))
  simp only [smul_eq_mul, mul_one] at b
  exact (a.add ((IsBigO.const_smul_self (((k : ℝ)+1)*k.factorial)⁻¹).trans b)).congr_left (by intro h; abel)
lemma t2 {f : ℝ → E} (hf : ContDiff ℝ 2 f) :
    (fun h => f h - (f 0 + h • deriv f 0)) =O[𝓝 0] fun h => h^2 := by
  simpa [taylorWithinEval_succ, iteratedDerivWithin_univ] using
    tay (k := 1) hf
lemma t3 {f : ℝ → E} (hf : ContDiff ℝ 3 f) :
    (fun h => f h - (f 0 + h • deriv f 0 + ((2:ℝ)⁻¹ * h^2) • deriv (deriv f) 0)) =O[𝓝 0]
      fun h => h^3 := by
  have a := tay (k := 2) hf
  norm_num [taylorWithinEval_succ, iteratedDerivWithin_univ,
    iteratedDeriv_succ] at a
  simpa only [one_div] using a
variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
lemma exp3 {B : ℝ → R} (hb : ContDiff ℝ 2 B) :
    (fun h => exp (h • B h) - (1 + h • B 0 + h^2 • deriv B 0 +
      ((2:ℝ)⁻¹ * h^2) • (B 0)^2)) =O[𝓝 0] fun h => h^3 := by
  have x : (fun h : ℝ => h • B h) =O[𝓝 0] fun h => h := by
    simpa using (isBigO_refl (fun h : ℝ => h) (𝓝 0)).smul
      ((hb.continuous.tendsto 0).isBigO_one ℝ)
  have ex := ((exp_hasFPowerSeriesAt_zero (𝕂 := ℝ) (𝔸 := R)).isBigO_sub_partialSum_pow 3).comp_tendsto
    (x.trans_tendsto tendsto_id)
  have a := (isBigO_refl (fun h : ℝ => h) (𝓝 0)).smul (t2 hb)
  have b := tay (k := 0) (f := fun h => (B h)^2) ((hb.pow 2).of_le (by norm_num))
  simp at b
  have d := (isBigO_refl (fun h : ℝ => h^2) (𝓝 0)).smul b
  simp only [Function.comp_def, zero_add, FormalMultilinearSeries.partialSum, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, expSeries_apply_eq] at ex
  norm_num [Nat.factorial, smul_pow, ← smul_assoc] at ex
  have e := ex.trans (x.norm_left.pow 3)
  have g := (IsBigO.const_smul_self (2:ℝ)⁻¹).trans d
  simp only [smul_eq_mul, ← pow_succ, ← pow_succ'] at a g
  refine ((e.add a).add g).congr_left ?_
  intro h
  simp only [smul_sub, smul_add, smul_smul]
  module
omit [CompleteSpace R] in
lemma regular {A : ℝ × R → R} {Y : ℝ → R} (ha : ContDiff ℝ 2 A)
    (hy : ∀ t, HasDerivAt Y (A (t, Y t) * Y t) t) : ContDiff ℝ 3 Y := by
  have hd : Differentiable ℝ Y := fun t => (hy t).differentiableAt
  have aux (k : ℕ) (hk : k ≤ 2) (h : ContDiff ℝ k Y) : ContDiff ℝ (↑k+1) Y := by
    refine contDiff_succ_iff_deriv.mpr ⟨hd, by simp, ?_⟩
    rw [show deriv Y = fun t => A (t, Y t) * Y t from funext fun t => (hy t).deriv]
    exact ((ha.of_le (by exact_mod_cast hk)).comp (contDiff_id.prodMk h)).mul h
  exact aux 2 le_rfl (aux 1 (by decide) (aux 0 (by decide) (by simpa using hd.continuous)))

lemma errors {A : ℝ × R → R} {Y : ℝ → R} (ha : ContDiff ℝ 2 A)
    (hy : ∀ t, HasDerivAt Y (A (t, Y t) * Y t) t) (t : ℝ) :
    let L := fun h : ℝ => exp (h • A (t, Y t)) * Y t
    let B := fun h : ℝ => A (t + h/2, L (h/2))
    ((fun h => Y (t+h) - L h) =O[𝓝 0] fun h => h^2) ∧
    ((fun h => Y (t+h) - exp (h • B h) * Y t) =O[𝓝 0] fun h => h^3) := by
  intro L B
  let K := A (t, Y t)
  let F := fun h => Y (t+h)
  have cf : ContDiff ℝ 3 F := (regular ha hy).comp (contDiff_const.add contDiff_id)
  have df (h : ℝ) : HasDerivAt F (A (t+h, F h) * F h) h := by
    simpa [F, Function.comp_def] using! (hy (t+h)).scomp h ((hasDerivAt_id' h).const_add t)
  have dl (h : ℝ) : HasDerivAt L (K * L h) h := by
    have d := (hasDerivAt_exp_smul_const K h).mul_const (Y t)
    rw [(Commute.refl K).smul_left h |>.exp_left |>.eq, mul_assoc] at d
    exact d
  have cl : ContDiff ℝ 3 L := regular (A := fun _ => K) contDiff_const dl
  have l0 : L 0 = Y t := by simp [L]
  have f0 : F 0 = Y t := by simp [F]
  have d0 : HasDerivAt F (K * Y t) 0 := by simpa [f0, K] using df 0
  have e0 : HasDerivAt L (K * Y t) 0 := by simpa [l0] using dl 0
  constructor
  · have a := t2 (cf.of_le (by norm_num))
    have b := t2 (cl.of_le (by norm_num))
    rw [f0, d0.deriv] at a
    rw [l0, e0.deriv] at b
    simpa only [sub_sub_sub_cancel_right] using a.sub b
  have cb : ContDiff ℝ 2 B := by
    have r : ContDiff ℝ 2 (fun h : ℝ => h/2) := contDiff_id.div_const _
    exact ha.comp ((contDiff_const.add r).prodMk ((cl.of_le (by norm_num)).comp r))
  let D := fderiv ℝ A (t,Y t) (1,K * Y t)
  have da := (ha.differentiable (by norm_num) (t,Y t)).hasFDerivAt
  have dw : HasDerivAt (fun h => A (t+h,F h)) D 0 := by
    have p := ((hasDerivAt_id' (0:ℝ)).const_add t).prodMk d0
    exact (show HasFDerivAt A (fderiv ℝ A (t,Y t)) (t+0,F 0) by simpa [f0] using da).comp_hasDerivAt 0 p
  have db : HasDerivAt B ((2:ℝ)⁻¹ • D) 0 := by
    have p := ((hasDerivAt_id' (0:ℝ)).const_add t).prodMk e0
    have w := (show HasFDerivAt A (fderiv ℝ A (t,Y t)) (t+0,L 0) by simpa [l0] using da).comp_hasDerivAt 0 p
    have u : HasDerivAt (fun h => A (t+h,L h)) D (0/2) := by rw [zero_div]; exact w
    simpa [one_div] using! u.scomp 0 ((hasDerivAt_id' (0:ℝ)).div_const 2)
  have dd : deriv (deriv F) 0 = D * Y t + K * (K * Y t) := by
    rw [show deriv F = fun h => A (t+h,F h) * F h from funext fun h => (df h).deriv]
    simpa [f0, K] using! (dw.mul d0).deriv
  have a := t3 cf
  rw [dd, d0.deriv, f0] at a
  have b := (exp3 cb).mul (isBigO_const_const (Y t) (one_ne_zero : (1:ℝ) ≠ 0) (𝓝 0))
  rw [db.deriv, show B 0 = K by simp [B,l0,K]] at b
  simp only [mul_one] at b
  refine (a.sub b).congr_left ?_
  intro h
  simp only [sub_mul, add_mul, smul_mul_assoc, one_mul, pow_two K, mul_assoc, smul_add, smul_smul]
  module
end OMA_Helpers
open OMA_Helpers
theorem OMA.solution : type_of% @OMA.S_mo_88620.main := by
  intro n A Y t ha hs hy h0
  constructor
  · intro h
    have a := hs t _ h0
    exact ⟨step a h0 h, step a h0 (h/2),
      step (hs _ (half A t (Y t) h) (step a h0 (h/2))) h0 h⟩
  have ⟨a,b⟩ := errors (Y := Y) ha hy t
  obtain ⟨c,hc⟩ := a.bound
  obtain ⟨d,hd⟩ := b.bound
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff.mp (hc.and hd)
  refine ⟨max c d, r/2, by positivity, ?_, ?_⟩
  · intro h hp hl
    have ⟨u,v⟩ := he (y := h) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hp]; linarith)
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ h^2)] at u
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ h^3)] at v
    have w : ‖Y (t+h) - high A t (Y t) h‖ ≤ max c d * h^3 :=
      v.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    refine ⟨u.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)), w,
      (abs_norm_sub_norm_le _ _).trans ?_⟩
    rw [sub_sub_sub_cancel_right, norm_sub_rev]
    exact w
  · intro tol H ht _
    have p : Tendsto (fun j : ℕ => H / 2^j) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    have u := a.trans_tendsto (by simpa using (tendsto_id (α := ℝ) (x := 𝓝 0)).pow 2)
    have v := b.trans_tendsto (by simpa using (tendsto_id (α := ℝ) (x := 𝓝 0)).pow 3)
    have w := (u.sub v).norm
    simp only [sub_sub_sub_cancel_left, sub_zero, norm_zero] at w
    have z := u.norm
    rw [norm_zero] at z
    exact (((w.comp p).eventually (ge_mem_nhds ht)).and
      ((z.comp p).eventually (ge_mem_nhds ht))).exists
