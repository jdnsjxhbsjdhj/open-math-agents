import OMAStatements.S_mo_413423

open OMA.S_mo_413423
open Polynomial

namespace OMA.P413423

/-! ### The two shifts -/

theorem two_pos' : 0 < (2 : ENNReal).toReal := by norm_num

theorem sq_summable (u : Seq) : Summable fun n => ‖u n‖ ^ (2 : ENNReal).toReal :=
  (memℓp_gen_iff two_pos').1 (lp.memℓp u)

theorem back_mem (u : Seq) : Memℓp (fun n => u (n + 1)) (2 : ENNReal) :=
  (memℓp_gen_iff two_pos').2 ((sq_summable u).comp_injective (add_left_injective 1))

/-- The function shifted by one place to the right. -/
def fw (u : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => u n

theorem fw_mem (u : Seq) : Memℓp (fw u) (2 : ENNReal) := by
  refine (memℓp_gen_iff two_pos').2 ?_
  rw [← summable_nat_add_iff 1]
  exact sq_summable u

noncomputable def B : Seq →L[ℂ] Seq :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨fun n => u (n + 1), back_mem u⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 (fun u => by
        rw [one_mul]
        refine lp.norm_le_of_tsum_le two_pos' (norm_nonneg u) ?_
        rw [lp.norm_rpow_eq_tsum two_pos' u, (sq_summable u).tsum_eq_zero_add]
        exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _))

noncomputable def F : Seq →L[ℂ] Seq :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨fw u, fw_mem u⟩
      map_add' := fun u v => by
        ext n
        cases n with
        | zero => exact (add_zero (0 : ℂ)).symm
        | succ n => rfl
      map_smul' := fun c u => by
        ext n
        cases n with
        | zero => exact (mul_zero c).symm
        | succ n => rfl } 1 (fun u => by
        rw [one_mul]
        refine lp.norm_le_of_tsum_le two_pos' (norm_nonneg u) ?_
        rw [lp.norm_rpow_eq_tsum two_pos' u]
        have h := ((memℓp_gen_iff two_pos').1 (fw_mem u)).tsum_eq_zero_add
        refine le_of_eq (h.trans ?_)
        show ‖(0 : ℂ)‖ ^ (2 : ENNReal).toReal + _ = _
        rw [norm_zero, Real.zero_rpow two_pos'.ne', zero_add]
        rfl)

theorem B_apply (u : Seq) (n : ℕ) : B u n = u (n + 1) := rfl
theorem F_zero (u : Seq) : F u 0 = 0 := rfl
theorem F_succ (u : Seq) (n : ℕ) : F u (n + 1) = u n := rfl

theorem B_norm : ‖B‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
theorem F_norm : ‖F‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem BF : B * F = 1 := by
  ext u n
  rfl

theorem B_pow (m : ℕ) : ∀ (u : Seq) (n : ℕ), (B ^ m) u n = u (n + m) := by
  induction m with
  | zero => intro u n; rfl
  | succ m ih =>
    intro u n
    rw [pow_succ]
    show (B ^ m) (B u) n = _
    rw [ih, B_apply]
    rfl

theorem F_pow (m : ℕ) : ∀ (u : Seq) (n : ℕ), (F ^ m) u n = if n < m then 0 else u (n - m) := by
  induction m with
  | zero => intro u n; rfl
  | succ m ih =>
    intro u n
    rw [pow_succ']
    show F ((F ^ m) u) n = _
    cases n with
    | zero => rw [F_zero, if_pos (Nat.succ_pos m)]
    | succ n =>
      rw [F_succ, ih]
      refine if_congr (by omega) rfl ?_
      rw [Nat.add_sub_add_right]

/-! ### The operator with symbol a power, and perturbation by units -/

/-- The first `m` entries. -/
noncomputable def ev (m : ℕ) : Seq →ₗ[ℂ] (Fin m → ℂ) where
  toFun u i := u i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem ev_surj (m : ℕ) : Function.Surjective (ev m) := by
  intro c
  have hmem : Memℓp (fun n : ℕ => if h : n < m then c ⟨n, h⟩ else 0) (2 : ENNReal) := by
    refine (memℓp_gen_iff two_pos').2 ?_
    refine summable_of_ne_finset_zero (s := Finset.range m) fun n hn => ?_
    rw [Finset.mem_range] at hn
    rw [dif_neg hn, norm_zero, Real.zero_rpow two_pos'.ne']
  refine ⟨⟨_, hmem⟩, ?_⟩
  funext i
  show (if h : (i : ℕ) < m then c ⟨i, h⟩ else 0) = c i
  rw [dif_pos i.2]

theorem ev_zero (m : ℕ) (u : Seq) : ev m u = 0 ↔ ∃ v, (F ^ m) v = u := by
  constructor
  · intro h
    refine ⟨(B ^ m) u, ?_⟩
    ext n
    rw [F_pow]
    split_ifs with hn
    · exact (congrFun h ⟨n, hn⟩).symm
    · rw [B_pow, Nat.sub_add_cancel (not_lt.1 hn)]
  · rintro ⟨v, rfl⟩
    funext i
    show (F ^ m) v i = 0
    rw [F_pow, if_pos i.2]

theorem F_inj (m : ℕ) (u : Seq) (h : (F ^ m) u = 0) : u = 0 := by
  ext n
  have h1 : (F ^ m) u (n + m) = 0 := by rw [h]; rfl
  rw [F_pow, if_neg (by omega), Nat.add_sub_cancel] at h1
  exact h1

theorem unit_inv {W : Seq →L[ℂ] Seq} (hW : IsUnit W) : ∃ V : Seq →L[ℂ] Seq, (∀ x, W (V x) = x) ∧ ∀ x, V (W x) = x := by
  obtain ⟨U, rfl⟩ := hW
  refine ⟨((U⁻¹ : (Seq →L[ℂ] Seq)ˣ) : Seq →L[ℂ] Seq), fun x => ?_, fun x => ?_⟩
  · exact DFunLike.congr_fun U.mul_inv x
  · exact DFunLike.congr_fun U.inv_mul x

/-- The dimensions of the kernel and the cokernel. -/
def Dims (T : Seq →L[ℂ] Seq) (p q : ℕ) : Prop :=
  FiniteDimensional ℂ (LinearMap.ker (T : Seq →ₗ[ℂ] Seq)) ∧
  FiniteDimensional ℂ (Seq ⧸ LinearMap.range (T : Seq →ₗ[ℂ] Seq)) ∧
  Module.finrank ℂ (LinearMap.ker (T : Seq →ₗ[ℂ] Seq)) = p ∧
  Module.finrank ℂ (Seq ⧸ LinearMap.range (T : Seq →ₗ[ℂ] Seq)) = q

theorem dims_neg (T W : Seq →L[ℂ] Seq) (hW : IsUnit W) (m : ℕ) (h : T = W * F ^ m) : Dims T 0 m := by
  obtain ⟨V, hWV, hVW⟩ := unit_inv hW
  have hT : ∀ x, T x = W ((F ^ m) x) := fun x => by rw [h]; rfl
  have hker : LinearMap.ker (T : Seq →ₗ[ℂ] Seq) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have h1 : W ((F ^ m) x) = 0 := (hT x).symm.trans hx
    have h2 := hVW ((F ^ m) x)
    rw [h1, map_zero] at h2
    exact F_inj m x h2.symm
  let e : Seq →ₗ[ℂ] (Fin m → ℂ) := (ev m).comp (V : Seq →ₗ[ℂ] Seq)
  have he : Function.Surjective e := by
    intro c
    obtain ⟨u, hu⟩ := ev_surj m c
    refine ⟨W u, ?_⟩
    show ev m (V (W u)) = c
    rw [hVW, hu]
  have hran : LinearMap.range (T : Seq →ₗ[ℂ] Seq) = LinearMap.ker e := by
    ext x
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    show (∃ y, T y = x) ↔ ev m (V x) = 0
    rw [ev_zero]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y, by rw [hT, hVW]⟩
    · rintro ⟨y, hy⟩
      exact ⟨y, by rw [hT, hy, hWV]⟩
  have E : (Seq ⧸ LinearMap.range (T : Seq →ₗ[ℂ] Seq)) ≃ₗ[ℂ] (Fin m → ℂ) :=
    (Submodule.quotEquivOfEq _ _ hran).trans (e.quotKerEquivOfSurjective he)
  refine ⟨?_, Module.Finite.equiv E.symm, ?_, ?_⟩
  · rw [hker]; infer_instance
  · rw [hker, finrank_bot]
  · rw [E.finrank_eq, Module.finrank_fin_fun]

theorem dims_pos (T W : Seq →L[ℂ] Seq) (hW : IsUnit W) (m : ℕ) (h : T * F ^ m = W) : Dims T m 0 := by
  obtain ⟨V, hWV, hVW⟩ := unit_inv hW
  have hT : ∀ x, T ((F ^ m) x) = W x := fun x => by rw [← h]; rfl
  have hran : LinearMap.range (T : Seq →ₗ[ℂ] Seq) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro x
    exact ⟨(F ^ m) (V x), (hT _).trans (hWV x)⟩
  let e : LinearMap.ker (T : Seq →ₗ[ℂ] Seq) →ₗ[ℂ] (Fin m → ℂ) := (ev m).comp (Submodule.subtype _)
  have he : Function.Bijective e := by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      rintro ⟨x, hx⟩ hx0
      have hx1 : T x = 0 := hx
      obtain ⟨y, rfl⟩ := (ev_zero m x).1 hx0
      rw [hT] at hx1
      have h2 := hVW y
      rw [hx1, map_zero] at h2
      refine Subtype.ext ?_
      show (F ^ m) y = 0
      rw [← h2, map_zero]
    · intro c
      obtain ⟨x, hx⟩ := ev_surj m c
      refine ⟨⟨x - (F ^ m) (V (T x)), ?_⟩, ?_⟩
      · rw [LinearMap.mem_ker]
        show T (x - (F ^ m) (V (T x))) = 0
        rw [map_sub, hT, hWV, sub_self]
      · show ev m (x - (F ^ m) (V (T x))) = c
        rw [map_sub, hx, (ev_zero m _).2 ⟨_, rfl⟩, sub_zero]
  let E := LinearEquiv.ofBijective e he
  have hsub : Subsingleton (Seq ⧸ LinearMap.range (T : Seq →ₗ[ℂ] Seq)) := by
    rw [hran]; infer_instance
  refine ⟨Module.Finite.equiv E.symm, inferInstance, ?_, Module.finrank_zero_of_subsingleton⟩
  rw [E.finrank_eq, Module.finrank_fin_fun]

/-! ### Factorization of the symbol -/

/-- The polynomial with the given roots. -/
noncomputable def pol (S : Multiset ℂ) : ℂ[X] := (S.map fun l => X - C l).prod

theorem pol_cons (l : ℂ) (S : Multiset ℂ) : pol (l ::ₘ S) = (X - C l) * pol S := by
  unfold pol
  rw [Multiset.map_cons, Multiset.prod_cons]

theorem aeval_lin (l : ℂ) : aeval B (X - C l) = B - l • (1 : Seq →L[ℂ] Seq) := by
  rw [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]

theorem outer (S : Multiset ℂ) (hS : ∀ l ∈ S, 1 < ‖l‖) : IsUnit (aeval B (pol S)) := by
  induction S using Multiset.induction_on with
  | empty =>
    unfold pol
    rw [Multiset.map_zero, Multiset.prod_zero, map_one]
    exact isUnit_one
  | cons l S ih =>
    rw [pol_cons, map_mul, aeval_lin]
    refine IsUnit.mul ?_ (ih fun x hx => hS x (Multiset.mem_cons_of_mem hx))
    have hl := hS l (Multiset.mem_cons_self l S)
    have hl0 : l ≠ 0 := by rintro rfl; rw [norm_zero] at hl; linarith
    have h1 : IsUnit (1 - l⁻¹ • B) := by
      refine isUnit_one_sub_of_norm_lt_one ?_
      calc ‖l⁻¹ • B‖ ≤ ‖l⁻¹‖ * ‖B‖ := ContinuousLinearMap.opNorm_smul_le _ _
        _ ≤ ‖l⁻¹‖ * 1 := mul_le_mul_of_nonneg_left B_norm (norm_nonneg _)
        _ < 1 := by rw [mul_one, norm_inv]; exact inv_lt_one_of_one_lt₀ hl
    have h2 : B - l • (1 : Seq →L[ℂ] Seq) = algebraMap ℂ (Seq →L[ℂ] Seq) (-l) * (1 - l⁻¹ • B) := by
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_sub, smul_smul, neg_mul, mul_inv_cancel₀ hl0,
        neg_smul, neg_smul, one_smul]
      abel
    rw [h2]
    exact ((IsUnit.mk0 _ (neg_ne_zero.2 hl0)).map (algebraMap ℂ (Seq →L[ℂ] Seq))).mul h1

theorem inner (S : Multiset ℂ) (hS : ∀ l ∈ S, ‖l‖ < 1) :
    ∃ U : Seq →L[ℂ] Seq, IsUnit U ∧ Commute U F ∧ aeval B (pol S) * F ^ S.card = U := by
  induction S using Multiset.induction_on with
  | empty =>
    refine ⟨1, isUnit_one, Commute.one_left _, ?_⟩
    unfold pol
    rw [Multiset.map_zero, Multiset.prod_zero, map_one, Multiset.card_zero, pow_zero, mul_one]
  | cons l S ih =>
    obtain ⟨U, hU, hc, hUe⟩ := ih fun x hx => hS x (Multiset.mem_cons_of_mem hx)
    have hl := hS l (Multiset.mem_cons_self l S)
    have h1 : IsUnit (1 - l • F) := by
      refine isUnit_one_sub_of_norm_lt_one ?_
      calc ‖l • F‖ ≤ ‖l‖ * ‖F‖ := ContinuousLinearMap.opNorm_smul_le _ _
        _ ≤ ‖l‖ * 1 := mul_le_mul_of_nonneg_left F_norm (norm_nonneg _)
        _ < 1 := by rw [mul_one]; exact hl
    have hc1 : Commute (1 - l • F) F :=
      (Commute.one_left F).sub_left ((Commute.refl F).smul_left l)
    refine ⟨(1 - l • F) * U, h1.mul hU, hc1.mul_left hc, ?_⟩
    have h2 : (B - l • (1 : Seq →L[ℂ] Seq)) * F = 1 - l • F := by
      rw [sub_mul, BF, smul_mul_assoc, one_mul]
    rw [pol_cons, map_mul, aeval_lin, Multiset.card_cons, pow_succ, mul_assoc, ← mul_assoc (aeval B (pol S)), hUe,
      hc.eq, ← mul_assoc, h2]

/-! ### The winding number -/

theorem integral_roots (S : Multiset ℂ) (hS : ∀ l ∈ S, ‖l‖ ≠ 1) :
    CircleIntegrable (fun z => (S.map fun l => 1 / (z - l)).sum) 0 1 ∧
    (∮ z in C(0, 1), (S.map fun l => 1 / (z - l)).sum) =
      2 * Real.pi * Complex.I * ((S.filter fun l => ‖l‖ < 1).card : ℂ) := by
  classical
  induction S using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.sum_zero, Multiset.filter_zero, Multiset.card_zero, Nat.cast_zero, mul_zero]
    refine ⟨continuousOn_const.circleIntegrable zero_le_one, ?_⟩
    simp [circleIntegral]
  | cons l S ih =>
    obtain ⟨i1, i2⟩ := ih fun x hx => hS x (Multiset.mem_cons_of_mem hx)
    have hl := hS l (Multiset.mem_cons_self l S)
    have hi : CircleIntegrable (fun z => 1 / (z - l)) 0 1 := by
      refine ContinuousOn.circleIntegrable zero_le_one ?_
      refine continuousOn_const.div (continuousOn_id.sub continuousOn_const) fun z hz h0 => ?_
      rw [mem_sphere_zero_iff_norm] at hz
      rw [sub_eq_zero.1 h0] at hz
      exact hl hz
    simp only [Multiset.map_cons, Multiset.sum_cons]
    refine ⟨hi.add i1, ?_⟩
    rw [circleIntegral.integral_add hi i1, i2]
    by_cases h1 : ‖l‖ < 1
    · rw [Multiset.filter_cons_of_pos (p := fun x : ℂ => ‖x‖ < 1) S h1, Multiset.card_cons]
      have h2 : (∮ z in C(0, 1), 1 / (z - l)) = 2 * Real.pi * Complex.I := by
        simp only [one_div]
        exact circleIntegral.integral_sub_inv_of_mem_ball (by rw [mem_ball_zero_iff]; exact h1)
      rw [h2]; push_cast; ring
    · rw [Multiset.filter_cons_of_neg (p := fun x : ℂ => ‖x‖ < 1) S h1]
      have h3 : 1 < ‖l‖ := lt_of_le_of_ne (not_lt.1 h1) (Ne.symm hl)
      have hne : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, z - l ≠ 0 := by
        intro z hz h0
        rw [mem_closedBall_zero_iff, sub_eq_zero.1 h0] at hz
        linarith
      have h2 : (∮ z in C(0, 1), 1 / (z - l)) = 0 := by
        refine Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable zero_le_one Set.countable_empty ?_ ?_
        · exact continuousOn_const.div (continuousOn_id.sub continuousOn_const) hne
        · intro z hz
          exact (differentiableAt_const _).div (differentiableAt_id.sub (differentiableAt_const _))
            (hne z (Metric.ball_subset_closedBall hz.1))
      rw [h2, zero_add]

/-- The polynomial `z ^ r * f(z)`. -/
noncomputable def poly (a : ℤ →₀ ℂ) (r : ℕ) : ℂ[X] := ∑ n ∈ a.support, C (a n) * X ^ (n + r).toNat

theorem poly_eval (a : ℤ →₀ ℂ) (r : ℕ) (hr : ∀ n ∈ a.support, 0 ≤ n + r) (z : ℂ) (hz : z ≠ 0) :
    symbol a z = z ^ (-(r : ℤ)) * (poly a r).eval z := by
  unfold symbol poly
  rw [eval_finset_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, ← zpow_natCast, Int.toNat_of_nonneg (hr n hn), mul_left_comm,
    ← zpow_add₀ hz]
  congr 2
  ring

theorem winding (a : ℤ →₀ ℂ) (r : ℕ) (hr : ∀ n ∈ a.support, 0 ≤ n + r) (h : ∀ z : ℂ, ‖z‖ = 1 → symbol a z ≠ 0)
    (hS : ∀ l ∈ (poly a r).roots, ‖l‖ ≠ 1) :
    (∮ z in C(0, 1), deriv (symbol a) z / symbol a z) = 2 * Real.pi * Complex.I *
      (((((poly a r).roots.filter fun l => ‖l‖ < 1).card : ℤ) - r : ℤ) : ℂ) := by
  obtain ⟨i1, i2⟩ := integral_roots _ hS
  have hinv : CircleIntegrable (fun z : ℂ => (-(r : ℂ)) * (z - 0)⁻¹) 0 1 := by
    refine ContinuousOn.circleIntegrable zero_le_one ?_
    refine continuousOn_const.mul (ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun z hz h0 => ?_)
    rw [mem_sphere_zero_iff_norm] at hz
    rw [sub_eq_zero.1 h0, norm_zero] at hz
    exact zero_ne_one hz
  have hcongr : (∮ z in C(0, 1), deriv (symbol a) z / symbol a z) =
      ∮ z in C(0, 1), ((-(r : ℂ)) * (z - 0)⁻¹ + ((poly a r).roots.map fun l => 1 / (z - l)).sum) := by
    refine circleIntegral.integral_congr zero_le_one fun z hz => ?_
    rw [mem_sphere_zero_iff_norm] at hz
    have hz0 : z ≠ 0 := by rintro rfl; rw [norm_zero] at hz; exact zero_ne_one hz
    have hev : symbol a =ᶠ[nhds z] fun x => x ^ (-(r : ℤ)) * (poly a r).eval x := by
      filter_upwards [isOpen_ne.mem_nhds hz0] with x hx
      exact poly_eval a r hr x hx
    have hp : (poly a r).eval z ≠ 0 := by
      intro h0
      apply h z hz
      rw [poly_eval a r hr z hz0, h0, mul_zero]
    have hd := (logDeriv_congr_nhds hev).eq_of_nhds
    rw [logDeriv_mul (f := fun x : ℂ => x ^ (-(r : ℤ))) (g := fun x : ℂ => (poly a r).eval x) z (zpow_ne_zero _ hz0) hp (differentiableAt_zpow.2 (Or.inl hz0)) (poly a r).differentiableAt,
      logDeriv_zpow] at hd
    show deriv (symbol a) z / symbol a z = _
    rw [← logDeriv_apply, hd, logDeriv_apply, Polynomial.deriv,
      (IsAlgClosed.splits (poly a r)).eval_derivative_div_eval_of_ne_zero hp, sub_zero]
    push_cast
    rw [div_eq_mul_inv]
  rw [hcongr, circleIntegral.integral_add hinv i1, i2, circleIntegral.integral_const_mul,
    circleIntegral.integral_sub_center_inv 0 one_ne_zero]
  push_cast
  ring

/-! ### The operator -/

noncomputable def op (a : ℤ →₀ ℂ) (r : ℕ) : Seq →L[ℂ] Seq := aeval B (poly a r) * F ^ r

theorem op_apply (a : ℤ →₀ ℂ) (r : ℕ) (hr : ∀ n ∈ a.support, 0 ≤ n + r) (u : Seq) (m : ℕ) :
    op a r u m = lhs a u m := by
  have h1 : op a r = ∑ n ∈ a.support, a n • (B ^ (n + r).toNat * F ^ r) := by
    unfold op poly
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_mul, aeval_C, map_pow, aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mul_assoc]
  have h2 : op a r u m = ∑ n ∈ a.support, a n * (B ^ (n + r).toNat) ((F ^ r) u) m := by
    rw [h1, ContinuousLinearMap.sum_apply, lp.coeFn_sum, Finset.sum_apply]
    rfl
  rw [h2]
  unfold lhs
  refine Finset.sum_congr rfl fun n hn => ?_
  have h3 := hr n hn
  rw [B_pow, F_pow]
  by_cases h4 : 0 ≤ (m : ℤ) + n
  · have h5 : m + (n + r).toNat - r = ((m : ℤ) + n).toNat := by omega
    rw [if_neg (by omega), if_pos h4, h5]
  · rw [if_pos (by omega), if_neg h4, mul_zero]

theorem op_dims (a : ℤ →₀ ℂ) (r : ℕ) (hp : poly a r ≠ 0) (hS : ∀ l ∈ (poly a r).roots, ‖l‖ ≠ 1) (N : ℕ)
    (hN : ((poly a r).roots.filter fun l => ‖l‖ < 1).card = N) : Dims (op a r) (N - r) (r - N) := by
  classical
  set R := (poly a r).roots with hR
  set S₁ := R.filter fun l => ‖l‖ < 1 with hS₁
  set S₂ := R.filter fun l => ¬ ‖l‖ < 1 with hS₂
  have hfac : poly a r = C (poly a r).leadingCoeff * pol S₂ * pol S₁ := by
    have h1 := (IsAlgClosed.splits (poly a r)).eq_prod_roots
    have h2 : pol R = pol S₂ * pol S₁ := by
      unfold pol
      rw [← Multiset.prod_add, ← Multiset.map_add, add_comm, Multiset.filter_add_not]
    rw [mul_assoc, ← h2]
    exact h1
  have hV : IsUnit (aeval B (C (poly a r).leadingCoeff * pol S₂)) := by
    rw [map_mul, aeval_C]
    refine ((IsUnit.mk0 _ (leadingCoeff_ne_zero.2 hp)).map (algebraMap ℂ (Seq →L[ℂ] Seq))).mul (outer S₂ fun l hl => ?_)
    rw [hS₂, Multiset.mem_filter] at hl
    exact lt_of_le_of_ne (not_lt.1 hl.2) (Ne.symm (hS l hl.1))
  set V := aeval B (C (poly a r).leadingCoeff * pol S₂)
  obtain ⟨U, hU, hc, hUe⟩ := inner S₁ fun l hl => (Multiset.mem_filter.1 hl).2
  rw [hN] at hUe
  have hop : op a r = V * (aeval B (pol S₁) * F ^ r) := by
    unfold op
    conv_lhs => rw [hfac, map_mul]
    rw [mul_assoc]
  rcases le_total N r with h | h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.sub_eq_zero_of_le h, Nat.add_sub_cancel_left]
    refine dims_neg _ (V * U) (hV.mul hU) m ?_
    rw [hop, pow_add, ← mul_assoc (aeval B (pol S₁)), hUe, mul_assoc]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.sub_eq_zero_of_le h, Nat.add_sub_cancel_left]
    refine dims_pos _ (V * U) (hV.mul hU) m ?_
    rw [hop, mul_assoc, mul_assoc, ← pow_add, hUe]

theorem unique_iff (T : Seq →L[ℂ] Seq) (a : ℤ →₀ ℂ) (hT : ∀ (u : Seq) (m : ℕ), T u m = lhs a u m) (p q : ℕ)
    (h : Dims T p q) : (∀ v : Seq, ∃! u : Seq, ∀ m : ℕ, lhs a u m = v m) ↔ p = 0 ∧ q = 0 := by
  obtain ⟨f1, f2, h1, h2⟩ := h
  have hiff : ∀ u v : Seq, (∀ m : ℕ, lhs a u m = v m) ↔ T u = v := by
    intro u v
    constructor
    · intro h
      ext m
      rw [hT, h]
    · rintro rfl m
      rw [hT]
  simp_rw [hiff]
  rw [← h1, ← h2, Submodule.finrank_eq_zero]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [LinearMap.ker_eq_bot']
      intro x hx
      exact (h 0).unique hx (map_zero T)
    · have hr : LinearMap.range (T : Seq →ₗ[ℂ] Seq) = ⊤ := by
        rw [LinearMap.range_eq_top]
        intro v
        obtain ⟨u, hu, -⟩ := h v
        exact ⟨u, hu⟩
      have : Subsingleton (Seq ⧸ LinearMap.range (T : Seq →ₗ[ℂ] Seq)) := by rw [hr]; infer_instance
      exact Module.finrank_zero_of_subsingleton
  · rintro ⟨hk, hq⟩ v
    have hr : LinearMap.range (T : Seq →ₗ[ℂ] Seq) = ⊤ :=
      Submodule.Quotient.subsingleton_iff.1 (Module.finrank_zero_iff.1 hq)
    obtain ⟨u, hu⟩ := LinearMap.range_eq_top.1 hr v
    refine ⟨u, hu, fun u' hu' => ?_⟩
    exact LinearMap.ker_eq_bot.1 hk ((hu' : T u' = v).trans (hu : T u = v).symm)

end OMA.P413423

open OMA.P413423 in
theorem OMA.solution : type_of% @OMA.S_mo_413423.main := by
  intro a h
  set r : ℕ := a.support.sup Int.natAbs with hrdef
  have hr : ∀ n ∈ a.support, 0 ≤ n + (r : ℤ) := by
    intro n hn
    have : n.natAbs ≤ r := Finset.le_sup (f := Int.natAbs) hn
    omega
  have hval : ∀ z : ℂ, ‖z‖ = 1 → (poly a r).eval z ≠ 0 := by
    intro z hz h0
    have hz0 : z ≠ 0 := by rintro rfl; rw [norm_zero] at hz; exact zero_ne_one hz
    apply h z hz
    rw [poly_eval a r hr z hz0, h0, mul_zero]
  have hp : poly a r ≠ 0 := by
    intro h0
    exact hval 1 norm_one (by rw [h0, eval_zero])
  have hS : ∀ l ∈ (poly a r).roots, ‖l‖ ≠ 1 := fun l hl h1 => hval l h1 (mem_roots'.1 hl).2
  set N := ((poly a r).roots.filter fun l => ‖l‖ < 1).card with hN
  have hd := op_dims a r hp hS N hN.symm
  have hu := unique_iff (op a r) a (op_apply a r hr) _ _ hd
  obtain ⟨f1, f2, d1, d2⟩ := hd
  refine ⟨op a r, (N : ℤ) - r, op_apply a r hr, winding a r hr h hS, f1, f2, ?_, ?_, ?_, ?_⟩
  · rw [d1, d2]; omega
  · rw [d1]; omega
  · rw [d2]; omega
  · rw [hu]; omega
