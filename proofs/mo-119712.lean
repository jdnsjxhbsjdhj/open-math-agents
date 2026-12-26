import OMAStatements.S_mo_119712
import Mathlib

open Complex OMA.S_mo_119712

namespace OMA_Helpers

lemma hc (i : Fin 4) (g : V) : HasFDerivAt (𝕜 := ℂ) (fun x : V => x i)
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) i) g :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) i).hasFDerivAt

lemma dA (g v : V) : dlog cA g v = v 0 / g 0 := by
  unfold dlog cA; rw [(hc 0 g).fderiv]; rfl

lemma dC (g v : V) : dlog cC g v = v 2 / g 2 := by
  unfold dlog cC; rw [(hc 2 g).fderiv]; rfl

lemma quot (i j : Fin 4) (g u : V) (K : ℂ) (h : g j ≠ 0) :
    fderiv ℂ (fun x : V => x i / x j * K) g u = (u i * g j - g i * u j) / g j ^ 2 * K := by
  have h1 := (((hc i g).mul ((hasDerivAt_inv h).comp_hasFDerivAt g (hc j g))).mul_const K).fderiv
  have e : (fun x : V => x i / x j * K) = fun x : V => (x i * (x j)⁻¹) * K := by
    funext x; rw [div_eq_mul_inv]
  rw [e]
  refine (congrArg (fun L : V →L[ℂ] ℂ => L u) h1).trans ?_
  simp
  field_simp
  ring

lemma p2 (f h k : V → ℂ) (g : V) (hf : DifferentiableAt ℂ f g) (hh : DifferentiableAt ℂ h g)
    (f0 : f g ≠ 0) (h0 : h g ≠ 0) (v w : V) :
    symb (fun x => f x * h x) k g v w = symb f k g v w + symb h k g v w ∧
        symb f h g v w = - symb h f g v w ∧
        (1 - f g ≠ 0 → symb f (fun x => 1 - f x) g v w = 0) := by
  have e : ∀ v, dlog (fun x => f x * h x) g v = dlog f g v + dlog h g v := by
    intro v
    unfold dlog
    have q : fderiv ℂ (fun x => f x * h x) g = f g • fderiv ℂ h g + h g • fderiv ℂ f g :=
      (hf.hasFDerivAt.mul hh.hasFDerivAt).fderiv
    rw [q]
    simp
    field_simp
    ring
  refine ⟨?_, ?_, ?_⟩
  · unfold symb; rw [e, e]; ring
  · unfold symb; ring
  · intro h1
    have e2 : ∀ v, dlog (fun x => 1 - f x) g v = - fderiv ℂ f g v / (1 - f g) := by
      intro v
      unfold dlog
      rw [(hf.hasFDerivAt.const_sub 1).fderiv]
      simp
    unfold symb
    rw [e2, e2]
    unfold dlog
    ring

lemma p4 (g u v w : V) (hg : IsSL g) (hu : Tang g u) (hv : Tang g v) (hw : Tang g w) :
      (g 0 ≠ 0 → extd2 betaA g u v w = -(1 / 2) * omega g u v w) ∧
      (g 2 ≠ 0 → extd2 betaC g u v w = -(1 / 2) * omega g u v w) := by
  simp only [IsSL, mat, Matrix.det_fin_two_of] at hg
  simp only [Tang] at hu hv hw
  constructor
  · intro h
    unfold extd2 betaA
    rw [quot _ _ _ _ _ h, quot _ _ _ _ _ h, quot _ _ _ _ _ h]
    simp only [omega, theta, mat, Matrix.adjugate_fin_two_of, Matrix.trace_fin_two, Matrix.mul_apply,
      Matrix.sub_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have e : g 3 = (1 + g 1 * g 2) / g 0 := by field_simp; linear_combination hg
    have eu : u 3 = (g 1 * u 2 + g 2 * u 1 - g 3 * u 0) / g 0 := by
      field_simp; linear_combination hu
    have ev : v 3 = (g 1 * v 2 + g 2 * v 1 - g 3 * v 0) / g 0 := by
      field_simp; linear_combination hv
    have ew : w 3 = (g 1 * w 2 + g 2 * w 1 - g 3 * w 0) / g 0 := by
      field_simp; linear_combination hw
    rw [eu, ev, ew, e]
    field_simp
    ring
  · intro h
    unfold extd2 betaC
    rw [quot _ _ _ _ _ h, quot _ _ _ _ _ h, quot _ _ _ _ _ h]
    simp only [omega, theta, mat, Matrix.adjugate_fin_two_of, Matrix.trace_fin_two, Matrix.mul_apply,
      Matrix.sub_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have e : g 1 = (g 0 * g 3 - 1) / g 2 := by field_simp; linear_combination -hg
    have eu : u 1 = (g 3 * u 0 + g 0 * u 3 - g 1 * u 2) / g 2 := by
      field_simp; linear_combination -hu
    have ev : v 1 = (g 3 * v 0 + g 0 * v 3 - g 1 * v 2) / g 2 := by
      field_simp; linear_combination -hv
    have ew : w 1 = (g 3 * w 0 + g 0 * w 3 - g 1 * w 2) / g 2 := by
      field_simp; linear_combination -hw
    rw [eu, ev, ew, e]
    field_simp
    ring

lemma th (x y : Matrix (Fin 2) (Fin 2) ℂ) (g u g' u' : V) (hx : x.det = 1)
    (hg : mat g' = x * mat g * y) (hu : mat u' = x * mat u * y) :
    theta g' u' = y.adjugate * theta g u * y := by
  unfold theta
  rw [hg, hu, Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib]
  have : x.adjugate * x = 1 := by rw [Matrix.adjugate_mul, hx, one_smul]
  calc _ = y.adjugate * ((mat g).adjugate * (x.adjugate * x) * mat u) * y := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [this, Matrix.mul_one]

lemma p4b (x y : Matrix (Fin 2) (Fin 2) ℂ) (g u v w g' u' v' w' : V) (hx : x.det = 1)
    (hy : y.det = 1) (hg : mat g' = x * mat g * y) (hu : mat u' = x * mat u * y)
    (hv : mat v' = x * mat v * y) (hw : mat w' = x * mat w * y) :
    omega g' u' v' w' = omega g u v w := by
  unfold omega
  rw [th x y g u g' u' hx hg hu, th x y g v g' v' hx hg hv, th x y g w g' w' hx hg hw]
  have h : y * y.adjugate = 1 := by rw [Matrix.mul_adjugate, hy, one_smul]
  have k : ∀ P Q : Matrix (Fin 2) (Fin 2) ℂ,
      (y.adjugate * P * y) * (y.adjugate * Q * y) = y.adjugate * (P * Q) * y := by
    intro P Q
    calc _ = y.adjugate * P * (y * y.adjugate) * Q * y := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [k, k, ← Matrix.sub_mul, ← Matrix.mul_sub, k, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h,
    Matrix.one_mul]

lemma p5 (g : V) (l : V → ℂ) (h2 : g 2 ≠ 0) (hl : DifferentiableAt ℝ l g)
    (he : ∀ᶠ x in nhds g, exp (l x) = cA x) (v w : V) :
        extd1 (fun x u => l x * dlog cC x u) g v w = symb cA cC g v w ∧
        ∀ n : ℤ, (l g + 2 * Real.pi * I * n) * dlog cC g v - l g * dlog cC g v =
          2 * Real.pi * I * dlog (fun x => cC x ^ n) g v := by
  have h0 : exp (l g) = g 0 := he.self_of_nhds
  have hn : g 0 ≠ 0 := h0 ▸ exp_ne_zero _
  have hd : ∀ u, fderiv ℝ l g u = u 0 / g 0 := by
    intro u
    have a1 := hl.hasFDerivAt.cexp
    have a2 := ((hc 0 g).restrictScalars ℝ).congr_of_eventuallyEq he
    have a3 := congrArg (fun L : V →L[ℝ] ℂ => L u) (a1.unique a2)
    simp [h0] at a3
    field_simp
    linear_combination a3
  have key : ∀ u z : V, fderiv ℝ (fun x : V => l x * (z 2 / x 2)) g u
      = u 0 / g 0 * (z 2 / g 2) - l g * z 2 * u 2 / g 2 ^ 2 := by
    intro u z
    have b1 := ((((hasDerivAt_inv h2).comp_hasFDerivAt g (hc 2 g)).const_mul (z 2)).restrictScalars ℝ)
    have b2 := (hl.hasFDerivAt.mul b1).fderiv
    refine (congrArg (fun L : V →L[ℝ] ℂ => L u) b2).trans ?_
    simp [hd]
    field_simp
    ring
  constructor
  · simp only [extd1, symb, dA, dC, key]
    ring
  · intro n
    have : dlog (fun x => cC x ^ n) g v = n * (v 2 / g 2) := by
      unfold dlog
      have := ((hasDerivAt_zpow n (g 2) (Or.inl h2)).comp_hasFDerivAt g (hc 2 g)).fderiv
      have e := congrArg (fun L : V →L[ℂ] ℂ => L v) this
      change fderiv ℂ (fun x : V => x 2 ^ n) g v / (g 2 ^ n) = _
      refine (congrArg (· / (g 2 ^ n)) e).trans ?_
      have := zpow_ne_zero n h2
      simp [zpow_sub_one₀ h2]
      field_simp
    rw [this, dC]
    ring

/-- s-derivative -/
noncomputable def E1 (s : ℝ) : V := ![I * exp (s * I), 0, 0, -I * exp (-(s * I))]
/-- t-derivative -/
noncomputable def E2 (t : ℝ) : V := ![0, 0, I * exp (t * I), 0]

lemma he1 (s : ℝ) : HasDerivAt (fun r : ℝ => exp (r * I)) (I * exp (s * I)) s := by
  have := ((ofRealCLM.hasDerivAt (x := s)).mul_const I).cexp
  simpa [mul_comm] using this

lemma he2 (s : ℝ) : HasDerivAt (fun r : ℝ => exp (-(r * I))) (-I * exp (-(s * I))) s := by
  have := ((ofRealCLM.hasDerivAt (x := s)).mul_const I).neg.cexp
  simpa [mul_comm] using this

lemma t1 (s t : ℝ) : HasDerivAt (fun r => torus r t) (E1 s) s := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · exact he1 s
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact he2 s

lemma t2 (s t : ℝ) : HasDerivAt (fun r => torus s r) (E2 t) t := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact he1 t
  · exact hasDerivAt_const _ _

lemma sl (s t : ℝ) : IsSL (torus s t) := by
  simp [IsSL, mat, torus, Matrix.det_fin_two_of, ← exp_add]

lemma sy (s t : ℝ) : symb cA cC (torus s t) (E1 s) (E2 t) = -1 := by
  simp [symb, dA, dC, torus, E1, E2]

lemma p6 : (∫ s in (0 : ℝ)..(2 * Real.pi), ∫ t in (0 : ℝ)..(2 * Real.pi),
      symb cA cC (torus s t) (deriv (fun r => torus r t) s) (deriv (fun r => torus s r) t))
        = (2 * Real.pi * I) ^ 2 := by
  simp only [(t1 _ _).deriv, (t2 _ _).deriv, sy]
  simp [mul_pow]
  ring

lemma p7 : ¬ ∃ A : V → V →L[ℝ] ℂ, ContDiffOn ℝ 1 A {g | g 0 ≠ 0 ∧ g 2 ≠ 0} ∧
      ∀ g, IsSL g → g 0 ≠ 0 → g 2 ≠ 0 → ∀ v w, Tang g v → Tang g w →
        extd1 (fun x u => A x u) g v w = symb cA cC g v w := by
  rintro ⟨A, hA, h⟩
  have ho : IsOpen {g : V | g 0 ≠ 0 ∧ g 2 ≠ 0} :=
    (isOpen_ne_fun (continuous_apply 0) continuous_const).inter
      (isOpen_ne_fun (continuous_apply 2) continuous_const)
  have n0 : ∀ s t, torus s t 0 ≠ 0 := fun s t => exp_ne_zero _
  have n2 : ∀ s t, torus s t 2 ≠ 0 := fun s t => exp_ne_zero _
  have dfA : ∀ s t, DifferentiableAt ℝ A (torus s t) := fun s t =>
    (hA.differentiableOn one_ne_zero).differentiableAt (ho.mem_nhds ⟨n0 s t, n2 s t⟩)
  have de1 : Differentiable ℝ (fun r : ℝ => exp (r * I)) := fun s => (he1 s).differentiableAt
  have de2 : Differentiable ℝ (fun r : ℝ => exp (-(r * I))) := fun s => (he2 s).differentiableAt
  have dT : Differentiable ℝ (fun p : ℝ × ℝ => torus p.1 p.2) := by
    rw [differentiable_pi]
    intro i
    fin_cases i
    · exact de1.comp differentiable_fst
    · exact differentiable_const _
    · exact de1.comp differentiable_snd
    · exact de2.comp differentiable_fst
  have dE1 : Differentiable ℝ E1 := by
    rw [differentiable_pi]
    intro i
    fin_cases i
    · exact de1.const_mul I
    · exact differentiable_const _
    · exact differentiable_const _
    · exact de2.const_mul (-I)
  have dE2 : Differentiable ℝ E2 := by
    rw [differentiable_pi]
    intro i
    fin_cases i
    · exact differentiable_const _
    · exact differentiable_const _
    · exact de1.const_mul I
    · exact differentiable_const _
  have dAT : Differentiable ℝ (fun p : ℝ × ℝ => A (torus p.1 p.2)) := fun p =>
    (dfA p.1 p.2).comp p (dT p)
  let Q : ℝ × ℝ → ℂ := fun p => A (torus p.1 p.2) (E2 p.2)
  let P : ℝ × ℝ → ℂ := fun p => -(A (torus p.1 p.2) (E1 p.1))
  have dQ : Differentiable ℝ Q := dAT.clm_apply (dE2.comp differentiable_snd)
  have dP : Differentiable ℝ P := (dAT.clm_apply (dE1.comp differentiable_fst)).neg
  have key : ∀ p : ℝ × ℝ, fderiv ℝ Q p (1, 0) + fderiv ℝ P p (0, 1) = -1 := by
    rintro ⟨s, t⟩
    have dc : ∀ e : V, HasFDerivAt (fun x => A x e) (fderiv ℝ (fun x => A x e) (torus s t))
        (torus s t) := fun e =>
      ((dfA s t).clm_apply (differentiableAt_const e)).hasFDerivAt
    have q1 : HasDerivAt (fun r : ℝ => Q (r, t)) (fderiv ℝ Q (s, t) (1, 0)) s :=
      HasFDerivAt.comp_hasDerivAt (l := Q) (f := fun r : ℝ => (r, t)) s (dQ (s, t)).hasFDerivAt
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))
    have q2 : HasDerivAt (fun r : ℝ => Q (r, t))
        (fderiv ℝ (fun x => A x (E2 t)) (torus s t) (E1 s)) s :=
      HasFDerivAt.comp_hasDerivAt (l := fun x => A x (E2 t)) (f := fun r : ℝ => torus r t) s
        (dc _) (t1 s t)
    have r1 : HasDerivAt (fun r : ℝ => P (s, r)) (fderiv ℝ P (s, t) (0, 1)) t :=
      HasFDerivAt.comp_hasDerivAt (l := P) (f := fun r : ℝ => (s, r)) t (dP (s, t)).hasFDerivAt
        ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))
    have r2 : HasDerivAt (fun r : ℝ => P (s, r))
        (-(fderiv ℝ (fun x => A x (E1 s)) (torus s t) (E2 t))) t :=
      (HasFDerivAt.comp_hasDerivAt (l := fun x => A x (E1 s)) (f := fun r : ℝ => torus s r) t
        (dc _) (t2 s t)).neg
    have := h _ (sl s t) (n0 s t) (n2 s t) (E1 s) (E2 t)
      (by simp [Tang, torus, E1]; ring) (by simp [Tang, torus, E2])
    rw [sy] at this
    rw [q1.unique q2, r1.unique r2, ← this]
    unfold extd1
    ring
  have D := MeasureTheory.integral2_divergence_prod_of_hasFDerivAt_off_countable Q P
    (fderiv ℝ Q) (fderiv ℝ P) 0 0 (2 * Real.pi) (2 * Real.pi) ∅ Set.countable_empty
    dQ.continuous.continuousOn dP.continuous.continuousOn
    (fun p _ => (dQ p).hasFDerivAt) (fun p _ => (dP p).hasFDerivAt)
    (by
      simp only [key]
      exact (continuous_const.continuousOn).integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc))
  have T1 : ∀ t, torus (2 * Real.pi) t = torus 0 t := by
    intro t; simp [torus, exp_neg]
  have T2 : ∀ s, torus s (2 * Real.pi) = torus s 0 := by
    intro s; simp [torus]
  simp only [key, Q, P, T1, T2] at D
  simp [Real.pi_ne_zero] at D

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_119712.main := by
  refine ⟨?_, ?_, ?_, p4, p4b, p5, sl, p6, p7⟩
  · intro g hg
    by_contra hcon
    push Not at hcon
    simp [IsSL, mat, Matrix.det_fin_two_of, hcon.1, hcon.2] at hg
  · intro f h k g hf hh _ f0 h0 _ v w
    exact p2 f h k g hf hh f0 h0 v w
  · intro g hg h0 h2 v w
    simp only [IsSL, mat, Matrix.det_fin_two_of] at hg
    simp only [betaA, betaC, symb, dA, dC]
    field_simp
    linear_combination (v 0 * w 2 - v 2 * w 0) * hg
