import OMAStatements.S_mo_233806


open OMA.S_mo_233806

theorem memW (σ : Bool × ℕ → Bool × ℕ) (d : Bool × ℕ → ℂ) (M : ℝ) (hM : ∀ i, ‖d i‖ ≤ M)
    (hσ : Set.InjOn σ {i | d i ≠ 0}) (f : H) (s : Finset (Bool × ℕ)) :
    ∑ i ∈ s, ‖d i * f (σ i)‖ ^ (2 : ENNReal).toReal ≤ (M * ‖f‖) ^ (2 : ENNReal).toReal := by
  classical
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM (true, 0))
  have key : ∑ i ∈ s.filter (fun i => d i ≠ 0), ‖f (σ i)‖ ^ (2:ℝ) ≤ ‖f‖ ^ (2:ℝ) := by
    rw [← Finset.sum_image (f := fun j => ‖f j‖ ^ (2:ℝ)) (g := σ)]
    · have := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) f
        ((s.filter (fun i => d i ≠ 0)).image σ)
      rwa [h2] at this
    · intro x hx y hy h
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hx hy
      exact hσ hx.2 hy.2 h
  rw [h2, Real.mul_rpow hM0 (norm_nonneg _)]
  calc ∑ i ∈ s, ‖d i * f (σ i)‖ ^ (2:ℝ)
      = ∑ i ∈ s.filter (fun i => d i ≠ 0), ‖d i * f (σ i)‖ ^ (2:ℝ) := by
        rw [Finset.sum_filter_of_ne]
        intro x _ hx hd
        apply hx
        rw [hd, zero_mul, norm_zero, Real.zero_rpow two_ne_zero]
    _ ≤ ∑ i ∈ s.filter (fun i => d i ≠ 0), M ^ (2:ℝ) * ‖f (σ i)‖ ^ (2:ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
        gcongr
        exact hM i
    _ ≤ M ^ (2:ℝ) * ‖f‖ ^ (2:ℝ) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left key (Real.rpow_nonneg hM0 _)

theorem exOp (σ : Bool × ℕ → Bool × ℕ) (d : Bool × ℕ → ℂ) (M : ℝ) (hM : ∀ i, ‖d i‖ ≤ M)
    (hσ : Set.InjOn σ {i | d i ≠ 0}) :
    ∃ T : H →L[ℂ] H, ∀ (f : H) i, (T f : Bool × ℕ → ℂ) i = d i * f (σ i) := by
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM (true, 0))
  have hmem : ∀ f : H, Memℓp (fun i => d i * f (σ i)) 2 :=
    fun f => memℓp_gen' (memW σ d M hM hσ f)
  let L : H →ₗ[ℂ] H :=
    { toFun := fun f => ⟨fun i => d i * f (σ i), hmem f⟩
      map_add' := by
        intro f g
        apply lp.ext
        funext i
        change d i * (f (σ i) + g (σ i)) = d i * f (σ i) + d i * g (σ i)
        ring
      map_smul' := by
        intro z f
        apply lp.ext
        funext i
        change d i * (z * f (σ i)) = z * (d i * f (σ i))
        ring }
  refine ⟨L.mkContinuous M (fun f => ?_), fun f i => rfl⟩
  apply lp.norm_le_of_forall_sum_le (by norm_num) (mul_nonneg hM0 (norm_nonneg _))
  intro s
  exact memW σ d M hM hσ f s

theorem e_apply (i j : Bool × ℕ) : (e i : Bool × ℕ → ℂ) j = if j = i then 1 else 0 := by
  unfold e
  rw [lp.single_apply]
  by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem inner_e (i : Bool × ℕ) (f : H) : inner ℂ (e i) f = f i := by
  unfold e
  rw [lp.inner_single_left]
  simp

theorem ext_e (S T : H →L[ℂ] H) (h : ∀ i, S (e i) = T (e i)) : S = T := by
  apply ContinuousLinearMap.ext
  intro f
  have hf := lp.hasSum_single (p := 2) (by norm_num) f
  have key : ∀ i, lp.single 2 i (f i) = (f i) • e i := by
    intro i
    unfold e
    rw [← lp.single_smul]
    simp
  simp only [key] at hf
  have h1 := hf.mapL S
  have h2 := hf.mapL T
  simp only [map_smul, h] at h1 h2
  exact h1.unique h2


theorem OMA.solution : type_of% @OMA.S_mo_233806.main := by
  intro q c hq hq1 hc
  have hsq : Real.sqrt (c + 1/4) ^ 2 = c + 1/4 := Real.sq_sqrt (by linarith)
  have hsqp : 1/2 < Real.sqrt (c + 1/4) := by
    rw [Real.lt_sqrt (by norm_num)]; nlinarith
  have hroot : ∀ s, lam c s ^ 2 - lam c s - c = 0 := by
    intro s
    unfold lam
    split_ifs <;> nlinarith
  have hpos : 0 < lam c true := by simp [lam]; linarith
  have hneg : lam c false < 0 := by simp [lam]; linarith
  have hsum : lam c true + lam c false = 1 := by simp [lam]; ring
  have hqn : ∀ n : ℕ, 0 < q ^ (2 * n) := fun n => pow_pos hq _
  have hqle : ∀ n : ℕ, q ^ (2 * n) ≤ 1 := fun n => pow_le_one₀ hq.le hq1.le
  have hqlt : ∀ n : ℕ, q ^ (2 * (n+1)) < 1 := fun n => pow_lt_one₀ hq.le hq1 (by omega)
  have hlam : ∀ s, |lam c s| ≤ lam c true := by
    intro s
    cases s
    · rw [abs_of_neg hneg]; simp [lam]; linarith
    · rw [abs_of_pos hpos]
  have haM : ∀ i, |a q c i| ≤ lam c true := by
    intro i
    unfold a
    rw [abs_mul, abs_of_pos (hqn _)]
    calc _ ≤ lam c true * 1 := mul_le_mul (hlam _) (hqle _) (hqn _).le hpos.le
      _ = _ := mul_one _
  have hw2pos : ∀ s n, 0 < a q c (s, n+1) - a q c (s, n+1) ^ 2 + c := by
    intro s n
    have h1 := hqlt n
    have h2 := hqn (n+1)
    set t := q ^ (2 * (n+1)) with ht
    have e1 : a q c (s, n+1) = lam c s * t := rfl
    have hr := hroot s
    have hr1 := hroot true
    have hr2 := hroot false
    have hprod : lam c true * lam c false = -c := by
      have : lam c false = 1 - lam c true := by linarith
      rw [this]; nlinarith
    have key : a q c (s, n+1) - a q c (s, n+1) ^ 2 + c
        = (lam c true - lam c s * t) * (lam c s * t - lam c false) := by
      rw [e1]
      linear_combination (1 : ℝ) * hprod - (lam c s * t) * hsum
    rw [key]
    cases s
    · have : lam c false < lam c false * t := by nlinarith
      have : lam c false * t < 0 := mul_neg_of_neg_of_pos hneg h2
      apply mul_pos <;> linarith
    · have : lam c true * t < lam c true := by nlinarith
      have : 0 < lam c true * t := mul_pos hpos h2
      apply mul_pos <;> linarith
  have hw0 : ∀ s, w q c (s, 0) = 0 := by
    intro s
    have : a q c (s, 0) - a q c (s, 0) ^ 2 + c = 0 := by
      have := hroot s
      simp only [a, mul_zero, pow_zero, mul_one]
      linarith
    simp [w, this]
  have hwsq : ∀ s n, w q c (s, n) ^ 2 = a q c (s, n) - a q c (s, n) ^ 2 + c := by
    intro s n
    cases n with
    | zero =>
      rw [hw0]
      have := hroot s
      simp only [a, mul_zero, pow_zero, mul_one]
      linarith
    | succ n => exact Real.sq_sqrt (hw2pos s n).le
  have hwne : ∀ s n, w q c (s, n+1) ≠ 0 := fun s n => (Real.sqrt_pos.2 (hw2pos s n)).ne'
  have hwM : ∀ i, |w q c i| ≤ Real.sqrt (lam c true + c) := by
    intro i
    unfold w
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    apply Real.sqrt_le_sqrt
    have := (abs_le.1 (haM i)).2
    nlinarith [sq_nonneg (a q c i)]
  obtain ⟨A, hA⟩ := exOp id (fun i => (a q c i : ℂ)) (lam c true)
    (fun i => by rw [Complex.norm_real]; exact haM i) (Set.injOn_id _)
  obtain ⟨B, hB⟩ := exOp (fun i => (i.1, i.2+1)) (fun i => (w q c (i.1, i.2+1) : ℂ))
    (Real.sqrt (lam c true + c))
    (fun i => by rw [Complex.norm_real]; exact hwM _)
    (by
      rintro ⟨s, n⟩ _ ⟨t, m⟩ _ h
      simp only [Prod.mk.injEq, Nat.add_right_cancel_iff] at h ⊢
      exact h)
  obtain ⟨C, hC⟩ := exOp (fun i => (i.1, i.2-1)) (fun i => (w q c i : ℂ))
    (Real.sqrt (lam c true + c))
    (fun i => by rw [Complex.norm_real]; exact hwM _)
    (by
      rintro ⟨s, n⟩ hn ⟨t, m⟩ hm h
      have hn0 : n ≠ 0 := by
        rintro rfl
        exact hn (by simp [hw0])
      have hm0 : m ≠ 0 := by
        rintro rfl
        exact hm (by simp [hw0])
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨h.1, by omega⟩)
  have Ae : ∀ i, A (e i) = (a q c i : ℂ) • e i := by
    intro i
    apply lp.ext
    funext j
    rw [hA, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, id_eq, e_apply]
    split_ifs with h
    · subst h; rfl
    · simp
  have Be0 : ∀ s, B (e (s, 0)) = 0 := by
    intro s
    apply lp.ext
    funext j
    rw [hB, e_apply, if_neg (by simp)]
    simp
  have Be : ∀ s n, B (e (s, n + 1)) = (w q c (s, n + 1) : ℂ) • e (s, n) := by
    intro s n
    apply lp.ext
    funext j
    rw [hB, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, e_apply, e_apply]
    obtain ⟨t, m⟩ := j
    by_cases h : (t, m) = (s, n)
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp
    · rw [if_neg h, if_neg]
      · simp
      · simpa using h
  have Ce : ∀ s n, C (e (s, n)) = (w q c (s, n+1) : ℂ) • e (s, n+1) := by
    intro s n
    apply lp.ext
    funext j
    rw [hC, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, e_apply, e_apply]
    obtain ⟨t, m⟩ := j
    cases m with
    | zero => simp [hw0]
    | succ m =>
      by_cases h : (t, m) = (s, n)
      · simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp
      · rw [if_neg (by simpa using h), if_neg (by simpa using h)]
        simp
  have Aadj : ContinuousLinearMap.adjoint A = A := by
    symm
    rw [ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    congr 1
    funext i
    rw [hA, hA]
    simp only [RCLike.inner_apply, id_eq, map_mul, Complex.conj_ofReal]
    ring
  have Badj : ContinuousLinearMap.adjoint B = C := by
    symm
    rw [ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    let g : Bool × ℕ → Bool × ℕ := fun i => (i.1, i.2+1)
    have hg : Function.Injective g := by
      rintro ⟨s, n⟩ ⟨t, m⟩ h
      simpa [g] using h
    rw [← hg.tsum_eq (f := fun i => inner ℂ ((C x : Bool × ℕ → ℂ) i) (y i))]
    · congr 1
      funext i
      rw [hC, hB]
      simp only [g, RCLike.inner_apply, map_mul, Complex.conj_ofReal,
        Nat.add_sub_cancel, Prod.mk.eta]
      ring
    · rintro ⟨s, n⟩ h
      cases n with
      | zero =>
        exfalso
        apply h
        change inner ℂ ((C x : Bool × ℕ → ℂ) (s, 0)) (y (s, 0)) = 0
        rw [hC, hw0]
        simp
      | succ n => exact ⟨(s, n), rfl⟩
  have ha_inj : ∀ i j, a q c i = a q c j → i = j := by
    have hpow : ∀ n m : ℕ, q ^ (2*n) = q ^ (2*m) → n = m := by
      intro n m h
      have := pow_right_injective₀ hq hq1.ne h
      omega
    rintro ⟨s, n⟩ ⟨t, m⟩ h
    unfold a at h
    have p1 := mul_pos hpos (hqn n)
    have p2 := mul_pos hpos (hqn m)
    have n1 := mul_neg_of_neg_of_pos hneg (hqn n)
    have n2 := mul_neg_of_neg_of_pos hneg (hqn m)
    cases s <;> cases t <;> simp only at h
    · rw [hpow n m (mul_left_cancel₀ hneg.ne h)]
    · linarith
    · linarith
    · rw [hpow n m (mul_left_cancel₀ hpos.ne' h)]
  have comm : ∀ T : H →L[ℂ] H, (T * A = A * T ∧ T * B = B * T ∧ T * C = C * T) ↔
      ∃ z : Bool → ℂ, ∀ i, T (e i) = z i.1 • e i := by
    intro T
    constructor
    · rintro ⟨hTA, hTB, _⟩
      have hdiag : ∀ i, T (e i) = (T (e i) : Bool × ℕ → ℂ) i • e i := by
        intro i
        apply lp.ext
        funext j
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, e_apply]
        split_ifs with h
        · subst h; simp
        · rw [mul_zero]
          have := congrArg (fun S : H →L[ℂ] H => (S (e i) : Bool × ℕ → ℂ) j) hTA
          simp only [ContinuousLinearMap.mul_apply, Ae, map_smul, hA, lp.coeFn_smul,
            Pi.smul_apply, smul_eq_mul, id_eq] at this
          by_contra hne
          have h2 := mul_right_cancel₀ hne this
          exact h (ha_inj _ _ (Complex.ofReal_injective h2)).symm
      let t : Bool × ℕ → ℂ := fun i => (T (e i) : Bool × ℕ → ℂ) i
      have hstep : ∀ s n, t (s, n+1) = t (s, n) := by
        intro s n
        have := congrArg (fun S : H →L[ℂ] H => (S (e (s, n+1)) : Bool × ℕ → ℂ) (s, n)) hTB
        simp only [ContinuousLinearMap.mul_apply] at this
        rw [Be, hdiag (s, n+1), map_smul, map_smul, Be, hdiag (s, n)] at this
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, e_apply, if_true, mul_one] at this
        have hw' : (w q c (s, n+1) : ℂ) ≠ 0 := by exact_mod_cast hwne s n
        exact (mul_left_cancel₀ hw' (by rw [this]; ring)).symm
      have hconst : ∀ s n, t (s, n) = t (s, 0) := by
        intro s n
        induction n with
        | zero => rfl
        | succ n ih => rw [hstep, ih]
      refine ⟨fun s => t (s, 0), fun i => ?_⟩
      rw [hdiag i]
      obtain ⟨s, n⟩ := i
      change t (s, n) • e (s, n) = t (s, 0) • e (s, n)
      rw [hconst]
    · rintro ⟨z, hz⟩
      refine ⟨?_, ?_, ?_⟩ <;> apply ext_e <;> intro i <;>
        simp only [ContinuousLinearMap.mul_apply]
      · rw [Ae, map_smul, hz, map_smul, Ae, smul_comm]
      · obtain ⟨s, n⟩ := i
        cases n with
        | zero => rw [hz, map_smul, Be0, smul_zero, map_zero]
        | succ n => rw [Be, map_smul, hz, hz, map_smul, Be, smul_comm]
      · obtain ⟨s, n⟩ := i
        rw [Ce, map_smul, hz, hz, map_smul, Ce, smul_comm]
  have BA : B * A = ((q : ℂ) ^ 2) • (A * B) := by
    apply ext_e
    rintro ⟨s, n⟩
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply]
    cases n with
    | zero => rw [Ae, map_smul, Be0]; simp
    | succ n =>
      rw [Ae, map_smul, Be, map_smul, Ae, smul_smul, smul_smul, smul_smul]
      congr 1
      have : a q c (s, n+1) = q^2 * a q c (s, n) := by
        unfold a
        simp only
        ring
      rw [this]
      push_cast
      ring
  have CB : C * B = A - A * A + (c : ℂ) • 1 := by
    apply ext_e
    rintro ⟨s, n⟩
    have hrhs : (A - A * A + (c : ℂ) • 1 : H →L[ℂ] H) (e (s, n))
        = ((w q c (s, n) : ℂ) ^ 2) • e (s, n) := by
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.one_apply, Ae, map_smul, smul_smul]
      rw [← sub_smul, ← add_smul]
      congr 1
      have := hwsq s n
      have h' : (w q c (s, n) : ℂ) ^ 2 = (a q c (s, n) : ℂ) - (a q c (s, n) : ℂ) ^ 2 + c := by
        exact_mod_cast this
      rw [h']; ring
    rw [hrhs, ContinuousLinearMap.mul_apply]
    cases n with
    | zero => rw [Be0, hw0]; simp
    | succ n => rw [Be, map_smul, Ce, smul_smul, sq]
  have BC : B * C = ((q : ℂ) ^ 2) • A - ((q : ℂ) ^ 4) • (A * A) + (c : ℂ) • 1 := by
    apply ext_e
    rintro ⟨s, n⟩
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, Ae, map_smul, smul_smul]
    rw [Ce, map_smul, Be, smul_smul, ← sub_smul, ← add_smul]
    congr 1
    have hn : a q c (s, n+1) = q^2 * a q c (s, n) := by
      unfold a
      simp only
      ring
    have := hwsq s (n+1)
    rw [hn] at this
    have h' : (w q c (s, n+1) : ℂ) ^ 2
        = (q:ℂ)^2 * (a q c (s, n) : ℂ) - ((q:ℂ)^2 * (a q c (s, n) : ℂ)) ^ 2 + c := by
      exact_mod_cast this
    rw [← sq, h']; ring
  refine ⟨A, B, Ae, Be0, Be, Aadj, BA, by rw [Badj]; exact CB, by rw [Badj]; exact BC,
    by rw [Badj]; exact comm, ?_⟩
  rw [Badj]
  intro S
  constructor
  · intro h i j hij
    obtain ⟨P, hP⟩ := exOp id (fun k => if k.1 = i.1 then 1 else 0) 1
      (fun k => by split_ifs <;> simp) (Set.injOn_id _)
    have Pe : ∀ k, P (e k) = (if k.1 = i.1 then (1:ℂ) else 0) • e k := by
      intro k
      apply lp.ext
      funext m
      rw [hP, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, id_eq, e_apply]
      by_cases hm : m = k
      · subst hm; simp
      · simp [hm]
    have hPc := (comm P).2 ⟨fun s => if s = i.1 then 1 else 0, Pe⟩
    have := congrArg (fun R : H →L[ℂ] H => (R (e j) : Bool × ℕ → ℂ) i) (h P hPc)
    simp only [ContinuousLinearMap.mul_apply] at this
    rw [Pe, if_neg (Ne.symm hij), zero_smul, map_zero, hP] at this
    simpa using this.symm
  · intro h T hT
    obtain ⟨z, hz⟩ := (comm T).1 hT
    apply ext_e
    intro j
    simp only [ContinuousLinearMap.mul_apply]
    rw [hz, map_smul]
    apply lp.ext
    funext i
    rw [← inner_e i (T (S (e j)))]
    have hTadj : ContinuousLinearMap.adjoint T (e i) = (starRingEnd ℂ) (z i.1) • e i := by
      apply lp.ext
      funext m
      rw [← inner_e m (ContinuousLinearMap.adjoint T (e i)), ContinuousLinearMap.adjoint_inner_right, hz, inner_smul_left, inner_e, e_apply]
      by_cases hm : m = i
      · subst hm; simp [e_apply]
      · simp [e_apply, hm, Ne.symm hm]
    rw [← ContinuousLinearMap.adjoint_inner_left, hTadj, inner_smul_left, inner_e,
      Complex.conj_conj, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hij : i.1 = j.1
    · rw [hij]
    · rw [h i j hij, mul_zero, mul_zero]
