import OMAStatements.S_mo_316946

open scoped InnerProductSpace ComplexConjugate

theorem OMA.solution : type_of% @OMA.S_mo_316946.main := by
  rintro H _ _ _ T k μ ⟨lam, ⟨f, hf, h⟩, rfl⟩
  refine ⟨f, hf, fun j r => ?_⟩
  rw [add_apply, inner_add_right, ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm (T (f r)) (f j), h j r, h r j]
  split_ifs <;> simp_all

namespace OMA.S_mo_316946.Strict

open ContinuousLinearMap

private theorem level_pos (j : ℕ) : 0 < level j := by unfold level; positivity

private theorem level_anti : StrictAnti level := by
  intro i j h
  unfold level
  exact one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.add_lt_add_right h 1)

private theorem bounds (i : Index) : -1 ≤ a i ∧ a i ≤ 1 := by
  cases i with
  | inl n =>
    exact ⟨by simp only [a]; linarith [level_pos n],
      (level_anti.antitone (Nat.zero_le n)).trans (by norm_num [level])⟩
  | inr n => norm_num [a]

private theorem bounded (i : Index) : ‖value i‖ ≤ 3 := by
  obtain ⟨h1,h2⟩ := bounds i
  have ha : |a i| ≤ 1 := abs_le.mpr ⟨h1,h2⟩
  apply (norm_add_le _ _).trans
  rw [Complex.norm_real,Real.norm_eq_abs,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (a i))]
  nlinarith

private theorem dominated (x : Space) (i : Index) :
    ‖value i * x i‖ ≤ ‖((3 : ℂ) • x) i‖ := by
  change ‖value i * x i‖ ≤ ‖(3 : ℂ) * x i‖
  rw [norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right (by simpa using bounded i) (norm_nonneg _)

private noncomputable def diag : Space →ₗ[ℂ] Space where
  toFun x := ⟨fun i => value i * x i, (lp.memℓp ((3 : ℂ) • x)).mono' (dominated x)⟩
  map_add' x y := by
    apply lp.ext
    funext i
    exact mul_add (value i) (x i) (y i)
  map_smul' c x := by
    apply lp.ext
    funext i
    exact mul_left_comm (value i) c (x i)

noncomputable def T : Space →L[ℂ] Space :=
  diag.mkContinuous 3 (by
    intro x
    have h : ‖diag x‖ ≤ ‖(3 : ℂ) • x‖ := lp.norm_mono (by norm_num) (dominated x)
    simpa [norm_smul] using h)

theorem T_apply (x : Space) (i : Index) : T x i = value i * x i := rfl

private noncomputable def e (i : Index) : Space := lp.single 2 i 1

private theorem coord (i : Index) (x : Space) : ⟪e i, x⟫_ℂ = x i := by
  rw [e, lp.inner_single_left]
  simp [RCLike.inner_apply]

private theorem T_basis (i : Index) : T (e i) = value i • e i := by
  apply lp.ext
  funext j
  change value j * e i j = value i * e i j
  by_cases h : j = i
  · rw [h]
  · simp [e,h]

theorem adjoint_apply (x : Space) (i : Index) : adjoint T x i = conj (value i) * x i := by
  rw [← coord, adjoint_inner_right,T_basis,inner_smul_left,coord]

theorem normal : IsStarNormal T := by
  constructor
  change adjoint T * T = T * adjoint T
  ext x i
  change adjoint T (T x) i = T (adjoint T x) i
  rw [adjoint_apply,T_apply,T_apply,adjoint_apply,mul_left_comm]

/-- A scalar compression of rank k has a nonzero vector vanishing
on any specified m coordinates, for m < k. -/
private theorem avoid {B : Space →L[ℂ] Space} {k m : ℕ} {z : ℂ} (hz : z ∈ Lambda k B) (hm : m < k)
    (J : Fin m → Index) :
    ∃ x : Space, x ≠ 0 ∧ (∀ i, x (J i) = 0) ∧ ⟪x,B x⟫_ℂ = z * ⟪x,x⟫_ℂ := by
  obtain ⟨f,hf,h⟩ := hz
  let L : (Fin k → ℂ) →ₗ[ℂ] (Fin m → ℂ) :=
    { toFun := fun c i => ∑ j, c j * f j (J i)
      map_add' := by intros; ext1; simp [add_mul,Finset.sum_add_distrib]
      map_smul' := by intros; ext1; simp [mul_assoc,Finset.mul_sum] }
  have hker : LinearMap.ker L ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa [Module.finrank_pi] using hm)
  obtain ⟨c,hc,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  let x := ∑ j, c j • f j
  have hx (i) : ⟪f i,B x⟫_ℂ = z * ⟪f i,x⟫_ℂ := by
    unfold x
    rw [hf.inner_right_fintype, map_sum,inner_sum]
    simp [map_smul, inner_smul_right, h, mul_ite, mul_comm]
  refine ⟨x, ?_, ?_, ?_⟩
  · intro he
    exact hne (funext ((Fintype.linearIndependent_iff.mp hf.linearIndependent) c he))
  · intro i
    rw [← coord]
    unfold x
    simp only [inner_sum,inner_smul_right,coord]
    exact congrFun (LinearMap.mem_ker.mp hc) i
  conv_lhs => lhs; unfold x
  conv_rhs => rhs; lhs; unfold x
  rw [sum_inner,sum_inner,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_smul_left,inner_smul_left,hx,mul_left_comm]

private theorem moments (x : Space) (z : ℂ) (h : ⟪x,T x⟫_ℂ = z * ⟪x,x⟫_ℂ) :
    HasSum (fun i => ‖x i‖^2) (‖x‖^2) ∧
    HasSum (fun i => a i * ‖x i‖^2) (z.re * ‖x‖^2) ∧
    HasSum (fun i => a i * (1 + a i) * ‖x i‖^2) ((z.re + z.im) * ‖x‖^2) := by
  have h0 : ⟪x,x⟫_ℂ = ((‖x‖^2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]; rfl
  have h1 := lp.hasSum_inner (𝕜 := ℂ) x x
  have h2 := lp.hasSum_inner (𝕜 := ℂ) x (T x)
  rw [h0] at h1
  rw [h,h0] at h2
  simp only [RCLike.inner_apply, T_apply, mul_assoc, Complex.mul_conj,
    Complex.normSq_eq_norm_sq] at h1 h2
  have hr : HasSum (fun i => a i * ‖x i‖^2) (z.re * ‖x‖^2) := by
    simpa [value,-Complex.ofReal_pow] using Complex.hasSum_re h2
  have hi : HasSum (fun i => (a i)^2 * ‖x i‖^2) (z.im * ‖x‖^2) := by
    simpa [value,-Complex.ofReal_pow] using Complex.hasSum_im h2
  refine ⟨by simpa [-Complex.ofReal_pow] using Complex.hasSum_re h1,hr,?_⟩
  convert! hr.add hi using 1
  · funext j
    ring
  · ring

private theorem upper {k m : ℕ} {z : ℂ} (hz : z ∈ Lambda k T) (hm : m < k) :
    (z.re + z.im) ≤ level m * (1 + z.re) := by
  obtain ⟨x,hx,hu,h⟩ := avoid hz hm (fun i => .inl i.val)
  obtain ⟨h0,h1,h2⟩ := moments x z h
  apply le_of_mul_le_mul_right _ (pow_pos (norm_pos_iff.mpr hx) 2)
  rw [mul_assoc, add_mul (1 : ℝ) z.re, one_mul]
  apply hasSum_le _ h2 ((h0.add h1).mul_left (level m))
  intro i
  dsimp only
  cases i with
  | inr j => simp [a]
  | inl j =>
    by_cases hj : j < m
    · have he : x (.inl j) = 0 := hu ⟨j,hj⟩
      simp [he]
    change level j * (1 + level j) * _ ≤ level m * (_ + level j * _)
    rw [mul_assoc, add_mul, one_mul]
    exact mul_le_mul_of_nonneg_right (level_anti.antitone (le_of_not_gt hj))
      (add_nonneg (sq_nonneg _) (mul_nonneg (level_pos _).le (sq_nonneg _)))

/-- On the boundary of the parabola the variance vanishes. -/
private theorem support {z : ℂ} {x : Space} (h : ⟪x,T x⟫_ℂ = z * ⟪x,x⟫_ℂ)
    (hz : (z.re + z.im) ≤ z.re * (1 + z.re)) (i : Index) (hi : a i ≠ z.re) : x i = 0 := by
  obtain ⟨h0,h1,h2⟩ := moments x z h
  have hv := (h2.sub (h1.mul_left (1+2*z.re))).add (h0.mul_left (z.re^2))
  have hs : HasSum (fun j => (a j - z.re)^2 * ‖x j‖^2)
      (((z.re + z.im) - z.re * (1 + z.re)) * ‖x‖^2) := by
    convert! hv using 1
    · funext j
      ring
    · ring
  by_contra hx
  have hp := hasSum_lt (g := fun j => (a j - z.re)^2 * ‖x j‖^2) (f := fun _ : Index => (0 : ℝ)) (i := i)
    (fun j => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hi)) (pow_pos (norm_pos_iff.mpr hx) 2))
    hasSum_zero hs
  exact (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz) (sq_nonneg _))) hp

private theorem sym_coord (x : Space) (i : Index) :
    (T + adjoint T) x i = 2 * (a i : ℂ) * x i := by
  change T x i + adjoint T x i = _
  rw [T_apply,adjoint_apply]
  simp [value]
  ring

private noncomputable def mix (s : ℝ) (j : ℕ) := (1+s) / (1+level j)

private noncomputable def v (s : ℝ) (j : ℕ) : Space :=
  (Real.sqrt (mix s j) : ℂ) • e (.inl j) + (Real.sqrt (1-mix s j) : ℂ) • e (.inr j)

private theorem left_v (s : ℝ) (j : ℕ) (x : Space) :
    ⟪v s j,x⟫_ℂ = (Real.sqrt (mix s j) : ℂ) * x (.inl j) +
      (Real.sqrt (1-mix s j) : ℂ) * x (.inr j) := by
  simp only [v,inner_add_left,inner_smul_left,coord,Complex.conj_ofReal]

private theorem v_coords (s : ℝ) (i j : ℕ) :
    v s j (.inl i) = (if i = j then (Real.sqrt (mix s j) : ℂ) else 0) ∧
    v s j (.inr i) = (if i = j then (Real.sqrt (1-mix s j) : ℂ) else 0) := by
  have hc (z w : ℂ) (k : Index) : (z • e (.inl j) + w • e (.inr j)) k =
      z * e (.inl j) k + w * e (.inr j) k := rfl
  simp only [v,hc]
  simp [e,Pi.single_apply,mul_ite]

private theorem diagonal (s : ℝ) (j : ℕ) (hl : -1 ≤ s) (hu : s ≤ level j) :
    ⟪v s j,v s j⟫_ℂ = 1 ∧ ⟪v s j,(T + adjoint T) (v s j)⟫_ℂ = 2 * (s : ℂ) := by
  have hj := level_pos j
  have h1 : 0 ≤ mix s j := div_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ 1-mix s j := sub_nonneg.mpr ((div_le_one (by linarith : 0 < 1+level j)).mpr
    (by linarith))
  have h3 := div_mul_cancel₀ (1+s) (by linarith : 1+level j ≠ 0)
  change mix s j * (1+level j) = _ at h3
  simp only [left_v,sym_coord,(v_coords s j j).1,(v_coords s j j).2, if_true,a]
  constructor
  · norm_cast
    nlinarith [Real.sq_sqrt h1, Real.sq_sqrt h2]
  · norm_cast
    norm_num
    linear_combination 2 * level j * Real.sq_sqrt h1 - 2 * Real.sq_sqrt h2 + 2 * h3

private theorem witness {ι : Type} [DecidableEq ι] (u : ι → ℕ) (hi : Function.Injective u)
    {s : ℝ} (hl : -1 ≤ s) (hu : ∀ j, s ≤ level (u j)) :
    Orthonormal ℂ (fun i => v s (u i)) ∧
    ∀ j r, ⟪v s (u r),(T + adjoint T) (v s (u j))⟫_ℂ =
      if j = r then 2 * (s : ℂ) else 0 := by
  constructor
  · rw [orthonormal_iff_ite]
    intro i j
    by_cases he : i = j
    · subst i
      exact (diagonal s _ hl (hu j)).1.trans (if_pos rfl).symm
    simp [left_v,(v_coords s (u i) (u j)).1,(v_coords s (u i) (u j)).2,hi.ne he,he]
  intro j r
  by_cases he : j = r
  · subst r
    exact (diagonal s _ hl (hu j)).2.trans (if_pos rfl).symm
  rw [left_v,sym_coord,sym_coord]
  simp [(v_coords s (u r) (u j)).1,(v_coords s (u r) (u j)).2,
    hi.ne (Ne.symm he),he]

private theorem second : (-1 + Complex.I) ∈ InfiniteRange T := by
  refine ⟨fun j => e (.inr j), ?_, ?_⟩
  · rw [orthonormal_iff_ite]
    intro i j
    rw [coord]
    simp [e, Pi.single_apply]
  intro i j
  rw [coord,T_apply]
  simp [e,value,a,Pi.single_apply,eq_comm]

theorem restrict {B : Space →L[ℂ] Space} {z : ℂ} (hz : z ∈ InfiniteRange B) (k : ℕ) : z ∈ Lambda k B := by
  obtain ⟨f,hf,h⟩ := hz
  refine ⟨f ∘ Fin.val,hf.comp Fin.val Fin.val_injective,fun j r => ?_⟩
  simpa [Function.comp_def, Fin.val_inj] using h j.val r.val

private theorem finite_missing (m : ℕ) (hm : 0 < m) {z : ℂ}
    (hz : z ∈ Lambda (m+1) T) (he : z.re = level m) : False := by
  have hu := upper hz (Nat.lt_succ_self m)
  rw [← he] at hu
  obtain ⟨x,hx,hzero,hs⟩ := avoid hz (show 1 < m+1 by omega) (fun _ => .inl m)
  apply hx
  apply lp.ext
  funext i
  change x i = 0
  cases i with
  | inr j =>
    apply support hs hu
    rw [he,a]
    linarith [level_pos m]
  | inl j =>
    by_cases h : j = m
    · subst j
      exact hzero 0
    apply support hs hu
    rw [he,a]
    exact level_anti.injective.ne h

/-- All finite ranks k = m+1 ≥ 2 have a missing endpoint 2/k. -/
theorem finite_endpoint (m : ℕ) (hm : 0 < m) :
    2 * (level m : ℂ) ∈ Lambda (m+1) (T + adjoint T) ∧
    2 * (level m : ℂ) ∉ (fun z : ℂ => z + conj z) '' Lambda (m+1) T := by
  have hw := witness (fun i : Fin (m+1) => i.val) Fin.val_injective
    (show -1 ≤ level m by linarith [level_pos m])
    (fun j => level_anti.antitone (Nat.le_of_lt_succ j.isLt))
  refine ⟨⟨_,hw⟩,?_⟩
  rintro ⟨z,hz,he⟩
  have h := congrArg Complex.re he
  simp at h
  exact finite_missing m hm hz (by linarith)

theorem finite_strict (k : ℕ) (hk : 2 ≤ k) :
    ((fun z : ℂ => z + conj z) '' Lambda k T).Nonempty ∧
    (fun z : ℂ => z + conj z) '' Lambda k T ⊂ Lambda k (T + adjoint T) := by
  refine ⟨⟨_,_,restrict second k,rfl⟩, OMA.solution Space T k, ?_⟩
  cases k with
  | zero => omega
  | succ m =>
    have hh := finite_endpoint m (by omega)
    exact fun h => hh.2 (h hh.1)

private theorem infinite_bound {z : ℂ} (hz : z ∈ InfiniteRange T) : (z.re + z.im) ≤ 0 := by
  by_contra! hp
  have h : ∀ m, (z.re + z.im) ≤ level m * (1 + z.re) :=
    fun m => upper (restrict hz (m+1)) (Nat.lt_succ_self m)
  have h1 : 0 < 1 + z.re := by
    have h0 := h 0
    norm_num [level] at h0
    linarith
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt (div_pos hp h1)
  exact (not_lt.mpr (h m)) ((lt_div_iff₀ h1).mp hm)

/-- The sole infinite-rank scalar compression is the second block. -/
theorem infinite_range : InfiniteRange T = {-1 + Complex.I} := by
  apply Set.eq_singleton_iff_unique_mem.mpr
  refine ⟨second,?_⟩
  intro z hz
  have hi := infinite_bound hz
  obtain ⟨x,hx,_,h⟩ := avoid (restrict hz 1) zero_lt_one (fun _ => .inl 0)
  obtain ⟨_,_,hs⟩ := moments x z h
  have vanish (j : ℕ) : x (.inl j) = 0 := by
    by_contra hn
    have hj : 0 < a (.inl j) := level_pos j
    have hpos := hasSum_lt (g := fun i => a i * (1 + a i) * ‖x i‖^2)
      (f := fun _ : Index => (0 : ℝ)) (i := .inl j)
      (by
        intro i
        cases i with
        | inl l => simp only [a]; have := level_pos l; positivity
        | inr l => simp [a])
      (mul_pos (mul_pos hj (by linarith)) (pow_pos (norm_pos_iff.mpr hn) 2)) hasSum_zero hs
    exact (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg hi (sq_nonneg _))) hpos
  have hx' : T x = (-1 + Complex.I) • x := by
    apply lp.ext
    funext i
    change T x i = (-1 + Complex.I) * x i
    cases i <;> simp [T_apply,vanish,value,a]
  rw [hx',inner_smul_right] at h
  exact mul_right_cancel₀ (inner_self_ne_zero.mpr hx) h.symm

theorem infinite_strict :
    ((fun z : ℂ => z + conj z) '' InfiniteRange T).Nonempty ∧
    (fun z : ℂ => z + conj z) '' InfiniteRange T ⊂ InfiniteRange (T + adjoint T) := by
  refine ⟨⟨_,_,second,rfl⟩,?_,?_⟩
  · rintro _ ⟨z,⟨f,hf,h⟩,rfl⟩
    refine ⟨f,hf,fun j r => ?_⟩
    rw [add_apply,inner_add_right,adjoint_inner_right,← inner_conj_symm (T (f r)) (f j),
      h j r,h r j]
    split_ifs <;> simp_all
  intro h
  have hw := witness id Function.injective_id (show (-1 : ℝ) ≤ 0 by norm_num)
    (fun j => (level_pos j).le)
  have h0 : 2 * ((0 : ℝ) : ℂ) ∈ InfiniteRange (T + adjoint T) := ⟨_,hw⟩
  have hh := h h0
  rw [infinite_range] at hh
  norm_num at hh
  have hre := congrArg Complex.re hh
  norm_num at hre

theorem rank_one (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : H →L[ℂ] H) :
    (fun z : ℂ => z + conj z) '' Lambda 1 B = Lambda 1 (B + adjoint B) := by
  refine Set.Subset.antisymm (OMA.solution H B 1) ?_
  rintro z ⟨f,hf,h⟩
  refine ⟨⟪f 0,B (f 0)⟫_ℂ,⟨f,hf,?_⟩,?_⟩
  · intro i j
    rw [Subsingleton.elim i 0,Subsingleton.elim j 0,if_pos rfl]
  · have he := h 0 0
    rwa [if_pos rfl, add_apply,inner_add_right,adjoint_inner_right,
      ← inner_conj_symm (B (f 0)) (f 0)] at he

theorem infinite_dimensional : ¬ Module.Finite ℂ Space := by
  intro h
  obtain ⟨f,hf,_⟩ := second
  exact Module.Finite.not_linearIndependent_of_infinite (R := ℂ) f hf.linearIndependent

theorem separable : TopologicalSpace.SeparableSpace Space := by
  let V := Submodule.span ℂ (Set.range e)
  have hsep : TopologicalSpace.IsSeparable (V : Set Space) :=
    (Set.countable_range e).isSeparable.span
  apply TopologicalSpace.isSeparable_univ_iff.mp
  apply hsep.closure.mono
  intro x _
  have h := lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) x
  apply isClosed_closure.mem_of_tendsto h
  apply Filter.Eventually.of_forall
  intro s
  apply subset_closure
  apply V.sum_mem
  intro i _
  have hi : e i ∈ V := Submodule.subset_span (Set.mem_range_self _)
  have he : lp.single (E := fun _ : Index => ℂ) 2 i (x i) = x i • e i := by
    rw [e,← lp.single_smul]
    simp
  rw [he]
  exact V.smul_mem _ hi


/-- The entire interval for the self-adjoint sum at finite rank. -/
theorem finite_interval (m : ℕ) (z : ℂ) :
    z ∈ Lambda (m+1) (T + adjoint T) ↔
      ∃ s : ℝ, -1 ≤ s ∧ s ≤ level m ∧ z = 2 * (s : ℂ) := by
  constructor
  · intro hz
    obtain ⟨x,hx,hj,h⟩ := avoid hz (Nat.lt_succ_self m) (fun j => .inl j.val)
    let w := ⟪x,T x⟫_ℂ / ⟪x,x⟫_ℂ
    have hn : ⟪x,x⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hx
    have hw : ⟪x,T x⟫_ℂ = w * ⟪x,x⟫_ℂ := (div_mul_cancel₀ _ hn).symm
    obtain ⟨h0,h1,_⟩ := moments x w hw
    have hp := pow_pos (norm_pos_iff.mpr hx) 2
    refine ⟨w.re, ?_, ?_, ?_⟩
    · apply le_of_mul_le_mul_right _ hp
      exact hasSum_le (fun i => mul_le_mul_of_nonneg_right (bounds i).1 (sq_nonneg _))
        (h0.mul_left (-1)) h1
    · apply le_of_mul_le_mul_right _ hp
      apply hasSum_le _ h1 (h0.mul_left _)
      intro i
      cases i with
      | inl j =>
        by_cases he : j < m
        · have hzero : x (.inl j) = 0 := hj ⟨j,he⟩
          simp [hzero]
        exact mul_le_mul_of_nonneg_right (level_anti.antitone (le_of_not_gt he)) (sq_nonneg _)
      | inr j =>
        exact mul_le_mul_of_nonneg_right (show a (.inr j) ≤ level m by
          rw [a]; linarith [level_pos m]) (sq_nonneg _)
    · apply mul_right_cancel₀ hn
      rw [← h,add_apply,inner_add_right,adjoint_inner_right,← inner_conj_symm (T x) x,
        hw,map_mul,inner_conj_symm,← add_mul,Complex.add_conj]
      simp
  · rintro ⟨s,hl,hu,rfl⟩
    exact ⟨_,witness (fun i : Fin (m+1) => i.val) Fin.val_injective hl
      (fun j => hu.trans (level_anti.antitone (Nat.le_of_lt_succ j.isLt)))⟩

theorem infinite_interval (z : ℂ) :
    z ∈ InfiniteRange (T + adjoint T) ↔
      ∃ s : ℝ, -1 ≤ s ∧ s ≤ 0 ∧ z = 2 * (s : ℂ) := by
  constructor
  · intro hz
    obtain ⟨s,hl,_,he⟩ := (finite_interval 0 z).mp (restrict hz 1)
    refine ⟨s,hl,?_,he⟩
    by_contra! hp
    obtain ⟨m,hm⟩ := exists_nat_one_div_lt hp
    obtain ⟨t,_,ht,he'⟩ := (finite_interval m z).mp (restrict hz (m+1))
    have hst := congrArg Complex.re (he.symm.trans he')
    simp at hst
    exact (not_lt_of_ge (show s ≤ level m by linarith)) hm
  · rintro ⟨s,hl,hu,rfl⟩
    exact ⟨_,witness id Function.injective_id hl (fun j => hu.trans (level_pos j).le)⟩
end OMA.S_mo_316946.Strict
