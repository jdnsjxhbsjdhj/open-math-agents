import OMAStatements.S_mo_269605

open MeasureTheory ProbabilityTheory Matrix

open OMA.S_mo_269605

private theorem mean_laws (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f : Ω → ℝ) (hf : MemLp f 2 μ) (m : ℕ) (hm : 0 < m) :
    (∫ ω, sampleMean m f ω ∂Measure.pi (fun _ : Fin m => μ)) = ∫ x, f x ∂μ ∧
    variance (sampleMean m f) (Measure.pi (fun _ : Fin m => μ)) = variance f μ / m := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  constructor
  · simp only [sampleMean]
    rw [integral_const_mul, integral_finsetSum]
    · simp_rw [integral_comp_eval (μ := fun _ : Fin m => μ) hf.aestronglyMeasurable]
      simp [nsmul_eq_mul, hm0]
    · exact fun _ _ => integrable_comp_eval (μ := fun _ : Fin m => μ) (hf.integrable (by norm_num))
  · have hs : (fun ω : Fin m → Ω => ∑ j, f (ω j)) =
        ∑ j : Fin m, (fun ω : Fin m → Ω => f (ω j)) := by ext ω; simp
    change variance (fun ω : Fin m → Ω => (m : ℝ)⁻¹ * ∑ j, f (ω j)) _ = _
    rw [variance_const_mul, hs, variance_sum_pi (μ := fun _ : Fin m => μ)
      (X := fun _ => f) (fun _ => hf)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

private theorem vertex_mem {n : ℕ} (L : ℝ) (t : Tag n) : vertex n L t ∈ body n L :=
  subset_convexHull ℝ _ (Set.mem_range_self t)

private theorem sign_sq (b : Bool) : signBit b * signBit b = 1 := by
  cases b <;> norm_num [signBit]

private theorem sign_abs (b : Bool) : |signBit b| = 1 := by
  cases b <;> norm_num [signBit]

private theorem sign_flip (b : Bool) : signBit (!b) = -signBit b := by
  cases b <;> norm_num [signBit]

private noncomputable def score {n : ℕ} (w : Vec n) : Vec n →ₗ[ℝ] ℝ :=
  ∑ i, w i • LinearMap.proj i

private theorem score_apply {n : ℕ} (w x : Vec n) : score w x = ∑ i, w i * x i := by
  simp [score]

private theorem score_axis {n : ℕ} (w : Vec n) (r : ℝ) :
    score w (Pi.single 0 r) = w 0 * r := by
  rw [score_apply, Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

private theorem sign_mul_lt {b c : Bool} (h : c ≠ b) : signBit b * signBit c < 1 := by
  cases b <;> cases c <;> simp_all [signBit]

private theorem sign_mul_le (b c : Bool) : signBit b * signBit c ≤ 1 := by
  by_cases h : c = b
  · simp [h, sign_sq]
  · exact (sign_mul_lt h).le

-- The first coordinate is downweighted so that an axial vertex cannot maximize a cube score.
private theorem exposes {n : ℕ} {L : ℝ} (hL : 1 < L) (t : Tag n) :
    ∃ ℓ : Vec n →ₗ[ℝ] ℝ, ∀ u : Tag n, u ≠ t → ℓ (vertex n L u) < ℓ (vertex n L t) := by
  have hp : 0 < L := by linarith
  classical
  cases t with
  | inl b =>
    let a : Fin (n + 2) → ℝ := fun i => if i = 0 then L⁻¹ else 1
    have ha (i : Fin (n + 2)) : 0 < a i := by
      dsimp [a]
      split <;> positivity
    refine ⟨score (fun i => a i * signBit (b i)), ?_⟩
    have ht : score (fun i => a i * signBit (b i)) (vertex n L (Sum.inl b)) = ∑ i, a i := by
      rw [score_apply]
      simp [vertex, mul_assoc, sign_sq]
    intro u hu
    rw [ht]
    cases u with
    | inl c =>
      have hcb : c ≠ b := fun h => hu (congrArg Sum.inl h)
      have hd : ∃ i, c i ≠ b i := by
        by_contra! h
        exact hcb (funext h)
      obtain ⟨i, hi⟩ := hd
      rw [score_apply]
      refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
      · change a j * signBit (b j) * signBit (c j) ≤ a j
        rw [mul_assoc]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (sign_mul_le (b j) (c j)) (ha j).le
      · change a i * signBit (b i) * signBit (c i) < a i
        rw [mul_assoc]
        simpa only [mul_one] using mul_lt_mul_of_pos_left (sign_mul_lt hi) (ha i)
    | inr c =>
      change score (fun i => a i * signBit (b i)) (Pi.single 0 (L * signBit c)) < _
      rw [score_axis]
      have h0 : a 0 * signBit (b 0) * (L * signBit c) = signBit (b 0) * signBit c := by
        simp only [a, if_pos rfl]
        calc
          _ = (L⁻¹ * L) * (signBit (b 0) * signBit c) := by ring
          _ = _ := by simp [hp.ne']
      rw [h0]
      refine (sign_mul_le _ _).trans_lt ?_
      rw [Fin.sum_univ_succ]
      have hsum : 1 ≤ ∑ j : Fin (n + 1), a j.succ := by
        calc
          1 = a ((0 : Fin (n + 1)).succ) := by simp [a]
          _ ≤ _ := Finset.single_le_sum (f := fun j : Fin (n + 1) => a j.succ)
            (fun j _ => (ha j.succ).le) (Finset.mem_univ 0)
      linarith [ha 0]
  | inr b =>
    refine ⟨signBit b • LinearMap.proj (0 : Fin (n + 2)), ?_⟩
    intro u hu
    have ht : signBit b * (Pi.single 0 (L * signBit b) : Vec n) 0 = L := by
      rw [Pi.single_eq_same, mul_left_comm, sign_sq, mul_one]
    change signBit b * vertex n L u 0 <
      signBit b * (Pi.single 0 (L * signBit b) : Vec n) 0
    rw [ht]
    cases u with
    | inl c => exact (sign_mul_le b (c 0)).trans_lt hL
    | inr c =>
      have hcb : c ≠ b := fun h => hu (congrArg Sum.inr h)
      change signBit b * (Pi.single 0 (L * signBit c) : Vec n) 0 < L
      rw [Pi.single_eq_same, mul_left_comm]
      simpa only [mul_one] using mul_lt_mul_of_pos_left (sign_mul_lt hcb) hp

private theorem vertex_injective {n : ℕ} {L : ℝ} (hL : 1 < L) :
    Function.Injective (vertex n L) := by
  intro t u he
  by_contra h
  obtain ⟨ℓ, hℓ⟩ := exposes hL t
  exact (hℓ u (Ne.symm h)).ne (congrArg ℓ he.symm)

private theorem vertices_extreme {n : ℕ} {L : ℝ} (hL : 1 < L) :
    (body n L).extremePoints ℝ = Set.range (vertex n L) := by
  apply Set.Subset.antisymm extremePoints_convexHull_subset
  rintro _ ⟨t, rfl⟩
  obtain ⟨ℓ, hℓ⟩ := exposes hL t
  rw [(convex_convexHull ℝ _).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff]
  refine ⟨vertex_mem L t, ?_⟩
  let v := vertex n L t
  let C : Set (Vec n) := {x | ℓ x ≤ ℓ v ∧ (ℓ x = ℓ v → x = v)}
  have hC : Convex ℝ C := by
    intro x hx y hy a b ha hb hab
    change ℓ x ≤ ℓ v ∧ (ℓ x = ℓ v → x = v) at hx
    change ℓ y ≤ ℓ v ∧ (ℓ y = ℓ v → y = v) at hy
    rcases ha.eq_or_lt with rfl | ha
    · have h : b = 1 := by linarith
      simpa [C, h] using hy
    rcases hb.eq_or_lt with rfl | hb
    · have h : a = 1 := by linarith
      simpa [C, h] using hx
    change ℓ (a • x + b • y) ≤ ℓ v ∧ (ℓ (a • x + b • y) = ℓ v → _)
    simp only [map_add, map_smul, smul_eq_mul]
    have hxle := mul_le_mul_of_nonneg_left hx.1 ha.le
    have hyle := mul_le_mul_of_nonneg_left hy.1 hb.le
    have hsum : a * ℓ v + b * ℓ v = ℓ v := by rw [← add_mul, hab, one_mul]
    refine ⟨by linarith, fun he => ?_⟩
    have hx' : ℓ x = ℓ v := by
      by_contra h
      have := mul_lt_mul_of_pos_left (lt_of_le_of_ne hx.1 h) ha
      linarith
    have hy' : ℓ y = ℓ v := by
      by_contra h
      have := mul_lt_mul_of_pos_left (lt_of_le_of_ne hy.1 h) hb
      linarith
    rw [hx.2 hx', hy.2 hy', ← add_smul, hab, one_smul]
  have hbody : body n L ⊆ C := convexHull_min (by
    rintro _ ⟨u, rfl⟩
    by_cases h : u = t
    · subst u
      exact ⟨le_rfl, fun _ => rfl⟩
    · exact ⟨(hℓ u h).le, fun he => ((hℓ u h).ne he).elim⟩) hC
  have hh : convexHull ℝ (body n L \ {v}) ⊆ {x | ℓ x < ℓ v} :=
    convexHull_min (fun x hx =>
      lt_of_le_of_ne (hbody hx.1).1 (fun he => hx.2 ((hbody hx.1).2 he)))
      (convex_halfSpace_lt ℓ.isLinear _)
  exact fun h => (lt_irrefl (ℓ v)) (hh h)

private def tagFlip {n : ℕ} : Equiv.Perm (Tag n) :=
  (Equiv.piCongrRight fun _ => Equiv.boolNot).sumCongr Equiv.boolNot

private theorem vertex_flip {n : ℕ} (L : ℝ) (t : Tag n) :
    vertex n L (tagFlip t) = -vertex n L t := by
  cases t with
  | inl b =>
    funext i
    exact sign_flip (b i)
  | inr b =>
    funext i
    change (Pi.single 0 (L * signBit (!b)) : Vec n) i =
      -((Pi.single 0 (L * signBit b) : Vec n) i)
    by_cases hi : i = 0
    · subst i
      simp [sign_flip]
    · simp [Pi.single_eq_of_ne hi]

private theorem vertex_sum {n : ℕ} (L : ℝ) (i : Fin (n + 2)) :
    ∑ t : Tag n, vertex n L t i = 0 := by
  have he : (∑ t : Tag n, vertex n L t i) = ∑ t : Tag n, -(vertex n L t i) :=
    Finset.sum_equiv tagFlip (by simp) (fun t _ => by simp [vertex_flip])
  rw [Finset.sum_neg_distrib] at he
  linarith

private theorem body_neg {n : ℕ} {L : ℝ} {x : Vec n} (hx : x ∈ body n L) :
    -x ∈ body n L := by
  have hn := IsLinearMap.isLinearMap_neg (R := ℝ) (M := Vec n)
  have he : (fun y : Vec n => -y) '' Set.range (vertex n L) = Set.range (vertex n L) := by
    ext y
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨tagFlip t, vertex_flip L t⟩
    · rintro ⟨t, rfl⟩
      exact ⟨vertex n L (tagFlip.symm t), Set.mem_range_self _,
        (vertex_flip L (tagFlip.symm t)).symm.trans (by rw [Equiv.apply_symm_apply])⟩
  have h := Set.mem_image_of_mem (fun y : Vec n => -y) hx
  change -x ∈ (fun y : Vec n => -y) '' convexHull ℝ (Set.range (vertex n L)) at h
  rw [hn.image_convexHull, he] at h
  exact h

private theorem center_admissible {n : ℕ} {L : ℝ} (T : Square n) (a : Vec n)
    (h : ∀ v : Vec n, (∑ i, (v i)^2) ≤ 1 → a + T *ᵥ v ∈ body n L) :
    T ∈ admissible n L := by
  intro v hv
  have h₁ := h v hv
  have h₂ := body_neg (h (-v) (by simpa only [Pi.neg_apply, neg_sq] using hv))
  rw [Matrix.mulVec_neg] at h₂
  have he : (1 / 2 : ℝ) • (a + T *ᵥ v) + (1 / 2 : ℝ) • (-(a + -(T *ᵥ v))) =
      T *ᵥ v := by module
  rw [← he]
  exact (convex_convexHull ℝ _) h₁ h₂ (by norm_num) (by norm_num) (by norm_num)

private theorem cube_mem {n : ℕ} (L : ℝ) (x : Vec n) (hx : ∀ i, |x i| ≤ 1) :
    x ∈ body n L := by
  let K : Set (Vec n) := Set.univ.pi (fun _ => {(-1 : ℝ), 1})
  have hK : K ⊆ Set.range (vertex n L) := by
    intro y hy
    change ∀ i ∈ Set.univ, y i ∈ {(-1 : ℝ), 1} at hy
    refine ⟨Sum.inl (fun i => decide (y i = 1)), ?_⟩
    funext i
    change signBit (decide (y i = 1)) = y i
    have hi : y i = -1 ∨ y i = 1 := by simpa using hy i (Set.mem_univ i)
    rcases hi with hi | hi <;> norm_num [hi, signBit]
  apply convexHull_mono hK
  apply mem_convexHull_pi
  intro i _
  rw [convexHull_pair, segment_eq_Icc (by norm_num : (-1 : ℝ) ≤ 1)]
  exact abs_le.mp (hx i)

private theorem abs_coord_le_one {n : ℕ} {v : Vec n} (hv : (∑ i, (v i)^2) ≤ 1)
    (i : Fin (n + 2)) : |v i| ≤ 1 := by
  have hi := (Finset.single_le_sum (f := fun j => (v j)^2)
    (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)).trans hv
  rw [abs_le]
  constructor <;> nlinarith

private theorem axis_mem {n : ℕ} (L r : ℝ) (hr : |r| ≤ 1) :
    (Pi.single 0 (L * r) : Vec n) ∈ body n L := by
  let a : Vec n := vertex n L (Sum.inr true)
  let b : Vec n := vertex n L (Sum.inr false)
  have he : ((1 + r) / 2 : ℝ) • a + ((1 - r) / 2 : ℝ) • b =
      (Pi.single 0 (L * r) : Vec n) := by
    funext i
    change ((1 + r) / 2) * (Pi.single 0 (L * signBit true) : Vec n) i +
      ((1 - r) / 2) * (Pi.single 0 (L * signBit false) : Vec n) i = _
    by_cases hi : i = 0
    · subst i
      simp only [Pi.single_eq_same, signBit, Bool.false_eq_true, if_false, if_true]
      ring
    · simp [Pi.single_eq_of_ne hi]
  have hr' := abs_le.mp hr
  rw [← he]
  exact (convex_convexHull ℝ _) (vertex_mem L (Sum.inr true)) (vertex_mem L (Sum.inr false))
    (by linarith) (by linarith) (by ring)

private noncomputable def longDiagonal (n : ℕ) (L : ℝ) : Square n :=
  diagonal (fun i => (if i = 0 then L else 1) / 2)

-- The image of each ball point is the midpoint of a cube point and an axial point.
private theorem longDiagonal_admissible (n : ℕ) (L : ℝ) :
    longDiagonal n L ∈ admissible n L := by
  intro v hv
  let w : Vec n := fun i => if i = 0 then 0 else v i
  have hw : w ∈ body n L := cube_mem L w (fun i => by
    by_cases hi : i = 0
    · simp [w, hi]
    · simpa [w, hi] using abs_coord_le_one hv i)
  have haxis := axis_mem (n := n) L (v 0) (abs_coord_le_one hv 0)
  have he : (1 / 2 : ℝ) • (Pi.single 0 (L * v 0) : Vec n) + (1 / 2 : ℝ) • w =
      longDiagonal n L *ᵥ v := by
    funext i
    rw [longDiagonal, mulVec_diagonal]
    change (1 / 2 : ℝ) * (Pi.single 0 (L * v 0) : Vec n) i + (1 / 2 : ℝ) * w i =
      ((if i = 0 then L else 1) / 2) * v i
    by_cases hi : i = 0
    · subst i
      simp [w]
      ring
    · simp [w, hi]
  rw [← he]
  exact (convex_convexHull ℝ _) haxis hw (by norm_num) (by norm_num) (by norm_num)

private theorem longDiagonal_det (n : ℕ) (L : ℝ) :
    (longDiagonal n L).det = L * (1 / 2 : ℝ) ^ (n + 2) := by
  rw [longDiagonal, det_diagonal, Fin.prod_univ_succ]
  simp [pow_succ]
  ring

-- Testing the coordinate unit vectors bounds every entry of an admissible matrix.
private theorem admissible_compact {n : ℕ} {L : ℝ} (hL : 1 < L) :
    IsCompact (admissible n L) := by
  have hbody : IsClosed (body n L) := (Set.finite_range (vertex n L)).isClosed_convexHull ℝ
  have hc : IsClosed (admissible n L) := by
    have he : admissible n L =
        ⋂ v : {v : Vec n // (∑ i, (v i)^2) ≤ 1},
          (fun T : Square n => T *ᵥ (v : Vec n)) ⁻¹' body n L := by
      ext T
      simp [admissible]
    rw [he]
    refine isClosed_iInter fun v => hbody.preimage ?_
    apply continuous_pi
    intro i
    simp only [mulVec, dotProduct]
    fun_prop
  have hbox : body n L ⊆ Set.univ.pi (fun _ => Set.Icc (-L) L) := by
    refine convexHull_min ?_ (convex_pi (fun _ _ => convex_Icc _ _))
    rintro _ ⟨t, rfl⟩ i _
    change -L ≤ vertex n L t i ∧ vertex n L t i ≤ L
    rw [← abs_le]
    cases t with
    | inl b =>
      exact (sign_abs (b i)).trans_le hL.le
    | inr b =>
      change |(Pi.single 0 (L * signBit b) : Vec n) i| ≤ L
      by_cases hi : i = 0
      · subst i
        simp [abs_mul, abs_of_pos (zero_lt_one.trans hL), sign_abs]
      · simp [Pi.single_eq_of_ne hi, (zero_lt_one.trans hL).le]
  refine (isCompact_Icc (a := -L) (b := L)).matrix.of_isClosed_subset hc ?_
  intro T hT i j
  have hv : (∑ k, ((Pi.single j 1 : Vec n) k)^2) ≤ 1 := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      simp [Pi.single_eq_of_ne hkj]
    · simp
  have h := hbox (hT _ hv) i (Set.mem_univ _)
  simpa [Matrix.mulVec_single, Matrix.col] using h

private theorem john_exists {n : ℕ} {L : ℝ} (hL : 1 < L) : ∃ T : Square n, john n L T := by
  obtain ⟨T, hT, hmax⟩ := (admissible_compact hL).exists_isMaxOn
    ⟨longDiagonal n L, longDiagonal_admissible n L⟩
    ((continuous_id.matrix_det).abs.continuousOn : ContinuousOn
      (fun A : Square n => |A.det|) (admissible n L))
  exact ⟨T, hT, hmax⟩

private theorem john_ratio (n : ℕ) (factor : ℝ) (hf : 1 ≤ factor) :
    ∃ L > 1, ∀ T S, john n L T → john n 2 S → factor * |S.det| < |T.det| := by
  obtain ⟨S₀, hS₀⟩ := john_exists (n := n) (L := 2) (by norm_num)
  let c : ℝ := (1 / 2 : ℝ) ^ (n + 2)
  have hc : 0 < c := by dsimp [c]; positivity
  let L : ℝ := 2 + factor * |S₀.det| / c
  have hf₀ : 0 ≤ factor := zero_le_one.trans hf
  have hL : 1 < L := by
    have := div_nonneg (mul_nonneg hf₀ (abs_nonneg S₀.det)) hc.le
    dsimp [L]
    linarith
  refine ⟨L, hL, fun T S hT hS => ?_⟩
  have hbase : |S.det| ≤ |S₀.det| := hS₀.2 hS.1
  have hlong : |(longDiagonal n L).det| ≤ |T.det| := hT.2 (longDiagonal_admissible n L)
  calc
    factor * |S.det| ≤ factor * |S₀.det| := mul_le_mul_of_nonneg_left hbase hf₀
    _ < L * c := by
      dsimp [L]
      rw [add_mul, div_mul_cancel₀ _ hc.ne']
      linarith
    _ = |(longDiagonal n L).det| := by
      rw [longDiagonal_det, abs_of_pos (mul_pos (zero_lt_one.trans hL) hc)]
    _ ≤ |T.det| := hlong

private theorem sample_tags (n m : ℕ) :
    Nat.card {ω : Fin m → Tag n // ∀ j, cubeTag (ω j)} = (2 ^ (n + 2)) ^ m ∧
    Fintype.card (Fin m → Tag n) = (2 ^ (n + 2) + 2) ^ m ∧
    ∀ (L L' : ℝ) (ω : Fin m → Tag n), (∀ j, cubeTag (ω j)) →
      (fun j => vertex n L (ω j)) = fun j => vertex n L' (ω j) := by
  let pack : (Fin m → Fin (n + 2) → Bool) → {ω : Fin m → Tag n // ∀ j, cubeTag (ω j)} :=
    fun b => ⟨fun j => Sum.inl (b j), fun j => ⟨b j, rfl⟩⟩
  have hp : Function.Bijective pack := by
    constructor
    · intro b c h
      funext j
      exact Sum.inl.inj (congrFun (congrArg Subtype.val h) j)
    · intro ω
      choose b hb using ω.property
      exact ⟨b, Subtype.ext (funext fun j => (hb j).symm)⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [← Nat.card_congr (Equiv.ofBijective pack hp), Nat.card_eq_fintype_card]
    simp
  · simp [Tag]
  · intro L L' ω h
    funext j
    obtain ⟨b, hb⟩ := h j
    rw [hb]
    rfl

theorem OMA.solution : type_of% @OMA.S_mo_269605.main := by
  refine ⟨mean_laws, ?_, john_ratio, sample_tags⟩
  intro n L hL
  exact ⟨vertex_injective hL, vertices_extreme hL, vertex_sum L, fun _ => body_neg,
    center_admissible, john_exists hL⟩
