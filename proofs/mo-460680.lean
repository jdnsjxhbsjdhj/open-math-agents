import OMAStatements.S_mo_460680

namespace OMA.S_mo_460680

open Real

variable {m : ℕ}

lemma n1 : ‖e1 m‖ = 1 := by simp [e1]
lemma n2 : ‖e2 m‖ = 1 := by simp [e2]
lemma i12 : inner ℝ (e1 m) (e2 m) = 0 := by
  rw [e1, EuclideanSpace.inner_single_left]; simp [e2]

lemma dir_e2 (k : ℕ) : IsDir ((-1 : ℝ) ^ k • e2 m) := by
  refine ⟨?_, by rw [inner_smul_right, i12, mul_zero]⟩
  rw [norm_smul, n2, norm_pow]; simp

lemma sq_comb {v : E m} (hv : IsDir v) (a b : ℝ) : ‖a • e1 m + b • v‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [norm_add_sq_real, inner_smul_left, inner_smul_right, hv.2, norm_smul, norm_smul, n1, hv.1]
  simp

lemma norm_comb {v : E m} (hv : IsDir v) (a b r : ℝ) (hr : 0 ≤ r) (h : a ^ 2 + b ^ 2 = r ^ 2) :
    ‖a • e1 m + b • v‖ = r := by
  have := sq_comb hv a b
  rw [h] at this
  exact (sq_eq_sq₀ (norm_nonneg _) hr).1 this

lemma sinH (k : ℕ) : sin ((k + 1 / 2) * π) = (-1) ^ k := by
  rw [show ((k : ℝ) + 1 / 2) * π = π / 2 + k * π by ring, sin_add_nat_mul_pi]; simp

lemma cosH (k : ℕ) : cos ((k + 1 / 2) * π) = 0 := by
  rw [show ((k : ℝ) + 1 / 2) * π = π / 2 + k * π by ring, cos_add_nat_mul_pi]; simp

lemma geo_deriv (v : E m) (c t : ℝ) :
    HasDerivAt (geo v c) ((-(c * sin (c * t))) • e1 m + (c * cos (c * t)) • v) t := by
  have h : HasDerivAt (fun t : ℝ => c * t) c t := by simpa using (hasDerivAt_id t).const_mul c
  have h1 := (h.cos).smul_const (e1 m)
  have h2 := (h.sin).smul_const v
  refine (h1.fun_add h2).congr_deriv ?_
  rw [show -sin (c * t) * c = -(c * sin (c * t)) by ring, mul_comm (cos (c * t)) c]

lemma geo_end {c : ℝ} (hc : 0 < c) {v : E m} (hv : IsDir v) :
    geo v c 1 = e2 m ↔ ∃ k : ℕ, c = (k + 1 / 2) * π ∧ v = (-1 : ℝ) ^ k • e2 m := by
  constructor
  · intro h
    rw [geo, mul_one] at h
    have h1 := congrArg (inner ℝ (e1 m)) h
    rw [inner_add_right, inner_smul_right, inner_smul_right, hv.2, i12, real_inner_self_eq_norm_sq,
      n1] at h1
    have hcos : cos c = 0 := by simpa using h1
    obtain ⟨j, hj⟩ := cos_eq_zero_iff.1 hcos
    have hj0 : 0 ≤ j := by
      by_contra hneg
      have : (j : ℝ) ≤ -1 := by exact_mod_cast (by omega : j ≤ -1)
      nlinarith [pi_pos]
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hj0
    have hck : c = (k + 1 / 2) * π := by rw [hj]; push_cast; ring
    refine ⟨k, hck, ?_⟩
    rw [hcos, zero_smul, zero_add, hck, sinH] at h
    rw [← h, smul_smul, ← mul_pow]; simp
  · rintro ⟨k, hck, rfl⟩
    rw [geo, mul_one, hck, cosH, sinH, zero_smul, zero_add, smul_smul, ← mul_pow]; simp

lemma memN (w : E m) : w ∈ N m ↔ inner ℝ (e1 m) w = 0 ∧ inner ℝ (e2 m) w = 0 := by
  rw [N, Submodule.span_insert, ← Submodule.inf_orthogonal, Submodule.mem_inf,
    Submodule.mem_orthogonal_singleton_iff_inner_right,
    Submodule.mem_orthogonal_singleton_iff_inner_right]

lemma rankN : Module.finrank ℝ (N m) = m := by
  have hl : LinearIndependent ℝ ![e1 m, e2 m] := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    have h1 := sq_comb (m := m) ⟨n2, i12⟩ s t
    rw [h, norm_zero] at h1
    constructor <;> nlinarith [sq_nonneg s, sq_nonneg t]
  have h1 := finrank_span_eq_card hl
  have h2 : Set.range ![e1 m, e2 m] = {e1 m, e2 m} := by
    simp [Matrix.range_cons, Matrix.range_empty, Set.pair_comm]
  rw [h2] at h1
  have h3 := (Submodule.span ℝ {e1 m, e2 m}).finrank_add_finrank_orthogonal
  rw [h1, finrank_euclideanSpace_fin, Fintype.card_fin] at h3
  unfold N
  omega

lemma jac_iff {c : ℝ} (hc : c ≠ 0) (J : ℝ → E m) :
    IsJacobi c J ↔ ∃ w ∈ N m, J = fun t => sin (c * t) • w := by
  have hl : ∀ t, HasDerivAt (fun t : ℝ => c * t) c t := fun t => by
    simpa using (hasDerivAt_id t).const_mul c
  have hs : ∀ (w : E m) t, HasDerivAt (fun t => sin (c * t) • w) ((c * cos (c * t)) • w) t := by
    intro w t
    have := ((hl t).sin).smul_const w
    rwa [mul_comm (cos (c * t)) c] at this
  have hs' : ∀ (w : E m) t, HasDerivAt (fun t => (c * cos (c * t)) • w)
      (-(c ^ 2) • (sin (c * t) • w)) t := by
    intro w t
    have := (((hl t).cos).const_mul c).smul_const w
    refine this.congr_deriv ?_
    rw [smul_smul]; congr 1; ring
  constructor
  · rintro ⟨⟨J', h1, h2⟩, hN, h0⟩
    let w : E m := c⁻¹ • J' 0
    have hw : c • w = J' 0 := by simp only [w]; rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
    have orth : ∀ u : E m, (∀ t, inner ℝ u (J t) = 0) → inner ℝ u w = 0 := by
      intro u hu
      have d := (hasDerivAt_const (0 : ℝ) u).inner ℝ (h1 0)
      have e : (fun t => inner ℝ u (J t)) = fun _ => (0 : ℝ) := funext hu
      rw [e] at d
      have := d.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
      simp only [inner_zero_left, add_zero] at this
      simp only [w]
      rw [inner_smul_right, this, mul_zero]
    refine ⟨w, (memN w).2 ⟨orth _ fun t => ((memN _).1 (hN t)).1,
      orth _ fun t => ((memN _).1 (hN t)).2⟩, ?_⟩
    let D : ℝ → E m := fun t => J t - sin (c * t) • w
    let D' : ℝ → E m := fun t => J' t - (c * cos (c * t)) • w
    have d1 : ∀ t, HasDerivAt D (D' t) t := fun t => (h1 t).fun_sub (hs w t)
    have d2 : ∀ t, HasDerivAt D' (-(c ^ 2) • D t) t := fun t => by
      have := (h2 t).fun_sub (hs' w t)
      simp only [D]
      rw [smul_sub]; exact this
    have en : ∀ t, HasDerivAt (fun t => c ^ 2 * inner ℝ (D t) (D t) + inner ℝ (D' t) (D' t)) 0 t := by
      intro t
      have := (((d1 t).inner ℝ (d1 t)).const_mul (c ^ 2)).fun_add ((d2 t).inner ℝ (d2 t))
      refine this.congr_deriv ?_
      rw [inner_smul_right, inner_smul_left, real_inner_comm (D t) (D' t)]
      simp; ring
    funext t
    have hconst := is_const_of_deriv_eq_zero (fun t => (en t).differentiableAt)
      (fun t => (en t).deriv) t 0
    have z1 : D 0 = 0 := by simp [D, h0]
    have z2 : D' 0 = 0 := by simp [D', hw]
    simp only [z1, z2, inner_zero_left, mul_zero, add_zero] at hconst
    have p1 : 0 ≤ inner ℝ (D t) (D t) := real_inner_self_nonneg
    have p2 : 0 ≤ inner ℝ (D' t) (D' t) := real_inner_self_nonneg
    have pc : 0 < c ^ 2 := by positivity
    have : inner ℝ (D t) (D t) = 0 := by nlinarith [mul_nonneg pc.le p1]
    exact sub_eq_zero.1 (inner_self_eq_zero.1 this)
  · rintro ⟨w, hw, rfl⟩
    exact ⟨⟨_, hs w, hs' w⟩, fun t => (N m).smul_mem _ hw, by simp⟩

lemma conj_count (hm : 1 ≤ m) (k : ℕ) (c : ℝ) (hck : c = (k + 1 / 2) * π) :
    {t : ℝ | 0 < t ∧ t < 1 ∧ ∃ J : ℝ → E m, IsJacobi c J ∧ J ≠ 0 ∧ J t = 0}.ncard = k := by
  have hk : (0 : ℝ) < k + 1 / 2 := by positivity
  have hc : c ≠ 0 := by rw [hck]; exact (mul_pos hk pi_pos).ne'
  have hbot : N m ≠ ⊥ := by
    intro h
    have := rankN (m := m)
    rw [h, finrank_bot] at this
    omega
  obtain ⟨w, hw, hw0⟩ := (N m).exists_mem_ne_zero_of_ne_bot hbot
  have hset : {t : ℝ | 0 < t ∧ t < 1 ∧ ∃ J : ℝ → E m, IsJacobi c J ∧ J ≠ 0 ∧ J t = 0} =
      (fun j : ℕ => ((j : ℝ) + 1) / (k + 1 / 2)) '' (Finset.range k : Set ℕ) := by
    ext t
    constructor
    · rintro ⟨t0, t1, J, hJ, hJ0, hJt⟩
      obtain ⟨u, _, rfl⟩ := (jac_iff hc J).1 hJ
      have hu : u ≠ 0 := by
        rintro rfl; apply hJ0; funext s; simp
      have hs : sin (c * t) = 0 := (smul_eq_zero.1 hJt).resolve_right hu
      obtain ⟨j, hj⟩ := sin_eq_zero_iff.1 hs
      have hj' : (j : ℝ) = (k + 1 / 2) * t := by
        rw [hck] at hj
        apply mul_right_cancel₀ pi_ne_zero
        rw [hj]; ring
      have j0 : (0 : ℝ) < j := by rw [hj']; positivity
      have j1 : (j : ℝ) < k + 1 := by rw [hj']; nlinarith
      have j0' : 0 < j := by exact_mod_cast j0
      have j1' : j < k + 1 := by exact_mod_cast j1
      refine ⟨(j - 1).toNat, by simp; omega, ?_⟩
      have : (((j - 1).toNat : ℕ) : ℝ) = j - 1 := by
        have : (((j - 1).toNat : ℕ) : ℤ) = j - 1 := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      simp only [this]
      rw [hj']; field_simp; ring
    · rintro ⟨j, hj, rfl⟩
      have hj' : j < k := by simpa using hj
      have hj'' : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj'
      refine ⟨by positivity, by rw [div_lt_one hk]; linarith, fun t => sin (c * t) • w,
        (jac_iff hc _).2 ⟨w, hw, rfl⟩, ?_, ?_⟩
      · intro h
        have := congrFun h 1
        simp only [mul_one, Pi.zero_apply, hck, sinH] at this
        rcases smul_eq_zero.1 this with h | h
        · exact absurd h (by simp)
        · exact hw0 h
      · have : c * ((j + 1) / (k + 1 / 2)) = ((j + 1 : ℕ) : ℝ) * π := by
          rw [hck]; push_cast; field_simp
        simp only [this, sin_nat_mul_pi, zero_smul]
  rw [hset, Set.ncard_image_of_injective, Set.ncard_coe_finset, Finset.card_range]
  intro a b h
  have : (a : ℝ) + 1 = b + 1 := by
    simp only at h
    exact (div_left_inj' hk.ne').1 h
  exact_mod_cast (add_right_cancel this)

/-- Direction on the j-th interval. -/
noncomputable def y {k : ℕ} (x : Fin k → E m) (j : ℕ) : E m :=
  if h : j < k then x ⟨j, h⟩ else (-1 : ℝ) ^ k • e2 m

lemma dir_y {k : ℕ} (x : Fin k → E m) (hx : ∀ i, IsDir (x i)) (j : ℕ) : IsDir (y x j) := by
  unfold y; split_ifs
  exacts [hx _, dir_e2 k]

lemma piece {k : ℕ} (x : Fin k → E m) (j : ℕ) (hj : j ≤ k) (s : ℝ) (h1 : j * π ≤ s)
    (h2 : j < k → s ≤ (j + 1) * π) : brk x s = cos s • e1 m + sin s • y x j := by
  have hp := pi_pos
  have small : ∀ i : Fin k, (i : ℕ) < j → sin (max (i * π) (min s ((i + 1) * π))) = 0 := by
    intro i hi
    have hi' : ((i : ℕ) : ℝ) + 1 ≤ j := by exact_mod_cast hi
    rw [min_eq_right (by nlinarith), max_eq_right (by nlinarith)]
    have := sin_nat_mul_pi (i + 1)
    push_cast at this; exact this
  rcases hj.lt_or_eq with hjk | rfl
  · have h2 := h2 hjk
    have hjk' : (j : ℝ) + 1 ≤ k := by exact_mod_cast hjk
    rw [brk, max_eq_left (by nlinarith), sin_nat_mul_pi, zero_smul, add_zero,
      Finset.sum_eq_single (⟨j, hjk⟩ : Fin k)]
    · simp only [min_eq_left h2, max_eq_right h1, y, hjk, dif_pos]
    · intro i _ hi
      have hne : (i : ℕ) ≠ j := fun h => hi (Fin.ext h)
      rcases lt_or_gt_of_ne hne with h | h
      · rw [small i h, zero_smul]
      · have h' : (j : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast h
        rw [max_eq_left (le_trans (min_le_left _ _) (by nlinarith)), sin_nat_mul_pi, zero_smul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [brk, max_eq_right h1, Finset.sum_eq_zero (fun i _ => by rw [small i i.2, zero_smul]),
      add_zero]
    simp [y]

lemma arc {v : E m} (hv : IsDir v) (s t : ℝ) (h : s ≤ t) :
    ‖(cos t • e1 m + sin t • v) - (cos s • e1 m + sin s • v)‖ ≤ t - s := by
  have e : (cos t • e1 m + sin t • v) - (cos s • e1 m + sin s • v) =
      (cos t - cos s) • e1 m + (sin t - sin s) • v := by
    rw [sub_smul, sub_smul]; abel
  rw [e]
  apply le_of_sq_le_sq _ (by linarith)
  rw [sq_comb hv]
  have h1 := one_sub_sq_div_two_le_cos (x := t - s)
  rw [cos_sub] at h1
  nlinarith [sin_sq_add_cos_sq t, sin_sq_add_cos_sq s]

lemma glue (f : ℝ → E m) (a b : ℝ) (ha : ∀ s t, 0 ≤ s → s ≤ t → t ≤ a → ‖f t - f s‖ ≤ t - s)
    (hb : ∀ s t, a ≤ s → s ≤ t → t ≤ b → ‖f t - f s‖ ≤ t - s) :
    ∀ s t, 0 ≤ s → s ≤ t → t ≤ b → ‖f t - f s‖ ≤ t - s := by
  intro s t h0 h1 h2
  rcases le_total t a with h | h
  · exact ha s t h0 h1 h
  rcases le_total a s with h' | h'
  · exact hb s t h' h1 h2
  · have q1 := ha s a h0 h' le_rfl
    have q2 := hb a t le_rfl h h2
    calc ‖f t - f s‖ = ‖(f t - f a) + (f a - f s)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := by linarith

lemma lip {k : ℕ} (x : Fin k → E m) (hx : ∀ i, IsDir (x i)) (b : ℝ) :
    ∀ s t, 0 ≤ s → s ≤ t → t ≤ b → ‖brk x t - brk x s‖ ≤ t - s := by
  have hp := pi_pos
  have H : ∀ j : ℕ, j ≤ k → ∀ s t, 0 ≤ s → s ≤ t → t ≤ j * π → ‖brk x t - brk x s‖ ≤ t - s := by
    intro j
    induction j with
    | zero =>
      intro _ s t h0 h1 h2
      have h2' : t ≤ 0 := by simpa using h2
      have a : t = 0 := le_antisymm h2' (h0.trans h1)
      have b : s = 0 := le_antisymm (h1.trans h2') h0
      rw [a, b]; simp
    | succ j ih =>
      intro hj
      refine glue _ (j * π) _ (ih (by omega)) fun s t h0 h1 h2 => ?_
      push_cast at h2
      rw [piece x j (by omega) t (h0.trans h1) (fun _ => h2),
        piece x j (by omega) s h0 (fun _ => h1.trans h2)]
      exact arc (dir_y x hx j) s t h1
  refine glue _ (k * π) _ (H k le_rfl) fun s t h0 h1 _ => ?_
  rw [piece x k le_rfl t (h0.trans h1) (fun h => absurd h (lt_irrefl _)),
    piece x k le_rfl s h0 (fun h => absurd h (lt_irrefl _))]
  exact arc (dir_y x hx k) s t h1

lemma cover (k : ℕ) (s : ℝ) (hs : 0 ≤ s) :
    ∃ j : ℕ, j ≤ k ∧ j * π ≤ s ∧ (j < k → s ≤ (j + 1) * π) := by
  have hp := pi_pos
  have h1 := Nat.floor_le (div_nonneg hs hp.le)
  have h2 := (Nat.lt_floor_add_one (s / π)).le
  rw [le_div_iff₀ hp] at h1
  rw [div_le_iff₀ hp] at h2
  by_cases h : ⌊s / π⌋₊ < k
  · exact ⟨_, h.le, h1, fun _ => h2⟩
  · refine ⟨k, le_rfl, le_trans ?_ h1, fun h => absurd h (lt_irrefl _)⟩
    have : (k : ℝ) ≤ ⌊s / π⌋₊ := by exact_mod_cast not_lt.1 h
    exact mul_le_mul_of_nonneg_right this hp.le

end OMA.S_mo_460680

open OMA.S_mo_460680 Real in
theorem OMA.solution : type_of% @OMA.S_mo_460680.main := by
  intro m hm
  have hp := pi_pos
  refine ⟨?_, ⟨rankN, fun k c hck => ⟨?_, conj_count hm k c hck⟩⟩, ?_⟩
  · intro c v hc hv
    refine ⟨fun t => ⟨?_, _, geo_deriv v c t, ?_⟩, by simp [geo], geo_end hc hv⟩
    · exact norm_comb hv _ _ 1 zero_le_one (by rw [cos_sq_add_sin_sq]; norm_num)
    · refine norm_comb hv _ _ c hc.le ?_
      linear_combination c ^ 2 * sin_sq_add_cos_sq (c * t)
  · have hk : (0 : ℝ) < k + 1 / 2 := by positivity
    exact jac_iff (by rw [hck]; exact (mul_pos hk hp).ne')
  · intro k
    refine ⟨by unfold brk; fun_prop, fun x hx => ?_⟩
    have hL : (k : ℝ) * π ≤ (k + 1 / 2) * π := by nlinarith
    have hL0 : (0 : ℝ) ≤ (k + 1 / 2) * π := by positivity
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i s h1 h2
      rw [piece x i i.2.le s h1 (fun _ => h2)]
      simp [y]
    · intro s hs
      obtain ⟨j, hj, h1, h2⟩ := cover k s hs
      rw [piece x j hj s h1 h2]
      exact norm_comb (dir_y x hx j) _ _ 1 zero_le_one (by rw [cos_sq_add_sin_sq]; norm_num)
    · rw [piece x 0 (Nat.zero_le _) 0 (by simp) (fun _ => by simpa using hp.le)]; simp
    · rw [piece x k le_rfl _ hL (fun h => absurd h (lt_irrefl _)), cosH, sinH]
      simp only [y, lt_irrefl, dif_neg, not_false_eq_true, zero_smul, zero_add]
      rw [smul_smul, ← mul_pow]; simp
    · have hlip : LipschitzOnWith 1 (brk x) (Set.Icc 0 ((k + 1 / 2) * π)) := by
        apply LipschitzOnWith.of_dist_le_mul
        intro s hs t ht
        rw [NNReal.coe_one, one_mul, dist_eq_norm, Real.dist_eq]
        rcases le_total s t with h | h
        · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (by linarith)]
          exact lip x hx _ s t hs.1 h ht.2
        · rw [abs_of_nonneg (by linarith)]
          exact lip x hx _ t s ht.1 h hs.2
      have h1 := hlip.comp_eVariationOn_le (g := id) (s := Set.Icc 0 ((k + 1 / 2) * π))
        (fun z hz => hz)
      refine h1.trans ?_
      have h2 := (monotone_id.monotoneOn (Set.Icc (0 : ℝ) ((k + 1 / 2) * π))).eVariationOn_le
        (Set.left_mem_Icc.2 hL0) (Set.right_mem_Icc.2 hL0)
      rw [Set.inter_self] at h2
      simpa using h2
    · intro hc t ht
      obtain ⟨j, hj, h1, h2⟩ := cover k ((k + 1 / 2) * π * t) (mul_nonneg hL0 ht)
      rw [piece x j hj _ h1 h2, geo]
      have : y x j = (-1 : ℝ) ^ k • e2 m := by
        unfold y; split_ifs
        exacts [hc _, rfl]
      rw [this]
