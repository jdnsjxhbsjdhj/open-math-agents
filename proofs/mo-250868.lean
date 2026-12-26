import OMAStatements.S_mo_250868

open OMA.S_mo_250868

namespace OMA.P250868

section Fixed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem strict_ball {F : E → E} {p : E} {A : E →L[ℝ] E} (h : HasStrictFDerivAt F A p) {η : ℝ} (hη : 0 < η) :
    ∃ r₀ > 0, ∀ x ∈ Metric.closedBall p r₀, ∀ y ∈ Metric.closedBall p r₀, ‖F x - F y - A (x - y)‖ ≤ η * ‖x - y‖ := by
  have h1 := h.isLittleO.def hη
  rw [Metric.eventually_nhds_iff] at h1
  obtain ⟨ε, hε, h2⟩ := h1
  refine ⟨ε / 2, by positivity, fun x hx y hy => ?_⟩
  rw [Metric.mem_closedBall] at hx hy
  have : dist (x, y) (p, p) < ε := by
    rw [Prod.dist_eq]; exact max_lt (by linarith) (by linarith)
  exact h2 this

theorem stable {F : E → E} {p : E} {A : E →L[ℝ] E} (hp : F p = p) (h : HasStrictFDerivAt F A p)
    (hA : ¬ ∃ v : E, v ≠ 0 ∧ A v = v) :
    ∃ δ > 0, ∃ r₀ > 0, ∀ r, 0 < r → r ≤ r₀ → ∀ G : E → E, Close F G p r δ → ∃! x, x ∈ Metric.closedBall p r ∧ G x = x := by
  -- the inverse of 1 - A
  obtain ⟨L, hL⟩ : ∃ L : E →L[ℝ] E, ∀ v, L (v - A v) = v := by
    let B : E →ₗ[ℝ] E := LinearMap.id - (A : E →ₗ[ℝ] E)
    have hB : Function.Injective B := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      by_contra hne
      exact hA ⟨v, hne, (sub_eq_zero.mp (by simpa [B] using hv)).symm⟩
    let e := LinearEquiv.ofInjectiveEndo B hB
    refine ⟨LinearMap.toContinuousLinearMap (e.symm : E →ₗ[ℝ] E), fun v => ?_⟩
    have : v - A v = e v := by simp [e, B]
    rw [this]; simp
  have hM : (0 : ℝ) < ‖L‖ + 1 := by positivity
  set M := ‖L‖ + 1 with hMd
  have hLM : ∀ v, ‖L v‖ ≤ M * ‖v‖ := fun v => (L.le_opNorm v).trans (by gcongr; linarith)
  obtain ⟨r₀, hr₀, hF⟩ := strict_ball h (η := 1 / (4 * M)) (by positivity)
  refine ⟨1 / (4 * M), by positivity, r₀, hr₀, fun r hr hrr G hG => ?_⟩
  obtain ⟨hG1, hG2⟩ := hG
  have hsub : Metric.closedBall p r ⊆ Metric.closedBall p r₀ := Metric.closedBall_subset_closedBall hrr
  let Φ : E → E := fun x => L (G x - A x)
  have hfix : ∀ x, Φ x = x ↔ G x = x := by
    intro x
    constructor
    · intro e
      have e1 : L (G x - A x) = L (x - A x) := by rw [hL]; exact e
      have hinj : Function.Injective L := by
        have hs : Function.Surjective (L : E →ₗ[ℝ] E) := fun v => ⟨v - A v, hL v⟩
        exact LinearMap.injective_iff_surjective.mpr hs
      exact sub_left_injective (hinj e1)
    · intro e; change L (G x - A x) = x; rw [e, hL]
  have hΦ : ∀ x ∈ Metric.closedBall p r, ∀ y ∈ Metric.closedBall p r, ‖Φ x - Φ y‖ ≤ 1 / 2 * ‖x - y‖ := by
    intro x hx y hy
    have e : Φ x - Φ y = L ((F x - F y - A (x - y)) + ((G x - F x) - (G y - F y))) := by
      simp only [Φ]; rw [← map_sub]; congr 1; rw [map_sub]; abel
    rw [e]
    have h1 := hF x (hsub hx) y (hsub hy)
    have h2 := hG1 x hx y hy
    calc _ ≤ M * ‖(F x - F y - A (x - y)) + ((G x - F x) - (G y - F y))‖ := hLM _
      _ ≤ M * (1 / (4 * M) * ‖x - y‖ + 1 / (4 * M) * ‖x - y‖) := by gcongr; exact (norm_add_le _ _).trans (add_le_add h1 h2)
      _ = 1 / 2 * ‖x - y‖ := by field_simp; ring
  have hpp : p ∈ Metric.closedBall p r := Metric.mem_closedBall_self hr.le
  have hΦp : ‖Φ p - p‖ ≤ r / 2 := by
    have e : Φ p - p = L (G p - p) := by
      calc L (G p - A p) - p = L (G p - A p) - L (p - A p) := by rw [hL]
        _ = L (G p - p) := by rw [← map_sub]; congr 1; abel
    rw [e]
    calc _ ≤ M * ‖G p - p‖ := hLM _
      _ ≤ M * (1 / (4 * M) * r) := by gcongr
      _ ≤ r / 2 := by
        have : M * (1 / (4 * M) * r) = r / 4 := by field_simp
        rw [this]; linarith
  have hmaps : Set.MapsTo Φ (Metric.closedBall p r) (Metric.closedBall p r) := by
    intro x hx
    have h1 := hΦ x hx p hpp
    rw [Metric.mem_closedBall, dist_eq_norm] at hx ⊢
    calc ‖Φ x - p‖ = ‖(Φ x - Φ p) + (Φ p - p)‖ := by congr 1; abel
      _ ≤ 1 / 2 * ‖x - p‖ + r / 2 := (norm_add_le _ _).trans (add_le_add h1 hΦp)
      _ ≤ r := by linarith
  have hc : ContractingWith (1 / 2 : NNReal) (hmaps.restrict Φ _ _) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    simpa using hΦ x x.2 y y.2
  obtain ⟨x, hx, hxf, -⟩ := ContractingWith.exists_fixedPoint' (f := Φ) Metric.isClosed_closedBall.isComplete hmaps hc hpp
    (edist_ne_top _ _)
  refine ⟨x, ⟨hx, (hfix x).mp hxf⟩, ?_⟩
  rintro y ⟨hy, hyf⟩
  have h1 := hΦ y hy x hx
  rw [(hfix y).mpr hyf, hxf] at h1
  have : ‖y - x‖ ≤ 0 := by linarith [norm_nonneg (y - x)]
  exact sub_eq_zero.mp (norm_le_zero_iff.mp this)

theorem unstable {F : E → E} {p : E} {A : E →L[ℝ] E} (hp : F p = p) (h : HasStrictFDerivAt F A p) {v : E} (hv : v ≠ 0)
    (hA : A v = v) :
    ¬ ∃ δ > 0, ∃ r₀ > 0, ∀ r, 0 < r → r ≤ r₀ → ∀ G : E → E, Close F G p r δ → ∃! x, x ∈ Metric.closedBall p r ∧ G x = x := by
  rintro ⟨δ, hδ, r₀, hr₀, H⟩
  obtain ⟨r₁, hr₁, hF⟩ := strict_ball h hδ
  set r := min r₀ r₁ with hrd
  have hr : 0 < r := lt_min hr₀ hr₁
  have hsub : Metric.closedBall p r ⊆ Metric.closedBall p r₁ := Metric.closedBall_subset_closedBall (min_le_right _ _)
  obtain ⟨x, -, hu⟩ := H r hr (min_le_left _ _) (fun x => p + A (x - p)) ⟨fun x hx y hy => by
      have := hF x (hsub hx) y (hsub hy)
      have e : (p + A (x - p) - F x) - (p + A (y - p) - F y) = -(F x - F y - A (x - y)) := by
        simp only [map_sub]; abel
      change ‖(p + A (x - p) - F x) - (p + A (y - p) - F y)‖ ≤ _
      rw [e, norm_neg]; exact this, by simp; positivity⟩
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have e1 := hu p ⟨Metric.mem_closedBall_self hr.le, by simp⟩
  have e2 := hu (p + (r / ‖v‖) • v) ⟨by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
      exact (div_mul_cancel₀ r hnv.ne').le, by
      simp only [add_sub_cancel_left, map_smul, hA]⟩
  have : (r / ‖v‖) • v = 0 := by
    have := e2.trans e1.symm
    simpa using this
  rcases smul_eq_zero.mp this with h0 | h0
  · exact (div_pos hr hnv).ne' h0
  · exact hv h0

end Fixed

theorem birth (r : ℝ) (hr : 0 < r) (e : ℝ) (he : |e| < r ^ 2) :
    {x ∈ Metric.closedBall (0 : ℝ) r | x + x ^ 2 + e = x}.ncard = if 0 < e then 0 else if e = 0 then 1 else 2 := by
  have hiff : ∀ x : ℝ, x + x ^ 2 + e = x ↔ x ^ 2 = -e := fun x => ⟨fun h => by linarith, fun h => by linarith⟩
  split_ifs with h1 h2
  · rw [Set.ncard_eq_zero (Set.Subsingleton.finite (by
      rintro x ⟨_, hx⟩; rw [hiff] at hx; nlinarith [sq_nonneg x]))]
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, hiff]
    intro _ hx; nlinarith [sq_nonneg x]
  · rw [Set.ncard_eq_one]
    refine ⟨0, ?_⟩
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, hx⟩
      rw [hiff, h2, neg_zero] at hx
      exact (pow_eq_zero_iff (two_ne_zero)).mp hx
    · rintro rfl; exact ⟨Metric.mem_closedBall_self hr.le, by rw [h2]; norm_num⟩
  · have h3 : 0 < -e := by
      rcases lt_trichotomy e 0 with h | h | h
      · linarith
      · exact absurd h h2
      · exact absurd h h1
    have hs : 0 < Real.sqrt (-e) := Real.sqrt_pos.mpr h3
    have hsr : Real.sqrt (-e) ≤ r := by
      rw [Real.sqrt_le_left hr.le]; exact (neg_le_abs e).trans he.le
    rw [Set.ncard_eq_two]
    refine ⟨Real.sqrt (-e), -Real.sqrt (-e), by linarith, ?_⟩
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff, hiff, Metric.mem_closedBall, dist_zero_right,
      Real.norm_eq_abs]
    constructor
    · rintro ⟨_, hx⟩
      have : x ^ 2 = Real.sqrt (-e) ^ 2 := by rw [hx, Real.sq_sqrt h3.le]
      exact sq_eq_sq_iff_eq_or_eq_neg.mp this
    · rintro (rfl | rfl)
      · exact ⟨by rwa [abs_of_pos hs], Real.sq_sqrt h3.le⟩
      · exact ⟨by rwa [abs_neg, abs_of_pos hs], by rw [neg_sq, Real.sq_sqrt h3.le]⟩

section Ellipsoid

theorem rot_eq_one {a t : ℝ} (ha : 0 < a) : rot a t = 1 ↔ ∃ n : ℤ, t = n * a := by
  unfold rot
  rw [Complex.exp_eq_one_iff]
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [mul_comm (n : ℂ)] at hn
    have := mul_left_cancel₀ hpi hn
    have h2 : t / a = (n : ℝ) := by exact_mod_cast this
    exact (div_eq_iff ha.ne').mp h2
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    rw [mul_div_cancel_right₀ _ ha.ne']
    push_cast; ring

theorem no_common {a b : ℝ} (hb : 0 < b) (h : Irrational (a / b)) {m n : ℤ} (hn : n ≠ 0) (e : (n : ℝ) * a = m * b) : False := by
  refine h ⟨(m : ℚ) / n, ?_⟩
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  push_cast
  field_simp
  linarith

theorem nat_of_pos {a t : ℝ} (ha : 0 < a) (ht : 0 < t) {n : ℤ} (h : t = n * a) : ∃ k : ℕ, t = k * a := by
  have : 0 < n := by
    by_contra hn
    push Not at hn
    have : (n : ℝ) ≤ 0 := by exact_mod_cast hn
    nlinarith
  refine ⟨n.toNat, ?_⟩
  have e : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg this.le
  rw [e, h]

theorem ellipsoid (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (Irrational (a / b) →
        (∀ z : ℂ × ℂ, z ≠ 0 → ∀ t : ℝ, 0 < t →
          (flow a b t z = z ↔ (z.2 = 0 ∧ ∃ n : ℕ, t = n * a) ∨ (z.1 = 0 ∧ ∃ n : ℕ, t = n * b))) ∧
        (∀ n : ℕ, 0 < n → rot b (n * a) ≠ 1 ∧ rot a (n * b) ≠ 1)) ∧
      (¬ Irrational (a / b) → ∃ T : ℝ, 0 < T ∧ (∀ z, flow a b T z = z) ∧ rot a T = 1 ∧ rot b T = 1) := by
  refine ⟨fun h => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨z, w⟩ hz t ht
    simp only [flow, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hz0 : z = 0
      · have hw : w ≠ 0 := fun hw => hz (by rw [hz0, hw]; rfl)
        obtain ⟨n, hn⟩ := (rot_eq_one hb).mp (mul_right_cancel₀ hw (h2.trans (one_mul w).symm))
        exact Or.inr ⟨hz0, nat_of_pos hb ht hn⟩
      · obtain ⟨n, hn⟩ := (rot_eq_one ha).mp (mul_right_cancel₀ hz0 (h1.trans (one_mul z).symm))
        refine Or.inl ⟨?_, nat_of_pos ha ht hn⟩
        by_contra hw
        obtain ⟨m, hm⟩ := (rot_eq_one hb).mp (mul_right_cancel₀ hw (h2.trans (one_mul w).symm))
        refine no_common hb h (n := n) (m := m) ?_ (hn.symm.trans hm)
        rintro rfl
        simp at hn; linarith
    · rintro (⟨h0, n, hn⟩ | ⟨h0, n, hn⟩)
      · have : rot a t = 1 := (rot_eq_one ha).mpr ⟨n, by exact_mod_cast hn⟩
        exact ⟨by rw [this, one_mul], by rw [h0, mul_zero]⟩
      · have : rot b t = 1 := (rot_eq_one hb).mpr ⟨n, by exact_mod_cast hn⟩
        exact ⟨by rw [h0, mul_zero], by rw [this, one_mul]⟩
  · intro n hn
    constructor
    · intro e
      obtain ⟨m, hm⟩ := (rot_eq_one hb).mp e
      exact no_common hb h (n := n) (m := m) (by exact_mod_cast hn.ne') (by exact_mod_cast hm)
    · intro e
      obtain ⟨m, hm⟩ := (rot_eq_one ha).mp e
      refine no_common hb h (n := m) (m := n) ?_ (by exact_mod_cast hm.symm)
      rintro rfl
      have : (0 : ℝ) < n * b := by positivity
      simp at hm; rcases hm with hm | hm
      · omega
      · linarith
  · intro h
    rw [Irrational, not_not] at h
    obtain ⟨q, hq⟩ := h
    have hq0 : (0 : ℝ) < q := by rw [hq]; positivity
    have hq0' : 0 < q := by exact_mod_cast hq0
    have hden : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
    have e : (q.den : ℝ) * a = q.num * b := by
      have h1 : a = q * b := by rw [hq]; field_simp
      have h2 : (q : ℝ) * q.den = q.num := by exact_mod_cast Rat.mul_den_eq_num q
      rw [h1, ← h2]; ring
    have r1 : rot a (q.den * a) = 1 := (rot_eq_one ha).mpr ⟨q.den, by push_cast; rfl⟩
    have r2 : rot b (q.den * a) = 1 := (rot_eq_one hb).mpr ⟨q.num, e⟩
    exact ⟨q.den * a, by positivity, fun z => by simp [flow, r1, r2], r1, r2⟩

end Ellipsoid

end OMA.P250868

open OMA.P250868 in
theorem OMA.solution : type_of% @OMA.S_mo_250868.main := by
  refine ⟨fun E _ _ _ F p A hp h => ⟨fun hA => stable hp h hA, ?_⟩, birth, ellipsoid⟩
  rintro H ⟨v, hv, hA⟩
  exact unstable hp h hv hA H
