import OMAStatements.S_mo_145458

open OMA.S_mo_145458

namespace OMA.P145458

variable {A : Type} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
  {K : Type} [Field K] [Algebra A K] [IsFractionRing A K] {x y : A}

theorem hartogs (hxy : IsRelPrime x y) (f : K) (hx : RegAway x f) (hy : RegAway y f) :
    ∃ c : A, algebraMap A K c = f := by
  obtain ⟨a, m, ha⟩ := hx
  obtain ⟨b, n, hb⟩ := hy
  by_cases hx0 : x = 0
  · have hyu : IsUnit y := hxy (hx0 ▸ dvd_zero y) dvd_rfl
    obtain ⟨u, hu⟩ := hyu.exists_left_inv
    refine ⟨b * u ^ n, ?_⟩
    have e : algebraMap A K y ^ n * algebraMap A K u ^ n = 1 := by
      rw [← mul_pow, ← map_mul, mul_comm y u, hu, map_one, one_pow]
    rw [map_mul, ← hb, map_pow, mul_assoc, e, mul_one]
  · have hinj := IsFractionRing.injective A K
    have e : a * y ^ n = b * x ^ m := by
      apply hinj
      rw [map_mul, map_mul, map_pow, map_pow, ← ha, ← hb]
      ring
    have hd : x ^ m ∣ a :=
      (hxy.pow (m := m) (n := n)).dvd_of_dvd_mul_right ⟨b, by rw [e]; ring⟩
    obtain ⟨c, hc⟩ := hd
    refine ⟨c, ?_⟩
    have hx0' : algebraMap A K x ≠ 0 := fun h => hx0 (hinj (by rw [h, map_zero]))
    apply mul_right_cancel₀ (pow_ne_zero m hx0')
    rw [ha, hc, map_mul, map_pow, mul_comm]

/-- An element of `A` whose inverse is regular on D(x) divides a power of `x`. -/
theorem dvd_pow_of_inv (c : A) (hc : algebraMap A K c ≠ 0) (h : RegAway x (algebraMap A K c)⁻¹) :
    ∃ m : ℕ, c ∣ x ^ m := by
  obtain ⟨a, m, ha⟩ := h
  refine ⟨m, a, ?_⟩
  apply IsFractionRing.injective A K
  rw [map_mul, map_pow, ← ha]
  field_simp

theorem unit_of (hxy : IsRelPrime x y) (c : A) (hc : algebraMap A K c ≠ 0)
    (hx : RegAway x (algebraMap A K c)⁻¹) (hy : RegAway y (algebraMap A K c)⁻¹) : IsUnit c := by
  obtain ⟨m, hm⟩ := dvd_pow_of_inv c hc hx
  obtain ⟨n, hn⟩ := dvd_pow_of_inv c hc hy
  exact (hxy.pow (m := m) (n := n)) hm hn

theorem curve (hxy : IsRelPrime x y) (W : WeierstrassCurve K) (hx : EllAway x W) (hy : EllAway y W) :
    ∃! W₀ : WeierstrassCurve A, W₀.map (algebraMap A K) = W ∧ IsUnit W₀.Δ := by
  obtain ⟨x1, x2, x3, x4, x6, hΔ, xΔ⟩ := hx
  obtain ⟨y1, y2, y3, y4, y6, -, yΔ⟩ := hy
  obtain ⟨c1, h1⟩ := hartogs hxy _ x1 y1
  obtain ⟨c2, h2⟩ := hartogs hxy _ x2 y2
  obtain ⟨c3, h3⟩ := hartogs hxy _ x3 y3
  obtain ⟨c4, h4⟩ := hartogs hxy _ x4 y4
  obtain ⟨c6, h6⟩ := hartogs hxy _ x6 y6
  have hW : (⟨c1, c2, c3, c4, c6⟩ : WeierstrassCurve A).map (algebraMap A K) = W := by
    ext
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h6
  have hD : algebraMap A K (⟨c1, c2, c3, c4, c6⟩ : WeierstrassCurve A).Δ = W.Δ := by
    rw [← WeierstrassCurve.map_Δ, hW]
  refine ⟨⟨c1, c2, c3, c4, c6⟩, ⟨hW, ?_⟩, ?_⟩
  · apply unit_of (K := K) hxy
    · rw [hD]; exact hΔ
    · rw [hD]; exact xΔ
    · rw [hD]; exact yΔ
  · rintro W' ⟨hW', -⟩
    exact WeierstrassCurve.map_injective (IsFractionRing.injective A K) (hW'.trans hW.symm)

theorem change (hxy : IsRelPrime x y) (W₀ W₁ : WeierstrassCurve A) (C : WeierstrassCurve.VariableChange K)
    (hx : ChangeAway x C) (hy : ChangeAway y C)
    (h : C • W₀.map (algebraMap A K) = W₁.map (algebraMap A K)) :
    ∃! C₀ : WeierstrassCurve.VariableChange A, C₀.map (algebraMap A K) = C ∧ C₀ • W₀ = W₁ := by
  have hinj := IsFractionRing.injective A K
  obtain ⟨xu, xv, xr, xs, xt⟩ := hx
  obtain ⟨yu, yv, yr, ys, yt⟩ := hy
  obtain ⟨u, hu⟩ := hartogs hxy _ xu yu
  obtain ⟨v, hv⟩ := hartogs hxy _ xv yv
  obtain ⟨r, hr⟩ := hartogs hxy _ xr yr
  obtain ⟨s, hs⟩ := hartogs hxy _ xs ys
  obtain ⟨t, ht⟩ := hartogs hxy _ xt yt
  have huv : u * v = 1 := by
    apply hinj
    rw [map_mul, hu, hv, map_one, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hvu : v * u = 1 := by rw [mul_comm, huv]
  have hC : (⟨⟨u, v, huv, hvu⟩, r, s, t⟩ : WeierstrassCurve.VariableChange A).map (algebraMap A K) = C := by
    ext
    · exact hu
    · exact hr
    · exact hs
    · exact ht
  refine ⟨⟨⟨u, v, huv, hvu⟩, r, s, t⟩, ⟨hC, ?_⟩, ?_⟩
  · apply WeierstrassCurve.map_injective hinj
    beta_reduce
    rw [← WeierstrassCurve.map_variableChange, hC, h]
  · rintro C' ⟨hC', -⟩
    exact WeierstrassCurve.VariableChange.map_injective hinj (hC'.trans hC.symm)

theorem no_summand (hxy : IsRelPrime x y) (hne : ¬ ∃ c d : A, c * x + d * y = 1) :
    ¬ ∃ a b : A, (∃ c d : A, c * a + d * b = 1) ∧ a * y = b * x := by
  rintro ⟨a, b, ⟨c, d, hcd⟩, hab⟩
  by_cases hx0 : x = 0
  · have hyu : IsUnit y := hxy (hx0 ▸ dvd_zero y) dvd_rfl
    obtain ⟨u, hu⟩ := hyu.exists_left_inv
    exact hne ⟨0, u, by rw [zero_mul, zero_add, hu]⟩
  · have hd : x ∣ a := hxy.dvd_of_dvd_mul_right ⟨b, by rw [hab]; ring⟩
    obtain ⟨e, he⟩ := hd
    have hb : b = e * y := by
      apply mul_right_cancel₀ hx0
      rw [← hab, he]; ring
    exact hne ⟨c * e, d * e, by rw [← hcd, he, hb]; ring⟩

end OMA.P145458

open OMA.P145458 in
theorem OMA.solution : type_of% @OMA.S_mo_145458.main := by
  intro A _ _ _ K _ _ _ x y hxy
  exact ⟨fun f hx hy => hartogs hxy f hx hy, fun W hx hy => curve hxy W hx hy,
    fun W₀ W₁ C hx hy h => change hxy W₀ W₁ C hx hy h, fun hne => no_summand hxy hne⟩
