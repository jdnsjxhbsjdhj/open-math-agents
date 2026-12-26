import OMAStatements.S_mo_292426

open OMA.S_mo_292426

namespace OMAaux292426

lemma rank_pow (M : Type) [AddCommGroup M] (g : ℕ) :
    Module.rank ℤ (Fin g → M) = g * Module.rank ℤ M := by
  induction g with
  | zero => simp
  | succ g ih =>
    let f : (Fin (g + 1) → M) →ₗ[ℤ] (Fin g → M) := LinearMap.funLeft ℤ M Fin.succ
    have hf : Function.Surjective f := fun v => ⟨Fin.cons 0 v, by
      funext i; simp [f, LinearMap.funLeft_apply]⟩
    let h : LinearMap.ker f →ₗ[ℤ] M := (LinearMap.proj 0).comp (LinearMap.ker f).subtype
    have hh : Function.Bijective h := by
      constructor
      · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        rintro ⟨v, hv⟩ h0
        apply Subtype.ext
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact h0
        · exact congrFun (LinearMap.mem_ker.mp hv) j
      · intro m
        refine ⟨⟨Fin.cons m 0, ?_⟩, ?_⟩
        · rw [LinearMap.mem_ker]
          funext i
          simp [f, LinearMap.funLeft_apply]
        · simp [h]
    rw [LinearMap.rank_eq_of_surjective hf, ih, (LinearEquiv.ofBijective h hh).rank_eq]
    push_cast
    ring

/-- y^2 = x^3 + u x + u^2 with the point of abscissa 1/4 -/
def Eu (u : ℤ) : WeierstrassCurve ℚ := ⟨0, 0, 0, u, (u : ℚ) ^ 2⟩

lemma Eu_delta (u : ℤ) : (Eu u).Δ = -16 * (u : ℚ) ^ 3 * (4 + 27 * u) := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, Eu]
  ring

lemma Eu_c4 (u : ℤ) : (Eu u).c₄ = -48 * (u : ℚ) := by
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, Eu]
  ring

lemma Eu_eq (u : ℤ) (x y : ℚ) (h : (Eu u).toAffine.Nonsingular x y) :
    y ^ 2 = x ^ 3 + u * x + (u : ℚ) ^ 2 := by
  have := (WeierstrassCurve.Affine.equation_iff _ _).mp h.1
  simp only [Eu] at this
  linarith

lemma dbl (u : ℤ) (x y : ℚ) (h : (Eu u).toAffine.Nonsingular x y) (hy : y ≠ 0) :
    ∃ (x' y' : ℚ) (h' : (Eu u).toAffine.Nonsingular x' y'),
      WeierstrassCurve.Affine.Point.some x y h + WeierstrassCurve.Affine.Point.some x y h =
        WeierstrassCurve.Affine.Point.some x' y' h' ∧
      x' * (4 * y ^ 2) = (3 * x ^ 2 + u) ^ 2 - 8 * x * y ^ 2 := by
  have hne : y ≠ (Eu u).toAffine.negY x y := by
    simp only [WeierstrassCurve.Affine.negY, Eu]
    intro hc
    apply hy
    linarith
  refine ⟨_, _, _, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hne, ?_⟩
  rw [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_Y_ne rfl hne]
  simp only [WeierstrassCurve.Affine.negY, Eu]
  have h2 : y - (-y - 0 * x - 0) = 2 * y := by ring
  rw [h2]
  field_simp
  ring

/-- the abscissa of P has 2-adic valuation -2k -/
def Lev (u : ℤ) (k : ℕ) (P : (Eu u).toAffine.Point) : Prop :=
  ∃ (x y : ℚ) (h : (Eu u).toAffine.Nonsingular x y) (A B : ℤ), Odd A ∧ Odd B ∧
    P = WeierstrassCurve.Affine.Point.some x y h ∧ x * (4 ^ k * B) = A

lemma lev_step (u : ℤ) (k : ℕ) (hk : 1 ≤ k) (P : (Eu u).toAffine.Point) (hP : Lev u k P) :
    Lev u (k + 1) (P + P) := by
  obtain ⟨x, y, h, A, B, hA, hB, rfl, hx⟩ := hP
  have hB0 : (B : ℚ) ≠ 0 := by
    intro h0
    rw [Int.cast_eq_zero.mp h0] at hB
    simp at hB
  let q : ℤ := 4 ^ k * B
  have hqe : Even q := by
    apply Even.mul_right
    exact Even.pow_of_ne_zero (by decide) (by omega)
  have hq : (q : ℚ) = 4 ^ k * B := by simp [q]
  have hq0 : (q : ℚ) ≠ 0 := by rw [hq]; positivity
  rw [← hq] at hx
  let D : ℤ := A ^ 3 + q * (u * A * q + u ^ 2 * q ^ 2)
  have hD : Odd D := hA.pow.add_even (hqe.mul_right _)
  have hDne : (D : ℚ) ≠ 0 := by
    intro h0
    rw [Int.cast_eq_zero.mp h0] at hD
    simp at hD
  let A' : ℤ := A ^ 4 + q * (-2 * u * A ^ 2 * q - 8 * u ^ 2 * A * q ^ 2 + u ^ 2 * q ^ 3)
  have hA' : Odd A' := hA.pow.add_even (hqe.mul_right _)
  have hyy := Eu_eq u x y h
  have hD2 : y ^ 2 * (q : ℚ) ^ 3 = D := by
    rw [hyy]
    simp only [D]
    push_cast
    rw [← hx]
    ring
  have hy : y ≠ 0 := by
    intro h0
    apply hDne
    rw [← hD2, h0]
    ring
  obtain ⟨x', y', h', hadd, hx'⟩ := dbl u x y h hy
  refine ⟨x', y', h', A', B * D, hA', hB.mul hD, hadd, ?_⟩
  have e1 : (4 : ℚ) ^ (k + 1) * ((B * D : ℤ) : ℚ) = 4 * q * D := by
    rw [hq]; push_cast; ring
  rw [e1, ← hD2]
  have e2 : x' * (4 * q * (y ^ 2 * (q : ℚ) ^ 3)) = (x' * (4 * y ^ 2)) * (q : ℚ) ^ 4 := by ring
  rw [e2, hx', hyy]
  simp only [A']
  push_cast
  rw [← hx]
  ring

lemma lev_iter (u : ℤ) (P : (Eu u).toAffine.Point) (hP : Lev u 1 P) (n : ℕ) :
    Lev u (n + 1) ((2 ^ n) • P) := by
  induction n with
  | zero => simpa using hP
  | succ n ih =>
    have := lev_step u (n + 1) (by omega) _ ih
    rwa [← two_nsmul, smul_smul, ← pow_succ'] at this

lemma lev_unique (u : ℤ) (k l : ℕ) (hkl : k < l) (P : (Eu u).toAffine.Point)
    (h1 : Lev u k P) (h2 : Lev u l P) : False := by
  obtain ⟨x, y, h, A, B, hA, hB, hP, hx⟩ := h1
  obtain ⟨x', y', h', A', B', hA', hB', hP', hx'⟩ := h2
  rw [hP] at hP'
  obtain ⟨rfl, rfl⟩ : x = x' ∧ y = y' := by simpa using hP'
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hkl
  have e : (A : ℚ) * (4 ^ (m + 1) * B') = A' * B := by
    rw [← hx, ← hx']
    ring
  have e' : A * (4 ^ (m + 1) * B') = A' * B := by exact_mod_cast e
  have hodd : Odd (A' * B) := hA'.mul hB
  rw [← e', Int.odd_mul, Int.odd_mul] at hodd
  have : ¬ Odd ((4 : ℤ) ^ (m + 1)) := by
    rw [Int.not_odd_iff_even]
    exact Even.pow_of_ne_zero (by decide) (by omega)
  exact this hodd.2.1

lemma not_fin (u : ℤ) (P : (Eu u).toAffine.Point) (hP : Lev u 1 P) : ¬ IsOfFinAddOrder P := by
  intro hfin
  have hinj : Function.Injective fun n : ℕ => (2 ^ n) • P := by
    intro a b hab
    have hab' : (2 ^ a) • P = (2 ^ b) • P := hab
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact lev_unique u _ _ (Nat.succ_lt_succ hlt) _ (lev_iter u P hP a)
        (hab' ▸ lev_iter u P hP b)
    · exact lev_unique u _ _ (Nat.succ_lt_succ hlt) _ (lev_iter u P hP b)
        (hab' ▸ lev_iter u P hP a)
  have hf : (Set.range fun n : ℕ => (2 ^ n) • P).Finite := by
    refine (hfin.finite_multiples).subset ?_
    rintro _ ⟨n, rfl⟩
    exact ⟨2 ^ n, rfl⟩
  exact Set.infinite_range_of_injective hinj hf

lemma one_le_rank (u : ℤ) (hu : 0 < u) : 1 ≤ Module.rank ℤ (Eu u).toAffine.Point := by
  have huq : (0 : ℚ) < u := Int.cast_pos.mpr hu
  have hΔ : (Eu u).toAffine.Δ ≠ 0 := by
    change (Eu u).Δ ≠ 0
    rw [Eu_delta]
    have : (0 : ℚ) < 4 + 27 * u := by positivity
    have h3 : (u : ℚ) ^ 3 ≠ 0 := by positivity
    exact mul_ne_zero (mul_ne_zero (by norm_num) h3) this.ne'
  have heq : (Eu u).toAffine.Equation (1 / 4) (1 / 8 + u) := by
    rw [WeierstrassCurve.Affine.equation_iff]
    simp only [Eu]
    ring
  have hns := (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp heq
  have hlev : Lev u 1 (WeierstrassCurve.Affine.Point.some _ _ hns) :=
    ⟨_, _, hns, 1, 1, odd_one, odd_one, rfl, by norm_num⟩
  have hnf := not_fin u _ hlev
  rw [Module.one_le_rank_iff]
  refine ⟨LinearMap.toSpanSingleton ℤ _ (WeierstrassCurve.Affine.Point.some _ _ hns), ?_⟩
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro m hm
  rw [LinearMap.toSpanSingleton_apply] at hm
  by_contra hm0
  exact hnf (isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨m, hm0, hm⟩)

lemma inf : {j : ℚ | ∃ (E : WeierstrassCurve ℚ) (_ : E.IsElliptic),
      E.j = j ∧ 1 ≤ Module.rank ℤ E.toAffine.Point}.Infinite := by
  let f : ℕ → ℚ := fun n => 6912 / (4 + 27 * ((n : ℚ) + 1))
  have hf : Function.Injective f := by
    intro a b hab
    simp only [f] at hab
    have ha : (4 + 27 * ((a : ℚ) + 1)) ≠ 0 := by positivity
    have hb : (4 + 27 * ((b : ℚ) + 1)) ≠ 0 := by positivity
    rw [div_eq_div_iff ha hb] at hab
    have : (a : ℚ) = b := by linarith
    exact_mod_cast this
  refine Set.infinite_of_injective_forall_mem hf fun n => ?_
  have hu : (0 : ℤ) < (n : ℤ) + 1 := by positivity
  have hn : ((((n : ℤ) + 1 : ℤ)) : ℚ) = (n : ℚ) + 1 := by push_cast; ring
  have hp : ((n : ℚ) + 1) ≠ 0 := by positivity
  have hq : (4 + 27 * ((n : ℚ) + 1)) ≠ 0 := by positivity
  have hE : (Eu ((n : ℤ) + 1)).IsElliptic := by
    refine ⟨?_⟩
    rw [Eu_delta, hn, isUnit_iff_ne_zero]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hp)) hq
  refine ⟨Eu ((n : ℤ) + 1), hE, ?_, one_le_rank _ hu⟩
  rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', Eu_delta, Eu_c4, hn]
  simp only [f]
  field_simp
  norm_num

end OMAaux292426

open OMAaux292426 in
theorem OMA.solution : type_of% @OMA.S_mo_292426.main := by
  have h1 : ∀ (E : WeierstrassCurve ℚ) (g : ℕ),
      powerRank E g = g * Module.rank ℤ E.toAffine.Point := fun E g => rank_pow _ g
  have h3 : ∀ g : ℕ, {j : ℚ | ∃ (E : WeierstrassCurve ℚ) (_ : E.IsElliptic),
      E.j = j ∧ (g : Cardinal) ≤ powerRank E g}.Infinite := by
    intro g
    refine inf.mono ?_
    rintro j ⟨E, hE, hj, hr⟩
    refine ⟨E, hE, hj, ?_⟩
    rw [h1]
    exact le_mul_of_one_le_right zero_le hr
  refine ⟨h1, inf, h3, fun g N hfin => ?_⟩
  by_contra hlt
  refine h3 g (hfin.subset ?_)
  rintro j ⟨E, hE, hj, hr⟩
  exact ⟨E, hE, hj, lt_of_lt_of_le (Nat.cast_lt.mpr (not_le.mp hlt)) hr⟩
