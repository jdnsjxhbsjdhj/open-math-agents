import OMAStatements.S_mo_72446

open OMA.S_mo_72446

namespace OMA.P72446

open WeierstrassCurve.Affine

theorem two_torsion_iff {K : Type} [Field K] [DecidableEq K] (W : WeierstrassCurve.Affine K) (x y : K)
    (h : W.Nonsingular x y) :
    (Point.some x y h + Point.some x y h = 0) ↔ y = W.negY x y := by
  constructor
  · intro h0
    by_contra hy
    rw [Point.add_self_of_Y_ne hy] at h0
    exact Point.some_ne_zero _ h0
  · intro hy
    exact Point.add_self_of_Y_eq hy

theorem two_torsion_card {K : Type} [Field K] [IsAlgClosed K] [DecidableEq K] (W : WeierstrassCurve.Affine K)
    (h2 : (2 : K) ≠ 0) (hΔ : W.Δ ≠ 0) : Nat.card {P : W.Point // P + P = 0} = 4 := by
  have h4 : (4 : K) ≠ 0 := by
    have e : (4 : K) = 2 * 2 := by norm_num
    rw [e]
    exact mul_ne_zero h2 h2
  have ha : (W.twoTorsionPolynomial).a ≠ 0 := h4
  have hd : (W.twoTorsionPolynomial).discr ≠ 0 := by
    rw [WeierstrassCurve.twoTorsionPolynomial_discr]
    have e : (16 : K) = 2 * 2 * (2 * 2) := by norm_num
    rw [e]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h2) (mul_ne_zero h2 h2)) hΔ
  have hcard := Cubic.card_roots_of_discr_ne_zero (φ := RingHom.id K) ha (IsAlgClosed.splits _) hd
  have hmem : ∀ x : K, x ∈ (Cubic.map (RingHom.id K) W.twoTorsionPolynomial).roots.toFinset ↔
      4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ = 0 := by
    intro x
    exact Multiset.mem_toFinset.trans
      (Cubic.mem_roots_iff (P := Cubic.map (RingHom.id K) W.twoTorsionPolynomial)
        (Cubic.ne_zero_of_a_ne_zero ha) x)
  have F1 : ∀ x y : K, 2 * y = -(W.a₁ * x + W.a₃) →
      (W.Equation x y ↔ 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ = 0) := by
    intro x y hy
    rw [WeierstrassCurve.Affine.equation_iff]
    simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
    constructor
    · intro h
      linear_combination (2 * y + (W.a₁ * x + W.a₃)) * hy - 4 * h
    · intro h
      have h5 : 4 * (y ^ 2 + W.a₁ * x * y + W.a₃ * y - (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)) = 0 := by
        linear_combination (2 * y + (W.a₁ * x + W.a₃)) * hy - h
      rcases mul_eq_zero.mp h5 with h6 | h6
      · exact absurd h6 h4
      · exact sub_eq_zero.mp h6
  have F2 : ∀ (x y : K) (h : W.Nonsingular x y),
      (Point.some x y h + Point.some x y h = 0) ↔ 2 * y = -(W.a₁ * x + W.a₃) := by
    intro x y h
    rw [two_torsion_iff]
    simp only [WeierstrassCurve.Affine.negY]
    constructor <;> intro h <;> linear_combination h
  have hy2 : ∀ x : K, 2 * (-(W.a₁ * x + W.a₃) / 2) = -(W.a₁ * x + W.a₃) := by
    intro x
    field_simp
  have hns : ∀ x : K, x ∈ (Cubic.map (RingHom.id K) W.twoTorsionPolynomial).roots.toFinset →
      W.Nonsingular x (-(W.a₁ * x + W.a₃) / 2) := fun x hx =>
    (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp
      ((F1 x _ (hy2 x)).mpr ((hmem x).mp hx))
  have htor : ∀ (x : K) (hx : x ∈ (Cubic.map (RingHom.id K) W.twoTorsionPolynomial).roots.toFinset),
      Point.some x _ (hns x hx) + Point.some x _ (hns x hx) = 0 := fun x hx =>
    (F2 x _ (hns x hx)).mpr (hy2 x)
  let e : Option {x // x ∈ (Cubic.map (RingHom.id K) W.twoTorsionPolynomial).roots.toFinset} →
      {P : W.Point // P + P = 0} := fun o =>
    match o with
    | none => ⟨0, add_zero 0⟩
    | some x => ⟨Point.some x.1 _ (hns x.1 x.2), htor x.1 x.2⟩
  have hinj : Function.Injective e := by
    rintro (_ | ⟨x, hx⟩) (_ | ⟨x', hx'⟩) h
    · rfl
    · have h1 : (0 : W.Point) = Point.some x' _ (hns x' hx') := congrArg Subtype.val h
      exact absurd h1.symm (Point.some_ne_zero _)
    · have h1 : Point.some x _ (hns x hx) = (0 : W.Point) := congrArg Subtype.val h
      exact absurd h1 (Point.some_ne_zero _)
    · have h1 : Point.some x _ (hns x hx) = Point.some x' _ (hns x' hx') := congrArg Subtype.val h
      rw [Point.some.injEq] at h1
      have hxx : x = x' := h1.1
      subst hxx
      rfl
  have hsurj : Function.Surjective e := by
    rintro ⟨P, hP⟩
    rcases P with _ | ⟨x, y, h⟩
    · exact ⟨none, rfl⟩
    · have hy : 2 * y = -(W.a₁ * x + W.a₃) := (F2 x y h).mp hP
      have hx : x ∈ (Cubic.map (RingHom.id K) W.twoTorsionPolynomial).roots.toFinset :=
        (hmem x).mpr ((F1 x y hy).mp h.1)
      have hyy : y = -(W.a₁ * x + W.a₃) / 2 := mul_left_cancel₀ h2 (hy.trans (hy2 x).symm)
      subst hyy
      exact ⟨some ⟨x, hx⟩, rfl⟩
  have h3 : Nat.card {x // x ∈ (Cubic.map (RingHom.id K) W.twoTorsionPolynomial).roots.toFinset} = 3 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    exact hcard
  rw [← Nat.card_congr (Equiv.ofBijective e ⟨hinj, hsurj⟩), Finite.card_option, h3]

end OMA.P72446

open OMA.P72446 WeierstrassCurve.Affine in
theorem OMA.solution : type_of% @OMA.S_mo_72446.main := by
  refine ⟨?_, fun K _ _ _ W h2 hΔ => two_torsion_card W h2 hΔ⟩
  intro K _ _ _ _ t ht
  have h2 : (2 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 2
  have hneg : ∀ x y : K, (curve K t).negY x y = y + t * x + 1 := by
    intro x y
    simp only [WeierstrassCurve.Affine.negY, curve]
    linear_combination (-y - t * x - 1) * h2
  have heq : ∀ x y : K, (curve K t).Equation x y ↔ y ^ 2 + t * x * y + y = x ^ 3 := by
    intro x y
    rw [WeierstrassCurve.Affine.equation_iff]
    simp only [curve]
    constructor <;> intro h <;> linear_combination h
  constructor
  · have hΔ : (curve K t).Δ = t ^ 3 - 1 := by
      simp only [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
        WeierstrassCurve.b₈]
      linear_combination (-13 : K) * h2
    rw [hΔ]
    exact sub_ne_zero.mpr ht
  · by_cases ht0 : t = 0
    · rw [if_pos ht0, Nat.card_eq_one_iff_exists]
      refine ⟨⟨0, add_zero 0⟩, ?_⟩
      rintro ⟨P, hP⟩
      apply Subtype.ext
      rcases P with _ | ⟨x, y, h⟩
      · rfl
      · exfalso
        rw [two_torsion_iff, hneg, ht0] at hP
        have h1 : (1 : K) = 0 := by linear_combination (-1 : K) * hP
        exact one_ne_zero h1
    · rw [if_neg ht0, Nat.card_eq_two_iff]
      obtain ⟨y0, hy0⟩ := IsAlgClosed.exists_pow_nat_eq (t⁻¹ ^ 3) (n := 2) (by norm_num)
      have htx : t * t⁻¹ = 1 := mul_inv_cancel₀ ht0
      have hE : (curve K t).Equation t⁻¹ y0 := by
        rw [heq]
        linear_combination hy0 + y0 * htx + y0 * h2
      have hN : (curve K t).Nonsingular t⁻¹ y0 := by
        rw [WeierstrassCurve.Affine.nonsingular_iff']
        refine ⟨hE, Or.inl ?_⟩
        simp only [curve]
        intro hc
        apply ht
        have hy : y0 = t⁻¹ ^ 3 := by
          linear_combination t⁻¹ * hc - y0 * htx + t⁻¹ ^ 3 * h2
        have h6 : t⁻¹ ^ 3 * (t⁻¹ ^ 3 - 1) = 0 := by
          rw [hy] at hy0
          linear_combination hy0
        rcases mul_eq_zero.mp h6 with h7 | h7
        · exact absurd ((pow_eq_zero_iff (n := 3) (by norm_num)).mp h7) (inv_ne_zero ht0)
        · linear_combination (-(t ^ 3)) * h7 + (t ^ 2 * t⁻¹ ^ 2 + t * t⁻¹ + 1) * htx
      have hP1 : Point.some t⁻¹ y0 hN + Point.some t⁻¹ y0 hN = 0 := by
        rw [two_torsion_iff, hneg]
        linear_combination (-1 : K) * htx - h2
      refine ⟨⟨0, add_zero 0⟩, ⟨_, hP1⟩, ?_, ?_⟩
      · intro h
        exact Point.some_ne_zero hN (congrArg Subtype.val h).symm
      · apply Set.eq_univ_of_forall
        rintro ⟨P, hP⟩
        rcases P with _ | ⟨x, y, h⟩
        · exact Set.mem_insert _ _
        · right
          rw [Set.mem_singleton_iff]
          apply Subtype.ext
          have hP' := hP
          rw [two_torsion_iff, hneg] at hP'
          have h1 : t * x = 1 := by linear_combination (-1 : K) * hP' - h2
          have hx : x = t⁻¹ := by linear_combination t⁻¹ * h1 - x * htx
          subst hx
          have hEq := (heq _ _).mp h.1
          have h3 : (y - y0) ^ 2 = 0 := by
            linear_combination hEq + hy0 - y * htx + (-(y * y0) - y + t⁻¹ ^ 3) * h2
          have hy : y = y0 := sub_eq_zero.mp ((pow_eq_zero_iff (n := 2) (by norm_num)).mp h3)
          subst hy
          rfl
