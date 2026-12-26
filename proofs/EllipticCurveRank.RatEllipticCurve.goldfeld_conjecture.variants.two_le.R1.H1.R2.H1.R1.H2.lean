import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R2_H1_R1
import Mathlib

-- Credit: @ordinarybob

/-!
Abelian group cardinality identity for the 16-descent quotient under the absence of 4-torsion,
combined with the 2-torsion bijection between an elliptic curve over `ℚ` and its nonzero
quadratic twist.

1. For any `AddCommGroup M` in which `4 • P = 0 → 2 • P = 0`, we also have `8 • P = 0 → 2 • P = 0`.
   The map `x + 2M ↦ 8x + 16M` defines a surjective homomorphism `M ⧸ 2M →+ 8(M ⧸ 16M)` whose
   kernel is canonically isomorphic to `M[2]`, yielding a bijection `M ⧸ 2M ≃ 8(M ⧸ 16M) × M[2]`
   and hence `Nat.card (8(M ⧸ 16M)) * Nat.card M[2] = Nat.card (M ⧸ 2M)`.
2. For any `E : RatEllipticCurve` and nonzero `d : ℤ` (in particular `Squarefree a` implies
   `(a : ℤ) ≠ 0`), the affine 2-torsion points of `E.toWeierstrass` and `E.quadraticTwist d` are
   exactly `.zero` and `.some x 0`, and scaling `x ↦ d * x` gives a bijection between their
   2-torsion subgroups.
-/

namespace GoldfeldH2

open EllipticCurveRank WeierstrassCurve

private lemma two_nsmul_eq_zero_of_eight_nsmul_eq_zero
    {M : Type*} [AddCommGroup M]
    (h4 : ∀ P : M, (4 : ℕ) • P = 0 → (2 : ℕ) • P = 0)
    {P : M} (h8 : (8 : ℕ) • P = 0) : (2 : ℕ) • P = 0 := by
  have h42 : (4 : ℕ) • ((2 : ℕ) • P) = 0 := by
    rw [← mul_nsmul]
    exact h8
  have h22 : (2 : ℕ) • ((2 : ℕ) • P) = 0 := h4 ((2 : ℕ) • P) h42
  have h4P : (4 : ℕ) • P = 0 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, mul_nsmul]
    exact h22
  exact h4 P h4P

private lemma card_eight_mul_ker_two_eq
    (M : Type*) [AddCommGroup M]
    (h4 : ∀ P : M, (4 : ℕ) • P = 0 → (2 : ℕ) • P = 0) :
    let Q := M ⧸ LinearMap.range ((16 : ℤ) • (LinearMap.id : M →ₗ[ℤ] M))
    Nat.card (LinearMap.range ((8 : ℤ) • (LinearMap.id : Q →ₗ[ℤ] Q))) *
      Nat.card (nsmulAddMonoidHom (α := M) 2).ker =
      Nat.card (M ⧸ (nsmulAddMonoidHom (α := M) 2).range) := by
  intro Q
  let R16 : Submodule ℤ M := LinearMap.range ((16 : ℤ) • (LinearMap.id : M →ₗ[ℤ] M))
  let T8 : Submodule ℤ Q := LinearMap.range ((8 : ℤ) • (LinearMap.id : Q →ₗ[ℤ] Q))
  let R2 : AddSubgroup M := (nsmulAddMonoidHom (α := M) 2).range
  let K2 : AddSubgroup M := (nsmulAddMonoidHom (α := M) 2).ker
  let G2 := M ⧸ R2
  let ψ : M →+ T8 :=
    { toFun := fun x => ⟨(8 : ℤ) • R16.mkQ x, ⟨R16.mkQ x, rfl⟩⟩
      map_zero' := by ext; simp
      map_add' := fun x y => by ext; simp [smul_add] }
  have hR2_le : R2 ≤ ψ.ker := by
    rintro x ⟨y, rfl⟩
    rw [AddMonoidHom.mem_ker]
    ext
    change (8 : ℤ) • R16.mkQ ((2 : ℕ) • y) = 0
    rw [← natCast_zsmul, ← map_zsmul, ← mul_smul]
    change Submodule.Quotient.mk ((16 : ℤ) • y) = (0 : M ⧸ R16)
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨y, rfl⟩
  let φ : G2 →+ T8 := QuotientAddGroup.lift R2 ψ hR2_le
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨_, ⟨q, rfl⟩⟩
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective R16 q
    exact ⟨QuotientAddGroup.mk x, rfl⟩
  let ι : K2 →+ φ.ker :=
    { toFun := fun ⟨x, hx⟩ => ⟨QuotientAddGroup.mk x, by
        rw [AddMonoidHom.mem_ker]
        ext
        change (8 : ℤ) • R16.mkQ x = 0
        have hx2 : (2 : ℕ) • x = 0 := hx
        have hx8 : (8 : ℤ) • x = 0 := by
          have : (8 : ℤ) • x = (4 : ℤ) • ((2 : ℕ) • x) := by
            rw [← natCast_zsmul, ← mul_smul]
            norm_num
          rw [this, hx2, smul_zero]
        rw [← map_zsmul, hx8, map_zero]⟩
      map_zero' := by ext; rfl
      map_add' := fun a b => by ext; rfl }
  have hι_bij : Function.Bijective ι := by
    constructor
    · intro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      have hmk : (QuotientAddGroup.mk x : G2) = QuotientAddGroup.mk y :=
        congrArg Subtype.val hxy
      rw [QuotientAddGroup.eq] at hmk
      obtain ⟨w, hw⟩ := hmk
      have h2w : (2 : ℕ) • w = -x + y := hw
      have h4w : (4 : ℕ) • w = 0 := by
        have h1 : (4 : ℕ) • w = (2 : ℕ) • ((2 : ℕ) • w) := by
          rw [← mul_nsmul]
        rw [h1, h2w, smul_add, smul_neg]
        have hx0 : (2 : ℕ) • x = 0 := hx
        have hy0 : (2 : ℕ) • y = 0 := hy
        rw [hx0, hy0, neg_zero, add_zero]
      have h2w0 : (2 : ℕ) • w = 0 := h4 w h4w
      have hxy0 : -x + y = 0 := h2w.symm.trans h2w0
      exact Subtype.ext (neg_add_eq_zero.mp hxy0)
    · rintro ⟨g, hg⟩
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective g
      have hφx : (8 : ℤ) • R16.mkQ x = 0 := congrArg Subtype.val hg
      rw [← map_zsmul] at hφx
      have h8mem : (8 : ℤ) • x ∈ R16 := (Submodule.Quotient.mk_eq_zero R16).mp hφx
      obtain ⟨y, hy⟩ := h8mem
      change (16 : ℤ) • y = (8 : ℤ) • x at hy
      let z : M := x - (2 : ℤ) • y
      have h8z : (8 : ℕ) • z = 0 := by
        rw [← natCast_zsmul]
        change (8 : ℤ) • (x - (2 : ℤ) • y) = 0
        rw [smul_sub, ← mul_smul]
        norm_num
        rw [hy, sub_self]
      have h2z : (2 : ℕ) • z = 0 := two_nsmul_eq_zero_of_eight_nsmul_eq_zero h4 h8z
      refine ⟨⟨z, h2z⟩, Subtype.ext ?_⟩
      change (QuotientAddGroup.mk z : G2) = QuotientAddGroup.mk x
      rw [QuotientAddGroup.eq]
      refine ⟨y, ?_⟩
      change (2 : ℕ) • y = -z + x
      dsimp only [z]
      rw [← natCast_zsmul]
      abel
  let eKer : K2 ≃ φ.ker := Equiv.ofBijective ι hι_bij
  let eQuot : (G2 ⧸ φ.ker) ≃ T8 :=
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hφ_surj).toEquiv
  let eProd : G2 ≃ (G2 ⧸ φ.ker) × φ.ker :=
    { toFun := fun g =>
        (QuotientAddGroup.mk g,
         ⟨-(QuotientAddGroup.mk g : G2 ⧸ φ.ker).out + g,
          QuotientAddGroup.eq.mp (Quotient.out_eq (QuotientAddGroup.mk g : G2 ⧸ φ.ker))⟩)
      invFun := fun p => p.1.out + p.2.1
      left_inv := fun g => by simp
      right_inv := fun ⟨q, ⟨k, hk⟩⟩ => by
        have hq : (QuotientAddGroup.mk (q.out + k) : G2 ⧸ φ.ker) = q := by
          have h1 : (QuotientAddGroup.mk (q.out + k) : G2 ⧸ φ.ker) =
              QuotientAddGroup.mk q.out := by
            rw [QuotientAddGroup.eq]
            simpa using hk
          exact h1.trans (Quotient.out_eq q)
        ext
        · exact hq
        · simp [hq] }
  have eFinal : G2 ≃ T8 × K2 := eProd.trans (Equiv.prodCongr eQuot eKer.symm)
  rw [Nat.card_congr eFinal, Nat.card_prod]

private lemma two_nsmul_eq_zero_iff_y_eq_zero
    {W : WeierstrassCurve.Affine ℚ} (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0)
    (x y : ℚ) (h : W.Nonsingular x y) :
    (2 : ℕ) • (WeierstrassCurve.Affine.Point.some x y h) = 0 ↔ y = 0 := by
  rw [two_nsmul, add_eq_zero_iff_eq_neg]
  change WeierstrassCurve.Affine.Point.some x y h =
    WeierstrassCurve.Affine.Point.some x (W.negY x y) _ ↔ y = 0
  simp only [WeierstrassCurve.Affine.Point.some.injEq, true_and,
    WeierstrassCurve.Affine.negY, ha1, ha3, zero_mul, sub_zero]
  constructor <;> intro hy <;> linarith

private lemma twist_two_torsion_equiv
    (E : RatEllipticCurve) {d : ℤ} (hd : d ≠ 0) :
    Nonempty ((nsmulAddMonoidHom (α := E.toWeierstrass.Point) 2).ker ≃
      (nsmulAddMonoidHom (α := (E.quadraticTwist d).Point) 2).ker) := by
  have hdQ : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd
  let W := E.toWeierstrass
  let Wt := E.quadraticTwist d
  have hWa1 : W.a₁ = 0 := rfl
  have hWa3 : W.a₃ = 0 := rfl
  have hWta1 : Wt.a₁ = 0 := rfl
  have hWta3 : Wt.a₃ = 0 := rfl
  have hEq_fwd : ∀ x : ℚ, W.Equation x 0 → Wt.Equation ((d : ℚ) * x) 0 := by
    intro x hx
    rw [WeierstrassCurve.Affine.equation_iff] at hx ⊢
    dsimp [W, Wt, RatEllipticCurve.toWeierstrass, RatEllipticCurve.quadraticTwist] at hx ⊢
    linear_combination (d : ℚ) ^ 3 * hx
  have hNs_fwd : ∀ x : ℚ, W.Nonsingular x 0 → Wt.Nonsingular ((d : ℚ) * x) 0 := by
    intro x hx
    rw [WeierstrassCurve.Affine.nonsingular_iff] at hx ⊢
    refine ⟨hEq_fwd x hx.1, ?_⟩
    rcases hx.2 with hxX | hxY
    · left
      intro h0
      apply hxX
      dsimp [W, Wt, RatEllipticCurve.toWeierstrass, RatEllipticCurve.quadraticTwist] at h0 ⊢
      have hmul : (d : ℚ) ^ 2 * (3 * x ^ 2 + (E.A : ℚ)) = 0 := by linear_combination -h0
      have hz : 3 * x ^ 2 + (E.A : ℚ) = 0 :=
        (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hdQ)
      linear_combination -hz
    · exfalso
      apply hxY
      dsimp [W, RatEllipticCurve.toWeierstrass]
      ring
  have hEq_bwd : ∀ x : ℚ, Wt.Equation x 0 → W.Equation (x / (d : ℚ)) 0 := by
    intro x hx
    rw [WeierstrassCurve.Affine.equation_iff] at hx ⊢
    dsimp [W, Wt, RatEllipticCurve.toWeierstrass, RatEllipticCurve.quadraticTwist] at hx ⊢
    have hmul : (d : ℚ) ^ 3 * ((x / (d : ℚ)) ^ 3 + (E.A : ℚ) * (x / (d : ℚ)) + (E.B : ℚ)) = 0 := by
      have hrew : (d : ℚ) ^ 3 * ((x / (d : ℚ)) ^ 3 + (E.A : ℚ) * (x / (d : ℚ)) + (E.B : ℚ)) =
          x ^ 3 + (d : ℚ) ^ 2 * (E.A : ℚ) * x + (d : ℚ) ^ 3 * (E.B : ℚ) := by
        field_simp [hdQ]
      rw [hrew]
      linear_combination -hx
    have hz : (x / (d : ℚ)) ^ 3 + (E.A : ℚ) * (x / (d : ℚ)) + (E.B : ℚ) = 0 :=
      (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 3 hdQ)
    linear_combination -hz
  have hNs_bwd : ∀ x : ℚ, Wt.Nonsingular x 0 → W.Nonsingular (x / (d : ℚ)) 0 := by
    intro x hx
    rw [WeierstrassCurve.Affine.nonsingular_iff] at hx ⊢
    refine ⟨hEq_bwd x hx.1, ?_⟩
    rcases hx.2 with hxX | hxY
    · left
      intro h0
      apply hxX
      dsimp [W, Wt, RatEllipticCurve.toWeierstrass, RatEllipticCurve.quadraticTwist] at h0 ⊢
      have hrew : 3 * x ^ 2 + (d : ℚ) ^ 2 * (E.A : ℚ) =
          (d : ℚ) ^ 2 * (3 * (x / (d : ℚ)) ^ 2 + (E.A : ℚ)) := by
        field_simp [hdQ]
      have hz : 3 * (x / (d : ℚ)) ^ 2 + (E.A : ℚ) = 0 := by linear_combination -h0
      linear_combination -hrew - (d : ℚ) ^ 2 * hz
    · exfalso
      apply hxY
      dsimp [Wt, RatEllipticCurve.quadraticTwist]
      ring
  refine ⟨{
    toFun := fun ⟨P, hP⟩ =>
      match P, hP with
      | .zero, _ => ⟨0, by simp⟩
      | .some x y h, hP =>
        have hy : y = 0 := (two_nsmul_eq_zero_iff_y_eq_zero hWa1 hWa3 x y h).mp hP
        ⟨.some ((d : ℚ) * x) 0 (hNs_fwd x (hy ▸ h)),
          (two_nsmul_eq_zero_iff_y_eq_zero hWta1 hWta3 _ 0 _).mpr rfl⟩
    invFun := fun ⟨P, hP⟩ =>
      match P, hP with
      | .zero, _ => ⟨0, by simp⟩
      | .some x y h, hP =>
        have hy : y = 0 := (two_nsmul_eq_zero_iff_y_eq_zero hWta1 hWta3 x y h).mp hP
        ⟨.some (x / (d : ℚ)) 0 (hNs_bwd x (hy ▸ h)),
          (two_nsmul_eq_zero_iff_y_eq_zero hWa1 hWa3 _ 0 _).mpr rfl⟩
    left_inv := fun ⟨P, hP⟩ => by
      cases P with
      | zero => rfl
      | some x y h =>
        have hy : y = 0 := (two_nsmul_eq_zero_iff_y_eq_zero hWa1 hWa3 x y h).mp hP
        subst hy
        ext
        simp [mul_div_cancel_left₀ _ hdQ]
    right_inv := fun ⟨P, hP⟩ => by
      cases P with
      | zero => rfl
      | some x y h =>
        have hy : y = 0 := (two_nsmul_eq_zero_iff_y_eq_zero hWta1 hWta3 x y h).mp hP
        subst hy
        ext
        simp [mul_div_cancel₀ _ hdQ]
  }⟩

theorem main :
    OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R2_H1_R1.H2 := by
  intro E a haSq h4
  have ha_ne : (a : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr haSq.ne_zero
  obtain ⟨e2⟩ := twist_two_torsion_equiv E ha_ne
  rw [Nat.card_congr e2]
  exact le_of_eq (card_eight_mul_ker_two_eq (E.quadraticTwist (a : ℤ)).Point h4)

end GoldfeldH2

theorem OMA.solution :
    OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R2_H1_R1.H2 :=
  GoldfeldH2.main
