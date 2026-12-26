import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R2
import Mathlib

-- Credit: @bigdegenenergy

/-!
The structure theorem for finitely generated abelian groups converts the weak Mordell–Weil
quotient threshold to rank at least two. Rational two-torsion has the same cardinality on
each nonzero twist. The remaining density bound uses independent classes of order 2^k at
every depth k in the 2-primary Selmer group, as in Smith's Selmer corank theorem.
-/

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R2_H3_R1

open EllipticCurveRank Finset Filter WeierstrassCurve CategoryTheory ContinuousCohomology TopRep
open scoped Topology Classical

private noncomputable def primaryTwoRep (W : Affine ℚ) : TopRep ℤ (Field.absoluteGaloisGroup ℚ) :=
  let V := W.galoisRepresentation
  letI : DiscreteTopology V.V := ⟨rfl⟩
  let I : Ideal ℤ := Ideal.span {(2 : ℤ)}
  of <| ContRepresentation.ofMonoidHom
    (MonoidHom.mk ⟨fun σ ↦ ⟨Ideal.primaryComponent.map I (V.ρ σ).toLinearMap,
      continuous_of_discreteTopology⟩,
      (by ext P; change V.ρ 1 P.1 = P.1; simp)⟩
      (fun σ τ ↦ by ext P; change V.ρ (σ * τ) P.1 = V.ρ σ (V.ρ τ P.1); simp))

/-- The preimage of the Tate–Shafarevich subgroup in the first cohomology of the geometric
2-primary torsion. -/
private noncomputable def selmerTwoInf (W : Affine ℚ) :
    AddSubgroup (continuousCohomology 1 (primaryTwoRep W)) :=
  let V := W.galoisRepresentation
  letI : DiscreteTopology V.V := ⟨rfl⟩
  let K := Ideal.primaryComponent V.V (Ideal.span {(2 : ℤ)})
  let rep := primaryTwoRep W
  let idG := ContinuousMonoidHom.id (Field.absoluteGaloisGroup ℚ)
  let inc : res idG rep ⟶ V :=
    ConcreteCategory.ofHom (C := TopRep ℤ _)
      ⟨⟨K.subtype, continuous_subtype_val⟩, fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl⟩
  let φ : continuousCohomology 1 rep →+ continuousCohomology 1 V :=
    (map idG inc 1).hom.toAddMonoidHom
  W.tateShafarevich.comap φ

private def deepSelmerTwo (W : Affine ℚ) : Prop :=
  ∀ k : ℕ, 0 < k → ∃ f : (Fin 2 → ZMod (2 ^ k)) →+ selmerTwoInf W, Function.Injective f

private lemma finrank_prod_finite (n : ℕ) (T : Type*) [AddCommGroup T] [Finite T] :
    Module.finrank ℤ ((Fin n →₀ ℤ) × T) = n := by
  let F := Fin n →₀ ℤ
  let fstL : F × T →ₗ[ℤ] F := LinearMap.fst ℤ F T
  have hker_le : LinearMap.ker fstL ≤ Submodule.torsion ℤ (F × T) := by
    intro x hx
    have hx1 : x.1 = 0 := hx
    have hord : 0 < addOrderOf x.2 := (isOfFinAddOrder_of_finite x.2).addOrderOf_pos
    refine ⟨⟨(addOrderOf x.2 : ℤ), mem_nonZeroDivisors_of_ne_zero (by positivity)⟩, ?_⟩
    apply Prod.ext
    · simp [hx1]
    · change (addOrderOf x.2 : ℤ) • x.2 = 0
      rw [natCast_zsmul, addOrderOf_nsmul_eq_zero]
  have hq : Module.finrank ℤ ((F × T) ⧸ LinearMap.ker fstL) = Module.finrank ℤ (F × T) :=
    finrank_quotient_eq_of_le_torsion hker_le
  have heq : ((F × T) ⧸ LinearMap.ker fstL) ≃ₗ[ℤ] F :=
    fstL.quotKerEquivOfSurjective Prod.fst_surjective
  rw [← hq, heq.finrank_eq]
  have hF : F ≃ₗ[ℤ] (Fin n → ℤ) := Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin n)
  rw [hF.finrank_eq, Module.finrank_fin_fun]

private lemma card_quot_two_prod (n : ℕ) (T : Type*) [AddCommGroup T] [Finite T] :
    Nat.card (((Fin n →₀ ℤ) × T) ⧸
        (nsmulAddMonoidHom 2 : ((Fin n →₀ ℤ) × T) →+ ((Fin n →₀ ℤ) × T)).range) =
      2 ^ n * Nat.card (nsmulAddMonoidHom 2 : T →+ T).ker := by
  let F := Fin n →₀ ℤ
  let fG : (F × T) →+ (F × T) := nsmulAddMonoidHom 2
  let fF : F →+ F := nsmulAddMonoidHom 2
  let fT : T →+ T := nsmulAddMonoidHom 2
  let ψ : (F × T) →+ (F ⧸ fF.range) × (T ⧸ fT.range) :=
    (QuotientAddGroup.mk' fF.range).prodMap (QuotientAddGroup.mk' fT.range)
  have hker : fG.range ≤ ψ.ker := by
    rintro ⟨a, b⟩ ⟨⟨x, y⟩, hxy⟩
    have hx : 2 • x = a := congrArg Prod.fst hxy
    have hy : 2 • y = b := congrArg Prod.snd hxy
    change ((QuotientAddGroup.mk a : F ⧸ fF.range), (QuotientAddGroup.mk b : T ⧸ fT.range)) = 0
    apply Prod.ext
    · exact (QuotientAddGroup.eq_zero_iff a).mpr ⟨x, hx⟩
    · exact (QuotientAddGroup.eq_zero_iff b).mpr ⟨y, hy⟩
  let φ : ((F × T) ⧸ fG.range) →+ (F ⧸ fF.range) × (T ⧸ fT.range) :=
    QuotientAddGroup.lift fG.range ψ hker
  have hbij : Function.Bijective φ := by
    constructor
    · intro u v huv
      induction u using QuotientAddGroup.induction_on with
      | H p =>
        induction v using QuotientAddGroup.induction_on with
        | H q =>
          have hsub : φ (QuotientAddGroup.mk (p - q)) = 0 := by
            have : (QuotientAddGroup.mk (p - q) : (F × T) ⧸ fG.range) =
                QuotientAddGroup.mk p - QuotientAddGroup.mk q := rfl
            rw [this, map_sub, huv, sub_self]
          have h1 : (QuotientAddGroup.mk (p.1 - q.1) : F ⧸ fF.range) = 0 :=
            congrArg Prod.fst hsub
          have h2 : (QuotientAddGroup.mk (p.2 - q.2) : T ⧸ fT.range) = 0 :=
            congrArg Prod.snd hsub
          obtain ⟨x, hx⟩ := (QuotientAddGroup.eq_zero_iff (p.1 - q.1)).mp h1
          obtain ⟨y, hy⟩ := (QuotientAddGroup.eq_zero_iff (p.2 - q.2)).mp h2
          have hmem : p - q ∈ fG.range := ⟨(x, y), Prod.ext hx hy⟩
          have hmk : (QuotientAddGroup.mk (p - q) : (F × T) ⧸ fG.range) = 0 :=
            (QuotientAddGroup.eq_zero_iff (p - q)).mpr hmem
          exact sub_eq_zero.mp hmk
    · rintro ⟨u, v⟩
      induction u using QuotientAddGroup.induction_on with
      | H a =>
        induction v using QuotientAddGroup.induction_on with
        | H b =>
          exact ⟨QuotientAddGroup.mk (a, b), rfl⟩
  have hcard_prod : Nat.card ((F × T) ⧸ fG.range) =
      Nat.card (F ⧸ fF.range) * Nat.card (T ⧸ fT.range) := by
    rw [Nat.card_congr (Equiv.ofBijective φ hbij), Nat.card_prod]
  have hF_card : Nat.card (F ⧸ fF.range) = 2 ^ n := by
    rw [← AddSubgroup.index_eq_card]
    have hfin : Module.finrank ℤ F = n := by
      have hF : F ≃ₗ[ℤ] (Fin n → ℤ) := Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin n)
      rw [hF.finrank_eq, Module.finrank_fin_fun]
    rw [AddSubgroup.index_range_nsmul F 2, hfin]
  have hT_card : Nat.card (T ⧸ fT.range) = Nat.card fT.ker := by
    rw [← AddSubgroup.index_eq_card]
    have : fT.ker.FiniteIndex := AddSubgroup.finiteIndex_ker fT
    exact AddSubgroup.index_range
  rw [hcard_prod, hF_card, hT_card]

private def ker_two_prod_equiv (n : ℕ) (T : Type*) [AddCommGroup T] :
    (nsmulAddMonoidHom 2 : ((Fin n →₀ ℤ) × T) →+ ((Fin n →₀ ℤ) × T)).ker ≃
      (nsmulAddMonoidHom 2 : T →+ T).ker where
  toFun p := ⟨p.1.2, congrArg Prod.snd p.2⟩
  invFun t := ⟨(0, t.1), Prod.ext (by simp) t.2⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · have h1 : (2 : ℕ) • p.1.1 = 0 := congrArg Prod.fst p.2
      ext i
      have hi : (2 : ℕ) • p.1.1 i = 0 := by
        simpa [Finsupp.coe_smul] using congrFun (congrArg DFunLike.coe h1) i
      rw [nsmul_eq_mul] at hi
      change (0 : ℤ) = p.1.1 i
      omega
    · rfl
  right_inv _ := rfl

private lemma card_quot_two_eq (G : Type*) [AddCommGroup G] [hfg : Module.Finite ℤ G] :
    Nat.card (G ⧸ (nsmulAddMonoidHom 2 : G →+ G).range) =
      2 ^ Module.finrank ℤ G * Nat.card (nsmulAddMonoidHom 2 : G →+ G).ker ∧
    0 < Nat.card (nsmulAddMonoidHom 2 : G →+ G).ker := by
  have : AddGroup.FG G := Module.Finite.iff_addGroup_fg.mp hfg
  obtain ⟨n, ι, hfin_ι, p, hp, e_exp, ⟨eqv⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod (G := G)
  have : Fintype ι := hfin_ι
  have : ∀ i : ι, NeZero (p i ^ e_exp i) := fun i ↦ ⟨pow_ne_zero _ (hp i).ne_zero⟩
  let T := DirectSum ι fun i ↦ ZMod (p i ^ e_exp i)
  have : Finite T := Finite.of_equiv _ DFinsupp.equivFunOnFintype.symm
  let F := Fin n →₀ ℤ
  have hrank : Module.finrank ℤ G = n := by
    rw [eqv.toIntLinearEquiv.finrank_eq, finrank_prod_finite n T]
  have hker_eqv :
      (nsmulAddMonoidHom 2 : G →+ G).ker ≃
        (nsmulAddMonoidHom 2 : (F × T) →+ (F × T)).ker :=
    { toFun := fun x ↦ ⟨eqv x.1, by
        change 2 • eqv x.1 = 0
        rw [← map_nsmul, show (2 : ℕ) • x.1 = 0 from x.2, map_zero]⟩
      invFun := fun y ↦ ⟨eqv.symm y.1, by
        change 2 • eqv.symm y.1 = 0
        rw [← map_nsmul, show (2 : ℕ) • y.1 = 0 from y.2, map_zero]⟩
      left_inv := fun x ↦ Subtype.ext (eqv.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (eqv.apply_symm_apply y.1) }
  have hker_T : (nsmulAddMonoidHom 2 : G →+ G).ker ≃ (nsmulAddMonoidHom 2 : T →+ T).ker :=
    hker_eqv.trans (ker_two_prod_equiv n T)
  have hker_card : Nat.card (nsmulAddMonoidHom 2 : G →+ G).ker =
      Nat.card (nsmulAddMonoidHom 2 : T →+ T).ker :=
    Nat.card_congr hker_T
  have hker_pos : 0 < Nat.card (nsmulAddMonoidHom 2 : G →+ G).ker := by
    rw [hker_card]
    exact Nat.card_pos
  have hquot_card :
      Nat.card (G ⧸ (nsmulAddMonoidHom 2 : G →+ G).range) =
        Nat.card ((F × T) ⧸ (nsmulAddMonoidHom 2 : (F × T) →+ (F × T)).range) := by
    rw [← AddSubgroup.index_eq_card, ← AddSubgroup.index_eq_card]
    simpa [AddEquiv.map_range_nsmulAddMonoidHom] using
      (AddSubgroup.index_map_equiv (nsmulAddMonoidHom (α := G) 2).range eqv).symm
  refine ⟨?_, hker_pos⟩
  rw [hquot_card, card_quot_two_prod n T, hrank, hker_card]


private lemma two_smul_some_eq_zero_iff {W : Affine ℚ}
    (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 0) {x y : ℚ} (h : W.Nonsingular x y) :
    (2 : ℕ) • (Affine.Point.some x y h) = 0 ↔ y = 0 := by
  rw [two_nsmul, add_eq_zero_iff_eq_neg, Affine.Point.neg_some, Affine.Point.some.injEq]
  simp only [Affine.negY, ha₁, ha₃, zero_mul, sub_zero, true_and]
  constructor
  · intro hy; linarith
  · intro hy; linarith

private lemma twist_two_torsion_card (E : RatEllipticCurve) (a : ℤ) (ha : a ≠ 0) :
    Nat.card (nsmulAddMonoidHom (α := (E.quadraticTwist a).Point) 2).ker =
      Nat.card (nsmulAddMonoidHom (α := E.toWeierstrass.Point) 2).ker := by
  have : (E.quadraticTwist a).IsElliptic := E.isElliptic_quadraticTwist ha
  have haq : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
  have hEq_fwd : ∀ {x : ℚ}, (E.quadraticTwist a).Nonsingular x 0 →
      E.toWeierstrass.Nonsingular (x / (a : ℚ)) 0 := by
    intro x hx
    rw [← Affine.equation_iff_nonsingular] at hx ⊢
    rw [Affine.equation_iff] at hx ⊢
    simp only [RatEllipticCurve.quadraticTwist, RatEllipticCurve.toWeierstrass] at hx ⊢
    have hmul : (a : ℚ) ^ 3 * ((x / (a : ℚ)) ^ 3 + (E.A : ℚ) * (x / (a : ℚ)) + (E.B : ℚ)) =
        x ^ 3 + (a : ℚ) ^ 2 * (E.A : ℚ) * x + (a : ℚ) ^ 3 * (E.B : ℚ) := by
      field_simp
    have h0 : (a : ℚ) ^ 3 * ((x / (a : ℚ)) ^ 3 + (E.A : ℚ) * (x / (a : ℚ)) + (E.B : ℚ)) = 0 := by
      rw [hmul]; linarith
    have h1 : (x / (a : ℚ)) ^ 3 + (E.A : ℚ) * (x / (a : ℚ)) + (E.B : ℚ) = 0 :=
      (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 3 haq)
    linarith
  have hEq_bwd : ∀ {x : ℚ}, E.toWeierstrass.Nonsingular x 0 →
      (E.quadraticTwist a).Nonsingular ((a : ℚ) * x) 0 := by
    intro x hx
    rw [← Affine.equation_iff_nonsingular] at hx ⊢
    rw [Affine.equation_iff] at hx ⊢
    simp only [RatEllipticCurve.quadraticTwist, RatEllipticCurve.toWeierstrass] at hx ⊢
    have h1 : x ^ 3 + (E.A : ℚ) * x + (E.B : ℚ) = 0 := by linarith
    have h2 : ((a : ℚ) * x) ^ 3 + (a : ℚ) ^ 2 * (E.A : ℚ) * ((a : ℚ) * x) +
        (a : ℚ) ^ 3 * (E.B : ℚ) = (a : ℚ) ^ 3 * (x ^ 3 + (E.A : ℚ) * x + (E.B : ℚ)) := by ring
    rw [h1, mul_zero] at h2
    linarith
  let e : (nsmulAddMonoidHom (α := (E.quadraticTwist a).Point) 2).ker ≃
      (nsmulAddMonoidHom (α := E.toWeierstrass.Point) 2).ker :=
    { toFun := fun P ↦ match P with
        | ⟨.zero, _⟩ => ⟨.zero, by change (2 : ℕ) • (0 : E.toWeierstrass.Point) = 0; simp⟩
        | ⟨.some x y h, h2⟩ =>
          have hy : y = 0 := (two_smul_some_eq_zero_iff rfl rfl h).mp h2
          ⟨.some (x / (a : ℚ)) 0 (hEq_fwd (hy ▸ h)),
            (two_smul_some_eq_zero_iff rfl rfl _).mpr rfl⟩
      invFun := fun P ↦ match P with
        | ⟨.zero, _⟩ => ⟨.zero, by change (2 : ℕ) • (0 : (E.quadraticTwist a).Point) = 0; simp⟩
        | ⟨.some x y h, h2⟩ =>
          have hy : y = 0 := (two_smul_some_eq_zero_iff rfl rfl h).mp h2
          ⟨.some ((a : ℚ) * x) 0 (hEq_bwd (hy ▸ h)),
            (two_smul_some_eq_zero_iff rfl rfl _).mpr rfl⟩
      left_inv := fun P ↦ by
        rcases P with ⟨_ | ⟨x, y, h⟩, h2⟩
        · rfl
        · have hy : y = 0 := (two_smul_some_eq_zero_iff rfl rfl h).mp h2
          apply Subtype.ext
          simp only [Affine.Point.some.injEq]
          exact ⟨mul_div_cancel₀ x haq, hy.symm⟩
      right_inv := fun P ↦ by
        rcases P with ⟨_ | ⟨x, y, h⟩, h2⟩
        · rfl
        · have hy : y = 0 := (two_smul_some_eq_zero_iff rfl rfl h).mp h2
          apply Subtype.ext
          simp only [Affine.Point.some.injEq]
          exact ⟨mul_div_cancel_left₀ x haq, hy.symm⟩ }
  exact Nat.card_congr e


/-- Mordell–Weil finite generation for the squarefree twists. -/
def H1 : Prop :=
  ∀ (E : RatEllipticCurve) (a : ℕ), Squarefree a →
    Module.Finite ℤ (E.quadraticTwist (a : ℤ)).Point

/-- The Kummer lower bound for the 2-primary Selmer corank in the rank-at-least-two case. -/
def H2 : Prop :=
  ∀ (E : RatEllipticCurve) (a : ℕ), Squarefree a →
    Module.Finite ℤ (E.quadraticTwist (a : ℤ)).Point →
    Function.Surjective
      (nsmulAddMonoidHom (α := (E.quadraticTwist (a : ℤ)).galoisRepresentation.V) 2) →
    2 ≤ E.twistRank (a : ℤ) → deepSelmerTwo (E.quadraticTwist (a : ℤ))

/-- The density-zero bound from Smith's 2-primary Selmer corank theorem. -/
def H3 : Prop :=
  ∀ E : RatEllipticCurve,
    Tendsto (fun H : ℕ ↦
      (((Icc 1 H).filter (fun a : ℕ ↦
        Squarefree a ∧ deepSelmerTwo (E.quadraticTwist (a : ℤ)))).card : ℝ) / H)
      atTop (𝓝 0)

/-- Multiplication by two is surjective on geometric points of each squarefree twist. -/
def H4 : Prop :=
  ∀ (E : RatEllipticCurve) (a : ℕ), Squarefree a →
    Function.Surjective
      (nsmulAddMonoidHom (α := (E.quadraticTwist (a : ℤ)).galoisRepresentation.V) 2)

theorem main : H1 → H2 → H3 → H4 → OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R2.H3 := by
  intro hmw hkummer hsmith hdouble E
  refine squeeze_zero' (Eventually.of_forall fun H ↦ by positivity) ?_ (hsmith E)
  refine Eventually.of_forall fun H ↦ ?_
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg H)
  refine Nat.cast_le.mpr (Finset.card_le_card fun a ha ↦ ?_)
  obtain ⟨haI, haSq, haQ⟩ := Finset.mem_filter.mp ha
  refine Finset.mem_filter.mpr ⟨haI, haSq, ?_⟩
  have hfg := hmw E a haSq
  have : Module.Finite ℤ (E.quadraticTwist (a : ℤ)).Point := hfg
  apply hkummer E a haSq hfg (hdouble E a haSq)
  have ha0 : (a : ℤ) ≠ 0 := by exact_mod_cast haSq.ne_zero
  obtain ⟨hcard, hpos⟩ := card_quot_two_eq (E.quadraticTwist (a : ℤ)).Point
  rw [twist_two_torsion_card E a ha0] at hcard hpos
  rw [hcard] at haQ
  have hp : 4 ≤ 2 ^ E.twistRank (a : ℤ) := Nat.le_of_mul_le_mul_right haQ hpos
  by_contra hlt
  have hr : E.twistRank (a : ℤ) ≤ 1 := by omega
  have hpow := Nat.pow_le_pow_right (n := 2) (by decide +kernel : 0 < (2 : ℕ)) hr
  norm_num at hpow
  omega

end OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R2_H3_R1
