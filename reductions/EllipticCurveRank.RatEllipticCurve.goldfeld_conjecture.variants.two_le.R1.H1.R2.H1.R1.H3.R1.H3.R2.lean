import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R2_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Finite-depth and 2-torsion-stratified reduction of Smith (2025) Theorem 1.1
(`R1.H1.R2.H1.R1.H3.R1.H3`).
We reduce the density-zero bound for positive squarefree twists with
`4 * |E^a(Q)[2]| <= |divSel2(E^a)|` to four canonical components:
  H1: Weak Mordell-Weil finiteness of the 2-Selmer group `Sel_2(E^a)`.
  H2: Finite-depth `2^(k+1)`-Selmer upper density vanishing when `|E(Q)[2]| = 1`
      (no rational 2-torsion, threshold `4 <= |2^k Sel_{2^(k+1)}(E^a)|`).
  H3: Finite-depth `2^(k+1)`-Selmer upper density vanishing when `|E(Q)[2]| = 2`
      (partial rational 2-torsion / rational 2-isogeny, threshold `8 <= |2^k Sel_{2^(k+1)}(E^a)|`).
  H4: Finite-depth `2^(k+1)`-Selmer upper density vanishing when `|E(Q)[2]| = 4`
      (full rational 2-torsion, threshold `16 <= |2^k Sel_{2^(k+1)}(E^a)|`).
In `main`, we prove:
  1. Cubic 2-torsion trichotomy `|E(Q)[2]| in {1, 2, 4}` from `4 A^3 + 27 B^2 != 0`.
  2. Twist invariance `|E^a(Q)[2]| = |E(Q)[2]|` for all nonzero `a`.
  3. Functorial inclusion `2^k Sel_{2^(k+1)}(E^a) <= Sel_2(E^a)` preserving Tate-Shafarevich.
  4. Cardinality monotonicity `|divSel2(E^a)| <= |2^k Sel_{2^(k+1)}(E^a)|` via `H1` and
     an epsilon-delta squeeze to density zero. -/

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R2_H1_R1_H3_R1_H3_R2

open EllipticCurveRank Finset Filter WeierstrassCurve CategoryTheory ContinuousCohomology TopRep
open scoped Topology Classical

private noncomputable abbrev torRep (W : Affine ℚ) (m : ℕ) : TopRep ℤ (Field.absoluteGaloisGroup ℚ) :=
  letI : DiscreteTopology W.galoisRepresentation.V := ⟨rfl⟩
  let ρ := W.galoisRepresentation.ρ
  let K : AddSubgroup W.galoisRepresentation.V := (nsmulAddMonoidHom m).ker
  of <| ContRepresentation.ofMonoidHom
    (MonoidHom.mk ⟨fun σ ↦ ⟨(AddMonoidHom.mk ⟨fun P ↦ ⟨ρ σ P.1,
      (by change m • ρ σ P.1 = 0; rw [← map_nsmul, show m • P.1 = 0 from P.2, map_zero])⟩,
      Subtype.ext (map_zero _)⟩ (fun _ _ ↦ Subtype.ext (map_add _ _ _)) : K →+ K).toIntLinearMap,
      continuous_of_discreteTopology⟩,
      (by ext P; change ρ 1 P.1 = P.1; simp)⟩
      (fun σ τ ↦ by ext P; change ρ (σ * τ) P.1 = ρ σ (ρ τ P.1); simp))

private noncomputable def torIncl (W : Affine ℚ) (m : ℕ) :
    res (ContinuousMonoidHom.id (Field.absoluteGaloisGroup ℚ)) (torRep W m) ⟶
      W.galoisRepresentation :=
  letI : DiscreteTopology W.galoisRepresentation.V := ⟨rfl⟩
  let K : AddSubgroup W.galoisRepresentation.V := (nsmulAddMonoidHom m).ker
  ConcreteCategory.ofHom (C := TopRep ℤ _)
    ⟨⟨K.subtype.toIntLinearMap, continuous_of_discreteTopology⟩,
      fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl⟩

private noncomputable def torMul2 (W : Affine ℚ) (k : ℕ) :
    res (ContinuousMonoidHom.id (Field.absoluteGaloisGroup ℚ)) (torRep W (2 ^ (k + 1))) ⟶
      torRep W 2 :=
  letI : DiscreteTopology W.galoisRepresentation.V := ⟨rfl⟩
  let ρ := W.galoisRepresentation.ρ
  let K (m : ℕ) : AddSubgroup W.galoisRepresentation.V := (nsmulAddMonoidHom m).ker
  ofHom ⟨⟨(AddMonoidHom.mk ⟨fun P ↦ ⟨(2 ^ k : ℕ) • P.1,
    (by change 2 • ((2 ^ k : ℕ) • P.1) = 0; rw [← mul_nsmul, ← pow_succ]; exact P.2)⟩,
    Subtype.ext (smul_zero _)⟩ (fun _ _ ↦ Subtype.ext (smul_add _ _ _)) :
    K (2 ^ (k + 1)) →+ K 2).toIntLinearMap, continuous_of_discreteTopology⟩,
    fun σ ↦ by ext P; exact (map_nsmul (ρ σ) (2 ^ k) P.1).symm⟩

private noncomputable def torScale (W : Affine ℚ) (n : ℕ) :
    res (ContinuousMonoidHom.id (Field.absoluteGaloisGroup ℚ)) W.galoisRepresentation ⟶
      W.galoisRepresentation :=
  letI : DiscreteTopology W.galoisRepresentation.V := ⟨rfl⟩
  ConcreteCategory.ofHom (C := TopRep ℤ _)
    ⟨⟨(nsmulAddMonoidHom (α := W.galoisRepresentation.V) n).toIntLinearMap,
      continuous_of_discreteTopology⟩,
      fun σ ↦ ContinuousLinearMap.ext fun P ↦ (map_nsmul (W.galoisRepresentation.ρ σ) n P).symm⟩

private noncomputable def selmer2 (W : Affine ℚ) :
    AddSubgroup (continuousCohomology 1 (torRep W 2)) :=
  W.tateShafarevich.comap
    (map (ContinuousMonoidHom.id (Field.absoluteGaloisGroup ℚ)) (torIncl W 2) 1).hom.toAddMonoidHom

private noncomputable def higherSelmer2 (W : Affine ℚ) (k : ℕ) :
    AddSubgroup (continuousCohomology 1 (torRep W 2)) :=
  (W.tateShafarevich.comap
    (map (ContinuousMonoidHom.id (Field.absoluteGaloisGroup ℚ))
      (torIncl W (2 ^ (k + 1))) 1).hom.toAddMonoidHom).map
    (map (ContinuousMonoidHom.id (Field.absoluteGaloisGroup ℚ))
      (torMul2 W k) 1).hom.toAddMonoidHom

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

private lemma two_torsion_card_cases (E : RatEllipticCurve) :
    Nat.card (nsmulAddMonoidHom (α := E.toWeierstrass.Point) 2).ker = 1 ∨
    Nat.card (nsmulAddMonoidHom (α := E.toWeierstrass.Point) 2).ker = 2 ∨
    Nat.card (nsmulAddMonoidHom (α := E.toWeierstrass.Point) 2).ker = 4 := by
  let R := {x : ℚ // x ^ 3 + (E.A : ℚ) * x + (E.B : ℚ) = 0}
  have hns : ∀ x : ℚ, E.toWeierstrass.Nonsingular x 0 ↔
      x ^ 3 + (E.A : ℚ) * x + (E.B : ℚ) = 0 := by
    intro x
    rw [← Affine.equation_iff_nonsingular, Affine.equation_iff]
    simp only [RatEllipticCurve.toWeierstrass]
    constructor <;> intro h <;> linarith
  let e : (nsmulAddMonoidHom (α := E.toWeierstrass.Point) 2).ker ≃ Option R :=
    { toFun := fun P ↦ match P with
        | ⟨.zero, _⟩ => none
        | ⟨.some x y h, h2⟩ =>
          have hy : y = 0 := (two_smul_some_eq_zero_iff rfl rfl h).mp h2
          some ⟨x, (hns x).mp (hy ▸ h)⟩
      invFun := fun o ↦ match o with
        | none => ⟨.zero, by change (2 : ℕ) • (0 : E.toWeierstrass.Point) = 0; simp⟩
        | some ⟨x, hx⟩ => ⟨.some x 0 ((hns x).mpr hx),
            (two_smul_some_eq_zero_iff rfl rfl _).mpr rfl⟩
      left_inv := fun P ↦ by
        rcases P with ⟨_ | ⟨x, y, h⟩, h2⟩
        · rfl
        · have hy : y = 0 := (two_smul_some_eq_zero_iff rfl rfl h).mp h2
          apply Subtype.ext
          simp only [Affine.Point.some.injEq, true_and]
          exact hy.symm
      right_inv := fun o ↦ by
        rcases o with _ | ⟨x, hx⟩
        · rfl
        · rfl }
  have hcard : Nat.card (nsmulAddMonoidHom (α := E.toWeierstrass.Point) 2).ker =
      Nat.card (Option R) := Nat.card_congr e
  have hΔ : (4 : ℚ) * (E.A : ℚ) ^ 3 + 27 * (E.B : ℚ) ^ 2 ≠ 0 := by
    exact_mod_cast E.Δ_ne_zero
  by_cases h0 : IsEmpty R
  · left
    rw [hcard]
    have e0 : Option R ≃ Fin 1 :=
      { toFun := fun _ ↦ 0
        invFun := fun _ ↦ none
        left_inv := fun o ↦ by
          rcases o with _ | r
          · rfl
          · exact h0.elim r
        right_inv := fun i ↦ Subsingleton.elim _ _ }
    rw [Nat.card_congr e0, Nat.card_fin]
  · rw [not_isEmpty_iff] at h0
    obtain ⟨r1⟩ := h0
    by_cases h1 : ∀ r : R, r = r1
    · right; left
      rw [hcard]
      have e1 : Option R ≃ Fin 2 :=
        { toFun := fun o ↦ match o with | none => 0 | some _ => 1
          invFun := fun i ↦ if i = 0 then none else some r1
          left_inv := fun o ↦ by
            rcases o with _ | r
            · rfl
            · simp [h1 r]
          right_inv := fun i ↦ by fin_cases i <;> rfl }
      rw [Nat.card_congr e1, Nat.card_fin]
    · push Not at h1
      obtain ⟨r2, hr2ne⟩ := h1
      have hne12 : r1.1 ≠ r2.1 := fun h ↦ hr2ne (Subtype.ext h.symm)
      have hA : (E.A : ℚ) = -(r1.1 ^ 2 + r1.1 * r2.1 + r2.1 ^ 2) := by
        have hdiff : (r1.1 - r2.1) * (r1.1 ^ 2 + r1.1 * r2.1 + r2.1 ^ 2 + (E.A : ℚ)) = 0 := by
          linear_combination r1.2 - r2.2
        have hfac := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne12)
        linarith
      have hB : (E.B : ℚ) = r1.1 * r2.1 * (r1.1 + r2.1) := by
        linear_combination r1.2 - r1.1 * hA
      let r3 : R := ⟨-(r1.1 + r2.1), by
        linear_combination -(r1.1 + r2.1) * hA + hB⟩
      have hne13 : r1.1 ≠ r3.1 := by
        intro heq
        have hr2eq : r2.1 = -2 * r1.1 := by
          change r1.1 = -(r1.1 + r2.1) at heq
          linarith
        apply hΔ
        have hA' : (E.A : ℚ) = -3 * r1.1 ^ 2 := by
          linear_combination hA - (r2.1 - r1.1) * hr2eq
        have hB' : (E.B : ℚ) = 2 * r1.1 ^ 3 := by
          linear_combination hB + r1.1 * (r2.1 - r1.1) * hr2eq
        linear_combination
          (4 * ((E.A : ℚ) ^ 2 + (E.A : ℚ) * (-3 * r1.1 ^ 2) + (-3 * r1.1 ^ 2) ^ 2)) * hA' +
          (27 * ((E.B : ℚ) + 2 * r1.1 ^ 3)) * hB'
      have hne23 : r2.1 ≠ r3.1 := by
        intro heq
        have hr1eq : r1.1 = -2 * r2.1 := by
          change r2.1 = -(r1.1 + r2.1) at heq
          linarith
        apply hΔ
        have hA' : (E.A : ℚ) = -3 * r2.1 ^ 2 := by
          linear_combination hA - (r1.1 - r2.1) * hr1eq
        have hB' : (E.B : ℚ) = 2 * r2.1 ^ 3 := by
          linear_combination hB + r2.1 * (r1.1 - r2.1) * hr1eq
        linear_combination
          (4 * ((E.A : ℚ) ^ 2 + (E.A : ℚ) * (-3 * r2.1 ^ 2) + (-3 * r2.1 ^ 2) ^ 2)) * hA' +
          (27 * ((E.B : ℚ) + 2 * r2.1 ^ 3)) * hB'
      have hall : ∀ r : R, r = r1 ∨ r = r2 ∨ r = r3 := by
        intro r
        have hfac : (r.1 - r1.1) * (r.1 - r2.1) * (r.1 - r3.1) = 0 := by
          change (r.1 - r1.1) * (r.1 - r2.1) * (r.1 - (-(r1.1 + r2.1))) = 0
          linear_combination r.2 - r.1 * hA - hB
        rcases mul_eq_zero.mp hfac with h12 | h3
        · rcases mul_eq_zero.mp h12 with h1' | h2'
          · exact Or.inl (Subtype.ext (sub_eq_zero.mp h1'))
          · exact Or.inr (Or.inl (Subtype.ext (sub_eq_zero.mp h2')))
        · exact Or.inr (Or.inr (Subtype.ext (sub_eq_zero.mp h3)))
      right; right
      rw [hcard]
      have e3 : Option R ≃ Fin 4 :=
        { toFun := fun o ↦ match o with
            | none => 0
            | some r => if r = r1 then 1 else if r = r2 then 2 else 3
          invFun := fun i ↦ match i with
            | ⟨0, _⟩ => none
            | ⟨1, _⟩ => some r1
            | ⟨2, _⟩ => some r2
            | ⟨3, _⟩ => some r3
          left_inv := fun o ↦ by
            rcases o with _ | r
            · rfl
            · rcases hall r with rfl | rfl | rfl
              · simp
              · simp [hr2ne]
              · have h31 : r3 ≠ r1 := fun h ↦ hne13 (congrArg Subtype.val h).symm
                have h32 : r3 ≠ r2 := fun h ↦ hne23 (congrArg Subtype.val h).symm
                simp [h31, h32]
          right_inv := fun i ↦ by
            fin_cases i
            · rfl
            · simp
            · simp [hr2ne]
            · have h31 : r3 ≠ r1 := fun h ↦ hne13 (congrArg Subtype.val h).symm
              have h32 : r3 ≠ r2 := fun h ↦ hne23 (congrArg Subtype.val h).symm
              simp [h31, h32] }
      rw [Nat.card_congr e3, Nat.card_fin]

private lemma topRep_hom_ext_val {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {A B : TopRep ℤ G} {u v : A ⟶ B} (h : ∀ x : A.V, u.hom x = v.hom x) : u = v := by
  rcases u with ⟨⟨⟨⟨⟨f1, _⟩, _⟩, _⟩, _⟩⟩
  rcases v with ⟨⟨⟨⟨⟨f2, _⟩, _⟩, _⟩, _⟩⟩
  have hf : f1 = f2 := funext h
  subst hf
  rfl

private lemma map_id_comm_res {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (X : TopRep ℤ G) (sc : res (ContinuousMonoidHom.id G : G →* G) X ⟶ X) (ψ : H →ₜ* G)
    (x : continuousCohomology 1 X)
    (hx : (ContinuousCohomology.map ψ (𝟙 (res (ψ : H →* G) X)) 1).hom x = 0) :
    (ContinuousCohomology.map ψ (𝟙 (res (ψ : H →* G) X)) 1).hom
      ((ContinuousCohomology.map (ContinuousMonoidHom.id G) sc 1).hom x) = 0 := by
  let idG := ContinuousMonoidHom.id G
  let idH := ContinuousMonoidHom.id H
  let scH : res (idH : H →* H) (res (ψ : H →* G) X) ⟶ res (ψ : H →* G) X :=
    (resFunctor (ψ : H →* G)).map sc
  have h1 : CategoryStruct.comp (ContinuousCohomology.map idG sc 1)
        (ContinuousCohomology.map ψ (𝟙 (res (ψ : H →* G) X)) 1) =
      CategoryStruct.comp (ContinuousCohomology.map ψ (𝟙 (res (ψ : H →* G) X)) 1)
        (ContinuousCohomology.map idH scH 1) := by
    rw [← ContinuousCohomology.map_comp, ← ContinuousCohomology.map_comp]
    have hmor : CategoryStruct.comp ((resFunctor (ψ : H →* G)).map sc) (𝟙 (res (ψ : H →* G) X)) =
        CategoryStruct.comp ((resFunctor (idH : H →* H)).map (𝟙 (res (ψ : H →* G) X))) scH :=
      topRep_hom_ext_val fun _ ↦ rfl
    exact congrArg (fun f ↦ ContinuousCohomology.map ψ f 1) hmor
  have h1x := congrArg (fun f ↦ f.hom x) h1
  change (ContinuousCohomology.map ψ (𝟙 (res (ψ : H →* G) X)) 1).hom
      ((ContinuousCohomology.map idG sc 1).hom x) =
    (ContinuousCohomology.map idH scH 1).hom
      ((ContinuousCohomology.map ψ (𝟙 (res (ψ : H →* G) X)) 1).hom x) at h1x
  rw [h1x, hx, map_zero]

private lemma map_id_comp_eq {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {X Y Z : TopRep ℤ G}
    (f : res (ContinuousMonoidHom.id G : G →* G) X ⟶ Y)
    (g : res (ContinuousMonoidHom.id G : G →* G) Y ⟶ Z)
    (h : res (ContinuousMonoidHom.id G : G →* G) X ⟶ Z)
    (s : res (ContinuousMonoidHom.id G : G →* G) Z ⟶ Z)
    (heq : ∀ x : X.V, g.hom (f.hom x) = s.hom (h.hom x)) (y : continuousCohomology 1 X) :
    (ContinuousCohomology.map (ContinuousMonoidHom.id G) g 1).hom
        ((ContinuousCohomology.map (ContinuousMonoidHom.id G) f 1).hom y) =
      (ContinuousCohomology.map (ContinuousMonoidHom.id G) s 1).hom
        ((ContinuousCohomology.map (ContinuousMonoidHom.id G) h 1).hom y) := by
  let idG := ContinuousMonoidHom.id G
  have hcomp : CategoryStruct.comp (ContinuousCohomology.map idG f 1)
        (ContinuousCohomology.map idG g 1) =
      CategoryStruct.comp (ContinuousCohomology.map idG h 1)
        (ContinuousCohomology.map idG s 1) := by
    rw [← ContinuousCohomology.map_comp, ← ContinuousCohomology.map_comp]
    have hmor : CategoryStruct.comp ((resFunctor (idG : G →* G)).map f) g =
        CategoryStruct.comp ((resFunctor (idG : G →* G)).map h) s :=
      topRep_hom_ext_val fun x ↦ heq x
    exact congrArg (fun m ↦ ContinuousCohomology.map idG m 1) hmor
  exact congrArg (fun m ↦ m.hom y) hcomp

private lemma map_scale_mem_tateShafarevich (W : Affine ℚ) (n : ℕ)
    (x : continuousCohomology 1 W.galoisRepresentation) (hx : x ∈ W.tateShafarevich) :
    (map (ContinuousMonoidHom.id (Field.absoluteGaloisGroup ℚ)) (torScale W n) 1).hom x ∈
      W.tateShafarevich := by
  rcases hx with ⟨hinf, hfin⟩
  refine ⟨?_, ?_⟩
  · refine (ContinuousCohomology.mem_tateShafarevich _ _ _ _).mpr fun v ↦ ?_
    exact map_id_comm_res W.galoisRepresentation (torScale W n)
      (Field.absoluteGaloisGroup.map (algebraMap ℚ v.Completion)) x
      ((ContinuousCohomology.mem_tateShafarevich _ _ _ _).mp hinf v)
  · refine (ContinuousCohomology.mem_tateShafarevich _ _ _ _).mpr fun v ↦ ?_
    exact map_id_comm_res W.galoisRepresentation (torScale W n)
      (Field.absoluteGaloisGroup.map (algebraMap ℚ (v.adicCompletion ℚ))) x
      ((ContinuousCohomology.mem_tateShafarevich _ _ _ _).mp hfin v)

private lemma higherSelmer_le_selmer2 (W : Affine ℚ) (k : ℕ) :
    higherSelmer2 W k ≤ selmer2 W := by
  rintro x ⟨y, hy, rfl⟩
  change (map (ContinuousMonoidHom.id (Field.absoluteGaloisGroup ℚ)) (torIncl W 2) 1).hom
    ((map (ContinuousMonoidHom.id (Field.absoluteGaloisGroup ℚ)) (torMul2 W k) 1).hom y) ∈
      W.tateShafarevich
  rw [map_id_comp_eq (torMul2 W k) (torIncl W 2) (torIncl W (2 ^ (k + 1))) (torScale W (2 ^ k))
    (fun _ ↦ rfl) y]
  exact map_scale_mem_tateShafarevich W (2 ^ k) _ hy

private lemma tendsto_zero_of_finite_depth {A : ℕ → Type*} [∀ a, AddCommGroup (A a)]
    (S : ∀ a, ℕ → AddSubgroup (A a)) (M : ∀ a, AddSubgroup (A a))
    (t : ℕ → ℕ) (c : ℕ)
    (ht : ∀ a, Squarefree a → t a = c)
    (hfin : ∀ a, Squarefree a → Finite (M a))
    (hle : ∀ a k, Squarefree a → S a k ≤ M a)
    (hbound : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ᶠ H : ℕ in atTop,
      (((Icc 1 H).filter (fun a ↦ Squarefree a ∧ 4 * c ≤ Nat.card (S a k))).card : ℝ) / (H : ℝ) < ε) :
    Tendsto (fun H : ℕ ↦
      (((Icc 1 H).filter (fun a ↦ Squarefree a ∧ 4 * t a ≤ Nat.card (⨅ k, S a k : AddSubgroup (A a)))).card : ℝ) / (H : ℝ))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := hbound ε hε
  rw [Filter.eventually_atTop] at hk
  obtain ⟨N, hN⟩ := hk
  refine ⟨N, fun H hH ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  refine lt_of_le_of_lt ?_ (hN H hH)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg H)
  refine Nat.cast_le.mpr (card_le_card fun a ha ↦ ?_)
  rcases mem_filter.mp ha with ⟨haIcc, haSq, hcard⟩
  refine mem_filter.mpr ⟨haIcc, haSq, ?_⟩
  rw [ht a haSq] at hcard
  have hfinS : Finite (S a k) :=
    @Finite.of_injective _ _ (hfin a haSq) (AddSubgroup.inclusion (hle a k haSq))
      (AddSubgroup.inclusion_injective (hle a k haSq))
  have hdiv : (⨅ j, S a j) ≤ S a k := iInf_le (S a) k
  exact le_trans hcard (@Nat.card_le_card_of_injective _ _ hfinS (AddSubgroup.inclusion hdiv)
    (AddSubgroup.inclusion_injective hdiv))

/-- Finiteness of the 2-Selmer group of every positive squarefree quadratic twist. -/
def H1 : Prop :=
  ∀ (E : RatEllipticCurve) (a : ℕ), Squarefree a →
  let W := E.quadraticTwist (a : ℤ)
  letI : DiscreteTopology W.galoisRepresentation.V := ⟨rfl⟩
  let idG := ContinuousMonoidHom.id (Field.absoluteGaloisGroup ℚ)
  let ρ := W.galoisRepresentation.ρ
  let K : AddSubgroup W.galoisRepresentation.V := (nsmulAddMonoidHom 2).ker
  let rep2 : TopRep ℤ (Field.absoluteGaloisGroup ℚ) := of <| ContRepresentation.ofMonoidHom
    (MonoidHom.mk ⟨fun σ ↦ ⟨(AddMonoidHom.mk ⟨fun P ↦ ⟨ρ σ P.1,
      (by change 2 • ρ σ P.1 = 0; rw [← map_nsmul, show 2 • P.1 = 0 from P.2, map_zero])⟩,
      Subtype.ext (map_zero _)⟩ (fun _ _ ↦ Subtype.ext (map_add _ _ _)) : K →+ K).toIntLinearMap,
      continuous_of_discreteTopology⟩,
      (by ext P; change ρ 1 P.1 = P.1; simp)⟩
      (fun σ τ ↦ by ext P; change ρ (σ * τ) P.1 = ρ σ (ρ τ P.1); simp))
  let incl2 : res idG rep2 ⟶ W.galoisRepresentation :=
    ConcreteCategory.ofHom (C := TopRep ℤ _)
      ⟨⟨K.subtype.toIntLinearMap, continuous_of_discreteTopology⟩,
        fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl⟩
  Finite (W.tateShafarevich.comap (map idG incl2 1).hom.toAddMonoidHom)

/-- Finite-depth higher 2-Selmer upper density vanishing for curves with trivial rational 2-torsion. -/
def H2 : Prop :=
  ∀ E : RatEllipticCurve, Nat.card (nsmulAddMonoidHom (α := E.toWeierstrass.Point) 2).ker = 1 →
  ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ᶠ H : ℕ in atTop,
  (((Icc 1 H).filter (fun a : ℕ ↦ Squarefree a ∧
  let W := E.quadraticTwist (a : ℤ)
  letI : DiscreteTopology W.galoisRepresentation.V := ⟨rfl⟩
  let idG := ContinuousMonoidHom.id (Field.absoluteGaloisGroup ℚ)
  let ρ := W.galoisRepresentation.ρ
  let K (m : ℕ) : AddSubgroup W.galoisRepresentation.V := (nsmulAddMonoidHom m).ker
  let rep (m : ℕ) : TopRep ℤ (Field.absoluteGaloisGroup ℚ) := of <| ContRepresentation.ofMonoidHom
    (MonoidHom.mk ⟨fun σ ↦ ⟨(AddMonoidHom.mk ⟨fun P ↦ ⟨ρ σ P.1,
      (by change m • ρ σ P.1 = 0; rw [← map_nsmul, show m • P.1 = 0 from P.2, map_zero])⟩,
      Subtype.ext (map_zero _)⟩ (fun _ _ ↦ Subtype.ext (map_add _ _ _)) : K m →+ K m).toIntLinearMap,
      continuous_of_discreteTopology⟩,
      (by ext P; change ρ 1 P.1 = P.1; simp)⟩
      (fun σ τ ↦ by ext P; change ρ (σ * τ) P.1 = ρ σ (ρ τ P.1); simp))
  let incl (m : ℕ) : res idG (rep m) ⟶ W.galoisRepresentation :=
    ConcreteCategory.ofHom (C := TopRep ℤ _)
      ⟨⟨(K m).subtype.toIntLinearMap, continuous_of_discreteTopology⟩,
        fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl⟩
  let mul2 : res idG (rep (2 ^ (k + 1))) ⟶ rep 2 :=
    ofHom ⟨⟨(AddMonoidHom.mk ⟨fun P ↦ ⟨(2 ^ k : ℕ) • P.1,
      (by change 2 • ((2 ^ k : ℕ) • P.1) = 0; rw [← mul_nsmul, ← pow_succ]; exact P.2)⟩,
      Subtype.ext (smul_zero _)⟩ (fun _ _ ↦ Subtype.ext (smul_add _ _ _)) :
      K (2 ^ (k + 1)) →+ K 2).toIntLinearMap, continuous_of_discreteTopology⟩,
      fun σ ↦ by ext P; exact (map_nsmul (ρ σ) (2 ^ k) P.1).symm⟩
  4 ≤ Nat.card ((W.tateShafarevich.comap
    (map idG (incl (2 ^ (k + 1))) 1).hom.toAddMonoidHom).map
    (map idG mul2 1).hom.toAddMonoidHom))).card : ℝ) / (H : ℝ) < ε

/-- Finite-depth higher 2-Selmer upper density vanishing for curves with one rational 2-torsion point. -/
def H3 : Prop :=
  ∀ E : RatEllipticCurve, Nat.card (nsmulAddMonoidHom (α := E.toWeierstrass.Point) 2).ker = 2 →
  ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ᶠ H : ℕ in atTop,
  (((Icc 1 H).filter (fun a : ℕ ↦ Squarefree a ∧
  let W := E.quadraticTwist (a : ℤ)
  letI : DiscreteTopology W.galoisRepresentation.V := ⟨rfl⟩
  let idG := ContinuousMonoidHom.id (Field.absoluteGaloisGroup ℚ)
  let ρ := W.galoisRepresentation.ρ
  let K (m : ℕ) : AddSubgroup W.galoisRepresentation.V := (nsmulAddMonoidHom m).ker
  let rep (m : ℕ) : TopRep ℤ (Field.absoluteGaloisGroup ℚ) := of <| ContRepresentation.ofMonoidHom
    (MonoidHom.mk ⟨fun σ ↦ ⟨(AddMonoidHom.mk ⟨fun P ↦ ⟨ρ σ P.1,
      (by change m • ρ σ P.1 = 0; rw [← map_nsmul, show m • P.1 = 0 from P.2, map_zero])⟩,
      Subtype.ext (map_zero _)⟩ (fun _ _ ↦ Subtype.ext (map_add _ _ _)) : K m →+ K m).toIntLinearMap,
      continuous_of_discreteTopology⟩,
      (by ext P; change ρ 1 P.1 = P.1; simp)⟩
      (fun σ τ ↦ by ext P; change ρ (σ * τ) P.1 = ρ σ (ρ τ P.1); simp))
  let incl (m : ℕ) : res idG (rep m) ⟶ W.galoisRepresentation :=
    ConcreteCategory.ofHom (C := TopRep ℤ _)
      ⟨⟨(K m).subtype.toIntLinearMap, continuous_of_discreteTopology⟩,
        fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl⟩
  let mul2 : res idG (rep (2 ^ (k + 1))) ⟶ rep 2 :=
    ofHom ⟨⟨(AddMonoidHom.mk ⟨fun P ↦ ⟨(2 ^ k : ℕ) • P.1,
      (by change 2 • ((2 ^ k : ℕ) • P.1) = 0; rw [← mul_nsmul, ← pow_succ]; exact P.2)⟩,
      Subtype.ext (smul_zero _)⟩ (fun _ _ ↦ Subtype.ext (smul_add _ _ _)) :
      K (2 ^ (k + 1)) →+ K 2).toIntLinearMap, continuous_of_discreteTopology⟩,
      fun σ ↦ by ext P; exact (map_nsmul (ρ σ) (2 ^ k) P.1).symm⟩
  8 ≤ Nat.card ((W.tateShafarevich.comap
    (map idG (incl (2 ^ (k + 1))) 1).hom.toAddMonoidHom).map
    (map idG mul2 1).hom.toAddMonoidHom))).card : ℝ) / (H : ℝ) < ε

/-- Finite-depth higher 2-Selmer upper density vanishing for curves with full rational 2-torsion. -/
def H4 : Prop :=
  ∀ E : RatEllipticCurve, Nat.card (nsmulAddMonoidHom (α := E.toWeierstrass.Point) 2).ker = 4 →
  ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ᶠ H : ℕ in atTop,
  (((Icc 1 H).filter (fun a : ℕ ↦ Squarefree a ∧
  let W := E.quadraticTwist (a : ℤ)
  letI : DiscreteTopology W.galoisRepresentation.V := ⟨rfl⟩
  let idG := ContinuousMonoidHom.id (Field.absoluteGaloisGroup ℚ)
  let ρ := W.galoisRepresentation.ρ
  let K (m : ℕ) : AddSubgroup W.galoisRepresentation.V := (nsmulAddMonoidHom m).ker
  let rep (m : ℕ) : TopRep ℤ (Field.absoluteGaloisGroup ℚ) := of <| ContRepresentation.ofMonoidHom
    (MonoidHom.mk ⟨fun σ ↦ ⟨(AddMonoidHom.mk ⟨fun P ↦ ⟨ρ σ P.1,
      (by change m • ρ σ P.1 = 0; rw [← map_nsmul, show m • P.1 = 0 from P.2, map_zero])⟩,
      Subtype.ext (map_zero _)⟩ (fun _ _ ↦ Subtype.ext (map_add _ _ _)) : K m →+ K m).toIntLinearMap,
      continuous_of_discreteTopology⟩,
      (by ext P; change ρ 1 P.1 = P.1; simp)⟩
      (fun σ τ ↦ by ext P; change ρ (σ * τ) P.1 = ρ σ (ρ τ P.1); simp))
  let incl (m : ℕ) : res idG (rep m) ⟶ W.galoisRepresentation :=
    ConcreteCategory.ofHom (C := TopRep ℤ _)
      ⟨⟨(K m).subtype.toIntLinearMap, continuous_of_discreteTopology⟩,
        fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl⟩
  let mul2 : res idG (rep (2 ^ (k + 1))) ⟶ rep 2 :=
    ofHom ⟨⟨(AddMonoidHom.mk ⟨fun P ↦ ⟨(2 ^ k : ℕ) • P.1,
      (by change 2 • ((2 ^ k : ℕ) • P.1) = 0; rw [← mul_nsmul, ← pow_succ]; exact P.2)⟩,
      Subtype.ext (smul_zero _)⟩ (fun _ _ ↦ Subtype.ext (smul_add _ _ _)) :
      K (2 ^ (k + 1)) →+ K 2).toIntLinearMap, continuous_of_discreteTopology⟩,
      fun σ ↦ by ext P; exact (map_nsmul (ρ σ) (2 ^ k) P.1).symm⟩
  16 ≤ Nat.card ((W.tateShafarevich.comap
    (map idG (incl (2 ^ (k + 1))) 1).hom.toAddMonoidHom).map
    (map idG mul2 1).hom.toAddMonoidHom))).card : ℝ) / (H : ℝ) < ε

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R2_H1_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4 E
  let S (a k : ℕ) : AddSubgroup (continuousCohomology 1 (torRep (E.quadraticTwist (a : ℤ)) 2)) :=
    higherSelmer2 (E.quadraticTwist (a : ℤ)) k
  let M (a : ℕ) : AddSubgroup (continuousCohomology 1 (torRep (E.quadraticTwist (a : ℤ)) 2)) :=
    selmer2 (E.quadraticTwist (a : ℤ))
  let t (a : ℕ) : ℕ :=
    Nat.card (nsmulAddMonoidHom (α := (E.quadraticTwist (a : ℤ)).Point) 2).ker
  have hfin : ∀ a, Squarefree a → Finite (M a) := fun a ha ↦ h1 E a ha
  have hle : ∀ a k, Squarefree a → S a k ≤ M a := fun a k _ ↦
    higherSelmer_le_selmer2 (E.quadraticTwist (a : ℤ)) k
  rcases two_torsion_card_cases E with hc | hc | hc
  · exact tendsto_zero_of_finite_depth S M t 1
      (fun a ha ↦ (twist_two_torsion_card E (a : ℤ) (by exact_mod_cast ha.ne_zero)).trans hc)
      hfin hle (h2 E hc)
  · exact tendsto_zero_of_finite_depth S M t 2
      (fun a ha ↦ (twist_two_torsion_card E (a : ℤ) (by exact_mod_cast ha.ne_zero)).trans hc)
      hfin hle (h3 E hc)
  · exact tendsto_zero_of_finite_depth S M t 4
      (fun a ha ↦ (twist_two_torsion_card E (a : ℤ) (by exact_mod_cast ha.ne_zero)).trans hc)
      hfin hle (h4 E hc)

end OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R2_H1_R1_H3_R1_H3_R2
