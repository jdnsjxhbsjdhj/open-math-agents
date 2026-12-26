import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
2-Descent Reduction for Positive Squarefree Twists of Rank at Least Two

Reduces the density-zero statement for positive squarefree quadratic twists of Mordell-Weil
rank at least two to three canonical ingredients of 2-descent:
1. `H1`: Mordell-Weil finite generation for positive squarefree quadratic twists.
2. `H2`: Invariance of the rational 2-torsion subgroup under nonzero quadratic twists.
3. `H3`: Density zero for positive squarefree twists with weak Mordell-Weil quotient size
   at least `4 * |E(ℚ)[2]|`.

In `main`, we prove the finitely generated abelian group index formula
`|G / 2G| = 2 ^ (finrank ℤ G) * |G[2]|` via the structure theorem, deduce
`2 ≤ twistRank E a ↔ 4 * |E(ℚ)[2]| ≤ |E^a(ℚ) / 2 E^a(ℚ)|`, and conclude directly.
-/

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R2

open EllipticCurveRank Finset Filter
open scoped Topology Classical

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

/-- Mordell-Weil finite generation for positive squarefree quadratic twists. -/
def H1 : Prop :=
  ∀ (E : RatEllipticCurve) (a : ℕ), Squarefree a →
    Module.Finite ℤ (E.quadraticTwist (a : ℤ)).Point

/-- Rational 2-torsion is invariant as a group under nonzero quadratic twists. -/
def H2 : Prop :=
  ∀ (E : RatEllipticCurve) (a : ℤ), a ≠ 0 →
    Nonempty
      ((nsmulAddMonoidHom 2 : (E.quadraticTwist a).Point →+ (E.quadraticTwist a).Point).ker ≃+
       (nsmulAddMonoidHom 2 : E.toWeierstrass.Point →+ E.toWeierstrass.Point).ker)

/-- Positive squarefree twists with weak Mordell-Weil quotient size at least `4 * |E(ℚ)[2]|`
have natural density zero. -/
def H3 : Prop :=
  ∀ E : RatEllipticCurve,
    Tendsto (fun H : ℕ ↦
      (((Icc 1 H).filter (fun a : ℕ ↦ Squarefree a ∧
        4 * Nat.card (nsmulAddMonoidHom 2 : E.toWeierstrass.Point →+ E.toWeierstrass.Point).ker ≤
          Nat.card ((E.quadraticTwist (a : ℤ)).Point ⧸
            (nsmulAddMonoidHom 2 : (E.quadraticTwist (a : ℤ)).Point →+
              (E.quadraticTwist (a : ℤ)).Point).range))).card : ℝ) / H)
      atTop (𝓝 0)

theorem main : H1 → H2 → H3 →
    OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1.H1 := by
  intro hmw htors hweak E
  apply (hweak E).congr
  intro H
  apply congrArg (fun S : Finset ℕ ↦ (S.card : ℝ) / H)
  ext a
  simp only [mem_filter]
  constructor
  · rintro ⟨haI, haSq, hle⟩
    refine ⟨haI, haSq, ?_⟩
    have : Module.Finite ℤ (E.quadraticTwist (a : ℤ)).Point := hmw E a haSq
    obtain ⟨hcard, hpos⟩ := card_quot_two_eq (E.quadraticTwist (a : ℤ)).Point
    have haNe : (a : ℤ) ≠ 0 := by exact_mod_cast haSq.ne_zero
    obtain ⟨et⟩ := htors E (a : ℤ) haNe
    have htk : Nat.card (nsmulAddMonoidHom 2 : (E.quadraticTwist (a : ℤ)).Point →+ _).ker =
        Nat.card (nsmulAddMonoidHom 2 : E.toWeierstrass.Point →+ _).ker :=
      Nat.card_congr et.toEquiv
    rw [htk] at hcard hpos
    rw [hcard] at hle
    have hpow : 4 ≤ 2 ^ E.twistRank (a : ℤ) := Nat.le_of_mul_le_mul_right hle hpos
    by_contra hlt
    have hr : E.twistRank (a : ℤ) ≤ 1 := by omega
    have : 2 ^ E.twistRank (a : ℤ) ≤ 2 := by
      calc 2 ^ E.twistRank (a : ℤ) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) hr
      _ = 2 := by norm_num
    omega
  · rintro ⟨haI, haSq, hr⟩
    refine ⟨haI, haSq, ?_⟩
    have : Module.Finite ℤ (E.quadraticTwist (a : ℤ)).Point := hmw E a haSq
    obtain ⟨hcard, _⟩ := card_quot_two_eq (E.quadraticTwist (a : ℤ)).Point
    have haNe : (a : ℤ) ≠ 0 := by exact_mod_cast haSq.ne_zero
    obtain ⟨et⟩ := htors E (a : ℤ) haNe
    have htk : Nat.card (nsmulAddMonoidHom 2 : (E.quadraticTwist (a : ℤ)).Point →+ _).ker =
        Nat.card (nsmulAddMonoidHom 2 : E.toWeierstrass.Point →+ _).ker :=
      Nat.card_congr et.toEquiv
    rw [htk] at hcard
    rw [hcard]
    have h4 : 4 ≤ 2 ^ E.twistRank (a : ℤ) := by
      calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ E.twistRank (a : ℤ) := Nat.pow_le_pow_right (by decide) hr
    exact Nat.mul_le_mul_right _ h4

end OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R2
