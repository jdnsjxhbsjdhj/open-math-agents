import OMAReductions.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R1_H2_R1_H3_R1_H1_R1
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Perfect
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-!
Reduction of `EllipticCurveRank.RatEllipticCurve._08375_le_density_rank_zero_one.R1.H2.R1.H2.R1.H3.R1.H1.R1.H1`.

Separates the target via the canonical 5-Selmer group `Sel_5(E)` (continuous Galois 1-cocycles
`Gal(Qbar/Q) -> E(Qbar)[5]` locally in the Kummer image over `R` and all `Q_p`, modulo
1-coboundaries):
1. `H1`: Bhargava-Shankar Theorem 1 (finiteness and average size at most 6 of `Sel_5(E)`).
2. `H2`: Dokchitser-Dokchitser 5-parity combined with the Cassels-Tate alternating pairing on
   `Sha(E)[5^inf]`: `Odd (dim_{F_5} Sel_5(E) + dim_{F_5} E(Q)[5]) <-> w E = true`.
3. `H3`: No full rational 5-torsion (`|E(Q)[5]| <= 5`).
4. `H4`: Surjectivity of multiplication by 5 on `E(Qbar)`.

Unconditionally proved inside this reduction:
- `natCard_five_torsion_eq_five_pow_log`: every finite 5-torsion abelian group has cardinality
  `5 ^ Nat.log 5 (Nat.card G)` via its canonical `ZMod 5`-vector space structure.
- `tors5_log_eq_ite`: `|E(Q)[5]| <= 5` forces `dim_{F_5} E(Q)[5] = if has5 E then 1 else 0`.
- `sel5_kummer_and_card`: equips `Sel_5(E)` with its canonical `F_5`-vector space structure (via
  equivalence with the quotient subgroup `Z_Sel / B^1`), proves `|Sel_5(E)| = 5 ^ log_5 |Sel_5(E)|`,
  and constructs the injective Kummer homomorphism `E(Q)/5E(Q) -> Sel_5(E)` via Galois invariance
  `E(Qbar)^{Gal(Qbar/Q)} = E(Q)`.
- `main`: combines `H1`, `H2`, `H3`, and `H4` to close the parent hypothesis.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve WeierstrassCurve.Affine Finset Filter
open scoped BigOperators Classical Real

private lemma baseChange_self_eq (W : WeierstrassCurve.Affine ℚ) : W.baseChange ℚ = W :=
  WeierstrassCurve.map_id W

private lemma natCard_five_torsion_eq_five_pow_log (G : Type*) [AddCommGroup G]
    (h5 : ∀ x : G, (5 : ℕ) • x = 0) (hfin : Finite G) :
    Nat.card G = 5 ^ Nat.log 5 (Nat.card G) := by
  have hmod : ∀ (n : ℕ) (y : G), (n % 5) • y = n • y := fun n y => by
    have hdiv : n = 5 * (n / 5) + n % 5 := (Nat.div_add_mod n 5).symm
    conv_rhs => rw [hdiv, add_nsmul, mul_nsmul, h5 y, nsmul_zero, zero_add]
  let _ : Module (ZMod 5) G :=
    { smul := fun a y => a.val • y
      one_smul := fun y => by
        change (1 : ZMod 5).val • y = y
        have h1 : (1 : ZMod 5).val = 1 := by decide
        rw [h1, one_nsmul]
      mul_smul := fun a b y => by
        change (a * b).val • y = a.val • (b.val • y)
        rw [ZMod.val_mul, hmod, Nat.mul_comm, mul_nsmul]
      smul_zero := fun a => nsmul_zero a.val
      smul_add := fun a x y => nsmul_add x y a.val
      add_smul := fun a b y => by
        change (a + b).val • y = a.val • y + b.val • y
        rw [ZMod.val_add, hmod, add_nsmul]
      zero_smul := fun y => by
        change (0 : ZMod 5).val • y = 0
        have h0 : (0 : ZMod 5).val = 0 := by decide
        rw [h0, zero_nsmul] }
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let _ : Fintype G := Fintype.ofFinite G
  have hcard : Nat.card G = 5 ^ Module.finrank (ZMod 5) G := by
    rw [Nat.card_eq_fintype_card]
    exact (FiniteField.pow_finrank_eq_card 5 G).symm
  rw [hcard, Nat.log_pow (by decide : 1 < 5)]

private lemma tors5_log_eq_ite (E : RatEllipticCurve)
    (hfin : Finite { Q : E.toWeierstrass.Point // (5 : ℕ) • Q = 0 })
    (hle : Nat.card { Q : E.toWeierstrass.Point // (5 : ℕ) • Q = 0 } ≤ 5) :
    Nat.log 5 (Nat.card { Q : E.toWeierstrass.Point // (5 : ℕ) • Q = 0 }) =
      if (∃ Q : E.toWeierstrass.Point, Q ≠ 0 ∧ (5 : ℕ) • Q = 0) then 1 else 0 := by
  let G : AddSubgroup E.toWeierstrass.Point :=
    { carrier := { Q | (5 : ℕ) • Q = 0 }
      zero_mem' := nsmul_zero 5
      add_mem' := fun {a b} ha hb => by
        change (5 : ℕ) • (a + b) = 0
        rw [nsmul_add, ha, hb, add_zero]
      neg_mem' := fun {a} ha => by
        change (5 : ℕ) • (-a) = 0
        rw [show (5 : ℕ) • (-a) = -((5 : ℕ) • a) from map_neg (nsmulAddMonoidHom 5) a, ha, neg_zero] }
  have heq : Nat.card { Q : E.toWeierstrass.Point // (5 : ℕ) • Q = 0 } = Nat.card G := rfl
  have hfin' : Finite G := hfin
  have h5 : ∀ x : G, (5 : ℕ) • x = 0 := fun x => Subtype.ext x.2
  have hpow := natCard_five_torsion_eq_five_pow_log G h5 hfin'
  rw [heq]
  set k := Nat.log 5 (Nat.card G)
  have hpow_le : 5 ^ k ≤ 5 := hpow ▸ hle
  by_cases hhas : ∃ Q : E.toWeierstrass.Point, Q ≠ 0 ∧ (5 : ℕ) • Q = 0
  · rw [if_pos hhas]
    obtain ⟨Q, hQne, hQ5⟩ := hhas
    have hgt1 : 1 < Nat.card G := by
      let _ : Fintype G := Fintype.ofFinite G
      rw [Nat.card_eq_fintype_card]
      exact Fintype.one_lt_card_iff.mpr ⟨⟨0, nsmul_zero 5⟩, ⟨Q, hQ5⟩,
        fun h => hQne (congrArg Subtype.val h).symm⟩
    have h5gt : 1 < 5 ^ k := hpow ▸ hgt1
    rcases k with _ | _ | k'
    · norm_num at h5gt
    · rfl
    · have : 25 ≤ 5 ^ (k' + 2) := by
        calc 25 = 5 ^ 2 := by norm_num
          _ ≤ 5 ^ (k' + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  · rw [if_neg hhas]
    have hsub : Subsingleton G := by
      refine ⟨fun a b => ?_⟩
      have ha : a.1 = 0 := by
        by_contra hne
        exact hhas ⟨a.1, hne, a.2⟩
      have hb : b.1 = 0 := by
        by_contra hne
        exact hhas ⟨b.1, hne, b.2⟩
      exact Subtype.ext (ha.trans hb.symm)
    have hcard1 : Nat.card G = 1 :=
      Nat.card_eq_one_iff_unique.mpr ⟨hsub, ⟨⟨0, nsmul_zero 5⟩⟩⟩
    change Nat.log 5 (Nat.card G) = 0
    rw [hcard1]
    decide

private lemma sel5_kummer_and_card (E : RatEllipticCurve)
    (hsurj : Function.Surjective
      (fun Q : (E.toWeierstrass.baseChange (AlgebraicClosure ℚ)).Point => (5 : ℕ) • Q))
    (hfin : Finite (
      let Q := AlgebraicClosure ℚ
      let G := Q ≃ₐ[ℚ] Q
      let W := E.toWeierstrass
      let loc (K : Type) [Field K] [CharZero K] (ξ : G → (W.baseChange Q).Point) :=
        ∀ ι : Q →ₐ[ℚ] AlgebraicClosure K,
          ∃ P : (W.baseChange (AlgebraicClosure K)).Point,
            ∀ (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (τ : G),
              (∀ x, σ (ι x) = ι (τ x)) →
              Point.map (W' := W) ι (ξ τ) = Point.map (W' := W) (σ.toAlgHom.restrictScalars ℚ) P - P
      Quot (fun ξ η :
        { ξ : G → (W.baseChange Q).Point //
          (∀ σ, (5 : ℕ) • ξ σ = 0) ∧
          (∀ σ τ, ξ (σ * τ) = ξ σ + Point.map (W' := W) σ.toAlgHom (ξ τ)) ∧
          (∃ S : Finset Q, ∀ σ τ : G, (∀ x ∈ S, σ x = τ x) → ξ σ = ξ τ) ∧
          loc ℝ ξ ∧ ∀ (p : ℕ) [Fact p.Prime], loc (Padic p) ξ } =>
        ∃ T : (W.baseChange Q).Point, (5 : ℕ) • T = 0 ∧
          ∀ σ : G, ξ.1 σ - η.1 σ = Point.map (W' := W) σ.toAlgHom T - T))) :
    let Q := AlgebraicClosure ℚ
    let G := Q ≃ₐ[ℚ] Q
    let W := E.toWeierstrass
    let loc (K : Type) [Field K] [CharZero K] (ξ : G → (W.baseChange Q).Point) :=
      ∀ ι : Q →ₐ[ℚ] AlgebraicClosure K,
        ∃ P : (W.baseChange (AlgebraicClosure K)).Point,
          ∀ (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (τ : G),
            (∀ x, σ (ι x) = ι (τ x)) →
            Point.map (W' := W) ι (ξ τ) = Point.map (W' := W) (σ.toAlgHom.restrictScalars ℚ) P - P
    let Sel := Quot (fun ξ η :
      { ξ : G → (W.baseChange Q).Point //
        (∀ σ, (5 : ℕ) • ξ σ = 0) ∧
        (∀ σ τ, ξ (σ * τ) = ξ σ + Point.map (W' := W) σ.toAlgHom (ξ τ)) ∧
        (∃ S : Finset Q, ∀ σ τ : G, (∀ x ∈ S, σ x = τ x) → ξ σ = ξ τ) ∧
        loc ℝ ξ ∧ ∀ (p : ℕ) [Fact p.Prime], loc (Padic p) ξ } =>
      ∃ T : (W.baseChange Q).Point, (5 : ℕ) • T = 0 ∧
        ∀ σ : G, ξ.1 σ - η.1 σ = Point.map (W' := W) σ.toAlgHom T - T)
    Nat.card (E.toWeierstrass.Point ⧸
      LinearMap.range ((5 : ℤ) • LinearMap.id :
        E.toWeierstrass.Point →ₗ[ℤ] E.toWeierstrass.Point)) ≤ Nat.card Sel ∧
    Nat.card Sel = 5 ^ Nat.log 5 (Nat.card Sel) := by
  let Qbar := AlgebraicClosure ℚ
  let GQ := Qbar ≃ₐ[ℚ] Qbar
  let galAct (σ : GQ) :
      (E.toWeierstrass.baseChange Qbar).Point →+ (E.toWeierstrass.baseChange Qbar).Point :=
    Point.map (W' := E.toWeierstrass) σ.toAlgHom
  let pointCastSelf : E.toWeierstrass.Point ≃+ (E.toWeierstrass.baseChange ℚ).Point := by
    have heq : E.toWeierstrass = E.toWeierstrass.baseChange ℚ :=
      (baseChange_self_eq E.toWeierstrass).symm
    cases heq
    exact AddEquiv.refl _
  let toQbar : E.toWeierstrass.Point →+ (E.toWeierstrass.baseChange Qbar).Point :=
    (Point.map (W' := E.toWeierstrass) (Algebra.ofId ℚ Qbar)).comp
      pointCastSelf.toAddMonoidHom
  have htoQbar_some : ∀ {x y : ℚ} (h : E.toWeierstrass.Nonsingular x y),
      toQbar (Point.some x y h) = Point.some (algebraMap ℚ Qbar x) (algebraMap ℚ Qbar y)
        ((E.toWeierstrass.baseChange_nonsingular (f := Algebra.ofId ℚ Qbar)
          (Algebra.ofId ℚ Qbar).injective x y).mpr (by rwa [baseChange_self_eq])) := by
    intro x y h
    have hcast :
        pointCastSelf (Point.some x y h) = Point.some x y (by rwa [baseChange_self_eq]) := by
      dsimp [pointCastSelf]
      generalize_proofs hp
      cases hp
      rfl
    change Point.map (W' := E.toWeierstrass) (Algebra.ofId ℚ Qbar)
      (pointCastSelf (Point.some x y h)) = _
    rw [hcast, Point.map_some]
    rfl
  have htoQbar_inj : Function.Injective toQbar :=
    (Point.map_injective (W' := E.toWeierstrass) (Algebra.ofId ℚ Qbar)).comp
      pointCastSelf.injective
  have hgalAct_toQbar : ∀ (σ : GQ) (P : E.toWeierstrass.Point),
      galAct σ (toQbar P) = toQbar P := by
    intro σ P
    dsimp [galAct, toQbar]
    rw [Point.map_map (W' := E.toWeierstrass)]
    congr 1
    ext x
    simp
  have hgalAct_mul : ∀ (σ τ : GQ) (P : (E.toWeierstrass.baseChange Qbar).Point),
      galAct (σ * τ) P = galAct σ (galAct τ P) := by
    intro σ τ P
    dsimp [galAct]
    rw [Point.map_map (W' := E.toWeierstrass)]
    rfl
  have hexists_fixed : ∀ Q : (E.toWeierstrass.baseChange Qbar).Point,
      (∀ σ : GQ, galAct σ Q = Q) → ∃ P : E.toWeierstrass.Point, toQbar P = Q := by
    intro Q hfix
    cases Q with
    | zero => exact ⟨0, map_zero _⟩
    | some x y hns =>
      have hx_fix : ∀ σ : GQ, σ x = x := by
        intro σ
        have h := hfix σ
        rw [show galAct σ (Point.some x y hns) = _ from Point.map_some _ _] at h
        exact (Point.some.inj h).1
      have hy_fix : ∀ σ : GQ, σ y = y := by
        intro σ
        have h := hfix σ
        rw [show galAct σ (Point.some x y hns) = _ from Point.map_some _ _] at h
        exact (Point.some.inj h).2
      have : Algebra.IsAlgebraic ℚ Qbar := AlgebraicClosure.isAlgebraic ℚ
      have : Algebra.IsSeparable ℚ Qbar := Algebra.IsAlgebraic.isSeparable_of_perfectField
      have : Normal ℚ Qbar := ⟨fun x => IsAlgClosed.splits _⟩
      have : IsGalois ℚ Qbar := ⟨⟩
      obtain ⟨x₀, hx₀⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr hx_fix
      obtain ⟨y₀, hy₀⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed y).mpr hy_fix
      have hns₀ : E.toWeierstrass.Nonsingular x₀ y₀ := by
        have h1 := E.toWeierstrass.baseChange_nonsingular
          (f := Algebra.ofId ℚ Qbar) (Algebra.ofId ℚ Qbar).injective x₀ y₀
        rw [baseChange_self_eq] at h1
        rw [← h1]
        change (E.toWeierstrass.baseChange Qbar).Nonsingular
          (algebraMap ℚ Qbar x₀) (algebraMap ℚ Qbar y₀)
        rw [hx₀, hy₀]
        exact hns
      refine ⟨Point.some x₀ y₀ hns₀, ?_⟩
      rw [htoQbar_some]
      congr 1
  let loc (K : Type) [Field K] [CharZero K] (ξ : GQ → (E.toWeierstrass.baseChange Qbar).Point) :=
    ∀ ι : Qbar →ₐ[ℚ] AlgebraicClosure K,
      ∃ P : (E.toWeierstrass.baseChange (AlgebraicClosure K)).Point,
        ∀ (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (τ : GQ),
          (∀ x, σ (ι x) = ι (τ x)) →
          Point.map (W' := E.toWeierstrass) ι (ξ τ) =
            Point.map (W' := E.toWeierstrass) (σ.toAlgHom.restrictScalars ℚ) P - P
  let Z : AddSubgroup (GQ → (E.toWeierstrass.baseChange Qbar).Point) :=
    { carrier := { ξ |
        (∀ σ, (5 : ℕ) • ξ σ = 0) ∧
        (∀ σ τ, ξ (σ * τ) = ξ σ + galAct σ (ξ τ)) ∧
        (∃ S : Finset Qbar, ∀ σ τ : GQ, (∀ x ∈ S, σ x = τ x) → ξ σ = ξ τ) ∧
        loc ℝ ξ ∧ ∀ (p : ℕ) [Fact p.Prime], loc (Padic p) ξ }
      zero_mem' := by
        refine ⟨fun _ => nsmul_zero 5, fun _ _ => by simp, ⟨∅, fun _ _ _ => rfl⟩,
          fun _ => ⟨0, fun _ _ _ => by simp⟩, fun p _ _ => ⟨0, fun _ _ _ => by simp⟩⟩
      add_mem' := by
        rintro ξ η ⟨hξ5, hξc, ⟨S₁, hS₁⟩, hξR, hξp⟩ ⟨hη5, hηc, ⟨S₂, hS₂⟩, hηR, hηp⟩
        refine ⟨fun σ => by change (5 : ℕ) • (ξ σ + η σ) = 0; rw [nsmul_add, hξ5, hη5, add_zero],
          fun σ τ => by
            change ξ (σ * τ) + η (σ * τ) = (ξ σ + η σ) + galAct σ (ξ τ + η τ)
            rw [hξc, hηc, map_add]; abel,
          ⟨S₁ ∪ S₂, fun σ τ h => by
            change ξ σ + η σ = ξ τ + η τ
            rw [hS₁ σ τ fun x hx => h x (Finset.mem_union_left _ hx),
              hS₂ σ τ fun x hx => h x (Finset.mem_union_right _ hx)]⟩,
          fun ι => ?_, fun p _ ι => ?_⟩
        · obtain ⟨Q₁, h₁⟩ := hξR ι
          obtain ⟨Q₂, h₂⟩ := hηR ι
          refine ⟨Q₁ + Q₂, fun σ τ h => ?_⟩
          change Point.map (W' := E.toWeierstrass) ι (ξ τ + η τ) = _
          rw [map_add, h₁ σ τ h, h₂ σ τ h, map_add]
          abel
        · obtain ⟨Q₁, h₁⟩ := hξp p ι
          obtain ⟨Q₂, h₂⟩ := hηp p ι
          refine ⟨Q₁ + Q₂, fun σ τ h => ?_⟩
          change Point.map (W' := E.toWeierstrass) ι (ξ τ + η τ) = _
          rw [map_add, h₁ σ τ h, h₂ σ τ h, map_add]
          abel
      neg_mem' := by
        rintro ξ ⟨hξ5, hξc, ⟨S, hS⟩, hξR, hξp⟩
        refine ⟨fun σ => by
            change (5 : ℕ) • (-ξ σ) = 0
            rw [show (5 : ℕ) • (-ξ σ) = -((5 : ℕ) • ξ σ) from
              map_neg (nsmulAddMonoidHom 5) (ξ σ), hξ5, neg_zero],
          fun σ τ => by
            change -ξ (σ * τ) = -ξ σ + galAct σ (-ξ τ)
            rw [hξc, map_neg]; abel,
          ⟨S, fun σ τ h => by change -ξ σ = -ξ τ; exact congrArg Neg.neg (hS σ τ h)⟩,
          fun ι => ?_, fun p _ ι => ?_⟩
        · obtain ⟨Q, hQ⟩ := hξR ι
          refine ⟨-Q, fun σ τ h => ?_⟩
          change Point.map (W' := E.toWeierstrass) ι (-ξ τ) = _
          rw [map_neg, hQ σ τ h, map_neg]
          abel
        · obtain ⟨Q, hQ⟩ := hξp p ι
          refine ⟨-Q, fun σ τ h => ?_⟩
          change Point.map (W' := E.toWeierstrass) ι (-ξ τ) = _
          rw [map_neg, hQ σ τ h, map_neg]
          abel }
  let B : AddSubgroup (GQ → (E.toWeierstrass.baseChange Qbar).Point) :=
    { carrier := { ξ | ∃ T : (E.toWeierstrass.baseChange Qbar).Point, (5 : ℕ) • T = 0 ∧
        ∀ σ : GQ, ξ σ = galAct σ T - T }
      zero_mem' := ⟨0, nsmul_zero 5, fun _ => by simp⟩
      add_mem' := by
        rintro ξ η ⟨T₁, hT₁, h₁⟩ ⟨T₂, hT₂, h₂⟩
        refine ⟨T₁ + T₂, by rw [nsmul_add, hT₁, hT₂, add_zero], fun σ => ?_⟩
        change ξ σ + η σ = _
        rw [h₁ σ, h₂ σ, map_add]
        abel
      neg_mem' := by
        rintro ξ ⟨T, hT, h⟩
        refine ⟨-T, by
          rw [show (5 : ℕ) • (-T) = -((5 : ℕ) • T) from map_neg (nsmulAddMonoidHom 5) T, hT,
            neg_zero], fun σ => ?_⟩
        change -ξ σ = _
        rw [h σ, map_neg]
        abel }
  let SelGrp := Z ⧸ B.addSubgroupOf Z
  let _ : AddCommGroup SelGrp := QuotientAddGroup.Quotient.addCommGroup (B.addSubgroupOf Z)
  let Rrel (ξ η : Z) : Prop :=
    ∃ T : (E.toWeierstrass.baseChange Qbar).Point, (5 : ℕ) • T = 0 ∧
      ∀ σ : GQ, ξ.1 σ - η.1 σ = galAct σ T - T
  have hEquiv : Quot Rrel ≃ SelGrp :=
    { toFun := Quot.lift (QuotientAddGroup.mk' (B.addSubgroupOf Z)) fun ξ η h => by
        rcases h with ⟨T, hT5, hT⟩
        apply QuotientAddGroup.eq.mpr
        refine ⟨-T, by
          rw [show (5 : ℕ) • (-T) = -((5 : ℕ) • T) from map_neg (nsmulAddMonoidHom 5) T, hT5,
            neg_zero], fun σ => ?_⟩
        change -ξ.1 σ + η.1 σ = galAct σ (-T) - -T
        have hσ := hT σ
        rw [map_neg]
        have h1 : -(ξ.1 σ - η.1 σ) = -(galAct σ T - T) := congrArg Neg.neg hσ
        calc -ξ.1 σ + η.1 σ = -(ξ.1 σ - η.1 σ) := by abel
          _ = -(galAct σ T - T) := h1
          _ = -galAct σ T - -T := by abel
      invFun := Quotient.lift (fun ξ : Z => Quot.mk Rrel ξ) fun ξ η h => by
        apply Quot.sound
        have h' : -ξ + η ∈ B.addSubgroupOf Z := (QuotientAddGroup.leftRel_apply).mp h
        rcases h' with ⟨T, hT5, hT⟩
        refine ⟨-T, by
          rw [show (5 : ℕ) • (-T) = -((5 : ℕ) • T) from map_neg (nsmulAddMonoidHom 5) T, hT5,
            neg_zero], fun σ => ?_⟩
        have hσ : -ξ.1 σ + η.1 σ = galAct σ T - T := hT σ
        rw [map_neg]
        have h1 : -(-ξ.1 σ + η.1 σ) = -(galAct σ T - T) := congrArg Neg.neg hσ
        calc ξ.1 σ - η.1 σ = -(-ξ.1 σ + η.1 σ) := by abel
          _ = -(galAct σ T - T) := h1
          _ = -galAct σ T - -T := by abel
      left_inv := fun x => Quot.inductionOn x fun _ => rfl
      right_inv := fun x => Quotient.inductionOn x fun _ => rfl }
  have _ : Finite (Quot Rrel) := hfin
  have hfinGrp : Finite SelGrp := Finite.of_equiv (Quot Rrel) hEquiv
  have hcard_eq : Nat.card (Quot Rrel) = Nat.card SelGrp := Nat.card_congr hEquiv
  have h5Grp : ∀ x : SelGrp, (5 : ℕ) • x = 0 := by
    intro x
    obtain ⟨ξ, rfl⟩ := QuotientAddGroup.mk_surjective x
    change QuotientAddGroup.mk ((5 : ℕ) • ξ) = 0
    have h0 : (5 : ℕ) • ξ = 0 := by
      ext σ
      exact ξ.2.1 σ
    rw [h0]
    rfl
  have hpow : Nat.card (Quot Rrel) = 5 ^ Nat.log 5 (Nat.card (Quot Rrel)) := by
    rw [hcard_eq]
    exact natCard_five_torsion_eq_five_pow_log SelGrp h5Grp hfinGrp
  have hpoint_lc : ∀ Q : (E.toWeierstrass.baseChange Qbar).Point,
      ∃ S : Finset Qbar, ∀ σ τ : GQ, (∀ x ∈ S, σ x = τ x) → galAct σ Q = galAct τ Q := by
    intro Q
    cases Q with
    | zero => exact ⟨∅, fun _ _ _ => rfl⟩
    | some x y hns =>
      refine ⟨{x, y}, fun σ τ h => ?_⟩
      dsimp only [galAct]
      rw [Point.map_some, Point.map_some]
      congr 1
      · exact h x (by simp)
      · exact h y (by simp)
  have hloc_glob : ∀ (K : Type) [Field K] [CharZero K]
      (Q₀ : (E.toWeierstrass.baseChange Qbar).Point),
      loc K (fun σ => galAct σ Q₀ - Q₀) := by
    intro K _ _ Q₀ ι
    refine ⟨Point.map (W' := E.toWeierstrass) ι Q₀, fun σ τ hcomm => ?_⟩
    rw [map_sub]
    congr 1
    dsimp only [galAct]
    rw [Point.map_map (W' := E.toWeierstrass), Point.map_map (W' := E.toWeierstrass)]
    have hcomp : ι.comp τ.toAlgHom = (σ.toAlgHom.restrictScalars ℚ).comp ι := by
      ext x
      exact (hcomm x).symm
    rw [hcomp]
  let div5 (P : E.toWeierstrass.Point) : (E.toWeierstrass.baseChange Qbar).Point :=
    (hsurj (toQbar P)).choose
  have hdiv5 (P : E.toWeierstrass.Point) : (5 : ℕ) • div5 P = toQbar P :=
    (hsurj (toQbar P)).choose_spec
  let mkZ (P : E.toWeierstrass.Point) : Z :=
    ⟨fun σ => galAct σ (div5 P) - div5 P,
      fun σ => by rw [nsmul_sub, ← map_nsmul, hdiv5 P, hgalAct_toQbar, sub_self],
      fun σ τ => by dsimp only; rw [hgalAct_mul, map_sub]; abel,
      by
        obtain ⟨S, hS⟩ := hpoint_lc (div5 P)
        exact ⟨S, fun σ τ h => congrArg (· - div5 P) (hS σ τ h)⟩,
      hloc_glob ℝ (div5 P),
      fun p _ => hloc_glob (Padic p) (div5 P)⟩
  let mkSel := QuotientAddGroup.mk' (B.addSubgroupOf Z)
  let δ : E.toWeierstrass.Point →+ SelGrp :=
    { toFun := fun P => mkSel (mkZ P)
      map_zero' := by
        change mkSel _ = 0
        rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
        refine ⟨div5 0, ?_, fun _ => rfl⟩
        rw [hdiv5 0, map_zero]
      map_add' := fun P₁ P₂ => by
        rw [← map_add]
        apply QuotientAddGroup.eq.mpr
        change -(mkZ (P₁ + P₂)).1 + ((mkZ P₁).1 + (mkZ P₂).1) ∈ B
        refine ⟨div5 P₁ + div5 P₂ - div5 (P₁ + P₂), ?_, fun σ => ?_⟩
        · rw [nsmul_sub, nsmul_add, hdiv5 P₁, hdiv5 P₂, hdiv5 (P₁ + P₂), map_add, sub_self]
        · change -(galAct σ (div5 (P₁ + P₂)) - div5 (P₁ + P₂)) +
            ((galAct σ (div5 P₁) - div5 P₁) + (galAct σ (div5 P₂) - div5 P₂)) = _
          rw [map_sub, map_add]
          abel }
  let N : Submodule ℤ E.toWeierstrass.Point :=
    LinearMap.range ((5 : ℤ) • LinearMap.id : E.toWeierstrass.Point →ₗ[ℤ] E.toWeierstrass.Point)
  have hker : ∀ P : E.toWeierstrass.Point, δ P = 0 ↔ P ∈ N := by
    intro P
    constructor
    · intro h0
      change mkSel _ = 0 at h0
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at h0
      rcases h0 with ⟨T, hT5, hT⟩
      have hfix : ∀ σ : GQ, galAct σ (div5 P - T) = div5 P - T := by
        intro σ
        have hσ : galAct σ (div5 P) - div5 P = galAct σ T - T := hT σ
        rw [map_sub]
        have h0' : (galAct σ (div5 P) - galAct σ T) - (div5 P - T) = 0 := by
          calc (galAct σ (div5 P) - galAct σ T) - (div5 P - T)
              = (galAct σ (div5 P) - div5 P) - (galAct σ T - T) := by abel
            _ = 0 := by rw [hσ, sub_self]
        exact sub_eq_zero.mp h0'
      obtain ⟨P₀, hP₀⟩ := hexists_fixed (div5 P - T) hfix
      refine ⟨P₀, ?_⟩
      apply htoQbar_inj
      change toQbar ((5 : ℤ) • P₀) = toQbar P
      rw [show (5 : ℤ) • P₀ = (5 : ℕ) • P₀ from natCast_zsmul P₀ 5, map_nsmul, hP₀,
        nsmul_sub, hdiv5 P, hT5, sub_zero]
    · rintro ⟨P₀, rfl⟩
      change mkSel _ = 0
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
      refine ⟨div5 ((5 : ℤ) • P₀) - toQbar P₀, ?_, fun σ => ?_⟩
      · rw [nsmul_sub, hdiv5, ← map_nsmul,
          show (5 : ℤ) • P₀ = (5 : ℕ) • P₀ from natCast_zsmul P₀ 5, sub_self]
      · change galAct σ (div5 ((5 : ℤ) • P₀)) - div5 ((5 : ℤ) • P₀) = _
        rw [map_sub, hgalAct_toQbar]
        abel
  let φ : (E.toWeierstrass.Point ⧸ N) → SelGrp :=
    Quotient.lift (fun P => δ P) fun P₁ P₂ h => by
      have hmem : -P₁ + P₂ ∈ N := (QuotientAddGroup.leftRel_apply).mp h
      have h0 : δ (-P₁ + P₂) = 0 := (hker (-P₁ + P₂)).mpr hmem
      rw [map_add, map_neg] at h0
      exact neg_add_eq_zero.mp h0
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    obtain ⟨P₁, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨P₂, rfl⟩ := QuotientAddGroup.mk_surjective y
    apply QuotientAddGroup.eq.mpr
    have hsub : δ (-P₁ + P₂) = 0 := by
      rw [map_add, map_neg]
      exact neg_add_eq_zero.mpr hxy
    exact (hker (-P₁ + P₂)).mp hsub
  have hcard_le : Nat.card (E.toWeierstrass.Point ⧸ N) ≤ Nat.card (Quot Rrel) := by
    rw [hcard_eq]
    exact Nat.card_le_card_of_injective φ hφ_inj
  exact ⟨hcard_le, hpow⟩

/-- Bhargava-Shankar Theorem 1: for every rational elliptic curve `E`, its canonical 5-Selmer
group `Sel_5(E)` is finite, and its average cardinality over `heightLE H` is asymptotically at
most `6`. -/
def H1 : Prop :=
  let Q := AlgebraicClosure ℚ
  let G := Q ≃ₐ[ℚ] Q
  let Sel (E : RatEllipticCurve) : Type :=
    let W := E.toWeierstrass
    let loc (K : Type) [Field K] [CharZero K] (ξ : G → (W.baseChange Q).Point) :=
      ∀ ι : Q →ₐ[ℚ] AlgebraicClosure K,
        ∃ P : (W.baseChange (AlgebraicClosure K)).Point,
          ∀ (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (τ : G),
            (∀ x, σ (ι x) = ι (τ x)) →
            Point.map (W' := W) ι (ξ τ) = Point.map (W' := W) (σ.toAlgHom.restrictScalars ℚ) P - P
    Quot (fun ξ η :
      { ξ : G → (W.baseChange Q).Point //
        (∀ σ, (5 : ℕ) • ξ σ = 0) ∧
        (∀ σ τ, ξ (σ * τ) = ξ σ + Point.map (W' := W) σ.toAlgHom (ξ τ)) ∧
        (∃ S : Finset Q, ∀ σ τ : G, (∀ x ∈ S, σ x = τ x) → ξ σ = ξ τ) ∧
        loc ℝ ξ ∧ ∀ (p : ℕ) [Fact p.Prime], loc (Padic p) ξ } =>
      ∃ T : (W.baseChange Q).Point, (5 : ℕ) • T = 0 ∧
        ∀ σ : G, ξ.1 σ - η.1 σ = Point.map (W' := W) σ.toAlgHom T - T)
  (∀ E : RatEllipticCurve, Finite (Sel E)) ∧
  ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in atTop,
    ∀ T : Finset RatEllipticCurve, (T : Set RatEllipticCurve) = heightLE H →
      (∑ E ∈ T, (Nat.card (Sel E) : ℝ)) ≤ (6 + ε) * (T.card : ℝ)

/-- Dokchitser-Dokchitser 5-parity combined with the Cassels-Tate alternating pairing on
`Sha(E)[5^inf]`: the parity of `dim_{F_5} Sel_5(E) + dim_{F_5} E(Q)[5]` equals the analytic root
number sign `w E`. -/
def H2 : Prop :=
  let Q := AlgebraicClosure ℚ
  let G := Q ≃ₐ[ℚ] Q
  let Sel (E : RatEllipticCurve) : Type :=
    let W := E.toWeierstrass
    let loc (K : Type) [Field K] [CharZero K] (ξ : G → (W.baseChange Q).Point) :=
      ∀ ι : Q →ₐ[ℚ] AlgebraicClosure K,
        ∃ P : (W.baseChange (AlgebraicClosure K)).Point,
          ∀ (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (τ : G),
            (∀ x, σ (ι x) = ι (τ x)) →
            Point.map (W' := W) ι (ξ τ) = Point.map (W' := W) (σ.toAlgHom.restrictScalars ℚ) P - P
    Quot (fun ξ η :
      { ξ : G → (W.baseChange Q).Point //
        (∀ σ, (5 : ℕ) • ξ σ = 0) ∧
        (∀ σ τ, ξ (σ * τ) = ξ σ + Point.map (W' := W) σ.toAlgHom (ξ τ)) ∧
        (∃ S : Finset Q, ∀ σ τ : G, (∀ x ∈ S, σ x = τ x) → ξ σ = ξ τ) ∧
        loc ℝ ξ ∧ ∀ (p : ℕ) [Fact p.Prime], loc (Padic p) ξ } =>
      ∃ T : (W.baseChange Q).Point, (5 : ℕ) • T = 0 ∧
        ∀ σ : G, ξ.1 σ - η.1 σ = Point.map (W' := W) σ.toAlgHom T - T)
  let w (E : RatEllipticCurve) : Bool :=
    if ∃ (N : ℕ) (Λ : ℂ → ℂ), 0 < N ∧ Differentiable ℂ Λ ∧
      (∀ s : ℂ, (3 / 2 : ℝ) < s.re →
        Λ s = (N : ℂ) ^ (s / 2) * (2 * π : ℂ) ^ (-s) * Complex.Gamma s *
          E.toWeierstrass.LSeries s) ∧ (∀ s : ℂ, Λ (2 - s) = -Λ s)
    then true else false
  ∀ E : RatEllipticCurve,
    Odd (Nat.log 5 (Nat.card (Sel E)) +
      Nat.log 5 (Nat.card { P : E.toWeierstrass.Point // (5 : ℕ) • P = 0 })) ↔
      w E = true

/-- No full rational 5-torsion: every rational elliptic curve has at most 5 rational 5-torsion
points (elementary consequence of `sqrt 5 notin Q` via Tate normal form). -/
def H3 : Prop :=
  ∀ E : RatEllipticCurve,
    Finite { P : E.toWeierstrass.Point // (5 : ℕ) • P = 0 } ∧
    Nat.card { P : E.toWeierstrass.Point // (5 : ℕ) • P = 0 } ≤ 5

/-- Multiplication by 5 is surjective on `E(Qbar)` for every rational elliptic curve `E`. -/
def H4 : Prop :=
  ∀ E : RatEllipticCurve,
    Function.Surjective
      (fun Q : (E.toWeierstrass.baseChange (AlgebraicClosure ℚ)).Point => (5 : ℕ) • Q)

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4
  rcases h1 with ⟨hfin_sel, hbs⟩
  intro ε hε
  filter_upwards [hbs ε hε] with H havg T hT
  refine (Finset.sum_le_sum fun E _ => ?_).trans (havg T hT)
  set P := E.toWeierstrass.Point
  set r := Nat.log 5 (Nat.card (P ⧸ LinearMap.range ((5 : ℤ) • LinearMap.id : P →ₗ[ℤ] P)))
  set has5 : Prop := ∃ Q : P, Q ≠ 0 ∧ (5 : ℕ) • Q = 0
  set w : Bool :=
    if ∃ (N : ℕ) (Λ : ℂ → ℂ), 0 < N ∧ Differentiable ℂ Λ ∧
      (∀ s : ℂ, (3 / 2 : ℝ) < s.re →
        Λ s = (N : ℂ) ^ (s / 2) * (2 * π : ℂ) ^ (-s) * Complex.Gamma s *
          E.toWeierstrass.LSeries s) ∧ (∀ s : ℂ, Λ (2 - s) = -Λ s)
    then true else false
  obtain ⟨hcard_le, hsel_pow⟩ := sel5_kummer_and_card E (h4 E) (hfin_sel E)
  set Qbar := AlgebraicClosure ℚ
  set GQ := Qbar ≃ₐ[ℚ] Qbar
  let loc (K : Type) [Field K] [CharZero K] (ξ : GQ → (E.toWeierstrass.baseChange Qbar).Point) :=
    ∀ ι : Qbar →ₐ[ℚ] AlgebraicClosure K,
      ∃ P₀ : (E.toWeierstrass.baseChange (AlgebraicClosure K)).Point,
        ∀ (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (τ : GQ),
          (∀ x, σ (ι x) = ι (τ x)) →
          Point.map (W' := E.toWeierstrass) ι (ξ τ) =
            Point.map (W' := E.toWeierstrass) (σ.toAlgHom.restrictScalars ℚ) P₀ - P₀
  set Sel := Quot (fun ξ η :
    { ξ : GQ → (E.toWeierstrass.baseChange Qbar).Point //
      (∀ σ, (5 : ℕ) • ξ σ = 0) ∧
      (∀ σ τ, ξ (σ * τ) = ξ σ + Point.map (W' := E.toWeierstrass) σ.toAlgHom (ξ τ)) ∧
      (∃ S : Finset Qbar, ∀ σ τ : GQ, (∀ x ∈ S, σ x = τ x) → ξ σ = ξ τ) ∧
      loc ℝ ξ ∧ ∀ (p : ℕ) [Fact p.Prime], loc (Padic p) ξ } =>
    ∃ T : (E.toWeierstrass.baseChange Qbar).Point, (5 : ℕ) • T = 0 ∧
      ∀ σ : GQ, ξ.1 σ - η.1 σ = Point.map (W' := E.toWeierstrass) σ.toAlgHom T - T)
  set s5 := Nat.log 5 (Nat.card Sel)
  have hr_le : r ≤ s5 := Nat.log_mono_right hcard_le
  have htors := tors5_log_eq_ite E (h3 E).1 (h3 E).2
  have hpar_raw : Odd (s5 + (if has5 then 1 else 0)) ↔ w = true := by
    have h2E := h2 E
    dsimp only at h2E
    rwa [htors] at h2E
  have hs5_odd : Odd s5 ↔ ((w = true) ≠ has5) := by
    by_cases hhas : has5
    · simp only [hhas, if_true, Nat.odd_add_one] at hpar_raw
      simp only [hhas, ne_eq, eq_iff_iff, iff_true]
      exact ⟨fun h => fun hw => (hpar_raw.mpr hw) h,
        fun hnw => by_contra fun hn => hnw (hpar_raw.mp hn)⟩
    · simp only [hhas, if_false, add_zero] at hpar_raw
      simp only [hhas, ne_eq, eq_iff_iff, iff_false, not_not]
      exact hpar_raw
  have hexp_le : (if (Odd r ↔ ((w = true) ≠ has5)) then r else r + 1) ≤ s5 := by
    split_ifs with hcond
    · exact hr_le
    · have hne : r ≠ s5 := by
        intro heq
        rw [heq] at hcond
        exact hcond hs5_odd
      omega
  calc (5 : ℝ) ^ (if (Odd r ↔ ((w = true) ≠ has5)) then r else r + 1)
      ≤ (5 : ℝ) ^ s5 := pow_le_pow_right₀ (by norm_num) hexp_le
    _ = ((5 ^ s5 : ℕ) : ℝ) := by norm_cast
    _ = (Nat.card Sel : ℝ) := by rw [← hsel_pow]

end OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
