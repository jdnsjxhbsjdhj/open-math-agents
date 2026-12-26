import OMAStatements.S_mo_346697
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.ValuativeRel
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.WittVector.Compare
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.WittVector.Isocrystal
import Mathlib.RingTheory.WittVector.Teichmuller

/-!
# Disproof of MathOverflow 346697

We refute `OMA.S_mo_346697.main` (`Question1 ∨ Question2a ∨ Question2b ∨ Question2c`), answering
all four questions of https://mathoverflow.net/questions/346697 in the negative.

## Counterexample
- Base non-archimedean local field: `K = ℚ_[3]` with ring of integers `OK = ℤ_[3]`, uniformizer
  `π = 3`, and residue field `k_K ≃+* ZMod 3` of cardinality `q = 3`.
- Completed maximal unramified extension: `L = FractionRing (WittVector 3 kBar)` where
  `kBar = AlgebraicClosure (ZMod 3)`, with ring of integers `OL = WittVector 3 kBar` and
  Frobenius automorphism `σ = WittVector.FractionRing.frobenius 3 kBar` fixing `K` exactly.
- Unramified connected reductive group: the 1-dimensional norm-one torus
  `G = SO_2 = {[[x, -y], [y, x]] : x^2 + y^2 = 1} ⊆ GL_2` over `ℚ_[3]`. It is smooth,
  geometrically integral (`Ω ⊗ K[G] ≃ₐ Ω[T; T⁻¹]`), reductive (no nontrivial unipotent matrices),
  quasi-split (`B = G` is commutative hence solvable), and split over `L` via the Teichmüller
  lift `u = teichmuller 3 α ∈ OL` of a square root `α ∈ kBar` of `-1` (`u^2 = -1`, `σ(u) = -u`).
- Basic element: `b = [[5/3, (4/3)u], [-(4/3)u, 5/3]] ∈ SO_2(L)`, corresponding to `3 ∈ Lˣ`
  under `χ(A) = A 0 0 + u * A 1 0`. Since `σ(b) = b⁻¹`, we have `σ^2(b) = b` and `b * σ(b) = 1`,
  so `b` is 2-decent with trivial central cocharacter, hence basic in Kottwitz's sense.
- Obstruction: `χ(g⁻¹ * b * σ(g)) = 3 * (χ(g) * σ(χ(g)))⁻¹` always has odd `3`-adic valuation
  `1 - 2 * v_3(χ(g))`, whereas any `a ∈ SO_2(ℚ_[3])` satisfies `χ(a) * σ(χ(a)) = 1`, forcing
  `v_3(χ(a)) = 0` (even). Hence `[b] ∩ SO_2(ℚ_[3]) = ∅`.
-/

namespace OMA.P_mo_346697

open OMA.S_mo_346697

private abbrev kBar : Type := AlgebraicClosure (ZMod 3)
private abbrev OL3 : Type := WittVector 3 kBar
private abbrev L3 : Type := FractionRing OL3

private instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

private instance instCharPKBar : CharP kBar 3 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 3) kBar).injective 3

private instance instPerfectRingKBar : PerfectRing kBar 3 :=
  PerfectField.toPerfectRing 3

private lemma three_ne_zero_OL3 : (3 : OL3) ≠ 0 :=
  (WittVector.irreducible (p := 3) (k := kBar)).ne_zero

private lemma three_ne_zero_L3 : (3 : L3) ≠ 0 := by
  intro h
  have h1 : algebraMap OL3 L3 (3 : OL3) = algebraMap OL3 L3 0 := by
    rw [map_ofNat, map_zero, h]
  exact three_ne_zero_OL3 (IsFractionRing.injective OL3 L3 h1)

private lemma two_ne_zero_kBar : (2 : kBar) ≠ 0 := by
  intro h
  have h0 : algebraMap (ZMod 3) kBar (2 : ZMod 3) = algebraMap (ZMod 3) kBar 0 := by
    rw [map_ofNat, map_zero, h]
  have h2 : (2 : ZMod 3) = 0 := (algebraMap (ZMod 3) kBar).injective h0
  have hv : ((2 : ℕ) : ZMod 3).val = (0 : ZMod 3).val := congrArg ZMod.val h2
  rw [ZMod.val_natCast, ZMod.val_zero] at hv
  norm_num at hv

private lemma neg_one_ne_one_kBar : (-1 : kBar) ≠ 1 := by
  intro h
  apply two_ne_zero_kBar
  calc
    (2 : kBar) = 1 - (-1) := by ring
    _ = 1 - 1 := by rw [h]
    _ = 0 := sub_self 1

private lemma two_ne_zero_padic : (2 : ℚ_[3]) ≠ 0 := by
  norm_num

private lemma two_ne_zero_of_alg {F : Type} [Field F] [Algebra ℚ_[3] F] :
    (2 : F) ≠ 0 := by
  intro h
  have h1 : algebraMap ℚ_[3] F (2 : ℚ_[3]) = algebraMap ℚ_[3] F 0 := by
    rw [map_ofNat, map_zero, h]
  exact two_ne_zero_padic ((algebraMap ℚ_[3] F).injective h1)

/-! ### Part 1: `ℚ_[3]` as a non-archimedean local field and `L3 = K̂^{nr}` -/

private instance instIsValuativeTopologyPadic : IsValuativeTopology ℚ_[3] := by
  apply IsValuativeTopology.of_zero
  intro s
  rw [Metric.mem_nhds_iff]
  constructor
  · rintro ⟨ε, hε, hball⟩
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (show (3 : ℝ)⁻¹ < 1 by norm_num)
    let x₀ : ℚ_[3] := (3 : ℚ_[3]) ^ n
    have hx₀ : x₀ ≠ 0 := pow_ne_zero n (by norm_num)
    have hvx₀ : ValuativeRel.valuation ℚ_[3] x₀ ≠ 0 := (Valuation.ne_zero_iff _).mpr hx₀
    refine ⟨Units.mk0 _ hvx₀, fun z hz => hball ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    by_cases hz0 : z = 0
    · simpa [hz0] using hε
    · have hmv : Padic.mulValuation z < Padic.mulValuation x₀ :=
        (ValuativeRel.isEquiv (ValuativeRel.valuation ℚ_[3]) Padic.mulValuation).lt_iff_lt.mp hz
      have hnz : Padic.mulValuation z ≠ 0 := (Valuation.ne_zero_iff _).mpr hz0
      have hnx : Padic.mulValuation x₀ ≠ 0 := (Valuation.ne_zero_iff _).mpr hx₀
      have hlog :
          WithZero.log (Padic.mulValuation z) < WithZero.log (Padic.mulValuation x₀) := by
        rw [← WithZero.exp_lt_exp, WithZero.exp_log hnz, WithZero.exp_log hnx]
        exact hmv
      have hnorm : ‖z‖ < ‖x₀‖ := by
        rw [Padic.norm_eq_zpow_log_mulValuation hz0, Padic.norm_eq_zpow_log_mulValuation hx₀]
        exact zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 3) hlog
      have hnx₀ : ‖x₀‖ = (3 : ℝ)⁻¹ ^ n := by
        dsimp [x₀]
        rw [norm_pow]
        have hp3 : ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := by
          change ‖((3 : ℕ) : ℚ_[3])‖ = ((3 : ℕ) : ℝ)⁻¹
          exact Padic.norm_p
        rw [hp3]
      exact lt_trans hnorm (hnx₀ ▸ hn)
  · rintro ⟨γ, hsub⟩
    obtain ⟨x₀, hx₀⟩ :=
      ValuativeRel.valuation_surjective (K := ℚ_[3]) (γ : ValuativeRel.ValueGroupWithZero ℚ_[3])
    have hx₀_ne : x₀ ≠ 0 := by
      intro h
      rw [h, map_zero] at hx₀
      exact γ.ne_zero hx₀.symm
    refine ⟨‖x₀‖, norm_pos_iff.mpr hx₀_ne, fun z hz => hsub ?_⟩
    rw [Metric.mem_ball, dist_zero_right] at hz
    show ValuativeRel.valuation ℚ_[3] z < (γ : ValuativeRel.ValueGroupWithZero ℚ_[3])
    rw [← hx₀]
    by_cases hz0 : z = 0
    · rw [hz0, map_zero]
      exact lt_of_le_of_ne zero_le (by rw [hx₀]; exact γ.ne_zero.symm)
    · rw [(ValuativeRel.isEquiv (ValuativeRel.valuation ℚ_[3]) Padic.mulValuation).lt_iff_lt]
      rw [Padic.norm_eq_zpow_log_mulValuation hz0, Padic.norm_eq_zpow_log_mulValuation hx₀_ne] at hz
      have hlog :
          WithZero.log (Padic.mulValuation z) < WithZero.log (Padic.mulValuation x₀) :=
        (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).mp hz
      have hnz : Padic.mulValuation z ≠ 0 := (Valuation.ne_zero_iff _).mpr hz0
      have hnx : Padic.mulValuation x₀ ≠ 0 := (Valuation.ne_zero_iff _).mpr hx₀_ne
      rw [← WithZero.exp_log hnz, ← WithZero.exp_log hnx]
      exact WithZero.exp_lt_exp.mpr hlog

private instance instLocalFieldPadic : IsNonarchimedeanLocalField ℚ_[3] where

private lemma range_padicInt (y : ℚ_[3]) :
    (∃ x : ℤ_[3], algebraMap ℤ_[3] ℚ_[3] x = y) ↔ ValuativeRel.valuation ℚ_[3] y ≤ 1 := by
  classical
  have heq : ValuativeRel.valuation ℚ_[3] y ≤ 1 ↔ Padic.mulValuation y ≤ 1 :=
    (ValuativeRel.isEquiv (ValuativeRel.valuation ℚ_[3]) Padic.mulValuation).le_one_iff_le_one
  rw [heq]
  constructor
  · rintro ⟨x, rfl⟩
    by_cases hx : (x : ℚ_[3]) = 0
    · simp [hx]
    · have hn : ‖(x : ℚ_[3])‖ ≤ 1 := x.norm_le_one
      rw [Padic.norm_le_one_iff_val_nonneg] at hn
      have hmv : Padic.mulValuation (x : ℚ_[3]) = WithZero.exp (-(x : ℚ_[3]).valuation) := by
        simp only [Padic.mulValuation, Valuation.coe_mk, MonoidWithZeroHom.coe_mk,
          ZeroHom.coe_mk, if_neg hx]
      change Padic.mulValuation (x : ℚ_[3]) ≤ 1
      rw [hmv, ← WithZero.exp_zero]
      exact WithZero.exp_le_exp.mpr (by linarith)
  · intro hy
    by_cases hy0 : y = 0
    · exact ⟨0, by simp [hy0]⟩
    · have hmv : Padic.mulValuation y = WithZero.exp (-y.valuation) := by
        simp only [Padic.mulValuation, Valuation.coe_mk, MonoidWithZeroHom.coe_mk,
          ZeroHom.coe_mk, if_neg hy0]
      rw [hmv, ← WithZero.exp_zero] at hy
      have hv : 0 ≤ y.valuation := by linarith [WithZero.exp_le_exp.mp hy]
      exact ⟨⟨y, (Padic.norm_le_one_iff_val_nonneg y).mpr hv⟩, rfl⟩

private lemma maxIdeal_OL3_eq :
    IsLocalRing.maximalIdeal OL3 = Ideal.span {(3 : OL3)} :=
  (IsDiscreteValuationRing.irreducible_iff_uniformizer (3 : OL3)).mp
    (WittVector.irreducible (p := 3) (k := kBar))

private lemma maxIdeal_W3_eq :
    IsLocalRing.maximalIdeal (WittVector 3 (ZMod 3)) =
      Ideal.span {(3 : WittVector 3 (ZMod 3))} :=
  (IsDiscreteValuationRing.irreducible_iff_uniformizer (3 : WittVector 3 (ZMod 3))).mp
    (WittVector.irreducible (p := 3) (k := ZMod 3))

private instance instCompleteOL3 : IsAdicComplete (IsLocalRing.maximalIdeal OL3) OL3 := by
  rw [maxIdeal_OL3_eq]
  exact WittVector.isAdicCompleteIdealSpanP (p := 3) (k := kBar)

private noncomputable def resEquivOL3 : IsLocalRing.ResidueField OL3 ≃+* kBar :=
  (Ideal.quotEquivOfEq (by
    rw [maxIdeal_OL3_eq, WittVector.ker_constantCoeff (p := 3) (k := kBar)]
    simp only [Nat.cast_ofNat])).trans
    (RingHom.quotientKerEquivOfSurjective (WittVector.constantCoeff_surjective 3))

private lemma resEquivOL3_residue (x : OL3) :
    resEquivOL3 (IsLocalRing.residue OL3 x) = WittVector.constantCoeff x :=
  rfl

private instance instAlgClosedResOL3 : IsAlgClosed (IsLocalRing.ResidueField OL3) :=
  IsAlgClosed.of_ringEquiv kBar (IsLocalRing.ResidueField OL3) resEquivOL3.symm

private noncomputable def resEquivW3 :
    IsLocalRing.ResidueField (WittVector 3 (ZMod 3)) ≃+* ZMod 3 :=
  (Ideal.quotEquivOfEq (by
    rw [maxIdeal_W3_eq, WittVector.ker_constantCoeff (p := 3) (k := ZMod 3)]
    simp only [Nat.cast_ofNat])).trans
    (RingHom.quotientKerEquivOfSurjective (WittVector.constantCoeff_surjective 3))

private noncomputable def resEquivOK3 : IsLocalRing.ResidueField ℤ_[3] ≃+* ZMod 3 :=
  (IsLocalRing.ResidueField.mapEquiv (WittVector.equiv (p := 3)).symm).trans resEquivW3

private instance instFiniteResOK3 : Finite (IsLocalRing.ResidueField ℤ_[3]) :=
  Finite.of_equiv (ZMod 3) resEquivOK3.symm.toEquiv

private lemma card_resOK3 : Nat.card (IsLocalRing.ResidueField ℤ_[3]) = 3 := by
  rw [Nat.card_congr resEquivOK3.toEquiv, Nat.card_zmod]

private noncomputable def iotaO : ℤ_[3] →+* OL3 :=
  (WittVector.map (algebraMap (ZMod 3) kBar)).comp (WittVector.equiv (p := 3)).symm.toRingHom

private lemma iotaO_injective : Function.Injective iotaO := by
  intro x y h
  apply (WittVector.equiv (p := 3)).symm.injective
  ext n
  have hn := congrArg (fun w : OL3 => w.coeff n) h
  dsimp [iotaO] at hn
  exact (algebraMap (ZMod 3) kBar).injective hn

private noncomputable instance instAlgOK3OL3 : Algebra ℤ_[3] OL3 := iotaO.toAlgebra

private lemma algebraMap_OK3_OL3 (x : ℤ_[3]) : algebraMap ℤ_[3] OL3 x = iotaO x := rfl

private instance instIsLocalHomOK3OL3 : IsLocalHom (algebraMap ℤ_[3] OL3) := by
  constructor
  intro x hx
  have hc : (iotaO x).coeff 0 ≠ 0 := by
    intro h0
    have hmem : iotaO x ∈ RingHom.ker (WittVector.constantCoeff (p := 3) (R := kBar)) := h0
    rw [WittVector.ker_constantCoeff (p := 3) (k := kBar), Nat.cast_ofNat, ← maxIdeal_OL3_eq]
      at hmem
    exact IsLocalRing.notMem_maximalIdeal.mpr hx hmem
  dsimp [iotaO] at hc
  have hw0 : ((WittVector.equiv (p := 3)).symm x).coeff 0 ≠ 0 := by
    intro h
    exact hc (by rw [h, map_zero])
  have hu : IsUnit ((WittVector.equiv (p := 3)).symm x) :=
    WittVector.isUnit_of_coeff_zero_ne_zero _ hw0
  have hu' : IsUnit ((WittVector.equiv (p := 3)) ((WittVector.equiv (p := 3)).symm x)) :=
    hu.map (WittVector.equiv (p := 3)).toRingHom
  simpa using hu'

private noncomputable def iotaK : ℚ_[3] →+* L3 :=
  IsFractionRing.lift (show Function.Injective ((algebraMap OL3 L3).comp iotaO) from
    (IsFractionRing.injective OL3 L3).comp iotaO_injective)

private noncomputable instance instAlgK3L3 : Algebra ℚ_[3] L3 := iotaK.toAlgebra

private instance instTowerOK3K3L3 : IsScalarTower ℤ_[3] ℚ_[3] L3 := by
  refine ⟨fun x y z => ?_⟩
  simp only [Algebra.smul_def, map_mul, mul_assoc]
  congr 1
  rw [IsScalarTower.algebraMap_apply ℤ_[3] OL3 L3, algebraMap_OK3_OL3]
  show iotaK (algebraMap ℤ_[3] ℚ_[3] x) = algebraMap OL3 L3 (iotaO x)
  exact IsFractionRing.lift_algebraMap _ x

private noncomputable def sigmaO : OL3 ≃+* OL3 := WittVector.frobeniusEquiv 3 kBar
private noncomputable def sigmaL : L3 ≃+* L3 := WittVector.FractionRing.frobenius 3 kBar

private lemma sigmaL_extends (x : OL3) :
    sigmaL (algebraMap OL3 L3 x) = algebraMap OL3 L3 (sigmaO x) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap sigmaO x

private lemma sigmaO_fixes_OK3 (x : ℤ_[3]) :
    sigmaO (algebraMap ℤ_[3] OL3 x) = algebraMap ℤ_[3] OL3 x := by
  rw [algebraMap_OK3_OL3]
  ext n
  change (WittVector.frobenius (iotaO x)).coeff n = (iotaO x).coeff n
  rw [WittVector.coeff_frobenius_charP]
  dsimp [iotaO]
  rw [← map_pow, ZMod.pow_card]

private lemma sigmaL_fixes_K3 (x : ℚ_[3]) :
    sigmaL (algebraMap ℚ_[3] L3 x) = algebraMap ℚ_[3] L3 x := by
  have h : sigmaL.toRingHom.comp (algebraMap ℚ_[3] L3) = algebraMap ℚ_[3] L3 := by
    apply IsFractionRing.ringHom_ext (A := ℤ_[3])
    intro z
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← IsScalarTower.algebraMap_apply ℤ_[3] ℚ_[3] L3,
      IsScalarTower.algebraMap_apply ℤ_[3] OL3 L3, sigmaL_extends, sigmaO_fixes_OK3]
  exact RingHom.congr_fun h x

private lemma exists_zpow_three_mul_unit (x : L3) (hx : x ≠ 0) :
    ∃ (k : ℤ) (u : OL3ˣ), x = (3 : L3) ^ k * algebraMap OL3 L3 (u : OL3) := by
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := OL3) x
  have ha0 : a ≠ 0 := by
    intro h
    apply hx
    rw [← hab, h, map_zero, zero_div]
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  obtain ⟨m, ua, rfl⟩ := WittVector.exists_eq_pow_p_mul' a ha0
  obtain ⟨n, ub, rfl⟩ := WittVector.exists_eq_pow_p_mul' b hb0
  refine ⟨(m : ℤ) - n, ua * ub⁻¹, ?_⟩
  have hbm : algebraMap OL3 L3 (ub : OL3) ≠ 0 := by
    intro h
    have h0 : algebraMap OL3 L3 (ub : OL3) = algebraMap OL3 L3 0 := by rw [map_zero, h]
    exact ub.ne_zero (IsFractionRing.injective OL3 L3 h0)
  rw [← hab, map_mul, map_mul, map_pow, map_pow, Units.val_mul, map_mul]
  have hinv : algebraMap OL3 L3 ((ub⁻¹ : OL3ˣ) : OL3) = (algebraMap OL3 L3 (ub : OL3))⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  have h3map : algebraMap OL3 L3 ((3 : ℕ) : OL3) = (3 : L3) := by
    rw [map_natCast, Nat.cast_ofNat]
  rw [hinv, h3map, zpow_sub₀ three_ne_zero_L3, zpow_natCast, zpow_natCast]
  field_simp [three_ne_zero_L3, hbm]

private lemma three_pow_mul_unit_inj_nat {m n : ℕ} {u v : OL3ˣ}
    (h : (3 : OL3) ^ m * u = (3 : OL3) ^ n * v) : m = n := by
  have hirr : Irreducible (3 : OL3) := WittVector.irreducible (p := 3) (k := kBar)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub : (3 : OL3) ^ m * (u : OL3) = (3 : OL3) ^ m * ((3 : OL3) ^ (n - m) * v) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hlt.le, h]
    have hmul := mul_left_cancel₀ (pow_ne_zero m three_ne_zero_OL3) hsub
    have hdiv : (3 : OL3) ∣ (u : OL3) := by
      refine ⟨(3 : OL3) ^ (n - m - 1) * v, ?_⟩
      rw [hmul, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (Nat.sub_pos_of_lt hlt)]
    exact hirr.not_isUnit (isUnit_of_dvd_unit hdiv u.isUnit)
  · have hsub : (3 : OL3) ^ n * (v : OL3) = (3 : OL3) ^ n * ((3 : OL3) ^ (m - n) * u) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hgt.le, ← h]
    have hmul := mul_left_cancel₀ (pow_ne_zero n three_ne_zero_OL3) hsub
    have hdiv : (3 : OL3) ∣ (v : OL3) := by
      refine ⟨(3 : OL3) ^ (m - n - 1) * u, ?_⟩
      rw [hmul, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (Nat.sub_pos_of_lt hgt)]
    exact hirr.not_isUnit (isUnit_of_dvd_unit hdiv v.isUnit)

private lemma three_zpow_mul_unit_inj {k l : ℤ} {u v : OL3ˣ}
    (h : (3 : L3) ^ k * algebraMap OL3 L3 (u : OL3) =
      (3 : L3) ^ l * algebraMap OL3 L3 (v : OL3)) : k = l := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpos : 0 < l - k := sub_pos.mpr hlt
    have h1 : algebraMap OL3 L3 (u : OL3) =
        (3 : L3) ^ (l - k) * algebraMap OL3 L3 (v : OL3) := by
      have hm := congrArg (fun t => (3 : L3) ^ (-k) * t) h
      rw [← mul_assoc, ← zpow_add₀ three_ne_zero_L3, neg_add_cancel, zpow_zero, one_mul,
        ← mul_assoc, ← zpow_add₀ three_ne_zero_L3, neg_add_eq_sub] at hm
      exact hm
    have hcast : ((l - k).toNat : ℤ) = l - k := Int.toNat_of_nonneg hpos.le
    rw [← hcast, zpow_natCast] at h1
    have h2 : algebraMap OL3 L3 ((3 : OL3) ^ 0 * (u : OL3)) =
        algebraMap OL3 L3 ((3 : OL3) ^ (l - k).toNat * (v : OL3)) := by
      rw [pow_zero, one_mul, map_mul, map_pow, map_ofNat]
      exact h1
    have heq := three_pow_mul_unit_inj_nat (IsFractionRing.injective OL3 L3 h2)
    omega
  · have hpos : 0 < k - l := sub_pos.mpr hgt
    have h1 : algebraMap OL3 L3 (v : OL3) =
        (3 : L3) ^ (k - l) * algebraMap OL3 L3 (u : OL3) := by
      have hm := congrArg (fun t => (3 : L3) ^ (-l) * t) h.symm
      rw [← mul_assoc, ← zpow_add₀ three_ne_zero_L3, neg_add_cancel, zpow_zero, one_mul,
        ← mul_assoc, ← zpow_add₀ three_ne_zero_L3, neg_add_eq_sub] at hm
      exact hm
    have hcast : ((k - l).toNat : ℤ) = k - l := Int.toNat_of_nonneg hpos.le
    rw [← hcast, zpow_natCast] at h1
    have h2 : algebraMap OL3 L3 ((3 : OL3) ^ 0 * (v : OL3)) =
        algebraMap OL3 L3 ((3 : OL3) ^ (k - l).toNat * (u : OL3)) := by
      rw [pow_zero, one_mul, map_mul, map_pow, map_ofNat]
      exact h1
    have heq := three_pow_mul_unit_inj_nat (IsFractionRing.injective OL3 L3 h2)
    omega

private lemma kBar_pow_three_eq_self (c : kBar) (hc : c ^ 3 = c) :
    ∃ a : ZMod 3, algebraMap (ZMod 3) kBar a = c := by
  have hfac : c * (c - 1) * (c + 1) = 0 := by
    have : c * (c - 1) * (c + 1) = c ^ 3 - c := by ring
    rw [this, hc, sub_self]
  rcases mul_eq_zero.mp hfac with h1 | h2
  · rcases mul_eq_zero.mp h1 with rfl | h1'
    · exact ⟨0, map_zero _⟩
    · exact ⟨1, by rw [map_one]; exact (sub_eq_zero.mp h1').symm⟩
  · exact ⟨-1, by rw [map_neg, map_one]; exact (add_eq_zero_iff_eq_neg.mp h2).symm⟩

private lemma sigmaO_fixed_eq_range (w : OL3) (hw : sigmaO w = w) :
    ∃ x : ℤ_[3], algebraMap ℤ_[3] OL3 x = w := by
  have hcoeff : ∀ n : ℕ, ∃ a : ZMod 3, algebraMap (ZMod 3) kBar a = w.coeff n := by
    intro n
    apply kBar_pow_three_eq_self
    have hn := congrArg (fun t : OL3 => t.coeff n) hw
    change (WittVector.frobenius w).coeff n = w.coeff n at hn
    rwa [WittVector.coeff_frobenius_charP] at hn
  let w0 : WittVector 3 (ZMod 3) := { coeff := fun n => (hcoeff n).choose }
  refine ⟨WittVector.equiv (p := 3) w0, ?_⟩
  rw [algebraMap_OK3_OL3]
  ext n
  dsimp [iotaO]
  rw [RingEquiv.symm_apply_apply]
  exact (hcoeff n).choose_spec

private lemma sigmaL_fixedField (x : L3) :
    sigmaL x = x ↔ ∃ y : ℚ_[3], algebraMap ℚ_[3] L3 y = x := by
  constructor
  · intro hx
    by_cases hx0 : x = 0
    · exact ⟨0, by rw [hx0, map_zero]⟩
    · obtain ⟨k, u, rfl⟩ := exists_zpow_three_mul_unit x hx0
      have h3 : sigmaL ((3 : L3) ^ k) = (3 : L3) ^ k := by
        rw [map_zpow₀, map_ofNat]
      rw [map_mul, h3, sigmaL_extends] at hx
      have hu_eq : algebraMap OL3 L3 (sigmaO (u : OL3)) = algebraMap OL3 L3 (u : OL3) :=
        mul_left_cancel₀ (zpow_ne_zero k three_ne_zero_L3) hx
      obtain ⟨z, hz⟩ := sigmaO_fixed_eq_range (u : OL3) (IsFractionRing.injective OL3 L3 hu_eq)
      refine ⟨(3 : ℚ_[3]) ^ k * algebraMap ℤ_[3] ℚ_[3] z, ?_⟩
      rw [map_mul, map_zpow₀, map_ofNat, ← IsScalarTower.algebraMap_apply ℤ_[3] ℚ_[3] L3,
        IsScalarTower.algebraMap_apply ℤ_[3] OL3 L3, hz]
  · rintro ⟨y, rfl⟩
    exact sigmaL_fixes_K3 y

private lemma res_algebraic_OL3 (r : IsLocalRing.ResidueField OL3) :
    ∃ p : Polynomial (IsLocalRing.ResidueField ℤ_[3]), p ≠ 0 ∧
      Polynomial.eval₂ (IsLocalRing.ResidueField.map (algebraMap ℤ_[3] OL3)) r p = 0 := by
  have halg : IsAlgebraic (ZMod 3) (resEquivOL3 r) :=
    Algebra.IsAlgebraic.isAlgebraic (resEquivOL3 r)
  obtain ⟨q, hq0, hqr⟩ := halg
  refine ⟨q.map resEquivOK3.symm.toRingHom, ?_, ?_⟩
  · intro hm
    apply hq0
    have : (q.map resEquivOK3.symm.toRingHom).map resEquivOK3.toRingHom = 0 := by
      rw [hm, Polynomial.map_zero]
    rwa [Polynomial.map_map, RingEquiv.toRingHom_eq_coe, RingEquiv.toRingHom_eq_coe,
      RingEquiv.comp_symm, Polynomial.map_id] at this
  · apply resEquivOL3.injective
    rw [map_zero, Polynomial.eval₂_map]
    have hcomp :
        (resEquivOL3.toRingHom.comp
          ((IsLocalRing.ResidueField.map (algebraMap ℤ_[3] OL3)).comp
            resEquivOK3.symm.toRingHom)) = algebraMap (ZMod 3) kBar := by
      ext a
      obtain ⟨x, hx⟩ := IsLocalRing.residue_surjective (resEquivOK3.symm a)
      have hax : resEquivOK3 (IsLocalRing.residue ℤ_[3] x) = a := by
        rw [hx, RingEquiv.apply_symm_apply]
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
      rw [← hx, IsLocalRing.ResidueField.map_residue, resEquivOL3_residue, ← hax]
      change WittVector.constantCoeff (iotaO x) =
        algebraMap (ZMod 3) kBar
          (WittVector.constantCoeff ((WittVector.equiv (p := 3)).symm x))
      dsimp [iotaO]
      exact WittVector.map_coeff (algebraMap (ZMod 3) kBar)
        ((WittVector.equiv (p := 3)).symm x) 0
    have heval := Polynomial.hom_eval₂ q
      ((IsLocalRing.ResidueField.map (algebraMap ℤ_[3] OL3)).comp resEquivOK3.symm.toRingHom)
      resEquivOL3.toRingHom r
    change resEquivOL3.toRingHom
      (Polynomial.eval₂
        ((IsLocalRing.ResidueField.map (algebraMap ℤ_[3] OL3)).comp resEquivOK3.symm.toRingHom)
        r q) = 0
    rw [heval, hcomp]
    exact hqr

private lemma frob_residue_OL3 (x : OL3) :
    IsLocalRing.residue OL3 (sigmaO x) =
      (IsLocalRing.residue OL3 x) ^ Nat.card (IsLocalRing.ResidueField ℤ_[3]) := by
  rw [card_resOK3]
  apply resEquivOL3.injective
  rw [map_pow, resEquivOL3_residue, resEquivOL3_residue]
  change (WittVector.frobenius x).coeff 0 = (x.coeff 0) ^ 3
  rw [WittVector.coeff_frobenius_charP]

private noncomputable def completionData3 : UnramifiedCompletion ℚ_[3] ℤ_[3] L3 OL3 where
  π := 3
  π_irred := PadicInt.irreducible_p
  range_OK := range_padicInt
  unramified := by
    have : algebraMap ℤ_[3] OL3 (3 : ℤ_[3]) = (3 : OL3) := map_ofNat _ 3
    rw [this]
    exact WittVector.irreducible (p := 3) (k := kBar)
  res_algebraic := res_algebraic_OL3
  σO := sigmaO
  σ := sigmaL
  σ_extends := sigmaL_extends
  σO_fixes_OK := sigmaO_fixes_OK3
  σ_fixes_K := sigmaL_fixes_K3
  fixedField := sigmaL_fixedField
  frob_residue := frob_residue_OL3

/-! ### Part 2: The Teichmüller element `u ∈ L3` with `u^2 = -1` and `σ(u) = -u` -/

private lemma exists_u_OL3 : ∃ u : OL3, u ^ 2 = -1 ∧ sigmaO u = -u := by
  let poly : Polynomial kBar := Polynomial.X ^ 2 + Polynomial.C 1
  have hdeg : poly.degree ≠ 0 := by
    have hmon : poly.Monic := Polynomial.monic_X_pow_add_C 1 (by norm_num)
    have hnd : poly.natDegree = 2 := Polynomial.natDegree_X_pow_add_C
    rw [Polynomial.degree_eq_natDegree hmon.ne_zero, hnd]
    norm_num
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root poly hdeg
  have hα2 : α ^ 2 = -1 := by
    have : α ^ 2 + 1 = 0 := by simpa [poly, Polynomial.IsRoot] using hα
    exact eq_neg_of_add_eq_zero_left this
  have htm_neg1 : WittVector.teichmuller 3 (-1 : kBar) = (-1 : OL3) := by
    let e : OL3 := WittVector.teichmuller 3 (-1 : kBar)
    have he2 : e ^ 2 = 1 := by
      dsimp [e]
      rw [← map_pow, show (-1 : kBar) ^ 2 = 1 by ring, map_one]
    have hfac : (e - 1) * (e + 1) = 0 := by
      calc
        (e - 1) * (e + 1) = e ^ 2 - 1 := by ring
        _ = 1 - 1 := by rw [he2]
        _ = 0 := sub_self 1
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exfalso
      have he1 : e = 1 := sub_eq_zero.mp h1
      have hc := congrArg (fun w : OL3 => w.coeff 0) he1
      change (WittVector.teichmuller 3 (-1 : kBar)).coeff 0 = (1 : OL3).coeff 0 at hc
      rw [WittVector.teichmuller_coeff_zero] at hc
      have h10 : (1 : OL3).coeff 0 = 1 := WittVector.one_coeff_zero 3 kBar
      exact neg_one_ne_one_kBar (hc.trans h10)
    · exact eq_neg_of_add_eq_zero_left h2
  refine ⟨WittVector.teichmuller 3 α, ?_, ?_⟩
  · rw [← map_pow, hα2, htm_neg1]
  · change WittVector.frobenius (WittVector.teichmuller 3 α) = -WittVector.teichmuller 3 α
    rw [WittVector.frobenius_eq_map_frobenius, WittVector.map_teichmuller]
    have hf : _root_.frobenius kBar 3 α = (-1) * α := by
      change α ^ 3 = (-1) * α
      calc
        α ^ 3 = α ^ 2 * α := by ring
        _ = (-1) * α := by rw [hα2]
    rw [hf, map_mul, htm_neg1, neg_one_mul]

private noncomputable def uL : L3 := algebraMap OL3 L3 exists_u_OL3.choose

private lemma uL_sq : uL ^ 2 = -1 := by
  dsimp [uL]
  rw [← map_pow, exists_u_OL3.choose_spec.1, map_neg, map_one]

private lemma sigmaL_uL : sigmaL uL = -uL := by
  dsimp [uL]
  rw [sigmaL_extends, exists_u_OL3.choose_spec.2, map_neg]

/-! ### Part 3: The unramified connected reductive group `SO_2 ⊆ GL_2` over `ℚ_[3]` -/

private noncomputable def so2Ideal (F : Type) [CommRing F] :
    Ideal (MvPolynomial (Fin 2 × Fin 2) F) :=
  Ideal.span
    {MvPolynomial.X (0, 0) - MvPolynomial.X (1, 1),
     MvPolynomial.X (0, 1) + MvPolynomial.X (1, 0),
     MvPolynomial.X (0, 0) ^ 2 + MvPolynomial.X (1, 0) ^ 2 - 1}

private lemma baseChange_so2Ideal (F E : Type) [CommRing F] [CommRing E] [Algebra F E] :
    baseChangeIdeal (L := E) (so2Ideal F) = so2Ideal E := by
  unfold baseChangeIdeal so2Ideal
  rw [Ideal.map_span]
  congr 1
  ext p
  simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨q, rfl | rfl | rfl, rfl⟩
    · left; simp
    · right; left; simp
    · right; right; simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨MvPolynomial.X (0, 0) - MvPolynomial.X (1, 1), Or.inl rfl, by simp⟩
    · exact ⟨MvPolynomial.X (0, 1) + MvPolynomial.X (1, 0), Or.inr (Or.inl rfl), by simp⟩
    · exact ⟨MvPolynomial.X (0, 0) ^ 2 + MvPolynomial.X (1, 0) ^ 2 - 1,
        Or.inr (Or.inr rfl), by simp⟩

private lemma inLocus_so2_iff {F R : Type} [CommRing F] [CommRing R] [Algebra F R]
    (A : Matrix.GeneralLinearGroup (Fin 2) R) :
    inLocus (so2Ideal F) A ↔
      A.val 0 0 = A.val 1 1 ∧ A.val 0 1 = -A.val 1 0 ∧
        A.val 0 0 ^ 2 + A.val 1 0 ^ 2 = 1 := by
  unfold inLocus so2Ideal
  constructor
  · intro h
    have h1 : A.val 0 0 - A.val 1 1 = 0 := by
      have hm := h (MvPolynomial.X (0, 0) - MvPolynomial.X (1, 1))
        (Ideal.subset_span (by simp))
      rwa [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_X] at hm
    have h2 : A.val 0 1 + A.val 1 0 = 0 := by
      have hm := h (MvPolynomial.X (0, 1) + MvPolynomial.X (1, 0))
        (Ideal.subset_span (by simp))
      rwa [map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_X] at hm
    have h3 : A.val 0 0 ^ 2 + A.val 1 0 ^ 2 - 1 = 0 := by
      have hm := h (MvPolynomial.X (0, 0) ^ 2 + MvPolynomial.X (1, 0) ^ 2 - 1)
        (Ideal.subset_span (by simp))
      rwa [map_sub, map_add, map_pow, map_pow, map_one,
        MvPolynomial.aeval_X, MvPolynomial.aeval_X] at hm
    exact ⟨sub_eq_zero.mp h1, eq_neg_of_add_eq_zero_left h2, sub_eq_zero.mp h3⟩
  · rintro ⟨h1, h2, h3⟩ p hp
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl
      · simp [h1]
      · simp [h2]
      · simp [h3]
    · simp
    · intro x y _ _ hx hy; simp [hx, hy]
    · intro a x _ hx; simp [hx]

private lemma inLocus_so2_one {F R : Type} [CommRing F] [CommRing R] [Algebra F R] :
    inLocus (so2Ideal F) (1 : Matrix.GeneralLinearGroup (Fin 2) R) := by
  rw [inLocus_so2_iff]
  simp

private lemma inLocus_so2_mul {F R : Type} [CommRing F] [CommRing R] [Algebra F R]
    (A B : Matrix.GeneralLinearGroup (Fin 2) R)
    (hA : inLocus (so2Ideal F) A) (hB : inLocus (so2Ideal F) B) :
    inLocus (so2Ideal F) (A * B) := by
  rw [inLocus_so2_iff] at hA hB ⊢
  rcases hA with ⟨ha1, ha2, ha3⟩
  rcases hB with ⟨hb1, hb2, hb3⟩
  refine ⟨?_, ?_, ?_⟩
  · change (A.val * B.val) 0 0 = (A.val * B.val) 1 1
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha1, ha2, hb1, hb2]
    ring
  · change (A.val * B.val) 0 1 = -(A.val * B.val) 1 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha1, ha2, hb1, hb2]
  · change (A.val * B.val) 0 0 ^ 2 + (A.val * B.val) 1 0 ^ 2 = 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, ha1, ha2, hb1]
    calc
      (A.val 1 1 * B.val 1 1 + -A.val 1 0 * B.val 1 0) ^ 2 +
          (A.val 1 0 * B.val 1 1 + A.val 1 1 * B.val 1 0) ^ 2
        = (A.val 1 1 ^ 2 + A.val 1 0 ^ 2) * (B.val 1 1 ^ 2 + B.val 1 0 ^ 2) := by ring
      _ = 1 * 1 := by rw [← ha1, ← hb1, ha3, hb3]
      _ = 1 := one_mul 1

private def mkSO2Mat {R : Type} [CommRing R] (x y : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => x
    | 0, 1 => -y
    | 1, 0 => y
    | 1, 1 => x

private def mkSO2 {R : Type} [CommRing R] (x y : R) (h : x ^ 2 + y ^ 2 = 1) :
    Matrix.GeneralLinearGroup (Fin 2) R where
  val := mkSO2Mat x y
  inv := mkSO2Mat x (-y)
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mkSO2Mat, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination h
    · ring
    · ring
    · linear_combination h
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mkSO2Mat, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination h
    · ring
    · ring
    · linear_combination h

private lemma inLocus_so2_inv {F R : Type} [CommRing F] [CommRing R] [Algebra F R]
    (A : Matrix.GeneralLinearGroup (Fin 2) R) (hA : inLocus (so2Ideal F) A) :
    inLocus (so2Ideal F) A⁻¹ := by
  rcases (inLocus_so2_iff A).mp hA with ⟨ha1, ha2, ha3⟩
  have hEq : A = mkSO2 (A.val 0 0) (A.val 1 0) ha3 := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mkSO2, mkSO2Mat, ha1, ha2]
  rw [hEq, inLocus_so2_iff]
  change (mkSO2Mat (A.val 0 0) (-A.val 1 0)) 0 0 =
      (mkSO2Mat (A.val 0 0) (-A.val 1 0)) 1 1 ∧
    (mkSO2Mat (A.val 0 0) (-A.val 1 0)) 0 1 =
      -(mkSO2Mat (A.val 0 0) (-A.val 1 0)) 1 0 ∧
    (mkSO2Mat (A.val 0 0) (-A.val 1 0)) 0 0 ^ 2 +
      (mkSO2Mat (A.val 0 0) (-A.val 1 0)) 1 0 ^ 2 = 1
  simp [mkSO2Mat]
  linear_combination ha3

private lemma so2_mul_comm {F R : Type} [CommRing F] [CommRing R] [Algebra F R]
    (A B : Matrix.GeneralLinearGroup (Fin 2) R)
    (hA : inLocus (so2Ideal F) A) (hB : inLocus (so2Ideal F) B) :
    A * B = B * A := by
  rcases (inLocus_so2_iff A).mp hA with ⟨ha1, ha2, _⟩
  rcases (inLocus_so2_iff B).mp hB with ⟨hb1, hb2, _⟩
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha1, ha2, hb1, hb2] <;> ring

private noncomputable def circleIdeal (F : Type) [CommRing F] :
    Ideal (MvPolynomial (Fin 2) F) :=
  Ideal.span
    {(MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) F) ^ 2 +
      (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) F) ^ 2 - 1}

/-- The reduced 2-variable circle algebra `F[X, Y] / (X^2 + Y^2 - 1)`. -/
private abbrev CircleRing (F : Type) [CommRing F] : Type :=
  MvPolynomial (Fin 2) F ⧸ circleIdeal F

private lemma circle_rel (F : Type) [CommRing F] :
    Ideal.Quotient.mk (circleIdeal F) (MvPolynomial.X 0) ^ 2 +
      Ideal.Quotient.mk (circleIdeal F) (MvPolynomial.X 1) ^ 2 = 1 := by
  apply sub_eq_zero.mp
  rw [← map_pow, ← map_pow, ← map_add, ← map_one (Ideal.Quotient.mk (circleIdeal F)), ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)

private noncomputable def coordToCircle (F : Type) [CommRing F] :
    CoordRing (so2Ideal F) →ₐ[F] CircleRing F :=
  Ideal.Quotient.liftₐ (coordIdeal (so2Ideal F))
    (MvPolynomial.aeval fun o : Option (Fin 2 × Fin 2) =>
      match o with
      | none => (1 : CircleRing F)
      | some (0, 0) => Ideal.Quotient.mk (circleIdeal F) (MvPolynomial.X 0)
      | some (0, 1) => -Ideal.Quotient.mk (circleIdeal F) (MvPolynomial.X 1)
      | some (1, 0) => Ideal.Quotient.mk (circleIdeal F) (MvPolynomial.X 1)
      | some (1, 1) => Ideal.Quotient.mk (circleIdeal F) (MvPolynomial.X 0))
    (by
      have hrel := circle_rel F
      intro p hp
      have hsup : coordIdeal (so2Ideal F) =
          Ideal.span
            {MvPolynomial.X (some (0, 0)) - MvPolynomial.X (some (1, 1)),
             MvPolynomial.X (some (0, 1)) + MvPolynomial.X (some (1, 0)),
             MvPolynomial.X (some (0, 0)) ^ 2 + MvPolynomial.X (some (1, 0)) ^ 2 - 1,
             MvPolynomial.X none *
               Matrix.det (Matrix.of fun i j => MvPolynomial.X (some (i, j))) - 1} := by
        unfold coordIdeal so2Ideal
        rw [Ideal.map_span, ← Ideal.span_union]
        congr 1
        ext q
        simp only [Set.mem_union, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro (⟨r, rfl | rfl | rfl, rfl⟩ | rfl)
          · left; simp
          · right; left; simp
          · right; right; left; simp
          · right; right; right; rfl
        · rintro (rfl | rfl | rfl | rfl)
          · left; exact ⟨_, Or.inl rfl, by simp⟩
          · left; exact ⟨_, Or.inr (Or.inl rfl), by simp⟩
          · left; exact ⟨_, Or.inr (Or.inr rfl), by simp⟩
          · right; rfl
      rw [hsup] at hp
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
      · intro q hq
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · simp
        · simp
        · simp [hrel]
        · simp [Matrix.det_fin_two]
          linear_combination hrel
      · simp
      · intro x y _ _ hx hy; simp [hx, hy]
      · intro a x _ hx; simp [hx])

private noncomputable def circleToCoord (F : Type) [CommRing F] :
    CircleRing F →ₐ[F] CoordRing (so2Ideal F) :=
  Ideal.Quotient.liftₐ (circleIdeal F)
    (MvPolynomial.aeval fun i : Fin 2 =>
      match i with
      | 0 => Ideal.Quotient.mk (coordIdeal (so2Ideal F)) (MvPolynomial.X (some (0, 0)))
      | 1 => Ideal.Quotient.mk (coordIdeal (so2Ideal F)) (MvPolynomial.X (some (1, 0))))
    (by
      intro p hp
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
      · intro q hq
        simp only [Set.mem_singleton_iff] at hq
        subst hq
        simp only [map_sub, map_add, map_pow, map_one, MvPolynomial.aeval_X]
        rw [← map_pow, ← map_pow, ← map_add,
          ← map_one (Ideal.Quotient.mk (coordIdeal (so2Ideal F))), ← map_sub]
        apply Ideal.Quotient.eq_zero_iff_mem.mpr
        apply Ideal.mem_sup_left
        have hmem :
            MvPolynomial.X (0, 0) ^ 2 + MvPolynomial.X (1, 0) ^ 2 - (1 : _) ∈ so2Ideal F :=
          Ideal.subset_span (by simp)
        simpa using Ideal.mem_map_of_mem (MvPolynomial.rename some) hmem
      · simp
      · intro x y _ _ hx hy; simp [hx, hy]
      · intro a x _ hx; simp [hx])

private lemma liftA_mk {R A B : Type} [CommRing R] [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] (I : Ideal A) (f : A →ₐ[R] B) (hf : ∀ a ∈ I, f a = 0) (a : A) :
    Ideal.Quotient.liftₐ I f hf (Ideal.Quotient.mk I a) = f a :=
  rfl

private noncomputable def coordEquivCircle (F : Type) [CommRing F] :
    CoordRing (so2Ideal F) ≃ₐ[F] CircleRing F :=
  AlgEquiv.ofAlgHom (coordToCircle F) (circleToCoord F)
    (by
      apply Ideal.Quotient.algHom_ext
      apply MvPolynomial.algHom_ext
      intro i
      have hc : ∀ j : Fin 2,
          circleToCoord F (Ideal.Quotient.mk (circleIdeal F) (MvPolynomial.X j)) =
            match j with
            | 0 => Ideal.Quotient.mk (coordIdeal (so2Ideal F)) (MvPolynomial.X (some (0, 0)))
            | 1 => Ideal.Quotient.mk (coordIdeal (so2Ideal F)) (MvPolynomial.X (some (1, 0))) := by
        intro j
        unfold circleToCoord
        rw [liftA_mk, MvPolynomial.aeval_X]
      have hd : ∀ o : Option (Fin 2 × Fin 2),
          coordToCircle F (Ideal.Quotient.mk (coordIdeal (so2Ideal F)) (MvPolynomial.X o)) =
            match o with
            | none => (1 : CircleRing F)
            | some (0, 0) => Ideal.Quotient.mk (circleIdeal F) (MvPolynomial.X 0)
            | some (0, 1) => -Ideal.Quotient.mk (circleIdeal F) (MvPolynomial.X 1)
            | some (1, 0) => Ideal.Quotient.mk (circleIdeal F) (MvPolynomial.X 1)
            | some (1, 1) => Ideal.Quotient.mk (circleIdeal F) (MvPolynomial.X 0) := by
        intro o
        unfold coordToCircle
        rw [liftA_mk, MvPolynomial.aeval_X]
      fin_cases i
      · change coordToCircle F (circleToCoord F (Ideal.Quotient.mk (circleIdeal F)
            (MvPolynomial.X 0))) = Ideal.Quotient.mk (circleIdeal F) (MvPolynomial.X 0)
        rw [hc 0, hd (some (0, 0))]
      · change coordToCircle F (circleToCoord F (Ideal.Quotient.mk (circleIdeal F)
            (MvPolynomial.X 1))) = Ideal.Quotient.mk (circleIdeal F) (MvPolynomial.X 1)
        rw [hc 1, hd (some (1, 0))])
    (by
      apply Ideal.Quotient.algHom_ext
      apply MvPolynomial.algHom_ext
      intro o
      have h01 : Ideal.Quotient.mk (coordIdeal (so2Ideal F)) (MvPolynomial.X (some (0, 1))) =
          -Ideal.Quotient.mk (coordIdeal (so2Ideal F)) (MvPolynomial.X (some (1, 0))) := by
        apply eq_neg_of_add_eq_zero_left
        rw [← map_add]
        apply Ideal.Quotient.eq_zero_iff_mem.mpr
        apply Ideal.mem_sup_left
        have hmem : MvPolynomial.X (0, 1) + MvPolynomial.X (1, 0) ∈ so2Ideal F :=
          Ideal.subset_span (by simp)
        simpa using Ideal.mem_map_of_mem (MvPolynomial.rename some) hmem
      have h11 : Ideal.Quotient.mk (coordIdeal (so2Ideal F)) (MvPolynomial.X (some (1, 1))) =
          Ideal.Quotient.mk (coordIdeal (so2Ideal F)) (MvPolynomial.X (some (0, 0))) := by
        apply Eq.symm
        apply sub_eq_zero.mp
        rw [← map_sub]
        apply Ideal.Quotient.eq_zero_iff_mem.mpr
        apply Ideal.mem_sup_left
        have hmem : MvPolynomial.X (0, 0) - MvPolynomial.X (1, 1) ∈ so2Ideal F :=
          Ideal.subset_span (by simp)
        simpa using Ideal.mem_map_of_mem (MvPolynomial.rename some) hmem
      have hsq :
          Ideal.Quotient.mk (coordIdeal (so2Ideal F)) (MvPolynomial.X (some (0, 0))) ^ 2 +
            Ideal.Quotient.mk (coordIdeal (so2Ideal F)) (MvPolynomial.X (some (1, 0))) ^ 2 = 1 := by
        apply sub_eq_zero.mp
        rw [← map_pow, ← map_pow, ← map_add,
          ← map_one (Ideal.Quotient.mk (coordIdeal (so2Ideal F))), ← map_sub]
        apply Ideal.Quotient.eq_zero_iff_mem.mpr
        apply Ideal.mem_sup_left
        have hmem :
            MvPolynomial.X (0, 0) ^ 2 + MvPolynomial.X (1, 0) ^ 2 - (1 : _) ∈ so2Ideal F :=
          Ideal.subset_span (by simp)
        simpa using Ideal.mem_map_of_mem (MvPolynomial.rename some) hmem
      have hT : Ideal.Quotient.mk (coordIdeal (so2Ideal F)) (MvPolynomial.X none) = 1 := by
        have hdet :
            Ideal.Quotient.mk (coordIdeal (so2Ideal F))
              (MvPolynomial.X none *
                Matrix.det (Matrix.of fun i j => MvPolynomial.X (some (i, j))) - 1) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_right (Ideal.subset_span rfl))
        simp only [Matrix.det_fin_two, Matrix.of_apply, map_sub, map_mul, map_one] at hdet
        rw [h11, h01] at hdet
        have hdet' :
            Ideal.Quotient.mk (coordIdeal (so2Ideal F)) (MvPolynomial.X none) *
              (Ideal.Quotient.mk (coordIdeal (so2Ideal F)) (MvPolynomial.X (some (0, 0))) ^ 2 +
                Ideal.Quotient.mk (coordIdeal (so2Ideal F)) (MvPolynomial.X (some (1, 0))) ^ 2) =
              1 := by
          linear_combination hdet
        rw [hsq, mul_one] at hdet'
        exact hdet'
      have hc : ∀ j : Fin 2,
          circleToCoord F (Ideal.Quotient.mk (circleIdeal F) (MvPolynomial.X j)) =
            match j with
            | 0 => Ideal.Quotient.mk (coordIdeal (so2Ideal F)) (MvPolynomial.X (some (0, 0)))
            | 1 => Ideal.Quotient.mk (coordIdeal (so2Ideal F)) (MvPolynomial.X (some (1, 0))) := by
        intro j
        unfold circleToCoord
        rw [liftA_mk, MvPolynomial.aeval_X]
      have hd : ∀ o : Option (Fin 2 × Fin 2),
          coordToCircle F (Ideal.Quotient.mk (coordIdeal (so2Ideal F)) (MvPolynomial.X o)) =
            match o with
            | none => (1 : CircleRing F)
            | some (0, 0) => Ideal.Quotient.mk (circleIdeal F) (MvPolynomial.X 0)
            | some (0, 1) => -Ideal.Quotient.mk (circleIdeal F) (MvPolynomial.X 1)
            | some (1, 0) => Ideal.Quotient.mk (circleIdeal F) (MvPolynomial.X 1)
            | some (1, 1) => Ideal.Quotient.mk (circleIdeal F) (MvPolynomial.X 0) := by
        intro o
        unfold coordToCircle
        rw [liftA_mk, MvPolynomial.aeval_X]
      rcases o with _ | ⟨i, j⟩
      · change circleToCoord F (coordToCircle F (Ideal.Quotient.mk (coordIdeal (so2Ideal F))
            (MvPolynomial.X none))) =
          Ideal.Quotient.mk (coordIdeal (so2Ideal F)) (MvPolynomial.X none)
        rw [hd none, map_one, hT]
      · fin_cases i <;> fin_cases j
        · change circleToCoord F (coordToCircle F (Ideal.Quotient.mk (coordIdeal (so2Ideal F))
              (MvPolynomial.X (some (0, 0))))) =
            Ideal.Quotient.mk (coordIdeal (so2Ideal F)) (MvPolynomial.X (some (0, 0)))
          rw [hd (some (0, 0)), hc 0]
        · change circleToCoord F (coordToCircle F (Ideal.Quotient.mk (coordIdeal (so2Ideal F))
              (MvPolynomial.X (some (0, 1))))) =
            Ideal.Quotient.mk (coordIdeal (so2Ideal F)) (MvPolynomial.X (some (0, 1)))
          rw [hd (some (0, 1)), map_neg, hc 1, h01]
        · change circleToCoord F (coordToCircle F (Ideal.Quotient.mk (coordIdeal (so2Ideal F))
              (MvPolynomial.X (some (1, 0))))) =
            Ideal.Quotient.mk (coordIdeal (so2Ideal F)) (MvPolynomial.X (some (1, 0)))
          rw [hd (some (1, 0)), hc 1]
        · change circleToCoord F (coordToCircle F (Ideal.Quotient.mk (coordIdeal (so2Ideal F))
              (MvPolynomial.X (some (1, 1))))) =
            Ideal.Quotient.mk (coordIdeal (so2Ideal F)) (MvPolynomial.X (some (1, 1)))
          rw [hd (some (1, 1)), hc 0, h11])

private lemma smooth_circle (F : Type) [Field F] (h2 : (2 : F) ≠ 0) :
    Algebra.Smooth F (CircleRing F) := by
  have hfp : Algebra.FinitePresentation F (CircleRing F) :=
    Algebra.FinitePresentation.quotient (Submodule.fg_span_singleton _)
  have hfs : Algebra.FormallySmooth F (CircleRing F) := by
    apply Algebra.FormallySmooth.of_comp_surjective
    intro B _ _ I hI g
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective
      (g (Ideal.Quotient.mk (circleIdeal F) (MvPolynomial.X 0)))
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective
      (g (Ideal.Quotient.mk (circleIdeal F) (MvPolynomial.X 1)))
    let δ : B := x ^ 2 + y ^ 2 - 1
    have hδ : δ ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change Ideal.Quotient.mk I (x ^ 2 + y ^ 2 - 1) = 0
      rw [map_sub, map_add, map_pow, map_pow, map_one, hx, hy,
        ← map_pow g, ← map_pow g, ← map_add g, ← map_one g, ← map_sub g,
        circle_rel F, sub_self, map_zero]
    have hδ2 : δ * δ = 0 := by
      have : δ * δ ∈ I ^ 2 := by
        rw [pow_two]
        exact Ideal.mul_mem_mul hδ hδ
      rw [hI] at this
      exact this
    let half : B := algebraMap F B (2 : F)⁻¹
    have hhalf : (2 : B) * half = 1 := by
      dsimp [half]
      rw [← map_ofNat (algebraMap F B) 2, ← map_mul, mul_inv_cancel₀ h2, map_one]
    let x' : B := x * (1 - half * δ)
    let y' : B := y * (1 - half * δ)
    have hxy' : x' ^ 2 + y' ^ 2 - 1 = 0 := by
      dsimp [x', y']
      have hxy : x ^ 2 + y ^ 2 = 1 + δ := by dsimp [δ]; ring
      calc
        (x * (1 - half * δ)) ^ 2 + (y * (1 - half * δ)) ^ 2 - 1
          = (x ^ 2 + y ^ 2) * (1 - (2 * half) * δ + half ^ 2 * (δ * δ)) - 1 := by ring
        _ = (1 + δ) * (1 - 1 * δ + half ^ 2 * 0) - 1 := by rw [hxy, hhalf, hδ2]
        _ = -(δ * δ) := by ring
        _ = 0 := by rw [hδ2, neg_zero]
    refine ⟨Ideal.Quotient.liftₐ (circleIdeal F)
      (MvPolynomial.aeval fun i : Fin 2 => match i with | 0 => x' | 1 => y')
      (by
        intro p hp
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
        · intro q hq
          simp only [Set.mem_singleton_iff] at hq
          subst hq
          simpa using hxy'
        · simp
        · intro a b _ _ ha hb; simp [ha, hb]
        · intro a b _ hb; simp [hb]), ?_⟩
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · rw [AlgHom.comp_apply, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.mkₐ_eq_mk, liftA_mk, MvPolynomial.aeval_X]
      change Ideal.Quotient.mk I x' = g (Ideal.Quotient.mk (circleIdeal F) (MvPolynomial.X 0))
      rw [← hx]
      apply Ideal.Quotient.eq.mpr
      have : x' - x = -(x * half) * δ := by dsimp [x']; ring
      rw [this]
      exact Ideal.mul_mem_left I _ hδ
    · rw [AlgHom.comp_apply, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.mkₐ_eq_mk, liftA_mk, MvPolynomial.aeval_X]
      change Ideal.Quotient.mk I y' = g (Ideal.Quotient.mk (circleIdeal F) (MvPolynomial.X 1))
      rw [← hy]
      apply Ideal.Quotient.eq.mpr
      have : y' - y = -(y * half) * δ := by dsimp [y']; ring
      rw [this]
      exact Ideal.mul_mem_left I _ hδ
  exact ⟨hfs, hfp⟩

private lemma smooth_so2 (F : Type) [Field F] (h2 : (2 : F) ≠ 0) :
    Algebra.Smooth F (CoordRing (so2Ideal F)) := by
  have _ := smooth_circle F h2
  exact Algebra.Smooth.of_equiv (coordEquivCircle F).symm

private noncomputable def circleToLaurent (F : Type) [Field F] (u : F) (hu : u ^ 2 = -1)
    (h2 : (2 : F) ≠ 0) : CircleRing F →ₐ[F] LaurentPolynomial F :=
  Ideal.Quotient.liftₐ (circleIdeal F)
    (MvPolynomial.aeval fun i : Fin 2 =>
      match i with
      | 0 => LaurentPolynomial.C (2 : F)⁻¹ * (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1))
      | 1 =>
          LaurentPolynomial.C (-(2 : F)⁻¹ * u) *
            (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)))
    (by
      have hT : LaurentPolynomial.T (1 : ℤ) * LaurentPolynomial.T (-1 : ℤ) =
          (1 : LaurentPolynomial F) := by
        rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
      intro p hp
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
      · intro q hq
        simp only [Set.mem_singleton_iff] at hq
        subst hq
        simp only [map_sub, map_add, map_pow, map_one, MvPolynomial.aeval_X]
        have hc1 : (LaurentPolynomial.C (2 : F)⁻¹) ^ 2 +
            (LaurentPolynomial.C (-(2 : F)⁻¹ * u)) ^ 2 = 0 := by
          rw [← map_pow, ← map_pow, ← map_add]
          have : (2 : F)⁻¹ ^ 2 + (-(2 : F)⁻¹ * u) ^ 2 = 0 := by
            calc
              (2 : F)⁻¹ ^ 2 + (-(2 : F)⁻¹ * u) ^ 2 = (2 : F)⁻¹ ^ 2 * (1 + u ^ 2) := by ring
              _ = (2 : F)⁻¹ ^ 2 * (1 + (-1)) := by rw [hu]
              _ = 0 := by ring
          rw [this, map_zero]
        have hc2 : (2 : LaurentPolynomial F) *
            ((LaurentPolynomial.C (2 : F)⁻¹) ^ 2 -
              (LaurentPolynomial.C (-(2 : F)⁻¹ * u)) ^ 2) = 1 := by
          rw [← map_pow, ← map_pow, ← map_sub, ← map_ofNat LaurentPolynomial.C 2, ← map_mul]
          have : (2 : F) * ((2 : F)⁻¹ ^ 2 - (-(2 : F)⁻¹ * u) ^ 2) = 1 := by
            have h4 : (2 : F) * (2 : F)⁻¹ = 1 := mul_inv_cancel₀ h2
            calc
              (2 : F) * ((2 : F)⁻¹ ^ 2 - (-(2 : F)⁻¹ * u) ^ 2)
                = (2 : F) * (2 : F)⁻¹ ^ 2 * (1 - u ^ 2) := by ring
              _ = (2 : F) * (2 : F)⁻¹ ^ 2 * (1 - (-1)) := by rw [hu]
              _ = ((2 : F) * (2 : F)⁻¹) ^ 2 := by ring
              _ = 1 ^ 2 := by rw [h4]
              _ = 1 := one_pow 2
          rw [this, map_one]
        linear_combination
          (LaurentPolynomial.T 1 ^ 2 + LaurentPolynomial.T (-1) ^ 2) * hc1 +
            2 * ((LaurentPolynomial.C (2 : F)⁻¹) ^ 2 -
              (LaurentPolynomial.C (-(2 : F)⁻¹ * u)) ^ 2) * hT +
            hc2
      · exact map_zero _
      · intro a b _ _ ha hb
        rw [map_add, ha, hb, add_zero]
      · intro a b _ hb
        rw [smul_eq_mul, map_mul, hb, mul_zero])

private noncomputable def laurentUnit (F : Type) [Field F] (u : F) (hu : u ^ 2 = -1) :
    (CircleRing F)ˣ where
  val := Ideal.Quotient.mk (circleIdeal F) (MvPolynomial.X 0) +
    algebraMap F (CircleRing F) u * Ideal.Quotient.mk (circleIdeal F) (MvPolynomial.X 1)
  inv := Ideal.Quotient.mk (circleIdeal F) (MvPolynomial.X 0) -
    algebraMap F (CircleRing F) u * Ideal.Quotient.mk (circleIdeal F) (MvPolynomial.X 1)
  val_inv := by
    have hu' : algebraMap F (CircleRing F) u ^ 2 = -1 := by
      rw [← map_pow, hu, map_neg, map_one]
    calc
      (Ideal.Quotient.mk (circleIdeal F) (MvPolynomial.X 0) +
          algebraMap F (CircleRing F) u * Ideal.Quotient.mk (circleIdeal F) (MvPolynomial.X 1)) *
        (Ideal.Quotient.mk (circleIdeal F) (MvPolynomial.X 0) -
          algebraMap F (CircleRing F) u * Ideal.Quotient.mk (circleIdeal F) (MvPolynomial.X 1))
        = Ideal.Quotient.mk (circleIdeal F) (MvPolynomial.X 0) ^ 2 -
            algebraMap F (CircleRing F) u ^ 2 *
              Ideal.Quotient.mk (circleIdeal F) (MvPolynomial.X 1) ^ 2 := by ring
      _ = Ideal.Quotient.mk (circleIdeal F) (MvPolynomial.X 0) ^ 2 +
            Ideal.Quotient.mk (circleIdeal F) (MvPolynomial.X 1) ^ 2 := by rw [hu']; ring
      _ = 1 := circle_rel F
  inv_val := by
    have hu' : algebraMap F (CircleRing F) u ^ 2 = -1 := by
      rw [← map_pow, hu, map_neg, map_one]
    calc
      (Ideal.Quotient.mk (circleIdeal F) (MvPolynomial.X 0) -
          algebraMap F (CircleRing F) u * Ideal.Quotient.mk (circleIdeal F) (MvPolynomial.X 1)) *
        (Ideal.Quotient.mk (circleIdeal F) (MvPolynomial.X 0) +
          algebraMap F (CircleRing F) u * Ideal.Quotient.mk (circleIdeal F) (MvPolynomial.X 1))
        = Ideal.Quotient.mk (circleIdeal F) (MvPolynomial.X 0) ^ 2 -
            algebraMap F (CircleRing F) u ^ 2 *
              Ideal.Quotient.mk (circleIdeal F) (MvPolynomial.X 1) ^ 2 := by ring
      _ = Ideal.Quotient.mk (circleIdeal F) (MvPolynomial.X 0) ^ 2 +
            Ideal.Quotient.mk (circleIdeal F) (MvPolynomial.X 1) ^ 2 := by rw [hu']; ring
      _ = 1 := circle_rel F

private noncomputable def laurentToCircle (F : Type) [Field F] (u : F) (hu : u ^ 2 = -1) :
    LaurentPolynomial F →ₐ[F] CircleRing F :=
  AddMonoidAlgebra.lift F (CircleRing F) ℤ
    { toFun := fun n => ((laurentUnit F u hu) ^ (Multiplicative.toAdd n) : (CircleRing F)ˣ).val
      map_one' := by simp
      map_mul' := fun a b => by simp only [toAdd_mul, zpow_add, Units.val_mul] }

private lemma circleToLaurent_X0 (F : Type) [Field F] (u : F) (hu : u ^ 2 = -1)
    (h2 : (2 : F) ≠ 0) :
    circleToLaurent F u hu h2 (Ideal.Quotient.mk (circleIdeal F) (MvPolynomial.X 0)) =
      LaurentPolynomial.C (2 : F)⁻¹ * (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) := by
  unfold circleToLaurent
  rw [liftA_mk, MvPolynomial.aeval_X]

private lemma circleToLaurent_X1 (F : Type) [Field F] (u : F) (hu : u ^ 2 = -1)
    (h2 : (2 : F) ≠ 0) :
    circleToLaurent F u hu h2 (Ideal.Quotient.mk (circleIdeal F) (MvPolynomial.X 1)) =
      LaurentPolynomial.C (-(2 : F)⁻¹ * u) *
        (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)) := by
  unfold circleToLaurent
  rw [liftA_mk, MvPolynomial.aeval_X]

private lemma laurentToCircle_T (F : Type) [Field F] (u : F) (hu : u ^ 2 = -1) (k : ℤ) :
    laurentToCircle F u hu (LaurentPolynomial.T k) =
      ((laurentUnit F u hu) ^ k : (CircleRing F)ˣ).val := by
  unfold laurentToCircle LaurentPolynomial.T
  rw [AddMonoidAlgebra.lift_single, one_smul]
  rfl

private lemma circleEquivLaurent_left (F : Type) [Field F] (u : F) (hu : u ^ 2 = -1)
    (h2 : (2 : F) ≠ 0) :
    (laurentToCircle F u hu).comp (circleToLaurent F u hu h2) = AlgHom.id F (CircleRing F) := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro i
  have hT1 : laurentToCircle F u hu (LaurentPolynomial.T 1) = (laurentUnit F u hu).val := by
    rw [laurentToCircle_T, zpow_one]
  have hTm1 : laurentToCircle F u hu (LaurentPolynomial.T (-1)) = (laurentUnit F u hu).inv := by
    rw [laurentToCircle_T, zpow_neg_one]
    rfl
  have h2inv : algebraMap F (CircleRing F) (2 : F)⁻¹ * 2 = 1 := by
    rw [← map_ofNat (algebraMap F (CircleRing F)) 2, ← map_mul, inv_mul_cancel₀ h2, map_one]
  have hu2 : algebraMap F (CircleRing F) u ^ 2 = -1 := by
    rw [← map_pow, hu, map_neg, map_one]
  fin_cases i
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, Ideal.Quotient.mkₐ_eq_mk]
    change laurentToCircle F u hu
        (circleToLaurent F u hu h2 (Ideal.Quotient.mk (circleIdeal F) (MvPolynomial.X 0))) =
      Ideal.Quotient.mk (circleIdeal F) (MvPolynomial.X 0)
    rw [circleToLaurent_X0, map_mul, map_add, LaurentPolynomial.C_eq_algebraMap,
      AlgHom.commutes, hT1, hTm1]
    dsimp [laurentUnit]
    linear_combination (Ideal.Quotient.mk (circleIdeal F) (MvPolynomial.X 0)) * h2inv
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, Ideal.Quotient.mkₐ_eq_mk]
    change laurentToCircle F u hu
        (circleToLaurent F u hu h2 (Ideal.Quotient.mk (circleIdeal F) (MvPolynomial.X 1))) =
      Ideal.Quotient.mk (circleIdeal F) (MvPolynomial.X 1)
    rw [circleToLaurent_X1, map_mul, map_sub, LaurentPolynomial.C_eq_algebraMap,
      AlgHom.commutes, hT1, hTm1]
    dsimp [laurentUnit]
    rw [map_mul, map_neg]
    linear_combination
      (Ideal.Quotient.mk (circleIdeal F) (MvPolynomial.X 1)) * h2inv -
      (Ideal.Quotient.mk (circleIdeal F) (MvPolynomial.X 1)) *
        (algebraMap F (CircleRing F) (2 : F)⁻¹ * 2) * hu2

private lemma circleEquivLaurent_right (F : Type) [Field F] (u : F) (hu : u ^ 2 = -1)
    (h2 : (2 : F) ≠ 0) :
    (circleToLaurent F u hu h2).comp (laurentToCircle F u hu) =
      AlgHom.id F (LaurentPolynomial F) := by
  have h2inv : LaurentPolynomial.C (2 : F)⁻¹ * 2 = (1 : LaurentPolynomial F) := by
    rw [← map_ofNat LaurentPolynomial.C 2, ← map_mul, inv_mul_cancel₀ h2, map_one]
  have hu2 : (LaurentPolynomial.C u) ^ 2 = (-1 : LaurentPolynomial F) := by
    rw [← map_pow, hu, map_neg, map_one]
  have hstep1 : circleToLaurent F u hu h2 (laurentUnit F u hu).val = LaurentPolynomial.T 1 := by
    change circleToLaurent F u hu h2
        (Ideal.Quotient.mk (circleIdeal F) (MvPolynomial.X 0) +
          algebraMap F (CircleRing F) u *
            Ideal.Quotient.mk (circleIdeal F) (MvPolynomial.X 1)) = LaurentPolynomial.T 1
    rw [map_add, map_mul, AlgHom.commutes, ← LaurentPolynomial.C_eq_algebraMap,
      circleToLaurent_X0, circleToLaurent_X1]
    rw [map_mul, map_neg]
    linear_combination
      LaurentPolynomial.T 1 * h2inv -
      LaurentPolynomial.T 1 * LaurentPolynomial.C (2 : F)⁻¹ * hu2 +
      LaurentPolynomial.T (-1) * LaurentPolynomial.C (2 : F)⁻¹ * hu2
  let tL : (LaurentPolynomial F)ˣ :=
    { val := LaurentPolynomial.T 1
      inv := LaurentPolynomial.T (-1)
      val_inv := by rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
      inv_val := by rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero] }
  have hunit :
      Units.map (circleToLaurent F u hu h2).toMonoidHom (laurentUnit F u hu) = tL :=
    Units.ext hstep1
  have htLp : ∀ k : ℤ, (tL ^ k : (LaurentPolynomial F)ˣ).val = LaurentPolynomial.T k := by
    intro k
    induction k using Int.induction_on with
    | zero => simp [LaurentPolynomial.T_zero]
    | succ i ih =>
      rw [zpow_add, zpow_one, Units.val_mul, ih]
      change LaurentPolynomial.T (i : ℤ) * LaurentPolynomial.T 1 = LaurentPolynomial.T (i + 1)
      rw [← LaurentPolynomial.T_add]
    | pred i ih =>
      rw [zpow_sub, zpow_one, Units.val_mul, ih]
      change LaurentPolynomial.T (-(i : ℤ)) * LaurentPolynomial.T (-1) =
        LaurentPolynomial.T (-(i : ℤ) - 1)
      rw [← LaurentPolynomial.T_add, sub_eq_add_neg]
  have hT : ∀ k : ℤ,
      circleToLaurent F u hu h2 (laurentToCircle F u hu (LaurentPolynomial.T k)) =
        LaurentPolynomial.T k := by
    intro k
    rw [laurentToCircle_T]
    have hm :
        circleToLaurent F u hu h2 (((laurentUnit F u hu) ^ k : (CircleRing F)ˣ).val) =
          ((Units.map (circleToLaurent F u hu h2).toMonoidHom (laurentUnit F u hu)) ^ k :
            (LaurentPolynomial F)ˣ).val := by
      rw [← map_zpow]
      rfl
    rw [hm, hunit, htLp]
  apply AlgHom.ext
  intro p
  induction p using LaurentPolynomial.induction_on' with
  | add f g hf hg =>
    simp only [AlgHom.comp_apply, AlgHom.id_apply, map_add] at hf hg ⊢
    rw [hf, hg]
  | C_mul_T c k =>
    simp only [AlgHom.comp_apply, AlgHom.id_apply, map_mul, LaurentPolynomial.C_eq_algebraMap,
      AlgHom.commutes]
    rw [hT c]

private noncomputable def circleEquivLaurent (F : Type) [Field F] (u : F) (hu : u ^ 2 = -1)
    (h2 : (2 : F) ≠ 0) : CircleRing F ≃ₐ[F] LaurentPolynomial F :=
  AlgEquiv.ofAlgHom (circleToLaurent F u hu h2) (laurentToCircle F u hu)
    (circleEquivLaurent_right F u hu h2) (circleEquivLaurent_left F u hu h2)

private noncomputable def tensorCircleEquiv (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω] :
    TensorProduct F Ω (CircleRing F) ≃ₐ[Ω] CircleRing Ω :=
  let toRight : CircleRing F →ₐ[F] CircleRing Ω :=
    Ideal.Quotient.liftₐ (circleIdeal F)
      (MvPolynomial.aeval fun i : Fin 2 => Ideal.Quotient.mk (circleIdeal Ω) (MvPolynomial.X i))
      (by
        intro p hp
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
        · intro q hq
          simp only [Set.mem_singleton_iff] at hq
          subst hq
          rw [map_sub, map_add, map_pow, map_pow, map_one,
            MvPolynomial.aeval_X, MvPolynomial.aeval_X, circle_rel Ω, sub_self]
        · exact map_zero _
        · intro a b _ _ ha hb; rw [map_add, ha, hb, add_zero]
        · intro a b _ hb; rw [smul_eq_mul, map_mul, hb, mul_zero])
  let fwd : TensorProduct F Ω (CircleRing F) →ₐ[Ω] CircleRing Ω :=
    Algebra.TensorProduct.lift (Algebra.ofId Ω (CircleRing Ω)) toRight
      (fun _ _ => mul_comm _ _)
  let bwdMap : MvPolynomial (Fin 2) Ω →ₐ[Ω] TensorProduct F Ω (CircleRing F) :=
    MvPolynomial.aeval fun i : Fin 2 =>
      (1 : Ω) ⊗ₜ[F] Ideal.Quotient.mk (circleIdeal F) (MvPolynomial.X i)
  let bwd : CircleRing Ω →ₐ[Ω] TensorProduct F Ω (CircleRing F) :=
    Ideal.Quotient.liftₐ (circleIdeal Ω) bwdMap
      (by
        intro p hp
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
        · intro q hq
          simp only [Set.mem_singleton_iff] at hq
          subst hq
          have hb_mul : ∀ x y, bwdMap (x * y) = bwdMap x * bwdMap y := bwdMap.map_mul'
          have hb_add : ∀ x y, bwdMap (x + y) = bwdMap x + bwdMap y := bwdMap.map_add'
          have hx0 : bwdMap (MvPolynomial.X 0) =
              (1 : Ω) ⊗ₜ[F] Ideal.Quotient.mk (circleIdeal F) (MvPolynomial.X 0) :=
            MvPolynomial.aeval_X _ 0
          have hx1 : bwdMap (MvPolynomial.X 1) =
              (1 : Ω) ⊗ₜ[F] Ideal.Quotient.mk (circleIdeal F) (MvPolynomial.X 1) :=
            MvPolynomial.aeval_X _ 1
          have hsq0 : bwdMap (MvPolynomial.X 0 ^ 2) =
              (1 : Ω) ⊗ₜ[F] (Ideal.Quotient.mk (circleIdeal F) (MvPolynomial.X 0) ^ 2) := by
            rw [pow_two, hb_mul, hx0, Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← pow_two]
          have hsq1 : bwdMap (MvPolynomial.X 1 ^ 2) =
              (1 : Ω) ⊗ₜ[F] (Ideal.Quotient.mk (circleIdeal F) (MvPolynomial.X 1) ^ 2) := by
            rw [pow_two, hb_mul, hx1, Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← pow_two]
          have hsub : bwdMap (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1) =
              bwdMap (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) - bwdMap 1 :=
            eq_sub_of_add_eq (by rw [← hb_add, sub_add_cancel])
          have hone : bwdMap 1 = (1 : Ω) ⊗ₜ[F] (1 : CircleRing F) := bwdMap.map_one'
          rw [hsub, hb_add, hsq0, hsq1, hone, ← TensorProduct.tmul_add, circle_rel F, sub_self]
        · exact bwdMap.map_zero'
        · intro a b _ _ ha hb
          exact (bwdMap.map_add' a b).trans (show bwdMap a + bwdMap b = 0 by rw [ha, hb, add_zero])
        · intro a b _ hb
          exact (bwdMap.map_mul' a b).trans (show bwdMap a * bwdMap b = 0 by rw [hb, mul_zero]))
  AlgEquiv.ofAlgHom fwd bwd
    (by
      apply Ideal.Quotient.algHom_ext
      apply MvPolynomial.algHom_ext
      intro i
      change fwd (bwd (Ideal.Quotient.mk (circleIdeal Ω) (MvPolynomial.X i))) =
        Ideal.Quotient.mk (circleIdeal Ω) (MvPolynomial.X i)
      have hb : bwd (Ideal.Quotient.mk (circleIdeal Ω) (MvPolynomial.X i)) =
          (1 : Ω) ⊗ₜ[F] Ideal.Quotient.mk (circleIdeal F) (MvPolynomial.X i) := by
        show bwdMap (MvPolynomial.X i) = _
        exact MvPolynomial.aeval_X _ i
      rw [hb]
      show (Algebra.ofId Ω (CircleRing Ω) 1) *
          toRight (Ideal.Quotient.mk (circleIdeal F) (MvPolynomial.X i)) = _
      rw [map_one, one_mul]
      exact MvPolynomial.aeval_X _ i)
    (by
      apply Algebra.TensorProduct.ext'
      intro c x
      induction x using Submodule.Quotient.induction_on with
      | _ p =>
        induction p using MvPolynomial.induction_on with
        | C a =>
          change bwd (fwd (c ⊗ₜ[F] algebraMap F (CircleRing F) a)) =
            c ⊗ₜ[F] algebraMap F (CircleRing F) a
          have hf : fwd (c ⊗ₜ[F] algebraMap F (CircleRing F) a) =
              algebraMap Ω (CircleRing Ω) c * algebraMap F (CircleRing Ω) a := by
            show algebraMap Ω (CircleRing Ω) c * toRight (algebraMap F (CircleRing F) a) = _
            rw [AlgHom.commutes]
          rw [hf, map_mul, bwd.commutes, IsScalarTower.algebraMap_apply F Ω (CircleRing Ω),
            bwd.commutes, Algebra.TensorProduct.algebraMap_apply,
            Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul,
            mul_one, Algebra.algebraMap_eq_smul_one (R := F) (A := CircleRing F),
            TensorProduct.tmul_smul, TensorProduct.smul_tmul']
          have hsc : (algebraMap Ω Ω) c * (algebraMap Ω Ω) ((algebraMap F Ω) a) = a • c := by
            change c * (algebraMap F Ω) a = a • c
            rw [Algebra.smul_def, mul_comm]
          exact congrArg (fun t : Ω => t ⊗ₜ[F] (1 : CircleRing F)) hsc
        | add p q hp hq =>
          change bwd (fwd (c ⊗ₜ[F] Ideal.Quotient.mk (circleIdeal F) (p + q))) =
            c ⊗ₜ[F] Ideal.Quotient.mk (circleIdeal F) (p + q)
          rw [map_add, TensorProduct.tmul_add, map_add, map_add]
          exact congrArg₂ (· + ·) hp hq
        | mul_X p i hp =>
          change bwd (fwd (c ⊗ₜ[F] Ideal.Quotient.mk (circleIdeal F) (p * MvPolynomial.X i))) =
            c ⊗ₜ[F] Ideal.Quotient.mk (circleIdeal F) (p * MvPolynomial.X i)
          have htm : c ⊗ₜ[F] Ideal.Quotient.mk (circleIdeal F) (p * MvPolynomial.X i) =
              (c ⊗ₜ[F] Ideal.Quotient.mk (circleIdeal F) p) *
                ((1 : Ω) ⊗ₜ[F] Ideal.Quotient.mk (circleIdeal F) (MvPolynomial.X i)) := by
            rw [map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
          rw [htm, map_mul, map_mul]
          refine congrArg₂ (· * ·) hp ?_
          have hf : fwd ((1 : Ω) ⊗ₜ[F] Ideal.Quotient.mk (circleIdeal F) (MvPolynomial.X i)) =
              Ideal.Quotient.mk (circleIdeal Ω) (MvPolynomial.X i) := by
            show algebraMap Ω (CircleRing Ω) 1 *
                toRight (Ideal.Quotient.mk (circleIdeal F) (MvPolynomial.X i)) = _
            rw [map_one, one_mul]
            exact MvPolynomial.aeval_X _ i
          rw [hf]
          show bwdMap (MvPolynomial.X i) = _
          exact MvPolynomial.aeval_X _ i)

private lemma geom_integral_so2 (F : Type) [Field F] [Algebra ℚ_[3] F]
    (Ω : Type) [Field Ω] [Algebra F Ω] [IsAlgClosed Ω] :
    IsDomain (TensorProduct F Ω (CoordRing (so2Ideal F))) := by
  have h2Ω : (2 : Ω) ≠ 0 := by
    intro h
    have h0 : algebraMap F Ω (2 : F) = algebraMap F Ω 0 := by rw [map_ofNat, map_zero, h]
    exact (two_ne_zero_of_alg (F := F)) ((algebraMap F Ω).injective h0)
  let poly : Polynomial Ω := Polynomial.X ^ 2 + Polynomial.C 1
  have hdeg : poly.degree ≠ 0 := by
    have hmon : poly.Monic := Polynomial.monic_X_pow_add_C 1 (by norm_num)
    rw [Polynomial.degree_eq_natDegree hmon.ne_zero, Polynomial.natDegree_X_pow_add_C]
    norm_num
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_root poly hdeg
  have hu2 : u ^ 2 = -1 := eq_neg_of_add_eq_zero_left (by simpa [poly, Polynomial.IsRoot] using hu)
  let e1 : TensorProduct F Ω (CoordRing (so2Ideal F)) ≃ₐ[Ω] TensorProduct F Ω (CircleRing F) :=
    Algebra.TensorProduct.congr (AlgEquiv.refl) (coordEquivCircle F)
  let e : TensorProduct F Ω (CoordRing (so2Ideal F)) ≃ₐ[Ω] LaurentPolynomial Ω :=
    e1.trans ((tensorCircleEquiv F Ω).trans (circleEquivLaurent Ω u hu2 h2Ω))
  exact e.toRingEquiv.toMulEquiv.isDomain (LaurentPolynomial Ω)

private noncomputable def so2ClosedGroup (F : Type) [Field F] [Algebra ℚ_[3] F] :
    ClosedConnectedGroup 2 F where
  definingIdeal := so2Ideal F
  one_mem _ _ _ := inLocus_so2_one
  mul_mem _ _ _ := inLocus_so2_mul
  inv_mem _ _ _ := inLocus_so2_inv
  smooth := smooth_so2 F (two_ne_zero_of_alg (F := F))
  geom_integral := geom_integral_so2 F

private lemma so2_reductive (Ω : Type) [Field Ω] [Algebra ℚ_[3] Ω] [IsAlgClosed Ω]
    (N : Subgroup (Matrix.GeneralLinearGroup (Fin 2) Ω))
    (hsub : ∀ A ∈ N, inLocus (so2Ideal ℚ_[3]) A)
    (_hnorm : ∀ g : Matrix.GeneralLinearGroup (Fin 2) Ω, inLocus (so2Ideal ℚ_[3]) g →
      ∀ A ∈ N, g * A * g⁻¹ ∈ N)
    (hunip : ∀ A ∈ N, (A.val - 1) ^ 2 = 0) :
    N = ⊥ := by
  ext A
  simp only [Subgroup.mem_bot]
  constructor
  · intro hA
    rcases (inLocus_so2_iff A).mp (hsub A hA) with ⟨ha1, ha2, _⟩
    have hu := hunip A hA
    have h00 : (A.val 1 1 - 1) ^ 2 - A.val 1 0 ^ 2 = 0 := by
      have := congrArg (fun M : Matrix (Fin 2) (Fin 2) Ω => M 0 0) hu
      simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, ha1, ha2] at this
      linear_combination this
    have h10 : 2 * (A.val 1 1 - 1) * A.val 1 0 = 0 := by
      have := congrArg (fun M : Matrix (Fin 2) (Fin 2) Ω => M 1 0) hu
      simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, ha1] at this
      linear_combination this
    have h2 : (2 : Ω) ≠ 0 := two_ne_zero_of_alg
    have hx : A.val 1 1 = 1 := by
      rcases mul_eq_zero.mp h10 with h1 | hy
      · rcases mul_eq_zero.mp h1 with h2' | hx'
        · exact absurd h2' h2
        · exact sub_eq_zero.mp hx'
      · rw [hy, zero_pow (by norm_num), sub_zero, pow_two] at h00
        rcases mul_eq_zero.mp h00 with h | h <;> exact sub_eq_zero.mp h
    have hy : A.val 1 0 = 0 := by
      rw [hx, sub_self, zero_pow (by norm_num), zero_sub, neg_eq_zero, pow_two] at h00
      rcases mul_eq_zero.mp h00 with h | h <;> exact h
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha1, ha2, hx, hy]
  · rintro rfl
    exact N.one_mem

private noncomputable abbrev so2Group : ConnectedReductiveGroup ℚ_[3] where
  rank := 2
  rank_pos := by norm_num
  toGroup := so2ClosedGroup ℚ_[3]
  reductive := so2_reductive

private lemma so2_isQuasiSplit : IsQuasiSplit so2Group := by
  refine ⟨so2ClosedGroup ℚ_[3], le_rfl, ?_, ?_⟩
  · intro Ω _ _ _
    apply Group.isSolvable_of_comm
    intro a b
    exact Subtype.ext (so2_mul_comm a.val b.val a.prop b.prop)
  · intro Ω _ _ _ H hGH _ _ A hA
    have hmem : inLocus (baseChangeIdeal (L := Ω) (so2Ideal ℚ_[3])) A :=
      fun p hp => hA p (hGH hp)
    rw [baseChange_so2Ideal] at hmem
    exact (inLocus_so2_iff A).mpr ((inLocus_so2_iff A).mp hmem)

private lemma splitMapSO2_sq {R : Type} [CommRing R] [Algebra L3 R] (t : Fin 1 → Rˣ) :
    let h2 : R := algebraMap L3 R (2 : L3)⁻¹
    let uR : R := algebraMap L3 R uL
    let z : R := (t 0 : R)
    let zi : R := ((t 0)⁻¹ : Rˣ)
    (h2 * (z + zi)) ^ 2 + (-h2 * uR * (z - zi)) ^ 2 = 1 := by
  intro h2 uR z zi
  have h2m : (2 : R) * h2 = 1 := by
    dsimp [h2]
    rw [← map_ofNat (algebraMap L3 R) 2, ← map_mul,
      mul_inv_cancel₀ (two_ne_zero_of_alg (F := L3)), map_one]
  have hu2 : uR ^ 2 = -1 := by
    dsimp [uR]
    rw [← map_pow, uL_sq, map_neg, map_one]
  have hzzi : z * zi = 1 := by
    dsimp [z, zi]
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  calc
    (h2 * (z + zi)) ^ 2 + (-h2 * uR * (z - zi)) ^ 2
      = h2 ^ 2 * ((1 + uR ^ 2) * (z ^ 2 + zi ^ 2) + 2 * (1 - uR ^ 2) * (z * zi)) := by ring
    _ = h2 ^ 2 * ((1 + (-1)) * (z ^ 2 + zi ^ 2) + 2 * (1 - (-1)) * 1) := by rw [hu2, hzzi]
    _ = (2 * h2) ^ 2 := by ring
    _ = 1 ^ 2 := by rw [h2m]
    _ = 1 := one_pow 2

private noncomputable def splitMapSO2 (R : Type) [CommRing R] [Algebra L3 R] :
    (Fin 1 → Rˣ) →* Matrix.GeneralLinearGroup (Fin 2) R where
  toFun t :=
    mkSO2
      (algebraMap L3 R (2 : L3)⁻¹ * ((t 0 : R) + ((t 0)⁻¹ : Rˣ)))
      (-algebraMap L3 R (2 : L3)⁻¹ * algebraMap L3 R uL * ((t 0 : R) - ((t 0)⁻¹ : Rˣ)))
      (splitMapSO2_sq t)
  map_one' := by
    apply Units.ext
    ext i j
    have h2m : algebraMap L3 R (2 : L3)⁻¹ * (1 + 1) = 1 := by
      rw [show (1 : R) + 1 = 2 by ring, ← map_ofNat (algebraMap L3 R) 2, ← map_mul,
        inv_mul_cancel₀ (two_ne_zero_of_alg (F := L3)), map_one]
    fin_cases i <;> fin_cases j <;> simp [mkSO2, mkSO2Mat, h2m]
  map_mul' s t := by
    apply Units.ext
    ext i j
    set h2 : R := algebraMap L3 R (2 : L3)⁻¹
    set uR : R := algebraMap L3 R uL
    set a : R := (s 0).val
    set ai : R := (s 0)⁻¹.val
    set b : R := (t 0).val
    set bi : R := (t 0)⁻¹.val
    have h2m : (2 : R) * h2 = 1 := by
      dsimp [h2]
      rw [← map_ofNat (algebraMap L3 R) 2, ← map_mul,
        mul_inv_cancel₀ (two_ne_zero_of_alg (F := L3)), map_one]
    have hu2 : uR ^ 2 = -1 := by
      dsimp [uR]
      rw [← map_pow, uL_sq, map_neg, map_one]
    have hinv_st : (((s 0 * t 0)⁻¹ : Rˣ) : R) = ai * bi := by
      dsimp [ai, bi]
      rw [mul_inv_rev, mul_comm, Units.val_mul]
    fin_cases i <;> fin_cases j <;>
      simp only [mkSO2, mkSO2Mat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Pi.mul_apply, Units.val_mul, hinv_st]
    · calc
        h2 * (a * b + ai * bi) = h2 * (2 * h2) * (a * b + ai * bi) := by rw [h2m, mul_one]
        _ = h2 * (a + ai) * (h2 * (b + bi)) -
              (-h2 * uR * (a - ai)) * (-h2 * uR * (b - bi)) +
              h2 ^ 2 * (a - ai) * (b - bi) * (1 + uR ^ 2) := by ring
        _ = h2 * (a + ai) * (h2 * (b + bi)) +
              -(-h2 * uR * (a - ai)) * (-h2 * uR * (b - bi)) := by rw [hu2]; ring
    · calc
        -(-h2 * uR * (a * b - ai * bi))
          = h2 * (2 * h2) * uR * (a * b - ai * bi) := by rw [h2m, mul_one]; ring
        _ = h2 * (a + ai) * -(-h2 * uR * (b - bi)) +
              -(-h2 * uR * (a - ai)) * (h2 * (b + bi)) := by ring
    · calc
        -h2 * uR * (a * b - ai * bi)
          = -h2 * (2 * h2) * uR * (a * b - ai * bi) := by rw [h2m, mul_one]
        _ = -h2 * uR * (a - ai) * (h2 * (b + bi)) +
              h2 * (a + ai) * (-h2 * uR * (b - bi)) := by ring
    · calc
        h2 * (a * b + ai * bi) = h2 * (2 * h2) * (a * b + ai * bi) := by rw [h2m, mul_one]
        _ = -h2 * uR * (a - ai) * -(-h2 * uR * (b - bi)) +
              h2 * (a + ai) * (h2 * (b + bi)) +
              h2 ^ 2 * (a - ai) * (b - bi) * (1 + uR ^ 2) := by ring
        _ = -h2 * uR * (a - ai) * -(-h2 * uR * (b - bi)) +
              h2 * (a + ai) * (h2 * (b + bi)) := by rw [hu2]; ring

private lemma so2_isSplitOver : IsSplitOver (L := L3) so2Group := by
  refine ⟨1, so2ClosedGroup L3, ?_, ?_, ?_⟩
  · change baseChangeIdeal (L := L3) (so2Ideal ℚ_[3]) ≤ so2Ideal L3
    rw [baseChange_so2Ideal]
  · refine ⟨⟨?_⟩, splitMapSO2, ?_, ?_, ?_, ?_⟩
    · have eDom : LaurentPolynomial L3 ≃ₐ[L3] AddMonoidAlgebra L3 (Fin 1 → ℤ) :=
        AddMonoidAlgebra.domCongr L3 L3 (AddEquiv.funUnique (Fin 1) ℤ).symm
      exact (coordEquivCircle L3).trans
        ((circleEquivLaurent L3 uL uL_sq (two_ne_zero_of_alg (F := L3))).trans eDom)
    · intro R _ _ t
      change inLocus (so2Ideal L3) (splitMapSO2 R t)
      rw [inLocus_so2_iff]
      refine ⟨rfl, rfl, splitMapSO2_sq t⟩
    · intro R _ _ s t hst
      funext i
      fin_cases i
      change s 0 = t 0
      have h00 :
          algebraMap L3 R (2 : L3)⁻¹ * ((s 0 : R) + ((s 0)⁻¹ : Rˣ)) =
            algebraMap L3 R (2 : L3)⁻¹ * ((t 0 : R) + ((t 0)⁻¹ : Rˣ)) :=
        congrArg (fun M : Matrix.GeneralLinearGroup (Fin 2) R => M.val 0 0) hst
      have h10 :
          -algebraMap L3 R (2 : L3)⁻¹ * algebraMap L3 R uL * ((s 0 : R) - ((s 0)⁻¹ : Rˣ)) =
            -algebraMap L3 R (2 : L3)⁻¹ * algebraMap L3 R uL * ((t 0 : R) - ((t 0)⁻¹ : Rˣ)) :=
        congrArg (fun M : Matrix.GeneralLinearGroup (Fin 2) R => M.val 1 0) hst
      set h2 : R := algebraMap L3 R (2 : L3)⁻¹
      set uR : R := algebraMap L3 R uL
      have h2m : (2 : R) * h2 = 1 := by
        dsimp [h2]
        rw [← map_ofNat (algebraMap L3 R) 2, ← map_mul,
          mul_inv_cancel₀ (two_ne_zero_of_alg (F := L3)), map_one]
      have hu2 : uR ^ 2 = -1 := by
        dsimp [uR]
        rw [← map_pow, uL_sq, map_neg, map_one]
      have hrec : ∀ w : Rˣ,
          h2 * ((w : R) + ((w⁻¹ : Rˣ) : R)) + uR * (-h2 * uR * ((w : R) - ((w⁻¹ : Rˣ) : R))) =
            (w : R) := by
        intro w
        calc
          h2 * ((w : R) + ((w⁻¹ : Rˣ) : R)) + uR * (-h2 * uR * ((w : R) - ((w⁻¹ : Rˣ) : R)))
            = h2 * ((1 - uR ^ 2) * (w : R) + (1 + uR ^ 2) * ((w⁻¹ : Rˣ) : R)) := by ring
          _ = (2 * h2) * (w : R) := by rw [hu2]; ring
          _ = (w : R) := by rw [h2m, one_mul]
      apply Units.ext
      rw [← hrec (s 0), ← hrec (t 0), h00, h10]
    · intro R _ _ A hA
      change inLocus (so2Ideal L3) A at hA
      rcases (inLocus_so2_iff A).mp hA with ⟨ha1, ha2, ha3⟩
      set uR : R := algebraMap L3 R uL
      set h2 : R := algebraMap L3 R (2 : L3)⁻¹
      have hu2 : uR ^ 2 = -1 := by
        dsimp [uR]
        rw [← map_pow, uL_sq, map_neg, map_one]
      have h2m : (2 : R) * h2 = 1 := by
        dsimp [h2]
        rw [← map_ofNat (algebraMap L3 R) 2, ← map_mul,
          mul_inv_cancel₀ (two_ne_zero_of_alg (F := L3)), map_one]
      let zU : Rˣ :=
        { val := A.val 0 0 + uR * A.val 1 0
          inv := A.val 0 0 - uR * A.val 1 0
          val_inv := by
            calc
              (A.val 0 0 + uR * A.val 1 0) * (A.val 0 0 - uR * A.val 1 0)
                = A.val 0 0 ^ 2 - uR ^ 2 * A.val 1 0 ^ 2 := by ring
              _ = A.val 0 0 ^ 2 + A.val 1 0 ^ 2 := by rw [hu2]; ring
              _ = 1 := ha3
          inv_val := by
            calc
              (A.val 0 0 - uR * A.val 1 0) * (A.val 0 0 + uR * A.val 1 0)
                = A.val 0 0 ^ 2 - uR ^ 2 * A.val 1 0 ^ 2 := by ring
              _ = A.val 0 0 ^ 2 + A.val 1 0 ^ 2 := by rw [hu2]; ring
              _ = 1 := ha3 }
      refine ⟨fun _ => zU, ?_⟩
      apply Units.ext
      ext i j
      fin_cases i <;> fin_cases j
      · change h2 * ((A.val 0 0 + uR * A.val 1 0) + (A.val 0 0 - uR * A.val 1 0)) = A.val 0 0
        calc
          h2 * ((A.val 0 0 + uR * A.val 1 0) + (A.val 0 0 - uR * A.val 1 0))
            = (2 * h2) * A.val 0 0 := by ring
          _ = A.val 0 0 := by rw [h2m, one_mul]
      · change -(-h2 * uR * ((A.val 0 0 + uR * A.val 1 0) - (A.val 0 0 - uR * A.val 1 0))) =
          A.val 0 1
        rw [ha2]
        calc
          -(-h2 * uR * ((A.val 0 0 + uR * A.val 1 0) - (A.val 0 0 - uR * A.val 1 0)))
            = (2 * h2) * uR ^ 2 * A.val 1 0 := by ring
          _ = -A.val 1 0 := by rw [h2m, hu2]; ring
      · change -h2 * uR * ((A.val 0 0 + uR * A.val 1 0) - (A.val 0 0 - uR * A.val 1 0)) =
          A.val 1 0
        calc
          -h2 * uR * ((A.val 0 0 + uR * A.val 1 0) - (A.val 0 0 - uR * A.val 1 0))
            = -(2 * h2) * uR ^ 2 * A.val 1 0 := by ring
          _ = A.val 1 0 := by rw [h2m, hu2]; ring
      · change h2 * ((A.val 0 0 + uR * A.val 1 0) + (A.val 0 0 - uR * A.val 1 0)) = A.val 1 1
        rw [← ha1]
        calc
          h2 * ((A.val 0 0 + uR * A.val 1 0) + (A.val 0 0 - uR * A.val 1 0))
            = (2 * h2) * A.val 0 0 := by ring
          _ = A.val 0 0 := by rw [h2m, one_mul]
    · intro R S _ _ _ _ f t
      apply Units.ext
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [mapGL, splitMapSO2, mkSO2, mkSO2Mat, RingHom.mapMatrix_apply, Matrix.map_apply]
  · intro Ω _ _ _ _ S hGS _ _ A hA
    have hmem :
        inLocus (baseChangeIdeal (L := Ω) (baseChangeIdeal (L := L3) (so2Ideal ℚ_[3]))) A :=
      fun p hp => hA p (hGS hp)
    rw [baseChange_so2Ideal, baseChange_so2Ideal] at hmem
    exact (inLocus_so2_iff A).mpr ((inLocus_so2_iff A).mp hmem)

private lemma so2_isUnramified : IsUnramified (L := L3) so2Group :=
  ⟨so2_isQuasiSplit, so2_isSplitOver⟩

/-! ### Part 4: The basic element `b ∈ SO_2(L3)` with no `ℚ_[3]`-rational representative -/

private lemma bElem_sq : (5 / 3 : L3) ^ 2 + (-(4 / 3 : L3) * uL) ^ 2 = 1 := by
  have h3 : (3 : L3) ≠ 0 := three_ne_zero_L3
  calc
    (5 / 3 : L3) ^ 2 + (-(4 / 3 : L3) * uL) ^ 2
      = (25 + 16 * uL ^ 2) / 3 ^ 2 := by field_simp [h3]; ring
    _ = (25 + 16 * (-1)) / 3 ^ 2 := by rw [uL_sq]
    _ = 1 := by field_simp [h3]; norm_num

private noncomputable def bElem : Matrix.GeneralLinearGroup (Fin 2) L3 :=
  mkSO2 (5 / 3) (-(4 / 3) * uL) bElem_sq

private lemma bElem_inLocus : inLocus (so2Ideal ℚ_[3]) bElem := by
  rw [inLocus_so2_iff]
  exact ⟨rfl, rfl, bElem_sq⟩

private lemma sigmaL_bElem : mapGL sigmaL.toRingHom bElem = bElem⁻¹ := by
  apply Units.ext
  ext i j
  have h53 : sigmaL (5 / 3 : L3) = 5 / 3 := by
    rw [map_div₀, map_ofNat, map_ofNat]
  have h43 : sigmaL (4 / 3 : L3) = 4 / 3 := by
    rw [map_div₀, map_ofNat, map_ofNat]
  fin_cases i <;> fin_cases j <;>
    simp [mapGL, bElem, mkSO2, mkSO2Mat, RingHom.mapMatrix_apply, Matrix.map_apply,
      h53, h43, sigmaL_uL]

private lemma bElem_isBasic : IsBasic completionData3 so2Group bElem := by
  refine ⟨1, inLocus_so2_one, 2, by norm_num, fun _ _ _ => 1, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro R _ _ t
      change inLocus (baseChangeIdeal (L := L3) (so2Ideal ℚ_[3])) 1
      rw [baseChange_so2Ideal]
      exact inLocus_so2_one
    · intro _ _ _ _ _ _
      simp
    · intro _ _ _ _ _ _ _ _
      simp
    · intro _
      simp
  · dsimp only
    rw [inv_one, one_mul, map_one, mul_one]
    change mapGL (((RingEquiv.refl L3).trans sigmaL).trans sigmaL).toRingHom bElem = bElem
    have hcomp :
        mapGL (((RingEquiv.refl L3).trans sigmaL).trans sigmaL).toRingHom bElem =
          mapGL sigmaL.toRingHom (mapGL sigmaL.toRingHom bElem) := by
      apply Units.ext
      ext i j
      simp [mapGL, RingHom.mapMatrix_apply, Matrix.map_apply]
    rw [hcomp, sigmaL_bElem, map_inv, sigmaL_bElem, inv_inv]
  · refine ⟨Units.mk0 (3 : L3) three_ne_zero_L3, ?_, ?_⟩
    · change (3 : L3) = algebraMap ℤ_[3] L3 3
      rw [map_ofNat]
    · dsimp only
      rw [inv_one, one_mul, map_one, mul_one]
      change (1 : Matrix.GeneralLinearGroup (Fin 2) L3) *
          mapGL (RingEquiv.refl L3).toRingHom bElem *
          mapGL ((RingEquiv.refl L3).trans sigmaL).toRingHom bElem = 1
      have hid : mapGL (RingEquiv.refl L3).toRingHom bElem = bElem := by
        apply Units.ext; ext i j; simp [mapGL]
      have hs : mapGL ((RingEquiv.refl L3).trans sigmaL).toRingHom bElem =
          mapGL sigmaL.toRingHom bElem := by
        apply Units.ext; ext i j; simp [mapGL, RingHom.mapMatrix_apply, Matrix.map_apply]
      rw [one_mul, hid, hs, sigmaL_bElem, mul_inv_cancel]

private noncomputable def chi (A : Matrix.GeneralLinearGroup (Fin 2) L3) : L3 :=
  A.val 0 0 + uL * A.val 1 0

private lemma chi_one : chi 1 = 1 := by
  simp [chi]

private lemma chi_mul (A B : Matrix.GeneralLinearGroup (Fin 2) L3)
    (hA : inLocus (so2Ideal ℚ_[3]) A) (hB : inLocus (so2Ideal ℚ_[3]) B) :
    chi (A * B) = chi A * chi B := by
  rcases (inLocus_so2_iff A).mp hA with ⟨ha1, ha2, _⟩
  rcases (inLocus_so2_iff B).mp hB with ⟨hb1, _, _⟩
  dsimp [chi]
  change (A.val * B.val) 0 0 + uL * (A.val * B.val) 1 0 = _
  simp only [Matrix.mul_apply, Fin.sum_univ_two, ha1, ha2, hb1]
  calc
    A.val 1 1 * B.val 1 1 + -A.val 1 0 * B.val 1 0 +
        uL * (A.val 1 0 * B.val 1 1 + A.val 1 1 * B.val 1 0)
      = (A.val 1 1 + uL * A.val 1 0) * (B.val 1 1 + uL * B.val 1 0) -
          A.val 1 0 * B.val 1 0 * (uL ^ 2 + 1) := by ring
    _ = (A.val 1 1 + uL * A.val 1 0) * (B.val 1 1 + uL * B.val 1 0) := by rw [uL_sq]; ring

private lemma chi_ne_zero (A : Matrix.GeneralLinearGroup (Fin 2) L3)
    (hA : inLocus (so2Ideal ℚ_[3]) A) : chi A ≠ 0 := by
  intro h
  have h1 : chi (A * A⁻¹) = 1 := by rw [mul_inv_cancel, chi_one]
  rw [chi_mul A A⁻¹ hA (inLocus_so2_inv A hA), h, zero_mul] at h1
  exact zero_ne_one h1

private lemma chi_inv (A : Matrix.GeneralLinearGroup (Fin 2) L3)
    (hA : inLocus (so2Ideal ℚ_[3]) A) : chi A⁻¹ = (chi A)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← chi_mul A⁻¹ A (inLocus_so2_inv A hA) hA, inv_mul_cancel, chi_one]

private lemma chi_sigma (A : Matrix.GeneralLinearGroup (Fin 2) L3)
    (hA : inLocus (so2Ideal ℚ_[3]) A) :
    chi (mapGL sigmaL.toRingHom A) = (sigmaL (chi A))⁻¹ := by
  rcases (inLocus_so2_iff A).mp hA with ⟨_, _, ha3⟩
  apply eq_inv_of_mul_eq_one_left
  have hprod : (sigmaL (A.val 0 0) + uL * sigmaL (A.val 1 0)) *
      sigmaL (A.val 0 0 + uL * A.val 1 0) = 1 := by
    rw [map_add, map_mul, sigmaL_uL]
    calc
      (sigmaL (A.val 0 0) + uL * sigmaL (A.val 1 0)) *
          (sigmaL (A.val 0 0) + -uL * sigmaL (A.val 1 0))
        = sigmaL (A.val 0 0) ^ 2 - uL ^ 2 * sigmaL (A.val 1 0) ^ 2 := by ring
      _ = sigmaL (A.val 0 0) ^ 2 + sigmaL (A.val 1 0) ^ 2 := by rw [uL_sq]; ring
      _ = sigmaL (A.val 0 0 ^ 2 + A.val 1 0 ^ 2) := by rw [map_add, map_pow, map_pow]
      _ = sigmaL 1 := by rw [ha3]
      _ = 1 := map_one _
  simpa [chi, mapGL, RingHom.mapMatrix_apply, Matrix.map_apply] using hprod

private lemma chi_bElem : chi bElem = 3 := by
  dsimp [chi, bElem, mkSO2, mkSO2Mat]
  have h3 : (3 : L3) ≠ 0 := three_ne_zero_L3
  calc
    (5 / 3 : L3) + uL * (-(4 / 3 : L3) * uL) = (5 / 3 : L3) - (4 / 3 : L3) * uL ^ 2 := by ring
    _ = (5 / 3 : L3) - (4 / 3 : L3) * (-1) := by rw [uL_sq]
    _ = 3 := by field_simp [h3]; norm_num

private lemma bElem_not_hasRationalRep : ¬ HasRationalRep sigmaL so2Group bElem := by
  rintro ⟨g, hg, a, ha, heq⟩
  change inLocus (so2Ideal ℚ_[3]) g at hg
  change inLocus (so2Ideal ℚ_[3]) a at ha
  have haL : inLocus (so2Ideal ℚ_[3]) (mapGL (algebraMap ℚ_[3] L3) a) := by
    rw [inLocus_so2_iff] at ha ⊢
    rcases ha with ⟨ha1, ha2, ha3⟩
    refine ⟨?_, ?_, ?_⟩
    · simp [mapGL, RingHom.mapMatrix_apply, Matrix.map_apply, ha1]
    · simp [mapGL, RingHom.mapMatrix_apply, Matrix.map_apply, ha2]
    · change algebraMap ℚ_[3] L3 (a.val 0 0) ^ 2 + algebraMap ℚ_[3] L3 (a.val 1 0) ^ 2 = 1
      rw [← map_pow, ← map_pow, ← map_add, ha3, map_one]
  have hsg : inLocus (so2Ideal ℚ_[3]) (mapGL sigmaL.toRingHom g) := by
    rw [inLocus_so2_iff] at hg ⊢
    rcases hg with ⟨hg1, hg2, hg3⟩
    refine ⟨?_, ?_, ?_⟩
    · simp [mapGL, RingHom.mapMatrix_apply, Matrix.map_apply, hg1]
    · simp [mapGL, RingHom.mapMatrix_apply, Matrix.map_apply, hg2]
    · change sigmaL (g.val 0 0) ^ 2 + sigmaL (g.val 1 0) ^ 2 = 1
      rw [← map_pow, ← map_pow, ← map_add, hg3, map_one]
  have hchi := congrArg chi heq
  rw [chi_mul (g⁻¹ * bElem) (mapGL sigmaL.toRingHom g)
      (inLocus_so2_mul g⁻¹ bElem (inLocus_so2_inv g hg) bElem_inLocus) hsg,
    chi_mul g⁻¹ bElem (inLocus_so2_inv g hg) bElem_inLocus,
    chi_inv g hg, chi_bElem, chi_sigma g hg] at hchi
  set z : L3 := chi g
  set w : L3 := chi (mapGL (algebraMap ℚ_[3] L3) a)
  have hz0 : z ≠ 0 := chi_ne_zero g hg
  have hsz0 : sigmaL z ≠ 0 := (map_ne_zero sigmaL).mpr hz0
  have hw0 : w ≠ 0 := chi_ne_zero _ haL
  have hfix_a : mapGL sigmaL.toRingHom (mapGL (algebraMap ℚ_[3] L3) a) =
      mapGL (algebraMap ℚ_[3] L3) a := by
    apply Units.ext
    ext i j
    simp [mapGL, RingHom.mapMatrix_apply, Matrix.map_apply, sigmaL_fixes_K3]
  have hw_eq : w * sigmaL w = 1 := by
    have hcw : w = (sigmaL w)⁻¹ := by
      have := congrArg chi hfix_a
      rw [chi_sigma _ haL] at this
      exact this.symm
    calc
      w * sigmaL w = (sigmaL w)⁻¹ * sigmaL w := by rw [← hcw]
      _ = 1 := inv_mul_cancel₀ ((map_ne_zero sigmaL).mpr hw0)
  have h3_eq : (3 : L3) = w * z * sigmaL z := by
    have hm := congrArg (fun t => z * t * sigmaL z) hchi
    have hlhs : z * (z⁻¹ * 3 * (sigmaL z)⁻¹) * sigmaL z = 3 := by
      field_simp [hz0, hsz0]
    calc
      (3 : L3) = z * (z⁻¹ * 3 * (sigmaL z)⁻¹) * sigmaL z := hlhs.symm
      _ = z * w * sigmaL z := hm
      _ = w * z * sigmaL z := by ring
  obtain ⟨kw, uw, hwf⟩ := exists_zpow_three_mul_unit w hw0
  obtain ⟨kz, uz, hzf⟩ := exists_zpow_three_mul_unit z hz0
  have hsw : sigmaL w =
      (3 : L3) ^ kw * algebraMap OL3 L3 (Units.map sigmaO.toMonoidHom uw : OL3) := by
    rw [hwf, map_mul, map_zpow₀, map_ofNat, sigmaL_extends]
    rfl
  have hsz : sigmaL z =
      (3 : L3) ^ kz * algebraMap OL3 L3 (Units.map sigmaO.toMonoidHom uz : OL3) := by
    rw [hzf, map_mul, map_zpow₀, map_ofNat, sigmaL_extends]
    rfl
  have hkw0 : kw = 0 := by
    have hmul : (3 : L3) ^ (kw + kw) *
        algebraMap OL3 L3 ((uw * Units.map sigmaO.toMonoidHom uw : OL3ˣ) : OL3) =
        (3 : L3) ^ (0 : ℤ) * algebraMap OL3 L3 ((1 : OL3ˣ) : OL3) := by
      rw [zpow_add₀ three_ne_zero_L3, Units.val_mul, map_mul, zpow_zero, Units.val_one, map_one,
        one_mul]
      calc
        (3 : L3) ^ kw * (3 : L3) ^ kw *
            (algebraMap OL3 L3 (uw : OL3) *
              algebraMap OL3 L3 ((Units.map sigmaO.toMonoidHom uw : OL3ˣ) : OL3))
          = ((3 : L3) ^ kw * algebraMap OL3 L3 (uw : OL3)) *
              ((3 : L3) ^ kw *
                algebraMap OL3 L3 ((Units.map sigmaO.toMonoidHom uw : OL3ˣ) : OL3)) := by ring
        _ = w * sigmaL w := by rw [← hwf, ← hsw]
        _ = 1 := hw_eq
    have he := three_zpow_mul_unit_inj hmul
    omega
  have hodd : (1 : ℤ) = kw + kz + kz := by
    have hmul : (3 : L3) ^ (1 : ℤ) * algebraMap OL3 L3 ((1 : OL3ˣ) : OL3) =
        (3 : L3) ^ (kw + kz + kz) *
          algebraMap OL3 L3 ((uw * uz * Units.map sigmaO.toMonoidHom uz : OL3ˣ) : OL3) := by
      rw [zpow_one, Units.val_one, map_one, mul_one,
        zpow_add₀ three_ne_zero_L3, zpow_add₀ three_ne_zero_L3,
        Units.val_mul, Units.val_mul, map_mul, map_mul]
      calc
        (3 : L3) = w * z * sigmaL z := h3_eq
        _ = ((3 : L3) ^ kw * algebraMap OL3 L3 (uw : OL3)) *
              ((3 : L3) ^ kz * algebraMap OL3 L3 (uz : OL3)) *
              ((3 : L3) ^ kz *
                algebraMap OL3 L3 ((Units.map sigmaO.toMonoidHom uz : OL3ˣ) : OL3)) := by
            rw [hsz, hwf, hzf]
        _ = (3 : L3) ^ kw * (3 : L3) ^ kz * (3 : L3) ^ kz *
              (algebraMap OL3 L3 (uw : OL3) * algebraMap OL3 L3 (uz : OL3) *
                algebraMap OL3 L3 ((Units.map sigmaO.toMonoidHom uz : OL3ˣ) : OL3)) := by ring
    exact three_zpow_mul_unit_inj hmul
  omega

private lemma not_question2c : ¬ Question2c := by
  intro h
  exact bElem_not_hasRationalRep
    (h ℚ_[3] ℤ_[3] L3 OL3 completionData3 so2Group so2_isUnramified bElem
      bElem_inLocus bElem_isBasic)

end OMA.P_mo_346697

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_346697.main) := by
  rintro (h1 | h2a | h2b | h2c)
  · exact OMA.P_mo_346697.not_question2c
      (fun K OK L OL _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d G _ b hb _ =>
        h1 K OK L OL d G b hb)
  · exact OMA.P_mo_346697.not_question2c
      (fun K OK L OL _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d G _ b hb hbas =>
        h2a K OK L OL d G b hb hbas)
  · exact OMA.P_mo_346697.not_question2c
      (fun K OK L OL _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d G hunr b hb _ =>
        h2b K OK L OL d G hunr b hb)
  · exact OMA.P_mo_346697.not_question2c h2c
