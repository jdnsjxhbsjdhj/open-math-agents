import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @drdedge

/-!
# Recovering the trace from one nonzero five-torsion point

An injection on torsion suffices at every prime of good reduction.
Use the same lift of Frobenius on both curves and transport its quadratic
equation along the given equivalence. The two equations differ only by
an integer multiple of a point of order five.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1

open WeierstrassCurve
open scoped Classical

/-- Geometric nontriviality, without a choice of basis or a rank computation. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [DecidableEq K]
    (E : WeierstrassCurve K) [E.IsElliptic],
    ∃ P : E.toAffine.Point, P ≠ 0 ∧ (5 : ℕ) • P = 0

/-- Reduction on prime-to-characteristic torsion and compatibility with one
lift of arithmetic Frobenius, simultaneously for every good integral model. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 5 →
    let K := AlgebraicClosure ℚ
    let L := AlgebraicClosure (ZMod p)
    ∃ σ : K ≃ₐ[ℚ] K, ∀ W : WeierstrassCurve ℤ, ¬ ((p : ℤ) ∣ W.Δ) →
      let T := AddSubgroup.torsionBy (W.baseChange K).toAffine.Point 5
      let E := W.map (Int.castRingHom (ZMod p))
      ∃ r : T →+ (E.baseChange L).toAffine.Point, Function.Injective r ∧
        ∀ P Q : T, Affine.Point.map (W' := W.toAffine) σ.toAlgHom P.val = Q.val →
          Affine.Point.map (W' := E.toAffine) (FiniteField.frobeniusAlgHom (ZMod p) L) (r P) = r Q

/-- The Frobenius equation over a finite field, restricted to five-torsion. -/
def H3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 5 →
    ∀ E : WeierstrassCurve (ZMod p), E.Δ ≠ 0 →
      let L := AlgebraicClosure (ZMod p)
      let F := Affine.Point.map (W' := E.toAffine) (FiniteField.frobeniusAlgHom (ZMod p) L)
      ∀ P : (E.baseChange L).toAffine.Point, (5 : ℕ) • P = 0 →
        F (F P) + p • P = ((p : ℤ) + 1 - (Nat.card E.toAffine.Point : ℤ)) • F P

theorem main : H1 → H2 → H3 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1.H4 := by
  intro existsPoint reduce quadratic W V hW _ he p hp hp5 hwp hvp
  letI : Fact p.Prime := ⟨hp⟩
  let K := AlgebraicClosure ℚ
  let T := fun U : WeierstrassCurve ℤ => AddSubgroup.torsionBy (U.baseChange K).toAffine.Point 5
  let card := fun U : WeierstrassCurve ℤ =>
    Nat.card (U.map (Int.castRingHom (ZMod p))).toAffine.Point
  let a := fun U : WeierstrassCurve ℤ => (p : ℤ) + 1 - (card U : ℤ)
  obtain ⟨σ, hr⟩ := reduce p hp5
  let act := fun U : WeierstrassCurve ℤ => Affine.Point.map (W' := U.toAffine) σ.toAlgHom
  have law (U : WeierstrassCurve ℤ) (hu : ¬ ((p : ℤ) ∣ U.Δ)) (P Q R : T U)
      (hPQ : act U P.val = Q.val) (hQR : act U Q.val = R.val) :
      R + p • P = a U • Q := by
    let E := U.map (Int.castRingHom (ZMod p))
    have hE : E.Δ ≠ 0 := by
      rw [show E = U.map (Int.castRingHom (ZMod p)) from rfl, map_Δ]
      exact fun h => hu ((ZMod.intCast_zmod_eq_zero_iff_dvd U.Δ p).mp h)
    obtain ⟨r, inj, comp⟩ := hr U hu
    have hP : (5 : ℕ) • r P = 0 := by
      rw [← map_nsmul, AddSubgroup.torsionBy.nsmul (n := 5), map_zero]
    have eq := quadratic p hp5 E hE (r P) hP
    rw [comp P Q hPQ, comp Q R hQR] at eq
    apply inj
    rw [map_add, map_nsmul, map_zsmul]
    exact eq
  haveI : (W.baseChange K).IsElliptic := by
    rw [isElliptic_iff, isUnit_iff_ne_zero, WeierstrassCurve.baseChange, map_Δ]
    simpa using (Int.cast_ne_zero (α := K)).mpr hW
  obtain ⟨x, hx, hx5⟩ := existsPoint K (W.baseChange K)
  let P : T W := ⟨x, AddSubgroup.torsionBy.nsmul_iff (n := 5) |>.mpr hx5⟩
  have step (Y : T W) : act W Y.val ∈ T W := by
    apply (AddSubgroup.torsionBy.nsmul_iff (n := 5)).mpr
    rw [← map_nsmul, (AddSubgroup.torsionBy.nsmul_iff (n := 5)).mp Y.property, map_zero]
  let Q : T W := ⟨act W P.val, step P⟩
  let R : T W := ⟨act W Q.val, step Q⟩
  have hn : Q ≠ 0 := by
    intro h
    apply hx
    apply Affine.Point.map_injective (W' := W.toAffine) σ.toAlgHom
    rw [map_zero]
    exact congrArg Subtype.val h
  obtain ⟨e, commute⟩ := he
  have hw := law W hwp P Q R rfl rfl
  have hv := law V hvp (e P) (e Q) (e R) (commute σ P Q rfl) (commute σ Q R rfl)
  have eq : a W • Q = a V • Q := by
    apply e.injective
    rw [← hw, map_add, map_nsmul, map_zsmul]
    exact hv
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have ho : addOrderOf Q = 5 := addOrderOf_eq_prime (AddSubgroup.torsionBy.nsmul (n := 5) Q) hn
  have hd : (addOrderOf Q : ℤ) ∣ a W - a V :=
    addOrderOf_dvd_iff_zsmul_eq_zero.mpr (by rw [sub_zsmul, eq, add_neg_cancel])
  rw [ho] at hd
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr hd
  have diff : a W - a V = (card V : ℤ) - (card W : ℤ) := by unfold a; ring
  rw [diff, Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at hz
  exact sub_eq_zero.mp hz

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1
