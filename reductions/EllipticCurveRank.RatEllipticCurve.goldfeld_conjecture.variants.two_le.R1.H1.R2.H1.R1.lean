import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R2
import Mathlib

-- Credit: @bigdegenenergy

/-! Reduction of the positive squarefree 16-descent quotient density-zero target
(`R1.H1.R2.H1`) to three canonical arithmetic components:
1. `H1`: Only finitely many positive squarefree twists `E^a` possess a rational point
   of exact order 4 (via the degree-6 4-division polynomial).
2. `H2`: When `E^a(Q)` has no point of exact order 4,
   `|8 * (E^a(Q) / 16 E^a(Q))| * |E(Q)[2]| <= |E^a(Q) / 2 E^a(Q)|`.
3. `H3`: Positive squarefree twists with weak Mordell-Weil quotient size
   `|E^a(Q) / 2 E^a(Q)| >= 4 * |E(Q)[2]|` have natural density zero. -/

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R2_H1_R1

open EllipticCurveRank Finset Filter
open scoped Topology Classical

/-- Only finitely many positive squarefree twists of `E` have a rational point of exact order 4. -/
def H1 : Prop :=
  ∀ E : RatEllipticCurve,
    {a : ℕ | Squarefree a ∧
      ∃ P : (E.quadraticTwist (a : ℤ)).Point, (4 : ℕ) • P = 0 ∧ (2 : ℕ) • P ≠ 0}.Finite

/-- Without rational points of exact order 4, `|8 * (E^a(Q) / 16 E^a(Q))| * |E(Q)[2]|` is bounded
above by `|E^a(Q) / 2 E^a(Q)|`. -/
def H2 : Prop :=
  ∀ (E : RatEllipticCurve) (a : ℕ), Squarefree a →
    (∀ P : (E.quadraticTwist (a : ℤ)).Point, (4 : ℕ) • P = 0 → (2 : ℕ) • P = 0) →
    (let M := (E.quadraticTwist (a : ℤ)).Point
     let Q := M ⧸ LinearMap.range ((16 : ℤ) • (LinearMap.id : M →ₗ[ℤ] M))
     Nat.card (LinearMap.range ((8 : ℤ) • (LinearMap.id : Q →ₗ[ℤ] Q)))) *
      Nat.card (nsmulAddMonoidHom (α := E.toWeierstrass.Point) 2).ker ≤
      Nat.card ((E.quadraticTwist (a : ℤ)).Point ⧸
        (nsmulAddMonoidHom (α := (E.quadraticTwist (a : ℤ)).Point) 2).range)

/-- Positive squarefree twists with weak Mordell-Weil quotient size at least `4 * |E(Q)[2]|`
have natural density zero. -/
def H3 : Prop :=
  ∀ E : RatEllipticCurve,
    Tendsto
      (fun H : ℕ ↦
        (((Icc 1 H).filter (fun a : ℕ ↦
          Squarefree a ∧
          4 * Nat.card (nsmulAddMonoidHom (α := E.toWeierstrass.Point) 2).ker ≤
            Nat.card ((E.quadraticTwist (a : ℤ)).Point ⧸
              (nsmulAddMonoidHom (α := (E.quadraticTwist (a : ℤ)).Point) 2).range))).card : ℝ) /
          (H : ℝ))
      atTop (𝓝 0)

theorem main : H1 → H2 → H3 →
    OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R2.H1 := by
  intro h1 h2 h3 E
  let Bfin : Finset ℕ := (h1 E).toFinset
  let T (a : ℕ) : Prop :=
    Squarefree a ∧
    4 ≤ (let M := (E.quadraticTwist (a : ℤ)).Point
         let Q := M ⧸ LinearMap.range ((16 : ℤ) • (LinearMap.id : M →ₗ[ℤ] M))
         Nat.card (LinearMap.range ((8 : ℤ) • (LinearMap.id : Q →ₗ[ℤ] Q))))
  let S (a : ℕ) : Prop :=
    Squarefree a ∧
    4 * Nat.card (nsmulAddMonoidHom (α := E.toWeierstrass.Point) 2).ker ≤
      Nat.card ((E.quadraticTwist (a : ℤ)).Point ⧸
        (nsmulAddMonoidHom (α := (E.quadraticTwist (a : ℤ)).Point) 2).range)
  have hB_tendsto : Tendsto (fun H : ℕ ↦ (Bfin.card : ℝ) / (H : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hupper : Tendsto
      (fun H : ℕ ↦ (Bfin.card : ℝ) / (H : ℝ) + (((Icc 1 H).filter S).card : ℝ) / (H : ℝ))
      atTop (𝓝 0) := by
    have h := hB_tendsto.add (h3 E)
    rwa [zero_add] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · exact Eventually.of_forall fun H ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · refine Eventually.of_forall fun H ↦ ?_
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg H)
    have hsub : (Icc 1 H).filter T ⊆ Bfin ∪ (Icc 1 H).filter S := by
      intro a ha
      rcases mem_filter.mp ha with ⟨haIcc, haSq, h4desc⟩
      by_cases hbad : ∃ P : (E.quadraticTwist (a : ℤ)).Point, (4 : ℕ) • P = 0 ∧ (2 : ℕ) • P ≠ 0
      · exact mem_union_left _ ((Set.Finite.mem_toFinset (h1 E)).mpr ⟨haSq, hbad⟩)
      · push_neg at hbad
        refine mem_union_right _ (mem_filter.mpr ⟨haIcc, haSq, ?_⟩)
        exact (Nat.mul_le_mul_right _ h4desc).trans (h2 E a haSq hbad)
    have hcard : ((Icc 1 H).filter T).card ≤ Bfin.card + ((Icc 1 H).filter S).card :=
      (card_le_card hsub).trans (card_union_le _ _)
    exact_mod_cast hcard

end OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R2_H1_R1
