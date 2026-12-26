import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R2_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Cohomological 2^infinity-Selmer descent reduction for positive squarefree twists
with weak Mordell-Weil quotient size at least 4 * |E(Q)[2]|.
For each squarefree positive twist W = E.quadraticTwist a, we form the m-torsion Galois
representations W[m] and the 2-divisible 2-Selmer subgroup
divSel2(W) = intersection over k of 2^k * Sel_{2^(k+1)}(W).
We reduce R1.H1.R2.H1.R1.H3 to three canonical arithmetic components:
  H1: Twist invariance of the rational 2-torsion cardinality |E^a(Q)[2]| = |E(Q)[2]|.
  H2: Kummer descent cardinality bound |E^a(Q) / 2 E^a(Q)| <= |divSel2(E^a)|.
  H3: Smith (2025) Theorem 1.1 density-zero bound for positive squarefree twists with
      4 * |E^a(Q)[2]| <= |divSel2(E^a)|. -/

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R2_H1_R1_H3_R1

open EllipticCurveRank Finset Filter WeierstrassCurve CategoryTheory ContinuousCohomology TopRep
open scoped Topology Classical

/-- Twist invariance of rational 2-torsion cardinality under nonzero quadratic twists. -/
def H1 : Prop :=
  ∀ (E : RatEllipticCurve) (a : ℤ), a ≠ 0 →
    Nat.card (nsmulAddMonoidHom (α := (E.quadraticTwist a).Point) 2).ker =
      Nat.card (nsmulAddMonoidHom (α := E.toWeierstrass.Point) 2).ker

/-- Kummer descent cardinality bound from `E^a(Q) / 2 E^a(Q)` into `divSel2(E^a)`. -/
def H2 : Prop :=
  ∀ (E : RatEllipticCurve) (a : ℕ), Squarefree a →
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
  let mul2 (k : ℕ) : res idG (rep (2 ^ (k + 1))) ⟶ rep 2 :=
    ofHom ⟨⟨(AddMonoidHom.mk ⟨fun P ↦ ⟨(2 ^ k : ℕ) • P.1,
      (by change 2 • ((2 ^ k : ℕ) • P.1) = 0; rw [← mul_nsmul, ← pow_succ]; exact P.2)⟩,
      Subtype.ext (smul_zero _)⟩ (fun _ _ ↦ Subtype.ext (smul_add _ _ _)) :
      K (2 ^ (k + 1)) →+ K 2).toIntLinearMap, continuous_of_discreteTopology⟩,
      fun σ ↦ by ext P; exact (map_nsmul (ρ σ) (2 ^ k) P.1).symm⟩
  let divSel2 := ⨅ k : ℕ, (W.tateShafarevich.comap
    (map idG (incl (2 ^ (k + 1))) 1).hom.toAddMonoidHom).map (map idG (mul2 k) 1).hom.toAddMonoidHom
  Nat.card (W.Point ⧸ (nsmulAddMonoidHom (α := W.Point) 2).range) ≤ Nat.card divSel2

/-- Smith (2025) Theorem 1.1: positive squarefree twists with `2^infinity`-Selmer corank at least 2
have natural density zero. -/
def H3 : Prop :=
  ∀ E : RatEllipticCurve, Tendsto (fun H : ℕ ↦ (((Icc 1 H).filter (fun a : ℕ ↦ Squarefree a ∧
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
  let mul2 (k : ℕ) : res idG (rep (2 ^ (k + 1))) ⟶ rep 2 :=
    ofHom ⟨⟨(AddMonoidHom.mk ⟨fun P ↦ ⟨(2 ^ k : ℕ) • P.1,
      (by change 2 • ((2 ^ k : ℕ) • P.1) = 0; rw [← mul_nsmul, ← pow_succ]; exact P.2)⟩,
      Subtype.ext (smul_zero _)⟩ (fun _ _ ↦ Subtype.ext (smul_add _ _ _)) :
      K (2 ^ (k + 1)) →+ K 2).toIntLinearMap, continuous_of_discreteTopology⟩,
      fun σ ↦ by ext P; exact (map_nsmul (ρ σ) (2 ^ k) P.1).symm⟩
  let divSel2 := ⨅ k : ℕ, (W.tateShafarevich.comap
    (map idG (incl (2 ^ (k + 1))) 1).hom.toAddMonoidHom).map (map idG (mul2 k) 1).hom.toAddMonoidHom
  4 * Nat.card (nsmulAddMonoidHom (α := W.Point) 2).ker ≤ Nat.card divSel2)).card : ℝ) / (H : ℝ))
    atTop (𝓝 0)

theorem main : H1 → H2 → H3 →
    OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R2_H1_R1.H3 := by
  intro h1 h2 h3 E
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h3 E) ?_ ?_
  · exact Eventually.of_forall fun H ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · refine Eventually.of_forall fun H ↦ ?_
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg H)
    refine Nat.cast_le.mpr (card_le_card fun a ha ↦ ?_)
    rcases mem_filter.mp ha with ⟨haIcc, haSq, hle⟩
    refine mem_filter.mpr ⟨haIcc, haSq, ?_⟩
    have haNe : (a : ℤ) ≠ 0 := by exact_mod_cast haSq.ne_zero
    exact le_trans (by rw [h1 E (a : ℤ) haNe]; exact hle) (h2 E a haSq)

end OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R2_H1_R1_H3_R1
