import FormalConjectures.Wikipedia.EllipticCurveRank
import Mathlib

-- Credit: @bigdegenenergy

/-! Cohomological 2^infinity-Selmer descent reduction of Goldfeld's conjecture for rank >= 2.
For each quadratic twist W = E.quadraticTwist d, we form the m-torsion Galois representations
W[m], the m-Selmer groups Sel_m(W) as the preimage of W.tateShafarevich in H^1(G_Q, W[m]),
and the 2-divisible 2-Selmer subgroup divSel2(W) = intersection over k of 2^k * Sel_{2^(k+1)}(W).
The target reduces to four canonical components:
  H1: algebraic rank-to-2-quotient lower bound plus 2-torsion twist invariance;
  H2: Mordell-Weil finite generation for quadratic twists;
  H3: Kummer injection of E^d(Q)/2E^d(Q) into divSel2(E^d);
  H4: Smith (2025) Theorem 1.1 density-zero bound for divSel2(E^d). -/

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R3

open EllipticCurveRank Filter WeierstrassCurve CategoryTheory ContinuousCohomology TopRep
open scoped Topology Classical

/-- Algebraic rank-to-2-quotient lower bound together with invariance of rational 2-torsion under
quadratic twists. -/
def H1 : Prop :=
  ∀ (E : RatEllipticCurve) (d : ℤ), d ≠ 0 →
    Module.Finite ℤ (E.quadraticTwist d).Point →
    2 ^ E.twistRank d * Nat.card {P : E.toWeierstrass.Point // (2 : ℕ) • P = 0} ≤
      Nat.card ((E.quadraticTwist d).Point ⧸
        (nsmulAddMonoidHom (α := (E.quadraticTwist d).Point) 2).range)

/-- The Mordell-Weil theorem for quadratic twists of rational elliptic curves. -/
def H2 : Prop :=
  ∀ (E : RatEllipticCurve) (d : ℤ), d ≠ 0 → Module.Finite ℤ (E.quadraticTwist d).Point

/-- The Kummer map injects `E^d(ℚ) / 2 E^d(ℚ)` into the `2`-divisible `2`-Selmer group
of `E^d`. -/
def H3 : Prop :=
  ∀ (E : RatEllipticCurve) (d : ℤ), d ≠ 0 →
  let W := E.quadraticTwist d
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

/-- Smith (2025) Theorem 1.1: quadratic twists with `2^∞`-Selmer corank at least `2` have natural
density `0`. -/
def H4 : Prop :=
  ∀ E : RatEllipticCurve, atTop.Tendsto (fun H ↦ ({d ∈ RatEllipticCurve.twistIndexLE H |
  let W := E.quadraticTwist d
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
  4 * Nat.card {P : E.toWeierstrass.Point // (2 : ℕ) • P = 0} ≤ Nat.card divSel2}.ncard /
  (RatEllipticCurve.twistIndexLE H).ncard : ℝ)) (𝓝 0)

theorem main : H1 → H2 → H3 → H4 →
    type_of% @EllipticCurveRank.RatEllipticCurve.goldfeld_conjecture.variants.two_le := by
  intro h1 h2 h3 h4 E r hr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h4 E) ?_ ?_
  · exact Eventually.of_forall fun H ↦ by positivity
  · refine Eventually.of_forall fun H ↦ ?_
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have hfin : (RatEllipticCurve.twistIndexLE H).Finite :=
      (Set.finite_Icc (-(H : ℤ)) H).subset fun _ hd ↦ abs_le.mp hd.2
    refine Nat.cast_le.mpr (Set.ncard_le_ncard ?_ (hfin.subset fun _ h ↦ h.1))
    intro d ⟨hd, hdr⟩
    refine ⟨hd, ?_⟩
    have hpow : 4 ≤ 2 ^ E.twistRank d := by
      rw [hdr]
      exact (show 4 = 2 ^ 2 by norm_num).le.trans (Nat.pow_le_pow_right (by norm_num) hr)
    exact le_trans (Nat.mul_le_mul_right _ hpow)
      (le_trans (h1 E d hd.1 (h2 E d hd.1)) (h3 E d hd.1))

end OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R3
