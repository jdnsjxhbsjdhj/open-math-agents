import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @drdedge
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_WeierstrassCurve_Affine_Point_finite_and_ncard_torsion_le_of_isNode.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_WeierstrassCurve_exists_addEquiv_point_variableChange.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_WeierstrassCurve_exists_torsion_not_inZeroComponentAt_of_ne_residueChar.lean
-- Source: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/AlgebraicGeometry/EllipticCurve/VariableChange.lean#L137-L144
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/244c5f674fb8dd409f90f8647a5e5e488ba245c3/reductions/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H2.R1.H3.R1.lean#L29-L97

/-!
# One smooth point of order five or seven

Choose an integral nodal model and split the abscissa and ordinate
polynomials over a number field. A simple residue root and a nonvertical
tangent give uniqueness of both lifts in their residue classes. Thus
inertia fixes the resulting torsion point.
-/

namespace MultiplicativeTorsion

open Complex Real UpperHalfPlane CongruenceSubgroup IsDedekindDomain NumberField
open WeierstrassCurve Matrix.SpecialLinearGroup IsDiscreteValuationRing Ideal
open scoped Classical WithZero
open Polynomial

/-- A rational change of variables to a nodal integral equation. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve ℚ), E.Δ ≠ 0 → ∀ v : HeightOneSpectrum (𝓞 ℚ),
    let R := v.adicCompletionIntegers ℚ
    let p := Nat.card (IsLocalRing.ResidueField R)
    ((E.baseChange (v.adicCompletion ℚ)).minimal R).HasMultiplicativeReduction R →
    ∃ (W : WeierstrassCurve ℤ) (C : VariableChange ℚ),
      C • W.baseChange ℚ = E ∧ W.Δ ≠ 0 ∧ (p : ℤ) ∣ W.Δ ∧ ¬ (p : ℤ) ∣ W.c₄

/-- Simultaneous splitting and lifting of two simple roots. -/
def H2 : Prop :=
  ∀ (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → ∀ (p : ℕ) [Fact p.Prime] (f : Polynomial ℤ),
    ¬ (p : ℤ) ∣ f.leadingCoeff →
    (∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p],
      ∃ x : k, (f.map (Int.castRingHom k)).eval x = 0 ∧
        (f.map (Int.castRingHom k)).derivative.eval x ≠ 0 ∧
        (W.map (Int.castRingHom k)).Ψ₂Sq.eval x ≠ 0) →
    ∃ (D : Type) (_ : Field D) (_ : NumberField D),
    ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Algebra D L],
    ∃ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver (Ideal.span {(p : ℤ)}))
      (x y : L), ((W.baseChange ℚ).baseChange L).toAffine.Nonsingular x y ∧
      (f.map (Int.castRingHom L)).eval x = 0 ∧
      ∀ σ ∈ Q.inertia (L ≃ₐ[ℚ] L), σ x = x ∧ σ y = y

/-- A simple root of the division polynomial on the smooth locus of a node. -/
def H3 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime],
    (p : ℤ) ∣ W.Δ → ¬ (p : ℤ) ∣ W.c₄ → ∀ l : ℕ, l = 5 ∨ l = 7 → p ≠ l →
    let d := W.Ψ₂Sq
    let u := W.Ψ₃
    let t : Polynomial ℤ := 6 * X ^ 2 + C W.b₂ * X + C W.b₄
    let a := d ^ 2 - t * u
    let f := if l = 5 then a * d ^ 2 + u ^ 3 else
      u ^ 6 + u ^ 3 * d ^ 2 * a - d ^ 2 * a ^ 3
    (¬ (p : ℤ) ∣ f.leadingCoeff) ∧
    (∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p],
      ∃ x : k, (f.map (Int.castRingHom k)).eval x = 0 ∧
        (f.map (Int.castRingHom k)).derivative.eval x ≠ 0 ∧
        (W.map (Int.castRingHom k)).Ψ₂Sq.eval x ≠ 0)

/-- The point has the indicated order, preserved under rational changes. -/
def H4 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → ∀ l : ℕ, l = 5 ∨ l = 7 →
    let d := W.Ψ₂Sq
    let u := W.Ψ₃
    let t : Polynomial ℤ := 6 * X ^ 2 + C W.b₂ * X + C W.b₄
    let a := d ^ 2 - t * u
    let f := if l = 5 then a * d ^ 2 + u ^ 3 else
      u ^ 6 + u ^ 3 * d ^ 2 * a - d ^ 2 * a ^ 3
    ∀ (C : VariableChange ℚ) (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    [DecidableEq L] (Q : Ideal (𝓞 L))
    (x y : L), ((W.baseChange ℚ).baseChange L).toAffine.Nonsingular x y →
    (f.map (Int.castRingHom L)).eval x = 0 →
    (∀ σ ∈ Q.inertia (L ≃ₐ[ℚ] L), σ x = x ∧ σ y = y) →
    let E := C • W.baseChange ℚ
    ∃ P : (E.baseChange L).toAffine.Point, P ≠ 0 ∧ l • P = 0 ∧
      ∀ σ ∈ Q.inertia (L ≃ₐ[ℚ] L), Affine.Point.map (W' := E.toAffine) σ.toAlgHom P = P

set_option maxHeartbeats 1000000 in
theorem combine : H1 → H2 → H3 → H4 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
  intro model lift simple order E hd v R p hm l _ hl hne
  haveI fact : Fact p.Prime := by
    let q : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v
    letI : Fact (q : ℕ).Prime := ⟨q.2⟩
    let e₁ : R ≃+* ℤ_[q] :=
      (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
    let e : IsLocalRing.ResidueField R ≃+* ZMod q :=
      (IsLocalRing.ResidueField.mapEquiv e₁).trans PadicInt.residueField
    unfold p
    rw [Nat.card_congr e.toEquiv, Nat.card_zmod]
    exact ⟨q.2⟩
  obtain ⟨W,U,hU,hn,hp,hc⟩ := model E hd v hm
  obtain ⟨hlead,hroot⟩ := simple W p hp hc l hl hne
  obtain ⟨D,fD,nD,existsXY⟩ := lift W hn p _ hlead hroot
  refine ⟨D,fD,nD,?_⟩
  intro L _ _ _ _ _
  obtain ⟨Q,hQ,hv,x,y,hxy,hf,hin⟩ := existsXY L
  refine ⟨Q,hQ,hv,?_⟩
  rw [← hU]
  exact order W hn l hl U L Q x y hxy hf hin

end MultiplicativeTorsion

namespace MultiplicativeTorsion.Nodalapprox

-- Polynomial change of variables adapted from Mathlib, copyright 2024 Jz Pan, Apache-2.0.

/-!
# An integral equation at a multiplicative prime

Use the inverse scale as the first coordinate of a change of variables.
The transformed coefficients are then polynomial in four parameters.
A rational approximation preserves integrality and the value of the scale.
Clearing the remaining denominators by a local unit preserves both
the valuation of the discriminant and that of the fourth invariant.
-/

namespace NodalModel

open WeierstrassCurve IsDedekindDomain IsDiscreteValuationRing NumberField Filter
open scoped Classical WithZero Topology

private lemma residueField_card_eq_prime (v : HeightOneSpectrum (RingOfIntegers ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      (Rat.HeightOneSpectrum.primesEquiv v : ℕ) := by
  let p : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v
  let : Fact (p : ℕ).Prime := ⟨p.2⟩
  let e₁ : v.adicCompletionIntegers ℚ ≃+* ℤ_[p] :=
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  let e : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ) ≃+* ZMod p :=
    (IsLocalRing.ResidueField.mapEquiv e₁).trans PadicInt.residueField
  rw [Nat.card_congr e.toEquiv, Nat.card_zmod]

private lemma prime_mem (v : HeightOneSpectrum (𝓞 ℚ)) (z : ℤ) :
    ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ z ↔
      (z : v.adicCompletionIntegers ℚ) ∈ (maximalIdeal (v.adicCompletionIntegers ℚ)).asIdeal := by
  let R := v.adicCompletionIntegers ℚ
  let q : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v
  let : Fact (q : ℕ).Prime := ⟨q.2⟩
  let e₁ : R ≃+* ℤ_[q] :=
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  let e : IsLocalRing.ResidueField R ≃+* ZMod q :=
    (IsLocalRing.ResidueField.mapEquiv e₁).trans PadicInt.residueField
  change ((q : ℕ) : ℤ) ∣ z ↔ (z : R) ∈ IsLocalRing.maximalIdeal R
  rw [← IsLocalRing.residue_eq_zero_iff, ← ZMod.intCast_zmod_eq_zero_iff_dvd z q]
  constructor
  · intro hz
    apply e.injective
    simpa using hz
  · intro hz
    have he : e (IsLocalRing.residue R (z : R)) = 0 := by rw [hz, map_zero]
    simpa using he

private lemma rat_bound {R : Type} [CommRing R] [IsDedekindDomain R]
    (K : Type) [Field K] [Algebra R K] [IsFractionRing R K] [Algebra ℚ K]
    (v : HeightOneSpectrum R) (x : ℚ) :
    v.valuation K (algebraMap ℚ K x) ≤ 1 ↔ (x.den : R) ∉ v.asIdeal := by
  have hd : (x.den : R) ≠ 0 := by
    intro h
    have hh := congrArg (algebraMap R K) h
    rw [map_natCast, map_zero] at hh
    haveI : CharZero K := algebraRat.charZero K
    exact (Nat.cast_ne_zero.mpr x.den_ne_zero) hh
  have hc : IsCoprime (x.den : R) (x.num : R) := by
    simpa only [Int.cast_natCast] using (x.isCoprime_num_den.symm.intCast (R := R))
  have hx : algebraMap ℚ K x =
      algebraMap R K (x.num : R) / algebraMap R K (x.den : R) := by
    simpa only [map_div₀, map_intCast, map_natCast] using
      congrArg (algebraMap ℚ K) x.num_div_den.symm
  rw [hx]
  exact v.valuation_div_le_one_iff K (x.num : R) hd
    (Ideal.IsPrime.notMem_of_isCoprime_of_mem hc)

private def bounded {K : Type} [Field K] (u : Valuation K ℤᵐ⁰) (A : WeierstrassCurve K) : Prop :=
  u A.a₁ ≤ 1 ∧ u A.a₂ ≤ 1 ∧ u A.a₃ ≤ 1 ∧ u A.a₄ ≤ 1 ∧ u A.a₆ ≤ 1

private abbrev Params (K : Type) := K × K × K × K

private def changed {K : Type} [Field K] (A : WeierstrassCurve K) (z : Params K) :
    WeierstrassCurve K :=
  let d := z.1
  let r := z.2.1
  let s := z.2.2.1
  let t := z.2.2.2
  ⟨d * (A.a₁ + 2 * s),
   d ^ 2 * (A.a₂ - s * A.a₁ + 3 * r - s ^ 2),
   d ^ 3 * (A.a₃ + r * A.a₁ + 2 * t),
   d ^ 4 * (A.a₄ - s * A.a₃ + 2 * r * A.a₂ - (t + r * s) * A.a₁ + 3 * r ^ 2 - 2 * s * t),
   d ^ 6 * (A.a₆ + r * A.a₄ + r ^ 2 * A.a₂ + r ^ 3 - t * A.a₃ - t ^ 2 - r * t * A.a₁)⟩

private lemma changed_eq {K : Type} [Field K] (A : WeierstrassCurve K) (C : VariableChange K) :
    changed A (((C.u⁻¹ : Kˣ) : K), C.r, C.s, C.t) = C • A := rfl

set_option maxHeartbeats 600000 in
private lemma approximate {K : Type} [Field K] [Valued K ℤᵐ⁰]
    (ι : ℚ →+* K) (hd : DenseRange ι) (u : Valuation K ℤᵐ⁰)
    (hu : (Valued.v : Valuation K ℤᵐ⁰).IsEquiv u)
    (A : WeierstrassCurve K) (C : VariableChange K) (hi : bounded u (C • A)) :
    ∃ B : VariableChange ℚ,
      u (((B.map ι).u⁻¹ : Kˣ) : K) = u ((C.u⁻¹ : Kˣ) : K) ∧ bounded u (B.map ι • A) := by
  let z₀ : Params K := (((C.u⁻¹ : Kˣ) : K), C.r, C.s, C.t)
  have keep (f : Params K → K) (hf : Continuous f) (h : u (f z₀) ≤ 1) :
      ∀ᶠ z in 𝓝 z₀, u (f z) ≤ 1 := by
    have h' : Valued.v (f z₀) ≤ 1 := hu.le_one_iff_le_one.mpr h
    have ho : IsOpen {x : K | Valued.v x ≤ 1} := Valued.isOpen_integer K
    have hs : {x : K | Valued.v x ≤ 1} ∈ 𝓝 (f z₀) := ho.mem_nhds h'
    have ht : ∀ᶠ z in 𝓝 z₀, Valued.v (f z) ≤ 1 := (hf.tendsto z₀).eventually_mem hs
    exact ht.mono fun _ hz => hu.le_one_iff_le_one.mp hz
  have hn : Valued.v z₀.1 ≠ 0 :=
    (Valued.v : Valuation K ℤᵐ⁰).ne_zero_iff.mpr C.u⁻¹.ne_zero
  have h₀ : ∀ᶠ z in 𝓝 z₀, Valued.v z.1 = Valued.v z₀.1 :=
    (continuous_fst.tendsto z₀).eventually_mem (Valued.locally_const hn)
  rw [← changed_eq] at hi
  change bounded u (changed A z₀) at hi
  obtain ⟨a₁, a₂, a₃, a₄, a₆⟩ := hi
  have h₁ := keep (fun z => (changed A z).a₁) (by dsimp only [changed]; fun_prop) a₁
  have h₂ := keep (fun z => (changed A z).a₂) (by dsimp only [changed]; fun_prop) a₂
  have h₃ := keep (fun z => (changed A z).a₃) (by dsimp only [changed]; fun_prop) a₃
  have h₄ := keep (fun z => (changed A z).a₄) (by dsimp only [changed]; fun_prop) a₄
  have h₆ := keep (fun z => (changed A z).a₆) (by dsimp only [changed]; fun_prop) a₆
  have hit : {z : Params K | Valued.v z.1 = Valued.v z₀.1 ∧ bounded u (changed A z)} ∈ 𝓝 z₀ :=
    h₀.and (h₁.and (h₂.and (h₃.and (h₄.and h₆))))
  have hd₄ := hd.prodMap (hd.prodMap (hd.prodMap hd))
  obtain ⟨⟨d, r, s, t⟩, hs⟩ := hd₄.mem_nhds hit
  change Valued.v (ι d) = Valued.v z₀.1 ∧ bounded u (changed A (ι d, ι r, ι s, ι t)) at hs
  have hd₀ : d ≠ 0 := by
    intro e
    apply hn
    rw [← hs.1, e, map_zero, map_zero]
  let B : VariableChange ℚ := ⟨(Units.mk0 d hd₀)⁻¹, r, s, t⟩
  have he : (((B.map ι).u⁻¹ : Kˣ) : K) = ι d := rfl
  refine ⟨B, ?_, ?_⟩
  · rw [he]
    exact hu.eq_iff.mp hs.1
  · rw [← changed_eq, he]
    exact hs.2

private lemma scaled_coeff (x : ℚ) (d n : ℕ) (hn : n ≠ 0) (h : x.den ∣ d) :
    ∃ z : ℤ, algebraMap ℤ ℚ z = (d : ℚ) ^ n * x := by
  obtain ⟨k, hk⟩ := h.trans (dvd_pow_self d hn)
  refine ⟨(k : ℤ) * x.num, ?_⟩
  change (((k : ℤ) * x.num : ℤ) : ℚ) = _
  rw [Int.cast_mul, Int.cast_natCast, ← Nat.cast_pow, hk, Nat.cast_mul, ← x.den_mul_eq_num]
  ring

private lemma clear_denominators {R : Type} [CommRing R] [IsDedekindDomain R]
    (K : Type) [Field K] [Algebra R K] [IsFractionRing R K] [Algebra ℚ K]
    (w : HeightOneSpectrum R) (X : WeierstrassCurve ℚ)
    (hx : bounded (w.valuation K) (X.baseChange K)) :
    ∃ T : VariableChange ℚ, w.valuation K (algebraMap ℚ K ((T.u⁻¹ : ℚˣ) : ℚ)) = 1 ∧
      (T • X).IsIntegral ℤ := by
  have den (x : ℚ) (h : w.valuation K (algebraMap ℚ K x) ≤ 1) :
      w.valuation K (algebraMap ℚ K (x.den : ℚ)) = 1 := by
    have h' := (w.valuation_eq_one_iff_notMem (K := K)).mpr ((rat_bound K w x).mp h)
    simpa only [map_natCast] using h'
  obtain ⟨a₁, a₂, a₃, a₄, a₆⟩ := hx
  let d := X.a₁.den * X.a₂.den * X.a₃.den * X.a₄.den * X.a₆.den
  have hd : w.valuation K (algebraMap ℚ K (d : ℚ)) = 1 := by
    simp only [d, Nat.cast_mul, map_mul, den X.a₁ a₁, den X.a₂ a₂, den X.a₃ a₃,
      den X.a₄ a₄, den X.a₆ a₆, one_mul]
  have hn : (d : ℚ) ≠ 0 := by
    intro e
    rw [e, map_zero, map_zero] at hd
    exact zero_ne_one hd
  let T : VariableChange ℚ := ⟨(Units.mk0 (d : ℚ) hn)⁻¹, 0, 0, 0⟩
  have ht : ((T.u⁻¹ : ℚˣ) : ℚ) = d := rfl
  have h₁ : X.a₁.den ∣ d :=
    (((dvd_mul_right X.a₁.den X.a₂.den).mul_right X.a₃.den).mul_right X.a₄.den).mul_right X.a₆.den
  have h₂ : X.a₂.den ∣ d :=
    (((dvd_mul_left X.a₂.den X.a₁.den).mul_right X.a₃.den).mul_right X.a₄.den).mul_right X.a₆.den
  have h₃ : X.a₃.den ∣ d :=
    ((dvd_mul_left X.a₃.den (X.a₁.den * X.a₂.den)).mul_right X.a₄.den).mul_right X.a₆.den
  have h₄ : X.a₄.den ∣ d :=
    (dvd_mul_left X.a₄.den (X.a₁.den * X.a₂.den * X.a₃.den)).mul_right X.a₆.den
  have h₆ : X.a₆.den ∣ d := dvd_mul_left _ _
  refine ⟨T, hd, ?_⟩
  apply isIntegral_of_exists_lift ℤ
  all_goals
    simp only [variableChange_def, ht, show T.r = 0 from rfl, show T.s = 0 from rfl,
      show T.t = 0 from rfl, mul_zero, zero_mul, add_zero, sub_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  · simpa only [pow_one] using scaled_coeff X.a₁ d 1 one_ne_zero h₁
  · exact scaled_coeff X.a₂ d 2 (by decide) h₂
  · exact scaled_coeff X.a₃ d 3 (by decide) h₃
  · exact scaled_coeff X.a₄ d 4 (by decide) h₄
  · exact scaled_coeff X.a₆ d 6 (by decide) h₆

private lemma integral_change {R : Type} [CommRing R] [IsDedekindDomain R]
    (K : Type) [Field K] [Algebra R K] [IsFractionRing R K] [Algebra ℚ K] [Valued K ℤᵐ⁰]
    (w : HeightOneSpectrum R) (hd : DenseRange (algebraMap ℚ K))
    (hu : (Valued.v : Valuation K ℤᵐ⁰).IsEquiv (w.valuation K))
    (E : WeierstrassCurve ℚ) (C : VariableChange K) (hc : (C • E.baseChange K).IsIntegral R) :
    ∃ (W : WeierstrassCurve ℤ) (S : VariableChange ℚ), S • E = W.baseChange ℚ ∧
      w.valuation K (((S.map (algebraMap ℚ K)).u⁻¹ : Kˣ) : K) =
        w.valuation K ((C.u⁻¹ : Kˣ) : K) := by
  have hi : bounded (w.valuation K) (C • E.baseChange K) := by
    obtain ⟨A, hA⟩ := hc.integral
    rw [hA]
    exact ⟨w.valuation_le_one A.a₁, w.valuation_le_one A.a₂, w.valuation_le_one A.a₃,
      w.valuation_le_one A.a₄, w.valuation_le_one A.a₆⟩
  obtain ⟨B, hB, hb⟩ := approximate (algebraMap ℚ K) hd (w.valuation K) hu (E.baseChange K) C hi
  have hb' : bounded (w.valuation K) ((B • E).baseChange K) := by
    rw [WeierstrassCurve.baseChange, ← map_variableChange]
    exact hb
  obtain ⟨T, ht, hT⟩ := clear_denominators K w (B • E) hb'
  obtain ⟨W, hW⟩ := hT.integral
  refine ⟨W, T * B, ?_, ?_⟩
  · rw [mul_smul, hW]
  · change w.valuation K (algebraMap ℚ K (((T.u * B.u)⁻¹ : ℚˣ) : ℚ)) = _
    rw [mul_inv_rev, Units.val_mul, map_mul, map_mul, ht, mul_one]
    exact hB

set_option maxHeartbeats 800000 in
theorem exists_model (E : WeierstrassCurve ℚ) (he : E.Δ ≠ 0) (v : HeightOneSpectrum (𝓞 ℚ)) :
    let R := v.adicCompletionIntegers ℚ
    let p := Nat.card (IsLocalRing.ResidueField R)
    ((E.baseChange (v.adicCompletion ℚ)).minimal R).HasMultiplicativeReduction R →
      ∃ (W : WeierstrassCurve ℤ) (C : VariableChange ℚ), C • W.baseChange ℚ = E ∧
        W.Δ ≠ 0 ∧ (p : ℤ) ∣ W.Δ ∧ ¬ (p : ℤ) ∣ W.c₄ := by
  intro R p hm
  let K := v.adicCompletion ℚ
  let C := ((E.baseChange K).exists_isMinimal R).choose
  have hc : (C • E.baseChange K).IsIntegral R := by
    change ((E.baseChange K).minimal R).IsIntegral R
    infer_instance
  have hu : (Valued.v : Valuation K ℤᵐ⁰).IsEquiv ((maximalIdeal R).valuation K) := by
    rw [Valuation.isEquiv_iff_val_le_one]
    intro x
    constructor
    · intro h
      exact (maximalIdeal R).valuation_le_one (⟨x, h⟩ : R)
    · intro h
      obtain ⟨r, rfl⟩ := exists_lift_of_le_one h
      exact r.2
  obtain ⟨W, B, hW, hB⟩ :=
    integral_change K (maximalIdeal R) (v.denseRange_algebraMap ℚ) hu E C hc
  have hmodel : (W.baseChange ℚ).baseChange K = B.map (algebraMap ℚ K) • E.baseChange K := by
    rw [← hW]
    exact (map_variableChange E B (algebraMap ℚ K)).symm
  have hmem (z : ℤ) : (p : ℤ) ∣ z ↔ (z : R) ∈ (maximalIdeal R).asIdeal := by
    have hp : p = (Rat.HeightOneSpectrum.primesEquiv v : ℕ) := residueField_card_eq_prime v
    rw [hp]
    exact prime_mem v z
  refine ⟨W, B⁻¹, ?_, ?_, ?_, ?_⟩
  · rw [← hW, inv_smul_smul]
  · have hn : (W.baseChange ℚ).Δ ≠ 0 := by
      rw [← hW, variableChange_Δ]
      exact mul_ne_zero (pow_ne_zero 12 B.u⁻¹.ne_zero) he
    intro hz
    exact hn (by simp [WeierstrassCurve.baseChange, hz])
  · apply (hmem W.Δ).mpr
    apply ((maximalIdeal R).valuation_lt_one_iff_mem (K := K) _).mp
    have eq : algebraMap R K (W.Δ : R) = ((W.baseChange ℚ).baseChange K).Δ := by
      simp [WeierstrassCurve.baseChange]
    change (maximalIdeal R).valuation K (algebraMap R K (W.Δ : R)) < 1
    erw [eq, hmodel, variableChange_Δ, map_mul, map_pow, hB]
    have h : (maximalIdeal R).valuation K (C • E.baseChange K).Δ < 1 := hm.badReduction
    rwa [variableChange_Δ, map_mul, map_pow] at h
  · apply (hmem W.c₄).not.mpr
    apply ((maximalIdeal R).valuation_eq_one_iff_notMem (K := K)).mp
    have eq : algebraMap R K (W.c₄ : R) = ((W.baseChange ℚ).baseChange K).c₄ := by
      simp [WeierstrassCurve.baseChange]
    erw [eq, hmodel, variableChange_c₄, map_mul, map_pow, hB]
    have h : (maximalIdeal R).valuation K (C • E.baseChange K).c₄ = 1 := hm.multiplicativeReduction
    rwa [variableChange_c₄, map_mul, map_pow] at h

end NodalModel

theorem prove : MultiplicativeTorsion.H1 := NodalModel.exists_model

end MultiplicativeTorsion.Nodalapprox

namespace MultiplicativeTorsion.Liftcoordinate

namespace AllSplit

open Polynomial

private lemma split_ext (F : Type) [Field F] [NumberField F] (g : Polynomial F) :
    ∃ (D : Type) (_ : Field D) (_ : NumberField D) (i : F →+* D), (g.map i).Splits := by
  exact ⟨g.SplittingField, inferInstance, NumberField.of_module_finite F g.SplittingField,
    algebraMap F g.SplittingField, Polynomial.SplittingField.splits g⟩

set_option maxHeartbeats 650000 in
/-- First split the polynomial of abscissae, then split the product of
the Weierstrass equations in the second coordinate above its roots. -/
theorem exists_field (W : WeierstrassCurve ℤ) (f : Polynomial ℤ) (hf : f ≠ 0) :
    ∃ (D : Type) (_ : Field D) (_ : NumberField D),
      ∀ (L : Type) [Field L] [NumberField L] [Algebra D L],
        (f.map (Int.castRingHom L)).Splits ∧
        ∀ x : L, (f.map (Int.castRingHom L)).eval x = 0 →
          (X ^ 2 + C ((W.a₁ : L) * x + (W.a₃ : L)) * X -
            C (x ^ 3 + (W.a₂ : L) * x ^ 2 + (W.a₄ : L) * x + (W.a₆ : L)) : Polynomial L).Splits := by
  classical
  let g := f.map (Int.castRingHom ℚ)
  obtain ⟨F,fF,nF,j,hs⟩ := split_ext ℚ g
  let h := g.map j
  change h.Splits at hs
  have hg : g ≠ 0 :=
    (Polynomial.map_ne_zero_iff (f := Int.castRingHom ℚ) Int.cast_injective).mpr hf
  have hn : h ≠ 0 := Polynomial.map_ne_zero hg
  let Q (u : F) : Polynomial F := X ^ 2 + C ((W.a₁ : F) * u + (W.a₃ : F)) * X -
    C (u ^ 3 + (W.a₂ : F) * u ^ 2 + (W.a₄ : F) * u + (W.a₆ : F))
  have hQ (u : F) : Q u ≠ 0 := by
    have hd : (Q u).natDegree = 2 := by unfold Q; compute_degree!
    intro he
    rw [he, natDegree_zero] at hd
    norm_num at hd
  let S := h.roots.toFinset
  let P := ∏ u ∈ S, Q u
  have hp : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun u _ => hQ u
  obtain ⟨D,fD,nD,k,hk⟩ := split_ext F P
  refine ⟨D, fD, nD, ?_⟩
  intro L _ _ _
  let i : F →+* L := (algebraMap D L).comp k
  have hi : h.map i = f.map (Int.castRingHom L) := by
    unfold h g
    rw [Polynomial.map_map, Polynomial.map_map]
    exact congrArg (fun j : ℤ →+* L => f.map j) (Subsingleton.elim _ _)
  have hP : (P.map i).Splits := by
    have e := hk.map (algebraMap D L)
    rw [Polynomial.map_map] at e
    exact e
  rw [← hi]
  refine ⟨hs.map i, ?_⟩
  intro x hx
  have hm : x ∈ (h.map i).roots := (Polynomial.mem_roots (Polynomial.map_ne_zero hn)).mpr hx
  rw [hs.roots_map] at hm
  obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp hm
  have hu' : u ∈ S := Multiset.mem_toFinset.mpr hu
  have hd : (Q u).map i ∣ P.map i := Polynomial.map_dvd i (Finset.dvd_prod_of_mem Q hu')
  simpa [Q] using hP.of_dvd (Polynomial.map_ne_zero hp) hd

end AllSplit

namespace RootFixed

open NumberField IsDedekindDomain Polynomial

/-- Two distinct lifts would contribute two linear factors with the same reduction. -/
private lemma unique_lift {R k : Type} [CommRing R] [IsDomain R] [Field k]
    (φ : R →+* k) {f : R[X]} {x : k} {y z : R}
    (hy : f.eval y = 0) (hz : f.eval z = 0) (hyx : φ y = x) (hzx : φ z = x)
    (hd : (f.map φ).derivative.eval x ≠ 0) : y = z := by
  by_contra h
  obtain ⟨g, he⟩ := dvd_iff_isRoot.mpr (show f.IsRoot z from hz)
  rw [he, eval_mul, eval_sub, eval_X, eval_C] at hy
  have hg := (mul_eq_zero.mp hy).resolve_left (sub_ne_zero.mpr h)
  have hg' : (g.map φ).eval x = 0 := by
    rw [← hyx, eval_map_apply, hg, map_zero]
  apply hd
  rw [he, Polynomial.map_mul, Polynomial.map_sub, map_X, map_C, hzx,
    derivative_mul, derivative_X_sub_C, eval_add, eval_mul, eval_mul, eval_sub,
    eval_X, eval_C, sub_self, hg', zero_mul, mul_zero, add_zero]

/-- Extend the inertia congruence from global integers to fractions with unit denominator. -/
private lemma inertia_lt_one {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (σ : L ≃ₐ[ℚ] L)
    (hσ : σ ∈ w.asIdeal.inertia (L ≃ₐ[ℚ] L)) (z : L)
    (hz : w.valuation L z ≤ 1) (hy : w.valuation L (σ z) ≤ 1) :
    w.valuation L (σ z - z) < 1 := by
  let v := w.valuation L
  let ι := algebraMap (𝓞 L) L
  obtain ⟨a, ⟨d, hd⟩, ha⟩ := w.exists_primeCompl_mul_eq_of_integer z hz
  change z * ι d = ι a at ha
  have hunit : v (ι d) = 1 := (w.valuation_eq_one_iff_notMem (K := L)).mpr hd
  have hc (u : 𝓞 L) : v (σ (ι u) - ι u) < 1 := by
    change v (ι (σ • u) - ι u) < 1
    rw [← map_sub]
    exact (w.valuation_lt_one_iff_mem (K := L) _).mpr (hσ u)
  have hsmall : v (σ z * (σ (ι d) - ι d)) < 1 := by
    rw [v.map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right hy zero_le (hc d)
  have h := v.map_sub_lt (hc a) hsmall
  rw [← ha, map_mul, mul_sub, sub_sub_sub_cancel_left, ← sub_mul, v.map_mul,
    hunit, mul_one] at h
  exact h

theorem lift (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (w : HeightOneSpectrum (𝓞 L)) :
    let R := (w.valuation L).valuationSubring
    let k := AlgebraicClosure (IsLocalRing.ResidueField R)
    let φ : R →+* k := (algebraMap (IsLocalRing.ResidueField R) k).comp (IsLocalRing.residue R)
    ∀ (f : Polynomial R) (x : k), IsUnit f.leadingCoeff → (f.map R.subtype).Splits →
      (f.map φ).eval x = 0 → (f.map φ).derivative.eval x ≠ 0 →
      (∀ σ ∈ w.asIdeal.inertia (L ≃ₐ[ℚ] L), ∀ z : L, (f.map R.subtype).eval z = 0 →
        (f.map R.subtype).eval (σ z) = 0) →
      ∃ z : R, f.eval z = 0 ∧ φ z = x ∧
        ∀ σ ∈ w.asIdeal.inertia (L ≃ₐ[ℚ] L), σ z.val = z.val := by
  intro R k φ f x hu hs hx hd hstable
  have integral (a : L) (ha : (f.map R.subtype).eval a = 0) : a ∈ R := by
    have hae : aeval a f = 0 := (eval_map_algebraMap f a).symm.trans ha
    have hi : IsIntegral R a := by
      refine ⟨_, monic_of_isUnit_leadingCoeff_inv_smul hu, ?_⟩
      change aeval a (hu.unit⁻¹ • f) = 0
      rw [Units.smul_def, map_smul, hae, smul_zero]
    exact (Valuation.integer.integers (w.valuation L)).mem_of_integral hi
  have hsplit : f.Splits := by
    refine Splits.of_splits_map_of_injective R.subtype_injective hs ?_
    intro a ha
    exact ⟨⟨a, integral a (isRoot_of_mem_roots ha)⟩, rfl⟩
  have hn : f.map φ ≠ 0 := by
    intro he
    apply hd
    rw [he, derivative_zero, eval_zero]
  have hm := (mem_roots hn).mpr (show (f.map φ).IsRoot x from hx)
  rw [hsplit.roots_map_of_ne_zero hn] at hm
  obtain ⟨z, hzr, hzx⟩ := Multiset.mem_map.mp hm
  have hz : f.eval z = 0 := isRoot_of_mem_roots hzr
  refine ⟨z, hz, hzx, ?_⟩
  intro σ hσ
  have ha := hstable σ hσ (R.subtype z) (by rw [eval_map_apply, hz, map_zero])
  let y : R := ⟨σ (z : L), integral _ ha⟩
  have hy : f.eval y = 0 := by
    apply R.subtype_injective
    rw [map_zero, ← eval_map_apply]
    exact ha
  have hyx : φ y = x := by
    refine Eq.trans ?_ hzx
    change algebraMap (IsLocalRing.ResidueField R) k (IsLocalRing.residue R y) =
      algebraMap (IsLocalRing.ResidueField R) k (IsLocalRing.residue R z)
    apply congrArg (algebraMap (IsLocalRing.ResidueField R) k)
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
    exact ((w.valuation L).mem_maximalIdeal_iff (a := y - z)).mpr
      (inertia_lt_one w σ hσ z z.property y.property)
  exact congrArg (fun u : R => (u : L)) (unique_lift φ hy hz hyx hzx hd)

end RootFixed

namespace LiftCoordinates

open Polynomial WeierstrassCurve NumberField IsDedekindDomain

noncomputable section

variable {R S : Type} [CommRing R] [CommRing S]

private def ordPoly (W : WeierstrassCurve ℤ) (x : R) : R[X] :=
  X ^ 2 + C ((W.a₁ : R) * x + W.a₃) * X -
    C (x ^ 3 + (W.a₂ : R) * x ^ 2 + (W.a₄ : R) * x + W.a₆)

private lemma ord_map (W : WeierstrassCurve ℤ) (x : R) (j : R →+* S) :
    (ordPoly W x).map j = ordPoly W (j x) := by
  simp [ordPoly]

private lemma base_map (f : Polynomial ℤ) (j : R →+* S) :
    (f.map (Int.castRingHom R)).map j = f.map (Int.castRingHom S) := by
  rw [Polynomial.map_map]
  exact congrArg (fun u : ℤ →+* S => f.map u) (Subsingleton.elim _ _)

private lemma simple_ordinate (W : WeierstrassCurve ℤ) {k : Type} [Field k] [IsAlgClosed k]
    (x : k) (hd : (W.map (Int.castRingHom k)).Ψ₂Sq.eval x ≠ 0) :
    ∃ y : k, (ordPoly W x).eval y = 0 ∧ (ordPoly W x).derivative.eval y ≠ 0 := by
  have he : (ordPoly W x).degree = 2 := by unfold ordPoly; compute_degree!
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root (ordPoly W x) (by rw [he]; norm_num)
  refine ⟨y, hy, ?_⟩
  have e : (W.map (Int.castRingHom k)).Ψ₂Sq.eval x =
      ((ordPoly W x).derivative.eval y) ^ 2 := by
    simp only [IsRoot, ordPoly, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hy
    simp [ordPoly, Ψ₂Sq, b₂, b₄, b₆, derivative_pow]
    linear_combination -4 * hy
  exact fun h => hd (by rw [e, h]; norm_num)

private lemma nonsingular (W : WeierstrassCurve ℤ) (hd : W.Δ ≠ 0) {L : Type}
    [Field L] [NumberField L] (x y : L) (hy : (ordPoly W x).eval y = 0) :
    ((W.baseChange ℚ).baseChange L).toAffine.Nonsingular x y := by
  have e : (W.baseChange ℚ).baseChange L = W.map (Int.castRingHom L) := by
    unfold WeierstrassCurve.baseChange
    rw [WeierstrassCurve.map_map]
    exact congrArg (fun u : ℤ →+* L => W.map u) (Subsingleton.elim _ _)
  rw [e]
  haveI : (W.map (Int.castRingHom L)).IsElliptic := by
    rw [isElliptic_iff, isUnit_iff_ne_zero, map_Δ]
    exact (map_ne_zero_iff _ Int.cast_injective).mpr hd
  apply Affine.equation_iff_nonsingular.mp
  rw [Affine.equation_iff]
  simp only [ordPoly, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hy
  simp
  linear_combination hy

set_option maxHeartbeats 1600000 in
private lemma lift_pair (W : WeierstrassCurve ℤ) (hd : W.Δ ≠ 0)
    (p : ℕ) [Fact p.Prime] (f : Polynomial ℤ) (hf : ¬ (p : ℤ) ∣ f.leadingCoeff)
    (hs : (∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p],
      ∃ x : k, (f.map (Int.castRingHom k)).eval x = 0 ∧
        (f.map (Int.castRingHom k)).derivative.eval x ≠ 0 ∧
        (W.map (Int.castRingHom k)).Ψ₂Sq.eval x ≠ 0))
    (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (hsp : (f.map (Int.castRingHom L)).Splits)
    (hysp : ∀ x : L, (f.map (Int.castRingHom L)).eval x = 0 → (ordPoly W x).Splits) :
    ∃ x y : L, ((W.baseChange ℚ).baseChange L).toAffine.Nonsingular x y ∧
      (f.map (Int.castRingHom L)).eval x = 0 ∧
      ∀ σ ∈ w.asIdeal.inertia (L ≃ₐ[ℚ] L), σ x = x ∧ σ y = y := by
  let v := w.valuation L
  let A := v.valuationSubring
  let κ := IsLocalRing.ResidueField A
  let k := AlgebraicClosure κ
  let φ : A →+* k := (algebraMap κ k).comp (IsLocalRing.residue A)
  haveI : CharP κ p := by
    apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
    rw [← map_natCast (IsLocalRing.residue A), IsLocalRing.residue_eq_zero_iff]
    apply (Valuation.mem_maximalIdeal_iff (v := v)).mpr
    change v (algebraMap A L (p : A)) < 1
    rw [map_natCast]
    have hm := (Ideal.mem_of_liesOver w.asIdeal (Ideal.span {(p : ℤ)}) (p : ℤ)).mp
      (Ideal.subset_span (Set.mem_singleton _))
    rw [map_natCast] at hm
    have h := (w.valuation_lt_one_iff_mem (K := L) (p : 𝓞 L)).mpr hm
    simpa only [v, map_natCast] using h
  haveI : CharP k p := charP_of_injective_algebraMap' κ p
  obtain ⟨α,hα,hα',hαd⟩ := hs k
  let g := f.map (Int.castRingHom A)
  have hu : IsUnit g.leadingCoeff := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
    unfold g
    rw [leadingCoeff_map_of_injective (f := Int.castRingHom A) Int.cast_injective]
    change IsLocalRing.residue A (f.leadingCoeff : A) ≠ 0
    rw [map_intCast]
    exact (CharP.intCast_eq_zero_iff κ p _).not.mpr hf
  have hab : g.map A.subtype = f.map (Int.castRingHom L) := base_map f A.subtype
  have hres : g.map φ = f.map (Int.castRingHom k) := base_map f φ
  have hxstable : ∀ σ ∈ w.asIdeal.inertia (L ≃ₐ[ℚ] L), ∀ z : L, (g.map A.subtype).eval z = 0 →
      (g.map A.subtype).eval (σ z) = 0 := by
    rw [hab]
    intro σ _ z hz
    have e := eval_map_apply (f := σ.toRingHom) (p := f.map (Int.castRingHom L)) z
    rw [base_map, hz, map_zero] at e
    exact e
  obtain ⟨x, hx, hxα, hxσ⟩ := RootFixed.lift L w g α hu (by rw [hab]; exact hsp)
    (by rw [hres]; exact hα) (by rw [hres]; exact hα') hxstable
  have hxl : (f.map (Int.castRingHom L)).eval (A.subtype x) = 0 := by
    rw [← hab, eval_map_apply, hx, map_zero]
  obtain ⟨β, hβ, hβ'⟩ := simple_ordinate W α hαd
  have hmonic : (ordPoly W x).Monic := by unfold ordPoly; monicity!
  have hyres : (ordPoly W x).map φ = ordPoly W α := by rw [ord_map, hxα]
  have hystable : ∀ σ ∈ w.asIdeal.inertia (L ≃ₐ[ℚ] L), ∀ z : L,
      ((ordPoly W x).map A.subtype).eval z = 0 →
      ((ordPoly W x).map A.subtype).eval (σ z) = 0 := by
    rw [ord_map]
    intro σ hσ z hz
    have e := eval_map_apply (f := σ.toRingHom) (p := ordPoly W (A.subtype x)) z
    have he : σ.toRingHom (A.subtype x) = A.subtype x := hxσ σ hσ
    rw [ord_map, he, hz, map_zero] at e
    exact e
  obtain ⟨y, hy, _, hyσ⟩ := RootFixed.lift L w (ordPoly W x) β (by rw [hmonic.leadingCoeff]; exact isUnit_one)
    (by rw [ord_map]; exact hysp _ hxl) (by rw [hyres]; exact hβ)
    (by rw [hyres]; exact hβ') hystable
  refine ⟨A.subtype x, A.subtype y, nonsingular W hd _ _ ?_, hxl, fun σ hσ => ⟨hxσ σ hσ, hyσ σ hσ⟩⟩
  rw [← ord_map, eval_map_apply, hy, map_zero]

end

end LiftCoordinates

open NumberField IsDedekindDomain

theorem prove : MultiplicativeTorsion.H2 := by
  intro W hd p _ f hf hs
  have hn : f ≠ 0 := by
    intro e
    exact hf (by rw [e, Polynomial.leadingCoeff_zero]; exact dvd_zero _)
  obtain ⟨D, fD, nD, hex⟩ := AllSplit.exists_field W f hn
  refine ⟨D, fD, nD, ?_⟩
  intro L _ _ _ _
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)
  haveI : (Ideal.span {(p : ℤ)}).IsPrime := (Ideal.span_singleton_prime hp'.ne_zero).mpr hp'
  obtain ⟨⟨Q, hQ, hq⟩⟩ := Ideal.nonempty_primesOver (S := 𝓞 L) (Ideal.span {(p : ℤ)})
  let w : HeightOneSpectrum (𝓞 L) :=
    ⟨Q, hQ, Ideal.ne_bot_of_liesOver_of_ne_bot (Ideal.span_singleton_eq_bot.not.mpr hp'.ne_zero) Q⟩
  letI : w.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := hq
  exact ⟨Q, hQ, hq, LiftCoordinates.lift_pair W hd p f hf hs L w (hex L).1 (hex L).2⟩

end MultiplicativeTorsion.Liftcoordinate

namespace MultiplicativeTorsion.Nodalroots

-- The calculation of the singular abscissa adapts Fermat's Last Theorem in Lean 4.
-- Copyright 2026 Anthropic, PBC. Apache-2.0.

namespace NodalPoly

open Polynomial WeierstrassCurve

noncomputable section

variable {R S : Type} [CommRing R] [CommRing S]

def f (W : WeierstrassCurve R) (l : ℕ) : R[X] :=
  let d := W.Ψ₂Sq
  let u := W.Ψ₃
  let t := 6 * X ^ 2 + C W.b₂ * X + C W.b₄
  let a := d ^ 2 - t * u
  if l = 5 then a * d ^ 2 + u ^ 3 else u ^ 6 + u ^ 3 * d ^ 2 * a - d ^ 2 * a ^ 3

lemma map_f (W : WeierstrassCurve R) (l : ℕ) (φ : R →+* S) :
    (f W l).map φ = f (W.map φ) l := by
  by_cases h : l = 5 <;> simp [f, h, map_b₂, map_b₄, map_Ψ₂Sq, map_Ψ₃]

private lemma leading_at {p : R[X]} {n : ℕ} {c : R}
    (hle : p.natDegree ≤ n) (he : p.coeff n = c) (hn : c ≠ 0) : p.leadingCoeff = c := by
  have h : p.coeff n ≠ 0 := by rw [he]; exact hn
  rw [leadingCoeff, natDegree_eq_of_le_of_coeff_ne_zero hle h, he]

lemma leadingCoeff_f [CharZero R] (W : WeierstrassCurve R) (l : ℕ)
    (hl : l = 5 ∨ l = 7) : (f W l).leadingCoeff = -(l : R) := by
  rcases hl with rfl | rfl
  · refine leading_at (n := 12) ?_ ?_ (by norm_num) <;>
      simp only [f, if_pos (rfl : (5 : ℕ) = 5), if_true, Ψ₂Sq, Ψ₃, Nat.cast_ofNat] <;> compute_degree!
  · refine leading_at (n := 24) ?_ ?_ (by norm_num) <;>
      simp only [f, if_neg (by decide : (7 : ℕ) ≠ 5), Ψ₂Sq, Ψ₃, Nat.cast_ofNat] <;> compute_degree!

variable {k : Type} [Field k]

-- The discriminant after translation gives the last vanishing even in characteristic two.
private lemma singular_x (W : WeierstrassCurve k) (hΔ : W.Δ = 0) (hc : W.c₄ ≠ 0) :
    ∃ r : k, W.b₂ + 12 * r ≠ 0 ∧
      6 * r ^ 2 + W.b₂ * r + W.b₄ = 0 ∧
      4 * r ^ 3 + W.b₂ * r ^ 2 + 2 * W.b₄ * r + W.b₆ = 0 ∧
      3 * r ^ 4 + W.b₂ * r ^ 3 + 3 * W.b₄ * r ^ 2 + 3 * W.b₆ * r + W.b₈ = 0 := by
  have hδ : -W.b₂ ^ 3 * W.b₆ + W.b₂ ^ 2 * W.b₄ ^ 2 - 32 * W.b₄ ^ 3 -
      108 * W.b₆ ^ 2 + 36 * W.b₂ * W.b₄ * W.b₆ = 0 := by
    unfold Δ at hΔ
    linear_combination 4 * hΔ + W.b₂ ^ 2 * W.b_relation
  let r := (18 * W.b₆ - W.b₂ * W.b₄) / W.c₄
  have ht : 6 * r ^ 2 + W.b₂ * r + W.b₄ = 0 := by
    unfold r
    field_simp [hc]
    unfold c₄
    linear_combination -18 * hδ
  have hd : 4 * r ^ 3 + W.b₂ * r ^ 2 + 2 * W.b₄ * r + W.b₆ = 0 := by
    unfold r
    field_simp [hc]
    unfold c₄
    linear_combination (-W.b₂ ^ 3 + 36 * W.b₂ * W.b₄ - 216 * W.b₆) * hδ
  have hb : W.b₂ + 12 * r ≠ 0 := by
    intro e
    apply hc
    unfold c₄
    linear_combination (W.b₂ + 12 * r) * e - 24 * ht
  refine ⟨r, hb, ht, hd, ?_⟩
  have h : -(W.b₂ + 12 * r) ^ 2 *
        (3 * r ^ 4 + W.b₂ * r ^ 3 + 3 * W.b₄ * r ^ 2 + 3 * W.b₆ * r + W.b₈) -
      8 * (6 * r ^ 2 + W.b₂ * r + W.b₄) ^ 3 -
      27 * (4 * r ^ 3 + W.b₂ * r ^ 2 + 2 * W.b₄ * r + W.b₆) ^ 2 +
      9 * (W.b₂ + 12 * r) * (6 * r ^ 2 + W.b₂ * r + W.b₄) *
        (4 * r ^ 3 + W.b₂ * r ^ 2 + 2 * W.b₄ * r + W.b₆) = W.Δ := by
    unfold Δ
    linear_combination -6 * r * (W.b₂ + 6 * r) * W.b_relation
  rw [ht, hd, hΔ] at h
  apply mul_left_cancel₀ (pow_ne_zero 2 hb)
  linear_combination -h

private lemma translate (W : WeierstrassCurve k) (hΔ : W.Δ = 0) (hc : W.c₄ ≠ 0) :
    ∃ r b : k, b ≠ 0 ∧
      W.Ψ₂Sq.comp (X + C r) = X ^ 2 * (4 * X + C b) ∧
      W.Ψ₃.comp (X + C r) = X ^ 3 * (3 * X + C b) ∧
      (6 * X ^ 2 + C W.b₂ * X + C W.b₄).comp (X + C r) = X * (6 * X + C b) := by
  obtain ⟨r, hb, ht, hd, hu⟩ := singular_x W hΔ hc
  have ht' := congrArg (C : k →+* k[X]) ht
  have hd' := congrArg (C : k →+* k[X]) hd
  have hu' := congrArg (C : k →+* k[X]) hu
  simp only [map_add, map_mul, map_pow, map_ofNat, map_zero] at ht' hd' hu'
  refine ⟨r, _, hb, ?_, ?_, ?_⟩
  · simp only [Ψ₂Sq, add_comp, mul_comp, pow_comp, X_comp, C_comp, ofNat_comp,
      map_add, map_mul, map_ofNat]
    linear_combination hd' + 2 * (X : k[X]) * ht'
  · simp only [Ψ₃, add_comp, mul_comp, pow_comp, X_comp, C_comp, ofNat_comp,
      map_add, map_mul, map_ofNat]
    linear_combination hu' + 3 * (X : k[X]) * hd' + 3 * (X : k[X]) ^ 2 * ht'
  · simp only [add_comp, mul_comp, pow_comp, X_comp, C_comp, ofNat_comp,
      map_add, map_mul, map_ofNat]
    linear_combination ht'

private lemma simple_of_factor {p d q : k[X]} {r b x : k} {n : ℕ}
    (hf : p.comp (X + C r) = -(X ^ n) * q)
    (hd : d.comp (X + C r) = X ^ 2 * (4 * X + C b))
    (hq : q.eval x = 0) (hq' : q.derivative.eval x ≠ 0)
    (hx : x ≠ 0) (hb : 4 * x + b ≠ 0) :
    ∃ y : k, p.eval y = 0 ∧ p.derivative.eval y ≠ 0 ∧ d.eval y ≠ 0 := by
  have h₁ := congrArg (eval x) hf
  have h₂ := congrArg (fun g : k[X] => g.derivative.eval x) hf
  have h₃ := congrArg (eval x) hd
  simp only [derivative_comp, derivative_X_add_C, one_mul, derivative_mul,
    eval_comp, eval_add, eval_X, eval_C, eval_mul, eval_pow, eval_neg, eval_ofNat, hq,
    mul_zero, zero_add] at h₁ h₂ h₃
  refine ⟨x + r, h₁, ?_, ?_⟩
  · rw [h₂]
    exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero n hx)) hq'
  · rw [h₃]
    exact mul_ne_zero (pow_ne_zero 2 hx) hb

private def q₅ (b : k) : k[X] := C b ^ 2 + 5 * C b * X + 5 * X ^ 2

private def q₇ (b : k) : k[X] := C b ^ 3 + 7 * C b ^ 2 * X + 14 * C b * X ^ 2 + 7 * X ^ 3

variable [IsAlgClosed k]

private lemma five (b : k) (hb : b ≠ 0) (h5 : (5 : k) ≠ 0) :
    ∃ x : k, (q₅ b).eval x = 0 ∧ (q₅ b).derivative.eval x ≠ 0 ∧ x ≠ 0 ∧ 4 * x + b ≠ 0 := by
  have hn : (q₅ b).degree = 2 := by unfold q₅; compute_degree!
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (q₅ b) (by rw [hn]; norm_num)
  have he : b ^ 2 + 5 * b * x + 5 * x ^ 2 = 0 := by
    simpa only [IsRoot, q₅, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat] using hx
  have hx0 : x ≠ 0 := by
    intro e
    apply pow_ne_zero 2 hb
    simpa [e] using he
  refine ⟨x, hx, ?_, hx0, ?_⟩
  · have hd : (q₅ b).derivative.eval x = 5 * (b + 2 * x) := by
      simp [q₅, derivative_pow] <;> ring
    rw [hd]
    refine mul_ne_zero h5 ?_
    intro h
    apply pow_ne_zero 2 hx0
    linear_combination (b + 3 * x) * h - he
  · intro h
    apply pow_ne_zero 2 hx0
    linear_combination he - (b + x) * h

private lemma seven (b : k) (hb : b ≠ 0) (h7 : (7 : k) ≠ 0) :
    ∃ x : k, (q₇ b).eval x = 0 ∧ (q₇ b).derivative.eval x ≠ 0 ∧ x ≠ 0 ∧ 4 * x + b ≠ 0 := by
  have hn : (q₇ b).degree = 3 := by unfold q₇; compute_degree!
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (q₇ b) (by rw [hn]; norm_num)
  have he : b ^ 3 + 7 * b ^ 2 * x + 14 * b * x ^ 2 + 7 * x ^ 3 = 0 := by
    simpa only [IsRoot, q₇, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat] using hx
  have hx0 : x ≠ 0 := by
    intro e
    apply pow_ne_zero 3 hb
    simpa [e] using he
  refine ⟨x, hx, ?_, hx0, ?_⟩
  · have hd : (q₇ b).derivative.eval x = 7 * ((b + x) * (b + 3 * x)) := by
      simp [q₇, derivative_pow] <;> ring
    rw [hd]
    refine mul_ne_zero h7 (mul_ne_zero ?_ ?_)
    · intro h
      apply pow_ne_zero 3 hx0
      linear_combination (b ^ 2 + 6 * b * x + 8 * x ^ 2) * h - he
    · intro h
      apply pow_ne_zero 3 hx0
      linear_combination he - (b ^ 2 + 4 * b * x + 2 * x ^ 2) * h
  · intro h
    apply pow_ne_zero 3 hx0
    linear_combination (b ^ 2 + 3 * b * x + 2 * x ^ 2) * h - he

theorem exists_simple (W : WeierstrassCurve k) (hΔ : W.Δ = 0) (hc : W.c₄ ≠ 0)
    (l : ℕ) (hl : l = 5 ∨ l = 7) (hu : (l : k) ≠ 0) :
    ∃ x : k, (f W l).eval x = 0 ∧ (f W l).derivative.eval x ≠ 0 ∧ W.Ψ₂Sq.eval x ≠ 0 := by
  obtain ⟨r, b, hb, hd, hv, ht⟩ := translate W hΔ hc
  have ha : (W.Ψ₂Sq ^ 2 - (6 * X ^ 2 + C W.b₂ * X + C W.b₄) * W.Ψ₃).comp (X + C r) =
      -(X ^ 5) * (2 * X + C b) := by
    rw [sub_comp, pow_comp, hd, mul_comp, ht, hv]
    ring
  rcases hl with rfl | rfl
  · obtain ⟨x, hx, hx', hx0, hb'⟩ := five b hb (by simpa using hu)
    have hf : (f W 5).comp (X + C r) = -(X ^ 10) * q₅ b := by
      simp only [f, if_pos (rfl : (5 : ℕ) = 5), if_true, add_comp, mul_comp, pow_comp, hd, hv, ha, q₅]
      ring
    exact simple_of_factor hf hd hx hx' hx0 hb'
  · obtain ⟨x, hx, hx', hx0, hb'⟩ := seven b hb (by simpa using hu)
    have hf : (f W 7).comp (X + C r) = -(X ^ 21) * q₇ b := by
      simp only [f, if_neg (by decide : (7 : ℕ) ≠ 5)]
      rw [sub_comp]
      simp only [add_comp, mul_comp, pow_comp, hd, hv, ha, q₇]
      ring
    exact simple_of_factor hf hd hx hx' hx0 hb'

end
end NodalPoly

open WeierstrassCurve Polynomial

theorem prove : MultiplicativeTorsion.H3 := by
  intro W p _ hd hc l hl hne d u t a g
  change ¬ (p : ℤ) ∣ (NodalPoly.f W l).leadingCoeff ∧ _
  refine ⟨?_, ?_⟩
  · rw [NodalPoly.leadingCoeff_f W l hl, dvd_neg, Int.natCast_dvd_natCast]
    exact fun hp => hne (((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime)
      (by rcases hl with rfl | rfl <;> decide : l.Prime))).mp hp)
  intro k _ _ _
  let j := Int.castRingHom k
  have hd' : (W.map j).Δ = 0 := by
    rw [map_Δ]; exact (CharP.intCast_eq_zero_iff k p W.Δ).mpr hd
  have hc' : (W.map j).c₄ ≠ 0 := by
    rw [map_c₄]; exact (CharP.intCast_eq_zero_iff k p W.c₄).not.mpr hc
  have hp : l.Prime := by rcases hl with rfl | rfl <;> decide
  have h := NodalPoly.exists_simple (W.map j) hd' hc' l hl
    (CharP.cast_ne_zero_of_ne_of_prime k hp hne)
  rw [← NodalPoly.map_f] at h
  exact h

end MultiplicativeTorsion.Nodalroots

namespace MultiplicativeTorsion.Order57

-- Change of variables adapted from Fermat's Last Theorem in Lean 4.
-- Copyright 2026 Anthropic, PBC. Apache-2.0.


/-!
# From abscissa equations to fixed torsion points

For five the duplication map has a two-cycle on abscissae. For seven
the abscissae of the third and fourth multiples agree. In each case
the group law forces the negative sign. The resulting point is then
transported along the rational change of variables.
-/

namespace PointDescend

open WeierstrassCurve

section Transport

variable {K : Type} [Field K] (C : VariableChange K) (W : WeierstrassCurve K)

private def ptX (x : K) : K := (↑C.u⁻¹ : K) ^ 2 * (x - C.r)

private def ptY (x y : K) : K := (↑C.u⁻¹ : K) ^ 3 * (y - C.s * x + (C.s * C.r - C.t))

private lemma ptX_injective : Function.Injective (ptX C) := by
  intro x y he
  unfold ptX at he
  have h := mul_left_cancel₀ (pow_ne_zero 2 C.u⁻¹.ne_zero) he
  linear_combination h

private lemma ptY_injective (x : K) : Function.Injective (ptY C x) := by
  intro y z he
  unfold ptY at he
  have h := mul_left_cancel₀ (pow_ne_zero 3 C.u⁻¹.ne_zero) he
  linear_combination h

private lemma negY_pt (x y : K) :
    (C • W).toAffine.negY (ptX C x) (ptY C x y) = ptY C x (W.toAffine.negY x y) := by
  simp only [Affine.negY, ptX, ptY, variableChange_a₁, variableChange_a₃]
  ring

private lemma addX_pt (x₁ x₂ ℓ : K) :
    (C • W).toAffine.addX (ptX C x₁) (ptX C x₂) (↑C.u⁻¹ * (ℓ - C.s)) =
      ptX C (W.toAffine.addX x₁ x₂ ℓ) := by
  simp only [Affine.addX, ptX, variableChange_a₁, variableChange_a₂]
  ring

private lemma addY_pt (x₁ x₂ y₁ ℓ : K) :
    (C • W).toAffine.addY (ptX C x₁) (ptX C x₂) (ptY C x₁ y₁) (↑C.u⁻¹ * (ℓ - C.s)) =
      ptY C (W.toAffine.addX x₁ x₂ ℓ) (W.toAffine.addY x₁ x₂ y₁ ℓ) := by
  simp only [Affine.addY, Affine.negAddY, Affine.addX, Affine.negY, ptX, ptY, variableChange_a₁,
    variableChange_a₂, variableChange_a₃]
  ring

private lemma evalEval_polynomial_pt (x y : K) :
    (C • W).toAffine.polynomial.evalEval (ptX C x) (ptY C x y) =
      ↑C.u⁻¹ ^ 6 * W.toAffine.polynomial.evalEval x y := by
  rw [Affine.evalEval_polynomial, Affine.evalEval_polynomial]
  simp only [ptX, ptY, variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆]
  ring

private lemma evalEval_polynomialX_pt (x y : K) :
    (C • W).toAffine.polynomialX.evalEval (ptX C x) (ptY C x y) =
      ↑C.u⁻¹ ^ 4 * (W.toAffine.polynomialX.evalEval x y
        + C.s * W.toAffine.polynomialY.evalEval x y) := by
  rw [Affine.evalEval_polynomialX, Affine.evalEval_polynomialX, Affine.evalEval_polynomialY]
  simp only [ptX, ptY, variableChange_a₁, variableChange_a₂, variableChange_a₄]
  ring

private lemma evalEval_polynomialY_pt (x y : K) :
    (C • W).toAffine.polynomialY.evalEval (ptX C x) (ptY C x y) =
      ↑C.u⁻¹ ^ 3 * W.toAffine.polynomialY.evalEval x y := by
  rw [Affine.evalEval_polynomialY, Affine.evalEval_polynomialY]
  simp only [ptX, ptY, variableChange_a₁, variableChange_a₃]
  ring

private lemma equation_pt_iff (x y : K) :
    (C • W).toAffine.Equation (ptX C x) (ptY C x y) ↔ W.toAffine.Equation x y := by
  rw [Affine.Equation, Affine.Equation, evalEval_polynomial_pt,
    (C.u⁻¹.isUnit.pow 6).mul_right_eq_zero]

private lemma nonsingular_pt_iff (x y : K) :
    (C • W).toAffine.Nonsingular (ptX C x) (ptY C x y) ↔ W.toAffine.Nonsingular x y := by
  rw [Affine.Nonsingular, Affine.Nonsingular, equation_pt_iff, evalEval_polynomialX_pt,
    evalEval_polynomialY_pt]
  simp only [ne_eq, (C.u⁻¹.isUnit.pow 4).mul_right_eq_zero, (C.u⁻¹.isUnit.pow 3).mul_right_eq_zero]
  refine and_congr_right fun _ => ?_
  by_cases hY : W.toAffine.polynomialY.evalEval x y = 0
  · simp only [hY, mul_zero, add_zero, not_true_eq_false, or_false]
  · simp only [hY, not_false_eq_true, or_true]

variable [DecidableEq K]

private lemma slope_pt {x₁ x₂ y₁ y₂ : K} (h₁ : W.toAffine.Equation x₁ y₁) (h₂ : W.toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂)) :
    (C • W).toAffine.slope (ptX C x₁) (ptX C x₂) (ptY C x₁ y₁) (ptY C x₂ y₂) =
      ↑C.u⁻¹ * (W.toAffine.slope x₁ x₂ y₁ y₂ - C.s) := by
  have hu : (↑C.u⁻¹ : K) ≠ 0 := C.u⁻¹.ne_zero
  have hu' : (↑C.u : K) ≠ 0 := C.u.ne_zero
  by_cases hx : x₁ = x₂
  · have hy : y₁ ≠ W.toAffine.negY x₂ y₂ := fun h => hxy ⟨hx, h⟩
    obtain rfl : y₁ = y₂ := Affine.Y_eq_of_Y_ne h₁ h₂ hx hy
    subst hx
    have hy' : ptY C x₁ y₁ ≠ (C • W).toAffine.negY (ptX C x₁) (ptY C x₁ y₁) := by
      rw [negY_pt]
      exact fun h => hy (ptY_injective C x₁ h)
    have hB : W.toAffine.polynomialY.evalEval x₁ y₁ ≠ 0 := by
      rw [Affine.evalEval_polynomialY]
      intro h
      apply hy
      simp only [Affine.negY]
      linear_combination h
    rw [Affine.slope_of_Y_ne_eq_evalEval rfl hy', Affine.slope_of_Y_ne_eq_evalEval rfl hy,
      evalEval_polynomialX_pt, evalEval_polynomialY_pt]
    field_simp <;> ring
  · have hx' : ptX C x₁ ≠ ptX C x₂ := fun h => hx (ptX_injective C h)
    rw [Affine.slope_of_X_ne hx', Affine.slope_of_X_ne hx]
    have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    have hden : ptX C x₁ - ptX C x₂ = ↑C.u⁻¹ ^ 2 * (x₁ - x₂) := by
      simp only [ptX]
      ring
    have hnum : ptY C x₁ y₁ - ptY C x₂ y₂ = ↑C.u⁻¹ ^ 3 * ((y₁ - y₂) - C.s * (x₁ - x₂)) := by
      simp only [ptY]
      ring
    rw [hden, hnum]
    field_simp <;> ring

private noncomputable def pointFun : W.toAffine.Point → (C • W).toAffine.Point
  | 0 => 0
  | .some x y h => .some (ptX C x) (ptY C x y) ((nonsingular_pt_iff C W x y).mpr h)

private noncomputable def pointMap : W.toAffine.Point →+ (C • W).toAffine.Point where
  toFun := pointFun C W
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    · rfl
    · rfl
    · rfl
    · by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
      · rcases hxy with ⟨rfl, rfl⟩
        rw [Affine.Point.add_of_Y_eq rfl rfl]
        simp only [pointFun]
        exact (Affine.Point.add_of_Y_eq rfl (negY_pt C W x₁ y₂).symm).symm
      · have hxy' : ¬(ptX C x₁ = ptX C x₂ ∧ ptY C x₁ y₁ =
            (C • W).toAffine.negY (ptX C x₂) (ptY C x₂ y₂)) := by
          rintro ⟨hx, hy⟩
          obtain rfl := ptX_injective C hx
          rw [negY_pt] at hy
          exact hxy ⟨rfl, ptY_injective C x₁ hy⟩
        rw [Affine.Point.add_some hxy]
        simp only [pointFun]
        rw [Affine.Point.add_some hxy', Affine.Point.some.injEq,
          slope_pt C W h₁.1 h₂.1 hxy, addX_pt, addY_pt]
        exact ⟨rfl, rfl⟩

end Transport

end PointDescend

namespace SmallTorsion

open Polynomial WeierstrassCurve

noncomputable section

variable {K : Type} [Field K] [CharZero K]
variable (E : WeierstrassCurve K) [E.IsElliptic]

private def tangent (x : K) := 6 * x ^ 2 + E.b₂ * x + E.b₄

private lemma relation (x : K) :
    4 * E.Ψ₃.eval x = (12 * x + E.b₂) * E.Ψ₂Sq.eval x - tangent E x ^ 2 := by
  simp only [Ψ₃, Ψ₂Sq, tangent, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat]
  linear_combination E.b_relation

private lemma denom {x y : K} (h : E.toAffine.Nonsingular x y) :
    E.Ψ₂Sq.eval x = (y - E.toAffine.negY x y) ^ 2 := by
  have he := (Affine.equation_iff ..).mp h.1
  simp only [Ψ₂Sq, eval_add, eval_mul, eval_pow, eval_X, eval_C, b₂, b₄, b₆, Affine.negY]
  linear_combination -4 * he

private lemma no_common (x y : K) (hy : E.toAffine.Nonsingular x y) (hd : E.Ψ₂Sq.eval x = 0) (hu : E.Ψ₃.eval x = 0) :
    False := by
  have hr := relation E x
  rw [hd, hu] at hr
  have hl : tangent E x = 0 := sq_eq_zero_iff.mp (by linear_combination hr)
  rw [denom E hy] at hd
  have he := sub_eq_zero.mp (sq_eq_zero_iff.mp hd)
  rcases ((Affine.nonsingular_iff ..).mp hy).2 with hn | hn
  · apply hn
    simp only [tangent, b₂, b₄] at hl
    unfold Affine.negY at he
    linear_combination (1 / 2 : K) * (E.a₁ * he - hl)
  · exact hn he

variable [DecidableEq K]

private lemma double_x {x y : K} (h : E.toAffine.Nonsingular x y) (hd : E.Ψ₂Sq.eval x ≠ 0) :
    ∃ (z : K) (hz : E.toAffine.Nonsingular (x - E.Ψ₃.eval x / E.Ψ₂Sq.eval x) z),
      Affine.Point.some x y h + Affine.Point.some x y h = Affine.Point.some _ z hz := by
  have hy : y ≠ E.toAffine.negY x y := fun he => hd (by rw [denom E h, sub_eq_zero.mpr he]; norm_num)
  have hg : y - E.toAffine.negY x y ≠ 0 := sub_ne_zero.mpr hy
  have hx : E.toAffine.addX x x (E.toAffine.slope x x y y) =
      x - E.Ψ₃.eval x / E.Ψ₂Sq.eval x := by
    rw [Affine.addX, Affine.slope_of_Y_ne rfl hy, denom E h]
    have hr := relation E x
    rw [denom E h] at hr
    simp only [tangent, b₂, b₄, Affine.negY] at hr
    field_simp
    unfold Affine.negY
    linear_combination (1 / 4 : K) * hr
  rw [← hx]
  exact ⟨_, _, Affine.Point.add_self_of_Y_ne (h₁ := h) hy⟩

private lemma five {x y : K} (h : E.toAffine.Nonsingular x y)
    (hd : E.Ψ₂Sq.eval x ≠ 0)
    (he : E.Ψ₂Sq.eval x ^ 4 - tangent E x * E.Ψ₃.eval x * E.Ψ₂Sq.eval x ^ 2 +
      E.Ψ₃.eval x ^ 3 = 0) : (5 : ℕ) • Affine.Point.some _ _ h = 0 := by
  obtain ⟨z, hz, htwo⟩ := double_x E h hd
  have hu : E.Ψ₃.eval x ≠ 0 := by
    intro h
    apply hd
    simpa [h] using he
  let t := -(E.Ψ₃.eval x / E.Ψ₂Sq.eval x)
  have hshift (r : K) : E.Ψ₃.eval (x + r) - r * E.Ψ₂Sq.eval (x + r) =
      E.Ψ₃.eval x + 2 * E.Ψ₂Sq.eval x * r + tangent E x * r ^ 2 - r ^ 4 := by
    simp only [Ψ₃, Ψ₂Sq, tangent, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat]
    ring
  have hh : E.Ψ₃.eval (x + t) = t * E.Ψ₂Sq.eval (x + t) := by
    rw [← sub_eq_zero, hshift]
    unfold t
    field_simp
    linear_combination -E.Ψ₃.eval x * he
  have hd' : E.Ψ₂Sq.eval (x - E.Ψ₃.eval x / E.Ψ₂Sq.eval x) ≠ 0 := by
    intro e
    apply no_common E _ _ hz e
    rw [sub_eq_add_neg] at e ⊢
    exact hh.trans ((congrArg (fun w => t * w) e).trans (mul_zero t))
  have hn : x - E.Ψ₃.eval x / E.Ψ₂Sq.eval x ≠ x := by
    simpa only [ne_eq, sub_eq_self] using div_ne_zero hu hd
  have heq : let z := x - E.Ψ₃.eval x / E.Ψ₂Sq.eval x
      z - E.Ψ₃.eval z / E.Ψ₂Sq.eval z = x := by
    simp only [sub_eq_add_neg] at hd' ⊢
    change E.Ψ₂Sq.eval (x + t) ≠ 0 at hd'
    change x + t + -(E.Ψ₃.eval (x + t) / E.Ψ₂Sq.eval (x + t)) = x
    rw [hh, mul_div_cancel_right₀ _ hd', ← sub_eq_add_neg, add_sub_cancel_right]
  obtain ⟨w, hw, hfour⟩ := double_x E hz hd'
  let P := Affine.Point.some x y h
  have hp : P ≠ 0 := Affine.Point.some_ne_zero _
  rw [← htwo] at hfour
  rcases (Affine.Point.X_eq_iff (h₁ := hw) (h₂ := h)).mp heq with eq | eq
  · exfalso
    apply hn
    apply (Affine.Point.X_eq_iff (h₁ := hz) (h₂ := h)).mpr
    right
    rw [← htwo]
    apply eq_neg_of_add_eq_zero_left
    change P + P + P = 0
    change P + P + (P + P) = _ at hfour
    have h3 : P + P + P + P = 0 + P := by rw [add_assoc (P + P) P P, hfour, eq, zero_add]
    exact add_right_cancel h3
  · change (5 : ℕ) • P = 0
    calc
      _ = (P + P + (P + P)) + P := by abel
      _ = 0 := by rw [hfour, eq, neg_add_cancel]

private lemma triple_x {x y z r : K} (h : E.toAffine.Nonsingular x y)
    (hq : E.toAffine.Nonsingular (x + r) z) (hr : r ≠ 0)
    (htwo : Affine.Point.some _ _ h + Affine.Point.some _ _ h = Affine.Point.some _ _ hq) :
    ∃ (t w : K) (ht : E.toAffine.Nonsingular t w),
      Affine.Point.some _ _ h + Affine.Point.some _ _ hq = Affine.Point.some _ _ ht ∧
      (t - x) * r ^ 2 = E.Ψ₂Sq.eval x + tangent E x * r := by
  have hx : x ≠ x + r := fun e => hr (add_left_cancel (e.symm.trans (add_zero x).symm))
  have hs : -Affine.Point.some _ _ h + Affine.Point.some _ _ hq = Affine.Point.some _ _ h := by
    rw [← htwo]
    abel
  rw [Affine.Point.neg_some, Affine.Point.add_of_X_ne hx, Affine.Point.some.injEq] at hs
  refine ⟨_, _, _, Affine.Point.add_of_X_ne (h₁ := h) (h₂ := hq) hx, ?_⟩
  have slope_r (b : K) : E.toAffine.slope x (x + r) b z * r = z - b := by
    rw [Affine.slope_of_X_ne hx, show x - (x + r) = -r by ring, div_neg_eq_neg_div,
      neg_mul, div_mul_cancel₀ _ hr, neg_sub]
  let s := E.toAffine.slope x (x + r) y z
  let q := E.toAffine.slope x (x + r) (E.toAffine.negY x y) z
  calc
    _ = (E.toAffine.addX x (x + r) s + E.toAffine.addX x (x + r) q - 2 * x) * r ^ 2 := by
      rw [show E.toAffine.addX x (x + r) q = x from hs.1]
      unfold s
      ring
    _ = (s * r) ^ 2 + E.a₁ * (s * r) * r + (q * r) ^ 2 + E.a₁ * (q * r) * r -
        2 * (E.a₂ + 3 * x + r) * r ^ 2 := by
      unfold Affine.addX
      ring
    _ = _ := by
      unfold s q
      rw [slope_r, slope_r]
      have hp := (Affine.equation_iff ..).mp h.1
      have hp' := (Affine.equation_iff ..).mp hq.1
      simp only [Ψ₂Sq, tangent, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat,
        b₂, b₄, b₆, Affine.negY]
      linear_combination 2 * hp + 2 * hp'

private lemma same_x {d u l b d' u' r x t : K}
    (hd : d ≠ 0) (hu : u ≠ 0) (ha : d ^ 2 - l * u ≠ 0)
    (he : u ^ 6 + u ^ 3 * d ^ 2 * (d ^ 2 - l * u) - d ^ 2 * (d ^ 2 - l * u) ^ 3 = 0)
    (hr : r * d = -u) (hb : 4 * u = b * d - l ^ 2)
    (hs : d' = d + 2 * l * r + b * r ^ 2 + 4 * r ^ 3)
    (hv : u' - r * d' = u + 2 * d * r + l * r ^ 2 - r ^ 4)
    (ht : (t - x) * r ^ 2 = d + l * r) :
    d' ≠ 0 ∧ x + r - u' / d' = t := by
  let a := d ^ 2 - l * u
  change a ≠ 0 at ha
  change u ^ 6 + u ^ 3 * d ^ 2 * a - d ^ 2 * a ^ 3 = 0 at he
  have hD : d ^ 3 * d' = a ^ 2 := by
    calc
      _ = d ^ 4 + 2 * l * d ^ 2 * (r * d) + b * d * (r * d) ^ 2 + 4 * (r * d) ^ 3 := by
        rw [hs]
        ring
      _ = _ := by
        rw [hr]
        unfold a
        linear_combination -u ^ 2 * hb
  have hd' : d' ≠ 0 := fun e => pow_ne_zero 2 ha (by rw [← hD, e, mul_zero])
  have hU : d ^ 4 * (u' - r * d') = -u * (d ^ 2 * a + u ^ 3) := by
    calc
      _ = u * d ^ 4 + 2 * d ^ 4 * (r * d) + l * d ^ 2 * (r * d) ^ 2 - (r * d) ^ 4 := by
        rw [hv]
        ring
      _ = _ := by
        rw [hr]
        unfold a
        ring
  have h3 : (t - x) * u ^ 2 = d * a := by
    calc
      _ = ((t - x) * r ^ 2) * d ^ 2 := by
        rw [show u ^ 2 = (r * d) ^ 2 by rw [hr, neg_sq]]
        ring
      _ = d ^ 3 + l * d * (r * d) := by rw [ht]; ring
      _ = _ := by rw [hr]; unfold a; ring
  have h4 : (x + r - u' / d' - x) * d * a ^ 2 = u * (d ^ 2 * a + u ^ 3) := by
    have hz : (x + r - u' / d' - x) * d' = -(u' - r * d') := by
      rw [show x + r - u' / d' - x = r - u' / d' by ring, sub_mul, div_mul_cancel₀ _ hd', neg_sub]
    calc
      _ = d ^ 4 * ((x + r - u' / d' - x) * d') := by rw [← hD]; ring
      _ = _ := by rw [hz, mul_neg, hU, neg_mul, neg_neg]
  refine ⟨hd', ?_⟩
  have hx : x + r - u' / d' - x = t - x := by
    apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 hu) (mul_ne_zero hd (pow_ne_zero 2 ha)))
    calc
      _ = u ^ 2 * ((x + r - u' / d' - x) * d * a ^ 2) := by ring
      _ = ((t - x) * u ^ 2) * d * a ^ 2 := by
        rw [h4, h3]
        linear_combination he
      _ = _ := by ring
  linear_combination hx

private lemma seven {x y : K} (h : E.toAffine.Nonsingular x y)
    (hd : E.Ψ₂Sq.eval x ≠ 0)
    (he : let d := E.Ψ₂Sq.eval x
          let u := E.Ψ₃.eval x
          let a := d ^ 2 - tangent E x * u
          u ^ 6 + u ^ 3 * d ^ 2 * a - d ^ 2 * a ^ 3 = 0) :
    (7 : ℕ) • Affine.Point.some _ _ h = 0 := by
  let d := E.Ψ₂Sq.eval x
  let u := E.Ψ₃.eval x
  let a := d ^ 2 - tangent E x * u
  change u ^ 6 + u ^ 3 * d ^ 2 * a - d ^ 2 * a ^ 3 = 0 at he
  change d ≠ 0 at hd
  have ha : a ≠ 0 := by
    intro h
    have hu : u = 0 := by simpa [h] using he
    apply hd
    simpa [a, hu] using h
  have hu : u ≠ 0 := by
    intro h
    exact (mul_ne_zero (pow_ne_zero 2 hd) (pow_ne_zero 3 ha)) (by simpa [h] using he)
  let r := -(E.Ψ₃.eval x / E.Ψ₂Sq.eval x)
  have hr : r ≠ 0 := neg_ne_zero.mpr (div_ne_zero hu hd)
  have hdv : r * E.Ψ₂Sq.eval x = -E.Ψ₃.eval x := by
    unfold r
    rw [neg_mul, div_mul_cancel₀ _ hd]
  obtain ⟨z, hz, htwo⟩ : ∃ (z : K) (hz : E.toAffine.Nonsingular (x + r) z),
      Affine.Point.some _ _ h + Affine.Point.some _ _ h = Affine.Point.some _ _ hz := by
    simpa only [r, sub_eq_add_neg] using double_x E h hd
  obtain ⟨t, w, ht, hthree, htr⟩ := triple_x E h hz hr htwo
  have hs : E.Ψ₂Sq.eval (x + r) = E.Ψ₂Sq.eval x + 2 * tangent E x * r +
      (12 * x + E.b₂) * r ^ 2 + 4 * r ^ 3 := by
    simp only [Ψ₂Sq, tangent, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat]
    ring
  have hv : E.Ψ₃.eval (x + r) - r * E.Ψ₂Sq.eval (x + r) =
      E.Ψ₃.eval x + 2 * E.Ψ₂Sq.eval x * r + tangent E x * r ^ 2 - r ^ 4 := by
    simp only [Ψ₃, Ψ₂Sq, tangent, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat]
    ring
  obtain ⟨hd', hx⟩ := same_x hd hu ha he hdv (relation E x) hs hv htr
  obtain ⟨v, hv', hfour⟩ := double_x E hz hd'
  let P := Affine.Point.some _ _ h
  have hp : P ≠ 0 := Affine.Point.some_ne_zero _
  change (7 : ℕ) • P = 0
  rcases (Affine.Point.X_eq_iff (h₁ := hv') (h₂ := ht)).mp hx with eq | eq
  · exfalso
    have hqp := add_right_cancel (hfour.trans (eq.trans hthree.symm))
    exact hp (add_right_cancel ((htwo.trans hqp).trans (zero_add P).symm))
  · calc
      _ = (P + P + (P + P)) + (P + (P + P)) := by abel
      _ = 0 := by
        unfold P
        rw [htwo, hfour, hthree, eq, neg_add_cancel]

end
end SmallTorsion

open Polynomial WeierstrassCurve

set_option maxHeartbeats 1200000 in
theorem prove : MultiplicativeTorsion.H4 := by
  intro W hW l hl d u t a f C L _ _ _ _ Q x y h hf hfix
  let M := (W.baseChange ℚ).baseChange L
  let ι := Int.castRingHom L
  have hm : M = W.map ι := by
    unfold M WeierstrassCurve.baseChange
    rw [WeierstrassCurve.map_map]
    congr 1
    exact Subsingleton.elim _ _
  haveI : M.IsElliptic := by
    rw [isElliptic_iff, isUnit_iff_ne_zero, hm, map_Δ]
    exact (map_ne_zero_iff ι (Int.cast_injective (α := L))).mpr hW
  have h₁ : d.map ι = M.Ψ₂Sq := by rw [hm,map_Ψ₂Sq]
  have h₂ : u.map ι = M.Ψ₃ := by rw [hm,map_Ψ₃]
  have h₃ : (t.map ι).eval x = SmallTorsion.tangent M x := by
    simp [t, SmallTorsion.tangent, hm, map_b₂, map_b₄]
  have h₄ : (a.map ι).eval x =
      M.Ψ₂Sq.eval x ^ 2 - SmallTorsion.tangent M x * M.Ψ₃.eval x := by
    simp only [a, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      eval_sub, eval_mul, eval_pow, h₁, h₂, h₃]
  let P : M.toAffine.Point := .some x y h
  have ht : l • P = 0 := by
    change (f.map ι).eval x = 0 at hf
    unfold f at hf
    split at hf
    · rename_i h5
      rw [h5]
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, eval_add,
        eval_mul, eval_pow, h₁, h₂, h₄] at hf
      have hd : M.Ψ₂Sq.eval x ≠ 0 := by
        intro hx
        apply SmallTorsion.no_common M x y h hx
        simpa [hx] using hf
      exact SmallTorsion.five M h hd (by linear_combination hf)
    · rename_i h5
      rw [hl.resolve_left h5]
      simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        eval_sub, eval_add, eval_mul, eval_pow, h₁, h₂, h₄] at hf
      have hd : M.Ψ₂Sq.eval x ≠ 0 := by
        intro hx
        apply SmallTorsion.no_common M x y h hx
        simpa [hx] using hf
      exact SmallTorsion.seven M h hd hf
  let A := C.map (algebraMap ℚ L)
  let X := PointDescend.ptX A x
  let Y := PointDescend.ptY A x y
  let E := C • W.baseChange ℚ
  have hp : ∃ h' : (E.baseChange L).toAffine.Nonsingular X Y,
      l • Affine.Point.some _ _ h' = 0 := by
    have hE : E.baseChange L = A • M := by
      unfold A M E WeierstrassCurve.baseChange
      rw [map_variableChange]
    rw [hE]
    have h' := (PointDescend.nonsingular_pt_iff A M x y).mpr h
    refine ⟨h', ?_⟩
    change l • (PointDescend.pointMap A M) P = 0
    rw [← map_nsmul, ht, map_zero]
  obtain ⟨h',hh⟩ := hp
  refine ⟨.some _ _ h', Affine.Point.some_ne_zero h', hh, ?_⟩
  intro σ hσ
  obtain ⟨hx,hy⟩ := hfix σ hσ
  rw [Affine.Point.map_some, Affine.Point.some.injEq]
  simp [X,Y,PointDescend.ptX,PointDescend.ptY,A,VariableChange.map,
    Units.val_inv_eq_inv_val,hx,hy]

end MultiplicativeTorsion.Order57

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 :=
  MultiplicativeTorsion.combine
    MultiplicativeTorsion.Nodalapprox.prove
    MultiplicativeTorsion.Liftcoordinate.prove
    MultiplicativeTorsion.Nodalroots.prove
    MultiplicativeTorsion.Order57.prove
