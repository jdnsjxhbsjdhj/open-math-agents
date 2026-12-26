import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1
import Mathlib

-- Proof of HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H2.R1.H3.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1
-- Credit: @drdedge
-- Collapsed: the coordinate-reduction and group-law proofs of the L1 subtree are
-- inlined unchanged below (renamed into local OMA.C_/OMA.P_/OMA.S_ names); the final
-- step drops the inertia condition, which closure under addition does not need.

-- local OMA.C_/OMA.S_ names.

-- ===== reduction HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H2.R1.H3.R1.H1.R1.H2.R1.H3.R1.H1.R1.H2.R1 =====
-- Reduction HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H2.R1.H3.R1.H1.R1.H2.R1.H3.R1.H1.R1.H2.R1 of step HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H2.R1.H3.R1.H1.R1.H2.R1.H3.R1.H1.R1
-- Credit: @drdedge

/-!
# The group-law step, split by integrality

Call a point good when every residue of its coordinates is a nonsingular point of the
reduced curve, and integral when its coordinates have residues. The first hypothesis
treats the sum of two integral good points: this is the explicit addition formula,
reduced. The second treats a sum where one point is not integral, that is, lies in the
kernel of reduction: this is the formal-group part. The theorem `main` proves the rest:
inertia stability (the base-change map is additive), negation (by `negY`), and the
assembly of the two cases using commutativity.
-/

namespace OMA.C_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1

open scoped Classical
open WeierstrassCurve IsDedekindDomain NumberField Rat.HeightOneSpectrum

/-- The sum of two integral good points is good, and reduction is additive on them. -/
def H1 : Prop :=
  ∀ (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)))
    (ψ : integralClosure ℤ (AlgebraicClosure ℚ) →+*
      AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))),
    RingHom.ker ψ = Q →
    ∀ (W : WeierstrassCurve ℚ) (D : WeierstrassCurve (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))),
    W.IsElliptic →
    let k := IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)
    let cres := fun (z : ℚ) (u : k) =>
      ∃ a b : ℤ, ¬ ((primesEquiv v).val : ℤ) ∣ b ∧ b * z = a ∧ (a : k) = b * u
    cres W.a₁ D.a₁ → cres W.a₂ D.a₂ → cres W.a₃ D.a₃ → cres W.a₄ D.a₄ → cres W.a₆ D.a₆ →
    let res := fun (z : AlgebraicClosure ℚ) (u : AlgebraicClosure k) =>
      ∃ a b : integralClosure ℤ (AlgebraicClosure ℚ), b ∉ Q ∧ b.val * z = a.val ∧ ψ a = ψ b * u
    let X := (W.toAffine.baseChange (AlgebraicClosure ℚ)).Point
    let Y := (D.toAffine.baseChange (AlgebraicClosure k)).Point
    let ns := (D.toAffine.baseChange (AlgebraicClosure k)).Nonsingular
    let G := fun P : X => ∀ x y h u w, P = Affine.Point.some x y h → res x u → res y w → ns u w
    let I := fun P : X => ∃ x y h u w, P = Affine.Point.some x y h ∧ res x u ∧ res y w
    ∀ r : X → Y, r 0 = 0 → (∀ (P : X) x y h, P = Affine.Point.some x y h →
      (∀ u w, res x u → res y w → ns u w → ∃ hn, r P = Affine.Point.some u w hn) ∧
      ((∀ u w, ¬ (res x u ∧ res y w)) → r P = 0)) →
    ∀ P P', G P → G P' → I P → I P' → G (P + P') ∧ r (P + P') = r P + r P'

/-- Adding a good point to a point that is not integral gives a good point, and
reduction is additive there. -/
def H2 : Prop :=
  ∀ (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)))
    (ψ : integralClosure ℤ (AlgebraicClosure ℚ) →+*
      AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))),
    RingHom.ker ψ = Q →
    ∀ (W : WeierstrassCurve ℚ) (D : WeierstrassCurve (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))),
    W.IsElliptic →
    let k := IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)
    let cres := fun (z : ℚ) (u : k) =>
      ∃ a b : ℤ, ¬ ((primesEquiv v).val : ℤ) ∣ b ∧ b * z = a ∧ (a : k) = b * u
    cres W.a₁ D.a₁ → cres W.a₂ D.a₂ → cres W.a₃ D.a₃ → cres W.a₄ D.a₄ → cres W.a₆ D.a₆ →
    let res := fun (z : AlgebraicClosure ℚ) (u : AlgebraicClosure k) =>
      ∃ a b : integralClosure ℤ (AlgebraicClosure ℚ), b ∉ Q ∧ b.val * z = a.val ∧ ψ a = ψ b * u
    let X := (W.toAffine.baseChange (AlgebraicClosure ℚ)).Point
    let Y := (D.toAffine.baseChange (AlgebraicClosure k)).Point
    let ns := (D.toAffine.baseChange (AlgebraicClosure k)).Nonsingular
    let G := fun P : X => ∀ x y h u w, P = Affine.Point.some x y h → res x u → res y w → ns u w
    let I := fun P : X => ∃ x y h u w, P = Affine.Point.some x y h ∧ res x u ∧ res y w
    ∀ r : X → Y, r 0 = 0 → (∀ (P : X) x y h, P = Affine.Point.some x y h →
      (∀ u w, res x u → res y w → ns u w → ∃ hn, r P = Affine.Point.some u w hn) ∧
      ((∀ u w, ¬ (res x u ∧ res y w)) → r P = 0)) →
    ∀ P P', G P → G P' → ¬ I P → G (P + P') ∧ r (P + P') = r P + r P'

section
variable {L K : Type} [Field L] [Field K] {B : Subalgebra ℤ L} {ψ : B →+* K}

lemma rAdd {z z' : L} {u u' : K}
    (h : ∃ a b : B, ψ b ≠ 0 ∧ b.val * z = a.val ∧ ψ a = ψ b * u)
    (h' : ∃ a b : B, ψ b ≠ 0 ∧ b.val * z' = a.val ∧ ψ a = ψ b * u') :
    ∃ a b : B, ψ b ≠ 0 ∧ b.val * (z + z') = a.val ∧ ψ a = ψ b * (u + u') := by
  obtain ⟨a, b, hb, e, f⟩ := h
  obtain ⟨a', b', hb', e', f'⟩ := h'
  refine ⟨a * b' + a' * b, b * b', by rw [map_mul]; exact mul_ne_zero hb hb', ?_, ?_⟩
  · simp only [Subalgebra.coe_add, Subalgebra.coe_mul]
    linear_combination b'.val * e + b.val * e'
  · simp only [map_add, map_mul]
    linear_combination ψ b' * f + ψ b * f'

lemma rMul {z z' : L} {u u' : K}
    (h : ∃ a b : B, ψ b ≠ 0 ∧ b.val * z = a.val ∧ ψ a = ψ b * u)
    (h' : ∃ a b : B, ψ b ≠ 0 ∧ b.val * z' = a.val ∧ ψ a = ψ b * u') :
    ∃ a b : B, ψ b ≠ 0 ∧ b.val * (z * z') = a.val ∧ ψ a = ψ b * (u * u') := by
  obtain ⟨a, b, hb, e, f⟩ := h
  obtain ⟨a', b', hb', e', f'⟩ := h'
  refine ⟨a * a', b * b', by rw [map_mul]; exact mul_ne_zero hb hb', ?_, ?_⟩
  · simp only [Subalgebra.coe_mul]
    linear_combination (b'.val * z') * e + a.val * e'
  · simp only [map_mul]
    linear_combination ψ a' * f + (ψ b * u) * f'

lemma rNeg {z : L} {u : K}
    (h : ∃ a b : B, ψ b ≠ 0 ∧ b.val * z = a.val ∧ ψ a = ψ b * u) :
    ∃ a b : B, ψ b ≠ 0 ∧ b.val * (-z) = a.val ∧ ψ a = ψ b * (-u) := by
  obtain ⟨a, b, hb, e, f⟩ := h
  refine ⟨-a, b, hb, ?_, ?_⟩
  · simp only [Subalgebra.coe_neg]
    linear_combination -e
  · rw [map_neg]
    linear_combination -f

end

end OMA.C_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1

-- ===== proof HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H2.R1.H3.R1.H1.R1.H2.R1.H3.R1.H1.R1.H2.R1.H1 =====
-- Proof of HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H2.R1.H3.R1.H1.R1.H2.R1.H3.R1.H1.R1.H2.R1.H1
-- Credit: @drdedge

/-!
# Reduction adds on integral points

Elements with a residue form a subring, and residues give a ring map on it. Take two
integral good points with residues `(u, w)` and `(u', w')`.

* If `u ≠ u'`, the slope `(y - y') / (x - x')` has residue `(w - w') / (u - u')`.
* If `u = u'` and `w ≠ -w' - a₁u' - a₃`, then `w = w'`, and the slope `ℓ` satisfies
  `ℓ (y - negY x' y') = x² + x x' + x'² + a₂ (x + x') + a₄ - a₁ y` on the curve, whose
  residue gives the tangent slope on the reduced curve.
* Otherwise the reduced sum is `0`. The sum upstairs is `0`, or its slope has no residue
  (the same identity, or `ℓ (x - x') = y - y'`, would force a singular reduced point),
  and then neither has its `x`-coordinate, which is a root of a monic quadratic in `ℓ`.

In the first two cases the coordinates of the sum are polynomials in the slope, the
coordinates and the coefficients, so their residues are the coordinates of the reduced sum.
-/

namespace OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1

section
open Polynomial

variable {L K : Type} [Field L] [Field K]

section
variable {B : Subalgebra ℤ L} {ψ : B →+* K}

lemma rAdd {z z' : L} {u u' : K}
    (h : ∃ a b : B, ψ b ≠ 0 ∧ b.val * z = a.val ∧ ψ a = ψ b * u)
    (h' : ∃ a b : B, ψ b ≠ 0 ∧ b.val * z' = a.val ∧ ψ a = ψ b * u') :
    ∃ a b : B, ψ b ≠ 0 ∧ b.val * (z + z') = a.val ∧ ψ a = ψ b * (u + u') := by
  obtain ⟨a, b, hb, e, f⟩ := h
  obtain ⟨a', b', hb', e', f'⟩ := h'
  refine ⟨a * b' + a' * b, b * b', by rw [map_mul]; exact mul_ne_zero hb hb', ?_, ?_⟩
  · simp only [Subalgebra.coe_add, Subalgebra.coe_mul]
    linear_combination b'.val * e + b.val * e'
  · simp only [map_add, map_mul]
    linear_combination ψ b' * f + ψ b * f'

lemma rMul {z z' : L} {u u' : K}
    (h : ∃ a b : B, ψ b ≠ 0 ∧ b.val * z = a.val ∧ ψ a = ψ b * u)
    (h' : ∃ a b : B, ψ b ≠ 0 ∧ b.val * z' = a.val ∧ ψ a = ψ b * u') :
    ∃ a b : B, ψ b ≠ 0 ∧ b.val * (z * z') = a.val ∧ ψ a = ψ b * (u * u') := by
  obtain ⟨a, b, hb, e, f⟩ := h
  obtain ⟨a', b', hb', e', f'⟩ := h'
  refine ⟨a * a', b * b', by rw [map_mul]; exact mul_ne_zero hb hb', ?_, ?_⟩
  · simp only [Subalgebra.coe_mul]
    linear_combination (b'.val * z') * e + a.val * e'
  · simp only [map_mul]
    linear_combination ψ a' * f + (ψ b * u) * f'

lemma rNeg {z : L} {u : K}
    (h : ∃ a b : B, ψ b ≠ 0 ∧ b.val * z = a.val ∧ ψ a = ψ b * u) :
    ∃ a b : B, ψ b ≠ 0 ∧ b.val * (-z) = a.val ∧ ψ a = ψ b * (-u) := by
  obtain ⟨a, b, hb, e, f⟩ := h
  refine ⟨-a, b, hb, ?_, ?_⟩
  · simp only [Subalgebra.coe_neg]
    linear_combination -e
  · rw [map_neg]
    linear_combination -f

lemma rUniq {z : L} {u u' : K}
    (h : ∃ a b : B, ψ b ≠ 0 ∧ b.val * z = a.val ∧ ψ a = ψ b * u)
    (h' : ∃ a b : B, ψ b ≠ 0 ∧ b.val * z = a.val ∧ ψ a = ψ b * u') : u = u' := by
  obtain ⟨a, b, hb, e, f⟩ := h
  obtain ⟨a', b', hb', e', f'⟩ := h'
  have hB : a * b' = b * a' := Subtype.ext (by
    simp only [Subalgebra.coe_mul]
    linear_combination b'.val * e.symm - b.val * e'.symm)
  have hK := congrArg ψ hB
  simp only [map_mul] at hK
  have : ψ b * ψ b' * (u - u') = 0 := by linear_combination (-ψ b') * f + ψ b * f' + hK
  rcases mul_eq_zero.mp this with h0 | h0
  · exact absurd h0 (mul_ne_zero hb hb')
  · exact sub_eq_zero.mp h0

lemma rSub {z z' : L} {u u' : K}
    (h : ∃ a b : B, ψ b ≠ 0 ∧ b.val * z = a.val ∧ ψ a = ψ b * u)
    (h' : ∃ a b : B, ψ b ≠ 0 ∧ b.val * z' = a.val ∧ ψ a = ψ b * u') :
    ∃ a b : B, ψ b ≠ 0 ∧ b.val * (z - z') = a.val ∧ ψ a = ψ b * (u - u') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact rAdd h (rNeg h')

lemma rSq {z : L} {u : K}
    (h : ∃ a b : B, ψ b ≠ 0 ∧ b.val * z = a.val ∧ ψ a = ψ b * u) :
    ∃ a b : B, ψ b ≠ 0 ∧ b.val * (z ^ 2) = a.val ∧ ψ a = ψ b * (u ^ 2) := by
  rw [sq, sq]
  exact rMul h h

lemma rDiv {z z' : L} {u u' : K}
    (h : ∃ a b : B, ψ b ≠ 0 ∧ b.val * z = a.val ∧ ψ a = ψ b * u)
    (h' : ∃ a b : B, ψ b ≠ 0 ∧ b.val * z' = a.val ∧ ψ a = ψ b * u') (hu : u' ≠ 0) :
    ∃ a b : B, ψ b ≠ 0 ∧ b.val * (z / z') = a.val ∧ ψ a = ψ b * (u / u') := by
  obtain ⟨a, b, hb, e, f⟩ := h'
  have ha : ψ a ≠ 0 := by rw [f]; exact mul_ne_zero hb hu
  have hz : z' ≠ 0 := by
    rintro rfl
    apply ha
    have : a = 0 := Subtype.ext (by rw [← e, mul_zero]; rfl)
    rw [this, map_zero]
  have hi : ∃ a b : B, ψ b ≠ 0 ∧ b.val * z'⁻¹ = a.val ∧ ψ a = ψ b * u'⁻¹ := by
    refine ⟨b, a, ha, ?_, ?_⟩
    · rw [← e, mul_assoc, mul_inv_cancel₀ hz, mul_one]
    · rw [f, mul_assoc, mul_inv_cancel₀ hu, mul_one]
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact rMul h hi

end

variable (ψ : integralClosure ℤ L →+* K)

/-- The elements with a residue: the local ring at the kernel of `ψ`. -/
def Rg : Subring L where
  carrier := {z | ∃ u : K, ∃ a b : integralClosure ℤ L, ψ b ≠ 0 ∧ b.val * z = a.val ∧
    ψ a = ψ b * u}
  mul_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, rMul h h'⟩
  one_mem' := ⟨1, 1, 1, by simp, by simp, by simp⟩
  add_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, rAdd h h'⟩
  zero_mem' := ⟨0, 0, 1, by simp, by simp, by simp⟩
  neg_mem' := fun ⟨_, h⟩ => ⟨_, rNeg h⟩

lemma root_mem (f : L[X]) (hf : f.Monic) (hc : ∀ i, f.coeff i ∈ Rg ψ) (z : L)
    (hz : f.IsRoot z) : z ∈ Rg ψ := by
  have hb : ∀ i, ∃ b : integralClosure ℤ L, ψ b ≠ 0 ∧
      b.val * f.coeff i ∈ integralClosure ℤ L := by
    intro i
    obtain ⟨_, a, b, hb, e, -⟩ := hc i
    exact ⟨b, hb, e ▸ a.2⟩
  choose b hb0 hbi using hb
  let s := ∏ i ∈ Finset.range (f.natDegree + 1), b i
  have hs0 : ψ s ≠ 0 := by
    simp only [s, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hb0 i
  have hsc : ∀ i, s.val * f.coeff i ∈ integralClosure ℤ L := by
    intro i
    by_cases hi : i ∈ Finset.range (f.natDegree + 1)
    · have e : s = b i * ∏ j ∈ (Finset.range (f.natDegree + 1)).erase i, b j :=
        (Finset.mul_prod_erase _ _ hi).symm
      have e2 : s.val * f.coeff i =
          (∏ j ∈ (Finset.range (f.natDegree + 1)).erase i, b j).val * ((b i).val * f.coeff i) := by
        rw [e, Subalgebra.coe_mul]; ring
      rw [e2]
      exact mul_mem (Subtype.prop _) (hbi i)
    · have : f.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by simp at hi; omega)
      rw [this, mul_zero]
      exact zero_mem _
  have hl : scaleRoots f s.val ∈ lifts (algebraMap (integralClosure ℤ L) L) := by
    rw [lifts_iff_coeff_lifts]
    intro j
    rw [coeff_scaleRoots]
    have hm : f.coeff j * s.val ^ (f.natDegree - j) ∈ integralClosure ℤ L := by
      by_cases hj : j < f.natDegree
      · obtain ⟨m, hm⟩ : ∃ m, f.natDegree - j = m + 1 := ⟨f.natDegree - j - 1, by omega⟩
        rw [hm, pow_succ]
        have : f.coeff j * (s.val ^ m * s.val) = s.val ^ m * (s.val * f.coeff j) := by ring
        rw [this]
        exact mul_mem (pow_mem s.2 _) (hsc j)
      · by_cases hj' : j = f.natDegree
        · rw [hj', ← leadingCoeff, hf.leadingCoeff, Nat.sub_self, pow_zero, mul_one]
          exact one_mem _
        · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
          exact zero_mem _
    exact ⟨⟨_, hm⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := lifts_and_degree_eq_and_monic hl ((monic_scaleRoots_iff _).2 hf)
  have hint : IsIntegral (integralClosure ℤ L) (s.val * z) := by
    refine ⟨q, hqm, ?_⟩
    rw [← eval_map, hq, scaleRoots_eval_mul, hz.eq_zero, mul_zero]
  have hint' : IsIntegral ℤ (s.val * z) := isIntegral_trans _ hint
  refine ⟨ψ ⟨_, hint'⟩ / ψ s, ⟨_, hint'⟩, s, hs0, rfl, ?_⟩
  rw [mul_div_cancel₀ _ hs0]

/-- A root of a monic quadratic with coefficients in `Rg` lies in `Rg`. -/
lemma quad_mem {l a c : L} (ha : a ∈ Rg ψ) (hc : c ∈ Rg ψ) (e : l ^ 2 + a * l - c = 0) :
    l ∈ Rg ψ := by
  have hm : (X ^ 2 + C a * X - C c : L[X]).Monic := by monicity!
  refine root_mem ψ _ hm ?_ l (by simp [e])
  intro i
  rcases i with _ | _ | _ | i
  · simpa using neg_mem hc
  · simpa using ha
  · simp
  · simp

/-- The chord-and-tangent identity behind the second slope formula. -/
lemma slope_mul {F : Type} [Field F] [DecidableEq F] (E : WeierstrassCurve.Affine F)
    {x x' y y' : F} (h : E.Equation x y) (h' : E.Equation x' y')
    (hxy : ¬(x = x' ∧ y = E.negY x' y')) :
    E.slope x x' y y' * (y - E.negY x' y') =
      x ^ 2 + x * x' + x' ^ 2 + E.a₂ * (x + x') + E.a₄ - E.a₁ * y := by
  by_cases hx : x = x'
  · have hy : y ≠ E.negY x' y' := fun e => hxy ⟨hx, e⟩
    have hyy := WeierstrassCurve.Affine.Y_eq_of_Y_ne h h' hx hy
    subst hx hyy
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy, div_mul_cancel₀ _ (sub_ne_zero.mpr hy)]
    ring
  · rw [WeierstrassCurve.Affine.slope_of_X_ne hx]
    rw [WeierstrassCurve.Affine.equation_iff] at h h'
    have hx' : x - x' ≠ 0 := sub_ne_zero.mpr hx
    rw [div_mul_eq_mul_div, div_eq_iff hx']
    simp only [WeierstrassCurve.Affine.negY]
    linear_combination h - h'

/-- The residue relation. -/
abbrev Rs (z : L) (t : K) : Prop :=
  ∃ a b : integralClosure ℤ L, ψ b ≠ 0 ∧ b.val * z = a.val ∧ ψ a = ψ b * t

variable [DecidableEq L] [DecidableEq K]

theorem core (E : WeierstrassCurve.Affine L) (F : WeierstrassCurve.Affine K)
    (c1 : Rs ψ E.a₁ F.a₁) (c2 : Rs ψ E.a₂ F.a₂) (c3 : Rs ψ E.a₃ F.a₃) (c4 : Rs ψ E.a₄ F.a₄)
    {x y x' y' : L} {u w u' w' : K} (h : E.Nonsingular x y) (h' : E.Nonsingular x' y')
    (hn : F.Nonsingular u w) (hn' : F.Nonsingular u' w')
    (hx : Rs ψ x u) (hy : Rs ψ y w) (hx' : Rs ψ x' u') (hy' : Rs ψ y' w') :
    (WeierstrassCurve.Affine.Point.some x y h + .some x' y' h' = 0 ∧
      WeierstrassCurve.Affine.Point.some u w hn + .some u' w' hn' = 0) ∨
    (∃ x3 y3 h3, WeierstrassCurve.Affine.Point.some x y h + .some x' y' h' = .some x3 y3 h3 ∧
      (∀ s, ¬ Rs ψ x3 s) ∧ WeierstrassCurve.Affine.Point.some u w hn + .some u' w' hn' = 0) ∨
    (∃ x3 y3 h3 u3 w3 hn3,
      WeierstrassCurve.Affine.Point.some x y h + .some x' y' h' = .some x3 y3 h3 ∧
      Rs ψ x3 u3 ∧ Rs ψ y3 w3 ∧
      WeierstrassCurve.Affine.Point.some u w hn + .some u' w' hn' = .some u3 w3 hn3) := by
  have hNeg : Rs ψ (E.negY x' y') (F.negY u' w') := rSub (rSub (rNeg hy') (rMul c1 hx')) c3
  have hDn : Rs ψ (y - E.negY x' y') (w - F.negY u' w') := rSub hy hNeg
  have hN : Rs ψ (x ^ 2 + x * x' + x' ^ 2 + E.a₂ * (x + x') + E.a₄ - E.a₁ * y)
      (u ^ 2 + u * u' + u' ^ 2 + F.a₂ * (u + u') + F.a₄ - F.a₁ * w) :=
    rSub (rAdd (rAdd (rAdd (rAdd (rSq hx) (rMul hx hx')) (rSq hx')) (rMul c2 (rAdd hx hx'))) c4)
      (rMul c1 hy)
  have key : ∀ l, Rs ψ (E.slope x x' y y') l → l = F.slope u u' w w' →
      ∀ hxy : ¬(x = x' ∧ y = E.negY x' y'), ∀ huv : ¬(u = u' ∧ w = F.negY u' w'),
      ∃ x3 y3 h3 u3 w3 hn3,
        WeierstrassCurve.Affine.Point.some x y h + .some x' y' h' = .some x3 y3 h3 ∧
        Rs ψ x3 u3 ∧ Rs ψ y3 w3 ∧
        WeierstrassCurve.Affine.Point.some u w hn + .some u' w' hn' = .some u3 w3 hn3 := by
    intro l hl hl' hxy huv
    subst hl'
    have hX : Rs ψ (E.addX x x' (E.slope x x' y y')) (F.addX u u' (F.slope u u' w w')) :=
      rSub (rSub (rSub (rAdd (rSq hl) (rMul c1 hl)) c2) hx) hx'
    have hnA : Rs ψ (E.negAddY x x' y (E.slope x x' y y')) (F.negAddY u u' w (F.slope u u' w w')) :=
      rAdd (rMul hl (rSub hX hx)) hy
    have hY : Rs ψ (E.addY x x' y (E.slope x x' y y')) (F.addY u u' w (F.slope u u' w w')) :=
      rSub (rSub (rNeg hnA) (rMul c1 hX)) c3
    exact ⟨_, _, WeierstrassCurve.Affine.nonsingular_add h h' hxy, _, _,
      WeierstrassCurve.Affine.nonsingular_add hn hn' huv,
      WeierstrassCurve.Affine.Point.add_some hxy, hX, hY,
      WeierstrassCurve.Affine.Point.add_some huv⟩
  by_cases huv : u = u' ∧ w = F.negY u' w'
  · have hD := WeierstrassCurve.Affine.Point.add_of_Y_eq (h₁ := hn) (h₂ := hn') huv.1 huv.2
    by_cases hxy : x = x' ∧ y = E.negY x' y'
    · exact Or.inl ⟨WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2, hD⟩
    · refine Or.inr (Or.inl ⟨_, _, WeierstrassCurve.Affine.nonsingular_add h h' hxy,
        WeierstrassCurve.Affine.Point.add_some hxy, ?_, hD⟩)
      have hlam : ∀ l, ¬ Rs ψ (E.slope x x' y y') l := by
        intro l hl
        obtain ⟨hu, hw⟩ := huv
        by_cases hww : w = w'
        · have h1 := rMul hl hDn
          rw [slope_mul E h.1 h'.1 hxy] at h1
          have e := rUniq h1 hN
          subst hu hww
          have e0 : w - F.negY u w = 0 := sub_eq_zero.mpr hw
          rw [e0, mul_zero] at e
          rcases (WeierstrassCurve.Affine.nonsingular_iff' _ _).mp hn with ⟨-, hne | hne⟩
          · exact hne (by linear_combination e)
          · simp only [WeierstrassCurve.Affine.negY] at hw
            exact hne (by linear_combination hw)
        · have hx0 : x ≠ x' := by
            intro e
            have hyy := WeierstrassCurve.Affine.Y_eq_of_Y_ne h.1 h'.1 e (fun e' => hxy ⟨e, e'⟩)
            subst e hyy
            exact hww (rUniq hy hy')
          have h1 := rMul hl (rSub hx hx')
          rw [WeierstrassCurve.Affine.slope_of_X_ne hx0,
            div_mul_cancel₀ _ (sub_ne_zero.mpr hx0)] at h1
          have e := rUniq h1 (rSub hy hy')
          rw [hu, sub_self, mul_zero] at e
          exact hww (sub_eq_zero.mp e.symm)
      intro s hs
      have hc : E.addX x x' (E.slope x x' y y') + E.a₂ + x + x' ∈ Rg ψ :=
        ⟨_, rAdd (rAdd (rAdd hs c2) hx) hx'⟩
      have hm := quad_mem ψ (⟨_, c1⟩ : E.a₁ ∈ Rg ψ) hc
        (l := E.slope x x' y y') (by simp only [WeierstrassCurve.Affine.addX]; ring)
      obtain ⟨l, hl⟩ := hm
      exact hlam l hl
  · by_cases hu : u = u'
    · have hw : w ≠ F.negY u' w' := fun e => huv ⟨hu, e⟩
      have hww : w = w' := WeierstrassCurve.Affine.Y_eq_of_Y_ne hn.1 hn'.1 hu hw
      have hne : w - F.negY u' w' ≠ 0 := sub_ne_zero.mpr hw
      have hxy : ¬(x = x' ∧ y = E.negY x' y') := by
        rintro ⟨-, e⟩
        have h0 : Rs ψ (y - E.negY x' y') 0 := by
          rw [e, sub_self]; exact ⟨0, 1, by simp, by simp, by simp⟩
        exact hne (rUniq hDn h0)
      have hm := slope_mul E h.1 h'.1 hxy
      have hDn0 : y - E.negY x' y' ≠ 0 := by
        intro e
        have h0 : Rs ψ (y - E.negY x' y') 0 := by
          rw [e]; exact ⟨0, 1, by simp, by simp, by simp⟩
        exact hne (rUniq hDn h0)
      have hl : Rs ψ (E.slope x x' y y')
          ((u ^ 2 + u * u' + u' ^ 2 + F.a₂ * (u + u') + F.a₄ - F.a₁ * w) / (w - F.negY u' w')) := by
        have := rDiv hN hDn hne
        rwa [← hm, mul_div_cancel_right₀ _ hDn0] at this
      refine Or.inr (Or.inr (key _ hl ?_ hxy huv))
      subst hu hww
      rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hw]
      congr 1
      ring
    · have hx0 : x ≠ x' := fun e => hu (rUniq (e ▸ hx) hx')
      have hl : Rs ψ (E.slope x x' y y') ((w - w') / (u - u')) := by
        rw [WeierstrassCurve.Affine.slope_of_X_ne hx0]
        exact rDiv (rSub hy hy') (rSub hx hx') (sub_ne_zero.mpr hu)
      refine Or.inr (Or.inr (key _ hl ?_ (fun e => hx0 e.1) huv))
      rw [WeierstrassCurve.Affine.slope_of_X_ne hu]

end

open scoped Classical
open WeierstrassCurve IsDedekindDomain NumberField Rat.HeightOneSpectrum

theorem solution : OMA.C_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro v Q ψ hQ W D hW k cres c1 c2 c3 c4 c6 res X Y ns G I r r0 hr P P' hG hG' hI hI'
  let L := AlgebraicClosure ℚ
  let K := AlgebraicClosure k
  let p := primesEquiv v
  have fact : Fact p.val.Prime := ⟨p.property⟩
  let e := IsLocalRing.ResidueField.mapAlgEquiv
    (adicCompletionIntegers.padicIntEquiv v).toAlgEquiv
  let e' := e.toRingEquiv.trans (PadicInt.residueField (p := p.val))
  have ne (d : ℤ) (hd : ¬ (p.val : ℤ) ∣ d) : ψ (d : integralClosure ℤ L) ≠ 0 := by
    rw [map_intCast]
    intro h0
    have h1 : algebraMap k K (d : k) = 0 := by rw [map_intCast]; exact h0
    have h2 : (d : k) = 0 := (algebraMap k K).injective (by rw [h1, map_zero])
    have h3 : e' (d : k) = 0 := by rw [h2, map_zero]
    rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at h3
    exact hd h3
  have conv (z : L) (t : K) (h : res z t) : Rs ψ z t := by
    obtain ⟨a, b, hb, h1, h2⟩ := h
    exact ⟨a, b, fun h0 => hb (by rw [← hQ]; exact h0), h1, h2⟩
  have unconv (z : L) (t : K) (h : Rs ψ z t) : res z t := by
    obtain ⟨a, b, hb, h1, h2⟩ := h
    exact ⟨a, b, fun h0 => hb (by rw [← hQ] at h0; exact h0), h1, h2⟩
  have cst (z : ℚ) (t : k) (h : cres z t) :
      ∃ a b : integralClosure ℤ L, ψ b ≠ 0 ∧ b.val * algebraMap ℚ L z = a.val ∧
        ψ a = ψ b * algebraMap k K t := by
    obtain ⟨n, d, hd, h1, h2⟩ := h
    refine ⟨(n : integralClosure ℤ L), (d : integralClosure ℤ L), ne d hd, ?_, ?_⟩
    · simp only [SubringClass.coe_intCast]
      rw [← map_intCast (algebraMap ℚ L), ← map_intCast (algebraMap ℚ L), ← map_mul, h1]
    · rw [map_intCast, map_intCast, ← map_intCast (algebraMap k K),
        ← map_intCast (algebraMap k K), ← map_mul, h2]
  obtain ⟨x, y, h, u, w, rfl, hu, hw⟩ := hI
  obtain ⟨x', y', h', u', w', rfl, hu', hw'⟩ := hI'
  have hn := hG x y h u w rfl hu hw
  have hn' := hG' x' y' h' u' w' rfl hu' hw'
  obtain ⟨_, e1⟩ := (hr _ x y h rfl).1 u w hu hw hn
  obtain ⟨_, e2⟩ := (hr _ x' y' h' rfl).1 u' w' hu' hw' hn'
  rw [e1, e2]
  rcases core ψ (W.toAffine.baseChange L) (D.toAffine.baseChange K) (cst _ _ c1) (cst _ _ c2)
      (cst _ _ c3) (cst _ _ c4) h h' hn hn' (conv _ _ hu) (conv _ _ hw) (conv _ _ hu')
      (conv _ _ hw') with
    ⟨hz, hD⟩ | ⟨x3, y3, h3, hz, hnot, hD⟩ | ⟨x3, y3, h3, u3, w3, hn3, hz, hx3, hy3, hD⟩
  · rw [hz, hD]
    refine ⟨?_, r0⟩
    intro _ _ _ _ _ he
    cases he
  · rw [hz, hD]
    refine ⟨?_, (hr _ x3 y3 h3 rfl).2 (fun s t hst => hnot s (conv _ _ hst.1))⟩
    intro _ _ _ _ _ he ha
    cases he
    exact absurd (conv _ _ ha) (hnot _)
  · rw [hz, hD]
    refine ⟨?_, ?_⟩
    · intro _ _ _ _ _ he ha hb
      cases he
      obtain rfl := rUniq (conv _ _ ha) hx3
      obtain rfl := rUniq (conv _ _ hb) hy3
      exact hn3
    · obtain ⟨_, e3⟩ := (hr _ x3 y3 h3 rfl).1 u3 w3 (unconv _ _ hx3) (unconv _ _ hy3) hn3
      exact e3

end OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1

theorem _root_.OMA.S_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1 : OMA.C_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1.solution

-- ===== reduction HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H2.R1.H3.R1.H1.R1.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1 =====
-- Reduction HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H2.R1.H3.R1.H1.R1.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1 of step HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H2.R1.H3.R1.H1.R1.H2.R1.H3.R1.H1.R1.H2.R1
-- Credit: @drdedge

/-!
# The kernel case, split into algebra and geometry

The first hypothesis is pure commutative algebra: a number that has no residue at `Q`
has an inverse with residue zero, so the elements with residues form a valuation ring.
The second is the curve computation, stated with that property available: translating
a good point by a nonzero point that is not integral keeps it good and does not change
its reduction. The theorem `main` handles the cases where either point is the origin
and feeds the first hypothesis into the second.
-/

namespace OMA.C_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1

open scoped Classical
open WeierstrassCurve IsDedekindDomain NumberField Rat.HeightOneSpectrum

/-- A number with no residue has an inverse whose residue is zero. -/
def H1 : Prop :=
  ∀ (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)))
    (ψ : integralClosure ℤ (AlgebraicClosure ℚ) →+*
      AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))),
    RingHom.ker ψ = Q →
    let res := fun (z : AlgebraicClosure ℚ)
        (u : AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) =>
      ∃ a b : integralClosure ℤ (AlgebraicClosure ℚ), b ∉ Q ∧ b.val * z = a.val ∧ ψ a = ψ b * u
    ∀ z, (∀ u, ¬ res z u) → res z⁻¹ 0

/-- Given that property, translation by a nonzero non-integral point keeps a nonzero
good point good, and reduction is additive there. -/
def H2 : Prop :=
  ∀ (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)))
    (ψ : integralClosure ℤ (AlgebraicClosure ℚ) →+*
      AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))),
    RingHom.ker ψ = Q →
    ∀ (W : WeierstrassCurve ℚ) (D : WeierstrassCurve (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))),
    W.IsElliptic →
    let k := IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)
    let cres := fun (z : ℚ) (u : k) =>
      ∃ a b : ℤ, ¬ ((primesEquiv v).val : ℤ) ∣ b ∧ b * z = a ∧ (a : k) = b * u
    cres W.a₁ D.a₁ → cres W.a₂ D.a₂ → cres W.a₃ D.a₃ → cres W.a₄ D.a₄ → cres W.a₆ D.a₆ →
    let res := fun (z : AlgebraicClosure ℚ) (u : AlgebraicClosure k) =>
      ∃ a b : integralClosure ℤ (AlgebraicClosure ℚ), b ∉ Q ∧ b.val * z = a.val ∧ ψ a = ψ b * u
    (∀ z, (∀ u, ¬ res z u) → res z⁻¹ 0) →
    let X := (W.toAffine.baseChange (AlgebraicClosure ℚ)).Point
    let Y := (D.toAffine.baseChange (AlgebraicClosure k)).Point
    let ns := (D.toAffine.baseChange (AlgebraicClosure k)).Nonsingular
    let G := fun P : X => ∀ x y h u w, P = Affine.Point.some x y h → res x u → res y w → ns u w
    let I := fun P : X => ∃ x y h u w, P = Affine.Point.some x y h ∧ res x u ∧ res y w
    ∀ r : X → Y, r 0 = 0 → (∀ (P : X) x y h, P = Affine.Point.some x y h →
      (∀ u w, res x u → res y w → ns u w → ∃ hn, r P = Affine.Point.some u w hn) ∧
      ((∀ u w, ¬ (res x u ∧ res y w)) → r P = 0)) →
    ∀ P P', P ≠ 0 → P' ≠ 0 → G P → G P' → ¬ I P → G (P + P') ∧ r (P + P') = r P + r P'

theorem main : H1 → H2 → OMA.C_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro hV hT v Q ψ hQ W D hW k cres c1 c2 c3 c4 c6 res X Y ns G I r r0 hr P P' hP hP' hI
  by_cases h0 : P = 0
  · subst h0
    rw [zero_add, r0, zero_add]
    exact ⟨hP', rfl⟩
  by_cases h0' : P' = 0
  · subst h0'
    rw [add_zero, r0, add_zero]
    exact ⟨hP, rfl⟩
  exact hT v Q ψ hQ W D hW c1 c2 c3 c4 c6 (hV v Q ψ hQ) r r0 hr P P' h0 h0' hP hP' hI

end OMA.C_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1

-- ===== proof HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H2.R1.H3.R1.H1.R1.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H1 =====
-- Proof of HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H2.R1.H3.R1.H1.R1.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H1
-- Credit: @drdedge

namespace OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1

open NumberField IntermediateField

/-- The general statement: for any ring map `ψ` from the algebraic integers to a field, an
algebraic number with no residue has an inverse with residue zero. It goes through the number
field `ℚ⟮z⟯`, whose ring of integers localised at the prime under `ker ψ` is a discrete
valuation ring, hence a valuation ring. -/
theorem inv_res_zero {F : Type*} [Field F]
    (ψ : integralClosure ℤ (AlgebraicClosure ℚ) →+* F) (z : AlgebraicClosure ℚ)
    (hz : ∀ u : F, ¬ ∃ a b : integralClosure ℤ (AlgebraicClosure ℚ),
      ψ b ≠ 0 ∧ b.val * z = a.val ∧ ψ a = ψ b * u) :
    ∃ a b : integralClosure ℤ (AlgebraicClosure ℚ),
      ψ b ≠ 0 ∧ b.val * z⁻¹ = a.val ∧ ψ a = ψ b * 0 := by
  classical
  have mkres : ∀ a b : integralClosure ℤ (AlgebraicClosure ℚ),
      ψ b ≠ 0 → b.val * z = a.val → False := fun a b hb h =>
    hz (ψ a / ψ b) ⟨a, b, hb, h, by field_simp⟩
  by_cases z0 : z = 0
  · exact (mkres 0 1 (by simp) (by simp [z0])).elim
  have hzalg : IsAlgebraic ℚ z := (AlgebraicClosure.isAlgebraic (k := ℚ)).isAlgebraic z
  have hzZ : IsAlgebraic ℤ z :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ (AlgebraicClosure ℚ)).mpr hzalg
  obtain ⟨y, hy0, hyint⟩ := hzZ.exists_integral_multiple
  rw [zsmul_eq_mul] at hyint
  let K : IntermediateField ℚ (AlgebraicClosure ℚ) := ℚ⟮z⟯
  have : FiniteDimensional ℚ K := adjoin.finiteDimensional hzalg.isIntegral
  have : NumberField K := ⟨⟩
  have hmem : (y : AlgebraicClosure ℚ) * z ∈ K :=
    K.mul_mem (K.intCast_mem y) (mem_adjoin_simple_self ℚ z)
  have hKint : IsIntegral ℤ (⟨_, hmem⟩ : K) := by
    rw [← isIntegral_algebraMap_iff (A := K) (B := AlgebraicClosure ℚ)
      (algebraMap K (AlgebraicClosure ℚ)).injective]
    exact hyint
  let c : 𝓞 K := ⟨⟨_, hmem⟩, hKint⟩
  let d : 𝓞 K := (y : 𝓞 K)
  let f : 𝓞 K →+* AlgebraicClosure ℚ :=
    (algebraMap K (AlgebraicClosure ℚ)).comp (algebraMap (𝓞 K) K)
  have hf : ∀ x, f x ∈ integralClosure ℤ (AlgebraicClosure ℚ) := fun x =>
    (isIntegral_algebraMap_iff (A := K) (B := AlgebraicClosure ℚ)
      (algebraMap K (AlgebraicClosure ℚ)).injective).mpr x.2
  let ι : 𝓞 K →+* integralClosure ℤ (AlgebraicClosure ℚ) := f.codRestrict _ hf
  have hιv : ∀ x, (ι x).val = f x := fun _ => rfl
  have hfc : f c = y * z := rfl
  have hfd : f d = y := map_intCast f y
  let P : Ideal (𝓞 K) := RingHom.ker (ψ.comp ι)
  have hPmem : ∀ x, x ∈ P ↔ ψ (ι x) = 0 := fun x => RingHom.mem_ker
  by_cases hP0 : P = ⊥
  · exfalso
    refine mkres ⟨_, hyint⟩ (ι d) ?_ ?_
    · intro h
      have : d ∈ P := (hPmem d).mpr h
      rw [hP0, Ideal.mem_bot] at this
      exact hy0 (Int.cast_eq_zero.mp this)
    · rw [hιv, hfd]
  have hPp : P.IsPrime := RingHom.ker_isPrime _
  let L := Localization.AtPrime P
  have : IsDomain L :=
    IsLocalization.isDomain_localization (Ideal.primeCompl_le_nonZeroDivisors P)
  have : IsDiscreteValuationRing L :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 K) hP0 L
  have hinj : Function.Injective (algebraMap (𝓞 K) L) :=
    IsLocalization.injective L (Ideal.primeCompl_le_nonZeroDivisors P)
  have hs0 : ∀ s : P.primeCompl, ψ (ι s) ≠ 0 := fun s h => s.2 ((hPmem s).mpr h)
  have hy' : (y : AlgebraicClosure ℚ) ≠ 0 := by exact_mod_cast hy0
  obtain ⟨t, ht | ht⟩ := ValuationRing.cond (algebraMap (𝓞 K) L c) (algebraMap (𝓞 K) L d)
  · -- `d = c t`, so `z⁻¹` has a residue
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl t
    rw [← IsLocalization.mk'_one (M := P.primeCompl) L c, ← IsLocalization.mk'_mul, one_mul,
      IsLocalization.mk'_eq_iff_eq_mul, ← map_mul] at ht
    have e := congrArg f (hinj ht)
    rw [map_mul, map_mul, hfc, hfd] at e
    have e1 : z * f a = f s := mul_left_cancel₀ hy' (by linear_combination e)
    have e' : f s * z⁻¹ = f a := by
      rw [← e1, mul_comm z, mul_assoc, mul_inv_cancel₀ z0, mul_one]
    by_cases ha : ψ (ι a) = 0
    · exact ⟨ι a, ι s, hs0 s, by rw [hιv, hιv, e'], by rw [ha, mul_zero]⟩
    · exfalso
      refine mkres (ι s) (ι a) ha ?_
      rw [hιv, hιv, mul_comm, e1]
  · -- `c = d t`, so `z` has a residue
    exfalso
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl t
    rw [← IsLocalization.mk'_one (M := P.primeCompl) L d, ← IsLocalization.mk'_mul, one_mul,
      IsLocalization.mk'_eq_iff_eq_mul, ← map_mul] at ht
    have e := congrArg f (hinj ht)
    rw [map_mul, map_mul, hfc, hfd] at e
    refine mkres (ι a) (ι s) (hs0 s) ?_
    rw [hιv, hιv]
    apply mul_left_cancel₀ hy'
    linear_combination -e

end OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1

theorem _root_.OMA.S_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1 : OMA.C_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro v Q ψ hQ res z hz
  have hb : ∀ b, b ∉ Q ↔ ψ b ≠ 0 := fun b => by rw [← hQ, RingHom.mem_ker]
  obtain ⟨a, b, h1, h2, h3⟩ := OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1.inv_res_zero ψ z (fun u ⟨a, b, h1, h2, h3⟩ =>
    hz u ⟨a, b, (hb b).mpr h1, h2, h3⟩)
  exact ⟨a, b, (hb b).mpr h1, h2, h3⟩

-- ===== reduction HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H2.R1.H3.R1.H1.R1.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1 =====
-- Reduction HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H2.R1.H3.R1.H1.R1.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1 of step HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H2.R1.H3.R1.H1.R1.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1
-- Credit: @drdedge

/-!
# Translation by a kernel point, split by the second point

Call a point of `W` over `ℚ̄` integral when both coordinates have residues at `Q`. The
first hypothesis says the nonzero points that are not integral, with the origin, are
closed under addition. The second says that adding a nonzero non-integral point to a
nonzero integral point with nonsingular residue `(u, w)` gives an integral point whose
residues are exactly `(u, w)`. The theorem `main` splits on whether the second point is
integral and reads off goodness and additivity of reduction in both cases.
-/

namespace OMA.C_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1

open scoped Classical
open WeierstrassCurve IsDedekindDomain NumberField Rat.HeightOneSpectrum

/-- Nonzero non-integral points are closed under addition (the sum may be `0`). -/
def H1 : Prop :=
  ∀ (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)))
    (ψ : integralClosure ℤ (AlgebraicClosure ℚ) →+*
      AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))),
    RingHom.ker ψ = Q →
    ∀ (W : WeierstrassCurve ℚ) (D : WeierstrassCurve (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))),
    W.IsElliptic →
    let k := IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)
    let cres := fun (z : ℚ) (u : k) =>
      ∃ a b : ℤ, ¬ ((primesEquiv v).val : ℤ) ∣ b ∧ b * z = a ∧ (a : k) = b * u
    cres W.a₁ D.a₁ → cres W.a₂ D.a₂ → cres W.a₃ D.a₃ → cres W.a₄ D.a₄ → cres W.a₆ D.a₆ →
    let res := fun (z : AlgebraicClosure ℚ) (u : AlgebraicClosure k) =>
      ∃ a b : integralClosure ℤ (AlgebraicClosure ℚ), b ∉ Q ∧ b.val * z = a.val ∧ ψ a = ψ b * u
    (∀ z, (∀ u, ¬ res z u) → res z⁻¹ 0) →
    let X := (W.toAffine.baseChange (AlgebraicClosure ℚ)).Point
    let I := fun P : X => ∃ x y h u w, P = Affine.Point.some x y h ∧ res x u ∧ res y w
    ∀ P P' : X, P ≠ 0 → P' ≠ 0 → ¬ I P → ¬ I P' → ¬ I (P + P')

/-- Adding a nonzero non-integral point to an integral point with nonsingular residue
`(u, w)` gives an integral point whose only residues are `(u, w)`. -/
def H2 : Prop :=
  ∀ (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)))
    (ψ : integralClosure ℤ (AlgebraicClosure ℚ) →+*
      AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))),
    RingHom.ker ψ = Q →
    ∀ (W : WeierstrassCurve ℚ) (D : WeierstrassCurve (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))),
    W.IsElliptic →
    let k := IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)
    let cres := fun (z : ℚ) (u : k) =>
      ∃ a b : ℤ, ¬ ((primesEquiv v).val : ℤ) ∣ b ∧ b * z = a ∧ (a : k) = b * u
    cres W.a₁ D.a₁ → cres W.a₂ D.a₂ → cres W.a₃ D.a₃ → cres W.a₄ D.a₄ → cres W.a₆ D.a₆ →
    let res := fun (z : AlgebraicClosure ℚ) (u : AlgebraicClosure k) =>
      ∃ a b : integralClosure ℤ (AlgebraicClosure ℚ), b ∉ Q ∧ b.val * z = a.val ∧ ψ a = ψ b * u
    (∀ z, (∀ u, ¬ res z u) → res z⁻¹ 0) →
    let X := (W.toAffine.baseChange (AlgebraicClosure ℚ)).Point
    let ns := (D.toAffine.baseChange (AlgebraicClosure k)).Nonsingular
    let I := fun P : X => ∃ x y h u w, P = Affine.Point.some x y h ∧ res x u ∧ res y w
    ∀ P P' : X, P ≠ 0 → ¬ I P → ∀ x₂ y₂ h₂ u₂ w₂, P' = Affine.Point.some x₂ y₂ h₂ →
      res x₂ u₂ → res y₂ w₂ → ns u₂ w₂ →
      ∃ x₃ y₃ h₃, P + P' = Affine.Point.some x₃ y₃ h₃ ∧ res x₃ u₂ ∧ res y₃ w₂ ∧
        ∀ u w, res x₃ u → res y₃ w → u = u₂ ∧ w = w₂

theorem main : H1 → H2 → OMA.C_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro hK1 hK2 v Q ψ hQ W D hW k cres c1 c2 c3 c4 c6 res hV X Y ns G I r r0 hr
    P P' hP hP' GP GP' hIP
  have rz : ∀ R : X, ¬ I R → r R = 0 := by
    intro R hR
    rcases R with _ | ⟨x, y, h⟩
    · exact r0
    · exact (hr _ x y h rfl).2 (fun u w ⟨a, b⟩ => hR ⟨x, y, h, u, w, rfl, a, b⟩)
  by_cases hI' : I P'
  · obtain ⟨x₂, y₂, h₂, u₂, w₂, e, ru, rw'⟩ := hI'
    have ns2 : ns u₂ w₂ := GP' x₂ y₂ h₂ u₂ w₂ e ru rw'
    obtain ⟨x₃, y₃, h₃, e₃, r3u, r3w, uniq⟩ :=
      hK2 v Q ψ hQ W D hW c1 c2 c3 c4 c6 hV P P' hP hIP x₂ y₂ h₂ u₂ w₂ e ru rw' ns2
    refine ⟨?_, ?_⟩
    · intro x y h u w e' ru' rw''
      rw [e₃] at e'
      injection e' with ex ey
      subst ex
      subst ey
      obtain ⟨rfl, rfl⟩ := uniq u w ru' rw''
      exact ns2
    · obtain ⟨hn, e1⟩ := (hr _ x₃ y₃ h₃ e₃).1 u₂ w₂ r3u r3w ns2
      obtain ⟨hn', e2⟩ := (hr _ x₂ y₂ h₂ e).1 u₂ w₂ ru rw' ns2
      rw [e1, e2, rz P hIP, zero_add]
  · have hIs : ¬ I (P + P') := hK1 v Q ψ hQ W D hW c1 c2 c3 c4 c6 hV P P' hP hP' hIP hI'
    refine ⟨?_, ?_⟩
    · intro x y h u w e ru rw'
      exact absurd ⟨x, y, h, u, w, e, ru, rw'⟩ hIs
    · rw [rz _ hIs, rz P hIP, rz P' hI', add_zero]

end OMA.C_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- ===== proof HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H2.R1.H3.R1.H1.R1.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1 =====
-- Proof of HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H2.R1.H3.R1.H1.R1.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @drdedge

/-!
# Non-integral points are closed under addition

Suppose `P` and `P'` are non-integral and `P + P'` is integral. The translation lemma (the
sum of a non-integral point and an integral point is integral) applied to `-P`, which is
non-integral, and `P + P'` shows that `P'` is integral, a contradiction. The translation lemma
is proved as in the sibling hypothesis: on the line `x = μ y + c` through the points, `μ` has
residue zero, `μ³ y₁` has residue one, and Vieta's formulas place the third root.
-/

namespace OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1

section
open scoped Classical

variable {L K : Type} [Field L] [Field K] (ψ : integralClosure ℤ L →+* K)

/-- `z` has residue `u`. -/
def Rs (z : L) (u : K) : Prop :=
  ∃ a b : integralClosure ℤ L, ψ b ≠ 0 ∧ b.val * z = a.val ∧ ψ a = ψ b * u

variable {ψ}

lemma rAdd {z z' : L} {u u' : K} (h : Rs ψ z u) (h' : Rs ψ z' u') : Rs ψ (z + z') (u + u') := by
  obtain ⟨a, b, hb, e, f⟩ := h
  obtain ⟨a', b', hb', e', f'⟩ := h'
  refine ⟨a * b' + a' * b, b * b', by rw [map_mul]; exact mul_ne_zero hb hb', ?_, ?_⟩
  · simp only [Subalgebra.coe_add, Subalgebra.coe_mul]
    linear_combination b'.val * e + b.val * e'
  · simp only [map_add, map_mul]
    linear_combination ψ b' * f + ψ b * f'

lemma rMul {z z' : L} {u u' : K} (h : Rs ψ z u) (h' : Rs ψ z' u') : Rs ψ (z * z') (u * u') := by
  obtain ⟨a, b, hb, e, f⟩ := h
  obtain ⟨a', b', hb', e', f'⟩ := h'
  refine ⟨a * a', b * b', by rw [map_mul]; exact mul_ne_zero hb hb', ?_, ?_⟩
  · simp only [Subalgebra.coe_mul]
    linear_combination (b'.val * z') * e + a.val * e'
  · simp only [map_mul]
    linear_combination ψ a' * f + (ψ b * u) * f'

lemma rNeg {z : L} {u : K} (h : Rs ψ z u) : Rs ψ (-z) (-u) := by
  obtain ⟨a, b, hb, e, f⟩ := h
  refine ⟨-a, b, hb, ?_, ?_⟩
  · simp only [Subalgebra.coe_neg]
    linear_combination -e
  · rw [map_neg]
    linear_combination -f

lemma rUniq {z : L} {u u' : K} (h : Rs ψ z u) (h' : Rs ψ z u') : u = u' := by
  obtain ⟨a, b, hb, e, f⟩ := h
  obtain ⟨a', b', hb', e', f'⟩ := h'
  have hB : a * b' = b * a' := Subtype.ext (by
    simp only [Subalgebra.coe_mul]
    linear_combination b'.val * e.symm - b.val * e'.symm)
  have hK := congrArg ψ hB
  simp only [map_mul] at hK
  have : ψ b * ψ b' * (u - u') = 0 := by linear_combination (-ψ b') * f + ψ b * f' + hK
  rcases mul_eq_zero.mp this with h0 | h0
  · exact absurd h0 (mul_ne_zero hb hb')
  · exact sub_eq_zero.mp h0

lemma rEq {z z' : L} {u u' : K} (h : Rs ψ z u) (hz : z = z') (hu : u = u') : Rs ψ z' u' :=
  hz ▸ hu ▸ h

lemma rInt (n : ℤ) : Rs ψ (n : L) (n : K) :=
  ⟨n, 1, by simp, by simp, by simp⟩

lemma r0 : Rs ψ (0 : L) (0 : K) := rEq (rInt 0) (by simp) (by simp)
lemma r1 : Rs ψ (1 : L) (1 : K) := rEq (rInt 1) (by simp) (by simp)

lemma rSub {z z' : L} {u u' : K} (h : Rs ψ z u) (h' : Rs ψ z' u') : Rs ψ (z - z') (u - u') :=
  rEq (rAdd h (rNeg h')) (sub_eq_add_neg _ _).symm (sub_eq_add_neg _ _).symm

lemma rPow {z : L} {u : K} (h : Rs ψ z u) (n : ℕ) : Rs ψ (z ^ n) (u ^ n) := by
  induction n with
  | zero => exact rEq r1 (by simp) (by simp)
  | succ n ih => exact rEq (rMul ih h) (pow_succ _ _).symm (pow_succ _ _).symm

lemma rZeroNe {z : L} {u : K} (h : Rs ψ z u) (hu : u ≠ 0) : z ≠ 0 := by
  rintro rfl
  exact hu (rUniq h r0)

lemma resRs {Q : Ideal (integralClosure ℤ L)} (hψ : RingHom.ker ψ = Q) {z : L} {u : K}
    (h : ∃ a b : integralClosure ℤ L, b ∉ Q ∧ b.val * z = a.val ∧ ψ a = ψ b * u) : Rs ψ z u := by
  obtain ⟨a, b, hb, h1, h2⟩ := h
  exact ⟨a, b, fun h0 => hb (by rw [← hψ]; exact h0), h1, h2⟩

variable (hV : ∀ z : L, (∀ u : K, ¬ Rs ψ z u) → Rs ψ z⁻¹ 0)
include hV

lemma rInv {z : L} {u : K} (h : Rs ψ z u) (hu : u ≠ 0) : Rs ψ z⁻¹ u⁻¹ := by
  have hz := rZeroNe h hu
  by_cases hw : ∃ w, Rs ψ z⁻¹ w
  · obtain ⟨w, hw⟩ := hw
    have h1 : u * w = 1 := rUniq (rEq (rMul h hw) (mul_inv_cancel₀ hz) rfl) r1
    have : w = u⁻¹ := eq_inv_of_mul_eq_one_right h1
    exact this ▸ hw
  · push Not at hw
    have := hV _ hw
    rw [inv_inv] at this
    exact absurd (rUniq h this) hu

lemma rDiv {z z' : L} {u u' : K} (h : Rs ψ z u) (h' : Rs ψ z' u') (hu : u' ≠ 0) :
    Rs ψ (z / z') (u / u') :=
  rEq (rMul h (rInv hV h' hu)) (div_eq_mul_inv _ _).symm (div_eq_mul_inv _ _).symm

/-- A non-integral point: `y` has no residue, nor `x`; `s = 1/y` and `t = x/y` have residue
zero, and `t ^ 3 = s * U` with `U` of residue one. -/
lemma nonint {a1 a2 a3 a4 a6 : L} {e1 e2 e3 e4 e6 : K} (q1 : Rs ψ a1 e1) (q2 : Rs ψ a2 e2)
    (q3 : Rs ψ a3 e3) (q4 : Rs ψ a4 e4) (q6 : Rs ψ a6 e6) {x y : L}
    (E : y ^ 2 + a1 * x * y + a3 * y = x ^ 3 + a2 * x ^ 2 + a4 * x + a6)
    (hn : ¬ ((∃ u, Rs ψ x u) ∧ (∃ w, Rs ψ y w))) :
    y ≠ 0 ∧ (∀ u, ¬ Rs ψ x u) ∧ (∀ w, ¬ Rs ψ y w) ∧ Rs ψ y⁻¹ 0 ∧ Rs ψ (x * y⁻¹) 0 ∧
      Rs ψ (1 + a1 * (x * y⁻¹) + a3 * y⁻¹ - a2 * (x * y⁻¹) ^ 2 - a4 * (x * y⁻¹) * y⁻¹ -
        a6 * y⁻¹ ^ 2) 1 ∧
      (x * y⁻¹) ^ 3 = y⁻¹ * (1 + a1 * (x * y⁻¹) + a3 * y⁻¹ - a2 * (x * y⁻¹) ^ 2 -
        a4 * (x * y⁻¹) * y⁻¹ - a6 * y⁻¹ ^ 2) := by
  have hy : ∀ w, ¬ Rs ψ y w := by
    intro w hw
    have hx : ∀ u, ¬ Rs ψ x u := fun u hu => hn ⟨⟨u, hu⟩, ⟨w, hw⟩⟩
    have hr := hV x hx
    have hx0 : x ≠ 0 := by rintro rfl; exact hx 0 r0
    have lhs := rAdd (rAdd (rMul (rPow hw 2) (rPow hr 3)) (rMul (rMul q1 hw) (rPow hr 2)))
        (rMul (rMul q3 hw) (rPow hr 3))
    have rhs := rAdd (rAdd (rAdd r1 (rMul q2 hr)) (rMul q4 (rPow hr 2))) (rMul q6 (rPow hr 3))
    have eq : y ^ 2 * x⁻¹ ^ 3 + a1 * y * x⁻¹ ^ 2 + a3 * y * x⁻¹ ^ 3 =
        1 + a2 * x⁻¹ + a4 * x⁻¹ ^ 2 + a6 * x⁻¹ ^ 3 := by
      field_simp
      linear_combination E
    rw [eq] at lhs
    have := rUniq lhs rhs
    simp at this
  have hy0 : y ≠ 0 := by rintro rfl; exact hy 0 r0
  have hs := hV y hy
  have ht : ∃ τ, Rs ψ (x * y⁻¹) τ := by
    by_contra hc
    push Not at hc
    have hρ := hV _ hc
    have ht0 : x * y⁻¹ ≠ 0 := by intro h; exact hc 0 (h ▸ r0)
    have hx0 : x ≠ 0 := by intro h; apply ht0; rw [h, zero_mul]
    have hρs := rMul hρ hs
    have lhs := rAdd (rAdd (rMul (rPow hρ 3) hs) (rMul (rMul q1 (rPow hρ 2)) hs))
        (rMul (rMul q3 (rPow hρ 3)) (rPow hs 2))
    have rhs := rAdd (rAdd (rAdd r1 (rMul q2 hρs)) (rMul q4 (rPow hρs 2))) (rMul q6 (rPow hρs 3))
    have eq : (x * y⁻¹)⁻¹ ^ 3 * y⁻¹ + a1 * (x * y⁻¹)⁻¹ ^ 2 * y⁻¹ +
        a3 * (x * y⁻¹)⁻¹ ^ 3 * y⁻¹ ^ 2 =
        1 + a2 * ((x * y⁻¹)⁻¹ * y⁻¹) + a4 * ((x * y⁻¹)⁻¹ * y⁻¹) ^ 2 +
          a6 * ((x * y⁻¹)⁻¹ * y⁻¹) ^ 3 := by
      field_simp
      linear_combination E
    rw [eq] at lhs
    have := rUniq lhs rhs
    simp at this
  obtain ⟨τ, hτ⟩ := ht
  have htU : (x * y⁻¹) ^ 3 = y⁻¹ * (1 + a1 * (x * y⁻¹) + a3 * y⁻¹ - a2 * (x * y⁻¹) ^ 2 -
      a4 * (x * y⁻¹) * y⁻¹ - a6 * y⁻¹ ^ 2) := by
    field_simp
    linear_combination -E
  have hUr := rSub (rSub (rSub (rAdd (rAdd r1 (rMul q1 hτ)) (rMul q3 hs)) (rMul q2 (rPow hτ 2)))
        (rMul (rMul q4 hτ) hs)) (rMul q6 (rPow hs 2))
  have hτ0 : τ = 0 := by
    have a := rPow hτ 3
    rw [htU] at a
    have := rUniq a (rMul hs hUr)
    simpa using this
  subst hτ0
  have hU : Rs ψ _ (1 : K) := rEq hUr rfl (by ring)
  have hx : ∀ u, ¬ Rs ψ x u := by
    intro u hu
    have e : (1 + a1 * (x * y⁻¹) + a3 * y⁻¹ - a2 * (x * y⁻¹) ^ 2 - a4 * (x * y⁻¹) * y⁻¹ -
        a6 * y⁻¹ ^ 2) = x ^ 3 * y⁻¹ ^ 2 := by
      have : y⁻¹ * (1 + a1 * (x * y⁻¹) + a3 * y⁻¹ - a2 * (x * y⁻¹) ^ 2 - a4 * (x * y⁻¹) * y⁻¹ -
          a6 * y⁻¹ ^ 2) = y⁻¹ * (x ^ 3 * y⁻¹ ^ 2) := by
        rw [← htU]; ring
      exact mul_left_cancel₀ (inv_ne_zero hy0) this
    have := rUniq hU (rEq (rMul (rPow hu 3) (rPow hs 2)) e.symm rfl)
    simp at this
  exact ⟨hy0, hx, hy, hs, hτ, hU, htU⟩

/-- Adding a non-integral point to an integral point `(x2, y2)` (with distinct `x`) gives a
point with the same residues. -/
lemma key {a1 a2 a3 a4 a6 : L} {e1 e2 e3 e4 e6 : K} (q1 : Rs ψ a1 e1) (q2 : Rs ψ a2 e2)
    (q3 : Rs ψ a3 e3) (q4 : Rs ψ a4 e4) (q6 : Rs ψ a6 e6) {x1 y1 x2 y2 : L} {u2 w2 : K}
    (E1 : y1 ^ 2 + a1 * x1 * y1 + a3 * y1 = x1 ^ 3 + a2 * x1 ^ 2 + a4 * x1 + a6)
    (E2 : y2 ^ 2 + a1 * x2 * y2 + a3 * y2 = x2 ^ 3 + a2 * x2 ^ 2 + a4 * x2 + a6)
    (hn : ¬ ((∃ u, Rs ψ x1 u) ∧ (∃ w, Rs ψ y1 w))) (hx2 : Rs ψ x2 u2) (hy2 : Rs ψ y2 w2) :
    x1 ≠ x2 ∧
      Rs ψ (((y1 - y2) / (x1 - x2)) ^ 2 + a1 * ((y1 - y2) / (x1 - x2)) - a2 - x1 - x2) u2 ∧
      Rs ψ (-(((y1 - y2) / (x1 - x2)) * ((((y1 - y2) / (x1 - x2)) ^ 2 +
        a1 * ((y1 - y2) / (x1 - x2)) - a2 - x1 - x2) - x1) + y1) -
        a1 * (((y1 - y2) / (x1 - x2)) ^ 2 + a1 * ((y1 - y2) / (x1 - x2)) - a2 - x1 - x2) - a3)
        w2 := by
  obtain ⟨hy0, hx, hy, hs, ht, hU, htU⟩ := nonint hV q1 q2 q3 q4 q6 E1 hn
  have hx12 : x1 ≠ x2 := fun h => hx u2 (h ▸ hx2)
  have hy12 : y1 ≠ y2 := fun h => hy w2 (h ▸ hy2)
  have hdx : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx12
  have hdy : y1 - y2 ≠ 0 := sub_ne_zero.mpr hy12
  set s := y1⁻¹ with hsd
  set t := x1 * y1⁻¹ with htd
  set U := 1 + a1 * t + a3 * s - a2 * t ^ 2 - a4 * t * s - a6 * s ^ 2 with hUd
  set l := (y1 - y2) / (x1 - x2) with hl
  set μ := (x1 - x2) / (y1 - y2) with hμ
  have hden : Rs ψ (1 - y2 * s) 1 := rEq (rSub r1 (rMul hy2 hs)) rfl (by ring)
  have hden0 : (1 - y2 * s) ≠ 0 := rZeroNe hden one_ne_zero
  have hμe : μ = (t - x2 * s) / (1 - y2 * s) := by
    simp only [μ, t, s]
    field_simp
  have rμ : Rs ψ μ 0 := rEq (rDiv hV (rSub ht (rMul hx2 hs)) hden one_ne_zero) hμe.symm
    (by simp)
  set c := x2 - μ * y2 with hc
  have rc : Rs ψ c u2 := rEq (rSub hx2 (rMul rμ hy2)) rfl (by ring)
  set U' := U - 3 * t ^ 2 * x2 + 3 * t * x2 ^ 2 * s - x2 ^ 3 * s ^ 2 with hU'
  have r3 : Rs ψ (3 : L) (3 : K) := rEq (rInt 3) (by simp) (by simp)
  have rU' : Rs ψ U' 1 := rEq (rSub (rAdd (rSub hU (rMul (rMul r3 (rPow ht 2)) hx2))
    (rMul (rMul (rMul r3 ht) (rPow hx2 2)) hs)) (rMul (rPow hx2 3) (rPow hs 2))) rfl (by ring)
  set T := U' / (1 - y2 * s) ^ 3 with hT
  have rT : Rs ψ T 1 := rEq (rDiv hV rU' (rPow hden 3) (by norm_num)) rfl (by simp)
  have hT0 : T ≠ 0 := rZeroNe rT one_ne_zero
  have hTe : T = μ ^ 3 * y1 := by
    have hcube : (t - x2 * s) ^ 3 = s * U' := by
      simp only [U']; linear_combination htU
    rw [hμe, div_pow, hcube]
    simp only [T, s]
    field_simp
  set B := 1 + a1 * μ - 3 * μ ^ 2 * c - a2 * μ ^ 2 with hB
  set C := a1 * c + a3 - 3 * μ * c ^ 2 - 2 * a2 * μ * c - a4 * μ with hC
  have r2 : Rs ψ (2 : L) (2 : K) := rEq (rInt 2) (by simp) (by simp)
  have rB : Rs ψ B 1 := rEq (rSub (rSub (rAdd r1 (rMul q1 rμ)) (rMul (rMul r3 (rPow rμ 2)) rc))
    (rMul q2 (rPow rμ 2))) rfl (by ring)
  have rC : Rs ψ C (e1 * u2 + e3) := rEq (rSub (rSub (rSub (rAdd (rMul q1 rc) q3)
    (rMul (rMul r3 rμ) (rPow rc 2))) (rMul (rMul (rMul r2 q2) rμ) rc)) (rMul q4 rμ)) rfl
    (by ring)
  set g0 := C + y2 * B - μ ^ 3 * y2 ^ 2 with hg0
  have rg0 : Rs ψ g0 (e1 * u2 + e3 + w2) :=
    rEq (rSub (rAdd rC (rMul hy2 rB)) (rMul (rPow rμ 3) (rPow hy2 2))) rfl (by ring)
  set X3 := l ^ 2 + a1 * l - a2 - x1 - x2 with hX3
  set Y3 := l * (X3 - x1) + y1 with hY3
  have hμl : μ * l = 1 := by simp only [μ, l]; field_simp
  have hx1 : x1 = μ * y1 + c := by simp only [c, μ]; field_simp; ring
  -- the line `x = μ y + c` meets the curve where `F y = 0`
  have F1 : -μ ^ 3 * y1 ^ 3 + B * y1 ^ 2 + C * y1 - (c ^ 3 + a2 * c ^ 2 + a4 * c + a6) = 0 := by
    rw [hx1] at E1; simp only [B, C]; linear_combination E1
  have F2 : -μ ^ 3 * y2 ^ 3 + B * y2 ^ 2 + C * y2 - (c ^ 3 + a2 * c ^ 2 + a4 * c + a6) = 0 := by
    have hx2' : x2 = μ * y2 + c := by simp only [c]; ring
    rw [hx2'] at E2; simp only [B, C]; linear_combination E2
  have hQ : (y1 + y2) * B + C - μ ^ 3 * (y1 ^ 2 + y1 * y2 + y2 ^ 2) = 0 := by
    have : (y1 - y2) * ((y1 + y2) * B + C - μ ^ 3 * (y1 ^ 2 + y1 * y2 + y2 ^ 2)) = 0 := by
      linear_combination F1 - F2
    exact (mul_eq_zero.mp this).resolve_left hdy
  have hV3 : μ ^ 3 * (y1 + y2 + Y3) = B := by
    have hy2e : y2 = y1 - l * (x1 - x2) := by simp only [l]; field_simp; ring
    have hcl : c = x1 - μ * y1 := by rw [hx1]; ring
    simp only [Y3, X3, B, c, μ, l]
    field_simp
    ring
  have hTY : T * Y3 = -g0 := by
    rw [hTe]; simp only [g0]; linear_combination y1 * hV3 + hQ
  have hY3e : Y3 = -(g0 / T) := by field_simp; linear_combination hTY
  have rY3 : Rs ψ Y3 (-(e1 * u2 + e3 + w2)) := rEq (rNeg (rDiv hV rg0 rT one_ne_zero))
    hY3e.symm (by simp)
  have hX3e : X3 = c + μ * Y3 := by
    simp only [Y3]; linear_combination (-(X3 - x1)) * hμl + hx1
  have rX3 : Rs ψ X3 u2 := rEq (rAdd rc (rMul rμ rY3)) hX3e.symm (by ring)
  exact ⟨hx12, rX3, rEq (rSub (rSub (rNeg rY3) (rMul q1 rX3)) q3) rfl (by ring)⟩
end

open scoped Classical
open WeierstrassCurve IsDedekindDomain NumberField Rat.HeightOneSpectrum

/-- Adding a nonzero non-integral point to an integral point gives an integral point with
the same residues. -/
theorem kp : ∀ (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)))
    (ψ : integralClosure ℤ (AlgebraicClosure ℚ) →+*
      AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))),
    RingHom.ker ψ = Q →
    ∀ (W : WeierstrassCurve ℚ) (D : WeierstrassCurve (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))),
    let k := IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)
    let cres := fun (z : ℚ) (u : k) =>
      ∃ a b : ℤ, ¬ ((primesEquiv v).val : ℤ) ∣ b ∧ b * z = a ∧ (a : k) = b * u
    cres W.a₁ D.a₁ → cres W.a₂ D.a₂ → cres W.a₃ D.a₃ → cres W.a₄ D.a₄ → cres W.a₆ D.a₆ →
    let res := fun (z : AlgebraicClosure ℚ) (u : AlgebraicClosure k) =>
      ∃ a b : integralClosure ℤ (AlgebraicClosure ℚ), b ∉ Q ∧ b.val * z = a.val ∧ ψ a = ψ b * u
    (∀ z, (∀ u, ¬ res z u) → res z⁻¹ 0) →
    let X := (W.toAffine.baseChange (AlgebraicClosure ℚ)).Point
    let I := fun P : X => ∃ x y h u w, P = Affine.Point.some x y h ∧ res x u ∧ res y w
    ∀ P P' : X, P ≠ 0 → ¬ I P → ∀ x₂ y₂ h₂ u₂ w₂, P' = Affine.Point.some x₂ y₂ h₂ →
      res x₂ u₂ → res y₂ w₂ →
      ∃ x₃ y₃ h₃, P + P' = Affine.Point.some x₃ y₃ h₃ ∧ res x₃ u₂ ∧ res y₃ w₂ := by
  intro v Q ψ hψ W D k cres c1 c2 c3 c4 c6 res hV X I P P' hP hIP x₂ y₂ h₂ u₂ w₂ e ru rw'
  let L := AlgebraicClosure ℚ
  let K := AlgebraicClosure k
  let p := primesEquiv v
  let fact : Fact p.val.Prime := ⟨p.property⟩
  let eq1 := IsLocalRing.ResidueField.mapAlgEquiv
    (adicCompletionIntegers.padicIntEquiv v).toAlgEquiv
  let e' := eq1.toRingEquiv.trans (PadicInt.residueField (p := p.val))
  have ne (d : ℤ) (hd : ¬ (p.val : ℤ) ∣ d) : ψ (d : integralClosure ℤ L) ≠ 0 := by
    rw [map_intCast]
    intro h0
    have h1 : algebraMap k K (d : k) = 0 := by rw [map_intCast]; exact h0
    have h2 : (d : k) = 0 := (algebraMap k K).injective (by rw [h1, map_zero])
    have h3 : e' (d : k) = 0 := by rw [h2, map_zero]
    rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at h3
    exact hd h3
  have conv (z : L) (t : K) (h : res z t) : Rs ψ z t := by
    obtain ⟨a, b, hb, h1, h2⟩ := h
    exact ⟨a, b, fun h0 => hb (by rw [← hψ]; exact h0), h1, h2⟩
  have unconv (z : L) (t : K) (h : Rs ψ z t) : res z t := by
    obtain ⟨a, b, hb, h1, h2⟩ := h
    exact ⟨a, b, fun hm => hb (by rw [← hψ] at hm; exact hm), h1, h2⟩
  have coef0 (q : ℚ) (t : k) (h : cres q t) :
      ∃ a b : integralClosure ℤ L, ψ b ≠ 0 ∧ b.val * (algebraMap ℚ L q) = a.val ∧
        ψ a = ψ b * algebraMap k K t := by
    obtain ⟨n, d, hd, h1, h2⟩ := h
    refine ⟨(n : integralClosure ℤ L), (d : integralClosure ℤ L), ne d hd, ?_, ?_⟩
    · simp only [SubringClass.coe_intCast]
      rw [← map_intCast (algebraMap ℚ L), ← map_intCast (algebraMap ℚ L), ← map_mul, h1]
    · rw [map_intCast, map_intCast, ← map_intCast (algebraMap k K), ← map_intCast (algebraMap k K),
        ← map_mul, h2]
  have coef (q : ℚ) (t : k) (h : cres q t) : Rs ψ (algebraMap ℚ L q) (algebraMap k K t) :=
    coef0 q t h
  have hV' : ∀ z : L, (∀ u : K, ¬ Rs ψ z u) → Rs ψ z⁻¹ 0 := fun z h =>
    conv _ _ (hV z fun u hu => h u (conv _ _ hu))
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · exact absurd rfl hP
  have hn : ¬ ((∃ u, Rs ψ x₁ u) ∧ (∃ w, Rs ψ y₁ w)) := fun ⟨⟨u, hu⟩, ⟨w, hw⟩⟩ =>
    hIP ⟨x₁, y₁, h₁, u, w, rfl, unconv _ _ hu, unconv _ _ hw⟩
  have E1 := (Affine.equation_iff _ _).mp h₁.1
  have E2 := (Affine.equation_iff _ _).mp h₂.1
  simp only [Affine.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
    WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
    WeierstrassCurve.map_a₆] at E1 E2
  obtain ⟨hx12, rX, rY⟩ := key hV' (coef _ _ c1) (coef _ _ c2) (coef _ _ c3) (coef _ _ c4)
    (coef _ _ c6) E1 E2 hn (conv _ _ ru) (conv _ _ rw')
  subst e
  refine ⟨_, _, _, Affine.Point.add_of_X_ne hx12, unconv _ _ (rEq rX ?_ rfl),
    unconv _ _ (rEq rY ?_ rfl)⟩
  · simp only [Affine.addX, Affine.slope_of_X_ne hx12, Affine.baseChange,
      WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂]
    rfl
  · simp only [Affine.addY, Affine.negY, Affine.negAddY, Affine.addX, Affine.slope_of_X_ne hx12,
      Affine.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
      WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃]
    rfl

/-- The negative of a non-integral point is non-integral. -/
theorem kn : ∀ (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)))
    (ψ : integralClosure ℤ (AlgebraicClosure ℚ) →+*
      AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))),
    RingHom.ker ψ = Q →
    ∀ (W : WeierstrassCurve ℚ) (D : WeierstrassCurve (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))),
    let k := IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)
    let cres := fun (z : ℚ) (u : k) =>
      ∃ a b : ℤ, ¬ ((primesEquiv v).val : ℤ) ∣ b ∧ b * z = a ∧ (a : k) = b * u
    cres W.a₁ D.a₁ → cres W.a₃ D.a₃ →
    let res := fun (z : AlgebraicClosure ℚ) (u : AlgebraicClosure k) =>
      ∃ a b : integralClosure ℤ (AlgebraicClosure ℚ), b ∉ Q ∧ b.val * z = a.val ∧ ψ a = ψ b * u
    let X := (W.toAffine.baseChange (AlgebraicClosure ℚ)).Point
    let I := fun P : X => ∃ x y h u w, P = Affine.Point.some x y h ∧ res x u ∧ res y w
    ∀ P : X, ¬ I P → ¬ I (-P) := by
  intro v Q ψ hψ W D k cres c1 c3 res X I
  let L := AlgebraicClosure ℚ
  let K := AlgebraicClosure k
  let p := primesEquiv v
  let fact : Fact p.val.Prime := ⟨p.property⟩
  let eq1 := IsLocalRing.ResidueField.mapAlgEquiv
    (adicCompletionIntegers.padicIntEquiv v).toAlgEquiv
  let e' := eq1.toRingEquiv.trans (PadicInt.residueField (p := p.val))
  have ne (d : ℤ) (hd : ¬ (p.val : ℤ) ∣ d) : ψ (d : integralClosure ℤ L) ≠ 0 := by
    rw [map_intCast]
    intro h0
    have h1 : algebraMap k K (d : k) = 0 := by rw [map_intCast]; exact h0
    have h2 : (d : k) = 0 := (algebraMap k K).injective (by rw [h1, map_zero])
    have h3 : e' (d : k) = 0 := by rw [h2, map_zero]
    rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at h3
    exact hd h3
  have conv (z : L) (t : K) (h : res z t) : Rs ψ z t := by
    obtain ⟨a, b, hb, h1, h2⟩ := h
    exact ⟨a, b, fun h0 => hb (by rw [← hψ]; exact h0), h1, h2⟩
  have unconv (z : L) (t : K) (h : Rs ψ z t) : res z t := by
    obtain ⟨a, b, hb, h1, h2⟩ := h
    exact ⟨a, b, fun hm => hb (by rw [← hψ] at hm; exact hm), h1, h2⟩
  have coef0 (q : ℚ) (t : k) (h : cres q t) :
      ∃ a b : integralClosure ℤ L, ψ b ≠ 0 ∧ b.val * (algebraMap ℚ L q) = a.val ∧
        ψ a = ψ b * algebraMap k K t := by
    obtain ⟨n, d, hd, h1, h2⟩ := h
    refine ⟨(n : integralClosure ℤ L), (d : integralClosure ℤ L), ne d hd, ?_, ?_⟩
    · simp only [SubringClass.coe_intCast]
      rw [← map_intCast (algebraMap ℚ L), ← map_intCast (algebraMap ℚ L), ← map_mul, h1]
    · rw [map_intCast, map_intCast, ← map_intCast (algebraMap k K), ← map_intCast (algebraMap k K),
        ← map_mul, h2]
  have coef (q : ℚ) (t : k) (h : cres q t) : Rs ψ (algebraMap ℚ L q) (algebraMap k K t) :=
    coef0 q t h
  intro P hIP ⟨x, y, h, u, w, e, ru, rw'⟩
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · cases e
  · rw [Affine.Point.neg_some] at e
    injection e with ex ey
    subst ex ey
    refine hIP ⟨x₁, y₁, h₁, u, -w - algebraMap k K D.a₁ * u - algebraMap k K D.a₃, rfl, ru,
      unconv _ _ (rEq (rSub (rSub (rNeg (conv _ _ rw')) (rMul (coef _ _ c1) (conv _ _ ru)))
        (coef _ _ c3)) ?_ rfl)⟩
    exact Affine.negY_negY (W' := W.toAffine.baseChange L) x₁ y₁
end OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1

open scoped Classical in
theorem _root_.OMA.S_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1 : OMA.C_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro v Q ψ hψ W D hW k cres c1 c2 c3 c4 c6 res hV
  dsimp only
  intro P P' hP hP' hIP hIP' hS
  obtain ⟨x₃, y₃, h₃, u₃, w₃, eS, r3u, r3w⟩ := hS
  have hnP : -P ≠ 0 := by
    intro h; apply hP; rw [← neg_neg P, h]; rfl
  have hInP := OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1.kn v Q ψ hψ W D c1 c3 P hIP
  obtain ⟨x, y, h, e, ru, rw'⟩ := OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1.kp v Q ψ hψ W D c1 c2 c3 c4 c6 hV (-P) _ hnP hInP
    x₃ y₃ h₃ u₃ w₃ eS r3u r3w
  exact hIP' ⟨x, y, h, u₃, w₃, (neg_add_cancel_left P P').symm.trans e, ru, rw'⟩

-- ===== proof HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H2.R1.H3.R1.H1.R1.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2 =====
-- Proof of HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H2.R1.H3.R1.H1.R1.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @drdedge

/-!
# Translation by a kernel point

Let `P = (x₁, y₁)` be non-integral and `P' = (x₂, y₂)` integral. Then `y₁` and `x₁` have no
residue, while `s = 1/y₁` and `t = x₁/y₁` have residue zero and `t³ = s·U` with `U` of residue
one. So `x₁ ≠ x₂`, and the line through the points can be written `x = μ y + c` with `μ` of
residue zero and `c` of residue `u₂`. Substituting gives a cubic in `y` whose leading
coefficient is `-μ³`; `μ³ y₁` has residue one, and Vieta's formulas give the third root as
a quotient of elements with residues. Hence the sum has residues `(u₂, w₂)`, and they are
unique.
-/

namespace OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2

section
open scoped Classical

variable {L K : Type} [Field L] [Field K] (ψ : integralClosure ℤ L →+* K)

/-- `z` has residue `u`. -/
def Rs (z : L) (u : K) : Prop :=
  ∃ a b : integralClosure ℤ L, ψ b ≠ 0 ∧ b.val * z = a.val ∧ ψ a = ψ b * u

variable {ψ}

lemma rAdd {z z' : L} {u u' : K} (h : Rs ψ z u) (h' : Rs ψ z' u') : Rs ψ (z + z') (u + u') := by
  obtain ⟨a, b, hb, e, f⟩ := h
  obtain ⟨a', b', hb', e', f'⟩ := h'
  refine ⟨a * b' + a' * b, b * b', by rw [map_mul]; exact mul_ne_zero hb hb', ?_, ?_⟩
  · simp only [Subalgebra.coe_add, Subalgebra.coe_mul]
    linear_combination b'.val * e + b.val * e'
  · simp only [map_add, map_mul]
    linear_combination ψ b' * f + ψ b * f'

lemma rMul {z z' : L} {u u' : K} (h : Rs ψ z u) (h' : Rs ψ z' u') : Rs ψ (z * z') (u * u') := by
  obtain ⟨a, b, hb, e, f⟩ := h
  obtain ⟨a', b', hb', e', f'⟩ := h'
  refine ⟨a * a', b * b', by rw [map_mul]; exact mul_ne_zero hb hb', ?_, ?_⟩
  · simp only [Subalgebra.coe_mul]
    linear_combination (b'.val * z') * e + a.val * e'
  · simp only [map_mul]
    linear_combination ψ a' * f + (ψ b * u) * f'

lemma rNeg {z : L} {u : K} (h : Rs ψ z u) : Rs ψ (-z) (-u) := by
  obtain ⟨a, b, hb, e, f⟩ := h
  refine ⟨-a, b, hb, ?_, ?_⟩
  · simp only [Subalgebra.coe_neg]
    linear_combination -e
  · rw [map_neg]
    linear_combination -f

lemma rUniq {z : L} {u u' : K} (h : Rs ψ z u) (h' : Rs ψ z u') : u = u' := by
  obtain ⟨a, b, hb, e, f⟩ := h
  obtain ⟨a', b', hb', e', f'⟩ := h'
  have hB : a * b' = b * a' := Subtype.ext (by
    simp only [Subalgebra.coe_mul]
    linear_combination b'.val * e.symm - b.val * e'.symm)
  have hK := congrArg ψ hB
  simp only [map_mul] at hK
  have : ψ b * ψ b' * (u - u') = 0 := by linear_combination (-ψ b') * f + ψ b * f' + hK
  rcases mul_eq_zero.mp this with h0 | h0
  · exact absurd h0 (mul_ne_zero hb hb')
  · exact sub_eq_zero.mp h0

lemma rEq {z z' : L} {u u' : K} (h : Rs ψ z u) (hz : z = z') (hu : u = u') : Rs ψ z' u' :=
  hz ▸ hu ▸ h

lemma rInt (n : ℤ) : Rs ψ (n : L) (n : K) :=
  ⟨n, 1, by simp, by simp, by simp⟩

lemma r0 : Rs ψ (0 : L) (0 : K) := rEq (rInt 0) (by simp) (by simp)
lemma r1 : Rs ψ (1 : L) (1 : K) := rEq (rInt 1) (by simp) (by simp)

lemma rSub {z z' : L} {u u' : K} (h : Rs ψ z u) (h' : Rs ψ z' u') : Rs ψ (z - z') (u - u') :=
  rEq (rAdd h (rNeg h')) (sub_eq_add_neg _ _).symm (sub_eq_add_neg _ _).symm

lemma rPow {z : L} {u : K} (h : Rs ψ z u) (n : ℕ) : Rs ψ (z ^ n) (u ^ n) := by
  induction n with
  | zero => exact rEq r1 (by simp) (by simp)
  | succ n ih => exact rEq (rMul ih h) (pow_succ _ _).symm (pow_succ _ _).symm

lemma rZeroNe {z : L} {u : K} (h : Rs ψ z u) (hu : u ≠ 0) : z ≠ 0 := by
  rintro rfl
  exact hu (rUniq h r0)

lemma resRs {Q : Ideal (integralClosure ℤ L)} (hψ : RingHom.ker ψ = Q) {z : L} {u : K}
    (h : ∃ a b : integralClosure ℤ L, b ∉ Q ∧ b.val * z = a.val ∧ ψ a = ψ b * u) : Rs ψ z u := by
  obtain ⟨a, b, hb, h1, h2⟩ := h
  exact ⟨a, b, fun h0 => hb (by rw [← hψ]; exact h0), h1, h2⟩

variable (hV : ∀ z : L, (∀ u : K, ¬ Rs ψ z u) → Rs ψ z⁻¹ 0)
include hV

lemma rInv {z : L} {u : K} (h : Rs ψ z u) (hu : u ≠ 0) : Rs ψ z⁻¹ u⁻¹ := by
  have hz := rZeroNe h hu
  by_cases hw : ∃ w, Rs ψ z⁻¹ w
  · obtain ⟨w, hw⟩ := hw
    have h1 : u * w = 1 := rUniq (rEq (rMul h hw) (mul_inv_cancel₀ hz) rfl) r1
    have : w = u⁻¹ := eq_inv_of_mul_eq_one_right h1
    exact this ▸ hw
  · push Not at hw
    have := hV _ hw
    rw [inv_inv] at this
    exact absurd (rUniq h this) hu

lemma rDiv {z z' : L} {u u' : K} (h : Rs ψ z u) (h' : Rs ψ z' u') (hu : u' ≠ 0) :
    Rs ψ (z / z') (u / u') :=
  rEq (rMul h (rInv hV h' hu)) (div_eq_mul_inv _ _).symm (div_eq_mul_inv _ _).symm

/-- A non-integral point: `y` has no residue, nor `x`; `s = 1/y` and `t = x/y` have residue
zero, and `t ^ 3 = s * U` with `U` of residue one. -/
lemma nonint {a1 a2 a3 a4 a6 : L} {e1 e2 e3 e4 e6 : K} (q1 : Rs ψ a1 e1) (q2 : Rs ψ a2 e2)
    (q3 : Rs ψ a3 e3) (q4 : Rs ψ a4 e4) (q6 : Rs ψ a6 e6) {x y : L}
    (E : y ^ 2 + a1 * x * y + a3 * y = x ^ 3 + a2 * x ^ 2 + a4 * x + a6)
    (hn : ¬ ((∃ u, Rs ψ x u) ∧ (∃ w, Rs ψ y w))) :
    y ≠ 0 ∧ (∀ u, ¬ Rs ψ x u) ∧ (∀ w, ¬ Rs ψ y w) ∧ Rs ψ y⁻¹ 0 ∧ Rs ψ (x * y⁻¹) 0 ∧
      Rs ψ (1 + a1 * (x * y⁻¹) + a3 * y⁻¹ - a2 * (x * y⁻¹) ^ 2 - a4 * (x * y⁻¹) * y⁻¹ -
        a6 * y⁻¹ ^ 2) 1 ∧
      (x * y⁻¹) ^ 3 = y⁻¹ * (1 + a1 * (x * y⁻¹) + a3 * y⁻¹ - a2 * (x * y⁻¹) ^ 2 -
        a4 * (x * y⁻¹) * y⁻¹ - a6 * y⁻¹ ^ 2) := by
  have hy : ∀ w, ¬ Rs ψ y w := by
    intro w hw
    have hx : ∀ u, ¬ Rs ψ x u := fun u hu => hn ⟨⟨u, hu⟩, ⟨w, hw⟩⟩
    have hr := hV x hx
    have hx0 : x ≠ 0 := by rintro rfl; exact hx 0 r0
    have lhs := rAdd (rAdd (rMul (rPow hw 2) (rPow hr 3)) (rMul (rMul q1 hw) (rPow hr 2)))
        (rMul (rMul q3 hw) (rPow hr 3))
    have rhs := rAdd (rAdd (rAdd r1 (rMul q2 hr)) (rMul q4 (rPow hr 2))) (rMul q6 (rPow hr 3))
    have eq : y ^ 2 * x⁻¹ ^ 3 + a1 * y * x⁻¹ ^ 2 + a3 * y * x⁻¹ ^ 3 =
        1 + a2 * x⁻¹ + a4 * x⁻¹ ^ 2 + a6 * x⁻¹ ^ 3 := by
      field_simp
      linear_combination E
    rw [eq] at lhs
    have := rUniq lhs rhs
    simp at this
  have hy0 : y ≠ 0 := by rintro rfl; exact hy 0 r0
  have hs := hV y hy
  have ht : ∃ τ, Rs ψ (x * y⁻¹) τ := by
    by_contra hc
    push Not at hc
    have hρ := hV _ hc
    have ht0 : x * y⁻¹ ≠ 0 := by intro h; exact hc 0 (h ▸ r0)
    have hx0 : x ≠ 0 := by intro h; apply ht0; rw [h, zero_mul]
    have hρs := rMul hρ hs
    have lhs := rAdd (rAdd (rMul (rPow hρ 3) hs) (rMul (rMul q1 (rPow hρ 2)) hs))
        (rMul (rMul q3 (rPow hρ 3)) (rPow hs 2))
    have rhs := rAdd (rAdd (rAdd r1 (rMul q2 hρs)) (rMul q4 (rPow hρs 2))) (rMul q6 (rPow hρs 3))
    have eq : (x * y⁻¹)⁻¹ ^ 3 * y⁻¹ + a1 * (x * y⁻¹)⁻¹ ^ 2 * y⁻¹ +
        a3 * (x * y⁻¹)⁻¹ ^ 3 * y⁻¹ ^ 2 =
        1 + a2 * ((x * y⁻¹)⁻¹ * y⁻¹) + a4 * ((x * y⁻¹)⁻¹ * y⁻¹) ^ 2 +
          a6 * ((x * y⁻¹)⁻¹ * y⁻¹) ^ 3 := by
      field_simp
      linear_combination E
    rw [eq] at lhs
    have := rUniq lhs rhs
    simp at this
  obtain ⟨τ, hτ⟩ := ht
  have htU : (x * y⁻¹) ^ 3 = y⁻¹ * (1 + a1 * (x * y⁻¹) + a3 * y⁻¹ - a2 * (x * y⁻¹) ^ 2 -
      a4 * (x * y⁻¹) * y⁻¹ - a6 * y⁻¹ ^ 2) := by
    field_simp
    linear_combination -E
  have hUr := rSub (rSub (rSub (rAdd (rAdd r1 (rMul q1 hτ)) (rMul q3 hs)) (rMul q2 (rPow hτ 2)))
        (rMul (rMul q4 hτ) hs)) (rMul q6 (rPow hs 2))
  have hτ0 : τ = 0 := by
    have a := rPow hτ 3
    rw [htU] at a
    have := rUniq a (rMul hs hUr)
    simpa using this
  subst hτ0
  have hU : Rs ψ _ (1 : K) := rEq hUr rfl (by ring)
  have hx : ∀ u, ¬ Rs ψ x u := by
    intro u hu
    have e : (1 + a1 * (x * y⁻¹) + a3 * y⁻¹ - a2 * (x * y⁻¹) ^ 2 - a4 * (x * y⁻¹) * y⁻¹ -
        a6 * y⁻¹ ^ 2) = x ^ 3 * y⁻¹ ^ 2 := by
      have : y⁻¹ * (1 + a1 * (x * y⁻¹) + a3 * y⁻¹ - a2 * (x * y⁻¹) ^ 2 - a4 * (x * y⁻¹) * y⁻¹ -
          a6 * y⁻¹ ^ 2) = y⁻¹ * (x ^ 3 * y⁻¹ ^ 2) := by
        rw [← htU]; ring
      exact mul_left_cancel₀ (inv_ne_zero hy0) this
    have := rUniq hU (rEq (rMul (rPow hu 3) (rPow hs 2)) e.symm rfl)
    simp at this
  exact ⟨hy0, hx, hy, hs, hτ, hU, htU⟩

/-- Adding a non-integral point to an integral point `(x2, y2)` (with distinct `x`) gives a
point with the same residues. -/
lemma key {a1 a2 a3 a4 a6 : L} {e1 e2 e3 e4 e6 : K} (q1 : Rs ψ a1 e1) (q2 : Rs ψ a2 e2)
    (q3 : Rs ψ a3 e3) (q4 : Rs ψ a4 e4) (q6 : Rs ψ a6 e6) {x1 y1 x2 y2 : L} {u2 w2 : K}
    (E1 : y1 ^ 2 + a1 * x1 * y1 + a3 * y1 = x1 ^ 3 + a2 * x1 ^ 2 + a4 * x1 + a6)
    (E2 : y2 ^ 2 + a1 * x2 * y2 + a3 * y2 = x2 ^ 3 + a2 * x2 ^ 2 + a4 * x2 + a6)
    (hn : ¬ ((∃ u, Rs ψ x1 u) ∧ (∃ w, Rs ψ y1 w))) (hx2 : Rs ψ x2 u2) (hy2 : Rs ψ y2 w2) :
    x1 ≠ x2 ∧
      Rs ψ (((y1 - y2) / (x1 - x2)) ^ 2 + a1 * ((y1 - y2) / (x1 - x2)) - a2 - x1 - x2) u2 ∧
      Rs ψ (-(((y1 - y2) / (x1 - x2)) * ((((y1 - y2) / (x1 - x2)) ^ 2 +
        a1 * ((y1 - y2) / (x1 - x2)) - a2 - x1 - x2) - x1) + y1) -
        a1 * (((y1 - y2) / (x1 - x2)) ^ 2 + a1 * ((y1 - y2) / (x1 - x2)) - a2 - x1 - x2) - a3)
        w2 := by
  obtain ⟨hy0, hx, hy, hs, ht, hU, htU⟩ := nonint hV q1 q2 q3 q4 q6 E1 hn
  have hx12 : x1 ≠ x2 := fun h => hx u2 (h ▸ hx2)
  have hy12 : y1 ≠ y2 := fun h => hy w2 (h ▸ hy2)
  have hdx : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx12
  have hdy : y1 - y2 ≠ 0 := sub_ne_zero.mpr hy12
  set s := y1⁻¹ with hsd
  set t := x1 * y1⁻¹ with htd
  set U := 1 + a1 * t + a3 * s - a2 * t ^ 2 - a4 * t * s - a6 * s ^ 2 with hUd
  set l := (y1 - y2) / (x1 - x2) with hl
  set μ := (x1 - x2) / (y1 - y2) with hμ
  have hden : Rs ψ (1 - y2 * s) 1 := rEq (rSub r1 (rMul hy2 hs)) rfl (by ring)
  have hden0 : (1 - y2 * s) ≠ 0 := rZeroNe hden one_ne_zero
  have hμe : μ = (t - x2 * s) / (1 - y2 * s) := by
    simp only [μ, t, s]
    field_simp
  have rμ : Rs ψ μ 0 := rEq (rDiv hV (rSub ht (rMul hx2 hs)) hden one_ne_zero) hμe.symm
    (by simp)
  set c := x2 - μ * y2 with hc
  have rc : Rs ψ c u2 := rEq (rSub hx2 (rMul rμ hy2)) rfl (by ring)
  set U' := U - 3 * t ^ 2 * x2 + 3 * t * x2 ^ 2 * s - x2 ^ 3 * s ^ 2 with hU'
  have r3 : Rs ψ (3 : L) (3 : K) := rEq (rInt 3) (by simp) (by simp)
  have rU' : Rs ψ U' 1 := rEq (rSub (rAdd (rSub hU (rMul (rMul r3 (rPow ht 2)) hx2))
    (rMul (rMul (rMul r3 ht) (rPow hx2 2)) hs)) (rMul (rPow hx2 3) (rPow hs 2))) rfl (by ring)
  set T := U' / (1 - y2 * s) ^ 3 with hT
  have rT : Rs ψ T 1 := rEq (rDiv hV rU' (rPow hden 3) (by norm_num)) rfl (by simp)
  have hT0 : T ≠ 0 := rZeroNe rT one_ne_zero
  have hTe : T = μ ^ 3 * y1 := by
    have hcube : (t - x2 * s) ^ 3 = s * U' := by
      simp only [U']; linear_combination htU
    rw [hμe, div_pow, hcube]
    simp only [T, s]
    field_simp
  set B := 1 + a1 * μ - 3 * μ ^ 2 * c - a2 * μ ^ 2 with hB
  set C := a1 * c + a3 - 3 * μ * c ^ 2 - 2 * a2 * μ * c - a4 * μ with hC
  have r2 : Rs ψ (2 : L) (2 : K) := rEq (rInt 2) (by simp) (by simp)
  have rB : Rs ψ B 1 := rEq (rSub (rSub (rAdd r1 (rMul q1 rμ)) (rMul (rMul r3 (rPow rμ 2)) rc))
    (rMul q2 (rPow rμ 2))) rfl (by ring)
  have rC : Rs ψ C (e1 * u2 + e3) := rEq (rSub (rSub (rSub (rAdd (rMul q1 rc) q3)
    (rMul (rMul r3 rμ) (rPow rc 2))) (rMul (rMul (rMul r2 q2) rμ) rc)) (rMul q4 rμ)) rfl
    (by ring)
  set g0 := C + y2 * B - μ ^ 3 * y2 ^ 2 with hg0
  have rg0 : Rs ψ g0 (e1 * u2 + e3 + w2) :=
    rEq (rSub (rAdd rC (rMul hy2 rB)) (rMul (rPow rμ 3) (rPow hy2 2))) rfl (by ring)
  set X3 := l ^ 2 + a1 * l - a2 - x1 - x2 with hX3
  set Y3 := l * (X3 - x1) + y1 with hY3
  have hμl : μ * l = 1 := by simp only [μ, l]; field_simp
  have hx1 : x1 = μ * y1 + c := by simp only [c, μ]; field_simp; ring
  -- the line `x = μ y + c` meets the curve where `F y = 0`
  have F1 : -μ ^ 3 * y1 ^ 3 + B * y1 ^ 2 + C * y1 - (c ^ 3 + a2 * c ^ 2 + a4 * c + a6) = 0 := by
    rw [hx1] at E1; simp only [B, C]; linear_combination E1
  have F2 : -μ ^ 3 * y2 ^ 3 + B * y2 ^ 2 + C * y2 - (c ^ 3 + a2 * c ^ 2 + a4 * c + a6) = 0 := by
    have hx2' : x2 = μ * y2 + c := by simp only [c]; ring
    rw [hx2'] at E2; simp only [B, C]; linear_combination E2
  have hQ : (y1 + y2) * B + C - μ ^ 3 * (y1 ^ 2 + y1 * y2 + y2 ^ 2) = 0 := by
    have : (y1 - y2) * ((y1 + y2) * B + C - μ ^ 3 * (y1 ^ 2 + y1 * y2 + y2 ^ 2)) = 0 := by
      linear_combination F1 - F2
    exact (mul_eq_zero.mp this).resolve_left hdy
  have hV3 : μ ^ 3 * (y1 + y2 + Y3) = B := by
    have hy2e : y2 = y1 - l * (x1 - x2) := by simp only [l]; field_simp; ring
    have hcl : c = x1 - μ * y1 := by rw [hx1]; ring
    simp only [Y3, X3, B, c, μ, l]
    field_simp
    ring
  have hTY : T * Y3 = -g0 := by
    rw [hTe]; simp only [g0]; linear_combination y1 * hV3 + hQ
  have hY3e : Y3 = -(g0 / T) := by field_simp; linear_combination hTY
  have rY3 : Rs ψ Y3 (-(e1 * u2 + e3 + w2)) := rEq (rNeg (rDiv hV rg0 rT one_ne_zero))
    hY3e.symm (by simp)
  have hX3e : X3 = c + μ * Y3 := by
    simp only [Y3]; linear_combination (-(X3 - x1)) * hμl + hx1
  have rX3 : Rs ψ X3 u2 := rEq (rAdd rc (rMul rμ rY3)) hX3e.symm (by ring)
  exact ⟨hx12, rX3, rEq (rSub (rSub (rNeg rY3) (rMul q1 rX3)) q3) rfl (by ring)⟩
end

open scoped Classical
open WeierstrassCurve IsDedekindDomain NumberField Rat.HeightOneSpectrum

/-- Adding a nonzero non-integral point to an integral point gives an integral point with
the same residues. -/
theorem kp : ∀ (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)))
    (ψ : integralClosure ℤ (AlgebraicClosure ℚ) →+*
      AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))),
    RingHom.ker ψ = Q →
    ∀ (W : WeierstrassCurve ℚ) (D : WeierstrassCurve (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))),
    let k := IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)
    let cres := fun (z : ℚ) (u : k) =>
      ∃ a b : ℤ, ¬ ((primesEquiv v).val : ℤ) ∣ b ∧ b * z = a ∧ (a : k) = b * u
    cres W.a₁ D.a₁ → cres W.a₂ D.a₂ → cres W.a₃ D.a₃ → cres W.a₄ D.a₄ → cres W.a₆ D.a₆ →
    let res := fun (z : AlgebraicClosure ℚ) (u : AlgebraicClosure k) =>
      ∃ a b : integralClosure ℤ (AlgebraicClosure ℚ), b ∉ Q ∧ b.val * z = a.val ∧ ψ a = ψ b * u
    (∀ z, (∀ u, ¬ res z u) → res z⁻¹ 0) →
    let X := (W.toAffine.baseChange (AlgebraicClosure ℚ)).Point
    let I := fun P : X => ∃ x y h u w, P = Affine.Point.some x y h ∧ res x u ∧ res y w
    ∀ P P' : X, P ≠ 0 → ¬ I P → ∀ x₂ y₂ h₂ u₂ w₂, P' = Affine.Point.some x₂ y₂ h₂ →
      res x₂ u₂ → res y₂ w₂ →
      ∃ x₃ y₃ h₃, P + P' = Affine.Point.some x₃ y₃ h₃ ∧ res x₃ u₂ ∧ res y₃ w₂ := by
  intro v Q ψ hψ W D k cres c1 c2 c3 c4 c6 res hV X I P P' hP hIP x₂ y₂ h₂ u₂ w₂ e ru rw'
  let L := AlgebraicClosure ℚ
  let K := AlgebraicClosure k
  let p := primesEquiv v
  let fact : Fact p.val.Prime := ⟨p.property⟩
  let eq1 := IsLocalRing.ResidueField.mapAlgEquiv
    (adicCompletionIntegers.padicIntEquiv v).toAlgEquiv
  let e' := eq1.toRingEquiv.trans (PadicInt.residueField (p := p.val))
  have ne (d : ℤ) (hd : ¬ (p.val : ℤ) ∣ d) : ψ (d : integralClosure ℤ L) ≠ 0 := by
    rw [map_intCast]
    intro h0
    have h1 : algebraMap k K (d : k) = 0 := by rw [map_intCast]; exact h0
    have h2 : (d : k) = 0 := (algebraMap k K).injective (by rw [h1, map_zero])
    have h3 : e' (d : k) = 0 := by rw [h2, map_zero]
    rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at h3
    exact hd h3
  have conv (z : L) (t : K) (h : res z t) : Rs ψ z t := by
    obtain ⟨a, b, hb, h1, h2⟩ := h
    exact ⟨a, b, fun h0 => hb (by rw [← hψ]; exact h0), h1, h2⟩
  have unconv (z : L) (t : K) (h : Rs ψ z t) : res z t := by
    obtain ⟨a, b, hb, h1, h2⟩ := h
    exact ⟨a, b, fun hm => hb (by rw [← hψ] at hm; exact hm), h1, h2⟩
  have coef0 (q : ℚ) (t : k) (h : cres q t) :
      ∃ a b : integralClosure ℤ L, ψ b ≠ 0 ∧ b.val * (algebraMap ℚ L q) = a.val ∧
        ψ a = ψ b * algebraMap k K t := by
    obtain ⟨n, d, hd, h1, h2⟩ := h
    refine ⟨(n : integralClosure ℤ L), (d : integralClosure ℤ L), ne d hd, ?_, ?_⟩
    · simp only [SubringClass.coe_intCast]
      rw [← map_intCast (algebraMap ℚ L), ← map_intCast (algebraMap ℚ L), ← map_mul, h1]
    · rw [map_intCast, map_intCast, ← map_intCast (algebraMap k K), ← map_intCast (algebraMap k K),
        ← map_mul, h2]
  have coef (q : ℚ) (t : k) (h : cres q t) : Rs ψ (algebraMap ℚ L q) (algebraMap k K t) :=
    coef0 q t h
  have hV' : ∀ z : L, (∀ u : K, ¬ Rs ψ z u) → Rs ψ z⁻¹ 0 := fun z h =>
    conv _ _ (hV z fun u hu => h u (conv _ _ hu))
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · exact absurd rfl hP
  have hn : ¬ ((∃ u, Rs ψ x₁ u) ∧ (∃ w, Rs ψ y₁ w)) := fun ⟨⟨u, hu⟩, ⟨w, hw⟩⟩ =>
    hIP ⟨x₁, y₁, h₁, u, w, rfl, unconv _ _ hu, unconv _ _ hw⟩
  have E1 := (Affine.equation_iff _ _).mp h₁.1
  have E2 := (Affine.equation_iff _ _).mp h₂.1
  simp only [Affine.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
    WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
    WeierstrassCurve.map_a₆] at E1 E2
  obtain ⟨hx12, rX, rY⟩ := key hV' (coef _ _ c1) (coef _ _ c2) (coef _ _ c3) (coef _ _ c4)
    (coef _ _ c6) E1 E2 hn (conv _ _ ru) (conv _ _ rw')
  subst e
  refine ⟨_, _, _, Affine.Point.add_of_X_ne hx12, unconv _ _ (rEq rX ?_ rfl),
    unconv _ _ (rEq rY ?_ rfl)⟩
  · simp only [Affine.addX, Affine.slope_of_X_ne hx12, Affine.baseChange,
      WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂]
    rfl
  · simp only [Affine.addY, Affine.negY, Affine.negAddY, Affine.addX, Affine.slope_of_X_ne hx12,
      Affine.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
      WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃]
    rfl

/-- The negative of a non-integral point is non-integral. -/
theorem kn : ∀ (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)))
    (ψ : integralClosure ℤ (AlgebraicClosure ℚ) →+*
      AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))),
    RingHom.ker ψ = Q →
    ∀ (W : WeierstrassCurve ℚ) (D : WeierstrassCurve (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))),
    let k := IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)
    let cres := fun (z : ℚ) (u : k) =>
      ∃ a b : ℤ, ¬ ((primesEquiv v).val : ℤ) ∣ b ∧ b * z = a ∧ (a : k) = b * u
    cres W.a₁ D.a₁ → cres W.a₃ D.a₃ →
    let res := fun (z : AlgebraicClosure ℚ) (u : AlgebraicClosure k) =>
      ∃ a b : integralClosure ℤ (AlgebraicClosure ℚ), b ∉ Q ∧ b.val * z = a.val ∧ ψ a = ψ b * u
    let X := (W.toAffine.baseChange (AlgebraicClosure ℚ)).Point
    let I := fun P : X => ∃ x y h u w, P = Affine.Point.some x y h ∧ res x u ∧ res y w
    ∀ P : X, ¬ I P → ¬ I (-P) := by
  intro v Q ψ hψ W D k cres c1 c3 res X I
  let L := AlgebraicClosure ℚ
  let K := AlgebraicClosure k
  let p := primesEquiv v
  let fact : Fact p.val.Prime := ⟨p.property⟩
  let eq1 := IsLocalRing.ResidueField.mapAlgEquiv
    (adicCompletionIntegers.padicIntEquiv v).toAlgEquiv
  let e' := eq1.toRingEquiv.trans (PadicInt.residueField (p := p.val))
  have ne (d : ℤ) (hd : ¬ (p.val : ℤ) ∣ d) : ψ (d : integralClosure ℤ L) ≠ 0 := by
    rw [map_intCast]
    intro h0
    have h1 : algebraMap k K (d : k) = 0 := by rw [map_intCast]; exact h0
    have h2 : (d : k) = 0 := (algebraMap k K).injective (by rw [h1, map_zero])
    have h3 : e' (d : k) = 0 := by rw [h2, map_zero]
    rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at h3
    exact hd h3
  have conv (z : L) (t : K) (h : res z t) : Rs ψ z t := by
    obtain ⟨a, b, hb, h1, h2⟩ := h
    exact ⟨a, b, fun h0 => hb (by rw [← hψ]; exact h0), h1, h2⟩
  have unconv (z : L) (t : K) (h : Rs ψ z t) : res z t := by
    obtain ⟨a, b, hb, h1, h2⟩ := h
    exact ⟨a, b, fun hm => hb (by rw [← hψ] at hm; exact hm), h1, h2⟩
  have coef0 (q : ℚ) (t : k) (h : cres q t) :
      ∃ a b : integralClosure ℤ L, ψ b ≠ 0 ∧ b.val * (algebraMap ℚ L q) = a.val ∧
        ψ a = ψ b * algebraMap k K t := by
    obtain ⟨n, d, hd, h1, h2⟩ := h
    refine ⟨(n : integralClosure ℤ L), (d : integralClosure ℤ L), ne d hd, ?_, ?_⟩
    · simp only [SubringClass.coe_intCast]
      rw [← map_intCast (algebraMap ℚ L), ← map_intCast (algebraMap ℚ L), ← map_mul, h1]
    · rw [map_intCast, map_intCast, ← map_intCast (algebraMap k K), ← map_intCast (algebraMap k K),
        ← map_mul, h2]
  have coef (q : ℚ) (t : k) (h : cres q t) : Rs ψ (algebraMap ℚ L q) (algebraMap k K t) :=
    coef0 q t h
  intro P hIP ⟨x, y, h, u, w, e, ru, rw'⟩
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · cases e
  · rw [Affine.Point.neg_some] at e
    injection e with ex ey
    subst ex ey
    refine hIP ⟨x₁, y₁, h₁, u, -w - algebraMap k K D.a₁ * u - algebraMap k K D.a₃, rfl, ru,
      unconv _ _ (rEq (rSub (rSub (rNeg (conv _ _ rw')) (rMul (coef _ _ c1) (conv _ _ ru)))
        (coef _ _ c3)) ?_ rfl)⟩
    exact Affine.negY_negY (W' := W.toAffine.baseChange L) x₁ y₁
end OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2

theorem _root_.OMA.S_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2 : OMA.C_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro v Q ψ hψ W D hW k cres c1 c2 c3 c4 c6 res hV X ns I P P' hP hIP x₂ y₂ h₂ u₂ w₂ e ru rw' _
  obtain ⟨x₃, y₃, h₃, e3, r3u, r3w⟩ :=
    OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2.kp v Q ψ hψ W D c1 c2 c3 c4 c6 hV P P' hP hIP x₂ y₂ h₂ u₂ w₂ e ru rw'
  refine ⟨x₃, y₃, h₃, e3, r3u, r3w, fun u w hu hw => ⟨?_, ?_⟩⟩
  · exact OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2.rUniq (OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2.resRs hψ hu) (OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2.resRs hψ r3u)
  · exact OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2.rUniq (OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2.resRs hψ hw) (OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2.resRs hψ r3w)

namespace OMA.Q_CbadClosure

open scoped Classical
open WeierstrassCurve IsDedekindDomain NumberField Rat.HeightOneSpectrum

/-- Coordinate reduction is a well-defined map (the proof of the L1 split's `H1`, inlined). -/
theorem rEx :
  ∀ (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)))
    (ψ : integralClosure ℤ (AlgebraicClosure ℚ) →+*
      AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))),
    RingHom.ker ψ = Q →
    ∀ (W : WeierstrassCurve ℚ) (D : WeierstrassCurve (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))),
    W.IsElliptic →
    let k := IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)
    let cres := fun (z : ℚ) (u : k) =>
      ∃ a b : ℤ, ¬ ((primesEquiv v).val : ℤ) ∣ b ∧ b * z = a ∧ (a : k) = b * u
    cres W.a₁ D.a₁ → cres W.a₂ D.a₂ → cres W.a₃ D.a₃ → cres W.a₄ D.a₄ → cres W.a₆ D.a₆ →
    let res := fun (z : AlgebraicClosure ℚ) (u : AlgebraicClosure k) =>
      ∃ a b : integralClosure ℤ (AlgebraicClosure ℚ), b ∉ Q ∧ b.val * z = a.val ∧ ψ a = ψ b * u
    let X := (W.toAffine.baseChange (AlgebraicClosure ℚ)).Point
    let Y := (D.toAffine.baseChange (AlgebraicClosure k)).Point
    ∃ r : X → Y, r 0 = 0 ∧ ∀ (P : X) x y h, P = Affine.Point.some x y h →
      (∀ u w, res x u → res y w →
        (D.toAffine.baseChange (AlgebraicClosure k)).Nonsingular u w →
        ∃ hn, r P = Affine.Point.some u w hn) ∧
      ((∀ u w, ¬ (res x u ∧ res y w)) → r P = 0) := by
  intro v Q ψ hQ W D hW k cres _ _ _ _ _ res X Y
  have hne : ∀ b, b ∉ Q → ψ b ≠ 0 := fun b hb h => hb (hQ ▸ RingHom.mem_ker.2 h)
  have uniq : ∀ z u u', res z u → res z u' → u = u' := by
    rintro z u u' ⟨a, b, hb, hz, ha⟩ ⟨a', b', hb', hz', ha'⟩
    have e : b' * a = b * a' := Subtype.ext (by
      show b'.val * a.val = b.val * a'.val
      rw [← hz, ← hz']; ring)
    have e2 := congrArg ψ e
    rw [map_mul, map_mul, ha, ha'] at e2
    have h0 : ψ b * ψ b' * (u - u') = 0 := by linear_combination e2
    rcases mul_eq_zero.1 h0 with h | h
    · exact absurd h (mul_ne_zero (hne b hb) (hne b' hb'))
    · exact sub_eq_zero.1 h
  let r : X → Y := fun P => match P with
    | .zero => 0
    | .some x y _ =>
      if hh : ∃ u w, res x u ∧ res y w ∧
          (D.toAffine.baseChange (AlgebraicClosure k)).Nonsingular u w then
        .some _ _ hh.choose_spec.choose_spec.2.2
      else 0
  refine ⟨r, rfl, ?_⟩
  rintro P x y h rfl
  constructor
  · intro u w hu hw hn
    have hh : ∃ u w, res x u ∧ res y w ∧
        (D.toAffine.baseChange (AlgebraicClosure k)).Nonsingular u w := ⟨u, w, hu, hw, hn⟩
    have e1 := uniq _ _ _ hh.choose_spec.choose_spec.1 hu
    have e2 := uniq _ _ _ hh.choose_spec.choose_spec.2.1 hw
    refine ⟨hn, ?_⟩
    dsimp only [r]
    rw [dif_pos hh]
    have key : ∀ a b, a = u → b = w → ∀ hab : (D.toAffine.baseChange (AlgebraicClosure k)).Nonsingular a b,
        (Affine.Point.some a b hab : Y) = Affine.Point.some u w hn := by
      rintro a b rfl rfl _; rfl
    exact key _ _ e1 e2 _
  · intro hno
    dsimp only [r]
    rw [dif_neg]
    rintro ⟨u, w, hu, hw, _⟩
    exact hno u w ⟨hu, hw⟩

/-- Good points (every residue nonsingular on the reduced curve) are closed under addition. -/
theorem closure : ∀ (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)))
    (ψ : integralClosure ℤ (AlgebraicClosure ℚ) →+*
      AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))),
    RingHom.ker ψ = Q →
    ∀ (W : WeierstrassCurve ℚ) (D : WeierstrassCurve (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))),
    W.IsElliptic →
    let k := IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)
    let cres := fun (z : ℚ) (u : k) =>
      ∃ a b : ℤ, ¬ ((primesEquiv v).val : ℤ) ∣ b ∧ b * z = a ∧ (a : k) = b * u
    cres W.a₁ D.a₁ → cres W.a₂ D.a₂ → cres W.a₃ D.a₃ → cres W.a₄ D.a₄ → cres W.a₆ D.a₆ →
    let res := fun (z : AlgebraicClosure ℚ) (u : AlgebraicClosure k) =>
      ∃ a b : integralClosure ℤ (AlgebraicClosure ℚ), b ∉ Q ∧ b.val * z = a.val ∧ ψ a = ψ b * u
    let G := fun P : (W.toAffine.baseChange (AlgebraicClosure ℚ)).Point =>
      ∀ x y h u w, P = Affine.Point.some x y h → res x u → res y w →
        (D.toAffine.baseChange (AlgebraicClosure k)).Nonsingular u w
    ∀ P P' : (W.toAffine.baseChange (AlgebraicClosure ℚ)).Point, G P → G P' → G (P + P') := by
  intro v Q ψ hQ W D hW k cres c1 c2 c3 c4 c6 res G P P' hP hP'
  obtain ⟨r, r0, hr⟩ := rEx v Q ψ hQ W D hW c1 c2 c3 c4 c6
  have hA' := _root_.OMA.S_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1 v Q ψ hQ W D hW c1 c2 c3 c4 c6 r r0 hr
  have hB' := (OMA.C_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.main (_root_.OMA.S_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1)
    (OMA.C_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.main (_root_.OMA.S_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1)
      (_root_.OMA.S_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2))) v Q ψ hQ W D hW c1 c2 c3 c4 c6 r r0 hr
  by_cases hI : ∃ x y h u w, P = Affine.Point.some x y h ∧ res x u ∧ res y w
  · by_cases hI' : ∃ x y h u w, P' = Affine.Point.some x y h ∧ res x u ∧ res y w
    · exact (hA' P P' hP hP' hI hI').1
    · have := (hB' P' P hP' hP hI').1
      rw [add_comm P' P] at this
      exact this
  · exact (hB' P P' hP hP' hI).1

end OMA.Q_CbadClosure

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro v Q ψ hψ E hE R k hg D hc cres W hW hWm c1 c2 c3 c4 c6 res fix good P P' _ _ hP hP'
  exact OMA.Q_CbadClosure.closure v Q ψ hψ W D hW c1 c2 c3 c4 c6 P P' hP hP'
