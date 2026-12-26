import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Proof of HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H2.R1.H3.R1.H1.R1.H1.R1.H2.R1.H3
-- Credit: @drdedge

/-!
# Integral points of a smooth model reduce to nonsingular points

Residues modulo Q respect sums and products, and a residue is unique. The
Weierstrass equation therefore reduces to the equation of D. Every point of an
elliptic curve is nonsingular.
-/

open IsDedekindDomain NumberField Rat.HeightOneSpectrum WeierstrassCurve

namespace OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3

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

end OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3

open OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3 in
set_option maxHeartbeats 800000 in
theorem OMA.solution :
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro v Q ψ hψ W D hD k cres c1 c2 c3 c4 c6 res x y hxy u w hu hw
  let L := AlgebraicClosure ℚ
  let K := AlgebraicClosure k
  let p := primesEquiv v
  let fact : Fact p.val.Prime := ⟨p.property⟩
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
  have conv (z : L) (t : K) (h : res z t) :
      ∃ a b : integralClosure ℤ L, ψ b ≠ 0 ∧ b.val * z = a.val ∧ ψ a = ψ b * t := by
    obtain ⟨a, b, hb, h1, h2⟩ := h
    exact ⟨a, b, fun h0 => hb (by rw [← hψ]; exact h0), h1, h2⟩
  have coef (q : ℚ) (t : k) (h : cres q t) :
      ∃ a b : integralClosure ℤ L, ψ b ≠ 0 ∧ b.val * (algebraMap ℚ L q) = a.val ∧
        ψ a = ψ b * algebraMap k K t := by
    obtain ⟨n, d, hd, h1, h2⟩ := h
    refine ⟨(n : integralClosure ℤ L), (d : integralClosure ℤ L), ne d hd, ?_, ?_⟩
    · simp only [SubringClass.coe_intCast]
      rw [← map_intCast (algebraMap ℚ L), ← map_intCast (algebraMap ℚ L), ← map_mul, h1]
    · rw [map_intCast, map_intCast, ← map_intCast (algebraMap k K), ← map_intCast (algebraMap k K),
        ← map_mul, h2]
  have hx := conv x u hu
  have hy := conv y w hw
  have r := rAdd (rAdd (rAdd (rMul hy hy) (rMul (rMul (coef _ _ c1) hx) hy))
    (rMul (coef _ _ c3) hy)) (rNeg (rAdd (rAdd (rAdd (rMul (rMul hx hx) hx)
      (rMul (rMul (coef _ _ c2) hx) hx)) (rMul (coef _ _ c4) hx)) (coef _ _ c6)))
  have heq := (Affine.equation_iff x y).mp hxy.1
  have z0 : y * y + algebraMap ℚ L W.a₁ * x * y + algebraMap ℚ L W.a₃ * y +
      -(x * x * x + algebraMap ℚ L W.a₂ * x * x + algebraMap ℚ L W.a₄ * x +
        algebraMap ℚ L W.a₆) = 0 := by
    have : (W.toAffine.baseChange L).a₁ = algebraMap ℚ L W.a₁ := rfl
    simp only [Affine.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
      WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
      WeierstrassCurve.map_a₆] at heq
    linear_combination heq
  rw [z0] at r
  have r0 : ∃ a b : integralClosure ℤ L, ψ b ≠ 0 ∧ b.val * (0 : L) = a.val ∧
      ψ a = ψ b * (0 : K) := ⟨0, 1, by rw [map_one]; exact one_ne_zero, by simp, by simp⟩
  have hu0 := rUniq r r0
  have hE : (D.toAffine.baseChange K).Equation u w := by
    rw [Affine.equation_iff]
    simp only [Affine.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
      WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
      WeierstrassCurve.map_a₆]
    linear_combination hu0
  have : (D.map (algebraMap k K)).IsElliptic := inferInstance
  exact (Affine.equation_iff_nonsingular (W := (D.map (algebraMap k K)).toAffine)).mp hE
