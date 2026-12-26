import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1
import Mathlib

/-
# Negation preserves good reduction points on Weierstrass curves

Proves `H2`: if `P` has nonsingular reduction mod `Q`, then `-P` has nonsingular reduction
mod `Q`, because `res` is a partial ring homomorphism extending `cres` and negation preserves
nonsingularity on the reduced Weierstrass curve (`WeierstrassCurve.Affine.nonsingular_neg`).
-/

namespace OMA.HasseWeil_NegGood_Proof

open WeierstrassCurve IsDedekindDomain NumberField Rat.HeightOneSpectrum

private lemma intCast_residueField_ne_zero (v : HeightOneSpectrum (𝓞 ℚ)) {b : ℤ}
    (hb : ¬ ((primesEquiv v).val : ℤ) ∣ b) :
    (b : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ≠ 0 := by
  let p : Nat.Primes := primesEquiv v
  let : Fact (p : ℕ).Prime := ⟨p.2⟩
  let e₁ : v.adicCompletionIntegers ℚ ≃+* ℤ_[p] :=
    (adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  let e : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ) ≃+* ZMod p :=
    (IsLocalRing.ResidueField.mapEquiv e₁).trans PadicInt.residueField
  intro h0
  apply hb
  have h1 : (b : ZMod p) = 0 := by
    have := congrArg e h0
    simpa only [map_intCast, map_zero] using this
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp h1

private lemma res_of_cres (v : HeightOneSpectrum (𝓞 ℚ))
    (Q : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)))
    (ψ : integralClosure ℤ (AlgebraicClosure ℚ) →+*
      AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))
    (hψ : RingHom.ker ψ = Q) {z : ℚ}
    {u : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)}
    (h : ∃ a b : ℤ, ¬ ((primesEquiv v).val : ℤ) ∣ b ∧ (b : ℚ) * z = (a : ℚ) ∧
      (a : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = (b : _) * u) :
    ∃ a b : integralClosure ℤ (AlgebraicClosure ℚ),
      b ∉ Q ∧ b.val * (algebraMap ℚ (AlgebraicClosure ℚ) z) = a.val ∧
      ψ a = ψ b * algebraMap (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
        (AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) u := by
  obtain ⟨a, b, hb, hbz, hbu⟩ := h
  refine ⟨(a : integralClosure ℤ (AlgebraicClosure ℚ)),
    (b : integralClosure ℤ (AlgebraicClosure ℚ)), ?_, ?_, ?_⟩
  · intro hmem
    rw [← hψ, RingHom.mem_ker, map_intCast] at hmem
    have hbk : (b : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = 0 := by
      apply (algebraMap (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
        (AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))).injective
      simpa only [map_intCast, map_zero] using hmem
    exact intCast_residueField_ne_zero v hb hbk
  · have h1 := congrArg (algebraMap ℚ (AlgebraicClosure ℚ)) hbz
    simp only [map_mul, map_intCast] at h1
    have hb' : (b : integralClosure ℤ (AlgebraicClosure ℚ)).val = (b : AlgebraicClosure ℚ) :=
      map_intCast (integralClosure ℤ (AlgebraicClosure ℚ)).val b
    have ha' : (a : integralClosure ℤ (AlgebraicClosure ℚ)).val = (a : AlgebraicClosure ℚ) :=
      map_intCast (integralClosure ℤ (AlgebraicClosure ℚ)).val a
    rw [hb', ha']
    exact h1
  · have h1 := congrArg (algebraMap (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
      (AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))) hbu
    simpa only [map_mul, map_intCast] using h1

private lemma res_neg {k : Type} [Field k]
    {Q : Ideal (integralClosure ℤ (AlgebraicClosure ℚ))}
    {ψ : integralClosure ℤ (AlgebraicClosure ℚ) →+* AlgebraicClosure k}
    {x : AlgebraicClosure ℚ} {u : AlgebraicClosure k}
    (hx : ∃ a b : integralClosure ℤ (AlgebraicClosure ℚ),
      b ∉ Q ∧ b.val * x = a.val ∧ ψ a = ψ b * u) :
    ∃ a b : integralClosure ℤ (AlgebraicClosure ℚ),
      b ∉ Q ∧ b.val * (-x) = a.val ∧ ψ a = ψ b * (-u) := by
  obtain ⟨a, b, hb, hbx, hψx⟩ := hx
  refine ⟨-a, b, hb, ?_, ?_⟩
  · change b.val * (-x) = -a.val
    rw [mul_neg, hbx]
  · rw [map_neg, hψx, mul_neg]

private lemma res_sub {k : Type} [Field k]
    {Q : Ideal (integralClosure ℤ (AlgebraicClosure ℚ))}
    {ψ : integralClosure ℤ (AlgebraicClosure ℚ) →+* AlgebraicClosure k}
    (hψ : RingHom.ker ψ = Q)
    {x y : AlgebraicClosure ℚ} {u w : AlgebraicClosure k}
    (hx : ∃ a b : integralClosure ℤ (AlgebraicClosure ℚ),
      b ∉ Q ∧ b.val * x = a.val ∧ ψ a = ψ b * u)
    (hy : ∃ a b : integralClosure ℤ (AlgebraicClosure ℚ),
      b ∉ Q ∧ b.val * y = a.val ∧ ψ a = ψ b * w) :
    ∃ a b : integralClosure ℤ (AlgebraicClosure ℚ),
      b ∉ Q ∧ b.val * (x - y) = a.val ∧ ψ a = ψ b * (u - w) := by
  obtain ⟨a₁, b₁, hb₁, hbx, hψx⟩ := hx
  obtain ⟨a₂, b₂, hb₂, hby, hψy⟩ := hy
  refine ⟨a₁ * b₂ - a₂ * b₁, b₁ * b₂, ?_, ?_, ?_⟩
  · intro hmem
    rw [← hψ, RingHom.mem_ker, map_mul, mul_eq_zero] at hmem
    rcases hmem with h1 | h2
    · exact hb₁ (hψ ▸ RingHom.mem_ker.mpr h1)
    · exact hb₂ (hψ ▸ RingHom.mem_ker.mpr h2)
  · change (b₁.val * b₂.val) * (x - y) = a₁.val * b₂.val - a₂.val * b₁.val
    linear_combination b₂.val * hbx - b₁.val * hby
  · rw [map_sub, map_mul, map_mul, map_mul, hψx, hψy]
    ring

private lemma res_mul {k : Type} [Field k]
    {Q : Ideal (integralClosure ℤ (AlgebraicClosure ℚ))}
    {ψ : integralClosure ℤ (AlgebraicClosure ℚ) →+* AlgebraicClosure k}
    (hψ : RingHom.ker ψ = Q)
    {x y : AlgebraicClosure ℚ} {u w : AlgebraicClosure k}
    (hx : ∃ a b : integralClosure ℤ (AlgebraicClosure ℚ),
      b ∉ Q ∧ b.val * x = a.val ∧ ψ a = ψ b * u)
    (hy : ∃ a b : integralClosure ℤ (AlgebraicClosure ℚ),
      b ∉ Q ∧ b.val * y = a.val ∧ ψ a = ψ b * w) :
    ∃ a b : integralClosure ℤ (AlgebraicClosure ℚ),
      b ∉ Q ∧ b.val * (x * y) = a.val ∧ ψ a = ψ b * (u * w) := by
  obtain ⟨a₁, b₁, hb₁, hbx, hψx⟩ := hx
  obtain ⟨a₂, b₂, hb₂, hby, hψy⟩ := hy
  refine ⟨a₁ * a₂, b₁ * b₂, ?_, ?_, ?_⟩
  · intro hmem
    rw [← hψ, RingHom.mem_ker, map_mul, mul_eq_zero] at hmem
    rcases hmem with h1 | h2
    · exact hb₁ (hψ ▸ RingHom.mem_ker.mpr h1)
    · exact hb₂ (hψ ▸ RingHom.mem_ker.mpr h2)
  · change (b₁.val * b₂.val) * (x * y) = a₁.val * a₂.val
    rw [← hbx, ← hby]
    ring
  · rw [map_mul, map_mul, hψx, hψy]
    ring

end OMA.HasseWeil_NegGood_Proof

theorem OMA.solution :
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
  open WeierstrassCurve in
  intro v Q ψ hψ E _ R k D cres W ca₁ ca₃ res good P hP x y h u w hneg hx hy
  cases P with
  | zero =>
    change -(0 : (W.toAffine.baseChange (AlgebraicClosure ℚ)).Point) = _ at hneg
    rw [Affine.Point.neg_zero] at hneg
    exact (Affine.Point.some_ne_zero _ hneg.symm).elim
  | some x₀ y₀ h₀ =>
    rw [Affine.Point.neg_some] at hneg
    simp only [Affine.Point.some.injEq] at hneg
    rcases hneg with ⟨rfl, hy_eq⟩
    have hy₀ : y₀ = -y - (W.toAffine.baseChange (AlgebraicClosure ℚ)).a₁ * x₀ -
        (W.toAffine.baseChange (AlgebraicClosure ℚ)).a₃ := by
      have h1 := congrArg (fun t => (W.toAffine.baseChange (AlgebraicClosure ℚ)).negY x₀ t) hy_eq
      rw [Affine.negY_negY, Affine.negY] at h1
      exact h1
    have ha₁ : res (W.toAffine.baseChange (AlgebraicClosure ℚ)).a₁
        (D.toAffine.baseChange (AlgebraicClosure k)).a₁ :=
      OMA.HasseWeil_NegGood_Proof.res_of_cres v Q ψ hψ ca₁
    have ha₃ : res (W.toAffine.baseChange (AlgebraicClosure ℚ)).a₃
        (D.toAffine.baseChange (AlgebraicClosure k)).a₃ :=
      OMA.HasseWeil_NegGood_Proof.res_of_cres v Q ψ hψ ca₃
    have hres_y₀ : res y₀ ((D.toAffine.baseChange (AlgebraicClosure k)).negY u w) := by
      rw [hy₀]
      exact OMA.HasseWeil_NegGood_Proof.res_sub hψ
        (OMA.HasseWeil_NegGood_Proof.res_sub hψ
          (OMA.HasseWeil_NegGood_Proof.res_neg hy)
          (OMA.HasseWeil_NegGood_Proof.res_mul hψ ha₁ hx))
        ha₃
    have hns := hP x₀ y₀ h₀ u ((D.toAffine.baseChange (AlgebraicClosure k)).negY u w)
      rfl hx hres_y₀
    exact (Affine.nonsingular_neg u w).mp hns
