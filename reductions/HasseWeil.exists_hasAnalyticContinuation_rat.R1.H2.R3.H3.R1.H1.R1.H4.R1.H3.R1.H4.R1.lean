import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @drdedge

/-!
# The multiplicative sign from residual Frobenius

At a prime dividing the level exactly once the modular residual system
is either unramified, or its Frobenius trace determines the Atkin–Lehner
sign. Compare with the curve at a sufficiently large auxiliary prime.
Nontrivial inertia excludes the first possibility. A smooth point on the
nodal fibre determines one Frobenius eigenvalue. The determinant then
gives the trace, distinguishing the two integral signs.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1

open Complex Real UpperHalfPlane CongruenceSubgroup IsDedekindDomain NumberField
open WeierstrassCurve Matrix.SpecialLinearGroup IsDiscreteValuationRing Ideal
open scoped Classical

private lemma eigen_trace {K : Type} [Field K] (A : Matrix (Fin 2) (Fin 2) K)
    (p a : K) (hp : p ≠ 0) (ha : a = 1 ∨ a = -1) (hd : A.det = p)
    (z : Fin 2 → K) (hz : z ≠ 0) (he : A.mulVec z = (a*p) • z) :
    A.trace = a * (p + 1) := by
  have sq : A * A = A.trace • A - A.det • (1 : Matrix (Fin 2) (Fin 2) K) := by
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  have hc := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M.mulVec z) sq
  rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, he, Matrix.mulVec_smul, he, hd, smul_smul, smul_smul, ← sub_smul] at hc
  have e := smul_left_injective K hz hc
  rcases ha with rfl | rfl
  · apply mul_right_cancel₀ hp
    linear_combination -e
  · apply mul_right_cancel₀ hp
    linear_combination e

private lemma signs {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (a e : ℤ)
    (ha : a = 1 ∨ a = -1) (he : e = 1 ∨ e = -1) (h : (a : K) = (e : K)) : a = e := by
  rcases ha with rfl | rfl <;> rcases he with rfl | rfl <;> try rfl
  all_goals
    norm_num at h
    exfalso
    apply h2
    first | linear_combination h | linear_combination -h

/-- Residual compatibility and the old or Steinberg alternative on the form side. -/
def H1 : Prop :=
  ∀ (N : ℕ), 0 < N → ∀ a : ℕ → ℤ,
    ∀ f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2, f ≠ 0 →
    (∀ q : ℕ, q.Prime → ¬ q ∣ N → ∀ τ : ℍ,
      (q : ℂ) * f (ofComplex ((q : ℂ) * (τ : ℂ))) +
        (q : ℂ)⁻¹ * ∑ j ∈ Finset.range q, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (q : ℂ))) =
        (a q : ℂ) * f τ) →
    ∀ v : HeightOneSpectrum (𝓞 ℚ),
      let p := Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
      p ∣ N → ¬ p ^ 2 ∣ N → ∀ x y : ℤ, (p : ℤ)*x - ((N/p : ℕ) : ℤ)*y = 1 →
      ∃ c : ℕ, ∀ (l : ℕ) [Fact l.Prime], c < l →
      ∀ (D : Type) [Field D] [NumberField D],
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L) (_ : Algebra D L)
        (τ : (L ≃ₐ[ℚ] L) →* Matrix (Fin 2) (Fin 2) (ZMod l)),
        (∃ B : ℕ, ∀ q : ℕ, q.Prime → B < q →
          ∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver (Ideal.span {(q : ℤ)}))
            (_ : Finite (𝓞 L ⧸ Q)), let g := arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q
          (τ g).trace = (a q : ZMod l) ∧ (τ g).det = (q : ZMod l)) ∧
        ∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver v.asIdeal) (_ : Finite (𝓞 L ⧸ Q)),
          (∀ i ∈ Q.inertia (L ≃ₐ[ℚ] L), τ i = 1) ∨
          ∃ e : ℤ, (e = 1 ∨ e = -1) ∧
            (τ (arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q)).trace = e * ((p : ZMod l) + 1) ∧
            ∀ z : ℍ, (p : ℂ) * (((N : ℂ)*(z : ℂ)+p)^2)⁻¹ *
              f (ofComplex (((p*(x : ℂ))*(z : ℂ)+y)/((N : ℂ)*(z : ℂ)+p))) = -(e : ℂ) * f z

/-- A nontrivial inertia action and the line of points with smooth reduction. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve ℚ), E.Δ ≠ 0 → ∀ v : HeightOneSpectrum (𝓞 ℚ),
    let R := v.adicCompletionIntegers ℚ
    let M := (E.baseChange (v.adicCompletion ℚ)).minimal R
    let k := IsLocalRing.ResidueField R
    let p := Nat.card k
    M.HasMultiplicativeReduction R → ∀ [Fintype k],
    ∃ c : ℕ, ∀ (l : ℕ) [Fact l.Prime], c < l →
    ∃ (D : Type) (_ : Field D) (_ : NumberField D),
    ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Algebra D L],
    ∃ ρ : (L ≃ₐ[ℚ] L) →* Matrix (Fin 2) (Fin 2) (ZMod l),
      (∀ W : Submodule (ZMod l) (Fin 2 → ZMod l),
        (∀ (g : L ≃ₐ[ℚ] L) x, x ∈ W → (ρ g).mulVec x ∈ W) → W = ⊥ ∨ W = ⊤) ∧
      (∃ B : ℕ, ∀ q : ℕ, q.Prime → B < q →
        ∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver (Ideal.span {(q : ℤ)}))
          (_ : Finite (𝓞 L ⧸ Q)), let g := arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q
        (ρ g).trace = (E.LFunction q : ZMod l) ∧ (ρ g).det = (q : ZMod l)) ∧
      ∃ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver v.asIdeal) (_ : Finite (𝓞 L ⧸ Q)),
        let g := arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q
        let V := M.reduction R
        let F := Affine.Point.map (W' := V.toAffine) (FiniteField.frobeniusAlgHom k (AlgebraicClosure k))
        (∃ i ∈ Q.inertia (L ≃ₐ[ℚ] L), ρ i ≠ 1) ∧ (ρ g).det = (p : ZMod l) ∧
        ∃ (r : ZMod l →+ (V.baseChange (AlgebraicClosure k)).toAffine.Point)
          (u : ZMod l) (z : Fin 2 → ZMod l),
          Function.Injective r ∧ F (r 1) = r u ∧ z ≠ 0 ∧ (ρ g).mulVec z = u • z

/-- Transfer traces and kernels from agreement outside a finite set. -/
def H3 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (l : ℕ) [Fact l.Prime], 2 < l →
    ∀ ρ τ : (L ≃ₐ[ℚ] L) →* Matrix (Fin 2) (Fin 2) (ZMod l),
    (∀ W : Submodule (ZMod l) (Fin 2 → ZMod l),
      (∀ (g : L ≃ₐ[ℚ] L) x, x ∈ W → (ρ g).mulVec x ∈ W) → W = ⊥ ∨ W = ⊤) →
    ∀ B : ℕ, (∀ q : ℕ, q.Prime → B < q →
      ∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver (Ideal.span {(q : ℤ)}))
        (_ : Finite (𝓞 L ⧸ Q)),
      let g := arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q
      (ρ g).trace = (τ g).trace ∧ (ρ g).det = (τ g).det) →
    (∀ i, (ρ i).trace = (τ i).trace) ∧ ∀ i, τ i = 1 → ρ i = 1

/-- The local Euler coefficient is the sign of Frobenius on the reduced torus. -/
def H4 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) (v : HeightOneSpectrum (𝓞 ℚ)),
    let R := v.adicCompletionIntegers ℚ
    let M := (E.baseChange (v.adicCompletion ℚ)).minimal R
    let k := IsLocalRing.ResidueField R
    let p := Nat.card k
    M.HasMultiplicativeReduction R → ∀ [Fintype k],
    let V := M.reduction R
    let F := Affine.Point.map (W' := V.toAffine) (FiniteField.frobeniusAlgHom k (AlgebraicClosure k))
    (E.LFunction p = 1 ∨ E.LFunction p = -1) ∧
      ∀ P : (V.baseChange (AlgebraicClosure k)).toAffine.Point, F P = (E.LFunction p * p) • P

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1.H4 := by
  intro modular elliptic compare localSign A B hd E N hN supp f hne hf v hm p hp x y hxy
  have hΔ : E.Δ ≠ 0 := by
    have e : E.Δ = -16 * (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2) := by
      simp only [E, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]
      ring
    rw [e]
    exact mul_ne_zero (by norm_num) (by exact_mod_cast hd)
  have hdvd : p ∣ N := (supp v).mpr hm.not_hasGoodReduction
  have hpos : 0 < p := Nat.pos_of_dvd_of_pos hdvd hN
  let k := IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)
  haveI : Finite k := (Nat.card_pos_iff.mp hpos).2
  letI : Fintype k := Fintype.ofFinite k
  obtain ⟨a, ha⟩ := modular N hN E.LFunction f hne hf v hdvd hp x y hxy
  obtain ⟨c, hc⟩ := elliptic E hΔ v hm
  obtain ⟨l, h₀, hl⟩ := Nat.exists_infinite_primes (a+c+p+3)
  haveI : Fact l.Prime := ⟨hl⟩
  obtain ⟨D, fD, nD, hplane⟩ := hc l (by omega)
  obtain ⟨L, fL, nL, gL, alg, τ, ⟨B₁, hτ⟩, hlocal⟩ := ha l (by omega) D
  obtain ⟨ρ, hirr, ⟨B₂, hρ⟩, Q, hQ, hq, hfin, ⟨i, hi, hi'⟩, hdet, r, u, z,
    hr, hF, hz, heig⟩ := hplane L
  obtain ⟨htr, hker⟩ := compare L l (by omega) ρ τ hirr (max B₁ B₂) (by
    intro q hqp hb J hJ hj hfj
    obtain ⟨r₁,r₂⟩ := hρ q hqp (by omega) J hJ hj hfj
    obtain ⟨t₁,t₂⟩ := hτ q hqp (by omega) J hJ hj hfj
    exact ⟨r₁.trans t₁.symm, r₂.trans t₂.symm⟩)
  rcases hlocal Q hQ hq hfin with hbad | ⟨e, he, ht, hw⟩
  · exact (hi' (hker i (hbad i hi))).elim
  obtain ⟨hs, heq⟩ := localSign E v hm
  change E.LFunction p = 1 ∨ E.LFunction p = -1 at hs
  have hu : u = (E.LFunction p : ZMod l) * p := by
    apply hr
    rw [← hF, heq, ← map_zsmul, zsmul_eq_mul, mul_one, Int.cast_mul, Int.cast_natCast]
  have pn (n : ℕ) (hn : 0 < n) (hnl : n < l) : (n : ZMod l) ≠ 0 :=
    fun h => Nat.not_dvd_of_pos_of_lt hn hnl ((ZMod.natCast_eq_zero_iff n l).mp h)
  have h2 : (2 : ZMod l) ≠ 0 := by simpa using pn 2 (by decide) (by omega)
  have hp1 : (p : ZMod l) + 1 ≠ 0 := by simpa using pn (p+1) (by omega) (by omega)
  let g := arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q
  have hs' : (E.LFunction p : ZMod l) = 1 ∨ (E.LFunction p : ZMod l) = -1 := by
    rcases hs with h | h <;> simp [h]
  rw [hu] at heig
  have e₁ := eigen_trace (ρ g) p (E.LFunction p) (pn p hpos (by omega)) hs' hdet z hz heig
  have e₂ := signs h2 _ _ hs he (mul_right_cancel₀ hp1 (e₁.symm.trans ((htr g).trans ht)))
  rw [e₂]
  exact hw

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1
