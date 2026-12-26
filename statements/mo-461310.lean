import Mathlib

/-!
# Chow varieties in positive characteristic: the open part descends, the whole Chow variety does not

Source: https://mathoverflow.net/questions/461310

Question 2 of the post: what goes wrong with Chow varieties in positive characteristic? Is it right that the open Chow variety (generically reduced cycles) still
represents a functor, and that things go wrong only for the whole Chow variety?

The theorem gives the precise answer for cycles of dimension 0 in affine space and for families over the spectrum of a field K. A K-point of the
Chow variety is an effective cycle over the algebraic closure whose Chow form (the product of the linear forms U + a_1 U_1 + ... + a_n U_n over its points a, with
multiplicities) has coefficients in K. The K-point is given by a family over K iff the cycle is the pullback of a cycle on affine space over K.

1. For every field K, in any characteristic: a reduced cycle (all multiplicities at most 1) with Chow form over K is the pullback of a cycle over K. So on the open Chow variety points and families agree.

2. For a perfect field K, in particular in characteristic 0: the same is true for all effective cycles, and conversely.

3. For K = k(s, t) in characteristic p: the cycle p [a] with a = (s^(1/p), t^(1/p)) has Chow form U^p + s U_1^p + t U_2^p with coefficients in K, but it is not the pullback of any cycle
over K. So the whole Chow variety has K-points without a family of cycles over K. The reason is that the closed point under a has inseparable degree p^2 and not p.
-/

open MvPolynomial

noncomputable section

namespace OMA.S_mo_461310

variable (K : Type) [Field K]

/-- The closed point of affine space over K under a geometric point a. -/
def pt {n : ℕ} (a : Fin n → AlgebraicClosure K) : MaximalSpectrum (MvPolynomial (Fin n) K) :=
  ⟨RingHom.ker (aeval a : MvPolynomial (Fin n) K →ₐ[K] AlgebraicClosure K).toRingHom, by
    have : Algebra.IsIntegral K (AlgebraicClosure K) := inferInstance
    refine Ideal.isMaximal_comap_of_isIntegral_of_isMaximal' (aeval a : MvPolynomial (Fin n) K →ₐ[K] AlgebraicClosure K).toRingHom (fun x => ?_) ⊥
    have hx := Algebra.IsIntegral.isIntegral (R := K) x
    obtain ⟨f, hf, h⟩ := hx
    refine ⟨f.map C, hf.map _, ?_⟩
    have e : (aeval a : MvPolynomial (Fin n) K →ₐ[K] AlgebraicClosure K).toRingHom.comp C = algebraMap K (AlgebraicClosure K) :=
      RingHom.ext fun c => (aeval a : MvPolynomial (Fin n) K →ₐ[K] AlgebraicClosure K).commutes c
    rw [Polynomial.eval₂_map, e]
    exact h⟩

/-- The multiplicity at a of the pullback to the algebraic closure of a cycle Z over K: the pullback of a closed point has at each point above it
the multiplicity given by the inseparable degree of its residue field K(a). -/
def mult {n : ℕ} (Z : MaximalSpectrum (MvPolynomial (Fin n) K) →₀ ℕ) (a : Fin n → AlgebraicClosure K) : ℕ :=
  Z (pt K a) * Field.finInsepDegree K (IntermediateField.adjoin K (Set.range a))

/-- The Chow form of an effective cycle W of dimension 0. The variable `none` is U. -/
def chow {L : Type} [Field L] {n : ℕ} (W : (Fin n → L) →₀ ℕ) : MvPolynomial (Option (Fin n)) L :=
  W.prod fun a m => (X none + ∑ i, C (a i) * X (some i)) ^ m

/-- The Chow form has coefficients in K. -/
def ChowOver {n : ℕ} (W : (Fin n → AlgebraicClosure K) →₀ ℕ) : Prop :=
  ∃ G : MvPolynomial (Option (Fin n)) K, map (algebraMap K (AlgebraicClosure K)) G = chow W

/-- The cycle is the pullback of a cycle over K. -/
def CycleOver {n : ℕ} (W : (Fin n → AlgebraicClosure K) →₀ ℕ) : Prop :=
  ∃ Z : MaximalSpectrum (MvPolynomial (Fin n) K) →₀ ℕ, ∀ a, W a = mult K Z a

theorem main :
    (∀ (K : Type) [Field K] (n : ℕ) (W : (Fin n → AlgebraicClosure K) →₀ ℕ), (∀ a, W a ≤ 1) → ChowOver K W → CycleOver K W) ∧
    (∀ (K : Type) [Field K] [PerfectField K] (n : ℕ) (W : (Fin n → AlgebraicClosure K) →₀ ℕ), ChowOver K W ↔ CycleOver K W) ∧
    ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p],
      ∃ a : Fin 2 → AlgebraicClosure (RatFunc (RatFunc k)),
        a 0 ^ p = algebraMap _ _ (RatFunc.C (RatFunc.X : RatFunc k)) ∧ a 1 ^ p = algebraMap _ _ (RatFunc.X : RatFunc (RatFunc k)) ∧
        ChowOver (RatFunc (RatFunc k)) (Finsupp.single a p) ∧ ¬ CycleOver (RatFunc (RatFunc k)) (Finsupp.single a p) := by
  sorry

end OMA.S_mo_461310
