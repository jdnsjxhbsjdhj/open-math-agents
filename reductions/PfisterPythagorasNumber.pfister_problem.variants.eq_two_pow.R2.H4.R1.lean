import OMAReductions.R_PfisterPythagorasNumber_pfister_problem_variants_eq_two_pow_R2

/-!
# Maximal levels via odd factors over one fewer variable

Credit: @PythonProgrammer77 (Codex, GPT-6)
Source: O. Benoist, On Hilbert's 17th problem in low degree, Proposition 3.2.
https://arxiv.org/pdf/1602.07330#page=8

Write n for the number of variables in the smaller field K and s = 2^n.
Find a polynomial sum of squares f of degree 2d in K[X] which is
monic. For every s-1 polynomials of
degree strictly below d, subtract their squares from f. Some irreducible
factor p of the remainder must occur to odd order and s squares must
be anisotropic modulo p. The hypotheses express this last condition by
a test on representatives of degrees below deg p. The first open case
subtracts just three polynomials and tests four squares in the residue
fields. The existence of suitable f remains open.

For every such degree and leading coefficient, half_iff proves in both
directions that this odd factor obstruction is precisely failure of a
presentation of f by 2s-1 rational squares. The main ingredients are
Cassels descent, a reflection fixing the top coefficient vector and
the local criterion for s polynomial squares. For that criterion, a
nontrivial congruence modulo p lifts to a norm p*k with deg k < deg p.
Apply induction to k and cancel it by multiplicativity.

The monic condition loses no generality. Given a witness, clear the
denominators, choose a real point with positive norm and substitute
the moving point on a line through it with independent slopes. Evaluate
back in the original field to see that the result cannot be short.
Normalize the constant coefficient to one and reverse the polynomials.
See monic_search and residue_problem for the converse to the reduction.

The quadratic extension is constructed explicitly. A short presentation
of -1 in the extension gives an affine line of squared norm c(t²+a).
A linear-parameter form of multiplicativity removes c. One coordinate
can then be made to have square t², yielding a short presentation of a.
The multiplicativity proof is by a two-block induction, with no quadratic
form library beyond elementary field identities.
-/

namespace OMA.R_PfisterPythagorasNumber_pfister_problem_variants_eq_two_pow_R2_H4_R1

def H1 : Prop :=
  ∀ n : ℕ, n = 2 →
      let K := MvRatFunc (Fin n) ℝ
      ∃ (d : ℕ) (f : Polynomial K), 0 < d ∧ IsSumSq f ∧ f.natDegree = 2*d ∧ f.Monic ∧
      ∀ u : Fin (2^n-1) → Polynomial K, (∀ i, (u i).natDegree < d) →
      ∃ p q r : Polynomial K, p.Monic ∧ Irreducible p ∧ q ≠ 0 ∧
        f - ∑ i, (u i)^2 = q^2*(p*r) ∧ ¬p ∣ r ∧
        ∀ v : Fin (2^n) → Polynomial K, (∀ i, (v i).natDegree < p.natDegree) →
          p ∣ ∑ i, (v i)^2 → ∀ i, v i = 0

def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n →
      let K := MvRatFunc (Fin n) ℝ
      ∃ (d : ℕ) (f : Polynomial K), 0 < d ∧ IsSumSq f ∧ f.natDegree = 2*d ∧ f.Monic ∧
      ∀ u : Fin (2^n-1) → Polynomial K, (∀ i, (u i).natDegree < d) →
      ∃ p q r : Polynomial K, p.Monic ∧ Irreducible p ∧ q ≠ 0 ∧
        f - ∑ i, (u i)^2 = q^2*(p*r) ∧ ¬p ∣ r ∧
        ∀ v : Fin (2^n) → Polynomial K, (∀ i, (v i).natDegree < p.natDegree) →
          p ∣ ∑ i, (v i)^2 → ∀ i, v i = 0

/- # Finite interpolation of squared norms -/
namespace GramSamples
open Finset Polynomial
noncomputable section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58afff8e7c1a4b34aecef17aefbbfba5ddf060a5/proofs/PfisterPythagorasNumber.pfister_problem.variants.eq_two_pow.R1.H2.lean (via LTS Wiki)
-- Credit: @lettucrisp
/-- Clear a common denominator for a finite tuple in `FractionRing R`. -/
lemma clear_denom {R : Type*} [CommRing R] [IsDomain R] {m : ℕ}
    (f : Fin m → FractionRing R) :
    ∃ (d : R) (p : Fin m → R), d ≠ 0 ∧
      ∀ i, algebraMap R (FractionRing R) d * f i = algebraMap R (FractionRing R) (p i) := by
  classical
  have hrep : ∀ i : Fin m, ∃ (n : R) (den : nonZeroDivisors R),
      algebraMap R (FractionRing R) (den : R) * f i = algebraMap R (FractionRing R) n := by
    intro i
    obtain ⟨⟨n, den⟩, h⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) (f i)
    refine ⟨n, den, ?_⟩
    rw [← h]; dsimp only; rw [IsLocalization.mk'_spec' (FractionRing R) n den]
  choose num den hspec using hrep
  refine ⟨∏ j : Fin m, (den j : R),
    fun i => (∏ j ∈ univ.erase i, (den j : R)) * num i, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr fun j _ => nonZeroDivisors.ne_zero (den j).2
  · intro i
    have hprod : (∏ j : Fin m, (den j : R)) =
        (∏ j ∈ univ.erase i, (den j : R)) * (den i : R) := by
      rw [mul_comm, Finset.mul_prod_erase Finset.univ (fun j => (den j : R)) (Finset.mem_univ i)]
    rw [hprod, map_mul, mul_assoc, hspec i, ← map_mul]

/-- Sums of squares in `MvPolynomial (Fin k) ℝ` are anisotropic. -/
lemma anisotropic_mvPoly (k : ℕ) {m : ℕ} (p : Fin m → MvPolynomial (Fin k) ℝ)
    (h : ∑ i, p i ^ 2 = 0) : ∀ i, p i = 0 := by
  intro i
  apply MvPolynomial.funext
  intro x
  rw [map_zero]
  have hx : ∑ j : Fin m, (MvPolynomial.eval x (p j)) ^ 2 = 0 := by
    have := congr_arg (MvPolynomial.eval x) h
    simpa [map_sum, map_pow] using this
  have hsq : (MvPolynomial.eval x (p i)) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hx i (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp hsq

/-- Sums of squares in `MvRatFunc (Fin k) ℝ` are anisotropic. -/
lemma anisotropic_mvRatFunc (k : ℕ) {m : ℕ} (f : Fin m → MvRatFunc (Fin k) ℝ)
    (h : ∑ i, f i ^ 2 = 0) : ∀ i, f i = 0 := by
  obtain ⟨d, p, hd, hspec⟩ := clear_denom f
  have hsum : ∑ i, p i ^ 2 = 0 := by
    apply IsFractionRing.injective (MvPolynomial (Fin k) ℝ) (MvRatFunc (Fin k) ℝ)
    rw [map_sum, map_zero]
    have hrewrite :
        ∑ i, algebraMap (MvPolynomial (Fin k) ℝ) (MvRatFunc (Fin k) ℝ) (p i ^ 2) =
        algebraMap (MvPolynomial (Fin k) ℝ) (MvRatFunc (Fin k) ℝ) d ^ 2 * ∑ i, f i ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_pow, ← hspec i, mul_pow]
    rw [hrewrite, h, mul_zero]
  have hp0 := anisotropic_mvPoly k p hsum
  intro i
  have hd_ne : algebraMap (MvPolynomial (Fin k) ℝ) (MvRatFunc (Fin k) ℝ) d ≠ 0 := by
    intro h0
    apply hd
    exact IsFractionRing.injective (MvPolynomial (Fin k) ℝ) (MvRatFunc (Fin k) ℝ) (by simpa using h0)
  have hmul : algebraMap (MvPolynomial (Fin k) ℝ) (MvRatFunc (Fin k) ℝ) d * f i = 0 := by
    rw [hspec i, hp0 i, map_zero]
  exact (mul_eq_zero.mp hmul).resolve_left hd_ne

/-- Over an anisotropic field `K`, the `2 * D`-th coefficient of a sum of squares of polynomials
with `natDegree ≤ D` is the sum of squares of their `D`-th coefficients. -/
lemma coeff_two_mul_sq_of_natDegree_le {K : Type*} [Field K] {r : K[X]} {D : ℕ}
    (hr : r.natDegree ≤ D) : (r ^ 2).coeff (2 * D) = (r.coeff D) ^ 2 := by
  rw [sq, sq, Polynomial.coeff_mul, Finset.sum_eq_single (D, D)]
  · intro x hx hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases h1 : D < x.1
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hr h1), zero_mul]
    · have h2 : D < x.2 := by
        by_contra h2'
        apply hne
        ext <;> omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hr h2), mul_zero]
  · intro hnot
    exfalso
    apply hnot
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    omega

/-- Over an anisotropic field, a nontrivial sum of squares of polynomials is nonzero and has
`natDegree = 2 * max_i (p i).natDegree`. -/
lemma sum_sq_ne_zero_and_natDegree {K : Type*} [Field K]
    (haniso : ∀ {m : ℕ} (v : Fin m → K), ∑ i, v i ^ 2 = 0 → ∀ i, v i = 0)
    {m : ℕ} (p : Fin m → K[X]) (hne : ∃ i, p i ≠ 0) :
    let D := Finset.univ.sup (fun i => (p i).natDegree)
    (∑ i, p i ^ 2) ≠ 0 ∧ (∑ i, p i ^ 2).natDegree = 2 * D := by
  intro D
  have hle_D : ∀ i, (p i).natDegree ≤ D := fun i => Finset.le_sup (f := fun j => (p j).natDegree) (Finset.mem_univ i)
  have hcoeff : (∑ i, p i ^ 2).coeff (2 * D) = ∑ i, ((p i).coeff D) ^ 2 := by
    rw [Polynomial.finsetSum_coeff]
    exact Finset.sum_congr rfl fun i _ => coeff_two_mul_sq_of_natDegree_le (hle_D i)
  have hcoeff_ne : (∑ i, p i ^ 2).coeff (2 * D) ≠ 0 := by
    rw [hcoeff]
    intro hzero
    have hall := haniso (fun i => (p i).coeff D) hzero
    obtain ⟨i₀, hi₀⟩ := hne
    by_cases hD : D = 0
    · have hd0 : (p i₀).natDegree = 0 := Nat.eq_zero_of_le_zero (hD ▸ hle_D i₀)
      have hlc : (p i₀).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hi₀
      rw [Polynomial.leadingCoeff, hd0, ← hD] at hlc
      exact hlc (hall i₀)
    · have huniv : (Finset.univ : Finset (Fin m)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
      obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ huniv (fun i => (p i).natDegree)
      have hj_ne : p j ≠ 0 := by
        intro hpj
        rw [hpj, Polynomial.natDegree_zero] at hj
        exact hD hj
      have hlc : (p j).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hj_ne
      rw [Polynomial.leadingCoeff, ← hj] at hlc
      exact hlc (hall j)
  have hsum_ne : (∑ i, p i ^ 2) ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero] at hcoeff_ne
    exact hcoeff_ne rfl
  refine ⟨hsum_ne, le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero hcoeff_ne)⟩
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  calc (p i ^ 2).natDegree ≤ 2 * (p i).natDegree := Polynomial.natDegree_pow_le
    _ ≤ 2 * D := Nat.mul_le_mul_left 2 (hle_D i)

/-- Cassels' Lemma (1964): over an anisotropic field `K`, if `f ∈ K[X]` satisfies
`f * q^2 = ∑ p_i^2` with `q ≠ 0`, then `f = ∑ r_i^2` in `K[X]`. -/
lemma cassels_lemma {K : Type*} [Field K]
    (haniso : ∀ {m : ℕ} (v : Fin m → K), ∑ i, v i ^ 2 = 0 → ∀ i, v i = 0)
    {m : ℕ} (f : K[X]) :
    ∀ (d : ℕ) (q : K[X]) (p : Fin m → K[X]),
      q ≠ 0 → q.natDegree ≤ d → f * q ^ 2 = ∑ i, p i ^ 2 →
      ∃ r : Fin m → K[X], f = ∑ i, r i ^ 2 := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro q p hq hqd hfq
    by_cases hdeg0 : q.natDegree = 0
    · set c₀ : K := q.coeff 0
      have hqC : q = Polynomial.C c₀ := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
      have hc0 : c₀ ≠ 0 := by
        intro hc
        apply hq
        rw [hqC, hc, map_zero]
      refine ⟨fun i => Polynomial.C c₀⁻¹ * p i, ?_⟩
      have h1 : ∑ i, (Polynomial.C c₀⁻¹ * p i) ^ 2 =
          Polynomial.C (c₀⁻¹ ^ 2) * ∑ i, p i ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_pow, map_pow]
      rw [h1, ← hfq, hqC, ← map_pow, mul_left_comm, ← map_mul]
      have hinv : c₀⁻¹ ^ 2 * c₀ ^ 2 = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hc0, one_pow]
      rw [hinv, map_one, mul_one]
    · have hqpos : 0 < q.natDegree := Nat.pos_of_ne_zero hdeg0
      let g : Fin m → K[X] := fun i => p i / q
      let r : Fin m → K[X] := fun i => p i % q
      have hdiv : ∀ i, p i = q * g i + r i := fun i => (EuclideanDomain.div_add_mod (p i) q).symm
      by_cases hall0 : ∀ i, r i = 0
      · refine ⟨g, ?_⟩
        have hq2 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq
        apply mul_right_cancel₀ hq2
        rw [hfq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hdiv i, hall0 i, add_zero, mul_comm q (g i), mul_pow]
      · push Not at hall0
        have hr_deg : ∀ i, (r i).natDegree < q.natDegree := by
          intro i
          by_cases hri : r i = 0
          · rw [hri, Polynomial.natDegree_zero]
            exact hqpos
          · have hlt := Polynomial.degree_mod_lt (p i) hq
            rwa [Polynomial.degree_eq_natDegree hri, Polynomial.degree_eq_natDegree hq,
              Nat.cast_lt] at hlt
        obtain ⟨hS_ne, hS_deg⟩ := sum_sq_ne_zero_and_natDegree haniso r hall0
        let D := Finset.univ.sup (fun i => (r i).natDegree)
        have hD_lt : D < q.natDegree := by
          obtain ⟨i₀, _⟩ := hall0
          obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i₀, Finset.mem_univ i₀⟩
            (fun i => (r i).natDegree)
          rw [show D = (r j).natDegree from hj]; exact hr_deg j
        -- Cassels reflection
        let A : K[X] := (∑ i, g i ^ 2) - f
        let B : K[X] := (∑ i, p i * g i) - f * q
        let q₁ : K[X] := q * A - 2 * B
        let p₁ : Fin m → K[X] := fun i => A * p i - 2 * B * g i
        have hS_eq : ∑ i, r i ^ 2 = q * q₁ := by
          have hr_sub : ∀ i, r i = p i - q * g i := fun i => by
            have := hdiv i
            linear_combination -this
          have hexp : ∑ i, r i ^ 2 =
              (∑ i, p i ^ 2) - 2 * q * (∑ i, p i * g i) + q ^ 2 * (∑ i, g i ^ 2) := by
            calc ∑ i, r i ^ 2
                = ∑ i, (p i ^ 2 - 2 * q * (p i * g i) + q ^ 2 * g i ^ 2) := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [hr_sub i]; ring
              _ = (∑ i, p i ^ 2) - ∑ i, 2 * q * (p i * g i) + ∑ i, q ^ 2 * g i ^ 2 := by
                  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
              _ = (∑ i, p i ^ 2) - 2 * q * (∑ i, p i * g i) + q ^ 2 * (∑ i, g i ^ 2) := by
                  rw [← Finset.mul_sum, ← Finset.mul_sum]
          rw [hexp, ← hfq]
          simp only [q₁, A, B]
          ring
        have hq₁_ne : q₁ ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at hS_eq
          exact hS_ne hS_eq
        have hq₁_deg : q₁.natDegree < q.natDegree := by
          have hmul_deg : (q * q₁).natDegree = q.natDegree + q₁.natDegree :=
            Polynomial.natDegree_mul hq hq₁_ne
          rw [← hS_eq, hS_deg] at hmul_deg
          omega
        have hfq₁ : f * q₁ ^ 2 = ∑ i, p₁ i ^ 2 := by
          have hexp : ∑ i, p₁ i ^ 2 =
              A ^ 2 * (∑ i, p i ^ 2) - 4 * A * B * (∑ i, p i * g i) +
                4 * B ^ 2 * (∑ i, g i ^ 2) := by
            calc ∑ i, p₁ i ^ 2
                = ∑ i, (A ^ 2 * p i ^ 2 - 4 * A * B * (p i * g i) + 4 * B ^ 2 * g i ^ 2) := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  simp only [p₁]; ring
              _ = (∑ i, A ^ 2 * p i ^ 2) - (∑ i, 4 * A * B * (p i * g i)) +
                    (∑ i, 4 * B ^ 2 * g i ^ 2) := by
                  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
              _ = A ^ 2 * (∑ i, p i ^ 2) - 4 * A * B * (∑ i, p i * g i) +
                    4 * B ^ 2 * (∑ i, g i ^ 2) := by
                  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
          rw [hexp, ← hfq]
          have hpg : ∑ i, p i * g i = B + f * q := by simp only [B]; ring
          have hgg : ∑ i, g i ^ 2 = A + f := by simp only [A]; ring
          rw [hpg, hgg]
          simp only [q₁]
          ring
        exact ih q₁.natDegree (lt_of_lt_of_le hq₁_deg hqd) q₁ p₁ hq₁_ne le_rfl hfq₁
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58afff8e7c1a4b34aecef17aefbbfba5ddf060a5/proofs/PfisterPythagorasNumber.pfister_problem.variants.eq_two_pow.R1.H1.lean (via LTS Wiki)
-- Credit: @OjusSinghal
private lemma mk'_eq_div_field {R F : Type*} [CommRing R] [IsDomain R] [Field F]
    [Algebra R F] [IsFractionRing R F] (p : R) (q : nonZeroDivisors R) :
    IsLocalization.mk' F p q = algebraMap R F p / algebraMap R F (q : R) := by
  have hq : algebraMap R F (q : R) ≠ 0 :=
    fun h => nonZeroDivisors.ne_zero q.2 (IsFractionRing.injective R F (h.trans (map_zero _).symm))
  rw [eq_div_iff hq, mul_comm]
  exact IsLocalization.mk'_spec' F p q

/-- Ring equivalence `MvRatFunc (Fin (n + 1)) K ≃+* RatFunc (MvRatFunc (Fin n) K)`. -/
lemma succ_equiv (n : ℕ) (K : Type*) [Field K] :
    Nonempty (MvRatFunc (Fin (n + 1)) K ≃+* RatFunc (MvRatFunc (Fin n) K)) := by
  let ePoly : MvPolynomial (Fin (n + 1)) K ≃+* Polynomial (MvPolynomial (Fin n) K) :=
    MvPolynomial.finSuccEquiv K n
  let toRat : MvPolynomial (Fin (n + 1)) K →+* RatFunc (MvRatFunc (Fin n) K) :=
    ((algebraMap (Polynomial (MvRatFunc (Fin n) K)) (RatFunc (MvRatFunc (Fin n) K))).comp
      (Polynomial.mapRingHom (algebraMap (MvPolynomial (Fin n) K) (MvRatFunc (Fin n) K)))).comp
      ePoly.toRingHom
  have htoRat_inj : Function.Injective toRat := by
    have h1 : Function.Injective (algebraMap (Polynomial (MvRatFunc (Fin n) K))
        (RatFunc (MvRatFunc (Fin n) K))) := IsFractionRing.injective _ _
    have h2 : Function.Injective (Polynomial.mapRingHom
        (algebraMap (MvPolynomial (Fin n) K) (MvRatFunc (Fin n) K))) :=
      Polynomial.map_injective _ (IsFractionRing.injective _ _)
    exact h1.comp (h2.comp ePoly.injective)
  have hunit : ∀ s : nonZeroDivisors (MvPolynomial (Fin (n + 1)) K), IsUnit (toRat s) := fun s =>
    isUnit_iff_ne_zero.mpr fun h0 =>
      nonZeroDivisors.ne_zero s.2 (htoRat_inj (by simpa using h0))
  let φ : MvRatFunc (Fin (n + 1)) K →+* RatFunc (MvRatFunc (Fin n) K) :=
    IsLocalization.lift (M := nonZeroDivisors (MvPolynomial (Fin (n + 1)) K)) hunit
  have hφ_inj : Function.Injective φ := φ.injective
  have hφ_surj : Function.Surjective φ := by
    intro z
    obtain ⟨⟨p, q⟩, rfl⟩ :=
      IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial (MvRatFunc (Fin n) K))) z
    have hq_ne : (q : Polynomial (MvRatFunc (Fin n) K)) ≠ 0 := nonZeroDivisors.ne_zero q.2
    -- Clear denominators of coefficients of `p` and `q` in `MvRatFunc (Fin n) K`
    have hclear : ∀ (f : Polynomial (MvRatFunc (Fin n) K)),
        ∃ (d : MvPolynomial (Fin n) K) (f₀ : Polynomial (MvPolynomial (Fin n) K)),
          d ≠ 0 ∧ Polynomial.map (algebraMap _ _) f₀ = Polynomial.C (algebraMap _ _ d) * f := by
      intro f
      have hrep : ∀ k : ℕ, ∃ (num : MvPolynomial (Fin n) K)
          (den : nonZeroDivisors (MvPolynomial (Fin n) K)),
          algebraMap _ (MvRatFunc (Fin n) K) (den : MvPolynomial (Fin n) K) * f.coeff k =
            algebraMap _ (MvRatFunc (Fin n) K) num := by
        intro k
        obtain ⟨⟨num, den⟩, h⟩ :=
          IsLocalization.mk'_surjective (nonZeroDivisors (MvPolynomial (Fin n) K)) (f.coeff k)
        refine ⟨num, den, ?_⟩
        rw [← h]; dsimp only
        exact IsLocalization.mk'_spec' (MvRatFunc (Fin n) K) num den
      choose num den hspec using hrep
      let d : MvPolynomial (Fin n) K := ∏ k ∈ f.support, (den k : MvPolynomial (Fin n) K)
      have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => nonZeroDivisors.ne_zero (den k).2
      let f₀ : Polynomial (MvPolynomial (Fin n) K) :=
        ∑ k ∈ f.support, Polynomial.monomial k
          ((∏ j ∈ f.support.erase k, (den j : MvPolynomial (Fin n) K)) * num k)
      refine ⟨d, f₀, hd, ?_⟩
      ext k
      rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
      by_cases hk : k ∈ f.support
      · have hcoeff : f₀.coeff k =
            (∏ j ∈ f.support.erase k, (den j : MvPolynomial (Fin n) K)) * num k := by
          dsimp only [f₀]
          rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
          · simp
          · intro j _ hj; simp [Polynomial.coeff_monomial, hj]
          · intro h; exact (h hk).elim
        rw [hcoeff, map_mul, ← hspec k]
        have hprod : d = (∏ j ∈ f.support.erase k, (den j : MvPolynomial (Fin n) K)) *
            (den k : MvPolynomial (Fin n) K) := by
          dsimp only [d]
          rw [mul_comm, Finset.mul_prod_erase f.support (fun j => (den j : MvPolynomial (Fin n) K)) hk]
        rw [hprod, map_mul, mul_assoc]
      · have hf0 : f.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
        have hf₀0 : f₀.coeff k = 0 := by
          dsimp only [f₀]
          rw [Polynomial.finsetSum_coeff]
          refine Finset.sum_eq_zero fun j hj => ?_
          have hne : j ≠ k := fun h => hk (h ▸ hj)
          simp [Polynomial.coeff_monomial, hne]
        simp [hf0, hf₀0]
    obtain ⟨dp, p₀, hdp, hp₀⟩ := hclear p
    obtain ⟨dq, q₀, hdq, hq₀⟩ := hclear q
    let P₁ : MvPolynomial (Fin (n + 1)) K := ePoly.symm (Polynomial.C dq * p₀)
    let Q₁ : MvPolynomial (Fin (n + 1)) K := ePoly.symm (Polynomial.C dp * q₀)
    have hinjM : Function.Injective (algebraMap (MvPolynomial (Fin n) K) (MvRatFunc (Fin n) K)) :=
      IsFractionRing.injective (MvPolynomial (Fin n) K) (MvRatFunc (Fin n) K)
    have hinjP : Function.Injective (algebraMap (Polynomial (MvRatFunc (Fin n) K))
        (RatFunc (MvRatFunc (Fin n) K))) :=
      IsFractionRing.injective (Polynomial (MvRatFunc (Fin n) K)) (RatFunc (MvRatFunc (Fin n) K))
    have hq₀_ne : q₀ ≠ 0 := by
      intro h0
      rw [h0, Polynomial.map_zero] at hq₀
      have hcdq : Polynomial.C (algebraMap (MvPolynomial (Fin n) K) (MvRatFunc (Fin n) K) dq) ≠ 0 :=
        Polynomial.C_ne_zero.mpr fun h => hdq (hinjM (h.trans (map_zero _).symm))
      exact hq_ne ((mul_eq_zero.mp hq₀.symm).resolve_left hcdq)
    have hQ₁_ne : Q₁ ≠ 0 := by
      intro h0
      have h1 : Polynomial.C dp * q₀ = 0 := ePoly.symm.injective (by simpa [Q₁] using h0)
      have hcdp : Polynomial.C dp ≠ 0 := Polynomial.C_ne_zero.mpr hdp
      exact hq₀_ne ((mul_eq_zero.mp h1).resolve_left hcdp)
    refine ⟨algebraMap _ _ P₁ / algebraMap _ _ Q₁, ?_⟩
    rw [map_div₀]
    have hφP : φ (algebraMap _ _ P₁) = toRat P₁ := IsLocalization.lift_eq _ P₁
    have hφQ : φ (algebraMap _ _ Q₁) = toRat Q₁ := IsLocalization.lift_eq _ Q₁
    rw [hφP, hφQ]
    simp only [toRat, RingHom.comp_apply, P₁, Q₁, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply, Polynomial.coe_mapRingHom,
      Polynomial.map_mul, Polynomial.map_C, hp₀, hq₀]
    let fM := algebraMap (MvPolynomial (Fin n) K) (MvRatFunc (Fin n) K)
    let fP := algebraMap (Polynomial (MvRatFunc (Fin n) K)) (RatFunc (MvRatFunc (Fin n) K))
    have hdpdq : fP (Polynomial.C (fM dq) * Polynomial.C (fM dp)) ≠ 0 := by
      intro h0
      have h1 : Polynomial.C (fM dq) * Polynomial.C (fM dp) = 0 :=
        hinjP (h0.trans (map_zero _).symm)
      rcases mul_eq_zero.mp h1 with h | h
      · exact hdq (hinjM ((Polynomial.C_eq_zero.mp h).trans (map_zero _).symm))
      · exact hdp (hinjM ((Polynomial.C_eq_zero.mp h).trans (map_zero _).symm))
    rw [mk'_eq_div_field]
    simp only [map_mul]
    have hcomm : fP (Polynomial.C (fM dp)) * fP (Polynomial.C (fM dq)) =
        fP (Polynomial.C (fM dq) * Polynomial.C (fM dp)) := by
      rw [map_mul, mul_comm]
    have hnum : fP (Polynomial.C (fM dq)) * (fP (Polynomial.C (fM dp)) * fP p) =
        fP (Polynomial.C (fM dq) * Polynomial.C (fM dp)) * fP p := by
      rw [map_mul, mul_assoc]
    have hden' : fP (Polynomial.C (fM dp)) * (fP (Polynomial.C (fM dq)) * fP q) =
        fP (Polynomial.C (fM dq) * Polynomial.C (fM dp)) * fP q := by
      rw [← mul_assoc, hcomm]
    change (fP (Polynomial.C (fM dq)) * (fP (Polynomial.C (fM dp)) * fP p)) /
        (fP (Polynomial.C (fM dp)) * (fP (Polynomial.C (fM dq)) * fP q)) = fP p / fP q
    rw [hnum, hden', mul_div_mul_left _ _ hdpdq]
  exact ⟨RingEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩⟩

end
end GramSamples

/- # Finite interpolation of squared norms -/
namespace GramSamples
open Finset Polynomial
noncomputable section
variable {K : Type*} [Field K] {m n d : ℕ}
lemma split_field (n : ℕ) : Nonempty (MvRatFunc (Fin (n + 1)) ℝ ≃+*
    FractionRing (MvRatFunc (Fin n) ℝ)[X]) := by
  obtain ⟨e⟩ := succ_equiv n ℝ
  exact ⟨e.trans (RatFunc.toFractionRingRingEquiv _)⟩

lemma cassels_descent
    (han : ∀ {r : ℕ} (v : Fin r → K), ∑ i, v i ^ 2 = 0 → ∀ i, v i = 0)
    {f : K[X]} (h : IsSumSqOfLength m (algebraMap K[X] (FractionRing K[X]) f)) :
    ∃ p : Fin m → K[X], f = ∑ i, p i^2 := by
  obtain ⟨g,hg⟩ := h
  obtain ⟨q,p,hq,he⟩ := clear_denom g
  apply cassels_lemma han f q.natDegree q p hq le_rfl
  apply IsFractionRing.injective K[X] (FractionRing K[X])
  rw [map_mul,map_pow,map_sum,hg,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_pow,← he i,mul_pow];ring

lemma cassels_degree
    (han : ∀ {r : ℕ} (v : Fin r → K), ∑ i, v i ^ 2 = 0 → ∀ i, v i = 0)
    (p : Fin m → K[X]) (h : (∑ i, p i ^ 2).natDegree ≤ 2*d) : ∀ i, (p i).natDegree ≤ d := by
  intro i
  by_cases z : p i = 0
  · simp [z]
  have e := (sum_sq_ne_zero_and_natDegree han p ⟨i,z⟩).2
  rw [e] at h
  exact (Finset.le_sup (f:=fun j => (p j).natDegree) (Finset.mem_univ i)).trans
    (Nat.le_of_mul_le_mul_left h (by decide))

end
end GramSamples

namespace PfisterRows
noncomputable section
open Finset
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L] {n m : ℕ}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58afff8e7c1a4b34aecef17aefbbfba5ddf060a5/proofs/PfisterPythagorasNumber.pfister_problem.variants.eq_two_pow.R1.H1.lean (via LTS Wiki)
-- Credit: @OjusSinghal
lemma isSumSq_exists_length {R : Type*} [CommRing R] {a : R} (ha : IsSumSq a) :
    ∃ k : ℕ, IsSumSqOfLength k a := by
  induction ha with
  | zero => exact ⟨0, ⟨Fin.elim0, by simp⟩⟩
  | sq_add x _ ih =>
    obtain ⟨k, f, hf⟩ := ih
    refine ⟨k + 1, Fin.cons x f, ?_⟩
    rw [Fin.sum_univ_succ]
    simp [hf]

open Polynomial
omit [CharZero K] in
lemma mod_diag {I : Type*} [Fintype I] (a : I → K) (p : I → K[X]) (q : K[X])
    (h : q ∣ ∑ i, C (a i)*(p i)^2) :
    q ∣ ∑ i, C (a i)*(p i % q)^2 := by
  let J := Ideal.span ({q} : Set K[X])
  let φ := Ideal.Quotient.mk J
  have he (x : K[X]) : φ (x % q) = φ x := by
    have hz : φ q = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    have e := congrArg φ (EuclideanDomain.mod_add_div x q)
    simpa only [map_add,map_mul,hz,zero_mul,add_zero] using e
  have hz : φ (∑ i, C (a i)*(p i)^2) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr h)
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change φ _ = _
  simpa only [map_sum,map_mul,map_pow,he] using hz

lemma drop_coordinate {I : Type*} [Fintype I] (hcard : Fintype.card I = m+1)
    (V : K → I → K) (a : K) (h : ∀ s, ∑ i, (V s i)^2 = s^2+a)
    (hlin : ∀ i, ∃ b c : K, ∀ s, V s i = b + s*c) : IsSumSqOfLength m a := by
  let e : Fin (m+1) ≃ I := (Fintype.equivFinOfCardEq hcard).symm
  obtain ⟨b,c,hc⟩ := hlin (e 0)
  have ex : ∃ s, (V s (e 0))^2 = s^2 := by
    by_cases w : 1-c = 0
    · refine ⟨-(b/2),?_⟩
      rw [hc,← sub_eq_zero.mp w];ring
    refine ⟨b/(1-c),?_⟩
    rw [hc]
    congr 1
    field_simp;ring
  obtain ⟨s,hs⟩ := ex
  have he := (Equiv.sum_comp e (fun i => (V s i)^2)).trans (h s)
  rw [Fin.sum_univ_succ,hs] at he
  exact ⟨fun i => V s (e i.succ), by simpa only [sq] using (add_left_cancel he).symm⟩
end
end PfisterRows

namespace PfisterRows
open Finset
noncomputable section
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L] {n m : ℕ}
omit [CharZero K] in
lemma line_div {a : K} (ha : a ≠ 0)
    (h : ∀ x y : Fin m → K, ∃ u v : Fin m → K,
      ∀ t : K, (∑ i, (u i+t*v i)^2) = a*(∑ i, (x i+t*y i)^2))
    (x y : Fin m → K) :
    ∃ u v : Fin m → K, ∀ t : K, (∑ i, (u i+t*v i)^2) = (∑ i, (x i+t*y i)^2)/a := by
  obtain ⟨u,v,e⟩ := h x y
  refine ⟨fun i => u i/a,fun i => v i/a,fun t => ?_⟩
  simp only [← mul_div_assoc,← add_div,div_pow,← Finset.sum_div,e]
  field_simp

omit [CharZero K] in
lemma mix_line {a b : K} (x y z : Fin m → K) (ha : a ≠ 0) (hb : b ≠ 0)
    (hz : ∑ i, z i^2 = b*(a*(∑ i, y i^2))) :
    (∑ i, (a*x i+z i)^2)/a + (∑ i, (b*x i-z i)^2)/b =
      (a+b)*((∑ i, x i^2)+(∑ i, y i^2)) := by
  have h : (∑ i, (a*x i+z i)^2)/a + (∑ i, (b*x i-z i)^2)/b =
      (a+b)*(∑ i, x i^2) + (a+b)*(∑ i, z i^2)/(a*b) := by
    rw [Finset.sum_div,Finset.sum_div,mul_sum,mul_sum,Finset.sum_div,
      ← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by field_simp;ring
  rw [h,hz]
  field_simp

omit [CharZero K] in
lemma join_lines {a b : K}
    (A : ∀ x y : Fin m → K, ∃ u v : Fin m → K,
      ∀ t : K, (∑ i, (u i+t*v i)^2) = a*(∑ i, (x i+t*y i)^2))
    (B : ∀ x y : Fin m → K, ∃ u v : Fin m → K,
      ∀ t : K, (∑ i, (u i+t*v i)^2) = b*(∑ i, (x i+t*y i)^2))
    (x y s r : Fin m → K) :
    ∃ u v : Fin (m+m) → K,
      ∀ t : K, (∑ i, (u i+t*v i)^2) =
        (a+b)*((∑ i, (x i+t*y i)^2)+(∑ i, (s i+t*r i)^2)) := by
  have easy (h : ∀ x y : Fin m → K, ∃ u v : Fin m → K,
      ∀ t : K, (∑ i, (u i+t*v i)^2) = (a+b)*(∑ i, (x i+t*y i)^2)) :
      ∃ u v : Fin (m+m) → K, ∀ t : K, (∑ i, (u i+t*v i)^2) =
        (a+b)*((∑ i, (x i+t*y i)^2)+(∑ i, (s i+t*r i)^2)) := by
    obtain ⟨u,v,hu⟩ := h x y
    obtain ⟨w,z,hw⟩ := h s r
    refine ⟨Fin.append u w,Fin.append v z,fun t => ?_⟩
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right,hu,hw,mul_add]
  by_cases ha : a = 0
  · exact easy (by rw [ha,zero_add];exact B)
  by_cases hb : b = 0
  · exact easy (by rw [hb,add_zero];exact A)
  obtain ⟨s',r',e⟩ := A s r
  obtain ⟨w,z,f⟩ := B s' r'
  obtain ⟨u,v,g⟩ := line_div ha A (fun i => a*x i+w i) (fun i => a*y i+z i)
  obtain ⟨u',v',g'⟩ := line_div hb B (fun i => b*x i-w i) (fun i => b*y i-z i)
  refine ⟨Fin.append u u',Fin.append v v',fun t => ?_⟩
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right,g,g']
  have e₁ (i) : a*x i+w i+t*(a*y i+z i) = a*(x i+t*y i)+(w i+t*z i) := by ring
  have e₂ (i) : b*x i-w i+t*(b*y i-z i) = b*(x i+t*y i)-(w i+t*z i) := by ring
  simp only [e₁,e₂]
  exact mix_line (fun i => x i+t*y i) (fun i => s i+t*r i) (fun i => w i+t*z i)
    ha hb (by rw [f,e])

omit [CharZero K] in
/-- Multiplicativity with control of the degree of a linear parameter.
For the induction, write a+b as the sum of the norms of two halves.
Scale the second input block by ab, mix, then divide the resulting
blocks by a and b in the norm. -/
lemma compose_line (n : ℕ) :
    ∀ w x y : Fin (2^n) → K, ∃ u v : Fin (2^n) → K,
      ∀ t : K, (∑ i, (u i+t*v i)^2) = (∑ i, w i^2)*(∑ i, (x i+t*y i)^2) := by
  induction n with
  | zero =>
    rw [pow_zero]
    intro w x y
    exact ⟨fun i => w i*x i,fun i => w i*y i,fun t => by simp;ring⟩
  | succ n ih =>
    rw [pow_succ,mul_two]
    intro w x y
    let l : Fin (2^n) → Fin (2^n+2^n) := Fin.castAdd _
    let r : Fin (2^n) → Fin (2^n+2^n) := Fin.natAdd _
    obtain ⟨u,v,e⟩ := join_lines (ih (w ∘ l)) (ih (w ∘ r))
      (x ∘ l) (y ∘ l) (x ∘ r) (y ∘ r)
    refine ⟨u,v,fun t => ?_⟩
    conv_rhs => lhs;rw [Fin.sum_univ_add]
    conv_rhs => rhs;rw [Fin.sum_univ_add]
    exact e t

/-- An affine line of square norm c(X²+a), with c ≠ 0, in the space
of dimension 2^n already gives a pure representation of a. -/
lemma norm_line2 (I : Type*) [Fintype I] (hI : Fintype.card I = 2^n)
    (x y : I → K) (c a : K) (hc : c ≠ 0)
    (hy : ∑ i, y i^2 = c)
    (h : ∀ t : K, ∑ i, (x i+t*y i)^2 = c*(t^2+a)) :
    IsSumSqOfLength (2^n-1) a := by
  let f := (Fintype.equivFinOfCardEq hI).symm
  have hs : ∑ i, (y (f i))^2 = c := (Equiv.sum_comp f (fun i => y i^2)).trans hy
  have H : ∀ x y : Fin (2^n) → K, ∃ u v : Fin (2^n) → K,
      ∀ t : K, (∑ i, (u i+t*v i)^2) = c*(∑ i, (x i+t*y i)^2) :=
    hs ▸ compose_line n (y ∘ f)
  obtain ⟨u,v,e⟩ := line_div hc H (x ∘ f) (y ∘ f)
  have card : Fintype.card (Fin (2^n)) = 2^n-1+1 := by
    rw [Fintype.card_fin,Nat.sub_add_cancel (show 1 ≤ 2^n from Nat.succ_le_of_lt (by positivity))]
  refine drop_coordinate card (fun t i => u i+t*v i) a (fun t => ?_) (fun i => ⟨u i,v i,fun t => rfl⟩)
  rw [e,div_eq_iff hc,mul_comm]
  exact (Equiv.sum_comp f (fun i => (x i+t*y i)^2)).trans (h t)

omit [CharZero K] in
lemma cancel_length {a b : K} (hb : b ≠ 0) (h : IsSumSqOfLength (2^n) b) :
    IsSumSqOfLength (2^n) (a*b) ↔ IsSumSqOfLength (2^n) a := by
  obtain ⟨w,hw⟩ := h
  have hs : ∑ i, w i ^ 2 = b := by simpa only [sq] using hw.symm
  have H : ∀ x y : Fin (2^n) → K, ∃ u v : Fin (2^n) → K,
      ∀ t : K, (∑ i, (u i+t*v i)^2) = b*(∑ i, (x i+t*y i)^2) :=
    hs ▸ compose_line n w
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨u,_,e⟩ := line_div hb H x 0
    refine ⟨u,?_⟩
    simpa only [sq,zero_mul,add_zero,← hx,mul_div_cancel_right₀ _ hb] using (e 0).symm
  rintro ⟨x,hx⟩
  obtain ⟨u,_,e⟩ := H x 0
  refine ⟨u,?_⟩
  rw [mul_comm]
  simpa only [sq,zero_mul,add_zero,← hx] using (e 0).symm

open QuadraticAlgebra
omit [CharZero K] in
lemma split_extension (a : K) (z : Fin m → QuadraticAlgebra K (-a) 0)
    (hz : ∑ i, z i ^ 2 = 0) (t : K) :
    ∑ i, ((z i).re+t*(z i).im)^2 = (∑ i, (z i).im^2)*(t^2+a) := by
  have e := congrArg (reₗ (-a) 0) hz
  have g := congrArg (imₗ (-a) 0) hz
  rw [map_sum,map_zero] at e g
  have h : ∑ i, ((z i).re+t*(z i).im)^2 =
      (∑ i, reₗ (-a) 0 (z i^2)) + t * (∑ i, imₗ (-a) 0 (z i^2)) +
        (∑ i, (z i).im^2)*(t^2+a) := by
    rw [mul_sum,sum_mul,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp only [reₗ_apply,imₗ_apply,sq,re_mul,im_mul]
    ring
  rw [h,e,g,mul_zero,zero_add,zero_add]

/-- The direction of Pfister's quadratic extension criterion that descends
a sum of 2^n-1 squares representing -1. No upper bound on the length
of a is needed. -/
theorem level_descent (han : ∀ {m : ℕ} (v : Fin m → K), ∑ i, v i ^ 2 = 0 → ∀ i, v i = 0)
    (a : K) (h : IsSumSqOfLength (2^n-1) (-1 : QuadraticAlgebra K (-a) 0)) :
    IsSumSqOfLength (2^n-1) a := by
  obtain ⟨p,hp⟩ := h
  let z : Fin (2^n-1+1) → QuadraticAlgebra K (-a) 0 := Fin.cons 1 p
  have hz : ∑ i, z i^2 = 0 := by
    rw [Fin.sum_univ_succ];simp [z,sq,← hp]
  have nc : ∑ i, (z i).im^2 ≠ 0 := by
    intro h0
    have e := split_extension a z hz 0
    rw [h0] at e
    simp only [zero_mul,add_zero] at e
    have hi := han (fun i => (z i).re) e 0
    simp [z] at hi
  exact norm_line2 _ (by rw [Fintype.card_fin,Nat.sub_add_cancel
    (show 1 ≤ 2^n from Nat.succ_le_of_lt (by positivity))])
    (fun i => (z i).re) (fun i => (z i).im) _ a nc rfl (split_extension a z hz)

open QuadraticAlgebra

omit [CharZero K] in
lemma irreducible_neg_sos (han : ∀ {m : ℕ} (v : Fin m → K), ∑ i, v i ^ 2 = 0 → ∀ i, v i = 0)
    {a : K} (ha : IsSumSq a) (ne : a ≠ 0) :
    ∀ x : K, x^2 ≠ -a + 0*x := by
  intro x hx
  obtain ⟨m,f,hf⟩ := isSumSq_exists_length ha
  let v : Fin (m+1) → K := Fin.cons x f
  have h : ∑ i, v i^2 = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [v,Fin.cons_zero,Fin.cons_succ]
    rw [hx];simp [sq,← hf]
  have hh : x = 0 := han v h 0
  exact ne (by simpa [hh] using hx)

end
end PfisterRows
namespace PfisterRows
open Finset
noncomputable section
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L] {n m : ℕ}
open Polynomial GramSamples

omit [CharZero K] in
lemma poly_cancel (han : ∀ {r : ℕ} (v : Fin r → K), ∑ i, v i ^ 2 = 0 → ∀ i, v i = 0)
    {f g : K[X]} (hg : g ≠ 0) (h : IsSumSqOfLength (2^n) g) :
    IsSumSqOfLength (2^n) (f*g) ↔ IsSumSqOfLength (2^n) f := by
  let A := algebraMap K[X] (FractionRing K[X])
  have conv (p : K[X]) : IsSumSqOfLength (2^n) p ↔ IsSumSqOfLength (2^n) (A p) := by
    constructor
    · rintro ⟨v,hv⟩
      exact ⟨fun i => A (v i),by rw [hv];simp only [map_mul,map_sum]⟩
    intro hv
    obtain ⟨v,e⟩ := cassels_descent han hv
    exact ⟨v,by simpa only [sq] using e⟩
  rw [conv,conv f,map_mul]
  exact cancel_length ((map_ne_zero_iff A (IsFractionRing.injective _ _)).mpr hg) ((conv g).mp h)

omit [CharZero K] in
lemma top_of_norm (han : ∀ {r : ℕ} (v : Fin r → K), ∑ i, v i ^ 2 = 0 → ∀ i, v i = 0)
    {f : K[X]} (hf : IsSumSqOfLength m f) : IsSumSqOfLength m f.leadingCoeff := by
  obtain ⟨p,hp⟩ := hf
  simp only [← sq] at hp
  subst f
  by_cases h : ∃ i, p i ≠ 0
  · let D := univ.sup fun i => (p i).natDegree
    refine ⟨fun i => (p i).coeff D,?_⟩
    rw [← coeff_natDegree,(sum_sq_ne_zero_and_natDegree han p h).2,finsetSum_coeff]
    refine sum_congr rfl fun i _ => ?_
    rw [coeff_two_mul_sq_of_natDegree_le
      (le_sup (f := fun j => (p j).natDegree) (mem_univ i)),sq]
  push Not at h
  exact ⟨fun _ => 0,by simp [h]⟩

open Polynomial GramSamples

omit [CharZero K] in
lemma local_of_norm (han : ∀ {r : ℕ} (v : Fin r → K), ∑ i, v i ^ 2 = 0 → ∀ i, v i = 0)
    {f : K[X]} (h : IsSumSqOfLength m f) : (∀ P Q R : K[X], P.Monic → Irreducible P → Q ≠ 0 →
      f = Q^2*(P*R) → ¬P ∣ R →
      (∃ v : Fin m → K[X], P ∣ ∑ i, v i^2 ∧ ∃ i, ¬ P ∣ v i)) := by
  intro p q r _ hi hq hf hr
  obtain ⟨v,hv⟩ := h
  have h' : IsSumSqOfLength m (algebraMap K[X] (FractionRing K[X]) (p*r)) := by
    let A := algebraMap K[X] (FractionRing K[X])
    have hn : A q ≠ 0 := (map_ne_zero_iff A (IsFractionRing.injective _ _)).mpr hq
    refine ⟨fun i => A (v i) / A q,?_⟩
    simp only [div_mul_div_comm,← sum_div,← map_mul,← map_sum,← hv,hf]
    rw [← sq,map_mul A (q^2) (p*r),map_pow,mul_div_cancel_left₀ _ (pow_ne_zero _ hn)]
  obtain ⟨w,hw⟩ := cassels_descent han h'
  refine ⟨w,⟨r,hw.symm⟩,?_⟩
  by_contra! he
  choose u hu using he
  have heq : p*r = p*(p*(∑ i, u i^2)) := by
    rw [hw,← mul_assoc,← sq,mul_sum]
    exact sum_congr rfl fun i _ => by rw [hu,mul_pow]
  exact hr ⟨_,mul_left_cancel₀ hi.ne_zero heq⟩

open Polynomial GramSamples
omit [CharZero K] in
lemma remove_residue {p g : K[X]} (hp : Irreducible p) (h : (∃ v : Fin m → K[X], p ∣ ∑ i, v i^2 ∧ ∃ i, ¬ p ∣ v i))
    (hf : (∀ P Q R : K[X], P.Monic → Irreducible P → Q ≠ 0 →
      (p*g) = Q^2*(P*R) → ¬P ∣ R →
      (∃ v : Fin m → K[X], P ∣ ∑ i, v i^2 ∧ ∃ i, ¬ P ∣ v i))) : (∀ P Q R : K[X], P.Monic → Irreducible P → Q ≠ 0 →
      g = Q^2*(P*R) → ¬P ∣ R →
      (∃ v : Fin m → K[X], P ∣ ∑ i, v i^2 ∧ ∃ i, ¬ P ∣ v i)) := by
  intro t q r ht hi hq e hr
  by_cases hd : t ∣ p
  · have ha := hi.associated_of_dvd hp hd
    obtain ⟨v,hv,i,he⟩ := h
    exact ⟨v,hd.trans hv,i,fun hu => he (ha.symm.dvd.trans hu)⟩
  exact hf t q (p*r) ht hi hq (by rw [e];ring)
    (fun hu => (hi.prime.dvd_or_dvd hu).elim hd hr)

omit [CharZero K] in
lemma remove_square {p g : K[X]} (hp : p ≠ 0)
    (hf : (∀ P Q R : K[X], P.Monic → Irreducible P → Q ≠ 0 →
      (p^2*g) = Q^2*(P*R) → ¬P ∣ R →
      (∃ v : Fin m → K[X], P ∣ ∑ i, v i^2 ∧ ∃ i, ¬ P ∣ v i))) : (∀ P Q R : K[X], P.Monic → Irreducible P → Q ≠ 0 →
      g = Q^2*(P*R) → ¬P ∣ R →
      (∃ v : Fin m → K[X], P ∣ ∑ i, v i^2 ∧ ∃ i, ¬ P ∣ v i)) := by
  intro t q r ht hi hq e hr
  exact hf t (p*q) r ht hi (mul_ne_zero hp hq) (by rw [e,mul_pow,mul_assoc]) hr

omit [CharZero K] in
lemma residue_lift (han : ∀ {r : ℕ} (v : Fin r → K), ∑ i, v i ^ 2 = 0 → ∀ i, v i = 0)
    {p : K[X]} (hd : 0 < p.natDegree) (h : (∃ v : Fin m → K[X], p ∣ ∑ i, v i^2 ∧ ∃ i, ¬ p ∣ v i)) :
    ∃ k : K[X], k ≠ 0 ∧ k.natDegree < p.natDegree ∧ IsSumSqOfLength m (p*k) := by
  obtain ⟨v,hv,j,hj⟩ := h
  let r := fun i => v i % p
  have hn : ∃ i, r i ≠ 0 := ⟨j,fun e => hj (EuclideanDomain.mod_eq_zero.mp e)⟩
  have hdiv : p ∣ ∑ i, r i^2 := by
    simpa only [map_one,one_mul,r] using mod_diag (fun _ => (1:K)) v p
      (by simpa only [map_one,one_mul] using hv)
  obtain ⟨k,hk⟩ := hdiv
  have hl : univ.sup (fun i => (r i).natDegree) < p.natDegree := by
    obtain ⟨i,_,hi⟩ := exists_mem_eq_sup univ ⟨j,mem_univ _⟩ (fun i => (r i).natDegree)
    rw [hi];exact natDegree_mod_lt _ hd.ne'
  obtain ⟨h₁,h₂⟩ := sum_sq_ne_zero_and_natDegree han r hn
  rw [hk] at h₁ h₂
  rw [natDegree_mul (left_ne_zero_of_mul h₁) (right_ne_zero_of_mul h₁)] at h₂
  exact ⟨k,right_ne_zero_of_mul h₁,by omega,r,by simpa only [sq] using hk.symm⟩

open Polynomial GramSamples
omit [CharZero K] in
/-- Residue criterion for a power-of-two number of polynomial squares. -/
theorem norm_of_local (han : ∀ {r : ℕ} (v : Fin r → K), ∑ i, v i ^ 2 = 0 → ∀ i, v i = 0)
    (f : K[X]) (hl : IsSumSqOfLength (2^n) f.leadingCoeff)
    (hf : (∀ P Q R : K[X], P.Monic → Irreducible P → Q ≠ 0 →
      f = Q^2*(P*R) → ¬P ∣ R →
      (∃ v : Fin (2^n) → K[X], P ∣ ∑ i, v i^2 ∧ ∃ i, ¬ P ∣ v i))) : IsSumSqOfLength (2^n) f := by
  by_cases hd : f.natDegree = 0
  · obtain ⟨v,hv⟩ := hl
    refine ⟨fun i => C (v i),?_⟩
    rw [← coeff_natDegree,hd] at hv
    exact (eq_C_of_natDegree_eq_zero hd).trans (by rw [hv];simp only [map_sum,map_mul])
  have fn : f ≠ 0 := fun h => hd (by simp [h])
  obtain ⟨p,hm,hi,g,e⟩ := exists_monic_irreducible_factor f
    (not_isUnit_of_natDegree_pos _ (Nat.pos_of_ne_zero hd))
  have hp := hi.ne_zero
  have dp := hm.natDegree_pos.mpr (show p ≠ 1 from fun h => hi.not_isUnit (h ▸ isUnit_one))
  have gn : g ≠ 0 := right_ne_zero_of_mul (e ▸ fn : p*g ≠ 0)
  have deg := natDegree_mul hp gn
  have dfg : g.natDegree < f.natDegree := by rw [e,deg];omega
  rw [e,leadingCoeff_mul,hm.leadingCoeff,one_mul] at hl
  rw [e] at hf
  by_cases h : p ∣ g
  · obtain ⟨b,hb⟩ := h
    have bn : b ≠ 0 := right_ne_zero_of_mul (hb ▸ gn : p*b ≠ 0)
    have dfb := (natDegree_le_of_dvd (show b ∣ g from ⟨p,by rw [hb,mul_comm]⟩) gn).trans_lt dfg
    rw [hb,leadingCoeff_mul,hm.leadingCoeff,one_mul] at hl
    rw [hb,← mul_assoc,← sq] at hf
    obtain ⟨v,hv⟩ := norm_of_local han b hl (remove_square hp hf)
    refine ⟨fun i => p*v i,?_⟩
    rw [e,hb,← mul_assoc,← sq,hv,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have hr := hf p 1 g hm hi one_ne_zero (by ring) h
  obtain ⟨k,kn,dk,hk⟩ := residue_lift han dp hr
  have dfk : k.natDegree < f.natDegree := by rw [e,deg];omega
  have kl := top_of_norm han hk
  rw [leadingCoeff_mul,hm.leadingCoeff,one_mul] at kl
  have hG := norm_of_local han g hl (remove_residue hi hr hf)
  have hK := norm_of_local han k kl (remove_residue hi hr (local_of_norm han hk))
  rw [e]
  exact (poly_cancel han gn hG).mpr ((poly_cancel han kn hK).mp hk)
termination_by f.natDegree

open Polynomial GramSamples
omit [CharZero K] in
lemma pin_coeff (han : ∀ {r : ℕ} (v : Fin r → K), ∑ i, v i ^ 2 = 0 → ∀ i, v i = 0)
    (p : Fin m → K[X]) (u : Fin m → K) (d : ℕ)
    (e : ∑ i, ((p i).coeff d)^2 = ∑ i, (u i)^2) :
    ∃ q : Fin m → K[X], ∑ i, (p i)^2 = ∑ i, (q i)^2 ∧ ∀ i, (q i).coeff d = u i := by
  let v := fun i => (p i).coeff d - u i
  let s := ∑ i, v i ^ 2
  by_cases z : s = 0
  · exact ⟨p,rfl,fun i => sub_eq_zero.mp (han v z i)⟩
  let A := ∑ i, C (v i)*p i
  let B := C (2/s)*A
  have ht : 2*A.coeff d = s := by
    change 2*A.coeff d = ∑ i, _
    rw [finsetSum_coeff,Finset.mul_sum]
    have k : ∑ i, 2*(C (v i)*p i).coeff d =
        ∑ i, (v i^2+((p i).coeff d)^2-u i^2) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [coeff_C_mul];unfold v;ring
    rw [k,Finset.sum_sub_distrib,Finset.sum_add_distrib,e,add_sub_cancel_right]
  have hb : B.coeff d = 1 := by
    rw [coeff_C_mul,div_mul_eq_mul_div,ht,div_self z]
  have he : B*C s = 2*A := by
    unfold B
    rw [mul_right_comm,← map_mul,div_mul_cancel₀ _ z,map_ofNat]
  refine ⟨fun i => p i-B*C (v i),?_,?_⟩
  · have H : ∑ i, (p i - B*C (v i))^2 = (∑ i, p i^2)-2*B*A+B^2*C s := by
      unfold A s
      rw [map_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_pow];ring
    rw [H];linear_combination -B*he
  intro i
  rw [coeff_sub,coeff_mul_C,hb,one_mul]
  unfold v;ring

open Polynomial GramSamples
omit [CharZero K] in
lemma split_short (han : ∀ {r : ℕ} (v : Fin r → K), ∑ i, v i ^ 2 = 0 → ∀ i, v i = 0)
    {d s : ℕ} (hd : 0 < d) (f : K[X]) (he : f.natDegree = 2*d)
    (hl : IsSumSqOfLength s f.leadingCoeff)
    (h : IsSumSqOfLength (m+s) (algebraMap K[X] (FractionRing K[X]) f)) :
    ∃ p : Fin m → K[X], (∀ i, (p i).natDegree < d) ∧
      IsSumSqOfLength s (f - ∑ i, p i^2) := by
  obtain ⟨v,hv⟩ := cassels_descent han h
  have hdv := cassels_degree (d := d) han v (by rw [← hv];exact he.le)
  obtain ⟨u,hu⟩ := hl
  let b : Fin (m+s) → K := Fin.append (fun _ => 0) u
  have hb : ∑ i, ((v i).coeff d)^2 = ∑ i, (b i)^2 := by
    have H : f.leadingCoeff = ∑ i, ((v i).coeff d)^2 := by
      rw [← coeff_natDegree,he,hv,finsetSum_coeff]
      exact sum_congr rfl fun i _ => coeff_two_mul_sq_of_natDegree_le (hdv i)
    rw [← H,hu]
    conv_rhs => rw [Fin.sum_univ_add]
    simp [b,sq]
  obtain ⟨w,hw,hb'⟩ := pin_coeff han v b d hb
  have hdw := cassels_degree (d := d) han w (by rw [← hw,← hv];exact he.le)
  refine ⟨fun i => w (Fin.castAdd s i),?_,fun j => w (Fin.natAdd m j),?_⟩
  · intro i
    let a := Fin.castAdd s i
    change (w a).natDegree < d
    refine lt_of_le_of_ne (hdw a) ?_
    intro h₀
    have hw' : w a ≠ 0 := fun e => (by rw [e,natDegree_zero] at h₀;omega)
    apply leadingCoeff_ne_zero.mpr hw'
    rw [← coeff_natDegree,h₀,hb']
    simp [b,a]
  rw [hv,hw,Fin.sum_univ_add,add_sub_cancel_left]
  simp only [sq]

open Polynomial GramSamples
omit [CharZero K] in
/-- A test over the base field. Only m polynomials of degree *strictly*
below the half-degree are searched. The remainder is tested at the
finitely many irreducible factors occurring to odd order. -/
theorem short_iff (han : ∀ {r : ℕ} (v : Fin r → K), ∑ i, v i ^ 2 = 0 → ∀ i, v i = 0)
    {d : ℕ} (hd : 0 < d) (f : K[X]) (he : f.natDegree = 2*d)
    (hl : IsSumSqOfLength (2^n) f.leadingCoeff) :
    IsSumSqOfLength (m+2^n) (algebraMap K[X] (FractionRing K[X]) f) ↔
    ∃ p : Fin m → K[X], (∀ i, (p i).natDegree < d) ∧
      (∀ P Q R : K[X], P.Monic → Irreducible P → Q ≠ 0 →
      (f - ∑ i, p i^2) = Q^2*(P*R) → ¬P ∣ R →
      (∃ v : Fin (2^n) → K[X], P ∣ ∑ i, v i^2 ∧ ∃ i, ¬ P ∣ v i)) := by
  constructor
  · intro h
    obtain ⟨p,hp,hg⟩ := split_short han hd f he hl h
    exact ⟨p,hp,local_of_norm han hg⟩
  rintro ⟨p,hp,hg⟩
  have hh : (∑ i, p i^2).natDegree ≤ 2*(d-1) := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact natDegree_pow_le.trans (Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt (hp i)))
  have eq : (f - ∑ i, p i^2).leadingCoeff = f.leadingCoeff :=
    leadingCoeff_sub_of_degree_lt (degree_lt_degree (by omega))
  obtain ⟨v,hv⟩ := norm_of_local han _ (eq.symm ▸ hl : IsSumSqOfLength (2^n)
    (f - ∑ i, p i^2).leadingCoeff) hg
  let A := algebraMap K[X] (FractionRing K[X])
  refine ⟨fun i => A (Fin.append p v i),?_⟩
  have hf : f = ∑ i, Fin.append p v i * Fin.append p v i := by
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right,← hv]
    simp [sq]
  rw [hf]
  simp only [map_sum,map_mul,A]

open Polynomial GramSamples
omit [CharZero K] in
lemma bad_factor {f : K[X]} :
    ¬ (∀ P Q R : K[X], P.Monic → Irreducible P → Q ≠ 0 →
      f = Q^2*(P*R) → ¬P ∣ R →
      (∃ v : Fin m → K[X], P ∣ ∑ i, v i^2 ∧ ∃ i, ¬ P ∣ v i)) ↔
    ∃ p q r : K[X], p.Monic ∧ Irreducible p ∧ q ≠ 0 ∧ f = q^2*(p*r) ∧ ¬p ∣ r ∧
      ∀ v : Fin m → K[X], (∀ i, (v i).natDegree < p.natDegree) →
        p ∣ ∑ i, (v i)^2 → ∀ i, v i = 0 := by
  constructor
  · intro h
    push Not at h
    obtain ⟨p,q,r,hm,hi,nq,e,hr,hp⟩ := h
    refine ⟨p,q,r,hm,hi,nq,e,hr,?_⟩
    intro v hv hd i
    by_contra he
    exact (hv i).not_ge (natDegree_le_of_dvd (hp v hd i) he)
  rintro ⟨p,q,r,hm,hi,nq,e,hr,hp⟩ h
  obtain ⟨v,hv,j,hj⟩ := h p q r hm hi nq e hr
  have dp := hm.natDegree_pos.mpr (show p ≠ 1 from fun h => hi.not_isUnit (h ▸ isUnit_one))
  have hdiv : p ∣ ∑ i, (v i % p)^2 := by
    simpa only [map_one,one_mul] using mod_diag (fun _ => (1:K)) v p
      (by simpa only [map_one,one_mul] using hv)
  exact hj (EuclideanDomain.mod_eq_zero.mp
    (hp (fun i => v i % p) (fun _ => natDegree_mod_lt _ dp.ne') hdiv j))

omit [CharZero K] in
/-- Half-size residue criterion. -/
theorem half_iff (han : ∀ {r : ℕ} (v : Fin r → K), ∑ i, v i ^ 2 = 0 → ∀ i, v i = 0)
    {d : ℕ} (hd : 0 < d) (f : K[X]) (he : f.natDegree = 2*d)
    (hl : IsSumSqOfLength (2^n) f.leadingCoeff) :
    ¬ IsSumSqOfLength (2^(n+1)-1) (algebraMap K[X] (FractionRing K[X]) f) ↔
    ∀ u : Fin (2^n-1) → K[X], (∀ i, (u i).natDegree < d) →
    ∃ p q r : K[X], p.Monic ∧ Irreducible p ∧ q ≠ 0 ∧
      f - ∑ i, (u i)^2 = q^2*(p*r) ∧ ¬p ∣ r ∧
      ∀ v : Fin (2^n) → K[X], (∀ i, (v i).natDegree < p.natDegree) →
        p ∣ ∑ i, (v i)^2 → ∀ i, v i = 0 := by
  have h : 2^(n+1)-1 = 2^n-1+2^n := by
    rw [pow_succ]
    have : 0 < 2^n := by positivity
    omega
  rw [h,short_iff han hd f he hl]
  simp only [not_exists,not_and,bad_factor]

open Polynomial GramSamples
lemma sos_push {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {a : R} (h : IsSumSq a) : IsSumSq (φ a) := by
  induction h with
  | zero => rw [map_zero];exact IsSumSq.zero
  | sq_add x _ ih => rw [map_add,map_mul];exact IsSumSq.sq_add _ ih

lemma build (n : ℕ)
    (H :
      let K := MvRatFunc (Fin n) ℝ
      ∃ (d : ℕ) (f : K[X]), 0 < d ∧ IsSumSq f ∧ f.natDegree = 2*d ∧
      IsSumSqOfLength (2^n) f.leadingCoeff ∧
      ∀ u : Fin (2^n-1) → K[X], (∀ i, (u i).natDegree < d) →
      ∃ p q r : K[X], p.Monic ∧ Irreducible p ∧ q ≠ 0 ∧
        f - ∑ i, (u i)^2 = q^2*(p*r) ∧ ¬p ∣ r ∧
        ∀ v : Fin (2^n) → K[X], (∀ i, (v i).natDegree < p.natDegree) →
          p ∣ ∑ i, (v i)^2 → ∀ i, v i = 0) :
    let F := MvRatFunc (Fin (n+1)) ℝ
    ∃ a : F, IsSumSq a ∧ ¬IsSumSqOfLength (2^(n+1)-1) a := by
  dsimp only at H ⊢
  obtain ⟨d,f,hd,hf,he,hl,h⟩ := H
  let K := MvRatFunc (Fin n) ℝ
  let A := algebraMap K[X] (FractionRing K[X])
  obtain ⟨e⟩ := split_field n
  let a := e.symm (A f)
  have ha : IsSumSq a := sos_push e.symm.toRingHom (sos_push A hf)
  have hn : ¬ IsSumSqOfLength (2^(n+1)-1) a := by
    rintro ⟨v,hv⟩
    apply (half_iff (anisotropic_mvRatFunc n) hd f he hl).mpr h
    refine ⟨fun i => e (v i),?_⟩
    have eq := congrArg e hv
    simp only [a,e.apply_symm_apply,map_sum,map_mul] at eq
    exact eq
  exact ⟨a,ha,hn⟩

open QuadraticAlgebra
/-- Explicit degree-two extension carrying the level obstruction. -/
theorem lift_extension {F : Type} [Field F] [CharZero F]
    (han : ∀ {m : ℕ} (v : Fin m → F), ∑ i, v i ^ 2 = 0 → ∀ i, v i = 0)
    (a : F) (ha : IsSumSq a) (h : ¬ IsSumSqOfLength (2^n-1) a) :
    ∃ (E : Type) (hE : Field E), letI : Field E := hE
      ∃ hAlgebra : Algebra F E, letI : Algebra F E := hAlgebra
        Module.finrank F E = 2 ∧
          ∃ (a : F) (u : E), IsSumSq a ∧ u ≠ 0 ∧ u * u = -(algebraMap F E a) ∧
            ¬ IsSumSqOfLength (2^n-1) (-1 : E) := by
  have ne : a ≠ 0 := by
    rintro rfl
    exact h ⟨fun _ => 0,by simp⟩
  have : Fact (∀ x : F, x^2 ≠ -a + 0*x) := ⟨irreducible_neg_sos han ha ne⟩
  let E := QuadraticAlgebra F (-a) 0
  refine ⟨E,inferInstance,inferInstance,QuadraticAlgebra.finrank_eq_two _ _,a,QuadraticAlgebra.omega,ha,?_,?_,?_⟩
  · intro h0
    have e := congrArg QuadraticAlgebra.im h0
    simp at e
  · rw [omega_mul_omega_eq_mk,← map_neg,QuadraticAlgebra.algebraMap_eq]
  · exact fun g => h (level_descent han a g)
open GramSamples
lemma pass_level (n : ℕ)
    (h : ∃ a : MvRatFunc (Fin (n+1)) ℝ, IsSumSq a ∧ ¬IsSumSqOfLength (2^(n+1)-1) a) :
    ∃ (E : Type) (hE : Field E), letI : Field E := hE
      ∃ hAlgebra : Algebra (MvRatFunc (Fin (n+1)) ℝ) E, letI : Algebra (MvRatFunc (Fin (n+1)) ℝ) E := hAlgebra
        Module.finrank (MvRatFunc (Fin (n+1)) ℝ) E = 2 ∧
          ∃ (a : (MvRatFunc (Fin (n+1)) ℝ)) (u : E), IsSumSq a ∧ u ≠ 0 ∧
            u * u = -(algebraMap (MvRatFunc (Fin (n+1)) ℝ) E a) ∧ ¬ IsSumSqOfLength (2^(n+1)-1) (-1 : E) :=
  h.elim fun a ha => lift_extension (n := n+1) (anisotropic_mvRatFunc (n+1)) a ha.1 ha.2
end
end PfisterRows

/- # Finite interpolation of squared norms -/
namespace GramSamples
open Finset Polynomial
noncomputable section
variable {K : Type*} [Field K] {m n d : ℕ}

lemma sq_bound (p : Fin m → K[X]) (h : ∀ i, (p i).natDegree ≤ d) :
    (∑ i, p i ^ 2).natDegree ≤ 2*d := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  rw [natDegree_pow];gcongr;apply h

end
end GramSamples

namespace PfisterGrid
open Finset Filter Topology
noncomputable section
variable {n m r : ℕ} {ι α β : Type}
open MvPolynomial
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58afff8e7c1a4b34aecef17aefbbfba5ddf060a5/proofs/PfisterPythagorasNumber.pfister_problem.variants.eq_two_pow.R1.H1.lean (via LTS Wiki)
-- Credit: @OjusSinghal
lemma isSumSq_exists_length {R : Type*} [CommRing R] {a : R} (ha : IsSumSq a) :
    ∃ k : ℕ, IsSumSqOfLength k a := by
  induction ha with
  | zero => exact ⟨0, ⟨Fin.elim0, by simp⟩⟩
  | sq_add x _ ih =>
    obtain ⟨k, f, hf⟩ := ih
    refine ⟨k + 1, Fin.cons x f, ?_⟩
    rw [Fin.sum_univ_succ]
    simp [hf]

lemma shorten {K : Type*} [Field K] {a b : K} (hb : b ≠ 0)
    (p : Fin m → K) (h : b^2*a = ∑ i, p i^2) : IsSumSqOfLength m a := by
  refine ⟨fun i => p i/b,?_⟩
  simp only [← sq,div_pow,← Finset.sum_div,← h]
  rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 hb)]

lemma polynomial_witness (h : m ∉ pythagorasBounds (MvRatFunc (Fin n) ℝ)) :
    ∃ (r : ℕ) (p : Fin r → MvPolynomial (Fin n) ℝ),
      (∃ i, p i ≠ 0) ∧
      ¬IsSumSqOfLength m (algebraMap _ (MvRatFunc (Fin n) ℝ) (∑ i, p i^2)) := by
  change ¬ ∀ a : MvRatFunc (Fin n) ℝ, IsSumSq a → IsSumSqOfLength m a at h
  push Not at h
  obtain ⟨a,ha,hn⟩ := h
  obtain ⟨r,f,hf⟩ := isSumSq_exists_length ha
  obtain ⟨d,p,hd,he⟩ := GramSamples.clear_denom f
  let A := algebraMap (MvPolynomial (Fin n) ℝ) (MvRatFunc (Fin n) ℝ)
  have e : A d ^ 2*a = A (∑ i, p i^2) := by
    rw [hf,map_sum,Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    change A d ^ 2 * (f i * f i) = A (p i^2)
    rw [map_pow,← sq,← mul_pow]
    exact congrArg (fun z => z^2) (he i)
  have h' : ¬IsSumSqOfLength m (A (∑ i, p i^2)) := by
    rintro ⟨v,hv⟩
    apply hn
    exact shorten ((map_ne_zero_iff A (IsFractionRing.injective _ _)).mpr hd) v
      (by simpa only [sq] using e.trans hv)
  refine ⟨r,p,?_,h'⟩
  by_contra! hz
  exact h' ⟨fun _ => 0,by simp [hz]⟩
end
end PfisterGrid

namespace PfisterRows
open Finset
noncomputable section
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L] {n m : ℕ}
open MvPolynomial
lemma coord_equiv {E : Type} [Field E] [Algebra ℝ E]
    (x y : Fin m → E) (hx : AlgebraicIndependent ℝ x)
    (hy : IntermediateField.adjoin ℝ (Set.range y) = ⊤) :
    ∃ e : MvRatFunc (Fin m) ℝ ≃+* E, ∀ p : MvPolynomial (Fin m) ℝ,
      e (algebraMap _ (MvRatFunc (Fin m) ℝ) p) = aeval y p := by
  have : Algebra.IsAlgebraic (Algebra.adjoin ℝ (Set.range y)) E := by
    constructor
    intro z
    apply IntermediateField.isAlgebraic_adjoin_iff.mp
    rw [hy]
    exact (isIntegral_algebraMap (A:=E) (x:=(⟨z,IntermediateField.mem_top⟩ : (⊤ : IntermediateField ℝ E)))).isAlgebraic
  have hinj : Function.Injective (aeval y : MvPolynomial (Fin m) ℝ →ₐ[ℝ] E) :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℝ y
      hx.cardinalMk_le_trdeg).1
  let e : MvRatFunc (Fin m) ℝ →ₐ[ℝ] E := IsFractionRing.liftAlgHom hinj
  have he (p : MvPolynomial (Fin m) ℝ) : e (algebraMap _ _ p) = aeval y p := by
    unfold e
    rw [IsFractionRing.liftAlgHom_apply,IsFractionRing.lift_algebraMap]
    rfl
  have hs : Function.Surjective e := by
    have h : IntermediateField.adjoin ℝ (Set.range y) ≤ e.fieldRange := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i,rfl⟩
      exact ⟨algebraMap _ _ (X i : MvPolynomial (Fin m) ℝ),(he (X i)).trans (aeval_X _ _)⟩
    rw [hy] at h
    intro z
    exact h (IntermediateField.mem_top (x:=z))
  exact ⟨RingEquiv.ofBijective e.toRingHom ⟨e.injective,hs⟩,he⟩
end
end PfisterRows

namespace PfisterRows
open Finset
noncomputable section
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L] {n m : ℕ}
open MvPolynomial

lemma mv_gen {E : Type} [Field E] [Algebra ℝ E]
    (g : MvRatFunc (Fin m) ℝ →ₐ[ℝ] E)
    (B : IntermediateField ℝ E)
    (h : ∀ i, g (algebraMap (MvPolynomial (Fin m) ℝ) _ (X i)) ∈ B) :
    ∀ u, g u ∈ B := by
  let ι := algebraMap (MvPolynomial (Fin m) ℝ) (MvRatFunc (Fin m) ℝ)
  have hB (p : MvPolynomial (Fin m) ℝ) : g (ι p) ∈ B := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      change g (ι ((algebraMap ℝ (MvPolynomial (Fin m) ℝ)) c)) ∈ B
      unfold ι
      rw [← IsScalarTower.algebraMap_apply,g.commutes]
      exact B.algebraMap_mem _
    | add p q hp hq => rw [map_add,map_add]; exact B.add_mem hp hq
    | mul_X p i hp => rw [map_mul,map_mul];exact B.mul_mem hp (h _)
  intro u
  obtain ⟨p,q,_,rfl⟩ := IsFractionRing.div_surjective (MvPolynomial (Fin m) ℝ) u
  rw [map_div₀]
  exact B.div_mem (hB _) (hB _)

lemma mv_indep {E : Type} [Field E] [Algebra ℝ E]
    (g : MvRatFunc (Fin m) ℝ →ₐ[ℝ] E) :
    AlgebraicIndependent ℝ (fun i => g (algebraMap (MvPolynomial (Fin m) ℝ) _ (X i))) := by
  let a := IsScalarTower.toAlgHom ℝ (MvPolynomial (Fin m) ℝ) (MvRatFunc (Fin m) ℝ)
  have ha : Function.Injective a := IsFractionRing.injective _ _
  exact ((MvPolynomial.algebraicIndependent_X (Fin m) ℝ).map' ha).map' g.injective
end
end PfisterRows

/- # Maximal levels and simultaneous norm identities -/
namespace PfisterRows
open Finset
noncomputable section
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L] {n m : ℕ}
open MvPolynomial
/-- View the variables as the moving point of a line through a given
real point. The slopes form the coefficient field, and the longitudinal
coordinate can be evaluated back in the original rational function field. -/
lemma slope_embed (a : Fin (n+1) → ℝ) :
    ∃ (g : MvRatFunc (Fin n) ℝ →+* MvRatFunc (Fin (n+1)) ℝ)
      (t : MvRatFunc (Fin (n+1)) ℝ),
      (∀ c : ℝ, g (algebraMap ℝ (MvRatFunc (Fin n) ℝ) c) = algebraMap ℝ (MvRatFunc (Fin (n+1)) ℝ) c) ∧
      ∀ i : Fin (n+1), algebraMap (MvPolynomial (Fin (n+1)) ℝ) (MvRatFunc (Fin (n+1)) ℝ) (X i) =
        algebraMap ℝ (MvRatFunc (Fin (n+1)) ℝ) (a i) + t * g ((Fin.cons 1
          (fun j => algebraMap (MvPolynomial (Fin n) ℝ) (MvRatFunc (Fin n) ℝ) (X j)) : Fin (n+1) → MvRatFunc (Fin n) ℝ) i) := by
  let F := MvRatFunc (Fin (n+1)) ℝ
  let A := algebraMap (MvPolynomial (Fin (n+1)) ℝ) F
  let B := algebraMap ℝ F
  let x := fun i => A (X i)
  let t := x 0 - B (a 0)
  have ht : t ≠ 0 := by
    have he : A (C (a 0)) = B (a 0) := (IsScalarTower.algebraMap_apply ℝ _ F _).symm
    intro h
    have eq : (X 0 : MvPolynomial (Fin (n+1)) ℝ) = C (a 0) :=
      (show Function.Injective A from IsFractionRing.injective _ _)
        ((sub_eq_zero.mp h).trans he.symm)
    have := congrArg (degreeOf (0 : Fin (n+1))) eq
    simp at this
  let y : Fin (n+1) → F := Fin.cons t (fun j => (x j.succ - B (a j.succ))/t)
  have hy : IntermediateField.adjoin ℝ (Set.range y) = ⊤ := by
    let S := IntermediateField.adjoin ℝ (Set.range y)
    have ht' : t ∈ S := IntermediateField.subset_adjoin ℝ _ (Set.mem_range_self 0)
    have hh (i) : x i ∈ S := by
      have yi : y i ∈ S := IntermediateField.subset_adjoin ℝ _ (Set.mem_range_self i)
      have hB : B (a i) ∈ S := S.algebraMap_mem _
      cases i using Fin.cases with
      | zero =>
        have := S.add_mem ht' hB
        rwa [show t+B (a 0) = x 0 from sub_add_cancel _ _] at this
      | succ i =>
        have : y i.succ * t + B (a i.succ) ∈ S := S.add_mem (S.mul_mem yi ht') hB
        rwa [show y i.succ * t + B (a i.succ) = x i.succ by
          simp [y,div_mul_cancel₀ _ ht]] at this
    exact top_unique fun u _ => mv_gen (AlgHom.id ℝ F) S hh u
  have hxi : AlgebraicIndependent ℝ x := mv_indep (AlgHom.id ℝ F)
  obtain ⟨e,he⟩ := coord_equiv x y hxi hy
  let R := MvPolynomial (Fin n) ℝ
  let f : R →+* F := e.toRingHom.comp (A.comp (rename Fin.succ).toRingHom)
  have hf : Function.Injective f := e.injective.comp
    ((show Function.Injective A from IsFractionRing.injective _ _).comp
      (rename_injective _ (Fin.succ_injective n)))
  let g : MvRatFunc (Fin n) ℝ →+* F := IsFractionRing.lift hf
  have hg (p : R) : g (algebraMap R _ p) = aeval y (rename Fin.succ p) :=
    (IsFractionRing.lift_algebraMap hf _).trans (he _)
  refine ⟨g,t,fun c => ?_,fun i => ?_⟩
  · rw [IsScalarTower.algebraMap_apply ℝ R (MvRatFunc (Fin n) ℝ)]
    change g (algebraMap R _ (C c)) = _
    rw [hg,rename_C,aeval_C]
  cases i using Fin.cases with
  | zero => rw [Fin.cons_zero,map_one,mul_one];exact (add_sub_cancel (B (a 0)) (x 0)).symm
  | succ i =>
    rw [Fin.cons_succ,hg,rename_X,aeval_X]
    change x i.succ = B (a i.succ) + t*y i.succ
    simp [y,mul_div_cancel₀ _ ht]
end
end PfisterRows

/- # Maximal levels and simultaneous norm identities -/
namespace PfisterRows
open Finset
noncomputable section
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L] {n m : ℕ}
open Polynomial GramSamples
omit [CharZero K] in
lemma reflect_norm {d : ℕ} (p : Fin m → K[X]) (h : ∀ i, (p i).natDegree ≤ d) :
    reflect (2*d) (∑ i, p i^2) = ∑ i, (reflect d (p i))^2 := by
  let F : K[X] →+ K[X] :=
    { toFun := reflect (2*d)
      map_zero' := reflect_zero
      map_add' := fun p q => reflect_add p q _ }
  refine (map_sum F (fun i => p i^2) univ).trans ?_
  apply sum_congr rfl
  intro i _
  change reflect (2*d) (p i^2) = _
  rw [two_mul,sq,reflect_mul _ _ (h i) (h i),sq]

omit [CharZero K] in
lemma mirror {d : ℕ} (han : ∀ {r : ℕ} (v : Fin r → K), ∑ i, v i ^ 2 = 0 → ∀ i, v i = 0)
    (p : Fin n → K[X]) (hp : ∀ i, (p i).natDegree ≤ d)
    (h0 : (∑ i, p i^2).coeff 0 = 1)
    (h : ¬ IsSumSqOfLength m (∑ i, p i^2)) :
    ∃ f : K[X], f.Monic ∧ f.natDegree = 2*d ∧ IsSumSq f ∧
      ¬ IsSumSqOfLength m (algebraMap K[X] (FractionRing K[X]) f) := by
  let f := reflect (2*d) (∑ i, p i^2)
  have hc : f.coeff (2*d) = 1 := by
    rw [coeff_reflect,revAt_le le_rfl,Nat.sub_self,h0]
  have hh : f.natDegree = 2*d := by
    refine le_antisymm (natDegree_reflect_le.trans (max_le le_rfl ?_))
      (le_natDegree_of_ne_zero (by rw [hc];exact one_ne_zero))
    exact sq_bound _ hp
  refine ⟨f,?_,hh,?_,?_⟩
  · unfold Monic;rw [← coeff_natDegree,hh,hc]
  · unfold f;rw [reflect_norm p hp]
    exact IsSumSq.sum fun i _ => by rw [sq];exact IsSumSq.mul_self _
  intro hs
  obtain ⟨q,hq⟩ := cassels_descent han hs
  have hd := cassels_degree (d := d) han q (by rw [← hq];exact hh.le)
  have e : reflect (2*d) f = ∑ i, p i^2 := by
    ext i
    rw [coeff_reflect,coeff_reflect,revAt_invol]
  apply h
  rw [← e,hq,reflect_norm _ hd]
  exact ⟨_,by simp only [sq];rfl⟩
end
end PfisterRows

/- # Maximal levels and simultaneous norm identities -/
namespace PfisterRows
open Finset
noncomputable section
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L] {n m : ℕ}
open MvPolynomial
lemma line_embed (a : Fin (n+1) → ℝ) :
    let K := MvRatFunc (Fin n) ℝ
    let F := MvRatFunc (Fin (n+1)) ℝ
    ∃ (A : MvPolynomial (Fin (n+1)) ℝ →+* Polynomial K)
      (B : Polynomial K →+* F),
      (∀ p, B (A p) = algebraMap _ F p) ∧
      ∀ p, (A p).coeff 0 = algebraMap ℝ K (eval a p) := by
  obtain ⟨g,t,hg,ht⟩ := slope_embed a
  let K := MvRatFunc (Fin n) ℝ
  let F := MvRatFunc (Fin (n+1)) ℝ
  let I := algebraMap ℝ K
  let u : Fin (n+1) → K := Fin.cons 1 (fun j => algebraMap _ K (X j : MvPolynomial (Fin n) ℝ))
  let A := MvPolynomial.eval₂Hom ((Polynomial.C : K →+* _).comp I)
    (fun i => Polynomial.C (I (a i)) + Polynomial.X * Polynomial.C (u i))
  let B := Polynomial.eval₂RingHom g t
  have hb (k : K) : B (Polynomial.C k) = g k := Polynomial.eval₂_C _ _
  have hb' : B Polynomial.X = t := Polynomial.eval₂_X _ _
  refine ⟨A,B,fun p => ?_,fun p => ?_⟩
  · induction p using MvPolynomial.induction_on with
    | C c =>
      rw [eval₂Hom_C,RingHom.comp_apply,hb,hg]
      exact IsScalarTower.algebraMap_apply ℝ (MvPolynomial (Fin (n+1)) ℝ) F c
    | add p q hp hq => rw [map_add,map_add,hp,hq,map_add]
    | mul_X p i hp =>
      rw [map_mul,map_mul,hp,map_mul,eval₂Hom_X',map_add,hb,hg,map_mul,hb',hb]
      exact congrArg (_ * ·) (ht i).symm
  induction p using MvPolynomial.induction_on with
  | C c => rw [eval₂Hom_C,RingHom.comp_apply,Polynomial.coeff_C_zero,eval_C]
  | add p q hp hq => rw [map_add,Polynomial.coeff_add,hp,hq,map_add,map_add]
  | mul_X p i hp =>
    rw [Polynomial.coeff_zero_eq_eval_zero] at hp ⊢
    rw [map_mul,Polynomial.eval_mul,hp,eval₂Hom_X',Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_X,zero_mul,add_zero,Polynomial.eval_C,map_mul,eval_X,map_mul]
end
end PfisterRows

/- # Maximal levels and simultaneous norm identities -/
namespace PfisterRows
open Finset
noncomputable section
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L] {n m : ℕ}
open MvPolynomial
lemma normalize_point (p : Fin m → MvPolynomial (Fin n) ℝ) (hn : ∃ i, p i ≠ 0) :
    ∃ (a : Fin n → ℝ) (b : ℝ), b ≠ 0 ∧ ∑ i, (b * eval a (p i))^2 = 1 := by
  obtain ⟨i,hi⟩ := hn
  have e : ∃ a : Fin n → ℝ, eval a (p i) ≠ 0 := by
    by_contra! h
    exact hi (MvPolynomial.funext fun a => by rw [map_zero,h])
  obtain ⟨a,ha⟩ := e
  let s := ∑ j, (eval a (p j))^2
  have hs : 0 < s := Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨i,mem_univ _,sq_pos_of_ne_zero ha⟩
  refine ⟨a,(Real.sqrt s)⁻¹,inv_ne_zero (Real.sqrt_pos.mpr hs).ne',?_⟩
  simp only [mul_pow,inv_pow,← mul_sum,Real.sq_sqrt hs.le]
  exact inv_mul_cancel₀ hs.ne'

lemma based (n m : ℕ) (h : m ∉ pythagorasBounds (MvRatFunc (Fin (n+1)) ℝ)) :
    let K := MvRatFunc (Fin n) ℝ
    ∃ (r : ℕ) (p : Fin r → Polynomial K), (∑ i, p i^2).coeff 0 = 1 ∧
      ¬ IsSumSqOfLength m (∑ i, p i^2) := by
  obtain ⟨r,p,hn,hp⟩ := PfisterGrid.polynomial_witness h
  obtain ⟨a,b,hb,h1⟩ := normalize_point p hn
  obtain ⟨A,B,hA,he⟩ := line_embed a
  let K := MvRatFunc (Fin n) ℝ
  let F := MvRatFunc (Fin (n+1)) ℝ
  let I := algebraMap ℝ K
  let D := Polynomial.C (I b)
  let P := fun i => D*A (p i)
  refine ⟨r,P,?_,?_⟩
  · have hc : ∀ i, Polynomial.eval 0 (P i) = I (b * eval a (p i)) := by
      intro i
      rw [map_mul]
      unfold P D
      rw [Polynomial.eval_mul,Polynomial.eval_C,← Polynomial.coeff_zero_eq_eval_zero,he]
    rw [Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_finsetSum]
    simpa only [Polynomial.eval_pow,hc,map_sum,map_mul,map_pow,map_one] using congrArg I h1
  rintro ⟨u,hu⟩
  have e : ∑ i, P i^2 = D^2* A (∑ i, p i^2) := by
    simp only [P,map_sum,map_pow,mul_pow,mul_sum]
  have H := congrArg B (e.symm.trans hu)
  simp only [map_mul,map_pow,hA,map_sum] at H
  have hD : B D ≠ 0 := by
    let G := B.comp (Polynomial.C : K →+* _)
    exact (map_ne_zero_iff G G.injective).mpr ((map_ne_zero_iff I I.injective).mpr hb)
  apply hp
  exact PfisterGrid.shorten hD (fun i => B (u i))
    (by simpa only [sq,map_sum,map_mul] using H)
end
end PfisterRows

/- # Maximal levels and simultaneous norm identities -/
namespace PfisterRows
open Finset
noncomputable section
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L] {n m : ℕ}
open Polynomial GramSamples
/-- Monic witnesses may be sought in a field of one fewer variable.
The proof chooses a real base point with positive norm and then takes
a line with algebraically independent slopes through that point. -/
theorem monic_search (n m : ℕ) (h : m ∉ pythagorasBounds (MvRatFunc (Fin (n+1)) ℝ)) :
    let K := MvRatFunc (Fin n) ℝ
    ∃ D : ℕ, ∀ d ≥ D, ∃ f : K[X], f.Monic ∧ f.natDegree = 2*d ∧ IsSumSq f ∧
      ¬IsSumSqOfLength m (algebraMap K[X] (FractionRing K[X]) f) := by
  obtain ⟨r,p,hp,hn⟩ := based n m h
  refine ⟨univ.sup (fun i => (p i).natDegree),fun d hd => ?_⟩
  exact mirror (anisotropic_mvRatFunc n) p
    (fun i => (le_sup (f := fun j => (p j).natDegree) (mem_univ i)).trans hd) hp hn

omit [CharZero K] in
lemma one_length (n : ℕ) : IsSumSqOfLength (2^n) (1:K) := by
  have : NeZero (2^n) := ⟨by positivity⟩
  refine ⟨fun i => if i = 0 then 1 else 0,?_⟩
  simp

/-- An equivalence with a residue obstruction containing no rational
function of the last variable and no bound on the number of input squares. -/
theorem residue_problem (n : ℕ) :
    2^(n+1)-1 ∉ pythagorasBounds (MvRatFunc (Fin (n+1)) ℝ) ↔
      let K := MvRatFunc (Fin n) ℝ
      ∃ (d : ℕ) (f : K[X]), 0 < d ∧ IsSumSq f ∧ f.natDegree = 2*d ∧ f.Monic ∧
      ∀ u : Fin (2^n-1) → K[X], (∀ i, (u i).natDegree < d) →
      ∃ p q r : K[X], p.Monic ∧ Irreducible p ∧ q ≠ 0 ∧
        f - ∑ i, (u i)^2 = q^2*(p*r) ∧ ¬p ∣ r ∧
        ∀ v : Fin (2^n) → K[X], (∀ i, (v i).natDegree < p.natDegree) →
          p ∣ ∑ i, (v i)^2 → ∀ i, v i = 0 := by
  constructor
  · intro h
    obtain ⟨D,hD⟩ := monic_search n _ h
    obtain ⟨f,hf,he,hs,hn⟩ := hD (D+1) (Nat.le_succ D)
    exact ⟨D+1,f,Nat.succ_pos _,hs,he,hf,(half_iff (anisotropic_mvRatFunc n)
      (Nat.succ_pos D) f he (by rw [hf.leadingCoeff];exact one_length n)).mp hn⟩
  rintro ⟨d,f,hd,hs,he,hf,h⟩ hm
  obtain ⟨a,ha,hn⟩ := build n ⟨d,f,hd,hs,he,by rw [hf.leadingCoeff];exact one_length n,h⟩
  exact hn (hm a ha)
end
end PfisterRows

theorem main : H1 → H2 → OMA.R_PfisterPythagorasNumber_pfister_problem_variants_eq_two_pow_R2.H4 := by
  intro h₁ h₂ N hN
  cases N with
  | zero => omega
  | succ n =>
    apply PfisterRows.pass_level n
    have e : 2^(n+1)-1 ∉ pythagorasBounds (MvRatFunc (Fin (n+1)) ℝ) →
        ∃ a : MvRatFunc (Fin (n+1)) ℝ, IsSumSq a ∧ ¬IsSumSqOfLength (2^(n+1)-1) a := by
      intro h
      change ¬ ∀ a : MvRatFunc (Fin (n+1)) ℝ, IsSumSq a → IsSumSqOfLength (2^(n+1)-1) a at h
      push Not at h
      exact h
    apply e
    apply (PfisterRows.residue_problem n).mpr
    by_cases hn : n = 2
    · exact h₁ n hn
    · exact h₂ n (by omega)

end OMA.R_PfisterPythagorasNumber_pfister_problem_variants_eq_two_pow_R2_H4_R1
