import FormalConjectures.Paper.PfisterPythagorasNumber

/-!
# Pfister's problem via finite interpolation over one fewer variable

Credit: @PythonProgrammer77 (Codex, GPT-6)
Source: O. Benoist, On Hilbert's 17th problem in low degree, Question 0.2.
https://arxiv.org/pdf/1602.07330#page=2

For a rectangular matrix A with d+1 columns over F, record the squared
norms of A (1,t,...,t^d) at t = 0,...,2d. If its top left entry vanishes,
can we reproduce the same list after dropping a row, keeping the rest
of the first column fixed? H1 asserts this always works with 2^(n+1)+1
input rows over the field in n variables. H2 asks for a single obstruction
at one fewer row, for each n. All constraints are finite scalar equations
over that smaller field.

The samples determine a polynomial of degree at most 2d. Clearing one
common denominator transfers compression to arbitrary rational functions.
In the other direction Cassels descent does not increase the number of
squares, and anisotropy forces the same degree cap d for the new entries.
A reflection sends the value at zero to any prescribed vector with the
same squared length, so fixing the first column imposes no extra condition.
The old field bound needed to make the top left entry vanish follows by
induction. The terminal zero-variable case is proved directly.

Reused proofs below are credited at their definitions. The reindexing
of fraction fields is restated as existence of a ring equivalence.
-/

namespace OMA.R_PfisterPythagorasNumber_pfister_problem_variants_eq_two_pow_R3

/-- In the field with n variables, lists of squared norms from 2^(n+1)+1
rows can be obtained using one fewer row, retaining the prescribed
constant coefficients. Only 2d+1 integer sample points are involved. -/
def H1 : Prop :=
  ∀ n : ℕ,
    let F := MvRatFunc (Fin n) ℝ
    let k := 2^(n+1)
    ∀ (d : ℕ) (a : Fin (k+1) → Fin (d+1) → F), a 0 0 = 0 →
      ∃ b : Fin k → Fin (d+1) → F, (∀ i, b i 0 = a i.succ 0) ∧
      ∀ t : Fin (2*d+1), ∑ i, (∑ j, a i j*(t.val:F)^j.val)^2 =
        ∑ i, (∑ j, b i j*(t.val:F)^j.val)^2

/-- At one less row, find a finite matrix whose sample list cannot be
obtained with the same first column after deleting its first entry. -/
def H2 : Prop :=
  ∀ n : ℕ,
    let F := MvRatFunc (Fin n) ℝ
    let k := 2^(n+1)-1
    ∃ (d : ℕ) (a : Fin (k+1) → Fin (d+1) → F), a 0 0 = 0 ∧
      ∀ b : Fin k → Fin (d+1) → F, (∀ i, b i 0 = a i.succ 0) →
        ∃ t : Fin (2*d+1), ∑ i, (∑ j, a i j*(t.val:F)^j.val)^2 ≠
          ∑ i, (∑ j, b i j*(t.val:F)^j.val)^2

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

/-- A univariate real polynomial vanishing everywhere is zero. -/
lemma real_poly_eq_zero_of_eval_eq_zero (p : ℝ[X]) (h : ∀ x : ℝ, p.eval x = 0) : p = 0 := by
  by_contra hp
  have hcard : (Finset.range (p.natDegree + 1)).card ≤ p.roots.toFinset.card := by
    have hinj : Function.Injective (fun n : ℕ => (n : ℝ)) := Nat.cast_injective
    have hsub : (Finset.range (p.natDegree + 1)).image (fun n : ℕ => (n : ℝ)) ⊆ p.roots.toFinset := by
      intro x hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
      exact h x
    calc (Finset.range (p.natDegree + 1)).card
        = ((Finset.range (p.natDegree + 1)).image (fun n : ℕ => (n : ℝ))).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ p.roots.toFinset.card := Finset.card_le_card hsub
  have hle : p.roots.toFinset.card ≤ p.natDegree :=
    le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' p)
  simp only [Finset.card_range] at hcard
  omega

/-- A multivariate real polynomial vanishing everywhere is zero. -/
lemma mvPoly_eq_zero_of_eval_eq_zero :
    ∀ {k : ℕ} (p : MvPolynomial (Fin k) ℝ), (∀ x : Fin k → ℝ, MvPolynomial.eval x p = 0) → p = 0
  | 0, p, h => by
    have h0 : MvPolynomial.eval (fun i : Fin 0 => i.elim0) p = 0 := h _
    have hp : p = MvPolynomial.C (MvPolynomial.eval (fun i : Fin 0 => i.elim0) p) := by
      ext m
      have hm : m = 0 := Finsupp.ext fun i => i.elim0
      subst hm
      rw [MvPolynomial.coeff_C, if_pos rfl, MvPolynomial.eval_eq']
      rw [Finset.sum_eq_single (0 : Fin 0 →₀ ℕ)]
      · simp
      · intro b _ hb
        exact (hb (Finsupp.ext fun i => i.elim0)).elim
      · intro hnot
        simp [MvPolynomial.notMem_support_iff.mp hnot]
    rw [hp, h0, map_zero]
  | k + 1, p, h => by
    let q : Polynomial (MvPolynomial (Fin k) ℝ) := MvPolynomial.finSuccEquiv ℝ k p
    have hq : q = 0 := by
      apply Polynomial.ext
      intro d
      simp only [Polynomial.coeff_zero]
      apply mvPoly_eq_zero_of_eval_eq_zero (q.coeff d)
      intro x
      have hmap : q.map (MvPolynomial.eval x) = 0 := by
        apply real_poly_eq_zero_of_eval_eq_zero
        intro t
        have hev : (q.map (MvPolynomial.eval x)).eval t = MvPolynomial.eval (Fin.cons t x) p := by
          exact (MvPolynomial.eval_eq_eval_mv_eval' x t p).symm
        rw [hev]
        exact h (Fin.cons t x)
      have hc := congr_arg (fun r : ℝ[X] => r.coeff d) hmap
      simpa [Polynomial.coeff_map] using hc
    exact (MvPolynomial.finSuccEquiv ℝ k).injective (by simpa [q] using hq)

/-- Sums of squares in `MvPolynomial (Fin k) ℝ` are anisotropic. -/
lemma anisotropic_mvPoly (k : ℕ) {m : ℕ} (p : Fin m → MvPolynomial (Fin k) ℝ)
    (h : ∑ i, p i ^ 2 = 0) : ∀ i, p i = 0 := by
  intro i
  apply mvPoly_eq_zero_of_eval_eq_zero
  intro x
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

lemma poly_bound (v : Fin (d+1) → K) :
    (∑ j, C (v j)*X^j.val : K[X]).natDegree ≤ d := by
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow];omega)

lemma pack (p : K[X]) (hp : p.natDegree ≤ d) :
    (∑ j : Fin (d+1), C (p.coeff j.val)*X^j.val : K[X]) = p := by
  rw [Fin.sum_univ_eq_sum_range (fun j => C (p.coeff j)*X^j)]
  exact (as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp)).symm

lemma sample (v : Fin (d+1) → K) (t : K) :
    eval t (∑ j, C (v j)*X^j.val : K[X]) = ∑ j, v j*t^j.val := by
  simp [eval_finsetSum]

lemma sq_bound (p : Fin m → K[X]) (h : ∀ i, (p i).natDegree ≤ d) :
    (∑ i, p i ^ 2).natDegree ≤ 2*d := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  rw [natDegree_pow];gcongr;apply h

lemma samples_equal [CharZero K] {p : Fin m → K[X]} {q : Fin n → K[X]}
    (hp : ∀ i, (p i).natDegree ≤ d) (hq : ∀ i, (q i).natDegree ≤ d)
    (e : ∀ l : Fin (2*d+1), ∑ i, (eval (l.val:K) (p i))^2 = ∑ i, (eval (l.val:K) (q i))^2) :
    ∑ i, p i^2 = ∑ i, q i^2 := by
  have hi : Function.Injective (fun l : Fin (2*d+1) => (l.val:K)) :=
    fun _ _ g => Fin.ext (Nat.cast_injective (R:=K) g)
  apply eq_of_natDegree_lt_card_of_eval_eq _ _ hi
  · simpa only [eval_finsetSum,eval_pow] using e
  rw [Fintype.card_fin]
  exact Nat.lt_succ_of_le (max_le (sq_bound p hp) (sq_bound q hq))
end
end GramSamples

/- # Finite interpolation of squared norms -/
namespace GramSamples
open Finset Polynomial
noncomputable section
variable {K : Type*} [Field K] {m n d : ℕ}

lemma pin_value (han : ∀ {r : ℕ} (v : Fin r → K), ∑ i, v i ^ 2 = 0 → ∀ i, v i = 0)
    (p : Fin m → K[X]) (u : Fin m → K) (t : K)
    (e : ∑ i, (eval t (p i))^2 = ∑ i, (u i)^2) :
    ∃ q : Fin m → K[X], ∑ i, (p i)^2 = ∑ i, (q i)^2 ∧ ∀ i, eval t (q i) = u i := by
  let v := fun i => eval t (p i) - u i
  let s := ∑ i, v i ^ 2
  by_cases z : s = 0
  · exact ⟨p,rfl,fun i => sub_eq_zero.mp (han v z i)⟩
  let A := ∑ i, C (v i)*p i
  let B := C (2/s)*A
  have ht : 2*eval t A = s := by
    change 2*eval t _ = ∑ i, _
    rw [eval_finsetSum,Finset.mul_sum]
    have k : ∑ i, 2*eval t (C (v i)*p i) =
        ∑ i, (v i^2+(eval t (p i))^2-u i^2) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [eval_mul,eval_C];unfold v;ring
    rw [k,Finset.sum_sub_distrib,Finset.sum_add_distrib,e,add_sub_cancel_right]
  have hb : eval t B = 1 := by
    rw [eval_mul,eval_C,div_mul_eq_mul_div,ht,div_self z]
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
  rw [eval_sub,eval_mul,hb,eval_C,one_mul]
  unfold v;ring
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

lemma compress_fraction
    (hc : ∀ p : Fin (m+1) → K[X], ∃ q : Fin m → K[X], ∑ i, p i^2 = ∑ i, q i^2)
    (u : Fin (m+1) → FractionRing K[X]) :
    IsSumSqOfLength m (∑ i, u i^2) := by
  obtain ⟨f,p,hf,e⟩ := clear_denom u
  obtain ⟨q,hq⟩ := hc p
  let ι := algebraMap K[X] (FractionRing K[X])
  have ne : ι f ≠ 0 := (map_ne_zero_iff ι (IsFractionRing.injective _ _)).mpr hf
  refine ⟨fun i => ι (q i)/ι f,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 ne)
  have eq := congrArg ι hq
  rw [map_sum,map_sum] at eq
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Eq.trans ?_ (eq.trans ?_)
  · exact Finset.sum_congr rfl (fun i _ => by rw [map_pow,← mul_pow,← e i])
  apply Finset.sum_congr rfl
  intro i _
  rw [map_pow];field_simp
end
end GramSamples

/- # Finite interpolation of squared norms -/
namespace GramSamples
open Finset Polynomial
noncomputable section
variable {K : Type*} [Field K] {m n d : ℕ}
lemma bound_of_step {R : Type*} [CommRing R]
    (h : ∀ u : Fin (m+1) → R, IsSumSqOfLength m (∑ i, u i^2)) :
    m ∈ pythagorasBounds R := by
  intro a ha
  induction ha with
  | zero => exact ⟨fun _ => 0,by simp⟩
  | sq_add x h' ih =>
    obtain ⟨v,e⟩ := ih
    rw [e]
    simpa [Fin.sum_univ_succ,sq] using h (Fin.cons x v)

lemma change_fields {L : Type*} [Field L] (e : K ≃+* L) (h : m ∈ pythagorasBounds K) :
    m ∈ pythagorasBounds L := by
  apply bound_of_step
  intro u
  have g : IsSumSqOfLength (m+1) (∑ i, (e.symm (u i))^2) :=
    ⟨fun i => e.symm (u i),by simp [sq]⟩
  obtain ⟨v,hv⟩ := h _ g.isSumSq
  exact ⟨fun i => e (v i),by simpa only [map_sum,map_pow,map_mul,RingEquiv.apply_symm_apply] using congrArg e hv⟩

lemma degree_zero : IsLeast (pythagorasBounds (MvRatFunc (Fin 0) ℝ)) 1 := by
  have h : 1 ∈ pythagorasBounds ℝ := by
    intro a ha
    exact ⟨fun _ => Real.sqrt a,by simp [Real.mul_self_sqrt ha.nonneg]⟩
  let f := (MvPolynomial.isEmptyRingEquiv ℝ (Fin 0))
  have hi : Function.Injective f.toRingHom := f.injective
  let g : MvRatFunc (Fin 0) ℝ →+* ℝ := IsFractionRing.lift hi
  have hg : Function.Surjective g := by
    intro a
    exact ⟨algebraMap _ _ (f.symm a),by unfold g;rw [IsFractionRing.lift_algebraMap];exact f.apply_symm_apply a⟩
  refine ⟨change_fields (RingEquiv.ofBijective g ⟨g.injective,hg⟩).symm h,?_⟩
  intro m hm
  by_contra! l
  obtain rfl : m = 0 := by omega
  obtain ⟨v,e⟩ := hm 1 IsSumSq.one
  simp at e
end
end GramSamples

/- # Finite interpolation of squared norms -/
namespace GramSamples
open Finset Polynomial
noncomputable section
variable {K : Type*} [Field K] {m n d : ℕ}
variable [CharZero K]

lemma sample_witness {p : Fin m → K[X]} (hp : ∀ i, (p i).natDegree ≤ d)
    (b : Fin n → Fin (d+1) → K)
    (eq : ∀ t : Fin (2*d+1), ∑ i, (eval (t.val:K) (p i))^2 =
      ∑ i, (∑ j, b i j*(t.val:K)^j.val)^2) :
    ∃ q : Fin n → K[X], ∑ i, p i^2 = ∑ i, q i^2 := by
  refine ⟨fun i => ∑ j, C (b i j)*X^j.val,samples_equal hp (fun i => poly_bound (b i)) ?_⟩
  intro t
  simp only [sample]
  exact eq t

end
end GramSamples

/- # Finite interpolation of squared norms -/
namespace GramSamples
open Finset Polynomial
noncomputable section
variable {K : Type*} [Field K] {m n d : ℕ}
lemma pinned_samples
    (han : ∀ {r : ℕ} (v : Fin r → K), ∑ i, v i ^ 2 = 0 → ∀ i, v i = 0)
    (hp : n ∈ pythagorasBounds (FractionRing K[X]))
    (a : Fin m → Fin (d+1) → K) (u : Fin n → K)
    (h : ∑ i, a i 0^2 = ∑ i, u i^2) :
    ∃ b : Fin n → Fin (d+1) → K, (∀ i, b i 0 = u i) ∧
      ∀ t : Fin (2*d+1), ∑ i, (∑ j, a i j*(t.val:K)^j.val)^2 =
        ∑ i, (∑ j, b i j*(t.val:K)^j.val)^2 := by
  let p := fun i => ∑ j, C (a i j)*X^j.val
  let f := ∑ i, p i^2
  let ι := algebraMap K[X] (FractionRing K[X])
  have g : IsSumSqOfLength m (ι f) := by
    refine ⟨fun i => ι (p i),?_⟩
    simp only [f,map_sum,map_mul,sq]
  obtain ⟨v,hv⟩ := cassels_descent han (hp _ g.isSumSq)
  have hz (i) : eval 0 (p i) = a i 0 := by
    unfold p
    rw [sample,Finset.sum_eq_single_of_mem 0 (mem_univ _)]
    · simp
    intro j _ hj
    rw [zero_pow (show j.val ≠ 0 from fun h0 => hj (Fin.ext h0)),mul_zero]
  have e : ∑ i, (eval 0 (v i))^2 = ∑ i, u i^2 := by
    rw [← h]
    have he := congrArg (eval 0) hv.symm
    simpa only [f,eval_finsetSum,eval_pow,hz] using he
  obtain ⟨q,hq,he⟩ := pin_value han v u 0 e
  have hd : ∀ i, (q i).natDegree ≤ d :=
    cassels_degree han q (by rw [← hq,← hv];exact sq_bound p fun i => poly_bound (a i))
  refine ⟨fun i j => (q i).coeff j.val,fun i => (coeff_zero_eq_eval_zero (q i)).trans (he i),?_⟩
  intro t
  have g' := congrArg (eval (t.val:K)) (hv.trans hq)
  simp only [f,p,eval_finsetSum,eval_pow,eval_mul,eval_C,eval_X] at g'
  rw [g']
  apply Finset.sum_congr rfl
  intro i _
  rw [← sample (fun j : Fin (d+1) => (q i).coeff j.val),pack _ (hd i)]
end
end GramSamples

/- # Finite interpolation of squared norms -/
namespace GramSamples
open Finset Polynomial
noncomputable section
variable {K : Type*} [Field K] {m n d : ℕ}
variable [CharZero K]

lemma normalized_step
    (han : ∀ {r : ℕ} (v : Fin r → K), ∑ i, v i ^ 2 = 0 → ∀ i, v i = 0)
    (hk : m ∈ pythagorasBounds K)
    (h : ∀ (d : ℕ) (a : Fin (m+1) → Fin (d+1) → K), a 0 0 = 0 →
      ∃ b : Fin m → Fin (d+1) → K, (∀ i, b i 0 = a i.succ 0) ∧
      ∀ t : Fin (2*d+1), ∑ i, (∑ j, a i j*(t.val:K)^j.val)^2 =
        ∑ i, (∑ j, b i j*(t.val:K)^j.val)^2) :
    m ∈ pythagorasBounds (FractionRing K[X]) := by
  apply bound_of_step
  apply compress_fraction
  intro p
  have hv : IsSumSqOfLength (m+1) (∑ i, (eval 0 (p i))^2) :=
    ⟨fun i => eval 0 (p i),by simp only [sq]⟩
  obtain ⟨v,ev⟩ := hk _ hv.isSumSq
  have hu : ∑ i, (eval 0 (p i))^2 = ∑ i, ((Fin.cons (0:K) v) i)^2 := by
    simpa only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,sq,zero_mul,zero_add] using ev
  obtain ⟨q,eq,hq⟩ := pin_value han p (Fin.cons (0:K) v) 0 hu
  let d := univ.sup (fun i => (q i).natDegree)
  have hd : ∀ i, (q i).natDegree ≤ d := fun i => Finset.le_sup
    (f:=fun j => (q j).natDegree) (mem_univ i)
  have hz : (q 0).coeff 0 = 0 := by rw [coeff_zero_eq_eval_zero,hq,Fin.cons_zero]
  obtain ⟨b,_,hb⟩ := h d (fun i j => (q i).coeff j.val) hz
  rw [eq]
  apply sample_witness hd b
  intro t
  rw [← hb t]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sample (fun j : Fin (d+1) => (q i).coeff j.val),pack _ (hd i)]

omit [CharZero K] in
lemma normalized_return
    (han : ∀ {r : ℕ} (v : Fin r → K), ∑ i, v i ^ 2 = 0 → ∀ i, v i = 0)
    (hp : m ∈ pythagorasBounds (FractionRing K[X]))
    (d : ℕ) (a : Fin (m+1) → Fin (d+1) → K) (hz : a 0 0 = 0) :
    ∃ b : Fin m → Fin (d+1) → K, (∀ i, b i 0 = a i.succ 0) ∧
      ∀ t : Fin (2*d+1), ∑ i, (∑ j, a i j*(t.val:K)^j.val)^2 =
        ∑ i, (∑ j, b i j*(t.val:K)^j.val)^2 := by
  exact pinned_samples han hp a (fun i : Fin m => a i.succ 0)
    (by rw [Fin.sum_univ_succ,hz,zero_pow (by decide : 2 ≠ 0),zero_add])
end
end GramSamples

open GramSamples

lemma upper (h : H1) : ∀ n, 2^n ∈ pythagorasBounds (MvRatFunc (Fin n) ℝ) := by
  intro n
  induction n with
  | zero => rw [pow_zero];exact degree_zero.1
  | succ n ih =>
    obtain ⟨e⟩ := split_field n
    have hk : 2^(n+1) ∈ pythagorasBounds (MvRatFunc (Fin n) ℝ) := by
      intro x hx
      exact (ih _ hx).of_le (by rw [pow_succ];omega)
    exact change_fields e.symm (normalized_step (anisotropic_mvRatFunc n) hk (h n))

lemma lower (h : H2) (n k : ℕ) (hk : k ∈ pythagorasBounds (MvRatFunc (Fin (n+1)) ℝ)) :
    2^(n+1) ≤ k := by
  by_contra! l
  have h' : 2^(n+1)-1 ∈ pythagorasBounds (MvRatFunc (Fin (n+1)) ℝ) :=
    fun x hx => (hk x hx).of_le (by omega)
  obtain ⟨e⟩ := split_field n
  obtain ⟨d,a,ha,ob⟩ := h n
  obtain ⟨b,hb,eq⟩ := normalized_return (anisotropic_mvRatFunc n) (change_fields e h') d a ha
  obtain ⟨t,nt⟩ := ob b hb
  exact nt (eq t)

theorem main : H1 → H2 → type_of% @PfisterPythagorasNumber.pfister_problem.variants.eq_two_pow := by
  intro h₁ h₂ n
  cases n with
  | zero => rw [pow_zero];exact degree_zero
  | succ n => exact ⟨upper h₁ _,fun k hk => lower h₂ n k hk⟩

end OMA.R_PfisterPythagorasNumber_pfister_problem_variants_eq_two_pow_R3
