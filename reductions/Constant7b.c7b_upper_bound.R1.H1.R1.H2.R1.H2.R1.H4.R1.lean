import OMAReductions.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Reduction Constant7b.c7b_upper_bound.R1.H1.R1.H2.R1.H2.R1.H4.R1
-- Credit: @bigdegenenergy
-- Reduces the irreducible genuinely-bivariate algebraic independence measure for (pi, omega)
-- at bounded degree 1 <= D <= 3 * 10^14 to three modular components:
-- (H1) Linear independence measure for 1, pi, omega (degree D = 1),
-- (H2) Univariate transcendence measure for the period-quasiperiod ratio pi / omega
--      (homogeneous polynomials of degree 2 <= D <= 3 * 10^14), and
-- (H3) Irreducible bivariate algebraic independence measure in lemniscatic period-quasiperiod
--      coordinates (omega, pi / (4 * omega)) of bidegree <= (D, D) for 2 <= D <= 3 * 10^14.

/-!
# Reduction of the irreducible bivariate algebraic independence measure for `(pi, omega)`

Separates the linear case `D = 1`, reduces homogeneous bivariate polynomials to univariate
polynomials in `pi / omega`, and transforms non-homogeneous irreducible polynomials in
`Z[X, Y]` via the birational change of variables `X = 4 * U * V`, `Y = U` (dividing out the
minimal total-degree power of `U` and integer content) to primitive irreducible polynomials
in lemniscatic period-quasiperiod coordinates `(omega, pi / (4 * omega))`.
-/

namespace OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1

open Real MeasureTheory

private lemma integrableOn_rpow_one_sub {p : ℝ} (hp : -1 < p) :
    IntegrableOn (fun t : ℝ => (1 - t) ^ p) (Set.Ioo (0 : ℝ) 1) volume := by
  have hint : IntervalIntegrable (fun x : ℝ => x ^ p) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' hp
  have hint' : IntervalIntegrable (fun t : ℝ => (1 - t) ^ p) volume 0 1 := by
    simpa [sub_zero, sub_self] using (hint.comp_sub_left 1).symm
  have hIoc : IntegrableOn (fun t : ℝ => (1 - t) ^ p) (Set.Ioc (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint'
  exact hIoc.mono_set Set.Ioo_subset_Ioc_self

private lemma integrableOn_lemniscate :
    IntegrableOn (fun t : ℝ => 1 / Real.sqrt (1 - t ^ 4)) (Set.Ioo (0 : ℝ) 1) volume := by
  have hg : IntegrableOn (fun t : ℝ => (1 - t) ^ (-(1 : ℝ) / 2)) (Set.Ioo (0 : ℝ) 1) volume :=
    integrableOn_rpow_one_sub (by norm_num)
  have hcont : ContinuousOn (fun t : ℝ => 1 / Real.sqrt (1 - t ^ 4)) (Set.Ioo (0 : ℝ) 1) := by
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · exact Continuous.continuousOn (by fun_prop)
    · intro t ht
      have ht0 : 0 < t := ht.1
      have ht1 : t < 1 := ht.2
      have ht2 : t ^ 2 < 1 := by nlinarith
      have ht4 : t ^ 4 < 1 := by nlinarith [sq_nonneg t]
      exact (Real.sqrt_pos.mpr (by linarith)).ne'
  refine hg.mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 := ht.2
  have ht2 : t ^ 2 < 1 := by nlinarith
  have ht4 : t ^ 4 < 1 := by nlinarith [sq_nonneg t]
  have h1mt : 0 < 1 - t := by linarith
  have h1mt4 : 0 < 1 - t ^ 4 := by linarith
  have hle : 1 - t ≤ 1 - t ^ 4 := by
    have : t ^ 4 ≤ t := by nlinarith [sq_nonneg t]
    linarith
  have hsqrt_le : Real.sqrt (1 - t) ≤ Real.sqrt (1 - t ^ 4) := Real.sqrt_le_sqrt hle
  have hdiv : 1 / Real.sqrt (1 - t ^ 4) ≤ 1 / Real.sqrt (1 - t) :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr h1mt) hsqrt_le
  have hrpow : 1 / Real.sqrt (1 - t) = (1 - t) ^ (-(1 : ℝ) / 2) := by
    rw [show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring, Real.rpow_neg h1mt.le, ← Real.sqrt_eq_rpow,
      ← one_div]
  rw [Real.norm_eq_abs, abs_of_pos (div_pos zero_lt_one (Real.sqrt_pos.mpr h1mt4)), ← hrpow]
  exact hdiv

private lemma omega_ge_one :
    (1 : ℝ) ≤ ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4) := by
  have hconst : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo (0 : ℝ) 1) volume :=
    integrableOn_const (by simp)
  have hmono :
      (∫ _ in Set.Ioo (0 : ℝ) 1, (1 : ℝ)) ≤
        ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4) := by
    refine MeasureTheory.setIntegral_mono_on hconst integrableOn_lemniscate measurableSet_Ioo ?_
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := ht.2
    have ht2 : t ^ 2 < 1 := by nlinarith
    have ht4 : t ^ 4 < 1 := by nlinarith [sq_nonneg t]
    have h1mt4 : 0 < 1 - t ^ 4 := by linarith
    have hsq1 : Real.sqrt (1 - t ^ 4) ≤ 1 := by
      exact Real.sqrt_le_one.mpr (by nlinarith [pow_nonneg ht0.le 4])
    exact (le_div_iff₀ (Real.sqrt_pos.mpr h1mt4)).mpr (by linarith)
  have h1 : (∫ _ in Set.Ioo (0 : ℝ) 1, (1 : ℝ)) = 1 := by
    simp
  linarith

private lemma finsupp_fin2_sum (m : Fin 2 →₀ ℕ) :
    m.sum (fun _ e => e) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

private lemma finsupp_fin2_eq (m : Fin 2 →₀ ℕ) :
    m = Finsupp.single (0 : Fin 2) (m 0) + Finsupp.single (1 : Fin 2) (m 1) := by
  ext i
  fin_cases i <;> simp

private lemma aeval_fin2_eq (P : MvPolynomial (Fin 2) ℤ) (x y : ℝ) :
    MvPolynomial.aeval ![x, y] P =
      ∑ m ∈ P.support, ((P.coeff m : ℤ) : ℝ) * (x ^ m 0 * y ^ m 1) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Fin.prod_univ_two]

private lemma degreeOf_le_of_mem_support {P : MvPolynomial (Fin 2) ℤ} {m : Fin 2 →₀ ℕ}
    (hm : m ∈ P.support) (i : Fin 2) : m i ≤ P.degreeOf i := by
  rw [MvPolynomial.degreeOf_eq_sup]
  exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s i) hm

private lemma exists_mem_support_degreeOf {P : MvPolynomial (Fin 2) ℤ} (hP : P ≠ 0) (i : Fin 2) :
    ∃ m ∈ P.support, m i = P.degreeOf i := by
  have hne : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP
  obtain ⟨m, hm, hsup⟩ := Finset.exists_mem_eq_sup P.support hne (fun s : Fin 2 →₀ ℕ => s i)
  refine ⟨m, hm, ?_⟩
  rw [MvPolynomial.degreeOf_eq_sup]
  simpa [Finset.sup'_eq_sup] using hsup.symm

private lemma eq_C_of_totalDegree_eq_zero (P : MvPolynomial (Fin 2) ℤ)
    (h : P.totalDegree = 0) : P = MvPolynomial.C (P.coeff 0) := by
  ext m
  by_cases hm0 : m = 0
  · subst hm0
    rw [MvPolynomial.coeff_C]
    simp
  · rw [MvPolynomial.coeff_C, if_neg (Ne.symm hm0)]
    by_contra hne
    have hmem : m ∈ P.support := MvPolynomial.mem_support_iff.mpr hne
    have hle := MvPolynomial.le_totalDegree hmem
    rw [finsupp_fin2_sum, h] at hle
    apply hm0
    ext i
    fin_cases i <;> simp <;> omega

private lemma isUnit_mvPoly_int {u : MvPolynomial (Fin 2) ℤ} (hu : IsUnit u) :
    u = 1 ∨ u = -1 := by
  rcases hu with ⟨⟨u, v, huv, _⟩, rfl⟩
  change u = 1 ∨ u = -1
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, zero_mul] at huv
    exact zero_ne_one huv
  have hv0 : v ≠ 0 := by
    intro h
    rw [h, mul_zero] at huv
    exact zero_ne_one huv
  have hdeg : u.totalDegree + v.totalDegree = 0 := by
    rw [← MvPolynomial.totalDegree_mul_of_isDomain hu0 hv0, huv, MvPolynomial.totalDegree_one]
  have hu_deg : u.totalDegree = 0 := by omega
  have hv_deg : v.totalDegree = 0 := by omega
  have huC := eq_C_of_totalDegree_eq_zero u hu_deg
  have hvC := eq_C_of_totalDegree_eq_zero v hv_deg
  have hmul : u.coeff 0 * v.coeff 0 = 1 := by
    have h1 : MvPolynomial.C (u.coeff 0 * v.coeff 0) = (1 : MvPolynomial (Fin 2) ℤ) := by
      rw [map_mul, ← huC, ← hvC, huv]
    have h2 := congrArg (fun p : MvPolynomial (Fin 2) ℤ => p.coeff 0) h1
    rw [MvPolynomial.coeff_C, if_pos rfl, MvPolynomial.coeff_one, if_pos rfl] at h2
    exact h2
  have hunit : IsUnit (u.coeff 0) := isUnit_iff_exists_inv.mpr ⟨v.coeff 0, hmul⟩
  rcases Int.isUnit_iff.mp hunit with h1 | hneg1
  · left
    rw [huC, h1, map_one]
  · right
    rw [huC, hneg1, map_neg, map_one]

-- Lexicographic order on Fin 2 ->0 Nat via Prod.Lex (m 0, m 1)
private def lexKey (m : Fin 2 →₀ ℕ) : ℕ ×ₗ ℕ :=
  toLex (m 0, m 1)

private lemma lexKey_injective : Function.Injective lexKey := by
  intro a b hab
  have h0 : a 0 = b 0 := congrArg (fun p : ℕ ×ₗ ℕ => (ofLex p).1) hab
  have h1 : a 1 = b 1 := congrArg (fun p : ℕ ×ₗ ℕ => (ofLex p).2) hab
  ext i
  fin_cases i <;> assumption

private lemma lexKey_add_lt_of_lt_left {a₁ a₂ b₁ b₂ : Fin 2 →₀ ℕ}
    (ha : lexKey a₁ < lexKey a₂) (hb : lexKey b₁ ≤ lexKey b₂) :
    lexKey (a₁ + b₁) < lexKey (a₂ + b₂) := by
  rcases Prod.Lex.lt_iff.mp ha with h0 | ⟨h0, h1⟩
  · simp only [lexKey, ofLex_toLex] at h0
    rcases Prod.Lex.le_iff.mp hb with hb0 | ⟨hb0, _⟩
    · simp only [lexKey, ofLex_toLex] at hb0
      exact Prod.Lex.lt_iff.mpr (Or.inl (by simp [lexKey]; omega))
    · simp only [lexKey, ofLex_toLex] at hb0
      exact Prod.Lex.lt_iff.mpr (Or.inl (by simp [lexKey]; omega))
  · simp only [lexKey, ofLex_toLex] at h0 h1
    rcases Prod.Lex.le_iff.mp hb with hb0 | ⟨hb0, hb1⟩
    · simp only [lexKey, ofLex_toLex] at hb0
      exact Prod.Lex.lt_iff.mpr (Or.inl (by simp [lexKey]; omega))
    · simp only [lexKey, ofLex_toLex] at hb0 hb1
      exact Prod.Lex.lt_iff.mpr (Or.inr ⟨by simp [lexKey]; omega, by simp [lexKey]; omega⟩)

private lemma lexKey_add_lt_of_lt_right {a₁ a₂ b₁ b₂ : Fin 2 →₀ ℕ}
    (ha : lexKey a₁ ≤ lexKey a₂) (hb : lexKey b₁ < lexKey b₂) :
    lexKey (a₁ + b₁) < lexKey (a₂ + b₂) := by
  simpa [add_comm] using lexKey_add_lt_of_lt_left hb ha

private lemma exists_lexMax {P : MvPolynomial (Fin 2) ℤ} (hP : P ≠ 0) :
    ∃ m ∈ P.support, ∀ n ∈ P.support, lexKey n ≤ lexKey m := by
  have hne : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image P.support lexKey hne
  exact ⟨m, hm, hmax⟩

private lemma exists_lexMin {P : MvPolynomial (Fin 2) ℤ} (hP : P ≠ 0) :
    ∃ m ∈ P.support, ∀ n ∈ P.support, lexKey m ≤ lexKey n := by
  have hne : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image P.support lexKey hne
  exact ⟨m, hm, hmin⟩

private lemma coeff_mul_lexMax {U V : MvPolynomial (Fin 2) ℤ}
    {mU mV : Fin 2 →₀ ℕ}
    (hmU : ∀ n ∈ U.support, lexKey n ≤ lexKey mU)
    (hmV : ∀ n ∈ V.support, lexKey n ≤ lexKey mV) :
    (U * V).coeff (mU + mV) = U.coeff mU * V.coeff mV := by
  rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (mU, mV)]
  · intro x hx hne
    by_cases h1 : x.1 ∈ U.support
    · by_cases h2 : x.2 ∈ V.support
      · exfalso
        have hsum : x.1 + x.2 = mU + mV := by simpa using hx
        have hle1 : lexKey x.1 ≤ lexKey mU := hmU x.1 h1
        have hle2 : lexKey x.2 ≤ lexKey mV := hmV x.2 h2
        by_cases heq1 : x.1 = mU
        · have heq2 : x.2 = mV := by
            have : mU + x.2 = mU + mV := by rwa [heq1] at hsum
            exact add_left_cancel this
          exact hne (Prod.ext heq1 heq2)
        · have hlt1 : lexKey x.1 < lexKey mU :=
            lt_of_le_of_ne hle1 (fun h => heq1 (lexKey_injective h))
          have hlt := lexKey_add_lt_of_lt_left hlt1 hle2
          rw [hsum] at hlt
          exact lt_irrefl _ hlt
      · rw [MvPolynomial.notMem_support_iff.mp h2, mul_zero]
    · rw [MvPolynomial.notMem_support_iff.mp h1, zero_mul]
  · intro hnot
    exact False.elim (hnot (by simp))

private lemma coeff_mul_lexMin {U V : MvPolynomial (Fin 2) ℤ}
    {mU mV : Fin 2 →₀ ℕ}
    (hmU : ∀ n ∈ U.support, lexKey mU ≤ lexKey n)
    (hmV : ∀ n ∈ V.support, lexKey mV ≤ lexKey n) :
    (U * V).coeff (mU + mV) = U.coeff mU * V.coeff mV := by
  rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (mU, mV)]
  · intro x hx hne
    by_cases h1 : x.1 ∈ U.support
    · by_cases h2 : x.2 ∈ V.support
      · exfalso
        have hsum : x.1 + x.2 = mU + mV := by simpa using hx
        have hle1 : lexKey mU ≤ lexKey x.1 := hmU x.1 h1
        have hle2 : lexKey mV ≤ lexKey x.2 := hmV x.2 h2
        by_cases heq1 : x.1 = mU
        · have heq2 : x.2 = mV := by
            have : mU + x.2 = mU + mV := by rwa [heq1] at hsum
            exact add_left_cancel this
          exact hne (Prod.ext heq1 heq2)
        · have hlt1 : lexKey mU < lexKey x.1 :=
            lt_of_le_of_ne hle1 (fun h => heq1 (lexKey_injective h.symm))
          have hlt := lexKey_add_lt_of_lt_left hlt1 hle2
          rw [hsum] at hlt
          exact lt_irrefl _ hlt
      · rw [MvPolynomial.notMem_support_iff.mp h2, mul_zero]
    · rw [MvPolynomial.notMem_support_iff.mp h1, zero_mul]
  · intro hnot
    exact False.elim (hnot (by simp))

private lemma eq_monomial_of_dvd_C_mul_X1_pow {U V : MvPolynomial (Fin 2) ℤ} {c : ℤ} {s : ℕ}
    (hc : c ≠ 0) (hUV : U * V = MvPolynomial.C c * (MvPolynomial.X 1) ^ s) :
    ∃ m₀ : Fin 2 →₀ ℕ, m₀ 0 = 0 ∧ U.support = {m₀} := by
  have hRHS_eq :
      MvPolynomial.C c * (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℤ) ^ s =
        MvPolynomial.monomial (Finsupp.single (1 : Fin 2) s) c := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]
  rw [hRHS_eq] at hUV
  have hRHS_ne : MvPolynomial.monomial (Finsupp.single (1 : Fin 2) s) c ≠ 0 := by
    intro h0
    have := congrArg (fun p : MvPolynomial (Fin 2) ℤ => p.coeff (Finsupp.single (1 : Fin 2) s)) h0
    simp [hc] at this
  have hU_ne : U ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hUV
    exact hRHS_ne hUV.symm
  have hV_ne : V ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hUV
    exact hRHS_ne hUV.symm
  obtain ⟨mUmax, hmUmax_mem, hmUmax⟩ := exists_lexMax hU_ne
  obtain ⟨mVmax, hmVmax_mem, hmVmax⟩ := exists_lexMax hV_ne
  obtain ⟨mUmin, hmUmin_mem, hmUmin⟩ := exists_lexMin hU_ne
  obtain ⟨mVmin, hmVmin_mem, hmVmin⟩ := exists_lexMin hV_ne
  have hmax_mem : mUmax + mVmax ∈ (U * V).support := by
    rw [MvPolynomial.mem_support_iff, coeff_mul_lexMax hmUmax hmVmax]
    exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hmUmax_mem)
      (MvPolynomial.mem_support_iff.mp hmVmax_mem)
  have hmin_mem : mUmin + mVmin ∈ (U * V).support := by
    rw [MvPolynomial.mem_support_iff, coeff_mul_lexMin hmUmin hmVmin]
    exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hmUmin_mem)
      (MvPolynomial.mem_support_iff.mp hmVmin_mem)
  have hsupp_rhs : (U * V).support = {Finsupp.single (1 : Fin 2) s} := by
    rw [hUV, MvPolynomial.support_monomial, if_neg hc]
  rw [hsupp_rhs, Finset.mem_singleton] at hmax_mem hmin_mem
  have hU_le : lexKey mUmin ≤ lexKey mUmax := hmUmax mUmin hmUmin_mem
  have hV_le : lexKey mVmin ≤ lexKey mVmax := hmVmax mVmin hmVmin_mem
  have hU_eq : mUmin = mUmax := by
    by_contra hne
    have hlt : lexKey mUmin < lexKey mUmax :=
      lt_of_le_of_ne hU_le (fun h => hne (lexKey_injective h))
    have hadd := lexKey_add_lt_of_lt_left hlt hV_le
    rw [hmin_mem, hmax_mem] at hadd
    exact lt_irrefl _ hadd
  have hm0 : mUmax 0 = 0 := by
    have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hmax_mem
    simp at h0
    omega
  refine ⟨mUmax, hm0, ?_⟩
  ext m
  simp only [Finset.mem_singleton]
  constructor
  · intro hm
    have h1 : lexKey mUmax ≤ lexKey m := by rw [← hU_eq]; exact hmUmin m hm
    have h2 : lexKey m ≤ lexKey mUmax := hmUmax m hm
    exact lexKey_injective (le_antisymm h2 h1)
  · rintro rfl
    exact hmUmax_mem

-- Backwards birational map back k R sending U^a V^b (with b <= k) to 4^(k - b) X^b Y^(a + k - b)
private noncomputable def back (k : ℕ) (R : MvPolynomial (Fin 2) ℤ) : MvPolynomial (Fin 2) ℤ :=
  ∑ n ∈ R.support,
    MvPolynomial.monomial
      (Finsupp.single (0 : Fin 2) (n 1) + Finsupp.single (1 : Fin 2) (n 0 + k - n 1))
      (4 ^ (k - n 1) * R.coeff n)

private lemma back_zero (k : ℕ) : back k 0 = 0 := by
  simp [back]

private lemma back_add (k : ℕ) (R₁ R₂ : MvPolynomial (Fin 2) ℤ) :
    back k (R₁ + R₂) = back k R₁ + back k R₂ := by
  classical
  unfold back
  let S : Finset (Fin 2 →₀ ℕ) := R₁.support ∪ R₂.support
  have h0 :
      ∑ n ∈ (R₁ + R₂).support,
        MvPolynomial.monomial
          (Finsupp.single (0 : Fin 2) (n 1) + Finsupp.single (1 : Fin 2) (n 0 + k - n 1))
          (4 ^ (k - n 1) * (R₁ + R₂).coeff n) =
      ∑ n ∈ S,
        MvPolynomial.monomial
          (Finsupp.single (0 : Fin 2) (n 1) + Finsupp.single (1 : Fin 2) (n 0 + k - n 1))
          (4 ^ (k - n 1) * (R₁ + R₂).coeff n) := by
    refine Finset.sum_subset MvPolynomial.support_add fun n _ hn => ?_
    simp [MvPolynomial.notMem_support_iff.mp hn]
  have h1 :
      ∑ n ∈ R₁.support,
        MvPolynomial.monomial
          (Finsupp.single (0 : Fin 2) (n 1) + Finsupp.single (1 : Fin 2) (n 0 + k - n 1))
          (4 ^ (k - n 1) * R₁.coeff n) =
      ∑ n ∈ S,
        MvPolynomial.monomial
          (Finsupp.single (0 : Fin 2) (n 1) + Finsupp.single (1 : Fin 2) (n 0 + k - n 1))
          (4 ^ (k - n 1) * R₁.coeff n) := by
    refine Finset.sum_subset Finset.subset_union_left fun n _ hn => ?_
    simp [MvPolynomial.notMem_support_iff.mp hn]
  have h2 :
      ∑ n ∈ R₂.support,
        MvPolynomial.monomial
          (Finsupp.single (0 : Fin 2) (n 1) + Finsupp.single (1 : Fin 2) (n 0 + k - n 1))
          (4 ^ (k - n 1) * R₂.coeff n) =
      ∑ n ∈ S,
        MvPolynomial.monomial
          (Finsupp.single (0 : Fin 2) (n 1) + Finsupp.single (1 : Fin 2) (n 0 + k - n 1))
          (4 ^ (k - n 1) * R₂.coeff n) := by
    refine Finset.sum_subset Finset.subset_union_right fun n _ hn => ?_
    simp [MvPolynomial.notMem_support_iff.mp hn]
  rw [h0, h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [MvPolynomial.coeff_add, mul_add, map_add]

private lemma back_sum {ι : Type*} (k : ℕ) (s : Finset ι) (f : ι → MvPolynomial (Fin 2) ℤ) :
    back k (∑ i ∈ s, f i) = ∑ i ∈ s, back k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [back_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, back_add, ih, Finset.sum_insert ha]

private lemma back_monomial (k : ℕ) (n : Fin 2 →₀ ℕ) (c : ℤ) :
    back k (MvPolynomial.monomial n c) =
      MvPolynomial.monomial
        (Finsupp.single (0 : Fin 2) (n 1) + Finsupp.single (1 : Fin 2) (n 0 + k - n 1))
        (4 ^ (k - n 1) * c) := by
  by_cases hc : c = 0
  · subst hc; simp [back]
  · simp [back, MvPolynomial.support_monomial, hc]

private lemma back_C_mul (k : ℕ) (c : ℤ) (R : MvPolynomial (Fin 2) ℤ) :
    back k (MvPolynomial.C c * R) = MvPolynomial.C c * back k R := by
  conv_lhs => rw [R.as_sum]
  rw [Finset.mul_sum, back_sum]
  conv_rhs => rw [R.as_sum]
  rw [back_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [MvPolynomial.C_mul_monomial, back_monomial, back_monomial, MvPolynomial.C_mul_monomial]
  congr 1
  ring

private lemma back_mul {kA kB : ℕ} {A B : MvPolynomial (Fin 2) ℤ}
    (hA : A.degreeOf 1 ≤ kA) (hB : B.degreeOf 1 ≤ kB) :
    back (kA + kB) (A * B) = back kA A * back kB B := by
  conv_lhs => rw [A.as_sum, B.as_sum, Finset.sum_mul]
  rw [back_sum]
  conv_rhs => rw [A.as_sum, B.as_sum, back_sum, back_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun nA hnA => ?_
  rw [Finset.mul_sum, back_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun nB hnB => ?_
  have h1A : nA 1 ≤ kA := le_trans (degreeOf_le_of_mem_support hnA 1) hA
  have h1B : nB 1 ≤ kB := le_trans (degreeOf_le_of_mem_support hnB 1) hB
  rw [MvPolynomial.monomial_mul, back_monomial, back_monomial, back_monomial,
    MvPolynomial.monomial_mul]
  refine congrArg₂ (fun a b => MvPolynomial.monomial a b) ?_ ?_
  · ext i
    fin_cases i
    · change (Finsupp.single (0 : Fin 2) ((nA + nB) 1) +
        Finsupp.single (1 : Fin 2) ((nA + nB) 0 + (kA + kB) - (nA + nB) 1)) 0 =
        ((Finsupp.single (0 : Fin 2) (nA 1) + Finsupp.single (1 : Fin 2) (nA 0 + kA - nA 1)) +
         (Finsupp.single (0 : Fin 2) (nB 1) + Finsupp.single (1 : Fin 2) (nB 0 + kB - nB 1))) 0
      simp
    · change (Finsupp.single (0 : Fin 2) ((nA + nB) 1) +
        Finsupp.single (1 : Fin 2) ((nA + nB) 0 + (kA + kB) - (nA + nB) 1)) 1 =
        ((Finsupp.single (0 : Fin 2) (nA 1) + Finsupp.single (1 : Fin 2) (nA 0 + kA - nA 1)) +
         (Finsupp.single (0 : Fin 2) (nB 1) + Finsupp.single (1 : Fin 2) (nB 0 + kB - nB 1))) 1
      simp
      omega
  · have hexp : kA + kB - (nA + nB) 1 = (kA - nA 1) + (kB - nB 1) := by
      simp only [Finsupp.coe_add, Pi.add_apply]
      omega
    rw [hexp, pow_add]
    ring

private lemma back_support_card_eq {k : ℕ} {B : MvPolynomial (Fin 2) ℤ}
    (hB : B.degreeOf 1 ≤ k) :
    ∀ n ∈ B.support,
      Finsupp.single (0 : Fin 2) (n 1) + Finsupp.single (1 : Fin 2) (n 0 + k - n 1) ∈
        (back k B).support := by
  intro n hn
  let ψ : (Fin 2 →₀ ℕ) → (Fin 2 →₀ ℕ) := fun m =>
    Finsupp.single (0 : Fin 2) (m 1) + Finsupp.single (1 : Fin 2) (m 0 + k - m 1)
  have hψ_inj : ∀ m₁ ∈ B.support, ∀ m₂ ∈ B.support, ψ m₁ = ψ m₂ → m₁ = m₂ := by
    intro m₁ hm₁ m₂ hm₂ heq
    have h1 : m₁ 1 ≤ k := le_trans (degreeOf_le_of_mem_support hm₁ 1) hB
    have h2 : m₂ 1 ≤ k := le_trans (degreeOf_le_of_mem_support hm₂ 1) hB
    have heq0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
    have heq1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
    simp only [ψ, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add] at heq0 heq1
    ext i
    fin_cases i
    · change m₁ 0 = m₂ 0; omega
    · change m₁ 1 = m₂ 1; exact heq0
  have hcoeff : (back k B).coeff (ψ n) = 4 ^ (k - n 1) * B.coeff n := by
    unfold back
    rw [MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single n]
    · simp [ψ]
    · intro m hm hmn
      rw [MvPolynomial.coeff_monomial, if_neg]
      intro heq
      exact hmn (hψ_inj m hm n hn heq)
    · intro hnot
      exact False.elim (hnot hn)
  rw [MvPolynomial.mem_support_iff, hcoeff]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (MvPolynomial.mem_support_iff.mp hn)

private lemma exists_y_deg_zero_of_irred {P : MvPolynomial (Fin 2) ℤ}
    (hP_irred : Irreducible P) (hdeg0 : 1 ≤ P.degreeOf 0) :
    ∃ m ∈ P.support, m 1 = 0 := by
  by_contra hall
  push Not at hall
  have hX1_dvd : MvPolynomial.X (1 : Fin 2) ∣ P := by
    refine ⟨∑ m ∈ P.support,
      MvPolynomial.monomial
        (Finsupp.single (0 : Fin 2) (m 0) + Finsupp.single (1 : Fin 2) (m 1 - 1))
        (P.coeff m), ?_⟩
    rw [Finset.mul_sum]
    conv_lhs => rw [P.as_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm1 : 1 ≤ m 1 := Nat.pos_of_ne_zero (hall m hm)
    rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
    refine congrArg₂ (fun a b => MvPolynomial.monomial a b) ?_ rfl
    ext i
    fin_cases i
    · change m 0 = (Finsupp.single (1 : Fin 2) (1 : ℕ) +
        (Finsupp.single (0 : Fin 2) (m 0) + Finsupp.single (1 : Fin 2) (m 1 - 1))) 0
      simp
    · change m 1 = (Finsupp.single (1 : Fin 2) (1 : ℕ) +
        (Finsupp.single (0 : Fin 2) (m 0) + Finsupp.single (1 : Fin 2) (m 1 - 1))) 1
      simp
      omega
  rcases hX1_dvd with ⟨W, hW⟩
  rcases hP_irred.isUnit_or_isUnit hW with hu | hW_unit
  · have hpm := isUnit_mvPoly_int hu
    rcases hpm with h1 | hneg1
    · have h0 := congrArg MvPolynomial.totalDegree h1
      rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_one] at h0
      omega
    · have h0 := congrArg MvPolynomial.totalDegree hneg1
      rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_one] at h0
      omega
  · rcases isUnit_mvPoly_int hW_unit with h1 | hneg1
    · rw [h1, mul_one] at hW
      have hdegX : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℤ).degreeOf 0 = 0 := by
        rw [MvPolynomial.degreeOf_X]
        simp
      rw [hW, hdegX] at hdeg0
      omega
    · rw [hneg1, mul_neg, mul_one] at hW
      have hdegX : (-(MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℤ)).degreeOf 0 = 0 := by
        rw [MvPolynomial.degreeOf_neg, MvPolynomial.degreeOf_X]
        simp
      rw [hW, hdegX] at hdeg0
      omega

/-- Pillar H1: Linear independence measure for `1`, `pi`, and the half-lemniscate constant
`omega` (degree `D = 1` case of `H4`). -/
def H1 : Prop :=
  let ω : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)
  ∃ H₁ : ℝ, ∀ (H : ℝ) (a b c : ℤ),
    H₁ ≤ H →
    a ≠ 0 →
    b ≠ 0 →
    |(a : ℝ)| ≤ Real.exp H →
    |(b : ℝ)| ≤ Real.exp H →
    |(c : ℝ)| ≤ Real.exp H →
    Real.exp (-(9 * (10 : ℝ) ^ 9) * H) ≤
      |(a : ℝ) * Real.pi + (b : ℝ) * ω + (c : ℝ)|

/-- Pillar H2: Univariate transcendence measure for the ratio `pi / omega` (homogeneous
bivariate polynomials of degree `2 <= D <= 3 * 10^14`). -/
def H2 : Prop :=
  let ω : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)
  ∃ H₁ : ℝ, ∀ (D : ℕ) (H : ℝ) (p : Polynomial ℤ),
    2 ≤ D →
    D ≤ 3 * 10 ^ 14 →
    H₁ ≤ H →
    p ≠ 0 →
    p.natDegree ≤ D →
    (∀ k : ℕ, |((p.coeff k : ℤ) : ℝ)| ≤ Real.exp H) →
    Real.exp (-(9 * (10 : ℝ) ^ 9) * (D : ℝ) ^ 2 * H) ≤
      |Polynomial.aeval (Real.pi / ω) p|

/-- Pillar H3: Irreducible bivariate algebraic independence measure in lemniscatic
period-quasiperiod coordinates `(omega, pi / (4 * omega))` for polynomials of bidegree
at most `(D, D)` with `2 <= D <= 3 * 10^14` and both partial degrees positive. -/
def H3 : Prop :=
  let ω : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)
  let η : ℝ := Real.pi / (4 * ω)
  ∃ H₁ : ℝ, ∀ (D : ℕ) (H : ℝ) (Q : MvPolynomial (Fin 2) ℤ),
    2 ≤ D →
    D ≤ 3 * 10 ^ 14 →
    H₁ ≤ H →
    Irreducible Q →
    1 ≤ Q.degreeOf 0 →
    1 ≤ Q.degreeOf 1 →
    Q.degreeOf 0 ≤ D →
    Q.degreeOf 1 ≤ D →
    (∀ m : Fin 2 →₀ ℕ, |((Q.coeff m : ℤ) : ℝ)| ≤ Real.exp H) →
    Real.exp (-(89 * (10 : ℝ) ^ 8) * (D : ℝ) ^ 2 * H) ≤
      |MvPolynomial.aeval ![ω, η] Q|

theorem main : H1 → H2 → H3 →
    OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1.H4 := by
  intro h1 h2 h3
  set ω : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)
  set η : ℝ := Real.pi / (4 * ω)
  have hω_ge1 : (1 : ℝ) ≤ ω := omega_ge_one
  have hω_pos : (0 : ℝ) < ω := lt_of_lt_of_le zero_lt_one hω_ge1
  rcases h1 with ⟨H₁_lin, hH1⟩
  rcases h2 with ⟨H₁_hom, hH2⟩
  rcases h3 with ⟨H₁_bi, hH3⟩
  let H₁ : ℝ := max (max H₁_lin H₁_hom) (max H₁_bi ((10 : ℝ) ^ 18))
  refine ⟨H₁, ?_⟩
  intro D H P hD1 hDmax hHH1 hP_irred hdeg0 hdeg1 hP_deg hP_coeff
  have hH_lin : H₁_lin ≤ H := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hHH1
  have hH_hom : H₁_hom ≤ H := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hHH1
  have hH_bi : H₁_bi ≤ H := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hHH1
  have hH_big : (10 : ℝ) ^ 18 ≤ H := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hHH1
  have hP_ne : P ≠ 0 := hP_irred.ne_zero
  have hP_ne_supp : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP_ne
  by_cases hD_eq1 : D = 1
  · subst hD_eq1
    set m10 : Fin 2 →₀ ℕ := Finsupp.single (0 : Fin 2) 1
    set m01 : Fin 2 →₀ ℕ := Finsupp.single (1 : Fin 2) 1
    set a : ℤ := P.coeff m10
    set b : ℤ := P.coeff m01
    set c : ℤ := P.coeff 0
    have hsub : P.support ⊆ ({m10, m01, 0} : Finset (Fin 2 →₀ ℕ)) := by
      intro m hm
      have hle := le_trans (MvPolynomial.le_totalDegree hm) hP_deg
      rw [finsupp_fin2_sum] at hle
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have hcases : (m 0 = 1 ∧ m 1 = 0) ∨ (m 0 = 0 ∧ m 1 = 1) ∨ (m 0 = 0 ∧ m 1 = 0) := by omega
      rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
      · left; ext i; fin_cases i <;> simp [m10, h0, h1]
      · right; left; ext i; fin_cases i <;> simp [m01, h0, h1]
      · right; right; ext i; fin_cases i <;> simp [h0, h1]
    have ha_ne : a ≠ 0 := by
      obtain ⟨m, hm, hm0⟩ := exists_mem_support_degreeOf hP_ne 0
      have hle := le_trans (MvPolynomial.le_totalDegree hm) hP_deg
      rw [finsupp_fin2_sum] at hle
      have hmeq : m = m10 := by
        ext i
        fin_cases i <;> simp [m10] <;> omega
      rw [hmeq] at hm
      exact MvPolynomial.mem_support_iff.mp hm
    have hb_ne : b ≠ 0 := by
      obtain ⟨m, hm, hm1⟩ := exists_mem_support_degreeOf hP_ne 1
      have hle := le_trans (MvPolynomial.le_totalDegree hm) hP_deg
      rw [finsupp_fin2_sum] at hle
      have hmeq : m = m01 := by
        ext i
        fin_cases i <;> simp [m01] <;> omega
      rw [hmeq] at hm
      exact MvPolynomial.mem_support_iff.mp hm
    have heval :
        MvPolynomial.aeval ![Real.pi, ω] P = (a : ℝ) * Real.pi + (b : ℝ) * ω + (c : ℝ) := by
      rw [aeval_fin2_eq]
      have hsum_eq :
          ∑ m ∈ P.support, ((P.coeff m : ℤ) : ℝ) * (Real.pi ^ m 0 * ω ^ m 1) =
            ∑ m ∈ ({m10, m01, 0} : Finset (Fin 2 →₀ ℕ)),
              ((P.coeff m : ℤ) : ℝ) * (Real.pi ^ m 0 * ω ^ m 1) := by
        refine Finset.sum_subset hsub fun m _ hnot => ?_
        simp [MvPolynomial.notMem_support_iff.mp hnot]
      rw [hsum_eq]
      have hne1 : m10 ≠ m01 := by
        intro h
        have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
        simp [m10, m01] at this
      have hne2 : m10 ≠ 0 := by
        intro h
        have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
        simp [m10] at this
      have hne3 : m01 ≠ 0 := by
        intro h
        have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
        simp [m01] at this
      rw [Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_insert (by simp [hne3]),
        Finset.sum_singleton]
      simp [a, b, c, m10, m01]
      ring
    rw [heval]
    have hres := hH1 H a b c hH_lin ha_ne hb_ne (hP_coeff m10) (hP_coeff m01) (hP_coeff 0)
    have hD1_eq : -(9 * (10 : ℝ) ^ 9) * ((1 : ℕ) : ℝ) ^ 2 * H = -(9 * (10 : ℝ) ^ 9) * H := by
      norm_num
    rw [hD1_eq]
    exact hres
  · have hD2 : 2 ≤ D := by omega
    set d : ℕ := P.totalDegree with hd_def
    set r : ℕ := P.support.inf' hP_ne_supp (fun m => m 0 + m 1) with hr_def
    have hr_le : ∀ m ∈ P.support, r ≤ m 0 + m 1 := fun m hm =>
      Finset.inf'_le (fun s : Fin 2 →₀ ℕ => s 0 + s 1) hm
    have hm_le_d : ∀ m ∈ P.support, m 0 + m 1 ≤ d := by
      intro m hm
      have hle := MvPolynomial.le_totalDegree hm
      rwa [finsupp_fin2_sum] at hle
    obtain ⟨m_min, hm_min_mem, hm_min_eq⟩ :=
      Finset.exists_mem_eq_inf' hP_ne_supp (fun m : Fin 2 →₀ ℕ => m 0 + m 1)
    have hr_le_d : r ≤ d := by
      rw [hr_def, hm_min_eq]
      exact hm_le_d m_min hm_min_mem
    by_cases hhom : r = d
    · -- Homogeneous case: P(pi, omega) = omega^d * p(pi / omega)
      let p : Polynomial ℤ :=
        ∑ k ∈ Finset.range (d + 1),
          Polynomial.monomial k (P.coeff (Finsupp.single (0 : Fin 2) k + Finsupp.single (1 : Fin 2) (d - k)))
      have hp_coeff_eq :
          ∀ k : ℕ,
            p.coeff k =
              if k ≤ d then P.coeff (Finsupp.single (0 : Fin 2) k + Finsupp.single (1 : Fin 2) (d - k))
              else 0 := by
        intro k
        dsimp [p]
        rw [Polynomial.finsetSum_coeff]
        by_cases hk : k ≤ d
        · rw [if_pos hk, Finset.sum_eq_single k]
          · simp
          · intro j _ hjk
            simp [Polynomial.coeff_monomial, hjk]
          · intro hnot
            exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
        · rw [if_neg hk]
          refine Finset.sum_eq_zero fun j hj => ?_
          have hjlt := Finset.mem_range.mp hj
          simp [Polynomial.coeff_monomial, show j ≠ k by omega]
      have hp_ne : p ≠ 0 := by
        intro hp0
        have hm_sum : m_min 0 + m_min 1 = d := by
          have := hr_le m_min hm_min_mem
          have := hm_le_d m_min hm_min_mem
          omega
        have hk_le : m_min 0 ≤ d := by omega
        have hc : p.coeff (m_min 0) = 0 := by rw [hp0]; simp
        rw [hp_coeff_eq, if_pos hk_le] at hc
        have hmeq : Finsupp.single (0 : Fin 2) (m_min 0) + Finsupp.single (1 : Fin 2) (d - m_min 0) = m_min := by
          ext i
          fin_cases i <;> simp <;> omega
        rw [hmeq] at hc
        exact MvPolynomial.mem_support_iff.mp hm_min_mem hc
      have hp_deg : p.natDegree ≤ D := by
        refine le_trans ?_ hP_deg
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro k hk
        rw [hp_coeff_eq, if_neg (by omega)]
      have hp_bound : ∀ k : ℕ, |((p.coeff k : ℤ) : ℝ)| ≤ Real.exp H := by
        intro k
        rw [hp_coeff_eq]
        split_ifs
        · exact hP_coeff _
        · simp [(Real.exp_pos H).le]
      have hp_eval :
          MvPolynomial.aeval ![Real.pi, ω] P = ω ^ d * Polynomial.aeval (Real.pi / ω) p := by
        rw [aeval_fin2_eq]
        dsimp [p]
        rw [map_sum, Finset.mul_sum]
        let S : Finset (Fin 2 →₀ ℕ) :=
          (Finset.range (d + 1)).image
            (fun k => Finsupp.single (0 : Fin 2) k + Finsupp.single (1 : Fin 2) (d - k))
        have hsub : P.support ⊆ S := by
          intro m hm
          have hsum : m 0 + m 1 = d := by
            have h1 := hr_le m hm
            have h2 := hm_le_d m hm
            omega
          rw [Finset.mem_image]
          refine ⟨m 0, Finset.mem_range.mpr (by omega), ?_⟩
          ext i
          fin_cases i <;> simp <;> omega
        have hsum_eq :
            ∑ m ∈ P.support, ((P.coeff m : ℤ) : ℝ) * (Real.pi ^ m 0 * ω ^ m 1) =
              ∑ m ∈ S, ((P.coeff m : ℤ) : ℝ) * (Real.pi ^ m 0 * ω ^ m 1) := by
          refine Finset.sum_subset hsub fun m _ hnot => ?_
          simp [MvPolynomial.notMem_support_iff.mp hnot]
        rw [hsum_eq]
        dsimp [S]
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun k hk => ?_
          have hk_le : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [Polynomial.aeval_monomial]
          simp only [eq_intCast, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
            Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add]
          have hpow : ω ^ d * (Real.pi / ω) ^ k = Real.pi ^ k * ω ^ (d - k) := by
            rw [div_pow, ← mul_div_assoc, mul_comm (ω ^ d), mul_div_assoc]
            have hdiv : ω ^ d / ω ^ k = ω ^ (d - k) := by
              have hadd : d = (d - k) + k := by omega
              conv_lhs => rw [hadd, pow_add]
              field_simp [hω_pos.ne']
            rw [hdiv]
          calc ((P.coeff (Finsupp.single (0 : Fin 2) k + Finsupp.single (1 : Fin 2) (d - k)) : ℤ) : ℝ) *
                  (Real.pi ^ k * ω ^ (d - k))
              = ((P.coeff (Finsupp.single (0 : Fin 2) k + Finsupp.single (1 : Fin 2) (d - k)) : ℤ) : ℝ) *
                  (ω ^ d * (Real.pi / ω) ^ k) := by rw [hpow]
            _ = ω ^ d * (((P.coeff (Finsupp.single (0 : Fin 2) k + Finsupp.single (1 : Fin 2) (d - k)) : ℤ) : ℝ) *
                  (Real.pi / ω) ^ k) := by ring
        · intro a _ b _ hab
          have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hab
          simpa using this
      have hres := hH2 D H p hD2 hDmax hH_hom hp_ne hp_deg hp_bound
      have hωd_ge1 : (1 : ℝ) ≤ ω ^ d := one_le_pow₀ hω_ge1
      rw [hp_eval, abs_mul, abs_of_pos (pow_pos hω_pos d)]
      calc Real.exp (-(9 * (10 : ℝ) ^ 9) * (D : ℝ) ^ 2 * H)
          ≤ |Polynomial.aeval (Real.pi / ω) p| := hres
        _ = 1 * |Polynomial.aeval (Real.pi / ω) p| := (one_mul _).symm
        _ ≤ ω ^ d * |Polynomial.aeval (Real.pi / ω) p| :=
            mul_le_mul_of_nonneg_right hωd_ge1 (abs_nonneg _)
    · -- Non-homogeneous case: r < d
      have hr_lt_d : r < d := lt_of_le_of_ne hr_le_d hhom
      let φ : (Fin 2 →₀ ℕ) → (Fin 2 →₀ ℕ) := fun m =>
        Finsupp.single (0 : Fin 2) (m 0 + m 1 - r) + Finsupp.single (1 : Fin 2) (m 0)
      have hφ_inj : ∀ m₁ ∈ P.support, ∀ m₂ ∈ P.support, φ m₁ = φ m₂ → m₁ = m₂ := by
        intro m₁ hm₁ m₂ hm₂ heq
        have hr1 := hr_le m₁ hm₁
        have hr2 := hr_le m₂ hm₂
        have heq0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
        have heq1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
        simp only [φ, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add] at heq0 heq1
        ext i
        fin_cases i
        · change m₁ 0 = m₂ 0; exact heq1
        · change m₁ 1 = m₂ 1; omega
      let Q₀ : MvPolynomial (Fin 2) ℤ :=
        ∑ m ∈ P.support, MvPolynomial.monomial (φ m) (4 ^ (m 0) * P.coeff m)
      have hQ₀_coeff_φ : ∀ m ∈ P.support, Q₀.coeff (φ m) = 4 ^ (m 0) * P.coeff m := by
        intro m hm
        dsimp [Q₀]
        rw [MvPolynomial.coeff_sum, Finset.sum_eq_single m]
        · simp
        · intro m' hm' hne
          rw [MvPolynomial.coeff_monomial, if_neg]
          intro heq
          exact hne (hφ_inj m' hm' m hm heq)
        · intro hnot
          exact False.elim (hnot hm)
      have hQ₀_supp : Q₀.support = P.support.image φ := by
        ext n
        rw [MvPolynomial.mem_support_iff, Finset.mem_image]
        constructor
        · intro hne
          dsimp [Q₀] at hne
          rw [MvPolynomial.coeff_sum] at hne
          obtain ⟨m, hm, hmne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
          rw [MvPolynomial.coeff_monomial] at hmne
          split_ifs at hmne with heq
          · exact ⟨m, hm, heq⟩
          · exact False.elim (hmne rfl)
        · rintro ⟨m, hm, rfl⟩
          rw [hQ₀_coeff_φ m hm]
          exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (MvPolynomial.mem_support_iff.mp hm)
      have hQ₀_ne : Q₀ ≠ 0 := by
        intro h0
        have hmem : φ m_min ∈ Q₀.support := hQ₀_supp ▸ Finset.mem_image_of_mem φ hm_min_mem
        rw [h0, MvPolynomial.support_zero] at hmem
        exact Finset.notMem_empty _ hmem
      set g : ℕ := Q₀.support.gcd (fun n => (Q₀.coeff n).natAbs) with hg_def
      have hg_pos : 0 < g := by
        refine Nat.pos_of_ne_zero ?_
        intro hg0
        have h0 := (Finset.gcd_eq_zero_iff.mp hg0) (φ m_min)
          (hQ₀_supp ▸ Finset.mem_image_of_mem φ hm_min_mem)
        have hne := MvPolynomial.mem_support_iff.mp
          (hQ₀_supp ▸ Finset.mem_image_of_mem φ hm_min_mem)
        exact hne (Int.natAbs_eq_zero.mp h0)
      have hg_ge1 : 1 ≤ g := hg_pos
      have hg_dvd_coeff : ∀ n : Fin 2 →₀ ℕ, (g : ℤ) ∣ Q₀.coeff n := by
        intro n
        by_cases hn : n ∈ Q₀.support
        · have hdvd : g ∣ (Q₀.coeff n).natAbs :=
            Finset.gcd_dvd hn
          exact Int.ofNat_dvd_left.mpr hdvd
        · rw [MvPolynomial.notMem_support_iff.mp hn]
          exact dvd_zero _
      let Q : MvPolynomial (Fin 2) ℤ :=
        ∑ n ∈ Q₀.support, MvPolynomial.monomial n (Q₀.coeff n / (g : ℤ))
      have hQ_coeff : ∀ n : Fin 2 →₀ ℕ, Q.coeff n = Q₀.coeff n / (g : ℤ) := by
        intro n
        dsimp [Q]
        rw [MvPolynomial.coeff_sum]
        by_cases hn : n ∈ Q₀.support
        · rw [Finset.sum_eq_single n]
          · simp
          · intro n' _ hne
            simp [MvPolynomial.coeff_monomial, hne]
          · intro hnot
            exact False.elim (hnot hn)
        · have h0 : Q₀.coeff n = 0 := MvPolynomial.notMem_support_iff.mp hn
          rw [h0, Int.zero_ediv]
          refine Finset.sum_eq_zero fun n' hn' => ?_
          have hne : n' ≠ n := fun h => hn (h ▸ hn')
          simp [MvPolynomial.coeff_monomial, hne]
      have hQ₀_eq_C_mul_Q : Q₀ = MvPolynomial.C (g : ℤ) * Q := by
        ext n
        rw [MvPolynomial.coeff_C_mul, hQ_coeff n]
        exact (Int.mul_ediv_cancel' (hg_dvd_coeff n)).symm
      have hQ_supp : Q.support = Q₀.support := by
        ext n
        rw [MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff, hQ_coeff n]
        constructor
        · intro hne h0
          rw [h0, Int.zero_ediv] at hne
          exact hne rfl
        · intro hne hdiv0
          have heq := Int.mul_ediv_cancel' (hg_dvd_coeff n)
          rw [hdiv0, mul_zero] at heq
          exact hne heq.symm
      have hQ_prim : Q.support.gcd (fun n => (Q.coeff n).natAbs) = 1 := by
        set gQ : ℕ := Q.support.gcd (fun n => (Q.coeff n).natAbs)
        have hmul_dvd : g * gQ ∣ g := by
          rw [hg_def]
          refine Finset.dvd_gcd fun n hn => ?_
          have hnQ : n ∈ Q.support := hQ_supp ▸ hn
          have h1 : gQ ∣ (Q.coeff n).natAbs := Finset.gcd_dvd hnQ
          have h2 : (Q₀.coeff n).natAbs = g * (Q.coeff n).natAbs := by
            have := congrArg (fun p : MvPolynomial (Fin 2) ℤ => (p.coeff n).natAbs) hQ₀_eq_C_mul_Q
            rw [MvPolynomial.coeff_C_mul, Int.natAbs_mul, Int.natAbs_natCast] at this
            exact this
          rw [h2]
          exact Nat.mul_dvd_mul_left g h1
        have hle : g * gQ ≤ g := Nat.le_of_dvd hg_pos hmul_dvd
        have hgQ_pos : 0 < gQ := by
          refine Nat.pos_of_ne_zero ?_
          intro h0
          have := (Finset.gcd_eq_zero_iff.mp h0) (φ m_min)
            (hQ_supp ▸ hQ₀_supp ▸ Finset.mem_image_of_mem φ hm_min_mem)
          have hne := MvPolynomial.mem_support_iff.mp
            (hQ_supp ▸ hQ₀_supp ▸ Finset.mem_image_of_mem φ hm_min_mem)
          exact hne (Int.natAbs_eq_zero.mp this)
        have : gQ ≤ 1 := by nlinarith
        omega
      have hQ_ne : Q ≠ 0 := by
        intro h0
        apply hQ₀_ne
        rw [hQ₀_eq_C_mul_Q, h0, mul_zero]
      -- Degrees of Q
      have hQ_deg0_le : Q.degreeOf 0 ≤ D := by
        rw [MvPolynomial.degreeOf_eq_sup, hQ_supp, hQ₀_supp]
        refine Finset.sup_le fun n hn => ?_
        rcases Finset.mem_image.mp hn with ⟨m, hm, rfl⟩
        have hmd := hm_le_d m hm
        have hval : φ m 0 = m 0 + m 1 - r := by simp [φ]
        omega
      have hQ_deg1_le : Q.degreeOf 1 ≤ D := by
        rw [MvPolynomial.degreeOf_eq_sup, hQ_supp, hQ₀_supp]
        refine Finset.sup_le fun n hn => ?_
        rcases Finset.mem_image.mp hn with ⟨m, hm, rfl⟩
        have hmd := hm_le_d m hm
        have hval : φ m 1 = m 0 := by simp [φ]
        omega
      have hQ_deg0_ge1 : 1 ≤ Q.degreeOf 0 := by
        obtain ⟨m_max, hm_max_mem, hm_max_eq⟩ :=
          Finset.exists_mem_eq_sup P.support hP_ne_supp (fun m : Fin 2 →₀ ℕ => m 0 + m 1)
        have hm_max_sum : m_max 0 + m_max 1 = d := by
          have htot : d = P.support.sup (fun m : Fin 2 →₀ ℕ => m 0 + m 1) := by
            rw [hd_def, MvPolynomial.totalDegree]
            refine Finset.sup_congr rfl fun m _ => finsupp_fin2_sum m
          rw [htot]
          simpa [Finset.sup'_eq_sup] using hm_max_eq.symm
        have hmem : φ m_max ∈ Q.support := hQ_supp ▸ hQ₀_supp ▸ Finset.mem_image_of_mem φ hm_max_mem
        have hle := degreeOf_le_of_mem_support hmem 0
        have hval : φ m_max 0 = m_max 0 + m_max 1 - r := by
          simp [φ]
        omega
      have hQ_deg1_eq : Q.degreeOf 1 = P.degreeOf 0 := by
        rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup, hQ_supp, hQ₀_supp,
          Finset.sup_image]
        refine Finset.sup_congr rfl fun m _ => ?_
        simp [φ]
      have hQ_deg1_ge1 : 1 ≤ Q.degreeOf 1 := hQ_deg1_eq ▸ hdeg0
      have hQ₀_deg1_eq : Q₀.degreeOf 1 = P.degreeOf 0 := by
        rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup, hQ₀_supp, Finset.sup_image]
        refine Finset.sup_congr rfl fun m _ => ?_
        simp [φ]
      -- Minimum U-degree in Q is 0
      have hQ_has_u0 : ∃ n ∈ Q.support, n 0 = 0 := by
        refine ⟨φ m_min, hQ_supp ▸ hQ₀_supp ▸ Finset.mem_image_of_mem φ hm_min_mem, ?_⟩
        have hval : φ m_min 0 = m_min 0 + m_min 1 - r := by simp [φ]
        omega
      -- Coefficient bound for Q
      have hQ_coeff_bound : ∀ n : Fin 2 →₀ ℕ, |((Q.coeff n : ℤ) : ℝ)| ≤ Real.exp (H + 2 * (D : ℝ)) := by
        intro n
        by_cases hn : n ∈ Q.support
        · have hn0 : n ∈ Q₀.support := hQ_supp ▸ hn
          rcases Finset.mem_image.mp (hQ₀_supp ▸ hn0) with ⟨m, hm, rfl⟩
          have hm0_le : m 0 ≤ D := by
            have := hm_le_d m hm
            omega
          have hdiv_le : |((Q.coeff (φ m) : ℤ) : ℝ)| ≤ |((Q₀.coeff (φ m) : ℤ) : ℝ)| := by
            have h1 : (Q.coeff (φ m)).natAbs ≤ (Q₀.coeff (φ m)).natAbs := by
              have heq := congrArg (fun p : MvPolynomial (Fin 2) ℤ => (p.coeff (φ m)).natAbs) hQ₀_eq_C_mul_Q
              rw [MvPolynomial.coeff_C_mul, Int.natAbs_mul, Int.natAbs_natCast] at heq
              rw [heq]
              exact Nat.le_mul_of_pos_left _ hg_pos
            have hc1 : ((Q.coeff (φ m)).natAbs : ℝ) = |((Q.coeff (φ m) : ℤ) : ℝ)| := by
              rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
            have hc2 : ((Q₀.coeff (φ m)).natAbs : ℝ) = |((Q₀.coeff (φ m) : ℤ) : ℝ)| := by
              rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
            rw [← hc1, ← hc2]
            exact_mod_cast h1
          have hQ₀_le : |((Q₀.coeff (φ m) : ℤ) : ℝ)| ≤ (4 : ℝ) ^ D * Real.exp H := by
            rw [hQ₀_coeff_φ m hm]
            push_cast
            rw [abs_mul, abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 4) (m 0))]
            have h4le : (4 : ℝ) ^ (m 0) ≤ (4 : ℝ) ^ D := pow_le_pow_right₀ (by norm_num) hm0_le
            exact mul_le_mul h4le (hP_coeff m) (abs_nonneg _) (by positivity)
          have h4_le_exp : (4 : ℝ) ^ D ≤ Real.exp (2 * (D : ℝ)) := by
            have h4e : (4 : ℝ) ≤ Real.exp 2 := by
              have h1 : (2 : ℝ) < Real.exp 1 := by
                have := Real.exp_one_gt_d9
                linarith
              have hsq : (4 : ℝ) ≤ Real.exp 1 * Real.exp 1 := by nlinarith
              rwa [← Real.exp_add, show (1 : ℝ) + 1 = 2 by norm_num] at hsq
            calc (4 : ℝ) ^ D ≤ (Real.exp 2) ^ D := pow_le_pow_left₀ (by norm_num) h4e D
              _ = Real.exp ((D : ℝ) * 2) := (Real.exp_nat_mul 2 D).symm
              _ = Real.exp (2 * (D : ℝ)) := by ring_nf
          calc |((Q.coeff (φ m) : ℤ) : ℝ)|
              ≤ |((Q₀.coeff (φ m) : ℤ) : ℝ)| := hdiv_le
            _ ≤ (4 : ℝ) ^ D * Real.exp H := hQ₀_le
            _ ≤ Real.exp (2 * (D : ℝ)) * Real.exp H :=
                mul_le_mul_of_nonneg_right h4_le_exp (Real.exp_pos H).le
            _ = Real.exp (H + 2 * (D : ℝ)) := by rw [← Real.exp_add]; ring_nf
        · rw [MvPolynomial.notMem_support_iff.mp hn]
          simp [(Real.exp_pos _).le]
      -- Evaluation identity: aeval ![pi, omega] P = omega^r * g * aeval ![omega, eta] Q
      have hQ₀_eval :
          MvPolynomial.aeval ![Real.pi, ω] P = ω ^ r * MvPolynomial.aeval ![ω, η] Q₀ := by
        rw [aeval_fin2_eq, aeval_fin2_eq, hQ₀_supp, Finset.sum_image (fun a ha b hb h => hφ_inj a ha b hb h),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [hQ₀_coeff_φ m hm]
        push_cast
        simp only [φ, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add]
        have hrm := hr_le m hm
        have hpow_eq :
            ω ^ r * ((4 : ℝ) ^ m 0 * (ω ^ (m 0 + m 1 - r) * η ^ m 0)) =
              Real.pi ^ m 0 * ω ^ m 1 := by
          dsimp [η]
          rw [div_pow, mul_pow]
          have hadd : r + (m 0 + m 1 - r) = m 0 + m 1 := by omega
          have hω_pow : ω ^ r * ω ^ (m 0 + m 1 - r) = ω ^ m 0 * ω ^ m 1 := by
            rw [← pow_add, hadd, pow_add]
          have h4ne : ((4 : ℝ) ^ m 0) ≠ 0 := pow_ne_zero _ (by norm_num)
          have hωne : ω ^ m 0 ≠ 0 := pow_ne_zero _ hω_pos.ne'
          calc ω ^ r * ((4 : ℝ) ^ m 0 * (ω ^ (m 0 + m 1 - r) * (Real.pi ^ m 0 / ((4 : ℝ) ^ m 0 * ω ^ m 0))))
              = ((ω ^ r * ω ^ (m 0 + m 1 - r)) * (4 : ℝ) ^ m 0 * Real.pi ^ m 0) /
                  ((4 : ℝ) ^ m 0 * ω ^ m 0) := by ring
            _ = ((ω ^ m 0 * ω ^ m 1) * (4 : ℝ) ^ m 0 * Real.pi ^ m 0) /
                  ((4 : ℝ) ^ m 0 * ω ^ m 0) := by rw [hω_pow]
            _ = Real.pi ^ m 0 * ω ^ m 1 := by field_simp [h4ne, hωne]
        calc ((P.coeff m : ℤ) : ℝ) * (Real.pi ^ m 0 * ω ^ m 1)
            = ((P.coeff m : ℤ) : ℝ) * (ω ^ r * ((4 : ℝ) ^ m 0 * (ω ^ (m 0 + m 1 - r) * η ^ m 0))) := by
                rw [hpow_eq]
          _ = ω ^ r * ((4 : ℝ) ^ m 0 * ((P.coeff m : ℤ) : ℝ) * (ω ^ (m 0 + m 1 - r) * η ^ m 0)) := by
                ring
      -- Proof that Q is irreducible
      have hQ_irred : Irreducible Q := by
        constructor
        · intro hu
          rcases isUnit_mvPoly_int hu with h1 | hneg1
          · have : Q.degreeOf 0 = 0 := by rw [h1, MvPolynomial.degreeOf_one]
            omega
          · have : Q.degreeOf 0 = 0 := by rw [hneg1, MvPolynomial.degreeOf_neg, MvPolynomial.degreeOf_one]
            omega
        · intro A B hAB
          have hA_ne : A ≠ 0 := by
            intro h0; rw [h0, zero_mul] at hAB; exact hQ_ne hAB
          have hB_ne : B ≠ 0 := by
            intro h0; rw [h0, mul_zero] at hAB; exact hQ_ne hAB
          set k : ℕ := P.degreeOf 0
          have hr_le_k : r ≤ k := by
            obtain ⟨my, hmy_mem, hmy1⟩ := exists_y_deg_zero_of_irred hP_irred hdeg0
            have h1 := hr_le my hmy_mem
            have h2 := degreeOf_le_of_mem_support hmy_mem 0
            omega
          set kA : ℕ := A.degreeOf 1
          set kB : ℕ := B.degreeOf 1
          have hk_eq : kA + kB = k := by
            have hsum_deg : (A * B).degreeOf 1 = A.degreeOf 1 + B.degreeOf 1 := by
              -- Use lexMax on swapped variables or directly via degreeOf_mul
              have hle1 : (A * B).degreeOf 1 ≤ A.degreeOf 1 + B.degreeOf 1 :=
                MvPolynomial.degreeOf_mul_le 1 A B
              -- Prove reverse inequality via lex order with coordinate 1 first
              let key1 : (Fin 2 →₀ ℕ) → ℕ ×ₗ ℕ := fun m => toLex (m 1, m 0)
              have hkey1_inj : Function.Injective key1 := by
                intro x y hxy
                have h1 : x 1 = y 1 := congrArg (fun p : ℕ ×ₗ ℕ => (ofLex p).1) hxy
                have h0 : x 0 = y 0 := congrArg (fun p : ℕ ×ₗ ℕ => (ofLex p).2) hxy
                ext i; fin_cases i <;> assumption
              have hkey1_add : ∀ {x₁ x₂ y₁ y₂ : Fin 2 →₀ ℕ},
                  key1 x₁ < key1 x₂ → key1 y₁ ≤ key1 y₂ → key1 (x₁ + y₁) < key1 (x₂ + y₂) := by
                intro x₁ x₂ y₁ y₂ hx hy
                rcases Prod.Lex.lt_iff.mp hx with h1 | ⟨h1, h0⟩
                · simp only [key1, ofLex_toLex] at h1
                  rcases Prod.Lex.le_iff.mp hy with hy1 | ⟨hy1, _⟩
                  · simp only [key1, ofLex_toLex] at hy1
                    exact Prod.Lex.lt_iff.mpr (Or.inl (by simp [key1]; omega))
                  · simp only [key1, ofLex_toLex] at hy1
                    exact Prod.Lex.lt_iff.mpr (Or.inl (by simp [key1]; omega))
                · simp only [key1, ofLex_toLex] at h1 h0
                  rcases Prod.Lex.le_iff.mp hy with hy1 | ⟨hy1, hy0⟩
                  · simp only [key1, ofLex_toLex] at hy1
                    exact Prod.Lex.lt_iff.mpr (Or.inl (by simp [key1]; omega))
                  · simp only [key1, ofLex_toLex] at hy1 hy0
                    exact Prod.Lex.lt_iff.mpr (Or.inr ⟨by simp [key1]; omega, by simp [key1]; omega⟩)
              obtain ⟨mA, hmA_mem, hmA⟩ :=
                Finset.exists_max_image A.support key1 (MvPolynomial.support_nonempty.mpr hA_ne)
              obtain ⟨mB, hmB_mem, hmB⟩ :=
                Finset.exists_max_image B.support key1 (MvPolynomial.support_nonempty.mpr hB_ne)
              have hmA1 : mA 1 = A.degreeOf 1 := by
                obtain ⟨m', hm', hm'1⟩ := exists_mem_support_degreeOf hA_ne 1
                have hle_max := hmA m' hm'
                have hle_deg := degreeOf_le_of_mem_support hmA_mem 1
                rcases Prod.Lex.le_iff.mp hle_max with hlt | ⟨heq, _⟩
                · simp only [key1, ofLex_toLex] at hlt; omega
                · simp only [key1, ofLex_toLex] at heq; omega
              have hmB1 : mB 1 = B.degreeOf 1 := by
                obtain ⟨m', hm', hm'1⟩ := exists_mem_support_degreeOf hB_ne 1
                have hle_max := hmB m' hm'
                have hle_deg := degreeOf_le_of_mem_support hmB_mem 1
                rcases Prod.Lex.le_iff.mp hle_max with hlt | ⟨heq, _⟩
                · simp only [key1, ofLex_toLex] at hlt; omega
                · simp only [key1, ofLex_toLex] at heq; omega
              have hcoeff_ne : (A * B).coeff (mA + mB) ≠ 0 := by
                have heq_mul : (A * B).coeff (mA + mB) = A.coeff mA * B.coeff mB := by
                  rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (mA, mB)]
                  · intro x hx hne
                    by_cases h1 : x.1 ∈ A.support
                    · by_cases h2 : x.2 ∈ B.support
                      · exfalso
                        have hsum : x.1 + x.2 = mA + mB := by simpa using hx
                        by_cases heq1 : x.1 = mA
                        · have heq2 : x.2 = mB := add_left_cancel (by rwa [heq1] at hsum)
                          exact hne (Prod.ext heq1 heq2)
                        · have hlt1 : key1 x.1 < key1 mA :=
                            lt_of_le_of_ne (hmA x.1 h1) (fun h => heq1 (hkey1_inj h))
                          have hlt := hkey1_add hlt1 (hmB x.2 h2)
                          rw [hsum] at hlt
                          exact lt_irrefl _ hlt
                      · rw [MvPolynomial.notMem_support_iff.mp h2, mul_zero]
                    · rw [MvPolynomial.notMem_support_iff.mp h1, zero_mul]
                  · intro hnot
                    exact False.elim (hnot (by simp))
                rw [heq_mul]
                exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hmA_mem)
                  (MvPolynomial.mem_support_iff.mp hmB_mem)
              have hge := degreeOf_le_of_mem_support (MvPolynomial.mem_support_iff.mpr hcoeff_ne) 1
              simp only [Finsupp.coe_add, Pi.add_apply, hmA1, hmB1] at hge
              omega
            rw [← hQ_deg1_eq, hAB, hsum_deg]
          have hback_Q₀ :
              back k Q₀ = MvPolynomial.C ((4 : ℤ) ^ k) * (MvPolynomial.X (1 : Fin 2)) ^ (k - r) * P := by
            dsimp [Q₀]
            rw [back_sum]
            conv_rhs => rw [P.as_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m hm => ?_
            have hm0_le : m 0 ≤ k := degreeOf_le_of_mem_support hm 0
            have hrm := hr_le m hm
            rw [back_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
              MvPolynomial.monomial_mul]
            simp only [φ, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
              Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add]
            refine congrArg₂ (fun a b => MvPolynomial.monomial a b) ?_ ?_
            · ext i
              fin_cases i
              · change (Finsupp.single (0 : Fin 2) (m 0) +
                  Finsupp.single (1 : Fin 2) (m 0 + m 1 - r + k - m 0)) 0 =
                  (Finsupp.single (1 : Fin 2) (k - r) + m) 0
                simp
              · change (Finsupp.single (0 : Fin 2) (m 0) +
                  Finsupp.single (1 : Fin 2) (m 0 + m 1 - r + k - m 0)) 1 =
                  (Finsupp.single (1 : Fin 2) (k - r) + m) 1
                simp
                omega
            · rw [← mul_assoc, ← pow_add, show (k - m 0) + m 0 = k by omega]
          have hback_prod :
              MvPolynomial.C (g : ℤ) * (back kA A * back kB B) =
                MvPolynomial.C ((4 : ℤ) ^ k) * (MvPolynomial.X (1 : Fin 2)) ^ (k - r) * P := by
            rw [← back_mul le_rfl le_rfl, hk_eq, ← hAB, ← back_C_mul, ← hQ₀_eq_C_mul_Q, hback_Q₀]
          have hP_prime : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hP_irred
          have hP_dvd_prod : P ∣ MvPolynomial.C (g : ℤ) * (back kA A * back kB B) :=
            ⟨MvPolynomial.C ((4 : ℤ) ^ k) * (MvPolynomial.X (1 : Fin 2)) ^ (k - r), by
              rw [hback_prod]; ring⟩
          have hP_not_dvd_g : ¬ (P ∣ MvPolynomial.C (g : ℤ)) := by
            rintro ⟨W, hW⟩
            have hCg_ne : (MvPolynomial.C (g : ℤ) : MvPolynomial (Fin 2) ℤ) ≠ 0 :=
              MvPolynomial.C_ne_zero.mpr (by exact_mod_cast hg_pos.ne')
            have hW_ne : W ≠ 0 := by
              intro h0; rw [h0, mul_zero] at hW; exact hCg_ne hW
            have htot := MvPolynomial.totalDegree_mul_of_isDomain hP_ne hW_ne
            rw [← hW, MvPolynomial.totalDegree_C] at htot
            have hP_deg_pos : 1 ≤ P.totalDegree := by
              obtain ⟨m, hm, hm0⟩ := exists_mem_support_degreeOf hP_ne 0
              have hle := MvPolynomial.le_totalDegree hm
              rw [finsupp_fin2_sum] at hle
              omega
            omega
          have hP_dvd_AB : P ∣ back kA A * back kB B :=
            (hP_prime.dvd_or_dvd hP_dvd_prod).resolve_left hP_not_dvd_g
          -- Helper: if back kX X divides C(4^k) * X_1^(k-r) and Q = X * Y (or Y * X), then IsUnit X
          have hunit_of_dvd :
              ∀ (X Y : MvPolynomial (Fin 2) ℤ) (kX : ℕ),
                X.degreeOf 1 ≤ kX → Q = X * Y →
                (back kX X ∣ MvPolynomial.C ((4 : ℤ) ^ k) * (MvPolynomial.X (1 : Fin 2)) ^ (k - r)) →
                IsUnit X := by
            intro X Y kX hkX hQXY ⟨W, hW⟩
            have h4k_ne : ((4 : ℤ) ^ k) ≠ 0 := pow_ne_zero _ (by norm_num)
            obtain ⟨m₀, hm₀0, hsuppX⟩ := eq_monomial_of_dvd_C_mul_X1_pow h4k_ne hW.symm
            have hX_ne : X ≠ 0 := by intro h0; rw [h0, zero_mul] at hQXY; exact hQ_ne hQXY
            have hY_ne : Y ≠ 0 := by intro h0; rw [h0, mul_zero] at hQXY; exact hQ_ne hQXY
            obtain ⟨n₀, hn₀⟩ := MvPolynomial.support_nonempty.mpr hX_ne
            have hX_supp_sub : ∀ n ∈ X.support, n = n₀ := by
              intro n hn
              have hmem1 := back_support_card_eq hkX n hn
              have hmem2 := back_support_card_eq hkX n₀ hn₀
              rw [hsuppX, Finset.mem_singleton] at hmem1 hmem2
              have h1 := le_trans (degreeOf_le_of_mem_support hn 1) hkX
              have h2 := le_trans (degreeOf_le_of_mem_support hn₀ 1) hkX
              have heq := hmem1.trans hmem2.symm
              have heq0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
              have heq1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
              simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
                Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
                Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add] at heq0 heq1
              ext i
              fin_cases i
              · change n 0 = n₀ 0; omega
              · change n 1 = n₀ 1; exact heq0
            have hn₀1 : n₀ 1 = 0 := by
              have hmem := back_support_card_eq hkX n₀ hn₀
              rw [hsuppX, Finset.mem_singleton] at hmem
              have heq0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hmem
              simp at heq0
              omega
            have hX_eq_mon : X = MvPolynomial.monomial n₀ (X.coeff n₀) := by
              ext n
              by_cases hnn : n = n₀
              · subst hnn; simp
              · rw [MvPolynomial.coeff_monomial, if_neg (Ne.symm hnn)]
                by_contra hne
                exact hnn (hX_supp_sub n (MvPolynomial.mem_support_iff.mpr hne))
            have hn₀0 : n₀ 0 = 0 := by
              obtain ⟨nq, hnq_mem, hnq0⟩ := hQ_has_u0
              rw [hQXY, hX_eq_mon] at hnq_mem
              have hc := MvPolynomial.mem_support_iff.mp hnq_mem
              rw [MvPolynomial.coeff_mul] at hc
              obtain ⟨x, hx, hxne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
              have hx1 : x.1 = n₀ := by
                by_contra hne
                rw [MvPolynomial.coeff_monomial, if_neg (Ne.symm hne), zero_mul] at hxne
                exact hxne rfl
              have hsum : x.1 + x.2 = nq := by simpa using hx
              have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hsum
              simp [hx1, hnq0] at h0
              omega
            have hn₀_zero : n₀ = 0 := by
              ext i; fin_cases i <;> simp [hn₀0, hn₀1]
            rw [hn₀_zero, MvPolynomial.monomial_zero'] at hX_eq_mon
            have hcX_dvd : (X.coeff 0).natAbs ∣ 1 := by
              rw [← hQ_prim]
              refine Finset.dvd_gcd fun n _ => ?_
              have hc : Q.coeff n = X.coeff 0 * Y.coeff n := by
                conv_lhs => rw [hQXY, hX_eq_mon]
                rw [MvPolynomial.coeff_C_mul]
              rw [hc, Int.natAbs_mul]
              exact dvd_mul_right _ _
            have hcX_abs : (X.coeff 0).natAbs = 1 := Nat.dvd_one.mp hcX_dvd
            have hunit_c : IsUnit (X.coeff 0) := Int.isUnit_iff_natAbs_eq.mpr hcX_abs
            rw [hX_eq_mon]
            exact hunit_c.map MvPolynomial.C
          rcases hP_prime.dvd_or_dvd hP_dvd_AB with ⟨W, hW⟩ | ⟨W, hW⟩
          · right
            refine hunit_of_dvd B A kB le_rfl (by rw [hAB, mul_comm]) ?_
            refine ⟨MvPolynomial.C (g : ℤ) * W, ?_⟩
            apply mul_left_cancel₀ hP_ne
            calc P * (MvPolynomial.C ((4 : ℤ) ^ k) * (MvPolynomial.X (1 : Fin 2)) ^ (k - r))
                = MvPolynomial.C ((4 : ℤ) ^ k) * (MvPolynomial.X (1 : Fin 2)) ^ (k - r) * P := by ring
              _ = MvPolynomial.C (g : ℤ) * (back kA A * back kB B) := hback_prod.symm
              _ = MvPolynomial.C (g : ℤ) * ((P * W) * back kB B) := by rw [hW]
              _ = P * (back kB B * (MvPolynomial.C (g : ℤ) * W)) := by ring
          · left
            refine hunit_of_dvd A B kA le_rfl hAB ?_
            refine ⟨MvPolynomial.C (g : ℤ) * W, ?_⟩
            apply mul_left_cancel₀ hP_ne
            calc P * (MvPolynomial.C ((4 : ℤ) ^ k) * (MvPolynomial.X (1 : Fin 2)) ^ (k - r))
                = MvPolynomial.C ((4 : ℤ) ^ k) * (MvPolynomial.X (1 : Fin 2)) ^ (k - r) * P := by ring
              _ = MvPolynomial.C (g : ℤ) * (back kA A * back kB B) := hback_prod.symm
              _ = MvPolynomial.C (g : ℤ) * (back kA A * (P * W)) := by rw [hW]
              _ = P * (back kA A * (MvPolynomial.C (g : ℤ) * W)) := by ring
      -- Apply H3 to Q at height H' = H + 2 * D
      set H' : ℝ := H + 2 * (D : ℝ)
      have hH'_ge : H₁_bi ≤ H' := by
        dsimp [H']
        linarith [Nat.cast_nonneg (α := ℝ) D]
      have hQ_res := hH3 D H' Q hD2 hDmax hH'_ge hQ_irred hQ_deg0_ge1 hQ_deg1_ge1
        hQ_deg0_le hQ_deg1_le hQ_coeff_bound
      have hD_le_r : (D : ℝ) ≤ 3 * (10 : ℝ) ^ 14 := by exact_mod_cast hDmax
      have hexp_cmp :
          -(9 * (10 : ℝ) ^ 9) * (D : ℝ) ^ 2 * H ≤ -(89 * (10 : ℝ) ^ 8) * (D : ℝ) ^ 2 * H' := by
        dsimp [H']
        have h2D_le : 89 * (10 : ℝ) ^ 8 * (2 * (D : ℝ)) ≤ (10 : ℝ) ^ 8 * H := by
          have h1 : 89 * (10 : ℝ) ^ 8 * (2 * (D : ℝ)) ≤ 89 * (10 : ℝ) ^ 8 * (2 * (3 * (10 : ℝ) ^ 14)) := by
            linarith
          have h2 : 89 * (10 : ℝ) ^ 8 * (2 * (3 * (10 : ℝ) ^ 14)) ≤ (10 : ℝ) ^ 8 * ((10 : ℝ) ^ 18) := by
            norm_num
          nlinarith
        have hD2_nn : (0 : ℝ) ≤ (D : ℝ) ^ 2 := sq_nonneg _
        nlinarith
      have hQ₀_eval_Q : MvPolynomial.aeval ![ω, η] Q₀ = (g : ℝ) * MvPolynomial.aeval ![ω, η] Q := by
        rw [hQ₀_eq_C_mul_Q, map_mul, MvPolynomial.aeval_C]
        simp
      have hωr_ge1 : (1 : ℝ) ≤ ω ^ r := one_le_pow₀ hω_ge1
      have hg_r_ge1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_ge1
      have hfac_ge1 : (1 : ℝ) ≤ ω ^ r * (g : ℝ) := one_le_mul_of_one_le_of_one_le hωr_ge1 hg_r_ge1
      rw [hQ₀_eval, hQ₀_eval_Q, ← mul_assoc, abs_mul,
        abs_of_pos (mul_pos (pow_pos hω_pos r) (by exact_mod_cast hg_pos : (0 : ℝ) < (g : ℝ)))]
      calc Real.exp (-(9 * (10 : ℝ) ^ 9) * (D : ℝ) ^ 2 * H)
          ≤ Real.exp (-(89 * (10 : ℝ) ^ 8) * (D : ℝ) ^ 2 * H') := Real.exp_le_exp.mpr hexp_cmp
        _ ≤ |MvPolynomial.aeval ![ω, η] Q| := hQ_res
        _ = 1 * |MvPolynomial.aeval ![ω, η] Q| := (one_mul _).symm
        _ ≤ (ω ^ r * (g : ℝ)) * |MvPolynomial.aeval ![ω, η] Q| :=
            mul_le_mul_of_nonneg_right hfac_ge1 (abs_nonneg _)

end OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1
