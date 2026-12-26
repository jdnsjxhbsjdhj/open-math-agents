import OMAReductions.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Reduction Constant7b.c7b_upper_bound.R1.H1.R1.H2.R1.H2.R1.H3.R1
-- Credit: @bigdegenenergy
-- Reduces the bounded-degree univariate transcendence measures for pi and the
-- half-lemniscate constant omega on arbitrary nonzero integer polynomials to:
-- (H1) Qualitative transcendence of pi and omega over Z,
-- (H2) Algebraic approximation measure for pi at roots of irreducible integer
--      polynomials of bounded degree and large Mahler measure, and
-- (H3) Algebraic approximation measure for omega at roots of irreducible integer
--      polynomials of bounded degree and large Mahler measure.

/-!
# Reduction of univariate transcendence measures for `pi` and `omega`

Factors arbitrary nonzero univariate integer polynomials into irreducibles, bounds factor
Mahler measures via multiplicativity and Landau's inequality, handles small-Mahler-measure
factors via qualitative transcendence, and passes from `|q(theta)|` to closest-root
approximation `|theta - xi|` via resultant root separation.
-/

namespace OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H3_R1

open Real Polynomial

private noncomputable def toC (p : Polynomial ℤ) : Polynomial ℂ :=
  p.map (Int.castRingHom ℂ)

private lemma natDegree_toC (p : Polynomial ℤ) : (toC p).natDegree = p.natDegree :=
  Polynomial.natDegree_map_eq_of_injective Int.cast_injective p

private lemma toC_ne_zero {p : Polynomial ℤ} (hp : p ≠ 0) : toC p ≠ 0 := by
  intro h
  apply hp
  exact (Polynomial.map_eq_zero_iff Int.cast_injective).mp h

private lemma aeval_eq_eval_toC (z : ℂ) (p : Polynomial ℤ) :
    Polynomial.aeval z p = (toC p).eval z := by
  rw [Polynomial.aeval_def, toC, Polynomial.eval₂_eq_eval_map]
  rfl

private lemma norm_coeff_toC (p : Polynomial ℤ) (i : ℕ) :
    ‖(toC p).coeff i‖ = |(p.coeff i : ℝ)| := by
  rw [toC, Polynomial.coeff_map, eq_intCast, Complex.norm_intCast]

private lemma norm_aeval_ofReal (θ : ℝ) (p : Polynomial ℤ) :
    ‖Polynomial.aeval (θ : ℂ) p‖ = |Polynomial.aeval θ p| := by
  have h : Polynomial.aeval (θ : ℂ) p = ((Polynomial.aeval θ p : ℝ) : ℂ) := by
    rw [Polynomial.aeval_def, Polynomial.aeval_def]
    change Polynomial.eval₂ (Int.castRingHom ℂ) (Complex.ofRealHom θ) p =
      Complex.ofRealHom (Polynomial.eval₂ (Int.castRingHom ℝ) θ p)
    rw [Polynomial.hom_eval₂]
    rfl
  rw [h, Complex.norm_real, Real.norm_eq_abs]

private lemma one_le_mahlerMeasure_toC {p : Polynomial ℤ} (hp : p ≠ 0) :
    1 ≤ (toC p).mahlerMeasure := by
  refine Polynomial.one_le_mahlerMeasure_of_one_le_norm_leadingCoeff ?_
  rw [toC, Polynomial.leadingCoeff_map_of_injective Int.cast_injective, eq_intCast,
    Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs (Polynomial.leadingCoeff_ne_zero.mpr hp)

private lemma mahlerMeasure_toC_pos {p : Polynomial ℤ} (hp : p ≠ 0) :
    0 < (toC p).mahlerMeasure :=
  lt_of_lt_of_le zero_lt_one (one_le_mahlerMeasure_toC hp)

private lemma mahlerMeasure_le_of_coeff_le (p : Polynomial ℤ) {B : ℝ}
    (hB : ∀ i : ℕ, |(p.coeff i : ℝ)| ≤ B) :
    (toC p).mahlerMeasure ≤ ((p.natDegree : ℝ) + 1) * B := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  refine (Polynomial.mahlerMeasure_le_sum_norm_coeff (toC p)).trans ?_
  rw [Polynomial.sum_def]
  calc ∑ i ∈ (toC p).support, ‖(toC p).coeff i‖
      ≤ ∑ i ∈ (toC p).support, B := Finset.sum_le_sum fun i _ => by
        rw [norm_coeff_toC]
        exact hB i
    _ = ((toC p).support.card : ℝ) * B := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((p.natDegree : ℝ) + 1) * B := by
        apply mul_le_mul_of_nonneg_right _ hB0
        have hcard : (toC p).support.card ≤ (toC p).natDegree + 1 :=
          Polynomial.card_supp_le_succ_natDegree (toC p)
        rw [natDegree_toC] at hcard
        exact_mod_cast hcard

private lemma prod_map_nonneg (s : Multiset ℂ) (f : ℂ → ℝ) (hf : ∀ a ∈ s, 0 ≤ f a) :
    0 ≤ (s.map f).prod := by
  refine Multiset.prod_nonneg fun x hx => ?_
  rcases Multiset.mem_map.mp hx with ⟨a, ha, rfl⟩
  exact hf a ha

private lemma prod_map_le_prod_map_of_mem (s : Multiset ℂ) (f g : ℂ → ℝ)
    (hf : ∀ a ∈ s, 0 ≤ f a) (hfg : ∀ a ∈ s, f a ≤ g a) :
    (s.map f).prod ≤ (s.map g).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons]
    have hfa : 0 ≤ f a := hf a (Multiset.mem_cons_self a t)
    have hga : 0 ≤ g a := le_trans hfa (hfg a (Multiset.mem_cons_self a t))
    have hft : 0 ≤ (t.map f).prod :=
      prod_map_nonneg t f fun b hb => hf b (Multiset.mem_cons_of_mem hb)
    exact mul_le_mul (hfg a (Multiset.mem_cons_self a t))
      (ih (fun b hb => hf b (Multiset.mem_cons_of_mem hb))
          (fun b hb => hfg b (Multiset.mem_cons_of_mem hb)))
      hft hga

private lemma prod_map_le_of_le {s t : Multiset ℂ} (hst : s ≤ t) (f : ℂ → ℝ)
    (hf : ∀ a, 1 ≤ f a) : (s.map f).prod ≤ (t.map f).prod := by
  obtain ⟨u, rfl⟩ := Multiset.le_iff_exists_add.mp hst
  rw [Multiset.map_add, Multiset.prod_add]
  have hs0 : 0 ≤ (s.map f).prod := prod_map_nonneg s f fun a _ => le_trans zero_le_one (hf a)
  have hu1 : 1 ≤ (u.map f).prod := by
    refine Multiset.one_le_prod fun x hx => ?_
    rcases Multiset.mem_map.mp hx with ⟨a, _, rfl⟩
    exact hf a
  exact le_mul_of_one_le_right hs0 hu1

private lemma prod_map_const_mul_pow (s : Multiset ℂ) (c : ℝ) (f : ℂ → ℝ) (k : ℕ) :
    (s.map fun a => c * f a ^ k).prod = c ^ Multiset.card s * (s.map f).prod ^ k := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.card_cons, pow_succ,
      Multiset.map_cons, Multiset.prod_cons, mul_pow]
    ring

private lemma norm_prod_map (s : Multiset ℂ) (f : ℂ → ℂ) :
    ‖(s.map f).prod‖ = (s.map fun a => ‖f a‖).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, ih, Multiset.map_cons,
      Multiset.prod_cons]

private lemma norm_aeval_le (R : Polynomial ℤ) {M : ℕ} (hM : R.natDegree ≤ M) {A : ℝ}
    (hA : ∀ i, |(R.coeff i : ℝ)| ≤ A) (η : ℂ) :
    ‖Polynomial.aeval η R‖ ≤ ((M : ℝ) + 1) * A * max 1 ‖η‖ ^ M := by
  have hA0 : 0 ≤ A := le_trans (abs_nonneg _) (hA 0)
  rw [aeval_eq_eval_toC, Polynomial.eval_eq_sum_range' (n := M + 1) (by rw [natDegree_toC]; omega)]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i ∈ Finset.range (M + 1), ‖(toC R).coeff i * η ^ i‖
      ≤ ∑ _i ∈ Finset.range (M + 1), A * max 1 ‖η‖ ^ M := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hiM : i ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [norm_mul, norm_pow, norm_coeff_toC]
        have hpow : ‖η‖ ^ i ≤ max 1 ‖η‖ ^ M := by
          calc ‖η‖ ^ i ≤ max 1 ‖η‖ ^ i :=
                pow_le_pow_left₀ (norm_nonneg η) (le_max_right 1 ‖η‖) i
            _ ≤ max 1 ‖η‖ ^ M :=
                pow_le_pow_right₀ (le_max_left 1 ‖η‖) hiM
        exact mul_le_mul (hA i) hpow (pow_nonneg (norm_nonneg η) i) hA0
    _ = ((M : ℝ) + 1) * A * max 1 ‖η‖ ^ M := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

private lemma abs_coeff_derivative_le {p : Polynomial ℤ} {B : ℝ}
    (hB : ∀ i, |(p.coeff i : ℝ)| ≤ B) (i : ℕ) :
    |((Polynomial.derivative p).coeff i : ℝ)| ≤ (p.natDegree : ℝ) * B := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  rw [Polynomial.coeff_derivative]
  by_cases hi : i + 1 ≤ p.natDegree
  · push_cast
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (i : ℝ) + 1), mul_comm]
    have hile : (i : ℝ) + 1 ≤ (p.natDegree : ℝ) := by exact_mod_cast hi
    exact mul_le_mul hile (hB (i + 1)) (abs_nonneg _) (Nat.cast_nonneg _)
  · have hzero : p.coeff (i + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hzero]
    simp only [zero_mul, Int.cast_zero, abs_zero]
    exact mul_nonneg (Nat.cast_nonneg _) hB0

private lemma aeval_ne_zero_of_root {p R : Polynomial ℤ} (hp : Irreducible p)
    (hn : p.natDegree ≠ 0) {ξ : ℂ} (hξ : Polynomial.aeval ξ p = 0)
    (hR : Polynomial.aeval ξ R ≠ 0) {η : ℂ} (hη : Polynomial.aeval η p = 0) :
    Polynomial.aeval η R ≠ 0 := by
  have hprim : p.IsPrimitive := hp.isPrimitive hn
  have hq : Irreducible (p.map (Int.castRingHom ℚ)) :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp hp
  have hev : ∀ (q : Polynomial ℤ) (z : ℂ),
      Polynomial.aeval z (q.map (Int.castRingHom ℚ)) = Polynomial.aeval z q := fun q z =>
    Polynomial.aeval_map_algebraMap ℚ z q
  have hcop : IsCoprime (p.map (Int.castRingHom ℚ)) (R.map (Int.castRingHom ℚ)) := by
    rw [hq.coprime_iff_not_dvd]
    rintro ⟨c, hc⟩
    apply hR
    rw [← hev R ξ, hc, map_mul, hev p ξ, hξ, zero_mul]
  obtain ⟨u, v, huv⟩ := hcop
  intro h0
  have := congrArg (Polynomial.aeval η) huv
  rw [map_add, map_mul, map_mul, hev p η, hev R η, hη, h0, mul_zero, mul_zero, add_zero,
    map_one] at this
  exact zero_ne_one this

private lemma liouville_int {p R : Polynomial ℤ} (hp : Irreducible p)
    (hn : p.natDegree ≠ 0) {ξ : ℂ} (hξ : Polynomial.aeval ξ p = 0)
    (hR : Polynomial.aeval ξ R ≠ 0) {M : ℕ} (hM : R.natDegree ≤ M) {A B : ℝ}
    (hA : ∀ i, |(R.coeff i : ℝ)| ≤ A) (hB : ∀ i, |(p.coeff i : ℝ)| ≤ B) :
    1 ≤ ‖Polynomial.aeval ξ R‖ *
      ((((M : ℝ) + 1) * A) ^ (p.natDegree - 1) * (((p.natDegree : ℝ) + 1) * B) ^ M) := by
  have hA0 : 0 ≤ A := le_trans (abs_nonneg _) (hA 0)
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  have hsplit : (toC p).Splits := IsAlgClosed.splits _
  have hp0 : toC p ≠ 0 := fun h => hn (by rw [← natDegree_toC, h, Polynomial.natDegree_zero])
  have hres := Polynomial.resultant_eq_prod_eval (toC p) (toC R) M
    (Polynomial.natDegree_map_le.trans hM) hsplit
  rw [natDegree_toC, toC, toC, Polynomial.resultant_map_map] at hres
  have hne : ((p.resultant R p.natDegree M : ℤ) : ℂ) ≠ 0 := by
    rw [eq_intCast] at hres
    rw [hres]
    refine mul_ne_zero (pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr hp0))
      (Multiset.prod_ne_zero ?_)
    intro h0
    obtain ⟨η, hη, hη0⟩ := Multiset.mem_map.mp h0
    have hη' : Polynomial.aeval η p = 0 := by
      rw [aeval_eq_eval_toC]
      exact (Polynomial.mem_roots hp0).mp hη
    exact aeval_ne_zero_of_root hp hn hξ hR hη' (by rw [aeval_eq_eval_toC]; exact hη0)
  have hge : (1 : ℝ) ≤ ‖((p.resultant R p.natDegree M : ℤ) : ℂ)‖ := by
    rw [Complex.norm_intCast]
    have : (p.resultant R p.natDegree M : ℤ) ≠ 0 := fun h => hne (by rw [h, Int.cast_zero])
    exact_mod_cast Int.one_le_abs this
  rw [eq_intCast] at hres
  rw [hres, norm_mul, norm_pow] at hge
  have hmem : ξ ∈ (toC p).roots := by
    rw [Polynomial.mem_roots hp0, Polynomial.IsRoot, ← aeval_eq_eval_toC]
    exact hξ
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hmem
  have hcard : Multiset.card t = p.natDegree - 1 := by
    have := hsplit.natDegree_eq_card_roots
    rw [natDegree_toC, ht, Multiset.card_cons] at this
    omega
  have hnorm : ‖((toC p).roots.map (toC R).eval).prod‖ =
      ‖Polynomial.aeval ξ R‖ * (t.map fun η => ‖Polynomial.aeval η R‖).prod := by
    rw [ht, Multiset.map_cons, Multiset.prod_cons, norm_mul, ← aeval_eq_eval_toC, norm_prod_map]
    simp only [aeval_eq_eval_toC]
  change (1 : ℝ) ≤ ‖(toC p).leadingCoeff‖ ^ M * ‖((toC p).roots.map (toC R).eval).prod‖ at hge
  rw [hnorm] at hge
  have hrest : (t.map fun η => ‖Polynomial.aeval η R‖).prod ≤
      (((M : ℝ) + 1) * A) ^ (p.natDegree - 1) * (t.map fun η => max 1 ‖η‖).prod ^ M := by
    rw [← hcard, ← prod_map_const_mul_pow]
    exact prod_map_le_prod_map_of_mem t _ _ (fun η _ => norm_nonneg _)
      fun η _ => norm_aeval_le R hM hA η
  have hmahler : ‖(toC p).leadingCoeff‖ * (t.map fun η => max 1 ‖η‖).prod ≤
      ((p.natDegree : ℝ) + 1) * B := by
    have h1 := mahlerMeasure_le_of_coeff_le p hB
    rw [Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots] at h1
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) h1
    exact prod_map_le_of_le (by rw [ht]; exact Multiset.le_cons_self t ξ) _
      fun a => le_max_left _ _
  have ht0 : 0 ≤ (t.map fun η => max 1 ‖η‖).prod :=
    prod_map_nonneg t _ fun a _ => le_trans zero_le_one (le_max_left _ _)
  calc (1 : ℝ)
      ≤ ‖(toC p).leadingCoeff‖ ^ M *
          (‖Polynomial.aeval ξ R‖ * (t.map fun η => ‖Polynomial.aeval η R‖).prod) := hge
    _ ≤ ‖(toC p).leadingCoeff‖ ^ M *
          (‖Polynomial.aeval ξ R‖ *
            ((((M : ℝ) + 1) * A) ^ (p.natDegree - 1) * (t.map fun η => max 1 ‖η‖).prod ^ M)) := by
        gcongr
    _ = ‖Polynomial.aeval ξ R‖ *
          ((((M : ℝ) + 1) * A) ^ (p.natDegree - 1) *
            (‖(toC p).leadingCoeff‖ * (t.map fun η => max 1 ‖η‖).prod) ^ M) := by
        rw [mul_pow]
        ring
    _ ≤ ‖Polynomial.aeval ξ R‖ *
          ((((M : ℝ) + 1) * A) ^ (p.natDegree - 1) * (((p.natDegree : ℝ) + 1) * B) ^ M) := by
        gcongr

private lemma norm_aeval_ge_dist_root {p : Polynomial ℤ} (hp : Irreducible p)
    (hn : p.natDegree ≠ 0) {ξ ζ : ℂ} (hξ : Polynomial.aeval ξ p = 0)
    (hnear : ∀ η, Polynomial.aeval η p = 0 → ‖ζ - ξ‖ ≤ ‖ζ - η‖) {B : ℝ}
    (hB : ∀ i, |(p.coeff i : ℝ)| ≤ B) :
    ‖ζ - ξ‖ ≤ ‖Polynomial.aeval ζ p‖ *
      ((2 : ℝ) ^ (p.natDegree - 1) *
        ((p.natDegree : ℝ) * ((p.natDegree : ℝ) * B)) ^ (p.natDegree - 1) *
        (((p.natDegree : ℝ) + 1) * B) ^ (p.natDegree - 1)) := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  have hsplit : (toC p).Splits := IsAlgClosed.splits _
  have hp0 : toC p ≠ 0 := fun h => hn (by rw [← natDegree_toC, h, Polynomial.natDegree_zero])
  have hmem : ξ ∈ (toC p).roots := by
    rw [Polynomial.mem_roots hp0, Polynomial.IsRoot, ← aeval_eq_eval_toC]
    exact hξ
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hmem
  have hcard : Multiset.card t = p.natDegree - 1 := by
    have := hsplit.natDegree_eq_card_roots
    rw [natDegree_toC, ht, Multiset.card_cons] at this
    omega
  set q : Polynomial ℂ := Polynomial.C (toC p).leadingCoeff * (t.map fun a => X - C a).prod with hq
  have hfac : toC p = (X - C ξ) * q := by
    conv_lhs => rw [hsplit.eq_prod_roots, ht, Multiset.map_cons, Multiset.prod_cons]
    rw [hq]
    ring
  have hqeval : ∀ z : ℂ, q.eval z = (toC p).leadingCoeff * (t.map fun a => z - a).prod := by
    intro z
    rw [hq, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod, Multiset.map_map]
    simp
  have hval : Polynomial.aeval ζ p = (ζ - ξ) * q.eval ζ := by
    rw [aeval_eq_eval_toC, hfac, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
  have hder : Polynomial.aeval ξ (Polynomial.derivative p) = q.eval ξ := by
    have hfac' : p.map (Int.castRingHom ℂ) = (X - C ξ) * q := hfac
    rw [aeval_eq_eval_toC, toC, ← Polynomial.derivative_map, hfac', Polynomial.derivative_mul]
    simp
  have hhalf : ‖q.eval ξ‖ ≤ (2 : ℝ) ^ (p.natDegree - 1) * ‖q.eval ζ‖ := by
    rw [hqeval, hqeval, norm_mul, norm_mul, norm_prod_map, norm_prod_map]
    have h1 : (t.map fun a => ‖ξ - a‖).prod ≤ (t.map fun a => 2 * ‖ζ - a‖ ^ 1).prod :=
      prod_map_le_prod_map_of_mem t _ _ (fun a _ => norm_nonneg _) fun a ha => by
        have hroot : Polynomial.aeval a p = 0 := by
          rw [aeval_eq_eval_toC]
          exact (Polynomial.mem_roots hp0).mp (by rw [ht]; exact Multiset.mem_cons_of_mem ha)
        have h2 := hnear a hroot
        have h3 : ‖ξ - a‖ ≤ ‖ζ - ξ‖ + ‖ζ - a‖ := by
          have := norm_sub_le (ζ - a) (ζ - ξ)
          rw [show ζ - a - (ζ - ξ) = ξ - a by ring] at this
          linarith
        rw [pow_one]
        linarith
    rw [prod_map_const_mul_pow, pow_one, hcard] at h1
    calc ‖(toC p).leadingCoeff‖ * (t.map fun a => ‖ξ - a‖).prod
        ≤ ‖(toC p).leadingCoeff‖ * ((2 : ℝ) ^ (p.natDegree - 1) * (t.map fun a => ‖ζ - a‖).prod) :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = (2 : ℝ) ^ (p.natDegree - 1) * (‖(toC p).leadingCoeff‖ * (t.map fun a => ‖ζ - a‖).prod) := by
          ring
  have hsep : Polynomial.aeval ξ (Polynomial.derivative p) ≠ 0 := by
    have hq' : Irreducible (p.map (Int.castRingHom ℚ)) :=
      (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast (hp.isPrimitive hn)).mp hp
    have hev_p : Polynomial.aeval ξ (p.map (Int.castRingHom ℚ)) = Polynomial.aeval ξ p :=
      Polynomial.aeval_map_algebraMap ℚ ξ p
    have hev_d : Polynomial.aeval ξ ((Polynomial.derivative p).map (Int.castRingHom ℚ)) =
        Polynomial.aeval ξ (Polynomial.derivative p) :=
      Polynomial.aeval_map_algebraMap ℚ ξ (Polynomial.derivative p)
    have h1 : Polynomial.aeval ξ (p.map (Int.castRingHom ℚ)) = 0 := by
      rw [hev_p]
      exact hξ
    have h2 := hq'.separable.aeval_derivative_ne_zero h1
    rw [Polynomial.derivative_map, hev_d] at h2
    exact h2
  have hL := liouville_int hp hn hξ hsep (M := p.natDegree - 1) (Polynomial.natDegree_derivative_le p)
    (abs_coeff_derivative_le hB) hB
  have hcast : (((p.natDegree - 1 : ℕ) : ℝ) + 1) = (p.natDegree : ℝ) := by
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hn)]
    simp
  rw [hcast, hder] at hL
  set Lb : ℝ := ((p.natDegree : ℝ) * ((p.natDegree : ℝ) * B)) ^ (p.natDegree - 1) *
    (((p.natDegree : ℝ) + 1) * B) ^ (p.natDegree - 1) with hLb
  have hLb0 : 0 ≤ Lb := by positivity
  rw [hval, norm_mul]
  have hd0 : 0 ≤ ‖ζ - ξ‖ := norm_nonneg _
  calc ‖ζ - ξ‖ = ‖ζ - ξ‖ * 1 := (mul_one _).symm
    _ ≤ ‖ζ - ξ‖ * (‖q.eval ξ‖ * Lb) := mul_le_mul_of_nonneg_left hL hd0
    _ ≤ ‖ζ - ξ‖ * ((2 : ℝ) ^ (p.natDegree - 1) * ‖q.eval ζ‖ * Lb) := by gcongr
    _ = ‖ζ - ξ‖ * ‖q.eval ζ‖ *
          ((2 : ℝ) ^ (p.natDegree - 1) *
            ((p.natDegree : ℝ) * ((p.natDegree : ℝ) * B)) ^ (p.natDegree - 1) *
            (((p.natDegree : ℝ) + 1) * B) ^ (p.natDegree - 1)) := by
        rw [hLb]
        ring

private lemma finite_bounded_univar (Dmax M : ℕ) :
    {q : Polynomial ℤ | q ≠ 0 ∧ q.natDegree ≤ Dmax ∧ ∀ i : ℕ, (q.coeff i).natAbs ≤ M}.Finite := by
  let S : Set (Polynomial ℤ) :=
    {q | q ≠ 0 ∧ q.natDegree ≤ Dmax ∧ ∀ i : ℕ, (q.coeff i).natAbs ≤ M}
  let f : Polynomial ℤ → (Fin (Dmax + 1) → ℤ) := fun q i => q.coeff i.1
  have hf_img : f '' S ⊆ Set.pi Set.univ (fun _ => Set.Icc (-(M : ℤ)) (M : ℤ)) := by
    rintro _ ⟨q, ⟨_, _, hM⟩, rfl⟩ i _
    have habs : |q.coeff i.1| ≤ (M : ℤ) := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast hM i.1
    exact abs_le.mp habs
  have hfin_pi : (Set.pi Set.univ (fun _ : Fin (Dmax + 1) =>
      Set.Icc (-(M : ℤ)) (M : ℤ))).Finite :=
    Set.Finite.pi (fun _ => Set.finite_Icc _ _)
  have hf_inj : Set.InjOn f S := by
    intro q₁ hq₁ q₂ hq₂ heq
    ext i
    by_cases hi : i < Dmax + 1
    · exact congrFun heq ⟨i, hi⟩
    · have hc1 : q₁.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hq₁.2.1; omega)
      have hc2 : q₂.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hq₂.2.1; omega)
      rw [hc1, hc2]
  exact Set.Finite.of_finite_image (hfin_pi.subset hf_img) hf_inj

private lemma poly_measure_of_root_measure (Dmax : ℕ) (hDmax1 : 1 ≤ Dmax) (θ : ℝ)
    (htrans : Transcendental ℤ θ)
    (hroot : ∃ L₀ : ℝ, ∀ (q : Polynomial ℤ) (ξ : ℂ),
      Irreducible q →
      1 ≤ q.natDegree →
      q.natDegree ≤ Dmax →
      Polynomial.aeval ξ q = 0 →
      L₀ ≤ Real.log (q.map (Int.castRingHom ℂ)).mahlerMeasure →
      Real.exp (-(8 * (10 : ℝ) ^ 9) * (q.natDegree : ℝ) ^ 2 *
          Real.log (q.map (Int.castRingHom ℂ)).mahlerMeasure) ≤
        ‖(θ : ℂ) - ξ‖) :
    ∃ H₁ : ℝ, ∀ (D : ℕ) (H : ℝ) (p : Polynomial ℤ),
      1 ≤ D →
      D ≤ Dmax →
      H₁ ≤ H →
      p ≠ 0 →
      p.natDegree ≤ D →
      (∀ k : ℕ, |((p.coeff k : ℤ) : ℝ)| ≤ Real.exp H) →
      Real.exp (-(9 * (10 : ℝ) ^ 9) * (D : ℝ) ^ 2 * H) ≤ |Polynomial.aeval θ p| := by
  rcases hroot with ⟨L₀, hroot⟩
  let L₁ : ℝ := max L₀ 1
  have hL₁_ge_L₀ : L₀ ≤ L₁ := le_max_left _ _
  let M : ℕ := Nat.ceil ((2 : ℝ) ^ Dmax * Real.exp L₁)
  let S_small : Set (Polynomial ℤ) :=
    {q | q ≠ 0 ∧ q.natDegree ≤ Dmax ∧ ∀ i : ℕ, (q.coeff i).natAbs ≤ M}
  have hS_fin : S_small.Finite := finite_bounded_univar Dmax M
  let F_small : Finset (Polynomial ℤ) := hS_fin.toFinset
  let δ : ℝ :=
    if hne : F_small.Nonempty then
      min 1 (F_small.inf' hne (fun q => |Polynomial.aeval θ q|))
    else 1
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    split_ifs with hne
    · refine lt_min zero_lt_one ?_
      rw [Finset.lt_inf'_iff]
      intro q hq
      have hqm : q ∈ S_small := hS_fin.mem_toFinset.mp hq
      exact abs_pos.mpr fun h0 => htrans ⟨q, hqm.1, h0⟩
    · exact zero_lt_one
  have hδ_le1 : δ ≤ 1 := by
    dsimp [δ]
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  have hδ_bound : ∀ q ∈ S_small, δ ≤ |Polynomial.aeval θ q| := by
    intro q hq
    have hqm : q ∈ F_small := hS_fin.mem_toFinset.mpr hq
    have hne : F_small.Nonempty := ⟨q, hqm⟩
    dsimp [δ]
    rw [dif_pos hne]
    exact le_trans (min_le_right _ _)
      (Finset.inf'_le (fun r => |Polynomial.aeval θ r|) hqm)
  let Csep : ℝ := 2 * (Dmax : ℝ) ^ 2 * ((Dmax : ℝ) + 1) * (4 : ℝ) ^ Dmax
  have hCsep_ge1 : 1 ≤ Csep := by
    dsimp [Csep]
    have hDmax_r : (1 : ℝ) ≤ (Dmax : ℝ) := by exact_mod_cast hDmax1
    have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ Dmax := one_le_pow₀ (by norm_num)
    have h1 : (1 : ℝ) ≤ 2 * (Dmax : ℝ) ^ 2 * ((Dmax : ℝ) + 1) := by nlinarith only [hDmax_r]
    exact one_le_mul_of_one_le_of_one_le h1 h4
  have hCsep_pos : 0 < Csep := lt_of_lt_of_le zero_lt_one hCsep_ge1
  let Ksep : ℝ := Real.log Csep
  have hKsep_nonneg : 0 ≤ Ksep := Real.log_nonneg hCsep_ge1
  let η : ℝ := min δ (Real.exp (-Ksep))
  have hη_pos : 0 < η := lt_min hδ_pos (Real.exp_pos _)
  have hη_le_δ : η ≤ δ := min_le_left _ _
  have hη_le_exp : η ≤ Real.exp (-Ksep) := min_le_right _ _
  have hη_le1 : η ≤ 1 := le_trans hη_le_δ hδ_le1
  have hlogη_nonpos : Real.log η ≤ 0 := Real.log_nonpos hη_pos.le hη_le1
  let K_η : ℝ := -(Dmax : ℝ) * Real.log η
  have hKη_nonneg : 0 ≤ K_η := by
    dsimp [K_η]
    nlinarith [Nat.cast_nonneg (α := ℝ) Dmax]
  let H₁ : ℝ := K_η / (5 * (10 : ℝ) ^ 8) + 17 * Real.log ((Dmax : ℝ) + 1) + 1
  refine ⟨H₁, ?_⟩
  intro D H p hD1 hDmax hHH1 hp_ne hp_deg hp_coeff
  have hfact : ∀ (P : Polynomial ℤ), P ≠ 0 → P.natDegree ≤ D →
      η ^ P.natDegree *
          Real.exp (-(85 * (10 : ℝ) ^ 8) * (D : ℝ) ^ 2 * Real.log (toC P).mahlerMeasure) ≤
        |Polynomial.aeval θ P| := by
    intro P
    induction P using WfDvdMonoid.induction_on_irreducible with
    | zero => exact fun h => absurd rfl h
    | unit u hu =>
      intro _ _
      obtain ⟨r, hr, rfl⟩ := Polynomial.isUnit_iff.mp hu
      have habs : |r| = 1 := Int.isUnit_iff_abs_eq.mp hr
      have habsr : |(r : ℝ)| = 1 := by exact_mod_cast habs
      have hM1 : (toC (Polynomial.C r)).mahlerMeasure = 1 := by
        rw [toC, Polynomial.map_C, Polynomial.mahlerMeasure_const, eq_intCast, Complex.norm_intCast,
          habsr]
      rw [Polynomial.natDegree_C, pow_zero, one_mul, hM1, Real.log_one, mul_zero, Real.exp_zero,
        Polynomial.aeval_C, eq_intCast, habsr]
    | mul a q ha hq_irred ih =>
      intro _ hdeg
      have hq_ne : q ≠ 0 := hq_irred.ne_zero
      have hdeg_eq : (q * a).natDegree = q.natDegree + a.natDegree :=
        Polynomial.natDegree_mul hq_ne ha
      have hq_deg_le : q.natDegree ≤ D := by omega
      have ha_deg_le : a.natDegree ≤ D := by omega
      have ha_ih := ih ha ha_deg_le
      have hq_bound :
          η ^ q.natDegree *
              Real.exp (-(85 * (10 : ℝ) ^ 8) * (D : ℝ) ^ 2 * Real.log (toC q).mahlerMeasure) ≤
            |Polynomial.aeval θ q| := by
        set d : ℕ := q.natDegree
        set μ : ℝ := (toC q).mahlerMeasure
        have hμ_ge1 : 1 ≤ μ := one_le_mahlerMeasure_toC hq_ne
        have hμ_pos : 0 < μ := lt_of_lt_of_le zero_lt_one hμ_ge1
        have hlogμ_nonneg : 0 ≤ Real.log μ := Real.log_nonneg hμ_ge1
        by_cases hd0 : d = 0
        · have hqC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
          have hc0_ne : q.coeff 0 ≠ 0 := fun h0 => hq_ne (by rw [hqC, h0, map_zero])
          have hge1 : (1 : ℝ) ≤ |Polynomial.aeval θ q| := by
            rw [hqC, Polynomial.aeval_C, eq_intCast]
            exact_mod_cast Int.one_le_abs hc0_ne
          have hexp_le1 :
              Real.exp (-(85 * (10 : ℝ) ^ 8) * (D : ℝ) ^ 2 * Real.log μ) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            have hD2 : 0 ≤ (D : ℝ) ^ 2 := sq_nonneg _
            nlinarith
          rw [hd0, pow_zero, one_mul]
          exact le_trans hexp_le1 hge1
        · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
          have hd_le_Dmax : d ≤ Dmax := le_trans hq_deg_le hDmax
          have hcoeff_B : ∀ i : ℕ, |(q.coeff i : ℝ)| ≤ (2 : ℝ) ^ d * μ := by
            intro i
            rw [← norm_coeff_toC]
            refine (Polynomial.norm_coeff_le_choose_mul_mahlerMeasure i (toC q)).trans ?_
            rw [natDegree_toC]
            have hch : (d.choose i : ℝ) ≤ (2 : ℝ) ^ d := by
              exact_mod_cast Nat.choose_le_two_pow d i
            exact mul_le_mul_of_nonneg_right hch hμ_pos.le
          by_cases hsmall : Real.log μ < L₁
          · have hμ_lt : μ < Real.exp L₁ := by
              rw [← Real.exp_log hμ_pos]
              exact Real.exp_lt_exp.mpr hsmall
            have hq_mem : q ∈ S_small := by
              refine ⟨hq_ne, hd_le_Dmax, fun i => ?_⟩
              have h2d : (2 : ℝ) ^ d ≤ (2 : ℝ) ^ Dmax :=
                pow_le_pow_right₀ (by norm_num) hd_le_Dmax
              have hci : |(q.coeff i : ℝ)| ≤ (2 : ℝ) ^ Dmax * Real.exp L₁ := by
                calc |(q.coeff i : ℝ)| ≤ (2 : ℝ) ^ d * μ := hcoeff_B i
                  _ ≤ (2 : ℝ) ^ Dmax * Real.exp L₁ :=
                    mul_le_mul h2d hμ_lt.le hμ_pos.le (by positivity)
              have hnat : ((q.coeff i).natAbs : ℝ) ≤ (M : ℝ) := by
                have hcast : ((q.coeff i).natAbs : ℝ) = |(q.coeff i : ℝ)| := by
                  rw [Nat.cast_natAbs, Int.cast_abs]
                rw [hcast]
                exact le_trans hci (Nat.le_ceil _)
              exact_mod_cast hnat
            have hq_ge_δ : δ ≤ |Polynomial.aeval θ q| := hδ_bound q hq_mem
            have hη_pow : η ^ d ≤ δ := by
              calc η ^ d ≤ η ^ 1 := pow_le_pow_of_le_one hη_pos.le hη_le1 hd1
                _ = η := pow_one η
                _ ≤ δ := hη_le_δ
            have hexp_le1 :
                Real.exp (-(85 * (10 : ℝ) ^ 8) * (D : ℝ) ^ 2 * Real.log μ) ≤ 1 := by
              rw [Real.exp_le_one_iff]
              have hD2 : 0 ≤ (D : ℝ) ^ 2 := sq_nonneg _
              nlinarith
            calc η ^ d * Real.exp (-(85 * (10 : ℝ) ^ 8) * (D : ℝ) ^ 2 * Real.log μ)
                ≤ δ * 1 := mul_le_mul hη_pow hexp_le1 (Real.exp_pos _).le hδ_pos.le
              _ = δ := mul_one δ
              _ ≤ |Polynomial.aeval θ q| := hq_ge_δ
          · push Not at hsmall
            have hsplit : (toC q).Splits := IsAlgClosed.splits _
            have hqC0 : toC q ≠ 0 := toC_ne_zero hq_ne
            have hne : (toC q).roots.toFinset.Nonempty := by
              rw [Multiset.toFinset_nonempty]
              intro h0
              have := hsplit.natDegree_eq_card_roots
              rw [h0, natDegree_toC, Multiset.card_zero] at this
              exact hd0 this
            obtain ⟨ξ, hξmem, hmin⟩ := Finset.exists_min_image (toC q).roots.toFinset
              (fun r => ‖(θ : ℂ) - r‖) hne
            have hroot_iff : ∀ r : ℂ, Polynomial.aeval r q = 0 ↔ r ∈ (toC q).roots.toFinset :=
              fun r => by rw [Multiset.mem_toFinset, Polynomial.mem_roots hqC0, Polynomial.IsRoot,
                aeval_eq_eval_toC]
            have hξ : Polynomial.aeval ξ q = 0 := (hroot_iff ξ).mpr hξmem
            have hsep := norm_aeval_ge_dist_root hq_irred hd0 hξ
              (fun r hr => hmin r ((hroot_iff r).mp hr)) hcoeff_B
            rw [norm_aeval_ofReal] at hsep
            have happrox := hroot q ξ hq_irred hd1 hd_le_Dmax hξ (le_trans hL₁_ge_L₀ hsmall)
            change Real.exp (-(8 * (10 : ℝ) ^ 9) * (d : ℝ) ^ 2 * Real.log μ) ≤
              ‖(θ : ℂ) - ξ‖ at happrox
            set B : ℝ := (2 : ℝ) ^ d * μ
            have hF_eq :
                (2 : ℝ) ^ (d - 1) * ((d : ℝ) * ((d : ℝ) * B)) ^ (d - 1) *
                  (((d : ℝ) + 1) * B) ^ (d - 1) =
                (2 * (d : ℝ) ^ 2 * ((d : ℝ) + 1) * (4 : ℝ) ^ d) ^ (d - 1) *
                  μ ^ (2 * (d - 1)) := by
              dsimp [B]
              have h4 : ((2 : ℝ) ^ d) * ((2 : ℝ) ^ d) = (4 : ℝ) ^ d := by
                rw [← mul_pow]
                norm_num
              have h1 :
                  (2 : ℝ) ^ (d - 1) * ((d : ℝ) * ((d : ℝ) * ((2 : ℝ) ^ d * μ))) ^ (d - 1) *
                    (((d : ℝ) + 1) * ((2 : ℝ) ^ d * μ)) ^ (d - 1) =
                  (2 * ((d : ℝ) * ((d : ℝ) * ((2 : ℝ) ^ d * μ))) *
                    (((d : ℝ) + 1) * ((2 : ℝ) ^ d * μ))) ^ (d - 1) := by
                rw [← mul_pow, ← mul_pow]
              rw [h1]
              have h2 :
                  2 * ((d : ℝ) * ((d : ℝ) * ((2 : ℝ) ^ d * μ))) *
                    (((d : ℝ) + 1) * ((2 : ℝ) ^ d * μ)) =
                  (2 * (d : ℝ) ^ 2 * ((d : ℝ) + 1) * ((2 : ℝ) ^ d * (2 : ℝ) ^ d)) * μ ^ 2 := by
                ring
              rw [h2, h4, mul_pow, ← pow_mul]
            have hbase_le :
                2 * (d : ℝ) ^ 2 * ((d : ℝ) + 1) * (4 : ℝ) ^ d ≤ Csep := by
              dsimp [Csep]
              have hdr : (d : ℝ) ≤ (Dmax : ℝ) := by exact_mod_cast hd_le_Dmax
              have h4d : (4 : ℝ) ^ d ≤ (4 : ℝ) ^ Dmax :=
                pow_le_pow_right₀ (by norm_num) hd_le_Dmax
              have hd2 : (d : ℝ) ^ 2 ≤ (Dmax : ℝ) ^ 2 := by nlinarith
              have hd1' : (d : ℝ) + 1 ≤ (Dmax : ℝ) + 1 := by linarith
              have hmul1 : 2 * (d : ℝ) ^ 2 ≤ 2 * (Dmax : ℝ) ^ 2 := by linarith
              have hmul2 : 2 * (d : ℝ) ^ 2 * ((d : ℝ) + 1) ≤
                  2 * (Dmax : ℝ) ^ 2 * ((Dmax : ℝ) + 1) :=
                mul_le_mul hmul1 hd1' (by positivity) (by positivity)
              exact mul_le_mul hmul2 h4d (by positivity) (by positivity)
            have hpow1_le :
                (2 * (d : ℝ) ^ 2 * ((d : ℝ) + 1) * (4 : ℝ) ^ d) ^ (d - 1) ≤
                  Real.exp ((d : ℝ) * Ksep) := by
              calc (2 * (d : ℝ) ^ 2 * ((d : ℝ) + 1) * (4 : ℝ) ^ d) ^ (d - 1)
                  ≤ Csep ^ (d - 1) := pow_le_pow_left₀ (by positivity) hbase_le (d - 1)
                _ ≤ Csep ^ d := pow_le_pow_right₀ hCsep_ge1 (Nat.sub_le d 1)
                _ = (Real.exp Ksep) ^ d := by rw [Real.exp_log hCsep_pos]
                _ = Real.exp ((d : ℝ) * Ksep) := by rw [← Real.exp_nat_mul]
            have hpow2_le :
                μ ^ (2 * (d - 1)) ≤ Real.exp (2 * (d : ℝ) * Real.log μ) := by
              calc μ ^ (2 * (d - 1))
                  ≤ μ ^ (2 * d) := pow_le_pow_right₀ hμ_ge1 (by omega)
                _ = (Real.exp (Real.log μ)) ^ (2 * d) := by rw [Real.exp_log hμ_pos]
                _ = Real.exp (((2 * d : ℕ) : ℝ) * Real.log μ) := by rw [← Real.exp_nat_mul]
                _ = Real.exp (2 * (d : ℝ) * Real.log μ) := by push_cast; ring
            have hF_le :
                (2 : ℝ) ^ (d - 1) * ((d : ℝ) * ((d : ℝ) * B)) ^ (d - 1) *
                  (((d : ℝ) + 1) * B) ^ (d - 1) ≤
                Real.exp ((d : ℝ) * Ksep + 2 * (d : ℝ) * Real.log μ) := by
              rw [hF_eq, Real.exp_add]
              exact mul_le_mul hpow1_le hpow2_le (by positivity) (Real.exp_pos _).le
            have hsep' :
                Real.exp (-(8 * (10 : ℝ) ^ 9) * (d : ℝ) ^ 2 * Real.log μ) ≤
                  |Polynomial.aeval θ q| *
                    Real.exp ((d : ℝ) * Ksep + 2 * (d : ℝ) * Real.log μ) :=
              le_trans happrox
                (le_trans hsep (mul_le_mul_of_nonneg_left hF_le (abs_nonneg _)))
            have hη_pow_le : η ^ d ≤ Real.exp (-((d : ℝ) * Ksep)) := by
              calc η ^ d ≤ (Real.exp (-Ksep)) ^ d := pow_le_pow_left₀ hη_pos.le hη_le_exp d
                _ = Real.exp ((d : ℝ) * (-Ksep)) := by rw [← Real.exp_nat_mul]
                _ = Real.exp (-((d : ℝ) * Ksep)) := by ring_nf
            have hdr_le : (d : ℝ) ≤ (D : ℝ) := by exact_mod_cast hq_deg_le
            have hdr_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
            have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
            have hexp_cmp :
                -(85 * (10 : ℝ) ^ 8) * (D : ℝ) ^ 2 * Real.log μ ≤
                  -(8 * (10 : ℝ) ^ 9) * (d : ℝ) ^ 2 * Real.log μ -
                    2 * (d : ℝ) * Real.log μ := by
              have h1 : (d : ℝ) ^ 2 ≤ (D : ℝ) ^ 2 := by nlinarith only [hdr_le, hdr_ge1]
              have h2 : (d : ℝ) ≤ (D : ℝ) ^ 2 := by nlinarith only [hdr_le, hdr_ge1, hD_ge1]
              nlinarith only [h1, h2, hlogμ_nonneg]
            have hmul := mul_le_mul_of_nonneg_right hsep'
              (Real.exp_pos (-((d : ℝ) * Ksep + 2 * (d : ℝ) * Real.log μ))).le
            have hcancel :
                |Polynomial.aeval θ q| *
                    Real.exp ((d : ℝ) * Ksep + 2 * (d : ℝ) * Real.log μ) *
                    Real.exp (-((d : ℝ) * Ksep + 2 * (d : ℝ) * Real.log μ)) =
                  |Polynomial.aeval θ q| := by
              rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
            rw [hcancel, ← Real.exp_add] at hmul
            calc η ^ d * Real.exp (-(85 * (10 : ℝ) ^ 8) * (D : ℝ) ^ 2 * Real.log μ)
                ≤ Real.exp (-((d : ℝ) * Ksep)) *
                    Real.exp (-(85 * (10 : ℝ) ^ 8) * (D : ℝ) ^ 2 * Real.log μ) :=
                  mul_le_mul_of_nonneg_right hη_pow_le (Real.exp_pos _).le
              _ = Real.exp (-((d : ℝ) * Ksep) +
                    -(85 * (10 : ℝ) ^ 8) * (D : ℝ) ^ 2 * Real.log μ) := by
                  rw [← Real.exp_add]
              _ ≤ Real.exp (-(8 * (10 : ℝ) ^ 9) * (d : ℝ) ^ 2 * Real.log μ +
                    -((d : ℝ) * Ksep + 2 * (d : ℝ) * Real.log μ)) := by
                  apply Real.exp_le_exp.mpr
                  linarith
              _ ≤ |Polynomial.aeval θ q| := hmul
      have hM_mul : (toC (q * a)).mahlerMeasure = (toC q).mahlerMeasure * (toC a).mahlerMeasure := by
        rw [toC, Polynomial.map_mul, Polynomial.mahlerMeasure_mul]
        rfl
      have hlog_add :
          Real.log (toC (q * a)).mahlerMeasure =
            Real.log (toC q).mahlerMeasure + Real.log (toC a).mahlerMeasure := by
        rw [hM_mul, Real.log_mul (mahlerMeasure_toC_pos hq_ne).ne' (mahlerMeasure_toC_pos ha).ne']
      rw [hdeg_eq, pow_add, hlog_add, map_mul, abs_mul]
      have hrearr :
          η ^ q.natDegree * η ^ a.natDegree *
              Real.exp (-(85 * (10 : ℝ) ^ 8) * (D : ℝ) ^ 2 *
                (Real.log (toC q).mahlerMeasure + Real.log (toC a).mahlerMeasure)) =
            (η ^ q.natDegree *
                Real.exp (-(85 * (10 : ℝ) ^ 8) * (D : ℝ) ^ 2 * Real.log (toC q).mahlerMeasure)) *
              (η ^ a.natDegree *
                Real.exp (-(85 * (10 : ℝ) ^ 8) * (D : ℝ) ^ 2 * Real.log (toC a).mahlerMeasure)) := by
        have hexp :
            Real.exp (-(85 * (10 : ℝ) ^ 8) * (D : ℝ) ^ 2 *
                (Real.log (toC q).mahlerMeasure + Real.log (toC a).mahlerMeasure)) =
              Real.exp (-(85 * (10 : ℝ) ^ 8) * (D : ℝ) ^ 2 * Real.log (toC q).mahlerMeasure) *
                Real.exp (-(85 * (10 : ℝ) ^ 8) * (D : ℝ) ^ 2 * Real.log (toC a).mahlerMeasure) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [hexp]
        ring
      rw [hrearr]
      exact mul_le_mul hq_bound ha_ih
        (mul_nonneg (pow_nonneg hη_pos.le _) (Real.exp_pos _).le)
        (abs_nonneg _)
  have hp_fact := hfact p hp_ne hp_deg
  have hMp_le : (toC p).mahlerMeasure ≤ ((Dmax : ℝ) + 1) * Real.exp H := by
    refine (mahlerMeasure_le_of_coeff_le p hp_coeff).trans ?_
    have hdeg_le_r : (p.natDegree : ℝ) ≤ (Dmax : ℝ) := by
      exact_mod_cast le_trans hp_deg hDmax
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos H).le
  have hlogMp_le : Real.log (toC p).mahlerMeasure ≤ Real.log ((Dmax : ℝ) + 1) + H := by
    calc Real.log (toC p).mahlerMeasure
        ≤ Real.log (((Dmax : ℝ) + 1) * Real.exp H) :=
          Real.log_le_log (mahlerMeasure_toC_pos hp_ne) hMp_le
      _ = Real.log ((Dmax : ℝ) + 1) + H := by
          rw [Real.log_mul (by positivity) (Real.exp_pos H).ne', Real.log_exp]
  have hη_p_ge : Real.exp (-K_η) ≤ η ^ p.natDegree := by
    have h1 : η ^ Dmax ≤ η ^ p.natDegree :=
      pow_le_pow_of_le_one hη_pos.le hη_le1 (le_trans hp_deg hDmax)
    have h2 : Real.exp (-K_η) = η ^ Dmax := by
      dsimp [K_η]
      rw [neg_mul, neg_neg, Real.exp_nat_mul, Real.exp_log hη_pos]
    linarith
  have hD_r_ge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
  have hD2_ge1 : (1 : ℝ) ≤ (D : ℝ) ^ 2 := by nlinarith
  have hexp_final :
      -(9 * (10 : ℝ) ^ 9) * (D : ℝ) ^ 2 * H ≤
        -K_η + -(85 * (10 : ℝ) ^ 8) * (D : ℝ) ^ 2 * (Real.log ((Dmax : ℝ) + 1) + H) := by
    have hKη_le : K_η ≤ (5 * (10 : ℝ) ^ 8) * (D : ℝ) ^ 2 * (K_η / (5 * (10 : ℝ) ^ 8)) := by
      have hdiv_nonneg : 0 ≤ K_η / (5 * (10 : ℝ) ^ 8) := by positivity
      have heq : (5 * (10 : ℝ) ^ 8) * (K_η / (5 * (10 : ℝ) ^ 8)) = K_η := by ring
      nlinarith
    have hH_big :
        K_η / (5 * (10 : ℝ) ^ 8) + 17 * Real.log ((Dmax : ℝ) + 1) ≤ H := by
      dsimp [H₁] at hHH1
      linarith
    have hlogD_nonneg : 0 ≤ Real.log ((Dmax : ℝ) + 1) := by
      apply Real.log_nonneg
      linarith [Nat.cast_nonneg (α := ℝ) Dmax]
    nlinarith only [hKη_le, hH_big, hlogD_nonneg, hD2_ge1]
  calc Real.exp (-(9 * (10 : ℝ) ^ 9) * (D : ℝ) ^ 2 * H)
      ≤ Real.exp (-K_η +
          -(85 * (10 : ℝ) ^ 8) * (D : ℝ) ^ 2 * (Real.log ((Dmax : ℝ) + 1) + H)) :=
        Real.exp_le_exp.mpr hexp_final
    _ = Real.exp (-K_η) *
          Real.exp (-(85 * (10 : ℝ) ^ 8) * (D : ℝ) ^ 2 * (Real.log ((Dmax : ℝ) + 1) + H)) := by
        rw [Real.exp_add]
    _ ≤ η ^ p.natDegree *
          Real.exp (-(85 * (10 : ℝ) ^ 8) * (D : ℝ) ^ 2 * Real.log (toC p).mahlerMeasure) := by
        apply mul_le_mul hη_p_ge
        · apply Real.exp_le_exp.mpr
          nlinarith
        · exact (Real.exp_pos _).le
        · exact pow_nonneg hη_pos.le _
    _ ≤ |Polynomial.aeval θ p| := hp_fact

/-- Qualitative transcendence of `pi` and the half-lemniscate constant `omega` over `Z`. -/
def H1 : Prop :=
  let ω : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)
  Transcendental ℤ Real.pi ∧ Transcendental ℤ ω

/-- Algebraic approximation measure for `pi` at roots of irreducible integer polynomials of
degree at most `3 * 10 ^ 14` and sufficiently large Mahler measure (Feldman-Mahler-Waldschmidt). -/
def H2 : Prop :=
  ∃ L₀ : ℝ, ∀ (q : Polynomial ℤ) (ξ : ℂ),
    Irreducible q →
    1 ≤ q.natDegree →
    q.natDegree ≤ 3 * 10 ^ 14 →
    Polynomial.aeval ξ q = 0 →
    L₀ ≤ Real.log (q.map (Int.castRingHom ℂ)).mahlerMeasure →
    Real.exp (-(8 * (10 : ℝ) ^ 9) * (q.natDegree : ℝ) ^ 2 *
        Real.log (q.map (Int.castRingHom ℂ)).mahlerMeasure) ≤
      ‖(Real.pi : ℂ) - ξ‖

/-- Algebraic approximation measure for the half-lemniscate constant `omega` at roots of
irreducible integer polynomials of degree at most `3 * 10 ^ 14` and sufficiently large Mahler
measure (Reyssat-Chudnovsky-David-Hirata-Kohno). -/
def H3 : Prop :=
  let ω : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)
  ∃ L₀ : ℝ, ∀ (q : Polynomial ℤ) (ξ : ℂ),
    Irreducible q →
    1 ≤ q.natDegree →
    q.natDegree ≤ 3 * 10 ^ 14 →
    Polynomial.aeval ξ q = 0 →
    L₀ ≤ Real.log (q.map (Int.castRingHom ℂ)).mahlerMeasure →
    Real.exp (-(8 * (10 : ℝ) ^ 9) * (q.natDegree : ℝ) ^ 2 *
        Real.log (q.map (Int.castRingHom ℂ)).mahlerMeasure) ≤
      ‖(ω : ℂ) - ξ‖

theorem main : H1 → H2 → H3 →
    OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 h3
  set ω : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)
  rcases h1 with ⟨htrans_pi, htrans_ω⟩
  obtain ⟨H₁_pi, hpi⟩ := poly_measure_of_root_measure (3 * 10 ^ 14) (by norm_num) Real.pi htrans_pi h2
  obtain ⟨H₁_ω, hω⟩ := poly_measure_of_root_measure (3 * 10 ^ 14) (by norm_num) ω htrans_ω h3
  refine ⟨max H₁_pi H₁_ω, ?_⟩
  intro D H p hD1 hDmax hH hp_ne hp_deg hp_coeff
  exact ⟨hpi D H p hD1 hDmax (le_trans (le_max_left _ _) hH) hp_ne hp_deg hp_coeff,
    hω D H p hD1 hDmax (le_trans (le_max_right _ _) hH) hp_ne hp_deg hp_coeff⟩

end OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H3_R1
