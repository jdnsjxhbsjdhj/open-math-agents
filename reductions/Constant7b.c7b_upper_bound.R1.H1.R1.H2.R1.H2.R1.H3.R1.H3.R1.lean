import OMAReductions.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Reduction Constant7b.c7b_upper_bound.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1
-- Credit: @bigdegenenergy
-- Reduces the algebraic approximation measure for the half-lemniscate constant omega
-- (at bounded degree d <= 3 * 10 ^ 14 and sufficiently large Mahler measure) to three
-- modular components via Gaussian-integer Feldman polynomials and 4-fold symmetric 2D
-- Hermite extrapolation on the lemniscatic square lattice:
-- (H1) Lemniscatic elliptic-theta analytic package (entire projective coordinates E0, E1
--      for wp(2 * omega * z + omega) with integer derivatives at Gaussian integers),
-- (H2) Gaussian-integer Feldman polynomial basis P_k with lcmUpto(B)^s derivative
--      denominators and uniform disk growth bounds, and
-- (H3) 4-fold symmetric 2D disk Hermite extrapolation and Gauss circle count.

namespace OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1

open Real Complex Polynomial Finset Metric Filter Topology

section Liouville

private noncomputable abbrev toC (p : Polynomial ℤ) : Polynomial ℂ :=
  p.map (Int.castRingHom ℂ)

private theorem aeval_eq_eval_toC (p : Polynomial ℤ) (z : ℂ) :
    aeval z p = (toC p).eval z := by
  rw [aeval_def, eval₂_eq_eval_map]
  rfl

private theorem natDegree_toC (p : Polynomial ℤ) : (toC p).natDegree = p.natDegree :=
  natDegree_map_eq_of_injective Int.cast_injective p

private theorem norm_coeff_toC (p : Polynomial ℤ) (i : ℕ) :
    ‖(toC p).coeff i‖ = |(p.coeff i : ℝ)| := by
  rw [coeff_map, eq_intCast, Complex.norm_intCast]

private theorem one_le_prod_map {α : Type*} (s : Multiset α) (f : α → ℝ) (hf : ∀ a, 1 ≤ f a) :
    1 ≤ (s.map f).prod := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact one_le_mul_of_one_le_of_one_le (hf a) ih

private theorem prod_map_nonneg {α : Type*} (s : Multiset α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    0 ≤ (s.map f).prod :=
  Multiset.prod_nonneg fun x hx => by
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp hx
    exact hf a

private theorem prod_map_le_prod_map {α : Type*} (s : Multiset α) (f g : α → ℝ)
    (hf : ∀ a, 0 ≤ f a) (hfg : ∀ a, f a ≤ g a) : (s.map f).prod ≤ (s.map g).prod := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons]
    exact mul_le_mul (hfg a) ih (prod_map_nonneg s f hf) ((hf a).trans (hfg a))

private theorem prod_map_le_of_le {α : Type*} {s t : Multiset α} (h : s ≤ t) (f : α → ℝ)
    (hf : ∀ a, 1 ≤ f a) : (s.map f).prod ≤ (t.map f).prod := by
  obtain ⟨u, rfl⟩ := Multiset.le_iff_exists_add.mp h
  rw [Multiset.map_add, Multiset.prod_add]
  exact le_mul_of_one_le_right (prod_map_nonneg s f fun a => zero_le_one.trans (hf a))
    (one_le_prod_map u f hf)

private theorem prod_map_const_mul_pow {α : Type*} (s : Multiset α) (c : ℝ) (f : α → ℝ) (M : ℕ) :
    (s.map fun a => c * f a ^ M).prod = c ^ Multiset.card s * (s.map f).prod ^ M := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.card_cons, Multiset.map_cons,
      Multiset.prod_cons]
    ring

private theorem norm_prod_map {α : Type*} (s : Multiset α) (f : α → ℂ) :
    ‖(s.map f).prod‖ = (s.map fun a => ‖f a‖).prod := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, ih, Multiset.map_cons,
      Multiset.prod_cons]

private theorem norm_aeval_le_l1 (R : Polynomial ℤ) {M : ℕ} (hM : R.natDegree ≤ M) {A : ℝ}
    (hA : ∑ i ∈ Finset.range (M + 1), |(R.coeff i : ℝ)| ≤ A) (z : ℂ) :
    ‖aeval z R‖ ≤ A * max 1 ‖z‖ ^ M := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hM)]
  calc ‖∑ i ∈ Finset.range (M + 1), R.coeff i • z ^ i‖
      ≤ ∑ i ∈ Finset.range (M + 1), |(R.coeff i : ℝ)| * max 1 ‖z‖ ^ M := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
        rw [zsmul_eq_mul, norm_mul, Complex.norm_intCast, norm_pow]
        have hi' : i ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have h1 : ‖z‖ ^ i ≤ max 1 ‖z‖ ^ M :=
          (pow_le_pow_left₀ (norm_nonneg z) (le_max_right _ _) i).trans
            (pow_le_pow_right₀ (le_max_left _ _) hi')
        exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = (∑ i ∈ Finset.range (M + 1), |(R.coeff i : ℝ)|) * max 1 ‖z‖ ^ M := by
        rw [Finset.sum_mul]
    _ ≤ A * max 1 ‖z‖ ^ M := mul_le_mul_of_nonneg_right hA (by positivity)

private theorem aeval_ne_zero_of_root {p R : Polynomial ℤ} (hp : Irreducible p)
    (hn : p.natDegree ≠ 0) {ξ : ℂ} (hξ : aeval ξ p = 0) (hR : aeval ξ R ≠ 0)
    {η : ℂ} (hη : aeval η p = 0) : aeval η R ≠ 0 := by
  have hprim : p.IsPrimitive := hp.isPrimitive hn
  have hq : Irreducible (p.map (Int.castRingHom ℚ)) :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp hp
  have hev : ∀ (q : Polynomial ℤ) (z : ℂ), aeval z (q.map (Int.castRingHom ℚ)) = aeval z q :=
    fun q z => aeval_map_algebraMap ℚ z q
  have hcop : IsCoprime (p.map (Int.castRingHom ℚ)) (R.map (Int.castRingHom ℚ)) := by
    rw [hq.coprime_iff_not_dvd]
    rintro ⟨c, hc⟩
    apply hR
    rw [← hev R ξ, hc, map_mul, hev p ξ, hξ, zero_mul]
  obtain ⟨u, v, huv⟩ := hcop
  intro h0
  have := congrArg (aeval η) huv
  rw [map_add, map_mul, map_mul, hev p η, hev R η, hη, h0, mul_zero, mul_zero, add_zero,
    map_one] at this
  exact zero_ne_one this

private theorem liouville_mahler {p R : Polynomial ℤ} (hp : Irreducible p) (hn : p.natDegree ≠ 0)
    {ξ : ℂ} (hξ : aeval ξ p = 0) (hR : aeval ξ R ≠ 0) {M : ℕ} (hM : R.natDegree ≤ M) {A : ℝ}
    (hA : ∑ i ∈ Finset.range (M + 1), |(R.coeff i : ℝ)| ≤ A) :
    1 ≤ ‖aeval ξ R‖ * (A ^ (p.natDegree - 1) * (toC p).mahlerMeasure ^ M) := by
  have hA0 : 0 ≤ A := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans hA
  have hsplit : (toC p).Splits := IsAlgClosed.splits _
  have hp0 : toC p ≠ 0 := fun h => hn (by rw [← natDegree_toC, h, natDegree_zero])
  have hres := resultant_eq_prod_eval (toC p) (toC R) M (natDegree_map_le.trans hM) hsplit
  rw [natDegree_toC, resultant_map_map] at hres
  have hne : ((p.resultant R p.natDegree M : ℤ) : ℂ) ≠ 0 := by
    rw [eq_intCast] at hres
    rw [hres]
    refine mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hp0)) (Multiset.prod_ne_zero ?_)
    intro h0
    obtain ⟨η, hη, hη0⟩ := Multiset.mem_map.mp h0
    have hη' : aeval η p = 0 := by
      rw [aeval_eq_eval_toC]
      exact (mem_roots hp0).mp hη
    exact aeval_ne_zero_of_root hp hn hξ hR hη' (by rw [aeval_eq_eval_toC]; exact hη0)
  have hge : (1 : ℝ) ≤ ‖((p.resultant R p.natDegree M : ℤ) : ℂ)‖ := by
    rw [Complex.norm_intCast]
    have : (p.resultant R p.natDegree M : ℤ) ≠ 0 := fun h => hne (by rw [h, Int.cast_zero])
    exact_mod_cast Int.one_le_abs this
  rw [eq_intCast] at hres
  rw [hres, norm_mul, norm_pow] at hge
  have hmem : ξ ∈ (toC p).roots := by
    rw [mem_roots hp0, IsRoot, ← aeval_eq_eval_toC]
    exact hξ
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hmem
  have hcard : Multiset.card t = p.natDegree - 1 := by
    have := hsplit.natDegree_eq_card_roots
    rw [natDegree_toC, ht, Multiset.card_cons] at this
    omega
  have hnorm : ‖((toC p).roots.map (toC R).eval).prod‖
      = ‖aeval ξ R‖ * (t.map fun η => ‖aeval η R‖).prod := by
    rw [ht, Multiset.map_cons, Multiset.prod_cons, norm_mul, ← aeval_eq_eval_toC, norm_prod_map]
    simp only [aeval_eq_eval_toC]
  rw [hnorm] at hge
  have hrest : (t.map fun η => ‖aeval η R‖).prod
      ≤ A ^ (p.natDegree - 1) * (t.map fun η => max 1 ‖η‖).prod ^ M := by
    rw [← hcard, ← prod_map_const_mul_pow]
    exact prod_map_le_prod_map _ _ _ (fun η => norm_nonneg _) fun η => norm_aeval_le_l1 R hM hA η
  have hmahler : ‖(toC p).leadingCoeff‖ * (t.map fun η => max 1 ‖η‖).prod ≤ (toC p).mahlerMeasure := by
    rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact prod_map_le_of_le (by rw [ht]; exact Multiset.le_cons_self t ξ) _ fun a => le_max_left _ _
  have ht0 : 0 ≤ (t.map fun η => max 1 ‖η‖).prod := prod_map_nonneg _ _ fun a => by positivity
  calc (1 : ℝ) ≤ ‖(toC p).leadingCoeff‖ ^ M
        * (‖aeval ξ R‖ * (t.map fun η => ‖aeval η R‖).prod) := hge
    _ ≤ ‖(toC p).leadingCoeff‖ ^ M * (‖aeval ξ R‖
        * (A ^ (p.natDegree - 1) * (t.map fun η => max 1 ‖η‖).prod ^ M)) := by gcongr
    _ = ‖aeval ξ R‖ * (A ^ (p.natDegree - 1)
        * (‖(toC p).leadingCoeff‖ * (t.map fun η => max 1 ‖η‖).prod) ^ M) := by
        rw [mul_pow]; ring
    _ ≤ ‖aeval ξ R‖ * (A ^ (p.natDegree - 1) * (toC p).mahlerMeasure ^ M) := by gcongr

private lemma l1_mul_le (P Q : Polynomial ℤ) {M₁ M₂ : ℕ}
    (hP : P.natDegree ≤ M₁) (hQ : Q.natDegree ≤ M₂) :
    ∑ k ∈ Finset.range (M₁ + M₂ + 1), |((P * Q).coeff k : ℝ)| ≤
      (∑ i ∈ Finset.range (M₁ + 1), |(P.coeff i : ℝ)|) *
        (∑ j ∈ Finset.range (M₂ + 1), |(Q.coeff j : ℝ)|) := by
  have hcoeff : ∀ k, |((P * Q).coeff k : ℝ)| ≤
      ∑ i ∈ Finset.range (M₁ + 1), ∑ j ∈ Finset.range (M₂ + 1),
        if i + j = k then |(P.coeff i : ℝ)| * |(Q.coeff j : ℝ)| else 0 := by
    intro k
    rw [Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => P.coeff i * Q.coeff j) k,
      Int.cast_sum]
    calc |∑ i ∈ Finset.range (k + 1), ((P.coeff i * Q.coeff (k - i) : ℤ) : ℝ)|
        ≤ ∑ i ∈ Finset.range (k + 1), |(P.coeff i : ℝ)| * |(Q.coeff (k - i) : ℝ)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [Int.cast_mul, abs_mul]
      _ ≤ ∑ i ∈ Finset.range (M₁ + 1), ∑ j ∈ Finset.range (M₂ + 1),
            if i + j = k then |(P.coeff i : ℝ)| * |(Q.coeff j : ℝ)| else 0 := by
          have hinner : ∀ i ∈ Finset.range (k + 1),
              |(P.coeff i : ℝ)| * |(Q.coeff (k - i) : ℝ)| ≤
                if i ∈ Finset.range (M₁ + 1) then
                  ∑ j ∈ Finset.range (M₂ + 1),
                    if i + j = k then |(P.coeff i : ℝ)| * |(Q.coeff j : ℝ)| else 0
                else 0 := by
            intro i hi
            have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            by_cases h1 : i ∈ Finset.range (M₁ + 1)
            · rw [if_pos h1]
              by_cases h2 : k - i ∈ Finset.range (M₂ + 1)
              · refine le_trans ?_
                  (Finset.single_le_sum (fun j _ => by split_ifs <;> positivity) h2)
                rw [if_pos (Nat.add_sub_of_le hi_le)]
              · have hlt : Q.natDegree < k - i := by
                  have := Finset.mem_range.not.mp h2; omega
                rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, Int.cast_zero, abs_zero, mul_zero]
                exact Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
            · rw [if_neg h1]
              have hlt : P.natDegree < i := by
                have := Finset.mem_range.not.mp h1; omega
              rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, Int.cast_zero, abs_zero, zero_mul]
          refine (Finset.sum_le_sum hinner).trans ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => (Finset.mem_filter.mp hi).2) ?_
          intro i _ _
          exact Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
  calc ∑ k ∈ Finset.range (M₁ + M₂ + 1), |((P * Q).coeff k : ℝ)|
      ≤ ∑ k ∈ Finset.range (M₁ + M₂ + 1),
          ∑ i ∈ Finset.range (M₁ + 1), ∑ j ∈ Finset.range (M₂ + 1),
            if i + j = k then |(P.coeff i : ℝ)| * |(Q.coeff j : ℝ)| else 0 :=
        Finset.sum_le_sum fun k _ => hcoeff k
    _ = ∑ i ∈ Finset.range (M₁ + 1), ∑ j ∈ Finset.range (M₂ + 1),
          ∑ k ∈ Finset.range (M₁ + M₂ + 1),
            if i + j = k then |(P.coeff i : ℝ)| * |(Q.coeff j : ℝ)| else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i ∈ Finset.range (M₁ + 1), ∑ j ∈ Finset.range (M₂ + 1),
          |(P.coeff i : ℝ)| * |(Q.coeff j : ℝ)| := by
        refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
        have hi' := Finset.mem_range.mp hi
        have hj' := Finset.mem_range.mp hj
        rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (by omega))]
    _ = (∑ i ∈ Finset.range (M₁ + 1), |(P.coeff i : ℝ)|) *
          (∑ j ∈ Finset.range (M₂ + 1), |(Q.coeff j : ℝ)|) := by
        rw [Finset.sum_mul_sum]

private theorem liouville_gauss {p R₁ R₂ : Polynomial ℤ} (hp : Irreducible p) (hn : p.natDegree ≠ 0)
    {ξ : ℂ} (hξ : aeval ξ p = 0) (hne : aeval ξ R₁ + Complex.I * aeval ξ R₂ ≠ 0)
    {M : ℕ} (hM₁ : R₁.natDegree ≤ M) (hM₂ : R₂.natDegree ≤ M)
    {A : ℝ} (hA1 : 1 ≤ A)
    (hA₁ : ∑ i ∈ Finset.range (M + 1), |(R₁.coeff i : ℝ)| ≤ A)
    (hA₂ : ∑ i ∈ Finset.range (M + 1), |(R₂.coeff i : ℝ)| ≤ A) :
    1 ≤ ‖aeval ξ R₁ + Complex.I * aeval ξ R₂‖ *
      ((2 * A) ^ (2 * p.natDegree - 1) * max 1 ‖ξ‖ ^ M * (toC p).mahlerMeasure ^ (2 * M)) := by
  have hM_ge1 : 1 ≤ (toC p).mahlerMeasure := by
    refine Polynomial.one_le_mahlerMeasure_of_one_le_norm_leadingCoeff ?_
    have hp0 : p ≠ 0 := fun h0 => hn (by rw [h0, natDegree_zero])
    rw [toC, Polynomial.leadingCoeff_map_of_injective Int.cast_injective, eq_intCast,
      Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (Polynomial.leadingCoeff_ne_zero.mpr hp0)
  have hmax1 : 1 ≤ max 1 ‖ξ‖ := le_max_left _ _
  by_cases hconj : aeval ξ R₁ - Complex.I * aeval ξ R₂ = 0
  · have heq : aeval ξ R₁ + Complex.I * aeval ξ R₂ = 2 * Complex.I * aeval ξ R₂ := by
      linear_combination hconj
    have hR₂_ne : aeval ξ R₂ ≠ 0 := by
      intro h0
      rw [h0, mul_zero, add_zero, mul_zero] at heq
      exact hne (by rw [h0, mul_zero, add_zero]; exact heq)
    have hnorm : ‖aeval ξ R₁ + Complex.I * aeval ξ R₂‖ = 2 * ‖aeval ξ R₂‖ := by
      rw [heq, norm_mul, norm_mul, Complex.norm_I, mul_one]
      norm_num
    have hlio := liouville_mahler hp hn hξ hR₂_ne hM₂ hA₂
    have hA_le : A ^ (p.natDegree - 1) ≤ (2 * A) ^ (2 * p.natDegree - 1) := by
      have h1 : A ^ (p.natDegree - 1) ≤ (2 * A) ^ (p.natDegree - 1) :=
        pow_le_pow_left₀ (by linarith) (by linarith) _
      have h2 : (2 * A) ^ (p.natDegree - 1) ≤ (2 * A) ^ (2 * p.natDegree - 1) :=
        pow_le_pow_right₀ (by linarith) (by omega)
      exact h1.trans h2
    have hm_le : (toC p).mahlerMeasure ^ M ≤ (toC p).mahlerMeasure ^ (2 * M) :=
      pow_le_pow_right₀ hM_ge1 (by omega)
    have h1_le : (1 : ℝ) ≤ max 1 ‖ξ‖ ^ M := one_le_pow₀ hmax1
    have hmul_le : A ^ (p.natDegree - 1) * (toC p).mahlerMeasure ^ M ≤
        (2 * A) ^ (2 * p.natDegree - 1) * max 1 ‖ξ‖ ^ M * (toC p).mahlerMeasure ^ (2 * M) := by
      calc A ^ (p.natDegree - 1) * (toC p).mahlerMeasure ^ M
          ≤ (2 * A) ^ (2 * p.natDegree - 1) * (toC p).mahlerMeasure ^ (2 * M) :=
            mul_le_mul hA_le hm_le (by positivity) (by positivity)
        _ = (2 * A) ^ (2 * p.natDegree - 1) * 1 * (toC p).mahlerMeasure ^ (2 * M) := by ring
        _ ≤ (2 * A) ^ (2 * p.natDegree - 1) * max 1 ‖ξ‖ ^ M * (toC p).mahlerMeasure ^ (2 * M) := by
            gcongr
    have h2ge : ‖aeval ξ R₂‖ ≤ ‖aeval ξ R₁ + Complex.I * aeval ξ R₂‖ := by
      rw [hnorm]; linarith [norm_nonneg (aeval ξ R₂)]
    calc (1 : ℝ) ≤ ‖aeval ξ R₂‖ * (A ^ (p.natDegree - 1) * (toC p).mahlerMeasure ^ M) := hlio
      _ ≤ ‖aeval ξ R₁ + Complex.I * aeval ξ R₂‖ *
            ((2 * A) ^ (2 * p.natDegree - 1) * max 1 ‖ξ‖ ^ M * (toC p).mahlerMeasure ^ (2 * M)) :=
          mul_le_mul h2ge hmul_le (by positivity) (norm_nonneg _)
  · let Np : Polynomial ℤ := R₁ * R₁ + R₂ * R₂
    have hN_eval : aeval ξ Np =
        (aeval ξ R₁ + Complex.I * aeval ξ R₂) * (aeval ξ R₁ - Complex.I * aeval ξ R₂) := by
      dsimp [Np]
      simp only [map_add, map_mul]
      ring_nf
      rw [Complex.I_sq]
      ring
    have hN_ne : aeval ξ Np ≠ 0 := by
      rw [hN_eval]
      exact mul_ne_zero hne hconj
    have hN_deg : Np.natDegree ≤ 2 * M := by
      dsimp [Np]
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (Polynomial.natDegree_mul_le).trans (by omega)
      · exact (Polynomial.natDegree_mul_le).trans (by omega)
    have hN_l1 : ∑ i ∈ Finset.range (2 * M + 1), |(Np.coeff i : ℝ)| ≤ 2 * A ^ 2 := by
      have htri : ∑ i ∈ Finset.range (2 * M + 1), |(Np.coeff i : ℝ)| ≤
          (∑ i ∈ Finset.range (M + M + 1), |((R₁ * R₁).coeff i : ℝ)|) +
            (∑ i ∈ Finset.range (M + M + 1), |((R₂ * R₂).coeff i : ℝ)|) := by
        rw [show 2 * M = M + M by omega, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        dsimp [Np]
        rw [Polynomial.coeff_add, Int.cast_add]
        exact abs_add_le _ _
      have h1 := l1_mul_le R₁ R₁ hM₁ hM₁
      have h2 := l1_mul_le R₂ R₂ hM₂ hM₂
      have hsq1 : (∑ i ∈ Finset.range (M + 1), |(R₁.coeff i : ℝ)|) *
          (∑ i ∈ Finset.range (M + 1), |(R₁.coeff i : ℝ)|) ≤ A ^ 2 := by
        rw [sq]
        exact mul_le_mul hA₁ hA₁ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by linarith)
      have hsq2 : (∑ i ∈ Finset.range (M + 1), |(R₂.coeff i : ℝ)|) *
          (∑ i ∈ Finset.range (M + 1), |(R₂.coeff i : ℝ)|) ≤ A ^ 2 := by
        rw [sq]
        exact mul_le_mul hA₂ hA₂ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by linarith)
      linarith
    have hlio := liouville_mahler hp hn hξ hN_ne hN_deg hN_l1
    rw [hN_eval, norm_mul] at hlio
    have hconj_le : ‖aeval ξ R₁ - Complex.I * aeval ξ R₂‖ ≤ (2 * A) * max 1 ‖ξ‖ ^ M := by
      have h1 := norm_aeval_le_l1 R₁ hM₁ hA₁ ξ
      have h2 := norm_aeval_le_l1 R₂ hM₂ hA₂ ξ
      calc ‖aeval ξ R₁ - Complex.I * aeval ξ R₂‖
          ≤ ‖aeval ξ R₁‖ + ‖Complex.I * aeval ξ R₂‖ := norm_sub_le _ _
        _ = ‖aeval ξ R₁‖ + ‖aeval ξ R₂‖ := by rw [norm_mul, Complex.norm_I, one_mul]
        _ ≤ A * max 1 ‖ξ‖ ^ M + A * max 1 ‖ξ‖ ^ M := add_le_add h1 h2
        _ = (2 * A) * max 1 ‖ξ‖ ^ M := by ring
    have hpow_le : (2 * A) * (2 * A ^ 2) ^ (p.natDegree - 1) ≤ (2 * A) ^ (2 * p.natDegree - 1) := by
      have h2A2 : 2 * A ^ 2 ≤ (2 * A) ^ 2 := by nlinarith
      have h1 : (2 * A ^ 2) ^ (p.natDegree - 1) ≤ ((2 * A) ^ 2) ^ (p.natDegree - 1) :=
        pow_le_pow_left₀ (by positivity) h2A2 _
      have hexp : 1 + 2 * (p.natDegree - 1) = 2 * p.natDegree - 1 := by omega
      calc (2 * A) * (2 * A ^ 2) ^ (p.natDegree - 1)
          ≤ (2 * A) * ((2 * A) ^ 2) ^ (p.natDegree - 1) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (2 * A) ^ (1 + 2 * (p.natDegree - 1)) := by rw [← pow_mul, pow_add, pow_one]
        _ = (2 * A) ^ (2 * p.natDegree - 1) := by rw [hexp]
    calc (1 : ℝ)
        ≤ ‖aeval ξ R₁ + Complex.I * aeval ξ R₂‖ * ‖aeval ξ R₁ - Complex.I * aeval ξ R₂‖ *
            ((2 * A ^ 2) ^ (p.natDegree - 1) * (toC p).mahlerMeasure ^ (2 * M)) := hlio
      _ ≤ ‖aeval ξ R₁ + Complex.I * aeval ξ R₂‖ * ((2 * A) * max 1 ‖ξ‖ ^ M) *
            ((2 * A ^ 2) ^ (p.natDegree - 1) * (toC p).mahlerMeasure ^ (2 * M)) := by gcongr
      _ = ‖aeval ξ R₁ + Complex.I * aeval ξ R₂‖ *
            (((2 * A) * (2 * A ^ 2) ^ (p.natDegree - 1)) * max 1 ‖ξ‖ ^ M *
              (toC p).mahlerMeasure ^ (2 * M)) := by ring
      _ ≤ ‖aeval ξ R₁ + Complex.I * aeval ξ R₂‖ *
            ((2 * A) ^ (2 * p.natDegree - 1) * max 1 ‖ξ‖ ^ M *
              (toC p).mahlerMeasure ^ (2 * M)) := by gcongr

private theorem eq_zero_of_aeval_eq_zero {p R : Polynomial ℤ} (hp : Irreducible p)
    (hn : p.natDegree ≠ 0) {ξ : ℂ} (hξ : aeval ξ p = 0) (hR : aeval ξ R = 0)
    (hdeg : R.natDegree < p.natDegree) : R = 0 := by
  by_contra hR0
  have hq : Irreducible (p.map (Int.castRingHom ℚ)) :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast (hp.isPrimitive hn)).mp hp
  have hev : ∀ (q : Polynomial ℤ) (z : ℂ), aeval z (q.map (Int.castRingHom ℚ)) = aeval z q :=
    fun q z => aeval_map_algebraMap ℚ z q
  have hRq : R.map (Int.castRingHom ℚ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hR0
  by_cases hdvd : p.map (Int.castRingHom ℚ) ∣ R.map (Int.castRingHom ℚ)
  · have h1 := natDegree_le_of_dvd hdvd hRq
    rw [natDegree_map_eq_of_injective Int.cast_injective,
      natDegree_map_eq_of_injective Int.cast_injective] at h1
    omega
  · obtain ⟨u, v, huv⟩ := (hq.coprime_iff_not_dvd).mpr hdvd
    have := congrArg (aeval ξ) huv
    rw [map_add, map_mul, map_mul, hev p ξ, hev R ξ, hξ, hR, mul_zero, mul_zero, add_zero,
      map_one] at this
    exact zero_ne_one this

private theorem l1_le_two_pow_mul_mahler (p : Polynomial ℤ) :
    ∑ i ∈ Finset.range (p.natDegree + 1), |(p.coeff i : ℝ)| ≤
      (2 : ℝ) ^ p.natDegree * (toC p).mahlerMeasure := by
  calc ∑ i ∈ Finset.range (p.natDegree + 1), |(p.coeff i : ℝ)|
      ≤ ∑ i ∈ Finset.range (p.natDegree + 1),
          ((p.natDegree.choose i : ℕ) : ℝ) * (toC p).mahlerMeasure := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← norm_coeff_toC, ← natDegree_toC]
        exact norm_coeff_le_choose_mul_mahlerMeasure i (toC p)
    _ = (∑ i ∈ Finset.range (p.natDegree + 1), ((p.natDegree.choose i : ℕ) : ℝ)) *
          (toC p).mahlerMeasure := by rw [Finset.sum_mul]
    _ = (2 : ℝ) ^ p.natDegree * (toC p).mahlerMeasure := by
        congr 1
        exact_mod_cast Nat.sum_range_choose p.natDegree

end Liouville

section Siegel

private theorem box_index_bounds {N : ℕ} (hN : 0 < N) {t : ℝ} (h0 : 0 ≤ t) (hN' : t ≤ N) :
    (min (N - 1) ⌊t⌋₊ : ℕ) ≤ t ∧ t ≤ (min (N - 1) ⌊t⌋₊ : ℕ) + 1 := by
  have hfl : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le h0
  have hlt : t < ⌊t⌋₊ + 1 := Nat.lt_floor_add_one t
  rcases le_total ⌊t⌋₊ (N - 1) with h | h
  · rw [min_eq_right h]
    exact ⟨hfl, hlt.le⟩
  · rw [min_eq_left h]
    refine ⟨le_trans (by exact_mod_cast h) hfl, ?_⟩
    have : ((N - 1 : ℕ) : ℝ) + 1 = N := by
      rw [Nat.cast_sub (by omega)]
      simp
    rw [this]
    exact hN'

private theorem dirichlet_box {ι κ : Type*} [Fintype ι] [Fintype κ] (a : ι → κ → ℝ) (z N : ℕ)
    (A : ℝ) (hN : 0 < N) (hcard : N ^ Fintype.card ι < (z + 1) ^ Fintype.card κ)
    (hA : ∀ x : κ → ℕ, (∀ j, x j ≤ z) → ∀ i, |∑ j, a i j * (x j : ℝ)| ≤ A) :
    ∃ x : κ → ℤ, x ≠ 0 ∧ (∀ j, |x j| ≤ z) ∧
      ∀ i, |∑ j, a i j * (x j : ℝ)| ≤ 2 * A / N := by
  classical
  set L : (κ → Fin (z + 1)) → ι → ℝ := fun x i => ∑ j, a i j * ((x j : ℕ) : ℝ) with hL
  have hLA : ∀ x i, |L x i| ≤ A := fun x i =>
    hA (fun j => (x j : ℕ)) (fun j => Nat.lt_succ_iff.mp (x j).isLt) i
  set t : (κ → Fin (z + 1)) → ι → ℝ := fun x i => (L x i + A) * N / (2 * A) with ht
  let φ : (κ → Fin (z + 1)) → (ι → Fin N) := fun x i =>
    ⟨min (N - 1) ⌊t x i⌋₊, lt_of_le_of_lt (min_le_left _ _) (by omega)⟩
  have hc : Fintype.card (ι → Fin N) < Fintype.card (κ → Fin (z + 1)) := by
    simpa using hcard
  obtain ⟨x, y, hxy, hφ⟩ := Fintype.exists_ne_map_eq_of_card_lt φ hc
  refine ⟨fun j => ((x j : ℕ) : ℤ) - ((y j : ℕ) : ℤ), ?_, ?_, ?_⟩
  · intro h
    apply hxy
    funext j
    have := congrFun h j
    simp only [Pi.zero_apply] at this
    exact Fin.ext (by omega)
  · intro j
    have h1 := (x j).isLt
    have h2 := (y j).isLt
    change |((x j : ℕ) : ℤ) - ((y j : ℕ) : ℤ)| ≤ (z : ℤ)
    rw [abs_le]
    constructor <;> omega
  · intro i
    have hdiff : ∑ j, a i j * (((((x j : ℕ) : ℤ) - ((y j : ℕ) : ℤ) : ℤ)) : ℝ) = L x i - L y i := by
      simp only [hL, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      ring
    rw [hdiff]
    have hA0 : 0 ≤ A := (abs_nonneg _).trans (hLA x i)
    rcases hA0.eq_or_lt with hA' | hA'
    · have h1 := hLA x i
      have h2 := hLA y i
      rw [← hA'] at h1 h2 ⊢
      rw [abs_nonpos_iff.mp h1, abs_nonpos_iff.mp h2]
      simp
    · have hNr : (0 : ℝ) < N := by exact_mod_cast hN
      have hrange : ∀ w, 0 ≤ t w i ∧ t w i ≤ N := fun w => by
        have := abs_le.mp (hLA w i)
        simp only [ht]
        constructor
        · apply div_nonneg (mul_nonneg (by linarith) hNr.le) (by linarith)
        · rw [div_le_iff₀ (by linarith)]
          nlinarith
      have hk : (min (N - 1) ⌊t x i⌋₊ : ℕ) = min (N - 1) ⌊t y i⌋₊ := by
        have := congrFun hφ i
        simpa [φ] using this
      obtain ⟨hx1, hx2⟩ := box_index_bounds hN (hrange x).1 (hrange x).2
      obtain ⟨hy1, hy2⟩ := box_index_bounds hN (hrange y).1 (hrange y).2
      rw [hk] at hx1 hx2
      have habs : |t x i - t y i| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith
      have he : L x i - L y i = (t x i - t y i) * (2 * A / N) := by
        simp only [ht]
        field_simp
        ring
      rw [he, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * A / N)]
      calc |t x i - t y i| * (2 * A / N) ≤ 1 * (2 * A / N) := by gcongr
        _ = 2 * A / N := one_mul _

private theorem siegel_int_double {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → κ → ℤ) (R : ℕ) (hR : 1 ≤ R)
    (hcard : Fintype.card κ = 2 * Fintype.card ι) (hpos : 0 < Fintype.card ι)
    (hrow : ∀ i, ∑ j : κ, (a i j).natAbs ≤ R) :
    ∃ x : κ → ℤ, x ≠ 0 ∧ (∀ j, |x j| ≤ (2 * R : ℤ)) ∧ ∀ i, ∑ j : κ, a i j * x j = 0 := by
  let z : ℕ := 2 * R
  let N : ℕ := 2 * z * R + 1
  have hN : 0 < N := by omega
  have hlt_base : N < (z + 1) ^ 2 := by
    dsimp [N, z]
    nlinarith
  have hlt : N ^ Fintype.card ι < (z + 1) ^ Fintype.card κ := by
    rw [hcard, pow_mul]
    exact Nat.pow_lt_pow_left hlt_base hpos.ne'
  have hA : ∀ x : κ → ℕ, (∀ j, x j ≤ z) → ∀ i,
      |∑ j, (a i j : ℝ) * (x j : ℝ)| ≤ (z * R : ℝ) := by
    intro x hx i
    calc |∑ j, (a i j : ℝ) * (x j : ℝ)|
        ≤ ∑ j, |(a i j : ℝ) * (x j : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, ((a i j).natAbs : ℝ) * (z : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hx0 : (0 : ℝ) ≤ (x j : ℝ) := Nat.cast_nonneg _
          rw [abs_mul, abs_of_nonneg hx0, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast hx j) (Nat.cast_nonneg _)
      _ = (∑ j, ((a i j).natAbs : ℝ)) * (z : ℝ) := by rw [Finset.sum_mul]
      _ ≤ (R : ℝ) * (z : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
          exact_mod_cast hrow i
      _ = (z * R : ℝ) := by ring
  obtain ⟨x, hx0, hxz, hxi⟩ := dirichlet_box (fun i j => (a i j : ℝ)) z N (z * R : ℝ) hN hlt hA
  refine ⟨x, hx0, fun j => by simpa [z] using hxz j, fun i => ?_⟩
  have h1 := hxi i
  have hlt1 : 2 * (z * R : ℝ) / (N : ℝ) < 1 := by
    rw [div_lt_one (by exact_mod_cast hN)]
    dsimp [N]
    push_cast
    linarith
  have hsum_cast : (∑ j, (a i j : ℝ) * (x j : ℝ)) = ((∑ j, a i j * x j : ℤ) : ℝ) := by
    push_cast
    rfl
  rw [hsum_cast] at h1
  have habs_lt : |((∑ j, a i j * x j : ℤ) : ℝ)| < 1 := lt_of_le_of_lt h1 hlt1
  have habs_int : |∑ j, a i j * x j| < 1 := by exact_mod_cast habs_lt
  exact Int.abs_lt_one_iff.mp habs_int

end Siegel

section PowReductionAndChebyshev

private lemma pow_reduction_exists (q : Polynomial ℤ) (hd : 1 ≤ q.natDegree) {ξ : ℂ}
    (hξ : aeval ξ q = 0) :
    ∀ n : ℕ, ∃ v : Fin q.natDegree → ℤ,
      (q.leadingCoeff : ℂ) ^ n * ξ ^ n = ∑ ν : Fin q.natDegree, (v ν : ℂ) * ξ ^ (ν : ℕ) ∧
      ∑ ν : Fin q.natDegree, (v ν).natAbs ≤
        (∑ i ∈ Finset.range (q.natDegree + 1), (q.coeff i).natAbs) ^ n := by
  set d := q.natDegree
  set a := q.leadingCoeff
  set q1 := ∑ i ∈ Finset.range (d + 1), (q.coeff i).natAbs
  have ha_le_q1 : a.natAbs ≤ q1 := by
    have hmem : d ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.lt_succ_self d)
    have h1 := Finset.single_le_sum (f := fun i => (q.coeff i).natAbs) (fun _ _ => Nat.zero_le _) hmem
    change (q.coeff d).natAbs ≤ q1 at h1
    exact h1
  have hq_sum_le : ∑ ν : Fin d, (q.coeff ν.1).natAbs ≤ q1 := by
    have h1 : ∑ ν : Fin d, (q.coeff ν.1).natAbs = ∑ i ∈ Finset.range d, (q.coeff i).natAbs :=
      Fin.sum_univ_eq_sum_range (fun i => (q.coeff i).natAbs) d
    rw [h1]
    dsimp [q1]
    rw [Finset.sum_range_succ]
    omega
  have ha_pow_d : (a : ℂ) * ξ ^ d = -(∑ ν : Fin d, (q.coeff ν.1 : ℂ) * ξ ^ (ν : ℕ)) := by
    have h0 := hξ
    rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self d), Finset.sum_range_succ] at h0
    have hsum : ∑ i ∈ Finset.range d, q.coeff i • ξ ^ i = ∑ ν : Fin d, (q.coeff ν.1 : ℂ) * ξ ^ (ν : ℕ) := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => q.coeff i • ξ ^ i) d]
      refine Finset.sum_congr rfl fun ν _ => by rw [zsmul_eq_mul]
    rw [hsum, zsmul_eq_mul] at h0
    change (∑ ν : Fin d, (q.coeff ν.1 : ℂ) * ξ ^ (ν : ℕ)) + (a : ℂ) * ξ ^ d = 0 at h0
    exact eq_neg_of_add_eq_zero_right h0
  intro n
  induction n with
  | zero =>
    refine ⟨fun ν => if ν.1 = 0 then 1 else 0, ?_, ?_⟩
    · simp only [pow_zero, mul_one]
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp
      · intro ν _ hne
        have h0 : ν.1 ≠ 0 := fun h => hne (Fin.ext h)
        simp [h0]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [pow_zero, Finset.sum_eq_single ⟨0, by omega⟩]
      · simp
      · intro ν _ hne
        have h0 : ν.1 ≠ 0 := fun h => hne (Fin.ext h)
        simp [h0]
      · intro h; exact absurd (Finset.mem_univ _) h
  | succ n ih =>
    obtain ⟨v, hv_eq, hv_bound⟩ := ih
    let last : Fin d := ⟨d - 1, by omega⟩
    let v' : Fin d → ℤ := fun ν =>
      (if h : 0 < ν.1 then a * v ⟨ν.1 - 1, by omega⟩ else 0) - v last * q.coeff ν.1
    refine ⟨v', ?_, ?_⟩
    · have hmul : (a : ℂ) ^ (n + 1) * ξ ^ (n + 1) = (a : ℂ) * ξ * ((a : ℂ) ^ n * ξ ^ n) := by
        rw [pow_succ, pow_succ]; ring
      rw [hmul, hv_eq, Finset.mul_sum]
      have hsplit : ∑ ν : Fin d, (a : ℂ) * ξ * ((v ν : ℂ) * ξ ^ (ν : ℕ)) =
          (∑ ν ∈ (Finset.univ : Finset (Fin d)).erase last, (a : ℂ) * (v ν : ℂ) * ξ ^ (ν.1 + 1)) +
          (v last : ℂ) * ((a : ℂ) * ξ ^ d) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last), add_comm]
        congr 1
        · refine Finset.sum_congr rfl fun ν _ => by rw [pow_succ]; ring
        · have hlast : last.1 + 1 = d := by dsimp [last]; omega
          rw [show (a : ℂ) * ξ * ((v last : ℂ) * ξ ^ (last : ℕ)) = (v last : ℂ) * ((a : ℂ) * (ξ ^ (last : ℕ) * ξ)) by ring,
            ← pow_succ, hlast]
      rw [hsplit, ha_pow_d, mul_neg, Finset.mul_sum]
      have hshift : ∑ ν ∈ (Finset.univ : Finset (Fin d)).erase last, (a : ℂ) * (v ν : ℂ) * ξ ^ (ν.1 + 1) =
          ∑ ν : Fin d, (if h : 0 < ν.1 then (a : ℂ) * (v ⟨ν.1 - 1, by omega⟩ : ℂ) else 0) * ξ ^ (ν : ℕ) := by
        symm
        rw [← Finset.sum_filter_of_ne (p := fun ν : Fin d => 0 < ν.1)]
        · refine Finset.sum_bij (fun ν hν => ⟨ν.1 - 1, by have := (Finset.mem_filter.mp hν).2; omega⟩) ?_ ?_ ?_ ?_
          · intro ν hν
            have h1 := (Finset.mem_filter.mp hν).2
            exact Finset.mem_erase.mpr ⟨fun heq => by have := congrArg Fin.val heq; dsimp [last] at this; omega, Finset.mem_univ _⟩
          · intro ν₁ hν₁ ν₂ hν₂ h
            have h1 := (Finset.mem_filter.mp hν₁).2
            have h2 := (Finset.mem_filter.mp hν₂).2
            have hv := congrArg Fin.val h
            dsimp at hv
            exact Fin.ext (by omega)
          · intro μ hμ
            have hne : μ ≠ last := Finset.ne_of_mem_erase hμ
            have hlt : μ.1 + 1 < d := by
              have hne_val : μ.1 ≠ d - 1 := fun h => hne (Fin.ext (by simpa [last] using h))
              have hμlt : μ.1 < d := μ.isLt
              omega
            refine ⟨⟨μ.1 + 1, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp)⟩
          · intro ν hν
            have h1 := (Finset.mem_filter.mp hν).2
            rw [dif_pos h1]
            congr 1
            have : ν.1 - 1 + 1 = ν.1 := by omega
            rw [this]
        · intro ν _ hne
          by_contra hnot
          rw [dif_neg hnot, zero_mul] at hne
          exact hne rfl
      rw [hshift, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ν _ => ?_
      dsimp only [v']
      split_ifs <;> push_cast <;> ring
    · have htri : ∑ ν : Fin d, (v' ν).natAbs ≤
          (∑ ν : Fin d, (if h : 0 < ν.1 then a.natAbs * (v ⟨ν.1 - 1, by omega⟩).natAbs else 0)) +
          (v last).natAbs * ∑ ν : Fin d, (q.coeff ν.1).natAbs := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun ν _ => ?_
        dsimp only [v']
        have h1 : ((if h : 0 < ν.1 then a * v ⟨ν.1 - 1, by omega⟩ else 0) - v last * q.coeff ν.1).natAbs ≤
            (if h : 0 < ν.1 then a * v ⟨ν.1 - 1, by omega⟩ else 0).natAbs + (v last * q.coeff ν.1).natAbs :=
          Int.natAbs_sub_le _ _
        refine h1.trans ?_
        rw [Int.natAbs_mul]
        split_ifs
        · rw [Int.natAbs_mul]
        · simp
      have hshift_nat : ∑ ν : Fin d, (if h : 0 < ν.1 then a.natAbs * (v ⟨ν.1 - 1, by omega⟩).natAbs else 0) =
          a.natAbs * ∑ ν ∈ (Finset.univ : Finset (Fin d)).erase last, (v ν).natAbs := by
        rw [Finset.mul_sum, ← Finset.sum_filter_of_ne (p := fun ν : Fin d => 0 < ν.1)]
        · refine Finset.sum_bij (fun ν hν => ⟨ν.1 - 1, by have := (Finset.mem_filter.mp hν).2; omega⟩) ?_ ?_ ?_ ?_
          · intro ν hν
            have h1 := (Finset.mem_filter.mp hν).2
            exact Finset.mem_erase.mpr ⟨fun heq => by have := congrArg Fin.val heq; dsimp [last] at this; omega, Finset.mem_univ _⟩
          · intro ν₁ hν₁ ν₂ hν₂ h
            have h1 := (Finset.mem_filter.mp hν₁).2
            have h2 := (Finset.mem_filter.mp hν₂).2
            have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)
          · intro μ hμ
            have hne : μ ≠ last := Finset.ne_of_mem_erase hμ
            have hlt : μ.1 + 1 < d := by
              have hne_val : μ.1 ≠ d - 1 := fun h => hne (Fin.ext (by simpa [last] using h))
              have hμlt : μ.1 < d := μ.isLt
              omega
            refine ⟨⟨μ.1 + 1, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp)⟩
          · intro ν hν; rw [dif_pos (Finset.mem_filter.mp hν).2]
        · intro ν _ hne
          by_contra hnot
          rw [dif_neg hnot] at hne
          exact hne rfl
      rw [hshift_nat] at htri
      have hsum_split : (∑ ν ∈ (Finset.univ : Finset (Fin d)).erase last, (v ν).natAbs) + (v last).natAbs =
          ∑ ν : Fin d, (v ν).natAbs := by
        rw [add_comm]
        exact Finset.add_sum_erase Finset.univ (fun ν => (v ν).natAbs) (Finset.mem_univ last)
      calc ∑ ν : Fin d, (v' ν).natAbs
          ≤ a.natAbs * (∑ ν ∈ (Finset.univ : Finset (Fin d)).erase last, (v ν).natAbs) +
              (v last).natAbs * (∑ ν : Fin d, (q.coeff ν.1).natAbs) := htri
        _ ≤ q1 * (∑ ν ∈ (Finset.univ : Finset (Fin d)).erase last, (v ν).natAbs) +
              (v last).natAbs * q1 :=
            Nat.add_le_add (Nat.mul_le_mul_right _ ha_le_q1) (Nat.mul_le_mul_left _ hq_sum_le)
        _ = q1 * ((∑ ν ∈ (Finset.univ : Finset (Fin d)).erase last, (v ν).natAbs) + (v last).natAbs) := by ring
        _ = q1 * ∑ ν : Fin d, (v ν).natAbs := by rw [hsum_split]
        _ ≤ q1 * q1 ^ n := Nat.mul_le_mul_left q1 hv_bound
        _ = q1 ^ (n + 1) := by rw [pow_succ, mul_comm]

private lemma pow_reduction_uniform (q : Polynomial ℤ) (hd : 1 ≤ q.natDegree) {ξ : ℂ}
    (hξ : aeval ξ q = 0) (S : ℕ) {n : ℕ} (hn : n ≤ S) :
    ∃ w : Fin q.natDegree → ℤ,
      (q.leadingCoeff : ℂ) ^ S * ξ ^ n = ∑ ν : Fin q.natDegree, (w ν : ℂ) * ξ ^ (ν : ℕ) ∧
      ∑ ν : Fin q.natDegree, (w ν).natAbs ≤
        (∑ i ∈ Finset.range (q.natDegree + 1), (q.coeff i).natAbs) ^ S := by
  obtain ⟨v, hv_eq, hv_b⟩ := pow_reduction_exists q hd hξ n
  set q1 := ∑ i ∈ Finset.range (q.natDegree + 1), (q.coeff i).natAbs
  have ha_le : q.leadingCoeff.natAbs ≤ q1 := by
    have hmem : q.natDegree ∈ Finset.range (q.natDegree + 1) := Finset.mem_range.mpr (Nat.lt_succ_self _)
    have h1 := Finset.single_le_sum (f := fun i => (q.coeff i).natAbs) (fun _ _ => Nat.zero_le _) hmem
    change (q.coeff q.natDegree).natAbs ≤ q1 at h1
    exact h1
  refine ⟨fun ν => q.leadingCoeff ^ (S - n) * v ν, ?_, ?_⟩
  · have hpow : (q.leadingCoeff : ℂ) ^ S = (q.leadingCoeff : ℂ) ^ (S - n) * (q.leadingCoeff : ℂ) ^ n := by
      rw [← pow_add, Nat.sub_add_cancel hn]
    rw [hpow, mul_assoc, hv_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => by push_cast; ring
  · calc ∑ ν : Fin q.natDegree, (q.leadingCoeff ^ (S - n) * v ν).natAbs
        = q.leadingCoeff.natAbs ^ (S - n) * ∑ ν : Fin q.natDegree, (v ν).natAbs := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ν _ => by rw [Int.natAbs_mul, Int.natAbs_pow]
      _ ≤ q1 ^ (S - n) * q1 ^ n :=
          Nat.mul_le_mul (Nat.pow_le_pow_left ha_le _) hv_b
      _ = q1 ^ S := by rw [← pow_add, Nat.sub_add_cancel hn]

private lemma log_lcmUpto_le_two_mul {B : ℕ} (hB : 100000 ≤ B) :
    Real.log (Nat.lcmUpto B : ℝ) ≤ 2 * (B : ℝ) := by
  rw [← Chebyshev.psi_eq_log_lcmUpto]
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (by omega : 1 ≤ B)
  have hpsi := Chebyshev.psi_le hB1
  have hlog4 : Real.log 4 < 7 / 5 := by
    have h4 : (4 : ℝ) < Real.exp (7 / 5) := by
      have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
      have hpow : (4 : ℝ) ^ 5 < (Real.exp (7 / 5)) ^ 5 := by
        rw [← Real.exp_nat_mul]
        have h7 : (Real.exp 1) ^ 7 = Real.exp 7 := by rw [← Real.exp_nat_mul]; norm_num
        rw [show (5 : ℕ) * (7 / 5 : ℝ) = 7 by norm_num, ← h7]
        have h27 : (2.71 : ℝ) ^ 7 < (Real.exp 1) ^ 7 :=
          pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
        linarith [show (4 : ℝ) ^ 5 < (2.71 : ℝ) ^ 7 by norm_num]
      exact lt_of_pow_lt_pow_left₀ 5 (Real.exp_pos _).le hpow
    calc Real.log 4 < Real.log (Real.exp (7 / 5)) := Real.log_lt_log (by norm_num) h4
      _ = 7 / 5 := Real.log_exp _
  have hlogB : Real.log (B : ℝ) ≤ (B : ℝ) ^ ((1 : ℝ) / 4) * 4 := by
    have h1 := Real.log_le_rpow_div (x := (B : ℝ)) (ε := 1 / 4) (by linarith) (by norm_num)
    linarith
  have hsqrt : 2 * Real.sqrt (B : ℝ) * Real.log (B : ℝ) ≤ (3 / 5 : ℝ) * (B : ℝ) := by
    have hB_pos : (0 : ℝ) < (B : ℝ) := by linarith
    have hB100k : (100000 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    have h14 : (14 : ℝ) ≤ (B : ℝ) ^ ((1 : ℝ) / 4) := by
      have : (14 : ℝ) ^ 4 ≤ ((B : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 := by
        rw [← Real.rpow_natCast ((B : ℝ) ^ ((1 : ℝ) / 4)) 4, ← Real.rpow_mul hB_pos.le]
        norm_num
        linarith
      exact le_of_pow_le_pow_left₀ (by norm_num) (Real.rpow_nonneg hB_pos.le _) this
    have hB_eq : (B : ℝ) = Real.sqrt (B : ℝ) * ((B : ℝ) ^ ((1 : ℝ) / 4) * (B : ℝ) ^ ((1 : ℝ) / 4)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hB_pos, ← Real.rpow_add hB_pos]
      norm_num
    have hprod : 8 * Real.sqrt (B : ℝ) * (B : ℝ) ^ ((1 : ℝ) / 4) ≤ (3 / 5 : ℝ) * (B : ℝ) := by
      have hsq : 0 ≤ Real.sqrt (B : ℝ) * (B : ℝ) ^ ((1 : ℝ) / 4) := by positivity
      conv_rhs => rw [hB_eq]
      nlinarith
    calc 2 * Real.sqrt (B : ℝ) * Real.log (B : ℝ)
        ≤ 2 * Real.sqrt (B : ℝ) * ((B : ℝ) ^ ((1 : ℝ) / 4) * 4) := by gcongr
      _ = 8 * Real.sqrt (B : ℝ) * (B : ℝ) ^ ((1 : ℝ) / 4) := by ring
      _ ≤ (3 / 5 : ℝ) * (B : ℝ) := hprod
  nlinarith

private lemma pow_sub_pow_complex {a b : ℂ} {R : ℝ} (hR : 1 ≤ R) (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) :
    ∀ n : ℕ, ‖a ^ n - b ^ n‖ ≤ (n : ℝ) * R ^ n * ‖a - b‖
  | 0 => by simp
  | n + 1 => by
    have ih := pow_sub_pow_complex hR ha hb n
    have hR0 : 0 ≤ R := by linarith
    have hsplit : a ^ (n + 1) - b ^ (n + 1) = (a - b) * a ^ n + b * (a ^ n - b ^ n) := by ring
    rw [hsplit]
    have h1 : ‖(a - b) * a ^ n‖ ≤ R ^ (n + 1) * ‖a - b‖ := by
      rw [norm_mul, norm_pow]
      have han : ‖a‖ ^ n ≤ R ^ (n + 1) :=
        (pow_le_pow_left₀ (norm_nonneg a) ha n).trans (by rw [pow_succ]; nlinarith [pow_nonneg hR0 n])
      calc ‖a - b‖ * ‖a‖ ^ n ≤ ‖a - b‖ * R ^ (n + 1) := mul_le_mul_of_nonneg_left han (norm_nonneg _)
        _ = R ^ (n + 1) * ‖a - b‖ := mul_comm _ _
    have h2 : ‖b * (a ^ n - b ^ n)‖ ≤ (n : ℝ) * R ^ (n + 1) * ‖a - b‖ := by
      rw [norm_mul]
      calc ‖b‖ * ‖a ^ n - b ^ n‖ ≤ R * ((n : ℝ) * R ^ n * ‖a - b‖) :=
            mul_le_mul hb ih (norm_nonneg _) hR0
        _ = (n : ℝ) * R ^ (n + 1) * ‖a - b‖ := by rw [pow_succ]; ring
    have htri := norm_add_le ((a - b) * a ^ n) (b * (a ^ n - b ^ n))
    push_cast
    linarith

end PowReductionAndChebyshev

section Auxiliary

private noncomputable def diskFinset (R : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(R : ℤ)) (R : ℤ) ×ˢ Finset.Icc (-(R : ℤ)) (R : ℤ)).filter
    (fun p => p.1 ^ 2 + p.2 ^ 2 ≤ (R : ℤ) ^ 2)

private def gaussPt (p : ℤ × ℤ) : ℂ :=
  (p.1 : ℂ) + (p.2 : ℂ) * Complex.I

private lemma norm_gaussPt_le_of_mem {R : ℕ} {p : ℤ × ℤ} (hp : p ∈ diskFinset R) :
    ‖gaussPt p‖ ≤ (R : ℝ) := by
  have hle : p.1 ^ 2 + p.2 ^ 2 ≤ (R : ℤ) ^ 2 := (Finset.mem_filter.mp hp).2
  have hle_r : (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ (R : ℝ) ^ 2 := by exact_mod_cast hle
  have hsq : ‖gaussPt p‖ ^ 2 = (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
    rw [gaussPt, Complex.sq_norm, Complex.normSq_apply]
    simp [sq]
  nlinarith [norm_nonneg (gaussPt p), Nat.cast_nonneg (α := ℝ) R]

private lemma gaussPt_injective : Function.Injective gaussPt := by
  intro p q hpq
  have hre := congrArg Complex.re hpq
  have him := congrArg Complex.im hpq
  simp [gaussPt] at hre him
  exact Prod.ext (by exact_mod_cast hre) (by exact_mod_cast him)

private lemma aeval_complex_eq_eval (P : Polynomial ℂ) (w : ℂ) :
    Polynomial.aeval w P = P.eval w := by
  rw [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id]

private lemma differentiable_aeval_poly (P : Polynomial ℂ) :
    Differentiable ℂ (fun w : ℂ => Polynomial.aeval w P) := by
  have : (fun w : ℂ => Polynomial.aeval w P) = fun w => P.eval w :=
    funext (aeval_complex_eq_eval P)
  rw [this]
  exact P.differentiable

private lemma analyticAt_fun_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {z : ℂ}
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) z) :
    AnalyticAt ℂ (fun w => ∑ i ∈ s, f i w) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) z)
  | insert a t ha ih =>
    have hfun : (fun w => ∑ i ∈ insert a t, f i w) = fun w => f a w + ∑ i ∈ t, f i w := by
      ext w; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma iteratedDeriv_aeval_poly (P : Polynomial ℂ) (s : ℕ) (z : ℂ) :
    iteratedDeriv s (fun w => Polynomial.aeval w P) z =
      Polynomial.aeval z (Polynomial.derivative^[s] P) := by
  induction s generalizing P with
  | zero => simp
  | succ s ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply]
    have hderiv : deriv (fun w : ℂ => Polynomial.aeval w P) =
        fun w => Polynomial.aeval w (Polynomial.derivative P) := by
      ext w
      have hfun : (fun w : ℂ => Polynomial.aeval w P) = fun w => P.eval w :=
        funext (aeval_complex_eq_eval P)
      rw [hfun, Polynomial.deriv, aeval_complex_eq_eval]
    rw [hderiv, ih]

private lemma iteratedDeriv_mul_of_analyticAt {f g : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) (n : ℕ) :
    iteratedDeriv n (fun w => f w * g w) z =
      ∑ r ∈ Finset.range (n + 1),
        (n.choose r : ℂ) * iteratedDeriv r f z * iteratedDeriv (n - r) g z := by
  have hfn : ContDiffAt ℂ (n : ℕ∞) f z := hf.contDiffAt.of_le le_top
  have hgn : ContDiffAt ℂ (n : ℕ∞) g z := hg.contDiffAt.of_le le_top
  change iteratedDeriv n (f * g) z = _
  simpa [mul_assoc] using iteratedDeriv_mul hfn hgn

private lemma iteratedDeriv_pow_zero_mul {φ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ 0) (n : ℕ) :
    iteratedDeriv n (fun z : ℂ => z ^ n * φ z) 0 = (n.factorial : ℂ) * φ 0 := by
  have hpow : AnalyticAt ℂ (fun z : ℂ => z ^ n) 0 := by fun_prop
  rw [iteratedDeriv_mul_of_analyticAt hpow hφ n]
  rw [Finset.sum_eq_single n]
  · simp [iteratedDeriv_pow, Nat.descFactorial_self]
  · intro r hr hne
    have hlt : r < n := by
      have := Finset.mem_range.mp hr
      omega
    have h0 : iteratedDeriv r (fun z : ℂ => z ^ n) 0 = 0 := by
      have hfun : (fun z : ℂ => z ^ n) = fun z => Polynomial.aeval z (Polynomial.X ^ n : Polynomial ℂ) := by
        ext z; simp
      rw [hfun, iteratedDeriv_aeval_poly]
      have hderiv : ∀ k m : ℕ, k < m →
          Polynomial.aeval (0 : ℂ) (Polynomial.derivative^[k] (Polynomial.X ^ m : Polynomial ℂ)) = 0 := by
        intro k
        induction k with
        | zero =>
          intro m hm
          simp [zero_pow (by omega : m ≠ 0)]
        | succ k ih =>
          intro m hm
          rw [Function.iterate_succ_apply]
          have hd : Polynomial.derivative (Polynomial.X ^ m : Polynomial ℂ) =
              (m : ℂ) • (Polynomial.X ^ (m - 1) : Polynomial ℂ) := by
            rw [Polynomial.derivative_X_pow]
            ext i
            simp
          have hlin : ∀ (c : ℂ) (p : Polynomial ℂ) (t : ℕ),
              Polynomial.derivative^[t] (c • p) = c • (Polynomial.derivative^[t] p) := by
            intro c p t
            induction t with
            | zero => rfl
            | succ t iht => rw [Function.iterate_succ_apply', iht, Polynomial.derivative_smul, Function.iterate_succ_apply']
          rw [hd, hlin, map_smul, ih (m - 1) (by omega), smul_zero]
      exact hderiv r n hlt
    rw [h0, mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) h

private lemma poly_eq_zero_of_disk_roots {Q : Polynomial ℂ} {R : ℕ}
    (hdeg : Q.natDegree < (diskFinset R).card)
    (hzero : ∀ p ∈ diskFinset R, Polynomial.aeval (gaussPt p) Q = 0) :
    Q = 0 := by
  by_contra hQ
  let S : Finset ℂ := (diskFinset R).image gaussPt
  have hcard : S.card = (diskFinset R).card :=
    Finset.card_image_of_injective _ gaussPt_injective
  have hsub : S.val ⊆ Q.roots := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨p, hp, rfl⟩
    rw [Polynomial.mem_roots hQ, Polynomial.IsRoot]
    have := hzero p hp
    rwa [aeval_complex_eq_eval] at this
  have hle : S.val ≤ Q.roots := (Multiset.le_iff_subset S.nodup).mpr hsub
  have h1 : S.card ≤ Q.roots.card := Multiset.card_le_card hle
  have h2 : Q.roots.card ≤ Q.natDegree := Polynomial.card_roots' Q
  omega

private theorem zero_estimate_aux
    {E₀ E₁ : ℂ → ℂ} {c : ℕ → ℕ → ℤ} {ω : ℝ} {ξ : ℂ}
    (hω_pos : 0 < ω) (hξ_ne : ξ ≠ 0)
    (hE₀_diff : Differentiable ℂ E₀) (hE₁_diff : Differentiable ℂ E₁)
    (hE₀_ne : E₀ 0 ≠ 0)
    (hderiv : ∀ l s : ℕ, iteratedDeriv s (fun z => (E₁ z / E₀ z) ^ l) 0 = (c l s : ℂ) * (2 * (ω : ℂ)) ^ s)
    (hc0 : c 1 0 = 1) (hc1 : c 1 1 = 0) (hc2 : c 1 2 = 4)
    {K L' B S₀ R : ℕ} (hS₀ : 2 * L' ≤ S₀) (hR_card : K + B ≤ (diskFinset R).card)
    {P : Fin K → Polynomial ℂ} (hP_lin : LinearIndependent ℂ P)
    (hP_deg : ∀ k : Fin K, (P k).natDegree < K + B)
    (coeff : Fin K → Fin L' → ℂ)
    (hvan : ∀ p ∈ diskFinset R, ∀ s < S₀,
      ∑ k : Fin K, ∑ l : Fin L', coeff k l *
        ∑ r ∈ Finset.range (s + 1),
          (s.choose r : ℂ) * Polynomial.aeval (gaussPt p) (Polynomial.derivative^[r] (P k)) *
            ((c l.1 (s - r) : ℂ) * (2 * ξ) ^ (s - r)) = 0) :
    ∀ k l, coeff k l = 0 := by
  let A : Fin L' → Polynomial ℂ := fun l => ∑ k : Fin K, coeff k l • P k
  have hA_deg : 0 < K + B → ∀ l, (A l).natDegree < K + B := by
    intro hKB_pos l
    have hle : (A l).natDegree ≤ K + B - 1 := by
      dsimp [A]
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
      exact (Polynomial.natDegree_smul_le _ _).trans (Nat.le_sub_one_of_lt (hP_deg k))
    omega
  have hQs_zero : ∀ s < S₀,
      ∑ l : Fin L', ∑ r ∈ Finset.range (s + 1),
        ((s.choose r : ℂ) * ((c l.1 (s - r) : ℂ) * (2 * ξ) ^ (s - r))) •
          (Polynomial.derivative^[r] (A l)) = (0 : Polynomial ℂ) := by
    intro s hs
    set Qs : Polynomial ℂ :=
      ∑ l : Fin L', ∑ r ∈ Finset.range (s + 1),
        ((s.choose r : ℂ) * ((c l.1 (s - r) : ℂ) * (2 * ξ) ^ (s - r))) •
          (Polynomial.derivative^[r] (A l))
    apply poly_eq_zero_of_disk_roots (R := R)
    · by_cases hKB : K + B = 0
      · have hK0 : K = 0 := by omega
        subst hK0
        have hA0 : ∀ l, A l = 0 := fun l => by simp [A]
        have hQs0 : Qs = 0 := by
          dsimp [Qs]
          refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun r _ => ?_
          rw [hA0 l]
          have : ∀ n, Polynomial.derivative^[n] (0 : Polynomial ℂ) = 0 := fun n => by
            induction n with
            | zero => rfl
            | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero]
          rw [this, smul_zero]
        rw [hQs0, Polynomial.natDegree_zero]
        have h0mem : (0, 0) ∈ diskFinset R := by simp [diskFinset]
        exact Finset.card_pos.mpr ⟨(0, 0), h0mem⟩
      · have hKB_pos : 0 < K + B := by omega
        have hQdeg : Qs.natDegree ≤ K + B - 1 := by
          dsimp [Qs]
          refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun l _ => ?_
          refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun r _ => ?_
          refine (Polynomial.natDegree_smul_le _ _).trans ?_
          have hd_le : ∀ n (p : Polynomial ℂ), (Polynomial.derivative^[n] p).natDegree ≤ p.natDegree := by
            intro n
            induction n with
            | zero => intro p; exact le_rfl
            | succ n ih =>
              intro p
              rw [Function.iterate_succ_apply']
              exact (Polynomial.natDegree_derivative_le (Polynomial.derivative^[n] p)).trans ((Nat.sub_le _ 1).trans (ih p))
          exact (hd_le r (A l)).trans (Nat.le_sub_one_of_lt (hA_deg hKB_pos l))
        omega
    · intro p hp
      have hderiv_lin : ∀ (r : ℕ) (l : Fin L'),
          Polynomial.derivative^[r] (A l) = ∑ k : Fin K, coeff k l • (Polynomial.derivative^[r] (P k)) := by
        intro r l
        induction r with
        | zero => rfl
        | succ r ih =>
          rw [Function.iterate_succ_apply', ih, map_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Polynomial.derivative_smul, Function.iterate_succ_apply']
      have heval : Polynomial.aeval (gaussPt p) Qs =
          ∑ k : Fin K, ∑ l : Fin L', coeff k l *
            ∑ r ∈ Finset.range (s + 1),
              (s.choose r : ℂ) * Polynomial.aeval (gaussPt p) (Polynomial.derivative^[r] (P k)) *
                ((c l.1 (s - r) : ℂ) * (2 * ξ) ^ (s - r)) := by
        dsimp [Qs]
        simp only [Polynomial.eval_finsetSum, Polynomial.eval_smul, smul_eq_mul, hderiv_lin, Finset.mul_sum]
        trans ∑ l : Fin L', ∑ k : Fin K, ∑ r ∈ Finset.range (s + 1),
            (s.choose r : ℂ) * ((c l.1 (s - r) : ℂ) * (2 * ξ) ^ (s - r)) *
              (coeff k l * Polynomial.eval (gaussPt p) (Polynomial.derivative^[r] (P k)))
        · refine Finset.sum_congr rfl fun l _ => ?_
          exact Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
            Finset.sum_congr rfl fun r _ => by ring
      rw [heval]
      exact hvan p hp s hs
  have hA_zero : ∀ l : Fin L', A l = 0 := by
    by_contra hne_all
    push_neg at hne_all
    obtain ⟨l₀, hl₀⟩ := hne_all
    let S_nz : Finset (Fin L') := Finset.univ.filter (fun l => A l ≠ 0)
    have hSnz_ne : S_nz.Nonempty := ⟨l₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl₀⟩⟩
    obtain ⟨l₁, hl₁_mem, hl₁_max⟩ := Finset.exists_mem_eq_sup S_nz hSnz_ne (fun l => (A l).natDegree)
    let D : ℕ := (A l₁).natDegree
    have hAl₁_ne : A l₁ ≠ 0 := (Finset.mem_filter.mp hl₁_mem).2
    have hdeg_le_D : ∀ l : Fin L', (A l).natDegree ≤ D := by
      intro l
      by_cases hl : A l = 0
      · rw [hl, Polynomial.natDegree_zero]; exact Nat.zero_le _
      · have hmem : l ∈ S_nz := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩
        have h1 := Finset.le_sup (f := fun l => (A l).natDegree) hmem
        have h2 : S_nz.sup (fun l => (A l).natDegree) = D := hl₁_max
        omega
    let lam : Fin L' → ℂ := fun l => (A l).coeff D
    have hlam_l₁ : lam l₁ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hAl₁_ne
    have hderiv_coeff_zero : ∀ (l : Fin L') (r : ℕ), 1 ≤ r →
        (Polynomial.derivative^[r] (A l)).coeff D = 0 := by
      intro l r hr
      have hdeg_lt : ∀ (n : ℕ) (p : Polynomial ℂ), 1 ≤ n → p.natDegree ≤ D →
          (Polynomial.derivative^[n] p).coeff D = 0 := by
        intro n
        induction n with
        | zero => intro _ h; omega
        | succ n ih =>
          intro p _ hp
          by_cases hp0 : p = 0
          · subst hp0
            have : ∀ t, Polynomial.derivative^[t] (0 : Polynomial ℂ) = 0 := fun t => by
              induction t with
              | zero => rfl
              | succ t iht => rw [Function.iterate_succ_apply', iht, map_zero]
            rw [this, Polynomial.coeff_zero]
          · rw [Function.iterate_succ_apply']
            have hle1 : (Polynomial.derivative^[n] p).natDegree ≤ D := by
              have hmono : ∀ t (q : Polynomial ℂ), (Polynomial.derivative^[t] q).natDegree ≤ q.natDegree := by
                intro t
                induction t with
                | zero => intro q; exact le_rfl
                | succ t iht =>
                  intro q; rw [Function.iterate_succ_apply']
                  exact (Polynomial.natDegree_derivative_le (Polynomial.derivative^[t] q)).trans ((Nat.sub_le _ 1).trans (iht q))
              exact (hmono n p).trans hp
            rw [Polynomial.coeff_derivative]
            have hc0 : (Polynomial.derivative^[n] p).coeff (D + 1) = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            rw [hc0, zero_mul]
      exact hdeg_lt r (A l) hr (hdeg_le_D l)
    have hsum_lam_zero : ∀ s < S₀, ∑ l : Fin L', lam l * (c l.1 s : ℂ) = 0 := by
      intro s hs
      have hcoeffD := congrArg (fun p : Polynomial ℂ => p.coeff D) (hQs_zero s hs)
      rw [Polynomial.coeff_zero, Polynomial.finset_sum_coeff] at hcoeffD
      simp_rw [Polynomial.finset_sum_coeff, Polynomial.coeff_smul, smul_eq_mul] at hcoeffD
      have hsimp : ∑ l : Fin L', ∑ r ∈ Finset.range (s + 1),
          ((s.choose r : ℂ) * ((c l.1 (s - r) : ℂ) * (2 * ξ) ^ (s - r))) *
            (Polynomial.derivative^[r] (A l)).coeff D =
          (∑ l : Fin L', lam l * (c l.1 s : ℂ)) * (2 * ξ) ^ s := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_eq_single 0]
        · simp [lam]; ring
        · intro r _ hr0
          rw [hderiv_coeff_zero l r (by omega), mul_zero]
        · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ s)) h
      rw [hsimp] at hcoeffD
      have h2ξ : (2 * ξ) ^ s ≠ 0 := pow_ne_zero s (mul_ne_zero two_ne_zero hξ_ne)
      exact (mul_eq_zero.mp hcoeffD).resolve_right h2ξ
    let g : ℂ → ℂ := fun z => E₁ z / E₀ z
    have hg_an : AnalyticAt ℂ g 0 :=
      (hE₁_diff.analyticAt 0).div (hE₀_diff.analyticAt 0) hE₀_ne
    let Rpoly : Polynomial ℂ := ∑ l : Fin L', Polynomial.C (lam l) * Polynomial.X ^ l.1
    have hRpoly_coeff : ∀ m : ℕ, Rpoly.coeff m = if h : m < L' then lam ⟨m, h⟩ else 0 := by
      intro m
      dsimp [Rpoly]
      rw [Polynomial.finset_sum_coeff]
      simp_rw [Polynomial.coeff_C_mul_X_pow]
      by_cases hm : m < L'
      · rw [dif_pos hm, Finset.sum_eq_single ⟨m, hm⟩]
        · simp
        · intro l _ hne
          have : m ≠ l.1 := fun h => hne (Fin.ext h.symm)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [dif_neg hm]
        refine Finset.sum_eq_zero fun l _ => ?_
        have : m ≠ l.1 := fun h => hm (h ▸ l.isLt)
        simp [this]
    have hRpoly_ne : Rpoly ≠ 0 := by
      intro h0
      have hc := congrArg (fun p : Polynomial ℂ => p.coeff l₁.1) h0
      rw [Polynomial.coeff_zero, hRpoly_coeff, dif_pos l₁.isLt] at hc
      exact hlam_l₁ hc
    have hRpoly_deg : Rpoly.natDegree < L' := by
      by_cases hL'0 : L' = 0
      · exact Fin.elim0 (hL'0 ▸ l₁)
      · have hle : Rpoly.natDegree ≤ L' - 1 := by
          dsimp [Rpoly]
          refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun l _ => ?_
          exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_sub_one_of_lt l.isLt)
        omega
    let R₁ : Polynomial ℂ := Rpoly.comp (Polynomial.X + Polynomial.C 1)
    have hR₁_ne : R₁ ≠ 0 := by
      intro h0
      apply hRpoly_ne
      have hcomp : R₁.comp (Polynomial.X - Polynomial.C 1) = Rpoly := by
        dsimp [R₁]
        rw [Polynomial.comp_assoc]
        have : (Polynomial.X + Polynomial.C (1 : ℂ)).comp (Polynomial.X - Polynomial.C 1) = Polynomial.X := by
          simp
        rw [this, Polynomial.comp_X]
      rw [← hcomp, h0, Polynomial.zero_comp]
    have hR₁_deg : R₁.natDegree < L' := by
      dsimp [R₁]
      have hd : (Polynomial.X + Polynomial.C (1 : ℂ)).natDegree = 1 := Polynomial.natDegree_X_add_C 1
      rw [Polynomial.natDegree_comp, hd, mul_one]
      exact hRpoly_deg
    have hex_nz : ∃ m : ℕ, R₁.coeff m ≠ 0 := by
      by_contra hall
      push_neg at hall
      exact hR₁_ne (Polynomial.ext fun m => by rw [hall m, Polynomial.coeff_zero])
    classical
    let m₀ : ℕ := Nat.find hex_nz
    have hm₀_ne : R₁.coeff m₀ ≠ 0 := Nat.find_spec hex_nz
    have hm₀_min : ∀ m < m₀, R₁.coeff m = 0 := fun m hm => not_not.mp (Nat.find_min hex_nz hm)
    have hm₀_lt : m₀ < L' := by
      by_contra hge
      have hlt : R₁.natDegree < m₀ := by omega
      exact hm₀_ne (Polynomial.coeff_eq_zero_of_natDegree_lt hlt)
    have hiter_Rg_zero : ∀ s < S₀, iteratedDeriv s (fun z => Rpoly.eval (g z)) 0 = 0 := by
      intro s hs
      have hfun : (fun z => Rpoly.eval (g z)) = fun z => ∑ l : Fin L', lam l * (g z) ^ l.1 := by
        ext z
        dsimp [Rpoly]
        simp [Polynomial.eval_finset_sum]
      rw [hfun]
      have hcont : ∀ l : Fin L', ContDiffAt ℂ (s : ℕ∞) (fun z => lam l * (g z) ^ l.1) 0 := fun l =>
        (analyticAt_const.mul (hg_an.pow l.1)).contDiffAt.of_le le_top
      have hsum_deriv : iteratedDeriv s (fun z => ∑ l : Fin L', lam l * (g z) ^ l.1) 0 =
          ∑ l : Fin L', lam l * iteratedDeriv s (fun z => (g z) ^ l.1) 0 := by
        have h1 : (fun z => ∑ l : Fin L', lam l * (g z) ^ l.1) =
            ∑ l : Fin L', fun z => lam l * (g z) ^ l.1 := by ext z; simp
        rw [h1, iteratedDeriv_sum (fun l _ => hcont l)]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [iteratedDeriv_const_mul_field]
      rw [hsum_deriv]
      simp_rw [g, hderiv]
      have : (∑ l : Fin L', lam l * ((c l.1 s : ℂ) * (2 * (ω : ℂ)) ^ s)) =
          (∑ l : Fin L', lam l * (c l.1 s : ℂ)) * (2 * (ω : ℂ)) ^ s := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [this, hsum_lam_zero s hs, zero_mul]
    have hg0 : g 0 = 1 := by
      have h := hderiv 1 0
      simp [hc0] at h
      simpa [g] using h
    have hg1 : deriv g 0 = 0 := by
      have h := hderiv 1 1
      simp [hc1] at h
      simpa [g] using h
    have hg2 : iteratedDeriv 2 g 0 = 4 * (2 * (ω : ℂ)) ^ 2 := by
      have h := hderiv 1 2
      simp [hc2] at h
      simpa [g] using h
    have hg_sub_an : AnalyticAt ℂ (fun z => g z - 1) 0 := hg_an.sub analyticAt_const
    obtain ⟨h_rem, hh_an, hh_eq⟩ := hg_sub_an.exists_eq_sum_add_pow_mul 2
    have hh_simp : ∀ z, g z - 1 = z ^ 2 * h_rem z := by
      intro z
      have h := hh_eq z
      simp only [zero_add, Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one,
        Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_mul, mul_one,
        smul_eq_mul, iteratedDeriv_zero, iteratedDeriv_one] at h
      have hd1 : deriv (fun w => g w - 1) 0 = 0 := by
        rw [deriv_sub_const, hg1]
      rw [hg0, sub_self, hd1] at h
      simpa using h
    have hh0_ne : h_rem 0 ≠ 0 := by
      intro h0
      have h2eq : iteratedDeriv 2 (fun z => g z - 1) 0 = (2 : ℂ) * h_rem 0 := by
        have hfun : (fun z => g z - 1) = fun z => z ^ 2 * h_rem z := funext hh_simp
        rw [hfun, iteratedDeriv_pow_zero_mul hh_an 2]
        norm_num
      have h2g : iteratedDeriv 2 (fun z => g z - 1) 0 = iteratedDeriv 2 g 0 := by
        rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero,
          iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
        have : deriv (fun z => g z - 1) = deriv g := by ext z; exact deriv_sub_const _
        rw [this]
      rw [h2g, hg2, h0, mul_zero] at h2eq
      have hωc : (2 * (ω : ℂ)) ^ 2 ≠ 0 := by
        refine pow_ne_zero 2 (mul_ne_zero two_ne_zero ?_)
        exact Complex.ofReal_ne_zero.mpr hω_pos.ne'
      exact mul_ne_zero (by norm_num) hωc h2eq
    let ψ : ℂ → ℂ := fun z => ∑ m ∈ Finset.Ico m₀ L', R₁.coeff m * (g z - 1) ^ (m - m₀)
    have hψ_an : AnalyticAt ℂ ψ 0 := by
      dsimp [ψ]
      refine analyticAt_fun_sum _ fun m _ => ?_
      exact analyticAt_const.mul ((hg_an.sub analyticAt_const).pow _)
    have hψ0 : ψ 0 = R₁.coeff m₀ := by
      dsimp [ψ]
      rw [Finset.sum_eq_single m₀]
      · simp
      · intro m hm hne
        have hgt : m₀ < m := by
          have := (Finset.mem_Ico.mp hm).1
          omega
        rw [hg0, sub_self, zero_pow (by omega : m - m₀ ≠ 0), mul_zero]
      · intro h; exact absurd (Finset.mem_Ico.mpr ⟨le_rfl, hm₀_lt⟩) h
    have hRg_factor : (fun z => Rpoly.eval (g z)) = fun z => z ^ (2 * m₀) * (h_rem z ^ m₀ * ψ z) := by
      ext z
      have hcomp : Rpoly.eval (g z) = R₁.eval (g z - 1) := by
        dsimp [R₁]
        rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
        ring_nf
      rw [hcomp, Polynomial.eval_eq_sum_range' hR₁_deg]
      have hsplit : ∑ m ∈ Finset.range L', R₁.coeff m * (g z - 1) ^ m =
          ∑ m ∈ Finset.Ico m₀ L', R₁.coeff m * (g z - 1) ^ m := by
        symm
        refine Finset.sum_subset (fun m hm => Finset.mem_range.mpr (Finset.mem_Ico.mp hm).2) ?_
        intro m hm hnot
        have hlt : m < m₀ := by
          have h1 := Finset.mem_range.mp hm
          by_contra hge
          exact hnot (Finset.mem_Ico.mpr ⟨by omega, h1⟩)
        rw [hm₀_min m hlt, zero_mul]
      rw [hsplit]
      dsimp [ψ]
      rw [pow_mul, ← mul_assoc, ← mul_pow, ← hh_simp z, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hge : m₀ ≤ m := (Finset.mem_Ico.mp hm).1
      have : (g z - 1) ^ m = (g z - 1) ^ m₀ * (g z - 1) ^ (m - m₀) := by
        rw [← pow_add, Nat.add_sub_of_le hge]
      rw [this]; ring
    have h2m₀_lt : 2 * m₀ < S₀ := by omega
    have hzero_2m₀ := hiter_Rg_zero (2 * m₀) h2m₀_lt
    have hmul_an : AnalyticAt ℂ (fun z => h_rem z ^ m₀ * ψ z) 0 := (hh_an.pow m₀).mul hψ_an
    rw [hRg_factor, iteratedDeriv_pow_zero_mul hmul_an (2 * m₀)] at hzero_2m₀
    rw [hψ0] at hzero_2m₀
    have hfac_ne : ((2 * m₀).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    exact mul_ne_zero hfac_ne (mul_ne_zero (pow_ne_zero m₀ hh0_ne) hm₀_ne) hzero_2m₀
  intro k l
  have hlin := (Fintype.linearIndependent_iff.mp hP_lin) (fun k => coeff k l) (hA_zero l)
  exact hlin k

private lemma cauchy_iteratedDeriv_bound {G : ℂ → ℂ} (hG : Differentiable ℂ G)
    (z₀ : ℂ) {r M : ℝ} (hr : 0 < r) (hM : ∀ w ∈ sphere z₀ r, ‖G w‖ ≤ M) (s : ℕ) :
    ‖iteratedDeriv s G z₀‖ ≤ (s.factorial : ℝ) * M / r ^ s :=
  norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le s hr hG.diffContOnCl hM

private lemma exp_one_lt_272 : Real.exp 1 < 272 / 100 := by
  have := Real.exp_one_lt_d9
  linarith

private lemma exp_one_gt_271 : (271 / 100 : ℝ) < Real.exp 1 := by
  have := Real.exp_one_gt_d9
  linarith


set_option maxHeartbeats 800000 in
set_option maxRecDepth 20000 in
private theorem extrap_step_aux
    {ω : ℝ} {q : Polynomial ℤ} {ξ : ℂ}
    {d B L' S₀ R₀ N₀ K D_B : ℕ} {L R_cap C₁ C₂ : ℝ}
    {E₀ E₁ : ℂ → ℂ} {P : Fin K → Polynomial ℂ} {pcoeff : Fin K → Fin L' → ℂ}
    {F_aux G_aux : ℂ → ℂ} {R_re R_im : ℤ × ℤ → ℕ → Polynomial ℤ}
    (hd_def : d = q.natDegree)
    (hL'_def : L' = 10000 * d)
    (hS₀_def : S₀ = 250000 * d)
    (hN₀_def : N₀ = (diskFinset R₀).card)
    (hK_def : K = 100 * N₀)
    (hRcap_def : R_cap = 5 * Real.sqrt ((K + B : ℕ) : ℝ))
    (hF_eq : F_aux = fun z => ∑ k : Fin K, ∑ l : Fin L', pcoeff k l * Polynomial.aeval z (P k) * (E₁ z / E₀ z) ^ l.1)
    (hG_eq : ∀ z, G_aux z = ∑ k : Fin K, ∑ l : Fin L', pcoeff k l * Polynomial.aeval z (P k) * (E₀ z ^ (L' - l.1) * E₁ z ^ l.1))
    (hq_irred : Irreducible q)
    (hd_ne : d ≠ 0)
    (hd_r_ge1 : (1 : ℝ) ≤ (d : ℝ))
    (hd_r_le : (d : ℝ) ≤ 3 * (10 : ℝ) ^ 14)
    (hξ : Polynomial.aeval ξ q = 0)
    (hξ_norm : ‖ξ‖ ≤ 3)
    (hM_eq_exp : (toC q).mahlerMeasure = Real.exp L)
    (hlt : ‖(ω : ℂ) - ξ‖ < Real.exp (-(8 * (10 : ℝ) ^ 9) * (d : ℝ) ^ 2 * L))
    (hB_pos : 0 < B)
    (hB_r_ge : (10 : ℝ) ^ 47 ≤ (B : ℝ))
    (hL_le_200B : L ≤ 200 * (B : ℝ))
    (hB_le_L199 : (B : ℝ) ≤ L / 199)
    (hS₀_pos : 1 ≤ S₀)
    (hR₀_ge1000 : 1000 ≤ R₀)
    (hN₀_lo_r : 3224 * (d : ℝ) * (B : ℝ) ≤ (N₀ : ℝ))
    (hN₀_hi_r : (N₀ : ℝ) ≤ 3332 * (d : ℝ) * (B : ℝ))
    (hC₁ : 1 ≤ C₁)
    (hC₂ : 1 ≤ C₂)
    (hE₀_diff : Differentiable ℂ E₀)
    (hE₁_diff : Differentiable ℂ E₁)
    (hE₀_bound : ∀ z : ℂ, ‖E₀ z‖ ≤ C₁ * Real.exp (Real.pi * ‖z‖ ^ 2))
    (hE₁_bound : ∀ z : ℂ, ‖E₁ z‖ ≤ C₁ * Real.exp (Real.pi * ‖z‖ ^ 2))
    (hE₀_low : ∀ a b : ℤ, (1 / 2 : ℝ) ≤ ‖E₀ ((a : ℂ) + (b : ℂ) * Complex.I)‖)
    (hdisk_card : ∀ R : ℕ, 1000 ≤ R →
      (31 / 10 : ℝ) * (R : ℝ) ^ 2 ≤ ((diskFinset R).card : ℝ) ∧
        ((diskFinset R).card : ℝ) ≤ (32 / 10 : ℝ) * (R : ℝ) ^ 2)
    (hhermite : ∀ (R₀ T : ℕ) (lam Rcirc eps Mmax : ℝ) (G : ℂ → ℂ),
      1000 ≤ R₀ → 1 ≤ T → 1 < lam → lam ≤ 2 →
      2 * (lam * (R₀ : ℝ) + 1) ≤ Rcirc → 0 ≤ eps → 0 ≤ Mmax →
      Differentiable ℂ G →
      (∀ p ∈ diskFinset R₀, ∀ s < T,
        ‖iteratedDeriv s G ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)‖ ≤ eps) →
      (∀ w : ℂ, ‖w‖ ≤ Rcirc → ‖G w‖ ≤ Mmax) →
      ∀ z : ℂ, ‖z‖ ≤ lam * (R₀ : ℝ) + 1 →
        ‖G z‖ ≤
          ((((lam * (R₀ : ℝ) + 1) ^ 4 + (R₀ : ℝ) ^ 4) / (Rcirc ^ 4 - (R₀ : ℝ) ^ 4)) ^
              (((diskFinset R₀).card * T : ℝ) / 4)) * Mmax +
            Real.exp ((Real.log (4 * (Rcirc + (R₀ : ℝ)) / (R₀ : ℝ)) + 4) *
              ((diskFinset R₀).card * T : ℝ)) * eps)
    (hDB_pos : 0 < D_B)
    (hDB_le_exp : (D_B : ℝ) ≤ Real.exp (2 * (B : ℝ)))
    (hS0_le_B : (S₀ : ℝ) + 1 ≤ (B : ℝ))
    (hK_le_B2 : (K : ℝ) ≤ (B : ℝ) ^ 2)
    (habsorb : (C₁ ^ L') * (C₂ ^ (L' + S₀)) * ((S₀.factorial : ℝ) + 1) *
      Real.exp (20 * (S₀ : ℝ)) * ((10 : ℝ) ^ 30) ≤ Real.exp (B : ℝ))
    (hP_exp101 : ∀ (k : Fin K) (z : ℂ), ‖z‖ ≤ R_cap →
      ‖Polynomial.aeval z (P k)‖ ≤ Real.exp (101 * (K : ℝ)))
    (hpcoeff_bound : ∀ k l, ‖pcoeff k l‖ ≤
      (d : ℝ) * (3 : ℝ) ^ d * Real.exp (204 * (B : ℝ) * (S₀ : ℝ) + 101 * (K : ℝ)))
    (hG_diff : Differentiable ℂ G_aux)
    (hG_eq_E0F : ∀ p : ℤ × ℤ, G_aux =ᶠ[𝓝 (gaussPt p)] fun z => E₀ z ^ L' * F_aux z)
    (hF_approx : ∀ (p : ℤ × ℤ) (s : ℕ), ‖gaussPt p‖ + 1 ≤ R_cap → s < S₀ →
      ‖iteratedDeriv s F_aux (gaussPt p) -
        (aeval ξ (R_re p s) + Complex.I * aeval ξ (R_im p s)) / ((D_B : ℕ) : ℂ) ^ s‖ ≤
        Real.exp (206 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ)) * ‖(ω : ℂ) - ξ‖)
    (hR_deg : ∀ p s, s < S₀ → (R_re p s).natDegree ≤ d + S₀ ∧ (R_im p s).natDegree ≤ d + S₀)
    (hR_l1 : ∀ (p : ℤ × ℤ) (s : ℕ), ‖gaussPt p‖ + 1 ≤ R_cap → s < S₀ →
      (∑ i ∈ Finset.range (d + S₀ + 1), |((R_re p s).coeff i : ℝ)| ≤
        (1 / 2 : ℝ) * Real.exp (207 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ))) ∧
      (∑ i ∈ Finset.range (d + S₀ + 1), |((R_im p s).coeff i : ℝ)| ≤
        (1 / 2 : ℝ) * Real.exp (207 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ))))
    (R : ℕ) (hR_ge : R₀ ≤ R) (hR_card_lt : (diskFinset R).card < K + B)
    (hvan_R : ∀ p ∈ diskFinset R, ∀ s < S₀, aeval ξ (R_re p s) + Complex.I * aeval ξ (R_im p s) = 0) :
    ∀ p ∈ diskFinset (Nat.floor ((23 / 20 : ℝ) * (R : ℝ))), ∀ s < S₀,
      aeval ξ (R_re p s) + Complex.I * aeval ξ (R_im p s) = 0 := by
  set R_next : ℕ := Nat.floor ((23 / 20 : ℝ) * (R : ℝ))
  set N : ℕ := (diskFinset R).card
  have hR_ge1000 : 1000 ≤ R := le_trans hR₀_ge1000 hR_ge
  have hN_lo : (31 / 10 : ℝ) * (R : ℝ) ^ 2 ≤ (N : ℝ) := (hdisk_card R hR_ge1000).1
  have hN_hi : (N : ℝ) ≤ (32 / 10 : ℝ) * (R : ℝ) ^ 2 := (hdisk_card R hR_ge1000).2
  have hN_ge_N0 : (N₀ : ℝ) ≤ (N : ℝ) := by
    have hsub : diskFinset R₀ ⊆ diskFinset R := by
      intro p hp
      simp only [diskFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
      have hR_z : (R₀ : ℤ) ≤ (R : ℤ) := by exact_mod_cast hR_ge
      refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ?_⟩
      nlinarith only [hp.2, hR_z, Nat.cast_nonneg (α := ℤ) R₀]
    rw [hN₀_def]; exact_mod_cast Finset.card_le_card hsub
  have hN_lt_KB : (N : ℝ) ≤ ((K + B : ℕ) : ℝ) := by exact_mod_cast hR_card_lt.le
  have hR_le_sqrtKB : (R : ℝ) ≤ Real.sqrt (((K + B : ℕ) : ℝ) / (31 / 10 : ℝ)) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (by norm_num))]
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 31 / 10)]
    linarith only [hN_lo, hN_lt_KB]
  set Rcirc : ℝ := (7 / 2 : ℝ) * (R : ℝ)
  have hRcirc_le_Rcap : Rcirc ≤ R_cap := by
    dsimp [Rcirc]; rw [hRcap_def]
    have h1 : Real.sqrt (((K + B : ℕ) : ℝ) / (31 / 10 : ℝ)) ≤
        Real.sqrt ((K + B : ℕ) : ℝ) / Real.sqrt (31 / 10 : ℝ) := by
      rw [Real.sqrt_div (Nat.cast_nonneg _)]
    have hsqrt31 : (7 / 4 : ℝ) ≤ Real.sqrt (31 / 10 : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hdiv : (7 / 2 : ℝ) * (Real.sqrt ((K + B : ℕ) : ℝ) / Real.sqrt (31 / 10 : ℝ)) ≤
        5 * Real.sqrt ((K + B : ℕ) : ℝ) := by
      have hpos : 0 < Real.sqrt (31 / 10 : ℝ) := by linarith
      rw [mul_div_assoc', div_le_iff₀ hpos]
      nlinarith only [hsqrt31, Real.sqrt_nonneg ((K + B : ℕ) : ℝ)]
    exact (mul_le_mul_of_nonneg_left (hR_le_sqrtKB.trans h1) (by norm_num)).trans hdiv
  have hRnext_add1_le_Rcap : (R_next : ℝ) + 1 ≤ R_cap := by
    have hfl : (R_next : ℝ) ≤ (23 / 20 : ℝ) * (R : ℝ) := Nat.floor_le (by positivity)
    have hR1000 : (1000 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge1000
    have : (R_next : ℝ) + 1 ≤ Rcirc := by dsimp [Rcirc]; linarith
    exact this.trans hRcirc_le_Rcap
  -- Upper bound Mmax on ‖G_aux w‖ for ‖w‖ <= Rcirc
  have hG_Mmax : ∀ w : ℂ, ‖w‖ ≤ Rcirc →
      ‖G_aux w‖ ≤ Real.exp (Real.pi * Rcirc ^ 2 * (L' : ℝ) + 205 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ)) := by
    intro w hw
    rw [hG_eq]
    have hw_cap : ‖w‖ ≤ R_cap := hw.trans hRcirc_le_Rcap
    have hE_prod : ∀ l : Fin L', ‖E₀ w ^ (L' - l.1) * E₁ w ^ l.1‖ ≤
        C₁ ^ L' * Real.exp (Real.pi * Rcirc ^ 2 * (L' : ℝ)) := by
      intro l
      rw [norm_mul, norm_pow, norm_pow]
      have h0 := hE₀_bound w
      have h1 := hE₁_bound w
      have hwsq : ‖w‖ ^ 2 ≤ Rcirc ^ 2 := pow_le_pow_left₀ (norm_nonneg w) hw 2
      have hexp_w : Real.exp (Real.pi * ‖w‖ ^ 2) ≤ Real.exp (Real.pi * Rcirc ^ 2) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hwsq Real.pi_pos.le)
      have h0' : ‖E₀ w‖ ≤ C₁ * Real.exp (Real.pi * Rcirc ^ 2) :=
        h0.trans (mul_le_mul_of_nonneg_left hexp_w (by linarith))
      have h1' : ‖E₁ w‖ ≤ C₁ * Real.exp (Real.pi * Rcirc ^ 2) :=
        h1.trans (mul_le_mul_of_nonneg_left hexp_w (by linarith))
      calc ‖E₀ w‖ ^ (L' - l.1) * ‖E₁ w‖ ^ l.1
          ≤ (C₁ * Real.exp (Real.pi * Rcirc ^ 2)) ^ (L' - l.1) *
              (C₁ * Real.exp (Real.pi * Rcirc ^ 2)) ^ l.1 := by gcongr
        _ = (C₁ * Real.exp (Real.pi * Rcirc ^ 2)) ^ L' := by
            rw [← pow_add, Nat.sub_add_cancel l.isLt.le]
        _ = C₁ ^ L' * Real.exp (Real.pi * Rcirc ^ 2 * (L' : ℝ)) := by
            rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
    have hsum : ‖∑ k : Fin K, ∑ l : Fin L', pcoeff k l * Polynomial.aeval w (P k) *
          (E₀ w ^ (L' - l.1) * E₁ w ^ l.1)‖ ≤
        ((K : ℝ) * (L' : ℝ) * (d : ℝ) * (3 : ℝ) ^ d * C₁ ^ L') *
          Real.exp (Real.pi * Rcirc ^ 2 * (L' : ℝ) + 204 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ)) := by
      calc _ ≤ ∑ _k : Fin K, ∑ _l : Fin L',
              ((d : ℝ) * (3 : ℝ) ^ d * Real.exp (204 * (B : ℝ) * (S₀ : ℝ) + 101 * (K : ℝ))) *
                Real.exp (101 * (K : ℝ)) * (C₁ ^ L' * Real.exp (Real.pi * Rcirc ^ 2 * (L' : ℝ))) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
            rw [norm_mul, norm_mul]
            have hp1 := hpcoeff_bound k l
            have hp2 := hP_exp101 k w hw_cap
            have hp3 := hE_prod l
            gcongr
        _ = _ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hexp_c : Real.exp (204 * (B : ℝ) * (S₀ : ℝ) + 101 * (K : ℝ)) *
                Real.exp (101 * (K : ℝ)) * Real.exp (Real.pi * Rcirc ^ 2 * (L' : ℝ)) =
                Real.exp (Real.pi * Rcirc ^ 2 * (L' : ℝ) + 204 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ)) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
            rw [← hexp_c]
            ring
    refine hsum.trans ?_
    have hpref : (K : ℝ) * (L' : ℝ) * (d : ℝ) * (3 : ℝ) ^ d * C₁ ^ L' ≤ Real.exp ((B : ℝ) * (S₀ : ℝ)) := by
      have hC1_le : C₁ ^ L' ≤ Real.exp (B : ℝ) := by
        have hC2_ge : (1 : ℝ) ≤ C₂ ^ (L' + S₀) := one_le_pow₀ hC₂
        have hfac_ge : (1 : ℝ) ≤ (S₀.factorial : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) S₀.factorial]
        have he_ge : (1 : ℝ) ≤ Real.exp (20 * (S₀ : ℝ)) := Real.one_le_exp (by positivity)
        have h10_ge : (1 : ℝ) ≤ (10 : ℝ) ^ 30 := by norm_num
        have hprod : C₁ ^ L' ≤
            (C₁ ^ L') * (C₂ ^ (L' + S₀)) * ((S₀.factorial : ℝ) + 1) * Real.exp (20 * (S₀ : ℝ)) * ((10 : ℝ) ^ 30) := by
          calc C₁ ^ L' = C₁ ^ L' * 1 * 1 * 1 * 1 := by ring
            _ ≤ _ := by gcongr
        exact hprod.trans habsorb
      have h3d : (3 : ℝ) ^ d ≤ Real.exp (B : ℝ) := by
        have h3e : (3 : ℝ) ≤ Real.exp 2 := by
          have : (271 / 100 : ℝ) ^ 2 < (Real.exp 1) ^ 2 :=
            pow_lt_pow_left₀ exp_one_gt_271 (by norm_num) (by norm_num)
          rw [← Real.exp_nat_mul, mul_one] at this
          linarith [show (3 : ℝ) < (271 / 100 : ℝ) ^ 2 by norm_num]
        calc (3 : ℝ) ^ d ≤ (Real.exp 2) ^ d := pow_le_pow_left₀ (by norm_num) h3e d
          _ = Real.exp (2 * (d : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
          _ ≤ Real.exp (B : ℝ) := Real.exp_le_exp.mpr (by linarith only [hd_r_le, hB_r_ge])
      have hKLd : (K : ℝ) * (L' : ℝ) * (d : ℝ) ≤ Real.exp (4 * (B : ℝ)) := by
        have hL'_le : (L' : ℝ) ≤ (B : ℝ) := by
          have : (L' : ℝ) = 10000 * (d : ℝ) := by rw [hL'_def]; push_cast; ring
          linarith only [this, hd_r_le, hB_r_ge]
        have hd_le : (d : ℝ) ≤ (B : ℝ) := by linarith only [hd_r_le, hB_r_ge]
        have hBe : (B : ℝ) ≤ Real.exp (B : ℝ) := by linarith only [Real.add_one_le_exp (B : ℝ)]
        calc (K : ℝ) * (L' : ℝ) * (d : ℝ) ≤ (B : ℝ) ^ 2 * (B : ℝ) * (B : ℝ) := by gcongr
          _ = (B : ℝ) ^ 4 := by ring
          _ ≤ (Real.exp (B : ℝ)) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hBe 4
          _ = Real.exp (4 * (B : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
      have h6B : 6 * (B : ℝ) ≤ (B : ℝ) * (S₀ : ℝ) := by
        have : (S₀ : ℝ) = 250000 * (d : ℝ) := by rw [hS₀_def]; push_cast; ring
        have hS0_ge : (6 : ℝ) ≤ (S₀ : ℝ) := by linarith only [this, hd_r_ge1]
        nlinarith only [hS0_ge, hB_r_ge]
      calc (K : ℝ) * (L' : ℝ) * (d : ℝ) * (3 : ℝ) ^ d * C₁ ^ L'
          ≤ Real.exp (4 * (B : ℝ)) * Real.exp (B : ℝ) * Real.exp (B : ℝ) := by gcongr
        _ = Real.exp (6 * (B : ℝ)) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        _ ≤ Real.exp ((B : ℝ) * (S₀ : ℝ)) := Real.exp_le_exp.mpr h6B
    calc ((K : ℝ) * (L' : ℝ) * (d : ℝ) * (3 : ℝ) ^ d * C₁ ^ L') *
          Real.exp (Real.pi * Rcirc ^ 2 * (L' : ℝ) + 204 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ))
        ≤ Real.exp ((B : ℝ) * (S₀ : ℝ)) *
            Real.exp (Real.pi * Rcirc ^ 2 * (L' : ℝ) + 204 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ)) := by gcongr
      _ = Real.exp (Real.pi * Rcirc ^ 2 * (L' : ℝ) + 205 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
  -- Jet bound eps_G for G_aux^(s)(p) on diskFinset R (s < S₀)
  have hE0_deriv_bound : ∀ (z₀ : ℂ) (r : ℕ), r < S₀ →
      ‖iteratedDeriv r (fun w => E₀ w ^ L') z₀‖ ≤
        (S₀.factorial : ℝ) * C₁ ^ L' * Real.exp (Real.pi * (‖z₀‖ + 1) ^ 2 * (L' : ℝ)) := by
    intro z₀ r hr
    have hsp : ∀ w ∈ sphere z₀ 1, ‖E₀ w ^ L'‖ ≤ C₁ ^ L' * Real.exp (Real.pi * (‖z₀‖ + 1) ^ 2 * (L' : ℝ)) := by
      intro w hw
      have hdist : ‖w - z₀‖ = 1 := by simpa [mem_sphere_iff_norm] using hw
      have hw_le : ‖w‖ ≤ ‖z₀‖ + 1 := by
        have := norm_add_le (w - z₀) z₀
        simpa using this.trans_eq (by linarith)
      rw [norm_pow]
      have h0 := hE₀_bound w
      have hwsq : ‖w‖ ^ 2 ≤ (‖z₀‖ + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg w) hw_le 2
      have h0' : ‖E₀ w‖ ≤ C₁ * Real.exp (Real.pi * (‖z₀‖ + 1) ^ 2) :=
        h0.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hwsq Real.pi_pos.le)) (by linarith))
      calc ‖E₀ w‖ ^ L' ≤ (C₁ * Real.exp (Real.pi * (‖z₀‖ + 1) ^ 2)) ^ L' :=
            pow_le_pow_left₀ (norm_nonneg _) h0' L'
        _ = C₁ ^ L' * Real.exp (Real.pi * (‖z₀‖ + 1) ^ 2 * (L' : ℝ)) := by
            rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
    have hcau := cauchy_iteratedDeriv_bound (hE₀_diff.pow L') z₀ zero_lt_one hsp r
    simp only [one_pow, div_one] at hcau
    refine hcau.trans ?_
    have hfac : (r.factorial : ℝ) ≤ (S₀.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hr.le
    have hnn : 0 ≤ C₁ ^ L' * Real.exp (Real.pi * (‖z₀‖ + 1) ^ 2 * (L' : ℝ)) :=
      mul_nonneg (pow_nonneg (by linarith only [hC₁]) L') (Real.exp_pos _).le
    have hmul := mul_le_mul_of_nonneg_right hfac hnn
    linarith only [hmul]
  set eps_G : ℝ := Real.exp (Real.pi * ((R : ℝ) + 1) ^ 2 * (L' : ℝ) + 207 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ)) *
    ‖(ω : ℂ) - ξ‖
  have hG_jets : ∀ p ∈ diskFinset R, ∀ s < S₀, ‖iteratedDeriv s G_aux (gaussPt p)‖ ≤ eps_G := by
    intro p hp s hs
    have hp_le_R : ‖gaussPt p‖ ≤ (R : ℝ) := norm_gaussPt_le_of_mem hp
    have hp_cap : ‖gaussPt p‖ + 1 ≤ R_cap := by
      have hR1 : (R : ℝ) + 1 ≤ Rcirc := by
        have : (1000 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge1000
        dsimp [Rcirc]; linarith only [this]
      linarith only [hp_le_R, hR1, hRcirc_le_Rcap]
    have hne0 : E₀ (gaussPt p) ≠ 0 := by
      have hlow := hE₀_low p.1 p.2
      intro h0; dsimp [gaussPt] at h0; rw [h0, norm_zero] at hlow; linarith
    have hF_an : AnalyticAt ℂ F_aux (gaussPt p) := by
      rw [hF_eq]
      refine analyticAt_fun_sum Finset.univ fun k _ => analyticAt_fun_sum Finset.univ fun l _ => ?_
      exact (analyticAt_const.mul ((differentiable_aeval_poly (P k)).analyticAt _)).mul
        (((hE₁_diff.analyticAt _).div (hE₀_diff.analyticAt _) hne0).pow l.1)
    have hG_eq := Filter.EventuallyEq.iteratedDeriv_eq s (hG_eq_E0F p)
    have hE0L_an : AnalyticAt ℂ (fun w => E₀ w ^ L') (gaussPt p) := (hE₀_diff.analyticAt _).pow L'
    rw [hG_eq, iteratedDeriv_mul_of_analyticAt hE0L_an hF_an s]
    have hterm : ∀ r ∈ Finset.range (s + 1),
        ‖(s.choose r : ℂ) * iteratedDeriv r (fun w => E₀ w ^ L') (gaussPt p) *
          iteratedDeriv (s - r) F_aux (gaussPt p)‖ ≤
        (2 : ℝ) ^ s * ((S₀.factorial : ℝ) * C₁ ^ L' * Real.exp (Real.pi * ((R : ℝ) + 1) ^ 2 * (L' : ℝ))) *
          (Real.exp (206 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ)) * ‖(ω : ℂ) - ξ‖) := by
      intro r hr
      have hr_le : r ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      have hch : (s.choose r : ℝ) ≤ (2 : ℝ) ^ s := by exact_mod_cast Nat.choose_le_two_pow s r
      have hE0d : ‖iteratedDeriv r (fun w => E₀ w ^ L') (gaussPt p)‖ ≤
          (S₀.factorial : ℝ) * C₁ ^ L' * Real.exp (Real.pi * ((R : ℝ) + 1) ^ 2 * (L' : ℝ)) := by
        refine (hE0_deriv_bound (gaussPt p) r (by omega)).trans ?_
        have hsq : (‖gaussPt p‖ + 1) ^ 2 ≤ ((R : ℝ) + 1) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
        gcongr
      have hFd : ‖iteratedDeriv (s - r) F_aux (gaussPt p)‖ ≤
          Real.exp (206 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ)) * ‖(ω : ℂ) - ξ‖ := by
        have happ := hF_approx p (s - r) hp_cap (by omega)
        rw [hvan_R p hp (s - r) (by omega), zero_div, sub_zero] at happ
        exact happ
      gcongr
    calc ‖∑ r ∈ Finset.range (s + 1), _‖
        ≤ ((s + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ s * ((S₀.factorial : ℝ) * C₁ ^ L' *
            Real.exp (Real.pi * ((R : ℝ) + 1) ^ 2 * (L' : ℝ))) *
            (Real.exp (206 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ)) * ‖(ω : ℂ) - ξ‖)) := by
          calc _ ≤ ∑ _r ∈ Finset.range (s + 1), _ := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
            _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ eps_G := by
          dsimp [eps_G]
          have hpref : ((s + 1 : ℕ) : ℝ) * (2 : ℝ) ^ s * (S₀.factorial : ℝ) * C₁ ^ L' ≤
              Real.exp ((B : ℝ) * (S₀ : ℝ)) := by
            have h1 : (S₀.factorial : ℝ) * C₁ ^ L' ≤ Real.exp (B : ℝ) := by
              have hC2_ge : (1 : ℝ) ≤ C₂ ^ (L' + S₀) := one_le_pow₀ hC₂
              have he_ge : (1 : ℝ) ≤ Real.exp (20 * (S₀ : ℝ)) := Real.one_le_exp (by positivity)
              have h10_ge : (1 : ℝ) ≤ (10 : ℝ) ^ 30 := by norm_num
              have hprod : C₁ ^ L' * ((S₀.factorial : ℝ) + 1) ≤
                  (C₁ ^ L') * (C₂ ^ (L' + S₀)) * ((S₀.factorial : ℝ) + 1) * Real.exp (20 * (S₀ : ℝ)) * ((10 : ℝ) ^ 30) := by
                calc C₁ ^ L' * ((S₀.factorial : ℝ) + 1) = C₁ ^ L' * 1 * ((S₀.factorial : ℝ) + 1) * 1 * 1 := by ring
                  _ ≤ _ := by gcongr
              have hle : (S₀.factorial : ℝ) * C₁ ^ L' ≤ C₁ ^ L' * ((S₀.factorial : ℝ) + 1) := by
                nlinarith only [pow_nonneg (by linarith only [hC₁] : (0 : ℝ) ≤ C₁) L']
              exact (hle.trans hprod).trans habsorb
            have h2 : ((s + 1 : ℕ) : ℝ) * (2 : ℝ) ^ s ≤ Real.exp (2 * (B : ℝ)) := by
              have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [exp_one_gt_271]
              have hs1 : ((s + 1 : ℕ) : ℝ) ≤ Real.exp (B : ℝ) := by
                have hBe : (B : ℝ) ≤ Real.exp (B : ℝ) := by linarith only [Real.add_one_le_exp (B : ℝ)]
                have hsB : ((s + 1 : ℕ) : ℝ) ≤ (B : ℝ) := by
                  have : ((s + 1 : ℕ) : ℝ) ≤ (S₀ : ℝ) := by exact_mod_cast hs
                  linarith only [this, hS0_le_B]
                exact hsB.trans hBe
              have h2s : (2 : ℝ) ^ s ≤ Real.exp (B : ℝ) := by
                calc (2 : ℝ) ^ s ≤ (Real.exp 1) ^ s := pow_le_pow_left₀ (by norm_num) h2e s
                  _ = Real.exp (s : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
                  _ ≤ Real.exp (B : ℝ) := Real.exp_le_exp.mpr (by
                      have : (s : ℝ) ≤ (S₀ : ℝ) := by exact_mod_cast hs.le
                      linarith only [this, hS0_le_B])
              calc ((s + 1 : ℕ) : ℝ) * (2 : ℝ) ^ s ≤ Real.exp (B : ℝ) * Real.exp (B : ℝ) :=
                    mul_le_mul hs1 h2s (by positivity) (Real.exp_pos _).le
                _ = Real.exp (2 * (B : ℝ)) := by rw [← Real.exp_add]; ring_nf
            have h3B : 3 * (B : ℝ) ≤ (B : ℝ) * (S₀ : ℝ) := by
              have : (S₀ : ℝ) = 250000 * (d : ℝ) := by rw [hS₀_def]; push_cast; ring
              have hS0_ge : (3 : ℝ) ≤ (S₀ : ℝ) := by linarith only [this, hd_r_ge1]
              nlinarith only [hS0_ge, hB_r_ge]
            calc ((s + 1 : ℕ) : ℝ) * (2 : ℝ) ^ s * (S₀.factorial : ℝ) * C₁ ^ L'
                = (((s + 1 : ℕ) : ℝ) * (2 : ℝ) ^ s) * ((S₀.factorial : ℝ) * C₁ ^ L') := by ring
              _ ≤ Real.exp (2 * (B : ℝ)) * Real.exp (B : ℝ) :=
                  mul_le_mul h2 h1 (by positivity) (Real.exp_pos _).le
              _ = Real.exp (3 * (B : ℝ)) := by rw [← Real.exp_add]; ring_nf
              _ ≤ Real.exp ((B : ℝ) * (S₀ : ℝ)) := Real.exp_le_exp.mpr h3B
          calc ((s + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ s * ((S₀.factorial : ℝ) * C₁ ^ L' *
                Real.exp (Real.pi * ((R : ℝ) + 1) ^ 2 * (L' : ℝ))) *
                (Real.exp (206 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ)) * ‖(ω : ℂ) - ξ‖))
              = (((s + 1 : ℕ) : ℝ) * (2 : ℝ) ^ s * (S₀.factorial : ℝ) * C₁ ^ L') *
                  (Real.exp (Real.pi * ((R : ℝ) + 1) ^ 2 * (L' : ℝ)) *
                    Real.exp (206 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ))) * ‖(ω : ℂ) - ξ‖ := by ring
            _ ≤ Real.exp ((B : ℝ) * (S₀ : ℝ)) *
                  (Real.exp (Real.pi * ((R : ℝ) + 1) ^ 2 * (L' : ℝ)) *
                    Real.exp (206 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ))) * ‖(ω : ℂ) - ξ‖ := by gcongr
            _ = Real.exp (Real.pi * ((R : ℝ) + 1) ^ 2 * (L' : ℝ) + 207 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ)) *
                  ‖(ω : ℂ) - ξ‖ := by
                rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
  -- Apply H3 (Hermite extrapolation) to G_aux on disk R with lam = 23/20, Rcirc = (7/2)*R
  have hG_extrap : ∀ z : ℂ, ‖z‖ ≤ (23 / 20 : ℝ) * (R : ℝ) + 1 →
      ‖G_aux z‖ ≤ Real.exp (-(19 / 20 : ℝ) * (N : ℝ) * (S₀ : ℝ) +
          (25 / 2 : ℝ) * (N : ℝ) * (L' : ℝ) + 205 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ)) +
        Real.exp (7 * (N : ℝ) * (S₀ : ℝ)) * eps_G := by
    intro z hz
    have hRcirc_cond : 2 * ((23 / 20 : ℝ) * (R : ℝ) + 1) ≤ Rcirc := by
      have : (1000 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge1000
      dsimp [Rcirc]; linarith
    have hH3 := hhermite R S₀ (23 / 20) Rcirc eps_G
      (Real.exp (Real.pi * Rcirc ^ 2 * (L' : ℝ) + 205 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ)))
      G_aux hR_ge1000 hS₀_pos (by norm_num) (by norm_num) hRcirc_cond
      (by positivity) (Real.exp_pos _).le hG_diff hG_jets hG_Mmax z hz
    refine hH3.trans (add_le_add ?_ ?_)
    · -- Term 1: decay factor * Mmax
      have hratio_le : (((23 / 20 : ℝ) * (R : ℝ) + 1) ^ 4 + (R : ℝ) ^ 4) / (Rcirc ^ 4 - (R : ℝ) ^ 4) ≤
          Real.exp (-(38 / 10 : ℝ)) := by
        have hR1000 : (1000 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge1000
        have hnum : ((23 / 20 : ℝ) * (R : ℝ) + 1) ^ 4 + (R : ℝ) ^ 4 ≤ (3 : ℝ) * (R : ℝ) ^ 4 := by
          have h1 : (23 / 20 : ℝ) * (R : ℝ) + 1 ≤ (116 / 100 : ℝ) * (R : ℝ) := by linarith
          have h4 : ((23 / 20 : ℝ) * (R : ℝ) + 1) ^ 4 ≤ ((116 / 100 : ℝ) * (R : ℝ)) ^ 4 :=
            pow_le_pow_left₀ (by positivity) h1 4
          rw [mul_pow] at h4
          have hnum4 : (116 / 100 : ℝ) ^ 4 + 1 ≤ 3 := by norm_num
          nlinarith only [h4, hnum4, pow_nonneg (Nat.cast_nonneg (α := ℝ) R) 4]
        have hden : (149 : ℝ) * (R : ℝ) ^ 4 ≤ Rcirc ^ 4 - (R : ℝ) ^ 4 := by
          dsimp [Rcirc]
          rw [mul_pow]
          have h149 : (149 : ℝ) ≤ (7 / 2 : ℝ) ^ 4 - 1 := by norm_num
          nlinarith only [h149, pow_nonneg (Nat.cast_nonneg (α := ℝ) R) 4]
        have hden_pos : 0 < Rcirc ^ 4 - (R : ℝ) ^ 4 := by
          have hR4 : (0 : ℝ) < (R : ℝ) ^ 4 := pow_pos (by linarith only [hR1000]) 4
          linarith only [hden, hR4]
        have h3_149 : (3 : ℝ) / 149 ≤ Real.exp (-(38 / 10 : ℝ)) := by
          rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _), inv_div]
          have hpow : (Real.exp (38 / 10)) ^ 5 < (149 / 3 : ℝ) ^ 5 := by
            rw [← Real.exp_nat_mul, show (5 : ℕ) * (38 / 10 : ℝ) = 19 by norm_num]
            have h272 : (Real.exp 1) ^ 19 < (272 / 100 : ℝ) ^ 19 :=
              pow_lt_pow_left₀ exp_one_lt_272 (Real.exp_pos 1).le (by norm_num)
            rw [← Real.exp_nat_mul, mul_one] at h272
            have hnum : (272 / 100 : ℝ) ^ 19 < (149 / 3 : ℝ) ^ 5 := by norm_num
            linarith only [h272, hnum]
          exact ((pow_lt_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by norm_num : 5 ≠ 0)).mp hpow).le
        calc (((23 / 20 : ℝ) * (R : ℝ) + 1) ^ 4 + (R : ℝ) ^ 4) / (Rcirc ^ 4 - (R : ℝ) ^ 4)
            ≤ (3 * (R : ℝ) ^ 4) / (149 * (R : ℝ) ^ 4) := by
              have hR4 : (0 : ℝ) < (R : ℝ) ^ 4 := pow_pos (by linarith only [hR1000]) 4
              apply div_le_div₀ (by linarith only [hR4]) hnum (by linarith only [hR4]) hden
          _ = 3 / 149 := by
              have hR4 : (R : ℝ) ^ 4 ≠ 0 := (pow_pos (by linarith only [hR1000]) 4).ne'
              exact mul_div_mul_right (3 : ℝ) (149 : ℝ) hR4
          _ ≤ Real.exp (-(38 / 10 : ℝ)) := h3_149
      have hdecay : ((((23 / 20 : ℝ) * (R : ℝ) + 1) ^ 4 + (R : ℝ) ^ 4) / (Rcirc ^ 4 - (R : ℝ) ^ 4)) ^
          (((N : ℝ) * (S₀ : ℝ)) / 4) ≤ Real.exp (-(19 / 20 : ℝ) * (N : ℝ) * (S₀ : ℝ)) := by
        have hbase_nn : 0 ≤ (((23 / 20 : ℝ) * (R : ℝ) + 1) ^ 4 + (R : ℝ) ^ 4) / (Rcirc ^ 4 - (R : ℝ) ^ 4) := by
          have hR1000 : (1000 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge1000
          have hden_pos : 0 < Rcirc ^ 4 - (R : ℝ) ^ 4 := by
            dsimp [Rcirc]; rw [mul_pow]
            have h149 : (149 : ℝ) ≤ (7 / 2 : ℝ) ^ 4 - 1 := by norm_num
            have hR4 : (0 : ℝ) < (R : ℝ) ^ 4 := pow_pos (by linarith only [hR1000]) 4
            nlinarith only [h149, hR4]
          have hnum_nn : 0 ≤ ((23 / 20 : ℝ) * (R : ℝ) + 1) ^ 4 + (R : ℝ) ^ 4 :=
            add_nonneg (pow_nonneg (by linarith only [hR1000]) 4) (pow_nonneg (by linarith only [hR1000]) 4)
          exact div_nonneg hnum_nn hden_pos.le
        calc _ ≤ (Real.exp (-(38 / 10 : ℝ))) ^ (((N : ℝ) * (S₀ : ℝ)) / 4) :=
              Real.rpow_le_rpow hbase_nn hratio_le (by positivity)
          _ = Real.exp (-(38 / 10 : ℝ) * (((N : ℝ) * (S₀ : ℝ)) / 4)) := by rw [← Real.exp_mul]
          _ = Real.exp (-(19 / 20 : ℝ) * (N : ℝ) * (S₀ : ℝ)) := by congr 1; ring
      have hsig_le : Real.pi * Rcirc ^ 2 * (L' : ℝ) ≤ (25 / 2 : ℝ) * (N : ℝ) * (L' : ℝ) := by
        have hpi : Real.pi ≤ 315 / 100 := by linarith only [Real.pi_lt_d2]
        have h1 : Real.pi * Rcirc ^ 2 ≤ (25 / 2 : ℝ) * (N : ℝ) := by
          dsimp [Rcirc]
          have : (315 / 100 : ℝ) * (7 / 2 : ℝ) ^ 2 ≤ (25 / 2 : ℝ) * (31 / 10 : ℝ) := by norm_num
          nlinarith only [hpi, hN_lo, this, sq_nonneg (R : ℝ)]
        exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
      have hM_le : Real.exp (Real.pi * Rcirc ^ 2 * (L' : ℝ) + 205 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ)) ≤
          Real.exp ((25 / 2 : ℝ) * (N : ℝ) * (L' : ℝ) + 205 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ)) :=
        Real.exp_le_exp.mpr (by linarith)
      calc _ ≤ Real.exp (-(19 / 20 : ℝ) * (N : ℝ) * (S₀ : ℝ)) *
            Real.exp ((25 / 2 : ℝ) * (N : ℝ) * (L' : ℝ) + 205 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ)) :=
          mul_le_mul hdecay hM_le (Real.exp_pos _).le (Real.exp_pos _).le
        _ = Real.exp (-(19 / 20 : ℝ) * (N : ℝ) * (S₀ : ℝ) +
              (25 / 2 : ℝ) * (N : ℝ) * (L' : ℝ) + 205 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
    · -- Term 2: Hermite eps factor <= exp(7 * N * S₀) * eps_G
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      apply Real.exp_le_exp.mpr
      have hlog18 : Real.log (4 * (Rcirc + (R : ℝ)) / (R : ℝ)) + 4 ≤ 7 := by
        have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
        have hsimp : 4 * (Rcirc + (R : ℝ)) / (R : ℝ) = 18 := by
          dsimp [Rcirc]
          have heq : 4 * ((7 / 2 : ℝ) * (R : ℝ) + (R : ℝ)) = 18 * (R : ℝ) := by ring
          rw [heq, mul_div_cancel_right₀ _ hRpos.ne']
        rw [hsimp]
        have h18 : (18 : ℝ) ≤ Real.exp 3 := by
          have : (271 / 100 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
            pow_lt_pow_left₀ exp_one_gt_271 (by norm_num) (by norm_num)
          rw [← Real.exp_nat_mul, mul_one] at this
          linarith [show (18 : ℝ) < (271 / 100 : ℝ) ^ 3 by norm_num]
        have hlog : Real.log 18 ≤ 3 := by
          calc Real.log 18 ≤ Real.log (Real.exp 3) := Real.log_le_log (by norm_num) h18
            _ = 3 := Real.log_exp 3
        linarith
      have hNS_nn : 0 ≤ ((N : ℝ) * (S₀ : ℝ)) := by positivity
      change (Real.log (4 * (Rcirc + (R : ℝ)) / (R : ℝ)) + 4) * ((N : ℝ) * (S₀ : ℝ)) ≤
        7 * (N : ℝ) * (S₀ : ℝ)
      nlinarith only [hlog18, hNS_nn]
  -- Show eps_G * exp(7 * N * S₀) is much smaller than the decay term!
  have heps_tiny : Real.exp (7 * (N : ℝ) * (S₀ : ℝ)) * eps_G ≤
      Real.exp (-(19 / 20 : ℝ) * (N : ℝ) * (S₀ : ℝ) +
        (25 / 2 : ℝ) * (N : ℝ) * (L' : ℝ) + 205 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ)) := by
    dsimp [eps_G]
    have hω_err : ‖(ω : ℂ) - ξ‖ ≤ Real.exp (-(8 * (10 : ℝ) ^ 9) * (d : ℝ) ^ 2 * L) := hlt.le
    calc Real.exp (7 * (N : ℝ) * (S₀ : ℝ)) *
          (Real.exp (Real.pi * ((R : ℝ) + 1) ^ 2 * (L' : ℝ) + 207 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ)) *
            ‖(ω : ℂ) - ξ‖)
        ≤ Real.exp (7 * (N : ℝ) * (S₀ : ℝ)) *
            (Real.exp (Real.pi * ((R : ℝ) + 1) ^ 2 * (L' : ℝ) + 207 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ)) *
              Real.exp (-(8 * (10 : ℝ) ^ 9) * (d : ℝ) ^ 2 * L)) := by gcongr
      _ = Real.exp (7 * (N : ℝ) * (S₀ : ℝ) + Real.pi * ((R : ℝ) + 1) ^ 2 * (L' : ℝ) +
            207 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ) - 8 * (10 : ℝ) ^ 9 * (d : ℝ) ^ 2 * L) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-(19 / 20 : ℝ) * (N : ℝ) * (S₀ : ℝ) +
            (25 / 2 : ℝ) * (N : ℝ) * (L' : ℝ) + 205 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have hR_inner : Real.pi * ((R : ℝ) + 1) ^ 2 * (L' : ℝ) ≤ (25 / 2 : ℝ) * (N : ℝ) * (L' : ℝ) := by
            have hpi : Real.pi ≤ 315 / 100 := by linarith only [Real.pi_lt_d2]
            have hR1000 : (1000 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge1000
            have h1 : Real.pi * ((R : ℝ) + 1) ^ 2 ≤ (25 / 2 : ℝ) * (N : ℝ) := by
              have hsq : ((R : ℝ) + 1) ^ 2 ≤ 2 * (R : ℝ) ^ 2 := by nlinarith only [hR1000]
              nlinarith only [hpi, hsq, hN_lo, sq_nonneg (R : ℝ)]
            exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
          have hN_le_101N0 : (N : ℝ) ≤ 101 * (N₀ : ℝ) := by
            have hK_r : (K : ℝ) = 100 * (N₀ : ℝ) := by rw [hK_def]; push_cast; ring
            have hB_le_N0 : (B : ℝ) ≤ (N₀ : ℝ) := by nlinarith only [hN₀_lo_r, hd_r_ge1, hB_r_ge]
            push_cast at hN_lt_KB
            linarith only [hN_lt_KB, hK_r, hB_le_N0]
          have h8N : 8 * (N : ℝ) * (S₀ : ℝ) + 2 * (B : ℝ) * (S₀ : ℝ) ≤
              8 * (10 : ℝ) ^ 9 * (d : ℝ) ^ 2 * L := by
            have hS0_r : (S₀ : ℝ) = 250000 * (d : ℝ) := by rw [hS₀_def]; push_cast; ring
            have hN_dB : (N : ℝ) ≤ 336532 * (d : ℝ) * (B : ℝ) := by
              nlinarith only [hN_le_101N0, hN₀_hi_r]
            have hB_dB : (B : ℝ) ≤ (d : ℝ) * (B : ℝ) := by nlinarith only [hd_r_ge1, hB_r_ge]
            have hS0_nn : (0 : ℝ) ≤ (S₀ : ℝ) := Nat.cast_nonneg _
            have hLHS : 8 * (N : ℝ) * (S₀ : ℝ) + 2 * (B : ℝ) * (S₀ : ℝ) ≤
                (8 * 336532 + 2) * (d : ℝ) * (B : ℝ) * (250000 * (d : ℝ)) := by
              rw [← hS0_r]
              nlinarith only [hN_dB, hB_dB, hS0_nn]
            have hRHS : (8 * 336532 + 2) * (d : ℝ) * (B : ℝ) * (250000 * (d : ℝ)) ≤
                8 * (10 : ℝ) ^ 9 * (d : ℝ) ^ 2 * L := by
              have hcoef : ((8 * 336532 + 2) * 250000 : ℝ) / 199 ≤ 8 * (10 : ℝ) ^ 9 := by norm_num
              have hd2_nn : (0 : ℝ) ≤ (d : ℝ) ^ 2 := sq_nonneg _
              have hL_nn : (0 : ℝ) ≤ L := by linarith only [hB_le_L199, hB_r_ge]
              calc (8 * 336532 + 2) * (d : ℝ) * (B : ℝ) * (250000 * (d : ℝ))
                  = ((8 * 336532 + 2) * 250000 : ℝ) * (d : ℝ) ^ 2 * (B : ℝ) := by ring
                _ ≤ ((8 * 336532 + 2) * 250000 : ℝ) * (d : ℝ) ^ 2 * (L / 199) := by gcongr
                _ = (((8 * 336532 + 2) * 250000 : ℝ) / 199) * (d : ℝ) ^ 2 * L := by ring
                _ ≤ (8 * (10 : ℝ) ^ 9) * (d : ℝ) ^ 2 * L := by gcongr
            exact hLHS.trans hRHS
          have hNS_nn : 0 ≤ (N : ℝ) * (S₀ : ℝ) := by positivity
          linarith only [hR_inner, h8N, hNS_nn]
  -- Now prove vanishing on diskFinset R_next by strong induction on s < S₀!
  intro p hp s hs
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_contra hne_val
    have hp_norm : ‖gaussPt p‖ ≤ (R_next : ℝ) := norm_gaussPt_le_of_mem hp
    have hp_cap : ‖gaussPt p‖ + 1 ≤ R_cap := by
      linarith only [hp_norm, hRnext_add1_le_Rcap]
    -- Step A: Upper bound on ‖iteratedDeriv s G_aux (gaussPt p)‖ via Cauchy on sphere(gaussPt p, 1)
    have hG_s_bound : ‖iteratedDeriv s G_aux (gaussPt p)‖ ≤
        2 * (S₀.factorial : ℝ) *
          Real.exp (-(19 / 20 : ℝ) * (N : ℝ) * (S₀ : ℝ) +
            (25 / 2 : ℝ) * (N : ℝ) * (L' : ℝ) + 205 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ)) := by
      have hsp : ∀ w ∈ sphere (gaussPt p) 1,
          ‖G_aux w‖ ≤ 2 * Real.exp (-(19 / 20 : ℝ) * (N : ℝ) * (S₀ : ℝ) +
            (25 / 2 : ℝ) * (N : ℝ) * (L' : ℝ) + 205 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ)) := by
        intro w hw
        have hdist : ‖w - gaussPt p‖ = 1 := by simpa [mem_sphere_iff_norm] using hw
        have hw_le : ‖w‖ ≤ (23 / 20 : ℝ) * (R : ℝ) + 1 := by
          have htri : ‖w‖ ≤ ‖w - gaussPt p‖ + ‖gaussPt p‖ := by
            have := norm_add_le (w - gaussPt p) (gaussPt p); simpa using this
          have hfl : (R_next : ℝ) ≤ (23 / 20 : ℝ) * (R : ℝ) := Nat.floor_le (by positivity)
          linarith
        have h1 := hG_extrap w hw_le
        linarith only [h1, heps_tiny]
      have hcau := cauchy_iteratedDeriv_bound hG_diff (gaussPt p) zero_lt_one hsp s
      simp only [one_pow, div_one] at hcau
      have hfac : (s.factorial : ℝ) ≤ (S₀.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hs.le
      calc ‖iteratedDeriv s G_aux (gaussPt p)‖
          ≤ (s.factorial : ℝ) * (2 * Real.exp (-(19 / 20 : ℝ) * (N : ℝ) * (S₀ : ℝ) +
              (25 / 2 : ℝ) * (N : ℝ) * (L' : ℝ) + 205 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ))) := hcau
        _ ≤ (S₀.factorial : ℝ) * (2 * Real.exp (-(19 / 20 : ℝ) * (N : ℝ) * (S₀ : ℝ) +
              (25 / 2 : ℝ) * (N : ℝ) * (L' : ℝ) + 205 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ))) := by gcongr
        _ = _ := by ring
    -- Step B: Transfer from G_aux^(s)(p) to F_aux^(s)(p) via Leibniz and IH for r < s!
    have hne0 : E₀ (gaussPt p) ≠ 0 := by
      have hlow := hE₀_low p.1 p.2
      intro h0; dsimp [gaussPt] at h0; rw [h0, norm_zero] at hlow; linarith
    have hF_an : AnalyticAt ℂ F_aux (gaussPt p) := by
      rw [hF_eq]
      refine analyticAt_fun_sum Finset.univ fun k _ => analyticAt_fun_sum Finset.univ fun l _ => ?_
      exact (analyticAt_const.mul ((differentiable_aeval_poly (P k)).analyticAt _)).mul
        (((hE₁_diff.analyticAt _).div (hE₀_diff.analyticAt _) hne0).pow l.1)
    have hLeib : iteratedDeriv s G_aux (gaussPt p) =
        E₀ (gaussPt p) ^ L' * iteratedDeriv s F_aux (gaussPt p) +
        ∑ r ∈ Finset.range s, (s.choose (s - r) : ℂ) *
          iteratedDeriv (s - r) (fun w => E₀ w ^ L') (gaussPt p) *
          iteratedDeriv r F_aux (gaussPt p) := by
      have hG_eq := Filter.EventuallyEq.iteratedDeriv_eq s (hG_eq_E0F p)
      have hE0L_an : AnalyticAt ℂ (fun w => E₀ w ^ L') (gaussPt p) := (hE₀_diff.analyticAt _).pow L'
      rw [hG_eq, iteratedDeriv_mul_of_analyticAt hE0L_an hF_an s]
      rw [← Finset.sum_range_reflect (fun r => (s.choose r : ℂ) *
        iteratedDeriv r (fun w => E₀ w ^ L') (gaussPt p) * iteratedDeriv (s - r) F_aux (gaussPt p)) (s + 1)]
      rw [Finset.sum_range_succ, add_comm]
      congr 1
      · simp
      · refine Finset.sum_congr rfl fun r hr => ?_
        have hr_lt : r < s := Finset.mem_range.mp hr
        have hsub : s + 1 - 1 - r = s - r := by omega
        have hsub2 : s - (s - r) = r := by omega
        rw [hsub, hsub2]
    have htail_le : ‖∑ r ∈ Finset.range s, (s.choose (s - r) : ℂ) *
          iteratedDeriv (s - r) (fun w => E₀ w ^ L') (gaussPt p) *
          iteratedDeriv r F_aux (gaussPt p)‖ ≤
        Real.exp (-(19 / 20 : ℝ) * (N : ℝ) * (S₀ : ℝ) +
          (25 / 2 : ℝ) * (N : ℝ) * (L' : ℝ) + 205 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ)) := by
      have hterm_r : ∀ r ∈ Finset.range s,
          ‖(s.choose (s - r) : ℂ) * iteratedDeriv (s - r) (fun w => E₀ w ^ L') (gaussPt p) *
            iteratedDeriv r F_aux (gaussPt p)‖ ≤
          (2 : ℝ) ^ s * ((S₀.factorial : ℝ) * C₁ ^ L' *
            Real.exp (Real.pi * ((R_next : ℝ) + 1) ^ 2 * (L' : ℝ))) *
            (Real.exp (206 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ)) * ‖(ω : ℂ) - ξ‖) := by
        intro r hr
        have hr_lt : r < s := Finset.mem_range.mp hr
        rw [norm_mul, norm_mul, Complex.norm_natCast]
        have hch : (s.choose (s - r) : ℝ) ≤ (2 : ℝ) ^ s := by exact_mod_cast Nat.choose_le_two_pow s (s - r)
        have hE0d : ‖iteratedDeriv (s - r) (fun w => E₀ w ^ L') (gaussPt p)‖ ≤
            (S₀.factorial : ℝ) * C₁ ^ L' * Real.exp (Real.pi * ((R_next : ℝ) + 1) ^ 2 * (L' : ℝ)) := by
          refine (hE0_deriv_bound (gaussPt p) (s - r) (by omega)).trans ?_
          have hsq : (‖gaussPt p‖ + 1) ^ 2 ≤ ((R_next : ℝ) + 1) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (by linarith) 2
          gcongr
        have hFd : ‖iteratedDeriv r F_aux (gaussPt p)‖ ≤
            Real.exp (206 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ)) * ‖(ω : ℂ) - ξ‖ := by
          have happ := hF_approx p r hp_cap (by omega)
          rw [ih r hr_lt (by omega), zero_div, sub_zero] at happ
          exact happ
        gcongr
      have hsum_r : ‖∑ r ∈ Finset.range s,
            (s.choose (s - r) : ℂ) * iteratedDeriv (s - r) (fun w => E₀ w ^ L') (gaussPt p) *
              iteratedDeriv r F_aux (gaussPt p)‖ ≤
          ((s : ℝ) * (2 : ℝ) ^ s * (S₀.factorial : ℝ) * C₁ ^ L') *
            Real.exp (Real.pi * ((R_next : ℝ) + 1) ^ 2 * (L' : ℝ) + 206 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ)) *
            ‖(ω : ℂ) - ξ‖ := by
        calc _ ≤ ∑ _r ∈ Finset.range s, _ := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm_r)
          _ = _ := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Real.exp_add]
            ring
      refine hsum_r.trans ?_
      have hpref : (s : ℝ) * (2 : ℝ) ^ s * (S₀.factorial : ℝ) * C₁ ^ L' ≤ Real.exp ((B : ℝ) * (S₀ : ℝ)) := by
        have h1 : (S₀.factorial : ℝ) * C₁ ^ L' ≤ Real.exp (B : ℝ) := by
          have hC2_ge : (1 : ℝ) ≤ C₂ ^ (L' + S₀) := one_le_pow₀ hC₂
          have he_ge : (1 : ℝ) ≤ Real.exp (20 * (S₀ : ℝ)) := Real.one_le_exp (by positivity)
          have h10_ge : (1 : ℝ) ≤ (10 : ℝ) ^ 30 := by norm_num
          have hprod : C₁ ^ L' * ((S₀.factorial : ℝ) + 1) ≤
              (C₁ ^ L') * (C₂ ^ (L' + S₀)) * ((S₀.factorial : ℝ) + 1) * Real.exp (20 * (S₀ : ℝ)) * ((10 : ℝ) ^ 30) := by
            calc C₁ ^ L' * ((S₀.factorial : ℝ) + 1) = C₁ ^ L' * 1 * ((S₀.factorial : ℝ) + 1) * 1 * 1 := by ring
              _ ≤ _ := by gcongr
          have hle : (S₀.factorial : ℝ) * C₁ ^ L' ≤ C₁ ^ L' * ((S₀.factorial : ℝ) + 1) := by
            nlinarith only [pow_nonneg (by linarith only [hC₁] : (0 : ℝ) ≤ C₁) L']
          exact (hle.trans hprod).trans habsorb
        have h2 : (s : ℝ) * (2 : ℝ) ^ s ≤ Real.exp (2 * (B : ℝ)) := by
          have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [exp_one_gt_271]
          have hBe : (B : ℝ) ≤ Real.exp (B : ℝ) := by linarith only [Real.add_one_le_exp (B : ℝ)]
          have hsB : (s : ℝ) ≤ (B : ℝ) := by
            have : (s : ℝ) ≤ (S₀ : ℝ) := by exact_mod_cast hs.le
            linarith only [this, hS0_le_B]
          have h2s : (2 : ℝ) ^ s ≤ Real.exp (B : ℝ) := by
            calc (2 : ℝ) ^ s ≤ (Real.exp 1) ^ s := pow_le_pow_left₀ (by norm_num) h2e s
              _ = Real.exp (s : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
              _ ≤ Real.exp (B : ℝ) := Real.exp_le_exp.mpr hsB
          calc (s : ℝ) * (2 : ℝ) ^ s ≤ Real.exp (B : ℝ) * Real.exp (B : ℝ) :=
                mul_le_mul (hsB.trans hBe) h2s (by positivity) (Real.exp_pos _).le
            _ = Real.exp (2 * (B : ℝ)) := by rw [← Real.exp_add]; ring_nf
        have h3B : 3 * (B : ℝ) ≤ (B : ℝ) * (S₀ : ℝ) := by
          have : (S₀ : ℝ) = 250000 * (d : ℝ) := by rw [hS₀_def]; push_cast; ring
          have hS0_ge : (3 : ℝ) ≤ (S₀ : ℝ) := by linarith only [this, hd_r_ge1]
          nlinarith only [hS0_ge, hB_r_ge]
        calc (s : ℝ) * (2 : ℝ) ^ s * (S₀.factorial : ℝ) * C₁ ^ L'
            = ((s : ℝ) * (2 : ℝ) ^ s) * ((S₀.factorial : ℝ) * C₁ ^ L') := by ring
          _ ≤ Real.exp (2 * (B : ℝ)) * Real.exp (B : ℝ) := mul_le_mul h2 h1 (by positivity) (Real.exp_pos _).le
          _ = Real.exp (3 * (B : ℝ)) := by rw [← Real.exp_add]; ring_nf
          _ ≤ Real.exp ((B : ℝ) * (S₀ : ℝ)) := Real.exp_le_exp.mpr h3B
      have hRnext_sig : Real.pi * ((R_next : ℝ) + 1) ^ 2 * (L' : ℝ) ≤ (25 / 2 : ℝ) * (N : ℝ) * (L' : ℝ) := by
        have hpi : Real.pi ≤ 315 / 100 := by linarith only [Real.pi_lt_d2]
        have hfl : (R_next : ℝ) ≤ (23 / 20 : ℝ) * (R : ℝ) := Nat.floor_le (by positivity)
        have hR1000 : (1000 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge1000
        have h1 : Real.pi * ((R_next : ℝ) + 1) ^ 2 ≤ (25 / 2 : ℝ) * (N : ℝ) := by
          have hsq : ((R_next : ℝ) + 1) ^ 2 ≤ 4 * (R : ℝ) ^ 2 := by
            nlinarith only [hfl, hR1000, Nat.cast_nonneg (α := ℝ) R_next]
          nlinarith only [hpi, hsq, hN_lo, sq_nonneg (R : ℝ)]
        exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
      have hω_err : ‖(ω : ℂ) - ξ‖ ≤ Real.exp (-(8 * (10 : ℝ) ^ 9) * (d : ℝ) ^ 2 * L) := hlt.le
      calc ((s : ℝ) * (2 : ℝ) ^ s * (S₀.factorial : ℝ) * C₁ ^ L') *
            Real.exp (Real.pi * ((R_next : ℝ) + 1) ^ 2 * (L' : ℝ) + 206 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ)) *
            ‖(ω : ℂ) - ξ‖
          ≤ Real.exp ((B : ℝ) * (S₀ : ℝ)) *
              Real.exp ((25 / 2 : ℝ) * (N : ℝ) * (L' : ℝ) + 206 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ)) *
              Real.exp (-(8 * (10 : ℝ) ^ 9) * (d : ℝ) ^ 2 * L) := by gcongr
        _ = Real.exp ((25 / 2 : ℝ) * (N : ℝ) * (L' : ℝ) + 207 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ) -
              8 * (10 : ℝ) ^ 9 * (d : ℝ) ^ 2 * L) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-(19 / 20 : ℝ) * (N : ℝ) * (S₀ : ℝ) +
              (25 / 2 : ℝ) * (N : ℝ) * (L' : ℝ) + 205 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ)) := by
            apply Real.exp_le_exp.mpr
            have hN_le_101N0 : (N : ℝ) ≤ 101 * (N₀ : ℝ) := by
              have hK_r : (K : ℝ) = 100 * (N₀ : ℝ) := by rw [hK_def]; push_cast; ring
              have hB_le_N0 : (B : ℝ) ≤ (N₀ : ℝ) := by nlinarith only [hN₀_lo_r, hd_r_ge1, hB_r_ge]
              push_cast at hN_lt_KB
              linarith only [hN_lt_KB, hK_r, hB_le_N0]
            have hS0_r : (S₀ : ℝ) = 250000 * (d : ℝ) := by rw [hS₀_def]; push_cast; ring
            have hN_dB : (N : ℝ) ≤ 336532 * (d : ℝ) * (B : ℝ) := by nlinarith only [hN_le_101N0, hN₀_hi_r]
            have hB_dB : (B : ℝ) ≤ (d : ℝ) * (B : ℝ) := by nlinarith only [hd_r_ge1, hB_r_ge]
            have hS0_nn : (0 : ℝ) ≤ (S₀ : ℝ) := Nat.cast_nonneg _
            have hLHS : (19 / 20 : ℝ) * (N : ℝ) * (S₀ : ℝ) + 2 * (B : ℝ) * (S₀ : ℝ) ≤
                (336532 + 2) * (d : ℝ) * (B : ℝ) * (250000 * (d : ℝ)) := by
              rw [← hS0_r]; nlinarith only [hN_dB, hB_dB, hS0_nn]
            have hRHS : (336532 + 2) * (d : ℝ) * (B : ℝ) * (250000 * (d : ℝ)) ≤
                8 * (10 : ℝ) ^ 9 * (d : ℝ) ^ 2 * L := by
              have hcoef : ((336532 + 2) * 250000 : ℝ) / 199 ≤ 8 * (10 : ℝ) ^ 9 := by norm_num
              have hd2_nn : (0 : ℝ) ≤ (d : ℝ) ^ 2 := sq_nonneg _
              have hL_nn : (0 : ℝ) ≤ L := by linarith only [hB_le_L199, hB_r_ge]
              calc (336532 + 2) * (d : ℝ) * (B : ℝ) * (250000 * (d : ℝ))
                  = ((336532 + 2) * 250000 : ℝ) * (d : ℝ) ^ 2 * (B : ℝ) := by ring
                _ ≤ ((336532 + 2) * 250000 : ℝ) * (d : ℝ) ^ 2 * (L / 199) := by gcongr
                _ = (((336532 + 2) * 250000 : ℝ) / 199) * (d : ℝ) ^ 2 * L := by ring
                _ ≤ (8 * (10 : ℝ) ^ 9) * (d : ℝ) ^ 2 * L := by gcongr
            linarith only [hLHS, hRHS]
    -- Combine Step A and Step B using ‖E₀(gaussPt p)‖ >= 1/2
    have hF_s_bound : ‖iteratedDeriv s F_aux (gaussPt p)‖ ≤
        Real.exp (-(19 / 20 : ℝ) * (N : ℝ) * (S₀ : ℝ) +
          (25 / 2 : ℝ) * (N : ℝ) * (L' : ℝ) + 206 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ)) := by
      have hE0_p_low : (1 / 2 : ℝ) ^ L' ≤ ‖E₀ (gaussPt p) ^ L'‖ := by
        rw [norm_pow]
        exact pow_le_pow_left₀ (by norm_num) (hE₀_low p.1 p.2) L'
      have hprod_le : ‖E₀ (gaussPt p) ^ L'‖ * ‖iteratedDeriv s F_aux (gaussPt p)‖ ≤
          (2 * (S₀.factorial : ℝ) + 1) *
            Real.exp (-(19 / 20 : ℝ) * (N : ℝ) * (S₀ : ℝ) +
              (25 / 2 : ℝ) * (N : ℝ) * (L' : ℝ) + 205 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ)) := by
        rw [← norm_mul]
        have hsub : E₀ (gaussPt p) ^ L' * iteratedDeriv s F_aux (gaussPt p) =
            iteratedDeriv s G_aux (gaussPt p) -
              ∑ r ∈ Finset.range s, (s.choose (s - r) : ℂ) *
                iteratedDeriv (s - r) (fun w => E₀ w ^ L') (gaussPt p) *
                iteratedDeriv r F_aux (gaussPt p) := eq_sub_of_add_eq hLeib.symm
        rw [hsub]
        have htri := norm_sub_le (iteratedDeriv s G_aux (gaussPt p))
          (∑ r ∈ Finset.range s, (s.choose (s - r) : ℂ) *
            iteratedDeriv (s - r) (fun w => E₀ w ^ L') (gaussPt p) *
            iteratedDeriv r F_aux (gaussPt p))
        linarith only [htri, hG_s_bound, htail_le]
      have hmul2L : ‖iteratedDeriv s F_aux (gaussPt p)‖ ≤
          (2 : ℝ) ^ L' * (2 * (S₀.factorial : ℝ) + 1) *
            Real.exp (-(19 / 20 : ℝ) * (N : ℝ) * (S₀ : ℝ) +
              (25 / 2 : ℝ) * (N : ℝ) * (L' : ℝ) + 205 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ)) := by
        have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ L' := by positivity
        have h1 : (1 / 2 : ℝ) ^ L' * ‖iteratedDeriv s F_aux (gaussPt p)‖ ≤
            (2 * (S₀.factorial : ℝ) + 1) *
              Real.exp (-(19 / 20 : ℝ) * (N : ℝ) * (S₀ : ℝ) +
                (25 / 2 : ℝ) * (N : ℝ) * (L' : ℝ) + 205 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ)) :=
          (mul_le_mul_of_nonneg_right hE0_p_low (norm_nonneg _)).trans hprod_le
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ L')
        have hcancel : (2 : ℝ) ^ L' * ((1 / 2 : ℝ) ^ L' * ‖iteratedDeriv s F_aux (gaussPt p)‖) =
            ‖iteratedDeriv s F_aux (gaussPt p)‖ := by
          rw [← mul_assoc, ← mul_pow]; norm_num
        rw [hcancel] at h2
        linarith
      refine hmul2L.trans ?_
      have hpref : (2 : ℝ) ^ L' * (2 * (S₀.factorial : ℝ) + 1) ≤ Real.exp ((B : ℝ) * (S₀ : ℝ)) := by
        have h2L : (2 : ℝ) ^ L' ≤ Real.exp (B : ℝ) := by
          have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [exp_one_gt_271]
          calc (2 : ℝ) ^ L' ≤ (Real.exp 1) ^ L' := pow_le_pow_left₀ (by norm_num) h2e L'
            _ = Real.exp (L' : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
            _ ≤ Real.exp (B : ℝ) := Real.exp_le_exp.mpr (by
                have : (L' : ℝ) = 10000 * (d : ℝ) := by rw [hL'_def]; push_cast; ring
                linarith only [this, hd_r_le, hB_r_ge])
        have hfac : 2 * (S₀.factorial : ℝ) + 1 ≤ Real.exp (B : ℝ) := by
          have hC1_ge : (1 : ℝ) ≤ C₁ ^ L' := one_le_pow₀ hC₁
          have hC2_ge : (1 : ℝ) ≤ C₂ ^ (L' + S₀) := one_le_pow₀ hC₂
          have he_ge : (1 : ℝ) ≤ Real.exp (20 * (S₀ : ℝ)) := Real.one_le_exp (by positivity)
          have h10_ge : (2 : ℝ) ≤ (10 : ℝ) ^ 30 := by norm_num
          have hprod : 2 * ((S₀.factorial : ℝ) + 1) ≤
              (C₁ ^ L') * (C₂ ^ (L' + S₀)) * ((S₀.factorial : ℝ) + 1) * Real.exp (20 * (S₀ : ℝ)) * ((10 : ℝ) ^ 30) := by
            calc 2 * ((S₀.factorial : ℝ) + 1) = 1 * 1 * ((S₀.factorial : ℝ) + 1) * 1 * 2 := by ring
              _ ≤ _ := by gcongr
          linarith only [hprod, habsorb]
        have h2B : 2 * (B : ℝ) ≤ (B : ℝ) * (S₀ : ℝ) := by
          have : (S₀ : ℝ) = 250000 * (d : ℝ) := by rw [hS₀_def]; push_cast; ring
          have hS0_ge : (2 : ℝ) ≤ (S₀ : ℝ) := by linarith only [this, hd_r_ge1]
          nlinarith only [hS0_ge, hB_r_ge]
        calc (2 : ℝ) ^ L' * (2 * (S₀.factorial : ℝ) + 1)
            ≤ Real.exp (B : ℝ) * Real.exp (B : ℝ) := mul_le_mul h2L hfac (by positivity) (Real.exp_pos _).le
          _ = Real.exp (2 * (B : ℝ)) := by rw [← Real.exp_add]; ring_nf
          _ ≤ Real.exp ((B : ℝ) * (S₀ : ℝ)) := Real.exp_le_exp.mpr h2B
      calc (2 : ℝ) ^ L' * (2 * (S₀.factorial : ℝ) + 1) *
            Real.exp (-(19 / 20 : ℝ) * (N : ℝ) * (S₀ : ℝ) +
              (25 / 2 : ℝ) * (N : ℝ) * (L' : ℝ) + 205 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ))
          ≤ Real.exp ((B : ℝ) * (S₀ : ℝ)) *
              Real.exp (-(19 / 20 : ℝ) * (N : ℝ) * (S₀ : ℝ) +
                (25 / 2 : ℝ) * (N : ℝ) * (L' : ℝ) + 205 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ)) := by gcongr
        _ = Real.exp (-(19 / 20 : ℝ) * (N : ℝ) * (S₀ : ℝ) +
              (25 / 2 : ℝ) * (N : ℝ) * (L' : ℝ) + 206 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ)) := by
            rw [← Real.exp_add]; congr 1; ring
    -- Step C: Compare with Gaussian-integer Liouville lower bound on aeval ξ (R_re p s) + I * aeval ξ (R_im p s)!
    have hA_val : (1 : ℝ) ≤ (1 / 2 : ℝ) * Real.exp (207 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ)) := by
      have hS0_ge1 : (1 : ℝ) ≤ (S₀ : ℝ) := by exact_mod_cast hS₀_pos
      have harg : (10 : ℝ) ≤ 207 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ) := by
        nlinarith only [hB_r_ge, hS0_ge1, Nat.cast_nonneg (α := ℝ) K]
      have : (2 : ℝ) ≤ Real.exp 10 := by linarith only [Real.add_one_le_exp (10 : ℝ)]
      have h2 := this.trans (Real.exp_le_exp.mpr harg)
      linarith
    have hlio := liouville_gauss hq_irred (hd_def ▸ hd_ne) hξ hne_val (hR_deg p s hs).1 (hR_deg p s hs).2
      hA_val (hR_l1 p s hp_cap hs).1 (hR_l1 p s hp_cap hs).2
    rw [← hd_def] at hlio
    have hval_upper : ‖aeval ξ (R_re p s) + Complex.I * aeval ξ (R_im p s)‖ ≤
        2 * Real.exp (-(19 / 20 : ℝ) * (N : ℝ) * (S₀ : ℝ) +
          (25 / 2 : ℝ) * (N : ℝ) * (L' : ℝ) + 208 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ)) := by
      have hDBs_pos : (0 : ℝ) < (D_B : ℝ) ^ s := by positivity
      have hDBs_le : (D_B : ℝ) ^ s ≤ Real.exp (2 * (B : ℝ) * (S₀ : ℝ)) := by
        calc (D_B : ℝ) ^ s ≤ (Real.exp (2 * (B : ℝ))) ^ s :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hDB_le_exp s
          _ = Real.exp (2 * (B : ℝ) * (s : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
          _ ≤ Real.exp (2 * (B : ℝ) * (S₀ : ℝ)) := by
              apply Real.exp_le_exp.mpr
              have : (s : ℝ) ≤ (S₀ : ℝ) := by exact_mod_cast hs.le
              nlinarith only [this, Nat.cast_nonneg (α := ℝ) B]
      have hdiv_norm : ‖(aeval ξ (R_re p s) + Complex.I * aeval ξ (R_im p s)) / ((D_B : ℕ) : ℂ) ^ s‖ =
          ‖aeval ξ (R_re p s) + Complex.I * aeval ξ (R_im p s)‖ / (D_B : ℝ) ^ s := by
        rw [norm_div, norm_pow, Complex.norm_natCast]
      have htri : ‖aeval ξ (R_re p s) + Complex.I * aeval ξ (R_im p s)‖ / (D_B : ℝ) ^ s ≤
          ‖iteratedDeriv s F_aux (gaussPt p)‖ +
            ‖iteratedDeriv s F_aux (gaussPt p) -
              (aeval ξ (R_re p s) + Complex.I * aeval ξ (R_im p s)) / ((D_B : ℕ) : ℂ) ^ s‖ := by
        rw [← hdiv_norm]
        have := norm_sub_le (iteratedDeriv s F_aux (gaussPt p))
          (iteratedDeriv s F_aux (gaussPt p) -
            (aeval ξ (R_re p s) + Complex.I * aeval ξ (R_im p s)) / ((D_B : ℕ) : ℂ) ^ s)
        simpa using this
      have happ_tiny : Real.exp (206 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ)) * ‖(ω : ℂ) - ξ‖ ≤
          Real.exp (-(19 / 20 : ℝ) * (N : ℝ) * (S₀ : ℝ) +
            (25 / 2 : ℝ) * (N : ℝ) * (L' : ℝ) + 206 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ)) := by
        have h1 : ‖(ω : ℂ) - ξ‖ ≤ Real.exp (-(8 * (10 : ℝ) ^ 9) * (d : ℝ) ^ 2 * L) := hlt.le
        calc Real.exp (206 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ)) * ‖(ω : ℂ) - ξ‖
            ≤ Real.exp (206 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ)) *
                Real.exp (-(8 * (10 : ℝ) ^ 9) * (d : ℝ) ^ 2 * L) := by gcongr
          _ = Real.exp (206 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ) - 8 * (10 : ℝ) ^ 9 * (d : ℝ) ^ 2 * L) := by
              rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (-(19 / 20 : ℝ) * (N : ℝ) * (S₀ : ℝ) +
                (25 / 2 : ℝ) * (N : ℝ) * (L' : ℝ) + 206 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ)) := by
              apply Real.exp_le_exp.mpr
              have hN_le_101N0 : (N : ℝ) ≤ 101 * (N₀ : ℝ) := by
                have hK_r : (K : ℝ) = 100 * (N₀ : ℝ) := by rw [hK_def]; push_cast; ring
                have hB_le_N0 : (B : ℝ) ≤ (N₀ : ℝ) := by nlinarith only [hN₀_lo_r, hd_r_ge1, hB_r_ge]
                push_cast at hN_lt_KB
                linarith only [hN_lt_KB, hK_r, hB_le_N0]
              have hS0_r : (S₀ : ℝ) = 250000 * (d : ℝ) := by rw [hS₀_def]; push_cast; ring
              have hN_dB : (N : ℝ) ≤ 336532 * (d : ℝ) * (B : ℝ) := by nlinarith only [hN_le_101N0, hN₀_hi_r]
              have hS0_nn : (0 : ℝ) ≤ (S₀ : ℝ) := Nat.cast_nonneg _
              have hNL_nn : (0 : ℝ) ≤ (25 / 2 : ℝ) * (N : ℝ) * (L' : ℝ) := by positivity
              have hLHS : (19 / 20 : ℝ) * (N : ℝ) * (S₀ : ℝ) ≤ 336532 * (d : ℝ) * (B : ℝ) * (250000 * (d : ℝ)) := by
                rw [← hS0_r]; nlinarith only [hN_dB, hS0_nn]
              have hRHS : 336532 * (d : ℝ) * (B : ℝ) * (250000 * (d : ℝ)) ≤ 8 * (10 : ℝ) ^ 9 * (d : ℝ) ^ 2 * L := by
                have hcoef : (336532 * 250000 : ℝ) / 199 ≤ 8 * (10 : ℝ) ^ 9 := by norm_num
                have hd2_nn : (0 : ℝ) ≤ (d : ℝ) ^ 2 := sq_nonneg _
                have hL_nn : (0 : ℝ) ≤ L := by linarith only [hB_le_L199, hB_r_ge]
                calc 336532 * (d : ℝ) * (B : ℝ) * (250000 * (d : ℝ))
                    = (336532 * 250000 : ℝ) * (d : ℝ) ^ 2 * (B : ℝ) := by ring
                  _ ≤ (336532 * 250000 : ℝ) * (d : ℝ) ^ 2 * (L / 199) := by gcongr
                  _ = ((336532 * 250000 : ℝ) / 199) * (d : ℝ) ^ 2 * L := by ring
                  _ ≤ (8 * (10 : ℝ) ^ 9) * (d : ℝ) ^ 2 * L := by gcongr
              linarith only [hLHS, hRHS, hNL_nn]
      have hdiv_le : ‖aeval ξ (R_re p s) + Complex.I * aeval ξ (R_im p s)‖ / (D_B : ℝ) ^ s ≤
          2 * Real.exp (-(19 / 20 : ℝ) * (N : ℝ) * (S₀ : ℝ) +
            (25 / 2 : ℝ) * (N : ℝ) * (L' : ℝ) + 206 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ)) := by
        have happ := hF_approx p s hp_cap hs
        linarith only [htri, hF_s_bound, happ, happ_tiny]
      rw [div_le_iff₀ hDBs_pos] at hdiv_le
      calc ‖aeval ξ (R_re p s) + Complex.I * aeval ξ (R_im p s)‖
          ≤ 2 * Real.exp (-(19 / 20 : ℝ) * (N : ℝ) * (S₀ : ℝ) +
              (25 / 2 : ℝ) * (N : ℝ) * (L' : ℝ) + 206 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ)) *
              Real.exp (2 * (B : ℝ) * (S₀ : ℝ)) :=
            hdiv_le.trans (mul_le_mul_of_nonneg_left hDBs_le (by positivity))
        _ = 2 * Real.exp (-(19 / 20 : ℝ) * (N : ℝ) * (S₀ : ℝ) +
              (25 / 2 : ℝ) * (N : ℝ) * (L' : ℝ) + 208 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ)) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    -- Bound the Liouville product from above and get < 1!
    have hlio_prod_lt : ‖aeval ξ (R_re p s) + Complex.I * aeval ξ (R_im p s)‖ *
        ((2 * ((1 / 2 : ℝ) * Real.exp (207 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ)))) ^ (2 * d - 1) *
          max 1 ‖ξ‖ ^ (d + S₀) * (toC q).mahlerMeasure ^ (2 * (d + S₀))) < 1 := by
      have h2half : 2 * ((1 / 2 : ℝ) * Real.exp (207 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ))) =
          Real.exp (207 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ)) := by ring
      rw [h2half, ← Real.exp_nat_mul]
      have hmax_le : max 1 ‖ξ‖ ^ (d + S₀) ≤ Real.exp (2 * (B : ℝ) * (S₀ : ℝ)) := by
        have hm3 : max 1 ‖ξ‖ ≤ 3 := max_le (by norm_num) hξ_norm
        have h3e : (3 : ℝ) ≤ Real.exp 2 := by
          have : (271 / 100 : ℝ) ^ 2 < (Real.exp 1) ^ 2 :=
            pow_lt_pow_left₀ exp_one_gt_271 (by norm_num) (by norm_num)
          rw [← Real.exp_nat_mul, mul_one] at this
          linarith [show (3 : ℝ) < (271 / 100 : ℝ) ^ 2 by norm_num]
        calc max 1 ‖ξ‖ ^ (d + S₀) ≤ (Real.exp 2) ^ (d + S₀) :=
              pow_le_pow_left₀ (by positivity) (hm3.trans h3e) _
          _ = Real.exp (2 * ((d + S₀ : ℕ) : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
          _ ≤ Real.exp (2 * (B : ℝ) * (S₀ : ℝ)) := by
              apply Real.exp_le_exp.mpr
              have hdS : ((d + S₀ : ℕ) : ℝ) ≤ 2 * (S₀ : ℝ) := by
                have : (S₀ : ℝ) = 250000 * (d : ℝ) := by rw [hS₀_def]; push_cast; ring
                push_cast; linarith only [this, hd_r_ge1]
              nlinarith only [hdS, hB_r_ge, Nat.cast_nonneg (α := ℝ) S₀]
      have hM_pow : (toC q).mahlerMeasure ^ (2 * (d + S₀)) ≤ Real.exp (401 * (B : ℝ) * (S₀ : ℝ)) := by
        rw [hM_eq_exp, ← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        have hS0_r : (S₀ : ℝ) = 250000 * (d : ℝ) := by rw [hS₀_def]; push_cast; ring
        have hdS : ((2 * (d + S₀) : ℕ) : ℝ) ≤ (2001 / 1000 : ℝ) * (S₀ : ℝ) := by
          push_cast; linarith only [hS0_r]
        nlinarith only [hdS, hL_le_200B, Nat.cast_nonneg (α := ℝ) S₀, Nat.cast_nonneg (α := ℝ) B]
      have h2_le_exp : (2 : ℝ) ≤ Real.exp ((B : ℝ) * (S₀ : ℝ)) := by
        have : (2 : ℝ) ≤ (B : ℝ) * (S₀ : ℝ) := by
          have : (S₀ : ℝ) = 250000 * (d : ℝ) := by rw [hS₀_def]; push_cast; ring
          nlinarith only [this, hd_r_ge1, hB_r_ge]
        linarith only [this, Real.add_one_le_exp ((B : ℝ) * (S₀ : ℝ))]
      calc ‖aeval ξ (R_re p s) + Complex.I * aeval ξ (R_im p s)‖ *
            (Real.exp (((2 * d - 1 : ℕ) : ℝ) * (207 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ))) *
              max 1 ‖ξ‖ ^ (d + S₀) * (toC q).mahlerMeasure ^ (2 * (d + S₀)))
          ≤ (Real.exp ((B : ℝ) * (S₀ : ℝ)) *
              Real.exp (-(19 / 20 : ℝ) * (N : ℝ) * (S₀ : ℝ) +
                (25 / 2 : ℝ) * (N : ℝ) * (L' : ℝ) + 208 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ))) *
            (Real.exp (((2 * d - 1 : ℕ) : ℝ) * (207 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ))) *
              Real.exp (2 * (B : ℝ) * (S₀ : ℝ)) * Real.exp (401 * (B : ℝ) * (S₀ : ℝ))) := by
            have hvu' : ‖aeval ξ (R_re p s) + Complex.I * aeval ξ (R_im p s)‖ ≤
                Real.exp ((B : ℝ) * (S₀ : ℝ)) *
                  Real.exp (-(19 / 20 : ℝ) * (N : ℝ) * (S₀ : ℝ) +
                    (25 / 2 : ℝ) * (N : ℝ) * (L' : ℝ) + 208 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ)) :=
              hval_upper.trans (mul_le_mul_of_nonneg_right h2_le_exp (Real.exp_pos _).le)
            have hM_nn : 0 ≤ (toC q).mahlerMeasure := by rw [hM_eq_exp]; exact (Real.exp_pos L).le
            have hmax_nn : 0 ≤ max (1 : ℝ) ‖ξ‖ := le_trans zero_le_one (le_max_left _ _)
            gcongr <;> positivity
        _ = Real.exp (-(19 / 20 : ℝ) * (N : ℝ) * (S₀ : ℝ) + (25 / 2 : ℝ) * (N : ℝ) * (L' : ℝ) +
              (209 + 207 * ((2 * d - 1 : ℕ) : ℝ) + 403) * (B : ℝ) * (S₀ : ℝ) +
              (202 + 202 * ((2 * d - 1 : ℕ) : ℝ)) * (K : ℝ)) := by
            simp only [← Real.exp_add]; congr 1; ring
        _ < Real.exp 0 := by
            apply Real.exp_lt_exp.mpr
            have h2d1 : ((2 * d - 1 : ℕ) : ℝ) = 2 * (d : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega)]; push_cast; ring
            rw [h2d1]
            -- Simplify LHS: (19/20)*N*S₀ - (25/2)*N*L' = (9/20)*N*S₀ = 0.45*N*S₀
            have hSL : (25 / 2 : ℝ) * (N : ℝ) * (L' : ℝ) = (1 / 2 : ℝ) * (N : ℝ) * (S₀ : ℝ) := by
              have : (S₀ : ℝ) = 25 * (L' : ℝ) := by rw [hS₀_def, hL'_def]; push_cast; ring
              rw [this]; ring
            -- Bound 404*d*K <= (40400/250000)*N*S₀ <= (17/100)*N*S₀
            have hK_term : (202 + 202 * (2 * (d : ℝ) - 1)) * (K : ℝ) ≤ (17 / 100 : ℝ) * (N : ℝ) * (S₀ : ℝ) := by
              have hK_r : (K : ℝ) = 100 * (N₀ : ℝ) := by rw [hK_def]; push_cast; ring
              have hS0_r : (S₀ : ℝ) = 250000 * (d : ℝ) := by rw [hS₀_def]; push_cast; ring
              have heq : (202 + 202 * (2 * (d : ℝ) - 1)) * (K : ℝ) = 40400 * (d : ℝ) * (N₀ : ℝ) := by
                rw [hK_r]; ring
              rw [heq, hS0_r]
              have h404 : (40400 : ℝ) ≤ (17 / 100 : ℝ) * 250000 := by norm_num
              nlinarith only [h404, hN_ge_N0, hd_r_ge1, Nat.cast_nonneg (α := ℝ) N₀]
            -- Bound (405 + 414*d)*B*S₀ <= 819*d*B*S₀ < 0.28*3224*d*B*S₀ <= 0.28*N*S₀!
            have hBS_term : (209 + 207 * (2 * (d : ℝ) - 1) + 403) * (B : ℝ) * (S₀ : ℝ) <
                (28 / 100 : ℝ) * (N : ℝ) * (S₀ : ℝ) := by
              have hS0_pos_r : (0 : ℝ) < (S₀ : ℝ) := by exact_mod_cast hS₀_pos
              have hB_pos_r : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB_pos
              have h1 : 209 + 207 * (2 * (d : ℝ) - 1) + 403 ≤ 819 * (d : ℝ) := by linarith only [hd_r_ge1]
              have h2 : 819 * (d : ℝ) * (B : ℝ) < (28 / 100 : ℝ) * (N : ℝ) := by
                have hN_dB : 3224 * (d : ℝ) * (B : ℝ) ≤ (N : ℝ) := hN₀_lo_r.trans hN_ge_N0
                have hdB_pos : 0 < (d : ℝ) * (B : ℝ) := by positivity
                nlinarith only [hN_dB, hdB_pos]
              have h3 : (209 + 207 * (2 * (d : ℝ) - 1) + 403) * (B : ℝ) ≤ 819 * (d : ℝ) * (B : ℝ) :=
                mul_le_mul_of_nonneg_right h1 hB_pos_r.le
              nlinarith only [h2, h3, hS0_pos_r]
            linarith only [hSL, hK_term, hBS_term]
        _ = 1 := Real.exp_zero
    change 1 ≤ ‖aeval ξ (R_re p s) + Complex.I * aeval ξ (R_im p s)‖ *
      ((2 * ((1 / 2 : ℝ) * Real.exp (207 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ)))) ^ (2 * d - 1) *
        max 1 ‖ξ‖ ^ (d + S₀) * (toC q).mahlerMeasure ^ (2 * (d + S₀))) at hlio
    linarith only [hlio, hlio_prod_lt]


private noncomputable def R_part_aux {K L' d : ℕ} (D_B : ℕ) (c : ℕ → ℕ → ℤ)
    (uv : Fin K → ℤ → ℤ → ℕ → ℤ)
    (y : Fin K × Fin L' × Fin d → ℤ) (p : ℤ × ℤ) (s : ℕ) : Polynomial ℤ :=
  ∑ k : Fin K, ∑ l : Fin L', ∑ j : Fin d, ∑ r ∈ Finset.range (s + 1),
    Polynomial.C (y (k, l, j) * ((s.choose r : ℤ) * (uv k p.1 p.2 r *
      ((D_B : ℤ) ^ (s - r) * (c l.1 (s - r) * (2 : ℤ) ^ (s - r)))))) *
      Polynomial.X ^ (j.1 + (s - r))

set_option maxHeartbeats 800000 in
private theorem siegel_step_aux
    {q : Polynomial ℤ} {ξ : ℂ}
    {B L' S₀ R₀ N₀ K D_B : ℕ} {R_cap C₁ C₂ : ℝ}
    {c : ℕ → ℕ → ℤ} {uP vP : Fin K → ℤ → ℤ → ℕ → ℤ}
    (hL'_def : L' = 10000 * q.natDegree)
    (hS₀_def : S₀ = 250000 * q.natDegree)
    (hN₀_def : N₀ = (diskFinset R₀).card)
    (hK_def : K = 100 * N₀)
    (hRcap_def : R_cap = 5 * Real.sqrt ((K + B : ℕ) : ℝ))
    (hd1 : 1 ≤ q.natDegree)
    (hd_pos : 0 < q.natDegree)
    (hd_r_ge1 : (1 : ℝ) ≤ (q.natDegree : ℝ))
    (hd_r_le : (q.natDegree : ℝ) ≤ 3 * (10 : ℝ) ^ 14)
    (hq_ne : q ≠ 0)
    (hξ : Polynomial.aeval ξ q = 0)
    (hB_r_ge : (10 : ℝ) ^ 47 ≤ (B : ℝ))
    (hR₀_sq_hi : (R₀ : ℝ) ^ 2 ≤ 1041 * (q.natDegree : ℝ) * (B : ℝ))
    (hN₀_lo_r : 3224 * (q.natDegree : ℝ) * (B : ℝ) ≤ (N₀ : ℝ))
    (hN₀_hi_r : (N₀ : ℝ) ≤ 3332 * (q.natDegree : ℝ) * (B : ℝ))
    (hN₀_pos : 1 ≤ N₀)
    (hS₀_pos : 1 ≤ S₀)
    (hC₁ : 1 ≤ C₁)
    (hC₂ : 1 ≤ C₂)
    (hc_bound : ∀ l s : ℕ, |(c l s : ℝ)| ≤ (s.factorial : ℝ) * C₂ ^ (l + s))
    (hDB_le_exp : (D_B : ℝ) ≤ Real.exp (2 * (B : ℝ)))
    (huvP_bound : ∀ (k : Fin K) (p : ℤ × ℤ) (s : ℕ), ‖gaussPt p‖ + 1 ≤ R_cap →
      |(uP k p.1 p.2 s : ℝ)| ≤ (s.factorial : ℝ) * Real.exp (2 * (B : ℝ) * (s : ℝ) + 101 * (K : ℝ)) ∧
      |(vP k p.1 p.2 s : ℝ)| ≤ (s.factorial : ℝ) * Real.exp (2 * (B : ℝ) * (s : ℝ) + 101 * (K : ℝ)))
    (hq1_pow_le : ((∑ i ∈ Finset.range (q.natDegree + 1), (q.coeff i).natAbs : ℕ) : ℝ) ^ (q.natDegree + S₀) ≤
      Real.exp (201 * (B : ℝ) * (S₀ : ℝ)))
    (hS0_le_B : (S₀ : ℝ) + 1 ≤ (B : ℝ))
    (hK_le_B2 : (K : ℝ) ≤ (B : ℝ) ^ 2)
    (habsorb : (C₁ ^ L') * (C₂ ^ (L' + S₀)) * ((S₀.factorial : ℝ) + 1) *
      Real.exp (20 * (S₀ : ℝ)) * ((10 : ℝ) ^ 30) ≤ Real.exp (B : ℝ)) :
    ∃ y : Fin K × Fin L' × Fin q.natDegree → ℤ,
      y ≠ 0 ∧
      (∀ idx, |(y idx : ℝ)| ≤ Real.exp (204 * (B : ℝ) * (S₀ : ℝ) + 101 * (K : ℝ))) ∧
      (∀ p ∈ diskFinset R₀, ∀ s < S₀,
        aeval ξ (R_part_aux D_B c uP y p s) + Complex.I * aeval ξ (R_part_aux D_B c vP y p s) = 0) := by
  set d : ℕ := q.natDegree
  set q1 : ℕ := ∑ i ∈ Finset.range (d + 1), (q.coeff i).natAbs
  change (1 : ℝ) ≤ (d : ℝ) at hd_r_ge1
  change (d : ℝ) ≤ 3 * (10 : ℝ) ^ 14 at hd_r_le
  change (R₀ : ℝ) ^ 2 ≤ 1041 * (d : ℝ) * (B : ℝ) at hR₀_sq_hi
  change 3224 * (d : ℝ) * (B : ℝ) ≤ (N₀ : ℝ) at hN₀_lo_r
  change (N₀ : ℝ) ≤ 3332 * (d : ℝ) * (B : ℝ) at hN₀_hi_r
  change (q1 : ℝ) ^ (d + S₀) ≤ Real.exp (201 * (B : ℝ) * (S₀ : ℝ)) at hq1_pow_le
  let red : ∀ n : ℕ, n ≤ d + S₀ → Fin d → ℤ := fun n hn =>
    (pow_reduction_uniform q hd1 hξ (d + S₀) hn).choose
  have hred_eq : ∀ (n : ℕ) (hn : n ≤ d + S₀),
      (q.leadingCoeff : ℂ) ^ (d + S₀) * ξ ^ n = ∑ ν : Fin d, (red n hn ν : ℂ) * ξ ^ (ν : ℕ) :=
    fun n hn => (pow_reduction_uniform q hd1 hξ (d + S₀) hn).choose_spec.1
  have hred_b : ∀ (n : ℕ) (hn : n ≤ d + S₀),
      ∑ ν : Fin d, (red n hn ν).natAbs ≤ q1 ^ (d + S₀) :=
    fun n hn => (pow_reduction_uniform q hd1 hξ (d + S₀) hn).choose_spec.2
  -- Index sets: ι = diskFinset R₀ × Fin S₀ × Fin d × Fin 2, κ = Fin K × Fin L' × Fin d
  let ι := { p // p ∈ diskFinset R₀ } × Fin S₀ × Fin d × Fin 2
  let κ := Fin K × Fin L' × Fin d
  let mat : ι → κ → ℤ := fun ⟨⟨p, _⟩, s, ν, part⟩ ⟨k, l, j⟩ =>
    ∑ r ∈ Finset.range (s.1 + 1),
      let uv : ℤ := if part.1 = 0 then uP k p.1 p.2 r else vP k p.1 p.2 r
      let hn : j.1 + (s.1 - r) ≤ d + S₀ := by have := j.isLt; have := s.isLt; omega
      (s.1.choose r : ℤ) * uv * (D_B : ℤ) ^ (s.1 - r) * c l.1 (s.1 - r) *
        (2 : ℤ) ^ (s.1 - r) * red (j.1 + (s.1 - r)) hn ν
  have hcard_eq : Fintype.card κ = 2 * Fintype.card ι := by
    dsimp [ι, κ]
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
    rw [← hN₀_def]; change K * (L' * d) = 2 * (N₀ * (S₀ * (d * 2)))
    rw [hK_def, hS₀_def, hL'_def]
    ring
  have hcard_pos : 0 < Fintype.card ι := by
    dsimp [ι]
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
    rw [← hN₀_def]; change 0 < N₀ * (S₀ * (d * 2))
    positivity
  -- Bound row sum of mat
  have hR0_add1_le_Rcap : (R₀ : ℝ) + 1 ≤ R_cap := by
    rw [hRcap_def]
    have h1 : (R₀ : ℝ) ≤ Real.sqrt (1041 * (d : ℝ) * (B : ℝ)) := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) (by positivity)]
      exact hR₀_sq_hi
    have h2 : 1041 * (d : ℝ) * (B : ℝ) ≤ ((K + B : ℕ) : ℝ) := by
      have hK_eq : (K : ℝ) = 100 * (N₀ : ℝ) := by rw [hK_def]; push_cast; ring
      push_cast
      nlinarith only [hK_eq, hN₀_lo_r, hd_r_ge1, hB_r_ge]
    have h3 : Real.sqrt (1041 * (d : ℝ) * (B : ℝ)) ≤ Real.sqrt ((K + B : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt h2
    have h4 : (1 : ℝ) ≤ Real.sqrt ((K + B : ℕ) : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      nlinarith only [h2, hd_r_ge1, hB_r_ge]
    linarith
  have hrow_r : ∀ i : ι, (∑ idx : κ, ((mat i idx).natAbs : ℝ)) ≤
      (1 / 2 : ℝ) * Real.exp (204 * (B : ℝ) * (S₀ : ℝ) + 101 * (K : ℝ)) := by
    rintro ⟨⟨p, hp⟩, s, ν, part⟩
    have hp_cap : ‖gaussPt p‖ + 1 ≤ R_cap := by
      have := norm_gaussPt_le_of_mem hp
      linarith only [this, hR0_add1_le_Rcap]
    have hterm : ∀ idx : κ, ((mat ⟨⟨p, hp⟩, s, ν, part⟩ idx).natAbs : ℝ) ≤
        ((s.1 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * s.1) *
          ((S₀.factorial : ℝ) ^ 2 * C₂ ^ (L' + S₀)) *
          Real.exp (2 * (B : ℝ) * (S₀ : ℝ) + 101 * (K : ℝ)) *
          (q1 : ℝ) ^ (d + S₀) := by
      rintro ⟨k, l, j⟩
      dsimp [mat]
      have htri : ((∑ r ∈ Finset.range (s.1 + 1),
          (s.1.choose r : ℤ) * (if part.1 = 0 then uP k p.1 p.2 r else vP k p.1 p.2 r) *
            (D_B : ℤ) ^ (s.1 - r) * c l.1 (s.1 - r) * (2 : ℤ) ^ (s.1 - r) *
            red (j.1 + (s.1 - r)) (by have := j.isLt; have := s.isLt; omega) ν).natAbs : ℝ) ≤
          ∑ r ∈ Finset.range (s.1 + 1),
            |(s.1.choose r : ℝ)| * |(if part.1 = 0 then (uP k p.1 p.2 r : ℝ) else (vP k p.1 p.2 r : ℝ))| *
              (D_B : ℝ) ^ (s.1 - r) * |(c l.1 (s.1 - r) : ℝ)| * (2 : ℝ) ^ (s.1 - r) *
              |(red (j.1 + (s.1 - r)) (by have := j.isLt; have := s.isLt; omega) ν : ℝ)| := by
        rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs, Int.cast_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
        simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat, abs_mul, abs_pow,
          abs_of_nonneg (Nat.cast_nonneg (α := ℝ) D_B), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        split_ifs <;> rfl
      refine htri.trans ?_
      calc ∑ r ∈ Finset.range (s.1 + 1),
            |(s.1.choose r : ℝ)| * |(if part.1 = 0 then (uP k p.1 p.2 r : ℝ) else (vP k p.1 p.2 r : ℝ))| *
              (D_B : ℝ) ^ (s.1 - r) * |(c l.1 (s.1 - r) : ℝ)| * (2 : ℝ) ^ (s.1 - r) *
              |(red (j.1 + (s.1 - r)) (by have := j.isLt; have := s.isLt; omega) ν : ℝ)|
          ≤ ∑ _r ∈ Finset.range (s.1 + 1),
              (2 : ℝ) ^ (2 * s.1) * ((S₀.factorial : ℝ) ^ 2 * C₂ ^ (L' + S₀)) *
                Real.exp (2 * (B : ℝ) * (S₀ : ℝ) + 101 * (K : ℝ)) * (q1 : ℝ) ^ (d + S₀) := by
            refine Finset.sum_le_sum fun r hr => ?_
            have hr_le : r ≤ s.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
            have hs_lt : s.1 < S₀ := s.isLt
            have hch : |(s.1.choose r : ℝ)| ≤ (2 : ℝ) ^ s.1 := by
              rw [abs_of_nonneg (Nat.cast_nonneg _)]
              exact_mod_cast Nat.choose_le_two_pow s.1 r
            have huv : |(if part.1 = 0 then (uP k p.1 p.2 r : ℝ) else (vP k p.1 p.2 r : ℝ))| ≤
                (S₀.factorial : ℝ) * Real.exp (2 * (B : ℝ) * (r : ℝ) + 101 * (K : ℝ)) := by
              have hb := huvP_bound k p r hp_cap
              have hfac : (r.factorial : ℝ) ≤ (S₀.factorial : ℝ) := by
                exact_mod_cast Nat.factorial_le (by omega)
              split_ifs
              · exact hb.1.trans (mul_le_mul_of_nonneg_right hfac (Real.exp_pos _).le)
              · exact hb.2.trans (mul_le_mul_of_nonneg_right hfac (Real.exp_pos _).le)
            have hDBsr : (D_B : ℝ) ^ (s.1 - r) ≤ Real.exp (2 * (B : ℝ) * ((s.1 - r : ℕ) : ℝ)) := by
              calc (D_B : ℝ) ^ (s.1 - r) ≤ (Real.exp (2 * (B : ℝ))) ^ (s.1 - r) :=
                    pow_le_pow_left₀ (Nat.cast_nonneg _) hDB_le_exp _
                _ = Real.exp (2 * (B : ℝ) * ((s.1 - r : ℕ) : ℝ)) := by
                    rw [← Real.exp_nat_mul]; ring_nf
            have hcs : |(c l.1 (s.1 - r) : ℝ)| ≤ (S₀.factorial : ℝ) * C₂ ^ (L' + S₀) := by
              have h1 := hc_bound l.1 (s.1 - r)
              have hfac : ((s.1 - r).factorial : ℝ) ≤ (S₀.factorial : ℝ) := by
                exact_mod_cast Nat.factorial_le (by omega)
              have hC2pow : C₂ ^ (l.1 + (s.1 - r)) ≤ C₂ ^ (L' + S₀) :=
                pow_le_pow_right₀ hC₂ (by have := l.isLt; omega)
              exact h1.trans (mul_le_mul hfac hC2pow (by positivity) (by positivity))
            have h2pow : (2 : ℝ) ^ (s.1 - r) ≤ (2 : ℝ) ^ s.1 :=
              pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
            have hred_le : |(red (j.1 + (s.1 - r)) (by have := j.isLt; have := s.isLt; omega) ν : ℝ)| ≤
                (q1 : ℝ) ^ (d + S₀) := by
              have hn_rs : j.1 + (s.1 - r) ≤ d + S₀ := by have := j.isLt; have := s.isLt; omega
              have h1 := Finset.single_le_sum (f := fun μ : Fin d =>
                (red (j.1 + (s.1 - r)) hn_rs μ).natAbs)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ ν)
              have h2 : (red (j.1 + (s.1 - r)) hn_rs ν).natAbs ≤ q1 ^ (d + S₀) :=
                h1.trans (hred_b (j.1 + (s.1 - r)) hn_rs)
              have h2r : ((red (j.1 + (s.1 - r)) hn_rs ν).natAbs : ℝ) ≤ (q1 : ℝ) ^ (d + S₀) := by
                exact_mod_cast h2
              rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
              exact h2r
            have hexp_comb : Real.exp (2 * (B : ℝ) * (r : ℝ) + 101 * (K : ℝ)) *
                Real.exp (2 * (B : ℝ) * ((s.1 - r : ℕ) : ℝ)) ≤
                Real.exp (2 * (B : ℝ) * (S₀ : ℝ) + 101 * (K : ℝ)) := by
              rw [← Real.exp_add]
              apply Real.exp_le_exp.mpr
              have hsum : (r : ℝ) + ((s.1 - r : ℕ) : ℝ) = (s.1 : ℝ) := by
                exact_mod_cast Nat.add_sub_of_le hr_le
              have hs_r : (s.1 : ℝ) ≤ (S₀ : ℝ) := by exact_mod_cast hs_lt.le
              nlinarith only [hsum, hs_r, Nat.cast_nonneg (α := ℝ) B]
            calc |(s.1.choose r : ℝ)| *
                  |(if part.1 = 0 then (uP k p.1 p.2 r : ℝ) else (vP k p.1 p.2 r : ℝ))| *
                  (D_B : ℝ) ^ (s.1 - r) * |(c l.1 (s.1 - r) : ℝ)| * (2 : ℝ) ^ (s.1 - r) *
                  |(red (j.1 + (s.1 - r)) (by have := j.isLt; have := s.isLt; omega) ν : ℝ)|
                ≤ (2 : ℝ) ^ s.1 * ((S₀.factorial : ℝ) * Real.exp (2 * (B : ℝ) * (r : ℝ) + 101 * (K : ℝ))) *
                    Real.exp (2 * (B : ℝ) * ((s.1 - r : ℕ) : ℝ)) *
                    ((S₀.factorial : ℝ) * C₂ ^ (L' + S₀)) * (2 : ℝ) ^ s.1 * (q1 : ℝ) ^ (d + S₀) := by
                  gcongr
              _ = ((2 : ℝ) ^ s.1 * (2 : ℝ) ^ s.1) * ((S₀.factorial : ℝ) ^ 2 * C₂ ^ (L' + S₀)) *
                    (Real.exp (2 * (B : ℝ) * (r : ℝ) + 101 * (K : ℝ)) *
                      Real.exp (2 * (B : ℝ) * ((s.1 - r : ℕ) : ℝ))) * (q1 : ℝ) ^ (d + S₀) := by ring
              _ ≤ (2 : ℝ) ^ (2 * s.1) * ((S₀.factorial : ℝ) ^ 2 * C₂ ^ (L' + S₀)) *
                    Real.exp (2 * (B : ℝ) * (S₀ : ℝ) + 101 * (K : ℝ)) * (q1 : ℝ) ^ (d + S₀) := by
                  rw [show (2 : ℝ) ^ s.1 * (2 : ℝ) ^ s.1 = (2 : ℝ) ^ (2 * s.1) by rw [← pow_add, two_mul]]
                  gcongr
        _ = ((s.1 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * s.1) * ((S₀.factorial : ℝ) ^ 2 * C₂ ^ (L' + S₀)) *
              Real.exp (2 * (B : ℝ) * (S₀ : ℝ) + 101 * (K : ℝ)) * (q1 : ℝ) ^ (d + S₀) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    have hcard_κ : (Fintype.card κ : ℝ) = (K : ℝ) * (L' : ℝ) * (d : ℝ) := by
      dsimp [κ]; simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
    have hpref : (Fintype.card κ : ℝ) * (((s.1 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * s.1) *
        ((S₀.factorial : ℝ) ^ 2 * C₂ ^ (L' + S₀))) ≤
        (1 / 2 : ℝ) * Real.exp ((B : ℝ) * (S₀ : ℝ)) := by
      have hfac2 : (S₀.factorial : ℝ) ^ 2 * C₂ ^ (L' + S₀) ≤ Real.exp (2 * (B : ℝ)) := by
        have h1 : (S₀.factorial : ℝ) ≤ Real.exp (B : ℝ) := by
          have hC1_ge : (1 : ℝ) ≤ C₁ ^ L' := one_le_pow₀ hC₁
          have hC2_ge : (1 : ℝ) ≤ C₂ ^ (L' + S₀) := one_le_pow₀ hC₂
          have he_ge : (1 : ℝ) ≤ Real.exp (20 * (S₀ : ℝ)) := Real.one_le_exp (by positivity)
          have h10_ge : (1 : ℝ) ≤ (10 : ℝ) ^ 30 := by norm_num
          have hprod : (S₀.factorial : ℝ) + 1 ≤
              (C₁ ^ L') * (C₂ ^ (L' + S₀)) * ((S₀.factorial : ℝ) + 1) * Real.exp (20 * (S₀ : ℝ)) * ((10 : ℝ) ^ 30) := by
            have h0 : 0 ≤ (S₀.factorial : ℝ) + 1 := by positivity
            calc (S₀.factorial : ℝ) + 1
                = 1 * 1 * ((S₀.factorial : ℝ) + 1) * 1 * 1 := by ring
              _ ≤ (C₁ ^ L') * (C₂ ^ (L' + S₀)) * ((S₀.factorial : ℝ) + 1) * Real.exp (20 * (S₀ : ℝ)) * ((10 : ℝ) ^ 30) := by
                  gcongr
          linarith only [hprod, habsorb]
        have h2 : (S₀.factorial : ℝ) * C₂ ^ (L' + S₀) ≤ Real.exp (B : ℝ) := by
          have hC1_ge : (1 : ℝ) ≤ C₁ ^ L' := one_le_pow₀ hC₁
          have he_ge : (1 : ℝ) ≤ Real.exp (20 * (S₀ : ℝ)) := Real.one_le_exp (by positivity)
          have h10_ge : (1 : ℝ) ≤ (10 : ℝ) ^ 30 := by norm_num
          have hprod : C₂ ^ (L' + S₀) * ((S₀.factorial : ℝ) + 1) ≤
              (C₁ ^ L') * (C₂ ^ (L' + S₀)) * ((S₀.factorial : ℝ) + 1) * Real.exp (20 * (S₀ : ℝ)) * ((10 : ℝ) ^ 30) := by
            calc C₂ ^ (L' + S₀) * ((S₀.factorial : ℝ) + 1)
                = 1 * (C₂ ^ (L' + S₀)) * ((S₀.factorial : ℝ) + 1) * 1 * 1 := by ring
              _ ≤ (C₁ ^ L') * (C₂ ^ (L' + S₀)) * ((S₀.factorial : ℝ) + 1) * Real.exp (20 * (S₀ : ℝ)) * ((10 : ℝ) ^ 30) := by
                  gcongr
          have hle : (S₀.factorial : ℝ) * C₂ ^ (L' + S₀) ≤ C₂ ^ (L' + S₀) * ((S₀.factorial : ℝ) + 1) := by
            nlinarith only [pow_nonneg (by linarith only [hC₂] : (0 : ℝ) ≤ C₂) (L' + S₀)]
          linarith only [hle, hprod, habsorb]
        calc (S₀.factorial : ℝ) ^ 2 * C₂ ^ (L' + S₀)
            = (S₀.factorial : ℝ) * ((S₀.factorial : ℝ) * C₂ ^ (L' + S₀)) := by ring
          _ ≤ Real.exp (B : ℝ) * Real.exp (B : ℝ) :=
              mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le
          _ = Real.exp (2 * (B : ℝ)) := by rw [← Real.exp_add]; ring_nf
      have hsmall : (2 : ℝ) * (Fintype.card κ : ℝ) * ((s.1 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * s.1) ≤
          Real.exp (7 * (B : ℝ)) := by
        have hs_le : (s.1 + 1 : ℕ) ≤ S₀ := s.isLt
        have h2s : (2 : ℝ) ^ (2 * s.1) ≤ Real.exp (2 * (S₀ : ℝ)) := by
          have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [exp_one_gt_271]
          calc (2 : ℝ) ^ (2 * s.1) ≤ (Real.exp 1) ^ (2 * s.1) :=
                pow_le_pow_left₀ (by norm_num) h2e _
            _ = Real.exp ((2 * s.1 : ℕ) : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
            _ ≤ Real.exp (2 * (S₀ : ℝ)) := by
                apply Real.exp_le_exp.mpr
                have : (s.1 : ℝ) ≤ (S₀ : ℝ) := by exact_mod_cast s.isLt.le
                push_cast
                linarith
        have h2S0_le : 2 * (S₀ : ℝ) ≤ (B : ℝ) := by
          have hS0_r : (S₀ : ℝ) = 250000 * (d : ℝ) := by rw [hS₀_def]; push_cast; ring
          linarith only [hS0_r, hd_r_le, hB_r_ge]
        have hKLd : (2 : ℝ) * (Fintype.card κ : ℝ) * ((s.1 + 1 : ℕ) : ℝ) ≤ (B : ℝ) ^ 5 := by
          rw [hcard_κ]
          have hL'_le : (L' : ℝ) ≤ (B : ℝ) := by
            have : (L' : ℝ) = 10000 * (d : ℝ) := by rw [hL'_def]; push_cast; ring
            linarith only [this, hd_r_le, hB_r_ge]
          have hd_le : (d : ℝ) ≤ (B : ℝ) := by linarith only [hd_r_le, hB_r_ge]
          have hs1_le : ((s.1 + 1 : ℕ) : ℝ) ≤ (B : ℝ) := by
            have : ((s.1 + 1 : ℕ) : ℝ) ≤ (S₀ : ℝ) := by exact_mod_cast hs_le
            linarith only [this, hS0_le_B]
          -- Easier: bound directly by exp(5 * B)!
          have hK2 : 2 * (K : ℝ) ≤ (B : ℝ) ^ 2 := by
            have hK_r : (K : ℝ) = 100 * (N₀ : ℝ) := by rw [hK_def]; push_cast; ring
            have hdB : 700000 * (d : ℝ) ≤ (B : ℝ) := by linarith only [hd_r_le, hB_r_ge]
            nlinarith only [hK_r, hN₀_hi_r, hdB, hB_r_ge]
          calc (2 : ℝ) * ((K : ℝ) * (L' : ℝ) * (d : ℝ)) * ((s.1 + 1 : ℕ) : ℝ)
              = (2 * (K : ℝ)) * (L' : ℝ) * (d : ℝ) * ((s.1 + 1 : ℕ) : ℝ) := by ring
            _ ≤ (B : ℝ) ^ 2 * (B : ℝ) * (B : ℝ) * (B : ℝ) := by gcongr
            _ = (B : ℝ) ^ 5 := by ring
        have hB5_exp : (B : ℝ) ^ 5 ≤ Real.exp (5 * (B : ℝ)) := by
          have hBe : (B : ℝ) ≤ Real.exp (B : ℝ) := by linarith only [Real.add_one_le_exp (B : ℝ)]
          calc (B : ℝ) ^ 5 ≤ (Real.exp (B : ℝ)) ^ 5 := pow_le_pow_left₀ (Nat.cast_nonneg _) hBe 5
            _ = Real.exp (5 * (B : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
        calc (2 : ℝ) * (Fintype.card κ : ℝ) * ((s.1 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * s.1)
            ≤ Real.exp (5 * (B : ℝ)) * Real.exp (B : ℝ) :=
              mul_le_mul (hKLd.trans hB5_exp) (h2s.trans (Real.exp_le_exp.mpr h2S0_le)) (by positivity) (Real.exp_pos _).le
          _ = Real.exp (6 * (B : ℝ)) := by rw [← Real.exp_add]; ring_nf
          _ ≤ Real.exp (7 * (B : ℝ)) := Real.exp_le_exp.mpr (by linarith only [hB_r_ge])
      have h9B_le : 9 * (B : ℝ) ≤ (B : ℝ) * (S₀ : ℝ) := by
        have hS0_ge : (9 : ℝ) ≤ (S₀ : ℝ) := by
          have : (S₀ : ℝ) = 250000 * (d : ℝ) := by rw [hS₀_def]; push_cast; ring
          linarith only [this, hd_r_ge1]
        nlinarith only [hS0_ge, hB_r_ge]
      have hmul2 : (2 : ℝ) * ((Fintype.card κ : ℝ) * (((s.1 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * s.1) *
          ((S₀.factorial : ℝ) ^ 2 * C₂ ^ (L' + S₀)))) ≤ Real.exp ((B : ℝ) * (S₀ : ℝ)) := by
        calc (2 : ℝ) * ((Fintype.card κ : ℝ) * (((s.1 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * s.1) *
              ((S₀.factorial : ℝ) ^ 2 * C₂ ^ (L' + S₀))))
            = ((2 : ℝ) * (Fintype.card κ : ℝ) * ((s.1 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * s.1)) *
                ((S₀.factorial : ℝ) ^ 2 * C₂ ^ (L' + S₀)) := by ring
          _ ≤ Real.exp (7 * (B : ℝ)) * Real.exp (2 * (B : ℝ)) :=
              mul_le_mul hsmall hfac2 (by positivity) (Real.exp_pos _).le
          _ = Real.exp (9 * (B : ℝ)) := by rw [← Real.exp_add]; ring_nf
          _ ≤ Real.exp ((B : ℝ) * (S₀ : ℝ)) := Real.exp_le_exp.mpr h9B_le
      linarith
    calc ∑ idx : κ, ((mat ⟨⟨p, hp⟩, s, ν, part⟩ idx).natAbs : ℝ)
        ≤ ∑ _idx : κ, ((s.1 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * s.1) *
            ((S₀.factorial : ℝ) ^ 2 * C₂ ^ (L' + S₀)) *
            Real.exp (2 * (B : ℝ) * (S₀ : ℝ) + 101 * (K : ℝ)) * (q1 : ℝ) ^ (d + S₀) :=
          Finset.sum_le_sum fun idx _ => hterm idx
      _ = ((Fintype.card κ : ℝ) * (((s.1 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * s.1) *
            ((S₀.factorial : ℝ) ^ 2 * C₂ ^ (L' + S₀)))) *
            Real.exp (2 * (B : ℝ) * (S₀ : ℝ) + 101 * (K : ℝ)) * (q1 : ℝ) ^ (d + S₀) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ ≤ ((1 / 2 : ℝ) * Real.exp ((B : ℝ) * (S₀ : ℝ))) *
            Real.exp (2 * (B : ℝ) * (S₀ : ℝ) + 101 * (K : ℝ)) *
            Real.exp (201 * (B : ℝ) * (S₀ : ℝ)) := by gcongr
      _ = (1 / 2 : ℝ) * Real.exp (204 * (B : ℝ) * (S₀ : ℝ) + 101 * (K : ℝ)) := by
          rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
          congr 2; ring
  let R_nat : ℕ := Nat.floor ((1 / 2 : ℝ) * Real.exp (204 * (B : ℝ) * (S₀ : ℝ) + 101 * (K : ℝ)))
  have hR_nat_pos : 1 ≤ R_nat := by
    dsimp [R_nat]
    rw [Nat.le_floor_iff (by positivity)]
    have hS0_ge1 : (1 : ℝ) ≤ (S₀ : ℝ) := by exact_mod_cast hS₀_pos
    have harg : (10 : ℝ) ≤ 204 * (B : ℝ) * (S₀ : ℝ) + 101 * (K : ℝ) := by
      nlinarith only [hB_r_ge, hS0_ge1, Nat.cast_nonneg (α := ℝ) K]
    have : (2 : ℝ) ≤ Real.exp 10 := by linarith only [Real.add_one_le_exp (10 : ℝ)]
    have h2 := this.trans (Real.exp_le_exp.mpr harg)
    linarith
  have hrow_nat : ∀ i : ι, ∑ idx : κ, (mat i idx).natAbs ≤ R_nat := by
    intro i
    dsimp [R_nat]
    rw [Nat.le_floor_iff (by positivity)]
    have h1 := hrow_r i
    exact_mod_cast h1
  obtain ⟨y, hy_ne, hy_abs, hy_zero⟩ := siegel_int_double mat R_nat hR_nat_pos hcard_eq hcard_pos hrow_nat
  refine ⟨y, hy_ne, ?_, ?_⟩
  · intro idx
    have h1 : |(y idx : ℝ)| ≤ (2 * R_nat : ℝ) := by exact_mod_cast hy_abs idx
    have h2 : (R_nat : ℝ) ≤ (1 / 2 : ℝ) * Real.exp (204 * (B : ℝ) * (S₀ : ℝ) + 101 * (K : ℝ)) :=
      Nat.floor_le (by positivity)
    linarith
  · intro p hp s hs
    have hlc_ne : (q.leadingCoeff : ℂ) ≠ 0 := by
      exact_mod_cast Polynomial.leadingCoeff_ne_zero.mpr hq_ne
    have hpow_ne : (q.leadingCoeff : ℂ) ^ (d + S₀) ≠ 0 := pow_ne_zero _ hlc_ne
    have hre_zero : (q.leadingCoeff : ℂ) ^ (d + S₀) * aeval ξ (R_part_aux D_B c uP y p s) = 0 := by
      dsimp [R_part_aux]
      simp_rw [map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, Finset.mul_sum]
      simp only [algebraMap_int_eq, eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat]
      have hstep : ∑ k : Fin K, ∑ l : Fin L', ∑ j : Fin d, ∑ r ∈ Finset.range (s + 1),
          (q.leadingCoeff : ℂ) ^ (d + S₀) *
            ((y (k, l, j) : ℂ) * ((s.choose r : ℂ) * ((uP k p.1 p.2 r : ℂ) *
              (((D_B : ℂ) ^ (s - r)) * ((c l.1 (s - r) : ℂ) * (2 : ℂ) ^ (s - r))))) *
              ξ ^ (j.1 + (s - r))) =
          ∑ ν : Fin d, (∑ idx : κ, (mat ⟨⟨p, hp⟩, ⟨s, hs⟩, ν, ⟨0, by norm_num⟩⟩ idx : ℂ) *
            (y idx : ℂ)) * ξ ^ (ν : ℕ) := by
        have hrew : ∀ (k : Fin K) (l : Fin L') (j : Fin d) (r : ℕ), r ∈ Finset.range (s + 1) →
            (q.leadingCoeff : ℂ) ^ (d + S₀) *
              ((y (k, l, j) : ℂ) * ((s.choose r : ℂ) * ((uP k p.1 p.2 r : ℂ) *
                (((D_B : ℂ) ^ (s - r)) * ((c l.1 (s - r) : ℂ) * (2 : ℂ) ^ (s - r))))) *
                ξ ^ (j.1 + (s - r))) =
            ∑ ν : Fin d,
              ((s.choose r : ℂ) * (uP k p.1 p.2 r : ℂ) * (D_B : ℂ) ^ (s - r) *
                (c l.1 (s - r) : ℂ) * (2 : ℂ) ^ (s - r) *
                (red (j.1 + (s - r)) (by have := j.isLt; omega) ν : ℂ)) *
                (y (k, l, j) : ℂ) * ξ ^ (ν : ℕ) := by
          intro k l j r _
          have hreq := hred_eq (j.1 + (s - r)) (by have := j.isLt; omega)
          calc (q.leadingCoeff : ℂ) ^ (d + S₀) *
                ((y (k, l, j) : ℂ) * ((s.choose r : ℂ) * ((uP k p.1 p.2 r : ℂ) *
                  (((D_B : ℂ) ^ (s - r)) * ((c l.1 (s - r) : ℂ) * (2 : ℂ) ^ (s - r))))) *
                  ξ ^ (j.1 + (s - r)))
              = ((y (k, l, j) : ℂ) * ((s.choose r : ℂ) * ((uP k p.1 p.2 r : ℂ) *
                  (((D_B : ℂ) ^ (s - r)) * ((c l.1 (s - r) : ℂ) * (2 : ℂ) ^ (s - r)))))) *
                  ((q.leadingCoeff : ℂ) ^ (d + S₀) * ξ ^ (j.1 + (s - r))) := by ring
            _ = ((y (k, l, j) : ℂ) * ((s.choose r : ℂ) * ((uP k p.1 p.2 r : ℂ) *
                  (((D_B : ℂ) ^ (s - r)) * ((c l.1 (s - r) : ℂ) * (2 : ℂ) ^ (s - r)))))) *
                  (∑ ν : Fin d, (red (j.1 + (s - r)) (by have := j.isLt; omega) ν : ℂ) * ξ ^ (ν : ℕ)) := by
                rw [hreq]
            _ = _ := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun ν _ => by ring
        calc ∑ k : Fin K, ∑ l : Fin L', ∑ j : Fin d, ∑ r ∈ Finset.range (s + 1),
              (q.leadingCoeff : ℂ) ^ (d + S₀) *
                ((y (k, l, j) : ℂ) * ((s.choose r : ℂ) * ((uP k p.1 p.2 r : ℂ) *
                  (((D_B : ℂ) ^ (s - r)) * ((c l.1 (s - r) : ℂ) * (2 : ℂ) ^ (s - r))))) *
                  ξ ^ (j.1 + (s - r)))
            = ∑ idx : κ, ∑ r ∈ Finset.range (s + 1), ∑ ν : Fin d,
                ((s.choose r : ℂ) * (uP idx.1 p.1 p.2 r : ℂ) * (D_B : ℂ) ^ (s - r) *
                  (c idx.2.1.1 (s - r) : ℂ) * (2 : ℂ) ^ (s - r) *
                  (red (idx.2.2.1 + (s - r)) (by have := idx.2.2.isLt; omega) ν : ℂ)) *
                  (y idx : ℂ) * ξ ^ (ν : ℕ) := by
              dsimp [κ]
              simp only [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
                Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r hr => hrew k l j r hr
          _ = ∑ ν : Fin d, (∑ idx : κ, (mat ⟨⟨p, hp⟩, ⟨s, hs⟩, ν, ⟨0, by norm_num⟩⟩ idx : ℂ) *
                (y idx : ℂ)) * ξ ^ (ν : ℕ) := by
              conv_lhs => arg 2; ext idx; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun ν _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun idx _ => ?_
              rcases idx with ⟨k, l, j⟩
              rw [← Finset.sum_mul, ← Finset.sum_mul]
              dsimp [mat]
              simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat, ↓reduceIte]
      rw [hstep]
      refine Finset.sum_eq_zero fun ν _ => ?_
      have hz := hy_zero ⟨⟨p, hp⟩, ⟨s, hs⟩, ν, ⟨0, by norm_num⟩⟩
      have hzc : (∑ idx : κ, (mat ⟨⟨p, hp⟩, ⟨s, hs⟩, ν, ⟨0, by norm_num⟩⟩ idx : ℂ) * (y idx : ℂ)) = 0 := by
        exact_mod_cast hz
      rw [hzc, zero_mul]
    have him_zero : (q.leadingCoeff : ℂ) ^ (d + S₀) * aeval ξ (R_part_aux D_B c vP y p s) = 0 := by
      dsimp [R_part_aux]
      simp_rw [map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, Finset.mul_sum]
      simp only [algebraMap_int_eq, eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat]
      have hstep : ∑ k : Fin K, ∑ l : Fin L', ∑ j : Fin d, ∑ r ∈ Finset.range (s + 1),
          (q.leadingCoeff : ℂ) ^ (d + S₀) *
            ((y (k, l, j) : ℂ) * ((s.choose r : ℂ) * ((vP k p.1 p.2 r : ℂ) *
              (((D_B : ℂ) ^ (s - r)) * ((c l.1 (s - r) : ℂ) * (2 : ℂ) ^ (s - r))))) *
              ξ ^ (j.1 + (s - r))) =
          ∑ ν : Fin d, (∑ idx : κ, (mat ⟨⟨p, hp⟩, ⟨s, hs⟩, ν, ⟨1, by norm_num⟩⟩ idx : ℂ) *
            (y idx : ℂ)) * ξ ^ (ν : ℕ) := by
        have hrew : ∀ (k : Fin K) (l : Fin L') (j : Fin d) (r : ℕ), r ∈ Finset.range (s + 1) →
            (q.leadingCoeff : ℂ) ^ (d + S₀) *
              ((y (k, l, j) : ℂ) * ((s.choose r : ℂ) * ((vP k p.1 p.2 r : ℂ) *
                (((D_B : ℂ) ^ (s - r)) * ((c l.1 (s - r) : ℂ) * (2 : ℂ) ^ (s - r))))) *
                ξ ^ (j.1 + (s - r))) =
            ∑ ν : Fin d,
              ((s.choose r : ℂ) * (vP k p.1 p.2 r : ℂ) * (D_B : ℂ) ^ (s - r) *
                (c l.1 (s - r) : ℂ) * (2 : ℂ) ^ (s - r) *
                (red (j.1 + (s - r)) (by have := j.isLt; omega) ν : ℂ)) *
                (y (k, l, j) : ℂ) * ξ ^ (ν : ℕ) := by
          intro k l j r _
          have hreq := hred_eq (j.1 + (s - r)) (by have := j.isLt; omega)
          calc (q.leadingCoeff : ℂ) ^ (d + S₀) *
                ((y (k, l, j) : ℂ) * ((s.choose r : ℂ) * ((vP k p.1 p.2 r : ℂ) *
                  (((D_B : ℂ) ^ (s - r)) * ((c l.1 (s - r) : ℂ) * (2 : ℂ) ^ (s - r))))) *
                  ξ ^ (j.1 + (s - r)))
              = ((y (k, l, j) : ℂ) * ((s.choose r : ℂ) * ((vP k p.1 p.2 r : ℂ) *
                  (((D_B : ℂ) ^ (s - r)) * ((c l.1 (s - r) : ℂ) * (2 : ℂ) ^ (s - r)))))) *
                  ((q.leadingCoeff : ℂ) ^ (d + S₀) * ξ ^ (j.1 + (s - r))) := by ring
            _ = ((y (k, l, j) : ℂ) * ((s.choose r : ℂ) * ((vP k p.1 p.2 r : ℂ) *
                  (((D_B : ℂ) ^ (s - r)) * ((c l.1 (s - r) : ℂ) * (2 : ℂ) ^ (s - r)))))) *
                  (∑ ν : Fin d, (red (j.1 + (s - r)) (by have := j.isLt; omega) ν : ℂ) * ξ ^ (ν : ℕ)) := by
                rw [hreq]
            _ = _ := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun ν _ => by ring
        calc ∑ k : Fin K, ∑ l : Fin L', ∑ j : Fin d, ∑ r ∈ Finset.range (s + 1),
              (q.leadingCoeff : ℂ) ^ (d + S₀) *
                ((y (k, l, j) : ℂ) * ((s.choose r : ℂ) * ((vP k p.1 p.2 r : ℂ) *
                  (((D_B : ℂ) ^ (s - r)) * ((c l.1 (s - r) : ℂ) * (2 : ℂ) ^ (s - r))))) *
                  ξ ^ (j.1 + (s - r)))
            = ∑ idx : κ, ∑ r ∈ Finset.range (s + 1), ∑ ν : Fin d,
                ((s.choose r : ℂ) * (vP idx.1 p.1 p.2 r : ℂ) * (D_B : ℂ) ^ (s - r) *
                  (c idx.2.1.1 (s - r) : ℂ) * (2 : ℂ) ^ (s - r) *
                  (red (idx.2.2.1 + (s - r)) (by have := idx.2.2.isLt; omega) ν : ℂ)) *
                  (y idx : ℂ) * ξ ^ (ν : ℕ) := by
              dsimp [κ]
              simp only [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
                Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r hr => hrew k l j r hr
          _ = ∑ ν : Fin d, (∑ idx : κ, (mat ⟨⟨p, hp⟩, ⟨s, hs⟩, ν, ⟨1, by norm_num⟩⟩ idx : ℂ) *
                (y idx : ℂ)) * ξ ^ (ν : ℕ) := by
              conv_lhs => arg 2; ext idx; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun ν _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun idx _ => ?_
              rcases idx with ⟨k, l, j⟩
              rw [← Finset.sum_mul, ← Finset.sum_mul]
              dsimp [mat]
              simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat,
                show ¬ (1 : ℕ) = 0 by norm_num, ↓reduceIte]
      rw [hstep]
      refine Finset.sum_eq_zero fun ν _ => ?_
      have hz := hy_zero ⟨⟨p, hp⟩, ⟨s, hs⟩, ν, ⟨1, by norm_num⟩⟩
      have hzc : (∑ idx : κ, (mat ⟨⟨p, hp⟩, ⟨s, hs⟩, ν, ⟨1, by norm_num⟩⟩ idx : ℂ) * (y idx : ℂ)) = 0 := by
        exact_mod_cast hz
      rw [hzc, zero_mul]
    have hre0 := (mul_eq_zero.mp hre_zero).resolve_left hpow_ne
    have him0 := (mul_eq_zero.mp him_zero).resolve_left hpow_ne
    rw [hre0, him0, mul_zero, add_zero]

set_option maxHeartbeats 800000 in
private theorem F_approx_aux
    {ω : ℝ} {ξ : ℂ}
    {d B L' S₀ K D_B : ℕ} {R_cap C₁ C₂ : ℝ}
    {c : ℕ → ℕ → ℤ} {P : Fin K → Polynomial ℂ} {pcoeff : Fin K → Fin L' → ℂ}
    {uP vP : Fin K → ℤ → ℤ → ℕ → ℤ} {y : Fin K × Fin L' × Fin d → ℤ}
    {F_aux : ℂ → ℂ}
    (hL'_def : L' = 10000 * d)
    (hS₀_def : S₀ = 250000 * d)
    (hω_pos : 0 < ω)
    (hω_le2 : ω ≤ 2)
    (hξ_norm : ‖ξ‖ ≤ 3)
    (hd_r_ge1 : (1 : ℝ) ≤ (d : ℝ))
    (hd_r_le : (d : ℝ) ≤ 3 * (10 : ℝ) ^ 14)
    (hB_r_ge : (10 : ℝ) ^ 47 ≤ (B : ℝ))
    (hDB_pos : 0 < D_B)
    (hC₁ : 1 ≤ C₁)
    (hC₂ : 1 ≤ C₂)
    (hc_bound : ∀ l s : ℕ, |(c l s : ℝ)| ≤ (s.factorial : ℝ) * C₂ ^ (l + s))
    (hP_deriv_bound : ∀ (k : Fin K) (z₀ : ℂ) (s : ℕ), ‖z₀‖ + 1 ≤ R_cap →
      ‖Polynomial.aeval z₀ (Polynomial.derivative^[s] (P k))‖ ≤
        (s.factorial : ℝ) * Real.exp (101 * (K : ℝ)))
    (hS0_le_B : (S₀ : ℝ) + 1 ≤ (B : ℝ))
    (hK_le_B2 : (K : ℝ) ≤ (B : ℝ) ^ 2)
    (habsorb : (C₁ ^ L') * (C₂ ^ (L' + S₀)) * ((S₀.factorial : ℝ) + 1) *
      Real.exp (20 * (S₀ : ℝ)) * ((10 : ℝ) ^ 30) ≤ Real.exp (B : ℝ))
    (hpcoeff_bound : ∀ k l, ‖pcoeff k l‖ ≤
      (d : ℝ) * (3 : ℝ) ^ d * Real.exp (204 * (B : ℝ) * (S₀ : ℝ) + 101 * (K : ℝ)))
    (hF_deriv : ∀ (p : ℤ × ℤ) (s : ℕ),
      iteratedDeriv s F_aux (gaussPt p) =
        ∑ k : Fin K, ∑ l : Fin L', pcoeff k l *
          ∑ r ∈ Finset.range (s + 1),
            (s.choose r : ℂ) * Polynomial.aeval (gaussPt p) (Polynomial.derivative^[r] (P k)) *
              ((c l.1 (s - r) : ℂ) * (2 * (ω : ℂ)) ^ (s - r)))
    (hR_eval : ∀ (p : ℤ × ℤ) (s : ℕ),
      aeval ξ (R_part_aux D_B c uP y p s) + Complex.I * aeval ξ (R_part_aux D_B c vP y p s) =
        ((D_B : ℕ) : ℂ) ^ s *
          ∑ k : Fin K, ∑ l : Fin L', pcoeff k l *
            ∑ r ∈ Finset.range (s + 1),
              (s.choose r : ℂ) * Polynomial.aeval (gaussPt p) (Polynomial.derivative^[r] (P k)) *
                ((c l.1 (s - r) : ℂ) * (2 * ξ) ^ (s - r))) :
    ∀ (p : ℤ × ℤ) (s : ℕ), ‖gaussPt p‖ + 1 ≤ R_cap → s < S₀ →
      ‖iteratedDeriv s F_aux (gaussPt p) -
        (aeval ξ (R_part_aux D_B c uP y p s) + Complex.I * aeval ξ (R_part_aux D_B c vP y p s)) / ((D_B : ℕ) : ℂ) ^ s‖ ≤
        Real.exp (206 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ)) * ‖(ω : ℂ) - ξ‖ := by
  intro p s hp_cap hs
  have hDBs_ne : ((D_B : ℕ) : ℂ) ^ s ≠ 0 := pow_ne_zero s (Nat.cast_ne_zero.mpr hDB_pos.ne')
  rw [hF_deriv p s, hR_eval p s, mul_div_cancel_left₀ _ hDBs_ne]
  rw [← Finset.sum_sub_distrib]
  have hterm_diff : ∀ (k : Fin K) (l : Fin L'),
      ‖pcoeff k l * (∑ r ∈ Finset.range (s + 1),
          (s.choose r : ℂ) * Polynomial.aeval (gaussPt p) (Polynomial.derivative^[r] (P k)) *
            ((c l.1 (s - r) : ℂ) * (2 * (ω : ℂ)) ^ (s - r))) -
        pcoeff k l * (∑ r ∈ Finset.range (s + 1),
          (s.choose r : ℂ) * Polynomial.aeval (gaussPt p) (Polynomial.derivative^[r] (P k)) *
            ((c l.1 (s - r) : ℂ) * (2 * ξ) ^ (s - r)))‖ ≤
      ((d : ℝ) * (3 : ℝ) ^ d * Real.exp (204 * (B : ℝ) * (S₀ : ℝ) + 101 * (K : ℝ))) *
        (((s + 1 : ℕ) : ℝ) * (2 : ℝ) ^ s * (S₀.factorial : ℝ) ^ 2 * C₂ ^ (L' + S₀) *
          Real.exp (101 * (K : ℝ)) * ((S₀ : ℝ) * (6 : ℝ) ^ S₀ * 2) * ‖(ω : ℂ) - ξ‖) := by
    intro k l
    rw [← mul_sub, norm_mul, ← Finset.sum_sub_distrib]
    refine mul_le_mul (hpcoeff_bound k l) ?_ (norm_nonneg _) (by positivity)
    calc ‖∑ r ∈ Finset.range (s + 1),
            ((s.choose r : ℂ) * Polynomial.aeval (gaussPt p) (Polynomial.derivative^[r] (P k)) *
              ((c l.1 (s - r) : ℂ) * (2 * (ω : ℂ)) ^ (s - r)) -
            (s.choose r : ℂ) * Polynomial.aeval (gaussPt p) (Polynomial.derivative^[r] (P k)) *
              ((c l.1 (s - r) : ℂ) * (2 * ξ) ^ (s - r)))‖
        ≤ ∑ _r ∈ Finset.range (s + 1),
            (2 : ℝ) ^ s * (S₀.factorial : ℝ) ^ 2 * C₂ ^ (L' + S₀) *
              Real.exp (101 * (K : ℝ)) * ((S₀ : ℝ) * (6 : ℝ) ^ S₀ * 2) * ‖(ω : ℂ) - ξ‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr => ?_)
          have hr_le : r ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have hfact : (s.choose r : ℂ) * Polynomial.aeval (gaussPt p) (Polynomial.derivative^[r] (P k)) *
              ((c l.1 (s - r) : ℂ) * (2 * (ω : ℂ)) ^ (s - r)) -
            (s.choose r : ℂ) * Polynomial.aeval (gaussPt p) (Polynomial.derivative^[r] (P k)) *
              ((c l.1 (s - r) : ℂ) * (2 * ξ) ^ (s - r)) =
            (s.choose r : ℂ) * Polynomial.aeval (gaussPt p) (Polynomial.derivative^[r] (P k)) *
              (c l.1 (s - r) : ℂ) * ((2 * (ω : ℂ)) ^ (s - r) - (2 * ξ) ^ (s - r)) := by ring
          rw [hfact, norm_mul, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_intCast]
          have hch : (s.choose r : ℝ) ≤ (2 : ℝ) ^ s := by exact_mod_cast Nat.choose_le_two_pow s r
          have hPd : ‖Polynomial.aeval (gaussPt p) (Polynomial.derivative^[r] (P k))‖ ≤
              (S₀.factorial : ℝ) * Real.exp (101 * (K : ℝ)) := by
            refine (hP_deriv_bound k (gaussPt p) r hp_cap).trans ?_
            have hfac : (r.factorial : ℝ) ≤ (S₀.factorial : ℝ) := by
              exact_mod_cast Nat.factorial_le (by omega)
            exact mul_le_mul_of_nonneg_right hfac (Real.exp_pos _).le
          have hcs : |(c l.1 (s - r) : ℝ)| ≤ (S₀.factorial : ℝ) * C₂ ^ (L' + S₀) := by
            have h1 := hc_bound l.1 (s - r)
            have hfac : ((s - r).factorial : ℝ) ≤ (S₀.factorial : ℝ) := by
              exact_mod_cast Nat.factorial_le (by omega)
            have hC2p : C₂ ^ (l.1 + (s - r)) ≤ C₂ ^ (L' + S₀) :=
              pow_le_pow_right₀ hC₂ (by have := l.isLt; omega)
            exact h1.trans (mul_le_mul hfac hC2p (by positivity) (by positivity))
          have h2ω : ‖2 * (ω : ℂ)‖ ≤ 6 := by
            rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hω_pos]
            linarith
          have h2ξ : ‖2 * ξ‖ ≤ 6 := by
            rw [norm_mul, Complex.norm_ofNat]
            linarith
          have hpow_diff : ‖(2 * (ω : ℂ)) ^ (s - r) - (2 * ξ) ^ (s - r)‖ ≤
              ((S₀ : ℝ) * (6 : ℝ) ^ S₀ * 2) * ‖(ω : ℂ) - ξ‖ := by
            have h1 := pow_sub_pow_complex (by norm_num : (1 : ℝ) ≤ 6) h2ω h2ξ (s - r)
            have hsub2 : ‖2 * (ω : ℂ) - 2 * ξ‖ = 2 * ‖(ω : ℂ) - ξ‖ := by
              rw [← mul_sub, norm_mul, Complex.norm_ofNat]
            rw [hsub2] at h1
            have hsr_le : ((s - r : ℕ) : ℝ) ≤ (S₀ : ℝ) := by exact_mod_cast (by omega : s - r ≤ S₀)
            have h6p : (6 : ℝ) ^ (s - r) ≤ (6 : ℝ) ^ S₀ := pow_le_pow_right₀ (by norm_num) (by omega)
            calc ‖(2 * (ω : ℂ)) ^ (s - r) - (2 * ξ) ^ (s - r)‖
                ≤ ((s - r : ℕ) : ℝ) * (6 : ℝ) ^ (s - r) * (2 * ‖(ω : ℂ) - ξ‖) := h1
              _ ≤ (S₀ : ℝ) * (6 : ℝ) ^ S₀ * (2 * ‖(ω : ℂ) - ξ‖) := by gcongr
              _ = ((S₀ : ℝ) * (6 : ℝ) ^ S₀ * 2) * ‖(ω : ℂ) - ξ‖ := by ring
          calc (s.choose r : ℝ) * ‖Polynomial.aeval (gaussPt p) (Polynomial.derivative^[r] (P k))‖ *
                |(c l.1 (s - r) : ℝ)| * ‖(2 * (ω : ℂ)) ^ (s - r) - (2 * ξ) ^ (s - r)‖
              ≤ (2 : ℝ) ^ s * ((S₀.factorial : ℝ) * Real.exp (101 * (K : ℝ))) *
                  ((S₀.factorial : ℝ) * C₂ ^ (L' + S₀)) *
                  (((S₀ : ℝ) * (6 : ℝ) ^ S₀ * 2) * ‖(ω : ℂ) - ξ‖) := by gcongr
            _ = (2 : ℝ) ^ s * (S₀.factorial : ℝ) ^ 2 * C₂ ^ (L' + S₀) *
                  Real.exp (101 * (K : ℝ)) * ((S₀ : ℝ) * (6 : ℝ) ^ S₀ * 2) * ‖(ω : ℂ) - ξ‖ := by ring
      _ = ((s + 1 : ℕ) : ℝ) * (2 : ℝ) ^ s * (S₀.factorial : ℝ) ^ 2 * C₂ ^ (L' + S₀) *
            Real.exp (101 * (K : ℝ)) * ((S₀ : ℝ) * (6 : ℝ) ^ S₀ * 2) * ‖(ω : ℂ) - ξ‖ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hsum_le : ‖∑ k : Fin K, (∑ l : Fin L', pcoeff k l *
          (∑ r ∈ Finset.range (s + 1),
            (s.choose r : ℂ) * Polynomial.aeval (gaussPt p) (Polynomial.derivative^[r] (P k)) *
              ((c l.1 (s - r) : ℂ) * (2 * (ω : ℂ)) ^ (s - r))) -
        ∑ l : Fin L', pcoeff k l *
          (∑ r ∈ Finset.range (s + 1),
            (s.choose r : ℂ) * Polynomial.aeval (gaussPt p) (Polynomial.derivative^[r] (P k)) *
              ((c l.1 (s - r) : ℂ) * (2 * ξ) ^ (s - r))))‖ ≤
      ((K : ℝ) * (L' : ℝ) * (d : ℝ) * (3 : ℝ) ^ d * ((s + 1 : ℕ) : ℝ) * (2 : ℝ) ^ s *
        (S₀.factorial : ℝ) ^ 2 * C₂ ^ (L' + S₀) * ((S₀ : ℝ) * (6 : ℝ) ^ S₀ * 2)) *
        Real.exp (204 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ)) * ‖(ω : ℂ) - ξ‖ := by
    calc _ ≤ ∑ _k : Fin K, ∑ _l : Fin L',
            ((d : ℝ) * (3 : ℝ) ^ d * Real.exp (204 * (B : ℝ) * (S₀ : ℝ) + 101 * (K : ℝ))) *
              (((s + 1 : ℕ) : ℝ) * (2 : ℝ) ^ s * (S₀.factorial : ℝ) ^ 2 * C₂ ^ (L' + S₀) *
                Real.exp (101 * (K : ℝ)) * ((S₀ : ℝ) * (6 : ℝ) ^ S₀ * 2) * ‖(ω : ℂ) - ξ‖) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
          rw [← Finset.sum_sub_distrib]
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => hterm_diff k l)
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hexp_c : Real.exp (204 * (B : ℝ) * (S₀ : ℝ) + 101 * (K : ℝ)) * Real.exp (101 * (K : ℝ)) =
              Real.exp (204 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ)) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [← hexp_c]
          ring
  refine hsum_le.trans ?_
  have hpref : (K : ℝ) * (L' : ℝ) * (d : ℝ) * (3 : ℝ) ^ d * ((s + 1 : ℕ) : ℝ) * (2 : ℝ) ^ s *
      (S₀.factorial : ℝ) ^ 2 * C₂ ^ (L' + S₀) * ((S₀ : ℝ) * (6 : ℝ) ^ S₀ * 2) ≤
      Real.exp (2 * (B : ℝ) * (S₀ : ℝ)) := by
    have hfac2 : (S₀.factorial : ℝ) ^ 2 * C₂ ^ (L' + S₀) ≤ Real.exp (2 * (B : ℝ)) := by
      have h1 : (S₀.factorial : ℝ) ≤ Real.exp (B : ℝ) := by
        have hC1_ge : (1 : ℝ) ≤ C₁ ^ L' := one_le_pow₀ hC₁
        have hC2_ge : (1 : ℝ) ≤ C₂ ^ (L' + S₀) := one_le_pow₀ hC₂
        have he_ge : (1 : ℝ) ≤ Real.exp (20 * (S₀ : ℝ)) := Real.one_le_exp (by positivity)
        have h10_ge : (1 : ℝ) ≤ (10 : ℝ) ^ 30 := by norm_num
        have hprod : (S₀.factorial : ℝ) + 1 ≤
            (C₁ ^ L') * (C₂ ^ (L' + S₀)) * ((S₀.factorial : ℝ) + 1) * Real.exp (20 * (S₀ : ℝ)) * ((10 : ℝ) ^ 30) := by
          calc (S₀.factorial : ℝ) + 1 = 1 * 1 * ((S₀.factorial : ℝ) + 1) * 1 * 1 := by ring
            _ ≤ _ := by gcongr
        linarith only [hprod, habsorb]
      have h2 : (S₀.factorial : ℝ) * C₂ ^ (L' + S₀) ≤ Real.exp (B : ℝ) := by
        have hC1_ge : (1 : ℝ) ≤ C₁ ^ L' := one_le_pow₀ hC₁
        have he_ge : (1 : ℝ) ≤ Real.exp (20 * (S₀ : ℝ)) := Real.one_le_exp (by positivity)
        have h10_ge : (1 : ℝ) ≤ (10 : ℝ) ^ 30 := by norm_num
        have hprod : C₂ ^ (L' + S₀) * ((S₀.factorial : ℝ) + 1) ≤
            (C₁ ^ L') * (C₂ ^ (L' + S₀)) * ((S₀.factorial : ℝ) + 1) * Real.exp (20 * (S₀ : ℝ)) * ((10 : ℝ) ^ 30) := by
          calc C₂ ^ (L' + S₀) * ((S₀.factorial : ℝ) + 1) = 1 * C₂ ^ (L' + S₀) * ((S₀.factorial : ℝ) + 1) * 1 * 1 := by ring
            _ ≤ _ := by gcongr
        have hle : (S₀.factorial : ℝ) * C₂ ^ (L' + S₀) ≤ C₂ ^ (L' + S₀) * ((S₀.factorial : ℝ) + 1) := by
          nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ C₂) (L' + S₀)]
        linarith only [hle, hprod, habsorb]
      calc (S₀.factorial : ℝ) ^ 2 * C₂ ^ (L' + S₀)
          = (S₀.factorial : ℝ) * ((S₀.factorial : ℝ) * C₂ ^ (L' + S₀)) := by ring
        _ ≤ Real.exp (B : ℝ) * Real.exp (B : ℝ) := mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le
        _ = Real.exp (2 * (B : ℝ)) := by rw [← Real.exp_add]; ring_nf
    have hrest : (K : ℝ) * (L' : ℝ) * (d : ℝ) * (3 : ℝ) ^ d * ((s + 1 : ℕ) : ℝ) * (2 : ℝ) ^ s *
        ((S₀ : ℝ) * (6 : ℝ) ^ S₀ * 2) ≤ Real.exp (10 * (B : ℝ)) := by
      have h36 : (3 : ℝ) ^ d * (2 : ℝ) ^ s * (6 : ℝ) ^ S₀ * 2 ≤ Real.exp (5 * (S₀ : ℝ)) := by
        have h3e : (3 : ℝ) ≤ Real.exp (5 / 4) := by
          have : (271 / 100 : ℝ) ^ 5 < (Real.exp 1) ^ 5 :=
            pow_lt_pow_left₀ exp_one_gt_271 (by norm_num) (by norm_num)
          rw [← Real.exp_nat_mul, mul_one] at this
          have h4 : (3 : ℝ) ^ 4 < (Real.exp (5 / 4)) ^ 4 := by
            rw [← Real.exp_nat_mul, show (4 : ℕ) * (5 / 4 : ℝ) = 5 by norm_num]
            have hnum : (3 : ℝ) ^ 4 < (271 / 100 : ℝ) ^ 5 := by norm_num
            linarith
          exact (lt_of_pow_lt_pow_left₀ 4 (Real.exp_pos _).le h4).le
        have h6e : (6 : ℝ) ≤ Real.exp 2 := by
          have : (271 / 100 : ℝ) ^ 2 < (Real.exp 1) ^ 2 :=
            pow_lt_pow_left₀ exp_one_gt_271 (by norm_num) (by norm_num)
          rw [← Real.exp_nat_mul, mul_one] at this
          have hnum : (6 : ℝ) < (271 / 100 : ℝ) ^ 2 := by norm_num
          linarith
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [exp_one_gt_271]
        calc (3 : ℝ) ^ d * (2 : ℝ) ^ s * (6 : ℝ) ^ S₀ * 2
            ≤ (Real.exp 2) ^ d * (Real.exp 1) ^ s * (Real.exp 2) ^ S₀ * Real.exp 1 := by
              have h3e2 : (3 : ℝ) ≤ Real.exp 2 := h3e.trans (Real.exp_le_exp.mpr (by norm_num))
              gcongr
          _ = Real.exp (2 * (d : ℝ) + (s : ℝ) + 2 * (S₀ : ℝ) + 1) := by
              simp only [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (5 * (S₀ : ℝ)) := by
              apply Real.exp_le_exp.mpr
              have hdS : (d : ℝ) ≤ (S₀ : ℝ) / 2 := by
                have : (S₀ : ℝ) = 250000 * (d : ℝ) := by rw [hS₀_def]; push_cast; ring
                linarith only [this, hd_r_ge1]
              have hsS : (s : ℝ) + 1 ≤ (S₀ : ℝ) := by exact_mod_cast hs
              linarith only [hdS, hsS]
      have hpoly : (K : ℝ) * (L' : ℝ) * (d : ℝ) * ((s + 1 : ℕ) : ℝ) * (S₀ : ℝ) ≤ (B : ℝ) ^ 6 := by
        have hL'_le : (L' : ℝ) ≤ (B : ℝ) := by
          have : (L' : ℝ) = 10000 * (d : ℝ) := by rw [hL'_def]; push_cast; ring
          linarith only [this, hd_r_le, hB_r_ge]
        have hd_le : (d : ℝ) ≤ (B : ℝ) := by linarith only [hd_r_le, hB_r_ge]
        have hs1_le : ((s + 1 : ℕ) : ℝ) ≤ (B : ℝ) := by
          have : ((s + 1 : ℕ) : ℝ) ≤ (S₀ : ℝ) := by exact_mod_cast hs
          linarith only [this, hS0_le_B]
        have hS_le : (S₀ : ℝ) ≤ (B : ℝ) := by linarith only [hS0_le_B]
        calc (K : ℝ) * (L' : ℝ) * (d : ℝ) * ((s + 1 : ℕ) : ℝ) * (S₀ : ℝ)
            ≤ (B : ℝ) ^ 2 * (B : ℝ) * (B : ℝ) * (B : ℝ) * (B : ℝ) := by gcongr
          _ = (B : ℝ) ^ 6 := by ring
      have hB6_exp : (B : ℝ) ^ 6 ≤ Real.exp (6 * (B : ℝ)) := by
        have hBe : (B : ℝ) ≤ Real.exp (B : ℝ) := by linarith only [Real.add_one_le_exp (B : ℝ)]
        calc (B : ℝ) ^ 6 ≤ (Real.exp (B : ℝ)) ^ 6 := pow_le_pow_left₀ (Nat.cast_nonneg _) hBe 6
          _ = Real.exp (6 * (B : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
      have h5S0 : 5 * (S₀ : ℝ) ≤ 4 * (B : ℝ) := by
        have : (S₀ : ℝ) = 250000 * (d : ℝ) := by rw [hS₀_def]; push_cast; ring
        linarith only [this, hd_r_le, hB_r_ge]
      calc (K : ℝ) * (L' : ℝ) * (d : ℝ) * (3 : ℝ) ^ d * ((s + 1 : ℕ) : ℝ) * (2 : ℝ) ^ s *
            ((S₀ : ℝ) * (6 : ℝ) ^ S₀ * 2)
          = ((K : ℝ) * (L' : ℝ) * (d : ℝ) * ((s + 1 : ℕ) : ℝ) * (S₀ : ℝ)) *
              ((3 : ℝ) ^ d * (2 : ℝ) ^ s * (6 : ℝ) ^ S₀ * 2) := by ring
        _ ≤ Real.exp (6 * (B : ℝ)) * Real.exp (4 * (B : ℝ)) :=
            mul_le_mul (hpoly.trans hB6_exp) (h36.trans (Real.exp_le_exp.mpr h5S0)) (by positivity) (Real.exp_pos _).le
        _ = Real.exp (10 * (B : ℝ)) := by rw [← Real.exp_add]; ring_nf
    have h12B : 12 * (B : ℝ) ≤ 2 * (B : ℝ) * (S₀ : ℝ) := by
      have hS0_ge : (6 : ℝ) ≤ (S₀ : ℝ) := by
        have : (S₀ : ℝ) = 250000 * (d : ℝ) := by rw [hS₀_def]; push_cast; ring
        linarith only [this, hd_r_ge1]
      nlinarith only [hS0_ge, hB_r_ge]
    calc (K : ℝ) * (L' : ℝ) * (d : ℝ) * (3 : ℝ) ^ d * ((s + 1 : ℕ) : ℝ) * (2 : ℝ) ^ s *
          (S₀.factorial : ℝ) ^ 2 * C₂ ^ (L' + S₀) * ((S₀ : ℝ) * (6 : ℝ) ^ S₀ * 2)
        = ((K : ℝ) * (L' : ℝ) * (d : ℝ) * (3 : ℝ) ^ d * ((s + 1 : ℕ) : ℝ) * (2 : ℝ) ^ s *
            ((S₀ : ℝ) * (6 : ℝ) ^ S₀ * 2)) * ((S₀.factorial : ℝ) ^ 2 * C₂ ^ (L' + S₀)) := by ring
      _ ≤ Real.exp (10 * (B : ℝ)) * Real.exp (2 * (B : ℝ)) :=
          mul_le_mul hrest hfac2 (by positivity) (Real.exp_pos _).le
      _ = Real.exp (12 * (B : ℝ)) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (2 * (B : ℝ) * (S₀ : ℝ)) := Real.exp_le_exp.mpr h12B
  calc ((K : ℝ) * (L' : ℝ) * (d : ℝ) * (3 : ℝ) ^ d * ((s + 1 : ℕ) : ℝ) * (2 : ℝ) ^ s *
          (S₀.factorial : ℝ) ^ 2 * C₂ ^ (L' + S₀) * ((S₀ : ℝ) * (6 : ℝ) ^ S₀ * 2)) *
          Real.exp (204 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ)) * ‖(ω : ℂ) - ξ‖
      ≤ Real.exp (2 * (B : ℝ) * (S₀ : ℝ)) *
          Real.exp (204 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ)) * ‖(ω : ℂ) - ξ‖ := by gcongr
    _ = Real.exp (206 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ)) * ‖(ω : ℂ) - ξ‖ := by
        rw [← Real.exp_add]; congr 2; ring
-- L1 bound on R_re and R_im for Liouville

set_option maxHeartbeats 800000 in
private theorem R_l1_aux
    {d B L' S₀ K D_B : ℕ} {R_cap C₁ C₂ : ℝ}
    {c : ℕ → ℕ → ℤ} {uP vP : Fin K → ℤ → ℤ → ℕ → ℤ} {y : Fin K × Fin L' × Fin d → ℤ}
    (hL'_def : L' = 10000 * d)
    (hS₀_def : S₀ = 250000 * d)
    (hd_r_ge1 : (1 : ℝ) ≤ (d : ℝ))
    (hd_r_le : (d : ℝ) ≤ 3 * (10 : ℝ) ^ 14)
    (hB_r_ge : (10 : ℝ) ^ 47 ≤ (B : ℝ))
    (hDB_le_exp : (D_B : ℝ) ≤ Real.exp (2 * (B : ℝ)))
    (hC₁ : 1 ≤ C₁)
    (hC₂ : 1 ≤ C₂)
    (hc_bound : ∀ l s : ℕ, |(c l s : ℝ)| ≤ (s.factorial : ℝ) * C₂ ^ (l + s))
    (huvP_bound : ∀ (k : Fin K) (p : ℤ × ℤ) (s : ℕ), ‖gaussPt p‖ + 1 ≤ R_cap →
      |(uP k p.1 p.2 s : ℝ)| ≤ (s.factorial : ℝ) * Real.exp (2 * (B : ℝ) * (s : ℝ) + 101 * (K : ℝ)) ∧
      |(vP k p.1 p.2 s : ℝ)| ≤ (s.factorial : ℝ) * Real.exp (2 * (B : ℝ) * (s : ℝ) + 101 * (K : ℝ)))
    (hy_abs : ∀ idx, |(y idx : ℝ)| ≤ Real.exp (204 * (B : ℝ) * (S₀ : ℝ) + 101 * (K : ℝ)))
    (hS0_le_B : (S₀ : ℝ) + 1 ≤ (B : ℝ))
    (hK_le_B2 : (K : ℝ) ≤ (B : ℝ) ^ 2)
    (habsorb : (C₁ ^ L') * (C₂ ^ (L' + S₀)) * ((S₀.factorial : ℝ) + 1) *
      Real.exp (20 * (S₀ : ℝ)) * ((10 : ℝ) ^ 30) ≤ Real.exp (B : ℝ)) :
    ∀ (p : ℤ × ℤ) (s : ℕ), ‖gaussPt p‖ + 1 ≤ R_cap → s < S₀ →
      (∑ i ∈ Finset.range (d + S₀ + 1), |((R_part_aux D_B c uP y p s).coeff i : ℝ)| ≤
        (1 / 2 : ℝ) * Real.exp (207 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ))) ∧
      (∑ i ∈ Finset.range (d + S₀ + 1), |((R_part_aux D_B c vP y p s).coeff i : ℝ)| ≤
        (1 / 2 : ℝ) * Real.exp (207 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ))) := by
  intro p s hp_cap hs
  have hbound_poly : ∀ (uv : Fin K → ℤ → ℤ → ℕ → ℤ),
      (∀ k r, |(uv k p.1 p.2 r : ℝ)| ≤ (r.factorial : ℝ) * Real.exp (2 * (B : ℝ) * (r : ℝ) + 101 * (K : ℝ))) →
      ∑ i ∈ Finset.range (d + S₀ + 1),
        |((∑ k : Fin K, ∑ l : Fin L', ∑ j : Fin d, ∑ r ∈ Finset.range (s + 1),
            Polynomial.C (y (k, l, j) * ((s.choose r : ℤ) * (uv k p.1 p.2 r *
              ((D_B : ℤ) ^ (s - r) * (c l.1 (s - r) * (2 : ℤ) ^ (s - r)))))) *
              Polynomial.X ^ (j.1 + (s - r))).coeff i : ℝ)| ≤
        (1 / 2 : ℝ) * Real.exp (207 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ)) := by
    intro uv huv
    have hterm_i : ∀ i ∈ Finset.range (d + S₀ + 1),
        |((∑ k : Fin K, ∑ l : Fin L', ∑ j : Fin d, ∑ r ∈ Finset.range (s + 1),
            Polynomial.C (y (k, l, j) * ((s.choose r : ℤ) * (uv k p.1 p.2 r *
              ((D_B : ℤ) ^ (s - r) * (c l.1 (s - r) * (2 : ℤ) ^ (s - r)))))) *
              Polynomial.X ^ (j.1 + (s - r))).coeff i : ℝ)| ≤
        (K : ℝ) * (L' : ℝ) * (d : ℝ) * ((s + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * s) *
          (S₀.factorial : ℝ) ^ 2 * C₂ ^ (L' + S₀) *
          Real.exp (206 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ)) := by
      intro i _
      simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Int.cast_sum]
      calc _ ≤ ∑ _k : Fin K, ∑ _l : Fin L', ∑ _j : Fin d, ∑ _r ∈ Finset.range (s + 1),
              (2 : ℝ) ^ (2 * s) * (S₀.factorial : ℝ) ^ 2 * C₂ ^ (L' + S₀) *
                Real.exp (206 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ)) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r hr => ?_)
            split_ifs
            · have hr_le : r ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
              simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat, abs_mul, abs_pow,
                abs_of_nonneg (Nat.cast_nonneg (α := ℝ) D_B), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
                abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (s.choose r))]
              have hyb := hy_abs (k, l, j)
              have hch : (s.choose r : ℝ) ≤ (2 : ℝ) ^ s := by exact_mod_cast Nat.choose_le_two_pow s r
              have huv_r : |(uv k p.1 p.2 r : ℝ)| ≤
                  (S₀.factorial : ℝ) * Real.exp (2 * (B : ℝ) * (r : ℝ) + 101 * (K : ℝ)) := by
                refine (huv k r).trans ?_
                exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le (by omega)) (Real.exp_pos _).le
              have hDBsr : (D_B : ℝ) ^ (s - r) ≤ Real.exp (2 * (B : ℝ) * ((s - r : ℕ) : ℝ)) := by
                calc (D_B : ℝ) ^ (s - r) ≤ (Real.exp (2 * (B : ℝ))) ^ (s - r) :=
                      pow_le_pow_left₀ (Nat.cast_nonneg _) hDB_le_exp _
                  _ = Real.exp (2 * (B : ℝ) * ((s - r : ℕ) : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
              have hcs : |(c l.1 (s - r) : ℝ)| ≤ (S₀.factorial : ℝ) * C₂ ^ (L' + S₀) := by
                have h1 := hc_bound l.1 (s - r)
                have hfac : ((s - r).factorial : ℝ) ≤ (S₀.factorial : ℝ) := by
                  exact_mod_cast Nat.factorial_le (by omega)
                have hC2p : C₂ ^ (l.1 + (s - r)) ≤ C₂ ^ (L' + S₀) :=
                  pow_le_pow_right₀ hC₂ (by have := l.isLt; omega)
                exact h1.trans (mul_le_mul hfac hC2p (by positivity) (by positivity))
              have h2sr : (2 : ℝ) ^ (s - r) ≤ (2 : ℝ) ^ s := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
              have hexp_sum : Real.exp (204 * (B : ℝ) * (S₀ : ℝ) + 101 * (K : ℝ)) *
                  Real.exp (2 * (B : ℝ) * (r : ℝ) + 101 * (K : ℝ)) *
                  Real.exp (2 * (B : ℝ) * ((s - r : ℕ) : ℝ)) ≤
                  Real.exp (206 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ)) := by
                rw [← Real.exp_add, ← Real.exp_add]
                apply Real.exp_le_exp.mpr
                have hsr : (r : ℝ) + ((s - r : ℕ) : ℝ) = (s : ℝ) := by
                  exact_mod_cast Nat.add_sub_of_le hr_le
                have hs_r : (s : ℝ) ≤ (S₀ : ℝ) := by exact_mod_cast hs.le
                nlinarith only [hsr, hs_r, Nat.cast_nonneg (α := ℝ) B]
              calc |(y (k, l, j) : ℝ)| * ((s.choose r : ℝ) * (|(uv k p.1 p.2 r : ℝ)| *
                    ((D_B : ℝ) ^ (s - r) * (|(c l.1 (s - r) : ℝ)| * (2 : ℝ) ^ (s - r)))))
                  ≤ Real.exp (204 * (B : ℝ) * (S₀ : ℝ) + 101 * (K : ℝ)) *
                      ((2 : ℝ) ^ s * (((S₀.factorial : ℝ) * Real.exp (2 * (B : ℝ) * (r : ℝ) + 101 * (K : ℝ))) *
                      (Real.exp (2 * (B : ℝ) * ((s - r : ℕ) : ℝ)) *
                      (((S₀.factorial : ℝ) * C₂ ^ (L' + S₀)) * (2 : ℝ) ^ s)))) := by gcongr
                _ = ((2 : ℝ) ^ s * (2 : ℝ) ^ s) * (S₀.factorial : ℝ) ^ 2 * C₂ ^ (L' + S₀) *
                      (Real.exp (204 * (B : ℝ) * (S₀ : ℝ) + 101 * (K : ℝ)) *
                        Real.exp (2 * (B : ℝ) * (r : ℝ) + 101 * (K : ℝ)) *
                        Real.exp (2 * (B : ℝ) * ((s - r : ℕ) : ℝ))) := by ring
                _ ≤ (2 : ℝ) ^ (2 * s) * (S₀.factorial : ℝ) ^ 2 * C₂ ^ (L' + S₀) *
                      Real.exp (206 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ)) := by
                    rw [show (2 : ℝ) ^ s * (2 : ℝ) ^ s = (2 : ℝ) ^ (2 * s) by rw [← pow_add, two_mul]]
                    gcongr
            · simp; positivity
        _ = _ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.card_range, nsmul_eq_mul]
            ring
    calc ∑ i ∈ Finset.range (d + S₀ + 1), _
        ≤ ((d + S₀ + 1 : ℕ) : ℝ) * ((K : ℝ) * (L' : ℝ) * (d : ℝ) * ((s + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * s) *
            (S₀.factorial : ℝ) ^ 2 * C₂ ^ (L' + S₀) *
            Real.exp (206 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ))) := by
          calc _ ≤ ∑ _i ∈ Finset.range (d + S₀ + 1), _ := Finset.sum_le_sum hterm_i
            _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ((1 / 2 : ℝ) * Real.exp ((B : ℝ) * (S₀ : ℝ))) *
            Real.exp (206 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ)) := by
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          have hfac2 : (S₀.factorial : ℝ) ^ 2 * C₂ ^ (L' + S₀) ≤ Real.exp (2 * (B : ℝ)) := by
            have h1 : (S₀.factorial : ℝ) ≤ Real.exp (B : ℝ) := by
              have hC1_ge : (1 : ℝ) ≤ C₁ ^ L' := one_le_pow₀ hC₁
              have hC2_ge : (1 : ℝ) ≤ C₂ ^ (L' + S₀) := one_le_pow₀ hC₂
              have he_ge : (1 : ℝ) ≤ Real.exp (20 * (S₀ : ℝ)) := Real.one_le_exp (by positivity)
              have h10_ge : (1 : ℝ) ≤ (10 : ℝ) ^ 30 := by norm_num
              have hprod : (S₀.factorial : ℝ) + 1 ≤
                  (C₁ ^ L') * (C₂ ^ (L' + S₀)) * ((S₀.factorial : ℝ) + 1) * Real.exp (20 * (S₀ : ℝ)) * ((10 : ℝ) ^ 30) := by
                calc (S₀.factorial : ℝ) + 1 = 1 * 1 * ((S₀.factorial : ℝ) + 1) * 1 * 1 := by ring
                  _ ≤ _ := by gcongr
              linarith only [hprod, habsorb]
            have h2 : (S₀.factorial : ℝ) * C₂ ^ (L' + S₀) ≤ Real.exp (B : ℝ) := by
              have hC1_ge : (1 : ℝ) ≤ C₁ ^ L' := one_le_pow₀ hC₁
              have he_ge : (1 : ℝ) ≤ Real.exp (20 * (S₀ : ℝ)) := Real.one_le_exp (by positivity)
              have h10_ge : (1 : ℝ) ≤ (10 : ℝ) ^ 30 := by norm_num
              have hprod : C₂ ^ (L' + S₀) * ((S₀.factorial : ℝ) + 1) ≤
                  (C₁ ^ L') * (C₂ ^ (L' + S₀)) * ((S₀.factorial : ℝ) + 1) * Real.exp (20 * (S₀ : ℝ)) * ((10 : ℝ) ^ 30) := by
                calc C₂ ^ (L' + S₀) * ((S₀.factorial : ℝ) + 1) = 1 * C₂ ^ (L' + S₀) * ((S₀.factorial : ℝ) + 1) * 1 * 1 := by ring
                  _ ≤ _ := by gcongr
              have hle : (S₀.factorial : ℝ) * C₂ ^ (L' + S₀) ≤ C₂ ^ (L' + S₀) * ((S₀.factorial : ℝ) + 1) := by
                nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ C₂) (L' + S₀)]
              linarith only [hle, hprod, habsorb]
            calc (S₀.factorial : ℝ) ^ 2 * C₂ ^ (L' + S₀)
                = (S₀.factorial : ℝ) * ((S₀.factorial : ℝ) * C₂ ^ (L' + S₀)) := by ring
              _ ≤ Real.exp (B : ℝ) * Real.exp (B : ℝ) := mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le
              _ = Real.exp (2 * (B : ℝ)) := by rw [← Real.exp_add]; ring_nf
          have hpoly : 2 * ((d + S₀ + 1 : ℕ) : ℝ) * (K : ℝ) * (L' : ℝ) * (d : ℝ) * ((s + 1 : ℕ) : ℝ) *
              (2 : ℝ) ^ (2 * s) ≤ Real.exp (8 * (B : ℝ)) := by
            have h2s : (2 : ℝ) ^ (2 * s) ≤ Real.exp (B : ℝ) := by
              have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [exp_one_gt_271]
              calc (2 : ℝ) ^ (2 * s) ≤ (Real.exp 1) ^ (2 * s) := pow_le_pow_left₀ (by norm_num) h2e _
                _ = Real.exp ((2 * s : ℕ) : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
                _ ≤ Real.exp (B : ℝ) := by
                    apply Real.exp_le_exp.mpr
                    have hS0_r : (S₀ : ℝ) = 250000 * (d : ℝ) := by rw [hS₀_def]; push_cast; ring
                    have hs_r : (s : ℝ) ≤ (S₀ : ℝ) := by exact_mod_cast hs.le
                    push_cast
                    linarith only [hs_r, hS0_r, hd_r_le, hB_r_ge]
            have hL'_le : (L' : ℝ) ≤ (B : ℝ) := by
              have : (L' : ℝ) = 10000 * (d : ℝ) := by rw [hL'_def]; push_cast; ring
              linarith only [this, hd_r_le, hB_r_ge]
            have hd_le : (d : ℝ) ≤ (B : ℝ) := by linarith only [hd_r_le, hB_r_ge]
            have hs1_le : ((s + 1 : ℕ) : ℝ) ≤ (B : ℝ) := by
              have : ((s + 1 : ℕ) : ℝ) ≤ (S₀ : ℝ) := by exact_mod_cast hs
              linarith only [this, hS0_le_B]
            have hdS1_le : 2 * ((d + S₀ + 1 : ℕ) : ℝ) ≤ (B : ℝ) := by
              have hS0_r : (S₀ : ℝ) = 250000 * (d : ℝ) := by rw [hS₀_def]; push_cast; ring
              push_cast; linarith only [hS0_r, hd_r_le, hB_r_ge]
            have hB6 : (B : ℝ) ^ 6 ≤ Real.exp (6 * (B : ℝ)) := by
              have hBe : (B : ℝ) ≤ Real.exp (B : ℝ) := by linarith only [Real.add_one_le_exp (B : ℝ)]
              calc (B : ℝ) ^ 6 ≤ (Real.exp (B : ℝ)) ^ 6 := pow_le_pow_left₀ (Nat.cast_nonneg _) hBe 6
                _ = Real.exp (6 * (B : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
            have hmul6 : 2 * ((d + S₀ + 1 : ℕ) : ℝ) * (K : ℝ) * (L' : ℝ) * (d : ℝ) * ((s + 1 : ℕ) : ℝ) ≤
                (B : ℝ) ^ 6 := by
              have h1 : (2 * ((d + S₀ + 1 : ℕ) : ℝ)) * (K : ℝ) ≤ (B : ℝ) * (B : ℝ) ^ 2 :=
                mul_le_mul hdS1_le hK_le_B2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
              have h2 : (2 * ((d + S₀ + 1 : ℕ) : ℝ)) * (K : ℝ) * (L' : ℝ) ≤ (B : ℝ) * (B : ℝ) ^ 2 * (B : ℝ) :=
                mul_le_mul h1 hL'_le (Nat.cast_nonneg _) (by positivity)
              have h3 : (2 * ((d + S₀ + 1 : ℕ) : ℝ)) * (K : ℝ) * (L' : ℝ) * (d : ℝ) ≤
                  (B : ℝ) * (B : ℝ) ^ 2 * (B : ℝ) * (B : ℝ) :=
                mul_le_mul h2 hd_le (Nat.cast_nonneg _) (by positivity)
              have h4 : (2 * ((d + S₀ + 1 : ℕ) : ℝ)) * (K : ℝ) * (L' : ℝ) * (d : ℝ) * ((s + 1 : ℕ) : ℝ) ≤
                  (B : ℝ) * (B : ℝ) ^ 2 * (B : ℝ) * (B : ℝ) * (B : ℝ) :=
                mul_le_mul h3 hs1_le (Nat.cast_nonneg _) (by positivity)
              linarith [show (B : ℝ) * (B : ℝ) ^ 2 * (B : ℝ) * (B : ℝ) * (B : ℝ) = (B : ℝ) ^ 6 by ring]
            calc 2 * ((d + S₀ + 1 : ℕ) : ℝ) * (K : ℝ) * (L' : ℝ) * (d : ℝ) * ((s + 1 : ℕ) : ℝ) *
                  (2 : ℝ) ^ (2 * s)
                ≤ Real.exp (6 * (B : ℝ)) * Real.exp (B : ℝ) :=
                  mul_le_mul (hmul6.trans hB6) h2s (by positivity) (Real.exp_pos _).le
              _ = Real.exp (7 * (B : ℝ)) := by rw [← Real.exp_add]; ring_nf
              _ ≤ Real.exp (8 * (B : ℝ)) := Real.exp_le_exp.mpr (by linarith only [hB_r_ge])
          have h10B : 10 * (B : ℝ) ≤ (B : ℝ) * (S₀ : ℝ) := by
            have hS0_ge : (10 : ℝ) ≤ (S₀ : ℝ) := by
              have : (S₀ : ℝ) = 250000 * (d : ℝ) := by rw [hS₀_def]; push_cast; ring
              linarith only [this, hd_r_ge1]
            nlinarith only [hS0_ge, hB_r_ge]
          have h2mul : 2 * (((d + S₀ + 1 : ℕ) : ℝ) * ((K : ℝ) * (L' : ℝ) * (d : ℝ) * ((s + 1 : ℕ) : ℝ) *
              (2 : ℝ) ^ (2 * s) * (S₀.factorial : ℝ) ^ 2 * C₂ ^ (L' + S₀))) ≤ Real.exp ((B : ℝ) * (S₀ : ℝ)) := by
            calc 2 * (((d + S₀ + 1 : ℕ) : ℝ) * ((K : ℝ) * (L' : ℝ) * (d : ℝ) * ((s + 1 : ℕ) : ℝ) *
                  (2 : ℝ) ^ (2 * s) * (S₀.factorial : ℝ) ^ 2 * C₂ ^ (L' + S₀)))
                = (2 * ((d + S₀ + 1 : ℕ) : ℝ) * (K : ℝ) * (L' : ℝ) * (d : ℝ) * ((s + 1 : ℕ) : ℝ) *
                    (2 : ℝ) ^ (2 * s)) * ((S₀.factorial : ℝ) ^ 2 * C₂ ^ (L' + S₀)) := by ring
              _ ≤ Real.exp (8 * (B : ℝ)) * Real.exp (2 * (B : ℝ)) :=
                  mul_le_mul hpoly hfac2 (by positivity) (Real.exp_pos _).le
              _ = Real.exp (10 * (B : ℝ)) := by rw [← Real.exp_add]; ring_nf
              _ ≤ Real.exp ((B : ℝ) * (S₀ : ℝ)) := Real.exp_le_exp.mpr h10B
          linarith
      _ = (1 / 2 : ℝ) * Real.exp (207 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  exact ⟨hbound_poly uP (fun k r => (huvP_bound k p r hp_cap).1),
    hbound_poly vP (fun k r => (huvP_bound k p r hp_cap).2)⟩

private lemma R_part_deg_aux {K L' d : ℕ} (D_B : ℕ) (c : ℕ → ℕ → ℤ)
    (uP : Fin K → ℤ → ℤ → ℕ → ℤ) (y : Fin K × Fin L' × Fin d → ℤ) (p : ℤ × ℤ)
    {s S₀ : ℕ} (hs : s < S₀) :
    (R_part_aux D_B c uP y p s).natDegree ≤ d + S₀ := by
  dsimp [R_part_aux]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun k _ => ?_)
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun l _ => ?_)
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j _ => ?_)
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun r _ => ?_)
  refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
  have := j.isLt
  omega

private lemma R_part_eval_aux {K L' d : ℕ} {D_B : ℕ} {c : ℕ → ℕ → ℤ}
    {P : Fin K → Polynomial ℂ} {uP vP : Fin K → ℤ → ℤ → ℕ → ℤ}
    (huvP_spec : ∀ (k : Fin K) (a b : ℤ) (s : ℕ),
      ((D_B : ℕ) : ℂ) ^ s * Polynomial.aeval ((a : ℂ) + (b : ℂ) * Complex.I) (Polynomial.derivative^[s] (P k)) =
        (uP k a b s : ℂ) + (vP k a b s : ℂ) * Complex.I)
    (ξ : ℂ) (y : Fin K × Fin L' × Fin d → ℤ) (p : ℤ × ℤ) (s : ℕ) :
    aeval ξ (R_part_aux D_B c uP y p s) + Complex.I * aeval ξ (R_part_aux D_B c vP y p s) =
      ((D_B : ℕ) : ℂ) ^ s *
        ∑ k : Fin K, ∑ l : Fin L', (∑ j : Fin d, (y (k, l, j) : ℂ) * ξ ^ j.1) *
          ∑ r ∈ Finset.range (s + 1),
            (s.choose r : ℂ) * Polynomial.aeval (gaussPt p) (Polynomial.derivative^[r] (P k)) *
              ((c l.1 (s - r) : ℂ) * (2 * ξ) ^ (s - r)) := by
  dsimp [R_part_aux]
  simp_rw [map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow]
  simp only [algebraMap_int_eq, eq_intCast, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr_le : r ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hDB_split : ((D_B : ℕ) : ℂ) ^ s = ((D_B : ℕ) : ℂ) ^ r * ((D_B : ℕ) : ℂ) ^ (s - r) := by
    rw [← pow_add, Nat.add_sub_of_le hr_le]
  have huv := huvP_spec k p.1 p.2 r
  change ((D_B : ℕ) : ℂ) ^ r * Polynomial.aeval (gaussPt p) (Polynomial.derivative^[r] (P k)) =
    (uP k p.1 p.2 r : ℂ) + (vP k p.1 p.2 r : ℂ) * Complex.I at huv
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Algebra.algebraMap_self, Polynomial.map_id] at huv
  rw [hDB_split, pow_add, mul_pow]
  push_cast
  linear_combination (y (k, l, j) : ℂ) * (s.choose r : ℂ) * ((D_B : ℕ) : ℂ) ^ (s - r) *
    (c l.1 (s - r) : ℂ) * (2 : ℂ) ^ (s - r) * ξ ^ j.1 * ξ ^ (s - r) * huv.symm

private lemma G_eq_E0F_aux {K L' : ℕ} {E₀ E₁ : ℂ → ℂ} {P : Fin K → Polynomial ℂ}
    {pcoeff : Fin K → Fin L' → ℂ}
    (hE₀_diff : Differentiable ℂ E₀)
    (hE₀_low : ∀ a b : ℤ, (1 / 2 : ℝ) ≤ ‖E₀ ((a : ℂ) + (b : ℂ) * Complex.I)‖)
    (p : ℤ × ℤ) :
    (fun z => ∑ k : Fin K, ∑ l : Fin L', pcoeff k l * Polynomial.aeval z (P k) *
        (E₀ z ^ (L' - l.1) * E₁ z ^ l.1)) =ᶠ[𝓝 (gaussPt p)]
      fun z => E₀ z ^ L' *
        (∑ k : Fin K, ∑ l : Fin L', pcoeff k l * Polynomial.aeval z (P k) * (E₁ z / E₀ z) ^ l.1) := by
  have hne0 : E₀ (gaussPt p) ≠ 0 := by
    have hlow := hE₀_low p.1 p.2
    intro h0; dsimp [gaussPt] at h0; rw [h0, norm_zero] at hlow; linarith
  have hev : ∀ᶠ z in 𝓝 (gaussPt p), E₀ z ≠ 0 := hE₀_diff.continuous.continuousAt.eventually_ne hne0
  filter_upwards [hev] with z hz
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [div_pow]
  have hpow : E₀ z ^ L' = E₀ z ^ (L' - l.1) * E₀ z ^ l.1 := by
    rw [← pow_add, Nat.sub_add_cancel l.isLt.le]
  rw [hpow]
  have hne_l : E₀ z ^ l.1 ≠ 0 := pow_ne_zero _ hz
  symm
  calc (E₀ z ^ (L' - l.1) * E₀ z ^ l.1) * (pcoeff k l * Polynomial.aeval z (P k) * (E₁ z ^ l.1 / E₀ z ^ l.1))
      = pcoeff k l * Polynomial.aeval z (P k) * (E₀ z ^ (L' - l.1) * (E₀ z ^ l.1 * (E₁ z ^ l.1 / E₀ z ^ l.1))) := by ring
    _ = pcoeff k l * Polynomial.aeval z (P k) * (E₀ z ^ (L' - l.1) * E₁ z ^ l.1) := by
        rw [mul_div_cancel₀ _ hne_l]

private lemma F_aux_deriv_aux {K L' : ℕ} {E₀ E₁ : ℂ → ℂ} {c : ℕ → ℕ → ℤ} {ω : ℝ}
    {P : Fin K → Polynomial ℂ} {pcoeff : Fin K → Fin L' → ℂ}
    (hE₀_diff : Differentiable ℂ E₀) (hE₁_diff : Differentiable ℂ E₁)
    (hE₀_low : ∀ a b : ℤ, (1 / 2 : ℝ) ≤ ‖E₀ ((a : ℂ) + (b : ℂ) * Complex.I)‖)
    (hderiv_c : ∀ (a b : ℤ) (l s : ℕ),
      iteratedDeriv s (fun z => (E₁ z / E₀ z) ^ l) ((a : ℂ) + (b : ℂ) * Complex.I) =
        (c l s : ℂ) * (2 * (ω : ℂ)) ^ s)
    (p : ℤ × ℤ) (s : ℕ) :
    iteratedDeriv s
        (fun z => ∑ k : Fin K, ∑ l : Fin L', pcoeff k l * Polynomial.aeval z (P k) * (E₁ z / E₀ z) ^ l.1)
        (gaussPt p) =
      ∑ k : Fin K, ∑ l : Fin L', pcoeff k l *
        ∑ r ∈ Finset.range (s + 1),
          (s.choose r : ℂ) * Polynomial.aeval (gaussPt p) (Polynomial.derivative^[r] (P k)) *
            ((c l.1 (s - r) : ℂ) * (2 * (ω : ℂ)) ^ (s - r)) := by
  have hne0 : E₀ (gaussPt p) ≠ 0 := by
    have hlow := hE₀_low p.1 p.2
    intro h0; dsimp [gaussPt] at h0; rw [h0, norm_zero] at hlow; linarith
  have hquot_an : AnalyticAt ℂ (fun z => E₁ z / E₀ z) (gaussPt p) :=
    (hE₁_diff.analyticAt _).div (hE₀_diff.analyticAt _) hne0
  have hPk_an : ∀ k, AnalyticAt ℂ (fun z => Polynomial.aeval z (P k)) (gaussPt p) :=
    fun k => (differentiable_aeval_poly (P k)).analyticAt _
  have hfun : (fun z => ∑ k : Fin K, ∑ l : Fin L', pcoeff k l * Polynomial.aeval z (P k) * (E₁ z / E₀ z) ^ l.1) =
      ∑ k : Fin K, ∑ l : Fin L',
        fun z => pcoeff k l * (Polynomial.aeval z (P k) * (E₁ z / E₀ z) ^ l.1) := by
    ext z; simp [mul_assoc]
  have hcont_l : ∀ (k : Fin K) (l : Fin L'),
      ContDiffAt ℂ (s : ℕ∞) (fun z => pcoeff k l * (Polynomial.aeval z (P k) * (E₁ z / E₀ z) ^ l.1)) (gaussPt p) :=
    fun k l => (analyticAt_const.mul ((hPk_an k).mul (hquot_an.pow l.1))).contDiffAt.of_le le_top
  have hcont_k : ∀ k : Fin K,
      ContDiffAt ℂ (s : ℕ∞) (∑ l : Fin L', fun z => pcoeff k l * (Polynomial.aeval z (P k) * (E₁ z / E₀ z) ^ l.1)) (gaussPt p) := by
    intro k
    have heq : (∑ l : Fin L', fun z => pcoeff k l * (Polynomial.aeval z (P k) * (E₁ z / E₀ z) ^ l.1)) =
        fun z => ∑ l : Fin L', pcoeff k l * (Polynomial.aeval z (P k) * (E₁ z / E₀ z) ^ l.1) := by
      ext z; simp
    rw [heq]
    exact (analyticAt_fun_sum Finset.univ fun l _ =>
      analyticAt_const.mul ((hPk_an k).mul (hquot_an.pow l.1))).contDiffAt.of_le le_top
  rw [hfun, iteratedDeriv_sum (fun k _ => hcont_k k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [iteratedDeriv_sum (fun l _ => hcont_l k l)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [iteratedDeriv_const_mul_field]
  have hqpow : AnalyticAt ℂ (fun z => (E₁ z / E₀ z) ^ l.1) (gaussPt p) := hquot_an.pow l.1
  rw [iteratedDeriv_mul_of_analyticAt (hPk_an k) hqpow s]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [iteratedDeriv_aeval_poly, gaussPt, hderiv_c p.1 p.2 l.1 (s - r)]

private lemma iter_extrap_aux {K B R₀ : ℕ} {Pred : ℤ × ℤ → Prop}
    (hR₀_ge1000 : 1000 ≤ R₀)
    (hstep : ∀ R : ℕ, R₀ ≤ R → (diskFinset R).card < K + B →
      (∀ p ∈ diskFinset R, Pred p) →
      (∀ p ∈ diskFinset (Nat.floor ((23 / 20 : ℝ) * (R : ℝ))), Pred p))
    (hinit : ∀ p ∈ diskFinset R₀, Pred p) :
    ∃ R_final : ℕ, K + B ≤ (diskFinset R_final).card ∧ (∀ p ∈ diskFinset R_final, Pred p) := by
  suffices h : ∀ (fuel R : ℕ), R₀ ≤ R →
      (∀ p ∈ diskFinset R, Pred p) → K + B - (diskFinset R).card ≤ fuel →
      ∃ R_final : ℕ, K + B ≤ (diskFinset R_final).card ∧ (∀ p ∈ diskFinset R_final, Pred p) from
    h (K + B) R₀ le_rfl hinit (Nat.sub_le _ _)
  intro fuel
  induction fuel with
  | zero => intro R _ hvan hle; exact ⟨R, by omega, hvan⟩
  | succ fuel ih =>
    intro R hR_ge hvan hle
    by_cases hdone : K + B ≤ (diskFinset R).card
    · exact ⟨R, hdone, hvan⟩
    · push Not at hdone
      let R_next : ℕ := Nat.floor ((23 / 20 : ℝ) * (R : ℝ))
      have hR_ge1000 : 1000 ≤ R := le_trans hR₀_ge1000 hR_ge
      have hR_lt_next : R + 1 ≤ R_next := by
        dsimp [R_next]
        rw [Nat.le_floor_iff (by positivity)]
        have : (1000 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge1000
        push_cast; linarith
      have hcard_lt : (diskFinset R).card < (diskFinset R_next).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        constructor
        · intro p hp
          simp only [diskFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
          have hle_z : (R : ℤ) ≤ (R_next : ℤ) := by exact_mod_cast (by omega : R ≤ R_next)
          refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ?_⟩
          nlinarith only [hp.2, hle_z, Nat.cast_nonneg (α := ℤ) R]
        · intro heq
          have hmem : ((R_next : ℤ), (0 : ℤ)) ∈ diskFinset R_next := by simp [diskFinset]
          rw [← heq] at hmem
          simp only [diskFinset, Finset.mem_filter] at hmem
          have h1 : (R_next : ℤ) ^ 2 ≤ (R : ℤ) ^ 2 := by linarith only [hmem.2]
          have h2 : (R : ℤ) < (R_next : ℤ) := by exact_mod_cast (by omega : R < R_next)
          nlinarith only [h1, h2, Nat.cast_nonneg (α := ℤ) R]
      exact ih R_next (by omega) (hstep R hR_ge hdone hvan) (by omega)

private lemma y_eq_zero_of_pcoeff_zero_aux {K L' d : ℕ} {q : Polynomial ℤ} {ξ : ℂ}
    (hd_def : d = q.natDegree) (hq_irred : Irreducible q) (hd_ne : d ≠ 0) (hξ : aeval ξ q = 0)
    (y : Fin K × Fin L' × Fin d → ℤ)
    (hpcoeff_zero : ∀ (k : Fin K) (l : Fin L'), ∑ j : Fin d, (y (k, l, j) : ℂ) * ξ ^ j.1 = 0) :
    y = 0 := by
  funext ⟨k, l, j⟩
  let Qkl : Polynomial ℤ := ∑ j' : Fin d, Polynomial.C (y (k, l, j')) * Polynomial.X ^ j'.1
  have hQkl_eval : aeval ξ Qkl = 0 := by
    dsimp [Qkl]
    simp only [map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow]
    exact hpcoeff_zero k l
  have hQkl_deg : Qkl.natDegree < q.natDegree := by
    rw [← hd_def]
    have hle : Qkl.natDegree ≤ d - 1 := by
      dsimp [Qkl]
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j' _ => ?_
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_sub_one_of_lt j'.isLt)
    omega
  have hQkl_zero : Qkl = 0 := eq_zero_of_aeval_eq_zero hq_irred (hd_def ▸ hd_ne) hξ hQkl_eval hQkl_deg
  have hcoeff : Qkl.coeff j.1 = 0 := by rw [hQkl_zero, Polynomial.coeff_zero]
  have hsum : Qkl.coeff j.1 = y (k, l, j) := by
    dsimp [Qkl]
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
    · simp
    · intro j' _ hne
      rw [Polynomial.coeff_C_mul_X_pow, if_neg (fun h => hne (Fin.ext h.symm))]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [hsum] at hcoeff
  exact hcoeff

private lemma main_after_siegel_aux
    {q : Polynomial ℤ} {ξ : ℂ} {d B L' S₀ R₀ N₀ K D_B : ℕ} {ω L C₁ C₂ R_cap : ℝ}
    {E₀ E₁ : ℂ → ℂ} {c : ℕ → ℕ → ℤ} {P : Fin K → Polynomial ℂ} {uP vP : Fin K → ℤ → ℤ → ℕ → ℤ}
    (hd_def : d = q.natDegree) (hL'_def : L' = 10000 * d) (hS₀_def : S₀ = 250000 * d)
    (hN₀_def : N₀ = (diskFinset R₀).card) (hK_def : K = 100 * N₀)
    (hRcap_def : R_cap = 5 * Real.sqrt ((K + B : ℕ) : ℝ))
    (hω_pos : 0 < ω) (hω_le2 : ω ≤ 2) (hq_irred : Irreducible q) (hd_ne : d ≠ 0)
    (hd_r_ge1 : (1 : ℝ) ≤ (d : ℝ)) (hd_r_le : (d : ℝ) ≤ 3 * (10 : ℝ) ^ 14)
    (hξ : aeval ξ q = 0) (hξ_norm : ‖ξ‖ ≤ 3) (hξ_ne : ξ ≠ 0)
    (hM_eq_exp : (toC q).mahlerMeasure = Real.exp L)
    (hlt : ‖(ω : ℂ) - ξ‖ < Real.exp (-(8 * (10 : ℝ) ^ 9) * (d : ℝ) ^ 2 * L))
    (hB_pos : 0 < B) (hB_r_ge : (10 : ℝ) ^ 47 ≤ (B : ℝ))
    (hL_le_200B : L ≤ 200 * (B : ℝ)) (hB_le_L199 : (B : ℝ) ≤ L / 199)
    (hS₀_pos : 1 ≤ S₀) (hR₀_ge1000 : 1000 ≤ R₀)
    (hN₀_lo_r : 3224 * (d : ℝ) * (B : ℝ) ≤ (N₀ : ℝ))
    (hN₀_hi_r : (N₀ : ℝ) ≤ 3332 * (d : ℝ) * (B : ℝ))
    (hC₁ : 1 ≤ C₁) (hC₂ : 1 ≤ C₂)
    (hE₀_diff : Differentiable ℂ E₀) (hE₁_diff : Differentiable ℂ E₁)
    (hE₀_bound : ∀ z : ℂ, ‖E₀ z‖ ≤ C₁ * Real.exp (Real.pi * ‖z‖ ^ 2))
    (hE₁_bound : ∀ z : ℂ, ‖E₁ z‖ ≤ C₁ * Real.exp (Real.pi * ‖z‖ ^ 2))
    (hE₀_low : ∀ a b : ℤ, (1 / 2 : ℝ) ≤ ‖E₀ ((a : ℂ) + (b : ℂ) * Complex.I)‖)
    (hderiv_c : ∀ (a b : ℤ) (l s : ℕ),
      iteratedDeriv s (fun z => (E₁ z / E₀ z) ^ l) ((a : ℂ) + (b : ℂ) * Complex.I) =
        (c l s : ℂ) * (2 * (ω : ℂ)) ^ s)
    (hc10 : c 1 0 = 1) (hc11 : c 1 1 = 0) (hc12 : c 1 2 = 4)
    (hc_bound : ∀ l s : ℕ, |(c l s : ℝ)| ≤ (s.factorial : ℝ) * C₂ ^ (l + s))
    (hdisk_card : ∀ R : ℕ, 1000 ≤ R →
      (31 / 10 : ℝ) * (R : ℝ) ^ 2 ≤ ((diskFinset R).card : ℝ) ∧
      ((diskFinset R).card : ℝ) ≤ (32 / 10 : ℝ) * (R : ℝ) ^ 2)
    (hhermite : ∀ (R₁ T : ℕ) (lam Rcirc eps Mmax : ℝ) (G : ℂ → ℂ),
      1000 ≤ R₁ → 1 ≤ T → 1 < lam → lam ≤ 2 → 2 * (lam * (R₁ : ℝ) + 1) ≤ Rcirc →
      0 ≤ eps → 0 ≤ Mmax → Differentiable ℂ G →
      (∀ p ∈ diskFinset R₁, ∀ s < T, ‖iteratedDeriv s G ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)‖ ≤ eps) →
      (∀ w : ℂ, ‖w‖ ≤ Rcirc → ‖G w‖ ≤ Mmax) →
      ∀ z : ℂ, ‖z‖ ≤ lam * (R₁ : ℝ) + 1 →
        ‖G z‖ ≤ ((((lam * (R₁ : ℝ) + 1) ^ 4 + (R₁ : ℝ) ^ 4) / (Rcirc ^ 4 - (R₁ : ℝ) ^ 4)) ^
            (((diskFinset R₁).card * T : ℝ) / 4)) * Mmax +
          Real.exp ((Real.log (4 * (Rcirc + (R₁ : ℝ)) / (R₁ : ℝ)) + 4) *
            ((diskFinset R₁).card * T : ℝ)) * eps)
    (hDB_pos : 0 < D_B) (hDB_le_exp : (D_B : ℝ) ≤ Real.exp (2 * (B : ℝ)))
    (hS0_le_B : (S₀ : ℝ) + 1 ≤ (B : ℝ)) (hK_le_B2 : (K : ℝ) ≤ (B : ℝ) ^ 2)
    (habsorb : (C₁ ^ L') * (C₂ ^ (L' + S₀)) * ((S₀.factorial : ℝ) + 1) *
      Real.exp (20 * (S₀ : ℝ)) * ((10 : ℝ) ^ 30) ≤ Real.exp (B : ℝ))
    (hP_lin : LinearIndependent ℂ P) (hP_deg : ∀ k : Fin K, (P k).natDegree < K + B)
    (hP_exp101 : ∀ (k : Fin K) (z : ℂ), ‖z‖ ≤ R_cap → ‖Polynomial.aeval z (P k)‖ ≤ Real.exp (101 * (K : ℝ)))
    (hP_deriv_bound : ∀ (k : Fin K) (z₀ : ℂ) (s : ℕ), ‖z₀‖ + 1 ≤ R_cap →
      ‖Polynomial.aeval z₀ (Polynomial.derivative^[s] (P k))‖ ≤ (s.factorial : ℝ) * Real.exp (101 * (K : ℝ)))
    (huvP_spec : ∀ (k : Fin K) (a b : ℤ) (s : ℕ),
      ((D_B : ℕ) : ℂ) ^ s * Polynomial.aeval ((a : ℂ) + (b : ℂ) * Complex.I) (Polynomial.derivative^[s] (P k)) =
        (uP k a b s : ℂ) + (vP k a b s : ℂ) * Complex.I)
    (huvP_bound : ∀ (k : Fin K) (p : ℤ × ℤ) (s : ℕ), ‖gaussPt p‖ + 1 ≤ R_cap →
      |(uP k p.1 p.2 s : ℝ)| ≤ (s.factorial : ℝ) * Real.exp (2 * (B : ℝ) * (s : ℝ) + 101 * (K : ℝ)) ∧
      |(vP k p.1 p.2 s : ℝ)| ≤ (s.factorial : ℝ) * Real.exp (2 * (B : ℝ) * (s : ℝ) + 101 * (K : ℝ)))
    (y : Fin K × Fin L' × Fin d → ℤ) (hy_ne : y ≠ 0)
    (hy_abs : ∀ idx, |(y idx : ℝ)| ≤ Real.exp (204 * (B : ℝ) * (S₀ : ℝ) + 101 * (K : ℝ)))
    (hy_van_R0 : ∀ p ∈ diskFinset R₀, ∀ s < S₀,
      aeval ξ (R_part_aux D_B c uP y p s) + Complex.I * aeval ξ (R_part_aux D_B c vP y p s) = 0) :
    False := by
  let R_re : (Fin K × Fin L' × Fin d → ℤ) → ℤ × ℤ → ℕ → Polynomial ℤ := R_part_aux D_B c uP
  let R_im : (Fin K × Fin L' × Fin d → ℤ) → ℤ × ℤ → ℕ → Polynomial ℤ := R_part_aux D_B c vP
  let pcoeff : Fin K → Fin L' → ℂ := fun k l => ∑ j : Fin d, (y (k, l, j) : ℂ) * ξ ^ j.1
  let F_aux : ℂ → ℂ := fun z =>
    ∑ k : Fin K, ∑ l : Fin L', pcoeff k l * Polynomial.aeval z (P k) * (E₁ z / E₀ z) ^ l.1
  let G_aux : ℂ → ℂ := fun z =>
    ∑ k : Fin K, ∑ l : Fin L', pcoeff k l * Polynomial.aeval z (P k) *
      (E₀ z ^ (L' - l.1) * E₁ z ^ l.1)
  have hG_diff : Differentiable ℂ G_aux := by
    dsimp [G_aux]
    refine Differentiable.fun_sum fun k _ => Differentiable.fun_sum fun l _ => ?_
    exact ((differentiable_const _).mul (differentiable_aeval_poly (P k))).mul
      ((hE₀_diff.pow _).mul (hE₁_diff.pow _))
  have hG_eq_E0F : ∀ p : ℤ × ℤ, G_aux =ᶠ[𝓝 (gaussPt p)] fun z => E₀ z ^ L' * F_aux z :=
    G_eq_E0F_aux hE₀_diff hE₀_low
  have hF_deriv : ∀ (p : ℤ × ℤ) (s : ℕ),
      iteratedDeriv s F_aux (gaussPt p) =
        ∑ k : Fin K, ∑ l : Fin L', pcoeff k l *
          ∑ r ∈ Finset.range (s + 1),
            (s.choose r : ℂ) * Polynomial.aeval (gaussPt p) (Polynomial.derivative^[r] (P k)) *
              ((c l.1 (s - r) : ℂ) * (2 * (ω : ℂ)) ^ (s - r)) :=
    F_aux_deriv_aux hE₀_diff hE₁_diff hE₀_low hderiv_c
  have hpcoeff_bound : ∀ k l, ‖pcoeff k l‖ ≤
      (d : ℝ) * (3 : ℝ) ^ d * Real.exp (204 * (B : ℝ) * (S₀ : ℝ) + 101 * (K : ℝ)) := by
    intro k l
    dsimp [pcoeff]
    calc ‖∑ j : Fin d, (y (k, l, j) : ℂ) * ξ ^ j.1‖
        ≤ ∑ _j : Fin d, Real.exp (204 * (B : ℝ) * (S₀ : ℝ) + 101 * (K : ℝ)) * (3 : ℝ) ^ d := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [norm_mul, Complex.norm_intCast, norm_pow]
          have hξp : ‖ξ‖ ^ j.1 ≤ (3 : ℝ) ^ d :=
            (pow_le_pow_left₀ (norm_nonneg _) hξ_norm j.1).trans
              (pow_le_pow_right₀ (by norm_num) j.isLt.le)
          exact mul_le_mul (hy_abs (k, l, j)) hξp (by positivity) (Real.exp_pos _).le
      _ = (d : ℝ) * (3 : ℝ) ^ d * Real.exp (204 * (B : ℝ) * (S₀ : ℝ) + 101 * (K : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hR_deg : ∀ p s, s < S₀ → (R_re y p s).natDegree ≤ d + S₀ ∧ (R_im y p s).natDegree ≤ d + S₀ :=
    fun p s hs => ⟨R_part_deg_aux D_B c uP y p hs, R_part_deg_aux D_B c vP y p hs⟩
  have hR_eval : ∀ p s,
      aeval ξ (R_re y p s) + Complex.I * aeval ξ (R_im y p s) =
        ((D_B : ℕ) : ℂ) ^ s *
          ∑ k : Fin K, ∑ l : Fin L', (∑ j : Fin d, (y (k, l, j) : ℂ) * ξ ^ j.1) *
            ∑ r ∈ Finset.range (s + 1),
              (s.choose r : ℂ) * Polynomial.aeval (gaussPt p) (Polynomial.derivative^[r] (P k)) *
                ((c l.1 (s - r) : ℂ) * (2 * ξ) ^ (s - r)) :=
    R_part_eval_aux huvP_spec ξ y
  have hF_approx : ∀ (p : ℤ × ℤ) (s : ℕ), ‖gaussPt p‖ + 1 ≤ R_cap → s < S₀ →
      ‖iteratedDeriv s F_aux (gaussPt p) -
        (aeval ξ (R_re y p s) + Complex.I * aeval ξ (R_im y p s)) / ((D_B : ℕ) : ℂ) ^ s‖ ≤
        Real.exp (206 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ)) * ‖(ω : ℂ) - ξ‖ :=
    F_approx_aux hL'_def hS₀_def hω_pos hω_le2 hξ_norm hd_r_ge1 hd_r_le hB_r_ge hDB_pos hC₁ hC₂
      hc_bound hP_deriv_bound hS0_le_B hK_le_B2 habsorb hpcoeff_bound hF_deriv hR_eval
  have hR_l1 : ∀ (p : ℤ × ℤ) (s : ℕ), ‖gaussPt p‖ + 1 ≤ R_cap → s < S₀ →
      (∑ i ∈ Finset.range (d + S₀ + 1), |((R_re y p s).coeff i : ℝ)| ≤
        (1 / 2 : ℝ) * Real.exp (207 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ))) ∧
      (∑ i ∈ Finset.range (d + S₀ + 1), |((R_im y p s).coeff i : ℝ)| ≤
        (1 / 2 : ℝ) * Real.exp (207 * (B : ℝ) * (S₀ : ℝ) + 202 * (K : ℝ))) :=
    R_l1_aux hL'_def hS₀_def hd_r_ge1 hd_r_le hB_r_ge hDB_le_exp hC₁ hC₂
      hc_bound huvP_bound hy_abs hS0_le_B hK_le_B2 habsorb
  have hextrap_step : ∀ R : ℕ, R₀ ≤ R → (diskFinset R).card < K + B →
      (∀ p ∈ diskFinset R, ∀ s < S₀, aeval ξ (R_re y p s) + Complex.I * aeval ξ (R_im y p s) = 0) →
      (∀ p ∈ diskFinset (Nat.floor ((23 / 20 : ℝ) * (R : ℝ))), ∀ s < S₀,
        aeval ξ (R_re y p s) + Complex.I * aeval ξ (R_im y p s) = 0) :=
    fun R hR_ge hR_card_lt hvan_R =>
      extrap_step_aux hd_def hL'_def hS₀_def hN₀_def hK_def hRcap_def rfl (fun _ => rfl)
        hq_irred hd_ne hd_r_ge1 hd_r_le hξ hξ_norm hM_eq_exp hlt hB_pos hB_r_ge hL_le_200B hB_le_L199
        hS₀_pos hR₀_ge1000 hN₀_lo_r hN₀_hi_r hC₁ hC₂ hE₀_diff hE₁_diff hE₀_bound hE₁_bound hE₀_low
        hdisk_card hhermite hDB_pos hDB_le_exp hS0_le_B hK_le_B2 habsorb hP_exp101 hpcoeff_bound
        hG_diff hG_eq_E0F hF_approx hR_deg hR_l1 R hR_ge hR_card_lt hvan_R
  obtain ⟨R_final, hRf_card, hRf_van⟩ :=
    iter_extrap_aux (K := K) (B := B) (R₀ := R₀)
      (Pred := fun p => ∀ s < S₀, aeval ξ (R_re y p s) + Complex.I * aeval ξ (R_im y p s) = 0)
      hR₀_ge1000 hextrap_step hy_van_R0
  have hE0_0_ne : E₀ 0 ≠ 0 := by
    have hlow := hE₀_low 0 0
    simp at hlow
    intro h0; rw [h0, norm_zero] at hlow; linarith
  have hS0_ge_2L' : 2 * L' ≤ S₀ := by omega
  have hvan_inner : ∀ p ∈ diskFinset R_final, ∀ s < S₀,
      ∑ k : Fin K, ∑ l : Fin L', pcoeff k l *
        ∑ r ∈ Finset.range (s + 1),
          (s.choose r : ℂ) * Polynomial.aeval (gaussPt p) (Polynomial.derivative^[r] (P k)) *
            ((c l.1 (s - r) : ℂ) * (2 * ξ) ^ (s - r)) = 0 := by
    intro p hp s hs
    have h0 := hRf_van p hp s hs
    rw [hR_eval p s] at h0
    have hDBs : ((D_B : ℕ) : ℂ) ^ s ≠ 0 := pow_ne_zero s (Nat.cast_ne_zero.mpr hDB_pos.ne')
    exact (mul_eq_zero.mp h0).resolve_left hDBs
  have hpcoeff_zero := zero_estimate_aux hω_pos hξ_ne hE₀_diff hE₁_diff hE0_0_ne
    (fun l s => by have h := hderiv_c 0 0 l s; simp only [Int.cast_zero, zero_mul, add_zero] at h; exact h)
    hc10 hc11 hc12 hS0_ge_2L' hRf_card hP_lin hP_deg pcoeff hvan_inner
  exact hy_ne (y_eq_zero_of_pcoeff_zero_aux hd_def hq_irred hd_ne hξ y hpcoeff_zero)

private lemma main_body_aux
    {q : Polynomial ℤ} {ξ : ℂ} {d B L' S₀ R₀ N₀ K D_B Lmax Smax : ℕ} {ω L C₁ C₂ C_absorb : ℝ}
    {E₀ E₁ : ℂ → ℂ} {c : ℕ → ℕ → ℤ} {P : Fin K → Polynomial ℂ} {uP vP : Fin K → ℤ → ℤ → ℕ → ℤ}
    (hd_def : d = q.natDegree) (hL'_def : L' = 10000 * d) (hS₀_def : S₀ = 250000 * d)
    (hN₀_def : N₀ = (diskFinset R₀).card) (hK_def : K = 100 * N₀)
    (hCabs_def : C_absorb = Real.log C₁ * (Lmax : ℝ) + Real.log C₂ * ((Lmax + Smax : ℕ) : ℝ) +
      ((Smax : ℝ) ^ 2 + 1) + (Smax : ℝ) * 20 + (10 : ℝ) ^ 30)
    (hω_pos : 0 < ω) (hω_le2 : ω ≤ 2) (hq_irred : Irreducible q) (hq_ne : q ≠ 0)
    (hd1 : 1 ≤ d) (hd_pos : 0 < d) (hd_ne : d ≠ 0)
    (hd_r_ge1 : (1 : ℝ) ≤ (d : ℝ)) (hd_r_le : (d : ℝ) ≤ 3 * (10 : ℝ) ^ 14)
    (hξ : aeval ξ q = 0) (hξ_norm : ‖ξ‖ ≤ 3) (hξ_ne : ξ ≠ 0)
    (hM_eq_exp : (toC q).mahlerMeasure = Real.exp L)
    (hlt : ‖(ω : ℂ) - ξ‖ < Real.exp (-(8 * (10 : ℝ) ^ 9) * (d : ℝ) ^ 2 * L))
    (hB_pos : 0 < B) (hB_r_ge : (10 : ℝ) ^ 47 ≤ (B : ℝ))
    (hL_le_200B : L ≤ 200 * (B : ℝ)) (hB_le_L199 : (B : ℝ) ≤ L / 199)
    (hCabs_le_B : C_absorb ≤ (B : ℝ))
    (hS₀_pos : 1 ≤ S₀) (hL'_le_Lmax : L' ≤ Lmax) (hS₀_le_Smax : S₀ ≤ Smax)
    (hR₀_ge1000 : 1000 ≤ R₀) (hR₀_sq_hi : (R₀ : ℝ) ^ 2 ≤ 1041 * (d : ℝ) * (B : ℝ))
    (hN₀_lo_r : 3224 * (d : ℝ) * (B : ℝ) ≤ (N₀ : ℝ))
    (hN₀_hi_r : (N₀ : ℝ) ≤ 3332 * (d : ℝ) * (B : ℝ)) (hN₀_pos : 1 ≤ N₀)
    (hC₁ : 1 ≤ C₁) (hC₂ : 1 ≤ C₂)
    (hE₀_diff : Differentiable ℂ E₀) (hE₁_diff : Differentiable ℂ E₁)
    (hE₀_bound : ∀ z : ℂ, ‖E₀ z‖ ≤ C₁ * Real.exp (Real.pi * ‖z‖ ^ 2))
    (hE₁_bound : ∀ z : ℂ, ‖E₁ z‖ ≤ C₁ * Real.exp (Real.pi * ‖z‖ ^ 2))
    (hE₀_low : ∀ a b : ℤ, (1 / 2 : ℝ) ≤ ‖E₀ ((a : ℂ) + (b : ℂ) * Complex.I)‖)
    (hderiv_c : ∀ (a b : ℤ) (l s : ℕ),
      iteratedDeriv s (fun z => (E₁ z / E₀ z) ^ l) ((a : ℂ) + (b : ℂ) * Complex.I) =
        (c l s : ℂ) * (2 * (ω : ℂ)) ^ s)
    (hc10 : c 1 0 = 1) (hc11 : c 1 1 = 0) (hc12 : c 1 2 = 4)
    (hc_bound : ∀ l s : ℕ, |(c l s : ℝ)| ≤ (s.factorial : ℝ) * C₂ ^ (l + s))
    (hdisk_card : ∀ R : ℕ, 1000 ≤ R →
      (31 / 10 : ℝ) * (R : ℝ) ^ 2 ≤ ((diskFinset R).card : ℝ) ∧
      ((diskFinset R).card : ℝ) ≤ (32 / 10 : ℝ) * (R : ℝ) ^ 2)
    (hhermite : ∀ (R₁ T : ℕ) (lam Rcirc eps Mmax : ℝ) (G : ℂ → ℂ),
      1000 ≤ R₁ → 1 ≤ T → 1 < lam → lam ≤ 2 → 2 * (lam * (R₁ : ℝ) + 1) ≤ Rcirc →
      0 ≤ eps → 0 ≤ Mmax → Differentiable ℂ G →
      (∀ p ∈ diskFinset R₁, ∀ s < T, ‖iteratedDeriv s G ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)‖ ≤ eps) →
      (∀ w : ℂ, ‖w‖ ≤ Rcirc → ‖G w‖ ≤ Mmax) →
      ∀ z : ℂ, ‖z‖ ≤ lam * (R₁ : ℝ) + 1 →
        ‖G z‖ ≤ ((((lam * (R₁ : ℝ) + 1) ^ 4 + (R₁ : ℝ) ^ 4) / (Rcirc ^ 4 - (R₁ : ℝ) ^ 4)) ^
            (((diskFinset R₁).card * T : ℝ) / 4)) * Mmax +
          Real.exp ((Real.log (4 * (Rcirc + (R₁ : ℝ)) / (R₁ : ℝ)) + 4) *
            ((diskFinset R₁).card * T : ℝ)) * eps)
    (hDB_pos : 0 < D_B) (hDB_le_exp : (D_B : ℝ) ≤ Real.exp (2 * (B : ℝ)))
    (hP_lin : LinearIndependent ℂ P) (hP_deg : ∀ k : Fin K, (P k).natDegree < K + B)
    (hP_bound : ∀ (k : Fin K) (R : ℝ), Real.sqrt (B : ℝ) ≤ R → ∀ z : ℂ, ‖z‖ ≤ R →
      ‖Polynomial.aeval z (P k)‖ ≤ (Real.exp 25 * R / Real.sqrt (B : ℝ)) ^ (2 * K + B))
    (huvP_spec : ∀ (k : Fin K) (a b : ℤ) (s : ℕ),
      ((D_B : ℕ) : ℂ) ^ s * Polynomial.aeval ((a : ℂ) + (b : ℂ) * Complex.I) (Polynomial.derivative^[s] (P k)) =
        (uP k a b s : ℂ) + (vP k a b s : ℂ) * Complex.I) :
    False := by
  subst hd_def
  set R_cap : ℝ := 5 * Real.sqrt ((K + B : ℕ) : ℝ) with hRcap_def
  have hRcap_ge_sqrtB : Real.sqrt (B : ℝ) ≤ R_cap := by
    dsimp [R_cap]
    have hle : (B : ℝ) ≤ ((K + B : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left B K
    have hsq := Real.sqrt_le_sqrt hle
    linarith [Real.sqrt_nonneg (B : ℝ)]
  have hRcap_ratio : R_cap / Real.sqrt (B : ℝ) ≤ Real.exp 25 := by
    have hsqrtB_pos : 0 < Real.sqrt (B : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hB_pos)
    rw [div_le_iff₀ hsqrtB_pos]
    dsimp [R_cap]
    have hKB : ((K + B : ℕ) : ℝ) ≤ 400000 * (q.natDegree : ℝ) * (B : ℝ) := by
      have hK_eq : (K : ℝ) = 100 * (N₀ : ℝ) := by rw [hK_def]; push_cast; ring
      push_cast
      nlinarith only [hK_eq, hN₀_hi_r, hd_r_ge1, hB_r_ge]
    have hsq_le : Real.sqrt ((K + B : ℕ) : ℝ) ≤ Real.sqrt (400000 * (3 * (10 : ℝ) ^ 14)) * Real.sqrt (B : ℝ) := by
      rw [← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      nlinarith only [hKB, hd_r_le, hB_r_ge]
    have hconst : 5 * Real.sqrt (400000 * (3 * (10 : ℝ) ^ 14)) ≤ Real.exp 25 := by
      have h1 : 5 * Real.sqrt (400000 * (3 * (10 : ℝ) ^ 14)) ≤ 6 * (10 : ℝ) ^ 10 := by
        have hsq : Real.sqrt (400000 * (3 * (10 : ℝ) ^ 14)) ≤ 12 * (10 : ℝ) ^ 9 := by
          rw [Real.sqrt_le_iff]
          constructor <;> norm_num
        linarith
      have h2 : 6 * (10 : ℝ) ^ 10 ≤ Real.exp 25 := by
        have he : (271 / 100 : ℝ) ^ 25 < Real.exp 25 := by
          rw [show (25 : ℝ) = ((25 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
          exact pow_lt_pow_left₀ exp_one_gt_271 (by norm_num) (by norm_num)
        have hnum : 6 * (10 : ℝ) ^ 10 ≤ (271 / 100 : ℝ) ^ 25 := by norm_num
        linarith
      exact h1.trans h2
    calc 5 * Real.sqrt ((K + B : ℕ) : ℝ)
        ≤ 5 * (Real.sqrt (400000 * (3 * (10 : ℝ) ^ 14)) * Real.sqrt (B : ℝ)) :=
          mul_le_mul_of_nonneg_left hsq_le (by norm_num)
      _ = (5 * Real.sqrt (400000 * (3 * (10 : ℝ) ^ 14))) * Real.sqrt (B : ℝ) := by ring
      _ ≤ Real.exp 25 * Real.sqrt (B : ℝ) := mul_le_mul_of_nonneg_right hconst hsqrtB_pos.le
  have hP_exp101 : ∀ (k : Fin K) (z : ℂ), ‖z‖ ≤ R_cap →
      ‖Polynomial.aeval z (P k)‖ ≤ Real.exp (101 * (K : ℝ)) := by
    intro k z hz
    have h1 := hP_bound k R_cap hRcap_ge_sqrtB z hz
    have hbase : Real.exp 25 * R_cap / Real.sqrt (B : ℝ) ≤ Real.exp 50 := by
      rw [mul_div_assoc]
      calc Real.exp 25 * (R_cap / Real.sqrt (B : ℝ))
          ≤ Real.exp 25 * Real.exp 25 := mul_le_mul_of_nonneg_left hRcap_ratio (Real.exp_pos _).le
        _ = Real.exp 50 := by rw [← Real.exp_add]; norm_num
    have hbase_nn : 0 ≤ Real.exp 25 * R_cap / Real.sqrt (B : ℝ) :=
      div_nonneg (mul_nonneg (Real.exp_pos _).le (le_trans (Real.sqrt_nonneg _) hRcap_ge_sqrtB)) (Real.sqrt_nonneg _)
    calc ‖Polynomial.aeval z (P k)‖
        ≤ (Real.exp 25 * R_cap / Real.sqrt (B : ℝ)) ^ (2 * K + B) := h1
      _ ≤ (Real.exp 50) ^ (2 * K + B) := pow_le_pow_left₀ hbase_nn hbase _
      _ = Real.exp (50 * ((2 * K + B : ℕ) : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (101 * (K : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have hBK_le : (B : ℝ) ≤ (K : ℝ) / 100 := by
            have hK_eq : (K : ℝ) = 100 * (N₀ : ℝ) := by rw [hK_def]; push_cast; ring
            nlinarith only [hK_eq, hN₀_lo_r, hd_r_ge1, hB_r_ge]
          push_cast
          linarith only [hBK_le]
  have hP_deriv_bound : ∀ (k : Fin K) (z₀ : ℂ) (s : ℕ), ‖z₀‖ + 1 ≤ R_cap →
      ‖Polynomial.aeval z₀ (Polynomial.derivative^[s] (P k))‖ ≤
        (s.factorial : ℝ) * Real.exp (101 * (K : ℝ)) := by
    intro k z₀ s hz₀
    rw [← iteratedDeriv_aeval_poly]
    have hdiff : Differentiable ℂ (fun w => Polynomial.aeval w (P k)) :=
      differentiable_aeval_poly (P k)
    have hsp : ∀ w ∈ sphere z₀ 1, ‖Polynomial.aeval w (P k)‖ ≤ Real.exp (101 * (K : ℝ)) := by
      intro w hw
      have hdist : ‖w - z₀‖ = 1 := by simpa [mem_sphere_iff_norm] using hw
      have hw_le : ‖w‖ ≤ R_cap := by
        have htri : ‖w‖ ≤ ‖w - z₀‖ + ‖z₀‖ := by
          have := norm_add_le (w - z₀) z₀
          simpa using this
        linarith
      exact hP_exp101 k w hw_le
    simpa using cauchy_iteratedDeriv_bound hdiff z₀ zero_lt_one hsp s
  have huvP_bound : ∀ (k : Fin K) (p : ℤ × ℤ) (s : ℕ), ‖gaussPt p‖ + 1 ≤ R_cap →
      |(uP k p.1 p.2 s : ℝ)| ≤ (s.factorial : ℝ) * Real.exp (2 * (B : ℝ) * (s : ℝ) + 101 * (K : ℝ)) ∧
      |(vP k p.1 p.2 s : ℝ)| ≤ (s.factorial : ℝ) * Real.exp (2 * (B : ℝ) * (s : ℝ) + 101 * (K : ℝ)) := by
    intro k p s hp
    have heq := huvP_spec k p.1 p.2 s
    have hnorm_uv : ‖(uP k p.1 p.2 s : ℂ) + (vP k p.1 p.2 s : ℂ) * Complex.I‖ ≤
        (s.factorial : ℝ) * Real.exp (2 * (B : ℝ) * (s : ℝ) + 101 * (K : ℝ)) := by
      rw [← heq, norm_mul, norm_pow, Complex.norm_natCast]
      have hDBs : (D_B : ℝ) ^ s ≤ Real.exp (2 * (B : ℝ) * (s : ℝ)) := by
        calc (D_B : ℝ) ^ s ≤ (Real.exp (2 * (B : ℝ))) ^ s :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hDB_le_exp s
          _ = Real.exp (2 * (B : ℝ) * (s : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
      have hPd := hP_deriv_bound k (gaussPt p) s hp
      calc (D_B : ℝ) ^ s * ‖Polynomial.aeval (gaussPt p) (Polynomial.derivative^[s] (P k))‖
          ≤ Real.exp (2 * (B : ℝ) * (s : ℝ)) * ((s.factorial : ℝ) * Real.exp (101 * (K : ℝ))) :=
            mul_le_mul hDBs hPd (norm_nonneg _) (Real.exp_pos _).le
        _ = (s.factorial : ℝ) * Real.exp (2 * (B : ℝ) * (s : ℝ) + 101 * (K : ℝ)) := by
            rw [Real.exp_add]; ring
    have hre : |(uP k p.1 p.2 s : ℝ)| ≤ ‖(uP k p.1 p.2 s : ℂ) + (vP k p.1 p.2 s : ℂ) * Complex.I‖ := by
      have h1 := Complex.abs_re_le_norm ((uP k p.1 p.2 s : ℂ) + (vP k p.1 p.2 s : ℂ) * Complex.I)
      simpa using h1
    have him : |(vP k p.1 p.2 s : ℝ)| ≤ ‖(uP k p.1 p.2 s : ℂ) + (vP k p.1 p.2 s : ℂ) * Complex.I‖ := by
      have h1 := Complex.abs_im_le_norm ((uP k p.1 p.2 s : ℂ) + (vP k p.1 p.2 s : ℂ) * Complex.I)
      simpa using h1
    exact ⟨hre.trans hnorm_uv, him.trans hnorm_uv⟩
  set q1 : ℕ := ∑ i ∈ Finset.range (q.natDegree + 1), (q.coeff i).natAbs with hq1_def
  have hq1_r : (q1 : ℝ) = ∑ i ∈ Finset.range (q.natDegree + 1), |(q.coeff i : ℝ)| := by
    dsimp [q1]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hq1_pow_le : (q1 : ℝ) ^ (q.natDegree + S₀) ≤ Real.exp (201 * (B : ℝ) * (S₀ : ℝ)) := by
    have hq1_le : (q1 : ℝ) ≤ (2 : ℝ) ^ q.natDegree * Real.exp L := by
      rw [hq1_r, ← hM_eq_exp]
      exact l1_le_two_pow_mul_mahler q
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [exp_one_gt_271]
    have hq1_exp : (q1 : ℝ) ≤ Real.exp ((q.natDegree : ℝ) + L) := by
      calc (q1 : ℝ) ≤ (2 : ℝ) ^ q.natDegree * Real.exp L := hq1_le
        _ ≤ (Real.exp 1) ^ q.natDegree * Real.exp L :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h2e q.natDegree) (Real.exp_pos L).le
        _ = Real.exp ((q.natDegree : ℝ) + L) := by rw [← Real.exp_nat_mul, mul_one, ← Real.exp_add]
    calc (q1 : ℝ) ^ (q.natDegree + S₀)
        ≤ (Real.exp ((q.natDegree : ℝ) + L)) ^ (q.natDegree + S₀) := pow_le_pow_left₀ (Nat.cast_nonneg _) hq1_exp _
      _ = Real.exp (((q.natDegree + S₀ : ℕ) : ℝ) * ((q.natDegree : ℝ) + L)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (201 * (B : ℝ) * (S₀ : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have hS0_r : (S₀ : ℝ) = 250000 * (q.natDegree : ℝ) := by rw [hS₀_def]; push_cast; ring
          have hdS0 : ((q.natDegree + S₀ : ℕ) : ℝ) ≤ (250001 / 250000 : ℝ) * (S₀ : ℝ) := by
            push_cast; linarith only [hS0_r]
          have hdL : (q.natDegree : ℝ) + L ≤ (20001 / 100 : ℝ) * (B : ℝ) := by
            linarith only [hd_r_le, hB_r_ge, hL_le_200B]
          nlinarith only [hdS0, hdL, Nat.cast_nonneg (α := ℝ) S₀, Nat.cast_nonneg (α := ℝ) B]
  have hS0_le_B : (S₀ : ℝ) + 1 ≤ (B : ℝ) := by
    have hS0_r : (S₀ : ℝ) = 250000 * (q.natDegree : ℝ) := by rw [hS₀_def]; push_cast; ring
    linarith only [hS0_r, hd_r_le, hB_r_ge]
  have hK_le_B2 : (K : ℝ) ≤ (B : ℝ) ^ 2 := by
    have hK_r : (K : ℝ) = 100 * (N₀ : ℝ) := by rw [hK_def]; push_cast; ring
    have hdB : 400000 * (q.natDegree : ℝ) ≤ (B : ℝ) := by linarith only [hd_r_le, hB_r_ge]
    nlinarith only [hK_r, hN₀_hi_r, hdB, hB_r_ge]
  have habsorb : (C₁ ^ L') * (C₂ ^ (L' + S₀)) * ((S₀.factorial : ℝ) + 1) *
      Real.exp (20 * (S₀ : ℝ)) * ((10 : ℝ) ^ 30) ≤ Real.exp (B : ℝ) := by
    have h1 : C₁ ^ L' ≤ Real.exp (Real.log C₁ * (Lmax : ℝ)) := by
      have hC1_pos : 0 < C₁ := by linarith
      have hlog_nn : 0 ≤ Real.log C₁ := Real.log_nonneg hC₁
      calc C₁ ^ L' = (Real.exp (Real.log C₁)) ^ L' := by rw [Real.exp_log hC1_pos]
        _ = Real.exp (Real.log C₁ * (L' : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ Real.exp (Real.log C₁ * (Lmax : ℝ)) := by
            apply Real.exp_le_exp.mpr
            exact mul_le_mul_of_nonneg_left (by exact_mod_cast hL'_le_Lmax) hlog_nn
    have h2 : C₂ ^ (L' + S₀) ≤ Real.exp (Real.log C₂ * ((Lmax + Smax : ℕ) : ℝ)) := by
      have hC2_pos : 0 < C₂ := by linarith
      have hlog_nn : 0 ≤ Real.log C₂ := Real.log_nonneg hC₂
      calc C₂ ^ (L' + S₀) = (Real.exp (Real.log C₂)) ^ (L' + S₀) := by rw [Real.exp_log hC2_pos]
        _ = Real.exp (Real.log C₂ * ((L' + S₀ : ℕ) : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ Real.exp (Real.log C₂ * ((Lmax + Smax : ℕ) : ℝ)) := by
            apply Real.exp_le_exp.mpr
            exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.add_le_add hL'_le_Lmax hS₀_le_Smax) hlog_nn
    have h3 : (S₀.factorial : ℝ) + 1 ≤ Real.exp ((Smax : ℝ) ^ 2 + 1) := by
      have hfac_pow : S₀.factorial ≤ S₀ ^ S₀ := Nat.factorial_le_pow S₀
      have hS0_le : (S₀ : ℝ) ≤ (Smax : ℝ) := by exact_mod_cast hS₀_le_Smax
      have hfac_exp : (S₀.factorial : ℝ) ≤ Real.exp ((Smax : ℝ) ^ 2) := by
        have h1 : (S₀.factorial : ℝ) ≤ (S₀ : ℝ) ^ S₀ := by exact_mod_cast hfac_pow
        have h2 : (S₀ : ℝ) ≤ Real.exp (S₀ : ℝ) := by linarith only [Real.add_one_le_exp (S₀ : ℝ)]
        calc (S₀.factorial : ℝ) ≤ (S₀ : ℝ) ^ S₀ := h1
          _ ≤ (Real.exp (S₀ : ℝ)) ^ S₀ := pow_le_pow_left₀ (Nat.cast_nonneg _) h2 S₀
          _ = Real.exp ((S₀ : ℝ) ^ 2) := by rw [← Real.exp_nat_mul, sq]
          _ ≤ Real.exp ((Smax : ℝ) ^ 2) := Real.exp_le_exp.mpr
              (pow_le_pow_left₀ (Nat.cast_nonneg _) hS0_le 2)
      have h1_le : (1 : ℝ) ≤ Real.exp ((Smax : ℝ) ^ 2) := Real.one_le_exp (sq_nonneg _)
      have h2_le : (2 : ℝ) ≤ Real.exp 1 := by linarith only [exp_one_gt_271]
      calc (S₀.factorial : ℝ) + 1 ≤ Real.exp ((Smax : ℝ) ^ 2) + Real.exp ((Smax : ℝ) ^ 2) :=
            add_le_add hfac_exp h1_le
        _ = Real.exp ((Smax : ℝ) ^ 2) * 2 := by ring
        _ ≤ Real.exp ((Smax : ℝ) ^ 2) * Real.exp 1 :=
            mul_le_mul_of_nonneg_left h2_le (Real.exp_pos _).le
        _ = Real.exp ((Smax : ℝ) ^ 2 + 1) := (Real.exp_add _ _).symm
    have h4 : Real.exp (20 * (S₀ : ℝ)) ≤ Real.exp ((Smax : ℝ) * 20) := by
      apply Real.exp_le_exp.mpr
      have : (S₀ : ℝ) ≤ (Smax : ℝ) := by exact_mod_cast hS₀_le_Smax
      linarith
    have h5 : (10 : ℝ) ^ 30 ≤ Real.exp ((10 : ℝ) ^ 30) := by
      linarith only [Real.add_one_le_exp ((10 : ℝ) ^ 30)]
    calc (C₁ ^ L') * (C₂ ^ (L' + S₀)) * ((S₀.factorial : ℝ) + 1) * Real.exp (20 * (S₀ : ℝ)) * ((10 : ℝ) ^ 30)
        ≤ Real.exp (Real.log C₁ * (Lmax : ℝ)) * Real.exp (Real.log C₂ * ((Lmax + Smax : ℕ) : ℝ)) *
            Real.exp ((Smax : ℝ) ^ 2 + 1) * Real.exp ((Smax : ℝ) * 20) *
            Real.exp ((10 : ℝ) ^ 30) := by gcongr
      _ = Real.exp C_absorb := by
          rw [hCabs_def]
          simp only [← Real.exp_add]
      _ ≤ Real.exp (B : ℝ) := Real.exp_le_exp.mpr hCabs_le_B
  have hSiegel : ∃ y : Fin K × Fin L' × Fin q.natDegree → ℤ,
      y ≠ 0 ∧
      (∀ idx, |(y idx : ℝ)| ≤ Real.exp (204 * (B : ℝ) * (S₀ : ℝ) + 101 * (K : ℝ))) ∧
      (∀ p ∈ diskFinset R₀, ∀ s < S₀,
        aeval ξ (R_part_aux D_B c uP y p s) + Complex.I * aeval ξ (R_part_aux D_B c vP y p s) = 0) :=
    siegel_step_aux hL'_def hS₀_def hN₀_def hK_def hRcap_def
      hd1 hd_pos hd_r_ge1 hd_r_le hq_ne hξ hB_r_ge hR₀_sq_hi hN₀_lo_r hN₀_hi_r
      hN₀_pos hS₀_pos hC₁ hC₂ hc_bound hDB_le_exp huvP_bound
      (by simpa only [← hq1_def] using hq1_pow_le) hS0_le_B hK_le_B2 habsorb
  obtain ⟨y, hy_ne, hy_abs, hy_van_R0⟩ := hSiegel
  exact main_after_siegel_aux rfl hL'_def hS₀_def hN₀_def hK_def hRcap_def
    hω_pos hω_le2 hq_irred hd_ne hd_r_ge1 hd_r_le hξ hξ_norm hξ_ne hM_eq_exp hlt
    hB_pos hB_r_ge hL_le_200B hB_le_L199 hS₀_pos hR₀_ge1000 hN₀_lo_r hN₀_hi_r
    hC₁ hC₂ hE₀_diff hE₁_diff hE₀_bound hE₁_bound hE₀_low hderiv_c hc10 hc11 hc12 hc_bound
    hdisk_card hhermite hDB_pos hDB_le_exp hS0_le_B hK_le_B2 habsorb
    hP_lin hP_deg hP_exp101 hP_deriv_bound huvP_spec huvP_bound
    y hy_ne hy_abs hy_van_R0

end Auxiliary

/-- Pillar H1: Lemniscatic elliptic-theta analytic package.
Provides entire projective coordinates `E0, E1` for `wp(2 * omega * z + omega)` on the square
lattice `2 * omega * Z[i]`, with `O(exp(pi * |z|^2))` growth, uniform lower bound at Gaussian
integers, and exact integer derivatives `(c l s) * (2 * omega)^s` at every Gaussian integer. -/
def H1 : Prop :=
  let ω : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)
  1 ≤ ω ∧ ω ≤ 2 ∧
  ∃ (E₀ E₁ : ℂ → ℂ) (c : ℕ → ℕ → ℤ) (C₁ C₂ : ℝ),
    1 ≤ C₁ ∧ 1 ≤ C₂ ∧
    Differentiable ℂ E₀ ∧
    Differentiable ℂ E₁ ∧
    (∀ z : ℂ, ‖E₀ z‖ ≤ C₁ * Real.exp (Real.pi * ‖z‖ ^ 2)) ∧
    (∀ z : ℂ, ‖E₁ z‖ ≤ C₁ * Real.exp (Real.pi * ‖z‖ ^ 2)) ∧
    (∀ a b : ℤ, (1 / 2 : ℝ) ≤ ‖E₀ ((a : ℂ) + (b : ℂ) * Complex.I)‖) ∧
    (∀ (a b : ℤ) (l s : ℕ),
      iteratedDeriv s (fun z => (E₁ z / E₀ z) ^ l) ((a : ℂ) + (b : ℂ) * Complex.I) =
        (c l s : ℂ) * (2 * (ω : ℂ)) ^ s) ∧
    c 1 0 = 1 ∧ c 1 1 = 0 ∧ c 1 2 = 4 ∧
    (∀ l s : ℕ, |(c l s : ℝ)| ≤ (s.factorial : ℝ) * C₂ ^ (l + s))

/-- Pillar H2: Gaussian-integer Feldman polynomial basis.
For every `B >= 100000` and `K >= 1`, produces `K` linearly independent polynomials `P k`
of degree `< K + B` whose `lcmUpto(B)^s`-scaled `s`-th derivatives at every Gaussian integer
are Gaussian integers, with uniform growth bound `(exp 25 * R / sqrt B)^(2 * K + B)` on `|z| <= R`. -/
def H2 : Prop :=
  ∀ (B K : ℕ), 100000 ≤ B → 1 ≤ K →
    ∃ P : Fin K → Polynomial ℂ,
      LinearIndependent ℂ P ∧
      (∀ k : Fin K, (P k).natDegree < K + B) ∧
      (∀ (k : Fin K) (a b : ℤ) (s : ℕ),
        ∃ u v : ℤ,
          ((Nat.lcmUpto B : ℕ) : ℂ) ^ s *
              Polynomial.aeval ((a : ℂ) + (b : ℂ) * Complex.I) (Polynomial.derivative^[s] (P k)) =
            (u : ℂ) + (v : ℂ) * Complex.I) ∧
      (∀ (k : Fin K) (R : ℝ), Real.sqrt (B : ℝ) ≤ R →
        ∀ z : ℂ, ‖z‖ ≤ R →
          ‖Polynomial.aeval z (P k)‖ ≤
            (Real.exp 25 * R / Real.sqrt (B : ℝ)) ^ (2 * K + B))

/-- Pillar H3: 4-fold symmetric 2D disk Hermite extrapolation and Gauss circle count.
Provides the Gaussian-integer disk count `3.1 * R^2 <= #disk(R) <= 3.2 * R^2` for `R >= 1000`
and the 4-fold symmetric Schwarz-Hermite maximum modulus estimate on disks. -/
def H3 : Prop :=
  let disk : ℕ → Finset (ℤ × ℤ) := fun R =>
    (Finset.Icc (-(R : ℤ)) (R : ℤ) ×ˢ Finset.Icc (-(R : ℤ)) (R : ℤ)).filter
      (fun p => p.1 ^ 2 + p.2 ^ 2 ≤ (R : ℤ) ^ 2)
  (∀ R : ℕ, 1000 ≤ R →
    (31 / 10 : ℝ) * (R : ℝ) ^ 2 ≤ ((disk R).card : ℝ) ∧
    ((disk R).card : ℝ) ≤ (32 / 10 : ℝ) * (R : ℝ) ^ 2) ∧
  (∀ (R₀ T : ℕ) (lam Rcirc eps Mmax : ℝ) (G : ℂ → ℂ),
    1000 ≤ R₀ →
    1 ≤ T →
    1 < lam → lam ≤ 2 →
    2 * (lam * (R₀ : ℝ) + 1) ≤ Rcirc →
    0 ≤ eps → 0 ≤ Mmax →
    Differentiable ℂ G →
    (∀ p ∈ disk R₀, ∀ s < T,
      ‖iteratedDeriv s G ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)‖ ≤ eps) →
    (∀ w : ℂ, ‖w‖ ≤ Rcirc → ‖G w‖ ≤ Mmax) →
    ∀ z : ℂ, ‖z‖ ≤ lam * (R₀ : ℝ) + 1 →
      ‖G z‖ ≤
        ((((lam * (R₀ : ℝ) + 1) ^ 4 + (R₀ : ℝ) ^ 4) / (Rcirc ^ 4 - (R₀ : ℝ) ^ 4)) ^
            (((disk R₀).card * T : ℝ) / 4)) * Mmax +
          Real.exp ((Real.log (4 * (Rcirc + (R₀ : ℝ)) / (R₀ : ℝ)) + 4) *
            ((disk R₀).card * T : ℝ)) * eps)

theorem main : H1 → H2 → H3 →
    OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro h1 h2 h3
  set ω : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)
  rcases h1 with ⟨hω_ge1, hω_le2, E₀, E₁, c, C₁, C₂, hC₁, hC₂, hE₀_diff, hE₁_diff,
    hE₀_bound, hE₁_bound, hE₀_low, hderiv_c, hc10, hc11, hc12, hc_bound⟩
  rcases h3 with ⟨hdisk_card, hhermite⟩
  have hω_pos : 0 < ω := by linarith
  -- Choose L₀ large enough to absorb all constants depending only on C₁, C₂, and Dmax = 3 * 10^14.
  let Dmax : ℕ := 3 * 10 ^ 14
  let Smax : ℕ := 250000 * Dmax
  let Lmax : ℕ := 10000 * Dmax
  let C_absorb : ℝ := Real.log C₁ * (Lmax : ℝ) + Real.log C₂ * ((Lmax + Smax : ℕ) : ℝ) +
    ((Smax : ℝ) ^ 2 + 1) + (Smax : ℝ) * 20 + (10 : ℝ) ^ 30
  refine ⟨max ((10 : ℝ) ^ 50) (1000 * C_absorb), ?_⟩
  intro q ξ hq_irred hd1 hd_max hξ hL_ge
  by_contra hlt
  rw [not_le] at hlt
  set d : ℕ := q.natDegree with hd_def
  set L : ℝ := Real.log (toC q).mahlerMeasure with hL_def
  have hd_pos : 0 < d := by omega
  have hd_ne : d ≠ 0 := by omega
  have hd_r_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  have hd_r_le : (d : ℝ) ≤ 3 * (10 : ℝ) ^ 14 := by exact_mod_cast hd_max
  have hL_ge50 : (10 : ℝ) ^ 50 ≤ L := le_trans (le_max_left _ _) hL_ge
  have hL_geC : 1000 * C_absorb ≤ L := le_trans (le_max_right _ _) hL_ge
  have hL_pos : 0 < L := by linarith only [hL_ge50]
  have hq_ne : q ≠ 0 := fun h0 => hd_ne (by rw [hd_def, h0, natDegree_zero])
  have hM_pos : 0 < (toC q).mahlerMeasure :=
    Polynomial.mahlerMeasure_pos_of_ne_zero ((Polynomial.map_ne_zero_iff Int.cast_injective).mpr hq_ne)
  have hM_eq_exp : (toC q).mahlerMeasure = Real.exp L := (Real.exp_log hM_pos).symm
  have hclose1 : ‖(ω : ℂ) - ξ‖ < 1 / 2 := by
    have hexp_lt : Real.exp (-(8 * (10 : ℝ) ^ 9) * (d : ℝ) ^ 2 * L) < 1 / 2 := by
      have harg : -(8 * (10 : ℝ) ^ 9) * (d : ℝ) ^ 2 * L ≤ -1 := by
        have hd2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith only [hd_r_ge1]
        nlinarith only [hd2, hL_ge50]
      have he1 : Real.exp (-1 : ℝ) < 1 / 2 := by
        rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
        linarith only [exp_one_gt_271]
      exact lt_of_le_of_lt (Real.exp_le_exp.mpr harg) he1
    exact lt_trans hlt hexp_lt
  have hξ_norm : ‖ξ‖ ≤ 3 := by
    have htri : ‖ξ‖ ≤ ‖(ω : ℂ)‖ + ‖(ω : ℂ) - ξ‖ := by
      have := norm_sub_le (ω : ℂ) ((ω : ℂ) - ξ)
      simpa using this
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hω_pos] at htri
    linarith only [htri, hclose1, hω_le2]
  have hξ_ne : ξ ≠ 0 := by
    intro h0
    rw [h0, sub_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hω_pos] at hclose1
    linarith only [hclose1, hω_ge1]
  -- Parameters
  set B : ℕ := Nat.ceil (L / 200) with hB_def
  have hB_ge_nat : 10 ^ 47 ≤ B := by
    have h1 : ((10 ^ 47 : ℕ) : ℝ) ≤ L / 200 := by push_cast; linarith only [hL_ge50]
    exact_mod_cast (h1.trans (Nat.le_ceil (L / 200)))
  have hB_pos : 0 < B := by omega
  have hB_100k : 100000 ≤ B := by omega
  have hB_r_ge : (10 : ℝ) ^ 47 ≤ (B : ℝ) := by exact_mod_cast hB_ge_nat
  have hL_le_200B : L ≤ 200 * (B : ℝ) := by
    have := Nat.le_ceil (L / 200)
    linarith only [this]
  have hB_le_L199 : (B : ℝ) ≤ L / 199 := by
    have h1 : (B : ℝ) < L / 200 + 1 := Nat.ceil_lt_add_one (by linarith only [hL_pos])
    linarith only [h1, hL_ge50]
  have hCabs_le_B : C_absorb ≤ (B : ℝ) := by
    have h1 : L / 200 ≤ (B : ℝ) := Nat.le_ceil (L / 200)
    linarith only [h1, hL_geC]
  set L' : ℕ := 10000 * d with hL'_def
  set S₀ : ℕ := 250000 * d with hS₀_def
  set R₀ : ℕ := Nat.ceil (Real.sqrt (1040 * (d : ℝ) * (B : ℝ))) with hR₀_def
  have hR₀_ge1000 : 1000 ≤ R₀ := by
    have h1 : (1000 : ℝ) ≤ Real.sqrt (1040 * (d : ℝ) * (B : ℝ)) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      nlinarith only [hd_r_ge1, hB_r_ge]
    have h2 : (1000 : ℝ) ≤ (R₀ : ℝ) := h1.trans (Nat.le_ceil _)
    exact_mod_cast h2
  have hR₀_sq_lo : 1040 * (d : ℝ) * (B : ℝ) ≤ (R₀ : ℝ) ^ 2 := by
    have h1 : Real.sqrt (1040 * (d : ℝ) * (B : ℝ)) ≤ (R₀ : ℝ) := Nat.le_ceil _
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have hR₀_sq_hi : (R₀ : ℝ) ^ 2 ≤ 1041 * (d : ℝ) * (B : ℝ) := by
    have h1 : (R₀ : ℝ) < Real.sqrt (1040 * (d : ℝ) * (B : ℝ)) + 1 :=
      Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
    have hsq0 : (10 : ℝ) ^ 20 ≤ Real.sqrt (1040 * (d : ℝ) * (B : ℝ)) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      nlinarith only [hd_r_ge1, hB_r_ge]
    have hsq1 : (Real.sqrt (1040 * (d : ℝ) * (B : ℝ))) ^ 2 = 1040 * (d : ℝ) * (B : ℝ) :=
      Real.sq_sqrt (by positivity)
    have hR0_nn : (0 : ℝ) ≤ (R₀ : ℝ) := Nat.cast_nonneg _
    nlinarith only [h1, hsq0, hsq1, hR0_nn, hd_r_ge1, hB_r_ge]
  set N₀ : ℕ := (diskFinset R₀).card with hN₀_def
  have hN₀_lo_r : 3224 * (d : ℝ) * (B : ℝ) ≤ (N₀ : ℝ) := by
    have hcard : (31 / 10 : ℝ) * (R₀ : ℝ) ^ 2 ≤ (N₀ : ℝ) := (hdisk_card R₀ hR₀_ge1000).1
    nlinarith only [hcard, hR₀_sq_lo]
  have hN₀_hi_r : (N₀ : ℝ) ≤ 3332 * (d : ℝ) * (B : ℝ) := by
    have hcard : (N₀ : ℝ) ≤ (32 / 10 : ℝ) * (R₀ : ℝ) ^ 2 := (hdisk_card R₀ hR₀_ge1000).2
    nlinarith only [hcard, hR₀_sq_hi]
  have hN₀_pos : 1 ≤ N₀ := by
    have : (1 : ℝ) ≤ (N₀ : ℝ) := by nlinarith only [hN₀_lo_r, hd_r_ge1, hB_r_ge]
    exact_mod_cast this
  set K : ℕ := 100 * N₀ with hK_def
  have hK_pos : 1 ≤ K := by omega
  have hL'_pos : 1 ≤ L' := by omega
  have hS₀_pos : 1 ≤ S₀ := by omega
  have hL'_le_Lmax : L' ≤ Lmax := Nat.mul_le_mul_left 10000 hd_max
  have hS₀_le_Smax : S₀ ≤ Smax := Nat.mul_le_mul_left 250000 hd_max
  set D_B : ℕ := Nat.lcmUpto B with hDB_def
  have hDB_pos : 0 < D_B := Nat.lcmUpto_pos B
  have hDB_le_exp : (D_B : ℝ) ≤ Real.exp (2 * (B : ℝ)) := by
    have h1 := log_lcmUpto_le_two_mul hB_100k
    rw [← Real.exp_log (by exact_mod_cast hDB_pos : (0 : ℝ) < (D_B : ℝ))]
    exact Real.exp_le_exp.mpr h1
  -- Obtain Gaussian-integer Feldman basis P : Fin K -> Polynomial ℂ from H2
  obtain ⟨P, hP_lin, hP_deg, hP_int, hP_bound⟩ := h2 B K hB_100k hK_pos
  -- Extract explicit integer real/imaginary parts uP, vP as abstract variables
  have huv_ex : ∃ (uP vP : Fin K → ℤ → ℤ → ℕ → ℤ),
      ∀ (k : Fin K) (a b : ℤ) (s : ℕ),
        ((D_B : ℕ) : ℂ) ^ s * Polynomial.aeval ((a : ℂ) + (b : ℂ) * Complex.I)
            (Polynomial.derivative^[s] (P k)) =
          (uP k a b s : ℂ) + (vP k a b s : ℂ) * Complex.I := by
    classical
    exact ⟨fun k a b s => (hP_int k a b s).choose,
      fun k a b s => (hP_int k a b s).choose_spec.choose,
      fun k a b s => (hP_int k a b s).choose_spec.choose_spec⟩
  obtain ⟨uP, vP, huvP_spec⟩ := huv_ex
  exact main_body_aux hd_def hL'_def hS₀_def hN₀_def hK_def rfl
    hω_pos hω_le2 hq_irred hq_ne hd1 hd_pos hd_ne hd_r_ge1 hd_r_le
    hξ hξ_norm hξ_ne hM_eq_exp hlt hB_pos hB_r_ge hL_le_200B hB_le_L199 hCabs_le_B
    hS₀_pos hL'_le_Lmax hS₀_le_Smax hR₀_ge1000 hR₀_sq_hi hN₀_lo_r hN₀_hi_r hN₀_pos
    hC₁ hC₂ hE₀_diff hE₁_diff hE₀_bound hE₁_bound hE₀_low hderiv_c hc10 hc11 hc12 hc_bound
    hdisk_card hhermite hDB_pos hDB_le_exp hP_lin hP_deg hP_bound huvP_spec

end OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
