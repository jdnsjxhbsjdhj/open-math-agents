import OMAReductions.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1
import Mathlib

-- Reduction Constant7b.c7b_upper_bound.R1.H1.R1.H2.R1.H2.R1.H4.R1.H2.R1
-- Credit: @bigdegenenergy
-- Reduces the bounded-degree univariate transcendence measure for the lemniscatic period ratio
-- pi / omega = 4 * eta (2 <= D <= 3 * 10^14) to three modular components via Chudnovsky's
-- elliptic-zeta-sigma auxiliary function in the local uniformizer tau(z) = (1/4) wp'(2*omega*z + omega):
-- (H1) Complex-coefficient lemniscatic elliptic-zeta-sigma analytic and tau-local-parameter package,
-- (H2) Prime-power LCM denominator bound D(K, S) <= exp((log K + 12) * S), and
-- (H3) Gauss circle count for R >= 10 and 4-fold symmetric 2D disk Hermite extrapolation.

namespace OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1

open Real Complex Polynomial Finset BigOperators Metric Filter Topology

/-- Pillar H1: Complex-coefficient lemniscatic elliptic-zeta-sigma analytic and
tau-local-parameter package. -/
def H1 : Prop :=
  let ω : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)
  let ps : (ℕ → ℚ) → ℕ → ℕ → ℚ := fun a l =>
    Nat.rec (fun s => if s = 0 then 1 else 0)
      (fun _ prev s => ∑ r ∈ Finset.range (s + 1), prev r * a (s - r)) l
  let uS (w : ℕ → ℤ) (s : ℕ) : ℚ := if s = 0 then 1 else if s % 2 = 0 then 2 * (w (s / 2) : ℚ) else 0
  let gS (b : ℕ → ℤ) (s : ℕ) : ℚ := if s % 2 = 1 then (b (s / 2) : ℚ) / (s : ℚ) else 0
  let tT (w b : ℕ → ℤ) (a b₀ : ℤ) (k l s : ℕ) : ℂ :=
    ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) *
      (((1 + 2 * (a : ℂ) - 2 * (b₀ : ℂ) * Complex.I) / 4) * ((Real.pi / ω : ℝ) : ℂ)) ^ (k - j) *
        ∑ r ∈ Finset.range (s + 1), Rat.cast (ps (gS b) j r) * Rat.cast (ps (uS w) l (s - r))
  1 ≤ ω ∧ ω ≤ 2 ∧
  ∃ (E₀ E₁ E₂ : ℂ → ℂ) (w b : ℕ → ℤ),
    Differentiable ℂ E₀ ∧ Differentiable ℂ E₁ ∧ Differentiable ℂ E₂ ∧
    (∀ z : ℂ, ‖E₀ z‖ ≤ (10 : ℝ) ^ 6 * Real.exp (Real.pi * ‖z‖ ^ 2)) ∧
    (∀ z : ℂ, ‖E₁ z‖ ≤ (10 : ℝ) ^ 6 * Real.exp (Real.pi * ‖z‖ ^ 2)) ∧
    (∀ z : ℂ, ‖E₂ z‖ ≤ (10 : ℝ) ^ 6 * (1 + ‖z‖) * Real.exp (Real.pi * ‖z‖ ^ 2)) ∧
    w 1 = 1 ∧ (∀ m, 1 ≤ m → |(w m : ℝ)| ≤ (12 : ℝ) ^ m) ∧ (∀ n, |(b n : ℝ)| ≤ (12 : ℝ) ^ n) ∧
    ∀ (K L S : ℕ) (c : Fin K × Fin L → ℂ) (a b₀ : ℤ) (e : ℝ),
      let G (z : ℂ) := ∑ k : Fin K, ∑ l : Fin L,
        c (k, l) * E₀ z ^ (K - k.1 + (L - l.1)) * E₂ z ^ k.1 * E₁ z ^ l.1
      1 ≤ K → 1 ≤ L → 1 ≤ S → 0 ≤ e →
      ((∀ s < S, ‖∑ k, ∑ l, c (k, l) * tT w b a b₀ k.1 l.1 s‖ ≤ e) →
        ∀ s < S, ‖iteratedDeriv s G ((a : ℂ) + (b₀ : ℂ) * Complex.I)‖ / (s.factorial : ℝ) ≤
          e * ((10 : ℝ) ^ 6 * Real.exp (Real.pi * (‖(a : ℂ) + (b₀ : ℂ) * Complex.I‖ + 1) ^ 2)) ^ (K + L) * (100 : ℝ) ^ S) ∧
      ((∀ z : ℂ, ‖z - ((a : ℂ) + (b₀ : ℂ) * Complex.I)‖ ≤ 1 / 4 → ‖G z‖ ≤ e) →
        ∀ s < S, ‖∑ k, ∑ l, c (k, l) * tT w b a b₀ k.1 l.1 s‖ ≤ e * (100 : ℝ) ^ (K + L + S))

/-- Pillar H2: Prime-power LCM denominator bound for products of at most K positive
integers with sum at most S. -/
def H2 : Prop :=
  ∀ (K S : ℕ), 10 ≤ K → 10 * K ≤ S →
    ∃ D : ℕ, 1 ≤ D ∧
      (∀ (k : ℕ) (m : Fin k → ℕ),
        k ≤ K →
        (∀ j, 1 ≤ m j) →
        (∑ j, m j) ≤ S →
        (∏ j, m j) ∣ D) ∧
      (D : ℝ) ≤ Real.exp ((Real.log (K : ℝ) + 12) * (S : ℝ))

/-- Pillar H3: Gauss circle count for R >= 10 and 4-fold symmetric 2D disk Hermite
extrapolation with 1/s!-normalized derivatives. -/
def H3 : Prop :=
  let disk : ℕ → Finset (ℤ × ℤ) := fun R =>
    (Finset.Icc (-(R : ℤ)) (R : ℤ) ×ˢ Finset.Icc (-(R : ℤ)) (R : ℤ)).filter
      (fun p => p.1 ^ 2 + p.2 ^ 2 ≤ (R : ℤ) ^ 2)
  (∀ R : ℕ, 10 ≤ R →
    (27 / 10 : ℝ) * (R : ℝ) ^ 2 ≤ ((disk R).card : ℝ) ∧
    ((disk R).card : ℝ) ≤ (36 / 10 : ℝ) * (R : ℝ) ^ 2) ∧
  (∀ (R₀ T : ℕ) (lam Rcirc eps Mmax : ℝ) (G : ℂ → ℂ),
    10 ≤ R₀ →
    1 ≤ T →
    1 < lam → lam ≤ 2 →
    2 * (lam * (R₀ : ℝ) + 1) ≤ Rcirc →
    0 ≤ eps → 0 ≤ Mmax →
    Differentiable ℂ G →
    (∀ p ∈ disk R₀, ∀ s < T,
      ‖iteratedDeriv s G ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)‖ / (s.factorial : ℝ) ≤ eps) →
    (∀ w : ℂ, ‖w‖ ≤ Rcirc → ‖G w‖ ≤ Mmax) →
    ∀ z : ℂ, ‖z‖ ≤ lam * (R₀ : ℝ) + 1 →
      ‖G z‖ ≤
        ((((lam * (R₀ : ℝ) + 1) ^ 4 + (R₀ : ℝ) ^ 4) / (Rcirc ^ 4 - (R₀ : ℝ) ^ 4)) ^
            (((disk R₀).card * T : ℝ) / 4)) * Mmax +
          Real.exp ((Real.log (4 * (Rcirc + (R₀ : ℝ)) / (R₀ : ℝ)) + 4) *
            ((disk R₀).card * T : ℝ)) * eps)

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

section PolyReduction

private lemma toC_ne_zero {p : Polynomial ℤ} (hp : p ≠ 0) : toC p ≠ 0 := by
  intro h
  apply hp
  exact (Polynomial.map_eq_zero_iff Int.cast_injective).mp h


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
      Multiset.prod_nonneg fun x hx => by rcases Multiset.mem_map.mp hx with ⟨b, hb, rfl⟩; exact hf b (Multiset.mem_cons_of_mem hb)
    exact mul_le_mul (hfg a (Multiset.mem_cons_self a t))
      (ih (fun b hb => hf b (Multiset.mem_cons_of_mem hb))
          (fun b hb => hfg b (Multiset.mem_cons_of_mem hb)))
      hft hga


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
    prod_map_nonneg t _ fun a => le_trans zero_le_one (le_max_left _ _)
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
    (hroot : ∃ L₀ : ℝ, ∀ (q : Polynomial ℤ) (ξ : ℂ) (M : ℝ),
      Irreducible q →
      1 ≤ q.natDegree →
      q.natDegree ≤ Dmax →
      Polynomial.aeval ξ q = 0 →
      L₀ ≤ M →
      Real.log (q.map (Int.castRingHom ℂ)).mahlerMeasure ≤ M →
      Real.exp (-(8 * (10 : ℝ) ^ 9) * (q.natDegree : ℝ) ^ 2 * M) ≤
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
  have hne_eval : ∀ (P : Polynomial ℤ), P ≠ 0 → P.natDegree ≤ Dmax → Polynomial.aeval θ P ≠ 0 := by
    intro P
    induction P using WfDvdMonoid.induction_on_irreducible with
    | zero => exact fun h => absurd rfl h
    | unit u hu =>
      intro _ _
      obtain ⟨r, hr, rfl⟩ := Polynomial.isUnit_iff.mp hu
      have hr0 : r ≠ 0 := hr.ne_zero
      rw [Polynomial.aeval_C, eq_intCast]
      exact Int.cast_ne_zero.mpr hr0
    | mul a q ha hq_irred ih =>
      intro _ hdeg
      have hq_ne : q ≠ 0 := hq_irred.ne_zero
      have hdeg_eq : (q * a).natDegree = q.natDegree + a.natDegree :=
        Polynomial.natDegree_mul hq_ne ha
      have hq_deg_le : q.natDegree ≤ Dmax := by omega
      have ha_deg_le : a.natDegree ≤ Dmax := by omega
      have hq_ev_ne : Polynomial.aeval θ q ≠ 0 := by
        by_cases hd0 : q.natDegree = 0
        · have hqC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
          have hc0 : q.coeff 0 ≠ 0 := fun h0 => hq_ne (by rw [hqC, h0, map_zero])
          rw [hqC, Polynomial.aeval_C, eq_intCast]
          exact Int.cast_ne_zero.mpr hc0
        · intro h0
          have h0c : Polynomial.aeval (θ : ℂ) q = 0 := by
            have hnorm := norm_aeval_ofReal θ q
            rw [h0, abs_zero] at hnorm
            exact norm_eq_zero.mp hnorm
          have hlb := hroot q (θ : ℂ) (max L₀ (Real.log (toC q).mahlerMeasure))
            hq_irred (Nat.pos_of_ne_zero hd0) hq_deg_le h0c (le_max_left _ _) (le_max_right _ _)
          rw [sub_self, norm_zero] at hlb
          linarith [Real.exp_pos (-(8 * (10 : ℝ) ^ 9) * (q.natDegree : ℝ) ^ 2 *
            max L₀ (Real.log (toC q).mahlerMeasure))]
      rw [map_mul]
      exact mul_ne_zero hq_ev_ne (ih ha ha_deg_le)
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
      exact abs_pos.mpr (hne_eval q hqm.1 hqm.2.1)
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
            have happrox := hroot q ξ (Real.log μ) hq_irred hd1 hd_le_Dmax hξ (le_trans hL₁_ge_L₀ hsmall) le_rfl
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


end PolyReduction

section TauHelpers

/-- Formal power series of `u(tau) = 1 + 2 * sum_{m>=1} w_m * tau^(2*m)`. -/
private def uSeries (w : ℕ → ℤ) (s : ℕ) : ℚ :=
  if s = 0 then 1
  else if s % 2 = 0 then 2 * (w (s / 2) : ℚ)
  else 0

/-- Formal power series of `g(tau) = sum_{n>=0} (b_n / (2*n+1)) * tau^(2*n+1)`. -/
private def gSeries (b : ℕ → ℤ) (s : ℕ) : ℚ :=
  if s % 2 = 1 then (b (s / 2) : ℚ) / (s : ℚ)
  else 0

/-- Formal `l`-th power of a power series `a : ℕ → ℚ`. -/
private def powSeries (a : ℕ → ℚ) (l : ℕ) : ℕ → ℚ :=
  Nat.rec (fun s => if s = 0 then 1 else 0)
    (fun _ prev s => ∑ r ∈ Finset.range (s + 1), prev r * a (s - r)) l

private lemma powSeries_zero (a : ℕ → ℚ) (s : ℕ) :
    powSeries a 0 s = if s = 0 then 1 else 0 := rfl

private lemma powSeries_succ (a : ℕ → ℚ) (l s : ℕ) :
    powSeries a (l + 1) s = ∑ r ∈ Finset.range (s + 1), powSeries a l r * a (s - r) := rfl

/-- Exact coefficient of `tau^s` in `(X + g(tau))^k * u(tau)^l`. -/
private noncomputable def tauTaylor (w b : ℕ → ℤ) (X : ℂ) (k l s : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (k + 1),
    (k.choose j : ℂ) * X ^ (k - j) *
      ∑ r ∈ Finset.range (s + 1),
        Rat.cast (powSeries (gSeries b) j r) * Rat.cast (powSeries (uSeries w) l (s - r))

private noncomputable def diskFinset (R : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(R : ℤ)) (R : ℤ) ×ˢ Finset.Icc (-(R : ℤ)) (R : ℤ)).filter
    (fun p => p.1 ^ 2 + p.2 ^ 2 ≤ (R : ℤ) ^ 2)

private def gaussPt (p : ℤ × ℤ) : ℂ :=
  (p.1 : ℂ) + (p.2 : ℂ) * Complex.I

private noncomputable def zetaShift (p : ℤ × ℤ) (θ : ℂ) : ℂ :=
  ((1 + 2 * (p.1 : ℂ) - 2 * (p.2 : ℂ) * Complex.I) / 4) * θ

private lemma norm_gaussPt_sq (p : ℤ × ℤ) :
    ‖gaussPt p‖ ^ 2 = (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
  rw [gaussPt, Complex.sq_norm, Complex.normSq_apply]
  simp [sq]

private lemma norm_gaussPt_le_of_mem {R : ℕ} {p : ℤ × ℤ} (hp : p ∈ diskFinset R) :
    ‖gaussPt p‖ ≤ (R : ℝ) := by
  have hle : p.1 ^ 2 + p.2 ^ 2 ≤ (R : ℤ) ^ 2 := (Finset.mem_filter.mp hp).2
  have hle_r : (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ (R : ℝ) ^ 2 := by exact_mod_cast hle
  rw [← norm_gaussPt_sq] at hle_r
  nlinarith [norm_nonneg (gaussPt p), Nat.cast_nonneg (α := ℝ) R]

private lemma norm_zetaShift_le (p : ℤ × ℤ) (θ : ℂ) :
    ‖zetaShift p θ‖ ≤ (1 + 2 * ‖gaussPt p‖) / 4 * ‖θ‖ := by
  unfold zetaShift
  rw [norm_mul, norm_div, Complex.norm_ofNat]
  have h1 : ‖1 + 2 * (p.1 : ℂ) - 2 * (p.2 : ℂ) * Complex.I‖ ≤ 1 + 2 * ‖gaussPt p‖ := by
    have heq : 1 + 2 * (p.1 : ℂ) - 2 * (p.2 : ℂ) * Complex.I =
        1 + 2 * ((p.1 : ℂ) - (p.2 : ℂ) * Complex.I) := by ring
    rw [heq]
    have htri := norm_add_le (1 : ℂ) (2 * ((p.1 : ℂ) - (p.2 : ℂ) * Complex.I))
    have hconj : ‖(p.1 : ℂ) - (p.2 : ℂ) * Complex.I‖ = ‖gaussPt p‖ := by
      have hc : starRingEnd ℂ (gaussPt p) = (p.1 : ℂ) - (p.2 : ℂ) * Complex.I := by
        simp [gaussPt, sub_eq_add_neg]
      rw [← hc, Complex.norm_conj]
    rw [norm_one, norm_mul, Complex.norm_ofNat, hconj] at htri
    exact htri
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 (by norm_num)) (norm_nonneg θ)

private lemma zetaShift_sub (p : ℤ × ℤ) (θ₁ θ₂ : ℂ) :
    zetaShift p θ₁ - zetaShift p θ₂ = zetaShift p (θ₁ - θ₂) := by
  unfold zetaShift; ring

private lemma zetaShift_injective {θ : ℂ} (hθ : θ ≠ 0) :
    Function.Injective (fun p : ℤ × ℤ => zetaShift p θ) := by
  intro p q hpq
  unfold zetaShift at hpq
  have h1 : (1 + 2 * (p.1 : ℂ) - 2 * (p.2 : ℂ) * Complex.I) / 4 =
      (1 + 2 * (q.1 : ℂ) - 2 * (q.2 : ℂ) * Complex.I) / 4 :=
    mul_right_cancel₀ hθ hpq
  have h2 : 1 + 2 * (p.1 : ℂ) - 2 * (p.2 : ℂ) * Complex.I =
      1 + 2 * (q.1 : ℂ) - 2 * (q.2 : ℂ) * Complex.I := by
    have := congrArg (fun z : ℂ => z * 4) h1
    simpa using this
  have hre := congrArg Complex.re h2
  have him := congrArg Complex.im h2
  simp at hre him
  exact Prod.ext hre him

private lemma exp_one_gt_271 : (271 / 100 : ℝ) < Real.exp 1 := by
  have := Real.exp_one_gt_d9
  linarith

private lemma exp_one_lt_272 : Real.exp 1 < (272 / 100 : ℝ) := by
  have := Real.exp_one_lt_d9
  linarith

private lemma pow_sub_norm_le {x y : ℂ} {R : ℝ} (hR : 1 ≤ R) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ∀ k : ℕ, ‖x ^ k - y ^ k‖ ≤ (k : ℝ) * R ^ k * ‖x - y‖
  | 0 => by simp
  | k + 1 => by
    have ih := pow_sub_norm_le hR hx hy k
    have hR0 : 0 ≤ R := by linarith
    have hRk : R ^ k ≤ R ^ (k + 1) := by rw [pow_succ]; nlinarith [pow_nonneg hR0 k]
    have hsplit : x ^ (k + 1) - y ^ (k + 1) = (x - y) * x ^ k + y * (x ^ k - y ^ k) := by ring
    rw [hsplit]
    have htri := norm_add_le ((x - y) * x ^ k) (y * (x ^ k - y ^ k))
    have h1 : ‖(x - y) * x ^ k‖ ≤ R ^ (k + 1) * ‖x - y‖ := by
      rw [norm_mul, norm_pow]
      have hxk : ‖x‖ ^ k ≤ R ^ (k + 1) := (pow_le_pow_left₀ (norm_nonneg x) hx k).trans hRk
      calc ‖x - y‖ * ‖x‖ ^ k ≤ ‖x - y‖ * R ^ (k + 1) :=
            mul_le_mul_of_nonneg_left hxk (norm_nonneg _)
        _ = R ^ (k + 1) * ‖x - y‖ := mul_comm _ _
    have h2 : ‖y * (x ^ k - y ^ k)‖ ≤ (k : ℝ) * R ^ (k + 1) * ‖x - y‖ := by
      rw [norm_mul]
      calc ‖y‖ * ‖x ^ k - y ^ k‖ ≤ R * ((k : ℝ) * R ^ k * ‖x - y‖) :=
            mul_le_mul hy ih (norm_nonneg _) hR0
        _ = (k : ℝ) * R ^ (k + 1) * ‖x - y‖ := by rw [pow_succ]; ring
    have hcast : ((k + 1 : ℕ) : ℝ) * R ^ (k + 1) * ‖x - y‖ =
        R ^ (k + 1) * ‖x - y‖ + (k : ℝ) * R ^ (k + 1) * ‖x - y‖ := by push_cast; ring
    linarith

/-! card_card_card_ Section 1: Power-series integrality, l1 bounds, and Lipschitz estimates -/

private lemma uSeries_int (w : ℕ → ℤ) (s : ℕ) : ∃ z : ℤ, uSeries w s = (z : ℚ) := by
  unfold uSeries
  split_ifs
  · exact ⟨1, by simp⟩
  · exact ⟨2 * w (s / 2), by push_cast; ring⟩
  · exact ⟨0, by simp⟩

private lemma powSeries_uSeries_int (w : ℕ → ℤ) (l s : ℕ) :
    ∃ z : ℤ, powSeries (uSeries w) l s = (z : ℚ) := by
  induction l generalizing s with
  | zero =>
    rw [powSeries_zero]
    split_ifs
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  | succ l ih =>
    rw [powSeries_succ]
    have hterm : ∀ r ∈ Finset.range (s + 1),
        ∃ z : ℤ, powSeries (uSeries w) l r * uSeries w (s - r) = (z : ℚ) := by
      intro r _
      obtain ⟨z1, hz1⟩ := ih r
      obtain ⟨z2, hz2⟩ := uSeries_int w (s - r)
      exact ⟨z1 * z2, by rw [hz1, hz2]; push_cast; ring⟩
    classical
    choose f hf using hterm
    refine ⟨∑ r ∈ Finset.range (s + 1), if hr : r ∈ Finset.range (s + 1) then f r hr else 0, ?_⟩
    push_cast
    refine Finset.sum_congr rfl fun r hr => ?_
    simp [hr, hf r hr]

private lemma gSeries_zero (b : ℕ → ℤ) : gSeries b 0 = 0 := by
  unfold gSeries; simp

private lemma powSeries_gSeries_eq_zero_of_lt (b : ℕ → ℤ) :
    ∀ (j r : ℕ), r < j → powSeries (gSeries b) j r = 0
  | 0, _, h => by omega
  | j + 1, r, h => by
    rw [powSeries_succ]
    refine Finset.sum_eq_zero fun t ht => ?_
    have ht_le : t ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    by_cases htj : t < j
    · rw [powSeries_gSeries_eq_zero_of_lt b j t htj, zero_mul]
    · have hrt : r - t = 0 := by omega
      rw [hrt, gSeries_zero, mul_zero]

private lemma exists_pos_tuple_sum {j t : ℕ} (hj : 1 ≤ j) (hjt : j ≤ t) :
    ∃ m : Fin j → ℕ, (∀ i, 1 ≤ m i) ∧ (∑ i, m i) = t := by
  refine ⟨fun i => if i.1 = 0 then t - j + 1 else 1, ?_, ?_⟩
  · intro i; dsimp only; split_ifs <;> omega
  · have h0 : (⟨0, hj⟩ : Fin j) ∈ Finset.univ := Finset.mem_univ _
    rw [← Finset.add_sum_erase _ _ h0]
    simp only [↓reduceIte]
    have hrest : ∑ x ∈ Finset.univ.erase (⟨0, hj⟩ : Fin j),
        (if x.1 = 0 then t - j + 1 else 1) = j - 1 := by
      have hcongr : ∑ x ∈ Finset.univ.erase (⟨0, hj⟩ : Fin j),
          (if x.1 = 0 then t - j + 1 else 1) =
          ∑ _x ∈ Finset.univ.erase (⟨0, hj⟩ : Fin j), (1 : ℕ) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hne : x ≠ (⟨0, hj⟩ : Fin j) := Finset.ne_of_mem_erase hx
        have hne0 : x.1 ≠ 0 := fun h => hne (Fin.ext h)
        simp [hne0]
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem h0, Finset.card_univ, Fintype.card_fin]
      simp
    rw [hrest]
    omega

private lemma powSeries_gSeries_int_mul_gen (b : ℕ → ℤ) :
    ∀ (j r D : ℕ),
      (∀ (m : Fin j → ℕ), (∀ i, 1 ≤ m i) → (∑ i, m i) = r → (∏ i, m i) ∣ D) →
      ∃ z : ℤ, (D : ℚ) * powSeries (gSeries b) j r = (z : ℚ)
  | 0, r, D, _ => by
    rw [powSeries_zero]
    split_ifs
    · exact ⟨(D : ℤ), by simp⟩
    · exact ⟨0, by simp⟩
  | j + 1, r, D, hdiv => by
    rw [powSeries_succ, Finset.mul_sum]
    have hterm : ∀ t ∈ Finset.range (r + 1),
        ∃ z : ℤ, (D : ℚ) * (powSeries (gSeries b) j t * gSeries b (r - t)) = (z : ℚ) := by
      intro t ht
      have ht_le : t ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      by_cases hodd : (r - t) % 2 = 1
      · by_cases htj : t < j
        · rw [powSeries_gSeries_eq_zero_of_lt b j t htj, zero_mul, mul_zero]
          exact ⟨0, by simp⟩
        · push_neg at htj
          have hrt_pos : 0 < r - t := by omega
          by_cases hj0 : j = 0
          · subst hj0
            by_cases ht0 : t = 0
            · subst ht0
              have hr_dvd : r ∣ D := by
                have h1 := hdiv (fun _ => r) (fun _ => by omega) (by simp)
                simpa using h1
              rcases hr_dvd with ⟨D', hD'⟩
              refine ⟨(D' : ℤ) * b (r / 2), ?_⟩
              rw [Nat.sub_zero] at hodd
              rw [powSeries_zero]
              unfold gSeries
              simp only [↓reduceIte, one_mul, Nat.sub_zero, hodd]
              rw [hD']
              push_cast
              have hr_ne : (r : ℚ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
              field_simp [hr_ne]
            · exact ⟨0, by rw [powSeries_zero]; simp [ht0]⟩
          · have hj1 : 1 ≤ j := by omega
            obtain ⟨m₀, hm₀1, hm₀sum⟩ := exists_pos_tuple_sum hj1 htj
            have hrt_dvd_D : (r - t) ∣ D := by
              let m' : Fin (j + 1) → ℕ := Fin.snoc m₀ (r - t)
              have hm'1 : ∀ i, 1 ≤ m' i := by
                intro i
                refine Fin.lastCases ?_ ?_ i
                · simpa [m'] using (by omega : 1 ≤ r - t)
                · intro i0; simpa [m'] using hm₀1 i0
              have hm'sum : (∑ i, m' i) = r := by
                rw [Fin.sum_univ_castSucc]
                simp only [m', Fin.snoc_castSucc, Fin.snoc_last]
                omega
              have hm'prod : (∏ i, m' i) = (∏ i, m₀ i) * (r - t) := by
                rw [Fin.prod_univ_castSucc]
                simp only [m', Fin.snoc_castSucc, Fin.snoc_last]
              have hdvd := hdiv m' hm'1 hm'sum
              rw [hm'prod] at hdvd
              exact dvd_of_mul_left_dvd hdvd
            rcases hrt_dvd_D with ⟨D', hD'⟩
            have hdiv' : ∀ (m : Fin j → ℕ), (∀ i, 1 ≤ m i) → (∑ i, m i) = t → (∏ i, m i) ∣ D' := by
              intro m hm1 hmsum
              let m' : Fin (j + 1) → ℕ := Fin.snoc m (r - t)
              have hm'1 : ∀ i, 1 ≤ m' i := by
                intro i
                refine Fin.lastCases ?_ ?_ i
                · simpa [m'] using (by omega : 1 ≤ r - t)
                · intro i0; simpa [m'] using hm1 i0
              have hm'sum : (∑ i, m' i) = r := by
                rw [Fin.sum_univ_castSucc]
                simp only [m', Fin.snoc_castSucc, Fin.snoc_last]
                omega
              have hm'prod : (∏ i, m' i) = (∏ i, m i) * (r - t) := by
                rw [Fin.prod_univ_castSucc]
                simp only [m', Fin.snoc_castSucc, Fin.snoc_last]
              have hdvd := hdiv m' hm'1 hm'sum
              rw [hm'prod, hD', mul_comm (r - t) D'] at hdvd
              exact (Nat.mul_dvd_mul_iff_right hrt_pos).mp hdvd
            obtain ⟨z1, hz1⟩ := powSeries_gSeries_int_mul_gen b j t D' hdiv'
            refine ⟨z1 * b ((r - t) / 2), ?_⟩
            unfold gSeries
            simp only [hodd, ↓reduceIte]
            rw [hD']
            push_cast
            have hrt_ne : ((r - t : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hrt_pos.ne'
            calc ((r - t : ℕ) : ℚ) * (D' : ℚ) *
                    (powSeries (gSeries b) j t * ((b ((r - t) / 2) : ℚ) / ((r - t : ℕ) : ℚ)))
                = ((D' : ℚ) * powSeries (gSeries b) j t) * (b ((r - t) / 2) : ℚ) := by
                    field_simp [hrt_ne]
              _ = (z1 : ℚ) * (b ((r - t) / 2) : ℚ) := by rw [hz1]
      · have hg0 : gSeries b (r - t) = 0 := by unfold gSeries; simp [hodd]
        exact ⟨0, by simp [hg0]⟩
    classical
    choose f hf using hterm
    refine ⟨∑ t ∈ Finset.range (r + 1), if ht : t ∈ Finset.range (r + 1) then f t ht else 0, ?_⟩
    push_cast
    refine Finset.sum_congr rfl fun t ht => ?_
    simp [ht, hf t ht]

private lemma powSeries_gSeries_int_mul {b : ℕ → ℤ} {K S D : ℕ}
    (hD_dvd : ∀ (k : ℕ) (m : Fin k → ℕ), k ≤ K → (∀ j, 1 ≤ m j) → (∑ j, m j) ≤ S → (∏ j, m j) ∣ D)
    {j r : ℕ} (hj : j ≤ K) (hr : r ≤ S) :
    ∃ z : ℤ, (D : ℚ) * powSeries (gSeries b) j r = (z : ℚ) :=
  powSeries_gSeries_int_mul_gen b j r D (fun m hm1 hmsum => hD_dvd j m hj hm1 (hmsum ▸ hr))

private lemma geom_sum_le_inv_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, r ^ k ≤ 1 / (1 - r) := by
  rw [geom_sum_eq hr1.ne]
  have h1 : 0 < 1 - r := by linarith
  have heq : (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) := by
    field_simp [h1.ne', (show r - 1 ≠ 0 by linarith)]
    ring
  rw [heq]
  apply div_le_div_of_nonneg_right _ h1.le
  linarith [pow_nonneg hr0 N]

private lemma uSeries_l1_bound {w : ℕ → ℤ} (hw : ∀ m : ℕ, 1 ≤ m → |(w m : ℝ)| ≤ (12 : ℝ) ^ m)
    (N : ℕ) :
    ∑ s ∈ Finset.range N, |(uSeries w s : ℝ)| * (1 / 8 : ℝ) ^ s ≤ 3 / 2 := by
  have hsplit : ∑ s ∈ Finset.range N, |(uSeries w s : ℝ)| * (1 / 8 : ℝ) ^ s ≤
      (1 : ℝ) + ∑ s ∈ (Finset.range N).filter (fun s => s ≠ 0 ∧ s % 2 = 0),
        2 * (12 / 64 : ℝ) ^ (s / 2) := by
    have hsub : ∑ s ∈ Finset.range N, |(uSeries w s : ℝ)| * (1 / 8 : ℝ) ^ s =
        ∑ s ∈ (Finset.range N).filter (fun s => s = 0), |(uSeries w s : ℝ)| * (1 / 8 : ℝ) ^ s +
        ∑ s ∈ (Finset.range N).filter (fun s => s ≠ 0 ∧ s % 2 = 0),
          |(uSeries w s : ℝ)| * (1 / 8 : ℝ) ^ s := by
      rw [← Finset.sum_union]
      · refine (Finset.sum_subset (by intro s hs; simp only [Finset.mem_union, Finset.mem_filter] at hs; rcases hs with h | h <;> exact h.1) ?_).symm
        intro s hs hnot
        simp only [Finset.mem_union, Finset.mem_filter, not_or, not_and] at hnot
        have hs0 : s ≠ 0 := fun h => hnot.1 hs h
        have hse : s % 2 ≠ 0 := fun h => hnot.2 hs hs0 h
        unfold uSeries
        simp [hs0, hse]
      · rw [Finset.disjoint_left]
        intro s h1 h2
        simp only [Finset.mem_filter] at h1 h2
        exact h2.2.1 h1.2
    rw [hsub]
    apply add_le_add
    · by_cases h0 : 0 ∈ Finset.range N
      · have hfilt : (Finset.range N).filter (fun s => s = 0) = {0} := by
          ext s; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ h0, h⟩⟩
        rw [hfilt, Finset.sum_singleton]
        unfold uSeries; simp
      · have hfilt : (Finset.range N).filter (fun s => s = 0) = ∅ := by
          ext s; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hs h; subst h; exact h0 hs
        rw [hfilt, Finset.sum_empty]; norm_num
    · refine Finset.sum_le_sum fun s hs => ?_
      simp only [Finset.mem_filter] at hs
      have hs0 : s ≠ 0 := hs.2.1
      have hse : s % 2 = 0 := hs.2.2
      unfold uSeries
      simp only [hs0, ↓reduceIte, hse]
      push_cast
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hm1 : 1 ≤ s / 2 := by omega
      have hwm := hw (s / 2) hm1
      have hs_eq : s = 2 * (s / 2) := by omega
      calc 2 * |(w (s / 2) : ℝ)| * (1 / 8 : ℝ) ^ s
          ≤ 2 * (12 : ℝ) ^ (s / 2) * (1 / 8 : ℝ) ^ (2 * (s / 2)) := by
            rw [← hs_eq]; gcongr
        _ = 2 * (12 / 64 : ℝ) ^ (s / 2) := by
            rw [pow_mul, show ((1 / 8 : ℝ) ^ 2) = (1 / 64 : ℝ) by norm_num, mul_assoc, ← mul_pow]
            ring_nf
  have himg : ∑ s ∈ (Finset.range N).filter (fun s => s ≠ 0 ∧ s % 2 = 0),
        2 * (12 / 64 : ℝ) ^ (s / 2) ≤
      ∑ m ∈ Finset.range N, 2 * (12 / 64 : ℝ) ^ (m + 1) := by
    let S_even := (Finset.range N).filter (fun s => s ≠ 0 ∧ s % 2 = 0)
    have hinj : Set.InjOn (fun s : ℕ => s / 2 - 1) (S_even : Set ℕ) := by
      intro x hx y hy hxy
      simp only [S_even, Finset.mem_coe, Finset.mem_filter] at hx hy
      dsimp only at hxy
      omega
    have hsub_img : S_even.image (fun s : ℕ => s / 2 - 1) ⊆ Finset.range N := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨s, hs, rfl⟩
      simp only [S_even, Finset.mem_filter, Finset.mem_range] at hs ⊢
      omega
    have heq_sum : ∑ s ∈ S_even, 2 * (12 / 64 : ℝ) ^ (s / 2) =
        ∑ m ∈ S_even.image (fun s : ℕ => s / 2 - 1), 2 * (12 / 64 : ℝ) ^ (m + 1) := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun s hs => ?_
      simp only [S_even, Finset.mem_filter] at hs
      have : s / 2 - 1 + 1 = s / 2 := by omega
      rw [this]
    rw [heq_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub_img (fun _ _ _ => by positivity)
  have hgeom := geom_sum_le_inv_sub (r := (12 / 64 : ℝ)) (by norm_num) (by norm_num) N
  have hshift : ∑ m ∈ Finset.range N, 2 * (12 / 64 : ℝ) ^ (m + 1) =
      2 * (12 / 64 : ℝ) * ∑ m ∈ Finset.range N, (12 / 64 : ℝ) ^ m := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by rw [pow_succ']; ring
  linarith

private lemma gSeries_l1_bound {b : ℕ → ℤ} (hb : ∀ n : ℕ, |(b n : ℝ)| ≤ (12 : ℝ) ^ n) (N : ℕ) :
    ∑ s ∈ Finset.range N, |(gSeries b s : ℝ)| * (1 / 8 : ℝ) ^ s ≤ 1 / 4 := by
  let S_odd := (Finset.range N).filter (fun s => s % 2 = 1)
  have hfilt : ∑ s ∈ Finset.range N, |(gSeries b s : ℝ)| * (1 / 8 : ℝ) ^ s =
      ∑ s ∈ S_odd, |(gSeries b s : ℝ)| * (1 / 8 : ℝ) ^ s := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro s hs hnot
    simp only [S_odd, Finset.mem_filter, not_and] at hnot
    have hne : s % 2 ≠ 1 := hnot hs
    unfold gSeries; simp [hne]
  rw [hfilt]
  have hterm : ∑ s ∈ S_odd, |(gSeries b s : ℝ)| * (1 / 8 : ℝ) ^ s ≤
      ∑ s ∈ S_odd, (1 / 8 : ℝ) * (12 / 64 : ℝ) ^ (s / 2) := by
    refine Finset.sum_le_sum fun s hs => ?_
    simp only [S_odd, Finset.mem_filter] at hs
    have hodd : s % 2 = 1 := hs.2
    unfold gSeries
    simp only [hodd, ↓reduceIte]
    push_cast
    rw [abs_div, abs_of_pos (by exact_mod_cast (by omega : 0 < s) : (0 : ℝ) < (s : ℝ))]
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 1 ≤ s)
    have hdiv : |(b (s / 2) : ℝ)| / (s : ℝ) ≤ (12 : ℝ) ^ (s / 2) := by
      calc |(b (s / 2) : ℝ)| / (s : ℝ) ≤ |(b (s / 2) : ℝ)| / 1 :=
            div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hs1
        _ = |(b (s / 2) : ℝ)| := div_one _
        _ ≤ (12 : ℝ) ^ (s / 2) := hb (s / 2)
    have hs_eq : s = 2 * (s / 2) + 1 := by omega
    calc |(b (s / 2) : ℝ)| / (s : ℝ) * (1 / 8 : ℝ) ^ s
        ≤ (12 : ℝ) ^ (s / 2) * (1 / 8 : ℝ) ^ (2 * (s / 2) + 1) := by
          rw [← hs_eq]; gcongr
      _ = (1 / 8 : ℝ) * (12 / 64 : ℝ) ^ (s / 2) := by
          rw [pow_succ, pow_mul, show ((1 / 8 : ℝ) ^ 2) = (1 / 64 : ℝ) by norm_num]
          rw [show (12 : ℝ) ^ (s / 2) * ((1 / 64 : ℝ) ^ (s / 2) * (1 / 8 : ℝ)) =
              (1 / 8 : ℝ) * ((12 : ℝ) * (1 / 64 : ℝ)) ^ (s / 2) by rw [mul_pow]; ring]
          ring_nf
  have himg : ∑ s ∈ S_odd, (1 / 8 : ℝ) * (12 / 64 : ℝ) ^ (s / 2) ≤
      ∑ n ∈ Finset.range N, (1 / 8 : ℝ) * (12 / 64 : ℝ) ^ n := by
    have hinj : Set.InjOn (fun s : ℕ => s / 2) (S_odd : Set ℕ) := by
      intro x hx y hy hxy
      simp only [S_odd, Finset.mem_coe, Finset.mem_filter] at hx hy
      dsimp only at hxy
      omega
    have hsub : S_odd.image (fun s : ℕ => s / 2) ⊆ Finset.range N := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨s, hs, rfl⟩
      simp only [S_odd, Finset.mem_filter, Finset.mem_range] at hs ⊢
      omega
    have heq : ∑ s ∈ S_odd, (1 / 8 : ℝ) * (12 / 64 : ℝ) ^ (s / 2) =
        ∑ n ∈ S_odd.image (fun s : ℕ => s / 2), (1 / 8 : ℝ) * (12 / 64 : ℝ) ^ n := by
      rw [Finset.sum_image hinj]
    rw [heq]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hgeom := geom_sum_le_inv_sub (r := (12 / 64 : ℝ)) (by norm_num) (by norm_num) N
  rw [← Finset.mul_sum] at hterm
  rw [← Finset.mul_sum, ← Finset.mul_sum] at himg
  linarith

private lemma powSeries_l1_bound {a : ℕ → ℚ} {B : ℝ} (hB0 : 0 ≤ B)
    (ha : ∀ N : ℕ, ∑ s ∈ Finset.range N, |(a s : ℝ)| * (1 / 8 : ℝ) ^ s ≤ B) :
    ∀ (l N : ℕ), ∑ s ∈ Finset.range N, |(powSeries a l s : ℝ)| * (1 / 8 : ℝ) ^ s ≤ B ^ l
  | 0, N => by
    have hterm : ∀ s ∈ Finset.range N,
        |(powSeries a 0 s : ℝ)| * (1 / 8 : ℝ) ^ s = if s = 0 then 1 else 0 := by
      intro s _; rw [powSeries_zero]; split_ifs with hs <;> simp [hs]
    rw [Finset.sum_congr rfl hterm, pow_zero]
    by_cases h0 : 0 ∈ Finset.range N
    · rw [Finset.sum_ite_eq' (Finset.range N) 0 (fun _ => (1 : ℝ)), if_pos h0]
    · rw [Finset.sum_ite_eq' (Finset.range N) 0 (fun _ => (1 : ℝ)), if_neg h0]; norm_num
  | l + 1, N => by
    have ih := powSeries_l1_bound hB0 ha l N
    have hstep1 : ∑ s ∈ Finset.range N, |(powSeries a (l + 1) s : ℝ)| * (1 / 8 : ℝ) ^ s ≤
        ∑ s ∈ Finset.range N, ∑ r ∈ Finset.range (s + 1),
          (|(powSeries a l r : ℝ)| * (1 / 8 : ℝ) ^ r) *
            (|(a (s - r) : ℝ)| * (1 / 8 : ℝ) ^ (s - r)) := by
      refine Finset.sum_le_sum fun s _ => ?_
      rw [powSeries_succ]
      push_cast
      calc |∑ r ∈ Finset.range (s + 1), (powSeries a l r : ℝ) * (a (s - r) : ℝ)| * (1 / 8 : ℝ) ^ s
          ≤ (∑ r ∈ Finset.range (s + 1), |(powSeries a l r : ℝ) * (a (s - r) : ℝ)|) * (1 / 8 : ℝ) ^ s :=
            mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ = ∑ r ∈ Finset.range (s + 1), |(powSeries a l r : ℝ) * (a (s - r) : ℝ)| * (1 / 8 : ℝ) ^ s :=
            Finset.sum_mul _ _ _
        _ = ∑ r ∈ Finset.range (s + 1),
              (|(powSeries a l r : ℝ)| * (1 / 8 : ℝ) ^ r) *
                (|(a (s - r) : ℝ)| * (1 / 8 : ℝ) ^ (s - r)) := by
            refine Finset.sum_congr rfl fun r hr => ?_
            have hr_le : r ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
            have hpow : (1 / 8 : ℝ) ^ s = (1 / 8 : ℝ) ^ r * (1 / 8 : ℝ) ^ (s - r) := by
              rw [← pow_add, Nat.add_sub_of_le hr_le]
            rw [abs_mul, hpow]; ring
    have hstep2 : ∑ s ∈ Finset.range N, ∑ r ∈ Finset.range (s + 1),
          (|(powSeries a l r : ℝ)| * (1 / 8 : ℝ) ^ r) *
            (|(a (s - r) : ℝ)| * (1 / 8 : ℝ) ^ (s - r)) ≤
        (∑ r ∈ Finset.range N, |(powSeries a l r : ℝ)| * (1 / 8 : ℝ) ^ r) *
          (∑ t ∈ Finset.range N, |(a t : ℝ)| * (1 / 8 : ℝ) ^ t) := by
      rw [Finset.sum_mul]
      have hprod : ∑ r ∈ Finset.range N,
            (|(powSeries a l r : ℝ)| * (1 / 8 : ℝ) ^ r) *
              (∑ t ∈ Finset.range N, |(a t : ℝ)| * (1 / 8 : ℝ) ^ t) =
          ∑ p ∈ Finset.range N ×ˢ Finset.range N,
            (|(powSeries a l p.1 : ℝ)| * (1 / 8 : ℝ) ^ p.1) *
              (|(a p.2 : ℝ)| * (1 / 8 : ℝ) ^ p.2) := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun r _ => Finset.mul_sum _ _ _
      rw [hprod]
      let T := (Finset.range N).sigma (fun s => Finset.range (s + 1))
      have hsig : ∑ s ∈ Finset.range N, ∑ r ∈ Finset.range (s + 1),
            (|(powSeries a l r : ℝ)| * (1 / 8 : ℝ) ^ r) *
              (|(a (s - r) : ℝ)| * (1 / 8 : ℝ) ^ (s - r)) =
          ∑ p ∈ T, (|(powSeries a l p.2 : ℝ)| * (1 / 8 : ℝ) ^ p.2) *
              (|(a (p.1 - p.2) : ℝ)| * (1 / 8 : ℝ) ^ (p.1 - p.2)) := by
        exact (Finset.sum_sigma (Finset.range N) (fun s => Finset.range (s + 1))
          (fun p : (s : ℕ) × ℕ => (|(powSeries a l p.2 : ℝ)| * (1 / 8 : ℝ) ^ p.2) *
            (|(a (p.1 - p.2) : ℝ)| * (1 / 8 : ℝ) ^ (p.1 - p.2)))).symm
      rw [hsig]
      have hinj : Set.InjOn (fun p : (s : ℕ) × ℕ => (p.2, p.1 - p.2)) (T : Set ((s : ℕ) × ℕ)) := by
        intro x hx y hy hxy
        simp only [T, Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hx hy
        simp only [Prod.mk.injEq] at hxy
        exact Sigma.ext (by omega) (heq_of_eq hxy.1)
      have hsub : T.image (fun p : (s : ℕ) × ℕ => (p.2, p.1 - p.2)) ⊆ Finset.range N ×ˢ Finset.range N := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
        simp only [T, Finset.mem_sigma, Finset.mem_range, Finset.mem_product] at hp ⊢
        omega
      have heq : ∑ p ∈ T, (|(powSeries a l p.2 : ℝ)| * (1 / 8 : ℝ) ^ p.2) *
            (|(a (p.1 - p.2) : ℝ)| * (1 / 8 : ℝ) ^ (p.1 - p.2)) =
          ∑ q ∈ T.image (fun p : (s : ℕ) × ℕ => (p.2, p.1 - p.2)),
            (|(powSeries a l q.1 : ℝ)| * (1 / 8 : ℝ) ^ q.1) *
              (|(a q.2 : ℝ)| * (1 / 8 : ℝ) ^ q.2) := by
        rw [Finset.sum_image hinj]
      rw [heq]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    calc ∑ s ∈ Finset.range N, |(powSeries a (l + 1) s : ℝ)| * (1 / 8 : ℝ) ^ s
        ≤ (∑ r ∈ Finset.range N, |(powSeries a l r : ℝ)| * (1 / 8 : ℝ) ^ r) *
            (∑ t ∈ Finset.range N, |(a t : ℝ)| * (1 / 8 : ℝ) ^ t) := le_trans hstep1 hstep2
      _ ≤ B ^ l * B := mul_le_mul ih (ha N) (Finset.sum_nonneg fun _ _ => by positivity) (pow_nonneg hB0 l)
      _ = B ^ (l + 1) := (pow_succ B l).symm

private lemma powSeries_coeff_le {a : ℕ → ℚ} {B : ℝ} (hB0 : 0 ≤ B)
    (ha : ∀ N : ℕ, ∑ s ∈ Finset.range N, |(a s : ℝ)| * (1 / 8 : ℝ) ^ s ≤ B) (l s : ℕ) :
    |(powSeries a l s : ℝ)| ≤ B ^ l * (8 : ℝ) ^ s := by
  have h1 := powSeries_l1_bound hB0 ha l (s + 1)
  have hmem : s ∈ Finset.range (s + 1) := Finset.mem_range.mpr (Nat.lt_succ_self s)
  have h2 : |(powSeries a l s : ℝ)| * (1 / 8 : ℝ) ^ s ≤ B ^ l :=
    le_trans (Finset.single_le_sum (f := fun t => |(powSeries a l t : ℝ)| * (1 / 8 : ℝ) ^ t)
      (fun t _ => mul_nonneg (abs_nonneg _) (pow_nonneg (by norm_num) t)) hmem) h1
  have h8 : (1 / 8 : ℝ) ^ s * (8 : ℝ) ^ s = 1 := by rw [← mul_pow]; norm_num
  calc |(powSeries a l s : ℝ)|
      = (|(powSeries a l s : ℝ)| * (1 / 8 : ℝ) ^ s) * (8 : ℝ) ^ s := by rw [mul_assoc, h8, mul_one]
    _ ≤ B ^ l * (8 : ℝ) ^ s := mul_le_mul_of_nonneg_right h2 (by positivity)

private lemma norm_tauTaylor_le {w b : ℕ → ℤ}
    (hw : ∀ m : ℕ, 1 ≤ m → |(w m : ℝ)| ≤ (12 : ℝ) ^ m)
    (hb : ∀ n : ℕ, |(b n : ℝ)| ≤ (12 : ℝ) ^ n)
    (X : ℂ) (k l s : ℕ) :
    ‖tauTaylor w b X k l s‖ ≤ (‖X‖ + 1 / 4) ^ k * (3 / 2 : ℝ) ^ l * ((s : ℝ) + 1) * (8 : ℝ) ^ s := by
  unfold tauTaylor
  have hu : ∀ t, ‖((powSeries (uSeries w) l t : ℚ) : ℂ)‖ ≤ (3 / 2 : ℝ) ^ l * (8 : ℝ) ^ t := by
    intro t
    have h := powSeries_coeff_le (by norm_num : (0 : ℝ) ≤ 3 / 2) (uSeries_l1_bound hw) l t
    simpa [Complex.norm_ratCast] using h
  have hg : ∀ j r, ‖((powSeries (gSeries b) j r : ℚ) : ℂ)‖ ≤ (1 / 4 : ℝ) ^ j * (8 : ℝ) ^ r := by
    intro j r
    have h := powSeries_coeff_le (by norm_num : (0 : ℝ) ≤ 1 / 4) (gSeries_l1_bound hb) j r
    simpa [Complex.norm_ratCast] using h
  have hinner : ∀ j,
      ‖∑ r ∈ Finset.range (s + 1),
        ((powSeries (gSeries b) j r : ℚ) : ℂ) * ((powSeries (uSeries w) l (s - r) : ℚ) : ℂ)‖ ≤
      (1 / 4 : ℝ) ^ j * (3 / 2 : ℝ) ^ l * ((s : ℝ) + 1) * (8 : ℝ) ^ s := by
    intro j
    calc ‖∑ r ∈ Finset.range (s + 1),
            ((powSeries (gSeries b) j r : ℚ) : ℂ) * ((powSeries (uSeries w) l (s - r) : ℚ) : ℂ)‖
        ≤ ∑ r ∈ Finset.range (s + 1), ((1 / 4 : ℝ) ^ j * (3 / 2 : ℝ) ^ l * (8 : ℝ) ^ s) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr => ?_)
          have hr_le : r ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          rw [norm_mul]
          calc ‖((powSeries (gSeries b) j r : ℚ) : ℂ)‖ * ‖((powSeries (uSeries w) l (s - r) : ℚ) : ℂ)‖
              ≤ ((1 / 4 : ℝ) ^ j * (8 : ℝ) ^ r) * ((3 / 2 : ℝ) ^ l * (8 : ℝ) ^ (s - r)) :=
                mul_le_mul (hg j r) (hu (s - r)) (norm_nonneg _) (by positivity)
            _ = (1 / 4 : ℝ) ^ j * (3 / 2 : ℝ) ^ l * ((8 : ℝ) ^ r * (8 : ℝ) ^ (s - r)) := by ring
            _ = (1 / 4 : ℝ) ^ j * (3 / 2 : ℝ) ^ l * (8 : ℝ) ^ s := by
                rw [← pow_add, Nat.add_sub_of_le hr_le]
      _ = ((s + 1 : ℕ) : ℝ) * ((1 / 4 : ℝ) ^ j * (3 / 2 : ℝ) ^ l * (8 : ℝ) ^ s) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = (1 / 4 : ℝ) ^ j * (3 / 2 : ℝ) ^ l * ((s : ℝ) + 1) * (8 : ℝ) ^ s := by push_cast; ring
  calc ‖∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) * X ^ (k - j) *
          ∑ r ∈ Finset.range (s + 1),
            ((powSeries (gSeries b) j r : ℚ) : ℂ) * ((powSeries (uSeries w) l (s - r) : ℚ) : ℂ)‖
      ≤ ∑ j ∈ Finset.range (k + 1),
          ((k.choose j : ℝ) * (1 / 4 : ℝ) ^ j * ‖X‖ ^ (k - j)) *
            ((3 / 2 : ℝ) ^ l * ((s : ℝ) + 1) * (8 : ℝ) ^ s) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
        have h1 := hinner j
        calc (k.choose j : ℝ) * ‖X‖ ^ (k - j) *
              ‖∑ r ∈ Finset.range (s + 1),
                ((powSeries (gSeries b) j r : ℚ) : ℂ) * ((powSeries (uSeries w) l (s - r) : ℚ) : ℂ)‖
            ≤ (k.choose j : ℝ) * ‖X‖ ^ (k - j) *
              ((1 / 4 : ℝ) ^ j * (3 / 2 : ℝ) ^ l * ((s : ℝ) + 1) * (8 : ℝ) ^ s) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = ((k.choose j : ℝ) * (1 / 4 : ℝ) ^ j * ‖X‖ ^ (k - j)) *
              ((3 / 2 : ℝ) ^ l * ((s : ℝ) + 1) * (8 : ℝ) ^ s) := by ring
    _ = (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (1 / 4 : ℝ) ^ j * ‖X‖ ^ (k - j)) *
          ((3 / 2 : ℝ) ^ l * ((s : ℝ) + 1) * (8 : ℝ) ^ s) := (Finset.sum_mul _ _ _).symm
    _ = (1 / 4 + ‖X‖) ^ k * ((3 / 2 : ℝ) ^ l * ((s : ℝ) + 1) * (8 : ℝ) ^ s) := by
        rw [add_pow]
        congr 1
        refine Finset.sum_congr rfl fun j _ => by ring
    _ = (‖X‖ + 1 / 4) ^ k * (3 / 2 : ℝ) ^ l * ((s : ℝ) + 1) * (8 : ℝ) ^ s := by ring

private lemma norm_tauTaylor_sub_le {w b : ℕ → ℤ}
    (hw : ∀ m : ℕ, 1 ≤ m → |(w m : ℝ)| ≤ (12 : ℝ) ^ m)
    (hb : ∀ n : ℕ, |(b n : ℝ)| ≤ (12 : ℝ) ^ n)
    {X Y : ℂ} {R : ℝ} (hR : 1 ≤ R) (hX : ‖X‖ ≤ R) (hY : ‖Y‖ ≤ R) (k l s : ℕ) :
    ‖tauTaylor w b X k l s - tauTaylor w b Y k l s‖ ≤
      (k : ℝ) * (R + 1 / 4) ^ k * (3 / 2 : ℝ) ^ l * ((s : ℝ) + 1) * (8 : ℝ) ^ s * ‖X - Y‖ := by
  unfold tauTaylor
  rw [← Finset.sum_sub_distrib]
  have hu : ∀ t, ‖((powSeries (uSeries w) l t : ℚ) : ℂ)‖ ≤ (3 / 2 : ℝ) ^ l * (8 : ℝ) ^ t := by
    intro t
    simpa [Complex.norm_ratCast] using
      powSeries_coeff_le (by norm_num : (0 : ℝ) ≤ 3 / 2) (uSeries_l1_bound hw) l t
  have hg : ∀ j r, ‖((powSeries (gSeries b) j r : ℚ) : ℂ)‖ ≤ (1 / 4 : ℝ) ^ j * (8 : ℝ) ^ r := by
    intro j r
    simpa [Complex.norm_ratCast] using
      powSeries_coeff_le (by norm_num : (0 : ℝ) ≤ 1 / 4) (gSeries_l1_bound hb) j r
  have hinner : ∀ j,
      ‖∑ r ∈ Finset.range (s + 1),
        ((powSeries (gSeries b) j r : ℚ) : ℂ) * ((powSeries (uSeries w) l (s - r) : ℚ) : ℂ)‖ ≤
      (1 / 4 : ℝ) ^ j * (3 / 2 : ℝ) ^ l * ((s : ℝ) + 1) * (8 : ℝ) ^ s := by
    intro j
    calc ‖∑ r ∈ Finset.range (s + 1),
            ((powSeries (gSeries b) j r : ℚ) : ℂ) * ((powSeries (uSeries w) l (s - r) : ℚ) : ℂ)‖
        ≤ ∑ r ∈ Finset.range (s + 1), ((1 / 4 : ℝ) ^ j * (3 / 2 : ℝ) ^ l * (8 : ℝ) ^ s) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr => ?_)
          have hr_le : r ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          rw [norm_mul]
          calc ‖((powSeries (gSeries b) j r : ℚ) : ℂ)‖ * ‖((powSeries (uSeries w) l (s - r) : ℚ) : ℂ)‖
              ≤ ((1 / 4 : ℝ) ^ j * (8 : ℝ) ^ r) * ((3 / 2 : ℝ) ^ l * (8 : ℝ) ^ (s - r)) :=
                mul_le_mul (hg j r) (hu (s - r)) (norm_nonneg _) (by positivity)
            _ = (1 / 4 : ℝ) ^ j * (3 / 2 : ℝ) ^ l * ((8 : ℝ) ^ r * (8 : ℝ) ^ (s - r)) := by ring
            _ = (1 / 4 : ℝ) ^ j * (3 / 2 : ℝ) ^ l * (8 : ℝ) ^ s := by
                rw [← pow_add, Nat.add_sub_of_le hr_le]
      _ = (1 / 4 : ℝ) ^ j * (3 / 2 : ℝ) ^ l * ((s : ℝ) + 1) * (8 : ℝ) ^ s := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  calc ‖∑ j ∈ Finset.range (k + 1),
          ((k.choose j : ℂ) * X ^ (k - j) *
            ∑ r ∈ Finset.range (s + 1),
              ((powSeries (gSeries b) j r : ℚ) : ℂ) * ((powSeries (uSeries w) l (s - r) : ℚ) : ℂ) -
          (k.choose j : ℂ) * Y ^ (k - j) *
            ∑ r ∈ Finset.range (s + 1),
              ((powSeries (gSeries b) j r : ℚ) : ℂ) * ((powSeries (uSeries w) l (s - r) : ℚ) : ℂ))‖
      ≤ ∑ j ∈ Finset.range (k + 1),
          ((k.choose j : ℝ) * (1 / 4 : ℝ) ^ j * R ^ (k - j)) *
            ((k : ℝ) * (3 / 2 : ℝ) ^ l * ((s : ℝ) + 1) * (8 : ℝ) ^ s * ‖X - Y‖) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        have hfac : (k.choose j : ℂ) * X ^ (k - j) *
            (∑ r ∈ Finset.range (s + 1),
              ((powSeries (gSeries b) j r : ℚ) : ℂ) * ((powSeries (uSeries w) l (s - r) : ℚ) : ℂ)) -
            (k.choose j : ℂ) * Y ^ (k - j) *
            (∑ r ∈ Finset.range (s + 1),
              ((powSeries (gSeries b) j r : ℚ) : ℂ) * ((powSeries (uSeries w) l (s - r) : ℚ) : ℂ)) =
            (k.choose j : ℂ) * (X ^ (k - j) - Y ^ (k - j)) *
            (∑ r ∈ Finset.range (s + 1),
              ((powSeries (gSeries b) j r : ℚ) : ℂ) * ((powSeries (uSeries w) l (s - r) : ℚ) : ℂ)) := by ring
        rw [hfac, norm_mul, norm_mul, Complex.norm_natCast]
        have hpow := pow_sub_norm_le hR hX hY (k - j)
        have hkj : ((k - j : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k j
        have hpow' : ‖X ^ (k - j) - Y ^ (k - j)‖ ≤ (k : ℝ) * R ^ (k - j) * ‖X - Y‖ :=
          hpow.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hkj (pow_nonneg (by linarith) _)) (norm_nonneg _))
        have h1 := hinner j
        calc (k.choose j : ℝ) * ‖X ^ (k - j) - Y ^ (k - j)‖ *
              ‖∑ r ∈ Finset.range (s + 1),
                ((powSeries (gSeries b) j r : ℚ) : ℂ) * ((powSeries (uSeries w) l (s - r) : ℚ) : ℂ)‖
            ≤ (k.choose j : ℝ) * ((k : ℝ) * R ^ (k - j) * ‖X - Y‖) *
              ((1 / 4 : ℝ) ^ j * (3 / 2 : ℝ) ^ l * ((s : ℝ) + 1) * (8 : ℝ) ^ s) := by
              apply mul_le_mul _ h1 (norm_nonneg _) (by positivity)
              exact mul_le_mul_of_nonneg_left hpow' (by positivity)
          _ = ((k.choose j : ℝ) * (1 / 4 : ℝ) ^ j * R ^ (k - j)) *
              ((k : ℝ) * (3 / 2 : ℝ) ^ l * ((s : ℝ) + 1) * (8 : ℝ) ^ s * ‖X - Y‖) := by ring
    _ = (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (1 / 4 : ℝ) ^ j * R ^ (k - j)) *
          ((k : ℝ) * (3 / 2 : ℝ) ^ l * ((s : ℝ) + 1) * (8 : ℝ) ^ s * ‖X - Y‖) :=
        (Finset.sum_mul _ _ _).symm
    _ = (1 / 4 + R) ^ k * ((k : ℝ) * (3 / 2 : ℝ) ^ l * ((s : ℝ) + 1) * (8 : ℝ) ^ s * ‖X - Y‖) := by
        rw [add_pow]
        congr 1
        refine Finset.sum_congr rfl fun j _ => by ring
    _ = (k : ℝ) * (R + 1 / 4) ^ k * (3 / 2 : ℝ) ^ l * ((s : ℝ) + 1) * (8 : ℝ) ^ s * ‖X - Y‖ := by ring

/-! card_card_card_ Section 2: Elementary Vandermonde + local-uniformizer zero estimate -/

private lemma vandermonde_zero {K : ℕ} {f : Fin K → ℂ} (hf : Function.Injective f)
    {a : Fin K → ℂ} (hvan : ∀ i : Fin K, ∑ j : Fin K, f i ^ j.1 * a j = 0) :
    ∀ j : Fin K, a j = 0 := by
  let P : Polynomial ℂ := ∑ j : Fin K, Polynomial.C (a j) * Polynomial.X ^ j.1
  have hP_coeff : ∀ j : Fin K, P.coeff j.1 = a j := by
    intro j
    dsimp [P]
    rw [Polynomial.finset_sum_coeff]
    have hterm : ∀ j' : Fin K, (Polynomial.C (a j') * Polynomial.X ^ j'.1).coeff j.1 =
        if j' = j then a j else 0 := by
      intro j'
      rw [Polynomial.coeff_C_mul_X_pow]
      by_cases h : j' = j
      · subst h; simp
      · have hne : j.1 ≠ j'.1 := fun he => h (Fin.ext he.symm)
        simp [h, hne]
    simp_rw [hterm]
    simp
  have hP_eval : ∀ i : Fin K, P.eval (f i) = 0 := by
    intro i
    dsimp [P]
    rw [Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    simpa [mul_comm] using hvan i
  have hP_zero : P = 0 := by
    by_cases hK : K = 0
    · subst hK; simp [P]
    · have hP_deg : P.natDegree < K := by
        have hle : P.natDegree ≤ K - 1 := by
          apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
          intro d hd
          dsimp [P]
          rw [Polynomial.finsetSum_coeff]
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [Polynomial.coeff_C_mul_X_pow]
          have hne : d ≠ j.1 := by omega
          simp [hne]
        omega
      by_contra hne
      have hcard : (Finset.univ.image f).card = K := by
        rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
      have hsub : Finset.univ.image f ⊆ P.roots.toFinset := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
        exact hP_eval i
      have hle1 : K ≤ P.roots.toFinset.card := hcard ▸ Finset.card_le_card hsub
      have hle2 : P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
      have hle3 : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
      omega
  intro j
  rw [← hP_coeff j, hP_zero, Polynomial.coeff_zero]

private def vSeries (w : ℕ → ℤ) (s : ℕ) : ℚ :=
  if s = 0 then 0 else uSeries w s

private lemma powSeries_add_unit (a : ℕ → ℚ) (ha0 : a 0 = 0) :
    ∀ (l s : ℕ),
      powSeries (fun t => (if t = 0 then (1 : ℚ) else 0) + a t) l s =
        ∑ m ∈ Finset.range (l + 1), (l.choose m : ℚ) * powSeries a m s := by
  intro l
  induction l with
  | zero =>
    intro s
    simp [powSeries]
  | succ l ih =>
    intro s
    rw [powSeries_succ]
    have hstep : ∑ r ∈ Finset.range (s + 1),
          powSeries (fun t => (if t = 0 then (1 : ℚ) else 0) + a t) l r *
            ((if s - r = 0 then (1 : ℚ) else 0) + a (s - r)) =
        powSeries (fun t => (if t = 0 then (1 : ℚ) else 0) + a t) l s +
          ∑ r ∈ Finset.range (s + 1),
            powSeries (fun t => (if t = 0 then (1 : ℚ) else 0) + a t) l r * a (s - r) := by
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib]
      congr 1
      have hite : ∀ r ∈ Finset.range (s + 1),
          powSeries (fun t => (if t = 0 then (1 : ℚ) else 0) + a t) l r *
            (if s - r = 0 then (1 : ℚ) else 0) =
          if r = s then powSeries (fun t => (if t = 0 then (1 : ℚ) else 0) + a t) l s else 0 := by
        intro r hr
        have hr_le : r ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        by_cases hrs : r = s
        · subst hrs; simp
        · have hne : s - r ≠ 0 := by omega
          simp [hrs, hne]
      rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq' (Finset.range (s + 1)) s,
        if_pos (Finset.mem_range.mpr (Nat.lt_succ_self s))]
    rw [hstep, ih s]
    simp_rw [ih]
    have hswap : ∑ r ∈ Finset.range (s + 1),
          (∑ m ∈ Finset.range (l + 1), (l.choose m : ℚ) * powSeries a m r) * a (s - r) =
        ∑ m ∈ Finset.range (l + 1), (l.choose m : ℚ) * powSeries a (m + 1) s := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [powSeries_succ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hswap]
    rw [Finset.sum_range_succ' (fun m => ((l + 1).choose m : ℚ) * powSeries a m s) (l + 1)]
    rw [Finset.sum_range_succ' (fun m => (l.choose m : ℚ) * powSeries a m s) l]
    rw [Finset.sum_range_succ (fun m => (l.choose m : ℚ) * powSeries a (m + 1) s) l]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.choose_self]
    have hcomb : ∑ k ∈ Finset.range l, (l.choose (k + 1) : ℚ) * powSeries a (k + 1) s +
        ∑ m ∈ Finset.range l, (l.choose m : ℚ) * powSeries a (m + 1) s =
        ∑ k ∈ Finset.range l, ((l + 1).choose (k + 1) : ℚ) * powSeries a (k + 1) s := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.choose_succ_succ l k]
      push_cast; ring
    have hsplit_rhs : ∑ k ∈ Finset.range (l + 1), ((l + 1).choose (k + 1) : ℚ) * powSeries a (k + 1) s =
        (∑ k ∈ Finset.range l, ((l + 1).choose (k + 1) : ℚ) * powSeries a (k + 1) s) +
          powSeries a (l + 1) s := by
      rw [Finset.sum_range_succ]
      simp [Nat.choose_self]
    rw [hsplit_rhs, ← hcomb]
    ring

private lemma powSeries_vSeries_props {w : ℕ → ℤ} (hw1 : w 1 = 1) :
    ∀ m : ℕ,
      (∀ s < 2 * m, powSeries (vSeries w) m s = 0) ∧
      powSeries (vSeries w) m (2 * m) = (2 : ℚ) ^ m := by
  have hv0 : vSeries w 0 = 0 := by unfold vSeries; simp
  have hv1 : vSeries w 1 = 0 := by unfold vSeries uSeries; simp
  have hv2 : vSeries w 2 = 2 := by unfold vSeries uSeries; simp [hw1]
  intro m
  induction m with
  | zero =>
    refine ⟨fun s hs => by omega, by simp [powSeries]⟩
  | succ m ih =>
    constructor
    · intro s hs
      rw [powSeries_succ]
      refine Finset.sum_eq_zero fun r hr => ?_
      have hr_le : r ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      by_cases hrm : r < 2 * m
      · rw [ih.1 r hrm, zero_mul]
      · have hsr : s - r = 0 ∨ s - r = 1 := by omega
        rcases hsr with h0 | h1
        · rw [h0, hv0, mul_zero]
        · rw [h1, hv1, mul_zero]
    · rw [powSeries_succ]
      have hterm : ∀ r ∈ Finset.range (2 * (m + 1) + 1),
          powSeries (vSeries w) m r * vSeries w (2 * (m + 1) - r) =
            if r = 2 * m then (2 : ℚ) ^ m * 2 else 0 := by
        intro r hr
        have hr_le : r ≤ 2 * (m + 1) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        by_cases hrm : r = 2 * m
        · subst hrm
          have hsub : 2 * (m + 1) - 2 * m = 2 := by omega
          rw [if_pos rfl, ih.2, hsub, hv2]
        · rw [if_neg hrm]
          by_cases hlt : r < 2 * m
          · rw [ih.1 r hlt, zero_mul]
          · have hsr : 2 * (m + 1) - r = 0 ∨ 2 * (m + 1) - r = 1 := by omega
            rcases hsr with h0 | h1
            · rw [h0, hv0, mul_zero]
            · rw [h1, hv1, mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range (2 * (m + 1) + 1)) (2 * m),
        if_pos (Finset.mem_range.mpr (by omega)), pow_succ]

private lemma uSeries_zero_estimate {w : ℕ → ℤ} (hw1 : w 1 = 1) {L : ℕ} {c : Fin L → ℂ}
    (hvan : ∀ s < 2 * L, ∑ l : Fin L, c l * ((powSeries (uSeries w) l.1 s : ℚ) : ℂ) = 0) :
    ∀ l : Fin L, c l = 0 := by
  have hu_eq : uSeries w = fun t => (if t = 0 then (1 : ℚ) else 0) + vSeries w t := by
    funext t
    unfold vSeries uSeries
    split_ifs <;> simp
  have hv0 : vSeries w 0 = 0 := by unfold vSeries; simp
  let d : Fin L → ℂ := fun m => ∑ l : Fin L, if m.1 ≤ l.1 then (l.1.choose m.1 : ℂ) * c l else 0
  have hrew : ∀ s, ∑ l : Fin L, c l * ((powSeries (uSeries w) l.1 s : ℚ) : ℂ) =
      ∑ m : Fin L, d m * ((powSeries (vSeries w) m.1 s : ℚ) : ℂ) := by
    intro s
    have h1 : ∀ l : Fin L,
        c l * ((powSeries (uSeries w) l.1 s : ℚ) : ℂ) =
          ∑ m : Fin L, (if m.1 ≤ l.1 then (l.1.choose m.1 : ℂ) * c l else 0) *
            ((powSeries (vSeries w) m.1 s : ℚ) : ℂ) := by
      intro l
      rw [hu_eq, powSeries_add_unit (vSeries w) hv0 l.1 s]
      push_cast
      rw [Finset.mul_sum]
      have hfin : ∑ m ∈ Finset.range (l.1 + 1),
            c l * ((l.1.choose m : ℂ) * ((powSeries (vSeries w) m s : ℚ) : ℂ)) =
          ∑ m : Fin L, (if m.1 ≤ l.1 then (l.1.choose m.1 : ℂ) * c l else 0) *
            ((powSeries (vSeries w) m.1 s : ℚ) : ℂ) := by
        simp_rw [ite_mul, zero_mul]
        rw [← Finset.sum_filter (p := fun m : Fin L => m.1 ≤ l.1)]
        refine Finset.sum_bij (fun m hm => (⟨m, by have := Finset.mem_range.mp hm; omega⟩ : Fin L)) ?_ ?_ ?_ ?_
        · intro m hm
          have hml : m ≤ l.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hml⟩
        · intro m1 _ m2 _ h; exact congrArg Fin.val h
        · intro m hm
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
          exact ⟨m.1, Finset.mem_range.mpr (Nat.lt_succ_of_le hm), Fin.ext rfl⟩
        · intro m hm
          dsimp only
          ring
      exact hfin
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => (Finset.sum_mul _ _ _).symm
  have hd_zero : ∀ m : Fin L, d m = 0 := by
    intro m
    induction h : m.1 using Nat.strong_induction_on generalizing m with
    | _ n ih =>
      subst h
      have h0 := hvan (2 * m.1) (by omega)
      rw [hrew (2 * m.1)] at h0
      have hterm : ∀ m' : Fin L,
          d m' * ((powSeries (vSeries w) m'.1 (2 * m.1) : ℚ) : ℂ) =
            if m' = m then d m * (2 : ℂ) ^ m.1 else 0 := by
        intro m'
        by_cases hlt : m'.1 < m.1
        · have hne : m' ≠ m := fun he => by omega
          rw [if_neg hne, ih m'.1 hlt m' rfl, zero_mul]
        · by_cases heq : m' = m
          · subst heq
            rw [if_pos rfl, (powSeries_vSeries_props hw1 m'.1).2]
            push_cast; rfl
          · have hgt : 2 * m.1 < 2 * m'.1 := by
              have : m'.1 ≠ m.1 := fun h => heq (Fin.ext h)
              omega
            rw [if_neg heq, (powSeries_vSeries_props hw1 m'.1).1 (2 * m.1) hgt]
            simp
      simp_rw [hterm] at h0
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0
      exact (mul_eq_zero.mp h0).resolve_right (pow_ne_zero m.1 (by norm_num))
  -- Downward induction on l from L - 1 to 0
  have hc_zero : ∀ t (l : Fin L), L - 1 - l.1 = t → c l = 0 := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro l hl
      have h0 := hd_zero l
      dsimp [d] at h0
      have hterm : ∀ l' : Fin L,
          (if l.1 ≤ l'.1 then (l'.1.choose l.1 : ℂ) * c l' else 0) =
            if l' = l then c l else 0 := by
        intro l'
        by_cases hle : l.1 ≤ l'.1
        · by_cases heq : l' = l
          · subst heq; simp [Nat.choose_self]
          · have hgt : l.1 < l'.1 := lt_of_le_of_ne hle (fun h => heq (Fin.ext h.symm))
            have hc' : c l' = 0 := ih (L - 1 - l'.1) (by omega) l' rfl
            simp [hle, heq, hc']
        · have hne : l' ≠ l := fun he => hle (by rw [he])
          simp [hle, hne]
      simp_rw [hterm] at h0
      simpa using h0
  intro l
  exact hc_zero (L - 1 - l.1) l rfl

private lemma zero_estimate {w b : ℕ → ℤ} (hw1 : w 1 = 1)
    {K L S R : ℕ} {θ : ℂ} (hθ : θ ≠ 0)
    (hK_card : K ≤ (diskFinset R).card) (h2L_le_S : 2 * L ≤ S)
    (c : Fin K × Fin L → ℂ)
    (hvan : ∀ p ∈ diskFinset R, ∀ s < S,
      ∑ k : Fin K, ∑ l : Fin L, c (k, l) * tauTaylor w b (zetaShift p θ) k.1 l.1 s = 0) :
    c = 0 := by
  -- Extract K distinct points from diskFinset R
  obtain ⟨S_sub, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hK_card
  let e : Fin K ≃ S_sub := (Fintype.equivFinOfCardEq (by simpa using hS_card)).symm
  let pts : Fin K → ℤ × ℤ := fun i => (e i).1
  have hpts_mem : ∀ i : Fin K, pts i ∈ diskFinset R := fun i => hS_sub (e i).2
  have hpts_inj : Function.Injective (fun i : Fin K => zetaShift (pts i) θ) :=
    (zetaShift_injective hθ).comp (Subtype.val_injective.comp e.injective)
  -- Rewrite sum as polynomial in X = zetaShift p θ of degree < K
  let H : Fin K → ℕ → ℂ := fun m s =>
    ∑ k : Fin K, if m.1 ≤ k.1 then
      ∑ l : Fin L, c (k, l) * (k.1.choose (k.1 - m.1) : ℂ) *
        ∑ r ∈ Finset.range (s + 1),
          ((powSeries (gSeries b) (k.1 - m.1) r : ℚ) : ℂ) * ((powSeries (uSeries w) l.1 (s - r) : ℚ) : ℂ)
    else 0
  have hrew : ∀ (p : ℤ × ℤ) (s : ℕ),
      ∑ k : Fin K, ∑ l : Fin L, c (k, l) * tauTaylor w b (zetaShift p θ) k.1 l.1 s =
        ∑ m : Fin K, zetaShift p θ ^ m.1 * H m s := by
    intro p s
    have h1 : ∀ k : Fin K,
        ∑ l : Fin L, c (k, l) * tauTaylor w b (zetaShift p θ) k.1 l.1 s =
          ∑ m : Fin K, zetaShift p θ ^ m.1 *
            (if m.1 ≤ k.1 then
              ∑ l : Fin L, c (k, l) * (k.1.choose (k.1 - m.1) : ℂ) *
                ∑ r ∈ Finset.range (s + 1),
                  ((powSeries (gSeries b) (k.1 - m.1) r : ℚ) : ℂ) * ((powSeries (uSeries w) l.1 (s - r) : ℚ) : ℂ)
            else 0) := by
      intro k
      unfold tauTaylor
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      -- Reindex j in range (k+1) to m = k - j in Fin K (with m <= k)
      simp_rw [mul_ite, mul_zero]
      rw [← Finset.sum_filter (p := fun m : Fin K => m.1 ≤ k.1)]
      refine Finset.sum_bij (fun j _ => (⟨k.1 - j, by omega⟩ : Fin K)) ?_ ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.sub_le k.1 j⟩
      · intro j1 hj1 j2 hj2 heq
        have h1' : j1 ≤ k.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj1)
        have h2' : j2 ≤ k.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj2)
        have hv := congrArg Fin.val heq
        dsimp at hv
        omega
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
        refine ⟨k.1 - m.1, Finset.mem_range.mpr (by omega), ?_⟩
        ext; dsimp; omega
      · intro j hj
        have hjk : j ≤ k.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hsub : k.1 - (k.1 - j) = j := Nat.sub_sub_self hjk
        dsimp only
        rw [hsub, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => by
      dsimp [H]
      rw [Finset.mul_sum]
  have hH_zero : ∀ (m : Fin K) (s : ℕ), s < S → H m s = 0 := by
    intro m s hs
    exact vandermonde_zero hpts_inj (fun i => by
      rw [← hrew (pts i) s]
      exact hvan (pts i) (hpts_mem i) s hs) m
  -- Downward induction on k from K - 1 to 0
  have hc_zero : ∀ t (k : Fin K), K - 1 - k.1 = t → ∀ l : Fin L, c (k, l) = 0 := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro k hk
      have hvan_k : ∀ s < 2 * L,
          ∑ l : Fin L, c (k, l) * ((powSeries (uSeries w) l.1 s : ℚ) : ℂ) = 0 := by
        intro s hs
        have h0 := hH_zero k s (lt_of_lt_of_le hs h2L_le_S)
        dsimp [H] at h0
        have hterm : ∀ k' : Fin K,
            (if k.1 ≤ k'.1 then
              ∑ l : Fin L, c (k', l) * (k'.1.choose (k'.1 - k.1) : ℂ) *
                ∑ r ∈ Finset.range (s + 1),
                  ((powSeries (gSeries b) (k'.1 - k.1) r : ℚ) : ℂ) *
                    ((powSeries (uSeries w) l.1 (s - r) : ℚ) : ℂ)
            else 0) =
            if k' = k then
              ∑ l : Fin L, c (k, l) * ((powSeries (uSeries w) l.1 s : ℚ) : ℂ)
            else 0 := by
          intro k'
          by_cases hle : k.1 ≤ k'.1
          · by_cases heq : k' = k
            · subst heq
              simp only [le_refl, ↓reduceIte, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one]
              refine Finset.sum_congr rfl fun l _ => ?_
              congr 1
              have hinner : ∀ r ∈ Finset.range (s + 1),
                  ((powSeries (gSeries b) 0 r : ℚ) : ℂ) * ((powSeries (uSeries w) l.1 (s - r) : ℚ) : ℂ) =
                    if r = 0 then ((powSeries (uSeries w) l.1 s : ℚ) : ℂ) else 0 := by
                intro r _; rw [powSeries_zero]; split_ifs with hr
                · subst hr; simp
                · simp
              rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' (Finset.range (s + 1)) 0,
                if_pos (Finset.mem_range.mpr (Nat.succ_pos s))]
            · have hgt : k.1 < k'.1 := lt_of_le_of_ne hle (fun h => heq (Fin.ext h.symm))
              have hc' : ∀ l : Fin L, c (k', l) = 0 := ih (K - 1 - k'.1) (by omega) k' rfl
              simp [hle, heq, hc']
          · have hne : k' ≠ k := fun he => hle (by rw [he])
            simp [hle, hne]
        simp_rw [hterm] at h0
        simpa using h0
      have hc_c := uSeries_zero_estimate hw1 hvan_k
      intro l
      exact hc_c l
  funext kl
  exact hc_zero (K - 1 - kl.1.1) kl.1 rfl kl.2

/-! card_card_card_ Section 3: Pigeonhole Siegel's Lemma for `2 * m <= n` -/

private lemma siegel_int {m n M : ℕ} (hm : 1 ≤ m) (hmn : 2 * m ≤ n) (hM : 1 ≤ M)
    (A : Fin m → Fin n → ℤ) (hA : ∀ i : Fin m, ∑ j : Fin n, (A i j).natAbs ≤ M) :
    ∃ x : Fin n → ℤ, x ≠ 0 ∧ (∀ j : Fin n, |(x j : ℝ)| ≤ (M : ℝ)) ∧
      (∀ i : Fin m, ∑ j : Fin n, A i j * x j = 0) := by
  let P : Fin m → ℤ := fun i => ∑ j : Fin n, if 0 < A i j then A i j else 0
  let N : Fin m → ℤ := fun i => ∑ j : Fin n, if A i j < 0 then -A i j else 0
  have hP_nn : ∀ i, 0 ≤ P i := fun i => Finset.sum_nonneg fun j _ => by split_ifs <;> omega
  have hN_nn : ∀ i, 0 ≤ N i := fun i => Finset.sum_nonneg fun j _ => by split_ifs <;> omega
  have hPN_sum : ∀ i, P i + N i ≤ (M : ℤ) := by
    intro i
    have h1 : P i + N i = ∑ j : Fin n, ((A i j).natAbs : ℤ) := by
      dsimp [P, N]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> omega
    rw [h1]
    exact_mod_cast hA i
  let f : (Fin n → Fin (M + 1)) → (Fin m → Fin (M * M + 1)) := fun y i =>
    ⟨((∑ j : Fin n, A i j * (y j : ℤ)) + (M : ℤ) * N i).toNat, by
      have hlo : -((M : ℤ) * N i) ≤ ∑ j : Fin n, A i j * (y j : ℤ) := by
        have h1 : -((M : ℤ) * N i) = ∑ j : Fin n, (if A i j < 0 then A i j * (M : ℤ) else 0) := by
          dsimp [N]
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
        rw [h1]
        refine Finset.sum_le_sum fun j _ => ?_
        have hy0 : (0 : ℤ) ≤ (y j : ℤ) := Nat.cast_nonneg _
        have hyM : (y j : ℤ) ≤ (M : ℤ) := by exact_mod_cast Nat.lt_succ_iff.mp (y j).isLt
        split_ifs with hneg
        · nlinarith
        · nlinarith
      have hhi : ∑ j : Fin n, A i j * (y j : ℤ) ≤ (M : ℤ) * P i := by
        have h1 : (M : ℤ) * P i = ∑ j : Fin n, (if 0 < A i j then A i j * (M : ℤ) else 0) := by
          dsimp [P]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
        rw [h1]
        refine Finset.sum_le_sum fun j _ => ?_
        have hy0 : (0 : ℤ) ≤ (y j : ℤ) := Nat.cast_nonneg _
        have hyM : (y j : ℤ) ≤ (M : ℤ) := by exact_mod_cast Nat.lt_succ_iff.mp (y j).isLt
        split_ifs with hpos
        · nlinarith
        · nlinarith
      have hbound : (∑ j : Fin n, A i j * (y j : ℤ)) + (M : ℤ) * N i ≤ (M * M : ℤ) := by
        have := hPN_sum i
        nlinarith
      omega⟩
  have hcard : Fintype.card (Fin m → Fin (M * M + 1)) < Fintype.card (Fin n → Fin (M + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    have h1 : M * M + 1 < (M + 1) ^ 2 := by nlinarith
    have h2 : (M * M + 1) ^ m < ((M + 1) ^ 2) ^ m := Nat.pow_lt_pow_left h1 (by omega)
    have h3 : ((M + 1) ^ 2) ^ m ≤ (M + 1) ^ n := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by omega) hmn
    exact lt_of_lt_of_le h2 h3
  obtain ⟨y₁, y₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  refine ⟨fun j => (y₁ j : ℤ) - (y₂ j : ℤ), ?_, ?_, ?_⟩
  · intro h0
    apply hne
    funext j
    have hj : (y₁ j : ℤ) - (y₂ j : ℤ) = 0 := congrFun h0 j
    exact Fin.ext (by omega)
  · intro j
    have h1 : (y₁ j : ℤ) ≤ (M : ℤ) := by exact_mod_cast Nat.lt_succ_iff.mp (y₁ j).isLt
    have h2 : (y₂ j : ℤ) ≤ (M : ℤ) := by exact_mod_cast Nat.lt_succ_iff.mp (y₂ j).isLt
    have h3 : (0 : ℤ) ≤ (y₁ j : ℤ) := Nat.cast_nonneg _
    have h4 : (0 : ℤ) ≤ (y₂ j : ℤ) := Nat.cast_nonneg _
    have habs : |((y₁ j : ℤ) - (y₂ j : ℤ))| ≤ (M : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
    exact_mod_cast habs
  · intro i
    have hi := congrArg Fin.val (congrFun heq i)
    dsimp [f] at hi
    have hlo1 : 0 ≤ (∑ j : Fin n, A i j * (y₁ j : ℤ)) + (M : ℤ) * N i := by
      have h1 : -((M : ℤ) * N i) = ∑ j : Fin n, (if A i j < 0 then A i j * (M : ℤ) else 0) := by
        dsimp [N]; rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      have h2 : ∑ j : Fin n, (if A i j < 0 then A i j * (M : ℤ) else 0) ≤
          ∑ j : Fin n, A i j * (y₁ j : ℤ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hy0 : (0 : ℤ) ≤ (y₁ j : ℤ) := Nat.cast_nonneg _
        have hyM : (y₁ j : ℤ) ≤ (M : ℤ) := by exact_mod_cast Nat.lt_succ_iff.mp (y₁ j).isLt
        split_ifs <;> nlinarith
      linarith
    have hlo2 : 0 ≤ (∑ j : Fin n, A i j * (y₂ j : ℤ)) + (M : ℤ) * N i := by
      have h1 : -((M : ℤ) * N i) = ∑ j : Fin n, (if A i j < 0 then A i j * (M : ℤ) else 0) := by
        dsimp [N]; rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      have h2 : ∑ j : Fin n, (if A i j < 0 then A i j * (M : ℤ) else 0) ≤
          ∑ j : Fin n, A i j * (y₂ j : ℤ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hy0 : (0 : ℤ) ≤ (y₂ j : ℤ) := Nat.cast_nonneg _
        have hyM : (y₂ j : ℤ) ≤ (M : ℤ) := by exact_mod_cast Nat.lt_succ_iff.mp (y₂ j).isLt
        split_ifs <;> nlinarith
      linarith
    have hsum_eq : ∑ j : Fin n, A i j * (y₁ j : ℤ) = ∑ j : Fin n, A i j * (y₂ j : ℤ) := by omega
    calc ∑ j : Fin n, A i j * ((y₁ j : ℤ) - (y₂ j : ℤ))
        = ∑ j : Fin n, A i j * (y₁ j : ℤ) - ∑ j : Fin n, A i j * (y₂ j : ℤ) := by
          simp_rw [mul_sub]; rw [Finset.sum_sub_distrib]
      _ = 0 := sub_eq_zero.mpr hsum_eq

/-! card_card_card_ Section 4: Extrapolation iteration and main proof -/

private lemma iter_extrap {K R₀ : ℕ} {Pred : ℤ × ℤ → Prop}
    (hR₀ : 10 ≤ R₀)
    (hstep : ∀ R : ℕ, R₀ ≤ R → (diskFinset R).card < K →
      (∀ p ∈ diskFinset R, Pred p) →
      (∀ p ∈ diskFinset (Nat.floor ((11 / 10 : ℝ) * (R : ℝ))), Pred p))
    (hinit : ∀ p ∈ diskFinset R₀, Pred p) :
    ∃ R_final : ℕ, K ≤ (diskFinset R_final).card ∧ ∀ p ∈ diskFinset R_final, Pred p := by
  have haux : ∀ fuel R : ℕ, K - (diskFinset R).card ≤ fuel → R₀ ≤ R →
      (∀ p ∈ diskFinset R, Pred p) →
      ∃ R_final : ℕ, K ≤ (diskFinset R_final).card ∧ ∀ p ∈ diskFinset R_final, Pred p := by
    intro fuel
    induction fuel with
    | zero =>
      intro R hfuel _ hR
      exact ⟨R, by omega, hR⟩
    | succ fuel ih =>
      intro R hfuel hR_ge hR
      by_cases hdone : K ≤ (diskFinset R).card
      · exact ⟨R, hdone, hR⟩
      · push_neg at hdone
        set R' : ℕ := Nat.floor ((11 / 10 : ℝ) * (R : ℝ))
        have hR_lt_R' : R + 1 ≤ R' := by
          dsimp [R']
          rw [Nat.le_floor_iff (by positivity)]
          have h10 : (10 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (le_trans hR₀ hR_ge)
          push_cast; linarith
        have hsub : diskFinset R ⊆ diskFinset R' := by
          intro p hp
          simp only [diskFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
          have hRR' : (R : ℤ) ≤ (R' : ℤ) := by exact_mod_cast (by omega : R ≤ R')
          refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ?_⟩
          nlinarith [hp.2, hRR']
        have hstrict : (diskFinset R).card < (diskFinset R').card := by
          refine Finset.card_lt_card ⟨hsub, ?_⟩
          intro hrev
          have hmem : ((R' : ℤ), (0 : ℤ)) ∈ diskFinset R' := by
            simp only [diskFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
            refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by nlinarith⟩
          have hmemR := hrev hmem
          simp only [diskFinset, Finset.mem_filter] at hmemR
          have hRR' : (R : ℤ) < (R' : ℤ) := by exact_mod_cast (by omega : R < R')
          nlinarith [hmemR.2]
        exact ih R' (by omega) (by omega) (hstep R hR_ge hdone hR)
  exact haux (K - (diskFinset R₀).card) R₀ le_rfl le_rfl hinit

end TauHelpers

section AlgebraicTau

private lemma gauss_pow_int (n : ℕ) (a₀ b₀ : ℤ) :
    ∃ u v : ℤ, ((a₀ : ℂ) + (b₀ : ℂ) * Complex.I) ^ n = (u : ℂ) + (v : ℂ) * Complex.I := by
  induction n with
  | zero => exact ⟨1, 0, by simp⟩
  | succ n ih =>
    obtain ⟨u, v, huv⟩ := ih
    refine ⟨u * a₀ - v * b₀, u * b₀ + v * a₀, ?_⟩
    rw [pow_succ, huv]
    push_cast
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (v : ℂ) * (b₀ : ℂ) * hI2

private lemma tauTaylor_poly_decomp {w b : ℕ → ℤ}
    (hw : ∀ m : ℕ, 1 ≤ m → |(w m : ℝ)| ≤ (12 : ℝ) ^ m)
    (hb : ∀ n : ℕ, |(b n : ℝ)| ≤ (12 : ℝ) ^ n)
    {K S D : ℕ}
    (hD_dvd : ∀ (k : ℕ) (m : Fin k → ℕ), k ≤ K → (∀ j, 1 ≤ m j) → (∑ j, m j) ≤ S → (∏ j, m j) ∣ D)
    (pt : ℤ × ℤ) {k l s : ℕ} (hk : k ≤ K) (hs : s ≤ S) :
    ∃ P_U P_V : Polynomial ℤ,
      P_U.natDegree ≤ k ∧
      P_V.natDegree ≤ k ∧
      (∀ ξ : ℂ,
        ((4 : ℕ) : ℂ) ^ K * (D : ℂ) * tauTaylor w b (zetaShift pt ξ) k l s =
          Polynomial.aeval ξ P_U + Complex.I * Polynomial.aeval ξ P_V) ∧
      (∑ m ∈ Finset.range (k + 1), |(P_U.coeff m : ℝ)|) ≤
        (4 : ℝ) ^ K * (D : ℝ) * (((1 + 2 * ‖gaussPt pt‖) / 4 + 1 / 4) ^ k *
          (3 / 2 : ℝ) ^ l * ((s : ℝ) + 1) * (8 : ℝ) ^ s) ∧
      (∑ m ∈ Finset.range (k + 1), |(P_V.coeff m : ℝ)|) ≤
        (4 : ℝ) ^ K * (D : ℝ) * (((1 + 2 * ‖gaussPt pt‖) / 4 + 1 / 4) ^ k *
          (3 / 2 : ℝ) ^ l * ((s : ℝ) + 1) * (8 : ℝ) ^ s) := by
  have hu_b : ∀ t, ‖((powSeries (uSeries w) l t : ℚ) : ℂ)‖ ≤ (3 / 2 : ℝ) ^ l * (8 : ℝ) ^ t := by
    intro t
    simpa [Complex.norm_ratCast] using
      powSeries_coeff_le (by norm_num : (0 : ℝ) ≤ 3 / 2) (uSeries_l1_bound hw) l t
  have hg_b : ∀ j r, ‖((powSeries (gSeries b) j r : ℚ) : ℂ)‖ ≤ (1 / 4 : ℝ) ^ j * (8 : ℝ) ^ r := by
    intro j r
    simpa [Complex.norm_ratCast] using
      powSeries_coeff_le (by norm_num : (0 : ℝ) ≤ 1 / 4) (gSeries_l1_bound hb) j r
  have hinner_b : ∀ j,
      ‖∑ r ∈ Finset.range (s + 1),
        ((powSeries (gSeries b) j r : ℚ) : ℂ) * ((powSeries (uSeries w) l (s - r) : ℚ) : ℂ)‖ ≤
      (1 / 4 : ℝ) ^ j * (3 / 2 : ℝ) ^ l * ((s : ℝ) + 1) * (8 : ℝ) ^ s := by
    intro j
    calc ‖∑ r ∈ Finset.range (s + 1),
            ((powSeries (gSeries b) j r : ℚ) : ℂ) * ((powSeries (uSeries w) l (s - r) : ℚ) : ℂ)‖
        ≤ ∑ r ∈ Finset.range (s + 1), ((1 / 4 : ℝ) ^ j * (3 / 2 : ℝ) ^ l * (8 : ℝ) ^ s) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr => ?_)
          have hr_le : r ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          rw [norm_mul]
          calc ‖((powSeries (gSeries b) j r : ℚ) : ℂ)‖ * ‖((powSeries (uSeries w) l (s - r) : ℚ) : ℂ)‖
              ≤ ((1 / 4 : ℝ) ^ j * (8 : ℝ) ^ r) * ((3 / 2 : ℝ) ^ l * (8 : ℝ) ^ (s - r)) :=
                mul_le_mul (hg_b j r) (hu_b (s - r)) (norm_nonneg _) (by positivity)
            _ = (1 / 4 : ℝ) ^ j * (3 / 2 : ℝ) ^ l * ((8 : ℝ) ^ r * (8 : ℝ) ^ (s - r)) := by ring
            _ = (1 / 4 : ℝ) ^ j * (3 / 2 : ℝ) ^ l * (8 : ℝ) ^ s := by
                rw [← pow_add, Nat.add_sub_of_le hr_le]
      _ = (1 / 4 : ℝ) ^ j * (3 / 2 : ℝ) ^ l * ((s : ℝ) + 1) * (8 : ℝ) ^ s := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hterm_int : ∀ m ∈ Finset.range (k + 1),
      ∃ u v : ℤ,
        ((u : ℂ) + (v : ℂ) * Complex.I) =
          ((4 : ℕ) : ℂ) ^ (K - m) * (k.choose (k - m) : ℂ) *
            (((1 + 2 * pt.1 : ℤ) : ℂ) + ((-2 * pt.2 : ℤ) : ℂ) * Complex.I) ^ m *
            ((D : ℂ) * ∑ r ∈ Finset.range (s + 1),
              ((powSeries (gSeries b) (k - m) r : ℚ) : ℂ) *
                ((powSeries (uSeries w) l (s - r) : ℚ) : ℂ)) := by
    intro m hm
    have hm_le : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hsum_int : ∃ z : ℤ,
        (D : ℂ) * ∑ r ∈ Finset.range (s + 1),
          ((powSeries (gSeries b) (k - m) r : ℚ) : ℂ) *
            ((powSeries (uSeries w) l (s - r) : ℚ) : ℂ) = (z : ℂ) := by
      rw [Finset.mul_sum]
      have hr_int : ∀ r ∈ Finset.range (s + 1), ∃ z : ℤ,
          (D : ℂ) * (((powSeries (gSeries b) (k - m) r : ℚ) : ℂ) *
            ((powSeries (uSeries w) l (s - r) : ℚ) : ℂ)) = (z : ℂ) := by
        intro r hr
        have hr_le : r ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        obtain ⟨z1, hz1⟩ := powSeries_gSeries_int_mul hD_dvd (by omega : k - m ≤ K) (le_trans hr_le hs)
        obtain ⟨z2, hz2⟩ := powSeries_uSeries_int w l (s - r)
        refine ⟨z1 * z2, ?_⟩
        have hz1c : (D : ℂ) * ((powSeries (gSeries b) (k - m) r : ℚ) : ℂ) = (z1 : ℂ) := by
          have := congrArg (Rat.cast (K := ℂ)) hz1; simpa using this
        have hz2c : ((powSeries (uSeries w) l (s - r) : ℚ) : ℂ) = (z2 : ℂ) := by
          have := congrArg (Rat.cast (K := ℂ)) hz2; simpa using this
        rw [← mul_assoc, hz1c, hz2c]; push_cast; ring
      classical
      choose f hf using hr_int
      refine ⟨∑ r ∈ Finset.range (s + 1), if hr : r ∈ Finset.range (s + 1) then f r hr else 0, ?_⟩
      push_cast
      refine Finset.sum_congr rfl fun r hr => by simp [hr, hf r hr]
    obtain ⟨z, hz⟩ := hsum_int
    obtain ⟨u0, v0, huv0⟩ := gauss_pow_int m (1 + 2 * pt.1) (-2 * pt.2)
    refine ⟨((4 : ℤ) ^ (K - m)) * (k.choose (k - m) : ℤ) * u0 * z,
            ((4 : ℤ) ^ (K - m)) * (k.choose (k - m) : ℤ) * v0 * z, ?_⟩
    rw [huv0, hz]; push_cast; ring
  classical
  choose fu fv hf using hterm_int
  let uC : ℕ → ℤ := fun m => if hm : m ∈ Finset.range (k + 1) then fu m hm else 0
  let vC : ℕ → ℤ := fun m => if hm : m ∈ Finset.range (k + 1) then fv m hm else 0
  let P_U : Polynomial ℤ := ∑ m ∈ Finset.range (k + 1), Polynomial.monomial m (uC m)
  let P_V : Polynomial ℤ := ∑ m ∈ Finset.range (k + 1), Polynomial.monomial m (vC m)
  have hPU_coeff : ∀ m : ℕ, P_U.coeff m = if m ≤ k then uC m else 0 := by
    intro m
    dsimp [P_U]
    rw [Polynomial.finsetSum_coeff]
    by_cases hm : m ≤ k
    · rw [if_pos hm, Finset.sum_eq_single m]
      · simp
      · intro j _ hjm; simp [Polynomial.coeff_monomial, hjm]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
    · rw [if_neg hm]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjlt := Finset.mem_range.mp hj
      simp [Polynomial.coeff_monomial, show j ≠ m by omega]
  have hPV_coeff : ∀ m : ℕ, P_V.coeff m = if m ≤ k then vC m else 0 := by
    intro m
    dsimp [P_V]
    rw [Polynomial.finsetSum_coeff]
    by_cases hm : m ≤ k
    · rw [if_pos hm, Finset.sum_eq_single m]
      · simp
      · intro j _ hjm; simp [Polynomial.coeff_monomial, hjm]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
    · rw [if_neg hm]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjlt := Finset.mem_range.mp hj
      simp [Polynomial.coeff_monomial, show j ≠ m by omega]
  have hPU_deg : P_U.natDegree ≤ k :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => by rw [hPU_coeff, if_neg (by omega)]
  have hPV_deg : P_V.natDegree ≤ k :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => by rw [hPV_coeff, if_neg (by omega)]
  have hα_norm : ‖(((1 + 2 * pt.1 : ℤ) : ℂ) + ((-2 * pt.2 : ℤ) : ℂ) * Complex.I)‖ ≤ 1 + 2 * ‖gaussPt pt‖ := by
    have heq : (((1 + 2 * pt.1 : ℤ) : ℂ) + ((-2 * pt.2 : ℤ) : ℂ) * Complex.I) =
        1 + 2 * ((pt.1 : ℂ) - (pt.2 : ℂ) * Complex.I) := by push_cast; ring
    rw [heq]
    have htri := norm_add_le (1 : ℂ) (2 * ((pt.1 : ℂ) - (pt.2 : ℂ) * Complex.I))
    have hconj : ‖(pt.1 : ℂ) - (pt.2 : ℂ) * Complex.I‖ = ‖gaussPt pt‖ := by
      have hc : starRingEnd ℂ (gaussPt pt) = (pt.1 : ℂ) - (pt.2 : ℂ) * Complex.I := by
        simp [gaussPt, sub_eq_add_neg]
      rw [← hc, Complex.norm_conj]
    rw [norm_one, norm_mul, Complex.norm_ofNat, hconj] at htri
    exact htri
  have hnorm_sum :
      ∑ m ∈ Finset.range (k + 1), ‖(uC m : ℂ) + (vC m : ℂ) * Complex.I‖ ≤
        (4 : ℝ) ^ K * (D : ℝ) * (((1 + 2 * ‖gaussPt pt‖) / 4 + 1 / 4) ^ k *
          (3 / 2 : ℝ) ^ l * ((s : ℝ) + 1) * (8 : ℝ) ^ s) := by
    calc ∑ m ∈ Finset.range (k + 1), ‖(uC m : ℂ) + (vC m : ℂ) * Complex.I‖
        ≤ ∑ m ∈ Finset.range (k + 1),
            ((4 : ℝ) ^ K * (D : ℝ)) *
              ((k.choose (k - m) : ℝ) * ((1 + 2 * ‖gaussPt pt‖) / 4) ^ m * (1 / 4 : ℝ) ^ (k - m)) *
              ((3 / 2 : ℝ) ^ l * ((s : ℝ) + 1) * (8 : ℝ) ^ s) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm_le : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          have hfm : (uC m : ℂ) + (vC m : ℂ) * Complex.I =
              ((4 : ℕ) : ℂ) ^ (K - m) * (k.choose (k - m) : ℂ) *
                (((1 + 2 * pt.1 : ℤ) : ℂ) + ((-2 * pt.2 : ℤ) : ℂ) * Complex.I) ^ m *
                ((D : ℂ) * ∑ r ∈ Finset.range (s + 1),
                  ((powSeries (gSeries b) (k - m) r : ℚ) : ℂ) *
                    ((powSeries (uSeries w) l (s - r) : ℚ) : ℂ)) := by
            simp only [uC, vC, hm, ↓reduceDIte]
            exact hf m hm
          rw [hfm, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow,
            Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast]
          have h4split : (4 : ℝ) ^ (K - m) = (4 : ℝ) ^ K * (1 / 4 : ℝ) ^ m := by
            have hK : K = (K - m) + m := by omega
            have h1 : (4 : ℝ) ^ K = (4 : ℝ) ^ (K - m) * (4 : ℝ) ^ m := by
              conv_lhs => rw [hK, pow_add]
            rw [h1, mul_assoc, ← mul_pow]; norm_num
          have hαp : ‖(((1 + 2 * pt.1 : ℤ) : ℂ) + ((-2 * pt.2 : ℤ) : ℂ) * Complex.I)‖ ^ m ≤
              (1 + 2 * ‖gaussPt pt‖) ^ m := pow_le_pow_left₀ (norm_nonneg _) hα_norm m
          have h1 := hinner_b (k - m)
          calc ((4 : ℝ) ^ (K - m) * (k.choose (k - m) : ℝ) *
                  ‖(((1 + 2 * pt.1 : ℤ) : ℂ) + ((-2 * pt.2 : ℤ) : ℂ) * Complex.I)‖ ^ m) *
                ((D : ℝ) * ‖∑ r ∈ Finset.range (s + 1),
                  ((powSeries (gSeries b) (k - m) r : ℚ) : ℂ) *
                    ((powSeries (uSeries w) l (s - r) : ℚ) : ℂ)‖)
              ≤ ((4 : ℝ) ^ (K - m) * (k.choose (k - m) : ℝ) * (1 + 2 * ‖gaussPt pt‖) ^ m) *
                ((D : ℝ) * ((1 / 4 : ℝ) ^ (k - m) * (3 / 2 : ℝ) ^ l * ((s : ℝ) + 1) * (8 : ℝ) ^ s)) := by
                apply mul_le_mul
                · exact mul_le_mul_of_nonneg_left hαp (by positivity)
                · exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
                · positivity
                · positivity
            _ = ((4 : ℝ) ^ K * (D : ℝ)) *
                  ((k.choose (k - m) : ℝ) * ((1 + 2 * ‖gaussPt pt‖) / 4) ^ m * (1 / 4 : ℝ) ^ (k - m)) *
                  ((3 / 2 : ℝ) ^ l * ((s : ℝ) + 1) * (8 : ℝ) ^ s) := by
                have hdiv : ((1 + 2 * ‖gaussPt pt‖) / 4) ^ m = (1 / 4 : ℝ) ^ m * (1 + 2 * ‖gaussPt pt‖) ^ m := by
                  rw [div_pow, one_div, inv_pow]; ring
                rw [h4split, hdiv]; ring
      _ = ((4 : ℝ) ^ K * (D : ℝ)) *
            (∑ m ∈ Finset.range (k + 1),
              (k.choose (k - m) : ℝ) * ((1 + 2 * ‖gaussPt pt‖) / 4) ^ m * (1 / 4 : ℝ) ^ (k - m)) *
            ((3 / 2 : ℝ) ^ l * ((s : ℝ) + 1) * (8 : ℝ) ^ s) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ = (4 : ℝ) ^ K * (D : ℝ) * (((1 + 2 * ‖gaussPt pt‖) / 4 + 1 / 4) ^ k *
            (3 / 2 : ℝ) ^ l * ((s : ℝ) + 1) * (8 : ℝ) ^ s) := by
          have hbin : ∑ m ∈ Finset.range (k + 1),
              (k.choose (k - m) : ℝ) * ((1 + 2 * ‖gaussPt pt‖) / 4) ^ m * (1 / 4 : ℝ) ^ (k - m) =
              ((1 + 2 * ‖gaussPt pt‖) / 4 + 1 / 4) ^ k := by
            rw [add_pow]
            refine Finset.sum_congr rfl fun m hm => ?_
            have hm_le : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
            rw [Nat.choose_symm hm_le]; ring
          rw [hbin]; ring
  refine ⟨P_U, P_V, hPU_deg, hPV_deg, ?_, ?_, ?_⟩
  · intro ξ
    have hev_U : Polynomial.aeval ξ P_U = ∑ m ∈ Finset.range (k + 1), (uC m : ℂ) * ξ ^ m := by
      dsimp [P_U]; rw [map_sum]
      refine Finset.sum_congr rfl fun m _ => by rw [Polynomial.aeval_monomial, eq_intCast]
    have hev_V : Polynomial.aeval ξ P_V = ∑ m ∈ Finset.range (k + 1), (vC m : ℂ) * ξ ^ m := by
      dsimp [P_V]; rw [map_sum]
      refine Finset.sum_congr rfl fun m _ => by rw [Polynomial.aeval_monomial, eq_intCast]
    rw [hev_U, hev_V, Finset.mul_sum, ← Finset.sum_add_distrib]
    unfold tauTaylor
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun j _ => k - j) ?_ ?_ ?_ ?_
    · intro j hj; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
    · intro j1 hj1 j2 hj2 heq
      have h1 := Finset.mem_range.mp hj1
      have h2 := Finset.mem_range.mp hj2
      omega
    · intro m hm
      have hm_le : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      exact ⟨k - m, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j hj
      have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      set m : ℕ := k - j
      have hm_mem : m ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
      have hkm : k - m = j := by omega
      have hfm : (uC m : ℂ) + (vC m : ℂ) * Complex.I =
          ((4 : ℕ) : ℂ) ^ (K - m) * (k.choose j : ℂ) *
            (((1 + 2 * pt.1 : ℤ) : ℂ) + ((-2 * pt.2 : ℤ) : ℂ) * Complex.I) ^ m *
            ((D : ℂ) * ∑ r ∈ Finset.range (s + 1),
              ((powSeries (gSeries b) j r : ℚ) : ℂ) *
                ((powSeries (uSeries w) l (s - r) : ℚ) : ℂ)) := by
        simp only [uC, vC, hm_mem, ↓reduceDIte]
        rw [← hkm]
        exact hf m hm_mem
      have hLHS_rhs : (uC m : ℂ) * ξ ^ m + Complex.I * ((vC m : ℂ) * ξ ^ m) =
          ((uC m : ℂ) + (vC m : ℂ) * Complex.I) * ξ ^ m := by ring
      rw [hLHS_rhs, hfm]
      have h4split : ((4 : ℕ) : ℂ) ^ K * (zetaShift pt ξ) ^ m =
          ((4 : ℕ) : ℂ) ^ (K - m) *
            ((((1 + 2 * pt.1 : ℤ) : ℂ) + ((-2 * pt.2 : ℤ) : ℂ) * Complex.I) ^ m * ξ ^ m) := by
        have hK : K = (K - m) + m := by omega
        have h1 : ((4 : ℕ) : ℂ) ^ K = ((4 : ℕ) : ℂ) ^ (K - m) * ((4 : ℕ) : ℂ) ^ m := by
          conv_lhs => rw [hK, pow_add]
        have hbase : ((4 : ℕ) : ℂ) * zetaShift pt ξ =
            (((1 + 2 * pt.1 : ℤ) : ℂ) + ((-2 * pt.2 : ℤ) : ℂ) * Complex.I) * ξ := by
          unfold zetaShift; push_cast; ring
        rw [h1, mul_assoc, ← mul_pow, hbase, mul_pow]
      calc ((4 : ℕ) : ℂ) ^ K * (D : ℂ) *
            ((k.choose j : ℂ) * zetaShift pt ξ ^ m *
              ∑ r ∈ Finset.range (s + 1),
                ((powSeries (gSeries b) j r : ℚ) : ℂ) * ((powSeries (uSeries w) l (s - r) : ℚ) : ℂ))
          = (k.choose j : ℂ) * (((4 : ℕ) : ℂ) ^ K * zetaShift pt ξ ^ m) *
              ((D : ℂ) * ∑ r ∈ Finset.range (s + 1),
                ((powSeries (gSeries b) j r : ℚ) : ℂ) * ((powSeries (uSeries w) l (s - r) : ℚ) : ℂ)) := by ring
        _ = ((4 : ℕ) : ℂ) ^ (K - m) * (k.choose j : ℂ) *
              (((1 + 2 * pt.1 : ℤ) : ℂ) + ((-2 * pt.2 : ℤ) : ℂ) * Complex.I) ^ m *
              ((D : ℂ) * ∑ r ∈ Finset.range (s + 1),
                ((powSeries (gSeries b) j r : ℚ) : ℂ) * ((powSeries (uSeries w) l (s - r) : ℚ) : ℂ)) *
              ξ ^ m := by rw [h4split]; ring
  · refine (Finset.sum_le_sum fun m hm => ?_).trans hnorm_sum
    have hm_le : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [hPU_coeff m, if_pos hm_le]
    have h1 := Complex.abs_re_le_norm ((uC m : ℂ) + (vC m : ℂ) * Complex.I)
    have h2 : ((uC m : ℂ) + (vC m : ℂ) * Complex.I).re = (uC m : ℝ) := by
      simp [Complex.add_re, Complex.mul_re]
    rwa [h2] at h1
  · refine (Finset.sum_le_sum fun m hm => ?_).trans hnorm_sum
    have hm_le : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [hPV_coeff m, if_pos hm_le]
    have h1 := Complex.abs_im_le_norm ((uC m : ℂ) + (vC m : ℂ) * Complex.I)
    have h2 : ((uC m : ℂ) + (vC m : ℂ) * Complex.I).im = (vC m : ℝ) := by
      simp [Complex.add_im, Complex.mul_im]
    rwa [h2] at h1

private lemma pow_reduce_mod_poly {q : Polynomial ℤ} {ξ : ℂ}
    (hd : 1 ≤ q.natDegree) (hξ : Polynomial.aeval ξ q = 0) :
    ∀ (k : ℕ) (j : Fin q.natDegree),
      ∃ B : Fin q.natDegree → ℤ,
        ((q.leadingCoeff : ℤ) : ℂ) ^ k * ξ ^ (k + j.1) =
          ∑ r : Fin q.natDegree, (B r : ℂ) * ξ ^ r.1 ∧
        (∑ r : Fin q.natDegree, |(B r : ℝ)|) ≤
          (∑ i ∈ Finset.range (q.natDegree + 1), |(q.coeff i : ℝ)|) ^ k := by
  let d : ℕ := q.natDegree
  have hd_d : 1 ≤ d := hd
  set q1 : ℝ := ∑ i ∈ Finset.range (d + 1), |(q.coeff i : ℝ)|
  have hq1_nn : 0 ≤ q1 := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hlead_le : |(q.leadingCoeff : ℝ)| ≤ q1 := by
    rw [Polynomial.leadingCoeff]
    exact Finset.single_le_sum (f := fun i => |(q.coeff i : ℝ)|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_self d))
  have hrest_le : (∑ i : Fin d, |(q.coeff i.1 : ℝ)|) ≤ q1 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => |(q.coeff i : ℝ)|) d]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ d))
      (fun _ _ _ => abs_nonneg _)
  have hξ_deg : ((q.leadingCoeff : ℤ) : ℂ) * ξ ^ d =
      -(∑ i : Fin d, ((q.coeff i.1 : ℤ) : ℂ) * ξ ^ i.1) := by
    have hsum := Polynomial.aeval_eq_sum_range (p := q) ξ
    rw [hξ] at hsum
    have hsplit : ∑ i ∈ Finset.range (d + 1), q.coeff i • ξ ^ i =
        (∑ i ∈ Finset.range d, q.coeff i • ξ ^ i) + q.coeff d • ξ ^ d :=
      Finset.sum_range_succ _ d
    rw [hsplit] at hsum
    have hfin : ∑ i ∈ Finset.range d, q.coeff i • ξ ^ i =
        ∑ i : Fin d, ((q.coeff i.1 : ℤ) : ℂ) * ξ ^ i.1 := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => by simp [zsmul_eq_mul]
    rw [hfin] at hsum
    rw [Polynomial.leadingCoeff]
    have hlast : q.coeff d • ξ ^ d = ((q.coeff d : ℤ) : ℂ) * ξ ^ d := by simp [zsmul_eq_mul]
    rw [hlast] at hsum
    linear_combination -hsum
  intro k
  induction k with
  | zero =>
    intro j
    refine ⟨fun r => if r = j then 1 else 0, ?_, ?_⟩
    · simp only [pow_zero, zero_add, one_mul, apply_ite Int.cast, Int.cast_one, Int.cast_zero,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · simp only [pow_zero, apply_ite Int.cast, Int.cast_one, Int.cast_zero, apply_ite abs,
        abs_one, abs_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, le_refl]
  | succ k ih =>
    intro j
    obtain ⟨B, hB_eq, hB_l1⟩ := ih j
    let last : Fin d := ⟨d - 1, by omega⟩
    let B' : Fin d → ℤ := fun i =>
      (if h : 0 < i.1 then q.leadingCoeff * B ⟨i.1 - 1, by omega⟩ else 0) -
        B last * q.coeff i.1
    refine ⟨B', ?_, ?_⟩
    · have hstep : ((q.leadingCoeff : ℤ) : ℂ) ^ (k + 1) * ξ ^ (k + 1 + j.1) =
          ((q.leadingCoeff : ℤ) : ℂ) * ξ * (∑ r : Fin d, (B r : ℂ) * ξ ^ r.1) := by
        rw [← hB_eq, pow_succ, show k + 1 + j.1 = (k + j.1) + 1 by omega, pow_succ]
        ring
      rw [hstep, Finset.mul_sum]
      have hsplit_r : ∑ r : Fin d, ((q.leadingCoeff : ℤ) : ℂ) * ξ * ((B r : ℂ) * ξ ^ r.1) =
          (∑ r ∈ Finset.univ.erase last,
            ((q.leadingCoeff : ℤ) : ℂ) * (B r : ℂ) * ξ ^ (r.1 + 1)) +
          (B last : ℂ) * (((q.leadingCoeff : ℤ) : ℂ) * ξ ^ d) := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ last)]
        congr 1
        · refine Finset.sum_congr rfl fun r _ => by rw [pow_succ]; ring
        · have hd_eq : last.1 + 1 = d := by dsimp [last]; omega
          have hpow : ξ ^ d = ξ ^ last.1 * ξ := by conv_lhs => rw [← hd_eq]; rw [pow_succ]
          rw [hpow]; ring
      rw [hsplit_r, hξ_deg, mul_neg, Finset.mul_sum]
      have hshift : ∑ r ∈ Finset.univ.erase last,
            ((q.leadingCoeff : ℤ) : ℂ) * (B r : ℂ) * ξ ^ (r.1 + 1) =
          ∑ i : Fin d,
            ((if h : 0 < i.1 then q.leadingCoeff * B ⟨i.1 - 1, by omega⟩ else 0 : ℤ) : ℂ) * ξ ^ i.1 := by
        have hfilt : ∑ i : Fin d,
            ((if h : 0 < i.1 then q.leadingCoeff * B ⟨i.1 - 1, by omega⟩ else 0 : ℤ) : ℂ) * ξ ^ i.1 =
          ∑ i ∈ Finset.univ.filter (fun i : Fin d => 0 < i.1),
            ((q.leadingCoeff : ℤ) : ℂ) * (B ⟨i.1 - 1, by omega⟩ : ℂ) * ξ ^ i.1 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => by
            split_ifs with hi
            · push_cast; ring
            · simp
        rw [hfilt]
        refine Finset.sum_bij (fun r hr => ⟨r.1 + 1, by
            have hne : r ≠ last := Finset.ne_of_mem_erase hr
            have : r.1 ≠ d - 1 := fun h => hne (Fin.ext h)
            omega⟩) ?_ ?_ ?_ ?_
        · intro r _; simp
        · intro r1 _ r2 _ heq; ext; have := congrArg Fin.val heq; dsimp at this; omega
        · intro i hi
          have hi0 : 0 < i.1 := (Finset.mem_filter.mp hi).2
          refine ⟨⟨i.1 - 1, by omega⟩, Finset.mem_erase.mpr ⟨fun h => by
            have := congrArg Fin.val h; dsimp [last] at this; omega, Finset.mem_univ _⟩, ?_⟩
          ext; dsimp; omega
        · intro r _
          simp only [Nat.add_sub_cancel, Fin.eta]
      rw [hshift, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [B']
      push_cast; ring
    · calc ∑ i : Fin d, |(B' i : ℝ)|
          ≤ ∑ i : Fin d,
              (|((if h : 0 < i.1 then q.leadingCoeff * B ⟨i.1 - 1, by omega⟩ else 0 : ℤ) : ℝ)| +
               |(B last : ℝ)| * |(q.coeff i.1 : ℝ)|) := by
            refine Finset.sum_le_sum fun i _ => ?_
            dsimp [B']
            push_cast
            have h1 := abs_sub
              ((if h : 0 < i.1 then q.leadingCoeff * B ⟨i.1 - 1, by omega⟩ else 0 : ℤ) : ℝ)
              ((B last : ℝ) * (q.coeff i.1 : ℝ))
            rwa [abs_mul] at h1
        _ = (∑ i : Fin d, |((if h : 0 < i.1 then q.leadingCoeff * B ⟨i.1 - 1, by omega⟩ else 0 : ℤ) : ℝ)|) +
            |(B last : ℝ)| * (∑ i : Fin d, |(q.coeff i.1 : ℝ)|) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ (∑ r ∈ Finset.univ.erase last, |(B r : ℝ)|) * q1 + |(B last : ℝ)| * q1 := by
            apply add_le_add
            · have hshift : ∑ i : Fin d,
                  |((if h : 0 < i.1 then q.leadingCoeff * B ⟨i.1 - 1, by omega⟩ else 0 : ℤ) : ℝ)| =
                ∑ r ∈ Finset.univ.erase last, |(q.leadingCoeff : ℝ)| * |(B r : ℝ)| := by
                have hfilt : ∑ i : Fin d,
                    |((if h : 0 < i.1 then q.leadingCoeff * B ⟨i.1 - 1, by omega⟩ else 0 : ℤ) : ℝ)| =
                  ∑ i ∈ Finset.univ.filter (fun i : Fin d => 0 < i.1),
                    |(q.leadingCoeff : ℝ)| * |(B ⟨i.1 - 1, by omega⟩ : ℝ)| := by
                  rw [Finset.sum_filter]
                  refine Finset.sum_congr rfl fun i _ => by
                    split_ifs with hi
                    · push_cast; rw [abs_mul]
                    · simp
                rw [hfilt]
                refine (Finset.sum_bij (fun r hr => ⟨r.1 + 1, by
                    have hne : r ≠ last := Finset.ne_of_mem_erase hr
                    have : r.1 ≠ d - 1 := fun h => hne (Fin.ext h)
                    omega⟩) ?_ ?_ ?_ ?_).symm
                · intro r _; simp
                · intro r1 _ r2 _ heq; ext; have := congrArg Fin.val heq; dsimp at this; omega
                · intro i hi
                  have hi0 : 0 < i.1 := (Finset.mem_filter.mp hi).2
                  refine ⟨⟨i.1 - 1, by omega⟩, Finset.mem_erase.mpr ⟨fun h => by
                    have := congrArg Fin.val h; dsimp [last] at this; omega, Finset.mem_univ _⟩, ?_⟩
                  ext; dsimp; omega
                · intro r _; simp only [Nat.add_sub_cancel, Fin.eta]
              rw [hshift, ← Finset.mul_sum, mul_comm]
              exact mul_le_mul_of_nonneg_left hlead_le (Finset.sum_nonneg fun _ _ => abs_nonneg _)
            · exact mul_le_mul_of_nonneg_left hrest_le (abs_nonneg _)
        _ = (∑ r : Fin d, |(B r : ℝ)|) * q1 := by
            rw [← add_mul, Finset.sum_erase_add _ _ (Finset.mem_univ last)]
        _ ≤ q1 ^ k * q1 := mul_le_mul_of_nonneg_right hB_l1 hq1_nn
        _ = q1 ^ (k + 1) := (pow_succ q1 k).symm

private lemma tauTaylor_reduced_gauss {q : Polynomial ℤ} {ξ : ℂ}
    (hd : 1 ≤ q.natDegree) (hξ : Polynomial.aeval ξ q = 0)
    {w b : ℕ → ℤ}
    (hw : ∀ m : ℕ, 1 ≤ m → |(w m : ℝ)| ≤ (12 : ℝ) ^ m)
    (hb : ∀ n : ℕ, |(b n : ℝ)| ≤ (12 : ℝ) ^ n)
    {K S D : ℕ}
    (hD_dvd : ∀ (k : ℕ) (m : Fin k → ℕ), k ≤ K → (∀ j, 1 ≤ m j) → (∑ j, m j) ≤ S → (∏ j, m j) ∣ D)
    (pt : ℤ × ℤ) {k l s : ℕ} (hk : k ≤ K) (hs : s ≤ S) (j₀ : Fin q.natDegree) :
    ∃ (U V : Fin q.natDegree → ℤ),
      ((q.leadingCoeff : ℤ) : ℂ) ^ K * ((4 : ℕ) : ℂ) ^ K * (D : ℂ) *
          (ξ ^ j₀.1 * tauTaylor w b (zetaShift pt ξ) k l s) =
        ∑ r : Fin q.natDegree, ((U r : ℂ) + (V r : ℂ) * Complex.I) * ξ ^ r.1 ∧
      ∀ r : Fin q.natDegree,
        |(U r : ℝ)| ≤ (∑ i ∈ Finset.range (q.natDegree + 1), |(q.coeff i : ℝ)|) ^ K *
          ((4 : ℝ) ^ K * (D : ℝ) * (((1 + 2 * ‖gaussPt pt‖) / 4 + 1 / 4) ^ k *
            (3 / 2 : ℝ) ^ l * ((s : ℝ) + 1) * (8 : ℝ) ^ s)) ∧
        |(V r : ℝ)| ≤ (∑ i ∈ Finset.range (q.natDegree + 1), |(q.coeff i : ℝ)|) ^ K *
          ((4 : ℝ) ^ K * (D : ℝ) * (((1 + 2 * ‖gaussPt pt‖) / 4 + 1 / 4) ^ k *
            (3 / 2 : ℝ) ^ l * ((s : ℝ) + 1) * (8 : ℝ) ^ s)) := by
  let d : ℕ := q.natDegree
  set q1 : ℝ := ∑ i ∈ Finset.range (d + 1), |(q.coeff i : ℝ)|
  have hq1_nn : 0 ≤ q1 := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hlead_le : |(q.leadingCoeff : ℝ)| ≤ q1 := by
    rw [Polynomial.leadingCoeff]
    exact Finset.single_le_sum (f := fun i => |(q.coeff i : ℝ)|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_self d))
  obtain ⟨P_U, P_V, hPU_deg, hPV_deg, hP_eval, hPU_l1, hPV_l1⟩ :=
    tauTaylor_poly_decomp hw hb hD_dvd pt hk hs
  have hred : ∀ m : ℕ, ∃ B : Fin d → ℤ,
      ((q.leadingCoeff : ℤ) : ℂ) ^ m * ξ ^ (m + j₀.1) = ∑ r : Fin d, (B r : ℂ) * ξ ^ r.1 ∧
      (∑ r : Fin d, |(B r : ℝ)|) ≤ q1 ^ m := fun m => pow_reduce_mod_poly hd hξ m j₀
  classical
  choose B hB_eq hB_l1 using hred
  let U : Fin d → ℤ := fun r =>
    ∑ m ∈ Finset.range (k + 1), P_U.coeff m * (q.leadingCoeff ^ (K - m) * B m r)
  let V : Fin d → ℤ := fun r =>
    ∑ m ∈ Finset.range (k + 1), P_V.coeff m * (q.leadingCoeff ^ (K - m) * B m r)
  have hpow_ad : ∀ m ∈ Finset.range (k + 1),
      ((q.leadingCoeff : ℤ) : ℂ) ^ K * ξ ^ (m + j₀.1) =
        ∑ r : Fin d, ((q.leadingCoeff ^ (K - m) * B m r : ℤ) : ℂ) * ξ ^ r.1 := by
    intro m hm
    have hm_le : m ≤ K := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) hk
    have hK : K = (K - m) + m := by omega
    calc ((q.leadingCoeff : ℤ) : ℂ) ^ K * ξ ^ (m + j₀.1)
        = ((q.leadingCoeff : ℤ) : ℂ) ^ (K - m) * (((q.leadingCoeff : ℤ) : ℂ) ^ m * ξ ^ (m + j₀.1)) := by
          conv_lhs => rw [hK, pow_add]; rw [mul_assoc]
      _ = ((q.leadingCoeff : ℤ) : ℂ) ^ (K - m) * (∑ r : Fin d, (B m r : ℂ) * ξ ^ r.1) := by
          rw [hB_eq m]
      _ = ∑ r : Fin d, ((q.leadingCoeff ^ (K - m) * B m r : ℤ) : ℂ) * ξ ^ r.1 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by push_cast; ring
  have hPU_ev : Polynomial.aeval ξ P_U = ∑ m ∈ Finset.range (k + 1), ((P_U.coeff m : ℤ) : ℂ) * ξ ^ m := by
    rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hPU_deg)]
    refine Finset.sum_congr rfl fun m _ => by simp [zsmul_eq_mul]
  have hPV_ev : Polynomial.aeval ξ P_V = ∑ m ∈ Finset.range (k + 1), ((P_V.coeff m : ℤ) : ℂ) * ξ ^ m := by
    rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hPV_deg)]
    refine Finset.sum_congr rfl fun m _ => by simp [zsmul_eq_mul]
  refine ⟨U, V, ?_, ?_⟩
  · have h1 : ((q.leadingCoeff : ℤ) : ℂ) ^ K * ((4 : ℕ) : ℂ) ^ K * (D : ℂ) *
        (ξ ^ j₀.1 * tauTaylor w b (zetaShift pt ξ) k l s) =
        ((q.leadingCoeff : ℤ) : ℂ) ^ K * ξ ^ j₀.1 *
          (Polynomial.aeval ξ P_U + Complex.I * Polynomial.aeval ξ P_V) := by
      rw [← hP_eval ξ]; ring
    rw [h1, hPU_ev, hPV_ev, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    have hstep : ∑ m ∈ Finset.range (k + 1),
          ((q.leadingCoeff : ℤ) : ℂ) ^ K * ξ ^ j₀.1 *
            (((P_U.coeff m : ℤ) : ℂ) * ξ ^ m + Complex.I * (((P_V.coeff m : ℤ) : ℂ) * ξ ^ m)) =
        ∑ m ∈ Finset.range (k + 1),
          (((P_U.coeff m : ℤ) : ℂ) + ((P_V.coeff m : ℤ) : ℂ) * Complex.I) *
            ∑ r : Fin d, ((q.leadingCoeff ^ (K - m) * B m r : ℤ) : ℂ) * ξ ^ r.1 := by
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [← hpow_ad m hm, pow_add]; ring
    rw [hstep]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp [U, V]
    push_cast
    rw [add_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => by push_cast; ring
  · intro r
    have hBm_le : ∀ m ∈ Finset.range (k + 1),
        |((q.leadingCoeff ^ (K - m) * B m r : ℤ) : ℝ)| ≤ q1 ^ K := by
      intro m hm
      have hm_le : m ≤ K := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) hk
      have hK : K = (K - m) + m := by omega
      push_cast
      rw [abs_mul, abs_pow]
      have hBr : |(B m r : ℝ)| ≤ q1 ^ m :=
        (Finset.single_le_sum (fun _ _ => abs_nonneg _) (Finset.mem_univ r)).trans (hB_l1 m)
      have hlp : |(q.leadingCoeff : ℝ)| ^ (K - m) ≤ q1 ^ (K - m) :=
        pow_le_pow_left₀ (abs_nonneg _) hlead_le (K - m)
      calc |(q.leadingCoeff : ℝ)| ^ (K - m) * |(B m r : ℝ)|
          ≤ q1 ^ (K - m) * q1 ^ m := mul_le_mul hlp hBr (abs_nonneg _) (pow_nonneg hq1_nn _)
        _ = q1 ^ K := by rw [← pow_add, ← hK]
    constructor
    · dsimp [U]; rw [Int.cast_sum]
      calc |∑ m ∈ Finset.range (k + 1), ((P_U.coeff m * (q.leadingCoeff ^ (K - m) * B m r) : ℤ) : ℝ)|
          ≤ ∑ m ∈ Finset.range (k + 1), |(P_U.coeff m : ℝ)| * q1 ^ K := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
            rw [Int.cast_mul, abs_mul]
            exact mul_le_mul_of_nonneg_left (hBm_le m hm) (abs_nonneg _)
        _ = q1 ^ K * (∑ m ∈ Finset.range (k + 1), |(P_U.coeff m : ℝ)|) := by
            rw [← Finset.sum_mul, mul_comm]
        _ ≤ q1 ^ K * ((4 : ℝ) ^ K * (D : ℝ) * (((1 + 2 * ‖gaussPt pt‖) / 4 + 1 / 4) ^ k *
              (3 / 2 : ℝ) ^ l * ((s : ℝ) + 1) * (8 : ℝ) ^ s)) :=
            mul_le_mul_of_nonneg_left hPU_l1 (pow_nonneg hq1_nn K)
    · dsimp [V]; rw [Int.cast_sum]
      calc |∑ m ∈ Finset.range (k + 1), ((P_V.coeff m * (q.leadingCoeff ^ (K - m) * B m r) : ℤ) : ℝ)|
          ≤ ∑ m ∈ Finset.range (k + 1), |(P_V.coeff m : ℝ)| * q1 ^ K := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
            rw [Int.cast_mul, abs_mul]
            exact mul_le_mul_of_nonneg_left (hBm_le m hm) (abs_nonneg _)
        _ = q1 ^ K * (∑ m ∈ Finset.range (k + 1), |(P_V.coeff m : ℝ)|) := by
            rw [← Finset.sum_mul, mul_comm]
        _ ≤ q1 ^ K * ((4 : ℝ) ^ K * (D : ℝ) * (((1 + 2 * ‖gaussPt pt‖) / 4 + 1 / 4) ^ k *
              (3 / 2 : ℝ) ^ l * ((s : ℝ) + 1) * (8 : ℝ) ^ s)) :=
            mul_le_mul_of_nonneg_left hPV_l1 (pow_nonneg hq1_nn K)

private lemma l1_C_mul_X_pow_mul (a : ℤ) (j : ℕ) (P : Polynomial ℤ) {M₁ M₂ : ℕ}
    (hj : j ≤ M₁) (hP : P.natDegree ≤ M₂) :
    (Polynomial.C a * Polynomial.X ^ j * P).natDegree ≤ M₁ + M₂ ∧
    ∑ n ∈ Finset.range (M₁ + M₂ + 1), |((Polynomial.C a * Polynomial.X ^ j * P).coeff n : ℝ)| ≤
      |(a : ℝ)| * ∑ m ∈ Finset.range (M₂ + 1), |(P.coeff m : ℝ)| := by
  have hdeg : (Polynomial.C a * Polynomial.X ^ j * P).natDegree ≤ M₁ + M₂ := by
    refine (Polynomial.natDegree_mul_le).trans ?_
    have h1 : (Polynomial.C a * Polynomial.X ^ j).natDegree ≤ M₁ := by
      refine (Polynomial.natDegree_C_mul_le a (Polynomial.X ^ j)).trans ?_
      rw [Polynomial.natDegree_X_pow]; exact hj
    omega
  refine ⟨hdeg, ?_⟩
  have hcoeff : ∀ n : ℕ, (Polynomial.C a * Polynomial.X ^ j * P).coeff n =
      if j ≤ n then a * P.coeff (n - j) else 0 := by
    intro n
    rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    split_ifs <;> simp
  calc ∑ n ∈ Finset.range (M₁ + M₂ + 1), |((Polynomial.C a * Polynomial.X ^ j * P).coeff n : ℝ)|
      = ∑ n ∈ (Finset.range (M₁ + M₂ + 1)).filter (fun n => j ≤ n),
          |(a : ℝ)| * |(P.coeff (n - j) : ℝ)| := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [hcoeff n]
        split_ifs with hn
        · push_cast; rw [abs_mul]
        · simp
    _ = ∑ m ∈ ((Finset.range (M₁ + M₂ + 1)).filter (fun n => j ≤ n)).image (fun n => n - j),
          |(a : ℝ)| * |(P.coeff m : ℝ)| := by
        rw [Finset.sum_image]
        intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
        dsimp only at hxy
        omega
    _ ≤ ∑ m ∈ Finset.range (M₁ + M₂ + 1), |(a : ℝ)| * |(P.coeff m : ℝ)| := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
        omega
    _ = ∑ m ∈ Finset.range (M₂ + 1), |(a : ℝ)| * |(P.coeff m : ℝ)| := by
        refine (Finset.sum_subset (Finset.range_mono (by omega)) ?_).symm
        intro m _ hm
        have hlt : P.natDegree < m := by
          have := Finset.mem_range.not.mp hm; omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]; simp
    _ = |(a : ℝ)| * ∑ m ∈ Finset.range (M₂ + 1), |(P.coeff m : ℝ)| := by
        rw [Finset.mul_sum]

end AlgebraicTau



section RootMeasure

private lemma exp_bound_pos_nat {x : ℝ} {n : ℕ} (hn : 1 ≤ n) (hx : x ≤ (271 / 100 : ℝ) ^ n) :
    x ≤ Real.exp (n : ℝ) := by
  have h1 : (271 / 100 : ℝ) ^ n < Real.exp (n : ℝ) := by
    rw [show (n : ℝ) = (n : ℝ) * 1 by ring, Real.exp_nat_mul]
    exact pow_lt_pow_left₀ exp_one_gt_271 (by norm_num) (by omega)
  linarith

set_option maxHeartbeats 1600000 in
private lemma root_measure_after_siegel
    {ω : ℝ} (hω_ge1 : 1 ≤ ω) (hω_le2 : ω ≤ 2)
    {E₀ E₁ E₂ : ℂ → ℂ} {w b : ℕ → ℤ}
    (hE₀_diff : Differentiable ℂ E₀) (hE₁_diff : Differentiable ℂ E₁) (hE₂_diff : Differentiable ℂ E₂)
    (hE₀_b : ∀ z : ℂ, ‖E₀ z‖ ≤ (10 : ℝ) ^ 6 * Real.exp (Real.pi * ‖z‖ ^ 2))
    (hE₁_b : ∀ z : ℂ, ‖E₁ z‖ ≤ (10 : ℝ) ^ 6 * Real.exp (Real.pi * ‖z‖ ^ 2))
    (hE₂_b : ∀ z : ℂ, ‖E₂ z‖ ≤ (10 : ℝ) ^ 6 * (1 + ‖z‖) * Real.exp (Real.pi * ‖z‖ ^ 2))
    (hw1 : w 1 = 1) (hw_b : ∀ m, 1 ≤ m → |(w m : ℝ)| ≤ (12 : ℝ) ^ m) (hb_b : ∀ n, |(b n : ℝ)| ≤ (12 : ℝ) ^ n)
    (hbridge : ∀ (K L S : ℕ) (c : Fin K × Fin L → ℂ) (a b₀ : ℤ) (e : ℝ),
      let G (z : ℂ) := ∑ k : Fin K, ∑ l : Fin L,
        c (k, l) * E₀ z ^ (K - k.1 + (L - l.1)) * E₂ z ^ k.1 * E₁ z ^ l.1
      1 ≤ K → 1 ≤ L → 1 ≤ S → 0 ≤ e →
      ((∀ s < S, ‖∑ k, ∑ l, c (k, l) * tauTaylor w b (zetaShift (a, b₀) ((Real.pi / ω : ℝ) : ℂ)) k.1 l.1 s‖ ≤ e) →
        ∀ s < S, ‖iteratedDeriv s G ((a : ℂ) + (b₀ : ℂ) * Complex.I)‖ / (s.factorial : ℝ) ≤
          e * ((10 : ℝ) ^ 6 * Real.exp (Real.pi * (‖(a : ℂ) + (b₀ : ℂ) * Complex.I‖ + 1) ^ 2)) ^ (K + L) * (100 : ℝ) ^ S) ∧
      ((∀ z : ℂ, ‖z - ((a : ℂ) + (b₀ : ℂ) * Complex.I)‖ ≤ 1 / 4 → ‖G z‖ ≤ e) →
        ∀ s < S, ‖∑ k, ∑ l, c (k, l) * tauTaylor w b (zetaShift (a, b₀) ((Real.pi / ω : ℝ) : ℂ)) k.1 l.1 s‖ ≤
          e * (100 : ℝ) ^ (K + L + S)))
    (hdisk_card : ∀ R : ℕ, 10 ≤ R →
      (27 / 10 : ℝ) * (R : ℝ) ^ 2 ≤ ((diskFinset R).card : ℝ) ∧
      ((diskFinset R).card : ℝ) ≤ (36 / 10 : ℝ) * (R : ℝ) ^ 2)
    (hhermite : ∀ (R₀ T : ℕ) (lam Rcirc eps Mmax : ℝ) (G : ℂ → ℂ),
      10 ≤ R₀ → 1 ≤ T → 1 < lam → lam ≤ 2 → 2 * (lam * (R₀ : ℝ) + 1) ≤ Rcirc →
      0 ≤ eps → 0 ≤ Mmax → Differentiable ℂ G →
      (∀ p ∈ diskFinset R₀, ∀ s < T,
        ‖iteratedDeriv s G ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)‖ / (s.factorial : ℝ) ≤ eps) →
      (∀ w : ℂ, ‖w‖ ≤ Rcirc → ‖G w‖ ≤ Mmax) →
      ∀ z : ℂ, ‖z‖ ≤ lam * (R₀ : ℝ) + 1 →
        ‖G z‖ ≤
          ((((lam * (R₀ : ℝ) + 1) ^ 4 + (R₀ : ℝ) ^ 4) / (Rcirc ^ 4 - (R₀ : ℝ) ^ 4)) ^
              (((diskFinset R₀).card * T : ℝ) / 4)) * Mmax +
            Real.exp ((Real.log (4 * (Rcirc + (R₀ : ℝ)) / (R₀ : ℝ)) + 4) *
              ((diskFinset R₀).card * T : ℝ)) * eps)
    {q : Polynomial ℤ} {ξ : ℂ} {Q R₀ K L S D : ℕ}
    (hq_irred : Irreducible q)
    (hd1 : 1 ≤ q.natDegree) (hd_max : q.natDegree ≤ 3 * 10 ^ 14)
    (hξ : Polynomial.aeval ξ q = 0)
    (hξ_norm : ‖ξ‖ ≤ 5) (hξ_ne : ξ ≠ 0)
    (hQ_ge : 10 ^ 40 ≤ Q)
    (hM_le_expQ : (toC q).mahlerMeasure ≤ Real.exp (Q : ℝ))
    (hdiff_exp : ‖((Real.pi / ω : ℝ) : ℂ) - ξ‖ < Real.exp (-(7999 * (10 : ℝ) ^ 6) * (q.natDegree : ℝ) ^ 2 * (Q : ℝ)))
    (hR₀_ge10 : 10 ≤ R₀) (hR₀_sq_lo : 700 * (q.natDegree : ℝ) ≤ (R₀ : ℝ) ^ 2)
    (hK_eq : K = 310000 * q.natDegree)
    (hL_eq : L = 110 * q.natDegree * Q)
    (hS_eq : S = 3000 * q.natDegree * Q)
    (hD1 : 1 ≤ D)
    (hD_dvd : ∀ (k : ℕ) (m : Fin k → ℕ), k ≤ K → (∀ j, 1 ≤ m j) → (∑ j, m j) ≤ S → (∏ j, m j) ∣ D)
    (hD_le_exp : (D : ℝ) ≤ Real.exp (177000 * (q.natDegree : ℝ) * (Q : ℝ)))
    (y : Fin K × Fin L × Fin q.natDegree → ℤ)
    (hy_ne : y ≠ 0)
    (hy_abs : ∀ idx, |(y idx : ℝ)| ≤ Real.exp (496115 * (q.natDegree : ℝ) * (Q : ℝ)))
    (hvan_R0 : ∀ pt ∈ diskFinset R₀, ∀ s < S,
      ∑ k : Fin K, ∑ l : Fin L,
        (∑ j : Fin q.natDegree, (y (k, l, j) : ℂ) * ξ ^ j.1) *
          tauTaylor w b (zetaShift pt ξ) k.1 l.1 s = 0) :
    False := by
  let d : ℕ := q.natDegree
  change 1 ≤ d at hd1
  change d ≤ 3 * 10 ^ 14 at hd_max
  change ‖((Real.pi / ω : ℝ) : ℂ) - ξ‖ < Real.exp (-(7999 * (10 : ℝ) ^ 6) * (d : ℝ) ^ 2 * (Q : ℝ)) at hdiff_exp
  change 700 * (d : ℝ) ≤ (R₀ : ℝ) ^ 2 at hR₀_sq_lo
  change K = 310000 * d at hK_eq
  change L = 110 * d * Q at hL_eq
  change S = 3000 * d * Q at hS_eq
  change (D : ℝ) ≤ Real.exp (177000 * (d : ℝ) * (Q : ℝ)) at hD_le_exp
  change ∀ idx : Fin K × Fin L × Fin d, |(y idx : ℝ)| ≤ Real.exp (496115 * (d : ℝ) * (Q : ℝ)) at hy_abs
  change ∀ pt ∈ diskFinset R₀, ∀ s < S,
    ∑ k : Fin K, ∑ l : Fin L, (∑ j : Fin d, (y (k, l, j) : ℂ) * ξ ^ j.1) * tauTaylor w b (zetaShift pt ξ) k.1 l.1 s = 0 at hvan_R0
  set θ : ℝ := Real.pi / ω
  have hω_pos : 0 < ω := by linarith
  have hθ_lo : 3 / 2 < θ := by
    have hpi3 : (3 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
    dsimp [θ]; rw [div_lt_div_iff₀ (by norm_num) hω_pos]; nlinarith
  have hθ_hi : θ < 4 := by
    have hpi4 : Real.pi < 4 := by linarith [Real.pi_lt_d2]
    dsimp [θ]; rw [div_lt_iff₀ hω_pos]; nlinarith
  have hd_r_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  have hd_r_le : (d : ℝ) ≤ 3 * (10 : ℝ) ^ 14 := by exact_mod_cast hd_max
  have hQ_r : (10 : ℝ) ^ 40 ≤ (Q : ℝ) := by exact_mod_cast hQ_ge
  have hd2_ge_d : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith only [hd_r_ge1]
  have hdQ_pos : 0 < (d : ℝ) * (Q : ℝ) := by positivity
  have hK1 : 1 ≤ K := by omega
  have hL1 : 1 ≤ L := by rw [hL_eq]; exact Nat.mul_pos (Nat.mul_pos (by omega) hd1) (by omega)
  have hS1 : 1 ≤ S := by rw [hS_eq]; exact Nat.mul_pos (Nat.mul_pos (by omega) hd1) (by omega)
  have hK_r : (K : ℝ) = 310000 * (d : ℝ) := by rw [hK_eq]; push_cast; ring
  have hL_r : (L : ℝ) = 110 * (d : ℝ) * (Q : ℝ) := by rw [hL_eq]; push_cast; ring
  have hS_r : (S : ℝ) = 3000 * (d : ℝ) * (Q : ℝ) := by rw [hS_eq]; push_cast; ring
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD1
  let c : Fin K × Fin L → ℂ := fun kl =>
    ∑ j : Fin d, (y (kl.1, kl.2, j) : ℂ) * ξ ^ j.1
  have hc_ne : c ≠ 0 := by
    intro h0
    apply hy_ne
    funext ⟨k, l, j⟩
    have hkl : c (k, l) = 0 := congrFun h0 (k, l)
    let j' : Fin d := j
    let Pkl : Polynomial ℤ := ∑ j' : Fin d, Polynomial.monomial j'.1 (y (k, l, j'))
    have hPkl_eval : Polynomial.aeval ξ Pkl = 0 := by
      dsimp [Pkl]; rw [map_sum]
      simpa [c, Polynomial.aeval_monomial, eq_intCast] using hkl
    have hPkl_deg : Pkl.natDegree < d := by
      have hle : Pkl.natDegree ≤ d - 1 := by
        apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
        intro n hn; dsimp [Pkl]; rw [Polynomial.finsetSum_coeff]
        refine Finset.sum_eq_zero fun j' _ => by rw [Polynomial.coeff_monomial, if_neg (by omega)]
      omega
    have hPkl_zero : Pkl = 0 := eq_zero_of_aeval_eq_zero hq_irred (by omega) hξ hPkl_eval hPkl_deg
    have hcoeff : Pkl.coeff j'.1 = y (k, l, j') := by
      dsimp [Pkl]; rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j']
      · simp
      · intro j'' _ hne; rw [Polynomial.coeff_monomial, if_neg (fun h => hne (Fin.ext h))]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ j'))
    change y (k, l, j') = 0
    rw [← hcoeff, hPkl_zero, Polynomial.coeff_zero]
  have hc_norm : ∀ kl : Fin K × Fin L, ‖c kl‖ ≤ Real.exp (496116 * (d : ℝ) * (Q : ℝ)) := by
    intro kl
    have h5e : (5 : ℝ) ≤ Real.exp 2 := exp_bound_pos_nat (n := 2) (by omega) (by norm_num)
    have h5d : (5 : ℝ) ^ d ≤ Real.exp (2 * (d : ℝ)) := by
      calc (5 : ℝ) ^ d ≤ (Real.exp 2) ^ d := pow_le_pow_left₀ (by norm_num) h5e d
        _ = Real.exp (2 * (d : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
    have hd_exp : (d : ℝ) ≤ Real.exp (d : ℝ) := by linarith [Real.add_one_le_exp (d : ℝ)]
    have h3d : (d : ℝ) * (5 : ℝ) ^ d ≤ Real.exp ((d : ℝ) * (Q : ℝ)) := by
      calc (d : ℝ) * (5 : ℝ) ^ d ≤ Real.exp (d : ℝ) * Real.exp (2 * (d : ℝ)) :=
            mul_le_mul hd_exp h5d (by positivity) (Real.exp_pos _).le
        _ = Real.exp (3 * (d : ℝ)) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp ((d : ℝ) * (Q : ℝ)) := Real.exp_le_exp.mpr (by nlinarith only [hd_r_ge1, hQ_r])
    dsimp [c]
    calc ‖∑ j : Fin d, (y (kl.1, kl.2, j) : ℂ) * ξ ^ j.1‖
        ≤ ∑ _j : Fin d, (Real.exp (496115 * (d : ℝ) * (Q : ℝ)) * (5 : ℝ) ^ d) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [norm_mul, Complex.norm_intCast, norm_pow]
          have hξp : ‖ξ‖ ^ j.1 ≤ (5 : ℝ) ^ d :=
            (pow_le_pow_left₀ (norm_nonneg ξ) hξ_norm j.1).trans
              (pow_le_pow_right₀ (by norm_num) j.isLt.le)
          exact mul_le_mul (hy_abs (kl.1, kl.2, j)) hξp (by positivity) (Real.exp_pos _).le
      _ = ((d : ℝ) * (5 : ℝ) ^ d) * Real.exp (496115 * (d : ℝ) * (Q : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ Real.exp ((d : ℝ) * (Q : ℝ)) * Real.exp (496115 * (d : ℝ) * (Q : ℝ)) :=
          mul_le_mul_of_nonneg_right h3d (Real.exp_pos _).le
      _ = Real.exp (496116 * (d : ℝ) * (Q : ℝ)) := by rw [← Real.exp_add]; ring_nf
  have h32_L : (3 / 2 : ℝ) ^ L ≤ Real.exp (110 * (d : ℝ) * (Q : ℝ)) := by
    have h1 : (3 / 2 : ℝ) ≤ Real.exp 1 := by linarith [exp_one_gt_271]
    calc (3 / 2 : ℝ) ^ L ≤ (Real.exp 1) ^ L := pow_le_pow_left₀ (by norm_num) h1 L
      _ = Real.exp ((L : ℝ) * 1) := (Real.exp_nat_mul 1 L).symm
      _ = Real.exp (110 * (d : ℝ) * (Q : ℝ)) := by rw [hL_r]; ring_nf
  have h8_S : (8 : ℝ) ^ S ≤ Real.exp (9000 * (d : ℝ) * (Q : ℝ)) := by
    have h1 : (8 : ℝ) ≤ Real.exp 3 := exp_bound_pos_nat (n := 3) (by omega) (by norm_num)
    calc (8 : ℝ) ^ S ≤ (Real.exp 3) ^ S := pow_le_pow_left₀ (by norm_num) h1 S
      _ = Real.exp ((S : ℝ) * 3) := (Real.exp_nat_mul 3 S).symm
      _ = Real.exp (9000 * (d : ℝ) * (Q : ℝ)) := by rw [hS_r]; ring_nf
  have h100_le : (100 : ℝ) ≤ Real.exp 5 := exp_bound_pos_nat (n := 5) (by omega) (by norm_num)
  have h10_6_le : (10 : ℝ) ^ 6 ≤ Real.exp 14 := exp_bound_pos_nat (n := 14) (by omega) (by norm_num)
  have hKLd_exp : ((K * L * d : ℕ) : ℝ) ≤ Real.exp ((d : ℝ) * (Q : ℝ)) := by
    have h1 : ((K * L * d : ℕ) : ℝ) = 34100000 * (d : ℝ) ^ 3 * (Q : ℝ) := by
      push_cast; rw [hK_r, hL_r]; ring
    have h2 : 1 + ((d : ℝ) * (Q : ℝ)) + ((d : ℝ) * (Q : ℝ)) ^ 2 / 2 ≤ Real.exp ((d : ℝ) * (Q : ℝ)) :=
      Real.quadratic_le_exp_of_nonneg hdQ_pos.le
    have hd3 : 34100000 * (d : ℝ) ^ 3 ≤ ((d : ℝ) ^ 2 * (Q : ℝ)) / 2 := by
      have hd_le_Q : 68200000 * (d : ℝ) ≤ (Q : ℝ) := by nlinarith only [hd_r_le, hQ_r]
      nlinarith only [hd_le_Q, hd_r_ge1]
    rw [h1]; nlinarith only [h2, hd3, hQ_r, hd_r_ge1]
  have hS_exp : (S : ℝ) ≤ Real.exp ((d : ℝ) * (Q : ℝ)) := by
    have h2 : 1 + ((d : ℝ) * (Q : ℝ)) + ((d : ℝ) * (Q : ℝ)) ^ 2 / 2 ≤ Real.exp ((d : ℝ) * (Q : ℝ)) :=
      Real.quadratic_le_exp_of_nonneg hdQ_pos.le
    have h6k : (6000 : ℝ) ≤ (d : ℝ) * (Q : ℝ) := by nlinarith only [hd_r_ge1, hQ_r]
    have hsq : 6000 * ((d : ℝ) * (Q : ℝ)) ≤ ((d : ℝ) * (Q : ℝ)) ^ 2 := by nlinarith only [h6k, hdQ_pos]
    have hmul : 3000 * (d : ℝ) * (Q : ℝ) = 3000 * ((d : ℝ) * (Q : ℝ)) := by ring
    rw [hS_r, hmul]; linarith only [h2, hsq, hdQ_pos]
  let G : ℂ → ℂ := fun z =>
    ∑ k : Fin K, ∑ l : Fin L, c (k, l) *
      E₀ z ^ (K - k.1 + (L - l.1)) * E₂ z ^ k.1 * E₁ z ^ l.1
  have hG_diff : Differentiable ℂ G := by
    dsimp [G]
    refine Differentiable.fun_sum fun k _ => Differentiable.fun_sum fun l _ => ?_
    exact (((differentiable_const _).mul (hE₀_diff.pow _)).mul (hE₂_diff.pow _)).mul (hE₁_diff.pow _)
  have hLip : ∀ (pt : ℤ × ℤ) (s : ℕ), ‖gaussPt pt‖ ≤ (10 : ℝ) ^ 10 → s < S →
      ‖(∑ k : Fin K, ∑ l : Fin L, c (k, l) * tauTaylor w b (zetaShift pt (θ : ℂ)) k.1 l.1 s) -
       (∑ k : Fin K, ∑ l : Fin L, c (k, l) * tauTaylor w b (zetaShift pt ξ) k.1 l.1 s)‖ ≤
      Real.exp (-(7998 * (10 : ℝ) ^ 6) * (d : ℝ) ^ 2 * (Q : ℝ)) := by
    intro pt s hpt hs
    rw [← Finset.sum_sub_distrib]
    have hX1 : ‖zetaShift pt (θ : ℂ)‖ ≤ (10 : ℝ) ^ 11 := by
      have h1 := norm_zetaShift_le pt (θ : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at h1
      nlinarith only [h1, hpt, hθ_lo, hθ_hi]
    have hX2 : ‖zetaShift pt ξ‖ ≤ (10 : ℝ) ^ 11 := by
      have h1 := norm_zetaShift_le pt ξ
      nlinarith only [h1, hpt, hξ_norm, norm_nonneg ξ]
    have hXdiff : ‖zetaShift pt (θ : ℂ) - zetaShift pt ξ‖ ≤
        (10 : ℝ) ^ 11 * Real.exp (-(7999 * (10 : ℝ) ^ 6) * (d : ℝ) ^ 2 * (Q : ℝ)) := by
      rw [zetaShift_sub]
      have h1 := norm_zetaShift_le pt ((θ : ℂ) - ξ)
      calc ‖zetaShift pt ((θ : ℂ) - ξ)‖
          ≤ (1 + 2 * ‖gaussPt pt‖) / 4 * ‖(θ : ℂ) - ξ‖ := h1
        _ ≤ (10 : ℝ) ^ 11 * Real.exp (-(7999 * (10 : ℝ) ^ 6) * (d : ℝ) ^ 2 * (Q : ℝ)) :=
            mul_le_mul (by linarith) hdiff_exp.le (norm_nonneg _) (by positivity)
    have hR_K : ((10 : ℝ) ^ 11 + 1 / 4) ^ K ≤ Real.exp ((d : ℝ) * (Q : ℝ)) := by
      have hbase : (10 : ℝ) ^ 11 + 1 / 4 ≤ Real.exp 26 :=
        exp_bound_pos_nat (n := 26) (by omega) (by norm_num)
      calc ((10 : ℝ) ^ 11 + 1 / 4) ^ K ≤ (Real.exp 26) ^ K := pow_le_pow_left₀ (by norm_num) hbase K
        _ = Real.exp ((K : ℝ) * 26) := (Real.exp_nat_mul 26 K).symm
        _ ≤ Real.exp ((d : ℝ) * (Q : ℝ)) := by
            apply Real.exp_le_exp.mpr; rw [hK_r]; nlinarith only [hd_r_ge1, hQ_r]
    have hpre : ((K : ℝ) * (L : ℝ)) * ((K : ℝ) * ((s : ℝ) + 1) * (10 : ℝ) ^ 11) ≤
        Real.exp (3 * (d : ℝ) * (Q : ℝ)) := by
      have hs_le : (s : ℝ) + 1 ≤ (S : ℝ) := by exact_mod_cast hs
      have hK_le : (K : ℝ) ≤ Real.exp ((d : ℝ) * (Q : ℝ)) := by
        have := Real.add_one_le_exp ((d : ℝ) * (Q : ℝ))
        rw [hK_r]; nlinarith only [this, hd_r_ge1, hQ_r]
      have h10_11 : (10 : ℝ) ^ 11 * (K : ℝ) * (L : ℝ) ≤ Real.exp ((d : ℝ) * (Q : ℝ)) := by
        have h2 : 1 + ((d : ℝ) * (Q : ℝ)) + ((d : ℝ) * (Q : ℝ)) ^ 2 / 2 ≤ Real.exp ((d : ℝ) * (Q : ℝ)) :=
          Real.quadratic_le_exp_of_nonneg hdQ_pos.le
        rw [hK_r, hL_r]
        have hbd : (10 : ℝ) ^ 11 * (310000 * (d : ℝ)) * (110 * (d : ℝ) * (Q : ℝ)) ≤
            ((d : ℝ) * (Q : ℝ)) ^ 2 / 2 := by
          have : 682 * (10 : ℝ) ^ 16 ≤ (Q : ℝ) := by nlinarith only [hQ_r]
          nlinarith only [this, hd_r_ge1, hQ_r]
        nlinarith only [h2, hbd, hdQ_pos]
      calc ((K : ℝ) * (L : ℝ)) * ((K : ℝ) * ((s : ℝ) + 1) * (10 : ℝ) ^ 11)
          = ((10 : ℝ) ^ 11 * (K : ℝ) * (L : ℝ)) * (K : ℝ) * ((s : ℝ) + 1) := by ring
        _ ≤ Real.exp ((d : ℝ) * (Q : ℝ)) * Real.exp ((d : ℝ) * (Q : ℝ)) * Real.exp ((d : ℝ) * (Q : ℝ)) :=
            mul_le_mul (mul_le_mul h10_11 hK_le (by positivity) (Real.exp_pos _).le)
              (hs_le.trans hS_exp) (by positivity) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
        _ = Real.exp (3 * (d : ℝ) * (Q : ℝ)) := by simp only [← Real.exp_add]; ring_nf
    calc ‖∑ k : Fin K, (∑ l : Fin L, c (k, l) * tauTaylor w b (zetaShift pt (θ : ℂ)) k.1 l.1 s -
            ∑ l : Fin L, c (k, l) * tauTaylor w b (zetaShift pt ξ) k.1 l.1 s)‖
        ≤ ∑ _k : Fin K, ∑ _l : Fin L,
            (Real.exp (496116 * (d : ℝ) * (Q : ℝ)) *
              ((K : ℝ) * Real.exp ((d : ℝ) * (Q : ℝ)) * Real.exp (110 * (d : ℝ) * (Q : ℝ)) *
                ((s : ℝ) + 1) * Real.exp (9000 * (d : ℝ) * (Q : ℝ)) *
                ((10 : ℝ) ^ 11 * Real.exp (-(7999 * (10 : ℝ) ^ 6) * (d : ℝ) ^ 2 * (Q : ℝ))))) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
          rw [← Finset.sum_sub_distrib]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
          rw [← mul_sub, norm_mul]
          have hsub := norm_tauTaylor_sub_le hw_b hb_b (by norm_num : (1 : ℝ) ≤ (10 : ℝ) ^ 11)
            hX1 hX2 k.1 l.1 s
          have hsub' : ‖tauTaylor w b (zetaShift pt (θ : ℂ)) k.1 l.1 s -
              tauTaylor w b (zetaShift pt ξ) k.1 l.1 s‖ ≤
              (K : ℝ) * Real.exp ((d : ℝ) * (Q : ℝ)) * Real.exp (110 * (d : ℝ) * (Q : ℝ)) *
                ((s : ℝ) + 1) * Real.exp (9000 * (d : ℝ) * (Q : ℝ)) *
                ((10 : ℝ) ^ 11 * Real.exp (-(7999 * (10 : ℝ) ^ 6) * (d : ℝ) ^ 2 * (Q : ℝ))) := by
            refine hsub.trans ?_
            have hk_le : (k.1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast k.isLt.le
            have hRK' : ((10 : ℝ) ^ 11 + 1 / 4) ^ k.1 ≤ Real.exp ((d : ℝ) * (Q : ℝ)) :=
              (pow_le_pow_right₀ (by norm_num) k.isLt.le).trans hR_K
            have h32' : (3 / 2 : ℝ) ^ l.1 ≤ Real.exp (110 * (d : ℝ) * (Q : ℝ)) :=
              (pow_le_pow_right₀ (by norm_num) l.isLt.le).trans h32_L
            have h8s' : (8 : ℝ) ^ s ≤ Real.exp (9000 * (d : ℝ) * (Q : ℝ)) :=
              (pow_le_pow_right₀ (by norm_num) hs.le).trans h8_S
            exact mul_le_mul
              (mul_le_mul
                (mul_le_mul
                  (mul_le_mul (mul_le_mul hk_le hRK' (by positivity) (Nat.cast_nonneg _))
                    h32' (by positivity) (by positivity))
                  (le_refl ((s : ℝ) + 1)) (by positivity) (by positivity))
                h8s' (by positivity) (by positivity))
              hXdiff (norm_nonneg _) (by positivity)
          exact mul_le_mul (hc_norm (k, l)) hsub' (norm_nonneg _) (Real.exp_pos _).le
      _ = (((K : ℝ) * (L : ℝ)) * ((K : ℝ) * ((s : ℝ) + 1) * (10 : ℝ) ^ 11)) *
            (Real.exp (496116 * (d : ℝ) * (Q : ℝ)) * Real.exp ((d : ℝ) * (Q : ℝ)) *
              Real.exp (110 * (d : ℝ) * (Q : ℝ)) * Real.exp (9000 * (d : ℝ) * (Q : ℝ)) *
              Real.exp (-(7999 * (10 : ℝ) ^ 6) * (d : ℝ) ^ 2 * (Q : ℝ))) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ Real.exp (3 * (d : ℝ) * (Q : ℝ)) *
            (Real.exp (496116 * (d : ℝ) * (Q : ℝ)) * Real.exp ((d : ℝ) * (Q : ℝ)) *
              Real.exp (110 * (d : ℝ) * (Q : ℝ)) * Real.exp (9000 * (d : ℝ) * (Q : ℝ)) *
              Real.exp (-(7999 * (10 : ℝ) ^ 6) * (d : ℝ) ^ 2 * (Q : ℝ))) :=
          mul_le_mul_of_nonneg_right hpre (by positivity)
      _ ≤ Real.exp (-(7998 * (10 : ℝ) ^ 6) * (d : ℝ) ^ 2 * (Q : ℝ)) := by
          simp only [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          nlinarith only [hd2_ge_d, hdQ_pos]
  have hstep : ∀ R : ℕ, R₀ ≤ R → (diskFinset R).card < K →
      (∀ pt ∈ diskFinset R, ∀ s < S,
        ∑ k : Fin K, ∑ l : Fin L, c (k, l) * tauTaylor w b (zetaShift pt ξ) k.1 l.1 s = 0) →
      (∀ pt ∈ diskFinset (Nat.floor ((11 / 10 : ℝ) * (R : ℝ))), ∀ s < S,
        ∑ k : Fin K, ∑ l : Fin L, c (k, l) * tauTaylor w b (zetaShift pt ξ) k.1 l.1 s = 0) := by
    intro R hR_ge hR_lt hvan_R pt hpt s hs
    have hR_ge10 : 10 ≤ R := le_trans hR₀_ge10 hR_ge
    have hR_r_ge10 : (10 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge10
    have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith
    have hNR_bounds := hdisk_card R hR_ge10
    set N : ℕ := (diskFinset R).card
    have hN_ge_lo : 1890 * (d : ℝ) ≤ (N : ℝ) := by
      have hR0R : (R₀ : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge
      have hRsq : 700 * (d : ℝ) ≤ (R : ℝ) ^ 2 :=
        hR₀_sq_lo.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hR0R 2)
      nlinarith only [hNR_bounds.1, hRsq]
    have hN_le_K : (N : ℝ) ≤ (K : ℝ) := by exact_mod_cast hR_lt.le
    have hR_le_7e9 : (R : ℝ) ≤ 7 * (10 : ℝ) ^ 9 := by
      have h1 : (27 / 10 : ℝ) * (R : ℝ) ^ 2 ≤ 310000 * (3 * (10 : ℝ) ^ 14) := by
        have hK_ub : (K : ℝ) ≤ 310000 * (3 * (10 : ℝ) ^ 14) := by rw [hK_r]; linarith
        linarith [hNR_bounds.1, hN_le_K, hK_ub]
      nlinarith only [h1, hR_pos]
    have hR2_le_N : (R : ℝ) ^ 2 ≤ (10 / 27 : ℝ) * (N : ℝ) := by linarith [hNR_bounds.1]
    set eps_G : ℝ := Real.exp (-(7920 * (10 : ℝ) ^ 6) * (d : ℝ) ^ 2 * (Q : ℝ))
    have hG_deriv : ∀ p₁ ∈ diskFinset R, ∀ s₁ < S,
        ‖iteratedDeriv s₁ G (gaussPt p₁)‖ / (s₁.factorial : ℝ) ≤ eps_G := by
      intro p₁ hp₁ s₁ hs₁
      have hp₁_norm : ‖gaussPt p₁‖ ≤ (10 : ℝ) ^ 10 :=
        (norm_gaussPt_le_of_mem hp₁).trans (by linarith)
      have htrue_small : ∀ t < S,
          ‖∑ k : Fin K, ∑ l : Fin L, c (k, l) * tauTaylor w b (zetaShift p₁ (θ : ℂ)) k.1 l.1 t‖ ≤
            Real.exp (-(7998 * (10 : ℝ) ^ 6) * (d : ℝ) ^ 2 * (Q : ℝ)) := by
        intro t ht
        have h0 := hvan_R p₁ hp₁ t ht
        have hl := hLip p₁ t hp₁_norm ht
        rwa [h0, sub_zero] at hl
      have hb1 := (hbridge K L S c p₁.1 p₁.2
        (Real.exp (-(7998 * (10 : ℝ) ^ 6) * (d : ℝ) ^ 2 * (Q : ℝ)))
        hK1 hL1 hS1 (Real.exp_pos _).le).1 htrue_small s₁ hs₁
      refine hb1.trans ?_
      have hpi_ball : Real.pi * (‖gaussPt p₁‖ + 1) ^ 2 ≤ 2 * (N : ℝ) := by
        have hpi_le : Real.pi ≤ 315 / 100 := by linarith [Real.pi_lt_d2]
        have h1 : ‖gaussPt p₁‖ + 1 ≤ (11 / 10 : ℝ) * (R : ℝ) := by
          linarith [norm_gaussPt_le_of_mem hp₁, hR_r_ge10]
        have hsq : (‖gaussPt p₁‖ + 1) ^ 2 ≤ ((11 / 10 : ℝ) * (R : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
        have hsq2 : ((11 / 10 : ℝ) * (R : ℝ)) ^ 2 = (121 / 100 : ℝ) * (R : ℝ) ^ 2 := by ring
        nlinarith only [hpi_le, hsq, hsq2, hR2_le_N, Real.pi_pos, sq_nonneg (‖gaussPt p₁‖ + 1)]
      have hKL_pow : ((10 : ℝ) ^ 6 * Real.exp (Real.pi * (‖gaussPt p₁‖ + 1) ^ 2)) ^ (K + L) ≤
          Real.exp (69 * (10 : ℝ) ^ 6 * (d : ℝ) ^ 2 * (Q : ℝ)) := by
        have hbase : (10 : ℝ) ^ 6 * Real.exp (Real.pi * (‖gaussPt p₁‖ + 1) ^ 2) ≤
            Real.exp (14 + 2 * (N : ℝ)) := by
          rw [Real.exp_add]
          exact mul_le_mul h10_6_le (Real.exp_le_exp.mpr hpi_ball) (Real.exp_pos _).le (Real.exp_pos _).le
        calc ((10 : ℝ) ^ 6 * Real.exp (Real.pi * (‖gaussPt p₁‖ + 1) ^ 2)) ^ (K + L)
            ≤ (Real.exp (14 + 2 * (N : ℝ))) ^ (K + L) := pow_le_pow_left₀ (by positivity) hbase _
          _ = Real.exp (((K + L : ℕ) : ℝ) * (14 + 2 * (N : ℝ))) := (Real.exp_nat_mul _ _).symm
          _ ≤ Real.exp (69 * (10 : ℝ) ^ 6 * (d : ℝ) ^ 2 * (Q : ℝ)) := by
              apply Real.exp_le_exp.mpr
              push_cast
              have hKL_le : (K : ℝ) + (L : ℝ) ≤ 111 * (d : ℝ) * (Q : ℝ) := by
                rw [hK_r, hL_r]; nlinarith only [hd_r_ge1, hQ_r]
              have h14N : 14 + 2 * (N : ℝ) ≤ 620014 * (d : ℝ) := by
                rw [hK_r] at hN_le_K; linarith [hd_r_ge1]
              nlinarith only [hKL_le, h14N, hd_r_ge1, hQ_r]
      have h100S : (100 : ℝ) ^ S ≤ Real.exp (15000 * (d : ℝ) * (Q : ℝ)) := by
        calc (100 : ℝ) ^ S ≤ (Real.exp 5) ^ S := pow_le_pow_left₀ (by norm_num) h100_le S
          _ = Real.exp ((S : ℝ) * 5) := (Real.exp_nat_mul 5 S).symm
          _ = Real.exp (15000 * (d : ℝ) * (Q : ℝ)) := by rw [hS_r]; ring_nf
      calc Real.exp (-(7998 * (10 : ℝ) ^ 6) * (d : ℝ) ^ 2 * (Q : ℝ)) *
              ((10 : ℝ) ^ 6 * Real.exp (Real.pi * (‖gaussPt p₁‖ + 1) ^ 2)) ^ (K + L) * (100 : ℝ) ^ S
          ≤ Real.exp (-(7998 * (10 : ℝ) ^ 6) * (d : ℝ) ^ 2 * (Q : ℝ)) *
              Real.exp (69 * (10 : ℝ) ^ 6 * (d : ℝ) ^ 2 * (Q : ℝ)) *
              Real.exp (15000 * (d : ℝ) * (Q : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hKL_pow (Real.exp_pos _).le) h100S
              (by positivity) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
        _ ≤ eps_G := by
            dsimp [eps_G]; simp only [← Real.exp_add]
            apply Real.exp_le_exp.mpr; nlinarith only [hd2_ge_d, hdQ_pos]
    set Rcirc : ℝ := (33 / 10 : ℝ) * (R : ℝ)
    set Mmax : ℝ := Real.exp (497665 * (d : ℝ) * (Q : ℝ) + 1430 * (N : ℝ) * (d : ℝ) * (Q : ℝ))
    have hG_Mmax : ∀ w₀ : ℂ, ‖w₀‖ ≤ Rcirc → ‖G w₀‖ ≤ Mmax := by
      intro w₀ hw₀
      have hRcirc_le : Rcirc ≤ 24 * (10 : ℝ) ^ 9 := by dsimp [Rcirc]; linarith
      have h10_KL : ((10 : ℝ) ^ 6) ^ (K + L) ≤ Real.exp (1541 * (d : ℝ) * (Q : ℝ)) := by
        calc ((10 : ℝ) ^ 6) ^ (K + L) ≤ (Real.exp 14) ^ (K + L) := pow_le_pow_left₀ (by positivity) h10_6_le _
          _ = Real.exp (((K + L : ℕ) : ℝ) * 14) := (Real.exp_nat_mul 14 _).symm
          _ ≤ Real.exp (1541 * (d : ℝ) * (Q : ℝ)) := by
              apply Real.exp_le_exp.mpr; push_cast; rw [hK_r, hL_r]; nlinarith only [hd_r_ge1, hQ_r]
      have h1w_K : (1 + ‖w₀‖) ^ K ≤ Real.exp ((d : ℝ) * (Q : ℝ)) := by
        have h1 : 1 + ‖w₀‖ ≤ Real.exp 25 := by
          have h2 : 1 + ‖w₀‖ ≤ (271 / 100 : ℝ) ^ 25 := by
            have : (24 * (10 : ℝ) ^ 9 + 1) ≤ (271 / 100 : ℝ) ^ 25 := by norm_num
            linarith
          exact exp_bound_pos_nat (n := 25) (by omega) h2
        calc (1 + ‖w₀‖) ^ K ≤ (Real.exp 25) ^ K := pow_le_pow_left₀ (by positivity) h1 K
          _ = Real.exp ((K : ℝ) * 25) := (Real.exp_nat_mul 25 K).symm
          _ ≤ Real.exp ((d : ℝ) * (Q : ℝ)) := by
              apply Real.exp_le_exp.mpr; rw [hK_r]; nlinarith only [hd_r_ge1, hQ_r]
      have hpi_KL : (Real.exp (Real.pi * ‖w₀‖ ^ 2)) ^ (K + L) ≤
          Real.exp ((d : ℝ) * (Q : ℝ) + 1430 * (N : ℝ) * (d : ℝ) * (Q : ℝ)) := by
        rw [← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        have hpi_le : Real.pi ≤ 315 / 100 := by linarith [Real.pi_lt_d2]
        have hw0_sq : ‖w₀‖ ^ 2 ≤ Rcirc ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw₀ 2
        have hpi_13N : Real.pi * ‖w₀‖ ^ 2 ≤ 13 * (N : ℝ) := by
          have h2 : Rcirc ^ 2 = (1089 / 100 : ℝ) * (R : ℝ) ^ 2 := by dsimp [Rcirc]; ring
          nlinarith only [hpi_le, hw0_sq, h2, hR2_le_N, Real.pi_pos, sq_nonneg ‖w₀‖]
        have hpiK : (K : ℝ) * (Real.pi * ‖w₀‖ ^ 2) ≤ (d : ℝ) * (Q : ℝ) := by
          have hN_ub : (N : ℝ) ≤ 310000 * (3 * (10 : ℝ) ^ 14) := by rw [hK_r] at hN_le_K; linarith
          have h1 : (K : ℝ) * (Real.pi * ‖w₀‖ ^ 2) ≤ (K : ℝ) * (13 * (310000 * (3 * (10 : ℝ) ^ 14))) :=
            mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
          rw [hK_r] at h1 ⊢; nlinarith only [h1, hd_r_ge1, hQ_r]
        have hpiL : (L : ℝ) * (Real.pi * ‖w₀‖ ^ 2) ≤ 1430 * (N : ℝ) * (d : ℝ) * (Q : ℝ) := by
          rw [hL_r]; nlinarith only [hpi_13N, hdQ_pos]
        push_cast; linarith
      have hKL_exp : ((K * L : ℕ) : ℝ) ≤ Real.exp ((d : ℝ) * (Q : ℝ)) := by
        have hle : ((K * L : ℕ) : ℝ) ≤ ((K * L * d : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_mul_of_pos_right (K * L) (by omega : 0 < d)
        exact hle.trans hKLd_exp
      dsimp [G]
      calc ‖∑ k : Fin K, ∑ l : Fin L, c (k, l) *
              E₀ w₀ ^ (K - k.1 + (L - l.1)) * E₂ w₀ ^ k.1 * E₁ w₀ ^ l.1‖
          ≤ ∑ _k : Fin K, ∑ _l : Fin L,
              (Real.exp (496116 * (d : ℝ) * (Q : ℝ)) * Real.exp (1541 * (d : ℝ) * (Q : ℝ)) *
                Real.exp ((d : ℝ) * (Q : ℝ)) *
                Real.exp ((d : ℝ) * (Q : ℝ) + 1430 * (N : ℝ) * (d : ℝ) * (Q : ℝ))) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ =>
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_))
            rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
            have hE0p := pow_le_pow_left₀ (norm_nonneg _) (hE₀_b w₀) (K - k.1 + (L - l.1))
            have hE2p := pow_le_pow_left₀ (norm_nonneg _) (hE₂_b w₀) k.1
            have hE1p := pow_le_pow_left₀ (norm_nonneg _) (hE₁_b w₀) l.1
            have hexp_sum : K - k.1 + (L - l.1) + k.1 + l.1 = K + L := by omega
            have hprod_E : ‖E₀ w₀‖ ^ (K - k.1 + (L - l.1)) * ‖E₂ w₀‖ ^ k.1 * ‖E₁ w₀‖ ^ l.1 ≤
                ((10 : ℝ) ^ 6) ^ (K + L) * (1 + ‖w₀‖) ^ K * (Real.exp (Real.pi * ‖w₀‖ ^ 2)) ^ (K + L) := by
              have h1w : (1 + ‖w₀‖) ^ k.1 ≤ (1 + ‖w₀‖) ^ K :=
                pow_le_pow_right₀ (by linarith [norm_nonneg w₀]) k.isLt.le
              calc ‖E₀ w₀‖ ^ (K - k.1 + (L - l.1)) * ‖E₂ w₀‖ ^ k.1 * ‖E₁ w₀‖ ^ l.1
                  ≤ ((10 : ℝ) ^ 6 * Real.exp (Real.pi * ‖w₀‖ ^ 2)) ^ (K - k.1 + (L - l.1)) *
                    ((10 : ℝ) ^ 6 * (1 + ‖w₀‖) * Real.exp (Real.pi * ‖w₀‖ ^ 2)) ^ k.1 *
                    ((10 : ℝ) ^ 6 * Real.exp (Real.pi * ‖w₀‖ ^ 2)) ^ l.1 :=
                    mul_le_mul (mul_le_mul hE0p hE2p (pow_nonneg (norm_nonneg _) _) (by positivity))
                      hE1p (pow_nonneg (norm_nonneg _) _) (by positivity)
                _ = ((10 : ℝ) ^ 6) ^ (K - k.1 + (L - l.1) + k.1 + l.1) * (1 + ‖w₀‖) ^ k.1 *
                    (Real.exp (Real.pi * ‖w₀‖ ^ 2)) ^ (K - k.1 + (L - l.1) + k.1 + l.1) := by
                    simp only [mul_pow, pow_add]; ring
                _ = ((10 : ℝ) ^ 6) ^ (K + L) * (1 + ‖w₀‖) ^ k.1 *
                    (Real.exp (Real.pi * ‖w₀‖ ^ 2)) ^ (K + L) := by rw [hexp_sum]
                _ ≤ ((10 : ℝ) ^ 6) ^ (K + L) * (1 + ‖w₀‖) ^ K *
                    (Real.exp (Real.pi * ‖w₀‖ ^ 2)) ^ (K + L) :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1w (by positivity)) (by positivity)
            calc ‖c (k, l)‖ * ‖E₀ w₀‖ ^ (K - k.1 + (L - l.1)) * ‖E₂ w₀‖ ^ k.1 * ‖E₁ w₀‖ ^ l.1
                = ‖c (k, l)‖ * (‖E₀ w₀‖ ^ (K - k.1 + (L - l.1)) * ‖E₂ w₀‖ ^ k.1 * ‖E₁ w₀‖ ^ l.1) := by ring
              _ ≤ Real.exp (496116 * (d : ℝ) * (Q : ℝ)) *
                  (Real.exp (1541 * (d : ℝ) * (Q : ℝ)) * Real.exp ((d : ℝ) * (Q : ℝ)) *
                    Real.exp ((d : ℝ) * (Q : ℝ) + 1430 * (N : ℝ) * (d : ℝ) * (Q : ℝ))) := by
                  apply mul_le_mul (hc_norm (k, l)) _ (by positivity) (Real.exp_pos _).le
                  exact hprod_E.trans (mul_le_mul (mul_le_mul h10_KL h1w_K (by positivity) (Real.exp_pos _).le)
                    hpi_KL (by positivity) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
              _ = Real.exp (496116 * (d : ℝ) * (Q : ℝ)) * Real.exp (1541 * (d : ℝ) * (Q : ℝ)) *
                    Real.exp ((d : ℝ) * (Q : ℝ)) *
                    Real.exp ((d : ℝ) * (Q : ℝ) + 1430 * (N : ℝ) * (d : ℝ) * (Q : ℝ)) := by ring
        _ = ((K * L : ℕ) : ℝ) * (Real.exp (496116 * (d : ℝ) * (Q : ℝ)) *
              Real.exp (1541 * (d : ℝ) * (Q : ℝ)) * Real.exp ((d : ℝ) * (Q : ℝ)) *
              Real.exp ((d : ℝ) * (Q : ℝ) + 1430 * (N : ℝ) * (d : ℝ) * (Q : ℝ))) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
        _ ≤ Real.exp ((d : ℝ) * (Q : ℝ)) * (Real.exp (496116 * (d : ℝ) * (Q : ℝ)) *
              Real.exp (1541 * (d : ℝ) * (Q : ℝ)) * Real.exp ((d : ℝ) * (Q : ℝ)) *
              Real.exp ((d : ℝ) * (Q : ℝ) + 1430 * (N : ℝ) * (d : ℝ) * (Q : ℝ))) :=
            mul_le_mul_of_nonneg_right hKL_exp (by positivity)
        _ ≤ Mmax := by
            dsimp [Mmax]; simp only [← Real.exp_add]
            apply Real.exp_le_exp.mpr; nlinarith only [hdQ_pos]
    have hRcirc_cond : 2 * ((11 / 10 : ℝ) * (R : ℝ) + 1) ≤ Rcirc := by dsimp [Rcirc]; linarith
    have hG_small : ∀ z : ℂ, ‖z - gaussPt pt‖ ≤ 1 / 4 →
        ‖G z‖ ≤ Real.exp (-(1760000 : ℝ) * (d : ℝ) ^ 2 * (Q : ℝ)) := by
      intro z hz
      have hz_norm : ‖z‖ ≤ (11 / 10 : ℝ) * (R : ℝ) + 1 := by
        have hpt_n : ‖gaussPt pt‖ ≤ (Nat.floor ((11 / 10 : ℝ) * (R : ℝ)) : ℝ) :=
          norm_gaussPt_le_of_mem hpt
        have hfl : (Nat.floor ((11 / 10 : ℝ) * (R : ℝ)) : ℝ) ≤ (11 / 10 : ℝ) * (R : ℝ) :=
          Nat.floor_le (by positivity)
        have htri : ‖z‖ ≤ ‖z - gaussPt pt‖ + ‖gaussPt pt‖ := by
          have := norm_add_le (z - gaussPt pt) (gaussPt pt); simpa using this
        linarith
      have hh := hhermite R S (11 / 10) Rcirc eps_G Mmax G hR_ge10 hS1 (by norm_num) (by norm_num)
        hRcirc_cond (Real.exp_pos _).le (Real.exp_pos _).le hG_diff hG_deriv hG_Mmax z hz_norm
      have hhalf : Real.exp (-(1 : ℝ)) ≤ 1 / 2 := by
        rw [Real.exp_neg]
        have : (2 : ℝ) ≤ Real.exp 1 := by linarith [exp_one_gt_271]
        rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
      have hterm1 :
          ((((11 / 10 : ℝ) * (R : ℝ) + 1) ^ 4 + (R : ℝ) ^ 4) / (Rcirc ^ 4 - (R : ℝ) ^ 4)) ^
              (((N : ℝ) * (S : ℝ)) / 4) * Mmax ≤
            (1 / 2 : ℝ) * Real.exp (-(1760000 : ℝ) * (d : ℝ) ^ 2 * (Q : ℝ)) := by
        have hnum : ((11 / 10 : ℝ) * (R : ℝ) + 1) ^ 4 + (R : ℝ) ^ 4 ≤ (30736 / 10000 : ℝ) * (R : ℝ) ^ 4 := by
          have h1 : (11 / 10 : ℝ) * (R : ℝ) + 1 ≤ (12 / 10 : ℝ) * (R : ℝ) := by linarith
          have h2 : ((11 / 10 : ℝ) * (R : ℝ) + 1) ^ 4 ≤ ((12 / 10 : ℝ) * (R : ℝ)) ^ 4 :=
            pow_le_pow_left₀ (by positivity) h1 4
          linarith [show ((12 / 10 : ℝ) * (R : ℝ)) ^ 4 + (R : ℝ) ^ 4 = (30736 / 10000 : ℝ) * (R : ℝ) ^ 4 by ring]
        have hden : Rcirc ^ 4 - (R : ℝ) ^ 4 = (1175921 / 10000 : ℝ) * (R : ℝ) ^ 4 := by
          dsimp [Rcirc]; ring
        have hratio : (((11 / 10 : ℝ) * (R : ℝ) + 1) ^ 4 + (R : ℝ) ^ 4) / (Rcirc ^ 4 - (R : ℝ) ^ 4) ≤
            Real.exp (-(7 / 2 : ℝ)) := by
          rw [hden]
          have hden_pos : 0 < (1175921 / 10000 : ℝ) * (R : ℝ) ^ 4 := by positivity
          have h1 : (((11 / 10 : ℝ) * (R : ℝ) + 1) ^ 4 + (R : ℝ) ^ 4) /
              ((1175921 / 10000 : ℝ) * (R : ℝ) ^ 4) ≤ 1 / 38 := by
            rw [div_le_div_iff₀ hden_pos (by norm_num)]
            linarith [hnum, pow_pos hR_pos 4]
          have h38 : Real.exp (7 / 2 : ℝ) ≤ 38 := by
            have hsq : Real.exp (7 / 2 : ℝ) ^ 2 ≤ 38 ^ 2 := by
              rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (7 / 2 : ℝ) = 7 by norm_num]
              have h7 : Real.exp 7 < (272 / 100 : ℝ) ^ 7 := by
                rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
                exact pow_lt_pow_left₀ exp_one_lt_272 (Real.exp_pos 1).le (by norm_num)
              have hnum7 : (272 / 100 : ℝ) ^ 7 ≤ 38 ^ 2 := by norm_num
              linarith
            nlinarith only [hsq, Real.exp_pos (7 / 2 : ℝ)]
          have hinv38 : (1 : ℝ) / 38 ≤ Real.exp (-(7 / 2 : ℝ)) := by
            rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos _) h38
          exact h1.trans hinv38
        have hbase_nn : 0 ≤ (((11 / 10 : ℝ) * (R : ℝ) + 1) ^ 4 + (R : ℝ) ^ 4) / (Rcirc ^ 4 - (R : ℝ) ^ 4) := by
          rw [hden]; positivity
        have hpow_le : ((((11 / 10 : ℝ) * (R : ℝ) + 1) ^ 4 + (R : ℝ) ^ 4) / (Rcirc ^ 4 - (R : ℝ) ^ 4)) ^
              (((N : ℝ) * (S : ℝ)) / 4) ≤ Real.exp (-(2625 : ℝ) * (N : ℝ) * (d : ℝ) * (Q : ℝ)) := by
          calc ((((11 / 10 : ℝ) * (R : ℝ) + 1) ^ 4 + (R : ℝ) ^ 4) / (Rcirc ^ 4 - (R : ℝ) ^ 4)) ^
                (((N : ℝ) * (S : ℝ)) / 4)
              ≤ (Real.exp (-(7 / 2 : ℝ))) ^ (((N : ℝ) * (S : ℝ)) / 4) :=
                Real.rpow_le_rpow hbase_nn hratio (by positivity)
            _ = Real.exp (-(7 / 2 : ℝ) * (((N : ℝ) * (S : ℝ)) / 4)) := (Real.exp_mul _ _).symm
            _ = Real.exp (-(2625 : ℝ) * (N : ℝ) * (d : ℝ) * (Q : ℝ)) := by
                rw [hS_r]; congr 1; ring
        calc ((((11 / 10 : ℝ) * (R : ℝ) + 1) ^ 4 + (R : ℝ) ^ 4) / (Rcirc ^ 4 - (R : ℝ) ^ 4)) ^
              (((N : ℝ) * (S : ℝ)) / 4) * Mmax
            ≤ Real.exp (-(2625 : ℝ) * (N : ℝ) * (d : ℝ) * (Q : ℝ)) * Mmax :=
              mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
          _ = Real.exp (497665 * (d : ℝ) * (Q : ℝ) - 1195 * (N : ℝ) * (d : ℝ) * (Q : ℝ)) := by
              dsimp [Mmax]; rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (-1) * Real.exp (-(1760000 : ℝ) * (d : ℝ) ^ 2 * (Q : ℝ)) := by
              rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
              have h1 : 1195 * 1890 * (d : ℝ) ^ 2 * (Q : ℝ) ≤ 1195 * (N : ℝ) * (d : ℝ) * (Q : ℝ) := by
                have := mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hN_ge_lo (by norm_num : (0 : ℝ) ≤ 1195)) hdQ_pos.le
                linarith
              nlinarith only [h1, hd2_ge_d, hdQ_pos, hQ_r, hd_r_ge1]
          _ ≤ (1 / 2 : ℝ) * Real.exp (-(1760000 : ℝ) * (d : ℝ) ^ 2 * (Q : ℝ)) :=
              mul_le_mul_of_nonneg_right hhalf (Real.exp_pos _).le
      have hterm2 :
          Real.exp ((Real.log (4 * (Rcirc + (R : ℝ)) / (R : ℝ)) + 4) * ((N : ℝ) * (S : ℝ))) * eps_G ≤
            (1 / 2 : ℝ) * Real.exp (-(1760000 : ℝ) * (d : ℝ) ^ 2 * (Q : ℝ)) := by
        have hfrac : 4 * (Rcirc + (R : ℝ)) / (R : ℝ) = 172 / 10 := by
          dsimp [Rcirc]; field_simp [hR_pos.ne']; ring
        have hlog3 : Real.log (4 * (Rcirc + (R : ℝ)) / (R : ℝ)) ≤ 3 := by
          rw [hfrac, Real.log_le_iff_le_exp (by norm_num)]
          exact exp_bound_pos_nat (n := 3) (by omega) (by norm_num)
        have hamp : (Real.log (4 * (Rcirc + (R : ℝ)) / (R : ℝ)) + 4) * ((N : ℝ) * (S : ℝ)) ≤
            6510 * (10 : ℝ) ^ 6 * (d : ℝ) ^ 2 * (Q : ℝ) := by
          have hNS : (N : ℝ) * (S : ℝ) ≤ 930 * (10 : ℝ) ^ 6 * (d : ℝ) ^ 2 * (Q : ℝ) := by
            rw [hS_r]
            have h1 : (N : ℝ) ≤ 310000 * (d : ℝ) := by rwa [← hK_r]
            have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 3000 * (d : ℝ) * (Q : ℝ))
            linarith
          calc (Real.log (4 * (Rcirc + (R : ℝ)) / (R : ℝ)) + 4) * ((N : ℝ) * (S : ℝ))
              ≤ (3 + 4) * (930 * (10 : ℝ) ^ 6 * (d : ℝ) ^ 2 * (Q : ℝ)) :=
                mul_le_mul (by linarith [hlog3]) hNS (by positivity) (by norm_num)
            _ = 6510 * (10 : ℝ) ^ 6 * (d : ℝ) ^ 2 * (Q : ℝ) := by ring
        calc Real.exp ((Real.log (4 * (Rcirc + (R : ℝ)) / (R : ℝ)) + 4) * ((N : ℝ) * (S : ℝ))) * eps_G
            ≤ Real.exp (6510 * (10 : ℝ) ^ 6 * (d : ℝ) ^ 2 * (Q : ℝ)) *
                Real.exp (-(7920 * (10 : ℝ) ^ 6) * (d : ℝ) ^ 2 * (Q : ℝ)) :=
              mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hamp) (Real.exp_pos _).le
          _ ≤ Real.exp (-1) * Real.exp (-(1760000 : ℝ) * (d : ℝ) ^ 2 * (Q : ℝ)) := by
              rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.mpr
              nlinarith only [hd2_ge_d, hdQ_pos, hQ_r, hd_r_ge1]
          _ ≤ (1 / 2 : ℝ) * Real.exp (-(1760000 : ℝ) * (d : ℝ) ^ 2 * (Q : ℝ)) :=
              mul_le_mul_of_nonneg_right hhalf (Real.exp_pos _).le
      linarith
    have htrue_pt :
        ‖∑ k : Fin K, ∑ l : Fin L, c (k, l) * tauTaylor w b (zetaShift pt (θ : ℂ)) k.1 l.1 s‖ ≤
          Real.exp (-(1760000 : ℝ) * (d : ℝ) ^ 2 * (Q : ℝ)) * (100 : ℝ) ^ (K + L + S) :=
      (hbridge K L S c pt.1 pt.2 (Real.exp (-(1760000 : ℝ) * (d : ℝ) ^ 2 * (Q : ℝ)))
        hK1 hL1 hS1 (Real.exp_pos _).le).2 hG_small s hs
    have hpt_norm : ‖gaussPt pt‖ ≤ (10 : ℝ) ^ 10 := by
      have h1 : ‖gaussPt pt‖ ≤ (Nat.floor ((11 / 10 : ℝ) * (R : ℝ)) : ℝ) := norm_gaussPt_le_of_mem hpt
      have h2 : (Nat.floor ((11 / 10 : ℝ) * (R : ℝ)) : ℝ) ≤ (11 / 10 : ℝ) * (R : ℝ) :=
        Nat.floor_le (by positivity)
      linarith
    have hlip_pt := hLip pt s hpt_norm hs
    have h100_KLS : (100 : ℝ) ^ (K + L + S) ≤ Real.exp (15555 * (d : ℝ) * (Q : ℝ)) := by
      calc (100 : ℝ) ^ (K + L + S) ≤ (Real.exp 5) ^ (K + L + S) := pow_le_pow_left₀ (by norm_num) h100_le _
        _ = Real.exp (((K + L + S : ℕ) : ℝ) * 5) := (Real.exp_nat_mul 5 _).symm
        _ ≤ Real.exp (15555 * (d : ℝ) * (Q : ℝ)) := by
            apply Real.exp_le_exp.mpr; push_cast; rw [hK_r, hL_r, hS_r]
            nlinarith only [hd_r_ge1, hQ_r]
    have hTxi_small :
        ‖∑ k : Fin K, ∑ l : Fin L, c (k, l) * tauTaylor w b (zetaShift pt ξ) k.1 l.1 s‖ ≤
          2 * Real.exp (-(1744445 : ℝ) * (d : ℝ) ^ 2 * (Q : ℝ)) := by
      have htri :
          ‖∑ k : Fin K, ∑ l : Fin L, c (k, l) * tauTaylor w b (zetaShift pt ξ) k.1 l.1 s‖ ≤
          ‖∑ k : Fin K, ∑ l : Fin L, c (k, l) * tauTaylor w b (zetaShift pt (θ : ℂ)) k.1 l.1 s‖ +
          ‖(∑ k : Fin K, ∑ l : Fin L, c (k, l) * tauTaylor w b (zetaShift pt (θ : ℂ)) k.1 l.1 s) -
           (∑ k : Fin K, ∑ l : Fin L, c (k, l) * tauTaylor w b (zetaShift pt ξ) k.1 l.1 s)‖ := by
        have := norm_sub_le
          (∑ k : Fin K, ∑ l : Fin L, c (k, l) * tauTaylor w b (zetaShift pt (θ : ℂ)) k.1 l.1 s)
          ((∑ k : Fin K, ∑ l : Fin L, c (k, l) * tauTaylor w b (zetaShift pt (θ : ℂ)) k.1 l.1 s) -
           (∑ k : Fin K, ∑ l : Fin L, c (k, l) * tauTaylor w b (zetaShift pt ξ) k.1 l.1 s))
        simpa using this
      have hpart1 : Real.exp (-(1760000 : ℝ) * (d : ℝ) ^ 2 * (Q : ℝ)) * (100 : ℝ) ^ (K + L + S) ≤
          Real.exp (-(1744445 : ℝ) * (d : ℝ) ^ 2 * (Q : ℝ)) := by
        calc Real.exp (-(1760000 : ℝ) * (d : ℝ) ^ 2 * (Q : ℝ)) * (100 : ℝ) ^ (K + L + S)
            ≤ Real.exp (-(1760000 : ℝ) * (d : ℝ) ^ 2 * (Q : ℝ)) * Real.exp (15555 * (d : ℝ) * (Q : ℝ)) :=
              mul_le_mul_of_nonneg_left h100_KLS (Real.exp_pos _).le
          _ ≤ Real.exp (-(1744445 : ℝ) * (d : ℝ) ^ 2 * (Q : ℝ)) := by
              rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
              nlinarith only [hd2_ge_d, hdQ_pos]
      have hpart2 : Real.exp (-(7998 * (10 : ℝ) ^ 6) * (d : ℝ) ^ 2 * (Q : ℝ)) ≤
          Real.exp (-(1744445 : ℝ) * (d : ℝ) ^ 2 * (Q : ℝ)) :=
        Real.exp_le_exp.mpr (by nlinarith only [hd2_ge_d, hdQ_pos])
      linarith
    have hpoly_all : ∀ (k : Fin K) (l : Fin L),
        ∃ P_U P_V : Polynomial ℤ,
          P_U.natDegree ≤ K ∧ P_V.natDegree ≤ K ∧
          ((4 : ℕ) : ℂ) ^ K * (D : ℂ) * tauTaylor w b (zetaShift pt ξ) k.1 l.1 s =
            Polynomial.aeval ξ P_U + Complex.I * Polynomial.aeval ξ P_V ∧
          (∑ m ∈ Finset.range (K + 1), |(P_U.coeff m : ℝ)|) ≤
            (4 : ℝ) ^ K * (D : ℝ) * (((1 + 2 * ‖gaussPt pt‖) / 4 + 1 / 4) ^ k.1 *
              (3 / 2 : ℝ) ^ l.1 * ((s : ℝ) + 1) * (8 : ℝ) ^ s) ∧
          (∑ m ∈ Finset.range (K + 1), |(P_V.coeff m : ℝ)|) ≤
            (4 : ℝ) ^ K * (D : ℝ) * (((1 + 2 * ‖gaussPt pt‖) / 4 + 1 / 4) ^ k.1 *
              (3 / 2 : ℝ) ^ l.1 * ((s : ℝ) + 1) * (8 : ℝ) ^ s) := by
      intro k l
      obtain ⟨PU, PV, hUd, hVd, hev, hUl1, hVl1⟩ :=
        tauTaylor_poly_decomp hw_b hb_b hD_dvd pt k.isLt.le hs.le
      refine ⟨PU, PV, le_trans hUd k.isLt.le, le_trans hVd k.isLt.le, hev ξ, ?_, ?_⟩
      · have hsum_eq : ∑ m ∈ Finset.range (K + 1), |(PU.coeff m : ℝ)| =
            ∑ m ∈ Finset.range (k.1 + 1), |(PU.coeff m : ℝ)| := by
          refine (Finset.sum_subset (Finset.range_mono (by omega)) ?_).symm
          intro m _ hm
          have hlt : PU.natDegree < m := by have := Finset.mem_range.not.mp hm; omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]; simp
        rw [hsum_eq]; exact hUl1
      · have hsum_eq : ∑ m ∈ Finset.range (K + 1), |(PV.coeff m : ℝ)| =
            ∑ m ∈ Finset.range (k.1 + 1), |(PV.coeff m : ℝ)| := by
          refine (Finset.sum_subset (Finset.range_mono (by omega)) ?_).symm
          intro m _ hm
          have hlt : PV.natDegree < m := by have := Finset.mem_range.not.mp hm; omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]; simp
        rw [hsum_eq]; exact hVl1
    classical
    choose PU PV hPU_deg hPV_deg hP_ev hPU_l1 hPV_l1 using hpoly_all
    let R₁ : Polynomial ℤ :=
      ∑ k : Fin K, ∑ l : Fin L, ∑ j : Fin d, Polynomial.C (y (k, l, j)) * Polynomial.X ^ j.1 * PU k l
    let R₂ : Polynomial ℤ :=
      ∑ k : Fin K, ∑ l : Fin L, ∑ j : Fin d, Polynomial.C (y (k, l, j)) * Polynomial.X ^ j.1 * PV k l
    have hR_eval :
        Polynomial.aeval ξ R₁ + Complex.I * Polynomial.aeval ξ R₂ =
          ((4 : ℕ) : ℂ) ^ K * (D : ℂ) *
            (∑ k : Fin K, ∑ l : Fin L, c (k, l) * tauTaylor w b (zetaShift pt ξ) k.1 l.1 s) := by
      dsimp [R₁, R₂, c]
      simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      simp only [eq_intCast]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 := hP_ev k l
      calc (y (k, l, j) : ℂ) * ξ ^ j.1 * Polynomial.aeval ξ (PU k l) +
              Complex.I * ((y (k, l, j) : ℂ) * ξ ^ j.1 * Polynomial.aeval ξ (PV k l))
          = (y (k, l, j) : ℂ) * ξ ^ j.1 *
              (Polynomial.aeval ξ (PU k l) + Complex.I * Polynomial.aeval ξ (PV k l)) := by ring
        _ = (y (k, l, j) : ℂ) * ξ ^ j.1 *
              (((4 : ℕ) : ℂ) ^ K * (D : ℂ) * tauTaylor w b (zetaShift pt ξ) k.1 l.1 s) := by rw [← h1]
        _ = ((4 : ℕ) : ℂ) ^ K * (D : ℂ) *
              ((y (k, l, j) : ℂ) * ξ ^ j.1 * tauTaylor w b (zetaShift pt ξ) k.1 l.1 s) := by ring
    have hR₁_deg : R₁.natDegree ≤ d + K := by
      dsimp [R₁]
      refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun k _ =>
        (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun l _ =>
          (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j _ =>
            (l1_C_mul_X_pow_mul (y (k, l, j)) j.1 (PU k l) j.isLt.le (hPU_deg k l)).1)))
    have hR₂_deg : R₂.natDegree ≤ d + K := by
      dsimp [R₂]
      refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun k _ =>
        (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun l _ =>
          (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j _ =>
            (l1_C_mul_X_pow_mul (y (k, l, j)) j.1 (PV k l) j.isLt.le (hPV_deg k l)).1)))
    have h4alpha_K : ∀ k : Fin K,
        (4 : ℝ) ^ K * ((1 + 2 * ‖gaussPt pt‖) / 4 + 1 / 4) ^ k.1 ≤ Real.exp ((d : ℝ) * (Q : ℝ)) := by
      intro k
      have hle_base : (1 + 2 * ‖gaussPt pt‖) / 4 + 1 / 4 ≤ 1 + 2 * ‖gaussPt pt‖ := by
        linarith [norm_nonneg (gaussPt pt)]
      have hge1 : (1 : ℝ) ≤ 1 + 2 * ‖gaussPt pt‖ := by linarith [norm_nonneg (gaussPt pt)]
      have hkp : ((1 + 2 * ‖gaussPt pt‖) / 4 + 1 / 4) ^ k.1 ≤ (1 + 2 * ‖gaussPt pt‖) ^ K :=
        (pow_le_pow_left₀ (by positivity) hle_base k.1).trans (pow_le_pow_right₀ hge1 k.isLt.le)
      have h4b : 4 * (1 + 2 * ‖gaussPt pt‖) ≤ Real.exp 26 := by
        have h2 : 4 * (1 + 2 * ‖gaussPt pt‖) ≤ (271 / 100 : ℝ) ^ 26 := by
          have : 4 * (1 + 2 * (10 : ℝ) ^ 10) ≤ (271 / 100 : ℝ) ^ 26 := by norm_num
          linarith
        exact exp_bound_pos_nat (n := 26) (by omega) h2
      calc (4 : ℝ) ^ K * ((1 + 2 * ‖gaussPt pt‖) / 4 + 1 / 4) ^ k.1
          ≤ (4 : ℝ) ^ K * (1 + 2 * ‖gaussPt pt‖) ^ K := mul_le_mul_of_nonneg_left hkp (by positivity)
        _ = (4 * (1 + 2 * ‖gaussPt pt‖)) ^ K := (mul_pow _ _ K).symm
        _ ≤ (Real.exp 26) ^ K := pow_le_pow_left₀ (by positivity) h4b K
        _ = Real.exp ((K : ℝ) * 26) := (Real.exp_nat_mul 26 K).symm
        _ ≤ Real.exp ((d : ℝ) * (Q : ℝ)) := by
            apply Real.exp_le_exp.mpr; rw [hK_r]; nlinarith only [hd_r_ge1, hQ_r]
    have hterm_l1 : ∀ (k : Fin K) (l : Fin L),
        (4 : ℝ) ^ K * (D : ℝ) * (((1 + 2 * ‖gaussPt pt‖) / 4 + 1 / 4) ^ k.1 *
          (3 / 2 : ℝ) ^ l.1 * ((s : ℝ) + 1) * (8 : ℝ) ^ s) ≤
        Real.exp (186112 * (d : ℝ) * (Q : ℝ)) := by
      intro k l
      have h32' : (3 / 2 : ℝ) ^ l.1 ≤ Real.exp (110 * (d : ℝ) * (Q : ℝ)) :=
        (pow_le_pow_right₀ (by norm_num) l.isLt.le).trans h32_L
      have h8s' : (8 : ℝ) ^ s ≤ Real.exp (9000 * (d : ℝ) * (Q : ℝ)) :=
        (pow_le_pow_right₀ (by norm_num) hs.le).trans h8_S
      have hs1 : (s : ℝ) + 1 ≤ Real.exp ((d : ℝ) * (Q : ℝ)) :=
        (by exact_mod_cast hs : (s : ℝ) + 1 ≤ (S : ℝ)).trans hS_exp
      calc (4 : ℝ) ^ K * (D : ℝ) * (((1 + 2 * ‖gaussPt pt‖) / 4 + 1 / 4) ^ k.1 *
              (3 / 2 : ℝ) ^ l.1 * ((s : ℝ) + 1) * (8 : ℝ) ^ s)
          = ((4 : ℝ) ^ K * ((1 + 2 * ‖gaussPt pt‖) / 4 + 1 / 4) ^ k.1) * (D : ℝ) *
              (3 / 2 : ℝ) ^ l.1 * ((s : ℝ) + 1) * (8 : ℝ) ^ s := by ring
        _ ≤ Real.exp ((d : ℝ) * (Q : ℝ)) * Real.exp (177000 * (d : ℝ) * (Q : ℝ)) *
              Real.exp (110 * (d : ℝ) * (Q : ℝ)) * Real.exp ((d : ℝ) * (Q : ℝ)) *
              Real.exp (9000 * (d : ℝ) * (Q : ℝ)) := by
            have h1 := mul_le_mul (h4alpha_K k) hD_le_exp hD_pos.le (Real.exp_pos _).le
            have h2 := mul_le_mul h1 h32' (by positivity) (by positivity)
            have h3 := mul_le_mul h2 hs1 (by positivity) (by positivity)
            exact mul_le_mul h3 h8s' (by positivity) (by positivity)
        _ = Real.exp (186112 * (d : ℝ) * (Q : ℝ)) := by simp only [← Real.exp_add]; ring_nf
    set A_lio : ℝ := Real.exp (682228 * (d : ℝ) * (Q : ℝ))
    have hR_l1 : ∀ (P_mat : Fin K → Fin L → Polynomial ℤ),
        (∀ k l, (P_mat k l).natDegree ≤ K) →
        (∀ k l, ∑ m ∈ Finset.range (K + 1), |((P_mat k l).coeff m : ℝ)| ≤
          Real.exp (186112 * (d : ℝ) * (Q : ℝ))) →
        ∑ n ∈ Finset.range (d + K + 1),
          |((∑ k : Fin K, ∑ l : Fin L, ∑ j : Fin d,
              Polynomial.C (y (k, l, j)) * Polynomial.X ^ j.1 * P_mat k l).coeff n : ℝ)| ≤ A_lio := by
      intro P_mat hPdeg hPl1
      calc ∑ n ∈ Finset.range (d + K + 1),
              |((∑ k : Fin K, ∑ l : Fin L, ∑ j : Fin d,
                  Polynomial.C (y (k, l, j)) * Polynomial.X ^ j.1 * P_mat k l).coeff n : ℝ)|
          ≤ ∑ n ∈ Finset.range (d + K + 1), ∑ k : Fin K, ∑ l : Fin L, ∑ j : Fin d,
              |((Polynomial.C (y (k, l, j)) * Polynomial.X ^ j.1 * P_mat k l).coeff n : ℝ)| := by
            refine Finset.sum_le_sum fun n _ => ?_
            simp only [Polynomial.finsetSum_coeff, Int.cast_sum]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
            exact Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k : Fin K, ∑ l : Fin L, ∑ j : Fin d, ∑ n ∈ Finset.range (d + K + 1),
              |((Polynomial.C (y (k, l, j)) * Polynomial.X ^ j.1 * P_mat k l).coeff n : ℝ)| := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => Finset.sum_comm
        _ ≤ ∑ _k : Fin K, ∑ _l : Fin L, ∑ _j : Fin d,
              (Real.exp (496115 * (d : ℝ) * (Q : ℝ)) * Real.exp (186112 * (d : ℝ) * (Q : ℝ))) := by
            refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun j _ => ?_
            have h1 := (l1_C_mul_X_pow_mul (y (k, l, j)) j.1 (P_mat k l) j.isLt.le (hPdeg k l)).2
            exact h1.trans (mul_le_mul (hy_abs (k, l, j)) (hPl1 k l)
              (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Real.exp_pos _).le)
        _ = ((K * L * d : ℕ) : ℝ) *
              (Real.exp (496115 * (d : ℝ) * (Q : ℝ)) * Real.exp (186112 * (d : ℝ) * (Q : ℝ))) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
        _ ≤ Real.exp ((d : ℝ) * (Q : ℝ)) *
              (Real.exp (496115 * (d : ℝ) * (Q : ℝ)) * Real.exp (186112 * (d : ℝ) * (Q : ℝ))) :=
            mul_le_mul_of_nonneg_right hKLd_exp (by positivity)
        _ = A_lio := by dsimp [A_lio]; simp only [← Real.exp_add]; ring_nf
    have hR₁_l1 : ∑ n ∈ Finset.range (d + K + 1), |(R₁.coeff n : ℝ)| ≤ A_lio :=
      hR_l1 PU hPU_deg fun k l => (hPU_l1 k l).trans (hterm_l1 k l)
    have hR₂_l1 : ∑ n ∈ Finset.range (d + K + 1), |(R₂.coeff n : ℝ)| ≤ A_lio :=
      hR_l1 PV hPV_deg fun k l => (hPV_l1 k l).trans (hterm_l1 k l)
    by_contra hT_ne
    have hR_ne : Polynomial.aeval ξ R₁ + Complex.I * Polynomial.aeval ξ R₂ ≠ 0 := by
      rw [hR_eval]
      have h4D_ne : ((4 : ℕ) : ℂ) ^ K * (D : ℂ) ≠ 0 :=
        mul_ne_zero (pow_ne_zero K (by norm_num)) (by exact_mod_cast (by omega : D ≠ 0))
      exact mul_ne_zero h4D_ne hT_ne
    have hA_ge1 : (1 : ℝ) ≤ A_lio := Real.one_le_exp (by positivity)
    have hlio := liouville_gauss hq_irred (by omega) hξ hR_ne hR₁_deg hR₂_deg hA_ge1 hR₁_l1 hR₂_l1
    rw [hR_eval, norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_natCast] at hlio
    change (1 : ℝ) ≤ (4 : ℝ) ^ K * (D : ℝ) *
      ‖∑ k : Fin K, ∑ l : Fin L, c (k, l) * tauTaylor w b (zetaShift pt ξ) k.1 l.1 s‖ *
      ((2 * A_lio) ^ (2 * d - 1) * max 1 ‖ξ‖ ^ (d + K) * (toC q).mahlerMeasure ^ (2 * (d + K))) at hlio
    have h2A_le : 2 * A_lio ≤ Real.exp (682229 * (d : ℝ) * (Q : ℝ)) := by
      have h2e : (2 : ℝ) ≤ Real.exp ((d : ℝ) * (Q : ℝ)) := by
        have := Real.add_one_le_exp ((d : ℝ) * (Q : ℝ)); nlinarith only [this, hd_r_ge1, hQ_r]
      calc 2 * A_lio ≤ Real.exp ((d : ℝ) * (Q : ℝ)) * Real.exp (682228 * (d : ℝ) * (Q : ℝ)) :=
            mul_le_mul_of_nonneg_right h2e (Real.exp_pos _).le
        _ = Real.exp (682229 * (d : ℝ) * (Q : ℝ)) := by rw [← Real.exp_add]; ring_nf
    have h2A_pow : (2 * A_lio) ^ (2 * d - 1) ≤ Real.exp ((2 * (d : ℝ) - 1) * (682229 * (d : ℝ) * (Q : ℝ))) := by
      calc (2 * A_lio) ^ (2 * d - 1)
          ≤ (Real.exp (682229 * (d : ℝ) * (Q : ℝ))) ^ (2 * d - 1) :=
            pow_le_pow_left₀ (by positivity) h2A_le _
        _ = Real.exp (((2 * d - 1 : ℕ) : ℝ) * (682229 * (d : ℝ) * (Q : ℝ))) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp ((2 * (d : ℝ) - 1) * (682229 * (d : ℝ) * (Q : ℝ))) := by
            congr 1; rw [Nat.cast_sub (by omega : 1 ≤ 2 * d)]; push_cast; ring
    have h4K_5dK : (4 : ℝ) ^ K * max 1 ‖ξ‖ ^ (d + K) ≤ Real.exp (2 * (d : ℝ) * (Q : ℝ)) := by
      have h4e : (4 : ℝ) ≤ Real.exp 2 := exp_bound_pos_nat (n := 2) (by omega) (by norm_num)
      have h5e : max 1 ‖ξ‖ ≤ Real.exp 2 :=
        (max_le (by norm_num : (1 : ℝ) ≤ 5) hξ_norm).trans (exp_bound_pos_nat (n := 2) (by omega) (by norm_num))
      calc (4 : ℝ) ^ K * max 1 ‖ξ‖ ^ (d + K)
          ≤ (Real.exp 2) ^ K * (Real.exp 2) ^ (d + K) :=
            mul_le_mul (pow_le_pow_left₀ (by norm_num) h4e K)
              (pow_le_pow_left₀ (by positivity) h5e (d + K)) (by positivity) (by positivity)
        _ = Real.exp (((K : ℝ) + ((d + K : ℕ) : ℝ)) * 2) := by
            rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
        _ ≤ Real.exp (2 * (d : ℝ) * (Q : ℝ)) := by
            apply Real.exp_le_exp.mpr; push_cast; rw [hK_r]; nlinarith only [hd_r_ge1, hQ_r]
    have hMq_pow : (toC q).mahlerMeasure ^ (2 * (d + K)) ≤ Real.exp (620002 * (d : ℝ) * (Q : ℝ)) := by
      calc (toC q).mahlerMeasure ^ (2 * (d + K))
          ≤ (Real.exp (Q : ℝ)) ^ (2 * (d + K)) :=
            pow_le_pow_left₀ (mahlerMeasure_toC_pos hq_irred.ne_zero).le hM_le_expQ _
        _ = Real.exp (((2 * (d + K) : ℕ) : ℝ) * (Q : ℝ)) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (620002 * (d : ℝ) * (Q : ℝ)) := by push_cast; rw [hK_r]; congr 1; ring
    have hprod_big :
        (4 : ℝ) ^ K * (D : ℝ) *
          ((2 * A_lio) ^ (2 * d - 1) * max 1 ‖ξ‖ ^ (d + K) * (toC q).mahlerMeasure ^ (2 * (d + K))) ≤
        Real.exp (1479239 * (d : ℝ) ^ 2 * (Q : ℝ)) := by
      have hrearr :
          (4 : ℝ) ^ K * (D : ℝ) *
            ((2 * A_lio) ^ (2 * d - 1) * max 1 ‖ξ‖ ^ (d + K) * (toC q).mahlerMeasure ^ (2 * (d + K))) =
          ((4 : ℝ) ^ K * max 1 ‖ξ‖ ^ (d + K)) * (D : ℝ) *
            (toC q).mahlerMeasure ^ (2 * (d + K)) * (2 * A_lio) ^ (2 * d - 1) := by ring
      rw [hrearr]
      calc ((4 : ℝ) ^ K * max 1 ‖ξ‖ ^ (d + K)) * (D : ℝ) *
              (toC q).mahlerMeasure ^ (2 * (d + K)) * (2 * A_lio) ^ (2 * d - 1)
          ≤ Real.exp (2 * (d : ℝ) * (Q : ℝ)) * Real.exp (177000 * (d : ℝ) * (Q : ℝ)) *
              Real.exp (620002 * (d : ℝ) * (Q : ℝ)) *
              Real.exp ((2 * (d : ℝ) - 1) * (682229 * (d : ℝ) * (Q : ℝ))) := by
            have h1 := mul_le_mul h4K_5dK hD_le_exp hD_pos.le (Real.exp_pos _).le
            have h2 := mul_le_mul h1 hMq_pow (pow_nonneg (mahlerMeasure_toC_pos hq_irred.ne_zero).le _) (by positivity)
            exact mul_le_mul h2 h2A_pow (by positivity) (by positivity)
        _ ≤ Real.exp (1479239 * (d : ℝ) ^ 2 * (Q : ℝ)) := by
            simp only [← Real.exp_add]
            apply Real.exp_le_exp.mpr
            have hcmp : (2 * (d : ℝ) - 1) * 682229 * (d : ℝ) + 797004 * (d : ℝ) ≤
                1479239 * (d : ℝ) ^ 2 := by
              nlinarith only [hd_r_ge1]
            have hmul := mul_le_mul_of_nonneg_right hcmp (by positivity : (0 : ℝ) ≤ (Q : ℝ))
            linarith
    have hcontra : (1 : ℝ) ≤ 2 * Real.exp (-(265206 : ℝ) * (d : ℝ) ^ 2 * (Q : ℝ)) := by
      have hrearr :
          (4 : ℝ) ^ K * (D : ℝ) *
              ‖∑ k : Fin K, ∑ l : Fin L, c (k, l) * tauTaylor w b (zetaShift pt ξ) k.1 l.1 s‖ *
            ((2 * A_lio) ^ (2 * d - 1) * max 1 ‖ξ‖ ^ (d + K) * (toC q).mahlerMeasure ^ (2 * (d + K))) =
          ‖∑ k : Fin K, ∑ l : Fin L, c (k, l) * tauTaylor w b (zetaShift pt ξ) k.1 l.1 s‖ *
            ((4 : ℝ) ^ K * (D : ℝ) *
              ((2 * A_lio) ^ (2 * d - 1) * max 1 ‖ξ‖ ^ (d + K) * (toC q).mahlerMeasure ^ (2 * (d + K)))) := by ring
      rw [hrearr] at hlio
      calc (1 : ℝ)
          ≤ ‖∑ k : Fin K, ∑ l : Fin L, c (k, l) * tauTaylor w b (zetaShift pt ξ) k.1 l.1 s‖ *
              ((4 : ℝ) ^ K * (D : ℝ) *
                ((2 * A_lio) ^ (2 * d - 1) * max 1 ‖ξ‖ ^ (d + K) * (toC q).mahlerMeasure ^ (2 * (d + K)))) := hlio
        _ ≤ (2 * Real.exp (-(1744445 : ℝ) * (d : ℝ) ^ 2 * (Q : ℝ))) *
              Real.exp (1479239 * (d : ℝ) ^ 2 * (Q : ℝ)) :=
            mul_le_mul hTxi_small hprod_big
              (mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by positivity) (by positivity))
                (pow_nonneg (mahlerMeasure_toC_pos hq_irred.ne_zero).le _)))
              (by positivity)
        _ = 2 * Real.exp (-(265206 : ℝ) * (d : ℝ) ^ 2 * (Q : ℝ)) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have hlt1 : 2 * Real.exp (-(265206 : ℝ) * (d : ℝ) ^ 2 * (Q : ℝ)) < 1 := by
      have h2 : (2 : ℝ) * Real.exp (-1) < 1 := by
        rw [Real.exp_neg]
        have he : (2 : ℝ) < Real.exp 1 := by linarith [exp_one_gt_271]
        have hinv : (Real.exp 1)⁻¹ < (1 / 2 : ℝ) := by
          rw [inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
        linarith
      have hexp : Real.exp (-(265206 : ℝ) * (d : ℝ) ^ 2 * (Q : ℝ)) ≤ Real.exp (-1) :=
        Real.exp_le_exp.mpr (by nlinarith only [hd2_ge_d, hd_r_ge1, hQ_r])
      linarith
    linarith
  obtain ⟨R_final, hRf_card, hRf_van⟩ :=
    iter_extrap (K := K) (R₀ := R₀)
      (Pred := fun pt => ∀ s < S,
        ∑ k : Fin K, ∑ l : Fin L, c (k, l) * tauTaylor w b (zetaShift pt ξ) k.1 l.1 s = 0)
      hR₀_ge10 hstep (by simpa [c] using hvan_R0)
  have h2L_le_S : 2 * L ≤ S := by
    rw [hL_eq, hS_eq]
    calc 2 * (110 * d * Q) = 220 * (d * Q) := by ring
      _ ≤ 3000 * (d * Q) := Nat.mul_le_mul_right _ (by omega)
      _ = 3000 * d * Q := by ring
  exact hc_ne (zero_estimate hw1 hξ_ne hRf_card h2L_le_S c hRf_van)

set_option maxHeartbeats 1200000 in
private lemma root_measure_pi_div_omega
    {ω : ℝ} (hω_ge1 : 1 ≤ ω) (hω_le2 : ω ≤ 2)
    {E₀ E₁ E₂ : ℂ → ℂ} {w b : ℕ → ℤ}
    (hE₀_diff : Differentiable ℂ E₀) (hE₁_diff : Differentiable ℂ E₁) (hE₂_diff : Differentiable ℂ E₂)
    (hE₀_b : ∀ z : ℂ, ‖E₀ z‖ ≤ (10 : ℝ) ^ 6 * Real.exp (Real.pi * ‖z‖ ^ 2))
    (hE₁_b : ∀ z : ℂ, ‖E₁ z‖ ≤ (10 : ℝ) ^ 6 * Real.exp (Real.pi * ‖z‖ ^ 2))
    (hE₂_b : ∀ z : ℂ, ‖E₂ z‖ ≤ (10 : ℝ) ^ 6 * (1 + ‖z‖) * Real.exp (Real.pi * ‖z‖ ^ 2))
    (hw1 : w 1 = 1) (hw_b : ∀ m, 1 ≤ m → |(w m : ℝ)| ≤ (12 : ℝ) ^ m) (hb_b : ∀ n, |(b n : ℝ)| ≤ (12 : ℝ) ^ n)
    (hbridge : ∀ (K L S : ℕ) (c : Fin K × Fin L → ℂ) (a b₀ : ℤ) (e : ℝ),
      let G (z : ℂ) := ∑ k : Fin K, ∑ l : Fin L,
        c (k, l) * E₀ z ^ (K - k.1 + (L - l.1)) * E₂ z ^ k.1 * E₁ z ^ l.1
      1 ≤ K → 1 ≤ L → 1 ≤ S → 0 ≤ e →
      ((∀ s < S, ‖∑ k, ∑ l, c (k, l) * tauTaylor w b (zetaShift (a, b₀) ((Real.pi / ω : ℝ) : ℂ)) k.1 l.1 s‖ ≤ e) →
        ∀ s < S, ‖iteratedDeriv s G ((a : ℂ) + (b₀ : ℂ) * Complex.I)‖ / (s.factorial : ℝ) ≤
          e * ((10 : ℝ) ^ 6 * Real.exp (Real.pi * (‖(a : ℂ) + (b₀ : ℂ) * Complex.I‖ + 1) ^ 2)) ^ (K + L) * (100 : ℝ) ^ S) ∧
      ((∀ z : ℂ, ‖z - ((a : ℂ) + (b₀ : ℂ) * Complex.I)‖ ≤ 1 / 4 → ‖G z‖ ≤ e) →
        ∀ s < S, ‖∑ k, ∑ l, c (k, l) * tauTaylor w b (zetaShift (a, b₀) ((Real.pi / ω : ℝ) : ℂ)) k.1 l.1 s‖ ≤
          e * (100 : ℝ) ^ (K + L + S)))
    (hlcm : ∀ (K S : ℕ), 10 ≤ K → 10 * K ≤ S →
      ∃ D : ℕ, 1 ≤ D ∧
        (∀ (k : ℕ) (m : Fin k → ℕ), k ≤ K → (∀ j, 1 ≤ m j) → (∑ j, m j) ≤ S → (∏ j, m j) ∣ D) ∧
        (D : ℝ) ≤ Real.exp ((Real.log (K : ℝ) + 12) * (S : ℝ)))
    (hdisk_card : ∀ R : ℕ, 10 ≤ R →
      (27 / 10 : ℝ) * (R : ℝ) ^ 2 ≤ ((diskFinset R).card : ℝ) ∧
      ((diskFinset R).card : ℝ) ≤ (36 / 10 : ℝ) * (R : ℝ) ^ 2)
    (hhermite : ∀ (R₀ T : ℕ) (lam Rcirc eps Mmax : ℝ) (G : ℂ → ℂ),
      10 ≤ R₀ → 1 ≤ T → 1 < lam → lam ≤ 2 → 2 * (lam * (R₀ : ℝ) + 1) ≤ Rcirc →
      0 ≤ eps → 0 ≤ Mmax → Differentiable ℂ G →
      (∀ p ∈ diskFinset R₀, ∀ s < T,
        ‖iteratedDeriv s G ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)‖ / (s.factorial : ℝ) ≤ eps) →
      (∀ w : ℂ, ‖w‖ ≤ Rcirc → ‖G w‖ ≤ Mmax) →
      ∀ z : ℂ, ‖z‖ ≤ lam * (R₀ : ℝ) + 1 →
        ‖G z‖ ≤
          ((((lam * (R₀ : ℝ) + 1) ^ 4 + (R₀ : ℝ) ^ 4) / (Rcirc ^ 4 - (R₀ : ℝ) ^ 4)) ^
              (((diskFinset R₀).card * T : ℝ) / 4)) * Mmax +
            Real.exp ((Real.log (4 * (Rcirc + (R₀ : ℝ)) / (R₀ : ℝ)) + 4) *
              ((diskFinset R₀).card * T : ℝ)) * eps) :
    ∃ L₀ : ℝ, ∀ (q : Polynomial ℤ) (ξ : ℂ) (M : ℝ),
      Irreducible q →
      1 ≤ q.natDegree →
      q.natDegree ≤ 3 * 10 ^ 14 →
      Polynomial.aeval ξ q = 0 →
      L₀ ≤ M →
      Real.log (toC q).mahlerMeasure ≤ M →
      Real.exp (-(8 * (10 : ℝ) ^ 9) * (q.natDegree : ℝ) ^ 2 * M) ≤
        ‖((Real.pi / ω : ℝ) : ℂ) - ξ‖ := by
  refine ⟨(10 : ℝ) ^ 40, ?_⟩
  intro q ξ M hq_irred hd1 hd_max hξ hM_ge hlogM_le
  by_contra hlt
  rw [not_le] at hlt
  set d : ℕ := q.natDegree
  set θ : ℝ := Real.pi / ω
  have hω_pos : 0 < ω := by linarith
  have hθ_lo : 3 / 2 < θ := by
    have hpi3 : (3 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
    dsimp [θ]; rw [div_lt_div_iff₀ (by norm_num) hω_pos]; nlinarith
  have hθ_hi : θ < 4 := by
    have hpi4 : Real.pi < 4 := by linarith [Real.pi_lt_d2]
    dsimp [θ]; rw [div_lt_iff₀ hω_pos]; nlinarith
  have hd_r_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  have hd_r_le : (d : ℝ) ≤ 3 * (10 : ℝ) ^ 14 := by exact_mod_cast hd_max
  have hM_pos : 0 < M := by linarith
  have hclose_half : ‖(θ : ℂ) - ξ‖ < 1 / 2 := by
    have hexp : Real.exp (-(8 * (10 : ℝ) ^ 9) * (d : ℝ) ^ 2 * M) < 1 / 2 := by
      have harg : -(8 * (10 : ℝ) ^ 9) * (d : ℝ) ^ 2 * M ≤ -1 := by
        have hd2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith only [hd_r_ge1]
        nlinarith only [hd2, hM_ge]
      have he1 : Real.exp (-1 : ℝ) < 1 / 2 := by
        rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
        linarith [exp_one_gt_271]
      exact lt_of_le_of_lt (Real.exp_le_exp.mpr harg) he1
    exact lt_trans hlt hexp
  have hξ_norm : ‖ξ‖ ≤ 5 := by
    have htri : ‖ξ‖ ≤ ‖(θ : ℂ)‖ + ‖(θ : ℂ) - ξ‖ := by
      have := norm_sub_le (θ : ℂ) ((θ : ℂ) - ξ); simpa using this
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at htri
    linarith
  have hξ_ne : ξ ≠ 0 := by
    intro h0
    rw [h0, sub_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at hclose_half
    linarith
  set Q : ℕ := Nat.ceil M
  have hQ_ge : 10 ^ 40 ≤ Q := by
    have h1 : ((10 ^ 40 : ℕ) : ℝ) ≤ M := by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hM_ge
    exact_mod_cast (h1.trans (Nat.le_ceil M))
  have hQ_r : (10 : ℝ) ^ 40 ≤ (Q : ℝ) := by exact_mod_cast hQ_ge
  have hM_le_Q : M ≤ (Q : ℝ) := Nat.le_ceil M
  have hQ_lt_M1 : (Q : ℝ) < M + 1 := Nat.ceil_lt_add_one hM_pos.le
  have hM_le_expQ : (toC q).mahlerMeasure ≤ Real.exp (Q : ℝ) := by
    have hpos := mahlerMeasure_toC_pos hq_irred.ne_zero
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.mpr (hlogM_le.trans hM_le_Q)
  have hdiff_exp : ‖(θ : ℂ) - ξ‖ < Real.exp (-(7999 * (10 : ℝ) ^ 6) * (d : ℝ) ^ 2 * (Q : ℝ)) := by
    refine lt_of_lt_of_le hlt (Real.exp_le_exp.mpr ?_)
    have h1 : (7999 * (10 : ℝ) ^ 6) * (Q : ℝ) ≤ (8 * (10 : ℝ) ^ 9) * M := by
      nlinarith only [hQ_lt_M1, hM_ge]
    have hd2_nn : (0 : ℝ) ≤ (d : ℝ) ^ 2 := sq_nonneg _
    nlinarith only [h1, hd2_nn]
  -- Parameters
  set R₀ : ℕ := Nat.ceil (Real.sqrt (700 * (d : ℝ)))
  set K : ℕ := 310000 * d
  set L : ℕ := 110 * d * Q
  set S : ℕ := 3000 * d * Q
  have hR₀_ge10 : 10 ≤ R₀ := by
    have h1 : (10 : ℝ) ≤ Real.sqrt (700 * (d : ℝ)) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      nlinarith only [hd_r_ge1]
    have h2 : (10 : ℝ) ≤ (R₀ : ℝ) := h1.trans (Nat.le_ceil _)
    exact_mod_cast h2
  have hR₀_sq_lo : 700 * (d : ℝ) ≤ (R₀ : ℝ) ^ 2 := by
    have h1 : Real.sqrt (700 * (d : ℝ)) ≤ (R₀ : ℝ) := Nat.le_ceil _
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have hR₀_sq_hi : (R₀ : ℝ) ^ 2 ≤ 784 * (d : ℝ) := by
    have h1 : (R₀ : ℝ) < Real.sqrt (700 * (d : ℝ)) + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
    have h2 : Real.sqrt (700 * (d : ℝ)) ≤ 27 * Real.sqrt (d : ℝ) := by
      rw [Real.sqrt_mul (by norm_num)]
      have h700 : Real.sqrt 700 ≤ 27 := by
        rw [Real.sqrt_le_iff]; constructor <;> norm_num
      exact mul_le_mul_of_nonneg_right h700 (Real.sqrt_nonneg _)
    have h3 : (1 : ℝ) ≤ Real.sqrt (d : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
    have hR0_le : (R₀ : ℝ) ≤ 28 * Real.sqrt (d : ℝ) := by linarith
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hR0_le 2
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
    linarith
  have hN0_bounds := hdisk_card R₀ hR₀_ge10
  have hN0_hi_nat : (diskFinset R₀).card ≤ 2823 * d := by
    have h1 : ((diskFinset R₀).card : ℝ) ≤ (2823 * d : ℝ) := by
      nlinarith only [hN0_bounds.2, hR₀_sq_hi]
    exact_mod_cast h1
  have hN0_pos_nat : 1 ≤ (diskFinset R₀).card := by
    have h1 : (1 : ℝ) ≤ ((diskFinset R₀).card : ℝ) := by
      nlinarith only [hN0_bounds.1, hR₀_sq_lo, hd_r_ge1]
    exact_mod_cast h1
  have hK10 : 10 ≤ K := by dsimp [K]; omega
  have h10K_S : 10 * K ≤ S := by
    dsimp [K, S]
    calc 10 * (310000 * d) = 3100000 * d := by ring
      _ ≤ 3000 * d * 10 ^ 40 := by omega
      _ ≤ 3000 * d * Q := Nat.mul_le_mul_left (3000 * d) hQ_ge
  obtain ⟨D, hD1, hD_dvd, hD_exp⟩ := hlcm K S hK10 h10K_S
  have hK_r : (K : ℝ) = 310000 * (d : ℝ) := by dsimp [K]; push_cast; ring
  have hL_r : (L : ℝ) = 110 * (d : ℝ) * (Q : ℝ) := by dsimp [L]; push_cast; ring
  have hS_r : (S : ℝ) = 3000 * (d : ℝ) * (Q : ℝ) := by dsimp [S]; push_cast; ring
  have hlogK_le : Real.log (K : ℝ) ≤ 47 := by
    rw [Real.log_le_iff_le_exp (by positivity)]
    have h1 : (K : ℝ) ≤ (271 / 100 : ℝ) ^ 47 := by
      have h2 : 310000 * (3 * (10 : ℝ) ^ 14) ≤ (271 / 100 : ℝ) ^ 47 := by norm_num
      rw [hK_r]; linarith
    exact exp_bound_pos_nat (n := 47) (by omega) h1
  have hD_le_exp : (D : ℝ) ≤ Real.exp (177000 * (d : ℝ) * (Q : ℝ)) := by
    refine hD_exp.trans (Real.exp_le_exp.mpr ?_)
    have hdQ_nn : (0 : ℝ) ≤ (d : ℝ) * (Q : ℝ) := by positivity
    rw [hS_r]; nlinarith only [hlogK_le, hdQ_nn]
  -- Extract reduced Gaussian-integer Siegel matrix entries
  have hred_all : ∀ (pt : ℤ × ℤ) (k : Fin K) (l : Fin L) (s : Fin S) (j : Fin d),
      ∃ (U V : Fin d → ℤ),
        ((q.leadingCoeff : ℤ) : ℂ) ^ K * ((4 : ℕ) : ℂ) ^ K * (D : ℂ) *
            (ξ ^ j.1 * tauTaylor w b (zetaShift pt ξ) k.1 l.1 s.1) =
          ∑ r : Fin d, ((U r : ℂ) + (V r : ℂ) * Complex.I) * ξ ^ r.1 ∧
        ∀ r : Fin d,
          |(U r : ℝ)| ≤ (∑ i ∈ Finset.range (d + 1), |(q.coeff i : ℝ)|) ^ K *
            ((4 : ℝ) ^ K * (D : ℝ) * (((1 + 2 * ‖gaussPt pt‖) / 4 + 1 / 4) ^ k.1 *
              (3 / 2 : ℝ) ^ l.1 * ((s.1 : ℝ) + 1) * (8 : ℝ) ^ s.1)) ∧
          |(V r : ℝ)| ≤ (∑ i ∈ Finset.range (d + 1), |(q.coeff i : ℝ)|) ^ K *
            ((4 : ℝ) ^ K * (D : ℝ) * (((1 + 2 * ‖gaussPt pt‖) / 4 + 1 / 4) ^ k.1 *
              (3 / 2 : ℝ) ^ l.1 * ((s.1 : ℝ) + 1) * (8 : ℝ) ^ s.1)) :=
    fun pt k l s j => tauTaylor_reduced_gauss hd1 hξ hw_b hb_b hD_dvd pt k.isLt.le s.isLt.le j
  classical
  choose U_mat V_mat hUV_eq hUV_bd using hred_all
  have hdQ_pos : 0 < (d : ℝ) * (Q : ℝ) := by positivity
  have hq1_K : (∑ i ∈ Finset.range (d + 1), |(q.coeff i : ℝ)|) ^ K ≤
      Real.exp (310001 * (d : ℝ) * (Q : ℝ)) := by
    have hq1_le : ∑ i ∈ Finset.range (d + 1), |(q.coeff i : ℝ)| ≤ (2 : ℝ) ^ d * Real.exp (Q : ℝ) :=
      (l1_le_two_pow_mul_mahler q).trans (mul_le_mul_of_nonneg_left hM_le_expQ (by positivity))
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [exp_one_gt_271]
    have hq1_exp : ∑ i ∈ Finset.range (d + 1), |(q.coeff i : ℝ)| ≤ Real.exp ((d : ℝ) + (Q : ℝ)) := by
      calc ∑ i ∈ Finset.range (d + 1), |(q.coeff i : ℝ)|
          ≤ (2 : ℝ) ^ d * Real.exp (Q : ℝ) := hq1_le
        _ ≤ (Real.exp 1) ^ d * Real.exp (Q : ℝ) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h2e d) (Real.exp_pos _).le
        _ = Real.exp ((d : ℝ) + (Q : ℝ)) := by rw [← Real.exp_nat_mul, mul_one, ← Real.exp_add]
    calc (∑ i ∈ Finset.range (d + 1), |(q.coeff i : ℝ)|) ^ K
        ≤ (Real.exp ((d : ℝ) + (Q : ℝ))) ^ K :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) hq1_exp K
      _ = Real.exp ((K : ℝ) * ((d : ℝ) + (Q : ℝ))) := (Real.exp_nat_mul _ K).symm
      _ ≤ Real.exp (310001 * (d : ℝ) * (Q : ℝ)) := by
          apply Real.exp_le_exp.mpr; rw [hK_r]
          have h1 : 310000 * (d : ℝ) ≤ (Q : ℝ) := by nlinarith only [hd_r_le, hQ_r]
          nlinarith only [h1, hd_r_ge1]
  have h32_L : (3 / 2 : ℝ) ^ L ≤ Real.exp (110 * (d : ℝ) * (Q : ℝ)) := by
    have h1 : (3 / 2 : ℝ) ≤ Real.exp 1 := by linarith [exp_one_gt_271]
    calc (3 / 2 : ℝ) ^ L ≤ (Real.exp 1) ^ L := pow_le_pow_left₀ (by norm_num) h1 L
      _ = Real.exp ((L : ℝ) * 1) := (Real.exp_nat_mul 1 L).symm
      _ = Real.exp (110 * (d : ℝ) * (Q : ℝ)) := by rw [hL_r]; ring_nf
  have h8_S : (8 : ℝ) ^ S ≤ Real.exp (9000 * (d : ℝ) * (Q : ℝ)) := by
    have h1 : (8 : ℝ) ≤ Real.exp 3 := exp_bound_pos_nat (n := 3) (by omega) (by norm_num)
    calc (8 : ℝ) ^ S ≤ (Real.exp 3) ^ S := pow_le_pow_left₀ (by norm_num) h1 S
      _ = Real.exp ((S : ℝ) * 3) := (Real.exp_nat_mul 3 S).symm
      _ = Real.exp (9000 * (d : ℝ) * (Q : ℝ)) := by rw [hS_r]; ring_nf
  have hS_exp : (S : ℝ) ≤ Real.exp ((d : ℝ) * (Q : ℝ)) := by
    have h2 : 1 + ((d : ℝ) * (Q : ℝ)) + ((d : ℝ) * (Q : ℝ)) ^ 2 / 2 ≤ Real.exp ((d : ℝ) * (Q : ℝ)) :=
      Real.quadratic_le_exp_of_nonneg hdQ_pos.le
    have h6k : (6000 : ℝ) ≤ (d : ℝ) * (Q : ℝ) := by nlinarith only [hd_r_ge1, hQ_r]
    have hsq : 6000 * ((d : ℝ) * (Q : ℝ)) ≤ ((d : ℝ) * (Q : ℝ)) ^ 2 := by nlinarith only [h6k, hdQ_pos]
    have hmul : 3000 * (d : ℝ) * (Q : ℝ) = 3000 * ((d : ℝ) * (Q : ℝ)) := by ring
    rw [hS_r, hmul]; linarith only [h2, hsq, hdQ_pos]
  have hKLd_exp : ((K * L * d : ℕ) : ℝ) ≤ Real.exp ((d : ℝ) * (Q : ℝ)) := by
    have h1 : ((K * L * d : ℕ) : ℝ) = 34100000 * (d : ℝ) ^ 3 * (Q : ℝ) := by
      push_cast; rw [hK_r, hL_r]; ring
    have h2 : 1 + ((d : ℝ) * (Q : ℝ)) + ((d : ℝ) * (Q : ℝ)) ^ 2 / 2 ≤ Real.exp ((d : ℝ) * (Q : ℝ)) :=
      Real.quadratic_le_exp_of_nonneg hdQ_pos.le
    have hd3 : 34100000 * (d : ℝ) ^ 3 ≤ ((d : ℝ) ^ 2 * (Q : ℝ)) / 2 := by
      have hd_le_Q : 68200000 * (d : ℝ) ≤ (Q : ℝ) := by nlinarith only [hd_r_le, hQ_r]
      nlinarith only [hd_le_Q, hd_r_ge1]
    rw [h1]; nlinarith only [h2, hd3, hQ_r, hd_r_ge1]
  have hUV_bound_R0 : ∀ pt ∈ diskFinset R₀, ∀ (k : Fin K) (l : Fin L) (s : Fin S) (j r : Fin d),
      |(U_mat pt k l s j r : ℝ)| ≤ Real.exp (496113 * (d : ℝ) * (Q : ℝ)) ∧
      |(V_mat pt k l s j r : ℝ)| ≤ Real.exp (496113 * (d : ℝ) * (Q : ℝ)) := by
    intro pt hpt k l s j r
    have hpt_le : ‖gaussPt pt‖ ≤ (10 : ℝ) ^ 10 := by
      have h1 := norm_gaussPt_le_of_mem hpt
      have h2 : (R₀ : ℝ) ≤ (10 : ℝ) ^ 10 := by
        have hsq : (R₀ : ℝ) ^ 2 ≤ 784 * (3 * (10 : ℝ) ^ 14) := by linarith
        nlinarith only [hsq, Nat.cast_nonneg (α := ℝ) R₀]
      linarith
    have h4a : (4 : ℝ) ^ K * ((1 + 2 * ‖gaussPt pt‖) / 4 + 1 / 4) ^ k.1 ≤
        Real.exp ((d : ℝ) * (Q : ℝ)) := by
      have hle_base : (1 + 2 * ‖gaussPt pt‖) / 4 + 1 / 4 ≤ 1 + 2 * ‖gaussPt pt‖ := by
        linarith [norm_nonneg (gaussPt pt)]
      have hge1 : (1 : ℝ) ≤ 1 + 2 * ‖gaussPt pt‖ := by linarith [norm_nonneg (gaussPt pt)]
      have hkp : ((1 + 2 * ‖gaussPt pt‖) / 4 + 1 / 4) ^ k.1 ≤ (1 + 2 * ‖gaussPt pt‖) ^ K :=
        (pow_le_pow_left₀ (by positivity) hle_base k.1).trans (pow_le_pow_right₀ hge1 k.isLt.le)
      have h4b : 4 * (1 + 2 * ‖gaussPt pt‖) ≤ Real.exp 26 := by
        have h2 : 4 * (1 + 2 * ‖gaussPt pt‖) ≤ (271 / 100 : ℝ) ^ 26 := by
          have : 4 * (1 + 2 * (10 : ℝ) ^ 10) ≤ (271 / 100 : ℝ) ^ 26 := by norm_num
          linarith
        exact exp_bound_pos_nat (n := 26) (by omega) h2
      calc (4 : ℝ) ^ K * ((1 + 2 * ‖gaussPt pt‖) / 4 + 1 / 4) ^ k.1
          ≤ (4 : ℝ) ^ K * (1 + 2 * ‖gaussPt pt‖) ^ K := mul_le_mul_of_nonneg_left hkp (by positivity)
        _ = (4 * (1 + 2 * ‖gaussPt pt‖)) ^ K := (mul_pow _ _ K).symm
        _ ≤ (Real.exp 26) ^ K := pow_le_pow_left₀ (by positivity) h4b K
        _ = Real.exp ((K : ℝ) * 26) := (Real.exp_nat_mul 26 K).symm
        _ ≤ Real.exp ((d : ℝ) * (Q : ℝ)) := by
            apply Real.exp_le_exp.mpr; rw [hK_r]; nlinarith only [hd_r_ge1, hQ_r]
    have hcommon :
        (∑ i ∈ Finset.range (d + 1), |(q.coeff i : ℝ)|) ^ K *
          ((4 : ℝ) ^ K * (D : ℝ) * (((1 + 2 * ‖gaussPt pt‖) / 4 + 1 / 4) ^ k.1 *
            (3 / 2 : ℝ) ^ l.1 * ((s.1 : ℝ) + 1) * (8 : ℝ) ^ s.1)) ≤
        Real.exp (496113 * (d : ℝ) * (Q : ℝ)) := by
      have h32' : (3 / 2 : ℝ) ^ l.1 ≤ Real.exp (110 * (d : ℝ) * (Q : ℝ)) :=
        (pow_le_pow_right₀ (by norm_num) l.isLt.le).trans h32_L
      have h8s' : (8 : ℝ) ^ s.1 ≤ Real.exp (9000 * (d : ℝ) * (Q : ℝ)) :=
        (pow_le_pow_right₀ (by norm_num) s.isLt.le).trans h8_S
      have hs1 : (s.1 : ℝ) + 1 ≤ Real.exp ((d : ℝ) * (Q : ℝ)) :=
        (by exact_mod_cast s.isLt : (s.1 : ℝ) + 1 ≤ (S : ℝ)).trans hS_exp
      have hrearr :
          (∑ i ∈ Finset.range (d + 1), |(q.coeff i : ℝ)|) ^ K *
            ((4 : ℝ) ^ K * (D : ℝ) * (((1 + 2 * ‖gaussPt pt‖) / 4 + 1 / 4) ^ k.1 *
              (3 / 2 : ℝ) ^ l.1 * ((s.1 : ℝ) + 1) * (8 : ℝ) ^ s.1)) =
          (∑ i ∈ Finset.range (d + 1), |(q.coeff i : ℝ)|) ^ K *
            ((4 : ℝ) ^ K * ((1 + 2 * ‖gaussPt pt‖) / 4 + 1 / 4) ^ k.1) *
            (D : ℝ) * (3 / 2 : ℝ) ^ l.1 * ((s.1 : ℝ) + 1) * (8 : ℝ) ^ s.1 := by ring
      rw [hrearr]
      have hD_nn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg _
      have h1 := mul_le_mul hq1_K h4a (by positivity) (Real.exp_pos _).le
      have h2 := mul_le_mul h1 hD_le_exp hD_nn (by positivity)
      have h3 := mul_le_mul h2 h32' (by positivity) (by positivity)
      have h4 := mul_le_mul h3 hs1 (by positivity) (by positivity)
      have h5 := mul_le_mul h4 h8s' (by positivity) (by positivity)
      refine h5.trans_eq ?_
      simp only [← Real.exp_add]; ring_nf
    exact ⟨(hUV_bd pt k l s j r).1.trans hcommon, (hUV_bd pt k l s j r).2.trans hcommon⟩
  -- Build Siegel matrix and invoke siegel_int
  let eCol : Fin (K * L * d) ≃ Fin K × Fin L × Fin d :=
    (Fintype.equivFinOfCardEq (by simp only [Fintype.card_prod, Fintype.card_fin]; ring)).symm
  let eRow : Fin (2 * (diskFinset R₀).card * S * d) ≃
      (Bool × {p // p ∈ diskFinset R₀} × Fin S × Fin d) :=
    (Fintype.equivFinOfCardEq (by
      simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe, Fintype.card_fin]; ring)).symm
  let A_mat : Fin (2 * (diskFinset R₀).card * S * d) → Fin (K * L * d) → ℤ := fun i j =>
    let row := eRow i
    let klj := eCol j
    if row.1 then U_mat row.2.1.1 klj.1 klj.2.1 row.2.2.1 klj.2.2 row.2.2.2
    else V_mat row.2.1.1 klj.1 klj.2.1 row.2.2.1 klj.2.2 row.2.2.2
  let M_siegel : ℕ := Nat.ceil (Real.exp (496114 * (d : ℝ) * (Q : ℝ)))
  have hM_ge1 : 1 ≤ M_siegel := by
    have : (1 : ℝ) ≤ (M_siegel : ℝ) := (Real.one_le_exp (by positivity)).trans (Nat.le_ceil _)
    exact_mod_cast this
  have hA_row : ∀ i : Fin (2 * (diskFinset R₀).card * S * d),
      ∑ j : Fin (K * L * d), (A_mat i j).natAbs ≤ M_siegel := by
    intro i
    have hreal : (∑ j : Fin (K * L * d), ((A_mat i j).natAbs : ℝ)) ≤ (M_siegel : ℝ) := by
      calc ∑ j : Fin (K * L * d), ((A_mat i j).natAbs : ℝ)
          ≤ ∑ _j : Fin (K * L * d), Real.exp (496113 * (d : ℝ) * (Q : ℝ)) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hcast : ((A_mat i j).natAbs : ℝ) = |(A_mat i j : ℝ)| := by
              rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
            rw [hcast]; dsimp [A_mat]
            split_ifs
            · exact (hUV_bound_R0 _ (eRow i).2.1.2 _ _ _ _ _).1
            · exact (hUV_bound_R0 _ (eRow i).2.1.2 _ _ _ _ _).2
        _ = ((K * L * d : ℕ) : ℝ) * Real.exp (496113 * (d : ℝ) * (Q : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ Real.exp ((d : ℝ) * (Q : ℝ)) * Real.exp (496113 * (d : ℝ) * (Q : ℝ)) :=
            mul_le_mul_of_nonneg_right hKLd_exp (Real.exp_pos _).le
        _ = Real.exp (496114 * (d : ℝ) * (Q : ℝ)) := by rw [← Real.exp_add]; ring_nf
        _ ≤ (M_siegel : ℝ) := Nat.le_ceil _
    exact_mod_cast hreal
  have h2mn : 2 * (2 * (diskFinset R₀).card * S * d) ≤ K * L * d := by
    have h1 : 4 * (diskFinset R₀).card * S ≤ K * L := by
      dsimp [K, L, S]
      calc 4 * (diskFinset R₀).card * (3000 * d * Q)
          ≤ 4 * (2823 * d) * (3000 * d * Q) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hN0_hi_nat)
        _ = 33876000 * d * d * Q := by ring
        _ ≤ 34100000 * d * d * Q := Nat.mul_le_mul_right Q
            (Nat.mul_le_mul_right d (Nat.mul_le_mul_right d (by omega)))
        _ = 310000 * d * (110 * d * Q) := by ring
    calc 2 * (2 * (diskFinset R₀).card * S * d)
        = (4 * (diskFinset R₀).card * S) * d := by ring
      _ ≤ (K * L) * d := Nat.mul_le_mul_right d h1
  have hm1 : 1 ≤ 2 * (diskFinset R₀).card * S * d := by
    have hS1 : 1 ≤ S := by dsimp [S]; exact Nat.mul_pos (Nat.mul_pos (by omega) hd1) (by omega)
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hN0_pos_nat) hS1) hd1
  obtain ⟨x_vec, hx_ne, hx_abs, hx_van⟩ := siegel_int hm1 h2mn hM_ge1 A_mat hA_row
  let y : Fin K × Fin L × Fin d → ℤ := fun klj => x_vec (eCol.symm klj)
  have hy_ne : y ≠ 0 := by
    intro h0; apply hx_ne; funext j
    have := congrFun h0 (eCol j); simpa [y] using this
  have hy_abs : ∀ idx, |(y idx : ℝ)| ≤ Real.exp (496115 * (d : ℝ) * (Q : ℝ)) := by
    intro idx
    have h1 := hx_abs (eCol.symm idx)
    have h2 : (M_siegel : ℝ) ≤ Real.exp (496115 * (d : ℝ) * (Q : ℝ)) := by
      have hceil : (M_siegel : ℝ) < Real.exp (496114 * (d : ℝ) * (Q : ℝ)) + 1 :=
        Nat.ceil_lt_add_one (Real.exp_pos _).le
      have h1_le : (1 : ℝ) ≤ Real.exp (496114 * (d : ℝ) * (Q : ℝ)) := Real.one_le_exp (by positivity)
      have h2_le : (2 : ℝ) ≤ Real.exp ((d : ℝ) * (Q : ℝ)) := by
        have := Real.add_one_le_exp ((d : ℝ) * (Q : ℝ)); nlinarith only [this, hd_r_ge1, hQ_r]
      calc (M_siegel : ℝ) ≤ Real.exp (496114 * (d : ℝ) * (Q : ℝ)) + Real.exp (496114 * (d : ℝ) * (Q : ℝ)) := by linarith
        _ = 2 * Real.exp (496114 * (d : ℝ) * (Q : ℝ)) := by ring
        _ ≤ Real.exp ((d : ℝ) * (Q : ℝ)) * Real.exp (496114 * (d : ℝ) * (Q : ℝ)) :=
            mul_le_mul_of_nonneg_right h2_le (Real.exp_pos _).le
        _ = Real.exp (496115 * (d : ℝ) * (Q : ℝ)) := by rw [← Real.exp_add]; ring_nf
    exact h1.trans h2
  have hvan_R0 : ∀ pt ∈ diskFinset R₀, ∀ s < S,
      ∑ k : Fin K, ∑ l : Fin L,
        (∑ j : Fin d, (y (k, l, j) : ℂ) * ξ ^ j.1) *
          tauTaylor w b (zetaShift pt ξ) k.1 l.1 s = 0 := by
    intro pt hpt s hs
    have hfac_ne : ((q.leadingCoeff : ℤ) : ℂ) ^ K * ((4 : ℕ) : ℂ) ^ K * (D : ℂ) ≠ 0 := by
      have hlc : ((q.leadingCoeff : ℤ) : ℂ) ≠ 0 :=
        Int.cast_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hq_irred.ne_zero)
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero K hlc) (pow_ne_zero K (by norm_num)))
        (by exact_mod_cast (by omega : D ≠ 0))
    have hmul0 :
        ((q.leadingCoeff : ℤ) : ℂ) ^ K * ((4 : ℕ) : ℂ) ^ K * (D : ℂ) *
          (∑ k : Fin K, ∑ l : Fin L,
            (∑ j : Fin d, (y (k, l, j) : ℂ) * ξ ^ j.1) *
              tauTaylor w b (zetaShift pt ξ) k.1 l.1 s) = 0 := by
      have h1 :
          ((q.leadingCoeff : ℤ) : ℂ) ^ K * ((4 : ℕ) : ℂ) ^ K * (D : ℂ) *
            (∑ k : Fin K, ∑ l : Fin L,
              (∑ j : Fin d, (y (k, l, j) : ℂ) * ξ ^ j.1) *
                tauTaylor w b (zetaShift pt ξ) k.1 l.1 s) =
          ∑ klj : Fin K × Fin L × Fin d,
            (y klj : ℂ) * (((q.leadingCoeff : ℤ) : ℂ) ^ K * ((4 : ℕ) : ℂ) ^ K * (D : ℂ) *
              (ξ ^ klj.2.2.1 * tauTaylor w b (zetaShift pt ξ) klj.1.1 klj.2.1.1 s)) := by
        rw [Finset.mul_sum, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [h1, ← eCol.sum_comp]
      have h2 :
          ∑ idx : Fin (K * L * d),
            (y (eCol idx) : ℂ) * (((q.leadingCoeff : ℤ) : ℂ) ^ K * ((4 : ℕ) : ℂ) ^ K * (D : ℂ) *
              (ξ ^ (eCol idx).2.2.1 * tauTaylor w b (zetaShift pt ξ) (eCol idx).1.1 (eCol idx).2.1.1 s)) =
          ∑ r : Fin d,
            (((∑ idx : Fin (K * L * d), U_mat pt (eCol idx).1 (eCol idx).2.1 ⟨s, hs⟩ (eCol idx).2.2 r * x_vec idx : ℤ) : ℂ) +
             ((∑ idx : Fin (K * L * d), V_mat pt (eCol idx).1 (eCol idx).2.1 ⟨s, hs⟩ (eCol idx).2.2 r * x_vec idx : ℤ) : ℂ) *
               Complex.I) * ξ ^ r.1 := by
        have hstep : ∀ idx : Fin (K * L * d),
            (y (eCol idx) : ℂ) * (((q.leadingCoeff : ℤ) : ℂ) ^ K * ((4 : ℕ) : ℂ) ^ K * (D : ℂ) *
              (ξ ^ (eCol idx).2.2.1 * tauTaylor w b (zetaShift pt ξ) (eCol idx).1.1 (eCol idx).2.1.1 s)) =
            ∑ r : Fin d,
              (x_vec idx : ℂ) * ((U_mat pt (eCol idx).1 (eCol idx).2.1 ⟨s, hs⟩ (eCol idx).2.2 r : ℂ) +
                (V_mat pt (eCol idx).1 (eCol idx).2.1 ⟨s, hs⟩ (eCol idx).2.2 r : ℂ) * Complex.I) * ξ ^ r.1 := by
          intro idx
          rw [hUV_eq pt (eCol idx).1 (eCol idx).2.1 ⟨s, hs⟩ (eCol idx).2.2, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by dsimp [y]; rw [Equiv.symm_apply_apply]; ring
        simp_rw [hstep]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        push_cast
        rw [add_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun idx _ => by ring
      rw [h2]
      refine Finset.sum_eq_zero fun r _ => ?_
      have hU0 : ∑ idx : Fin (K * L * d),
          U_mat pt (eCol idx).1 (eCol idx).2.1 ⟨s, hs⟩ (eCol idx).2.2 r * x_vec idx = 0 := by
        have h := hx_van (eRow.symm (true, ⟨pt, hpt⟩, ⟨s, hs⟩, r))
        simpa [A_mat] using h
      have hV0 : ∑ idx : Fin (K * L * d),
          V_mat pt (eCol idx).1 (eCol idx).2.1 ⟨s, hs⟩ (eCol idx).2.2 r * x_vec idx = 0 := by
        have h := hx_van (eRow.symm (false, ⟨pt, hpt⟩, ⟨s, hs⟩, r))
        simpa [A_mat] using h
      rw [hU0, hV0]; simp
    exact (mul_eq_zero.mp hmul0).resolve_left hfac_ne
  exact root_measure_after_siegel hω_ge1 hω_le2 hE₀_diff hE₁_diff hE₂_diff
    hE₀_b hE₁_b hE₂_b hw1 hw_b hb_b hbridge hdisk_card hhermite
    hq_irred hd1 hd_max hξ hξ_norm hξ_ne hQ_ge hM_le_expQ hdiff_exp
    hR₀_ge10 hR₀_sq_lo rfl rfl rfl hD1 hD_dvd hD_le_exp y hy_ne hy_abs hvan_R0

end RootMeasure


theorem main : H1 → H2 → H3 →
    OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro h1 h2 h3
  set ω : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)
  rcases h1 with
    ⟨hω_ge1, hω_le2, E₀, E₁, E₂, w, b,
      hE₀_diff, hE₁_diff, hE₂_diff, hE₀_b, hE₁_b, hE₂_b, hw1, hw_b, hb_b, hbridge⟩
  rcases h3 with ⟨hdisk_card, hhermite⟩
  have hroot := root_measure_pi_div_omega hω_ge1 hω_le2 hE₀_diff hE₁_diff hE₂_diff
    hE₀_b hE₁_b hE₂_b hw1 hw_b hb_b hbridge h2 hdisk_card hhermite
  obtain ⟨H₁, hH₁⟩ := poly_measure_of_root_measure (3 * 10 ^ 14) (by norm_num) (Real.pi / ω) hroot
  refine ⟨H₁, ?_⟩
  intro D H p hD2 hDmax hH hp_ne hp_deg hp_coeff
  exact hH₁ D H p (by omega) hDmax hH hp_ne hp_deg hp_coeff

end OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1
