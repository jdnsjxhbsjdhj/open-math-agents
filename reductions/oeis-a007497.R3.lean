import OMAStatements.S_oeis_a007497

-- Credit: @Ethant35
/-!
# A007497 using a linear cutoff for divisor and prime tests

The three sufficient conditions below are inequalities in the rationals
or naturals. At index n they require the current term only, and test
divisors up to n and prime bases up to 16n.

For the lower bound, keep just the small divisors in the reciprocal sum.
For the upper bound, the preceding ratio bounds give a(n) ≤ n^n.
There can then be at most n prime factors above 16n, so the omitted
Euler factors cost at most 16/15 by Bernoulli's inequality.

For the congruence, the exact 3-adic valuation of the sum of divisors
is computed from prime residues and multiplicities by lifting the
exponent. Keeping only the contributions up to 16n suffices if their
sum is at least two.
-/

namespace OMA.R_oeis_a007497_R3

open OMA.S_oeis_a007497 ArithmeticFunction

/-- The harmonic mass of small divisors of the current term. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    harmonic n / 2 - 1 / 4 ≤
      ∑ d ∈ (Finset.Icc 1 n).filter (fun d => d ∣ a n), (d : ℚ)⁻¹

/-- A truncated Euler product, with no need for the exponents. -/
def H2 : Prop :=
  ∀ n : ℕ, 11 ≤ n →
    (∏ p ∈ (Finset.Icc 2 (16*n)).filter (fun p => p.Prime ∧ p ∣ a n),
      (p : ℚ) / ((p : ℚ) - 1)) ≤ (15 / 8) * (harmonic n - 1)

/-- Small prime bases contributing to the next term at 3. -/
def H3 : Prop :=
  ∀ n : ℕ, 34 ≤ n →
    2 ≤ ∑ p ∈ (Finset.Icc 2 (16*n)).filter (fun p => p.Prime ∧ p ∣ a n),
      let t := padicValNat p (a n) + 1
      if p % 3 = 1 then padicValNat 3 t
      else if p % 3 = 2 ∧ Even t then padicValNat 3 (p+1) + padicValNat 3 t
      else 0

lemma step_eq {n : ℕ} (hn : 1 ≤ n) : a (n+1) = sigma 1 (a n) := by
  cases n with
  | zero => omega
  | succ j => rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/814710bd0373dbc0282a05453d14a9bfda27df4d/reductions/oeis-a007497.R1.H1.R1.lean#L317-L335 (via LTS Wiki)
private lemma a_ge_two : ∀ n : ℕ, 2 ≤ a n
  | 0 => by simp [a]
  | 1 => by simp [a]
  | n + 2 => by
    have ih := a_ge_two (n + 1)
    change 2 ≤ ArithmeticFunction.sigma 1 (a (n + 1))
    rw [ArithmeticFunction.sigma_apply]
    simp only [pow_one]
    have h1 : 1 ∈ (a (n + 1)).divisors := Nat.one_mem_divisors.mpr (by omega)
    have hm : a (n + 1) ∈ (a (n + 1)).divisors := Nat.mem_divisors_self _ (by omega)
    have hne : (1 : ℕ) ≠ a (n + 1) := by omega
    have hle : ∑ d ∈ ({1, a (n + 1)} : Finset ℕ), d ≤
        ∑ d ∈ (a (n + 1)).divisors, d := by
      apply Finset.sum_le_sum_of_subset
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    rw [Finset.sum_pair hne] at hle
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/814710bd0373dbc0282a05453d14a9bfda27df4d/reductions/oeis-a007497.R1.H1.R1.H2.R1.lean#L42-L48 (via LTS Wiki)
private lemma sigma_eq_prod_primeFactors {m : ℕ} (hm : m ≠ 0) :
    ArithmeticFunction.sigma 1 m =
      ∏ p ∈ m.primeFactors, ArithmeticFunction.sigma 1 (p ^ m.factorization p) := by
  rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hm]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [ArithmeticFunction.sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)]
  simp only [mul_one]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/814710bd0373dbc0282a05453d14a9bfda27df4d/reductions/oeis-a007497.R1.H2.R1.lean#L397-L455 (via LTS Wiki)
private lemma sigma_div_lt_euler {m : ℕ} (hm : 2 ≤ m) :
    (ArithmeticFunction.sigma 1 m : ℝ) / m <
      ∏ p ∈ m.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
  have hm0 : m ≠ 0 := by omega
  have hm_prod : (∏ p ∈ m.primeFactors, p ^ m.factorization p) = m := by
    rw [← Nat.support_factorization]
    exact Nat.prod_factorization_pow_eq_self hm0
  have hσ_prod : ArithmeticFunction.sigma 1 m =
      ∏ p ∈ m.primeFactors, ArithmeticFunction.sigma 1 (p ^ m.factorization p) := by
    conv_lhs => rw [← hm_prod]
    refine ArithmeticFunction.isMultiplicative_sigma.map_prod _ m.primeFactors ?_
    intro p hp q hq hpq
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _
  have hnum : (ArithmeticFunction.sigma 1 m : ℝ) =
      ∏ p ∈ m.primeFactors, (ArithmeticFunction.sigma 1 (p ^ m.factorization p) : ℝ) := by
    rw [hσ_prod, Nat.cast_prod]
  have hden : (m : ℝ) = ∏ p ∈ m.primeFactors, (p ^ m.factorization p : ℝ) := by
    conv_lhs => rw [← hm_prod]
    push_cast
    rfl
  have hcast : (ArithmeticFunction.sigma 1 m : ℝ) / m =
      ∏ p ∈ m.primeFactors, ((ArithmeticFunction.sigma 1 (p ^ m.factorization p) : ℝ) /
        (p ^ m.factorization p : ℝ)) := by
    rw [hnum, hden, Finset.prod_div_distrib]
  rw [hcast]
  have hne : m.primeFactors.Nonempty := by
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpd, hm0⟩⟩
  refine Finset.prod_lt_prod_of_nonempty ?_ ?_ hne
  · intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hpe_pos : (0 : ℝ) < (p : ℝ) ^ m.factorization p := by
      have : (0 : ℝ) < p := by exact_mod_cast hp_prime.pos
      positivity
    have hσ_pos : (0 : ℝ) < (ArithmeticFunction.sigma 1 (p ^ m.factorization p) : ℝ) := by
      rw [ArithmeticFunction.sigma_apply_prime_pow hp_prime]
      have h0 : 1 ≤ ∑ j ∈ Finset.range (m.factorization p + 1), p ^ (j * 1) := by
        have hmem : 0 ∈ Finset.range (m.factorization p + 1) := Finset.mem_range.mpr (by omega)
        have hle := Finset.single_le_sum (f := fun j => p ^ (j * 1)) (fun _ _ => by positivity) hmem
        simpa using hle
      exact_mod_cast h0
    exact div_pos hσ_pos hpe_pos
  · intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_prime.two_le
    have hp_sub : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hpe_pos : (0 : ℝ) < (p : ℝ) ^ m.factorization p := by positivity
    rw [ArithmeticFunction.sigma_apply_prime_pow hp_prime]
    simp only [mul_one]
    have hgeom : (∑ j ∈ Finset.range (m.factorization p + 1), (p : ℝ) ^ j) * ((p : ℝ) - 1) =
        (p : ℝ) ^ (m.factorization p + 1) - 1 := geom_sum_mul _ _
    have hlt_mul : (∑ j ∈ Finset.range (m.factorization p + 1), (p : ℝ) ^ j) * ((p : ℝ) - 1) <
        (p : ℝ) * (p : ℝ) ^ m.factorization p := by
      rw [hgeom, pow_succ']
      linarith
    push_cast
    rw [div_lt_div_iff₀ hpe_pos hp_sub]
    nlinarith

lemma reciprocal_sum (m : ℕ) (hm : m ≠ 0) :
    (sigma 1 m : ℝ) / m = ∑ d ∈ m.divisors, (d : ℝ)⁻¹ := by
  rw [sigma_eq_sum_div, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
  rw [pow_one, Nat.cast_div (Nat.dvd_of_mem_divisors hd) hd']
  field_simp

lemma lower (h : H1) (n : ℕ) (hn : 2 ≤ n) :
    (1 / 2 : ℝ) * Real.log n < (a (n+1) : ℝ) / a n := by
  have hm : a n ≠ 0 := by have := a_ge_two n; omega
  rw [step_eq (by omega : 1 ≤ n), reciprocal_sum _ hm]
  have hγ := Real.one_half_lt_eulerMascheroniConstant.trans
    (Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' n)
  rw [Real.eulerMascheroniSeq', if_neg (by omega : n ≠ 0)] at hγ
  have hs := (Rat.cast_le (K := ℝ)).mpr (h n hn)
  push_cast at hs
  have sub : (Finset.Icc 1 n).filter (fun d => d ∣ a n) ⊆ (a n).divisors := by
    intro d hd
    exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd).2,hm⟩
  refine lt_of_lt_of_le ?_ (Finset.sum_le_sum_of_subset_of_nonneg sub
    (f := fun d : ℕ => (d : ℝ)⁻¹) (fun d _ _ => inv_nonneg.mpr (Nat.cast_nonneg d)))
  linarith only [hγ, hs]

lemma small_support (m n : ℕ) (hm : m ≠ 0) :
    (Finset.Icc 2 (16*n)).filter (fun p => p.Prime ∧ p ∣ m) =
      m.primeFactors.filter (fun p => p ≤ 16*n) := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primeFactors]
  exact ⟨fun h => ⟨⟨h.2.1,h.2.2,hm⟩,h.1.2⟩,
    fun h => ⟨⟨h.1.1.two_le,h.2⟩,h.1.1,h.1.2.1⟩⟩

/-- A size bound controls the number of large prime factors, regardless
of their exponents. -/
lemma large_count {m n : ℕ} (hm : m ≠ 0) (hn : 2 ≤ n) (cap : m ≤ n^n) :
    (m.primeFactors.filter fun p => ¬ p ≤ 16*n).card ≤ n := by
  let S := m.primeFactors.filter fun p => ¬ p ≤ 16*n
  have dvd : (∏ p ∈ S, p) ∣ m :=
    (Finset.prod_dvd_prod_of_subset S m.primeFactors (fun p => p)
      (Finset.filter_subset _ _)).trans (Nat.prod_primeFactors_dvd m)
  apply (Nat.pow_le_pow_iff_right (show 1 < n by omega)).mp
  calc
    n^S.card = ∏ _ ∈ S, n := by rw [Finset.prod_const]
    _ ≤ ∏ p ∈ S, p := by
      apply Finset.prod_le_prod'
      intro p hp
      have := (Finset.mem_filter.mp hp).2
      omega
    _ ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) dvd
    _ ≤ n^n := cap

lemma euler_tail (S : Finset ℕ) (n : ℕ) (hn : 2 ≤ n) (hc : S.card ≤ n)
    (large : ∀ p ∈ S, 16*n < p) :
    (∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1))) ≤ 16/15 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  let δ : ℝ := (16*(n : ℝ))⁻¹
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hδ' : δ ≤ 1 := by
    unfold δ
    exact inv_le_one_of_one_le₀ (by linarith)
  have key : 15 / 16 ≤ 1 + (S.card : ℝ) * (-δ) := by
    have hcn : (S.card : ℝ) ≤ n := by exact_mod_cast hc
    have heq : (n : ℝ) * δ = 1/16 := by unfold δ; field_simp
    nlinarith [mul_le_mul_of_nonneg_right hcn hδ]
  have bounds (p : ℕ) (hp : p ∈ S) : 16*(n : ℝ) < p := by exact_mod_cast large p hp
  have price : (15 / 16 : ℝ) ≤ ∏ p ∈ S, (1 - (p : ℝ)⁻¹) := by
    refine key.trans ((one_add_mul_le_pow (by linarith : -2 ≤ -δ) S.card).trans ?_)
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod
    · intro p hp
      linarith
    · intro p hp
      have hle : (p : ℝ)⁻¹ ≤ δ :=
        inv_anti₀ (by positivity : 0 < 16*(n : ℝ)) (bounds p hp).le
      linarith
  have mul : (∏ p ∈ S, ((p : ℝ) / ((p : ℝ)-1))) *
      (∏ p ∈ S, (1 - (p : ℝ)⁻¹)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun p hp => ?_
    have hp' := bounds p hp
    have hpn : (p : ℝ) ≠ 0 := by linarith
    have hpd : (p : ℝ)-1 ≠ 0 := by linarith
    field_simp
  have nn : 0 ≤ ∏ p ∈ S, ((p : ℝ) / ((p : ℝ)-1)) := by
    apply Finset.prod_nonneg
    intro p hp
    exact div_nonneg (by positivity) (by have := bounds p hp; linarith)
  linarith only [mul, mul_le_mul_of_nonneg_left price nn]

lemma upper_step (h : H2) (n : ℕ) (hn : 11 ≤ n) (cap : a n ≤ n^n) :
    (a (n+1) : ℝ) / a n < 2 * Real.log n := by
  have hm : a n ≠ 0 := by have := a_ge_two n; omega
  have hm' := a_ge_two n
  let P := (a n).primeFactors
  let S := P.filter fun p => p ≤ 16*n
  let T := P.filter fun p => ¬ p ≤ 16*n
  let f := fun p : ℕ => (p : ℝ) / ((p : ℝ) - 1)
  have ht : (∏ p ∈ T, f p) ≤ 16/15 := by
    apply euler_tail T n (by omega) (large_count hm (by omega) cap)
    exact fun p hp => lt_of_not_ge (Finset.mem_filter.mp hp).2
  have hs : (∏ p ∈ S, f p) ≤ (15/8) * (↑(harmonic n) - (1 : ℝ)) := by
    have small := h n hn
    rw [small_support _ _ hm] at small
    have he := (Rat.cast_le (K := ℝ)).mpr small
    push_cast at he
    exact he
  have nn : 0 ≤ ∏ p ∈ S, f p := by
    apply Finset.prod_nonneg
    intro p hp
    have hp' := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp'
    exact div_nonneg (by positivity) (by linarith)
  rw [step_eq (by omega : 1 ≤ n)]
  calc
    _ < ∏ p ∈ P, f p := sigma_div_lt_euler hm'
    _ = (∏ p ∈ S, f p) * ∏ p ∈ T, f p :=
      (Finset.prod_filter_mul_prod_filter_not P (fun p => p ≤ 16*n) f).symm
    _ ≤ (∏ p ∈ S, f p) * (16/15) := mul_le_mul_of_nonneg_left ht nn
    _ ≤ 2 * Real.log n := by linarith only [hs, harmonic_le_one_add_log n]

set_option maxHeartbeats 2000000 in
private lemma start_upper (n : ℕ) (hn : 2 ≤ n) (hsmall : n < 11) :
    (a (n+1) : ℝ) / a n < 2 * Real.log n := by
  have table : a 2 = 3 ∧ a 3 = 4 ∧ a 4 = 7 ∧ a 5 = 8 ∧ a 6 = 15 ∧
      a 7 = 24 ∧ a 8 = 60 ∧ a 9 = 168 ∧ a 10 = 480 ∧ a 11 = 1512 := by decide
  obtain ⟨e₂,e₃,e₄,e₅,e₆,e₇,e₈,e₉,e₁₀,e₁₁⟩ := table
  by_cases h : n = 2
  · subst n
    norm_num [e₂,e₃]
    linarith only [Real.log_two_gt_d9]
  by_cases h' : n < 6
  · have hl := Real.log_le_log (by norm_num : (0:ℝ) < 3)
      (show (3:ℝ) ≤ n by exact_mod_cast (by omega : 3 ≤ n))
    have hb : (a (n+1) : ℝ) / a n < 2 := by
      have h₃ : 3 ≤ n := by omega
      interval_cases n <;> norm_num [e₃,e₄,e₅,e₆]
    linarith only [hb,hl,Real.log_three_gt_d9]
  · have hl := Real.log_le_log (by norm_num : (0:ℝ) < 2*3)
      (show (2:ℝ)*3 ≤ n by exact_mod_cast (by omega : 2*3 ≤ n))
    rw [Real.log_mul (by norm_num) (by norm_num)] at hl
    have hb : (a (n+1) : ℝ) / a n < 7/2 := by
      have h₆ : 6 ≤ n := by omega
      interval_cases n <;> norm_num [e₆,e₇,e₈,e₉,e₁₀,e₁₁]
    linarith only [hb,hl,Real.log_two_gt_d9,Real.log_three_gt_d9]

lemma growth_and_upper (h : H2) (n : ℕ) (hn : 2 ≤ n) :
    a n ≤ n^n ∧ (a (n+1) : ℝ) / a n < 2 * Real.log n := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨by decide, start_upper 2 le_rfl (by decide)⟩
  | succ n hn ih =>
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hp : (0 : ℝ) < n := by linarith
    have hlog : 2 * Real.log n ≤ (n : ℝ) := by
      have hb := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < n/2)
      rw [Real.log_div hp.ne' (by norm_num)] at hb
      linarith only [hb,Real.log_two_lt_d9]
    have hpos : (0 : ℝ) < a n := by exact_mod_cast (by have := a_ge_two n; omega : 0 < a n)
    have ha : a (n+1) ≤ n * a n := by
      exact_mod_cast ((div_lt_iff₀ hpos).mp (ih.2.trans_le hlog)).le
    have cap : a (n+1) ≤ (n+1)^(n+1) := by
      calc
        _ ≤ n * n^n := ha.trans (Nat.mul_le_mul_left _ ih.1)
        _ = n ^ (n+1) := (Nat.pow_succ').symm
        _ ≤ (n+1)^(n+1) := Nat.pow_le_pow_left (by omega) _
    refine ⟨cap, ?_⟩
    by_cases hsmall : n+1 < 11
    · exact start_upper _ (by omega) hsmall
    · exact upper_step h _ (by omega) cap

/- The 3-adic order of a prime power's divisor sum. The exponent
parameter t is one more than the multiplicity. -/
set_option maxHeartbeats 800000 in
lemma order_three_prime {p : ℕ} (hp : p.Prime) (e : ℕ) :
    padicValNat 3 (sigma 1 (p ^ e)) =
      let t := e+1
      if p % 3 = 1 then padicValNat 3 t
      else if p % 3 = 2 ∧ Even t then padicValNat 3 (p+1) + padicValNat 3 t
      else 0 := by
  let t := e+1
  have ht : 0 < t := Nat.succ_pos _
  have h1 := hp.one_lt
  have hσ := sigma_pos 1 (p^e) (pow_ne_zero _ hp.ne_zero)
  have calcVal : padicValNat 3 (sigma 1 (p ^ e)) + padicValNat 3 (p-1) =
      padicValNat 3 (p^t - 1) := by
    rw [← padicValNat.mul hσ.ne' (show p-1 ≠ 0 by omega),
      sigma_one_apply_prime_pow hp, geom_sum_mul_of_one_le h1.le]
  have hodd : Odd (3 : ℕ) := by decide
  dsimp only
  split_ifs with h₁ h₂
  · have lift := padicValNat.pow_sub_pow hodd h1
      (by omega : 3 ∣ p-1) (by omega : ¬3 ∣ p) ht.ne'
    rw [one_pow] at lift
    change _ = padicValNat 3 t
    omega
  · obtain ⟨hp₂,heven⟩ := h₂
    obtain ⟨u,hu⟩ := heven
    have heq : t = 2*u := by unfold t; omega
    have hu0 : u ≠ 0 := by omega
    have hp2 : 1 < p^2 := by nlinarith
    have hmod : p^2 % 3 = 1 := by rw [Nat.pow_mod, hp₂]
    have lift := padicValNat.pow_sub_pow hodd hp2
      (by omega : 3 ∣ p^2-1) (by omega : ¬3 ∣ p^2) hu0
    rw [one_pow, ← pow_mul, ← heq] at lift
    have factor : p^2-1 = (p+1)*(p-1) := by simpa using Nat.pow_two_sub_pow_two p 1
    rw [factor, padicValNat.mul (by omega : p+1 ≠ 0) (by omega : p-1 ≠ 0)] at lift
    have vt : padicValNat 3 t = padicValNat 3 u := by
      rw [heq, padicValNat.mul (by decide : (2:ℕ) ≠ 0) hu0,
        padicValNat.eq_zero_of_not_dvd (by decide : ¬(3:ℕ) ∣ 2), zero_add]
    change _ = padicValNat 3 (p+1) + padicValNat 3 t
    omega
  · have hne : p^t % 3 ≠ 1 := by
      by_cases hz : p % 3 = 0
      · rw [Nat.pow_mod, hz, zero_pow ht.ne']
        decide
      have hp₂ : p % 3 = 2 := by omega
      have odd : Odd t := Nat.not_even_iff_odd.mp (by
        intro h
        exact h₂ ⟨hp₂,h⟩)
      obtain ⟨u, hu⟩ := odd
      have hmod : p^2 % 3 = 1 := by rw [Nat.pow_mod, hp₂]
      rw [hu, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod (p^2) u 3, hmod, hp₂, one_pow]
      decide
    have hpow : 1 ≤ p^t := Nat.one_le_pow _ _ hp.pos
    have z := padicValNat.eq_zero_of_not_dvd (by omega : ¬3 ∣ p^t - 1)
    omega

lemma order_three_prod {S : Finset ℕ} (f : ℕ → ℕ) (hf : ∀ i ∈ S, f i ≠ 0) :
    padicValNat 3 (∏ i ∈ S, f i) = ∑ i ∈ S, padicValNat 3 (f i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    have hS : ∀ i ∈ S, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hx, Finset.sum_insert hx,
      padicValNat.mul (hf _ (Finset.mem_insert_self _ _)) (Finset.prod_ne_zero_iff.mpr hS), ih hS]

lemma order_three_sigma (m : ℕ) (hm : m ≠ 0) :
    padicValNat 3 (sigma 1 m) =
      ∑ p ∈ m.primeFactors,
        let t := padicValNat p m + 1
        if p % 3 = 1 then padicValNat 3 t
        else if p % 3 = 2 ∧ Even t then padicValNat 3 (p+1) + padicValNat 3 t
        else 0 := by
  rw [sigma_eq_prod_primeFactors hm, order_three_prod]
  · refine Finset.sum_congr rfl fun p hp => ?_
    have pr := Nat.prime_of_mem_primeFactors hp
    rw [Nat.factorization_def m pr, order_three_prime pr]
  · intro p hp
    exact (sigma_pos _ _ (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)).ne'

lemma nine_of_small (h : H3) (n : ℕ) (hn : 34 ≤ n) : 9 ∣ a (n+1) := by
  have hm : a n ≠ 0 := by have := a_ge_two n; omega
  rw [step_eq (by omega : 1 ≤ n)]
  change 3^2 ∣ sigma 1 (a n)
  rw [padicValNat_dvd_iff_le (sigma_pos _ _ hm).ne', order_three_sigma _ hm]
  have small := h n hn
  rw [small_support _ _ hm] at small
  exact small.trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a007497.main := by
  intro lo up three
  refine ⟨fun n hn => ⟨lower lo n hn, (growth_and_upper up n hn).2⟩, ?_⟩
  rintro (_|n) hn
  · omega
  · exact nine_of_small three n (by omega)

end OMA.R_oeis_a007497_R3
