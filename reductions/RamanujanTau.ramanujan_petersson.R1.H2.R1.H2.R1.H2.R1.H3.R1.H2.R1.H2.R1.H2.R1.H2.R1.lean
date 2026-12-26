import OMAReductions.R_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Factorization.Basic

-- Credit: @bigdegenenergy

/-!
Squarefree-squarefull Rankin-Selberg Cauchy-Schwarz reduction for the partial sums of
`L(s, Delta x Sym^(2m - 1) Delta)` (`m >= 2`).

Every positive integer `n` factors uniquely as `n = s * q` with `s` squarefree, `q` squarefull,
and `gcd(s, q) = 1`, giving `b_m(n) = b_m(s) * b_m(q)`. For squarefree `s`, the local Euler
factor simplifies to `b_m(p) = (alpha_p + beta_p) * sum_{j < 2m} alpha_p^j * beta_p^(2m - 1 - j)`.
Applying Cauchy-Schwarz to the inner sum over squarefree `s <= N / q` separates the problem into
four independent hypotheses:

* `H1`: multiplicativity of the q-expansion coefficients of `Delta` on squarefree integers.
* `H2`: classical Rankin-Selberg mean-square bound `sum_{n=1}^N ‖c(n)‖^2 <= C * N^12` for `Delta`.
* `H3`: mean-square bound on squarefree integers for `Sym^(2m - 1) Delta` (`m >= 2`).
* `H4`: convergence of the squarefull Dirichlet tail for `L(s, Delta x Sym^(2m - 1) Delta)`.
-/

namespace OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Complex

/-- Multiplicativity of the q-expansion coefficients of `Delta` on squarefree positive integers. -/
def H1 : Prop :=
  ∀ s : ℕ, 1 ≤ s → (∀ p ∈ s.primeFactors, s.factorization p = 1) →
    ∏ p ∈ s.primeFactors,
      (UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff p =
      (UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff s

/-- Classical Rankin-Selberg mean-square bound for the q-expansion coefficients of `Delta`. -/
def H2 : Prop :=
  ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
    ∑ n ∈ Finset.Icc 1 N,
      ‖(UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff n‖ ^ 2 ≤
      C * (N : ℝ) ^ 12

/-- Mean-square bound on squarefree integers for the odd symmetric-power coefficients
`Sym^(2m - 1) Delta` (`m >= 2`). -/
def H3 : Prop :=
  let α : ℕ → ℂ := fun p =>
    let t : ℝ := ((UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff p).re
    let P : ℝ := (p : ℝ) ^ 11
    if 4 * P ≤ t ^ 2 then (((t + Real.sqrt (t ^ 2 - 4 * P)) / 2 : ℝ) : ℂ)
    else ⟨t / 2, Real.sqrt (4 * P - t ^ 2) / 2⟩
  let β : ℕ → ℂ := fun p =>
    let t : ℝ := ((UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff p).re
    let P : ℝ := (p : ℝ) ^ 11
    if 4 * P ≤ t ^ 2 then (((t - Real.sqrt (t ^ 2 - 4 * P)) / 2 : ℝ) : ℂ)
    else ⟨t / 2, -Real.sqrt (4 * P - t ^ 2) / 2⟩
  ∀ m : ℕ, 2 ≤ m → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
      ∑ s ∈ (Finset.Icc 1 N).filter (fun s => ∀ p ∈ s.primeFactors, s.factorization p = 1),
        ‖∏ p ∈ s.primeFactors,
          ∑ j ∈ Finset.range (2 * m), α p ^ j * β p ^ (2 * m - 1 - j)‖ ^ 2 ≤
        C * (N : ℝ) ^ (22 * (m : ℝ) - 10 + ε)

/-- Uniform boundedness of the squarefull Dirichlet series tail for
`L(s, Delta x Sym^(2m - 1) Delta)` (`m >= 2`). -/
def H4 : Prop :=
  let α : ℕ → ℂ := fun p =>
    let t : ℝ := ((UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff p).re
    let P : ℝ := (p : ℝ) ^ 11
    if 4 * P ≤ t ^ 2 then (((t + Real.sqrt (t ^ 2 - 4 * P)) / 2 : ℝ) : ℂ)
    else ⟨t / 2, Real.sqrt (4 * P - t ^ 2) / 2⟩
  let β : ℕ → ℂ := fun p =>
    let t : ℝ := ((UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff p).re
    let P : ℝ := (p : ℝ) ^ 11
    if 4 * P ≤ t ^ 2 then (((t - Real.sqrt (t ^ 2 - 4 * P)) / 2 : ℝ) : ℂ)
    else ⟨t / 2, -Real.sqrt (4 * P - t ^ 2) / 2⟩
  let b : ℕ → ℕ → ℂ := fun m n =>
    if n = 0 then 0
    else ∏ p ∈ n.primeFactors,
      (∏ i ∈ Finset.range 2, ∏ j ∈ Finset.range (2 * m),
        PowerSeries.mk fun k =>
          (α p ^ i * β p ^ (1 - i) * α p ^ j * β p ^ (2 * m - 1 - j)) ^ k).coeff
        (n.factorization p)
  ∀ m : ℕ, 2 ≤ m → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
      ∑ q ∈ (Finset.Icc 1 N).filter (fun q => ∀ p ∈ q.primeFactors, 2 ≤ q.factorization p),
        ‖b m q‖ / (q : ℝ) ^ (11 * (m : ℝ) + 1 + ε) ≤ C

section

private noncomputable def satakeAlpha (p : ℕ) : ℂ :=
  let t : ℝ := ((UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff p).re
  let P : ℝ := (p : ℝ) ^ 11
  if 4 * P ≤ t ^ 2 then (((t + Real.sqrt (t ^ 2 - 4 * P)) / 2 : ℝ) : ℂ)
  else ⟨t / 2, Real.sqrt (4 * P - t ^ 2) / 2⟩

private noncomputable def satakeBeta (p : ℕ) : ℂ :=
  let t : ℝ := ((UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff p).re
  let P : ℝ := (p : ℝ) ^ 11
  if 4 * P ≤ t ^ 2 then (((t - Real.sqrt (t ^ 2 - 4 * P)) / 2 : ℝ) : ℂ)
  else ⟨t / 2, -Real.sqrt (4 * P - t ^ 2) / 2⟩

private noncomputable def rsCoeff (m n : ℕ) : ℂ :=
  if n = 0 then 0
  else ∏ p ∈ n.primeFactors,
    (∏ i ∈ Finset.range 2, ∏ j ∈ Finset.range (2 * m),
      PowerSeries.mk fun k =>
        (satakeAlpha p ^ i * satakeBeta p ^ (1 - i) *
          satakeAlpha p ^ j * satakeBeta p ^ (2 * m - 1 - j)) ^ k).coeff
      (n.factorization p)

private lemma satakeAlpha_add_satakeBeta (p : ℕ) :
    satakeAlpha p + satakeBeta p =
      ((((UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff p).re : ℝ) : ℂ) := by
  dsimp [satakeAlpha, satakeBeta]
  split_ifs
  · push_cast
    ring
  · apply Complex.ext
    · simp
    · simp
      ring

private lemma norm_satakeAlpha_add_satakeBeta_le (p : ℕ) :
    ‖satakeAlpha p + satakeBeta p‖ ≤
      ‖(UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff p‖ := by
  rw [satakeAlpha_add_satakeBeta, Complex.norm_real, Real.norm_eq_abs]
  exact Complex.abs_re_le_norm _

private lemma prod_geomSeries_coeff_zero {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → ℂ) :
    (∏ x ∈ S, PowerSeries.mk fun k => f x ^ k).coeff 0 = 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff, ih]
    simp

private lemma prod_geomSeries_coeff_one {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → ℂ) :
    (∏ x ∈ S, PowerSeries.mk fun k => f x ^ k).coeff 1 = ∑ x ∈ S, f x := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, PowerSeries.coeff_one_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff, prod_geomSeries_coeff_zero, ih]
    simp

private lemma rsLocal_coeff_one (m p : ℕ) :
    (∏ i ∈ Finset.range 2, ∏ j ∈ Finset.range (2 * m),
      PowerSeries.mk fun k =>
        (satakeAlpha p ^ i * satakeBeta p ^ (1 - i) *
          satakeAlpha p ^ j * satakeBeta p ^ (2 * m - 1 - j)) ^ k).coeff 1 =
      (satakeAlpha p + satakeBeta p) *
        ∑ j ∈ Finset.range (2 * m), satakeAlpha p ^ j * satakeBeta p ^ (2 * m - 1 - j) := by
  rw [← Finset.prod_product', prod_geomSeries_coeff_one, Finset.sum_product]
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, pow_one, Nat.sub_zero, Nat.sub_self, one_mul, mul_one]
  rw [add_mul, Finset.mul_sum, Finset.mul_sum, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    ring
  · refine Finset.sum_congr rfl fun j _ => ?_
    ring

private lemma norm_rsCoeff_sqfree_le (m s : ℕ) (hs : 1 ≤ s)
    (hsq : ∀ p ∈ s.primeFactors, s.factorization p = 1) :
    ‖rsCoeff m s‖ ≤
      ‖∏ p ∈ s.primeFactors, (UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff p‖ *
        ‖∏ p ∈ s.primeFactors,
          ∑ j ∈ Finset.range (2 * m), satakeAlpha p ^ j * satakeBeta p ^ (2 * m - 1 - j)‖ := by
  have hs0 : s ≠ 0 := by omega
  have hval : rsCoeff m s =
      (∏ p ∈ s.primeFactors, (satakeAlpha p + satakeBeta p)) *
      (∏ p ∈ s.primeFactors,
        ∑ j ∈ Finset.range (2 * m), satakeAlpha p ^ j * satakeBeta p ^ (2 * m - 1 - j)) := by
    dsimp [rsCoeff]
    rw [if_neg hs0, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [hsq p hp, rsLocal_coeff_one]
  rw [hval, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [norm_prod, norm_prod]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun p _ =>
    norm_satakeAlpha_add_satakeBeta_le p

private lemma factorization_finset_prod_pow (S : Finset ℕ) (e : ℕ → ℕ)
    (hprime : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p ^ e p).factorization = ∑ p ∈ S, Finsupp.single p (e p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_prime : a.Prime := hprime a (Finset.mem_insert_self a s)
    have hs_prime : ∀ p ∈ s, p.Prime := fun p hp => hprime p (Finset.mem_insert_of_mem hp)
    have ha_ne : a ^ e a ≠ 0 := pow_ne_zero _ ha_prime.ne_zero
    have hs_ne : ∏ p ∈ s, p ^ e p ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hs_prime p hp).ne_zero
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Nat.factorization_mul ha_ne hs_ne,
      ha_prime.factorization_pow, ih hs_prime]

private lemma factorization_finset_prod_pow_apply (S : Finset ℕ) (e : ℕ → ℕ)
    (hprime : ∀ p ∈ S, p.Prime) (q : ℕ) :
    (∏ p ∈ S, p ^ e p).factorization q = if q ∈ S then e q else 0 := by
  rw [factorization_finset_prod_pow S e hprime, Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  by_cases hq : q ∈ S
  · rw [if_pos hq, Finset.sum_eq_single q]
    · simp
    · intro p _ hpq
      rw [if_neg hpq]
    · intro h
      exact absurd hq h
  · rw [if_neg hq]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [if_neg]
    intro heq
    exact hq (heq ▸ hp)

private lemma primeFactors_finset_prod_pow (S : Finset ℕ) (e : ℕ → ℕ)
    (hprime : ∀ p ∈ S, p.Prime) (hpos : ∀ p ∈ S, 1 ≤ e p) :
    (∏ p ∈ S, p ^ e p).primeFactors = S := by
  rw [← Nat.support_factorization]
  ext q
  rw [Finsupp.mem_support_iff, factorization_finset_prod_pow_apply S e hprime q]
  by_cases hq : q ∈ S
  · simp only [hq, if_true, iff_true]
    have := hpos q hq
    omega
  · simp [hq]

private def sqfreePart (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => n.factorization p = 1), p ^ n.factorization p

private def sqfullPart (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => 2 ≤ n.factorization p), p ^ n.factorization p

private lemma sqfreePart_mul_sqfullPart {n : ℕ} (hn : n ≠ 0) :
    sqfreePart n * sqfullPart n = n := by
  have hfilt : n.primeFactors.filter (fun p => 2 ≤ n.factorization p) =
      n.primeFactors.filter (fun p => ¬ n.factorization p = 1) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · intro ⟨hp, hge⟩
      exact ⟨hp, by omega⟩
    · intro ⟨hp, hne⟩
      have hpos : n.factorization p ≠ 0 := by
        rw [← Finsupp.mem_support_iff, Nat.support_factorization]
        exact hp
      exact ⟨hp, by omega⟩
  dsimp [sqfreePart, sqfullPart]
  rw [hfilt, Finset.prod_filter_mul_prod_filter_not, ← Nat.support_factorization]
  exact Nat.prod_factorization_pow_eq_self hn

private lemma sqfreePart_primeFactors (n : ℕ) :
    (sqfreePart n).primeFactors = n.primeFactors.filter (fun p => n.factorization p = 1) := by
  apply primeFactors_finset_prod_pow
  · intro p hp
    exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  · intro p hp
    have := (Finset.mem_filter.mp hp).2
    omega

private lemma sqfullPart_primeFactors (n : ℕ) :
    (sqfullPart n).primeFactors = n.primeFactors.filter (fun p => 2 ≤ n.factorization p) := by
  apply primeFactors_finset_prod_pow
  · intro p hp
    exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  · intro p hp
    have := (Finset.mem_filter.mp hp).2
    omega

private lemma sqfreePart_factorization (n p : ℕ) (hp : p ∈ (sqfreePart n).primeFactors) :
    (sqfreePart n).factorization p = 1 := by
  rw [sqfreePart_primeFactors] at hp
  dsimp [sqfreePart]
  rw [factorization_finset_prod_pow_apply]
  · rw [if_pos hp]
    exact (Finset.mem_filter.mp hp).2
  · intro q hq
    exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1

private lemma sqfullPart_factorization (n p : ℕ) (hp : p ∈ (sqfullPart n).primeFactors) :
    (sqfullPart n).factorization p = n.factorization p := by
  rw [sqfullPart_primeFactors] at hp
  dsimp [sqfullPart]
  rw [factorization_finset_prod_pow_apply]
  · rw [if_pos hp]
  · intro q hq
    exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1

private lemma sqfullPart_is_sqfull (n : ℕ) :
    ∀ p ∈ (sqfullPart n).primeFactors, 2 ≤ (sqfullPart n).factorization p := by
  intro p hp
  rw [sqfullPart_factorization n p hp]
  rw [sqfullPart_primeFactors] at hp
  exact (Finset.mem_filter.mp hp).2

private lemma rsCoeff_eq_mul_parts (m : ℕ) {n : ℕ} (hn : n ≠ 0) :
    rsCoeff m n = rsCoeff m (sqfullPart n) * rsCoeff m (sqfreePart n) := by
  have hmul : sqfreePart n * sqfullPart n = n := sqfreePart_mul_sqfullPart hn
  have hs0 : sqfreePart n ≠ 0 := by
    intro h
    rw [h, zero_mul] at hmul
    exact hn hmul.symm
  have hq0 : sqfullPart n ≠ 0 := by
    intro h
    rw [h, mul_zero] at hmul
    exact hn hmul.symm
  have hfilt : n.primeFactors.filter (fun p => 2 ≤ n.factorization p) =
      n.primeFactors.filter (fun p => ¬ n.factorization p = 1) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · intro ⟨hp, hge⟩
      exact ⟨hp, by omega⟩
    · intro ⟨hp, hne⟩
      have hpos : n.factorization p ≠ 0 := by
        rw [← Finsupp.mem_support_iff, Nat.support_factorization]
        exact hp
      exact ⟨hp, by omega⟩
  dsimp [rsCoeff]
  rw [if_neg hn, if_neg hq0, if_neg hs0]
  rw [← Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun p => n.factorization p = 1),
    mul_comm]
  congr 1
  · rw [sqfullPart_primeFactors, ← hfilt]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp' : p ∈ (sqfullPart n).primeFactors := by rwa [sqfullPart_primeFactors]
    rw [sqfullPart_factorization n p hp']
  · rw [sqfreePart_primeFactors]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp' : p ∈ (sqfreePart n).primeFactors := by rwa [sqfreePart_primeFactors]
    rw [sqfreePart_factorization n p hp', (Finset.mem_filter.mp hp).2]

end

theorem main :
    H1 → H2 → H3 → H4 →
      OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 m hm ε hε
  obtain ⟨C2, hC2⟩ := h2
  obtain ⟨C3, hC3⟩ := h3 m hm (2 * ε) (by linarith)
  obtain ⟨C4, hC4⟩ := h4 m hm ε hε
  set C2' : ℝ := max C2 0
  set C3' : ℝ := max C3 0
  set C4' : ℝ := max C4 0
  have hC2'_nn : 0 ≤ C2' := le_max_right C2 0
  have hC3'_nn : 0 ≤ C3' := le_max_right C3 0
  have hC4'_nn : 0 ≤ C4' := le_max_right C4 0
  set K : ℝ := Real.sqrt C2' * Real.sqrt C3'
  have hK_nn : 0 ≤ K := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  set B : ℝ := 11 * (m : ℝ) + 1 + ε
  have hB_pos : 0 < B := by
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    dsimp [B]
    linarith
  have hsqfree_bound : ∀ M : ℕ, 1 ≤ M →
      ∑ s ∈ (Finset.Icc 1 M).filter (fun s => ∀ p ∈ s.primeFactors, s.factorization p = 1),
        ‖rsCoeff m s‖ ≤ K * (M : ℝ) ^ B := by
    intro M hM
    let S := (Finset.Icc 1 M).filter (fun s => ∀ p ∈ s.primeFactors, s.factorization p = 1)
    let f : ℕ → ℝ := fun s =>
      ‖∏ p ∈ s.primeFactors, (UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff p‖
    let g : ℕ → ℝ := fun s =>
      ‖∏ p ∈ s.primeFactors,
        ∑ j ∈ Finset.range (2 * m), satakeAlpha p ^ j * satakeBeta p ^ (2 * m - 1 - j)‖
    have hstep1 : ∑ s ∈ S, ‖rsCoeff m s‖ ≤ ∑ s ∈ S, f s * g s := by
      refine Finset.sum_le_sum fun s hs => ?_
      have hs_mem := Finset.mem_filter.mp hs
      have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs_mem.1).1
      exact norm_rsCoeff_sqfree_le m s hs1 hs_mem.2
    have hcs : ∑ s ∈ S, f s * g s ≤ Real.sqrt (∑ s ∈ S, f s ^ 2) * Real.sqrt (∑ s ∈ S, g s ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt S f g
    have hsum_f : ∑ s ∈ S, f s ^ 2 ≤ C2' * (M : ℝ) ^ 12 := by
      have hrew : ∑ s ∈ S, f s ^ 2 =
          ∑ s ∈ S, ‖(UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff s‖ ^ 2 := by
        refine Finset.sum_congr rfl fun s hs => ?_
        have hs_mem := Finset.mem_filter.mp hs
        have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs_mem.1).1
        dsimp [f]
        rw [h1 s hs1 hs_mem.2]
      rw [hrew]
      have hsub : ∑ s ∈ S, ‖(UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff s‖ ^ 2 ≤
          ∑ n ∈ Finset.Icc 1 M, ‖(UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff n‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
      exact hsub.trans ((hC2 M hM).trans (mul_le_mul_of_nonneg_right (le_max_left C2 0) (by positivity)))
    have hsum_g : ∑ s ∈ S, g s ^ 2 ≤ C3' * (M : ℝ) ^ (22 * (m : ℝ) - 10 + 2 * ε) := by
      have h0 : ∑ s ∈ S, g s ^ 2 ≤ C3 * (M : ℝ) ^ (22 * (m : ℝ) - 10 + 2 * ε) := hC3 M hM
      exact h0.trans (mul_le_mul_of_nonneg_right (le_max_left C3 0)
        (Real.rpow_nonneg (Nat.cast_nonneg M) _))
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsqrt_f : Real.sqrt (∑ s ∈ S, f s ^ 2) ≤ Real.sqrt C2' * (M : ℝ) ^ (6 : ℝ) := by
      calc Real.sqrt (∑ s ∈ S, f s ^ 2)
          ≤ Real.sqrt (C2' * (M : ℝ) ^ 12) := Real.sqrt_le_sqrt hsum_f
        _ = Real.sqrt C2' * Real.sqrt ((M : ℝ) ^ 12) := Real.sqrt_mul hC2'_nn _
        _ = Real.sqrt C2' * (M : ℝ) ^ (6 : ℝ) := by
            congr 1
            have h12 : (M : ℝ) ^ (12 : ℕ) = ((M : ℝ) ^ (6 : ℝ)) ^ 2 := by
              rw [← Real.rpow_mul_natCast hM_pos.le]
              norm_num
            rw [h12, Real.sqrt_sq (Real.rpow_nonneg hM_pos.le _)]
    have hsqrt_g :
        Real.sqrt (∑ s ∈ S, g s ^ 2) ≤ Real.sqrt C3' * (M : ℝ) ^ (11 * (m : ℝ) - 5 + ε) := by
      calc Real.sqrt (∑ s ∈ S, g s ^ 2)
          ≤ Real.sqrt (C3' * (M : ℝ) ^ (22 * (m : ℝ) - 10 + 2 * ε)) := Real.sqrt_le_sqrt hsum_g
        _ = Real.sqrt C3' * Real.sqrt ((M : ℝ) ^ (22 * (m : ℝ) - 10 + 2 * ε)) :=
            Real.sqrt_mul hC3'_nn _
        _ = Real.sqrt C3' * (M : ℝ) ^ (11 * (m : ℝ) - 5 + ε) := by
            congr 1
            have hexp : (M : ℝ) ^ (22 * (m : ℝ) - 10 + 2 * ε) =
                ((M : ℝ) ^ (11 * (m : ℝ) - 5 + ε)) ^ 2 := by
              rw [← Real.rpow_mul_natCast hM_pos.le]
              congr 1
              ring
            rw [hexp, Real.sqrt_sq (Real.rpow_nonneg hM_pos.le _)]
    have hprod_sqrt :
        (Real.sqrt C2' * (M : ℝ) ^ (6 : ℝ)) * (Real.sqrt C3' * (M : ℝ) ^ (11 * (m : ℝ) - 5 + ε)) =
        K * (M : ℝ) ^ B := by
      calc (Real.sqrt C2' * (M : ℝ) ^ (6 : ℝ)) *
              (Real.sqrt C3' * (M : ℝ) ^ (11 * (m : ℝ) - 5 + ε))
          = (Real.sqrt C2' * Real.sqrt C3') *
              ((M : ℝ) ^ (6 : ℝ) * (M : ℝ) ^ (11 * (m : ℝ) - 5 + ε)) := by ring
        _ = K * (M : ℝ) ^ (6 + (11 * (m : ℝ) - 5 + ε)) := by
            rw [← Real.rpow_add hM_pos]
        _ = K * (M : ℝ) ^ B := by
            congr 2
            dsimp [B]
            ring
    calc ∑ s ∈ S, ‖rsCoeff m s‖
        ≤ ∑ s ∈ S, f s * g s := hstep1
      _ ≤ Real.sqrt (∑ s ∈ S, f s ^ 2) * Real.sqrt (∑ s ∈ S, g s ^ 2) := hcs
      _ ≤ (Real.sqrt C2' * (M : ℝ) ^ (6 : ℝ)) *
            (Real.sqrt C3' * (M : ℝ) ^ (11 * (m : ℝ) - 5 + ε)) :=
          mul_le_mul hsqrt_f hsqrt_g (Real.sqrt_nonneg _) (by positivity)
      _ = K * (M : ℝ) ^ B := hprod_sqrt
  refine ⟨K * C4', fun N hN => ?_⟩
  let Q := (Finset.Icc 1 N).filter (fun q => ∀ p ∈ q.primeFactors, 2 ≤ q.factorization p)
  let T := Q.sigma fun q =>
    (Finset.Icc 1 (N / q)).filter (fun s => ∀ p ∈ s.primeFactors, s.factorization p = 1)
  let φ : ℕ → Σ _ : ℕ, ℕ := fun n => ⟨sqfullPart n, sqfreePart n⟩
  have hφ_maps : ∀ n ∈ Finset.Icc 1 N, φ n ∈ T := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
    have hn0 : n ≠ 0 := by omega
    have hmul : sqfreePart n * sqfullPart n = n := sqfreePart_mul_sqfullPart hn0
    have hq_pos : 1 ≤ sqfullPart n := by
      by_contra h
      have h0 : sqfullPart n = 0 := by omega
      rw [h0, mul_zero] at hmul
      omega
    have hs_pos : 1 ≤ sqfreePart n := by
      by_contra h
      have h0 : sqfreePart n = 0 := by omega
      rw [h0, zero_mul] at hmul
      omega
    have hq_le : sqfullPart n ≤ N := by
      have : sqfullPart n ≤ sqfreePart n * sqfullPart n :=
        Nat.le_mul_of_pos_left _ (by omega)
      omega
    have hs_le : sqfreePart n ≤ N / sqfullPart n := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      omega
    dsimp [T, Q, φ]
    rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc]
    refine ⟨⟨⟨hq_pos, hq_le⟩, sqfullPart_is_sqfull n⟩, ⟨hs_pos, hs_le⟩, fun p hp =>
      sqfreePart_factorization n p hp⟩
  have hφ_inj : Set.InjOn φ (Finset.Icc 1 N : Set ℕ) := by
    intro a ha b hb hab
    have ha0 : a ≠ 0 := by
      have := (Finset.mem_Icc.mp ha).1
      omega
    have hb0 : b ≠ 0 := by
      have := (Finset.mem_Icc.mp hb).1
      omega
    have h1 : sqfullPart a = sqfullPart b := congrArg Sigma.fst hab
    have h2 : sqfreePart a = sqfreePart b := by
      have := congrArg Sigma.snd hab
      simpa [φ] using this
    rw [← sqfreePart_mul_sqfullPart ha0, ← sqfreePart_mul_sqfullPart hb0, h1, h2]
  have hsum_split :
      ∑ n ∈ Finset.Icc 1 N, ‖rsCoeff m n‖ ≤
        ∑ q ∈ Q, ‖rsCoeff m q‖ *
          ∑ s ∈ (Finset.Icc 1 (N / q)).filter
            (fun s => ∀ p ∈ s.primeFactors, s.factorization p = 1), ‖rsCoeff m s‖ := by
    have h1' : ∑ n ∈ Finset.Icc 1 N, ‖rsCoeff m n‖ =
        ∑ x ∈ (Finset.Icc 1 N).image φ, ‖rsCoeff m x.1‖ * ‖rsCoeff m x.2‖ := by
      rw [Finset.sum_image hφ_inj]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn0 : n ≠ 0 := by
        have := (Finset.mem_Icc.mp hn).1
        omega
      dsimp [φ]
      rw [rsCoeff_eq_mul_parts m hn0, norm_mul]
    have hsub : (Finset.Icc 1 N).image φ ⊆ T := by
      intro x hx
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
      exact hφ_maps n hn
    have h2' : ∑ x ∈ (Finset.Icc 1 N).image φ, ‖rsCoeff m x.1‖ * ‖rsCoeff m x.2‖ ≤
        ∑ x ∈ T, ‖rsCoeff m x.1‖ * ‖rsCoeff m x.2‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
        mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have h3' : ∑ x ∈ T, ‖rsCoeff m x.1‖ * ‖rsCoeff m x.2‖ =
        ∑ q ∈ Q, ‖rsCoeff m q‖ *
          ∑ s ∈ (Finset.Icc 1 (N / q)).filter
            (fun s => ∀ p ∈ s.primeFactors, s.factorization p = 1), ‖rsCoeff m s‖ := by
      dsimp [T]
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.mul_sum]
    linarith
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hsum_outer :
      ∑ q ∈ Q, ‖rsCoeff m q‖ *
        ∑ s ∈ (Finset.Icc 1 (N / q)).filter
          (fun s => ∀ p ∈ s.primeFactors, s.factorization p = 1), ‖rsCoeff m s‖ ≤
        K * (N : ℝ) ^ B * ∑ q ∈ Q, ‖rsCoeff m q‖ / (q : ℝ) ^ B := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq => ?_
    have hq_icc := (Finset.mem_filter.mp hq).1
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq_icc).1
    have hqN : q ≤ N := (Finset.mem_Icc.mp hq_icc).2
    have hNq_ge1 : 1 ≤ N / q := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdiv_le : ((N / q : ℕ) : ℝ) ≤ (N : ℝ) / (q : ℝ) := by
      rw [le_div_iff₀ hq_pos]
      exact_mod_cast Nat.div_mul_le_self N q
    have hpow_le : ((N / q : ℕ) : ℝ) ^ B ≤ (N : ℝ) ^ B / (q : ℝ) ^ B := by
      calc ((N / q : ℕ) : ℝ) ^ B
          ≤ ((N : ℝ) / (q : ℝ)) ^ B :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hdiv_le hB_pos.le
        _ = (N : ℝ) ^ B / (q : ℝ) ^ B := Real.div_rpow hN_nn hq_pos.le B
    have hinner := hsqfree_bound (N / q) hNq_ge1
    calc ‖rsCoeff m q‖ *
            ∑ s ∈ (Finset.Icc 1 (N / q)).filter
              (fun s => ∀ p ∈ s.primeFactors, s.factorization p = 1), ‖rsCoeff m s‖
        ≤ ‖rsCoeff m q‖ * (K * ((N / q : ℕ) : ℝ) ^ B) :=
          mul_le_mul_of_nonneg_left hinner (norm_nonneg _)
      _ ≤ ‖rsCoeff m q‖ * (K * ((N : ℝ) ^ B / (q : ℝ) ^ B)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le hK_nn) (norm_nonneg _)
      _ = K * (N : ℝ) ^ B * (‖rsCoeff m q‖ / (q : ℝ) ^ B) := by ring
  have htail : ∑ q ∈ Q, ‖rsCoeff m q‖ / (q : ℝ) ^ B ≤ C4' :=
    (hC4 N hN).trans (le_max_left C4 0)
  change ‖∑ n ∈ Finset.Icc 1 N, rsCoeff m n‖ ≤ (K * C4') * (N : ℝ) ^ B
  calc ‖∑ n ∈ Finset.Icc 1 N, rsCoeff m n‖
      ≤ ∑ n ∈ Finset.Icc 1 N, ‖rsCoeff m n‖ := norm_sum_le _ _
    _ ≤ ∑ q ∈ Q, ‖rsCoeff m q‖ *
          ∑ s ∈ (Finset.Icc 1 (N / q)).filter
            (fun s => ∀ p ∈ s.primeFactors, s.factorization p = 1), ‖rsCoeff m s‖ := hsum_split
    _ ≤ K * (N : ℝ) ^ B * ∑ q ∈ Q, ‖rsCoeff m q‖ / (q : ℝ) ^ B := hsum_outer
    _ ≤ K * (N : ℝ) ^ B * C4' :=
        mul_le_mul_of_nonneg_left htail (mul_nonneg hK_nn (Real.rpow_nonneg hN_nn _))
    _ = (K * C4') * (N : ℝ) ^ B := by ring

end OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
