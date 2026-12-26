import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- The interval-prime estimate is adapted from @zy32tang's merged proof of
-- ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R1.H2.R1.H1 (PR 329446), retaining
-- its attribution to Mathlib/NumberTheory/Bertrand.lean. The arithmetic
-- growth lemmas are adapted from the accepted proof in PR 364695.

open Filter Asymptotics Finset

namespace OMA.PairGrowth

private lemma central_bound (M : ℕ) (hM : 2 < M) :
    M.centralBinom ≤ (2*M)^(Nat.sqrt (2*M) + ((Ico M (2*M)).filter Nat.Prime).card) *
      4^(2*M/3) := by
  let L := (range (2 * M / 3 + 1)).filter Nat.Prime
  let P := (Ico M (2 * M)).filter Nat.Prime
  let f (p : ℕ) := p ^ M.centralBinom.factorization p
  have sep : Disjoint L P := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have := mem_range.mp (mem_filter.mp hp).1
    have := (mem_Ico.mp (mem_filter.mp hq).1).1
    omega
  have factors : M.centralBinom = (∏ p ∈ L, f p) * (∏ p ∈ P, f p) := by
    rw [← prod_union sep]
    refine (Eq.trans ?_ M.prod_pow_factorization_centralBinom).symm
    apply Finset.prod_subset
    · intro p hp
      simp only [L, P, mem_union, mem_filter, mem_range, mem_Ico] at hp
      rw [mem_range]
      omega
    intro p hp hnot
    unfold f
    by_cases prime : p.Prime
    · have ne : p ≠ 2 * M := by
        rintro rfl
        have := prime.eq_one_or_self_of_dvd 2 (dvd_mul_right 2 M)
        omega
      rw [mem_range] at hp
      simp only [L, P, mem_union, mem_filter, mem_range, mem_Ico, prime, and_true] at hnot
      rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hM
        (show p ≤ M by omega) (by omega), pow_zero]
    · rw [Nat.factorization_eq_zero_of_not_prime _ prime, pow_zero]
  have crude (p : ℕ) : f p ≤ 2 * M := Nat.pow_factorization_choose_le (by omega)
  have high : (∏ p ∈ P, f p) ≤ (2 * M) ^ P.card := by
    simpa only [prod_const] using (prod_le_prod' (s := P) fun p _ => crude p)
  have low : (∏ p ∈ L, f p) ≤ (2 * M) ^ Nat.sqrt (2 * M) * 4 ^ (2 * M / 3) := by
    rw [← prod_filter_mul_prod_filter_not L (· ≤ Nat.sqrt (2 * M))]
    apply Nat.mul_le_mul
    · refine (prod_le_prod' fun p _ => crude p).trans ?_
      rw [prod_const]
      apply Nat.pow_le_pow_right (by omega)
      have sub : L.filter (· ≤ Nat.sqrt (2 * M)) ⊆ Icc 1 (Nat.sqrt (2 * M)) := by
        intro p hp
        obtain ⟨hl, hs⟩ := mem_filter.mp hp
        exact mem_Icc.mpr ⟨(mem_filter.mp hl).2.pos, hs⟩
      simpa using card_le_card sub
    · refine le_trans ?_ (primorial_le_four_pow (2 * M / 3))
      refine (prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
      · obtain ⟨hl, hs⟩ := mem_filter.mp hp
        refine (Nat.pow_le_pow_right (mem_filter.mp hl).2.pos ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (not_le.mp hs))
      refine prod_le_prod_of_subset_of_one_le' (filter_subset _ _) ?_
      exact fun p hp _ => (mem_filter.mp hp).2.pos
  rw [factors, pow_add, mul_right_comm ((2 * M) ^ Nat.sqrt (2 * M))]
  exact Nat.mul_le_mul low high

/-- In a dyadic interval, retain enough primes even after excluding one
specified operand. The square-root term comes from small prime powers. -/
private lemma prime_count (m : ℕ) (hm : 20 ≤ m) :
    let M := 2 ^ m
    let P := (Ico M (2*M)).filter Nat.Prime
    M ≤ 4 * (m+1) * (P.card - 1) := by
  intro M P
  have large : 32 * (m+1)^2 ≤ 2^m := by
    clear P M
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      rw [pow_succ 2 m]
      nlinarith
  change 32 * (m+1)^2 ≤ M at large
  have hM : 4 ≤ M := by nlinarith
  have hs : 4 * (m+1) * Nat.sqrt (2*M) ≤ M := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    calc
      _ = 16 * (m+1)^2 * Nat.sqrt (2*M)^2 := by ring
      _ ≤ 16 * (m+1)^2 * (2*M) := Nat.mul_le_mul_left _ (Nat.sqrt_le' _)
      _ = (32 * (m+1)^2) * M := by ring
      _ ≤ M^2 := by rw [sq M]; exact Nat.mul_le_mul_right M large
  have first : 4^M < M * ((2*M)^(Nat.sqrt (2*M) + P.card) * 4^(2*M/3)) :=
    (Nat.four_pow_lt_mul_centralBinom M hM).trans_le
      (Nat.mul_le_mul_left _ (central_bound M (by omega)))
  have lower : 2*M < m + ((m+1)*(Nat.sqrt (2*M) + P.card) + 2*(2*M/3)) := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
    rw [pow_add, pow_add, pow_mul, pow_mul, pow_mul, pow_succ' 2 m]
    exact first
  rw [mul_add] at lower
  have slack : 12 * (2*m+1) ≤ M := by nlinarith only [large, Nat.zero_le m, Nat.zero_le (m^2)]
  rw [mul_assoc 4 (m+1) (Nat.sqrt (2*M))] at hs
  rw [mul_assoc, Nat.mul_sub, mul_one]
  omega

private lemma eventually_const_mul_pow_le_two_pow (k C : ℕ) :
    ∀ᶠ j : ℕ in atTop, C * j ^ k ≤ 2 ^ j := by
  have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have h := isLittleO_pow_exp_pos_mul_atTop k hlog
  have hev : ∀ᶠ x : ℝ in atTop, (C : ℝ) * ‖x ^ k‖ ≤ ‖Real.exp (Real.log 2 * x)‖ :=
    (isLittleO_iff_nat_mul_le'.1 h C)
  filter_upwards [hev.natCast_atTop] with j hj
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (j : ℝ) ^ k),
    Real.norm_of_nonneg (Real.exp_pos _).le] at hj
  have hexp : Real.exp (Real.log 2 * (j : ℝ)) = (2 : ℝ) ^ j := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  rw [hexp] at hj
  exact_mod_cast hj

private lemma eventually_growth (d : ℕ) :
    ∀ᶠ j : ℕ in atTop, (36 * 3 ^ d + 3) * (j + 1) ^ (d + 1) ≤ 2 ^ j := by
  filter_upwards [eventually_const_mul_pow_le_two_pow (d + 1)
    ((36 * 3 ^ d + 3) * 2 ^ (d + 1)), eventually_ge_atTop 1] with j hj hj1
  have hpow : (j + 1) ^ (d + 1) ≤ 2 ^ (d + 1) * j ^ (d + 1) := by
    have hle : j + 1 ≤ 2 * j := by omega
    have hp := Nat.pow_le_pow_left hle (d + 1)
    simpa [mul_pow] using hp
  calc
    (36 * 3 ^ d + 3) * (j + 1) ^ (d + 1)
        ≤ (36 * 3 ^ d + 3) * (2 ^ (d + 1) * j ^ (d + 1)) :=
      Nat.mul_le_mul_left _ hpow
    _ = ((36 * 3 ^ d + 3) * 2 ^ (d + 1)) * j ^ (d + 1) := by ring
    _ ≤ 2 ^ j := hj

private lemma polynomial_bound (d n j : ℕ) (hn : n ≤ 2 * j + 1) :
    (2 * (18 * n ^ d + 1) + 1) * (j + 1) ≤
      (36 * 3 ^ d + 3) * (j + 1) ^ (d + 1) := by
  have hnp : n ≤ 3 * (j + 1) := by omega
  have hpow : n ^ d ≤ (3 * (j + 1)) ^ d := Nat.pow_le_pow_left hnp d
  have hpow' : n ^ d ≤ 3 ^ d * (j + 1) ^ d := by
    simpa [mul_pow] using hpow
  have hone : 1 ≤ (j + 1) ^ d := Nat.one_le_pow' d j
  have h36 : 36 * n ^ d ≤ 36 * (3 ^ d * (j + 1) ^ d) :=
    Nat.mul_le_mul_left 36 hpow'
  have h3 : 3 ≤ 3 * (j + 1) ^ d := by
    simpa using Nat.mul_le_mul_left 3 hone
  have hsum : 2 * (18 * n ^ d + 1) + 1 ≤ (36 * 3 ^ d + 3) * (j + 1) ^ d := by
    calc
      2 * (18 * n ^ d + 1) + 1 = 36 * n ^ d + 3 := by ring
      _ ≤ 36 * (3 ^ d * (j + 1) ^ d) + 3 * (j + 1) ^ d := add_le_add h36 h3
      _ = (36 * 3 ^ d + 3) * (j + 1) ^ d := by ring
  rw [pow_succ]
  have hmul := Nat.mul_le_mul_right (j + 1) hsum
  simpa [Nat.mul_assoc] using hmul

private lemma primesBelow_sdiff (j : ℕ) :
    (2*2^j).primesBelow \ (2^j).primesBelow =
      (Ico (2^j) (2*2^j)).filter Nat.Prime := by
  apply Finset.ext
  intro q
  simp only [Nat.mem_primesBelow, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨hqUpper, hqPrime⟩, hqNotLower⟩
    refine ⟨⟨?_, hqUpper⟩, hqPrime⟩
    by_contra h
    have hqLower : q < 2 ^ j := by omega
    exact hqNotLower ⟨hqLower, hqPrime⟩
  · rintro ⟨⟨hqLower, hqUpper⟩, hqPrime⟩
    refine ⟨⟨hqUpper, hqPrime⟩, ?_⟩
    intro h
    exact (Nat.not_lt.mpr hqLower) h.1

end OMA.PairGrowth

open OMA.PairGrowth

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
  unfold OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1_H2_R1_H3_R1.H2
  simp only
  intro d
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_growth d)
  refine ⟨max (2 * N + 2) 40, ?_⟩
  intro n hn
  have hnGrowth : 2 * N + 2 ≤ n := le_trans (le_max_left _ _) hn
  have hn40 : 40 ≤ n := le_trans (le_max_right _ _) hn
  let j := n / 2
  let M := 2 ^ j
  let P := (Ico M (2 * M)).filter Nat.Prime
  have hjN : N ≤ j := by
    dsimp [j]
    omega
  have hj20 : 20 ≤ j := by
    dsimp [j]
    omega
  have hnj : n ≤ 2 * j + 1 := by
    dsimp [j]
    have hdecomp := Nat.div_add_mod n 2
    have hmod := Nat.mod_lt n (by decide : 0 < 2)
    omega
  have hgrowthProduct : (2 * (18 * n ^ d + 1) + 1) * (j + 1) ≤ 2 ^ j :=
    (polynomial_bound d n j hnj).trans (hN j hjN)
  have hgrowth : 2 * (18 * n ^ d + 1) < 2 ^ j / (j + 1) := by
    have hle : 2 * (18 * n ^ d + 1) + 1 ≤ 2 ^ j / (j + 1) :=
      (Nat.le_div_iff_mul_le (Nat.succ_pos j)).2 hgrowthProduct
    exact (Nat.lt_succ_self _).trans_le hle
  have hprime : M ≤ 4 * (j + 1) * (P.card - 1) := by
    simpa [M, P] using prime_count j hj20
  have hscale : 2 ^ j / (j + 1) ≤ 4 * (P.card - 1) := by
    apply Nat.div_le_of_le_mul (k := j + 1) (n := 4 * (P.card - 1))
    dsimp [M] at hprime
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hprime
  have hA : 18 * n ^ d < 2 * (P.card - 1) := by omega
  have hp : 2 ≤ P.card := by omega
  have hprod : 2 * (P.card - 1) ≤ P.card * P.card - P.card := by
    simpa only [Nat.mul_sub, mul_one] using
      (Nat.mul_le_mul_right (P.card - 1) hp)
  have hpair : (2*2^j).primesBelow \ (2^j).primesBelow = P := by
    simpa [P, M] using primesBelow_sdiff j
  change 18 * n ^ d < (((2*2^j).primesBelow \ (2^j).primesBelow).offDiag.card)
  rw [hpair, Finset.offDiag_card]
  exact hA.trans_le hprod
