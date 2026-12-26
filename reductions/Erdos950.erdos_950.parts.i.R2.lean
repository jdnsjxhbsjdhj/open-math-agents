import FormalConjectures.ErdosProblems.«950»

-- Reduction Erdos950.erdos_950.parts.i.R2 of Erdős Problem 950 — i
-- Credit: @Ethant35

/-!
# A smoothed prime gap criterion for Erdős 950(i)

Write q N for the prime of index N, starting from q 0 = 2. Take N to be
the number of primes strictly below n. Replacing n by q N only increases
its distances to these primes. At this endpoint use Cauchy with weights
1/(j+K+1), then sum by parts to replace distances by consecutive gaps.
Over the first R ranks the bound needed is a single weighted mean. There
is no separate pointwise estimate for each short window. The other input
bounds distances over at least N^(2/3) ranks by the predicted main term
with any fixed relative error. These hypotheses concern only the lower bound.

See https://www.erdosproblems.com/950 and the endpoint observation in
https://www.erdosproblems.com/forum/thread/950. For the long range compare
M. N. Huxley, On the difference between consecutive primes, 1972.
-/

namespace OMA.R_Erdos950_erdos_950_parts_i_R2

open Finset Filter Real
open scoped Topology Nat.Prime

/-- Cauchy followed by summation by parts. Distances start at zero.
The endpoint term discarded in the last line is nonnegative. -/
private lemma gap_energy (D : ℕ → ℝ) (N K : ℕ) (hK : 0 < K)
    (h0 : D 0 = 0) (hpos : ∀ j < N, 0 < D (j + 1)) :
    (∑ j ∈ range N, ((j : ℝ) + K + 1)⁻¹) ^ 2 ≤
      (∑ j ∈ range N, (D (j+1))⁻¹) *
        ∑ j ∈ range N, (D (j+1) - D j) / ((j : ℝ) + K) := by
  let w (j : ℕ) : ℝ := ((j : ℝ) + K)⁻¹
  have hw (j : ℕ) : 0 < w j := by unfold w; positivity
  have hw' (j : ℕ) : ((j : ℝ) + K + 1)⁻¹ ^ 2 ≤ w j - w (j+1) := by
    let t : ℝ := (j : ℝ) + K
    have ht : 0 < t := by dsimp [t]; positivity
    have ht' : 0 < t + 1 := by positivity
    have heq : w (j+1) = (t+1)⁻¹ := by dsimp [w,t]; push_cast; ring
    rw [heq]
    change (t+1)⁻¹ ^ 2 ≤ t⁻¹ - (t+1)⁻¹
    field_simp
    nlinarith
  have hinv (j) (hj : j ∈ range N) : 0 ≤ (D (j+1))⁻¹ :=
    inv_nonneg.mpr (hpos j (mem_range.mp hj)).le
  have hsecond (j) (hj : j ∈ range N) : 0 ≤ D (j+1) * (w j - w (j+1)) :=
    mul_nonneg (hpos j (mem_range.mp hj)).le ((sq_nonneg _).trans (hw' j))
  refine (sum_sq_le_sum_mul_sum_of_sq_le_mul (range N) hinv hsecond ?_).trans ?_
  · intro j hj
    rw [← mul_assoc, inv_mul_cancel₀ (hpos j (mem_range.mp hj)).ne', one_mul]
    exact hw' j
  refine mul_le_mul_of_nonneg_left ?_ (sum_nonneg hinv)
  have hlast : 0 ≤ D N := by
    cases N with
    | zero => exact h0.ge
    | succ n => exact (hpos n (Nat.lt_succ_self n)).le
  calc
    _ = ∑ j ∈ range N, ((D (j+1) - D j) / ((j : ℝ) + K) -
        (D (j+1) * w (j+1) - D j * w j)) := by
          refine sum_congr rfl fun j _ => ?_
          rw [div_eq_mul_inv]
          change _ = (D (j+1) - D j) * w j - _
          ring
    _ ≤ _ := by
      rw [sum_sub_distrib, sum_range_sub (fun j => D j * w j), h0, zero_mul, sub_zero]
      exact sub_le_self _ (mul_nonneg hlast (hw N).le)

/-- The previous primes can be enumerated by descending rank. The first prime
at or after n has at least as large a distance to each of these primes. -/
private lemma endpoint (n : ℕ) :
    let N := Nat.count Nat.Prime n
    let q := Nat.nth Nat.Prime
    (∑ j ∈ range N, ((q N : ℝ) - q (N - 1 - j))⁻¹) ≤ Erdos950.f n := by
  intro N q
  have hinf : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime
  have hq : StrictMono q := Nat.nth_strictMono hinf
  have hN : n ≤ q N := Nat.le_nth_count hinf n
  have hlt (j) (hj : j ∈ range N) : q j < n := Nat.nth_lt_of_lt_count (mem_range.mp hj)
  have hsub : (range N).image q ⊆ (range n).filter (fun p : ℕ => Prime p) := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (hlt j hj),
      Nat.prime_iff.mp (Nat.nth_mem_of_infinite hinf j)⟩
  rw [sum_range_reflect (fun j => ((q N : ℝ) - q j)⁻¹)]
  unfold Erdos950.f
  simp only [one_div]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub ?_)
  · rw [sum_image hq.injective.injOn]
    refine sum_le_sum fun j hj => inv_anti₀ ?_ ?_
    · exact sub_pos.mpr (by exact_mod_cast hlt j hj)
    · exact sub_le_sub (by exact_mod_cast hN) le_rfl
  · intro p hp _
    have hpn := mem_range.mp (mem_filter.mp hp).1
    exact inv_nonneg.mpr (sub_nonneg.mpr (by exact_mod_cast hpn.le))


/-- Integral comparison for the shifted weights. -/
private lemma shifted_mass (N K : ℕ) (hN : 1 < N) :
    log N - log ((K : ℝ) + 1) ≤ ∑ j ∈ range N, ((j : ℝ) + K + 1)⁻¹ := by
  let g (j : ℕ) := log ((j : ℝ) + K + 1)
  calc
    _ ≤ g N - g 0 := by
      simp only [g, Nat.cast_zero, zero_add]
      exact sub_le_sub (Real.log_le_log (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) K])) le_rfl
    _ = ∑ j ∈ range N, (g (j+1) - g j) := (sum_range_sub g N).symm
    _ ≤ _ := by
      refine sum_le_sum fun j _ => ?_
      let t := (j : ℝ) + K + 1
      have ht : 0 < t := by dsimp [t]; positivity
      have hu : 0 < t + 1 := by positivity
      have hg := Real.log_le_sub_one_of_pos (div_pos hu ht)
      rw [Real.log_div hu.ne' ht.ne'] at hg
      have hgt : g (j+1) = log (t+1) := by dsimp [g,t]; push_cast; ring_nf
      rw [hgt]
      refine hg.trans (le_of_eq ?_)
      change (t + 1) / t - 1 = t⁻¹
      field_simp
      ring

/-- An upper bound on a smoothed mean of prime gaps gives a lower bound
on the reciprocal sum, uniformly even between the prime endpoints. -/
private lemma lower_from_gaps (n K : ℕ) (ε : ℝ)
    (hε : 0 < ε) (hε' : ε ≤ 1)
    (hN : 1 < Nat.count Nat.Prime n) (hK : 0 < K)
    (hk : log ((K : ℝ) + 1) ≤ ε * log (Nat.count Nat.Prime n))
    (hgap :
      let N := Nat.count Nat.Prime n
      let q := Nat.nth Nat.Prime
      (∑ j ∈ range N, ((q (N-j) : ℝ) - q (N-1-j)) / ((j : ℝ) + K)) ≤
        (1 + 2 * ε) * log N ^ 2) :
    1 - 4 * ε ≤ Erdos950.f n := by
  let N := Nat.count Nat.Prime n
  let q := Nat.nth Nat.Prime
  let D (j : ℕ) := (q N : ℝ) - q (N-j)
  have hq : StrictMono q := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hD (j : ℕ) (hj : j < N) : 0 < D (j+1) := by
    exact sub_pos.mpr (by exact_mod_cast hq (show N - (j+1) < N by omega))
  have hdist (j : ℕ) : D (j+1) = (q N : ℝ) - q (N-1-j) := by
    unfold D
    rw [show N - (j+1) = N-1-j by omega]
  have hleft : (∑ j ∈ range N, (D (j+1))⁻¹) ≤ Erdos950.f n := by
    simp_rw [hdist]
    exact endpoint n
  have hright :
      (∑ j ∈ range N, (D (j+1) - D j) / ((j : ℝ) + K)) ≤
        (1 + 2 * ε) * log N ^ 2 := by
    refine le_trans (le_of_eq ?_) hgap
    refine sum_congr rfl fun j _ => ?_
    rw [hdist]
    dsimp only [D, q, N]
    ring
  have hL : 0 < log N := Real.log_pos (by exact_mod_cast hN)
  have hmass : (1 - ε) * log N ≤ ∑ j ∈ range N, ((j : ℝ) + K + 1)⁻¹ := by
    refine le_trans ?_ (shifted_mass N K hN)
    rw [sub_mul, one_mul]
    exact sub_le_sub le_rfl hk
  have he : ((1 - ε) * log N) ^ 2 ≤ Erdos950.f n * ((1 + 2 * ε) * log N ^ 2) := by
    refine le_trans (pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hε') hL.le) hmass 2) ?_
    refine (gap_energy D N K hK (by simp [D]) hD).trans ?_
    have hx : 0 ≤ ∑ j ∈ range N, (D (j+1))⁻¹ :=
      sum_nonneg fun j hj => inv_nonneg.mpr (hD j (mem_range.mp hj)).le
    exact (mul_le_mul_of_nonneg_left hright hx).trans
      (mul_le_mul_of_nonneg_right hleft (by positivity))
  rw [mul_pow, ← mul_assoc] at he
  have h := (mul_le_mul_iff_left₀ (sq_pos_of_pos hL)).mp he
  apply (mul_le_mul_iff_left₀ (show 0 < 1 + 2 * ε by positivity)).mp
  exact le_trans (by nlinarith only [sq_nonneg ε]) h

private lemma long_sum (D : ℕ → ℝ) (N K R : ℕ) (A : ℝ)
    (hk : 1 ≤ K) (ha : 0 ≤ A) (hr : R < N) (h0 : 0 ≤ D R)
    (hd : ∀ k, R < k → k ≤ N → D k ≤ (k : ℝ) * A) :
    ∑ j ∈ Ico R N, (D (j+1) - D j) / ((j : ℝ) + K) ≤
      A * (1 + log ((N : ℝ) + 1) - log ((R : ℝ) + 1)) := by
  let F (j : ℕ) := D j / ((j : ℝ) + K) + A * log ((j : ℝ) + 1)
  have hk' : (1 : ℝ) ≤ K := by exact_mod_cast hk
  calc
    _ ≤ ∑ j ∈ Ico R N, (F (j+1) - F j) := by
      refine sum_le_sum fun j hj => ?_
      obtain ⟨hrj,hjn⟩ := mem_Ico.mp hj
      have hj' := hd (j+1) (by omega) (by omega)
      rw [Nat.cast_add_one] at hj'
      let x := (j : ℝ) + K
      let y := (j : ℝ) + 1
      have hy : 0 < y := by dsimp [y]; positivity
      have hyx : y ≤ x := by dsimp [x,y]; linarith
      have hx : 0 < x := hy.trans_le hyx
      have hx1 : 0 < x + 1 := by positivity
      have hy1 : 0 < y + 1 := by positivity
      have hlog : (y+1)⁻¹ ≤ log (y+1) - log y := by
        have hl := Real.one_sub_inv_le_log_of_pos (div_pos hy1 hy)
        rw [Real.log_div hy1.ne' hy.ne', inv_div] at hl
        refine (le_of_eq ?_).trans hl
        field_simp
        ring
      have hD : D (j+1) ≤ x * A := hj'.trans (mul_le_mul_of_nonneg_right hyx ha)
      have he :
          (D (j+1) - D j) / x - (D (j+1) / (x+1) - D j / x) =
            D (j+1) / x / (x+1) := by field_simp; ring
      have hb : D (j+1) / x / (x+1) ≤ A * (log (y+1) - log y) := by
        have hq : D (j+1) / x ≤ A := (div_le_iff₀ hx).mpr (by rwa [mul_comm])
        rw [div_eq_mul_inv (D (j+1) / x)]
        exact mul_le_mul hq ((inv_anti₀ hy1 (by linarith)).trans hlog) (by positivity) ha
      have hF : F (j+1) = D (j+1) / (x+1) + A * log (y+1) := by
        dsimp [F,x,y]
        rw [Nat.cast_add_one, add_right_comm (j : ℝ) 1 (K : ℝ)]
      rw [hF]
      change (D (j+1) - D j) / x ≤ _ - (D j / x + A * log y)
      linarith only [he, hb]
    _ = F N - F R := sum_Ico_sub F hr.le
    _ ≤ _ := by
      have hN : D N / ((N : ℝ) + K) ≤ A := by
        apply (div_le_iff₀ (by positivity : 0 < (N : ℝ) + K)).mpr
        exact (hd N hr le_rfl).trans (by rw [mul_comm A]; gcongr; simp)
      have hR : 0 ≤ D R / ((R : ℝ) + K) := div_nonneg h0 (by positivity)
      dsimp [F]
      linarith only [hN, hR]

private lemma large_rank_scale (N R : ℕ) (ε : ℝ) (hN : 1 < N)
    (hR : N ^ 2 ≤ (R + 1) ^ 3) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hlarge : 6 ≤ ε * log N) :
    (1 + ε) * log N * (1 + log ((N : ℝ) + 1) - log ((R : ℝ) + 1)) ≤
      (1 / 3 + ε) * log N ^ 2 := by
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  have hn' : (0 : ℝ) < N := by linarith
  have hL := Real.log_pos hn
  have hcut : 2 * log N ≤ 3 * log ((R : ℝ) + 1) := by
    have hp : (N : ℝ) ^ 2 ≤ ((R : ℝ) + 1) ^ 3 := by exact_mod_cast hR
    have h := Real.log_le_log (by positivity) hp
    rw [Real.log_pow, Real.log_pow] at h
    norm_num at h
    exact h
  have hadd : log ((N : ℝ) + 1) ≤ log N + 1 := by
    refine (Real.log_le_log (by positivity) (show (N : ℝ) + 1 ≤ N * (2 : ℝ) by linarith)).trans ?_
    rw [Real.log_mul hn'.ne' (by norm_num)]
    linarith only [Real.log_two_lt_d9]
  have hspan : (1 + ε) * (1 + log ((N : ℝ) + 1) - log ((R : ℝ) + 1)) ≤
      (1 / 3 + ε) * log N := by
    refine (mul_le_mul_of_nonneg_left (show 1 + log ((N : ℝ) + 1) - log ((R : ℝ) + 1) ≤
      2 + log N / 3 by linarith only [hcut, hadd]) (by positivity : 0 ≤ 1 + ε)).trans ?_
    nlinarith only [hlarge, hε']
  rw [mul_right_comm (1 + ε) (log N), sq, ← mul_assoc (1 / 3 + ε)]
  exact mul_le_mul_of_nonneg_right hspan hL.le

/-
# A logarithmic average for the cofinal upper bound in Erdős 950

Reorder the weighted sum of `f(n)/n` by the prime `p<n`. Its contribution
is bounded by `H_p/p`, since each summand is
`(1/(n-p) - 1/n)/p` and the finite harmonic sums telescope. For large
`p`, `H_p ≤ 1 + log p ≤ (1+η) log p`. The elementary upper half of
Mertens' first theorem then gives a logarithmic average upper bound
`(1+η) log X+O_η(1)`. An eventual lower bound `f(n)>1+2η` would violate
this estimate because the harmonic sum itself grows like `log X`.

The classical unweighted mean was recorded by Erdős, de Bruijn and
Turán in Erdős, *Problems and results on combinatorial number theory.
III*, §8, https://www.renyi.hu/~p_erdos/1977-27.pdf.
The short Mertens proof is adapted from @marcusbuffett's accepted
`Erdos955.erdos_955.variants.positive_density` proof, which credits
@senamakel's estimates in upstream PR #2394.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5671e9dd58a96a1b40500b760f969281298e08c2/proofs/Erdos950.erdos_950.parts.i.R1.H2.R1.H2.lean#L27-L37 (via LTS Wiki)
private lemma log_factorial_eq_sum (N : ℕ) :
    Real.log (N.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE N, ((N.factorial.factorization p : ℕ) : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    rw [Nat.mem_primesLE]
    exact ⟨(Nat.Prime.dvd_factorial hp.1).1 hp.2.1, hp.1⟩
  · intro p _
    simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5671e9dd58a96a1b40500b760f969281298e08c2/proofs/Erdos950.erdos_950.parts.i.R1.H2.R1.H2.lean#L39-L49 (via LTS Wiki)
private lemma div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (N : ℕ) :
    N / p ≤ N.factorial.factorization p := by
  rcases lt_or_ge N p with h | h
  · simp [Nat.div_eq_of_lt h]
  rw [Nat.factorization_factorial hp (Nat.lt_add_one (Nat.log p N))]
  have h1 : 1 ∈ Ico 1 (Nat.log p N + 1) := by
    simp only [mem_Ico, le_refl, true_and]
    have := Nat.log_pos hp.one_lt h
    omega
  have := Finset.single_le_sum (f := fun i => N / p ^ i) (fun i _ => Nat.zero_le _) h1
  simpa using this

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5671e9dd58a96a1b40500b760f969281298e08c2/proofs/Erdos950.erdos_950.parts.i.R1.H2.R1.H2.lean#L51-L57 (via LTS Wiki)
private lemma real_div_sub_one_le_nat_div (N p : ℕ) (hp : 0 < p) :
    (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := N) hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h2 : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by exact_mod_cast h
  rw [div_sub_one hp'.ne', div_le_iff₀ hp']
  linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5671e9dd58a96a1b40500b760f969281298e08c2/proofs/Erdos950.erdos_950.parts.i.R1.H2.R1.H2.lean#L59-L64 (via LTS Wiki)
private lemma log_factorial_le (N : ℕ) : Real.log (N.factorial : ℝ) ≤ N * Real.log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rw [← Real.log_pow]
  apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos N)
  exact_mod_cast Nat.factorial_le_pow N

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5671e9dd58a96a1b40500b760f969281298e08c2/proofs/Erdos950.erdos_950.parts.i.R1.H2.R1.H2.lean#L66-L93 (via LTS Wiki)
private lemma sum_log_div_le_nat (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ Real.log N + Real.log 4 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.primesLE_zero, Finset.sum_empty, Nat.cast_zero, Real.log_zero, zero_add]
    exact Real.log_nonneg (by norm_num)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) ≤
      Real.log (N.factorial : ℝ) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ hl
    calc
      (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := real_div_sub_one_le_nat_div N p hpp.pos
      _ ≤ _ := by exact_mod_cast div_le_factorization_factorial hpp N
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) =
      N * ∑ p ∈ Nat.primesLE N, Real.log p / p - Chebyshev.theta N := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  have hth := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have hf := log_factorial_le N
  rw [hsplit] at key
  have : (N : ℝ) * ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ N * (Real.log N + Real.log 4) := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5671e9dd58a96a1b40500b760f969281298e08c2/proofs/Erdos950.erdos_950.parts.i.R1.H2.R1.H2.lean#L95-L101 (via LTS Wiki)
private lemma harmonic_mono : Monotone (fun n : ℕ => (harmonic n : ℝ)) := by
  apply monotone_nat_of_le_succ
  intro n
  change (harmonic n : ℝ) ≤ (harmonic (n + 1) : ℝ)
  rw [harmonic_succ]
  push_cast
  exact le_add_of_nonneg_right (by positivity)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5671e9dd58a96a1b40500b760f969281298e08c2/proofs/Erdos950.erdos_950.parts.i.R1.H2.R1.H2.lean#L103-L104 (via LTS Wiki)
private lemma harmonic_nonnegative (n : ℕ) : 0 ≤ (harmonic n : ℝ) := by
  simpa using harmonic_mono (Nat.zero_le n)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5671e9dd58a96a1b40500b760f969281298e08c2/proofs/Erdos950.erdos_950.parts.i.R1.H2.R1.H2.lean#L106-L119 (via LTS Wiki)
private lemma harmonic_row (p k : ℕ) (hp : 0 < p) :
    (∑ j ∈ range k, (1 : ℝ) / ((j : ℝ) + 1) / ((p : ℝ) + j + 1)) =
      ((harmonic p : ℝ) + (harmonic k : ℝ) - (harmonic (p + k) : ℝ)) / p := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have hsum : p + k.succ = (p + k) + 1 := by omega
      rw [hsum, harmonic_succ k, harmonic_succ (p + k)]
      push_cast
      have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
      have hk0 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hpk0 : (p : ℝ) + k + 1 ≠ 0 := by positivity
      field_simp [hp0, hk0, hpk0]; ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5671e9dd58a96a1b40500b760f969281298e08c2/proofs/Erdos950.erdos_950.parts.i.R1.H2.R1.H2.lean#L121-L125 (via LTS Wiki)
private lemma f_nonnegative (n : ℕ) : 0 ≤ Erdos950.f n := by
  unfold Erdos950.f
  refine Finset.sum_nonneg fun p hp => ?_
  have hpn := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
  exact div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast hpn.le))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5671e9dd58a96a1b40500b760f969281298e08c2/proofs/Erdos950.erdos_950.parts.i.R1.H2.R1.H2.lean#L127-L140 (via LTS Wiki)
private lemma f_expand (N n : ℕ) (hn : n ∈ range (N + 1)) :
    Erdos950.f n / n =
      ∑ p ∈ Nat.primesLE N, if p < n then (1 : ℝ) / ((n : ℝ) - p) / n else 0 := by
  have hset : ((range n).filter (fun p : ℕ => Prime p)) =
      (Nat.primesLE N).filter (· < n) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_primesLE, Nat.prime_iff]
    constructor
    · rintro ⟨hp, hpr⟩
      exact ⟨⟨by have := Finset.mem_range.mp hn; omega, hpr⟩, hp⟩
    · rintro ⟨⟨_, hpr⟩, hp⟩
      exact ⟨hp, hpr⟩
  unfold Erdos950.f
  rw [Finset.sum_div, hset, Finset.sum_filter]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5671e9dd58a96a1b40500b760f969281298e08c2/proofs/Erdos950.erdos_950.parts.i.R1.H2.R1.H2.lean#L142-L172 (via LTS Wiki)
private lemma single_prime_row (N p : ℕ) (hp : p ∈ Nat.primesLE N) :
    ∑ n ∈ range (N + 1), (if p < n then (1 : ℝ) / ((n : ℝ) - p) / n else 0)
      ≤ (harmonic p : ℝ) / p := by
  rw [← Finset.sum_filter]
  have hrow :
      (∑ n ∈ (range (N + 1)).filter (fun n => p < n),
          (1 : ℝ) / ((n : ℝ) - p) / n) =
      ∑ j ∈ range (N - p), (1 : ℝ) / ((j : ℝ) + 1) / ((p : ℝ) + j + 1) := by
    refine Finset.sum_bij (fun n _ => n - p - 1) ?_ ?_ ?_ ?_
    · intro n hn
      obtain ⟨hnN, hpn⟩ := Finset.mem_filter.mp hn
      have := Finset.mem_range.mp hnN
      exact Finset.mem_range.mpr (by omega)
    · intro n hn m hm he
      have hpn := (Finset.mem_filter.mp hn).2
      have hpm := (Finset.mem_filter.mp hm).2
      omega
    · intro j hj
      have := Finset.mem_range.mp hj
      exact ⟨p + j + 1, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
    · intro n hn
      have hpn := (Finset.mem_filter.mp hn).2
      have hidx : p + (n - p - 1) + 1 = n := by omega
      have hr : (p : ℝ) + ((n - p - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hidx
      have hsub : (n : ℝ) - p = ((n - p - 1 : ℕ) : ℝ) + 1 := by linarith
      rw [hr, hsub]
  rw [hrow, harmonic_row p _ (Nat.mem_primesLE.mp hp).2.pos]
  exact div_le_div_of_nonneg_right (by
    have hm := harmonic_mono (show N - p ≤ p + (N - p) by omega)
    linarith) (Nat.cast_nonneg p)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5671e9dd58a96a1b40500b760f969281298e08c2/proofs/Erdos950.erdos_950.parts.i.R1.H2.R1.H2.lean#L174-L183 (via LTS Wiki)
private lemma weighted_sum_le (N : ℕ) :
    ∑ n ∈ range (N + 1), Erdos950.f n / n ≤ ∑ p ∈ Nat.primesLE N, (harmonic p : ℝ) / p := by
  calc
    _ = ∑ n ∈ range (N + 1),
        ∑ p ∈ Nat.primesLE N, if p < n then (1 : ℝ) / ((n : ℝ) - p) / n else 0 :=
      Finset.sum_congr rfl (f_expand N)
    _ = ∑ p ∈ Nat.primesLE N,
        ∑ n ∈ range (N + 1), if p < n then (1 : ℝ) / ((n : ℝ) - p) / n else 0 :=
      Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun p hp => single_prime_row N p hp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5671e9dd58a96a1b40500b760f969281298e08c2/proofs/Erdos950.erdos_950.parts.i.R1.H2.R1.H2.lean#L185-L225 (via LTS Wiki)
private lemma log_weighted_bound (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, ∀ N : ℕ, ∑ n ∈ range (N + 1), Erdos950.f n / n ≤
      (1 + η) * Real.log N + C := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨L, hL⟩ := Filter.eventually_atTop.1 (hlog.eventually_ge_atTop (1 / η))
  let K := ∑ p ∈ range L, (harmonic p : ℝ) / p
  have hscale : 0 ≤ 1 + η := by linarith
  refine ⟨(1 + η) * Real.log 4 + K, fun N => ?_⟩
  have hsmall : (∑ p ∈ Nat.primesLE N, if p < L then (harmonic p : ℝ) / p else 0) ≤ K := by
    rw [← Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    · intro p _ _
      exact div_nonneg (harmonic_nonnegative p) (Nat.cast_nonneg p)
  calc
    _ ≤ ∑ p ∈ Nat.primesLE N, (harmonic p : ℝ) / p := weighted_sum_le N
    _ ≤ ∑ p ∈ Nat.primesLE N,
        ((1 + η) * (Real.log p / p) + (if p < L then (harmonic p : ℝ) / p else 0)) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hpr := (Nat.mem_primesLE.mp hp).2
      have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
      by_cases hpL : p < L
      · rw [if_pos hpL]
        exact le_add_of_nonneg_left (mul_nonneg hscale (div_nonneg hlogp (Nat.cast_nonneg p)))
      · rw [if_neg hpL, add_zero]
        have hlarge : (1 : ℝ) ≤ Real.log p * η :=
          (div_le_iff₀ hη).mp (hL p (Nat.le_of_not_gt hpL))
        have hH : (harmonic p : ℝ) ≤ (1 + η) * Real.log p :=
          (harmonic_le_one_add_log p).trans (by nlinarith)
        calc
          _ ≤ ((1 + η) * Real.log p) / p :=
            div_le_div_of_nonneg_right hH (Nat.cast_nonneg p)
          _ = _ := by ring
    _ = (1 + η) * (∑ p ∈ Nat.primesLE N, Real.log p / p) +
        ∑ p ∈ Nat.primesLE N, (if p < L then (harmonic p : ℝ) / p else 0) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ (1 + η) * (Real.log N + Real.log 4) + K := by
      exact add_le_add (mul_le_mul_of_nonneg_left (sum_log_div_le_nat N) hscale) hsmall
    _ = _ := by ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5671e9dd58a96a1b40500b760f969281298e08c2/proofs/Erdos950.erdos_950.parts.i.R1.H2.R1.H2.lean#L227-L234 (via LTS Wiki)
private lemma reciprocal_prefix (X : ℕ) :
    ∑ n ∈ range (X + 1), (1 : ℝ) / n = (harmonic X : ℝ) := by
  induction X with
  | zero => simp
  | succ X ih =>
      rw [Finset.sum_range_succ, ih, harmonic_succ]
      push_cast
      simp [one_div]

-- Adapted from @TheBeems, with the final contradiction over the reals.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5671e9dd58a96a1b40500b760f969281298e08c2/proofs/Erdos950.erdos_950.parts.i.R1.H2.R1.H2.lean#L245-L297 (via LTS Wiki)
private lemma upper : liminf (fun n : ℕ => (Erdos950.f n : EReal)) atTop ≤ 1 := by
  by_contra! h
  obtain ⟨c, hc₁, hc₂⟩ := EReal.exists_between_coe_real h
  have hc' : 1 < c := EReal.coe_lt_coe_iff.mp (by simpa only [EReal.coe_one] using hc₁)
  have hc : 0 ≤ c := by linarith
  let η : ℝ := (c - 1) / 2
  have hη : 0 < η := by dsimp [η]; linarith
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (eventually_lt_of_lt_liminf hc₂)
  have hbad (n : ℕ) (hn : N ≤ n) : c ≤ Erdos950.f n :=
    (EReal.coe_lt_coe_iff.mp (hN n hn)).le
  obtain ⟨C, hC⟩ := log_weighted_bound η hη
  let K := ∑ n ∈ range N, c / (n : ℝ)
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.1
    (hlog.eventually_ge_atTop ((C + K + 1) / η))
  let X := max X₀ 1
  have hX : 1 ≤ X := le_max_right _ _
  have hX_large : C + K + 1 ≤ Real.log X * η :=
    (div_le_iff₀ hη).mp (hX₀ X (le_max_left _ _))
  have hsmall : (∑ n ∈ range (X + 1), (if n < N then c / (n : ℝ) else 0)) ≤ K := by
    rw [← Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hn).2
    · intro n _ _
      exact div_nonneg hc (Nat.cast_nonneg n)
  have hlower : c * (harmonic X : ℝ) ≤ (∑ n ∈ range (X + 1), Erdos950.f n / n) + K := by
    calc
      _ = ∑ n ∈ range (X + 1), c / (n : ℝ) := by
        rw [← reciprocal_prefix, Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ => by ring
      _ ≤ ∑ n ∈ range (X + 1), (Erdos950.f n / n + (if n < N then c / (n : ℝ) else 0)) := by
        refine Finset.sum_le_sum fun n _ => ?_
        by_cases hn : n < N
        · rw [if_pos hn]
          exact le_add_of_nonneg_left (div_nonneg (f_nonnegative n) (Nat.cast_nonneg n))
        · rw [if_neg hn, add_zero]
          exact div_le_div_of_nonneg_right (hbad n (Nat.le_of_not_gt hn)) (Nat.cast_nonneg n)
      _ ≤ _ := by rw [Finset.sum_add_distrib]; exact add_le_add le_rfl hsmall
  have hX_pos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hlogX : Real.log X ≤ (harmonic X : ℝ) :=
    (Real.log_le_log hX_pos (by exact_mod_cast Nat.le_succ X)).trans (log_add_one_le_harmonic X)
  have hcomparison : c * Real.log X ≤ (1 + η) * Real.log X + C + K :=
    ((mul_le_mul_of_nonneg_left hlogX hc).trans hlower).trans (add_le_add (hC X) le_rfl)
  dsimp [η] at hcomparison hX_large
  linarith only [hcomparison, hX_large]

/-- The first R preceding gaps, weighted by reciprocal rank with a shift.
The smallest admissible R is the ceiling of N^(2/3) minus one. The shift can depend
on N and prevents a few extremely recent gaps dominating the test. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∃ K R : ℕ,
    0 < K ∧ log ((K : ℝ) + 1) ≤ ε * log N ∧ R < N ∧ N ^ 2 ≤ (R+1) ^ 3 ∧
    (∑ j ∈ range R, ((Nat.nth Nat.Prime (N-j) : ℝ) - Nat.nth Nat.Prime (N-1-j)) /
      ((j : ℝ) + K)) ≤ (2 / 3 + ε) * log N ^ 2

/-- Long ranges in prime rank. This is the range accessible to the classical
prime number theorem in short intervals, with room in the exponent. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, k ≤ N → N ^ 2 ≤ k ^ 3 →
    (Nat.nth Nat.Prime N : ℝ) - Nat.nth Nat.Prime (N-k) ≤
      (k : ℝ) * ((1 + ε) * log N)

lemma lower (hshort : H1) (hlong : H2) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∀ᶠ n : ℕ in atTop, 1 - 4 * ε ≤ Erdos950.f n := by
  have hcount : Tendsto (Nat.count Nat.Prime) atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [eventually_ge_atTop (Nat.nth Nat.Prime b)] with n hn
    exact (Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime b).ge.trans
      (Nat.count_monotone Nat.Prime hn)
  have hlog : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hcount.eventually (hshort ε hε), hcount.eventually (hlong ε hε),
    hcount.eventually (eventually_gt_atTop 1),
    hcount.eventually (hlog.eventually_ge_atTop (6 / ε))] with n hs hl hn hbig
  let N := Nat.count Nat.Prime n
  let q := Nat.nth Nat.Prime
  let D (j : ℕ) := (q N : ℝ) - q (N-j)
  let A := (1 + ε) * log N
  obtain ⟨K, R, hK, hk, hr, hR, hsmall⟩ := hs
  refine lower_from_gaps n K ε hε hε' hn hK hk ?_
  let u (j : ℕ) := ((q (N-j) : ℝ) - q (N-1-j)) / ((j : ℝ) + K)
  have hq : StrictMono q := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hD : 0 ≤ D R := sub_nonneg.mpr (by exact_mod_cast hq.monotone (Nat.sub_le N R))
  have hd (k : ℕ) (hrk : R < k) (hkn : k ≤ N) : D k ≤ (k : ℝ) * A :=
    hl k hkn (hR.trans (Nat.pow_le_pow_left hrk 3))
  have hA : 0 ≤ A := mul_nonneg (by positivity) (Real.log_natCast_nonneg _)
  have hlarge : 6 ≤ ε * log N := by
    rw [mul_comm]
    exact (div_le_iff₀ hε).mp hbig
  have htail : (∑ j ∈ Ico R N, u j) ≤ (1 / 3 + ε) * log N ^ 2 := by
    refine le_trans ?_ (large_rank_scale N R ε hn hR hε hε' hlarge)
    refine le_trans (le_of_eq ?_) (long_sum D N K R A hK hA hr hD hd)
    refine sum_congr rfl fun j _ => ?_
    dsimp only [u, D]
    rw [show N - (j+1) = N-1-j by omega]
    ring
  change (∑ j ∈ range N, u j) ≤ (1 + 2 * ε) * log N ^ 2
  rw [← sum_range_add_sum_Ico u hr.le]
  refine (add_le_add hsmall htail).trans (le_of_eq ?_)
  ring

theorem main : H1 → H2 → type_of% @Erdos950.erdos_950.parts.i := by
  intro hshort hlong
  refine le_antisymm upper ?_
  by_contra! h
  obtain ⟨c, hc, hc'⟩ := EReal.exists_between_coe_real h
  have hc₁ : c < 1 := EReal.coe_lt_coe_iff.mp (by simpa only [EReal.coe_one] using hc')
  let ε := min 1 ((1 - c) / 4)
  have hε : 0 < ε := lt_min zero_lt_one (by linarith)
  have hcε : c ≤ 1 - 4 * ε := by
    have hbound : ε ≤ (1 - c) / 4 := min_le_right _ _
    linarith
  refine hc.not_ge (le_liminf_of_le (h := ?_))
  filter_upwards [lower hshort hlong ε hε (min_le_left _ _)] with n hn
  exact EReal.coe_le_coe_iff.mpr (hcε.trans hn)

end OMA.R_Erdos950_erdos_950_parts_i_R2
