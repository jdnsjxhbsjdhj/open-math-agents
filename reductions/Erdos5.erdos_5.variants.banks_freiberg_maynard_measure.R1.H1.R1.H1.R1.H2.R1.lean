import OMAReductions.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_measure_R1_H1_R1_H1_R1
import Mathlib

-- Reduction Erdos5.erdos_5.variants.banks_freiberg_maynard_measure.R1.H1.R1.H1.R1.H2.R1 of step
-- Erdos5.erdos_5.variants.banks_freiberg_maynard_measure.R1.H1.R1.H1.R1.H2
-- Source: W. D. Banks, T. Freiberg, J. Maynard, On limit points of the sequence of
-- normalized prime gaps, Proc. London Math. Soc. 113 (2016) 515-539, arXiv:1404.5094,
-- Section 4.2, deduction of Theorem 4.3 (i) with m = 1.
-- Credit: @bigdegenenergy

/-!
The deduction of Theorem 4.3 (i) from the sieve sums

BFM consider, for the Maynard-Tao weights w n = (sum of lambda over d i dividing n + h i) ^ 2,
the sum S of w n times (number of primes n + h i, minus m, minus the number of pairs
i < j in the same block with both n + h i, n + h j prime; with Lemma 4.5 (iii) and Lemma 4.6
this gives the main term 1 - 1 - 4 (k^2 / 18) (2 / k)^2 + 2 = 1/9 + 8/k for m = 1),
over n in (N, 2N] with n = b mod W. Lemmas 4.5 and 4.6 show S > 0.

* `H1` is that positivity statement (m = 1): it holds under the same hypotheses as the step,
  for some nonnegative weights supported on the residue class of b modulo every small prime
  other than Z. This is the analytic content (Lemmas 4.4, 4.5, 4.6).
* `H2` is the counting fact that makes a positive term useful: if a set of indices has more
  elements than one plus the number of its same-block pairs i < j, then two of its
  elements lie in different blocks.

`main` picks an n with a positive term in the sum of `H1`, so its weight is positive (hence n
is in the residue class) and its factor is positive, and then applies `H2` to the set of i
with n + h i prime.
-/

open Filter Real Finset

namespace OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_measure_R1_H1_R1_H1_R1_H2_R1

/-- BFM Section 4.2: the Maynard-Tao sieve sum with the block pair correction is positive. -/
def H1 : Prop :=
 ∀ c : ℝ, 0 < c → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → 144 ∣ k →
 ∃ δ C : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ 0 < C ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ K : ℝ,
 ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ Z : ℕ, (Z = 1 ∨ (Z.Prime ∧ c * log (log (N : ℝ)) ≤ (Z : ℝ))) →
 (∀ q₀ : ℕ, Squarefree q₀ → (q₀ : ℝ) < (N : ℝ) ^ (2 * ε) →
  (∀ p ∈ q₀.primeFactors, (p : ℝ) < (N : ℝ) ^ ((2 * ε) / log (log (N : ℝ)))) →
  ∀ x : ℕ, N ≤ x → x ≤ 3 * N → ∃ M : ℕ → ℝ,
  (∀ q ∈ (range ⌈(N : ℝ) ^ ((1 : ℝ) / 2 - δ)⌉₊).filter (fun q => 0 < q ∧ q₀ ∣ q ∧ Nat.Coprime q Z),
   ∀ a : ℕ, Nat.Coprime a q →
   |(∑ n ∈ (Icc 1 x).filter (fun n => n % q = a % q), ArithmeticFunction.vonMangoldt n) -
    (∑ n ∈ Icc 1 x, ArithmeticFunction.vonMangoldt n) / (q.totient : ℝ)| ≤ M q) ∧
  (∑ q ∈ (range ⌈(N : ℝ) ^ ((1 : ℝ) / 2 - δ)⌉₊).filter (fun q => 0 < q ∧ q₀ ∣ q ∧ Nat.Coprime q Z),
   M q) ≤ K * (N : ℝ) / ((q₀.totient : ℝ) * (log (N : ℝ)) ^ C)) →
 ∀ (h : Fin k → ℕ) (col : Fin k → Fin 9) (b : ℕ), Function.Injective h → (∀ i, h i ≤ N) →
 (∀ p : ℕ, p.Prime → ∃ r : ℕ, ∀ i, ¬ p ∣ h i + r) →
 (∀ i j, i < j → ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (h j : ℤ) - (h i : ℤ) → (p : ℝ) ≤ ε * log (N : ℝ)) →
 (∀ a : Fin 9, 9 * (univ.filter fun i => col i = a).card = k) →
 (∀ p : ℕ, p.Prime → (p : ℝ) ≤ ε * log (N : ℝ) → p ≠ Z → ∀ i, ¬ p ∣ b + h i) →
 ∃ w : ℕ → ℝ, (∀ n, 0 ≤ w n) ∧
 (∀ n, 0 < w n → ∀ p : ℕ, p.Prime → (p : ℝ) ≤ ε * log (N : ℝ) → p ≠ Z → n ≡ b [MOD p]) ∧
 0 < ∑ n ∈ Ioc N (2 * N), w n * (let P := univ.filter fun i => (n + h i).Prime
  (P.card : ℝ) - 1 - ((P ×ˢ P).filter fun q => q.1 < q.2 ∧ col q.1 = col q.2).card)

/-- A set with more elements than one plus its same-block pairs i < j meets two blocks. -/
def H2 : Prop :=
  ∀ (k : ℕ) (col : Fin k → Fin 9) (S : Finset (Fin k)),
    1 + ((S ×ˢ S).filter fun q => q.1 < q.2 ∧ col q.1 = col q.2).card < S.card →
      ∃ i ∈ S, ∃ j ∈ S, col i ≠ col j

/-- A finite sum with positive total has a positive term. -/
lemma exists_pos_term {s : Finset ℕ} {g : ℕ → ℝ} (hs : 0 < ∑ n ∈ s, g n) :
    ∃ n ∈ s, 0 < g n := by
  by_contra hc
  push_neg at hc
  exact (not_lt.mpr (Finset.sum_nonpos hc)) hs

theorem main : H1 → H2 → OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_measure_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 c hc
  obtain ⟨k₀, hk⟩ := h1 c hc
  refine ⟨k₀, fun k hk0 hk144 => ?_⟩
  obtain ⟨δ, C, hδ, hδ', hC, ε₀, hε₀, hs⟩ := hk k hk0 hk144
  refine ⟨δ, C, hδ, hδ', hC, ε₀, hε₀, fun ε hε hεlt K => ?_⟩
  obtain ⟨N₀, hN⟩ := hs ε hε hεlt K
  refine ⟨N₀, fun N hN0 Z hZ hBV h col b hinj hle hadm hsm hcol hb => ?_⟩
  obtain ⟨w, hw0, hwsupp, hpos⟩ := hN N hN0 Z hZ hBV h col b hinj hle hadm hsm hcol hb
  obtain ⟨n, hn, hg⟩ := exists_pos_term hpos
  have hwpos : 0 < w n := by
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hg with hp | hp
    · exact hp.1
    · exact absurd (hw0 n) (not_le.mpr hp.1)
  have hfac := (pos_iff_pos_of_mul_pos hg).mp hwpos
  dsimp only at hfac
  have hlt : 1 + (((Finset.univ.filter fun i => (n + h i).Prime) ×ˢ
      (Finset.univ.filter fun i => (n + h i).Prime)).filter
        fun q => q.1 < q.2 ∧ col q.1 = col q.2).card <
      (Finset.univ.filter fun i => (n + h i).Prime).card := by
    have hr : ((1 + (((Finset.univ.filter fun i => (n + h i).Prime) ×ˢ
        (Finset.univ.filter fun i => (n + h i).Prime)).filter
          fun q => q.1 < q.2 ∧ col q.1 = col q.2).card : ℕ) : ℝ) <
        ((Finset.univ.filter fun i => (n + h i).Prime).card : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hr
  obtain ⟨i, hi, j, hj, hij⟩ := h2 k col _ hlt
  exact ⟨n, (Finset.mem_Ioc.mp hn).1, (Finset.mem_Ioc.mp hn).2, hwsupp n hwpos, i, j, hij,
    (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2⟩

end OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_measure_R1_H1_R1_H1_R1_H2_R1
