import OMAReductions.R_Erdos5_erdos_5_variants_pintz_R2_H2_R1_H1_R1_H2_R1
import Mathlib

-- Reduction Erdos5.erdos_5.variants.pintz.R2.H2.R1.H1.R1.H2.R1.H1.R1 of step Erdos5.erdos_5.variants.pintz.R2.H2.R1.H1.R1.H2.R1.H1
-- Source: W. D. Banks, T. Freiberg, J. Maynard, On limit points of the sequence of
-- normalized prime gaps, Proc. London Math. Soc. 113 (2016) 515-539, arXiv:1404.5094,
-- Section 4.2: Lemma 4.5, Lemma 4.6 and the deduction of Theorem 4.3 (i) with m = 1.
-- Credit: @evowizz

/-!
The step asks for nonnegative weights `w`, supported on the class of `b` modulo every small
prime other than `Z`, such that the sum over `n` in `(N, 2N]` of
`w n * (#primes among n + h i, minus 1, minus #same-colour pairs i < j of primes)` is positive.

BFM take the Maynard-Tao weights
  `w n = (sum over d with d i dividing n + h i of lambda d) ^ 2`, for `n` in the class of `b`,
  `lambda d = (prod mu (d i)) * sum_j prod_l F j l (log (d l) / log N)` if `prod d i` is coprime to `Z`,
built from smooth compactly supported `F j l` whose products are supported on `sum t l <= delta`.
With `F' = sum_j prod_l (F j l)'`, `I = int F'^2`, `J i = int (int F' dt_i)^2` and
`L i j = int (int int F' dt_i dt_j)^2` (the coordinates integrated out are given a dummy range
`[0, 1]` in the outer integral, which does not change the value), and the main term
`A = N / W * (W / (phi W * log N)) ^ k`, `W` the product of the primes `<= eps log N` other than `Z`:

* `H1` is Lemma 4.5 (i) and (ii): `sum w <= (1 + eta) A I` and
  `sum over n with n + h i prime of w >= (1 - eta) A J i`, for `N` large.
* `H2` is Lemma 4.5 (iii) (with the sieve upper bound `1_P <= (sum_e mu e G (log e / log N))^2`,
  `G` supported on `[0, 1/4 - 2 delta]`, `int G'^2 <= 4 / (1 - 8 delta) + o(1)`):
  `sum over n with n + h i, n + h j prime of w <= (4 / (1 - 8 delta) + eta) A L i j`.
* `H3` is Lemma 4.6 (pure real analysis, with `delta rho log k = 2`): for `k` large there is such
  an `F` with support parameter `delta < tau`, `I > 0`, `J i >= (1 - tau) (2 / k) I` and
  `L i j <= (1 + tau) (2 / k)^2 I`.

`main` takes `tau = eta = 1/1000`. A balanced 9-colouring has at most `k^2 / 18` same-colour pairs
`i < j`, so the sum is at least `A I (2 (0.999)^2 - 1.001 - (2/9)(4.041)(1.001)) > 0`.
The weights, the main term and the integrals enter each hypothesis as variables fixed by equations,
so the three hypotheses are independent of each other.
-/

open Filter Real Finset MeasureTheory
open scoped Classical Nat ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius

namespace OMA.R_Erdos5_erdos_5_variants_pintz_R2_H2_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
∀ c : ℝ, 0 < c → ∀ k : ℕ, 0 < k → ∀ δ : ℝ, 0 < δ → δ < 1 / 20 → ∀ (m:ℕ) (F : Fin m → Fin k → ℝ → ℝ),
(∀ j l, ContDiff ℝ (⊤ : ℕ∞) (F j l) ∧ HasCompactSupport (F j l) ∧ ∀ t, 0 ≤ F j l t) →
(∀ j (t : Fin k → ℝ), (∀ l, 0 ≤ t l) → ∏ l, F j l (t l) ≠ 0 → ∑ l, t l ≤ δ) →
∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C : ℝ, C₀ ≤ C → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
∀ K η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ Z : ℕ,
(Z = 1 ∨ (Z.Prime ∧ c * log (log (N:ℝ)) ≤ (Z:ℝ))) →
(∀ q₀ : ℕ, Squarefree q₀ → (q₀:ℝ) < (N:ℝ) ^ (2 * ε) →
(∀ p ∈ q₀.primeFactors, (p:ℝ) < (N:ℝ) ^ ((2 * ε) / log (log (N:ℝ)))) →
∀ x : ℕ, N ≤ x → x ≤ 3 * N → ∃ M : ℕ → ℝ,
(∀ q ∈ (range ⌈(N:ℝ) ^ ((1:ℝ) / 2 - δ)⌉₊).filter (fun q => 0 < q ∧ q₀ ∣ q ∧ q.Coprime Z),
∀ a : ℕ, a.Coprime q →
|(∑ n ∈ (Icc 1 x).filter (fun n => n % q = a % q), Λ n) - (∑ n ∈ Icc 1 x, Λ n) / (φ q : ℝ)| ≤ M q) ∧
(∑ q ∈ (range ⌈(N:ℝ) ^ ((1:ℝ) / 2 - δ)⌉₊).filter (fun q => 0 < q ∧ q₀ ∣ q ∧ q.Coprime Z),
M q) ≤ K * (N:ℝ) / ((φ q₀ : ℝ) * (log (N:ℝ)) ^ C)) →
∀ (h : Fin k → ℕ) (b:ℕ), (∀ i, h i ≤ N) →
(∀ i j, i < j → ∀ p : ℕ, p.Prime → (p:ℤ) ∣ (h j : ℤ) - (h i : ℤ) → (p:ℝ) ≤ ε * log (N:ℝ)) →
(∀ p : ℕ, p.Prime → (p:ℝ) ≤ ε * log (N:ℝ) → p ≠ Z → ∀ i, ¬ p ∣ b + h i) →
∀ W : ℕ, W = ∏ p ∈ (range (⌊ε * log N⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≠ Z), p →
∀ A : ℝ, A = N / W * (W / (φ W * log N)) ^ k →
∀ w : ℕ → ℝ, (∀ n, w n = if ∀ p : ℕ, p.Prime → (p:ℝ) ≤ ε * log N → p ≠ Z → n ≡ b [MOD p] then
(∑ d ∈ Fintype.piFinset fun i => (n + h i).divisors, if (∏ i, d i).Coprime Z then
(∏ i, (μ (d i) : ℝ)) * ∑ j, ∏ l, F j l (log (d l) / log N) else 0) ^ 2 else 0) →
∀ I : ℝ, I = (∫ t in Set.univ.pi fun _ => Set.Ici (0:ℝ), (∑ j, ∏ l, deriv (F j l) (t l)) ^ 2) →
∀ J : Fin k → ℝ, (∀ i₀, J i₀ = ∫ t in Set.univ.pi fun i => if i = i₀ then Set.Icc (0:ℝ) 1 else Set.Ici 0,
(∫ u in Set.Ici (0:ℝ), ∑ j, ∏ l, deriv (F j l) (Function.update t i₀ u l)) ^ 2) →
∑ n ∈ Ioc N (2 * N), w n ≤ (1 + η) * A * I ∧
∀ i₀, (1 - η) * A * J i₀ ≤ ∑ n ∈ Ioc N (2 * N), if (n + h i₀).Prime then w n else 0

def H2 : Prop :=
∀ c : ℝ, 0 < c → ∀ k : ℕ, 0 < k → ∀ δ : ℝ, 0 < δ → δ < 1 / 20 → ∀ (m:ℕ) (F : Fin m → Fin k → ℝ → ℝ),
(∀ j l, ContDiff ℝ (⊤ : ℕ∞) (F j l) ∧ HasCompactSupport (F j l) ∧ ∀ t, 0 ≤ F j l t) →
(∀ j (t : Fin k → ℝ), (∀ l, 0 ≤ t l) → ∏ l, F j l (t l) ≠ 0 → ∑ l, t l ≤ δ) →
∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C : ℝ, C₀ ≤ C → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
∀ K η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ Z : ℕ,
(Z = 1 ∨ (Z.Prime ∧ c * log (log (N:ℝ)) ≤ (Z:ℝ))) →
(∀ q₀ : ℕ, Squarefree q₀ → (q₀:ℝ) < (N:ℝ) ^ (2 * ε) →
(∀ p ∈ q₀.primeFactors, (p:ℝ) < (N:ℝ) ^ ((2 * ε) / log (log (N:ℝ)))) →
∀ x : ℕ, N ≤ x → x ≤ 3 * N → ∃ M : ℕ → ℝ,
(∀ q ∈ (range ⌈(N:ℝ) ^ ((1:ℝ) / 2 - δ)⌉₊).filter (fun q => 0 < q ∧ q₀ ∣ q ∧ q.Coprime Z),
∀ a : ℕ, a.Coprime q →
|(∑ n ∈ (Icc 1 x).filter (fun n => n % q = a % q), Λ n) - (∑ n ∈ Icc 1 x, Λ n) / (φ q : ℝ)| ≤ M q) ∧
(∑ q ∈ (range ⌈(N:ℝ) ^ ((1:ℝ) / 2 - δ)⌉₊).filter (fun q => 0 < q ∧ q₀ ∣ q ∧ q.Coprime Z),
M q) ≤ K * (N:ℝ) / ((φ q₀ : ℝ) * (log (N:ℝ)) ^ C)) →
∀ (h : Fin k → ℕ) (b:ℕ), (∀ i, h i ≤ N) →
(∀ i j, i < j → ∀ p : ℕ, p.Prime → (p:ℤ) ∣ (h j : ℤ) - (h i : ℤ) → (p:ℝ) ≤ ε * log (N:ℝ)) →
(∀ p : ℕ, p.Prime → (p:ℝ) ≤ ε * log (N:ℝ) → p ≠ Z → ∀ i, ¬ p ∣ b + h i) →
∀ W : ℕ, W = ∏ p ∈ (range (⌊ε * log N⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≠ Z), p →
∀ A : ℝ, A = N / W * (W / (φ W * log N)) ^ k →
∀ w : ℕ → ℝ, (∀ n, w n = if ∀ p : ℕ, p.Prime → (p:ℝ) ≤ ε * log N → p ≠ Z → n ≡ b [MOD p] then
(∑ d ∈ Fintype.piFinset fun i => (n + h i).divisors, if (∏ i, d i).Coprime Z then
(∏ i, (μ (d i) : ℝ)) * ∑ j, ∏ l, F j l (log (d l) / log N) else 0) ^ 2 else 0) →
∀ L : Fin k → Fin k → ℝ, (∀ i₀ j₀, L i₀ j₀ =
∫ t in Set.univ.pi fun i => if i = i₀ ∨ i = j₀ then Set.Icc (0:ℝ) 1 else Set.Ici 0,
(∫ u in Set.Ici (0:ℝ), ∫ v in Set.Ici (0:ℝ),
∑ j, ∏ l, deriv (F j l) (Function.update (Function.update t i₀ u) j₀ v l)) ^ 2) →
∀ i₀ j₀, i₀ ≠ j₀ → (∑ n ∈ Ioc N (2 * N), if (n + h i₀).Prime ∧ (n + h j₀).Prime then w n else 0) ≤
(4 / (1 - 8 * δ) + η) * A * L i₀ j₀

def H3 : Prop :=
 ∀ τ : ℝ, 0 < τ → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∃ δ : ℝ, 0 < δ ∧ δ < τ ∧
 ∃ (m : ℕ) (F : Fin m → Fin k → ℝ → ℝ),
 (∀ j l, ContDiff ℝ (⊤ : ℕ∞) (F j l) ∧ HasCompactSupport (F j l) ∧ ∀ t, 0 ≤ F j l t) ∧
 (∀ j (t : Fin k → ℝ), (∀ l, 0 ≤ t l) → ∏ l, F j l (t l) ≠ 0 → ∑ l, t l ≤ δ) ∧
 ∀ I : ℝ, I = (∫ t in Set.univ.pi fun _ => Set.Ici (0 : ℝ), (∑ j, ∏ l, deriv (F j l) (t l)) ^ 2) →
 ∀ J : Fin k → ℝ, (∀ i₀, J i₀ = ∫ t in Set.univ.pi fun i => if i = i₀ then Set.Icc (0 : ℝ) 1 else Set.Ici 0,
  (∫ u in Set.Ici (0 : ℝ), ∑ j, ∏ l, deriv (F j l) (Function.update t i₀ u l)) ^ 2) →
 ∀ L : Fin k → Fin k → ℝ, (∀ i₀ j₀, L i₀ j₀ =
  ∫ t in Set.univ.pi fun i => if i = i₀ ∨ i = j₀ then Set.Icc (0 : ℝ) 1 else Set.Ici 0,
  (∫ u in Set.Ici (0 : ℝ), ∫ v in Set.Ici (0 : ℝ),
   ∑ j, ∏ l, deriv (F j l) (Function.update (Function.update t i₀ u) j₀ v l)) ^ 2) →
 0 < I ∧ (∀ i₀, (1 - τ) * (2 / (k : ℝ)) * I ≤ J i₀) ∧
  (∀ i₀ j₀, i₀ ≠ j₀ → L i₀ j₀ ≤ (1 + τ) * (2 / (k : ℝ)) ^ 2 * I)

/-- The weighted count of the step, split into the sums of `H1` and `H2`. -/
lemma key_sum {k : ℕ} (N : ℕ) (h : Fin k → ℕ) (col : Fin k → Fin 9) (w : ℕ → ℝ) :
    ∑ n ∈ Ioc N (2 * N), w n * (let P := univ.filter fun i => (n + h i).Prime
      (P.card : ℝ) - 1 - ((P ×ˢ P).filter fun q => q.1 < q.2 ∧ col q.1 = col q.2).card) =
    ∑ i, (∑ n ∈ Ioc N (2 * N), if (n + h i).Prime then w n else 0) -
      ∑ n ∈ Ioc N (2 * N), w n -
      ∑ q ∈ (univ.filter fun q : Fin k × Fin k => q.1 < q.2 ∧ col q.1 = col q.2),
        ∑ n ∈ Ioc N (2 * N), if (n + h q.1).Prime ∧ (n + h q.2).Prime then w n else 0 := by
  have hn : ∀ n, w n * (let P := univ.filter fun i => (n + h i).Prime
      (P.card : ℝ) - 1 - ((P ×ˢ P).filter fun q => q.1 < q.2 ∧ col q.1 = col q.2).card) =
      ∑ i, (if (n + h i).Prime then w n else 0) - w n -
      ∑ q ∈ (univ.filter fun q : Fin k × Fin k => q.1 < q.2 ∧ col q.1 = col q.2),
        (if (n + h q.1).Prime ∧ (n + h q.2).Prime then w n else 0) := by
    intro n
    have h1 : (((univ.filter fun i => (n + h i).Prime) ×ˢ
        (univ.filter fun i => (n + h i).Prime)).filter fun q => q.1 < q.2 ∧ col q.1 = col q.2) =
        (univ.filter fun q : Fin k × Fin k => q.1 < q.2 ∧ col q.1 = col q.2).filter
          (fun q => (n + h q.1).Prime ∧ (n + h q.2).Prime) := by
      ext q
      simp only [mem_filter, mem_product, mem_univ, true_and]
      tauto
    simp only []
    rw [h1, card_filter, card_filter]
    push_cast
    rw [mul_sub, mul_sub, mul_sum, mul_sum, mul_one]
    simp only [mul_ite, mul_one, mul_zero]
  rw [sum_congr rfl (fun n _ => hn n), sum_sub_distrib, sum_sub_distrib, sum_comm,
    sum_comm (s := Ioc N (2 * N))]

/-- A balanced colouring by 9 colours has at most `k ^ 2 / 18` same-colour pairs `i < j`. -/
lemma pairs_card {k : ℕ} (col : Fin k → Fin 9)
    (hcol : ∀ a : Fin 9, 9 * (univ.filter fun i => col i = a).card = k) :
    18 * (univ.filter fun q : Fin k × Fin k => q.1 < q.2 ∧ col q.1 = col q.2).card ≤ k ^ 2 := by
  set Pr := univ.filter fun q : Fin k × Fin k => q.1 < q.2 ∧ col q.1 = col q.2
  set D := univ.filter fun q : Fin k × Fin k => col q.1 = col q.2
  have hD : 9 * D.card = k ^ 2 := by
    have hc : D.card = ∑ i : Fin k, (univ.filter fun j => col j = col i).card := by
      simp only [D, card_filter, Fintype.sum_prod_type]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      simp only [eq_comm]
    rw [hc, mul_sum]
    simp only [hcol, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, sq]
  have hsub : Pr ∪ Pr.image Prod.swap ⊆ D := by
    intro q hq
    simp only [Pr, D, mem_union, mem_image, mem_filter, mem_univ, true_and] at hq ⊢
    rcases hq with ⟨_, hq⟩ | ⟨r, ⟨_, hr⟩, rfl⟩
    · exact hq
    · exact hr.symm
  have hdisj : Disjoint Pr (Pr.image Prod.swap) := by
    rw [disjoint_left]
    intro q hq hq'
    simp only [Pr, mem_image, mem_filter, mem_univ, true_and] at hq hq'
    obtain ⟨r, ⟨hr, _⟩, rfl⟩ := hq'
    exact lt_asymm hr hq.1
  have hcard : (Pr.image Prod.swap).card = Pr.card :=
    card_image_of_injective _ Prod.swap_injective
  have hle := card_le_card hsub
  rw [card_union_of_disjoint hdisj, hcard] at hle
  calc 18 * Pr.card = 9 * (Pr.card + Pr.card) := by ring
    _ ≤ 9 * D.card := Nat.mul_le_mul_left 9 hle
    _ = k ^ 2 := hD

theorem main : H1 → H2 → H3 → OMA.R_Erdos5_erdos_5_variants_pintz_R2_H2_R1_H1_R1_H2_R1.H1 := by
  intro hA hB hC c hc
  obtain ⟨k₀, hk₀⟩ := hC (1 / 1000) (by norm_num)
  refine ⟨max k₀ 1, fun k hk _ => ?_⟩
  have hkpos : 0 < k := lt_of_lt_of_le Nat.one_pos (le_trans (le_max_right _ _) hk)
  obtain ⟨δ, hδ0, hδτ, m, F, hFs, hFsupp, hFint⟩ := hk₀ k (le_trans (le_max_left _ _) hk)
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = ∫ t in Set.univ.pi (fun _ : Fin k => Set.Ici (0 : ℝ)),
      (∑ j, ∏ l, deriv (F j l) (t l)) ^ 2 := ⟨_, rfl⟩
  obtain ⟨J, hJdef⟩ : ∃ J : Fin k → ℝ, ∀ i₀, J i₀ =
      ∫ t in Set.univ.pi (fun i : Fin k => if i = i₀ then Set.Icc (0 : ℝ) 1 else Set.Ici 0),
        (∫ u in Set.Ici (0 : ℝ), ∑ j, ∏ l, deriv (F j l) (Function.update t i₀ u l)) ^ 2 :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨L, hLdef⟩ : ∃ L : Fin k → Fin k → ℝ, ∀ i₀ j₀, L i₀ j₀ =
      ∫ t in Set.univ.pi (fun i : Fin k => if i = i₀ ∨ i = j₀ then Set.Icc (0 : ℝ) 1 else Set.Ici 0),
        (∫ u in Set.Ici (0 : ℝ), ∫ v in Set.Ici (0 : ℝ),
          ∑ j, ∏ l, deriv (F j l) (Function.update (Function.update t i₀ u) j₀ v l)) ^ 2 :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨hIpos, hJ, hL⟩ := hFint I hI J hJdef L hLdef
  have hδ20 : δ < 1 / 20 := by linarith
  obtain ⟨CA, hCA, hA1⟩ := hA c hc k hkpos δ hδ0 hδ20 m F hFs hFsupp
  obtain ⟨CB, hCB, hB1⟩ := hB c hc k hkpos δ hδ0 hδ20 m F hFs hFsupp
  refine ⟨δ, max CA CB, hδ0, by linarith, lt_of_lt_of_le hCA (le_max_left _ _), ?_⟩
  obtain ⟨εA, hεA, hA2⟩ := hA1 (max CA CB) (le_max_left _ _)
  obtain ⟨εB, hεB, hB2⟩ := hB1 (max CA CB) (le_max_right _ _)
  refine ⟨min εA εB, lt_min hεA hεB, fun ε hε hεlt K => ?_⟩
  obtain ⟨NA, hNA⟩ := hA2 ε hε (lt_of_lt_of_le hεlt (min_le_left _ _)) K (1 / 1000) (by norm_num)
  obtain ⟨NB, hNB⟩ := hB2 ε hε (lt_of_lt_of_le hεlt (min_le_right _ _)) K (1 / 1000) (by norm_num)
  refine ⟨max (max NA NB) 2, fun N hN Z hZ hBV h col b hinj hle hadm hsm hcol hb => ?_⟩
  have hNA' : NA ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNB' : NB ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  obtain ⟨W, hW⟩ : ∃ W : ℕ,
      W = ∏ p ∈ (range (⌊ε * log (N : ℝ)⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≠ Z), p :=
    ⟨_, rfl⟩
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = N / W * (W / (φ W * log N)) ^ k := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℕ → ℝ, ∀ n, w n =
      if (∀ p : ℕ, p.Prime → (p : ℝ) ≤ ε * log (N : ℝ) → p ≠ Z → n ≡ b [MOD p]) then
        (∑ d ∈ Fintype.piFinset (fun i => (n + h i).divisors),
          if Nat.Coprime (∏ i, d i) Z then
            (∏ i, (ArithmeticFunction.moebius (d i) : ℝ)) *
              ∑ j, ∏ l, F j l (log (d l : ℝ) / log (N : ℝ))
          else 0) ^ 2
      else 0 := ⟨_, fun _ => rfl⟩
  obtain ⟨hS0, hS1⟩ := hNA N hNA' Z hZ hBV h b hle hsm hb W hW A hAdef w hw I hI J hJdef
  have hS2 := hNB N hNB' Z hZ hBV h b hle hsm hb W hW A hAdef w hw L hLdef
  refine ⟨w, fun n => ?_, fun n hn => ?_, ?_⟩
  · rw [hw n]
    split_ifs
    · exact sq_nonneg _
    · exact le_rfl
  · rw [hw n] at hn
    split_ifs at hn with hcond
    · exact hcond
    · exact absurd hn (lt_irrefl _)
  rw [key_sum N h col w]
  have hWpos : 0 < W := by
    rw [hW]
    exact prod_pos fun p hp => (mem_filter.mp hp).2.1.pos
  have hlog : 0 < log (N : ℝ) := Real.log_pos (by exact_mod_cast hN2)
  have hApos : 0 < A := by
    have := Nat.totient_pos.mpr hWpos
    rw [hAdef]
    positivity
  have hX : 0 < A * I := mul_pos hApos hIpos
  have hk' : (0 : ℝ) < k := by exact_mod_cast hkpos
  -- the sums with one prime
  have hsum1 : 2 * (1 - 1 / 1000) * (1 - 1 / 1000) * (A * I) ≤
      ∑ i, (∑ n ∈ Ioc N (2 * N), if (n + h i).Prime then w n else 0) := by
    have hterm : ∀ i ∈ (univ : Finset (Fin k)),
        (1 - 1 / 1000) * A * ((1 - 1 / 1000) * (2 / (k : ℝ)) * I) ≤
          ∑ n ∈ Ioc N (2 * N), if (n + h i).Prime then w n else 0 := fun i _ =>
      le_trans (mul_le_mul_of_nonneg_left (hJ i) (mul_nonneg (by norm_num) hApos.le)) (hS1 i)
    calc 2 * (1 - 1 / 1000) * (1 - 1 / 1000) * (A * I)
        = ∑ _i : Fin k, (1 - 1 / 1000) * A * ((1 - 1 / 1000) * (2 / (k : ℝ)) * I) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
      _ ≤ _ := sum_le_sum hterm
  -- the sums with two primes
  have hcoef : 4 / (1 - 8 * δ) ≤ 101 / 25 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  set Y : ℝ := (101 / 25 + 1 / 1000) * A * ((1 + 1 / 1000) * (2 / (k : ℝ)) ^ 2 * I) with hY
  have hY0 : 0 ≤ Y := by positivity
  have hsum2 : ∑ q ∈ (univ.filter fun q : Fin k × Fin k => q.1 < q.2 ∧ col q.1 = col q.2),
      (∑ n ∈ Ioc N (2 * N), if (n + h q.1).Prime ∧ (n + h q.2).Prime then w n else 0) ≤
      2 / 9 * (101 / 25 + 1 / 1000) * (1 + 1 / 1000) * (A * I) := by
    have hterm : ∀ q ∈ (univ.filter fun q : Fin k × Fin k => q.1 < q.2 ∧ col q.1 = col q.2),
        (∑ n ∈ Ioc N (2 * N), if (n + h q.1).Prime ∧ (n + h q.2).Prime then w n else 0) ≤ Y := by
      intro q hq
      have hne : q.1 ≠ q.2 := ne_of_lt (mem_filter.mp hq).2.1
      have h4 : 0 ≤ 4 / (1 - 8 * δ) := div_nonneg (by norm_num) (by linarith)
      have hR : 0 ≤ A * ((1 + 1 / 1000) * (2 / (k : ℝ)) ^ 2 * I) := by positivity
      calc _ ≤ (4 / (1 - 8 * δ) + 1 / 1000) * A * L q.1 q.2 := hS2 q.1 q.2 hne
        _ ≤ (4 / (1 - 8 * δ) + 1 / 1000) * A * ((1 + 1 / 1000) * (2 / (k : ℝ)) ^ 2 * I) :=
          mul_le_mul_of_nonneg_left (hL q.1 q.2 hne) (by positivity)
        _ = (4 / (1 - 8 * δ) + 1 / 1000) * (A * ((1 + 1 / 1000) * (2 / (k : ℝ)) ^ 2 * I)) := by
          ring
        _ ≤ (101 / 25 + 1 / 1000) * (A * ((1 + 1 / 1000) * (2 / (k : ℝ)) ^ 2 * I)) :=
          mul_le_mul_of_nonneg_right (by linarith) hR
        _ = Y := by rw [hY]; ring
    have hcardR : ((univ.filter fun q : Fin k × Fin k => q.1 < q.2 ∧ col q.1 = col q.2).card : ℝ) *
        18 ≤ (k : ℝ) ^ 2 := by
      have := pairs_card col hcol
      have h' : ((18 * (univ.filter fun q : Fin k × Fin k =>
          q.1 < q.2 ∧ col q.1 = col q.2).card : ℕ) : ℝ) ≤ ((k ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast this
      push_cast at h'
      linarith
    calc _ ≤ ((univ.filter fun q : Fin k × Fin k => q.1 < q.2 ∧ col q.1 = col q.2).card : ℝ) * Y := by
          have := sum_le_card_nsmul _ _ _ hterm
          rwa [nsmul_eq_mul] at this
      _ ≤ (k : ℝ) ^ 2 / 18 * Y := by
          apply mul_le_mul_of_nonneg_right _ hY0
          rw [le_div_iff₀ (by norm_num)]
          exact hcardR
      _ = 2 / 9 * (101 / 25 + 1 / 1000) * (1 + 1 / 1000) * (A * I) := by
          rw [hY]
          field_simp
          ring
  have hS0' : ∑ n ∈ Ioc N (2 * N), w n ≤ (1 + 1 / 1000) * (A * I) := by
    rw [← mul_assoc]; exact hS0
  nlinarith [hsum1, hsum2, hS0', hX]

end OMA.R_Erdos5_erdos_5_variants_pintz_R2_H2_R1_H1_R1_H2_R1_H1_R1
