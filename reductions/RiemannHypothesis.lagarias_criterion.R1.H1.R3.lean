import OMAReductions.R_RiemannHypothesis_lagarias_criterion_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
Reduction R3 of RiemannHypothesis.lagarias_criterion.R1.H1

Proves `OMA.R_RiemannHypothesis_lagarias_criterion_R1.H1` by:
1. Directly verifying Lagarias' inequality for all `1 < n ≤ 5040` via a kernel-checked rational certificate.
2. Proving unconditionally that Robin's inequality implies Lagarias' inequality for every `n > 5040`.
3. Proving unconditionally the complete prime-benchmark exponent-proxy reduction for every `n` with
   `74500 ≤ log n`, isolating the two analytic RH prime-sum inequalities at threshold `H ≥ 74500`
   with separation constant `113 / 50`.

This leaves four independent hypotheses:
* `H1`: unconditional Robin inequality on `5040 < n < 131072`;
* `H2`: unconditional Robin inequality on `131072 ≤ n` with `log n < 74500`;
* `H3`: conditional prime-benchmark upper bound for `74500 ≤ H` under `RiemannHypothesis`;
* `H4`: conditional prime-square loss lower bound for `74500 ≤ H` under `RiemannHypothesis`.

Portions of the rational certificate, Lagarias-to-Robin comparison, and prime-benchmark proxy
reduction follow the Mathlib / Robin1984 (Apache-2.0) formalizations in this repository.
-/

namespace OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R3

open Real Finset
open scoped ArithmeticFunction.sigma

/-- Unconditional Robin inequality on the small range `5040 < n < 131072`. -/
def H1 : Prop :=
  ∀ n : ℕ, 5040 < n → n < 131072 →
    (σ 1 n : ℝ) < exp eulerMascheroniConstant * n * log (log n)

/-- Unconditional Robin inequality on the intermediate range `131072 ≤ n` with `log n < 74500`. -/
def H2 : Prop :=
  ∀ n : ℕ, 131072 ≤ n → log (n : ℝ) < 74500 →
    (σ 1 n : ℝ) < exp eulerMascheroniConstant * n * log (log n)

/-- Conditional upper estimate for the finite prime benchmark for `74500 ≤ H`. -/
def H3 : Prop :=
  RiemannHypothesis → ∀ H : ℝ, 74500 ≤ H →
    ∀ T : Finset ℕ, (∀ p ∈ T, Nat.Prime p) →
      (∑ p ∈ T, -(log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ))) +
        (∑ p ∈ Nat.primesLE ⌊H⌋₊, (1 / (p : ℝ) - log p / (H * log H))) +
        H / (H * log H) <
        eulerMascheroniConstant + log (log H) +
          (113 / 50 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * (log H)⁻¹)

/-- Conditional lower estimate for the prime-square exponent loss for `74500 ≤ H`. -/
def H4 : Prop :=
  RiemannHypothesis → ∀ H : ℝ, 74500 ≤ H →
    (113 / 50 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * (log H)⁻¹) ≤
      ∑ p ∈ Nat.primesLE ⌊H / 2⌋₊, min (log p / (H * log H)) ((p : ℝ)⁻¹ ^ 2)

section SmallLagarias

private def spair (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 => spair n d +
      (if (d + 1) ∣ n then (if (d + 1) * (d + 1) = n then d + 1 else d + 1 + n / (d + 1)) else 0)

private lemma spair_eq (n d : ℕ) :
    spair n d = ∑ e ∈ (Finset.Ico 1 (d + 1)).filter (fun e => e ∣ n),
      (if e * e = n then e else e + n / e) := by
  induction d with
  | zero => simp [spair]
  | succ d ih =>
    rw [spair, ih, Nat.Ico_succ_right_eq_insert_Ico (by omega : 1 ≤ d + 1), Finset.filter_insert]
    by_cases h : (d + 1) ∣ n
    · rw [if_pos h, if_pos h, Finset.sum_insert (by simp), add_comm]
    · rw [if_neg h, if_neg h, Nat.add_zero]

private lemma sigma_le_aux (n s : ℕ) (hs : n < (s + 1) * (s + 1)) :
    ∑ d ∈ n.divisors, d ≤ ∑ e ∈ (Finset.Ico 1 (s + 1)).filter (fun e => e ∣ n),
      (if e * e = n then e else e + n / e) := by
  have h2 : ∑ e ∈ n.divisors, (if s < n / e then n / e else 0)
      = ∑ d ∈ n.divisors, (if s < d then d else 0) :=
    Nat.sum_div_divisors n (fun d => if s < d then d else 0)
  have key : ∑ d ∈ n.divisors, d
      = ∑ e ∈ n.divisors, ((if e ≤ s then e else 0) + (if s < n / e then n / e else 0)) := by
    rw [Finset.sum_add_distrib, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs <;> omega
  rw [key]
  calc ∑ e ∈ n.divisors, ((if e ≤ s then e else 0) + (if s < n / e then n / e else 0))
      ≤ ∑ e ∈ n.divisors, (if e ≤ s then (if e * e = n then e else e + n / e) else 0) := by
        refine Finset.sum_le_sum fun e he => ?_
        have hdvd : e ∣ n := Nat.dvd_of_mem_divisors he
        have hmul : e * (n / e) = n := Nat.mul_div_cancel' hdvd
        have hpos : 0 < e := Nat.pos_of_mem_divisors he
        by_cases h1 : e ≤ s
        · by_cases h3 : e * e = n
          · have h4 : n / e = e := Nat.eq_of_mul_eq_mul_left hpos (hmul.trans h3.symm)
            have h5 : ¬ s < n / e := by omega
            simp only [if_pos h1, if_pos h3, if_neg h5, Nat.add_zero, le_refl]
          · simp only [if_pos h1, if_neg h3]
            by_cases h6 : s < n / e
            · simp only [if_pos h6, le_refl]
            · simp only [if_neg h6, Nat.add_zero, Nat.le_add_right]
        · have h5 : ¬ s < n / e := by
            intro h6
            have h7 : (s + 1) * (s + 1) ≤ e * (n / e) := Nat.mul_le_mul (by omega) (by omega)
            omega
          simp only [if_neg h1, if_neg h5, Nat.add_zero, le_refl]
    _ = ∑ e ∈ n.divisors.filter (fun e => e ≤ s), (if e * e = n then e else e + n / e) := by
        rw [Finset.sum_filter]
    _ ≤ ∑ e ∈ (Finset.Ico 1 (s + 1)).filter (fun e => e ∣ n),
          (if e * e = n then e else e + n / e) := by
        refine Finset.sum_le_sum_of_subset fun e he => ?_
        rw [Finset.mem_filter] at he
        rw [Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨Nat.pos_of_mem_divisors he.1, by omega⟩, Nat.dvd_of_mem_divisors he.1⟩

private lemma sigma_le_spair (n s : ℕ) (hs : n < (s + 1) * (s + 1)) : σ 1 n ≤ spair n s := by
  rw [ArithmeticFunction.sigma_one_apply, spair_eq]
  exact sigma_le_aux n s hs

private def F (q : ℚ) : ℚ :=
  q + (∑ i ∈ Finset.range 24, q ^ i / (i.factorial : ℚ)) *
      (2 * ∑ i ∈ Finset.range 12, ((q - 1) / (q + 1)) ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℚ))

private def hl : ℕ → ℕ
  | 0 => 0
  | n + 1 => hl n + 2 ^ 48 / (n + 1)

private lemma hl_le (n : ℕ) : ((hl n : ℕ) : ℚ) ≤ 2 ^ 48 * harmonic n := by
  induction n with
  | zero => simp [hl]
  | succ n ih =>
    have h : ((2 ^ 48 / (n + 1) : ℕ) : ℚ) ≤ ((2 ^ 48 : ℕ) : ℚ) / ((n + 1 : ℕ) : ℚ) :=
      Nat.cast_div_le
    rw [div_eq_mul_inv] at h
    rw [hl, harmonic_succ, Nat.cast_add, mul_add]
    push_cast at h ⊢
    linarith

private def good (n acc s : ℕ) : Bool :=
  decide (256 ≤ acc / 2 ^ 40) && decide (n < (s + 1) * (s + 1)) &&
    decide (((spair n s : ℕ) : ℚ) < F (((acc / 2 ^ 40 : ℕ) : ℚ) / 256))

private def run : ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, _, acc, s => some (acc, s)
  | f + 1, n, acc, s =>
      if good n acc s = true then
        run f (n + 1) (acc + 2 ^ 48 / (n + 1)) (if (s + 1) * (s + 1) ≤ n + 1 then s + 1 else s)
      else none

private lemma run_sound : ∀ f n s a t : ℕ, run f n (hl n) s = some (a, t) →
    a = hl (n + f) ∧ ∀ m, n ≤ m → m < n + f → ∃ t', good m (hl m) t' = true := by
  intro f
  induction f with
  | zero =>
    intro n s a t h
    rw [run] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨h.1.symm, fun m h1 h2 => by omega⟩
  | succ f ih =>
    intro n s a t h
    rw [run] at h
    by_cases hg : good n (hl n) s = true
    · rw [if_pos hg] at h
      have e : hl (n + 1) = hl n + 2 ^ 48 / (n + 1) := rfl
      obtain ⟨h1, h2⟩ := ih (n + 1) _ a t (e ▸ h)
      have e2 : n + 1 + f = n + (f + 1) := by omega
      refine ⟨by rw [h1, e2], fun m hm1 hm2 => ?_⟩
      rcases Nat.eq_or_lt_of_le hm1 with rfl | h3
      · exact ⟨s, hg⟩
      · exact h2 m h3 (by omega)
    · rw [if_neg hg] at h
      exact absurd h (by simp)

private lemma chunk (f n s a t A : ℕ) (hA : A = hl n) (h : run f n A s = some (a, t)) :
    a = hl (n + f) ∧ ∀ m, n ≤ m → m < n + f → ∃ t', good m (hl m) t' = true := by
  subst hA
  exact run_sound f n s a t h

private theorem cert1 : run 840 2 (hl 2) 1 = some (2058592402047273, 29) := by
  decide +kernel

private theorem cert2 : run 840 842 (2058592402047273) 29 = some (2253278047399364, 41) := by
  decide +kernel

private theorem cert3 : run 840 1682 (2253278047399364) 41 = some (2367266879359916, 50) := by
  decide +kernel

private theorem cert4 : run 840 2522 (2367266879359916) 50 = some (2448172433481256, 57) := by
  decide +kernel

private theorem cert5 : run 840 3362 (2448172433481256) 57 = some (2510939900889600, 64) := by
  decide +kernel

private theorem cert6 : run 839 4202 (2510939900889600) 64 = some (2562175121705535, 71) := by
  decide +kernel

private theorem all_good (m : ℕ) (h2 : 2 ≤ m) (h5 : m ≤ 5040) : ∃ t, good m (hl m) t = true := by
  have k1 := chunk _ _ _ _ _ _ rfl cert1
  have k2 := chunk _ _ _ _ _ _ k1.1 cert2
  have k3 := chunk _ _ _ _ _ _ k2.1 cert3
  have k4 := chunk _ _ _ _ _ _ k3.1 cert4
  have k5 := chunk _ _ _ _ _ _ k4.1 cert5
  have k6 := chunk _ _ _ _ _ _ k5.1 cert6
  by_cases c1 : m < 842
  · exact k1.2 m (by omega) (by omega)
  by_cases c2 : m < 1682
  · exact k2.2 m (by omega) (by omega)
  by_cases c3 : m < 2522
  · exact k3.2 m (by omega) (by omega)
  by_cases c4 : m < 3362
  · exact k4.2 m (by omega) (by omega)
  by_cases c5 : m < 4202
  · exact k5.2 m (by omega) (by omega)
  exact k6.2 m (by omega) (by omega)

private lemma logSeriesLower_le_log {q : ℚ} (hq : 1 ≤ q) (N : ℕ) :
    ((2 * ∑ i ∈ Finset.range N, ((q - 1) / (q + 1)) ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℚ) : ℚ) : ℝ) ≤
      Real.log (q : ℝ) := by
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hDen : (0 : ℝ) < (q : ℝ) + 1 := by linarith
  have hz0 : (0 : ℝ) ≤ ((q : ℝ) - 1) / ((q : ℝ) + 1) :=
    div_nonneg (by linarith) hDen.le
  have hz1 : ((q : ℝ) - 1) / ((q : ℝ) + 1) < 1 := by
    apply (div_lt_one hDen).mpr
    linarith
  have hRatio :
      (1 + ((q : ℝ) - 1) / ((q : ℝ) + 1)) /
        (1 - ((q : ℝ) - 1) / ((q : ℝ) + 1)) = (q : ℝ) := by
    field_simp
    ring
  have h := Real.sum_range_le_log_div hz0 hz1 N
  rw [hRatio] at h
  push_cast
  linarith

private lemma lagarias_le_5040 (n : ℕ) (h1 : 1 < n) (h5040 : n ≤ 5040) :
    (σ 1 n : ℝ) < harmonic n + exp (harmonic n) * log (harmonic n) := by
  obtain ⟨s, hg⟩ := all_good n (by omega) h5040
  simp only [good, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨hk, hs⟩, hlt⟩ := hg
  let q : ℚ := ((hl n / 2 ^ 40 : ℕ) : ℚ) / 256
  have hq : 1 ≤ q := by
    dsimp [q]
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast hk
  have hqn : q ≤ harmonic n := by
    dsimp [q]
    have h1' : ((hl n / 2 ^ 40 : ℕ) : ℚ) ≤
        ((hl n : ℕ) : ℚ) / ((2 ^ 40 : ℕ) : ℚ) := Nat.cast_div_le
    have h3' := hl_le n
    rw [le_div_iff₀ (by positivity)] at h1'
    rw [div_le_iff₀ (by norm_num)]
    push_cast at h1'
    linarith
  have hnum : (σ 1 n : ℚ) < F q := by
    have h4' : ((σ 1 n : ℕ) : ℚ) ≤ ((spair n s : ℕ) : ℚ) :=
      Nat.cast_le.mpr (sigma_le_spair n s hs)
    exact lt_of_le_of_lt h4' hlt
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqH : (q : ℝ) ≤ harmonic n := by exact_mod_cast hqn
  let e : ℚ := ∑ i ∈ Finset.range 24, q ^ i / (i.factorial : ℚ)
  let l : ℚ := 2 * ∑ i ∈ Finset.range 12, ((q - 1) / (q + 1)) ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℚ)
  change (σ 1 n : ℚ) < q + e * l at hnum
  have he : (e : ℝ) ≤ exp (harmonic n) := by
    apply le_trans _ (exp_le_exp.mpr hqH)
    dsimp [e]
    push_cast
    exact sum_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ q) 24
  have hl' : (l : ℝ) ≤ log (harmonic n) :=
    (logSeriesLower_le_log hq 12).trans (log_le_log (by linarith) hqH)
  have hl0 : (0 : ℝ) ≤ l := by
    have : 0 ≤ l := by
      dsimp [l]
      have : 0 ≤ (q - 1) / (q + 1) := div_nonneg (by linarith) (by linarith)
      positivity
    exact_mod_cast this
  have hm := mul_le_mul he hl' hl0 (exp_pos _).le
  have hnumR : (σ 1 n : ℝ) < (q : ℝ) + (e : ℝ) * (l : ℝ) := by exact_mod_cast hnum
  linarith

end SmallLagarias

section RobinToLagarias

private lemma robin_le_lagarias {n : ℕ} (hn : 5040 < n) :
    exp eulerMascheroniConstant * n * log (log n) <
      harmonic n + exp (harmonic n) * log (harmonic n) := by
  have hn0 : n ≠ 0 := by omega
  have hγ := eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  rw [eulerMascheroniSeq', if_neg hn0] at hγ
  have hγ0 : 0 < eulerMascheroniConstant := one_half_lt_eulerMascheroniConstant.trans' (by norm_num)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hlog1 : 1 < log n := by
    rw [lt_log_iff_exp_lt hnpos]
    have : exp 1 < 3 := exp_one_lt_d9.trans (by norm_num)
    have : (3 : ℝ) < n := by exact_mod_cast (by omega : 3 < n)
    linarith
  have hll : 0 < log (log n) := log_pos hlog1
  have hH : log n + eulerMascheroniConstant < harmonic n := by linarith
  have hHpos : (0 : ℝ) < harmonic n := by linarith
  have hexp : exp eulerMascheroniConstant * n < exp (harmonic n) := by
    calc exp eulerMascheroniConstant * n = exp (log n + eulerMascheroniConstant) := by
          rw [exp_add, exp_log hnpos, mul_comm]
      _ < exp (harmonic n) := exp_lt_exp.mpr hH
  have hlogH : log (log n) < log (harmonic n) := log_lt_log (by linarith) (by linarith)
  calc exp eulerMascheroniConstant * n * log (log n)
      < exp (harmonic n) * log (harmonic n) :=
        mul_lt_mul hexp hlogH.le hll (exp_pos _).le
    _ < harmonic n + exp (harmonic n) * log (harmonic n) := by linarith

end RobinToLagarias

section PrimeBenchmarkProxy

private lemma robin_prime_reference_atom_sign {u v : ℝ} (hu : 1 < u) (hv : 1 < v) :
    (u ≤ v → 0 ≤ 1 / u - Real.log u / (v * Real.log v)) ∧
      (v ≤ u → 1 / u - Real.log u / (v * Real.log v) ≤ 0) := by
  have huPos : 0 < u := by linarith
  have hvPos : 0 < v := by linarith
  have hLogU := Real.log_pos hu
  have hLogV := Real.log_pos hv
  have hFactor : 0 < u * (v * Real.log v) := by positivity
  have hEq : (1 / u - Real.log u / (v * Real.log v)) *
      (u * (v * Real.log v)) = v * Real.log v - u * Real.log u := by
    field_simp
  constructor
  · intro h
    have hLog := Real.log_le_log huPos h
    have hMul : u * Real.log u ≤ v * Real.log v := by gcongr
    nlinarith
  · intro h
    have hLog := Real.log_le_log hvPos h
    have hMul : v * Real.log v ≤ u * Real.log u := by gcongr
    nlinarith

private lemma robin_absent_prime_cost {H p : ℝ} (hH : 2 ≤ H) (hp : 2 ≤ p) (hpH : p ≤ H / 2) :
    p⁻¹ ^ 2 ≤ 1 / p - Real.log p / (H * Real.log H) := by
  have hHPos : 0 < H := by linarith
  have hpPos : 0 < p := by linarith
  have hpOne : 1 < p := by linarith
  have hHOne : 1 < H := by linarith
  have hLogH := Real.log_pos hHOne
  have hLog : Real.log p ≤ Real.log H := Real.log_le_log hpPos (by linarith)
  have hSmall : Real.log p / (H * Real.log H) ≤ 1 / H := by
    have h := div_le_div_of_nonneg_right hLog (mul_nonneg hHPos.le hLogH.le)
    have hEq : Real.log H / (H * Real.log H) = 1 / H := by field_simp
    exact h.trans_eq hEq
  have hInv : 1 / H ≤ 1 / (2 * p) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hLast : p⁻¹ ^ 2 ≤ 1 / p - 1 / (2 * p) := by
    have hInvP : 0 < p⁻¹ := inv_pos.mpr hpPos
    have hInvLe : p⁻¹ ≤ (1 / 2 : ℝ) := by
      simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp
    have hEq : 1 / p - 1 / (2 * p) = (1 / 2 : ℝ) * p⁻¹ := by ring
    rw [hEq]
    nlinarith
  linarith

private lemma robin_exponent_proxy_plus_cost_le_benchmark
    {H p : ℝ} (hH : 2 ≤ H) (hp : 2 ≤ p) (a : ℕ) :
    (if a = 0 then 0 else 1 / p - (a : ℝ) * log p / (H * log H) - p⁻¹ ^ (a + 1)) +
        (if p ≤ H / 2 then min (Real.log p / (H * Real.log H)) (p⁻¹ ^ 2) else 0) ≤
      (if p ≤ H then 1 / p - Real.log p / (H * Real.log H) else 0) := by
  have hpOne : 1 < p := by linarith
  have hHOne : 1 < H := by linarith
  have hLogP := Real.log_pos hpOne
  have hLogH := Real.log_pos hHOne
  have hCost : 0 ≤ Real.log p / (H * Real.log H) := by positivity
  have hPow : 0 ≤ p⁻¹ ^ (a + 1) := by positivity
  have hSigns := robin_prime_reference_atom_sign hpOne hHOne
  by_cases ha : a = 0
  · subst a
    rw [if_pos rfl, zero_add]
    by_cases hpHalf : p ≤ H / 2
    · have hpFull : p ≤ H := by linarith
      rw [if_pos hpHalf, if_pos hpFull]
      exact (min_le_right _ _).trans (robin_absent_prime_cost hH hp hpHalf)
    · rw [if_neg hpHalf]
      split_ifs with hpFull
      · exact hSigns.1 hpFull
      · exact le_rfl
  · have haOne : 1 ≤ a := by omega
    have haReal : (1 : ℝ) ≤ a := by exact_mod_cast haOne
    rw [if_neg ha]
    have hMul : (a : ℝ) * Real.log p / (H * Real.log H) =
        (a : ℝ) * (Real.log p / (H * Real.log H)) := by ring
    rw [hMul]
    by_cases hpHalf : p ≤ H / 2
    · have hpFull : p ≤ H := by linarith
      rw [if_pos hpHalf, if_pos hpFull]
      by_cases haEq : a = 1
      · subst a
        norm_num
        linarith [min_le_right (Real.log p / (H * Real.log H)) (p ^ 2)⁻¹]
      · have haTwo : (2 : ℝ) ≤ a := by exact_mod_cast (show 2 ≤ a by omega)
        have hMin := min_le_left (Real.log p / (H * Real.log H)) (p⁻¹ ^ 2)
        nlinarith
    · rw [if_neg hpHalf, add_zero]
      by_cases hpFull : p ≤ H
      · rw [if_pos hpFull]
        nlinarith
      · rw [if_neg hpFull]
        have hNeg := hSigns.2 (le_of_lt (lt_of_not_ge hpFull))
        nlinarith

private lemma robin_complete_exponent_proxy_bound
    {H : ℝ} (hH : 2 ≤ H) (a : ℕ → ℕ) (S : Finset ℕ)
    (hPrime : ∀ p ∈ S, Nat.Prime p)
    (hContains : ∀ p ∈ Nat.primesLE ⌊H⌋₊, p ∈ S) :
    (∑ p ∈ S, if a p = 0 then 0 else 1 / (p : ℝ) - (a p : ℝ) * log p / (H * log H) - (p : ℝ)⁻¹ ^ (a p + 1)) +
        (∑ p ∈ Nat.primesLE ⌊H / 2⌋₊, min (Real.log p / (H * Real.log H)) ((p : ℝ)⁻¹ ^ 2)) ≤
      ∑ p ∈ Nat.primesLE ⌊H⌋₊, (1 / (p : ℝ) - Real.log p / (H * Real.log H)) := by
  classical
  have hHNonneg : 0 ≤ H := by linarith
  have hHalfNonneg : 0 ≤ H / 2 := by linarith
  have hSubset : Nat.primesLE ⌊H⌋₊ ⊆ S := hContains
  have hHalfSubset : Nat.primesLE ⌊H / 2⌋₊ ⊆ S :=
    (Nat.primesLE_mono (Nat.floor_mono (by linarith : H / 2 ≤ H))).trans hSubset
  have hSum := Finset.sum_le_sum (s := S) (fun p hp =>
    robin_exponent_proxy_plus_cost_le_benchmark (p := (p : ℝ)) hH
      (by exact_mod_cast (hPrime p hp).two_le) (a p))
  rw [Finset.sum_add_distrib] at hSum
  have hFilter (y : ℝ) (hy : 0 ≤ y)
      (hSub : Nat.primesLE ⌊y⌋₊ ⊆ S) :
      S.filter (fun p : ℕ => (p : ℝ) ≤ y) = Nat.primesLE ⌊y⌋₊ := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primesLE]
    constructor
    · intro hp
      exact ⟨Nat.le_floor hp.2, hPrime p hp.1⟩
    · intro hp
      exact ⟨hSub (Nat.mem_primesLE.mpr hp), (Nat.le_floor_iff hy).mp hp.1⟩
  rw [← Finset.sum_filter, ← Finset.sum_filter,
    hFilter (H / 2) hHalfNonneg hHalfSubset, hFilter H hHNonneg hSubset] at hSum
  exact hSum

private lemma one_sub_prime_zpow_neg_pos
    {p : ℕ} (hp : 1 < (p : ℝ)) {j : ℕ} (hj : 0 < j) :
    0 < 1 - (p : ℝ) ^ (-(j : ℤ)) := by
  have hp_nonneg : 0 ≤ (p : ℝ) := le_of_lt (lt_trans zero_lt_one hp)
  have hpow_gt_one : 1 < (p : ℝ) ^ j := (one_lt_pow_iff_of_nonneg hp_nonneg hj.ne').mpr hp
  have hinv_lt_one : ((p : ℝ) ^ j)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hpow_gt_one
  rw [zpow_neg, zpow_natCast]
  exact sub_pos.mpr hinv_lt_one

private lemma primeTowerTopCorrection_zero_sub_eq_log_geom_div_pow
    {p k : ℕ} (hp : 1 < (p : ℝ)) :
    (-Real.log (1 - (p : ℝ) ^ (-(0 + 1 : ℤ)))) - (-Real.log (1 - (p : ℝ) ^ (-(k + 1 : ℤ)))) =
      Real.log (((Finset.range (k + 1)).sum (fun i => (p : ℝ) ^ i)) / ((p : ℝ) ^ k)) := by
  have hA : 0 < 1 - (p : ℝ) ^ (-(k + 1 : ℤ)) := by
    simpa using one_sub_prime_zpow_neg_pos (p := p) hp (j := k + 1) (Nat.succ_pos k)
  have hB : 0 < 1 - (p : ℝ) ^ (-(1 : ℤ)) := by
    simpa using one_sub_prime_zpow_neg_pos (p := p) hp (j := 1) (by norm_num : 0 < 1)
  have hlog :
      (-Real.log (1 - (p : ℝ) ^ (-(0 + 1 : ℤ)))) - (-Real.log (1 - (p : ℝ) ^ (-(k + 1 : ℤ)))) =
        Real.log (((1 - (p : ℝ) ^ (-(k + 1 : ℤ))) / (1 - (p : ℝ) ^ (-(1 : ℤ))))) := by
    rw [Real.log_div (ne_of_gt hA) (ne_of_gt hB)]
    ring
  rw [hlog]
  apply congrArg Real.log
  have hp_pos : 0 < (p : ℝ) := lt_trans zero_lt_one hp
  have hp0 : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
  have hp1 : (p : ℝ) ≠ 1 := ne_of_gt hp
  have hz : (p : ℝ) ^ ((k : ℤ) + 1) = (p : ℝ) ^ (k + 1) := by
    simpa using zpow_natCast (p : ℝ) (k + 1)
  rw [geom_sum_eq hp1, zpow_neg, zpow_neg, hz]
  norm_num
  field_simp [hp0, hp1]
  ring

private lemma factorization_primeTowerTopCorrection_sum_eq_log_abundancy
    {n : ℕ} (hn : n ≠ 0) :
    n.factorization.sum
        (fun p k =>
          (-Real.log (1 - (p : ℝ) ^ (-(0 + 1 : ℤ)))) - (-Real.log (1 - (p : ℝ) ^ (-(k + 1 : ℤ))))) =
      Real.log ((σ 1 n : ℝ) / n) := by
  classical
  let localGain : ℕ → ℝ := fun p =>
    ((Finset.range (n.factorization p + 1)).sum (fun i => (p : ℝ) ^ i)) / ((p : ℝ) ^ n.factorization p)
  have hsum :
      n.factorization.sum
          (fun p k =>
            (-Real.log (1 - (p : ℝ) ^ (-(0 + 1 : ℤ)))) - (-Real.log (1 - (p : ℝ) ^ (-(k + 1 : ℤ))))) =
        ∑ p ∈ n.factorization.support, Real.log (localGain p) := by
    rw [Finsupp.sum]
    apply Finset.sum_congr rfl
    intro p hp
    have hpPrime : Nat.Prime p :=
      Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hp)
    have hpReal : 1 < (p : ℝ) := by exact_mod_cast hpPrime.one_lt
    exact primeTowerTopCorrection_zero_sub_eq_log_geom_div_pow (p := p) (k := n.factorization p) hpReal
  have hlocal_ne : ∀ p ∈ n.factorization.support, localGain p ≠ 0 := by
    intro p hp
    have hpPrime : Nat.Prime p :=
      Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hp)
    have hp_pos : 0 < (p : ℝ) := by exact_mod_cast hpPrime.pos
    have hden : (p : ℝ) ^ n.factorization p ≠ 0 := pow_ne_zero _ (ne_of_gt hp_pos)
    have hnum_pos : 0 < (Finset.range (n.factorization p + 1)).sum (fun i => (p : ℝ) ^ i) := by
      refine Finset.sum_pos (fun i _ => pow_pos hp_pos i) ?_
      exact ⟨0, by simp⟩
    dsimp [localGain]
    exact div_ne_zero (ne_of_gt hnum_pos) hden
  have hprod_log :
      (∑ p ∈ n.factorization.support, Real.log (localGain p)) =
        Real.log (∏ p ∈ n.factorization.support, localGain p) :=
    (Real.log_prod hlocal_ne).symm
  rw [hsum, hprod_log]
  apply congrArg Real.log
  have hsigma :
      (σ 1 n : ℝ) =
        ∏ p ∈ n.factorization.support,
          (Finset.range (n.factorization p + 1)).sum (fun i => (p : ℝ) ^ i) := by
    have h :=
      ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) (n := n) hn
    rw [h]
    simp [Nat.support_factorization]
  have hnprod :
      (n : ℝ) = ∏ p ∈ n.factorization.support, (p : ℝ) ^ n.factorization p := by
    have hNat : (∏ p ∈ n.factorization.support, p ^ n.factorization p) = n := by
      simpa [Finsupp.prod] using Nat.prod_factorization_pow_eq_self hn
    exact_mod_cast hNat.symm
  rw [hsigma, hnprod]
  dsimp [localGain]
  rw [Finset.prod_div_distrib]

private lemma robin_prime_factor_gain_le {p : ℕ} (hp : Nat.Prime p) (a : ℕ) :
    (-Real.log (1 - (p : ℝ) ^ (-(0 + 1 : ℤ)))) - (-Real.log (1 - (p : ℝ) ^ (-(a + 1 : ℤ)))) ≤
      1 / (p : ℝ) - (p : ℝ)⁻¹ ^ (a + 1) - (log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)) := by
  have hpOne : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hPow : (p : ℝ) ^ (-(a + 1 : ℤ)) = (p : ℝ)⁻¹ ^ (a + 1) := by
    rw [zpow_neg, show (a : ℤ) + 1 = ((a + 1 : ℕ) : ℤ) by omega, zpow_natCast, ← inv_pow]
  have hNext : 0 < 1 - (p : ℝ)⁻¹ ^ (a + 1) := by
    rw [← hPow]
    exact one_sub_prime_zpow_neg_pos hpOne (by omega : 0 < a + 1)
  have hLog := Real.log_le_sub_one_of_pos hNext
  have hTop : (-Real.log (1 - (p : ℝ) ^ (-(a + 1 : ℤ)))) = -Real.log (1 - (p : ℝ)⁻¹ ^ (a + 1)) := by
    rw [hPow]
  have hZero : (-Real.log (1 - (p : ℝ) ^ (-(0 + 1 : ℤ)))) = -Real.log (1 - 1 / (p : ℝ)) := by
    norm_num [one_div]
  rw [hZero, hTop]
  linarith

private lemma robin_log_abundancy_le_actual_proxy {n : ℕ} (hn : n ≠ 0) (H : ℝ) :
    Real.log ((σ 1 n : ℝ) / n) ≤
      (∑ p ∈ n.factorization.support, -(log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ))) +
      (∑ p ∈ n.factorization.support,
        if n.factorization p = 0 then 0
        else 1 / (p : ℝ) - (n.factorization p : ℝ) * log p / (H * log H) - (p : ℝ)⁻¹ ^ (n.factorization p + 1)) +
      Real.log (n : ℝ) / (H * Real.log H) := by
  classical
  have hPrime (p : ℕ) (hp : p ∈ n.factorization.support) : Nat.Prime p :=
    Nat.prime_of_mem_primeFactors (by simpa only [Nat.support_factorization] using hp)
  have hGain := Finset.sum_le_sum (s := n.factorization.support)
    (fun p hp => robin_prime_factor_gain_le (hPrime p hp) (n.factorization p))
  have hGainEq := factorization_primeTowerTopCorrection_sum_eq_log_abundancy hn
  rw [Finsupp.sum] at hGainEq
  rw [hGainEq, Finset.sum_sub_distrib] at hGain
  rw [Finset.sum_neg_distrib]
  have hHeight : (∑ p ∈ n.factorization.support,
      (n.factorization p : ℝ) * Real.log p / (H * Real.log H)) =
        Real.log (n : ℝ) / (H * Real.log H) := by
    rw [← Finset.sum_div, Real.log_nat_eq_sum_factorization, Finsupp.sum]
  have hProxy : (∑ p ∈ n.factorization.support,
      if n.factorization p = 0 then 0
      else 1 / (p : ℝ) - (n.factorization p : ℝ) * log p / (H * log H) - (p : ℝ)⁻¹ ^ (n.factorization p + 1)) =
      (∑ p ∈ n.factorization.support, (1 / (p : ℝ) - (p : ℝ)⁻¹ ^ (n.factorization p + 1))) -
        Real.log (n : ℝ) / (H * Real.log H) := by
    rw [← hHeight, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    have hNe : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
    rw [if_neg hNe]
    ring
  linarith

private lemma robin_large_from_benchmark
    (upper : H3) (lower : H4) (hRH : RiemannHypothesis)
    {n : ℕ} (hn : 5040 < n) (hbig : 74500 ≤ log (n : ℝ)) :
    (σ 1 n : ℝ) < exp eulerMascheroniConstant * n * log (log n) := by
  let H := log (n : ℝ)
  have hH : 74500 ≤ H := hbig
  have hh : 2 ≤ H := by linarith
  let S := n.factorization.support ∪ Nat.primesLE ⌊H⌋₊
  have primes (p : ℕ) (hp : p ∈ n.factorization.support) : p.Prime :=
    Nat.prime_of_mem_primeFactors (by simpa only [Nat.support_factorization] using hp)
  have sp (p : ℕ) (hp : p ∈ S) : p.Prime := by
    rcases Finset.mem_union.mp hp with h | h
    · exact primes p h
    · exact Nat.prime_of_mem_primesLE h
  have inc : n.factorization.support ⊆ S := Finset.subset_union_left
  have hproxy := robin_complete_exponent_proxy_bound hh n.factorization S sp
    (fun _ => Finset.mem_union_right _)
  have heq :
      (∑ p ∈ n.factorization.support,
        if n.factorization p = 0 then 0
        else 1 / (p : ℝ) - (n.factorization p : ℝ) * log p / (H * log H) - (p : ℝ)⁻¹ ^ (n.factorization p + 1)) =
      ∑ p ∈ S,
        if n.factorization p = 0 then 0
        else 1 / (p : ℝ) - (n.factorization p : ℝ) * log p / (H * log H) - (p : ℝ)⁻¹ ^ (n.factorization p + 1) := by
    apply Finset.sum_subset inc
    intro p _ hp
    rw [Finsupp.notMem_support_iff.mp hp, if_pos rfl]
  rw [← heq] at hproxy
  have ha := robin_log_abundancy_le_actual_proxy (n := n) (by omega) H
  have hm := upper hRH H hH _ primes
  have hc := lower hRH H hH
  have hlog_lt : log ((σ 1 n : ℝ) / n) < eulerMascheroniConstant + log (log H) := by
    change _ ≤ _ + _ + H / (H * log H) at ha
    linarith only [ha, hproxy, hm, hc]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hσpos : (0 : ℝ) < σ 1 n := by
    have : 0 < σ 1 n := by rw [ArithmeticFunction.sigma_pos_iff]; omega
    exact_mod_cast this
  have hlog1 : 1 < log (n : ℝ) := by linarith
  have hlt := exp_lt_exp.mpr hlog_lt
  rw [exp_log (div_pos hσpos hn0), exp_add, exp_log (log_pos hlog1)] at hlt
  rw [div_lt_iff₀ hn0] at hlt
  simpa only [mul_assoc, mul_comm (log (log n)) (n : ℝ)] using hlt

end PrimeBenchmarkProxy

theorem main : H1 → H2 → H3 → H4 → OMA.R_RiemannHypothesis_lagarias_criterion_R1.H1 := by
  intro hsmall hmid hupper hlower hRH n hn
  by_cases h5040 : n ≤ 5040
  · exact lagarias_le_5040 n hn h5040
  push Not at h5040
  have hrob : (σ 1 n : ℝ) < exp eulerMascheroniConstant * n * log (log n) := by
    by_cases h131 : n < 131072
    · exact hsmall n h5040 h131
    push Not at h131
    by_cases h74500 : log (n : ℝ) < 74500
    · exact hmid n h131 h74500
    push Not at h74500
    exact robin_large_from_benchmark hupper hlower hRH h5040 h74500
  exact hrob.trans (robin_le_lagarias h5040)

end OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R3
