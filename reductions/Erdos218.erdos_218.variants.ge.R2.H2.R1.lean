import OMAReductions.R_Erdos218_erdos_218_variants_ge_R2

/-!
# From odd moments of prime gap differences to the comparison statistic

For gaps in the prescribed band put x = (a - b)/(K T). Odd polynomials can detect
the order of a and b away from the diagonal. We construct the polynomials explicitly
and bound the cost of the remaining strip by counting integer values of |a - b|.
-/

namespace OMA.R_Erdos218_erdos_218_variants_ge_R2_H2_R1

open Finset Filter Polynomial
open scoped Topology

-- Each fixed odd moment vanishes asymptotically. No comparison of the gaps
-- occurs in the weight, and no uniformity in the degree is required.
def H1 : Prop :=
  ∀ K : ℕ, 1 < K → ∀ j : ℕ, Tendsto (fun N : ℕ =>
    let T := (N + 1).nth Nat.Prime / N + 1
    let x := fun i : ℕ =>
      if T < min (primeGap i) (primeGap (i+1)) ∧
          max (primeGap i) (primeGap (i+1)) ≤ K * T then
        ((primeGap i : ℝ) - primeGap (i+1)) / ((K * T : ℕ) : ℝ)
      else 0
    (∑ i ∈ range N, x i * (x i ^ 2) ^ j) / N) atTop (𝓝 0)

-- An upper-bound sieve question. For fixed d the triples have gaps a, a+d
-- in either order. This estimate needs no cancellation or lower cutoff.
def H2 : Prop :=
  ∀ K : ℕ, 1 < K → ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    let T := (N + 1).nth Nat.Prime / N + 1
    ∀ d : ℕ, (∑ i ∈ range N, if max (primeGap i) (primeGap (i+1)) ≤ K * T ∧
      Nat.dist (primeGap i) (primeGap (i+1)) = d then (1 : ℝ) else 0) / N ≤
        C / ((K * T : ℕ) : ℝ)

-- The lattice spacing in the normalized variable tends to zero.
def H3 : Prop :=
  Tendsto (fun N : ℕ => (((N+1).nth Nat.Prime / N + 1 : ℕ) : ℝ)) atTop atTop

lemma cutoff_grows : H3 := by
  let p := fun N : ℕ => (N+1).nth Nat.Prime
  have hp : Tendsto (fun N => (p N : ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    exact tendsto_atTop_mono (fun n => by
      have h := Nat.add_two_le_nth_prime (n+1)
      dsimp [p]
      omega) tendsto_id
  apply tendsto_atTop.2
  intro b
  let c := Real.log 4 + 1
  have hc : 0 < c := by unfold c; positivity
  filter_upwards [eventually_gt_atTop 0, hp.eventually (eventually_gt_atTop 1),
    hp.eventually (Chebyshev.eventually_primeCounting_le (show (0 : ℝ) < 1 by norm_num)),
    (Real.tendsto_log_atTop.comp hp).eventually (eventually_ge_atTop (b * c))]
      with N hN hpN hpi hlog
  rw [Nat.floor_natCast] at hpi
  have hcount : N ≤ (p N).primeCounting := by
    have h := Nat.monotone_primeCounting' (Nat.le_succ (p N))
    rw [show (p N).primeCounting' = N + 1 from Nat.primeCounting'_nth_eq _] at h
    exact (Nat.le_succ N).trans h
  have hbound := (le_div_iff₀ (Real.log_pos hpN)).mp
    ((show (N : ℝ) ≤ (p N).primeCounting by exact_mod_cast hcount).trans hpi)
  have hceil : p N ≤ N * (p N / N + 1) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm N]
    exact (Nat.lt_div_mul_add hN).le
  have hr : (p N : ℝ) ≤ (N : ℝ) * ((p N / N + 1 : ℕ) : ℝ) := by exact_mod_cast hceil
  change b * c ≤ Real.log (p N) at hlog
  change _ ≤ c * (p N : ℝ) at hbound
  apply le_of_mul_le_mul_left _ (show 0 < (N : ℝ) * c by positivity)
  change _ ≤ _ * ((p N / N + 1 : ℕ) : ℝ)
  nlinarith only [hbound, mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg N),
    mul_le_mul_of_nonneg_left hr hc.le]

-- One iteration replaces z by z + y(1-z²)/2, where z = y P(y²).
-- On [0,1] the error 1-z contracts by a factor at most 1-y/2.
lemma odd_approx (n : ℕ) :
    ∃ P : ℝ[X], ∀ y : ℝ, 0 ≤ y → y ≤ 1 →
      0 ≤ 1 - y * P.eval (y^2) ∧ 1 - y * P.eval (y^2) ≤ (1 - y / 2)^n := by
  induction n with
  | zero => exact ⟨0, by intros; simp⟩
  | succ n ih =>
    obtain ⟨P, hP⟩ := ih
    refine ⟨P + C (1/2) * (1 - X * P^2), ?_⟩
    intro y hy hy'
    let z := y * P.eval (y^2)
    have hz : 0 ≤ 1 - z ∧ 1 - z ≤ (1 - y / 2)^n := hP y hy hy'
    have hz0 : 0 ≤ z := by
      have : (1 - y / 2)^n ≤ 1 := pow_le_one₀ (show 0 ≤ 1 - y / 2 by linarith)
        (show 1 - y / 2 ≤ 1 by linarith)
      linarith
    have hf : 0 ≤ 1 - y * (1 + z) / 2 := by nlinarith [hz.1]
    have he : 1 - y * (P + C (1/2) * (1 - X * P^2)).eval (y^2) =
        (1 - z) * (1 - y * (1 + z) / 2) := by
      simp only [eval_add, eval_mul, eval_C, eval_sub, eval_one, eval_X, eval_pow]
      dsimp [z]
      ring
    rw [he, pow_succ]
    exact ⟨mul_nonneg hz.1 hf, mul_le_mul hz.2 (by nlinarith) hf (by linarith [hz.1, hz.2])⟩

lemma polynomial_limit (x : ℕ → ℕ → ℝ)
    (hm : ∀ j : ℕ, Tendsto (fun N : ℕ =>
      (∑ i ∈ range N, x N i * (x N i ^ 2) ^ j) / N) atTop (𝓝 0))
    (P : ℝ[X]) : Tendsto (fun N : ℕ =>
      (∑ i ∈ range N, x N i * P.eval (x N i ^ 2)) / N) atTop (𝓝 0) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simpa only [eval_add, mul_add, sum_add_distrib, add_div, zero_add] using hP.add hQ
  | monomial j a =>
    have h := (hm j).const_mul a
    simpa only [eval_monomial, mul_div_assoc', mul_sum, mul_zero, mul_left_comm a] using h

-- The approximation is bounded even at zero. Charge all pairs in the
-- narrow strip to the counting estimate, including ties with score +1.
lemma score_error (a b T L n : ℕ) (hL : 0 < L) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (P : ℝ[X]) (hP : ∀ y : ℝ, 0 ≤ y → y ≤ 1 →
      0 ≤ 1 - y * P.eval (y^2) ∧ 1 - y * P.eval (y^2) ≤ (1 - y / 2)^n) :
    let x := if T < min a b ∧ max a b ≤ L then ((a : ℝ) - b) / L else 0
    let w := if T < min a b ∧ max a b ≤ L then (if b ≤ a then (1 : ℝ) else -1) else 0
    |w - x * P.eval (x^2)| ≤ (1 - δ / 2)^n +
      (if max a b ≤ L ∧ Nat.dist a b ≤ ⌊δ * L⌋₊ then 1 else 0) := by
  have hq : 0 ≤ 1 - δ / 2 := by linarith
  have hl : (0 : ℝ) < L := by exact_mod_cast hL
  dsimp only
  by_cases hab : T < min a b ∧ max a b ≤ L
  · rw [if_pos hab, if_pos hab]
    let y : ℝ := (Nat.dist a b : ℝ) / L
    have hy : 0 ≤ y := by unfold y; positivity
    have hy' : y ≤ 1 := by
      apply (div_le_one hl).mpr
      have h := max_le_iff.mp hab.2
      have hd : Nat.dist a b ≤ L := by
        rcases le_total a b with h | h
        · rw [Nat.dist_eq_sub_of_le h]; omega
        · rw [Nat.dist_eq_sub_of_le_right h]; omega
      exact_mod_cast hd
    have hz := hP y hy hy'
    have he : |(if b ≤ a then (1 : ℝ) else -1) -
        (((a : ℝ) - b) / L) * P.eval ((((a : ℝ) - b) / L)^2)| =
        1 - y * P.eval (y^2) := by
      by_cases h : b ≤ a
      · have heq : ((a : ℝ) - b) / L = y := by
          simp [y, Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h]
        rw [if_pos h, heq, abs_of_nonneg hz.1]
      · have heq : ((a : ℝ) - b) / L = -y := by
          have h' := le_of_not_ge h
          unfold y
          rw [Nat.dist_eq_sub_of_le h', Nat.cast_sub h']
          ring
        rw [if_neg h, heq, neg_sq, neg_mul, neg_sub_neg, abs_sub_comm,
          abs_of_nonneg hz.1]
    rw [he]
    by_cases hd : Nat.dist a b ≤ ⌊δ * L⌋₊
    · rw [if_pos ⟨hab.2, hd⟩]
      exact hz.2.trans ((pow_le_one₀ (by linarith) (by linarith)).trans
        (le_add_of_nonneg_left (pow_nonneg hq n)))
    · rw [if_neg (fun h => hd h.2), add_zero]
      have hdy : δ ≤ y := (le_div_iff₀ hl).mpr (le_of_not_ge fun h => hd (Nat.le_floor h))
      exact hz.2.trans (pow_le_pow_left₀ (by linarith) (by linarith) n)
  · rw [if_neg hab, if_neg hab, zero_mul, sub_zero, abs_zero]
    split <;> positivity

lemma strip_count (N L D : ℕ) (B : ℝ)
    (hc : ∀ d : ℕ, (∑ i ∈ range N, if max (primeGap i) (primeGap (i+1)) ≤ L ∧
      Nat.dist (primeGap i) (primeGap (i+1)) = d then (1 : ℝ) else 0) / N ≤ B) :
    (∑ i ∈ range N, if max (primeGap i) (primeGap (i+1)) ≤ L ∧
      Nat.dist (primeGap i) (primeGap (i+1)) ≤ D then (1 : ℝ) else 0) / N ≤
        ((D : ℝ) + 1) * B := by
  have h := sum_le_sum (s := range (D+1)) (fun d _ => hc d)
  rw [← sum_div, sum_comm, sum_const, card_range, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases hu : max (primeGap i) (primeGap (i+1)) ≤ L
  · simp [hu, mem_range]
  · simp [hu]

lemma average_error (N : ℕ) (hN : 0 < N) (w f e : ℕ → ℝ) (r : ℝ)
    (h : ∀ i : ℕ, |w i - f i| ≤ r + e i) :
    |(∑ i ∈ range N, w i) / N - (∑ i ∈ range N, f i) / N| ≤
      r + (∑ i ∈ range N, e i) / N := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  rw [← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos hn]
  have hs := (abs_sum_le_sum_abs (fun i => w i - f i) (range N)).trans
    (sum_le_sum (fun i _ => h i))
  refine (div_le_div_of_nonneg_right hs hn.le).trans_eq ?_
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, add_div,
    mul_div_cancel_left₀ _ hn.ne']

lemma strip_bound (δ c L : ℝ) (hd : 0 < δ) (hc : 0 < c) (hl : 1 / δ ≤ L) :
    ((⌊δ * L⌋₊ : ℝ) + 1) * (c / L) ≤ 2 * (δ * c) := by
  have hL : 0 < L := lt_of_lt_of_le (by positivity) hl
  have h1 : 1 ≤ L * δ := (div_le_iff₀ hd).mp hl
  calc
    _ ≤ (2 * (δ * L)) * (c / L) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith [Nat.floor_le (show 0 ≤ δ * L by positivity)]
    _ = _ := by field_simp

theorem main : H1 → H2 → H3 → OMA.R_Erdos218_erdos_218_variants_ge_R2.H2 := by
  intro hm hc ht K hk
  let T := fun N : ℕ => (N+1).nth Nat.Prime / N + 1
  let L := fun N : ℕ => K * T N
  let x := fun N i : ℕ =>
    if T N < min (primeGap i) (primeGap (i+1)) ∧ max (primeGap i) (primeGap (i+1)) ≤ L N
    then ((primeGap i : ℝ) - primeGap (i+1)) / (L N : ℝ) else 0
  let w := fun N i : ℕ =>
    if T N < min (primeGap i) (primeGap (i+1)) ∧ max (primeGap i) (primeGap (i+1)) ≤ L N
    then (if primeGap (i+1) ≤ primeGap i then (1 : ℝ) else -1) else 0
  change Tendsto (fun N : ℕ => (∑ i ∈ range N, w N i) / N) atTop (𝓝 0)
  obtain ⟨c, hcp, hcount⟩ := hc K hk
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := min 1 (ε / 8 / c)
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ ≤ 1 := min_le_left _ _
  have hdc : δ * c ≤ ε / 8 := (le_div_iff₀ hcp).mp (min_le_right _ _)
  have hq := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ 1 - δ / 2 by linarith) (show 1 - δ / 2 < 1 by linarith)
  obtain ⟨n, hn⟩ := (hq.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity))).exists
  obtain ⟨P, hP⟩ := odd_approx n
  have hf := polynomial_limit x (hm K hk) P
  change Tendsto (fun N => (T N : ℝ)) atTop atTop at ht
  filter_upwards [eventually_gt_atTop 0, hcount, ht.eventually (eventually_ge_atTop (1 / δ)),
    Metric.tendsto_nhds.mp hf (ε / 4) (by positivity)] with N hN hcN htN hfN
  have hL : 0 < L N := Nat.mul_pos (by omega) (Nat.succ_pos _)
  have htL : 1 / δ ≤ (L N : ℝ) := by
    refine htN.trans ?_
    exact_mod_cast (Nat.le_mul_of_pos_left (T N) (show 0 < K by omega))
  let e := fun i : ℕ => if max (primeGap i) (primeGap (i+1)) ≤ L N ∧
      Nat.dist (primeGap i) (primeGap (i+1)) ≤ ⌊δ * L N⌋₊ then (1 : ℝ) else 0
  have he : (∑ i ∈ range N, e i) / N ≤ 2 * (δ * c) :=
    (strip_count N (L N) ⌊δ * L N⌋₊ (c / L N) hcN).trans (strip_bound δ c (L N) hd hcp htL)
  let f := fun i : ℕ => x N i * P.eval (x N i ^ 2)
  have ha := average_error N hN (w N) f e ((1 - δ / 2)^n) (fun i =>
    score_error (primeGap i) (primeGap (i+1)) (T N) (L N) n hL δ hd hd' P hP)
  rw [Real.dist_eq, sub_zero] at hfN ⊢
  change |(∑ i ∈ range N, f i) / N| < ε / 4 at hfN
  change (1 - δ / 2)^n < ε / 4 at hn
  rw [abs_lt] at hfN ⊢
  rw [abs_le] at ha
  constructor <;> linarith only [ha, he, hn, hfN, hdc, hε]

end OMA.R_Erdos218_erdos_218_variants_ge_R2_H2_R1
