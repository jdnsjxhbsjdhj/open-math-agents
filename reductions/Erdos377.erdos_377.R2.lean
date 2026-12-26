import FormalConjectures.ErdosProblems.«377»

/-!
# A separated two-frequency criterion for Erdős 377

The cutoff in H1 is motivated by the logarithmic-cutoff draft
https://github.com/caolvchong218/open-math-agents/blob/d0a1cc2b3a35b1fba41cce59f969b76d957dda84/research/erdos377/Deviation.tex
which is not used as a theorem. H2 is a sufficient signed correlation
estimate over *all* the small primes. It asks for cancellation only in
the aggregate, and allows discarding all short differences of exponents.
Neither hypothesis is asserted here.

If p misses the central coefficient, all the phases 2π n / p^i lie
in the closed upper half-circle modulo 2π. The trigonometric polynomial
2 sin x + cos (2x) is at least one there. Thus the squared lengths of
the first two Fourier sums together detect the missing prime. Expanding
these squares gives H2 after we bound the omitted band unconditionally.
-/

-- Credit: @Ethant35

namespace OMA.R_Erdos377_erdos_377_R2
open Finset Real

/-- Only primes beyond the binary logarithm. -/
def H1 : Prop := ∃ A : ℝ, ∀ n : ℕ,
  (∑ p ∈ (Icc 1 n).filter Nat.Prime with Nat.log 2 n < p,
    if p ∣ n.centralBinom then 0 else (1 : ℝ) / p) ≤ A

/-- One-sided long-range cosine sums at frequencies one and two.
No binomial coefficients or digit restrictions enter this estimate. -/
def H2 : Prop := ∃ B : ℝ, ∀ n : ℕ, ∀ m : ℝ, m = 1 ∨ m = 2 →
  (∑ p ∈ (Icc 1 n).filter Nat.Prime with p ≤ Nat.log 2 n,
    let L := Nat.log p n
    let t := fun i : ℕ => 2 * π * (n : ℝ) / (p : ℝ) ^ i
    (∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L with L / p < Nat.dist i j,
      cos (m * t i - m * t j)) / (p * (L : ℝ) ^ 2)) ≤ B

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5671e9dd58a96a1b40500b760f969281298e08c2/reductions/Erdos377.erdos_377.R1.H2.R2.lean#L42-L52 (via LTS Wiki)
theorem no_carry {n p : ℕ} (hp : Nat.Prime p) (h : ¬ p ∣ n.centralBinom)
    (i : ℕ) (hi : 0 < i) : 2 * (n % p ^ i) < p ^ i := by
  by_contra! hle
  apply h
  apply Nat.dvd_of_factorization_pos
  apply Nat.ne_of_gt
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp (show Nat.log p (n+n) < Nat.log p (n+n) + i + 1 by omega)]
  apply Finset.card_pos.mpr
  refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hi, by omega⟩, ?_⟩⟩
  simpa only [two_mul] using hle

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5671e9dd58a96a1b40500b760f969281298e08c2/proofs/Erdos696.erdos_696.R2.H1.lean#L274-L288 (via LTS Wiki)
lemma one_div_sq_le_telescope {a : ℕ} (ha : 2 ≤ a) :
    1 / (a : ℝ) ^ 2 ≤ 1 / ((a - 1 : ℕ) : ℝ) - 1 / (a : ℝ) := by
  have ha1 : 1 ≤ a := by omega
  have ham1 : 1 ≤ a - 1 := by omega
  have haR : (0 : ℝ) < a := by exact_mod_cast ha1
  have hamR : (0 : ℝ) < (a - 1 : ℕ) := by exact_mod_cast ham1
  have hcast : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by rw [Nat.cast_sub ha1]; norm_num
  have hdiff : 1 / ((a - 1 : ℕ) : ℝ) - 1 / (a : ℝ) = 1 / ((a : ℝ) * ((a - 1 : ℕ) : ℝ)) := by
    field_simp
    rw [hcast]
    ring
  rw [hdiff]
  apply one_div_le_one_div_of_le (mul_pos haR hamR)
  rw [sq, hcast]
  nlinarith

lemma sin_phase_nonneg {n p i : ℕ} (hp : p.Prime) (h : ¬ p ∣ n.centralBinom)
    (hi : 0 < i) : 0 ≤ sin (2 * π * (n : ℝ) / (p : ℝ) ^ i) := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hpow := pow_pos hp0 i
  have hr : 2 * (↑(n % p ^ i) : ℝ) < (p : ℝ) ^ i := by
    exact_mod_cast no_carry hp h i hi
  have hd : (p : ℝ) ^ i * ↑(n / p ^ i) + ↑(n % p ^ i) = (n : ℝ) := by
    exact_mod_cast Nat.div_add_mod n (p ^ i)
  have hphase : 2 * π * (n : ℝ) / (p : ℝ) ^ i =
      2 * π * (↑(n % p ^ i) : ℝ) / (p : ℝ) ^ i + ↑(n / p ^ i) * (2 * π) := by
    field_simp
    linarith only [hd]
  rw [hphase, Real.sin_add_nat_mul_two_pi]
  refine sin_nonneg_of_nonneg_of_le_pi (by positivity) ((div_le_iff₀ hpow).2 ?_)
  nlinarith only [mul_le_mul_of_nonneg_left hr.le pi_pos.le]

lemma correlation_identity (S : Finset ℕ) (t : ℕ → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S, cos (t i - t j)) =
      (∑ i ∈ S, cos (t i)) ^ 2 + (∑ i ∈ S, sin (t i)) ^ 2 := by
  simp only [cos_sub, sum_add_distrib, sq, sum_mul_sum]

lemma detect (S : Finset ℕ) (t : ℕ → ℝ) (h : ∀ i ∈ S, 0 ≤ sin (t i)) :
    (S.card : ℝ) ^ 2 ≤ 5 *
      ((∑ i ∈ S, ∑ j ∈ S, cos (t i - t j)) +
        (∑ i ∈ S, ∑ j ∈ S, cos (2 * t i - 2 * t j))) := by
  have ht : (S.card : ℝ) ≤ 2 * (∑ i ∈ S, sin (t i)) + ∑ i ∈ S, cos (2 * t i) := by
    calc
      _ = ∑ _i ∈ S, (1 : ℝ) := by simp
      _ ≤ ∑ i ∈ S, (2 * sin (t i) + cos (2 * t i)) := by
        refine sum_le_sum fun i hi => ?_
        rw [Real.cos_two_mul']
        nlinarith [sin_sq_add_cos_sq (t i), mul_nonneg (h i hi) (sub_nonneg.mpr (sin_le_one (t i)))]
      _ = _ := by rw [sum_add_distrib, mul_sum]
  rw [correlation_identity S t, correlation_identity S (fun i => 2 * t i)]
  have hsq := pow_le_pow_left₀ (by positivity) ht 2
  nlinarith only [hsq, sq_nonneg ((∑ i ∈ S, sin (t i)) - 2 * ∑ i ∈ S, cos (2 * t i)),
    sq_nonneg (∑ i ∈ S, cos (t i)), sq_nonneg (∑ i ∈ S, sin (2 * t i))]

lemma remove_band (L k : ℕ) (t : ℕ → ℝ) :
    (∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L, cos (t i - t j)) ≤
      (∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L with k < Nat.dist i j, cos (t i - t j)) +
        L * (2 * (k : ℝ) + 1) := by
  have hc : (Icc 1 L).card = L := by simp [Nat.card_Icc]
  have hconst : (L : ℝ) * (2 * (k : ℝ) + 1) =
      ∑ _i ∈ Icc 1 L, (2 * (k : ℝ) + 1) := by simp only [sum_const, hc, nsmul_eq_mul]
  rw [hconst, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_filter_add_sum_filter_not (Icc 1 L) (fun j => k < Nat.dist i j)
    (fun j => cos (t i - t j))]
  refine add_le_add_right ?_ _
  let T := (Icc 1 L).filter fun j => ¬k < Nat.dist i j
  have hT : T ⊆ Icc (i - k) (i + k) := by
    intro j hj
    have hd := (mem_filter.mp hj).2
    unfold Nat.dist at hd
    rw [mem_Icc]
    omega
  have hsize : T.card ≤ 2 * k + 1 := by
    have hh := card_le_card hT
    rw [Nat.card_Icc] at hh
    omega
  calc
    _ ≤ ∑ _j ∈ T, (1 : ℝ) := sum_le_sum fun _ _ => Real.cos_le_one _
    _ = (T.card : ℝ) := by simp
    _ ≤ _ := by exact_mod_cast hsize

lemma log_comparison {p n : ℕ} (hp : p.Prime) (hpn : p ≤ n) :
    Nat.log 2 n ≤ 2 * p * Nat.log p n := by
  have hL := Nat.log_pos hp.one_lt hpn
  have hn := lt_of_lt_of_le hp.pos hpn
  have h : n < 2 ^ (p * (Nat.log p n + 1)) := by
    rw [pow_mul]
    exact lt_of_lt_of_le (Nat.lt_pow_succ_log_self hp.one_lt n)
      (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
  have hh := Nat.log_lt_of_lt_pow hn.ne' h
  have h2 := Nat.mul_le_mul_left p (show Nat.log p n + 1 ≤ 2 * Nat.log p n by omega)
  nlinarith only [hh, h2]

lemma diagonal_budget {p L N : ℕ} (hp : 0 < p) (hL : 0 < L)
    (hN : 0 < N) (hNL : N ≤ 2 * p * L) :
    (L : ℝ) * (2 * (↑(L / p) : ℝ) + 1) / (p * (L : ℝ) ^ 2) ≤
      2 * (1 / (p : ℝ) ^ 2) + 2 / N := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hdiv : (p : ℝ) * (↑(L / p) : ℝ) ≤ L := by exact_mod_cast Nat.mul_div_le L p
  have hNL' : (N : ℝ) ≤ 2 * (p : ℝ) * L := by exact_mod_cast hNL
  calc
    _ = 2 * (↑(L / p) : ℝ) / (p * (L : ℝ)) + 1 / (p * (L : ℝ)) := by
       field_simp
    _ ≤ _ := by
       apply add_le_add
       · field_simp
         linarith
       · field_simp
         linarith

lemma total_budget {N : ℕ} (S : Finset ℕ) (hS : S ⊆ Icc 2 N) :
    (∑ p ∈ S, (2 * (1 / (p : ℝ) ^ 2) + 2 / (N : ℝ))) ≤ 4 := by
  by_cases hN : 2 ≤ N
  · have hsq : (∑ p ∈ S, 1 / (p : ℝ) ^ 2) ≤ 1 := by
      calc
        _ ≤ ∑ p ∈ Icc 2 N, 1 / (p : ℝ) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hS (by intros; positivity)
        _ ≤ ∑ p ∈ Icc 2 N, (1 / (↑(p - 1) : ℝ) - 1 / p) :=
          sum_le_sum fun _ hp => one_div_sq_le_telescope (mem_Icc.mp hp).1
        _ = 1 - 1 / (N : ℝ) := by
          have htel := sum_Icc_sub hN (fun p => -(1 / (↑(p - 1) : ℝ)))
          simp only [Nat.add_sub_cancel, neg_sub_neg] at htel
          simpa using htel
        _ ≤ 1 := sub_le_self _ (by positivity)
    have hc : S.card ≤ N := by
      have h := card_le_card hS
      rw [Nat.card_Icc] at h
      omega
    have hc' : (S.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hc
    have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    have h2 : (S.card : ℝ) * (2 / (N : ℝ)) ≤ 2 := by
      rw [← mul_div_assoc, div_le_iff₀ hn]
      linarith
    linarith
  · have he : S = ∅ := by
      apply eq_empty_of_forall_notMem
      intro p hp
      have h := mem_Icc.mp (hS hp)
      omega
    simp [he]

lemma prime_estimate {n p : ℕ} (hp : p.Prime) (hpn : p ≤ n)
    (hpN : p ≤ Nat.log 2 n) :
    let L := Nat.log p n
    let t := fun i : ℕ => 2 * π * (n : ℝ) / (p : ℝ) ^ i
    let F := fun m : ℝ =>
      (∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L with L / p < Nat.dist i j,
        cos (m * t i - m * t j)) / (p * (L : ℝ) ^ 2)
    (if p ∣ n.centralBinom then 0 else (1 : ℝ) / p) ≤
      5 * (F 1 + F 2 + 2 * (2 * (1 / (p : ℝ) ^ 2) + 2 / (Nat.log 2 n : ℝ))) := by
  intro L t F
  let S := Icc 1 L
  let G := fun m : ℝ => ∑ i ∈ S, ∑ j ∈ S, cos (m * t i - m * t j)
  let D := (p : ℝ) * (L : ℝ) ^ 2
  have hL : 0 < L := Nat.log_pos hp.one_lt hpn
  have hp0 := hp.pos
  have hD : 0 < D := by unfold D; positivity
  have hB : ∀ m : ℝ, G m / D ≤
      F m + (2 * (1 / (p : ℝ) ^ 2) + 2 / (Nat.log 2 n : ℝ)) := by
    intro m
    have h := div_le_div_of_nonneg_right
      (remove_band L (L / p) (fun i => m * t i)) hD.le
    rw [add_div] at h
    exact h.trans (add_le_add_right
      (diagonal_budget hp.pos hL (hp.pos.trans_le hpN) (log_comparison hp hpn)) _)
  have hdet : (if p ∣ n.centralBinom then 0 else (1 : ℝ) / p) ≤
      5 * (G 1 / D + G 2 / D) := by
    by_cases h : p ∣ n.centralBinom
    · rw [if_pos h]
      have hG : ∀ m : ℝ, 0 ≤ G m := by
        intro m
        dsimp only [G]
        rw [correlation_identity S (fun i => m * t i)]
        positivity
      exact mul_nonneg (by norm_num)
        (add_nonneg (div_nonneg (hG 1) hD.le) (div_nonneg (hG 2) hD.le))
    · rw [if_neg h]
      have hh : (L : ℝ) ^ 2 ≤ 5 * (G 1 + G 2) := by
        have h1 := detect S t (fun _ hi => sin_phase_nonneg hp h (mem_Icc.mp hi).1)
        have hc : S.card = L := by simp [S, Nat.card_Icc]
        simpa only [G, hc, one_mul] using h1
      rw [← add_div, ← mul_div_assoc, le_div_iff₀ hD]
      have he : 1 / (p : ℝ) * D = (L : ℝ) ^ 2 := by unfold D; field_simp
      rw [he]
      exact hh
  exact hdet.trans (by linarith only [hB 1, hB 2])

theorem main : H1 → H2 → type_of% @Erdos377.erdos_377 := by
  rintro ⟨A, ha⟩ ⟨B, hb⟩
  refine ⟨|A| + 5 * (|B| + |B| + 2 * 4) + 1, by positivity, ?_⟩
  intro n
  let N := Nat.log 2 n
  let P := (Icc 1 n).filter Nat.Prime
  let S := P.filter fun p => p ≤ N
  let f := fun p : ℕ => if p ∣ n.centralBinom then 0 else (1 : ℝ) / p
  let F := fun (m : ℝ) (p : ℕ) =>
    let L := Nat.log p n
    let t := fun i : ℕ => 2 * π * (n : ℝ) / (p : ℝ) ^ i
    (∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L with L / p < Nat.dist i j,
      cos (m * t i - m * t j)) / (p * (L : ℝ) ^ 2)
  have hsub : S ⊆ Icc 2 N := by
    intro p hp
    obtain ⟨hP, hN⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨(mem_filter.mp hP).2.two_le, hN⟩
  have hf : (∑ p ∈ S, f p) ≤ ∑ p ∈ S, 5 * (F 1 p + F 2 p +
      2 * (2 * (1 / (p : ℝ) ^ 2) + 2 / (N : ℝ))) := by
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hP, hN⟩ := mem_filter.mp hp
    obtain ⟨hi, hp'⟩ := mem_filter.mp hP
    exact prime_estimate hp' (mem_Icc.mp hi).2 hN
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum] at hf
  have hsmall : (∑ p ∈ S, f p) ≤ 5 * (B + B + 2 * 4) := by
    have hfirst : (∑ p ∈ S, F 1 p) ≤ B := hb n 1 (.inl rfl)
    have hsecond : (∑ p ∈ S, F 2 p) ≤ B := hb n 2 (.inr rfl)
    linarith only [hf, hfirst, hsecond, total_budget S hsub]
  have hlarge : (∑ p ∈ P with N < p, f p) ≤ A := ha n
  have hsplit := sum_filter_add_sum_filter_not P (fun p => p ≤ N) f
  simp only [not_le] at hsplit
  change (∑ p ∈ P, f p) ≤ _
  rw [← hsplit]
  change (∑ p ∈ S, f p) + (∑ p ∈ P with N < p, f p) ≤ _
  linarith only [hsmall, hlarge, le_abs_self A, le_abs_self B]

end OMA.R_Erdos377_erdos_377_R2
