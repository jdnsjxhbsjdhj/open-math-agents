import OMAReductions.R_oeis_a243847_R1

/-!
# A joint character sieve for Sun's doubled-index primitive roots

Author: GPT 6.3 Astra
Credit: @TommyMaHaoKun
Problem: https://oeis.org/A243847
Step: https://lefttosolve.com/p/oeis-a243847.R1.H2/
Related work: https://arxiv.org/abs/1508.05182, Lemma 1 and Theorem 3.

H1 combines direct witnesses and sieve certificates in a bounded range.
H2 is the simultaneous character-sieve obstruction to missing a witness.
H3 follows from Dusart's prime-counting inequalities, arXiv:1002.0442 (6.6).
The proof constructs the two sets of core factors for the entire tail.
-/

namespace OMA.R_oeis_a243847_R1_H2_R2

open OMA.S_oeis_a243847 Real Finset

/-- Finite certificates. Repeated primes on different sides are counted separately. -/
def H1 : Prop :=
  ∀ n : ℕ, 1000 < n → primeAt n < 2^42 →
    0 < countCommonPrimitiveRoots n ∨
    (2^28 ≤ primeAt n ∧
      ∃ E F : Finset ℕ, E ⊆ (primeAt n - 1).primeFactors ∧
        F ⊆ (primeAt (2*n) - 1).primeFactors ∧
        let U := (primeAt n - 1).primeFactors \ E
        let V := (primeAt (2*n) - 1).primeFactors \ F
        let δ := 1 - (∑ d ∈ U, (1:ℝ)/d) - (∑ d ∈ V, (1:ℝ)/d)
        0 < δ ∧ 3 * (2:ℝ)^(E.card+F.card) *
          (2 + ((U.card:ℝ) + V.card - 1)/δ) * log (primeAt n) < √(primeAt n : ℝ))

/-- The obstruction from a two-modulus character expansion and the smoothed
Dirichlet-character estimate when there is no common prime generator. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000 < n → 2^28 ≤ primeAt n → primeAt (2*n) < 3*primeAt n →
    countCommonPrimitiveRoots n = 0 →
    ∀ E F : Finset ℕ, E ⊆ (primeAt n - 1).primeFactors →
      F ⊆ (primeAt (2*n) - 1).primeFactors →
      let U := (primeAt n - 1).primeFactors \ E
      let V := (primeAt (2*n) - 1).primeFactors \ F
      let δ := 1 - (∑ d ∈ U, (1:ℝ)/d) - (∑ d ∈ V, (1:ℝ)/d)
      0 < δ → √(primeAt n : ℝ) ≤ 3 * (2:ℝ)^(E.card+F.card) *
        (2 + ((U.card:ℝ) + V.card - 1)/δ) * log (primeAt n)

/-- The doubled-index bound from explicit estimates for π(x). -/
def H3 : Prop :=
  ∀ n : ℕ, 1000 < n → 2^28 ≤ primeAt n → primeAt (2*n) < 3*primeAt n

lemma small_reciprocals {T : Finset ℕ} (hc : T.card ≤ 8)
    (hp : ∀ d ∈ T, d.Prime ∧ 7 < d) :
    (∑ d ∈ T, (1:ℝ)/d) < 5/12 := by
  let A := ((range 38).filter fun d => d.Prime ∧ 7 < d)
  have hA : A = {11,13,17,19,23,29,31,37} := by decide
  have bound : (∑ d ∈ A, ((1:ℝ)/d - 1/37)) + 8/37 < 5/12 := by
    rw [hA]
    norm_num
  have low : (∑ d ∈ T ∩ A, ((1:ℝ)/d - 1/37)) ≤
      ∑ d ∈ A, ((1:ℝ)/d - 1/37) := by
    apply sum_le_sum_of_subset_of_nonneg inter_subset_right
    intro d hd _
    obtain ⟨h, _, h7⟩ := mem_filter.mp hd
    have hu : (d:ℝ) ≤ 37 := by exact_mod_cast (show d ≤ 37 from Nat.le_of_lt_succ (mem_range.mp h))
    have hd0 : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    exact sub_nonneg.mpr (one_div_le_one_div_of_le hd0 hu)
  have rest : (∑ d ∈ T \ A, ((1:ℝ)/d - 1/37)) ≤ 0 := by
    apply sum_nonpos
    intro d hd
    obtain ⟨hT,hnA⟩ := mem_sdiff.mp hd
    have h37 : 37 ≤ d := by
      by_contra! h
      exact hnA (mem_filter.mpr ⟨mem_range.mpr (by omega), hp d hT⟩)
    exact sub_nonpos.mpr (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h37))
  have he := sum_inter_add_sum_sdiff T A (fun d => (1:ℝ)/d - 1/37)
  have ht : (∑ d ∈ T, ((1:ℝ)/d - 1/37)) = (∑ d ∈ T, (1:ℝ)/d) - (T.card:ℝ)*(1/37) := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  rw [ht] at he
  have hcr : (T.card:ℝ) ≤ 8 := by exact_mod_cast hc
  linarith

lemma choose_core (z m : ℕ) (hr : z.primeFactors.card ≤ 12 + m) :
    ∃ E ⊆ z.primeFactors, E.card ≤ 4+m ∧
      (z.primeFactors \ E).card ≤ 8 ∧
      (∑ d ∈ z.primeFactors \ E, (1:ℝ)/d) < 5/12 := by
  let S := z.primeFactors
  let L := S.filter fun p => p ≤ 7
  have hup : L ⊆ (range 8).filter Nat.Prime := by
    intro d hd
    obtain ⟨hd, h7⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.prime_of_mem_primeFactors hd⟩
  have h4 : L.card ≤ 4 := (card_le_card hup).trans (by decide)
  have hL : L ⊆ S := filter_subset _ _
  have hsize := card_le_card hL
  obtain ⟨E, hLE, hE, hcard⟩ := exists_subsuperset_card_eq hL
    (show L.card ≤ min S.card (4+m) by omega) (min_le_left _ _)
  have h8 : (S \ E).card ≤ 8 := by
    rw [card_sdiff_of_subset hE]
    change S.card ≤ 12+m at hr
    omega
  refine ⟨E,hE,by omega,h8,small_reciprocals h8 ?_⟩
  intro d hd
  obtain ⟨hd, hno⟩ := mem_sdiff.mp hd
  refine ⟨Nat.prime_of_mem_primeFactors hd, ?_⟩
  by_contra! h
  exact hno (hLE (mem_filter.mpr ⟨hd,h⟩))

lemma many_factors {z j : ℕ} (hz : 0 < z) (hr : z.primeFactors.card = 13+j) :
    3 * 10^14 * 25^j ≤ z := by
  let S := z.primeFactors
  let A := (range 42).filter Nat.Prime
  have hc : A.card = 13 := by decide
  have hA : (∏ d ∈ A, d) ≥ 3 * 10^14 := by decide
  have hcount : (A \ S).card + j = (S \ A).card := by
    have h1 := card_sdiff_add_card_inter A S
    have h2 := card_sdiff_add_card_inter S A
    rw [inter_comm] at h1
    change S.card = 13+j at hr
    omega
  have low : (∏ d ∈ A \ S, d) ≤ 41^(A \ S).card := by
    rw [← prod_const]
    apply prod_le_prod' (fun d h => ?_)
    have := mem_range.mp (mem_filter.mp (mem_sdiff.mp h).1).1
    omega
  have high : 41^(S \ A).card ≤ ∏ d ∈ S \ A, d := by
    rw [← prod_const]
    apply prod_le_prod' (fun d h => ?_)
    by_contra! ht
    obtain ⟨hS,hA⟩ := mem_sdiff.mp h
    exact hA (mem_filter.mpr ⟨mem_range.mpr (by omega),Nat.prime_of_mem_primeFactors hS⟩)
  have bridge : (∏ d ∈ A \ S, d)*25^j ≤ ∏ d ∈ S \ A, d := by
    apply le_trans _ high
    rw [← hcount,pow_add]
    exact Nat.mul_le_mul low (Nat.pow_le_pow_left (by decide) j)
  calc
    _ ≤ (∏ d ∈ A, d) * 25^j := Nat.mul_le_mul_right _ hA
    _ = (∏ d ∈ S ∩ A, d) * ((∏ d ∈ A \ S, d)*25^j) := by
      rw [← prod_inter_mul_prod_sdiff A S (fun d => d), inter_comm, mul_assoc]
    _ ≤ (∏ d ∈ S ∩ A, d) * ∏ d ∈ S \ A, d := Nat.mul_le_mul_left _ bridge
    _ = ∏ d ∈ S, d := prod_inter_mul_prod_sdiff S A _
    _ ≤ z := Nat.le_of_dvd hz (Nat.prod_primeFactors_dvd _)

lemma margin {p x K : ℝ} (hx : 3 ≤ x) (hp : x^2 ≤ p) (hK : 0 < K)
    (hl : 6*K*log x < x) :
    3*K*log p < √p := by
  have xp : 0 < x := by linarith
  have pp : 0 < p := lt_of_lt_of_le (by positivity) hp
  have hr : x ≤ √p := (le_sqrt xp.le pp.le).2 hp
  have hc := log_div_self_antitoneOn
    (show exp 1 ≤ x by linarith [exp_one_lt_three])
    (show exp 1 ≤ √p by linarith [exp_one_lt_three]) hr
  change log (√p) / √p ≤ log x / x at hc
  have hg := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 6*K)
  rw [← mul_div_assoc, ← mul_div_assoc] at hg
  have hu := hg.trans_lt ((div_lt_one xp).2 hl)
  rw [log_sqrt pp.le] at hu
  have hfinal := (div_lt_one (by positivity : 0 < √p)).1 hu
  linarith

lemma factor_growth (j : ℕ) :
    (4:ℝ)^j*(1+(j:ℝ)/4) ≤ 5^j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ]
    have ha : 0 ≤ (4:ℝ)^j*(j:ℝ) := by positivity
    linarith [mul_le_mul_of_nonneg_right ih (show (0:ℝ) ≤ 5 by norm_num)]

lemma large_margin {p : ℝ} (j : ℕ) (hp : 10^14*25^j ≤ p) :
    3*(23552*4^(1+j))*log p < √p := by
  have h5 : log 5 < 7/4 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5/4)
    rw [log_div (by norm_num) (by norm_num), show (4:ℝ) = 2^2 by norm_num, log_pow] at h
    norm_num at h
    linarith [log_two_lt_d9]
  have h10 : log 10 < 33/14 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10/8)
    rw [log_div (by norm_num) (by norm_num), show (8:ℝ) = 2^3 by norm_num, log_pow] at h
    norm_num at h
    linarith [log_two_lt_d9]
  have h1 : (1:ℝ) ≤ 5^j := one_le_pow₀ (by norm_num)
  refine margin (x := 10^7*5^j) (by linarith) ?_ (by positivity) ?_
  · have h5p : ((5:ℝ)^j)^2 = 25^j := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      norm_num
    rw [mul_pow,h5p]
    norm_num at hp ⊢
    exact hp
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow, pow_add]
  norm_num
  have hlog : 7 * log 10 + (j:ℝ) * log 5 < (33/2)*(1+(j:ℝ)/4) := by
    linarith [mul_le_mul_of_nonneg_left h5.le (Nat.cast_nonneg (α:=ℝ) j),
      Nat.cast_nonneg (α:=ℝ) j]
  have hpos : (0:ℝ) < 4^j := by positivity
  linarith [mul_lt_mul_of_pos_left hlog hpos, factor_growth j,
    show 0 < (4:ℝ)^j * (1+(j:ℝ)/4) by positivity]

lemma numeric_tail {p q : ℕ} (hp : 2^42 ≤ p) (hq : q < 3*p) :
    let m := max (p-1).primeFactors.card (q-1).primeFactors.card - 12
    3*(23552*4^m)*log p < √(p:ℝ) := by
  set r := max (p-1).primeFactors.card (q-1).primeFactors.card
  change 3*(23552*4^(r-12))*log p < √(p : ℝ)
  by_cases h : r ≤ 12
  · rw [Nat.sub_eq_zero_of_le h,pow_zero,mul_one]
    refine margin (x := 2^21) (by norm_num) ?_ (by norm_num) ?_
    · rw [← pow_mul]
      exact_mod_cast hp
    · rw [log_pow]
      norm_num
      linarith [log_two_lt_d9]
  let j := r-13
  have hr : r = 13+j := by omega
  have hu : 3*10^14*25^j < 3*p := by
    by_cases hside : (q-1).primeFactors.card ≤ (p-1).primeFactors.card
    · rw [show r = (p-1).primeFactors.card from max_eq_left hside] at hr
      have := many_factors (z := p-1) (by omega) hr
      omega
    · rw [show r = (q-1).primeFactors.card from max_eq_right (by omega)] at hr
      have hq1 : 0 < q-1 := by
        by_contra! hz
        rw [show q-1 = 0 by omega] at hr
        simp at hr
        omega
      have := many_factors hq1 hr
      omega
  rw [show r-12 = 1+j by omega]
  apply large_margin
  exact_mod_cast (by omega : 10^14*25^j ≤ p)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a243847_R1.H2 := by
  intro hfin hobs hprime n hn
  by_contra! hz
  have h0 : countCommonPrimitiveRoots n = 0 := Nat.eq_zero_of_le_zero hz
  by_cases hsmall : primeAt n < 2^42
  · rcases hfin n hn hsmall with h | ⟨hl,E,F,hE,hF,hδ,hu⟩
    · omega
    exact (not_lt_of_ge (hobs n hn hl (hprime n hn hl) h0 E F hE hF hδ)) hu
  let p := primeAt n
  let q := primeAt (2*n)
  have hp : 2^42 ≤ p := le_of_not_gt hsmall
  have hl : 2^28 ≤ p := by omega
  have hq : q < 3*p := hprime n hn hl
  let m := max (p-1).primeFactors.card (q-1).primeFactors.card - 12
  obtain ⟨E,hE,e,u,hu⟩ := choose_core (p-1) m (by unfold m; omega)
  obtain ⟨F,hF,f,v,hv⟩ := choose_core (q-1) m (by unfold m; omega)
  let U := (p-1).primeFactors \ E
  let V := (q-1).primeFactors \ F
  let δ := 1 - (∑ d ∈ U,(1:ℝ)/d) - (∑ d ∈ V,(1:ℝ)/d)
  have hd : 1/6 < δ := by unfold δ U V; linarith
  have hd0 : 0 < δ := by linarith
  have hs : 2 + ((U.card:ℝ)+V.card-1)/δ ≤ 92 := by
    have h1 : (U.card:ℝ) ≤ 8 := by exact_mod_cast u
    have h2 : (V.card:ℝ) ≤ 8 := by exact_mod_cast v
    have hdiv : ((U.card:ℝ)+V.card-1)/δ ≤ 90 := (div_le_iff₀ hd0).2 (by linarith)
    linarith
  have ht : (2:ℝ)^(E.card+F.card) ≤ 256*4^m := by
    calc
      _ ≤ (2:ℝ)^(8+2*m) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = _ := by rw [pow_add,pow_mul]; norm_num
  have hlog : 0 ≤ log p := log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
  have hbad := hobs n hn hl hq h0 E F hE hF hd0
  change √(p:ℝ) ≤ 3*(2:ℝ)^(E.card+F.card)*
    (2+((U.card:ℝ)+V.card-1)/δ)*log p at hbad
  have bound : √(p:ℝ) ≤ 3*(23552*4^m)*log p := by
    refine hbad.trans (mul_le_mul_of_nonneg_right ?_ hlog)
    calc
      _ ≤ 3*(2:ℝ)^(E.card+F.card)*92 := mul_le_mul_of_nonneg_left hs (by positivity)
      _ ≤ _ := by linarith
  exact (not_lt_of_ge bound) (numeric_tail hp hq)

end OMA.R_oeis_a243847_R1_H2_R2
