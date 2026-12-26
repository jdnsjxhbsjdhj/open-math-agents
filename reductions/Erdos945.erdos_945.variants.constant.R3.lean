import FormalConjectures.ErdosProblems.«945»

-- Reduction Erdos945.erdos_945.variants.constant.R3 of Erdős Problem 945 — constant
-- Credit: @Ethant35

/-!
# A binomial coefficient criterion for pairs of equal divisor counts

Author: Ethan

Above the block length k each prime occurs in at most one integer. The
large-prime contribution with valuation above d can therefore be charged to
a single binomial coefficient. A fourth-power sieve handles the small primes.
The remaining smooth part takes only polynomially many values.
-/

namespace OMA.R_Erdos945_erdos_945_variants_constant_R3

open Finset Filter Real Erdos945
open scoped Classical Nat

/-- Count smooth values using their bounded exponent vectors. -/
def H1 : Prop :=
  ∀ d m : ℕ, ∃ V : Finset ℕ, V.card ≤ (m + 1) ^ d ∧
    ∀ q : ℕ, 0 < q → q ≤ 2 ^ m → (∀ p ∈ q.primeFactors, p ≤ d + 1) → q ∈ V

/-- A geometric mean bound on the large prime factors of binomial coefficients.
Only valuations above some fixed cutoff d contribute to the product. -/
def H2 : Prop :=
  ∃ A d B : ℕ, 3 ≤ d ∧ 1 ≤ B ∧ ∀ m n k : ℕ, 1 ≤ m → (m + 1) ^ A ≤ k → n + k ≤ 2 ^ m →
    let c := (n + k).choose k
    (∏ p ∈ c.primeFactors with k < p ∧ d < c.factorization p, (c.factorization p + 1)) ≤
      (m + 1) ^ (B * k)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos945.erdos_945.variants.constant.R2.lean (via LTS Wiki)
-- Credit: @Pixelstorm44 for the multiples lemma and the real cutoff argument at the end.
lemma multiples {n L d : ℕ} (hd : 0 < d) :
    (((Ioc n (n+L)).filter (d ∣ ·)).card : ℝ) ≤ (L:ℝ)/d + 1 := by
  classical
  have hu := Ioc_union_Ioc_eq_Ioc (Nat.zero_le n) (Nat.le_add_right n L)
  have hj : Disjoint ((Ioc 0 n).filter (d ∣ ·)) ((Ioc n (n+L)).filter (d ∣ ·)) := by
    rw [Finset.disjoint_left]
    intro t ht ht'
    have := (mem_Ioc.mp (mem_filter.mp ht).1).2
    have := (mem_Ioc.mp (mem_filter.mp ht').1).1
    omega
  have hc := card_union_of_disjoint hj
  rw [←filter_union, hu, Nat.Ioc_filter_dvd_card_eq_div, Nat.Ioc_filter_dvd_card_eq_div] at hc
  have hrem := Nat.mod_lt n hd
  have hleft := Nat.div_add_mod n d
  have hright := Nat.div_add_mod (n+L) d
  have hbound : ((Ioc n (n+L)).filter (d ∣ ·)).card * d ≤ L + d := by
    rw [hc, Nat.mul_add] at hright
    rw [Nat.mul_comm]
    omega
  rw [←div_self (by positivity : (d:ℝ) ≠ 0), ←add_div, le_div_iff₀ (by positivity)]
  exact_mod_cast hbound

/-- At most half the integers in the prime index range are needed, up to one endpoint. -/
lemma prime_indices (k : ℕ) :
    ((range k).filter (fun i => (i+2).Prime)).card ≤ k / 2 + 1 := by
  let P := (range k).filter (fun i => (i + 2).Prime)
  let f (i : ℕ) := (i + 1) / 2
  have hmaps : Set.MapsTo f (P : Set ℕ) (range (k / 2 + 1) : Finset ℕ) := by
    intro i hi
    have h := mem_range.1 (mem_filter.1 hi).1
    change f i ∈ range (k / 2 + 1)
    rw [mem_range]
    unfold f
    omega
  have hinj : Set.InjOn f (P : Set ℕ) := by
    intro i hi j hj he
    have hi' := (mem_filter.1 hi).2.eq_two_or_odd
    have hj' := (mem_filter.1 hj).2.eq_two_or_odd
    unfold f at he
    omega
  simpa [P] using card_le_card_of_injOn f hmaps hinj

lemma small_fourth_powers (n k : ℕ) :
    4 * ((Ioc n (n + k)).filter
      (fun t => ∃ p : ℕ, p.Prime ∧ p ≤ k ∧ p ^ 4 ∣ t)).card ≤ 3 * k + 4 := by
  let S := Ioc n (n + k)
  let P := (range k).filter (fun i => (i + 2).Prime)
  let U (i : ℕ) := S.filter ((i + 2)^4 ∣ ·)
  have sub : (S.filter (fun t => ∃ p : ℕ, p.Prime ∧ p ≤ k ∧ p ^ 4 ∣ t)) ⊆ P.biUnion U := by
    intro t ht
    obtain ⟨ht, p, hp, hpk, hdiv⟩ := mem_filter.1 ht
    have h := hp.two_le
    refine mem_biUnion.2 ⟨p-2, mem_filter.2 ⟨mem_range.2 (by omega), ?_⟩, ?_⟩
    · rwa [Nat.sub_add_cancel h]
    · simpa [U, Nat.sub_add_cancel h, ht] using hdiv
  let F (i : ℕ) : ℝ := (k : ℝ) / 4 / ((i : ℝ) + 1)
  have single (i : ℕ) : ((U i).card : ℝ) ≤ F i - F (i + 1) + 1 := by
    have h := multiples (n := n) (L := k) (d := (i+2)^4) (by positivity)
    change ((U i).card : ℝ) ≤ _ at h
    apply h.trans
    apply add_le_add_left
    unfold F
    push_cast
    field_simp
    ring_nf
    nlinarith [show 0 ≤ (k : ℝ) * i by positivity,
      show 0 ≤ (k : ℝ) * (i : ℝ) ^ 2 by positivity,
      show 0 ≤ (k : ℝ) * (i : ℝ) ^ 3 by positivity]
  have hsum : (∑ i ∈ P, (F i - F (i + 1))) ≤ (k : ℝ) / 4 := by
    calc
      _ ≤ ∑ i ∈ range k, (F i - F (i + 1)) := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro i _ _
        apply sub_nonneg.2
        unfold F
        gcongr
        omega
      _ = F 0 - F k := sum_range_sub' F k
      _ ≤ _ := by
        have hx : 0 ≤ F k := by unfold F; positivity
        have h0 : F 0 = (k : ℝ) / 4 := by simp [F]
        linarith
  have hidx : (P.card : ℝ) ≤ (k : ℝ) / 2 + 1 := by
    have h : 2 * P.card ≤ k + 2 := by have : P.card ≤ k / 2 + 1 := prime_indices k; omega
    have h' : 2 * (P.card : ℝ) ≤ k + 2 := by exact_mod_cast h
    linarith
  have hc := sum_le_sum (s := P) fun i _ => single i
  rw [sum_add_distrib] at hc
  simp only [sum_const, nsmul_eq_mul, mul_one, ← Nat.cast_sum] at hc
  have hb : 4 * (∑ i ∈ P, (U i).card) ≤ 3 * k + 4 := by
    exact_mod_cast (show 4 * ((∑ i ∈ P, (U i).card : ℕ) : ℝ) ≤ 3 * (k : ℝ) + 4 by linarith)
  exact (Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le)).trans hb

/-- A prime above the block length does not occur in the factorial denominator. -/
lemma valuation_in_binomial {n k p t : ℕ} (ht : t ∈ Ioc n (n + k)) (hp : k < p) :
    t.factorization p ≤ ((n + k).choose k).factorization p := by
  obtain ⟨hnt, htk⟩ := mem_Ioc.1 ht
  have hd : t ∣ k ! * (n + k).choose k := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
    have hmem : n + k - t ∈ range k := mem_range.2 (by omega)
    have hx := dvd_prod_of_mem (fun i => n + k - i) hmem
    rwa [Nat.sub_sub_self htk] at hx
  have hchoose : (n + k).choose k ≠ 0 := (Nat.choose_pos (by omega : k ≤ n + k)).ne'
  have hval := (Nat.factorization_le_iff_dvd (by omega : t ≠ 0)
    (Nat.mul_ne_zero (Nat.factorial_ne_zero k) hchoose)).2 hd p
  rw [Nat.factorization_mul (Nat.factorial_ne_zero k) hchoose, Finsupp.add_apply,
    Nat.factorization_factorial_eq_zero_of_lt hp, zero_add] at hval
  exact hval

lemma unique_multiple {n k p u v : ℕ} (hp : k < p)
    (hu : u ∈ Ioc n (n + k)) (hv : v ∈ Ioc n (n + k)) (hpu : p ∣ u) (hpv : p ∣ v) :
    u = v := by
  obtain ⟨_, _⟩ := mem_Ioc.1 hu
  obtain ⟨_, _⟩ := mem_Ioc.1 hv
  rcases lt_trichotomy u v with h | h | h
  · have := Nat.le_of_dvd (by omega : 0 < v - u) (Nat.dvd_sub hpv hpu)
    omega
  · exact h
  · have := Nat.le_of_dvd (by omega : 0 < u - v) (Nat.dvd_sub hpu hpv)
    omega

/-- Compare products, keeping just one copy of each possible large prime. -/
lemma product_transfer (n k d : ℕ) :
    let T (t : ℕ) := t.primeFactors.filter (fun p => k < p ∧ d < t.factorization p)
    let c := (n + k).choose k
    (∏ t ∈ Ioc n (n + k), ∏ p ∈ T t, (t.factorization p + 1)) ≤
      ∏ p ∈ T c, (c.factorization p + 1) := by
  intro T c
  let S := (Ioc n (n + k)).sigma T
  let key : (Σ _ : ℕ, ℕ) → ℕ := fun z => z.2
  have hinj : Set.InjOn key (S : Set (Σ _ : ℕ, ℕ)) := by
    rintro ⟨u,p⟩ hu ⟨v,q⟩ hv he
    change p = q at he
    subst q
    obtain ⟨hu', hpu⟩ := mem_sigma.1 hu
    obtain ⟨hv', hpv⟩ := mem_sigma.1 hv
    have huv : u = v := unique_multiple (mem_filter.1 hpu).2.1 hu' hv'
      (Nat.dvd_of_mem_primeFactors (mem_filter.1 hpu).1)
      (Nat.dvd_of_mem_primeFactors (mem_filter.1 hpv).1)
    rw [huv]
  have hsub : S.image key ⊆ T c := by
    intro p hp
    obtain ⟨⟨t, q⟩, hz, rfl⟩ := mem_image.1 hp
    obtain ⟨ht, hq⟩ := mem_sigma.1 hz
    obtain ⟨_, hbig, hmany⟩ := mem_filter.1 hq
    have hc : d < c.factorization q := hmany.trans_le (valuation_in_binomial ht hbig)
    have hmem : q ∈ c.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]
      omega
    exact mem_filter.2 ⟨hmem, hbig, hc⟩
  rw [prod_sigma']
  calc
    _ ≤ ∏ z ∈ S, (c.factorization (key z) + 1) := by
      apply prod_le_prod (fun _ _ => Nat.zero_le _)
      intro z hz
      obtain ⟨ht, hp⟩ := mem_sigma.1 hz
      exact Nat.add_le_add_right (valuation_in_binomial ht (mem_filter.1 hp).2.1) 1
    _ = ∏ p ∈ S.image key, (c.factorization p + 1) := by rw [prod_image hinj]
    _ ≤ _ := prod_le_prod_of_subset_of_one_le hsub (fun _ _ => Nat.zero_le _)
      (fun _ _ _ => by omega)

/-- After excluding small prime fourth powers, discarding the large-prime
factors whose valuations exceed d leaves a (d+1)-smooth divisor count. -/
lemma profile {t k d : ℕ} (ht : 0 < t) (hd : 3 ≤ d)
    (hs : ¬ ∃ p : ℕ, p.Prime ∧ p ≤ k ∧ p ^ 4 ∣ t) :
    let T := t.primeFactors.filter (fun p => k < p ∧ d < t.factorization p)
    ∃ q : ℕ, 0 < q ∧ q ≤ t ∧ (∀ p ∈ q.primeFactors, p ≤ d + 1) ∧
      τ t = q * ∏ p ∈ T, (t.factorization p + 1) := by
  intro T
  let U := t.primeFactors.filter (fun p => ¬ (k < p ∧ d < t.factorization p))
  let q := ∏ p ∈ U, (t.factorization p + 1)
  have heq : τ t = q * ∏ p ∈ T, (t.factorization p + 1) := by
    rw [τ, Nat.card_divisors ht.ne', mul_comm]
    exact (prod_filter_mul_prod_filter_not _ (fun p => k < p ∧ d < t.factorization p)
      (fun p => t.factorization p + 1)).symm
  have hpos : 0 < q := prod_pos fun _ _ => Nat.succ_pos _
  refine ⟨q, hpos, ?_, ?_, heq⟩
  · have hle : τ t ≤ t := Nat.card_divisors_le_self t
    rw [heq] at hle
    exact (Nat.le_mul_of_pos_right _ (prod_pos fun _ _ => Nat.succ_pos _)).trans hle
  · intro p hp
    have hpr := (Nat.prime_iff.1 (Nat.prime_of_mem_primeFactors hp))
    obtain ⟨r, hr, hdvd⟩ :=
      (hpr.dvd_finsetProd_iff (S := U) (fun r => t.factorization r + 1)).1
        (Nat.dvd_of_mem_primeFactors hp)
    have hple : p ≤ t.factorization r + 1 := Nat.le_of_dvd (by omega) hdvd
    obtain ⟨hmem, hnot⟩ := mem_filter.1 hr
    have hrej : t.factorization r ≤ d := by
      by_contra! hgt
      have hr' := Nat.prime_of_mem_primeFactors hmem
      have hsmall : r ≤ k := le_of_not_gt (fun h => hnot ⟨h, hgt⟩)
      exact hs ⟨r, hr', hsmall, (hr'.pow_dvd_iff_le_factorization ht.ne').2 (by omega)⟩
    omega

lemma exceptional_count {m B k : ℕ} (hm : 1 ≤ m) (hB : 1 ≤ B)
    (S : Finset ℕ) (cost : ℕ → ℕ) (hpos : ∀ t, 1 ≤ cost t)
    (hh : ∏ t ∈ S, cost t ≤ (m + 1) ^ (B * (16 * k))) :
    (S.filter fun t => (m + 1) ^ (16 * B) < cost t).card ≤ k := by
  let E := S.filter fun t => (m + 1) ^ (16 * B) < cost t
  have hb : (m + 1) ^ (16 * B * E.card) ≤ (m + 1) ^ (B * (16 * k)) := by
    calc
      _ = ∏ _t ∈ E, (m + 1) ^ (16 * B) := by rw [prod_const, pow_mul]
      _ ≤ ∏ t ∈ E, cost t := prod_le_prod (fun _ _ => Nat.zero_le _)
        (fun t ht => (mem_filter.1 ht).2.le)
      _ ≤ ∏ t ∈ S, cost t := prod_le_prod_of_subset_of_one_le (filter_subset _ _)
        (fun _ _ => Nat.zero_le _) (fun t _ _ => hpos t)
      _ ≤ _ := hh
  have hu := (pow_le_pow_iff_right₀ (by omega : 1 < m + 1)).1 hb
  rw [show 16 * B * E.card = B * (16 * E.card) by ring] at hu
  have := Nat.le_of_mul_le_mul_left hu hB
  change E.card ≤ k
  omega

lemma collision (hsmooth : H1) {d m B n k : ℕ} (hd : 3 ≤ d) (hm : 1 ≤ m)
    (hB : 1 ≤ B) (hsize : (m + 1) ^ (d + 16 * B) ≤ k) (hmax : n + 16 * k ≤ 2 ^ m)
    (hprod :
      let c := (n + 16 * k).choose (16 * k)
      (∏ p ∈ c.primeFactors with 16 * k < p ∧ d < c.factorization p, (c.factorization p + 1)) ≤
        (m + 1) ^ (B * (16 * k))) :
    ∃ a ∈ Ioc n (n + 16 * k), ∃ b ∈ Ioc n (n + 16 * k), a ≠ b ∧ τ a = τ b := by
  let S := Ioc n (n + 16 * k)
  let T (t : ℕ) := t.primeFactors.filter (fun p => 16 * k < p ∧ d < t.factorization p)
  let cost (t : ℕ) := ∏ p ∈ T t, (t.factorization p + 1)
  let X := S.filter fun t => ∃ p : ℕ, p.Prime ∧ p ≤ 16 * k ∧ p ^ 4 ∣ t
  let Y := S.filter fun t => (m + 1) ^ (16 * B) < cost t
  let G := S \ (X ∪ Y)
  have hcost (t : ℕ) : 1 ≤ cost t := prod_pos (fun _ _ => Nat.succ_pos _)
  have hprod' : ∏ t ∈ S, cost t ≤ (m + 1) ^ (B * (16 * k)) :=
    (product_transfer n (16 * k) d).trans hprod
  have hX : 4 * X.card ≤ 3 * (16 * k) + 4 := small_fourth_powers n _
  have hY : Y.card ≤ k := exceptional_count hm hB S cost hcost hprod'
  have hG : k < G.card := by
    have hS : S.card = 16 * k := by simp [S, Nat.card_Ioc]
    have hsub : X ∪ Y ⊆ S := union_subset (filter_subset _ _) (filter_subset _ _)
    have hdiff : G.card + (X ∪ Y).card = S.card := card_sdiff_add_card_eq_card hsub
    have hu := card_union_le X Y
    have hk : 0 < k := lt_of_lt_of_le (by positivity) hsize
    omega
  obtain ⟨V, hV, hcover⟩ := hsmooth d m
  let W := (V ×ˢ Icc 1 ((m + 1) ^ (16 * B))).image (fun z => z.1 * z.2)
  have hw : W.card ≤ k := by
    refine card_image_le.trans ?_
    rw [card_product, Nat.card_Icc, Nat.add_sub_cancel]
    exact (Nat.mul_le_mul_right _ hV).trans (by rwa [← pow_add])
  have hmap : Set.MapsTo τ (G : Set ℕ) (W : Set ℕ) := by
    intro t ht
    obtain ⟨htS, hbad⟩ := mem_sdiff.1 ht
    have hsmall : ¬ ∃ p : ℕ, p.Prime ∧ p ≤ 16 * k ∧ p ^ 4 ∣ t :=
      fun h => hbad (mem_union.2 (Or.inl (mem_filter.2 ⟨htS, h⟩)))
    have hcost' : cost t ≤ (m + 1) ^ (16 * B) := le_of_not_gt
      (fun h => hbad (mem_union.2 (Or.inr (mem_filter.2 ⟨htS, h⟩))))
    obtain ⟨htn, htmax⟩ := mem_Ioc.1 htS
    obtain ⟨q, hq, hle, hs, he⟩ := profile (by omega : 0 < t) hd hsmall
    have hqV := hcover q hq (hle.trans (htmax.trans hmax)) hs
    exact mem_image.2 ⟨(q, cost t), mem_product.2 ⟨hqV, mem_Icc.2 ⟨hcost t, hcost'⟩⟩, he.symm⟩
  obtain ⟨a, ha, b, hb, hne, heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (hw.trans_lt hG) hmap
  exact ⟨a, (mem_sdiff.1 ha).1, b, (mem_sdiff.1 hb).1, hne, heq⟩

theorem main : H1 → H2 → type_of% @Erdos945.erdos_945.variants.constant := by
  rintro hsmooth ⟨A, d, B, hd, hB, hprod⟩
  let D := max A (d + 16 * B)
  let C := 2*D+1
  refine ⟨(C:ℝ),by dsimp [C]; positivity,?_⟩
  have hslow := (isLittleO_log_rpow_rpow_atTop (C:ℝ) (by norm_num : (0:ℝ)<1)).bound
    (by norm_num : (0:ℝ)<1)
  filter_upwards [eventually_ge_atTop (1:ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 16,
    hslow] with x hx hlog hslowx
  have xpos : 0 < x := by linarith
  have logpos : 0 ≤ log x := by linarith
  have hslow' : log x ^ C ≤ x := by
    simpa [Real.rpow_natCast,Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg logpos,
      abs_of_nonneg xpos.le, abs_of_nonneg (pow_nonneg logpos C)] using hslowx
  let j := ⌈Real.logb 2 x⌉₊
  let m := j+1
  let k := (m+1)^D
  let n := ⌊x⌋₊
  have hj : x ≤ (2:ℝ)^j := by
    calc x = (2:ℝ) ^ Real.logb 2 x := (Real.rpow_logb (by norm_num) (by norm_num) xpos).symm
         _ ≤ (2:ℝ) ^ (j:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
         _ = _ := Real.rpow_natCast ..
  have hlogb : 0 ≤ Real.logb 2 x := by rw [Real.logb]; positivity
  have hceil : (j:ℝ) < Real.logb 2 x + 1 := Nat.ceil_lt_add_one hlogb
  have hmsq : (m:ℝ)+1 ≤ log x ^ 2 := by
    dsimp [m]
    push_cast
    rw [Real.logb] at hceil
    have hd : log x / log 2 ≤ 2*log x := by
      rw [div_le_iff₀ (Real.log_pos (by norm_num))]
      nlinarith [mul_nonneg logpos (show 0 ≤ log 2 - 1/2 by linarith [Real.log_two_gt_d9])]
    nlinarith [mul_nonneg logpos (show 0 ≤ log x - 16 by linarith)]
  have hwidth : 16*(k:ℝ) ≤ log x ^ C := by
    dsimp [k,C]
    push_cast
    calc 16 * ((m:ℝ)+1)^D ≤ log x * (log x ^ 2)^D := by gcongr
         _ = _ := by rw [pow_succ _ (2*D),pow_mul]; ring
  have hn : (n:ℝ) ≤ x := Nat.floor_le xpos.le
  have hmax : n+16*k ≤ 2^m := by
    have h : (n:ℝ)+16*(k:ℝ) ≤ (2:ℝ)^m := by
      dsimp [m]
      rw [pow_succ]
      linarith [hwidth.trans hslow']
    exact_mod_cast h
  have hbnd (i : ℕ) (hi : i ≤ D) : (m+1)^i ≤ k :=
    Nat.pow_le_pow_right (by omega) hi
  have hm : 1 ≤ m := Nat.succ_pos _
  have hb : (m + 1) ^ A ≤ 16 * k :=
    (hbnd A (le_max_left ..)).trans (by omega)
  obtain ⟨a,ha,b,hb,hne,heq⟩ := collision hsmooth hd hm hB
    (hbnd (d + 16 * B) (le_max_right ..)) hmax (hprod m n (16*k) hm hb hmax)
  have inside {t : ℕ} (ht : t ∈ Ioc n (n+16*k)) :
      (t:ℝ) ∈ Set.Icc x (x + log x ^ (C:ℝ)) := by
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp ht
    have hu : (t:ℝ) ≤ (n:ℝ)+16*(k:ℝ) := by exact_mod_cast hhi
    rw [Real.rpow_natCast]
    exact ⟨((Nat.floor_lt xpos.le).mp hlo).le,by linarith⟩
  exact ⟨a,b,hne,inside ha,inside hb,heq⟩

end OMA.R_Erdos945_erdos_945_variants_constant_R3
