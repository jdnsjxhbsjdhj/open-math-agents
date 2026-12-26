import OMAReductions.R_oeis_a351458_R1_H2_R1

-- Reduction oeis-a351458.R1.H2.R1.H1.R1 of step oeis-a351458.R1.H2.R1.H1
-- Credit: @para1lel

namespace OMA.R_oeis_a351458_R1_H2_R1_H1_R1

/-!
For m congruent to one modulo six, a sixfold divisor sum would require at
least 2696 distinct primes. A list sieve and integer products verify the
cutoff. For each possible rank an Euler cut bounds the remaining search.
Delete the prime powers of exponent exactly two. If a three is already
supplied by the retained part, the omitted product follows by one gcd and
square root. Otherwise two successive prime-support products recover it.
It remains to exclude the two families at unbounded ranks.

Credits: Antti Karttunen on A351458, Sudharsan Rajendiran, @YouXiangyu
(#172799), @ordinarybob (#252310). The list sieve adapts our A067843 work.
The height and square-tail arguments adapt our #277072, #280761 and #281158,
using @dk8827 (via LTS Wiki #19566). See Artjuhov and Kanold via P. Pollack,
Finiteness theorems for perfect numbers and their kin, Theorems 5 and 6,
https://www.pollack-math.net/dickson-fixed.pdf.
-/
open Finset ArithmeticFunction

private lemma six_certificate {number slack : ℕ} (D : ℕ) (hD : 1 < D) (initial : Finset ℕ) (positive : 0 < number)
    (small : ∀ divisor ∈ initial, 1 < divisor ∧ divisor ≤ D)
    (outside : ∀ divisor ∈ number.primeFactors, divisor ∉ initial → D ≤ divisor)
    (size : number.primeFactors.card ≤ initial.card + slack)
    (certificate : (∏ divisor ∈ initial, divisor) * D ^ slack <
      6 * (∏ divisor ∈ initial, (divisor - 1)) * (D-1:ℕ) ^ slack) : number < 6 * number.totient := by
  let weight := fun divisor : ℕ => 1 - (divisor : ℚ)⁻¹
  let cutoff : ℚ := weight D
  have hD' : (1:ℚ) < D := by exact_mod_cast hD
  have hd : 0 < D := by omega
  have cutpos : 0 ≤ cutoff := by
    dsimp [cutoff,weight]
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hD'.le)
  have cutle : cutoff ≤ 1 := sub_le_self _ (by positivity)
  have cross : (∏ divisor ∈ initial, weight divisor) * (∏ divisor ∈ initial, (divisor : ℚ)) =
      ∏ divisor ∈ initial, ((divisor - 1 : ℕ) : ℚ) := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro divisor belongs
    have h := (small divisor belongs).1
    dsimp [weight]; rw [Nat.cast_sub h.le, Nat.cast_one, sub_mul, one_mul,
      inv_mul_cancel₀ (by exact_mod_cast (show divisor ≠ 0 by omega) : (divisor : ℚ) ≠ 0)]
  have converted : (∏ divisor ∈ initial, (divisor : ℚ)) * D ^ slack <
      6 * (∏ divisor ∈ initial, ((divisor - 1 : ℕ) : ℚ)) * (D-1:ℕ) ^ slack := by
    simpa only [Nat.cast_prod, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_lt (α := ℚ)).mpr certificate
  have exactLower : 1 / 6 < (∏ divisor ∈ initial, weight divisor) * cutoff ^ slack := by
    have positiveProd : (0 : ℚ) < ∏ divisor ∈ initial, (divisor : ℚ) := prod_pos fun divisor belongs => by
      exact_mod_cast Nat.zero_lt_of_lt (small divisor belongs).1
    apply (mul_lt_mul_iff_left₀ (show (0 : ℚ) < (∏ divisor ∈ initial, (divisor : ℚ)) * D ^ slack by positivity)).mp
    have regroup : ((∏ divisor ∈ initial, weight divisor) * cutoff ^ slack) * ((∏ divisor ∈ initial, (divisor : ℚ)) * D ^ slack) =
        ((∏ divisor ∈ initial, weight divisor) * ∏ divisor ∈ initial, (divisor : ℚ)) * (cutoff ^ slack * D ^ slack) := by ring
    have hmul : cutoff * D = ((D-1:ℕ):ℚ) := by
      dsimp [cutoff,weight]
      rw [Nat.cast_sub hD.le,Nat.cast_one,sub_mul,one_mul,inv_mul_cancel₀ (by positivity)]
    rw [regroup, cross, ← mul_pow, hmul]
    linarith only [converted]
  have mono {first second : ℕ} (above : 0 < first) (ordered : first ≤ second) : weight first ≤ weight second := by
    dsimp [weight]; apply sub_le_sub_left
    simpa [one_div] using one_div_le_one_div_of_le (by exact_mod_cast above : 0 < (first : ℚ))
      (by exact_mod_cast ordered : (first : ℚ) ≤ second)
  have nonneg {divisor : ℕ} (pos : 0 < divisor) : 0 ≤ weight divisor := by
    simpa [weight] using mono (by decide : 0 < 1) pos
  have extraSize : (number.primeFactors \ initial).card ≤ (initial \ number.primeFactors).card + slack := by
    have left := card_sdiff_add_card_inter initial number.primeFactors
    have right := card_sdiff_add_card_inter number.primeFactors initial
    rw [inter_comm] at right; omega
  have missingBound : (∏ divisor ∈ initial \ number.primeFactors, weight divisor) ≤ cutoff ^ (initial \ number.primeFactors).card := by
    calc
      _ ≤ ∏ _divisor ∈ initial \ number.primeFactors, cutoff := by
        apply prod_le_prod
        · intro divisor mem; exact nonneg (Nat.zero_lt_of_lt (small divisor (mem_sdiff.mp mem).1).1)
        · intro divisor mem
          obtain ⟨gt, bound⟩ := small divisor (mem_sdiff.mp mem).1
          exact mono (Nat.zero_lt_of_lt gt) bound
      _ = _ := by simp
  have lowerDiff : (∏ divisor ∈ initial \ number.primeFactors, weight divisor) * cutoff ^ slack ≤
      ∏ divisor ∈ number.primeFactors \ initial, weight divisor := calc
    _ ≤ cutoff ^ (initial \ number.primeFactors).card * cutoff ^ slack :=
      mul_le_mul_of_nonneg_right missingBound (pow_nonneg cutpos slack)
    _ = cutoff ^ ((initial \ number.primeFactors).card + slack) := by rw [pow_add]
    _ ≤ cutoff ^ (number.primeFactors \ initial).card :=
      pow_le_pow_of_le_one cutpos cutle extraSize
    _ = ∏ _divisor ∈ number.primeFactors \ initial, cutoff := by simp
    _ ≤ _ := by
      apply prod_le_prod (fun _ _ => cutpos)
      intro divisor mem
      have bound := outside divisor (mem_sdiff.mp mem).1 (mem_sdiff.mp mem).2
      exact mono hd bound
  have lower : (∏ divisor ∈ initial, weight divisor) * cutoff ^ slack ≤ ∏ divisor ∈ number.primeFactors, weight divisor := by
    rw [← prod_inter_mul_prod_sdiff initial number.primeFactors, ← prod_inter_mul_prod_sdiff number.primeFactors initial,
      inter_comm number.primeFactors initial, mul_assoc]
    exact mul_le_mul_of_nonneg_left lowerDiff (prod_nonneg fun divisor mem =>
      nonneg (Nat.pos_of_mem_primeFactors (mem_inter.mp mem).2))
  have product := exactLower.trans_le lower
  have formula := Nat.totient_eq_mul_prod_factors number
  change (number.totient : ℚ) = number * ∏ divisor ∈ number.primeFactors, weight divisor at formula
  have multiplied := mul_lt_mul_of_pos_left product (by exact_mod_cast positive : (0 : ℚ) < number)
  exact_mod_cast (show (number : ℚ) < 6 * number.totient by linarith only [formula, multiplied])

private lemma trial_prime (ds : List ℕ) (q : ℕ) (hq : q.Prime) :
    (ds.any (fun d => decide (1 < d) && decide (d < q) && q % d == 0)) = false := by
  rw [Bool.eq_false_iff]
  intro bad
  obtain ⟨d, _, hd⟩ := List.any_eq_true.mp bad
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd
  rcases hq.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hd.2) with h | h <;> omega

-- Multiplying the geometric sums by the Euler factors bounds the index.
private lemma euler115 {m : ℕ} (hm : 0 < m) (he : sigma 1 m = 6*m) :
    6*m.totient ≤ m := by
  have hprod : sigma 1 m * (∏ p ∈ m.primeFactors, (p-1)) ≤ m * ∏ p ∈ m.primeFactors, p := by
    have hs : sigma 1 m = ∏ p ∈ m.primeFactors, sigma 1 (p^m.factorization p) :=
      isMultiplicative_sigma.multiplicative_factorization (sigma 1) hm.ne'
    have hm' : (∏ p ∈ m.primeFactors, p^m.factorization p) = m := Nat.prod_factorization_pow_eq_self hm.ne'
    conv_rhs => lhs; rw [← hm']
    rw [hs,← prod_mul_distrib,← prod_mul_distrib]
    apply prod_le_prod'
    intro p hp
    have h := Nat.prime_of_mem_primeFactors hp
    rw [sigma_one_apply_prime_pow h,← pow_succ]
    have hg := geom_sum_mul_add (p-1) (m.factorization p+1)
    simp only [Nat.sub_add_cancel (show 1 ≤ p from h.pos)] at hg
    exact (Nat.le_succ _).trans hg.le
  rw [he,mul_comm 6,mul_assoc] at hprod
  have h := Nat.le_of_mul_le_mul_left hprod hm
  rw [Nat.totient_eq_div_primeFactors_mul,mul_left_comm 6]
  exact (Nat.mul_le_mul_left _ h).trans (Nat.div_mul_le_self _ _)

-- Trial division only removes proven composites. The hard comparison
-- of products below is a closed natural-number computation.
private lemma sieve115 {m : ℕ} (hm : 0 < m) (he : sigma 1 m = 6*m) (hr : m%6 = 1)
    (n : ℕ) (ds : List ℕ)
    (hc : let l := ((List.range n).map (fun i => 2*i+5)).filter fun q =>
            !(ds.any fun d => decide (1 < d) && decide (d < q) && q % d == 0)
          l.length = 2695 ∧ l.prod < 6*(l.map (fun q => q-1)).prod) :
    2696 ≤ m.primeFactors.card := by
  let D := 2*n+5
  let l := ((List.range n).map (fun i => 2*i+5)).filter fun q =>
    !(ds.any fun d => decide (1 < d) && decide (d < q) && q % d == 0)
  have inj : Function.Injective (fun i : ℕ => 2*i+5) := by
    intro x y h
    change 2*x+5 = 2*y+5 at h
    omega
  have hl : l.Nodup := (List.nodup_range.map inj).filter _
  have hs (q : ℕ) (hq : q ∈ l.toFinset) : 1 < q ∧ q ≤ D := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_filter.mp (List.mem_toFinset.mp hq)).1
    have := List.mem_range.mp hi
    unfold D;omega
  have ho (q : ℕ) (hq : q ∈ m.primeFactors) (hnot : q ∉ l.toFinset) : D ≤ q := by
    by_contra! h
    have hp := Nat.prime_of_mem_primeFactors hq
    have h2 : q ≠ 2 := by rintro rfl;have := Nat.dvd_of_mem_primeFactors hq;omega
    have h3 : q ≠ 3 := by rintro rfl;have := Nat.dvd_of_mem_primeFactors hq;omega
    have odd := Nat.odd_iff.mp (hp.odd_of_ne_two h2)
    have := hp.two_le
    apply hnot
    apply List.mem_toFinset.mpr
    apply List.mem_filter.mpr
    refine ⟨List.mem_map.mpr ⟨(q-5)/2, List.mem_range.mpr (by unfold D at h;omega),by omega⟩,?_⟩
    simp [trial_prime ds q hp]
  by_contra! h
  have size : m.primeFactors.card ≤ l.toFinset.card + 0 := by
    rw [List.toFinset_card_of_nodup hl, hc.1];omega
  have cert : (∏ q ∈ l.toFinset, q)*D^0 < 6*(∏ q ∈ l.toFinset, (q-1))*(D-1)^0 := by
    rw [List.prod_toFinset _ hl, List.prod_toFinset _ hl, List.map_id', pow_zero, pow_zero,
      mul_one, mul_one]
    exact hc.2
  exact (six_certificate D (by unfold D;omega) l.toFinset hm hs ho size cert).not_ge (euler115 hm he)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 9000000 in
private lemma rank115 {m : ℕ} (hm : 0 < m) (he : sigma 1 m = 6*m) (hr : m%6 = 1) :
    2696 ≤ m.primeFactors.card := by
  exact sieve115 hm he hr 12121
    [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,
      109,113,127,131,137,139,149,151] (by decide +kernel)
private lemma split115 {m : ℕ} (hm : 0 < m) :
    ∃ h t : ℕ, 0 < h ∧ Squarefree t ∧ h.Coprime t ∧ m = h * t ^ 2 ∧
      ∀ p ∈ h.primeFactors, h.factorization p ≠ 2 := by
  let S := m.primeFactors.filter fun p => m.factorization p = 2
  let t := ∏ p ∈ S, p
  have prime : ∀ p ∈ S, Nat.Prime p := fun _ hp =>
    Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
  have ht : t ≠ 0 := prod_ne_zero_iff.mpr fun p hp => (prime p hp).ne_zero
  have vt (p : ℕ) : t.factorization p = if p ∈ S then 1 else 0 := by
    unfold t
    rw [Nat.factorization_prod_apply (fun q hq => (prime q hq).ne_zero)]
    exact (sum_congr rfl fun q hq => by rw [(prime q hq).factorization,
      Finsupp.single_apply]).trans (sum_ite_eq' S p (fun _ => 1))
  have vd (p : ℕ) : (t ^ 2).factorization p = if p ∈ S then 2 else 0 := by
    rw [Nat.factorization_pow, Finsupp.smul_apply, vt]
    split <;> simp
  have hd : t ^ 2 ∣ m := by
    apply (Nat.factorization_le_iff_dvd (pow_ne_zero _ ht) hm.ne').mp
    intro p
    rw [vd]
    split
    · exact (mem_filter.mp ‹p ∈ S›).2.ge
    · exact Nat.zero_le _
  let h := m / t ^ 2
  have he : m = h * t ^ 2 := (Nat.div_mul_cancel hd).symm
  have hh : 0 < h := Nat.pos_of_dvd_of_pos (dvd_of_mul_right_eq _ he.symm) hm
  have vh (p : ℕ) : h.factorization p = if p ∈ S then 0 else m.factorization p := by
    unfold h
    rw [Nat.factorization_div hd, Finsupp.tsub_apply, vd]
    split
    · rw [(mem_filter.mp ‹p ∈ S›).2, Nat.sub_self]
    · exact Nat.sub_zero _
  refine ⟨h, t, hh, (Nat.squarefree_iff_factorization_le_one ht).mpr ?_, ?_, he, ?_⟩
  · intro p
    rw [vt]
    split <;> simp
  · apply Nat.Coprime.prod_right
    intro p hp
    apply Nat.Coprime.symm
    rw [(prime p hp).coprime_iff_not_dvd]
    intro hph
    have hz := (Nat.factorization_eq_zero_iff h p).mp ((vh p).trans (if_pos hp))
    exact hz.elim (· (prime p hp)) fun h' => h'.elim (· hph) hh.ne'
  · intro p hp
    have hpm := Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      (Nat.mem_primeFactors.mp hp).2.1.trans (dvd_of_mul_right_eq _ he.symm), hm.ne'⟩
    rw [vh]
    split
    · decide
    · exact fun h2 => ‹p ∉ S› (mem_filter.mpr ⟨hpm, h2⟩)
/-- Admit a weight whenever it is at most A times the running product.
The threshold at most squares at each admission. -/
private lemma product_threshold {ι : Type} (w : ι → ℕ) (A : ℕ) (s : Finset ι)
    (hw : ∀ i ∈ s, 0 < w i) (B : ℕ) (hb : 0 < B) :
    ∃ U, A*B ≤ U ∧ U ≤ (A*B)^(2^s.card) ∧
      A*B*∏ i ∈ s, (if w i ≤ U then w i else 1) ≤ U := by
  classical
  induction s using Finset.strongInductionOn generalizing B with
  | _ s ih =>
    by_cases h : ∃ i ∈ s, w i ≤ A*B
    · obtain ⟨i,hi,hi'⟩ := h
      have hwi := hw i hi
      obtain ⟨U,hU,hmax,hprod⟩ := ih (s.erase i) (erase_ssubset hi)
        (fun j hj => hw j (mem_of_mem_erase hj)) _ (Nat.mul_pos hb hwi)
      have hstep : A*B ≤ A*(B*w i) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hwi)
      refine ⟨U,hstep.trans hU,hmax.trans ?_,?_⟩
      · have hcard : s.card = (s.erase i).card + 1 := by
          rw [card_erase_of_mem hi];have := card_pos.mpr ⟨i,hi⟩;omega
        rw [hcard,pow_succ',pow_mul]
        exact Nat.pow_le_pow_left (by rw [← mul_assoc,sq];exact Nat.mul_le_mul_left _ hi') _
      · rw [← mul_prod_erase _ _ hi,if_pos (hi'.trans (hstep.trans hU)),← mul_assoc,mul_assoc A B]
        exact hprod
    · push Not at h
      refine ⟨A*B,le_rfl,Nat.le_self_pow (by positivity) _,?_⟩
      rw [prod_eq_one (fun i hi => if_neg (h i hi).not_ge),mul_one]
private lemma mc_block_ratio {p i : ℕ} (hp : Nat.Prime p) :
    0 < sigma 1 (p^i) ∧ p^i ≤ sigma 1 (p^i) ∧
    ((p^i : ℕ) : ℚ) / sigma 1 (p^i) - ((p-1 : ℕ) : ℚ) / p =
      1 / ((p : ℚ) * sigma 1 (p^i)) := by
  have hp0 := hp.pos
  have ha : p^i ≤ sigma 1 (p^i) := by
    rw [sigma_one_apply_prime_pow hp, sum_range_succ]
    exact Nat.le_add_left _ _
  have hs : 0 < sigma 1 (p^i) := lt_of_lt_of_le (pow_pos hp0 i) ha
  have hg : sigma 1 (p^i) * (p-1) + 1 = p^i * p := by
    rw [sigma_one_apply_prime_pow hp, ← pow_succ]
    simpa only [Nat.sub_add_cancel (show 1 ≤ p from hp0)] using geom_sum_mul_add (p-1) (i+1)
  have he : (sigma 1 (p^i) : ℚ) * ((p-1 : ℕ) : ℚ) + 1 = ((p^i : ℕ) : ℚ) * p := by
    exact_mod_cast hg
  refine ⟨hs, ha, ?_⟩
  field_simp
  linarith only [he]

private lemma mc_mul_error {x y a b e f : ℚ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) (hx : |x-a| ≤ e) (hb : |y-b| ≤ f) :
    |x*y-a*b| ≤ e+f := by
  calc
    |x*y-a*b| ≤ |x*y-a*y| + |a*y-a*b| := abs_sub_le _ _ _
    _ = |x-a| * y + a * |y-b| := by
      rw [← sub_mul, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg hy, abs_of_nonneg ha]
    _ ≤ e+f := add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hy').trans hx)
      ((mul_le_of_le_one_left (abs_nonneg _) ha').trans hb)

/-- Odd approximate numerator means that no limiting factor (p−1)/p was
used. The only remaining errors then all have the same sign. -/
private lemma merge_order {x y a b X Y A B : ℕ}
    (ha : 0 < a) (hA : 0 < A) (hy : 0 < y) (hY : 0 < Y)
    (hl : Odd x → a*y ≤ x*b ∧ (a*y=x*b → y=b))
    (hr : Odd X → A*Y ≤ X*B ∧ (A*Y=X*B → Y=B))
    (ho : Odd (x*X)) : (a*A)*(y*Y) ≤ (x*X)*(b*B) ∧
        ((a*A)*(y*Y)=(x*X)*(b*B) → y*Y=b*B) := by
  obtain ⟨h₁,e₁⟩ := hl (ho.of_dvd_nat (dvd_mul_right _ _))
  obtain ⟨h₂,e₂⟩ := hr (ho.of_dvd_nat (dvd_mul_left _ _))
  rw [mul_mul_mul_comm a A y Y,mul_mul_mul_comm x X b B]
  refine ⟨Nat.mul_le_mul h₁ h₂,fun he => ?_⟩
  have el : a*y=x*b := h₁.eq_or_lt.resolve_right fun h =>
    (Nat.mul_lt_mul_of_pos_right h (Nat.mul_pos hA hY)).not_ge
      (le_trans (Nat.mul_le_mul_left _ h₂) he.ge)
  have er : A*Y=X*B := by
    rw [← el] at he
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos ha hy) he
  rw [e₁ el,e₂ er]

private lemma super_local {p e U : ℕ} (hp : p.Prime) (ho : Odd p) (he : e ≠ 0) (hu : 0 < U) :
    ∃ x y : ℕ, 0 < y ∧ x ≤ y ∧ y ∣ p^e*sigma 1 (p^e) ∧
      y ≤ (if p ≤ U then p else 1)*(if sigma 1 (p^e) ≤ U then sigma 1 (p^e) else 1) ∧
      |(x:ℚ)/y - ((p^e:ℕ):ℚ)/sigma 1 (p^e)| ≤ 1/(U:ℚ) ∧
      (Odd x → p^e*y ≤ x*sigma 1 (p^e) ∧ (p^e*y=x*sigma 1 (p^e) → y=sigma 1 (p^e))) := by
  have hp0 := hp.pos
  obtain ⟨hsp,ha,heq⟩ := mc_block_ratio (i := e) hp
  by_cases h : sigma 1 (p^e) ≤ U
  · have h₁ : p ≤ U := (Nat.le_self_pow he p).trans (ha.trans h)
    refine ⟨p^e,_,hsp,ha,dvd_mul_left _ _,?_,?_,fun _ => ⟨le_rfl,fun _ => rfl⟩⟩
    · simp only [if_pos h₁,if_pos h];exact Nat.le_mul_of_pos_left _ hp0
    · rw [sub_self,abs_zero];positivity
  by_cases h₁ : p ≤ U
  · refine ⟨p-1,p,hp0,Nat.sub_le _ _,dvd_mul_of_dvd_left (dvd_pow_self _ he) _,by simp [h,h₁],?_,?_⟩
    · rw [abs_sub_comm,heq,abs_of_nonneg (by positivity)]
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact_mod_cast (le_of_not_ge h).trans (Nat.le_mul_of_pos_left _ hp0)
    · intro heven
      rw [Nat.odd_iff] at ho heven
      omega
  refine ⟨1,1,Nat.one_pos,le_rfl,one_dvd _,by simp [h,h₁],?_,?_⟩
  · have hle : ((p^e:ℕ):ℚ)/sigma 1 (p^e) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by exact_mod_cast ha)
    rw [Nat.cast_one,div_one,abs_of_nonneg (sub_nonneg.mpr hle)]
    have hdiff : (1:ℚ) - ((p-1:ℕ):ℚ)/p = 1/p := by
      rw [Nat.cast_sub hp0,Nat.cast_one];field_simp;ring
    have hn : (0:ℚ) ≤ 1/((p:ℚ)*sigma 1 (p^e)) := by positivity
    exact le_trans (by linarith only [heq,hdiff,hn] : _ ≤ (1:ℚ)/p)
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast le_of_not_ge h₁))
  · intro _
    rw [mul_one,one_mul]
    refine ⟨ha,fun heq => False.elim ?_⟩
    rw [sigma_one_apply_prime_pow hp,sum_range_succ] at heq
    have h1 : 1 ≤ ∑ i ∈ range e, p^i := by
      simpa using single_le_sum (f:=fun i => p^i) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr (Nat.pos_of_ne_zero he))
    omega
private lemma super_product {m U : ℕ} (hm : 0 < m) (ho : Odd m) (hu : 0 < U) :
    ∃ X Y : ℕ, 0 < Y ∧ X ≤ Y ∧ Y ∣ m*sigma 1 m ∧ Y ≤ ∏ p ∈ m.primeFactors,
      (if p ≤ U then p else 1)*(if sigma 1 (p^m.factorization p) ≤ U then sigma 1 (p^m.factorization p) else 1) ∧
      |(X:ℚ)/Y - (m:ℚ)/sigma 1 m| ≤ (m.primeFactors.card:ℚ)/U ∧
      (Odd X → m*Y ≤ X*sigma 1 m ∧ (m*Y=X*sigma 1 m → Y=sigma 1 m)) := by
  have hsprod : (∏ p ∈ m.primeFactors, sigma 1 (p^m.factorization p)) = sigma 1 m :=
    (isMultiplicative_sigma.multiplicative_factorization (sigma 1) hm.ne').symm
  have hall (s : Finset ℕ) (hsub : s ⊆ m.primeFactors) :
      let a := ∏ p ∈ s, p^m.factorization p
      let b := ∏ p ∈ s, sigma 1 (p^m.factorization p)
      ∃ X Y : ℕ, 0 < Y ∧ X ≤ Y ∧ Y ∣ a*b ∧ Y ≤ ∏ p ∈ s,
        (if p ≤ U then p else 1)*(if sigma 1 (p^m.factorization p) ≤ U then sigma 1 (p^m.factorization p) else 1) ∧
        |(X:ℚ)/Y - (a:ℚ)/b| ≤ (s.card:ℚ)/U ∧
        (Odd X → a*Y ≤ X*b ∧ (a*Y=X*b → Y=b)) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,1,by simp⟩
    | @insert p s hps ih =>
      have hp := hsub (mem_insert_self _ _)
      have hp' := Nat.prime_of_mem_primeFactors hp
      have he : m.factorization p ≠ 0 := Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
      obtain ⟨x,y,hy,hxy,hdy,hwy,herr,hord⟩ := super_local hp' (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)) he hu
      obtain ⟨X,Y,hY,hXY,hdY,hwY,hErr,hOrd⟩ := ih (fun q hq => hsub (mem_insert_of_mem hq))
      refine ⟨x*X,y*Y,Nat.mul_pos hy hY,Nat.mul_le_mul hxy hXY,?_,?_,?_,?_⟩
      · rw [prod_insert hps,prod_insert hps,mul_mul_mul_comm (p^_)]
        exact mul_dvd_mul hdy hdY
      · rw [prod_insert hps]; exact Nat.mul_le_mul hwy hwY
      · simp only [prod_insert hps,card_insert_of_notMem hps,Nat.cast_mul,mul_div_mul_comm,
          Nat.cast_add,Nat.cast_one,add_div]
        obtain ⟨hsp,ha,_⟩ := mc_block_ratio (i := m.factorization p) hp'
        rw [add_comm]
        exact mc_mul_error (by positivity) ((div_le_one (by positivity)).mpr (by exact_mod_cast ha))
          (by positivity) ((div_le_one (by positivity)).mpr (by exact_mod_cast hXY)) herr hErr
      · rw [prod_insert hps,prod_insert hps]
        exact merge_order (pow_pos hp'.pos _) (prod_pos fun q hq => pow_pos
          (Nat.prime_of_mem_primeFactors (hsub (mem_insert_of_mem hq))).pos _) hy hY hord hOrd
  have h := hall m.primeFactors (Subset.refl _)
  have hmp : (∏ p ∈ m.primeFactors, p^m.factorization p) = m := Nat.prod_factorization_pow_eq_self hm.ne'
  rw [hmp,hsprod] at h
  exact h
-- Adapted from the integral forcing argument of @para1lel (#276023).
private lemma fixed_force92 {a b x y k U D M : ℕ} (hM : 0 < M) (ho : Odd a) (he : M*b=D*a)
    (hD : 0<D) (hy : 0 < y) (hd : y ∣ a*b) (hden : (D*k+1)*y ≤ U)
    (hgap : |(x:ℚ)/y - (a:ℚ)/b| ≤ (k:ℚ)/U)
    (hord : Odd x → a*y ≤ x*b ∧ (a*y=x*b → y=b)) : b ≤ U := by
  have hu : 0 < U := lt_of_lt_of_le (by positivity) hden
  have hb : 0 < b := Nat.pos_of_ne_zero fun h =>
    (Nat.mul_pos hD ho.pos).ne (by rw [← he,h,mul_zero])
  have hex : (a:ℚ)/b = (M:ℚ)/D := by
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    exact_mod_cast (show a*D=M*b by rw [he,mul_comm])
  rw [hex] at hgap
  have hs : |(D:ℚ)*x-M*y| < 1 := by
    rw [show (D:ℚ)*x-M*y=((x:ℚ)/y-M/D)*(D*y) by field_simp,abs_mul,
      abs_of_pos (by positivity : (0:ℚ)<D*y)]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hgap (by positivity))
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity),one_mul]
    exact_mod_cast (show k*(D*y)<U by nlinarith only [hden,hy])
  obtain ⟨hl,hr⟩ := abs_lt.mp hs
  have h₁ : D*x < M*y+1 := by exact_mod_cast (show (D:ℚ)*x<M*y+1 by linarith)
  have h₂ : M*y < D*x+1 := by exact_mod_cast (show (M:ℚ)*y<D*x+1 by linarith)
  have hxy : M*y=D*x := by omega
  have hx : Odd x := by
    have hd' := Nat.mul_dvd_mul_left M hd
    rw [hxy,mul_left_comm M a,he,mul_left_comm a D] at hd'
    exact (ho.mul ho).of_dvd_nat ((Nat.mul_dvd_mul_iff_left hD).mp hd')
  have hab : a*y=x*b := by
    apply Nat.eq_of_mul_eq_mul_left hM
    rw [mul_left_comm M a,hxy,mul_left_comm M x,he,mul_left_comm a D,mul_left_comm x D,mul_comm a x]
  have hyb := (hord hx).2 hab
  exact hyb ▸ (Nat.le_mul_of_pos_left y (by omega : 0 < D*k+1)).trans hden

private lemma fixed92 {m A K M : ℕ} (ho : Odd m) (ha : 0<A) (hk : 0<K) (hm : Odd M)
    (he : M*sigma 1 m=K*A*m) :
    sigma 1 m ≤ (K*A*m.primeFactors.card+1)^(2^(m.primeFactors.card*2)) := by
  let w (i : ℕ × Bool) := if i.2 then sigma 1 (i.1^m.factorization i.1) else i.1
  have hw (i : ℕ × Bool) (hi : i ∈ m.primeFactors ×ˢ (univ : Finset Bool)) : 0 < w i := by
    have hp := Nat.prime_of_mem_primeFactors (mem_product.mp hi).1
    unfold w
    split
    · exact (mc_block_ratio hp).1
    · exact hp.pos
  obtain ⟨U,hU,hmax,hprod⟩ := product_threshold _ (K*A*m.primeFactors.card+1) _ hw 1 Nat.one_pos
  rw [mul_one,card_product,show (univ : Finset Bool).card=2 by decide] at hmax
  obtain ⟨x,y,hy,_,hdy,hwy,hg,hord⟩ := super_product ho.pos ho
    (lt_of_lt_of_le (by positivity) hU)
  rw [mul_one,prod_product] at hprod
  simp only [Fintype.prod_bool,w,if_true,if_false,Bool.false_eq_true] at hprod
  apply le_trans _ hmax
  refine fixed_force92 hm.pos ho he (Nat.mul_pos hk ha) hy hdy ?_ hg hord
  apply le_trans _ hprod
  exact Nat.mul_le_mul_left _ (hwy.trans (le_of_eq (prod_congr rfl (fun _ _ => mul_comm _ _))))
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/DescartesNumber.descartes_cubeFree_not_dvd_three_primeFactors_gt_million.lean#L30-L53 (via LTS Wiki)
private theorem cyclotomic_prime_mod_three {p q : ℕ} (hq : q.Prime)
    (h : q ∣ p ^ 2 + p + 1) : q = 3 ∨ q % 3 = 1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hz : (p : ZMod q) ^ 2 + p + 1 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ q).mpr h
  by_cases h1 : (p : ZMod q) = 1
  · left
    have hz3 : (3 : ZMod q) = 0 := by norm_num [h1] at hz ⊢; exact hz
    have hd := (ZMod.natCast_eq_zero_iff 3 q).mp (by exact_mod_cast hz3)
    exact (Nat.prime_three.eq_one_or_self_of_dvd q hd).resolve_left hq.ne_one
  · right
    have hpow : (p : ZMod q) ^ 3 = 1 := by
      linear_combination ((p : ZMod q) - 1) * hz
    have hp0 : (p : ZMod q) ≠ 0 := by
      intro hz0
      simp [hz0] at hz
    have ho := orderOf_dvd_of_pow_eq_one hpow
    have ho3 := (Nat.prime_three.eq_one_or_self_of_dvd _ ho).resolve_left
      (orderOf_eq_one_iff.not.mpr h1)
    have hd := ZMod.orderOf_dvd_card_sub_one hp0
    rw [ho3] at hd
    rw [Nat.dvd_iff_mod_eq_zero] at hd
    have hq2 := hq.two_le
    omega

private lemma phi_product (S : Finset ℕ) (hs : ∀ q ∈ S, q.Prime) :
    sigma 1 ((∏ q ∈ S, q)^2) = ∏ q ∈ S, (q^2+q+1) := by
  rw [← Finset.prod_pow, isMultiplicative_sigma.map_prod]
  · refine Finset.prod_congr rfl fun q hq => ?_
    rw [sigma_one_apply_prime_pow (hs q hq)]
    simp [Finset.sum_range_succ]; ring
  · intro p hp q hq hpq
    exact (((Nat.coprime_primes (hs p hp) (hs q hq)).mpr hpq).pow_left 2).pow_right 2

private lemma inert_coprime (B S : Finset ℕ) (hb : ∀ q ∈ B, q.Prime ∧ q%3 = 2) :
    ((∏ q ∈ B, q)^2).Coprime (∏ q ∈ S, (q^2+q+1)) := by
  apply Nat.Coprime.pow_left
  refine Nat.coprime_prod_left_iff.mpr fun q hq => Nat.coprime_prod_right_iff.mpr fun r _ => ?_
  obtain ⟨hprime, hres⟩ := hb q hq
  apply hprime.coprime_iff_not_dvd.mpr
  intro hd
  have := cyclotomic_prime_mod_three hprime hd
  omega

-- Based on @para1lel (#270161, #269578) and @dk8827 (via LTS Wiki #19566).
private lemma strip_divides {x N y : ℕ} (hn : 0 < N) :
    x / Nat.gcd x N ∣ y ↔ x ∣ N*y := by
  let g := Nat.gcd x N
  have hg : 0 < g := Nat.gcd_pos_of_pos_right x hn
  have dx : g ∣ x := Nat.gcd_dvd_left _ _
  have dn : g ∣ N := Nat.gcd_dvd_right _ _
  have hc := Nat.coprime_div_gcd_div_gcd hg
  have h : x ∣ N*y ↔ x/g ∣ N/g*y := by
    conv_rhs => rw [← Nat.mul_dvd_mul_iff_left hg, ← mul_assoc, Nat.mul_div_cancel' dx, Nat.mul_div_cancel' dn]
  exact h.trans (Iff.intro hc.dvd_of_dvd_mul_left (fun d => dvd_mul_of_dvd_right d _)) |>.symm

-- With no 3 in N, no prime on the simple square side can divide any
-- cyclotomic factor from that side. Thus one gcd already extracts it.
private lemma free105 {t C N : ℕ} (ht : Squarefree t) (h3 : ¬3 ∣ t) (hn : 0<N)
    (hN : ¬3 ∣ N) (he : C*sigma 1 (t^2)=N*t^2) :
    t^2=C/Nat.gcd C N ∧ ∀ q ∈ t.primeFactors, q%3=2 := by
  have hp := phi_product t.primeFactors (fun _ hq => Nat.prime_of_mem_primeFactors hq)
  rw [Nat.prod_primeFactors_of_squarefree ht] at hp
  have hb (q) (hq : q ∈ t.primeFactors) : q.Prime ∧ q%3=2 := by
    obtain ⟨hq',hd,_⟩ := Nat.mem_primeFactors.mp hq
    refine ⟨hq',?_⟩
    have h0 : ¬ q%3=0 := fun hz => h3 ((Nat.dvd_iff_mod_eq_zero.mpr hz).trans hd)
    by_contra hne
    have h1 : q%3=1 := by omega
    have hdiv : 3 ∣ q^2+q+1 := by rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.add_mod (q^2),Nat.pow_mod,h1]
    have hsum : 3 ∣ sigma 1 (t^2) := hp.symm ▸ hdiv.trans (dvd_prod_of_mem (fun r => r^2+r+1) hq)
    have hx := dvd_mul_of_dvd_right hsum C
    rw [he] at hx
    exact h3 (Nat.prime_three.dvd_of_dvd_pow ((Nat.prime_three.dvd_mul.mp hx).resolve_left hN))
  have hc := inert_coprime t.primeFactors t.primeFactors hb
  rw [Nat.prod_primeFactors_of_squarefree ht,← hp] at hc
  refine ⟨?_,fun q hq => (hb q hq).2⟩
  apply Nat.dvd_antisymm
  · apply hc.dvd_of_dvd_mul_right
    rw [← Nat.mul_dvd_mul_iff_left (Nat.gcd_pos_of_pos_right C hn),← mul_assoc,
      Nat.mul_div_cancel' (Nat.gcd_dvd_left C N),he]
    exact Nat.mul_dvd_mul (Nat.gcd_dvd_right C N) (dvd_refl _)
  · apply (strip_divides hn).mpr
    rw [← he]
    exact dvd_mul_right _ _

private lemma two115 {t C N : ℕ} (hs : Squarefree t) (h3 : ¬ 3 ∣ t) (hn : 0 < N)
    (hn3 : ¬ 9 ∣ N) (he : C*sigma 1 (t^2) = N*t^2) :
    let f := fun x : ℕ => ∏ p ∈ ((C*sigma 1 (x^2)) / Nat.gcd (C*sigma 1 (x^2)) N).primeFactors, p
    f (f 1) = t := by
  let g := fun z : ℕ => z / Nat.gcd z N
  have step {x y : ℕ} (h : x*y = N*t^2) : g x ∣ t^2 ∧ t^2 ∣ g x * y := by
    refine ⟨(strip_divides hn).mpr (h ▸ dvd_mul_right x y), ?_⟩
    apply Nat.dvd_of_mul_dvd_mul_left hn
    rw [← h, ← mul_assoc]
    exact Nat.mul_dvd_mul_right ((strip_divides hn).mp (dvd_refl _)) _
  have hφ {x : ℕ} (hx : Squarefree x) :
      sigma 1 (x^2) = ∏ r ∈ x.primeFactors, (r^2+r+1) := by
    simpa only [Nat.prod_primeFactors_of_squarefree hx] using
      phi_product x.primeFactors (fun _ hr => Nat.prime_of_mem_primeFactors hr)
  have split {p : ℕ} (hp : p.Prime) (hd : p ∣ t) (h : p ∣ sigma 1 (t^2)) :
      3 ∣ p^2+p+1 := by
    rw [hφ hs] at h
    obtain ⟨_, _, hr⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
    have hp3 := (cyclotomic_prime_mod_three hp hr).resolve_left (fun e => h3 (e ▸ hd))
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.add_mod (p^2), Nat.pow_mod, hp3]
  have ht2 := pow_ne_zero 2 hs.ne_zero
  have sub {x : ℕ} (h : g x ∣ t^2) : (g x).primeFactors ⊆ t.primeFactors := by
    simpa only [Nat.primeFactors_pow t (by decide : 2 ≠ 0)] using Nat.primeFactors_mono h ht2
  obtain ⟨d₁, h₁⟩ := step he
  let a := ∏ p ∈ (g C).primeFactors, p
  have da : a ∣ t := (Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) (sub d₁)).trans
    (dvd_of_eq (Nat.prod_primeFactors_of_squarefree hs))
  obtain ⟨s, ht⟩ := (show ∃ s, t = a*s from da)
  have has : Squarefree (a*s) := ht ▸ hs
  have hc := Nat.coprime_of_squarefree_mul has
  have hσ : sigma 1 (t^2) = sigma 1 (a^2) * sigma 1 (s^2) := by
    rw [ht, mul_pow, isMultiplicative_sigma.map_mul_of_coprime ((hc.pow_left 2).pow_right 2)]
  have he' := he
  rw [hσ, ← mul_assoc] at he'
  obtain ⟨d₂, h₂⟩ := step he'
  dsimp only
  rw [one_pow, isMultiplicative_sigma.map_one, mul_one]
  change (∏ p ∈ (g (C*sigma 1 (a^2))).primeFactors, p) = t
  refine Eq.trans ?_ (Nat.prod_primeFactors_of_squarefree hs)
  refine Finset.prod_congr (Finset.Subset.antisymm (sub d₂) ?_) (fun _ _ => rfl)
  intro p hpt
  have hp := Nat.prime_of_mem_primeFactors hpt
  have dp := Nat.dvd_of_mem_primeFactors hpt
  refine Nat.mem_primeFactors.mpr ⟨hp, ?_, ne_zero_of_dvd_ne_zero ht2 d₂⟩
  by_contra hmiss
  have dtt : t ∣ t^2 := dvd_pow_self _ (by decide)
  have hps := (hp.dvd_mul.mp (dp.trans (dtt.trans h₂))).resolve_left hmiss
  have hp3 := split hp dp (hps.trans (by rw [hσ]; exact dvd_mul_left _ _))
  rw [hφ has.of_mul_right] at hps
  obtain ⟨q, hqs, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hps
  have hne : p ≠ q := by
    rintro rfl
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right (Nat.dvd_add (dvd_pow_self p
      (by decide : 2 ≠ 0)) (dvd_refl p))).mpr hpq)
  have hq := Nat.prime_of_mem_primeFactors hqs
  have dq := Nat.dvd_of_mem_primeFactors hqs
  have dqt : q ∣ t := dq.trans (by rw [ht]; exact dvd_mul_left _ _)
  have hqmiss : ¬ q ∣ g C := by
    intro h
    have dqa : q ∣ a := Finset.dvd_prod_of_mem (fun r : ℕ => r)
      (Nat.mem_primeFactors.mpr ⟨hq, h, ne_zero_of_dvd_ne_zero ht2 d₁⟩)
    exact hq.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd dqa dq)
  have hq3 := split hq dqt ((hq.dvd_mul.mp (dqt.trans (dtt.trans h₁))).resolve_left hqmiss)
  have h9 : 9 ∣ sigma 1 (t^2) := by
    rw [hφ hs]
    have pair : ({p, q} : Finset ℕ) ⊆ t.primeFactors := by
      exact Finset.insert_subset_iff.mpr ⟨hpt, Finset.singleton_subset_iff.mpr
        (Nat.mem_primeFactors.mpr ⟨hq, dqt, hs.ne_zero⟩)⟩
    refine dvd_trans ?_ (Finset.prod_dvd_prod_of_subset _ _ (fun r : ℕ => r^2+r+1) pair)
    rw [Finset.prod_pair hne]
    exact Nat.mul_dvd_mul hp3 hq3
  apply hn3
  have hcop : Nat.Coprime 9 (t^2) := ((Nat.prime_three.coprime_iff_not_dvd.mpr h3).pow_left 2).pow_right 2
  exact hcop.dvd_of_dvd_mul_right (he ▸ dvd_mul_of_dvd_right h9 C)
/-- The unique factor of three comes from the part without exact squares.
A single quotient and square root recover all exact squares. -/
def H1 : Prop := ∀ k : ℕ, 2696 ≤ k → ∀ h : ℕ, 0 < h → h%6 = 1 →
    h ≤ (6*k+1)^(2^(2*k)) → (∀ p ∈ h.primeFactors, h.factorization p ≠ 2) →
    3 ∣ sigma 1 h →
    let C := sigma 1 h / 3
    let t := Nat.sqrt (C / Nat.gcd C (2*h))
    Squarefree t → h.Coprime t → (∀ p ∈ t.primeFactors, p%3=2) →
      (h*t^2).primeFactors.card = k → C*sigma 1 (t^2) ≠ 2*h*t^2

/-- The factor of three comes from a square block. Two prime-support products suffice. -/
def H2 : Prop := ∀ k : ℕ, 2696 ≤ k → ∀ h : ℕ, 0 < h → h%6 = 1 →
    h ≤ (6*k+1)^(2^(2*k)) → (∀ p ∈ h.primeFactors, h.factorization p ≠ 2) →
    ¬ 3 ∣ sigma 1 h →
    let f := fun x : ℕ => ∏ p ∈ ((sigma 1 h*sigma 1 (x^2)) /
      Nat.gcd (sigma 1 h*sigma 1 (x^2)) (6*h)).primeFactors, p
    let t := f (f 1)
    Squarefree t → h.Coprime t → 3 ∣ sigma 1 (t^2) →
      (h*t^2).primeFactors.card = k → sigma 1 h*sigma 1 (t^2) ≠ 6*h*t^2

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_oeis_a351458_R1_H2_R1.H1 := by
  intro h₁ h₂ m hm he hr
  have hs : sigma 1 m = 6*m := by rw [sigma_one_apply];exact he
  have hk := rank115 hm hs hr
  have ho : Odd m := Nat.odd_iff.mpr (by omega)
  have hf := fixed92 ho (by decide : 0 < 1) (by decide : 0 < 6)
    (by decide : Odd 1) (by simpa using hs)
  rw [mul_one,mul_comm m.primeFactors.card 2] at hf
  obtain ⟨h,t,hh,ht,hc,rfl,hcore⟩ := split115 hm
  have h3 : ¬ 3 ∣ h*t^2 := by omega
  have h3t : ¬ 3 ∣ t := fun d => h3 (dvd_mul_of_dvd_right (d.trans (dvd_pow_self _ two_ne_zero)) _)
  have h3h : ¬ 3 ∣ h := fun d => h3 (dvd_mul_of_dvd_left d _)
  have hrh : h%6 = 1 := by
    rw [Nat.mul_mod, Nat.pow_mod] at hr
    have : t%6 < 6 := Nat.mod_lt _ (by decide)
    interval_cases (t%6) <;> norm_num at hr <;> omega
  have hb : h ≤ (6*(h*t^2).primeFactors.card+1)^(2^(2*(h*t^2).primeFactors.card)) := by
    refine le_trans ?_ hf
    rw [hs]
    exact Nat.le_of_dvd (by positivity) (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  rw [isMultiplicative_sigma.map_mul_of_coprime (hc.pow_right 2),← mul_assoc] at hs
  by_cases hd : 3 ∣ sigma 1 h
  · let C := sigma 1 h / 3
    have eq : C*sigma 1 (t^2) = 2*h*t^2 := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
      rw [← mul_assoc, show 3*C=sigma 1 h from Nat.mul_div_cancel' hd,hs];ring
    have hn : ¬ 3 ∣ 2*h := fun d => h3h ((Nat.prime_three.dvd_mul.mp d).resolve_left (by decide))
    obtain ⟨heq,hres⟩ := free105 ht h3t (by positivity) hn eq
    have root : Nat.sqrt (C/Nat.gcd C (2*h)) = t := by rw [← heq,sq,Nat.sqrt_eq]
    have htest := h₁ _ hk h hh hrh hb hcore hd
    dsimp only at htest
    unfold C at root
    rw [root] at htest
    exact htest ht hc hres rfl eq
  · have hn : ¬ 9 ∣ 6*h := by omega
    have heq := two115 ht h3t (by positivity) hn hs
    have hd' : 3 ∣ sigma 1 (t^2) := by
      apply (Nat.prime_three.dvd_mul.mp (show 3 ∣ sigma 1 h*sigma 1 (t^2) from by
        rw [hs];exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _)).resolve_left hd
    have htest := h₂ _ hk h hh hrh hb hcore hd
    dsimp only at heq htest
    rw [heq] at htest
    exact htest ht hc hd' rfl hs

end OMA.R_oeis_a351458_R1_H2_R1_H1_R1
