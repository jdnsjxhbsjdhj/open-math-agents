import OMAReductions.R_oeis_a343480_R1

-- Reduction oeis-a343480.R1.H2.R1 of step oeis-a343480.R1.H2
-- Credit: @erubboli

/-!
Fixed-slice lower bounds suffice for the multiplicity-counting half of
A343480. We follow the two valuation families of Esparza and Gehring,
<https://arxiv.org/abs/1810.08679>, §3 and equation (4.3).

For this one-sided target we do not need an error term uniform in the
valuations, nor an estimate for the discarded tail. Fix a finite rectangle
first. Exact factorization makes the slices disjoint, and their weights
sum in the limit to the desired half of the singular series. Both pointwise
prime-triple lower bounds are hypotheses, not results claimed here.
-/

namespace OMA.R_oeis_a343480_R1_H2_R1

open OMA.S_oeis_a343480 Filter Finset
open scoped Topology

/-- The branch in which p−1 is exactly divisible by 2. -/
def H1 : Prop := ∀ (i j : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ x : ℕ in atTop,
    (singularSeries-ε)/12 * (1/2)^i * (1/3)^j ≤
    normalizedCount (fun p => p.Prime ∧ ∃ q r : ℕ, q.Prime ∧ 3 < q ∧ r.Prime ∧ 3 < r ∧
      p-1 = 2^1*r ∧ p+1 = 2^(i+2)*3^(j+1)*q) x

/-- The branch in which p+1 is exactly divisible by 2. -/
def H2 : Prop := ∀ (i j : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ x : ℕ in atTop,
    (singularSeries-ε)/12 * (1/2)^i * (1/3)^j ≤
    normalizedCount (fun p => p.Prime ∧ ∃ q r : ℕ, q.Prime ∧ 3 < q ∧ r.Prime ∧ 3 < r ∧
      p-1 = 2^(i+2)*r ∧ p+1 = 2^1*3^(j+1)*q) x

lemma filtered_mul (d a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    ((a*b).primeFactorsList.filter fun p => d < p).length =
      (a.primeFactorsList.filter fun p => d < p).length +
      (b.primeFactorsList.filter fun p => d < p).length := by
  have h := ((Nat.perm_primeFactorsList_mul ha hb).filter (fun p => decide (d < p))).length_eq
  simpa only [List.filter_append,List.length_append] using h

lemma good_slice {p q r a b j : ℕ} (hp : p.Prime) (hq : q.Prime) (hq3 : 3 < q)
    (hr : r.Prime) (hr3 : 3 < r) (hm : p-1 = 2^a*r) (hn : p+1 = 2^b*3^(j+1)*q) :
    GoodWithMultiplicity p ∧ (p-1).factorization 2 = a ∧
    (p+1).factorization 2 = b ∧ (p+1).factorization 3 = j+1 := by
  have hd : 3 ∣ p+1 := by
    rw [hn]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _) _
  have hq2 : q ≠ 2 := by omega
  have hq3' : q ≠ 3 := by omega
  have hr2 : r ≠ 2 := by omega
  refine ⟨⟨hp,by omega,?_,?_⟩,?_,?_,?_⟩
  · rw [hm,filtered_mul _ _ _ (by positivity) hr.ne_zero]
    simp [Nat.prime_two.primeFactorsList_pow,Nat.primeFactorsList_prime hr,
      show 2 < r by omega]
  · rw [hn,filtered_mul _ _ _ (by positivity) hq.ne_zero,
      filtered_mul _ _ _ (by positivity) (by positivity)]
    simp [Nat.prime_two.primeFactorsList_pow,Nat.prime_three.primeFactorsList_pow,
      Nat.primeFactorsList_prime hq,hq3]
  · rw [hm,Nat.factorization_mul (by positivity) hr.ne_zero]
    simp [Nat.prime_two.factorization_pow,hr.factorization,hr2]
  · rw [hn,Nat.factorization_mul (by positivity) hq.ne_zero,
      Nat.factorization_mul (by positivity) (by positivity)]
    simp [Nat.prime_two.factorization_pow,Nat.prime_three.factorization_pow,
      hq.factorization,hq2]
  · rw [hn,Nat.factorization_mul (by positivity) hq.ne_zero,
      Nat.factorization_mul (by positivity) (by positivity)]
    simp [Nat.prime_two.factorization_pow,Nat.prime_three.factorization_pow,
      hq.factorization,hq3']

lemma disjoint_count {ι : Type} (I : Finset ι) (F : ι → ℕ → Prop) (G : ℕ → Prop)
    (inc : ∀ i p, F i p → G p) (uniq : ∀ i j p, F i p → F j p → i = j) (x : ℕ) :
    ∑ i ∈ I, normalizedCount (F i) x ≤ normalizedCount G x := by
  classical
  let A (i : ι) := (range (x+1)).filter (F i)
  have dis : (I : Set ι).PairwiseDisjoint A := by
    intro i _ j _ ne
    exact Finset.disjoint_left.mpr fun p hi hj =>
      ne (uniq i j p (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  have sub : I.biUnion A ⊆ (range (x+1)).filter G := by
    intro p hp
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1,inc i p (mem_filter.mp hi).2⟩
  have hc := card_le_card sub
  rw [card_biUnion dis] at hc
  unfold normalizedCount
  rw [← sum_div,← sum_mul,← Nat.cast_sum]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (pow_nonneg (Real.log_natCast_nonneg x) 3))
    (Nat.cast_nonneg _)

lemma total (S : ℝ) : Tendsto (fun m : ℕ =>
    ∑ z ∈ (univ : Finset Bool) ×ˢ (range m ×ˢ range m),
      S/12 * (1/2)^z.2.1 * (1/3)^z.2.2) atTop (𝓝 (S/2)) := by
  have h := ((tendsto_const_nhds (x := 2*(S/12))).mul
    (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).tendsto_sum_nat).mul
    (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num)).tendsto_sum_nat
  convert h using 1
  · funext m
    simp only [sum_product,Fintype.sum_bool,← mul_sum,← sum_mul]
    ring
  · congr 1
    ring

theorem main : H1 → H2 → OMA.R_oeis_a343480_R1.H2 := by
  classical
  intro h₁ h₂ k
  let ε : ℝ := 1 / ((k+1:ℕ):ℝ)
  have he : 0 < ε := by unfold ε; positivity
  let S := singularSeries - ε
  let F (z : Bool × ℕ × ℕ) (p : ℕ) := p.Prime ∧ ∃ q r : ℕ,
    q.Prime ∧ 3 < q ∧ r.Prime ∧ 3 < r ∧
    p-1 = 2^(if z.1 then 1 else z.2.1+2)*r ∧
    p+1 = 2^(if z.1 then z.2.1+2 else 1)*3^(z.2.2+1)*q
  have classify (z : Bool × ℕ × ℕ) (p : ℕ) (h : F z p) :
      GoodWithMultiplicity p ∧ (p-1).factorization 2 = (if z.1 then 1 else z.2.1+2) ∧
      (p+1).factorization 2 = (if z.1 then z.2.1+2 else 1) ∧ (p+1).factorization 3 = z.2.2+1 := by
    obtain ⟨hp,q,r,hq,hq3,hr,hr3,hm,hn⟩ := h
    exact good_slice hp hq hq3 hr hr3 hm hn
  have unique : ∀ z w p, F z p → F w p → z = w := by
    rintro ⟨b,i,j⟩ ⟨c,l,m⟩ p hz hw
    obtain ⟨_,h₃,h₄,h₅⟩ := classify _ _ hz
    obtain ⟨_,h₆,h₇,h₈⟩ := classify _ _ hw
    cases b <;> cases c <;> simp at h₃ h₄ h₅ h₆ h₇ h₈ ⊢ <;> omega
  let weight (z : Bool × ℕ × ℕ) := S/12 * (1/2)^z.2.1 * (1/3)^z.2.2
  have point (z : Bool × ℕ × ℕ) : ∀ᶠ x : ℕ in atTop, weight z ≤ normalizedCount (F z) x := by
    rcases z with ⟨b,i,j⟩
    cases b
    · exact h₂ i j ε he
    · exact h₁ i j ε he
  have gap : singularSeries/2 - ε < S/2 := by unfold S; linarith
  obtain ⟨m,hm⟩ := ((total S).eventually (lt_mem_nhds gap)).exists
  let I := (univ : Finset Bool) ×ˢ (range m ×ˢ range m)
  have bound : singularSeries/2 - ε ≤ ∑ z ∈ I, weight z := le_of_lt hm
  apply eventually_atTop.mp
  have hall : ∀ᶠ x : ℕ in atTop, ∀ z ∈ I, weight z ≤ normalizedCount (F z) x :=
    (eventually_all_finset I).mpr (fun z _ => point z)
  filter_upwards [hall] with x hx
  exact bound.trans ((sum_le_sum hx).trans
    (disjoint_count I F GoodWithMultiplicity (fun i p h => (classify i p h).1) unique x))

end OMA.R_oeis_a343480_R1_H2_R1
