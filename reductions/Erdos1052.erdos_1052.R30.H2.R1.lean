import OMAReductions.R_Erdos1052_erdos_1052_R30

namespace OMA.R_Erdos1052_erdos_1052_R30_H2_R1

open Finset OMA.R_Erdos1052_erdos_1052_R30


/-- Fixed length products have a gap above one half. This follows by
induction on length, splitting off the smallest denominator if bounded
and using convergence to one otherwise. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ b : ℕ, ∀ (s : Finset ℕ) (f : ℕ → ℕ),
    s.card ≤ k → 1 / 2 < ∏ i ∈ s, (((f i) : ℝ) / (1 + (f i))) →
    1 / 2 + 1 / ((b : ℝ) + 1) ≤ ∏ i ∈ s, (((f i) : ℝ) / (1 + (f i)))

/-- Only count full prime powers up to the square of the valuation budget.
There is no restriction on the number above this threshold. -/
def H2 : Prop :=
  ∃ k : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ padicValNat 2 n →
    (n.primeFactors.filter (fun p => p ^ n.factorization p ≤
      (padicValNat 2 n + 2) ^ 2)).card ≤ k

lemma bounds (q : ℕ) : 0 ≤ ((q : ℝ) / (1 + q)) ∧ ((q : ℝ) / (1 + q)) < 1 := by
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩

lemma loss (s : Finset ℕ) (f : ℕ → ℕ) (m : ℕ)
    (h : ∀ i ∈ s, m ^ 2 < f i) :
    (1 - ∏ i ∈ s, (((f i) : ℝ) / (1 + (f i)))) * (m : ℝ) ^ 2 ≤ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hq : (m : ℝ) ^ 2 < f i := by exact_mod_cast h i (mem_insert_self _ _)
    have hl : (1 - (((f i) : ℝ) / (1 + (f i)))) * (m : ℝ) ^ 2 ≤ 1 := by
      field_simp
      linarith
    have hu : ∏ j ∈ s, (((f j) : ℝ) / (1 + (f j))) ≤ 1 :=
      prod_le_one (fun j _ => (bounds _).1) (fun j _ => (bounds _).2.le)
    rw [prod_insert hi, card_insert_of_notMem hi]
    push_cast
    have hp := mul_nonneg (mul_nonneg (sub_nonneg.mpr (bounds (f i)).2.le)
      (sub_nonneg.mpr hu)) (sq_nonneg (m : ℝ))
    linarith [ih (fun j hj => h j (mem_insert_of_mem hj))]

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R30.H2 := by
  rintro gap ⟨k, sparse⟩
  obtain ⟨b, hb⟩ := gap k
  have hf := (Set.finite_Iic k).biUnion fun j _ => finite_card_primeFactors j
  obtain ⟨c, hc⟩ := (hf.image (padicValNat 2)).bddAbove
  refine ⟨max b c, ?_⟩
  intro n hn ha he _ _ _
  let m := padicValNat 2 n + 2
  let f := fun p : ℕ => p ^ n.factorization p
  let s := n.primeFactors.filter (fun p => f p ≤ m ^ 2)
  let t := n.primeFactors.filter (fun p => ¬ f p ≤ m ^ 2)
  have hs : s.card ≤ k := sparse n hn ha
  by_cases ht : t = ∅
  · have heq : s = n.primeFactors := by
      apply filter_true_of_mem
      intro p hp
      by_contra h
      exact notMem_empty p (ht ▸ (show p ∈ t from mem_filter.mpr ⟨hp,h⟩))
    rw [heq] at hs
    exact le_trans (hc (Set.mem_image_of_mem _ (Set.mem_biUnion
      (Set.mem_Iic.mpr hs) (show Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card =
        n.primeFactors.card from ⟨hn,rfl⟩)))) (le_max_right _ _)
  let x := ∏ p ∈ s, (((f p) : ℝ) / (1 + (f p)))
  let y := ∏ p ∈ t, (((f p) : ℝ) / (1 + (f p)))
  have hxy : x * y = 1 / 2 := by
    unfold x y s t
    rw [prod_filter_mul_prod_filter_not]
    unfold f
    rw [prod_div_distrib]
    have hnum : ∏ p ∈ n.primeFactors, (↑(p ^ n.factorization p : ℕ) : ℝ) = n := by
      exact_mod_cast prod_primeFactors_pow_self hn.2.ne'
    have hden : ∏ p ∈ n.primeFactors, (1 + (↑(p ^ n.factorization p : ℕ) : ℝ)) =
        2 * n := by exact_mod_cast he
    rw [hnum, hden]
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn.2
    field_simp
  have hx : x ≤ 1 := prod_le_one (fun _ _ => (bounds _).1) (fun _ _ => (bounds _).2.le)
  have hy : y < 1 := by
    obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr ht
    unfold y
    rw [← mul_prod_erase _ _ hp]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (bounds _).1
      (prod_le_one (fun _ _ => (bounds _).1) (fun _ _ => (bounds _).2.le))) (bounds _).2
  have hx0 : 0 < x := lt_of_le_of_ne (prod_nonneg (fun _ _ => (bounds _).1))
    (by intro h; rw [← h] at hxy; norm_num at hxy)
  have hg := hb s f hs (show 1 / 2 < x by nlinarith)
  change 1 / 2 + 1 / ((b : ℝ) + 1) ≤ x at hg
  have hd : 1 / ((b : ℝ) + 1) ≤ 1 - y := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy.le)]
  have hl : (1 - y) * (m : ℝ) ^ 2 ≤ m := by
    refine (loss t f m (fun i hi => lt_of_not_ge (mem_filter.mp hi).2)).trans ?_
    exact_mod_cast (card_le_card (filter_subset _ n.primeFactors)).trans
      (card_primeFactors_le_any hn)
  have hu := (mul_le_mul_of_nonneg_right hd (sq_nonneg (m : ℝ))).trans hl
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)] at hu
  have hm : (0 : ℝ) < m := by unfold m; positivity
  have hmb : (m : ℝ) ≤ b + 1 := by nlinarith
  have : m ≤ b + 1 := by exact_mod_cast hmb
  unfold m at this
  omega

end OMA.R_Erdos1052_erdos_1052_R30_H2_R1
