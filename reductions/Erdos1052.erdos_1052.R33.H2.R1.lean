import OMAReductions.R_Erdos1052_erdos_1052_R33

namespace OMA.R_Erdos1052_erdos_1052_R33_H2_R1

open Finset


/-- Bounded length sums of logarithmic contributions have a gap from below. -/
def H1 : Prop := ∀ k : ℕ, ∀ r : ℝ, ∃ d : ℝ, 0 < d ∧
  ∀ (s : Finset ℕ) (f : ℕ → ℕ), s.card ≤ k →
    (∑ i ∈ s, Real.log (1 + (f i : ℝ)⁻¹)) < r → (∑ i ∈ s, Real.log (1 + (f i : ℝ)⁻¹)) ≤ r - d


/-- Only count blocks up to the square of the number of distinct primes. -/
def H2 : Prop := ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  (n.primeFactors.filter fun p => p ^ n.factorization p ≤ n.primeFactors.card ^ 2).card ≤ K

lemma gap : OMA.R_Erdos1052_erdos_1052_R33_H2_R1.H1 := by
  intro k
  induction k with
  | zero =>
    intro r
    refine ⟨if 0 < r then r else 1, by split <;> positivity, ?_⟩
    intro s f hs h
    have := card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
    subst s
    simp only [sum_empty] at *
    simp [h]
  | succ k ih =>
    intro r
    by_cases hr : 0 < r
    · obtain ⟨N, hN⟩ := exists_nat_gt ((k + 1 : ℝ) / (r / 2))
      choose d hd hgap using ih
      let D := (insert (r / 2) ((range N).image fun m : ℕ => d (r - Real.log (1 + (m : ℝ)⁻¹))))
      have ne : D.Nonempty := ⟨_, mem_insert_self _ _⟩
      refine ⟨D.min' ne, ?_, ?_⟩
      · have hm := D.min'_mem ne
        rcases mem_insert.mp hm with h | h
        · rw [h]; positivity
        obtain ⟨m, _, e⟩ := mem_image.mp h
        rw [← e]
        exact hd _
      intro s f hs h
      by_cases hb : ∃ i ∈ s, f i < N
      · obtain ⟨i, hi, hiN⟩ := hb
        have hm : D.min' ne ≤ d (r - Real.log (1 + (f i : ℝ)⁻¹)) :=
          min'_le D _ (mem_insert_of_mem (mem_image.mpr ⟨f i, mem_range.mpr hiN, rfl⟩))
        rw [← add_sum_erase s _ hi] at h ⊢
        have he := hgap (r - Real.log (1 + (f i : ℝ)⁻¹)) (s.erase i) f
          (by rw [card_erase_of_mem hi]; omega) (by linarith)
        linarith
      push Not at hb
      have hn : 0 < (N : ℝ) := lt_trans (by positivity) hN
      have hm : D.min' ne ≤ r / 2 := min'_le _ _ (mem_insert_self _ _)
      calc
        _ ≤ ∑ _i ∈ s, (N : ℝ)⁻¹ := by
          apply sum_le_sum
          intro i hi
          have ht : (N : ℝ) ≤ f i := by exact_mod_cast hb i hi
          linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + (f i : ℝ)⁻¹ by positivity),
            inv_anti₀ hn ht]
        _ = (s.card : ℝ) / N := by simp [div_eq_mul_inv]
        _ ≤ r / 2 := by
          apply (div_le_iff₀ hn).mpr
          have ht : (s.card : ℝ) ≤ k + 1 := by exact_mod_cast hs
          linarith [(div_lt_iff₀ (by positivity : 0 < r / 2)).mp hN]
        _ ≤ _ := by linarith
    · refine ⟨1, one_pos, ?_⟩
      intro s f _ h
      have ht : 0 ≤ ∑ i ∈ s, Real.log (1 + (f i : ℝ)⁻¹) :=
        sum_nonneg fun i _ => Real.log_nonneg (by simp)
      linarith

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R33.H2 := by
  rintro hg ⟨K, hk⟩
  obtain ⟨d, hd, hgap⟩ := hg K (Real.log 2)
  obtain ⟨B, hB⟩ := exists_nat_gt (max (K : ℝ) d⁻¹)
  have hf := (Set.finite_Iic B).biUnion fun k _ =>
    OMA.R_Erdos1052_erdos_1052_R33.finite_card_primeFactors k
  obtain ⟨A, hA⟩ := (hf.image (padicValNat 2)).bddAbove
  refine ⟨A, ?_⟩
  intro n hn _ bal _ _
  apply hA
  refine ⟨n, Set.mem_biUnion (x := n.primeFactors.card) (Set.mem_Iic.mpr ?_) ⟨hn, rfl⟩, rfl⟩
  let s := n.primeFactors
  let f := fun p : ℕ => p ^ n.factorization p
  let g := fun p : ℕ => Real.log (1 + (f p : ℝ)⁻¹)
  let P := fun p : ℕ => f p ≤ s.card ^ 2
  have small : (s.filter P).card ≤ K := hk n hn
  have hp : ∀ p ∈ s, 0 < (f p : ℝ) := by
    intro p h
    exact_mod_cast pow_pos (Nat.prime_of_mem_primeFactors h).pos (n.factorization p)
  have total : ∑ p ∈ s, g p = Real.log 2 := by
    unfold g
    rw [← Real.log_prod (fun p _ => by positivity)]
    have hR : ∏ p ∈ s, (f p : ℝ) = n := by
      exact_mod_cast OMA.R_Erdos1052_erdos_1052_R33.prod_primeFactors_pow_self hn.2.ne'
    have hS : ∏ p ∈ s, (1 + (f p : ℝ)) = 2 * n := by exact_mod_cast bal
    have he : ∀ p ∈ s, 1 + (f p : ℝ)⁻¹ = (1 + (f p : ℝ)) / f p := by
      intro p h
      have := hp p h
      field_simp
      <;> ring
    rw [prod_congr rfl he, prod_div_distrib, hS, hR]
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.2.ne'
    field_simp
  change s.card ≤ B
  by_contra! hb
  have hb' : (B : ℝ) < s.card := by exact_mod_cast hb
  have ⟨hK, hi⟩ := max_lt_iff.mp (hB.trans hb')
  have hc : 0 < (s.card : ℝ) := lt_of_le_of_lt (by positivity) hK
  let t := s.filter fun p => ¬ P p
  have ht : t.Nonempty := by
    have he : (s.filter P).card + t.card = s.card := card_filter_add_card_filter_not ..
    have : K < s.card := by exact_mod_cast hK
    exact card_pos.mp (by omega)
  have hpos : 0 < ∑ p ∈ t, g p := by
    apply sum_pos _ ht
    intro p h
    exact Real.log_pos (lt_add_of_pos_right _ (inv_pos.mpr (hp p (mem_filter.mp h).1)))
  have eq : (∑ p ∈ s.filter P, g p) + (∑ p ∈ t, g p) = Real.log 2 :=
    (sum_filter_add_sum_filter_not s P g).trans total
  have low : (∑ p ∈ s.filter P, g p) ≤ Real.log 2 - d :=
    hgap _ f small (show (∑ p ∈ s.filter P, g p) < Real.log 2 by linarith)
  have upper : (∑ p ∈ t, g p) < d := by
    calc
      _ ≤ ∑ _p ∈ t, ((s.card : ℝ) ^ 2)⁻¹ := by
        apply sum_le_sum
        intro p h
        have hm : s.card ^ 2 < f p := lt_of_not_ge (mem_filter.mp h).2
        have hm' : (s.card : ℝ) ^ 2 ≤ f p := by exact_mod_cast hm.le
        unfold g
        linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + (f p : ℝ)⁻¹ by positivity),
          inv_anti₀ (by positivity) hm']
      _ = (t.card : ℝ) * ((s.card : ℝ) ^ 2)⁻¹ := by simp
      _ ≤ (s.card : ℝ) * ((s.card : ℝ) ^ 2)⁻¹ := by
        gcongr
        exact filter_subset (fun p => ¬ P p) s
      _ = (s.card : ℝ)⁻¹ := by field_simp
      _ < d := by simpa using inv_strictAnti₀ (inv_pos.mpr hd) hi
  linarith

end OMA.R_Erdos1052_erdos_1052_R33_H2_R1
