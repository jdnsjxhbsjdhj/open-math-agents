import OMAStatements.S_mo_230125
import Mathlib

namespace OMA_Helpers
open MvPolynomial OMA.S_mo_230125

lemma card_lt {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter fun j : Fin n => j.val < k).card = k := by
  rw [Fin.card_filter_val_lt]; omega

lemma prod_cls {n : ℕ} (c a : Fin n → ℚ) (k : ℕ) (hk : k ≤ n) :
    cls c ^ k * cls a ^ (n - k) = ∏ j : Fin n, cls (fun i => if j.val < k then c i else a i) := by
  have h : ∀ j : Fin n, cls (fun i => if j.val < k then c i else a i)
      = if j.val < k then cls c else cls a := by
    intro j
    split_ifs <;> rfl
  have h1 := card_lt hk
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun j => j.val < k)
  rw [Finset.card_univ, Fintype.card_fin, h1] at h2
  have h3 : (Finset.univ.filter fun j : Fin n => ¬ j.val < k).card = n - k := by omega
  simp_rw [h]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, h1, h3]

lemma num_eq {n : ℕ} (c a : Fin n → ℚ) (k : ℕ) (hk : k ≤ n) :
    num c a k = ∑ s : Equiv.Perm (Fin n), ∏ j, (if j.val < k then c (s j) else a (s j)) := by
  have key : ∀ (M : Fin n → Fin n → ℚ) (p : Fin n → Fin n),
      ∏ j, (C (M j (p j)) * X (p j) : MvPolynomial (Fin n) ℚ)
        = monomial (∑ j, Finsupp.single (p j) 1) (∏ j, M j (p j)) := by
    intro M p
    rw [monomial_sum_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [C_mul_X_eq_monomial]
  unfold num
  rw [prod_cls c a k hk]
  unfold cls
  rw [Finset.prod_univ_sum, coeff_sum]
  symm
  refine Finset.sum_of_injOn (fun s : Equiv.Perm (Fin n) => (s : Fin n → Fin n)) ?_ ?_ ?_ ?_
  · intro s _ t _ h
    exact DFunLike.coe_injective h
  · intro s _
    simp
  · intro p _ hp
    rw [key (fun j i => if j.val < k then c i else a i) p, coeff_monomial, if_neg]
    intro h
    apply hp
    have hs : Function.Surjective p := by
      intro i
      by_contra hne
      push Not at hne
      have := DFunLike.congr_fun h i
      simp [Finsupp.finset_sum_apply, Finsupp.single_apply, hne] at this
    exact ⟨Equiv.ofBijective p (Finite.surjective_iff_bijective.mp hs), by simp, rfl⟩
  · intro s _
    rw [key (fun j i => if j.val < k then c i else a i) s, coeff_monomial, if_pos]
    exact Equiv.sum_comp s (fun i => Finsupp.single i 1)

lemma part1 {n : ℕ} (c a : Fin n → ℚ) (hc : ∀ i, 0 ≤ c i) (ha : ∀ i, 0 < a i) (k : ℕ)
    (hk : k ≤ n) : 0 ≤ num c a k ∧
      (0 < num c a k ↔ k ≤ (Finset.univ.filter fun i => 0 < c i).card) := by
  have h0 : ∀ s : Equiv.Perm (Fin n), ∀ j : Fin n,
      0 ≤ (if j.val < k then c (s j) else a (s j)) := by
    intro s j
    split_ifs
    · exact hc _
    · exact (ha _).le
  rw [num_eq c a k hk]
  have hn : ∀ s ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
      0 ≤ ∏ j, (if j.val < k then c (s j) else a (s j)) :=
    fun s _ => Finset.prod_nonneg fun j _ => h0 s j
  refine ⟨Finset.sum_nonneg hn, ?_⟩
  rw [Finset.sum_pos_iff_of_nonneg hn]
  constructor
  · rintro ⟨s, _, hs⟩
    calc k = ((Finset.univ.filter fun j : Fin n => j.val < k).map s.toEmbedding).card := by
          rw [Finset.card_map, card_lt hk]
      _ ≤ _ := by
          apply Finset.card_le_card
          intro i hi
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          obtain ⟨j, hj, rfl⟩ := hi
          have := Finset.prod_ne_zero_iff.mp hs.ne' j (Finset.mem_univ _)
          rw [if_pos hj] at this
          exact lt_of_le_of_ne (hc _) (Ne.symm this)
  · intro h
    obtain ⟨T, hT, hTk⟩ := Finset.exists_subset_card_eq h
    have e : {j : Fin n // j.val < k} ≃ {i : Fin n // i ∈ T} := by
      apply Fintype.equivOfCardEq
      rw [Fintype.card_subtype, card_lt hk, Fintype.card_coe, hTk]
    refine ⟨e.extendSubtype, Finset.mem_univ _, Finset.prod_pos fun j _ => ?_⟩
    split_ifs with hj
    · exact (Finset.mem_filter.mp (hT (e.extendSubtype_mem j hj))).2
    · exact ha _

lemma num_one {m : ℕ} (c a : Fin (m+1) → ℚ) (ha : ∀ i, 0 < a i) :
    ∃ K : ℚ, 0 < K ∧ num c a 1 = K * ∑ i, c i / a i := by
  have hs : ∀ j : Fin (m+1), ∑ s : Equiv.Perm (Fin (m+1)), c (s j) / a (s j)
      = ∑ s : Equiv.Perm (Fin (m+1)), c (s 0) / a (s 0) := by
    intro j
    rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap 0 j))]
    simp
  have h1 : ((m+1 : ℕ) : ℚ) * ∑ s : Equiv.Perm (Fin (m+1)), c (s 0) / a (s 0)
      = ((m+1).factorial : ℚ) * ∑ i, c i / a i := by
    calc _ = ∑ j : Fin (m+1), ∑ s : Equiv.Perm (Fin (m+1)), c (s j) / a (s j) := by
          simp_rw [hs]; simp
      _ = ∑ s : Equiv.Perm (Fin (m+1)), ∑ i, c i / a i := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun s _ => Equiv.sum_comp s (fun i => c i / a i)
      _ = _ := by simp [Fintype.card_perm]
  have h2 : num c a 1 = (∏ i, a i) * ∑ s : Equiv.Perm (Fin (m+1)), c (s 0) / a (s 0) := by
    rw [num_eq c a 1 (by omega), Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Equiv.prod_comp s a, Fin.prod_univ_succ, Fin.prod_univ_succ]
    have := (ha (s 0)).ne'
    simp
    field_simp
  have hm : (0:ℚ) < ((m+1 : ℕ) : ℚ) := by positivity
  refine ⟨(∏ i, a i) * ((m+1).factorial / ((m+1 : ℕ) : ℚ)), ?_, ?_⟩
  · have : 0 < ∏ i, a i := Finset.prod_pos fun i _ => ha i
    positivity
  · rw [h2, mul_assoc]
    congr 1
    rw [div_mul_eq_mul_div, eq_div_iff hm.ne', ← h1, mul_comm]

lemma sum_w {m : ℕ} (c : Fin (m+1) → ℚ) (i : Fin (m+1)) (t : ℚ) :
    ∑ j, c j / (if j = i then 1 / (1 + t) else 1) = (∑ j, c j) + c i * t := by
  have : ∀ j, c j / (if j = i then 1 / (1 + t) else 1) = c j + if j = i then c i * t else 0 := by
    intro j
    split_ifs with h
    · subst h; simp; ring
    · simp
  simp_rw [this, Finset.sum_add_distrib]
  simp

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_230125.main := by
  refine ⟨fun n c a hc ha k hk => ?_, fun n c hneg hpos => ?_⟩
  · obtain ⟨h0, h1⟩ := part1 c a hc ha k hk
    refine ⟨h1, ?_⟩
    rw [← not_le, ← h1, not_lt]
    exact ⟨fun h => h.le, fun h => le_antisymm h h0⟩
  · obtain ⟨i, hi⟩ := hneg
    obtain ⟨j, hj⟩ := hpos
    obtain _ | m := n
    · exact i.elim0
    have hw : ∀ (l : Fin (m+1)) (t : ℚ), 0 ≤ t →
        ∀ x : Fin (m+1), 0 < (if x = l then 1 / (1 + t) else (1:ℚ)) := by
      intro l t ht x
      split_ifs <;> positivity
    set S := ∑ x, c x with hS
    have ht1 : 0 ≤ (|S| + 1) / (- c i) := div_nonneg (by positivity) (by linarith)
    have ht2 : 0 ≤ (|S| + 1) / c j := by positivity
    refine ⟨_, _, hw i _ ht1, hw j _ ht2, ?_, ?_⟩
    · obtain ⟨K, hK, h⟩ := num_one c _ (hw i _ ht1)
      rw [h, sum_w]
      have : c i * ((|S| + 1) / (- c i)) = -(|S| + 1) := by
        have := hi.ne
        field_simp
      rw [this]
      exact mul_neg_of_pos_of_neg hK (by linarith [le_abs_self S])
    · obtain ⟨K, hK, h⟩ := num_one c _ (hw j _ ht2)
      rw [h, sum_w, mul_div_cancel₀ _ hj.ne']
      exact mul_pos hK (by linarith [neg_abs_le S])
