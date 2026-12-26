import OMAStatements.S_mo_381323
import Mathlib

open OMA.S_mo_381323 in
theorem OMA.solution : type_of% @OMA.S_mo_381323.main := by
  intro n s hs
  have hc : (s.card : ℝ) ≠ 0 := by
    exact_mod_cast hs.card_pos.ne'
  have hsum : ∀ a : Fin (n + 1) → ℝ, (∀ k, k ∉ s → a k = 0) → ∑ k, a k = ∑ k ∈ s, a k := by
    intro a ha
    exact (Finset.sum_subset (Finset.subset_univ s) (fun k _ hk => ha k hk)).symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy a b ha hb hab
    refine ⟨convex_stdSimplex ℝ _ hx.1 hy.1 ha hb hab, ?_⟩
    intro i hi k
    have h1 := mul_le_mul_of_nonneg_left (hx.2 i hi k) ha
    have h2 := mul_le_mul_of_nonneg_left (hy.2 i hi k) hb
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  · ext l
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨⟨h0, h1⟩, hm⟩, hz⟩
      funext k
      by_cases hk : k ∈ s
      · have h2 : ∑ j ∈ s, l j = ∑ j ∈ s, l k :=
          Finset.sum_congr rfl (fun j hj => le_antisymm (hm k hk j) (hm j hj k))
        rw [hsum l hz, h2, Finset.sum_const, nsmul_eq_mul] at h1
        simp only [bary, hk, if_true]
        exact eq_inv_of_mul_eq_one_right h1
      · simp [bary, hk, hz k hk]
    · rintro rfl
      have hp : (0 : ℝ) ≤ (s.card : ℝ)⁻¹ := by positivity
      have hz : ∀ k, k ∉ s → bary n s k = 0 := fun k hk => by simp [bary, hk]
      have hb : ∀ k ∈ s, bary n s k = (s.card : ℝ)⁻¹ := fun k hk => by simp [bary, hk]
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, hz⟩
      · intro k
        unfold bary
        split_ifs
        · exact hp
        · exact le_rfl
      · rw [hsum _ hz, Finset.sum_congr rfl hb,
          Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc]
      · intro i hi k
        simp only [bary, hi, if_true]
        split_ifs
        · exact le_rfl
        · exact hp
  · intro t hst l hl
    exact ⟨hl.1, fun i hi k => hl.2 i (hst hi) k⟩
  · intro v _
    refine ⟨fun k => if k ∈ s then v k - (∑ j ∈ s, v j) / s.card else 0, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro k hk
      simp [hk]
    · rw [hsum _ (fun k hk => by simp [hk]),
        Finset.sum_congr rfl (fun k hk => if_pos hk), Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul]
      field_simp
      ring
    · intro i hi j hj
      simp [hi, hj]
    · rintro b ⟨hb0, hb1, hb2⟩
      funext k
      by_cases hk : k ∈ s
      · have h2 : ∑ j ∈ s, (v j - b j) = ∑ j ∈ s, (v k - b k) :=
          Finset.sum_congr rfl (fun j hj => hb2 j hj k hk)
        rw [Finset.sum_sub_distrib, ← hsum b hb0, hb1, Finset.sum_const, nsmul_eq_mul] at h2
        simp only [hk, if_true]
        have h3 : (∑ j ∈ s, v j) / s.card = v k - b k := by
          rw [div_eq_iff hc]
          linarith
        rw [h3]
        ring
      · simp [hk, hb0 k hk]
  · intro l hl
    obtain ⟨i, hi⟩ := Finite.exists_max l
    refine ⟨i, hl, ?_⟩
    intro j hj k
    rw [Finset.mem_singleton.mp hj]
    exact hi k
