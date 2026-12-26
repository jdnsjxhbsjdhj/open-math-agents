import OMAStatements.S_mo_380207
import Mathlib

open OMA.S_mo_380207

theorem OMA.solution : type_of% @OMA.S_mo_380207.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r
    refine ⟨inferInstance, Module.finrank_fin_fun ℤ, fun k x hk hx => ?_⟩
    funext i
    have hi : (k : ℤ) * x i = 0 := by
      have := congrFun hx i
      change k • x i = 0 at this
      rwa [nsmul_eq_mul] at this
    exact (mul_eq_zero.mp hi).resolve_left (by exact_mod_cast (by omega : k ≠ 0))
  · intro d r rkX rkZ hr hrd hsupp
    unfold rkBlowup
    rw [Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    have hinner : ∀ i ∈ Finset.Icc 1 (r - 1),
        (∑ q ∈ Finset.range (d + 1), rkZ ((q : ℤ) - (i : ℤ))) =
        ∑ j ∈ Finset.range (d - r + 1), rkZ (j : ℤ) := by
      intro i hi
      have hi1 := Finset.mem_Icc.mp hi
      have hsub : (∑ q ∈ (Finset.range (d + 1)).filter (fun q => i ≤ q ∧ q - i ≤ d - r),
          rkZ ((q : ℤ) - (i : ℤ))) =
          ∑ q ∈ Finset.range (d + 1), rkZ ((q : ℤ) - (i : ℤ)) := by
        refine Finset.sum_subset (Finset.filter_subset _ _) fun q hq hnq => ?_
        have hnot : ¬ (i ≤ q ∧ q - i ≤ d - r) := fun h => hnq (Finset.mem_filter.mpr ⟨hq, h⟩)
        apply hsupp
        by_cases h1 : i ≤ q
        · right; omega
        · left; omega
      rw [← hsub]
      refine Finset.sum_nbij' (fun q => q - i) (fun j => j + i) ?_ ?_ ?_ ?_ ?_
      · intro q hq
        have h1 := (Finset.mem_filter.mp hq).2
        exact Finset.mem_range.mpr (by omega)
      · intro j hj
        have h1 := Finset.mem_range.mp hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
      · intro q hq
        have h1 := (Finset.mem_filter.mp hq).2
        omega
      · intro j _; omega
      · intro q hq
        have h1 := (Finset.mem_filter.mp hq).2
        congr 1; omega
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    congr 1
    rw [show r - 1 + 1 - 1 = r - 1 by omega]
    exact Nat.cast_sub (by omega)
  · intro n rkZ hn h0 hsupp
    dsimp only
    unfold rkBlowup
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [show 0 ≤ (0 : ℤ) ∧ (0 : ℤ) ≤ (n : ℤ) by omega, and_self, ↓reduceIte]
      have hz : ∑ i ∈ Finset.Icc 1 (n - 1 - 1), rkZ (0 - (i : ℤ)) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have := Finset.mem_Icc.mp hi; exact hsupp _ (Or.inl (by omega))
      rw [hz, add_zero]
    · simp only [show 0 ≤ (1 : ℤ) ∧ (1 : ℤ) ≤ (n : ℤ) by omega, and_self, ↓reduceIte]
      rw [Finset.sum_eq_single 1]
      · simp [h0]
      · intro i hi hne
        have := Finset.mem_Icc.mp hi; exact hsupp _ (Or.inl (by omega))
      · intro h; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) h
    · simp only [show 0 ≤ (n : ℤ) - 1 ∧ (n : ℤ) - 1 ≤ (n : ℤ) by omega, and_self, ↓reduceIte]
      rw [Finset.sum_eq_single (n - 2)]
      · rw [show (n : ℤ) - 1 - ((n - 2 : ℕ) : ℤ) = 1 by omega]
      · intro i hi hne
        have := Finset.mem_Icc.mp hi
        exact hsupp _ (Or.inr (by omega))
      · intro h; exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) h
    · simp only [show 0 ≤ (n : ℤ) ∧ (n : ℤ) ≤ (n : ℤ) by omega, and_self, ↓reduceIte]
      have hz : ∑ i ∈ Finset.Icc 1 (n - 1 - 1), rkZ ((n : ℤ) - (i : ℤ)) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have := Finset.mem_Icc.mp hi; exact hsupp _ (Or.inr (by omega))
      rw [hz, add_zero]
  · dsimp only
    unfold rkBlowup
    simp [Finset.Icc_self, Finset.sum_range_succ]
    decide
