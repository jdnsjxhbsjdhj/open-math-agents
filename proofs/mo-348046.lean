import OMAStatements.S_mo_348046

open OMA.S_mo_348046
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_348046.main := by
  classical
  constructor
  · intro E ι _ _ T hs v₁ v₂ χ₁ χ₂ h₁ h₂ hne
    obtain ⟨a, ha⟩ : ∃ a, χ₁ a ≠ χ₂ a := by
      by_contra! h
      exact hne (funext h)
    have heq := hs a v₁ v₂
    rw [h₁ a, h₂ a, real_inner_smul_left, real_inner_smul_right] at heq
    exact (mul_eq_zero.mp (show (χ₁ a - χ₂ a) * inner ℝ v₁ v₂ = 0 by
      rw [sub_mul, heq, sub_self])).resolve_left (sub_ne_zero.mpr ha)
  · intro K V ι _ _ _ T m v χ hv he hχ
    rw [linearIndependent_iff']
    intro s
    induction s using Finset.strongInductionOn
    rename_i s ih
    intro g hz i hi
    have hother : ∀ j ∈ s.erase i, g j = 0 := by
      intro j hj
      have hji := (Finset.mem_erase.mp hj).1
      obtain ⟨a, ha⟩ : ∃ a, χ j a ≠ χ i a := by
        by_contra! h
        exact hji (hχ (funext h))
      let c := fun k => g k * (χ k a - χ i a)
      have hc : c i = 0 := by simp [c]
      have hsum : ∑ k ∈ s, c k • v k = 0 := by
        calc
          ∑ k ∈ s, c k • v k =
              ∑ k ∈ s, (T a (g k • v k) - χ i a • (g k • v k)) := by
                apply Finset.sum_congr rfl
                intro k _
                simp only [c, mul_sub, sub_smul, map_smul, he, smul_smul]
                rw [mul_comm (g k) (χ i a)]
          _ = 0 := by
            rw [Finset.sum_sub_distrib, ← map_sum, ← Finset.smul_sum, hz]
            simp
      have herase : ∑ k ∈ s.erase i, c k • v k = 0 := by
        have hadd := Finset.sum_erase_add s (fun k => c k • v k) hi
        rwa [hc, zero_smul, add_zero, hsum] at hadd
      exact (mul_eq_zero.mp (ih (s.erase i) (Finset.erase_ssubset hi) c herase j hj))
        |>.resolve_right (sub_ne_zero.mpr ha)
    have hzero : ∑ j ∈ s.erase i, g j • v j = 0 :=
      Finset.sum_eq_zero (fun j hj => by rw [hother j hj, zero_smul])
    have hadd := Finset.sum_erase_add s (fun j => g j • v j) hi
    rw [hzero, zero_add, hz] at hadd
    exact (smul_eq_zero.mp hadd).resolve_right (hv i)
