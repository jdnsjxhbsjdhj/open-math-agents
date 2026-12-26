import OMAStatements.S_mo_259713
import Mathlib

open OMA.S_mo_259713

theorem OMA.solution : type_of% @OMA.S_mo_259713.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro α _ g s d hd hdeg
    let S1 := s.filter (fun i => d i = 1)
    let Slt := s.filter (fun i => d i < 1)
    have hsum_split : ∑ i ∈ s, d i = (lcCount s d : ℚ) + ∑ i ∈ Slt, d i := by
      have hpart := (Finset.sum_filter_add_sum_filter_not s (fun i => d i = 1) d).symm
      rw [hpart]
      congr 1
      · calc ∑ i ∈ S1, d i = ∑ _i ∈ S1, (1 : ℚ) :=
              Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2
          _ = (S1.card : ℚ) := by simp
          _ = (lcCount s d : ℚ) := rfl
      · congr 1; ext i; simp only [Finset.mem_filter, Slt]
        constructor
        · rintro ⟨hi, hne⟩; exact ⟨hi, lt_of_le_of_ne (hd i hi).2 hne⟩
        · rintro ⟨hi, hlt⟩; exact ⟨hi, hlt.ne⟩
    have hSlt_nonneg : 0 ≤ ∑ i ∈ Slt, d i :=
      Finset.sum_nonneg fun i hi => (hd i (Finset.mem_filter.mp hi).1).1
    have hsum_eq : 2 * (g : ℚ) + (lcCount s d : ℚ) + ∑ i ∈ Slt, d i = 2 := by
      linarith
    have hlc_le : lcCount s d ≤ 2 := by
      have : (lcCount s d : ℚ) ≤ 2 := by
        have hg0 : (0 : ℚ) ≤ (g : ℚ) := by positivity
        linarith
      exact_mod_cast this
    have hg_ge1 : 1 ≤ g → g = 1 ∧ lcCount s d = 0 ∧ ∀ i ∈ s, d i = 0 := by
      intro hg1
      have hg_q : (1 : ℚ) ≤ (g : ℚ) := by exact_mod_cast hg1
      have hlc_q : (0 : ℚ) ≤ (lcCount s d : ℚ) := by positivity
      have hg_eq1 : (g : ℚ) = 1 := by linarith
      have hg_nat : g = 1 := by exact_mod_cast hg_eq1
      have hlc_zero_q : (lcCount s d : ℚ) = 0 := by linarith
      have hlc_zero : lcCount s d = 0 := by exact_mod_cast hlc_zero_q
      have hsum_zero : ∑ i ∈ s, d i = 0 := by linarith
      have hall0 : ∀ i ∈ s, d i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun i hi => (hd i hi).1)).mp hsum_zero
      exact ⟨hg_nat, hlc_zero, hall0⟩
    have hlc_pos : 1 ≤ lcCount s d → g = 0 ∧ (lcCount s d = 1 ∨ lcCount s d = 2) := by
      intro hpos
      have hg0 : g = 0 := by
        by_contra hne
        have := (hg_ge1 (by omega)).2.1
        omega
      exact ⟨hg0, by omega⟩
    have hlc_two : lcCount s d = 2 ↔
        g = 0 ∧ ∃ p q : α, p ∈ s ∧ q ∈ s ∧ p ≠ q ∧ d p = 1 ∧ d q = 1 ∧
          ∀ i ∈ s, i ≠ p → i ≠ q → d i = 0 := by
      constructor
      · intro h2
        have hg0 : g = 0 := (hlc_pos (by omega)).1
        have hS1_card : S1.card = 2 := h2
        obtain ⟨p, q, hpq, hS1_eq⟩ := Finset.card_eq_two.mp hS1_card
        have hp_mem : p ∈ S1 := by rw [hS1_eq]; simp
        have hq_mem : q ∈ S1 := by rw [hS1_eq]; simp
        have hSlt_sum0 : ∑ i ∈ Slt, d i = 0 := by
          have : (lcCount s d : ℚ) = 2 := by exact_mod_cast h2
          have : (g : ℚ) = 0 := by exact_mod_cast hg0
          linarith
        have hSlt_zero := (Finset.sum_eq_zero_iff_of_nonneg
          (fun i hi => (hd i (Finset.mem_filter.mp hi).1).1)).mp hSlt_sum0
        refine ⟨hg0, p, q, (Finset.mem_filter.mp hp_mem).1, (Finset.mem_filter.mp hq_mem).1,
          hpq, (Finset.mem_filter.mp hp_mem).2, (Finset.mem_filter.mp hq_mem).2, ?_⟩
        intro i hi hip hiq
        have hnot : i ∉ S1 := by rw [hS1_eq]; simp [hip, hiq]
        have hne1 : d i ≠ 1 := fun h => hnot (Finset.mem_filter.mpr ⟨hi, h⟩)
        have hlt1 : d i < 1 := lt_of_le_of_ne (hd i hi).2 hne1
        exact hSlt_zero i (Finset.mem_filter.mpr ⟨hi, hlt1⟩)
      · rintro ⟨_, p, q, hp, hq, hpq, hdp, hdq, hrest⟩
        have hS1_eq : S1 = {p, q} := by
          ext i; simp only [S1, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hi, hdi⟩
            by_contra hne; push Not at hne
            have := hrest i hi hne.1 hne.2
            linarith
          · rintro (rfl | rfl)
            · exact ⟨hp, hdp⟩
            · exact ⟨hq, hdq⟩
        change S1.card = 2
        rw [hS1_eq, Finset.card_pair hpq]
    have hlc_one : lcCount s d = 1 →
        g = 0 ∧ ∑ i ∈ Slt, d i = 1 ∧ 2 ≤ (s.filter (fun i => 0 < d i ∧ d i < 1)).card := by
      intro h1
      have hg0 : g = 0 := (hlc_pos (by omega)).1
      have hsum1 : ∑ i ∈ Slt, d i = 1 := by
        have : (lcCount s d : ℚ) = 1 := by exact_mod_cast h1
        have : (g : ℚ) = 0 := by exact_mod_cast hg0
        linarith
      let Spos := s.filter (fun i => 0 < d i ∧ d i < 1)
      have hSpos_sum : ∑ i ∈ Spos, d i = 1 := by
        rw [← hsum1]
        apply Finset.sum_subset
        · intro i hi
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2.2⟩
        · intro i hi hnot
          have his : i ∈ s := (Finset.mem_filter.mp hi).1
          have hilt : d i < 1 := (Finset.mem_filter.mp hi).2
          have hge := (hd i his).1
          by_contra hne
          have hpos : 0 < d i := lt_of_le_of_ne hge (Ne.symm hne)
          exact hnot (Finset.mem_filter.mpr ⟨his, hpos, hilt⟩)
      have hcard_ge2 : 2 ≤ Spos.card := by
        by_contra hlt2
        have hcases : Spos.card = 0 ∨ Spos.card = 1 := by omega
        rcases hcases with h0 | hcard1
        · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty] at hSpos_sum
          norm_num at hSpos_sum
        · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard1
          have hpmem : p ∈ Spos := by rw [hp]; simp
          rw [hp, Finset.sum_singleton] at hSpos_sum
          have := (Finset.mem_filter.mp hpmem).2.2
          linarith
      exact ⟨hg0, hsum1, hcard_ge2⟩
    exact ⟨hlc_le, hg_ge1, hlc_pos, hlc_two, hlc_one⟩
  · refine ⟨by decide, ?_⟩
    simp
  · refine ⟨by
      unfold lcCount
      rw [show ({0, 1, 2} : Finset (Fin 3)).filter
          (fun i => (if i = 0 then (1 : ℚ) else 1 / 2) = 1) = {0} by
        ext i; fin_cases i <;> simp <;> norm_num]
      simp, ?_⟩
    simp; norm_num
  · refine ⟨by
      unfold lcCount
      rw [show (Finset.univ : Finset (Fin 4)).filter
          (fun _ : Fin 4 => (1 / 2 : ℚ) = 1) = ∅ by
        ext i; simp]
      simp, ?_⟩
    simp; norm_num
