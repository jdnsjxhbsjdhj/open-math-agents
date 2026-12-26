import OMAStatements.S_mo_149258
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_149258.main := by
  intro ι _ M m hs hp hm h0 hc
  have key : ∀ a : ι → ℚ, ∑ i, ∑ j, M i j * m i * m j * (a i / m i - a j / m j) ^ 2
      = -2 * ∑ i, ∑ j, a i * M i j * a j := by
    intro a
    have e1 : ∑ i, ∑ j, (a i ^ 2 / m i) * (M i j * m j) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Finset.mul_sum, h0, mul_zero]
    have e2 : ∑ i, ∑ j, (a j ^ 2 / m j) * (M j i * m i) = 0 := by
      rw [Finset.sum_comm]; exact e1
    have e3 : ∑ i, ∑ j, M i j * m i * m j * (a i / m i - a j / m j) ^ 2
        = ∑ i, ∑ j, ((a i ^ 2 / m i) * (M i j * m j) + (a j ^ 2 / m j) * (M j i * m i)
          + -2 * (a i * M i j * a j)) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hi := (hm i).ne'
      have hj := (hm j).ne'
      rw [hs j i]
      field_simp
      ring
    rw [e3]
    simp only [Finset.sum_add_distrib, e1, e2, zero_add]
    simp only [← Finset.mul_sum]
  have nn : ∀ (a : ι → ℚ) i j, 0 ≤ M i j * m i * m j * (a i / m i - a j / m j) ^ 2 := by
    intro a i j
    by_cases h : i = j
    · subst h; simp
    · have h1 := hp i j h
      have h2 := hm i
      have h3 := hm j
      positivity
  have ker : ∀ a : ι → ℚ, ∑ i, ∑ j, a i * M i j * a j = 0 → ∃ c : ℚ, ∀ i, a i = c * m i := by
    intro a ha
    have hk := key a
    rw [ha, mul_zero] at hk
    have hz : ∀ i j, M i j * m i * m j * (a i / m i - a j / m j) ^ 2 = 0 := by
      intro i j
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => Finset.sum_nonneg fun j _ => nn a i j)).1 hk i (Finset.mem_univ i)
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => nn a i j)).1 h1 j (Finset.mem_univ j)
    rcases isEmpty_or_nonempty ι with he | ⟨⟨i0⟩⟩
    · exact ⟨0, fun i => he.elim i⟩
    · refine ⟨a i0 / m i0, fun i => ?_⟩
      have hS : {i | a i / m i = a i0 / m i0} = Set.univ := by
        by_contra hne
        obtain ⟨i, hi, j, hj, hM⟩ := hc {i | a i / m i = a i0 / m i0} ⟨i0, rfl⟩ hne
        have h := hz i j
        have h2 := (hm i).ne'
        have h3 := (hm j).ne'
        simp only [mul_eq_zero, hM, h2, h3, false_or, pow_eq_zero_iff two_ne_zero, sub_eq_zero] at h
        exact hj (h.symm.trans hi)
      have h : a i / m i = a i0 / m i0 := (Set.ext_iff.1 hS i).2 trivial
      rw [← h, div_mul_cancel₀ _ (hm i).ne']
  refine ⟨fun a => ?_, fun a => ⟨ker a, ?_⟩, fun a ha => ker a ?_⟩
  · have h1 := key a
    have h2 : 0 ≤ ∑ i, ∑ j, M i j * m i * m j * (a i / m i - a j / m j) ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => nn a i j
    linarith
  · rintro ⟨c, h⟩
    refine Finset.sum_eq_zero fun i _ => ?_
    have : ∑ j, a i * M i j * a j = a i * c * ∑ j, M i j * m j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [h j]; ring
    rw [this, h0, mul_zero]
  · have h1 : ∑ i, m i * ∑ j, M i j * a j = 0 := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      have : ∑ i, m i * (M i j * a j) = a j * ∑ i, M j i * m i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hs i j]; ring
      rw [this, h0, mul_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => mul_nonneg (hm i).le (ha i))).1 h1 i (Finset.mem_univ i)
    have h3 : ∑ j, M i j * a j = 0 := (mul_eq_zero.1 h2).resolve_left (hm i).ne'
    simp only [mul_assoc]
    rw [← Finset.mul_sum, h3, mul_zero]
