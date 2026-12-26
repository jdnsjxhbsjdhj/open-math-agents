import OMAReductions.R_Erdos13_erdos_13_variants_general_R3_H2_R1_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos13_erdos_13_variants_general_R3_H2_R1_H2_R1.H1 := by
  intro r u L h hr hd B sub bc
  let D := Icc u (u + L) \ B
  have dc : D.card = h := by
    unfold D
    rw [card_sdiff_of_subset sub, Nat.card_Icc]
    omega
  induction r, hr using Nat.le_induction with
  | base =>
    intro s hs
    obtain ⟨lo, hi⟩ := mem_Icc.mp hs
    let T := Icc (max u (s - (u + L))) (min (u + L) (s - u))
    have tc : 2 * h < T.card := by
      unfold T
      rw [Nat.card_Icc]
      omega
    have ex : ∃ x ∈ T, x ∈ B ∧ s - x ∈ B := by
      by_contra! bad
      have incl : T ⊆ D ∪ D.image (fun y => s - y) := by
        intro x hx
        obtain ⟨a, b⟩ := mem_Icc.mp hx
        by_cases xb : x ∈ B
        · exact mem_union.mpr (.inr (mem_image.mpr ⟨s - x,
            mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, bad x hx xb⟩,
            by omega⟩))
        · exact mem_union.mpr (.inl (mem_sdiff.mpr
            ⟨mem_Icc.mpr ⟨by omega, by omega⟩, xb⟩))
      have bound := (card_le_card incl).trans (card_union_le _ _)
      have img : (D.image (fun y => s - y)).card ≤ D.card := card_image_le
      omega
    obtain ⟨x, hx, xb, yb⟩ := ex
    have := (mem_Icc.mp hx).2
    refine ⟨![x, s - x], ?_, ?_⟩
    · intro i
      fin_cases i
      · exact xb
      · exact yb
    · rw [Fin.sum_univ_two]
      change x + (s - x) = s
      omega
  | succ n hn ih =>
    intro s hs
    obtain ⟨lo, hi⟩ := mem_Icc.mp hs
    rw [Nat.succ_mul] at lo hi
    have width : n * (u + h) + h ≤ n * (u + L - h) := by
      have p := Nat.mul_le_mul_left n (show u + h + h ≤ u + L - h by omega)
      rw [Nat.mul_add n (u + h)] at p
      have q := Nat.mul_le_mul_right h hn
      omega
    let T := Icc (max u (s - n * (u + L - h))) (min (u + L) (s - n * (u + h)))
    have tc : h < T.card := by
      unfold T
      rw [Nat.card_Icc]
      omega
    have ex : ∃ x ∈ T, x ∈ B := by
      by_contra! bad
      have incl : T ⊆ D := by
        intro x hx
        obtain ⟨a, b⟩ := mem_Icc.mp hx
        exact mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, bad x hx⟩
      have := card_le_card incl
      omega
    obtain ⟨x, hx, xb⟩ := ex
    obtain ⟨a, b⟩ := mem_Icc.mp hx
    obtain ⟨f, hf, e⟩ := ih (s - x) (mem_Icc.mpr ⟨by omega, by omega⟩)
    refine ⟨Fin.cons x f, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using xb
      | succ j => simpa using hf j
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, e]
      omega
