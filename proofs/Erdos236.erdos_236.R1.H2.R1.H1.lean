import OMAReductions.R_Erdos236_erdos_236_R1_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos236_erdos_236_R1_H2_R1.H1 := by
  intro K L hK hL A hA dense
  let D := Icc 1 (2 * K)
  let F := fun d : ℕ => A.filter (fun k => k + d ∈ A)
  let U := D.biUnion F
  have hp : 0 < 2 * K := by omega
  -- Two elements missed by all the translates cannot share a block.
  have sep : ∀ x ∈ A \ U, ∀ y ∈ A, x < y → x + 2 * K < y := by
    intro x hx y hy hxy
    obtain ⟨ha, hu⟩ := mem_sdiff.mp hx
    by_contra! h
    apply hu
    exact mem_biUnion.mpr ⟨y - x, mem_Icc.mpr (by omega),
      mem_filter.mpr ⟨ha, by rwa [Nat.add_sub_of_le hxy.le]⟩⟩
  have blocks : (A \ U).card ≤ L / (2 * K) + 1 := by
    rw [← card_range (L / (2 * K) + 1)]
    apply card_le_card_of_injOn (fun x => x / (2 * K))
    · intro x hx
      have h := mem_range.mp (hA (mem_sdiff.mp hx).1)
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : x ≤ L)))
    · intro x hx y hy he
      change x / (2 * K) = y / (2 * K) at he
      have ex := Nat.mod_add_div x (2 * K)
      rw [he] at ex
      have ey := Nat.mod_add_div y (2 * K)
      have mx := Nat.mod_lt x hp
      have my := Nat.mod_lt y hp
      rcases lt_trichotomy x y with h | h | h
      · have := sep x hx y (mem_sdiff.mp hy).1 h
        omega
      · exact h
      · have := sep y hy x (mem_sdiff.mp hx).1 h
        omega
  obtain ⟨d, hd, hm⟩ := exists_max_image D (fun i => (F i).card)
    ⟨1, mem_Icc.mpr (by omega)⟩
  refine ⟨d, hd, ?_⟩
  have cover : U.card ≤ 2 * K * (F d).card := by
    have hc : D.card = 2 * K := by simp [D, Nat.card_Icc]
    exact (card_biUnion_le_card_mul D F _ hm).trans (by rw [hc])
  have count : A.card ≤ (L / (2 * K) + 1) + 2 * K * (F d).card := by
    have sub : A ⊆ (A \ U) ∪ U := by
      intro x hx
      simp only [mem_union, mem_sdiff]
      tauto
    exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add blocks cover))
  have bound := dense.trans_le (Nat.mul_le_mul_left K count)
  have div := Nat.mul_div_le L (2 * K)
  change L ≤ 8 * K ^ 2 * (F d).card
  rw [show K * (L / (2 * K) + 1 + 2 * K * (F d).card) =
    K * (L / (2 * K)) + K + 2 * (K ^ 2 * (F d).card) by ring] at bound
  rw [mul_assoc] at div
  rw [mul_assoc]
  omega
