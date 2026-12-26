import OMAReductions.R_oeis_a239936_R1_H2_R1
import Mathlib

open OMA.S_oeis_a239936

private lemma multiset_eq_zero_of_sum_zero {M : Multiset ℕ} (hpos : ∀ x ∈ M, 0 < x)
    (hsum : M.sum = 0) : M = 0 := by
  by_contra hne
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
  have hle : a ≤ M.sum := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) a ha
  have := hpos a ha
  omega

private lemma p_one : p 1 = 1 := by unfold p; decide

private lemma p_two : p 2 = 2 := by
  unfold p
  let π1 : Nat.Partition 2 := ⟨{2}, by simp, by simp⟩
  let π2 : Nat.Partition 2 := ⟨{1, 1}, by simp, by simp⟩
  have hclass : ∀ π : Nat.Partition 2, π = π1 ∨ π = π2 := by
    intro π
    have hne : π.parts ≠ 0 := by
      intro hz
      have hs := π.parts_sum
      rw [hz] at hs
      simp at hs
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
    have hapos : 0 < a := π.parts_pos ha
    have hcons : π.parts = a ::ₘ π.parts.erase a := (Multiset.cons_erase ha).symm
    have hsum1 : a + (π.parts.erase a).sum = 2 := by
      have hs := π.parts_sum
      rwa [hcons, Multiset.sum_cons] at hs
    have ha_cases : a = 2 ∨ a = 1 := by omega
    rcases ha_cases with rfl | rfl
    · left
      ext1
      have h0 : π.parts.erase 2 = 0 :=
        multiset_eq_zero_of_sum_zero
          (fun x hx => π.parts_pos (Multiset.mem_of_mem_erase hx)) (by omega)
      rw [hcons, h0]
      rfl
    · right
      ext1
      let R := π.parts.erase 1
      have hRsum : R.sum = 1 := by dsimp [R]; omega
      have hRne : R ≠ 0 := by intro hz; rw [hz] at hRsum; simp at hRsum
      obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero hRne
      have hbpos : 0 < b := π.parts_pos (Multiset.mem_of_mem_erase hb)
      have hRcons : R = b ::ₘ R.erase b := (Multiset.cons_erase hb).symm
      have hbsum : b + (R.erase b).sum = 1 := by
        rw [hRcons, Multiset.sum_cons] at hRsum
        exact hRsum
      have hb1 : b = 1 := by omega
      subst hb1
      have h0 : R.erase 1 = 0 :=
        multiset_eq_zero_of_sum_zero
          (fun x hx => π.parts_pos (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hx)))
          (by omega)
      change π.parts = {1, 1}
      rw [hcons, show π.parts.erase 1 = R from rfl, hRcons, h0]
      rfl
  let e : Nat.Partition 2 ≃ Bool :=
    { toFun := fun π => decide (2 ∈ π.parts)
      invFun := fun b => cond b π1 π2
      left_inv := fun π => by
        rcases hclass π with rfl | rfl <;> simp [π1, π2]
      right_inv := fun b => by
        cases b
        · simp [π2]
        · simp [π1] }
  rw [Fintype.card_congr e, Fintype.card_bool]

theorem OMA.solution : OMA.R_oeis_a239936_R1_H2_R1.H1 := by
  intro n hn h
  rcases h with h1 | h2
  · refine ⟨1, by omega, by omega, ?_⟩
    rwa [p_one, add_comm]
  · refine ⟨2, by omega, by omega, ?_⟩
    rwa [p_two, add_comm]
