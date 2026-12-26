import OMAReductions.R_Erdos128_erdos_128_R1_H2_R3_H1_R1_H2_R2_H2_R1

/-!
Proof of `OMA.R_Erdos128_erdos_128_R1_H2_R3_H1_R1_H2_R2_H2_R1.H1`:
Every finite set `B` of cardinality at least `s` contains a subset `T` of cardinality `s`
whose average weight is at most the average weight of `B`, i.e.,
`B.card * ∑ v ∈ T, w v ≤ s * ∑ v ∈ B, w v`.
We prove this by iteratively removing a maximum-weight element from `B` until size `s` is reached.
-/

private lemma select_low_aux {V : Type} (w : V → ℕ) (s : ℕ) :
    ∀ n : ℕ, ∀ B : Finset V, B.card = n → s ≤ n →
      ∃ T : Finset V, T ⊆ B ∧ T.card = s ∧
        B.card * (∑ v ∈ T, w v) ≤ s * (∑ v ∈ B, w v) := by
  intro n
  induction n with
  | zero =>
    intro B hB hs
    have hs0 : s = 0 := by omega
    subst hs0
    have hB0 : B = ∅ := Finset.card_eq_zero.mp hB
    subst hB0
    exact ⟨∅, Finset.Subset.refl _, rfl, by simp⟩
  | succ m ih =>
    intro B hB hs
    by_cases hsm : s = m + 1
    · subst hsm
      exact ⟨B, Finset.Subset.refl _, hB, by rw [hB]⟩
    · have hsle : s ≤ m := by omega
      have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v0, hv0B, hv0max⟩ := Finset.exists_max_image B w hBne
      classical
      let B' : Finset V := B.erase v0
      have hB'sub : B' ⊆ B := Finset.erase_subset v0 B
      have hB'card : B'.card = m := by
        rw [Finset.card_erase_of_mem hv0B, hB]
        omega
      have hsum_split : ∑ v ∈ B', w v + w v0 = ∑ v ∈ B, w v :=
        Finset.sum_erase_add B w hv0B
      have hsum_le_max : ∑ v ∈ B, w v ≤ B.card * w v0 := by
        calc
          ∑ v ∈ B, w v ≤ ∑ _v ∈ B, w v0 := Finset.sum_le_sum (fun v hv => hv0max v hv)
          _ = B.card * w v0 := by simp
      have hstep : B.card * (∑ v ∈ B', w v) ≤ B'.card * (∑ v ∈ B, w v) := by
        have h1 : B.card * (∑ v ∈ B', w v) + B.card * w v0 = B.card * (∑ v ∈ B, w v) := by
          rw [← Nat.mul_add, hsum_split]
        have h2 : B.card * (∑ v ∈ B, w v) = B'.card * (∑ v ∈ B, w v) + ∑ v ∈ B, w v := by
          rw [hB, hB'card, Nat.succ_mul]
        omega
      obtain ⟨T, hTB', hTcard, hTwt⟩ := ih B' hB'card hsle
      refine ⟨T, hTB'.trans hB'sub, hTcard, ?_⟩
      by_cases hm0 : m = 0
      · subst hm0
        have hs0 : s = 0 := by omega
        subst hs0
        have hT0 : T = ∅ := Finset.card_eq_zero.mp hTcard
        subst hT0
        simp
      · have hmpos : 0 < B'.card := by omega
        have hmul :
            B'.card * (B.card * (∑ v ∈ T, w v)) ≤ B'.card * (s * (∑ v ∈ B, w v)) := by
          calc
            B'.card * (B.card * (∑ v ∈ T, w v))
                = B.card * (B'.card * (∑ v ∈ T, w v)) := by ring
            _ ≤ B.card * (s * (∑ v ∈ B', w v)) := Nat.mul_le_mul_left _ hTwt
            _ = s * (B.card * (∑ v ∈ B', w v)) := by ring
            _ ≤ s * (B'.card * (∑ v ∈ B, w v)) := Nat.mul_le_mul_left _ hstep
            _ = B'.card * (s * (∑ v ∈ B, w v)) := by ring
        exact Nat.le_of_mul_le_mul_left hmul hmpos

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R3_H1_R1_H2_R2_H2_R1.H1 := by
  intro V B w s hs
  exact select_low_aux w s B.card B rfl hs
