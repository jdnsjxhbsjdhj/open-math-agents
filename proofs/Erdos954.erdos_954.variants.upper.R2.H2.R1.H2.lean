import OMAReductions.R_Erdos954_erdos_954_variants_upper_R2_H2_R1

open Erdos954

theorem OMA.solution : OMA.R_Erdos954_erdos_954_variants_upper_R2_H2_R1.H2 := by
  have stable (k i : ℕ) (hi : i ≤ k + 1) : rosenAux k i = rosen i := by
    unfold rosen
    by_cases h : k < i
    · rw [show i = k + 1 by omega, rosenAux]
      simp only [if_neg (show k + 1 ≠ k + 2 by omega)]
    · induction k with
      | zero => rw [show i = 0 by omega]
      | succ k ih =>
        by_cases he : i = k + 1
        · rw [he]
        rw [rosenAux]
        simp only [if_neg (show i ≠ k + 2 by omega)]
        exact ih (by omega) (by omega)
  have greedy (k : ℕ) :
      rosen (k + 2) = sInf {x : ℕ | pairCount rosen (k + 1) x < x} := by
    rw [← stable (k + 1) (k + 2) le_rfl, rosenAux]
    simp only [if_pos rfl]
    apply congrArg (fun s : Set ℕ => sInf s)
    ext x
    have eq : pairCount (rosenAux k) (k + 1) x = pairCount rosen (k + 1) x := by
      unfold pairCount
      congr 1
      apply Finset.filter_congr
      intro p hp
      simp only [Finset.mem_product, Finset.mem_range] at hp
      rw [stable k p.1 (by omega), stable k p.2 (by omega)]
    simp only [Set.mem_setOf_eq, eq]
  have deficit (k : ℕ) : pairCount rosen (k + 1) (rosen (k + 2)) < rosen (k + 2) := by
    rw [greedy k]
    apply Nat.sInf_mem (s := {x : ℕ | pairCount rosen (k + 1) x < x})
    refine ⟨(k + 2) * (k + 2) + 1, ?_⟩
    change pairCount _ _ _ < _
    unfold pairCount
    apply Nat.lt_succ_of_le
    exact (Finset.card_filter_le _ _).trans (by
      rw [Finset.card_product, Finset.card_range])
  have before (m x : ℕ) (hx : x < rosen (m + 1)) : x ≤ pairCount rosen m x := by
    cases m with
    | zero => rw [rosen_one] at hx; omega
    | succ k =>
      by_contra! h
      rw [greedy k] at hx
      exact (Nat.not_le_of_lt hx) (Nat.sInf_le h)
  change StrictMono rosen
  apply strictMono_nat_of_lt_succ
  intro n
  cases n with
  | zero => simp [rosen_zero, rosen_one]
  | succ k =>
    let x := rosen (k + 2)
    have hd : pairCount rosen (k + 1) x < x := deficit k
    have hle : rosen (k + 1) ≤ x := by
      by_contra! h
      apply (Nat.not_le_of_lt hd)
      apply (before k x h).trans
      unfold pairCount
      apply Finset.card_le_card
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
      exact ⟨⟨by omega, by omega⟩, hp.2⟩
    apply lt_of_le_of_ne hle
    intro he
    have hb := before k (x - 1) (by omega)
    -- At the old minimum, the new pair (0,k+1) supplies the missing unit.
    have inc : pairCount rosen k (x - 1) < pairCount rosen (k + 1) x := by
      unfold pairCount
      apply Finset.card_lt_card
      constructor
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
        exact ⟨⟨by omega, by omega⟩, hp.2.1, hp.2.2.1, by omega⟩
      · intro sub
        have bad := sub (x := (0, k + 1)) (by simp [rosen_zero, he])
        simp at bad
    omega
