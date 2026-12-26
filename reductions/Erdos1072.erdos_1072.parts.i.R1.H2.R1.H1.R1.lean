import OMAReductions.R_Erdos1072_erdos_1072_parts_i_R1_H2_R1

namespace OMA.R_Erdos1072_erdos_1072_parts_i_R1_H2_R1_H1_R1

open scoped Nat

/-- The middle factorial identity from Wilson's theorem. -/
def H1 : Prop :=
  ∀ m : ℕ, (4 * m + 1).Prime →
    ((2 * m)! : ZMod (4 * m + 1)) ^ 2 = -1

/-- A first moment bound on arbitrarily late intervals of primes in the
progression 1 mod 4. Count incidences with multiplicity across indices.
The two signs have respectively about p/2 and p/4 opportunities. -/
def H2 : Prop :=
  ∀ N : ℕ, ∃ X : ℕ,
    let S := (Finset.Icc N X).filter (fun m => (4 * m + 1).Prime)
    (∑ m ∈ S,
      (((Finset.Ico 1 (2 * m)).filter
        (fun k => (k ! : ZMod (4 * m + 1)) = -1)).card +
       ((Finset.Ico 1 m).filter
        (fun j => ((2 * j)! : ZMod (4 * m + 1)) = 1)).card)) < S.card

theorem main : H1 → H2 → OMA.R_Erdos1072_erdos_1072_parts_i_R1_H2_R1.H1 := by
  intro middle bound N
  obtain ⟨X, h⟩ := bound (N + 1)
  dsimp only at h
  by_contra fail
  apply (not_le_of_gt h)
  let S := (Finset.Icc (N + 1) X).filter (fun m => (4 * m + 1).Prime)
  calc
    S.card = ∑ _m ∈ S, (1 : ℕ) := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro m hm
      obtain ⟨hr, hp⟩ := Finset.mem_filter.mp hm
      obtain ⟨hl, _⟩ := Finset.mem_Icc.mp hr
      by_contra! few
      apply fail
      refine ⟨4 * m + 1, by omega, hp, ?_⟩
      intro k hk hhalf
      constructor
      · intro hn
        by_cases eq : k = 2 * m
        · subst k
          have hs := middle m hp
          rw [hn, neg_one_sq] at hs
          have hz : ((2 : ℕ) : ZMod (4 * m + 1)) = 0 := by
            push_cast
            rw [← one_add_one_eq_two]
            exact eq_neg_iff_add_eq_zero.mp hs
          have hd := (ZMod.natCast_eq_zero_iff 2 (4 * m + 1)).mp hz
          have := Nat.le_of_dvd (by decide : 0 < 2) hd
          omega
        apply (not_le_of_gt few)
        apply le_trans _ (Nat.le_add_right _ _)
        exact Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨hk, by omega⟩, hn⟩⟩
      · rintro hlt ⟨j, hj⟩ hone
        apply (not_le_of_gt few)
        apply le_trans _ (Nat.le_add_left _ _)
        exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by rwa [show 2 * j = k by omega]⟩⟩

end OMA.R_Erdos1072_erdos_1072_parts_i_R1_H2_R1_H1_R1
