import OMAReductions.R_Erdos567_erdos_567_parts_ii_R1_H2_R2

open scoped Classical
open Finset

private lemma degree_bound (d n : ℕ) (hn : 0 < n)
    (h : d.choose 3 ≤ 4 * n ^ 2) : d ^ 3 ≤ 648 * n ^ 2 := by
  have b := Nat.pow_sub_le_descFactorial d 3
  rw [Nat.descFactorial_eq_factorial_mul_choose] at b
  change (d + 1 - 3) ^ 3 ≤ 6 * d.choose 3 at b
  by_cases hd : d < 3
  · have := Nat.pow_le_pow_left (show d ≤ 2 by omega) 3
    have hp : 0 < n ^ 2 := by positivity
    omega
  calc
    d ^ 3 ≤ (3 * (d + 1 - 3)) ^ 3 := Nat.pow_le_pow_left (by omega) _
    _ ≤ 648 * n ^ 2 := by rw [mul_pow]; omega

theorem OMA.solution : OMA.R_Erdos567_erdos_567_parts_ii_R1_H2_R2.H1 := by
  refine ⟨41472, ?_⟩
  intro k hk m C grid
  by_cases hm : m = 0
  · exact ⟨∅, by simp [hm], fun _ _ _ => by simp [hm]⟩
  let n := k * m
  have hn : 0 < n := Nat.mul_pos (by omega) (by omega)
  let U : Finset (Fin n) := univ
  have hu : U.card = n := by simp [U]
  let N := fun z : Fin n => U.filter (C.Adj z)
  let B := U.filter fun z => 4 * n ^ 2 < (N z).card.choose 3
  let R := fun (z : Fin n) (t : Finset (Fin n)) => t ⊆ N z
  have count : B.card * (4 * n ^ 2) ≤ (U.powersetCard 3).card * 2 := by
    apply Finset.card_mul_le_card_mul R
    · intro z hz
      apply le_trans (Nat.le_of_lt (mem_filter.mp hz).2)
      rw [← card_powersetCard]
      apply card_le_card
      intro t ht
      obtain ⟨sub, sz⟩ := mem_powersetCard.mp ht
      exact (mem_bipartiteAbove R).mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, sz⟩, sub⟩
    · intro t ht
      by_contra! big
      obtain ⟨s, sub, sz⟩ := exists_subset_card_eq (show 3 ≤ _ from big)
      let a := s.orderEmbOfFin sz
      let b := t.orderEmbOfFin (mem_powersetCard.mp ht).2
      have adj : ∀ i j, C.Adj (a i) (b j) := by
        intro i j
        have rel : t ⊆ N (a i) := ((mem_bipartiteBelow R).mp
          (sub (s.orderEmbOfFin_mem sz i))).2
        exact (mem_filter.mp (rel (t.orderEmbOfFin_mem _ j))).2
      exact grid ⟨a, b, a.injective, b.injective, fun i j => (adj i j).ne, adj⟩
  rw [card_powersetCard, hu] at count
  have half : 2 * B.card ≤ n := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2 * n ^ 2 by positivity)
    calc
      _ = B.card * (4 * n ^ 2) := by ring
      _ ≤ n ^ 3 * 2 := count.trans (Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _))
      _ = _ := by ring
  let S := U \ B
  have hs : n ≤ 2 * S.card := by
    have := le_card_sdiff B U
    unfold S
    omega
  refine ⟨S, hs, ?_⟩
  intro T sub small
  have bound : 4 * (T.biUnion N).card ≤ n := by
    by_cases emp : T = ∅
    · simp [emp]
    obtain ⟨z, hz, maxz⟩ := exists_max_image T (fun x => (N x).card) (nonempty_iff_ne_empty.mpr emp)
    have low : (N z).card.choose 3 ≤ 4 * n ^ 2 := by
      by_contra! high
      exact (mem_sdiff.mp (sub hz)).2 (mem_filter.mpr ⟨mem_univ _, high⟩)
    have union_le : (T.biUnion N).card ≤ T.card * (N z).card := by
      apply card_biUnion_le.trans
      simpa using sum_le_sum (s := T) (f := fun x => (N x).card)
        (g := fun _ => (N z).card) maxz
    apply (Nat.mul_le_mul_left 4 union_le).trans
    apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
    calc
      _ = 64 * (T.card ^ 3 * (N z).card ^ 3) := by ring
      _ ≤ 64 * (m * (648 * n ^ 2)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul small (degree_bound _ _ hn low))
      _ = 41472 * m * n ^ 2 := by ring
      _ ≤ k * m * n ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk)
      _ = n ^ 3 := by change n * n ^ 2 = _; ring
  have pool : S \ T.biUnion N ⊆ S.filter (fun y => ∀ z ∈ T, ¬ C.Adj y z) := by
    intro y hy
    obtain ⟨ys, safe⟩ := mem_sdiff.mp hy
    exact mem_filter.mpr ⟨ys, fun z hz h => safe (mem_biUnion.mpr
      ⟨z, hz, mem_filter.mpr ⟨mem_univ _, h.symm⟩⟩)⟩
  apply le_trans _ (card_le_card pool)
  have large : 12 * m ≤ n := Nat.mul_le_mul_right _ (by omega)
  have := le_card_sdiff (T.biUnion N) S
  omega
