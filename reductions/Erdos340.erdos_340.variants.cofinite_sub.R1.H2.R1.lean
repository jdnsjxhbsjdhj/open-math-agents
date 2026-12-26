import OMAReductions.R_Erdos340_erdos_340_variants_cofinite_sub_R1

namespace OMA.R_Erdos340_erdos_340_variants_cofinite_sub_R1_H2_R1

open Finset

/-- Every skipped integer above the seed was blocked by an earlier pair sum.
This is the finite maximality property of the greedy construction. -/
def H1 : Prop :=
  ∀ x : ℕ, 1 < x → x ∉ Set.range greedySidon →
    ∃ b c d : ℕ, b ∈ Set.range greedySidon ∧ c ∈ Set.range greedySidon ∧
      d ∈ Set.range greedySidon ∧ b < x ∧ c < x ∧ d < x ∧ x + d = b + c

/-- For each large shift one can choose an anchor a so that the prefix below
a + n, with a deleted, has no pair sum in the translate of the full prefix
by a + n. This only excludes collisions away from the anchor. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, ∃ a ∈ Set.range greedySidon,
    ∀ b c d : ℕ, b ∈ Set.range greedySidon → c ∈ Set.range greedySidon →
      d ∈ Set.range greedySidon → b < a + n → c < a + n → d < a + n →
      b ≠ a → c ≠ a → a + n + d ≠ b + c

lemma last_mem (k : ℕ) : greedySidon k ∈ (greedySidon.aux k).1.1 := by
  cases k with
  | zero => exact mem_singleton_self _
  | succ j => exact mem_union_right _ (mem_singleton_self _)

lemma greedy_increasing : StrictMono greedySidon := by
  apply strictMono_nat_of_lt_succ
  intro k
  have mem := last_mem k
  have ne : (greedySidon.aux k).1.1.Nonempty := ⟨_, mem⟩
  let A := (greedySidon.aux k).1
  let m := if h : A.1.Nonempty then A.1.max' h + 1 else greedySidon k
  have bound : greedySidon k < m := by
    dsimp only [m]
    rw [dif_pos ne]
    exact Nat.lt_succ_of_le (le_max' _ _ mem)
  exact lt_of_lt_of_le bound (greedySidon.go A.1 A.2 m).property.1

lemma prefix_index (k y : ℕ) (hy : y ∈ (greedySidon.aux k).1.1) :
    ∃ i ≤ k, greedySidon i = y := by
  induction k with
  | zero =>
    change y ∈ ({1} : Finset ℕ) at hy
    exact ⟨0, le_rfl, (mem_singleton.mp hy).symm⟩
  | succ k ih =>
    change y ∈ (greedySidon.aux k).1.1 ∪ {greedySidon (k + 1)} at hy
    rcases mem_union.mp hy with h | h
    · obtain ⟨i, hi, he⟩ := ih h
      exact ⟨i, Nat.le_succ_of_le hi, he⟩
    · exact ⟨k + 1, le_rfl, (mem_singleton.mp h).symm⟩

/-- At the first step that passes x, the search tried x and could not insert it. -/
lemma skipped_has_collision : H1 := by
  intro x hx hskip
  have hex : ∃ j : ℕ, x < greedySidon j :=
    ⟨x + 1, lt_of_lt_of_le (Nat.lt_succ_self x) (greedy_increasing.id_le _)⟩
  have hnext := Nat.find_spec hex
  have hmin : ∀ i < Nat.find hex, ¬ x < greedySidon i :=
    fun _ hi => Nat.find_min hex hi
  generalize Nat.find hex = j at hnext hmin
  cases j with
  | zero =>
    change x < 1 at hnext
    omega
  | succ k =>
    have hprev : greedySidon k < x :=
      lt_of_le_of_ne (le_of_not_gt (hmin k (Nat.lt_succ_self k)))
        (fun he => hskip ⟨k, he⟩)
    let A := (greedySidon.aux k).1
    have ne : A.1.Nonempty := ⟨_, last_mem k⟩
    have earlier (y : ℕ) (hy : y ∈ A.1) : y ∈ Set.range greedySidon ∧ y < x := by
      obtain ⟨i, hi, rfl⟩ := prefix_index k y hy
      exact ⟨Set.mem_range_self i, lt_of_le_of_lt (greedy_increasing.monotone hi) hprev⟩
    by_contra noTriple
    have valid : IsSidon (↑(A.1 ∪ {x}) : Set ℕ) := by
      rw [coe_union, coe_singleton]
      refine (Set.IsSidon.insert A.2).2 (.inr ?_)
      intro d hd b hb
      obtain ⟨rd, ld⟩ := earlier d hd
      obtain ⟨rb, lb⟩ := earlier b hb
      refine ⟨by omega, ?_⟩
      intro c hc eq
      obtain ⟨rc, lc⟩ := earlier c hc
      exact noTriple ⟨b, c, d, rb, rc, rd, lb, lc, ld, eq⟩
    have upper : (greedySidon.go A.1 A.2 (A.1.max' ne + 1)).1 ≤ x := by
      unfold greedySidon.go
      rw [dif_pos ne]
      exact Nat.find_min' _ ⟨(earlier _ (max'_mem A.1 ne)).2,
        fun hm => hskip (earlier x hm).1, valid⟩
    change x < (greedySidon.go A.1 A.2
      (if h : A.1.Nonempty then A.1.max' h + 1 else greedySidon k)).1 at hnext
    rw [dif_pos ne] at hnext
    exact (not_lt_of_ge upper) hnext

theorem main : H1 → H2 → OMA.R_Erdos340_erdos_340_variants_cofinite_sub_R1.H2 := by
  intro blocked avoid
  have mono := greedy_increasing
  obtain ⟨N, hN⟩ := avoid
  refine ⟨max N 2, ?_⟩
  intro n hn
  obtain ⟨a, ha, clean⟩ := hN n (by omega)
  suffices pair : ∃ u ∈ Set.range greedySidon, u + n ∈ Set.range greedySidon by
    obtain ⟨u, ⟨i, rfl⟩, j, hj⟩ := pair
    have hij : i < j := mono.lt_iff_lt.mp (by omega)
    exact ⟨i, j - i, by omega, by rwa [Nat.add_sub_of_le hij.le]⟩
  by_cases hit : a + n ∈ Set.range greedySidon
  · exact ⟨a, ha, hit⟩
  obtain ⟨b, c, d, hb, hc, hd, lb, lc, ld, eq⟩ := blocked (a + n) (by omega) hit
  refine ⟨d, hd, ?_⟩
  by_cases eb : b = a
  · rwa [show d + n = c by omega]
  by_cases ec : c = a
  · rwa [show d + n = b by omega]
  exact (clean b c d hb hc hd lb lc ld eb ec eq).elim

end OMA.R_Erdos340_erdos_340_variants_cofinite_sub_R1_H2_R1
