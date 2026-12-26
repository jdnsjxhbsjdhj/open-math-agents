import OMAReductions.R_Erdos64_erdos_64_R1_H1_R5

namespace OMA.R_Erdos64_erdos_64_R1_H1_R5_H3_R1
open SimpleGraph
open scoped Classical

/-- Expand all masked traces simultaneously using one finite list of
rooted closed walks, allowing repeated vertices. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (n : ℕ),
    ∃ W : Finset (Σ v : V, G.Walk v v),
      (∀ p ∈ W, p.2.length = n) ∧
      ∀ S : Finset V, Matrix.trace ((Matrix.of fun x y : V => if G.Adj x y ∧ y ∈ S then (1 : ℤ) else 0) ^ n) =
        ∑ p ∈ W, if (Multiset.ofList p.2.support.tail).toFinset ⊆ S then (1 : ℤ) else 0

/-- Separate a dyadic spectral moment by a signed weighting of induced
subgraphs. The weights must balance on every lower-order inclusion event.
For example, alternating signs on the subsets of an n-set balance all
events involving fewer than n vertices. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    Nonempty V → (∀ v, G.degree v = 3) →
    ¬ (∃ S : Finset V, 2 ≤ S.card ∧ S.card + 2 ≤ Fintype.card V ∧
        (∑ u ∈ S, ((G.neighborFinset u) \ S).card) ≤ 3) → ¬ (∃ I T : Finset V, 2 ≤ I.card ∧
        (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) ∧
        (∀ u ∈ I, ∀ v, G.Adj u v → v ∈ T) ∧ T.card < I.card + 3) →
    (∀ D : Finset V, D.card = 4 →
        6 ≤ ∑ u ∈ D, ((G.neighborFinset u) ∩ D).card →
        ∃ m : V → V, ∀ v, v ∉ D → m v ∉ D ∧ G.Adj v (m v) ∧ m (m v) = v) →
    ∃ (k : ℕ) (a : Finset V → ℤ), 2 ≤ k ∧
      (∀ T : Finset V, T.card < 2 ^ k →
        (∑ S : Finset V, if T ⊆ S then a S else 0) = 0) ∧
      (∑ S : Finset V, a S * Matrix.trace ((Matrix.of fun x y : V => if G.Adj x y ∧ y ∈ S then (1 : ℤ) else 0) ^ (2 ^ k : ℕ))) ≠ 0

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H1_R5.H3 := by
  classical
  intro expand separate V G _ _ ne cubic cut poor matching
  obtain ⟨k,a,hk,bal,sep⟩ := separate V G ne cubic cut poor matching
  obtain ⟨W,lens,tr⟩ := expand V G (2 ^ k)
  by_contra bad
  apply sep
  simp_rw [tr, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro p hp
  have len := lens p hp
  let M := Multiset.ofList p.2.support.tail
  have size : M.card = 2 ^ k := by
    change p.2.support.tail.length = 2 ^ k
    simp [Walk.length_support, len]
  have small : M.toFinset.card < 2 ^ k := by
    rw [← size]
    apply lt_of_le_of_ne (Multiset.toFinset_card_le _)
    intro eq
    have nd : p.2.support.tail.Nodup :=
      Multiset.toFinset_card_eq_card_iff_nodup.mp eq
    have lower : 3 ≤ p.2.length := by
      rw [len]
      exact le_trans (by decide : 3 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hk)
    apply bad
    refine ⟨k,p.1,p.2,hk,Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_,lower⟩,len⟩
    rw [Walk.isPath_def, Walk.support_tail_of_not_nil _ (Walk.not_nil_iff_lt_length.mpr (by omega))]
    exact nd
  refine Eq.trans (Finset.sum_congr rfl ?_) (bal M.toFinset small)
  intro S _
  by_cases h : (Multiset.ofList p.2.support.tail).toFinset ⊆ S
  · rw [if_pos h, if_pos h, mul_one]
  · rw [if_neg h, if_neg h, mul_zero]

end OMA.R_Erdos64_erdos_64_R1_H1_R5_H3_R1
