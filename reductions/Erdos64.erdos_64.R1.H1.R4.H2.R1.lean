import OMAReductions.R_Erdos64_erdos_64_R1_H1_R4

namespace OMA.R_Erdos64_erdos_64_R1_H1_R4_H2_R1
open SimpleGraph

/-- Maximize the number of bichromatic edges. Flipping a singleton gives
the matching property and flipping S gives the boundary inequality. -/
def H1 : Prop :=
  ∀ (n : ℕ) (K : SimpleGraph (Fin n)) [DecidableRel K.Adj],
    (∀ v, K.degree v = 3) →
    ∃ c : Fin n → Bool,
      (∀ u, ((K.neighborFinset u).filter (fun v => c v = c u)).card ≤ 1) ∧
      ∀ S : Finset (Fin n),
        (∑ u ∈ S, (((K.neighborFinset u) \ S).filter (fun v => (c v == c u) = true)).card) ≤
        (∑ u ∈ S, (((K.neighborFinset u) \ S).filter (fun v => (c v == c u) = false)).card)

/-- In a dyadic-free cubic graph with a maximum cut, find a region
with at least three vertices of each color where the number of outgoing
bichromatic edges plus the number of internal matching edges is at most two. -/
def H2 : Prop :=
  ∀ (n : ℕ) (K : SimpleGraph (Fin n)) [DecidableRel K.Adj],
    Nonempty (Fin n) → (∀ v, K.degree v = 3) →
    (¬ ∃ (k : ℕ) (v : Fin n) (w : K.Walk v v),
      2 ≤ k ∧ w.IsCycle ∧ w.length = 2 ^ k) →
    ∀ c : Fin n → Bool,
      (∀ u, ((K.neighborFinset u).filter (fun v => c v = c u)).card ≤ 1) →
      (∀ S : Finset (Fin n),
        (∑ u ∈ S, (((K.neighborFinset u) \ S).filter (fun v => (c v == c u) = true)).card) ≤
        (∑ u ∈ S, (((K.neighborFinset u) \ S).filter (fun v => (c v == c u) = false)).card)) →
      ∃ S : Finset (Fin n), 3 ≤ (S.filter (fun v => c v = true)).card ∧
        3 ≤ (S.filter (fun v => c v = false)).card ∧
        2 * (∑ u ∈ S, (((K.neighborFinset u) \ S).filter (fun v => (c v == c u) = false)).card) +
        (∑ u ∈ S, ((K.neighborFinset u).filter (fun v => v ∈ S ∧ c v = c u)).card) ≤ 4

lemma pair {n : ℕ} (K : SimpleGraph (Fin n)) [DecidableRel K.Adj]
    (c : Fin n → Bool)
    (h : ∀ u, ((K.neighborFinset u).filter (fun v => c v = c u)).card ≤ 1)
    (S : Finset (Fin n)) (b : Bool) (sz : 3 ≤ (S.filter (fun v => c v = b)).card) :
    ∃ P ⊆ S.filter (fun v => c v = b), 2 ≤ P.card ∧
      ∀ u ∈ P, ∀ v ∈ P, ¬ K.Adj u v := by
  let A := S.filter (fun v => c v = b)
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < A.card from by change 3 ≤ A.card at sz; omega)
  have ex : ∃ y ∈ A.erase x, ¬ K.Adj x y := by
    by_contra! bad
    have sub : A.erase x ⊆ (K.neighborFinset x).filter (fun v => c v = c x) := by
      intro y hy
      exact Finset.mem_filter.mpr ⟨(K.mem_neighborFinset _ _).mpr (bad y hy),
        (Finset.mem_filter.mp (Finset.mem_of_mem_erase hy)).2.trans
          (Finset.mem_filter.mp hx).2.symm⟩
    have small := (Finset.card_le_card sub).trans (h x)
    rw [Finset.card_erase_of_mem hx] at small
    change 3 ≤ A.card at sz
    omega
  obtain ⟨y, hy, e⟩ := ex
  obtain ⟨ne, ya⟩ := Finset.mem_erase.mp hy
  refine ⟨{x,y}, Finset.insert_subset hx (Finset.singleton_subset_iff.mpr ya),
    by simp [ne.symm], ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rintro u (rfl | rfl) v (rfl | rfl)
  · exact K.loopless.irrefl _
  · exact e
  · exact fun a => e a.symm
  · exact K.loopless.irrefl _

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H1_R4.H2 := by
  intro select sparse n K inst hn deg cut
  by_contra bad
  obtain ⟨c, matchBound, flipBound⟩ := select n K deg
  obtain ⟨S, hl, hr, small⟩ := sparse n K hn deg bad c matchBound flipBound
  let A := fun b : Bool => S.filter (fun v => c v = b)
  have sep : Disjoint (A true) (A false) := by
    apply Finset.disjoint_left.mpr
    intro v hv hw
    exact (by decide : true ≠ false) ((Finset.mem_filter.mp hv).2.symm.trans (Finset.mem_filter.mp hw).2)
  have lower := cut _ _ sep (pair K c matchBound S true hl) (pair K c matchBound S false hr)
  let f := fun u => ((K.neighborFinset u) \ S).card +
    ((K.neighborFinset u).filter (fun v => v ∈ S ∧ c v = c u)).card
  have side (b : Bool) :
      (∑ u ∈ A b, (K.neighborFinset u \ A (!b)).card) ≤ ∑ u ∈ A b, f u := by
    apply Finset.sum_le_sum
    intro u hu
    apply le_trans _ (Finset.card_union_le (K.neighborFinset u \ S)
      ((K.neighborFinset u).filter (fun v => v ∈ S ∧ c v = c u)))
    apply Finset.card_le_card
    intro v hv
    obtain ⟨mem, out⟩ := Finset.mem_sdiff.mp hv
    by_cases hs : v ∈ S
    · apply Finset.mem_union_right
      refine Finset.mem_filter.mpr ⟨mem, hs, ?_⟩
      rw [(Finset.mem_filter.mp hu).2]
      have diff : c v ≠ !b := fun eq => out (Finset.mem_filter.mpr ⟨hs, eq⟩)
      cases b <;> cases hcv : c v <;> simp [hcv] at diff ⊢
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨mem, hs⟩)
  have bound := lower.trans (Nat.add_le_add (side true) (side false))
  have cover : A true ∪ A false = S := by
    ext v
    cases hcv : c v <;> simp [A, hcv]
  rw [← Finset.sum_union sep, cover] at bound
  have count : (∑ u ∈ S, (((K.neighborFinset u) \ S).filter (fun v => (c v == c u) = true)).card) +
        (∑ u ∈ S, (((K.neighborFinset u) \ S).filter (fun v => (c v == c u) = false)).card) +
        (∑ u ∈ S, ((K.neighborFinset u).filter (fun v => v ∈ S ∧ c v = c u)).card) = ∑ u ∈ S, f u := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    unfold f
    congr 1
    simpa using Finset.card_filter_add_card_filter_not
      (s := K.neighborFinset u \ S) (p := fun v => (c v == c u) = true)
  have flip := flipBound S
  omega

end OMA.R_Erdos64_erdos_64_R1_H1_R4_H2_R1
