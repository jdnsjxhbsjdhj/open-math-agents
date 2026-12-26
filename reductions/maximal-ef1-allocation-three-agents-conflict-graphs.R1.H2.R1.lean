import OMAReductions.R_maximal_ef1_allocation_three_agents_conflict_graphs_R1

/-!
# Reduction of `maximal-ef1-allocation-three-agents-conflict-graphs.R1.H2`

Resolves the base cases `1 ≤ m ≤ 3` inline by assigning each good to a distinct agent as a
singleton bundle (allocating all goods, hence trivially feasible, maximal, and EF1), and
splits the remaining orders into:
- `H1`: order `m = 4` (solvable by round-robin plus greedy completion),
- `H2`: orders `m ≥ 5`.
-/

namespace OMA.R_maximal_ef1_allocation_three_agents_conflict_graphs_R1_H2_R1

open OMA.S_maximal_ef1_allocation_three_agents_conflict_graphs

def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 4)) (w : Fin 3 → Fin 4 → ℕ),
    (∀ i g, 1 ≤ w i g ∧ w i g ≤ Nat.factorial 4) →
    (∀ i, Function.Injective (fun S : Finset (Fin 4) => ∑ g ∈ S, w i g)) →
    ∃ A : Fin 3 → Finset (Fin 4), IsFeasible G A ∧ IsMaximal G A ∧
      ∀ i j, A j = ∅ ∨ ∃ g ∈ A j, (∑ h ∈ (A j).erase g, w i h) ≤ (∑ h ∈ A i, w i h)

def H2 : Prop :=
  ∀ (m : ℕ), 5 ≤ m → ∀ (G : SimpleGraph (Fin m)) (w : Fin 3 → Fin m → ℕ),
    (∀ i g, 1 ≤ w i g ∧ w i g ≤ Nat.factorial m) →
    (∀ i, Function.Injective (fun S : Finset (Fin m) => ∑ g ∈ S, w i g)) →
    ∃ A : Fin 3 → Finset (Fin m), IsFeasible G A ∧ IsMaximal G A ∧
      ∀ i j, A j = ∅ ∨ ∃ g ∈ A j, (∑ h ∈ (A j).erase g, w i h) ≤ (∑ h ∈ A i, w i h)

theorem main : H1 → H2 → OMA.R_maximal_ef1_allocation_three_agents_conflict_graphs_R1.H2 := by
  intro h1 h2 m hm G w hwBound hwInj
  by_cases hm3 : m ≤ 3
  · let A : Fin 3 → Finset (Fin m) := fun i =>
      if h : i.val < m then {⟨i.val, h⟩} else ∅
    refine ⟨A, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro i j hij
      rw [Finset.disjoint_left]
      intro u hui huj
      dsimp only [A] at hui huj
      by_cases hi : i.val < m
      · by_cases hj : j.val < m
        · simp only [dif_pos hi, dif_pos hj, Finset.mem_singleton] at hui huj
          have h1v := congrArg Fin.val hui
          have h2v := congrArg Fin.val huj
          dsimp only at h1v h2v
          exact hij (Fin.ext (by omega))
        · simp only [dif_neg hj] at huj
          simp at huj
      · simp only [dif_neg hi] at hui
        simp at hui
    · intro i u hu v hv
      dsimp only [A] at hu hv
      by_cases hi : i.val < m
      · simp only [dif_pos hi, Finset.mem_singleton] at hu hv
        subst hu
        subst hv
        exact fun h => G.ne_of_adj h rfl
      · simp only [dif_neg hi] at hu
        simp at hu
    · intro u hu
      exfalso
      have hu3 : u.val < 3 := by omega
      let i : Fin 3 := ⟨u.val, hu3⟩
      have hmem : u ∈ A i := by
        dsimp only [A, i]
        rw [dif_pos u.isLt, Finset.mem_singleton]
      exact hu i hmem
    · intro i j
      dsimp only [A]
      by_cases hj : j.val < m
      · right
        rw [dif_pos hj]
        refine ⟨⟨j.val, hj⟩, Finset.mem_singleton_self _, ?_⟩
        have he : ({(⟨j.val, hj⟩ : Fin m)} : Finset (Fin m)).erase ⟨j.val, hj⟩ = ∅ := by
          ext x
          simp
        rw [he, Finset.sum_empty]
        exact Nat.zero_le _
      · left
        exact dif_neg hj
  · by_cases hm4 : m = 4
    · subst hm4
      exact h1 G w hwBound hwInj
    · exact h2 m (by omega) G w hwBound hwInj

end OMA.R_maximal_ef1_allocation_three_agents_conflict_graphs_R1_H2_R1
