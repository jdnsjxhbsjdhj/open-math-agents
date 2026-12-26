import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/- Cover the original set through 127 using the known prefix through 43. -/
open Finset

private def core : Finset ℕ := {5,11,19,23,31,37,43}

private def options : Finset (Finset ℕ) :=
  {∅, {47}, {53}, {61}, {71}, {73}, {107}, {127},
    {53,127}, {61,107}, {61,127}, {71,127}, {73,107}, {73,127}, {107,127}}

private def optionalPrimes : Finset ℕ := {47,53,61,71,73,107,127}

private def feasible (E : Finset ℕ) : Prop :=
  (∑ r ∈ core ∪ E, (r+1).factorization 3) ≤ 6 ∧
  (∏ r ∈ core ∪ E, (1 + 1/(r:ℚ))) < (9/8 : ℚ)^4

private instance (E : Finset ℕ) : Decidable (feasible E) := by
  unfold feasible
  infer_instance

private theorem feasible_eq : optionalPrimes.powerset.filter feasible = options := by
  decide +kernel

/-- Every prime q > 3 up to 43 dividing r + 1 is in the prefix, and
no different element of the prefix can have its successor divisible by q. -/
private def compatible (r q : ℕ) : Prop :=
  q.Prime → q ≠ 2 → q ≠ 3 → q ∣ r+1 → q ∈ core ∧ ∀ y ∈ core, q ∣ y+1 → r = y

private instance (r q : ℕ) : Decidable (compatible r q) := by
  unfold compatible
  infer_instance

private theorem prime_cases :
    ∀ r ∈ range 128, 43 < r → r.Prime →
    (∀ q ∈ range 44, compatible r q) → r ∈ optionalPrimes := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro p prime high residue far T allowed balance seed
  have data := TernaryStructure.extract prime high residue (by decide : 4 ≤ 4) far allowed balance
  obtain ⟨_, closed, unique⟩ := TernarySupport.Data.support data
  let W := T.filter (· ≤ 127)
  let E := W \ core
  change T.filter (· ≤ 43) = core at seed
  have mem (r : ℕ) : r ∈ core ↔ r ∈ T ∧ r ≤ 43 := by rw [← seed, mem_filter]
  have inside : core ⊆ W := by
    intro r hr
    obtain ⟨ht, le⟩ := (mem r).mp hr
    exact mem_filter.mpr ⟨ht, le.trans (by decide)⟩
  have extras : E ⊆ optionalPrimes := by
    intro r hr
    obtain ⟨hw, outside⟩ := mem_sdiff.mp hr
    obtain ⟨ht, le⟩ := mem_filter.mp hw
    have gt : 43 < r := lt_of_not_ge fun h ↦ outside ((mem r).mpr ⟨ht, h⟩)
    refine prime_cases r (mem_range.mpr (Nat.lt_succ_of_le le)) gt (allowed r ht).1 ?_
    intro q hq qp h2 h3 hd
    have qt := (closed r ht q qp h2 h3 hd).1
    exact ⟨(mem q).mpr ⟨qt, Nat.le_of_lt_succ (mem_range.mp hq)⟩,
      fun y hy ↦ unique q qt r ht y ((mem y).mp hy).1 hd⟩
  have joined : core ∪ E = W := union_sdiff_of_subset inside
  refine ⟨E, ?_, joined.symm⟩
  change E ∈ options
  rw [← feasible_eq]
  refine mem_filter.mpr ⟨mem_powerset.mpr extras, ?_⟩
  unfold feasible
  rw [joined]
  have subset : W ⊆ T := filter_subset _ _
  exact ⟨TernarySupport.Data.spent_le data subset
    (fun r hr ↦ (mem_filter.mp hr).2.trans (by decide : (127:ℕ) ≤ 2^128)),
    TernarySupport.Data.weight_lt data subset⟩
