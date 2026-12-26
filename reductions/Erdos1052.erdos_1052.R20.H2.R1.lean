import OMAReductions.R_Erdos1052_erdos_1052_R20

namespace OMA.R_Erdos1052_erdos_1052_R20_H2_R1

open Finset

/-- Every odd prime has an incoming edge. -/
def H1 : Prop :=
  ∀ n : ℕ, ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n →
    n.primeFactors.erase 2 ⊆ n.primeFactors.biUnion (fun q =>
      (1 + q ^ n.factorization q).primeFactors.erase 2)

/-- Bound the distinct odd recipients of powered or branching blocks. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ padicValNat 2 n →
    let R := fun q : ℕ => (1 + q ^ n.factorization q).primeFactors.erase 2
    let P := fun q : ℕ => q ≠ 2 ∧ n.factorization q = 1 ∧ (R q).card = 1
    ((n.primeFactors.filter fun q => ¬ P q).biUnion R).card ≤ B

/-- Uniformly exclude long chains of singly occurring primes with
a unique odd successor. Each step has q + 1 = 2^a * p^b with a,b positive. -/
def H3 : Prop :=
  ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ padicValNat 2 n →
    let R := fun q : ℕ => (1 + q ^ n.factorization q).primeFactors.erase 2
    let P := fun q : ℕ => q ≠ 2 ∧ n.factorization q = 1 ∧ (R q).card = 1
    let step := fun S : Finset ℕ => (S.filter P).biUnion R
    step^[L] (n.primeFactors.erase 2) = ∅

lemma coverage : H1 := by
  intro n h p hp
  obtain ⟨hne, hm⟩ := mem_erase.mp hp
  obtain ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp hm
  have hd' : p ∣ ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) := by
    rw [h]
    exact dvd_mul_of_dvd_right hd 2
  obtain ⟨q, hq, hdq⟩ := hpr.prime.exists_mem_finset_dvd hd'
  exact mem_biUnion.mpr ⟨q, hq, mem_erase.mpr ⟨hne,
    Nat.mem_primeFactors.mpr ⟨hpr, hdq, by positivity⟩⟩⟩

lemma count_paths (S : Finset ℕ) (R : ℕ → Finset ℕ) (P : ℕ → Prop)
    [DecidablePred P] (hp : ∀ q : ℕ, P q → q ≠ 2 ∧ (R q).card = 1)
    (hc : S.erase 2 ⊆ S.biUnion R) (k : ℕ) :
    let step := fun T : Finset ℕ => (T.filter P).biUnion R
    let seeds := (S.filter fun q => ¬ P q).biUnion R
    ∃ T : Finset ℕ, T.card ≤ k * seeds.card ∧ S.erase 2 ⊆ T ∪ step^[k] (S.erase 2) := by
  intro step seeds
  induction k with
  | zero => exact ⟨∅, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨T, ht, hs⟩ := ih
    refine ⟨seeds ∪ step T, ?_, ?_⟩
    · rw [Nat.succ_mul, add_comm (k * _)]
      refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
      unfold step
      refine card_biUnion_le.trans ?_
      rw [sum_congr rfl (show ∀ q ∈ T.filter P, (R q).card = 1 from
        fun q hq => (hp q (mem_filter.mp hq).2).2)]
      simpa using (card_filter_le T P).trans ht
    · intro p h
      obtain ⟨q, hq, hqp⟩ := mem_biUnion.mp (hc h)
      rw [Function.iterate_succ_apply']
      by_cases hl : P q
      · rcases mem_union.mp (hs (mem_erase.mpr ⟨(hp q hl).1, hq⟩)) with h' | h'
        · exact mem_union_left _ (mem_union_right _
            (mem_biUnion.mpr ⟨q, mem_filter.mpr ⟨h', hl⟩, hqp⟩))
        · exact mem_union_right _ (mem_biUnion.mpr ⟨q, mem_filter.mpr ⟨h', hl⟩, hqp⟩)
      · exact mem_union_left _ (mem_union_left _
          (mem_biUnion.mpr ⟨q, mem_filter.mpr ⟨hq, hl⟩, hqp⟩))

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R20.H2 := by
  rintro hc ⟨B, hb⟩ ⟨L, hl⟩
  have hf := (Set.finite_Iic (L * B + 1)).biUnion fun k _ =>
    OMA.R_Erdos1052_erdos_1052_R20.finite_card_primeFactors k
  obtain ⟨A, ha⟩ := (hf.image (padicValNat 2)).bddAbove
  refine ⟨A, ?_⟩
  intro n hn h4 he _ _
  let R := fun q : ℕ => (1 + q ^ n.factorization q).primeFactors.erase 2
  let P := fun q : ℕ => q ≠ 2 ∧ n.factorization q = 1 ∧ (R q).card = 1
  obtain ⟨T, ht, hs⟩ := count_paths n.primeFactors R P
    (fun _ h => ⟨h.1, h.2.2⟩) (hc n he) L
  have heL := hl n hn h4
  dsimp only at heL
  have hsub : n.primeFactors.erase 2 ⊆ T := by
    exact hs.trans (le_of_eq ((congrArg (T ∪ ·) heL).trans (union_empty T)))
  have hcard := (card_le_card hsub).trans (ht.trans (Nat.mul_le_mul_left L (hb n hn h4)))
  have htotal : n.primeFactors.card ≤ L * B + 1 := by
    rw [card_erase_eq_ite] at hcard
    split at hcard <;> omega
  exact ha (Set.mem_image_of_mem _ (Set.mem_biUnion
    (Set.mem_Iic.mpr htotal) ⟨hn, rfl⟩))

end OMA.R_Erdos1052_erdos_1052_R20_H2_R1
