import OMAReductions.R_Erdos1052_erdos_1052_R22_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R22_H2_R1_H3_R1

open Finset

/-- Weighted height times width bounds the total weight. -/
def H1 : Prop :=
  ∀ (S : Finset ℕ) (R : ℕ → ℕ → Prop) (w : ℕ → ℕ) (W L : ℕ),
    (∀ p q, R p q → p < q) →
    (∀ p q r, R p q → R q r → R p r) →
    (∀ T ⊆ S, (∀ p ∈ T, ∀ q ∈ T, ¬ R p q) → T.card ≤ W) →
    (∀ T ⊆ S, (∀ p ∈ T, ∀ q ∈ T, p < q → R p q) → ∑ p ∈ T, w p ≤ L) →
    ∑ p ∈ S, w p ≤ L * W

lemma weighted_bound : H1 := by
  classical
  intro S R w W L grow trans width height
  let chain := fun T : Finset ℕ => ∀ p ∈ T, ∀ q ∈ T, p < q → R p q
  let below := fun q : ℕ => S.powerset.filter (fun T => chain T ∧ ∀ p ∈ T, R p q)
  let score := fun T : Finset ℕ => ∑ p ∈ T, w p
  let start := fun q => (below q).sup score
  have extend (q : ℕ) (hq : q ∈ S) :
      start q + w q ≤ L ∧ ∀ r, R q r → start q + w q ≤ start r := by
    have he : (below q).Nonempty := by
      refine ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), ?_⟩⟩
      simp [chain]
    obtain ⟨T, ht, eq⟩ := exists_mem_eq_sup (below q) he score
    obtain ⟨hs, hc, hr⟩ := mem_filter.mp ht
    have sub := insert_subset hq (mem_powerset.mp hs)
    have cn : chain (insert q T) := by
      intro x hx y hy hxy
      rcases mem_insert.mp hx with rfl | hxt <;> rcases mem_insert.mp hy with rfl | hyt
      · exact False.elim (lt_irrefl _ hxy)
      · exact False.elim (lt_asymm hxy (grow _ _ (hr y hyt)))
      · exact hr x hxt
      · exact hc x hxt y hyt hxy
    have count : start q + w q = score (insert q T) := by
      have hn : q ∉ T := fun h => lt_irrefl q (grow _ _ (hr q h))
      change (below q).sup score + w q = _
      rw [eq, add_comm]
      exact (sum_insert hn).symm
    rw [count]
    refine ⟨height _ sub cn, ?_⟩
    intro r hqr
    apply le_sup (f := score)
    refine mem_filter.mpr ⟨mem_powerset.mpr sub, cn, ?_⟩
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact hqr
    · exact trans _ _ _ (hr p hp) hqr
  let slots := fun p => Ico (start p) (start p + w p)
  calc
    ∑ p ∈ S, w p = ∑ p ∈ S, ∑ i ∈ range L, if i ∈ slots p then 1 else 0 := by
      apply sum_congr rfl
      intro p hp
      have e : (range L).filter (fun i => i ∈ slots p) = slots p := by
        ext i
        exact mem_filter.trans (and_iff_right_of_imp fun hi =>
          mem_range.mpr (lt_of_lt_of_le (mem_Ico.mp hi).2 (extend p hp).1))
      rw [← sum_filter, e]
      simp [slots]
    _ ≤ L * W := by
      rw [sum_comm]
      calc
        _ ≤ ∑ _i ∈ range L, W := by
          apply sum_le_sum
          intro i _
          rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
          apply width _ (filter_subset _ _)
          intro p hp q hq h
          obtain ⟨hs, hi⟩ := mem_filter.mp hp
          exact (not_lt_of_ge ((extend p hs).2 q h))
            (lt_of_le_of_lt (mem_Ico.mp (mem_filter.mp hq).2).1 (mem_Ico.mp hi).2)
        _ = _ := by simp

/-- Bound the width of the supplier order. -/
def H2 : Prop :=
  ∃ W : ℕ, ∀ (n : ℕ) (S : Finset ℕ), (Erdos1052.IsUnitaryPerfect n ∧ 4 ≤ padicValNat 2 n ∧
  (∀ p, p ∈ S ↔ p ∈ n.primeFactors.erase 2 ∧ n.factorization p = 1 ∧
        (p ∣ 1 + 2 ^ padicValNat 2 n ∨ ∃ q ∈ S, p ∣ 1 + q)) ∧
  padicValNat 2 n + 1 < 2 * ∑ p ∈ S, (1 + p).factorization 2) →
    ∀ T ⊆ S, (∀ p ∈ T, ∀ q ∈ T, ¬ Relation.TransGen
  (fun p q : ℕ => p ∈ S ∧ q ∈ S ∧ p < q ∧ p ∣ 1 + q) p q) → T.card ≤ W

/-- Bound the cost along one supplier chain. -/
def H3 : Prop :=
  ∃ L : ℕ, ∀ (n : ℕ) (S : Finset ℕ), (Erdos1052.IsUnitaryPerfect n ∧ 4 ≤ padicValNat 2 n ∧
  (∀ p, p ∈ S ↔ p ∈ n.primeFactors.erase 2 ∧ n.factorization p = 1 ∧
        (p ∣ 1 + 2 ^ padicValNat 2 n ∨ ∃ q ∈ S, p ∣ 1 + q)) ∧
  padicValNat 2 n + 1 < 2 * ∑ p ∈ S, (1 + p).factorization 2) →
    ∀ T ⊆ S, (∀ p ∈ T, ∀ q ∈ T, p < q → Relation.TransGen
  (fun p q : ℕ => p ∈ S ∧ q ∈ S ∧ p < q ∧ p ∣ 1 + q) p q) → ∑ p ∈ T, (1 + p).factorization 2 ≤ L

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R22_H2_R1.H3 := by
  intro bound ⟨W, hw⟩ ⟨L, hl⟩
  refine ⟨L * W, ?_⟩
  intro n hn ha S hs C supply D budget large
  have dom : padicValNat 2 n + 1 < 2 * C := by omega
  apply bound S (Relation.TransGen
    (fun p q : ℕ => p ∈ S ∧ q ∈ S ∧ p < q ∧ p ∣ 1 + q))
    (fun p => (1 + p).factorization 2) W L
  · intro p q h
    induction h with
    | single e => exact e.2.2.1
    | tail _ e ih => exact lt_trans ih e.2.2.1
  · exact fun _ _ _ h g => h.trans g
  · exact hw n S ⟨hn, ha, hs, dom⟩
  · exact hl n S ⟨hn, ha, hs, dom⟩

end OMA.R_Erdos1052_erdos_1052_R22_H2_R1_H3_R1
