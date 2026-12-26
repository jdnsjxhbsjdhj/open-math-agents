import OMAReductions.R_Erdos261_erdos_261_parts_ii_R1

/-! A hit of the greedy residual orbit gives a representation with at least two terms.
The original formalization of this step is Salofe's proof in pull request 5474. -/

namespace OMA

def residualStep (p : ℕ × ℕ) : ℕ × ℕ :=
  (p.1 + 1, if p.1 + 1 < p.2 then 2 * (p.2 - p.1) else 2 * p.2)

def weight (n : ℕ) : ℚ := (n : ℚ) / 2 ^ n

lemma double_residual (r level : ℕ) :
    ((2 * r : ℕ) : ℚ) / 2 ^ (level + 1) = (r : ℚ) / 2 ^ level := by
  push_cast
  rw [pow_succ]
  field_simp

/-- The chosen terms account for the difference between the initial value and the residual.
If all transitions so far skipped, the residual exceeds the current level after the first step. -/
lemma orbit_invariant (n : ℕ) (hn : 0 < n) (j : ℕ) :
    ∃ taken : Finset ℕ,
      (∀ k ∈ taken, n < k ∧ k < n + 1 + j) ∧
      weight n = (∑ k ∈ taken, weight k) +
        (((residualStep^[j] (n + 1, 2 * n)).2 : ℕ) : ℚ) / 2 ^ (n + 1 + j) ∧
      (j = 0 ∨ taken.Nonempty ∨ n + 1 + j < (residualStep^[j] (n + 1, 2 * n)).2) := by
  have level_eq (i : ℕ) : (residualStep^[i] (n + 1, 2 * n)).1 = n + 1 + i := by
    induction i with
    | zero => simp
    | succ i ih => simp [Function.iterate_succ_apply', residualStep, ih, Nat.add_assoc]
  induction j with
  | zero =>
    refine ⟨∅, by simp, ?_, Or.inl rfl⟩
    simpa [weight] using (double_residual n n).symm
  | succ j ih =>
    obtain ⟨taken, bounds, sum_eq, gap⟩ := ih
    have level := level_eq j
    rw [Function.iterate_succ_apply', ← Nat.add_assoc (n + 1) j 1]
    set state := residualStep^[j] (n + 1, 2 * n)
    simp only [residualStep, level]
    by_cases take : n + 1 + j + 1 < state.2
    · simp only [if_pos take]
      have fresh : n + 1 + j ∉ taken := fun mem => (bounds _ mem).2.ne rfl
      refine ⟨insert (n + 1 + j) taken, ?_, ?_, Or.inr (Or.inl (by simp))⟩
      · intro k mem
        rcases Finset.mem_insert.mp mem with rfl | mem
        · omega
        · have := bounds k mem
          omega
      · rw [Finset.sum_insert fresh, double_residual,
          Nat.cast_sub (show n + 1 + j ≤ state.2 by omega), sum_eq]
        unfold weight
        ring
    · simp only [if_neg take]
      refine ⟨taken, fun k mem => ⟨(bounds k mem).1, by have := (bounds k mem).2; omega⟩,
        by rwa [double_residual], Or.inr ?_⟩
      rcases gap with rfl | nonempty | greater
      · right
        change n + 2 < 2 * (2 * n)
        omega
      · exact Or.inl nonempty
      · exact Or.inr (by omega)

end OMA

theorem OMA.solution : OMA.R_Erdos261_erdos_261_parts_ii_R1.H2 := by
  intro n j hn hj hit
  change (OMA.residualStep^[j] (n + 1, 2 * n)).2 = n + 1 + j at hit
  obtain ⟨s, bounds, eq, gap⟩ := OMA.orbit_invariant n hn j
  rw [hit] at eq gap
  have ne : s.Nonempty := by simpa [hj.ne'] using gap
  have fresh : n + 1 + j ∉ s := fun h => (bounds _ h).2.ne rfl
  let t := insert (n + 1 + j) s
  have card : 2 ≤ t.card := by
    rw [Finset.card_insert_of_notMem fresh]
    have := ne.card_pos
    omega
  have val : OMA.weight n = ∑ k ∈ t, OMA.weight k := by
    rw [Finset.sum_insert fresh, eq]
    unfold OMA.weight
    ring
  refine ⟨t.card, card, fun i => (t.equivFin.symm i).val,
    Subtype.val_injective.comp t.equivFin.symm.injective, ?_, ?_⟩
  · intro i
    rcases Finset.mem_insert.mp (t.equivFin.symm i).property with h | h
    · change 1 ≤ (t.equivFin.symm i).val
      omega
    · exact hn.trans_le (bounds _ h).1.le
  · change OMA.weight n = ∑ i, OMA.weight (t.equivFin.symm i).val
    rw [val, ← Finset.sum_coe_sort t]
    exact (Equiv.sum_comp t.equivFin.symm (fun k : t => OMA.weight k.val)).symm
