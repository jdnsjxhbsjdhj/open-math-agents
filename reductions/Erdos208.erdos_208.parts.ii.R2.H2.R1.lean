import OMAReductions.R_Erdos208_erdos_208_parts_ii_R2

/-!
Split the square sieve at the interval length. Small prime squares have
predictable density by finite inclusion-exclusion followed by a tail bound.
A larger prime square can hit at most one offset. The difficult estimate
concerns concentration of these large-square hits, even counting offsets
already removed by small squares.
-/

namespace OMA.R_Erdos208_erdos_208_parts_ii_R2_H2_R1

open Erdos208.erdos208
open scoped Classical

/-- The small-square sieve retains more than the midpoint count between
the nominal scale and the predicted count at density 6/π². -/
def H1 : Prop :=
  ∀ j : ℕ, ∃ X : ℕ, ∀ x : ℕ, X ≤ x →
    let h := ⌊(1 + 1 / ((j : ℝ) + 1)) * (Real.pi ^ 2 / 6) *
      Real.log x / Real.log (Real.log x)⌋₊
    let count := ((Finset.Icc 1 h).filter fun a =>
      ∀ p : ℕ, p.Prime → p * p ≤ h → ¬ p * p ∣ x + a).card
    (1 + 1 / (2 * ((j : ℝ) + 1))) * Real.log x / Real.log (Real.log x) < (count : ℝ)

/-- Uniform upper bound for offsets hit by a square larger than the window. -/
def H2 : Prop :=
  ∀ j : ℕ, ∃ X : ℕ, ∀ x : ℕ, X ≤ x →
    let h := ⌊(1 + 1 / ((j : ℝ) + 1)) * (Real.pi ^ 2 / 6) *
      Real.log x / Real.log (Real.log x)⌋₊
    let count := ((Finset.Icc 1 h).filter fun a =>
      ∃ p : ℕ, p.Prime ∧ h < p * p ∧ p * p ∣ x + a).card
    (count : ℝ) ≤ (1 + 1 / (2 * ((j : ℝ) + 1))) * Real.log x / Real.log (Real.log x)

theorem main : H1 → H2 → OMA.R_Erdos208_erdos_208_parts_ii_R2.H2 := by
  intro small large j
  obtain ⟨A, hA⟩ := small j
  obtain ⟨B, hB⟩ := large j
  refine ⟨max A B, fun n hn => ?_⟩
  have inf : (Set.ofPred (Squarefree : ℕ → Prop)).Infinite := by
    apply Nat.infinite_setOfPred_prime.mono
    intro p hp
    exact (Nat.prime_iff.mp hp).squarefree
  have hn' : max A B ≤ s n := hn.trans ((Nat.nth_strictMono inf).id_le n)
  let x := s n
  let width := (1 + 1 / ((j : ℝ) + 1)) * (Real.pi ^ 2 / 6) *
    Real.log x / Real.log (Real.log x)
  let h := ⌊width⌋₊
  let survivors := (Finset.Icc 1 h).filter fun a =>
    ∀ p : ℕ, p.Prime → p * p ≤ h → ¬ p * p ∣ x + a
  let hits := (Finset.Icc 1 h).filter fun a =>
    ∃ p : ℕ, p.Prime ∧ h < p * p ∧ p * p ∣ x + a
  have more : hits.card < survivors.card := by
    apply (Nat.cast_lt (α := ℝ)).mp
    exact lt_of_le_of_lt (hB _ (le_trans (le_max_right _ _) hn'))
      (hA _ (le_trans (le_max_left _ _) hn'))
  obtain ⟨a, ha, miss⟩ := Finset.not_subset.mp
    (show ¬ survivors ⊆ hits from
      fun sub => more.not_ge (Finset.card_le_card sub))
  obtain ⟨mem, safe⟩ := Finset.mem_filter.mp ha
  have sq : Squarefree (s n + a) := by
    refine Nat.squarefree_iff_prime_squarefree.mpr fun p hp hd => ?_
    rcases le_or_gt (p * p) h with le | gt
    · exact safe p hp le hd
    · exact miss (Finset.mem_filter.mpr ⟨mem, p, hp, gt, hd⟩)
  obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp mem
  have next : s (n + 1) ≤ s n + a := by
    by_contra! he
    have bad : s n + a ≤ s n := Nat.le_nth_of_lt_nth_succ he sq
    omega
  have pos : 0 < ⌊width⌋₊ := lo.trans hi
  have nonneg : 0 ≤ width := le_trans zero_le_one ((Nat.one_le_floor_iff width).mp pos)
  change (s (n + 1) : ℝ) - s n ≤ width
  apply le_trans _ (Nat.floor_le nonneg)
  rw [sub_le_iff_le_add]
  exact_mod_cast (show s (n + 1) ≤ h + s n by omega)

end OMA.R_Erdos208_erdos_208_parts_ii_R2_H2_R1
