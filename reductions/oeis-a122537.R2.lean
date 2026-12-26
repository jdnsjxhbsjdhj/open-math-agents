import OMAStatements.S_oeis_a122537

-- Credit: @Ethant35

/-!
After term t, test successive multiples of t+1 above a(t). Count a multiple
once if it is the sum of any two terms in the history, allowing repetition.

The three estimates concern the frequencies of a hit on the first test,
of hits on both of the first two tests, and the second factorial moment
of lengths of runs of hits starting at the first test. They only use
pair sums in the history, and do not require a pointwise bound on a jump.

For a run of length k the following quadratic majorant is exact at k = 0,1,2,3:
  4k ≤ 4 [k ≥ 1] + 2 [k ≥ 2] + k(k-1).
Summing saves at least one slot versus the number of steps after 10.
-/

namespace OMA.R_oeis_a122537_R2
open OMA.S_oeis_a122537

def H1 : Prop := ∀ N : ℕ, 10 < N → ∀ s : Finset ℕ, s ⊆ Finset.Ico 10 N →
  (∀ t ∈ s, ∃ x ∈ terms (t - 1), ∃ y ∈ terms (t - 1),
    (t + 1) * (a t / (t + 1) + 1) = x + y) →
  2 * s.card < N - 10

def H2 : Prop := ∀ N : ℕ, 10 < N → ∀ s : Finset ℕ, s ⊆ Finset.Ico 10 N →
  (∀ t ∈ s, ∀ j : ℕ, j < 2 → ∃ x ∈ terms (t - 1), ∃ y ∈ terms (t - 1),
    (t + 1) * (a t / (t + 1) + 1 + j) = x + y) →
  4 * s.card ≤ N - 10

def H3 : Prop := ∀ N : ℕ, 10 < N → ∀ len : ℕ → ℕ,
  (∀ t ∈ Finset.Ico 10 N, ∀ j < len t, ∃ x ∈ terms (t - 1), ∃ y ∈ terms (t - 1),
    (t + 1) * (a t / (t + 1) + 1 + j) = x + y) →
  2 * (∑ t ∈ Finset.Ico 10 N, len t * (len t - 1)) ≤ 3 * (N - 10)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5671e9dd58a96a1b40500b760f969281298e08c2/reductions/oeis-a122537.R1.H2.R1.lean#L33-L53 (via LTS Wiki)
theorem nextSpec (index : ℕ) (pos : 0 < index) (past : List ℕ) (dom : ∀ val ∈ past, val ≤ past.headD 0) :
    past.headD 0 < OMA.S_oeis_a122537.next index past ∧ index ∣ OMA.S_oeis_a122537.next index past ∧
    (∀ left ∈ past, ∀ right ∈ past, OMA.S_oeis_a122537.next index past ≠ left + right) ∧
    OMA.S_oeis_a122537.next index past ≤ index * (2 * past.headD 0 / index + 1) := by
  let head := past.headD 0
  let cap := index * (2 * head / index + 1)
  have beyond : 2 * head < cap := by
    have rem := Nat.mod_lt (2 * head) pos
    have split := Nat.mod_add_div (2 * head) index
    dsimp [cap]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  let candidates := {val : ℕ | head < val ∧ index ∣ val ∧ ∀ left ∈ past, ∀ right ∈ past, val ≠ left + right}
  have feasible : cap ∈ candidates := by
    refine ⟨by omega, dvd_mul_right _ _, ?_⟩
    intro left hl right hr
    have hleft : left ≤ head := dom left hl
    have hright : right ≤ head := dom right hr
    omega
  have selected : sInf candidates ∈ candidates := Nat.sInf_mem ⟨cap, feasible⟩
  exact ⟨selected.1, selected.2.1, selected.2.2, Nat.sInf_le feasible⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5671e9dd58a96a1b40500b760f969281298e08c2/reductions/oeis-a122537.R1.H2.R1.lean#L55-L63 (via LTS Wiki)
theorem headDominates (length : ℕ) : ∀ val ∈ terms length, val ≤ (terms length).headD 0 := by
  induction length with
  | zero => simp [terms]
  | succ length ih =>
    obtain ⟨increases, _, _, _⟩ := nextSpec (length + 2) (by omega) (terms length) ih
    intro val mem
    rcases List.mem_cons.mp mem with eqn | old
    · exact eqn.le
    · exact (ih val old).trans increases.le

-- Adapted from the finite certificate by @manolosake. The predicate is inlined.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5671e9dd58a96a1b40500b760f969281298e08c2/proofs/oeis-a122537.R1.H1.lean#L14-L25 (via LTS Wiki)
private theorem terms_step {k v : ℕ} {l : List ℕ}
    (hl : terms k = l)
    (hv : l.headD 0 < v ∧ k + 2 ∣ v ∧ ∀ x ∈ l, ∀ y ∈ l, v ≠ x + y)
    (hmin : ∀ i : Fin v, ¬ (l.headD 0 < i.val ∧ k + 2 ∣ i.val ∧
      ∀ x ∈ l, ∀ y ∈ l, i.val ≠ x + y)) : terms (k + 1) = v :: l := by
  rw [terms, hl]
  congr 1
  let candidates := {m : ℕ | l.headD 0 < m ∧ k + 2 ∣ m ∧ ∀ x ∈ l, ∀ y ∈ l, m ≠ x + y}
  change sInf candidates = v
  have mem : v ∈ candidates := hv
  apply le_antisymm (Nat.sInf_le mem)
  by_contra! h
  exact hmin ⟨_, h⟩ (Nat.sInf_mem ⟨v, mem⟩)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5671e9dd58a96a1b40500b760f969281298e08c2/proofs/oeis-a122537.R1.H1.lean#L27-L51 (via LTS Wiki)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem initial : a 10 = 100 ∧ ∀ n : ℕ, 1 ≤ n → n ≤ 10 →
    (n ^ 2 ∣ a n ↔ n ∈ ({1, 2, 4, 5, 10} : Finset ℕ)) := by
  have terms0 : terms 0 = [1] := rfl
  have terms1 : terms 1 = [4, 1] := terms_step terms0 (by decide) (by decide)
  have terms2 : terms 2 = [6, 4, 1] := terms_step terms1 (by decide) (by decide)
  have terms3 : terms 3 = [16, 6, 4, 1] := terms_step terms2 (by decide) (by decide)
  have terms4 : terms 4 = [25, 16, 6, 4, 1] := terms_step terms3 (by decide) (by decide)
  have terms5 : terms 5 = [30, 25, 16, 6, 4, 1] := terms_step terms4 (by decide) (by decide)
  have terms6 : terms 6 = [35, 30, 25, 16, 6, 4, 1] := terms_step terms5 (by decide) (by decide)
  have terms7 : terms 7 = [40, 35, 30, 25, 16, 6, 4, 1] := terms_step terms6 (by decide) (by decide)
  have terms8 : terms 8 = [45, 40, 35, 30, 25, 16, 6, 4, 1] := terms_step terms7 (by decide) (by decide)
  have terms9 : terms 9 = [100, 45, 40, 35, 30, 25, 16, 6, 4, 1] := terms_step terms8 (by decide) (by decide)
  constructor
  · simp [a, terms9]
  intro n hn h10
  interval_cases n <;> simp only [a, Nat.reduceSub, terms0, terms1, terms2, terms3,
    terms4, terms5, terms6, terms7, terms8, terms9, List.headD_cons] <;> decide

private theorem step_eq (t : ℕ) (ht : 1 ≤ t) :
    a (t + 1) = OMA.S_oeis_a122537.next (t + 1) (terms (t - 1)) := by
  cases t with
  | zero => omega
  | succ k => rfl

private theorem quotient (t : ℕ) (ht : 1 ≤ t) :
    0 < a t ∧ t * (a t / t) = a t := by
  by_cases h : t = 1
  · subst t
    simp [a, terms]
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
  have spec := nextSpec (u + 1) (by omega) (terms (u - 1)) (headDominates _)
  rw [← step_eq u (by omega)] at spec
  exact ⟨lt_of_le_of_lt (Nat.zero_le _) spec.1, Nat.mul_div_cancel' spec.2.1⟩

/-- A skipped multiple must have an actual representation by earlier terms. -/
private theorem rejected (t j : ℕ) (ht : 1 ≤ t)
    (hj : j < a (t + 1) / (t + 1) - (a t / (t + 1) + 1)) :
    ∃ x ∈ terms (t - 1), ∃ y ∈ terms (t - 1),
      (t + 1) * (a t / (t + 1) + 1 + j) = x + y := by
  let r := a t / (t + 1) + 1 + j
  have above : a t < (t + 1) * r := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by omega : 0 < t + 1)).mp (by dsimp [r]; omega)
  have below : (t + 1) * r < a (t + 1) := by
    have mul := Nat.mul_lt_mul_of_pos_left
      (show r < a (t + 1) / (t + 1) by dsimp [r]; omega) (by omega : 0 < t + 1)
    exact mul.trans_eq (quotient (t + 1) (by omega)).2
  by_contra! clear
  apply below.not_ge
  rw [step_eq t ht]
  apply Nat.sInf_le
  exact ⟨above, dvd_mul_right _ _, clear⟩

/-- The next starting quotient is never larger than the previous chosen one. -/
private theorem startsBelow (t : ℕ) (ht : 1 ≤ t) : a t / (t + 1) + 1 ≤ a t / t := by
  obtain ⟨pos, eqn⟩ := quotient t ht
  have h : 0 < a t / t := by
    by_contra! zero
    rw [Nat.eq_zero_of_le_zero zero, Nat.mul_zero] at eqn
    omega
  apply (Nat.div_lt_iff_lt_mul (by omega : 0 < t + 1)).mpr
  rw [Nat.mul_comm, Nat.add_mul, Nat.one_mul, eqn]
  omega

private theorem accumulate (N : ℕ) (hN : 10 ≤ N) :
    a N / N ≤ 10 + ∑ t ∈ Finset.Ico 10 N,
      (a (t + 1) / (t + 1) - (a t / (t + 1) + 1)) := by
  induction N, hN using Nat.le_induction with
  | base => simp [initial.1]
  | succ t ht ih =>
    rw [Finset.sum_Ico_succ_top ht]
    have := startsBelow t (by omega)
    omega

private theorem weight (k : ℕ) :
    4 * k ≤ 4 * (if 0 < k then 1 else 0) + 2 * (if 1 < k then 1 else 0) + k * (k - 1) := by
  by_cases hz : k = 0
  · simp [hz]
  rw [if_pos (by omega : 0 < k)]
  by_cases ho : k = 1
  · subst k
    decide
  rw [if_pos (by omega : 1 < k)]
  by_cases ht : k = 2
  · subst k
    decide
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 3 := ⟨k - 3, by omega⟩
  rw [show r + 3 - 1 = r + 2 by omega]
  nlinarith

private theorem budget (s : Finset ℕ) (D : ℕ) (len : ℕ → ℕ)
    (A : 2 * (s.filter fun t => 0 < len t).card < D)
    (B : 4 * (s.filter fun t => 1 < len t).card ≤ D)
    (C : 2 * (∑ t ∈ s, len t * (len t - 1)) ≤ 3 * D) :
    (∑ t ∈ s, len t) < D := by
  have bound : (∑ t ∈ s, 4 * len t) ≤
      ∑ t ∈ s, (4 * (if 0 < len t then 1 else 0) + 2 * (if 1 < len t then 1 else 0) +
        len t * (len t - 1)) :=
    Finset.sum_le_sum fun t _ => weight (len t)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_boole] at bound
  simp only [Nat.cast_id] at bound
  omega

theorem subquadratic (A : H1) (B : H2) (C : H3) (N : ℕ) (hN : 10 < N) :
    a N < N ^ 2 := by
  let len := fun t => a (t + 1) / (t + 1) - (a t / (t + 1) + 1)
  let hit := fun t j : ℕ => ∃ x ∈ terms (t - 1), ∃ y ∈ terms (t - 1),
    (t + 1) * (a t / (t + 1) + 1 + j) = x + y
  have skip : ∀ t ∈ Finset.Ico 10 N, ∀ j < len t, hit t j := by
    intro t ht j hj
    exact rejected t j (le_trans (by decide : 1 ≤ 10) (Finset.mem_Ico.mp ht).1) hj
  have saved : (∑ t ∈ Finset.Ico 10 N, len t) < N - 10 := by
    apply budget _ _ len
    · apply A N hN _ (Finset.filter_subset _ _)
      intro t ht
      obtain ⟨inRange, pos⟩ := Finset.mem_filter.mp ht
      exact skip t inRange 0 pos
    · apply B N hN _ (Finset.filter_subset _ _)
      intro t ht j hj
      obtain ⟨inRange, two⟩ := Finset.mem_filter.mp ht
      exact skip t inRange j (by omega)
    · exact C N hN len skip
  have bound : a N / N ≤ 10 + ∑ t ∈ Finset.Ico 10 N, len t := accumulate N hN.le
  have slope : a N / N < N := lt_of_le_of_lt bound (by omega)
  rw [sq]
  exact (Nat.div_lt_iff_lt_mul (by omega : 0 < N)).mp slope

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a122537.main := by
  intro A B C n hn
  by_cases h : n ≤ 10
  · exact initial.2 n hn h
  have small := subquadratic A B C n (by omega)
  constructor
  · intro dvd
    exact False.elim (small.not_ge (Nat.le_of_dvd (quotient n hn).1 dvd))
  · intro mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at mem
    omega

end OMA.R_oeis_a122537_R2
