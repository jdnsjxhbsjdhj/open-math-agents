import OMAReductions.R_oeis_a269519_R1
import Mathlib

/-!
# Counting overshoots without testing for records

Credit: @Zihanbubu. A. Kourbatov, https://oeis.org/A269519 and
https://arxiv.org/abs/1610.03340. We separate record production
(at any size of gap) from exceptional gaps (record or otherwise).
The finite comparison takes place strictly below Q, so the argument
does not require any convention for an out-of-range record index.
The two estimates on dyadic scales are conjectural.
-/

namespace OMA.R_oeis_a269519_R1_H2_R1
open OMA.S_oeis_a269519 Finset Filter
open scoped Topology Classical

def H1 : Prop :=
  ∀ Q N : ℕ, N ≤ Nat.count RecordEnding Q →
    N ≤ goodCount N + ((range Q).filter fun q =>
      ∃ p, Adjacent p q ∧ 4 * Real.log q ^ 2 ≤ ((q-p : ℕ) : ℝ)).card

def H2 : Prop :=
  ∃ c : ℕ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, N ≤ Nat.count RecordEnding (2^(c*N))

def H3 : Prop :=
  Tendsto (fun j : ℕ =>
    (((range (2^j)).filter fun q =>
      ∃ p, Adjacent p q ∧ 4 * Real.log q ^ 2 ≤ ((q-p : ℕ) : ℝ)).card : ℝ) / j)
    atTop (𝓝 0)

theorem overshoots : H1 := by
  intro Q N enough
  let P (i : ℕ) := BoundedGap (endpoint i)
  have valid (i : ℕ) (hi : i < N) (hf : (Set.ofPred RecordEnding).Finite) :
      i < hf.toFinset.card :=
    (hi.trans_le enough).trans_le (Nat.count_le_card hf Q)
  have rank (i : ℕ) (hi : i < N) : Nat.count RecordEnding (endpoint i) = i :=
    Nat.count_nth (valid i hi)
  have h : ((range N).filter fun i => ¬ P i).card ≤
      ((range Q).filter fun q =>
        ∃ p, Adjacent p q ∧ 4 * Real.log q ^ 2 ≤ ((q-p : ℕ) : ℝ)).card := by
    apply card_le_card_of_injOn endpoint
    · intro i hi
      obtain ⟨hi,hp⟩ := mem_filter.mp hi
      have hlt := mem_range.mp hi
      have record : RecordEnding (endpoint i) := Nat.nth_mem i (valid i hlt)
      obtain ⟨p,hadj,_⟩ := record
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.nth_lt_of_lt_count (hlt.trans_le enough)),
        p,hadj,le_of_not_gt (fun small => hp ⟨p,hadj,small⟩)⟩
    · intro i hi j hj e
      rw [← rank i (mem_range.mp (mem_filter.mp hi).1),
          ← rank j (mem_range.mp (mem_filter.mp hj).1), e]
  have part := card_filter_add_card_filter_not (s := range N) P
  rw [card_range] at part
  change N ≤ ((range N).filter P).card + _
  exact part.ge.trans (Nat.add_le_add_left h _)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a269519_R1.H2 := by
  intro finiteBound production rare
  obtain ⟨c,hc,prod⟩ := production
  let E (j : ℕ) := ((range (2^j)).filter fun q =>
    ∃ p, Adjacent p q ∧ 4 * Real.log q ^ 2 ≤ ((q-p : ℕ) : ℝ)).card
  have grows : Tendsto (fun N : ℕ => c*N) atTop atTop :=
    tendsto_atTop_mono (fun N => Nat.le_mul_of_pos_left N hc) tendsto_id
  have negligible : Tendsto (fun N : ℕ => (E (c*N) : ℝ) / N) atTop (𝓝 0) := by
    have h : Tendsto (fun j => (E j : ℝ) / j) atTop (𝓝 0) := rare
    have s := (h.comp grows).const_mul (c : ℝ)
    rw [mul_zero] at s
    apply s.congr'
    filter_upwards [eventually_gt_atTop 0] with N hN
    simp only [Function.comp_apply, Nat.cast_mul]
    field_simp
  have lo := (tendsto_const_nhds (x := (1:ℝ))).sub negligible
  rw [sub_zero] at lo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds ?_ ?_
  · filter_upwards [prod, eventually_gt_atTop 0] with N hp hN
    have hn : (0:ℝ) < N := by exact_mod_cast hN
    have h : N ≤ goodCount N + E (c*N) := finiteBound _ _ hp
    have e : (N:ℝ) ≤ goodCount N + (E (c*N) : ℝ) := by exact_mod_cast h
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn, one_mul]
    exact e
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have h : goodCount N ≤ N := by
      unfold goodCount
      exact (card_filter_le _ _).trans (card_range N).le
    exact (div_le_one (by exact_mod_cast hN : (0:ℝ) < N)).mpr (by exact_mod_cast h)

end OMA.R_oeis_a269519_R1_H2_R1
