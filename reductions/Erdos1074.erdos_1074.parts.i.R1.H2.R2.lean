import OMAReductions.R_Erdos1074_erdos_1074_parts_i_R1

namespace OMA.R_Erdos1074_erdos_1074_parts_i_R1_H2_R2

open Filter
open scoped Topology Classical

/-- Finite support estimate obtained by summing 2x - x² ≤ 1 on the support. -/
def H1 : Prop :=
  ∀ (N : ℕ) (w : ℕ → ℝ),
    2 * (∑ m ∈ Finset.range N, w m) - (∑ m ∈ Finset.range N, (w m) ^ 2) ≤
      (((Finset.range N).filter (fun m => w m ≠ 0)).card : ℝ)

/-- First moment lower bound for the number of witness primes up to 2^m,
normalized by log m. The reciprocal sum heuristic over (m,2^m] suggests
log m as the scale, since the chance of divisibility is modeled by 1/p. -/
def H2 : Prop :=
  let w : ℕ → ℝ := fun m =>
    (((Finset.range (2 ^ m + 1)).filter (fun p =>
      1 ≤ m ∧ Nat.Prime p ∧ ¬ Nat.ModEq m p 1 ∧ p ∣ Nat.factorial m + 1)).card : ℝ) /
        Real.log m
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
    (1 - ε) * ((k ^ 2 : ℕ) : ℝ) ≤ ∑ m ∈ Finset.range (k ^ 2), w m

/-- Second moment upper bound, counting ordered pairs of witnesses. -/
def H3 : Prop :=
  let w : ℕ → ℝ := fun m =>
    (((Finset.range (2 ^ m + 1)).filter (fun p =>
      1 ≤ m ∧ Nat.Prime p ∧ ¬ Nat.ModEq m p 1 ∧ p ∣ Nat.factorial m + 1)).card : ℝ) /
        Real.log m
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
    (∑ m ∈ Finset.range (k ^ 2), (w m) ^ 2) ≤ (1 + ε) * ((k ^ 2 : ℕ) : ℝ)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1074_erdos_1074_parts_i_R1.H2 := by
  intro h1 h2 h3
  let w : ℕ → ℝ := fun m =>
    (((Finset.range (2 ^ m + 1)).filter (fun p =>
      1 ≤ m ∧ Nat.Prime p ∧ ¬ Nat.ModEq m p 1 ∧ p ∣ Nat.factorial m + 1)).card : ℝ) /
        Real.log m
  have hs (N : ℕ) : ((Finset.range N).filter (fun m => w m ≠ 0)) ⊆
      ((Finset.range N).filter (· ∈ Erdos1074.EHSNumbers)) := by
    intro m hm
    obtain ⟨hr, hw⟩ := Finset.mem_filter.mp hm
    refine Finset.mem_filter.mpr ⟨hr, ?_⟩
    let s := (Finset.range (2 ^ m + 1)).filter (fun p =>
      1 ≤ m ∧ Nat.Prime p ∧ ¬ Nat.ModEq m p 1 ∧ p ∣ Nat.factorial m + 1)
    have hn : s.card ≠ 0 := by
      intro hz
      apply hw
      change (s.card : ℝ) / Real.log m = 0
      simp [hz]
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hn)
    obtain ⟨_, h, hpr, hmod, hd⟩ := Finset.mem_filter.mp hp
    exact ⟨h, p, hpr, hmod, hd⟩
  refine ⟨1, tendsto_order.2 ⟨?_, ?_⟩⟩
  · intro a ha
    let ε := (1 - a) / 4
    have he : 0 < ε := by unfold ε; linarith
    filter_upwards [h2 ε he, h3 ε he, eventually_gt_atTop 0] with k hl hu hk
    have hk' : 0 < ((k ^ 2 : ℕ) : ℝ) := by positivity
    apply (lt_div_iff₀ hk').2
    refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (Finset.card_le_card (hs (k ^ 2))))
    refine lt_of_lt_of_le ?_ (h1 (k ^ 2) w)
    change (1 - ε) * ((k ^ 2 : ℕ) : ℝ) ≤ ∑ m ∈ Finset.range (k ^ 2), w m at hl
    change (∑ m ∈ Finset.range (k ^ 2), (w m) ^ 2) ≤ (1 + ε) * ((k ^ 2 : ℕ) : ℝ) at hu
    have hpos := mul_pos he hk'
    unfold ε at hl hu hpos
    linarith only [hl, hu, hpos]
  · intro b hb
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    have hk' : 0 < ((k ^ 2 : ℕ) : ℝ) := by positivity
    refine lt_of_le_of_lt ((div_le_iff₀ hk').2 ?_) hb
    rw [one_mul]
    exact Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans_eq (Finset.card_range _))

end OMA.R_Erdos1074_erdos_1074_parts_i_R1_H2_R2
