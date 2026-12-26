import OMAReductions.R_oeis_a194659_R1
import Mathlib

/-!
# Changing from crossing levels to the common image of two prime sequences

Credit: @Zihanbubu. Vladimir Shevelev, https://oeis.org/A194659, conjecture 2.
Original formalization by Sudharsan Rajendiran. Parent by @accorneroluca.

The two images can be counted without matching the indices a priori.
The dyadic prime rank rules out every off-diagonal coincidence. It also
forces the defining threshold sets to be nonempty at positive levels,
allowing us to prove strict monotonicity directly from the infima.
The common-image density is an arithmetic input, not an independence ansatz.
-/

namespace OMA.R_oeis_a194659_R1_H2_R1
open Filter Finset OMA.S_oeis_a194659
open scoped Topology

def H1 : Prop :=
  ∀ n : ℕ, Nat.primeCounting (R n) - Nat.primeCounting (R n / 2) = n ∧
    Nat.primeCounting (G n) - Nat.primeCounting (G n / 2) = n

def H2 : Prop :=
  Tendsto (fun n : ℕ => (Nat.primeCounting (R n) : ℝ) / n) atTop (𝓝 2)

def H3 : Prop := by
  classical
  let C := fun x : ℕ => ((Icc 0 x).filter fun p =>
    (∃ i : ℕ, 1 ≤ i ∧ R i = p) ∧ (∃ j : ℕ, 1 ≤ j ∧ G j = p)).card
  exact Tendsto (fun x => (C x : ℝ) / Nat.primeCounting x) atTop
    (𝓝 ((Real.exp 2 - 1) / (2 * (Real.exp 2 + 1))))

theorem main : H1 → H2 → H3 → OMA.R_oeis_a194659_R1.H2 := by
  classical
  intro h ht hd
  let C := fun x : ℕ => ((Icc 0 x).filter fun p =>
    (∃ i : ℕ, 1 ≤ i ∧ R i = p) ∧ (∃ j : ℕ, 1 ≤ j ∧ G j = p)).card
  change Tendsto (fun x => (C x : ℝ) / Nat.primeCounting x) atTop
    (𝓝 ((Real.exp 2 - 1) / (2 * (Real.exp 2 + 1)))) at hd
  have pos (n : ℕ) (hn : 0 < n) : 0 < Nat.primeCounting (R n) := by
    have h₀ := (h n).1
    omega
  have hr : StrictMono R := by
    intro i j hij
    let S := {r : ℕ | ∀ x : ℕ, r ≤ x →
      j ≤ Nat.primeCounting x - Nat.primeCounting (x / 2)}
    have he : S.Nonempty := by
      by_contra hem
      have eq : R j = 0 := by
        change sInf S = 0
        rw [Set.not_nonempty_iff_eq_empty.mp hem]
        simp
      have e := (h j).1
      rw [eq] at e
      simp at e
      omega
    have hj : R j ∈ S := Nat.sInf_mem he
    by_contra! hji
    have hji' := hj (R i) hji
    rw [(h i).1] at hji'
    omega
  have labels (i j : ℕ) (e : R i = G j) : i = j := by
    have h' := (h i).1
    rw [e, (h j).2] at h'
    exact h'.symm
  have count (N : ℕ) : C (R N) = ((Icc 1 N).filter fun i => a i = 0).card := by
    unfold C
    rw [← card_image_of_injective ((Icc 1 N).filter fun i => a i = 0) hr.injective]
    congr 1
    ext p
    simp only [mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨_, hp⟩, ⟨i, hi, rfl⟩, ⟨j, _, hj⟩⟩
      obtain rfl := labels i j hj.symm
      exact ⟨i, ⟨⟨hi, hr.le_iff_le.mp hp⟩, by simp [a, hj]⟩, rfl⟩
    · rintro ⟨i, ⟨⟨hi, hN⟩, hz⟩, rfl⟩
      have he : R i = G i := by simpa [a, sub_eq_zero] using hz
      exact ⟨⟨Nat.zero_le _, hr.monotone hN⟩, ⟨i, hi, rfl⟩, i, hi, he.symm⟩
  have total (N : ℕ) :
      C (R N) + ((Icc 1 N).filter fun i => a i ≠ 0).card = N := by
    rw [count, card_filter_add_card_filter_not, Nat.card_Icc]
    omega
  unfold H2 at ht
  have hlim := (hd.comp hr.tendsto_atTop).mul ht
  have r := tendsto_const_nhds (x := (1 : ℝ)) |>.sub hlim
  have ep := Real.exp_pos 2
  rw [show (1 : ℝ) - (Real.exp 2 - 1) / (2 * (Real.exp 2 + 1)) * 2 =
      2 / (Real.exp 2 + 1) by field_simp; ring] at r
  apply r.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have eq : (C (R n) : ℝ) + ((Icc 1 n).filter fun i => a i ≠ 0).card = n :=
    by exact_mod_cast total n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp' : (0 : ℝ) < Nat.primeCounting (R n) := by exact_mod_cast pos n hn
  dsimp only [Function.comp_apply]
  field_simp
  linarith

end OMA.R_oeis_a194659_R1_H2_R1
