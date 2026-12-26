import OMAReductions.R_Erdos1087_erdos_1087_R1_H2_R1

namespace OMA.R_Erdos1087_erdos_1087_R1_H2_R1_H2_R1

open Erdos1087
open scoped EuclideanGeometry Classical

/-- Finite counting problem. Two different edges of equal length either share
an apex (choose the fourth point freely) or already cover the four-set. -/
def H1 : Prop :=
  ∀ P : Finset ℝ², degenerateCount P ≤ P.card * ((P ×ˢ P ×ˢ P).filter fun t =>
    t.2.1 ≠ t.2.2 ∧ dist t.1 t.2.1 = dist t.1 t.2.2).card + ((P ×ˢ P ×ˢ P ×ˢ P).filter fun t =>
    dist t.1 t.2.1 = dist t.2.2.1 t.2.2.2).card

/-- Near-quadratic bound for isosceles triangles. -/
def H2 : Prop :=
  ∀ m : ℕ, 3 ≤ m → ∃ A N : ℕ, ∀ P : Finset ℝ², N ≤ P.card →
    ((P ×ˢ P ×ˢ P).filter fun t =>
    t.2.1 ≠ t.2.2 ∧ dist t.1 t.2.1 = dist t.1 t.2.2).card ^ m ≤ A * P.card ^ (2 * m + 1)

/-- Near-cubic equal-distance energy bound. -/
def H3 : Prop :=
  ∀ m : ℕ, 3 ≤ m → ∃ B N : ℕ, ∀ P : Finset ℝ², N ≤ P.card →
    ((P ×ˢ P ×ˢ P ×ˢ P).filter fun t =>
    dist t.1 t.2.1 = dist t.2.2.1 t.2.2.2).card ^ m ≤ B * P.card ^ (3 * m + 1)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1087_erdos_1087_R1_H2_R1.H2 := by
  intro cover tri en m hm
  obtain ⟨A, N, ha⟩ := tri m hm
  obtain ⟨B, M, hb⟩ := en m hm
  refine ⟨2 ^ m * (A + B) + 1, max N M, by omega, ?_⟩
  intro n hn
  let S := {k : ℕ | ∃ P : Finset ℝ², P.card = n ∧ degenerateCount P = k}
  change sSup S ^ m ≤ _
  rcases S.eq_empty_or_nonempty with he | hs
  · rw [he, csSup_empty, Nat.bot_eq_zero, zero_pow (by omega : m ≠ 0)]
    exact Nat.zero_le _
  have hbd : BddAbove S := by
    refine ⟨n.choose 4, ?_⟩
    rintro k ⟨Q, hQ, rfl⟩
    rw [← hQ]
    exact degenerateCount_le Q
  obtain ⟨P, hp, hk⟩ := Nat.sSup_mem hs hbd
  rw [← hk]
  subst n
  obtain ⟨hn₁, hn₂⟩ := max_le_iff.mp hn
  let T := ((P ×ˢ P ×ˢ P).filter fun t =>
    t.2.1 ≠ t.2.2 ∧ dist t.1 t.2.1 = dist t.1 t.2.2).card
  let E := ((P ×ˢ P ×ˢ P ×ˢ P).filter fun t =>
    dist t.1 t.2.1 = dist t.2.2.1 t.2.2.2).card
  have ht : (P.card * T) ^ m ≤ A * P.card ^ (3 * m + 1) := by
    rw [mul_pow]
    calc
      _ ≤ P.card ^ m * (A * P.card ^ (2 * m + 1)) :=
        Nat.mul_le_mul_left _ (ha P hn₁)
      _ = _ := by rw [← mul_assoc, mul_comm _ A, mul_assoc, ← pow_add,
        show m + (2 * m + 1) = 3 * m + 1 by omega]
  have hmax : (max (P.card * T) (E)) ^ m ≤
      (A + B) * P.card ^ (3 * m + 1) := by
    rw [add_mul]
    rcases le_total (P.card * T) (E) with h | h
    · rw [max_eq_right h]
      exact (hb P hn₂).trans (Nat.le_add_left _ _)
    · rw [max_eq_left h]
      exact ht.trans (Nat.le_add_right _ _)
  calc
    _ ≤ (2 * max (P.card * T) (E)) ^ m := by
      apply Nat.pow_le_pow_left
      rw [two_mul]
      exact (cover P).trans (Nat.add_le_add (le_max_left _ _) (le_max_right _ _))
    _ ≤ _ := by
      rw [mul_pow, add_mul, mul_assoc]
      exact (Nat.mul_le_mul_left _ hmax).trans (Nat.le_add_right _ _)

end OMA.R_Erdos1087_erdos_1087_R1_H2_R1_H2_R1
