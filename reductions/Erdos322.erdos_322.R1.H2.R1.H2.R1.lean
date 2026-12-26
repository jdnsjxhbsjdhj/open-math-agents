import OMAReductions.R_Erdos322_erdos_322_R1_H2_R1

namespace OMA.R_Erdos322_erdos_322_R1_H2_R1_H2_R1

open Erdos322

-- Shift box coordinates by one to enforce positivity. Each coordinate is
-- bounded by its kth power and hence by the total, giving an injection.
def H1 : Prop :=
  ∀ k B n : ℕ, 4 ≤ k →
    ((Finset.univ : Finset (Fin k → Fin B)).filter
      (fun a => ∑ i, ((a i : ℕ) + 1) ^ k = n)).card ≤ representationCount k n

-- Count ordered m-tuples of box points on a common level, allowing repeats.
-- The moment order is fixed across scales. A single level with polynomial
-- multiplicity suffices for this bound after increasing the moment order.
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ m : ℕ, 1 ≤ m ∧ ∀ L : ℕ, ∃ B : ℕ, L ≤ B ∧
    (k * B ^ k + 1) ^ 2 <
      ∑ n ∈ Finset.range (k * B ^ k + 1),
        ((Finset.univ : Finset (Fin k → Fin B)).filter
          (fun a => ∑ i, ((a i : ℕ) + 1) ^ k = n)).card ^ m

theorem main : H1 → H2 → OMA.R_Erdos322_erdos_322_R1_H2_R1.H2 := by
  intro hbox hmom k hk
  obtain ⟨m, hm, h⟩ := hmom k hk
  refine ⟨m, hm, ?_⟩
  intro N
  -- Absorb every exceptional small level into the choice of box size.
  let C := ∑ i ∈ Finset.range N, representationCount k i ^ m
  obtain ⟨B, hB, hsum⟩ := h C
  let X := k * B ^ k + 1
  have hCX : C ≤ X := by
    have hb : B ≤ B ^ k := Nat.le_self_pow (by omega : k ≠ 0) B
    have ht : B ^ k ≤ k * B ^ k := Nat.le_mul_of_pos_left _ (by omega)
    unfold X
    omega
  by_contra! hsmall
  apply (not_le_of_gt hsum)
  calc
    _ ≤ ∑ _i ∈ Finset.range X, X := by
      apply Finset.sum_le_sum
      intro n hn
      refine (Nat.pow_le_pow_left (hbox k B n hk) m).trans ?_
      by_cases hnN : n < N
      · exact le_trans (Finset.single_le_sum (f := fun i => representationCount k i ^ m)
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hnN)) hCX
      · exact (hsmall n (by omega)).trans (Finset.mem_range.mp hn).le
    _ = X ^ 2 := by simp [pow_two]

end OMA.R_Erdos322_erdos_322_R1_H2_R1_H2_R1
