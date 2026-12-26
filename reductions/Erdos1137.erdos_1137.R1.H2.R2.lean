import OMAReductions.R_Erdos1137_erdos_1137_R1

/-!
Compare first occurrences of a single long gap and a pair of long gaps.
Only the first pair at each height needs to be studied. A single fixed
gap handles all heights below the cutoff, including the repeated gap at zero.
-/

namespace OMA.R_Erdos1137_erdos_1137_R1_H2_R2

open Finset

/-- Unbounded gaps, obtainable from the composite blocks following factorials. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ i : ℕ, B ≤ primeGap i

/-- By the first occurrence of two successive gaps of size at least t,
a single gap of size at least K * t has already occurred, for all large t. -/
def H2 : Prop :=
  ∀ K : ℕ, 1 ≤ K → ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
    ∀ j : ℕ, t ≤ primeGap j → t ≤ primeGap (j + 1) →
      (∀ i : ℕ, i < j → primeGap i < t ∨ primeGap (i + 1) < t) →
      ∃ r : ℕ, r ≤ j + 1 ∧ K * t ≤ primeGap r

theorem main : H1 → H2 → OMA.R_Erdos1137_erdos_1137_R1.H2 := by
  classical
  intro hu hp K hK
  obtain ⟨T, hT⟩ := hp K hK
  obtain ⟨b, hb⟩ := hu (K * max T (primeGap 0))
  refine ⟨b + 1, ?_⟩
  intro x hx
  have bx : b ∈ range x := mem_range.mpr hx
  obtain ⟨m, hm, hmax⟩ := exists_max_image (range x) primeGap ⟨b, bx⟩
  refine ⟨m, mem_range.mp hm, ?_⟩
  intro n hn
  let t := min (primeGap n) (primeGap (n - 1))
  have small : K * t ≤ primeGap m := by
    by_cases ht : t ≤ max T (primeGap 0)
    · exact (Nat.mul_le_mul_left K ht).trans (hb.trans (hmax b bx))
    have hn0 : n ≠ 0 := by
      intro e
      apply ht
      exact (min_le_left _ _).trans (by rw [e]; exact le_max_right _ _)
    let P := fun i : ℕ => t ≤ primeGap i ∧ t ≤ primeGap (i + 1)
    have hw : P (n - 1) := by
      unfold P
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
      exact ⟨min_le_right _ _, min_le_left _ _⟩
    have hex : ∃ i : ℕ, P i := ⟨_, hw⟩
    have hj := Nat.find_spec hex
    have hjn := Nat.find_min' hex hw
    obtain ⟨r, hr, hrt⟩ := hT t (by omega) (Nat.find hex) hj.1 hj.2 (by
      intro i hi
      have h := Nat.find_min hex hi
      unfold P at h
      omega)
    exact hrt.trans (hmax r (mem_range.mpr (by omega)))
  have a := hmax n (mem_range.mpr hn)
  have c := hmax (n - 1) (mem_range.mpr (by omega))
  rw [pow_two]
  rcases le_total (primeGap n) (primeGap (n - 1)) with h | h
  · unfold t at small
    rw [min_eq_left h] at small
    rw [← mul_assoc]
    exact Nat.mul_le_mul small c
  · unfold t at small
    rw [min_eq_right h] at small
    rw [mul_comm (primeGap n), ← mul_assoc]
    exact Nat.mul_le_mul small a

end OMA.R_Erdos1137_erdos_1137_R1_H2_R2
