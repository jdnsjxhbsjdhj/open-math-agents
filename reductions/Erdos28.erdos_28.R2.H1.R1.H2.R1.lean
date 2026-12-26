import OMAReductions.R_Erdos28_erdos_28_R2_H1_R1

/-!
# Flat convolution versus frequent small representation counts

Compare the full convolution of a finite prefix with the rectangle of height
four on [0,N]. Its distance includes all mass spilling beyond N. At a thin
checkpoint the total mass is smaller than the rectangle's, so the negative
part controls the entire distance.
-/

namespace OMA.R_Erdos28_erdos_28_R2_H1_R1_H2_R1

open AdditiveCombinatorics Finset
open scoped Classical
open OMA.R_Erdos28_erdos_28_R2

/-- Each covered low sum loses at most three units of overlap. -/
def H1 : Prop :=
  ∀ (S : Finset ℕ) (N : ℕ), S.card ^ 2 < 4*N →
    (∀ n ≤ N, 1 ≤ sumRep (S : Set ℕ) n) → (S.card ^ 2 + 4 * (N+1) -
      2 * ∑ n ∈ range (N+1), min 4 (sumRep (S : Set ℕ) n)) ≤ 6 * ((range (N+1)).filter fun n => sumRep (S : Set ℕ) n < 4).card

/-- Uniform separation of convolution squares from a rectangular profile.
This analytic question requires neither coverage nor a representation cap. -/
def H2 : Prop :=
  ∃ C K : ℕ, ∀ N ≥ K, ∀ S : Finset ℕ, S ⊆ Iic N → N ≤ C * (S.card ^ 2 + 4 * (N+1) -
      2 * ∑ n ∈ range (N+1), min 4 (sumRep (S : Set ℕ) n))

/-- In the positive-density case, force a large coefficient anywhere in
the full finite convolution, including beyond the coverage interval. -/
def H3 : Prop :=
  ∀ L M : ℕ, ∃ K : ℕ, ∀ N ≥ K, ∀ S : Finset ℕ, S ⊆ Iic N →
    S.card ^ 2 < 4*N → (∀ n ≤ N, 1 ≤ sumRep (S : Set ℕ) n) →
    N ≤ L * ((range (N+1)).filter fun n => sumRep (S : Set ℕ) n < 4).card → ∃ n : ℕ, M < sumRep (S : Set ℕ) n

theorem main : H1 → H2 → H3 → OMA.R_Erdos28_erdos_28_R2_H1_R1.H2 := by
  intro bound sep peaks
  apply OMA.R_Erdos28_erdos_28_R2_H1_R1.finite_obstruction_iff.mp
  intro B M _ _ reps _ _ _ _ thin
  obtain ⟨C,K,hsep⟩ := sep
  obtain ⟨J,hpeak⟩ := peaks (C*6) M
  obtain ⟨N,hN,hs⟩ := thin (max K J)
  let S := (Iic N).filter (· ∈ B)
  have sub : S ⊆ Iic N := filter_subset _ _
  have cov : ∀ n ≤ N, 1 ≤ sumRep (S : Set ℕ) n := by
    intro n hn
    unfold S
    rw [sumRep_filter_eq hn]
    exact (reps n).1
  have many : N ≤ C * 6 * ((range (N+1)).filter fun n => sumRep (S : Set ℕ) n < 4).card := by
    rw [mul_assoc]
    exact (hsep N (by omega) S sub).trans (Nat.mul_le_mul_left C (bound S N hs cov))
  obtain ⟨n,hn⟩ := hpeak N (by omega) S sub hs cov many
  have incl : (S : Set ℕ) ⊆ B := fun _ hx => (mem_filter.mp hx).2
  exact hn.not_ge ((sumRep_monotone incl n).trans (reps n).2)

theorem overlap_bound : H1 := by
  intro S N hs cov
  let r := sumRep (S : Set ℕ)
  have h : 4 * (N+1) ≤ (∑ n ∈ range (N+1), min 4 (r n)) + 3 * ((range (N+1)).filter fun n => sumRep (S : Set ℕ) n < 4).card := by
    calc
      4 * (N+1) = ∑ _n ∈ range (N+1), 4 := by simp [mul_comm]
      _ ≤ ∑ n ∈ range (N+1), (min 4 (r n) + if r n < 4 then 3 else 0) := by
        apply sum_le_sum
        intro n hn
        have hr : 1 ≤ r n := cov n (by simpa using hn)
        split <;> omega
      _ = _ := by
        rw [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, mul_comm _ 3]
  unfold r at h
  omega

end OMA.R_Erdos28_erdos_28_R2_H1_R1_H2_R1
