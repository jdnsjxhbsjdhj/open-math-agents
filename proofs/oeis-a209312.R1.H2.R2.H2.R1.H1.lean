import OMAReductions.R_oeis_a209312_R1_H2_R2_H2_R1

-- Step oeis-a209312.R1.H2.R2.H2.R1.H1
-- Credit: @sturdy4days
-- Source: https://oeis.org/A209312

/-!
OEIS reports numerical checks of Sun's conjecture through ten million.
Here the practical alternative alone works for every even center in
(3000, 4000], with an even displacement at most 2250.

For a practical b, write b−1 as a sum of distinct divisors and adjoin b.
This gives σ(b)+1 ≥ 2b, so the multiplication criterion in the parent
lets us certify many practical numbers from a short list of bases.
-/

namespace PracticalCenters

open Finset
open OMA.S_oeis_a209312 (Practical)
open OMA.R_oeis_a209312_R1_H2_R2 (practical_one practical_mul)

private theorem scale {b q : ℕ} (hb : Practical b) (hq : 0 < q) (le : q ≤ 2*b) :
    Practical (b*q) := by
  have self := Nat.mem_divisors_self b hb.1.ne'
  have top : b ≤ ∑ d ∈ b.divisors, d := single_le_sum (fun d _ => Nat.zero_le d) self
  obtain ⟨s, sub, hs⟩ := hb.2 (b-1) (by omega)
  have fresh : b ∉ s := by
    intro mem
    have val : b ≤ ∑ d ∈ s, d := single_le_sum (fun d _ => Nat.zero_le d) mem
    have := hb.1
    omega
  have incl : insert b s ⊆ b.divisors := insert_subset self sub
  have bound : (∑ d ∈ insert b s, d) ≤ ∑ d ∈ b.divisors, d :=
    sum_le_sum_of_subset_of_nonneg incl (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert fresh, hs] at bound
  exact practical_mul hb hq (by omega)

private def marked (xs : List ℕ) (n : ℕ) : Bool :=
  xs.any fun b =>
    let q := n / b
    decide (n = b*q ∧ 0 < q ∧ q ≤ 2*b)

private theorem sound {xs : List ℕ} (h : ∀ b ∈ xs, Practical b)
    {n : ℕ} (ok : marked xs n = true) : Practical n := by
  obtain ⟨b, hb, hit⟩ := List.any_eq_true.mp ok
  let q := n / b
  have spec : n = b*q ∧ 0 < q ∧ q ≤ 2*b := of_decide_eq_true hit
  exact spec.1.symm ▸ scale (h b hb) spec.2.1 spec.2.2

private theorem extend {xs ys : List ℕ} (h : ∀ b ∈ xs, Practical b)
    (ok : ∀ n ∈ ys, marked xs n = true) : ∀ n ∈ ys, Practical n :=
  fun n hn => sound h (ok n hn)

private def bases : List ℕ :=
  [64, 54, 66, 56, 100, 42, 48, 18, 88, 40, 104, 4, 60, 140, 80, 150, 196, 220,
   72, 260, 2, 84, 90, 126, 204, 234, 272, 308, 6, 28, 32, 156, 210, 294, 340]

private theorem bases_ok : ∀ b ∈ bases, Practical b := by
  have h0 : ∀ b ∈ [1], Practical b := by simp [practical_one]
  have h1 : ∀ b ∈ [1, 2], Practical b := extend h0 (by decide +kernel)
  have h2 : ∀ b ∈ [1, 2, 4, 6], Practical b := extend h1 (by decide +kernel)
  have h3 : ∀ b ∈ [1, 2, 4, 6, 8, 12, 16, 18, 20, 28, 30, 42], Practical b :=
    extend h2 (by decide +kernel)
  exact extend h3 (by decide +kernel)

/-- Each row supplies displacements for twenty successive even centers. -/
private def choices : List (List ℕ) :=
  [[342, 4, 30, 8, 90, 4, 594, 8, 18, 4, 702, 16, 306, 12, 6, 8, 66, 36, 2, 32],
   [18, 28, 54, 12, 150, 28, 12, 16, 42, 18, 162, 56, 6, 28, 30, 6, 1026, 4, 18, 20],
   [702, 12, 1386, 8, 12, 100, 126, 24, 2, 20, 6, 4, 1566, 12, 270, 88, 6, 16, 18, 12],
   [210, 100, 6, 8, 30, 36, 2, 56, 30, 20, 2106, 24, 234, 12, 18, 16, 234, 24, 342, 40],
   [30, 4, 306, 18, 162, 132, 6, 16, 42, 12, 558, 16, 6, 28, 30, 24, 2106, 4, 18, 20],
   [522, 12, 126, 8, 24, 12, 486, 24, 2, 4, 2, 24, 726, 12, 150, 8, 42, 12, 18, 16],
   [342, 4, 30, 8, 30, 4, 594, 8, 18, 4, 42, 16, 66, 12, 6, 8, 54, 28, 2, 24],
   [18, 20, 1386, 12, 42, 12, 18, 16, 750, 60, 2, 24, 6, 4, 90, 18, 66, 12, 42, 8],
   [66, 6, 414, 16, 2, 28, 54, 8, 6, 8, 24, 16, 2, 18, 150, 8, 6, 24, 30, 28],
   [18, 16, 18, 20, 150, 12, 42, 16, 30, 20, 2, 4, 2, 4, 2, 8, 6, 4, 18, 8],
   [18, 4, 306, 8, 30, 4, 6, 16, 2, 12, 1122, 8, 6, 12, 42, 12, 2250, 4, 6, 32],
   [2, 12, 54, 8, 6, 20, 66, 12, 42, 20, 6, 8, 714, 12, 2, 28, 6, 4, 2178, 24],
   [522, 16, 18, 16, 210, 6, 594, 24, 12, 20, 2, 6, 594, 28, 30, 8, 126, 12, 18, 16],
   [18, 4, 198, 8, 150, 4, 6, 16, 2, 12, 42, 8, 6, 132, 150, 12, 54, 28, 6, 24],
   [162, 24, 234, 16, 18, 36, 714, 12, 162, 28, 18, 56, 2, 24, 90, 8, 6, 12, 126, 12],
   [270, 4, 6, 72, 2, 28, 234, 32, 30, 20, 522, 6, 126, 20, 18, 48, 414, 18, 2142, 32],
   [12, 4, 1254, 48, 150, 88, 6, 16, 522, 12, 1638, 16, 6, 28, 30, 18, 66, 4, 18, 20],
   [42, 12, 1254, 8, 30, 20, 306, 16, 2, 20, 42, 8, 6, 12, 30, 12, 66, 4, 6, 20],
   [2, 28, 36, 16, 30, 8, 234, 16, 12, 20, 2, 18, 6, 4, 30, 8, 30, 4, 18, 16],
   [18, 12, 42, 8, 30, 12, 48, 16, 2, 4, 2, 8, 6, 4, 270, 8, 54, 4, 18, 8],
   [1254, 4, 66, 8, 18, 4, 90, 24, 918, 20, 6, 16, 126, 6, 90, 16, 6, 28, 450, 24],
   [162, 4, 18, 40, 126, 12, 1554, 8, 18, 12, 558, 24, 486, 4, 6, 32, 2, 12, 126, 8],
   [6, 20, 162, 12, 210, 28, 6, 8, 198, 6, 2, 16, 30, 60, 150, 8, 1254, 88, 18, 16],
   [702, 18, 546, 8, 30, 28, 126, 16, 66, 20, 6, 8, 234, 12, 2, 16, 6, 4, 858, 8],
   [42, 4, 18, 8, 210, 4, 126, 8, 18, 4, 198, 6, 18, 12, 6, 8, 270, 36, 2, 4]]

private def check (n p : ℕ) : Prop :=
  p ≤ 2250 ∧ p % 2 = 0 ∧ p < n ∧
  marked bases p = true ∧ marked bases (n-p) = true ∧ marked bases (n+p) = true

private theorem checked (j : ℕ) (hj : j < 25) :
    ∀ i : Fin 20, check (3002 + 40*j + 2*i.val) ((choices.getD j []).getD i.val 0) := by
  unfold check
  interval_cases j <;> decide +kernel

theorem even_centers (n : ℕ) (lo : 3000 < n) (hi : n ≤ 4000) (he : Even n) :
    ∃ p : ℕ, p ≤ 2250 ∧ Practical p ∧ Even p ∧ p < n ∧ Practical (n-p) ∧ Practical (n+p) := by
  obtain ⟨k, hk⟩ := he
  have cert := checked ((k-1501)/20) (by omega) ⟨(k-1501)%20, by omega⟩
  dsimp only at cert
  rw [show 3002 + 40*((k-1501)/20) + 2*((k-1501)%20) = n by omega] at cert
  obtain ⟨ub, parity, lt, mid, left, right⟩ := cert
  exact ⟨_, ub, sound bases_ok mid, Nat.even_iff.mpr parity, lt,
    sound bases_ok left, sound bases_ok right⟩

end PracticalCenters

theorem OMA.solution : OMA.R_oeis_a209312_R1_H2_R2_H2_R1.H1 := by
  intro n lo hi he _ _
  obtain ⟨p, _, ok⟩ := PracticalCenters.even_centers n lo hi he
  exact ⟨p, ok⟩
