import OMAReductions.R_oeis_a261725_R1
import Mathlib

/-!
# A261725: a finite collision test across decimal scales

Credit: @Zihanbubu. Source: Eric Angelini, https://oeis.org/A261725.
We use the suffix closure and monotonicity proved by @jh005479-sudo
in #163508, based on the observation of @perturbedmuffin (#466805).
A test at precision r is allowed to use a finer scale d. At that finer
scale it is not necessary to cover all residues. Cap each bin at half the mean load
(rounded down) to limit the influence of heavily revisited suffixes.
The test uses only finite counts. The lower bound on sample size
keeps the cap at least five.
-/

namespace OMA.R_oeis_a261725_R1_H2_R1
open OMA.S_oeis_a261725 Filter Topology Finset
open scoped Classical

def H1 : Prop :=
  ∀ (q N t : ℕ) (f : ℕ → ℕ) (s : Finset ℕ), s ⊆ range q →
    (∀ i < N, f i ∈ s) →
    let c (j : ℕ) := min t ((range N).filter (fun i => f i = j)).card
    (∑ j ∈ range q, c j)^2 ≤ s.card * ∑ j ∈ range q, c j^2

def H2 : Prop :=
  ∀ r : ℕ, ∃ d N : ℕ, r ≤ d ∧ 10 * 10^d ≤ N ∧
    let c (j : ℕ) := min (N / (2 * 10^d))
      ((range N).filter (fun i => a i % 10^d = j)).card
    (10^r - 1) * 10^d * (∑ j ∈ range (10^d), c j^2)
      < 10^r * (∑ j ∈ range (10^d), c j)^2

theorem collisions : H1 := by
  intro q N t f s sub mem
  let c (j : ℕ) := min t ((range N).filter (fun i => f i = j)).card
  have total : ∑ j ∈ s, c j = ∑ j ∈ range q, c j := by
    refine sum_subset sub fun j _ hj => ?_
    have empty : ((range N).filter (fun i => f i = j)) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨h, rfl⟩ := mem_filter.mp hi
      exact hj (mem i (mem_range.mp h))
    simp [c, empty]
  calc
    (∑ j ∈ range q, c j)^2 = (∑ j ∈ s, c j)^2 := by rw [total]
    _ ≤ s.card * ∑ j ∈ s, c j^2 := by
      exact_mod_cast (sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => (c i : ℝ)))
    _ ≤ s.card * ∑ j ∈ range q, c j^2 := by
      exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _))

theorem main : H1 → H2 → OMA.R_oeis_a261725_R1.H2 := by
  intro count sample
  let S (d : ℕ) := (range (10^d)).filter (fun v => v ∈ Set.range a)
  have all (m : ℕ) : m ∈ Set.range a := by
    by_contra miss
    have small : m < 10^m :=
      (show m < 2^m from Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left (by decide) m)
    have loss : (S m).card ≤ 10^m - 1 := by
      have strict : S m ⊂ range (10^m) := by
        refine ⟨filter_subset _ _, fun rev => miss ?_⟩
        exact (mem_filter.mp (rev (mem_range.mpr small))).2
      have u := card_lt_card strict
      rw [card_range] at u
      omega
    obtain ⟨d,N,md,_,good⟩ := sample m
    have mono : ((S d).card:ℝ) / 10^d ≤ ((S m).card:ℝ) / 10^m :=
      ParallelA261725.decimal_proportions.1 md
    have cross : (S d).card * 10^m ≤ (S m).card * 10^d := by
      exact_mod_cast (div_le_div_iff₀ (by positivity) (by positivity)).mp mono
    let f (i : ℕ) := a i % 10^d
    let t := N / (2 * 10^d)
    let w (j : ℕ) := min t ((range N).filter (fun i => f i = j)).card
    let W := ∑ j ∈ range (10^d), w j
    let E := ∑ j ∈ range (10^d), w j^2
    have incl (i : ℕ) (_ : i < N) : f i ∈ S d :=
      mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),
        ParallelA261725.suffix_closed d (a i) ⟨i,rfl⟩⟩
    have c : W^2 ≤ (S d).card * E := count (10^d) N t f (S d) (filter_subset _ _) incl
    apply (not_le_of_gt good)
    calc
      10^m * W^2 ≤ 10^m * ((S d).card * E) := Nat.mul_le_mul_left _ c
      _ = ((S d).card * 10^m) * E := by ring
      _ ≤ ((S m).card * 10^d) * E := Nat.mul_le_mul_right _ cross
      _ ≤ ((10^m - 1) * 10^d) * E := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ loss)
  unfold OMA.R_oeis_a261725_R1.H2
  simp [all]

end OMA.R_oeis_a261725_R1_H2_R1
