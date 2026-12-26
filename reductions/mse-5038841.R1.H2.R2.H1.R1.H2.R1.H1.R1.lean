import OMAReductions.R_mse_5038841_R1_H2_R2_H1_R1_H2_R1
import Mathlib

/-!
# Reduction mse-5038841.R1.H2.R2.H1.R1.H2.R1.H1.R1: a sieve modulo 10240 and a finite range

The target says that no ordinary Collatz orbit `a` without repetition starts at its least term
`a 0 ≥ 327680` and avoids the multiples of `5`.

Write `a 0 = 10240 * q + r` with `q ≥ 32`. For each residue `r`, the parities of the first terms of
the orbit are fixed by `r`, and each term is `A * q + B` for known `A`, `B`. For all but 176 of
the 10240 residues, this symbolic orbit reaches a term below `a 0` (contradicting minimality) or
a term with `A` and `B` both multiples of `5` (a multiple of `5`) within 21 steps. The 176
surviving residues (1.72 percent of all numbers) are listed.

* `H1`: survivors with `a 0 < 655360`, a finite computation (no injectivity needed).
* `H2`: survivors with `a 0 ≥ 655360`: the open tail.

Both are implied by the target (`H1` because every orbit below `655360` is known).
-/

-- Reduction mse-5038841.R1.H2.R2.H1.R1.H2.R1.H1.R1 of mse-5038841.R1.H2.R2.H1.R1.H2.R1.H1
-- Credit: @bigdegenenergy

namespace OMA.R_mse_5038841_R1_H2_R2_H1_R1_H2_R1_H1_R1

/-- Survivors below `655360`: a finite computation. -/
def H1 : Prop := ∀ a : ℕ → ℕ, 327680 ≤ a 0 → a 0 < 655360 →
  a 0 % 10240 ∈ ([27, 31, 159, 231, 239, 319, 359, 447, 479, 511, 539, 639, 671, 719, 767, 799, 831, 871, 959,
   1087, 1151, 1179, 1231, 1247, 1279, 1327, 1351, 1407, 1439, 1627, 1727, 1819, 1919, 1951,
   1959, 2047, 2111, 2159, 2239, 2287, 2299, 2431, 2511, 2527, 2559, 2587, 2591, 2607, 2719,
   2791, 2799, 2879, 2907, 2919, 2927, 3071, 3231, 3239, 3279, 3391, 3431, 3519, 3559, 3567,
   3711, 3739, 3791, 3839, 3867, 3911, 3967, 4079, 4187, 4199, 4287, 4319, 4351, 4379, 4479,
   4507, 4711, 4719, 4859, 5087, 5119, 5147, 5151, 5167, 5279, 5351, 5359, 5439, 5567, 5599,
   5631, 5659, 5759, 5791, 5799, 5839, 5887, 5919, 5951, 5991, 6079, 6127, 6207, 6271, 6299,
   6351, 6367, 6399, 6427, 6447, 6471, 6527, 6559, 6759, 6847, 6939, 7039, 7071, 7079, 7167,
   7231, 7279, 7359, 7407, 7419, 7551, 7631, 7647, 7679, 7711, 7727, 7911, 7919, 7999, 8027,
   8039, 8047, 8127, 8159, 8191, 8319, 8351, 8359, 8399, 8447, 8511, 8551, 8639, 8679, 8687,
   8831, 8859, 8911, 8959, 8987, 9031, 9087, 9119, 9199, 9307, 9319, 9439, 9471, 9499, 9627,
   9727, 9831, 9839, 9967, 9979, 10207, 10239] : List ℕ) →
  (∀ j, a 0 ≤ a j) →
  (∀ j, a (j + 1) = if a j % 2 = 0 then a j / 2 else 3 * a j + 1) →
  (∀ j, a j % 5 ≠ 0) → False

/-- Survivors from `655360` on: the open tail. -/
def H2 : Prop := ∀ a : ℕ → ℕ, 655360 ≤ a 0 →
  a 0 % 10240 ∈ ([27, 31, 159, 231, 239, 319, 359, 447, 479, 511, 539, 639, 671, 719, 767, 799, 831, 871, 959,
   1087, 1151, 1179, 1231, 1247, 1279, 1327, 1351, 1407, 1439, 1627, 1727, 1819, 1919, 1951,
   1959, 2047, 2111, 2159, 2239, 2287, 2299, 2431, 2511, 2527, 2559, 2587, 2591, 2607, 2719,
   2791, 2799, 2879, 2907, 2919, 2927, 3071, 3231, 3239, 3279, 3391, 3431, 3519, 3559, 3567,
   3711, 3739, 3791, 3839, 3867, 3911, 3967, 4079, 4187, 4199, 4287, 4319, 4351, 4379, 4479,
   4507, 4711, 4719, 4859, 5087, 5119, 5147, 5151, 5167, 5279, 5351, 5359, 5439, 5567, 5599,
   5631, 5659, 5759, 5791, 5799, 5839, 5887, 5919, 5951, 5991, 6079, 6127, 6207, 6271, 6299,
   6351, 6367, 6399, 6427, 6447, 6471, 6527, 6559, 6759, 6847, 6939, 7039, 7071, 7079, 7167,
   7231, 7279, 7359, 7407, 7419, 7551, 7631, 7647, 7679, 7711, 7727, 7911, 7919, 7999, 8027,
   8039, 8047, 8127, 8159, 8191, 8319, 8351, 8359, 8399, 8447, 8511, 8551, 8639, 8679, 8687,
   8831, 8859, 8911, 8959, 8987, 9031, 9087, 9119, 9199, 9307, 9319, 9439, 9471, 9499, 9627,
   9727, 9831, 9839, 9967, 9979, 10207, 10239] : List ℕ) →
  (∀ j, a 0 ≤ a j) →
  (∀ j, a (j + 1) = if a j % 2 = 0 then a j / 2 else 3 * a j + 1) →
  (∀ j, a j % 5 ≠ 0) → Function.Injective a → False

section Helpers

private def core : List ℕ :=
  [27, 31, 159, 231, 239, 319, 359, 447, 479, 511, 539, 639, 671, 719, 767, 799, 831, 871, 959,
   1087, 1151, 1179, 1231, 1247, 1279, 1327, 1351, 1407, 1439, 1627, 1727, 1819, 1919, 1951,
   1959, 2047, 2111, 2159, 2239, 2287, 2299, 2431, 2511, 2527, 2559, 2587, 2591, 2607, 2719,
   2791, 2799, 2879, 2907, 2919, 2927, 3071, 3231, 3239, 3279, 3391, 3431, 3519, 3559, 3567,
   3711, 3739, 3791, 3839, 3867, 3911, 3967, 4079, 4187, 4199, 4287, 4319, 4351, 4379, 4479,
   4507, 4711, 4719, 4859, 5087, 5119, 5147, 5151, 5167, 5279, 5351, 5359, 5439, 5567, 5599,
   5631, 5659, 5759, 5791, 5799, 5839, 5887, 5919, 5951, 5991, 6079, 6127, 6207, 6271, 6299,
   6351, 6367, 6399, 6427, 6447, 6471, 6527, 6559, 6759, 6847, 6939, 7039, 7071, 7079, 7167,
   7231, 7279, 7359, 7407, 7419, 7551, 7631, 7647, 7679, 7711, 7727, 7911, 7919, 7999, 8027,
   8039, 8047, 8127, 8159, 8191, 8319, 8351, 8359, 8399, 8447, 8511, 8551, 8639, 8679, 8687,
   8831, 8859, 8911, 8959, 8987, 9031, 9087, 9119, 9199, 9307, 9319, 9439, 9471, 9499, 9627,
   9727, 9831, 9839, 9967, 9979, 10207, 10239]

/-- Symbolic orbit of `A * q + B`: success if a term is below `10240 * q + r` or is a
multiple of `5`. -/
private def chk (r : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, A, B =>
    decide (A ≤ 10240 ∧ B + A < r + 10240) || decide (A % 5 = 0 ∧ B % 5 = 0) ||
    (decide (A % 2 = 0) &&
      (if B % 2 = 0 then chk r f (A / 2) (B / 2) else chk r f (3 * A) (3 * B + 1)))

private lemma chk_sound (a : ℕ → ℕ)
    (hrec : ∀ j, a (j + 1) = if a j % 2 = 0 then a j / 2 else 3 * a j + 1)
    (r q : ℕ) (hq : 1 ≤ q) : ∀ f A B j, a j = A * q + B → chk r f A B = true →
    ∃ i, a i < 10240 * q + r ∨ a i % 5 = 0
  | 0, _, _, _, _, h => by simp [chk] at h
  | f + 1, A, B, j, hj, h => by
    simp only [chk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with (⟨hA, hlt⟩ | ⟨hA5, hB5⟩) | ⟨h2, h⟩
    · refine ⟨j, Or.inl ?_⟩
      obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
      have := Nat.mul_le_mul_right p hA
      rw [hj, Nat.mul_add, Nat.mul_add]
      omega
    · refine ⟨j, Or.inr ?_⟩
      obtain ⟨c, rfl⟩ : ∃ c, A = 5 * c := ⟨A / 5, by omega⟩
      rw [hj, Nat.mul_assoc]
      omega
    · obtain ⟨c, rfl⟩ : ∃ c, A = 2 * c := ⟨A / 2, by omega⟩
      split_ifs at h with hB
      · refine chk_sound a hrec r q hq f _ _ (j + 1) ?_ h
        rw [hrec, hj, if_pos (by rw [Nat.mul_assoc]; omega), show 2 * c / 2 = c by omega,
          Nat.mul_assoc]
        omega
      · refine chk_sound a hrec r q hq f _ _ (j + 1) ?_ h
        rw [hrec, hj, if_neg (by rw [Nat.mul_assoc]; omega)]
        ring

set_option maxRecDepth 100000 in
private lemma tab0 : (List.range' (5120 * 0) 5120).all
    (fun r => chk r 40 10240 r || core.contains r) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab1 : (List.range' (5120 * 1) 5120).all
    (fun r => chk r 40 10240 r || core.contains r) = true := by
  decide +kernel

private lemma tab_ok (r : ℕ) (hr : r < 10240) :
    (chk r 40 10240 r || core.contains r) = true := by
  have key : ∀ i, i < 2 → ∀ x ∈ List.range' (5120 * i) 5120,
      (chk x 40 10240 x || core.contains x) = true := by
    intro i hi
    interval_cases i
    · exact List.all_eq_true.mp tab0
    · exact List.all_eq_true.mp tab1
  exact key (r / 5120) (by omega) r (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

end Helpers

theorem main : H1 → H2 → OMA.R_mse_5038841_R1_H2_R2_H1_R1_H2_R1.H1 := by
  intro h1 h2 a h0 hmin hrec h5 hinj
  by_cases hS : a 0 % 10240 ∈ core
  · by_cases hX : a 0 < 655360
    · exact h1 a h0 hX hS hmin hrec h5
    · exact h2 a (by omega) hS hmin hrec h5 hinj
  · have e := tab_ok (a 0 % 10240) (Nat.mod_lt _ (by norm_num))
    simp only [Bool.or_eq_true, List.contains_iff_mem] at e
    rcases e with e | e
    · obtain ⟨i, hi⟩ := chk_sound a hrec (a 0 % 10240) (a 0 / 10240) (by omega) 40 10240
        (a 0 % 10240) 0 (Nat.div_add_mod (a 0) 10240).symm e
      rw [Nat.div_add_mod] at hi
      rcases hi with hi | hi
      · exact absurd (hmin i) (by omega)
      · exact h5 i hi
    · exact hS e

end OMA.R_mse_5038841_R1_H2_R2_H1_R1_H2_R1_H1_R1
