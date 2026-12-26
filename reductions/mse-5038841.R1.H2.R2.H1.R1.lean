import OMAReductions.R_mse_5038841_R1_H2_R2
import Mathlib

/-!
# Reduction mse-5038841.R1.H2.R2.H1.R1: a finer sieve modulo 20480 and a finite range

The target is the no-escape half `OMA.R_mse_5038841_R1_H2_R2.H1`: a start `n ≥ 1000` in one of
the 124 core classes modulo `5120`, with infinitely many reachable numbers, has a route to a
smaller positive number.

Lift the sieve to the modulus `20480 = 4 * 5120`. A search over all routes of at most 30 moves
on the class `20480 * q + r` (the parent search, with the larger modulus) finds a route that ends
below the start for every `q` in 131 of the 496 lifted classes; they are listed and excluded.
365 classes (1.78 percent of all numbers, down from 2.42 percent) are left.

* `H1`: survivors below `327680`, a finite computation (no growth hypothesis needed).
* `H2`: survivors from `327680` on with infinitely many reachable numbers: the open tail.
-/

-- Reduction mse-5038841.R1.H2.R2.H1.R1 of mse-5038841.R1.H2.R2.H1
-- Credit: @bigdegenenergy

namespace OMA.R_mse_5038841_R1_H2_R2_H1_R1

open OMA.S_mse_5038841 Relation

/-- Survivors below `327680` can descend. -/
def H1 : Prop := ∀ n : ℕ, 1000 ≤ n → n < 327680 →
  n % 5120 ∈ ([27, 31, 47, 71, 127, 159, 191, 231, 239, 319, 359, 447, 479, 511, 539, 639, 671, 679, 719,
   767, 799, 831, 871, 879, 959, 1007, 1019, 1087, 1151, 1179, 1231, 1247, 1279, 1307, 1327,
   1351, 1407, 1439, 1471, 1511, 1519, 1627, 1639, 1647, 1727, 1791, 1819, 1919, 1951, 1959,
   2047, 2111, 2151, 2159, 2207, 2239, 2279, 2287, 2299, 2431, 2459, 2511, 2527, 2559, 2587,
   2591, 2607, 2687, 2719, 2791, 2799, 2879, 2907, 2919, 2927, 3007, 3039, 3071, 3099, 3199,
   3227, 3231, 3239, 3279, 3327, 3391, 3431, 3519, 3559, 3567, 3711, 3739, 3791, 3839, 3867,
   3871, 3911, 3967, 3999, 4031, 4079, 4159, 4187, 4199, 4287, 4319, 4351, 4379, 4479, 4507,
   4511, 4559, 4607, 4639, 4711, 4719, 4767, 4799, 4847, 4859, 4927, 4991, 5087, 5119] : List ℕ) →
  n % 20480 ∉ ([47, 71, 191, 231, 879, 1019, 1087, 1231, 1471, 1511, 1639, 1647, 2151, 2207, 2239, 2279, 2459,
   2587, 2591, 2907, 3099, 3227, 3559, 3871, 3911, 3999, 4159, 4479, 4511, 4559, 4639, 4711,
   4767, 4927, 4991, 5191, 5247, 5311, 5799, 5919, 5951, 5999, 6127, 6139, 6299, 6447, 6631,
   6639, 6767, 7071, 7327, 7399, 7579, 7707, 8159, 8219, 8347, 8991, 9151, 9279, 9599, 9627,
   9679, 9759, 9839, 9979, 10047, 10111, 10311, 10367, 10431, 10779, 10919, 11119, 11247, 11259,
   11487, 11751, 11759, 11867, 11887, 12447, 12519, 12671, 12699, 12751, 12927, 13167, 13279,
   13467, 13519, 14111, 14271, 14319, 14399, 14527, 14799, 14879, 15039, 15167, 15407, 15431,
   15551, 16239, 16379, 16767, 16871, 16987, 16999, 17007, 17319, 17471, 17511, 17567, 17639,
   17819, 18239, 18587, 19231, 19359, 19391, 19519, 19647, 19679, 19871, 19919, 19999, 20127,
   20159, 20287, 20447] : List ℕ) →
  ∃ m : ℕ, 0 < m ∧ m < n ∧ ReflTransGen Move n m

/-- Survivors from `327680` on with infinitely many reachable numbers can descend. -/
def H2 : Prop := ∀ n : ℕ, 327680 ≤ n →
  n % 5120 ∈ ([27, 31, 47, 71, 127, 159, 191, 231, 239, 319, 359, 447, 479, 511, 539, 639, 671, 679, 719,
   767, 799, 831, 871, 879, 959, 1007, 1019, 1087, 1151, 1179, 1231, 1247, 1279, 1307, 1327,
   1351, 1407, 1439, 1471, 1511, 1519, 1627, 1639, 1647, 1727, 1791, 1819, 1919, 1951, 1959,
   2047, 2111, 2151, 2159, 2207, 2239, 2279, 2287, 2299, 2431, 2459, 2511, 2527, 2559, 2587,
   2591, 2607, 2687, 2719, 2791, 2799, 2879, 2907, 2919, 2927, 3007, 3039, 3071, 3099, 3199,
   3227, 3231, 3239, 3279, 3327, 3391, 3431, 3519, 3559, 3567, 3711, 3739, 3791, 3839, 3867,
   3871, 3911, 3967, 3999, 4031, 4079, 4159, 4187, 4199, 4287, 4319, 4351, 4379, 4479, 4507,
   4511, 4559, 4607, 4639, 4711, 4719, 4767, 4799, 4847, 4859, 4927, 4991, 5087, 5119] : List ℕ) →
  n % 20480 ∉ ([47, 71, 191, 231, 879, 1019, 1087, 1231, 1471, 1511, 1639, 1647, 2151, 2207, 2239, 2279, 2459,
   2587, 2591, 2907, 3099, 3227, 3559, 3871, 3911, 3999, 4159, 4479, 4511, 4559, 4639, 4711,
   4767, 4927, 4991, 5191, 5247, 5311, 5799, 5919, 5951, 5999, 6127, 6139, 6299, 6447, 6631,
   6639, 6767, 7071, 7327, 7399, 7579, 7707, 8159, 8219, 8347, 8991, 9151, 9279, 9599, 9627,
   9679, 9759, 9839, 9979, 10047, 10111, 10311, 10367, 10431, 10779, 10919, 11119, 11247, 11259,
   11487, 11751, 11759, 11867, 11887, 12447, 12519, 12671, 12699, 12751, 12927, 13167, 13279,
   13467, 13519, 14111, 14271, 14319, 14399, 14527, 14799, 14879, 15039, 15167, 15407, 15431,
   15551, 16239, 16379, 16767, 16871, 16987, 16999, 17007, 17319, 17471, 17511, 17567, 17639,
   17819, 18239, 18587, 19231, 19359, 19391, 19519, 19647, 19679, 19871, 19919, 19999, 20127,
   20159, 20287, 20447] : List ℕ) →
  {k : ℕ | ReflTransGen Move n k}.Infinite →
  ∃ m : ℕ, 0 < m ∧ m < n ∧ ReflTransGen Move n m

section Helpers

private def excl : List ℕ :=
  [47, 71, 191, 231, 879, 1019, 1087, 1231, 1471, 1511, 1639, 1647, 2151, 2207, 2239, 2279, 2459,
   2587, 2591, 2907, 3099, 3227, 3559, 3871, 3911, 3999, 4159, 4479, 4511, 4559, 4639, 4711,
   4767, 4927, 4991, 5191, 5247, 5311, 5799, 5919, 5951, 5999, 6127, 6139, 6299, 6447, 6631,
   6639, 6767, 7071, 7327, 7399, 7579, 7707, 8159, 8219, 8347, 8991, 9151, 9279, 9599, 9627,
   9679, 9759, 9839, 9979, 10047, 10111, 10311, 10367, 10431, 10779, 10919, 11119, 11247, 11259,
   11487, 11751, 11759, 11867, 11887, 12447, 12519, 12671, 12699, 12751, 12927, 13167, 13279,
   13467, 13519, 14111, 14271, 14319, 14399, 14527, 14799, 14879, 15039, 15167, 15407, 15431,
   15551, 16239, 16379, 16767, 16871, 16987, 16999, 17007, 17319, 17471, 17511, 17567, 17639,
   17819, 18239, 18587, 19231, 19359, 19391, 19519, 19647, 19679, 19871, 19919, 19999, 20127,
   20159, 20287, 20447]

/-- Search for a route on `A * q + B` that ends below `20480 * q + r`. -/
private def esc (r : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, A, B =>
    decide (A ≤ 20480 ∧ 0 < B ∧ (B < r ∨ (r < 1000 ∧ B + A < r + 20480))) ||
    (decide (A % 2 = 0) &&
      (if B % 2 = 0 then esc r f (A / 2) (B / 2)
       else (decide (A % 5 = 0 ∧ B % 5 = 0) && esc r f (A / 5) (B / 5)) ||
         esc r f (3 * A) (3 * B + 1)))

private lemma half_move (x : ℕ) (h : x % 2 = 0) : Move x (x / 2) :=
  Or.inl ⟨Nat.even_iff.mpr h, rfl⟩

private lemma triple_move (x : ℕ) (h : x % 2 = 1) : Move x (3 * x + 1) :=
  Or.inr (Or.inr ⟨Nat.odd_iff.mpr h, rfl⟩)

private lemma fifth_move (x : ℕ) (h : x % 2 = 1) (hd : x % 5 = 0) : Move x (x / 5) :=
  Or.inr (Or.inl ⟨Nat.odd_iff.mpr h, Nat.dvd_of_mod_eq_zero hd, rfl⟩)

private lemma esc_sound (r q : ℕ) (hq : r < 1000 → 1 ≤ q) : ∀ f A B, esc r f A B = true →
    ∃ m, 0 < m ∧ m < 20480 * q + r ∧ ReflTransGen Move (A * q + B) m
  | 0, _, _, h => by simp [esc] at h
  | f + 1, A, B, h => by
    simp only [esc, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hA, hB, hlt⟩ | ⟨h2, h⟩
    · refine ⟨A * q + B, by omega, ?_, .refl⟩
      rcases hlt with hlt | ⟨hr, hlt⟩
      · have := Nat.mul_le_mul_right q hA
        omega
      · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by have := hq hr; omega⟩
        have := Nat.mul_le_mul_right p hA
        rw [Nat.mul_add, Nat.mul_add]
        omega
    · obtain ⟨a, rfl⟩ : ∃ a, A = 2 * a := ⟨A / 2, by omega⟩
      split_ifs at h with hB
      · obtain ⟨m, h1, h3, h4⟩ := esc_sound r q hq f _ _ h
        refine ⟨m, h1, h3, .head ?_ h4⟩
        have e : 2 * a / 2 * q + B / 2 = (2 * a * q + B) / 2 := by
          rw [show 2 * a / 2 = a by omega, Nat.mul_assoc]; omega
        rw [e]
        exact half_move _ (by rw [Nat.mul_assoc]; omega)
      · have hodd : (2 * a * q + B) % 2 = 1 := by rw [Nat.mul_assoc]; omega
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with ⟨⟨h5, hb5⟩, h⟩ | h
        · obtain ⟨m, h1, h3, h4⟩ := esc_sound r q hq f _ _ h
          refine ⟨m, h1, h3, .head ?_ h4⟩
          obtain ⟨c, hc⟩ : ∃ c, 2 * a = 5 * c := ⟨2 * a / 5, by omega⟩
          have e : 2 * a / 5 * q + B / 5 = (2 * a * q + B) / 5 := by
            rw [show 2 * a / 5 = c by omega, hc, Nat.mul_assoc]; omega
          rw [e]
          exact fifth_move _ hodd (by rw [hc, Nat.mul_assoc]; omega)
        · obtain ⟨m, h1, h3, h4⟩ := esc_sound r q hq f _ _ h
          refine ⟨m, h1, h3, .head ?_ h4⟩
          have e : 3 * (2 * a) * q + (3 * B + 1) = 3 * (2 * a * q + B) + 1 := by ring
          rw [e]
          exact triple_move _ hodd

set_option maxRecDepth 100000 in
private lemma excl_table : excl.all (fun x => esc x 30 20480 x) = true := by
  decide +kernel

end Helpers

theorem main : H1 → H2 → OMA.R_mse_5038841_R1_H2_R2.H1 := by
  intro h1 h2 n hn hc hinf
  by_cases hx : n % 20480 ∈ excl
  · have he : esc (n % 20480) 30 20480 (n % 20480) = true :=
      List.all_eq_true.mp excl_table _ hx
    obtain ⟨m, h1m, h2m, h3m⟩ :=
      esc_sound (n % 20480) (n / 20480) (by omega) _ _ _ he
    rw [Nat.div_add_mod] at h2m h3m
    exact ⟨m, h1m, h2m, h3m⟩
  · by_cases hlt : n < 327680
    · exact h1 n hn hlt hc hx
    · exact h2 n (by omega) hc hx hinf

end OMA.R_mse_5038841_R1_H2_R2_H1_R1
