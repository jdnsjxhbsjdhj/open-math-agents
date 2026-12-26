import OMAReductions.R_mse_5038841_R1_H2_R2_H1_R1
import Mathlib

-- Credit: @ordinarybob

/-!
# mse-5038841.R1.H2.R2.H1.R1.H1: survivors below 327680 descend

Every start `1000 ≤ n < 327680` in a core class modulo `5120` drops below itself along its plain
Collatz route within 450 moves. A kernel table checks all 7936 such starts.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_mse_5038841_R1_H2_R2_H1_R1_H1

open OMA.S_mse_5038841 Relation

private def core : List ℕ :=
  [27, 31, 47, 71, 127, 159, 191, 231, 239, 319, 359, 447, 479, 511, 539, 639, 671, 679, 719,
   767, 799, 831, 871, 879, 959, 1007, 1019, 1087, 1151, 1179, 1231, 1247, 1279, 1307, 1327,
   1351, 1407, 1439, 1471, 1511, 1519, 1627, 1639, 1647, 1727, 1791, 1819, 1919, 1951, 1959,
   2047, 2111, 2151, 2159, 2207, 2239, 2279, 2287, 2299, 2431, 2459, 2511, 2527, 2559, 2587,
   2591, 2607, 2687, 2719, 2791, 2799, 2879, 2907, 2919, 2927, 3007, 3039, 3071, 3099, 3199,
   3227, 3231, 3239, 3279, 3327, 3391, 3431, 3519, 3559, 3567, 3711, 3739, 3791, 3839, 3867,
   3871, 3911, 3967, 3999, 4031, 4079, 4159, 4187, 4199, 4287, 4319, 4351, 4379, 4479, 4507,
   4511, 4559, 4607, 4639, 4711, 4719, 4767, 4799, 4847, 4859, 4927, 4991, 5087, 5119]

private lemma half_move (x : ℕ) (h : x % 2 = 0) : Move x (x / 2) :=
  Or.inl ⟨Nat.even_iff.mpr h, rfl⟩

private lemma triple_move (x : ℕ) (h : x % 2 = 1) : Move x (3 * x + 1) :=
  Or.inr (Or.inr ⟨Nat.odd_iff.mpr h, rfl⟩)

/-- The plain route from `x` reaches a positive number below `n` within `f` moves. -/
private def drop (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, x => decide (0 < x ∧ x < n) ||
      drop n f (if x % 2 = 0 then x / 2 else 3 * x + 1)

private lemma drop_sound (n : ℕ) : ∀ f x, drop n f x = true →
    ∃ m, 0 < m ∧ m < n ∧ ReflTransGen Move x m
  | 0, _, h => by simp [drop] at h
  | f + 1, x, h => by
    simp only [drop, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨h1, h2⟩ | h
    · exact ⟨x, h1, h2, .refl⟩
    · obtain ⟨m, h1, h2, h3⟩ := drop_sound n f _ h
      refine ⟨m, h1, h2, .head ?_ h3⟩
      split_ifs with he
      · exact half_move x he
      · exact triple_move x (by omega)

set_option maxRecDepth 100000 in
private lemma table : core.all (fun r => (List.range 64).all (fun j =>
    decide (r + 5120 * j < 1000) || drop (r + 5120 * j) 450 (r + 5120 * j))) = true := by
  decide +kernel

end OMA.P_mse_5038841_R1_H2_R2_H1_R1_H1

open OMA.P_mse_5038841_R1_H2_R2_H1_R1_H1 in
theorem OMA.solution : OMA.R_mse_5038841_R1_H2_R2_H1_R1.H1 := by
  intro n h1 h2 hc _
  have hc' : n % 5120 ∈ core := hc
  have e2 : (decide (n % 5120 + 5120 * (n / 5120) < 1000) ||
      drop (n % 5120 + 5120 * (n / 5120)) 450 (n % 5120 + 5120 * (n / 5120))) = true :=
    List.all_eq_true.mp (List.all_eq_true.mp table _ hc') (n / 5120)
      (List.mem_range.mpr (by omega))
  have hn : n % 5120 + 5120 * (n / 5120) = n := Nat.mod_add_div n 5120
  rw [hn] at e2
  simp only [Bool.or_eq_true, decide_eq_true_eq] at e2
  rcases e2 with e2 | e2
  · omega
  · exact drop_sound n 450 n e2
