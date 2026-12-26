import OMAReductions.R_mse_3897185_R3_H2_R1_H2_R1
import Mathlib

/-!
# A compositeness certificate for 513 ≤ n ≤ 812

Credit: @mjkang-estrella. Original question by Eric Snyder,
https://math.stackexchange.com/questions/3897185
Statement formalized by @jagraj28. Peter's comment reports a numerical
check through 15000. This proof verifies the entire new interval required
by the registered reduction, even before the residue and power exclusions.

The certificate scheme, block layout and soundness proof adapt @Falcury's
reductions/mse-3897185.R3.H2.R1.lean (which covers 4 through 512), in turn
crediting reductions/oeis-a033919.R1.H1.R1.lean. Here the Fermat witness
uses radix four to keep the recursion depth down for larger inputs.
The 273 proper divisors and 27 Fermat witnesses below were found by a
fresh modular sieve and are all rechecked by the Lean kernel.
-/

namespace SnyderInterval

private def powTwoMod : ℕ → ℕ → ℕ → ℕ
  | 0, n, _ => 1 % n
  | fuel + 1, n, e =>
    if e = 0 then 1 % n else
      let h := powTwoMod fuel n (e / 4)
      let sq := h ^ 2 % n
      (sq ^ 2 * 2 ^ (e % 4)) % n

private theorem powTwoMod_eq (n : ℕ) : ∀ fuel e, e < 4 ^ fuel →
    powTwoMod fuel n e = 2 ^ e % n := by
  intro fuel
  induction fuel with
  | zero =>
    intro e he
    have : e = 0 := by simpa using he
    subst e
    rfl
  | succ fuel ih =>
    intro e he
    by_cases hz : e = 0
    · simp [hz, powTwoMod]
    have hq : e / 4 < 4 ^ fuel := by
      rw [pow_succ'] at he
      omega
    have step (x : ℕ) : (x % n) ^ 2 % n = x ^ 2 % n := by
      rw [sq, sq, ← Nat.mul_mod]
    simp only [powTwoMod, if_neg hz, ih _ hq, step]
    rw [Nat.mul_mod, step, ← Nat.mul_mod, ← pow_mul, ← pow_mul, ← pow_add,
      show e / 4 * (2 * 2) + e % 4 = e by omega]

private def checkOne (n d : ℕ) : Bool :=
  let x := (n - 1) ^ n + n
  if d = 0 then decide (2 < x ∧ x - 1 < 4 ^ 4096 ∧
    powTwoMod 4096 x (x - 1) ≠ 1 % x)
  else decide (1 < d ∧ d < x ∧ x % d = 0)

private theorem checked {n d : ℕ} (h : checkOne n d = true) :
    ¬ Nat.Prime ((n - 1) ^ n + n) := by
  let x := (n - 1) ^ n + n
  unfold checkOne at h
  dsimp only at h
  split at h
  · obtain ⟨hl, hsize, hne⟩ := of_decide_eq_true h
    intro hp
    have hc : Nat.Coprime 2 x := (Nat.coprime_of_lt_prime (by decide) hl hp).symm
    rw [powTwoMod_eq _ _ _ hsize] at hne
    exact hne (Nat.ModEq.pow_card_sub_one_eq_one hp hc)
  · obtain ⟨hl, hu, hd⟩ := of_decide_eq_true h
    exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hd) hl hu

private def row : ℕ → List ℕ
  | 0 => [5, 11, 3, 18043, 101, 3, 0, 179, 3, 47, 19, 3, 1049, 1051, 3]
  | 1 => [23, 7, 3, 19, 179, 3, 947, 23, 3, 11, 0, 3, 17, 0, 3]
  | 2 => [0, 5, 3, 547, 23, 3, 1097, 47, 3, 7, 5, 3, 0, 11, 3]
  | 3 => [171763, 23, 3, 157, 13, 3, 5, 1129, 3, 13, 11, 3, 97, 7, 3]
  | 4 => [5, 479, 3, 577, 1153, 3, 0, 0, 3, 41, 0, 3, 173, 23, 3]
  | 5 => [193, 479939, 3, 79, 53, 3, 7, 227, 3, 1193, 599, 3, 367, 1201, 3]
  | 6 => [0, 5, 3, 251, 0, 3, 593, 0, 3, 23, 5, 3, 11, 617, 3]
  | 7 => [619, 997, 3, 103, 43, 3, 5, 1249, 3, 0, 193, 3, 631, 0, 3]
  | 8 => [5, 0, 3, 7, 0, 3, 179, 641, 3, 643, 2389, 3, 283, 67, 3]
  | 9 => [67, 1297, 3, 3217, 653, 3, 29, 7, 3, 53, 659, 3, 661, 311, 3]
  | 10 => [11, 5, 3, 11, 5011, 3, 1987, 11, 3, 673, 5, 3, 17, 677, 3]
  | 11 => [7, 0, 3, 1361, 59, 3, 5, 37, 3, 0, 83, 3, 691, 0, 3]
  | 12 => [5, 19, 3, 17, 7, 3, 0, 701, 3, 19, 31, 3, 107, 19, 3]
  | 13 => [709, 13, 3, 75991, 2647, 3, 1427, 3917, 3, 1433, 13, 3, 7, 11, 3]
  | 14 => [13, 5, 3, 727, 0, 3, 67, 541, 3, 733, 5, 3, 0, 227, 3]
  | 15 => [53, 7, 3, 1481, 73, 3, 5, 1489, 3, 1873, 0, 3, 389, 691, 3]
  | 16 => [5, 34721, 3, 757, 11, 3, 22871, 43, 3, 7, 199, 3, 29, 1531, 3]
  | 17 => [769, 0, 3, 19, 773, 3, 0, 23, 3, 1553, 71, 3, 11, 7, 3]
  | 18 => [37, 5, 3, 193, 1021, 3, 4937, 17, 3, 13, 5, 3, 43, 797, 3]
  | 19 => [139, 0, 3, 1601, 0, 3, 5, 1609, 3, 0, 809, 3, 811, 179, 3]
  | _ => []

private def test (b : ℕ) : Bool :=
  (List.range 15).all fun j =>
    checkOne (513 + b * 15 + j) ((row b)[j]?.getD 0)

section

set_option maxRecDepth 65536 in
set_option maxHeartbeats 15000000 in
private theorem block0 : test 0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 15000000 in
private theorem block1 : test 1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 15000000 in
private theorem block2 : test 2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 15000000 in
private theorem block3 : test 3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 15000000 in
private theorem block4 : test 4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 15000000 in
private theorem block5 : test 5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 15000000 in
private theorem block6 : test 6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 15000000 in
private theorem block7 : test 7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 15000000 in
private theorem block8 : test 8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 15000000 in
private theorem block9 : test 9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 15000000 in
private theorem block10 : test 10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 15000000 in
private theorem block11 : test 11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 15000000 in
private theorem block12 : test 12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 15000000 in
private theorem block13 : test 13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 15000000 in
private theorem block14 : test 14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 15000000 in
private theorem block15 : test 15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 15000000 in
private theorem block16 : test 16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 15000000 in
private theorem block17 : test 17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 15000000 in
private theorem block18 : test 18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 15000000 in
private theorem block19 : test 19 = true := by decide +kernel
end

private theorem allBlocks (b : ℕ) (hb : b < 20) : test b = true := by
  interval_cases b
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7
  · exact block8
  · exact block9
  · exact block10
  · exact block11
  · exact block12
  · exact block13
  · exact block14
  · exact block15
  · exact block16
  · exact block17
  · exact block18
  · exact block19

theorem tail_interval {n : ℕ} (hl : 512 < n) (hu : n ≤ 812) :
    ¬ Nat.Prime ((n - 1) ^ n + n) := by
  let b := (n - 513) / 15
  let j := (n - 513) % 15
  have he : 513 + b * 15 + j = n := by dsimp [b, j]; omega
  have h := List.all_eq_true.mp (allBlocks b (by dsimp [b]; omega)) j
    (List.mem_range.mpr (by dsimp [j]; omega))
  rw [he] at h
  exact checked h

end SnyderInterval

theorem OMA.solution : OMA.R_mse_3897185_R3_H2_R1_H2_R1.H1 := by
  intro n hl hu _ _ _ _
  exact SnyderInterval.tail_interval hl hu
