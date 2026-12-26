import OMAReductions.R_oeis_a256224_R2_H2_R1

/-!
# The first value having four distinct prime divisors in OEIS A256224

Only 210 qualifies in the interval from 1 to 300. Its occurrence at index 277
agrees with the table of Alois P. Heinz and Peter J. C. Moses at
https://oeis.org/A256224/b256224.txt. See also @perturbedmuffin's numerical
observations in desk note 3128413. The sequence is due to Vladimir Shevelev,
formalized by @max-otc. The reduction is by @jh005479-sudo (PR 162630),
with the interval split by @walterreade (receipt 133759).

We recompute a prefix and certify every minimum, including the exclusion of
zero. A bit mask represents the set of previous entries. The two previous
values suffice for the gcd tests. The definition of a reads index n from
the list with n + 3 terms, so we verify through term 280.
-/

namespace A256224Prefix

open OMA.S_oeis_a256224

private def good (u x y m : ℕ) : Bool :=
  !u.testBit m && Nat.beq (Nat.gcd x m) 1 &&
    Nat.beq (Nat.gcd y m).primeFactors.card 1

private def check (u x y : ℕ) : List ℕ → Bool
  | [] => true
  | m :: ms =>
    good u x y m && (List.range m).all (fun z => !good u x y z) &&
      check (u ||| 2 ^ m) m x ms

private theorem valid {k u : ℕ}
    (mask : ∀ z, u.testBit z = false ↔ z ∉ f k) (z : ℕ) :
    good u ((f k).getD 0 0) ((f k).getD 1 0) z = true ↔
      z ∉ f k ∧ IsPrimePow (Nat.gcd ((f k).getD 1 0) z) ∧
      Nat.gcd ((f k).getD 0 0) z = 1 := by
  simp [good, mask, isPrimePow_iff_card_primeFactors_eq_one, and_assoc, and_comm]

private theorem verifySteps (ms : List ℕ) (k u : ℕ)
    (mask : ∀ z, u.testBit z = false ↔ z ∉ f k)
    (h : check u ((f k).getD 0 0) ((f k).getD 1 0) ms = true) :
    f (k + ms.length) = ms.reverse ++ f k := by
  induction ms generalizing k u with
  | nil => simp
  | cons m ms ih =>
    rw [check, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨hm, lower⟩, rest⟩ := h
    let S := {z : ℕ | z ∉ f k ∧ IsPrimePow (Nat.gcd ((f k).getD 1 0) z) ∧
      Nat.gcd ((f k).getD 0 0) z = 1}
    have mem : m ∈ S := (valid mask m).mp hm
    have least : sInf S = m := by
      refine le_antisymm (Nat.sInf_le mem) (Nat.le_of_not_gt fun hlt => ?_)
      have yes := (valid mask _).mpr (Nat.sInf_mem (show S.Nonempty from ⟨m, mem⟩))
      have no := lower (sInf S) (List.mem_range.mpr hlt)
      rw [yes] at no
      contradiction
    have step : f (k + 1) = m :: f k := by
      rw [f]
      exact congrArg (fun z => z :: f k) least
    have next : ∀ z, (u ||| 2 ^ m).testBit z = false ↔ z ∉ f (k + 1) := by
      intro z
      rw [step, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_false_iff, mask,
        decide_eq_false_iff_not, List.mem_cons, not_or, eq_comm (a := m)]
      exact and_comm
    have more := ih (k+1) (u ||| 2 ^ m) next (by rw [step]; exact rest)
    rw [step] at more
    rw [List.length_cons, show k + (ms.length + 1) = k + 1 + ms.length by omega, more]
    simp

private def values : List ℕ :=
  [4, 9, 8, 15, 14, 5, 6, 25, 16, 35, 12, 7, 10, 21, 22, 27, 11,
   18, 55, 26, 33, 13, 24, 65, 28, 39, 20, 51, 32, 17, 30, 119, 38, 49,
   19, 42, 95, 34, 45, 44, 57, 40, 63, 46, 75, 23, 36, 115, 52, 69, 50,
   81, 56, 87, 62, 29, 31, 58, 93, 64, 99, 68, 77, 48, 91, 74, 105, 37,
   54, 185, 76, 85, 66, 125, 82, 135, 41, 70, 123, 86, 111, 43, 60, 301, 88,
   129, 80, 117, 92, 141, 98, 47, 72, 235, 104, 145, 84, 155, 94, 165, 106, 121,
   53, 110, 159, 112, 153, 100, 147, 116, 133, 78, 161, 118, 175, 59, 90, 413, 122,
   177, 61, 96, 305, 124, 183, 128, 171, 130, 189, 134, 195, 67, 102, 335, 142, 201,
   71, 108, 355, 136, 205, 114, 215, 146, 225, 73, 126, 365, 148, 219, 140, 207, 152,
   213, 154, 237, 143, 79, 132, 395, 164, 245, 138, 203, 158, 217, 120, 259, 166, 231,
   83, 144, 415, 172, 249, 160, 243, 176, 255, 178, 187, 89, 170, 267, 182, 261, 169,
   150, 221, 184, 247, 162, 209, 188, 253, 156, 275, 194, 265, 97, 180, 679, 202, 273,
   101, 174, 505, 196, 285, 206, 279, 103, 168, 515, 208, 295, 186, 325, 212, 299, 190,
   351, 214, 291, 107, 192, 535, 218, 315, 109, 198, 545, 224, 327, 200, 297, 226, 303,
   113, 204, 565, 232, 339, 220, 309, 236, 321, 230, 333, 238, 345, 242, 357, 244, 287,
   216, 329, 248, 343, 222, 371, 250, 399, 254, 323, 127, 228, 635, 256, 375, 262, 363,
   131, 210, 1441, 268, 319]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked : check (2^3 ||| (2^2 ||| 2^1)) 3 2 values = true := by
  decide +kernel

private theorem witness : a 277 = 210 := by
  have init : ∀ z, (2^3 ||| (2^2 ||| 2^1) : ℕ).testBit z = false ↔ z ∉ f 0 := by
    intro z
    rw [f]
    simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_false_iff,
      decide_eq_false_iff_not, List.mem_cons, not_or]
    simp
    omega
  have h := verifySteps values 0 _ init checked
  rw [show 0 + values.length = 277 by decide +kernel] at h
  rw [a, h, List.reverse_append, List.reverse_reverse, f]
  decide +kernel

set_option maxRecDepth 4096 in
private theorem only : ∀ m ∈ List.range 301, 4 ≤ m.primeFactors.card → m = 210 := by
  decide +kernel

end A256224Prefix

theorem OMA.solution : OMA.R_oeis_a256224_R2_H2_R1.H1 := by
  intro m _ hm many
  rw [A256224Prefix.only m (List.mem_range.mpr (Nat.lt_succ_of_le hm)) many]
  exact ⟨277, by decide, A256224Prefix.witness⟩
