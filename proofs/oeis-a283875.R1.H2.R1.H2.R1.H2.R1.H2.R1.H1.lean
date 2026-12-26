import OMAReductions.R_oeis_a283875_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Step oeis-a283875.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a283875.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @mattdax
-- H1 := ∀ n : ℕ, 750 < n → n ≤ 900 → 7 < n → ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = n

namespace TwinSums

open OMA.S_oeis_a283875

-- The same summands occur in many partitions. Verify each distinct one once.
private def pool : List ℕ :=
  [43, 103, 137, 139, 149, 151, 179, 181, 191, 193, 197, 199, 227, 229, 239, 241, 269, 271, 281, 283, 311, 313, 347, 419]

private theorem all_twins : ∀ p ∈ pool, IsTwinPrime p := by
  intro p h
  simp only [pool, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals unfold IsTwinPrime
  all_goals decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/249422 (via LTS Wiki)
-- Credit: @NickPlaysCrypto for checkTree and its soundness proof.
private def checkTree (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, i => f i
  | d + 1, i => checkTree f d i && checkTree f d (i + 2 ^ d)

private theorem checkTree_merge (f : ℕ → Bool) (d i : ℕ)
    (h1 : checkTree f d i = true) (h2 : checkTree f d (i + 2 ^ d) = true) :
    checkTree f (d + 1) i = true := by
  unfold checkTree
  rw [h1, h2]
  rfl

private theorem checkTree_sound (f : ℕ → Bool) (d i : ℕ) (h : checkTree f d i = true) :
    ∀ t, i ≤ t → t < i + 2 ^ d → f t = true := by
  induction d generalizing i with
  | zero =>
    intro t h1 h2
    have : t = i := by omega
    subst this; exact h
  | succ d ih =>
    intro t h1 h2
    unfold checkTree at h
    rw [Bool.and_eq_true] at h
    by_cases hmid : t < i + 2 ^ d
    · exact ih i h.1 t h1 hmid
    · exact ih (i + 2 ^ d) h.2 t (by omega) (by rw [Nat.pow_succ] at h2; omega)

-- Four 9-bit summands per row, with zero marking an absent fourth entry.
private def packedRowBlock (i : ℕ) : ℕ :=
  cond (Nat.blt i 64)
    (cond (Nat.blt i 32)
      (0x62b158abf0043e1eef62b1582c1004361af162b1582bf004361aef62b157ebf004de36b562b0582bf004de6e9760b0582c10043e1ee560b0582bf0043e1ee360b057ebf004361ae560afd7ebf004361ae35fafd7ebf00465e2f162b0582b30046632c760b0582b50046632c560b0582b30046e36bf60b057eb30046632c15fafd7eb50043de2f15fafd7eb300435e2f1)
      (0x71b8d6ab30043e1f0f71b8d66b30043e1f0d71b1d82bf0043e1b0d71b1d7ebf004361b0d71b1d8eb50046e36ef71b8d8e970046632f171b8d8e950046632ef71b8d8a950056e728b71b8d82970056eb66763b1d8ec70046e36e563b1d8ec5004661ef163b1d8ac50046632e563b1d8ec10046632e362b158ac5004de36c163b1d8abf004de36bf62b158ac10043e1ef1))
    (cond (Nat.blt i 96)
      (0x71b8d8ec10046e331971b8d8ebf00466331971b8d8abf0056e72b571b8d82c10056e72b371b8d82bf0046e370f71b8d7ebf0046e370d71b8d8eb500466330f71b8dc69700466330d71b8dc6950056e36c771b8d82b50056e36c571b8d82b30046e1f0f71b8d7eb3004661f0f71b1d8ec5004661f0d71b8dc68b004661b0d71b8dc689004e672bf71b8d6ab5004de6ec1)
      (cond (Nat.blt i 128)
        (0x71b8dc6c5004de371b72b95c6bf004de371971b8dc6c1004de331971b8dc6bf0056e36f177bbd8ec10056e36ef72b95cab5004e672f172b95cab3004de370f72b95c6b3004de6ef171b8dc6b5004de6eef71b8dc6b30056e72c777bbdca970056e72c572b958ec7004e672e572b958ec5004de1f0f71b8d8ec7004de6ee571b8d8ec50046e371b71b8d8ac50046e3719)
        (0x77bbdcac10056e72ef77bbddeb5004e6730f77bbddeb3004e6730d77b95cac5004de6f0f77b95c6c5004de6f0d77b95cac10056e72e577bbdcab50056eb6c172b95cac70056eb6bf72b95cac50068e729772b95c6c50068f462b71b8dc6c7004e6371b)))

private def packedRow (i : ℕ) : ℕ :=
  (packedRowBlock i >>> (36 * (i % 32))) % 68719476736

private def parts (i : ℕ) : List ℕ :=
  let w := packedRow i
  let t := w >>> 27
  w % 512 :: (w >>> 9) % 512 :: (w >>> 18) % 512 :: (if t = 0 then [] else [t])

private def test (i : ℕ) : Bool :=
  let l := parts i
  decide (150 ≤ i) ||
    (decide (l.length ≤ 4) && l.all (fun p => pool.contains p) && decide (l.sum = 751 + i))

private theorem verify_5_0 : checkTree test 5 0 = true :=
  by decide +kernel
private theorem verify_5_32 : checkTree test 5 32 = true :=
  by decide +kernel
private theorem verify_5_64 : checkTree test 5 64 = true :=
  by decide +kernel
private theorem verify_5_96 : checkTree test 5 96 = true :=
  by decide +kernel
private theorem verify_5_128 : checkTree test 5 128 = true :=
  by decide +kernel
private theorem verify_5_160 : checkTree test 5 160 = true :=
  by decide +kernel
private theorem verify_5_192 : checkTree test 5 192 = true :=
  by decide +kernel
private theorem verify_5_224 : checkTree test 5 224 = true :=
  by decide +kernel
private theorem verify_6_0 : checkTree test 6 0 = true :=
  checkTree_merge test 5 0 verify_5_0 verify_5_32
private theorem verify_6_64 : checkTree test 6 64 = true :=
  checkTree_merge test 5 64 verify_5_64 verify_5_96
private theorem verify_6_128 : checkTree test 6 128 = true :=
  checkTree_merge test 5 128 verify_5_128 verify_5_160
private theorem verify_6_192 : checkTree test 6 192 = true :=
  checkTree_merge test 5 192 verify_5_192 verify_5_224
private theorem verify_7_0 : checkTree test 7 0 = true :=
  checkTree_merge test 6 0 verify_6_0 verify_6_64
private theorem verify_7_128 : checkTree test 7 128 = true :=
  checkTree_merge test 6 128 verify_6_128 verify_6_192
private theorem verify_8_0 : checkTree test 8 0 = true :=
  checkTree_merge test 7 0 verify_7_0 verify_7_128

private theorem interval (n : ℕ) (hl : 750 < n) (hu : n ≤ 900) :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = n := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show 751 ≤ n by omega)
  have h := checkTree_sound test 8 0 verify_8_0 i (Nat.zero_le _) (by omega)
  simp only [test, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.contains_iff] at h
  rcases h with he | ⟨⟨hlen, hmem⟩, hsum⟩
  · omega
  · exact ⟨parts i, hlen, fun p hp => all_twins p (hmem p hp), hsum⟩

end TwinSums

theorem OMA.solution : OMA.R_oeis_a283875_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu _
  exact TwinSums.interval n hl hu
