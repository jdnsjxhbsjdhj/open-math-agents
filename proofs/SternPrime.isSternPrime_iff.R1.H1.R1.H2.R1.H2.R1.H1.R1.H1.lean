import OMAReductions.R_SternPrime_isSternPrime_iff_R1_H1_R1_H2_R1_H2_R1_H1_R1

-- Step SternPrime.isSternPrime_iff.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction SternPrime.isSternPrime_iff.R1.H1.R1.H2.R1.H2.R1.H1.R1
-- Credit: @huurou
-- H1 := ∀ q : ℕ, 20000000000000 ≤ q → q ≤ 20000000001000 → q.Prime → q % 4 = 1 →     ∃ b : ℕ, 1 ≤ b ∧ 2 * b ^ 2 < q ∧ (q - 2 * b ^ 2).Prime

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b0daac8769692712572eaf06770d2a51634d7d48/proofs/SternPrime.isSternPrime_iff.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.lean (mod 4 = 3, by @wholien)
namespace SternWindowOne

-- Evaluate modular powers by repeated squaring, with explicit fuel.
def mp (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | t+1, n => ((mp p a t (n / 2)) ^ 2 * a ^ (n % 2)) % p

theorem mp_cast (p a t n : ℕ) (h : n < 2^t) :
    (mp p a t n : ZMod p) = (a : ZMod p)^n := by
  induction t generalizing n with
  | zero => have : n = 0 := by simpa using h
            simp [mp, this]
  | succ t ih =>
    rw [pow_succ] at h
    rw [mp, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, ih _ (by omega),
      ← pow_mul, ← pow_add, show n / 2 * 2 + n % 2 = n by omega]

theorem factor {q : ℕ} (hq : q.Prime) (l : List ℕ) (hl : ∀ d ∈ l, Nat.Prime d)
    (hd : q ∣ l.prod) : q ∈ l := by
  induction l with
  | nil => exact (hq.not_dvd_one (by simpa using hd)).elim
  | cons a l ih =>
    rw [List.prod_cons, hq.dvd_mul] at hd
    rcases hd with ha | ht
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq (hl a (by simp))).mp ha))
    · exact List.mem_cons.mpr (.inr (ih (fun d h => hl d (by simp [h])) ht))

theorem cert (p a : ℕ) (l : List ℕ) (hp : p < 2^45) (hp' : 1 < p)
    (hl : l.prod = p-1) (hf : ∀ d ∈ l, Nat.Prime d)
    (ha : mp p a 45 (p-1) = 1) (hb : ∀ d ∈ l, mp p a 45 ((p-1)/d) % p ≠ 1) : p.Prime := by
  have : NeZero p := ⟨by omega⟩
  apply lucas_primality p (a : ZMod p)
  · rw [← mp_cast p a 45 _ (by omega), ha, Nat.cast_one]
  intro q hq hd he
  apply hb q (factor hq l hf (hl.symm ▸ hd))
  rw [← mp_cast p a 45 _ (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))] at he
  have h := congrArg ZMod.val he
  rwa [ZMod.val_natCast, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp'] at h

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem hit20000000000021 :
    ∃ b : ℕ, 1 ≤ b ∧ 2 * b ^ 2 < 20000000000021 ∧ Nat.Prime (20000000000021 - 2 * b ^ 2) := by
  refine ⟨396, by decide, by decide, ?_⟩
  change Nat.Prime 19999999686389
  apply cert _ 2 [2, 2, 23, 23, 59, 59, 71, 167, 229] <;> decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem hit20000000000041 :
    ∃ b : ℕ, 1 ≤ b ∧ 2 * b ^ 2 < 20000000000041 ∧ Nat.Prime (20000000000041 - 2 * b ^ 2) := by
  refine ⟨1794, by decide, by decide, ?_⟩
  change Nat.Prime 19999993563169
  apply cert _ 17 [2, 2, 2, 2, 2, 3, 43, 1093, 1493, 2969] <;> decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem hit20000000000089 :
    ∃ b : ℕ, 1 ≤ b ∧ 2 * b ^ 2 < 20000000000089 ∧ Nat.Prime (20000000000089 - 2 * b ^ 2) := by
  refine ⟨762, by decide, by decide, ?_⟩
  change Nat.Prime 19999998838801
  apply cert _ 19 [2, 2, 2, 2, 3, 3, 5, 5, 1523, 1789, 2039] <;> decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem hit20000000000117 :
    ∃ b : ℕ, 1 ≤ b ∧ 2 * b ^ 2 < 20000000000117 ∧ Nat.Prime (20000000000117 - 2 * b ^ 2) := by
  refine ⟨6048, by decide, by decide, ?_⟩
  change Nat.Prime 19999926843509
  apply cert _ 2 [2, 2, 43, 73, 193, 2741, 3011] <;> decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem hit20000000000129 :
    ∃ b : ℕ, 1 ≤ b ∧ 2 * b ^ 2 < 20000000000129 ∧ Nat.Prime (20000000000129 - 2 * b ^ 2) := by
  refine ⟨1272, by decide, by decide, ?_⟩
  change Nat.Prime 19999996764161
  apply cert _ 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 7, 19, 1493, 2459] <;> decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem hit20000000000213 :
    ∃ b : ℕ, 1 ≤ b ∧ 2 * b ^ 2 < 20000000000213 ∧ Nat.Prime (20000000000213 - 2 * b ^ 2) := by
  refine ⟨201, by decide, by decide, ?_⟩
  change Nat.Prime 19999999919411
  apply cert _ 10 [2, 5, 7, 71, 131, 263, 271, 431] <;> decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem hit20000000000257 :
    ∃ b : ℕ, 1 ≤ b ∧ 2 * b ^ 2 < 20000000000257 ∧ Nat.Prime (20000000000257 - 2 * b ^ 2) := by
  refine ⟨3943, by decide, by decide, ?_⟩
  change Nat.Prime 19999968905759
  apply cert _ 13 [2, 47, 71, 1229, 1523, 1601] <;> decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem hit20000000000317 :
    ∃ b : ℕ, 1 ≤ b ∧ 2 * b ^ 2 < 20000000000317 ∧ Nat.Prime (20000000000317 - 2 * b ^ 2) := by
  refine ⟨83, by decide, by decide, ?_⟩
  change Nat.Prime 19999999986539
  apply cert _ 2 [2, 11, 13, 23, 733, 1459, 2843] <;> decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem hit20000000000353 :
    ∃ b : ℕ, 1 ≤ b ∧ 2 * b ^ 2 < 20000000000353 ∧ Nat.Prime (20000000000353 - 2 * b ^ 2) := by
  refine ⟨899, by decide, by decide, ?_⟩
  change Nat.Prime 19999998383951
  apply cert _ 11 [2, 5, 5, 13, 97, 293, 409, 2647] <;> decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem hit20000000000377 :
    ∃ b : ℕ, 1 ≤ b ∧ 2 * b ^ 2 < 20000000000377 ∧ Nat.Prime (20000000000377 - 2 * b ^ 2) := by
  refine ⟨322, by decide, by decide, ?_⟩
  change Nat.Prime 19999999793009
  apply cert _ 3 [2, 2, 2, 2, 43, 2143, 3539, 3833] <;> decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem hit20000000000521 :
    ∃ b : ℕ, 1 ≤ b ∧ 2 * b ^ 2 < 20000000000521 ∧ Nat.Prime (20000000000521 - 2 * b ^ 2) := by
  refine ⟨810, by decide, by decide, ?_⟩
  change Nat.Prime 19999998688321
  apply cert _ 13 [2, 2, 2, 2, 2, 2, 3, 3, 3, 5, 7, 239, 1049, 1319] <;> decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem hit20000000000537 :
    ∃ b : ℕ, 1 ≤ b ∧ 2 * b ^ 2 < 20000000000537 ∧ Nat.Prime (20000000000537 - 2 * b ^ 2) := by
  refine ⟨8433, by decide, by decide, ?_⟩
  change Nat.Prime 19999857769559
  apply cert _ 13 [2, 47, 59, 101, 107, 113, 2953] <;> decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem hit20000000000593 :
    ∃ b : ℕ, 1 ≤ b ∧ 2 * b ^ 2 < 20000000000593 ∧ Nat.Prime (20000000000593 - 2 * b ^ 2) := by
  refine ⟨544, by decide, by decide, ?_⟩
  change Nat.Prime 19999999408721
  apply cert _ 3 [2, 2, 2, 2, 5, 37, 73, 89, 281, 3701] <;> decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem hit20000000000597 :
    ∃ b : ℕ, 1 ≤ b ∧ 2 * b ^ 2 < 20000000000597 ∧ Nat.Prime (20000000000597 - 2 * b ^ 2) := by
  refine ⟨7725, by decide, by decide, ?_⟩
  change Nat.Prime 19999880649347
  apply cert _ 5 [2, 13, 19, 29, 47, 83, 113, 3167] <;> decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem hit20000000000621 :
    ∃ b : ℕ, 1 ≤ b ∧ 2 * b ^ 2 < 20000000000621 ∧ Nat.Prime (20000000000621 - 2 * b ^ 2) := by
  refine ⟨2121, by decide, by decide, ?_⟩
  change Nat.Prime 19999991003339
  apply cert _ 6 [2, 41, 113, 1021, 1237, 1709] <;> decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem hit20000000000909 :
    ∃ b : ℕ, 1 ≤ b ∧ 2 * b ^ 2 < 20000000000909 ∧ Nat.Prime (20000000000909 - 2 * b ^ 2) := by
  refine ⟨1128, by decide, by decide, ?_⟩
  change Nat.Prime 19999997456141
  apply cert _ 3 [2, 2, 5, 13, 19, 743, 2131, 2557] <;> decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem hit20000000000921 :
    ∃ b : ℕ, 1 ≤ b ∧ 2 * b ^ 2 < 20000000000921 ∧ Nat.Prime (20000000000921 - 2 * b ^ 2) := by
  refine ⟨1989, by decide, by decide, ?_⟩
  change Nat.Prime 19999992088679
  apply cert _ 7 [2, 7, 19, 71, 173, 1597, 3833] <;> decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem hit20000000000977 :
    ∃ b : ℕ, 1 ≤ b ∧ 2 * b ^ 2 < 20000000000977 ∧ Nat.Prime (20000000000977 - 2 * b ^ 2) := by
  refine ⟨445, by decide, by decide, ?_⟩
  change Nat.Prime 19999999604927
  apply cert _ 5 [2, 11, 19, 43, 397, 1297, 2161] <;> decide +kernel

-- 各候補の真の約数を並べる。0は分解を直接示す候補を表す。
private def divisors : List ℕ :=
  [3, 5, 41, 3, 37, 0, 3, 7, 337, 3, 0, 5, 3, 43, 7,
    3, 5, 19, 3, 79, 101, 3, 0, 29, 3, 11, 5, 3, 7, 0,
    3, 5, 0, 3, 31, 7, 3, 13, 1091, 3, 683, 5, 3, 41, 23,
    3, 5, 11, 3, 7, 13, 3, 29, 0, 3, 19, 5, 3, 11, 131,
    3, 5, 211, 3, 0, 31, 3, 23, 1531, 3, 7, 5, 3, 1033, 19,
    3, 5, 7, 3, 0, 11, 3, 1699, 3271, 3, 353, 5, 3, 0, 13,
    3, 5, 17, 3, 0, 11863, 3, 2161, 7, 3, 16879, 5, 3, 571, 191,
    3, 5, 241, 3, 17, 29, 3, 7, 11, 3, 13, 5, 3, 4177, 7,
    3, 5, 269, 3, 11, 41, 3, 31, 13, 3, 0, 5, 3, 7, 0,
    3, 5, 41647, 3, 29, 7, 3, 43, 17, 3, 53, 5, 3, 0, 0,
    3, 5, 37, 3, 7, 0, 3, 11, 31, 3, 17, 5, 3, 251, 187471,
    3, 5, 13, 3, 19, 59, 3, 1344799, 59233, 3, 7, 5, 3, 181, 11,
    3, 5, 7, 3, 113, 43, 3, 307, 19, 3, 11, 5, 3, 13, 17,
    3, 5, 29, 3, 1867, 461, 3, 127, 7, 3, 23, 5, 3, 67, 89,
    3, 5, 11, 3, 787, 859, 3, 7, 23417, 3, 31, 5, 3, 11, 7,
    3, 5, 0, 3, 59, 0, 3, 13, 2957, 3, 4253, 5, 3, 7, 223,
    3, 5, 73, 3, 0, 7, 3, 71, 41, 3]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem sieve : ∀ j ∈ List.range 250,
    let q := 20000000000001 + 4 * j
    let d := divisors[j]?.getD 0
    q ∈ ([20000000000021, 20000000000041, 20000000000089, 20000000000117, 20000000000129,
    20000000000213, 20000000000257, 20000000000317, 20000000000353, 20000000000377,
    20000000000521, 20000000000537, 20000000000593, 20000000000597, 20000000000621,
    20000000000909, 20000000000921, 20000000000977] : List ℕ) ∨ (1 < d ∧ d < q ∧ d ∣ q) := by
  decide +kernel

end SternWindowOne

open SternWindowOne in
theorem OMA.solution : OMA.R_SternPrime_isSternPrime_iff_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro q lo hi hp hr
  obtain ⟨j, hj, rfl⟩ : ∃ j : ℕ, j < 250 ∧ q = 20000000000001 + 4 * j :=
    ⟨(q - 20000000000001) / 4, by omega, by omega⟩
  rcases sieve j (List.mem_range.mpr hj) with h | ⟨hd, hlt, hdiv⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e
    · rw [e]; exact hit20000000000021
    · rw [e]; exact hit20000000000041
    · rw [e]; exact hit20000000000089
    · rw [e]; exact hit20000000000117
    · rw [e]; exact hit20000000000129
    · rw [e]; exact hit20000000000213
    · rw [e]; exact hit20000000000257
    · rw [e]; exact hit20000000000317
    · rw [e]; exact hit20000000000353
    · rw [e]; exact hit20000000000377
    · rw [e]; exact hit20000000000521
    · rw [e]; exact hit20000000000537
    · rw [e]; exact hit20000000000593
    · rw [e]; exact hit20000000000597
    · rw [e]; exact hit20000000000621
    · rw [e]; exact hit20000000000909
    · rw [e]; exact hit20000000000921
    · rw [e]; exact hit20000000000977
  · rcases (Nat.dvd_prime hp).mp hdiv with e | e <;> omega
