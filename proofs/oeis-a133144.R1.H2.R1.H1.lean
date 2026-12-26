import OMAReductions.R_oeis_a133144_R1_H2_R1
import Mathlib

-- Step oeis-a133144.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a133144.R1.H2.R1
-- Credit: @mattdax
-- H1 := ∀ n : ℕ, 100 ≤ n → n ≤ 400 → ¬ 10 ∣ n → (∀ p : ℕ, p.Prime → p ∣ n → p ≤ 7) →     powerback n ≠ n → n ≠ 175 → ∃ k : ℕ, powerback^[k + 1] n < n

namespace PowerbackDescent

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

open OMA.S_oeis_a133144

-- Store the number of iterations minus one. The exceptional entry at
-- 175 is unused, since 175 and 78125 form a two-cycle.
private def stepsBlock (i : ℕ) : ℕ :=
  cond (Nat.blt i 128)
    (0x2411538100432342430021321430003343316000134511200041122300006131000000000000000000000000000000000000)
    (cond (Nat.blt i 256)
      (0x31600082132200003214600000000000000000000000000000000000341143610037431111004513332000532412200012321130001222110000212110000000)
      (0x22112312063125448201238351450053323230005219))

private def steps (i : ℕ) : ℕ :=
  (stepsBlock i >>> (4 * (i % 128))) % 16

private def test (i : ℕ) : Bool :=
  let n := 100+i
  decide (301 ≤ i ∨ n = 175) || decide (powerback^[steps i + 1] n < n)

private theorem verify_4_0 : checkTree test 4 0 = true :=
  by decide +kernel
private theorem verify_4_16 : checkTree test 4 16 = true :=
  by decide +kernel
private theorem verify_4_32 : checkTree test 4 32 = true :=
  by decide +kernel
private theorem verify_4_48 : checkTree test 4 48 = true :=
  by decide +kernel
private theorem verify_4_64 : checkTree test 4 64 = true :=
  by decide +kernel
private theorem verify_4_80 : checkTree test 4 80 = true :=
  by decide +kernel
private theorem verify_4_96 : checkTree test 4 96 = true :=
  by decide +kernel
private theorem verify_4_112 : checkTree test 4 112 = true :=
  by decide +kernel
private theorem verify_4_128 : checkTree test 4 128 = true :=
  by decide +kernel
private theorem verify_4_144 : checkTree test 4 144 = true :=
  by decide +kernel
private theorem verify_4_160 : checkTree test 4 160 = true :=
  by decide +kernel
private theorem verify_4_176 : checkTree test 4 176 = true :=
  by decide +kernel
private theorem verify_4_192 : checkTree test 4 192 = true :=
  by decide +kernel
private theorem verify_4_208 : checkTree test 4 208 = true :=
  by decide +kernel
private theorem verify_4_224 : checkTree test 4 224 = true :=
  by decide +kernel
private theorem verify_4_240 : checkTree test 4 240 = true :=
  by decide +kernel
private theorem verify_4_256 : checkTree test 4 256 = true :=
  by decide +kernel
private theorem verify_4_272 : checkTree test 4 272 = true :=
  by decide +kernel
private theorem verify_4_288 : checkTree test 4 288 = true :=
  by decide +kernel
private theorem verify_4_304 : checkTree test 4 304 = true :=
  by decide +kernel
private theorem verify_4_320 : checkTree test 4 320 = true :=
  by decide +kernel
private theorem verify_4_336 : checkTree test 4 336 = true :=
  by decide +kernel
private theorem verify_4_352 : checkTree test 4 352 = true :=
  by decide +kernel
private theorem verify_4_368 : checkTree test 4 368 = true :=
  by decide +kernel
private theorem verify_4_384 : checkTree test 4 384 = true :=
  by decide +kernel
private theorem verify_4_400 : checkTree test 4 400 = true :=
  by decide +kernel
private theorem verify_4_416 : checkTree test 4 416 = true :=
  by decide +kernel
private theorem verify_4_432 : checkTree test 4 432 = true :=
  by decide +kernel
private theorem verify_4_448 : checkTree test 4 448 = true :=
  by decide +kernel
private theorem verify_4_464 : checkTree test 4 464 = true :=
  by decide +kernel
private theorem verify_4_480 : checkTree test 4 480 = true :=
  by decide +kernel
private theorem verify_4_496 : checkTree test 4 496 = true :=
  by decide +kernel
private theorem verify_5_0 : checkTree test 5 0 = true :=
  checkTree_merge test 4 0 verify_4_0 verify_4_16
private theorem verify_5_32 : checkTree test 5 32 = true :=
  checkTree_merge test 4 32 verify_4_32 verify_4_48
private theorem verify_5_64 : checkTree test 5 64 = true :=
  checkTree_merge test 4 64 verify_4_64 verify_4_80
private theorem verify_5_96 : checkTree test 5 96 = true :=
  checkTree_merge test 4 96 verify_4_96 verify_4_112
private theorem verify_5_128 : checkTree test 5 128 = true :=
  checkTree_merge test 4 128 verify_4_128 verify_4_144
private theorem verify_5_160 : checkTree test 5 160 = true :=
  checkTree_merge test 4 160 verify_4_160 verify_4_176
private theorem verify_5_192 : checkTree test 5 192 = true :=
  checkTree_merge test 4 192 verify_4_192 verify_4_208
private theorem verify_5_224 : checkTree test 5 224 = true :=
  checkTree_merge test 4 224 verify_4_224 verify_4_240
private theorem verify_5_256 : checkTree test 5 256 = true :=
  checkTree_merge test 4 256 verify_4_256 verify_4_272
private theorem verify_5_288 : checkTree test 5 288 = true :=
  checkTree_merge test 4 288 verify_4_288 verify_4_304
private theorem verify_5_320 : checkTree test 5 320 = true :=
  checkTree_merge test 4 320 verify_4_320 verify_4_336
private theorem verify_5_352 : checkTree test 5 352 = true :=
  checkTree_merge test 4 352 verify_4_352 verify_4_368
private theorem verify_5_384 : checkTree test 5 384 = true :=
  checkTree_merge test 4 384 verify_4_384 verify_4_400
private theorem verify_5_416 : checkTree test 5 416 = true :=
  checkTree_merge test 4 416 verify_4_416 verify_4_432
private theorem verify_5_448 : checkTree test 5 448 = true :=
  checkTree_merge test 4 448 verify_4_448 verify_4_464
private theorem verify_5_480 : checkTree test 5 480 = true :=
  checkTree_merge test 4 480 verify_4_480 verify_4_496
private theorem verify_6_0 : checkTree test 6 0 = true :=
  checkTree_merge test 5 0 verify_5_0 verify_5_32
private theorem verify_6_64 : checkTree test 6 64 = true :=
  checkTree_merge test 5 64 verify_5_64 verify_5_96
private theorem verify_6_128 : checkTree test 6 128 = true :=
  checkTree_merge test 5 128 verify_5_128 verify_5_160
private theorem verify_6_192 : checkTree test 6 192 = true :=
  checkTree_merge test 5 192 verify_5_192 verify_5_224
private theorem verify_6_256 : checkTree test 6 256 = true :=
  checkTree_merge test 5 256 verify_5_256 verify_5_288
private theorem verify_6_320 : checkTree test 6 320 = true :=
  checkTree_merge test 5 320 verify_5_320 verify_5_352
private theorem verify_6_384 : checkTree test 6 384 = true :=
  checkTree_merge test 5 384 verify_5_384 verify_5_416
private theorem verify_6_448 : checkTree test 6 448 = true :=
  checkTree_merge test 5 448 verify_5_448 verify_5_480
private theorem verify_7_0 : checkTree test 7 0 = true :=
  checkTree_merge test 6 0 verify_6_0 verify_6_64
private theorem verify_7_128 : checkTree test 7 128 = true :=
  checkTree_merge test 6 128 verify_6_128 verify_6_192
private theorem verify_7_256 : checkTree test 7 256 = true :=
  checkTree_merge test 6 256 verify_6_256 verify_6_320
private theorem verify_7_384 : checkTree test 7 384 = true :=
  checkTree_merge test 6 384 verify_6_384 verify_6_448
private theorem verify_8_0 : checkTree test 8 0 = true :=
  checkTree_merge test 7 0 verify_7_0 verify_7_128
private theorem verify_8_256 : checkTree test 8 256 = true :=
  checkTree_merge test 7 256 verify_7_256 verify_7_384
private theorem verify_9_0 : checkTree test 9 0 = true :=
  checkTree_merge test 8 0 verify_8_0 verify_8_256

private theorem interval (n : ℕ) (hl : 100 ≤ n) (hu : n ≤ 400) (he : n ≠ 175) :
    ∃ k : ℕ, powerback^[k+1] n < n := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hl
  have h := checkTree_sound test 9 0 verify_9_0 i (Nat.zero_le _) (by omega)
  simp only [test, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with hx | hv
  · omega
  · exact ⟨steps i, hv⟩

end PowerbackDescent

theorem OMA.solution : OMA.R_oeis_a133144_R1_H2_R1.H1 := by
  intro n hl hu _ _ _ he
  exact PowerbackDescent.interval n hl hu he

