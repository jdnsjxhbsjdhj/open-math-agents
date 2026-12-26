import OMAReductions.R_oeis_a005843_R2_H2_R1
import Mathlib

-- Step oeis-a005843.R2.H2.R1.H1: hypothesis H1 of reduction oeis-a005843.R2.H2.R1
-- Credit: @mattdax
-- H1 := ∀ n : ℕ, 51 < n → n ≤ 351 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n

namespace EvenPairs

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

-- Credit: @kent234535
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/218150 (via LTS Wiki)
-- Bounded trial division, with a soundness proof via the least prime factor.
private def isPrimeTinyAux (n d rem : ℕ) : Bool :=
  match rem with
  | 0 => true
  | rem' + 1 =>
    if d * d > n then true
    else !(n % d == 0) && isPrimeTinyAux n (d + 1) rem'

private lemma isPrimeTinyAux_sound (n : ℕ) :
    ∀ d rem, isPrimeTinyAux n d rem = true → ∀ k, d ≤ k → k < d + rem → k * k ≤ n → ¬ (k ∣ n)
  | _, 0, _, _, h1, h2, _, _ => by omega
  | d, rem + 1, h, k, hk1, hk2, hksq, hdvd => by
    dsimp [isPrimeTinyAux] at h
    by_cases hgt : d * d > n
    · have : d * d ≤ k * k := Nat.mul_le_mul hk1 hk1; omega
    · rw [if_neg hgt, Bool.and_eq_true] at h
      rcases h with ⟨hnd, hrest⟩
      rcases Nat.eq_or_lt_of_le hk1 with rfl | hlt
      · have hmod : n % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
        simp [hmod] at hnd
      · exact isPrimeTinyAux_sound n (d + 1) rem hrest k hlt (by omega) hksq hdvd

private def isPrimeTiny (n : ℕ) : Bool :=
  decide (2 ≤ n) && isPrimeTinyAux n 2 50

private lemma isPrimeTiny_sound {n : ℕ} (hn : n ≤ 2503) (h : isPrimeTiny n = true) : n.Prime := by
  dsimp [isPrimeTiny] at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  have hn2 : 2 ≤ n := h.1
  by_contra hnp
  have hm_pr := Nat.minFac_prime (n := n) (by omega)
  have hm_sq : n.minFac * n.minFac ≤ n := by
    simpa [sq] using Nat.minFac_sq_le_self (n := n) (by omega) hnp
  have hm_dvd := Nat.minFac_dvd n
  have hm2 : 2 ≤ n.minFac := hm_pr.two_le
  have hm_lt : n.minFac < 2 + 50 := by nlinarith
  exact isPrimeTinyAux_sound n 2 50 h.2 n.minFac hm2 hm_lt hm_sq hm_dvd

-- One 6-bit candidate p per input, beginning with n = 52.
private def firstPrimeBlock (i : ℕ) : ℕ :=
  cond (Nat.blt i 128)
    (0x1431430cb7471431c50d334b3471431430c50df34b4c71432cb1c50c31431c50c31c50c71431c50cb2c71430c71431430c50cd2d71c50cd2cb1c50c31430cb2c71430c71431c50c50c71431c50c32cb1c50c31c50c50d334b3471431430c50c3)
    (cond (Nat.blt i 256)
      (0x1c50c71430c71431c50cb4471431c50c31c50c71432ef1c50c71434d144d2cb1c50c334b4c71431c50c50cd1c50c50df1c50cd2cd1c50c50c31434c71431c50c50c71430cb2c71430cb4471433471431434c71431c50c50c71431c50d31c50c7)
      (0x2d11c50d31c50c714314334b2c71430c71431c50c50c32d71c50cd2cb1c50c3143))

private def firstPrime (i : ℕ) : ℕ :=
  (firstPrimeBlock i >>> (6 * (i % 128))) % 64

private def test (i : ℕ) : Bool :=
  let p := firstPrime i
  let q := 2 * (52 + i) - p
  decide (300 ≤ i) ||
    (isPrimeTiny p && isPrimeTiny q && decide (p + q = 2 * (52 + i)))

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
private theorem verify_5_256 : checkTree test 5 256 = true :=
  by decide +kernel
private theorem verify_5_288 : checkTree test 5 288 = true :=
  by decide +kernel
private theorem verify_5_320 : checkTree test 5 320 = true :=
  by decide +kernel
private theorem verify_5_352 : checkTree test 5 352 = true :=
  by decide +kernel
private theorem verify_5_384 : checkTree test 5 384 = true :=
  by decide +kernel
private theorem verify_5_416 : checkTree test 5 416 = true :=
  by decide +kernel
private theorem verify_5_448 : checkTree test 5 448 = true :=
  by decide +kernel
private theorem verify_5_480 : checkTree test 5 480 = true :=
  by decide +kernel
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

private theorem interval (n : ℕ) (hl : 51 < n) (hu : n ≤ 351) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show 52 ≤ n by omega)
  have h := checkTree_sound test 9 0 verify_9_0 i (Nat.zero_le _) (by omega)
  let p := firstPrime i
  let q := 2 * (52 + i) - p
  change (decide (300 ≤ i) ||
    (isPrimeTiny p && isPrimeTiny q && decide (p + q = 2 * (52 + i)))) = true at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with he | ⟨⟨hp, hq⟩, heq⟩
  · omega
  · exact ⟨p, q, isPrimeTiny_sound (by omega) hp, isPrimeTiny_sound (by omega) hq, heq⟩

end EvenPairs

theorem OMA.solution : OMA.R_oeis_a005843_R2_H2_R1.H1 := by
  exact EvenPairs.interval
