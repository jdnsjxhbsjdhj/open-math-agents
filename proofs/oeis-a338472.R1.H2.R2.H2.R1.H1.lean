import OMAReductions.R_oeis_a338472_R1_H2_R2_H2_R1
import Mathlib

-- Step oeis-a338472.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction oeis-a338472.R1.H2.R2.H2.R1
-- Credit: @mattdax
-- H1 := ∀ n : ℕ, 2 ≤ n → n ≤ 302 → Odd n →     (∀ q : ℕ, q.Prime → q ∣ n → (q - 1) ∣ (n / q - 1) ∧ q ∣ (n / q - 1)) → n.Prime

namespace OddDivisors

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

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/360615
-- Extend the finite divisor test to include multiples of three.
-- For each relevant composite encode a prime divisor spoiling the congruence.
private def factorAtBlock (i : ℕ) : ℕ :=
  cond (Nat.blt i 128)
    (0x2b000000050029000b0011000d00170000002500000000000300000000000b00000013001f000d0000001d0011000000030000000b00050000000000170000000d0007000000000013000b0000001100070000000500000000000d00000007000b00000000000300050000000700000000000500000000000300000000000000)
    (cond (Nat.blt i 256)
      (0x1100170000005300130007000300000000004f002f0000000b000000000005000000110049001f002b00470000001300170029001d004300000000000d00000000000700110025003d00000000003b000700000013000d0000000b0000001700350000001f0011000000000007001d000d002f0000000000050013000000)
      (0x2b0017000b003b0000006100110029001300000000001f0000000b000d00000000005900350000001d002500))

private def factorAt (i : ℕ) : ℕ :=
  (factorAtBlock i >>> (8 * (i % 128))) % 256

private def test (i : ℕ) : Bool :=
  let n := 2 + i
  let p := factorAt i
  decide (301 ≤ i ∨ n % 2 = 0) || isPrimeTiny n ||
    (isPrimeTiny p && decide (p ≤ n ∧ p ∣ n ∧ ¬ p ∣ (n / p - 1)))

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

private theorem interval (n : ℕ) (hl : 2 ≤ n) (hu : n ≤ 302) (ho : Odd n)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ (n / p - 1)) : n.Prime := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hl
  have ht := checkTree_sound test 9 0 verify_9_0 i (Nat.zero_le _) (by omega)
  simp only [test, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ht
  rcases ht with ((hex | hprime) | ⟨hp, hle, hd, hbad⟩)
  · obtain ⟨k, hk⟩ := ho
    omega
  · exact isPrimeTiny_sound (by omega) hprime
  · exact (hbad (h _ (isPrimeTiny_sound (by omega) hp) hd)).elim

end OddDivisors

theorem OMA.solution : OMA.R_oeis_a338472_R1_H2_R2_H2_R1.H1 := by
  intro n hl hu ho h
  exact OddDivisors.interval n hl hu ho (fun p hp hd => (h p hp hd).2)
