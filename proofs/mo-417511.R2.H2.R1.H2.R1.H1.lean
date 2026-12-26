import OMAReductions.R_mo_417511_R2_H2_R1_H2_R1
import Mathlib

-- Step mo-417511.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction mo-417511.R2.H2.R1.H2.R1
-- Credit: @mattdax
-- H1 := ∀ n : ℕ, 2 ≤ n → n ≤ 302 → Odd n → ¬ n.Prime → (¬ ∃ p : ℕ, p.Prime ∧ n = p ^ 2) →     n ≤ 2 * n.totient → ¬ 105 ∣ n →     ∃ m : ℕ, 1 ≤ m ∧ m < n ∧ n.totient ≤ m.totient

namespace TotientWitness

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

-- At least the multiples of p cannot contribute to the totient.
-- The induction accounts for all repeated copies of p in q.
private theorem bound (p : ℕ) (hp : p.Prime) (q : ℕ) : (p*q).totient ≤ (p-1)*q := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases hq : q = 0
    · simp [hq]
    by_cases hd : p ∣ q
    · obtain ⟨r, rfl⟩ := hd
      have hr : 0 < r := by
        by_contra! h
        rw [show r = 0 by omega, mul_zero] at hq
        contradiction
      have hlt : r < p*r := by
        have := hp.two_le
        nlinarith
      rw [Nat.totient_mul_of_prime_of_dvd hp (dvd_mul_right p r)]
      exact le_trans (Nat.mul_le_mul_left p (ih r hlt)) (le_of_eq (by ring))
    · rw [Nat.totient_mul_of_prime_of_not_dvd hp hd]
      exact Nat.mul_le_mul_left _ (Nat.totient_le _)

-- One prime divisor p and one smaller prime m are enough for each composite.
private def witnessBlock (i : ℕ) : ℕ :=
  cond (Nat.blt i 128)
    (cond (Nat.blt i 64)
      (0x1e940001e8c000000000000000001a8c0001a940000000000178c000179c0000000000158c00000000000000000128c00000000000f940000f8c000000000000000000b8c0000b940000000000098c00000000000000000068c00000000000000000038c000000000000000000000000)
      (0x3f8c00000000003894000388c00038ac000389c000388c00038940000000000368c00000000000000000338c00000000000000000308c00000000002c940002c8c0002c9c0000000000298c00029940000000000278c0000000000249c000248c00000000000000000218c0000000000))
    (cond (Nat.blt i 192)
      (0x5a8c0005aac0005a940005a8c00000000000000000568c00056940000000000538c00053b40000000000518c00000000004e9c0004e8c00000000004b940004b8c00000000000000000458c000459400045ac000458c00000000000000000418c000419c0000000000)
      (cond (Nat.blt i 256)
        (0x7d8c0007dac0000000000788c00078b40007894000788c00000000000000000748c00074940000000000728c000000000000000006f8c000000000069b4000698c000699c0006994000698c000000000063ac000638c0006394000639c000638c00000000000000000608c000)
        (0x929c00092b4000928c000929400000000008d8c0008dc40008d9c0008d8c000000000000000008a8c00000000008794000878c00000000000000000838c00083940000000000808c000809c000)))

private def witness (i : ℕ) : ℕ :=
  (witnessBlock i >>> (14 * (i % 64))) % 16384

private def valid (n p m : ℕ) : Bool :=
  isPrimeTiny p && isPrimeTiny m &&
    decide (p ≤ n ∧ m < n ∧ n = p * (n / p) ∧ (p - 1) * (n / p) < m)

private theorem valid_sound {n p m : ℕ} (hu : n ≤ 302) (h : valid n p m = true) :
    1 ≤ m ∧ m < n ∧ n.totient ≤ m.totient := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hp, hm⟩, hp', hm', he, hle⟩ := h
  have pm := isPrimeTiny_sound (by omega) hm
  have hbound := bound p (isPrimeTiny_sound (by omega) hp) (n / p)
  have hn : n.totient ≤ (p - 1) * (n / p) := (congrArg Nat.totient he).le.trans hbound
  rw [Nat.totient_prime pm]
  exact ⟨pm.pos, hm', by omega⟩

private def test (i : ℕ) : Bool :=
  let w := witness i
  decide (301 ≤ i ∨ (2+i) % 2 = 0) || isPrimeTiny (2+i) ||
    valid (2+i) (w % 32) (w >>> 5)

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

private theorem interval (n : ℕ) (hl : 2 ≤ n) (hu : n ≤ 302) (ho : Odd n) (hn : ¬ n.Prime) :
    ∃ m : ℕ, 1 ≤ m ∧ m < n ∧ n.totient ≤ m.totient := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hl
  have h := checkTree_sound test 9 0 verify_9_0 i (Nat.zero_le _) (by omega)
  simp only [test, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ((hex | hprime) | hv)
  · obtain ⟨k, hk⟩ := ho
    omega
  · exact (hn (isPrimeTiny_sound (by omega) hprime)).elim
  · exact ⟨_, valid_sound hu hv⟩

end TotientWitness

theorem OMA.solution : OMA.R_mo_417511_R2_H2_R1_H2_R1.H1 := by
  intro n hl hu ho hn _ _ _
  exact TotientWitness.interval n hl hu ho hn
