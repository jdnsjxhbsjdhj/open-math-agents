import OMAReductions.R_oeis_a364332_R1_H2_R1
import Mathlib

-- Step oeis-a364332.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a364332.R1.H2.R1
-- Credit: @mattdax
-- H1 := ∀ p : ℕ, p.Prime → 2 < p → p ≤ 300 → steps (gpf (p-1)) < f (gpf (p-1)) → ∃ r < p, Nat.Prime r ∧ f (gpf (p-1)) < f r

namespace GreedyPrimeChains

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

open OMA.S_oeis_a364332

-- For odd p = 2*i+3 the strict inequality is impossible on this range.
private def test (i : ℕ) : Bool :=
  decide (149 ≤ i) || decide (f (gpf (2*i+2)) ≤ steps (gpf (2*i+2)))

private theorem checked_4_0 : checkTree test 4 0 = true :=
  by decide +kernel
private theorem checked_4_16 : checkTree test 4 16 = true :=
  by decide +kernel
private theorem checked_4_32 : checkTree test 4 32 = true :=
  by decide +kernel
private theorem checked_4_48 : checkTree test 4 48 = true :=
  by decide +kernel
private theorem checked_4_64 : checkTree test 4 64 = true :=
  by decide +kernel
private theorem checked_4_80 : checkTree test 4 80 = true :=
  by decide +kernel
private theorem checked_4_96 : checkTree test 4 96 = true :=
  by decide +kernel
private theorem checked_4_112 : checkTree test 4 112 = true :=
  by decide +kernel
private theorem checked_4_128 : checkTree test 4 128 = true :=
  by decide +kernel
private theorem checked_4_144 : checkTree test 4 144 = true :=
  by decide +kernel
private theorem checked_4_160 : checkTree test 4 160 = true :=
  by decide +kernel
private theorem checked_4_176 : checkTree test 4 176 = true :=
  by decide +kernel
private theorem checked_4_192 : checkTree test 4 192 = true :=
  by decide +kernel
private theorem checked_4_208 : checkTree test 4 208 = true :=
  by decide +kernel
private theorem checked_4_224 : checkTree test 4 224 = true :=
  by decide +kernel
private theorem checked_4_240 : checkTree test 4 240 = true :=
  by decide +kernel
private theorem checked_5_0 : checkTree test 5 0 = true :=
  checkTree_merge test 4 0 checked_4_0 checked_4_16
private theorem checked_5_32 : checkTree test 5 32 = true :=
  checkTree_merge test 4 32 checked_4_32 checked_4_48
private theorem checked_5_64 : checkTree test 5 64 = true :=
  checkTree_merge test 4 64 checked_4_64 checked_4_80
private theorem checked_5_96 : checkTree test 5 96 = true :=
  checkTree_merge test 4 96 checked_4_96 checked_4_112
private theorem checked_5_128 : checkTree test 5 128 = true :=
  checkTree_merge test 4 128 checked_4_128 checked_4_144
private theorem checked_5_160 : checkTree test 5 160 = true :=
  checkTree_merge test 4 160 checked_4_160 checked_4_176
private theorem checked_5_192 : checkTree test 5 192 = true :=
  checkTree_merge test 4 192 checked_4_192 checked_4_208
private theorem checked_5_224 : checkTree test 5 224 = true :=
  checkTree_merge test 4 224 checked_4_224 checked_4_240
private theorem checked_6_0 : checkTree test 6 0 = true :=
  checkTree_merge test 5 0 checked_5_0 checked_5_32
private theorem checked_6_64 : checkTree test 6 64 = true :=
  checkTree_merge test 5 64 checked_5_64 checked_5_96
private theorem checked_6_128 : checkTree test 6 128 = true :=
  checkTree_merge test 5 128 checked_5_128 checked_5_160
private theorem checked_6_192 : checkTree test 6 192 = true :=
  checkTree_merge test 5 192 checked_5_192 checked_5_224
private theorem checked_7_0 : checkTree test 7 0 = true :=
  checkTree_merge test 6 0 checked_6_0 checked_6_64
private theorem checked_7_128 : checkTree test 7 128 = true :=
  checkTree_merge test 6 128 checked_6_128 checked_6_192
private theorem checked_8_0 : checkTree test 8 0 = true :=
  checkTree_merge test 7 0 checked_7_0 checked_7_128

private theorem bound (i : ℕ) (hi : i < 149) :
    f (gpf (2*i+2)) ≤ steps (gpf (2*i+2)) := by
  have ht := checkTree_sound test 8 0 checked_8_0 i (Nat.zero_le _) (by omega)
  simp only [test, Bool.or_eq_true, decide_eq_true_eq] at ht
  exact ht.resolve_left (by omega)

end GreedyPrimeChains

theorem OMA.solution : OMA.R_oeis_a364332_R1_H2_R1.H1 := by
  intro p hp hl hu h
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
  have hb := GreedyPrimeChains.bound (k - 1) (by omega)
  rw [show 2 * (k - 1) + 2 = p - 1 by omega] at hb
  exact (not_lt_of_ge hb h).elim
