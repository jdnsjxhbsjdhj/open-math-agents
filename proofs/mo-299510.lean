import OMAStatements.S_mo_299510
import Mathlib

namespace OMA.P_mo_299510

open OMA.S_mo_299510

lemma handleT_even (t : ℚ) (k : ℕ) :
    (handleT t)^[2 * k] (1, 0) = (2 ^ (2 * k) * t ^ k, 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k).succ.succ by omega,
      Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    unfold handleT
    apply Prod.ext
    · simp only [Nat.mul_add, pow_add, pow_succ]; ring
    · ring

lemma handleT_odd (t : ℚ) (k : ℕ) :
    (handleT t)^[2 * k + 1] (1, 0) = (0, 2 ^ (2 * k + 1) * t ^ k) := by
  rw [Function.iterate_succ_apply', handleT_even]
  unfold handleT
  apply Prod.ext <;> ring

end OMA.P_mo_299510

open OMA.P_mo_299510 OMA.S_mo_299510 in
theorem OMA.solution : type_of% @OMA.S_mo_299510.main := by
  intro t x y z k
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ⟨rfl, rfl, rfl⟩, ⟨?_, ?_⟩, ?_,
    ⟨by rw [handleT_even]; rfl, by rw [handleT_odd]; rfl⟩, ?_, ?_⟩
  · apply Prod.ext <;> simp [mulT] <;> ring
  · apply Prod.ext <;> simp [mulT] <;> ring
  · apply Prod.ext <;> simp [mulT]
  · apply Prod.ext <;> simp [mulT]
  · intro h
    have h1 := h (0, 1)
    have h2 := h (1, 0)
    simp only [counit, mulT, mul_one, mul_zero, add_zero, zero_add] at h1 h2
    exact Prod.ext h1 h2
  · apply Prod.ext <;> (apply Prod.ext <;> simp [comulT, mulT, actL] <;> ring)
  · apply Prod.ext <;> (apply Prod.ext <;> simp [comulT, mulT, actR] <;> ring)
  · apply Prod.ext
    · dsimp only [handleT, mulT]; ring
    · dsimp only [handleT, mulT]; ring
  · refine ⟨rfl, by simp [handleT, counit], ?_⟩
    intro g hg
    rcases Nat.even_or_odd g with ⟨m, hm⟩ | ⟨m, hm⟩
    · rw [show g = 2 * m by omega, handleT_even]; rfl
    · have hm1 : 1 ≤ m := by omega
      rw [hm, handleT_odd]
      simp [counit, zero_pow (by omega : m ≠ 0)]
  · refine ⟨⟨rfl, by decide, by apply Prod.ext <;> simp [mulT]⟩,
      ⟨by apply Prod.ext <;> norm_num [mulT],
       by apply Prod.ext <;> norm_num [mulT],
       by apply Prod.ext <;> norm_num [mulT],
       by apply Prod.ext <;> norm_num⟩⟩
