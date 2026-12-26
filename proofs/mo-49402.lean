import OMAStatements.S_mo_49402
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_49402

theorem mul_mem {n : ℕ} {S : Type} [CommRing S] (I J : Ideal S) (A B : MatN n S)
    (hA : hasEntriesIn I A) (hB : hasEntriesIn J B) : hasEntriesIn (I * J) (A * B) := by
  intro i j
  rw [Matrix.mul_apply]
  exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_mul (hA i k) (hB k j)

theorem mul_zero' {n : ℕ} {S : Type} [CommRing S] (I : Ideal S) (h : I * I = ⊥) (A B : MatN n S)
    (hA : hasEntriesIn I A) (hB : hasEntriesIn I B) : A * B = 0 := by
  ext i j
  have := mul_mem I I A B hA hB i j
  rw [h] at this
  simpa using this

end OMA_Helpers

open OMA.S_mo_49402 in
theorem OMA.solution : type_of% @OMA.S_mo_49402.main := by
  intro n S _ I J
  have key : ∀ A B : MatN n S, (1 + A) * (1 + B) - (1 + B) * (1 + A) = A * B - B * A := by
    intro A B
    noncomm_ring
  refine ⟨OMA_Helpers.mul_mem I J, ?_, ?_⟩
  · intro A B hA hB
    refine ⟨key A B, ?_⟩
    rw [key A B]
    intro i j
    rw [Matrix.sub_apply]
    refine Ideal.sub_mem _ (OMA_Helpers.mul_mem I J A B hA hB i j) ?_
    rw [mul_comm I J]
    exact OMA_Helpers.mul_mem J I B A hB hA i j
  · intro h
    have e : ∀ A B : MatN n S, hasEntriesIn I A → hasEntriesIn I B →
        (1 + A) * (1 + B) = 1 + (A + B) := by
      intro A B hA hB
      have h0 := OMA_Helpers.mul_zero' I h A B hA hB
      rw [add_mul, mul_add, mul_add, h0]
      simp only [one_mul, mul_one, add_zero]
      abel
    refine ⟨?_, ?_, ?_⟩
    · intro A B hA hB
      exact ⟨e A B hA hB, by rw [e A B hA hB, e B A hB hA, add_comm A B]⟩
    · intro A hA
      have h0 := OMA_Helpers.mul_zero' I h A A hA hA
      constructor
      · rw [add_mul, mul_sub, mul_sub, h0]
        simp
      · rw [sub_mul, mul_add, mul_add, h0]
        simp
    · intro g A
      rw [mul_add, add_mul, mul_one, Units.mul_inv]
