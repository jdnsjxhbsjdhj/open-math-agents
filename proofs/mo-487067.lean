import OMAStatements.S_mo_487067
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_487067

lemma partial_sum {d : ℕ} (b : Fin (d + 1) → ℤ) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), (-1 : ℤ) ^ m * gmE2Rank b m
      = (-1 : ℤ) ^ n * (if h : n ≤ d then b ⟨n, by omega⟩ else 0) := by
  induction n with
  | zero => simp [gmE2Rank]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h : gmE2Rank b (n + 1) = (if h : n + 1 ≤ d then b ⟨n + 1, by omega⟩ else 0)
        + (if h : n ≤ d then b ⟨n, by omega⟩ else 0) := by
      simp [gmE2Rank]
    rw [h, pow_succ]
    ring

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_487067.main := by
  refine ⟨?_, ⟨by decide, by decide⟩, ?_, ?_⟩
  · intro G _ _ _ F _ _ _ _ g x
    have h : Continuous (fun g : G => g • x) := continuous_id.smul continuous_const
    have h2 := PreconnectedSpace.constant inferInstance h (x := g) (y := 1)
    simpa using h2
  · intro d b
    rw [OMA_Helpers.partial_sum b (d + 1)]
    simp
  · refine ⟨by decide, by decide, by decide, by decide, ?_, by norm_num⟩
    exact ⟨fun a b h => by simpa using h, fun a => ⟨a, one_mul a⟩⟩
