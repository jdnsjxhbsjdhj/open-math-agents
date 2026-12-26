import OMAStatements.S_mo_245052
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_245052

def C (p : ℕ) : Subring (ℕ → ℤ) where
  carrier := {φ | Compat p φ}
  mul_mem' := by
    intro a b ha hb j
    have h : (a * b) (j + 1) - (a * b) j
        = a (j + 1) * (b (j + 1) - b j) + (a (j + 1) - a j) * b j := by
      simp only [Pi.mul_apply]; ring
    rw [h]
    exact dvd_add (Dvd.dvd.mul_left (hb j) _) (Dvd.dvd.mul_right (ha j) _)
  one_mem' := by intro j; simp
  add_mem' := by
    intro a b ha hb j
    have h : (a + b) (j + 1) - (a + b) j = (a (j + 1) - a j) + (b (j + 1) - b j) := by
      simp only [Pi.add_apply]; ring
    rw [h]
    exact dvd_add (ha j) (hb j)
  zero_mem' := by intro j; simp
  neg_mem' := by
    intro a ha j
    have h : (-a) (j + 1) - (-a) j = -(a (j + 1) - a j) := by
      simp only [Pi.neg_apply]; ring
    rw [h]
    exact (dvd_neg).2 (ha j)

def S : Subring (ℕ → ℤ) where
  carrier := {φ | Stable φ}
  mul_mem' := by
    rintro a b ⟨N, hN⟩ ⟨M, hM⟩
    refine ⟨max N M, fun j hj => ?_⟩
    simp only [Pi.mul_apply]
    rw [hN j (by omega), hM j (by omega), hN (max N M) (by omega), hM (max N M) (by omega)]
  one_mem' := ⟨0, fun j _ => rfl⟩
  add_mem' := by
    rintro a b ⟨N, hN⟩ ⟨M, hM⟩
    refine ⟨max N M, fun j hj => ?_⟩
    simp only [Pi.add_apply]
    rw [hN j (by omega), hM j (by omega), hN (max N M) (by omega), hM (max N M) (by omega)]
  zero_mem' := ⟨0, fun j _ => rfl⟩
  neg_mem' := by
    rintro a ⟨N, hN⟩
    refine ⟨N, fun j hj => ?_⟩
    simp only [Pi.neg_apply]
    rw [hN j hj]

end OMA_Helpers

open OMA.S_mo_245052 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_245052.main := by
  intro p hp
  have hp0 : ∀ k : ℕ, (0 : ℤ) < (p : ℤ) ^ k := fun k => by positivity
  refine ⟨C p, C p ⊓ S, fun φ => Iff.rfl, fun φ => Iff.rfl, ?_, ?_, ?_⟩
  · intro φ hφ
    choose c hc using (show Compat p φ from hφ)
    refine ⟨fun k => Nat.casesOn k (φ 0) c, ?_, ?_⟩
    · intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Finset.sum_range_succ, ← ih]
        have := hc j
        dsimp only
        linarith
    · intro b hb
      funext k
      cases k with
      | zero => simpa using (hb 0).symm
      | succ k =>
        have h1 := hb (k + 1)
        rw [Finset.sum_range_succ, ← hb k] at h1
        have h2 := hc k
        apply mul_right_cancel₀ (hp0 (k + 1)).ne'
        dsimp only
        linarith
  · intro φ hφ N
    refine ⟨fun j => φ (min j N), ⟨?_, N, ?_⟩, ?_⟩
    · intro j
      dsimp only
      by_cases h : j + 1 ≤ N
      · rw [min_eq_left h, min_eq_left (by omega : j ≤ N)]
        exact hφ j
      · rw [min_eq_right (by omega : N ≤ j + 1), min_eq_right (by omega : N ≤ j)]
        simp
    · intro j hj
      simp [hj]
    · intro j hj
      simp [hj]
  · refine lt_of_le_of_ne inf_le_left fun h => ?_
    have hm : (fun j => ∑ k ∈ Finset.range (j + 1), (p : ℤ) ^ k) ∈ C p := by
      intro j
      dsimp only
      rw [Finset.sum_range_succ _ (j + 1)]
      simp
    rw [← h] at hm
    obtain ⟨N, hN⟩ := hm.2
    have h1 := hN (N + 1) (by omega)
    dsimp only at h1
    rw [Finset.sum_range_succ _ (N + 1)] at h1
    have := hp0 (N + 1)
    linarith
