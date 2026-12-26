import OMAStatements.S_mo_332863
import Mathlib

namespace OMA.P_mo_332863

open OMA.S_mo_332863

lemma w2Ghost_add2 (x y : ZMod 4 × ZMod 4) :
    w2Ghost 2 (w2Add2 x y) = w2Ghost 2 x + w2Ghost 2 y := by
  unfold w2Ghost w2Add2
  have h4 : (4 : ZMod 4) = 0 := by decide
  linear_combination (x.1 * y.1) * h4

lemma w2Ghost_mul2 (x y : ZMod 4 × ZMod 4) :
    w2Ghost 2 (w2Mul2 x y) = w2Ghost 2 x * w2Ghost 2 y := by
  unfold w2Ghost w2Mul2; ring

lemma w2Ghost_add3 (x y : ZMod 9 × ZMod 9) :
    w2Ghost 3 (w2Add3 x y) = w2Ghost 3 x + w2Ghost 3 y := by
  unfold w2Ghost w2Add3; ring

lemma w2Ghost_mul3 (x y : ZMod 9 × ZMod 9) :
    w2Ghost 3 (w2Mul3 x y) = w2Ghost 3 x * w2Ghost 3 y := by
  unfold w2Ghost w2Mul3; ring

end OMA.P_mo_332863

open OMA.P_mo_332863 OMA.S_mo_332863 in
theorem OMA.solution : type_of% @OMA.S_mo_332863.main := by
  intro p _ a b x₂ y₂ x₃ y₃ V _ _ H k C
  refine ⟨⟨w2Ghost_add2 x₂ y₂, w2Ghost_mul2 x₂ y₂⟩,
    ⟨w2Ghost_add3 x₃ y₃, w2Ghost_mul3 x₃ y₃⟩, ?_, ⟨mul_pow a b p, ?_⟩, ?_⟩
  · refine ⟨fun s => ?_⟩
    have hp_prime : Nat.Prime p := Fact.out
    have h0 : s (p : ZMod p) = 0 := by rw [ZMod.natCast_self, map_zero]
    rw [map_natCast] at h0
    have hd : p ^ 2 ∣ p := (ZMod.natCast_eq_zero_iff p (p ^ 2)).mp h0
    have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp_prime.pos hd
    have h2 : 2 ≤ p := hp_prime.two_le
    nlinarith
  · intro t
    have hp_prime : Nat.Prime p := Fact.out
    rw [add_pow]
    rw [Finset.sum_eq_single p]
    · simp
    · intro i hi hne
      have hilt : i < p := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hne
      by_cases hi0 : i = 0
      · subst hi0
        have hp2 : ((p : ZMod (p ^ 2)) ^ p) = 0 := by
          have : p ^ 2 ∣ p ^ p := Nat.pow_dvd_pow p hp_prime.two_le
          have := (ZMod.natCast_eq_zero_iff (p ^ p) (p ^ 2)).mpr this
          simpa using this
        simp [mul_pow, hp2]
      · have hd1 : p ∣ Nat.choose p i := hp_prime.dvd_choose_self (by omega) hilt
        have hd2 : p ∣ p ^ (p - i) := dvd_pow_self p (by omega)
        have hd : p ^ 2 ∣ p ^ (p - i) * Nat.choose p i := by
          rw [sq]; exact Nat.mul_dvd_mul hd2 hd1
        have hcast : ((p ^ (p - i) * Nat.choose p i : ℕ) : ZMod (p ^ 2)) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr hd
        calc a ^ i * ((p : ZMod (p ^ 2)) * t) ^ (p - i) * (Nat.choose p i : ZMod (p ^ 2))
            = ((p ^ (p - i) * Nat.choose p i : ℕ) : ZMod (p ^ 2)) * (a ^ i * t ^ (p - i)) := by
              rw [mul_pow]; push_cast; ring
          _ = 0 := by rw [hcast, zero_mul]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self p)) h
  · intro hsum hall
    have h0 : ∑ i : Fin (k + 1), H (C i) = 0 := by rw [← map_sum, hsum, map_zero]
    have hpos : 0 < ∑ i : Fin (k + 1), H (C i) :=
      Finset.sum_pos (fun i _ => hall i) Finset.univ_nonempty
    linarith
