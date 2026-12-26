import OMAReductions.R_Erdos1083_erdos_1083_R3

namespace OMA.R_Erdos1083_erdos_1083_R3_H2_R1

open scoped EuclideanGeometry

/-- Take any n points of the side-m integer grid and count possible squared distances. -/
def H1 : Prop :=
  ∀ d m n : ℕ, 3 ≤ d → 1 ≤ m → n ≤ m ^ d →
    ∃ S : Finset (ℝ^d), S.card = n ∧ distinctDistances S ≤ (d + 1) * m ^ 2

/-- Inverse few-distance problem with an arbitrary constant and one extra power
of the distance count. -/
def H2 : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ k : ℕ, 1 ≤ k → ∃ C : ℕ,
    ∀ S : Finset (ℝ^d), 2 ≤ S.card →
      S.card ^ (2 * k) ≤ C * distinctDistances S ^ (d * k + 1)

theorem main : H1 → H2 → OMA.R_Erdos1083_erdos_1083_R3.H2 := by
  classical
  intro grid inv d hd j
  let k := j + 1
  obtain ⟨C, hC⟩ := inv d hd k (by unfold k; omega)
  let A := (d + 1) * 2 ^ 2
  refine ⟨max 2 (max C (A ^ (d * k))), ?_⟩
  intro n hn
  have hn2 : 2 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hex : ∃ t : ℕ, n ≤ (t + 1) ^ d :=
    ⟨n, (Nat.le_succ n).trans (Nat.le_self_pow (by omega) _)⟩
  let t := Nat.find hex
  have ht : n ≤ (t + 1) ^ d := Nat.find_spec hex
  let b := max 1 t
  have hb : b ^ d ≤ n := by
    by_cases h : t ≤ 1
    · simp [b, max_eq_left h, hn1]
    · have hlt : t - 1 < Nat.find hex := by change t - 1 < t; omega
      have hm := Nat.find_min hex hlt
      rw [Nat.sub_add_cancel (by omega : 1 ≤ t)] at hm
      rw [show b = t from max_eq_right (by omega)]
      omega
  obtain ⟨P, hp, hg⟩ := grid d (t + 1) n hd (by omega) ht
  let D := minimalDistinctDistances (ℝ^d) n
  have hD : D ≤ distinctDistances P :=
    Nat.sInf_le (show ∃ S : Finset (ℝ^d), S.card = n ∧ distinctDistances S =
      distinctDistances P from ⟨P, hp, rfl⟩)
  have hmin : ∃ S : Finset (ℝ^d), S.card = n ∧ distinctDistances S = D :=
    Nat.sInf_mem (s := {m : ℕ | ∃ S : Finset (ℝ^d), S.card = n ∧ distinctDistances S = m})
      ⟨_, P, hp, rfl⟩
  obtain ⟨S, hs, he⟩ := hmin
  have hl := hC S (by omega)
  rw [hs, he, pow_succ] at hl
  have hpos : 1 ≤ D := by
    by_contra! hz
    rw [show D = 0 by omega, mul_zero, mul_zero] at hl
    exact (Nat.not_lt_of_ge hl) (by positivity)
  have hu : D ≤ A * b ^ 2 := by
    calc
      D ≤ (d + 1) * (t + 1) ^ 2 := hD.trans hg
      _ ≤ (d + 1) * (2 * b) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold b; omega) _)
      _ = A * b ^ 2 := by rw [mul_pow, ← mul_assoc]
  refine ⟨hpos, ?_, ?_⟩
  · calc
      D ^ (d * k) ≤ (A * b ^ 2) ^ (d * k) := Nat.pow_le_pow_left hu _
      _ = A ^ (d * k) * (b ^ d) ^ (2 * k) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, show 2 * (d * k) = d * (2 * k) by ring]
      _ ≤ n ^ d * n ^ (2 * k) := Nat.mul_le_mul
        (le_trans (by omega : A ^ (d * k) ≤ n) (Nat.le_self_pow (by omega) _))
        (Nat.pow_le_pow_left hb _)
      _ = n ^ (2 * k + d) := by rw [pow_add, mul_comm]
  · by_cases h : D ≤ n ^ 2
    · calc
        n ^ (2 * k) ≤ C * (D ^ (d * k) * D) := hl
        _ = D ^ (d * k) * (C * D) := by ac_rfl
        _ ≤ D ^ (d * k) * n ^ d := by
          apply Nat.mul_le_mul_left
          calc
            C * D ≤ n * n ^ 2 := Nat.mul_le_mul (by omega) h
            _ = n ^ 3 := by ring
            _ ≤ n ^ d := Nat.pow_le_pow_right hn1 hd
    · calc
        n ^ (2 * k) = (n ^ 2) ^ k := pow_mul _ _ _
        _ ≤ D ^ k := Nat.pow_le_pow_left (by omega) _
        _ ≤ D ^ (d * k) := Nat.pow_le_pow_right hpos (Nat.le_mul_of_pos_left _ (by omega))
        _ ≤ D ^ (d * k) * n ^ d := Nat.le_mul_of_pos_right _ (by positivity)

end OMA.R_Erdos1083_erdos_1083_R3_H2_R1
