import OMAReductions.R_Erdos323_erdos_323_parts_ii_R1_H2_R1

namespace OMA.R_Erdos323_erdos_323_parts_ii_R1_H2_R1_H2_R1

/-- Appending one coordinate gives at most N translates of the previous image.
This follows by splitting the sum with Fin.sum_univ_succ and using card_image₂_le. -/
def H1 : Prop :=
  ∀ (N r : ℕ) (a : Fin N → ℕ),
    (Finset.univ.image (fun v : Fin (r + 1) → Fin N => ∑ i, a (v i))).card ≤
      (Finset.univ.image (fun v : Fin r → Fin N => ∑ i, a (v i))).card * N

/-- Only the longest admissible sums are needed, on a full box of side N. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ D B : ℕ, 1 ≤ D ∧ ∀ N : ℕ, B ≤ N →
    N ^ (k - 1) ≤ D *
      (Finset.univ.image (fun v : Fin (k - 1) → Fin N => ∑ i, (v i).val ^ k)).card

theorem main : H1 → H2 → OMA.R_Erdos323_erdos_323_parts_ii_R1_H2_R1.H2 := by
  intro step top k m hm hmk
  obtain ⟨D, B, hD, ht⟩ := top k (by omega)
  have hk : k ≠ 0 := by omega
  have mp : 1 ≤ m := by omega
  refine ⟨m ^ m * D ^ k, m * B ^ k, by exact Nat.mul_pos (Nat.pow_pos mp) (Nat.pow_pos hD), ?_⟩
  intro x hx
  -- Use the largest admissible base, including zero in the box.
  let P := fun t : ℕ => m * t ^ k ≤ x
  have bound : ∀ t : ℕ, P t → t ≤ x := by
    intro t h
    by_cases h0 : t = 0
    · omega
    exact (le_self_pow₀ (by omega : 1 ≤ t) hk).trans
      ((Nat.le_mul_of_pos_left _ mp).trans h)
  let b := Nat.findGreatest P x
  have hb : P b := Nat.findGreatest_spec (P := P) (bound B hx) hx
  have hB : B ≤ b := Nat.le_findGreatest (P := P) (bound B hx) hx
  let N := b + 1
  have hn : 0 < N := Nat.succ_pos _
  have upper : x ≤ m * N ^ k := by
    by_contra! h
    have h' : P N := h.le
    have : N ≤ b := Nat.le_findGreatest (P := P) (bound N h') h'
    omega
  let S := fun r : ℕ =>
    Finset.univ.image (fun v : Fin r → Fin N => ∑ i, (v i).val ^ k)
  -- Descend by cancelling the same positive factor on both sides.
  have descend : ∀ d : ℕ, N ^ (m + d) ≤ D * (S (m + d)).card →
      N ^ m ≤ D * (S m).card := by
    intro d
    induction d with
    | zero => exact fun h => h
    | succ d ih =>
      intro h
      apply ih
      apply Nat.le_of_mul_le_mul_right _ hn
      rw [← pow_succ, mul_assoc]
      exact h.trans (Nat.mul_le_mul_left D (step N (m + d) (fun j => j.val ^ k)))
  have low : N ^ m ≤ D * (S m).card := by
    apply descend (k - 1 - m)
    rw [show m + (k - 1 - m) = k - 1 by omega]
    exact ht N (by omega)
  have sub : (↑(S m) : Set ℕ) ⊆
      {n : ℕ | n ≤ x ∧ ∃ v : Fin m → ℕ, n = ∑ i, v i ^ k} := by
    intro n h
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp h
    refine ⟨?_, fun i => (v i).val, rfl⟩
    calc
      _ ≤ ∑ _i : Fin m, b ^ k := Finset.sum_le_sum fun i _ =>
        Nat.pow_le_pow_left (Nat.le_of_lt_succ (v i).isLt) k
      _ = m * b ^ k := by simp
      _ ≤ x := hb
  have card : (S m).card ≤ Erdos323.f k m x := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard sub ((Set.finite_Iic x).subset fun _ h => h.1)
  calc
    x ^ m ≤ (m * N ^ k) ^ m := Nat.pow_le_pow_left upper _
    _ = m ^ m * (N ^ m) ^ k := by rw [mul_pow, ← pow_mul, Nat.mul_comm k m, pow_mul]
    _ ≤ m ^ m * (D * Erdos323.f k m x) ^ k :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (low.trans (Nat.mul_le_mul_left D card)) _)
    _ = _ := by rw [mul_pow, mul_assoc]

end OMA.R_Erdos323_erdos_323_parts_ii_R1_H2_R1_H2_R1
