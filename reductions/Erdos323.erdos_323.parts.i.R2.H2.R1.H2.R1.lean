import OMAReductions.R_Erdos323_erdos_323_parts_i_R2_H2_R1

/-! Count distinct sums in a full box, then discard heavy fibers using
the total number of tuples in the larger ambient box. -/

namespace OMA.R_Erdos323_erdos_323_parts_i_R2_H2_R1_H2_R1

open Finset

/-- The total mass of any collection of fibers is bounded by the box volume. -/
def H1 : Prop :=
  ∀ k B : ℕ, ∀ s : Finset ℕ,
    (∑ n ∈ s, (univ.filter (fun v : Fin k → Fin B =>
      ∑ i, (v i : ℕ)^k = n)).card) ≤ B^k

/-- Distinct sums in an unrestricted Cartesian box. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ j : ℕ, 0 < j → ∃ A M : ℕ, ∀ m ≥ M,
    let S := univ.image (fun v : Fin k → Fin m => ∑ i, (v i : ℕ)^k)
    (m^k)^j ≤ A^j * S.card^j * m^k

theorem main : H1 → H2 → OMA.R_Erdos323_erdos_323_parts_i_R2_H2_R1.H2 := by
  intro mass boxes k hk j hj
  obtain ⟨A,M,hbox⟩ := boxes k hk j hj
  let D := 2^k
  let P := k * D * A
  let C := 2 * P * D
  have hd : 1 ≤ D := show 0 < 2^k by positivity
  have hk0 : k ≠ 0 := by omega
  refine ⟨C, k * (M+1)^k, fun x hx => ?_⟩
  let m := Nat.nthRoot k (x/k)
  let B := Nat.nthRoot k x + 1
  have hm : M+1 ≤ m := (Nat.le_nthRoot_iff hk0).2
    (Nat.le_div_iff_mul_le (by omega : 0 < k) |>.2 (by rwa [mul_comm]))
  have hmx : k * m^k ≤ x := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le (by omega : 0 < k)).1
      ((Nat.le_nthRoot_iff hk0).1 (le_refl m))
  have hsmall : m^k ≤ x := (Nat.le_mul_of_pos_left _ (by omega : 0 < k)).trans hmx
  have hmb : m ≤ Nat.nthRoot k x := (Nat.le_nthRoot_iff hk0).2 hsmall
  have hbig : x ≤ k * D * m^k := by
    have ht : x/k < (2*m)^k := (Nat.lt_pow_nthRoot_add_one hk0 (x/k)).trans_le
      (Nat.pow_le_pow_left (show m+1 ≤ 2*m by omega) k)
    have hu := (Nat.div_lt_iff_lt_mul (by omega : 0 < k)).1 ht
    rw [mul_pow, mul_comm _ k, ← mul_assoc] at hu
    exact hu.le
  have hb : B^k ≤ D*x := by
    calc
      _ ≤ (2 * Nat.nthRoot k x)^k := Nat.pow_le_pow_left (by unfold B; omega) _
      _ ≤ D*x := by
        rw [mul_pow]
        exact Nat.mul_le_mul_left D (Nat.pow_nthRoot_le_iff.mpr (.inl hk0))
  let S := univ.image (fun v : Fin k → Fin m => ∑ i, (v i : ℕ)^k)
  let r := fun n : ℕ => (univ.filter (fun v : Fin k → Fin B =>
    ∑ i, (v i : ℕ)^k = n)).card
  let L := (range (x+1)).filter (fun n => 0 < r n ∧ r n ^ j ≤ C^j * x)
  change x^j ≤ C^j * L.card^j * x
  have hs : x^j ≤ P^j * S.card^j * x := by
    calc
      _ ≤ (k * D * m^k)^j := Nat.pow_le_pow_left hbig _
      _ ≤ (k * D)^j * (A^j * S.card^j * x) := by
        rw [mul_pow (k * D)]
        exact Nat.mul_le_mul_left _ ((hbox m (by omega)).trans (Nat.mul_le_mul_left _ hsmall))
      _ = _ := by unfold P; ring
  let T := S \ L
  have ht : 2 * T.card ≤ S.card := by
    by_cases he : T.Nonempty
    · obtain ⟨n,hn,hmin⟩ := exists_min_image T r he
      obtain ⟨hnS,hnL⟩ := mem_sdiff.mp hn
      obtain ⟨v,_,hv⟩ := mem_image.mp hnS
      have hnle : n ≤ x := by
        rw [← hv]
        calc
          _ ≤ ∑ _i : Fin k, m^k := sum_le_sum fun i _ => Nat.pow_le_pow_left (v i).isLt.le _
          _ ≤ x := by simpa using hmx
      have hr : 0 < r n := card_pos.mpr
        ⟨fun i => ⟨v i, by unfold B; exact lt_trans (v i).isLt (by omega)⟩,
          mem_filter.mpr ⟨mem_univ _, hv⟩⟩
      have heavy : C^j*x < r n ^ j := lt_of_not_ge fun h =>
        hnL (mem_filter.mpr ⟨mem_range.mpr (by omega), hr, h⟩)
      have bound : T.card * r n ≤ D*x := by
        calc
          _ = ∑ _i ∈ T, r n := by simp
          _ ≤ ∑ i ∈ T, r i := sum_le_sum hmin
          _ ≤ D*x := (mass k B T).trans hb
      have key : (2*T.card)^j * (P^j * D^j * x) < S.card^j * (P^j * D^j * x) := by
        calc
          _ = T.card^j * (C^j*x) := by unfold C; ring
          _ < T.card^j * r n ^ j := Nat.mul_lt_mul_of_pos_left heavy
            (pow_pos (card_pos.mpr he) _)
          _ = (T.card * r n)^j := (mul_pow _ _ _).symm
          _ ≤ (D*x)^j := Nat.pow_le_pow_left bound _
          _ ≤ D^j * (P^j * S.card^j * x) := by rw [mul_pow]; exact Nat.mul_le_mul_left _ hs
          _ = _ := by ring
      exact le_of_not_gt fun h => key.not_ge (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h.le _))
    · simp [not_nonempty_iff_eq_empty.mp he]
  have hcard : S.card ≤ 2 * L.card := by
    have hl : S.card ≤ T.card + L.card := card_le_card_sdiff_add_card
    omega
  have hp : P*S.card ≤ C*L.card := by
    calc
      _ ≤ P*(2*L.card) := Nat.mul_le_mul_left _ hcard
      _ = 2*P*L.card := by ring
      _ ≤ C*L.card := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hd)
  rw [← mul_pow] at hs ⊢
  exact hs.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp _))

end OMA.R_Erdos323_erdos_323_parts_i_R2_H2_R1_H2_R1
