import FormalConjectures.ErdosProblems.«291»

/-! At n = 2 * 3^(b+1), only 3^(b+1) and 2 * 3^(b+1) are multiples of 3^(b+1) up to n. -/

open Erdos291 Finset

theorem OMA.solution : type_of% @Erdos291.erdos_291.parts.ii := by
  refine Set.infinite_of_forall_exists_gt fun b ↦ ?_
  let q := 3 ^ (b + 1)
  have u : 0 < q := by positivity
  have l {k} (w : k ∈ Icc 1 (2 * q)) : k ∣ L (2 * q) := dvd_lcm (f := id) w
  obtain ⟨c, hc⟩ := l (k := 2 * q) (by simp; omega)
  have v : q ∣ L (2 * q) := ⟨2 * c, by linarith⟩
  have r : L (2 * q) / q = 2 * c := by rw [hc, mul_right_comm, Nat.mul_div_cancel _ u]
  have s : L (2 * q) / (2 * q) = c := by rw [hc, Nat.mul_div_cancel_left _ (by omega)]
  have t : 3 ∣ a (2 * q) := by
    rw [a, ← sum_sdiff (show {q, 2 * q} ⊆ Icc 1 (2 * q) by simp [subset_iff]; omega),
      sum_pair (by omega), r, s]
    refine dvd_add (dvd_sum fun k w ↦ ?_) ⟨c, by ring⟩
    have i := mem_sdiff.1 w
    by_contra z
    obtain ⟨j, rfl⟩ :=
      ((Nat.prime_three.coprime_iff_not_dvd.2 z).pow_left (b + 1)).dvd_mul_right.1
        (by rwa [Nat.mul_div_cancel' (l i.1)])
    have y : j ≤ 2 := Nat.le_of_mul_le_mul_left (mul_comm q 2 ▸ (mem_Icc.1 i.1).2) u
    interval_cases j <;> simp_all [q, mul_comm]
  refine ⟨2 * q, (by decide : 1 < 3).trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _
    (Nat.pos_of_ne_zero (lcm_ne_zero_iff.2 fun _ h ↦ by have := (mem_Icc.1 h).1; omega)))
    (Nat.dvd_gcd t ((dvd_pow_self 3 (by omega)).trans v))), ?_⟩
  have : b + 1 < q := Nat.lt_pow_self (by decide)
  omega
