import OMAStatements.S_mo_345991

open scoped BigOperators
open OMA.S_mo_345991

private theorem chern_coefficients {ι : Type*} (a : ι → ℤ) (s : Finset ι) :
    let P := ∏ j ∈ s, (1 + Polynomial.C (a j) * Polynomial.X)
    P.coeff 0 = 1 ∧
    P.coeff 1 = ∑ j ∈ s, a j ∧
    2 * P.coeff 2 + ∑ j ∈ s, a j ^ 2 = (∑ j ∈ s, a j) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | @insert j s hj ih =>
    simp only [Finset.prod_insert hj, Finset.sum_insert hj] at *
    let P : Polynomial ℤ := ∏ k ∈ s, (1 + Polynomial.C (a k) * Polynomial.X)
    change P.coeff 0 = 1 ∧ P.coeff 1 = _ ∧ _ at ih
    rcases ih with ⟨h0, h1, h2⟩
    change ((1 + Polynomial.C (a j) * Polynomial.X) * P).coeff 0 = 1 ∧
      ((1 + Polynomial.C (a j) * Polynomial.X) * P).coeff 1 = _ ∧
      2 * ((1 + Polynomial.C (a j) * Polynomial.X) * P).coeff 2 + _ = _
    rw [add_mul, one_mul, mul_right_comm (Polynomial.C (a j)) Polynomial.X P]
    simp only [Polynomial.coeff_add, Polynomial.coeff_mul_X_zero,
      Polynomial.coeff_mul_X, Polynomial.coeff_C_mul, add_zero, h0, h1, mul_one]
    refine ⟨trivial, by ring, ?_⟩
    linear_combination h2

theorem OMA.solution : type_of% @OMA.S_mo_345991.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n z hz
    have hn : ‖∏ i : Fin n, z i‖ = 1 := by
      rw [norm_prod]
      simp [hz]
    have hne : (∏ i : Fin n, z i) ≠ 0 := by
      intro h
      simp [h] at hn
    exact ⟨by rw [norm_inv, hn, inv_one], mul_inv_cancel₀ hne⟩
  · intro n t
    dsimp only
    let a : Fin (n + 1) → ℤ := Fin.snoc t (-∑ i : Fin n, t i)
    have ha : ∑ j, a j = 0 := by
      simp [a, Fin.sum_univ_castSucc]
    simpa [ha] using chern_coefficients a Finset.univ
  · intro p hp hne
    letI : Fact (Nat.Prime p) := ⟨hp⟩
    apply isUnit_iff_ne_zero.mpr
    intro h
    have hd : p ∣ 2 := by
      apply (ZMod.natCast_eq_zero_iff 2 p).mp
      exact h
    have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
    have hge := hp.two_le
    omega
  · intro p i hp
    constructor
    · rintro ⟨t, ht⟩
      have hpos : 0 < p ^ t := pow_pos hp.pos _
      exact ⟨t, by omega⟩
    · rintro ⟨t, ht⟩
      exact ⟨t, by omega⟩
  · intro p hp
    constructor
    · rintro ⟨t, ht⟩
      cases t with
      | zero => norm_num at ht
      | succ t =>
        have hd : p ∣ 3 := ⟨p ^ t, by simpa [pow_succ, mul_comm] using ht⟩
        rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd with h | h
        · exact (hp.ne_one h).elim
        · exact h
    · rintro rfl
      exact ⟨1, by decide⟩
