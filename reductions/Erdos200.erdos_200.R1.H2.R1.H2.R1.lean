import OMAReductions.R_Erdos200_erdos_200_R1_H2_R1

namespace OMA.R_Erdos200_erdos_200_R1_H2_R1_H2_R1

/-- A fixed polynomial lower bound, obtainable by applying Bertrand's postulate
in eight consecutive dyadic intervals just below the primorial argument. -/
def H1 : Prop :=
  ∃ M : ℕ, ∀ m : ℕ, M ≤ m → (m * m) * (m * m) ≤ primorial m

/-- Uniform upper bound on the number of starts surviving a polynomial sieve.
Only the start is bounded, and up to m - 1 exceptional starts are allowed. -/
def H2 : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∃ M : ℕ, ∀ m d : ℕ, M ≤ m → 0 < d → d < 2 ^ (C * m) →
    ∀ S : Finset ℕ, (∀ x ∈ S, x < 2 ^ (C * m) ∧
      ∀ j < m, ∀ p : ℕ, p.Prime → p ≤ m * m → ¬ p ∣ x + j * d) →
    S.card < m

theorem main : H1 → H2 → OMA.R_Erdos200_erdos_200_R1_H2_R1.H2 := by
  rintro ⟨N, hg⟩ hs K hK
  obtain ⟨M, hM⟩ := hs (K * 3) (by omega)
  refine ⟨2 * (M + N + 2), by omega, ?_⟩
  intro a b k hk ha hb hc hlast
  let m := k / 2
  let d := primorial (k - 1) * b
  have hm : M ≤ m ∧ N ≤ m ∧ 2 ≤ m ∧ m ≤ k - 1 ∧ k ≤ 3 * m := by
    dsimp [m]; omega
  have hd : 0 < d := Nat.mul_pos (primorial_pos _) hb
  have hlow : m * m * (m * m) ≤ d :=
    (hg m hm.2.1).trans ((primorial_mono hm.2.2.2.1).trans
      (Nat.le_mul_of_pos_right _ hb))
  have hu : a + (k - 1) * d < 2 ^ (K * 3 * m) := by
    apply lt_of_lt_of_le hlast
    apply Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
    rw [mul_assoc]
    exact Nat.mul_le_mul_left K hm.2.2.2.2
  have hdu : d < 2 ^ (K * 3 * m) :=
    lt_of_le_of_lt ((Nat.le_mul_of_pos_left d (by omega : 0 < k - 1)).trans
      (Nat.le_add_left _ _)) hu
  let f : ℕ → ℕ := fun t => a + (t + 1) * d
  have hf : StrictMono f := by
    intro i j hij
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right (Nat.succ_lt_succ hij) hd) a
  by_contra hno
  have hcard : ((Finset.range m).image f).card = m := by
    rw [Finset.card_image_of_injective _ hf.injective, Finset.card_range]
  apply (Nat.not_lt_of_ge hcard.ge)
  apply hM m d hm.1 hd hdu
  intro x hx
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
  replace ht := Finset.mem_range.mp ht
  refine ⟨lt_of_le_of_lt (Nat.add_le_add_left
    (Nat.mul_le_mul_right d (by omega : t + 1 ≤ k - 1)) a) hu, ?_⟩
  intro j hj p hp hpm hdiv
  change p ∣ a + (t + 1) * d + j * d at hdiv
  rw [add_assoc, ← add_mul] at hdiv
  have hpk : k ≤ p := by
    by_contra! hlt
    have hpP := hp.dvd_primorial_iff.mpr (by omega : p ≤ k - 1)
    have hpd : p ∣ d := dvd_mul_of_dvd_left hpP b
    have hpa : p ∣ a := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hpd (t + 1 + j))).mpr hdiv
    exact hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hpa hpP)
  exact hno ⟨t + 1 + j, by omega, p, hp, hpk, hdiv,
    (Nat.mul_le_mul hpm hpm).trans (hlow.trans
      ((Nat.le_mul_of_pos_left d (by omega : 0 < t + 1 + j)).trans (Nat.le_add_left _ _)))⟩

end OMA.R_Erdos200_erdos_200_R1_H2_R1_H2_R1
