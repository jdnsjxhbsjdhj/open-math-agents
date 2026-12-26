import OMAStatements.S_mo_293695

namespace OMA.S_mo_293695.Sol5

lemma part3 (n : ℕ) (hn : 1 ≤ n) (hp : Nat.Prime (4 * 5 ^ n - 1)) :
    (4 * 5 ^ n - 1) % 5 = 4 ∧
      (4 * 5 ^ n - 1) % 4 = 3 ∧
      IsSquare (5 : ZMod (4 * 5 ^ n - 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ 5 ^ k := Nat.one_le_pow _ _ (by norm_num)
  have e : 4 * 5 ^ (k + 1) = 20 * 5 ^ k := by ring
  rw [e] at hp ⊢
  have h5 : (20 * 5 ^ k - 1) % 5 = 4 := by omega
  refine ⟨h5, by omega, ?_⟩
  set q := 20 * 5 ^ k - 1 with hq
  have := Fact.mk hp
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hq2 : q ≠ 2 := by omega
  have key := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 5) (q := q) (by norm_num) hq2
  have : ((5 : ℕ) : ZMod q) = 5 := by norm_num
  rw [← this, ← key]
  have hc : ((q : ℕ) : ZMod 5) = 4 := by
    rw [← ZMod.natCast_mod, h5]; rfl
  rw [hc]
  exact ⟨2, rfl⟩

end OMA.S_mo_293695.Sol5

theorem OMA.solution : type_of% @OMA.S_mo_293695.main := by
  refine ⟨by norm_num, ?_, OMA.S_mo_293695.Sol5.part3, ?_, ?_⟩
  · intro R _ ζ h5 hs
    simp only
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · linear_combination (2 + ζ ^ 3) * h5 + hs
    · linear_combination 4 * (2 + ζ ^ 3) * h5 + 4 * hs
    · linear_combination hs
    · linear_combination (ζ + ζ ^ 2) * h5 + hs
    · linear_combination (ζ ^ 5 - ζ ^ 4 - ζ ^ 3 + 3) * h5 - hs
  · intro G _ ψ hψ
    refine ⟨?_, ?_⟩
    · rintro x ⟨y, rfl⟩
      exact ⟨ψ y, hψ y⟩
    · intro x hx
      rw [← hψ x, hx, map_zero]
  · intro G _ _ ψ hψ hc
    rw [← Finite.injective_iff_bijective, injective_iff_map_eq_zero]
    intro x hx
    have h5 : 5 • x = 0 := by rw [← hψ x, hx, map_zero]
    have d1 : addOrderOf x ∣ Fintype.card G := addOrderOf_dvd_card
    have d2 : addOrderOf x ∣ 5 := addOrderOf_dvd_of_nsmul_eq_zero h5
    have d3 : addOrderOf x ∣ 1 := by
      have := Nat.dvd_gcd d1 d2
      rwa [hc.gcd_eq_one] at this
    have := addOrderOf_dvd_iff_nsmul_eq_zero.mp d3
    simpa using this
