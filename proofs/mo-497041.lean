import OMAStatements.S_mo_497041
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_497041.main := by
  intro p hp
  have hp2 : 2 ≤ p := hp.out.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  constructor
  · intro hmod
    let d : ℕ := (2 * p - 1) / 3
    have hd_mul : 3 * d = 2 * (p - 1) + 1 := by omega
    have hd_pos : 1 ≤ d := by omega
    have hinv : ∀ x : ZMod p, (x ^ 3) ^ d = x := by
      intro x
      by_cases hx : x = 0
      · subst hx; simp [show d ≠ 0 by omega]
      · rw [← pow_mul, hd_mul, pow_add, pow_one, mul_comm 2 (p - 1), pow_mul,
          ZMod.pow_card_sub_one_eq_one hx, one_pow, one_mul]
    have hinv' : ∀ x : ZMod p, (x ^ d) ^ 3 = x := by
      intro x
      rw [← pow_mul, mul_comm d 3, pow_mul]
      simpa [← pow_mul] using hinv x
    have hbij : Function.Bijective (fun x : ZMod p ↦ x ^ 3) :=
      Function.bijective_iff_has_inverse.mpr ⟨fun y ↦ y ^ d, hinv, hinv'⟩
    refine ⟨hbij, ?_⟩
    let e : ZMod p ≃ {xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 + 1} :=
      { toFun := fun y ↦ ⟨((y ^ 2 - 1) ^ d, y), by rw [hinv', sub_add_cancel]⟩
        invFun := fun xy ↦ xy.1.2
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨x, y⟩, hxy⟩ ↦ by
          apply Subtype.ext
          apply Prod.ext
          · have hx3 : x ^ 3 = y ^ 2 - 1 := eq_sub_of_add_eq hxy.symm
            dsimp only
            rw [← hx3, hinv x]
          · rfl }
    rw [← Nat.card_congr e, Nat.card_zmod]
  · intro c r hr
    have hinv_lt : ∃ N : ℕ, ((p : ℝ) ^ N)⁻¹ < r := by
      obtain ⟨N, hN⟩ := exists_nat_gt r⁻¹
      refine ⟨N, ?_⟩
      have hpow : (N : ℝ) < (p : ℝ) ^ N := by
        exact_mod_cast Nat.lt_pow_self hp.out.one_lt (n := N)
      have hgt : r⁻¹ < (p : ℝ) ^ N := lt_trans hN hpow
      exact (inv_lt_comm₀ (pow_pos hp_pos N) hr).mpr hgt
    obtain ⟨N, hN⟩ := hinv_lt
    let g : ℕ → ℚ_[p] := fun k ↦ c + (p : ℚ_[p]) ^ (N + k)
    have hnorm_p : ‖(p : ℚ_[p])‖ = (p : ℝ)⁻¹ := Padic.norm_p
    have hnorm_pow : ∀ m : ℕ, ‖(p : ℚ_[p]) ^ m‖ = ((p : ℝ) ^ m)⁻¹ := fun m ↦ by
      rw [norm_pow, hnorm_p, inv_pow]
    have hginj : Function.Injective g := by
      intro k₁ k₂ heq
      have hpow : (p : ℚ_[p]) ^ (N + k₁) = (p : ℚ_[p]) ^ (N + k₂) := add_left_cancel heq
      have hn : ((p : ℝ) ^ (N + k₁))⁻¹ = ((p : ℝ) ^ (N + k₂))⁻¹ := by
        rw [← hnorm_pow, ← hnorm_pow, hpow]
      have hpeq : (p : ℝ) ^ (N + k₁) = (p : ℝ) ^ (N + k₂) := inv_injective hn
      have hnat : p ^ (N + k₁) = p ^ (N + k₂) := by exact_mod_cast hpeq
      have := Nat.pow_right_injective hp.out.two_le hnat
      omega
    have hmem : ∀ k : ℕ, g k ∈ {x : ℚ_[p] | ‖x - c‖ < r} := fun k ↦ by
      change ‖c + (p : ℚ_[p]) ^ (N + k) - c‖ < r
      rw [add_sub_cancel_left, hnorm_pow]
      have hle : (p : ℝ) ^ N ≤ (p : ℝ) ^ (N + k) := pow_le_pow_right₀ hp_gt1.le (Nat.le_add_right N k)
      exact lt_of_le_of_lt (inv_anti₀ (pow_pos hp_pos N) hle) hN
    exact Set.infinite_of_injective_forall_mem hginj hmem
