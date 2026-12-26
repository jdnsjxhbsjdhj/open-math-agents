import OMAStatements.S_mo_510414
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_510414.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G X _ _ f g
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_image]
    constructor
    · intro h
      refine ⟨g⁻¹ • x, ?_, smul_inv_smul g x⟩
      rw [eq_inv_smul_iff, smul_smul, smul_smul]
      exact h
    · rintro ⟨y, hy, rfl⟩
      rw [mul_smul, mul_smul, inv_smul_smul, hy]
  · intro G X _ _ x
    refine ⟨one_smul G x, fun a b ha hb => ⟨?_, ?_⟩⟩
    · rw [mul_smul, hb, ha]
    · rw [inv_smul_eq_iff, ha]
  · intro G _ sgn
    refine ⟨inferInstance, fun f => ?_, ?_⟩
    · rw [MonoidHom.mem_ker, map_pow]
      exact Int.units_sq _
    · rw [Subgroup.index_ker]
      have h := Subgroup.card_subgroup_dvd_card sgn.range
      have h2 : Nat.card ℤˣ = 2 := by
        rw [Nat.card_eq_fintype_card]; rfl
      rwa [h2] at h
  · intro X _ f x₀ c hf hc hn m hm x hx
    have hiso : ∀ (n : ℕ) (a b : X), dist (f^[n] a) (f^[n] b) = dist a b := by
      intro n
      induction n with
      | zero => intro a b; rfl
      | succ n ih =>
        intro a b
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, hf]
    obtain ⟨k, hk⟩ := exists_nat_gt (2 * dist x₀ x / c)
    rw [div_lt_iff₀ hc] at hk
    have hk0 : 0 < (k : ℝ) := by
      by_contra h
      have h1 : (k : ℝ) * c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) hc.le
      have h2 : 0 ≤ dist x₀ x := dist_nonneg
      linarith
    have hk1 : 1 ≤ k := by exact_mod_cast hk0
    have hfix : f^[m * k] x = x := by
      rw [Function.iterate_mul]
      exact Function.iterate_fixed hx k
    have h1 := hn (m * k) (Nat.mul_pos hm hk1)
    have h2 : dist (f^[m * k] x) (f^[m * k] x₀) = dist x x₀ := hiso (m * k) x x₀
    rw [hfix] at h2
    have h3 := dist_triangle x₀ x (f^[m * k] x₀)
    rw [h2, dist_comm x x₀] at h3
    have h4 : (k : ℝ) ≤ ((m * k : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_left k hm
    have h5 := mul_le_mul_of_nonneg_left h4 hc.le
    linarith [mul_comm (k : ℝ) c]
