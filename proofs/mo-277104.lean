import OMAStatements.S_mo_277104
import Mathlib

open OMA.S_mo_277104

theorem OMA.solution : type_of% @OMA.S_mo_277104.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C deg area hpos
    constructor
    · intro h c
      by_contra hneg
      push_neg at hneg
      have hε : 0 < (-deg c) / (2 * area c) := div_pos (by linarith) (by linarith [hpos c])
      have h1 := h _ hε c
      have ha : area c ≠ 0 := ne_of_gt (hpos c)
      have heq : (-deg c) / (2 * area c) * area c = -deg c / 2 := by
        field_simp [ha]
      rw [heq] at h1
      linarith
    · intro h ε hε c
      have := mul_nonneg (le_of_lt hε) (le_of_lt (hpos c))
      linarith [h c]
  · intro N1 C1 _ _ _ _ _ pair NE
    refine ⟨?_, ?_, ?_, ?_⟩
    · have heq : nefCone pair NE = ⋂ c ∈ NE, {D : N1 | 0 ≤ pair D c} := by
        ext D; simp [nefCone]
      rw [heq]
      refine isClosed_biInter fun c _ => ?_
      let φ : N1 →ₗ[ℝ] ℝ := (LinearMap.applyₗ' ℝ c).comp pair
      have hcont : Continuous φ := LinearMap.continuous_of_finiteDimensional φ
      exact isClosed_le continuous_const hcont
    · intro D1 h1 D2 h2 a b ha hb _ c hc
      change 0 ≤ pair (a • D1 + b • D2) c
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      linarith [mul_nonneg ha (h1 c hc), mul_nonneg hb (h2 c hc)]
    · intro c _; simp
    · intro t D ht hD c hc
      change 0 ≤ pair (t • D) c
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      exact mul_nonneg ht (hD c hc)
  · intro N1 C1 N1' C1' _ _ _ _ _ _ _ _ pair pair' e1 e2 NE NE' hpair hNE D
    constructor
    · intro hD c' hc'
      rw [← hNE] at hc'
      obtain ⟨c, hc, rfl⟩ := hc'
      rw [hpair]; exact hD c hc
    · intro hD c hc
      rw [← hpair]
      exact hD (e2 c) (by rw [← hNE]; exact ⟨c, hc, rfl⟩)
  · intro C S k h hne hS hSc
    let q : C → ℝ := fun c => (-k c) / h c
    obtain ⟨c0, hc0, hmax⟩ := S.exists_max_image q hne
    have hqpos : 0 < q c0 := div_pos (by linarith [(hS c0 hc0).1]) (hS c0 hc0).2
    refine ⟨q c0, hqpos, ?_, ?_, c0, hc0, ?_⟩
    · intro c
      by_cases hc : c ∈ S
      · have hle : q c ≤ q c0 := hmax c hc
        have hh : 0 < h c := (hS c hc).2
        have h1 : -k c ≤ q c0 * h c := (div_le_iff₀ hh).mp hle
        linarith
      · have ⟨hk, hh⟩ := hSc c hc
        linarith [mul_nonneg (le_of_lt hqpos) hh]
    · intro t ht
      have hh : 0 < h c0 := (hS c0 hc0).2
      have h1 : -k c0 ≤ t * h c0 := by linarith [ht c0]
      exact (div_le_iff₀ hh).mpr h1
    · have hh : h c0 ≠ 0 := ne_of_gt (hS c0 hc0).2
      dsimp only [q]
      field_simp [hh]
      ring
