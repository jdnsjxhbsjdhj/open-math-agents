import OMAStatements.S_mo_280158
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_280158.main := by
  intro L1 L2 L3 _ _ _ _ _ _ _ d1 d2 b b' H Q Q' hK
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hK
  have hK0 : 0 ≤ ‖Q‖ * ‖b‖ := by positivity
  have hK1 : 0 ≤ ‖Q'‖ * ‖b'‖ := by positivity
  refine ⟨1 / (4 * (‖Q‖ * ‖b‖ + ‖Q'‖ * ‖b'‖) + 1), by positivity, ?_⟩
  intro t ht hte
  rw [lt_div_iff₀ (by positivity)] at hte
  have ht0 := norm_nonneg t
  have hA : ‖Q‖ * ‖b‖ * ‖t‖ ≤ 1 / 4 := by nlinarith [mul_nonneg hK1 ht0]
  have hB : ‖Q'‖ * ‖b'‖ * ‖t‖ ≤ 1 / 4 := by nlinarith [mul_nonneg hK0 ht0]
  have hQ : ∀ x y : L1, ‖Q (b x y)‖ ≤ ‖Q‖ * ‖b‖ * ‖x‖ * ‖y‖ := by
    intro x y
    calc ‖Q (b x y)‖ ≤ ‖Q‖ * ‖b x y‖ := Q.le_opNorm _
      _ ≤ ‖Q‖ * (‖b‖ * ‖x‖ * ‖y‖) := by gcongr; exact b.le_opNorm₂ x y
      _ = _ := by ring
  have hQb : ∀ x y : L1, ‖x‖ ≤ 2 * ‖t‖ → ‖Q (b x y)‖ ≤ 1 / 2 * ‖y‖ := by
    intro x y hx
    have h := mul_le_mul_of_nonneg_left hx hK0
    exact (hQ x y).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg y))
  have hlip : ∀ x y : L1, ‖x‖ ≤ 2 * ‖t‖ → ‖y‖ ≤ 2 * ‖t‖ →
      ‖(t - (1 / 2 : ℝ) • Q (b x x)) - (t - (1 / 2 : ℝ) • Q (b y y))‖ ≤ 1 / 2 * ‖x - y‖ := by
    intro x y hx hy
    have e : (t - (1 / 2 : ℝ) • Q (b x x)) - (t - (1 / 2 : ℝ) • Q (b y y))
        = (1 / 2 : ℝ) • (Q (b x (y - x)) + Q (b y (y - x))) := by
      simp only [map_sub, h2 y x]
      module
    rw [e, norm_smul, norm_sub_rev x y]
    have := norm_add_le (Q (b x (y - x))) (Q (b y (y - x)))
    have h1 := hQb x (y - x) hx
    have h2 := hQb y (y - x) hy
    rw [Real.norm_of_nonneg (by norm_num)]
    linarith
  refine ⟨?_, ?_⟩
  · have hmaps : Set.MapsTo (fun x : L1 => t - (1 / 2 : ℝ) • Q (b x x))
        (Metric.closedBall 0 (2 * ‖t‖)) (Metric.closedBall 0 (2 * ‖t‖)) := by
      intro x hx
      rw [mem_closedBall_zero_iff] at hx ⊢
      have h := hQb x x hx
      have h' := norm_sub_le t ((1 / 2 : ℝ) • Q (b x x))
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at h'
      linarith
    have hc : ContractingWith (1 / 2 : NNReal) (hmaps.restrict _ _ _) := by
      refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul ?_⟩
      rintro ⟨x, hx⟩ ⟨y, hy⟩
      rw [mem_closedBall_zero_iff] at hx hy
      have := hlip x y hx hy
      rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
      simpa using this
    obtain ⟨φ, hφ, hfix, -⟩ := hc.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hmaps
      (x := 0) (by simp) (edist_ne_top _ _)
    rw [mem_closedBall_zero_iff] at hφ
    have hfix' : t - (1 / 2 : ℝ) • Q (b φ φ) = φ := hfix
    refine ⟨φ, ⟨hφ, hfix'.symm⟩, ?_⟩
    rintro y ⟨hy, hy'⟩
    have h := hlip y φ hy hφ
    rw [← hy', hfix'] at h
    have : ‖y - φ‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
    exact sub_eq_zero.1 (norm_eq_zero.1 this)
  · intro φ hφ he
    have hd : d1 φ = - ((1 / 2 : ℝ) • d1 (Q (b φ φ))) := by
      conv_lhs => rw [he]
      simp [ht]
    have hkey : d1 φ + (1 / 2 : ℝ) • b φ φ
        = (1 / 2 : ℝ) • H (b φ φ) + Q' (b' φ (d1 φ + (1 / 2 : ℝ) • b φ φ)) := by
      have h := h5 (b φ φ)
      rw [h3, map_smul] at h
      have e : b' φ (d1 φ + (1 / 2 : ℝ) • b φ φ) = b' φ (d1 φ) := by
        rw [map_add, map_smul, h4]; simp
      rw [e]
      have h7 : (1 / 2 : ℝ) • b φ φ = (1 / 2 : ℝ) • (H (b φ φ) + d1 (Q (b φ φ))
          + (2 : ℝ) • Q' (b' φ (d1 φ))) := congrArg _ h
      rw [h7]
      nth_rewrite 1 [hd]
      module
    constructor
    · intro h0
      rw [h0] at hkey
      simpa using hkey.symm
    · intro h0
      rw [h0, smul_zero, zero_add] at hkey
      generalize d1 φ + (1 / 2 : ℝ) • b φ φ = ψ at hkey ⊢
      have hn : ‖ψ‖ ≤ ‖Q'‖ * (‖b'‖ * ‖φ‖ * ‖ψ‖) := by
        calc ‖ψ‖ = ‖Q' (b' φ ψ)‖ := congrArg _ hkey
          _ ≤ ‖Q'‖ * ‖b' φ ψ‖ := Q'.le_opNorm _
          _ ≤ _ := by gcongr; exact b'.le_opNorm₂ φ ψ
      have h8 := mul_le_mul_of_nonneg_left hφ hK1
      have h9 : ‖Q'‖ * ‖b'‖ * ‖φ‖ * ‖ψ‖ ≤ 1 / 2 * ‖ψ‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg ψ)
      have : ‖ψ‖ = 0 := le_antisymm (by nlinarith) (norm_nonneg _)
      exact norm_eq_zero.1 this
