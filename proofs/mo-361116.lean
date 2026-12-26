import OMAStatements.S_mo_361116
import Mathlib

open OMA.S_mo_361116
open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_361116.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Dimension of SU(n) / SO(n)
    intro n hn
    constructor
    · have h2 : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
      have h2' : 2 ∣ (n - 1) * (n + 2) := by
        rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · cases k with
          | zero => omega
          | succ m =>
            refine ⟨(2 * m + 1) * (m + 2), ?_⟩
            rw [show m + 1 + (m + 1) - 1 = 2 * m + 1 by omega]; ring
        · refine ⟨k * (2 * k + 3), ?_⟩
          rw [show 2 * k + 1 - 1 = 2 * k by omega]; ring
      obtain ⟨a, ha⟩ := h2
      obtain ⟨b, hb⟩ := h2'
      rw [ha, hb, Nat.mul_div_cancel_left _ two_pos, Nat.mul_div_cancel_left _ two_pos]
      have hle : n * (n - 1) ≤ n ^ 2 - 1 := by
        zify [show 1 ≤ n by omega, show 1 ≤ n ^ 2 by nlinarith] at ha ⊢
        nlinarith
      have hle_a : a ≤ n ^ 2 - 1 := by omega
      zify [show 1 ≤ n by omega, show 1 ≤ n ^ 2 by nlinarith, hle_a] at ha hb hle ⊢
      nlinarith
    · rintro rfl; norm_num
  · -- (2) Inclusion SO(n) subset SU(n)
    intro n M hO hdet
    dsimp only
    constructor
    · ext i j
      have hmul : (Mᵀ * M) i j = (1 : Matrix (Fin n) (Fin n) ℝ) i j := by rw [hO]
      rw [Matrix.mul_apply] at hmul ⊢
      simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.transpose_apply,
        Complex.star_def, Complex.conj_ofReal] at hmul ⊢
      have hcast : (∑ k : Fin n, (M k i : ℂ) * (M k j : ℂ)) =
          ((∑ k : Fin n, M k i * M k j : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, hmul]
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    · have hmap : (M.map Complex.ofReal).det = (M.det : ℂ) :=
        RingHom.map_det Complex.ofRealHom M |>.symm
      rw [hmap, hdet, Complex.ofReal_one]
  · -- (3) Cofibration exact-sequence bijection
    intro A B C D _ _ _ _ f g h hfg hgh hf hh
    constructor
    · intro b1 b2 heq
      have h0 : g (b1 - b2) = 0 := by rw [map_sub, heq, sub_self]
      obtain ⟨a, ha⟩ := (hfg (b1 - b2)).mp h0
      rw [hf a] at ha
      exact sub_eq_zero.mp ha.symm
    · intro c
      exact (hgh c).mp (hh c)
  · -- (4) Mod-2 Poincare duality & Euler characteristic of Wu manifold
    dsimp only
    constructor
    · intro k; fin_cases k <;> decide
    · simp [Fin.sum_univ_succ]
  · -- (5) Reduced mapping cone Euler char identity
    intro χB χA; ring
