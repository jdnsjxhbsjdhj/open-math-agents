import OMAReductions.R_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic

-- Credit: @bigdegenenergy

namespace OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2

private lemma sum_quadraticChar_sq {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    ∑ u : ZMod p, quadraticChar (ZMod p) u ^ 2 = (p : ℤ) - 1 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p))]
  have h0 : quadraticChar (ZMod p) (0 : ZMod p) ^ 2 = 0 := by simp
  have hnz : ∀ u ∈ Finset.univ.erase (0 : ZMod p),
      quadraticChar (ZMod p) u ^ 2 = 1 := fun u hu =>
    quadraticChar_sq_one (Finset.ne_of_mem_erase hu)
  rw [h0, zero_add, Finset.sum_congr rfl hnz, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have hp1 : 1 ≤ p := by omega
  rw [Nat.cast_sub hp1, Nat.cast_one]

private noncomputable def affinePairEquiv {p : ℕ} [Fact p.Prime] {x y : ZMod p} (hxy : x ≠ y) :
    ZMod p × ZMod p ≃ ZMod p × ZMod p where
  toFun ab := (x ^ 3 + ab.1 * x + ab.2, y ^ 3 + ab.1 * y + ab.2)
  invFun uv :=
    let a := ((uv.1 - x ^ 3) - (uv.2 - y ^ 3)) * (x - y)⁻¹
    (a, uv.1 - x ^ 3 - a * x)
  left_inv ab := by
    have hsub : x - y ≠ 0 := sub_ne_zero.mpr hxy
    have ha : ((x ^ 3 + ab.1 * x + ab.2 - x ^ 3) - (y ^ 3 + ab.1 * y + ab.2 - y ^ 3)) *
        (x - y)⁻¹ = ab.1 := by
      have h1 : (x ^ 3 + ab.1 * x + ab.2 - x ^ 3) - (y ^ 3 + ab.1 * y + ab.2 - y ^ 3) =
          ab.1 * (x - y) := by ring
      rw [h1, mul_assoc, mul_inv_cancel₀ hsub, mul_one]
    refine Prod.ext ?_ ?_
    · exact ha
    · dsimp only
      rw [ha]
      ring
  right_inv uv := by
    have hsub : x - y ≠ 0 := sub_ne_zero.mpr hxy
    refine Prod.ext ?_ ?_
    · dsimp only
      ring
    · dsimp only
      set a : ZMod p := ((uv.1 - x ^ 3) - (uv.2 - y ^ 3)) * (x - y)⁻¹
      have ha_mul : a * (x - y) = (uv.1 - x ^ 3) - (uv.2 - y ^ 3) := by
        dsimp [a]
        rw [mul_assoc, inv_mul_cancel₀ hsub, mul_one]
      calc y ^ 3 + a * y + (uv.1 - x ^ 3 - a * x)
          = y ^ 3 + (uv.1 - x ^ 3) - a * (x - y) := by ring
        _ = y ^ 3 + (uv.1 - x ^ 3) - ((uv.1 - x ^ 3) - (uv.2 - y ^ 3)) := by rw [ha_mul]
        _ = uv.2 := by ring

private lemma inner_sum_eq {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (x y : ZMod p) :
    (∑ a : ZMod p, ∑ b : ZMod p,
        quadraticChar (ZMod p) (x ^ 3 + a * x + b) *
        quadraticChar (ZMod p) (y ^ 3 + a * y + b)) =
      if x = y then (p : ℤ) * ((p : ℤ) - 1) else 0 := by
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos rfl]
    have hinner : ∀ a : ZMod p,
        ∑ b : ZMod p,
          quadraticChar (ZMod p) (x ^ 3 + a * x + b) *
          quadraticChar (ZMod p) (x ^ 3 + a * x + b) = (p : ℤ) - 1 := by
      intro a
      simp_rw [← sq]
      rw [Fintype.sum_equiv (Equiv.addLeft (x ^ 3 + a * x))
        (fun b => quadraticChar (ZMod p) (x ^ 3 + a * x + b) ^ 2)
        (fun u => quadraticChar (ZMod p) u ^ 2) (fun _ => rfl)]
      exact sum_quadraticChar_sq hp5
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  · rw [if_neg hxy]
    have hrc : ringChar (ZMod p) ≠ 2 := by
      rw [ZMod.ringChar_zmod_n]
      omega
    have hprod :
        (∑ a : ZMod p, ∑ b : ZMod p,
            quadraticChar (ZMod p) (x ^ 3 + a * x + b) *
            quadraticChar (ZMod p) (y ^ 3 + a * y + b)) =
        ∑ ab : ZMod p × ZMod p,
            quadraticChar (ZMod p) (x ^ 3 + ab.1 * x + ab.2) *
            quadraticChar (ZMod p) (y ^ 3 + ab.1 * y + ab.2) :=
      (Fintype.sum_prod_type (fun ab : ZMod p × ZMod p =>
        quadraticChar (ZMod p) (x ^ 3 + ab.1 * x + ab.2) *
        quadraticChar (ZMod p) (y ^ 3 + ab.1 * y + ab.2))).symm
    rw [hprod]
    rw [Fintype.sum_equiv (affinePairEquiv hxy)
      (fun ab => quadraticChar (ZMod p) (x ^ 3 + ab.1 * x + ab.2) *
        quadraticChar (ZMod p) (y ^ 3 + ab.1 * y + ab.2))
      (fun uv => quadraticChar (ZMod p) uv.1 * quadraticChar (ZMod p) uv.2)
      (fun _ => rfl)]
    rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, quadraticChar_sum_zero hrc, zero_mul]

end OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2

theorem OMA.solution :
    OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro p _ hp5
  have hexpand :
      (∑ a : ZMod p, ∑ b : ZMod p,
          (∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + a * x + b)) ^ 2) =
      ∑ x : ZMod p, ∑ y : ZMod p, ∑ a : ZMod p, ∑ b : ZMod p,
          quadraticChar (ZMod p) (x ^ 3 + a * x + b) *
          quadraticChar (ZMod p) (y ^ 3 + a * y + b) := by
    calc (∑ a : ZMod p, ∑ b : ZMod p,
            (∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + a * x + b)) ^ 2)
        = ∑ a : ZMod p, ∑ b : ZMod p, ∑ x : ZMod p, ∑ y : ZMod p,
            quadraticChar (ZMod p) (x ^ 3 + a * x + b) *
            quadraticChar (ZMod p) (y ^ 3 + a * y + b) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [sq, Finset.sum_mul_sum]
      _ = ∑ a : ZMod p, ∑ x : ZMod p, ∑ y : ZMod p, ∑ b : ZMod p,
            quadraticChar (ZMod p) (x ^ 3 + a * x + b) *
            quadraticChar (ZMod p) (y ^ 3 + a * y + b) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ x : ZMod p, ∑ y : ZMod p, ∑ a : ZMod p, ∑ b : ZMod p,
            quadraticChar (ZMod p) (x ^ 3 + a * x + b) *
            quadraticChar (ZMod p) (y ^ 3 + a * y + b) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
  rw [hexpand]
  simp_rw [OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2.inner_sum_eq hp5]
  simp [Finset.sum_ite_eq, Finset.sum_const, ZMod.card]
  ring
