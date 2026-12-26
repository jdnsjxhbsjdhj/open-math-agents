import OMAStatements.S_mo_231654
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_231654.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k _ u v hv
    classical
    obtain ⟨a, b, hab⟩ : ∃ a b, EuclideanDomain.gcd u v = u * a + v * b :=
      ⟨_, _, EuclideanDomain.gcd_eq_gcd_ab u v⟩
    obtain ⟨u1, hu1⟩ := EuclideanDomain.gcd_dvd_left u v
    obtain ⟨v1, hv1⟩ := EuclideanDomain.gcd_dvd_right u v
    generalize EuclideanDomain.gcd u v = g at *
    have hg : g ≠ 0 := by
      rintro rfl
      exact hv (by rw [hv1, zero_mul])
    have hv10 : v1 ≠ 0 := by
      rintro rfl
      exact hv (by rw [hv1, mul_zero])
    have hc : v1.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hv10
    have hC : C v1.leadingCoeff * C v1.leadingCoeff⁻¹ = (1 : k[X]) := by
      rw [← C_mul, mul_inv_cancel₀ hc, C_1]
    have hcop : a * u1 + b * v1 = 1 := by
      apply mul_left_cancel₀ hg
      linear_combination (-a) * hu1 - b * hv1 - hab
    refine ⟨(u1 * C v1.leadingCoeff⁻¹, v1 * C v1.leadingCoeff⁻¹), ⟨?_, ?_, ?_⟩, ?_⟩
    · exact monic_mul_leadingCoeff_inv hv10
    · refine ⟨a * C v1.leadingCoeff, b * C v1.leadingCoeff, ?_⟩
      linear_combination (a * u1 + b * v1) * hC + hcop
    · show u * (v1 * C v1.leadingCoeff⁻¹) = u1 * C v1.leadingCoeff⁻¹ * v
      linear_combination (v1 * C v1.leadingCoeff⁻¹) * hu1 - (u1 * C v1.leadingCoeff⁻¹) * hv1
    · rintro ⟨p, q⟩ ⟨hq, hpq, he⟩
      have hm := monic_mul_leadingCoeff_inv hv10
      have hcop' : IsCoprime (u1 * C v1.leadingCoeff⁻¹) (v1 * C v1.leadingCoeff⁻¹) := by
        refine ⟨a * C v1.leadingCoeff, b * C v1.leadingCoeff, ?_⟩
        linear_combination (a * u1 + b * v1) * hC + hcop
      have h : p * (v1 * C v1.leadingCoeff⁻¹) = (u1 * C v1.leadingCoeff⁻¹) * q := by
        apply mul_left_cancel₀ hg
        dsimp only at he
        linear_combination (-C v1.leadingCoeff⁻¹) * he + (C v1.leadingCoeff⁻¹ * q) * hu1 - (C v1.leadingCoeff⁻¹ * p) * hv1
      dsimp only at hq hpq
      have hqe : q = v1 * C v1.leadingCoeff⁻¹ := by
        apply eq_of_monic_of_associated hq hm
        apply associated_of_dvd_dvd
        · exact hpq.symm.dvd_of_dvd_mul_left (h ▸ dvd_mul_left _ _)
        · exact hcop'.symm.dvd_of_dvd_mul_left (h ▸ dvd_mul_left _ _)
      rw [← hqe] at h
      rw [Prod.mk.injEq]
      exact ⟨mul_right_cancel₀ hq.ne_zero h, hqe⟩
  · intro K L _ _ _ y hy a1 b1 a2 b2 h
    have : Nontrivial L := ⟨⟨_, _, hy 0⟩⟩
    have hb : b1 = b2 := by
      by_contra hne
      have hd : b1 - b2 ≠ 0 := sub_ne_zero.mpr hne
      apply hy ((b1 - b2)⁻¹ * (a2 - a1))
      have h2 : algebraMap K L (a2 - a1) = algebraMap K L (b1 - b2) * y := by
        rw [map_sub, map_sub, sub_mul, sub_eq_sub_iff_add_eq_add, ← h, add_comm]
      rw [map_mul, h2, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hd, map_one, one_mul]
    subst hb
    exact ⟨(algebraMap K L).injective (add_right_cancel h), rfl⟩
  · intro k _ φ ψ1 ψ2 α β1 β2 x y
    simp only [eval_add, eval_mul, eval_comp]
    ring
  · intro k _ a1 a2 a3 a4 a6 x y
    refine ⟨by ring, fun h => ?_⟩
    unfold OMA.S_mo_231654.onWeierstrass at *
    linear_combination h
