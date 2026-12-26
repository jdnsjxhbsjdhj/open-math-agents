import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge

/-!
# The two invariant polynomials

Coprimality of the short coefficients over the rationals implies coprimality
of c₄ and c₆ there. Squaring the second invariant and using the discriminant
identity gives a nonzero integral resultant. The term of degree sixty in the
short discriminant prevents the original discriminant from being constant.
-/

open Polynomial WeierstrassCurve

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1.H3 := by
  intro F a b hcop ha hb hinf
  let ι := Int.castRingHom ℚ
  let f := F.c₄.map ι
  let g := F.c₆.map ι
  let d := F.Δ.map ι
  have he : 1728 * d = f ^ 3 - g ^ 2 := by
    have e := (F.map (Polynomial.mapRingHom ι)).c_relation
    rw [map_Δ, map_c₄, map_c₆] at e
    exact e
  constructor
  · intro hzero
    have hd : d.coeff 60 = 0 := by
      unfold d
      rw [coeff_map, coeff_eq_zero_of_natDegree_lt (by omega : F.Δ.natDegree < 60), map_zero]
    have hpoly : 4 * a ^ 3 + 27 * b ^ 2 = -(78732 * 1728 * d) := by
      change 4 * (-27 * f) ^ 3 + 27 * (-54 * g) ^ 2 = _
      linear_combination 78732 * he
    have htop := congrArg (fun q : ℚ[X] => q.coeff 60) hpoly
    have h3 : (a ^ 3).coeff 60 = a.coeff 20 ^ 3 := coeff_pow_of_natDegree_le ha
    have h2 : (b ^ 2).coeff 60 = b.coeff 30 ^ 2 := coeff_pow_of_natDegree_le hb
    apply hinf
    simpa only [coeff_add, coeff_ofNat_mul, h3, h2, coeff_neg, mul_assoc, hd, mul_zero,
      neg_zero] using htop
  · have hfg : IsCoprime f g := by
      change IsCoprime (-27 * f) (-54 * g) at hcop
      exact hcop.of_mul_left_right.of_mul_right_right
    have hfg2 := hfg.mul_right hfg
    obtain ⟨u, v, huv⟩ := hfg2
    have hfd : IsCoprime f d := by
      refine ⟨u + v * f ^ 2, -1728 * v, ?_⟩
      linear_combination huv - v * he
    have hn := resultant_ne_zero f d hfd
    unfold f d at hn
    have hι : Function.Injective ι := Int.cast_injective
    rw [natDegree_map_eq_of_injective hι, natDegree_map_eq_of_injective hι,
      resultant_map_map] at hn
    exact fun hz => hn (by rw [hz, map_zero])
