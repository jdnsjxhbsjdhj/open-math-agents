import OMAReductions.R_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3

open OMA.S_mo_366273
open OMA.R_mo_366273_R1_H2_R2

private lemma shifted_even_pell_is_rep {u c q a z0 z1 v0 v1 v2 T w m : ℤ}
    (ha : 2*(3*u-1) = c*q^2*a^3) (hb : q*w = c*T^3+v2*T^2+v1*T+v0)
    (hc : 2*a*v2+3*z1 = 0)
    (hd : 2*a^2*c*v1+a^2*v2^2+3*a*c*z0-a*c-3*z1^2 = 0)
    (he : 2*a^3*c^2*v0+2*a^3*c*v1*v2-6*a*c*z0*z1+2*a*c*z1+z1^3 = 0)
    (hm : 2*m = (2*a^3*c*v0*v2+a^3*c*v1^2-3*a*c*z0^2+2*a*c*z0+3*z0*z1^2-z1^2)*T^2 +
      (2*a^3*c*v0*v1+3*z0^2*z1-2*z0*z1)*T + (a^3*c*v0^2+2*g u+g z0)) :
    ∃ z' u' v' : ℤ, 2*m = g z'+2*g u'+2*(3*u'-1)*v'^2 := by
  refine ⟨z0 + z1 * T - c * a * T ^ 2, u, w, ?_⟩
  have hsq : 2 * (3 * u - 1) * w ^ 2 = c * a ^ 3 * (q * w) ^ 2 := by
    rw [ha]
    ring
  rw [hm, hsq, hb]
  unfold g
  linear_combination -(c ^ 2 * a ^ 2 * T ^ 5 * hc + c * a * T ^ 4 * hd + T ^ 3 * he)

private lemma shifted_odd_pell_is_rep {u c q a z0 z1 v0 v1 v2 T w m : ℤ}
    (ha : 6*u+1 = c*q^2*a^3) (hb : q*(2*w+1) = 2*c*T^3+v2*T^2+v1*T+v0)
    (hc : a*v2+3*z1 = 0)
    (hd : 4*a^2*c*v1+a^2*v2^2+12*a*c*z0-4*a*c-12*z1^2 = 0)
    (he : 2*a^3*c^2*v0+a^3*c*v1*v2-12*a*c*z0*z1+4*a*c*z1+2*z1^3 = 0)
    (hm : 8*m = 4*g (u+1)+4*g u-(6*u+1) +
      (2*a^3*c*v0*v2+a^3*c*v1^2-12*a*c*z0^2+8*a*c*z0+12*z0*z1^2-4*z1^2)*T^2 +
      2*(a^3*c*v0*v1+6*z0^2*z1-4*z0*z1)*T + (a^3*c*v0^2+4*g z0)) :
    ∃ z' u' v' : ℤ, 2*m = g z'+2*g u'+2*(3*u'-1)*v'^2 := by
  apply (rep_iff_same_parity m).mp
  refine ⟨u + 1 + w, u - w, z0 + z1 * T - c * a * T ^ 2, ?_⟩
  have h4 : 4 * (g (u + 1 + w) + g (u - w)) =
      4 * g (u + 1) + 4 * g u - (6 * u + 1) + (6 * u + 1) * (2 * w + 1) ^ 2 := by
    unfold g
    ring
  have hsq : (6 * u + 1) * (2 * w + 1) ^ 2 = c * a ^ 3 * (q * (2 * w + 1)) ^ 2 := by
    rw [ha]
    ring
  have h8 : 8 * m = 4 * (g (u + 1 + w) + g (u - w) + g (z0 + z1 * T - c * a * T ^ 2)) := by
    rw [mul_add, h4, hsq, hb, hm]
    unfold g
    linear_combination -(4 * c ^ 2 * a ^ 2 * T ^ 5 * hc + c * a * T ^ 4 * hd + 2 * T ^ 3 * he)
  omega

end OMA.P_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3

theorem OMA.solution : OMA.R_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1.H3 := by
  open OMA.P_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3 in
  refine ⟨?_, ?_⟩
  · intro u c q a z0 z1 v0 v1 v2 T w m ha hb hc hd he hm
    exact shifted_even_pell_is_rep ha hb hc hd he hm
  · intro u c q a z0 z1 v0 v1 v2 T w m ha hb hc hd he hm
    exact shifted_odd_pell_is_rep ha hb hc hd he hm
