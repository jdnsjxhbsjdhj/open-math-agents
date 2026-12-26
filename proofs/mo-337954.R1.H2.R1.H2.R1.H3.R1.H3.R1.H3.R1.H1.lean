import OMAReductions.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1

-- Step mo-337954.R1.H2.R1.H2.R1.H3.R1.H3.R1.H3.R1.H1: hypothesis H1 of reduction mo-337954.R1.H2.R1.H2.R1.H3.R1.H3.R1.H3.R1
-- Credit: @istamenkovic

/- The cofactor identity from @bigdegenenergy's parent reduction turns the
norm times the defect into a single shifted cube and a multiple of B^3.
We keep the shift exact, and use q^3 ≡ q modulo 3 in the remaining
one-variable congruence. No nonvanishing assumption on B is needed. -/

namespace CubicDefect

lemma scalar (x t : ℤ) (ht : 2*t=x*(x+5)) :
    (7776 : ℤ) ∣ 256*((6*x+1)*(54*x^2+9*x+1))^3 -
      (12+(6*x+1)^3+243*(6*x+1)+1944*(6*x+1)*t) := by
  have hc : (3 : ℤ) ∣ x^3-x := by
    have h : x%3 = 0 ∨ x%3 = 1 ∨ x%3 = 2 := by omega
    have hp : (x%3)^3 % 3 = x^3 % 3 := (Int.mod_modEq x 3).pow 3
    rcases h with h|h|h <;> rw [h] at hp <;> norm_num at hp <;> omega
  have he : 1944*(6*x+1)*t = 972*(6*x+1)*(x*(x+5)) := by
    linear_combination 972*(6*x+1)*ht
  rw [he]
  ring_nf
  omega

lemma cube (x y : ℤ) : (7776 : ℤ) ∣ 256*(x+324*y)^3 - 256*x^3 := by
  ring_nf
  omega

end CubicDefect

set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro u v w q hn d A B s t
  have hd : d = 6*(q : ℤ)+1 := by dsimp [d]
  have hc : IsCoprime (6 : ℤ) d := ⟨-(q : ℤ),1,by rw [hd]; ring⟩
  have hcop : IsCoprime (7776 : ℤ) d := by
    rw [show (7776 : ℤ) = 6^5 by norm_num]
    exact hc.pow_left
  have htri : 2*t = (q : ℤ)*((q : ℤ)+5) := by
    have he : 2 ∣ q*(q+1) := by
      rcases Nat.even_or_odd q with ⟨j,hj⟩|⟨j,hj⟩
      · exact dvd_mul_of_dvd_left (by omega) _
      · exact dvd_mul_of_dvd_right (by omega) _
    have hem : 2*(q*(q+1)/2+2*q) = q*(q+5) := by
      rw [Nat.mul_add, Nat.mul_div_cancel' he]
      ring
    have hc' := congrArg (fun j : ℕ => (j : ℤ)) hem
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] at hc'
    dsimp only [t]
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    exact hc'
  let P := 54*(q : ℤ)^2+9*(q : ℤ)+1
  have hcof : d*(u^3-9*w^3) = A^3-3*B^3 := by
    change d = _ at hn
    rw [hn]
    dsimp [A,B]
    ring
  have hshift : A+d*s = 4*(d*P*B+324*((q : ℤ)^4*A)) := by
    dsimp only [s,P]
    rw [hd]
    ring
  have hsc : (7776 : ℤ) ∣ 256*(d*P)^3-(12+d^3+243*d+1944*d*t) := by
    rw [hd]
    exact CubicDefect.scalar _ _ htri
  apply hcop.dvd_of_dvd_mul_left
  have hid : d*(4*(u^3-9*w^3)+12*A^2*s+12*A*d*s^2+4*d^2*s^3-
      B^3*(d^2+243+1944*t)) =
      4*(A+d*s)^3-(12+d^3+243*d+1944*d*t)*B^3 := by
    linear_combination 4*hcof
  rw [hid, hshift]
  have hsum := dvd_add (CubicDefect.cube (d*P*B) ((q : ℤ)^4*A)) (dvd_mul_of_dvd_left hsc (B^3))
  convert hsum using 1
  ring
