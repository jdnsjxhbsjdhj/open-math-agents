import OMAReductions.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1

-- Step mo-337954.R1.H2.R1.H2.R1.H3.R1.H3.R1.H3.R1.H3.R1.H1: hypothesis H1 of reduction mo-337954.R1.H2.R1.H2.R1.H3.R1.H3.R1.H3.R1.H3.R1
-- Credit: @istamenkovic

/- The normalization and triangular coefficients are due to @bigdegenenergy.
We use the cofactor argument of the preceding 6^5 proof (PR #372353).
After clearing the triangular denominator, the new cube difference is
coefficientwise zero modulo 243. This also handles B = 0. -/
namespace SharpCubic

lemma twice_triangle (n : ℕ) :
    2 * (n * (n+1) / 2) = n * (n+1) := by
  have he : 2 ∣ n * (n+1) := by
    rcases Nat.even_or_odd n with ⟨j,hj⟩|⟨j,hj⟩
    · exact dvd_mul_of_dvd_left (by omega) _
    · exact dvd_mul_of_dvd_right (by omega) _
  exact Nat.mul_div_cancel' he

lemma cube_content (x a b c : ℤ)
    (hc : 2*c = 10206*x^3 + 8208*x^2 + 297*(x*(x+1)) + 2) :
    (243 : ℤ) ∣ ((36*x+1)*(1944*x^2+54*x+1)*b + 139968*x^4*a)^3 - b^3*c := by
  have h : (243 : ℤ) ∣ 2 * (((36*x+1)*(1944*x^2+54*x+1)*b +
      139968*x^4*a)^3 - b^3*c) := by
    rw [mul_sub, mul_left_comm (2 : ℤ) (b^3) c, hc]
    ring_nf
    omega
  omega

end SharpCubic

set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro u v' w r hn q v d A B b s R t C F
  have hd : d = 36*(r : ℤ)+1 := by
    dsimp only [d,q]
    push_cast
    ring
  have hc : IsCoprime (6 : ℤ) d := ⟨-6*(r : ℤ),1,by rw [hd]; ring⟩
  have hcop : IsCoprime (1679616 : ℤ) d := by
    rw [show (1679616 : ℤ) = 6^8 by norm_num]
    exact hc.pow_left
  have hb : B = 3*b := by dsimp only [B,b,v]; ring
  have ht : t = 18*(r : ℤ)^2 + 15*r := by
    have he : 6*r*(6*r+1) = 2*(3*r*(6*r+1)) := by ring
    dsimp only [t,q]
    rw [he, Nat.mul_div_right _ (by decide : 0 < 2)]
    push_cast
    ring
  have hC : 2*C = 10206*(r : ℤ)^3 + 8208*(r : ℤ)^2 +
      297*((r : ℤ)*(r+1)) + 2 := by
    have h := congrArg (fun n : ℕ => (n : ℤ)) (SharpCubic.twice_triangle r)
    dsimp only [C]
    push_cast at h ⊢
    linear_combination 297*h
  have hcof : d*(u^3-9*w^3) = A^3-3*B^3 := by
    rw [hd]
    have hd' : (36 : ℤ)*r+1 = u^3+81*v'^3+9*w^3-27*u*v'*w := by
      push_cast at hn
      exact hn
    rw [hd']
    dsimp only [A,B,v]
    ring
  have hshift : A+d*s = 12*R := by
    dsimp only [s,R,q]
    rw [hb, hd]
    push_cast
    ring
  have hsc : 12+d^3+243*d+1944*d*t = 256*C := by
    rw [hd, ht]
    linear_combination -128*hC
  have he : d*F = 6912*(R^3-b^3*C) := by
    calc
      d*F = 4*(A+d*s)^3 - (12+d^3+243*d+1944*d*t)*B^3 := by
        dsimp only [F]
        linear_combination 4*hcof
      _ = _ := by rw [hshift,hsc,hb]; ring
  have hm : (243 : ℤ) ∣ R^3-b^3*C := by
    dsimp only [R]
    rw [hd]
    exact SharpCubic.cube_content _ _ _ _ hC
  have hf : (1679616 : ℤ) ∣ F := by
    apply hcop.dvd_of_dvd_mul_left
    rw [he]
    omega
  refine ⟨hf, ?_⟩
  have hq := Int.mul_ediv_cancel' hf
  apply mul_left_cancel₀ (by norm_num : (6912 : ℤ) ≠ 0)
  linear_combination he + d*hq
