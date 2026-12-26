import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
import Mathlib

-- Step Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2: hypothesis H2 of reduction Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H1.R1.H3.R1.H3.R1.H2.R1
-- Credit: @para1lel
/- The short arc observation in Zhang, arXiv:2611.12830, §3.6.
   We use the vanishing Gram determinant in place of angular coordinates. -/
-- Golf: real coordinates and the Gram identity. Notes above describe the earlier proof.

open Complex renaming norm_def→za,normSq_apply→zb,sub_re→zc,sub_im→zd,add_re→ze,add_im→zf,div_ofNat_re→zg,div_ofNat_im→zh

theorem OMA.solution:OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2:=by
  rintro δ p q ⟨a,b⟩ ⟨c,d⟩ ⟨e,g⟩ h1 h2 h3 h4 h5 h6
  replace h4:=congrArg (·^2) h4
  simp only [za,zb,Real.sqrt_eq_one,Real.sqrt_le_iff,Real.sq_sqrt (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)),zc,zd,ze,zf,zg,zh] at *
  have:δ^2<3/4:=by nlinarith
  refine ⟨by congr 1;linarith,p.le,?_⟩
  have G:(e*a+g*b)^2+(e*c+g*d)^2-2*(a*c+b*d)*(e*a+g*b)*(e*c+g*d)=1-(a*c+b*d)^2:=by linear_combination (a*a+b*b-(e*a+g*b)^2)*h2+(1-(e*c+g*d)^2)*h1+((a*a+b*b)*(c*c+d*d)-(a*c+b*d)^2)*h3
  rw [show a*c+b*d=1-2*δ^2 by linarith] at G
  have X:1-2*δ^2≤ e*a+g*b:=by linarith
  have Y:1-2*δ^2≤ e*c+g*d:=by linarith
  suffices 2-2*δ^2≤ e*a+g*b+(e*c+g*d) by linarith
  generalize e*a+g*b=x,e*c+g*d=y,δ^2=t at *
  by_contra! u
  have:=mul_nonneg (mul_nonneg (sub_nonneg.2 X) (sub_nonneg.2 Y)) (by linarith:0≤1-t)
  nlinarith [mul_pos (by nlinarith:0< x+y+2*t-2*(1-2*t)^2) (sub_pos.2 u)]
