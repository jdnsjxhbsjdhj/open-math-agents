import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H2_R1
import Mathlib

/-! Farthest-pair quintic shape reduction. -/
-- Golf: Vieta for the derivative on a root multiset, then explicit linear combinations.

open Finset renaming sum_range_succ→za
open Polynomial Metric Set
open scoped Pointwise
theorem OMA.solution:OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H2_R1.H2:=by
  intro p M d c D R
  have T:=M.coeff_natDegree
  rw [d] at T
  have P (z):p.eval z=z^5+p.coeff 3*z^3+p.coeff 2*z^2+p.coeff 1*z+p.coeff 0:=by
    rw [eval_eq_sum_range,d]
    simp [za,T,c]
    ring
  have P' (z):p.derivative.eval z=5*z^4+3*p.coeff 3*z^2+2*p.coeff 2*z+p.coeff 1:=by
    rw [eval_eq_sum_range' (n:=5) (by have:=natDegree_derivative_le p;omega)]
    simp [za,coeff_derivative,T,c]
    ring
  have m (z):z∈p.derivative.roots↔p.derivative.IsRoot z:=mem_roots (derivative_ne_zero.2 (by omega))
  have k {x y} (hx:p.derivative.IsRoot x) (hy:p.derivative.IsRoot y) (h:x≠y):∃u v,p.derivative.roots={x,y,u,v}∧x+y+u+v=0∧3*p.coeff 3=5*(x*y+x*u+x*v+y*u+y*v+u*v)∧2*p.coeff 2=-5*(x*y*u+x*y*v+x*u*v+y*u*v)∧p.coeff 1=5*x*y*u*v:=by
    have e:=(IsAlgClosed.splits p.derivative).natDegree_eq_card_roots
    have q:=(IsAlgClosed.splits p.derivative).eq_prod_roots
    rw [natDegree_derivative,d] at e
    rw [←m] at hx hy
    obtain ⟨s,hs⟩:=Multiset.exists_cons_of_mem hx
    rw [hs,Multiset.mem_cons] at hy
    obtain ⟨t,ht⟩:=Multiset.exists_cons_of_mem (hy.resolve_left h.symm)
    rw [hs,ht] at e
    obtain ⟨u,v,rfl⟩:=Multiset.card_eq_two.1 (by simpa using e.symm:t.card=2)
    rw [hs,ht] at q
    have w (z):=(P' z).symm.trans (congrArg (eval z) q)
    simp [leadingCoeff_derivative,M.leadingCoeff,d] at w
    have w0:=w 0
    have w1:=w 1
    have w2:=w (-1)
    have w3:=w 2
    ring_nf at w0 w1 w2 w3
    exact ⟨u,v,by rw [hs,ht];rfl,by linear_combination (w3-3*w1-w2+3*w0)/30,by linear_combination w1/2+w2/2-w0,by linear_combination w1-w2/3-w3/6-w0/2,by linear_combination w0⟩
  have B {x y s} (hx:p.derivative.IsRoot x) (hy:p.derivative.IsRoot y) (H:∀x y,p.derivative.IsRoot x→ p.derivative.IsRoot y→ dist x y≤ s):dist (p.eval x) (p.eval y)≤5/6*s^5:=by
    have s0:=dist_nonneg.trans (H x y hx hy)
    by_cases e:x=y
    · rw [e,dist_self]
      positivity
    obtain ⟨u,v,r,e1,e2,e3,e4⟩:=k hx hy e
    have f:p.eval x-p.eval y=-(5/6)*(x-y)^3*(((x+y)/2-u)*((x+y)/2-v)+(x-y)^2/20):=by
      rw [P,P]
      linear_combination (x^3-y^3)/3*e2+(x^2-y^2)/2*e3+(x-y)*e4+5/4*(x^4-y^4)*e1
    have g {z} (h:z∈p.derivative.roots):‖(x+y)/2-z‖^2+‖x-y‖^2/4≤ s^2:=by
      have:=parallelogram_law_with_norm ℝ (x-z) (y-z)
      rw [show x-z+(y-z)=2*((x+y)/2-z) by ring,sub_sub_sub_cancel_right,norm_mul,←dist_eq_norm x z,←dist_eq_norm y z] at this
      norm_num at this
      nlinarith [pow_le_pow_left₀ dist_nonneg (H _ _ hx ((m _).1 h)) 2,pow_le_pow_left₀ dist_nonneg (H _ _ hy ((m _).1 h)) 2]
    have gu:=g (z:=u) (by simp [r])
    have gv:=g (z:=v) (by simp [r])
    have h:‖((x+y)/2-u)*((x+y)/2-v)+(x-y)^2/20‖≤ s^2:=(norm_add_le _ _).trans (by
      simp only [norm_mul,norm_div,norm_pow]
      norm_num
      nlinarith [sq_nonneg (‖(x+y)/2-u‖-‖(x+y)/2-v‖),sq_nonneg ‖x-y‖])
    have h':=H _ _ hx hy
    rw [dist_eq_norm] at *
    rw [f,norm_mul,norm_mul,norm_pow]
    norm_num
    calc _≤5/6*s^3*s^2:=by gcongr
      _=_:=by ring
  obtain ⟨o,ho⟩:=IsAlgClosed.exists_root p.derivative (by rw [degree_eq_natDegree (derivative_ne_zero.2 (by omega)),natDegree_derivative,d];norm_num)
  rw [←m,←Multiset.mem_toFinset] at ho
  obtain ⟨⟨x,y⟩,h,H⟩:=Finset.exists_max_image (p.derivative.roots.toFinset ×ˢ p.derivative.roots.toFinset) (fun x=>dist x.1 x.2) ⟨(o,o),by simp [ho]⟩
  simp only [Finset.mem_product,Multiset.mem_toFinset,m,Prod.forall] at h H
  replace H x y hx hy:=H x y ⟨hx,hy⟩
  have D':2≤5/6*dist x y^5:=D.symm.trans_le (diam_le_of_forall_dist_le (by positivity) (by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact B hx hy H))
  have e:x≠y:=by
    rintro rfl
    norm_num at D'
  obtain ⟨u,v,r,e1,e2,e3,e4⟩:=k h.1 h.2 e
  obtain ⟨a,rfl⟩:∃a,y=x+a:=⟨y-x,by ring⟩
  have a0:a≠0:=by simpa using e
  obtain ⟨u,rfl⟩:∃w,u=x+a*w:=⟨(u-x)/a,by field_simp;ring⟩
  obtain ⟨v,rfl⟩:∃w,v=x+a*w:=⟨(v-x)/a,by field_simp;ring⟩
  rw [dist_self_add_right] at D' H
  have G (w):p.eval (x+a*w)=p.eval x+a^5*(w^5-5/4*(1+u+v)*w^4+5/3*(u+v+u*v)*w^3-5/2*u*v*w^2):=by
    rw [P,P]
    linear_combination ((x+a*w)^3-x^3)/3*e2+((x+a*w)^2-x^2)/2*e3+a*w*e4+5/4*((x+a*w)^4-x^4)*e1
  have S:{z|p.derivative.IsRoot z}={x,x+a*1,x+a*u,x+a*v}:=by
    ext z
    rw [mem_ofPred_eq,←m,r]
    simp
  have l {w} (h:‖a*w‖≤‖a‖):‖w‖≤1:=by
    rwa [norm_mul,mul_le_iff_le_one_right (norm_pos_iff.2 a0)] at h
  have M (w) (h:w=0∨w=1∨w=u∨w=v):p.derivative.IsRoot (x+a*w):=by
    rw [←m,r]
    rcases h with rfl|rfl|rfl|rfl <;> simp
  have L (w w') (h) (h'):‖w-w'‖≤1:=l (by simpa [dist_eq_norm,mul_sub] using H _ _ (M w h) (M w' h'))
  have K:p.eval '' {z|p.derivative.IsRoot z}=p.eval x+ᵥa^5•({0,(-3+5*(u+v)-10*u*v)/12,u^3*(-3*u^2+5*(u+u*v)-10*v)/12,v^3*(-3*v^2+5*(v+v*u)-10*u)/12}:Set ℂ):=by
    simp only [S,image_insert_eq,image_singleton,smul_set_insert,smul_set_singleton,vadd_set_insert,vadd_set_singleton,smul_eq_mul,vadd_eq_add,mul_zero,add_zero,G]
    ring_nf
  have E:=D
  rw [K,diam_vadd,diam_smul₀,norm_pow] at E
  have n:=norm_pos_iff.2 a0
  rw [show x=-a*(1+u+v)/4 by linear_combination e1/4] at e2 e3
  refine ⟨‖a‖,u,v,n,⟨by simpa using L u 0 (by simp) (by simp),L _ _ (by simp) (by simp),by simpa using L v 0 (by simp) (by simp),L _ _ (by simp) (by simp),L _ _ (by simp) (by simp),⟨-p.eval x/a^5,1/a^5,fun w h=>?_⟩,le_of_mul_le_mul_left (E.trans_le (D'.trans_eq (mul_comm _ _))) (pow_pos n 5)⟩,?_,?_,?_⟩
  · obtain ⟨t,h⟩:=R (K.ge (vadd_mem_vadd_set (smul_mem_smul_set h)))
    exact ⟨t,by
      change _+_*(t:ℂ)=w
      rw [h,smul_eq_mul,vadd_eq_add]
      field_simp
      ring⟩
  · rw [inv_pow]
    exact eq_inv_of_mul_eq_one_left (by linarith)
  · rw [←norm_pow,←norm_div]
    congr 1
    field_simp
    linear_combination -16*e2
  · rw [←norm_pow,←norm_div]
    congr 1
    field_simp
    linear_combination -16*e3
