import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H3_R1
import Mathlib

/-! Exact signed second critical-value moment and rational majorant. -/
-- Golf: Newton identities from Mathlib with the root multiset as index type; variance of the critical values.

open Complex renaming norm_real→za,ofReal_sub→zb
open Polynomial Metric Finset
theorem OMA.solution:OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H3_R1.H2:=by
  intro F M d c D R h2 h3 h4 h5
  by_contra! h1
  classical
  have T:=M.coeff_natDegree
  have d':F.derivative.natDegree=6:=by simp [d]
  let r:=F.derivative.roots
  have sp:=IsAlgClosed.splits F.derivative
  let S (k:ℕ):=∑i:r,(i.1:ℂ)^k
  have m (z):z∈r↔F.derivative.IsRoot z:=mem_roots (derivative_ne_zero.2 (by omega))
  have E (j) (h:j≤6):F.derivative.coeff (6-j)=7*(-1)^j*r.esymm j:=by
    rw [coeff_eq_esymm_roots_of_splits sp (by omega),d',leadingCoeff_derivative,M.leadingCoeff,d,Nat.sub_sub_self h]
    norm_num
    rfl
  have N (k) (h:0< k):=congrArg (MvPolynomial.aeval fun i:r=>(i.1:ℂ)) (MvPolynomial.psum_eq_mul_esymm_sub_sum r ℂ k h)
  simp only [MvPolynomial.psum,map_mul,map_sum,map_natCast,map_pow,map_neg,map_one,map_sub,MvPolynomial.aeval_esymm_eq_multiset_esymm,MvPolynomial.aeval_X,Multiset.map_univ_coe] at N
  have E1:=E 1 (by simp)
  have E2:=E 2 (by simp)
  have E3:=E 3 (by simp)
  have E4:=E 4 (by simp)
  have E5:=E 5 (by simp)
  have N1:=N 1 (by simp)
  have N2:=N 2 (by simp)
  have N3:=N 3 (by simp)
  have N4:=N 4 (by simp)
  have N5:=N 5 (by simp)
  rw [d] at T
  simp [coeff_derivative,c] at E1 E2 E3 E4 E5
  replace E2:r.esymm 2=5/7*F.coeff 5:=by linear_combination -E2/7
  replace E3:r.esymm 3=-(4/7)*F.coeff 4:=by linear_combination E3/7
  replace E4:r.esymm 4=3/7*F.coeff 3:=by linear_combination -E4/7
  replace E5:r.esymm 5=-(2/7)*F.coeff 2:=by linear_combination E5/7
  have s0:S 0=6:=by simp [S,r,←sp.natDegree_eq_card_roots,d']
  simp [sum_filter,Finset.Nat.antidiagonal_succ,E1] at N1
  simp [sum_filter,Finset.Nat.antidiagonal_succ,E1,E2,E3,E4,E5,N1] at N2 N3 N4 N5
  rw [N2] at N4 N5
  rw [N3] at N5
  have z (i:r):7*(i.1:ℂ)^6+5*F.coeff 5*i.1^4+4*F.coeff 4*i.1^3+3*F.coeff 3*i.1^2+2*F.coeff 2*i.1+F.coeff 1=0:=by
    have:=(m _).1 (Multiset.coe_mem (x:=i))
    rw [IsRoot,eval_eq_sum_range,d'] at this
    simp [sum_range_succ,coeff_derivative,T,c] at this
    linear_combination this
  have U (k):S (k+6)=-(5*F.coeff 5*S (k+4)+4*F.coeff 4*S (k+3)+3*F.coeff 3*S (k+2)+2*F.coeff 2*S (k+1)+F.coeff 1*S k)/7:=by
    simp only [S,mul_sum,←sum_add_distrib,neg_div,sum_div,←sum_neg_distrib]
    exact sum_congr rfl fun i _=>by linear_combination (i.1:ℂ)^k/7*z i
  choose t ht using fun i:r=>R ⟨i.1,(m _).1 (Multiset.coe_mem (x:=i)),rfl⟩
  let W:=∑i,(t i-(∑j,t j)/6)^2
  have f (i:r):(t i:ℂ)=F.coeff 0+(6*F.coeff 1*i.1+5*F.coeff 2*i.1^2+4*F.coeff 3*i.1^3+3*F.coeff 4*i.1^4+2*F.coeff 5*i.1^5)/7:=by
    refine (ht i).trans ?_
    simp only [eval_eq_sum_range,d,sum_range_succ,T,c]
    simp
    linear_combination i.1/7*z i
  have w (i j):(t i-t j)^2≤2*W:=by
    by_cases h:i=j
    · simpa [h] using sum_nonneg fun k (_:k∈univ)=>sq_nonneg (t k-(∑j,t j)/6)
    have:=sum_le_sum_of_subset_of_nonneg (subset_univ {i,j}) fun k _ _=>sq_nonneg (t k-(∑j,t j)/6)
    rw [sum_pair h] at this
    linarith [sq_nonneg (t i-(∑j,t j)/6+(t j-(∑j,t j)/6))]
  have D:=D.symm.trans_le (diam_le_of_forall_dist_le (Real.sqrt_nonneg (2*W)) (by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [Set.mem_ofPred_eq,←m,←Multiset.map_univ_coe r] at hx hy
    obtain ⟨i,-,rfl⟩:=Multiset.mem_map.1 hx
    obtain ⟨j,-,rfl⟩:=Multiset.mem_map.1 hy
    rw [←ht i,←ht j,dist_eq_norm,←zb,za]
    exact Real.le_sqrt_of_sq_le ((sq_abs _).trans_le (w i j))))
  rw [Real.le_sqrt' two_pos] at D
  generalize F.coeff 1=a,F.coeff 2=b,F.coeff 3=c,F.coeff 4=p,F.coeff 5=q at *
  have e:(W:ℂ)=(a*(-72*a*q+-180*b*p+-96*c*c)+-100*b*b*c)/49+(a*q*(760*c*q+792*p*p)+b*b*q*q*(820/3)+b*c*p*q*1396+p*p*p*b*288+c*c*(c*q*288+p*p*276))/343+q*q*q*(a*q*(-1000)+b*p*(-9400/3)+c*c*(-2200))/2401+p*p*q*(c*q*(-5360)+p*p*(-1152))/2401+q*q*q*q*(c*q*5000+p*p*(29500/3))/16807+q*q*q*q*q*q*q*(-25000/823543):=by
    replace N1:S 1=0:=by simp [S,N1]
    change S 2=_ at N2
    change S 3=_ at N3
    change S 4=_ at N4
    change S 5=_ at N5
    have s6:=U 0
    have s7:=U 1
    have s8:=U 2
    have s9:=U 3
    have s0':=U 4
    simp only [Nat.reduceAdd,zero_add] at s6 s7 s8 s9 s0'
    obtain ⟨u,hu⟩:∃u,u=(6*a*S 1+5*b*S 2+4*c*S 3+3*p*S 4+2*q*S 5)/42:=⟨_,rfl⟩
    have g:(∑j,(t j:ℂ))/6=F.coeff 0+u:=by
      trans (S 0*F.coeff 0+(6*a*S 1+5*b*S 2+4*c*S 3+3*p*S 4+2*q*S 5)/7)/6
      · congr 1
        simp only [f,S,mul_sum,sum_mul,←sum_add_distrib,sum_div]
        exact sum_congr rfl fun i _=>by ring
      · rw [hu,s0]
        ring
    trans (36*a^2*S 2+60*a*b*S 3+(48*a*c+25*b^2)*S 4+(36*a*p+40*b*c)*S 5+(24*a*q+30*b*p+16*c^2)*S 6+(20*b*q+24*c*p)*S 7+(16*c*q+9*p^2)*S 8+12*p*q*S 9+4*q^2*S 10)/49-2*u*(6*a*S 1+5*b*S 2+4*c*S 3+3*p*S 4+2*q*S 5)/7+u^2*S 0
    · push_cast [W]
      rw [g]
      simp only [f,S,mul_sum,←sum_add_distrib,sum_div,←sum_sub_distrib]
      exact sum_congr rfl fun i _=>by ring
    · rw [hu,s0',s9,s8,s7,s6,N5,N4,N3,N2,N1,s0]
      ring
  have:=(le_abs_self W).trans_eq (za W).symm
  refine absurd (this.trans_eq (congrArg _ e)) (not_le.2 (lt_of_lt_of_le ?_ (by linarith:2≤ W)))
  apply lt_of_le_of_lt
  · repeat' first|exact h1|exact h2|exact h3|exact h4|exact h5|apply norm_add_le_of_le|apply norm_mul_le_of_le|exact (norm_div _ _).le.trans (div_le_div_of_nonneg_right ?_ (norm_nonneg _))|exact le_rfl
  norm_num
