import FormalConjectures.Wikipedia.Jacobson
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Data.Finsupp.Lex
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.OreLocalization.Basic
import Mathlib.RingTheory.OreLocalization.OreSet
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Nakayama
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Jacobson.Ideal
namespace JacCE
noncomputable section
open AlgEquiv renaming commutes→K4
open Algebra renaming smul_def→kV,commutes→p6
open Complex renaming exp→kN,ofReal_ne_zero→k8,norm_real→KV,norm_natCast→Pd
open ContinuousLinearMap renaming id→KB,comp_apply→pT,sum_apply→Pl,add_apply→P4,coe_coe→xY,le_opNorm→x8,opNorm_le_bound→yQ,one_def→yR
open Equiv renaming prodComm→xc,coe_fn_mk→XA
open Filter renaming Tendsto→Pe,atTop→Pf
open Fin renaming sum_univ_three→kZ,val_ne_of_ne→pB,isValue→p7,sum_univ_four→PL,succ_zero_eq_one→PR,cases→PV
open Finset renaming sum_congr→kd,range→kk,sum_insert→km,sum_mul→kv,sum_eq_zero→kw,sum_eq_single→kx,induction_on→kz,mul_sum→kB,sum_add_distrib→kD,mem_range→kL,mem_attach→kU,mem_image_of_mem→k2,mem_sigma→k7,mem_coe→Ke,sum_comm→Kg,sum_subset→Km,mem_image→Kv,sum_le_sum→Ky,sum_apply→KA,sum_sub_distrib→KJ,mem_product→KL,smul_sum→KP,univ→K9,sum_singleton→pd,sum_range_succ'→pp,mem_biUnion→pP,sum_sigma'→pQ,mem_univ→pY,exists_ne_zero_of_sum_ne_zero→pZ,mem_filter→p5,sum_bij→Pg,add_sum_erase→Pn,mem_union_right→Po,mem_union_left→Pp,dvd_sum→Ps,subset_univ→PK,sum_smul→PN,sum_nonneg→PZ,range_mono→P0,sum_equiv→P9,le_max'→xk,le_sup→xl,coe_subset→xv,sum_le_sum_of_subset_of_nonneg→xN,sum_product→xO,sum_range_succ→xU,sum_range_reflect→xV,sum_sigma→xW,sum_div→x3,prod_ne_zero_iff→x5,single_le_sum→x7,coe_image→Xk,max'_mem→Xs,mem_union→Xu,coe_singleton→Xy,coe_insert→XU,subset_insert→XV,sum_attach→XY,image_subset_image→X4
open Finset.HasAntidiagonal renaming antidiagonal→kh,mem_antidiagonal→kt
open Finsupp renaming single→ke,single_eq_of_ne→kl,mem_support_iff→ks,sum_single_index→kE,notMem_support_iff→kI,single_eq_same→kT,single_add→k0,add_apply→k1,sum_sum_index→Kb,sum→Ki,sum_add→KW,sum_add_index'→pb,weight_apply→pk,mem_span_iff_linearCombination→pr,linearCombination_apply→ps,sum_single→pG,tsub_apply→PU,finset_sum_apply→xj,sum_mapRange_index→xn,ext→Xn,support_nonempty_iff→Xr,sum_comm→Xv,sum_mul→Xw,mul_sum→Xx,mapRange_single→Xz
open Function renaming Surjective→Kh,Injective→Ko,Bijective→pS,comp_apply→PQ
open Ideal renaming span→kY,subset_span→k5,one_eq_top→Kj,mul_mem_left→pe,pow_le_pow_right→Pv,mul_mem_mul→PW,span_mono→xG,span_le→XC,mul_top→XD,pow_mem_pow→yd
open Ideal.Quotient renaming mk→kA,eq_zero_iff_mem→Ks,eq→PI,lift→xC,mk_surjective→YJ
open Int renaming cast_one→pH,negSucc→Xo,negSucc_eq→Xp
open LinearMap renaming ker→ki,range→ko,mem_ker→kH,ext→K5,range_eq_top→K8,coe_mk→pR,mkContinuous→Pk,neg_apply→xM,comp_apply→x1,finrank_range_add_finrank_ker→x2,injective_iff_surjective_of_finrank_eq_finrank→Xc,finrank_le_finrank_of_injective→Xd
open Matrix renaming cons_val_zero→p8,cons_val_one→p9,cons_val_two→Pa,vecHead→PO,vecTail→PP,vandermonde→P5,mulVec→x4
open Module renaming finrank→kq,Finite→kr,End→px,finrank_fin_fun→xZ
open MulOpposite renaming op→kc,unop_injective→kG,unop→Kq,op_add→KT,op_mul→pv,unop_op→pM,unop_mul→p0,unop_neg→xL,opAddEquiv→XN,instRing→XZ,op_zero→ye,op_one→yf,unop_one→yg
open MvPolynomial renaming X→kn,coeff→k3,isHomogeneous_X→Kl,X_ne_zero→KF,monomial→pj,coeff_monomial→pw,isHomogeneous_C→py,C→pN,aeval→PS,mem_support_iff→PT,coeff_sum→xx,coeff_add→xy,coeff_zero→xz,coeff_X→xD,aeval_monomial→X5,algebraMap_eq→X6,algHom_ext→X7,coeff_sub→YP,coeff_mul→YQ,notMem_support_iff→YU,coeff_C→bl,induction_on'→bm,monomial_eq→bn,C_mul_monomial→bq,monomial_mul→br,as_sum→bs,isHomogeneous_one→bw
open Nat renaming cast_ne_zero→kF,factorial_ne_zero→kM,choose→kR,find→kS,find_spec→Kz,zero_le→KD,find_min→KG,choose_mul_factorial_mul_factorial→KK,succ_ne_zero→KN,add_sub_cancel→KO,not_lt_zero→K6,sub_self→pa,le_succ→pl,succ_pos→pn,lt_succ_self→po,sInf_le→pq,le_of_lt_succ→pA,sInf_mem→pE,strongRecOn→pU,sub_zero→pV,choose_zero_right→Ph,pos_of_ne_zero→Pm,le_add_right→Pq,choose_pos→PX,factorial_succ→PY,choose_succ_succ→P3,cast_one→P7,choose_one_right→P8,even_or_odd→xf,add_mod→xg,mul_mod→xh,le_zero→xI,succ_le_succ→xP,cast_mul→xR,cast_nonneg→xS,find_min'→x6,add_le_add_right→Xb,lt_irrefl→Xl,pow_mod→Xm,add_zero→XB,sSup_mem→X1
open OreLocalization renaming ind→Kr,numeratorHom_apply→PD,oreDenom→PE,ore_eq→PF,mul_inv→PG,universalMulHom→PH,numeratorHom→xt,zero_oreDiv'→xu,oreDiv_add_oreDiv→XP,oreDiv_eq_iff→XQ,oreDiv_mul_oreDiv→XR,oreNum→XT,OreSet→YH,oreDiv_mul_char→YI
open Pi renaming single→kp,smul_apply→Kn,add_apply→KC,zero_apply→KU,sub_apply→K7,one_apply→p4,single_eq_of_ne→Pr
open Polynomial renaming C→kf,X→kg,map→pg,coeff_add→pI,coeff_mul→pJ,coeff_monomial→pK,coeff_C→pL,coeff_mul_X_zero→Pw,coeff_mul_X→Px,coeff_C_zero→Py,map_map→Pz,map_id→PA,map_add→PB,C_mul_X_pow_eq_monomial→PC,monomial→xo,coeff_one→xp,coeff_neg→xq,coeff_X_mul_zero→XE,coeff_X_mul→XF,map_mul→XG,C_injective→XJ,induction_on'→XK,map_monomial→XL,coeff_one_zero→XO
open PowerSeries renaming coeff→ka,X→kj,C→ku,coeff_mul→k6,ext→Kc,coeff_mk→Kt,coeff_X_pow_mul'→KH,mk→KM,coeff_succ_X_mul→pz,coeff_X→pO,coeff_C→Pj,coeff_zero_X_mul→PM,coeff_C_mul→P2,coeff_zero_one→xB,coeff_one→xQ,coeff_mul_C→xX,coeff_X_pow→Xe,constantCoeff→Xg,coeff_zero_C→XW,coeff_one_X→XX
open Quotient renaming out→Kk,out_eq→K3,lift→X3
open Real renaming sqrt→kX,norm_of_nonneg→KI,exp→pm,pi→pC,summable_pow_div_factorial→P1,sq_sqrt→xi
open Ring renaming jacobson→Pc
open RingHom renaming id_apply→KQ,id→pu,ker→PJ,coe_mk→Xq
open Set renaming range→Kp,mem_insert_iff→Kw,mem_singleton_iff→Kx,univ→P6,mem_setOf_eq→XH,union_empty→XI,image_mono→X2
open Subalgebra renaming coe_neg→Pb,coe_add→xJ,coe_zero→xK
open Submodule renaming span→kC,span_induction→kP,subset_span→kQ,add_mem→kW,smul_mem→k9,sum_mem→Ka,pow_one→Kd,pow_zero→Kf,mul_mem_mul→KE,mkQ→KS,pow_succ→KZ,mul_induction_on→K0,mem_bot→pc,smul_mem_smul→pf,smul_induction_on→ph,zero_mem→pD,mkQ_apply→pF,map→pW,liftQ→pX,mul_le→p3,span_le→Pt,span_mono→xe,mem_sup→xw,finrank_mono→xE,eq_of_le_of_finrank_eq→xF,mem_iInf→xH,mem_span_singleton→x0,quotEquivOfEq→x9,mapQ→Xa,hasQuotient→Xh,mem_map_of_mem→Xi,map_span→Xj,finrank_le→X0,mem_sup_left→X8,mem_sup_right→X9
open Submodule.Quotient renaming mk_eq_zero→kK,mk→kO,mk_surjective→k4,eq→Ku,mk_sub→xd,mk_add→Xf,mk_zero→yV,mk_smul→y7
open Subring renaming subset_closure→kJ,closure→KX,closure_le→KY,mul_mem→pt,closure_induction→Pu,add_mem→xr,neg_mem→xs,closure_mono→XM
open Subtype renaming ext→kb,val→ky,ext_iff→yc
open Units renaming inv_mul→K1,mul_inv→K2,ext→XS
open scoped BigOperators
open PowerSeries
def jg (f:PowerSeries ℂ) (n:ℕ):ℂ :=
 ka (n+1) f / (n.factorial:ℂ)
lemma vX (f g:PowerSeries ℂ) (n:ℕ) :
 jg (f+g) n=jg f n+jg g n:=by
 simp [jg,add_div]
lemma Qx (f:PowerSeries ℂ) (n:ℕ) :
 jg (-f) n=-jg f n:=by
 simp [jg,neg_div]
lemma vY (c:ℂ) (f:PowerSeries ℂ) (n:ℕ) :
 jg (c • f) n=c*jg f n:=by
 simp [jg,mul_div_assoc]
lemma Wd (c:ℂ) (n:ℕ):jg (ku c) n=0:=by
 simp [jg]
lemma We (n:ℕ):jg kj n=if n=0 then 1 else 0:=by
 cases n with
 | zero=>simp [jg]
 | succ k=>simp [jg,pO]
def jN (u v:ℕ → ℂ):ℕ → ℂ
 | 0=>0
 | n+1 =>
  ∑ p ∈ kh n,
   ((p.1.factorial*p.2.factorial:ℕ):ℂ) / ((n+1).factorial:ℂ)*u p.1*v p.2
def InE (r:ℝ) (u:ℕ → ℂ):Prop :=
 Summable (fun n:ℕ=>‖u n‖*r^n)
def q7 (r:ℝ) (u:ℕ → ℂ):ℝ :=
 ∑' n:ℕ,‖u n‖*r^n
lemma wt {r:ℝ} (hr:0 ≤ r) (u:ℕ → ℂ):0 ≤ q7 r u :=
 tsum_nonneg (fun n=>mul_nonneg (norm_nonneg _) (pow_nonneg hr n))
lemma Jt {i j:ℕ} :
 ((i.factorial*j.factorial:ℕ):ℝ) / ((i+j+1).factorial:ℝ) ≤ 1 / ((j+1:ℕ):ℝ):=by
 have hpos:(0:ℝ) < ((i+j+1).factorial:ℝ):=by positivity
 have hjpos:(0:ℝ) < ((j+1:ℕ):ℝ):=by positivity
 rw [div_le_div_iff₀ hpos hjpos,one_mul]
 have hnat:i.factorial*j.factorial*(j+1) ≤ (i+j+1).factorial:=by
  have hch:1 ≤ kR (i+j+1) i:=PX (by omega)
  have hfac:=KK (show i ≤ i+j+1 by omega)
  have heq:i+j+1 - i=j+1:=by omega
  rw [heq] at hfac
  calc
   i.factorial*j.factorial*(j+1)
    = i.factorial*(j+1).factorial:=by rw [PY];ring
   _ = 1*i.factorial*(j+1).factorial:=by ring
   _ ≤ kR (i+j+1) i*i.factorial*(j+1).factorial:=by gcongr
   _ = (i+j+1).factorial:=hfac
 exact_mod_cast hnat
lemma qe {a b:ℕ → ℝ} (ha0:∀ n,0 ≤ a n) (hb0:∀ n,0 ≤ b n)
 (ha:Summable a) (hb:Summable b) :
 Summable (fun n=>∑ p ∈ kh n,a p.1*b p.2) ∧
  (∑' n,∑ p ∈ kh n,a p.1*b p.2) ≤ (∑' n,a n)*(∑' n,b n):=by
 have hle:∀ N:ℕ,∑ n ∈ kk N,∑ p ∈ kh n,a p.1*b p.2 ≤
  (∑' n,a n)*(∑' n,b n):=by
  intro N
  have hdisj:Set.PairwiseDisjoint (kk N:Set ℕ) kh:=by
   intro i _ j _ hij
   change Disjoint (kh i) (kh j)
   rw [Finset.disjoint_left]
   intro p hpi hpj
   exact hij ((kt.mp hpi).symm.trans (kt.mp hpj))
  have hsub:(kk N).biUnion kh ⊆ kk N ×ˢ kk N:=by
   intro p hp
   obtain ⟨n,hn,hpn⟩:=pP.mp hp
   have h1:=kL.mp hn
   have h2:=kt.mp hpn
   exact KL.mpr ⟨kL.mpr (by omega),kL.mpr (by omega)⟩
  calc
   ∑ n ∈ kk N,∑ p ∈ kh n,a p.1*b p.2
    = ∑ p ∈ (kk N).biUnion kh,a p.1*b p.2 :=
     (Finset.sum_biUnion hdisj).symm
   _ ≤ ∑ p ∈ kk N ×ˢ kk N,a p.1*b p.2 :=
    xN hsub fun p _ _=>mul_nonneg (ha0 _) (hb0 _)
   _ = (∑ i ∈ kk N,a i)*(∑ j ∈ kk N,b j):=by
    rw [xO,kv]
    refine kd rfl fun i _=>by rw [kB]
   _ ≤ (∑' n,a n)*(∑' n,b n) :=
    mul_le_mul (ha.sum_le_tsum _ fun _ _=>ha0 _) (hb.sum_le_tsum _ fun _ _=>hb0 _)
     (PZ fun _ _=>hb0 _) (tsum_nonneg ha0)
 have hs:=summable_of_sum_range_le (fun n=>PZ fun _ _=>mul_nonneg (ha0 _) (hb0 _)) hle
 exact ⟨hs,hs.tsum_le_of_sum_range_le hle⟩
lemma jX {r:ℝ} (hr:0 < r) {v h:ℕ → ℂ} {N:ℕ}
 (hv:InE r v) (hh:InE r h) (hvan:∀ k < N,h k=0) :
 InE r (jN v h) ∧ q7 r (jN v h) ≤ (r / (N+1:ℝ))*q7 r v*q7 r h:=by
 have hbound:∀ n:ℕ,‖jN v h (n+1)‖*r^(n+1) ≤
  (r / (N+1:ℝ))*∑ p ∈ kh n,
   (‖v p.1‖*r^p.1)*(‖h p.2‖*r^p.2):=by
  intro n
  calc
   ‖jN v h (n+1)‖*r^(n+1)
    ≤ (∑ p ∈ kh n,
     ‖((p.1.factorial*p.2.factorial:ℕ):ℂ) / ((n+1).factorial:ℂ)*v p.1*h p.2‖)
     * r^(n+1) :=
     mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hr.le _)
   _ = ∑ p ∈ kh n,
    (((p.1.factorial*p.2.factorial:ℕ):ℝ) / ((n+1).factorial:ℝ)) *
     (‖v p.1‖*‖h p.2‖*r^(n+1)):=by
    rw [kv]
    refine kd rfl fun p _=>?_
    simp only [norm_mul,norm_div,Pd];ring
   _ ≤ ∑ p ∈ kh n,
    (1 / ((N+1:ℕ):ℝ))*(‖v p.1‖*‖h p.2‖*r^(n+1)):=by
    refine Ky fun p hp=>?_
    have hsum:p.1+p.2=n:=kt.mp hp
    by_cases hj:p.2 < N
    · rw [hvan p.2 hj];simp
    · have hge:N ≤ p.2:=Nat.le_of_not_lt hj
      have h1:((p.1.factorial*p.2.factorial:ℕ):ℝ) / ((n+1).factorial:ℝ)
       ≤ 1 / ((p.2+1:ℕ):ℝ):=by
       rw [← hsum];exact Jt
      have h2:(1:ℝ) / ((p.2+1:ℕ):ℝ) ≤ 1 / ((N+1:ℕ):ℝ) :=
       one_div_le_one_div_of_le (Nat.cast_pos.mpr (pn N))
        (Nat.cast_le.mpr (xP hge))
      exact mul_le_mul_of_nonneg_right (h1.trans h2)
       (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (pow_nonneg hr.le _))
   _ = (r / (N+1:ℝ))*∑ p ∈ kh n,
    (‖v p.1‖*r^p.1)*(‖h p.2‖*r^p.2):=by
    rw [kB]
    refine kd rfl fun p hp=>?_
    have hsum:p.1+p.2=n:=kt.mp hp
    have hrpow:r^(n+1)=r*r^p.1*r^p.2:=by
     rw [← hsum,pow_succ,pow_add];ring
    rw [hrpow];push_cast;ring
 have ⟨hcauchy,htsum_le⟩:=qe
  (fun _=>mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _))
  (fun _=>mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _)) hv hh
 have hs_shift:Summable (fun n:ℕ=>‖jN v h (n+1)‖*r^(n+1)) :=
  (hcauchy.mul_left (r / (N+1:ℝ))).of_nonneg_of_le
   (fun _=>mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _)) hbound
 have hs:InE r (jN v h):=by
  rw [InE,← summable_nat_add_iff 1];exact hs_shift
 refine ⟨hs,?_⟩
 rw [q7,hs.tsum_eq_zero_add]
 simp only [jN,norm_zero,zero_mul,zero_add]
 calc
  ∑' n:ℕ,‖jN v h (n+1)‖*r^(n+1)
   ≤ ∑' n:ℕ,(r / (N+1:ℝ))*∑ p ∈ kh n,
    (‖v p.1‖*r^p.1)*(‖h p.2‖*r^p.2) :=
    hs_shift.tsum_le_tsum hbound (hcauchy.mul_left _)
  _ = (r / (N+1:ℝ))*∑' n:ℕ,∑ p ∈ kh n,
   (‖v p.1‖*r^p.1)*(‖h p.2‖*r^p.2):=tsum_mul_left
  _ ≤ (r / (N+1:ℝ))*(q7 r v*q7 r h) :=
   mul_le_mul_of_nonneg_left htsum_le (div_nonneg hr.le (by positivity))
  _ = (r / (N+1:ℝ))*q7 r v*q7 r h:=by ring
lemma wq (f g:PowerSeries ℂ) (n:ℕ) :
 jg (f*g) n =
  ka 0 f*jg g n +
  ka 0 g*jg f n +
  jN (jg f) (jg g) n:=by
 unfold jg
 rw [k6]
 have hsplit:∑ p ∈ kh (n+1),
  ka p.1 f*ka p.2 g =
  ka 0 f*ka (n+1) g +
  ka 0 g*ka (n+1) f +
  (match n with
   | 0=>0
   | m+1=>∑ p ∈ kh m,
    ka (p.1+1) f*ka (p.2+1) g):=by
  cases n with
  | zero =>
   rw [Finset.Nat.sum_antidiagonal_succ]
   simp;ring
  | succ m =>
   rw [Finset.Nat.sum_antidiagonal_succ,Finset.Nat.sum_antidiagonal_succ']
   ring
 rw [hsplit]
 cases n with
 | zero =>
  simp [jN]
 | succ m =>
  simp only [jN,add_div]
  congr 1
  · congr 1 <;> ring
  · rw [div_eq_mul_inv,kv]
    refine kd rfl fun p _=>?_
    have hf1:(p.1.factorial:ℂ) ≠ 0:=kF.mpr (kM _)
    have hf2:(p.2.factorial:ℂ) ≠ 0:=kF.mpr (kM _)
    push_cast
    field_simp [hf1,hf2]
def inB (f:PowerSeries ℂ):Prop :=
 ∀ r:ℝ,0 < r → r < 1 → InE r (jg f)
lemma Wy:inB 0:=by
 intro r _ _
 have:jg 0=0:=by ext n;simp [jg]
 rw [this];exact summable_zero.congr (fun n=>by simp)
lemma Wl:inB 1:=by
 intro r _ _
 have:jg 1=0:=by ext n;simp [jg,xQ]
 rw [this];exact summable_zero.congr (fun n=>by simp)
lemma V3 (c:ℂ):inB (ku c):=by
 intro r _ _
 have:jg (ku c)=0:=by ext n;exact Wd c n
 rw [this];exact summable_zero.congr (fun n=>by simp)
lemma WE:inB kj:=by
 intro r _ _
 have h:(fun n:ℕ=>‖jg kj n‖*r^n) =
  fun n:ℕ=>if n=0 then (1:ℝ) else 0:=by
  ext n;rw [We];by_cases h0:n=0 <;> simp [h0]
 rw [InE,h]
 exact summable_of_ne_finset_zero (s:={0}) (fun n hn=>by simp [Finset.mem_singleton.not.mp hn])
lemma V2 {f g:PowerSeries ℂ} (hf:inB f) (hg:inB g):inB (f+g):=by
 intro r hr0 hr1
 exact ((hf r hr0 hr1).add (hg r hr0 hr1)).of_nonneg_of_le (fun _=>by positivity) fun n=>by
  rw [vX]
  calc
   ‖jg f n+jg g n‖*r^n
    ≤ (‖jg f n‖+‖jg g n‖)*r^n:=by gcongr;exact norm_add_le _ _
   _ = ‖jg f n‖*r^n+‖jg g n‖*r^n:=add_mul _ _ _
lemma Wt {f:PowerSeries ℂ} (hf:inB f):inB (-f):=by
 intro r hr0 hr1
 exact (hf r hr0 hr1).congr fun n=>by simp [Qx]
lemma Wv (c:ℂ) {f:PowerSeries ℂ} (hf:inB f):inB (c • f):=by
 intro r hr0 hr1
 exact ((hf r hr0 hr1).mul_left ‖c‖).congr fun n=>by simp [vY,mul_assoc]
lemma zg {f g:PowerSeries ℂ} (hf:inB f) (hg:inB g):inB (f*g):=by
 intro r hr0 hr1
 have h1:InE r (fun n=>ka 0 f*jg g n) :=
  ((hg r hr0 hr1).mul_left ‖ka 0 f‖).congr fun n=>by simp [mul_assoc]
 have h2:InE r (fun n=>ka 0 g*jg f n) :=
  ((hf r hr0 hr1).mul_left ‖ka 0 g‖).congr fun n=>by simp [mul_assoc]
 have h3:InE r (jN (jg f) (jg g)) :=
  (jX hr0 (hf r hr0 hr1) (hg r hr0 hr1) (fun _ hk=>absurd hk (K6 _))).1
 have hsum:=(h1.add h2).add h3
 refine hsum.of_nonneg_of_le (fun _=>by positivity) fun n=>?_
 rw [wq]
 calc
  ‖ka 0 f*jg g n+ka 0 g*jg f n +
   jN (jg f) (jg g) n‖*r^n
   ≤ (‖ka 0 f*jg g n‖+‖ka 0 g*jg f n‖ +
    ‖jN (jg f) (jg g) n‖)*r^n:=by
    gcongr
    have:=norm_add_le (ka 0 f*jg g n+ka 0 g*jg f n)
     (jN (jg f) (jg g) n)
    have:=norm_add_le (ka 0 f*jg g n) (ka 0 g*jg f n)
    linarith
  _ = _:=by ring
def VN:Subalgebra ℂ (PowerSeries ℂ) where
 carrier:={f | inB f}
 mul_mem':=zg
 one_mem':=Wl
 add_mem':=V2
 zero_mem':=Wy
 algebraMap_mem' c:=V3 c
abbrev B:=VN
lemma zh:kj ∈ B:=WE
def QF (f:PowerSeries ℂ):PowerSeries ℂ :=
 KM fun n=>ka (n+1) f
lemma wK (f:PowerSeries ℂ) (n:ℕ) :
 ka n (QF f)=ka (n+1) f :=
 Kt n _
lemma wN {f:PowerSeries ℂ} (h0:ka 0 f=0) :
 kj*QF f=f:=by
 ext n
 cases n with
 | zero=>simp [h0]
 | succ k=>simp [wK,pz]
lemma Qg {f:PowerSeries ℂ} (hf:inB f):inB (QF f):=by
 intro r hr0 hr1
 set s:=(r+1) / 2 with hs_def
 have hrs:r < s:=by linarith
 have hs0:0 < s:=by linarith
 have hs1:s < 1:=by linarith
 have hfs:=hf s hs0 hs1
 have hq_pos:0 < r / s:=div_pos hr0 hs0
 have hq_lt:r / s < 1:=(div_lt_one hs0).mpr hrs
 have hlim:Pe (fun n:ℕ=>((n+1:ℕ):ℝ)*(r / s)^n) Pf (nhds 0):=by
  have h1:=tendsto_pow_const_div_const_pow_of_one_lt 1 (show (1:ℝ) < s / r from (one_lt_div hr0).mpr hrs)
  have h2:∀ n:ℕ,((n+1:ℕ):ℝ)*(r / s)^n =
   ((n:ℝ) / (s / r)^n)+(r / s)^n:=by
   intro n
   have hsr:(s / r)^n=((r / s)^n)⁻¹:=by rw [← inv_pow,inv_div]
   rw [hsr,div_inv_eq_mul];push_cast;ring
  have h3:Pe (fun n:ℕ=>(r / s)^n) Pf (nhds 0) :=
   tendsto_pow_atTop_nhds_zero_of_lt_one hq_pos.le hq_lt
  have h13:Pe (fun n:ℕ=>(n:ℝ) / (s / r)^n+(r / s)^n) Pf (nhds 0):=by
   simpa using h1.add h3
  exact h13.congr fun n=>(h2 n).symm
 obtain ⟨M,hM⟩:=hlim.bddAbove_range
 have hshift:Summable (fun n:ℕ=>‖jg f (n+1)‖*s^(n+1)) :=
  (summable_nat_add_iff 1).mpr hfs
 have hmaj:Summable (fun n:ℕ=>(M / s)*(‖jg f (n+1)‖*s^(n+1))) :=
  hshift.mul_left (M / s)
 refine hmaj.of_nonneg_of_le (fun _=>by positivity) fun n=>?_
 have hbor:jg (QF f) n=((n+1:ℕ):ℂ)*jg f (n+1):=by
  simp only [jg,wK,PY,xR]
  have h1:((n+1:ℕ):ℂ) ≠ 0:=kF.mpr (KN _)
  have h2:(n.factorial:ℂ) ≠ 0:=kF.mpr (kM _)
  field_simp [h1,h2]
 rw [hbor,norm_mul,Pd]
 have hratio:((n+1:ℕ):ℝ)*(r / s)^n ≤ M:=hM ⟨n,rfl⟩
 have hpow:r^n=(r / s)^n*(s^(n+1) / s):=by
  have:s^(n+1) / s=s^n:=by rw [pow_succ];field_simp [hs0.ne']
  rw [this,div_pow];field_simp [hs0.ne']
 rw [hpow]
 calc
  ((n+1:ℕ):ℝ)*‖jg f (n+1)‖*((r / s)^n*(s^(n+1) / s))
   = (((n+1:ℕ):ℝ)*(r / s)^n) / s*(‖jg f (n+1)‖*s^(n+1)):=by ring
  _ ≤ M / s*(‖jg f (n+1)‖*s^(n+1)):=by
   gcongr
def vh (h:ℕ → ℂ):ℕ → (ℕ → ℂ)
 | 0=>h
 | k+1=>jN h (vh h k)
lemma Ve (h:ℕ → ℂ):∀ k m:ℕ,m < k → vh h k m=0:=by
 intro k
 induction k with
 | zero=>intro m hm;omega
 | succ k ih =>
  intro m hm
  cases m with
  | zero=>simp [vh,jN]
  | succ m =>
   simp only [vh,jN]
   refine kw fun p hp=>?_
   have hp2:p.2 < k:=by have:=kt.mp hp;omega
   simp [ih p.2 hp2]
lemma Jz {r:ℝ} (hr:0 < r) {h:ℕ → ℂ} (hh:InE r h) :
 ∀ k:ℕ,InE r (vh h k) ∧
  q7 r (vh h k) ≤ r^k*(q7 r h)^(k+1) / (k.factorial:ℝ):=by
 intro k
 induction k with
 | zero =>
  refine ⟨hh,?_⟩
  simp [vh]
 | succ k ih =>
  have hvan:=Ve h k
  have ⟨hin,hle⟩:=jX hr hh ih.1 hvan
  refine ⟨hin,?_⟩
  calc
   q7 r (jN h (vh h k))
    ≤ (r / (k+1:ℝ))*q7 r h*q7 r (vh h k):=hle
   _ ≤ (r / (k+1:ℝ))*q7 r h*(r^k*q7 r h^(k+1) / (k.factorial:ℝ)):=by
    gcongr
    exact mul_nonneg (div_nonneg hr.le (by positivity)) (wt hr.le h)
    exact ih.2
   _ = r^(k+1)*q7 r h^(k+2) / ((k+1).factorial:ℝ):=by
    rw [PY,xR];push_cast
    have h1:(k:ℝ)+1 ≠ 0:=by positivity
    have h2:(k.factorial:ℝ) ≠ 0:=by positivity
    field_simp [h1,h2];ring
lemma q9 {f:PowerSeries ℂ} (h0:ka 0 f=0) :
 ∀ k j:ℕ,j < k → ka j (f^k)=0:=by
 intro k
 induction k with
 | zero=>intro j hj;omega
 | succ k ih =>
  intro j hj
  rw [pow_succ,k6]
  refine kw fun p hp=>?_
  have hsum:=kt.mp hp
  by_cases hp2:p.2=0
  · rw [hp2,h0,mul_zero]
  · rw [ih p.1 (by omega),zero_mul]
lemma vB {f:PowerSeries ℂ} (hf:inB f) (h0:ka 0 f=0) :
 ∃ g:PowerSeries ℂ,inB g ∧ (1 - f)*g=1 ∧ g*(1 - f)=1:=by
 let g:PowerSeries ℂ:=KM fun n =>
  ∑ k ∈ kk (n+1),ka n (f^k)
 have htrunc:∀ (N m:ℕ),m ≤ N →
  ka m g=ka m (∑ k ∈ kk (N+1),f^k):=by
  intro N m hm
  rw [Kt,map_sum]
  have hsub:kk (m+1) ⊆ kk (N+1) :=
   P0 (xP hm)
  refine Km hsub fun k _ hnot=>?_
  exact q9 h0 k m (by have:=Finset.mem_range.not.mp hnot;omega)
 have hmul:(1 - f)*g=1:=by
  ext n
  have h1:ka n ((1 - f)*g) =
   ka n ((1 - f)*∑ k ∈ kk (n+1),f^k):=by
   rw [k6,k6]
   refine kd rfl fun p hp=>?_
   have hsum:=kt.mp hp
   rw [htrunc n p.2 (by omega)]
  have hgeom:(1 - f)*∑ k ∈ kk (n+1),f^k=1 - f^(n+1):=by
   have:=mul_geom_sum f (n+1)
   linear_combination -this
  rw [h1,hgeom,map_sub,q9 h0 (n+1) n (po n),sub_zero]
 have hfp_bor:∀ k:ℕ,jg (f^(k+1))=vh (jg f) k:=by
  intro k
  induction k with
  | zero=>simp [vh]
  | succ k ih =>
   ext n
   rw [pow_succ',wq,h0,zero_mul,zero_add]
   have hfk0:ka 0 (f^(k+1))=0 :=
    q9 h0 (k+1) 0 (pn k)
   rw [hfk0,zero_mul,zero_add,ih];rfl
 have hbor_g:∀ n:ℕ,jg g n=∑ k ∈ kk (n+1),vh (jg f) k n:=by
  intro n
  simp only [jg]
  rw [show ka (n+1) g=∑ k ∈ kk (n+2),ka (n+1) (f^k) from
   Kt (n+1) _]
  rw [pp]
  simp only [pow_zero,xQ,KN,↓reduceIte,add_zero,div_eq_mul_inv,
   kv]
  refine kd rfl fun k _=>?_
  have:=congr_fun (hfp_bor k) n
  simpa [jg,div_eq_mul_inv] using this
 have hinB_g:inB g:=by
  intro r hr0 _
  set A:=q7 r (jg f)
  have hcp:=Jz hr0 (hf r hr0 ‹_›)
  have hsum_k:Summable (fun k:ℕ=>r^k*A^(k+1) / (k.factorial:ℝ)) :=
   ((P1 (r*A)).mul_left A).congr fun k=>by
    rw [mul_pow,pow_succ];ring
  have hle:∀ N:ℕ,∑ n ∈ kk N,‖jg g n‖*r^n ≤
   ∑' k:ℕ,r^k*A^(k+1) / (k.factorial:ℝ):=by
   intro N
   calc
    ∑ n ∈ kk N,‖jg g n‖*r^n
     ≤ ∑ n ∈ kk N,∑ k ∈ kk N,‖vh (jg f) k n‖*r^n:=by
      refine Ky fun n hn=>?_
      have hlt:n < N:=kL.mp hn
      rw [hbor_g n]
      calc
       ‖∑ k ∈ kk (n+1),vh (jg f) k n‖*r^n
        ≤ (∑ k ∈ kk (n+1),‖vh (jg f) k n‖)*r^n :=
         mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hr0.le _)
       _ = ∑ k ∈ kk (n+1),‖vh (jg f) k n‖*r^n :=
        kv _ _ _
       _ ≤ ∑ k ∈ kk N,‖vh (jg f) k n‖*r^n :=
        xN (P0 (by omega))
         fun _ _ _=>mul_nonneg (norm_nonneg _) (pow_nonneg hr0.le _)
    _ = ∑ k ∈ kk N,∑ n ∈ kk N,‖vh (jg f) k n‖*r^n :=
     Kg
    _ ≤ ∑ k ∈ kk N,r^k*A^(k+1) / (k.factorial:ℝ) :=
     Ky fun k _ =>
      ((hcp k).1.sum_le_tsum _ fun _ _=>mul_nonneg (norm_nonneg _) (pow_nonneg hr0.le _)).trans (hcp k).2
    _ ≤ ∑' k:ℕ,r^k*A^(k+1) / (k.factorial:ℝ) :=
     hsum_k.sum_le_tsum _ fun k _ =>
      div_nonneg (mul_nonneg (pow_nonneg hr0.le _) (pow_nonneg (wt hr0.le _) _))
       (xS _)
  exact summable_of_sum_range_le (fun _=>mul_nonneg (norm_nonneg _) (pow_nonneg hr0.le _)) hle
 exact ⟨g,hinB_g,hmul,by rw [mul_comm];exact hmul⟩
lemma qZ {f:PowerSeries ℂ} (hf:inB f) :
 ∀ n:ℕ,(∀ k < n,ka k f=0) → ∃ g:PowerSeries ℂ,inB g ∧ f=kj^n*g:=by
 intro n
 induction n generalizing f with
 | zero=>intro _;exact ⟨f,hf,by simp⟩
 | succ n ih =>
  intro hvan
  have h0:ka 0 f=0:=hvan 0 (pn _)
  have hdt_van:∀ k < n,ka k (QF f)=0:=by
   intro k hk;rw [wK];exact hvan (k+1) (Nat.succ_lt_succ hk)
  obtain ⟨g,hg,hfg⟩:=ih (Qg hf) hdt_van
  refine ⟨g,hg,?_⟩
  rw [pow_succ',mul_assoc,← hfg,wN h0]
lemma v0 {f:B} (hf:f ≠ 0) :
 ∃ (n:ℕ) (u:Bˣ),f=(⟨kj,zh⟩:B)^n*(u:B):=by
 have hf_ne:(f:PowerSeries ℂ) ≠ 0:=fun h=>hf (kb h)
 have hex:∃ n:ℕ,ka n (f:PowerSeries ℂ) ≠ 0:=by
  by_contra hall
  push Not at hall
  exact hf_ne (Kc hall)
 classical
 obtain ⟨n,hn_ne,hvan⟩:∃ n:ℕ,ka n (f:PowerSeries ℂ) ≠ 0 ∧
  ∀ k < n,ka k (f:PowerSeries ℂ)=0 :=
  ⟨kS hex,Kz hex,fun k hk=>not_not.mp (KG hex hk)⟩
 obtain ⟨g,hg,hfg⟩:=qZ f.2 n hvan
 have h1:ka n (kj^n*g)=ka 0 g:=by
  rw [KH g n n];simp
 have hg0:ka 0 g=ka n (f:PowerSeries ℂ):=by
  rw [← h1,← hfg]
 have hc_ne:ka 0 g ≠ 0:=by rwa [hg0]
 have hunit_g:IsUnit (⟨g,hg⟩:B):=by
  let c:ℂ:=ka 0 g
  let h:PowerSeries ℂ:=1+-(ku c⁻¹*g)
  have hh_inB:inB h:=V2 Wl (Wt (zg (V3 c⁻¹) hg))
  have hh0:ka 0 h=0:=by
   have h1:ka 0 h=1+-(c⁻¹*c):=by
    simp [h,c,P2]
   rw [h1,inv_mul_cancel₀ hc_ne,add_neg_cancel]
  obtain ⟨w,hw,hmul1,_⟩:=vB hh_inB hh0
  have hmul_cg:(ku c⁻¹*g)*w=1:=by
   have h1mh:1 - h=ku c⁻¹*g:=by
    simp only [h];abel
   rwa [← h1mh]
  have hgw:g*(ku c⁻¹*w)=1:=by
   rw [← mul_assoc,mul_comm g (ku c⁻¹),hmul_cg]
  refine ⟨⟨⟨g,hg⟩,⟨ku c⁻¹*w,zg (V3 c⁻¹) hw⟩,?_,?_⟩,rfl⟩
  · exact kb hgw
  · exact kb (by rw [mul_comm];exact hgw)
 obtain ⟨u,hu⟩:=hunit_g
 refine ⟨n,u,kb ?_⟩
 rw [hu]
 change (f:PowerSeries ℂ)=kj^n*g
 exact hfg
def jl (c:ℂ) (f:PowerSeries ℂ):PowerSeries ℂ :=
 KM fun m =>
  if m=0 then ka 0 f
  else ∑ j ∈ kk m,((m - 1).choose j:ℂ)*c^j*ka (m - j) f
lemma jk (c:ℂ) (f:PowerSeries ℂ) :
 ka 0 (jl c f)=ka 0 f:=by
 simp [jl,Kt]
lemma ju (c:ℂ) (f:PowerSeries ℂ) (n:ℕ) :
 ka (n+1) (jl c f) =
  ∑ j ∈ kk (n+1),(n.choose j:ℂ)*c^j*ka (n+1 - j) f:=by
 simp [jl,Kt]
lemma jO (c:ℂ) (f:PowerSeries ℂ) (n:ℕ) :
 jg (jl c f) n =
  ∑ p ∈ kh n,c^p.1 / (p.1.factorial:ℂ)*jg f p.2:=by
 simp only [jg,ju,div_eq_mul_inv,kv]
 rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
  c^a*(a.factorial:ℂ)⁻¹*(ka (b+1) f*(b.factorial:ℂ)⁻¹))]
 refine kd rfl fun j hj=>?_
 have hle:j ≤ n:=pA (kL.mp hj)
 have hsub:n+1 - j=n - j+1:=by omega
 rw [hsub]
 have hfac:=KK hle
 have hf1:(j.factorial:ℂ) ≠ 0:=kF.mpr (kM _)
 have hf2:((n - j).factorial:ℂ) ≠ 0:=kF.mpr (kM _)
 have hfn:(n.factorial:ℂ) ≠ 0:=kF.mpr (kM _)
 have hch:(n.choose j:ℂ)=(n.factorial:ℂ) / ((j.factorial:ℂ)*((n - j).factorial:ℂ)):=by
  rw [eq_div_iff (mul_ne_zero hf1 hf2)]
  exact_mod_cast (by linarith [hfac]:n.choose j*(j.factorial*(n - j).factorial)=n.factorial)
 rw [hch]
 field_simp [hf1,hf2,hfn]
lemma JH (c:ℂ) {r:ℝ} (_hr:0 ≤ r) :
 InE r (fun n=>c^n / (n.factorial:ℂ)):=by
 refine (P1 (‖c‖*r)).congr fun n=>?_
 simp only [norm_div,norm_pow,Pd,mul_pow]
 ring
lemma vv {r:ℝ} (hr:0 ≤ r) {u v:ℕ → ℂ} (hu:InE r u) (hv:InE r v) :
 InE r (fun n=>∑ p ∈ kh n,u p.1*v p.2):=by
 have hcauchy:=(qe
  (fun _=>mul_nonneg (norm_nonneg _) (pow_nonneg hr _))
  (fun _=>mul_nonneg (norm_nonneg _) (pow_nonneg hr _)) hu hv).1
 refine hcauchy.of_nonneg_of_le (fun _=>mul_nonneg (norm_nonneg _) (pow_nonneg hr _)) fun n=>?_
 calc
  ‖∑ p ∈ kh n,u p.1*v p.2‖*r^n
   ≤ (∑ p ∈ kh n,‖u p.1*v p.2‖)*r^n :=
    mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hr _)
  _ = ∑ p ∈ kh n,(‖u p.1‖*r^p.1)*(‖v p.2‖*r^p.2):=by
   rw [kv]
   refine kd rfl fun p hp=>?_
   have hsum:p.1+p.2=n:=kt.mp hp
   rw [norm_mul,← hsum,pow_add];ring
lemma z0 (c:ℂ) {f:PowerSeries ℂ} (hf:inB f):inB (jl c f):=by
 intro r hr0 hr1
 have h:=vv hr0.le (JH c hr0.le) (hf r hr0 hr1)
 exact h.congr fun n=>by rw [jO]
lemma Ja (c:ℂ) (f g:PowerSeries ℂ) :
 jl c (f+g)=jl c f+jl c g:=by
 ext n;cases n with
 | zero =>
  rw [map_add,jk,jk,jk,map_add]
 | succ m=>simp [ju,mul_add,kD]
lemma q3 (f:PowerSeries ℂ):jl 0 f=f:=by
 ext n;cases n with
 | zero=>exact jk 0 f
 | succ m =>
  simp only [ju]
  rw [kx 0]
  · simp
  · intro j _ hj;simp [zero_pow hj]
  · intro h;simp at h
lemma v9 (c d:ℂ) (f:PowerSeries ℂ) :
 jl c (jl d f)=jl (c+d) f:=by
 ext n;cases n with
 | zero=>simp only [jk]
 | succ m =>
  apply mul_right_cancel₀ (inv_ne_zero (kF.mpr (kM m)))
  change jg (jl c (jl d f)) m=jg (jl (c+d) f) m
  rw [jO,jO]
  simp_rw [jO]
  have hexp_mul:∀ k:ℕ,
   ∑ p ∈ kh k,(c^p.1 / (p.1.factorial:ℂ))*(d^p.2 / (p.2.factorial:ℂ)) =
    (c+d)^k / (k.factorial:ℂ):=by
   intro k
   rw [add_pow,div_eq_mul_inv,kv,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b=>c^a / (a.factorial:ℂ)*(d^b / (b.factorial:ℂ)))]
   refine kd rfl fun j hj=>?_
   have hle:j ≤ k:=pA (kL.mp hj)
   have hfac:=KK hle
   have hf1:(j.factorial:ℂ) ≠ 0:=kF.mpr (kM _)
   have hf2:((k - j).factorial:ℂ) ≠ 0:=kF.mpr (kM _)
   have hfk:(k.factorial:ℂ) ≠ 0:=kF.mpr (kM _)
   have hch:(k.choose j:ℂ)=(k.factorial:ℂ) / ((j.factorial:ℂ)*((k - j).factorial:ℂ)):=by
    rw [eq_div_iff (mul_ne_zero hf1 hf2)]
    exact_mod_cast (by linarith [hfac]:k.choose j*(j.factorial*(k - j).factorial)=k.factorial)
   rw [hch];field_simp [hf1,hf2,hfk]
  have htriple:∀ F:ℕ → ℕ → ℕ → ℂ,
   ∑ p ∈ kh m,∑ q ∈ kh p.2,F p.1 q.1 q.2 =
   ∑ p ∈ kh m,∑ q ∈ kh p.1,F q.1 q.2 p.2:=by
   intro F
   rw [pQ,pQ]
   refine Pg (fun x _=>⟨(x.1.1+x.2.1,x.2.2),(x.1.1,x.2.1)⟩) ?_ ?_ ?_ ?_
   · intro ⟨⟨a,bc⟩,⟨b,c'⟩⟩ hx
     simp only [k7,kt] at hx ⊢
     exact ⟨by omega,trivial⟩
   · intro ⟨⟨a₁,bc₁⟩,⟨b₁,c₁⟩⟩ hx₁ ⟨⟨a₂,bc₂⟩,⟨b₂,c₂⟩⟩ hx₂ heq
     simp only [k7,kt] at hx₁ hx₂
     have ha:a₁=a₂:=congr_arg (fun z=>z.2.1) heq
     have hb:b₁=b₂:=congr_arg (fun z=>z.2.2) heq
     have hc:c₁=c₂:=congr_arg (fun z=>z.1.2) heq
     subst ha hb hc
     have hbc:bc₁=bc₂:=by omega
     subst hbc;rfl
   · intro ⟨⟨ab,c'⟩,⟨a,b⟩⟩ hy
     simp only [k7,kt] at hy
     refine ⟨⟨(a,b+c'),(b,c')⟩,?_,?_⟩
     · simp only [k7,kt];exact ⟨by omega,trivial⟩
     · refine Sigma.ext (Prod.ext ?_ rfl) (heq_of_eq rfl)
       exact hy.2
   · intro _ _;rfl
  have hstep1:∑ p ∈ kh m,c^p.1 / (p.1.factorial:ℂ) *
   ∑ q ∈ kh p.2,d^q.1 / (q.1.factorial:ℂ)*jg f q.2 =
   ∑ p ∈ kh m,∑ q ∈ kh p.2,
    (c^p.1 / (p.1.factorial:ℂ))*(d^q.1 / (q.1.factorial:ℂ))*jg f q.2 :=
   kd rfl fun p _=>by
    rw [kB]
    exact kd rfl fun q _=>(mul_assoc _ _ _).symm
  have hstep3:∑ p ∈ kh m,∑ q ∈ kh p.1,
   (c^q.1 / (q.1.factorial:ℂ))*(d^q.2 / (q.2.factorial:ℂ))*jg f p.2 =
   ∑ p ∈ kh m,
    (∑ q ∈ kh p.1,
     (c^q.1 / (q.1.factorial:ℂ))*(d^q.2 / (q.2.factorial:ℂ)))*jg f p.2 :=
   kd rfl fun p _=>(kv _ _ _).symm
  have hstep4:∑ p ∈ kh m,
   (∑ q ∈ kh p.1,
    (c^q.1 / (q.1.factorial:ℂ))*(d^q.2 / (q.2.factorial:ℂ)))*jg f p.2 =
   ∑ p ∈ kh m,(c+d)^p.1 / (p.1.factorial:ℂ)*jg f p.2 :=
   kd rfl fun p _=>by rw [hexp_mul p.1]
  exact hstep1.trans ((htriple fun a b c' =>
   (c^a / (a.factorial:ℂ))*(d^b / (b.factorial:ℂ))*jg f c').trans (hstep3.trans hstep4))
lemma Js (i j:ℕ):∀ k:ℕ,
 ∑ p ∈ kh k,kR (i+p.1) p.1*kR (j+p.2) p.2 =
  kR (i+j+1+k) k:=by
 intro k
 induction k generalizing i with
 | zero=>simp
 | succ k ih =>
  induction i with
  | zero =>
   simp only [zero_add,Nat.choose_self,one_mul]
   have hsub:∀ m:ℕ,∑ b ∈ kk (m+1),kR (j+b) b =
    kR (j+1+m) m:=by
    intro m;induction m with
    | zero=>simp
    | succ m ihm =>
     rw [xU,ihm,
      show j+1+(m+1)=(j+1+m)+1 by omega,
      P3,
      show j+(m+1)=j+1+m by omega]
   rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun _ b=>kR (j+b) b)]
   have hrev:∑ x ∈ kk (k+2),kR (j+(k+1 - x)) (k+1 - x) =
    ∑ x ∈ kk (k+2),kR (j+x) x:=by
    rw [← xV]
    refine kd rfl fun x hx=>?_
    have hlt:=kL.mp hx
    have heq:k+1 - (k+2 - 1 - x)=x:=by omega
    rw [heq]
   rw [hrev,hsub (k+1)]
  | succ i ihi =>
   rw [Finset.Nat.sum_antidiagonal_succ]
   simp only [add_zero,Ph,one_mul]
   have hsplit:∑ p ∈ kh k,
    kR (i+1+(p.1+1)) (p.1+1)*kR (j+p.2) p.2 =
    ∑ p ∈ kh k,
     kR (i+(p.1+1)) (p.1+1)*kR (j+p.2) p.2 +
    ∑ p ∈ kh k,
     kR (i+1+p.1) p.1*kR (j+p.2) p.2:=by
    rw [← kD]
    refine kd rfl fun p _=>?_
    rw [show i+1+(p.1+1)=(i+(p.1+1))+1 by omega,P3,
     show i+(p.1+1)=i+1+p.1 by omega,add_mul,add_comm]
   rw [hsplit]
   have h1:kR (j+(k+1)) (k+1) +
    ∑ p ∈ kh k,
     kR (i+(p.1+1)) (p.1+1)*kR (j+p.2) p.2 =
    ∑ p ∈ kh (k+1),
     kR (i+p.1) p.1*kR (j+p.2) p.2:=by
    rw [Finset.Nat.sum_antidiagonal_succ];simp
   rw [← add_assoc,h1,ihi,ih (i+1)]
   rw [show i+1+j+1+(k+1)=(i+j+1+(k+1))+1 by omega,
    show i+1+j+1+k=i+j+1+(k+1) by omega,
    P3]
   ring
lemma Q4 (c:ℂ) (u v:ℕ → ℂ) (n:ℕ) :
 ∑ p ∈ kh n,c^p.1 / (p.1.factorial:ℂ)*jN u v p.2 =
  jN
   (fun k=>∑ p ∈ kh k,c^p.1 / (p.1.factorial:ℂ)*u p.2)
   (fun k=>∑ p ∈ kh k,c^p.1 / (p.1.factorial:ℂ)*v p.2) n:=by
 cases n with
 | zero=>simp [jN]
 | succ m =>
  simp only [jN]
  rw [Finset.Nat.sum_antidiagonal_succ']
  simp only [mul_zero,zero_add]
  have hcoeff:∀ i j k:ℕ,i+j+k=m →
   ∑ r ∈ kh k,
    (((i+r.1).factorial*(j+r.2).factorial:ℕ):ℂ) / ((m+1).factorial:ℂ) *
     (c^r.1 / (r.1.factorial:ℂ))*(c^r.2 / (r.2.factorial:ℂ)) =
   (c^k / (k.factorial:ℂ)) *
    (((i.factorial*j.factorial:ℕ):ℂ) / ((i+j+1).factorial:ℂ)):=by
   intro i j k hijk
   have hterm:∀ r ∈ kh k,
    (((i+r.1).factorial*(j+r.2).factorial:ℕ):ℂ) / ((m+1).factorial:ℂ) *
     (c^r.1 / (r.1.factorial:ℂ))*(c^r.2 / (r.2.factorial:ℂ)) =
    (c^k / ((m+1).factorial:ℂ)*(i.factorial*j.factorial:ℂ)) *
     ((kR (i+r.1) r.1*kR (j+r.2) r.2:ℕ):ℂ):=by
    intro r hr
    have hrs:=kt.mp hr
    have hch1:((kR (i+r.1) r.1:ℕ):ℂ)*(i.factorial:ℂ)*(r.1.factorial:ℂ) =
     ((i+r.1).factorial:ℂ):=by
     have:=KK (show r.1 ≤ i+r.1 by omega)
     rw [show i+r.1 - r.1=i by omega] at this
     exact_mod_cast (by linarith [this]:kR (i+r.1) r.1*i.factorial*r.1.factorial=(i+r.1).factorial)
    have hch2:((kR (j+r.2) r.2:ℕ):ℂ)*(j.factorial:ℂ)*(r.2.factorial:ℂ) =
     ((j+r.2).factorial:ℂ):=by
     have:=KK (show r.2 ≤ j+r.2 by omega)
     rw [show j+r.2 - r.2=j by omega] at this
     exact_mod_cast (by linarith [this]:kR (j+r.2) r.2*j.factorial*r.2.factorial=(j+r.2).factorial)
    have hr1:(r.1.factorial:ℂ) ≠ 0:=kF.mpr (kM _)
    have hr2:(r.2.factorial:ℂ) ≠ 0:=kF.mpr (kM _)
    have hm1:((m+1).factorial:ℂ) ≠ 0:=kF.mpr (kM _)
    push_cast
    rw [← hrs,pow_add,← hch1,← hch2]
    field_simp [hr1,hr2,hm1]
   rw [kd rfl hterm,← kB,← Nat.cast_sum,Js i j k]
   have hfac:=KK (show k ≤ i+j+1+k by omega)
   rw [show i+j+1+k - k=i+j+1 by omega,show i+j+1+k=m+1 by omega] at hfac
   have hfacC:((kR (m+1) k:ℕ):ℂ)*(k.factorial:ℂ)*((i+j+1).factorial:ℂ) =
    ((m+1).factorial:ℂ):=by
    exact_mod_cast (by linarith [hfac]:kR (m+1) k*k.factorial*(i+j+1).factorial=(m+1).factorial)
   have hk_ne:(k.factorial:ℂ) ≠ 0:=kF.mpr (kM _)
   have hij_ne:((i+j+1).factorial:ℂ) ≠ 0:=kF.mpr (kM _)
   have hm1:((m+1).factorial:ℂ) ≠ 0:=kF.mpr (kM _)
   rw [show i+j+1+k=m+1 by omega,← hfacC]
   push_cast
   have hch_ne:((m+1).choose k:ℂ) ≠ 0 :=
    kF.mpr (PX (by omega)).ne'
   field_simp [hk_ne,hij_ne,hm1,hch_ne]
  let T:=(kk (m+1)).sigma fun k=>kh (m - k)
  have hlhs:∑ x ∈ kh m,
   c^x.1 / (x.1.factorial:ℂ) *
    ∑ q ∈ kh x.2,
     ((q.1.factorial*q.2.factorial:ℕ):ℂ) / ((x.2+1).factorial:ℂ)*u q.1*v q.2 =
   ∑ t ∈ T,(c^t.1 / (t.1.factorial:ℂ)) *
    (((t.2.1.factorial*t.2.2.factorial:ℕ):ℂ) / ((t.2.1+t.2.2+1).factorial:ℂ)) *
    u t.2.1*v t.2.2:=by
   simp_rw [kB]
   rw [pQ]
   refine Pg (fun x _=>⟨x.1.1,x.2⟩) ?_ ?_ ?_ ?_
   · intro ⟨⟨k,s⟩,⟨i,j⟩⟩ hx
     simp only [T,k7,kt,kL] at hx ⊢
     exact ⟨by omega,by omega⟩
   · intro ⟨⟨k₁,s₁⟩,⟨i₁,j₁⟩⟩ hx₁ ⟨⟨k₂,s₂⟩,⟨i₂,j₂⟩⟩ hx₂ heq
     simp only [k7,kt] at hx₁ hx₂
     have hk:k₁=k₂:=congr_arg Sigma.fst heq
     have hi:i₁=i₂:=congr_arg (fun z=>z.2.1) heq
     have hj:j₁=j₂:=congr_arg (fun z=>z.2.2) heq
     subst hk hi hj
     have hs:s₁=s₂:=by omega
     subst hs;rfl
   · intro ⟨k,⟨i,j⟩⟩ ht
     simp only [T,k7,kL,kt] at ht
     refine ⟨⟨(k,m - k),(i,j)⟩,?_,rfl⟩
     simp only [k7,kt];exact ⟨by omega,ht.2⟩
   · intro ⟨⟨k,s⟩,⟨i,j⟩⟩ hx
     simp only [k7,kt] at hx
     dsimp only
     rw [hx.2];ring
  have hrhs:∑ p ∈ kh m,
   ((p.1.factorial*p.2.factorial:ℕ):ℂ) / ((m+1).factorial:ℂ) *
    (∑ a ∈ kh p.1,c^a.1 / (a.1.factorial:ℂ)*u a.2) *
    (∑ b ∈ kh p.2,c^b.1 / (b.1.factorial:ℂ)*v b.2) =
   ∑ t ∈ T,(∑ r ∈ kh t.1,
    (((t.2.1+r.1).factorial*(t.2.2+r.2).factorial:ℕ):ℂ) / ((m+1).factorial:ℂ) *
     (c^r.1 / (r.1.factorial:ℂ))*(c^r.2 / (r.2.factorial:ℂ))) *
    u t.2.1*v t.2.2:=by
   have hexpL:∑ p ∈ kh m,
    ((p.1.factorial*p.2.factorial:ℕ):ℂ) / ((m+1).factorial:ℂ) *
     (∑ a ∈ kh p.1,c^a.1 / (a.1.factorial:ℂ)*u a.2) *
     (∑ b ∈ kh p.2,c^b.1 / (b.1.factorial:ℂ)*v b.2) =
    ∑ x ∈ ((kh m).sigma fun p =>
     kh p.1 ×ˢ kh p.2),
     (((x.1.1.factorial*x.1.2.factorial:ℕ):ℂ) / ((m+1).factorial:ℂ)) *
      (c^x.2.1.1 / (x.2.1.1.factorial:ℂ))*(c^x.2.2.1 / (x.2.2.1.factorial:ℂ)) *
      u x.2.1.2*v x.2.2.2:=by
    rw [xW]
    refine kd rfl fun p _=>?_
    rw [xO]
    calc
     (((p.1.factorial*p.2.factorial:ℕ):ℂ) / ((m+1).factorial:ℂ)) *
      (∑ a ∈ kh p.1,c^a.1 / (a.1.factorial:ℂ)*u a.2) *
      (∑ b ∈ kh p.2,c^b.1 / (b.1.factorial:ℂ)*v b.2)
      = (∑ a ∈ kh p.1,
       (((p.1.factorial*p.2.factorial:ℕ):ℂ) / ((m+1).factorial:ℂ)) *
        (c^a.1 / (a.1.factorial:ℂ)*u a.2)) *
       (∑ b ∈ kh p.2,c^b.1 / (b.1.factorial:ℂ)*v b.2):=by
        rw [← kB]
     _ = ∑ a ∈ kh p.1,∑ b ∈ kh p.2,
      (((p.1.factorial*p.2.factorial:ℕ):ℂ) / ((m+1).factorial:ℂ)) *
       (c^a.1 / (a.1.factorial:ℂ))*(c^b.1 / (b.1.factorial:ℂ)) *
       u a.2*v b.2:=by
      rw [kv]
      refine kd rfl fun a _=>?_
      rw [kB]
      refine kd rfl fun b _=>by ring
   have hexpR:∑ t ∈ T,(∑ r ∈ kh t.1,
    (((t.2.1+r.1).factorial*(t.2.2+r.2).factorial:ℕ):ℂ) / ((m+1).factorial:ℂ) *
     (c^r.1 / (r.1.factorial:ℂ))*(c^r.2 / (r.2.factorial:ℂ))) *
    u t.2.1*v t.2.2 =
    ∑ y ∈ (T.sigma fun t=>kh t.1),
     (((y.1.2.1+y.2.1).factorial*(y.1.2.2+y.2.2).factorial:ℕ):ℂ) / ((m+1).factorial:ℂ) *
      (c^y.2.1 / (y.2.1.factorial:ℂ))*(c^y.2.2 / (y.2.2.factorial:ℂ)) *
      u y.1.2.1*v y.1.2.2:=by
    rw [xW (s:=T)]
    refine kd rfl fun t _=>?_
    rw [kv,kv]
   rw [hexpL,hexpR]
   refine Pg
    (fun x _=>⟨⟨x.2.1.1+x.2.2.1,(x.2.1.2,x.2.2.2)⟩,(x.2.1.1,x.2.2.1)⟩) ?_ ?_ ?_ ?_
   · intro ⟨⟨p1,p2⟩,⟨⟨r1,i⟩,⟨r2,j⟩⟩⟩ hx
     simp only [T,k7,KL,kt,kL] at hx ⊢
     exact ⟨⟨by omega,by omega⟩,trivial⟩
   · intro ⟨⟨p1a,p2a⟩,⟨⟨r1a,ia⟩,⟨r2a,ja⟩⟩⟩ hxa ⟨⟨p1b,p2b⟩,⟨⟨r1b,ib⟩,⟨r2b,jb⟩⟩⟩ hxb heq
     simp only [k7,KL,kt] at hxa hxb
     have hi:ia=ib:=congr_arg (fun z=>z.1.2.1) heq
     have hj:ja=jb:=congr_arg (fun z=>z.1.2.2) heq
     have hr1:r1a=r1b:=congr_arg (fun z=>z.2.1) heq
     have hr2:r2a=r2b:=congr_arg (fun z=>z.2.2) heq
     subst hi hj hr1 hr2
     have hp1:p1a=p1b:=by omega
     have hp2:p2a=p2b:=by omega
     subst hp1 hp2;rfl
   · intro ⟨⟨k,⟨i,j⟩⟩,⟨r1,r2⟩⟩ hy
     simp only [T,k7,kL,kt] at hy
     refine ⟨⟨(r1+i,r2+j),((r1,i),(r2,j))⟩,?_,?_⟩
     · simp only [k7,KL,kt]
       exact ⟨by omega,trivial,trivial⟩
     · exact Sigma.ext (Sigma.ext hy.2 (heq_of_eq rfl)) (heq_of_eq rfl)
   · intro ⟨⟨p1,p2⟩,⟨⟨r1,i⟩,⟨r2,j⟩⟩⟩ hx
     simp only [k7,KL,kt] at hx
     dsimp only
     have hp1:p1=i+r1:=by omega
     have hp2:p2=j+r2:=by omega
     rw [hp1,hp2]
  rw [hlhs,hrhs]
  refine kd rfl fun t ht=>?_
  simp only [T,k7,kL,kt] at ht
  rw [hcoeff t.2.1 t.2.2 t.1 (by omega)]
lemma VG (c:ℂ) (f g:PowerSeries ℂ) :
 jl c (f*g)=jl c f*jl c g:=by
 ext n
 cases n with
 | zero =>
  rw [jk,show ka 0 (f*g)=ka 0 f*ka 0 g by
   rw [k6];simp,
   show ka 0 (jl c f*jl c g) =
    ka 0 (jl c f)*ka 0 (jl c g) by
   rw [k6];simp,
   jk,jk]
 | succ m =>
  apply mul_right_cancel₀ (inv_ne_zero (kF.mpr (kM m)))
  change jg (jl c (f*g)) m=jg (jl c f*jl c g) m
  rw [jO,wq,jk,jk]
  simp_rw [wq,mul_add,kD]
  have h1:∑ p ∈ kh m,c^p.1 / (p.1.factorial:ℂ) *
   (ka 0 f*jg g p.2) =
   ka 0 f*jg (jl c g) m:=by
   rw [jO,kB];refine kd rfl fun p _=>by ring
  have h2:∑ p ∈ kh m,c^p.1 / (p.1.factorial:ℂ) *
   (ka 0 g*jg f p.2) =
   ka 0 g*jg (jl c f) m:=by
   rw [jO,kB];refine kd rfl fun p _=>by ring
  have h3:jN (jg (jl c f)) (jg (jl c g)) m =
   jN
    (fun k=>∑ p ∈ kh k,c^p.1 / (p.1.factorial:ℂ)*jg f p.2)
    (fun k=>∑ p ∈ kh k,c^p.1 / (p.1.factorial:ℂ)*jg g p.2) m:=by
   have hf' : jg (jl c f) =
    fun k=>∑ p ∈ kh k,c^p.1 / (p.1.factorial:ℂ)*jg f p.2 :=
    funext (jO c f)
   have hg' : jg (jl c g) =
    fun k=>∑ p ∈ kh k,c^p.1 / (p.1.factorial:ℂ)*jg g p.2 :=
    funext (jO c g)
   rw [hf',hg']
  rw [h1,h2,h3,Q4]
lemma Qq (c d:ℂ):jl c (ku d)=ku d:=by
 ext n;cases n with
 | zero=>exact jk c (ku d)
 | succ m =>
  simp only [ju,Pj]
  refine kw fun j hj=>?_
  have hle:j ≤ m:=pA (kL.mp hj)
  have hne:m+1 - j ≠ 0:=by omega
  simp [hne]
lemma Wi (c:ℂ) :
 jl c kj=KM (fun m=>if m=0 then 0 else c^(m - 1)):=by
 ext n;cases n with
 | zero=>simp [jk]
 | succ m =>
  simp only [ju,Kt,KN,↓reduceIte,
   KO]
  rw [kx m]
  · simp [pO]
  · intro j hj hne
    have hle:j ≤ m:=pA (kL.mp hj)
    have h2:m+1 - j ≠ 1:=by omega
    simp [pO,h2]
  · intro h;simp at h
lemma zQ (c:ℂ) :
 jl c kj*(1 - ku c*kj)=kj:=by
 rw [Wi]
 ext n;cases n with
 | zero=>simp
 | succ m =>
  rw [mul_sub,mul_one,map_sub,Kt]
  simp only [KN,↓reduceIte,KO,pO]
  cases m with
  | zero =>
   have:ka 1
    (KM (fun m=>if m=0 then 0 else c^(m - 1)) *
     (ku c*kj))=0:=by
    rw [show ku c*kj=kj*ku c by ring,
     ← mul_assoc,mul_comm _ kj,mul_assoc,
     pz,xX,Kt]
    simp
   rw [this];simp
  | succ k =>
   have:ka (k+2)
    (KM (fun m=>if m=0 then 0 else c^(m - 1)) *
     (ku c*kj))=c^(k+1):=by
    rw [show ku c*kj=kj*ku c by ring,
     ← mul_assoc,mul_comm _ kj,mul_assoc,
     pz,xX,Kt]
    simp [pow_succ]
   rw [this];simp
def jd (c:ℂ):B ≃ₐ[ℂ] B where
 toFun f:=⟨jl c f.1,z0 c f.2⟩
 invFun f:=⟨jl (-c) f.1,z0 (-c) f.2⟩
 left_inv f:=kb <| by change jl (-c) (jl c f.1)=f.1;rw [v9,neg_add_cancel,q3]
 right_inv f:=kb <| by change jl c (jl (-c) f.1)=f.1;rw [v9,add_neg_cancel,q3]
 map_mul' f g:=kb (VG c f.1 g.1)
 map_add' f g:=kb (Ja c f.1 g.1)
 commutes' d:=kb (Qq c d)
def tB:B:=⟨kj,zh⟩
lemma jc (c:ℂ):IsUnit (1 - algebraMap ℂ B c*tB):=by
 set h:PowerSeries ℂ:=ku c*kj
 have hh_inB:inB h:=zg (V3 c) WE
 have hh0:ka 0 h=0:=by simp [h]
 obtain ⟨g,hg,hm1,hm2⟩:=vB hh_inB hh0
 exact ⟨⟨1 - algebraMap ℂ B c*tB,⟨g,hg⟩,kb hm1,kb hm2⟩,rfl⟩
lemma qI (c:ℂ) :
 jd c tB*(1 - algebraMap ℂ B c*tB)=tB :=
 kb (zQ c)
open scoped BigOperators Matrix Classical
abbrev L1:Type:=lp (fun _:ℕ=>ℂ) 1
lemma vx (x:L1) : ‖x‖=∑' n:ℕ,‖x n‖:=by
 have h:=lp.norm_eq_tsum_rpow (p:=(1:ENNReal)) (by norm_num) x
 simpa using h
lemma j2 (x:L1):Summable (fun n:ℕ=>‖x n‖):=by
 have h:=(lp.memℓp x).summable (by norm_num:(0:ℝ) < (1:ENNReal).toReal)
 simpa using h
lemma Wuℓp {f:ℕ → ℂ} (hf:Summable (fun n:ℕ=>‖f n‖)):Memℓp f 1:=by
 rw [memℓp_gen_iff (by norm_num:(0:ℝ) < (1:ENNReal).toReal)]
 simpa using hf
def Wx (f:ℕ → ℂ) (hf:Summable (fun n:ℕ=>‖f n‖)):L1 :=
 ⟨f,Wuℓp hf⟩
@[simp] lemma Jl (f:ℕ → ℂ) (hf:Summable (fun n:ℕ=>‖f n‖)) (n:ℕ) :
 Wx f hf n=f n:=rfl
lemma Q6 (f:ℕ → ℂ) (hf:Summable (fun n:ℕ=>‖f n‖)) :
 ‖Wx f hf‖=∑' n:ℕ,‖f n‖ :=
 vx _
def z3 (r:ℝ) (hr:0 < r) (u:ℕ → ℂ) (hu:InE r u):L1 :=
 Wx (fun n=>(r:ℂ)^n*u n) <| hu.congr fun n=>by
  simp [norm_mul,norm_pow,abs_of_pos hr,mul_comm]
lemma Wg (r:ℝ) (hr:0 < r) (u:ℕ → ℂ) (hu:InE r u) (n:ℕ) :
 z3 r hr u hu n=(r:ℂ)^n*u n:=rfl
lemma VC (r:ℝ) (hr:0 < r) (u:ℕ → ℂ) (hu:InE r u) :
 ‖z3 r hr u hu‖=q7 r u:=by
 rw [z3,Q6,q7]
 congr 1;ext n
 simp [norm_pow,abs_of_pos hr,mul_comm]
def jq (r:ℝ) (x:L1) (n:ℕ):ℂ:=x n / (r:ℂ)^n
lemma we {r:ℝ} (hr:0 < r) (x:L1):InE r (jq r x):=by
 refine (j2 x).congr fun n=>?_
 have hrn:r^n ≠ 0:=pow_ne_zero n hr.ne'
 simp [jq,norm_pow,abs_of_pos hr,div_mul_cancel₀ _ hrn]
lemma QC {r:ℝ} (hr:0 < r) (x:L1):q7 r (jq r x)=‖x‖:=by
 rw [q7,vx]
 congr 1;ext n
 have hrn:r^n ≠ 0:=pow_ne_zero n hr.ne'
 simp [jq,norm_pow,abs_of_pos hr,div_mul_cancel₀ _ hrn]
lemma qG {r:ℝ} (hr:0 < r) (u:ℕ → ℂ) (hu:InE r u) :
 jq r (z3 r hr u hu)=u:=by
 ext n
 have hrn:(r:ℂ)^n ≠ 0:=pow_ne_zero n (k8.mpr hr.ne')
 simp [jq,Wg,mul_div_cancel_left₀ _ hrn]
def eVec (k:ℕ):L1 :=
 Wx (fun n=>if n=k then 1 else 0) <|
  summable_of_ne_finset_zero (s:={k}) fun n hn=>by simp [Finset.mem_singleton.not.mp hn]
lemma qw (k n:ℕ):eVec k n=if n=k then 1 else 0:=rfl
lemma Ws (k:ℕ) : ‖eVec k‖=1:=by
 rw [eVec,Q6,tsum_eq_single k]
 · simp
 · intro n hn;simp [hn]
def jR (N:ℕ):Submodule ℂ L1 where
 carrier:={x | ∀ k < N,x k=0}
 add_mem' ha hb k hk:=by simp [ha k hk,hb k hk]
 zero_mem' _ _:=rfl
 smul_mem' c x hx k hk:=by simp [hx k hk]
lemma QK (N:ℕ):IsClosed (jR N:Set L1):=by
 have heq:(jR N:Set L1)=⋂ k:Fin N,{x:L1 | x k.val=0}:=by
  ext x
  simp only [SetLike.mem_coe,Set.mem_iInter,Set.mem_ofPred_eq]
  exact ⟨fun h k=>h k.val k.isLt,fun h k hk=>h ⟨k,hk⟩⟩
 rw [heq]
 refine isClosed_iInter fun k=>isClosed_eq ?_ continuous_const
 exact (lp.evalCLM (𝕜:=ℂ) (E:=fun _:ℕ=>ℂ) 1 k.val).continuous
instance completeSpace_subTail (N:ℕ):CompleteSpace (jR N) :=
 (QK N).completeSpace_coe
def j5 (N:ℕ):L1 →L[ℂ] L1 :=
 Pk
  { toFun:=fun x=>Wx (fun n=>if n < N then 0 else x n) <|
     (j2 x).of_nonneg_of_le (fun _=>norm_nonneg _) fun n=>by
      by_cases h:n < N <;> simp [h]
    map_add':=fun x y=>by ext n;by_cases h:n < N <;> simp [h]
    map_smul':=fun c x=>by ext n;by_cases h:n < N <;> simp [h]}
  1 fun x=>by
   rw [one_mul,vx,vx]
   exact ((j2 x).of_nonneg_of_le (fun _=>norm_nonneg _) fun n=>by
    by_cases h:n < N <;> simp [h]).tsum_le_tsum
    (fun n=>by by_cases h:n < N <;> simp [h]) (j2 x)
lemma wi (N:ℕ) (x:L1) (n:ℕ) :
 j5 N x n=if n < N then 0 else x n:=rfl
lemma jJ (N:ℕ) (x:L1):j5 N x ∈ jR N :=
 fun k hk=>by simp [wi,hk]
lemma z6 {N:ℕ} {x:L1} (hx:x ∈ jR N):j5 N x=x:=by
 ext n;simp only [wi]
 split_ifs with h
 · exact (hx n h).symm
 · rfl
lemma QH (N:ℕ) : ‖j5 N‖ ≤ 1 :=
 LinearMap.mkContinuous_norm_le _ zero_le_one _
lemma Jo (N:ℕ):kq ℂ (ki (j5 N:L1 →ₗ[ℂ] L1))=N:=by
 let e:(Fin N → ℂ) ≃ₗ[ℂ] ki (j5 N:L1 →ₗ[ℂ] L1) :=
  { toFun:=fun v=>⟨∑ k:Fin N,v k • eVec k.val,by
     rw [kH]
     ext n
     simp only [xY,wi,lp.coeFn_zero,KU]
     split_ifs with hn
     · rfl
     · simp only [lp.coeFn_sum,KA,lp.coeFn_smul,Kn,qw,
        smul_eq_mul]
       refine kw fun k _=>?_
       have hne:n ≠ k.val:=by omega
       simp [hne]⟩
    invFun:=fun x k=>x.1 k.val
    left_inv:=fun v=>by
     ext k
     simp only [lp.coeFn_sum,KA,lp.coeFn_smul,Kn,qw,
      smul_eq_mul]
     rw [kx k]
     · simp
     · intro j _ hne;simp [pB hne.symm]
     · intro h;simp at h
    right_inv:=fun x=>by
     apply kb;ext n
     simp only [lp.coeFn_sum,KA,lp.coeFn_smul,Kn,qw,
      smul_eq_mul]
     by_cases hn:n < N
     · rw [kx ⟨n,hn⟩]
       · simp
       · intro j _ hne;simp [pB hne.symm]
       · intro h;simp at h
     · have hx0:x.1 n=0:=by
        have h:=congr_arg (fun z:L1=>z n) (kH.mp x.2)
        change (if n < N then (0:ℂ) else x.1 n)=0 at h
        rwa [if_neg hn] at h
       rw [hx0]
       refine kw fun j _=>?_
       have hne:n ≠ j.val:=by omega
       simp [hne]
    map_add':=fun u v=>by
     apply kb;simp [add_smul,kD]
    map_smul':=fun c u=>by
     apply kb;simp [KP,smul_smul]}
 rw [← LinearEquiv.finrank_eq e,xZ]
lemma JN (N:ℕ):kr ℂ (ki (j5 N:L1 →ₗ[ℂ] L1)):=by
 let f:(Fin N → ℂ) →ₗ[ℂ] ki (j5 N:L1 →ₗ[ℂ] L1) :=
  { toFun:=fun v=>⟨∑ k:Fin N,v k • eVec k.val,by
     rw [kH];ext n
     simp only [xY,wi,lp.coeFn_zero,KU]
     split_ifs with hn
     · rfl
     · simp only [lp.coeFn_sum,KA,lp.coeFn_smul,Kn,qw,smul_eq_mul]
       exact kw fun k _=>by simp [show n ≠ k.val by omega]⟩
    map_add':=fun u v=>kb <| by simp [add_smul,kD]
    map_smul':=fun c u=>kb <| by simp [KP,smul_smul]}
 refine Module.Finite.of_surjective f fun x=>⟨fun k=>x.1 k.val,?_⟩
 apply kb;ext n
 simp only [f,pR,AddHom.coe_mk,lp.coeFn_sum,KA,lp.coeFn_smul,
  Kn,qw,smul_eq_mul]
 by_cases hn:n < N
 · rw [kx ⟨n,hn⟩]
   · simp
   · intro j _ hne;simp [pB hne.symm]
   · intro h;simp at h
 · have hx0:x.1 n=0:=by
    have h:=congr_arg (fun z:L1=>z n) (kH.mp x.2)
    change (if n < N then (0:ℂ) else x.1 n)=0 at h
    rwa [if_neg hn] at h
   rw [hx0]
   exact kw fun j _=>by simp [show n ≠ j.val by omega]
lemma Jr (N:ℕ):kq ℂ (L1 ⧸ jR N)=N:=by
 let g:(Fin N → ℂ) →ₗ[ℂ] L1 :=
  { toFun:=fun v=>∑ k:Fin N,v k • eVec k.val
    map_add':=fun u v=>by simp [add_smul,kD]
    map_smul':=fun c u=>by simp only [KQ,Kn,smul_eq_mul,KP,smul_smul]}
 let f:(Fin N → ℂ) →ₗ[ℂ] (L1 ⧸ jR N):=(KS (jR N)).comp g
 have hbij:pS f:=by
  constructor
  · intro u v huv
    have hmem:g u - g v ∈ jR N:=(Ku (jR N)).mp huv
    ext k
    have hk:=hmem k.val k.isLt
    have hsum_val:∀ w:Fin N → ℂ,(g w) k.val=w k:=fun w=>by
     change (∑ j:Fin N,w j • eVec j.val) k.val=w k
     rw [lp.coeFn_sum,KA,kx k]
     · simp [qw]
     · intro j _ hne;simp [qw,pB hne.symm]
     · intro h;simp at h
    have:(g u) k.val - (g v) k.val=0:=by simpa [lp.coeFn_sub] using hk
    rw [hsum_val u,hsum_val v,sub_eq_zero] at this
    exact this
  · intro q
    obtain ⟨x,rfl⟩:=k4 _ q
    refine ⟨fun k=>x k.val,?_⟩
    change kO (g fun k=>x k.val)=kO x
    rw [Ku]
    intro k hk
    change (g fun j=>x j.val) k - x k=0
    rw [sub_eq_zero]
    change (∑ j:Fin N,x j.val • eVec j.val) k=x k
    rw [lp.coeFn_sum,KA,kx ⟨k,hk⟩]
    · simp [qw]
    · intro j _ hne;simp [qw,pB hne.symm]
    · intro h;simp at h
 rw [← LinearEquiv.finrank_eq (LinearEquiv.ofBijective f hbij),xZ]
lemma JP (N:ℕ):kr ℂ (L1 ⧸ jR N):=by
 let g:(Fin N → ℂ) →ₗ[ℂ] L1 :=
  { toFun:=fun v=>∑ k:Fin N,v k • eVec k.val
    map_add':=fun u v=>by simp [add_smul,kD]
    map_smul':=fun c u=>by simp only [KQ,Kn,smul_eq_mul,KP,smul_smul]}
 let f:(Fin N → ℂ) →ₗ[ℂ] (L1 ⧸ jR N):=(KS (jR N)).comp g
 refine Module.Finite.of_surjective f fun q=>?_
 obtain ⟨x,rfl⟩:=k4 _ q
 refine ⟨fun k=>x k.val,?_⟩
 change kO (g fun k=>x k.val)=kO x
 rw [Ku]
 intro k hk
 change (g fun j=>x j.val) k - x k=0
 rw [sub_eq_zero]
 change (∑ j:Fin N,x j.val • eVec j.val) k=x k
 rw [lp.coeFn_sum,KA,kx ⟨k,hk⟩]
 · simp [qw]
 · intro j _ hne;simp [qw,pB hne.symm]
 · intro h;simp at h
def js (a b:ℕ → ℂ) (n:ℕ):ℂ :=
 ∑ p ∈ kh n,a p.1*b p.2
def qk (r:ℝ) (hr:0 < r) (a:ℕ → ℂ) (ha:InE r a):L1 →L[ℂ] L1 :=
 let a' : ℕ → ℂ:=fun n=>(r:ℂ)^n*a n
 have ha' : Summable (fun n=>‖a' n‖) :=
  ha.congr fun n=>by simp [a',norm_mul,norm_pow,abs_of_pos hr,mul_comm]
 Pk
  { toFun:=fun x=>Wx (js a' x) <| by
     have ⟨hs,_⟩:=qe (fun _=>norm_nonneg _) (fun _=>norm_nonneg _) ha' (j2 x)
     refine hs.of_nonneg_of_le (fun _=>norm_nonneg _) fun n=>?_
     exact (norm_sum_le _ _).trans (Ky fun p _=>by rw [norm_mul])
    map_add':=fun x y=>by ext n;simp [js,mul_add,kD]
    map_smul':=fun c x=>by
     ext n;simp only [Jl,js,lp.coeFn_smul,Kn,smul_eq_mul,
      KQ,kB]
     refine kd rfl fun p _=>by ring}
  (q7 r a) fun x=>by
   have ⟨hs,hle⟩:=qe (fun _=>norm_nonneg _) (fun _=>norm_nonneg _) ha' (j2 x)
   have hs' : Summable (fun n=>‖js a' x n‖) :=
    hs.of_nonneg_of_le (fun _=>norm_nonneg _) fun n =>
     (norm_sum_le _ _).trans (Ky fun p _=>by rw [norm_mul])
   rw [vx]
   change ∑' n,‖js a' x n‖ ≤ _
   calc
    ∑' n,‖js a' x n‖
     ≤ ∑' n,∑ p ∈ kh n,‖a' p.1‖*‖x p.2‖ :=
      hs'.tsum_le_tsum (fun n=>(norm_sum_le _ _).trans (Ky fun p _=>by rw [norm_mul])) hs
    _ ≤ (∑' n,‖a' n‖)*(∑' n,‖x n‖):=hle
    _ = q7 r a*‖x‖:=by
     rw [vx,q7]
     congr 1;congr 1;ext n
     simp [a',norm_pow,abs_of_pos hr,mul_comm]
lemma qr {r:ℝ} (hr:0 < r) (a:ℕ → ℂ) (ha:InE r a) (x:L1) :
 jq r (qk r hr a ha x)=js a (jq r x):=by
 ext n
 have hrn:(r:ℂ)^n ≠ 0:=pow_ne_zero n (k8.mpr hr.ne')
 simp only [jq,qk,LinearMap.mkContinuous_apply,pR,AddHom.coe_mk,
  Jl,js,div_eq_mul_inv,kv]
 refine kd rfl fun p hp=>?_
 have hsum:p.1+p.2=n:=kt.mp hp
 have hr1:(r:ℂ)^p.1 ≠ 0:=pow_ne_zero _ (k8.mpr hr.ne')
 have hr2:(r:ℂ)^p.2 ≠ 0:=pow_ne_zero _ (k8.mpr hr.ne')
 rw [← hsum,pow_add]
 field_simp [hr1,hr2]
lemma QU (a b c:ℕ → ℂ) :
 js (js a b) c=js a (js b c):=by
 ext n
 simp only [js,kv,kB]
 rw [pQ,pQ]
 refine Pg (fun x _=>⟨(x.2.1,x.2.2+x.1.2),(x.2.2,x.1.2)⟩) ?_ ?_ ?_ ?_
 · intro ⟨⟨ab,c'⟩,⟨a',b'⟩⟩ hx
   simp only [k7,kt] at hx ⊢
   exact ⟨by omega,trivial⟩
 · intro ⟨⟨ab1,c1⟩,⟨a1,b1⟩⟩ hx1 ⟨⟨ab2,c2⟩,⟨a2,b2⟩⟩ hx2 heq
   simp only [k7,kt] at hx1 hx2
   have ha:a1=a2:=congr_arg (fun z=>z.1.1) heq
   have hb:b1=b2:=congr_arg (fun z=>z.2.1) heq
   have hc:c1=c2:=congr_arg (fun z=>z.2.2) heq
   subst ha hb hc
   have hab:ab1=ab2:=by omega
   subst hab;rfl
 · intro ⟨⟨a',bc⟩,⟨b',c'⟩⟩ hy
   simp only [k7,kt] at hy
   refine ⟨⟨(a'+b',c'),(a',b')⟩,?_,?_⟩
   · simp only [k7,kt];exact ⟨by omega,trivial⟩
   · exact Sigma.ext (Prod.ext rfl hy.2) (heq_of_eq rfl)
 · intro _ _;exact mul_assoc _ _ _
lemma wL {r:ℝ} (hr:0 < r) (a b:ℕ → ℂ) (ha:InE r a) (hb:InE r b) :
 (qk r hr a ha).comp (qk r hr b hb) =
  qk r hr (js a b) (vv hr.le ha hb):=by
 ext x n
 apply (div_left_inj' (pow_ne_zero n (k8.mpr hr.ne'))).mp
 have h1:=congr_fun (qr hr a ha (qk r hr b hb x)) n
 have h2:=congr_fun (qr hr b hb x)
 have h3:=congr_fun (qr hr (js a b) (vv hr.le ha hb) x) n
 have hl:jq r (qk r hr a ha (qk r hr b hb x)) n=js a (js b (jq r x)) n:=by
  rw [h1,show jq r (qk r hr b hb x)=js b (jq r x) from funext h2]
 exact hl.trans ((congr_fun (QU a b (jq r x)).symm n).trans h3.symm)
lemma QP (a:ℕ → ℂ) :
 js (fun n=>if n=0 then 1 else 0) a=a:=by
 ext n
 simp only [js]
 rw [kx (0,n)]
 · simp
 · intro p hp hne
   have hsum:=kt.mp hp
   by_cases h0:p.1=0
   · exact absurd (Prod.ext h0 (by omega)) hne
   · simp [h0]
 · intro h;exact absurd (kt.mpr (zero_add n)) h
lemma VB {r:ℝ} (hr:0 < r) :
 qk r hr (fun n=>if n=0 then 1 else 0)
  (summable_of_ne_finset_zero (s:={0}) fun n hn=>by simp [Finset.mem_singleton.not.mp hn]) =
 KB ℂ L1:=by
 ext x n
 apply (div_left_inj' (pow_ne_zero n (k8.mpr hr.ne'))).mp
 let hs:InE r (fun n=>if n=0 then 1 else 0) :=
  summable_of_ne_finset_zero (s:={0}) fun k hk=>by simp [Finset.mem_singleton.not.mp hk]
 have h1:=congr_fun (qr hr (fun n=>if n=0 then 1 else 0) hs x) n
 exact h1.trans (congr_fun (QP (jq r x)) n)
lemma JX {r:ℝ} (hr:0 < r) (a:ℕ → ℂ) (ha:InE r a) (N:ℕ)
 {x:L1} (hx:x ∈ jR N):qk r hr a ha x ∈ jR N:=by
 intro k hk
 have h0:jq r (qk r hr a ha x) k=0:=by
  rw [qr,js]
  refine kw fun p hp=>?_
  have hsum:=kt.mp hp
  simp [jq,hx p.2 (by omega)]
 have hrk:(r:ℂ)^k ≠ 0:=pow_ne_zero k (k8.mpr hr.ne')
 simpa [jq,div_eq_zero_iff,hrk] using h0
def vG (α : ℂ):ℕ → ℂ
 | 0=>-α
 | 1=>1
 | _+2=>0
lemma V7 (r:ℝ) (α : ℂ):InE r (vG α) :=
 summable_of_ne_finset_zero (s:={0,1}) fun n hn=>by
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hn
  match n with
  | 0=>exact absurd rfl hn.1
  | 1=>exact absurd rfl hn.2
  | _+2=>simp [vG]
def vg (r:ℝ) (hr:0 < r) (α : ℂ):L1 →L[ℂ] L1 :=
 qk r hr (vG α) (V7 r α)
lemma Qf {r:ℝ} (hr:0 < r) (α : ℂ) (x:L1) :
 vg r hr α x 0=-α*x 0:=by
 simp [vg,qk,js,vG]
lemma Vw {r:ℝ} (hr:0 < r) (a:ℕ → ℂ) (ha:InE r a) (x:L1) :
 ‖qk r hr a ha x‖ ≤ q7 r a*‖x‖:=by
 let a' : ℕ → ℂ:=fun n=>(r:ℂ)^n*a n
 have ha' : Summable (fun n=>‖a' n‖) :=
  ha.congr fun n=>by simp [a',norm_pow,abs_of_pos hr,mul_comm]
 have ⟨hs,hle⟩:=qe (fun _=>norm_nonneg _) (fun _=>norm_nonneg _) ha' (j2 x)
 have hs' : Summable (fun n=>‖js a' x n‖) :=
  hs.of_nonneg_of_le (fun _=>norm_nonneg _) fun n =>
   (norm_sum_le _ _).trans (Ky fun p _=>by rw [norm_mul])
 rw [vx]
 change ∑' n,‖js a' x n‖ ≤ _
 calc
  ∑' n,‖js a' x n‖
   ≤ ∑' n,∑ p ∈ kh n,‖a' p.1‖*‖x p.2‖ :=
    hs'.tsum_le_tsum (fun n=>(norm_sum_le _ _).trans (Ky fun p _=>by rw [norm_mul])) hs
  _ ≤ (∑' n,‖a' n‖)*(∑' n,‖x n‖):=hle
  _ = q7 r a*‖x‖:=by
   rw [vx,q7];congr 1;congr 1;ext n
   simp [a',norm_pow,abs_of_pos hr,mul_comm]
lemma zf {r:ℝ} (hr:0 < r) (α : ℂ) (x:L1) (n:ℕ) :
 vg r hr α x (n+1)=(r:ℂ)*x n - α*x (n+1):=by
 let f:ℕ × ℕ → ℂ:=fun p=>(r:ℂ)^p.1*vG α p.1*x p.2
 change ∑ p ∈ kh (n+1),f p=_
 rw [Finset.Nat.sum_antidiagonal_succ]
 cases n with
 | zero =>
  change f (0,1)+∑ p ∈ kh 0,f (p.1+1,p.2)=_
  simp [f,vG];ring
 | succ m =>
  rw [show ∑ p ∈ kh (m+1),f (p.1+1,p.2) =
   f (1,m+1)+∑ p ∈ kh m,f (p.1+2,p.2) from
   Finset.Nat.sum_antidiagonal_succ (f:=fun p=>f (p.1+1,p.2)) (n:=m)]
  have hs:∑ p ∈ kh m,f (p.1+2,p.2)=0 :=
   kw fun p _=>by simp [f,vG]
  rw [hs,add_zero]
  simp [f,vG];ring
lemma vp {r:ℝ} (hr:0 < r) {α : ℂ} (hα : ‖α‖ < r) (x:L1) :
 Summable (fun n:ℕ=>‖(r:ℂ)⁻¹*∑' m:ℕ,(α / (r:ℂ))^m*x (n+1+m)‖) ∧
 (∑' n:ℕ,‖(r:ℂ)⁻¹*∑' m:ℕ,(α / (r:ℂ))^m*x (n+1+m)‖) ≤
  (r - ‖α‖)⁻¹*‖x‖:=by
 have hq_nonneg:0 ≤ ‖α‖ / r:=div_nonneg (norm_nonneg _) hr.le
 have hq_lt : ‖α‖ / r < 1:=(div_lt_one hr).mpr hα
 have hgeom:Summable (fun m:ℕ=>(‖α‖ / r)^m):=summable_geometric_of_lt_one hq_nonneg hq_lt
 have hnorm_fac:∀ m:ℕ,‖(α / (r:ℂ))^m‖=(‖α‖ / r)^m:=fun m=>by
  rw [norm_pow,norm_div,KV,KI hr.le]
 have hbound:∀ n:ℕ,
  ‖(r:ℂ)⁻¹*∑' m:ℕ,(α / (r:ℂ))^m*x (n+1+m)‖ ≤
   r⁻¹*∑' m:ℕ,(‖α‖ / r)^m*‖x (n+1+m)‖:=fun n=>by
  rw [norm_mul,norm_inv,KV,KI hr.le]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hr.le)
  have hsh:Summable (fun m:ℕ=>‖x (n+1+m)‖) :=
   ((summable_nat_add_iff (n+1)).mpr (j2 x)).congr fun m=>by rw [add_comm]
  have hsn:Summable (fun m:ℕ=>‖(α / (r:ℂ))^m*x (n+1+m)‖) :=
   hsh.of_nonneg_of_le (fun _=>norm_nonneg _) fun m=>by
    rw [norm_mul,hnorm_fac]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hq_nonneg hq_lt.le)
  refine (norm_tsum_le_tsum_norm hsn).trans (le_of_eq ?_)
  congr 1;ext m;rw [norm_mul,hnorm_fac]
 have hrange:∀ N:ℕ,
  ∑ n ∈ kk N,r⁻¹*∑' m:ℕ,(‖α‖ / r)^m*‖x (n+1+m)‖ ≤
   (r - ‖α‖)⁻¹*‖x‖:=fun N=>by
  rw [← kB]
  have hsn_m:∀ n:ℕ,Summable (fun m:ℕ=>(‖α‖ / r)^m*‖x (n+1+m)‖):=fun n =>
   (((summable_nat_add_iff (n+1)).mpr (j2 x)).congr fun m=>by rw [add_comm]).of_nonneg_of_le
    (fun _=>mul_nonneg (pow_nonneg hq_nonneg _) (norm_nonneg _))
    fun m=>mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hq_nonneg hq_lt.le)
  have hswap:∀ M:ℕ,
   ∑ n ∈ kk N,∑ m ∈ kk M,(‖α‖ / r)^m*‖x (n+1+m)‖ ≤
    (∑' m:ℕ,(‖α‖ / r)^m)*(∑' k:ℕ,‖x k‖):=fun M=>by
   rw [Kg]
   calc
    ∑ m ∈ kk M,∑ n ∈ kk N,(‖α‖ / r)^m*‖x (n+1+m)‖
     = ∑ m ∈ kk M,(‖α‖ / r)^m*∑ n ∈ kk N,‖x (n+1+m)‖ :=
      kd rfl fun m _=>(kB _ _ _).symm
    _ ≤ ∑ m ∈ kk M,(‖α‖ / r)^m*∑' k:ℕ,‖x k‖ :=
     Ky fun m _=>mul_le_mul_of_nonneg_left (by
      have hinj:Ko (fun n:ℕ=>n+1+m):=fun a b h=>by dsimp only at h;omega
      have hle:=(j2 x).sum_le_tsum ((kk N).image (fun n=>n+1+m))
       (fun _ _=>norm_nonneg _)
      rwa [Finset.sum_image (fun a _ b _ h=>hinj h)] at hle) (pow_nonneg hq_nonneg _)
    _ = (∑ m ∈ kk M,(‖α‖ / r)^m)*∑' k:ℕ,‖x k‖:=(kv _ _ _).symm
    _ ≤ (∑' m:ℕ,(‖α‖ / r)^m)*∑' k:ℕ,‖x k‖ :=
     mul_le_mul_of_nonneg_right (hgeom.sum_le_tsum _ fun _ _=>pow_nonneg hq_nonneg _)
      (tsum_nonneg fun _=>norm_nonneg _)
  have htend:=tendsto_finset_sum (kk N) fun n _=>(hsn_m n).hasSum.tendsto_sum_nat
  have hsum_le:=le_of_tendsto htend (Filter.Eventually.of_forall hswap)
  have hgeom_eq:r⁻¹*∑' m:ℕ,(‖α‖ / r)^m=(r - ‖α‖)⁻¹:=by
   rw [tsum_geometric_of_lt_one hq_nonneg hq_lt]
   have hne:r - ‖α‖ ≠ 0:=sub_ne_zero.mpr hα.ne'
   field_simp [hr.ne',hne]
  calc
   r⁻¹*∑ n ∈ kk N,∑' m:ℕ,(‖α‖ / r)^m*‖x (n+1+m)‖
    ≤ r⁻¹*((∑' m:ℕ,(‖α‖ / r)^m)*∑' k:ℕ,‖x k‖) :=
     mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hr.le)
   _ = (r⁻¹*∑' m:ℕ,(‖α‖ / r)^m)*‖x‖:=by rw [vx];ring
   _ = (r - ‖α‖)⁻¹*‖x‖:=by rw [hgeom_eq]
 have hmaj:=summable_of_sum_range_le
  (fun _=>mul_nonneg (inv_nonneg.mpr hr.le)
   (tsum_nonneg fun _=>mul_nonneg (pow_nonneg hq_nonneg _) (norm_nonneg _))) hrange
 have hs:=hmaj.of_nonneg_of_le (fun _=>norm_nonneg _) hbound
 exact ⟨hs,(hs.tsum_le_tsum hbound hmaj).trans (hmaj.tsum_le_of_sum_range_le hrange)⟩
def Sα (r:ℝ) (hr:0 < r) (α : ℂ) (hα : ‖α‖ < r):L1 →L[ℂ] L1 :=
 have hsum_term:∀ (x:L1) (n:ℕ),Summable (fun m:ℕ=>(α / (r:ℂ))^m*x (n+1+m)):=by
  intro x n
  have hsh:Summable (fun m:ℕ=>‖x (n+1+m)‖) :=
   ((summable_nat_add_iff (n+1)).mpr (j2 x)).congr fun m=>by rw [add_comm]
  refine hsh.of_norm_bounded fun m=>?_
  rw [norm_mul,norm_pow,norm_div,KV,KI hr.le]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (div_nonneg (norm_nonneg _) hr.le) ((div_lt_one hr).mpr hα).le)
 Pk
  { toFun:=fun x=>Wx (fun n=>(r:ℂ)⁻¹*∑' m:ℕ,(α / (r:ℂ))^m*x (n+1+m))
     (vp hr hα x).1
    map_add':=fun x y=>by
     ext n
     simp only [Jl,lp.coeFn_add,KC,mul_add]
     rw [(hsum_term x n).tsum_add (hsum_term y n),mul_add]
    map_smul':=fun c x=>by
     ext n
     simp only [Jl,lp.coeFn_smul,Kn,smul_eq_mul,KQ]
     have:(fun m:ℕ=>(α / (r:ℂ))^m*(c*x (n+1+m))) =
      fun m=>c*((α / (r:ℂ))^m*x (n+1+m)):=by ext m;ring
     rw [this,tsum_mul_left];ring}
  (r - ‖α‖)⁻¹ fun x=>by
   change ‖Wx _ (vp hr hα x).1‖ ≤ _
   rw [Q6];exact (vp hr hα x).2
lemma JY {r:ℝ} (hr:0 < r) (α : ℂ) (hα : ‖α‖ < r) (x:L1) (n:ℕ) :
 Sα r hr α hα x n=(r:ℂ)⁻¹*∑' m:ℕ,(α / (r:ℂ))^m*x (n+1+m):=rfl
lemma zZ {r:ℝ} (hr:0 < r) (α : ℂ) (hα : ‖α‖ < r) (x:L1) :
 Sα r hr α hα (vg r hr α x)=x:=by
 have hrC:(r:ℂ) ≠ 0:=k8.mpr hr.ne'
 have hq_lt : ‖α‖ / r < 1:=(div_lt_one hr).mpr hα
 have hq_nonneg:0 ≤ ‖α‖ / r:=div_nonneg (norm_nonneg _) hr.le
 ext n
 rw [JY]
 have hs1:Summable (fun m:ℕ=>(α / (r:ℂ))^m*((r:ℂ)*x (n+m))) :=
  (((summable_nat_add_iff n).mpr (j2 x)).congr (fun m=>by rw [add_comm]) |>.mul_left r).of_norm_bounded fun m=>by
   rw [norm_mul,norm_mul,norm_pow,norm_div,KV,KI hr.le]
   have:(‖α‖ / r)^m ≤ 1:=pow_le_one₀ hq_nonneg hq_lt.le
   calc
    (‖α‖ / r)^m*(r*‖x (n+m)‖) ≤ 1*(r*‖x (n+m)‖) :=
     mul_le_mul_of_nonneg_right this (mul_nonneg hr.le (norm_nonneg _))
    _ = r*‖x (n+m)‖:=one_mul _
 have hs2:Summable (fun m:ℕ=>(α / (r:ℂ))^m*(α*x (n+1+m))) :=
  (((summable_nat_add_iff (n+1)).mpr (j2 x)).congr (fun m=>by rw [add_comm]) |>.mul_left ‖α‖).of_norm_bounded fun m=>by
   rw [norm_mul,norm_mul,norm_pow,norm_div,KV,KI hr.le]
   have:(‖α‖ / r)^m ≤ 1:=pow_le_one₀ hq_nonneg hq_lt.le
   calc
    (‖α‖ / r)^m*(‖α‖*‖x (n+1+m)‖) ≤ 1*(‖α‖*‖x (n+1+m)‖) :=
     mul_le_mul_of_nonneg_right this (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = ‖α‖*‖x (n+1+m)‖:=one_mul _
 have hterm:(fun m:ℕ=>(α / (r:ℂ))^m*vg r hr α x (n+1+m)) =
  fun m=>(α / (r:ℂ))^m*((r:ℂ)*x (n+m)) - (α / (r:ℂ))^m*(α*x (n+1+m)):=by
  ext m
  rw [show n+1+m=(n+m)+1 by omega,zf,mul_sub]
 rw [hterm,hs1.tsum_sub hs2,hs1.tsum_eq_zero_add]
 have hshift:∑' m:ℕ,(α / (r:ℂ))^(m+1)*((r:ℂ)*x (n+(m+1))) =
  ∑' m:ℕ,(α / (r:ℂ))^m*(α*x (n+1+m)):=by
  congr 1;ext m
  rw [show n+(m+1)=n+1+m by omega,pow_succ]
  field_simp [hrC]
 rw [hshift,add_sub_cancel_right]
 simp [hrC]
lemma Q7 {r:ℝ} (hr:0 < r) (α : ℂ) (hα : ‖α‖ < r) (x:L1) :
 vg r hr α (Sα r hr α hα x)=x - (∑' m:ℕ,(α / (r:ℂ))^m*x m) • eVec 0:=by
 have hrC:(r:ℂ) ≠ 0:=k8.mpr hr.ne'
 have hq_lt : ‖α‖ / r < 1:=(div_lt_one hr).mpr hα
 have hq_nonneg:0 ≤ ‖α‖ / r:=div_nonneg (norm_nonneg _) hr.le
 have hs0:Summable (fun m:ℕ=>(α / (r:ℂ))^m*x m) :=
  (j2 x).of_norm_bounded fun m=>by
   rw [norm_mul,norm_pow,norm_div,KV,KI hr.le]
   exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hq_nonneg hq_lt.le)
 ext n
 cases n with
 | zero =>
  rw [Qf,JY,lp.coeFn_sub,K7,lp.coeFn_smul,Kn,
   qw,if_pos rfl,smul_eq_mul,mul_one,hs0.tsum_eq_zero_add]
  have hshift : -α*((r:ℂ)⁻¹*∑' m:ℕ,(α / (r:ℂ))^m*x (0+1+m)) =
   -(∑' m:ℕ,(α / (r:ℂ))^(m+1)*x (m+1)):=by
   rw [← mul_assoc,← tsum_mul_left,← tsum_neg]
   congr 1;ext m
   rw [show 0+1+m=m+1 by omega,pow_succ]
   field_simp [hrC]
  rw [hshift];simp
 | succ k =>
  rw [zf,JY,JY,lp.coeFn_sub,K7,lp.coeFn_smul,
   Kn,qw,if_neg (KN k),smul_eq_mul,mul_zero,sub_zero]
  have hsk:Summable (fun m:ℕ=>(α / (r:ℂ))^m*x (k+1+m)) :=
   (((summable_nat_add_iff (k+1)).mpr (j2 x)).congr (fun m=>by rw [add_comm])).of_norm_bounded fun m=>by
    rw [norm_mul,norm_pow,norm_div,KV,KI hr.le]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hq_nonneg hq_lt.le)
  rw [← mul_assoc,mul_inv_cancel₀ hrC,one_mul,hsk.tsum_eq_zero_add]
  have hshift : α*((r:ℂ)⁻¹*∑' m:ℕ,(α / (r:ℂ))^m*x (k+1+1+m)) =
   ∑' m:ℕ,(α / (r:ℂ))^(m+1)*x (k+1+(m+1)):=by
   rw [← mul_assoc,← tsum_mul_left]
   congr 1;ext m
   rw [show k+1+(m+1)=k+1+1+m by omega,pow_succ]
   field_simp [hrC]
  rw [hshift];simp
lemma Ql {r:ℝ} (hr:0 < r) (α : ℂ) (hα : ‖α‖ < r) :
 Kh (Sα r hr α hα) :=
 fun x=>⟨vg r hr α x,zZ hr α hα x⟩
lemma Vi {r:ℝ} (hr:0 < r) (α : ℂ) (hα : ‖α‖ < r) :
 ki (Sα r hr α hα : L1 →ₗ[ℂ] L1)=kC ℂ {eVec 0}:=by
 ext x
 rw [kH,x0]
 constructor
 · intro hx
   have h:=Q7 hr α hα x
   change vg r hr α (Sα r hr α hα x)=_ at h
   rw [show Sα r hr α hα x=0 from hx,map_zero] at h
   exact ⟨∑' m:ℕ,(α / (r:ℂ))^m*x m,(sub_eq_zero.mp h.symm).symm⟩
 · rintro ⟨c,rfl⟩
   change Sα r hr α hα (c • eVec 0)=0
   rw [map_smul]
   suffices Sα r hr α hα (eVec 0)=0 by rw [this,smul_zero]
   ext n;rw [JY];simp [qw]
lemma vs {E F G:Type*}
 [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F] [AddCommGroup G] [Module ℂ G]
 (f:E →ₗ[ℂ] F) (g:F →ₗ[ℂ] G)
 (hf:Kh f) (hfk:kr ℂ (ki f))
 (hgk:kr ℂ (ki g)) :
 kr ℂ (ki (g.comp f)) ∧
  kq ℂ (ki (g.comp f)) =
   kq ℂ (ki f)+kq ℂ (ki g):=by
 let p:ki (g.comp f) →ₗ[ℂ] ki g :=
  { toFun:=fun x=>⟨f x.1,kH.mpr (kH.mp x.2)⟩
    map_add':=fun x y=>kb (map_add f x.1 y.1)
    map_smul':=fun c x=>kb (by simp)}
 have hp_surj:Kh p:=by
  intro y
  obtain ⟨x,hx⟩:=hf y.1
  refine ⟨⟨x,by rw [kH,x1,hx];exact y.2⟩,kb hx⟩
 let eker:ki f ≃ₗ[ℂ] ki p :=
  { toFun:=fun x=>⟨⟨x.1,by rw [kH,x1,kH.mp x.2,map_zero]⟩,
     kb (kH.mp x.2)⟩
    invFun:=fun x=>⟨x.1.1,by
     rw [kH]
     exact congr_arg ky (kH.mp x.2)⟩
    left_inv:=fun _=>rfl
    right_inv:=fun _=>rfl
    map_add':=fun _ _=>rfl
    map_smul':=fun _ _=>rfl}
 haveI:kr ℂ (ki p):=Module.Finite.equiv eker
 haveI:kr ℂ (ki (g.comp f)):=by
  let q:(ki (g.comp f) ⧸ ki p) ≃ₗ[ℂ] ki g :=
   p.quotKerEquivRange.trans (LinearEquiv.ofTop _ (K8.mpr hp_surj))
  haveI:kr ℂ (ki (g.comp f) ⧸ ki p):=Module.Finite.equiv q.symm
  exact Module.Finite.of_submodule_quotient (ki p)
 have h1:=x2 p
 have hr:kq ℂ (ko p)=kq ℂ (ki g):=by
  rw [K8.mpr hp_surj,finrank_top]
 rw [hr,← LinearEquiv.finrank_eq eker] at h1
 exact ⟨inferInstance,by omega⟩
def qP (r:ℝ) (hr:0 < r):List ℂ → (L1 →L[ℂ] L1)
 | []=>KB ℂ L1
 | α :: l=>(vg r hr α).comp (qP r hr l)
def zJ (r:ℝ) (hr:0 < r):∀ (l:List ℂ),(∀ α ∈ l,‖α‖ < r) → (L1 →L[ℂ] L1)
 | [],_=>KB ℂ L1
 | α :: l,h=>(zJ r hr l (fun β hβ=>h β (List.mem_cons_of_mem _ hβ))).comp
  (Sα r hr α (h α List.mem_cons_self))
lemma wx {r:ℝ} (hr:0 < r) :
 ∀ (l:List ℂ) (hl:∀ α ∈ l,‖α‖ < r) (x:L1),
  zJ r hr l hl (qP r hr l x)=x
 | [],_,x=>rfl
 | α :: l,hl,x=>by
  simp only [zJ,qP,pT]
  rw [zZ,wx]
lemma zu {r:ℝ} (hr:0 < r) :
 ∀ (l:List ℂ) (hl:∀ α ∈ l,‖α‖ < r),Kh (zJ r hr l hl)
 | [],_=>Function.surjective_id
 | α :: l,hl=>(zu hr l (fun β hβ=>hl β (List.mem_cons_of_mem _ hβ))).comp
  (Ql hr α (hl α List.mem_cons_self))
lemma Jh {r:ℝ} (hr:0 < r) :
 ∀ (l:List ℂ) (hl:∀ α ∈ l,‖α‖ < r),
  kr ℂ (ki (zJ r hr l hl:L1 →ₗ[ℂ] L1)) ∧
   kq ℂ (ki (zJ r hr l hl:L1 →ₗ[ℂ] L1))=l.length
 | [],_=>by
  have hbot:ki (KB ℂ L1:L1 →ₗ[ℂ] L1)=⊥ :=
   LinearMap.ker_id
  change kr ℂ (ki (KB ℂ L1:L1 →ₗ[ℂ] L1)) ∧
   kq ℂ (ki (KB ℂ L1:L1 →ₗ[ℂ] L1))=0
  rw [hbot];exact ⟨inferInstance,finrank_bot ℂ L1⟩
 | α :: l,hl=>by
  have hα:=hl α List.mem_cons_self
  have hl' : ∀ β ∈ l,‖β‖ < r:=fun β hβ=>hl β (List.mem_cons_of_mem _ hβ)
  have ⟨hfinL,hdimL⟩:=Jh hr l hl'
  have hkerS:=Vi hr α hα
  have hfinS:kr ℂ (ki (Sα r hr α hα : L1 →ₗ[ℂ] L1)):=by
   rw [hkerS];exact inferInstance
  have hdimS:kq ℂ (ki (Sα r hr α hα : L1 →ₗ[ℂ] L1))=1:=by
   rw [hkerS];exact finrank_span_singleton (by intro h;have:=Ws 0;rw [h,norm_zero] at this;norm_num at this)
  have ⟨hfin,hdim⟩:=vs
   (Sα r hr α hα : L1 →ₗ[ℂ] L1) (zJ r hr l hl' : L1 →ₗ[ℂ] L1)
   (Ql hr α hα) hfinS hfinL
  refine ⟨hfin,?_⟩
  change kq ℂ (ki ((zJ r hr l hl' : L1 →ₗ[ℂ] L1).comp
   (Sα r hr α hα : L1 →ₗ[ℂ] L1)))=l.length+1
  rw [hdim,hdimS,hdimL,add_comm]
def vA (c:ℂ) (n:ℕ):ℂ:=c^n / (n.factorial:ℂ)
lemma Jj (c:ℂ) {r:ℝ} (hr:0 ≤ r):InE r (vA c) :=
 JH c hr
def QB (r:ℝ) (hr:0 < r) (v:ℕ → ℂ) (hv:InE r v):L1 →L[ℂ] L1 :=
 Pk
  { toFun:=fun x=>z3 r hr (jN v (jq r x))
     (jX hr hv (we hr x) (fun _ hk=>absurd hk (K6 _))).1
    map_add':=fun x y=>by
     ext n
     change (r:ℂ)^n*jN v (jq r (x+y)) n =
      (r:ℂ)^n*jN v (jq r x) n+(r:ℂ)^n*jN v (jq r y) n
     cases n with
     | zero=>simp [jN]
     | succ m =>
      simp only [jN,kB,← kD]
      refine kd rfl fun p _=>?_
      simp only [jq,lp.coeFn_add,KC,add_div];ring
    map_smul':=fun c x=>by
     ext n
     change (r:ℂ)^n*jN v (jq r (c • x)) n =
      c*((r:ℂ)^n*jN v (jq r x) n)
     cases n with
     | zero=>simp [jN]
     | succ m =>
      simp only [jN,kB]
      refine kd rfl fun p _=>?_
      simp only [jq,lp.coeFn_smul,Kn,smul_eq_mul,mul_div_assoc];ring}
  (r*q7 r v) fun x=>by
   have hs:=(jX hr hv (we hr x) (fun _ hk=>absurd hk (K6 _))).1
   change ‖z3 r hr (jN v (jq r x)) hs‖ ≤ _
   rw [VC]
   have h:=(jX hr hv (we hr x) (fun _ hk=>absurd hk (K6 _))).2
   rw [QC hr x] at h
   simpa [mul_assoc] using h
lemma zA {r:ℝ} (hr:0 < r) (v:ℕ → ℂ) (hv:InE r v) (x:L1) :
 jq r (QB r hr v hv x)=jN v (jq r x) :=
 qG hr _ (jX hr hv (we hr x) (fun _ hk=>absurd hk (K6 _))).1
lemma JO {r:ℝ} (hr:0 < r) (v:ℕ → ℂ) (hv:InE r v) {N:ℕ}
 {x:L1} (hx:x ∈ jR N) :
 ‖QB r hr v hv x‖ ≤ (r / (N+1:ℝ))*q7 r v*‖x‖:=by
 let hs:=(jX hr hv (we hr x) (fun _ hk=>absurd hk (K6 _))).1
 change ‖z3 r hr (jN v (jq r x)) hs‖ ≤ _
 rw [VC]
 have hvan:∀ k < N,jq r x k=0:=fun k hk=>by simp [jq,hx k hk]
 have h:=(jX hr hv (we hr x) hvan).2
 rwa [QC hr x] at h
def Q1 {s:ℕ} (b:Fin s → B) (c:Fin s → ℂ) (n:ℕ):ℂ :=
 ∑ j:Fin s,ka 0 (b j).1*vA (c j) n
lemma Qm {s:ℕ} (r:ℝ) (hr:0 ≤ r) (b:Fin s → B) (c:Fin s → ℂ) :
 InE r (Q1 b c):=by
 have hs:Summable (fun n:ℕ=>∑ j:Fin s,‖ka 0 (b j).1‖*(‖vA (c j) n‖*r^n)) :=
  summable_sum fun j _=>(JH (c j) hr).mul_left _
 refine hs.of_nonneg_of_le (fun _=>mul_nonneg (norm_nonneg _) (pow_nonneg hr _)) fun n=>?_
 calc
  ‖Q1 b c n‖*r^n
   ≤ (∑ j:Fin s,‖ka 0 (b j).1*vA (c j) n‖)*r^n :=
    mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hr _)
  _ = ∑ j:Fin s,‖ka 0 (b j).1‖*(‖vA (c j) n‖*r^n):=by
   rw [kv]
   refine kd rfl fun j _=>by rw [norm_mul,mul_assoc]
def vd {s:ℕ} (r:ℝ) (hr:0 < r) (hr1:r < 1) (b:Fin s → B) (c:Fin s → ℂ):L1 →L[ℂ] L1 :=
 qk r hr (Q1 b c) (Qm r hr.le b c) +
 ∑ j:Fin s,(QB r hr (jg (b j).1) ((b j).2 r hr hr1)).comp
  (qk r hr (vA (c j)) (Jj (c j) hr.le))
def WG {s:ℕ} (r:ℝ) (hr:0 < r) (hr1:r < 1) (b:Fin s → B) (c:Fin s → ℂ):L1 →L[ℂ] L1 :=
 ∑ j:Fin s,(QB r hr (jg (b j).1) ((b j).2 r hr hr1)).comp
  (qk r hr (vA (c j)) (Jj (c j) hr.le))
lemma Qo {s:ℕ} {r:ℝ} (hr:0 < r) (hr1:r < 1) (b:Fin s → B) (c:Fin s → ℂ)
 {N:ℕ} {x:L1} (hx:x ∈ jR N) :
 ‖WG r hr hr1 b c x‖ ≤
  ((∑ j:Fin s,r*q7 r (jg (b j).1)*q7 r (vA (c j))) / (N+1:ℝ))*‖x‖:=by
 simp only [WG,Pl,pT]
 calc
  ‖∑ j:Fin s,QB r hr (jg (b j).1) ((b j).2 r hr hr1)
   (qk r hr (vA (c j)) (JH (c j) hr.le) x)‖
   ≤ ∑ j:Fin s,‖QB r hr (jg (b j).1) ((b j).2 r hr hr1)
    (qk r hr (vA (c j)) (JH (c j) hr.le) x)‖:=norm_sum_le _ _
  _ ≤ ∑ j:Fin s,(r / (N+1:ℝ))*q7 r (jg (b j).1) *
   ‖qk r hr (vA (c j)) (JH (c j) hr.le) x‖ :=
   Ky fun j _ =>
    JO hr _ _ (JX hr _ _ N hx)
  _ ≤ ∑ j:Fin s,(r / (N+1:ℝ))*q7 r (jg (b j).1) *
   (q7 r (vA (c j))*‖x‖) :=
   Ky fun j _ =>
    mul_le_mul_of_nonneg_left
     (Vw hr (vA (c j)) (JH (c j) hr.le) x)
     (mul_nonneg (div_nonneg hr.le (by positivity)) (wt hr.le _))
  _ = ((∑ j:Fin s,r*q7 r (jg (b j).1)*q7 r (vA (c j))) / (N+1:ℝ))*‖x‖:=by
   rw [x3,kv]
   refine kd rfl fun j _=>by ring
lemma qY {s:ℕ} {r:ℝ} (hr:0 < r) (hr1:r < 1)
 (b:Fin s → B) (c:Fin s → ℂ) (f:B) (hf0:ka 0 f.1=0) :
 jq r (vd r hr hr1 b c (z3 r hr (jg f.1) (f.2 r hr hr1))) =
  jg (∑ j:Fin s,(b j).1*jl (c j) f.1):=by
 ext n
 have hbor_sum:jg (∑ j:Fin s,(b j).1*jl (c j) f.1) n =
  ∑ j:Fin s,jg ((b j).1*jl (c j) f.1) n:=by
  have:∀ (t:Finset (Fin s)) (F:Fin s → PowerSeries ℂ),
   jg (∑ j ∈ t,F j) n=∑ j ∈ t,jg (F j) n:=by
   intro t F;classical
   induction t using kz with
   | empty=>simp [jg]
   | insert a t ha ih=>rw [km ha,vX,ih,km ha]
  exact this _ _
 rw [hbor_sum]
 simp only [vd,P4,Pl,
  pT]
 have hfrom_add:∀ x y:L1,jq r (x+y) n=jq r x n+jq r y n:=fun x y=>by
  simp [jq,add_div]
 have hfrom_sum:∀ (t:Finset (Fin s)) (F:Fin s → L1),
  jq r (∑ j ∈ t,F j) n=∑ j ∈ t,jq r (F j) n:=by
  intro t F;classical
  induction t using kz with
  | empty=>simp [jq]
  | insert a t ha ih=>rw [km ha,hfrom_add,ih,km ha]
 rw [hfrom_add,hfrom_sum]
 rw [show jq r (qk r hr (Q1 b c) (Qm r hr.le b c) _) n =
  js (Q1 b c) (jq r (z3 r hr (jg f.1) (f.2 r hr hr1))) n from
  congr_fun (qr hr _ _ _) n,qG]
 have hrhs_j:∀ j:Fin s,
  jq r (QB r hr (jg (b j).1) ((b j).2 r hr hr1)
   (qk r hr (vA (c j)) (Jj (c j) hr.le)
    (z3 r hr (jg f.1) (f.2 r hr hr1)))) n =
  jN (jg (b j).1) (js (vA (c j)) (jg f.1)) n:=fun j=>by
  rw [zA,qr,qG]
 simp_rw [hrhs_j]
 have h1:js (Q1 b c) (jg f.1) n =
  ∑ j:Fin s,ka 0 (b j).1*jg (jl (c j) f.1) n:=by
  simp only [js,Q1,kv]
  rw [Kg]
  refine kd rfl fun j _=>?_
  rw [jO,kB]
  refine kd rfl fun p _=>by simp only [vA];ring
 rw [h1,← kD]
 refine kd rfl fun j _=>?_
 rw [wq,jk,hf0,zero_mul,add_zero]
 congr 1;congr 1
 ext k;exact (jO (c j) f.1 k).symm
def VM {s:ℕ} (d:Fin s → ℂ) (c:Fin s → ℂ) (z:ℂ):ℂ :=
 ∑ j:Fin s,d j*kN (c j*z)
lemma vU {s:ℕ} (d c:Fin s → ℂ):Differentiable ℂ (VM d c) :=
 Differentiable.fun_sum fun j _ =>
  (differentiable_const (d j)).mul (Complex.differentiable_exp.comp ((differentiable_const (c j)).mul differentiable_id))
lemma zX {s:ℕ} {d c:Fin s → ℂ} (hc:Ko c) (hd:∃ j,d j ≠ 0) :
 VM d c ≠ 0:=by
 intro hg0
 have hiter:∀ k:ℕ,iteratedDeriv k (VM d c) 0=∑ j:Fin s,d j*(c j)^k:=by
  intro k
  have h1:∀ (ls:Finset (Fin s)),
   iteratedDeriv k (fun z:ℂ=>∑ j ∈ ls,d j*kN (c j*z)) =
    fun z=>∑ j ∈ ls,iteratedDeriv k (fun w:ℂ=>d j*kN (c j*w)) z:=by
   intro ls;classical
   induction ls using kz with
   | empty=>ext z;simp [iteratedDeriv_const]
   | insert a t ha ih =>
    have hd1:ContDiff ℂ k (fun w:ℂ=>d a*kN (c a*w)) :=
     contDiff_const.mul (Complex.contDiff_exp.comp (contDiff_const.mul contDiff_id))
    have hd2:ContDiff ℂ k (fun w:ℂ=>∑ j ∈ t,d j*kN (c j*w)) :=
     ContDiff.sum fun j _=>contDiff_const.mul (Complex.contDiff_exp.comp (contDiff_const.mul contDiff_id))
    ext z
    rw [show (fun w=>∑ j ∈ insert a t,d j*kN (c j*w)) =
     (fun w=>d a*kN (c a*w)+∑ j ∈ t,d j*kN (c j*w)) by
      ext w;exact km ha]
    rw [iteratedDeriv_fun_add hd1.contDiffAt hd2.contDiffAt,congr_fun ih z,km ha]
  have hsum:iteratedDeriv k (VM d c) 0 =
   ∑ j:Fin s,iteratedDeriv k (fun w:ℂ=>d j*kN (c j*w)) 0 :=
   congr_fun (h1 K9) 0
  rw [hsum]
  have hsingle:∀ j:Fin s,
   iteratedDeriv k (fun z:ℂ=>d j*kN (c j*z)) 0=d j*(c j)^k:=by
   intro j
   have hexp:∀ n:ℕ,iteratedDeriv n (fun z:ℂ=>d j*kN (c j*z)) =
    fun z=>d j*(c j)^n*kN (c j*z):=by
    intro n;induction n with
    | zero=>ext z;simp
    | succ n ih =>
     ext z;rw [iteratedDeriv_succ,ih]
     have hd:HasDerivAt (fun w:ℂ=>d j*(c j)^n*kN (c j*w))
      (d j*(c j)^n*(kN (c j*z)*(c j*1))) z :=
      ((hasDerivAt_id z |>.const_mul (c j)).cexp).const_mul _
     rw [hd.deriv];ring
   rw [hexp k];simp
  exact kd rfl fun j _=>hsingle j
 have hzero:∀ k:Fin s,∑ j:Fin s,P5 c j k*d j=0:=by
  intro k
  have h:=hiter k.val
  rw [hg0] at h
  have h0:iteratedDeriv (k:ℕ) (0:ℂ → ℂ) 0=0:=by
   change iteratedDeriv (k:ℕ) (fun _:ℂ=>(0:ℂ)) 0=0
   cases k.val with
   | zero=>simp
   | succ m=>simp [iteratedDeriv_const]
  rw [h0] at h
  simp only [Matrix.vandermonde_apply]
  simpa [mul_comm] using h.symm
 have hmv:x4 (P5 c)ᵀ d=0:=by
  ext k;simpa [x4,dotProduct,Matrix.transpose_apply] using hzero k
 have hdet:(P5 c)ᵀ.det ≠ 0:=by
  rw [Matrix.det_transpose,Matrix.det_vandermonde]
  refine x5.mpr fun i _=>x5.mpr fun j hj=>?_
  exact sub_ne_zero.mpr (hc.ne (ne_of_gt (Finset.mem_Ioi.mp hj)))
 have hd0:d=0:=Matrix.eq_zero_of_mulVec_eq_zero hdet hmv
 obtain ⟨j,hj⟩:=hd
 exact hj (congr_fun hd0 j)
def ji (f:ℂ → ℂ) (n:ℕ):ℂ :=
 iteratedDeriv n f 0 / (n.factorial:ℂ)
lemma j7 {f:ℂ → ℂ} {r R:ℝ} (hr:0 ≤ r) (hrR:r < R)
 (hf:DifferentiableOn ℂ f (Metric.closedBall (0:ℂ) R)) :
 InE r (ji f):=by
 have hR_pos:0 < R:=lt_of_le_of_lt hr hrR
 have hnnR:(0:NNReal) < ⟨R,hR_pos.le⟩:=by exact_mod_cast hR_pos
 have hps:=hf.hasFPowerSeriesOnBall (c:=0) (R:=⟨R,hR_pos.le⟩) hnnR
 obtain ⟨M,hM⟩:=(isCompact_sphere (0:ℂ) R).exists_bound_of_continuousOn
  (hf.continuousOn.mono Metric.sphere_subset_closedBall)
 have hM0:0 ≤ M:=by
  have hmem:(R:ℂ) ∈ Metric.sphere (0:ℂ) R:=by simp [abs_of_pos hR_pos]
  exact (norm_nonneg _).trans (hM _ hmem)
 have hc_bound:∀ n:ℕ,‖ji f n‖ ≤ M / R^n:=by
  intro n
  have h1:ji f n=cauchyPowerSeries f 0 R n (fun _=>1):=by
   have hfac:=hps.factorial_smul (1:ℂ) n
   have hfac' : (n.factorial:ℂ)*cauchyPowerSeries f 0 R n (fun _=>1)=iteratedDeriv n f 0:=by
    rw [iteratedDeriv_eq_iteratedFDeriv]
    have h2:=hfac
    rw [nsmul_eq_mul] at h2
    exact h2
   change iteratedDeriv n f 0 / (n.factorial:ℂ)=_
   rw [← hfac',mul_div_cancel_left₀ _ (kF.mpr (kM n))]
  rw [h1,cauchyPowerSeries_apply]
  simp only [smul_eq_mul,norm_mul,norm_inv,Complex.norm_I,mul_one,norm_div]
  have h2pi : ‖(2:ℂ)‖*‖(pC:ℂ)‖=2*pC:=by
   rw [Complex.norm_ofNat,KV,KI Real.pi_pos.le]
  rw [h2pi]
  have hint : ‖∮ z in C((0:ℂ),R),(1 / (z - 0))^n*((z - 0)⁻¹*f z)‖ ≤
   2*pC*R*(M / R^(n+1)):=by
   refine circleIntegral.norm_integral_le_of_norm_le_const hR_pos.le fun z hz=>?_
   have hzn : ‖z‖=R:=by simpa [Metric.mem_sphere,dist_zero_right] using hz
   rw [sub_zero,norm_mul,norm_pow,norm_div,norm_one,norm_mul,norm_inv,hzn]
   calc
    (1 / R)^n*(R⁻¹*‖f z‖)
     ≤ (1 / R)^n*(R⁻¹*M):=by
      gcongr;exact hM z hz
    _ = M / R^(n+1):=by rw [one_div,inv_pow,pow_succ];field_simp [hR_pos.ne']
  calc
   (2*pC)⁻¹*‖∮ z in C((0:ℂ),R),(1 / (z - 0))^n*((z - 0)⁻¹*f z)‖
    ≤ (2*pC)⁻¹*(2*pC*R*(M / R^(n+1))) :=
     mul_le_mul_of_nonneg_left hint (by positivity)
   _ = M / R^n:=by rw [pow_succ];field_simp [Real.pi_pos.ne',hR_pos.ne']
 have hgeom:Summable (fun n:ℕ=>M*(r / R)^n) :=
  (summable_geometric_of_lt_one (div_nonneg hr hR_pos.le) ((div_lt_one hR_pos).mpr hrR)).mul_left M
 refine hgeom.of_nonneg_of_le (fun _=>mul_nonneg (norm_nonneg _) (pow_nonneg hr _)) fun n=>?_
 calc
  ‖ji f n‖*r^n
   ≤ (M / R^n)*r^n:=mul_le_mul_of_nonneg_right (hc_bound n) (pow_nonneg hr _)
  _ = M*(r / R)^n:=by rw [div_pow];ring
lemma QT {f g:ℂ → ℂ} (hf:Differentiable ℂ f) (hg:Differentiable ℂ g) :
 ji (fun z=>f z*g z)=js (ji f) (ji g):=by
 ext n
 have hdf:ContDiffAt ℂ n f 0:=(hf.contDiff (n:=n)).contDiffAt
 have hdg:ContDiffAt ℂ n g 0:=(hg.contDiff (n:=n)).contDiffAt
 rw [ji,iteratedDeriv_fun_mul hdf hdg,js,div_eq_mul_inv,kv,
  Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b=>ji f a*ji g b)]
 refine kd rfl fun j hj=>?_
 have hle:j ≤ n:=pA (kL.mp hj)
 have hfac:=KK hle
 have hf1:(j.factorial:ℂ) ≠ 0:=kF.mpr (kM _)
 have hf2:((n - j).factorial:ℂ) ≠ 0:=kF.mpr (kM _)
 have hfn:(n.factorial:ℂ) ≠ 0:=kF.mpr (kM _)
 have hch:(n.choose j:ℂ)=(n.factorial:ℂ) / ((j.factorial:ℂ)*((n - j).factorial:ℂ)):=by
  rw [eq_div_iff (mul_ne_zero hf1 hf2)]
  exact_mod_cast (by linarith [hfac]:n.choose j*(j.factorial*(n - j).factorial)=n.factorial)
 simp only [ji,hch];field_simp [hf1,hf2,hfn]
lemma zI {s:ℕ} (d c:Fin s → ℂ):ji (VM d c)=Q1 (fun j=>⟨d j |> ku,V3 _⟩) c:=by
 ext n
 rw [ji,Q1]
 have hsum:iteratedDeriv n (VM d c) 0=∑ j:Fin s,d j*(c j)^n:=by
  have:∀ (t:Finset (Fin s)),
   iteratedDeriv n (fun z:ℂ=>∑ j ∈ t,d j*kN (c j*z)) 0 =
    ∑ j ∈ t,d j*(c j)^n:=by
   intro t;classical
   induction t using kz with
   | empty=>simp [iteratedDeriv_const]
   | insert a t ha ih =>
    have hd1:ContDiffAt ℂ n (fun w:ℂ=>d a*kN (c a*w)) 0 :=
     (contDiff_const.mul (Complex.contDiff_exp.comp (contDiff_const.mul contDiff_id))).contDiffAt
    have hd2:ContDiffAt ℂ n (fun w:ℂ=>∑ j ∈ t,d j*kN (c j*w)) 0 :=
     (ContDiff.sum fun j _=>contDiff_const.mul (Complex.contDiff_exp.comp (contDiff_const.mul contDiff_id))).contDiffAt
    rw [show (fun w=>∑ j ∈ insert a t,d j*kN (c j*w)) =
     (fun w=>d a*kN (c a*w)+∑ j ∈ t,d j*kN (c j*w)) by
      ext w;exact km ha]
    rw [iteratedDeriv_fun_add hd1 hd2,ih,km ha]
    congr 1
    have hexp:∀ k:ℕ,iteratedDeriv k (fun z:ℂ=>d a*kN (c a*z)) =
     fun z=>d a*(c a)^k*kN (c a*z):=by
     intro k;induction k with
     | zero=>ext z;simp
     | succ k ihk =>
      ext z;rw [iteratedDeriv_succ,ihk]
      have hd:HasDerivAt (fun w:ℂ=>d a*(c a)^k*kN (c a*w))
       (d a*(c a)^k*(kN (c a*z)*(c a*1))) z :=
       ((hasDerivAt_id z |>.const_mul (c a)).cexp).const_mul _
      rw [hd.deriv];ring
    rw [hexp n];simp
  exact this K9
 rw [hsum,div_eq_mul_inv,kv]
 refine kd rfl fun j _=>by simp [vA,div_eq_mul_inv,mul_assoc]
lemma z5 (α : ℂ):ji (fun z:ℂ=>z - α)=vG α:=by
 ext n;match n with
 | 0=>simp [ji,vG]
 | 1=>simp [ji,vG,iteratedDeriv_succ]
 | m+2 =>
  simp only [ji,vG]
  have h1:deriv (fun z:ℂ=>z - α)=fun _=>1:=by ext z;simp
  rw [show m+2=(m+1)+1 by omega,iteratedDeriv_succ',h1,iteratedDeriv_const]
  simp
lemma jx {g:ℂ → ℂ} (hg:Differentiable ℂ g) (hgnz:g ≠ 0) (r:ℝ) :
 {z ∈ Metric.closedBall (0:ℂ) r | g z=0}.Finite:=by
 have han:AnalyticOnNhd ℂ g P6:=hg.differentiableOn.analyticOnNhd isOpen_univ
 have hcl:IsClosed {z ∈ Metric.closedBall (0:ℂ) r | g z=0} :=
  Metric.isClosed_closedBall.inter (isClosed_eq hg.continuous continuous_const)
 have hcomp:IsCompact {z ∈ Metric.closedBall (0:ℂ) r | g z=0} :=
  (isCompact_closedBall (0:ℂ) r).of_isClosed_subset hcl (fun _ h=>h.1)
 refine hcomp.finite ?_
 rw [isDiscrete_iff_nhdsWithin]
 intro z hz
 have hne:∀ᶠ w in nhdsWithin z {z}ᶜ,g w ≠ 0:=by
  rcases (han z trivial).eventually_eq_zero_or_eventually_ne_zero with h0 | hne
  · exfalso
    have hfreq:∃ᶠ w in nhdsWithin z {z}ᶜ,g w=0 :=
     (h0.filter_mono nhdsWithin_le_nhds).frequently
    have heq:=han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ trivial hfreq
    exact hgnz (funext fun w=>heq trivial)
  · exact hne
 apply le_antisymm _ (pure_le_nhdsWithin hz)
 intro s hs
 rw [Filter.mem_pure] at hs
 have hbot:∀ᶠ w in nhdsWithin z ({z ∈ Metric.closedBall (0:ℂ) r | g z=0} \ {z}),False:=by
  have hmem:{z ∈ Metric.closedBall (0:ℂ) r | g z=0} \ {z} ∈
   nhdsWithin z ({z ∈ Metric.closedBall (0:ℂ) r | g z=0} \ {z}):=self_mem_nhdsWithin
  filter_upwards [hne.filter_mono (nhdsWithin_mono z fun _ h=>h.2),hmem] with w hw1 hw2
  exact hw1 hw2.1.2
 rw [Filter.eventually_iff,mem_nhdsWithin_iff_exists_mem_nhds_inter] at hbot
 obtain ⟨U,hU,hUsub⟩:=hbot
 refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨U,hU,fun w ⟨hwU,hwS⟩=>?_⟩
 by_cases hwz:w=z
 · exact hwz ▸ hs
 · exact False.elim (hUsub ⟨hwU,hwS,hwz⟩)
lemma JK {g:ℂ → ℂ} (hg:Differentiable ℂ g) (hgnz:g ≠ 0)
 {r:ℝ} (hbdry:∀ z:ℂ,‖z‖=r → g z ≠ 0) :
 ∃ (l:List ℂ) (a:ℂ → ℂ),
  (∀ α ∈ l,‖α‖ < r) ∧ Differentiable ℂ a ∧
  (∀ z ∈ Metric.closedBall (0:ℂ) r,a z ≠ 0) ∧
  (∀ z:ℂ,g z=l.foldr (fun α acc=>(z - α)*acc) (a z)):=by
 have hfin:=jx hg hgnz r
 have hpeel:∀ (f:ℂ → ℂ),Differentiable ℂ f → ∀ α : ℂ,f α=0 →
  ∃ h:ℂ → ℂ,Differentiable ℂ h ∧ ∀ z:ℂ,f z=(z - α)*h z:=by
  intro f hf α hfα
  refine ⟨dslope f α,
   differentiableOn_univ.mp ((Complex.differentiableOn_dslope Filter.univ_mem).mpr hf.differentiableOn),?_⟩
  intro z
  by_cases h:z=α
  · subst h;simp [hfα]
  · simp [dslope_of_ne f h,slope_def_field,hfα,mul_div_cancel₀ _ (sub_ne_zero.mpr h)]
 have hord:∀ (f:ℂ → ℂ),Differentiable ℂ f → f ≠ 0 → ∀ α : ℂ,
  ∃ m:ℕ,iteratedDeriv m f α ≠ 0 ∧ ∀ k < m,iteratedDeriv k f α=0:=by
  intro f hf hfnz α
  by_contra hno
  push Not at hno
  have hall:∀ n:ℕ,iteratedDeriv n f α=0:=by
   intro n
   induction n using pU with
   | _ n ih =>
    by_contra hne
    obtain ⟨k,hk,hkne⟩:=hno n hne
    exact hkne (ih k hk)
  have han:AnalyticOnNhd ℂ f P6:=hf.differentiableOn.analyticOnNhd isOpen_univ
  have hps:=(han α trivial).hasFPowerSeriesAt
  have hev0:∀ᶠ z in nhds α,f z=0:=by
   have hts:=hps.eventually_hasSum
   have h0:∀ n:ℕ,FormalMultilinearSeries.ofScalars ℂ (fun k=>iteratedDeriv k f α / (k.factorial:ℂ)) n=0:=by
    intro n;ext v;simp [FormalMultilinearSeries.ofScalars,hall n]
   have hshift:∀ᶠ z in nhds α,z - α ∈ {y:ℂ | HasSum (fun _:ℕ=>(0:ℂ)) (f (α+y))}:=by
    have hcont:ContinuousAt (fun z:ℂ=>z - α) α:=continuous_id.sub continuous_const |>.continuousAt
    have hmem:∀ᶠ y in nhds (0:ℂ),HasSum (fun _:ℕ=>(0:ℂ)) (f (α+y)) :=
     hts.mono fun y hy=>by simpa [h0] using hy
    exact hcont.tendsto.eventually (by simpa using hmem)
   exact hshift.mono fun z hz=>by
    simpa [add_sub_cancel] using hz.unique hasSum_zero
  have heq:=han.eqOn_zero_of_preconnected_of_frequently_eq_zero
   isPreconnected_univ trivial (hev0.filter_mono nhdsWithin_le_nhds).frequently
  exact hfnz (funext fun w=>heq trivial)
 let S₀:=hfin.toFinset
 let ordOf:(ℂ → ℂ) → ℂ → ℕ:=fun f α =>
  if h:∃ m,iteratedDeriv m f α ≠ 0 then kS h else 0
 have hord_pos:∀ (f:ℂ → ℂ),Differentiable ℂ f → f ≠ 0 → ∀ α : ℂ,f α=0 → 0 < ordOf f α:=by
  intro f hf hfnz α hfα
  have hex:∃ m,iteratedDeriv m f α ≠ 0:=let ⟨m,hm,_⟩:=hord f hf hfnz α;⟨m,hm⟩
  simp only [ordOf,dif_pos hex]
  exact Pm fun h0=>by
   have:=Kz hex;rw [h0] at this;exact this hfα
 have hord_peel:∀ (f h:ℂ → ℂ),Differentiable ℂ f → f ≠ 0 → Differentiable ℂ h →
  ∀ α β : ℂ,(∀ z,f z=(z - α)*h z) →
   ordOf h β=if β=α then ordOf f α - 1 else ordOf f β:=by
  intro f h hf hfnz hh α β hfh
  have hhnz:h ≠ 0:=fun h0=>hfnz (funext fun z=>by simp [hfh z,h0])
  have hleib:∀ n:ℕ,iteratedDeriv n f β=(β - α)*iteratedDeriv n h β+(n:ℂ)*iteratedDeriv (n - 1) h β:=by
   intro n
   have h1:ContDiffAt ℂ n (fun z:ℂ=>z - α) β:=(contDiff_id.sub contDiff_const).contDiffAt
   have h2:ContDiffAt ℂ n h β:=(hh.contDiff (n:=n)).contDiffAt
   rw [show f=fun z=>(z - α)*h z from funext hfh,iteratedDeriv_fun_mul h1 h2]
   cases n with
   | zero=>simp
   | succ m =>
    rw [pp]
    simp only [Ph,P7,one_mul,iteratedDeriv_zero,pV]
    rw [pp]
    have htail:∑ k ∈ kk m,
     ↑((m+1).choose (k+2))*iteratedDeriv (k+2) (fun z:ℂ=>z - α) β *
      iteratedDeriv (m+1 - (k+2)) h β=0 :=
     kw fun k _=>by
      have hd:deriv (fun z:ℂ=>z - α)=fun _=>1:=by ext z;simp
      rw [show k+2=(k+1)+1 by omega,iteratedDeriv_succ',hd,iteratedDeriv_const]
      simp
    have hd1:iteratedDeriv 1 (fun z:ℂ=>z - α) β=1:=by simp [iteratedDeriv_succ]
    simp only [htail,zero_add,hd1,P8,mul_one,KO]
    ring
  have hexF:∃ m,iteratedDeriv m f β ≠ 0:=let ⟨m,hm,_⟩:=hord f hf hfnz β;⟨m,hm⟩
  have hexH:∃ m,iteratedDeriv m h β ≠ 0:=let ⟨m,hm,_⟩:=hord h hh hhnz β;⟨m,hm⟩
  by_cases hba : β=α
  · subst hba
    have hexFA:∃ m,iteratedDeriv m f β ≠ 0:=hexF
    simp only [if_pos rfl,ordOf,dif_pos hexH,dif_pos hexFA]
    have hrel:∀ n:ℕ,iteratedDeriv (n+1) f β=((n+1:ℕ):ℂ)*iteratedDeriv n h β:=fun n=>by
     simpa using hleib (n+1)
    have hne_c:∀ n:ℕ,iteratedDeriv (n+1) f β ≠ 0 ↔ iteratedDeriv n h β ≠ 0:=fun n=>by
     rw [hrel n,mul_ne_zero_iff]
     exact ⟨fun h=>h.2,fun h=>⟨kF.mpr (KN n),h⟩⟩
    have hf0:iteratedDeriv 0 f β=0:=by simp [hfh β]
    have hm_pos:0 < kS hexFA:=Pm fun h0=>by
     have:=Kz hexFA;rw [h0] at this;exact this hf0
    apply le_antisymm
    · refine x6 hexH ?_
      apply (hne_c (kS hexFA - 1)).mp
      rw [show kS hexFA - 1+1=kS hexFA by omega]
      exact Kz hexFA
    · have hle:=x6 hexFA ((hne_c (kS hexH)).mpr (Kz hexH))
      exact Nat.sub_le_of_le_add hle
  · simp only [if_neg hba,ordOf,dif_pos hexH,dif_pos hexF]
    have hsub_ne : β - α ≠ 0:=sub_ne_zero.mpr hba
    have hiff:∀ n:ℕ,(∀ k < n,iteratedDeriv k h β=0) →
     (iteratedDeriv n f β ≠ 0 ↔ iteratedDeriv n h β ≠ 0):=fun n hprev=>by
     rw [hleib n]
     cases n with
     | zero=>simp [mul_ne_zero_iff,hsub_ne]
     | succ m =>
      rw [KO,hprev m (po m),mul_zero,add_zero,mul_ne_zero_iff]
      exact ⟨fun h=>h.2,fun h=>⟨hsub_ne,h⟩⟩
    apply le_antisymm
    · by_contra hlt;push Not at hlt
      have hprev:∀ k < kS hexF,iteratedDeriv k h β=0:=fun k hk =>
       not_not.mp (KG hexH (lt_trans hk hlt))
      have hzero:iteratedDeriv (kS hexF) h β=0 :=
       not_not.mp (KG hexH hlt)
      exact ((hiff _ hprev).mp (Kz hexF)) hzero
    · by_contra hlt;push Not at hlt
      have hprev:∀ k < kS hexH,iteratedDeriv k h β=0:=fun k hk =>
       not_not.mp (KG hexH hk)
      have hprevF:∀ k < kS hexH,iteratedDeriv k f β=0:=fun k hk=>by
       rw [hleib k,hprev k hk,mul_zero,zero_add]
       cases k with
       | zero=>simp
       | succ m=>rw [KO,hprev m (Nat.lt_of_succ_lt hk),mul_zero]
      have hzero:=not_not.mp (KG hexF hlt)
      exact ((hiff _ hprev).mpr (Kz hexH)) hzero
 have hmain:∀ (N:ℕ) (f:ℂ → ℂ),Differentiable ℂ f → f ≠ 0 →
  (∀ z ∈ Metric.closedBall (0:ℂ) r,f z=0 → z ∈ S₀) →
  (∀ z:ℂ,‖z‖=r → f z ≠ 0) →
  (∑ z ∈ S₀,ordOf f z) ≤ N →
  ∃ (l:List ℂ) (a:ℂ → ℂ),
   (∀ α ∈ l,‖α‖ < r) ∧ Differentiable ℂ a ∧
   (∀ z ∈ Metric.closedBall (0:ℂ) r,a z ≠ 0) ∧
   (∀ z:ℂ,f z=l.foldr (fun α acc=>(z - α)*acc) (a z)):=by
  intro N
  induction N with
  | zero =>
   intro f hf hfnz hsub _ hsum
   refine ⟨[],f,by simp,hf,?_,fun _=>rfl⟩
   intro z hz hfz
   have hzS:z ∈ S₀:=hsub z hz hfz
   have hpos:0 < ordOf f z:=hord_pos f hf hfnz z hfz
   have hle:ordOf f z ≤ ∑ w ∈ S₀,ordOf f w :=
    x7 (fun _ _=>KD _) hzS
   omega
  | succ N ih =>
   intro f hf hfnz hsub hbd hsum
   by_cases hex:∃ z ∈ Metric.closedBall (0:ℂ) r,f z=0
   · obtain ⟨α,hαb,hα0⟩:=hex
     have hαS : α ∈ S₀:=hsub α hαb hα0
     have hα_lt : ‖α‖ < r:=by
      have hle : ‖α‖ ≤ r:=by simpa [Metric.mem_closedBall,dist_zero_right] using hαb
      exact lt_of_le_of_ne hle fun heq=>hbd α heq hα0
     obtain ⟨h,hh,hfh⟩:=hpeel f hf α hα0
     have hhnz:h ≠ 0:=fun h0=>hfnz (funext fun z=>by simp [hfh z,h0])
     have hsub' : ∀ z ∈ Metric.closedBall (0:ℂ) r,h z=0 → z ∈ S₀:=fun z hz hh0 =>
      hsub z hz (by simp [hfh z,hh0])
     have hbd' : ∀ z:ℂ,‖z‖=r → h z ≠ 0:=fun z hz hh0 =>
      hbd z hz (by simp [hfh z,hh0])
     have hsum' : ∑ z ∈ S₀,ordOf h z ≤ N:=by
      have hpeel_eq:∑ z ∈ S₀,ordOf h z=(∑ z ∈ S₀,ordOf f z) - 1:=by
       have h1:∀ z ∈ S₀,ordOf h z=if z=α then ordOf f α - 1 else ordOf f z :=
        fun z _=>hord_peel f h hf hfnz hh α z hfh
       have hsplit:(∑ z ∈ S₀,if z=α then ordOf f α - 1 else ordOf f z) =
        (ordOf f α - 1)+∑ z ∈ S₀.erase α,ordOf f z:=by
        rw [← Pn S₀ _ hαS]
        simp only [if_pos rfl]
        congr 1
        refine kd rfl fun z hz=>if_neg (Finset.ne_of_mem_erase hz)
       rw [kd rfl h1,hsplit]
       have htot:=Pn S₀ (ordOf f) hαS
       have hpos:=hord_pos f hf hfnz α hα0
       omega
      omega
     obtain ⟨l,a,hl,ha,haz,hfa⟩:=ih h hh hhnz hsub' hbd' hsum'
     refine ⟨α :: l,a,?_,ha,haz,fun z=>by simp [hfh z,hfa z]⟩
     intro β hβ
     rcases List.mem_cons.mp hβ with rfl | hβ'
     · exact hα_lt
     · exact hl β hβ'
   · push Not at hex
     exact ⟨[],f,by simp,hf,hex,fun _=>rfl⟩
 exact hmain (∑ z ∈ S₀,ordOf g z) g hg hgnz
  (fun z hz hgz=>hfin.mem_toFinset.mpr ⟨hz,hgz⟩) hbdry le_rfl
lemma Qj {f g:ℂ → ℂ} {n:ℕ} (hf:ContDiffAt ℂ n f 0) (hg:ContDiffAt ℂ n g 0) :
 ji (fun z=>f z*g z) n=js (ji f) (ji g) n:=by
 rw [ji,iteratedDeriv_fun_mul hf hg,js,div_eq_mul_inv,kv,
  Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b=>ji f a*ji g b)]
 refine kd rfl fun j hj=>?_
 have hle:j ≤ n:=pA (kL.mp hj)
 have hfac:=KK hle
 have hf1:(j.factorial:ℂ) ≠ 0:=kF.mpr (kM _)
 have hf2:((n - j).factorial:ℂ) ≠ 0:=kF.mpr (kM _)
 have hfn:(n.factorial:ℂ) ≠ 0:=kF.mpr (kM _)
 have hch:(n.choose j:ℂ)=(n.factorial:ℂ) / ((j.factorial:ℂ)*((n - j).factorial:ℂ)):=by
  rw [eq_div_iff (mul_ne_zero hf1 hf2)]
  exact_mod_cast (by linarith [hfac]:n.choose j*(j.factorial*(n - j).factorial)=n.factorial)
 simp only [ji,hch];field_simp [hf1,hf2,hfn]
lemma JT {s:ℕ} {r:ℝ} (hr:0 < r) (hr1:r < 1)
 (b:Fin s → B) (c:Fin s → ℂ) (hc:Ko c)
 (hd:∃ j,ka 0 (b j).1 ≠ 0)
 (hbdry:∀ z:ℂ,‖z‖=r → VM (fun j=>ka 0 (b j).1) c z ≠ 0) :
 ∃ q:ℕ,
  q ≤ (jx (vU (fun j=>ka 0 (b j).1) c)
   (zX hc hd) 1).toFinset.sum (fun α =>
    if h:∃ m,iteratedDeriv m (VM (fun j=>ka 0 (b j).1) c) α ≠ 0
    then kS h else 0) ∧
  (∀ (hno:∀ z:ℂ,‖z‖ < r → VM (fun j=>ka 0 (b j).1) c z ≠ 0),q=0) ∧
  kr ℂ (ki (vd r hr hr1 b c:L1 →ₗ[ℂ] L1)) ∧
  kr ℂ (L1 ⧸ ko (vd r hr hr1 b c:L1 →ₗ[ℂ] L1)) ∧
  kq ℂ (L1 ⧸ ko (vd r hr hr1 b c:L1 →ₗ[ℂ] L1)) =
   q+kq ℂ (ki (vd r hr hr1 b c:L1 →ₗ[ℂ] L1)):=by
 let d:=fun j=>ka 0 (b j).1
 let g:=VM d c
 have hg_diff:=vU d c
 have hg_nz:=zX hc hd
 obtain ⟨l,a,hl_lt,ha_diff,ha_nz,hg_fac⟩:=JK hg_diff hg_nz hbdry
 have hcomp:=isCompact_closedBall (0:ℂ) r
 have hopen:IsOpen {z:ℂ | a z ≠ 0}:=isOpen_ne.preimage ha_diff.continuous
 obtain ⟨δ,hδ,hsub_δ⟩:=hcomp.exists_thickening_subset_open hopen (fun z hz=>ha_nz z hz)
 have ha_nz_R:∀ z ∈ Metric.closedBall (0:ℂ) (r+δ / 2),a z ≠ 0:=by
  intro z hz
  apply hsub_δ
  rw [Metric.mem_thickening_iff]
  by_cases hzr : ‖z‖ ≤ r
  · exact ⟨z,by simpa [Metric.mem_closedBall,dist_zero_right] using hzr,by simpa using hδ⟩
  · push Not at hzr
    refine ⟨(r / ‖z‖ : ℝ) • z,?_,?_⟩
    · simp only [Metric.mem_closedBall,dist_zero_right,norm_smul,KI (div_nonneg hr.le (by linarith)),
       div_mul_cancel₀ _ (by linarith : ‖z‖ ≠ 0),le_refl]
    · rw [dist_eq_norm]
      have heq:z - (r / ‖z‖ : ℝ) • z=((‖z‖ - r) / ‖z‖ : ℝ) • z:=by
       have hz_ne : ‖z‖ ≠ 0:=by linarith
       calc
        z - (r / ‖z‖ : ℝ) • z=(1:ℝ) • z - (r / ‖z‖ : ℝ) • z:=by rw [one_smul]
        _ = (1 - r / ‖z‖) • z:=(sub_smul (1:ℝ) (r / ‖z‖) z).symm
        _ = ((‖z‖ - r) / ‖z‖ : ℝ) • z:=by congr 1;field_simp [hz_ne]
      rw [heq,norm_smul,KI (div_nonneg (by linarith) (by linarith)),
       div_mul_cancel₀ _ (by linarith : ‖z‖ ≠ 0)]
      have hle : ‖z‖ ≤ r+δ / 2:=by simpa [Metric.mem_closedBall,dist_zero_right] using hz
      linarith
 have ha_inE:InE r (ji a) :=
  j7 (R:=r+δ / 2) hr.le (by linarith) ha_diff.differentiableOn
 have hinva_diff:DifferentiableOn ℂ (fun z=>(a z)⁻¹) (Metric.closedBall (0:ℂ) (r+δ / 2)) :=
  (ha_diff.differentiableOn).inv ha_nz_R
 have hinva_inE:InE r (ji (fun z=>(a z)⁻¹)) :=
  j7 hr.le (by linarith) hinva_diff
 have hinva_cd:∀ n:ℕ,ContDiffAt ℂ n (fun z=>(a z)⁻¹) 0:=fun _ =>
  ((hinva_diff.mono Metric.ball_subset_closedBall).contDiffOn Metric.isOpen_ball).contDiffAt
   (Metric.ball_mem_nhds 0 (by linarith))
 let M_a:=qk r hr (ji a) ha_inE
 let M_inva:=qk r hr (ji (fun z=>(a z)⁻¹)) hinva_inE
 let S:L1 →L[ℂ] L1:=(zJ r hr l hl_lt).comp M_inva
 have hprod_id:js (ji (fun z=>(a z)⁻¹)) (ji a) =
  fun n=>if n=0 then 1 else 0:=by
  ext n
  rw [← Qj (hinva_cd n) (ha_diff.contDiff.contDiffAt)]
  have hev:(fun z=>(a z)⁻¹*a z) =ᶠ[nhds (0:ℂ)] fun _=>(1:ℂ):=by
   filter_upwards [Metric.closedBall_mem_nhds (0:ℂ) (by linarith:0 < r+δ / 2)] with z hz
   exact inv_mul_cancel₀ (ha_nz_R z hz)
  rw [ji,Filter.EventuallyEq.iteratedDeriv_eq n hev]
  cases n with
  | zero=>simp
  | succ m=>simp [iteratedDeriv_const]
 have hmul_inva:M_inva.comp M_a=KB ℂ L1:=by
  change (qk r hr _ hinva_inE).comp (qk r hr _ ha_inE)=_
  rw [wL]
  have heq:js (ji (fun z=>(a z)⁻¹)) (ji a) =
   fun n=>if n=0 then (1:ℂ) else 0:=hprod_id
  have hcongr:qk r hr (js (ji (fun z=>(a z)⁻¹)) (ji a))
   (vv hr.le hinva_inE ha_inE) =
   qk r hr (fun n=>if n=0 then (1:ℂ) else 0) (by
    refine (summable_of_ne_finset_zero (s:={0}) ?_).congr (fun _=>rfl)
    intro n hn;simp at hn;simp [hn]):=by
   ext x n;simp [qk,z3,jq,heq]
  exact hcongr.trans (VB hr)
 have hmul_ainv:M_a.comp M_inva=KB ℂ L1:=by
  change (qk r hr _ ha_inE).comp (qk r hr _ hinva_inE)=_
  rw [wL]
  have hcomm:js (ji a) (ji (fun z=>(a z)⁻¹)) =
   js (ji (fun z=>(a z)⁻¹)) (ji a):=by
   ext n;simp only [js]
   refine P9 (xc ℕ ℕ) ?_ (fun p _=>mul_comm _ _)
   intro ⟨i,j⟩;simp [kt,add_comm]
  have hcongr:qk r hr (js (ji a) (ji (fun z=>(a z)⁻¹)))
   (vv hr.le ha_inE hinva_inE) =
   qk r hr (js (ji (fun z=>(a z)⁻¹)) (ji a))
    (vv hr.le hinva_inE ha_inE):=by
   ext x n;simp [qk,z3,jq,hcomm]
  exact hcongr.trans (by rw [← wL];exact hmul_inva)
 have hM_g:qk r hr (Q1 b c) (Qm r hr.le b c)=(qP r hr l).comp M_a:=by
  have hfold_diff:∀ (ls:List ℂ) (f:ℂ → ℂ),Differentiable ℂ f →
   Differentiable ℂ (fun z=>ls.foldr (fun α acc=>(z - α)*acc) (f z)):=by
   intro ls f hf
   induction ls with
   | nil=>exact hf
   | cons α tl ihd=>exact (differentiable_id.sub (differentiable_const α)).mul ihd
  have hfold:∀ (ls:List ℂ) (f:ℂ → ℂ) (hf:Differentiable ℂ f) (hfin:InE r (ji f)),
   qk r hr (ji (fun z=>ls.foldr (fun α acc=>(z - α)*acc) (f z)))
    (j7 (R:=r+δ / 2) hr.le (by linarith) (hfold_diff ls f hf).differentiableOn) =
   (qP r hr ls).comp (qk r hr (ji f) hfin):=by
   intro ls;induction ls with
   | nil=>intro f hf hfin;rfl
   | cons α tl ih =>
    intro f hf hfin
    have htl_diff:Differentiable ℂ (fun z=>tl.foldr (fun β acc=>(z - β)*acc) (f z)) :=
     hfold_diff tl f hf
    have htl_inE:InE r (ji (fun z=>tl.foldr (fun β acc=>(z - β)*acc) (f z))) :=
     j7 (R:=r+δ / 2) hr.le (by linarith) htl_diff.differentiableOn
    have hmul_eq:ji (fun z=>(z - α)*tl.foldr (fun β acc=>(z - β)*acc) (f z)) =
     js (vG α) (ji (fun z=>tl.foldr (fun β acc=>(z - β)*acc) (f z))):=by
     have hlin:Differentiable ℂ (fun z:ℂ=>z - α):=differentiable_id.sub (differentiable_const α)
     rw [QT hlin htl_diff,z5]
    calc
     qk r hr (ji (fun z=>(z - α)*tl.foldr (fun β acc=>(z - β)*acc) (f z))) _
      = (vg r hr α).comp (qk r hr (ji (fun z=>tl.foldr (fun β acc=>(z - β)*acc) (f z))) htl_inE):=by
       change qk r hr _ _ = (qk r hr (vG α) _).comp (qk r hr _ _)
       rw [wL]
       ext x n;simp [qk,z3,jq,hmul_eq]
     _ = (vg r hr α).comp ((qP r hr tl).comp (qk r hr (ji f) hfin)):=by
      rw [ih f hf hfin]
     _ = (qP r hr (α :: tl)).comp (qk r hr (ji f) hfin):=rfl
  have hg_eq:Q1 b c=ji (fun z=>l.foldr (fun α acc=>(z - α)*acc) (a z)):=by
   have h0:Q1 b c=Q1 (fun j=>⟨ku (d j),V3 _⟩) c:=by
    ext n;simp [Q1,d]
   have h1:Q1 b c=ji g:=h0.trans (zI d c).symm
   rw [h1,show g=fun z=>l.foldr (fun α acc=>(z - α)*acc) (a z) from funext hg_fac]
  have hstep:=hfold l a ha_diff ha_inE
  have hcongr:qk r hr (Q1 b c) (Qm r hr.le b c) =
   qk r hr (ji (fun z=>l.foldr (fun α acc=>(z - α)*acc) (a z)))
    (j7 (R:=r+δ / 2) hr.le (by linarith) (hfold_diff l a ha_diff).differentiableOn):=by
   ext x n;simp [qk,z3,jq,hg_eq]
  exact hcongr.trans hstep
 have hS_left:∀ x:L1,S (qk r hr (Q1 b c) (Qm r hr.le b c) x)=x:=by
  intro x
  rw [hM_g]
  change zJ r hr l hl_lt (M_inva (qP r hr l (M_a x)))=x
  have hcomm_z:∀ (ls:List ℂ) (y:L1),M_inva (qP r hr ls y)=qP r hr ls (M_inva y):=by
   intro ls;induction ls with
   | nil=>intro y;rfl
   | cons α tl ih =>
    intro y
    change M_inva (vg r hr α (qP r hr tl y))=vg r hr α (qP r hr tl (M_inva y))
    have hstep:M_inva.comp (vg r hr α)=(vg r hr α).comp M_inva:=by
     change (qk r hr _ _).comp (qk r hr _ _)=(qk r hr _ _).comp (qk r hr _ _)
     rw [wL,wL]
     have hcomm:js (ji (fun z=>(a z)⁻¹)) (vG α) =
      js (vG α) (ji (fun z=>(a z)⁻¹)):=by
      ext n;simp only [js]
      refine P9 (xc ℕ ℕ) ?_ (fun p _=>mul_comm _ _)
      intro ⟨i,j⟩;simp [kt,add_comm]
     ext x n;simp [qk,z3,jq,hcomm]
    calc
     M_inva (vg r hr α (qP r hr tl y))
      = vg r hr α (M_inva (qP r hr tl y)):=by
       exact congr_fun (congr_arg DFunLike.coe hstep) (qP r hr tl y)
     _ = vg r hr α (qP r hr tl (M_inva y)):=by rw [ih]
  rw [hcomm_z,wx]
  exact congr_arg (fun T=>T x) hmul_inva
 have hM_inva_surj:Kh M_inva :=
  fun y=>⟨M_a y,congr_arg (fun T=>T y) hmul_inva⟩
 have hM_inva_inj:Ko M_inva :=
  fun x y hxy=>by
   have:=congr_arg M_a hxy
   simpa using (congr_arg (fun T=>T x) hmul_ainv).symm.trans (this.trans (congr_arg (fun T=>T y) hmul_ainv))
 have hS_surj:Kh S:=(zu hr l hl_lt).comp hM_inva_surj
 have hS_ker:kr ℂ (ki (S:L1 →ₗ[ℂ] L1)) ∧
  kq ℂ (ki (S:L1 →ₗ[ℂ] L1))=l.length:=by
  let eker:ki (S:L1 →ₗ[ℂ] L1) ≃ₗ[ℂ]
   ki (zJ r hr l hl_lt:L1 →ₗ[ℂ] L1) :=
   { toFun:=fun x=>⟨M_inva x.1,x.2⟩
     invFun:=fun y=>⟨M_a y.1,by
      rw [kH]
      change zJ r hr l hl_lt (M_inva (M_a y.1))=0
      rw [show M_inva (M_a y.1)=y.1 from congr_arg (fun T=>T y.1) hmul_inva]
      exact kH.mp y.2⟩
     left_inv:=fun x=>kb (congr_arg (fun T=>T x.1) hmul_ainv)
     right_inv:=fun y=>kb (congr_arg (fun T=>T y.1) hmul_inva)
     map_add':=fun x y=>kb (map_add M_inva x.1 y.1)
     map_smul':=fun c x=>kb (map_smul M_inva c x.1)}
  have ⟨hf,hd⟩:=Jh hr l hl_lt
  exact ⟨Module.Finite.equiv eker.symm,(LinearEquiv.finrank_eq eker).trans hd⟩
 set C_r:=∑ j:Fin s,r*q7 r (jg (b j).1)*q7 r (vA (c j))
 obtain ⟨N,hN⟩:=exists_nat_gt (‖S‖*C_r)
 have hlt1 : ‖S‖*C_r / (N+1:ℝ) < 1:=by
  rw [div_lt_one (by positivity)];linarith
 let Φ:=vd r hr hr1 b c
 let U:=WG r hr hr1 b c
 let Ψ : jR N →L[ℂ] jR N :=
  { toLinearMap :=
     { toFun:=fun x=>⟨j5 N (S (U x.1)),jJ N _⟩
       map_add':=fun x y=>kb (by simp)
       map_smul':=fun c x=>kb (by simp)}
    cont:=((j5 N).continuous.comp (S.continuous.comp (U.continuous.comp continuous_subtype_val))).subtype_mk _}
 have hΨ_norm : ‖Ψ‖ < 1:=by
  have hle : ‖Ψ‖ ≤ ‖S‖*C_r / (N+1:ℝ) :=
   yQ _ (div_nonneg (mul_nonneg (norm_nonneg _)
    (PZ fun j _=>mul_nonneg (mul_nonneg hr.le (wt hr.le _)) (wt hr.le _)))
    (by positivity)) fun x=>by
     change ‖j5 N (S (U x.1))‖ ≤ _
     calc
      ‖j5 N (S (U x.1))‖
       ≤ ‖j5 N‖*‖S (U x.1)‖:=x8 _ _
      _ ≤ 1*(‖S‖*‖U x.1‖):=mul_le_mul (QH N) (x8 _ _)
       (norm_nonneg _) zero_le_one
      _ = ‖S‖*‖U x.1‖:=one_mul _
      _ ≤ ‖S‖*(C_r / (N+1:ℝ)*‖x.1‖) :=
       mul_le_mul_of_nonneg_left (Qo hr hr1 b c x.2) (norm_nonneg _)
      _ = ‖S‖*C_r / (N+1:ℝ)*‖x‖:=by
       change ‖S‖*(C_r / (N+1:ℝ)*‖x.1‖)=‖S‖*C_r / (N+1:ℝ)*‖x.1‖
       ring
  exact lt_of_le_of_lt hle hlt1
 have hinv_unit:IsUnit (KB ℂ (jR N)+Ψ):=by
  have hnorm_neg : ‖-Ψ‖ < 1:=by
   have : ‖-Ψ‖=‖Ψ‖:=norm_neg Ψ
   linarith
  have:=isUnit_one_sub_of_norm_lt_one (x:=-Ψ) hnorm_neg
  simpa [sub_neg_eq_add,yR] using this
 have hPN_eq:∀ x:jR N,
  j5 N (S (Φ x.1))=((KB ℂ (jR N)+Ψ) x).1:=by
  intro x
  change j5 N (S (qk r hr (Q1 b c) _ x.1+U x.1))=x.1+j5 N (S (U x.1))
  rw [map_add,map_add,hS_left x.1,z6 x.2]
 have hPN_bij:pS (fun x:jR N=>(⟨j5 N (S (Φ x.1)),jJ N _⟩:jR N)):=by
  obtain ⟨u,hu⟩:=hinv_unit
  let invU:jR N →L[ℂ] jR N:=(u⁻¹ : (jR N →L[ℂ] jR N)ˣ).val
  constructor
  · intro x y hxy
    have h1:(KB ℂ (jR N)+Ψ) x=(KB ℂ (jR N)+Ψ) y :=
     kb (by rw [← hPN_eq,← hPN_eq];exact congr_arg ky hxy)
    rw [← hu] at h1
    have h2:=congr_arg invU h1
    have hlu:∀ z:jR N,invU (u.val z)=z:=fun z=>by
     change ((u⁻¹*u).val) z=z;simp
    simpa [hlu] using h2
  · intro y
    refine ⟨invU y,kb ?_⟩
    dsimp only
    rw [hPN_eq,← hu]
    change ((u*u⁻¹).val y).1=y.1
    simp
 let T:L1 →ₗ[ℂ] L1:=((j5 N).comp S:L1 →ₗ[ℂ] L1)
 have hT_surj:Kh (fun x:L1=>(⟨T x,jJ N _⟩:jR N)):=by
  intro y
  obtain ⟨x,hx⟩:=hS_surj y.1
  refine ⟨x,kb ?_⟩
  change j5 N (S x)=y.1
  rw [hx,z6 y.2]
 have hfin_kerT_and_dim:kr ℂ (ki T) ∧
  kq ℂ (ki T)=N+l.length:=by
  have ⟨hf,hd⟩:=vs (S:L1 →ₗ[ℂ] L1) (j5 N:L1 →ₗ[ℂ] L1)
   hS_surj hS_ker.1 (JN N)
  refine ⟨hf,?_⟩
  change kq ℂ (ki ((j5 N:L1 →ₗ[ℂ] L1).comp (S:L1 →ₗ[ℂ] L1)))=N+l.length
  rw [hd,hS_ker.2,Jo N,add_comm]
 let W:Submodule ℂ L1:=pW (Φ : L1 →ₗ[ℂ] L1) (jR N)
 have hquot_W:(L1 ⧸ W) ≃ₗ[ℂ] ki T:=by
  let inv:=Function.surjInv hPN_bij.2
  have hinv_spec:∀ y:jR N,j5 N (S (Φ (inv y).1))=y.1:=fun y =>
   congr_arg ky (Function.surjInv_eq hPN_bij.2 y)
  have hinv_lin:∀ x:L1,x - Φ (inv ⟨T x,jJ N _⟩).1 ∈ ki T:=fun x=>by
   rw [kH,map_sub]
   change T x - j5 N (S (Φ (inv ⟨T x,jJ N _⟩).1))=0
   rw [hinv_spec,sub_self]
  have hinv_W:∀ x:jR N,inv ⟨T (Φ x.1),jJ N _⟩=x:=fun x =>
   hPN_bij.1 (kb (hinv_spec ⟨T (Φ x.1),jJ N _⟩))
  let projK:L1 →ₗ[ℂ] ki T :=
   { toFun:=fun x=>⟨x - Φ (inv ⟨T x,jJ N _⟩).1,hinv_lin x⟩
     map_add':=fun x y=>kb <| by
      have:inv ⟨T (x+y),jJ N _⟩ =
       inv ⟨T x,jJ N _⟩+inv ⟨T y,jJ N _⟩:=by
       apply hPN_bij.1;apply kb;dsimp only
       rw [hinv_spec];change T (x+y)=j5 N (S (Φ ((inv _).1+(inv _).1)))
       rw [map_add,map_add,map_add,map_add,hinv_spec,hinv_spec]
      change x+y - Φ (inv ⟨T (x+y),_⟩).1=(x - Φ (inv ⟨T x,_⟩).1)+(y - Φ (inv ⟨T y,_⟩).1)
      rw [this];change x+y - Φ ((inv _).1+(inv _).1)=_;rw [map_add];abel
     map_smul':=fun c x=>kb <| by
      have:inv ⟨T (c • x),jJ N _⟩=c • inv ⟨T x,jJ N _⟩:=by
       apply hPN_bij.1;apply kb;dsimp only
       rw [hinv_spec];change T (c • x)=j5 N (S (Φ (c • (inv _).1)))
       rw [map_smul,map_smul,map_smul,map_smul,hinv_spec]
      change c • x - Φ (inv ⟨T (c • x),_⟩).1=c • (x - Φ (inv ⟨T x,_⟩).1)
      rw [this];change c • x - Φ (c • (inv _).1)=_;rw [map_smul,smul_sub]}
  have hker_projK:ki projK=W:=by
   ext x;constructor
   · intro hx
     have h0:x - Φ (inv ⟨T x,jJ N _⟩).1=0:=congr_arg ky hx
     exact ⟨(inv ⟨T x,jJ N _⟩).1,(inv ⟨T x,jJ N _⟩).2,(sub_eq_zero.mp h0).symm⟩
   · rintro ⟨w,hw,rfl⟩
     apply kb
     change Φ w - Φ (inv ⟨T (Φ w),jJ N _⟩).1=0
     rw [hinv_W ⟨w,hw⟩,sub_self]
  have hsurj_projK:Kh projK:=fun k =>
   ⟨k.1,kb <| by
    have hk0:T k.1=0:=kH.mp k.2
    have hinv0:inv ⟨T k.1,jJ N _⟩=0:=by
     apply hPN_bij.1;apply kb;dsimp only
     rw [hinv_spec];change T k.1=j5 N (S (Φ 0))
     simp [hk0]
    change k.1 - Φ (inv ⟨T k.1,jJ N _⟩).1=k.1
    rw [hinv0];simp⟩
  exact (x9 _ _ hker_projK.symm).trans
   (projK.quotKerEquivRange.trans (LinearEquiv.ofTop _ (K8.mpr hsurj_projK)))
 let ψ : (L1 ⧸ jR N) →ₗ[ℂ] (L1 ⧸ W) :=
  Xa (jR N) W (Φ : L1 →ₗ[ℂ] L1) (fun x hx=>⟨x,hx,rfl⟩)
 have hker_ψ : ki ψ ≃ₗ[ℂ] ki (Φ : L1 →ₗ[ℂ] L1):=by
  have hΦ_inj_tail:∀ x ∈ jR N,Φ x=0 → x=0:=fun x hx hΦ0=>by
   have:=hPN_bij.1 (a₁:=⟨x,hx⟩) (a₂:=0) (kb <| by simp [hΦ0])
   exact congr_arg ky this
  let f:ki (Φ : L1 →ₗ[ℂ] L1) →ₗ[ℂ] ki ψ :=
   { toFun:=fun x=>⟨kO x.1,by
      rw [kH]
      change kO (Φ x.1)=0
      have hx0 : Φ x.1=0:=kH.mp x.2
      rw [hx0,yV]⟩
     map_add':=fun _ _=>rfl
     map_smul':=fun _ _=>rfl}
  refine (LinearEquiv.ofBijective f ⟨?_,?_⟩).symm
  · intro x y hxy
    have hsub:x.1 - y.1 ∈ jR N:=(Ku _).mp (congr_arg ky hxy)
    have hx0 : Φ x.1=0:=kH.mp x.2
    have hy0 : Φ y.1=0:=kH.mp y.2
    have h0 : Φ (x.1 - y.1)=0:=by rw [map_sub,hx0,hy0,sub_self]
    exact kb (sub_eq_zero.mp (hΦ_inj_tail _ hsub h0))
  · intro q
    obtain ⟨x,hx⟩:=k4 _ q.1
    have hΦx : Φ x ∈ W:=by
     have h0 : ψ (kO x)=0:=by rw [hx];exact kH.mp q.2
     exact (kK W).mp h0
    obtain ⟨w,hw,hΦw⟩:=hΦx
    refine ⟨⟨x - w,by
     rw [kH]
     change Φ (x - w)=0
     rw [map_sub,show Φ w=Φ x from hΦw,sub_self]⟩,kb ?_⟩
    change kO (x - w)=q.1
    rw [← hx,Ku];simpa using hw
 have hcoker_ψ : ((L1 ⧸ W) ⧸ ko ψ) ≃ₗ[ℂ] (L1 ⧸ ko (Φ : L1 →ₗ[ℂ] L1)):=by
  let f:(L1 ⧸ W) →ₗ[ℂ] (L1 ⧸ ko (Φ : L1 →ₗ[ℂ] L1)) :=
   Xa W (ko (Φ : L1 →ₗ[ℂ] L1)) LinearMap.id
    (fun _ ⟨w,_,hw⟩=>⟨w,hw⟩)
  have hsurj:Kh f:=fun q=>by
   obtain ⟨x,rfl⟩:=k4 _ q
   exact ⟨kO x,rfl⟩
  have hker:ki f=ko ψ:=by
   ext q
   obtain ⟨x,rfl⟩:=k4 _ q
   constructor
   · intro hx
     have hmem:x ∈ ko (Φ : L1 →ₗ[ℂ] L1):=(kK _).mp hx
     obtain ⟨y,hy⟩:=hmem
     exact ⟨kO y,by change kO (Φ y)=_;exact congr_arg kO hy⟩
   · rintro ⟨p,hp⟩
     obtain ⟨y,rfl⟩:=k4 _ p
     have hsub : Φ y - x ∈ W:=(Ku W).mp hp
     obtain ⟨w,_,hw⟩:=hsub
     rw [kH]
     change kO x=0
     rw [kK]
     exact ⟨y - w,by change Φ (y - w)=x;rw [map_sub,show Φ w=Φ y - x from hw];abel⟩
  exact (x9 _ _ hker.symm).trans
   (f.quotKerEquivRange.trans (LinearEquiv.ofTop _ (K8.mpr hsurj)))
 haveI:kr ℂ (L1 ⧸ jR N):=JP N
 haveI:kr ℂ (ki T):=hfin_kerT_and_dim.1
 haveI:kr ℂ (L1 ⧸ W):=Module.Finite.equiv hquot_W.symm
 haveI:kr ℂ (ki ψ):=Submodule.finiteDimensional_of_le (le_top)
 haveI:kr ℂ (ki (Φ : L1 →ₗ[ℂ] L1)):=Module.Finite.equiv hker_ψ
 haveI:kr ℂ ((L1 ⧸ W) ⧸ ko ψ):=inferInstance
 haveI:kr ℂ (L1 ⧸ ko (Φ : L1 →ₗ[ℂ] L1)):=Module.Finite.equiv hcoker_ψ
 have hrn1:=x2 ψ
 have hrn2:=Submodule.finrank_quotient_add_finrank (ko ψ)
 rw [Jr N,LinearEquiv.finrank_eq hker_ψ] at hrn1
 rw [LinearEquiv.finrank_eq hquot_W,hfin_kerT_and_dim.2,LinearEquiv.finrank_eq hcoker_ψ] at hrn2
 refine ⟨l.length,?_,?_,inferInstance,inferInstance,?_⟩
 ·
  have hlen_le:∀ (ls:List ℂ) (f:ℂ → ℂ),Differentiable ℂ f → f ≠ 0 →
   (∀ α ∈ ls,‖α‖ < r) →
   (∀ z:ℂ,g z=ls.foldr (fun α acc=>(z - α)*acc) (f z)) →
   ls.length ≤ (jx hg_diff hg_nz 1).toFinset.sum (fun α =>
    if h:∃ m,iteratedDeriv m g α ≠ 0 then kS h else 0):=by
   intro ls
   have hgen:∀ (f0:ℂ → ℂ) (hf0:Differentiable ℂ f0) (hf0nz:f0 ≠ 0)
    (ls:List ℂ) (f:ℂ → ℂ),Differentiable ℂ f → f ≠ 0 →
    (∀ α ∈ ls,‖α‖ ≤ 1) →
    (∀ z:ℂ,f0 z=ls.foldr (fun α acc=>(z - α)*acc) (f z)) →
    ls.length ≤ (jx hf0 hf0nz 1).toFinset.sum (fun α =>
     if h:∃ m,iteratedDeriv m f0 α ≠ 0 then kS h else 0):=by
    intro f0 hf0 hf0nz ls
    induction ls generalizing f0 with
    | nil=>intro _ _ _ _ _;exact KD _
    | cons α tl ih =>
     intro f hf hfnz hle hfac
     let f1:ℂ → ℂ:=fun z=>tl.foldr (fun β acc=>(z - β)*acc) (f z)
     have hf1_diff:Differentiable ℂ f1:=by
      have hfd:∀ (ls' : List ℂ) (g' : ℂ → ℂ),Differentiable ℂ g' →
       Differentiable ℂ (fun z=>ls'.foldr (fun β acc=>(z - β)*acc) (g' z)):=by
       intro ls' g' hg'
       induction ls' with
       | nil=>exact hg'
       | cons β tl' ih'=>exact (differentiable_id.sub (differentiable_const β)).mul ih'
      exact hfd tl f hf
     have hf1_nz:f1 ≠ 0:=fun h0=>hf0nz (funext fun z=>by
      have hz:f0 z=(z - α)*f1 z:=hfac z
      simp [hz,h0])
     have hord_eq:∀ (h:ℂ → ℂ),Differentiable ℂ h → h ≠ 0 → ∀ β : ℂ,
      ∃ m,iteratedDeriv m h β ≠ 0:=by
      intro h hh hhnz β
      by_contra hno;push Not at hno
      have han:AnalyticOnNhd ℂ h P6:=hh.differentiableOn.analyticOnNhd isOpen_univ
      have hps:=(han β trivial).hasFPowerSeriesAt
      have hev0:∀ᶠ z in nhds β,h z=0:=by
       have hts:=hps.eventually_hasSum
       have h0:∀ n:ℕ,FormalMultilinearSeries.ofScalars ℂ (fun k=>iteratedDeriv k h β / (k.factorial:ℂ)) n=0:=by
        intro n;ext v;simp [FormalMultilinearSeries.ofScalars,hno n]
       have hshift:∀ᶠ z in nhds β,z - β ∈ {y:ℂ | HasSum (fun _:ℕ=>(0:ℂ)) (h (β+y))}:=by
        have hcont:ContinuousAt (fun z:ℂ=>z - β) β:=(continuous_id.sub continuous_const).continuousAt
        have hmem:∀ᶠ y in nhds (0:ℂ),HasSum (fun _:ℕ=>(0:ℂ)) (h (β+y)) :=
         hts.mono fun y hy=>by simpa [h0] using hy
        exact hcont.tendsto.eventually (by simpa using hmem)
       exact hshift.mono fun z hz=>by
        simpa [add_sub_cancel] using hz.unique hasSum_zero
      exact hhnz (funext fun w =>
       (han.eqOn_zero_of_preconnected_of_frequently_eq_zero
        isPreconnected_univ trivial (hev0.filter_mono nhdsWithin_le_nhds).frequently) trivial)
     have hstep:=ih f1 hf1_diff hf1_nz f hf hfnz
      (fun β hβ=>hle β (List.mem_cons_of_mem _ hβ)) (fun _=>rfl)
     let S0:=(jx hf0 hf0nz 1).toFinset
     let S1:=(jx hf1_diff hf1_nz 1).toFinset
     have hαS0 : α ∈ S0:=(jx hf0 hf0nz 1).mem_toFinset.mpr
      ⟨Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hle α List.mem_cons_self),by simp [hfac α]⟩
     have hS1_sub:S1 ⊆ S0:=fun β hβ=>by
      have:=(jx hf1_diff hf1_nz 1).mem_toFinset.mp hβ
      exact (jx hf0 hf0nz 1).mem_toFinset.mpr
       ⟨this.1,by simp [hfac β,f1,this.2]⟩
     have hord_cmp:∀ β : ℂ,
      (if h:∃ m,iteratedDeriv m f1 β ≠ 0 then kS h else 0)+(if β=α then 1 else 0) ≤
      (if h:∃ m,iteratedDeriv m f0 β ≠ 0 then kS h else 0):=fun β=>by
      have h0e:=hord_eq f0 hf0 hf0nz β
      have h1e:=hord_eq f1 hf1_diff hf1_nz β
      rw [dif_pos h0e,dif_pos h1e]
      have hleib:∀ n:ℕ,iteratedDeriv n f0 β =
       (β - α)*iteratedDeriv n f1 β+(n:ℂ)*iteratedDeriv (n - 1) f1 β:=fun n=>by
       have h1cd:ContDiffAt ℂ n (fun z:ℂ=>z - α) β:=(contDiff_id.sub contDiff_const).contDiffAt
       have h2cd:ContDiffAt ℂ n f1 β:=(hf1_diff.contDiff (n:=n)).contDiffAt
       rw [show f0=fun z=>(z - α)*f1 z from funext hfac,iteratedDeriv_fun_mul h1cd h2cd]
       cases n with
       | zero=>simp
       | succ m =>
        rw [pp]
        simp only [Ph,P7,one_mul,iteratedDeriv_zero,pV]
        rw [pp]
        have htail:∑ k ∈ kk m,
         ↑((m+1).choose (k+2))*iteratedDeriv (k+2) (fun z:ℂ=>z - α) β *
          iteratedDeriv (m+1 - (k+2)) f1 β=0 :=
         kw fun k _=>by
          have hd:deriv (fun z:ℂ=>z - α)=fun _=>1:=by ext z;simp
          rw [show k+2=(k+1)+1 by omega,iteratedDeriv_succ',hd,iteratedDeriv_const];simp
        have hd1:iteratedDeriv 1 (fun z:ℂ=>z - α) β=1:=by simp [iteratedDeriv_succ]
        simp only [htail,zero_add,hd1,P8,mul_one,KO];ring
      by_cases hba : β=α
      · subst hba;rw [if_pos rfl]
        have:∀ m < kS h1e+1,iteratedDeriv m f0 β=0:=fun m hm=>by
         rw [hleib m,sub_self,zero_mul,zero_add]
         cases m with
         | zero=>simp
         | succ k=>rw [KO,not_not.mp (KG h1e (by omega)),mul_zero]
        by_contra hlt;push Not at hlt
        exact Kz h0e (this _ hlt)
      · rw [if_neg hba,add_zero]
        have:∀ m < kS h1e,iteratedDeriv m f0 β=0:=fun m hm=>by
         rw [hleib m,not_not.mp (KG h1e hm),mul_zero,zero_add]
         cases m with
         | zero=>simp
         | succ k=>rw [KO,not_not.mp (KG h1e (by omega)),mul_zero]
        by_contra hlt;push Not at hlt
        exact Kz h0e (this _ hlt)
     have hsum_le:S1.sum (fun β=>if h:∃ m,iteratedDeriv m f1 β ≠ 0 then kS h else 0)+1 ≤
      S0.sum (fun β=>if h:∃ m,iteratedDeriv m f0 β ≠ 0 then kS h else 0):=by
      calc
       S1.sum (fun β=>if h:∃ m,iteratedDeriv m f1 β ≠ 0 then kS h else 0)+1
        ≤ S0.sum (fun β=>if h:∃ m,iteratedDeriv m f1 β ≠ 0 then kS h else 0) +
         S0.sum (fun β=>if β=α then 1 else 0):=by
          rw [Finset.sum_ite_eq' S0 α (fun _=>1),if_pos hαS0]
          exact Xb (Finset.sum_le_sum_of_subset hS1_sub) 1
       _ = S0.sum (fun β=>(if h:∃ m,iteratedDeriv m f1 β ≠ 0 then kS h else 0) +
        (if β=α then 1 else 0)):=(kD).symm
       _ ≤ S0.sum (fun β=>if h:∃ m,iteratedDeriv m f0 β ≠ 0 then kS h else 0) :=
        Ky fun β _=>hord_cmp β
     change tl.length+1 ≤ _
     exact le_trans (Xb hstep 1) hsum_le
   intro f hf hfnz hlt hfac
   exact hgen g hg_diff hg_nz ls f hf hfnz (fun α hα=>(hlt α hα).le.trans hr1.le) hfac
  exact hlen_le l a ha_diff (fun h0=>ha_nz 0 (by simp [hr.le]) (by simp [h0])) hl_lt hg_fac
 · intro hno
   cases l with
   | nil=>rfl
   | cons α tl =>
    exfalso
    exact hno α (hl_lt α List.mem_cons_self) (by
     have hz:g α=(α - α)*tl.foldr (fun β acc=>(α - β)*acc) (a α):=hg_fac α
     change g α=0
     rw [hz,sub_self,zero_mul])
 · change kq ℂ (L1 ⧸ ko (Φ : L1 →ₗ[ℂ] L1)) =
    l.length+kq ℂ (ki (Φ : L1 →ₗ[ℂ] L1))
   linarith [hrn1,hrn2]
def zj {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hle:r₀ ≤ r₁) (x:L1):L1 :=
 Wx (fun n=>((r₀ / r₁ : ℝ):ℂ)^n*x n) <|
  (j2 x).of_nonneg_of_le (fun _=>norm_nonneg _) fun n=>by
   rw [norm_mul,norm_pow,KV,KI (div_nonneg hr₀.le hr₁.le)]
   exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (div_nonneg hr₀.le hr₁.le) ((div_le_one hr₁).mpr hle))
lemma q5 {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hle:r₀ ≤ r₁) (x:L1) :
 jq r₀ (zj hr₀ hr₁ hle x)=jq r₁ x:=by
 ext n
 have h0:(r₀ : ℂ)^n ≠ 0:=pow_ne_zero n (k8.mpr hr₀.ne')
 have h1:(r₁ : ℂ)^n ≠ 0:=pow_ne_zero n (k8.mpr hr₁.ne')
 change (((r₀ / r₁ : ℝ):ℂ)^n*x n) / (r₀ : ℂ)^n=x n / (r₁ : ℂ)^n
 rw [Complex.ofReal_div,div_pow]
 field_simp [h0,h1]
lemma QV {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hle:r₀ ≤ r₁) :
 Ko (zj hr₀ hr₁ hle):=by
 intro x y hxy
 ext n
 have h:=congr_fun (congr_arg (jq r₀) hxy) n
 rw [q5,q5] at h
 exact (div_left_inj' (pow_ne_zero n (k8.mpr hr₁.ne'))).mp h
lemma JL {s:ℕ} {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hr₁1:r₁ < 1)
 (hle:r₀ ≤ r₁) (b:Fin s → B) (c:Fin s → ℂ) (x:L1) :
 zj hr₀ hr₁ hle (vd r₁ hr₁ hr₁1 b c x) =
  vd r₀ hr₀ (lt_of_le_of_lt hle hr₁1) b c (zj hr₀ hr₁ hle x):=by
 ext n
 apply (div_left_inj' (pow_ne_zero n (k8.mpr hr₀.ne'))).mp
 change jq r₀ (zj hr₀ hr₁ hle (vd r₁ hr₁ hr₁1 b c x)) n =
  jq r₀ (vd r₀ hr₀ _ b c (zj hr₀ hr₁ hle x)) n
 rw [q5]
 have hfrom:∀ (r:ℝ) (hr:0 < r) (hr1:r < 1) (y:L1),
  jq r (vd r hr hr1 b c y) n =
   js (Q1 b c) (jq r y) n +
   ∑ j:Fin s,jN (jg (b j).1) (js (vA (c j)) (jq r y)) n:=by
  intro r hr hr1 y
  have hadd:∀ u v:L1,jq r (u+v) n=jq r u n+jq r v n:=fun u v=>by simp [jq,add_div]
  have hsum:∀ (t:Finset (Fin s)) (F:Fin s → L1),jq r (∑ j ∈ t,F j) n=∑ j ∈ t,jq r (F j) n:=by
   intro t F;classical
   induction t using kz with
   | empty=>simp [jq]
   | insert a t ha ih=>rw [km ha,hadd,ih,km ha]
  simp only [vd,P4,Pl,pT]
  rw [hadd,hsum,qr]
  congr 1;refine kd rfl fun j _=>?_
  rw [zA,qr]
 rw [hfrom r₁ hr₁ hr₁1 x,hfrom r₀ hr₀ _ (zj hr₀ hr₁ hle x),q5]
lemma zO {g:ℂ → ℂ} (hg:Differentiable ℂ g) (hgnz:g ≠ 0)
 {lo hi:ℝ} (hlo:lo < hi) :
 ∃ r:ℝ,lo < r ∧ r < hi ∧ ∀ z:ℂ,‖z‖=r → g z ≠ 0:=by
 have hfin:=(jx hg hgnz hi).image (fun z:ℂ=>‖z‖)
 have hinf:(Set.Ioo lo hi).Infinite:=Set.Ioo_infinite hlo
 obtain ⟨r,hr,hrnot⟩:=(hinf.diff hfin).nonempty
 refine ⟨r,hr.1,hr.2,fun z hzn hgz=>hrnot ⟨z,⟨?_,hgz⟩,hzn⟩⟩
 rw [Metric.mem_closedBall,dist_zero_right,hzn];exact hr.2.le
def Qi (u:ℕ → ℂ) (hu:∀ r:ℝ,0 < r → r < 1 → InE r u):B :=
 ⟨KM fun m=>if m=0 then 0 else (m - 1).factorial*u (m - 1),by
  intro r hr0 hr1
  refine (hu r hr0 hr1).congr fun n=>?_
  simp only [jg,Kt,KN,↓reduceIte,KO]
  have hfn:(n.factorial:ℂ) ≠ 0:=kF.mpr (kM n)
  rw [mul_div_cancel_left₀ _ hfn]⟩
lemma JJ (u:ℕ → ℂ) (hu:∀ r:ℝ,0 < r → r < 1 → InE r u) :
 ka 0 (Qi u hu).1=0:=by
 simp [Qi,Kt]
lemma Qt (u:ℕ → ℂ) (hu:∀ r:ℝ,0 < r → r < 1 → InE r u) :
 jg (Qi u hu).1=u:=by
 ext n
 simp only [jg,Qi,Kt,KN,↓reduceIte,KO]
 exact mul_div_cancel_left₀ _ (kF.mpr (kM n))
lemma qS (f g:PowerSeries ℂ) :
 ka 0 (f*g)=ka 0 f*ka 0 g:=by
 rw [k6];simp
lemma Qw {E:Type*} [AddCommGroup E] [Module ℂ E] {p q:Submodule ℂ E}
 (hle:p ≤ q) [kr ℂ (E ⧸ p)] :
 kq ℂ (E ⧸ q) ≤ kq ℂ (E ⧸ p):=by
 let fac:(E ⧸ p) →ₗ[ℂ] (E ⧸ q) :=
  pX p (KS q) (fun x hx=>(kK q).mpr (hle hx))
 have hsurj:Kh fac:=fun y=>by
  obtain ⟨x,rfl⟩:=k4 q y
  exact ⟨kO x,rfl⟩
 exact LinearMap.finrank_le_finrank_of_surjective hsurj
lemma wT {E:Type*} [AddCommGroup E] [Module ℂ E] {p q:Submodule ℂ E}
 (hle:p ≤ q) [kr ℂ (E ⧸ p)] [kr ℂ (E ⧸ q)]
 (hfeq:kq ℂ (E ⧸ p)=kq ℂ (E ⧸ q)):p=q:=by
 let fac:(E ⧸ p) →ₗ[ℂ] (E ⧸ q) :=
  pX p (KS q) (fun x hx=>(kK q).mpr (hle hx))
 have hsurj:Kh fac:=fun y=>by
  obtain ⟨x,rfl⟩:=k4 q y
  exact ⟨kO x,rfl⟩
 have hinj:=(Xc hfeq).mpr hsurj
 ext x;refine ⟨fun hx=>hle hx,fun hx=>?_⟩
 have hq0:fac (kO x)=0:=(kK q).mpr hx
 exact (kK p).mp (hinj (hq0.trans (map_zero _).symm))
lemma w8 {E F:Type*} [AddCommGroup E] [Module ℂ E]
 [AddCommGroup F] [Module ℂ F] [kr ℂ F]
 (p:Submodule ℂ E) (f:E →ₗ[ℂ] F) (hiff:∀ x,f x=0 ↔ x ∈ p) :
 kr ℂ (E ⧸ p) ∧ kq ℂ (E ⧸ p) ≤ kq ℂ F:=by
 let emb:(E ⧸ p) →ₗ[ℂ] F :=
  pX p f (fun x hx=>(hiff x).mpr hx)
 have hinj:Ko emb:=by
  intro x y hxy
  obtain ⟨a,rfl⟩:=k4 p x
  obtain ⟨b,rfl⟩:=k4 p y
  have h0:f (a - b)=0:=by rw [map_sub];exact sub_eq_zero.mpr hxy
  exact (Ku p).mpr ((hiff (a - b)).mp h0)
 haveI:kr ℂ (E ⧸ p):=Module.Finite.of_injective emb hinj
 exact ⟨inferInstance,Xd hinj⟩
lemma zP {m:ℕ} {L' L:B →ₗ[ℂ] B}
 (hL_eq:∀ f:B,L f=tB^m*L' f)
 (hcoker' : kr ℂ (B ⧸ ko L')) :
 kr ℂ (B ⧸ ko L):=by
 haveI:=hcoker'
 obtain ⟨S,hS⟩:=Module.Finite.fg_top (R:=ℂ) (M:=B ⧸ ko L')
 have hlift:∀ q:B ⧸ ko L',∃ g:B,kO g=q :=
  fun q=>k4 _ q
 choose liftOf hliftOf using hlift
 let mkL:=KS (ko L)
 let G:Finset (B ⧸ ko L) :=
  ((kk m).image fun k=>mkL (tB^k)) ∪ (S.image fun q=>mkL (tB^m*liftOf q))
 refine Module.Finite.of_fg_top ⟨G,?_⟩
 rw [eq_top_iff];intro q _
 obtain ⟨f,rfl⟩:=k4 (ko L) q
 let p:B:=∑ k ∈ kk m,ka k f.1 • tB^k
 have hvan:∀ k < m,ka k (f - p).1=0:=fun k hk=>by
  have hps:p.1=∑ j ∈ kk m,ku (ka j f.1)*kj^j:=by
   change (∑ j ∈ kk m,ka j f.1 • tB^j).1=_
   have hsub:∀ s:Finset ℕ,(∑ j ∈ s,ka j f.1 • tB^j).1 =
    ∑ j ∈ s,ku (ka j f.1)*kj^j:=by
    intro s;induction s using kz with
    | empty=>simp
    | insert a t ha ih =>
     rw [km ha,km ha]
     have hadd:(ka a f.1 • tB^a+∑ x ∈ t,ka x f.1 • tB^x).1 =
      (ka a f.1 • tB^a).1+(∑ x ∈ t,ka x f.1 • tB^x).1:=rfl
     rw [hadd,ih];congr 1
     change ka a f.1 • kj^a=ku (ka a f.1)*kj^a
     rw [kV];rfl
   exact hsub (kk m)
  change ka k (f.1 - p.1)=0
  rw [hps,map_sub,map_sum,kx k]
  · rw [P2,Xe,if_pos rfl,mul_one,sub_self]
  · intro j _ hne;rw [P2,Xe,if_neg (Ne.symm hne),mul_zero]
  · intro h;exact absurd (kL.mpr hk) h
 obtain ⟨h,hh,hfh⟩:=qZ (f - p).2 m hvan
 let hB:B:=⟨h,hh⟩
 have hdecomp:f=p+tB^m*hB:=by
  apply kb;change f.1=p.1+kj^m*h
  rw [← hfh];change f.1=p.1+(f.1 - p.1);ring
 have hmem_S:kO (p:=ko L') hB ∈
  kC ℂ (S:Set (B ⧸ ko L')):=by rw [hS];trivial
 have htm_span:∀ q' ∈ kC ℂ (S:Set (B ⧸ ko L')),
  mkL (tB^m*liftOf q') ∈ kC ℂ (G:Set (B ⧸ ko L)):=by
  intro q' hq'
  induction hq' using kP with
  | mem q0 hq0 =>
   exact kQ (Po _ (k2 _ hq0))
  | zero =>
   have h0:liftOf 0 ∈ ko L':=(kK _).mp (hliftOf 0)
   obtain ⟨w,hw⟩:=h0
   have hmemL:tB^m*liftOf 0 ∈ ko L:=⟨w,by rw [hL_eq w,hw]⟩
   change kO (p:=ko L) (tB^m*liftOf 0) ∈ _
   rw [(kK (ko L)).mpr hmemL];exact pD _
  | add q1 q2 _ _ h1 h2 =>
   obtain ⟨w,hw⟩:=(kK (ko L')).mp
    (show kO (p:=ko L') (liftOf (q1+q2) - (liftOf q1+liftOf q2))=0 by
     rw [xd,Xf,hliftOf,hliftOf,hliftOf,sub_self])
   have hLw:mkL (tB^m*liftOf (q1+q2))=mkL (tB^m*liftOf q1)+mkL (tB^m*liftOf q2):=by
    rw [← map_add,← mul_add];apply eq_of_sub_eq_zero;rw [← map_sub,← mul_sub]
    exact (kK (ko L)).mpr ⟨w,by rw [hL_eq w,hw]⟩
   rw [hLw];exact kW _ h1 h2
  | smul c q1 _ h1 =>
   obtain ⟨w,hw⟩:=(kK (ko L')).mp
    (show kO (p:=ko L') (liftOf (c • q1) - c • liftOf q1)=0 by
     rw [xd,y7,hliftOf,hliftOf,sub_self])
   have hLw:mkL (tB^m*liftOf (c • q1))=c • mkL (tB^m*liftOf q1):=by
    rw [← map_smul,← mul_smul_comm];apply eq_of_sub_eq_zero;rw [← map_sub,← mul_sub]
    exact (kK (ko L)).mpr ⟨w,by rw [hL_eq w,hw]⟩
   rw [hLw];exact k9 _ c h1
 have hh_eq:mkL (tB^m*hB)=mkL (tB^m*liftOf (kO hB)):=by
  obtain ⟨w,hw⟩:=(kK (ko L')).mp
   (show kO (p:=ko L') (hB - liftOf (kO hB))=0 by
    rw [xd,hliftOf,sub_self])
  apply eq_of_sub_eq_zero;rw [← map_sub,← mul_sub]
  exact (kK (ko L)).mpr ⟨w,by rw [hL_eq w,hw]⟩
 have hp_mem:mkL p ∈ kC ℂ (G:Set (B ⧸ ko L)):=by
  change mkL (∑ k ∈ kk m,ka k f.1 • tB^k) ∈ _
  rw [map_sum]
  refine Ka _ fun k hk=>?_
  rw [map_smul]
  exact k9 _ _ (kQ (Pp _ (k2 _ hk)))
 change mkL f ∈ _
 rw [hdecomp,map_add,hh_eq]
 exact kW _ hp_mem (htm_span _ hmem_S)
lemma zY {k:ℕ} {u:B} (h:IsUnit (tB^(k+1)*u)):False:=by
 obtain ⟨w,hw⟩:=h
 have h1:Xg ((tB^(k+1)*u).1*w.inv.1)=1:=by
  have hw1:(tB^(k+1)*u).1*w.inv.1=1:=by rw [← hw];exact congr_arg ky w.val_inv
  rw [hw1,map_one]
 change Xg ((kj^(k+1)*u.1)*w.inv.1)=1 at h1
 rw [map_mul,map_mul,map_pow,PowerSeries.constantCoeff_X,
  zero_pow (KN k),zero_mul,zero_mul] at h1
 exact zero_ne_one h1
set_option maxHeartbeats 400000 in
theorem Vf {s:ℕ} (hs:0 < s) (b:Fin s → B) (c:Fin s → ℂ)
 (hc:Ko c) (hb:∀ j,b j ≠ 0) :
 let L:B →ₗ[ℂ] B :=
  { toFun:=fun f=>∑ j:Fin s,b j*jd (c j) f
    map_add':=fun f g=>by simp [mul_add,kD]
    map_smul':=fun a f=>by
     simp only [KQ,map_smul,mul_smul_comm,KP]}
 kr ℂ (ki L) ∧
 kr ℂ (B ⧸ ko L) ∧
 ((∃ j₀ : Fin s,c j₀=0 ∧ IsUnit (b j₀) ∧ ∀ j ≠ j₀,¬ IsUnit (b j)) → pS L):=by
 have hunit_case:∀ (b' : Fin s → B),
  (∃ j,ka 0 (b' j).1 ≠ 0) →
  let L' : B →ₗ[ℂ] B :=
   { toFun:=fun f=>∑ j:Fin s,b' j*jd (c j) f
     map_add':=fun f g=>by simp [mul_add,kD]
     map_smul':=fun a f=>by
      simp only [KQ,map_smul,mul_smul_comm,KP]}
  kr ℂ (ki L') ∧
  kr ℂ (B ⧸ ko L') ∧
  ((∃ j₀ : Fin s,c j₀=0 ∧ IsUnit (b' j₀) ∧ ∀ j ≠ j₀,¬ IsUnit (b' j)) → pS L'):=by
  intro b' hd L'
  let d':=fun j=>ka 0 (b' j).1
  let g:=VM d' c
  have hg_diff:=vU d' c
  have hg_nz:=zX hc hd
  let Qmax:ℕ:=(jx hg_diff hg_nz 1).toFinset.sum (fun α =>
   if h:∃ m,iteratedDeriv m g α ≠ 0 then kS h else 0)
  have hr_seq:∀ n:ℕ,∃ r:ℝ,
   1 - (1:ℝ) / ((n+2:ℕ):ℝ) < r ∧ r < 1 - (1:ℝ) / ((n+3:ℕ):ℝ) ∧
    ∀ z:ℂ,‖z‖=r → g z ≠ 0:=by
   intro n
   have hlt:1 - (1:ℝ) / ((n+2:ℕ):ℝ) < 1 - (1:ℝ) / ((n+3:ℕ):ℝ):=by
    have h1:(1:ℝ) / ((n+3:ℕ):ℝ) < 1 / ((n+2:ℕ):ℝ) :=
     one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast po (n+2))
    linarith
   exact zO hg_diff hg_nz hlt
  choose r hr_lo hr_hi hr_bd using hr_seq
  have hr_pos:∀ n:ℕ,0 < r n:=fun n=>by
   have h1:(1:ℝ) / ((n+2:ℕ):ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 2 ≤ n+2 by omega))
   linarith [hr_lo n]
  have hr_lt1:∀ n:ℕ,r n < 1:=fun n=>by
   have:(0:ℝ) < 1 / ((n+3:ℕ):ℝ):=by positivity
   linarith [hr_hi n]
  have hr_mono:∀ {m n:ℕ},m ≤ n → r m ≤ r n:=by
   intro m n hmn
   induction hmn with
   | refl=>exact le_refl _
   | @step k _ ih=>exact ih.trans ((hr_hi k).le.trans (hr_lo (k+1)).le)
  have hr_cofinal:∀ ρ : ℝ,ρ < 1 → ∃ n:ℕ,ρ < r n:=by
   intro ρ hρ
   obtain ⟨n,hn⟩:=exists_nat_gt (1 / (1 - ρ))
   refine ⟨n,?_⟩
   have h1:1 / ((n+2:ℕ):ℝ) < 1 - ρ:=by
    rw [div_lt_iff₀ (by positivity)]
    have h2:1 / (1 - ρ) < ((n+2:ℕ):ℝ):=lt_of_lt_of_le hn (by exact_mod_cast Pq n 2)
    have h3:=(div_lt_iff₀ (by linarith:0 < 1 - ρ)).mp h2
    linarith
   linarith [hr_lo n]
  have hfr:=fun n=>JT (hr_pos n) (hr_lt1 n) b' c hc hd (hr_bd n)
  choose q hq_le hq_zero hV_fin hC_fin hdim using hfr
  let V (n:ℕ):=ki (vd (r n) (hr_pos n) (hr_lt1 n) b' c:L1 →ₗ[ℂ] L1)
  have hV_mono:∀ {m n:ℕ} (hmn:m ≤ n),
   ∃ ι : V n →ₗ[ℂ] V m,Ko ι ∧
    ∀ x:V n,jq (r m) (ι x).1=jq (r n) x.1:=fun {m n} hmn=>by
   let ι : V n →ₗ[ℂ] V m :=
    { toFun:=fun x=>⟨zj (hr_pos m) (hr_pos n) (hr_mono hmn) x.1,by
       rw [kH]
       change vd (r m) (hr_pos m) (hr_lt1 m) b' c (zj (hr_pos m) (hr_pos n) (hr_mono hmn) x.1)=0
       rw [← JL (hr₁1:=hr_lt1 n),show vd (r n) (hr_pos n) (hr_lt1 n) b' c x.1=0 from x.2]
       ext k;simp [zj]⟩
      map_add':=fun x y=>kb (by ext k;simp [zj,mul_add])
      map_smul':=fun a x=>kb (by ext k;simp [zj];ring)}
   exact ⟨ι,fun x y hxy=>kb (QV (hr_pos m) (hr_pos n) (hr_mono hmn) (congr_arg ky hxy)),
    fun x=>q5 (hr_pos m) (hr_pos n) (hr_mono hmn) x.1⟩
  have hdimV_anti:Antitone (fun n=>kq ℂ (V n)):=by
   intro m n hmn
   haveI:=hV_fin m;haveI:=hV_fin n
   obtain ⟨ι,hinj,_⟩:=hV_mono hmn
   exact Xd hinj
  obtain ⟨n₀,hn₀⟩:∃ n₀ : ℕ,∀ n ≥ n₀,kq ℂ (V n)=kq ℂ (V n₀):=by
   let S:=Kp (fun n=>kq ℂ (V n))
   have hne:S.Nonempty:=⟨_,0,rfl⟩
   obtain ⟨n₀,hn₀⟩:=pE hne
   refine ⟨n₀,fun n hn=>le_antisymm (hdimV_anti hn) ?_⟩
   rw [show kq ℂ (V n₀)=sInf S from hn₀];exact pq ⟨n,rfl⟩
  have hV_stab:∀ {n:ℕ} (hn:n₀ ≤ n) (x:V n₀),
   ∃ y:V n,jq (r n) y.1=jq (r n₀) x.1:=fun {n} hn x=>by
   haveI:=hV_fin n₀;haveI:=hV_fin n
   obtain ⟨ι,hinj,hfrom⟩:=hV_mono hn
   have hsurj:Kh ι :=
    (Xc (hn₀ n hn)).mp hinj
   obtain ⟨y,hy⟩:=hsurj x
   exact ⟨y,by rw [← hfrom y,hy]⟩
  let tSub:Submodule ℂ B :=
   { carrier:={f | ka 0 f.1=0}
     add_mem':=fun {a b} ha hb=>by
      change ka 0 (a.1+b.1)=0;rw [map_add,ha,hb,add_zero]
     zero_mem':=rfl
     smul_mem':=fun a {f} hf=>by
      change ka 0 (a • f.1)=0;rw [map_smul,hf,smul_zero]}
  letI:HasQuotient ↥tSub (Submodule ℂ ↥tSub):=@Xh ℂ ↥tSub _ _ _
  have ht_maps:∀ f ∈ tSub,L' f ∈ tSub:=by
   intro f hf
   change ka 0 ((∑ j:Fin s,b' j*jd (c j) f).1)=0
   rw [show (∑ j:Fin s,b' j*jd (c j) f).1 =
    ∑ j:Fin s,(b' j).1*jl (c j) f.1 by
    simp [AddSubmonoidClass.coe_finset_sum,MulMemClass.coe_mul,jd]]
   rw [map_sum]
   refine kw fun j _=>?_
   rw [qS,jk,hf,mul_zero]
  let Lt:tSub →ₗ[ℂ] tSub :=
   { toFun:=fun f=>⟨L' f.1,ht_maps f.1 f.2⟩
     map_add':=fun f g=>kb (map_add L' f.1 g.1)
     map_smul':=fun a f=>kb (map_smul L' a f.1)}
  haveI hkerLt_fin:kr ℂ (ki Lt):=by
   haveI:=hV_fin 0
   let emb:ki Lt →ₗ[ℂ] V 0 :=
    { toFun:=fun f=>⟨z3 (r 0) (hr_pos 0) (jg f.1.1.1) (f.1.1.2 (r 0) (hr_pos 0) (hr_lt1 0)),by
       rw [kH]
       ext k
       apply (div_left_inj' (pow_ne_zero k (k8.mpr (hr_pos 0).ne'))).mp
       change jq (r 0) (vd (r 0) (hr_pos 0) (hr_lt1 0) b' c _) k=jq (r 0) 0 k
       rw [qY (hr_pos 0) (hr_lt1 0) b' c f.1.1 f.1.2]
       have hf0:(∑ j:Fin s,(b' j).1*jl (c j) f.1.1.1)=0:=by
        have h:=congr_arg (fun z:tSub=>z.1.1) (kH.mp f.2)
        simpa [Lt,L',AddSubmonoidClass.coe_finset_sum,MulMemClass.coe_mul,jd] using h
       rw [hf0];simp [jg,jq]⟩
      map_add':=fun f g=>kb (by ext k;simp [z3,vX,mul_add])
      map_smul':=fun a f=>kb (by ext k;simp [z3,vY];ring)}
   have hinj:Ko emb:=by
    intro f g hfg
    apply kb;apply kb;apply kb;ext k
    cases k with
    | zero=>rw [f.1.2,g.1.2]
    | succ m =>
     have h:=congr_fun (congr_arg (jq (r 0)) (congr_arg ky hfg)) m
     simp only [emb,pR,AddHom.coe_mk,qG] at h
     have hfn:(m.factorial:ℂ) ≠ 0:=kF.mpr (kM m)
     exact (div_left_inj' hfn).mp h
   exact Module.Finite.of_injective emb hinj
  let Y (n:ℕ):Submodule ℂ tSub :=
   { carrier:={h | z3 (r n) (hr_pos n) (jg h.1.1) (h.1.2 (r n) (hr_pos n) (hr_lt1 n)) ∈
      ko (vd (r n) (hr_pos n) (hr_lt1 n) b' c:L1 →ₗ[ℂ] L1)}
     add_mem':=fun ⟨x,hx⟩ ⟨y,hy⟩=>⟨x+y,by
      rw [map_add,hx,hy];ext k;simp [z3,vX,mul_add]⟩
     zero_mem':=⟨0,by rw [map_zero];ext k;simp [z3,jg]⟩
     smul_mem':=fun a {h} ⟨x,hx⟩=>⟨a • x,by
      rw [map_smul,hx];ext k;simp [z3,vY];ring⟩}
  have hY_anti:Antitone Y:=by
   intro m n hmn h hh
   obtain ⟨x,hx⟩:=hh
   refine ⟨zj (hr_pos m) (hr_pos n) (hr_mono hmn) x,?_⟩
   change vd (r m) (hr_pos m) (hr_lt1 m) b' c _ = _
   rw [← JL (hr₁1:=hr_lt1 n),show vd (r n) (hr_pos n) (hr_lt1 n) b' c x=_ from hx]
   ext k
   apply (div_left_inj' (pow_ne_zero k (k8.mpr (hr_pos m).ne'))).mp
   change jq (r m) (zj _ _ _ _) k=jq (r m) (z3 _ _ _ _) k
   rw [q5,qG,qG]
  have hY_codim:∀ n:ℕ,kr ℂ (tSub ⧸ Y n) ∧
   kq ℂ (tSub ⧸ Y n) ≤ Qmax+kq ℂ (V 0):=by
   intro n
   haveI:=hC_fin n
   let toL1Lin:tSub →ₗ[ℂ] L1 :=
    { toFun:=fun h=>z3 (r n) (hr_pos n) (jg h.1.1) (h.1.2 (r n) (hr_pos n) (hr_lt1 n))
      map_add':=fun x y=>by ext k;simp [z3,vX,mul_add]
      map_smul':=fun a x=>by
       ext k
       change (r n:ℂ)^k*jg (a • x.1.1) k=a*((r n:ℂ)^k*jg x.1.1 k)
       rw [vY];ring}
   let f:tSub →ₗ[ℂ] (L1 ⧸ ko (vd (r n) (hr_pos n) (hr_lt1 n) b' c:L1 →ₗ[ℂ] L1)) :=
    (KS _).comp toL1Lin
   have hiff:∀ h:tSub,f h=0 ↔ h ∈ Y n:=fun h=>by
    change kO (toL1Lin h)=0 ↔ _
    exact kK _
   have hresY:=@w8 ↥tSub
    (L1 ⧸ ko (vd (r n) (hr_pos n) (hr_lt1 n) b' c:L1 →ₗ[ℂ] L1))
    (Submodule.addCommGroup tSub) (Submodule.module tSub) _ _ (hC_fin n) (Y n) f hiff
   refine ⟨hresY.1,?_⟩
   calc
    kq ℂ (tSub ⧸ Y n)
     ≤ kq ℂ (L1 ⧸ ko (vd (r n) (hr_pos n) (hr_lt1 n) b' c:L1 →ₗ[ℂ] L1)):=hresY.2
    _ = q n+kq ℂ (V n):=hdim n
    _ ≤ Qmax+kq ℂ (V 0):=add_le_add (hq_le n) (hdimV_anti (KD n))
  obtain ⟨n₁,hn₁_ge,hn₁_eq⟩:∃ n₁ : ℕ,n₀ ≤ n₁ ∧ ∀ n ≥ n₁,Y n=Y n₁:=by
   let f:ℕ → ℕ:=fun k=>kq ℂ (tSub ⧸ Y (n₀+k))
   have hf_bdd:∀ k,f k ≤ Qmax+kq ℂ (V 0):=fun k=>(hY_codim (n₀+k)).2
   have hf_mono:Monotone f:=by
    intro a b hab
    haveI:=(hY_codim (n₀+a)).1;haveI:=(hY_codim (n₀+b)).1
    exact Qw (hY_anti (Nat.add_le_add_left hab n₀))
   let S:=Kp f
   have hfinS:S.Finite:=(Set.finite_Iic (Qmax+kq ℂ (V 0))).subset (by rintro _ ⟨k,rfl⟩;exact hf_bdd k)
   have hneS:S.Nonempty:=⟨f 0,0,rfl⟩
   obtain ⟨M,hM_mem,hM_max⟩:=hfinS.toFinset.exists_max_image id (hfinS.toFinset_nonempty.mpr hneS)
   obtain ⟨k₀,hk₀⟩:=hfinS.mem_toFinset.mp hM_mem
   refine ⟨n₀+k₀,Pq n₀ k₀,fun n hn=>?_⟩
   have hle:Y n ≤ Y (n₀+k₀):=hY_anti hn
   haveI:=(hY_codim n).1;haveI:=(hY_codim (n₀+k₀)).1
   have hfeq:kq ℂ (tSub ⧸ Y n)=kq ℂ (tSub ⧸ Y (n₀+k₀)):=by
    have h1:kq ℂ (tSub ⧸ Y (n₀+k₀)) ≤ kq ℂ (tSub ⧸ Y n):=by
     have h:=hf_mono (show k₀ ≤ n - n₀ by omega)
     have heqn:n₀+(n - n₀)=n:=by omega
     rw [show f (n - n₀)=kq ℂ (tSub ⧸ Y n) by dsimp only [f];rw [heqn]] at h
     exact h
    have h2:kq ℂ (tSub ⧸ Y n) ≤ M:=by
     have hmem:f (n - n₀) ∈ hfinS.toFinset:=hfinS.mem_toFinset.mpr ⟨n - n₀,rfl⟩
     have h:=hM_max (f (n - n₀)) hmem
     have heqn:n₀+(n - n₀)=n:=by omega
     rw [show f (n - n₀)=kq ℂ (tSub ⧸ Y n) by dsimp only [f];rw [heqn]] at h
     exact h
    have h3:kq ℂ (tSub ⧸ Y (n₀+k₀))=M:=hk₀
    omega
   exact wT hle hfeq
  have hY_eq_range:Y n₁=ko Lt:=by
   apply le_antisymm
   · intro h hh
     have hall:∀ m ≥ n₁,h ∈ Y m:=fun m hm=>by rw [hn₁_eq m hm];exact hh
     obtain ⟨x₀,hx₀⟩:=hall n₁ le_rfl
     have hex_m:∀ m ≥ n₁,∃ x:L1,
      vd (r m) (hr_pos m) (hr_lt1 m) b' c x =
       z3 (r m) (hr_pos m) (jg h.1.1) (h.1.2 (r m) (hr_pos m) (hr_lt1 m)) :=
      fun m hm=>hall m hm
     choose xm hxm using hex_m
     let u:ℕ → ℂ:=jq (r n₁) x₀
     have hu_inE:∀ ρ : ℝ,0 < ρ → ρ < 1 → InE ρ u:=by
      intro ρ hρ0 hρ1
      obtain ⟨m,hm_gt⟩:=hr_cofinal ρ hρ1
      let m':=max m n₁
      have hm'1:n₁ ≤ m':=le_max_right _ _
      have hρ_le : ρ ≤ r m':=hm_gt.le.trans (hr_mono (le_max_left _ _))
      let diff:V n₁:=⟨x₀ - zj (hr_pos n₁) (hr_pos m') (hr_mono hm'1) (xm m' hm'1),by
       rw [kH,map_sub,hx₀]
       have hres:vd (r n₁) (hr_pos n₁) (hr_lt1 n₁) b' c
        (zj (hr_pos n₁) (hr_pos m') (hr_mono hm'1) (xm m' hm'1)) =
        zj (hr_pos n₁) (hr_pos m') (hr_mono hm'1)
         (vd (r m') (hr_pos m') (hr_lt1 m') b' c (xm m' hm'1)) :=
        (JL (hr₀:=hr_pos n₁) (hr₁:=hr_pos m') (hr₁1:=hr_lt1 m') (hle:=hr_mono hm'1) b' c _).symm
       change z3 (r n₁) (hr_pos n₁) (jg h.1.1) (h.1.2 (r n₁) (hr_pos n₁) (hr_lt1 n₁)) -
        vd (r n₁) (hr_pos n₁) (hr_lt1 n₁) b' c
         (zj (hr_pos n₁) (hr_pos m') (hr_mono hm'1) (xm m' hm'1))=0
       rw [hres,hxm m' hm'1]
       apply sub_eq_zero.mpr;ext k
       apply (div_left_inj' (pow_ne_zero k (k8.mpr (hr_pos n₁).ne'))).mp
       change jq (r n₁) (z3 _ _ _ _) k=jq (r n₁) (zj _ _ _ _) k
       rw [q5,qG,qG]⟩
      obtain ⟨y₀,hy₀⟩:∃ y₀ : V n₀,jq (r n₀) y₀.1=jq (r n₁) diff.1:=by
       obtain ⟨ι,_,hf⟩:=hV_mono hn₁_ge
       exact ⟨ι diff,hf diff⟩
      obtain ⟨ym,hym⟩:=hV_stab (hn₁_ge.trans hm'1) y₀
      have hu_eq:u=jq (r m') (ym.1+xm m' hm'1):=by
       have h1:jq (r m') ym.1=jq (r n₁) diff.1:=by rw [hym,hy₀]
       have h2:jq (r n₁) diff.1=jq (r n₁) x₀ - jq (r m') (xm m' hm'1):=by
        funext k;change jq (r n₁) (x₀ - zj (hr_pos n₁) (hr_pos m') (hr_mono hm'1) (xm m' hm'1)) k=_
        simp only [jq,lp.coeFn_sub,K7,sub_div]
        rw [show zj (hr_pos n₁) (hr_pos m') (hr_mono hm'1) (xm m' hm'1) k / (r n₁ : ℂ)^k =
         jq (r m') (xm m' hm'1) k from congr_fun (q5 (hr_pos n₁) (hr_pos m') (hr_mono hm'1) (xm m' hm'1)) k]
        rfl
       funext k
       have hk1:=congr_fun h1 k
       have hk2:=congr_fun h2 k
       change jq (r n₁) x₀ k=(ym.1 k+xm m' hm'1 k) / (r m' : ℂ)^k
       rw [add_div];change _ = jq (r m') ym.1 k+jq (r m') (xm m' hm'1) k
       rw [hk1,hk2];simp only [K7];ring
      rw [hu_eq]
      exact (we (hr_pos m') (ym.1+xm m' hm'1)).of_nonneg_of_le
       (fun _=>mul_nonneg (norm_nonneg _) (pow_nonneg hρ0.le _))
       (fun k=>mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ0.le hρ_le k) (norm_nonneg _))
     let f:tSub:=⟨Qi u hu_inE,JJ u hu_inE⟩
     refine ⟨f,kb <| kb ?_⟩
     ext k
     cases k with
     | zero =>
      have h1:=ht_maps f.1 f.2
      have h2:=h.2
      change ka 0 (L' f.1).1=ka 0 h.1.1
      rw [h1,h2]
     | succ m =>
      have hbor:jq (r n₁) (vd (r n₁) (hr_pos n₁) (hr_lt1 n₁) b' c
       (z3 (r n₁) (hr_pos n₁) (jg f.1.1) (f.1.2 (r n₁) (hr_pos n₁) (hr_lt1 n₁)))) =
       jg (∑ j:Fin s,(b' j).1*jl (c j) f.1.1) :=
       qY (hr_pos n₁) (hr_lt1 n₁) b' c f.1 f.2
      have hto:z3 (r n₁) (hr_pos n₁) (jg f.1.1) (f.1.2 (r n₁) (hr_pos n₁) (hr_lt1 n₁))=x₀:=by
       ext k
       apply (div_left_inj' (pow_ne_zero k (k8.mpr (hr_pos n₁).ne'))).mp
       change jq (r n₁) (z3 _ _ _ _) k=jq (r n₁) x₀ k
       rw [qG,show jg f.1.1=u from Qt u hu_inE]
      rw [hto] at hbor
      rw [show vd (r n₁) (hr_pos n₁) (hr_lt1 n₁) b' c x₀ =
       z3 (r n₁) (hr_pos n₁) (jg h.1.1) (h.1.2 (r n₁) (hr_pos n₁) (hr_lt1 n₁)) from hx₀,
       qG] at hbor
      have hbm:=congr_fun hbor m
      have hfm:(m.factorial:ℂ) ≠ 0:=kF.mpr (kM m)
      have hLcoe:(Lt f).1.1=∑ j:Fin s,(b' j).1*jl (c j) f.1.1:=by
       simp [Lt,L',AddSubmonoidClass.coe_finset_sum,MulMemClass.coe_mul,jd]
      rw [hLcoe]
      exact (div_left_inj' hfm).mp hbm.symm
   · rintro _ ⟨f,rfl⟩
     refine ⟨z3 (r n₁) (hr_pos n₁) (jg f.1.1) (f.1.2 (r n₁) (hr_pos n₁) (hr_lt1 n₁)),?_⟩
     ext k
     apply (div_left_inj' (pow_ne_zero k (k8.mpr (hr_pos n₁).ne'))).mp
     change jq (r n₁) (vd (r n₁) (hr_pos n₁) (hr_lt1 n₁) b' c _) k=jq (r n₁) (z3 _ _ _ _) k
     have hLcoe:(Lt f).1.1=∑ j:Fin s,(b' j).1*jl (c j) f.1.1:=by
      simp [Lt,L',AddSubmonoidClass.coe_finset_sum,MulMemClass.coe_mul,jd]
     rw [qY (hr_pos n₁) (hr_lt1 n₁) b' c f.1 f.2,qG,hLcoe]
  haveI hcokerLt_fin:kr ℂ (tSub ⧸ ko Lt):=by
   rw [← hY_eq_range];exact (hY_codim n₁).1
  have hker_fin:kr ℂ (ki L'):=by
   letI:HasQuotient ↥(ki L') (Submodule ℂ ↥(ki L')) :=
    @Xh ℂ ↥(ki L') _ _ _
   let π : ki L' →ₗ[ℂ] ℂ :=
    { toFun:=fun f=>ka 0 f.1.1
      map_add':=fun f g=>map_add (ka 0) f.1.1 g.1.1
      map_smul':=fun a f=>map_smul (ka 0) a f.1.1}
   haveI hkerπ : kr ℂ (ki π):=by
    let e:ki π ≃ₗ[ℂ] ki Lt :=
     { toFun:=fun f=>⟨⟨f.1.1,kH.mp f.2⟩,kb (kH.mp f.1.2)⟩
       invFun:=fun g=>⟨⟨g.1.1,congr_arg ky (kH.mp g.2)⟩,g.1.2⟩
       left_inv:=fun _=>rfl
       right_inv:=fun _=>rfl
       map_add':=fun _ _=>rfl
       map_smul':=fun _ _=>rfl}
    exact Module.Finite.equiv e.symm
   obtain ⟨S,hS⟩:=Module.Finite.fg_top (R:=ℂ) (M:=ki π)
   by_cases hex:∃ g:ki L',π g ≠ 0
   · obtain ⟨g,hg⟩:=hex
     refine Module.Finite.of_fg_top ⟨insert g (S.image ky),?_⟩
     rw [eq_top_iff];intro x _
     let a:ℂ:=π x / π g
     have hmem_ker:x - a • g ∈ ki π:=by
      have hsub_eq : π (x - a • g)=π x - π (a • g):=map_sub π x (a • g)
      rw [kH,hsub_eq,map_smul,smul_eq_mul,div_mul_cancel₀ _ hg,sub_self]
     have hsub:(⟨x - a • g,hmem_ker⟩:ki π) ∈ kC ℂ (S:Set (ki π)):=by
      rw [hS];trivial
     have hmap:x - a • g ∈ kC ℂ (↑(S.image ky):Set (ki L')):=by
      have:=Xi (f:=(ki π).subtype) hsub
      rwa [Xj,← Xk] at this
     have hmono:kC ℂ (↑(S.image ky):Set (ki L')) ≤
      kC ℂ (↑(insert g (S.image ky)):Set (ki L')) :=
      xe (by intro z hz;exact Finset.mem_insert_of_mem hz)
     have hg_mem:a • g ∈ kC ℂ (↑(insert g (S.image ky)):Set (ki L')) :=
      k9 _ a (kQ (Finset.mem_insert_self _ _))
     have hadd:=kW (kC ℂ (↑(insert g (S.image ky)):Set (ki L')))
      (hmono hmap) hg_mem
     have heq_x:(x - a • g)+a • g=x:=sub_add_cancel x (a • g)
     rwa [heq_x] at hadd
   · push Not at hex
     refine Module.Finite.of_fg_top ⟨S.image ky,?_⟩
     rw [eq_top_iff];intro x _
     have hsub:(⟨x,hex x⟩:ki π) ∈ kC ℂ (S:Set (ki π)):=by
      rw [hS];trivial
     have:=Xi (f:=(ki π).subtype) hsub
     rwa [Xj,← Xk] at this
  have hcoker_fin:kr ℂ (B ⧸ ko L'):=by
   letI:kr ℂ (tSub ⧸ ko Lt):=hcokerLt_fin
   let inc:tSub →ₗ[ℂ] (B ⧸ ko L'):=(KS _).comp tSub.subtype
   have hsub_ker:ko Lt ≤ ki inc:=by
    rintro _ ⟨f,rfl⟩
    rw [kH]
    change KS _ (L' f.1)=0
    rw [pF,kK]
    exact ⟨f.1,rfl⟩
   let inc' : (tSub ⧸ ko Lt) →ₗ[ℂ] (B ⧸ ko L') :=
    pX _ inc hsub_ker
   haveI hrange_inc' : kr ℂ (ko inc'):=Module.Finite.range inc'
   haveI hquot_inc' : kr ℂ ((B ⧸ ko L') ⧸ ko inc'):=by
    let surj:ℂ →ₗ[ℂ] ((B ⧸ ko L') ⧸ ko inc') :=
     (KS _).comp ((KS _).comp (Algebra.linearMap ℂ B))
    refine Module.Finite.of_surjective surj fun q=>?_
    obtain ⟨q1,rfl⟩:=k4 _ q
    obtain ⟨f,rfl⟩:=k4 _ q1
    refine ⟨ka 0 f.1,?_⟩
    change kO (kO (algebraMap ℂ B (ka 0 f.1))) =
     kO (kO f)
    rw [Ku]
    have hmem:(algebraMap ℂ B (ka 0 f.1) - f) ∈ tSub:=by
     change ka 0 (ku (ka 0 f.1) - f.1)=0
     simp
    exact ⟨kO ⟨_,hmem⟩,rfl⟩
   exact Module.Finite.of_submodule_quotient (ko inc')
  refine ⟨hker_fin,hcoker_fin,?_⟩
  rintro ⟨j₀,hcj₀,hunit₀,hnonunit⟩
  have hg_const:∀ z:ℂ,g z=ka 0 (b' j₀).1:=by
   intro z
   simp only [g,VM,d']
   rw [kx j₀]
   · simp [hcj₀]
   · intro j _ hne
     have hnu:=hnonunit j hne
     have h0:ka 0 (b' j).1=0:=by
      by_contra hc0
      by_cases hbz:b' j=0
      · exact hc0 (by simp [hbz])
      · obtain ⟨m,u,hfac⟩:=v0 hbz
        cases m with
        | zero=>rw [pow_zero,one_mul] at hfac;exact hnu (hfac ▸ u.isUnit)
        | succ k =>
         apply hc0
         have:=congr_arg (fun z:B=>ka 0 z.1) hfac
         simpa [pow_succ'] using this
     simp [h0]
   · intro h;simp at h
  have hc0_ne:ka 0 (b' j₀).1 ≠ 0:=by
   obtain ⟨u,hu⟩:=hunit₀
   intro h0
   have h1:ka 0 (u.val.1*u.inv.1)=1:=by
    rw [show u.val.1*u.inv.1=1 from congr_arg ky u.val_inv];simp
   rw [qS,hu,h0,zero_mul] at h1
   exact zero_ne_one h1
  have hLt_inj:Ko Lt:=by
   intro f1 f2 h12
   apply kb;apply kb
   by_contra hne
   have hdiff_ne:(f1.1 - f2.1:B) ≠ 0:=sub_ne_zero.mpr (fun h=>hne (congr_arg ky h))
   have hL0:L' (f1.1 - f2.1)=0:=by
    rw [map_sub]
    exact sub_eq_zero.mpr (congr_arg ky h12)
   have hex:∃ m:ℕ,ka m (f1.1 - f2.1).1 ≠ 0:=by
    by_contra hall;push Not at hall;exact hdiff_ne (kb (Kc hall))
   classical
   let m:=kS hex
   have hm_ne:ka m (f1.1 - f2.1).1 ≠ 0:=Kz hex
   have hvan:∀ k < m,ka k (f1.1 - f2.1).1=0:=fun k hk =>
    not_not.mp (KG hex hk)
   have hm_pos:0 < m:=Pm fun h0=>by
    rw [h0] at hm_ne;exact hm_ne (by change ka 0 (f1.1.1 - f2.1.1)=0;rw [map_sub,f1.2,f2.2,sub_self])
   have hcm:=congr_arg (fun z:B=>ka m z.1) hL0
   have hcm' : ka m (∑ j:Fin s,(b' j).1*jl (c j) (f1.1 - f2.1).1)=0:=by
    simpa [L',AddSubmonoidClass.coe_finset_sum,MulMemClass.coe_mul,jd] using hcm
   rw [map_sum] at hcm'
   have hterm:∀ j:Fin s,
    ka m ((b' j).1*jl (c j) (f1.1 - f2.1).1) =
     ka 0 (b' j).1*ka m (f1.1 - f2.1).1:=fun j=>by
    rw [k6,kx (0,m)]
    · cases hm_eq:m with
      | zero=>rw [hm_eq] at hm_pos;exact absurd hm_pos (Xl 0)
      | succ k =>
       rw [ju,kx 0]
       · simp
       · intro i _ hiz
         have hlt:k+1 - i < m:=by omega
         rw [hvan _ hlt,mul_zero]
       · intro h;simp at h
    · intro p hp hne_p
      have hsum:=kt.mp hp
      have hp1_ne:p.1 ≠ 0:=fun h0=>hne_p (Prod.ext h0 (by omega))
      have hp2_lt:p.2 < m:=by omega
      have hs0:ka p.2 (jl (c j) (f1.1 - f2.1).1)=0:=by
       cases hp2_eq:p.2 with
       | zero=>rw [jk];exact hvan 0 hm_pos
       | succ k =>
        rw [ju]
        exact kw fun i _=>by rw [hvan _ (by omega:k+1 - i < m),mul_zero]
      rw [hs0,mul_zero]
    · intro h;exact absurd (kt.mpr (zero_add m)) h
   rw [kd rfl fun j _=>hterm j,← kv] at hcm'
   have hsum_d:∑ j:Fin s,ka 0 (b' j).1=ka 0 (b' j₀).1:=by
    simpa [g,VM,d'] using hg_const 0
   rw [hsum_d,mul_eq_zero] at hcm'
   exact hcm'.elim hc0_ne hm_ne
  have hV_bot:∀ n:ℕ,kq ℂ (V n)=0:=by
   intro n
   have hq0:q n=0:=hq_zero n fun z _=>by change g z ≠ 0;rw [hg_const z];exact hc0_ne
   have hsub:∀ x ∈ V n,∀ k:ℕ,x k=0:=by
    intro x hx k
    induction k using pU with
    | _ k ih =>
     have h0:jq (r n) (vd (r n) (hr_pos n) (hr_lt1 n) b' c x) k=0:=by
      rw [show vd (r n) (hr_pos n) (hr_lt1 n) b' c x=0 from kH.mp hx]
      simp [jq]
     have hadd:∀ u v:L1,jq (r n) (u+v) k=jq (r n) u k+jq (r n) v k :=
      fun u v=>by simp [jq,add_div]
     have hsum:∀ (t:Finset (Fin s)) (F:Fin s → L1),
      jq (r n) (∑ j ∈ t,F j) k=∑ j ∈ t,jq (r n) (F j) k:=by
      intro t F;classical
      induction t using kz with
      | empty=>simp [jq]
      | insert a t ha ih'=>rw [km ha,hadd,ih',km ha]
     simp only [vd,P4,Pl,
      pT] at h0
     rw [hadd,hsum,qr] at h0
     have hU0:∑ j:Fin s,jq (r n) (QB (r n) (hr_pos n) (jg (b' j).1) ((b' j).2 (r n) (hr_pos n) (hr_lt1 n))
      (qk (r n) (hr_pos n) (vA (c j)) (Jj (c j) (hr_pos n).le) x)) k=0:=by
      refine kw fun j _=>?_
      rw [zA,qr]
      cases k with
      | zero=>simp [jN]
      | succ m =>
       simp only [jN]
       refine kw fun p hp=>?_
       have hsum:=kt.mp hp
       have hcm0:js (vA (c j)) (jq (r n) x) p.2=0 :=
        kw fun q hq=>by
         have hqs:=kt.mp hq
         simp [jq,ih q.2 (by omega)]
       simp [hcm0]
     rw [hU0,add_zero] at h0
     have hg_eq:Q1 b' c=fun m=>if m=0 then ka 0 (b' j₀).1 else 0:=by
      have h0:Q1 b' c=Q1 (fun j=>⟨ku (d' j),V3 _⟩) c:=by
       ext n';simp [Q1,d']
      rw [h0.trans (zI d' c).symm]
      ext m
      rw [show VM d' c=fun _=>ka 0 (b' j₀).1 from funext hg_const]
      cases m with
      | zero=>simp [ji]
      | succ m'=>simp [ji,iteratedDeriv_const]
     rw [hg_eq,js,kx (0,k)] at h0
     · simp only [↓reduceIte,jq] at h0
       have hxk:x k / (r n:ℂ)^k=0:=(mul_eq_zero.mp h0).resolve_left hc0_ne
       exact (div_eq_zero_iff.mp hxk).resolve_right (pow_ne_zero k (k8.mpr (hr_pos n).ne'))
     · intro p hp hne
       have hsum:=kt.mp hp
       by_cases h0p:p.1=0
       · exact absurd (Prod.ext h0p (by omega)) hne
       · simp [h0p]
     · intro h;exact absurd (kt.mpr (zero_add k)) h
   have hbot:V n=⊥:=by
    ext x;constructor
    · intro hx;ext k;exact hsub x hx k
    · intro hx;rw [hx];exact zero_mem _
   rw [hbot];exact finrank_bot ℂ L1
  have hY_top:Y n₁=⊤:=by
   haveI:=(hY_codim n₁).1
   have hq0:=hq_zero n₁ fun z _=>by change g z ≠ 0;rw [hg_const z];exact hc0_ne
   have hd0:kq ℂ (L1 ⧸ ko (vd (r n₁) (hr_pos n₁) (hr_lt1 n₁) b' c:L1 →ₗ[ℂ] L1))=0:=by
    rw [hdim n₁,hq0,hV_bot n₁]
   haveI:=hC_fin n₁
   have htop:ko (vd (r n₁) (hr_pos n₁) (hr_lt1 n₁) b' c:L1 →ₗ[ℂ] L1)=⊤:=by
    have hsub0:∀ x:L1,kO (p:=ko (vd (r n₁) (hr_pos n₁) (hr_lt1 n₁) b' c:L1 →ₗ[ℂ] L1)) x=0:=by
     intro x
     have hsub:Subsingleton (L1 ⧸ ko (vd (r n₁) (hr_pos n₁) (hr_lt1 n₁) b' c:L1 →ₗ[ℂ] L1)) :=
      Module.finrank_zero_iff.mp hd0
     exact Subsingleton.elim _ _
    rw [eq_top_iff];intro x _;exact (kK _).mp (hsub0 x)
   rw [eq_top_iff];intro h _
   change z3 (r n₁) (hr_pos n₁) (jg h.1.1) (h.1.2 (r n₁) (hr_pos n₁) (hr_lt1 n₁)) ∈
    ko (vd (r n₁) (hr_pos n₁) (hr_lt1 n₁) b' c:L1 →ₗ[ℂ] L1)
   rw [htop];trivial
  have hLt_surj:Kh Lt:=by
   rw [← K8,← hY_eq_range];exact hY_top
  constructor
  · intro f1 f2 h12
    have h0:L' (f1 - f2)=0:=by rw [map_sub];exact sub_eq_zero.mpr h12
    have hc0_eq:ka 0 (f1 - f2).1=0:=by
     have:=congr_arg (fun z:B=>ka 0 z.1) h0
     have h0' : ka 0 (∑ j:Fin s,(b' j).1*jl (c j) (f1 - f2).1)=0:=by
      simpa [L',AddSubmonoidClass.coe_finset_sum,MulMemClass.coe_mul,jd] using this
     rw [map_sum] at h0'
     have hterm:∀ j:Fin s,ka 0 ((b' j).1*jl (c j) (f1 - f2).1) =
      ka 0 (b' j).1*ka 0 (f1 - f2).1:=fun j=>by
      rw [qS,jk]
     rw [kd rfl fun j _=>hterm j,← kv] at h0'
     have hsum_d:∑ j:Fin s,ka 0 (b' j).1=ka 0 (b' j₀).1:=by
      simpa [g,VM,d'] using hg_const 0
     rw [hsum_d] at h0'
     exact (mul_eq_zero.mp h0').resolve_left hc0_ne
    have ht0:Lt ⟨f1 - f2,hc0_eq⟩=0:=kb h0
    have:=hLt_inj (ht0.trans (map_zero Lt).symm)
    exact sub_eq_zero.mp (congr_arg ky this)
  · intro y
    let a0:ℂ:=ka 0 y.1 / ka 0 (b' j₀).1
    have hrem:ka 0 (y - L' (algebraMap ℂ B a0)).1=0:=by
     have hcoe:(y - L' (algebraMap ℂ B a0)).1 =
      y.1 - ∑ j:Fin s,(b' j).1*jl (c j) (ku a0):=by
      simp [L',AddSubmonoidClass.coe_finset_sum,MulMemClass.coe_mul,jd]
     rw [hcoe,map_sub,map_sum]
     have hterm:∀ j:Fin s,ka 0 ((b' j).1*jl (c j) (ku a0)) =
      ka 0 (b' j).1*a0:=fun j=>by
      rw [qS,jk];simp
     rw [kd rfl fun j _=>hterm j,← kv]
     have hsum_d:∑ j:Fin s,ka 0 (b' j).1=ka 0 (b' j₀).1:=by
      simpa [g,VM,d'] using hg_const 0
     rw [hsum_d,mul_div_cancel₀ _ hc0_ne,sub_self]
    obtain ⟨ft,hft⟩:=hLt_surj ⟨y - L' (algebraMap ℂ B a0),hrem⟩
    refine ⟨algebraMap ℂ B a0+ft.1,?_⟩
    rw [map_add,show L' ft.1=y - L' (algebraMap ℂ B a0) from congr_arg ky hft,add_sub_cancel]
 by_cases hs0:s=0
 · subst hs0
   exact absurd hs (Xl 0)
 · have hpos:0 < s:=Pm hs0
   have hfac_all:=fun j:Fin s=>v0 (hb j)
   choose v u hvu using hfac_all
   have hne_im:(Finset.univ.image v).Nonempty:=Finset.Nonempty.image ⟨⟨0,hpos⟩,pY _⟩ v
   let m:=(Finset.univ.image v).min' hne_im
   have hm_le:∀ j:Fin s,m ≤ v j:=fun j=>Finset.min'_le _ _ (k2 v (pY j))
   obtain ⟨jm,hjm⟩:∃ j:Fin s,v j=m:=by
    obtain ⟨j,_,hj⟩:=Kv.mp (Finset.min'_mem (Finset.univ.image v) hne_im)
    exact ⟨j,hj⟩
   let b' : Fin s → B:=fun j=>tB^(v j - m)*(u j:B)
   have hb_eq:∀ j:Fin s,b j=tB^m*b' j:=fun j=>by
    rw [hvu j]
    have hsub_add:m+(v j - m)=v j:=by have:=hm_le j;omega
    change tB^v j*(u j:B)=tB^m*(tB^(v j - m)*(u j:B))
    rw [← mul_assoc,← pow_add,hsub_add]
   have hd' : ∃ j:Fin s,ka 0 (b' j).1 ≠ 0:=by
    refine ⟨jm,?_⟩
    simp only [b',hjm,pa,pow_zero,one_mul]
    intro h0
    have h1:ka 0 ((u jm).val.1*(u jm).inv.1)=1:=by
     rw [show (u jm).val.1*(u jm).inv.1=1 from congr_arg ky (u jm).val_inv];simp
    rw [qS,h0,zero_mul] at h1
    exact zero_ne_one h1
   have hunit_res:=hunit_case b' hd'
   have hker':=hunit_res.1
   have hcoker':=hunit_res.2.1
   have hbij':=hunit_res.2.2
   intro L
   let L' : B →ₗ[ℂ] B :=
    { toFun:=fun f=>∑ j:Fin s,b' j*jd (c j) f
      map_add':=fun f g=>by simp [mul_add,kD]
      map_smul':=fun a f=>by simp only [KQ,map_smul,mul_smul_comm,KP]}
   have hL_eq:∀ f:B,L f=tB^m*L' f:=fun f=>by
    simp only [L,L',pR,AddHom.coe_mk,kB]
    refine kd rfl fun j _=>by rw [hb_eq j,mul_assoc]
   have ht_inj:∀ f:B,tB^m*f=0 → f=0:=fun f hf=>by
    apply kb;ext k
    have h1:=congr_arg (fun z:PowerSeries ℂ=>ka (m+k) z) (congr_arg ky hf)
    change ka (m+k) (kj^m*f.1)=0 at h1
    rw [show m+k=k+m by omega,PowerSeries.coeff_X_pow_mul] at h1;exact h1
   have hker_eq:ki L=ki L':=by
    ext f;simp only [kH,hL_eq]
    exact ⟨ht_inj _,fun h=>by rw [h,mul_zero]⟩
   have hker_fin:kr ℂ (ki L):=by rw [hker_eq];exact hker'
   have hcoker_fin:kr ℂ (B ⧸ ko L) :=
    zP hL_eq hcoker'
   refine ⟨hker_fin,hcoker_fin,?_⟩
   rintro ⟨j₀,hcj₀,hunit₀,hnonunit⟩
   have hm0:m=0:=by
    have hv0:v j₀=0:=by
     by_contra hne
     obtain ⟨k,hk⟩:∃ k,v j₀=k+1:=⟨v j₀ - 1,by omega⟩
     exact zY (k:=k) (u:=(u j₀ : B))
      (by rw [← hk];have h:=hvu j₀;rw [show (⟨kj,zh⟩:B)=tB from rfl] at h;rwa [← h])
    exact Nat.eq_zero_of_le_zero (hv0 ▸ hm_le j₀)
   have hb_eq' : b'=b:=by
    funext j;have:=hb_eq j;rw [hm0,pow_zero,one_mul] at this;exact this.symm
   have hres_eq:=hbij' ⟨j₀,hcj₀,by rwa [hb_eq'],fun j hj=>by rw [hb_eq'];exact hnonunit j hj⟩
   have hLL:L =
    { toFun:=fun f=>∑ j:Fin s,b' j*jd (c j) f
      map_add':=fun f g=>by simp [mul_add,kD]
      map_smul':=fun a f=>by simp only [KQ,map_smul,mul_smul_comm,KP]}:=by
    ext f;simp only [L,pR,AddHom.coe_mk,hb_eq']
   rwa [hLL]
open scoped BigOperators Classical
def WF:Fin 3 → ℝ
 | 0=>1
 | 1=>kX 2
 | 2=>kX 3
def jy (j:Fin 3):ℂ:=(WF j:ℂ)
def cOf (ν : Fin 3 → ℤ):ℂ :=
 ∑ j:Fin 3,(ν j:ℂ)*jy j
@[simp] lemma j9:cOf 0=0:=by simp [cOf]
lemma cOf_add (ν μ : Fin 3 → ℤ):cOf (ν+μ)=cOf ν+cOf μ:=by
 simp [cOf,add_mul,kD]
lemma WA (ν : Fin 3 → ℤ):cOf (-ν)=-cOf ν:=by
 simp [cOf,neg_mul,Finset.sum_neg_distrib]
lemma WD (ν μ : Fin 3 → ℤ):cOf (ν - μ)=cOf ν - cOf μ:=by
 rw [sub_eq_add_neg,cOf_add,WA,sub_eq_add_neg]
lemma wd (j:Fin 3) (k:ℤ):cOf (kp j k)=(k:ℂ)*jy j:=by
 simp only [cOf]
 rw [kx j]
 · simp
 · intro i _ hne;simp [Pr hne]
 · intro h;simp at h
lemma Jq:∀ {a b:ℕ},0 < b → a^2 ≠ 2*b^2:=by
 intro a
 induction a using pU with
 | _ a ih =>
  intro b hb h
  have h2a:2 ∣ a:=by
   rcases xf a with ⟨k,rfl⟩ | ⟨k,rfl⟩
   · exact ⟨k,by ring⟩
   · exfalso;have:=congr_arg (· % 2) h;simp [sq,xg,xh] at this
  obtain ⟨k,rfl⟩:=h2a
  have h' : b^2=2*k^2:=by nlinarith
  have hk_pos:0 < k:=by nlinarith
  have hlt:b < 2*k:=by nlinarith
  exact ih b hlt hk_pos h'
lemma zL:∀ {a b:ℕ},0 < b → a^2 ≠ 3*b^2:=by
 intro a
 induction a using pU with
 | _ a ih =>
  intro b hb h
  have h3a:3 ∣ a:=by
   have hm:a % 3=0 ∨ a % 3=1 ∨ a % 3=2:=by omega
   rcases hm with h0 | h1 | h2
   · omega
   · exfalso;have:=congr_arg (· % 3) h;rw [Xm,h1] at this;norm_num at this
   · exfalso;have:=congr_arg (· % 3) h;rw [Xm,h2] at this;norm_num at this
  obtain ⟨k,rfl⟩:=h3a
  have h' : b^2=3*k^2:=by nlinarith
  have hk_pos:0 < k:=by nlinarith
  have hlt:b < 3*k:=by nlinarith
  exact ih b hlt hk_pos h'
lemma Jn:∀ {a b:ℕ},0 < b → a^2 ≠ 6*b^2:=by
 intro a
 induction a using pU with
 | _ a ih =>
  intro b hb h
  have h2a:2 ∣ a:=by
   rcases xf a with ⟨k,rfl⟩ | ⟨k,rfl⟩
   · exact ⟨k,by ring⟩
   · exfalso;have:=congr_arg (· % 2) h;simp [sq,xg,xh] at this
  obtain ⟨k,rfl⟩:=h2a
  have h1:2*k^2=3*b^2:=by nlinarith
  have h2b:2 ∣ b:=by
   rcases xf b with ⟨m,rfl⟩ | ⟨m,rfl⟩
   · exact ⟨m,by ring⟩
   · exfalso;have:=congr_arg (· % 2) h1;simp [sq,xg,xh] at this
  obtain ⟨m,rfl⟩:=h2b
  have h2:k^2=6*m^2:=by nlinarith
  have hm_pos:0 < m:=by nlinarith
  have hlt:k < 2*k:=by nlinarith
  exact ih k hlt hm_pos h2
lemma wZ {d:ℕ} (hd:∀ {a b:ℕ},0 < b → a^2 ≠ d*b^2) (q : ℚ) :
 kX (d:ℝ) ≠ (q:ℝ):=by
 intro h
 have hsq:(d:ℝ)=(q:ℝ)^2:=by
  rw [← h,xi (xS d)]
 have hq:q^2=(d : ℚ):=by exact_mod_cast hsq.symm
 have hnum:(q.num.natAbs)^2=d*q.den^2:=by
  have h1:(q.num : ℚ)^2=(d : ℚ)*(q.den : ℚ)^2:=by
   have hd_ne:(q.den : ℚ) ≠ 0:=kF.mpr q.den_nz
   have hqd:q=(q.num : ℚ) / (q.den : ℚ):=(Rat.num_div_den q).symm
   rw [hqd,div_pow,div_eq_iff (pow_ne_zero 2 hd_ne)] at hq
   exact hq
  have h2:(q.num:ℤ)^2=(d:ℤ)*(q.den:ℤ)^2:=by exact_mod_cast h1
  have h3:((q.num.natAbs:ℤ)^2)=(d:ℤ)*(q.den:ℤ)^2:=by
   rw [Int.natAbs_sq];exact h2
  exact_mod_cast h3
 exact hd q.den_pos hnum
lemma Vz:Ko cOf:=by
 intro ν μ h
 have h0:cOf (ν - μ)=0:=by rw [WD,h,sub_self]
 let p:ℤ:=ν 0 - μ 0
 let q:ℤ:=ν 1 - μ 1
 let r:ℤ:=ν 2 - μ 2
 have hreal:(p:ℝ)+(q:ℝ)*kX 2+(r:ℝ)*kX 3=0:=by
  have hc:((p:ℝ)+(q:ℝ)*kX 2+(r:ℝ)*kX 3:ℂ)=0:=by
   simpa [cOf,kZ,jy,WF,p,q,r] using h0
  exact_mod_cast hc
 have hsq2:kX 2^2=2:=xi (by norm_num)
 have hsq3:kX 3^2=3:=xi (by norm_num)
 have hsq6:kX 2*kX 3=kX 6:=by
  rw [← Real.sqrt_mul (by norm_num)];norm_num
 have hq0:q=0:=by
  by_contra hq
  by_cases hr:r=0
  · have hr0:(r:ℝ)=0:=by exact_mod_cast hr
    rw [hr0,zero_mul,add_zero] at hreal
    have hrat:kX 2=(((-p : ℚ) / (q : ℚ) : ℚ):ℝ):=by
     push_cast
     have hqR:(q:ℝ) ≠ 0:=by exact_mod_cast hq
     field_simp [hqR];linarith
    exact wZ Jq ((-p : ℚ) / (q : ℚ)) (by simpa using hrat)
  · have hsq:((q:ℝ)*kX 2+(r:ℝ)*kX 3)^2=(-(p:ℝ))^2:=by
     congr 1;linarith
    have hexp:2*(q:ℝ)^2+3*(r:ℝ)^2+2*(q:ℝ)*(r:ℝ)*kX 6=(p:ℝ)^2:=by
     calc
      2*(q:ℝ)^2+3*(r:ℝ)^2+2*(q:ℝ)*(r:ℝ)*kX 6
       = (q:ℝ)^2*kX 2^2+(r:ℝ)^2*kX 3^2 +
        2*(q:ℝ)*(r:ℝ)*(kX 2*kX 3):=by rw [hsq2,hsq3,hsq6];ring
      _ = ((q:ℝ)*kX 2+(r:ℝ)*kX 3)^2:=by ring
      _ = (-(p:ℝ))^2:=hsq
      _ = (p:ℝ)^2:=by ring
    have hqr:(2*q*r:ℝ) ≠ 0:=by
     have:(2:ℤ)*q*r ≠ 0:=mul_ne_zero (mul_ne_zero (by norm_num) hq) hr
     exact_mod_cast this
    have hrat:kX 6=((((p^2 - 2*q^2 - 3*r^2:ℤ) : ℚ) / ((2*q*r:ℤ) : ℚ) : ℚ):ℝ):=by
     push_cast
     field_simp [hqr];linarith
    exact wZ Jn
     (((p^2 - 2*q^2 - 3*r^2:ℤ) : ℚ) / ((2*q*r:ℤ) : ℚ)) (by simpa using hrat)
 have hr0:r=0:=by
  by_contra hr
  have hqR:(q:ℝ)=0:=by exact_mod_cast hq0
  rw [hqR,zero_mul,add_zero] at hreal
  have hrat:kX 3=(((-p : ℚ) / (r : ℚ) : ℚ):ℝ):=by
   push_cast
   have hrR:(r:ℝ) ≠ 0:=by exact_mod_cast hr
   field_simp [hrR];linarith
  exact wZ zL ((-p : ℚ) / (r : ℚ)) (by simpa using hrat)
 have hp0:p=0:=by
  have hqR:(q:ℝ)=0:=by exact_mod_cast hq0
  have hrR:(r:ℝ)=0:=by exact_mod_cast hr0
  rw [hqR,hrR] at hreal
  have:(p:ℝ)=0:=by linarith
  exact_mod_cast this
 ext j;fin_cases j
 · exact sub_eq_zero.mp hp0
 · exact sub_eq_zero.mp hq0
 · exact sub_eq_zero.mp hr0
structure SkewL where
 coeff:(Fin 3 → ℤ) →₀ B
namespace SkewL
lemma ext {f g:SkewL} (h:∀ ρ,f.coeff ρ=g.coeff ρ):f=g:=by
 cases f;cases g;congr;exact Xn h
def single (ν : Fin 3 → ℤ) (b:B):SkewL:=⟨ke ν b⟩
def ofB (b:B):SkewL:=single 0 b
def uVar (j:Fin 3):SkewL:=single (kp j 1) 1
instance:Zero SkewL:=⟨⟨0⟩⟩
instance:One SkewL:=⟨single 0 1⟩
instance:Add SkewL:=⟨fun f g=>⟨f.coeff+g.coeff⟩⟩
instance:Neg SkewL:=⟨fun f=>⟨-f.coeff⟩⟩
instance:Sub SkewL:=⟨fun f g=>⟨f.coeff - g.coeff⟩⟩
instance:Mul SkewL :=
 ⟨fun f g =>
  ⟨f.coeff.sum fun ν b=>g.coeff.sum fun μ b' =>
   ke (ν+μ) (jd (cOf μ) b*b')⟩⟩
instance:SMul ℕ SkewL:=⟨fun n f=>⟨n • f.coeff⟩⟩
instance:SMul ℤ SkewL:=⟨fun n f=>⟨n • f.coeff⟩⟩
instance:SMul ℂ SkewL:=⟨fun c f=>⟨c • f.coeff⟩⟩
@[simp] lemma coeff_zero:(0:SkewL).coeff=0:=rfl
@[simp] lemma coeff_one:(1:SkewL).coeff=ke 0 1:=rfl
@[simp] lemma coeff_add (f g:SkewL):(f+g).coeff=f.coeff+g.coeff:=rfl
@[simp] lemma coeff_neg (f:SkewL):(-f).coeff=-f.coeff:=rfl
@[simp] lemma coeff_sub (f g:SkewL):(f - g).coeff=f.coeff - g.coeff:=rfl
@[simp] lemma coeff_single (ν : Fin 3 → ℤ) (b:B):(single ν b).coeff=ke ν b:=rfl
@[simp] lemma coeff_smul_C (c:ℂ) (f:SkewL):(c • f).coeff=c • f.coeff:=rfl
lemma single_zero (ν : Fin 3 → ℤ):single ν 0=0:=by apply ext;intro k;simp
lemma single_add (ν : Fin 3 → ℤ) (a b:B):single ν (a+b)=single ν a+single ν b:=by
 apply ext;intro k;simp [k0]
lemma single_mul_single (ν μ : Fin 3 → ℤ) (a b:B) :
 single ν a*single μ b=single (ν+μ) (jd (cOf μ) a*b):=by
 apply SkewL.ext;intro ρ
 change ((ke ν a).sum fun ν' a'=>(ke μ b).sum fun μ' b' =>
  ke (ν'+μ') (jd (cOf μ') a'*b')) ρ=_
 rw [kE (by simp),kE (by simp)]
 rfl
lemma mul_def (f g:SkewL) :
 (f*g).coeff=f.coeff.sum fun ν b=>g.coeff.sum fun μ b' =>
  ke (ν+μ) (jd (cOf μ) b*b'):=rfl
instance:AddCommGroup SkewL where
 add_assoc a b c:=by apply ext;intro k;simp [add_assoc]
 zero_add a:=by apply ext;intro k;simp
 add_zero a:=by apply ext;intro k;simp
 nsmul n f:=n • f
 nsmul_zero f:=by apply SkewL.ext;intro ρ;change ((0:ℕ) • f.coeff) ρ=0;simp
 nsmul_succ n f:=by apply SkewL.ext;intro ρ;change ((n+1) • f.coeff) ρ=(n • f.coeff) ρ+f.coeff ρ;rw [add_smul,one_smul];rfl
 zsmul n f:=n • f
 zsmul_zero' f:=by apply SkewL.ext;intro ρ;change (0:ℤ) • f.coeff ρ=0;simp
 zsmul_succ' n f:=by
  apply SkewL.ext;intro ρ
  change (((n.succ:ℤ)) • f.coeff ρ)=((n:ℤ) • f.coeff ρ)+f.coeff ρ
  push_cast;rw [add_zsmul,one_zsmul]
 zsmul_neg' n f:=by
  apply SkewL.ext;intro ρ
  change ((Xo n) • f.coeff ρ)=-(((n.succ:ℕ):ℤ) • f.coeff ρ)
  rw [Xp,neg_zsmul];norm_cast
 neg_add_cancel a:=by apply ext;intro k;simp
 add_comm a b:=by apply ext;intro k;simp [add_comm]
 sub_eq_add_neg a b:=by apply ext;intro k;simp [sub_eq_add_neg]
lemma add_mul' (f g h:SkewL):(f+g)*h=f*h+g*h:=by
 apply SkewL.ext;intro ρ
 simp only [mul_def,coeff_add,k1]
 rw [pb (by intro _;simp) (by
  intro ν a b;rw [← KW]
  exact kd rfl fun μ _=>by simp [map_add,add_mul,k0])]
 rfl
lemma mul_add' (f g h:SkewL):f*(g+h)=f*g+f*h:=by
 apply SkewL.ext;intro ρ
 have h1:(f*(g+h)).coeff=(f*g).coeff+(f*h).coeff:=by
  simp only [mul_def,coeff_add,← KW]
  refine kd rfl fun ν _=>?_
  exact pb (by intro _;simp) (by intro μ a b;simp [mul_add,k0])
 exact congr_arg (fun F:(Fin 3 → ℤ) →₀ B=>F ρ) h1
lemma zero_mul' (f:SkewL):0*f=0:=by apply SkewL.ext;intro ρ;simp [mul_def]
lemma mul_zero' (f:SkewL):f*0=0:=by apply SkewL.ext;intro ρ;simp [mul_def]
lemma one_mul' (f:SkewL):1*f=f:=by
 apply SkewL.ext;intro ρ
 simp only [mul_def,coeff_one]
 rw [kE (by simp)]
 have h:(f.coeff.sum fun μ b'=>ke (0+μ) (jd (cOf μ) 1*b'))=f.coeff:=by
  refine (kd rfl fun μ _=>?_).trans (pG f.coeff)
  simp
 exact congr_arg (fun F:(Fin 3 → ℤ) →₀ B=>F ρ) h
lemma mul_one' (f:SkewL):f*1=f:=by
 apply SkewL.ext;intro ρ
 simp only [mul_def,coeff_one]
 have h:(f.coeff.sum fun ν b=>(ke 0 (1:B)).sum fun μ b' =>
  ke (ν+μ) (jd (cOf μ) b*b'))=f.coeff:=by
  refine (kd rfl fun ν _=>?_).trans (pG f.coeff)
  dsimp only
  rw [show (ke 0 (1:B)).sum (fun μ b'=>ke (ν+μ) (jd (cOf μ) (f.coeff ν)*b')) =
   ke (ν+0) (jd (cOf 0) (f.coeff ν)*1) from kE (by simp)]
  have h0:jd 0 (f.coeff ν)=f.coeff ν:=kb (q3 _)
  simp [j9,h0]
 exact congr_arg (fun F:(Fin 3 → ℤ) →₀ B=>F ρ) h
lemma sigmaAutB_zero_apply (b:B):jd 0 b=b:=by
 apply kb;change jl 0 b.1=b.1;exact q3 b.1
lemma sigmaAutB_mul_apply (c d:ℂ) (a:B) :
 jd d (jd c a)=jd (c+d) a:=by
 apply kb
 change jl d (jl c a.1)=jl (c+d) a.1
 rw [v9 d c a.1,add_comm]
lemma mul_assoc' (f g h:SkewL):(f*g)*h=f*(g*h):=by
 apply SkewL.ext;intro ρ
 change (((f.coeff.sum fun ν a=>g.coeff.sum fun μ b=>ke (ν+μ) (jd (cOf μ) a*b)).sum
  fun α x=>h.coeff.sum fun γ c=>ke (α+γ) (jd (cOf γ) x*c)) ρ) =
  ((f.coeff.sum fun ν a=>(g.coeff.sum fun μ b=>h.coeff.sum fun γ c =>
   ke (μ+γ) (jd (cOf γ) b*c)).sum fun β y =>
   ke (ν+β) (jd (cOf β) a*y)) ρ)
 have stepL:(f.coeff.sum fun ν a=>g.coeff.sum fun μ b=>ke (ν+μ) (jd (cOf μ) a*b)).sum
  (fun α x=>h.coeff.sum fun γ c=>ke (α+γ) (jd (cOf γ) x*c)) =
  f.coeff.sum fun ν a=>g.coeff.sum fun μ b=>h.coeff.sum fun γ c =>
   ke (ν+μ+γ) (jd (cOf γ) (jd (cOf μ) a*b)*c):=by
  rw [Kb (by intro α;simp) (by
   intro α x y;change h.coeff.sum _ = h.coeff.sum _+h.coeff.sum _
   rw [← KW]
   exact kd rfl fun γ _=>by simp [map_add,add_mul,k0])]
  refine kd rfl fun ν _=>?_
  dsimp only
  rw [Kb (by intro α;simp) (by
   intro α x y;change h.coeff.sum _ = h.coeff.sum _+h.coeff.sum _
   rw [← KW]
   exact kd rfl fun γ _=>by simp [map_add,add_mul,k0])]
  refine kd rfl fun μ _=>?_
  dsimp only
  exact kE (by simp)
 have stepR:(f.coeff.sum fun ν a=>(g.coeff.sum fun μ b=>h.coeff.sum fun γ c =>
  ke (μ+γ) (jd (cOf γ) b*c)).sum fun β y =>
  ke (ν+β) (jd (cOf β) a*y)) =
  f.coeff.sum fun ν a=>g.coeff.sum fun μ b=>h.coeff.sum fun γ c =>
   ke (ν+(μ+γ)) (jd (cOf (μ+γ)) a*(jd (cOf γ) b*c)):=by
  refine kd rfl fun ν _=>?_
  dsimp only
  rw [Kb (by intro β;simp) (by
   intro β x y;simp [mul_add,k0])]
  refine kd rfl fun μ _=>?_
  dsimp only
  rw [Kb (by intro β;simp) (by
   intro β x y;simp [mul_add,k0])]
  refine kd rfl fun γ _=>?_
  dsimp only
  exact kE (by simp)
 rw [stepL,stepR]
 refine congr_arg (fun F:(Fin 3 → ℤ) →₀ B=>F ρ) (kd rfl fun ν _ =>
  kd rfl fun μ _=>kd rfl fun γ _=>?_)
 dsimp only
 rw [add_assoc,map_mul,sigmaAutB_mul_apply,cOf_add,mul_assoc]
instance:Ring SkewL where
 left_distrib:=mul_add'
 right_distrib:=add_mul'
 zero_mul:=zero_mul'
 mul_zero:=mul_zero'
 mul_assoc:=mul_assoc'
 one_mul:=one_mul'
 mul_one:=mul_one'
instance:Algebra ℂ SkewL where
 algebraMap :=
  { toFun:=fun c=>single 0 (algebraMap ℂ B c)
    map_one':=by simp;rfl
    map_mul':=fun a b=>by
     rw [single_mul_single];simp [j9]
    map_zero':=by simp [single_zero]
    map_add':=fun a b=>by simp [single_add]}
 commutes' c f:=by
  apply SkewL.ext;intro ρ
  simp only [Xq,MonoidHom.coe_mk,OneHom.coe_mk,mul_def,coeff_single]
  rw [kE (by simp)]
  have hR:(f.coeff.sum fun ν b=>(ke 0 (algebraMap ℂ B c)).sum fun μ b' =>
   ke (ν+μ) (jd (cOf μ) b*b')) =
   f.coeff.sum fun ν b=>ke ν (b*algebraMap ℂ B c) :=
   kd rfl fun ν _=>by
    dsimp only
    rw [show (ke 0 (algebraMap ℂ B c)).sum (fun μ b'=>ke (ν+μ) (jd (cOf μ) (f.coeff ν)*b')) =
     ke (ν+0) (jd (cOf 0) (f.coeff ν)*algebraMap ℂ B c) from kE (by simp)]
    rw [add_zero,j9,sigmaAutB_zero_apply]
  rw [hR]
  refine congr_arg (fun F:(Fin 3 → ℤ) →₀ B=>F ρ) (kd rfl fun ν _=>?_)
  dsimp only
  have hfix:jd (cOf ν) (algebraMap ℂ B c)=algebraMap ℂ B c:=by
   apply kb;change jl (cOf ν) (ku c)=ku c
   rw [Qq]
  rw [zero_add,hfix,mul_comm]
 smul_def' c f:=by
  apply SkewL.ext;intro ρ
  simp only [Xq,MonoidHom.coe_mk,OneHom.coe_mk,coeff_smul_C,Finsupp.smul_apply,mul_def,coeff_single]
  rw [kE (by simp)]
  have h:(f.coeff.sum fun μ b'=>ke (0+μ) (jd (cOf μ) (algebraMap ℂ B c)*b')) =
   f.coeff.sum fun μ b'=>ke μ (c • b') :=
   kd rfl fun μ _=>by
    dsimp only
    have hfix:jd (cOf μ) (algebraMap ℂ B c)=algebraMap ℂ B c:=by
     apply kb;change jl (cOf μ) (ku c)=ku c
     rw [Qq]
    rw [zero_add,hfix,kV]
  rw [h]
  simp only [Ki,xj]
  rw [kx ρ]
  · simp
  · intro μ _ hne;exact kl (Ne.symm hne)
  · intro hρ;simp [kI.mp hρ]
lemma B_isDomain:IsDomain B:=by
 haveI:Nontrivial B:=⟨⟨0,1,fun h=>by
  have:=congr_arg (fun z:B=>ka 0 z.1) h;simp at this⟩⟩
 haveI:NoZeroDivisors B:=⟨fun {a b} hab=>by
  by_contra hne;push Not at hne
  obtain ⟨ha,hb⟩:=hne
  have hea:∃ n,ka n a.1 ≠ 0:=by
   by_contra h;push Not at h;exact ha (kb (Kc h))
  have heb:∃ n,ka n b.1 ≠ 0:=by
   by_contra h;push Not at h;exact hb (kb (Kc h))
  let m:=kS hea;let k:=kS heb
  have hm:=Kz hea;have hk:=Kz heb
  have hcm:=congr_arg (fun z:B=>ka (m+k) z.1) hab
  change ka (m+k) (a.1*b.1)=0 at hcm
  rw [k6,kx (m,k)] at hcm
  · exact mul_ne_zero hm hk hcm
  · intro p hp hne_p
    have hsum:=kt.mp hp
    by_cases hlt:p.1 < m
    · rw [not_not.mp (KG hea hlt),zero_mul]
    · have hlt2:p.2 < k:=by
       have:p.1 ≠ m:=fun h1=>hne_p (Prod.ext h1 (by omega))
       omega
      rw [not_not.mp (KG heb hlt2),mul_zero]
  · intro h;exact absurd (kt.mpr (rfl:m+k=m+k)) h⟩
 exact NoZeroDivisors.to_isDomain B
lemma sigmaAutB_ne_zero_iff (c:ℂ) (a:B):jd c a=0 ↔ a=0 :=
 ⟨fun h=>(jd c).injective (h.trans (map_zero _).symm),fun h=>by rw [h,map_zero]⟩
instance:Nontrivial SkewL :=
 ⟨⟨0,1,fun h=>by
  have:=congr_arg (fun f:SkewL=>ka 0 (f.coeff 0).1) h
  simp at this⟩⟩
instance:NoZeroDivisors SkewL:=by
 haveI:=B_isDomain
 refine ⟨fun {f g} hfg=>?_⟩
 by_contra hne
 push Not at hne
 obtain ⟨hf,hg⟩:=hne
 have hsf:f.coeff.support.Nonempty:=Xr.mpr fun h0 =>
  hf (SkewL.ext fun ρ=>by rw [h0];rfl)
 have hsg:g.coeff.support.Nonempty:=Xr.mpr fun h0 =>
  hg (SkewL.ext fun ρ=>by rw [h0];rfl)
 let sfLex:=f.coeff.support.image toLex
 let sgLex:=g.coeff.support.image toLex
 let ν₀:=ofLex (sfLex.max' (Finset.Nonempty.image hsf toLex))
 let μ₀:=ofLex (sgLex.max' (Finset.Nonempty.image hsg toLex))
 have hν₀_mem : ν₀ ∈ f.coeff.support:=by
  have h:=Xs sfLex (Finset.Nonempty.image hsf toLex)
  obtain ⟨ν,hν,heq⟩:=Kv.mp h
  have hνeq : ν=ν₀:=by simpa [ν₀] using congr_arg ofLex heq
  exact hνeq ▸ hν
 have hμ₀_mem : μ₀ ∈ g.coeff.support:=by
  have h:=Xs sgLex (Finset.Nonempty.image hsg toLex)
  obtain ⟨μ,hμ,heq⟩:=Kv.mp h
  have hμeq : μ=μ₀:=by simpa [μ₀] using congr_arg ofLex heq
  exact hμeq ▸ hμ
 have hν₀_max:∀ ν ∈ f.coeff.support,toLex ν ≤ toLex ν₀:=fun ν hν =>
  xk sfLex (toLex ν) (k2 toLex hν)
 have hμ₀_max:∀ μ ∈ g.coeff.support,toLex μ ≤ toLex μ₀:=fun μ hμ =>
  xk sgLex (toLex μ) (k2 toLex hμ)
 have hcoeff:=congr_arg (fun x:SkewL=>x.coeff (ν₀+μ₀)) hfg
 simp only [mul_def,coeff_zero,Finsupp.zero_apply,Ki,xj] at hcoeff
 have hsum_eq:(∑ ν ∈ f.coeff.support,∑ μ ∈ g.coeff.support,
  (ke (ν+μ) (jd (cOf μ) (f.coeff ν)*g.coeff μ)) (ν₀+μ₀)) =
  jd (cOf μ₀) (f.coeff ν₀)*g.coeff μ₀:=by
  rw [kx ν₀]
  · rw [kx μ₀]
    · simp
    · intro μ _ hne;exact kl (fun h=>hne (add_left_cancel h.symm))
    · intro h;exact absurd hμ₀_mem h
  · intro ν hν hne
    refine kw fun μ hμ=>?_
    refine kl fun heq=>?_
    have h1:toLex ν+toLex μ=toLex ν₀+toLex μ₀:=by
     have:=congr_arg toLex heq.symm
     simpa [toLex_add] using this
    have hlt:toLex ν < toLex ν₀:=lt_of_le_of_ne (hν₀_max ν hν) (fun h=>hne (congr_arg ofLex h))
    have hstrict:toLex ν+toLex μ < toLex ν₀+toLex μ₀ :=
     add_lt_add_of_lt_of_le hlt (hμ₀_max μ hμ)
    exact ne_of_lt hstrict h1
  · intro h;exact absurd hν₀_mem h
 rw [hsum_eq] at hcoeff
 have hfnz:f.coeff ν₀ ≠ 0:=ks.mp hν₀_mem
 have hgnz:g.coeff μ₀ ≠ 0:=ks.mp hμ₀_mem
 have h1:jd (cOf μ₀) (f.coeff ν₀) ≠ 0:=(sigmaAutB_ne_zero_iff _ _).not.mpr hfnz
 exact mul_ne_zero h1 hgnz hcoeff
lemma isDomain_SkewL:IsDomain SkewL:=NoZeroDivisors.to_isDomain SkewL
lemma sigmaAutB_tB_eq (c:ℂ) :
 jd c tB=tB*(jc c).unit⁻¹.val:=by
 have hu:=jc c
 have hmul:jd c tB*(1 - algebraMap ℂ B c*tB)=tB:=qI c
 have hinv:(1 - algebraMap ℂ B c*tB)*hu.unit⁻¹.val=1:=by
  have:=hu.unit.val_inv;rwa [hu.unit_spec] at this
 calc
  jd c tB=jd c tB*((1 - algebraMap ℂ B c*tB)*hu.unit⁻¹.val):=by
   rw [hinv,mul_one]
  _ = (jd c tB*(1 - algebraMap ℂ B c*tB))*hu.unit⁻¹.val:=(mul_assoc _ _ _).symm
  _ = tB*hu.unit⁻¹.val:=by rw [hmul]
lemma sigmaAutB_tB_pow_dvd (c:ℂ) (k:ℕ) (b:B) :
 tB^k ∣ b → tB^k ∣ jd c b:=by
 rintro ⟨q,rfl⟩
 rw [map_mul,map_pow,sigmaAutB_tB_eq c,mul_pow]
 exact ⟨((jc c).unit⁻¹.val)^k*jd c q,by ring⟩
lemma tB_pow_dvd_iff_coeff (k:ℕ) (b:B) :
 tB^k ∣ b ↔ ∀ m < k,ka m b.1=0:=by
 constructor
 · rintro ⟨q,rfl⟩ m hm
   change ka m (kj^k*q.1)=0
   rw [KH]
   exact if_neg (by omega)
 · intro hvan
   obtain ⟨q,hq,heq⟩:=qZ b.2 k hvan
   exact ⟨⟨q,hq⟩,kb heq⟩
lemma tB_pow_mul_dvd {k l:ℕ} {a b:B} (ha:tB^k ∣ a) (hb:tB^l ∣ b) :
 tB^(k+l) ∣ a*b:=by
 obtain ⟨qa,rfl⟩:=ha;obtain ⟨qb,rfl⟩:=hb
 exact ⟨qa*qb,by rw [pow_add];ring⟩
def natSum (ν : Fin 3 → ℤ):ℕ :=
 (ν 0).toNat+(ν 1).toNat+(ν 2).toNat
lemma natSum_add {ν μ : Fin 3 → ℤ} (hν : ∀ j,0 ≤ ν j) (hμ : ∀ j,0 ≤ μ j) :
 natSum (ν+μ)=natSum ν+natSum μ:=by
 simp only [natSum,KC]
 have h0:=hν 0;have h1:=hν 1;have h2:=hν 2
 have g0:=hμ 0;have g1:=hμ 1;have g2:=hμ 2
 omega
lemma natSum_zero:natSum 0=0:=by simp [natSum]
def memA (f:SkewL):Prop :=
 ∀ ν ∈ f.coeff.support,(∀ j,0 ≤ ν j) ∧ tB^natSum ν ∣ f.coeff ν
def subalgA:Subalgebra ℂ SkewL where
 carrier:={f | memA f}
 zero_mem':=fun ν hν=>by simp at hν
 one_mem':=fun ν hν=>by
  have h0 : ν=0:=by
   by_contra hne;exact (ks.mp hν) (by simp [kl hne])
  subst h0;exact ⟨fun _=>le_refl 0,by simp [natSum_zero]⟩
 add_mem':=fun {f g} hf hg ν hν=>by
  by_cases h1 : ν ∈ f.coeff.support
  · by_cases h2 : ν ∈ g.coeff.support
    · exact ⟨(hf ν h1).1,dvd_add (hf ν h1).2 (hg ν h2).2⟩
    · have hg0:g.coeff ν=0:=kI.mp h2
      simpa [coeff_add,hg0] using hf ν h1
  · have hf0:f.coeff ν=0:=kI.mp h1
    have h2 : ν ∈ g.coeff.support:=by
     rw [ks,coeff_add,k1,hf0,zero_add] at hν
     exact ks.mpr hν
    simpa [coeff_add,hf0] using hg ν h2
 mul_mem':=fun {f g} hf hg ρ hρ=>by
  have hsum:(f*g).coeff ρ =
   ∑ ν ∈ f.coeff.support,∑ μ ∈ g.coeff.support,
    (ke (ν+μ) (jd (cOf μ) (f.coeff ν)*g.coeff μ)) ρ:=by
   simp [mul_def,Ki]
  rw [ks,hsum] at hρ
  obtain ⟨ν,hν,hνne⟩:=pZ hρ
  obtain ⟨μ,hμ,hμne⟩:=pZ hνne
  have hρ_eq : ρ=ν+μ:=by
   by_contra hne;exact hμne (kl hne)
  refine ⟨fun j=>by rw [hρ_eq,KC];exact add_nonneg ((hf ν hν).1 j) ((hg μ hμ).1 j),?_⟩
  rw [hsum]
  refine Ps fun ν' hν'=>Ps fun μ' hμ'=>?_
  by_cases heq : ν'+μ'=ρ
  · have hns:=natSum_add (hf ν' hν').1 (hg μ' hμ').1
    rw [← heq,kT,hns]
    exact tB_pow_mul_dvd (sigmaAutB_tB_pow_dvd _ _ _ (hf ν' hν').2) (hg μ' hμ').2
  · rw [kl (Ne.symm heq)];exact dvd_zero _
 algebraMap_mem':=fun c ν hν=>by
  have h0 : ν=0:=by
   by_contra hne
   exact (ks.mp hν) (kl hne)
  subst h0;exact ⟨fun _=>le_refl 0,by simp [natSum_zero]⟩
abbrev ARing:Type:=↥subalgA
lemma ofB_memA (b:B):ofB b ∈ subalgA:=fun ν hν=>by
 have h0 : ν=0:=by
  by_contra hne;exact (ks.mp hν) (kl hne)
 subst h0;exact ⟨fun _=>le_refl 0,by simp [natSum_zero]⟩
def tA:ARing:=⟨ofB tB,ofB_memA tB⟩
def yVar (j:Fin 3):SkewL:=single (kp j 1) tB
lemma yVar_memA (j:Fin 3):yVar j ∈ subalgA:=fun ν hν=>by
 have h0 : ν=kp j 1:=by
  by_contra hne;exact (ks.mp hν) (kl hne)
 subst h0
 refine ⟨fun i=>by by_cases h:i=j <;> simp [h],?_⟩
 have hns:natSum (kp j 1)=1:=by fin_cases j <;> simp [natSum]
 rw [hns,pow_one];simp [yVar]
def yA (j:Fin 3):ARing:=⟨yVar j,yVar_memA j⟩
def xVar (j:Fin 3):SkewL:=ofB tB*uVar j
lemma xVar_eq_yVar_mul (j:Fin 3) :
 xVar j=yVar j*ofB (jc (jy j)).unit⁻¹.val:=by
 simp only [xVar,yVar,ofB,uVar,single_mul_single,zero_add,add_zero,j9,map_one,one_mul,
  mul_one,sigmaAutB_zero_apply]
 rw [wd,pH,one_mul,sigmaAutB_tB_eq (jy j)]
lemma xVar_memA (j:Fin 3):xVar j ∈ subalgA:=by
 rw [xVar_eq_yVar_mul];exact subalgA.mul_mem (yVar_memA j) (ofB_memA _)
def xA (j:Fin 3):ARing:=⟨xVar j,xVar_memA j⟩
end SkewL
structure SkewPoly (S:Type*) [Ring S] (φ : S ≃+* S) where
 coeff:ℕ →₀ S
namespace SkewPoly
variable {S:Type*} [Ring S] {φ : S ≃+* S}
lemma ext {f g:SkewPoly S φ} (h:∀ k,f.coeff k=g.coeff k):f=g:=by
 cases f;cases g;congr;exact Xn h
def single (n:ℕ) (a:S):SkewPoly S φ:=⟨ke n a⟩
instance:Zero (SkewPoly S φ):=⟨⟨0⟩⟩
instance:One (SkewPoly S φ):=⟨single 0 1⟩
instance:Add (SkewPoly S φ):=⟨fun f g=>⟨f.coeff+g.coeff⟩⟩
instance:Neg (SkewPoly S φ):=⟨fun f=>⟨-f.coeff⟩⟩
instance:Sub (SkewPoly S φ):=⟨fun f g=>⟨f.coeff - g.coeff⟩⟩
instance:Mul (SkewPoly S φ) :=
 ⟨fun f g=>⟨f.coeff.sum fun d a=>g.coeff.sum fun e b =>
  ke (d+e) (a*(φ^d) b)⟩⟩
instance:SMul ℕ (SkewPoly S φ):=⟨fun n f=>⟨n • f.coeff⟩⟩
instance:SMul ℤ (SkewPoly S φ):=⟨fun n f=>⟨n • f.coeff⟩⟩
@[simp] lemma coeff_zero:(0:SkewPoly S φ).coeff=0:=rfl
@[simp] lemma coeff_one:(1:SkewPoly S φ).coeff=ke 0 1:=rfl
@[simp] lemma coeff_add (f g:SkewPoly S φ):(f+g).coeff=f.coeff+g.coeff:=rfl
@[simp] lemma coeff_neg (f:SkewPoly S φ):(-f).coeff=-f.coeff:=rfl
@[simp] lemma coeff_sub (f g:SkewPoly S φ):(f - g).coeff=f.coeff - g.coeff:=rfl
@[simp] lemma coeff_single (n:ℕ) (a:S):(single (φ:=φ) n a).coeff=ke n a:=rfl
lemma mul_def (f g:SkewPoly S φ) :
 (f*g).coeff=f.coeff.sum fun d a=>g.coeff.sum fun e b =>
  ke (d+e) (a*(φ^d) b):=rfl
lemma single_mul_single (d e:ℕ) (a b:S) :
 single (φ:=φ) d a*single (φ:=φ) e b=single (d+e) (a*(φ^d) b):=by
 apply SkewPoly.ext;intro k
 change ((ke d a).sum fun d' a'=>(ke e b).sum fun e' b' =>
  ke (d'+e') (a'*(φ^d') b')) k=_
 rw [kE (by simp),kE (by simp)]
 rfl
instance:AddCommGroup (SkewPoly S φ) where
 add_assoc a b c:=by apply ext;intro k;simp [add_assoc]
 zero_add a:=by apply ext;intro k;simp
 add_zero a:=by apply ext;intro k;simp
 nsmul n f:=n • f
 nsmul_zero f:=by apply ext;intro k;change ((0:ℕ) • f.coeff) k=0;simp
 nsmul_succ n f:=by
  apply ext;intro k
  change ((n+1) • f.coeff k)=(n • f.coeff k)+f.coeff k
  rw [add_smul,one_smul]
 zsmul n f:=n • f
 zsmul_zero' f:=by apply ext;intro k;change ((0:ℤ) • f.coeff) k=0;simp
 zsmul_succ' n f:=by
  apply ext;intro k
  change ((n.succ:ℤ) • f.coeff k)=((n:ℤ) • f.coeff k)+f.coeff k
  push_cast;rw [add_zsmul,one_zsmul]
 zsmul_neg' n f:=by
  apply ext;intro k
  change ((Xo n) • f.coeff k)=-(((n.succ:ℕ):ℤ) • f.coeff k)
  rw [Xp,neg_zsmul];norm_cast
 neg_add_cancel a:=by apply ext;intro k;simp
 add_comm a b:=by apply ext;intro k;simp [add_comm]
 sub_eq_add_neg a b:=by apply ext;intro k;simp [sub_eq_add_neg]
instance:Ring (SkewPoly S φ) where
 left_distrib f g h:=by
  apply SkewPoly.ext;intro k
  have h1:(f*(g+h)).coeff=(f*g).coeff+(f*h).coeff:=by
   simp only [mul_def,coeff_add,← KW]
   refine kd rfl fun d _=>?_
   exact pb (by intro _;simp) (by intro e x y;simp [map_add,mul_add,k0])
  exact congr_arg (fun F:ℕ →₀ S=>F k) h1
 right_distrib f g h:=by
  apply SkewPoly.ext;intro k
  have h1:((f+g)*h).coeff=(f*h).coeff+(g*h).coeff:=by
   simp only [mul_def,coeff_add]
   exact pb (by intro _;simp) (by
    intro d x y;rw [← KW]
    exact kd rfl fun e _=>by simp [add_mul,k0])
  exact congr_arg (fun F:ℕ →₀ S=>F k) h1
 zero_mul f:=by apply SkewPoly.ext;intro k;simp [mul_def]
 mul_zero f:=by apply SkewPoly.ext;intro k;simp [mul_def]
 one_mul f:=by
  apply SkewPoly.ext;intro k;simp only [mul_def,coeff_one]
  rw [kE (by simp)]
  have h:(f.coeff.sum fun e b=>ke (0+e) (1*(φ^0) b))=f.coeff :=
   (kd rfl fun e _=>by simp).trans (pG f.coeff)
  exact congr_arg (fun F:ℕ →₀ S=>F k) h
 mul_one f:=by
  apply SkewPoly.ext;intro k;simp only [mul_def,coeff_one]
  have h:(f.coeff.sum fun d a=>(ke 0 (1:S)).sum fun e b =>
   ke (d+e) (a*(φ^d) b))=f.coeff:=by
   refine (kd rfl fun d _=>?_).trans (pG f.coeff)
   dsimp only
   rw [show (ke 0 (1:S)).sum (fun e b=>ke (d+e) (f.coeff d*(φ^d) b)) =
    ke (d+0) (f.coeff d*(φ^d) 1) from kE (by simp)]
   simp
  exact congr_arg (fun F:ℕ →₀ S=>F k) h
 mul_assoc f g h:=by
  apply SkewPoly.ext;intro k
  have stepL:(f.coeff.sum fun d a=>g.coeff.sum fun e b=>ke (d+e) (a*(φ^d) b)).sum
   (fun i x=>h.coeff.sum fun l c=>ke (i+l) (x*(φ^i) c)) =
   f.coeff.sum fun d a=>g.coeff.sum fun e b=>h.coeff.sum fun l c =>
    ke (d+e+l) ((a*(φ^d) b)*(φ^(d+e)) c):=by
   rw [Kb (by intro _;simp) (by
    intro i x y;change h.coeff.sum _ = h.coeff.sum _+h.coeff.sum _
    rw [← KW]
    exact kd rfl fun l _=>by simp [add_mul,k0])]
   refine kd rfl fun d _=>?_
   dsimp only
   rw [Kb (by intro _;simp) (by
    intro i x y;change h.coeff.sum _ = h.coeff.sum _+h.coeff.sum _
    rw [← KW]
    exact kd rfl fun l _=>by simp [add_mul,k0])]
   exact kd rfl fun e _=>by dsimp only;exact kE (by simp)
  have stepR:(f.coeff.sum fun d a=>(g.coeff.sum fun e b=>h.coeff.sum fun l c =>
   ke (e+l) (b*(φ^e) c)).sum fun j y =>
   ke (d+j) (a*(φ^d) y)) =
   f.coeff.sum fun d a=>g.coeff.sum fun e b=>h.coeff.sum fun l c =>
    ke (d+(e+l)) (a*(φ^d) (b*(φ^e) c)):=by
   refine kd rfl fun d _=>?_
   dsimp only
   rw [Kb (by intro _;simp) (by intro j x y;simp [map_add,mul_add,k0])]
   refine kd rfl fun e _=>?_
   dsimp only
   rw [Kb (by intro _;simp) (by intro j x y;simp [map_add,mul_add,k0])]
   exact kd rfl fun l _=>by dsimp only;exact kE (by simp)
  change ((f.coeff.sum fun d a=>g.coeff.sum fun e b=>ke (d+e) (a*(φ^d) b)).sum
   (fun i x=>h.coeff.sum fun l c=>ke (i+l) (x*(φ^i) c))) k =
   (f.coeff.sum fun d a=>(g.coeff.sum fun e b=>h.coeff.sum fun l c =>
    ke (e+l) (b*(φ^e) c)).sum fun j y =>
    ke (d+j) (a*(φ^d) y)) k
  rw [stepL,stepR]
  refine congr_arg (fun F:ℕ →₀ S=>F k) (kd rfl fun d _ =>
   kd rfl fun e _=>kd rfl fun l _=>?_)
  dsimp only;rw [add_assoc,map_mul,mul_assoc,pow_add];rfl
def deg (f:SkewPoly S φ):ℕ :=
 if h:f.coeff.support.Nonempty then f.coeff.support.max' h else 0
lemma coeff_eq_zero_of_deg_lt {f:SkewPoly S φ} {k:ℕ} (hk:f.deg < k):f.coeff k=0:=by
 by_contra hne
 have hmem:k ∈ f.coeff.support:=ks.mpr hne
 have hne_s:f.coeff.support.Nonempty:=⟨k,hmem⟩
 have hle:k ≤ f.deg:=by
  simp only [deg,dif_pos hne_s];exact xk _ k hmem
 omega
lemma single_mul_apply_eq (d:ℕ) (a:S) (g:SkewPoly S φ) (k:ℕ) :
 (single (φ:=φ) d a*g).coeff k =
  if d ≤ k then a*(φ^d) (g.coeff (k - d)) else 0:=by
 change ((ke d a).sum fun d' a'=>g.coeff.sum fun e b =>
  ke (d'+e) (a'*(φ^d') b)) k=_
 rw [kE (by simp)]
 simp only [Ki,xj]
 by_cases hdk:d ≤ k
 · rw [if_pos hdk]
   by_cases hmem:k - d ∈ g.coeff.support
   · rw [kx (k - d)]
     · rw [show d+(k - d)=k by omega,kT]
     · intro e _ hne;exact kl (by omega)
     · intro h;exact absurd hmem h
   · have h0:g.coeff (k - d)=0:=kI.mp hmem
     rw [h0,map_zero,mul_zero]
     refine kw fun e he=>kl ?_
     intro heq;exact hmem (by rwa [show k - d=e by omega])
 · rw [if_neg hdk]
   exact kw fun e _=>kl (by omega)
theorem isNoetherianRing [IsNoetherianRing S]:IsNoetherianRing (SkewPoly S φ):=by
 rw [isNoetherianRing_iff]
 refine ⟨fun J=>?_⟩
 let L:Ideal S :=
  { carrier:={a:S | ∃ (d:ℕ) (f:SkewPoly S φ),f ∈ J ∧
     (∀ k > d,f.coeff k=0) ∧ f.coeff d=(φ^d) a}
    zero_mem':=⟨0,0,J.zero_mem,fun _ _=>rfl,by simp⟩
    add_mem':=by
     rintro a b ⟨d₁,f₁,hf₁,hdeg₁,hc₁⟩ ⟨d₂,f₂,hf₂,hdeg₂,hc₂⟩
     let d:=max d₁ d₂
     let g₁:=single (φ:=φ) (d - d₁) 1*f₁
     let g₂:=single (φ:=φ) (d - d₂) 1*f₂
     refine ⟨d,g₁+g₂,J.add_mem (J.smul_mem _ hf₁) (J.smul_mem _ hf₂),?_,?_⟩
     · intro k hk
       simp only [coeff_add,k1,g₁,g₂,single_mul_apply_eq]
       rw [if_pos (by omega),if_pos (by omega),hdeg₁ _ (by omega),hdeg₂ _ (by omega)]
       simp
     · simp only [coeff_add,k1,g₁,g₂,single_mul_apply_eq]
       rw [if_pos (Nat.sub_le d d₁),if_pos (Nat.sub_le d d₂),
        show d - (d - d₁)=d₁ by omega,show d - (d - d₂)=d₂ by omega,hc₁,hc₂]
       simp only [one_mul,← map_add]
       congr 1
       have hp1:(φ^(d - d₁)) ((φ^d₁) a)=(φ^d) a:=by
        change ((φ^(d - d₁))*(φ^d₁)) a=(φ^d) a;rw [← pow_add,show d - d₁+d₁=d by omega]
       have hp2:(φ^(d - d₂)) ((φ^d₂) b)=(φ^d) b:=by
        change ((φ^(d - d₂))*(φ^d₂)) b=(φ^d) b;rw [← pow_add,show d - d₂+d₂=d by omega]
       rw [map_add,hp1,hp2]
    smul_mem':=by
     rintro s a ⟨d,f,hf,hdeg,hc⟩
     refine ⟨d,single (φ:=φ) 0 ((φ^d) s)*f,J.smul_mem _ hf,?_,?_⟩
     · intro k hk;rw [single_mul_apply_eq,if_pos (KD k),pV,hdeg k hk];simp
     · rw [single_mul_apply_eq,if_pos (KD d),pV,hc,pow_zero]
       change (φ^d) s*(φ^d) a=(φ^d) (s*a)
       exact (map_mul (φ^d) s a).symm}
 obtain ⟨T,hT⟩:=(isNoetherianRing_iff.mp (inferInstance:IsNoetherianRing S)).noetherian L
 have hpick:∀ c ∈ T,∃ (d:ℕ) (f:SkewPoly S φ),f ∈ J ∧
  (∀ k > d,f.coeff k=0) ∧ f.coeff d=(φ^d) c:=fun c hc=>by
  have:c ∈ L:=by rw [← hT];exact kQ hc
  exact this
 choose dOf fOf hfMem hfDeg hfCoeff using hpick
 let D:ℕ:=T.attach.sup fun c=>dOf c.1 c.2
 have hD_ge:∀ c (hc:c ∈ T),dOf c hc ≤ D:=fun c hc =>
  xl (f:=fun x:{x // x ∈ T}=>dOf x.1 x.2) (kU T ⟨c,hc⟩)
 let low:Submodule S (Fin D → S) :=
  { carrier:={v | (∑ i:Fin D,single (φ:=φ) i.1 (v i)) ∈ J}
    zero_mem':=by
     change (∑ i:Fin D,single (φ:=φ) i.1 (0:S)) ∈ J
     have h0:(∑ i:Fin D,single (φ:=φ) i.1 (0:S))=0 :=
      kw fun i _=>by apply SkewPoly.ext;intro k;simp
     rw [h0];exact J.zero_mem
    add_mem':=fun {u v} hu hv=>by
     have:(∑ i:Fin D,single (φ:=φ) i.1 (u i+v i)) =
      (∑ i:Fin D,single (φ:=φ) i.1 (u i))+(∑ i:Fin D,single (φ:=φ) i.1 (v i)):=by
      rw [← kD]
      exact kd rfl fun i _=>by apply SkewPoly.ext;intro k;simp [k0]
     simpa [this] using J.add_mem hu hv
    smul_mem':=fun s {v} hv=>by
     have:(∑ i:Fin D,single (φ:=φ) i.1 (s*v i)) =
      single (φ:=φ) 0 s*(∑ i:Fin D,single (φ:=φ) i.1 (v i)):=by
      rw [kB]
      exact kd rfl fun i _=>by rw [single_mul_single];simp
     simpa [this] using J.smul_mem _ hv}
 obtain ⟨U,hU⟩:=(inferInstance:IsNoetherian S (Fin D → S)).noetherian low
 let G:Finset (SkewPoly S φ) :=
  (T.attach.image fun c=>fOf c.1 c.2) ∪
  (U.image fun v=>∑ i:Fin D,single (φ:=φ) i.1 (v i))
 refine ⟨G,le_antisymm ?_ ?_⟩
 · rw [Pt]
   intro g hg
   change g ∈ G at hg
   simp only [G,Xu,Kv,kU,true_and] at hg
   rcases hg with ⟨⟨c,hc⟩,rfl⟩ | ⟨v,hv,rfl⟩
   · exact hfMem c hc
   · have:v ∈ low:=by rw [← hU];exact kQ hv
     exact this
 · intro g hg
   have hred:∀ (N:ℕ) (g:SkewPoly S φ),g ∈ J → (∀ k ≥ N,g.coeff k=0) →
    g ∈ kC (SkewPoly S φ) (G:Set (SkewPoly S φ)):=by
    intro N
    induction N with
    | zero =>
     intro g _ h0
     have hg0:g=0:=by apply SkewPoly.ext;intro k;exact h0 k (KD k)
     rw [hg0];exact pD _
    | succ k ih =>
     intro g hgJ hdeg
     by_cases hkD:k < D
     · let v:Fin D → S:=fun i=>g.coeff i.1
       have hgv:g=∑ i:Fin D,single (φ:=φ) i.1 (v i):=by
        apply SkewPoly.ext;intro m
        have hsum_c:(∑ i:Fin D,single (φ:=φ) i.1 (v i)).coeff m =
         ∑ i:Fin D,(ke i.1 (v i)) m:=by
         induction (K9:Finset (Fin D)) using kz with
         | empty=>simp
         | insert a s ha ihs=>rw [km ha,coeff_add,k1,ihs,km ha];rfl
        rw [hsum_c]
        by_cases hmD:m < D
        · rw [kx ⟨m,hmD⟩]
          · simp [v]
          · intro i _ hne;exact kl (fun h=>hne (Fin.ext h.symm))
          · intro h;simp at h
        · rw [hdeg m (by omega)]
          exact (kw fun i _=>kl (by omega)).symm
       have hvlow:v ∈ low:=by change _ ∈ J;rwa [← hgv]
       rw [← hU] at hvlow
       refine Eq.mp ?_ (kP (p:=fun w _=>(∑ i:Fin D,single (φ:=φ) i.1 (w i)) ∈
        kC (SkewPoly S φ) (G:Set (SkewPoly S φ))) ?_ ?_ ?_ ?_ hvlow)
       · rw [← hgv]
       · intro w hw
         exact kQ (Po _ (k2 _ hw))
       · have h0:(∑ i:Fin D,single (φ:=φ) i.1 (0:S))=0 :=
          kw fun i _=>by apply SkewPoly.ext;intro m;simp
         exact h0.symm ▸ pD _
       · intro w₁ w₂ _ _ hw₁ hw₂
         have:(∑ i:Fin D,single (φ:=φ) i.1 (w₁ i+w₂ i)) =
          (∑ i:Fin D,single (φ:=φ) i.1 (w₁ i))+(∑ i:Fin D,single (φ:=φ) i.1 (w₂ i)):=by
          rw [← kD]
          exact kd rfl fun i _=>by apply SkewPoly.ext;intro m;simp [k0]
         simpa [this] using kW _ hw₁ hw₂
       · intro s w _ hw
         have:(∑ i:Fin D,single (φ:=φ) i.1 (s*w i)) =
          single (φ:=φ) 0 s*(∑ i:Fin D,single (φ:=φ) i.1 (w i)):=by
          rw [kB]
          exact kd rfl fun i _=>by rw [single_mul_single];simp
         simpa [this] using k9 _ (single (φ:=φ) 0 s) hw
     ·
      let a:S:=(φ.symm^k) (g.coeff k)
      have ha_eq:(φ^k) a=g.coeff k:=by
       have hinv:∀ (n:ℕ) (x:S),(φ^n) ((φ.symm^n) x)=x:=fun n=>by
        induction n with
        | zero=>intro _;rfl
        | succ n ihn =>
         intro x
         rw [pow_succ' φ n,pow_succ φ.symm n]
         change φ ((φ^n) ((φ.symm^n) (φ.symm x)))=x
         rw [ihn (φ.symm x),φ.apply_symm_apply]
       exact hinv k (g.coeff k)
      have haL:a ∈ L:=⟨k,g,hgJ,fun m hm=>hdeg m (by omega),ha_eq.symm⟩
      rw [← hT] at haL
      have hlin:∃ (s:{c // c ∈ T} → S),a=∑ c ∈ T.attach,s c*c.1:=by
       rw [pr] at haL
       obtain ⟨l,hl⟩:=haL
       refine ⟨fun c=>l c,?_⟩
       rw [← hl,ps,Ki]
       exact Km (fun x _=>kU T x) (fun x _ hnot=>by
        simp [kI.mp hnot])
      obtain ⟨s,hs⟩:=hlin
      let q:SkewPoly S φ:=∑ c ∈ T.attach,single (φ:=φ) (k - dOf c.1 c.2) ((φ^k) (s c))*fOf c.1 c.2
      have hq_mem:q ∈ kC (SkewPoly S φ) (G:Set (SkewPoly S φ)) :=
       Ka _ fun c _ =>
        k9 _ _ (kQ (Pp _
         (k2 _ (kU T c))))
      have hq_J:q ∈ J:=J.sum_mem fun c _=>J.smul_mem _ (hfMem c.1 c.2)
      have hq_deg:∀ m ≥ k+1,q.coeff m=0:=fun m hm=>by
       have hsum_c:q.coeff m=∑ c ∈ T.attach,
        (single (φ:=φ) (k - dOf c.1 c.2) ((φ^k) (s c))*fOf c.1 c.2).coeff m:=by
        have haux:∀ u:Finset {c // c ∈ T},
         (∑ c ∈ u,single (φ:=φ) (k - dOf c.1 c.2) ((φ^k) (s c))*fOf c.1 c.2).coeff m =
         ∑ c ∈ u,(single (φ:=φ) (k - dOf c.1 c.2) ((φ^k) (s c))*fOf c.1 c.2).coeff m:=by
         intro u;induction u using kz with
         | empty=>simp
         | insert x t hx iht=>rw [km hx,coeff_add,k1,iht,km hx]
        exact haux T.attach
       rw [hsum_c]
       refine kw fun c _=>?_
       have hle:dOf c.1 c.2 ≤ k:=(hD_ge c.1 c.2).trans (by omega)
       rw [single_mul_apply_eq,if_pos (by omega),hfDeg c.1 c.2 _ (by omega),map_zero,mul_zero]
      have hq_k:q.coeff k=g.coeff k:=by
       have hsum_c:q.coeff k=∑ c ∈ T.attach,
        (single (φ:=φ) (k - dOf c.1 c.2) ((φ^k) (s c))*fOf c.1 c.2).coeff k:=by
        have haux:∀ u:Finset {c // c ∈ T},
         (∑ c ∈ u,single (φ:=φ) (k - dOf c.1 c.2) ((φ^k) (s c))*fOf c.1 c.2).coeff k =
         ∑ c ∈ u,(single (φ:=φ) (k - dOf c.1 c.2) ((φ^k) (s c))*fOf c.1 c.2).coeff k:=by
         intro u;induction u using kz with
         | empty=>simp
         | insert x t hx iht=>rw [km hx,coeff_add,k1,iht,km hx]
        exact haux T.attach
       rw [hsum_c,← ha_eq,hs,map_sum]
       refine kd rfl fun c _=>?_
       have hle:dOf c.1 c.2 ≤ k:=(hD_ge c.1 c.2).trans (by omega)
       rw [single_mul_apply_eq,if_pos (by omega),show k - (k - dOf c.1 c.2)=dOf c.1 c.2 by omega,
        hfCoeff c.1 c.2,map_mul]
       congr 1
       change ((φ^(k - dOf c.1 c.2))*(φ^dOf c.1 c.2)) c.1=(φ^k) c.1
       rw [← pow_add,show k - dOf c.1 c.2+dOf c.1 c.2=k by omega]
      have hrem_deg:∀ m ≥ k,(g - q).coeff m=0:=fun m hm=>by
       simp only [coeff_sub,Finsupp.sub_apply]
       by_cases hmk:m=k
       · subst hmk;rw [hq_k,sub_self]
       · rw [hdeg m (by omega),hq_deg m (by omega),sub_self]
      have hrem:=ih (g - q) (J.sub_mem hgJ hq_J) hrem_deg
      simpa [sub_add_cancel] using kW _ hrem hq_mem
   exact hred (g.deg+1) g hg (fun k hk=>coeff_eq_zero_of_deg_lt (by omega))
def opRingEquiv (S:Type*) [Ring S] (φ : S ≃+* S) :
 (SkewPoly S φ)ᵐᵒᵖ ≃+* SkewPoly Sᵐᵒᵖ
  { toFun:=fun x=>kc (φ.symm x.unop)
    invFun:=fun x=>kc (φ x.unop)
    left_inv:=fun x=>by simp
    right_inv:=fun x=>by simp
    map_mul':=fun x y=>by simp
    map_add':=fun x y=>by simp}:=by
 let ψ : Sᵐᵒᵖ ≃+* Sᵐᵒᵖ :=
  { toFun:=fun x=>kc (φ.symm x.unop)
    invFun:=fun x=>kc (φ x.unop)
    left_inv:=fun x=>by simp
    right_inv:=fun x=>by simp
    map_mul':=fun x y=>by simp
    map_add':=fun x y=>by simp}
 have hpow:∀ (n:ℕ) (a:S),(φ.symm^n) a=((ψ^n) (kc a)).unop:=fun n a=>by
  induction n with
  | zero=>rfl
  | succ n ih =>
   rw [pow_succ',pow_succ']
   change φ.symm ((φ.symm^n) a)=(ψ ((ψ^n) (kc a))).unop
   rw [ih];rfl
 exact
  { toFun:=fun x=>⟨x.unop.coeff.sum fun d a=>ke d (kc ((φ.symm^d) a))⟩
    invFun:=fun y=>kc ⟨y.coeff.sum fun d a=>ke d ((φ^d) a.unop)⟩
    left_inv:=fun x=>by
     apply kG;apply SkewPoly.ext;intro k
     change ((x.unop.coeff.sum fun d a=>ke d (kc ((φ.symm^d) a))).sum
      fun d a=>ke d ((φ^d) a.unop)) k=x.unop.coeff k
     rw [Kb (by intro _;simp) (by intro d a b;simp [map_add,k0])]
     have h:(x.unop.coeff.sum fun d a=>ke d ((φ^d) ((φ.symm^d) a)))=x.unop.coeff:=by
      refine (kd rfl fun d _=>?_).trans (pG x.unop.coeff)
      dsimp only;congr 1
      have hinv:∀ (n:ℕ) (a:S),(φ^n) ((φ.symm^n) a)=a:=fun n=>by
       induction n with
       | zero=>intro _;rfl
       | succ n ihn =>
        intro a;rw [pow_succ' φ n,pow_succ φ.symm n]
        change φ ((φ^n) ((φ.symm^n) (φ.symm a)))=a
        rw [ihn,φ.apply_symm_apply]
      exact hinv d _
     simpa [kE] using congr_arg (fun F:ℕ →₀ S=>F k) h
    right_inv:=fun y=>by
     apply SkewPoly.ext;intro k
     change ((y.coeff.sum fun d a=>ke d ((φ^d) a.unop)).sum
      fun d a=>ke d (kc ((φ.symm^d) a))) k=y.coeff k
     rw [Kb (by intro _;simp) (by intro d a b;simp [map_add,k0])]
     have h:(y.coeff.sum fun d a=>ke d (kc ((φ.symm^d) ((φ^d) a.unop))))=y.coeff:=by
      refine (kd rfl fun d _=>?_).trans (pG y.coeff)
      dsimp only;congr 1;apply kG
      have hinv:∀ (n:ℕ) (a:S),(φ.symm^n) ((φ^n) a)=a:=fun n=>by
       induction n with
       | zero=>intro _;rfl
       | succ n ihn =>
        intro a;rw [pow_succ' φ.symm n,pow_succ φ n]
        change φ.symm ((φ.symm^n) ((φ^n) (φ a)))=a
        rw [ihn,φ.symm_apply_apply]
      exact hinv d _
     simpa [kE] using congr_arg (fun F:ℕ →₀ Sᵐᵒᵖ=>F k) h
    map_add':=fun x y=>by
     apply SkewPoly.ext;intro k
     change ((x.unop.coeff+y.unop.coeff).sum fun d a=>ke d (kc ((φ.symm^d) a))) k=_
     rw [pb (by intro _;simp) (by intro d a b;simp [map_add,k0])]
     rfl
    map_mul':=fun x y=>by
     apply SkewPoly.ext;intro k
     simp only [p0,mul_def]
     have hL1:((y.unop.coeff.sum fun e b=>x.unop.coeff.sum fun d a =>
      ke (e+d) (b*(φ^e) a)).sum fun m c =>
       ke m (kc ((φ.symm^m) c))) =
      y.unop.coeff.sum fun e b=>x.unop.coeff.sum fun d a =>
       ke (e+d) (kc ((φ.symm^(e+d)) (b*(φ^e) a))):=by
      rw [Kb (by intro _;simp) (by intro m a b;simp [map_add,k0])]
      refine kd rfl fun e _=>?_;dsimp only
      rw [Kb (by intro _;simp) (by intro m a b;simp [map_add,k0])]
      refine kd rfl fun d _=>?_;dsimp only
      exact kE (by simp)
     rw [hL1]
     have hswap:(y.unop.coeff.sum fun e b=>x.unop.coeff.sum fun d a =>
      ke (e+d) (kc ((φ.symm^(e+d)) (b*(φ^e) a)))) =
      (x.unop.coeff.sum fun d a=>y.unop.coeff.sum fun e b =>
       ke (d+e) (kc ((φ.symm^d) a)*(ψ^d) (kc ((φ.symm^e) b)))):=by
      rw [Xv]
      refine kd rfl fun d _=>kd rfl fun e _=>?_
      dsimp only
      rw [add_comm e d];congr 1
      have hψ : ∀ (n:ℕ) (a:S),(ψ^n) (kc a)=kc ((φ.symm^n) a):=fun n=>by
       induction n with
       | zero=>intro a;simp
       | succ n ih =>
        intro a;rw [pow_succ',pow_succ'];change ψ ((ψ^n) (kc a))=_
        rw [ih];rfl
      rw [map_mul,hψ d ((φ.symm^e) ((Kq y).coeff e))]
      change kc (((φ.symm^(d+e)) ((Kq y).coeff e)) *
       ((φ.symm^(d+e)) ((φ^e) ((Kq x).coeff d)))) =
       kc (((φ.symm^d) ((φ.symm^e) ((Kq y).coeff e))) *
        ((φ.symm^d) ((Kq x).coeff d)))
      congr 1
      have h1:(φ.symm^(d+e)) ((φ^e) ((Kq x).coeff d)) =
       (φ.symm^d) ((Kq x).coeff d):=by
       have hinv:∀ (n:ℕ) (a:S),(φ.symm^n) ((φ^n) a)=a:=fun n=>by
        induction n with
        | zero=>intro _;rfl
        | succ n ihn =>
         intro a;rw [pow_succ' φ.symm n,pow_succ φ n]
         change φ.symm ((φ.symm^n) ((φ^n) (φ a)))=a
         rw [ihn,φ.symm_apply_apply]
       rw [pow_add];exact congr_arg (φ.symm^d) (hinv e _)
      rw [h1,pow_add];rfl
     have hR:(x.unop.coeff.sum fun d a=>ke d (kc ((φ.symm^d) a))).sum
      (fun d a=>(y.unop.coeff.sum fun e b=>ke e (kc ((φ.symm^e) b))).sum
       fun e b=>ke (d+e) (a*(ψ^d) b)) =
      x.unop.coeff.sum fun d a=>y.unop.coeff.sum fun e b =>
       ke (d+e) (kc ((φ.symm^d) a)*(ψ^d) (kc ((φ.symm^e) b))):=by
      rw [Kb (by intro _;simp) (by
       intro d a b;rw [← KW]
       exact kd rfl fun e _=>by simp [add_mul,k0])]
      refine kd rfl fun d a=>?_
      dsimp only
      rw [kE (by simp)]
      rw [Kb (by intro _;simp) (by intro e b c;simp [map_add,mul_add,k0])]
      exact kd rfl fun e b=>by dsimp only;exact kE (by simp)
     rw [hR,← hswap]}
theorem isNoetherian_of_skew_ext {E:Type*} [Ring E] (S:Subring E) (φ : S ≃+* S) (q:E)
 (hcomm:∀ s:S,q*s.1=(φ s).1*q)
 (hL:IsNoetherianRing S) (hR:IsNoetherianRing Sᵐᵒᵖ) :
 let S':=KX ((S:Set E) ∪ {q})
 IsNoetherianRing S' ∧ IsNoetherianRing S'ᵐᵒᵖ:=by
 intro S'
 have hmemS:∀ s:S,s.1 ∈ S':=fun s=>kJ (Or.inl s.2)
 have hmemq:q ∈ S':=kJ (Or.inr rfl)
 let eval:SkewPoly S φ →+* S' :=
  { toFun:=fun f=>⟨f.coeff.sum fun d a=>a.1*q^d,S'.sum_mem fun d _ =>
     S'.mul_mem (hmemS _) (S'.pow_mem hmemq d)⟩
    map_one':=kb (by simp [kE])
    map_zero':=kb (by simp)
    map_add':=fun f g=>kb (by
     change ((f.coeff+g.coeff).sum fun d a=>a.1*q^d)=_
     exact pb (by intro _;simp) (by intro d a b;simp [add_mul]))
    map_mul':=fun f g=>kb (by
     have hqpow:∀ (d:ℕ) (b:S),q^d*b.1=((φ^d) b).1*q^d:=fun d=>by
      induction d with
      | zero=>intro b;simp
      | succ d ih =>
       intro b;rw [pow_succ',mul_assoc,ih,← mul_assoc,hcomm,mul_assoc,← pow_succ']
       rw [pow_succ' φ d];rfl
     change ((f.coeff.sum fun d a=>g.coeff.sum fun e b =>
      ke (d+e) (a*(φ^d) b)).sum fun k c=>c.1*q^k) =
      (f.coeff.sum fun d a=>a.1*q^d)*(g.coeff.sum fun e b=>b.1*q^e)
     have hLHS:((f.coeff.sum fun d a=>g.coeff.sum fun e b =>
      ke (d+e) (a*(φ^d) b)).sum fun k c=>c.1*q^k) =
      f.coeff.sum fun d a=>g.coeff.sum fun e b=>(a.1*((φ^d) b).1)*q^(d+e):=by
      rw [Kb (by intro _;simp) (by intro k a b;simp [add_mul])]
      refine kd rfl fun d _=>?_;dsimp only
      rw [Kb (by intro _;simp) (by intro k a b;simp [add_mul])]
      refine kd rfl fun e _=>?_;dsimp only
      exact kE (by simp)
     rw [hLHS,Xw]
     refine kd rfl fun d _=>?_
     dsimp only
     rw [Xx]
     refine kd rfl fun e _=>?_
     dsimp only
     calc
      ((f.coeff d).1*((φ^d) (g.coeff e)).1)*q^(d+e)
       = (f.coeff d).1*(((φ^d) (g.coeff e)).1*q^d)*q^e:=by rw [pow_add];simp [mul_assoc]
      _ = (f.coeff d).1*(q^d*(g.coeff e).1)*q^e:=by rw [hqpow d (g.coeff e)]
      _ = ((f.coeff d).1*q^d)*((g.coeff e).1*q^e):=by simp [mul_assoc])}
 have hsurj:Kh eval:=by
  intro ⟨x,hx⟩
  have hclosed:x ∈ Kp (fun f:SkewPoly S φ=>(eval f).1):=by
   refine Pu (p:=fun y _=>y ∈ Kp (fun f:SkewPoly S φ=>(eval f).1))
    ?_ ?_ ?_ ?_ ?_ ?_ hx
   · rintro y (hy | rfl)
     · exact ⟨single 0 ⟨y,hy⟩,by simp [eval,kE]⟩
     · exact ⟨single 1 1,by simp [eval,kE]⟩
   · exact ⟨0,by simp [eval]⟩
   · exact ⟨1,by simp [eval,kE]⟩
   · rintro _ _ _ _ ⟨f,rfl⟩ ⟨g,rfl⟩;exact ⟨f+g,congr_arg ky (map_add eval f g)⟩
   · rintro _ _ ⟨f,rfl⟩;exact ⟨-f,congr_arg ky (map_neg eval f)⟩
   · rintro _ _ _ _ ⟨f,rfl⟩ ⟨g,rfl⟩;exact ⟨f*g,congr_arg ky (map_mul eval f g)⟩
  obtain ⟨f,hf⟩:=hclosed
  exact ⟨f,kb hf⟩
 have hL' : IsNoetherianRing S':=by
  haveI:=isNoetherianRing (S:=S) (φ:=φ)
  exact isNoetherianRing_of_surjective _ _ eval hsurj
 have hR' : IsNoetherianRing S'ᵐᵒᵖ:=by
  haveI:=isNoetherianRing (S:=Sᵐᵒᵖ) (φ :=
   { toFun:=fun x=>kc (φ.symm x.unop)
     invFun:=fun x=>kc (φ x.unop)
     left_inv:=fun x=>by simp
     right_inv:=fun x=>by simp
     map_mul':=fun x y=>by simp
     map_add':=fun x y=>by simp})
  haveI:IsNoetherianRing (SkewPoly S φ)ᵐᵒᵖ :=
   isNoetherianRing_of_ringEquiv _ (opRingEquiv S φ).symm
  exact isNoetherianRing_of_surjective _ _ eval.op (MulOpposite.op_surjective.comp (hsurj.comp MulOpposite.unop_surjective))
 exact ⟨hL',hR'⟩
end SkewPoly
open SkewPoly renaming isNoetherian_of_skew_ext→Bn
lemma J2:IsNoetherianRing B:=by
 rw [isNoetherianRing_iff]
 refine ⟨fun J=>?_⟩
 by_cases hJ:J=⊥
 · rw [hJ];exact Submodule.fg_bot
 · have hex:∃ b:B,b ∈ J ∧ b ≠ 0:=by
    by_contra hall;push Not at hall
    exact hJ (by ext x;simp only [pc];exact ⟨hall x,fun h=>h ▸ J.zero_mem⟩)
   let S:Set ℕ:={m:ℕ | ∃ b:B,b ∈ J ∧ b ≠ 0 ∧ ka m b.1 ≠ 0}
   have hSne:S.Nonempty:=by
    obtain ⟨b,hbJ,hbnz⟩:=hex
    have:∃ m:ℕ,ka m b.1 ≠ 0:=by
     by_contra h0;push Not at h0;exact hbnz (kb (Kc h0))
    obtain ⟨m,hm⟩:=this
    exact ⟨m,b,hbJ,hbnz,hm⟩
   let m₀:=sInf S
   have hm₀_mem:m₀ ∈ S:=pE hSne
   obtain ⟨b₀,hb₀J,hb₀nz,hb₀c⟩:=hm₀_mem
   obtain ⟨k₀,u₀,hfac₀⟩:=v0 hb₀nz
   have hk₀_le:k₀ ≤ m₀:=by
    by_contra hlt;push Not at hlt
    have h0:ka m₀ b₀.1=0:=by
     rw [hfac₀];change ka m₀ (kj^k₀*(u₀ : B).1)=0
     rw [KH];exact if_neg (by omega)
    exact hb₀c h0
   have htm₀_mem:tB^m₀ ∈ J:=by
    have hk₀_eq:k₀=m₀:=by
     apply le_antisymm hk₀_le
     have hck:ka k₀ b₀.1 ≠ 0:=by
      rw [hfac₀];change ka k₀ (kj^k₀*(u₀ : B).1) ≠ 0
      rw [KH,if_pos le_rfl,pa]
      intro h0
      have h1:ka 0 ((u₀.val.1)*(u₀.inv.1))=1:=by
       rw [show u₀.val.1*u₀.inv.1=1 from congr_arg ky u₀.val_inv];simp
      rw [k6,show kh (0:ℕ)={(0,0)} by decide,
       pd,h0,zero_mul] at h1
      exact zero_ne_one h1
     exact pq ⟨b₀,hb₀J,hb₀nz,hck⟩
    have h1:(u₀⁻¹ : Bˣ).val*b₀=tB^m₀:=by
     rw [hfac₀,hk₀_eq]
     calc
      (u₀⁻¹ : Bˣ).val*(tB^m₀*u₀.val)=tB^m₀*((u₀⁻¹ : Bˣ).val*u₀.val):=by ring
      _ = tB^m₀*1:=by rw [show (u₀⁻¹ : Bˣ).val*u₀.val=1 from u₀.inv_mul]
      _ = tB^m₀:=mul_one _
    rw [← h1];exact J.smul_mem _ hb₀J
   refine ⟨{tB^m₀},le_antisymm ?_ ?_⟩
   · rw [Xy,Submodule.span_singleton_le_iff_mem];exact htm₀_mem
   · intro x hx
     rw [Xy,x0]
     by_cases hxz:x=0
     · exact ⟨0,by simp [hxz]⟩
     · have hvan:∀ m < m₀,ka m x.1=0:=fun m hm=>by
        by_contra hc
        exact not_le_of_gt hm (pq ⟨x,hx,hxz,hc⟩)
       obtain ⟨q,hq,heq⟩:=qZ x.2 m₀ hvan
       exact ⟨⟨q,hq⟩,kb (by change q*kj^m₀=x.1;rw [mul_comm,heq])⟩
namespace SkewL
def twistAut (c:ℂ):SkewL ≃+* SkewL where
 toFun f:=⟨f.coeff.mapRange (jd c) (map_zero _)⟩
 invFun f:=⟨f.coeff.mapRange (jd (-c)) (map_zero _)⟩
 left_inv f:=by apply SkewL.ext;intro ν;simp [sigmaAutB_mul_apply,sigmaAutB_zero_apply]
 right_inv f:=by apply SkewL.ext;intro ν;simp [sigmaAutB_mul_apply,sigmaAutB_zero_apply]
 map_add' f g:=by apply SkewL.ext;intro ν;simp [map_add]
 map_mul' f g:=by
  apply SkewL.ext;intro ρ
  simp only [mul_def]
  have hmap:∀ (s:Finset (Fin 3 → ℤ)) (F:(Fin 3 → ℤ) → (Fin 3 → ℤ) →₀ B),
   (∑ x ∈ s,F x).mapRange (jd c) (map_zero _) =
    ∑ x ∈ s,(F x).mapRange (jd c) (map_zero _):=fun s F =>
   Finsupp.mapRange_finsetSum (jd c).toAddMonoidHom s F
  have hL:(f.coeff.sum fun ν b=>g.coeff.sum fun μ b' =>
   ke (ν+μ) (jd (cOf μ) b*b')).mapRange (jd c) (map_zero _) =
   f.coeff.sum fun ν b=>g.coeff.sum fun μ b' =>
    ke (ν+μ) (jd (cOf μ) (jd c b)*jd c b'):=by
   change (∑ ν ∈ f.coeff.support,∑ μ ∈ g.coeff.support,
    ke (ν+μ) (jd (cOf μ) (f.coeff ν)*g.coeff μ)).mapRange (jd c) (map_zero _)=_
   rw [hmap]
   refine kd rfl fun ν _=>?_
   rw [hmap]
   refine kd rfl fun μ _=>?_
   rw [Xz];congr 1
   rw [map_mul,sigmaAutB_mul_apply,sigmaAutB_mul_apply,add_comm c (cOf μ)]
  have hR:(f.coeff.mapRange (jd c) (map_zero _)).sum
   (fun ν b=>(g.coeff.mapRange (jd c) (map_zero _)).sum fun μ b' =>
    ke (ν+μ) (jd (cOf μ) b*b')) =
   f.coeff.sum fun ν b=>g.coeff.sum fun μ b' =>
    ke (ν+μ) (jd (cOf μ) (jd c b)*jd c b'):=by
   rw [xn (by intro _;simp)]
   refine kd rfl fun ν _=>?_
   dsimp only;exact xn (by intro _;simp)
  change ((f.coeff.sum fun ν b=>g.coeff.sum fun μ b' =>
   ke (ν+μ) (jd (cOf μ) b*b')).mapRange (jd c) (map_zero _)) ρ =
   ((f.coeff.mapRange (jd c) (map_zero _)).sum
    (fun ν b=>(g.coeff.mapRange (jd c) (map_zero _)).sum fun μ b' =>
     ke (ν+μ) (jd (cOf μ) b*b'))) ρ
  rw [hL,hR]
lemma twistAut_memA (c:ℂ) {f:SkewL} (hf:f ∈ subalgA):twistAut c f ∈ subalgA:=by
 intro ν hν
 have hmem : ν ∈ f.coeff.support:=by
  rw [ks] at hν ⊢
  intro h0;exact hν (by simp [twistAut,h0])
 exact ⟨(hf ν hmem).1,by
  simpa [twistAut] using sigmaAutB_tB_pow_dvd c (natSum ν) (f.coeff ν) (hf ν hmem).2⟩
private def adTInvScale (sgn:ℤ) (f:SkewL):SkewL :=
 ⟨f.coeff.sum fun ν b=>ke ν (if sgn=1 then (1 - algebraMap ℂ B (cOf ν)*tB)*b
  else (jc (cOf ν)).unit⁻¹.val*b)⟩
private lemma adTInvScale_coeff (sgn:ℤ) (f:SkewL) (ν : Fin 3 → ℤ) :
 (adTInvScale sgn f).coeff ν =
  (if sgn=1 then (1 - algebraMap ℂ B (cOf ν)*tB)
   else (jc (cOf ν)).unit⁻¹.val)*f.coeff ν:=by
 dsimp only [adTInvScale,Ki]
 rw [Finsupp.finsetSum_apply]
 by_cases hν : ν ∈ f.coeff.support
 · rw [kx ν]
   · simp
   · intro μ _ hne;exact kl hne.symm
   · intro h;exact absurd hν h
 · rw [kI.mp hν,mul_zero]
   exact kw fun μ hμ=>kl fun h=>hν (h ▸ hμ)
private lemma mul_tL_adTInvScale (x:SkewL):ofB tB*adTInvScale 1 x=x*ofB tB:=by
 apply SkewL.ext;intro ρ;simp only [adTInvScale,↓reduceIte,mul_def,ofB,coeff_single]
 rw [kE (by simp)]
 rw [Kb (by intro _;simp) (by intro ν a b;simp [mul_add,k0])]
 refine congr_arg (fun F:(Fin 3 → ℤ) →₀ B=>F ρ) (kd rfl fun ν _=>?_)
 dsimp only
 rw [kE (by simp),kE (by simp)]
 simp only [zero_add,add_zero,j9,sigmaAutB_zero_apply]
 congr 1
 rw [sigmaAutB_tB_eq (cOf ν)]
 have hinv:(jc (cOf ν)).unit⁻¹.val*(1 - algebraMap ℂ B (cOf ν)*tB)=1:=by
  have:=(jc (cOf ν)).unit.inv_val
  rwa [(jc (cOf ν)).unit_spec] at this
 calc
  (tB*(jc (cOf ν)).unit⁻¹.val)*((1 - algebraMap ℂ B (cOf ν)*tB)*x.coeff ν)
   = tB*((jc (cOf ν)).unit⁻¹.val*(1 - algebraMap ℂ B (cOf ν)*tB))*x.coeff ν:=by ring
  _ = tB*x.coeff ν:=by rw [hinv,mul_one]
  _ = x.coeff ν*tB:=mul_comm tB _
def adTInv:SkewL ≃+* SkewL where
 toFun:=adTInvScale 1
 invFun:=adTInvScale (-1)
 left_inv f:=by
  apply SkewL.ext;intro ρ
  rw [adTInvScale_coeff,adTInvScale_coeff]
  simp only [↓reduceIte,show (-1:ℤ) ≠ 1 by decide,← mul_assoc]
  have hinv:(jc (cOf ρ)).unit⁻¹.val*(1 - algebraMap ℂ B (cOf ρ)*tB)=1:=by
   have:=(jc (cOf ρ)).unit.inv_val
   rwa [(jc (cOf ρ)).unit_spec] at this
  rw [hinv,one_mul]
 right_inv f:=by
  apply SkewL.ext;intro ρ
  rw [adTInvScale_coeff,adTInvScale_coeff]
  simp only [↓reduceIte,show (-1:ℤ) ≠ 1 by decide,← mul_assoc]
  have hinv:(1 - algebraMap ℂ B (cOf ρ)*tB)*(jc (cOf ρ)).unit⁻¹.val=1:=by
   have:=(jc (cOf ρ)).unit.val_inv
   rwa [(jc (cOf ρ)).unit_spec] at this
  rw [hinv,one_mul]
 map_add' f g:=by
  apply SkewL.ext;intro ρ
  simp only [coeff_add,k1,adTInvScale_coeff,mul_add]
 map_mul' f g:=by
  have ht_nz:ofB tB ≠ 0:=fun h=>by
   have:=congr_arg (fun z:SkewL=>ka 1 (z.coeff 0).1) h
   simp [ofB,tB] at this
  haveI:=SkewL.isDomain_SkewL
  apply mul_left_cancel₀ ht_nz
  calc
   ofB tB*adTInvScale 1 (f*g)=(f*g)*ofB tB:=mul_tL_adTInvScale (f*g)
   _ = f*(g*ofB tB):=mul_assoc _ _ _
   _ = f*(ofB tB*adTInvScale 1 g):=by rw [← mul_tL_adTInvScale g]
   _ = (f*ofB tB)*adTInvScale 1 g:=(mul_assoc _ _ _).symm
   _ = (ofB tB*adTInvScale 1 f)*adTInvScale 1 g:=by rw [← mul_tL_adTInvScale f]
   _ = ofB tB*(adTInvScale 1 f*adTInvScale 1 g):=mul_assoc _ _ _
lemma adTInv_coeff (f:SkewL) (ν : Fin 3 → ℤ) :
 (adTInv f).coeff ν=(1 - algebraMap ℂ B (cOf ν)*tB)*f.coeff ν:=by
 simpa [adTInv] using adTInvScale_coeff 1 f ν
lemma adTInv_symm_coeff (f:SkewL) (ν : Fin 3 → ℤ) :
 (adTInv.symm f).coeff ν=(jc (cOf ν)).unit⁻¹.val*f.coeff ν:=by
 simpa [adTInv,show (-1:ℤ) ≠ 1 by decide] using adTInvScale_coeff (-1) f ν
lemma mul_tL_eq (f:SkewL):f*ofB tB=ofB tB*adTInv f :=
 (mul_tL_adTInvScale f).symm
lemma adTInv_memA {f:SkewL} (hf:f ∈ subalgA):adTInv f ∈ subalgA:=by
 intro ν hν
 have hmem : ν ∈ f.coeff.support:=by
  rw [ks] at hν ⊢
  intro h0;exact hν (by rw [adTInv_coeff,h0,mul_zero])
 refine ⟨(hf ν hmem).1,?_⟩
 rw [adTInv_coeff];exact dvd_mul_of_dvd_right (hf ν hmem).2 _
lemma mul_uVar_eq (f:SkewL) (j:Fin 3):f*uVar j=uVar j*twistAut (jy j) f:=by
 apply SkewL.ext;intro ρ;simp only [mul_def,uVar,coeff_single,twistAut,RingEquiv.coe_mk,XA]
 rw [kE (by simp)]
 have hL:(f.coeff.sum fun ν b=>(ke (kp j 1) (1:B)).sum fun μ b' =>
  ke (ν+μ) (jd (cOf μ) b*b')) =
  f.coeff.sum fun ν b=>ke (ν+kp j 1) (jd (jy j) b) :=
  kd rfl fun ν _=>by
   dsimp only
   rw [kE (by simp)]
   simp [wd]
 rw [hL,xn (by intro _;simp)]
 refine congr_arg (fun F:(Fin 3 → ℤ) →₀ B=>F ρ) (kd rfl fun ν b=>?_)
 dsimp only
 rw [add_comm ν (kp j 1),map_one,one_mul]
def adYInv (j:Fin 3):SkewL ≃+* SkewL :=
 (twistAut (jy j)).trans adTInv
lemma mul_yVar_eq (f:SkewL) (j:Fin 3):f*yVar j=yVar j*adYInv j f:=by
 have hy:yVar j=uVar j*ofB tB:=by
  simp only [yVar,uVar,ofB,single_mul_single,add_zero,j9,map_one,one_mul]
 rw [hy]
 calc
  f*(uVar j*ofB tB)=(f*uVar j)*ofB tB:=(mul_assoc _ _ _).symm
  _ = (uVar j*twistAut (jy j) f)*ofB tB:=by rw [mul_uVar_eq]
  _ = uVar j*(twistAut (jy j) f*ofB tB):=mul_assoc _ _ _
  _ = uVar j*(ofB tB*adTInv (twistAut (jy j) f)):=by rw [mul_tL_eq]
  _ = (uVar j*ofB tB)*adYInv j f:=(mul_assoc _ _ _).symm
lemma adYInv_memA (j:Fin 3) {f:SkewL} (hf:f ∈ subalgA):adYInv j f ∈ subalgA :=
 adTInv_memA (twistAut_memA (jy j) hf)
lemma adTInv_symm_memA {f:SkewL} (hf:f ∈ subalgA):adTInv.symm f ∈ subalgA:=by
 intro ν hν
 have hmem : ν ∈ f.coeff.support:=by
  rw [ks] at hν ⊢
  intro h0;exact hν (by rw [adTInv_symm_coeff,h0,mul_zero])
 exact ⟨(hf ν hmem).1,by rw [adTInv_symm_coeff];exact dvd_mul_of_dvd_right (hf ν hmem).2 _⟩
lemma adYInv_symm_memA (j:Fin 3) {f:SkewL} (hf:f ∈ subalgA):(adYInv j).symm f ∈ subalgA :=
 twistAut_memA (-jy j) (adTInv_symm_memA hf)
end SkewL
open SkewL renaming single→bG,natSum→bH,ofB→bI,tA→bJ,yA→bK,ofB_memA→bL,coeff_single→bM,ext→bN,single_mul_single→bO,yVar→bQ,adTInv→bR,sigmaAutB_zero_apply→bS,coeff_add→bT,adYInv→bU,uVar→bV,twistAut→bW,adTInv_coeff→bX,tB_pow_dvd_iff_coeff→bY,sigmaAutB_mul_apply→bZ,sigmaAutB_tB_eq→b0,subalgA→b3,single_add→b4,adYInv_memA→b5,adYInv_symm_memA→b6,sigmaAutB_tB_pow_dvd→b7,natSum_zero→b8,mul_def→b9,natSum_add→Ba,adTInv_symm_coeff→Bb,mul_yVar_eq→Bc,isDomain_SkewL→Bd,tB_pow_mul_dvd→Be,adTInv_memA→Bf,adTInv_symm_memA→Bg,B_isDomain→Bh
abbrev ARing:Type:=SkewL.ARing
def vV (φ : SkewL ≃+* SkewL)
 (h1:∀ {f},f ∈ b3 → φ f ∈ b3)
 (h2:∀ {f},f ∈ b3 → φ.symm f ∈ b3):ARing ≃+* ARing where
 toFun a:=⟨φ a.1,h1 a.2⟩
 invFun a:=⟨φ.symm a.1,h2 a.2⟩
 left_inv a:=kb (φ.symm_apply_apply a.1)
 right_inv a:=kb (φ.apply_symm_apply a.1)
 map_mul' a b:=kb (map_mul φ a.1 b.1)
 map_add' a b:=kb (map_add φ a.1 b.1)
def qd (k:ℕ):Subring SkewL where
 carrier:={f | SkewL.memA f ∧ ∀ ν ∈ f.coeff.support,∀ j:Fin 3,k ≤ j.1 → ν j=0}
 zero_mem':=⟨SkewL.subalgA.zero_mem,fun _ h=>by simp at h⟩
 one_mem':=⟨SkewL.subalgA.one_mem,fun ν hν _ _=>by
  have h0 : ν=0:=by
   by_contra hne;exact (ks.mp hν) (kl hne)
  simp [h0]⟩
 add_mem':=fun {f g} hf hg=>⟨SkewL.subalgA.add_mem hf.1 hg.1,fun ν hν j hj=>by
  by_cases h1 : ν ∈ f.coeff.support
  · exact hf.2 ν h1 j hj
  · have hf0:f.coeff ν=0:=kI.mp h1
    have h2 : ν ∈ g.coeff.support:=by
     rw [ks,bT,k1,hf0,zero_add] at hν
     exact ks.mpr hν
    exact hg.2 ν h2 j hj⟩
 neg_mem':=fun {f} hf=>⟨SkewL.subalgA.neg_mem hf.1,fun ν hν j hj=>by
  have h1 : ν ∈ f.coeff.support:=by
   rw [ks] at hν ⊢;simpa using hν
  exact hf.2 ν h1 j hj⟩
 mul_mem':=fun {f g} hf hg=>⟨SkewL.subalgA.mul_mem hf.1 hg.1,fun ρ hρ j hj=>by
  have hsum:(f*g).coeff ρ =
   ∑ ν ∈ f.coeff.support,∑ μ ∈ g.coeff.support,
    (ke (ν+μ) (jd (cOf μ) (f.coeff ν)*g.coeff μ)) ρ:=by
   simp [b9,Ki]
  rw [ks,hsum] at hρ
  obtain ⟨ν,hν,hνne⟩:=pZ hρ
  obtain ⟨μ,hμ,hμne⟩:=pZ hνne
  have hρ_eq : ρ=ν+μ:=by
   by_contra hne;exact hμne (kl hne)
  rw [hρ_eq,KC,hf.2 ν hν j hj,hg.2 μ hμ j hj,add_zero]⟩
lemma w3 :
 IsNoetherianRing (qd 0) ∧ IsNoetherianRing (qd 0)ᵐᵒᵖ:=by
 let e:B ≃+* qd 0 :=
  { toFun:=fun b=>⟨bI b,bL b,fun ν hν _ _=>by
     have h0 : ν=0:=by
      by_contra hne;exact (ks.mp hν) (kl hne)
     simp [h0]⟩
    invFun:=fun f=>f.1.coeff 0
    left_inv:=fun b=>by simp [bI]
    right_inv:=fun f=>kb <| by
     apply bN;intro ν
     by_cases h0 : ν=0
     · subst h0;simp [bI]
     · rw [show (bI (f.1.coeff 0)).coeff ν=0 from kl h0]
       symm;by_contra hne
       have hmem : ν ∈ f.1.coeff.support:=ks.mpr hne
       exact h0 (funext fun j=>f.2.2 ν hmem j (KD _))
    map_mul':=fun a b=>kb (by simp [bI,bO,j9,bS])
    map_add':=fun a b=>kb (b4 0 a b)}
 haveI:=J2
 have hL:IsNoetherianRing (qd 0):=isNoetherianRing_of_ringEquiv B e
 have hR:IsNoetherianRing (qd 0)ᵐᵒᵖ:=by
  let eOp:B ≃+* (qd 0)ᵐᵒᵖ :=
   { toFun:=fun b=>kc (e b)
     invFun:=fun f=>e.symm f.unop
     left_inv:=fun b=>by simp
     right_inv:=fun f=>by simp
     map_mul':=fun a b=>by
      apply kG
      change e (a*b)=e b*e a
      rw [mul_comm a b,map_mul]
     map_add':=fun a b=>by apply kG;simp [map_add]}
  exact isNoetherianRing_of_ringEquiv B eOp
 exact ⟨hL,hR⟩
lemma zn (k:Fin 3) :
 qd (k.1+1)=KX ((qd k.1:Set SkewL) ∪ {bQ k}):=by
 apply le_antisymm
 · intro f hf
   have hsum:f=∑ ν ∈ f.coeff.support,bG ν (f.coeff ν):=by
    apply bN;intro ρ
    have hs:(∑ ν ∈ f.coeff.support,bG ν (f.coeff ν)).coeff ρ =
     ∑ ν ∈ f.coeff.support,(ke ν (f.coeff ν)) ρ:=by
     induction f.coeff.support using kz with
     | empty=>simp
     | insert a s ha ih=>rw [km ha,bT,k1,ih,km ha];rfl
    rw [hs]
    by_cases hρ : ρ ∈ f.coeff.support
    · rw [kx ρ]
      · simp
      · intro ν _ hne;exact kl hne.symm
      · intro h;exact absurd hρ h
    · rw [kI.mp hρ]
      exact (kw fun ν hν=>kl (fun h : ρ=ν=>hρ (h ▸ hν))).symm
   rw [hsum]
   refine Subring.sum_mem _ fun ν hν=>?_
   obtain ⟨hnn,q,hq⟩:=hf.1 ν hν
   have hzero:=hf.2 ν hν
   have hpeel:∀ (d:ℕ) (μ : Fin 3 → ℤ) (b:B),
    (∀ j,0 ≤ μ j) → (∀ j:Fin 3,k.1 ≤ j.1 → μ j=0) →
    tB^(bH μ+d) ∣ b →
    bG (μ+kp k (d:ℤ)) b ∈
     KX ((qd k.1:Set SkewL) ∪ {bQ k}):=by
    intro d
    induction d with
    | zero =>
     intro μ b hμ hμ0 hdb
     simp only [Nat.cast_zero,Pi.single_zero,add_zero,XB] at hdb ⊢
     refine kJ (Or.inl ⟨?_,?_⟩)
     · intro ρ hρ
       have hρeq : ρ=μ:=by
        by_contra hne;exact (ks.mp hρ) (kl hne)
       subst hρeq;exact ⟨hμ,by simpa using hdb⟩
     · intro ρ hρ j hj
       have hρeq : ρ=μ:=by
        by_contra hne;exact (ks.mp hρ) (kl hne)
       subst hρeq;exact hμ0 j hj
    | succ d ih =>
     intro μ b hμ hμ0 hdb
     obtain ⟨q',hq'⟩:=hdb
     let ρ : Fin 3 → ℤ:=μ+kp k (d:ℤ)
     have hfac:bG (μ+kp k ((d+1:ℕ):ℤ)) b =
      bQ k*bG ρ
       ((1 - algebraMap ℂ B (cOf ρ)*tB)*(tB^(bH μ+d)*q')):=by
      simp only [bQ,bO]
      congr 1
      · ext j
        by_cases hjk:j=k
        · subst hjk;simp [ρ];omega
        · simp [ρ,Pr hjk]
      · rw [hq',show bH μ+(d+1)=(bH μ+d)+1 by omega,pow_succ']
        have hsm:=qI (cOf ρ)
        change tB*tB^(bH μ+d)*q' =
         jd (cOf ρ) tB*((1 - algebraMap ℂ B (cOf ρ)*tB)*(tB^(bH μ+d)*q'))
        calc
         tB*tB^(bH μ+d)*q'
          = tB*(tB^(bH μ+d)*q'):=mul_assoc _ _ _
         _ = (jd (cOf ρ) tB*(1 - algebraMap ℂ B (cOf ρ)*tB))*(tB^(bH μ+d)*q') :=
          congr_arg (·*(tB^(bH μ+d)*q')) hsm.symm
         _ = jd (cOf ρ) tB*((1 - algebraMap ℂ B (cOf ρ)*tB)*(tB^(bH μ+d)*q')) :=
          mul_assoc _ _ _
     rw [hfac]
     exact pt _ (kJ (Or.inr rfl))
      (ih μ _ hμ hμ0 ⟨(1 - algebraMap ℂ B (cOf ρ)*tB)*q',by ring⟩)
   let μ : Fin 3 → ℤ:=fun j=>if j=k then 0 else ν j
   have hν_eq : ν=μ+kp k (((ν k).toNat:ℕ):ℤ):=by
    ext j;by_cases hjk:j=k
    · subst hjk;simp [μ];have:=hnn j;omega
    · simp [μ,hjk]
   have hns:bH μ+(ν k).toNat=bH ν:=by
    fin_cases k <;> simp [bH,μ] <;> omega
   have hgoal:bG ν (f.coeff ν) =
    bG (μ+kp k (((ν k).toNat:ℕ):ℤ)) (f.coeff ν) :=
    congr_arg (fun ρ=>bG ρ (f.coeff ν)) hν_eq
   rw [hgoal]
   exact hpeel (ν k).toNat μ (f.coeff ν)
    (fun j=>by by_cases hjk:j=k <;> simp [μ,hjk,hnn j])
    (fun j hj=>by
     by_cases hjk:j=k
     · simp [μ,hjk]
     · simp [μ,hjk];exact hzero j (by omega))
    (by rw [hns];exact ⟨q,hq⟩)
 · rw [KY]
   rintro x (hx | rfl)
   · exact ⟨hx.1,fun ν hν j hj=>hx.2 ν hν j (by omega)⟩
   · refine ⟨SkewL.yVar_memA k,fun ν hν j hj=>?_⟩
     have h0 : ν=kp k 1:=by
      by_contra hne;exact (ks.mp hν) (kl hne)
     subst h0;exact Pr (by intro h;subst h;omega) _
lemma wD :
 IsNoetherianRing (qd 3) ∧ IsNoetherianRing (qd 3)ᵐᵒᵖ:=by
 have hstep:∀ (k:Fin 3),
  (IsNoetherianRing (qd k.1) ∧ IsNoetherianRing (qd k.1)ᵐᵒᵖ) →
  (IsNoetherianRing (qd (k.1+1)) ∧ IsNoetherianRing (qd (k.1+1))ᵐᵒᵖ):=by
  rintro k ⟨hL,hR⟩
  let φ : qd k.1 ≃+* qd k.1 :=
   { toFun:=fun a=>⟨bU k a.1,b5 k a.2.1,fun ν hν j hj=>by
      have hmem : ν ∈ a.1.coeff.support:=by
       rw [ks] at hν ⊢
       intro h0;apply hν
       change (bR (bW (jy k) a.1)).coeff ν=0
       rw [bX]
       have htw0:(bW (jy k) a.1).coeff ν=0:=by
        change jd (jy k) (a.1.coeff ν)=0;rw [h0,map_zero]
       rw [htw0,mul_zero]
      exact a.2.2 ν hmem j hj⟩
     invFun:=fun a=>⟨(bU k).symm a.1,b6 k a.2.1,fun ν hν j hj=>by
      have hmem : ν ∈ a.1.coeff.support:=by
       rw [ks] at hν ⊢
       intro h0;apply hν
       change (bW (-jy k) (bR.symm a.1)).coeff ν=0
       change jd (-jy k) ((bR.symm a.1).coeff ν)=0
       rw [Bb,h0,mul_zero,map_zero]
      exact a.2.2 ν hmem j hj⟩
     left_inv:=fun a=>kb ((bU k).symm_apply_apply a.1)
     right_inv:=fun a=>kb ((bU k).apply_symm_apply a.1)
     map_mul':=fun a b=>kb (map_mul (bU k) a.1 b.1)
     map_add':=fun a b=>kb (map_add (bU k) a.1 b.1)}
  have hcomm:∀ s:qd k.1,bQ k*s.1=(φ.symm s).1*bQ k:=fun s=>by
   have h:=Bc ((bU k).symm s.1) k
   rw [(bU k).apply_symm_apply] at h
   exact h.symm
  have hres:=Bn (qd k.1) φ.symm (bQ k) hcomm hL hR
  rw [← zn k] at hres
  exact hres
 have h0:=w3
 have h1:=hstep 0 h0
 have h2:=hstep 1 h1
 exact hstep 2 h2
lemma v3:IsNoetherianRing ARing ∧ IsNoetherianRing ARingᵐᵒᵖ:=by
 let e:qd 3 ≃+* ARing :=
  { toFun:=fun a=>⟨a.1,a.2.1⟩
    invFun:=fun a=>⟨a.1,a.2,fun _ _ j hj=>by omega⟩
    left_inv:=fun _=>rfl
    right_inv:=fun _=>rfl
    map_mul':=fun _ _=>rfl
    map_add':=fun _ _=>rfl}
 obtain ⟨hL,hR⟩:=wD
 exact ⟨isNoetherianRing_of_ringEquiv _ e,isNoetherianRing_of_ringEquiv _ e.op⟩
lemma JB:IsDomain ARing:=by
 haveI:=Bd
 haveI:Nontrivial ARing:=⟨⟨0,1,fun h=>by
  have:=congr_arg ky h;exact zero_ne_one this⟩⟩
 haveI:NoZeroDivisors ARing:=⟨fun {a b} hab=>by
  have h:=mul_eq_zero.mp (congr_arg ky hab:a.1*b.1=0)
  exact h.imp kb kb⟩
 exact NoZeroDivisors.to_isDomain ARing
def vF (p:ℕ) (a:ARing):Prop :=
 ∀ ν ∈ a.1.coeff.support,tB^max p (bH ν) ∣ a.1.coeff ν
lemma qj (a:ARing):vF 0 a:=fun ν hν=>by
 simpa using (a.2 ν hν).2
lemma vt {p q:ℕ} (hpq:p ≤ q) {a:ARing} (ha:vF q a):vF p a :=
 fun ν hν=>(pow_dvd_pow tB (max_le_max hpq le_rfl)).trans (ha ν hν)
lemma V4 {p:ℕ} {a b:ARing} (ha:vF p a) (hb:vF p b) :
 vF p (a+b):=fun ν hν=>by
 by_cases h1 : ν ∈ a.1.coeff.support
 · by_cases h2 : ν ∈ b.1.coeff.support
   · exact dvd_add (ha ν h1) (hb ν h2)
   · have hb0:b.1.coeff ν=0:=kI.mp h2
     simpa [bT,hb0] using ha ν h1
 · have ha0:a.1.coeff ν=0:=kI.mp h1
   have h2 : ν ∈ b.1.coeff.support:=by
    rw [ks] at hν ⊢
    simpa [bT,ha0] using hν
   simpa [bT,ha0] using hb ν h2
lemma qy {p q:ℕ} {a b:ARing} (ha:vF p a) (hb:vF q b) :
 vF (p+q) (a*b):=fun ρ hρ=>by
 have hsum:(a.1*b.1).coeff ρ =
  ∑ ν ∈ a.1.coeff.support,∑ μ ∈ b.1.coeff.support,
   (ke (ν+μ) (jd (cOf μ) (a.1.coeff ν)*b.1.coeff μ)) ρ:=by
  simp [b9,Ki]
 change tB^max (p+q) (bH ρ) ∣ (a.1*b.1).coeff ρ
 rw [hsum]
 refine Ps fun ν hν=>Ps fun μ hμ=>?_
 by_cases heq : ν+μ=ρ
 · rw [← heq,kT]
   have hd:=Be (b7 (cOf μ) _ _ (ha ν hν)) (hb μ hμ)
   have hns:=Ba (a.2 ν hν).1 (b.2 μ hμ).1
   exact (pow_dvd_pow tB (by omega:max (p+q) (bH (ν+μ)) ≤ max p (bH ν)+max q (bH μ))).trans hd
 · rw [kl (Ne.symm heq)];exact dvd_zero _
def je (p:ℕ):Ideal ARing where
 carrier:={a | vF p a}
 add_mem' ha hb:=V4 ha hb
 zero_mem':=fun _ h=>by simp at h
 smul_mem' a _ hx:=by simpa using qy (qj a) hx
lemma qo {p:ℕ} {a:ARing} (ha:a ∈ je p) (b:ARing) :
 a*b ∈ je p:=by
 change vF p (a*b)
 simpa using qy ha (qj b)
def Jb:ARing →+* ℂ where
 toFun a:=ka 0 (a.1.coeff 0).1
 map_one':=by simp
 map_zero':=by simp
 map_add' a b:=by change ka 0 ((a.1.coeff 0).1+(b.1.coeff 0).1)=_;simp
 map_mul' a b:=by
  have hsum:(a.1*b.1).coeff 0 =
   ∑ ν ∈ a.1.coeff.support,∑ μ ∈ b.1.coeff.support,
    (ke (ν+μ) (jd (cOf μ) (a.1.coeff ν)*b.1.coeff μ)) 0:=by
   simp [b9,Ki]
  change ka 0 ((a.1*b.1).coeff 0).1=_
  rw [hsum]
  have h0:(∑ ν ∈ a.1.coeff.support,∑ μ ∈ b.1.coeff.support,
   (ke (ν+μ) (jd (cOf μ) (a.1.coeff ν)*b.1.coeff μ)) 0) =
   a.1.coeff 0*b.1.coeff 0:=by
   by_cases ha0:(0:Fin 3 → ℤ) ∈ a.1.coeff.support
   · rw [kx 0]
     · by_cases hb0:(0:Fin 3 → ℤ) ∈ b.1.coeff.support
       · rw [kx 0]
         · simp [j9,bS]
         · intro μ _ hne;exact kl (by simpa using Ne.symm hne)
         · intro h;exact absurd hb0 h
       · rw [kI.mp hb0,mul_zero]
         exact kw fun μ hμ=>kl fun h=>by
          rw [zero_add] at h;exact hb0 (h ▸ hμ)
     · intro ν hν hne
       refine kw fun μ hμ=>kl fun heq=>?_
       have hnn1:=(a.2 ν hν).1
       have hnn2:=(b.2 μ hμ).1
       apply hne;ext j
       have:=congr_fun heq j;simp only [KC,KU] at this ⊢
       have:=hnn1 j;have:=hnn2 j;omega
     · intro h;exact absurd ha0 h
   · rw [kI.mp ha0,zero_mul]
     refine kw fun ν hν=>kw fun μ hμ=>kl fun heq=>?_
     have hnn1:=(a.2 ν hν).1;have hnn2:=(b.2 μ hμ).1
     have hν0 : ν=0:=by
      ext j;have:=congr_fun heq j;simp only [KC,KU] at this ⊢
      have:=hnn1 j;have:=hnn2 j;omega
     exact ha0 (hν0 ▸ hν)
  rw [h0];change ka 0 ((a.1.coeff 0).1*(b.1.coeff 0).1)=_
  rw [k6];simp
lemma jf (a:ARing):a ∈ je 1 ↔ Jb a=0:=by
 constructor
 · intro ha
   by_cases h0:(0:Fin 3 → ℤ) ∈ a.1.coeff.support
   · have hd:=ha 0 h0
     simp only [b8,max_eq_left (KD 1),pow_one] at hd
     exact (bY 1 _).mp (by simpa using hd) 0 (by omega)
   · simp [Jb,kI.mp h0]
 · intro hε ν hν
   by_cases h0 : ν=0
   · subst h0;simp only [b8,max_eq_left (KD 1),pow_one]
     have h1:tB^1 ∣ a.1.coeff 0:=(bY 1 _).mpr fun m hm=>by
      have hm0:m=0:=by omega
      rw [hm0];exact hε
     simpa using h1
   · have hpos:1 ≤ bH ν:=by
      have hnn:=(a.2 ν hν).1
      by_contra hlt;push Not at hlt
      apply h0;ext j;simp only [KU]
      have h00:=hnn 0;have h11:=hnn 1;have h22:=hnn 2
      fin_cases j <;> simp [bH] at hlt ⊢ <;> omega
     rw [max_eq_right hpos];exact (a.2 ν hν).2
lemma wC :
 (je 1:Set ARing) =
  (kY ({bJ,bK 0,bK 1,bK 2}:Set ARing):Set ARing):=by
 ext a;constructor
 · intro ha
   let term:(Fin 3 → ℤ) → ARing:=fun ν =>
    ⟨bG ν (a.1.coeff ν),fun ρ hρ=>by
     have hρν : ρ=ν:=by
      by_contra hne;exact (ks.mp hρ) (kl hne)
     have hmem : ν ∈ a.1.coeff.support:=by
      rw [ks] at hρ ⊢;rwa [hρν,bM,kT] at hρ
     rw [hρν,bM,kT];exact a.2 ν hmem⟩
   have hsum:a=∑ ν ∈ a.1.coeff.support,term ν:=by
    apply kb;apply bN;intro ρ
    have hs:(∑ ν ∈ a.1.coeff.support,bG ν (a.1.coeff ν)).coeff ρ =
     ∑ ν ∈ a.1.coeff.support,(ke ν (a.1.coeff ν)) ρ:=by
     induction a.1.coeff.support using kz with
     | empty=>simp
     | insert x s hx ih=>rw [km hx,bT,k1,ih,km hx];rfl
    change a.1.coeff ρ=_
    have hcoe:(∑ ν ∈ a.1.coeff.support,term ν).1 =
     ∑ ν ∈ a.1.coeff.support,bG ν (a.1.coeff ν):=by
     induction a.1.coeff.support using kz with
     | empty=>simp
     | insert x s hx ih=>rw [km hx,km hx];exact congr_arg (fun z=>bG x (a.1.coeff x)+z) ih
    rw [hcoe,hs]
    by_cases hρ : ρ ∈ a.1.coeff.support
    · rw [kx ρ]
      · simp
      · intro ν _ hne;exact kl hne.symm
      · intro h;exact absurd hρ h
    · rw [kI.mp hρ]
      exact (kw fun ν hν=>kl (fun h : ρ=ν=>hρ (h ▸ hν))).symm
   rw [hsum]
   refine Ideal.sum_mem _ fun ν hν=>?_
   have hnn:=(a.2 ν hν).1
   obtain ⟨q,hq⟩:=ha ν hν
   by_cases h0 : ν=0
   · subst h0
     simp only [b8,max_eq_left (KD 1),pow_one] at hq
     have hfac:term 0=⟨bI q,bL q⟩*bJ:=by
      apply kb;simp [term,bI,bJ,bO,j9,bS,hq,mul_comm]
     rw [hfac]
     exact pe _ _ (k5 (by simp))
   · obtain ⟨j,hj⟩:∃ j:Fin 3,1 ≤ ν j:=by
      by_contra hall;push Not at hall
      apply h0;ext j;simp only [KU];have:=hnn j;have:=hall j;omega
     let μ : Fin 3 → ℤ:=ν - kp j 1
     have hμnn:∀ i:Fin 3,0 ≤ μ i:=fun i=>by
      by_cases hij:i=j
      · subst hij;simp [μ];omega
      · simp [μ,hij,hnn i]
     have hns:bH μ+1=bH ν:=by
      have h00:=hnn 0;have h11:=hnn 1;have h22:=hnn 2
      fin_cases j <;> simp [bH,μ] at hj ⊢ <;> omega
     have hq' : a.1.coeff ν=tB^(bH μ+1)*q:=by
      have hpos:1 ≤ bH ν:=by omega
      rw [max_eq_right hpos,← hns] at hq;exact hq
     let leftB:B:=jd (-jy j) (tB^bH μ*q)
     let leftA:ARing:=⟨bG μ leftB,fun ρ hρ=>by
      have hρμ : ρ=μ:=by
       by_contra hne;exact (ks.mp hρ) (kl hne)
      rw [hρμ,bM,kT]
      exact ⟨hμnn,b7 (-jy j) (bH μ) _ ⟨q,rfl⟩⟩⟩
     have hfac:term ν=leftA*bK j:=by
      apply kb
      change bG ν (a.1.coeff ν)=bG μ leftB*bG (kp j 1) tB
      rw [bO]
      congr 1
      · ext i;simp [μ]
      · rw [wd,pH,one_mul,bZ,neg_add_cancel]
        have h0:jd 0 (tB^bH μ*q)=tB^bH μ*q:=by
         apply kb;change jl 0 _ = _;exact q3 _
        rw [h0,hq',pow_succ];ring
     rw [hfac]
     exact pe _ _ (k5 (by fin_cases j <;> simp))
 · intro ha
   have hle:kY ({bJ,bK 0,bK 1,bK 2}:Set ARing) ≤ je 1:=by
    rw [XC];intro x hx
    simp only [Kw,Kx] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · change bJ ∈ je 1;rw [jf];simp [Jb,bJ,bI,tB]
    · change bK 0 ∈ je 1;rw [jf];simp [Jb,bK,bQ,kl (by decide:(0:Fin 3 → ℤ) ≠ kp 0 1)]
    · change bK 1 ∈ je 1;rw [jf];simp [Jb,bK,bQ,kl (by decide:(0:Fin 3 → ℤ) ≠ kp 1 1)]
    · change bK 2 ∈ je 1;rw [jf];simp [Jb,bK,bQ,kl (by decide:(0:Fin 3 → ℤ) ≠ kp 2 1)]
   exact hle ha
lemma VE (a:ARing):a*bJ=bJ*vV bR
 (fun hf=>Bf hf) (fun hf=>Bg hf) a :=
 kb (SkewL.mul_tL_eq a.1)
lemma z4 (a:ARing) (j:Fin 3):a*bK j=bK j*vV (bU j)
 (fun hf=>b5 j hf) (fun hf=>b6 j hf) a :=
 kb (Bc a.1 j)
instance instIsTwoSided_nPowIdeal (p:ℕ):(je p).IsTwoSided :=
 ⟨fun {_ _} h=>qo h _⟩
lemma vM {C:Type*} [Ring C] (I:Ideal C) (p:ℕ) :
 I^(p+1)=I^p*I :=
 KZ I
lemma qs {C:Type*} [Ring C] (I:Ideal C) [I.IsTwoSided] (p:ℕ) :
 I^(p+1)=I*I^p:=by
 induction p with
 | zero=>rw [Kf,Kd,Kj,XD]
 | succ p ih =>
  calc
   I^(p+2)=I^(p+1)*I:=KZ I
   _ = (I*I^p)*I:=by rw [ih]
   _ = I*(I^p*I):=mul_assoc _ _ _
   _ = I*I^(p+1):=by rw [← KZ I]
lemma qz (p:ℕ):je p=je 1^p:=by
 apply le_antisymm
 · induction p with
   | zero=>intro a _;rw [Kf,Kj];trivial
   | succ p ih =>
    intro a ha
    rw [qs (je 1) p]
    let term:(Fin 3 → ℤ) → ARing:=fun ν =>
     ⟨bG ν (a.1.coeff ν),fun ρ hρ=>by
      have hρν : ρ=ν:=by
       by_contra hne;exact (ks.mp hρ) (kl hne)
      have hmem : ν ∈ a.1.coeff.support:=by
       rw [ks] at hρ ⊢;rwa [hρν,bM,kT] at hρ
      rw [hρν,bM,kT];exact a.2 ν hmem⟩
    have hsum:a=∑ ν ∈ a.1.coeff.support,term ν:=by
     apply kb;apply bN;intro ρ
     have hs:(∑ ν ∈ a.1.coeff.support,bG ν (a.1.coeff ν)).coeff ρ =
      ∑ ν ∈ a.1.coeff.support,(ke ν (a.1.coeff ν)) ρ:=by
      induction a.1.coeff.support using kz with
      | empty=>simp
      | insert x s hx ihs=>rw [km hx,bT,k1,ihs,km hx];rfl
     have hcoe:(∑ ν ∈ a.1.coeff.support,term ν).1 =
      ∑ ν ∈ a.1.coeff.support,bG ν (a.1.coeff ν):=by
      induction a.1.coeff.support using kz with
      | empty=>simp
      | insert x s hx ihs=>rw [km hx,km hx];exact congr_arg (fun z=>bG x (a.1.coeff x)+z) ihs
     change a.1.coeff ρ=_;rw [hcoe,hs]
     by_cases hρ : ρ ∈ a.1.coeff.support
     · rw [kx ρ]
       · simp
       · intro ν _ hne;exact kl hne.symm
       · intro h;exact absurd hρ h
     · rw [kI.mp hρ]
       exact (kw fun ν hν=>kl (fun h : ρ=ν=>hρ (h ▸ hν))).symm
    rw [hsum]
    refine Ka _ fun ν hν=>?_
    have hnn:=(a.2 ν hν).1
    obtain ⟨q,hq⟩:=ha ν hν
    by_cases h0 : ν=0
    · subst h0
      simp only [b8,max_eq_left (KD (p+1))] at hq
      let rightA:ARing:=⟨bI (tB^p*q),bL _⟩
      have hright:rightA ∈ je p:=fun ρ hρ=>by
       have hρ0 : ρ=0:=by
        by_contra hne;exact (ks.mp hρ) (kl hne)
       rw [hρ0];exact ⟨q,by simp [rightA,bI,b8]⟩
      have hfac:term 0=bJ*rightA:=by
       apply kb;simp [term,bJ,rightA,bI,bO,j9,bS,hq,pow_succ',mul_assoc]
      rw [hfac]
      exact KE (by change bJ ∈ je 1;rw [jf];simp [Jb,bJ,bI,tB]) (ih hright)
    · obtain ⟨j,hj⟩:∃ j:Fin 3,1 ≤ ν j:=by
       by_contra hall;push Not at hall
       apply h0;ext j;simp only [KU];have:=hnn j;have:=hall j;omega
      let μ : Fin 3 → ℤ:=ν - kp j 1
      have hμnn:∀ i:Fin 3,0 ≤ μ i:=fun i=>by
       by_cases hij:i=j
       · subst hij;simp [μ];omega
       · simp [μ,hij,hnn i]
      have hns:bH μ+1=bH ν:=by
       have h00:=hnn 0;have h11:=hnn 1;have h22:=hnn 2
       fin_cases j <;> simp [bH,μ] at hj ⊢ <;> omega
      have hmax:max (p+1) (bH ν)=max p (bH μ)+1:=by omega
      let M:=max p (bH μ)
      let rB:B:=(1 - algebraMap ℂ B (cOf μ)*tB)*(tB^M*q)
      let rightA:ARing:=⟨bG μ rB,fun ρ hρ=>by
       have hρμ : ρ=μ:=by
        by_contra hne;exact (ks.mp hρ) (kl hne)
       rw [hρμ,bM,kT]
       exact ⟨hμnn,(pow_dvd_pow tB (le_max_right p (bH μ))).trans
        ⟨(1 - algebraMap ℂ B (cOf μ)*tB)*q,by simp [rB];ring⟩⟩⟩
      have hright:rightA ∈ je p:=fun ρ hρ=>by
       have hρμ : ρ=μ:=by
        by_contra hne;exact (ks.mp hρ) (kl hne)
       rw [hρμ,bM,kT]
       exact ⟨(1 - algebraMap ℂ B (cOf μ)*tB)*q,by simp [rB,M];ring⟩
      have hfac:term ν=bK j*rightA:=by
       apply kb
       change bG ν (a.1.coeff ν)=bG (kp j 1) tB*bG μ rB
       rw [bO]
       congr 1
       · ext i;simp [μ]
       · rw [hq,hmax,pow_succ']
         calc
          tB*tB^M*q
           = tB*(tB^M*q):=mul_assoc _ _ _
          _ = (jd (cOf μ) tB*(1 - algebraMap ℂ B (cOf μ)*tB))*(tB^M*q) :=
           congr_arg (·*(tB^M*q)) (qI (cOf μ)).symm
          _ = jd (cOf μ) tB*rB:=by dsimp only [rB];ring
      rw [hfac]
      exact KE
       (by
        change bK j ∈ je 1;rw [jf];simp [Jb,bK,bQ,
        kl (by intro h;have:=congr_fun h j;simp at this:(0:Fin 3 → ℤ) ≠ kp j 1)])
       (ih hright)
 · induction p with
   | zero=>intro a _;exact qj a
   | succ p ih =>
    rw [qs (je 1) p]
    exact p3.mpr fun a ha b hb=>by
     change vF (p+1) (a*b)
     simpa [add_comm] using qy ha (ih hb)
lemma vH {C:Type*} [Ring C] (a:Ideal C)
 (R:Subring (Polynomial C))
 (hR_mem:∀ f:Polynomial C,f ∈ R ↔ ∀ p:ℕ,f.coeff p ∈ a^p)
 (hR_noeth:IsNoetherianRing R)
 {r:ℕ} (N:Submodule C (Fin r → C)) :
 ∃ m:ℕ,∀ k:ℕ,∀ v:Fin r → C,v ∈ N → (∀ i:Fin r,v i ∈ a^(m+k)) →
  v ∈ (a^k) • N:=by
 haveI:IsNoetherianRing R:=hR_noeth
 have hpow_anti:∀ {p q:ℕ},p ≤ q → a^q ≤ a^p:=fun hpq=>Pv hpq
 let RN:Submodule R (Fin r → R) :=
  { carrier:={w | ∀ p:ℕ,(fun i:Fin r=>(w i).1.coeff p) ∈ N}
    zero_mem':=fun p=>by
     have h0:(fun i:Fin r=>((0:Fin r → R) i).1.coeff p)=0:=funext fun _=>by simp
     rw [h0];exact N.zero_mem
    add_mem':=fun {u v} hu hv p=>by
     have heq:(fun i:Fin r=>((u+v) i).1.coeff p) =
      (fun i:Fin r=>(u i).1.coeff p)+(fun i:Fin r=>(v i).1.coeff p) :=
      funext fun i=>by change ((u i).1+(v i).1).coeff p=_;exact pI _ _ p
     rw [heq];exact N.add_mem (hu p) (hv p)
    smul_mem':=fun s {u} hu p=>by
     have heq:(fun i:Fin r=>(s.1*(u i).1).coeff p) =
      ∑ q ∈ kh p,s.1.coeff q.1 • (fun i:Fin r=>(u i).1.coeff q.2):=by
      ext i;rw [pJ,KA];rfl
     change (fun i:Fin r=>(s.1*(u i).1).coeff p) ∈ N
     rw [heq]
     exact N.sum_mem fun q _=>N.smul_mem _ (hu q.2)}
 obtain ⟨G,hG⟩:=(inferInstance:IsNoetherian R (Fin r → R)).noetherian RN
 let m:ℕ:=G.sup fun g=>Finset.univ.sup fun i:Fin r=>(g i).1.natDegree+1
 refine ⟨m,fun k v hvN hvp=>?_⟩
 let wv:Fin r → R:=fun i=>⟨xo (m+k) (v i),(hR_mem _).mpr fun p=>by
  rw [pK];split_ifs with hp
  · subst hp;exact hvp i
  · exact Ideal.zero_mem _⟩
 have hwv:wv ∈ RN:=fun p=>by
  change (fun i:Fin r=>(xo (m+k) (v i)).coeff p) ∈ N
  simp only [pK]
  split_ifs with hp
  · exact hvN
  · exact N.zero_mem
 rw [← hG,pr] at hwv
 obtain ⟨l,hl⟩:=hwv
 have hv_eq:v=∑ g ∈ l.support,∑ d ∈ kk m,
  ((l g).1.coeff (m+k - d)) • (fun i:Fin r=>(g.1 i).1.coeff d):=by
  ext i
  have hi:=congr_arg (fun u:Fin r → R=>(u i).1.coeff (m+k)) hl
  simp only [ps,Ki,KA,Kn,
   smul_eq_mul,wv,pK,↓reduceIte] at hi
  rw [← hi,KA]
  have hcoe_sum:(∑ g ∈ l.support,(l g*g.1 i)).1.coeff (m+k) =
   ∑ g ∈ l.support,((l g).1*(g.1 i).1).coeff (m+k):=by
   have:∀ (s:Finset G) (F:G → R),(∑ g ∈ s,F g).1.coeff (m+k) =
    ∑ g ∈ s,(F g).1.coeff (m+k):=fun s F=>by
    induction s using kz with
    | empty=>simp
    | insert a s ha ih =>
     rw [km ha,km ha]
     change ((F a).1+(∑ g ∈ s,F g).1).coeff (m+k)=_
     rw [pI,ih]
   exact this l.support fun g=>l g*g.1 i
  rw [hcoe_sum]
  refine kd rfl fun g _=>?_
  have hdeg_lt:∀ d ≥ m,(g.1 i).1.coeff d=0:=fun d hd=>by
   apply Polynomial.coeff_eq_zero_of_natDegree_lt
   have h1:(g.1 i).1.natDegree+1 ≤ Finset.univ.sup fun j:Fin r=>(g.1 j).1.natDegree+1 :=
    xl (f:=fun j:Fin r=>(g.1 j).1.natDegree+1) (pY i)
   have h2:(Finset.univ.sup fun j:Fin r=>(g.1 j).1.natDegree+1) ≤ m :=
    xl (f:=fun g'=>Finset.univ.sup fun j:Fin r=>(g' j).1.natDegree+1) g.2
   omega
  rw [pJ,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [← xV (fun x=>(l g).1.coeff x*(g.1 i).1.coeff (m+k - x)) (m+k+1)]
  have hsimp:(∑ x ∈ kk (m+k+1),
   (l g).1.coeff (m+k+1 - 1 - x)*(g.1 i).1.coeff (m+k - (m+k+1 - 1 - x))) =
   ∑ d ∈ kk (m+k+1),(l g).1.coeff (m+k - d)*(g.1 i).1.coeff d :=
   kd rfl fun d hd=>by
    rw [kL] at hd
    have:m+k+1 - 1 - d=m+k - d:=by omega
    rw [this,show m+k - (m+k - d)=d by omega]
  rw [hsimp,KA]
  rw [← Km (s₁:=kk m) (s₂:=kk (m+k+1))]
  · refine kd rfl fun d _=>?_
    simp [Kn,smul_eq_mul]
  · intro d hd;rw [kL] at hd ⊢;omega
  · intro d _ hd_not
    have hge:m ≤ d:=by rw [kL] at hd_not;omega
    simp [hdeg_lt d hge]
 rw [hv_eq]
 refine Ka _ fun g _=>Ka _ fun d hd=>?_
 have hd_lt:d < m:=kL.mp hd
 have hg_RN:g.1 ∈ RN:=by rw [← hG];exact kQ g.2
 have hc_mem:(l g).1.coeff (m+k - d) ∈ a^k :=
  hpow_anti (by omega) ((hR_mem _).mp (l g).2 (m+k - d))
 exact pf hc_mem (hg_RN d)
def VJ:Subring (Polynomial ARing) where
 carrier:={f | ∀ p:ℕ,f.coeff p ∈ je p}
 zero_mem':=fun p=>by simp
 one_mem':=fun p=>by
  cases p with
  | zero=>show (1:Polynomial ARing).coeff 0 ∈ je 0;exact qj _
  | succ k=>simp [xp]
 add_mem':=fun {f g} hf hg p=>by
  rw [pI];exact (je p).add_mem (hf p) (hg p)
 neg_mem':=fun {f} hf p=>by
  rw [xq];exact (je p).neg_mem (hf p)
 mul_mem':=fun {f g} hf hg p=>by
  rw [pJ]
  refine (je p).sum_mem fun q hq=>?_
  have hsum:=kt.mp hq
  rw [← hsum];exact qy (hf q.1) (hg q.2)
private lemma QA {C:Type*} [Ring C] (a:C) :
 kg*kf a=kf a*kg:=by
 ext k;cases k with
 | zero=>simp [XE,Pw]
 | succ k=>simp [XF,Px,pL]
private lemma zG {C:Type*} [Ring C] (p:ℕ) (a:C) :
 kg^p*kf a=kf a*kg^p:=by
 induction p with
 | zero=>simp
 | succ p ih =>
  rw [pow_succ,mul_assoc,QA,← mul_assoc,ih,mul_assoc]
lemma QE :
 VJ=KX
  ((Kp (kf:ARing → Polynomial ARing)) ∪
   {kf bJ*kg,
    kf (bK 0)*kg,
    kf (bK 1)*kg,
    kf (bK 2)*kg}):=by
 let S:=KX
  ((Kp (kf:ARing → Polynomial ARing)) ∪
   {kf bJ*kg,
    kf (bK 0)*kg,
    kf (bK 1)*kg,
    kf (bK 2)*kg})
 apply le_antisymm
 · intro f hf
   have hterm:∀ (p:ℕ) (a:ARing),a ∈ je p → kf a*kg^p ∈ S:=by
    intro p
    induction p with
    | zero =>
     intro a _
     simp only [pow_zero,mul_one]
     exact kJ (Or.inl ⟨a,rfl⟩)
    | succ p ih =>
     intro a ha
     rw [qz (p+1),vM (je 1) p] at ha
     refine K0 ha ?_ ?_
     · intro x hx y hy
       rw [← qz p] at hx
       have hy' : y ∈ kY ({bJ,bK 0,bK 1,bK 2}:Set ARing):=by
        change y ∈ je 1 at hy
        change y ∈ (je 1:Set ARing) at hy
        rwa [wC] at hy
       refine kP (p:=fun y _=>∀ x' ∈ je p,
        kf (x'*y)*kg^(p+1) ∈ S) ?_ ?_ ?_ ?_ hy' x hx
       · intro g hg x' hx'
         have hgS:kf g*kg ∈ S:=by
          simp only [Kw,Kx] at hg
          rcases hg with rfl | rfl | rfl | rfl <;>
           exact kJ (Or.inr (by simp))
         have hfac:kf (x'*g)*kg^(p+1) =
          (kf x'*kg^p)*(kf g*kg):=by
          rw [pow_succ,map_mul]
          have hcomm:kg^p*kf g=kf g*kg^p :=
           zG p g
          calc
           kf x'*kf g*(kg^p*kg)
            = kf x'*(kf g*kg^p)*kg:=by rw [← mul_assoc,← mul_assoc]
           _ = kf x'*(kg^p*kf g)*kg:=by rw [← hcomm]
           _ = kf x'*kg^p*(kf g*kg):=by rw [mul_assoc,mul_assoc,← mul_assoc (kf x')]
         rw [hfac];exact S.mul_mem (ih x' hx') hgS
       · intro _ _;simp [S.zero_mem]
       · intro y₁ y₂ _ _ h1 h2 x' hx';simpa [mul_add,map_add,add_mul] using S.add_mem (h1 x' hx') (h2 x' hx')
       · intro r y _ hy1 x' hx'
         change kf (x'*(r*y))*kg^(p+1) ∈ S
         rw [← mul_assoc];exact hy1 (x'*r) (qo hx' r)
     · intro x y hx hy;simpa [map_add,add_mul] using S.add_mem hx hy
   have hsum:f=∑ p ∈ kk (f.natDegree+1),kf (f.coeff p)*kg^p :=
    f.as_sum_range_C_mul_X_pow
   rw [hsum]
   exact S.sum_mem fun p _=>hterm p (f.coeff p) (hf p)
 · rw [KY]
   rintro x (⟨a,rfl⟩ | hx)
   · intro p;cases p with
     | zero=>rw [Py];exact qj a
     | succ k=>simp [pL]
   · simp only [Kw,Kx] at hx
     rcases hx with rfl | rfl | rfl | rfl <;> (intro p;cases p with
      | zero=>simp [Pw]
      | succ k =>
       rw [Px]
       cases k with
       | zero=>rw [Py,jf];simp [Jb,bJ,bK,bQ,bI,tB,
        kl (by decide:(0:Fin 3 → ℤ) ≠ kp 0 1),
        kl (by decide:(0:Fin 3 → ℤ) ≠ kp 1 1),
        kl (by decide:(0:Fin 3 → ℤ) ≠ kp 2 1)]
       | succ m=>simp [pL])
def j3 (φ : ARing ≃+* ARing):Polynomial ARing ≃+* Polynomial ARing where
 toFun:=pg φ.toRingHom
 invFun:=pg φ.symm.toRingHom
 left_inv f:=by
  rw [Pz]
  change pg (φ.symm.toRingHom.comp φ.toRingHom) f=f
  rw [show φ.symm.toRingHom.comp φ.toRingHom=pu ARing by ext x;simp,PA]
 right_inv f:=by
  rw [Pz]
  change pg (φ.toRingHom.comp φ.symm.toRingHom) f=f
  rw [show φ.toRingHom.comp φ.symm.toRingHom=pu ARing by ext x;simp,PA]
 map_mul' f g:=XG _
 map_add' f g:=PB _
def zS:Fin 4 → ARing
 | 0=>bJ
 | 1=>bK 0
 | 2=>bK 1
 | 3=>bK 2
def zd:Fin 4 → (ARing ≃+* ARing)
 | 0=>vV bR (fun hf=>Bf hf) (fun hf=>Bg hf)
 | 1=>vV (bU 0) (fun hf=>b5 0 hf) (fun hf=>b6 0 hf)
 | 2=>vV (bU 1) (fun hf=>b5 1 hf) (fun hf=>b6 1 hf)
 | 3=>vV (bU 2) (fun hf=>b5 2 hf) (fun hf=>b6 2 hf)
lemma zi (a:ARing) (i:Fin 4):a*zS i=zS i*zd i a:=by
 fin_cases i
 · exact VE a
 · exact z4 a 0
 · exact z4 a 1
 · exact z4 a 2
lemma w0 (u:Bˣ) (ν : Fin 3 → ℤ) (b:B) :
 bI (jd (-cOf ν) u.val)*bG ν b=bG ν (u.val*b):=by
 simp only [bI,bO,zero_add]
 rw [bZ,neg_add_cancel,bS]
def zk (c:ℂ) (u:Bˣ):Bˣ :=
 ⟨jd c u.val,jd c u.inv,
  by rw [← map_mul,u.val_inv,map_one],by rw [← map_mul,u.inv_val,map_one]⟩
lemma v6 (i j:Fin 4) :
 ∃ (u:Bˣ) (v:Bˣ),
  zd i (zS j)=⟨bI u.val,bL _⟩*zS j ∧
  (zd i).symm (zS j)=⟨bI v.val,bL _⟩*zS j:=by
 have hT_coeff:∀ (ν : Fin 3 → ℤ) (b:B),
  bR (bG ν b)=bG ν ((1 - algebraMap ℂ B (cOf ν)*tB)*b) ∧
  bR.symm (bG ν b) =
   bG ν ((jc (cOf ν)).unit⁻¹.val*b):=fun ν b=>by
  constructor
  · apply bN;intro ρ;rw [bX]
    by_cases hρ : ρ=ν
    · subst hρ;simp
    · simp [bM,kl hρ]
  · apply bN;intro ρ;rw [Bb]
    by_cases hρ : ρ=ν
    · subst hρ;simp
    · simp [bM,kl hρ]
 have htw_coeff:∀ (c:ℂ) (ν : Fin 3 → ℤ) (b:B),
  bW c (bG ν b)=bG ν (jd c b):=fun c ν b=>by
  apply bN;intro ρ;simp [bW,Xz]
 have hsingle_scale:∀ (ν : Fin 3 → ℤ) (b:B) (w1 w2:Bˣ),
  ∃ u v:Bˣ,
   bG ν (w1.val*b)=bI u.val*bG ν b ∧
   bG ν (w2.val*b)=bI v.val*bG ν b :=
  fun ν b w1 w2=>⟨zk (-cOf ν) w1,zk (-cOf ν) w2,
   (w0 w1 ν b).symm,(w0 w2 ν b).symm⟩
 have hY_case:∀ (k:Fin 3) (ν : Fin 3 → ℤ),
  ∃ (u v:Bˣ),
   bU k (bG ν tB)=bI u.val*bG ν tB ∧
   (bU k).symm (bG ν tB)=bI v.val*bG ν tB:=by
  intro k ν
  let wk:Bˣ:=(jc (jy k)).unit
  let wν : Bˣ:=(jc (cOf ν)).unit
  let wneg:Bˣ:=(jc (-jy k)).unit
  have hs1:jd (jy k) tB=wk⁻¹.val*tB:=by
   rw [b0 (jy k),mul_comm]
  have hs2:jd (-jy k) tB=wneg⁻¹.val*tB:=by
   rw [b0 (-jy k),mul_comm]
  obtain ⟨u,v,hu,hv⟩:=hsingle_scale ν tB (wν*wk⁻¹) (zk (-jy k) wν⁻¹*wneg⁻¹)
  refine ⟨u,v,?_,?_⟩
  · change bR (bW (jy k) (bG ν tB))=_
    rw [htw_coeff,(hT_coeff ν _).1,hs1,← mul_assoc];exact hu
  · change bW (-jy k) (bR.symm (bG ν tB))=_
    rw [(hT_coeff ν tB).2,htw_coeff,map_mul,hs2,← mul_assoc];exact hv
 have hT_case:∀ (ν : Fin 3 → ℤ),
  ∃ (u v:Bˣ),
   bR (bG ν tB)=bI u.val*bG ν tB ∧
   bR.symm (bG ν tB)=bI v.val*bG ν tB:=by
  intro ν
  let wν : Bˣ:=(jc (cOf ν)).unit
  obtain ⟨u,v,hu,hv⟩:=hsingle_scale ν tB wν wν⁻¹
  exact ⟨u,v,(hT_coeff ν tB).1.trans hu,(hT_coeff ν tB).2.trans hv⟩
 fin_cases i <;> fin_cases j
 · obtain ⟨u,v,hu,hv⟩:=hT_case 0;exact ⟨u,v,kb hu,kb hv⟩
 · obtain ⟨u,v,hu,hv⟩:=hT_case (kp 0 1);exact ⟨u,v,kb hu,kb hv⟩
 · obtain ⟨u,v,hu,hv⟩:=hT_case (kp 1 1);exact ⟨u,v,kb hu,kb hv⟩
 · obtain ⟨u,v,hu,hv⟩:=hT_case (kp 2 1);exact ⟨u,v,kb hu,kb hv⟩
 · obtain ⟨u,v,hu,hv⟩:=hY_case 0 0;exact ⟨u,v,kb hu,kb hv⟩
 · obtain ⟨u,v,hu,hv⟩:=hY_case 0 (kp 0 1);exact ⟨u,v,kb hu,kb hv⟩
 · obtain ⟨u,v,hu,hv⟩:=hY_case 0 (kp 1 1);exact ⟨u,v,kb hu,kb hv⟩
 · obtain ⟨u,v,hu,hv⟩:=hY_case 0 (kp 2 1);exact ⟨u,v,kb hu,kb hv⟩
 · obtain ⟨u,v,hu,hv⟩:=hY_case 1 0;exact ⟨u,v,kb hu,kb hv⟩
 · obtain ⟨u,v,hu,hv⟩:=hY_case 1 (kp 0 1);exact ⟨u,v,kb hu,kb hv⟩
 · obtain ⟨u,v,hu,hv⟩:=hY_case 1 (kp 1 1);exact ⟨u,v,kb hu,kb hv⟩
 · obtain ⟨u,v,hu,hv⟩:=hY_case 1 (kp 2 1);exact ⟨u,v,kb hu,kb hv⟩
 · obtain ⟨u,v,hu,hv⟩:=hY_case 2 0;exact ⟨u,v,kb hu,kb hv⟩
 · obtain ⟨u,v,hu,hv⟩:=hY_case 2 (kp 0 1);exact ⟨u,v,kb hu,kb hv⟩
 · obtain ⟨u,v,hu,hv⟩:=hY_case 2 (kp 1 1);exact ⟨u,v,kb hu,kb hv⟩
 · obtain ⟨u,v,hu,hv⟩:=hY_case 2 (kp 2 1);exact ⟨u,v,kb hu,kb hv⟩
def qf (k:ℕ):Subring (Polynomial ARing) :=
 KX
  ((Kp (kf:ARing → Polynomial ARing)) ∪
   {p | ∃ j:Fin 4,j.1 < k ∧ p=kf (zS j)*kg})
lemma zN:VJ=qf 4:=by
 rw [QE];congr 1;congr 1;ext p
 simp only [Kw,Kx,XH]
 constructor
 · rintro (rfl | rfl | rfl | rfl)
   · exact ⟨0,by decide,rfl⟩
   · exact ⟨1,by decide,rfl⟩
   · exact ⟨2,by decide,rfl⟩
   · exact ⟨3,by decide,rfl⟩
 · rintro ⟨j,_,rfl⟩;fin_cases j <;> simp [zS]
lemma za:IsNoetherianRing VJ ∧ IsNoetherianRing VJᵐᵒᵖ:=by
 have h0:IsNoetherianRing (qf 0) ∧ IsNoetherianRing (qf 0)ᵐᵒᵖ:=by
  have hstep0:qf 0=(kf:ARing →+* Polynomial ARing).range:=by
   simp only [qf,K6,false_and,exists_false,Set.setOf_false,XI]
   apply le_antisymm
   · rw [KY];rintro _ ⟨a,rfl⟩;exact ⟨a,rfl⟩
   · rintro _ ⟨a,rfl⟩;exact kJ ⟨a,rfl⟩
  let e:ARing ≃+* qf 0 :=
   RingEquiv.ofBijective
    ({ toFun:=fun a=>⟨kf a,kJ (Or.inl ⟨a,rfl⟩)⟩
       map_one':=kb (by simp)
       map_zero':=kb (by simp)
       map_add':=fun a b=>kb (by simp)
       map_mul':=fun a b=>kb (by simp)}:ARing →+* qf 0)
    ⟨fun a b h=>XJ (congr_arg ky h),fun ⟨p,hp⟩=>by
     rw [hstep0] at hp;obtain ⟨a,rfl⟩:=hp;exact ⟨a,rfl⟩⟩
  obtain ⟨hL,hR⟩:=v3
  exact ⟨isNoetherianRing_of_ringEquiv ARing e,
   isNoetherianRing_of_ringEquiv ARingᵐᵒᵖ e.op⟩
 have hstep:∀ (k:Fin 4),
  (IsNoetherianRing (qf k.1) ∧ IsNoetherianRing (qf k.1)ᵐᵒᵖ) →
  (IsNoetherianRing (qf (k.1+1)) ∧ IsNoetherianRing (qf (k.1+1))ᵐᵒᵖ):=by
  rintro k ⟨hL,hR⟩
  have hpres1:∀ p ∈ qf k.1,j3 (zd k) p ∈ qf k.1:=fun p hp=>by
   refine Pu (p:=fun x _=>j3 (zd k) x ∈ qf k.1)
    ?_ ?_ ?_ ?_ ?_ ?_ hp
   · rintro x (⟨a,rfl⟩ | ⟨j,hj,rfl⟩)
     · exact kJ (Or.inl ⟨zd k a,by simp [j3]⟩)
     · obtain ⟨u,_,hu,_⟩:=v6 k j
       have hmap:j3 (zd k) (kf (zS j)*kg) =
        kf ⟨bI u.val,bL _⟩*(kf (zS j)*kg):=by
        simp [j3,hu,mul_assoc]
       rw [hmap]
       exact pt _ (kJ (Or.inl ⟨_,rfl⟩))
        (kJ (Or.inr ⟨j,hj,rfl⟩))
   · simp
   · simp
   · intro _ _ _ _ ha hb;rw [map_add];exact xr _ ha hb
   · intro _ _ ha;rw [map_neg];exact xs _ ha
   · intro _ _ _ _ ha hb;rw [map_mul];exact pt _ ha hb
  have hpres2:∀ p ∈ qf k.1,j3 (zd k).symm p ∈ qf k.1:=fun p hp=>by
   refine Pu (p:=fun x _=>j3 (zd k).symm x ∈ qf k.1)
    ?_ ?_ ?_ ?_ ?_ ?_ hp
   · rintro x (⟨a,rfl⟩ | ⟨j,hj,rfl⟩)
     · exact kJ (Or.inl ⟨(zd k).symm a,by simp [j3]⟩)
     · obtain ⟨_,v,_,hv⟩:=v6 k j
       have hmap:j3 (zd k).symm (kf (zS j)*kg) =
        kf ⟨bI v.val,bL _⟩*(kf (zS j)*kg):=by
        simp [j3,hv,mul_assoc]
       rw [hmap]
       exact pt _ (kJ (Or.inl ⟨_,rfl⟩))
        (kJ (Or.inr ⟨j,hj,rfl⟩))
   · simp
   · simp
   · intro _ _ _ _ ha hb;rw [map_add];exact xr _ ha hb
   · intro _ _ ha;rw [map_neg];exact xs _ ha
   · intro _ _ _ _ ha hb;rw [map_mul];exact pt _ ha hb
  let φ : qf k.1 ≃+* qf k.1 :=
   { toFun:=fun p=>⟨j3 (zd k).symm p.1,hpres2 p.1 p.2⟩
     invFun:=fun p=>⟨j3 (zd k) p.1,hpres1 p.1 p.2⟩
     left_inv:=fun p=>kb ((j3 (zd k)).right_inv p.1)
     right_inv:=fun p=>kb ((j3 (zd k)).left_inv p.1)
     map_mul':=fun a b=>kb (map_mul _ _ _)
     map_add':=fun a b=>kb (map_add _ _ _)}
  have hcomm:∀ s:qf k.1,
   (kf (zS k)*kg)*s.1=(φ s).1*(kf (zS k)*kg):=by
   intro s
   have hcomm_p:∀ p:Polynomial ARing,
    (kf (zS k)*kg)*p =
     pg (zd k).symm.toRingHom p*(kf (zS k)*kg):=by
    intro p
    induction p using XK with
    | add p q ihp ihq=>rw [mul_add,ihp,ihq,PB,add_mul]
    | monomial n a =>
     rw [XL,← PC,← PC]
     have hq:zS k*a=(zd k).symm a*zS k:=by
      have:=zi ((zd k).symm a) k
      rw [(zd k).apply_symm_apply] at this;exact this.symm
     have hX1:kg*kf a=kf a*kg:=QA a
     have hX2:kg^n*kf (zS k)=kf (zS k)*kg^n :=
      zG n (zS k)
     calc
      (kf (zS k)*kg)*(kf a*kg^n)
       = kf (zS k)*(kg*kf a)*kg^n:=by rw [mul_assoc,mul_assoc,← mul_assoc kg]
      _ = kf (zS k)*kf a*(kg*kg^n):=by rw [hX1,← mul_assoc,mul_assoc]
      _ = kf ((zd k).symm a)*(kf (zS k)*kg^n)*kg:=by
       rw [← map_mul,hq,map_mul,show kg*kg^n=kg^n*kg by
        rw [← pow_succ',← pow_succ],mul_assoc,mul_assoc,← mul_assoc (kf (zS k))]
      _ = kf ((zd k).symm a)*(kg^n*kf (zS k))*kg:=by rw [hX2]
      _ = (kf ((zd k).symm a)*kg^n)*(kf (zS k)*kg):=by
       simp only [mul_assoc]
   exact hcomm_p s.1
  have hres:=Bn (qf k.1) φ (kf (zS k)*kg) hcomm hL hR
  have heq:qf (k.1+1) =
   KX ((qf k.1:Set (Polynomial ARing)) ∪ {kf (zS k)*kg}):=by
   apply le_antisymm
   · dsimp only [qf];rw [KY]
     rintro x (⟨a,rfl⟩ | ⟨j,hj,rfl⟩)
     · exact kJ (Or.inl (kJ (Or.inl ⟨a,rfl⟩)))
     · by_cases hjk:j=k
       · subst hjk;exact kJ (Or.inr rfl)
       · exact kJ (Or.inl (kJ (Or.inr ⟨j,by omega,rfl⟩)))
   · rw [KY]
     rintro x (hx | rfl)
     · refine XM ?_ hx
       rintro y (hy | ⟨j,hj,rfl⟩)
       · exact Or.inl hy
       · exact Or.inr ⟨j,by omega,rfl⟩
     · exact kJ (Or.inr ⟨k,po _,rfl⟩)
  rw [heq];exact hres
 have h4:=hstep 3 (hstep 2 (hstep 1 (hstep 0 h0)))
 rw [zN];exact h4
lemma zB (J:Ideal ARing) :
 ∃ m:ℕ,∀ k:ℕ,∀ a ∈ J,a ∈ je (m+k) → a ∈ (je 1^k) • J:=by
 have hmem:∀ f:Polynomial ARing,f ∈ VJ ↔ ∀ p:ℕ,f.coeff p ∈ je 1^p:=by
  intro f;simp_rw [← qz];rfl
 let N:Submodule ARing (Fin 1 → ARing) :=
  { carrier:={v | v 0 ∈ J}
    zero_mem':=J.zero_mem
    add_mem':=fun hu hv=>J.add_mem hu hv
    smul_mem':=fun c _ hv=>J.smul_mem c hv}
 obtain ⟨m,hm⟩:=vH (je 1) VJ hmem za.1 N
 refine ⟨m,fun k a haJ hap=>?_⟩
 have hvp:∀ i:Fin 1,(fun _=>a) i ∈ je 1^(m+k):=fun _=>by
  rwa [← qz]
 have hres:=hm k (fun _=>a) haJ hvp
 have heval:∀ w ∈ (je 1^k) • N,w 0 ∈ (je 1^k) • J:=fun w hw=>by
  refine ph hw ?_ ?_
  · intro c hc v hv;exact pf hc hv
  · intro u v hu hv;exact kW _ hu hv
 exact heval _ hres
private def J8 {C D:Type*} [Ring C] [Ring D] (f:C →+ D) (p:Polynomial C):Polynomial D :=
 p.sum fun n a=>xo n (f a)
private lemma qt {C D:Type*} [Ring C] [Ring D] (f:C →+ D) (p:Polynomial C) (k:ℕ) :
 (J8 f p).coeff k=f (p.coeff k):=by
 unfold J8 Polynomial.sum
 rw [Polynomial.finset_sum_coeff]
 by_cases hk:k ∈ p.support
 · rw [kx k]
   · simp [pK]
   · intro n _ hne;simp [pK,hne]
   · intro h;exact absurd hk h
 · rw [Polynomial.notMem_support_iff.mp hk,map_zero]
   exact kw fun n hn=>by
    rw [pK,if_neg (fun h=>hk (by rwa [← h]))]
def qL (C:Type*) [Ring C]:(Polynomial C)ᵐᵒᵖ ≃+* Polynomial Cᵐᵒᵖ where
 toFun p:=J8 (XN (α:=C)).toAddMonoidHom p.unop
 invFun q:=kc (J8 (XN (α:=C)).symm.toAddMonoidHom q)
 left_inv p:=kG (by ext k;simp [qt])
 right_inv q:=by ext k;simp [qt]
 map_mul' p q:=by
  ext k
  simp only [qt,p0,pJ]
  have hop_sum:∀ (s:Finset (ℕ × ℕ)) (f:ℕ × ℕ → C),
   kc (∑ x ∈ s,f x)=∑ x ∈ s,kc (f x):=fun s f=>by
   induction s using kz with
   | empty=>simp
   | insert a s ha ih=>rw [km ha,km ha,KT,ih]
  change kc (∑ x ∈ kh k,q.unop.coeff x.1*p.unop.coeff x.2)=_
  rw [hop_sum]
  refine P9 (xc ℕ ℕ) ?_ (fun ⟨i,j⟩ _=>rfl)
  intro ⟨i,j⟩;simp [kt,add_comm]
 map_add' p q:=by ext k;simp [qt,pI]
def jK (p:ℕ):Ideal ARingᵐᵒᵖ where
 carrier:={x | x.unop ∈ je p}
 zero_mem':=(je p).zero_mem
 add_mem' ha hb:=(je p).add_mem ha hb
 smul_mem' a _ hx:=qo hx a.unop
instance instIsTwoSided_nPowIdealOp (p:ℕ):(jK p).IsTwoSided :=
 ⟨fun {a b} h=>(je p).smul_mem b.unop h⟩
lemma ze (p:ℕ):jK p=jK 1^p:=by
 induction p with
 | zero =>
  ext x
  rw [Kf,Kj]
  exact ⟨fun _=>trivial,fun _=>qj x.unop⟩
 | succ p ih =>
  rw [qs (jK 1) p,← ih]
  apply le_antisymm
  · intro x hx
    have hx' : x.unop ∈ je 1^(p+1):=by rwa [← qz]
    rw [vM (je 1) p] at hx'
    change x.unop ∈ je 1^p*je 1 at hx'
    have:∀ z ∈ je 1^p*je 1,kc z ∈ jK 1*jK p:=fun z hz=>by
     refine K0 hz ?_ ?_
     · intro a ha b hb
       rw [← qz] at ha
       change kc b*kc a ∈ jK 1*jK p
       exact KE hb ha
     · intro u v hu hv;rw [KT];exact kW _ hu hv
    exact this x.unop hx'
  · refine p3.mpr fun x hx y hy=>?_
    change y.unop*x.unop ∈ je (p+1)
    exact qy hy hx
def Wc:Subring (Polynomial ARingᵐᵒᵖ) where
 carrier:={f | ∀ p:ℕ,f.coeff p ∈ jK p}
 zero_mem':=fun p=>by simp
 one_mem':=fun p=>by
  cases p with
  | zero=>rw [XO];exact qj _
  | succ k=>simp [xp]
 add_mem':=fun {f g} hf hg p=>by rw [pI];exact (jK p).add_mem (hf p) (hg p)
 neg_mem':=fun {f} hf p=>by rw [xq];exact (jK p).neg_mem (hf p)
 mul_mem':=fun {f g} hf hg p=>by
  rw [pJ]
  refine (jK p).sum_mem fun q hq=>?_
  have hsum:=kt.mp hq
  change (g.coeff q.2).unop*(f.coeff q.1).unop ∈ je p
  rw [← hsum,add_comm]
  exact qy (hg q.2) (hf q.1)
lemma zs (J:Ideal ARingᵐᵒᵖ) :
 ∃ m:ℕ,∀ k:ℕ,∀ a ∈ J,a.unop ∈ je (m+k) → a ∈ (jK 1^k) • J:=by
 let eOp:VJᵐᵒᵖ ≃+* Wc :=
  { toFun:=fun g=>⟨qL ARing (kc g.unop.1),fun p=>by
     change ((qL ARing (kc g.unop.1)).coeff p).unop ∈ je p
     simp only [qL,RingEquiv.coe_mk,XA,qt,pM]
     exact g.unop.2 p⟩
    invFun:=fun f=>kc ⟨((qL ARing).symm f.1).unop,fun p=>by
     have hp:((f.1.coeff p).unop) ∈ je p:=f.2 p
     change (((qL ARing).symm f.1).unop.coeff p) ∈ je p
     simpa [qL,qt] using hp⟩
    left_inv:=fun g=>kG (kb (by ext p;simp [qL,qt]))
    right_inv:=fun f=>kb (by ext p;simp [qL,qt])
    map_mul':=fun g h=>kb (map_mul (qL ARing) (kc g.unop.1) (kc h.unop.1))
    map_add':=fun g h=>kb (map_add (qL ARing) (kc g.unop.1) (kc h.unop.1))}
 have hmemOp:∀ f:Polynomial ARingᵐᵒᵖ,f ∈ Wc ↔ ∀ p:ℕ,f.coeff p ∈ jK 1^p:=by
  intro f;simp_rw [← ze];rfl
 have hnoethOp:IsNoetherianRing Wc:=by
  haveI:=za.2
  exact isNoetherianRing_of_ringEquiv VJᵐᵒᵖ eOp
 let N:Submodule ARingᵐᵒᵖ (Fin 1 → ARingᵐᵒᵖ) :=
  { carrier:={v | v 0 ∈ J}
    zero_mem':=J.zero_mem
    add_mem':=fun hu hv=>J.add_mem hu hv
    smul_mem':=fun c _ hv=>J.smul_mem c hv}
 obtain ⟨m,hm⟩:=vH (jK 1) Wc hmemOp hnoethOp N
 refine ⟨m,fun k a haJ hap=>?_⟩
 have hvp:∀ i:Fin 1,(fun _=>a) i ∈ jK 1^(m+k):=fun _=>by
  rw [← ze (m+k)];exact hap
 have hres:=hm k (fun _=>a) haJ hvp
 have heval:∀ w ∈ (jK 1^k) • N,w 0 ∈ (jK 1^k) • J:=fun w hw=>by
  refine ph hw ?_ ?_
  · intro c hc v hv;exact pf hc hv
  · intro u v hu hv;exact kW _ hu hv
 exact heval _ hres
def Sn:Submonoid ARing where
 carrier:={b | b ∉ je 1}
 one_mem':=by change (1:ARing) ∉ je 1;rw [jf];simp
 mul_mem':=fun {a b} ha hb=>by
  change a*b ∉ je 1
  change a ∉ je 1 at ha;change b ∉ je 1 at hb
  rw [jf] at ha hb ⊢
  rw [map_mul];exact mul_ne_zero ha hb
lemma qp {b:ARing} (hb:b ∈ Sn):b ≠ 0 :=
 fun h0=>hb (h0 ▸ (je 1).zero_mem)
lemma wS (c:ℂ):Jb (algebraMap ℂ ARing c)=c:=by
 change ka 0 ((bG 0 (algebraMap ℂ B c)).coeff 0).1=c
 simp only [bM,kT]
 change ka 0 (ku c)=c
 simp
lemma wp {b:ARing} (hb:b ∈ Sn) (p:ℕ) :
 ∀ a:ARing,∃ (u:ARing) (r:ARing),r ∈ je p ∧ a=b*u+r:=by
 have hε : Jb b ≠ 0:=fun h=>hb ((jf b).mpr h)
 have h1:∃ (u:ARing) (h:ARing),h ∈ je 1 ∧ (1:ARing)=b*u+h:=by
  let c:ℂ:=(Jb b)⁻¹
  refine ⟨algebraMap ℂ ARing c,1 - b*algebraMap ℂ ARing c,?_,by noncomm_ring⟩
  rw [jf,map_sub,map_one,map_mul,wS,mul_inv_cancel₀ hε,sub_self]
 obtain ⟨u₁,h,hh,h1eq⟩:=h1
 have hpow1:∀ k:ℕ,∃ (uk:ARing) (rk:ARing),rk ∈ je k ∧ (1:ARing)=b*uk+rk:=by
  intro k;induction k with
  | zero=>exact ⟨0,1,qj 1,by simp⟩
  | succ k ihk =>
   obtain ⟨uk,rk,hrk,h1k⟩:=ihk
   exact ⟨uk+u₁*rk,h*rk,
    show vF (k+1) (h*rk) by
     rw [show k+1=1+k by omega];exact qy hh hrk,
    calc
     (1:ARing)=b*uk+rk:=h1k
     _ = b*uk+(b*u₁+h)*rk:=by rw [← h1eq,one_mul]
     _ = b*(uk+u₁*rk)+h*rk:=by noncomm_ring⟩
 intro a
 obtain ⟨uk,rk,hrk,h1k⟩:=hpow1 p
 exact ⟨uk*a,rk*a,qo hrk a,
  calc
   a=1*a:=(one_mul a).symm
   _ = (b*uk+rk)*a:=by rw [h1k]
   _ = b*(uk*a)+rk*a:=by noncomm_ring⟩
lemma wz {b:ARing} (hb:b ∈ Sn) (p:ℕ) :
 ∀ a:ARing,∃ (u:ARing) (r:ARing),r ∈ je p ∧ a=u*b+r:=by
 have hε : Jb b ≠ 0:=fun h=>hb ((jf b).mpr h)
 let c:ℂ:=(Jb b)⁻¹
 let u₁ : ARing:=algebraMap ℂ ARing c
 let h:ARing:=1 - u₁*b
 have hh:h ∈ je 1:=by
  rw [jf,map_sub,map_one,map_mul,wS,inv_mul_cancel₀ hε,sub_self]
 have h1eq:(1:ARing)=u₁*b+h:=by dsimp [h];abel
 have hpow1:∀ k:ℕ,∃ (uk:ARing) (rk:ARing),rk ∈ je k ∧ (1:ARing)=uk*b+rk:=by
  intro k;induction k with
  | zero=>exact ⟨0,1,qj 1,by simp⟩
  | succ k ihk =>
   obtain ⟨uk,rk,hrk,h1k⟩:=ihk
   exact ⟨uk+rk*u₁,rk*h,qy hrk hh,
    calc
     (1:ARing)=uk*b+rk:=h1k
     _ = uk*b+rk*(u₁*b+h):=by rw [← h1eq,mul_one]
     _ = (uk+rk*u₁)*b+rk*h:=by noncomm_ring⟩
 intro a
 obtain ⟨uk,rk,hrk,h1k⟩:=hpow1 p
 exact ⟨a*uk,a*rk,by change vF p (a*rk);simpa using qy (qj a) hrk,
  calc
   a=a*1:=(mul_one a).symm
   _ = a*(uk*b+rk):=by rw [h1k]
   _ = (a*uk)*b+a*rk:=by noncomm_ring⟩
lemma Jm (b:ARing) (hb:b ∈ Sn) (a:ARing) :
 ∃ (c:ARing),c ∈ Sn ∧ ∃ (d:ARing),c*a=d*b:=by
 let J:Ideal ARing:=kY ({a,b}:Set ARing)
 obtain ⟨m,hm⟩:=zB J
 obtain ⟨u,r,hr,haeq⟩:=wz hb (m+1) a
 have hrJ:r ∈ J:=by
  have:r=a - u*b:=by rw [haeq];noncomm_ring
  rw [this]
  exact J.sub_mem (k5 (by simp)) (J.smul_mem u (k5 (by simp)))
 have hr_mem:r ∈ (je 1^1) • J:=hm 1 r hrJ hr
 rw [show je 1^1=je 1 from Kd _] at hr_mem
 have hrep:∀ w ∈ (je 1) • J,∃ h,h ∈ je 1 ∧ ∃ v,v ∈ je 1 ∧ w=h*a+v*b:=by
  intro w hw
  refine ph hw ?_ ?_
  · intro x hx y hy
    have hyrep:∃ (p q:ARing),y=p*a+q*b:=by
     refine kP (p:=fun y _=>∃ p q,y=p*a+q*b) ?_ ?_ ?_ ?_ hy
     · rintro z (rfl | rfl)
       · exact ⟨1,0,by simp⟩
       · exact ⟨0,1,by simp⟩
     · exact ⟨0,0,by simp⟩
     · rintro _ _ _ _ ⟨p1,q1,rfl⟩ ⟨p2,q2,rfl⟩;exact ⟨p1+p2,q1+q2,by simp only [add_mul];abel⟩
     · rintro s _ _ ⟨p,q,rfl⟩;exact ⟨s*p,s*q,by change s*_ = _;simp only [mul_add,mul_assoc]⟩
    obtain ⟨p,q,rfl⟩:=hyrep
    exact ⟨x*p,qo hx p,x*q,qo hx q,by change x*_ = _;simp only [mul_add,mul_assoc]⟩
  · rintro _ _ ⟨h1,hh1,v1,hv1,rfl⟩ ⟨h2,hh2,v2,hv2,rfl⟩
    exact ⟨h1+h2,(je 1).add_mem hh1 hh2,v1+v2,(je 1).add_mem hv1 hv2,by simp only [add_mul];abel⟩
 obtain ⟨h,hh,v,_,hreq⟩:=hrep r hr_mem
 refine ⟨1 - h,?_,u+v,?_⟩
 · show 1 - h ∉ je 1
   rw [jf,map_sub,map_one,(jf h).mp hh,sub_zero]
   exact one_ne_zero
 · have ha' : a=u*b+(h*a+v*b):=haeq.trans (congr_arg (u*b+·) hreq)
   calc
    (1 - h)*a=a - h*a:=by rw [sub_mul,one_mul]
    _ = (u*b+(h*a+v*b)) - h*a:=by conv_lhs=>arg 1;rw [ha']
    _ = u*b+v*b:=by abel
    _ = (u+v)*b:=(add_mul u v b).symm
lemma VY (a:ARing) (b:Sn) :
 ∃ (d:ARing) (c:Sn),a*c.1=b.1*d:=by
 let a' : ARingᵐᵒᵖ:=kc a
 let b' : ARingᵐᵒᵖ:=kc b.1
 let J:Ideal ARingᵐᵒᵖ:=kY ({a',b'}:Set ARingᵐᵒᵖ)
 obtain ⟨m,hm⟩:=zs J
 obtain ⟨u,r,hr,haeq⟩:=wp b.2 (m+1) a
 have hrJ:kc r ∈ J:=by
  have:kc r=a' - kc u*b':=by
   apply kG;simp [a',b',haeq]
  rw [this]
  exact J.sub_mem (k5 (by simp)) (J.smul_mem _ (k5 (by simp)))
 have hr_mem:=hm 1 (kc r) hrJ hr
 rw [show jK 1^1=jK 1 from Kd _] at hr_mem
 have hrep:∀ w ∈ jK 1 • J,
  ∃ h,h ∈ je 1 ∧ ∃ v,v ∈ je 1 ∧ w.unop=a*h+b.1*v:=by
  intro w hw
  refine ph hw ?_ ?_
  · intro x hx y hy
    have hyrep:∃ (p q:ARing),y.unop=a*p+b.1*q:=by
     refine kP (p:=fun y _=>∃ p q,y.unop=a*p+b.1*q) ?_ ?_ ?_ ?_ hy
     · rintro z (rfl | rfl)
       · exact ⟨1,0,by simp [a']⟩
       · exact ⟨0,1,by simp [b']⟩
     · exact ⟨0,0,by simp⟩
     · rintro y₁ y₂ _ _ ⟨p1,q1,hp1⟩ ⟨p2,q2,hp2⟩
       exact ⟨p1+p2,q1+q2,by change y₁.unop+y₂.unop=_;simp only [hp1,hp2,mul_add];abel⟩
     · rintro s _ _ ⟨p,q,hp⟩
       exact ⟨p*s.unop,q*s.unop,by change _*s.unop=_;simp only [hp,add_mul,mul_assoc]⟩
    obtain ⟨p,q,hy0⟩:=hyrep
    exact ⟨p*x.unop,(je 1).smul_mem p hx,q*x.unop,(je 1).smul_mem q hx,by
     change y.unop*x.unop=_;simp only [hy0,add_mul,mul_assoc]⟩
  · rintro _ _ ⟨h1,hh1,v1,hv1,rfl'⟩ ⟨h2,hh2,v2,hv2,rfl''⟩
    exact ⟨h1+h2,(je 1).add_mem hh1 hh2,v1+v2,(je 1).add_mem hv1 hv2,by
     change _+_ = _;simp only [rfl',rfl'',mul_add];abel⟩
 obtain ⟨h,hh,v,_,hreq⟩:=hrep (kc r) hr_mem
 have h1h:1 - h ∈ Sn:=by
  show 1 - h ∉ je 1
  rw [jf,map_sub,map_one,(jf h).mp hh,sub_zero]
  exact one_ne_zero
 refine ⟨u+v,⟨1 - h,h1h⟩,?_⟩
 have hreq' : r=a*h+b.1*v:=hreq
 have ha' : a=b.1*u+(a*h+b.1*v):=haeq.trans (congr_arg (b.1*u+·) hreq')
 calc
  a*(1 - h)=a - a*h:=by rw [mul_sub,mul_one]
  _ = (b.1*u+(a*h+b.1*v)) - a*h:=by conv_lhs=>arg 1;rw [ha']
  _ = b.1*u+b.1*v:=by abel
  _ = b.1*(u+v):=(mul_add b.1 u v).symm
private lemma JQ {a b:ARing} {s:Sn} (h:a*s.1=b*s.1):a=b:=by
 have hsub:(a.1 - b.1)*s.1.1=0:=by
  rw [sub_mul,show a.1*s.1.1=b.1*s.1.1 from congr_arg ky h,sub_self]
 haveI:=Bd
 have hs0:s.1.1 ≠ 0:=fun hz=>qp s.2 (kb hz)
 exact kb (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hs0))
noncomputable instance instOreSetSn:YH Sn where
 ore_right_cancel _ _ s h:=⟨1,by simpa using JQ h⟩
 oreNum a b:=(Jm b.1 b.2 a).choose_spec.2.choose
 oreDenom a b:=⟨(Jm b.1 b.2 a).choose,(Jm b.1 b.2 a).choose_spec.1⟩
 ore_eq a b:=(Jm b.1 b.2 a).choose_spec.2.choose_spec
abbrev TRing:Type:=OreLocalization Sn ARing
open scoped OreLocalization
def jh:ARing →+* TRing where
 toFun:=xt
 map_one':=map_one xt
 map_mul' a b:=map_mul xt a b
 map_zero':=xu 1
 map_add' a b:=by
  rw [PD,PD,
   PD,XP,
   XQ]
  refine ⟨1,PE (S:=Sn) (1:ARing) (1:Sn),?_,by simp⟩
  have h:=PF (S:=Sn) (1:ARing) (1:Sn)
  simp only [OneMemClass.coe_one,mul_one] at h
  simp only [OneMemClass.coe_one,one_smul,smul_eq_mul,Submonoid.smul_def,mul_add,h]
lemma q6 (a:ARing):jh a=a /ₒ (1:Sn) :=
 PD
lemma jt (r:ARing) (s:Sn) :
 (r /ₒ s:TRing)=((1:ARing) /ₒ s)*jh r:=by
 rw [q6]
 have h:=YI (1:ARing) r s 1 1 1 (by simp)
 simpa using h.symm
lemma j8 (s:Sn):jh s.1*((1:ARing) /ₒ s:TRing)=1:=by
 rw [q6];simpa using PG s 1
lemma wl (s:Sn):((1:ARing) /ₒ s:TRing)*jh s.1=1:=by
 rw [q6];simpa using PG 1 s
lemma vc:Ko jh:=by
 intro a b h
 rw [q6,q6,XQ] at h
 obtain ⟨u,v,huv,hus⟩:=h
 simp only [OneMemClass.coe_one,mul_one] at hus
 have hu_eq:u.1=v:=hus
 change u.1*b=v*a at huv
 rw [hu_eq] at huv
 have hv0:v ≠ 0:=fun hv=>qp u.2 (hv ▸ hu_eq)
 haveI:=JB
 exact (mul_left_cancel₀ hv0 huv).symm
lemma vn (r:ARing) (s:Sn):(r /ₒ s:TRing)=0 ↔ r=0:=by
 constructor
 · intro h
   have h1:=congr_arg (jh s.1*·) h
   simp only [mul_zero] at h1
   rw [jt,← mul_assoc,j8,one_mul] at h1
   exact vc (by simpa using h1)
 · rintro rfl;exact xu s
lemma vL:IsDomain TRing:=by
 haveI:Nontrivial TRing:=⟨⟨0,1,fun h=>zero_ne_one (vc (by simpa using h))⟩⟩
 haveI:NoZeroDivisors TRing:=⟨fun {x y} hxy=>by
  induction x using Kr with | _ r₁ s₁ =>
  induction y using Kr with | _ r₂ s₂ =>
  rw [XR,vn] at hxy
  haveI:=JB
  rcases mul_eq_zero.mp hxy with hr' | hr₂
  · have h1:=PF r₁ s₂
    rw [hr',zero_mul] at h1
    have hr₁ : r₁=0:=(mul_eq_zero.mp h1).resolve_left
     (qp (PE r₁ s₂).2)
    exact Or.inl ((vn r₁ s₁).mpr hr₁)
  · exact Or.inr ((vn r₂ s₂).mpr hr₂)⟩
 exact NoZeroDivisors.to_isDomain TRing
def qR {S:Type*} [Ring S] (f:ARing →+* S) (hunit:∀ s:Sn,IsUnit (f s.1)) :
 TRing →+* S :=
 let fS:Sn →* Sˣ :=
  { toFun:=fun s=>(hunit s).unit
    map_one':=XS (by
     have h1:(hunit 1).unit.val=f (1:ARing):=(hunit 1).unit_spec
     simpa using h1)
    map_mul':=fun s t=>XS (by
     change (hunit (s*t)).unit.val=(hunit s).unit.val*(hunit t).unit.val
     rw [(hunit (s*t)).unit_spec,(hunit s).unit_spec,(hunit t).unit_spec,
      Submonoid.coe_mul,map_mul])}
 let fMul:TRing →* S :=
  PH f.toMonoidHom fS (fun s=>(hunit s).unit_spec.symm)
 have hf_num:∀ a:ARing,fMul (jh a)=f a:=fun a=>by
  rw [q6]
  simp [fMul,PH]
 have hf_inv:∀ s:Sn,fMul ((1:ARing) /ₒ s)=(fS s)⁻¹.val:=fun s=>by
  have h:=congr_arg fMul (j8 s)
  rw [map_mul,map_one,hf_num s.1] at h
  have hs:f s.1=(fS s).val:=(hunit s).unit_spec.symm
  rw [hs] at h
  calc
   fMul ((1:ARing) /ₒ s)
    = (fS s)⁻¹.val*((fS s).val*fMul ((1:ARing) /ₒ s)):=by
     rw [← mul_assoc,K1,one_mul]
   _ = (fS s)⁻¹.val:=by rw [h,mul_one]
 have hf_div:∀ (r:ARing) (s:Sn),fMul (r /ₒ s)=(fS s)⁻¹.val*f r:=fun r s=>by
  rw [jt,map_mul,hf_inv,hf_num]
 { toFun:=fMul
   map_one':=fMul.map_one'
   map_mul':=fMul.map_mul'
   map_zero':=by
    rw [show (0:TRing)=(0:ARing) /ₒ (1:Sn) from (xu 1).symm]
    rw [hf_div,map_zero,mul_zero]
   map_add':=fun x y=>by
    induction x using Kr with | _ r₁ s₁ =>
    induction y using Kr with | _ r₂ s₂ =>
    rw [XP,hf_div,hf_div,hf_div,map_add,mul_add]
    set u:=PE s₁.1 s₂
    set v:=XT s₁.1 s₂
    have heq:u.1*s₁.1=v*s₂.1:=PF s₁.1 s₂
    have h1:(fS (u*s₁))⁻¹.val*f (u.1*r₁)=(fS s₁)⁻¹.val*f r₁:=by
     rw [map_mul fS,mul_inv_rev,map_mul f]
     have hu:f u.1=(fS u).val:=(hunit u).unit_spec.symm
     rw [hu]
     calc
      ((fS s₁)⁻¹*(fS u)⁻¹).val*((fS u).val*f r₁)
       = (fS s₁)⁻¹.val*(((fS u)⁻¹.val*(fS u).val)*f r₁):=by
        change ((fS s₁)⁻¹.val*(fS u)⁻¹.val)*_ = _;simp only [mul_assoc]
      _ = (fS s₁)⁻¹.val*f r₁:=by rw [K1,one_mul]
    have h2:(fS (u*s₁))⁻¹.val*f (v*r₂)=(fS s₂)⁻¹.val*f r₂:=by
     have hEq:f v=(fS u).val*(fS s₁).val*(fS s₂)⁻¹.val:=by
      have h:=congr_arg f heq
      rw [map_mul,map_mul,(hunit u).unit_spec.symm,(hunit s₁).unit_spec.symm,
       (hunit s₂).unit_spec.symm] at h
      calc
       f v=(f v*(fS s₂).val)*(fS s₂)⁻¹.val:=by
        rw [mul_assoc,show (↑(fS s₂):S)*↑(fS s₂)⁻¹=1 from K2 _,mul_one]
       _ = ((fS u).val*(fS s₁).val)*(fS s₂)⁻¹.val:=congr_arg (·*_) h.symm
     rw [map_mul fS,mul_inv_rev,map_mul f,hEq]
     calc
      ((fS s₁)⁻¹*(fS u)⁻¹).val*(((fS u).val*(fS s₁).val*(fS s₂)⁻¹.val)*f r₂)
       = (fS s₁)⁻¹.val*(((fS u)⁻¹.val*(fS u).val)*(fS s₁).val)*(fS s₂)⁻¹.val*f r₂:=by
        change ((fS s₁)⁻¹.val*(fS u)⁻¹.val)*_ = _;simp only [mul_assoc]
      _ = ((fS s₁)⁻¹.val*(fS s₁).val)*(fS s₂)⁻¹.val*f r₂:=by
       rw [K1,one_mul]
      _ = (fS s₂)⁻¹.val*f r₂:=by rw [K1,one_mul]
    exact congr_arg₂ (·+·) h1 h2}
lemma jU {S:Type*} [Ring S] (f:ARing →+* S) (hunit:∀ s:Sn,IsUnit (f s.1))
 (a:ARing):qR f hunit (jh a)=f a:=by
 rw [q6]
 unfold qR
 change PH f.toMonoidHom _ (fun s=>(hunit s).unit_spec.symm) (a /ₒ 1)=f a
 simp [PH]
lemma QI {S:Type*} [Ring S] (f:ARing →+* S) (hunit:∀ s:Sn,IsUnit (f s.1))
 (r:ARing) (s:Sn) :
 qR f hunit (r /ₒ s)=(hunit s).unit⁻¹.val*f r:=by
 rw [jt,map_mul,jU]
 have h:=congr_arg (qR f hunit) (j8 s)
 rw [map_mul,map_one,jU] at h
 have hinv:qR f hunit ((1:ARing) /ₒ s)=(hunit s).unit⁻¹.val:=by
  calc
   qR f hunit ((1:ARing) /ₒ s)
    = (hunit s).unit⁻¹.val*((hunit s).unit.val*qR f hunit ((1:ARing) /ₒ s)):=by
     rw [← mul_assoc,K1,one_mul]
   _ = (hunit s).unit⁻¹.val*(f s.1*qR f hunit ((1:ARing) /ₒ s)):=by
    rw [(hunit s).unit_spec]
   _ = (hunit s).unit⁻¹.val:=by rw [h,mul_one]
 rw [hinv]
lemma vy {S:Type*} [Ring S] {g₁ g₂ : TRing →+* S}
 (h:∀ a:ARing,g₁ (jh a)=g₂ (jh a)):g₁=g₂:=by
 ext x
 induction x using Kr with | _ r s =>
 rw [jt,map_mul,map_mul,h r]
 congr 1
 have h1:g₁ (jh s.1)*g₁ ((1:ARing) /ₒ s)=1:=by
  rw [← map_mul,j8,map_one]
 have h2:g₂ ((1:ARing) /ₒ s)*g₁ (jh s.1)=1:=by
  rw [h s.1,← map_mul,wl,map_one]
 calc
  g₁ ((1:ARing) /ₒ s)
   = 1*g₁ ((1:ARing) /ₒ s):=(one_mul _).symm
  _ = (g₂ ((1:ARing) /ₒ s)*g₁ (jh s.1))*g₁ ((1:ARing) /ₒ s):=by rw [h2]
  _ = g₂ ((1:ARing) /ₒ s)*(g₁ (jh s.1)*g₁ ((1:ARing) /ₒ s)):=mul_assoc _ _ _
  _ = g₂ ((1:ARing) /ₒ s):=by rw [h1,mul_one]
lemma vW (r:ARing) (s:Sn) :
 ∃ (r' : ARing) (s' : Sn),(r /ₒ s:TRing)=jh r'*((1:ARing) /ₒ s'):=by
 obtain ⟨r',s',hrs⟩:=VY r s
 refine ⟨r',s',?_⟩
 have hs1:jh s.1*(r /ₒ s)=jh r:=by
  rw [jt,← mul_assoc,j8,one_mul]
 have hs2:jh s.1*(jh r'*((1:ARing) /ₒ s'))=jh r:=by
  rw [← mul_assoc,← map_mul,← hrs,map_mul,mul_assoc,j8,mul_one]
 haveI:=vL
 exact mul_left_cancel₀ (fun hz=>qp s.2 (vc (by simpa using hz)))
  (hs1.trans hs2.symm)
lemma j4:IsNoetherianRing TRing ∧ IsNoetherianRing TRingᵐᵒᵖ:=by
 classical
 haveI:=v3.1
 haveI:=v3.2
 constructor
 · rw [isNoetherianRing_iff]
   refine ⟨fun J=>?_⟩
   let J₀ : Ideal ARing :=
    { carrier:={a | jh a ∈ J}
      zero_mem':=by change jh 0 ∈ J;rw [map_zero];exact J.zero_mem
      add_mem':=fun {a b} ha hb=>by change jh (a+b) ∈ J;rw [map_add];exact J.add_mem ha hb
      smul_mem':=fun c {a} ha=>by change jh (c*a) ∈ J;rw [map_mul];exact J.smul_mem _ ha}
   obtain ⟨G,hG⟩:=(inferInstance:IsNoetherian ARing ARing).noetherian J₀
   refine ⟨G.image jh,le_antisymm ?_ ?_⟩
   · rw [Pt];intro _ hx
     obtain ⟨g,hg,rfl⟩:=Kv.mp (Ke.mp hx)
     exact (by rw [← hG];exact kQ hg:g ∈ J₀)
   · intro x hx
     induction x using Kr with | _ r s =>
     have hr:r ∈ J₀:=by
      show jh r ∈ J
      have:jh r=jh s.1*(r /ₒ s):=by
       rw [jt,← mul_assoc,j8,one_mul]
      rw [this];exact J.smul_mem _ hx
     rw [← hG] at hr
     have hr' : jh r ∈ kY ((G.image jh:Finset TRing):Set TRing):=by
      refine kP
       (p:=fun y _=>jh y ∈ kY ((G.image jh:Finset TRing):Set TRing))
       ?_ ?_ ?_ ?_ hr
      · intro g hg;exact k5 (Ke.mpr (k2 _ hg))
      · simp
      · intro y₁ y₂ _ _ h1 h2;rw [map_add];exact kW _ h1 h2
      · intro c y _ hy;change jh (c*y) ∈ _;rw [map_mul];exact pe _ _ hy
     rw [jt]
     exact pe _ _ hr'
 · rw [isNoetherianRing_iff]
   refine ⟨fun K=>?_⟩
   let K₀ : Ideal ARingᵐᵒᵖ :=
    { carrier:={a | kc (jh a.unop) ∈ K}
      zero_mem':=by simp
      add_mem':=fun {a b} ha hb=>by
       change kc (jh (a.unop+b.unop)) ∈ K
       rw [map_add,KT];exact K.add_mem ha hb
      smul_mem':=fun c {a} ha=>by
       change kc (jh (a.unop*c.unop)) ∈ K
       rw [map_mul,pv];exact K.smul_mem (kc (jh c.unop)) ha}
   obtain ⟨G,hG⟩:=(inferInstance:IsNoetherian ARingᵐᵒᵖ ARingᵐᵒᵖ).noetherian K₀
   let fG:ARingᵐᵒᵖ → TRingᵐᵒᵖ:=fun a=>kc (jh a.unop)
   refine ⟨G.image fG,le_antisymm ?_ ?_⟩
   · rw [Pt];intro _ hx
     obtain ⟨g,hg,rfl⟩:=Kv.mp (Ke.mp hx)
     exact (by rw [← hG];exact kQ hg:g ∈ K₀)
   · intro x hx
     have hx_eq_ind:∃ (r:ARing) (s:Sn),x.unop=r /ₒ s:=by
      induction x.unop using Kr with | _ r s=>exact ⟨r,s,rfl⟩
     obtain ⟨r,s,hrs⟩:=hx_eq_ind
     obtain ⟨r',s',hfrac⟩:=vW r s
     have hr' : kc r' ∈ K₀:=by
      show kc (jh r') ∈ K
      have:kc (jh r')=kc (jh s'.1) • x:=by
       apply kG
       change jh r'=x.unop*jh s'.1
       rw [hrs,hfrac,mul_assoc,wl,mul_one]
      rw [this];exact K.smul_mem _ hx
     rw [← hG] at hr'
     have hr'' : kc (jh r') ∈
      kY ((G.image fG:Finset TRingᵐᵒᵖ):Set TRingᵐᵒᵖ):=by
      refine kP
       (p:=fun y _=>fG y ∈ kY ((G.image fG:Finset TRingᵐᵒᵖ):Set TRingᵐᵒᵖ))
       ?_ ?_ ?_ ?_ hr'
      · intro g hg;exact k5 (Ke.mpr (k2 _ hg))
      · simp [fG]
      · intro y₁ y₂ _ _ h1 h2
        change kc (jh (y₁.unop+y₂.unop)) ∈ _
        rw [map_add,KT];exact kW _ h1 h2
      · intro c y _ hy
        change kc (jh (y.unop*c.unop)) ∈ _
        rw [map_mul,pv]
        exact pe _ (kc (jh c.unop)) hy
     have hx_eq:x=kc ((1:ARing) /ₒ s')*kc (jh r'):=by
      apply kG;rw [hrs,hfrac];rfl
     rw [hx_eq];exact pe _ _ hr''
lemma qM (p:ℕ) {s:ARing} (hs:s ∈ Sn) :
 IsUnit (kA (je p) s):=by
 obtain ⟨u,r,hr,heq⟩:=wp hs p 1
 obtain ⟨v,r',hr',heq'⟩:=wz hs p 1
 have h1:kA (je p) s*kA (je p) u=1:=by
  rw [← map_mul,← map_one (kA (je p)),PI]
  have:s*u - 1=-r:=by rw [heq];abel
  rw [this];exact (je p).neg_mem hr
 have h2:kA (je p) v*kA (je p) s=1:=by
  rw [← map_mul,← map_one (kA (je p)),PI]
  have:v*s - 1=-r':=by rw [heq'];abel
  rw [this];exact (je p).neg_mem hr'
 have huv:kA (je p) u=kA (je p) v:=by
  calc
   kA (je p) u
    = 1*kA (je p) u:=(one_mul _).symm
   _ = (kA (je p) v*kA (je p) s) *
    kA (je p) u:=by rw [h2]
   _ = kA (je p) v *
    (kA (je p) s*kA (je p) u):=mul_assoc _ _ _
   _ = kA (je p) v:=by rw [h1,mul_one]
 exact ⟨⟨kA (je p) s,kA (je p) u,h1,huv ▸ h2⟩,rfl⟩
def jC (p:ℕ):TRing →+* ARing ⧸ je p :=
 qR (kA (je p)) (fun s=>qM p s.2)
lemma jT (p:ℕ) (a:ARing) :
 jC p (jh a)=kA (je p) a :=
 jU _ _ a
def qu (p:ℕ):Ideal TRing:=PJ (jC p)
instance instIsTwoSided_mPowIdeal (p:ℕ):(qu p).IsTwoSided :=
 inferInstanceAs (PJ (jC p)).IsTwoSided
lemma jG (p:ℕ) (r:ARing) (s:Sn) :
 (r /ₒ s:TRing) ∈ qu p ↔ r ∈ je p:=by
 change jC p (r /ₒ s)=0 ↔ r ∈ je p
 unfold jC
 rw [QI]
 constructor
 · intro h
   have h1:=congr_arg ((qM p s.2).unit.val*·) h
   rw [mul_zero,← mul_assoc,K2,one_mul] at h1
   exact Ks.mp h1
 · intro hr
   rw [Ks.mpr hr,mul_zero]
lemma qX (p:ℕ) (x:TRing) :
 x ∈ qu p ↔ ∃ (r:ARing) (s:Sn),r ∈ je p ∧ x=r /ₒ s:=by
 constructor
 · intro hx
   induction x using Kr with | _ r s =>
   exact ⟨r,s,(jG p r s).mp hx,rfl⟩
 · rintro ⟨r,s,hr,rfl⟩
   exact (jG p r s).mpr hr
lemma jj (p:ℕ) (a:ARing) :
 jh a ∈ qu p ↔ a ∈ je p:=by
 rw [q6,jG]
def jn:Ideal TRing:=qu 1
instance instIsTwoSided_mIdeal:jn.IsTwoSided:=instIsTwoSided_mPowIdeal 1
lemma qv {x:TRing} (hx:x ∉ jn):IsUnit x:=by
 induction x using Kr with | _ r s =>
 have hr:r ∈ Sn:=fun hrn=>hx ((jG 1 r s).mpr hrn)
 exact ⟨⟨r /ₒ s,s.1 /ₒ ⟨r,hr⟩,PG ⟨r,hr⟩ s,
  PG s ⟨r,hr⟩⟩,rfl⟩
lemma Vy:jn ≠ ⊤:=fun h=>by
 have h1:(1:TRing) ∈ jn:=h ▸ trivial
 have h0:(1:ARing) ∈ je 1:=by
  rw [← jj 1 1,map_one];exact h1
 have hε:=(jf 1).mp h0
 rw [map_one] at hε;exact one_ne_zero hε
lemma jw (p:ℕ):jn^p=qu p:=by
 apply le_antisymm
 · induction p with
   | zero =>
    intro x _
    change jC 0 x=0
    obtain ⟨a,ha⟩:=YJ (jC 0 x)
    rw [← ha,Ks]
    exact qj a
   | succ p ih =>
    rw [qs jn p]
    refine p3.mpr fun x hx y hy=>?_
    have hyp:=ih hy
    induction x using Kr with | _ r₁ s₁ =>
    induction y using Kr with | _ r₂ s₂ =>
    have hr1:r₁ ∈ je 1:=(jG 1 r₁ s₁).mp hx
    have hr2:r₂ ∈ je p:=(jG p r₂ s₂).mp hyp
    rw [XR,jG]
    set r':=XT r₁ s₂
    set s':=PE r₁ s₂
    have hEq:s'.1*r₁=r'*s₂.1:=PF r₁ s₂
    have hr' : r' ∈ je 1:=by
     have h0:kA (je 1) (r'*s₂.1)=0:=by
      rw [← hEq];exact Ks.mpr ((je 1).smul_mem s'.1 hr1)
     rw [map_mul] at h0
     have hu:=qM 1 s₂.2
     have h1:kA (je 1) r'=0:=by
      calc
       kA (je 1) r'
        = kA (je 1) r' *
         (hu.unit.val*hu.unit⁻¹.val):=by rw [K2,mul_one]
       _ = (kA (je 1) r'*kA (je 1) s₂.1) *
        hu.unit⁻¹.val:=by rw [hu.unit_spec,mul_assoc]
       _ = 0:=by rw [h0,zero_mul]
     exact Ks.mp h1
    show vF (p+1) (r'*r₂)
    rw [show p+1=1+p by omega]
    exact qy hr' hr2
 · intro x hx
   obtain ⟨r,s,hr,rfl⟩:=(qX p x).mp hx
   rw [jt]
   refine (jn^p).smul_mem ((1:ARing) /ₒ s) ?_
   rw [qz] at hr
   have hmap:∀ (q:ℕ) (a:ARing),a ∈ je 1^q → jh a ∈ jn^q:=fun q=>by
    induction q with
    | zero=>intro a _;rw [Kf,Kj];trivial
    | succ q ihq =>
     intro a ha
     rw [qs (je 1) q] at ha
     rw [qs jn q]
     refine K0 ha ?_ ?_
     · intro u hu v hv
       rw [map_mul]
       exact KE ((jj 1 u).mpr hu) (ihq v hv)
     · intro u v hu hv
       rw [map_add];exact kW _ hu hv
   exact hmap p r hr
lemma w4 :
 jn=kY ({jh bJ,jh (bK 0),
  jh (bK 1),jh (bK 2)}:Set TRing):=by
 apply le_antisymm
 · intro x hx
   obtain ⟨r,s,hr,rfl⟩:=(qX 1 x).mp hx
   have hr' : r ∈ kY ({bJ,bK 0,bK 1,bK 2}:Set ARing):=by
    change r ∈ (je 1:Set ARing) at hr
    rwa [wC] at hr
   rw [jt]
   refine pe _ _ ?_
   refine kP
    (p:=fun y _=>jh y ∈ kY ({jh bJ,jh (bK 0),
     jh (bK 1),jh (bK 2)}:Set TRing)) ?_ ?_ ?_ ?_ hr'
   · intro g hg;simp only [Kw,Kx] at hg
     rcases hg with rfl | rfl | rfl | rfl <;> exact k5 (by simp)
   · simp
   · intro y₁ y₂ _ _ h1 h2;rw [map_add];exact kW _ h1 h2
   · intro c y _ hy;change jh (c*y) ∈ _;rw [map_mul];exact pe _ _ hy
 · rw [XC];intro x hx
   simp only [Kw,Kx] at hx
   rcases hx with rfl | rfl | rfl | rfl
   · change jh bJ ∈ qu 1;rw [jj,jf]
     simp [Jb,bJ,bI,tB]
   · change jh (bK 0) ∈ qu 1;rw [jj,jf]
     simp [Jb,bK,bQ,kl (by decide:(0:Fin 3 → ℤ) ≠ kp 0 1)]
   · change jh (bK 1) ∈ qu 1;rw [jj,jf]
     simp [Jb,bK,bQ,kl (by decide:(0:Fin 3 → ℤ) ≠ kp 1 1)]
   · change jh (bK 2) ∈ qu 1;rw [jj,jf]
     simp [Jb,bK,bQ,kl (by decide:(0:Fin 3 → ℤ) ≠ kp 2 1)]
def tT:TRing:=jh bJ
def yT (j:Fin 3):TRing:=jh (bK j)
def q4 (i:Fin 4):TRing:=jh (zS i)
lemma VT (a:ARing):Jb (zd 0 a)=Jb a:=by
 change ka 0 ((bR a.1).coeff 0).1=ka 0 (a.1.coeff 0).1
 rw [bX,j9,map_zero,zero_mul,sub_zero,one_mul]
lemma zD (c:ℂ) (a:ARing) :
 ka 0 (jd c (a.1.coeff 0)).1=Jb a:=by
 change ka 0 (jl c (a.1.coeff 0).1)=ka 0 (a.1.coeff 0).1
 rw [jk]
lemma JU (i:Fin 4) (a:ARing):Jb (zd i a)=Jb a:=by
 fin_cases i
 · exact VT a
 · change ka 0 ((bR (bW (jy 0) a.1)).coeff 0).1=_
   rw [bX,j9,map_zero,zero_mul,sub_zero,one_mul]
   exact zD (jy 0) a
 · change ka 0 ((bR (bW (jy 1) a.1)).coeff 0).1=_
   rw [bX,j9,map_zero,zero_mul,sub_zero,one_mul]
   exact zD (jy 1) a
 · change ka 0 ((bR (bW (jy 2) a.1)).coeff 0).1=_
   rw [bX,j9,map_zero,zero_mul,sub_zero,one_mul]
   exact zD (jy 2) a
lemma V6 (i:Fin 4) {s:ARing} (hs:s ∈ Sn):zd i s ∈ Sn:=by
 change zd i s ∉ je 1
 rw [jf,JU]
 exact fun h=>hs ((jf s).mpr h)
lemma QJ (i:Fin 4) {s:ARing} (hs:s ∈ Sn):(zd i).symm s ∈ Sn:=by
 change (zd i).symm s ∉ je 1
 rw [jf,← JU i ((zd i).symm s),(zd i).apply_symm_apply]
 exact fun h=>hs ((jf s).mpr h)
def Wa (φ : ARing ≃+* ARing) (h1:∀ s ∈ Sn,φ s ∈ Sn) (h2:∀ s ∈ Sn,φ.symm s ∈ Sn) :
 TRing ≃+* TRing :=
 let toF:TRing →+* TRing :=
  qR (jh.comp φ.toRingHom) fun s=>qv fun hm =>
   h1 s.1 s.2 ((jj 1 _).mp hm)
 let invF:TRing →+* TRing :=
  qR (jh.comp φ.symm.toRingHom) fun s=>qv fun hm =>
   h2 s.1 s.2 ((jj 1 _).mp hm)
 { toFun:=toF
   invFun:=invF
   left_inv:=fun x=>congr_fun (congr_arg DFunLike.coe (vy (g₁:=invF.comp toF)
    (g₂:=pu TRing) fun a=>by
     change invF (toF (jh a))=jh a
     rw [jU];change invF (jh (φ a))=jh a
     rw [jU];simp)) x
   right_inv:=fun x=>congr_fun (congr_arg DFunLike.coe (vy (g₁:=toF.comp invF)
    (g₂:=pu TRing) fun a=>by
     change toF (invF (jh a))=jh a
     rw [jU];change toF (jh (φ.symm a))=jh a
     rw [jU];simp)) x
   map_mul':=toF.map_mul'
   map_add':=toF.map_add'}
lemma QW (φ : ARing ≃+* ARing) (h1:∀ s ∈ Sn,φ s ∈ Sn) (h2:∀ s ∈ Sn,φ.symm s ∈ Sn)
 (a:ARing):Wa φ h1 h2 (jh a)=jh (φ a) :=
 jU _ _ a
def qF (i:Fin 4):TRing ≃+* TRing :=
 Wa (zd i) (fun _ h=>V6 i h) (fun _ h=>QJ i h)
lemma ws (i:Fin 4) (a:ARing):qF i (jh a)=jh (zd i a) :=
 QW _ _ _ a
lemma wg (i:Fin 4) (a:ARing):(qF i).symm (jh a)=jh ((zd i).symm a) :=
 jU _ _ a
lemma z1 (x:TRing) (i:Fin 4):x*q4 i=q4 i*qF i x:=by
 induction x using Kr with | _ r s =>
 have hsq:q4 i*qF i (jh s.1)=jh s.1*q4 i:=by
  rw [ws];change jh (zS i)*jh (zd i s.1)=jh s.1*jh (zS i)
  rw [← map_mul,← map_mul,zi]
 have hrq:jh r*q4 i=q4 i*qF i (jh r):=by
  rw [ws];change jh r*jh (zS i)=jh (zS i)*jh (zd i r)
  rw [← map_mul,← map_mul,zi]
 have hinv_comm:((1:ARing) /ₒ s)*q4 i=q4 i*qF i ((1:ARing) /ₒ s):=by
  have hL:jh s.1*(((1:ARing) /ₒ s)*q4 i)=q4 i:=by
   rw [← mul_assoc,j8,one_mul]
  have hR:jh s.1*(q4 i*qF i ((1:ARing) /ₒ s))=q4 i:=by
   rw [← mul_assoc,← hsq,mul_assoc,← map_mul (qF i),j8,map_one,mul_one]
  haveI:=vL
  exact mul_left_cancel₀ (fun hz=>qp s.2 (vc (by simpa using hz)))
   (hL.trans hR.symm)
 rw [jt,mul_assoc,hrq,← mul_assoc,hinv_comm,mul_assoc,← map_mul (qF i)]
lemma QN (i:Fin 4) {x:TRing} (hx:x ∈ jn):qF i x ∈ jn:=by
 obtain ⟨r,s,hr,rfl⟩:=(qX 1 x).mp hx
 rw [jt,map_mul,ws]
 exact jn.smul_mem _ ((jj 1 _).mpr ((jf _).mpr
  (by rw [JU,(jf r).mp hr])))
lemma wr (i:Fin 4) {x:TRing} (hx:x ∈ jn):(qF i).symm x ∈ jn:=by
 obtain ⟨r,s,hr,rfl⟩:=(qX 1 x).mp hx
 rw [jt,map_mul,wg]
 exact jn.smul_mem _ ((jj 1 _).mpr ((jf _).mpr
  (by rw [← JU i ((zd i).symm r),(zd i).apply_symm_apply,(jf r).mp hr])))
lemma Jy (i:Fin 4) (p:ℕ) {x:TRing} (hx:x ∈ jn^p) :
 qF i x ∈ jn^p:=by
 induction p generalizing x with
 | zero=>rw [Kf,Kj];trivial
 | succ p ih =>
  rw [qs jn p] at hx ⊢
  refine K0 hx ?_ ?_
  · intro u hu v hv;rw [map_mul];exact KE (QN i hu) (ih hv)
  · intro u v hu hv;rw [map_add];exact kW _ hu hv
lemma vJ (a b:ℕ):jn^(a+b)=jn^a*jn^b:=by
 induction b with
 | zero=>rw [XB,Kf,Kj,XD]
 | succ b ih =>
  rw [show a+(b+1)=(a+b)+1 by omega,vM jn (a+b),ih,
   mul_assoc,← vM jn b]
lemma qN (p:ℕ) {x:TRing} (hx:x ∈ jn^p) (y:TRing) :
 x*y ∈ jn^p:=by
 rw [jw] at hx ⊢
 change jC p (x*y)=0
 rw [map_mul,show jC p x=0 from hx,zero_mul]
private lemma JA (a:TRing) :
 kg*kf a=kf a*kg:=by
 ext k;cases k with
 | zero=>simp [XE,Pw]
 | succ k=>simp [XF,Px,pL]
private lemma zc (p:ℕ) (a:TRing) :
 kg^p*kf a=kf a*kg^p:=by
 induction p with
 | zero=>simp
 | succ p ih=>rw [pow_succ,mul_assoc,JA,← mul_assoc,ih,mul_assoc]
def WC:Subring (Polynomial TRing) where
 carrier:={f | ∀ p:ℕ,f.coeff p ∈ jn^p}
 zero_mem':=fun p=>by simp
 one_mem':=fun p=>by
  cases p with
  | zero=>rw [XO,Kf,Kj];trivial
  | succ k=>simp [xp]
 add_mem':=fun {f g} hf hg p=>by rw [pI];exact (jn^p).add_mem (hf p) (hg p)
 neg_mem':=fun {f} hf p=>by rw [xq];exact (jn^p).neg_mem (hf p)
 mul_mem':=fun {f g} hf hg p=>by
  rw [pJ]
  refine (jn^p).sum_mem fun q hq=>?_
  have hsum:=kt.mp hq
  rw [← hsum,vJ]
  exact KE (hf q.1) (hg q.2)
def jH (k:ℕ):Subring (Polynomial TRing) :=
 KX
  ((Kp (kf:TRing → Polynomial TRing)) ∪
   {p | ∃ j:Fin 4,j.1 < k ∧ p=kf (q4 j)*kg})
lemma J4:WC=jH 4:=by
 apply le_antisymm
 · intro f hf
   have hterm:∀ (p:ℕ) (x:TRing),x ∈ jn^p → kf x*kg^p ∈ jH 4:=by
    intro p
    induction p with
    | zero =>
     intro x _;simp only [pow_zero,mul_one]
     exact kJ (Or.inl ⟨x,rfl⟩)
    | succ p ih =>
     intro x hx
     rw [vM jn p] at hx
     refine K0 hx ?_ ?_
     · intro u hu v hv
       rw [w4] at hv
       refine kP
        (p:=fun y _=>∀ u' ∈ jn^p,kf (u'*y)*kg^(p+1) ∈ jH 4)
        ?_ ?_ ?_ ?_ hv u hu
       · intro g hg u' hu'
         have hgS:kf g*kg ∈ jH 4:=by
          simp only [Kw,Kx] at hg
          rcases hg with rfl | rfl | rfl | rfl
          · exact kJ (Or.inr ⟨0,by decide,rfl⟩)
          · exact kJ (Or.inr ⟨1,by decide,rfl⟩)
          · exact kJ (Or.inr ⟨2,by decide,rfl⟩)
          · exact kJ (Or.inr ⟨3,by decide,rfl⟩)
         have hfac:kf (u'*g)*kg^(p+1) =
          (kf u'*kg^p)*(kf g*kg):=by
          rw [pow_succ,map_mul]
          have hcomm:kg^p*kf g=kf g*kg^p :=
           zc p g
          calc
           kf u'*kf g*(kg^p*kg)
            = kf u'*(kf g*kg^p)*kg:=by
             rw [← mul_assoc,← mul_assoc]
           _ = kf u'*(kg^p*kf g)*kg:=by rw [← hcomm]
           _ = kf u'*kg^p*(kf g*kg):=by
            simp only [mul_assoc]
         rw [hfac];exact (jH 4).mul_mem (ih u' hu') hgS
       · intro _ _;simp
       · intro y₁ y₂ _ _ h1 h2 u' hu'
         simpa [mul_add,map_add,add_mul] using (jH 4).add_mem (h1 u' hu') (h2 u' hu')
       · intro r y _ hy1 u' hu'
         change kf (u'*(r*y))*kg^(p+1) ∈ jH 4
         rw [← mul_assoc];exact hy1 (u'*r) (qN p hu' r)
     · intro u v hu hv;simpa [map_add,add_mul] using (jH 4).add_mem hu hv
   rw [f.as_sum_range_C_mul_X_pow]
   exact (jH 4).sum_mem fun p _=>hterm p (f.coeff p) (hf p)
 · dsimp only [jH];rw [KY]
   rintro x (⟨a,rfl⟩ | ⟨j,_,rfl⟩)
   · intro p;cases p with
     | zero=>rw [Py,Kf,Kj];trivial
     | succ k=>simp [pL]
   · intro p;cases p with
     | zero=>simp [Pw]
     | succ k =>
      rw [Px]
      cases k with
      | zero =>
       rw [Py,Kd,w4]
       fin_cases j <;> exact k5 (by simp [q4,zS])
      | succ m=>simp [pL]
def qC (φ : TRing ≃+* TRing):Polynomial TRing ≃+* Polynomial TRing where
 toFun:=pg φ.toRingHom
 invFun:=pg φ.symm.toRingHom
 left_inv f:=by
  rw [Pz]
  rw [show φ.symm.toRingHom.comp φ.toRingHom=pu TRing by ext x;simp,PA]
 right_inv f:=by
  rw [Pz]
  rw [show φ.toRingHom.comp φ.symm.toRingHom=pu TRing by ext x;simp,PA]
 map_mul' _ _:=XG _
 map_add' _ _:=PB _
lemma wB (i j:Fin 4) :
 ∃ (u v:Bˣ),
  qF i (q4 j)=jh ⟨bI u.val,bL _⟩*q4 j ∧
  (qF i).symm (q4 j)=jh ⟨bI v.val,bL _⟩*q4 j:=by
 obtain ⟨u,v,hu,hv⟩:=v6 i j
 exact ⟨u,v,
  by rw [q4,ws,hu,map_mul],
  by rw [q4,wg,hv,map_mul]⟩
private lemma w7 {R:Type*} [Ring R] [IsNoetherianRing R]
 [IsNoetherianRing Rᵐᵒᵖ] (S:Subring (Polynomial R))
 (hS:S=(kf:R →+* Polynomial R).range) :
 IsNoetherianRing S ∧ IsNoetherianRing Sᵐᵒᵖ:=by
 let e:R ≃+* S :=
  RingEquiv.ofBijective
   (Polynomial.C.codRestrict S fun a=>by rw [hS];exact ⟨a,rfl⟩)
   ⟨fun _ _ h=>XJ (congr_arg ky h),fun ⟨p,hp⟩=>by
    rw [hS] at hp;obtain ⟨a,rfl⟩:=hp;exact ⟨a,rfl⟩⟩
 exact ⟨isNoetherianRing_of_ringEquiv R e,isNoetherianRing_of_ringEquiv Rᵐᵒᵖ e.op⟩
set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 80000 in
lemma Qk:IsNoetherianRing WC:=by
 haveI:=j4.1
 haveI:=j4.2
 have h0:IsNoetherianRing (jH 0) ∧ IsNoetherianRing (jH 0)ᵐᵒᵖ:=by
  have hstep0:jH 0=(kf:TRing →+* Polynomial TRing).range:=by
   simp only [jH,K6,false_and,exists_false,Set.ofPred_false,XI]
   apply le_antisymm
   · rw [KY];rintro _ ⟨a,rfl⟩;exact ⟨a,rfl⟩
   · rintro _ ⟨a,rfl⟩;exact kJ ⟨a,rfl⟩
  exact w7 (jH 0) hstep0
 have hstep:∀ (k:Fin 4),
  (IsNoetherianRing (jH k.1) ∧ IsNoetherianRing (jH k.1)ᵐᵒᵖ) →
  (IsNoetherianRing (jH (k.1+1)) ∧ IsNoetherianRing (jH (k.1+1))ᵐᵒᵖ):=by
  rintro k ⟨hL,hR⟩
  have hpres:∀ (ψ : TRing ≃+* TRing),
   (∀ j:Fin 4,∃ u:Bˣ,ψ (q4 j)=jh ⟨bI u.val,bL _⟩*q4 j) →
   ∀ p ∈ jH k.1,qC ψ p ∈ jH k.1:=fun ψ hq p hp=>by
   refine Pu (p:=fun x _=>qC ψ x ∈ jH k.1)
    ?_ ?_ ?_ ?_ ?_ ?_ hp
   · rintro x (⟨a,rfl⟩ | ⟨j,hj,rfl⟩)
     · exact kJ (Or.inl ⟨ψ a,by simp [qC]⟩)
     · obtain ⟨u,hu⟩:=hq j
       have hmap:qC ψ (kf (q4 j)*kg) =
        kf (jh ⟨bI u.val,bL _⟩) *
         (kf (q4 j)*kg):=by
        simp [qC,hu,mul_assoc]
       rw [hmap]
       exact pt _ (kJ (Or.inl ⟨_,rfl⟩))
        (kJ (Or.inr ⟨j,hj,rfl⟩))
   · simp
   · simp
   · intro _ _ _ _ ha hb;rw [map_add];exact xr _ ha hb
   · intro _ _ ha;rw [map_neg];exact xs _ ha
   · intro _ _ _ _ ha hb;rw [map_mul];exact pt _ ha hb
  have hpres1:=hpres (qF k) fun j=>let ⟨u,_,hu,_⟩:=wB k j;⟨u,hu⟩
  have hpres2:=hpres (qF k).symm fun j=>let ⟨_,v,_,hv⟩:=wB k j;⟨v,hv⟩
  let φ : jH k.1 ≃+* jH k.1 :=
   { toFun:=fun p=>⟨qC (qF k).symm p.1,hpres2 p.1 p.2⟩
     invFun:=fun p=>⟨qC (qF k) p.1,hpres1 p.1 p.2⟩
     left_inv:=fun p=>kb ((qC (qF k)).right_inv p.1)
     right_inv:=fun p=>kb ((qC (qF k)).left_inv p.1)
     map_mul':=fun _ _=>kb (map_mul _ _ _)
     map_add':=fun _ _=>kb (map_add _ _ _)}
  have hcomm:∀ s:jH k.1,
   (kf (q4 k)*kg)*s.1 =
    (φ s).1*(kf (q4 k)*kg):=fun s=>by
   have hcomm_p:∀ p:Polynomial TRing,
    (kf (q4 k)*kg)*p =
     pg (qF k).symm.toRingHom p*(kf (q4 k)*kg):=by
    intro p
    induction p using XK with
    | add p q ihp ihq=>rw [mul_add,ihp,ihq,PB,add_mul]
    | monomial n a =>
     rw [XL,← PC,
      ← PC]
     have hq:q4 k*a=(qF k).symm a*q4 k:=by
      have:=z1 ((qF k).symm a) k
      rw [(qF k).apply_symm_apply] at this;exact this.symm
     have hX1:=JA a
     have hX2:=zc n (q4 k)
     calc
      (kf (q4 k)*kg)*(kf a*kg^n)
       = kf (q4 k)*(kg*kf a)*kg^n:=by
        rw [mul_assoc,mul_assoc,← mul_assoc kg]
      _ = kf (q4 k)*kf a*(kg*kg^n):=by
       rw [hX1,← mul_assoc,mul_assoc]
      _ = kf ((qF k).symm a)*(kf (q4 k)*kg^n)*kg:=by
       rw [← map_mul,hq,map_mul,
        show kg*kg^n=kg^n*kg by
         rw [← pow_succ',← pow_succ],
        mul_assoc,mul_assoc,← mul_assoc (kf (q4 k))]
      _ = kf ((qF k).symm a)*(kg^n*kf (q4 k))*kg:=by
       rw [hX2]
      _ = (kf ((qF k).symm a)*kg^n)*(kf (q4 k)*kg):=by
       simp only [mul_assoc]
   exact hcomm_p s.1
  have hres:=Bn (jH k.1) φ (kf (q4 k)*kg) hcomm hL hR
  have heq:jH (k.1+1) =
   KX ((jH k.1:Set (Polynomial TRing)) ∪ {kf (q4 k)*kg}):=by
   apply le_antisymm
   · dsimp only [jH];rw [KY]
     rintro x (⟨a,rfl⟩ | ⟨j,hj,rfl⟩)
     · exact kJ (Or.inl (kJ (Or.inl ⟨a,rfl⟩)))
     · by_cases hjk:j=k
       · subst hjk;exact kJ (Or.inr rfl)
       · exact kJ (Or.inl (kJ (Or.inr ⟨j,by omega,rfl⟩)))
   · dsimp only [jH];rw [KY]
     rintro x (hx | rfl)
     · refine XM ?_ hx
       rintro y (hy | ⟨j,hj,rfl⟩)
       · exact Or.inl hy
       · exact Or.inr ⟨j,by omega,rfl⟩
     · exact kJ (Or.inr ⟨k,po _,rfl⟩)
  rw [heq];exact hres
 have h4:=hstep 3 (hstep 2 (hstep 1 (hstep 0 h0)))
 rw [J4];exact h4.1
lemma Jf {r:ℕ} (N:Submodule TRing (Fin r → TRing)) :
 ∃ m:ℕ,∀ k:ℕ,∀ v:Fin r → TRing,v ∈ N → (∀ i:Fin r,v i ∈ jn^(m+k)) →
  v ∈ (jn^k) • N :=
 vH jn WC (fun _=>Iff.rfl) Qk N
lemma JD {M:Type*} [AddCommGroup M] [Module TRing M] (P:Submodule TRing M)
 (hfg:P.FG) (hle:P ≤ jn • P):P=⊥:=by
 classical
 obtain ⟨G,hG⟩:=hfg
 have hkill:∀ (S:Finset M),kC TRing (S:Set M) ≤ jn • kC TRing (S:Set M) →
  kC TRing (S:Set M)=⊥:=fun S=>by
  induction S using kz with
  | empty=>intro _;simp
  | @insert g s hg ih =>
   intro hsub
   have hg_mem:g ∈ jn • kC TRing ((insert g s:Finset M):Set M) :=
    hsub (kQ (by simp))
   have hdecomp:∀ w ∈ jn • kC TRing ((insert g s:Finset M):Set M),
    ∃ h ∈ jn,∃ y ∈ jn • kC TRing (s:Set M),w=h • g+y:=fun w hw=>by
    refine ph hw ?_ ?_
    · intro c hc v hv
      rw [XU,Submodule.mem_span_insert] at hv
      obtain ⟨a,z,hz,rfl⟩:=hv
      exact ⟨c*a,by
       have h1:jn^1=jn:=Kd jn
       rw [← h1]
       exact qN 1 (by rwa [h1]) a,c • z,
       pf hc hz,by rw [smul_add,mul_smul]⟩
    · rintro _ _ ⟨h1,hh1,y1,hy1,rfl⟩ ⟨h2,hh2,y2,hy2,rfl⟩
      exact ⟨h1+h2,jn.add_mem hh1 hh2,y1+y2,kW _ hy1 hy2,
       by rw [add_smul];abel⟩
   obtain ⟨h,hh,y,hy,hgeq⟩:=hdecomp g hg_mem
   have hunit:IsUnit (1 - h):=qv fun h1h=>by
    have h1:(1:TRing) ∈ jn:=by
     have:=jn.add_mem h1h hh;simpa using this
    exact Vy (eq_top_iff.mpr fun z _=>by simpa using jn.smul_mem z h1)
   obtain ⟨u,hu⟩:=hunit
   have hgs:g ∈ jn • kC TRing (s:Set M):=by
    have h1:(1 - h) • g=y:=by rw [sub_smul,one_smul];nth_rw 1 [hgeq];exact add_sub_cancel_left _ _
    have h2:g=u.inv • y:=by rw [← h1,← mul_smul,← hu,u.inv_val,one_smul]
    rw [h2];exact k9 _ _ hy
   have hgs' : g ∈ kC TRing (s:Set M) :=
    ph hgs (fun c _ v hv=>k9 _ c hv)
     (fun _ _ hu hv=>kW _ hu hv)
   have hs_eq:kC TRing ((insert g s:Finset M):Set M)=kC TRing (s:Set M) :=
    le_antisymm (by
     rw [XU,Submodule.span_insert,sup_le_iff]
     exact ⟨Pt.mpr (Set.singleton_subset_iff.mpr hgs'),le_rfl⟩)
     (xe (xv.mpr (XV g s)))
   rw [hs_eq] at hsub ⊢
   exact ih hsub
 rw [← hG] at hle ⊢
 exact hkill G hle
lemma vD {r:ℕ} (N:Submodule TRing (Fin r → TRing)) :
 (⨅ k:ℕ,(N ⊔ (jn^k) • (⊤ : Submodule TRing (Fin r → TRing))))=N:=by
 haveI:=j4.1
 let P:Submodule TRing (Fin r → TRing) :=
  ⨅ k:ℕ,(N ⊔ (jn^k) • (⊤ : Submodule TRing (Fin r → TRing)))
 have hNP:N ≤ P:=le_iInf fun _=>le_sup_left
 apply le_antisymm _ hNP
 obtain ⟨m,hm⟩:=Jf P
 have hPle:P ≤ N ⊔ jn • P:=fun p hp=>by
  have hpm:p ∈ N ⊔ (jn^(m+1)) • (⊤ : Submodule TRing (Fin r → TRing)) :=
   (iInf_le (fun k=>N ⊔ (jn^k) • (⊤ : Submodule TRing (Fin r → TRing))) (m+1)) hp
  obtain ⟨n,hn,x,hx,rfl⟩:=xw.mp hpm
  have hxP:x ∈ P:=by
   have:x=(n+x) - n:=by abel
   rw [this];exact P.sub_mem hp (hNP hn)
  have hxi:∀ i:Fin r,x i ∈ jn^(m+1):=fun i=>by
   refine ph hx ?_ ?_
   · intro c hc v _;exact qN (m+1) hc (v i)
   · intro u v hu hv;exact (jn^(m+1)).add_mem hu hv
  have hx_mP:x ∈ (jn^1) • P:=hm 1 x hxP hxi
  rw [Kd] at hx_mP
  exact Submodule.add_mem_sup hn hx_mP
 let Q:Submodule TRing ((Fin r → TRing) ⧸ N):=P.map N.mkQ
 have hQfg:Q.FG:=((inferInstance:IsNoetherian TRing (Fin r → TRing)).noetherian P).map N.mkQ
 have hQle:Q ≤ jn • Q:=by
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨n,hn,x,hx,rfl⟩:=xw.mp (hPle hp)
  rw [map_add,show N.mkQ n=0 from (kK N).mpr hn,zero_add]
  refine ph hx ?_ ?_
  · intro c hc v hv;rw [map_smul];exact pf hc ⟨v,hv,rfl⟩
  · intro u v hu hv;rw [map_add];exact kW _ hu hv
 have hQbot:Q=⊥:=JD Q hQfg hQle
 intro p hp
 have:N.mkQ p ∈ Q:=⟨p,hp,rfl⟩
 rw [hQbot,pc] at this
 exact (kK N).mp this
def qq (d:ℕ) (ν : Fin 3 → ℤ):Fin 4 →₀ ℕ :=
 ke 0 d+ke 1 (ν 0).toNat +
 ke 2 (ν 1).toNat+ke 3 (ν 2).toNat
lemma jW (d:ℕ) (ν : Fin 3 → ℤ):qq d ν 0=d:=by
 simp [qq]
lemma jo (d:ℕ) (ν : Fin 3 → ℤ) (j:Fin 3):qq d ν j.succ=(ν j).toNat:=by
 fin_cases j <;> simp [qq]
lemma wP {d₁ d₂ : ℕ} {ν₁ ν₂ : Fin 3 → ℤ}
 (h₁ : ∀ j,0 ≤ ν₁ j) (h₂ : ∀ j,0 ≤ ν₂ j) (heq:qq d₁ ν₁=qq d₂ ν₂) :
 d₁=d₂ ∧ ν₁=ν₂:=by
 constructor
 · have:=congr_arg (· 0) heq;simpa [jW] using this
 · ext j
   have:=congr_arg (· j.succ) heq
   simp only [jo] at this
   have:=h₁ j;have:=h₂ j;omega
def qJ (d:ℕ) (a:ARing):MvPolynomial (Fin 4) ℂ :=
 ∑ ν ∈ a.1.coeff.support,
  if bH ν ≤ d then
   pj (qq (d - bH ν) ν)
    (ka d (a.1.coeff ν).1)
  else 0
lemma jS (d:ℕ) (a:ARing) (e:Fin 4 →₀ ℕ) :
 k3 e (qJ d a) =
  if e 0+(e 1+e 2+e 3)=d then
   ka d (a.1.coeff (fun j:Fin 3=>(e j.succ:ℤ))).1
  else 0:=by
 unfold qJ
 rw [xx]
 let ν₀ : Fin 3 → ℤ:=fun j=>(e j.succ:ℤ)
 by_cases hdeg:e 0+(e 1+e 2+e 3)=d
 · rw [if_pos hdeg]
   by_cases hν : ν₀ ∈ a.1.coeff.support
   · rw [kx ν₀]
     · have hns:bH ν₀=e 1+e 2+e 3:=by simp [bH,ν₀]
       rw [if_pos (by omega),pw,if_pos]
       ext i;fin_cases i
       · simp [jW];omega
       · rw [show (⟨1,by omega⟩:Fin 4)=(0:Fin 3).succ from rfl,jo];simp [ν₀]
       · rw [show (⟨2,by omega⟩:Fin 4)=(1:Fin 3).succ from rfl,jo];simp [ν₀]
       · rw [show (⟨3,by omega⟩:Fin 4)=(2:Fin 3).succ from rfl,jo];simp [ν₀]
     · intro ν hν' hne
       split_ifs with hle
       · rw [pw,if_neg]
         intro heq;apply hne;ext j
         have:=congr_arg (· j.succ) heq
         simp only [jo] at this
         have:=(a.2 ν hν').1 j
         change ν j=(e j.succ:ℤ);omega
       · simp
     · intro h;exact absurd hν h
   · rw [kI.mp hν]
     change _ = ka d (0:PowerSeries ℂ)
     rw [map_zero]
     exact kw fun ν hν'=>by
      split_ifs with hle
      · rw [pw,if_neg]
        intro heq;apply hν
        have hνeq : ν=ν₀:=by
         ext j;have:=congr_arg (· j.succ) heq
         simp only [jo] at this
         have:=(a.2 ν hν').1 j
         change ν j=(e j.succ:ℤ);omega
        rwa [← hνeq]
      · simp
 · rw [if_neg hdeg]
   exact kw fun ν hν'=>by
    split_ifs with hle
    · rw [pw,if_neg]
      intro heq;apply hdeg
      have h0' : d - bH ν=e 0:=by simpa only [jW] using congr_arg (· 0) heq
      have h1' : (ν 0).toNat=e 1:=by
       have:=congr_arg (· (0:Fin 3).succ) heq;rwa [jo] at this
      have h2' : (ν 1).toNat=e 2:=by
       have:=congr_arg (· (1:Fin 3).succ) heq;rwa [jo] at this
      have h3' : (ν 2).toNat=e 3:=by
       have:=congr_arg (· (2:Fin 3).succ) heq;rwa [jo] at this
      simp only [bH] at hle h0';omega
    · simp
lemma Jp (d:ℕ) (a:ARing):(qJ d a).IsHomogeneous d:=by
 intro e he
 rw [jS] at he
 split_ifs at he with hdeg
 · simp only [pk,p4,smul_eq_mul,mul_one]
   change ∑ i ∈ e.support,e i=d
   rw [Km (PK _) (fun i _ hi=>kI.mp hi)]
   rw [PL];omega
 · exact absurd rfl he
lemma Vn (d:ℕ) (a b:ARing):qJ d (a+b)=qJ d a+qJ d b:=by
 ext e;simp only [xy,jS]
 split_ifs <;> simp [bT]
lemma Vm (d:ℕ) (a b:ARing):qJ d (a - b)=qJ d a - qJ d b:=by
 ext e;simp only [YP,jS]
 split_ifs <;> simp [sub_eq_add_neg,bT]
lemma vk (d:ℕ) {a:ARing} (ha:a ∈ je d) :
 qJ d a=0 ↔ a ∈ je (d+1):=by
 constructor
 · intro h0 ν hν
   by_cases hle:bH ν ≤ d
   · rw [max_eq_left (by omega:bH ν ≤ d+1)]
     refine (bY (d+1) _).mpr fun m hm=>?_
     by_cases hlt:m < d
     · have hd:=ha ν hν
       rw [max_eq_left hle] at hd
       exact (bY d _).mp hd m hlt
     · have hmeq:m=d:=by omega
       rw [hmeq]
       have hc:=congr_arg (k3 (qq (d - bH ν) ν)) h0
       simp only [jS,map_zero,jW,
        show (1:Fin 4)=(0:Fin 3).succ from rfl,
        show (2:Fin 4)=(1:Fin 3).succ from rfl,
        show (3:Fin 4)=(2:Fin 3).succ from rfl,jo] at hc
       have hnn:=(a.2 ν hν).1
       have hsum_eq:d - bH ν+((ν 0).toNat+(ν 1).toNat+(ν 2).toNat)=d:=by
        simp only [bH] at hle ⊢;omega
       rw [if_pos hsum_eq] at hc
       have hνeq:(fun j:Fin 3=>((ν j).toNat:ℤ))=ν:=funext fun j=>by have:=hnn j;omega
       rwa [hνeq] at hc
   · rw [max_eq_right (by omega:d+1 ≤ bH ν)]
     exact (a.2 ν hν).2
 · intro ha1;ext e;rw [xz,jS]
   split_ifs with hdeg
   · let ν : Fin 3 → ℤ:=fun j=>(e j.succ:ℤ)
     by_cases hν : ν ∈ a.1.coeff.support
     · have hd:=ha1 ν hν
       have hns:bH ν=e 1+e 2+e 3:=by simp [bH,ν]
       rw [max_eq_left (by omega:bH ν ≤ d+1)] at hd
       exact (bY (d+1) _).mp hd d (by omega)
     · rw [kI.mp hν];change ka d (0:PowerSeries ℂ)=0;exact map_zero _
   · rfl
lemma zo (c:ℂ) (d:ℕ) {b:B} (hb:tB^d ∣ b) :
 ka d (jd c b).1=ka d b.1:=by
 obtain ⟨q,rfl⟩:=hb
 have h1:jd c (tB^d*q)=(jd c tB)^d*jd c q:=by
  rw [map_mul,map_pow]
 have hcoeff_pow:∀ (k:ℕ) (f:B),ka k (tB^k*f).1=ka 0 f.1:=by
  intro k f;change ka k (kj^k*f.1)=_
  rw [KH,if_pos le_rfl,pa]
 have hfac:jd c tB=tB*(jc c).unit⁻¹.val :=
  b0 c
 rw [h1,hfac,mul_pow,mul_assoc,hcoeff_pow,hcoeff_pow]
 change ka 0 (((jc c).unit⁻¹.val.1)^d*(jd c q).1) =
  ka 0 q.1
 rw [k6,show kh (0:ℕ)={(0,0)} by decide,pd]
 have hu0:ka 0 ((jc c).unit⁻¹.val).1=1:=by
  have hm:ka 0 ((1 - algebraMap ℂ B c*tB).1*(jc c).unit⁻¹.val.1)=1:=by
   have:=(jc c).unit.val_inv
   rw [(jc c).unit_spec] at this
   have:=congr_arg (fun z:B=>ka 0 z.1) this
   change ka 0 ((1 - algebraMap ℂ B c*tB).1*(jc c).unit⁻¹.val.1) =
    ka 0 (1:PowerSeries ℂ) at this
   rwa [xB] at this
  rw [k6,show kh (0:ℕ)={(0,0)} by decide,pd] at hm
  have h10:ka 0 (1 - algebraMap ℂ B c*tB).1=1:=by
   change ka 0 (1 - ku c*kj)=1;simp
  rw [h10,one_mul] at hm;exact hm
 have hpow0:∀ k:ℕ,ka 0 (((jc c).unit⁻¹.val.1)^k)=1:=fun k=>by
  induction k with
  | zero=>simp
  | succ k ih =>
   rw [pow_succ,k6,show kh (0:ℕ)={(0,0)} by decide,
    pd,ih,hu0,mul_one]
 rw [hpow0 d,one_mul]
 exact jk c q.1
lemma Wj {d₁ d₂ : ℕ} {a₁ a₂ : ARing} (h₁ : a₁ ∈ je d₁) (h₂ : a₂ ∈ je d₂) :
 qJ (d₁+d₂) (a₁*a₂)=qJ d₁ a₁*qJ d₂ a₂:=by
 ext e
 rw [jS,YQ]
 by_cases hdeg:e 0+(e 1+e 2+e 3)=d₁+d₂
 · rw [if_pos hdeg]
   let ν₀ : Fin 3 → ℤ:=fun j=>(e j.succ:ℤ)
   have hsum:(a₁.1*a₂.1).coeff ν₀ =
    ∑ ν ∈ a₁.1.coeff.support,∑ μ ∈ a₂.1.coeff.support,
     (ke (ν+μ) (jd (cOf μ) (a₁.1.coeff ν)*a₂.1.coeff μ)) ν₀:=by
    simp [b9,Ki]
   rw [show ka (d₁+d₂) ((a₁*a₂).1.coeff ν₀).1 =
    ka (d₁+d₂) ((a₁.1*a₂.1).coeff ν₀).1 from rfl,hsum]
   have hcoe_sum:∀ (s:Finset (Fin 3 → ℤ)) (F:(Fin 3 → ℤ) → B),
    ka (d₁+d₂) (∑ x ∈ s,F x).1=∑ x ∈ s,ka (d₁+d₂) (F x).1 :=
    fun s F=>by
     induction s using kz with
     | empty=>simp
     | insert a s ha ih =>
      rw [km ha,km ha]
      change ka (d₁+d₂) ((F a).1+(∑ x ∈ s,F x).1)=_
      rw [map_add,ih]
   rw [hcoe_sum]
   have hL:(∑ ν ∈ a₁.1.coeff.support,ka (d₁+d₂)
    (∑ μ ∈ a₂.1.coeff.support,
     (ke (ν+μ) (jd (cOf μ) (a₁.1.coeff ν)*a₂.1.coeff μ)) ν₀).1) =
    ∑ ν ∈ a₁.1.coeff.support,∑ μ ∈ a₂.1.coeff.support,
     if ν+μ=ν₀ ∧ bH ν ≤ d₁ ∧ bH μ ≤ d₂ then
      ka d₁ (a₁.1.coeff ν).1*ka d₂ (a₂.1.coeff μ).1
     else 0:=by
    refine kd rfl fun ν hν=>?_
    rw [hcoe_sum]
    refine kd rfl fun μ hμ=>?_
    by_cases heq : ν+μ=ν₀
    · rw [← heq,kT]
      by_cases hle:bH ν ≤ d₁ ∧ bH μ ≤ d₂
      · rw [if_pos ⟨rfl,hle⟩]
        have hd1:=(pow_dvd_pow tB (le_max_left d₁ (bH ν))).trans (h₁ ν hν)
        have hd2:=(pow_dvd_pow tB (le_max_left d₂ (bH μ))).trans (h₂ μ hμ)
        have hσ:=b7 (cOf μ) d₁ _ hd1
        obtain ⟨q₁,hq₁⟩:=hσ
        obtain ⟨q₂,hq₂⟩:=hd2
        have hmul:ka (d₁+d₂) (jd (cOf μ) (a₁.1.coeff ν)*a₂.1.coeff μ).1 =
         ka 0 q₁.1*ka 0 q₂.1:=by
         rw [hq₁,hq₂]
         change ka (d₁+d₂) (kj^d₁*q₁.1*(kj^d₂*q₂.1))=_
         rw [show kj^d₁*q₁.1*(kj^d₂*q₂.1) =
          kj^(d₁+d₂)*(q₁.1*q₂.1) by rw [pow_add];ring]
         rw [KH,if_pos le_rfl,pa,k6,
          show kh (0:ℕ)={(0,0)} by decide,pd]
        have hc1:ka d₁ (jd (cOf μ) (a₁.1.coeff ν)).1=ka 0 q₁.1:=by
         rw [hq₁];change ka d₁ (kj^d₁*q₁.1)=_
         rw [KH,if_pos le_rfl,pa]
        have hc2:ka d₂ (a₂.1.coeff μ).1=ka 0 q₂.1:=by
         rw [hq₂];change ka d₂ (kj^d₂*q₂.1)=_
         rw [KH,if_pos le_rfl,pa]
        rw [hmul,← hc1,← hc2,zo (cOf μ) d₁ hd1]
      · rw [if_neg (by tauto)]
        have hns:=Ba (a₁.2 ν hν).1 (a₂.2 μ hμ).1
        have hns0:bH ν₀=e 1+e 2+e 3:=by simp [bH,ν₀]
        have hlt:d₁+d₂ < max d₁ (bH ν)+max d₂ (bH μ):=by omega
        have hd:=Be (b7 (cOf μ) _ _ (h₁ ν hν)) (h₂ μ hμ)
        exact (bY _ _).mp hd (d₁+d₂) hlt
    · rw [if_neg (by tauto),kl (Ne.symm heq)];simp
   rw [hL]
   have hR:(∑ p ∈ kh e,
    k3 p.1 (qJ d₁ a₁)*k3 p.2 (qJ d₂ a₂)) =
    ∑ ν ∈ a₁.1.coeff.support,∑ μ ∈ a₂.1.coeff.support,
     if ν+μ=ν₀ ∧ bH ν ≤ d₁ ∧ bH μ ≤ d₂ then
      ka d₁ (a₁.1.coeff ν).1*ka d₂ (a₂.1.coeff μ).1
     else 0:=by
    let S:=(a₁.1.coeff.support ×ˢ a₂.1.coeff.support).filter
     (fun nm=>nm.1+nm.2=ν₀ ∧ bH nm.1 ≤ d₁ ∧ bH nm.2 ≤ d₂)
    have hRHS_S:(∑ ν ∈ a₁.1.coeff.support,∑ μ ∈ a₂.1.coeff.support,
     if ν+μ=ν₀ ∧ bH ν ≤ d₁ ∧ bH μ ≤ d₂ then
      ka d₁ (a₁.1.coeff ν).1*ka d₂ (a₂.1.coeff μ).1
     else 0) =
     ∑ nm ∈ S,ka d₁ (a₁.1.coeff nm.1).1*ka d₂ (a₂.1.coeff nm.2).1:=by
     rw [← Finset.sum_product',Finset.sum_filter]
    rw [hRHS_S]
    symm
    refine Finset.sum_bij_ne_zero
     (fun nm _ _=>(qq (d₁ - bH nm.1) nm.1,qq (d₂ - bH nm.2) nm.2))
     (fun nm hnm _=>by
      obtain ⟨⟨h1s,h2s⟩,heq,hle1,hle2⟩:=by
       simpa only [S,p5,KL] using hnm
      rw [kt]
      have hns:=Ba (a₁.2 nm.1 h1s).1 (a₂.2 nm.2 h2s).1
      have hns0:bH ν₀=e 1+e 2+e 3:=by simp [bH,ν₀]
      rw [heq] at hns
      have h0a:=(a₁.2 nm.1 h1s).1 0;have h0b:=(a₂.2 nm.2 h2s).1 0
      have h1a:=(a₁.2 nm.1 h1s).1 1;have h1b:=(a₂.2 nm.2 h2s).1 1
      have h2a:=(a₁.2 nm.1 h1s).1 2;have h2b:=(a₂.2 nm.2 h2s).1 2
      have he0:nm.1 0+nm.2 0=(e 1:ℤ):=congr_fun heq 0
      have he1:nm.1 1+nm.2 1=(e 2:ℤ):=congr_fun heq 1
      have he2:nm.1 2+nm.2 2=(e 3:ℤ):=congr_fun heq 2
      ext i;fin_cases i
      · change qq (d₁ - bH nm.1) nm.1 0+qq (d₂ - bH nm.2) nm.2 0=e 0
        rw [jW,jW];omega
      · change qq (d₁ - bH nm.1) nm.1 (0:Fin 3).succ +
         qq (d₂ - bH nm.2) nm.2 (0:Fin 3).succ=e 1
        rw [jo,jo];omega
      · change qq (d₁ - bH nm.1) nm.1 (1:Fin 3).succ +
         qq (d₂ - bH nm.2) nm.2 (1:Fin 3).succ=e 2
        rw [jo,jo];omega
      · change qq (d₁ - bH nm.1) nm.1 (2:Fin 3).succ +
         qq (d₂ - bH nm.2) nm.2 (2:Fin 3).succ=e 3
        rw [jo,jo];omega)
     (fun nm₁ h1 _ nm₂ h2 _ heq=>by
      obtain ⟨⟨h11,h12⟩,_,_,_⟩:=by simpa only [S,p5,KL] using h1
      obtain ⟨⟨h21,h22⟩,_,_,_⟩:=by simpa only [S,p5,KL] using h2
      exact Prod.ext
       (wP (a₁.2 nm₁.1 h11).1 (a₁.2 nm₂.1 h21).1 (congr_arg Prod.fst heq)).2
       (wP (a₂.2 nm₁.2 h12).1 (a₂.2 nm₂.2 h22).1 (congr_arg Prod.snd heq)).2)
     (fun p hp hnz=>by
      rw [kt] at hp
      have hnz1:=left_ne_zero_of_mul hnz
      have hnz2:=right_ne_zero_of_mul hnz
      rw [jS] at hnz1 hnz2
      have hd1:p.1 0+(p.1 1+p.1 2+p.1 3)=d₁:=by
       by_contra hc;exact hnz1 (if_neg hc)
      have hd2:p.2 0+(p.2 1+p.2 2+p.2 3)=d₂:=by
       by_contra hc;exact hnz2 (if_neg hc)
      rw [if_pos hd1] at hnz1;rw [if_pos hd2] at hnz2
      let ν : Fin 3 → ℤ:=fun j=>(p.1 j.succ:ℤ)
      let μ : Fin 3 → ℤ:=fun j=>(p.2 j.succ:ℤ)
      have hνs : ν ∈ a₁.1.coeff.support:=ks.mpr fun hz=>hnz1 (by simp [ν,hz])
      have hμs : μ ∈ a₂.1.coeff.support:=ks.mpr fun hz=>hnz2 (by simp [μ,hz])
      have hmemS:(ν,μ) ∈ S:=by
       simp only [S,p5,KL]
       refine ⟨⟨hνs,hμs⟩,funext fun j=>?_,by simp [bH,ν];omega,by simp [bH,μ];omega⟩
       have:=congr_arg (· j.succ) hp
       simp only [k1] at this
       change (p.1 j.succ:ℤ)+(p.2 j.succ:ℤ)=(e j.succ:ℤ);omega
      refine ⟨(ν,μ),hmemS,?_,?_⟩
      · exact mul_ne_zero (by simpa [ν] using hnz1) (by simpa [μ] using hnz2)
      · apply Prod.ext
        · ext i;fin_cases i
          · change qq (d₁ - bH ν) ν 0=p.1 0
            rw [jW]
            have hns:bH ν=p.1 1+p.1 2+p.1 3:=by simp [bH,ν]
            omega
          · change qq _ ν (0:Fin 3).succ=p.1 1;rw [jo];simp [ν]
          · change qq _ ν (1:Fin 3).succ=p.1 2;rw [jo];simp [ν]
          · change qq _ ν (2:Fin 3).succ=p.1 3;rw [jo];simp [ν]
        · ext i;fin_cases i
          · change qq (d₂ - bH μ) μ 0=p.2 0
            rw [jW]
            have hns:bH μ=p.2 1+p.2 2+p.2 3:=by simp [bH,μ]
            omega
          · change qq _ μ (0:Fin 3).succ=p.2 1;rw [jo];simp [μ]
          · change qq _ μ (1:Fin 3).succ=p.2 2;rw [jo];simp [μ]
          · change qq _ μ (2:Fin 3).succ=p.2 3;rw [jo];simp [μ])
     (fun nm hnm _=>by
      obtain ⟨⟨h1s,h2s⟩,_,hle1,hle2⟩:=by
       simpa only [S,p5,KL] using hnm
      have hnn1:=(a₁.2 nm.1 h1s).1;have hnn2:=(a₂.2 nm.2 h2s).1
      rw [jS,jS]
      have hd1:qq (d₁ - bH nm.1) nm.1 0 +
       (qq (d₁ - bH nm.1) nm.1 1+qq (d₁ - bH nm.1) nm.1 2 +
        qq (d₁ - bH nm.1) nm.1 3)=d₁:=by
       simp only [jW,show (1:Fin 4)=(0:Fin 3).succ from rfl,
        show (2:Fin 4)=(1:Fin 3).succ from rfl,
        show (3:Fin 4)=(2:Fin 3).succ from rfl,jo,bH] at hle1 ⊢;omega
      have hd2:qq (d₂ - bH nm.2) nm.2 0 +
       (qq (d₂ - bH nm.2) nm.2 1+qq (d₂ - bH nm.2) nm.2 2 +
        qq (d₂ - bH nm.2) nm.2 3)=d₂:=by
       simp only [jW,show (1:Fin 4)=(0:Fin 3).succ from rfl,
        show (2:Fin 4)=(1:Fin 3).succ from rfl,
        show (3:Fin 4)=(2:Fin 3).succ from rfl,jo,bH] at hle2 ⊢;omega
      rw [if_pos hd1,if_pos hd2]
      have heq1:(fun j:Fin 3=>(qq (d₁ - bH nm.1) nm.1 j.succ:ℤ))=nm.1 :=
       funext fun j=>by rw [jo];have:=hnn1 j;omega
      have heq2:(fun j:Fin 3=>(qq (d₂ - bH nm.2) nm.2 j.succ:ℤ))=nm.2 :=
       funext fun j=>by rw [jo];have:=hnn2 j;omega
      rw [heq1,heq2])
   exact hR.symm
 · rw [if_neg hdeg]
   symm
   refine kw fun p hp=>?_
   rw [kt] at hp
   rw [jS,jS]
   by_cases h1:p.1 0+(p.1 1+p.1 2+p.1 3)=d₁
   · rw [if_pos h1,if_neg (fun h2=>hdeg (by
      have h0:=congr_arg (· 0) hp;have h1':=congr_arg (· 1) hp
      have h2':=congr_arg (· 2) hp;have h3':=congr_arg (· 3) hp
      simp only [k1] at h0 h1' h2' h3';omega)),mul_zero]
   · rw [if_neg h1,zero_mul]
lemma VV (d:ℕ) (p:MvPolynomial (Fin 4) ℂ) (hp:p.IsHomogeneous d) :
 ∃ a ∈ je d,qJ d a=p:=by
 let term:(Fin 4 →₀ ℕ) → ARing:=fun e =>
  let ν : Fin 3 → ℤ:=fun j=>(e j.succ:ℤ)
  ⟨bG ν (algebraMap ℂ B (k3 e p)*tB^d),fun ρ hρ=>by
   have hρν : ρ=ν:=by
    by_contra hne;exact (ks.mp hρ) (kl hne)
   rw [hρν,bM,kT]
   refine ⟨fun j=>by simp [ν],?_⟩
   by_cases hle:bH ν ≤ d
   · exact (pow_dvd_pow tB hle).trans ⟨algebraMap ℂ B (k3 e p),mul_comm _ _⟩
   · have h0:k3 e p=0:=by
      by_contra hc
      have hwt:=hp hc
      simp only [pk,p4,smul_eq_mul,mul_one] at hwt
      change ∑ i ∈ e.support,e i=d at hwt
      rw [Km (PK _) (fun i _ hi=>kI.mp hi),
       PL] at hwt
      have:bH ν=e 1+e 2+e 3:=by simp [bH,ν]
      omega
     simp [h0]⟩
 refine ⟨∑ e ∈ p.support,term e,(je d).sum_mem fun e he=>?_,?_⟩
 · intro ρ hρ
   have hρν : ρ=(fun j:Fin 3=>(e j.succ:ℤ)):=by
    by_contra hne;exact (ks.mp hρ) (kl hne)
   rw [hρν,bM,kT]
   have hwt:=hp (ks.mp he)
   simp only [pk,p4,smul_eq_mul,mul_one] at hwt
   change ∑ i ∈ e.support,e i=d at hwt
   rw [Km (PK _) (fun i _ hi=>kI.mp hi),
    PL] at hwt
   have hle:bH (fun j:Fin 3=>(e j.succ:ℤ)) ≤ d:=by
    simp [bH];omega
   rw [max_eq_left hle]
   exact ⟨algebraMap ℂ B (k3 e p),mul_comm _ _⟩
 · ext f
   have hsum_sym:∀ (s:Finset (Fin 4 →₀ ℕ)) (F:(Fin 4 →₀ ℕ) → ARing),
    qJ d (∑ e ∈ s,F e)=∑ e ∈ s,qJ d (F e):=fun s F=>by
    induction s using kz with
    | empty=>ext e;simp [jS]
    | insert a s ha ih=>rw [km ha,km ha,Vn,ih]
   rw [hsum_sym,xx]
   have hterm_coeff:∀ e ∈ p.support,k3 f (qJ d (term e)) =
    if f=e then k3 e p else 0:=fun e he=>by
    have hwt:=hp (ks.mp he)
    simp only [pk,p4,smul_eq_mul,mul_one] at hwt
    change ∑ i ∈ e.support,e i=d at hwt
    rw [Km (PK _) (fun i _ hi=>kI.mp hi),
     PL] at hwt
    rw [jS]
    by_cases hfe:f=e
    · subst hfe
      have hwt' : f 0+(f 1+f 2+f 3)=d:=by omega
      rw [if_pos hwt',if_pos rfl]
      simp only [term,bM,kT]
      change ka d (ku (k3 f p)*kj^d)=_
      rw [mul_comm,KH,if_pos le_rfl,pa,XW]
    · rw [if_neg hfe]
      split_ifs with hdeg
      · have hne_ν : (fun j:Fin 3=>(f j.succ:ℤ)) ≠ (fun j:Fin 3=>(e j.succ:ℤ)):=fun h=>by
         apply hfe;ext i;fin_cases i
         · have h1:f 1=e 1:=Int.ofNat.inj (congr_fun h 0)
           have h2:f 2=e 2:=Int.ofNat.inj (congr_fun h 1)
           have h3:f 3=e 3:=Int.ofNat.inj (congr_fun h 2)
           have hwt_f:f 0+(f 1+f 2+f 3)=d:=hdeg
           have hwt_e:e 0+(e 1+e 2+e 3)=d:=by rw [← hwt];ring
           change f 0=e 0;omega
         · exact Int.ofNat.inj (congr_fun h 0)
         · exact Int.ofNat.inj (congr_fun h 1)
         · exact Int.ofNat.inj (congr_fun h 2)
        simp [term,kl hne_ν]
      · rfl
   by_cases hf:f ∈ p.support
   · rw [kx f]
     · rw [hterm_coeff f hf,if_pos rfl]
     · intro e he hne;rw [hterm_coeff e he,if_neg (Ne.symm hne)]
     · intro h;exact absurd hf h
   · rw [YU.mp hf]
     exact kw fun e he=>by
      rw [hterm_coeff e he,if_neg (fun h:f=e=>hf (h ▸ he))]
def vP (d:ℕ) (x:TRing):MvPolynomial (Fin 4) ℂ :=
 qJ d (Kk (jC (d+1) x))
lemma vS (d:ℕ) {a:ARing} (ha:a ∈ je d) :
 vP d (jh a)=qJ d a:=by
 unfold vP
 rw [jT]
 have hq:kA (je (d+1)) (Kk (kA (je (d+1)) a)) =
  kA (je (d+1)) a:=K3 _
 have hdiff:Kk (kA (je (d+1)) a) - a ∈ je (d+1) :=
  PI.mp hq
 have hsub:=Vm d (Kk (kA (je (d+1)) a)) a
 have h0:qJ d (Kk (kA (je (d+1)) a) - a)=0 :=
  (vk d (vt (pl d) hdiff)).mpr hdiff
 exact sub_eq_zero.mp (hsub.symm.trans h0)
lemma qx (d:ℕ) (x:TRing):(vP d x).IsHomogeneous d :=
 Jp d _
lemma V9 (d:ℕ) (x y:TRing):vP d (x+y)=vP d x+vP d y:=by
 unfold vP
 set a:=Kk (jC (d+1) x)
 set b:=Kk (jC (d+1) y)
 have hq:kA (je (d+1)) (Kk (jC (d+1) (x+y))) =
  kA (je (d+1)) (a+b):=by
  have h1:kA (je (d+1)) (Kk (jC (d+1) (x+y)))=jC (d+1) (x+y) :=
   K3 _
  rw [h1,map_add,map_add]
  exact congr_arg₂ (·+·) (K3 _).symm (K3 _).symm
 have hdiff:=PI.mp hq
 have h0:qJ d (Kk (jC (d+1) (x+y)) - (a+b))=0 :=
  (vk d (vt (pl d) hdiff)).mpr hdiff
 rw [Vm,Vn] at h0
 exact sub_eq_zero.mp h0
lemma zz (d:ℕ) (x y:TRing):vP d (x - y)=vP d x - vP d y:=by
 have h:=V9 d (x - y) y
 rw [sub_add_cancel] at h
 exact eq_sub_of_add_eq h.symm
lemma qc (d:ℕ) {x:TRing} (hx:x ∈ jn^d) :
 vP d x=0 ↔ x ∈ jn^(d+1):=by
 rw [jw] at hx ⊢
 set a:=Kk (jC (d+1) x)
 have hpi:jC (d+1) (jh a)=jC (d+1) x:=by
  rw [jT];exact K3 _
 have ha:a ∈ je d:=by
  obtain ⟨r,s,hr,rfl⟩:=(qX d x).mp hx
  have hdiff:kA (je d) a=kA (je d) 0:=by
   have hproj:∀ z:ARing,z ∈ je (d+1) → z ∈ je d:=fun _ hz =>
    vt (pl d) hz
   let qMap:(ARing ⧸ je (d+1)) →+* (ARing ⧸ je d) :=
    xC (je (d+1)) (kA (je d))
     fun z hz=>Ks.mpr (hproj z hz)
   have hcomm:qMap.comp (jC (d+1))=jC d :=
    vy fun z=>by
     change qMap (jC (d+1) (jh z))=jC d (jh z)
     rw [jT,jT];rfl
   have h1:=congr_arg qMap hpi
   have h2:=congr_fun (congr_arg DFunLike.coe hcomm)
   rw [show qMap (jC (d+1) (jh a))=jC d (jh a) from h2 _,
    show qMap (jC (d+1) (r /ₒ s))=jC d (r /ₒ s) from h2 _,
    jT] at h1
   have h0:jC d (r /ₒ s)=0:=(jG d r s).mpr hr
   rwa [h0] at h1
  exact Ks.mp hdiff
 rw [vP,vk d ha]
 change _ ↔ jC (d+1) x=0
 rw [← hpi,jT,Ks]
lemma J3 (d:ℕ) (p:MvPolynomial (Fin 4) ℂ) (hp:p.IsHomogeneous d) :
 ∃ x ∈ jn^d,vP d x=p:=by
 obtain ⟨a,ha,rfl⟩:=VV d p hp
 exact ⟨jh a,by rw [jw,jj];exact ha,vS d ha⟩
lemma JZ {d₁ d₂ : ℕ} {x₁ x₂ : TRing} (h₁ : x₁ ∈ jn^d₁) (h₂ : x₂ ∈ jn^d₂) :
 vP (d₁+d₂) (x₁*x₂)=vP d₁ x₁*vP d₂ x₂:=by
 have hrep:∀ (d:ℕ) (x:TRing),x ∈ jn^d →
  ∃ a ∈ je d,jC (d+1) (jh a)=jC (d+1) x:=fun d x hx=>by
  have hx' : x ∈ qu d:=by rwa [← jw]
  set a:=Kk (jC (d+1) x)
  have hpi:jC (d+1) (jh a)=jC (d+1) x:=by
   rw [jT];exact K3 _
  have ha:a ∈ je d:=by
   let qMap:(ARing ⧸ je (d+1)) →+* (ARing ⧸ je d) :=
    xC (je (d+1)) (kA (je d))
     fun z hz=>Ks.mpr (vt (pl d) hz)
   have hcomm:qMap.comp (jC (d+1))=jC d :=
    vy fun z=>by
     change qMap (jC (d+1) (jh z))=jC d (jh z)
     rw [jT,jT];rfl
   have h1:=congr_arg qMap hpi
   rw [show qMap (jC (d+1) (jh a))=jC d (jh a) from congr_fun (congr_arg DFunLike.coe hcomm) _,
    show qMap (jC (d+1) x)=jC d x from congr_fun (congr_arg DFunLike.coe hcomm) _,
    jT,show jC d x=0 from hx'] at h1
   exact Ks.mp h1
  exact ⟨a,ha,hpi⟩
 have hsym_eq:∀ (d:ℕ) (x:TRing) (a:ARing),a ∈ je d →
  jC (d+1) (jh a)=jC (d+1) x → vP d x=qJ d a:=fun d x a ha hpi=>by
  rw [← vS d ha];unfold vP;rw [hpi]
 obtain ⟨a₁,ha₁,hpi₁⟩:=hrep d₁ x₁ h₁
 obtain ⟨a₂,ha₂,hpi₂⟩:=hrep d₂ x₂ h₂
 have hmul_pi:jC (d₁+d₂+1) (jh (a₁*a₂))=jC (d₁+d₂+1) (x₁*x₂):=by
  have hd1:jh a₁ - x₁ ∈ jn^(d₁+1):=by
   rw [jw];change jC (d₁+1) (jh a₁ - x₁)=0
   rw [map_sub,hpi₁,sub_self]
  have hd2:jh a₂ - x₂ ∈ jn^(d₂+1):=by
   rw [jw];change jC (d₂+1) (jh a₂ - x₂)=0
   rw [map_sub,hpi₂,sub_self]
  have hdiff:jh (a₁*a₂) - x₁*x₂ ∈ jn^(d₁+d₂+1):=by
   have:jh (a₁*a₂) - x₁*x₂=(jh a₁ - x₁)*jh a₂+x₁*(jh a₂ - x₂):=by
    rw [map_mul,sub_mul,mul_sub];abel
   rw [this]
   refine (jn^(d₁+d₂+1)).add_mem ?_ ?_
   · rw [show d₁+d₂+1=(d₁+1)+d₂ by omega,vJ]
     exact KE hd1 (by rw [jw,jj];exact ha₂)
   · rw [show d₁+d₂+1=d₁+(d₂+1) by omega,vJ]
     exact KE h₁ hd2
  rw [jw] at hdiff
  change jC (d₁+d₂+1) (jh (a₁*a₂) - x₁*x₂)=0 at hdiff
  rw [map_sub] at hdiff;exact sub_eq_zero.mp hdiff
 rw [hsym_eq (d₁+d₂) (x₁*x₂) (a₁*a₂) (qy ha₁ ha₂) hmul_pi,
  hsym_eq d₁ x₁ a₁ ha₁ hpi₁,hsym_eq d₂ x₂ a₂ ha₂ hpi₂]
 exact Wj ha₁ ha₂
lemma Q8:vP 1 tT=kn 0:=by
 have ht:bJ ∈ je 1:=by
  rw [jf];simp [Jb,bJ,bI,tB]
 rw [tT,vS 1 ht]
 ext e;rw [jS,xD]
 by_cases h0:e=ke 0 1
 · subst h0
   rw [if_pos (by simp),if_pos rfl]
   dsimp only [bJ,bI,bM]
   have hfun:(fun j:Fin 3=>((ke (0:Fin 4) (1:ℕ)) j.succ:ℤ))=0 :=
    funext fun j=>by simp [Fin.succ_ne_zero]
   rw [hfun];simp [tB,XX]
 · rw [if_neg (Ne.symm h0)]
   split_ifs with hdeg
   · have hne:(fun j:Fin 3=>(e j.succ:ℤ)) ≠ 0:=fun h=>by
      apply h0;ext i
      have h1:(e 1:ℤ)=0:=congr_fun h 0
      have h2:(e 2:ℤ)=0:=congr_fun h 1
      have h3:(e 3:ℤ)=0:=congr_fun h 2
      fin_cases i <;> simp <;> omega
     simp [bJ,bI,kl hne]
   · rfl
lemma VQ (j:Fin 3):vP 1 (yT j)=kn j.succ:=by
 have hy:bK j ∈ je 1:=by
  rw [jf]
  simp [Jb,bK,bQ,
   kl (by intro h;have:=congr_fun h j;simp at this:(0:Fin 3 → ℤ) ≠ kp j 1)]
 rw [yT,vS 1 hy]
 ext e;rw [jS,xD]
 by_cases hj:e=ke j.succ 1
 · subst hj
   have hdeg:(ke j.succ 1) 0+((ke j.succ 1) 1 +
    (ke j.succ 1) 2+(ke j.succ 1) 3)=1:=by fin_cases j <;> simp
   rw [if_pos hdeg,if_pos rfl]
   dsimp only [bK,bQ,bM]
   have hfun:(fun i:Fin 3=>((ke j.succ (1:ℕ)) i.succ:ℤ))=kp j 1 :=
    funext fun i=>by fin_cases j <;> fin_cases i <;> simp
   rw [hfun];simp [tB,XX]
 · rw [if_neg (Ne.symm hj)]
   split_ifs with hdeg
   · have hne:(fun i:Fin 3=>(e i.succ:ℤ)) ≠ kp j 1:=fun h=>by
      apply hj;ext i
      have h0:=congr_fun h 0;have h1:=congr_fun h 1;have h2:=congr_fun h 2
      fin_cases j <;> fin_cases i <;> simp at h0 h1 h2 ⊢ <;> omega
     simp [bK,bQ,kl hne]
   · rfl
lemma Vv (d:ℕ) {a:ARing} (ha:a ∈ je d) :
 qJ d (zd 0 a)=qJ d a:=by
 ext e;simp only [jS]
 split_ifs with hdeg
 · set ν : Fin 3 → ℤ:=fun j=>(e j.succ:ℤ)
   change ka d ((bR a.1).coeff ν).1=ka d (a.1.coeff ν).1
   rw [bX,sub_mul,one_mul]
   change ka d ((a.1.coeff ν).1 - (ku (cOf ν)*kj)*(a.1.coeff ν).1)=_
   rw [map_sub,sub_eq_self]
   by_cases hν : ν ∈ a.1.coeff.support
   · have hd:=(pow_dvd_pow tB (le_max_left d (bH ν))).trans (ha ν hν)
     have hX:tB^(d+1) ∣ (algebraMap ℂ B (cOf ν)*tB)*a.1.coeff ν:=by
      obtain ⟨q,hq⟩:=hd
      exact ⟨algebraMap ℂ B (cOf ν)*q,by rw [hq,pow_succ];ring⟩
     exact (bY (d+1) _).mp hX d (po d)
   · simp [kI.mp hν]
 · rfl
lemma Jg (d:ℕ) {x:TRing} (hx:x ∈ jn^d) :
 vP d (qF 0 x)=vP d x:=by
 have hx' : x ∈ qu d:=by rwa [← jw]
 set a:=Kk (jC (d+1) x)
 have hpi:jC (d+1) (jh a)=jC (d+1) x:=by
  rw [jT];exact K3 _
 have ha:a ∈ je d:=by
  let qMap:(ARing ⧸ je (d+1)) →+* (ARing ⧸ je d) :=
   xC (je (d+1)) (kA (je d))
    fun z hz=>Ks.mpr (vt (pl d) hz)
  have hcomm:qMap.comp (jC (d+1))=jC d :=
   vy fun z=>by
    change qMap (jC (d+1) (jh z))=jC d (jh z)
    rw [jT,jT];rfl
  have h1:=congr_arg qMap hpi
  rw [show qMap (jC (d+1) (jh a))=jC d (jh a) from congr_fun (congr_arg DFunLike.coe hcomm) _,
   show qMap (jC (d+1) x)=jC d x from congr_fun (congr_arg DFunLike.coe hcomm) _,
   jT,show jC d x=0 from hx'] at h1
  exact Ks.mp h1
 have hdiff:jh a - x ∈ jn^(d+1):=by
  rw [jw];change jC (d+1) (jh a - x)=0
  rw [map_sub,hpi,sub_self]
 have hqdiff:jh (zd 0 a) - qF 0 x ∈ jn^(d+1):=by
  rw [← ws 0 a,← map_sub];exact Jy 0 (d+1) hdiff
 have hpi_q:jC (d+1) (jh (zd 0 a))=jC (d+1) (qF 0 x):=by
  rw [jw] at hqdiff
  change jC (d+1) (jh (zd 0 a) - qF 0 x)=0 at hqdiff
  rw [map_sub] at hqdiff;exact sub_eq_zero.mp hqdiff
 have haq:zd 0 a ∈ je d:=by
  intro ν hν
  have hmem : ν ∈ a.1.coeff.support:=by
   rw [ks] at hν ⊢
   intro h0;exact hν (by change (bR a.1).coeff ν=0;rw [bX,h0,mul_zero])
  change tB^max d (bH ν) ∣ (bR a.1).coeff ν
  rw [bX];exact dvd_mul_of_dvd_right (ha ν hmem) _
 have h1:vP d (qF 0 x)=qJ d (zd 0 a):=by
  rw [← vS d haq];unfold vP;rw [hpi_q]
 have h2:vP d x=qJ d a:=by
  rw [← vS d ha];unfold vP;rw [hpi]
 rw [h1,h2,Vv d ha]
lemma qA (c d:ℂ) :
 (1 - algebraMap ℂ B c*tB)*jd c (1 - algebraMap ℂ B d*tB) =
  1 - algebraMap ℂ B (c+d)*tB:=by
 rw [map_sub,map_one,map_mul,K4,mul_sub,mul_one,
  mul_comm (algebraMap ℂ B d) (jd c tB),← mul_assoc,
  mul_comm (1 - algebraMap ℂ B c*tB) (jd c tB),
  qI,map_add]
 ring
def xA (j:Fin 3):ARing :=
 ⟨bG (kp j 1) (jd (jy j) tB),fun ρ hρ=>by
  have hρeq : ρ=kp j 1:=by
   by_contra hne;exact (ks.mp hρ) (kl hne)
  rw [hρeq,bM,kT]
  refine ⟨fun i=>by by_cases hij:i=j <;> simp [hij],?_⟩
  have hns:bH (kp j 1)=1:=by fin_cases j <;> simp [bH]
  rw [hns,pow_one,b0 (jy j)]
  exact dvd_mul_right tB _⟩
lemma z7 (j:Fin 3) :
 (xA j).1=bI tB*bV j:=by
 simp only [xA,bI,bV,bO,zero_add,wd,
  pH,one_mul,mul_one]
lemma Qv (j:Fin 3) :
 xA j=bK j*⟨bI (jc (jy j)).unit⁻¹.val,bL _⟩:=by
 apply kb
 change bG (kp j 1) (jd (jy j) tB) =
  bG (kp j 1) tB*bG 0 (jc (jy j)).unit⁻¹.val
 rw [bO,add_zero,j9,bS,
  b0 (jy j)]
def xT (j:Fin 3):TRing:=jh (xA j)
lemma Jw (j:Fin 3):xA j ∈ je 1:=by
 rw [jf]
 change ka 0 ((bG (kp j 1) (jd (jy j) tB)).coeff 0).1=0
 simp [bM,
  kl (by intro h;have:=congr_fun h j;simp at this:(0:Fin 3 → ℤ) ≠ kp j 1)]
lemma Qe (j:Fin 3):xT j ∈ jn:=by
 change jh (xA j) ∈ qu 1
 exact (jj 1 (xA j)).mpr (Jw j)
lemma qV {b:B}:IsUnit b ↔ ka 0 b.1 ≠ 0:=by
 constructor
 · rintro ⟨u,rfl⟩ h0
   have hm:=congr_arg (fun z:B=>ka 0 z.1) u.val_inv
   change ka 0 (u.val.1*u.inv.1)=ka 0 (1:PowerSeries ℂ) at hm
   rw [k6,show kh (0:ℕ)={(0,0)} by decide,
    pd,h0,zero_mul,xB] at hm
   exact zero_ne_one hm
 · intro h0
   have hnz:b ≠ 0:=fun hz=>h0 (by simp [hz])
   obtain ⟨k,u,hfac⟩:=v0 hnz
   cases k with
   | zero=>rw [pow_zero,one_mul] at hfac;rw [hfac];exact u.isUnit
   | succ m =>
    exfalso;apply h0
    have:=congr_arg (fun z:B=>ka 0 z.1) hfac
    rw [this];change ka 0 (kj^(m+1)*u.val.1)=0
    rw [pow_succ',mul_assoc,PM]
lemma j6 {α : Type*} [PartialOrder α] (h:WellFounded (fun x y : α=>x > y))
 (f:ℕ →o α):∃ N:ℕ,∀ n ≥ N,f N=f n:=by
 haveI:WellFoundedGT α:=⟨h⟩
 exact wellFoundedGT_iff_monotone_chain_condition.mp inferInstance f
lemma wb {w:B} (hw:ka 0 w.1=1) :
 (⟨bI w,bL w⟩:ARing) - 1 ∈ je 1:=by
 rw [jf,map_sub,map_one]
 have he:Jb ⟨bI w,bL w⟩=1:=by
  change ka 0 ((bI w).coeff 0).1=1
  simpa [bI,bM] using hw
 rw [he,sub_self]
lemma JG (j:Fin 3):xA j - bK j ∈ je 2:=by
 have hy:bK j ∈ je 1:=by
  rw [jf]
  simp [Jb,bK,bQ,
   kl (by intro h;have:=congr_fun h j;simp at this:(0:Fin 3 → ℤ) ≠ kp j 1)]
 have hinv_spec:(1 - algebraMap ℂ B (jy j)*tB)*(jc (jy j)).unit⁻¹.val=1:=by
  have hu:=jc (jy j)
  calc
   (1 - algebraMap ℂ B (jy j)*tB)*hu.unit⁻¹.val
    = hu.unit.val*hu.unit⁻¹.val:=by rw [hu.unit_spec]
   _ = 1:=K2 _
 have h0:ka 0 ((jc (jy j)).unit⁻¹.val).1=1:=by
  have hm:=congr_arg (fun z:B=>ka 0 z.1) hinv_spec
  change ka 0 ((1 - algebraMap ℂ B (jy j)*tB).1 *
   ((jc (jy j)).unit⁻¹.val).1)=ka 0 (1:PowerSeries ℂ) at hm
  rw [k6,show kh (0:ℕ)={(0,0)} by decide,
   pd,xB] at hm
  have h10:ka 0 (1 - algebraMap ℂ B (jy j)*tB).1=1:=by
   change ka 0 (1 - ku (jy j)*kj)=1;simp
  rwa [h10,one_mul] at hm
 have hu:=wb h0
 have hfac:xA j - bK j =
  bK j*(⟨bI (jc (jy j)).unit⁻¹.val,bL _⟩ - 1):=by
  rw [Qv j,mul_sub,mul_one]
 rw [hfac]
 exact show vF 2 _ from qy (p:=1) (q:=1) hy hu
lemma QX (j:Fin 3):vP 1 (xT j)=kn j.succ:=by
 have hdiff:xT j - yT j ∈ jn^2:=by
  rw [xT,yT,← map_sub,jw,jj]
  exact JG j
 have h0:vP 1 (xT j - yT j)=0 :=
  (qc 1 (by
   rw [jw] at hdiff ⊢
   rw [xT,yT,← map_sub,jj] at hdiff ⊢
   exact vt (by omega) hdiff)).mpr hdiff
 rw [zz,sub_eq_zero] at h0
 rw [h0,VQ j]
def lam (j:Fin 3):ℂ:=kN (jy j / 4)
lemma wY (j:Fin 3):lam j ≠ 0:=Complex.exp_ne_zero _
lemma Q2:lam 0 ≠ 1:=by
 have h0:lam 0=kN ((1 / 4:ℝ):ℂ):=by
  simp [lam,jy,WF]
 rw [h0]
 intro h
 have:=congr_arg Complex.re h
 rw [← Complex.ofReal_exp,Complex.ofReal_re,Complex.one_re] at this
 have hgt:(1:ℝ) < pm (1 / 4):=Real.one_lt_exp_iff.mpr (by norm_num)
 linarith
def qi (a:SkewL):px ℂ B where
 toFun f:=∑ ν ∈ a.coeff.support,
  a.coeff ν*((1 - algebraMap ℂ B (cOf ν)*tB)*jd (cOf ν) f)
 map_add' f g:=by
  simp only [map_add,mul_add,kD]
 map_smul' c f:=by
  simp only [KQ,map_smul,mul_smul_comm,KP]
lemma qW (ν : Fin 3 → ℤ) (b f:B) :
 qi (bG ν b) f=b*((1 - algebraMap ℂ B (cOf ν)*tB)*jd (cOf ν) f):=by
 unfold qi
 change (∑ μ ∈ (ke ν b).support,_)=_
 by_cases hb:b=0
 · subst hb;simp
 · rw [show (ke ν b).support={ν} from by simp [Finsupp.support_single,hb],
    pd]
   simp [bM]
lemma Qy (a₁ a₂ : SkewL):qi (a₁+a₂)=qi a₁+qi a₂:=by
 apply K5;intro f
 let g:(Fin 3 → ℤ) → B:=fun ν=>(1 - algebraMap ℂ B (cOf ν)*tB)*jd (cOf ν) f
 change ∑ ν ∈ (a₁.coeff+a₂.coeff).support,(a₁.coeff ν+a₂.coeff ν)*g ν =
  (∑ ν ∈ a₁.coeff.support,a₁.coeff ν*g ν)+(∑ ν ∈ a₂.coeff.support,a₂.coeff ν*g ν)
 have hsub:(a₁.coeff+a₂.coeff).support ⊆ a₁.coeff.support ∪ a₂.coeff.support:=Finsupp.support_add
 rw [Km hsub (fun ν _ hν=>by
  have h0:a₁.coeff ν+a₂.coeff ν=0:=kI.mp hν
  rw [h0,zero_mul])]
 have h1:(∑ ν ∈ a₁.coeff.support,a₁.coeff ν*g ν) =
  ∑ ν ∈ a₁.coeff.support ∪ a₂.coeff.support,a₁.coeff ν*g ν :=
  Km Finset.subset_union_left fun ν _ hν=>by rw [kI.mp hν,zero_mul]
 have h2:(∑ ν ∈ a₂.coeff.support,a₂.coeff ν*g ν) =
  ∑ ν ∈ a₁.coeff.support ∪ a₂.coeff.support,a₂.coeff ν*g ν :=
  Km Finset.subset_union_right fun ν _ hν=>by rw [kI.mp hν,zero_mul]
 rw [h1,h2,← kD]
 exact kd rfl fun ν _=>add_mul _ _ _
lemma Qc:qi 0=0:=K5 fun f=>by simp [qi]
lemma VF:qi 1=1:=K5 fun f=>by
 change qi (bG 0 1) f=f
 rw [qW,j9,map_zero,zero_mul,sub_zero,one_mul,one_mul,
  bS]
lemma VK (a₁ a₂ : SkewL) (f:B) :
 qi (a₁*a₂) f=qi a₂ (qi a₁ f):=by
 have hsum_act:∀ (g:B) (s:Finset (Fin 3 → ℤ)) (F:(Fin 3 → ℤ) → SkewL),
  qi (∑ x ∈ s,F x) g=∑ x ∈ s,qi (F x) g:=fun g s F=>by
  induction s using kz with
  | empty=>simp [Qc]
  | insert a s ha ih =>
   rw [km ha,km ha,Qy]
   change qi (F a) g+qi (∑ x ∈ s,F x) g=_;rw [ih]
 have hexp:∀ a:SkewL,a=∑ ν ∈ a.coeff.support,bG ν (a.coeff ν):=fun a=>by
  apply bN;intro ρ
  have hs:(∑ ν ∈ a.coeff.support,bG ν (a.coeff ν)).coeff ρ =
   ∑ ν ∈ a.coeff.support,(ke ν (a.coeff ν)) ρ:=by
   induction a.coeff.support using kz with
   | empty=>simp
   | insert x s hx ih=>rw [km hx,bT,k1,ih,km hx];rfl
  rw [hs]
  by_cases hρ : ρ ∈ a.coeff.support
  · rw [kx ρ]
    · simp
    · intro ν _ hne;exact kl hne.symm
    · intro h;exact absurd hρ h
  · rw [kI.mp hρ]
    exact (kw fun ν hν=>kl (fun h : ρ=ν=>hρ (h ▸ hν))).symm
 rw [hexp a₁,hexp a₂,kv,hsum_act f]
 have hR:qi (∑ μ ∈ a₂.coeff.support,bG μ (a₂.coeff μ))
  (qi (∑ ν ∈ a₁.coeff.support,bG ν (a₁.coeff ν)) f) =
  ∑ ν ∈ a₁.coeff.support,∑ μ ∈ a₂.coeff.support,
   qi (bG μ (a₂.coeff μ)) (qi (bG ν (a₁.coeff ν)) f):=by
  rw [hsum_act _ a₂.coeff.support,hsum_act f a₁.coeff.support]
  simp_rw [map_sum]
  exact Kg
 rw [hR]
 refine kd rfl fun ν _=>?_
 rw [kB,hsum_act f]
 refine kd rfl fun μ _=>?_
 rw [bO,qW,qW,qW,
  cOf_add,map_mul,map_mul,bZ,add_comm (cOf ν) (cOf μ)]
 have hkey:=qA (cOf μ) (cOf ν)
 calc
  jd (cOf μ) (a₁.coeff ν)*a₂.coeff μ *
   ((1 - algebraMap ℂ B (cOf μ+cOf ν)*tB)*jd (cOf μ+cOf ν) f)
   = jd (cOf μ) (a₁.coeff ν)*a₂.coeff μ *
    (((1 - algebraMap ℂ B (cOf μ)*tB)*jd (cOf μ) (1 - algebraMap ℂ B (cOf ν)*tB)) *
     jd (cOf μ+cOf ν) f):=by rw [← hkey]
  _ = a₂.coeff μ*((1 - algebraMap ℂ B (cOf μ)*tB) *
   (jd (cOf μ) (a₁.coeff ν) *
    (jd (cOf μ) (1 - algebraMap ℂ B (cOf ν)*tB)*jd (cOf μ+cOf ν) f))):=by ring
def JC:ARing →+* (px ℂ B)ᵐᵒᵖ where
 toFun a:=kc (qi a.1)
 map_one':=kG VF
 map_zero':=kG Qc
 map_add' a b:=kG (Qy a.1 b.1)
 map_mul' a b:=kG (K5 fun f=>VK a.1 b.1 f)
lemma w9 (b f:B):(JC ⟨bI b,bL b⟩).unop f=b*f:=by
 change qi (bG 0 b) f=b*f
 rw [qW,j9,map_zero,zero_mul,sub_zero,one_mul,bS]
lemma Je (f:B):(JC bJ).unop f=tB*f:=w9 tB f
lemma VX (j:Fin 3) (f:B):(JC (xA j)).unop f=tB*jd (jy j) f:=by
 change qi (bG (kp j 1) (jd (jy j) tB)) f=_
 rw [qW,wd,pH,one_mul,← mul_assoc,
  qI (jy j)]
lemma vq {a:ARing} (ha:a ≠ 0) :
 kr ℂ (ki (JC a).unop) ∧
 kr ℂ (B ⧸ ko (JC a).unop) ∧
 (a ∈ Sn → pS (JC a).unop):=by
 let S:Finset (Fin 3 → ℤ):=a.1.coeff.support
 have hSne:S.Nonempty:=by
  by_contra hemp;rw [Finset.not_nonempty_iff_eq_empty] at hemp
  apply ha;apply kb;apply bN;intro ν
  have hnot : ν ∉ a.1.coeff.support:=by simp [S,hemp]
  exact kI.mp hnot
 let e:=S.equivFin
 let s:=S.card
 have hs:0 < s:=Finset.card_pos.mpr hSne
 let bVec:Fin s → B:=fun i=>a.1.coeff (e.symm i).1*(1 - algebraMap ℂ B (cOf (e.symm i).1)*tB)
 let cVec:Fin s → ℂ:=fun i=>cOf (e.symm i).1
 have hc:Ko cVec:=fun i j hij =>
  e.symm.injective (kb (Vz hij))
 have hb:∀ i,bVec i ≠ 0:=fun i hz=>by
  have h1:=ks.mp (e.symm i).2
  obtain ⟨u,hu⟩:=jc (cOf (e.symm i).1)
  have h2:a.1.coeff (e.symm i).1*u.val=0:=by rwa [hu]
  have h3:a.1.coeff (e.symm i).1=0:=by
   calc
    a.1.coeff (e.symm i).1=(a.1.coeff (e.symm i).1*u.val)*u⁻¹.val:=by
     rw [mul_assoc,K2,mul_one]
    _ = 0:=by rw [h2,zero_mul]
  exact h1 h3
 have hL_eq:(JC a).unop =
  { toFun:=fun f=>∑ i:Fin s,bVec i*jd (cVec i) f
    map_add':=fun f g=>by simp [mul_add,kD]
    map_smul':=fun r f=>by simp only [KQ,map_smul,mul_smul_comm,KP]}:=by
  apply K5;intro f
  change ∑ ν ∈ S,a.1.coeff ν*((1 - algebraMap ℂ B (cOf ν)*tB)*jd (cOf ν) f)=_
  rw [← XY S]
  refine Fintype.sum_equiv e _ _ fun x=>?_
  simp [bVec,cVec,mul_assoc]
 have hdiff:=Vf hs bVec cVec hc hb
 rw [← hL_eq] at hdiff
 refine ⟨hdiff.1,hdiff.2.1,fun hSn=>hdiff.2.2 ?_⟩
 have hε : Jb a ≠ 0:=fun h0=>hSn ((jf a).mpr h0)
 have h0mem:(0:Fin 3 → ℤ) ∈ S:=ks.mpr fun hz=>hε (by simp [Jb,hz])
 refine ⟨e ⟨0,h0mem⟩,by simp [cVec],?_,?_⟩
 · simp only [bVec,Equiv.symm_apply_apply,j9,map_zero,zero_mul,sub_zero,mul_one]
   exact qV.mpr hε
 · intro i hne
   have hνne:(e.symm i).1 ≠ 0:=fun h0=>hne (by
    have:e.symm i=⟨0,h0mem⟩:=kb h0
    rw [← this,Equiv.apply_symm_apply])
   have hpos:1 ≤ bH (e.symm i).1:=by
    have hnn:=(a.2 (e.symm i).1 (e.symm i).2).1
    by_contra hlt;push Not at hlt
    apply hνne;ext j;simp only [KU]
    have:=hnn 0;have:=hnn 1;have:=hnn 2
    fin_cases j <;> simp [bH] at hlt ⊢ <;> omega
   have hd1:tB ∣ a.1.coeff (e.symm i).1:=by
    simpa using (pow_dvd_pow tB hpos).trans (a.2 (e.symm i).1 (e.symm i).2).2
   have hcoeff0:ka 0 (bVec i).1=0:=by
    have:tB ∣ bVec i:=dvd_mul_of_dvd_left hd1 _
    exact (bY 1 _).mp (by simpa using this) 0 (by omega)
   intro hu
   exact qV.mp hu hcoeff0
lemma wo (s:Sn):IsUnit (JC s.1):=by
 have hbij:=(vq (qp s.2)).2.2 s.2
 let e:B ≃ₗ[ℂ] B:=LinearEquiv.ofBijective (JC s.1).unop hbij
 refine ⟨⟨JC s.1,kc e.symm.toLinearMap,?_,?_⟩,rfl⟩
 · apply kG;apply K5;intro f;exact e.symm_apply_apply f
 · apply kG;apply K5;intro f;exact e.apply_symm_apply f
def qH:TRing →+* (px ℂ B)ᵐᵒᵖ :=
 @qR (px ℂ B)ᵐᵒᵖ XZ JC wo
lemma jY (a:ARing):qH (jh a)=JC a :=
 @jU (px ℂ B)ᵐᵒᵖ XZ JC wo a
set_option maxHeartbeats 400000 in
lemma Qd {x:TRing} (hx:x ≠ 0) :
 kr ℂ (ki (qH x).unop) ∧
 kr ℂ (B ⧸ ko (qH x).unop):=by
 induction x using Kr with | _ r s =>
 have hr:r ≠ 0:=fun h0=>hx ((vn r s).mpr h0)
 have hbij:=(vq (qp s.2)).2.2 s.2
 let eS:B ≃ₗ[ℂ] B:=LinearEquiv.ofBijective (JC s.1).unop hbij
 have hinv:(qH ((1:ARing) /ₒ s)).unop=eS.symm.toLinearMap:=by
  have hm:=congr_arg qH (j8 s)
  rw [map_mul,map_one,jY] at hm
  have hm':=congr_arg Kq hm
  apply K5;intro f
  have h1:=congr_arg (fun L:px ℂ B=>L (eS.symm f)) hm'
  change (qH ((1:ARing) /ₒ s)).unop (eS (eS.symm f))=eS.symm f at h1
  rwa [eS.apply_symm_apply] at h1
 have hmul:(qH (r /ₒ s)).unop=(JC r).unop.comp eS.symm.toLinearMap:=by
  rw [jt,map_mul,jY]
  apply K5;intro f
  change (JC r).unop ((qH ((1:ARing) /ₒ s)).unop f)=(JC r).unop (eS.symm f)
  rw [hinv];rfl
 have hfr:=vq hr
 rw [hmul]
 constructor
 · let φ : ki ((JC r).unop.comp eS.symm.toLinearMap) ≃ₗ[ℂ] ki (JC r).unop :=
    { toFun:=fun v=>⟨eS.symm v.1,v.2⟩
      invFun:=fun w=>⟨eS w.1,by change (JC r).unop (eS.symm (eS w.1))=0;rw [eS.symm_apply_apply];exact w.2⟩
      left_inv:=fun v=>kb (eS.apply_symm_apply v.1)
      right_inv:=fun w=>kb (eS.symm_apply_apply w.1)
      map_add':=fun u v=>kb (eS.symm.map_add u.1 v.1)
      map_smul':=fun c u=>kb (eS.symm.map_smul c u.1)}
   have:=hfr.1
   exact Module.Finite.equiv φ.symm
 · have hrg:ko ((JC r).unop.comp eS.symm.toLinearMap)=ko (JC r).unop:=by
    ext y;constructor
    · rintro ⟨f,rfl⟩;exact ⟨eS.symm f,rfl⟩
    · rintro ⟨g,rfl⟩;exact ⟨eS g,by change (JC r).unop (eS.symm (eS g))=_;rw [eS.symm_apply_apply]⟩
   rw [hrg];exact hfr.2.1
def rho:TRing →ₗ[ℂ] B where
 toFun x:=(qH x).unop 1
 map_add' x y:=by rw [map_add];rfl
 map_smul' c x:=by
  rw [kV,map_mul]
  change (qH x).unop ((qH (jh (algebraMap ℂ ARing c))).unop 1)=c • (qH x).unop 1
  rw [jY]
  have hc:(JC (algebraMap ℂ ARing c)).unop 1=c • (1:B):=by
   rw [show algebraMap ℂ ARing c=⟨bI (algebraMap ℂ B c),bL _⟩ from rfl,
    w9,mul_one,kV,mul_one]
  rw [hc,map_smul]
lemma wh (x y:TRing):rho (x*y)=(qH y).unop (rho x):=by
 change (qH (x*y)).unop 1=(qH y).unop ((qH x).unop 1)
 rw [map_mul];rfl
lemma jZ (b:B):rho (jh ⟨bI b,bL b⟩)=b:=by
 change (qH (jh ⟨bI b,bL b⟩)).unop 1=b
 rw [jY,w9,mul_one]
lemma zl:Kh rho:=fun b =>
 ⟨jh ⟨bI b,bL b⟩,jZ b⟩
def Qh:Ideal TRingᵐᵒᵖ :=
 kY ({kc (xT 0 - tT),kc (xT 1 - tT),kc (xT 2 - tT)}:Set TRingᵐᵒᵖ)
def vI (x:TRing):Prop:=kc x ∈ Qh
lemma j1:vI 0:=Qh.zero_mem
lemma vo {x y:TRing} (hx:vI x) (hy:vI y):vI (x+y):=Qh.add_mem hx hy
lemma Vx {x:TRing} (hx:vI x):vI (-x):=Qh.neg_mem hx
lemma jv {x:TRing} (hx:vI x) (y:TRing):vI (x*y) :=
 Qh.smul_mem (kc y) hx
lemma vj (j:Fin 3):vI (xT j - tT) :=
 k5 (by fin_cases j <;> simp)
lemma Vh {x:TRing} (hx:vI x):x ∈ jn:=by
 change kc x ∈ Qh at hx
 refine kP (p:=fun z _=>z.unop ∈ jn) ?_ ?_ ?_ ?_ hx
 · intro z hz;simp only [Kw,Kx] at hz
   rcases hz with rfl | rfl | rfl <;>
    exact jn.sub_mem (Qe _) (by
     change jh bJ ∈ qu 1;rw [jj,jf]
     simp [Jb,bJ,bI,tB])
 · exact jn.zero_mem
 · intro _ _ _ _ h1 h2;exact jn.add_mem h1 h2
 · intro c _ _ hy
   have h:=qN 1 (by rwa [Kd]) c.unop
   rwa [Kd] at h
lemma jF {x:TRing} (hx:vI x):rho x=0:=by
 change kc x ∈ Qh at hx
 refine kP (p:=fun z _=>rho z.unop=0) ?_ ?_ ?_ ?_ hx
 · intro z hz;simp only [Kw,Kx] at hz
   have hgen:∀ j:Fin 3,rho (xT j - tT)=0:=fun j=>by
    rw [map_sub,xT,tT]
    change (qH (jh (xA j))).unop 1 - (qH (jh bJ)).unop 1=0
    rw [jY,jY,VX,Je,map_one,mul_one,sub_self]
   rcases hz with rfl | rfl | rfl
   · exact hgen 0
   · exact hgen 1
   · exact hgen 2
 · exact map_zero rho
 · intro _ _ _ _ h1 h2;change rho (_+_)=0;rw [map_add,h1,h2,add_zero]
 · intro c z _ hz;change rho (z.unop*c.unop)=0;rw [wh,hz,map_zero]
lemma jr (x:TRing):vI x ↔ rho x=0:=by
 constructor
 · exact jF
 · intro h0
   have hred:∀ a:ARing,vI (jh a - jh ⟨bI (rho (jh a)),bL _⟩):=fun a=>by
    let term:(Fin 3 → ℤ) → ARing:=fun ν =>
     ⟨bG ν (a.1.coeff ν),fun ρ hρ=>by
      have hρν : ρ=ν:=by
       by_contra hne;exact (ks.mp hρ) (kl hne)
      have hmem : ν ∈ a.1.coeff.support:=by
       rw [ks] at hρ ⊢;rwa [hρν,bM,kT] at hρ
      rw [hρν,bM,kT];exact a.2 ν hmem⟩
    have hsum:a=∑ ν ∈ a.1.coeff.support,term ν:=by
     apply kb;apply bN;intro ρ
     have hs:(∑ ν ∈ a.1.coeff.support,bG ν (a.1.coeff ν)).coeff ρ =
      ∑ ν ∈ a.1.coeff.support,(ke ν (a.1.coeff ν)) ρ:=by
      induction a.1.coeff.support using kz with
      | empty=>simp
      | insert x s hx ih=>rw [km hx,bT,k1,ih,km hx];rfl
     have hcoe:(∑ ν ∈ a.1.coeff.support,term ν).1=∑ ν ∈ a.1.coeff.support,bG ν (a.1.coeff ν):=by
      induction a.1.coeff.support using kz with
      | empty=>simp
      | insert x s hx ih=>rw [km hx,km hx];exact congr_arg (fun z=>bG x (a.1.coeff x)+z) ih
     change a.1.coeff ρ=_;rw [hcoe,hs]
     by_cases hρ : ρ ∈ a.1.coeff.support
     · rw [kx ρ]
       · simp
       · intro ν _ hne;exact kl hne.symm
       · intro h;exact absurd hρ h
     · rw [kI.mp hρ]
       exact (kw fun ν hν=>kl (fun h : ρ=ν=>hρ (h ▸ hν))).symm
    have hsingle:∀ (n:ℕ) (ν : Fin 3 → ℤ) (b:B) (hns:bH ν=n)
     (hnn:∀ j,0 ≤ ν j) (hdb:tB^n ∣ b),
     ∃ rB:B,vI (jh ⟨bG ν b,fun ρ hρ=>by
      have hρν : ρ=ν:=by by_contra hne;exact (ks.mp hρ) (kl hne)
      rw [hρν,bM,kT];exact ⟨hnn,by rwa [hns]⟩⟩ -
      jh ⟨bI rB,bL rB⟩):=fun n=>by
     induction n with
     | zero =>
      intro ν b hns hnn _
      have hν0 : ν=0:=by
       ext j;have:=hnn 0;have:=hnn 1;have:=hnn 2
       fin_cases j <;> simp [bH] at hns ⊢ <;> omega
      subst hν0;exact ⟨b,by simp [bI,j1]⟩
     | succ n ih =>
      intro ν b hns hnn hdb
      obtain ⟨j,hj⟩:∃ j:Fin 3,1 ≤ ν j:=by
       by_contra hall;push Not at hall
       have:=hall 0;have:=hall 1;have:=hall 2;simp [bH] at hns;omega
      let μ : Fin 3 → ℤ:=ν - kp j 1
      have hμnn:∀ i,0 ≤ μ i:=fun i=>by
       by_cases hij:i=j
       · subst hij;simp [μ];omega
       · simp [μ,hij,hnn i]
      have hμns:bH μ=n:=by
       have:=hnn 0;have:=hnn 1;have:=hnn 2
       fin_cases j <;> simp [bH,μ] at hns hj ⊢ <;> omega
      obtain ⟨q,hq⟩:=hdb
      have hfac' : bG ν b=(xA j).1 *
       bG μ ((1 - algebraMap ℂ B (cOf μ+jy j)*tB)*(tB^n*q)):=by
       change bG ν b=bG (kp j 1) (jd (jy j) tB)*bG μ _
       rw [bO]
       congr 1
       · ext i;simp [μ]
       · rw [hq,pow_succ',bZ,add_comm (jy j) (cOf μ)]
         calc
          tB*tB^n*q=tB*(tB^n*q):=mul_assoc _ _ _
          _ = (jd (cOf μ+jy j) tB*(1 - algebraMap ℂ B (cOf μ+jy j)*tB))*(tB^n*q) :=
           congr_arg (·*(tB^n*q)) (qI (cOf μ+jy j)).symm
          _ = jd (cOf μ+jy j) tB*((1 - algebraMap ℂ B (cOf μ+jy j)*tB)*(tB^n*q)) :=
           mul_assoc _ _ _
      let wA:ARing:=⟨bG μ ((1 - algebraMap ℂ B (cOf μ+jy j)*tB)*(tB^n*q)),
       fun ρ hρ=>by
        have hρμ : ρ=μ:=by by_contra hne;exact (ks.mp hρ) (kl hne)
        rw [hρμ,bM,kT,hμns]
        exact ⟨hμnn,⟨(1 - algebraMap ℂ B (cOf μ+jy j)*tB)*q,by ring⟩⟩⟩
      let twA:ARing:=bJ*wA
      have hstep:vI (jh (xA j*wA) - jh twA):=by
       have:jh (xA j*wA) - jh twA=(xT j - tT)*jh wA:=by
        rw [xT,tT,← map_sub,← map_sub,← sub_mul,map_mul]
       rw [this];exact jv (vj j) _
      have hpow_step:jd (cOf μ) tB*((1 - algebraMap ℂ B (cOf μ+jy j)*tB)*(tB^n*q)) =
       tB^n*((jc (cOf μ)).unit⁻¹.val *
        (1 - algebraMap ℂ B (cOf μ+jy j)*tB)*tB*q):=by
       rw [b0 (cOf μ)];ring
      obtain ⟨rB,hrB⟩:=ih μ (jd (cOf μ) tB*((1 - algebraMap ℂ B (cOf μ+jy j)*tB)*(tB^n*q)))
       hμns hμnn ⟨_,hpow_step⟩
      refine ⟨rB,?_⟩
      have hsum_eq:jh ⟨bG ν b,fun ρ hρ=>by
       have hρν : ρ=ν:=by by_contra hne;exact (ks.mp hρ) (kl hne)
       rw [hρν,bM,kT];exact ⟨hnn,by rw [hns];exact ⟨q,hq⟩⟩⟩ -
       jh ⟨bI rB,bL rB⟩ =
       (jh (xA j*wA) - jh twA)+(jh twA - jh ⟨bI rB,bL rB⟩):=by
       have heq1:(⟨bG ν b,fun ρ hρ=>by
        have hρν : ρ=ν:=by by_contra hne;exact (ks.mp hρ) (kl hne)
        rw [hρν,bM,kT];exact ⟨hnn,by rw [hns];exact ⟨q,hq⟩⟩⟩:ARing) =
        xA j*wA:=kb hfac'
       rw [heq1];abel
      rw [hsum_eq];apply vo hstep
      have htw_eq:twA=⟨bG μ (jd (cOf μ) tB *
       ((1 - algebraMap ℂ B (cOf μ+jy j)*tB)*(tB^n*q))),fun ρ hρ=>by
        have hρμ : ρ=μ:=by by_contra hne;exact (ks.mp hρ) (kl hne)
        rw [hρμ,bM,kT,hμns]
        exact ⟨hμnn,⟨(jc (cOf μ)).unit⁻¹.val *
         (1 - algebraMap ℂ B (cOf μ+jy j)*tB)*tB*q,by rw [hpow_step]⟩⟩⟩ :=
       kb (by
        change bG 0 tB*bG μ _ = bG μ _
        rw [bO,zero_add])
      rw [htw_eq];exact hrB
    have hex_rB:∀ ν ∈ a.1.coeff.support,∃ rB:B,vI (jh (term ν) - jh ⟨bI rB,bL rB⟩) :=
     fun ν hν=>hsingle (bH ν) ν (a.1.coeff ν) rfl (a.2 ν hν).1 (a.2 ν hν).2
    choose rFn hrFn using hex_rB
    let rTot:B:=∑ ν ∈ a.1.coeff.support.attach,rFn ν.1 ν.2
    have htot:vI (jh a - jh ⟨bI rTot,bL rTot⟩):=by
     have h1:jh a=∑ ν ∈ a.1.coeff.support.attach,jh (term ν.1):=by
      conv_lhs=>rw [hsum]
      rw [map_sum,← XY a.1.coeff.support]
     have h2:jh ⟨bI rTot,bL rTot⟩ =
      ∑ ν ∈ a.1.coeff.support.attach,jh ⟨bI (rFn ν.1 ν.2),bL _⟩:=by
      have:(⟨bI rTot,bL rTot⟩:ARing) =
       ∑ ν ∈ a.1.coeff.support.attach,⟨bI (rFn ν.1 ν.2),bL _⟩:=by
       apply kb;apply bN;intro ρ
       dsimp only [rTot]
       have hs1:∀ (S' : Finset {ν // ν ∈ a.1.coeff.support}),
        (∑ ν ∈ S',(⟨bI (rFn ν.1 ν.2),bL _⟩:ARing)).1.coeff ρ =
        ∑ ν ∈ S',(bI (rFn ν.1 ν.2)).coeff ρ:=fun S'=>by
        induction S' using kz with
        | empty=>simp
        | insert x s hx ih =>
         rw [km hx,km hx]
         change (bI (rFn x.1 x.2) +
          (∑ y ∈ s,(⟨bI (rFn y.1 y.2),bL _⟩:ARing)).1).coeff ρ=_
         rw [bT,k1,ih]
       rw [hs1]
       by_cases hρ0 : ρ=0
       · subst hρ0;simp [bI,bM]
       · simp [bI,bM,kl hρ0]
      rw [this,map_sum]
     rw [h1,h2,← KJ]
     exact (by
      induction a.1.coeff.support.attach using kz with
      | empty=>exact j1
      | insert x s hx ih =>
       rw [km hx]
       exact vo (hrFn x.1 x.2) ih)
    have hreq:rTot=rho (jh a):=by
     have h0':=jF htot
     rw [map_sub,jZ] at h0'
     exact (sub_eq_zero.mp h0').symm
    rwa [← hreq]
   induction x using Kr with | _ r s =>
   obtain ⟨r',s',hfrac⟩:=vW r s
   rw [hfrac,wh] at h0
   have hr'0:rho (jh r')=0:=by
    have hm:=congr_arg (JC s'.1).unop h0
    rw [map_zero] at hm
    have hcomp:(JC s'.1).unop ((qH ((1:ARing) /ₒ s')).unop (rho (jh r')))=rho (jh r'):=by
     have:=congr_arg (fun L:(px ℂ B)ᵐᵒᵖ=>L.unop (rho (jh r')))
      (show qH ((1:ARing) /ₒ s')*qH (jh s'.1)=1 by rw [← map_mul,wl,map_one])
     simpa [jY] using this
    rwa [hcomp] at hm
   have hr'I:vI (jh r'):=by
    have:=hred r'
    rw [hr'0,show (⟨bI 0,bL 0⟩:ARing)=0 from
     kb (bN fun ρ=>by simp [bI,bM]),map_zero,sub_zero] at this
    exact this
   rw [hfrac];exact jv hr'I _
lemma VA (x:TRing):x*tT=tT*qF 0 x:=z1 x 0
lemma JW (x:TRing):tT*x=(qF 0).symm x*tT:=by
 have h:=VA ((qF 0).symm x)
 rw [(qF 0).apply_symm_apply] at h;exact h.symm
lemma J5 (n:ℕ) (x:TRing):tT^n*x=((qF 0).symm^n) x*tT^n:=by
 induction n generalizing x with
 | zero=>simp
 | succ n ih =>
  rw [pow_succ',mul_assoc,ih,← mul_assoc,JW,mul_assoc,← pow_succ']
  rw [pow_succ' (qF 0).symm n];rfl
lemma J0 {n:ℕ} {x:TRing} (h:vI (x*tT^n)):vI x:=by
 rw [jr] at h ⊢
 have hact:∀ (k:ℕ) (f:B),(qH (tT^k)).unop f=tB^k*f:=fun k f=>by
  induction k generalizing f with
  | zero=>simp
  | succ k ih =>
   rw [pow_succ,map_mul]
   change (qH tT).unop ((qH (tT^k)).unop f)=_
   rw [ih,tT,jY,Je,pow_succ'];ring
 rw [wh,hact] at h
 have:=Bh
 have htnz:tB^n ≠ 0:=pow_ne_zero n (fun hz=>by
  have:=congr_arg (fun z:B=>ka 1 z.1) hz;simp [tB] at this)
 exact (mul_eq_zero.mp h).resolve_left htnz
lemma Q0 {n:ℕ} {x:TRing} (hI:vI x) (ht:∃ y:TRing,x=tT^n*y) :
 ∃ z:TRing,vI z ∧ x=z*tT^n:=by
 obtain ⟨y,rfl⟩:=ht
 refine ⟨((qF 0).symm^n) y,?_,J5 n y⟩
 exact J0 (by rwa [← J5])
lemma JE (j:Fin 3) (f:B) :
 (qH (xT j - tT)).unop f=tB*(jd (jy j) f - f):=by
 rw [map_sub,xT,tT]
 change (qH (jh (xA j))).unop f - (qH (jh bJ)).unop f=_
 rw [jY,jY,VX,Je,mul_sub]
lemma vK (f:B) :
 (qH (xT 0 - tT)).unop f=0 ↔ ∃ c:ℂ,f=algebraMap ℂ B c:=by
 constructor
 · intro h
   rw [JE] at h
   have htnz:tB ≠ 0:=fun hz=>by
    have:=congr_arg (fun z:B=>ka 1 z.1) hz;simp [tB] at this
   have:=Bh
   have hd:jd (jy 0) f=f:=sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left htnz)
   refine ⟨ka 0 f.1,kb (Kc fun n=>?_)⟩
   cases n with
   | zero=>change ka 0 f.1=ka 0 (ku _);simp
   | succ k =>
    change ka (k+1) f.1=ka (k+1) (ku _)
    rw [Pj,if_neg (KN k)]
    by_contra hnz
    let S:Set ℕ:={m:ℕ | 1 ≤ m ∧ ka m f.1 ≠ 0}
    let m₀:=sInf S
    have hm₀ : m₀ ∈ S:=pE ⟨k+1,pn k,hnz⟩
    have hvan:∀ m:ℕ,1 ≤ m → m < m₀ → ka m f.1=0:=fun m h1 hlt=>by
     by_contra hc;exact not_le_of_gt hlt (pq ⟨h1,hc⟩)
    have hm₀_pos:1 ≤ m₀:=hm₀.1
    have hcoeff_eq:ka (m₀+1) (jl 1 f.1)=ka (m₀+1) f.1:=by
     have:=congr_arg (fun z:B=>ka (m₀+1) z.1) hd
     simpa [jd,jy,WF] using this
    rw [ju] at hcoeff_eq
    have hsum:∑ j ∈ kk (m₀+1),(m₀.choose j:ℂ)*(1:ℂ)^j *
     ka (m₀+1 - j) f.1 =
     ka (m₀+1) f.1+(m₀ : ℂ)*ka m₀ f.1:=by
     rw [pp]
     have h0t:(m₀.choose 0:ℂ)*(1:ℂ)^0*ka (m₀+1 - 0) f.1 =
      ka (m₀+1) f.1:=by simp
     rw [h0t,add_comm]
     congr 1
     rw [kx 0]
     · simp [P8]
     · intro j hj hne
       rw [kL] at hj
       have hj1:1 ≤ j:=by omega
       rw [show m₀+1 - (j+1)=m₀ - j by omega,hvan (m₀ - j) (by omega) (by omega),mul_zero]
     · intro hnot;exfalso;apply hnot;rw [kL];omega
    rw [hsum] at hcoeff_eq
    have hm0_zero:(m₀ : ℂ)*ka m₀ f.1=0:=by
     have:=sub_eq_zero.mpr hcoeff_eq;simpa using this
    exact (mul_ne_zero (kF.mpr (by omega)) hm₀.2) hm0_zero
 · rintro ⟨c,rfl⟩
   rw [JE,K4,sub_self,mul_zero]
lemma wa (W:Submodule ℂ B)
 (hstab:∀ w ∈ W,∀ x:TRing,(qH x).unop w ∈ W) (hne:W ≠ ⊥) :
 kr ℂ (B ⧸ W):=by
 classical
 have hex:∃ w ∈ W,w ≠ 0:=by
  by_contra hall;push Not at hall
  exact hne (eq_bot_iff.mpr fun w hw=>(pc ℂ).mpr (hall w hw))
 obtain ⟨w,hwW,hwnz⟩:=hex
 obtain ⟨k,u,hfac⟩:=v0 hwnz
 have htpow_sub:∀ b:B,tB^k*b ∈ W:=fun b=>by
  have h1:tB^k=w*u⁻¹.val:=by
   have ht:tB=⟨kj,zh⟩:=kb rfl
   rw [ht,hfac,mul_assoc,K2,mul_one]
  have h2:tB^k*b=(qH (jh ⟨bI (u⁻¹.val*b),bL _⟩)).unop w:=by
   rw [jY,w9,h1];ring
  rw [h2];exact hstab w hwW _
 let spanK:Finset (B ⧸ W):=(kk k).image fun m=>W.mkQ (tB^m)
 refine Module.Finite.of_fg_top ⟨spanK,eq_top_iff.mpr fun q _=>?_⟩
 obtain ⟨b,rfl⟩:=k4 W q
 have hb_split:b=(∑ m ∈ kk k,algebraMap ℂ B (ka m b.1)*tB^m) +
  (b - ∑ m ∈ kk k,algebraMap ℂ B (ka m b.1)*tB^m):=by abel
 rw [hb_split,Xf]
 have hrem_mem:b - ∑ m ∈ kk k,algebraMap ℂ B (ka m b.1)*tB^m ∈ W:=by
  have hvan:∀ m < k,ka m
   (b - ∑ i ∈ kk k,algebraMap ℂ B (ka i b.1)*tB^i).1=0:=fun m hm=>by
   change ka m (b.1 - (∑ i ∈ kk k,algebraMap ℂ B (ka i b.1)*tB^i).1)=0
   rw [map_sub]
   have hs:ka m (∑ i ∈ kk k,algebraMap ℂ B (ka i b.1)*tB^i).1 =
    ∑ i ∈ kk k,ka m (ku (ka i b.1)*kj^i):=by
    induction kk k using kz with
    | empty=>simp
    | insert a s ha ih =>
     rw [km ha,km ha]
     change ka m (_+_)=_;rw [map_add,ih];rfl
   rw [hs,kx m]
   · rw [mul_comm,KH,if_pos le_rfl,pa,XW,sub_self]
   · intro i _ hne
     rw [mul_comm,KH];split_ifs with hle
     · rw [Pj,if_neg (by omega)]
     · rfl
   · intro hnot;exact absurd (kL.mpr hm) hnot
  obtain ⟨q',hq',heq⟩:=qZ
   (b - ∑ i ∈ kk k,algebraMap ℂ B (ka i b.1)*tB^i).2 k hvan
  have:b - ∑ i ∈ kk k,algebraMap ℂ B (ka i b.1)*tB^i=tB^k*⟨q',hq'⟩ :=
   kb heq
  rw [this];exact htpow_sub ⟨q',hq'⟩
 rw [(kK W).mpr hrem_mem,add_zero]
 change W.mkQ (∑ m ∈ kk k,algebraMap ℂ B (ka m b.1)*tB^m) ∈ _
 rw [map_sum]
 refine Ka _ fun m hm=>?_
 have:W.mkQ (algebraMap ℂ B (ka m b.1)*tB^m) =
  ka m b.1 • W.mkQ (tB^m):=by
  rw [← kV,map_smul]
 rw [this]
 exact k9 _ _ (kQ (Ke.mpr (k2 _ hm)))
def RRing:Subring TRing where
 carrier:={x | ∃ c:ℂ,vI (x - algebraMap ℂ TRing c)}
 zero_mem':=⟨0,by simp [j1]⟩
 one_mem':=⟨1,by simp [j1]⟩
 add_mem':=fun {x y} ⟨c₁,h₁⟩ ⟨c₂,h₂⟩=>⟨c₁+c₂,by
  rw [show x+y - algebraMap ℂ TRing (c₁+c₂) =
   (x - algebraMap ℂ TRing c₁)+(y - algebraMap ℂ TRing c₂) by rw [map_add];abel]
  exact vo h₁ h₂⟩
 neg_mem':=fun {x} ⟨c,h⟩=>⟨-c,by
  rw [show -x - algebraMap ℂ TRing (-c)=-(x - algebraMap ℂ TRing c) by rw [map_neg];abel]
  exact Vx h⟩
 mul_mem':=fun {x y} ⟨c₁,h₁⟩ ⟨c₂,h₂⟩=>⟨c₁*c₂,by
  have:x*y - algebraMap ℂ TRing (c₁*c₂) =
   (x - algebraMap ℂ TRing c₁)*y+c₁ • (y - algebraMap ℂ TRing c₂):=by
   rw [map_mul,kV,sub_mul,mul_sub];abel
  rw [this];apply vo (jv h₁ y)
  rw [jr] at h₂ ⊢
  rw [map_smul,h₂,smul_zero]⟩
lemma qh {x:TRing} (hx:vI x):x ∈ RRing:=⟨0,by simpa using hx⟩
lemma v7 (x:TRing):x ∈ RRing ↔ ∀ y:TRing,vI y → vI (x*y):=by
 constructor
 · rintro ⟨c,hc⟩ y hy
   have h1:x*y=(x - algebraMap ℂ TRing c)*y+c • y:=by
    rw [kV,sub_mul,sub_add_cancel]
   rw [h1];apply vo (jv hc y)
   rw [jr] at hy ⊢;rw [map_smul,hy,smul_zero]
 · intro hall
   have h0:(qH (xT 0 - tT)).unop (rho x)=0:=by
    rw [← wh,← jr];exact hall _ (vj 0)
   obtain ⟨c,hc⟩:=(vK (rho x)).mp h0
   refine ⟨c,?_⟩
   rw [jr,map_sub,hc]
   have:rho (algebraMap ℂ TRing c)=algebraMap ℂ B c:=by
    rw [show algebraMap ℂ TRing c=jh ⟨bI (algebraMap ℂ B c),bL _⟩ from rfl]
    exact jZ _
   rw [this,sub_self]
def Wo:RRing →+* ℂ where
 toFun r:=ka 0 (rho r.1).1
 map_one':=by
  have:rho 1=1:=by
   rw [show (1:TRing)=jh ⟨bI 1,bL 1⟩ from (map_one jh).symm,jZ]
  simp [this]
 map_zero':=by simp
 map_add' a b:=by change ka 0 (rho (a.1+b.1)).1=_;rw [map_add];simp
 map_mul' a b:=by
  obtain ⟨c₁,h₁⟩:=a.2;obtain ⟨c₂,h₂⟩:=b.2
  have hval:∀ (x:RRing) (c:ℂ),vI (x.1 - algebraMap ℂ TRing c) →
   ka 0 (rho x.1).1=c:=fun x c h=>by
   have h0:=jF h
   rw [map_sub] at h0
   have hr:rho x.1=algebraMap ℂ B c:=by
    have:=sub_eq_zero.mp h0
    rwa [show rho (algebraMap ℂ TRing c)=algebraMap ℂ B c from by
     rw [show algebraMap ℂ TRing c=jh ⟨bI (algebraMap ℂ B c),bL _⟩ from rfl]
     exact jZ _] at this
   rw [hr];change ka 0 (ku c)=c;simp
  have h12:vI ((a*b).1 - algebraMap ℂ TRing (c₁*c₂)):=by
   change vI (a.1*b.1 - algebraMap ℂ TRing (c₁*c₂))
   have:a.1*b.1 - algebraMap ℂ TRing (c₁*c₂) =
    (a.1 - algebraMap ℂ TRing c₁)*b.1+c₁ • (b.1 - algebraMap ℂ TRing c₂):=by
    rw [map_mul,kV,sub_mul,mul_sub];abel
   rw [this];apply vo (jv h₁ b.1)
   rw [jr] at h₂ ⊢;rw [map_smul,h₂,smul_zero]
  rw [hval a c₁ h₁,hval b c₂ h₂,hval (a*b) (c₁*c₂) h12]
def IR:Ideal RRing:=PJ Wo
instance instIsTwoSided_IR:IR.IsTwoSided:=inferInstanceAs (PJ Wo).IsTwoSided
lemma vf (r:RRing):r ∈ IR ↔ vI r.1:=by
 obtain ⟨c,hc⟩:=r.2
 have heps:Wo r=c:=by
  have h0:=jF hc;rw [map_sub] at h0
  have hr:rho r.1=algebraMap ℂ B c:=by
   have:=sub_eq_zero.mp h0
   rwa [show rho (algebraMap ℂ TRing c)=algebraMap ℂ B c from by
    rw [show algebraMap ℂ TRing c=jh ⟨bI (algebraMap ℂ B c),bL _⟩ from rfl]
    exact jZ _] at this
  change ka 0 (rho r.1).1=c;rw [hr];change ka 0 (ku c)=c;simp
 constructor
 · intro h;change Wo r=0 at h;rw [heps] at h;rwa [h,map_zero,sub_zero] at hc
 · intro hI;change ka 0 (rho r.1).1=0;rw [jF hI];simp
lemma vz {r:RRing} (hr:r ∉ IR):IsUnit r:=by
 have hm:r.1 ∉ jn:=fun h=>by
  obtain ⟨c,hc⟩:=r.2
  have hcm:algebraMap ℂ TRing c ∈ jn:=by
   have:=jn.sub_mem h (Vh hc);simpa using this
  have hc0:c=0:=by
   change jC 1 (jh (algebraMap ℂ ARing c))=0 at hcm
   rw [jT,Ks,jf,wS] at hcm
   exact hcm
  exact hr ((vf r).mpr (by rwa [hc0,map_zero,sub_zero] at hc))
 obtain ⟨u,hu⟩:=qv hm
 have hinv_R:u.inv ∈ RRing:=by
  obtain ⟨c,hc⟩:=r.2
  have hcnz:c ≠ 0:=fun hc0=>hr ((vf r).mpr (by rwa [hc0,map_zero,sub_zero] at hc))
  refine ⟨c⁻¹,?_⟩
  have:u.inv - algebraMap ℂ TRing c⁻¹=- (algebraMap ℂ TRing c⁻¹*(r.1 - algebraMap ℂ TRing c)*u.inv):=by
   have h1:r.1*u.inv=1:=hu ▸ u.val_inv
   calc
    u.inv - algebraMap ℂ TRing c⁻¹
     = algebraMap ℂ TRing c⁻¹*(algebraMap ℂ TRing c*u.inv - 1):=by
      rw [mul_sub,mul_one,← mul_assoc,← map_mul,inv_mul_cancel₀ hcnz,map_one,one_mul]
    _ = algebraMap ℂ TRing c⁻¹*(algebraMap ℂ TRing c*u.inv - r.1*u.inv):=by rw [h1]
    _ = -(algebraMap ℂ TRing c⁻¹*(r.1 - algebraMap ℂ TRing c)*u.inv):=by
     rw [← sub_mul,← mul_assoc,
      show algebraMap ℂ TRing c - r.1=-(r.1 - algebraMap ℂ TRing c) by abel,
      mul_neg (algebraMap ℂ TRing c⁻¹),neg_mul]
  rw [this];apply Vx;apply jv
  rw [← kV,jr,map_smul,jF hc,smul_zero]
 exact ⟨⟨r,⟨u.inv,hinv_R⟩,
  kb (by change r.1*u.inv=1;rw [← hu];exact u.val_inv),
  kb (by change u.inv*r.1=1;rw [← hu];exact u.inv_val)⟩,rfl⟩
instance instModuleRRingOpB:Module RRingᵐᵒᵖ B where
 smul r f:=(qH r.unop.1).unop f
 one_smul f:=by change (qH 1).unop f=f;simp
 mul_smul r s f:=by
  change (qH (s.unop.1*r.unop.1)).unop f=(qH r.unop.1).unop ((qH s.unop.1).unop f)
  rw [map_mul];rfl
 smul_zero _:=map_zero _
 smul_add _ f g:=map_add _ f g
 add_smul r s f:=by change (qH (r.unop.1+s.unop.1)).unop f=_;rw [map_add];rfl
 zero_smul f:=by change (qH 0).unop f=0;simp
lemma w5:IsNoetherian RRingᵐᵒᵖ B:=by
 classical
 have hmc:∀ W:ℕ →o Submodule RRingᵐᵒᵖ B,∃ N:ℕ,∀ n ≥ N,W N=W n:=fun W=>by
  by_cases hconst:∀ n:ℕ,∀ w ∈ W n,∃ c:ℂ,w=algebraMap ℂ B c
  · by_cases hall0:∀ n:ℕ,W n=⊥
    · exact ⟨0,fun n _=>by rw [hall0 0,hall0 n]⟩
    · push Not at hall0
      obtain ⟨N,hN⟩:=hall0
      obtain ⟨w,hwN,hwnz⟩:∃ w ∈ W N,w ≠ 0:=by
       by_contra h;push Not at h
       exact hN (eq_bot_iff.mpr fun w hw=>(pc RRingᵐᵒᵖ).mpr (h w hw))
      obtain ⟨c,rfl⟩:=hconst N w hwN
      have hcnz:c ≠ 0:=fun hc=>hwnz (by simp [hc])
      refine ⟨N,fun n hn=>le_antisymm (W.monotone hn) fun v hv=>?_⟩
      obtain ⟨d,rfl⟩:=hconst n v hv
      have:algebraMap ℂ B d =
       kc (⟨algebraMap ℂ TRing (d*c⁻¹),⟨d*c⁻¹,by simp [j1]⟩⟩:RRing) •
        algebraMap ℂ B c:=by
       change algebraMap ℂ B d=(qH (algebraMap ℂ TRing (d*c⁻¹))).unop (algebraMap ℂ B c)
       rw [show algebraMap ℂ TRing (d*c⁻¹) =
        jh ⟨bI (algebraMap ℂ B (d*c⁻¹)),bL _⟩ from rfl,
        jY,w9,← map_mul,mul_assoc,inv_mul_cancel₀ hcnz,mul_one]
      rw [this];exact (W N).smul_mem _ hwN
  · push Not at hconst
    obtain ⟨N,w,hwN,hwnconst⟩:=hconst
    let wI:Submodule ℂ B :=
     { carrier:={f | ∃ y:TRing,vI y ∧ (qH y).unop w=f}
       zero_mem':=⟨0,j1,by simp⟩
       add_mem':=fun {f₁ f₂} ⟨y₁,h₁,hf₁⟩ ⟨y₂,h₂,hf₂⟩ =>
        ⟨y₁+y₂,vo h₁ h₂,by rw [map_add];change (qH y₁).unop w+(qH y₂).unop w=_;rw [hf₁,hf₂]⟩
       smul_mem':=fun c {f} ⟨y,hy,hf⟩=>⟨c • y,by
        rw [jr] at hy ⊢;rw [map_smul,hy,smul_zero],
        by
         rw [kV,map_mul]
         change (qH y).unop ((qH (algebraMap ℂ TRing c)).unop w)=c • f
         rw [show algebraMap ℂ TRing c=jh ⟨bI (algebraMap ℂ B c),bL _⟩ from rfl,
          jY,w9,← kV,map_smul,hf]⟩}
    have hwI_ne:wI ≠ ⊥:=fun hbot=>by
     have hm:(qH (xT 0 - tT)).unop w ∈ wI:=⟨xT 0 - tT,vj 0,rfl⟩
     rw [hbot,pc] at hm
     obtain ⟨c,hc⟩:=(vK w).mp hm
     exact hwnconst c hc
    have hwI_le:∀ n ≥ N,∀ f ∈ wI,f ∈ W n:=fun n hn _ ⟨y,hy,hf⟩ =>
     hf ▸ (W n).smul_mem (kc ⟨y,qh hy⟩) (W.monotone hn hwN)
    have:=wa wI
     (fun _ ⟨y,hy,hf⟩ x=>⟨y*x,jv hy x,by rw [map_mul];change (qH x).unop ((qH y).unop w)=_;rw [hf]⟩) hwI_ne
    let toC (U:Submodule RRingᵐᵒᵖ B):Submodule ℂ (B ⧸ wI) :=
     { carrier:={q | ∃ b ∈ U,wI.mkQ b=q}
       zero_mem':=⟨0,U.zero_mem,map_zero _⟩
       add_mem':=fun {q₁ q₂} ⟨b₁,h₁,hq₁⟩ ⟨b₂,h₂,hq₂⟩=>⟨b₁+b₂,U.add_mem h₁ h₂,by rw [map_add,hq₁,hq₂]⟩
       smul_mem':=fun c {q} ⟨b,hb,hq⟩=>⟨kc ⟨algebraMap ℂ TRing c,⟨c,by simp [j1]⟩⟩ • b,
        U.smul_mem _ hb,by
         change wI.mkQ ((qH (algebraMap ℂ TRing c)).unop b)=c • q
         rw [show algebraMap ℂ TRing c=jh ⟨bI (algebraMap ℂ B c),bL _⟩ from rfl,
          jY,w9,← kV,map_smul,hq]⟩}
    let dFn:ℕ → ℕ:=fun k=>kq ℂ (toC (W (N+k)))
    have hbd:∀ k,dFn k ≤ kq ℂ (B ⧸ wI):=fun k=>X0 _
    let S:Set ℕ:=Kp dFn
    obtain ⟨k₀,hk₀⟩:∃ k₀,∀ k,dFn k ≤ dFn k₀:=by
     have hne:S.Nonempty:=⟨dFn 0,0,rfl⟩
     have hbdd:BddAbove S:=⟨kq ℂ (B ⧸ wI),by rintro _ ⟨k,rfl⟩;exact hbd k⟩
     obtain ⟨k₀,hk₀⟩:=X1 hne hbdd
     exact ⟨k₀,fun k=>hk₀.symm ▸ le_csSup hbdd ⟨k,rfl⟩⟩
    refine ⟨N+k₀,fun n hn=>le_antisymm (W.monotone hn) fun b hb=>?_⟩
    have hsub_le:toC (W (N+k₀)) ≤ toC (W n):=by
     rintro _ ⟨x,hx,rfl⟩;exact ⟨x,W.monotone hn hx,rfl⟩
    have heq_rank:kq ℂ (toC (W (N+k₀)))=kq ℂ (toC (W n)):=by
     apply le_antisymm (xE hsub_le)
     have hle:=hk₀ (n - N)
     dsimp only [dFn] at hle
     rwa [show N+(n - N)=n by omega] at hle
    have hsub_eq:toC (W (N+k₀))=toC (W n):=xF hsub_le heq_rank
    have hmem:wI.mkQ b ∈ toC (W (N+k₀)):=by rw [hsub_eq];exact ⟨b,hb,rfl⟩
    obtain ⟨a,ha,hab⟩:=hmem
    have hdiff:b - a ∈ wI:=(kK wI).mp (by
     change wI.mkQ (b - a)=0;rw [map_sub,hab,sub_self])
    have:b=a+(b - a):=by abel
    rw [this];exact (W (N+k₀)).add_mem ha (hwI_le (N+k₀) (by omega) _ hdiff)
 rw [isNoetherian_iff]
 exact (wellFoundedGT_iff_monotone_chain_condition.mpr hmc).wf
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 80000 in
lemma qT:IsNoetherianRing RRingᵐᵒᵖ:=by
 classical
 have:=j4.2
 have:=w5
 rw [isNoetherianRing_iff,isNoetherian_iff]
 refine (wellFoundedGT_iff_monotone_chain_condition.mpr fun J=>?_).wf
 let GT:ℕ →o Ideal TRingᵐᵒᵖ :=
  { toFun:=fun n=>kY ((fun r:RRingᵐᵒᵖ=>kc r.unop.1) '' (J n:Set RRingᵐᵒᵖ))
    monotone':=fun m n hmn=>xG (X2 (J.monotone hmn))}
 obtain ⟨N₁,hN₁⟩:=j6 ((isNoetherian_iff (R:=TRingᵐᵒᵖ) (M:=TRingᵐᵒᵖ)).mp inferInstance) GT
 let G:Ideal TRingᵐᵒᵖ:=GT N₁
 obtain ⟨S₀,hS₀⟩:=(inferInstance:IsNoetherian TRingᵐᵒᵖ TRingᵐᵒᵖ).noetherian G
 have hrepL:∀ g ∈ G,∃ (l:List (RRing × TRing)),(∀ p ∈ l,kc p.1 ∈ J N₁) ∧
  g.unop=(l.map fun p=>p.1.1*p.2).sum:=fun g hg=>by
  refine kP (p:=fun z _=>∃ l:List (RRing × TRing),
   (∀ p ∈ l,kc p.1 ∈ J N₁) ∧ z.unop=(l.map fun p=>p.1.1*p.2).sum) ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨r,hr,rfl⟩
    exact ⟨[(r.unop,1)],fun p hp=>by simp only [List.mem_singleton] at hp;subst hp;simpa using hr,by simp⟩
  · exact ⟨[],by simp,by simp⟩
  · rintro x y _ _ ⟨l₁,h₁,hx⟩ ⟨l₂,h₂,hy⟩
    exact ⟨l₁ ++ l₂,fun p hp=>(List.mem_append.mp hp).elim (h₁ p) (h₂ p),by
     change x.unop+y.unop=_;rw [hx,hy,List.map_append,List.sum_append]⟩
  · rintro c x _ ⟨l,hl,hx⟩
    refine ⟨l.map fun p=>(p.1,p.2*c.unop),fun p hp=>by
     obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hp;exact hl q hq,?_⟩
    change x.unop*c.unop=_
    rw [hx]
    have hml:∀ l' : List (RRing × TRing),
     (l'.map fun p=>p.1.1*p.2).sum*c.unop =
     ((l'.map fun p=>(p.1,p.2*c.unop)).map fun p=>p.1.1*p.2).sum:=fun l'=>by
     induction l' with
     | nil=>simp
     | cons a t ih =>
      simp only [List.map_cons,List.sum_cons,add_mul,mul_assoc]
      exact congr_arg (a.1.1*(a.2*c.unop)+·) ih
    exact hml l
 choose lFn hlFn_mem hlFn_eq using fun g:S₀=>hrepL g.1 (by rw [← hS₀];exact kQ g.2)
 let gens:List RRing:=(S₀.attach.toList.flatMap fun g=>(lFn g).map Prod.fst)
 let k:=gens.length
 let gVec:Fin k → RRing:=fun i=>gens.get i
 have hg_mem:∀ i:Fin k,kc (gVec i) ∈ J N₁:=fun i=>by
  have hmem:gVec i ∈ gens:=List.get_mem _ _
  simp only [gens,List.mem_flatMap,List.mem_map] at hmem
  obtain ⟨g,_,p,hp,hpeq⟩:=hmem
  exact hpeq ▸ hlFn_mem g p hp
 have hG_span:∀ x:TRing,kc x ∈ G →
  ∃ t:Fin k → TRing,x=∑ i:Fin k,(gVec i).1*t i:=fun x hx=>by
  rw [← hS₀] at hx
  have hlist_span:∀ l:List (RRing × TRing),(∀ p ∈ l,p.1 ∈ gens) →
   ∃ t:Fin k → TRing,(l.map fun p=>p.1.1*p.2).sum=∑ i:Fin k,(gVec i).1*t i:=fun l=>by
   induction l with
   | nil=>intro _;exact ⟨0,by simp⟩
   | cons a rest ih =>
    intro hmem
    obtain ⟨t,ht⟩:=ih (fun p hp=>hmem p (List.mem_cons_of_mem _ hp))
    obtain ⟨i₀,hi₀⟩:=List.mem_iff_get.mp (hmem a (List.mem_cons_self ..))
    let eVec:Fin k → TRing:=kp (M:=fun _=>TRing) i₀ a.2
    refine ⟨t+eVec,?_⟩
    rw [List.map_cons,List.sum_cons,ht]
    have hsum_add:(∑ i:Fin k,(gVec i).1*(t+eVec) i) =
     (∑ i:Fin k,(gVec i).1*t i)+∑ i:Fin k,(gVec i).1*eVec i:=by
     rw [← kD];exact kd rfl fun i _=>mul_add _ _ _
    rw [hsum_add,add_comm (a.1.1*a.2)]
    congr 1;rw [kx i₀]
    · have hg_eq:gVec i₀=a.1:=hi₀
      rw [show (gVec i₀).1*eVec i₀=(gVec i₀).1*a.2 by simp [eVec],hg_eq]
    · intro i _ hne;simp [eVec,Pr hne]
    · intro h;exact absurd (pY i₀) h
  refine kP (p:=fun z _=>∃ t:Fin k → TRing,
   z.unop=∑ i:Fin k,(gVec i).1*t i) ?_ ?_ ?_ ?_ hx
  · intro g hg
    have hg' : g ∈ S₀:=Ke.mp hg
    rw [hlFn_eq ⟨g,hg'⟩]
    exact hlist_span (lFn ⟨g,hg'⟩) fun p hp =>
     List.mem_flatMap.mpr ⟨⟨g,hg'⟩,Finset.mem_toList.mpr (kU _ _),
      List.mem_map.mpr ⟨p,hp,rfl⟩⟩
  · exact ⟨0,by simp⟩
  · rintro _ _ _ _ ⟨t₁,h₁⟩ ⟨t₂,h₂⟩
    exact ⟨t₁+t₂,by change _+_ = _;rw [h₁,h₂,← kD];exact kd rfl fun i _=>(mul_add _ _ _).symm⟩
  · rintro c _ _ ⟨t,ht⟩
    exact ⟨fun i=>t i*c.unop,by
     change _*c.unop=_;rw [ht,kv];exact kd rfl fun i _=>mul_assoc _ _ _⟩
 letI:Module RRingᵐᵒᵖ TRing :=
  { smul:=fun r x=>x*r.unop.1
    one_smul:=fun x=>mul_one x
    mul_smul:=fun r s x=>(mul_assoc x s.unop.1 r.unop.1).symm
    smul_zero:=fun r=>zero_mul _
    smul_add:=fun r x y=>add_mul x y _
    add_smul:=fun r s x=>mul_add x _ _
    zero_smul:=fun x=>mul_zero x}
 let L:Submodule RRingᵐᵒᵖ TRing :=
  { carrier:={x | ∃ t:Fin k → TRing,(∀ i,vI (t i)) ∧ x=∑ i:Fin k,(gVec i).1*t i}
    zero_mem':=⟨0,fun _=>j1,by simp⟩
    add_mem':=fun {x₁ x₂} ⟨t₁,h₁,hx₁⟩ ⟨t₂,h₂,hx₂⟩=>⟨t₁+t₂,fun i=>vo (h₁ i) (h₂ i),by
     rw [hx₁,hx₂,← kD];exact kd rfl fun i _=>(mul_add _ _ _).symm⟩
    smul_mem':=fun r {x} ⟨t,ht,hx⟩=>⟨fun i=>t i*r.unop.1,fun i=>jv (ht i) r.unop.1,by
     change x*r.unop.1=_
     rw [hx,kv];exact kd rfl fun i _=>mul_assoc _ _ _⟩}
 let GM:Submodule RRingᵐᵒᵖ TRing :=
  { carrier:={x | kc x ∈ G}
    zero_mem':=G.zero_mem
    add_mem':=fun hx hy=>G.add_mem hx hy
    smul_mem':=fun r _ hx=>G.smul_mem (kc r.unop.1) hx}
 have hL_le_J:∀ n ≥ N₁,∀ x ∈ L,∃ r:RRing,r.1=x ∧ kc r ∈ J n:=fun n hn _ ⟨t,ht,hx⟩=>by
  rw [hx]
  refine ⟨∑ i:Fin k,gVec i*⟨t i,qh (ht i)⟩,?_,?_⟩
  · induction (K9:Finset (Fin k)) using kz with
    | empty=>simp
    | insert a s ha ih=>rw [km ha,km ha];exact congr_arg _ ih
  · change kc (∑ i:Fin k,gVec i*⟨t i,qh (ht i)⟩) ∈ J n
    have hsum_op:∀ s:Finset (Fin k),
     kc (∑ i ∈ s,gVec i*⟨t i,qh (ht i)⟩) ∈ J n:=fun s=>by
     induction s using kz with
     | empty=>simp
     | insert a s ha ih =>
      rw [km ha,KT]
      exact (J n).add_mem (by
       change kc (⟨t a,qh (ht a)⟩:RRing) • kc (gVec a) ∈ J n
       exact (J n).smul_mem _ (J.monotone hn (hg_mem a))) ih
    exact hsum_op K9
 let liftB:B → TRing:=fun b=>jh ⟨bI b,bL b⟩
 let φ : (Fin k → B) →ₗ[RRingᵐᵒᵖ] (TRing ⧸ L) :=
  { toFun:=fun f=>L.mkQ (∑ i:Fin k,(gVec i).1*liftB (f i))
    map_add':=fun f₁ f₂=>by
     rw [← map_add];congr 1
     rw [← kD]
     refine kd rfl fun i _=>?_
     have hlb:liftB (f₁ i+f₂ i)=liftB (f₁ i)+liftB (f₂ i):=by
      dsimp only [liftB];rw [← map_add];congr 1;exact kb (b4 0 _ _)
     change (gVec i).1*liftB (f₁ i+f₂ i)=_
     rw [hlb,mul_add]
    map_smul':=fun r f=>by
     change L.mkQ _ = r • L.mkQ _
     rw [← map_smul,pF,pF,Ku]
     change (∑ i,(gVec i).1*liftB ((qH r.unop.1).unop (f i))) -
      (∑ i,(gVec i).1*liftB (f i))*r.unop.1 ∈ L
     rw [kv,← KJ]
     refine ⟨fun i=>liftB ((qH r.unop.1).unop (f i)) - liftB (f i)*r.unop.1,fun i=>?_,?_⟩
     · rw [jr,map_sub,jZ,wh,jZ,sub_self]
     · exact kd rfl fun i _=>by rw [mul_sub,mul_assoc]}
 let imgG:Submodule RRingᵐᵒᵖ (TRing ⧸ L):=pW L.mkQ GM
 have himg_le:imgG ≤ ko φ:=by
  rintro _ ⟨x,hxG,rfl⟩
  obtain ⟨t,rfl⟩:=hG_span x hxG
  refine ⟨fun i=>rho (t i),?_⟩
  change L.mkQ _ = L.mkQ _
  rw [pF,pF,Ku]
  rw [← KJ]
  exact ⟨fun i=>liftB (rho (t i)) - t i,
   fun i=>(jr _).mpr (by rw [map_sub,jZ,sub_self]),
   kd rfl fun i _=>(mul_sub _ _ _).symm⟩
 haveI:IsNoetherian RRingᵐᵒᵖ (ko φ) :=
  isNoetherian_of_surjective φ.rangeRestrict (K8.mpr φ.surjective_rangeRestrict)
 haveI:IsNoetherian RRingᵐᵒᵖ imgG:=isNoetherian_of_injective
  (Submodule.inclusion himg_le) (Submodule.inclusion_injective himg_le)
 let JM:ℕ →o Submodule RRingᵐᵒᵖ imgG :=
  { toFun:=fun m =>
     { carrier:={q | ∃ r:RRing,kc r ∈ J (N₁+m) ∧ L.mkQ r.1=q.1}
       zero_mem':=⟨0,(J _).zero_mem,map_zero _⟩
       add_mem':=fun {q₁ q₂} ⟨r₁,h₁,hq₁⟩ ⟨r₂,h₂,hq₂⟩ =>
        ⟨r₁+r₂,(J _).add_mem h₁ h₂,by
         change L.mkQ (r₁.1+r₂.1)=q₁.1+q₂.1;rw [map_add,hq₁,hq₂]⟩
       smul_mem':=fun c {q} ⟨r,hr,hq⟩ =>
        ⟨r*c.unop,(J _).smul_mem c hr,by change L.mkQ (r.1*c.unop.1)=c • q.1;rw [← hq];exact map_smul L.mkQ c r.1⟩}
    monotone':=fun a b hab _ ⟨r,hr,hq⟩ =>
     ⟨r,J.monotone (by omega) hr,hq⟩}
 obtain ⟨M,hM⟩:=j6
  ((isNoetherian_iff (R:=RRingᵐᵒᵖ) (M:=imgG)).mp inferInstance) JM
 refine ⟨N₁+M,fun n hn=>le_antisymm (J.monotone hn) fun ro hro=>?_⟩
 set r:=ro.unop
 have hrG:r.1 ∈ GM:=by
  change kc r.1 ∈ GT N₁
  rw [hN₁ n (by omega)]
  exact k5 ⟨ro,hro,rfl⟩
 have hmem:(⟨L.mkQ r.1,⟨r.1,hrG,rfl⟩⟩:imgG) ∈ JM M:=by
  rw [hM (n - N₁) (by omega)]
  exact ⟨r,by rwa [show N₁+(n - N₁)=n by omega],rfl⟩
 obtain ⟨r',hr'J,heq⟩:=hmem
 have hdiff:r.1 - r'.1 ∈ L:=(kK L).mp (by
  change L.mkQ (r.1 - r'.1)=0;rw [map_sub,heq,sub_self])
 obtain ⟨d,hd_val,hdJ⟩:=hL_le_J (N₁+M) (by omega) (r.1 - r'.1) hdiff
 have hreq:r=r'+d:=kb (by change r.1=r'.1+d.1;rw [hd_val];abel)
 change kc r ∈ J (N₁+M)
 rw [hreq,KT];exact (J (N₁+M)).add_mem hr'J hdJ
def TI:Ideal TRing:=kY ({z:TRing | vI z}:Set TRing)
lemma zH {x:TRing} (hx:x ∈ TI) (y:TRing):x*y ∈ TI:=by
 refine kP (p:=fun z _=>z*y ∈ TI) ?_ ?_ ?_ ?_ hx
 · intro g hg;exact k5 (jv hg y)
 · simp
 · intro _ _ _ _ h1 h2;rw [add_mul];exact TI.add_mem h1 h2
 · intro c _ _ hz;change (c*_)*y ∈ TI;rw [mul_assoc];exact TI.smul_mem c hz
lemma Wk {x:TRing} (hx:vI x):x ∈ TI:=k5 hx
set_option maxHeartbeats 400000 in
lemma QO:∃ d:ℕ,1 ≤ d ∧ jn^d ≤ TI:=by
 classical
 haveI:=qT
 haveI:=j4.1
 letI:Module RRingᵐᵒᵖ TRing :=
  { smul:=fun r x=>x*r.unop.1
    one_smul:=fun x=>mul_one x
    mul_smul:=fun r s x=>(mul_assoc x s.unop.1 r.unop.1).symm
    smul_zero:=fun r=>zero_mul _
    smul_add:=fun r x y=>add_mul x y _
    add_smul:=fun r s x=>mul_add x _ _
    zero_smul:=fun x=>mul_zero x}
 have hnz:xT 0 - tT ≠ 0:=fun h=>by
  have h0:=congr_arg (vP 1) h
  rw [zz,QX 0,Q8,show vP 1 0=0 from by
   ext e;simp [vP,show jC 2 0=0 from map_zero _,
    show (qJ 1 (Kk (0:ARing ⧸ je 2)))=0 from by
     have:=K3 (0:ARing ⧸ je 2)
     have hmem:Kk (0:ARing ⧸ je 2) ∈ je 2 :=
      Ks.mp this
     exact (vk 1 (vt (by omega) hmem)).mpr hmem]] at h0
  have hc:=congr_arg (k3 (ke (1:Fin 4) 1)) h0
  have hne01:ke (0:Fin 4) (1:ℕ) ≠ ke (1:Fin 4) 1:=fun heq=>by
   have:=congr_arg (fun f:Fin 4 →₀ ℕ=>f 0) heq;simp at this
  simp [xD,hne01] at hc
 let emb:TRing →ₗ[RRingᵐᵒᵖ] RRingᵐᵒᵖ :=
  { toFun:=fun x=>kc ⟨(xT 0 - tT)*x,qh (jv (vj 0) x)⟩
    map_add':=fun x y=>kG (kb (mul_add _ x y))
    map_smul':=fun r x=>kG (kb (mul_assoc (xT 0 - tT) x r.unop.1).symm)}
 have hemb_inj:Ko emb:=fun x y h=>by
  have:=vL
  exact mul_left_cancel₀ hnz (congr_arg ky (congr_arg Kq h))
 have:IsNoetherian RRingᵐᵒᵖ RRingᵐᵒᵖ:=inferInstance
 have:IsNoetherian RRingᵐᵒᵖ TRing:=isNoetherian_of_injective emb hemb_inj
 let TI_R:Submodule RRingᵐᵒᵖ TRing :=
  { carrier:={x | x ∈ TI}
    zero_mem':=TI.zero_mem
    add_mem':=fun hx hy=>TI.add_mem hx hy
    smul_mem':=fun r _ hx=>zH hx r.unop.1}
 have:IsNoetherian RRingᵐᵒᵖ (TRing ⧸ TI_R) :=
  isNoetherian_of_surjective TI_R.mkQ (K8.mpr (Submodule.mkQ_surjective TI_R))
 let TI_C:Submodule ℂ TRing :=
  { carrier:={x | x ∈ TI}
    zero_mem':=TI.zero_mem
    add_mem':=fun hx hy=>TI.add_mem hx hy
    smul_mem':=fun c _ hx=>by rw [kV];exact TI.smul_mem _ hx}
 let qEquiv:(TRing ⧸ TI_C) ≃+ (TRing ⧸ TI_R) :=
  { toFun:=X3 (fun x=>TI_R.mkQ x) fun a b hab =>
     (Ku TI_R).mpr (by
      have h:=QuotientAddGroup.leftRel_apply.mp hab
      have h' : -(-a+b) ∈ TI_C:=TI_C.neg_mem h
      have heq:a - b=-(-a+b):=by abel
      rw [heq];exact h')
    invFun:=X3 (fun x=>TI_C.mkQ x) fun a b hab =>
     (Ku TI_C).mpr (by
      have h:=QuotientAddGroup.leftRel_apply.mp hab
      have h' : -(-a+b) ∈ TI_R:=TI_R.neg_mem h
      have heq:a - b=-(-a+b):=by abel
      rw [heq];exact h')
    left_inv:=fun q=>by obtain ⟨x,rfl⟩:=k4 TI_C q;rfl
    right_inv:=fun q=>by obtain ⟨x,rfl⟩:=k4 TI_R q;rfl
    map_add':=fun q₁ q₂=>by
     obtain ⟨x₁,rfl⟩:=k4 TI_C q₁
     obtain ⟨x₂,rfl⟩:=k4 TI_C q₂;rfl}
 have:kr ℂ (TRing ⧸ TI_C):=by
  have hnoethC:IsNoetherian ℂ (TRing ⧸ TI_C):=by
   have hmc:∀ V:ℕ →o Submodule ℂ (TRing ⧸ TI_C),∃ N:ℕ,∀ n ≥ N,V N=V n:=fun V=>by
    let VR:ℕ →o Submodule RRingᵐᵒᵖ (TRing ⧸ TI_R) :=
     { toFun:=fun n =>
        { carrier:={q | qEquiv.symm q ∈ V n}
          zero_mem':=by simp [(V n).zero_mem]
          add_mem':=fun ha hb=>by simp only [XH,map_add] at ha hb ⊢;exact (V n).add_mem ha hb
          smul_mem':=fun r q hq=>by
           obtain ⟨c,hc⟩:=r.unop.2
           have hr_eq:qEquiv.symm (r • q)=c • qEquiv.symm q:=by
            obtain ⟨x,rfl⟩:=k4 TI_R q
            change TI_C.mkQ (x*r.unop.1)=c • TI_C.mkQ x
            have:x*r.unop.1=x*(r.unop.1 - algebraMap ℂ TRing c)+c • x:=by
             rw [mul_sub,kV,p6];abel
            rw [this,map_add,show TI_C.mkQ (x*(r.unop.1 - algebraMap ℂ TRing c))=0 from
             (kK TI_C).mpr (TI.smul_mem x (Wk hc)),
             zero_add,map_smul]
           change qEquiv.symm (r • q) ∈ V n
           rw [hr_eq];exact (V n).smul_mem c hq}
       monotone':=fun _ _ hmn _ hq=>V.monotone hmn hq}
    obtain ⟨N,hN⟩:=j6
     ((isNoetherian_iff (R:=RRingᵐᵒᵖ) (M:=TRing ⧸ TI_R)).mp inferInstance) VR
    exact ⟨N,fun n hn=>SetLike.ext fun q=>by
     have h:qEquiv.symm (qEquiv q) ∈ V N ↔ qEquiv.symm (qEquiv q) ∈ V n :=
      congr_arg (fun U:Submodule RRingᵐᵒᵖ (TRing ⧸ TI_R)=>qEquiv q ∈ U) (hN n hn) |>.to_iff
     rwa [qEquiv.symm_apply_apply] at h⟩
   rw [isNoetherian_iff];exact (wellFoundedGT_iff_monotone_chain_condition.mpr hmc).wf
  exact Module.Finite.of_fg_top (hnoethC.noetherian ⊤)
 let dSub (k:ℕ):Submodule ℂ (TRing ⧸ TI_C) :=
  { carrier:={q | ∃ x ∈ jn^k,TI_C.mkQ x=q}
    zero_mem':=⟨0,(jn^k).zero_mem,map_zero _⟩
    add_mem':=fun {q₁ q₂} ⟨x₁,h₁,hq₁⟩ ⟨x₂,h₂,hq₂⟩=>⟨x₁+x₂,(jn^k).add_mem h₁ h₂,by rw [map_add,hq₁,hq₂]⟩
    smul_mem':=fun c {q} ⟨x,hx,hq⟩=>⟨c • x,by
     rw [kV];exact (jn^k).smul_mem _ hx,by rw [map_smul,hq]⟩}
 have hanti:∀ k,dSub (k+1) ≤ dSub k:=fun k _ ⟨x,hx,hq⟩ =>
  ⟨x,Pv (pl k) hx,hq⟩
 let rFn:ℕ → ℕ:=fun k=>kq ℂ (dSub (k+1))
 obtain ⟨k₀,hk₀⟩:=pE (s:=Kp rFn) ⟨rFn 0,0,rfl⟩
 let d:=k₀+1
 have hdeq:dSub (d+1)=dSub d:=by
  have h1:kq ℂ (dSub (d+1))=kq ℂ (dSub d) :=
   le_antisymm (xE (hanti d))
    (by have hle:sInf (Kp rFn) ≤ rFn (k₀+1):=pq ⟨k₀+1,rfl⟩;rw [← hk₀] at hle;exact hle)
  exact xF (hanti d) h1
 let TI_L:Submodule TRing TRing :=
  { carrier:={x | x ∈ TI}
    zero_mem':=TI.zero_mem
    add_mem':=fun hx hy=>TI.add_mem hx hy
    smul_mem':=fun c _ hx=>TI.smul_mem c hx}
 let P:Submodule TRing (TRing ⧸ TI_L):=pW TI_L.mkQ (jn^d:Submodule TRing TRing)
 have hPfg:P.FG:=Submodule.FG.map TI_L.mkQ ((inferInstance:IsNoetherian TRing TRing).noetherian (jn^d))
 have hPle:P ≤ jn • P:=by
  rintro _ ⟨x,hx,rfl⟩
  have hm:TI_C.mkQ x ∈ dSub (d+1):=by rw [hdeq];exact ⟨x,hx,rfl⟩
  obtain ⟨y,hy,hxy⟩:=hm
  have hdiff:x - y ∈ TI:=(kK TI_C).mp (by
   change TI_C.mkQ (x - y)=0;rw [map_sub,hxy,sub_self])
  have heq:TI_L.mkQ x=TI_L.mkQ y:=by
   rw [show x=y+(x - y) by abel,map_add,
    show TI_L.mkQ (x - y)=0 from (kK TI_L).mpr hdiff,add_zero]
  rw [heq]
  rw [qs jn d] at hy
  refine K0 hy ?_ ?_
  · intro u hu v hv
    change TI_L.mkQ (u • v) ∈ jn • P
    rw [map_smul];exact pf hu ⟨v,hv,rfl⟩
  · intro u v hu hv;rw [map_add];exact kW _ hu hv
 have hPbot:P=⊥:=JD P hPfg hPle
 exact ⟨d,pn k₀,fun x hx=>by
  have:TI_L.mkQ x ∈ P:=⟨x,hx,rfl⟩
  rw [hPbot,pc] at this
  exact (kK TI_L).mp this⟩
lemma Vs {a b:TRing} (ha:a ≠ 0) (hb:b ≠ 0) :
 ∃ (c d:TRing),c ≠ 0 ∧ c*a=d*b:=by
 classical
 have:=j4.1
 have:=vL
 let L:ℕ →o Ideal TRing :=
  { toFun:=fun k=>kY ((kk k).image (fun j=>a*b^j):Set TRing)
    monotone':=fun m n hmn=>xG (xv.mpr (X4 (P0 hmn)))}
 obtain ⟨N,hN⟩:=j6
  ((isNoetherian_iff (R:=TRing) (M:=TRing)).mp inferInstance) L
 have hmem:a*b^N ∈ L N:=by
  rw [hN (N+1) (pl N)]
  exact k5 (Ke.mpr (k2 _ (kL.mpr (po N))))
 have hrep:∃ t:ℕ → TRing,a*b^N=∑ j ∈ kk N,t j*(a*b^j):=by
  refine kP (p:=fun z _=>∃ t:ℕ → TRing,z=∑ j ∈ kk N,t j*(a*b^j))
   ?_ ?_ ?_ ?_ hmem
  · intro g hg
    obtain ⟨j,hj,rfl⟩:=Kv.mp (Ke.mp hg)
    refine ⟨fun k=>if k=j then 1 else 0,?_⟩
    rw [kx j]
    · simp
    · intro k _ hne;simp [hne]
    · intro h;exact absurd hj h
  · exact ⟨0,by simp⟩
  · rintro _ _ _ _ ⟨t₁,rfl⟩ ⟨t₂,rfl⟩
    exact ⟨fun k=>t₁ k+t₂ k,by rw [← kD];exact kd rfl fun k _=>(add_mul _ _ _).symm⟩
  · rintro c _ _ ⟨t,rfl⟩
    exact ⟨fun k=>c*t k,by change c*_ = _;rw [kB];exact kd rfl fun k _=>(mul_assoc _ _ _).symm⟩
 obtain ⟨t,ht⟩:=hrep
 let S:Set ℕ:={j | j < N ∧ t j ≠ 0}
 have hSne:S.Nonempty:=by
  by_contra hemp;rw [Set.not_nonempty_iff_eq_empty,Set.eq_empty_iff_forall_notMem] at hemp
  have h0:∑ j ∈ kk N,t j*(a*b^j)=0 :=
   kw fun j hj=>by
    have ht0:t j=0:=by by_contra hne;exact hemp j ⟨kL.mp hj,hne⟩
    rw [ht0,zero_mul]
  rw [h0] at ht
  exact mul_ne_zero ha (pow_ne_zero N hb) ht
 let j₀:=sInf S
 have hj₀ : j₀ ∈ S:=pE hSne
 have hj₀_lt:j₀ < N:=hj₀.1
 have hvan:∀ j < j₀,t j=0:=fun j hlt=>by
  by_contra hne;exact not_le_of_gt hlt (pq ⟨by omega,hne⟩)
 have hshift:a*b^N=(∑ j ∈ kk N,if j₀ ≤ j then t j*a*b^(j - j₀) else 0)*b^j₀:=by
  rw [ht,kv]
  refine kd rfl fun j _=>?_
  by_cases hle:j₀ ≤ j
  · rw [if_pos hle,mul_assoc,mul_assoc,← pow_add,show j - j₀+j₀=j by omega]
  · rw [if_neg hle,zero_mul,hvan j (by omega),zero_mul]
 have hcancel:a*b^(N - j₀) =
  ∑ j ∈ kk N,if j₀ ≤ j then t j*a*b^(j - j₀) else 0:=by
  apply mul_right_cancel₀ (pow_ne_zero j₀ hb)
  rw [mul_assoc,← pow_add,show N - j₀+j₀=N by omega,hshift]
 let tail:TRing:=∑ j ∈ kk N,if j₀ < j then t j*a*b^(j - j₀ - 1) else 0
 have hsplit:(∑ j ∈ kk N,if j₀ ≤ j then t j*a*b^(j - j₀) else 0) =
  t j₀*a+tail*b:=by
  rw [show tail*b=∑ j ∈ kk N,if j₀ < j then t j*a*b^(j - j₀) else 0 by
   dsimp only [tail];rw [kv];refine kd rfl fun j _=>?_
   split_ifs with hlt
   · rw [mul_assoc,← pow_succ,show j - j₀ - 1+1=j - j₀ by omega]
   · exact zero_mul b]
  rw [← Pn _ _ (kL.mpr hj₀_lt)]
  congr 1
  · simp
  · rw [← Pn _ (fun j=>if j₀ < j then t j*a*b^(j - j₀) else 0) (kL.mpr hj₀_lt)]
    simp only [lt_irrefl,↓reduceIte,zero_add]
    refine kd rfl fun j hj=>?_
    have hne:j ≠ j₀:=(Finset.mem_erase.mp hj).1
    by_cases hlt:j₀ < j
    · simp [hlt,le_of_lt hlt]
    · simp [hlt,show ¬(j₀ ≤ j) by omega]
 rw [hsplit] at hcancel
 refine ⟨t j₀,a*b^(N - j₀ - 1) - tail,hj₀.2,?_⟩
 rw [sub_mul,mul_assoc,← pow_succ,show N - j₀ - 1+1=N - j₀ by omega,hcancel]
 abel
def VZ (H:Ideal TRing):Submodule ℂ TRing where
 carrier:={z | ∃ l:List (TRing × TRing),(∀ p ∈ l,vI p.1 ∧ p.2 ∈ H) ∧
  z=(l.map fun p=>p.1*p.2).sum}
 zero_mem':=⟨[],by simp,by simp⟩
 add_mem':=fun {x y} ⟨l₁,h₁,hx⟩ ⟨l₂,h₂,hy⟩ =>
  ⟨l₁ ++ l₂,fun p hp=>(List.mem_append.mp hp).elim (h₁ p) (h₂ p),
   by rw [hx,hy,List.map_append,List.sum_append]⟩
 smul_mem':=fun c {x} ⟨l,hl,hx⟩=>by
  have hlist:∀ l' : List (TRing × TRing),
   c • (l'.map fun p=>p.1*p.2).sum=((l'.map fun p=>(c • p.1,p.2)).map fun p=>p.1*p.2).sum:=fun l'=>by
   induction l' with
   | nil=>simp
   | cons a rest ih=>simp [smul_add,smul_mul_assoc,ih]
  exact ⟨l.map fun p=>(c • p.1,p.2),fun p hp=>by
   obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hp
   refine ⟨?_,(hl q hq).2⟩
   rw [jr,map_smul,jF (hl q hq).1,smul_zero],
   by rw [hx];exact hlist l⟩
lemma zF {H:Ideal TRing} {i h:TRing} (hi:vI i) (hh:h ∈ H) :
 i*h ∈ VZ H :=
 ⟨[(i,h)],by simp [hi,hh],by simp⟩
set_option maxHeartbeats 600000 in
lemma zT (H:Ideal TRing) :
 ∃ (G:Finset TRing),(∀ g ∈ G,vI g ∧ g ∈ H) ∧
  ∀ x ∈ H,vI x → ∃ (c:G → ℂ),
   x - ∑ g ∈ G.attach,c g • g.1 ∈ VZ H:=by
 classical
 haveI:=j4.1
 by_cases hH:H=⊥
 · exact ⟨∅,by simp,fun x hx _=>⟨fun g=>(nomatch g.2),by
    rw [hH,pc] at hx;subst hx;simp⟩⟩
 · have hex:∃ h ∈ H,h ≠ 0:=by
    by_contra hall;push Not at hall
    exact hH (eq_bot_iff.mpr fun x hx=>(pc TRing).mpr (hall x hx))
   obtain ⟨h,hhH,hhnz⟩:=hex
   obtain ⟨S,hS⟩:=(inferInstance:IsNoetherian TRing TRing).noetherian H
   have hore_s:∀ s:S,∃ (b c:TRing),b ≠ 0 ∧ b*s.1=c*h:=fun s=>by
    by_cases hs0:s.1=0
    · haveI:Nontrivial TRing:=vL.toNontrivial
      exact ⟨1,0,zero_ne_one.symm,by simp [hs0]⟩
    · exact Vs hs0 hhnz
   choose bFn cFn hb_nz hbc_eq using hore_s
   have hW_s:∀ s:S,∃ (W:Finset TRing),∀ b:B,∃ (q:B) (α : W → ℂ),
    b=(qH (bFn s)).unop q+∑ w ∈ W.attach,α w • rho w.1:=fun s=>by
    haveI:=(Qd (hb_nz s)).2
    obtain ⟨Q,hQ⟩:=Module.Finite.fg_top (R:=ℂ) (M:=B ⧸ ko (qH (bFn s)).unop)
    choose liftQ hliftQ using fun q:Q =>
     zl (Kk q.1)
    let W:Finset TRing:=Q.attach.image liftQ
    refine ⟨W,fun b=>?_⟩
    have hmem:(ko (qH (bFn s)).unop).mkQ b ∈ kC ℂ (Q:Set _):=by
     rw [hQ];trivial
    rw [pr] at hmem
    obtain ⟨l,hl⟩:=hmem
    have hdiff:b - ∑ q ∈ Q.attach,l q • rho (liftQ q) ∈ ko (qH (bFn s)).unop:=by
     rw [← kK,← pF,map_sub,map_sum]
     have hsum_q:(∑ q ∈ Q.attach,(ko (qH (bFn s)).unop).mkQ (l q • rho (liftQ q))) =
      ∑ q ∈ Q.attach,l q • q.1:=by
      refine kd rfl fun q _=>?_
      rw [map_smul,hliftQ q];congr 1;exact K3 q.1
     rw [hsum_q]
     have hl' : (∑ q ∈ Q.attach,l q • q.1)=(ko (qH (bFn s)).unop).mkQ b:=by
      rw [← hl,ps,Ki]
      symm
      exact Km (fun q _=>kU Q q) (fun q _ hq=>by
       simp [kI.mp hq])
     rw [hl',sub_self]
    obtain ⟨q₀,hq₀⟩:=hdiff
    have hα_ex:∃ α : W → ℂ,(∑ w ∈ W.attach,α w • rho w.1)=∑ q ∈ Q.attach,l q • rho (liftQ q):=by
     refine ⟨fun w=>∑ q ∈ Q.attach,if liftQ q=w.1 then l q else 0,?_⟩
     simp_rw [PN]
     rw [Kg]
     refine kd rfl fun q _=>?_
     have hmemW:liftQ q ∈ W:=k2 liftQ (kU Q q)
     rw [kx ⟨liftQ q,hmemW⟩]
     · simp
     · intro w _ hne;have:liftQ q ≠ w.1:=fun heq=>hne (kb heq.symm);simp [this]
     · intro h;exact absurd (kU W ⟨liftQ q,hmemW⟩) h
    obtain ⟨α,hα⟩:=hα_ex
    exact ⟨q₀,α,by rw [hα,hq₀];abel⟩
   choose WFn hWFn using hW_s
   let V0Set:Finset B:=S.attach.biUnion fun s=>(WFn s).image fun w=>rho (w*s.1)
   let V0:Submodule ℂ B:=kC ℂ (V0Set:Set B)
   haveI:kr ℂ V0:=Module.Finite.of_fg_top (by
    let genV0:Finset V0:=V0Set.attach.image fun v=>(⟨v.1,kQ v.2⟩:V0)
    refine ⟨genV0,eq_top_iff.mpr fun ⟨b,hb⟩ _=>?_⟩
    refine kP (p:=fun z hz=>(⟨z,hz⟩:V0) ∈ kC ℂ (genV0:Set V0))
     ?_ ?_ ?_ ?_ hb
    · intro g hg
      exact kQ (Ke.mpr (Kv.mpr ⟨⟨g,hg⟩,kU _ _,rfl⟩))
    · exact pD _
    · intro _ _ _ _ h1 h2;exact kW _ h1 h2
    · intro c _ _ hz;exact k9 _ c hz)
   let V1:Submodule ℂ B:=V0.comap (qH h).unop
   haveI:kr ℂ V1:=by
    let f:V1 →ₗ[ℂ] V0 :=
     { toFun:=fun v=>⟨(qH h).unop v.1,v.2⟩
       map_add':=fun _ _=>kb (map_add _ _ _)
       map_smul':=fun _ _=>kb (map_smul _ _ _)}
    have hker:kr ℂ (ki (qH h).unop):=(Qd hhnz).1
    obtain ⟨Sk,hSk⟩:=hker.fg_top
    obtain ⟨Sr,hSr⟩:=(inferInstance:kr ℂ (ko f)).fg_top
    choose liftR hliftR using fun y:Sr=>y.1.2
    let tot:Finset V1 :=
     (Sk.attach.image fun k=>⟨k.1.1,by change (qH h).unop k.1.1 ∈ V0;rw [k.1.2];exact V0.zero_mem⟩) ∪
     (Sr.attach.image liftR)
    refine Module.Finite.of_fg_top ⟨tot,eq_top_iff.mpr fun v _=>?_⟩
    have hrv:(⟨f v,⟨v,rfl⟩⟩:ko f) ∈ kC ℂ (Sr:Set _):=by rw [hSr];trivial
    rw [pr] at hrv
    obtain ⟨l,hl⟩:=hrv
    have hrem_ker:(qH h).unop (v - ∑ y ∈ Sr.attach,l y • liftR y).1=0:=by
     have hfv:f (v - ∑ y ∈ Sr.attach,l y • liftR y)=0:=by
      rw [map_sub f,map_sum f]
      have h1:(∑ y ∈ Sr.attach,f (l y • liftR y))=∑ y ∈ Sr.attach,l y • y.1.1 :=
       kd rfl fun y _=>by rw [map_smul,hliftR y]
      rw [h1]
      have h2:(∑ y ∈ Sr.attach,l y • y.1.1)=f v:=by
       have:=congr_arg ky hl
       rw [ps,Ki] at this
       have h3:(∑ y ∈ l.support,l y • y.1)=∑ y ∈ Sr.attach,l y • y.1 :=
        Km (fun y _=>kU Sr y) (fun y _ hy=>by simp [kI.mp hy])
       have h4:(∑ y ∈ Sr.attach,l y • y.1).1=∑ y ∈ Sr.attach,l y • y.1.1:=by
        induction Sr.attach using kz with
        | empty=>simp
        | insert a s ha ih =>
         rw [km ha,km ha]
         change l a • a.1.1+(∑ y ∈ s,l y • y.1).1=_;rw [ih]
       rw [← h4,← h3];exact this
      rw [h2,sub_self]
     exact congr_arg ky hfv
    have hkmem:(⟨(v - ∑ y ∈ Sr.attach,l y • liftR y).1,hrem_ker⟩:ki (qH h).unop) ∈
     kC ℂ (Sk:Set _):=by rw [hSk];trivial
    rw [pr] at hkmem
    obtain ⟨lk,hlk⟩:=hkmem
    have hk_eq:v - ∑ y ∈ Sr.attach,l y • liftR y =
     ∑ k ∈ Sk.attach,lk k • (⟨k.1.1,by change (qH h).unop k.1.1 ∈ V0;rw [k.1.2];exact V0.zero_mem⟩:V1):=by
     apply kb
     have:=congr_arg ky hlk
     rw [ps,Ki] at this
     have h3:(∑ k ∈ lk.support,lk k • k.1)=∑ k ∈ Sk.attach,lk k • k.1 :=
      Km (fun k _=>kU Sk k) (fun k _ hk=>by simp [kI.mp hk])
     have h4:(∑ k ∈ Sk.attach,lk k • k.1).1=∑ k ∈ Sk.attach,lk k • k.1.1:=by
      induction Sk.attach using kz with
      | empty=>simp
      | insert a s ha ih =>
       rw [km ha,km ha]
       change lk a • a.1.1+(∑ k ∈ s,lk k • k.1).1=_;rw [ih]
     have h5:(∑ k ∈ Sk.attach,lk k • (⟨k.1.1,by change (qH h).unop k.1.1 ∈ V0;rw [k.1.2];exact V0.zero_mem⟩:V1)).1 =
      ∑ k ∈ Sk.attach,lk k • k.1.1:=by
      induction Sk.attach using kz with
      | empty=>simp
      | insert a s ha ih =>
       rw [km ha,km ha]
       change lk a • a.1.1+(∑ k ∈ s,lk k • (⟨k.1.1,_⟩:V1)).1=_;rw [ih]
     rw [h5,← h4,← h3,this]
    have hv_eq:v=(v - ∑ y ∈ Sr.attach,l y • liftR y)+∑ y ∈ Sr.attach,l y • liftR y:=by abel
    rw [hv_eq,hk_eq]
    refine kW _
     (Ka _ fun k _=>k9 _ _ (kQ (Ke.mpr
      (Pp _ (k2 _ (kU _ k))))))
     (Ka _ fun y _=>k9 _ _ (kQ (Ke.mpr
      (Po _ (k2 _ (kU _ y))))))
   obtain ⟨U1,hU1⟩:=Module.Finite.fg_top (R:=ℂ) (M:=V1)
   choose liftU hliftU using fun v:U1=>zl v.1.1
   let raw:Finset TRing :=
    (S.attach.biUnion fun s=>(WFn s).image fun w=>w*s.1) ∪ (U1.attach.image fun v=>liftU v*h)
   have hraw_H:∀ r ∈ raw,r ∈ H:=fun r hr=>by
    rcases Xu.mp hr with hr1 | hr2
    · simp only [pP,Kv] at hr1
      obtain ⟨s,_,w,_,rfl⟩:=hr1
      exact H.smul_mem w (by rw [← hS];exact kQ s.2)
    · obtain ⟨v,_,rfl⟩:=Kv.mp hr2
      exact H.smul_mem (liftU v) hhH
   have hdecomp_raw:∀ x ∈ H,vI x → ∃ (c:raw → ℂ),
    x - ∑ r ∈ raw.attach,c r • r.1 ∈ VZ H:=fun x hxH hxI=>by
    rw [← hS] at hxH
    have hrepS:∃ t:S → TRing,x=∑ s ∈ S.attach,t s*s.1:=by
     refine kP (p:=fun z _=>∃ t:S → TRing,z=∑ s ∈ S.attach,t s*s.1)
      ?_ ?_ ?_ ?_ hxH
     · intro g hg
       refine ⟨fun s=>if s.1=g then 1 else 0,?_⟩
       rw [kx ⟨g,hg⟩]
       · simp
       · intro s _ hne;have:s.1 ≠ g:=fun heq=>hne (kb heq);simp [this]
       · intro hn;exact absurd (kU S ⟨g,hg⟩) hn
     · exact ⟨0,by simp⟩
     · rintro _ _ _ _ ⟨t₁,rfl⟩ ⟨t₂,rfl⟩
       exact ⟨fun s=>t₁ s+t₂ s,by rw [← kD];exact kd rfl fun s _=>(add_mul _ _ _).symm⟩
     · rintro c _ _ ⟨t,rfl⟩
       exact ⟨fun s=>c*t s,by change c*_ = _;rw [kB];exact kd rfl fun s _=>(mul_assoc _ _ _).symm⟩
    obtain ⟨t,rfl⟩:=hrepS
    have hstep_s:∀ s:S,∃ (q:TRing) (α : WFn s → ℂ) (u:TRing),
     vI u ∧ t s=u+q*bFn s+∑ w ∈ (WFn s).attach,α w • w.1:=fun s=>by
     obtain ⟨qB,α,hqB⟩:=hWFn s (rho (t s))
     obtain ⟨q,hq⟩:=zl qB
     let u:=t s - q*bFn s - ∑ w ∈ (WFn s).attach,α w • w.1
     refine ⟨q,α,u,?_,by dsimp only [u];abel⟩
     rw [jr];dsimp only [u]
     rw [map_sub,map_sub,wh,hq,map_sum]
     have:(∑ w ∈ (WFn s).attach,rho (α w • w.1))=∑ w ∈ (WFn s).attach,α w • rho w.1 :=
      kd rfl fun w _=>map_smul rho _ _
     rw [this,hqB];abel
    choose qFn αFn uFn hu_I ht_eq using hstep_s
    let qTot:TRing:=∑ s ∈ S.attach,qFn s*cFn s
    have hmain:(∑ s ∈ S.attach,t s*s.1) =
     (∑ s ∈ S.attach,uFn s*s.1)+qTot*h +
     ∑ s ∈ S.attach,∑ w ∈ (WFn s).attach,αFn s w • (w.1*s.1):=by
     calc
      (∑ s ∈ S.attach,t s*s.1)
       = ∑ s ∈ S.attach,(uFn s*s.1+(qFn s*cFn s)*h +
        ∑ w ∈ (WFn s).attach,αFn s w • (w.1*s.1)) :=
        kd rfl fun s _=>by
         rw [ht_eq s,add_mul,add_mul,mul_assoc (qFn s) (bFn s) s.1,hbc_eq s,← mul_assoc,kv]
         congr 1;exact kd rfl fun w _=>by rw [smul_mul_assoc]
      _ = (∑ s ∈ S.attach,uFn s*s.1)+(∑ s ∈ S.attach,qFn s*cFn s)*h +
       ∑ s ∈ S.attach,∑ w ∈ (WFn s).attach,αFn s w • (w.1*s.1):=by
       rw [kD,kD,kv]
    have hrho_q:rho qTot ∈ V1:=by
     change (qH h).unop (rho qTot) ∈ V0
     rw [← wh]
     have h0:=jF hxI
     rw [hmain,map_add,map_add] at h0
     have hu0:rho (∑ s ∈ S.attach,uFn s*s.1)=0:=by
      rw [map_sum];exact kw fun s _=>by
       rw [wh,jF (hu_I s),map_zero]
     rw [hu0,zero_add] at h0
     have:rho (qTot*h)=-(∑ s ∈ S.attach,∑ w ∈ (WFn s).attach,αFn s w • rho (w.1*s.1)):=by
      have hsum_r:rho (∑ s ∈ S.attach,∑ w ∈ (WFn s).attach,αFn s w • (w.1*s.1)) =
       ∑ s ∈ S.attach,∑ w ∈ (WFn s).attach,αFn s w • rho (w.1*s.1):=by
       rw [map_sum];exact kd rfl fun s _=>by
        rw [map_sum];exact kd rfl fun w _=>map_smul rho _ _
      rw [hsum_r] at h0;exact eq_neg_of_add_eq_zero_left h0
     rw [this];apply V0.neg_mem
     refine V0.sum_mem fun s _=>V0.sum_mem fun w _=>V0.smul_mem _ ?_
     exact kQ (Ke.mpr (pP.mpr
      ⟨s,kU _ _,k2 _ w.2⟩))
    have hU1_mem:(⟨rho qTot,hrho_q⟩:V1) ∈ kC ℂ (U1:Set V1):=by
     rw [hU1];trivial
    rw [pr] at hU1_mem
    obtain ⟨l,hl⟩:=hU1_mem
    let u0:TRing:=qTot - ∑ v ∈ U1.attach,l v • liftU v
    have hu0_I:vI u0:=by
     rw [jr];dsimp only [u0]
     rw [map_sub]
     have hsr:rho (∑ v ∈ U1.attach,l v • liftU v)=rho qTot:=by
      rw [map_sum]
      have h1:=congr_arg ky hl
      rw [ps,Ki] at h1
      have h3:(∑ v ∈ U1.attach,rho (l v • liftU v))=∑ v ∈ U1.attach,l v • v.1.1 :=
       kd rfl fun v _=>by rw [map_smul,hliftU v]
      rw [h3]
      have h4:(∑ v ∈ l.support,l v • v.1)=(∑ v ∈ U1.attach,l v • v.1) :=
       Km (fun v _=>kU U1 v) (fun v _ hv=>by simp [kI.mp hv])
      have h5:(∑ v ∈ U1.attach,l v • v.1).1=∑ v ∈ U1.attach,l v • v.1.1:=by
       induction U1.attach using kz with
       | empty=>simp
       | insert a s ha ih =>
        rw [km ha,km ha]
        change l a • a.1.1+(∑ v ∈ s,l v • v.1).1=_;rw [ih]
      rw [← h5,← h4];exact h1
     rw [hsr,sub_self]
    let cRaw:raw → ℂ:=fun r =>
     (∑ s ∈ S.attach,∑ w ∈ (WFn s).attach,if w.1*s.1=r.1 then αFn s w else 0) +
     (∑ v ∈ U1.attach,if liftU v*h=r.1 then l v else 0)
    refine ⟨cRaw,?_⟩
    have hcRaw_sum:(∑ r ∈ raw.attach,cRaw r • r.1) =
     (∑ s ∈ S.attach,∑ w ∈ (WFn s).attach,αFn s w • (w.1*s.1)) +
     (∑ v ∈ U1.attach,l v • (liftU v*h)):=by
     dsimp only [cRaw];simp_rw [add_smul];rw [kD]
     congr 1
     · simp_rw [PN]
       rw [Kg]
       refine kd rfl fun s _=>?_
       rw [Kg]
       refine kd rfl fun w _=>?_
       have hmw:w.1*s.1 ∈ raw:=Pp _ (pP.mpr
        ⟨s,kU _ _,k2 _ w.2⟩)
       rw [kx ⟨w.1*s.1,hmw⟩]
       · simp
       · intro r _ hne;have:w.1*s.1 ≠ r.1:=fun heq=>hne (kb heq.symm);simp [this]
       · intro hn;exact absurd (kU raw ⟨w.1*s.1,hmw⟩) hn
     · simp_rw [PN]
       rw [Kg]
       refine kd rfl fun v _=>?_
       have hmv:liftU v*h ∈ raw:=Po _ (k2 _ (kU _ v))
       rw [kx ⟨liftU v*h,hmv⟩]
       · simp
       · intro r _ hne;have:liftU v*h ≠ r.1:=fun heq=>hne (kb heq.symm);simp [this]
       · intro hn;exact absurd (kU raw ⟨liftU v*h,hmv⟩) hn
    have hdiff_eq:(∑ s ∈ S.attach,t s*s.1) - ∑ r ∈ raw.attach,cRaw r • r.1 =
     (∑ s ∈ S.attach,uFn s*s.1)+u0*h:=by
     rw [hmain,hcRaw_sum]
     have hu0_mul:u0*h=qTot*h - ∑ v ∈ U1.attach,l v • (liftU v*h):=by
      dsimp only [u0];rw [sub_mul]
      congr 1;rw [kv]
      exact kd rfl fun v _=>by
       change (l v • liftU v)*h=l v • (liftU v*h)
       rw [kV,kV,mul_assoc]
     rw [hu0_mul];abel
    rw [hdiff_eq]
    refine kW _ (Ka _ fun s _ =>
     zF (hu_I s) (by rw [← hS];exact kQ s.2))
     (zF hu0_I hhH)
   let IHH:Submodule ℂ TRing:=VZ H
   let imgRaw:Submodule ℂ (TRing ⧸ IHH):=kC ℂ ((raw.image IHH.mkQ:Finset _):Set _)
   let target:Submodule ℂ (TRing ⧸ IHH) :=
    { carrier:={q | ∃ x ∈ H,vI x ∧ IHH.mkQ x=q}
      zero_mem':=⟨0,H.zero_mem,j1,map_zero _⟩
      add_mem':=fun {q₁ q₂} ⟨x₁,h₁,i₁,hq₁⟩ ⟨x₂,h₂,i₂,hq₂⟩ =>
       ⟨x₁+x₂,H.add_mem h₁ h₂,vo i₁ i₂,by rw [map_add,hq₁,hq₂]⟩
      smul_mem':=fun c {q} ⟨x,hx,ix,hq⟩=>⟨c • x,by rw [kV];exact H.smul_mem _ hx,
       by rw [jr] at ix ⊢;rw [map_smul,ix,smul_zero],by rw [map_smul,hq]⟩}
   have hle_img:target ≤ imgRaw:=by
    rintro _ ⟨x,hxH,hxI,rfl⟩
    obtain ⟨c,hc⟩:=hdecomp_raw x hxH hxI
    have heq:IHH.mkQ x=∑ r ∈ raw.attach,c r • IHH.mkQ r.1:=by
     have h0:IHH.mkQ (x - ∑ r ∈ raw.attach,c r • r.1)=0 :=
      (kK IHH).mpr hc
     rw [map_sub,map_sum] at h0
     have:=sub_eq_zero.mp h0
     rw [this];exact kd rfl fun r _=>map_smul _ _ _
    rw [heq];refine Ka _ fun r _=>k9 _ _ ?_
    exact kQ (Ke.mpr (k2 _ r.2))
   haveI:kr ℂ imgRaw:=Module.Finite.of_fg_top (by
    let genR:Finset imgRaw:=(raw.image IHH.mkQ).attach.image fun q=>(⟨q.1,kQ q.2⟩:imgRaw)
    refine ⟨genR,eq_top_iff.mpr fun ⟨q,hq⟩ _=>?_⟩
    refine kP (p:=fun z hz=>(⟨z,hz⟩:imgRaw) ∈ kC ℂ (genR:Set imgRaw))
     ?_ ?_ ?_ ?_ hq
    · intro g hg
      exact kQ (Ke.mpr (Kv.mpr ⟨⟨g,hg⟩,kU _ _,rfl⟩))
    · exact pD _
    · intro _ _ _ _ h1 h2;exact kW _ h1 h2
    · intro c _ _ hz;exact k9 _ c hz)
   let targetSub:Submodule ℂ imgRaw :=
    { carrier:={q | q.1 ∈ target}
      zero_mem':=target.zero_mem
      add_mem':=fun ha hb=>target.add_mem ha hb
      smul_mem':=fun c _ ha=>target.smul_mem c ha}
   obtain ⟨G₀,hG₀⟩:=Module.Finite.fg_top (R:=ℂ) (M:=targetSub)
   have hliftG:∀ q:G₀,∃ g:TRing,g ∈ H ∧ vI g ∧ IHH.mkQ g=q.1.1.1:=fun q=>q.1.2
   choose gFn hgH hgI hgQ using hliftG
   let G:Finset TRing:=G₀.attach.image gFn
   refine ⟨G,fun g hg=>by obtain ⟨q,_,rfl⟩:=Kv.mp hg;exact ⟨hgI q,hgH q⟩,
    fun x hxH hxI=>?_⟩
   have hmemT:(⟨⟨IHH.mkQ x,hle_img ⟨x,hxH,hxI,rfl⟩⟩,⟨x,hxH,hxI,rfl⟩⟩:targetSub) ∈
    kC ℂ (G₀ : Set targetSub):=by rw [hG₀];trivial
   rw [pr] at hmemT
   obtain ⟨l,hl⟩:=hmemT
   let cG:G → ℂ:=fun g=>∑ q ∈ G₀.attach,if gFn q=g.1 then l q else 0
   refine ⟨cG,?_⟩
   rw [← kK IHH]
   change IHH.mkQ (x - ∑ g ∈ G.attach,cG g • g.1)=0
   rw [map_sub,map_sum]
   have hsum_eq:(∑ g ∈ G.attach,cG g • IHH.mkQ g.1)=∑ q ∈ G₀.attach,l q • q.1.1.1:=by
    dsimp only [cG];simp_rw [PN]
    rw [Kg]
    refine kd rfl fun q _=>?_
    have hmq:gFn q ∈ G:=k2 gFn (kU _ q)
    rw [kx ⟨gFn q,hmq⟩]
    · simp [hgQ q]
    · intro g _ hne;have:gFn q ≠ g.1:=fun heq=>hne (kb heq.symm);simp [this]
    · intro hn;exact absurd (kU G ⟨gFn q,hmq⟩) hn
   have hsum_mk:(∑ g ∈ G.attach,IHH.mkQ (cG g • g.1))=∑ q ∈ G₀.attach,l q • q.1.1.1:=by
    rw [← hsum_eq];exact kd rfl fun g _=>map_smul IHH.mkQ (cG g) g.1
   rw [hsum_mk]
   have hl' : (∑ q ∈ G₀.attach,l q • q.1.1.1)=IHH.mkQ x:=by
    have h1:(Finsupp.linearCombination ℂ (ky:G₀ → targetSub) l).1.1=IHH.mkQ x :=
     congr_arg (fun z:targetSub=>z.1.1) hl
    rw [ps,Ki] at h1
    have h2:(∑ q ∈ l.support,l q • q.1)=∑ q ∈ G₀.attach,l q • q.1 :=
     Km (fun q _=>kU G₀ q) (fun q _ hq=>by simp [kI.mp hq])
    have h3:(∑ q ∈ G₀.attach,l q • q.1).1.1=∑ q ∈ G₀.attach,l q • q.1.1.1:=by
     induction G₀.attach using kz with
     | empty=>simp
     | insert a s ha ih =>
      rw [km ha,km ha]
      change l a • a.1.1.1+(∑ q ∈ s,l q • q.1).1.1=_;rw [ih]
    rw [← h3,← h2];exact h1
   rw [hl',sub_self]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
lemma q8:IsNoetherianRing RRing:=by
 classical
 have:=j4.1
 rw [isNoetherianRing_iff,isNoetherian_iff]
 refine (wellFoundedGT_iff_monotone_chain_condition.mpr fun H=>?_).wf
 let HT:ℕ →o Ideal TRing :=
  { toFun:=fun n=>kY ((fun r:RRing=>r.1) '' (H n:Set RRing))
    monotone':=fun _ _ hmn=>xG (X2 (H.monotone hmn))}
 obtain ⟨N₁,hN₁⟩:=j6
  ((isNoetherian_iff (R:=TRing) (M:=TRing)).mp inferInstance) HT
 let H0:Ideal TRing:=HT N₁
 obtain ⟨G,hG_mem,hG_span⟩:=zT H0
 have hih_single:∀ n ≥ N₁,∀ g ∈ H0,∀ u:TRing,vI u →
  ∃ r:RRing,r.1=u*g ∧ r ∈ H n:=fun n hn g hg u hu=>by
  refine kP
   (p:=fun y _=>∀ u:TRing,vI u → ∃ r:RRing,r.1=u*y ∧ r ∈ H n)
   ?_ ?_ ?_ ?_ hg u hu
  · rintro _ ⟨r₀,hr₀,rfl⟩ u' hu'
    exact ⟨⟨u',qh hu'⟩*r₀,rfl,(H n).smul_mem _ (H.monotone hn hr₀)⟩
  · intro _ _;exact ⟨0,by simp,(H n).zero_mem⟩
  · rintro _ _ _ _ h1 h2 u' hu'
    obtain ⟨r₁,hr₁,hm₁⟩:=h1 u' hu';obtain ⟨r₂,hr₂,hm₂⟩:=h2 u' hu'
    exact ⟨r₁+r₂,by change r₁.1+r₂.1=_;rw [hr₁,hr₂,mul_add],(H n).add_mem hm₁ hm₂⟩
  · rintro c _ _ hy u' hu'
    obtain ⟨r₁,hr₁,hm₁⟩:=hy (u'*c) (jv hu' c)
    exact ⟨r₁,by rw [hr₁];exact mul_assoc u' c _,hm₁⟩
 have hIH_le:∀ n ≥ N₁,∀ z ∈ VZ H0,∃ r:RRing,r.1=z ∧ r ∈ H n:=fun n hn z ⟨l,hl,hz⟩=>by
  rw [hz]
  have hlist:∀ l' : List (TRing × TRing),(∀ p ∈ l',vI p.1 ∧ p.2 ∈ H0) →
   ∃ r:RRing,r.1=(l'.map fun p=>p.1*p.2).sum ∧ r ∈ H n:=fun l'=>by
   induction l' with
   | nil=>intro _;exact ⟨0,by simp,(H n).zero_mem⟩
   | cons a rest ih =>
    intro hl'
    have ha:=hl' a (List.mem_cons_self ..)
    obtain ⟨r₁,hr₁,hm₁⟩:=hih_single n hn a.2 ha.2 a.1 ha.1
    obtain ⟨r₂,hr₂,hm₂⟩:=ih (fun p hp=>hl' p (List.mem_cons_of_mem _ hp))
    exact ⟨r₁+r₂,by change r₁.1+r₂.1=_;rw [hr₁,hr₂];simp,(H n).add_mem hm₁ hm₂⟩
  exact hlist l hl
 let IHH:Submodule ℂ TRing:=VZ H0
 have hsmul_H:∀ (n:ℕ) (c:ℂ) (r:RRing),r ∈ H n →
  (⟨algebraMap ℂ TRing c,⟨c,by simp [j1]⟩⟩:RRing)*r ∈ H n :=
  fun n c r hr=>(H n).smul_mem _ hr
 have hfin_stab:∀ (N₀ : ℕ) (S:Finset TRing),N₁ ≤ N₀ →
  (∀ n ≥ N₀,∀ r ∈ H n,IHH.mkQ r.1 ∈ kC ℂ ((S.image IHH.mkQ:Finset _):Set _)) →
  ∃ m:ℕ,∀ n ≥ m,H m=H n:=fun N₀ S hN₀ hcover=>by
  let V:Submodule ℂ (TRing ⧸ IHH):=kC ℂ ((S.image IHH.mkQ:Finset _):Set _)
  haveI:kr ℂ V:=Module.Finite.of_fg_top (by
   let genV:Finset V:=(S.image IHH.mkQ).attach.image fun q=>(⟨q.1,kQ q.2⟩:V)
   refine ⟨genV,eq_top_iff.mpr fun ⟨q,hq⟩ _=>?_⟩
   refine kP (p:=fun z hz=>(⟨z,hz⟩:V) ∈ kC ℂ (genV:Set V))
    ?_ ?_ ?_ ?_ hq
   · intro g hg
     exact kQ (Ke.mpr (Kv.mpr ⟨⟨g,hg⟩,kU _ _,rfl⟩))
   · exact pD _
   · intro _ _ _ _ h1 h2;exact kW _ h1 h2
   · intro c _ _ hz;exact k9 _ c hz)
  let W (k:ℕ):Submodule ℂ V :=
   { carrier:={q | ∃ r ∈ H (N₀+k),IHH.mkQ r.1=q.1}
     zero_mem':=⟨0,(H _).zero_mem,map_zero _⟩
     add_mem':=fun {q₁ q₂} ⟨r₁,h₁,hq₁⟩ ⟨r₂,h₂,hq₂⟩ =>
      ⟨r₁+r₂,(H _).add_mem h₁ h₂,by
       change IHH.mkQ (r₁.1+r₂.1)=q₁.1+q₂.1;rw [map_add,hq₁,hq₂]⟩
     smul_mem':=fun c {q} ⟨r,hr,hq⟩ =>
      ⟨⟨algebraMap ℂ TRing c,⟨c,by simp [j1]⟩⟩*r,hsmul_H _ c r hr,by
       change IHH.mkQ (algebraMap ℂ TRing c*r.1)=c • q.1
       rw [← kV,map_smul,hq]⟩}
  let dFn:ℕ → ℕ:=fun k=>kq ℂ (W k)
  have hbdd:BddAbove (Kp dFn) :=
   ⟨kq ℂ V,by rintro _ ⟨k,rfl⟩;exact X0 _⟩
  obtain ⟨k₀,hk₀⟩:=X1 (s:=Kp dFn) ⟨dFn 0,0,rfl⟩ hbdd
  refine ⟨N₀+k₀,fun n hn=>le_antisymm (H.monotone hn) fun r hr=>?_⟩
  have hle:W k₀ ≤ W (n - N₀):=by
   rintro q ⟨r',hr',heq⟩
   exact ⟨r',H.monotone (by omega) hr',heq⟩
  have hreq:kq ℂ (W k₀)=kq ℂ (W (n - N₀)) :=
   le_antisymm (xE hle) (by
    have h1:dFn (n - N₀) ≤ dFn k₀:=hk₀.symm ▸ le_csSup hbdd ⟨n - N₀,rfl⟩
    exact h1)
  have heqW:W k₀=W (n - N₀):=xF hle hreq
  have hmem:(⟨IHH.mkQ r.1,hcover n (by omega) r hr⟩:V) ∈ W k₀:=by
   rw [heqW];exact ⟨r,by rwa [show N₀+(n - N₀)=n by omega],rfl⟩
  obtain ⟨r',hr',hrq⟩:=hmem
  have hdiff:r.1 - r'.1 ∈ VZ H0:=(kK IHH).mp (by
   change IHH.mkQ (r.1 - r'.1)=0;rw [map_sub,hrq,sub_self])
  obtain ⟨d,hd_val,hdH⟩:=hIH_le (N₀+k₀) (by omega) (r.1 - r'.1) hdiff
  have:r=r'+d:=kb (by change r.1=r'.1+d.1;rw [hd_val];abel)
  rw [this];exact (H (N₀+k₀)).add_mem hr' hdH
 have hmem_G:∀ x ∈ H0,vI x → IHH.mkQ x ∈ kC ℂ ((G.image IHH.mkQ:Finset _):Set _) :=
  fun x hxH hxI=>by
   obtain ⟨c,hc⟩:=hG_span x hxH hxI
   have h0:IHH.mkQ (x - ∑ g ∈ G.attach,c g • g.1)=0:=(kK IHH).mpr hc
   rw [map_sub,map_sum,sub_eq_zero] at h0
   rw [h0];refine Ka _ fun g _=>?_
   rw [map_smul]
   exact k9 _ _ (kQ (Ke.mpr (k2 _ g.2)))
 by_cases hunit:∃ N₂ ≥ N₁,∃ r₀ ∈ H N₂,¬ vI r₀.1
 · obtain ⟨N₂,hN₂,r₀,hr₀,hr₀_ni⟩:=hunit
   have hc₀ : Wo r₀ ≠ 0:=fun h0=>hr₀_ni ((vf r₀).mp h0)
   refine hfin_stab N₂ (insert r₀.1 G) hN₂ fun n hn r hr=>?_
   let α : ℂ:=Wo r*(Wo r₀)⁻¹
   let αR:RRing:=⟨algebraMap ℂ TRing α,⟨α,by simp [j1]⟩⟩
   let d:RRing:=r - αR*r₀
   have hdH:d ∈ H n:=(H n).sub_mem hr (hsmul_H n α r₀ (H.monotone hn hr₀))
   have hdH0:d.1 ∈ H0:=by
    have:H0=HT n:=hN₁ n (by omega)
    change d.1 ∈ HT N₁;rw [hN₁ n (by omega)];exact k5 ⟨d,hdH,rfl⟩
   have hdI:vI d.1:=(vf d).mp (by
    change Wo d=0
    dsimp only [d];rw [map_sub,map_mul]
    have hεα : Wo αR=α:=by
     change ka 0 (rho (algebraMap ℂ TRing α)).1=α
     rw [show algebraMap ℂ TRing α=jh ⟨bI (algebraMap ℂ B α),bL _⟩ from rfl,
      jZ];change ka 0 (ku α)=α;simp
    rw [hεα];dsimp only [α];rw [mul_assoc,inv_mul_cancel₀ hc₀,mul_one,sub_self])
   have hr_eq:r.1=α • r₀.1+d.1:=by
    change r.1=α • r₀.1+(r.1 - algebraMap ℂ TRing α*r₀.1)
    rw [kV];abel
   rw [hr_eq,map_add,map_smul]
   refine kW _ (k9 _ _ ?_) ?_
   · exact kQ (Ke.mpr (by simp))
   · exact xe (xv.mpr (X4 (XV _ _)))
      (hmem_G d.1 hdH0 hdI)
 · push Not at hunit
   refine hfin_stab N₁ G le_rfl fun n hn r hr =>
    hmem_G r.1 (by change r.1 ∈ HT N₁;rw [hN₁ n hn];exact k5 ⟨r,hr,rfl⟩) (hunit n hn r hr)
def qO (f:PowerSeries ℂ):PowerSeries ℂ :=
 KM fun n=>(-1:ℂ)^n*ka n f
lemma jP (f:PowerSeries ℂ) (n:ℕ) :
 ka n (qO f)=(-1:ℂ)^n*ka n f:=by
 simp [qO,Kt]
lemma JF {f:PowerSeries ℂ} (hf:f ∈ B):qO f ∈ B:=by
 intro r hr0 hr1
 exact (hf r hr0 hr1).congr fun n=>by
  simp [jg,jP,mul_div_assoc,norm_mul,norm_pow]
def jL:B ≃ₐ[ℂ] B where
 toFun b:=⟨qO b.1,JF b.2⟩
 invFun b:=⟨qO b.1,JF b.2⟩
 left_inv b:=kb (Kc fun n=>by
  simp only [jP,← mul_assoc,← pow_add,show n+n=2*n by omega,pow_mul];norm_num)
 right_inv b:=kb (Kc fun n=>by
  simp only [jP,← mul_assoc,← pow_add,show n+n=2*n by omega,pow_mul];norm_num)
 map_mul' a b:=kb (Kc fun n=>by
  change ka n (qO (a.1*b.1)) =
   ka n (qO a.1*qO b.1)
  rw [jP,k6,k6,kB]
  refine kd rfl fun p hp=>?_
  rw [jP,jP,← kt.mp hp,pow_add];ring)
 map_add' a b:=kb (Kc fun n=>by
  change ka n (qO (a.1+b.1))=_
  simp [jP,mul_add])
 commutes' c:=kb (Kc fun n=>by
  have hC:(algebraMap ℂ B c).1=ku c:=rfl
  change ka n (qO (algebraMap ℂ B c).1)=ka n (algebraMap ℂ B c).1
  rw [hC,jP]
  cases n with
  | zero=>simp
  | succ k=>simp [Pj])
lemma Jk:jL tB=-tB:=kb (Kc fun n=>by
 change ka n (qO kj)=ka n (-kj)
 rw [jP,map_neg,pO]
 split_ifs with h
 · rw [h];norm_num
 · simp)
lemma wc (c:ℂ) (b:B) :
 jL (jd c b)=jd (-c) (jL b):=by
 apply kb;apply Kc;intro n
 cases n with
 | zero =>
  change ka 0 (qO (jl c b.1)) =
   ka 0 (jl (-c) (qO b.1))
  rw [jP];simp [jk,jP]
 | succ k =>
  change ka (k+1) (qO (jl c b.1)) =
   ka (k+1) (jl (-c) (qO b.1))
  rw [jP,ju,ju,kB]
  refine kd rfl fun j hj=>?_
  rw [kL] at hj
  rw [jP]
  have hpow:(-1:ℂ)^j*(-1:ℂ)^(k+1 - j)=(-1:ℂ)^(k+1):=by
   rw [← pow_add,show j+(k+1 - j)=k+1 by omega]
  calc
   (-1:ℂ)^(k+1)*((k.choose j:ℂ)*c^j*ka (k+1 - j) b.1)
    = (k.choose j:ℂ)*(((-1:ℂ)^j*c^j)*((-1:ℂ)^(k+1 - j)*ka (k+1 - j) b.1)):=by
     rw [← hpow];ring
   _ = (k.choose j:ℂ)*(-c)^j*((-1:ℂ)^(k+1 - j)*ka (k+1 - j) b.1):=by
    rw [← mul_pow];ring
def v8 (μ : Fin 3 → ℂ) (ν : Fin 3 → ℤ):ℂ :=
 μ 0^(-ν 0)*μ 1^(-ν 1)*μ 2^(-ν 2)
lemma Qu (μ : Fin 3 → ℂ):v8 μ 0=1:=by simp [v8]
lemma Wn {μ : Fin 3 → ℂ} (hμ : ∀ j,μ j ≠ 0) (ν₁ ν₂ : Fin 3 → ℤ) :
 v8 μ (ν₁+ν₂)=v8 μ ν₁*v8 μ ν₂:=by
 simp only [v8,KC,neg_add,zpow_add₀ (hμ 0),zpow_add₀ (hμ 1),zpow_add₀ (hμ 2)];ring
lemma VD (μ : Fin 3 → ℂ) (j:Fin 3):v8 μ (kp j 1)=(μ j)⁻¹:=by
 fin_cases j <;> simp [v8]
def qn (μ : Fin 3 → ℂ) (hμ : ∀ j,μ j ≠ 0):SkewL →+* SkewLᵐᵒᵖ :=
 have hsz:∀ ν : Fin 3 → ℤ,bG ν (0:B)=0:=fun ν=>bN fun ρ=>by
  simp [bM]
 let fTerm (ν : Fin 3 → ℤ) (b:B):SkewL :=
  bG ν (algebraMap ℂ B (v8 μ ν) *
   (jc (cOf ν)).unit⁻¹.val*jd (cOf ν) (jL b))
 let fFun (a:SkewL):SkewL :=
  a.coeff.sum fun ν b=>fTerm ν b
 have hf_single:∀ ν b,fFun (bG ν b)=fTerm ν b:=fun ν b=>by
  change ((ke ν b).sum fTerm)=fTerm ν b
  exact kE (by simp [fTerm,hsz])
 have hf_add:∀ a₁ a₂,fFun (a₁+a₂)=fFun a₁+fFun a₂:=fun a₁ a₂ =>
  pb (fun _=>by simp [fTerm,hsz]) (fun ν b₁ b₂=>by simp [fTerm,map_add,mul_add,b4])
 have hf_mul:∀ a₁ a₂,fFun (a₁*a₂)=fFun a₂*fFun a₁:=fun a₁ a₂=>by
  have hL:fFun (a₁*a₂)=a₁.coeff.sum fun ν b₁=>a₂.coeff.sum fun μ' b₂ =>
   fTerm (ν+μ') (jd (cOf μ') b₁*b₂):=by
   change ((a₁.coeff.sum fun ν b₁=>a₂.coeff.sum fun μ' b₂ =>
    ke (ν+μ') (jd (cOf μ') b₁*b₂)).sum fTerm)=_
   rw [Kb (fun _=>by simp [fTerm,hsz]) (fun _ _ _=>by simp [fTerm,map_add,mul_add,b4])]
   refine kd rfl fun ν _=>?_;dsimp only
   rw [Kb (fun _=>by simp [fTerm,hsz]) (fun _ _ _=>by simp [fTerm,map_add,mul_add,b4])]
   refine kd rfl fun μ' _=>?_;dsimp only
   exact kE (by simp [fTerm,hsz])
  have hR:fFun a₂*fFun a₁=a₁.coeff.sum fun ν b₁=>a₂.coeff.sum fun μ' b₂ =>
   fTerm μ' b₂*fTerm ν b₁:=by
   dsimp only [fFun]
   rw [Xw]
   conv_rhs=>rw [Xv]
   refine kd rfl fun μ' _=>?_;dsimp only
   exact Xx _ _
  rw [hL,hR]
  refine kd rfl fun ν _=>kd rfl fun μ' _=>?_
  dsimp only [fTerm]
  rw [bO,add_comm μ' ν]
  congr 1
  have hinv_prod:(jc (cOf (ν+μ'))).unit⁻¹.val =
   jd (cOf ν) (jc (cOf μ')).unit⁻¹.val *
    (jc (cOf ν)).unit⁻¹.val:=by
   have hu1:=jc (cOf (ν+μ'))
   have hu2:=jc (cOf ν)
   have hu3:=jc (cOf μ')
   have hmul1:(1 - algebraMap ℂ B (cOf (ν+μ'))*tB) *
    (jd (cOf ν) hu3.unit⁻¹.val*hu2.unit⁻¹.val)=1:=by
    rw [cOf_add,← qA (cOf ν) (cOf μ')]
    have h1:jd (cOf ν) (1 - algebraMap ℂ B (cOf μ')*tB)*jd (cOf ν) hu3.unit⁻¹.val=1:=by
     rw [← map_mul,show (1 - algebraMap ℂ B (cOf μ')*tB)*hu3.unit⁻¹.val=1 from by
      calc
       _ = hu3.unit.val*hu3.unit⁻¹.val:=by rw [hu3.unit_spec]
       _ = 1:=K2 _,map_one]
    have h2:(1 - algebraMap ℂ B (cOf ν)*tB)*hu2.unit⁻¹.val=1:=by
     calc
      _ = hu2.unit.val*hu2.unit⁻¹.val:=by rw [hu2.unit_spec]
      _ = 1:=K2 _
    calc
     (1 - algebraMap ℂ B (cOf ν)*tB)*jd (cOf ν) (1 - algebraMap ℂ B (cOf μ')*tB) *
      (jd (cOf ν) hu3.unit⁻¹.val*hu2.unit⁻¹.val)
      = ((1 - algebraMap ℂ B (cOf ν)*tB)*hu2.unit⁻¹.val) *
       (jd (cOf ν) (1 - algebraMap ℂ B (cOf μ')*tB)*jd (cOf ν) hu3.unit⁻¹.val):=by ring
     _ = 1:=by rw [h1,h2,mul_one]
   calc
    hu1.unit⁻¹.val=hu1.unit⁻¹.val*1:=(mul_one _).symm
    _ = hu1.unit⁻¹.val*((1 - algebraMap ℂ B (cOf (ν+μ'))*tB) *
     (jd (cOf ν) hu3.unit⁻¹.val*hu2.unit⁻¹.val)):=by rw [hmul1]
    _ = (hu1.unit⁻¹.val*(1 - algebraMap ℂ B (cOf (ν+μ'))*tB)) *
     (jd (cOf ν) hu3.unit⁻¹.val*hu2.unit⁻¹.val):=(mul_assoc _ _ _).symm
    _ = jd (cOf ν) hu3.unit⁻¹.val*hu2.unit⁻¹.val:=by
     rw [show hu1.unit⁻¹.val*(1 - algebraMap ℂ B (cOf (ν+μ'))*tB)=1 from by
      calc
       _ = hu1.unit⁻¹.val*hu1.unit.val:=by rw [hu1.unit_spec]
       _ = 1:=K1 _,one_mul]
  rw [Wn hμ ν μ',map_mul (algebraMap ℂ B),hinv_prod,map_mul jL,
   map_mul (jd (cOf (ν+μ'))),map_mul (jd (cOf ν)),
   map_mul (jd (cOf ν)),K4,
   wc (cOf μ'),cOf_add,
   bZ,bZ,
   show cOf ν+cOf μ'=cOf μ'+cOf ν by ring]
  rw [show -cOf μ'+(cOf μ'+cOf ν)=cOf ν by ring]
  ring
 have h0_inv:(jc 0).unit⁻¹.val=1:=by
  have hu:=jc 0
  have h1:hu.unit.val=1:=by rw [hu.unit_spec];simp
  calc
   hu.unit⁻¹.val=hu.unit⁻¹.val*1:=(mul_one _).symm
   _ = hu.unit⁻¹.val*hu.unit.val:=by rw [h1]
   _ = 1:=K1 _
 { toFun:=fun a=>kc (fFun a)
   map_one':=kG (by
    change fFun (bG 0 1)=1
    rw [hf_single];dsimp only [fTerm]
    rw [Qu,map_one,j9,map_one,bS,one_mul,mul_one,h0_inv];rfl)
   map_zero':=kG (by simp [fFun])
   map_add':=fun a₁ a₂=>kG (hf_add a₁ a₂)
   map_mul':=fun a₁ a₂=>kG (hf_mul a₁ a₂)}
lemma wO (μ : Fin 3 → ℂ) (hμ : ∀ j,μ j ≠ 0) (a:SkewL) (ρ : Fin 3 → ℤ) :
 (qn μ hμ a).unop.coeff ρ =
  ∑ ν ∈ a.coeff.support,(ke ν
   (algebraMap ℂ B (v8 μ ν)*(jc (cOf ν)).unit⁻¹.val *
    jd (cOf ν) (jL (a.coeff ν)))) ρ:=by
 have hs:∀ (S:Finset (Fin 3 → ℤ)) (F:(Fin 3 → ℤ) → SkewL),
  (∑ ν ∈ S,F ν).coeff ρ=∑ ν ∈ S,(F ν).coeff ρ:=fun S F=>by
  classical induction S using kz with
  | empty=>simp
  | insert x s hx ih=>rw [km hx,km hx,bT,k1,ih]
 exact hs a.coeff.support _
lemma Va (μ : Fin 3 → ℂ) (hμ : ∀ j,μ j ≠ 0) {a:SkewL} (ha:a ∈ b3) :
 (qn μ hμ a).unop ∈ b3:=by
 intro ρ hρ
 have hsum:=wO μ hμ a ρ
 rw [ks,hsum] at hρ
 obtain ⟨ν,hν,hνne⟩:=pZ hρ
 have hρν : ρ=ν:=by by_contra hne;exact hνne (kl hne)
 rw [hρν]
 refine ⟨(ha ν hν).1,?_⟩
 have hcoeff_eq:(qn μ hμ a).unop.coeff ν =
  algebraMap ℂ B (v8 μ ν)*(jc (cOf ν)).unit⁻¹.val *
   jd (cOf ν) (jL (a.coeff ν)):=by
  rw [wO μ hμ a ν,kx ν]
  · simp
  · intro ν' _ hne;exact kl hne.symm
  · intro hn;exact absurd hν hn
 rw [hcoeff_eq]
 obtain ⟨q,hq⟩:=(ha ν hν).2
 have heps:tB^bH ν ∣ jL (a.coeff ν):=by
  rw [hq,map_mul,map_pow,Jk]
  exact ⟨(-1:B)^bH ν*jL q,by rw [show -tB=(-1:B)*tB by ring,mul_pow];ring⟩
 exact dvd_mul_of_dvd_right (b7 (cOf ν) _ _ heps) _
def zR (μ : Fin 3 → ℂ) (hμ : ∀ j,μ j ≠ 0):ARing →+* ARingᵐᵒᵖ where
 toFun a:=kc ⟨(qn μ hμ a.1).unop,Va μ hμ a.2⟩
 map_one':=kG (kb (congr_arg Kq (map_one (qn μ hμ))))
 map_zero':=kG (kb (congr_arg Kq (map_zero (qn μ hμ))))
 map_add' a b:=kG (kb (congr_arg Kq (map_add (qn μ hμ) a.1 b.1)))
 map_mul' a b:=kG (kb (congr_arg Kq (map_mul (qn μ hμ) a.1 b.1)))
lemma VL (μ : Fin 3 → ℂ) (hμ : ∀ j,μ j ≠ 0) (b:B) :
 (zR μ hμ ⟨bI b,bL b⟩).unop=⟨bI (jL b),bL _⟩:=by
 have hsz:bG (0:Fin 3 → ℤ) (0:B)=0:=bN fun ρ=>by simp [bM]
 have h0_inv:(jc 0).unit⁻¹.val=1:=by
  have hu:=jc 0
  have h1:hu.unit.val=1:=by rw [hu.unit_spec];simp
  calc
   hu.unit⁻¹.val=hu.unit⁻¹.val*1:=(mul_one _).symm
   _ = hu.unit⁻¹.val*hu.unit.val:=by rw [h1]
   _ = 1:=K1 _
 apply kb
 change ((ke (0:Fin 3 → ℤ) b).sum _)=bG 0 (jL b)
 rw [kE (by simp [hsz])]
 simp only [Qu,map_one,j9,bS,one_mul,h0_inv]
lemma Wz (μ : Fin 3 → ℂ) (hμ : ∀ j,μ j ≠ 0) :
 (zR μ hμ bJ).unop=-bJ:=by
 rw [show bJ=⟨bI tB,bL tB⟩ from rfl,VL,Jk]
 exact kb (bN fun ρ=>by change (bG 0 (-tB)).coeff ρ=-(bG 0 tB).coeff ρ;by_cases h : ρ=0 <;> simp [h,bM])
lemma Ww (μ : Fin 3 → ℂ) (hμ : ∀ j,μ j ≠ 0) (j:Fin 3) :
 (zR μ hμ (xA j)).unop=-(algebraMap ℂ ARing (μ j)⁻¹*xA j):=by
 have hsz:bG (kp j (1:ℤ)) (0:B)=0:=bN fun ρ=>by simp [bM]
 apply kb
 change ((ke (kp j 1) (jd (jy j) tB)).sum _)=_
 rw [kE (by simp [hsz])]
 have hμs:v8 μ (kp j 1)=(μ j)⁻¹:=VD μ j
 have hcS:cOf (kp j 1)=jy j:=by rw [wd,pH,one_mul]
 have hval:algebraMap ℂ B (v8 μ (kp j 1))*(jc (cOf (kp j 1))).unit⁻¹.val *
  jd (cOf (kp j 1)) (jL (jd (jy j) tB)) =
  -(algebraMap ℂ B (μ j)⁻¹*(jc (jy j)).unit⁻¹.val*tB):=by
  have hinv_eq:(jc (cOf (kp j 1))).unit⁻¹.val =
   (jc (jy j)).unit⁻¹.val :=
   congr_arg (fun c=>(jc c).unit⁻¹.val) hcS
  have hsig_eq:jd (cOf (kp j 1)) (jL (jd (jy j) tB))=-tB:=by
   calc
    jd (cOf (kp j 1)) (jL (jd (jy j) tB))
     = jd (jy j) (jd (-jy j) (jL tB)):=by rw [hcS,wc]
    _ = jd (jy j) (jd (-jy j) (-tB)):=by rw [Jk]
    _ = -(jd (jy j) (jd (-jy j) tB)):=by
     rw [map_neg (jd (-jy j)),map_neg (jd (jy j))]
    _ = -tB:=by rw [bZ,neg_add_cancel,bS]
  rw [hμs,hinv_eq,hsig_eq,mul_neg (algebraMap ℂ B (μ j)⁻¹*(jc (jy j)).unit⁻¹.val)]
 change bG (kp j 1) (algebraMap ℂ B (v8 μ (kp j 1)) *
  (jc (cOf (kp j 1))).unit⁻¹.val *
   jd (cOf (kp j 1)) (jL (jd (jy j) tB)))=_
 rw [hval]
 apply bN;intro ρ
 change (bG (kp j 1) (-(algebraMap ℂ B (μ j)⁻¹*(jc (jy j)).unit⁻¹.val*tB))).coeff ρ =
  -(bG 0 (algebraMap ℂ B (μ j)⁻¹)*bG (kp j 1) (jd (jy j) tB)).coeff ρ
 rw [bO,zero_add,wd,pH,one_mul,K4,
  b0 (jy j)]
 by_cases h : ρ=kp j 1
 · subst h;simp only [bM,kT];ring
 · simp [bM,kl h]
lemma Wh (μ : Fin 3 → ℂ) (hμ : ∀ j,μ j ≠ 0) (a:ARing) :
 Jb (zR μ hμ a).unop=Jb a:=by
 have hsum:=wO μ hμ a.1 0
 have h0_inv:(jc 0).unit⁻¹.val=1:=by
  have hu:=jc 0
  have h1:hu.unit.val=1:=by rw [hu.unit_spec];simp
  calc
   hu.unit⁻¹.val=hu.unit⁻¹.val*1:=(mul_one _).symm
   _ = hu.unit⁻¹.val*hu.unit.val:=by rw [h1]
   _ = 1:=K1 _
 change ka 0 ((qn μ hμ a.1).unop.coeff 0).1=ka 0 (a.1.coeff 0).1
 rw [hsum]
 by_cases h0:(0:Fin 3 → ℤ) ∈ a.1.coeff.support
 · rw [kx 0]
   · simp only [kT,Qu,map_one,j9,bS,one_mul,h0_inv]
     change ka 0 (qO (a.1.coeff 0).1)=_;simp [jP]
   · intro ν _ hne;exact kl (Ne.symm hne)
   · intro hn;exact absurd h0 hn
 · rw [kI.mp h0,kw fun ν hν =>
    kl (fun h=>h0 (by simpa [h] using hν))]
private lemma Q3 (μ : Fin 3 → ℂ) (hμ : ∀ j,μ j ≠ 0) (ν : Fin 3 → ℤ) (b:B) :
 algebraMap ℂ B (v8 (fun j=>(μ j)⁻¹) ν) *
  (jc (cOf ν)).unit⁻¹.val *
   jd (cOf ν) (jL (algebraMap ℂ B (v8 μ ν) *
    (jc (cOf ν)).unit⁻¹.val*jd (cOf ν) (jL b)))=b:=by
 have hmu_eq:v8 (fun j=>(μ j)⁻¹) ν*v8 μ ν=1:=by
  simp only [v8,inv_zpow]
  calc
   (μ 0^(-ν 0))⁻¹*(μ 1^(-ν 1))⁻¹*(μ 2^(-ν 2))⁻¹ *
    (μ 0^(-ν 0)*μ 1^(-ν 1)*μ 2^(-ν 2))
    = (μ 0^(-ν 0))⁻¹*μ 0^(-ν 0)*((μ 1^(-ν 1))⁻¹*μ 1^(-ν 1)) *
     ((μ 2^(-ν 2))⁻¹*μ 2^(-ν 2)):=by ring
   _ = 1:=by simp [mul_inv_cancel₀ (zpow_ne_zero (ν 0) (hμ 0)),
    mul_inv_cancel₀ (zpow_ne_zero (ν 1) (hμ 1)),
    mul_inv_cancel₀ (zpow_ne_zero (ν 2) (hμ 2))]
 have heps_inv:(jc (cOf ν)).unit⁻¹.val *
  jd (cOf ν) (jL (jc (cOf ν)).unit⁻¹.val)=1:=by
  have hu:=jc (cOf ν)
  have hprod:(1 - algebraMap ℂ B (cOf ν)*tB) *
   jd (cOf ν) (jL (1 - algebraMap ℂ B (cOf ν)*tB))=1:=by
   rw [map_sub jL,map_one jL,map_mul jL,K4 jL,Jk,
    mul_neg (algebraMap ℂ B (cOf ν)),sub_neg_eq_add,
    show 1+algebraMap ℂ B (cOf ν)*tB=1 - algebraMap ℂ B (-cOf ν)*tB by rw [map_neg];ring,
    qA (cOf ν) (-cOf ν),add_neg_cancel,map_zero,zero_mul,sub_zero]
  have hu1_eq:(1 - algebraMap ℂ B (cOf ν)*tB)*hu.unit⁻¹.val=1:=by
   calc
    (1 - algebraMap ℂ B (cOf ν)*tB)*hu.unit⁻¹.val
     = hu.unit.val*hu.unit⁻¹.val:=by rw [hu.unit_spec]
    _ = 1:=K2 _
  have hmul:(1 - algebraMap ℂ B (cOf ν)*tB) *
   jd (cOf ν) (jL (1 - algebraMap ℂ B (cOf ν)*tB)) *
   (hu.unit⁻¹.val*jd (cOf ν) (jL hu.unit⁻¹.val))=1:=by
   calc
    _ = ((1 - algebraMap ℂ B (cOf ν)*tB)*hu.unit⁻¹.val) *
     jd (cOf ν) (jL ((1 - algebraMap ℂ B (cOf ν)*tB)*hu.unit⁻¹.val)):=by
      rw [map_mul jL,map_mul (jd (cOf ν))];ring
    _ = 1:=by rw [hu1_eq,map_one,map_one,mul_one]
  rwa [hprod,one_mul] at hmul
 have heps_b:jd (cOf ν) (jL (jd (cOf ν) (jL b)))=b:=by
  rw [wc,bZ,neg_add_cancel,bS]
  exact jL.left_inv b
 have hstep_s:jd (cOf ν) (jL (algebraMap ℂ B (v8 μ ν) *
  (jc (cOf ν)).unit⁻¹.val*jd (cOf ν) (jL b))) =
  algebraMap ℂ B (v8 μ ν) *
   jd (cOf ν) (jL (jc (cOf ν)).unit⁻¹.val)*b:=by
  rw [map_mul jL,map_mul jL,K4 jL,
   map_mul (jd (cOf ν)),map_mul (jd (cOf ν)),
   K4 (jd (cOf ν)),heps_b]
 have hmid:algebraMap ℂ B (v8 (fun j=>(μ j)⁻¹) ν)*(jc (cOf ν)).unit⁻¹.val *
  (algebraMap ℂ B (v8 μ ν)*jd (cOf ν) (jL (jc (cOf ν)).unit⁻¹.val)*b) =
  algebraMap ℂ B (v8 (fun j=>(μ j)⁻¹) ν*v8 μ ν) *
   ((jc (cOf ν)).unit⁻¹.val *
    jd (cOf ν) (jL (jc (cOf ν)).unit⁻¹.val))*b:=by
  rw [map_mul];ring
 rw [hstep_s,hmid,hmu_eq,heps_inv,map_one,one_mul,one_mul]
lemma Vc (μ : Fin 3 → ℂ) (hμ : ∀ j,μ j ≠ 0) (a:ARing) :
 (zR (fun j=>(μ j)⁻¹) (fun j=>inv_ne_zero (hμ j)) (zR μ hμ a).unop).unop=a:=by
 have hsingle:∀ (ν : Fin 3 → ℤ) (b:B),
  (qn (fun j=>(μ j)⁻¹) (fun j=>inv_ne_zero (hμ j))
   (qn μ hμ (bG ν b)).unop).unop=bG ν b:=fun ν b=>by
  have hsz:bG ν (0:B)=0:=bN fun ρ=>by simp [bM]
  have h1:(qn μ hμ (bG ν b)).unop =
   bG ν (algebraMap ℂ B (v8 μ ν) *
    (jc (cOf ν)).unit⁻¹.val*jd (cOf ν) (jL b)):=by
   change (ke ν b).sum _ = _;exact kE (by simp [hsz])
  rw [h1]
  have h2:(qn (fun j=>(μ j)⁻¹) (fun j=>inv_ne_zero (hμ j))
   (bG ν (algebraMap ℂ B (v8 μ ν) *
    (jc (cOf ν)).unit⁻¹.val*jd (cOf ν) (jL b)))).unop =
   bG ν (algebraMap ℂ B (v8 (fun j=>(μ j)⁻¹) ν) *
    (jc (cOf ν)).unit⁻¹.val *
     jd (cOf ν) (jL (algebraMap ℂ B (v8 μ ν) *
      (jc (cOf ν)).unit⁻¹.val*jd (cOf ν) (jL b)))):=by
   change (ke ν _).sum _ = _;exact kE (by simp [hsz])
  rw [h2]
  exact congr_arg (bG ν) (Q3 μ hμ ν b)
 apply kb
 change (qn (fun j=>(μ j)⁻¹) (fun j=>inv_ne_zero (hμ j)) (qn μ hμ a.1).unop).unop=a.1
 have hexp:a.1=∑ ν ∈ a.1.coeff.support,bG ν (a.1.coeff ν):=by
  apply bN;intro ρ
  have hs:(∑ ν ∈ a.1.coeff.support,bG ν (a.1.coeff ν)).coeff ρ =
   ∑ ν ∈ a.1.coeff.support,(ke ν (a.1.coeff ν)) ρ:=by
   induction a.1.coeff.support using kz with
   | empty=>simp
   | insert x s hx ih=>rw [km hx,bT,k1,ih,km hx];rfl
  rw [hs]
  by_cases hρ : ρ ∈ a.1.coeff.support
  · rw [kx ρ]
    · simp
    · intro ν _ hne;exact kl hne.symm
    · intro h;exact absurd hρ h
  · rw [kI.mp hρ]
    exact (kw fun ν hν=>kl (fun h : ρ=ν=>hρ (h ▸ hν))).symm
 conv_lhs=>rw [hexp]
 conv_rhs=>rw [hexp]
 induction a.1.coeff.support using kz with
 | empty=>simp
 | insert x s hx ih =>
  rw [km hx,map_add]
  change (qn _ _ ((qn _ _ (bG x _)).unop+(qn _ _ (∑ y ∈ s,_)).unop)).unop=_
  rw [map_add];change _+_ = _;rw [hsingle,ih]
def v4 (μ : Fin 3 → ℂ) (hμ : ∀ j,μ j ≠ 0):TRing →+* TRingᵐᵒᵖ :=
 let f:ARing →+* TRingᵐᵒᵖ :=
  { toFun:=fun a=>kc (jh (zR μ hμ a).unop)
    map_one':=by change kc (jh (zR μ hμ 1).unop)=1;simp
    map_zero':=by change kc (jh (zR μ hμ 0).unop)=0;simp
    map_add':=fun a b=>by
     change kc (jh (zR μ hμ (a+b)).unop)=_
     rw [map_add,MulOpposite.unop_add,map_add,KT]
    map_mul':=fun a b=>by
     change kc (jh (zR μ hμ (a*b)).unop)=_
     rw [map_mul,p0,map_mul,pv]}
 qR f fun s=>by
  have hmem:(zR μ hμ s.1).unop ∈ Sn:=fun h0=>by
   have:=(jf _).mp h0
   rw [Wh] at this
   exact s.2 ((jf _).mpr this)
  refine ⟨⟨kc (jh (zR μ hμ s.1).unop),
   kc ((1:ARing) /ₒ ⟨(zR μ hμ s.1).unop,hmem⟩),?_,?_⟩,rfl⟩
  · apply kG;exact wl ⟨(zR μ hμ s.1).unop,hmem⟩
  · apply kG;exact j8 ⟨(zR μ hμ s.1).unop,hmem⟩
lemma wV (μ : Fin 3 → ℂ) (hμ : ∀ j,μ j ≠ 0) (a:ARing) :
 v4 μ hμ (jh a)=kc (jh (zR μ hμ a).unop) :=
 jU _ _ a
def zW (f:TRing →+* TRingᵐᵒᵖ):TRingᵐᵒᵖ →+* TRing where
 toFun x:=(f x.unop).unop
 map_one':=by simp
 map_zero':=by simp
 map_add' a b:=by simp
 map_mul' a b:=by change (f (b.unop*a.unop)).unop=_;rw [map_mul];rfl
def vR:TRing ≃+* TRingᵐᵒᵖ :=
 let hμ:=wY
 let hμi:∀ j,(lam j)⁻¹ ≠ 0:=fun j=>inv_ne_zero (hμ j)
 let fwd:=v4 lam hμ
 let bwd:=zW (v4 (fun j=>(lam j)⁻¹) hμi)
 have hcomp:∀ (ν : Fin 3 → ℂ) (hν : ∀ j,ν j ≠ 0),
  (zW (v4 (fun j=>(ν j)⁻¹) (fun j=>inv_ne_zero (hν j)))).comp (v4 ν hν) =
   pu TRing:=fun ν hν =>
  vy fun a=>by
   change (v4 (fun j=>(ν j)⁻¹) _ (v4 ν hν (jh a)).unop).unop=jh a
   rw [wV,pM,wV,pM,Vc]
 { toFun:=fwd
   invFun:=bwd
   left_inv:=fun x=>congr_arg (fun g:TRing →+* TRing=>g x) (hcomp lam hμ)
   right_inv:=fun y=>by
    have h:=congr_arg (fun g:TRing →+* TRing=>g y.unop) (hcomp (fun j=>(lam j)⁻¹) hμi)
    have heq:(fun j=>((lam j)⁻¹)⁻¹)=lam:=funext fun j=>inv_inv (lam j)
    change fwd (bwd y)=y
    apply kG
    dsimp only [fwd,bwd,zW]
    have h' : (v4 (fun j=>((lam j)⁻¹)⁻¹) (fun j=>inv_ne_zero (hμi j))
     (v4 (fun j=>(lam j)⁻¹) hμi y.unop).unop).unop=y.unop:=h
    have hfn:v4 (fun j=>((lam j)⁻¹)⁻¹) (fun j=>inv_ne_zero (hμi j))=v4 lam hμ:=by
     congr 1
    rwa [hfn] at h'
   map_mul':=fwd.map_mul'
   map_add':=fwd.map_add'}
lemma zV (a:ARing):vR (jh a)=kc (jh (zR lam wY a).unop) :=
 wV lam wY a
lemma wu (c:ℂ):vR (algebraMap ℂ TRing c)=kc (algebraMap ℂ TRing c):=by
 change vR (jh ⟨bI (algebraMap ℂ B c),bL _⟩)=_
 rw [zV,VL,K4];rfl
lemma Wb:vR tT=kc (-tT):=by
 rw [tT,zV,Wz,map_neg]
lemma V8 (j:Fin 3):vR (xT j)=kc (-(algebraMap ℂ TRing (lam j)⁻¹*xT j)):=by
 rw [xT,zV,Ww,map_neg,map_mul];rfl
def qQ:Ideal TRing :=
 kY ({xT 0 - algebraMap ℂ TRing (lam 0)*tT,
  xT 1 - algebraMap ℂ TRing (lam 1)*tT,
  xT 2 - algebraMap ℂ TRing (lam 2)*tT}:Set TRing)
lemma zC (j:Fin 3):xT j - algebraMap ℂ TRing (lam j)*tT ∈ qQ :=
 k5 (by fin_cases j <;> simp)
lemma qU (x:TRing):vI x ↔ (vR x).unop ∈ qQ:=by
 have hfwd:∀ z:TRing,vI z → (vR z).unop ∈ qQ:=fun z hz=>by
  change kc z ∈ Qh at hz
  refine kP (p:=fun w _=>(vR w.unop).unop ∈ qQ) ?_ ?_ ?_ ?_ hz
  · intro w hw;simp only [Kw,Kx] at hw
    have hgen:∀ j:Fin 3,(vR (xT j - tT)).unop ∈ qQ:=fun j=>by
     rw [map_sub,V8,Wb]
     change -(algebraMap ℂ TRing (lam j)⁻¹*xT j) - (-tT) ∈ qQ
     have : -(algebraMap ℂ TRing (lam j)⁻¹*xT j) - (-tT) =
      -(algebraMap ℂ TRing (lam j)⁻¹)*(xT j - algebraMap ℂ TRing (lam j)*tT):=by
      rw [neg_mul (algebraMap ℂ TRing (lam j)⁻¹),mul_sub,← mul_assoc,← map_mul,
       inv_mul_cancel₀ (wY j),map_one,one_mul];abel
     rw [this];exact qQ.smul_mem _ (zC j)
    rcases hw with rfl | rfl | rfl
    · exact hgen 0
    · exact hgen 1
    · exact hgen 2
  · change (vR 0).unop ∈ qQ;rw [map_zero];exact qQ.zero_mem
  · intro a b _ _ ha hb;change (vR (a.unop+b.unop)).unop ∈ qQ;rw [map_add];exact qQ.add_mem ha hb
  · intro c a _ ha
    change (vR (a.unop*c.unop)).unop ∈ qQ
    rw [map_mul]
    exact qQ.smul_mem (vR c.unop).unop ha
 have hbwd:∀ y ∈ qQ,vI (vR.symm (kc y)):=fun y hy=>by
  refine kP (p:=fun w _=>vI (vR.symm (kc w))) ?_ ?_ ?_ ?_ hy
  · intro w hw;simp only [Kw,Kx] at hw
    have hgen:∀ j:Fin 3,vI (vR.symm (kc (xT j - algebraMap ℂ TRing (lam j)*tT))):=fun j=>by
     have hcalc:vR (-(algebraMap ℂ TRing (lam j)*(xT j - tT))) =
      kc (xT j - algebraMap ℂ TRing (lam j)*tT):=by
      rw [map_neg,map_mul,wu,map_sub,V8,Wb]
      apply kG
      change -((-(algebraMap ℂ TRing (lam j)⁻¹*xT j) - (-tT))*algebraMap ℂ TRing (lam j)) =
       xT j - algebraMap ℂ TRing (lam j)*tT
      calc
       -((-(algebraMap ℂ TRing (lam j)⁻¹*xT j) - (-tT))*algebraMap ℂ TRing (lam j))
        = (algebraMap ℂ TRing (lam j)⁻¹*xT j)*algebraMap ℂ TRing (lam j) -
         tT*algebraMap ℂ TRing (lam j):=by
         rw [sub_neg_eq_add,add_mul,neg_mul (algebraMap ℂ TRing (lam j)⁻¹*xT j)];abel
       _ = (algebraMap ℂ TRing (lam j)⁻¹*algebraMap ℂ TRing (lam j))*xT j -
        algebraMap ℂ TRing (lam j)*tT:=by
        rw [mul_assoc,← p6 (lam j) (xT j),← mul_assoc,
         p6 (lam j) tT]
       _ = xT j - algebraMap ℂ TRing (lam j)*tT:=by
        rw [← map_mul,inv_mul_cancel₀ (wY j),map_one,one_mul]
     rw [← hcalc,vR.symm_apply_apply]
     apply Vx;rw [← kV,jr,map_smul,jF (vj j),smul_zero]
    rcases hw with rfl | rfl | rfl
    · exact hgen 0
    · exact hgen 1
    · exact hgen 2
  · change vI (vR.symm 0);rw [map_zero];exact j1
  · intro a b _ _ ha hb;change vI (vR.symm (kc a+kc b));rw [map_add];exact vo ha hb
  · intro c a _ ha
    change vI (vR.symm (kc a*kc c))
    rw [map_mul];exact jv ha _
 exact ⟨hfwd x,fun h=>by
  have:=hbwd _ h
  simpa [MulOpposite.op_unop] using this⟩
def RPrime:Subring TRing where
 carrier:={x | ∃ c:ℂ,x - algebraMap ℂ TRing c ∈ qQ}
 zero_mem':=⟨0,by simp [qQ.zero_mem]⟩
 one_mem':=⟨1,by simp [qQ.zero_mem]⟩
 add_mem':=fun {x y} ⟨c₁,h₁⟩ ⟨c₂,h₂⟩=>⟨c₁+c₂,by
  rw [show x+y - algebraMap ℂ TRing (c₁+c₂)=(x - algebraMap ℂ TRing c₁)+(y - algebraMap ℂ TRing c₂) by
   rw [map_add];abel];exact qQ.add_mem h₁ h₂⟩
 neg_mem':=fun {x} ⟨c,h⟩=>⟨-c,by
  rw [show -x - algebraMap ℂ TRing (-c)=-(x - algebraMap ℂ TRing c) by rw [map_neg];abel]
  exact qQ.neg_mem h⟩
 mul_mem':=fun {x y} ⟨c₁,h₁⟩ ⟨c₂,h₂⟩=>⟨c₁*c₂,by
  have:x*y - algebraMap ℂ TRing (c₁*c₂) =
   x*(y - algebraMap ℂ TRing c₂)+(x - algebraMap ℂ TRing c₁)*algebraMap ℂ TRing c₂:=by
   rw [map_mul,mul_sub,sub_mul];abel
  rw [this];apply qQ.add_mem (qQ.smul_mem x h₂)
  rw [← p6 c₂,← kV,kV]
  exact qQ.smul_mem _ h₁⟩
lemma wy {x:TRing} (hx:x ∈ qQ):x ∈ RPrime:=⟨0,by simpa using hx⟩
def jp:RPrime ≃+* RRingᵐᵒᵖ where
 toFun r:=kc ⟨vR.symm (kc r.1),by
  obtain ⟨c,hc⟩:=r.2
  refine ⟨c,?_⟩
  rw [qU]
  simpa [map_sub,wu] using hc⟩
 invFun s:=⟨(vR s.unop.1).unop,by
  obtain ⟨c,hc⟩:=s.unop.2
  refine ⟨c,?_⟩
  have:=(qU _).mp hc
  simpa [map_sub,wu] using this⟩
 left_inv r:=kb (by simp)
 right_inv s:=kG (kb (by simp))
 map_mul' r₁ r₂:=kG (kb (by
  change vR.symm (kc (r₁.1*r₂.1)) =
   vR.symm (kc r₂.1)*vR.symm (kc r₁.1)
  rw [pv,map_mul]))
 map_add' r₁ r₂:=kG (kb (by
  change vR.symm (kc (r₁.1+r₂.1)) =
   vR.symm (kc r₁.1)+vR.symm (kc r₂.1)
  rw [KT,map_add]))
def KR:Ideal RPrime where
 carrier:={r | r.1 ∈ qQ}
 zero_mem':=qQ.zero_mem
 add_mem':=fun ha hb=>qQ.add_mem ha hb
 smul_mem':=fun c _ ha=>qQ.smul_mem c.1 ha
lemma vi (r:RPrime):r ∈ KR ↔ (jp r).unop ∈ IR:=by
 rw [vf,qU]
 change r.1 ∈ qQ ↔ (vR (vR.symm (kc r.1))).unop ∈ qQ
 simp
lemma QD {r:RPrime} (hr:r ∈ KR) (s:RPrime):r*s ∈ KR:=by
 rw [vi] at hr ⊢
 change (jp (r*s)).unop ∈ IR
 rw [jp.map_mul];exact IR.smul_mem (jp s).unop hr
instance instIsTwoSided_KR:KR.IsTwoSided:=⟨fun {r s} hr=>QD hr s⟩
lemma vT:IsNoetherianRing RPrime ∧ IsNoetherianRing RPrimeᵐᵒᵖ:=by
 have h1:=qT
 have h2:=q8
 refine ⟨isNoetherianRing_of_ringEquiv RRingᵐᵒᵖ jp.symm,?_⟩
 let e:RRing ≃+* RPrimeᵐᵒᵖ :=
  { toFun:=fun r=>kc (jp.symm (kc r))
    invFun:=fun s=>(jp s.unop).unop
    left_inv:=fun r=>by simp
    right_inv:=fun s=>by simp
    map_mul':=fun a b=>kG (by
     change jp.symm (kc (a*b)) =
      jp.symm (kc b)*jp.symm (kc a)
     rw [pv,jp.symm.map_mul])
    map_add':=fun a b=>kG (by
     change jp.symm (kc (a+b)) =
      jp.symm (kc a)+jp.symm (kc b)
     rw [KT,jp.symm.map_add])}
 exact isNoetherianRing_of_ringEquiv RRing e
def sA (j:Fin 3):ARing:=xA j - algebraMap ℂ ARing (lam j)*bJ
def αA (j:Fin 3):ARing:=(zd 0).symm (sA j)
def wM (j:Fin 3):TRing:=xT j - algebraMap ℂ TRing (lam j)*tT
def zE (j:Fin 3):TRing:=(qF 0).symm (wM j)
def JR (j:Fin 3):TRing:=(qF 0).symm (zE j)
lemma wj (j:Fin 3):wM j=jh (sA j):=by
 simp only [wM,sA,xT,tT,map_sub,map_mul];rfl
lemma zp (j:Fin 3):zE j=jh (αA j):=by
 rw [zE,wj,wg];rfl
lemma VI (j:Fin 3):bJ*sA j=αA j*bJ:=by
 apply vc
 rw [map_mul,map_mul,← wj,← zp]
 change tT*wM j=(qF 0).symm (wM j)*tT
 exact JW (wM j)
lemma Q9 (i j:Fin 3) : αA i*sA j=αA j*sA i:=by
 let θ (k:Fin 3):SkewL:=bV k - bG 0 (algebraMap ℂ B (lam k))
 have hs_fac:∀ k:Fin 3,(sA k).1=bI tB*θ k:=fun k=>by
  have hmul_t:bG 0 (algebraMap ℂ B (lam k))*bG 0 tB =
   bG 0 tB*bG 0 (algebraMap ℂ B (lam k)):=by
   rw [bO,bO,j9,bS,
    bS,zero_add,mul_comm]
  change (xA k).1 - bG 0 (algebraMap ℂ B (lam k))*bG 0 tB =
   bG 0 tB*(bV k - bG 0 (algebraMap ℂ B (lam k)))
  rw [z7 k,mul_sub]
  change bG 0 tB*bV k - _ = bG 0 tB*bV k - _
  rw [hmul_t]
 have hθ_comm : θ i*θ j=θ j*θ i:=by
  have huu:bV i*bV j=bV j*bV i:=by
   simp [bV,bO,add_comm]
  have huc:∀ (k l:Fin 3),
   bV k*bG 0 (algebraMap ℂ B (lam l)) =
   bG 0 (algebraMap ℂ B (lam l))*bV k:=fun k l=>by
   simp [bV,bO,j9,bS,K4]
  simp only [θ,sub_mul,mul_sub]
  rw [huu,huc i j,huc j i]
  have hcc:bG 0 (algebraMap ℂ B (lam i))*bG 0 (algebraMap ℂ B (lam j)) =
   bG 0 (algebraMap ℂ B (lam j))*bG 0 (algebraMap ℂ B (lam i)):=by
   simp [bO,j9,mul_comm]
  rw [hcc];abel
 apply kb
 calc
  (αA i*sA j).1
   = (αA i).1*((bJ).1*θ j):=by
    change (αA i).1*(sA j).1=_;rw [hs_fac j];rfl
  _ = ((αA i).1*(bJ).1)*θ j:=(mul_assoc _ _ _).symm
  _ = ((bJ).1*(sA i).1)*θ j:=by rw [show (αA i).1*(bJ).1=(bJ).1*(sA i).1 from congr_arg ky (VI i).symm]
  _ = ((bJ).1*(bJ).1)*(θ i*θ j):=by rw [hs_fac i];simp only [mul_assoc];rfl
  _ = ((bJ).1*(bJ).1)*(θ j*θ i):=by rw [hθ_comm]
  _ = ((bJ).1*(sA j).1)*θ i:=by rw [hs_fac j];simp only [mul_assoc];rfl
  _ = ((αA j).1*(bJ).1)*θ i:=by rw [show (bJ).1*(sA j).1=(αA j).1*(bJ).1 from congr_arg ky (VI j)]
  _ = (αA j*sA i).1:=by rw [mul_assoc];change _ = (αA j).1*(sA i).1;rw [hs_fac i];rfl
lemma vl (i j:Fin 3):zE i*wM j=zE j*wM i:=by
 rw [zp,zp,wj,wj,← map_mul,← map_mul,Q9]
lemma vZ (i j:Fin 3):JR i*zE j=JR j*zE i:=by
 have h:=congr_arg (qF 0).symm (vl i j)
 simpa only [map_mul,JR,zE] using h
def QQ (i j:Fin 3):TRing :=
 match i,j with
 | 0,0=>zE 1
 | 0,1=>-zE 0
 | 0,2=>0
 | 1,0=>zE 2
 | 1,1=>0
 | 1,2=>-zE 0
 | 2,0=>0
 | 2,1=>zE 2
 | 2,2=>-zE 1
def Qs:Fin 3 → TRing:=![JR 2,-JR 1,JR 0]
def jz (v:Fin 3 → TRing):TRing:=∑ j:Fin 3,v j*wM j
def jA (v:Fin 3 → TRing):Fin 3 → TRing:=fun j=>∑ i:Fin 3,v i*QQ i j
private lemma wH (a b:TRing):a*b+(-a)*b=0:=by
 have h:a*b+(-a)*b=(a+-a)*b:=by
  convert (add_mul a (-a) b).symm using 1
 rw [h,show a+-a=0 by convert add_neg_cancel a,zero_mul]
lemma Vl (i:Fin 3):jz (QQ i)=0:=by
 fin_cases i <;> simp only [jz,QQ,kZ,p7,zero_mul,add_zero,zero_add]
 · rw [vl 1 0];exact wH _ _
 · rw [vl 2 0];exact wH _ _
 · rw [vl 2 1];exact wH _ _
lemma VH:jA Qs=0:=by
 ext j;fin_cases j <;> simp only [jA,Qs,QQ,kZ,p7,
  p8,p9,Pa,
  PO,PP,PQ,PR,
  mul_zero,add_zero,zero_add,KU]
 · rw [vZ 2 1];exact wH _ _
 · rw [show JR 2*(-zE 0)=-(JR 2*zE 0) by convert mul_neg (JR 2) (zE 0),
    vZ 2 0]
   convert neg_add_cancel (JR 0*zE 2)
 · rw [show (-JR 1)*(-zE 0)=JR 1*zE 0 by convert neg_mul_neg (JR 1) (zE 0),
    vZ 1 0,show JR 0*(-zE 1)=-(JR 0*zE 1) by convert mul_neg (JR 0) (zE 1)]
   convert add_neg_cancel (JR 0*zE 1)
lemma zr (a:TRing):jA (fun i=>a*Qs i)=0:=by
 ext j
 calc
  ∑ i:Fin 3,a*Qs i*QQ i j
   = a*jA Qs j:=by simp only [jA,kB,mul_assoc]
  _ = 0:=by rw [VH];simp
lemma Jc (j:Fin 3):wM j ∈ jn :=
 jn.sub_mem (Qe j) (jn.smul_mem _ (by
  change jh bJ ∈ qu 1;rw [jj,jf]
  simp [Jb,bJ,bI,tB]))
lemma wQ (j:Fin 3):zE j ∈ jn:=wr 0 (Jc j)
lemma z9 (j:Fin 3):JR j ∈ jn:=wr 0 (wQ j)
lemma wR (i j:Fin 3):QQ i j ∈ jn:=by
 fin_cases i <;> fin_cases j <;> simp [QQ,wQ,jn.neg_mem,jn.zero_mem]
lemma z8 (i:Fin 3):Qs i ∈ jn:=by
 fin_cases i <;> simp [Qs,z9,jn.neg_mem]
def Jx (j:Fin 3):MvPolynomial (Fin 4) ℂ :=
 kn j.succ - pN (lam j)*kn 0
def VS (i j:Fin 3):MvPolynomial (Fin 4) ℂ :=
 match i,j with
 | 0,0=>Jx 1
 | 0,1=>-Jx 0
 | 0,2=>0
 | 1,0=>Jx 2
 | 1,1=>0
 | 1,2=>-Jx 0
 | 2,0=>0
 | 2,1=>Jx 2
 | 2,2=>-Jx 1
lemma Jv (c:ℂ):vP 0 (algebraMap ℂ TRing c)=pN c:=by
 have h0:algebraMap ℂ ARing c ∈ je 0:=qj _
 rw [show algebraMap ℂ TRing c=jh (algebraMap ℂ ARing c) from rfl,vS 0 h0]
 ext e
 rw [jS,bl]
 by_cases he:e=0
 · subst he
   rw [if_pos rfl,if_pos (by simp)]
   have hν : (fun j:Fin 3=>((0:Fin 4 →₀ ℕ) j.succ:ℤ))=0:=by ext;simp
   rw [hν]
   change ka 0 (((algebraMap ℂ SkewL) c).coeff 0).1=c
   rw [show (algebraMap ℂ SkewL) c=bG 0 (algebraMap ℂ B c) from rfl,
    bM,kT];simp
 · rw [if_neg (Ne.symm he)]
   split_ifs with he0
   · have hν : (fun j:Fin 3=>(e j.succ:ℤ)) ≠ 0:=fun h=>he (by
      ext i;fin_cases i
      · show e 0=0;omega
      · have:=congr_fun h 0;simpa using this
      · have:=congr_fun h 1;simpa using this
      · have:=congr_fun h 2;simpa using this)
     change ka 0 ((algebraMap ℂ ARing c).1.coeff (fun j:Fin 3=>(e j.succ:ℤ))).1=0
     rw [show (algebraMap ℂ ARing c).1=bG 0 (algebraMap ℂ B c) from rfl,
      bM,kl hν];simp
   · rfl
lemma Qa (j:Fin 3):vP 1 (wM j)=Jx j:=by
 rw [wM,zz,QX j]
 have hmul:vP 1 (algebraMap ℂ TRing (lam j)*tT)=pN (lam j)*kn 0:=by
  have:=JZ (d₁:=0) (d₂:=1) (x₁:=algebraMap ℂ TRing (lam j)) (x₂:=tT)
   (by rw [Kf,Kj];trivial)
   (by
    rw [Kd];change jh bJ ∈ qu 1
    rw [jj,jf];simp [Jb,bJ,bI,tB])
  rw [zero_add,Jv,Q8] at this
  exact this
 rw [hmul];rfl
lemma J9 (j:Fin 3):vP 1 (zE j)=Jx j:=by
 have h:=Jg 1 (show zE j ∈ jn^1 by rw [Kd];exact wQ j)
 rw [show qF 0 (zE j)=wM j from (qF 0).apply_symm_apply _] at h
 rw [← h,Qa]
lemma Vp (j:Fin 3):vP 1 (JR j)=Jx j:=by
 have h:=Jg 1 (show JR j ∈ jn^1 by rw [Kd];exact z9 j)
 rw [show qF 0 (JR j)=zE j from (qF 0).apply_symm_apply _] at h
 rw [← h,J9]
lemma J1 (i j:Fin 3):vP 1 (QQ i j)=VS i j:=by
 have hneg:∀ x:TRing,vP 1 (-x)=-vP 1 x:=fun x=>by
  have:=zz 1 0 x
  have h0:vP 1 0=0:=by
   have hm:(0:TRing) ∈ jn^2:=(jn^2).zero_mem
   exact (qc 1 ((jn^1).zero_mem)).mpr hm
  rw [zero_sub,h0,zero_sub] at this;exact this
 have h0:vP 1 0=0:=(qc 1 (jn^1).zero_mem).mpr (jn^2).zero_mem
 fin_cases i <;> fin_cases j <;> simp [QQ,VS,J9,hneg,h0]
lemma Vt (i:Fin 3):vP 1 (Qs i)=![Jx 2,-Jx 1,Jx 0] i:=by
 have hneg:∀ x:TRing,vP 1 (-x)=-vP 1 x:=fun x=>by
  have h0:vP 1 0=0:=(qc 1 (jn^1).zero_mem).mpr (jn^2).zero_mem
  have:=zz 1 0 x;rw [zero_sub,h0,zero_sub] at this;exact this
 fin_cases i <;> simp [Qs,Vp,hneg]
lemma vr (n:ℕ) {x:TRing} (hx:x ∈ jn^(n+1)):vP n x=0 :=
 (qc n (Pv (pl n) hx)).mpr hx
lemma Vr {ι : Type*} (n:ℕ) (S:Finset ι) (f : ι → TRing) :
 vP n (∑ i ∈ S,f i)=∑ i ∈ S,vP n (f i):=by
 classical
 induction S using kz with
 | empty=>simp [vr n (jn^(n+1)).zero_mem]
 | insert a s ha ih=>rw [km ha,km ha,V9,ih]
private def jE (k:Fin 4):MvPolynomial (Fin 4) ℂ →ₐ[ℂ] MvPolynomial (Fin 4) ℂ :=
 PS (fun i=>if i=k then 0 else kn i)
private lemma wm (k:Fin 4) (p:MvPolynomial (Fin 4) ℂ) (e:Fin 4 →₀ ℕ) :
 k3 e (jE k p)=if e k=0 then k3 e p else 0:=by
 induction p using bm with
 | monomial d c =>
  rw [jE,X5,X6]
  have hprod:(d.prod fun i n=>(if i=k then (0:MvPolynomial (Fin 4) ℂ) else kn i)^n) =
   if d k=0 then pj d 1 else 0:=by
   by_cases hdk:d k=0
   · rw [if_pos hdk,bn,map_one,one_mul]
     refine Finset.prod_congr rfl fun i hi=>?_
     have hik:i ≠ k:=fun h=>by subst h;exact ks.mp hi hdk
     simp [hik]
   · rw [if_neg hdk]
     exact Finset.prod_eq_zero (ks.mpr hdk) (by simp [zero_pow hdk])
  rw [hprod]
  by_cases hdk:d k=0
  · rw [if_pos hdk,show pN c*pj d 1=pj d c by
     rw [bq,mul_one],
     pw]
    split_ifs with he h1 h2
    · rfl
    · subst he;exact absurd hdk h1
    · rfl
    · rfl
  · rw [if_neg hdk,mul_zero,xz,pw]
    split_ifs with he hde
    · subst hde;exact absurd he hdk
    · rfl
    · rfl
 | add p q hp hq =>
  rw [map_add,xy,hp,hq,xy]
  split_ifs <;> simp
private lemma JV (k:Fin 4) (p:MvPolynomial (Fin 4) ℂ) (d:ℕ)
 (hp:p.IsHomogeneous d) (he0:jE k p=0) :
 ∃ q:MvPolynomial (Fin 4) ℂ,p=q*kn k ∧ (∀ h0:d=0,p=0) ∧
  q.IsHomogeneous (d - 1):=by
 let q:MvPolynomial (Fin 4) ℂ :=
  ∑ e ∈ p.support,pj (e - ke k 1) (k3 e p)
 have hpos:∀ e ∈ p.support,1 ≤ e k:=fun e he=>by
  by_contra hlt;push Not at hlt
  have hk0:e k=0:=by omega
  have h:=congr_arg (k3 e) he0
  rw [wm,if_pos hk0,xz] at h
  exact (PT.mp he) h
 have hfac:p=q*kn k:=by
  have h1:q*kn k=∑ e ∈ p.support,pj e (k3 e p):=by
   rw [kv]
   refine kd rfl fun e he=>?_
   rw [kn,br,mul_one]
   refine congr_arg (fun m=>pj m (k3 e p)) ?_
   ext i
   have:=hpos e he
   by_cases hik:i=k
   · subst hik;simp only [k1,PU,kT];omega
   · simp only [k1,PU,kl hik,add_zero,tsub_zero]
  rw [h1,← bs]
 refine ⟨q,hfac,fun hd0=>?_,?_⟩
 · subst hd0;rw [show p=0 from by
    ext e;by_contra hnz
    have:=hpos e (PT.mpr hnz)
    have hdeg:e.sum (fun _ n=>n)=0:=by
     simpa [pk] using hp hnz
    have hle:e k ≤ e.sum (fun _ n=>n):=x7 (fun _ _=>KD _)
     (ks.mpr (by omega))
    omega]
 · intro e he
   have hmem:∃ e₀ ∈ p.support,e=e₀ - ke k 1:=by
    by_contra hall;push Not at hall
    have hcoeff:k3 e q=0:=by
     rw [xx];exact kw fun e₀ he₀=>by
      rw [pw,if_neg (fun h=>hall e₀ he₀ h.symm)]
    exact he hcoeff
   obtain ⟨e₀,he₀,rfl⟩:=hmem
   have hd₀ : e₀.sum (fun _ n=>n)=d:=by
    simpa [pk] using hp (PT.mp he₀)
   have hge:=hpos e₀ he₀
   have hsum_eq:(e₀ - ke k 1).sum (fun _ n=>n)+1=e₀.sum (fun _ n=>n):=by
    have h1:(e₀ - ke k 1)+ke k 1=e₀:=by
     ext i
     by_cases hik:i=k
     · subst hik;simp only [k1,PU,kT];omega
     · simp only [k1,PU,kl hik,add_zero,tsub_zero]
    conv_rhs=>rw [← h1]
    rw [pb (fun _=>rfl) (fun _ _ _=>rfl),
     kE rfl]
   change (Finsupp.weight 1) (e₀ - ke k 1)=d - 1
   rw [pk];simp only [p4,smul_eq_mul,mul_one]
   omega
private lemma Vg (k:Fin 4) (p:MvPolynomial (Fin 4) ℂ) (d:ℕ)
 (hp:p.IsHomogeneous d):(jE k p).IsHomogeneous d:=fun e he=>by
 rw [wm] at he
 split_ifs at he with hk
 · exact hp he
 · exact absurd rfl he
private lemma Wp (d:ℕ) (a b c:MvPolynomial (Fin 4) ℂ)
 (ha:a.IsHomogeneous d) (hb:b.IsHomogeneous d) (hc:c.IsHomogeneous d)
 (heq:a*kn 1+b*kn 2+c*kn 3=0) :
 (d=0 → a=0 ∧ b=0 ∧ c=0) ∧
 (1 ≤ d → ∃ u₀ u₁ u₂ : MvPolynomial (Fin 4) ℂ,
  u₀.IsHomogeneous (d - 1) ∧ u₁.IsHomogeneous (d - 1) ∧ u₂.IsHomogeneous (d - 1) ∧
  a=u₀*kn 2+u₁*kn 3 ∧
  b=-(u₀*kn 1)+u₂*kn 3 ∧
  c=-(u₁*kn 1) - u₂*kn 2):=by
 have he1:jE 1 b*kn 2+jE 1 c*kn 3=0:=by
  have:=congr_arg (jE 1) heq
  simpa [jE,map_add,map_mul] using this
 have h1c_div:jE 2 (jE 1 c)=0:=by
  have h:=congr_arg (jE 2) he1
  have h0:jE 2 (jE 1 c)*kn 3=0:=by
   simpa [jE,map_add,map_mul] using h
  exact (mul_eq_zero.mp h0).resolve_right (KF 3)
 obtain ⟨v,hv,hcz0,hv_hom⟩:=JV 2 (jE 1 c) d (Vg 1 c d hc) h1c_div
 let u₂:=-v
 have hu₂_hom:u₂.IsHomogeneous (d - 1):=hv_hom.neg
 have hc1:jE 1 c=-(u₂*kn 2):=by simp [u₂,hv]
 have hb1:jE 1 b=u₂*kn 3:=by
  rw [hc1] at he1
  have:(jE 1 b - u₂*kn 3)*kn 2=0:=by linear_combination he1
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (KF 2))
 have hb_rem_hom:(b - u₂*kn 3).IsHomogeneous d:=by
  by_cases hd:d=0
  · subst hd;have:u₂=0:=by
     simp [u₂];have:=hcz0 rfl;rw [this] at hv
     exact (mul_eq_zero.mp hv.symm).resolve_right (KF 2)
    simp [this,hb]
  · exact hb.sub (by simpa [show d - 1+1=d by omega] using hu₂_hom.mul (Kl ℂ (3:Fin 4)))
 have hc_rem_hom:(c+u₂*kn 2).IsHomogeneous d:=by
  by_cases hd:d=0
  · subst hd;have:u₂=0:=by
     simp [u₂];have:=hcz0 rfl;rw [this] at hv
     exact (mul_eq_zero.mp hv.symm).resolve_right (KF 2)
    simp [this,hc]
  · exact hc.add (by simpa [show d - 1+1=d by omega] using hu₂_hom.mul (Kl ℂ (2:Fin 4)))
 have h1u2:jE 1 u₂=u₂:=by
  have he1c:=congr_arg (jE 1) hc1
  have he1v:jE 1 (jE 1 c)=jE 1 c:=by
   ext e;rw [wm,wm];split_ifs <;> rfl
  have hX2:jE 1 (kn 2)=kn 2:=by simp [jE]
  have he1c' : -((jE 1 u₂)*kn 2)=-(u₂*kn 2):=by
   have h0:jE 1 (-(u₂*kn 2))=-(u₂*kn 2):=by
    rw [← hc1,he1v,hc1]
   rwa [map_neg,map_mul,hX2] at h0
  exact (mul_eq_zero.mp (by linear_combination -he1c' : (jE 1 u₂ - u₂)*kn 2=0)).resolve_right
   (KF 2) |> sub_eq_zero.mp
 have hb_e1:jE 1 (b - u₂*kn 3)=0:=by
  rw [map_sub,map_mul,h1u2,show jE 1 (kn 3)=kn 3 by simp [jE],hb1,sub_self]
 have hc_e1:jE 1 (c+u₂*kn 2)=0:=by
  rw [map_add,map_mul,h1u2,show jE 1 (kn 2)=kn 2 by simp [jE],hc1];abel
 obtain ⟨w₀,hw₀,hbz0,hw₀_hom⟩:=JV 1 _ d hb_rem_hom hb_e1
 obtain ⟨w₁,hw₁,hcz0',hw₁_hom⟩:=JV 1 _ d hc_rem_hom hc_e1
 constructor
 · intro hd0;subst hd0
   have hu20:u₂=0:=by
    have:=hcz0 rfl;rw [this] at hv
    simp [u₂,(mul_eq_zero.mp hv.symm).resolve_right (KF 2)]
   have hb0:b=0:=by simpa [hu20] using hbz0 rfl
   have hc0:c=0:=by simpa [hu20] using hcz0' rfl
   have ha0:a=0:=by rw [hb0,hc0] at heq;simpa [KF] using heq
   exact ⟨ha0,hb0,hc0⟩
 · intro _
   refine ⟨-w₀,-w₁,u₂,hw₀_hom.neg,hw₁_hom.neg,hu₂_hom,?_,?_,?_⟩
   · have:(a+w₀*kn 2+w₁*kn 3)*kn 1=0:=by
      linear_combination heq - hw₀*kn 2 - hw₁*kn 3
     have h0:=(mul_eq_zero.mp this).resolve_right (KF 1)
     linear_combination h0
   · linear_combination hw₀
   · linear_combination hw₁
private lemma Wq (d:ℕ) (a b c:MvPolynomial (Fin 4) ℂ)
 (ha:a.IsHomogeneous d) (hb:b.IsHomogeneous d) (hc:c.IsHomogeneous d)
 (h1:a*kn 2+b*kn 3=0)
 (h2 : -(a*kn 1)+c*kn 3=0) :
 (d=0 → a=0 ∧ b=0 ∧ c=0) ∧
 (1 ≤ d → ∃ u:MvPolynomial (Fin 4) ℂ,u.IsHomogeneous (d - 1) ∧
  a=u*kn 3 ∧ b=-(u*kn 2) ∧ c=u*kn 1):=by
 have ha3:jE 3 a=0:=by
  have h:=congr_arg (jE 3) h1
  have h0:jE 3 a*kn 2=0:=by simpa [jE,map_add,map_mul] using h
  exact (mul_eq_zero.mp h0).resolve_right (KF 2)
 obtain ⟨u,hu,haz0,hu_hom⟩:=JV 3 a d ha ha3
 have hb_eq:b=-(u*kn 2):=by
  have:(b+u*kn 2)*kn 3=0:=by linear_combination h1 - hu*kn 2
  linear_combination (mul_eq_zero.mp this).resolve_right (KF 3)
 have hc_eq:c=u*kn 1:=by
  have:(c - u*kn 1)*kn 3=0:=by linear_combination h2+hu*kn 1
  linear_combination (mul_eq_zero.mp this).resolve_right (KF 3)
 constructor
 · intro hd0;subst hd0
   have ha0:=haz0 rfl
   have hu0:u=0:=by rw [ha0] at hu;exact (mul_eq_zero.mp hu.symm).resolve_right (KF 3)
   exact ⟨ha0,by simp [hb_eq,hu0],by simp [hc_eq,hu0]⟩
 · intro _;exact ⟨u,hu_hom,hu,hb_eq,hc_eq⟩
private def ql:MvPolynomial (Fin 4) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 4) ℂ :=
 let fwd:Fin 4 → MvPolynomial (Fin 4) ℂ:=fun i =>
  PV (kn 0) (fun j=>kn j.succ+pN (lam j)*kn 0) i
 let bwd:Fin 4 → MvPolynomial (Fin 4) ℂ:=fun i =>
  PV (kn 0) (fun j=>kn j.succ - pN (lam j)*kn 0) i
 AlgEquiv.ofAlgHom (PS fwd) (PS bwd)
  (by apply X7;intro i;refine PV ?_ ?_ i <;> simp [fwd,bwd])
  (by apply X7;intro i;refine PV ?_ ?_ i <;> simp [fwd,bwd])
private lemma vO (j:Fin 3):ql (Jx j)=kn j.succ:=by
 simp [ql,Jx]
private lemma vC (f:Fin 4 → MvPolynomial (Fin 4) ℂ)
 (hf:∀ i,(f i).IsHomogeneous 1) {d:ℕ} {p:MvPolynomial (Fin 4) ℂ}
 (hp:p.IsHomogeneous d):(PS f p).IsHomogeneous d:=by
 have hsum_eq:p=∑ e ∈ p.support,pj e (k3 e p):=p.as_sum
 rw [hsum_eq,map_sum]
 refine MvPolynomial.IsHomogeneous.sum _ _ _ fun e he=>?_
 rw [X5,X6]
 have hdeg:e.sum (fun _ n=>n)=d:=by
  simpa [pk] using hp (PT.mp he)
 have hprod:(e.prod fun i n=>f i^n).IsHomogeneous d:=by
  rw [Finsupp.prod]
  have h1:∀ S:Finset (Fin 4),(∏ i ∈ S,f i^e i).IsHomogeneous (∑ i ∈ S,e i):=fun S=>by
   classical induction S using kz with
   | empty=>simpa using bw (Fin 4) ℂ
   | insert a s ha ih =>
    rw [Finset.prod_insert ha,km ha]
    have hpa:(f a^e a).IsHomogeneous (e a):=by
     simpa using (hf a).pow (e a)
    exact hpa.mul ih
  have:=h1 e.support
  rwa [show ∑ i ∈ e.support,e i=e.sum (fun _ n=>n) from rfl,hdeg] at this
 simpa using (py (Fin 4) (k3 e p)).mul hprod
private lemma ve {d:ℕ} {p:MvPolynomial (Fin 4) ℂ} (hp:p.IsHomogeneous d) :
 (ql p).IsHomogeneous d :=
 vC _ (fun i=>by
  fin_cases i
  · exact Kl ℂ (0:Fin 4)
  · exact (Kl ℂ (1:Fin 4)).add
     (by simpa using (py (Fin 4) (lam 0)).mul (Kl ℂ (0:Fin 4)))
  · exact (Kl ℂ (2:Fin 4)).add
     (by simpa using (py (Fin 4) (lam 1)).mul (Kl ℂ (0:Fin 4)))
  · exact (Kl ℂ (3:Fin 4)).add
     (by simpa using (py (Fin 4) (lam 2)).mul (Kl ℂ (0:Fin 4)))) hp
private lemma va {d:ℕ} {p:MvPolynomial (Fin 4) ℂ} (hp:p.IsHomogeneous d) :
 (ql.symm p).IsHomogeneous d :=
 vC _ (fun i=>by
  fin_cases i
  · exact Kl ℂ (0:Fin 4)
  · exact (Kl ℂ (1:Fin 4)).sub
     (by simpa using (py (Fin 4) (lam 0)).mul (Kl ℂ (0:Fin 4)))
  · exact (Kl ℂ (2:Fin 4)).sub
     (by simpa using (py (Fin 4) (lam 1)).mul (Kl ℂ (0:Fin 4)))
  · exact (Kl ℂ (3:Fin 4)).sub
     (by simpa using (py (Fin 4) (lam 2)).mul (Kl ℂ (0:Fin 4)))) hp
def FQ:Submodule TRing (Fin 3 → TRing):=kC TRing (Kp QQ)
def TE:Submodule TRing (Fin 3 → TRing):=kC TRing {Qs}
lemma Vb (a:Fin 3 → TRing):jA a ∈ FQ:=by
 have h:jA a=∑ i:Fin 3,a i • QQ i:=by ext j;simp [jA]
 rw [h];exact Ka _ fun i _=>k9 _ _ (kQ ⟨i,rfl⟩)
lemma Qn (v:Fin 3 → TRing):v ∈ TE ↔ ∃ a:TRing,v=fun i=>a*Qs i:=by
 constructor
 · intro hv
   refine kP (p:=fun w _=>∃ a:TRing,w=fun i=>a*Qs i) ?_ ?_ ?_ ?_ hv
   · rintro _ rfl;exact ⟨1,by ext;simp⟩
   · exact ⟨0,by ext;simp⟩
   · rintro _ _ _ _ ⟨a₁,rfl⟩ ⟨a₂,rfl⟩;exact ⟨a₁+a₂,by ext;simp [add_mul]⟩
   · rintro c _ _ ⟨a,rfl⟩;exact ⟨c*a,by ext;simp [mul_assoc]⟩
 · rintro ⟨a,rfl⟩;exact k9 _ a (kQ rfl)
theorem Q5 (v:Fin 3 → TRing) (hv:jz v=0):v ∈ FQ:=by
 suffices hstep:∀ n:ℕ,∃ q ∈ FQ,∀ i:Fin 3,v i - q i ∈ jn^n by
  rw [← vD FQ,xH]
  intro n;obtain ⟨q,hq,hdiff⟩:=hstep n
  have:v=q+(v - q):=by abel
  rw [this];apply kW _ (X8 hq)
  apply X9
  have heq:v - q=∑ i:Fin 3,(v i - q i) • kp i (1:TRing):=by
   ext j;simp [kZ];fin_cases j <;> simp
  rw [heq];refine Ka _ fun i _=>pf (hdiff i) trivial
 intro n;induction n with
 | zero=>exact ⟨0,FQ.zero_mem,fun _=>by rw [Kf,Kj];trivial⟩
 | succ n ih =>
  obtain ⟨q,hq,hw⟩:=ih
  let w:Fin 3 → TRing:=v - q
  have hws:jz w=0:=by
   have hqs:jz q=0:=by
    refine kP (p:=fun z _=>jz z=0) ?_ ?_ ?_ ?_ hq
    · rintro _ ⟨i,rfl⟩;exact Vl i
    · simp [jz]
    · rintro x y _ _ h1 h2
      change jz (x+y)=0
      simp only [jz,KC,add_mul,kD]
      rw [show ∑ j,x j*wM j=0 from h1,show ∑ j,y j*wM j=0 from h2,add_zero]
    · rintro c x _ h1
      change ∑ j,c*x j*wM j=0
      calc
       ∑ j,c*x j*wM j=c*jz x:=by simp only [jz,kB,mul_assoc]
       _ = 0:=by rw [h1,mul_zero]
   simp only [w,jz,K7,sub_mul,KJ]
   change jz v - jz q=0;rw [hv,hqs,sub_self]
  have hsym_rel:∑ j:Fin 3,vP n (w j)*Jx j=0:=by
   have hm:∀ j:Fin 3,vP (n+1) (w j*wM j)=vP n (w j)*Jx j:=fun j=>by
    have:=JZ (d₁:=n) (d₂:=1) (show w j ∈ jn^n from hw j)
     (show wM j ∈ jn^1 by rw [Kd];exact Jc j)
    rwa [Qa j] at this
   have h0:vP (n+1) (jz w)=0:=by rw [hws];exact vr (n+1) (jn^(n+2)).zero_mem
   rwa [jz,Vr,kd rfl fun j _=>hm j] at h0
  have hsh:ql (vP n (w 0))*kn 1+ql (vP n (w 1))*kn 2 +
   ql (vP n (w 2))*kn 3=0:=by
   have:=congr_arg ql hsym_rel
   simp only [kZ,map_add,map_mul,vO,map_zero] at this
   exact this
  have hk:=Wp n _ _ _ (ve (qx n _))
   (ve (qx n _)) (ve (qx n _)) hsh
  cases n with
  | zero =>
   obtain ⟨h0,h1,h2⟩:=hk.1 rfl
   refine ⟨q,hq,fun i=>?_⟩
   have hp0:vP 0 (w i)=0:=ql.injective (by fin_cases i <;> simp [h0,h1,h2])
   exact (qc 0 (hw i)).mp hp0
  | succ m =>
   obtain ⟨u₀,u₁,u₂,hu₀,hu₁,hu₂,ha0,ha1,ha2⟩:=hk.2 (pn m)
   obtain ⟨a₀,ha₀m,ha₀s⟩:=J3 m (ql.symm u₀) (va hu₀)
   obtain ⟨a₁,ha₁m,ha₁s⟩:=J3 m (ql.symm u₁) (va hu₁)
   obtain ⟨a₂,ha₂m,ha₂s⟩:=J3 m (ql.symm u₂) (va hu₂)
   let a:Fin 3 → TRing:=![a₀,a₁,a₂]
   have ham:∀ i,a i ∈ jn^m:=fun i=>by fin_cases i <;> assumption
   refine ⟨q+jA a,FQ.add_mem hq (Vb a),fun i=>?_⟩
   have hdiff:v i - (q+jA a) i=w i - jA a i:=by change v i - (q i+_)=(v i - q i) - _;abel
   rw [hdiff]
   have hqmem:jA a i ∈ jn^(m+1):=by
    refine Ka _ fun k _=>?_
    have:=PW (ham k) (show QQ k i ∈ jn^1 by rw [Kd];exact wR k i)
    rwa [← vJ m 1] at this
   have hmem:w i - jA a i ∈ jn^(m+1):=(jn^(m+1)).sub_mem (hw i) hqmem
   refine (qc (m+1) hmem).mp ?_
   rw [zz,sub_eq_zero]
   have hsq:vP (m+1) (jA a i)=∑ k:Fin 3,vP m (a k)*VS k i:=by
    rw [jA,Vr];refine kd rfl fun k _=>?_
    rw [JZ (ham k) (by rw [Kd];exact wR k i),J1]
   rw [hsq]
   apply ql.injective
   simp only [kZ,map_add,map_mul,a,p8,p9,Pa]
   fin_cases i <;> simp [VS,map_neg,vO,ha0,ha1,ha2,ha₀s,ha₁s,ha₂s,sub_eq_add_neg]
theorem QZ (v:Fin 3 → TRing) (hv:jA v=0):∃ a:TRing,v=fun i=>a*Qs i:=by
 rw [← Qn]
 suffices hstep:∀ n:ℕ,∃ q ∈ TE,∀ i:Fin 3,v i - q i ∈ jn^n by
  rw [← vD TE,xH]
  intro n;obtain ⟨q,hq,hdiff⟩:=hstep n
  have:v=q+(v - q):=by abel
  rw [this];apply kW _ (X8 hq)
  apply X9
  have heq:v - q=∑ i:Fin 3,(v i - q i) • kp i (1:TRing):=by
   ext j;simp [kZ];fin_cases j <;> simp
  rw [heq];refine Ka _ fun i _=>pf (hdiff i) trivial
 intro n;induction n with
 | zero=>exact ⟨0,TE.zero_mem,fun _=>by rw [Kf,Kj];trivial⟩
 | succ n ih =>
  obtain ⟨q,hq,hw⟩:=ih
  let w:Fin 3 → TRing:=v - q
  have hwq:jA w=0:=by
   obtain ⟨c,rfl⟩:=(Qn q).mp hq
   ext j;simp only [w,jA,K7,sub_mul,KJ]
   change jA v j - jA (fun i=>c*Qs i) j=0
   rw [hv,zr];simp
  have hsym_q:∀ j:Fin 3,∑ i:Fin 3,vP n (w i)*VS i j=0:=fun j=>by
   have h0:vP (n+1) (jA w j)=0:=by rw [hwq];exact vr (n+1) (jn^(n+2)).zero_mem
   rw [jA,Vr] at h0
   rw [← h0];refine kd rfl fun i _=>?_
   have:=JZ (d₁:=n) (d₂:=1) (show w i ∈ jn^n from hw i)
    (show QQ i j ∈ jn^1 by rw [Kd];exact wR i j)
   rw [J1] at this;exact this.symm
  have h1:ql (vP n (w 0))*kn 2+ql (vP n (w 1))*kn 3=0:=by
   have:=congr_arg ql (hsym_q 0)
   simpa [kZ,VS,vO] using this
  have h2 : -(ql (vP n (w 0))*kn 1)+ql (vP n (w 2))*kn 3=0:=by
   have:=congr_arg ql (hsym_q 1)
   simpa [kZ,VS,vO,map_neg,neg_mul] using this
  have hk:=Wq n _ _ _ (ve (qx n _))
   (ve (qx n _)) (ve (qx n _)) h1 h2
  cases n with
  | zero =>
   obtain ⟨h0,h1',h2'⟩:=hk.1 rfl
   refine ⟨q,hq,fun i=>(qc 0 (hw i)).mp (ql.injective (by
    rw [map_zero];fin_cases i
    · exact h0
    · exact h1'
    · exact h2'))⟩
  | succ m =>
   obtain ⟨u,hu,ha0,ha1,ha2⟩:=hk.2 (pn m)
   obtain ⟨a,ham,has⟩:=J3 m (ql.symm u) (va hu)
   refine ⟨q+fun i=>a*Qs i,TE.add_mem hq ((Qn _).mpr ⟨a,rfl⟩),fun i=>?_⟩
   have hdiff:v i - (q i+a*Qs i)=w i - a*Qs i:=by change _ = (v i - q i) - _;abel
   change v i - (q i+a*Qs i) ∈ jn^(m+1+1)
   rw [hdiff]
   have ham' : a*Qs i ∈ jn^(m+1):=by
    have:=PW ham (show Qs i ∈ jn^1 by rw [Kd];exact z8 i)
    rwa [← vJ m 1] at this
   have hmem:w i - a*Qs i ∈ jn^(m+1):=(jn^(m+1)).sub_mem (hw i) ham'
   refine (qc (m+1) hmem).mp ?_
   rw [zz,sub_eq_zero,JZ ham (by rw [Kd];exact z8 i),Vt]
   apply ql.injective
   rw [map_mul,has,AlgEquiv.apply_symm_apply]
   fin_cases i <;> simp [ha0,ha1,ha2,vO,map_neg]
set_option synthInstance.maxHeartbeats 120000 in
def wU:Submodule RRing (Fin 3 → TRing) where
 carrier:={v | ∀ i:Fin 3,vI (v i)}
 zero_mem' _:=j1
 add_mem' ha hb i:=vo (ha i) (hb i)
 smul_mem' r _ hv i:=(v7 r.1).mp r.2 _ (hv i)
set_option synthInstance.maxHeartbeats 120000 in
def vE:Submodule RRing (Fin 3 → TRing) where
 carrier:={v | ∃ u:Fin 3 → TRing,(∀ i,vI (u i)) ∧ v=jA u}
 zero_mem':=⟨0,fun _=>j1,by ext j;simp [jA]⟩
 add_mem':=fun {v₁ v₂} ⟨u₁,h₁,hv₁⟩ ⟨u₂,h₂,hv₂⟩ =>
  ⟨u₁+u₂,fun i=>vo (h₁ i) (h₂ i),by
   ext j;change v₁ j+v₂ j=jA (u₁+u₂) j
   rw [hv₁,hv₂];simp only [jA,KC,add_mul,kD]⟩
 smul_mem':=fun r _ ⟨u,hu,hv⟩ =>
  ⟨fun i=>r.1*u i,fun i=>(v7 r.1).mp r.2 _ (hu i),by
   ext j;change r.1*_ = _
   rw [hv];simp only [jA,kB,mul_assoc]⟩
set_option synthInstance.maxHeartbeats 120000 in
abbrev JS:Type:=pW vE.mkQ wU
set_option synthInstance.maxHeartbeats 120000 in
def vm:wU →ₗ[RRing] JS where
 toFun v:=⟨vE.mkQ v.1,v.1,v.2,rfl⟩
 map_add' _ _:=kb (map_add vE.mkQ _ _)
 map_smul' _ _:=kb (map_smul vE.mkQ _ _)
lemma qE:Kh vm:=by
 rintro ⟨q,v,hv,rfl⟩;exact ⟨⟨v,hv⟩,rfl⟩
lemma v5 (v:wU):vm v=0 ↔ v.1 ∈ vE:=by
 change (⟨vE.mkQ v.1,_⟩:JS)=0 ↔ _
 rw [yc];exact kK vE
lemma wE (v₁ v₂ : wU):vm v₁=vm v₂ ↔ v₁.1 - v₂.1 ∈ vE:=by
 change (⟨vE.mkQ v₁.1,_⟩:JS)=⟨vE.mkQ v₂.1,_⟩ ↔ _
 rw [yc];exact Ku vE
lemma vN (j:Fin 3) (r:RPrime):wM j*r.1 ∈ qQ:=by
 obtain ⟨c,hc⟩:=r.2
 have:wM j*r.1=wM j*(r.1 - algebraMap ℂ TRing c)+c • wM j:=by
  rw [kV,p6,mul_sub,sub_add_cancel]
 rw [this];apply qQ.add_mem (qQ.smul_mem _ hc)
 rw [kV];exact qQ.smul_mem _ (zC j)
lemma ww (x:TRing) (hx:x ∈ qQ) :
 ∃ a:Fin 3 → TRing,jz a=x:=by
 refine kP (p:=fun y _=>∃ a:Fin 3 → TRing,jz a=y) ?_ ?_ ?_ ?_ hx
 · intro g hg;simp only [Kw,Kx] at hg
   rcases hg with rfl | rfl | rfl
   · exact ⟨![1,0,0],by simp [jz,kZ,wM]⟩
   · exact ⟨![0,1,0],by simp [jz,kZ,wM]⟩
   · exact ⟨![0,0,1],by simp [jz,kZ,wM]⟩
 · exact ⟨0,by simp [jz]⟩
 · rintro _ _ _ _ ⟨a₁,rfl⟩ ⟨a₂,rfl⟩
   exact ⟨a₁+a₂,by simp only [jz,KC,add_mul,kD]⟩
 · rintro c _ _ ⟨a,rfl⟩
   exact ⟨fun i=>c*a i,by simp only [jz,smul_eq_mul,kB,mul_assoc]⟩
lemma vQ {v:Fin 3 → TRing} (hv:∀ i,vI (v i))
 {A:Fin 3 → Fin 3 → TRing} (hA:∀ i,jz (A i)=0) :
 (fun k=>∑ i:Fin 3,v i*A i k) ∈ vE:=by
 have hu:=fun i=>Q5 (A i) (hA i)
 have hrep:∀ i:Fin 3,∃ w:Fin 3 → TRing,A i=jA w:=fun i=>by
  have:=hu i
  refine kP (p:=fun z _=>∃ w:Fin 3 → TRing,z=jA w) ?_ ?_ ?_ ?_ this
  · rintro _ ⟨m,rfl⟩;exact ⟨kp m 1,by ext j;simp [jA,kZ];fin_cases m <;> simp⟩
  · exact ⟨0,by ext j;simp [jA]⟩
  · rintro _ _ _ _ ⟨w₁,rfl⟩ ⟨w₂,rfl⟩
    exact ⟨w₁+w₂,by ext j;simp only [jA,KC,add_mul,kD]⟩
  · rintro c _ _ ⟨w,rfl⟩
    exact ⟨fun m=>c*w m,by ext j;simp only [jA,Kn,smul_eq_mul,kB,mul_assoc]⟩
 choose w hw using hrep
 refine ⟨fun m=>∑ i:Fin 3,v i*w i m,fun m=>?_,?_⟩
 · have hsum_I:∀ S:Finset (Fin 3),vI (∑ i ∈ S,v i*w i m):=fun S=>by
    classical induction S using kz with
    | empty=>exact j1
    | insert a s ha ih=>rw [km ha];exact vo (jv (hv a) _) ih
   exact hsum_I K9
 · ext k;simp only [jA,kv]
   rw [Kg]
   refine kd rfl fun i _=>?_
   have hAi:A i k=∑ m:Fin 3,w i m*QQ m k:=congr_fun (hw i) k
   rw [hAi,kB];exact kd rfl fun _ _=>(mul_assoc _ _ _).symm
private def jM (r:RPrime):Fin 3 → Fin 3 → TRing:=fun j =>
 (ww (wM j*r.1) (vN j r)).choose
private lemma qD (r:RPrime) (j:Fin 3) :
 jz (jM r j)=wM j*r.1 :=
 (ww (wM j*r.1) (vN j r)).choose_spec
private def vu (r:RPrime) (v:Fin 3 → TRing):Fin 3 → TRing :=
 fun k=>∑ j:Fin 3,v j*jM r j k
private lemma qg (r:RPrime) {v:Fin 3 → TRing} (hv:v ∈ wU) :
 vu r v ∈ wU:=fun k=>by
 have hsum_I:∀ S:Finset (Fin 3),vI (∑ j ∈ S,v j*jM r j k):=fun S=>by
  classical induction S using kz with
  | empty=>exact j1
  | insert a s ha ih=>rw [km ha];exact vo (jv (hv a) _) ih
 exact hsum_I K9
private lemma zM (r:RPrime) {v:Fin 3 → TRing} (hv:v ∈ vE) :
 vu r v ∈ vE:=by
 obtain ⟨u,hu,hvq⟩:=hv
 have hQ:∀ i:Fin 3,jz (fun k=>∑ j:Fin 3,QQ i j*jM r j k)=0:=fun i=>by
  simp only [jz,kv];rw [Kg]
  calc
   ∑ j:Fin 3,∑ k:Fin 3,QQ i j*jM r j k*wM k
    = ∑ j:Fin 3,QQ i j*jz (jM r j):=kd rfl fun j _=>by
     simp only [jz,kB,mul_assoc]
   _ = jz (QQ i)*r.1:=by
    rw [jz,kv];refine kd rfl fun j _=>?_
    rw [qD r j,mul_assoc]
   _ = 0:=by rw [Vl,zero_mul]
 have hm:=vQ hu hQ
 have heq:vu r v=fun k=>∑ i:Fin 3,u i*∑ j:Fin 3,QQ i j*jM r j k:=by
  ext k;change ∑ j:Fin 3,v j*jM r j k=_
  rw [hvq];simp only [jA,kv,kB,mul_assoc]
  exact Kg
 rwa [heq]
private lemma vw {v:Fin 3 → TRing} (hv:v ∈ wU)
 (A B:Fin 3 → Fin 3 → TRing) (h:∀ j,jz (A j)=jz (B j)) :
 (fun k=>∑ j:Fin 3,v j*A j k) - (fun k=>∑ j:Fin 3,v j*B j k) ∈ vE:=by
 have hrel:∀ j:Fin 3,jz (fun k=>A j k - B j k)=0:=fun j=>by
  simp only [jz,sub_mul,KJ]
  change jz (A j) - jz (B j)=0;rw [h j,sub_self]
 have hm:=vQ hv hrel
 have heq:(fun k=>∑ j:Fin 3,v j*A j k) - (fun k=>∑ j:Fin 3,v j*B j k) =
  fun k=>∑ j:Fin 3,v j*(A j k - B j k):=by
  ext k;change (∑ j,v j*A j k) - (∑ j,v j*B j k)=_
  rw [← KJ];exact kd rfl fun j _=>(mul_sub _ _ _).symm
 rwa [heq]
private def Wf (r:RPrime):(Fin 3 → TRing) →ₗ[RRing] (Fin 3 → TRing) where
 toFun:=vu r
 map_add' v₁ v₂:=by
  ext k;change ∑ j,(v₁ j+v₂ j)*jM r j k=(∑ j,v₁ j*jM r j k)+(∑ j,v₂ j*jM r j k)
  simp_rw [add_mul];exact kD
 map_smul' c v:=by
  ext k;change ∑ j,(c.1*v j)*jM r j k=c.1*∑ j,v j*jM r j k
  rw [kB];exact kd rfl fun _ _=>mul_assoc _ _ _
set_option synthInstance.maxHeartbeats 120000 in
private def QR (r:RPrime):((Fin 3 → TRing) ⧸ vE) →ₗ[RRing] ((Fin 3 → TRing) ⧸ vE) :=
 pX vE (vE.mkQ.comp (Wf r)) (fun v hv=>by
  change vE.mkQ (vu r v)=0
  exact (kK vE).mpr (zM r hv))
private def QS (r:RPrime) (m:JS):JS :=
 ⟨QR r m.1,by
  obtain ⟨v,hv,hvm⟩:=m.2
  refine ⟨vu r v,qg r hv,?_⟩
  rw [← hvm];rfl⟩
instance instSMulRPrimeOpMBim:SMul RPrimeᵐᵒᵖ JS:=⟨fun r m=>QS r.unop m⟩
instance instModuleRPrimeOpMBim:Module RPrimeᵐᵒᵖ JS where
 smul r m:=r • m
 one_smul m:=by
  obtain ⟨v,rfl⟩:=qE m
  refine (wE ⟨vu 1 v.1,qg 1 v.2⟩ v).mpr ?_
  have h:=vw v.2 (jM 1) (fun j k=>if j=k then 1 else 0) fun j=>by
   rw [qD];simp [jz]
  convert h using 1;ext k;simp [vu]
 mul_smul r s m:=by
  obtain ⟨v,rfl⟩:=qE m
  refine (wE ⟨vu (r*s).unop v.1,qg _ v.2⟩
   ⟨vu r.unop (vu s.unop v.1),qg _ (qg _ v.2)⟩).mpr ?_
  have h:=vw v.2 (jM (s.unop*r.unop))
   (fun j l=>∑ k:Fin 3,jM s.unop j k*jM r.unop k l) fun j=>by
   rw [qD]
   simp only [jz,kv];rw [Kg]
   calc
    wM j*(s.unop*r.unop).1
     = (wM j*s.unop.1)*r.unop.1:=(mul_assoc _ _ _).symm
    _ = jz (jM s.unop j)*r.unop.1:=by rw [qD]
    _ = ∑ k:Fin 3,jM s.unop j k*jz (jM r.unop k):=by
     rw [jz,kv];refine kd rfl fun k _=>?_
     rw [mul_assoc,← qD r.unop k]
    _ = _:=kd rfl fun k _=>by simp only [jz,kB,mul_assoc]
  convert h using 1
  ext l
  change (∑ j,v.1 j*jM (s.unop*r.unop) j l) -
   (∑ k,(∑ j,v.1 j*jM s.unop j k)*jM r.unop k l)=_
  congr 1;simp only [kv,kB,mul_assoc];exact Kg
 smul_zero r:=kb (map_zero (QR r.unop))
 smul_add r m₁ m₂:=kb (map_add (QR r.unop) m₁.1 m₂.1)
 add_smul r s m:=by
  obtain ⟨v,rfl⟩:=qE m
  refine (wE ⟨vu (r.unop+s.unop) v.1,qg _ v.2⟩
   ⟨vu r.unop v.1+vu s.unop v.1,wU.add_mem (qg _ v.2) (qg _ v.2)⟩).mpr ?_
  have h:=vw v.2 (jM (r.unop+s.unop))
   (fun j k=>jM r.unop j k+jM s.unop j k) fun j=>by
   rw [qD];simp only [jz,add_mul,kD]
   change wM j*(r.unop.1+s.unop.1)=jz (jM r.unop j)+jz (jM s.unop j)
   rw [mul_add,qD,qD]
  convert h using 1;ext k
  change (∑ j,v.1 j*jM (r.unop+s.unop) j k) -
   ((∑ j,v.1 j*jM r.unop j k)+(∑ j,v.1 j*jM s.unop j k))=_
  congr 1;rw [← kD];exact kd rfl fun j _=>(mul_add _ _ _).symm
 zero_smul m:=by
  obtain ⟨v,rfl⟩:=qE m
  refine (v5 ⟨vu 0 v.1,qg 0 v.2⟩).mpr ?_
  have h:=vw v.2 (jM 0) (fun _ _=>0) fun j=>by rw [qD];simp [jz]
  convert h using 1;ext k;simp [vu]
set_option synthInstance.maxHeartbeats 120000 in
instance instSMulCommClassMBim:SMulCommClass RRing RPrimeᵐᵒᵖ JS where
 smul_comm r s m:=kb (map_smul (QR s.unop) r m.1).symm
lemma zK:IsNoetherian RRing JS:=by
 have:=q8
 let e:(Fin 3 → IR) ≃ₗ[RRing] wU :=
  { toFun:=fun f=>⟨fun i=>(f i).1.1,fun i=>(vf (f i).1).mp (f i).2⟩
    invFun:=fun v=>fun i=>⟨⟨v.1 i,qh (v.2 i)⟩,(vf _).mpr (v.2 i)⟩
    left_inv:=fun _=>rfl
    right_inv:=fun _=>rfl
    map_add':=fun _ _=>rfl
    map_smul':=fun _ _=>rfl}
 have:IsNoetherian RRing IR:=inferInstance
 have:IsNoetherian RRing (Fin 3 → IR):=inferInstance
 have:IsNoetherian RRing wU:=isNoetherian_of_linearEquiv e
 exact isNoetherian_of_surjective vm (K8.mpr qE)
lemma zw:IsNoetherian RPrimeᵐᵒᵖ JS:=by
 classical
 have:=vT.2
 have hKR_fg:(kY (kc '' (KR:Set RPrime)):Ideal RPrimeᵐᵒᵖ).FG :=
  (inferInstance:IsNoetherian RPrimeᵐᵒᵖ RPrimeᵐᵒᵖ).noetherian _
 obtain ⟨S,hS⟩:=hKR_fg
 have hS_K:∀ s:S,s.1.unop.1 ∈ qQ:=fun s=>by
  have hmem:s.1 ∈ kY (kc '' (KR:Set RPrime)):=by rw [← hS];exact kQ s.2
  refine kP (p:=fun z _=>z.unop.1 ∈ qQ) ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨r,hr,rfl⟩;exact hr
  · exact qQ.zero_mem
  · intro _ _ _ _ h1 h2;exact qQ.add_mem h1 h2
  · intro c _ _ hz;exact QD hz c.unop
 choose cFn hcFn using fun s:S=>ww s.1.unop.1 (hS_K s)
 let gens:Finset JS:=(K9:Finset (Fin 3)).biUnion fun m =>
  S.attach.image fun s=>vm ⟨fun j=>(xT m - tT)*cFn s j,
   fun j=>jv (vj m) _⟩
 have hgen:kC RPrimeᵐᵒᵖ (gens:Set JS)=⊤:=by
  refine eq_top_iff.mpr fun q _=>?_
  obtain ⟨v,rfl⟩:=qE q
  have hrepI:∀ j:Fin 3,∃ t:Fin 3 → TRing,v.1 j=∑ m:Fin 3,(xT m - tT)*t m:=fun j=>by
   have hvI:kc (v.1 j) ∈ Qh:=v.2 j
   refine kP (p:=fun z _=>∃ t:Fin 3 → TRing,z.unop=∑ m:Fin 3,(xT m - tT)*t m)
    ?_ ?_ ?_ ?_ hvI
   · intro g hg;simp only [Kw,Kx] at hg
     rcases hg with rfl | rfl | rfl
     · exact ⟨![1,0,0],by simp [kZ]⟩
     · exact ⟨![0,1,0],by simp [kZ]⟩
     · exact ⟨![0,0,1],by simp [kZ]⟩
   · exact ⟨0,by simp⟩
   · rintro _ _ _ _ ⟨t₁,h₁⟩ ⟨t₂,h₂⟩
     exact ⟨t₁+t₂,by change _+_ = _;rw [h₁,h₂,← kD];exact kd rfl fun _ _=>(mul_add _ _ _).symm⟩
   · rintro c _ _ ⟨t,ht⟩
     exact ⟨fun m=>t m*c.unop,by change _*c.unop=_;rw [ht,kv];exact kd rfl fun _ _=>mul_assoc _ _ _⟩
  choose tFn htFn using hrepI
  have hv_eq:v=∑ m:Fin 3,∑ j:Fin 3,
   (⟨fun a=>(xT m - tT)*(if a=j then tFn j m else 0),
    fun a=>jv (vj m) _⟩:wU):=by
   apply kb;ext a
   have hs:∀ (S₁ : Finset (Fin 3)) (F:Fin 3 → wU),(∑ m ∈ S₁,F m).1 a=∑ m ∈ S₁,(F m).1 a:=fun S₁ F=>by
    induction S₁ using kz with
    | empty=>simp
    | insert x s hx ih=>rw [km hx,km hx];change (F x).1 a+_ = _;rw [ih]
   rw [hs,htFn a];refine kd rfl fun m _=>?_
   rw [hs];simp
  rw [hv_eq,map_sum]
  refine Ka _ fun m _=>?_
  rw [map_sum]
  refine Ka _ fun j _=>?_
  have hk_K:tFn j m*wM j ∈ qQ:=qQ.smul_mem (tFn j m) (show wM j ∈ qQ from zC j)
  have hk_mem:(⟨tFn j m*wM j,wy hk_K⟩:RPrime) ∈ KR:=hk_K
  have hsp:kc (⟨tFn j m*wM j,wy hk_K⟩:RPrime) ∈
   kY (S:Set RPrimeᵐᵒᵖ):=by
   rw [hS];exact k5 ⟨_,hk_mem,rfl⟩
  have hrepS:∃ r:S → RPrime,tFn j m*wM j=∑ s ∈ S.attach,s.1.unop.1*(r s).1:=by
   refine kP
    (p:=fun z _=>∃ r:S → RPrime,z.unop.1=∑ s ∈ S.attach,s.1.unop.1*(r s).1) ?_ ?_ ?_ ?_ hsp
   · intro g hg;exact ⟨fun s=>if s.1=g then 1 else 0,by
      rw [kx ⟨g,hg⟩]
      · simp
      · intro s _ hne;have:s.1 ≠ g:=fun h=>hne (kb h);simp [this]
      · intro hn;exact absurd (kU S ⟨g,hg⟩) hn⟩
   · exact ⟨0,by simp⟩
   · rintro _ _ _ _ ⟨r₁,h₁⟩ ⟨r₂,h₂⟩
     exact ⟨r₁+r₂,by change _+_ = _;rw [h₁,h₂,← kD];exact kd rfl fun _ _=>(mul_add _ _ _).symm⟩
   · rintro c _ _ ⟨r,hr⟩
     exact ⟨fun s=>r s*c.unop,by
      change _*c.unop.1=_;rw [hr,kv];exact kd rfl fun _ _=>mul_assoc _ _ _⟩
  obtain ⟨rFn,hrFn⟩:=hrepS
  have hmk_eq:vm ⟨fun a=>(xT m - tT)*(if a=j then tFn j m else 0),fun a=>jv (vj m) _⟩ =
   ∑ s ∈ S.attach,QS (rFn s) (vm ⟨fun a=>(xT m - tT)*cFn s a,fun a=>jv (vj m) _⟩):=by
   have hsum_eq:(∑ s ∈ S.attach,QS (rFn s) (vm ⟨fun a=>(xT m - tT)*cFn s a,fun a=>jv (vj m) _⟩)) =
    vm ⟨fun a=>(xT m - tT)*(∑ s ∈ S.attach,∑ b:Fin 3,cFn s b*jM (rFn s) b a),fun a=>jv (vj m) _⟩:=by
    have hstep:∀ s:S,QS (rFn s) (vm ⟨fun a=>(xT m - tT)*cFn s a,fun a=>jv (vj m) _⟩) =
     vm ⟨vu (rFn s) (fun a=>(xT m - tT)*cFn s a),
      qg (rFn s) (show (fun a=>(xT m - tT)*cFn s a) ∈ wU from fun a=>jv (vj m) _)⟩:=fun _=>rfl
    simp_rw [hstep,← map_sum]
    congr 1;apply kb;ext a
    have hs:∀ (S₁ : Finset S) (F:S → wU),(∑ s ∈ S₁,F s).1 a=∑ s ∈ S₁,(F s).1 a:=fun S₁ F=>by
     induction S₁ using kz with
     | empty=>simp
     | insert x s hx ih=>rw [km hx,km hx];change (F x).1 a+_ = _;rw [ih]
    rw [hs]
    change ∑ s ∈ S.attach,∑ b:Fin 3,(xT m - tT)*cFn s b*jM (rFn s) b a =
     (xT m - tT)*∑ s ∈ S.attach,∑ b:Fin 3,cFn s b*jM (rFn s) b a
    rw [kB]
    refine kd rfl fun s _=>?_
    rw [kB];exact kd rfl fun _ _=>mul_assoc _ _ _
   rw [hsum_eq];refine (wE _ _).mpr ?_
   have hrel:jz (fun a=>(if a=j then tFn j m else 0) -
    ∑ s ∈ S.attach,∑ b:Fin 3,cFn s b*jM (rFn s) b a)=0:=by
    simp only [jz,sub_mul,KJ]
    have h1:(∑ a:Fin 3,(if a=j then tFn j m else 0)*wM a)=tFn j m*wM j:=by simp
    have h2:(∑ a:Fin 3,(∑ s ∈ S.attach,∑ b:Fin 3,cFn s b*jM (rFn s) b a)*wM a) =
     ∑ s ∈ S.attach,s.1.unop.1*(rFn s).1:=by
     simp_rw [kv];rw [Kg]
     refine kd rfl fun s _=>?_
     rw [Kg]
     calc
      ∑ b:Fin 3,∑ a:Fin 3,cFn s b*jM (rFn s) b a*wM a
       = ∑ b:Fin 3,cFn s b*jz (jM (rFn s) b):=kd rfl fun b _=>by
        simp only [jz,kB,mul_assoc]
      _ = jz (cFn s)*(rFn s).1:=by
       rw [jz,kv];exact kd rfl fun b _=>by rw [qD,mul_assoc]
      _ = s.1.unop.1*(rFn s).1:=by rw [hcFn s]
    rw [h1,h2,hrFn,sub_self]
   have hm:=vQ
    (v:=fun _:Fin 3=>xT m - tT) (fun _=>vj m)
    (A:=fun i a=>if i=0 then (if a=j then tFn j m else 0) -
     ∑ s ∈ S.attach,∑ b:Fin 3,cFn s b*jM (rFn s) b a else 0)
    (fun i=>by
     fin_cases i
     · simpa [jz] using hrel
     · simp [jz]
     · simp [jz])
   have heq:(fun a=>(xT m - tT)*(if a=j then tFn j m else 0)) -
    (fun a=>(xT m - tT)*(∑ s ∈ S.attach,∑ b:Fin 3,cFn s b*jM (rFn s) b a)) =
    fun a=>∑ i:Fin 3,(xT m - tT)*(if i=0 then (if a=j then tFn j m else 0) -
     ∑ s ∈ S.attach,∑ b:Fin 3,cFn s b*jM (rFn s) b a else 0):=by
    ext a;simp [kZ,mul_sub]
   rwa [heq]
  rw [hmk_eq]
  refine Ka _ fun s _=>?_
  change kc (rFn s) • vm _ ∈ _
  refine k9 _ (kc (rFn s)) ?_
  exact kQ (Ke.mpr (pP.mpr
   ⟨m,pY _,k2 _ (kU _ s)⟩))
 have:IsNoetherian RPrimeᵐᵒᵖ (⊤ : Submodule RPrimeᵐᵒᵖ JS):=isNoetherian_of_fg_of_noetherian ⊤ ⟨gens,hgen⟩
 exact isNoetherian_of_linearEquiv (Submodule.topEquiv (R:=RPrimeᵐᵒᵖ) (M:=JS))
def jB (j:Fin 3) (f:PowerSeries ℂ):PowerSeries ℂ :=
 jl (jy j) f - lam j • f
lemma VU (j:Fin 3) (f g:PowerSeries ℂ) :
 jB j (f+g)=jB j f+jB j g:=by
 simp only [jB,Ja,smul_add];abel
lemma zx (j:Fin 3) (f g:PowerSeries ℂ) :
 jB j (f - g)=jB j f - jB j g:=by
 have h0:jB j 0=0:=by simp [jB,show jl (jy j) 0=0 from Kc fun n=>by
  cases n with | zero=>simp [jk] | succ k=>simp [ju]]
 have:=VU j (f - g) g
 rw [sub_add_cancel] at this;exact eq_sub_of_add_eq this.symm
lemma Jd (i j:Fin 3) (f:PowerSeries ℂ) :
 jB i (jB j f)=jB j (jB i f):=by
 have hsmul:∀ (k:Fin 3) (c:ℂ) (g:PowerSeries ℂ),jl (jy k) (c • g)=c • jl (jy k) g :=
  fun k c g=>Kc fun n=>by
   cases n with
   | zero=>simp [jk]
   | succ m =>
    rw [ju,map_smul,smul_eq_mul,ju,kB]
    refine kd rfl fun l _=>?_;simp [mul_left_comm,mul_assoc]
 have hsub:∀ (k:Fin 3) (g h:PowerSeries ℂ),jl (jy k) (g - h) =
  jl (jy k) g - jl (jy k) h:=fun k g h=>by
  have:=Ja (jy k) (g - h) h
  rw [sub_add_cancel] at this;exact eq_sub_of_add_eq this.symm
 simp only [jB,hsub,hsmul,smul_sub,smul_smul,mul_comm (lam i) (lam j)]
 rw [v9,v9,add_comm (jy j) (jy i)]
 abel
lemma wG (j:Fin 3) (N:ℕ) {f:PowerSeries ℂ}
 (hvan:∀ k ≤ N,ka k f=0) :
 ∀ k ≤ N,ka k (jB j f)=0:=fun k hk=>by
 rw [jB,map_sub,map_smul,smul_eq_mul,hvan k hk,mul_zero,sub_zero]
 cases k with
 | zero=>rw [jk,hvan 0 hk]
 | succ m =>
  rw [ju]
  refine kw fun l _=>?_
  rw [hvan (m+1 - l) (by omega),mul_zero]
lemma QM {f:PowerSeries ℂ} (h:jB 0 f=0):f=0:=by
 ext n;change ka n f=0
 by_contra hnz
 let S:Set ℕ:={m:ℕ | ka m f ≠ 0}
 let m₀:=sInf S
 have hm₀ : m₀ ∈ S:=pE ⟨n,hnz⟩
 have hvan:∀ m < m₀,ka m f=0:=fun m hlt=>by
  by_contra hc;exact not_le_of_gt hlt (pq hc)
 have hcoeff:=congr_arg (ka m₀) h
 rw [jB,map_sub,map_smul,smul_eq_mul,map_zero,sub_eq_zero] at hcoeff
 have hsig:ka m₀ (jl (jy 0) f)=ka m₀ f:=by
  cases hm:m₀ with
  | zero=>exact jk _ _
  | succ k =>
   rw [ju,pp]
   simp only [Ph,P7,pow_zero,one_mul,pV]
   rw [kw fun j hj=>by
    rw [kL] at hj
    rw [hvan (k+1 - (j+1)) (by omega),mul_zero],zero_add]
 rw [hsig] at hcoeff
 have:(1 - lam 0)*ka m₀ f=0:=by linear_combination hcoeff
 exact (mul_ne_zero (sub_ne_zero.mpr Q2.symm) hm₀) this
lemma qK (j:Fin 3) {f:PowerSeries ℂ} (hf:f ∈ B):jB j f ∈ B:=by
 rw [jB,sub_eq_add_neg]
 exact V2 (z0 (jy j) hf) (Wt (Wv (lam j) hf))
def jI:PowerSeries ℂ :=
 KM fun k=>if k < 2 then 0 else -((4:ℂ)^(k - 1)*((k - 1).factorial:ℂ))
lemma jQ:ka 0 jI=0:=by simp [jI]
lemma jV:ka 1 jI=0:=by simp [jI]
lemma zv (n:ℕ) :
 ka (n+2) jI=-((4:ℂ)^(n+1)*((n+1).factorial:ℂ)):=by
 simp [jI]
lemma wn (n:ℕ):jg jI (n+1)=-(4:ℂ)^(n+1):=by
 rw [jg,zv]
 have hf:((n+1).factorial:ℂ) ≠ 0:=kF.mpr (kM _)
 field_simp [hf]
lemma Qr:jI ∉ B:=fun hB=>by
 have hs:=hB (1 / 2) (by norm_num) (by norm_num)
 have ht:=hs.tendsto_atTop_zero
 have hge:∀ n:ℕ,(1:ℝ) ≤ ‖jg jI (n+1)‖*(1 / 2:ℝ)^(n+1):=fun n=>by
  rw [wn,norm_neg,norm_pow,show ‖(4:ℂ)‖=4 by norm_num,← mul_pow]
  norm_num;exact one_le_pow₀ (by norm_num)
 have ht1:Pe (fun n:ℕ=>‖jg jI (n+1)‖*(1 / 2:ℝ)^(n+1))
  Pf (nhds 0):=ht.comp (Filter.tendsto_add_atTop_nat 1)
 have:(1:ℝ) ≤ 0:=ge_of_tendsto' ht1 hge
 linarith
lemma Vk (z:ℂ) (m:ℕ) :
 ‖kN z - ∑ k ∈ kk m,z^k / (k.factorial:ℂ)‖ ≤
  (‖z‖^m / (m.factorial:ℝ))*pm ‖z‖:=by
 have hsum:HasSum (fun k:ℕ=>z^k / (k.factorial:ℂ)) (kN z):=by
  rw [Complex.exp_eq_exp_ℂ];exact NormedSpace.expSeries_div_hasSum_exp z
 have htail:HasSum (fun i:ℕ=>z^(m+i) / ((m+i).factorial:ℂ))
  (kN z - ∑ k ∈ kk m,z^k / (k.factorial:ℂ)):=by
  have:=(hasSum_nat_add_iff' m).mpr hsum
  simpa [add_comm m] using this
 have hrsum:HasSum (fun i:ℕ=>(‖z‖^m / (m.factorial:ℝ))*(‖z‖^i / (i.factorial:ℝ)))
  ((‖z‖^m / (m.factorial:ℝ))*pm ‖z‖):=by
  have hr:HasSum (fun i:ℕ=>‖z‖^i / (i.factorial:ℝ)) (pm ‖z‖):=by
   rw [Real.exp_eq_exp_ℝ];exact NormedSpace.expSeries_div_hasSum_exp ‖z‖
  exact hr.mul_left _
 have hle:∀ i:ℕ,‖z^(m+i) / ((m+i).factorial:ℂ)‖ ≤
  (‖z‖^m / (m.factorial:ℝ))*(‖z‖^i / (i.factorial:ℝ)):=fun i=>by
  rw [norm_div,norm_pow,Pd,pow_add]
  have hfac:m.factorial*i.factorial ≤ (m+i).factorial:=by
   have h1:=KK (Pq m i)
   rw [Nat.add_sub_cancel_left] at h1
   have hc:1 ≤ (m+i).choose m:=PX (Pq m i)
   nlinarith
  have hfacR:(m.factorial:ℝ)*(i.factorial:ℝ) ≤ ((m+i).factorial:ℝ):=by exact_mod_cast hfac
  calc
   ‖z‖^m*‖z‖^i / ((m+i).factorial:ℝ)
    ≤ ‖z‖^m*‖z‖^i / ((m.factorial:ℝ)*(i.factorial:ℝ)) :=
     div_le_div_of_nonneg_left (by positivity) (by positivity) hfacR
   _ = (‖z‖^m / (m.factorial:ℝ))*(‖z‖^i / (i.factorial:ℝ)):=by ring
 calc
  ‖kN z - ∑ k ∈ kk m,z^k / (k.factorial:ℂ)‖
   = ‖∑' i:ℕ,z^(m+i) / ((m+i).factorial:ℂ)‖:=by rw [htail.tsum_eq]
  _ ≤ ∑' i:ℕ,‖z^(m+i) / ((m+i).factorial:ℂ)‖:=norm_tsum_le_tsum_norm (by
   exact Summable.of_nonneg_of_le (fun _=>norm_nonneg _) hle hrsum.summable)
  _ ≤ ∑' i:ℕ,(‖z‖^m / (m.factorial:ℝ))*(‖z‖^i / (i.factorial:ℝ)) :=
   Summable.tsum_le_tsum hle
    (Summable.of_nonneg_of_le (fun _=>norm_nonneg _) hle hrsum.summable) hrsum.summable
  _ = (‖z‖^m / (m.factorial:ℝ))*pm ‖z‖:=hrsum.tsum_eq
lemma jD (j:Fin 3):jB j jI ∈ B:=by
 intro r hr0 _
 have hmaj:Summable (fun n:ℕ=>pm (‖jy j‖ / 4)*((‖jy j‖*r)^n / (n.factorial:ℝ))) :=
  (P1 (‖jy j‖*r)).mul_left _
 refine hmaj.of_nonneg_of_le (fun _=>by positivity) fun n=>?_
 cases n with
 | zero =>
  have h0:jg (jB j jI) 0=0:=by
   simp [jg,jB,jk,ju,jV,jQ]
  rw [h0,norm_zero,zero_mul];positivity
 | succ m =>
  have hbor_sig:jg (jl (jy j) jI) (m+1) =
   -(4:ℂ)^(m+1)*∑ k ∈ kk (m+1),(jy j / 4)^k / (k.factorial:ℂ):=by
   rw [jg,ju,xU]
   rw [show m+2 - (m+1)=1 by omega,jV,mul_zero,add_zero,x3]
   rw [kB]
   refine kd rfl fun k hk=>?_
   rw [kL] at hk
   rw [show m+1+1 - k=(m - k)+2 by omega,zv]
   have hfac:=KK (show k ≤ m+1 by omega)
   have hfacC:((m+1).choose k:ℂ)*(k.factorial:ℂ)*((m+1 - k).factorial:ℂ) =
    ((m+1).factorial:ℂ):=by exact_mod_cast hfac
   have h1:(m - k)+1=m+1 - k:=by omega
   rw [h1,show (4:ℂ)^(m+1)=(4:ℂ)^k*(4:ℂ)^(m+1 - k) by rw [← pow_add,show k+(m+1 - k)=m+1 by omega]]
   have hfk:(k.factorial:ℂ) ≠ 0:=kF.mpr (kM _)
   have hfm:((m+1).factorial:ℂ) ≠ 0:=kF.mpr (kM _)
   have h4k:(4:ℂ)^k ≠ 0:=pow_ne_zero _ (by norm_num)
   have hfmk:((m+1 - k).factorial:ℂ) ≠ 0:=kF.mpr (kM _)
   rw [div_pow,show ((m+1).choose k:ℂ)=((m+1).factorial:ℂ) / ((k.factorial:ℂ)*((m+1 - k).factorial:ℂ)) by
    rw [eq_div_iff (mul_ne_zero hfk hfmk)];linear_combination hfacC]
   field_simp [hfk,hfm,h4k,hfmk]
  have hbor:jg (jB j jI) (m+1) =
   (4:ℂ)^(m+1)*(kN (jy j / 4) -
    ∑ k ∈ kk (m+1),(jy j / 4)^k / (k.factorial:ℂ)):=by
   rw [jB,sub_eq_add_neg,vX,Qx,vY,
    hbor_sig,wn,lam];ring
  rw [hbor,norm_mul,norm_pow,show ‖(4:ℂ)‖=4 by norm_num]
  have htb:=Vk (jy j / 4) (m+1)
  have hn4 : ‖jy j / 4‖=‖jy j‖ / 4:=by rw [norm_div];norm_num
  rw [hn4] at htb
  calc
   (4:ℝ)^(m+1)*‖kN (jy j / 4) - _‖*r^(m+1)
    ≤ (4:ℝ)^(m+1)*(((‖jy j‖ / 4)^(m+1) / ((m+1).factorial:ℝ))*pm (‖jy j‖ / 4))*r^(m+1):=by gcongr
   _ = pm (‖jy j‖ / 4)*((‖jy j‖*r)^(m+1) / ((m+1).factorial:ℝ)):=by
    rw [div_pow,mul_pow];field_simp [pow_ne_zero (m+1) (by norm_num:(4:ℝ) ≠ 0)]
lemma Wm (j:Fin 3) (f:B) :
 ((qH (wM j)).unop f).1=kj*jB j f.1:=by
 have h1:qH (xT j)=JC (xA j):=jY (xA j)
 have h2:qH (algebraMap ℂ TRing (lam j)*tT) =
  JC (algebraMap ℂ ARing (lam j)*bJ):=by
  rw [show algebraMap ℂ TRing (lam j)*tT=jh (algebraMap ℂ ARing (lam j)*bJ) from (map_mul jh _ _).symm]
  exact jY _
 have hsub:(qH (wM j)).unop f =
  (JC (xA j)).unop f - (JC (algebraMap ℂ ARing (lam j)*bJ)).unop f:=by
  change (qH (xT j - algebraMap ℂ TRing (lam j)*tT)).unop f=_
  rw [map_sub,h1,h2];rfl
 have hval:=congr_arg ky hsub
 rw [hval,VX,map_mul]
 change (tB*jd (jy j) f).1 -
  ((JC bJ).unop ((JC (algebraMap ℂ ARing (lam j))).unop f)).1=_
 rw [Je,show algebraMap ℂ ARing (lam j)=⟨bI (algebraMap ℂ B (lam j)),bL _⟩ from rfl,
  w9]
 change kj*jl (jy j) f.1 - kj*(ku (lam j)*f.1)=_
 rw [jB,mul_sub];congr 1;simp [kV]
lemma Qb (j:Fin 3) (f:B) :
 ((qH (zE j)).unop f).1=jB j (kj*f.1):=by
 have h1:(qH (zE j*tT)).unop f=(qH (tT*wM j)).unop f:=by
  rw [show tT*wM j=zE j*tT from JW (wM j)]
 rw [map_mul,map_mul] at h1
 change (qH tT).unop ((qH (zE j)).unop f)=(qH (wM j)).unop ((qH tT).unop f) at h1
 rw [tT,jY] at h1
 have h2:=congr_arg ky h1
 rw [Je,Je f] at h2
 rw [Wm] at h2
 exact Kc fun n=>by
  have:=congr_arg (ka (n+1)) h2
  change ka (n+1) (kj*((qH (zE j)).unop f).1) =
   ka (n+1) (kj*jB j (kj*f.1)) at this
  simpa [pz] using this
lemma J7 (j:Fin 3) (f:B) :
 kj*((qH (JR j)).unop f).1=jB j (kj^2*f.1):=by
 have h1:(qH (JR j*tT)).unop f=(qH (tT*zE j)).unop f:=by
  rw [show tT*zE j=JR j*tT from JW (zE j)]
 rw [map_mul,map_mul] at h1
 change (qH tT).unop ((qH (JR j)).unop f)=(qH (zE j)).unop ((qH tT).unop f) at h1
 rw [tT,jY] at h1
 have h2:=congr_arg ky h1
 rw [Je,Je f] at h2
 rw [Qb] at h2
 change kj*((qH (JR j)).unop f).1=jB j (kj*(kj*f.1)) at h2
 simpa [pow_two,mul_assoc] using h2
private def j0 (b:B):TRing:=jh ⟨bI b,bL b⟩
private lemma Ji (a b:B):j0 (a*b)=j0 a*j0 b:=by
 dsimp only [j0];rw [← map_mul];congr 1;apply kb
 change bG 0 (a*b)=bG 0 a*bG 0 b
 simp [bO,j9,bS]
private lemma Wr:j0 tB=tT:=rfl
private def wF (r:PowerSeries ℂ) (hr:∀ j:Fin 3,jB j r ∈ B) (j:Fin 3):B :=
 ⟨QF (jB j r),Qg (hr j)⟩
private def Vd (r:PowerSeries ℂ) (hr:∀ j:Fin 3,jB j r ∈ B):Fin 3 → TRing :=
 ![j0 (wF r hr 2),-j0 (wF r hr 1),j0 (wF r hr 0)]
private lemma wX (r:PowerSeries ℂ) (hr:∀ j:Fin 3,jB j r ∈ B) (j:Fin 3) :
 (rho (j0 (wF r hr j))).1=QF (jB j r) :=
 congr_arg ky (jZ (wF r hr j))
private lemma zt (r:PowerSeries ℂ)
 (h0:ka 0 r=0) (h1:ka 1 r=0)
 (hr:∀ j:Fin 3,jB j r ∈ B) :
 ∀ k:Fin 3,vI (jA (Vd r hr) k):=fun k=>by
 have hd0:∀ j:Fin 3,ka 0 (jB j r)=0:=fun j =>
  wG j 0 (fun m hm=>by rw [xI.mp hm];exact h0) 0 le_rfl
 have hXd:∀ j:Fin 3,kj*QF (jB j r)=jB j r:=fun j=>wN (hd0 j)
 rw [jr]
 apply kb
 fin_cases k
 · simp only [jA,QQ,Vd,kZ,p7,p8,
    p9,Pa,PO,PP,PQ,
    PR,mul_zero,add_zero,map_add,map_neg,wh,
    xJ,Pb,xK,Qb,wX,mul_neg,hXd]
   rw [Jd 1 2]
   exact add_neg_cancel _
 · simp only [jA,QQ,Vd,kZ,p7,p8,
    p9,Pa,PO,PP,PQ,
    PR,mul_zero,add_zero,map_add,map_neg,wh,
    xL,xM,xJ,Pb,
    xK,Qb,wX,hXd]
   rw [Jd 0 2]
   exact neg_add_cancel _
 · simp only [jA,QQ,Vd,kZ,p7,p8,
    p9,Pa,PO,PP,PQ,
    PR,mul_zero,zero_add,map_add,map_neg,wh,
    xL,xM,xJ,Pb,
    xK,neg_neg,Qb,wX,mul_neg,hXd]
   rw [Jd 0 1]
   exact add_neg_cancel _
private def eta (r:PowerSeries ℂ) (h0:ka 0 r=0) (h1:ka 1 r=0)
 (hr:∀ j:Fin 3,jB j r ∈ B):JS :=
 vm ⟨jA (Vd r hr),zt r h0 h1 hr⟩
private lemma WB (r₁ r₂ : PowerSeries ℂ)
 (h10:ka 0 r₁=0) (h11:ka 1 r₁=0) (h1B:∀ j,jB j r₁ ∈ B)
 (h20:ka 0 r₂=0) (h21:ka 1 r₂=0) (h2B:∀ j,jB j r₂ ∈ B) :
 eta r₁ h10 h11 h1B - eta r₂ h20 h21 h2B =
  eta (r₁ - r₂) (by rw [map_sub,h10,h20,sub_self]) (by rw [map_sub,h11,h21,sub_self])
   (fun j=>by rw [zx];exact B.sub_mem (h1B j) (h2B j)):=by
 dsimp only [eta];rw [← map_sub];congr 1;apply kb;ext k
 change jA (Vd r₁ h1B) k - jA (Vd r₂ h2B) k=jA (Vd (r₁ - r₂) _) k
 simp only [jA,← KJ,← sub_mul]
 refine kd rfl fun i _=>?_;congr 1
 have hsub_lift:∀ a b:B,j0 a - j0 b=j0 (a - b):=fun a b=>by
  dsimp only [j0];rw [← map_sub];congr 1;exact kb (bN fun ρ=>by
   by_cases h : ρ=0 <;> simp [h,bI,bM,SkewL.coeff_sub])
 have hdiv_sub:∀ j:Fin 3,QF (jB j r₁) - QF (jB j r₂)=QF (jB j (r₁ - r₂)):=fun j =>
  Kc fun n=>by simp [wK,zx]
 have hneg:∀ a b:B,j0 (b - a)=-j0 (a - b):=fun a b=>by
  rw [← hsub_lift,← hsub_lift];abel
 fin_cases i
 · change j0 (wF r₁ h1B 2) - j0 (wF r₂ h2B 2)=j0 (wF (r₁ - r₂) _ 2)
   rw [hsub_lift];congr 1;exact kb (hdiv_sub 2)
 · change -j0 (wF r₁ h1B 1) - (-j0 (wF r₂ h2B 1))=-j0 (wF (r₁ - r₂) _ 1)
   rw [sub_neg_eq_add,add_comm,← sub_eq_add_neg,hsub_lift,hneg]
   congr 1;congr 1;exact kb (hdiv_sub 1)
 · change j0 (wF r₁ h1B 0) - j0 (wF r₂ h2B 0)=j0 (wF (r₁ - r₂) _ 0)
   rw [hsub_lift];congr 1;exact kb (hdiv_sub 0)
private lemma J6 (b:B) :
 let r:=kj^2*b.1
 eta r (by change ka 0 (kj^2*b.1)=0;rw [pow_two,mul_assoc,PM])
  (by change ka 1 (kj^2*b.1)=0;rw [pow_two,mul_assoc,pz,PM])
  (fun j=>qK j (zg (by simpa [pow_two] using zg zh zh) b.2))=0:=by
 intro r
 dsimp only [eta]
 refine (v5 _).mpr ?_
 have hrB:∀ j:Fin 3,jB j r ∈ B :=
  fun j=>qK j (zg (by simpa [pow_two] using zg zh zh) b.2)
 have hI:∀ i:Fin 3,vI (Vd r hrB i - j0 b*Qs i):=fun i=>by
  rw [jr,map_sub,wh,j0,jZ]
  apply kb
  refine Kc fun n=>?_
  have h0:ka 0 r=0:=by
   change ka 0 (kj^2*b.1)=0;rw [pow_two,mul_assoc,PM]
  have hd0:∀ j:Fin 3,ka 0 (jB j r)=0:=fun j =>
   wG j 0 (fun m hm=>by rw [xI.mp hm];exact h0) 0 le_rfl
  have hXd:∀ j:Fin 3,kj*QF (jB j r)=jB j r:=fun j=>wN (hd0 j)
  suffices hx:kj*(rho (Vd r hrB i) - (qH (Qs i)).unop b).1=0 by
   have:=congr_arg (ka (n+1)) hx
   simpa [pz] using this
  rw [Subalgebra.coe_sub,mul_sub]
  fin_cases i
  · change kj*(rho (j0 (wF r hrB 2))).1 - kj*((qH (JR 2)).unop b).1=0
    rw [wX,hXd,J7,sub_self]
  · change kj*(rho (-j0 (wF r hrB 1))).1 - kj*((qH (-JR 1)).unop b).1=0
    rw [map_neg,Pb,mul_neg,wX,hXd,
     map_neg,xL,xM,Pb,mul_neg,J7,sub_self]
  · change kj*(rho (j0 (wF r hrB 0))).1 - kj*((qH (JR 0)).unop b).1=0
    rw [wX,hXd,J7,sub_self]
 refine ⟨fun i=>Vd r hrB i - j0 b*Qs i,hI,?_⟩
 ext k
 change jA (Vd r hrB) k=jA (fun i=>Vd r hrB i - j0 b*Qs i) k
 have:jA (fun i=>Vd r hrB i - j0 b*Qs i) k =
  jA (Vd r hrB) k - jA (fun i=>j0 b*Qs i) k:=by
  simp only [jA,sub_mul,KJ]
 rw [this,zr];simp
private lemma JI :
 eta jI jQ jV jD ≠ 0:=fun hz=>by
 obtain ⟨u,huI,huq⟩:=(v5 _).mp hz
 have hrel:jA (Vd jI jD - u)=0:=by
  ext k;simp only [jA,K7,sub_mul,KJ]
  change jA (Vd jI jD) k - jA u k=0
  rw [show jA (Vd jI jD) k=jA u k from congr_fun huq k,sub_self]
 obtain ⟨a,ha⟩:=QZ _ hrel
 have h2:=congr_arg rho (congr_fun ha 2)
 rw [K7,map_sub,jF (huI 2),sub_zero,wh] at h2
 have h3:=congr_arg (fun z:B=>kj*z.1) h2
 change kj*(rho (j0 (wF jI jD 0))).1 =
  kj*((qH (JR 0)).unop (rho a)).1 at h3
 have hXd0:kj*QF (jB 0 jI)=jB 0 jI :=
  wN (wG 0 0 (fun m hm=>by rw [xI.mp hm];exact jQ) 0 le_rfl)
 rw [wX,hXd0,J7] at h3
 have hGeq:jI=kj^2*(rho a).1 :=
  sub_eq_zero.mp (QM (by rw [zx,h3,sub_self]))
 have hGB:jI ∈ B:=by
  rw [hGeq];exact zg (by simpa [pow_two] using zg zh zh) (rho a).2
 exact Qr hGB
set_option synthInstance.maxHeartbeats 120000 in
private def wW:ℕ → Ideal RRing
 | 0=>1
 | n+1=>wW n*IR
set_option synthInstance.maxHeartbeats 120000 in
private lemma Vq (n:ℕ):IR*wW n=wW n*IR:=by
 induction n with
 | zero=>simp [wW]
 | succ k ih =>
  calc
   IR*(wW k*IR)=(IR*wW k)*IR:=(mul_assoc _ _ _).symm
   _ = (wW k*IR)*IR:=by rw [ih]
set_option synthInstance.maxHeartbeats 120000 in
private lemma VO (n:ℕ):wW (n+1)=IR*wW n:=(Vq n).symm
set_option synthInstance.maxHeartbeats 120000 in
lemma QY:∀ (n:ℕ) (z:TRing),vI z → ∀ y ∈ TI^n,
 ∃ r:RRing,r.1=z*y ∧ r ∈ wW (n+1):=fun n=>by
 induction n with
 | zero =>
  intro z hz y hy
  rw [Kf,Kj] at hy
  let zy:RRing:=⟨z*y,qh (jv hz y)⟩
  refine ⟨zy,rfl,?_⟩
  have hzy:zy=1*zy:=(one_mul zy).symm
  rw [wW,wW,hzy]
  exact KE (by rw [Kj];trivial) ((vf zy).mpr (jv hz y))
 | succ n ih =>
  intro z hz y hy
  have hpow_l:∀ m:ℕ,TI^(m+1)=TI*TI^m:=fun m=>by
   induction m with
   | zero =>
    rw [Kd,Kf]
    refine le_antisymm ?_ ?_
    · intro x hx
      have:x=x*1:=(mul_one x).symm
      rw [this];exact KE hx (by rw [Kj];trivial)
    · exact p3.mpr fun a ha b _=>zH ha b
   | succ k ihk=>calc TI^(k+2)=TI^(k+1)*TI:=KZ TI
    _ = (TI*TI^k)*TI:=by rw [ihk]
    _ = TI*(TI^k*TI):=mul_assoc _ _ _
    _ = TI*TI^(k+1):=by rw [← KZ TI]
  rw [hpow_l n] at hy
  refine K0 hy ?_ ?_
  · intro u hu v hv
    refine kP
     (p:=fun w _=>∀ z:TRing,vI z → ∃ r:RRing,r.1=z*(w*v) ∧ r ∈ wW (n+2))
     ?_ ?_ ?_ ?_ hu z hz
    · intro i hi z' hz'
      obtain ⟨r',hr',hm'⟩:=ih i hi v hv
      refine ⟨⟨z',qh hz'⟩*r',by change z'*r'.1=_;rw [hr'],?_⟩
      rw [VO (n+1)]
      exact KE ((vf _).mpr hz') hm'
    · intro _ _;exact ⟨0,by simp,(wW (n+2)).zero_mem⟩
    · rintro _ _ _ _ h1 h2 z' hz'
      obtain ⟨r₁,hr₁,hm₁⟩:=h1 z' hz';obtain ⟨r₂,hr₂,hm₂⟩:=h2 z' hz'
      exact ⟨r₁+r₂,by change r₁.1+r₂.1=_;rw [hr₁,hr₂,add_mul,mul_add],(wW (n+2)).add_mem hm₁ hm₂⟩
    · rintro c _ _ h1 z' hz'
      obtain ⟨r₁,hr₁,hm₁⟩:=h1 (z'*c) (jv hz' c)
      exact ⟨r₁,by change r₁.1=z'*((c*_)*v);rw [hr₁,mul_assoc,mul_assoc],hm₁⟩
  · rintro _ _ ⟨r₁,h₁,m₁⟩ ⟨r₂,h₂,m₂⟩
    exact ⟨r₁+r₂,by change r₁.1+r₂.1=_;rw [h₁,h₂,mul_add],(wW (n+2)).add_mem m₁ m₂⟩
lemma zU (n:ℕ) (hn:1 ≤ n) :
 ∃ v:wU,(∀ k:Fin 3,∃ r:RRing,r.1=v.1 k ∧ r ∈ wW (n+1)) ∧
  vm v=eta jI jQ jV jD:=by
 obtain ⟨d,hd1,hmd⟩:=QO
 let P:PowerSeries ℂ:=KM fun k=>if k ≤ d*n then ka k jI else 0
 have hP_B:P ∈ B:=fun r hr0 _ =>
  summable_of_ne_finset_zero (s:=kk (d*n+1)) fun k hk=>by
   have:¬(k+1 ≤ d*n):=by rw [kL] at hk;omega
   simp [jg,P,this]
 have hP0:ka 0 P=0:=by simp [P,jQ]
 have hP1:ka 1 P=0:=by simp [P,jV]
 have hGPB:∀ j:Fin 3,jB j (jI - P) ∈ B :=
  fun j=>by rw [zx];exact B.sub_mem (jD j) (qK j hP_B)
 let bP:B:=⟨QF (QF P),Qg (Qg hP_B)⟩
 have hPeq:P=kj^2*bP.1:=by
  have h1:kj*QF P=P:=wN hP0
  have h2:kj*QF (QF P)=QF P:=wN (by simp [wK,hP1])
  calc
   P=kj*QF P:=h1.symm
   _ = kj*(kj*QF (QF P)):=by rw [h2]
   _ = kj^2*bP.1:=by rw [pow_two,mul_assoc]
 have heta_eq:eta jI jQ jV jD =
  eta (jI - P) (by rw [map_sub,jQ,hP0,sub_self])
   (by rw [map_sub,jV,hP1,sub_self]) hGPB:=by
  have hsub:=WB jI P jQ jV jD
   hP0 hP1 (fun j=>qK j hP_B)
  have hzero:eta P hP0 hP1 (fun j=>qK j hP_B)=0:=by
   have heq:∀ (r₁ r₂ : PowerSeries ℂ) (_:r₁=r₂) (h10 h11 h1B h20 h21 h2B),
    eta r₁ h10 h11 h1B=eta r₂ h20 h21 h2B:=by rintro _ _ rfl _ _ _ _ _ _;rfl
   rw [heq P (kj^2*bP.1) hPeq hP0 hP1 _ _ _ _]
   exact J6 bP
  rw [hzero,sub_zero] at hsub;exact hsub
 have hdiv_pow:∀ j:Fin 3,∃ q:B,QF (jB j (jI - P))=tB^(d*n)*q:=fun j=>by
  have hvanGP:∀ k ≤ d*n,ka k (jI - P)=0:=fun k hk=>by
   simp [P,hk]
  have hvanD:=wG j (d*n) hvanGP
  have hmemB:QF (jB j (jI - P)) ∈ B:=Qg (hGPB j)
  have hvanDiv:∀ k < d*n,ka k (QF (jB j (jI - P)))=0:=fun k hk=>by
   rw [wK];exact hvanD (k+1) (by omega)
  obtain ⟨q,hqB,hqeq⟩:=qZ hmemB (d*n) hvanDiv
  exact ⟨⟨q,hqB⟩,hqeq⟩
 choose qFn hqFn using hdiv_pow
 let v:wU:=⟨jA (Vd (jI - P) hGPB),
  zt (jI - P) (by rw [map_sub,jQ,hP0,sub_self])
   (by rw [map_sub,jV,hP1,sub_self]) hGPB⟩
 refine ⟨v,fun k=>?_,heta_eq.symm⟩
 have htdn:∃ y:TRing,v.1 k=tT^(d*n)*y:=by
  have hlift_pow:j0 (tB^(d*n))=tT^(d*n):=by
   induction (d*n) with
   | zero=>exact map_one jh
   | succ m ih=>rw [pow_succ,Ji,ih,Wr,pow_succ]
  have hp_fac:∀ i:Fin 3,∃ r:TRing,Vd (jI - P) hGPB i=tT^(d*n)*r:=fun i=>by
   fin_cases i
   · refine ⟨j0 (qFn 2),?_⟩
     change j0 (wF (jI - P) hGPB 2)=_
     rw [show wF (jI - P) hGPB 2=tB^(d*n)*qFn 2 from kb (hqFn 2),
      Ji,hlift_pow]
   · refine ⟨-j0 (qFn 1),?_⟩
     change -j0 (wF (jI - P) hGPB 1)=_
     rw [show wF (jI - P) hGPB 1=tB^(d*n)*qFn 1 from kb (hqFn 1),
      Ji,hlift_pow]
     have hneg:tT^(d*n)*(-j0 (qFn 1))+tT^(d*n)*j0 (qFn 1)=0:=by
      rw [← mul_add,show -j0 (qFn 1)+j0 (qFn 1)=0 from neg_add_cancel _,mul_zero]
     exact (eq_neg_of_add_eq_zero_left hneg).symm
   · refine ⟨j0 (qFn 0),?_⟩
     change j0 (wF (jI - P) hGPB 0)=_
     rw [show wF (jI - P) hGPB 0=tB^(d*n)*qFn 0 from kb (hqFn 0),
      Ji,hlift_pow]
  choose rFn hrFn using hp_fac
  refine ⟨∑ i:Fin 3,rFn i*QQ i k,?_⟩
  change ∑ i:Fin 3,Vd (jI - P) hGPB i*QQ i k=_
  rw [kB];exact kd rfl fun i _=>by rw [hrFn i,mul_assoc]
 obtain ⟨z,hzI,hvz⟩:=Q0 (v.2 k) htdn
 have htd_TI:tT^d ∈ TI:=hmd (yd (by
  change jh bJ ∈ qu 1;rw [jj,jf]
  simp [Jb,bJ,bI,tB]) d)
 have htdn_TI:tT^(d*n) ∈ TI^n:=by rw [pow_mul];exact yd htd_TI n
 obtain ⟨r,hrval,hrIR⟩:=QY n z hzI (tT^(d*n)) htdn_TI
 exact ⟨r,by rw [hrval,← hvz],hrIR⟩
structure TriRing:Type where
 a:RRing
 m:JS
 b:RPrime
lemma TriRing.ext {x y:TriRing} (ha:x.a=y.a) (hm:x.m=y.m) (hb:x.b=y.b) :
 x=y:=by cases x;cases y;simp_all
set_option synthInstance.maxHeartbeats 120000 in
instance instSMulRRingMBim:SMul RRing JS :=
 ⟨@SMul.smul RRing JS (pW vE.mkQ wU).module.toSMul⟩
instance:Zero TriRing:=⟨⟨0,0,0⟩⟩
instance:One TriRing:=⟨⟨1,0,1⟩⟩
instance:Add TriRing:=⟨fun x y=>⟨x.a+y.a,x.m+y.m,x.b+y.b⟩⟩
instance:Neg TriRing:=⟨fun x=>⟨-x.a,-x.m,-x.b⟩⟩
instance:Sub TriRing:=⟨fun x y=>⟨x.a - y.a,x.m - y.m,x.b - y.b⟩⟩
instance:Mul TriRing:=⟨fun x y=>⟨x.a*y.a,x.a • y.m+kc y.b • x.m,x.b*y.b⟩⟩
private lemma QL {A M B:Type} [Ring A] [Ring B] [AddCommGroup M]
 [Module A M] [Module Bᵐᵒᵖ M] (xa:A) (xm ym zm:M) (yb zb:B) :
 xa • (ym+zm)+kc (yb+zb) • xm =
  (xa • ym+kc yb • xm)+(xa • zm+kc zb • xm):=by
 rw [smul_add,KT,add_smul];abel
private lemma Qp {A M B:Type} [Ring A] [Ring B] [AddCommGroup M]
 [Module A M] [Module Bᵐᵒᵖ M] (xa ya:A) (xm ym zm:M) (zb:B) :
 (xa+ya) • zm+kc zb • (xm+ym) =
  (xa • zm+kc zb • xm)+(ya • zm+kc zb • ym):=by
 rw [add_smul,smul_add];abel
private lemma Qz {A M B:Type} [Ring A] [Ring B] [AddCommGroup M]
 [Module A M] [Module Bᵐᵒᵖ M] (xm:M) (xb:B) :
 (0:A) • xm+kc xb • (0:M)=0:=by
 rw [zero_smul,smul_zero,add_zero]
private lemma z2 {A M B:Type} [Ring A] [Ring B] [AddCommGroup M]
 [Module A M] [Module Bᵐᵒᵖ M] (xa:A) (xm:M) :
 xa • (0:M)+kc (0:B) • xm=0:=by
 rw [smul_zero,ye,zero_smul,add_zero]
private lemma Vo {A M B:Type} [Ring A] [Ring B] [AddCommGroup M]
 [Module A M] [Module Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]
 (xa ya:A) (xm ym zm:M) (yb zb:B) :
 (xa*ya) • zm+kc zb • (xa • ym+kc yb • xm) =
  xa • (ya • zm+kc zb • ym)+kc (yb*zb) • xm:=by
 rw [mul_smul,smul_add,smul_add,(smul_comm xa (kc zb) ym).symm,
  pv,mul_smul];abel
private lemma V5 {A M B:Type} [Ring A] [Ring B] [AddCommGroup M]
 [Module A M] [Module Bᵐᵒᵖ M] (xm:M) (xb:B) :
 (1:A) • xm+kc xb • (0:M)=xm:=by
 rw [one_smul,smul_zero,add_zero]
private lemma VP {A M B:Type} [Ring A] [Ring B] [AddCommGroup M]
 [Module A M] [Module Bᵐᵒᵖ M] (xa:A) (xm:M) :
 xa • (0:M)+kc (1:B) • xm=xm:=by
 rw [smul_zero,yf,one_smul,zero_add]
instance:Ring TriRing where
 zero:=0
 one:=1
 add:=(·+·)
 neg:=Neg.neg
 sub:=(· - ·)
 mul:=(·*·)
 add_assoc x y z:=TriRing.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
 zero_add x:=TriRing.ext (zero_add _) (zero_add _) (zero_add _)
 add_zero x:=TriRing.ext (add_zero _) (add_zero _) (add_zero _)
 neg_add_cancel x:=TriRing.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
 add_comm x y:=TriRing.ext (add_comm _ _) (add_comm _ _) (add_comm _ _)
 nsmul n x:=⟨n • x.a,n • x.m,n • x.b⟩
 zsmul n x:=⟨n • x.a,n • x.m,n • x.b⟩
 nsmul_zero x:=TriRing.ext (zero_nsmul _) (zero_nsmul _) (zero_nsmul _)
 nsmul_succ n x:=TriRing.ext (succ_nsmul _ _) (succ_nsmul _ _) (succ_nsmul _ _)
 zsmul_zero' x:=TriRing.ext (zero_zsmul _) (zero_zsmul _) (zero_zsmul _)
 zsmul_succ' n x:=TriRing.ext (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _)
 zsmul_neg' n x:=TriRing.ext (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _)
 sub_eq_add_neg x y:=TriRing.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
 left_distrib x y z:=TriRing.ext (mul_add _ _ _)
  (QL x.a x.m y.m z.m y.b z.b) (mul_add _ _ _)
 right_distrib x y z:=TriRing.ext (add_mul _ _ _)
  (Qp x.a y.a x.m y.m z.m z.b) (add_mul _ _ _)
 zero_mul x:=TriRing.ext (zero_mul _) (Qz x.m x.b) (zero_mul _)
 mul_zero x:=TriRing.ext (mul_zero _) (z2 x.a x.m) (mul_zero _)
 mul_assoc x y z:=TriRing.ext (mul_assoc _ _ _)
  (Vo x.a y.a x.m y.m z.m y.b z.b) (mul_assoc _ _ _)
 one_mul x:=TriRing.ext (one_mul _) (V5 x.m x.b) (one_mul _)
 mul_one x:=TriRing.ext (mul_one _) (VP x.a x.m) (mul_one _)
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 120000 in
lemma zq:IsNoetherianRing TriRing:=by
 have:=q8
 have:=zK
 have:=vT.1
 rw [isNoetherianRing_iff,isNoetherian_iff]
 refine (wellFoundedGT_iff_monotone_chain_condition.mpr fun L=>?_).wf
 let La:ℕ →o Ideal RRing :=
  { toFun:=fun n =>
     { carrier:={a | ∃ x ∈ L n,x.a=a}
       zero_mem':=⟨0,(L n).zero_mem,rfl⟩
       add_mem':=fun ⟨x,hx,hxa⟩ ⟨y,hy,hya⟩=>⟨x+y,(L n).add_mem hx hy,by change x.a+y.a=_;rw [hxa,hya]⟩
       smul_mem':=fun r _ ⟨x,hx,hxa⟩=>⟨⟨r,0,0⟩*x,(L n).smul_mem _ hx,by change r*x.a=_;rw [hxa];rfl⟩}
    monotone':=fun _ _ hmn _ ⟨x,hx,hxa⟩=>⟨x,L.monotone hmn hx,hxa⟩}
 let Lm:ℕ →o Submodule RRing JS :=
  { toFun:=fun n =>
     { carrier:={m | ∃ x ∈ L n,x.a=0 ∧ x.m=m}
       zero_mem':=⟨0,(L n).zero_mem,rfl,rfl⟩
       add_mem':=fun ⟨x,hx,hxa,hxm⟩ ⟨y,hy,hya,hym⟩ =>
        ⟨x+y,(L n).add_mem hx hy,by change x.a+y.a=0;rw [hxa,hya,add_zero],
         by change x.m+y.m=_;rw [hxm,hym]⟩
       smul_mem':=fun r _ ⟨x,hx,hxa,hxm⟩ =>
        ⟨⟨r,0,0⟩*x,(L n).smul_mem _ hx,by change r*x.a=0;rw [hxa,mul_zero],
         by
          change r • x.m+kc x.b • (0:JS)=r • _
          rw [instModuleRPrimeOpMBim.smul_zero (kc x.b),add_zero,hxm]⟩}
    monotone':=fun _ _ hmn _ ⟨x,hx,h1,h2⟩=>⟨x,L.monotone hmn hx,h1,h2⟩}
 let Lb:ℕ →o Ideal RPrime :=
  { toFun:=fun n =>
     { carrier:={b | ∃ x ∈ L n,x.a=0 ∧ x.m=0 ∧ x.b=b}
       zero_mem':=⟨0,(L n).zero_mem,rfl,rfl,rfl⟩
       add_mem':=fun ⟨x,hx,hxa,hxm,hxb⟩ ⟨y,hy,hya,hym,hyb⟩ =>
        ⟨x+y,(L n).add_mem hx hy,by change x.a+y.a=0;simp [hxa,hya],
         by change x.m+y.m=0;simp [hxm,hym],by change x.b+y.b=_;rw [hxb,hyb]⟩
       smul_mem':=fun r _ ⟨x,hx,hxa,hxm,hxb⟩ =>
        ⟨⟨0,0,r⟩*x,(L n).smul_mem _ hx,by change (0:RRing)*x.a=0;simp,
         by
          change (0:RRing) • x.m+kc x.b • (0:JS)=0
          exact Qz x.m x.b,
         by change r*x.b=_;rw [hxb];rfl⟩}
    monotone':=fun _ _ hmn _ ⟨x,hx,h1,h2,h3⟩=>⟨x,L.monotone hmn hx,h1,h2,h3⟩}
 obtain ⟨N₁,hN₁⟩:=j6 ((isNoetherian_iff (R:=RRing) (M:=RRing)).mp inferInstance) La
 obtain ⟨N₂,hN₂⟩:=j6 ((isNoetherian_iff (R:=RRing) (M:=JS)).mp inferInstance) Lm
 obtain ⟨N₃,hN₃⟩:=j6 ((isNoetherian_iff (R:=RPrime) (M:=RPrime)).mp inferInstance) Lb
 let N:=max N₁ (max N₂ N₃)
 refine ⟨N,fun n hn=>le_antisymm (L.monotone hn) fun x hx=>?_⟩
 have ha:x.a ∈ La N:=by rw [← hN₁ N (by omega),hN₁ n (by omega)];exact ⟨x,hx,rfl⟩
 obtain ⟨y₁,hy₁,hy₁a⟩:=ha
 let x₁:=x - y₁
 have hx₁ : x₁ ∈ L n:=(L n).sub_mem hx (L.monotone hn hy₁)
 have hx₁a:x₁.a=0:=by change x.a - y₁.a=0;rw [hy₁a,sub_self]
 have hm:x₁.m ∈ Lm N:=by rw [← hN₂ N (by omega),hN₂ n (by omega)];exact ⟨x₁,hx₁,hx₁a,rfl⟩
 obtain ⟨y₂,hy₂,hy₂a,hy₂m⟩:=hm
 let x₂:=x₁ - y₂
 have hx₂ : x₂ ∈ L n:=(L n).sub_mem hx₁ (L.monotone hn hy₂)
 have hx₂a:x₂.a=0:=by change x₁.a - y₂.a=0;simp [hx₁a,hy₂a]
 have hx₂m:x₂.m=0:=by change x₁.m - y₂.m=0;simp [hy₂m]
 have hb:x₂.b ∈ Lb N:=by rw [← hN₃ N (by omega),hN₃ n (by omega)];exact ⟨x₂,hx₂,hx₂a,hx₂m,rfl⟩
 obtain ⟨y₃,hy₃,hy₃a,hy₃m,hy₃b⟩:=hb
 have hx₂_eq:x₂=y₃:=TriRing.ext (by rw [hx₂a,hy₃a]) (by rw [hx₂m,hy₃m]) hy₃b.symm
 have:x=y₁+y₂+y₃:=by rw [← hx₂_eq];dsimp only [x₂,x₁];abel
 rw [this];exact (L N).add_mem ((L N).add_mem hy₁ hy₂) hy₃
set_option maxHeartbeats 400000 in
lemma w6:IsNoetherianRing TriRingᵐᵒᵖ:=by
 have:=qT
 have:=zw
 have:=vT.2
 rw [isNoetherianRing_iff,isNoetherian_iff]
 refine (wellFoundedGT_iff_monotone_chain_condition.mpr fun L=>?_).wf
 let Lb:ℕ →o Ideal RPrimeᵐᵒᵖ :=
  { toFun:=fun n =>
     { carrier:={b | ∃ x ∈ L n,x.unop.b=b.unop}
       zero_mem':=⟨0,(L n).zero_mem,rfl⟩
       add_mem':=fun ⟨x,hx,hxb⟩ ⟨y,hy,hyb⟩=>⟨x+y,(L n).add_mem hx hy,by change x.unop.b+y.unop.b=_;rw [hxb,hyb];rfl⟩
       smul_mem':=fun r _ ⟨x,hx,hxb⟩=>⟨kc ⟨0,0,r.unop⟩*x,(L n).smul_mem _ hx,by change x.unop.b*r.unop=_;rw [hxb];rfl⟩}
    monotone':=fun _ _ hmn _ ⟨x,hx,h⟩=>⟨x,L.monotone hmn hx,h⟩}
 let Lm:ℕ →o Submodule RPrimeᵐᵒᵖ JS :=
  { toFun:=fun n =>
     { carrier:={m | ∃ x ∈ L n,x.unop.b=0 ∧ x.unop.m=m}
       zero_mem':=⟨0,(L n).zero_mem,rfl,rfl⟩
       add_mem':=fun ⟨x,hx,hxb,hxm⟩ ⟨y,hy,hyb,hym⟩ =>
        ⟨x+y,(L n).add_mem hx hy,by change x.unop.b+y.unop.b=0;simp [hxb,hyb],
         by change x.unop.m+y.unop.m=_;rw [hxm,hym]⟩
       smul_mem':=fun r _ ⟨x,hx,hxb,hxm⟩ =>
        ⟨kc ⟨0,0,r.unop⟩*x,(L n).smul_mem _ hx,by change x.unop.b*r.unop=0;rw [hxb,zero_mul],
         by
          change x.unop.a • (0:JS)+r • x.unop.m=r • _
          rw [smul_zero,zero_add,hxm]⟩}
    monotone':=fun _ _ hmn _ ⟨x,hx,h1,h2⟩=>⟨x,L.monotone hmn hx,h1,h2⟩}
 let La:ℕ →o Ideal RRingᵐᵒᵖ :=
  { toFun:=fun n =>
     { carrier:={a | ∃ x ∈ L n,x.unop.b=0 ∧ x.unop.m=0 ∧ x.unop.a=a.unop}
       zero_mem':=⟨0,(L n).zero_mem,rfl,rfl,rfl⟩
       add_mem':=fun ⟨x,hx,hxb,hxm,hxa⟩ ⟨y,hy,hyb,hym,hya⟩ =>
        ⟨x+y,(L n).add_mem hx hy,by change x.unop.b+y.unop.b=0;simp [hxb,hyb],
         by change x.unop.m+y.unop.m=0;simp [hxm,hym],
         by change x.unop.a+y.unop.a=_;rw [hxa,hya];rfl⟩
       smul_mem':=fun r _ ⟨x,hx,hxb,hxm,hxa⟩ =>
        ⟨kc ⟨r.unop,0,0⟩*x,(L n).smul_mem _ hx,by change x.unop.b*0=0;simp,
         by
          change x.unop.a • (0:JS)+kc (0:RPrime) • x.unop.m=0
          exact z2 x.unop.a x.unop.m,
         by change x.unop.a*r.unop=_;rw [hxa];rfl⟩}
    monotone':=fun _ _ hmn _ ⟨x,hx,h1,h2,h3⟩=>⟨x,L.monotone hmn hx,h1,h2,h3⟩}
 obtain ⟨N₁,hN₁⟩:=j6 ((isNoetherian_iff (R:=RPrimeᵐᵒᵖ) (M:=RPrimeᵐᵒᵖ)).mp inferInstance) Lb
 obtain ⟨N₂,hN₂⟩:=j6 ((isNoetherian_iff (R:=RPrimeᵐᵒᵖ) (M:=JS)).mp inferInstance) Lm
 obtain ⟨N₃,hN₃⟩:=j6 ((isNoetherian_iff (R:=RRingᵐᵒᵖ) (M:=RRingᵐᵒᵖ)).mp inferInstance) La
 let N:=max N₁ (max N₂ N₃)
 refine ⟨N,fun n hn=>le_antisymm (L.monotone hn) fun x hx=>?_⟩
 have hb:kc x.unop.b ∈ Lb N:=by rw [← hN₁ N (by omega),hN₁ n (by omega)];exact ⟨x,hx,rfl⟩
 obtain ⟨y₁,hy₁,hy₁b⟩:=hb
 let x₁:=x - y₁
 have hx₁ : x₁ ∈ L n:=(L n).sub_mem hx (L.monotone hn hy₁)
 have hx₁b:x₁.unop.b=0:=by change x.unop.b - y₁.unop.b=0;rw [hy₁b,pM,sub_self]
 have hm:x₁.unop.m ∈ Lm N:=by rw [← hN₂ N (by omega),hN₂ n (by omega)];exact ⟨x₁,hx₁,hx₁b,rfl⟩
 obtain ⟨y₂,hy₂,hy₂b,hy₂m⟩:=hm
 let x₂:=x₁ - y₂
 have hx₂ : x₂ ∈ L n:=(L n).sub_mem hx₁ (L.monotone hn hy₂)
 have hx₂b:x₂.unop.b=0:=by change x₁.unop.b - y₂.unop.b=0;simp [hx₁b,hy₂b]
 have hx₂m:x₂.unop.m=0:=by change x₁.unop.m - y₂.unop.m=0;simp [hy₂m]
 have ha:kc x₂.unop.a ∈ La N:=by rw [← hN₃ N (by omega),hN₃ n (by omega)];exact ⟨x₂,hx₂,hx₂b,hx₂m,rfl⟩
 obtain ⟨y₃,hy₃,hy₃b,hy₃m,hy₃a⟩:=ha
 have hx₂_eq:x₂=y₃:=kG (TriRing.ext hy₃a.symm (by rw [hx₂m,hy₃m]) (by rw [hx₂b,hy₃b]))
 have:x=y₁+y₂+y₃:=by rw [← hx₂_eq];dsimp only [x₂,x₁];abel
 rw [this];exact (L N).add_mem ((L N).add_mem hy₁ hy₂) hy₃
def VW:Ideal TriRing where
 carrier:={x | x.a ∈ IR ∧ x.b ∈ KR}
 zero_mem':=⟨IR.zero_mem,KR.zero_mem⟩
 add_mem' ha hb:=⟨IR.add_mem ha.1 hb.1,KR.add_mem ha.2 hb.2⟩
 smul_mem' y _ hx:=⟨IR.smul_mem y.a hx.1,KR.smul_mem y.b hx.2⟩
private lemma Vu {A M B:Type} [Ring A] [Ring B] [AddCommGroup M]
 [Module A M] [Module Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]
 (ua:A) (qb vb:B) (qm:M) (hvb:vb*qb=1) :
 ua • qm+kc qb • (-(ua • (kc vb • qm)))=0:=by
 rw [smul_neg,(smul_comm ua (kc qb) (kc vb • qm)).symm,
  ← mul_smul,← pv,hvb,yf,one_smul];abel
set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1000000 in
lemma QG:VW ≤ Pc TriRing:=by
 have hunit:∀ z:TriRing,z ∈ VW → IsUnit (z+1):=fun z hz=>by
  have ha_unit:IsUnit (z.a+1):=by
   apply vz
   intro hm
   have h1:(1:RRing) ∈ IR:=by
    have:=IR.sub_mem hm hz.1;simpa using this
   change Wo 1=0 at h1;rw [map_one] at h1;exact one_ne_zero h1
  have hb_unit:IsUnit (z.b+1):=by
   have h1:(jp (z.b+1)).unop ∉ IR:=by
    intro hm
    have hkr:z.b+1 ∈ KR:=(vi _).mpr hm
    have h1K:(1:RPrime) ∈ KR:=by
     have:=KR.sub_mem hkr hz.2;simpa using this
    have h1I:=(vi 1).mp h1K
    rw [map_one] at h1I;change Wo 1=0 at h1I;rw [map_one] at h1I;exact one_ne_zero h1I
   obtain ⟨u,hu⟩:=vz h1
   refine ⟨⟨z.b+1,jp.symm (kc u.inv),?_,?_⟩,rfl⟩
   · apply jp.injective;apply kG
     rw [jp.map_mul,jp.apply_symm_apply,
      p0,pM,map_one,yg]
     rw [← hu];exact u.inv_val
   · apply jp.injective;apply kG
     rw [jp.map_mul,jp.apply_symm_apply,
      p0,pM,map_one,yg]
     rw [← hu];exact u.val_inv
  obtain ⟨u,hu⟩:=ha_unit
  obtain ⟨v,hv⟩:=hb_unit
  let q:TriRing:=z+1
  let w:TriRing:=⟨u.inv,-(u.inv • (kc v.inv • q.m)),v.inv⟩
  refine isUnit_iff_exists.mpr ⟨w,?_,?_⟩
  · refine TriRing.ext (by change q.a*u.inv=1;rw [show q.a=u.val from hu.symm];exact u.val_inv) ?_
     (by change q.b*v.inv=1;rw [show q.b=v.val from hv.symm];exact v.val_inv)
    change q.a • (-(u.inv • (kc v.inv • q.m)))+kc v.inv • q.m=0
    rw [smul_neg,← mul_smul,show q.a*u.inv=1 by rw [show q.a=u.val from hu.symm];exact u.val_inv,one_smul]
    abel
  · refine TriRing.ext (by change u.inv*q.a=1;rw [show q.a=u.val from hu.symm];exact u.inv_val) ?_
     (by change v.inv*q.b=1;rw [show q.b=v.val from hv.symm];exact v.inv_val)
    change u.inv • q.m+kc q.b • (-(u.inv • (kc v.inv • q.m)))=0
    exact Vu u.inv q.b v.inv q.m (by rw [show q.b=v.val from hv.symm];exact v.inv_val)
 rw [Ring.jacobson_eq_sInf_isMaximal]
 refine le_sInf fun J hJ x hx=>?_
 by_contra hxJ
 have hlt:J < J ⊔ kY {x} :=
  lt_of_le_of_ne le_sup_left fun h=>hxJ (h ▸ Ideal.mem_sup_right (k5 rfl))
 have htop:J ⊔ kY {x}=⊤:=hJ.1.2 _ hlt
 have h1:(1:TriRing) ∈ J ⊔ kY {x}:=by rw [htop];trivial
 obtain ⟨j,hj,s,hs,hjs⟩:=xw.mp h1
 have hs_mem:s ∈ VW:=by
  refine kP (p:=fun w _=>w ∈ VW) ?_ VW.zero_mem
   (fun _ _ _ _ h1 h2=>VW.add_mem h1 h2) (fun c _ _ h=>VW.smul_mem c h) hs
  rintro _ rfl;exact hx
 have hj_eq:j=(-s)+1:=by
  have:=eq_sub_of_add_eq hjs;rwa [sub_eq_add_neg,add_comm] at this
 have hju:IsUnit j:=hj_eq ▸ hunit (-s) (VW.neg_mem hs_mem)
 obtain ⟨u,hu⟩:=hju
 have h1J:(1:TriRing) ∈ J:=by rw [← u.inv_mul];exact J.smul_mem u.inv (hu ▸ hj)
 exact hJ.1.1 (eq_top_iff.mpr fun y _=>by simpa using J.smul_mem y h1J)
set_option synthInstance.maxHeartbeats 120000 in
lemma Vj (n:ℕ) (r:RRing) (hr:r ∈ wW n) :
 (⟨r,0,0⟩:TriRing) ∈ VW^n:=by
 letI:IsScalarTower RRing RRing RRing:=⟨mul_assoc⟩
 induction n generalizing r with
 | zero=>rw [Kf,Kj];trivial
 | succ n ih =>
  change r ∈ wW n*IR at hr
  rw [KZ]
  refine K0 hr ?_ ?_
  · intro a ha b hb
    have:(⟨a*b,0,0⟩:TriRing)=⟨a,0,0⟩*⟨b,0,0⟩ :=
     TriRing.ext rfl (z2 a 0).symm (zero_mul 0).symm
    rw [this];exact PW (ih a ha) ⟨hb,KR.zero_mem⟩
  · intro a b ha hb
    have:(⟨a+b,0,0⟩:TriRing)=⟨a,0,0⟩+⟨b,0,0⟩ :=
     TriRing.ext rfl (add_zero 0).symm (add_zero 0).symm
    rw [this];exact (VW^(n+1)).add_mem ha hb
set_option synthInstance.maxHeartbeats 120000 in
lemma Ju (n:ℕ) (r:RRing) (hr:r ∈ wW n) (m:JS) :
 (⟨0,r • m,0⟩:TriRing) ∈ VW^(n+1):=by
 rw [KZ]
 have:(⟨0,r • m,0⟩:TriRing)=⟨r,0,0⟩*⟨0,m,0⟩ :=
  TriRing.ext (by change (0:RRing)=r*0;rw [mul_zero])
   (by
    change r • m=r • m+kc (0:RPrime) • (0:JS)
    rw [ye,instModuleRPrimeOpMBim.zero_smul,add_zero])
   (by change (0:RPrime)=0*0;rw [zero_mul])
 rw [this];exact PW (Vj n r hr) ⟨IR.zero_mem,KR.zero_mem⟩
set_option synthInstance.maxHeartbeats 120000 in
lemma wJ :
 ⨅ n:ℕ,Pc TriRing^n ≠ 0:=by
 let ηG:JS:=eta jI jQ jV jD
 let x:TriRing:=⟨0,ηG,0⟩
 have hx_nz:x ≠ 0:=fun h=>JI (congr_arg TriRing.m h)
 have hpow_mono:∀ n:ℕ,VW^n ≤ Pc TriRing^n:=fun n=>by
  induction n with
  | zero=>rw [Kf,Kf]
  | succ k ih =>
   rw [KZ,KZ]
   exact p3.mpr fun a ha b hb=>KE (ih ha) (QG hb)
 have hx_mem:∀ n:ℕ,x ∈ Pc TriRing^n:=fun n=>by
  apply hpow_mono n
  cases n with
  | zero=>rw [Kf,Kj];trivial
  | succ m =>
   have hm1:1 ≤ max m 1:=le_max_right m 1
   obtain ⟨v,hv,hvmk⟩:=zU (max m 1) hm1
   have hdecomp:v=∑ k:Fin 3,(⟨fun j=>if j=k then v.1 k else 0,
    fun j=>by by_cases h:j=k <;> simp [h,v.2 k,j1]⟩:wU):=by
    apply kb;ext j
    have hs:∀ (S:Finset (Fin 3)) (F:Fin 3 → wU),(∑ k ∈ S,F k).1 j=∑ k ∈ S,(F k).1 j:=fun S F=>by
     classical induction S using kz with
     | empty=>simp
     | insert a s ha ih=>rw [km ha,km ha];change (F a).1 j+_ = _;rw [ih]
    rw [hs];simp
   have hmk_mem:(⟨0,vm v,0⟩:TriRing) ∈ VW^(max m 1+1):=by
    rw [hdecomp,map_sum]
    have hsum_tri:(⟨0,∑ k:Fin 3,vm (⟨fun j=>if j=k then v.1 k else 0,
     fun j=>by by_cases h:j=k <;> simp [h,v.2 k,j1]⟩:wU),0⟩:TriRing) =
     ∑ k:Fin 3,(⟨0,vm (⟨fun j=>if j=k then v.1 k else 0,
      fun j=>by by_cases h:j=k <;> simp [h,v.2 k,j1]⟩:wU),0⟩:TriRing):=by
     apply TriRing.ext
     · simp only [kZ];change (0:RRing)=0+0+0;simp
     · simp only [kZ];rfl
     · simp only [kZ];change (0:RPrime)=0+0+0;simp
    rw [hsum_tri]
    refine Ka _ fun k _=>?_
    obtain ⟨rk,hrkv,hrkIR⟩:=hv k
    rw [show wW (max m 1+1)=wW (max m 1)*IR from rfl] at hrkIR
    let mkE (r:RRing) (hrI:r ∈ IR):wU :=
     ⟨fun j=>if j=k then r.1 else 0,fun j=>by
      dsimp only
      by_cases h:j=k
      · rw [if_pos h];exact (vf r).mp hrI
      · rw [if_neg h];exact j1⟩
    have hadd_tri (m₁ m₂ : JS):(⟨0,m₁+m₂,0⟩:TriRing)=⟨0,m₁,0⟩+⟨0,m₂,0⟩ :=
     TriRing.ext (add_zero (0:RRing)).symm rfl (add_zero (0:RPrime)).symm
    letI:IsScalarTower RRing RRing RRing:=⟨mul_assoc⟩
    have hfact:∀ r ∈ wW (max m 1)*IR,
     ∃ hrI:r ∈ IR,
      (⟨0,vm (mkE r hrI),0⟩:TriRing) ∈ VW^(max m 1+1):=fun r hr=>by
     refine K0 hr ?_ ?_
     · intro a ha b hb
       refine ⟨IR.mul_mem_left a hb,?_⟩
       have heq:vm (mkE (a*b) (IR.mul_mem_left a hb))=a • vm (mkE b hb):=by
        rw [← vm.map_smul]
        congr 1;apply kb;ext j
        change (if j=k then a.1*b.1 else 0)=a.1*(if j=k then b.1 else 0)
        by_cases h:j=k <;> simp [h]
       rw [heq];exact Ju (max m 1) a ha _
     · rintro a b ⟨haI,ha⟩ ⟨hbI,hb⟩
       refine ⟨IR.add_mem haI hbI,?_⟩
       have heq:mkE (a+b) (IR.add_mem haI hbI)=mkE a haI+mkE b hbI:=by
        apply kb;ext j
        by_cases h:j=k
        · simp [mkE,h]
        · simp [mkE,h]
       rw [heq,vm.map_add,hadd_tri];exact (VW^(max m 1+1)).add_mem ha hb
    obtain ⟨hrkI,hval⟩:=hfact rk hrkIR
    have heq_k:(⟨fun j=>if j=k then v.1 k else 0,
     fun j=>by by_cases h:j=k <;> simp [h,v.2 k,j1]⟩:wU)=mkE rk hrkI:=by
     apply kb;ext j
     by_cases h:j=k
     · simp [mkE,h,hrkv]
     · simp [mkE,h]
    rw [heq_k];exact hval
   rw [show x=⟨0,vm v,0⟩ from TriRing.ext rfl hvmk.symm rfl]
   exact Pv (by omega:m+1 ≤ max m 1+1) hmk_mem
 intro hbot
 have hx0:x ∈ (0:Ideal TriRing):=by
  rw [← hbot,xH];exact hx_mem
 exact hx_nz hx0
theorem jacobson_counterexample :
 ∃ (R:Type) (_:Ring R),IsNoetherianRing R ∧ IsNoetherian Rᵐᵒᵖ R ∧
  ⨅ n:ℕ,Pc R^n ≠ 0:=by
 have hR:IsNoetherian TriRingᵐᵒᵖ TriRing:=by
  have:=w6
  let e:TriRingᵐᵒᵖ ≃ₗ[TriRingᵐᵒᵖ] TriRing :=
   { toFun:=Kq
     invFun:=kc
     left_inv:=fun _=>rfl
     right_inv:=fun _=>rfl
     map_add':=fun _ _=>rfl
     map_smul':=fun _ _=>rfl}
  exact isNoetherian_of_linearEquiv e
 exact ⟨TriRing,inferInstance,zq,hR,wJ⟩
end
end JacCE
theorem OMA.disproof : ¬ (type_of% @Jacobson.jacobson_conjecture) := by
 intro h
 obtain ⟨R,_,hL,hR,hne⟩ := JacCE.jacobson_counterexample
 exact hne (@h R _ hL hR)
