import OMAStatements.S_mo_432398
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Group.Integral
open Set Function Filter Topology MeasureTheory Matrix OMA.S_mo_432398
open scoped BigOperators Manifold ContDiff
namespace MO432398
universe u
noncomputable section
abbrev TopS:=TopologicalSpace
abbrev NACG:=NormedAddCommGroup
abbrev NSp:=@NormedSpace
abbrev CmpS:=CompactSpace
abbrev MulA:=MulAction
abbrev EucS:=EuclideanSpace
abbrev uIv:=unitInterval
abbrev cLI:=ContinuousLinearMap.id
abbrev cNG:=@ContinuousLinearMap.toNormedAddCommGroup
abbrev cNS:=@ContinuousLinearMap.toNormedSpace
abbrev cBl:=@Metric.closedBall
abbrev oBl:=@Metric.ball
abbrev rPi:=Real.pi
alias cEx:=ContinuousLinearMap.ext
alias cCA:=ContinuousLinearMap.comp_apply
alias cSR:=ContinuousLinearMap.smulRight_apply
alias cLO:=ContinuousLinearMap.le_opNorm
alias fSu:=Filter.mem_of_superset
alias fMu:=Finset.mem_univ
alias fSc:=Finset.sum_congr
alias fSs:=Finset.sum_eq_single
alias fSz:=Finset.sum_eq_zero
alias fSA:=Finset.sum_apply
alias fAE:=Finset.add_sum_erase
alias sSb:=Submodule.subset_span
alias sSM:=Submodule.smul_mem
alias lCF:=LinearMap.congr_fun
alias lRK:=LinearMap.finrank_range_add_finrank_ker
alias fLI:=Fintype.linearIndependent_iff
alias dCF:=DFunLike.congr_fun
alias sEx:=Subtype.ext
alias fEx:=Fin.ext
alias pSA:=Pi.smul_apply
alias pGA:=Pi.single_apply
alias pAA:=Pi.add_apply
alias mMA:=Matrix.mul_apply
alias mAs:=Matrix.mul_assoc
alias mOM:=Matrix.one_mul
alias mMO:=Matrix.mul_one
alias fCp:=Function.comp_apply
alias rDE:=Real.dist_eq
alias rNA:=Real.norm_eq_abs
alias rCS:=Real.cos_sq_add_sin_sq
alias rSC:=Real.sin_sq_add_cos_sq
alias rTP:=Real.two_pi_pos
alias rPP:=Real.pi_pos
alias rPN:=Real.pi_ne_zero
alias mCB:=Metric.mem_closedBall
alias mCS:=Metric.mem_closedBall_self
alias bSC:=Metric.ball_subset_closedBall
alias cSC:=Metric.closedBall_subset_closedBall
alias cSB:=Metric.closedBall_subset_ball
alias bMN:=Metric.ball_mem_nhds
alias cMN:=Metric.closedBall_mem_nhds
alias mBl:=Metric.mem_ball
alias mBS:=Metric.mem_ball_self
alias bSB:=Metric.ball_subset_ball
alias oOB:=Metric.isOpen_ball
alias cCD:=Metric.isClosed_closedBall
alias mOI:=Metric.isOpen_iff
alias kCB:=isCompact_closedBall
alias kIc:=isCompact_Icc
alias cCt:=continuous_const
alias cOC:=continuousOn_const
alias cId:=continuous_id
alias cOI:=continuousOn_id
alias cFs:=continuous_fst
alias cSd:=continuous_snd
alias cSV:=continuous_subtype_val
alias cAp:=continuous_apply
alias cPi:=continuous_pi
alias nNn:=norm_nonneg
alias mLL:=min_le_left
alias mLR:=min_le_right
alias lLL:=lt_of_le_of_lt
alias lTL:=lt_of_lt_of_le
alias lTr:=lt_trans
alias lMt:=le_trans
alias hPs:=half_pos
alias hLS:=half_lt_self
alias mLN:=mul_le_mul_of_nonneg_left
alias mRN:=mul_le_mul_of_nonneg_right
alias dPs:=div_pos
alias mPs:=mul_pos
alias aPs:=add_pos
alias sPs:=sub_pos
alias sEM:=smul_eq_mul
alias oSm:=one_smul
alias zSm:=zero_smul
alias aSm:=add_smul
alias mSm:=map_smul
alias mAd:=map_add
alias mZr:=map_zero
alias mNg:=map_neg
alias mSb:=map_sub
alias mOn:=mul_one
alias oMl:=one_mul
alias mZe:=mul_zero
alias zMl:=zero_mul
alias aZe:=add_zero
alias zAd:=zero_add
alias sZe:=sub_zero
alias sSf:=sub_self
alias iMC:=inv_mul_cancel₀
alias mIC:=mul_inv_cancel₀
alias cAg:=congr_arg
alias cFn:=congr_fun
alias nSL:=norm_sub_le
alias nAL:=norm_add_le
alias nSM:=norm_smul
alias nZr:=norm_zero
alias nNg:=norm_neg
alias nNR:=norm_sub_rev
alias dNN:=dist_nonneg
alias dCM:=dist_comm
alias dTR:=dist_triangle
alias dED:=dist_eq_norm
alias nhL:=nhdsWithin_le_nhds
alias sMN:=self_mem_nhdsWithin
alias iMN:=inter_mem_nhdsWithin
alias cWA:=continuousWithinAt_iff_continuousAt
alias mCl:=mem_closure_iff_nhdsWithin_neBot
alias fEF:=finrank_euclideanSpace_fin
alias iSL:=real_inner_smul_left
alias iSR:=real_inner_smul_right
alias iSN:=real_inner_self_eq_norm_sq
alias tNW:=tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
alias iSR2:=Icc_subset_Icc_right
alias iSL2:=Icc_subset_Icc_left
alias sNN:=sq_nonneg
alias sPP:=sq_pos_of_pos
alias aON:=abs_of_nonneg
alias aOP:=abs_of_pos
alias aMl:=abs_mul
alias dNg:=dif_neg
alias dPo:=dif_pos
alias nOG:=ne_of_gt
alias nOL:=ne_of_lt
def q00 (m:ℕ) (a:ℝ):Matrix (Fin m) (Fin m) ℝ:=fun i j =>
 if i.1=0∧j.1=0 then Real.cos a
 else if i.1=0∧j.1=1 then -Real.sin a
 else if i.1=1∧j.1=0 then Real.sin a
 else if i.1=1∧j.1=1 then Real.cos a
 else if i=j then 1 else 0
lemma q01 (m:ℕ):q00 m 0=1:=by
 ext i j;dsimp [q00,Matrix.one_apply];by_cases a:i.1=0 <;> by_cases c:i.1=1 <;> by_cases b:j.1=0 <;> by_cases d:j.1=1 <;> simp_all [Fin.ext_iff]
lemma q02 (m:ℕ):Continuous (q00 m):=by
 refine cPi fun i=>cPi fun j => ?_;dsimp only [q00]
 split_ifs
 · exact Real.continuous_cos
 · exact Real.continuous_sin.neg
 · exact Real.continuous_sin
 · exact Real.continuous_cos
 · exact cCt
 · exact cCt
lemma q03 (m:ℕ) (t:2≤m) (α s:ℝ) : q00 m α*q00 m s=q00 m (α+s):=by
 let b:Fin m:=⟨0,by omega⟩
 let a:Fin m:=⟨1,by omega⟩
 have n:b≠a:=fun h=>absurd (cAg Fin.val h) (by norm_num)
 ext i j;rw [mMA];by_cases g:i=b
 · subst g;rw [Fintype.sum_eq_add b a n (fun l ⟨hl0,hl1⟩=>by
     have:l.1≠0∧l.1≠1:=⟨fun h=>hl0 (fEx h),fun h=>hl1 (fEx h)⟩;simp [q00,b,this.1,this.2,show b≠l from fun h=>this.1 (by simp [← h,b])])]
   by_cases c:j=b
   · subst c;simp [q00,b,a,Real.cos_add];ring
   · by_cases d:j=a
     · subst d;simp [q00,b,a,Real.sin_add]
     · have p:j.1≠0∧j.1≠1:=⟨fun h=>c (fEx h),fun h=>d (fEx h)⟩;have f:b≠j:=Ne.symm c;have e:a≠j:=Ne.symm d;simp [q00,b,a,p.1,p.2,f,e]
 · by_cases k:i=a
   · subst k;rw [Fintype.sum_eq_add b a n (fun l ⟨hl0,hl1⟩=>by
       have:l.1≠0∧l.1≠1:=⟨fun h=>hl0 (fEx h),fun h=>hl1 (fEx h)⟩;simp [q00,a,this.1,this.2,show a≠l from fun h=>this.2 (by simp [← h,a])])]
     by_cases c:j=b
     · subst c;simp [q00,b,a,Real.sin_add]
     · by_cases d:j=a
       · subst d;simp [q00,b,a,Real.cos_add];ring
       · have p:j.1≠0∧j.1≠1:=⟨fun h=>c (fEx h),fun h=>d (fEx h)⟩;have f:b≠j:=Ne.symm c;have e:a≠j:=Ne.symm d;simp [q00,b,a,p.1,p.2,f,e]
   · have q:i.1≠0∧i.1≠1:=⟨fun h=>g (fEx h),fun h=>k (fEx h)⟩
     rw [fSs i (fun l _ r=>by simp [q00,q.1,q.2,Ne.symm r])
       (fun h=>(h (fMu i)).elim)]
     simp [q00,q.1,q.2]
lemma q04 (m:ℕ) (a:ℝ):(q00 m a)ᵀ = q00 m (-a):=by
 ext i j;dsimp [Matrix.transpose_apply,q00]
 by_cases b:i.1=0 <;> by_cases c:i.1=1 <;> by_cases d:j.1=0 <;> by_cases e:j.1=1 <;> simp_all [Real.cos_neg,Real.sin_neg,eq_comm]
lemma q05 (m:ℕ) (b:2≤m) (a:ℝ):(q00 m a)ᵀ * q00 m a=1:=by
 rw [q04,q03 m b,neg_add_cancel,q01]
def q06 {m:ℕ} (u v:Fin m→ℝ):ℝ := ∑ i,u i*v i
lemma q07 {m:ℕ} (u v:Fin m→ℝ):q06 u v=q06 v u :=fSc rfl fun _ _=>mul_comm _ _
lemma q08 {m:ℕ} (u:Fin m→ℝ):0≤q06 u u :=Finset.sum_nonneg fun i _=>mul_self_nonneg (u i)
lemma q09 {m:ℕ} {u:Fin m→ℝ} : q06 u u=0↔u=0:=by
 refine ⟨fun h=>funext fun i => ?_,fun h=>by subst h;simp [q06]⟩
 exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun j _=>mul_self_nonneg (u j)).1 h i (fMu i))
lemma q0a {m:ℕ} (u v w:Fin m→ℝ):q06 (u+v) w=q06 u w+q06 v w:=by
 simp only [q06,pAA,add_mul,Finset.sum_add_distrib]
lemma q0b {m:ℕ} (u v w:Fin m→ℝ):q06 (u - v) w=q06 u w - q06 v w:=by
 simp only [q06,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
lemma q0c {m:ℕ} (c:ℝ) (u v:Fin m→ℝ):q06 (c•u) v=c*q06 u v:=by
 simp only [q06,pSA,sEM,mul_assoc,← Finset.mul_sum]
lemma q0d {m:ℕ} (c:ℝ) (u v:Fin m→ℝ):q06 u (c•v)=c*q06 u v:=by
 rw [q07,q0c,q07]
lemma q0e {m:ℕ} (u v:Fin m→ℝ):q06 (-u) v = -q06 u v:=by
 simpa using q0c (-1) u v
def q0f {m:ℕ} (A:Matrix (Fin m) (Fin m) ℝ):(j:ℕ)→(hj:j<m)→Fin m→ℝ
 | j,hj =>
   let a:Fin m→ℝ:=fun i=>A i ⟨j,hj⟩
   let proj:Fin m→ℝ :=
    (Finset.univ:Finset (Fin j)).sum fun k:Fin j =>
     let b:=q0f A k.1 (lTr k.2 hj)
     q06 a b•b
   let w:=a - proj;(Real.sqrt (q06 w w))⁻¹ • w
termination_by j=>j
def q0g {m:ℕ} (A:Matrix (Fin m) (Fin m) ℝ):Matrix (Fin m) (Fin m) ℝ :=fun i j=>q0f A j.1 j.2 i
lemma q0h {m:ℕ} {A:Matrix (Fin m) (Fin m) ℝ} (z:A.det≠0) : ∀ (j:ℕ) (b:j<m),q06 (q0f A j b) (q0f A j b)=1 ∧
     (∀ (k:ℕ) (n:k<j),q06 (q0f A j b) (q0f A k (lTr n b))=0) ∧
     Submodule.span ℝ (range fun k:Fin (j+1) =>q0f A k.1 (Nat.lt_of_lt_of_le k.2 b)) =Submodule.span ℝ (range fun k:Fin (j+1) =>
         fun i:Fin m=>A i ⟨k.1,Nat.lt_of_lt_of_le k.2 b⟩):=by
 have p:LinearIndependent ℝ (fun j:Fin m=>fun i:Fin m=>A i j):=by
   rw [← Matrix.det_transpose] at z;exact Matrix.linearIndependent_rows_of_det_ne_zero (A:=Aᵀ) z
 intro j
 induction j using Nat.strong_induction_on with
 | h j ih =>
   intro b;let g:Fin m→ℝ:=fun i=>A i ⟨j,b⟩
   let proj:Fin m→ℝ := ∑ k:Fin j,
     q06 g (q0f A k.1 (lTr k.2 b))•q0f A k.1 (lTr k.2 b)
   let w:Fin m→ℝ:=g - proj;have x:q0f A j b=(Real.sqrt (q06 w w))⁻¹ • w:=by rw [q0f]
   have d:proj∈Submodule.span ℝ (range fun k:Fin j=>fun i:Fin m=>A i ⟨k.1,lTr k.2 b⟩):=by
     refine Submodule.sum_mem _ fun k _=>sSM _ _ ?_;have a1:=(ih k.1 k.2 (lTr k.2 b)).2.2
     have c:q0f A k.1 (lTr k.2 b)∈Submodule.span ℝ (range fun l:Fin (k.1+1) =>q0f A l.1 (Nat.lt_of_lt_of_le l.2 (lTr k.2 b))) :=sSb ⟨Fin.last k.1,rfl⟩
     rw [a1] at c;refine Submodule.span_mono ?_ c;rintro _ ⟨l,rfl⟩;exact ⟨⟨l.1,by omega⟩,rfl⟩
   have a0:w≠0:=by
     intro a5;have a2:g∈Submodule.span ℝ (range fun k:Fin j=>fun i:Fin m=>A i ⟨k.1,lTr k.2 b⟩):=by
       simpa [sub_eq_zero.1 a5] using d
     have a4:=linearIndependent_iff_notMem_span.1 p ⟨j,b⟩;apply a4;refine Submodule.span_mono ?_ a2;rintro _ ⟨k,rfl⟩
     exact ⟨⟨k.1,lTr k.2 b⟩,⟨mem_univ _,fun h=>(nOL k.2) (cAg Fin.val h)⟩,rfl⟩
   have f:0<q06 w w :=lt_of_le_of_ne (q08 w) (fun h=>a0 (q09.1 h.symm));have y:0<Real.sqrt (q06 w w):=Real.sqrt_pos.2 f;refine ⟨?_, ?_, ?_⟩
   · rw [x,q0c,q0d,← mul_assoc,
       ← mul_inv,Real.mul_self_sqrt f.le,inv_mul_cancel₀ f.ne']
   · intro k n;have a6:q06 w (q0f A k (lTr n b))=0:=by
       dsimp only [w,proj];rw [q0b]
       have a3:q06 (∑ l:Fin j,q06 g (q0f A l.1 (lTr l.2 b)) •q0f A l.1 (lTr l.2 b)) (q0f A k (lTr n b)) =q06 g (q0f A k (lTr n b)):=by
         have:∀ s:Finset (Fin j),q06 (∑ l∈s,q06 g (q0f A l.1 (lTr l.2 b)) •q0f A l.1 (lTr l.2 b)) (q0f A k (lTr n b)) =
             ∑ l∈s,q06 g (q0f A l.1 (lTr l.2 b)) *q06 (q0f A l.1 (lTr l.2 b)) (q0f A k (lTr n b)):=by
           intro s;induction s using Finset.cons_induction with
           | empty=>simp [q06]
           | cons a s ha ihs =>
             rw [Finset.sum_cons,Finset.sum_cons,q0a,q0c,ihs]
         rw [this,fSs ⟨k,n⟩]
         · rw [(ih k n (lTr n b)).1,mOn]
         · intro l _ a8;rcases lt_or_gt_of_ne (fun h=>a8 (fEx h):l.1≠k) with e | a7
           · rw [q07 (q0f A l.1 _),(ih k n (lTr n b)).2.1 l.1 e,mZe]
           · rw [(ih l.1 l.2 (lTr l.2 b)).2.1 k a7,mZe]
         · intro h;exact (h (fMu _)).elim
       rw [a3,sSf]
     rw [x,q0c,a6,mZe]
   · apply le_antisymm
     · rw [Submodule.span_le];rintro _ ⟨l,rfl⟩;rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 l.2) with e | t
       · have c:q0f A l.1 (lTr e b)∈Submodule.span ℝ
             (range fun r:Fin (l.1+1) =>q0f A r.1 (Nat.lt_of_lt_of_le r.2 (lTr e b))) :=
           sSb ⟨Fin.last l.1,rfl⟩
         rw [(ih l.1 e (lTr e b)).2.2] at c;exact Submodule.span_mono (by rintro _ ⟨r,rfl⟩;exact ⟨⟨r.1,by omega⟩,rfl⟩) c
       · rcases l with ⟨lv,a9⟩;dsimp only at t ⊢;subst t
         rw [x];refine sSM _ _ (Submodule.sub_mem _ (sSb ⟨Fin.last lv,rfl⟩) ?_)
         exact Submodule.span_mono (by rintro _ ⟨r,rfl⟩;exact ⟨⟨r.1,by omega⟩,rfl⟩) d
     · rw [Submodule.span_le];rintro _ ⟨l,rfl⟩;rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 l.2) with e | t
       · have c:(fun i:Fin m=>A i ⟨l.1,lTr e b⟩)∈Submodule.span ℝ
             (range fun r:Fin (l.1+1) =>fun i:Fin m=>A i ⟨r.1,Nat.lt_of_lt_of_le r.2 (lTr e b)⟩) :=
           sSb ⟨Fin.last l.1,rfl⟩
         rw [← (ih l.1 e (lTr e b)).2.2] at c;exact Submodule.span_mono (by rintro _ ⟨r,rfl⟩;exact ⟨⟨r.1,by omega⟩,rfl⟩) c
       · rcases l with ⟨lv,a9⟩;dsimp only at t ⊢;subst t
         have q:g=Real.sqrt (q06 w w)•q0f A lv b+proj:=by
           rw [x,smul_smul,mul_inv_cancel₀ y.ne',oSm];dsimp [w];abel
         change g∈_;rw [q]
         exact Submodule.add_mem _ (sSM _ _ (sSb ⟨Fin.last lv,rfl⟩)) (Submodule.sum_mem _ fun r _ =>
             sSM _ _ (sSb ⟨⟨r.1,by omega⟩,rfl⟩))
lemma q0i {m:ℕ} {A:Matrix (Fin m) (Fin m) ℝ} (a:A.det≠0) : (q0g A)ᵀ * q0g A=1:=by
 ext i j;rw [mMA,Matrix.one_apply];change q06 (q0f A i.1 i.2) (q0f A j.1 j.2)=if i=j then 1 else 0
 rcases lt_trichotomy i.1 j.1 with b | e | c
 · rw [if_neg (fun h=>b.ne (cAg Fin.val h)),q07,
    (q0h a j.1 j.2).2.1 i.1 b]
 · have d:i=j:=fEx e;subst d;rw [if_pos rfl,(q0h a i.1 i.2).1]
 · rw [if_neg (fun h=>c.ne' (cAg Fin.val h)),
    (q0h a i.1 i.2).2.1 j.1 c]
lemma q0j {m:ℕ} {A:Matrix (Fin m) (Fin m) ℝ} (f:Aᵀ * A=1) : q0g A=A:=by
 have e:∀ (j:ℕ) (a:j<m),q0f A j a=fun i=>A i ⟨j,a⟩:=by
  intro j;induction j using Nat.strong_induction_on with
  | h j ih =>
    intro a
    have d:∀ k:Fin j,
      q06 (fun i=>A i ⟨j,a⟩) (fun i=>A i ⟨k.1,lTr k.2 a⟩)=0:=fun k=>by
     have h:=cFn (cFn f ⟨j,a⟩) ⟨k.1,lTr k.2 a⟩;simpa [Matrix.mul_apply,Matrix.one_apply,q06,Fin.ext_iff,(ne_of_lt k.2).symm] using h
    have b:q06 (fun i=>A i ⟨j,a⟩) (fun i=>A i ⟨j,a⟩)=1:=by
     have h:=cFn (cFn f ⟨j,a⟩) ⟨j,a⟩;simpa [Matrix.mul_apply,Matrix.one_apply,q06] using h
    rw [q0f]
    have c:(∑ k:Fin j,q06 (fun i=>A i ⟨j,a⟩) (q0f A k.1 (lTr k.2 a)) •q0f A k.1 (lTr k.2 a))=0 :=
     fSz fun k _=>by rw [ih k.1 k.2 (lTr k.2 a),d k,zSm]
    simp [c,b]
 ext i j;exact cFn (e j.1 j.2) i
lemma q0k (m:ℕ) : ContinuousOn (q0g:Matrix (Fin m) (Fin m) ℝ→Matrix (Fin m) (Fin m) ℝ)
    {A | A.det≠0}:=by
 have n:∀ (j:ℕ) (d:j<m),ContinuousOn (fun A:Matrix (Fin m) (Fin m) ℝ=>q0f A j d) {A | A.det≠0}:=by
  intro j;induction j using Nat.strong_induction_on with
  | h j ih =>
    intro d;let S:Set (Matrix (Fin m) (Fin m) ℝ):={A | A.det≠0};let a:Matrix (Fin m) (Fin m) ℝ→Fin m→ℝ:=fun A i=>A i ⟨j,d⟩
    let b:Matrix (Fin m) (Fin m) ℝ→Fin m→ℝ:=fun A =>
     ∑ k:Fin j,q06 (a A) (q0f A k.1 (lTr k.2 d)) •q0f A k.1 (lTr k.2 d)
    let c:Matrix (Fin m) (Fin m) ℝ→Fin m→ℝ:=fun A=>a A - b A;have e:ContinuousOn a S :=(cPi fun i =>(cAp (⟨j,d⟩:Fin m)).comp (cAp i)).continuousOn
    have f:ContinuousOn b S :=
     continuousOn_finsetSum _ fun k _=>by
      have t:=ih k.1 k.2 (lTr k.2 d)
      have r:ContinuousOn (fun A=>q06 (a A) (q0f A k.1 (lTr k.2 d))) S :=continuousOn_finsetSum _ fun i _ =>((cAp i).comp_continuousOn e).mul
         ((cAp i).comp_continuousOn t)
      exact r.smul t
    have s:ContinuousOn c S:=e.sub f
    have q:ContinuousOn (fun A=>q06 (c A) (c A)) S :=continuousOn_finsetSum _ fun i _ =>((cAp i).comp_continuousOn s).mul
       ((cAp i).comp_continuousOn s)
    have l:ContinuousOn (fun A=>(Real.sqrt (q06 (c A) (c A)))⁻¹) S :=
     (Real.continuous_sqrt.comp_continuousOn q).inv₀ fun A (hA:A.det≠0) h0=>by
      dsimp only [Function.comp_apply] at h0;have g:=(q0h hA j d).1;have p:q0f A j d=(Real.sqrt (q06 (c A) (c A)))⁻¹ • c A:=by
       rw [q0f]
      rw [p,h0,_root_.inv_zero,zSm] at g;simp [q06] at g
    exact (l.smul s).congr fun A _=>by
     change q0f A j d=(Real.sqrt (q06 (c A) (c A)))⁻¹ • c A;rw [q0f]
 exact continuousOn_pi.2 fun i=>continuousOn_pi.2 fun j =>(cAp i).comp_continuousOn (n j.1 j.2)
abbrev Cl (m:ℕ):Type:=Finset (Fin m)→ℝ
def q0l {m:ℕ} (I J:Finset (Fin m)):ℕ :=((I×ˢJ).filter fun p=>p.2≤p.1).card
def q0m {m:ℕ} (I J:Finset (Fin m)):ℝ:=(-1:ℝ)^q0l I J
lemma q0n {m:ℕ} (I J K:Finset (Fin m)) : q0m I J*q0m (symmDiff I J) K=q0m I (symmDiff J K)*q0m J K:=by
 have e:∀ A B C:Finset (Fin m),(-1:ℝ)^q0l (symmDiff A B) C=(-1:ℝ)^q0l A C*(-1:ℝ)^q0l B C:=by
  intro A B C;have c:Disjoint (symmDiff A B) (A∩B):=by rw [Finset.disjoint_left];intro a j k;simp [Finset.mem_symmDiff] at j k;tauto
  have b:A∪B=symmDiff A B∪(A∩B):=by
   ext x;simp [Finset.mem_symmDiff];tauto
  have f:∀ X Y:Finset (Fin m),Disjoint X Y →
    q0l (X∪Y) C=q0l X C+q0l Y C:=fun X Y h=>by
   dsimp only [q0l];rw [Finset.union_product,Finset.filter_union,Finset.card_union_of_disjoint]
   exact Finset.disjoint_filter_filter (Finset.disjoint_product.2 (Or.inl h))
  have l:q0l A C+q0l B C=q0l (A∪B) C+q0l (A∩B) C:=by
   dsimp only [q0l]
   rw [← Finset.card_union_add_card_inter,show ((A×ˢC).filter fun p=>p.2≤p.1)∪((B×ˢC).filter fun p=>p.2≤p.1) =
     ((A∪B)×ˢC).filter fun p=>p.2≤p.1 by ext x;simp;tauto,
    show ((A×ˢC).filter fun p=>p.2≤p.1)∩((B×ˢC).filter fun p=>p.2≤p.1) =
     ((A∩B)×ˢC).filter fun p=>p.2≤p.1 by ext x;simp;tauto]
  have g:q0l A C+q0l B C=q0l (symmDiff A B) C+2*q0l (A∩B) C:=by
   rw [l,b,f _ _ c];ring
  rw [← pow_add,g,pow_add,pow_mul];norm_num
 have d:∀ A B C:Finset (Fin m),(-1:ℝ)^q0l A (symmDiff B C)=(-1:ℝ)^q0l A B*(-1:ℝ)^q0l A C:=by
  intro A B C;have c:Disjoint (symmDiff B C) (B∩C):=by rw [Finset.disjoint_left];intro a j k;simp [Finset.mem_symmDiff] at j k;tauto
  have b:B∪C=symmDiff B C∪(B∩C):=by
   ext x;simp [Finset.mem_symmDiff];tauto
  have f:∀ X Y:Finset (Fin m),Disjoint X Y →
    q0l A (X∪Y)=q0l A X+q0l A Y:=fun X Y h=>by
   dsimp only [q0l];rw [Finset.product_union,Finset.filter_union,Finset.card_union_of_disjoint]
   exact Finset.disjoint_filter_filter (Finset.disjoint_product.2 (Or.inr h))
  have l:q0l A B+q0l A C=q0l A (B∪C)+q0l A (B∩C):=by
   dsimp only [q0l]
   rw [← Finset.card_union_add_card_inter,show ((A×ˢB).filter fun p=>p.2≤p.1)∪((A×ˢC).filter fun p=>p.2≤p.1) =
     (A×ˢ(B∪C)).filter fun p=>p.2≤p.1 by ext x;simp;tauto,
    show ((A×ˢB).filter fun p=>p.2≤p.1)∩((A×ˢC).filter fun p=>p.2≤p.1) =
     (A×ˢ(B∩C)).filter fun p=>p.2≤p.1 by ext x;simp;tauto]
  have g:q0l A B+q0l A C=q0l A (symmDiff B C)+2*q0l A (B∩C):=by
   rw [l,b,f _ _ c];ring
  rw [← pow_add,g,pow_add,pow_mul];norm_num
 dsimp only [q0m];rw [e,d];ring
lemma q0o {m:ℕ} (A B:Finset (Fin m)):q0m A B*q0m A B=1:=by
 dsimp [q0m];rw [← pow_add,← two_mul,pow_mul];norm_num
def q0p {m:ℕ} (x y:Cl m):Cl m:=fun S => ∑ I:Finset (Fin m),q0m I (symmDiff I S)*x I*y (symmDiff I S)
def q0q (m:ℕ):Cl m:=fun S=>if S = ∅ then 1 else 0
def q0r {m:ℕ} (A:Finset (Fin m)):Cl m:=fun S=>if S=A then 1 else 0
def q0s {m:ℕ} (i:Fin m):Cl m:=q0r {i}
def q0t {m:ℕ} (v:Fin m→ℝ):Cl m := ∑ i,v i•q0s i
def q0u {m:ℕ} (x:Cl m):Cl m:=fun S=>q0m S S*x S
lemma q0v (m:ℕ):Continuous (fun p:Cl m×Cl m=>q0p p.1 p.2) :=cPi fun S=>continuous_finsetSum _ fun I _ =>((continuous_const.mul ((cAp I).comp cFs)).mul
   ((cAp (symmDiff I S)).comp cSd))
lemma q0w (m:ℕ):Continuous (q0t:(Fin m→ℝ)→Cl m) :=continuous_finsetSum _ fun i _=>(cAp i).smul cCt
lemma q0x {m:ℕ} (x y z:Cl m):q0p (x+y) z=q0p x z+q0p y z:=by
 ext S;simp only [q0p,pAA,← Finset.sum_add_distrib];congr 1;ext I;ring
lemma q0y {m:ℕ} (x y z:Cl m):q0p x (y+z)=q0p x y+q0p x z:=by
 ext S;simp only [q0p,pAA,← Finset.sum_add_distrib];congr 1;ext I;ring
lemma q0z {m:ℕ} (c:ℝ) (x y:Cl m):q0p (c•x) y=c•q0p x y:=by
 ext S;simp only [q0p,pSA,sEM,Finset.mul_sum];congr 1;ext I;ring
lemma q10 {m:ℕ} (c:ℝ) (x y:Cl m):q0p x (c•y)=c•q0p x y:=by
 ext S;simp only [q0p,pSA,sEM,Finset.mul_sum];congr 1;ext I;ring
lemma q11 {m:ℕ} (x y:Cl m):q0p (-x) y = -q0p x y:=by
 simpa using q0z (-1) x y
lemma q12 {m:ℕ} (x y:Cl m):q0p x (-y) = -q0p x y:=by
 simpa using q10 (-1) x y
lemma q13 {m:ℕ} (A B:Finset (Fin m)) : q0p (q0r A) (q0r B)=q0m A B•q0r (symmDiff A B):=by
 ext S;dsimp only [q0p,q0r,Pi.smul_apply,smul_eq_mul];rw [fSs A (fun I _ b=>by simp [b]) (fun h=>(h (fMu A)).elim)]
 have a:symmDiff A S=B↔S=symmDiff A B :=
   ⟨fun h=>by rw [← h,symmDiff_symmDiff_cancel_left],
    fun h=>by rw [h,symmDiff_symmDiff_cancel_left]⟩
 by_cases h:S=symmDiff A B
 · simp [h]
 · simp [mt a.1 h,h]
lemma q14 {m:ℕ} (x:Cl m):q0p (q0q m) x=x:=by
 ext S;dsimp only [q0p,q0q];rw [fSs ∅ (fun I _ a=>by simp [a]) (fun h=>(h (fMu _)).elim)]
 have b:symmDiff (∅ : Finset (Fin m)) S=S:=bot_symmDiff S;simp [q0m,q0l,b]
lemma q15 {m:ℕ} (x:Cl m):q0p x (q0q m)=x:=by
 ext S;dsimp only [q0p,q0q];rw [fSs S (fun I _ a=>by
   have:symmDiff I S ≠ ∅ := mt symmDiff_eq_bot.1 a;simp [this])
  (fun h=>(h (fMu _)).elim)]
 simp [q0m,q0l]
lemma q16 {m:ℕ} (x y z:Cl m):q0p (q0p x y) z=q0p x (q0p y z):=by
 have d:∀ u:Cl m,u = ∑ A,u A•q0r A:=fun u=>by ext S;simp [q0r]
 have b:∀ (f:Finset (Fin m)→Cl m) (v:Cl m),
    q0p (∑ A,f A) v = ∑ A,q0p (f A) v:=fun f v=>by
  induction (Finset.univ:Finset (Finset (Fin m))) using Finset.cons_induction with
  | empty=>ext S;simp [q0p]
  | cons a s _ ih=>rw [Finset.sum_cons,Finset.sum_cons,q0x,ih]
 have c:∀ (v:Cl m) (f:Finset (Fin m)→Cl m),
    q0p v (∑ A,f A) = ∑ A,q0p v (f A):=fun v f=>by
  induction (Finset.univ:Finset (Finset (Fin m))) using Finset.cons_induction with
  | empty=>ext S;simp [q0p]
  | cons a s _ ih=>rw [Finset.sum_cons,Finset.sum_cons,q0y,ih]
 conv_lhs=>rw [d x,d y,d z]
 conv_rhs=>rw [d x,d y,d z]
 simp only [b,c,q0z,q10,q13,symmDiff_assoc];refine fSc rfl fun I _=>fSc rfl fun J _ =>fSc rfl fun K _ => ?_;simp only [smul_smul];congr 1
 linear_combination x I*y J*z K*q0n I J K
lemma q17 {m:ℕ} (i:Fin m):q0p (q0s i) (q0s i) = -q0q m:=by
 dsimp only [q0s];have d:symmDiff ({i} : Finset (Fin m)) {i} = ∅ := symmDiff_self _;rw [q13,d];have c:q0l ({i} : Finset (Fin m)) {i}=1:=by
  dsimp [q0l];have:(({i} : Finset (Fin m))×ˢ{i}).filter (fun p=>p.2≤p.1)={(i,i)}:=by
   ext ⟨a,b⟩;simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_singleton,Prod.mk.injEq,and_iff_left_iff_imp];rintro ⟨rfl,rfl⟩;exact le_rfl
  rw [this,Finset.card_singleton]
 ext S;by_cases h:S = ∅ <;> simp [q0m,c,q0r,q0q,h]
lemma q18 {m:ℕ} {i j:Fin m} (f:i≠j) : q0p (q0s i) (q0s j) = -q0p (q0s j) (q0s i):=by
 dsimp only [q0s];rw [q13,q13,symmDiff_comm];rcases lt_or_gt_of_ne f with d | e
 · have h:q0l ({i} : Finset (Fin m)) {j}=0:=by
    rw [q0l,Finset.card_eq_zero,Finset.filter_eq_empty_iff];intro p c;simp at c;rcases c with ⟨rfl,rfl⟩;exact not_le.2 d
   have g:q0l ({j} : Finset (Fin m)) {i}=1:=by
    dsimp [q0l];have:(({j} : Finset (Fin m))×ˢ{i}).filter (fun p=>p.2≤p.1)={(j,i)}:=by
     ext ⟨a,b⟩;simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_singleton,Prod.mk.injEq,and_iff_left_iff_imp];rintro ⟨rfl,rfl⟩;exact d.le
    rw [this,Finset.card_singleton]
   ext S;simp [q0m,h,g]
 · have h:q0l ({i} : Finset (Fin m)) {j}=1:=by
    dsimp [q0l];have:(({i} : Finset (Fin m))×ˢ{j}).filter (fun p=>p.2≤p.1)={(i,j)}:=by
     ext ⟨a,b⟩;simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_singleton,Prod.mk.injEq,and_iff_left_iff_imp];rintro ⟨rfl,rfl⟩;exact e.le
    rw [this,Finset.card_singleton]
   have g:q0l ({j} : Finset (Fin m)) {i}=0:=by
    rw [q0l,Finset.card_eq_zero,Finset.filter_eq_empty_iff];intro p c;simp at c;rcases c with ⟨rfl,rfl⟩;exact not_le.2 e
   ext S;simp [q0m,h,g]
lemma q19 {m:ℕ} (u v:Fin m→ℝ) : q0p (q0t u) (q0t v)+q0p (q0t v) (q0t u)=(-2*q06 u v)•q0q m:=by
 have c:∀ a b:Fin m→ℝ,q0p (q0t a) (q0t b) = ∑ i, ∑ j,(a i*b j)•q0p (q0s i) (q0s j):=by
   intro a b;ext S;simp only [q0t,q0p,fSA,pSA,sEM]
   calc ∑ I,q0m I (symmDiff I S)*(∑ i,a i*q0s i I) *
          (∑ j,b j*q0s j (symmDiff I S))
       = ∑ I, ∑ i, ∑ j,
          a i*b j*(q0m I (symmDiff I S)*q0s i I*q0s j (symmDiff I S)):=by
         refine fSc rfl fun I _ => ?_;rw [Finset.mul_sum Finset.univ _ (q0m I (symmDiff I S)),Finset.sum_mul];refine fSc rfl fun i _ => ?_
         rw [Finset.mul_sum];exact fSc rfl fun j _=>by ring
     _ = ∑ i, ∑ j,a i*b j * ∑ I,q0m I (symmDiff I S)*q0s i I*q0s j (symmDiff I S):=by
         rw [Finset.sum_comm];refine fSc rfl fun i _ => ?_;rw [Finset.sum_comm];exact fSc rfl fun j _=>(Finset.mul_sum _ _ _).symm
 rw [c u v,c v u];have e : ∑ i:Fin m, ∑ j:Fin m,(v i*u j)•q0p (q0s i) (q0s j) = ∑ i:Fin m, ∑ j:Fin m,(u i*v j)•q0p (q0s j) (q0s i):=by
   rw [Finset.sum_comm];exact fSc rfl fun i _=>fSc rfl fun j _=>by rw [mul_comm]
 rw [e,← Finset.sum_add_distrib]
 trans ∑ i:Fin m,(-2*(u i*v i))•q0q m
 · refine fSc rfl fun i _ => ?_;rw [← Finset.sum_add_distrib,fSs i]
   · rw [q17];ext S;simp;ring
   · intro j _ d;rw [q18 d.symm,smul_neg,neg_add_cancel]
   · intro h;exact (h (fMu i)).elim
 · rw [← Finset.sum_smul,q06,Finset.mul_sum]
lemma q1a {m:ℕ} (u:Fin m→ℝ):q0p (q0t u) (q0t u)=(-q06 u u)•q0q m:=by
 have h:=q19 u u;ext S;have a:=cFn h S;simp only [pAA,pSA,sEM] at a ⊢;linarith
def q1b {m:ℕ} (u v:Fin m→ℝ):Fin m→ℝ:=(2*q06 u v)•u - v
lemma q1c {m:ℕ} {u:Fin m→ℝ} (g:q06 u u=1) (v:Fin m→ℝ) : q0p (q0t u) (q0p (q0t v) (q0t (-u)))=q0t (q1b u v):=by
 have h:q0p (q0t u) (q0t v)=(-2*q06 u v)•q0q m - q0p (q0t v) (q0t u) :=eq_sub_of_add_eq (q19 u v);have d:q0t (-u) = -q0t u:=by ext S;simp [q0t]
 rw [← q16,h,d,q12,sub_eq_add_neg,q0x,q0z,q14,q11,q16,q1a u,g,q10,q15];have e:∀ (c:ℝ) (a:Fin m→ℝ),q0t (c•a)=c•q0t a:=fun c a=>by
  ext S;simp [q0t,Finset.mul_sum,mul_assoc]
 have f:∀ a b:Fin m→ℝ,q0t (a - b)=q0t a - q0t b:=fun a b=>by
  ext S;simp [q0t,sub_mul]
 rw [q1b,f,e];ext S;simp;ring
lemma q1d (m:ℕ):q0u (q0q m)=q0q m:=by
 ext S;by_cases h:S = ∅ <;> simp [q0u,q0q,h,q0m,q0l]
lemma q1e {m:ℕ} (x:Cl m):q0u (q0u x)=x:=by
 ext S;dsimp [q0u];rw [← mul_assoc,q0o,oMl]
lemma q1f {m:ℕ} (u:Fin m→ℝ):q0u (q0t u) = -q0t u:=by
 ext S;by_cases d:S.card=1
 · obtain ⟨i,rfl⟩:=Finset.card_eq_one.1 d;have c:q0l ({i} : Finset (Fin m)) {i}=1:=by
    dsimp [q0l];have:(({i} : Finset (Fin m))×ˢ{i}).filter (fun p=>p.2≤p.1)={(i,i)}:=by
     ext ⟨a,b⟩;simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_singleton,Prod.mk.injEq,and_iff_left_iff_imp];rintro ⟨rfl,rfl⟩;exact le_rfl
    rw [this,Finset.card_singleton]
   simp [q0u,q0m,c]
 · have e:q0t u S=0:=by
    simp only [q0t,q0s,q0r,fSA,pSA,sEM];exact fSz fun i _=>by
     have:S≠{i}:=fun h=>d (by rw [h,Finset.card_singleton]);simp [this]
   simp [q0u,e]
lemma q1g {m:ℕ} (x y:Cl m):q0u (q0p x y)=q0p (q0u y) (q0u x):=by
 have a:∀ X Y:Finset (Fin m),symmDiff (symmDiff X Y) Y=X :=fun X Y=>symmDiff_symmDiff_cancel_right Y X
 have b:∀ X Y:Finset (Fin m),symmDiff X (symmDiff X Y)=Y :=fun X Y=>symmDiff_symmDiff_cancel_left X Y
 have f:∀ X:Finset (Fin m),symmDiff X X = ∅ := fun X=>symmDiff_self X;have g:∀ X:Finset (Fin m),q0m ∅ X=1:=fun _=>by simp [q0m,q0l]
 have c:∀ A B:Finset (Fin m),q0m (symmDiff A B) (symmDiff A B)*q0m A B =
     q0m B A*q0m B B*q0m A A:=fun A B=>by
  have k:=q0n A B (symmDiff A B);rw [show symmDiff B (symmDiff A B)=A by rw [symmDiff_comm A B,b]] at k
  have l:=q0n B B A;rw [f,g,mOn,symmDiff_comm B A] at l;have n:q0m B (symmDiff A B)=q0m B B*q0m B A:=by
   calc q0m B (symmDiff A B)
       = q0m B (symmDiff A B)*(q0m B A*q0m B A):=by rw [q0o,mOn]
     _=(q0m B (symmDiff A B)*q0m B A)*q0m B A:=by ring
     _=q0m B B*q0m B A:=by rw [← l]
  rw [mul_comm,k,n];ring
 ext S;dsimp only [q0u,q0p];rw [Finset.mul_sum]
 refine Finset.sum_bij (fun I _=>symmDiff I S) (fun _ _=>fMu _)
  (fun d _ e _ h=>by rw [← a d S,h,a e S]) (fun J _=>⟨symmDiff J S,fMu _,a J S⟩)
  (fun I _ => ?_)
 rw [a I S];have j:=c I (symmDiff I S);rw [b I S] at j
 linear_combination x I*y (symmDiff I S)*j
def q1h {m:ℕ} (x:Cl m):Prop:=∀ S:Finset (Fin m),Odd S.card→x S=0
lemma q1i (m:ℕ):q1h (q0q m):=fun S a=>by
 have:S ≠ ∅ := by rintro rfl;simp at a
 simp [q0q,this]
lemma q1j {m:ℕ} {x y:Cl m} (k:q1h x) (n:q1h y) :
   q1h (q0p x y):=fun S l=>by
 refine fSz fun I _ => ?_;by_cases g:Odd I.card
 · simp [k I g]
 · have j:Odd (symmDiff I S).card:=by
    have c:Disjoint (symmDiff I S) (I∩S):=by rw [Finset.disjoint_left];intro a e f;simp [Finset.mem_symmDiff] at e f;tauto
    have h:I∪S=symmDiff I S∪(I∩S):=by ext a;simp [Finset.mem_symmDiff];tauto
    have d:=Finset.card_union_add_card_inter I S;rw [h,Finset.card_union_of_disjoint c] at d
    rcases Nat.not_odd_iff_even.1 g with ⟨a,e⟩;rcases l with ⟨b,f⟩
    exact ⟨a+b - (I∩S).card,by omega⟩
   simp [n _ j]
lemma q1k {m:ℕ} (u v:Fin m→ℝ):q1h (q0p (q0t u) (q0t v)):=by
 intro S q;refine fSz fun I _ => ?_;by_cases p:I.card=1
 · have d:(symmDiff I S).card≠1:=fun r=>by
    have c:Disjoint (symmDiff I S) (I∩S):=by rw [Finset.disjoint_left];intro a l k;simp [Finset.mem_symmDiff] at l k;tauto
    have n:I∪S=symmDiff I S∪(I∩S):=by ext a;simp [Finset.mem_symmDiff];tauto
    have e:=Finset.card_union_add_card_inter I S;rw [n,Finset.card_union_of_disjoint c] at e;rcases q with ⟨b,k⟩;omega
   have g:q0t v (symmDiff I S)=0:=by
    simp only [q0t,q0s,q0r,fSA,pSA,sEM];exact fSz fun j _=>by
     have:symmDiff I S≠{j}:=fun h=>d (by rw [h,Finset.card_singleton]);simp [this]
   rw [g,mZe]
 · have f:q0t u I=0:=by
    simp only [q0t,q0s,q0r,fSA,pSA,sEM];exact fSz fun j _=>by
     have:I≠{j}:=fun h=>p (by rw [h,Finset.card_singleton]);simp [this]
   rw [f,mZe,zMl]
lemma q1l {m:ℕ} {w:Cl m} (g:q1h w) (j:∀ i:Fin m,q0p w (q0s i)=q0p (q0s i) w) : w=w ∅ • q0q m:=by
 ext S;by_cases hS:S = ∅
 · subst hS;simp [q0q]
 · simp only [q0q,if_neg hS,pSA,sEM,mZe];by_cases e:Odd S.card
   · exact g S e
   · obtain ⟨i,t⟩:=Finset.nonempty_iff_ne_empty.2 hS;rcases Nat.not_odd_iff_even.1 e with ⟨c,hc⟩
     let T:Finset (Fin m):=S.erase i;have k:symmDiff T {i}=S:=by
      ext a;by_cases r:a=i
      · subst r;simp [T,Finset.mem_symmDiff,t]
      · simp [T,Finset.mem_symmDiff,r]
     have s:=cFn (j i) T;have a0:q0p w (q0s i) T=q0m S {i} * w S:=by
      dsimp only [q0p,q0s,q0r];rw [fSs S (fun I _ hI=>by
          have:symmDiff I T≠{i}:=fun h=>hI (by
            rw [← k,← h,symmDiff_comm I T,symmDiff_symmDiff_cancel_left])
          simp [this]) (fun h=>(h (fMu _)).elim)]
      have x:symmDiff S T={i}:=by
        rw [← k,symmDiff_comm T {i},symmDiff_symmDiff_cancel_right]
      simp [x]
     have y:q0p (q0s i) w T=q0m {i} S*w S:=by
      dsimp only [q0p,q0s,q0r]
      rw [fSs {i} (fun I _ hI=>by simp [hI])
        (fun h=>(h (fMu _)).elim),show symmDiff {i} T=S by rw [symmDiff_comm,k]]
      simp
     rw [a0,y] at s;have n:q0l S {i} + q0l {i} S=S.card+1:=by
      have hA:((S×ˢ({i} : Finset (Fin m))).filter fun p=>p.2≤p.1).card =(S.filter fun a=>i≤a).card:=by
        have:(S×ˢ({i} : Finset (Fin m))).filter (fun p=>p.2≤p.1) =(S.filter fun a=>i≤a).image (fun a=>(a,i)):=by
          ext ⟨a,b⟩;simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_singleton,Finset.mem_image,Prod.mk.injEq];constructor
          · rintro ⟨⟨r,rfl⟩,d⟩;exact ⟨a,⟨r,d⟩,rfl,rfl⟩
          · rintro ⟨a',⟨a1,d⟩,rfl,rfl⟩;exact ⟨⟨a1,rfl⟩,d⟩
        rw [this,Finset.card_image_of_injective _ (fun _ _ h=>(Prod.mk.inj h).1)]
      have hB:((({i} : Finset (Fin m))×ˢS).filter fun p=>p.2≤p.1).card =(S.filter fun a=>a ≤ i).card:=by
        have:(({i} : Finset (Fin m))×ˢS).filter (fun p=>p.2≤p.1) =(S.filter fun a=>a ≤ i).image (fun a=>(i,a)):=by
          ext ⟨a,b⟩;simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_singleton,Finset.mem_image,Prod.mk.injEq];constructor
          · rintro ⟨⟨rfl,hb⟩,d⟩;exact ⟨b,⟨hb,d⟩,rfl,rfl⟩
          · rintro ⟨b',⟨z,d⟩,rfl,rfl⟩;exact ⟨⟨rfl,z⟩,d⟩
        rw [this,Finset.card_image_of_injective _ (fun _ _ h=>(Prod.mk.inj h).2)]
      dsimp only [q0l];rw [hA,hB,← Finset.card_union_add_card_inter];have hu:(S.filter fun a=>i≤a)∪(S.filter fun a=>a ≤ i)=S:=by
        ext a;simp only [Finset.mem_union,Finset.mem_filter]
        exact ⟨fun h=>h.elim And.left And.left,fun h=>(le_total i a).imp (fun h'=>⟨h,h'⟩) (fun h'=>⟨h,h'⟩)⟩
      have q:(S.filter fun a=>i≤a)∩(S.filter fun a=>a ≤ i)={i}:=by
        ext a;simp only [Finset.mem_inter,Finset.mem_filter,Finset.mem_singleton]
        exact ⟨fun ⟨⟨_,s⟩,⟨_,h2⟩⟩=>le_antisymm h2 s,
          fun h=>by subst h;exact ⟨⟨t,le_rfl⟩,⟨t,le_rfl⟩⟩⟩
      rw [hu,q,Finset.card_singleton]
     have f:q0m S {i} * q0m {i} S = -1:=by
      dsimp only [q0m];rw [← pow_add,n,show S.card+1=2*c+1 by omega,
        pow_add,pow_mul];norm_num
     have l:q0m S {i} = -q0m {i} S:=by
      calc q0m S {i}=q0m S {i} * (q0m {i} S*q0m {i} S):=by rw [q0o,mOn]
        _=(q0m S {i} * q0m {i} S)*q0m {i} S:=by ring
        _ = -q0m {i} S:=by rw [f];ring
     rw [l] at s
     exact (mul_eq_zero.1 (by linarith:q0m {i} S*w S=0)).resolve_left
      (pow_ne_zero _ (by norm_num))
structure q1m {m:ℕ} (s:Cl m) (A:Matrix (Fin m) (Fin m) ℝ):Prop where
 even_s:q1h s
 mul_rev:q0p s (q0u s)=q0q m
 rev_mul:q0p (q0u s) s=q0q m
 conj:∀ v:Fin m→ℝ,q0p s (q0p (q0t v) (q0u s))=q0t (A.mulVec v)
lemma q1n (m:ℕ):q1m (q0q m) 1 :=
 ⟨q1i m,by rw [q1d,q14],by
  rw [q1d,q14],
  fun v=>by rw [q1d,q15,q14,Matrix.one_mulVec]⟩
lemma q1o {m:ℕ} {a b:Cl m} {A B:Matrix (Fin m) (Fin m) ℝ} (d:q1m a A) (c:q1m b B) :
  q1m (q0p a b) (A*B) where
 even_s:=q1j d.even_s c.even_s
 mul_rev:=by
  rw [q1g,q16,← q16 b,c.mul_rev,q14,d.mul_rev]
 rev_mul:=by
  rw [q1g,q16,← q16 (q0u a),d.rev_mul,q14,c.rev_mul]
 conj v:=by
  have h:q0p (q0p a b) (q0p (q0t v) (q0u (q0p a b))) =q0p a (q0p (q0p b (q0p (q0t v) (q0u b))) (q0u a)):=by
   rw [q1g];simp only [q16]
  rw [h,c.conj,d.conj,Matrix.mulVec_mulVec]
lemma q1p {m:ℕ} {b a:Cl m} {A:Matrix (Fin m) (Fin m) ℝ} (e:q1m b A) (d:q1m a A) (l:0<q0p (q0u a) b ∅) : b=a:=by
 let w:=q0p (q0u a) b;have p:q1h w:=q1j (fun S r=>by simp [q0u,d.even_s S r]) e.even_s
 have g:q0p w (q0u w)=q0q m:=by
   dsimp [w];rw [q1g,q1e,q16,← q16 b,e.mul_rev,q14,d.rev_mul]
 have f:q0p (q0u w) w=q0q m:=by
   dsimp [w];rw [q1g,q1e,q16,← q16 a,d.mul_rev,q14,e.rev_mul]
 have k:∀ i:Fin m,q0p w (q0s i)=q0p (q0s i) w:=fun i=>by
   have z:q0s i=q0t (Pi.single i 1):=by
     ext S;simp only [q0t,fSA,pSA,pGA,sEM]
     rw [fSs i (fun c _ x=>by simp [x])
       (fun h=>(h (fMu i)).elim)];simp
   have j:q0p w (q0p (q0s i) (q0u w))=q0s i:=by
     rw [z];have t:q0p w (q0p (q0t (Pi.single i 1)) (q0u w)) =q0p (q0u a) (q0p (q0p b (q0p (q0t (Pi.single i 1)) (q0u b))) a):=by
       dsimp [w];rw [q1g,q1e];simp only [q16]
     have y:q0p (q0u a) (q0p (q0p a (q0p (q0t (Pi.single i 1)) (q0u a))) a) =q0p (q0p (q0u a) a) (q0p (q0t (Pi.single i 1)) (q0p (q0u a) a)):=by
       simp only [q16]
     rw [t,e.conj,← d.conj,y,d.rev_mul,q14,q15]
   calc q0p w (q0s i)=q0p w (q0p (q0s i) (q0p (q0u w) w)):=by
         rw [f,q15]
     _=q0p (q0p w (q0p (q0s i) (q0u w))) w:=by simp only [q16]
     _=q0p (q0s i) w:=by rw [j]
 have n:w=w ∅ • q0q m:=q1l p k;have s:w ∅ * w ∅ = 1:=by
   have h:=cFn g ∅;rw [n,show q0u (w ∅ • q0q m)=w ∅ • q0q m by
     ext S;by_cases r:S = ∅ <;> simp [q0u,q0q,r,q0m,q0l],
     q0z,q10,q14] at h
   simpa [q0q] using h
 have q:w ∅ = 1:=by nlinarith [show 0<w ∅ from l]
 calc b=q0p (q0p a (q0u a)) b:=by rw [d.mul_rev,q14]
   _=q0p a w:=q16 _ _ _
   _=a:=by rw [n,q,oSm,q15]
def q1q {m:ℕ} (u:Fin m→ℝ):Matrix (Fin m) (Fin m) ℝ :=
 fun i k=>2*u i*u k - if i=k then 1 else 0
lemma q1r {m:ℕ} (u v:Fin m→ℝ) : (q1q u).mulVec v=q1b u v:=by
 ext i;simp only [Matrix.mulVec,dotProduct,q1q,q1b,Pi.sub_apply,pSA,sEM,q06,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum,Finset.sum_mul];congr 1
 · exact fSc rfl fun _ _=>by ring
 · simp
lemma q1s {m:ℕ} (u:Fin m→ℝ):(q1q u)ᵀ = q1q u:=by
 ext i k;simp [Matrix.transpose_apply,q1q,eq_comm];ring
lemma q1t {m:ℕ} {u:Fin m→ℝ} (c:q06 u u=1) : q1q u*q1q u=1:=by
 ext i k;have a:∀ v,(q1q u*q1q u).mulVec v=v:=fun v=>by
  rw [← Matrix.mulVec_mulVec,q1r,q1r];dsimp [q1b];have b:q06 u ((2*q06 u v)•u - v)=q06 u v:=by
   rw [q07,q0b,q0c,c,mOn,q07 v u];ring
  rw [b];ext l;simp
 have h:=cFn (a (Pi.single k 1)) i;simpa [Matrix.mulVec,dotProduct,Pi.single_apply,Matrix.one_apply] using h
lemma q1u {m:ℕ} {u e:Fin m→ℝ} (f:q06 u u=1) (d:q06 e e=1) :
  q1m (q0p (q0t u) (q0t (-e))) (q1q u*q1q e) where
 even_s:=q1k u (-e)
 mul_rev:=by
  have a:q0t (-e) = -q0t e:=by ext S;simp [q0t]
  rw [q1g,q1f,q1f,a,neg_neg,q12,q12,q11,q12,neg_neg,q16,← q16 (q0t e),q1a e,d,neg_smul,oSm,q11,q14,q12,q1a u,f,neg_smul,oSm,neg_neg]
 rev_mul:=by
  have a:q0t (-e) = -q0t e:=by ext S;simp [q0t]
  rw [q1g,q1f,q1f,a,neg_neg,q12,q12,q11,q12,neg_neg,q16,← q16 (q0t u),q1a u,f,neg_smul,oSm,q11,q14,q12,q1a e,d,neg_smul,oSm,neg_neg]
 conj v:=by
  have a:q0t (-e) = -q0t e:=by ext S;simp [q0t]
  have g:q0t (-u) = -q0t u:=by ext S;simp [q0t]
  have j:q0p (q0p (q0t u) (q0t (-e))) (q0p (q0t v) (q0u (q0p (q0t u) (q0t (-e))))) =
    q0p (q0t u) (q0p (q0p (q0t (-e)) (q0p (q0t v) (q0t e))) (q0t (-u))):=by
   rw [q1g,q1f,q1f,g,a,neg_neg];simp only [q16]
  rw [j];have b:q0p (q0t (-e)) (q0p (q0t v) (q0t e))=q0t (q1b e v):=by
   have h:=q1c (u:=-e)
    (by rw [q0e,q07 e,q0e,neg_neg,d]) v
   rw [neg_neg] at h;have c:q1b (-e) v=q1b e v:=by
    dsimp [q1b];rw [q0e];ext l;simp
   rwa [c] at h
  rw [b,q1c f,← Matrix.mulVec_mulVec,q1r,q1r]
def q1v {m:ℕ} (j:Fin m) (A:Matrix (Fin m) (Fin m) ℝ) : Cl m×Matrix (Fin m) (Fin m) ℝ :=
 let e:Fin m→ℝ:=Pi.single j 1;let a:Fin m→ℝ:=fun i=>A i j;let s:Fin m→ℝ:=e+a;let u:Fin m→ℝ:=(Real.sqrt (q06 s s))⁻¹ • s
 let R:Matrix (Fin m) (Fin m) ℝ:=q1q u*q1q e;(q0p (q0t u) (q0t (-e)),Rᵀ * A)
def q1w {m:ℕ} : (k:ℕ)→k≤m→Matrix (Fin m) (Fin m) ℝ →Cl m×Matrix (Fin m) (Fin m) ℝ
 | 0,_,A=>(q0q m,A)
 | k+1,hk,A =>
   let a:=q1w k (Nat.le_of_succ_le hk) A;let b:=q1v ⟨k,hk⟩ a.2;(q0p a.1 b.1,b.2)
def q1x {m:ℕ} (A:Matrix (Fin m) (Fin m) ℝ):Cl m :=(q1w m le_rfl A).1
lemma q1y {m:ℕ} (j:Fin m) : ContinuousOn (q1v j) {A:Matrix (Fin m) (Fin m) ℝ | 0<1+A j j}:=by
 let e:Fin m→ℝ:=Pi.single j 1;let S:Set (Matrix (Fin m) (Fin m) ℝ):={A | 0<1+A j j};let a:Matrix (Fin m) (Fin m) ℝ→Fin m→ℝ:=fun A=>e+fun i=>A i j
 have l:Continuous a :=continuous_const.add (cPi fun i=>(cAp j).comp (cAp i))
 have p:Continuous (fun A=>q06 (a A) (a A)) :=continuous_finsetSum _ fun i _ =>((cAp i).comp l).mul ((cAp i).comp l)
 have c:∀ A∈S,Real.sqrt (q06 (a A) (a A))≠0:=fun A (hA:0<1+A j j)=>by
  refine (Real.sqrt_pos.2 ?_).ne';have b:=Finset.single_le_sum (f:=fun i=>(a A i)*(a A i)) (fun i _=>mul_self_nonneg _) (fMu j)
  have h:a A j=1+A j j:=by simp [a,e]
  rw [h] at b;exact lTL (mPs hA hA) b
 let q:Matrix (Fin m) (Fin m) ℝ→Fin m→ℝ :=
  fun A=>(Real.sqrt (q06 (a A) (a A)))⁻¹ • a A
 have g:ContinuousOn q S :=((Real.continuous_sqrt.comp p).continuousOn.inv₀ c).smul l.continuousOn
 have n:ContinuousOn (fun A=>(q1v j A).1) S :=(q0v m).comp_continuousOn (((q0w m).comp_continuousOn g).prodMk cOC)
 have r:ContinuousOn (fun A=>q1q (q A)) S :=continuousOn_pi.2 fun i=>continuousOn_pi.2 fun k =>
   ((continuousOn_const.mul ((cAp i).comp_continuousOn g)).mul ((cAp k).comp_continuousOn g)).sub cOC
 have d:ContinuousOn (fun A=>(q1v j A).2) S :=(continuous_id.matrix_transpose.comp_continuousOn (r.mul cOC)).mul cOI;exact n.prodMk d
lemma q1z {m:ℕ} (j:Fin m) : q1v j (1:Matrix (Fin m) (Fin m) ℝ)=(q0q m,1):=by
 dsimp only [q1v];let e:Fin m→ℝ:=Pi.single j 1;have k:(fun i:Fin m=>(1:Matrix (Fin m) (Fin m) ℝ) i j)=e:=by
  ext i;simp [e,Matrix.one_apply,Pi.single_apply,eq_comm]
 have a:q06 e e=1:=by
  dsimp [q06,e];rw [fSs j (fun i _ f=>by simp [f])
   (fun h=>(h (fMu j)).elim)];simp
 have d:q06 (e+e) (e+e)=4:=by
  rw [← two_smul ℝ e,q0c,q07,q0c,a];norm_num
 have b:Real.sqrt (4:ℝ)=2:=by
  rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]
 have g:(Real.sqrt (q06 (e+e) (e+e)))⁻¹ • (e+e)=e:=by
  rw [d,b];ext i;simp;ring
 rw [k,g,q1t a,Matrix.transpose_one,mOM];refine Prod.ext ?_ rfl;have c:q0t (-e) = -q0t e:=by ext S;simp [q0t]
 rw [c,q12,q1a e,a];ext S;simp
lemma q20 {m:ℕ} (j:Fin m) {A:Matrix (Fin m) (Fin m) ℝ} (hA:Aᵀ * A=1) (aa:0<1+A j j)
   (k:∀ l:Fin m,l.1<j.1→∀ i,A i l=if i=l then 1 else 0) : (q1v j A).2ᵀ * (q1v j A).2=1 ∧
   (∃ R:Matrix (Fin m) (Fin m) ℝ,Rᵀ * R=1 ∧q1m (q1v j A).1 R∧A=R*(q1v j A).2) ∧ (∀ l:Fin m,l.1≤j.1→∀ i,(q1v j A).2 i l=if i=l then 1 else 0):=by
 have d:∀ l:Fin m,l.1<j.1→A l j=0:=fun l hl=>by
   have h:=cFn (cFn hA l) j;rw [mMA,Matrix.one_apply,if_neg (fun e=>hl.ne (cAg Fin.val e))] at h
   rw [fSs l (fun i _ n=>by simp [Matrix.transpose_apply,k l hl i,n])
     (fun p=>(p (fMu _)).elim)] at h
   simpa [Matrix.transpose_apply,k l hl l] using h
 let e:Fin m→ℝ:=Pi.single j 1;let a:Fin m→ℝ:=fun i=>A i j;let s:Fin m→ℝ:=e+a;have g:q06 e e=1:=by
   dsimp [q06,e];rw [fSs j (fun i _ n=>by simp [n])
     (fun p=>(p (fMu _)).elim)];simp
 have a2:q06 a a=1:=by
   have h:=cFn (cFn hA j) j;simpa [Matrix.mul_apply,q06,a] using h
 have z:q06 e a=A j j:=by
   dsimp [q06,e];rw [fSs j (fun i _ n=>by simp [n])
     (fun p=>(p (fMu _)).elim)];simp [a]
 have a8:q06 s s=2*(1+A j j):=by
   dsimp [s];rw [q0a,q07 e (e+a),q0a,q07 a (e+a),q0a,g,a2,z,q07 a e,z];ring
 have b:0<q06 s s:=by linarith
 let u:Fin m→ℝ:=(Real.sqrt (q06 s s))⁻¹ • s;have a1:q06 u u=1:=by
   dsimp [u];rw [q0c,q0d,← mul_assoc,← mul_inv,Real.mul_self_sqrt b.le,inv_mul_cancel₀ b.ne']
 let R:Matrix (Fin m) (Fin m) ℝ:=q1q u*q1q e;have c:Rᵀ * R=1:=by
   dsimp [R];rw [Matrix.transpose_mul,q1s,q1s,mAs,← mAs (q1q u),q1t a1,mOM,q1t g]
 have q:R*Rᵀ = 1:=mul_eq_one_comm.1 c;refine ⟨?_,⟨R,c,q1u a1 g, ?_⟩, ?_⟩
 · change (Rᵀ * A)ᵀ * (Rᵀ * A)=1;rw [Matrix.transpose_mul,Matrix.transpose_transpose,mAs,← mAs R,q,mOM,hA]
 · change A=R*(Rᵀ * A);rw [← mAs,q,mOM]
 · intro l hl;rcases lt_or_eq_of_le hl with x | a6
   · have t:e l=0:=Pi.single_eq_of_ne (fun h=>x.ne (cAg Fin.val h)) 1;have a7:u l=0:=by simp [u,s,t,a,d l x]
     have a5:(fun i=>A i l)=Pi.single l 1:=by
      ext i;simp [k l x i,Pi.single_apply,eq_comm]
     have a3:Rᵀ.mulVec (Pi.single l 1)=Pi.single l 1:=by
      dsimp [R];rw [Matrix.transpose_mul,q1s,q1s,← Matrix.mulVec_mulVec,q1r,q1r];have h1:q06 u (Pi.single l 1)=0:=by
       dsimp [q06];rw [fSs l (fun i _ n=>by simp [n])
        (fun p=>(p (fMu _)).elim)];simp [a7]
      have h2:q06 e (Pi.single l 1)=0:=by
       dsimp [q06];rw [fSs l (fun i _ n=>by simp [n])
        (fun p=>(p (fMu _)).elim)];simp [t]
      dsimp [q1b];rw [h1,mZe,zSm,zero_sub,q07 e,q0e,q07 _ e,h2,neg_zero,mZe,zSm,zero_sub,neg_neg]
     intro i;change (Rᵀ * A) i l=_;have f:(Rᵀ * A) i l=(Rᵀ.mulVec (fun r=>A r l)) i:=by
      simp [Matrix.mul_apply,Matrix.mulVec,dotProduct]
     rw [f,a5,a3];simp [Pi.single_apply,eq_comm]
   · have a4:l=j:=fEx a6;subst a4;have a9:R.mulVec e=a:=by
      dsimp [R];rw [← Matrix.mulVec_mulVec,q1r,q1r];have h1:q1b e e=e:=by dsimp [q1b];rw [g];ext i;simp;ring
      rw [h1];dsimp [q1b,u];rw [q0c,show q06 s e=1+A l l by
       dsimp [s];rw [q0a,g,q07 a e,z],smul_smul]
      have y : 2*((Real.sqrt (q06 s s))⁻¹ * (1+A l l))*(Real.sqrt (q06 s s))⁻¹ = 1:=by
       rw [show 2*((Real.sqrt (q06 s s))⁻¹ * (1+A l l))*(Real.sqrt (q06 s s))⁻¹ =
        (2*(1+A l l))*((Real.sqrt (q06 s s))⁻¹ * (Real.sqrt (q06 s s))⁻¹) by ring,
        ← mul_inv,Real.mul_self_sqrt b.le,← a8,mul_inv_cancel₀ b.ne']
      rw [y,oSm];dsimp [s];abel
     have a0:Rᵀ.mulVec a=e:=by
      rw [← a9,Matrix.mulVec_mulVec,c,Matrix.one_mulVec]
     intro i;change (Rᵀ * A) i l=_;have f:(Rᵀ * A) i l=(Rᵀ.mulVec a) i:=by
      simp [Matrix.mul_apply,Matrix.mulVec,dotProduct,a]
     rw [f,a0];simp [e,Pi.single_apply,eq_comm]
lemma q21 (m:ℕ) : ∃ U:Set (Matrix (Fin m) (Fin m) ℝ),IsOpen U∧(1:Matrix (Fin m) (Fin m) ℝ)∈U ∧ContinuousOn (q1x:Matrix (Fin m) (Fin m) ℝ→Cl m) U ∧
    q1x (1:Matrix (Fin m) (Fin m) ℝ)=q0q m ∧
    ∀ A∈U,Aᵀ * A=1→q1m (q1x A) A:=by
 have aa:∀ (k:ℕ) (b:k≤m),∃ U:Set (Matrix (Fin m) (Fin m) ℝ),IsOpen U∧(1:Matrix (Fin m) (Fin m) ℝ)∈U ∧ContinuousOn (q1w k b) U ∧q1w k b 1=(q0q m,1) ∧
      ∀ A∈U,Aᵀ * A=1 →(q1w k b A).2ᵀ * (q1w k b A).2=1 ∧(∃ R:Matrix (Fin m) (Fin m) ℝ,Rᵀ * R=1 ∧q1m (q1w k b A).1 R∧A=R*(q1w k b A).2) ∧
       (∀ l:Fin m,l.1<k→∀ i,(q1w k b A).2 i l=if i=l then 1 else 0):=by
  intro k;induction k with
  | zero =>
    intro b
    refine ⟨univ,isOpen_univ,mem_univ _,continuousOn_const.prodMk cOI,rfl,
      fun A _ hA=>⟨hA,⟨1,by simp,q1n m,(mOM A).symm⟩,
       fun l hl=>(Nat.not_lt_zero _ hl).elim⟩⟩
  | succ k ih =>
    intro b;obtain ⟨a8,s,n,c,a7,q⟩:=ih (Nat.le_of_succ_le b);let j:Fin m:=⟨k,b⟩;let V:Set (Matrix (Fin m) (Fin m) ℝ):={B | 0<1+B j j}
    have ab:IsOpen V:=isOpen_lt cCt (continuous_const.add ((cAp j).comp (cAp j)))
    let U:Set (Matrix (Fin m) (Fin m) ℝ) :=
      {A∈a8 | (q1w k (Nat.le_of_succ_le b) A).2∈V}
    have a2:IsOpen U:=c.snd.isOpen_inter_preimage s ab;have z:(1:Matrix (Fin m) (Fin m) ℝ)∈U:=by
      refine ⟨n, ?_⟩;rw [a7];dsimp [V];norm_num
    have a6:ContinuousOn (fun A=>q1v j (q1w k (Nat.le_of_succ_le b) A).2) U :=(q1y j).comp (c.snd.mono fun _ h=>h.1) (fun _ h=>h.2)
    have hc:ContinuousOn (q1w (k+1) b) U :=((q0v m).comp_continuousOn ((c.fst.mono fun _ h=>h.1).prodMk a6.fst)).prodMk a6.snd
    have e:q1w (k+1) b 1=(q0q m,1):=by
      dsimp only [q1w];rw [a7,q1z,q14]
    refine ⟨U,a2,z,hc,e,fun A p hA => ?_⟩;obtain ⟨a1,⟨d,x,a0,r⟩,f⟩:=q A p.1 hA;obtain ⟨t,⟨a4,a3,y,a⟩,g⟩:=q20 j a1 p.2 f
    refine ⟨t,⟨d*a4, ?_,q1o a0 y, ?_⟩,fun l hl=>g l (Nat.lt_succ_iff.1 hl)⟩
    · rw [Matrix.transpose_mul,mAs,← mAs dᵀ,x,mOM,a3]
    · exact (r.trans (cAg (d * ·) a)).trans (mAs _ _ _).symm
 obtain ⟨U,a2,z,hc,e,ae⟩:=aa m le_rfl;refine ⟨U,a2,z,hc.fst,cAg Prod.fst e,fun A p hA => ?_⟩;obtain ⟨_,⟨R,_,ac,a5⟩,a9⟩:=ae A p hA
 have ad:(q1w m le_rfl A).2=1:=by ext i l;exact a9 l l.2 i
 rw [ad,mMO] at a5;subst a5;exact ac
def q22 (m:ℕ) (b:2≤m) (a:ℝ):Cl m :=Real.cos (a/2)•q0q m +
  Real.sin (a/2)•q0p (q0s ⟨0,by omega⟩) (q0s ⟨1,by omega⟩)
lemma q23 (m:ℕ) (d:2≤m) (α a:ℝ) : q0p (q22 m d α) (q22 m d a)=q22 m d (α+a):=by
 let f:Cl m:=q0s ⟨0,by omega⟩
 let c:Cl m:=q0s ⟨1,by omega⟩
 have e:(⟨0,by omega⟩:Fin m)≠⟨1,by omega⟩ :=
  fun h=>absurd (cAg Fin.val h) (by norm_num)
 let B:Cl m:=q0p f c;have b:q0p B B = -q0q m:=by
  have g:q0p f (q0p f (-q0q m))=q0q m:=by
   rw [q12,q15,q12,q17,neg_neg]
  dsimp [B];rw [q16,← q16 c,q18 e.symm,q11,q16,show q0p c c = -q0q m from q17 _,q12,g]
 change q0p (Real.cos (α/2)•q0q m+Real.sin (α/2)•B) (Real.cos (a/2)•q0q m+Real.sin (a/2)•B) =Real.cos ((α+a)/2)•q0q m+Real.sin ((α+a)/2)•B
 rw [q0x,q0y,q0y];simp only [q0z,q10,q14,q15,b];rw [show (α+a)/2=α/2+a/2 by ring,Real.cos_add,Real.sin_add]
 ext S;simp;ring
lemma q24 (m:ℕ) (hm:2≤m) (b:ℝ) : q1m (q22 m hm b) (q00 m b):=by
 let a:Fin m:=⟨0,by omega⟩
 let d:Fin m:=⟨1,by omega⟩
 have c:a≠d:=fun h=>absurd (cAg Fin.val h) (by norm_num)
 let u:Fin m→ℝ:=Real.cos (b/2)•Pi.single a 1+Real.sin (b/2)•Pi.single d 1;let e:Fin m→ℝ:=Pi.single a 1;have hu:q06 u u=1:=by
  dsimp [q06,u];rw [Fintype.sum_eq_add a d c (fun i ⟨h0,q⟩=>by simp [h0,q])]
  simp only [Pi.single_eq_same,Pi.single_eq_of_ne c,Pi.single_eq_of_ne c.symm,mOn,mZe,aZe,zAd,← sq];exact rCS (b/2)
 have he:q06 e e=1:=by
  dsimp [q06,e];rw [fSs a (fun i _ x=>by simp [x]) (fun h=>(h (fMu _)).elim)]
  simp
 have y:q0p (q0t u) (q0t (-e))=q22 m hm b:=by
  have n:q0t u=Real.cos (b/2)•q0s a+Real.sin (b/2)•q0s d:=by
    ext S;dsimp [q0t,u];rw [Fintype.sum_eq_add a d c (fun i ⟨h0,q⟩=>by simp [h0,q])]
    simp [c,c.symm]
  have p:q0t (-e) = -q0s a:=by
    ext S;simp only [q0t,e,fSA,Pi.neg_apply,pSA,sEM,neg_mul,Finset.sum_neg_distrib];congr 1
    rw [fSs a (fun i _ x=>by simp [x])
      (fun h=>(h (fMu _)).elim)];simp
  rw [n,p,q0x,q12,q12,q0z,q0z,q17,q18 c.symm];ext S;simp [q22,a,d]
 have s:q1q u*q1q e=q00 m b:=by
  have hc:Real.cos b=2*Real.cos (b/2)^2 - 1:=by
    simpa [show 2*(b/2)=b by ring] using Real.cos_two_mul (b/2)
  have hs:Real.sin b=2*Real.sin (b/2)*Real.cos (b/2):=by
    simpa [show 2*(b/2)=b by ring] using Real.sin_two_mul (b/2)
  have z:2*Real.sin (b/2)^2 - 1 = -Real.cos b:=by
    nlinarith [rSC (b/2),hc]
  ext i k;have t:(q1q u*q1q e) i k =(q1b u (q1b e (Pi.single k 1))) i:=by
    rw [← q1r,← q1r,Matrix.mulVec_mulVec];simp [Matrix.mulVec,dotProduct,Pi.single_apply]
  rw [t];have p:∀ w:Fin m→ℝ,q06 e w=w a:=fun w=>by
    dsimp [q06,e]
    rw [fSs a (fun l _ hl=>by simp [hl])
      (fun h=>(h (fMu _)).elim)];simp
  have n:∀ w:Fin m→ℝ,
      q06 u w=Real.cos (b/2)*w a+Real.sin (b/2)*w d:=fun w=>by
    dsimp [q06,u];rw [Fintype.sum_eq_add a d c (fun l ⟨h0,q⟩=>by simp [h0,q])]
    simp [c,c.symm]
  by_cases j:k=a
  · subst j;have q:q1b e (Pi.single a 1)=Pi.single a 1:=by
      ext l;by_cases hl:l=a <;> simp [q1b,p,e,hl];norm_num
    rw [q];dsimp [q1b];rw [n];simp only [Pi.single_eq_same,Pi.single_eq_of_ne c.symm,mOn,mZe,aZe];by_cases f:i=a
    · subst f;simp [u,a,d,q00,hc];ring
    · by_cases g:i=d
      · subst g;simp [u,a,d,q00,hs];ring
      · have:i.1≠0∧i.1≠1:=⟨fun h=>f (fEx h),fun h=>g (fEx h)⟩;simp [u,f,g,q00,a,this.1,this.2]
  · have q:q1b e (Pi.single k 1) = -Pi.single k 1:=by
      ext l;simp [q1b,p,Pi.single_eq_of_ne (Ne.symm j)]
    rw [q];dsimp [q1b];rw [n];by_cases r:k=d
    · subst r;by_cases f:i=a
      · subst f;simp [u,a,d,q00,hs]
      · by_cases g:i=d
        · subst g;simp [u,a,d,q00];linarith [z]
        · have:i.1≠0∧i.1≠1:=⟨fun h=>f (fEx h),fun h=>g (fEx h)⟩;simp [u,f,g,q00,d,this.1,this.2]
    · have hk:k.1≠0∧k.1≠1:=⟨fun h=>j (fEx h),fun h=>r (fEx h)⟩
      simp [Pi.single_eq_of_ne (Ne.symm j),Pi.single_eq_of_ne (Ne.symm r),q00,hk.1,hk.2,Pi.single_apply]
 rw [← y,← s];exact q1u hu he
lemma rotMat_not_nullhomotopic {m:ℕ} (hm:2≤m) (H:uIv×uIv→Matrix (Fin m) (Fin m) ℝ) (ba:Continuous H) (x:∀ p,(H p).det≠0)
  (bb:∀ t:uIv,H (0,t)=q00 m (2*rPi*(t:ℝ))) (c7:∀ t:uIv,H (1,t)=H (1,0))
  (ao:∀ s:uIv,H (s,0)=H (s,1)):False:=by
 let _:MetricSpace (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (MetricSpace (Fin m→Fin m→ℝ))
 have av:ContinuousOn (fun A:Matrix (Fin m) (Fin m) ℝ=>A⁻¹) {A | A.det≠0}:=by
  have an:Continuous (Matrix.det:Matrix (Fin m) (Fin m) ℝ→ℝ) :=continuous_id.matrix_det
  have ar:Continuous (Matrix.adjugate:Matrix (Fin m) (Fin m) ℝ→_) :=continuous_id.matrix_adjugate
  refine ((an.continuousOn.inv₀ fun _ h=>h).smul ar.continuousOn).congr fun B (_:B.det≠0) => ?_;change B⁻¹ = B.det⁻¹ • B.adjugate
  rw [Matrix.inv_def,Ring.inverse_eq_inv]
 let Hbase:uIv×uIv→Matrix (Fin m) (Fin m) ℝ :=
  fun p=>(H (p.1,0))⁻¹ * H p
 have bt:Continuous Hbase :=(av.comp_continuous (ba.comp (continuous_fst.prodMk cCt)) fun p=>x (p.1,0)).mul ba
 have f:∀ A:Matrix (Fin m) (Fin m) ℝ,A.det≠0→A⁻¹ * A=1:=fun A hA =>
  by rw [Matrix.inv_def,Matrix.smul_mul,Matrix.adjugate_mul,smul_smul,Ring.inverse_mul_cancel _ (isUnit_iff_ne_zero.2 hA),oSm]
 have a2:∀ p,(Hbase p).det≠0:=fun p=>by
  have h1:=cAg Matrix.det (f (H (p.1,0)) (x (p.1,0)));rw [Matrix.det_mul,Matrix.det_one] at h1;dsimp [Hbase];rw [Matrix.det_mul]
  exact mul_ne_zero (fun h0=>by rw [h0,zMl] at h1;norm_num at h1) (x p)
 let K:uIv×uIv→Matrix (Fin m) (Fin m) ℝ:=fun p=>q0g (Hbase p);have bi:Continuous K:=(q0k m).comp_continuous bt a2
 have y:∀ p,(K p)ᵀ * K p=1:=fun p=>q0i (a2 p);have bc:∀ t:uIv,K (0,t)=q00 m (2*rPi*(t:ℝ)):=fun t=>by
  dsimp [K,Hbase];rw [bb 0,Icc.coe_zero,mZe,q01,inv_one,mOM,bb t];exact q0j (q05 m hm _)
 have b9:∀ t:uIv,K (1,t)=1:=fun t=>by
  dsimp [K,Hbase];rw [c7 t,f _ (x (1,0))];exact q0j (by simp)
 have b2:∀ s:uIv,K (s,0)=1:=fun s=>by
  dsimp [K,Hbase];rw [f _ (x (s,0))];exact q0j (by simp)
 have b0:∀ s:uIv,K (s,1)=1:=fun s=>by
  dsimp [K,Hbase];rw [← ao s,f _ (x (s,0))];exact q0j (by simp)
 obtain ⟨U,az,ay,ax,ad,au⟩:=q21 m
 let Pset:Set (Matrix (Fin m) (Fin m) ℝ×Matrix (Fin m) (Fin m) ℝ) :=
  {p | p.1∈U∧p.2∈U∧p.1*p.2∈U ∧0<q0p (q0u (q1x (p.1*p.2))) (q0p (q1x p.1) (q1x p.2)) ∅}
 have a5:IsOpen Pset:=by
  let S1:Set (Matrix (Fin m) (Fin m) ℝ×Matrix (Fin m) (Fin m) ℝ) :=
    {p | p.1∈U∧p.2∈U∧p.1*p.2∈U}
  have br:IsOpen S1:=(az.preimage cFs).inter ((az.preimage cSd).inter (az.preimage (continuous_fst.mul cSd)))
  have as:Continuous (q0u:Cl m→Cl m) :=cPi fun S=>continuous_const.mul (cAp S)
  have hf:ContinuousOn (fun p:Matrix (Fin m) (Fin m) ℝ×Matrix (Fin m) (Fin m) ℝ =>q0p (q0u (q1x (p.1*p.2))) (q0p (q1x p.1) (q1x p.2)) ∅) S1 :=
    (cAp ∅).comp_continuousOn ((q0v m).comp_continuousOn ((as.comp_continuousOn (ax.comp (continuous_fst.mul cSd).continuousOn
        fun _ h=>h.2.2)).prodMk ((q0v m).comp_continuousOn ((ax.comp continuous_fst.continuousOn fun _ h=>h.1).prodMk
           (ax.comp continuous_snd.continuousOn fun _ h=>h.2.1)))))
  have bs:{p∈S1 | 0<q0p (q0u (q1x (p.1*p.2))) (q0p (q1x p.1) (q1x p.2)) ∅} =
      Pset:=by ext p;simp [Pset,S1,and_assoc]
  rw [← bs];exact hf.isOpen_inter_preimage br (isOpen_lt cCt cId)
 have c9:((1:Matrix (Fin m) (Fin m) ℝ),(1:Matrix (Fin m) (Fin m) ℝ))∈Pset :=
  ⟨ay,ay,by simpa using ay,by simp [ad,q1d,q14,q0q]⟩
 obtain ⟨l,aq,a8⟩:=Metric.isOpen_iff.1 a5 ((1:Matrix (Fin m) (Fin m) ℝ),(1:Matrix (Fin m) (Fin m) ℝ)) c9
 have a3:∀ A B:Matrix (Fin m) (Fin m) ℝ,Aᵀ * A=1→Bᵀ * B=1→dist A 1<l→dist B 1<l →
    q0p (q1x A) (q1x B)=q1x (A*B):=fun A B bf bk bz c6=>by
  have hm:=a8 (Metric.mem_ball.2 (show dist (A,B) (1,1)<l from max_lt bz c6));have bq:(A*B)ᵀ * (A*B)=1:=by
    rw [Matrix.transpose_mul,mAs,← mAs Aᵀ,bf,mOM,bk]
  exact q1p (q1o (au A hm.1 bf) (au B hm.2.1 bk)) (au (A*B) hm.2.2.1 bq) hm.2.2.2
 let Rset:Set ℝ:={θ | q00 m θ∈U ∧
  0<q0p (q0u (q22 m hm θ)) (q1x (q00 m θ)) ∅}
 have a4:IsOpen Rset:=by
  have bu:IsOpen {θ : ℝ | q00 m θ∈U}:=az.preimage (q02 m)
  have b7:Continuous (fun θ : ℝ=>q0u (q22 m hm θ)) :=(cPi fun S=>continuous_const.mul (cAp S)).comp
      (((Real.continuous_cos.comp (continuous_id.div_const 2)).smul cCt).add ((Real.continuous_sin.comp (continuous_id.div_const 2)).smul cCt))
  have hf:ContinuousOn (fun θ : ℝ=>q0p (q0u (q22 m hm θ)) (q1x (q00 m θ)) ∅)
      {θ | q00 m θ∈U} :=
    (cAp ∅).comp_continuousOn ((q0v m).comp_continuousOn (b7.continuousOn.prodMk (ax.comp (q02 m).continuousOn fun _ h=>h)))
  exact hf.isOpen_inter_preimage bu (isOpen_lt cCt cId)
 have am:(0:ℝ)∈Rset:=⟨by
  simpa [q01] using ay,by
  have bg:q22 m hm 0=q0q m:=by simp [q22]
  simp [q01,ad,bg,q1d,q14,q0q]⟩
 obtain ⟨aj,al,a7⟩:=Metric.isOpen_iff.1 a4 0 am
 have a0:IsOpen {r:(uIv×uIv)×(uIv×uIv) | dist ((K r.1)ᵀ * K r.2) 1<l} :=isOpen_lt (((bi.comp cFs).matrix_transpose.mul (bi.comp cSd)).dist cCt) cCt
 have ak:∃ δ > 0,∀ p q:uIv×uIv,dist p q<δ→dist ((K p)ᵀ * K q) 1<l:=by
  by_contra bh;push Not at bh
  choose pn qn c2 c1 using fun n:ℕ=>bh (1/((n:ℝ)+1)) (by positivity)
  obtain ⟨z,_, φ,bp,ae⟩:=isCompact_univ.isSeqCompact (fun n=>mem_univ (pn n));have bn:Filter.Tendsto (qn∘φ) Filter.atTop (nhds z):=by
    rw [Metric.tendsto_atTop] at ae ⊢;intro ε bd;obtain ⟨bo,b8⟩:=ae (ε/2) (hPs bd);obtain ⟨bl,b3⟩:=exists_nat_gt (2/ε)
    refine ⟨max bo bl,fun n hn => ?_⟩;have cb:=b8 n (lMt (le_max_left _ _) hn);have c5:(2/ε : ℝ)<(φ n:ℝ)+1:=lTr b3 (by
      exact_mod_cast Nat.lt_succ_of_le (lMt (lMt (le_max_right _ _) hn) (bp.id_le n)))
    have ap:1/((φ n:ℝ)+1)<ε/2:=by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have:=(div_lt_iff₀ bd).1 c5;linarith
    calc dist (qn (φ n)) z≤dist (qn (φ n)) (pn (φ n))+dist (pn (φ n)) z :=
          dTR _ _ _
      _=dist (pn (φ n)) (qn (φ n))+dist (pn (φ n)) z:=by rw [dCM]
      _<ε/2+ε/2:=add_lt_add (lTr (c2 (φ n)) ap) cb
      _=ε:=add_halves ε
  have c0:dist ((K z)ᵀ * K z) 1<l:=by rw [y,dist_self];exact aq
  obtain ⟨n,hn⟩:=((ae.prodMk_nhds bn).eventually (a0.mem_nhds c0)).exists;exact not_lt.2 (c1 (φ n)) hn
 obtain ⟨δ,a9,a6⟩:=ak;obtain ⟨M,ai⟩:=exists_nat_gt (max (2/δ) (2*rPi/aj));have b5:0<M:=Nat.pos_of_ne_zero fun h0=>by
  subst h0;linarith [lLL (le_max_left _ _) ai,show (0:ℝ)<2/δ by positivity]
 have ac:(0:ℝ)<(M:ℝ):=Nat.cast_pos.2 b5
 let pt:ℕ→uIv:=fun a =>
  ⟨min 1 ((a:ℝ)/(M:ℝ)),⟨le_min zero_le_one (by positivity),mLL _ _⟩⟩
 have e:∀ a≤M,(pt a:ℝ)=(a:ℝ)/(M:ℝ):=fun a ha =>
  min_eq_right ((div_le_one ac).2 (by exact_mod_cast ha))
 have aa:pt 0=0:=sEx (by simp [e 0 (Nat.zero_le M)])
 have ab:pt M=1:=sEx (by rw [e M le_rfl,div_self ac.ne'];rfl)
 have g:∀ a,a+1≤M→dist (pt a) (pt (a+1))<δ:=fun a ha=>by
  change |(pt a:ℝ) - (pt (a+1):ℝ)| < δ
  rw [e a (by omega),e (a+1) ha,
    show (a:ℝ)/M - ((a+1:ℕ):ℝ)/M = -(1/(M:ℝ)) by push_cast;ring,
    abs_neg,aOP (by positivity),div_lt_iff₀ ac]
  have:=(div_lt_iff₀ a9).1 (lLL (le_max_left _ _) ai);linarith
 let d:ℕ→ℕ→ℕ→ℕ→Cl m:=fun a b a' b' =>
  q1x ((K (pt a,pt b))ᵀ * K (pt a',pt b'))
 have ag:∀ a b,a+1≤M→b+1≤M →q0p (d a b a (b+1)) (d a (b+1) (a+1) (b+1)) =
      q0p (d a b (a+1) b) (d (a+1) b (a+1) (b+1)):=fun a b ha hb=>by
  have aw:∀ p q,((K p)ᵀ * K q)ᵀ * ((K p)ᵀ * K q)=1:=fun p q=>by
    rw [Matrix.transpose_mul,Matrix.transpose_transpose,mAs,← mAs (K p),mul_eq_one_comm.1 (y p),mOM,y q]
  have bm:∀ p q r,((K p)ᵀ * K q)*((K q)ᵀ * K r)=(K p)ᵀ * K r:=fun p q r=>by
    rw [mAs,← mAs (K q),mul_eq_one_comm.1 (y q),mOM]
  rw [a3 _ _ (aw _ _) (aw _ _)
        (a6 _ _ (by simpa [Prod.dist_eq,a9] using g b hb)) (a6 _ _ (by simpa [Prod.dist_eq,a9] using g a ha)),
      a3 _ _ (aw _ _) (aw _ _)
        (a6 _ _ (by simpa [Prod.dist_eq,a9] using g a ha)) (a6 _ _ (by simpa [Prod.dist_eq,a9] using g b hb)),
      bm,bm]
 let c:ℕ→ℕ→Cl m:=fun a k =>
  Nat.rec (q0q m) (fun j bv=>q0p bv (d a j a (j+1))) k
 have a1:∀ a,a+1≤M→∀ k≤M,q0p (c a k) (d a k (a+1) k) =q0p (d a 0 (a+1) 0) (c (a+1) k):=by
  intro a ha k;induction k with
  | zero=>intro _;dsimp [c];rw [q14,q15]
  | succ k ih =>
    intro hk;change q0p (q0p (c a k) _) _=q0p _ (q0p (c (a+1) k) _);rw [q16,ag a k ha hk,← q16,ih (by omega),q16]
 have af:∀ a≤M,c 0 M=c a M:=by
  intro a;induction a with
  | zero=>intro _;rfl
  | succ a ih =>
    intro ha;have bj:=a1 a ha M le_rfl;have c8:d a 0 (a+1) 0=q0q m:=by
      dsimp [d];rw [aa,b2,b2,Matrix.transpose_one,mOM,ad]
    have c3:d a M (a+1) M=q0q m:=by
      dsimp [d];rw [ab,b0,b0,Matrix.transpose_one,mOM,ad]
    rw [c8,c3,q15,q14] at bj;exact (ih (by omega)).trans bj
 have b4:∀ k≤M,c M k=q0q m:=by
  intro k;induction k with
  | zero=>intro _;rfl
  | succ k ih =>
    intro hk;change q0p (c M k) _=q0q m;rw [ih (by omega),q14]
    dsimp [d];rw [ab,b9,b9,Matrix.transpose_one,mOM,ad]
 have b6:∀ k≤M,c 0 k=q22 m hm (2*rPi*((k:ℝ)/M)):=by
  intro k;induction k with
  | zero=>intro _;simp [c,q22]
  | succ k ih =>
    intro hk;change q0p (c 0 k) _=_;rw [ih (by omega)]
    have bw:d 0 k 0 (k+1)=q22 m hm (2*rPi/M):=by
      dsimp [d]
      rw [aa,bc,bc,q04,q03 m hm,e k (by omega),
        e (k+1) hk,
        show -(2*rPi*((k:ℝ)/M))+2*rPi*(((k+1:ℕ):ℝ)/M) =
          2*rPi/M by push_cast;ring]
      have c4:dist (2*rPi/(M:ℝ)) 0<aj:=by
        rw [dist_zero_right,rNA,aOP (by positivity),div_lt_iff₀ ac]
        have:=(div_lt_iff₀ al).1 (lLL (le_max_right _ _) ai);linarith
      have be:=a7 c4;exact q1p (au _ be.1 (q05 m hm _)) (q24 m hm _) be.2
    rw [bw,q23];congr 1;push_cast;ring
 have ah:q22 m hm (2*rPi)=q0q m:=by
  have h1:=(b6 M le_rfl).symm.trans ((af M le_rfl).trans (b4 M le_rfl));rwa [div_self ac.ne',mOn] at h1
 have b1:=cFn ah ∅;have ca:q0p (q0s (⟨0,by omega⟩:Fin m)) (q0s ⟨1,by omega⟩) ∅ = 0:=by
  change q0p (q0r {⟨0,by omega⟩}) (q0r {⟨1,by omega⟩}) ∅ = 0
  rw [q13];have cc:symmDiff ({(⟨0,by omega⟩:Fin m)} : Finset (Fin m)) {⟨1,by omega⟩} ≠ ∅ := by
    intro h
    have bx:(⟨0,by omega⟩:Fin m)=⟨1,by omega⟩:=Finset.mem_singleton.1
      (symmDiff_eq_bot.1 h▸Finset.mem_singleton_self _)
    exact absurd (cAg Fin.val bx) (by norm_num)
  simp [q0r,cc.symm]
 simp only [q22,pAA,pSA,sEM,
  show 2*rPi/2=rPi by ring,Real.cos_pi,Real.sin_pi,ca,q0q] at b1
 norm_num at b1
lemma exists_unimodular_first_col : ∀ {k:ℕ} (hk:1≤k) (v:Fin k→ℤ),(Finset.univ:Finset (Fin k)).gcd (fun i=>(v i).natAbs)=1 →
     ∃ A:Matrix (Fin k) (Fin k) ℤ,(∀ i,A i ⟨0,hk⟩=v i)∧IsUnit A.det
 | 0,hk,_,_=>(Nat.not_succ_le_zero 0 hk).elim
 | 1,_,v,hg=>by
   have al:(v 0).natAbs=1:=by simpa using hg
   refine ⟨Matrix.of fun _ _=>v 0,fun i=>by rw [Subsingleton.elim i 0];rfl, ?_⟩
   rw [Matrix.det_fin_one];rcases Int.natAbs_eq (v 0) with h | h <;> rw [al] at h <;> simp [h]
 | k+2,_,v,hg=>by
   let y:Fin (k+1)→ℤ:=fun i=>v i.castSucc;let d:ℕ:=(Finset.univ:Finset (Fin (k+1))).gcd (fun i=>(y i).natAbs);let b:ℤ:=v (Fin.last (k+1))
   have x:Nat.gcd d b.natAbs=1:=by
     have n:(Finset.univ:Finset (Fin (k+2))).gcd (fun i=>(v i).natAbs) =Nat.gcd b.natAbs d :=Nat.dvd_antisymm (Nat.dvd_gcd
          (Finset.gcd_dvd (f:=fun i:Fin (k+2)=>(v i).natAbs) (fMu _)) (Finset.dvd_gcd fun i _ =>Finset.gcd_dvd (f:=fun l:Fin (k+2)=>(v l).natAbs) (fMu i.castSucc)))
        (Finset.dvd_gcd fun i _=>Fin.lastCases (Nat.gcd_dvd_left _ _) (fun j=>Nat.dvd_trans (Nat.gcd_dvd_right _ _)
            (Finset.gcd_dvd (f:=fun l:Fin (k+1)=>(y l).natAbs) (fMu j))) i)
     rw [Nat.gcd_comm,← n,hg]
   by_cases a7:d=0
   · have ab:∀ i:Fin (k+1),y i=0:=fun i =>
       Int.natAbs_eq_zero.1 (zero_dvd_iff.1 (a7▸Finset.gcd_dvd (f:=fun l:Fin (k+1)=>(y l).natAbs) (fMu i)))
     have am:b.natAbs=1:=by simpa [a7] using x
     let σ : Equiv.Perm (Fin (k+2)):=Equiv.swap 0 (Fin.last (k+1))
     let D:Matrix (Fin (k+2)) (Fin (k+2)) ℤ :=
       Matrix.diagonal fun i=>if i=Fin.last (k+1) then b else 1
     refine ⟨D.submatrix id σ,fun i => ?_, ?_⟩
     · change D i (σ 0)=v i;simp only [σ,Equiv.swap_apply_left,D,Matrix.diagonal_apply];refine Fin.lastCases (by
        simp [b]) (fun l=>by
        rw [if_neg (Fin.castSucc_ne_last l)];exact (ab l).symm) i
     · have hD:IsUnit D.det:=by
        rw [Matrix.det_diagonal,Finset.prod_eq_single (Fin.last (k+1)) (fun i _ hi=>if_neg hi) (fun h=>(h (fMu _)).elim),if_pos rfl]
        rcases Int.natAbs_eq b with hb | hb <;> rw [am] at hb <;> simp [hb]
       have a9:(D.submatrix id σ).det=(Equiv.Perm.sign σ : ℤ)*D.det:=by
        rw [← Matrix.det_transpose,Matrix.transpose_submatrix,Matrix.det_permute,Matrix.det_transpose];simp
       rw [a9];exact (Equiv.Perm.sign σ).isUnit.mul hD
   · let w:Fin (k+1)→ℤ:=fun i=>y i/(d:ℤ)
     have ah:∀ i,y i=(d:ℤ)*w i:=fun i =>(Int.mul_ediv_cancel' (Int.ofNat_dvd_left.2 (Finset.gcd_dvd (f:=fun l:Fin (k+1)=>(y l).natAbs) (fMu i)))).symm
     have an:(Finset.univ:Finset (Fin (k+1))).gcd (fun i=>(w i).natAbs)=1:=by
       set g:=(Finset.univ:Finset (Fin (k+1))).gcd (fun i=>(w i).natAbs);have ao:d*g ∣ d:=Finset.dvd_gcd fun i _=>by
        rw [show (y i).natAbs=d*(w i).natAbs by
          rw [ah i,Int.natAbs_mul,Int.natAbs_natCast]]
        exact Nat.mul_dvd_mul_left d (Finset.gcd_dvd (fMu i))
       exact Nat.eq_one_of_dvd_one
        (Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero a7) (by simpa using ao))
     obtain ⟨B,ak,a4⟩:=exists_unimodular_first_col (Nat.succ_pos k) w an;let p:ℤ:=Int.gcdA (d:ℤ) b;let q:ℤ:=Int.gcdB (d:ℤ) b
     have z:(1:ℤ)=(d:ℤ)*p+b*q:=by
       have h:=Int.gcd_eq_gcd_ab (d:ℤ) b;have aa:Int.gcd (d:ℤ) b=1:=by simpa [Int.gcd] using x
       simpa [aa,p,q] using h
     let Bext:Matrix (Fin (k+2)) (Fin (k+2)) ℤ:=fun i j =>
       Fin.lastCases (Fin.lastCases 1 (fun _=>0) j) (fun m=>Fin.lastCases 0 (fun j'=>B m j') j) i
     let C:Matrix (Fin (k+2)) (Fin (k+2)) ℤ:=fun i j =>
       if i=0∧j=0 then (d:ℤ)
       else if i=0∧j=Fin.last (k+1) then -q
       else if i=Fin.last (k+1)∧j=0 then b
       else if i=Fin.last (k+1)∧j=Fin.last (k+1) then p
       else if i=j then 1 else 0
     refine ⟨Bext*C,fun i => ?_, ?_⟩
     · have a:(0:Fin (k+2))≠Fin.last (k+1) :=
        fun h=>absurd (cAg Fin.val h) (by simp)
       have t:(0:Fin (k+2))=(0:Fin (k+1)).castSucc:=rfl;have af:Bext (Fin.last (k+1)) 0=0:=by
        dsimp only [Bext];rw [Fin.lastCases_last,t,Fin.lastCases_castSucc]
       have ae:Bext (Fin.last (k+1)) (Fin.last (k+1))=1:=by
        dsimp only [Bext];rw [Fin.lastCases_last,Fin.lastCases_last]
       have ac:∀ m:Fin (k+1),Bext m.castSucc 0=w m:=fun m=>by
        dsimp only [Bext];rw [Fin.lastCases_castSucc,t,Fin.lastCases_castSucc];exact ak m
       have ai:∀ m:Fin (k+1),Bext m.castSucc (Fin.last (k+1))=0:=fun m=>by
        dsimp only [Bext];rw [Fin.lastCases_castSucc,Fin.lastCases_last]
       change (Bext*C) i 0=v i
       rw [mMA,Fintype.sum_eq_add 0 (Fin.last (k+1)) a
        (fun l ⟨hl0,hll⟩=>by simp [C,hl0,hll])]
       have ad:C 0 0=(d:ℤ):=by simp [C]
       have ag:C (Fin.last (k+1)) 0=b:=by simp [C,a.symm]
       rw [ad,ag];refine Fin.lastCases (by rw [af,ae];simp [b]) (fun m => ?_) i
       rw [ac,ai,mul_comm,zMl,aZe];exact (ah m).symm
     · rw [Matrix.det_mul];have a6:Bext.det=B.det:=by
        let Bblk:Matrix (Fin (k+1) ⊕ Fin 1) (Fin (k+1) ⊕ Fin 1) ℤ :=
          Matrix.fromBlocks B 0 0 1
        have hl:finSumFinEquiv.symm (Fin.last (k+1))=(Sum.inr 0:Fin (k+1) ⊕ Fin 1) :=
          finSumFinEquiv.injective (fEx (by simp [Fin.last]))
        have hc:∀ r:Fin (k+1),finSumFinEquiv.symm r.castSucc=(Sum.inl r:Fin (k+1) ⊕ Fin 1) :=
          fun r=>finSumFinEquiv.injective (fEx (by simp))
        have a8:Bext=Bblk.submatrix finSumFinEquiv.symm finSumFinEquiv.symm:=by
          ext i j;refine Fin.lastCases ?_ (fun m => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j <;> simp [Bext,Bblk,hl,hc]
        rw [a8,Matrix.det_submatrix_equiv_self,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,mOn]
       let s:Matrix (Fin (k+2)) (Fin (k+2)) ℤ:=fun i j =>
        if i=0∧j=0 then p
        else if i=0∧j=Fin.last (k+1) then q
        else if i=Fin.last (k+1)∧j=0 then -b
        else if i=Fin.last (k+1)∧j=Fin.last (k+1) then (d:ℤ)
        else if i=j then 1 else 0
       have a0:C*s=1:=by
        have a:(0:Fin (k+2))≠Fin.last (k+1) :=
          fun h=>absurd (cAg Fin.val h) (by simp)
        ext i j;rw [mMA,Matrix.one_apply];by_cases a3:i=0
        · subst a3
          rw [Fintype.sum_eq_add 0 (Fin.last (k+1)) a
            (fun l ⟨hl0,hll⟩=>by simp [C,hl0,hll,Ne.symm hl0])]
          by_cases e:j=0
          · subst e;simp [C,s,a,a.symm];linarith [z]
          · by_cases c:j=Fin.last (k+1)
            · subst c;simp [C,s,a,a.symm];ring
            · have a5:(0:Fin (k+2))≠j:=Ne.symm e;have a1:Fin.last (k+1)≠j:=Ne.symm c;simp [C,s,e,c,a5,a1,a,a.symm]
        · by_cases a2:i=Fin.last (k+1)
          · subst a2
            rw [Fintype.sum_eq_add 0 (Fin.last (k+1)) a
              (fun l ⟨hl0,hll⟩=>by simp [C,hl0,hll,Ne.symm hll])]
            by_cases e:j=0
            · subst e;simp [C,s,a,a.symm];ring
            · by_cases c:j=Fin.last (k+1)
              · subst c;simp [C,s,a,a.symm];linarith [z]
              · have a5:(0:Fin (k+2))≠j:=Ne.symm e;have a1:Fin.last (k+1)≠j:=Ne.symm c;simp [C,s,e,c,a5,a1,a,a.symm]
          · rw [fSs i (fun l _ ap=>by simp [C,a3,a2,Ne.symm ap])
              (fun h=>(h (fMu _)).elim)]
            simp [C,s,a3,a2]
       have aj:IsUnit C.det:=by
        have:=cAg Matrix.det a0;rw [Matrix.det_mul,Matrix.det_one] at this;exact IsUnit.of_mul_eq_one _ this
       rw [a6];exact a4.mul aj
lemma q25 {V:Type*} [NACG V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (m:0<Module.finrank ℝ V) (T:V→ₗ[ℝ]V)
  (r:∀ x y:V,@inner ℝ V _ (T x) y=@inner ℝ V _ x (T y)) :
  ∃ (b:ℝ) (u:V), ‖u‖ = 1∧T u=b•u:=by
 have:Nontrivial V:=Module.nontrivial_of_finrank_pos m;obtain ⟨d,e⟩:=exists_ne (0:V);have g : ‖d‖⁻¹ • d∈Metric.sphere (0:V) 1:=by
  simp [norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.2 e)]
 have h:Continuous (fun x:V=>@inner ℝ V _ (T x) x) :=T.continuous_of_finiteDimensional.inner cId
 obtain ⟨u,hu,p⟩:=(isCompact_sphere (0:V) 1).exists_isMaxOn ⟨_,g⟩ h.continuousOn;have f : ‖u‖ = 1:=by simpa using hu
 let b:ℝ:=@inner ℝ V _ (T u) u;refine ⟨b,u,f, ?_⟩;let w:V:=T u - b•u;have l:@inner ℝ V _ w u=0:=by
  rw [show w=T u - b•u from rfl,inner_sub_left,iSL,iSN,f];simp [b]
 suffices hw0:w=0 from sub_eq_zero.1 hw0;by_contra q;have a:∀ t:ℝ, ‖u+t•w‖ ^ 2=1+t^2 * ‖w‖ ^ 2:=fun t=>by
  rw [← iSN,inner_add_left,inner_add_right,inner_add_right,iSL,iSR,iSL,iSR,real_inner_comm w u,l,iSN,f,iSN];ring
 have n:∀ t:ℝ,@inner ℝ V _ (T (u+t•w)) (u+t•w) - b * ‖u+t•w‖ ^ 2 =
   2*t * ‖w‖ ^ 2+t^2*(@inner ℝ V _ (T w) w - b * ‖w‖ ^ 2):=fun t=>by
  have a0:@inner ℝ V _ (T u) w = ‖w‖ ^ 2:=by
   rw [show T u=w+b•u by simp [w],inner_add_left,iSL,
     real_inner_comm w u,l,iSN];ring
  rw [mAd,mSm,inner_add_left,inner_add_right,inner_add_right,iSL,iSR,iSL,iSR,r w u,real_inner_comm (T u) w,a0,a];dsimp only [b];ring
 let C:ℝ := |@inner ℝ V _ (T w) w - b * ‖w‖ ^ 2| + 1;let t:ℝ := ‖w‖ ^ 2/C;have j:0 < ‖w‖ ^ 2:=sq_pos_of_ne_zero (norm_ne_zero_iff.2 q)
 have ht:0<t:=dPs j (by positivity)
 have a3:0<@inner ℝ V _ (T (u+t•w)) (u+t•w) - b * ‖u+t•w‖ ^ 2:=by
  rw [n t];have a2 : -C≤@inner ℝ V _ (T w) w - b * ‖w‖ ^ 2:=by
   have:=neg_abs_le (@inner ℝ V _ (T w) w - b * ‖w‖ ^ 2);dsimp [C];linarith
  have h1:=mLN a2 (sNN t);have a1:t*C = ‖w‖ ^ 2:=div_mul_cancel₀ _ (by positivity)
  have h2:2*t * ‖w‖ ^ 2+t^2*(-C)=t * ‖w‖ ^ 2:=by
   calc 2*t * ‖w‖ ^ 2+t^2*(-C)=2*t * ‖w‖ ^ 2 - t*(t*C):=by ring
     _=t * ‖w‖ ^ 2:=by rw [a1];ring
  linarith [mPs ht j]
 have c : ‖u+t•w‖ ≠ 0:=fun h0=>by
  have:=a t;rw [h0] at this;nlinarith [sNN (t * ‖w‖)]
 let z:V := ‖u+t•w‖⁻¹ • (u+t•w);have hz:z∈Metric.sphere (0:V) 1:=by
  rw [mem_sphere_zero_iff_norm,nSM,rNA,abs_inv,abs_norm,inv_mul_cancel₀ c]
 have k:@inner ℝ V _ (T z) z≤b:=p hz;have s:@inner ℝ V _ (T z) z = ‖u+t•w‖⁻¹ ^ 2*@inner ℝ V _ (T (u+t•w)) (u+t•w):=by
  dsimp only [z];rw [mSm,iSL,iSR];ring
 rw [s] at k;have:=mLN k (sNN ‖u+t•w‖);rw [← mul_assoc,← mul_pow,mul_inv_cancel₀ c,one_pow,oMl,mul_comm] at this;linarith
lemma q26 : ∀ (d:ℕ) {U:Type*} [NACG U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U],Module.finrank ℝ U=d → ∀ K:U→ₗ[ℝ]U,(∀ a,K (K a) = -a) →
      (∀ a b,@inner ℝ U _ (K a) b = -@inner ℝ U _ a (K b))→Even d:=by
 intro d;induction d using Nat.strong_induction_on with
 | h d ihd =>
   intro U _ _ _ hd K f e;by_cases a5:d=0
   · subst a5;exact Even.zero
   · have l:0<Module.finrank ℝ U:=by omega
     have:Nontrivial U:=Module.nontrivial_of_finrank_pos l;obtain ⟨j,k⟩:=exists_ne (0:U);let a:U := ‖j‖⁻¹ • j
     have p : ‖a‖ = 1:=by simp [a,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.2 k)]
     have a1:@inner ℝ U _ a (K a)=0:=by
      have n:=e a a;have x:@inner ℝ U _ (K a) a=@inner ℝ U _ a (K a):=real_inner_comm a (K a);linarith
     have r : ‖K a‖ = 1:=by
      have:@inner ℝ U _ (K a) (K a)=1:=by
        rw [e,f,inner_neg_right,neg_neg,iSN,p];norm_num
      exact (sq_eq_one_iff.1 (iSN (K a)▸this)).resolve_right
        (by linarith [nNn (K a)])
     let L:Submodule ℝ U:=Submodule.span ℝ {a,K a};have a3:Module.finrank ℝ L=2:=by
      have a4:LinearIndependent ℝ ![a,K a]:=by
        rw [fLI];intro g hg;have h0:g 0=0:=by
          have h:=cAg (fun z=>@inner ℝ U _ z a) hg
          simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,inner_add_left,iSL,real_inner_comm a (K a),a1,
           iSN,p,inner_zero_left] at h
          linarith
        have n:g 1=0:=by
          have h:=cAg (fun z=>@inner ℝ U _ z (K a)) hg
          simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,h0,zSm,zAd,iSL,iSN,r,inner_zero_left] at h;linarith
        intro i;fin_cases i <;> assumption
      have hr:range ![a,K a]={a,K a}:=by
        simp [Matrix.range_cons,Matrix.range_empty,pair_comm]
      change Module.finrank ℝ (Submodule.span ℝ {a,K a})=2;rw [← hr,finrank_span_eq_card a4,Fintype.card_fin]
     have a2:∀ z∈L,K z∈L:=fun z hz=>by
      induction hz using Submodule.span_induction with
      | mem y s =>
        rcases mem_insert_iff.1 s with rfl | s
        · exact sSb (by simp)
        · rw [mem_singleton_iff.1 s,f];exact Submodule.neg_mem _ (sSb (by simp))
      | zero=>simp
      | add _ _ _ _ n x=>rw [mAd];exact Submodule.add_mem _ n x
      | smul c _ _ n=>rw [mSm];exact sSM _ c n
     have a0:∀ z∈Lᗮ,K z∈Lᗮ := fun z hz=>by
      intro y s;have n:@inner ℝ U _ (K y) z = -@inner ℝ U _ y (K z):=e y z;have x:@inner ℝ U _ (K y) z=0:=hz (K y) (a2 y s);linarith
     have m:Module.finrank ℝ (Lᗮ : Submodule ℝ U)=d - 2:=by
      have:=Submodule.finrank_add_finrank_orthogonal L;omega
     have a6:2≤d:=by have:=Submodule.finrank_le L;omega
     rcases ihd (d - 2) (by omega) m (K.restrict a0)
      (fun z=>sEx (f z.1)) (fun q t=>e q.1 t.1) with ⟨c,hc⟩
     exact ⟨c+1,by omega⟩
lemma finrank_comm_skew_le : ∀ (m:ℕ) {V:Type*} [NACG V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],Module.finrank ℝ V=m →
     ∀ S:Submodule ℝ (V→ₗ[ℝ]V),(∀ A∈S,∀ x y:V,@inner ℝ V _ (A x) y = -@inner ℝ V _ x (A y)) →(∀ A∈S,∀ B∈S,A.comp B=B.comp A) →
       Module.finrank ℝ S≤m/2:=by
 intro m;induction m using Nat.strong_induction_on with
 | h m ih =>
   intro V _ _ _ cf S l n;by_cases hS:S = ⊥
   · subst hS;simp
   · obtain ⟨A,a8,be⟩:∃ A∈S,A≠0:=by
       by_contra ab;push Not at ab;exact hS ((Submodule.eq_bot_iff S).2 ab)
     let Q:V→ₗ[ℝ]V:=-(A.comp A);have am:∀ x y:V,@inner ℝ V _ (Q x) y=@inner ℝ V _ x (Q y):=fun x y=>by
       dsimp [Q];rw [inner_neg_left,inner_neg_right,l A a8,l A a8,neg_neg]
     have af:∀ x:V,@inner ℝ V _ (Q x) x = ‖A x‖ ^ 2:=fun x=>by
       dsimp [Q];rw [inner_neg_left,l A a8,neg_neg,iSN]
     obtain ⟨x₀,b0⟩:∃ x:V,A x≠0:=by
       by_contra ab;push Not at ab;exact be (LinearMap.ext ab)
     obtain ⟨s,aw,u,aj,az⟩:∃ s:ℝ,0<s∧∃ u:V, ‖u‖ = 1∧Q u=s•u:=by
       let W:Submodule ℝ V:=(LinearMap.ker Q)ᗮ;have bx:∀ w∈W,Q w∈W:=fun w hw=>by
        intro k (hk:Q k=0);rw [← am k w,hk,inner_zero_left]
       have ba:0<Module.finrank ℝ W:=by
        have bk:x₀∉LinearMap.ker Q:=fun hk=>by
          have:=af x₀;rw [show Q x₀=0 from hk,inner_zero_left] at this;exact b0 (norm_eq_zero.1 (sq_eq_zero_iff.1 this.symm))
        have bf:W ≠ ⊥ := fun hb=>bk (by
          have h1:=Submodule.orthogonal_orthogonal (LinearMap.ker Q);have h2:Wᗮ = ⊤ := by simp [hb]
          change (LinearMap.ker Q)ᗮᗮ = _ at h1;rw [show (LinearMap.ker Q)ᗮ = W from rfl,h2] at h1;exact h1▸Submodule.mem_top)
        exact Module.finrank_pos_iff.2 (Submodule.nontrivial_iff_ne_bot.2 bf)
       obtain ⟨s,u,aj,az⟩:=q25 ba (Q.restrict bx) (fun a b=>am a.1 b.1);have ax:Q u.1=s•u.1:=cAg Subtype.val az;have b8:u.1≠0:=fun h=>by
        have : ‖u‖ = 0:=by change ‖u.1‖ = 0;rw [h,nZr]
        linarith
       have au:Q u.1≠0:=fun hk=>b8 <| by
        have hm:u.1∈LinearMap.ker Q ⊓ W:=⟨hk,u.2⟩;rwa [Submodule.inf_orthogonal_eq_bot,Submodule.mem_bot] at hm
       have ah:0<s:=by
        have h1:=af u.1;rw [ax,iSL,iSN,show ‖u.1‖ = 1 from aj] at h1;have bv:A u.1≠0:=fun h0=>au (by simp [Q,h0])
        nlinarith [sq_pos_of_ne_zero (norm_ne_zero_iff.2 bv)]
       exact ⟨s,ah,u.1,aj,ax⟩
     let r:ℝ:=Real.sqrt s;have hr:0<r:=Real.sqrt_pos.2 aw;have bg:r^2=s:=Real.sq_sqrt aw.le;let E:Submodule ℝ V:=LinearMap.ker (Q - s•LinearMap.id)
     have t:u∈E:=LinearMap.mem_ker.2 (sub_eq_zero.2 az);have bb:∀ B∈S,∀ x∈E,B x∈E:=fun B a6 x hx=>by
       have b3:Q x=s•x:=sub_eq_zero.1 (LinearMap.mem_ker.1 hx);have hc:Q (B x)=B (Q x):=by
        have bl:∀ z,A (B z)=B (A z):=lCF (n A a8 B a6);change -(A (A (B x)))=B (-(A (A x)));rw [mNg,bl x,bl (A x)]
       exact LinearMap.mem_ker.2 (by simp [hc,b3])
     let J:E→ₗ[ℝ]E:=(r⁻¹ • A).restrict fun x hx =>
       sSM E r⁻¹ (bb A a8 x hx)
     have ag:∀ x:E,J (J x) = -x:=fun x=>by
       apply sEx;have b3 : -(A (A x.1))=s•x.1:=sub_eq_zero.1 (LinearMap.mem_ker.1 x.2);have bp:A (A x.1)=(-s)•x.1:=by
        have:=cAg Neg.neg b3;simpa [neg_smul] using this
       change r⁻¹ • A (r⁻¹ • A x.1) = -x.1;rw [mSm,smul_smul,bp,smul_smul,show r⁻¹ * r⁻¹ * -s = -1 by
        rw [← bg];have:=hr.ne';field_simp,neg_one_smul]
     have a4:∀ x y:E,@inner ℝ E _ (J x) y = -@inner ℝ E _ x (J y):=fun x y=>by
       change @inner ℝ V _ (r⁻¹ • A x.1) y.1 = -@inner ℝ V _ x.1 (r⁻¹ • A y.1);rw [iSL,iSR,l A a8,mul_neg]
     have b6:0<Module.finrank ℝ E:=Module.finrank_pos_iff.2
       ⟨⟨⟨u,t⟩,0,fun h=>by have:=cAg (fun z:E => ‖z.1‖) h;simp [aj] at this⟩⟩
     let BE:(B:V→ₗ[ℝ]V)→B∈S→(E→ₗ[ℝ]E):=fun B hB=>B.restrict (bb B hB);by_cases a5:∀ B (hB:B∈S),∃ c:ℝ,BE B hB=c•J
     · let v:V:=(J ⟨u,t⟩).1;have c3:@inner ℝ V _ u v=0:=by
        have h1:=a4 ⟨u,t⟩ ⟨u,t⟩;change @inner ℝ V _ v u = -@inner ℝ V _ u v at h1;have h2:@inner ℝ V _ v u=@inner ℝ V _ u v:=real_inner_comm u v
        linarith
       have bi : ‖v‖ = 1:=by
        have:@inner ℝ V _ v v=1:=by
          change @inner ℝ E _ (J ⟨u,t⟩) (J ⟨u,t⟩)=1;rw [a4,ag,inner_neg_right,neg_neg];change @inner ℝ V _ u u=1;rw [iSN,aj];norm_num
        exact (sq_eq_one_iff.1 (iSN v▸this)).resolve_right
          (by linarith [nNn v])
       let P:Submodule ℝ V:=Submodule.span ℝ {u,v};have ca:Module.finrank ℝ P=2:=by
        have cc:LinearIndependent ℝ ![u,v]:=by
          rw [fLI];intro g hg;have h0:g 0=0:=by
            have h:=cAg (fun z=>@inner ℝ V _ z u) hg
            simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,inner_add_left,iSL,real_inner_comm u v,c3,
              iSN,aj,inner_zero_left] at h
            linarith
          have h1:g 1=0:=by
            have h:=cAg (fun z=>@inner ℝ V _ z v) hg
            simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,h0,zSm,zAd,iSL,iSN,bi,inner_zero_left] at h;linarith
          intro i;fin_cases i <;> assumption
        have bc:range ![u,v]={u,v}:=by
          simp [Matrix.range_cons,Matrix.range_empty,pair_comm]
        change Module.finrank ℝ (Submodule.span ℝ {u,v})=2;rw [← bc,finrank_span_eq_card cc,Fintype.card_fin]
       let φ : S→ₗ[ℝ]ℝ :=
        {
          toFun:=fun B=>@inner ℝ V _ (B.1 u) v
          map_add':=fun _ _=>by simp [inner_add_left]
          map_smul':=fun _ _=>by simp [real_inner_smul_left] }
       have a9:∀ B:S,BE B.1 B.2=φ B•J:=fun B=>by
        obtain ⟨c,hc⟩:=a5 B.1 B.2;have c2:B.1 u=c•v:=cAg Subtype.val (lCF hc ⟨u,t⟩);have bs : φ B=c:=by
          dsimp [φ];rw [c2,iSL,iSN,bi];ring
        rw [bs,hc]
       have c8:∀ B:S,∀ p∈P,B.1 p∈P:=fun B p hp=>by
        induction hp using Submodule.span_induction with
        | mem z hz =>
          rcases mem_insert_iff.1 hz with b2 | hz
          · rw [b2];have:B.1 u=φ B•v :=cAg Subtype.val (lCF (a9 B) ⟨u,t⟩);rw [this];exact sSM _ _ (sSb (by simp))
          · rw [mem_singleton_iff.1 hz];have h:=cAg Subtype.val (lCF (a9 B) (J ⟨u,t⟩));change B.1 v=(φ B•J (J ⟨u,t⟩)).1 at h;rw [ag] at h
            have:B.1 v = -(φ B)•u:=by simpa [neg_smul] using h
            rw [this];exact sSM _ _ (sSb (by simp))
        | zero=>simp
        | add _ _ _ _ h1 h2=>rw [mAd];exact Submodule.add_mem _ h1 h2
        | smul c _ _ h1=>rw [mSm];exact sSM _ c h1
       have ao:∀ B:S,∀ w∈Pᗮ,B.1 w∈Pᗮ := fun B w hw=>by
        intro p hp;have h1:@inner ℝ V _ (B.1 p) w = -@inner ℝ V _ p (B.1 w):=l B.1 B.2 p w;have h2:@inner ℝ V _ (B.1 p) w=0:=hw (B.1 p) (c8 B p hp)
        linarith
       let bj:LinearMap.ker φ→ₗ[ℝ](Pᗮ →ₗ[ℝ] Pᗮ) :=
        {
          toFun:=fun B=>B.1.1.restrict (ao B.1)
          map_add':=fun _ _=>rfl
          map_smul':=fun _ _=>rfl }
       have ai:Injective bj:=by
        rw [injective_iff_map_eq_zero];intro B c4;have av : φ B.1=0:=B.2;have c5:∀ p∈P,B.1.1 p=0:=fun p hp=>by
          induction hp using Submodule.span_induction with
          | mem z hz =>
            rcases mem_insert_iff.1 hz with b2 | hz
            · rw [b2];have h:=cAg Subtype.val (lCF (a9 B.1) ⟨u,t⟩);change B.1.1 u=(φ B.1•J ⟨u,t⟩).1 at h;rw [h,av,zSm];rfl
            · rw [mem_singleton_iff.1 hz];have h:=cAg Subtype.val (lCF (a9 B.1) (J ⟨u,t⟩));change B.1.1 v=(φ B.1•J (J ⟨u,t⟩)).1 at h;rw [h,av,zSm];rfl
          | zero=>exact mZr _
          | add _ _ _ _ h1 h2=>simp [h1,h2]
          | smul c _ _ h1=>simp [h1]
        have c7:∀ w∈Pᗮ,B.1.1 w=0:=fun w hw =>cAg Subtype.val (lCF c4 ⟨w,hw⟩);apply sEx;apply sEx;ext x;have bu:x∈P ⊔ Pᗮ := by
          rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection];trivial
        obtain ⟨p,hp,w,hw,rfl⟩:=Submodule.mem_sup.1 bu;simp [c5 p hp,c7 w hw]
       have b5:Module.finrank ℝ (Pᗮ : Submodule ℝ V)=m - 2:=by
        have:=Submodule.finrank_add_finrank_orthogonal P;omega
       have ce:2≤m:=by have:=Submodule.finrank_le P;omega
       have bq:Module.finrank ℝ (LinearMap.range bj)≤(m - 2)/2 :=
        ih (m - 2) (by omega) b5 _
          (by rintro _ ⟨B,rfl⟩ a b;exact l B.1.1 B.1.2 a.1 b.1) (by
              rintro _ ⟨a3,rfl⟩ _ ⟨a1,rfl⟩;ext x;exact lCF (n a3.1.1 a3.1.2 a1.1.1 a1.1.2) x.1)
       rw [LinearMap.finrank_range_of_inj ai] at bq;have bz:=lRK φ
       have bc:Module.finrank ℝ (LinearMap.range φ)≤1 :=
        (Submodule.finrank_le _).trans (by simp)
       omega
     · push Not at a5
       obtain ⟨d,j,an⟩:=a5;let H:E→ₗ[ℝ]E:=-(J.comp (BE d j));have br:H.comp J=J.comp H:=by
        ext x;change -(r⁻¹ • A (d (r⁻¹ • A x.1)))=r⁻¹ • A (-(r⁻¹ • A (d x.1)));have hc:∀ z,A (d z)=d (A z):=lCF (n A a8 d j)
        simp only [mSm,mNg,smul_neg,hc]
       have b1:∀ x y:E,@inner ℝ E _ (H x) y=@inner ℝ E _ x (H y):=fun x y=>by
        have h1:@inner ℝ E _ (H x) y = -@inner ℝ E _ (J (BE d j x)) y:=inner_neg_left _ _
        have h2:@inner ℝ E _ x (H y) = -@inner ℝ E _ x (J (BE d j y)):=inner_neg_right _ _;rw [h1,h2,a4 (BE d j x) y,neg_neg]
        have h3:@inner ℝ V _ (d x.1) (J y).1 = -@inner ℝ V _ x.1 (d (J y).1) :=l d j x.1 (J y).1
        change @inner ℝ V _ (d x.1) (J y).1 = -@inner ℝ V _ x.1 (J (BE d j y)).1;rw [h3];congr 1;apply cAg (@inner ℝ V _ x.1)
        change d (r⁻¹ • A y.1)=r⁻¹ • A (d y.1);have hc:d (A y.1)=A (d y.1):=lCF (n d j A a8) y.1;rw [mSm,hc]
       obtain ⟨μ,a7,bm,ap⟩:=q25 b6 H b1;let a2:Submodule ℝ E:=LinearMap.ker (H - μ•LinearMap.id);let e:Submodule ℝ V:=a2.map E.subtype
       have ar:a7.1∈e:=⟨a7,LinearMap.mem_ker.2 (sub_eq_zero.2 ap),rfl⟩
       have b4:0<Module.finrank ℝ e:=Module.finrank_pos_iff.2
        ⟨⟨⟨a7.1,ar⟩,0,fun h=>by
          have h0:a7.1=0:=cAg Subtype.val h;have : ‖a7‖ = 0:=by change ‖a7.1‖ = 0;rw [h0,nZr]
          linarith⟩⟩
       have ak:Module.finrank ℝ e<m:=by
        by_contra cg
        have b9:e = ⊤ := Submodule.eq_top_of_finrank_eq
          (le_antisymm (Submodule.finrank_le e) (by omega))
        apply an μ;apply LinearMap.ext;intro x;obtain ⟨y,hy,cb⟩:x.1∈e:=b9.symm▸Submodule.mem_top;have c6:y=x:=sEx cb;subst c6
        have h1:J (H y)=J (μ•y):=cAg J (sub_eq_zero.1 (LinearMap.mem_ker.1 hy));have h2:J (H y)=BE d j y:=by
          change J (-(J (BE d j y)))=_;rw [mNg,ag,neg_neg]
        rw [h2,mSm] at h1;exact h1
       have aq:∀ x∈a2,J x∈a2:=fun x hx=>by
        have ay:H x=μ•x:=sub_eq_zero.1 (LinearMap.mem_ker.1 hx);have h1:H (J x)=J (H x):=lCF br x
        exact LinearMap.mem_ker.2 (sub_eq_zero.2 (by rw [h1,ay,mSm];rfl))
       have ac:Even (Module.finrank ℝ e):=by
        have al:Module.finrank ℝ e=Module.finrank ℝ a2:=by
          have bh:Injective (E.subtype.comp a2.subtype) :=fun a b hab=>sEx (sEx hab)
          have h:=LinearMap.finrank_range_of_inj (f:=E.subtype.comp a2.subtype) bh
          rwa [show LinearMap.range (E.subtype.comp a2.subtype)=e by ext z;simp [e]] at h
        rw [al];exact q26 (U:=a2) _ rfl (J.restrict aq) (fun a=>sEx (ag a.1)) (fun a b=>a4 a.1 b.1)
       have ae:∀ B∈S,∀ z∈e,B z∈e:=by
        rintro B a6 _ ⟨x,hx,rfl⟩;have ay:H x=μ•x:=sub_eq_zero.1 (LinearMap.mem_ker.1 hx);have c9:H (BE B a6 x)=BE B a6 (H x):=by
          apply sEx;change -(r⁻¹ • A (d (B x.1)))=B (-(r⁻¹ • A (d x.1)));have bw:∀ z,d (B z)=B (d z):=lCF (n d j B a6)
          have c0:∀ z,A (B z)=B (A z):=lCF (n A a8 B a6);rw [mNg,mSm,bw,c0]
        exact ⟨BE B a6 x,LinearMap.mem_ker.2 (by simp [c9,ay]),rfl⟩
       have as:∀ B∈S,∀ z∈eᗮ,B z∈eᗮ := fun B a6 z hz=>by
        intro y hy;have h1:@inner ℝ V _ (B y) z = -@inner ℝ V _ y (B z):=l B a6 y z;have h2:@inner ℝ V _ (B y) z=0:=hz (B y) (ae B a6 y hy);linarith
       let a0:S→ₗ[ℝ](e→ₗ[ℝ]e) :=
        {
          toFun:=fun B=>B.1.restrict (ae B.1 B.2),
          map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl }
       let ad:S→ₗ[ℝ](eᗮ →ₗ[ℝ] eᗮ) :=
        {
          toFun:=fun B=>B.1.restrict (as B.1 B.2),
          map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl }
       let aa:=Module.finrank ℝ e;have b7:Module.finrank ℝ (eᗮ : Submodule ℝ V)=m - aa:=by
        have:=Submodule.finrank_add_finrank_orthogonal e;omega
       have c1:Module.finrank ℝ (LinearMap.range a0)≤aa/2 :=
        ih aa ak rfl _ (by rintro _ ⟨B,rfl⟩ a b;exact l B.1 B.2 a.1 b.1)
          (by
              rintro _ ⟨a3,rfl⟩ _ ⟨a1,rfl⟩;ext a;exact lCF (n a3.1 a3.2 a1.1 a1.2) a.1)
       have bn:Module.finrank ℝ (LinearMap.range ad)≤(m - aa)/2 :=
        ih (m - aa) (by omega) b7 _ (by rintro _ ⟨B,rfl⟩ a b;exact l B.1 B.2 a.1 b.1)
          (by
              rintro _ ⟨a3,rfl⟩ _ ⟨a1,rfl⟩;ext a;exact lCF (n a3.1 a3.2 a1.1 a1.2) a.1)
       have bo:Injective (a0.rangeRestrict.prod ad.rangeRestrict):=by
        rw [injective_iff_map_eq_zero];intro B hB;apply sEx;ext z;have bt:z∈e ⊔ eᗮ := by
          rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection];trivial
        obtain ⟨y,hy,w,hw,rfl⟩:=Submodule.mem_sup.1 bt;have h1:B.1 y=0:=cAg Subtype.val (lCF (cAg Subtype.val (cAg Prod.fst hB)) ⟨y,hy⟩)
        have h2:B.1 w=0:=cAg Subtype.val (lCF (cAg Subtype.val (cAg Prod.snd hB)) ⟨w,hw⟩);rw [mAd,h1,h2,aZe];rfl
       have cd:Module.finrank ℝ S ≤ Module.finrank ℝ (LinearMap.range a0)+Module.finrank ℝ (LinearMap.range ad):=by
        have bd:Module.finrank ℝ (LinearMap.ker a0) ≤ Module.finrank ℝ (LinearMap.range ad) :=
          LinearMap.finrank_le_finrank_of_injective (f:=ad.rangeRestrict.comp (LinearMap.ker a0).subtype) (fun a b hab=>sEx (bo (Prod.ext
              (sEx ((a.2:a0 a.1=0).trans (b.2:a0 b.1=0).symm)) hab)))
        have bz:=lRK a0;omega
       rcases ac with ⟨q,hq⟩;omega
lemma continuous_hom_so2 (l:ℝ→Matrix (Fin 2) (Fin 2) ℝ) (a9:Continuous l) (h0:l 0=1) (b8:∀ s t:ℝ,l (s+t)=l s*l t)
  (ae:∀ t:ℝ,(l t)ᵀ * l t=1) (au:∀ t:ℝ,(l t).det=1) (bn:∃ t:ℝ,l t≠1) :
  ∃ wz : ℝ, wz≠0∧∀ t:ℝ,l t=q00 2 (wz*t):=by
 have y:∀ t:ℝ,l t = !![l t 0 0,-(l t 1 0);l t 1 0,l t 0 0] ∧
    (l t 0 0)^2+(l t 1 0)^2=1:=fun t=>by
  let a:=l t 0 0;let b:=l t 1 0;let c:=l t 0 1;let d:=l t 1 1;have af:a^2+b^2=1:=by
    have h:=cFn (cFn (ae t) 0) 0;simp [Matrix.mul_apply,Fin.sum_univ_two] at h;dsimp only [a,b];nlinarith
  have av:a*c+b*d=0:=by
    have h:=cFn (cFn (ae t) 0) 1;simpa [Matrix.mul_apply,Fin.sum_univ_two] using h
  have b9:a*d - b*c=1:=by
    have h:=au t;rw [Matrix.det_fin_two] at h;dsimp only [a,b,c,d];linarith
  have hc:c = -b:=by linear_combination -c*af+a*av - b*b9
  have hd:d=a:=by linear_combination -d*af+b*av+a*b9
  refine ⟨?_,af⟩;ext i j;fin_cases i <;> fin_cases j <;> simp [a,b,c,d,hc,hd]
 let z:ℝ→ℂ:=fun t=>⟨l t 0 0,l t 1 0⟩
 have ap:Continuous z :=(((cAp 0).comp ((cAp 0).comp a9)).prodMk ((cAp 0).comp ((cAp 1).comp a9))) |>
    fun hc=>Complex.equivRealProdCLM.symm.continuous.comp hc
 have aq:z 0=1:=by apply Complex.ext <;> simp [z,h0]
 have ab:∀ s t:ℝ,z (s+t)=z s*z t:=fun s t=>by
  have hm:l (s+t) = !![l s 0 0,-(l s 1 0);l s 1 0,l s 0 0] * !![l t 0 0,-(l t 1 0);l t 1 0,l t 0 0]:=by
    rw [b8 s t];congr 1;exacts [(y s).1,(y t).1]
  have af:=cFn (cFn hm 0) 0;have ba:=cFn (cFn hm 1) 0;apply Complex.ext
  · simp [z,Matrix.mul_apply,Fin.sum_univ_two] at af ⊢;linarith
  · simp [z,Matrix.mul_apply,Fin.sum_univ_two] at ba ⊢;linarith
 have bd:∃ m > 0,∀ u, |u| ≤ m→0<(z u).re ∧ |(z u).im| < 1:=by
  have ho:IsOpen {u:ℝ | 0<(z u).re ∧ |(z u).im| < 1} :=(isOpen_lt cCt (Complex.continuous_re.comp ap)).inter
      (isOpen_lt (Complex.continuous_im.comp ap).abs cCt)
  have bi:(0:ℝ)∈{u:ℝ | 0<(z u).re ∧ |(z u).im| < 1}:=by simp [aq]
  obtain ⟨r,hr,hb⟩:=Metric.isOpen_iff.1 ho 0 bi
  exact ⟨r/2,hPs hr,fun u hu =>
    hb (show dist u 0<r by rw [rDE,sZe];linarith)⟩
 obtain ⟨m,g,ak⟩:=bd;let e:ℝ→ℝ:=fun u=>Real.arcsin (z u).im;have x:∀ u, |u| ≤ m→z u=Complex.exp ((e u:ℂ)*Complex.I):=fun u hu=>by
  have ⟨b4,a0⟩:=ak u hu;have aj:Real.sin (e u)=(z u).im :=Real.sin_arcsin (neg_le_of_abs_le a0.le) (le_of_abs_le a0.le)
  have ax:0≤Real.cos (e u):=Real.cos_arcsin_nonneg (z u).im;have bv:(z u).re^2+(z u).im^2=1:=(y u).2;have bu:Real.cos (e u)^2+(z u).im^2=1:=by
    rw [← aj,rCS]
  have b1:Real.cos (e u)=(z u).re:=by nlinarith
  rw [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin];apply Complex.ext <;> simp [b1,aj]
 have a3:∀ u, |u| ≤ m → |e u| < rPi/2:=fun u hu=>by
  have ⟨_,a0⟩:=ak u hu;rw [abs_lt];refine ⟨?_,Real.arcsin_lt_pi_div_two.2 (abs_lt.1 a0).2⟩
  calc -(rPi/2)=Real.arcsin (-1):=Real.arcsin_neg_one.symm
    _<Real.arcsin (z u).im :=
      Real.arcsin_lt_arcsin (by norm_num) (abs_lt.1 a0).1 (le_of_abs_le a0.le)
 have a5:∀ u v, |u| ≤ m/2 → |v| ≤ m/2 →
    e (u+v)=e u+e v:=fun u v hu hv=>by
  have b7 : |u+v| ≤ m:=(abs_add_le u v).trans (by linarith)
  have he:Complex.exp ((e (u+v):ℂ)*Complex.I) =Complex.exp (((e u+e v:ℝ):ℂ)*Complex.I):=by
    rw [← x (u+v) b7,ab,x u (by linarith),x v (by linarith),
      ← Complex.exp_add];congr 1;push_cast;ring
  rw [Complex.exp_eq_exp_iff_exists_int] at he;obtain ⟨n,hn⟩:=he;have a0:e (u+v)=e u+e v+(n:ℝ)*(2*rPi):=by
    have h:=cAg Complex.im hn
    rw [show (n:ℂ)*(2*(rPi:ℂ)*Complex.I) =
      (((n:ℝ)*(2*rPi):ℝ):ℂ)*Complex.I by push_cast;ring] at h
    simpa using h
  have bp:=a3 (u+v) b7;have bk:=a3 u (by linarith)
  have be:=a3 v (by linarith)
  have b2:0<2*rPi:=mPs two_pos rPP;have am : |(n:ℝ)*(2*rPi)| < 3*(rPi/2):=by
    rw [show (n:ℝ)*(2*rPi)=e (u+v) - e u - e v by linarith,abs_lt]
    rw [abs_lt] at bp bk be;constructor <;> linarith
  rw [aMl,aOP b2] at am;have b6 : |(n:ℝ)| < 1:=by nlinarith [rPP]
  have bs:(-1:ℤ)<n:=by exact_mod_cast (abs_lt.1 b6).1
  have bq:n<(1:ℤ):=by exact_mod_cast (abs_lt.1 b6).2
  have bm:n=0:=by omega
  subst bm;simp at a0;linarith
 let wz : ℝ:=e (m/2)/(m/2);have ah:∀ u, |u| ≤ m/2→e u=wz*u:=by
  have al:e 0=0:=by simp [e,aq]
  have ag:∀ u, |u| ≤ m/2→e (-u) = -e u:=fun u hu=>by
    have:=a5 u (-u) hu (by rwa [abs_neg]);rw [add_neg_cancel,al] at this;linarith
  have a6:∀ (n:ℕ) (u:ℝ),(n:ℝ) * |u| ≤ m/2→e ((n:ℝ)*u)=(n:ℝ)*e u:=by
    intro n;induction n with
    | zero=>intro _;simp [al]
    | succ n ih =>
      intro u bg;push_cast at bg ⊢;have bo : |u| ≤ m/2:=by nlinarith [abs_nonneg u]
      have bf : |(n:ℝ)*u| ≤ m/2:=by
        rw [aMl,aON (Nat.cast_nonneg n)];nlinarith [abs_nonneg u]
      rw [add_one_mul,a5 _ _ bf bo,ih u (by nlinarith [abs_nonneg u])];ring
  have a8:∀ (q:ℕ) (p:ℕ),p≤2^q →e (((p:ℝ)/(2^q:ℝ))*(m/2))=((p:ℝ)/(2^q:ℝ))*e (m/2):=by
    intro q p hp;have f:(0:ℝ)<(2^q:ℝ):=by positivity
    have h1:=a6 (2^q) ((1/(2^q:ℝ))*(m/2)) (by
      rw [aMl,aOP (by positivity),aOP (hPs g),← mul_assoc]
      push_cast;rw [mul_one_div_cancel f.ne',oMl])
    push_cast at h1;rw [← mul_assoc,mul_one_div_cancel f.ne',oMl] at h1;have h2:=a6 p ((1/(2^q:ℝ))*(m/2)) (by
      rw [aMl,aOP (by positivity),aOP (hPs g),← mul_assoc,
        mul_one_div]
      exact mul_le_of_le_one_left (hPs g).le ((div_le_one f).2 (by exact_mod_cast hp)))
    rw [← mul_assoc,mul_one_div] at h2;rw [h2];have:e (1/(2^q:ℝ)*(m/2))=e (m/2)/(2^q:ℝ):=by
      rw [eq_div_iff f.ne'];linarith
    rw [this];ring
  have a7:Continuous e :=Real.continuous_arcsin.comp (Complex.continuous_im.comp ap);have a2:∀ u∈Icc (0:ℝ) (m/2),e u=wz*u:=fun u hu=>by
    let r:ℝ:=u/(m/2);have bj:0≤r:=div_nonneg hu.1 (hPs g).le;have bc:r≤1:=(div_le_one (hPs g)).2 hu.2
    let aa:ℕ→ℝ:=fun q=>((Nat.floor (r*(2^q:ℝ)):ℝ)/(2^q:ℝ))*(m/2);have ad:∀ q,e (aa q)=wz*aa q:=fun q=>by
      have bb:Nat.floor (r*(2^q:ℝ))≤2^q :=
        Nat.floor_le_of_le (by exact_mod_cast mul_le_of_le_one_left (by positivity) bc)
      dsimp [aa, wz];rw [a8 q _ bb];have:=(hPs g).ne';field_simp
    have a1:Filter.Tendsto aa Filter.atTop (nhds u):=by
      rw [Metric.tendsto_atTop];intro η bh;obtain ⟨Q,hQ⟩:=exists_nat_gt ((m/2)/η);refine ⟨Q,fun q hq => ?_⟩
      have bl:(q:ℝ)<(2^q:ℝ):=by exact_mod_cast Nat.lt_two_pow_self (n:=q)
      have f:(0:ℝ)<(2^q:ℝ):=by positivity
      have bt:=Nat.floor_le (mul_nonneg bj f.le);have br:=(Nat.lt_floor_add_one (r*(2^q:ℝ))).le
      have ao:u=r*(m/2):=(div_mul_cancel₀ u (hPs g).ne').symm;rw [rDE,ao];dsimp [aa];have b5 : |(Nat.floor (r*2^q):ℝ)/2^q - r| ≤ 1/2^q:=by
        rw [show (Nat.floor (r*2^q):ℝ)/2^q - r =((Nat.floor (r*2^q):ℝ) - r*2^q)/2^q by
          have:=f.ne';field_simp,
          abs_div,aOP f,div_le_div_iff_of_pos_right f,abs_le]
        constructor <;> linarith
      calc |((Nat.floor (r*2^q):ℝ)/2^q)*(m/2) - r*(m/2)|
          = |(Nat.floor (r*2^q):ℝ)/2^q - r| * (m/2):=by
            rw [← sub_mul,aMl,aOP (hPs g)]
        _≤(1/2^q)*(m/2):=mRN b5 (hPs g).le
        _<η:=by
            rw [one_div_mul_eq_div,div_lt_iff₀ f];have h1:(m/2)/η<2^q:=lTr hQ (lLL (by exact_mod_cast hq) bl)
            have:=(div_lt_iff₀ bh).1 h1;linarith
    exact tendsto_nhds_unique (a7.continuousAt.tendsto.comp a1) (((continuous_const.mul cId).continuousAt.tendsto.comp a1).congr fun q=>(ad q).symm)
  intro u hu;rcases le_total 0 u with ay | b0
  · exact a2 u ⟨ay,(aON ay)▸hu⟩
  · rw [← neg_neg u,ag (-u) (by rwa [abs_neg]),
      a2 (-u) ⟨neg_nonneg.2 b0,by rwa [← abs_of_nonpos b0]⟩];ring
 have ai:∀ t:ℝ,z t=Complex.exp (((wz*t:ℝ):ℂ)*Complex.I):=fun t=>by
  obtain ⟨N,hN⟩:=exists_nat_gt (|t| / (m/2));have az:0<N:=Nat.pos_of_ne_zero fun h0=>by
    subst h0;linarith [div_nonneg (abs_nonneg t) (hPs g).le]
  have an:(0:ℝ)<(N:ℝ):=Nat.cast_pos.2 az;have ac : |t/(N:ℝ)| ≤ m/2:=by
    rw [abs_div,show |(N:ℝ)| = (N:ℝ) from aOP an,div_le_iff₀ an];have:=(div_lt_iff₀ (hPs g)).1 hN;linarith
  have b3:∀ k:ℕ,z ((k:ℝ)*(t/N))=(z (t/N))^k:=by
    intro k;induction k with
    | zero=>simp [aq]
    | succ k ih=>push_cast;rw [add_one_mul,ab,ih,pow_succ]
  have ar:(N:ℝ)*(t/(N:ℝ))=t:=mul_div_cancel₀ t an.ne'
  rw [← ar,b3 N,x _ (lMt ac (by linarith)),ah _ ac,
    ← Complex.exp_nat_mul]
  have bw:(N:ℂ)≠0:=Nat.cast_ne_zero.2 az.ne';congr 1;push_cast;field_simp
 have a4:∀ t:ℝ,l t=q00 2 (wz*t):=fun t=>by
  have as:=ai t;rw [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin] at as;have b4:l t 0 0=Real.cos (wz*t):=by
    have h:=cAg Complex.re as;simp only [z,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im] at h;linarith
  have a0:l t 1 0=Real.sin (wz*t):=by
    have h:=cAg Complex.im as;simp only [z,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im] at h;linarith
  rw [(y t).1,b4,a0];ext i j;fin_cases i <;> fin_cases j <;> simp [q00]
 refine ⟨wz,fun aw => ?_,a4⟩;obtain ⟨t,ht⟩:=bn;exact ht (by rw [a4 t,aw,zMl,q01])
lemma q27:(∞ : ℕ∞ω)≠0:=by simp
abbrev Euc (k:ℕ):Type:=EucS ℝ (Fin (k+1))
abbrev Half (k:ℕ):Type:=EuclideanHalfSpace (k+1)
abbrev mH (k:ℕ):=𝓡∂ (k+1)
abbrev tM:=torusModel
abbrev rgH (k:ℕ):=Set.range (mH k)
abbrev ecH (k:ℕ) {W:Type u} [TopS W] [ChartedSpace (Half k) W] (x:W):=extChartAt (mH k) x
abbrev tcH (k:ℕ) {W:Type u} [TopS W] [ChartedSpace (Half k) W] [IsManifold (mH k) 1 W] (x y z:W):=tangentCoordChange (mH k) x y z
abbrev TBH (k:ℕ):=TangentBundle (mH k)
abbrev TSH (k:ℕ) {W:Type u} [TopS W] [ChartedSpace (Half k) W]:=TangentSpace (mH k) (M:=W)
abbrev ChS:=ChartedSpace
abbrev IsMf:=@IsManifold
abbrev CDf:=@ContDiff
abbrev CDfA:=@ContDiffAt
abbrev CDfW:=@ContDiffWithinAt
abbrev CMD:=@ContMDiff
abbrev CMDO:=@ContMDiffOn
abbrev CMDA:=@ContMDiffAt
abbrev CMDW:=@ContMDiffWithinAt
abbrev HFD:=@HasFDerivAt
abbrev HFDW:=@HasFDerivWithinAt
abbrev HMFD:=@HasMFDerivAt
abbrev HMFDW:=@HasMFDerivWithinAt
abbrev HDA:=@HasDerivAt
alias mES:=mem_extChartAt_source
alias oES:=isOpen_extChartAt_source
alias eTR:=extChartAt_target_subset_range
alias mET:=mem_extChartAt_target
alias eSr:=extChartAt_source
alias cES:=continuousOn_extChartAt_symm
alias cEO:=continuousOn_extChartAt
alias cEA:=continuousAt_extChartAt
alias dES:=contMDiffOn_extChartAt_symm
alias dEO:=contMDiffOn_extChartAt
alias mCh:=mem_chart_source
alias tCS:=tangentCoordChange_self
alias tCC:=tangentCoordChange_comp
alias hTC:=hasFDerivWithinAt_tangentCoordChange
alias cvC:=convex_closedBall
alias cvB:=convex_ball
alias cvI:=convex_Icc
alias nHD:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
alias nHF:=Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
alias lNS:=lipschitzOnWith_iff_norm_sub_le
alias mCD:=contMDiffWithinAt_iff_contDiffWithinAt
alias mCA:=contMDiffAt_iff
alias fCP:=FiberBundle.continuous_proj
alias hDI:=hasDerivAt_id
alias hKC:=HasCompactSupport.of_compactSpace
alias cEA2:=Circle.exp_add
alias cEZ:=Circle.exp_zero
alias rSA:=_root_.smul_apply
alias rSu:=_root_.sum_apply
abbrev tLF:=torusLieFrame
abbrev IBI:=@IsBoundaryIdentification
abbrev ISF:=@IsStableFraming
abbrev RLF:=@RestrictsToLieFraming
abbrev ION:=@IsOutwardNormalField
abbrev Trs:=Torus
local instance instNACGEucDual (k:ℕ):NACG (Euc k→L[ℝ]ℝ) :=cNG
local instance instNSEucDual (k:ℕ):NSp ℝ (Euc k→L[ℝ]ℝ) :=cNS
local instance instNACGEucBilin (k:ℕ):NACG (Euc k→L[ℝ]Euc k→L[ℝ]ℝ) :=cNG
local instance instNSEucBilin (k:ℕ):NSp ℝ (Euc k→L[ℝ]Euc k→L[ℝ]ℝ) :=cNS
local instance instNACGEucEnd (k:ℕ):NACG (Euc k→L[ℝ]Euc k) :=cNG
local instance instNSEucEnd (k:ℕ):NSp ℝ (Euc k→L[ℝ]Euc k) :=cNS
lemma q28 (k:ℕ) : rgH k={z:Euc k | 0≤z.ofLp 0}:=by
 ext z;exact ⟨fun ⟨x,hx⟩=>hx▸x.2,fun a=>⟨⟨z,a⟩,rfl⟩⟩
lemma q29 (k:ℕ):Convex ℝ (rgH k):=by
 rw [q28];intro x (hx:0≤x.ofLp 0) y (hy:0≤y.ofLp 0) a b ha hb _;change 0≤a*x.ofLp 0+b*y.ofLp 0;nlinarith
lemma q2a (k:ℕ) : interior (rgH k)={z:Euc k | 0<z.ofLp 0} :=interior_range_modelWithCornersEuclideanHalfSpace (k+1)
lemma q2b (k:ℕ) : frontier (rgH k)={z:Euc k | z.ofLp 0=0} :=
 by rw [frontier_range_modelWithCornersEuclideanHalfSpace];ext z;exact eq_comm
lemma q2c (k:ℕ):UniqueDiffOn ℝ (rgH k) :=(mH k).uniqueDiffOn
lemma q2d {k:ℕ} {W:Type u} [TopS W] [ChS (Half k) W] (x:W) : IsOpen ((Subtype.val:rgH k→Euc k) ⁻¹' (ecH k x).target):=by
 obtain ⟨V,d,b⟩:=isOpen_induced_iff.1 (chartAt (Half k) x).open_target;refine isOpen_induced_iff.2 ⟨V,d,Set.ext fun ⟨z,hzr⟩=>⟨?_, ?_⟩⟩
 · intro e;have a:0≤z.ofLp 0:=by rw [q28] at hzr;exact hzr
   have g:(⟨z,a⟩:Half k)∈(chartAt (Half k) x).target :=(Set.ext_iff.1 b ⟨z,a⟩).1 e;have c:(mH k).symm z=⟨z,a⟩:=by
    obtain ⟨y,rfl⟩:=hzr;exact (mH k).left_inv y
   exact ⟨(mH k).target_eq.symm▸hzr,
    by change (mH k).symm z∈(chartAt (Half k) x).target;rwa [c]⟩
 · intro f;have a:0≤z.ofLp 0:=by rw [q28] at hzr;exact hzr
   have c:(mH k).symm z=⟨z,a⟩:=by
    obtain ⟨y,rfl⟩:=hzr;exact (mH k).left_inv y
   have h:(mH k).symm z∈(chartAt (Half k) x).target:=f.2;exact (Set.ext_iff.1 b ⟨z,a⟩).2 (c▸h)
lemma q2e {k:ℕ} {W:Type u} [TopS W] [ChS (Half k) W] (x:W) : ∃ V:Set (Euc k),IsOpen V ∧V∩rgH k=(ecH k x).target:=by
 obtain ⟨V,d,b⟩:=isOpen_induced_iff.1 (q2d (k:=k) x);refine ⟨V,d,Set.ext fun z=>⟨fun ⟨hzV,a⟩ => ?_,fun c => ?_⟩⟩
 · exact (Set.ext_iff.1 b ⟨z,a⟩).1 hzV
 · have a:=eTR x c;exact ⟨(Set.ext_iff.1 b ⟨z,a⟩).2 c,a⟩
lemma q2f {k:ℕ} {W:Type u} [TopS W] [ChS (Half k) W] {x₀ x:W} (d:x∈(ecH k x₀).source) : (ecH k x₀).target ∈ nhdsWithin (ecH k x₀ x) (rgH k):=by
 obtain ⟨V,b,a⟩:=q2e (k:=k) x₀;have c:ecH k x₀ x∈V∩rgH k :=a.symm▸(ecH k x₀).map_source d;rw [← a,Set.inter_comm];exact iMN _ (b.mem_nhds c.1)
lemma q2g {b a c:Type*} [NACG b] [NSp ℝ b] [NACG a] [NSp ℝ a] [NACG c] [NSp ℝ c]
  {g:a→c} {f:b→a} {j:a→L[ℝ]c} {e:b→L[ℝ]a}
  {s:Set b} {t:Set a} {x:b} (k:HFDW g j t (f x)) (l:HFDW f e s x)
  (d:∀ᶠ z in nhdsWithin x s,f z∈t) :
  HFDW (g∘f) (j.comp e) s x :=
 (k.comp x (l.mono inter_subset_left) (fun _ h=>h.2)).mono_of_mem_nhdsWithin (Filter.inter_mem sMN d)
local instance instBoundarylessTorusModel (k:ℕ):(tM k).Boundaryless :=⟨Set.eq_univ_of_forall fun _=>⟨_,rfl⟩⟩
local instance instFactFinrankComplex:Fact (Module.finrank ℝ ℂ=1+1) :=⟨Complex.finrank_real_complex⟩
lemma q2h (k:ℕ) (W:Type u) [TopS W] [CmpS W] [ChS (Half k) W]:SecondCountableTopology W:=by
 have t:SecondCountableTopology (Half k) :=inferInstanceAs (SecondCountableTopology {z:Euc k // 0≤z 0})
 obtain ⟨F,hF⟩:=isCompact_univ.elim_finite_subcover (fun x:W=>(chartAt (Half k) x).source) (fun x=>(chartAt (Half k) x).open_source)
  (fun x _=>mem_iUnion.2 ⟨x,mCh (Half k) x⟩)
 let b:Set (Set (Half k)):=TopologicalSpace.countableBasis (Half k);have g:b.Countable:=TopologicalSpace.countable_countableBasis (Half k)
 have a:TopologicalSpace.IsTopologicalBasis b :=TopologicalSpace.isBasis_countableBasis (Half k)
 let B:Set (Set W) :=
  ⋃ x∈F,(fun V:Set (Half k)=>(chartAt (Half k) x).source∩chartAt (Half k) x ⁻¹' V) '' b
 have s:B.Countable:=F.countable_toSet.biUnion fun _ _=>g.image _;have q:TopologicalSpace.IsTopologicalBasis B:=by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · intro a3 c;simp only [B,mem_iUnion,mem_image] at c;rcases c with ⟨x,_,V,j,rfl⟩
    exact (chartAt (Half k) x).continuousOn_toFun.isOpen_inter_preimage (chartAt (Half k) x).open_source (a.isOpen j)
  · intro y U a2 a0;obtain ⟨x,n,f⟩:∃ x∈F,y∈(chartAt (Half k) x).source:=by
     simpa using hF (mem_univ y)
    let e:=chartAt (Half k) x
    have d:IsOpen (e.target∩e.symm ⁻¹' (e.source∩U)) :=e.continuousOn_invFun.isOpen_inter_preimage e.open_target (e.open_source.inter a0)
    have l:e y∈e.target∩e.symm ⁻¹' (e.source∩U) :=
     ⟨e.map_source f,by rw [mem_preimage,e.left_inv f];exact ⟨f,a2⟩⟩
    obtain ⟨V,j,m,a1⟩:=a.exists_subset_of_mem_open l d;refine ⟨e.source∩e ⁻¹' V,by
     simp only [B,mem_iUnion,mem_image];exact ⟨x,n,V,j,rfl⟩,⟨f,m⟩, ?_⟩
    rintro z ⟨r,p⟩;have h:=(a1 p).2;rw [mem_preimage,e.left_inv r] at h;exact h.2
 exact ⟨⟨B,s,q.eq_generateFrom⟩⟩
def q2i (k:ℕ) (s:Fin k→ℝ):Trs k :=fun j=>Circle.exp (2*rPi*s j)
lemma q2j (k:ℕ):q2i k 0=1:=by
 ext j;simp [q2i]
lemma q2k (k:ℕ) (s t:Fin k→ℝ) : q2i k (s+t)=q2i k s*q2i k t:=by
 ext j;exact cAg Subtype.val ((cAg Circle.exp (by
  ring:2*rPi*(s j+t j) =
  2*rPi*s j+2*rPi*t j)).trans (cEA2 _ _))
def q2l (k:ℕ):Multiplicative (Fin k→ℝ) →* Trs k where
 toFun s:=q2i k (Multiplicative.toAdd s)
 map_one':=q2j k
 map_mul' s t:=q2k k (Multiplicative.toAdd s) (Multiplicative.toAdd t)
lemma q2m (k:ℕ) (s:Fin k→ℝ) : q2i k s=1↔∀ j:Fin k,∃ n:ℤ,s j=(n:ℝ):=by
 constructor
 · intro h j;have c:Complex.exp (((2*rPi*s j:ℝ):ℂ)*Complex.I)=1:=by
    have:=cAg Subtype.val (cFn h j);simpa [q2i,Circle.coe_exp] using this
   obtain ⟨n,b⟩:=Complex.exp_eq_one_iff.1 c;have a:=cAg Complex.im b
   rw [show (n:ℂ)*(2*(rPi:ℂ)*Complex.I) =
    (((n:ℝ)*(2*rPi):ℝ):ℂ)*Complex.I by push_cast;ring] at a
   simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mOn,zMl,aZe] at a
   exact ⟨n,mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_pos.ne')
    (by linarith:2*rPi*s j=2*rPi*(n:ℝ))⟩
 · intro h;ext j;obtain ⟨n,b⟩:=h j;simp only [q2i,b,Pi.one_apply,Circle.coe_one,Circle.coe_exp];rw [Complex.exp_eq_one_iff]
   exact ⟨n,by push_cast;ring⟩
lemma q2n (k:ℕ) (m:Fin k→ℤ):q2i k (fun j=>(m j:ℝ))=1 :=(q2m k _).2 fun j=>⟨m j,rfl⟩
lemma q2o (k:ℕ):Surjective (q2i k):=fun g=>by
 refine ⟨fun j=>Complex.arg (g j:ℂ)/(2*rPi),funext fun j=>sEx ?_⟩;have a : ‖(g j:ℂ)‖ = 1:=Circle.norm_coe (g j)
 have b:2*rPi≠0:=mul_ne_zero two_ne_zero Real.pi_pos.ne';simp only [q2i,Circle.coe_exp,mul_div_cancel₀ _ b]
 have h:=Complex.norm_mul_exp_arg_mul_I (g j:ℂ);rwa [a,Complex.ofReal_one,oMl] at h
lemma q2p {k:ℕ} {c:Type*} [NACG c] [NSp ℝ c]
  {b:Type*} [TopS b] {d:ModelWithCorners ℝ c b}
  {M:Type*} [TopS M] [ChS b M] {n:ℕ∞ω}
  {f:M→Trs k} (e:∀ j:Fin k,CMD d (𝓡 1) n (fun x=>f x j)) :
  CMD d (tM k) n f:=by
 have a:Continuous f:=cPi fun j=>(e j).continuous;intro x;rw [mCA];refine ⟨a.continuousAt, ?_⟩;refine contDiffWithinAt_pi.2 fun j => ?_
 exact ((contMDiffAt_iff.1 (e j x)).2).congr_of_eventuallyEq (Eventually.of_forall fun _=>rfl) rfl
lemma q2q (k:ℕ) (j:Fin k) {n:ℕ∞ω} : CMD (tM k) (𝓡 1) n (fun g:Trs k=>g j):=by
 intro g;rw [mCA];refine ⟨(cAp j).continuousAt, ?_⟩
 have c:CDfW ℝ n (fun u:Fin k→EucS ℝ (Fin 1)=>u j) (range (tM k)) (extChartAt (tM k) g g) :=
  (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin k=>EucS ℝ (Fin 1)) j).contDiff.contDiffWithinAt
 have b:extChartAt (tM k) g g∈(extChartAt (tM k) g).target :=mET g
 have a:∀ (u:Fin k→EucS ℝ (Fin 1)),u∈(extChartAt (tM k) g).target →u j∈(extChartAt (𝓡 1) (g j)).target :=
  fun u d=>⟨d.1 j (mem_univ j),d.2 j (mem_univ j)⟩
 refine c.congr_of_eventuallyEq ?_
  (by
    change extChartAt (𝓡 1) (g j) (((extChartAt (tM k) g).symm _) j)=_;exact (extChartAt (𝓡 1) (g j)).right_inv (a _ b))
 filter_upwards [nhL ((isOpen_extChartAt_target g).mem_nhds b)] with u d
 change extChartAt (𝓡 1) (g j) (((extChartAt (tM k) g).symm u) j)=u j;exact (extChartAt (𝓡 1) (g j)).right_inv (a _ d)
lemma q2r {k:ℕ} (g:Trs k) : CMDO 𝓘(ℝ,Fin k→EucS ℝ (Fin 1)) (tM k) ∞ (extChartAt (tM k) g).symm (extChartAt (tM k) g).target:=by
 intro u e
 have d:∀ j:Fin k,CMDW 𝓘(ℝ,Fin k→EucS ℝ (Fin 1)) (𝓡 1) ∞ (fun v:Fin k→EucS ℝ (Fin 1)=>(extChartAt (𝓡 1) (g j)).symm (v j))
   (extChartAt (tM k) g).target u:=fun j=>by
  have b:CMDW 𝓘(ℝ,Fin k→EucS ℝ (Fin 1)) 𝓘(ℝ,EucS ℝ (Fin 1)) ∞ (fun v:Fin k→EucS ℝ (Fin 1)=>v j) (extChartAt (tM k) g).target u :=
   ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin k=>EucS ℝ (Fin 1)) j).contDiff.contDiffWithinAt).contMDiffWithinAt
  have a:MapsTo (fun v:Fin k→EucS ℝ (Fin 1)=>v j) (extChartAt (tM k) g).target (extChartAt (𝓡 1) (g j)).target :=
   fun v f=>⟨f.1 j (mem_univ j),f.2 j (mem_univ j)⟩
  exact (dES (n:=∞) (I := 𝓡 1) (x:=g j) (u j) (a e)).comp u b a
 have c:ContinuousWithinAt (extChartAt (tM k) g).symm (extChartAt (tM k) g).target u:=cES g u e;rw [contMDiffWithinAt_iff]
 refine ⟨c,contDiffWithinAt_pi.2 fun j => ?_⟩;exact ((contMDiffWithinAt_iff.1 (d j)).2).congr_of_eventuallyEq (Eventually.of_forall fun _=>rfl) rfl
lemma q2s (k:ℕ) : CMD 𝓘(ℝ,Fin k→ℝ) (tM k) ∞ (q2i k) :=
 q2p fun j=>by
  have a:CDf ℝ ∞ (fun s:Fin k→ℝ=>2*rPi*s j) :=contDiff_const.mul (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin k=>ℝ) j).contDiff
  exact contMDiff_circleExp.comp a.contMDiff
lemma q2t (k:ℕ):Continuous (q2i k) :=(q2s k).continuous
lemma q2u {k:ℕ} {W:Type u} [TopS W] [ChS (Half k) W] [MulA (Trs k) W] (a:CMD ((tM k).prod (mH k)) (mH k) ∞ (fun p:Trs k×W=>p.1•p.2)) (g:Trs k) :
  CMD (mH k) (mH k) ∞ (fun x:W=>g•x) :=
 a.comp (contMDiff_const.prodMk contMDiff_id)
lemma q2v {k:ℕ} {W:Type u} [TopS W] [ChS (Half k) W] [MulA (Trs k) W] (a:CMD ((tM k).prod (mH k)) (mH k) ∞ (fun p:Trs k×W=>p.1•p.2)) (x:W) :
  CMD 𝓘(ℝ,Fin k→ℝ) (mH k) ∞ (fun s:Fin k→ℝ=>q2i k s•x) :=
 a.comp ((q2s k).prodMk contMDiff_const)
lemma q2w {k:ℕ} {W:Type u} [TopS W] [ChS (Half k) W] [MulA (Trs k) W] (a:CMD ((tM k).prod (mH k)) (mH k) ∞ (fun p:Trs k×W=>p.1•p.2)) :
  CMD (𝓘(ℝ,Fin k→ℝ).prod (mH k)) (mH k) ∞ (fun p:(Fin k→ℝ)×W=>q2i k p.1•p.2) :=
 a.comp (((q2s k).comp contMDiff_fst).prodMk (contMDiff_id.comp contMDiff_snd))
def q2x {k:ℕ} {W:Type u} [TopS W] [ChS (Half k) W] [MulA (Trs k) W] (g:Trs k) (x:W) : TSH k x→L[ℝ]TSH k (g•x) :=mfderiv (mH k) (mH k) (fun y:W=>g•y) x
lemma q2y {k:ℕ} {W:Type u} [TopS W] [ChS (Half k) W] [MulA (Trs k) W] (x:W) : (q2x (1:Trs k) x:Euc k→L[ℝ]Euc k)=cLI ℝ (Euc k):=by
 have a:(fun y:W=>(1:Trs k)•y)=(id:W→W) :=funext fun y=>oSm (Trs k) y;have b:mfderiv (mH k) (mH k) (id:W→W) x =cLI ℝ (TSH k x):=mfderiv_id
 ext v;change mfderiv (mH k) (mH k) (fun y:W=>(1:Trs k)•y) x v=v;rw [a];exact dCF b v
lemma q2z {k:ℕ} {W:Type u} [TopS W] [ChS (Half k) W] [MulA (Trs k) W] (c:CMD ((tM k).prod (mH k)) (mH k) ∞ (fun p:Trs k×W=>p.1•p.2))
  (b a:Trs k) (x:W) : (q2x (b*a) x:Euc k→L[ℝ]Euc k) =(q2x b (a•x):Euc k→L[ℝ]Euc k).comp (q2x a x:Euc k→L[ℝ]Euc k):=by
 have d:(fun y:W=>(b*a)•y)=(fun y:W=>b•y)∘(fun y:W=>a•y) :=funext fun y=>mul_smul b a y;have f:=((q2u c b) (a•x)).mdifferentiableAt q27
 have e:=((q2u c a) x).mdifferentiableAt q27;have g:=mfderiv_comp x f e;ext v;change mfderiv (mH k) (mH k) (fun y:W=>(b*a)•y) x v=_
 rw [d];exact dCF g v
lemma q30 {k:ℕ} {W:Type u} [TopS W] [ChS (Half k) W] [MulA (Trs k) W] (a:CMD ((tM k).prod (mH k)) (mH k) ∞ (fun p:Trs k×W=>p.1•p.2))
  (g:Trs k) (x:W) (v:Euc k) : (q2x g⁻¹ (g•x):Euc k→L[ℝ]Euc k) ((q2x g x:Euc k→L[ℝ]Euc k) v)=v:=by
 have h:=dCF (q2z a g⁻¹ g x) v;rw [inv_mul_cancel,q2y] at h;exact h.symm
lemma q31 {k:ℕ} {W:Type u} [TopS W] [ChS (Half k) W] [MulA (Trs k) W] (a:CMD ((tM k).prod (mH k)) (mH k) ∞ (fun p:Trs k×W=>p.1•p.2))
  (g:Trs k) (x:W) (v:Euc k) : (q2x g x:Euc k→L[ℝ]Euc k) ((q2x g⁻¹ (g•x):Euc k→L[ℝ]Euc k) v)=v:=by
 have h:=dCF (q2z a g g⁻¹ (g•x)) v;rw [mul_inv_cancel,q2y] at h;have b:g⁻¹ • (g•x)=x:=inv_smul_smul g x
 have c:(q2x g (g⁻¹ • (g•x)):Euc k→L[ℝ]Euc k)=(q2x g x:Euc k→L[ℝ]Euc k):=by
  rw [b]
 change (q2x g x:Euc k→L[ℝ]Euc k) ((q2x g⁻¹ (g•x):Euc k→L[ℝ]Euc k) v)=v;rw [← c];exact h.symm
lemma q32 {k:ℕ} {W:Type u} [TopS W] [ChS (Half k) W] [MulA (Trs k) W] (a:CMD ((tM k).prod (mH k)) (mH k) ∞ (fun p:Trs k×W=>p.1•p.2))
   (g:Trs k) (x:W):Bijective (q2x g x) :=
 ⟨LeftInverse.injective (q30 a g x),RightInverse.surjective (q31 a g x)⟩
lemma q33 {k:ℕ} {W:Type u} [TopS W] [ChS (Half k) W] [IsMf (mH k) ∞ W] [MulA (Trs k) W] (a1:CMD ((tM k).prod (mH k)) (mH k) ∞
   (fun p:Trs k×W=>p.1•p.2))
  (c:Trs k) (x₀ g:W) (d:Euc k) (m:d∈(ecH k x₀).target)
  (aa:c•(ecH k x₀).symm d∈(ecH k g).source) :
  ∃ l:ℝ,0<l ∧(∀ a b,a∈oBl (extChartAt (tM k) c c) l →b∈oBl d l→b∈rgH k →a∈(extChartAt (tM k) c).target ∧b∈(ecH k x₀).target ∧
    (extChartAt (tM k) c).symm a•(ecH k x₀).symm b ∈ (ecH k g).source) ∧
   ContDiffOn ℝ ∞ (fun p:(Fin k→EucS ℝ (Fin 1))×Euc k =>ecH k g ((extChartAt (tM k) c).symm p.1•(ecH k x₀).symm p.2))
    ((oBl (extChartAt (tM k) c c) l×ˢoBl d l) ∩(univ×ˢrgH k)):=by
 let e:=extChartAt (tM k) c;let h:=ecH k x₀;let eY:=ecH k g;obtain ⟨VX,a5,t⟩:=q2e (k:=k) x₀
 have y:Continuous (fun q : ↥(e.target×ˢh.target) =>e.symm q.1.1•h.symm q.1.2) :=a1.continuous.comp (((cES c).comp_continuous
     (continuous_fst.comp cSV)
     fun q : ↥(e.target×ˢh.target)=>q.2.1).prodMk
    ((cES x₀).comp_continuous (continuous_snd.comp cSV) fun q : ↥(e.target×ˢh.target)=>q.2.2))
 obtain ⟨a0,z,f⟩:=isOpen_induced_iff.1 ((oES (I:=mH k) g).preimage y);have a9:(e c,d)∈e.target×ˢh.target:=⟨mET c,m⟩
 have ac:(e c,d)∈a0∩(e.target×ˢVX):=by
  refine ⟨?_,mET c,(t.symm▸m).1⟩;change (⟨(e c,d),a9⟩ : ↥(e.target×ˢh.target))∈Subtype.val ⁻¹' a0;rw [f];change e.symm (e c)•h.symm d∈eY.source
  rwa [e.left_inv (mES c)]
 obtain ⟨l,ad,a3⟩ :=Metric.isOpen_iff.1 (z.inter ((isOpen_extChartAt_target c).prod a5)) (e c,d) ac
 have j:∀ a b,a∈oBl (e c) l→b∈oBl d l →b∈rgH k →a∈e.target∧b∈h.target∧e.symm a•h.symm b∈eY.source:=by
  intro a b ha hb ab;have hm:=a3 (show dist (a,b) (e c,d)<l from max_lt ha hb);have a4:b∈h.target:=t▸⟨hm.2.2,ab⟩;refine ⟨hm.2.1,a4, ?_⟩
  change (⟨(a,b),⟨hm.2.1,a4⟩⟩ : ↥(e.target×ˢh.target)) ∈ (fun q : ↥(e.target×ˢh.target)=>e.symm q.1.1•h.symm q.1.2) ⁻¹' eY.source;rw [← f];exact hm.1
 refine ⟨l,ad,j,fun p hp => ?_⟩;obtain ⟨a7,a6,a8⟩:=j p.1 p.2 hp.1.1 hp.1.2 hp.2.2;let T:=(oBl (e c) l×ˢoBl d l)∩(univ×ˢrgH k)
 have a2:CMDW 𝓘(ℝ,(Fin k→EucS ℝ (Fin 1))×Euc k) ((tM k).prod (mH k)) ∞ (fun r:(Fin k→EucS ℝ (Fin 1))×Euc k=>(e.symm r.1,h.symm r.2)) T p :=
  ((q2r c p.1 a7).comp p (contDiffWithinAt_fst (s:=T)).contMDiffWithinAt (fun r hr=>(j r.1 r.2 hr.1.1 hr.1.2 hr.2.2).1)).prodMk ((dES (n:=∞) (I:=mH k) (x:=x₀) p.2 a6).comp p (contDiffWithinAt_snd (s:=T)).contMDiffWithinAt (fun r hr=>(j r.1 r.2 hr.1.1 hr.1.2 hr.2.2).2.1))
 have ae:CMDA (mH k) 𝓘(ℝ,Euc k) ∞ eY (e.symm p.1•h.symm p.2) :=
  contMDiffAt_extChartAt' (by simpa [eY,extChartAt_source] using a8)
 exact contMDiffWithinAt_iff_contDiffWithinAt.1 (ae.comp_contMDiffWithinAt p ((a1 _).comp_contMDiffWithinAt p a2))
lemma q34 {k:ℕ} {W:Type u} [TopS W] [ChS (Half k) W] [IsMf (mH k) ∞ W] [MulA (Trs k) W] (h:CMD ((tM k).prod (mH k)) (mH k) ∞ (fun p:Trs k×W=>p.1•p.2))
  (g:Trs k) (x₀ c x:W) (b:x∈(ecH k x₀).source)
  (q:g•x∈(ecH k c).source) :
  HFDW (fun z:Euc k=>ecH k c (g•(ecH k x₀).symm z)) ((tcH k (g•x) c (g•x)).comp ((q2x g x:Euc k→L[ℝ]Euc k).comp (tcH k x₀ x x)))
   (rgH k) (ecH k x₀ x):=by
 let a:=ecH k x₀;let n:=ecH k c;let e:=ecH k x;let d:=ecH k (g•x);have m:a.target∈nhdsWithin (a x) (rgH k) :=q2f b
 have h1:HFDW (e∘a.symm) (tcH k x₀ x x) (rgH k) (a x) :=hTC ⟨b,mES x⟩
 have s:HFDW (d∘(fun w=>g•w)∘e.symm) (q2x g x) (rgH k) (e x) :=(((q2u h g) x).mdifferentiableAt q27).hasMFDerivAt.2
 have y:HFDW (d∘(fun w=>g•w)∘e.symm) (q2x g x) (rgH k) ((e∘a.symm) (a x)):=by
  simpa only [fCp,a.left_inv b] using s
 have j:∀ᶠ z in nhdsWithin (a x) (rgH k),a.symm z∈e.source :=((cES x₀ _ (a.map_source b)).tendsto.eventually ((oES (I:=mH k) x).mem_nhds
    (by rw [a.left_inv b];exact mES x))).filter_mono
   (nhdsWithin_le_iff.2 m)
 have r:HFDW (d∘(fun w=>g•w)∘a.symm) ((q2x g x:Euc k→L[ℝ]Euc k).comp (tcH k x₀ x x)) (rgH k) (a x) :=(q2g y h1
   (j.mono fun z l=>eTR x (e.map_source l))).congr_of_eventuallyEq (j.mono fun z l=>by simp only [fCp,e.left_inv l])
   (by simp only [fCp,a.left_inv b,e.left_inv (mES x)])
 have f:∀ᶠ z in nhdsWithin (a x) (rgH k),g•a.symm z∈d.source :=(((q2u h g).continuous.continuousAt.comp_continuousWithinAt
   (cES x₀ _ (a.map_source b))).tendsto.eventually ((oES (I:=mH k) (g•x)).mem_nhds
    (by
     change g•a.symm (a x)∈d.source;rw [a.left_inv b];exact mES (g•x)))).filter_mono
   (nhdsWithin_le_iff.2 m)
 have t:HFDW (n∘d.symm) (tcH k (g•x) c (g•x)) (rgH k) (d (g•x)) :=hTC ⟨mES (g•x),q⟩
 have h3:HFDW (n∘d.symm) (tcH k (g•x) c (g•x)) (rgH k) ((d∘(fun w=>g•w)∘a.symm) (a x)):=by
  simpa only [fCp,a.left_inv b] using t
 exact (q2g h3 r (f.mono fun z l=>eTR (g•x) (d.map_source l))).congr_of_eventuallyEq
  (f.mono fun z l=>by simp only [fCp,d.left_inv l];rfl) (by
    change n (g•a.symm (a x))=n (d.symm (d (g•a.symm (a x))));rw [a.left_inv b,d.left_inv (mES (g•x))])
lemma q35 {k:ℕ} {W:Type u} [TopS W] [ChS (Half k) W] [IsMf (mH k) ∞ W] [MulA (Trs k) W] (t:CMD ((tM k).prod (mH k)) (mH k) ∞
   (fun p:Trs k×W=>p.1•p.2)) :
  Continuous (fun q:Trs k×TBH k W =>(⟨q.1•q.2.1,q2x q.1 q.2.1 q.2.2⟩:TBH k W)):=by
 rw [continuous_iff_continuousAt];rintro ⟨a,⟨x₀,d⟩⟩;let e:=extChartAt (tM k) a;let b:=ecH k x₀;let eY:=ecH k (a•x₀)
 have a3:Continuous (fun p:Trs k×W=>p.1•p.2):=t.continuous
 obtain ⟨ε,ac,_,a0⟩:=q33 t a x₀ (a•x₀) (b x₀) (mET x₀)
  (by rw [b.left_inv (mES x₀)];exact mES _)
 let F:(Fin k→EucS ℝ (Fin 1))×Euc k→Euc k :=
  fun p=>eY (e.symm p.1•b.symm p.2)
 let U:Set ((Fin k→EucS ℝ (Fin 1))×Euc k) :=
  oBl (e a) ε×ˢoBl (b x₀) ε
 have a7:IsOpen U:=Metric.isOpen_ball.prod oOB;have a5:(e a,b x₀)∈U:=⟨mBS ac,mBS ac⟩;let T:=U∩(univ×ˢrgH k);have ah:UniqueDiffOn ℝ T:=by
  rw [show T=(univ×ˢrgH k)∩U from Set.inter_comm _ _];exact (uniqueDiffOn_univ.prod (q2c k)).inter a7
 let h:(Fin k→EucS ℝ (Fin 1))×Euc k→Euc k→L[ℝ]Euc k :=
  fun p=>(fderivWithin ℝ F T p).comp (ContinuousLinearMap.inr ℝ _ _)
 have f:ContinuousOn h T :=((ContinuousLinearMap.compL ℝ (Euc k) ((Fin k→EucS ℝ (Fin 1))×Euc k) (Euc k)).flip
   (ContinuousLinearMap.inr ℝ _ _)).continuous.comp_continuousOn (a0.continuousOn_fderivWithin ah (by norm_cast:(1:ℕ∞ω)≤∞))
 have r:∀ g x,g∈e.source→x∈b.source→(e g,b x)∈U →g•x∈eY.source→∀ v:Euc k,tcH k (g•x) (a•x₀) (g•x) (q2x g x (tcH k x₀ x x v)) =h (e g,b x) v:=by
  intro g x a1 m s a6 v;have ae:(e g,b x)∈T :=⟨s,trivial,eTR x₀ (b.map_source m)⟩
  have ag:HFDW F (fderivWithin ℝ F T (e g,b x)) T (e g,b x) :=(a0.differentiableOn q27 _ ae).hasFDerivWithinAt
  have a2:HFDW (fun z:Euc k=>eY (g•b.symm z)) (h (e g,b x)) (rgH k) (b x) :=((ag.comp (b x)
    ((hasFDerivAt_prodMk_right (e g) (b x)).hasFDerivWithinAt.mono inter_subset_right) (fun z (hz:z∈oBl (b x₀) ε∩rgH k) =>⟨⟨s.1,hz.1⟩,trivial,hz.2⟩)).mono_of_mem_nhdsWithin
    (by
       rw [Set.inter_comm];exact iMN _ (Metric.isOpen_ball.mem_nhds s.2))).congr
    (fun z _=>by change eY (g•b.symm z)=eY (e.symm (e g)•b.symm z);rw [e.left_inv a1]) (by change eY (g•b.symm (b x))=eY (e.symm (e g)•b.symm (b x));rw [e.left_inv a1])
  have a9:=q34 t g x₀ (a•x₀) x m a6;have aa:=q2c k (b x) (eTR x₀ (b.map_source m));exact dCF ((a9.fderivWithin aa).symm.trans (a2.fderivWithin aa)) v
 let l:=trivializationAt (Euc k) (TSH k) x₀;let a8:=trivializationAt (Euc k) (TSH k) (a•x₀)
 have a4:(⟨a•x₀,q2x a x₀ d⟩:TBH k W)∈a8.source :=a8.mem_source.2 (mCh (Half k) (a•x₀))
 have j:ContinuousAt (fun q:Trs k×TBH k W=>q.1•q.2.1) (a,⟨x₀,d⟩) :=a3.continuousAt.comp (continuous_fst.continuousAt.prodMk
    ((fCP (Euc k) (TSH k)).continuousAt.comp continuous_snd.continuousAt))
 refine a8.continuousAt_of_comp_left j a4 (j.prodMk ?_)
 have c:ContinuousAt (fun q:Trs k×TBH k W=>(e q.1,b q.2.1)) (a,⟨x₀,d⟩) :=((cEA (I:=tM k) a).comp continuous_fst.continuousAt).prodMk
   ((cEA (I:=mH k) x₀).comp ((fCP (Euc k) (TSH k)).continuousAt.comp continuous_snd.continuousAt))
 have n:ContinuousAt (fun q:Trs k×TBH k W=>h (e q.1,b q.2.1) (l q.2).2) (a,⟨x₀,d⟩):=by
  have ai:(e a,b x₀)∈T :=⟨a5,trivial,eTR x₀ (mET x₀)⟩
  have ad:ContinuousAt (fun q:Trs k×TBH k W =>h (e q.1,b q.2.1)) (a,⟨x₀,d⟩) :=(f _ ai).tendsto.comp
    (tNW _ c.tendsto (by
     filter_upwards [c.eventually (a7.mem_nhds a5),((fCP (Euc k) (TSH k)).continuousAt.comp continuous_snd.continuousAt).eventually
       ((oES (I:=mH k) x₀).mem_nhds (mES (I:=mH k) x₀))] with q hq1 hq2
     exact ⟨hq1,trivial,eTR x₀ (b.map_source hq2)⟩))
  have af:ContinuousAt (fun q:Trs k×TBH k W=>(l q.2).2) (a,⟨x₀,d⟩) :=continuous_snd.continuousAt.comp ((l.continuousOn.continuousAt
     (l.open_source.mem_nhds (l.mem_source.2 (mCh (Half k) _)))).comp
     continuous_snd.continuousAt)
  exact ad.clm_apply af
 refine n.congr ?_;have y:ContinuousAt (fun q:Trs k×TBH k W=>q.2.1) (a,⟨x₀,d⟩) :=(fCP (Euc k) (TSH k)).continuousAt.comp continuous_snd.continuousAt
 filter_upwards [continuous_fst.continuousAt.eventually ((oES (I:=tM k) a).mem_nhds (mES a)),
  y.eventually ((oES (I:=mH k) x₀).mem_nhds (mES (I:=mH k) x₀)),
  c.eventually (a7.mem_nhds a5),
  j.eventually ((oES (I:=mH k) (a•x₀)).mem_nhds
   (mES (a•x₀)))] with ⟨g,⟨x,v⟩⟩ a1 m s a6
 have ab:tcH k x₀ x x (l ⟨x,v⟩).2=v:=by
  change tcH k x₀ x x (tcH k x x₀ x v)=v;exact (tCC (I:=mH k) (v:=v) ⟨⟨mES x,m⟩,mES x⟩).trans (tCS (I:=mH k) (x:=x) (z:=x) (v:=v) (mES x))
 have:=r g x a1 m s a6 (l ⟨x,v⟩).2;rw [ab] at this;exact this.symm
lemma q36 {k:ℕ} {W:Type u} [TopS W] [ChS (Half k) W] [IsMf (mH k) ∞ W] [MulA (Trs k) W] (q:CMD ((tM k).prod (mH k)) (mH k) ∞ (fun p:Trs k×W=>p.1•p.2))
  {N:ℕ}
  {Φ : (x:W)→(TSH k x×(Fin N→ℝ))≃L[ℝ](Fin ((1+k)+N)→ℝ)} (ah:ISF k N Φ)
  (x:W) (h:Trs k) (a5:h•x=x) :
  0<LinearMap.det (q2x h x:Euc k→L[ℝ]Euc k).toLinearMap:=by
 obtain ⟨s,rfl⟩:=q2o k h;let m:=(1+k)+N
 let B:ℝ→Matrix (Fin m) (Fin m) ℝ:=fun b i j =>
  let g:=q2i k (b•s);let e:=(Φ x).symm (Pi.single j 1)
  Φ (g•x) (q2x g x e.1,e.2) i
 have ac:Continuous B:=by
  refine cPi fun i=>cPi fun j => ?_;let e:=(Φ x).symm (Pi.single j 1)
  have hg:Continuous (fun b:ℝ=>q2i k (b•s)) :=(q2t k).comp (continuous_id.smul cCt)
  have ad:Continuous (fun b:ℝ =>((⟨q2i k (b•s)•x,q2x (q2i k (b•s)) x e.1⟩ : TBH k W),e.2)) :=((q35 q).comp
    (hg.prodMk (cCt (y:=(⟨x,e.1⟩:TBH k W))))).prodMk
    cCt
  exact (cAp i).comp (ah.comp ad)
 let Mlin:ℝ→((Fin m→ℝ)→ₗ[ℝ](Fin m→ℝ)):=fun b =>
  let g:=q2i k (b•s);(Φ (g•x)).toLinearMap.comp (((q2x g x).toLinearMap.prodMap LinearMap.id).comp (Φ x).symm.toLinearMap)
 have f:∀ b:ℝ,LinearMap.toMatrix (Pi.basisFun ℝ (Fin m)) (Pi.basisFun ℝ (Fin m))
   (Mlin b)=B b:=fun b=>by
  ext i j;simp [Mlin,B]
 have c:∀ b:ℝ,(B b).det≠0:=fun b=>by
  rw [← f b,LinearMap.det_toMatrix];let g:=q2i k (b•s)
  let eD:Euc k≃ₗ[ℝ]Euc k:=LinearEquiv.ofBijective (q2x g x).toLinearMap
   (q32 q g x)
  let n:(Fin m→ℝ)≃ₗ[ℝ](Fin m→ℝ) :=
   (Φ x).symm.toLinearEquiv.trans ((eD.prodCongr (LinearEquiv.refl ℝ (Fin N→ℝ))).trans (Φ (g•x)).toLinearEquiv)
  have ag:Mlin b=n.toLinearMap:=rfl;rw [ag];exact LinearEquiv.isUnit_det' n |>.ne_zero
 have ai:(B 0).det=1:=by
  have:B 0=(1:Matrix (Fin m) (Fin m) ℝ):=by
   ext i j;have ab:q2i k ((0:ℝ)•s)=1:=by rw [zSm,q2j]
   have h1:∀ (g:Trs k),g=1→∀ (v:TSH k x) (w:Fin N→ℝ),Φ (g•x) (q2x g x v,w)=Φ x (v,w):=by
    rintro _ rfl v w;have a8:(1:Trs k)•x=x:=oSm _ x;have hv:(q2x (1:Trs k) x v:Euc k)=(v:Euc k) :=dCF (q2y x) v
    have r:∀ (y:W),y=x→∀ (v':TSH k y),(v':Euc k)=(v:Euc k)→Φ y (v',w)=Φ x (v,w):=by
      rintro _ rfl _ rfl;rfl
    exact r _ a8 _ hv
   change Φ (q2i k ((0:ℝ)•s)•x) _ i=(1:Matrix (Fin m) (Fin m) ℝ) i j;rw [h1 _ ab,ContinuousLinearEquiv.apply_symm_apply,Matrix.one_apply,pGA,eq_comm]
  rw [this,Matrix.det_one]
 have a3:0<(B 1).det:=by
  by_contra a7;have aa:(B 1).det<0:=lt_of_le_of_ne (not_lt.1 a7) (c 1);have t:(0:ℝ)∈Icc (B 1).det (B 0).det:=⟨aa.le,by linarith⟩
  obtain ⟨b,_,a2⟩:=intermediate_value_Icc' (zero_le_one:(0:ℝ)≤1) (continuous_id.matrix_det.comp ac).continuousOn t;exact c b a2
 have l:(B 1).det=LinearMap.det (q2x (q2i k s) x:Euc k→L[ℝ]Euc k).toLinearMap:=by
  rw [← f 1,LinearMap.det_toMatrix];let a:Euc k→ₗ[ℝ]Euc k:=(q2x (q2i k s) x:Euc k→L[ℝ]Euc k).toLinearMap
  have ae:Mlin 1 =(Φ x).toLinearEquiv.conj (a.prodMap (LinearMap.id:(Fin N→ℝ)→ₗ[ℝ](Fin N→ℝ))):=by
   apply LinearMap.ext;intro u;have a1:q2i k ((1:ℝ)•s)=q2i k s:=by rw [oSm]
   have a9:q2i k ((1:ℝ)•s)•x=x:=a1.symm▸a5;let e:=(Φ x).symm u;have a0:∀ (y:W),y=x→∀ (v':TSH k y),(v':Euc k)=a e.1→Φ y (v',e.2)=Φ x (a e.1,e.2):=by
    rintro _ rfl _ rfl;rfl
   have af:(q2x (q2i k ((1:ℝ)•s)) x e.1:Euc k)=a e.1:=by
    dsimp only [a];rw [a1];rfl
   exact a0 _ a9 _ af
  have d:LinearMap.det (a.prodMap (LinearMap.id:(Fin N→ℝ)→ₗ[ℝ](Fin N→ℝ))) =LinearMap.det a:=by
   let z:=Module.finBasis ℝ (Euc k);let bN:=Pi.basisFun ℝ (Fin N);rw [← LinearMap.det_toMatrix (z.prod bN),← LinearMap.det_toMatrix z]
   have a4:LinearMap.toMatrix (z.prod bN) (z.prod bN) (a.prodMap (LinearMap.id:(Fin N→ℝ)→ₗ[ℝ](Fin N→ℝ))) =
      Matrix.fromBlocks (LinearMap.toMatrix z z a) 0 0 1:=by
    ext (i | j) (i' | j')
    · simp [LinearMap.toMatrix_apply,Module.Basis.prod_apply,Matrix.fromBlocks]
    · simp [LinearMap.toMatrix_apply,Module.Basis.prod_apply,Matrix.fromBlocks]
    · simp [LinearMap.toMatrix_apply,Module.Basis.prod_apply,Matrix.fromBlocks]
    · simp only [LinearMap.toMatrix_apply,Matrix.fromBlocks_apply₂₂]
      have a6:(a.prodMap (LinearMap.id:(Fin N→ℝ)→ₗ[ℝ](Fin N→ℝ))) ((z.prod bN) (Sum.inr j'))=(0,bN j'):=by
       rw [Module.Basis.prod_apply];simp
      rw [a6];simp [bN,Matrix.one_apply,Pi.single_apply]
   rw [a4,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,mOn]
  rw [ae];exact (LinearMap.det_conj _ (Φ x).toLinearEquiv).trans d
 rwa [← l]
structure q37 (k:ℕ) (W:Type u) [TopS W]
  [ChS (Half k) W] [IsMf (mH k) ∞ W] [MulA (Trs k) W] where
 g:W→Euc k→L[ℝ]Euc k→L[ℝ]ℝ
 symm:∀ x u v,g x u v=g x v u
 nonneg:∀ x u,0≤g x u u
 pos:∀ x u,u≠0→0<g x u u
 inv:∀ (h:Trs k) (x:W) (u v:Euc k),
  g (h•x) (q2x h x u) (q2x h x v)=g x u v
 chart_lip:∀ x₀:W,
  let e₀:=ecH k x₀
  let G:Euc k→Euc k→L[ℝ]Euc k→L[ℝ]ℝ:=fun z =>
   let x:=e₀.symm z;let D:=tcH k x₀ x x;((g x).comp D).flip.comp D |>.flip
  ∃ r > 0,∃ L≥0,
   cBl (e₀ x₀) r∩rgH k⊆e₀.target ∧
   ∀ z₁∈cBl (e₀ x₀) r∩rgH k,
   ∀ z₂∈cBl (e₀ x₀) r∩rgH k,
    ‖G z₁ - G z₂‖ ≤ L * ‖z₁ - z₂‖
def q38 (k:ℕ):(Euc k→L[ℝ]Euc k)→(Euc k→L[ℝ]Euc k→L[ℝ]ℝ) :=fun A=>((innerSL ℝ (E:=Euc k)).comp A).flip.comp A |>.flip
lemma q39 {k:ℕ} (A:Euc k→L[ℝ]Euc k) (u v:Euc k) : q38 k A u v=@inner ℝ (Euc k) _ (A u) (A v):=rfl
lemma q3a (k:ℕ) : CDf ℝ ∞ (q38 k):=by
 let a:Fin (k+1)→(Euc k→L[ℝ]ℝ):=fun i=>EuclideanSpace.proj i
 have c:q38 k=fun A:Euc k→L[ℝ]Euc k => ∑ i:Fin (k+1),((a i).comp A).smulRight ((a i).comp A):=by
  ext A u v;simp only [q39,rSu,cSR,cCA,rSA,sEM,a,EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct];exact fSc rfl fun i _=>mul_comm _ _
 rw [c];refine ContDiff.sum fun i _ => ?_
 have b:CDf ℝ ∞ (fun A:Euc k→L[ℝ]Euc k=>(a i).comp A) :=((ContinuousLinearMap.compL ℝ (Euc k) (Euc k) ℝ) (a i)).contDiff
 let l:(Euc k→L[ℝ]ℝ)→L[ℝ](Euc k→L[ℝ]ℝ)→L[ℝ](Euc k→L[ℝ]Euc k→L[ℝ]ℝ) :=
  LinearMap.mkContinuous₂
   {
    toFun:=fun f =>
     {
       toFun:=fun g=>f.smulRight g
       map_add':=fun e d=>by ext u v;exact mul_add _ _ _
       map_smul':=fun r g=>by ext u v;simp [mul_left_comm] }
    map_add':=fun h j=>by ext g u v;simp [add_mul]
    map_smul':=fun r f=>by ext g u v;simp [mul_assoc] }
   1 (fun f g=>ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u =>
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v=>by
     change |f u*g v| ≤ _;rw [aMl]
     calc |f u| * |g v| ≤ (‖f‖ * ‖u‖)*(‖g‖ * ‖v‖) :=
           mul_le_mul (f.le_opNorm u) (g.le_opNorm v) (abs_nonneg _) (by positivity)
       _=1 * ‖f‖ * ‖g‖ * ‖u‖ * ‖v‖ := by ring)
 exact l.isBoundedBilinearMap.contDiff.comp (b.prodMk b)
lemma q3b {k:ℕ} {Y:Type*} [NACG Y] [NSp ℝ Y]
  {K S:Set (Euc k)} (e:Convex ℝ K) (l:K⊆S)
  {Φ : Euc k→Y} {Φ':Euc k→Euc k→L[ℝ]Y} {C:ℝ} (n:∀ w∈K,HFDW Φ (Φ' w) S w)
  (p:∀ w∈K, ‖Φ' w‖ ≤ C) {b a:Euc k} (f:b∈K) (g:a∈K) :
  ‖Φ b - Φ a‖ ≤ C * ‖b - a‖ := by
 let d:ℝ→Euc k:=fun t=>(1 - t)•a+t•b
 have c:∀ t∈Icc (0:ℝ) 1,d t∈K:=fun t j =>
  e g f (by linarith [j.2]) j.1 (by ring)
 have m:∀ t∈Icc (0:ℝ) 1,HasDerivWithinAt (Φ∘d) (Φ' (d t) (b - a)) (Icc 0 1) t :=fun t j=>((n (d t) (c t j)).mono l).comp_hasDerivWithinAt t
   (((((hDI t).const_sub 1).smul_const a).add ((hDI t).smul_const b)).congr_deriv
    (by simp [sub_eq_add_neg,add_comm])).hasDerivWithinAt c
 have h:=nHD m (fun t j=>((Φ' (d t)).le_opNorm _).trans (mRN (p (d t) (c t j)) (nNn _)))
  (cvI 0 1) (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
 have r:(Φ∘d) 0=Φ a:=by simp [d]
 have q:(Φ∘d) 1=Φ b:=by simp [d]
 rwa [r,q,show (1:ℝ) - 0=1 by norm_num,norm_one,mOn] at h
abbrev q3c (k:ℕ):=(Fin k→EucS ℝ (Fin 1))×Euc k
local instance instNACGTProd1 (k:ℕ):NACG (q3c k→L[ℝ]Euc k) :=cNG
local instance instNSTProd1 (k:ℕ):NSp ℝ (q3c k→L[ℝ]Euc k) :=cNS
local instance instNACGTProd2 (k:ℕ) : NACG (q3c k→L[ℝ]q3c k→L[ℝ]Euc k) :=cNG
local instance instNSTProd2 (k:ℕ) : NSp ℝ (q3c k→L[ℝ]q3c k→L[ℝ]Euc k) :=cNS
lemma q3d {k:ℕ} {W:Type u} [TopS W] [ChS (Half k) W] [IsMf (mH k) ∞ W] [MulA (Trs k) W] (n:CMD ((tM k).prod (mH k)) (mH k) ∞ (fun p:Trs k×W=>p.1•p.2))
  (a g:Trs k) (x₀ b:W) (c z:Euc k) {m:ℝ} (d:DifferentiableOn ℝ (fun p:q3c k=>ecH k b ((extChartAt (tM k) a).symm p.1•(ecH k x₀).symm p.2)) ((oBl (extChartAt (tM k) a a) m×ˢoBl c m) ∩
    (univ×ˢrgH k)))
  (t:g∈(extChartAt (tM k) a).source) (s:extChartAt (tM k) a g∈oBl (extChartAt (tM k) a a) m)
  (r:z∈oBl c m) (l:z∈rgH k) (x:z∈(ecH k x₀).target)
  (a0:g•(ecH k x₀).symm z∈(ecH k b).source) : (tcH k (g•(ecH k x₀).symm z) b (g•(ecH k x₀).symm z)).comp ((q2x g ((ecH k x₀).symm z):Euc k→L[ℝ]Euc k).comp (tcH k x₀ ((ecH k x₀).symm z)
     ((ecH k x₀).symm z))) =
  (fderivWithin ℝ (fun p:q3c k=>ecH k b ((extChartAt (tM k) a).symm p.1•(ecH k x₀).symm p.2)) ((oBl (extChartAt (tM k) a a) m×ˢoBl c m) ∩
    (univ×ˢrgH k))
   (extChartAt (tM k) a g,z)).comp (ContinuousLinearMap.inr ℝ _ _):=by
 let e:=extChartAt (tM k) a;let h:=ecH k x₀;let q:=ecH k b;have y:=(d (e g,z) ⟨⟨s,r⟩,trivial,l⟩).hasFDerivWithinAt
 have f:HFDW (fun w:Euc k=>q (g•h.symm w)) ((fderivWithin ℝ _ _ (e g,z)).comp (ContinuousLinearMap.inr ℝ _ _)) (rgH k) z :=((y.comp z
   ((hasFDerivAt_prodMk_right (e g) z).hasFDerivWithinAt.mono inter_subset_right) (fun w (hw:w∈oBl c m∩rgH k) =>⟨⟨s,hw.1⟩,trivial,hw.2⟩)).mono_of_mem_nhdsWithin
   (by
      rw [Set.inter_comm];exact iMN _ (Metric.isOpen_ball.mem_nhds r))).congr
   (fun w _=>by change q (g•h.symm w)=q (e.symm (e g)•h.symm w);rw [e.left_inv t]) (by change q (g•h.symm z)=q (e.symm (e g)•h.symm z);rw [e.left_inv t])
 have j:=q34 n g x₀ b (h.symm z) (h.map_target x) a0;rw [h.right_inv x] at j
 exact (j.fderivWithin (q2c k z l)).symm.trans (f.fderivWithin (q2c k z l))
lemma q3e {X Y:Type*} [TopS X] [SeminormedAddCommGroup Y]
   {K:Set X} (d:IsCompact K) (f:X→Y) (b:ContinuousOn f K) :
   ∃ C:ℝ,0≤C∧∀ x∈K, ‖f x‖ ≤ C:=by
 rcases K.eq_empty_or_nonempty with rfl | c
 · exact ⟨0,le_rfl,fun _ h=>h.elim⟩
 · obtain ⟨x₀,_,a⟩:=d.exists_isMaxOn c (continuous_norm.comp_continuousOn b);exact ⟨‖f x₀‖,nNn _,fun x e=>a e⟩
lemma q3f {k:ℕ} {Y:Type*} [NACG Y] [NSp ℝ Y]
  {d:Fin k→EucS ℝ (Fin 1)} {b:Euc k} {c M:ℝ} (h:0<c) (s:0≤M)
  {Φ : q3c k→Y} (j:DifferentiableOn ℝ Φ ((oBl d c×ˢoBl b c)∩(univ×ˢrgH k)))
  {a:Fin k→EucS ℝ (Fin 1)} (r:a∈oBl d (c/2)) (q:∀ w∈cBl b (c/2)∩rgH k,‖fderivWithin ℝ Φ ((oBl d c×ˢoBl b c)∩(univ×ˢrgH k)) (a,w)‖ ≤ M)
  {f e:Euc k} (l:f∈cBl b (c/2)∩rgH k)
  (m:e∈cBl b (c/2)∩rgH k) :
  ‖Φ (a,f) - Φ (a,e)‖ ≤ M * ‖f - e‖ := by
 let n:=ContinuousLinearMap.inr ℝ (Fin k→EucS ℝ (Fin 1)) (Euc k)
 have p:MapsTo (fun w:Euc k=>(a,w)) (oBl b c∩rgH k) ((oBl d c×ˢoBl b c)∩(univ×ˢrgH k)) :=fun _ g=>⟨⟨bSB (hLS h).le r,g.1⟩,trivial,g.2⟩
 exact q3b ((cvC b (c/2)).inter (q29 k)) (S:=oBl b c∩rgH k) (fun _ g=>⟨cSB (hLS h) g.1,g.2⟩)
  (Φ:=fun w=>Φ (a,w)) (Φ':=fun w=>(fderivWithin ℝ Φ _ (a,w)).comp n) (C:=M) (fun w g=>(j (a,w) (p (show w∈oBl b c∩rgH k from ⟨cSB (hLS h) g.1,g.2⟩))).hasFDerivWithinAt.comp
   w (hasFDerivAt_prodMk_right a w).hasFDerivWithinAt p)
  (fun w g=>ContinuousLinearMap.opNorm_le_bound _ s fun v =>((fderivWithin ℝ Φ _ (a,w)).le_opNorm (0,v)).trans
    (by
     simpa only [Prod.norm_mk,nZr,max_eq_right (nNn v)] using
     mRN (q w g) (nNn v))) l m
lemma q3g {k:ℕ} {c:Fin k→EucS ℝ (Fin 1)} {b:Euc k}
  {e:ℝ} (n:0<e) (f:b∈rgH k) {F:q3c k→Euc k} (hF:ContDiffOn ℝ ∞ F ((oBl c e×ˢoBl b e)∩(univ×ˢrgH k))) :
  let T:=(oBl c e×ˢoBl b e)∩(univ×ˢrgH k)
  ∃ M:ℝ,0≤M∧DifferentiableOn ℝ F T∧DifferentiableOn ℝ (fderivWithin ℝ F T) T ∧ ∀ a∈oBl c (e/2),∀ w∈cBl b (e/2)∩rgH k,‖fderivWithin ℝ F T (a,w)‖ ≤ M ∧
     ‖fderivWithin ℝ (fderivWithin ℝ F T) T (a,w)‖ ≤ M:=by
 intro T;have _:=f;have s:UniqueDiffOn ℝ T:=by
  rw [show T=(univ×ˢrgH k)∩(oBl c e×ˢoBl b e) from Set.inter_comm _ _];exact (uniqueDiffOn_univ.prod (q2c k)).inter (Metric.isOpen_ball.prod oOB)
 have d:ContDiffOn ℝ 1 (fderivWithin ℝ F T) T :=
  hF.fderivWithin s (m:=1) (by norm_cast:((1+1:ℕ∞ω)≤∞))
 let K:=cBl c (e/2)×ˢ(cBl b (e/2)∩rgH k);have l:IsCompact K:=(kCB _ _).prod ((kCB _ _).inter_right (mH k).isClosed_range)
 have t:K⊆T:=fun p x =>⟨⟨cSB (hLS n) x.1,cSB (hLS n) x.2.1⟩,trivial,x.2.2⟩;obtain ⟨q,g,j⟩:=q3e l _ (d.continuousOn.mono t)
 obtain ⟨r,_,h⟩:=q3e l _ ((d.continuousOn_fderivWithin s le_rfl).mono t)
 exact ⟨max q r,le_max_of_le_left g,hF.differentiableOn q27,d.differentiableOn one_ne_zero,fun a y w z =>⟨(j (a,w) ⟨bSC y,z⟩).trans (le_max_left _ _),
    (h (a,w) ⟨bSC y,z⟩).trans (le_max_right _ _)⟩⟩
lemma q3h {k:ℕ} {W:Type u} [TopS W] [ChS (Half k) W] [IsMf (mH k) ∞ W] [MulA (Trs k) W] (a5:CMD ((tM k).prod (mH k)) (mH k) ∞
   (fun p:Trs k×W=>p.1•p.2))
  (d:Trs k) (x₀ f:W) (b:Euc k) (a1:b∈(ecH k x₀).target)
  (a6:d•(ecH k x₀).symm b∈(ecH k f).source) :
  let e:=ecH k x₀;let eY:=ecH k f
  ∃ (Ug:Set (Trs k)) (r:ℝ) (M:ℝ),IsOpen Ug∧d∈Ug∧0<r∧0≤M ∧cBl b r∩rgH k⊆e.target ∧(∀ g∈Ug,∀ z∈cBl b r∩rgH k,g•e.symm z∈eY.source) ∧
   (∀ g∈Ug,∀ a∈cBl b r∩rgH k,∀ c∈cBl b r∩rgH k,‖eY (g•e.symm a) - eY (g•e.symm c)‖ ≤ M * ‖a - c‖) ∧ (∀ g∈Ug,∀ z∈cBl b r∩rgH k,‖(tcH k (g•e.symm z) f (g•e.symm z)).comp ((q2x g (e.symm z):Euc k→L[ℝ]Euc k).comp
      (tcH k x₀ (e.symm z) (e.symm z)))‖ ≤ M) ∧
   (∀ g∈Ug,∀ a∈cBl b r∩rgH k,∀ c∈cBl b r∩rgH k,‖(tcH k (g•e.symm a) f (g•e.symm a)).comp ((q2x g (e.symm a):Euc k→L[ℝ]Euc k).comp
        (tcH k x₀ (e.symm a) (e.symm a))) -
      (tcH k (g•e.symm c) f (g•e.symm c)).comp ((q2x g (e.symm c):Euc k→L[ℝ]Euc k).comp (tcH k x₀ (e.symm c) (e.symm c)))‖ ≤
     M * ‖a - c‖):=by
 intro e eY;let eG:=extChartAt (tM k) d;obtain ⟨ε,j,a3,a7⟩:=q33 a5 d x₀ f b a1 a6;obtain ⟨M,a2,s,t,a8⟩ :=q3g j (eTR x₀ a1) a7;let r:ℝ:=ε/2
 have hr:0<r:=hPs j;let Ug:Set (Trs k):=eG.source∩eG ⁻¹' oBl (eG d) r
 have a9:IsOpen Ug :=(cEO (I:=tM k) d).isOpen_inter_preimage (oES (I:=tM k) d) oOB;let Kz:Set (Euc k):=cBl b r∩rgH k
 have a0:Kz⊆e.target:=fun z x =>(a3 (eG d) z (mBS j) (cSB (hLS j) x.1) x.2).2.1;have q:∀ g∈Ug,∀ z∈Kz,g•e.symm z∈eY.source:=fun g n z x=>by
  have h:=(a3 (eG g) z (bSB (hLS j).le n.2) (cSB (hLS j) x.1) x.2).2.2;rwa [eG.left_inv n.1] at h
 let y:=ContinuousLinearMap.inr ℝ (Fin k→EucS ℝ (Fin 1)) (Euc k)
 have a4:∀ L:q3c k→L[ℝ]Euc k, ‖L.comp y‖ ≤ ‖L‖ := fun L =>
  ContinuousLinearMap.opNorm_le_bound _ (nNn L) fun v=>by
   simpa only [y,cCA,ContinuousLinearMap.inr_apply,Prod.norm_mk,nZr,max_eq_right (nNn v)] using L.le_opNorm (0,v)
 have hJ:∀ g∈Ug,∀ z∈Kz,(tcH k (g•e.symm z) f (g•e.symm z)).comp ((q2x g (e.symm z):Euc k→L[ℝ]Euc k).comp (tcH k x₀ (e.symm z) (e.symm z))) =
   (fderivWithin ℝ _ _ (eG g,z)).comp y:=fun g n z x =>
  q3d a5 d g x₀ f b z s n.1 (bSB (hLS j).le n.2) (cSB (hLS j) x.1) x.2 (a0 x) (q g n z x)
 refine ⟨Ug,r,M,a9,⟨mES d,mBS hr⟩,hr,a2,a0,q,
  fun g n a l c m=>by
   have hl:=q3f j a2 s n.2 (fun w hw=>(a8 _ n.2 w hw).1) l m;dsimp only at hl;rwa [eG.left_inv n.1] at hl,
  fun g n z x=>by rw [hJ g n z x];exact (a4 _).trans (a8 _ n.2 z x).1,
  fun g n a l c m=>by
   rw [hJ g n a l,hJ g n c m,← ContinuousLinearMap.sub_comp];exact (a4 _).trans (q3f j a2 t n.2 (fun w hw=>(a8 _ n.2 w hw).2) l m)⟩
lemma q3i {k:ℕ} (f e:Euc k→L[ℝ]Euc k→L[ℝ]ℝ) (a b:Euc k→L[ℝ]Euc k)
   {g c d:ℝ} (q:0≤g) (t:0≤c) (hd:0≤d) (j : ‖e‖ ≤ g) (h : ‖a‖ ≤ c) (n : ‖b‖ ≤ c)
   (y : ‖f - e‖ ≤ g*c*d) (r : ‖a - b‖ ≤ c*d) :
   ‖(((f.comp a).flip.comp a).flip - ((e.comp b).flip.comp b).flip)‖ ≤ (g*c*c*c+2*g*c*c)*d:=by
 have l:∀ (B:Euc k→L[ℝ]Euc k→L[ℝ]ℝ) (P Q:Euc k→L[ℝ]Euc k) (u v:Euc k),‖B (P u) (Q v)‖ ≤ ‖B‖ * ‖P‖ * ‖Q‖ * ‖v‖ * ‖u‖ := fun B P Q u v =>
   calc ‖B (P u) (Q v)‖ ≤ ‖B (P u)‖ * ‖Q v‖ := (B (P u)).le_opNorm _
     _≤(‖B‖ * ‖P u‖)*(‖Q‖ * ‖v‖) :=
         mul_le_mul (B.le_opNorm _) (Q.le_opNorm _) (nNn _) (by positivity)
     _≤(‖B‖ * (‖P‖ * ‖u‖))*(‖Q‖ * ‖v‖) :=mRN
          (mLN (P.le_opNorm u) (nNn B)) (by positivity)
     _ = ‖B‖ * ‖P‖ * ‖Q‖ * ‖v‖ * ‖u‖ := by ring
 refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u =>
   ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
 have m:f (a u) (a v) - e (b u) (b v) =(f - e) (a u) (a v)+e ((a - b) u) (a v)+e (b u) ((a - b) v):=by
   have h1:(f - e) (a u) (a v)=f (a u) (a v) - e (a u) (a v):=rfl;have h2:e ((a - b) u) (a v)=e (a u) (a v) - e (b u) (a v):=by
     change e (a u - b u) (a v)=_;rw [mSb];rfl
   have h3:e (b u) ((a - b) v)=e (b u) (a v) - e (b u) (b v) :=(e (b u)).map_sub (a v) (b v);rw [h1,h2,h3];ring
 change ‖f (a u) (a v) - e (b u) (b v)‖ ≤ _;rw [m];have s : ‖(f - e) (a u) (a v)‖ ≤ (g*c*c*c*d) * ‖u‖ * ‖v‖ :=(l (f - e) a a u v).trans <| by
     have p : ‖f - e‖ * ‖a‖ * ‖a‖ ≤ g*c*c*c*d :=
       (mul_le_mul (mul_le_mul y h (nNn _) (by positivity))
         h (nNn _) (by positivity)).trans_eq (by ring)
     exact (mRN (mRN p (nNn v))
       (nNn u)).trans_eq (by ring)
 have z : ‖e ((a - b) u) (a v)‖ ≤ (g*c*c*d) * ‖u‖ * ‖v‖ :=(l e (a - b) a u v).trans <| by
     have p : ‖e‖ * ‖a - b‖ * ‖a‖ ≤ g*c*c*d :=(mul_le_mul (mul_le_mul j r (nNn _) q)
         h (nNn _) (by positivity)).trans_eq (by ring)
     exact (mRN (mRN p (nNn v))
       (nNn u)).trans_eq (by ring)
 have x : ‖e (b u) ((a - b) v)‖ ≤ (g*c*c*d) * ‖u‖ * ‖v‖ :=(l e b (a - b) u v).trans <| by
     have p : ‖e‖ * ‖b‖ * ‖a - b‖ ≤ g*c*c*d :=(mul_le_mul (mul_le_mul j n (nNn _) q)
         r (nNn _) (by positivity)).trans_eq (by ring)
     exact (mRN (mRN p (nNn v))
       (nNn u)).trans_eq (by ring)
 calc ‖(f - e) (a u) (a v)+e ((a - b) u) (a v)+e (b u) ((a - b) v)‖
     ≤ ‖(f - e) (a u) (a v)‖ + ‖e ((a - b) u) (a v)‖ + ‖e (b u) ((a - b) v)‖ :=(nAL _ _).trans (add_le_add (nAL _ _) le_rfl)
   _≤(g*c*c*c*d) * ‖u‖ * ‖v‖ + (g*c*c*d) * ‖u‖ * ‖v‖ +(g*c*c*d) * ‖u‖ * ‖v‖ :=add_le_add (add_le_add s z) x
   _=(g*c*c*c+2*g*c*c)*d * ‖u‖ * ‖v‖ := by ring
lemma q3j (k:ℕ) (W:Type u) [TopS W] [ChS (Half k) W] [IsMf (mH k) ∞ W] [T2Space W] [CmpS W] : ∃ e:W→Euc k→L[ℝ]Euc k→L[ℝ]ℝ,(∀ b:W,ContDiffOn ℝ 1
      (fun w:Euc k =>
       let y:=(ecH k b).symm w;let D:=tcH k b y y;(((e y).comp D).flip.comp D).flip)
      (ecH k b).target) ∧
    (∀ x u v,e x u v=e x v u) ∧ (∀ x u,u≠0→0<e x u u) ∧
    (∀ x u,0≤e x u u) ∧ (∀ (f:Trs k→W) (u v:Trs k→Euc k),Continuous (fun a:Trs k=>(⟨f a,u a⟩:TBH k W)) →Continuous (fun a:Trs k=>(⟨f a,v a⟩:TBH k W)) →
      Continuous (fun a:Trs k=>e (f a) (u a) (v a))):=by
 have:SecondCountableTopology W:=q2h k W;obtain ⟨j,a0⟩ :=SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source (mH k) W
 let e:W→Euc k→L[ℝ]Euc k→L[ℝ]ℝ:=fun x =>
  ∑ᶠ c:W,j c x•q38 k (tcH k x c x)
 have l:∀ b:W,
    let g:=ecH k b
    let GRaw:Euc k→Euc k→L[ℝ]Euc k→L[ℝ]ℝ:=fun w =>
      let y:=g.symm w;let D:=tcH k b y y;(((e y).comp D).flip.comp D).flip
    ContDiffOn ℝ 1 GRaw g.target:=by
  intro b g GRaw d h;let q:=g.symm d;have az:q∈g.source:=g.map_target h;obtain ⟨U,a6,ac⟩:=j.locallyFinite q;let Fset:Finset W:=ac.toFinset
  have a7:∀ c:W,CDfW ℝ 1 (fun w:Euc k=>(j c (g.symm w)) •q38 k (tcH k b c (g.symm w)))
      g.target d:=fun c=>by
    by_cases aa:q∈tsupport (j c)
    · have a5:q∈(ecH k c).source:=by
       rw [eSr];exact a0 c aa
      have ah:CDfW ℝ 1 (fun w=>j c (g.symm w)) g.target d :=contMDiffWithinAt_iff_contDiffWithinAt.1
        ((((j c).contMDiff q).comp_contMDiffWithinAt d (dES (n:=∞) (I:=mH k) (x:=b) d h)).of_le (by norm_cast:(1:ℕ∞ω)≤∞))
      let as:atlas (Half k) W:=⟨chartAt (Half k) b,chart_mem_atlas _ _⟩;let ar:atlas (Half k) W:=⟨chartAt (Half k) c,chart_mem_atlas _ _⟩
      have a9:d∈(g.symm ≫ ecH k c).source :=⟨h,a5⟩
      have:IsMf (mH k) (1+1) W :=
       IsManifold.of_le (by norm_cast:((1+1:ℕ∞ω)≤∞))
      have ax:CDfW ℝ 1 (fderivWithin ℝ (ecH k c∘g.symm) (rgH k)) (g.symm ≫ ecH k c).source d :=
       contDiffOn_fderiv_coord_change (I:=mH k) (n:=1) as ar d a9
      have b8:CDfW ℝ 1 (fderivWithin ℝ (ecH k c∘g.symm) (rgH k))
        g.target d:=ax.mono_of_mem_nhdsWithin (by
         have ao:∀ᶠ w in nhdsWithin d g.target,g.symm w∈(ecH k c).source :=((cES b) d h).tendsto.eventually ((oES c).mem_nhds a5)
         filter_upwards [sMN,ao] with w an am
         exact ⟨an,am⟩)
      have aq:CDfW ℝ 1 (fun w=>tcH k b c (g.symm w)) g.target d :=
       b8.congr_of_eventuallyEq (by
        filter_upwards [sMN] with w hw
        change tcH k b c (g.symm w)=_;dsimp only [tcH];rw [tangentCoordChange_def,g.right_inv hw]) (by
          change tcH k b c q=_;dsimp only [tcH];rw [tangentCoordChange_def,g.right_inv h])
      exact ah.smul (((q3a k).of_le (by norm_cast:(1:ℕ∞ω)≤∞)).contDiffAt.comp_contDiffWithinAt d aq)
    · have al:∀ᶠ w in nhdsWithin d g.target,j c (g.symm w)=0:=by
       have ao:=((cES b) d h).tendsto.eventually (isClosed_tsupport (j c) |>.isOpen_compl.mem_nhds aa);filter_upwards [ao] with w hw
       exact image_eq_zero_of_notMem_tsupport hw
      exact (contDiffWithinAt_const (c:=(0:Euc k→L[ℝ]Euc k→L[ℝ]ℝ))).congr_of_eventuallyEq
       (al.mono fun w hw=>by ext u v;simp [hw]) (by
         have h0:j c q=0:=image_eq_zero_of_notMem_tsupport aa;ext u v;change j c q*_=0;rw [h0,zMl])
  have ab:CDfW ℝ 1 (fun w:Euc k => ∑ c∈Fset,(j c (g.symm w)) •q38 k (tcH k b c (g.symm w))) g.target d :=ContDiffWithinAt.sum fun c _=>a7 c
  have av:∀ w∈g.target,g.symm w∈U →GRaw w = ∑ c∈Fset,(j c (g.symm w)) •q38 k (tcH k b c (g.symm w)):=by
    intro w hw b0;let y:=g.symm w;have au:y∈g.source:=g.map_target hw;have ak:Function.support (fun c:W=>j c y•q38 k (tcH k y c y)) ⊆(Fset:Set W):=by
      intro c hc;have b4:j c y≠0:=fun h0=>hc (by dsimp only;rw [h0,zSm])
      exact ac.mem_toFinset.2 ⟨y,b4,b0⟩
    have ad:e y = ∑ c∈Fset,j c y•q38 k (tcH k y c y) :=finsum_eq_sum_of_support_subset _ ak;ext u v;change e y (tcH k b y y u) (tcH k b y y v)=_
    rw [ad];simp only [rSu,rSA,sEM,q39];refine fSc rfl fun c _ => ?_;by_cases h0:j c y=0
    · rw [h0,zMl,zMl]
    · have aw:y∈(ecH k c).source:=by
       rw [eSr];exact a0 c (subset_tsupport _ h0)
      rw [tCC ⟨⟨au,mES y⟩,aw⟩,tCC ⟨⟨au,mES y⟩,aw⟩]
  have ag:GRaw =ᶠ[nhdsWithin d g.target] (fun w:Euc k => ∑ c∈Fset,(j c (g.symm w)) •q38 k (tcH k b c (g.symm w))):=by
    filter_upwards [sMN,
      ((cES b) d h).tendsto.eventually a6] with w an am
    exact av w an am
  exact ab.congr_of_eventuallyEq ag (av d h (mem_of_mem_nhds a6))
 have a1:∀ x u v,e x u v=e x v u:=fun x u v=>by
  have s:(Function.support fun c:W =>j c x•q38 k (tcH k x c x)).Finite :=
    (j.locallyFinite.point_finite x).subset fun c hc h0=>hc (by dsimp only;rw [h0,zSm])
  have ad:e x = ∑ c∈s.toFinset,j c x•q38 k (tcH k x c x) :=finsum_eq_sum_of_support_subset _ s.coe_toFinset.ge;rw [ad];simp only [rSu,rSA,sEM,q39]
  exact fSc rfl fun c _=>by rw [real_inner_comm]
 have r:∀ x u,u≠0→0<e x u u:=fun x u hu=>by
  have s:(Function.support fun c:W =>j c x•q38 k (tcH k x c x)).Finite :=
    (j.locallyFinite.point_finite x).subset fun c hc h0=>hc (by dsimp only;rw [h0,zSm])
  have b6 : ∑ᶠ c:W,j c x=1:=j.sum_eq_one (mem_univ x);obtain ⟨p,ae⟩:∃ c:W,0<j c x:=j.exists_pos_of_mem (mem_univ x);have af:x∈(ecH k p).source:=by
    rw [eSr];exact a0 p (subset_tsupport _ ae.ne')
  have b3:tcH k x p x u≠0:=fun h0=>hu <| by
    have:=tCC (I:=mH k) (w:=x) (x:=p) (y:=x) (z:=x) (v:=u) ⟨⟨mES x,af⟩,mES x⟩;rw [h0,mZr,tCS (mES x)] at this;exact this.symm
  have a4:0<j p x *@inner ℝ (Euc k) _ (tcH k x p x u) (tcH k x p x u):=by
    rw [iSN];exact mPs ae (sq_pos_of_ne_zero (norm_ne_zero_iff.2 b3))
  have a3:p∈s.toFinset:=s.mem_toFinset.2 fun h0=>by
    have:=cAg (fun B:Euc k→L[ℝ]Euc k→L[ℝ]ℝ=>B u u) h0;simp only [rSA,_root_.zero_apply,sEM,q39] at this;linarith
  have ad:e x = ∑ c∈s.toFinset,j c x•q38 k (tcH k x c x) :=finsum_eq_sum_of_support_subset _ s.coe_toFinset.ge;rw [ad];simp only [rSu,rSA,sEM,q39]
  exact lTL a4 (Finset.single_le_sum (f:=fun c:W=>j c x*@inner ℝ (Euc k) _ (tcH k x c x u) (tcH k x c x u))
    (fun c _=>mul_nonneg (j.nonneg c x) real_inner_self_nonneg) a3)
 have a8:∀ x u,0≤e x u u:=fun x u=>by
  by_cases hu:u=0
  · subst hu;simp
  · exact (r x u hu).le
 have m:∀ (f:Trs k→W) (u v:Trs k→Euc k),Continuous (fun a=>(⟨f a,u a⟩:TBH k W)) →Continuous (fun a=>(⟨f a,v a⟩:TBH k W)) →
    Continuous (fun a=>e (f a) (u a) (v a)):=by
  intro f u v ay b5;rw [continuous_iff_continuousAt];intro a2;have ai:ContinuousAt f a2 :=(fCP (Euc k) (TSH k)).continuousAt.comp ay.continuousAt
  let b:=f a2;let g:=ecH k b;let t:=trivializationAt (Euc k) (TSH k) b
  let GRaw:Euc k→Euc k→L[ℝ]Euc k→L[ℝ]ℝ:=fun w =>
    let y:=g.symm w;let D:=tcH k b y y;(((e y).comp D).flip.comp D).flip
  have b2:ContinuousAt (fun a=>GRaw (g (f a))) a2 :=((l b).continuousOn (g b) (mET b)).tendsto.comp (tNW _ ((cEA b).comp ai).tendsto
       ((ai.eventually ((oES (I:=mH k) b).mem_nhds (mES b))).mono fun a ha=>g.map_source ha))
  have aj:ContinuousAt (fun a=>(t ⟨f a,u a⟩).2) a2 :=continuous_snd.continuousAt.comp ((t.continuousOn.continuousAt
       (t.open_source.mem_nhds (t.mem_source.2 (mCh (Half k) _)))).comp
       ay.continuousAt)
  have ap:ContinuousAt (fun a=>(t ⟨f a,v a⟩).2) a2 :=continuous_snd.continuousAt.comp ((t.continuousOn.continuousAt
       (t.open_source.mem_nhds (t.mem_source.2 (mCh (Half k) _)))).comp
       b5.continuousAt)
  refine ((b2.clm_apply aj).clm_apply ap).congr ?_
  filter_upwards [ai.eventually
    ((oES (I:=mH k) b).mem_nhds (mES b))] with a ha
  dsimp only [GRaw];simp only [g.left_inv ha,ContinuousLinearMap.flip_apply,cCA];have b1:tcH k b (f a) (f a) (t ⟨f a,u a⟩).2=u a:=by
    change tcH k b (f a) (f a) (tcH k (f a) b (f a) (u a))=u a;rw [tCC ⟨⟨mES _,ha⟩,mES _⟩,tCS (mES _)]
  have b7:tcH k b (f a) (f a) (t ⟨f a,v a⟩).2=v a:=by
    change tcH k b (f a) (f a) (tcH k (f a) b (f a) (v a))=v a;rw [tCC ⟨⟨mES _,ha⟩,mES _⟩,tCS (mES _)]
  rw [b1,b7]
 exact ⟨e,l,a1,r,a8,fun f u v=>m f u v⟩
lemma q3k {k:ℕ} {W:Type u} [TopS W] [ChS (Half k) W] [IsMf (mH k) ∞ W] [MulA (Trs k) W] (au:CMD ((tM k).prod (mH k)) (mH k) ∞
   (fun p:Trs k×W=>p.1•p.2))
  (a9:W→Euc k→L[ℝ]Euc k→L[ℝ]ℝ) (a3:∀ d:W,ContDiffOn ℝ 1 (fun w:Euc k =>
     let y:=(ecH k d).symm w;let D:=tcH k d y y;(((a9 y).comp D).flip.comp D).flip)
   (ecH k d).target)
  (x₀:W) (g₀:Trs k) :
  let c:=ecH k x₀;let e:=c x₀
  let Fgz:Trs k→Euc k→Euc k→L[ℝ]Euc k→L[ℝ]ℝ:=fun g z =>
   let x:=c.symm z;let D:=tcH k x₀ x x
   let bi:=(((a9 (g•x)).comp (q2x g x:Euc k→L[ℝ]Euc k)).flip.comp
     (q2x g x:Euc k→L[ℝ]Euc k)).flip
   ((bi.comp D).flip.comp D).flip
  ∃ (Ug:Set (Trs k)) (r:ℝ) (L:ℝ),IsOpen Ug∧g₀∈Ug∧0<r∧0≤L ∧cBl e r∩rgH k⊆c.target ∧ ∀ g∈Ug,∀ l∈cBl e r∩rgH k,∀ f∈cBl e r∩rgH k,
     ‖Fgz g l - Fgz g f‖ ≤ L * ‖l - f‖ := by
 intro c e Fgz;have al:e∈c.target:=mET x₀;let d:=g₀•x₀;let eY:=ecH k d;have b1:g₀•c.symm e∈eY.source:=by
  rw [c.left_inv (mES x₀)];exact mES d
 obtain ⟨Ug,ac,m,b9,aq,ak,af,ao,a4,am,aw,b4⟩ :=q3h au g₀ x₀ d e al b1
 let GRaw:Euc k→Euc k→L[ℝ]Euc k→L[ℝ]ℝ:=fun w =>
  let y:=eY.symm w;let D:=tcH k d y y;(((a9 y).comp D).flip.comp D).flip
 have a7:ContDiffOn ℝ 1 GRaw eY.target:=a3 d;let j:=eY d;have ah:j∈eY.target:=mET d;obtain ⟨VY,b8,a6⟩:=q2e (k:=k) d
 obtain ⟨b3,a5,bb⟩:=Metric.isOpen_iff.1 b8 j (a6.symm▸ah).1;let a1:=b3/2;have ag:0<a1:=hPs a5;let KY:=cBl j a1∩rgH k
 have b0:KY⊆eY.target:=fun w hw =>a6▸⟨bb (cSB (hLS a5) hw.1),hw.2⟩;let TY:=oBl j b3∩rgH k;have ai:TY⊆eY.target:=fun w hw=>a6▸⟨bb hw.1,hw.2⟩
 have be:UniqueDiffOn ℝ TY:=by
  rw [show TY=rgH k∩oBl j b3 from Set.inter_comm _ _];exact (q2c k).inter oOB
 have av:IsCompact KY :=(kCB j a1).inter_right (mH k).isClosed_range;have aj:KY.Nonempty:=⟨j,mCS ag.le,eTR d ah⟩
 obtain ⟨ad,_,aa⟩:=av.exists_isMaxOn aj (continuous_norm.comp_continuousOn (a7.continuousOn.mono b0))
 have az:ContinuousOn (fderivWithin ℝ GRaw TY) TY :=(a7.mono ai).continuousOn_fderivWithin be le_rfl
 obtain ⟨ae,_,ab⟩:=av.exists_isMaxOn aj (continuous_norm.comp_continuousOn (az.mono fun w hw=>⟨cSB (hLS a5) hw.1,hw.2⟩))
 let MG:=max ‖GRaw ad‖ ‖fderivWithin ℝ GRaw TY ae‖;have b7:0≤MG:=le_max_of_le_left (nNn _)
 have ay:∀ w∈KY, ‖GRaw w‖ ≤ MG:=fun w hw =>(aa hw : ‖GRaw w‖ ≤ ‖GRaw ad‖).trans (le_max_left _ _)
 have ar:∀ a∈KY,∀ b∈KY, ‖GRaw a - GRaw b‖ ≤ MG * ‖a - b‖ := by
  intro a ha b hb;have b2:Convex ℝ KY:=(cvC j a1).inter (q29 k);let γ : ℝ→Euc k:=fun t=>(1 - t)•b+t•a
  have a8:∀ t∈Icc (0:ℝ) 1, γ t∈KY:=fun t ht =>
   b2 hb ha (by linarith [ht.2]) ht.1 (by ring)
  have ba:∀ t∈Icc (0:ℝ) 1,HasDerivWithinAt (GRaw∘γ) (fderivWithin ℝ GRaw TY (γ t) (a - b)) (Icc 0 1) t:=by
   intro t ht;have bj : γ t∈TY :=⟨cSB (hLS a5) (a8 t ht).1,(a8 t ht).2⟩
   have hd:HFDW GRaw (fderivWithin ℝ GRaw TY (γ t)) KY (γ t) :=((a7.mono ai).differentiableOn one_ne_zero _ bj).hasFDerivWithinAt.mono
       (fun w hw=>⟨cSB (hLS a5) hw.1,hw.2⟩)
   have b5:HDA γ (a - b) t :=((((hDI t).const_sub 1).smul_const b).add
       ((hDI t).smul_const a)).congr_deriv (by simp [sub_eq_add_neg,add_comm])
   exact hd.comp_hasDerivWithinAt t b5.hasDerivWithinAt a8
  have h:=nHD ba (fun t ht=>((fderivWithin ℝ GRaw TY (γ t)).le_opNorm _).trans (mRN
       ((ab (a8 t ht) : ‖fderivWithin ℝ GRaw TY (γ t)‖ ≤ ‖fderivWithin ℝ GRaw TY ae‖).trans (le_max_right ‖GRaw ad‖ ‖fderivWithin ℝ GRaw TY ae‖)) (nNn _)))
   (cvI 0 1) (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  have bg:(GRaw∘γ) 0=GRaw b:=by simp [γ]
  have bd:(GRaw∘γ) 1=GRaw a:=by simp [γ]
  rw [bg,bd,show (1:ℝ) - 0=1 by norm_num,norm_one,mOn] at h
  exact h
 let Ug':Set (Trs k) :=
  {g∈Ug | g•x₀∈eY.source∧dist (eY (g•x₀)) j<a1/2}
 have ax:IsOpen Ug':=by
  have hc:Continuous (fun g:Trs k=>g•x₀) :=au.continuous.comp (continuous_id.prodMk cCt)
  have h1:IsOpen (Ug∩(fun g=>g•x₀) ⁻¹' eY.source) :=b9.inter ((oES (I:=mH k) d).preimage hc)
  have bh:ContinuousOn (fun g:Trs k=>dist (eY (g•x₀)) j) (Ug∩(fun g=>g•x₀) ⁻¹' eY.source) :=continuous_dist.comp_continuousOn
     (((cEO (I:=mH k) d).comp hc.continuousOn fun _ h=>h.2).prodMk cOC)
  convert bh.isOpen_inter_preimage h1 (isOpen_lt (cId (X:=ℝ)) (cCt (y:=a1/2))) using 1
  ext g;simp only [Ug',mem_inter_iff,mem_preimage];exact ⟨fun h=>⟨⟨h.1,h.2.1⟩,h.2.2⟩,fun h=>⟨h.1.1,h.1.2,h.2⟩⟩
 have an:g₀∈Ug':=⟨aq,mES d,by simp [j,d,ag]⟩
 let r:ℝ:=min ac ((a1/2)/(m+1));have hr:0<r:=lt_min ak (dPs (hPs ag) (by positivity))
 have n:cBl e r∩rgH k ⊆cBl e ac∩rgH k :=fun z hz=>⟨cSC (mLL _ _) hz.1,hz.2⟩;have a2:∀ g∈Ug',∀ z∈cBl e r∩rgH k,eY (g•c.symm z)∈KY:=by
  intro g hg z hz;have b6:=a4 g hg.1 z (n hz);refine ⟨Metric.mem_closedBall.2 ?_,eTR d (eY.map_source b6)⟩
  have as:e∈cBl e ac∩rgH k :=⟨mCS ak.le,eTR x₀ al⟩;have b5:dist (eY (g•c.symm z)) (eY (g•c.symm e))≤m*r:=by
   rw [dED];exact (am g hg.1 z (n hz) e as).trans (mLN (Metric.mem_closedBall.1 hz.1) af)
  have bk:m*r≤a1/2 :=
   calc m*r≤(m+1)*((a1/2)/(m+1)) :=
         mul_le_mul (by linarith) (mLR _ _) hr.le (by positivity)
     _=a1/2:=mul_div_cancel₀ _ (by positivity)
  rw [c.left_inv (mES x₀)] at b5;exact (dTR _ (eY (g•x₀)) _).trans (by linarith [hg.2.2])
 let J:Trs k→Euc k→Euc k→L[ℝ]Euc k:=fun g z =>
  (tcH k (g•c.symm z) d (g•c.symm z)).comp ((q2x g (c.symm z):Euc k→L[ℝ]Euc k).comp (tcH k x₀ (c.symm z) (c.symm z)))
 have ap:∀ g∈Ug',∀ z∈cBl e r∩rgH k,Fgz g z=(((GRaw (eY (g•c.symm z))).comp (J g z)).flip.comp (J g z)).flip:=by
  intro g hg z hz;have bf:g•c.symm z∈eY.source:=a4 g hg.1 z (n hz);ext u v;dsimp only [Fgz,GRaw,J]
  simp only [eY.left_inv bf,ContinuousLinearMap.flip_apply,cCA]
  have bc:∀ a:Euc k,tcH k d (g•c.symm z) (g•c.symm z) (tcH k (g•c.symm z) d (g•c.symm z) a)=a :=
   fun a=>by
     rw [tCC ⟨⟨mES _,bf⟩,mES _⟩,tCS (mES _)]
  exact congr_arg₂ (fun p q=>a9 (g•c.symm z) p q) (bc _).symm (bc _).symm
 refine ⟨Ug',r,MG*m*m*m+2*MG*m*m,
  ax,an,hr,by positivity,n.trans ao, ?_⟩
 intro g hg l a0 f s;rw [ap g hg l a0,ap g hg f s]
 exact q3i (GRaw (eY (g•c.symm l))) (GRaw (eY (g•c.symm f))) (J g l) (J g f) b7 af (nNn (l - f)) (ay _ (a2 g hg f s))
  (aw g hg.1 l (n a0)) (aw g hg.1 f (n s)) ((ar _ (a2 g hg l a0) _ (a2 g hg f s)).trans
   (by
       rw [mul_assoc];exact mLN (am g hg.1 l (n a0) f (n s)) b7))
  (b4 g hg.1 l (n a0) f (n s))
def q3l {k:ℕ} (D:Euc k→L[ℝ]Euc k) : (Euc k→L[ℝ]Euc k→L[ℝ]ℝ)→L[ℝ](Euc k→L[ℝ]Euc k→L[ℝ]ℝ) :=LinearMap.mkContinuous
  {
   toFun:=fun B=>((B.comp D).flip.comp D).flip
   map_add':=fun _ _=>rfl
   map_smul':=fun _ _=>rfl }
  (‖D‖ * ‖D‖) fun B =>
   ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u =>
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v =>
     calc ‖B (D u) (D v)‖ ≤ ‖B (D u)‖ * ‖D v‖ := (B (D u)).le_opNorm (D v)
       _ ≤ ‖B‖ * ‖D u‖ * ‖D v‖ :=mRN (B.le_opNorm (D u)) (nNn _)
       _ ≤ ‖B‖ * (‖D‖ * ‖u‖)*(‖D‖ * ‖v‖) :=mul_le_mul (mLN (D.le_opNorm u) (nNn B))
            (D.le_opNorm v) (nNn _) (by positivity)
       _ = ‖D‖ * ‖D‖ * ‖B‖ * ‖u‖ * ‖v‖ := by ring
lemma q3m {k:ℕ} {X:Type*} [TopS X] (F:X→Euc k→L[ℝ]Euc k→L[ℝ]ℝ) (h:∀ u v:Euc k,Continuous (fun a=>F a u v)):Continuous F:=by
 let b:=EuclideanSpace.basisFun (Fin (k+1)) ℝ
 refine (continuous_finsetSum Finset.univ fun i _ =>continuous_finsetSum Finset.univ fun j _ =>(h (b i) (b j)).smul
    (cCt (y:=(innerSL ℝ (b i)).smulRight (innerSL ℝ (b j))))).congr fun a => ?_
 ext u v
 have c:(∑ i:Fin (k+1), ∑ j:Fin (k+1),F a (b i) (b j) •(innerSL ℝ (b i)).smulRight (innerSL ℝ (b j))) u v = ∑ i:Fin (k+1), ∑ j:Fin (k+1),
    F a (b i) (b j)*(@inner ℝ (Euc k) _ (b i) u*@inner ℝ (Euc k) _ (b j) v):=by
  simp only [rSu,rSA,cSR,innerSL_apply_apply,sEM]
 change (∑ i:Fin (k+1), ∑ j:Fin (k+1),F a (b i) (b j) •(innerSL ℝ (b i)).smulRight (innerSL ℝ (b j))) u v=F a u v;rw [c]
 conv_rhs=>rw [← b.sum_repr' u,← b.sum_repr' v]
 simp only [map_sum,mSm,rSu,rSA,sEM];rw [Finset.sum_comm];refine fSc rfl fun i _ => ?_;rw [Finset.mul_sum];exact fSc rfl fun j _=>by ring
lemma exists_invariantMetric {k:ℕ} {W:Type u} [TopS W] [ChS (Half k) W] [IsMf (mH k) ∞ W] [MulA (Trs k) W] [T2Space W] [CmpS W]
  (a4:CMD ((tM k).prod (mH k)) (mH k) ∞ (fun p:Trs k×W=>p.1•p.2)) :
  Nonempty (q37 k W):=by
 obtain ⟨j,a5,a9,aa,ac,s⟩ :=q3j k W
 let Ktop:TopologicalSpace.PositiveCompacts (Trs k) :=
  ⟨⟨univ,isCompact_univ⟩,by rw [interior_univ];exact univ_nonempty⟩
 let _:MeasurableSpace (Trs k):=borel (Trs k);have:BorelSpace (Trs k):=⟨rfl⟩;let f:Measure (Trs k):=Measure.haarMeasure Ktop
 have ao:Measure.IsMulLeftInvariant f:=Measure.isMulLeftInvariant_haarMeasure Ktop;have t:f univ=1:=Measure.haarMeasure_self (K₀:=Ktop)
 have ak:IsProbabilityMeasure f:=⟨t⟩
 let a1:Trs k→W→Euc k→L[ℝ]Euc k→L[ℝ]ℝ:=fun g x =>
  (((j (g•x)).comp (q2x g x:Euc k→L[ℝ]Euc k)).flip.comp (q2x g x:Euc k→L[ℝ]Euc k)).flip
 have b:∀ x:W,Continuous (fun g:Trs k=>a1 g x):=fun x=>by
  have ag:∀ u v:Euc k,Continuous (fun g:Trs k=>a1 g x u v):=fun u v =>s (fun g:Trs k=>g•x) (fun g=>(q2x g x u:TSH k (g•x)))
     (fun g=>(q2x g x v:TSH k (g•x))) ((q35 a4).comp (continuous_id.prodMk (cCt (y:=(⟨x,u⟩:TBH k W)))))
     ((q35 a4).comp (continuous_id.prodMk (cCt (y:=(⟨x,v⟩:TBH k W)))))
  exact q3m (fun g=>a1 g x) ag
 let a0:W→Euc k→L[ℝ]Euc k→L[ℝ]ℝ:=fun x => ∫ g:Trs k,a1 g x ∂f;have a:∀ x u v,a0 x u v = ∫ g:Trs k,j (g•x) (q2x g x u) (q2x g x v) ∂f:=by
  intro x u v;have ae:Integrable (fun g=>a1 g x) f:=(b x).integrable_of_hasCompactSupport (hKC _);have h1:=ContinuousLinearMap.integral_apply ae u
  have an:Integrable (fun g=>a1 g x u) f :=((b x).clm_apply cCt).integrable_of_hasCompactSupport (hKC _)
  have h2:=ContinuousLinearMap.integral_apply an v;dsimp only [a0];rw [h1,h2];rfl
 refine ⟨{
  g:=a0
  symm:=fun x u v=>by
   rw [a,a];exact integral_congr_ae (Eventually.of_forall fun g=>a9 _ _ _)
  nonneg:=fun x u=>by
   rw [a];exact integral_nonneg fun g=>ac _ _
  pos:=fun x u hu=>by
   rw [a];have ap:Continuous (fun g:Trs k=>j (g•x) (q2x g x u) (q2x g x u)) :=((b x).clm_apply cCt).clm_apply cCt
   obtain ⟨c,_,aq⟩:=isCompact_univ.exists_isMinOn univ_nonempty ap.continuousOn
   have ar:0<j (c•x) (q2x c x u) (q2x c x u) :=aa _ _ (fun h0=>hu ((q32 a4 c x).1 (h0.trans (q2x c x:Euc k→L[ℝ]Euc k).map_zero.symm)))
   have aj : ∫ _:Trs k,j (c•x) (q2x c x u) (q2x c x u) ∂f ≤ ∫ g:Trs k,j (g•x) (q2x g x u) (q2x g x u) ∂f :=integral_mono (integrable_const _)
       (ap.integrable_of_hasCompactSupport (hKC _)) (fun g=>aq (mem_univ g))
   rw [integral_const] at aj;have h1:f.real univ=1:=by simp [Measure.real,t]
   rw [h1,oSm] at aj;exact lTL ar aj
  inv:=fun h x u v=>by
   have hL:=a (h•x) (q2x h x u) (q2x h x v);have hR:=a x u v;change a0 (h•x) _ _=a0 x u v;rw [hL,hR]
   have b0:(fun g:Trs k =>j (g•(h•x)) (q2x g (h•x) (q2x h x u)) (q2x g (h•x) (q2x h x v))) =(fun g:Trs k =>
       j ((h*g)•x) (q2x (h*g) x u) (q2x (h*g) x v)):=by
     ext g;have hm:g*h=h*g:=mul_comm g h;have b1:(q2x g (h•x) (q2x h x u):Euc k)=q2x (h*g) x u:=by
       rw [← hm];exact (dCF (q2z a4 g h x) u).symm
     have az:(q2x g (h•x) (q2x h x v):Euc k)=q2x (h*g) x v:=by
       rw [← hm];exact (dCF (q2z a4 g h x) v).symm
     exact (congr_arg₂ (fun p q=>j (g•(h•x)) p q) b1 az).trans
       (by rw [← mul_smul g h x,hm])
   rw [b0];exact integral_mul_left_eq_self (fun g:Trs k=>j (g•x) (q2x g x u) (q2x g x v)) h
  chart_lip:=fun x₀=>by
   let d:=ecH k x₀;let a2:=d x₀;have ay:a2∈d.target:=mET x₀
   let Fgz:Trs k→Euc k→Euc k→L[ℝ]Euc k→L[ℝ]ℝ:=fun g z =>
     let x:=d.symm z;let D:=tcH k x₀ x x;(((a1 g x).comp D).flip.comp D).flip
   have as:=q3k a4 j a5 x₀
   choose Ug al Lfn av ax aw au ai af using as
   obtain ⟨F,ad⟩:=isCompact_univ.elim_finite_subcover Ug av (fun g _=>mem_iUnion.2 ⟨g,ax g⟩);have a3:F.Nonempty:=by
     obtain ⟨g,hg,_⟩:∃ g∈F,(1:Trs k)∈Ug g:=by simpa using ad (mem_univ 1)
     exact ⟨g,hg⟩
   let r:ℝ:=F.inf' a3 al;have hr:0<r:=(Finset.lt_inf'_iff a3).2 fun g _=>aw g;let L:ℝ:=F.sup' a3 Lfn
   have hL:0≤L:=(au a3.choose).trans (Finset.le_sup' Lfn a3.choose_spec)
   have n:∀ g∈F,cBl a2 r∩rgH k ⊆cBl a2 (al g)∩rgH k :=fun g hg z hz=>⟨cSC (Finset.inf'_le al hg) hz.1,hz.2⟩
   have ah:cBl a2 r∩rgH k⊆d.target :=(n _ a3.choose_spec).trans (ai _);refine ⟨r,hr,L,hL,ah,fun e a6 l a7 => ?_⟩
   have b2:∀ g:Trs k, ‖Fgz g e - Fgz g l‖ ≤ L * ‖e - l‖ := fun g=>by
     obtain ⟨c,a8,am⟩:∃ c∈F,g∈Ug c:=by simpa using ad (mem_univ g)
     exact (af c g am e (n c a8 a6) l (n c a8 a7)).trans (mRN (Finset.le_sup' Lfn a8) (nNn _))
   have m:∀ z∈cBl a2 r∩rgH k,
       Integrable (fun g=>Fgz g z) f:=fun z _=>by
     let x:=d.symm z;let D:=tcH k x₀ x x;exact ((q3l D).continuous.comp (b x)).integrable_of_hasCompactSupport (hKC _)
   have ab:∀ z∈cBl a2 r∩rgH k,
       (let x:=d.symm z;let D:=tcH k x₀ x x
        (((a0 x).comp D).flip.comp D).flip) = ∫ g:Trs k,Fgz g z ∂f:=by
     intro z hz;ext u v;let D:=tcH k x₀ (d.symm z) (d.symm z)
     have ae:Integrable (fun g=>a1 g (d.symm z)) f :=(b (d.symm z)).integrable_of_hasCompactSupport (hKC _);have h0:=(q3l D).integral_comp_comm ae
     exact dCF (dCF h0.symm u) v
   change ‖(let x:=d.symm e;let D:=tcH k x₀ x x
           (((a0 x).comp D).flip.comp D).flip) -
          (let x:=d.symm l;let D:=tcH k x₀ x x
           (((a0 x).comp D).flip.comp D).flip)‖ ≤ _
   rw [ab e a6,ab l a7,← integral_sub (m e a6) (m l a7)]
   calc ‖∫ g:Trs k,(Fgz g e - Fgz g l) ∂f‖
       ≤ ∫ g:Trs k, ‖Fgz g e - Fgz g l‖ ∂f:=norm_integral_le_integral_norm _
     _ ≤ ∫ _:Trs k,L * ‖e - l‖ ∂f :=integral_mono (((m e a6).sub (m l a7)).norm) (integrable_const _) b2
     _=L * ‖e - l‖ := by
         rw [integral_const];have h1:f.real univ=1:=by simp [Measure.real,t]
         rw [h1,oSm]
 }⟩
lemma q37.continuous_eval {k:ℕ} {W:Type u} [TopS W] [ChS (Half k) W] [IsMf (mH k) ∞ W] [MulA (Trs k) W] {X:Type*} [TopS X]
  (n:q37 k W) (f:X→W) (u v:X→Euc k) (hu:Continuous (fun a=>(⟨f a,u a⟩:TBH k W)))
  (hv:Continuous (fun a=>(⟨f a,v a⟩:TBH k W))) :
  Continuous (fun a=>n.g (f a) (u a) (v a)):=by
 rw [continuous_iff_continuousAt];intro d;have e:ContinuousAt f d :=(fCP (Euc k) (TSH k)).continuousAt.comp hu.continuousAt;let x₀:=f d
 let b:=ecH k x₀;let c:=trivializationAt (Euc k) (TSH k) x₀
 let G:Euc k→Euc k→L[ℝ]Euc k→L[ℝ]ℝ:=fun z =>
  let x:=b.symm z;let D:=tcH k x₀ x x;(((n.g x).comp D).flip.comp D).flip
 obtain ⟨r,hr,L,a2,_,h⟩:=n.chart_lip x₀;have m:ContinuousWithinAt (G:Euc k→Euc k→L[ℝ]Euc k→L[ℝ]ℝ) (cBl (b x₀) r∩rgH k) (b x₀):=by
  refine Metric.continuousWithinAt_iff.2 fun ε a1 => ?_;refine ⟨ε/(L+1),dPs a1 (by linarith),fun z hz l => ?_⟩
  rw [dED] at l ⊢;have a0:b x₀∈cBl (b x₀) r∩rgH k :=⟨mCS hr.le,eTR x₀ (mET x₀)⟩
  calc ‖G z - G (b x₀)‖ ≤ L * ‖z - b x₀‖ := h z hz (b x₀) a0
    _≤(L+1) * ‖z - b x₀‖ := mRN (by linarith) (nNn _)
    _<(L+1)*(ε/(L+1)):=mul_lt_mul_of_pos_left l (by linarith [‹0≤L›])
    _=ε:=mul_div_cancel₀ _ (by linarith [‹0≤L›])
 have j:ContinuousAt (fun a=>b (f a)) d:=(cEA x₀).comp e
 have s:ContinuousAt (fun a=>G (b (f a))) d :=
  m.tendsto.comp (tNW _ j.tendsto (by
    filter_upwards [j.eventually (bMN (b x₀) hr),e.eventually ((oES (I:=mH k) x₀).mem_nhds (mES (I:=mH k) x₀))]
      with a ha1 ha2
    exact ⟨bSC ha1,eTR x₀ (b.map_source ha2)⟩))
 have t:ContinuousAt (fun a=>(c ⟨f a,u a⟩).2) d :=continuous_snd.continuousAt.comp ((c.continuousOn.continuousAt
    (c.open_source.mem_nhds (c.mem_source.2 (mCh (Half k) _)))).comp
    hu.continuousAt)
 have y:ContinuousAt (fun a=>(c ⟨f a,v a⟩).2) d :=continuous_snd.continuousAt.comp ((c.continuousOn.continuousAt
    (c.open_source.mem_nhds (c.mem_source.2 (mCh (Half k) _)))).comp
    hv.continuousAt)
 refine ((s.clm_apply t).clm_apply y).congr ?_
 filter_upwards [e.eventually
  ((oES (I:=mH k) x₀).mem_nhds (mES (I:=mH k) x₀))] with a ha
 dsimp only [G];simp only [b.left_inv ha,ContinuousLinearMap.flip_apply,cCA]
 have h1:∀ w:Euc k,tcH k x₀ (f a) (f a)
      (tcH k (f a) x₀ (f a) w)=w:=fun w=>by
  rw [tCC ⟨⟨mES _,ha⟩,mES _⟩,tCS (mES _)]
 exact congr_arg₂ (fun p q=>n.g (f a) p q) (h1 (u a)) (h1 (v a))
def q3n {k:ℕ} {W:Type u} [TopS W] [ChS (Half k) W] [MulA (Trs k) W] (x:W):(Fin k→ℝ)→L[ℝ]Euc k :=
 mfderiv 𝓘(ℝ,Fin k→ℝ) (mH k) (fun s:Fin k→ℝ=>q2i k s•x) 0
lemma q3o {k:ℕ} {W:Type u} [TopS W] [ChS (Half k) W] [MulA (Trs k) W] (a:CMD ((tM k).prod (mH k)) (mH k) ∞ (fun p:Trs k×W=>p.1•p.2)) (x:W) :
  HMFD 𝓘(ℝ,Fin k→ℝ) (mH k) (fun s:Fin k→ℝ=>q2i k s•x) 0 (q3n x) :=
 (((q2v a x) 0).mdifferentiableAt q27).hasMFDerivAt
lemma q3p {k:ℕ} {W:Type u} [TopS W] [ChS (Half k) W] [MulA (Trs k) W] (d:CMD ((tM k).prod (mH k)) (mH k) ∞
   (fun p:Trs k×W=>p.1•p.2)) (x:W) (v:Fin k→ℝ) (a:ℝ) :
  HMFD 𝓘(ℝ,ℝ) (mH k) (fun t:ℝ=>q2i k (t•v)•x) a ((cLI ℝ ℝ).smulRight (q3n (q2i k (a•v)•x) v)):=by
 let y:=q2i k (a•v)•x;have l:HMFD 𝓘(ℝ,Fin k→ℝ) (mH k) (fun s:Fin k→ℝ=>q2i k s•y) 0 (q3n y) :=q3o d y
 have f:HFD (fun t:ℝ=>(t - a)•v) ((cLI ℝ ℝ).smulRight v) a:=by
  have j:HDA (fun t:ℝ=>(t - a)•v) v a:=by
   simpa using ((hDI a).sub_const a).smul_const v
  exact j.hasFDerivAt
 have b:HMFD 𝓘(ℝ,ℝ) 𝓘(ℝ,Fin k→ℝ) (fun t:ℝ=>(t - a)•v) a ((cLI ℝ ℝ).smulRight v) :=f.hasMFDerivAt
 have h:HMFD 𝓘(ℝ,Fin k→ℝ) (mH k) (fun s:Fin k→ℝ=>q2i k s•y) ((a - a)•v) (q3n y):=by
  rw [sSf,zSm];exact l
 have c:=h.comp a b;have g:(fun s:Fin k→ℝ=>q2i k s•y)∘(fun t:ℝ=>(t - a)•v) =(fun t:ℝ=>q2i k (t•v)•x):=by
  ext t;dsimp [y];rw [← mul_smul,← q2k,show (t - a)•v+a•v=t•v by
   rw [sub_smul,sub_add_cancel]]
 have e:(q3n y:(Fin k→ℝ)→L[ℝ]Euc k).comp ((cLI ℝ ℝ).smulRight v) =(cLI ℝ ℝ).smulRight (q3n y v:Euc k):=by
  ext1;simp
 exact (g▸c).congr_mfderiv e
lemma q3q {k:ℕ} {W:Type u} [TopS W] [ChS (Half k) W] [MulA (Trs k) W] (a:CMD ((tM k).prod (mH k)) (mH k) ∞ (fun p:Trs k×W=>p.1•p.2))
  (h:Trs k) (x:W) (v:Fin k→ℝ) : (q2x h x:Euc k→L[ℝ]Euc k) (q3n x v)=q3n (h•x) v:=by
 have g:HMFD 𝓘(ℝ,Fin k→ℝ) (mH k) (fun s:Fin k→ℝ=>q2i k s•x) 0 (q3n x):=q3o a x
 have e:HMFD (mH k) (mH k) (fun y:W=>h•y) (q2i k 0•x) (q2x h (q2i k 0•x)) :=(((q2u a h) _).mdifferentiableAt q27).hasMFDerivAt;have b:=e.comp 0 g
 have d:((fun y:W=>h•y)∘fun s:Fin k→ℝ=>q2i k s•x) =(fun s:Fin k→ℝ=>q2i k s•(h•x)):=by
  ext s;simp only [fCp,← mul_smul,mul_comm h]
 have j:HMFD 𝓘(ℝ,Fin k→ℝ) (mH k) (fun s:Fin k→ℝ=>q2i k s•(h•x)) 0 (q3n (h•x)) :=q3o a (h•x);rw [d] at b
 have c:((q2x h (q2i k 0•x):Euc k→L[ℝ]Euc k).comp (q3n x)) v =q3n (h•x) v:=by
  exact dCF (b.mfderiv.symm.trans j.mfderiv) v
 have l:q2i k 0•x=x:=by rw [q2j,oSm]
 have f:(q2x h (q2i k 0•x):Euc k→L[ℝ]Euc k)=(q2x h x:Euc k→L[ℝ]Euc k):=by
  rw [l]
 change (q2x h x:Euc k→L[ℝ]Euc k) (q3n x v)=q3n (h•x) v;rw [← f];exact c
lemma q3r:HMFD 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (fun t:ℝ=>2*rPi*t) 0 ((2*rPi)•cLI ℝ ℝ) :=((((hDI (0:ℝ)).const_mul (2*rPi)).congr_deriv (mOn _)).hasFDerivAt.congr_fderiv
  (cEx fun r=>by simp [mul_comm])).hasMFDerivAt
lemma q3s {k:ℕ} (g:Trs k) (j:Fin k) : CMD 𝓘(ℝ,ℝ) (tM k) ∞ (fun t:ℝ=>g*update (1:Trs k) j (Circle.exp t)) :=
 q2p fun l=>by
  by_cases a:l=j
  · subst a
    exact ((contMDiff_const (I := 𝓘(ℝ,ℝ)) (c:=g l)).mul contMDiff_circleExp).congr
     fun t=>by simp
  · simpa [a] using contMDiff_const (c:=g l)
lemma q3t {k:ℕ} (g:Trs k) (j:Fin k) (t:ℝ) : q2i k (t•Pi.single j 1)*g =g*update (1:Trs k) j (Circle.exp (2*rPi*t)):=by
 rw [mul_comm];congr 1;funext l;by_cases a:l=j
 · subst a;simp [q2i]
 · simp [q2i,a]
lemma q3u {k:ℕ} {W:Type u} [TopS W] [ChS (Half k) W]
  {c:ℝ→Trs k} {a:Trs k→W} {g:Trs k} (e:CMD 𝓘(ℝ,ℝ) (tM k) ∞ c)
  (d:CMD (tM k) (mH k) ∞ a) (b:c 0=g) :
  HMFD 𝓘(ℝ,ℝ) (mH k) (a∘c∘fun t:ℝ=>2*rPi*t) 0 ((mfderiv (tM k) (mH k) a g).comp ((mfderiv 𝓘(ℝ,ℝ) (tM k) c 0).comp ((2*rPi) • .id ℝ ℝ))) :=
 HasMFDerivAt.comp (0:ℝ) (show HMFD (tM k) (mH k) a (c (2*rPi*0)) _ by
   rw [mZe,b];exact ((d g).mdifferentiableAt q27).hasMFDerivAt)
  (HasMFDerivAt.comp (0:ℝ) (show HMFD 𝓘(ℝ,ℝ) (tM k) c (2*rPi*0) _ by
    rw [mZe];exact ((e 0).mdifferentiableAt q27).hasMFDerivAt)
   q3r)
lemma q3v {k:ℕ} {W:Type u} [TopS W] [ChS (Half k) W] [MulA (Trs k) W] (f:CMD ((tM k).prod (mH k)) (mH k) ∞ (fun p:Trs k×W=>p.1•p.2))
  {a:Trs k→W} (r:IBI k a) (b:∀ g h:Trs k,g•a h=a (g*h))
  (g:Trs k) (j:Fin k) :
  q3n (a g) (Pi.single j 1) =(2*rPi)•mfderiv (tM k) (mH k) a g (tLF k g j):=by
 have h1:HMFD 𝓘(ℝ,ℝ) (mH k) (fun t:ℝ=>q2i k (t•Pi.single j 1)•a g) 0 ((cLI ℝ ℝ).smulRight (q3n (a g) (Pi.single j 1))):=by
  have h:=q3p f (a g) (Pi.single j 1) 0;rw [zSm,q2j,oSm] at h;exact h
 let c:ℝ→Trs k:=fun t=>g*update (1:Trs k) j (Circle.exp t);have d:CMD 𝓘(ℝ,ℝ) (tM k) ∞ c:=q3s g j;have s:c 0=g:=by
  funext l;dsimp only [c,Pi.mul_apply];by_cases e:l=j
  · subst e;rw [update_self,cEZ,mOn]
  · rw [update_of_ne e];exact mOn (g l)
 have y:=q3u d r.1 s;have n:(a∘c∘fun t:ℝ=>2*rPi*t) =(fun t:ℝ=>q2i k (t•Pi.single j 1)•a g) :=funext fun t=>(b _ g▸cAg a (q3t g j t)).symm;rw [n] at y
 have q:=dCF (h1.mfderiv.symm.trans y.mfderiv) (1:ℝ);have hL:((cLI ℝ ℝ).smulRight (q3n (a g) (Pi.single j 1))) (1:ℝ) =q3n (a g) (Pi.single j 1):=by
  rw [cSR,ContinuousLinearMap.id_apply,oSm]
 have z:((mfderiv (tM k) (mH k) a g).comp ((mfderiv 𝓘(ℝ,ℝ) (tM k) c 0).comp ((2*rPi) • .id ℝ ℝ))) (1:ℝ) =
    (2*rPi)•mfderiv (tM k) (mH k) a g (tLF k g j):=by
  have x:(((2*rPi)•cLI ℝ ℝ) (1:ℝ):ℝ)=(2*rPi)•(1:ℝ):=rfl;have m:(mfderiv 𝓘(ℝ,ℝ) (tM k) c 0) ((2*rPi)•(1:ℝ)) =(2*rPi)•tLF k g j:=mSm _ (2*rPi) (1:ℝ)
  change (mfderiv (tM k) (mH k) a g) ((mfderiv 𝓘(ℝ,ℝ) (tM k) c 0) (((2*rPi)•cLI ℝ ℝ) (1:ℝ)))=_;rw [x,m,mSm]
 exact hL.symm.trans (q.trans z)
lemma q3w {k:ℕ} {E:Type} [NACG E] [NSp ℝ E]
  {W:Type u} [TopS W] [ChS (Half k) W]
  {f:E→W} {x:W} (b:f 0=x) {L:E→L[ℝ]Euc k} (a:HMFD 𝓘(ℝ,E) (mH k) f 0 L) :
  HFD (ecH k x∘f) L 0:=by
 subst b;have h:=hasFDerivWithinAt_iff_tendsto.1 a.2
 exact hasFDerivAt_iff_tendsto.2 (h.comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_id,Eventually.of_forall fun c=>⟨c,rfl⟩⟩))
lemma q3x {k:ℕ} {W:Type u} [TopS W] [ChS (Half k) W] [IsMf (mH k) ∞ W] [MulA (Trs k) W] (c:CMD ((tM k).prod (mH k)) (mH k) ∞ (fun p:Trs k×W=>p.1•p.2))
  (x₀ x:W) (h:x∈(ecH k x₀).source) :
  HFD (fun s:Fin k→ℝ=>ecH k x₀ (q2i k s•x)) ((tcH k x x₀ x).comp (q3n x)) 0:=by
 let a:=ecH k x₀;let b:=ecH k x
 have e:HFD (b∘fun s:Fin k→ℝ=>q2i k s•x) (q3n x) 0 :=
  q3w (by rw [q2j,oSm]) (q3o c x)
 have d:∀ᶠ s in nhds (0:Fin k→ℝ),q2i k s•x∈b.source :=(q2v c x).continuous.continuousAt.eventually ((oES (I:=mH k) x).mem_nhds
    (by
     change q2i k 0•x∈b.source;rw [q2j,oSm];exact mES x))
 have g:HFDW (a∘b.symm) (tcH k x x₀ x) (rgH k) (b x) :=hTC ⟨mES x,h⟩
 have f:HFDW (a∘b.symm) (tcH k x x₀ x) (rgH k) ((b∘fun s:Fin k→ℝ=>q2i k s•x) 0):=by
  simpa only [fCp,q2j,oSm] using g
 dsimp only [HFD];rw [← hasFDerivWithinAt_univ]
 exact (q2g f e.hasFDerivWithinAt
  (by
    filter_upwards [nhL d] with s j
    exact eTR x (b.map_source j))).congr_of_eventuallyEq
  (by
    filter_upwards [nhL d] with s j
    change a (q2i k s•x)=a (b.symm (b (q2i k s•x)));rw [b.left_inv j])
  (by
    change a (q2i k 0•x)=a (b.symm (b (q2i k 0•x)));rw [q2j,oSm,b.left_inv (mES x)])
lemma q3y {k:ℕ} {W:Type u} [TopS W] [ChS (Half k) W] [IsMf (mH k) ∞ W] [MulA (Trs k) W] (j:CMD ((tM k).prod (mH k)) (mH k) ∞
   (fun p:Trs k×W=>p.1•p.2)) (x₀:W) :
  let a:=ecH k x₀
  ∃ c:ℝ,0<c ∧(∀ s z,s∈oBl (0:Fin k→ℝ) c→z∈oBl (a x₀) c →z∈rgH k →z∈a.target∧q2i k s•a.symm z∈a.source) ∧
   ContDiffOn ℝ ∞ (fun p:(Fin k→ℝ)×Euc k=>a (q2i k p.1•a.symm p.2)) ((oBl (0:Fin k→ℝ) c×ˢoBl (a x₀) c) ∩(univ×ˢrgH k)):=by
 intro a;obtain ⟨VX,y,e⟩:=q2e (k:=k) x₀
 have f:Continuous (fun q : ↥((univ:Set (Fin k→ℝ))×ˢa.target) =>q2i k q.1.1•a.symm q.1.2) :=(q2w j).continuous.comp ((continuous_fst.comp cSV).prodMk
    ((cES x₀).comp_continuous (continuous_snd.comp cSV) fun q=>q.2.2))
 obtain ⟨h,g,b⟩:=isOpen_induced_iff.1 ((oES (I:=mH k) x₀).preimage f);have a1:((0:Fin k→ℝ),a x₀)∈(univ:Set (Fin k→ℝ))×ˢa.target :=⟨trivial,mET x₀⟩
 have a3:((0:Fin k→ℝ),a x₀)∈h∩(univ×ˢVX):=by
  refine ⟨?_,trivial,(e.symm▸mET x₀).1⟩;change (⟨(0,a x₀),a1⟩ : ↥(univ×ˢa.target))∈Subtype.val ⁻¹' h;rw [b];change q2i k 0•a.symm (a x₀)∈a.source
  rw [q2j,oSm,a.left_inv (mES x₀)];exact mES x₀
 obtain ⟨c,a4,m⟩ :=Metric.isOpen_iff.1 (g.inter (isOpen_univ.prod y)) (0,a x₀) a3
 have d:∀ s z,s∈oBl (0:Fin k→ℝ) c→z∈oBl (a x₀) c →z∈rgH k→z∈a.target∧q2i k s•a.symm z∈a.source:=by
  intro s z hs hz a2;have hm:=m (show dist (s,z) (0,a x₀)<c from max_lt hs hz);have a0:z∈a.target:=e▸⟨hm.2.2,a2⟩;refine ⟨a0, ?_⟩
  change (⟨(s,z),⟨trivial,a0⟩⟩ : ↥(univ×ˢa.target)) ∈ (fun q : ↥(univ×ˢa.target)=>q2i k q.1.1•a.symm q.1.2) ⁻¹' a.source;rw [← b];exact hm.1
 refine ⟨c,a4,d,fun p hp => ?_⟩
 let T:=(oBl (0:Fin k→ℝ) c×ˢoBl (a x₀) c) ∩
  (univ×ˢrgH k)
 have t:=d p.1 p.2 hp.1.1 hp.1.2 hp.2.2
 have l:CMDW 𝓘(ℝ,(Fin k→ℝ)×Euc k) (𝓘(ℝ,Fin k→ℝ).prod (mH k)) ∞ (fun r:(Fin k→ℝ)×Euc k=>(r.1,a.symm r.2)) T p :=
  (contDiffWithinAt_fst (n:=∞) (s:=T)).contMDiffWithinAt.prodMk ((dES (n:=∞) (I:=mH k) (x:=x₀) p.2 t.1).comp p
    (contDiffWithinAt_snd (n:=∞) (s:=T)).contMDiffWithinAt
    fun r hr=>(d r.1 r.2 hr.1.1 hr.1.2 hr.2.2).1)
 have h2:CMDA (mH k) 𝓘(ℝ,Euc k) ∞ a (q2i k p.1•a.symm p.2) :=
  contMDiffAt_extChartAt' (by simpa [a,extChartAt_source] using t.2)
 exact contMDiffWithinAt_iff_contDiffWithinAt.1 (h2.comp_contMDiffWithinAt p ((q2w j _).comp_contMDiffWithinAt p l))
local instance instNACGLieToEuc (k:ℕ) : NACG ((Fin k→ℝ)→L[ℝ]Euc k) :=cNG
local instance instNSLieToEuc (k:ℕ) : NSp ℝ ((Fin k→ℝ)→L[ℝ]Euc k) :=cNS
local instance instNACGLieProd (k:ℕ) : NACG (((Fin k→ℝ)×Euc k)→L[ℝ]Euc k) :=cNG
local instance instNSLieProd (k:ℕ) : NSp ℝ (((Fin k→ℝ)×Euc k)→L[ℝ]Euc k) :=cNS
lemma q3z {k:ℕ} {F:(Fin k→ℝ)×Euc k→Euc k}
  {b:ℝ} (c:0<b) {a z:Euc k} (d:z∈oBl a b∩rgH k)
  (e:ContDiffOn ℝ ∞ F ((oBl (0:Fin k→ℝ) b×ˢoBl a b)∩(univ×ˢrgH k))) :
  HFD (fun s:Fin k→ℝ=>F (s,z)) ((fderivWithin ℝ F ((oBl (0:Fin k→ℝ) b×ˢoBl a b)∩(univ×ˢrgH k))
    (0,z)).comp (ContinuousLinearMap.inl ℝ (Fin k→ℝ) (Euc k))) 0 :=
 (((e.differentiableOn q27 (0,z) ⟨⟨mBS c,d.1⟩,trivial,d.2⟩).hasFDerivWithinAt.comp (0:Fin k→ℝ)
  (hasFDerivAt_prodMk_left (0:Fin k→ℝ) z).hasFDerivWithinAt (fun s (hs:s∈oBl (0:Fin k→ℝ) b) =>show (s,z)∈(oBl (0:Fin k→ℝ) b×ˢoBl a b) ∩(univ×ˢrgH k) from ⟨⟨hs,d.1⟩,trivial,d.2⟩)).hasFDerivAt
  (bMN 0 c))
lemma q40 {k:ℕ} {F:(Fin k→ℝ)×Euc k→Euc k}
  {b:ℝ} (c:0<b) {a:Euc k} (f:ContDiffOn ℝ ∞ F ((oBl (0:Fin k→ℝ) b×ˢoBl a b)∩(univ×ˢrgH k))) :
  ContDiffOn ℝ ∞ (fun z:Euc k =>(fderivWithin ℝ F ((oBl (0:Fin k→ℝ) b×ˢoBl a b)∩(univ×ˢrgH k))
     (0,z)).comp (ContinuousLinearMap.inl ℝ (Fin k→ℝ) (Euc k)))
   (oBl a b∩rgH k):=by
 have d:UniqueDiffOn ℝ ((oBl (0:Fin k→ℝ) b×ˢoBl a b)∩(univ×ˢrgH k)):=by
  rw [Set.inter_comm];exact (uniqueDiffOn_univ.prod (q2c k)).inter (Metric.isOpen_ball.prod oOB)
 let compL:=(ContinuousLinearMap.compL ℝ (Fin k→ℝ) ((Fin k→ℝ)×Euc k) (Euc k)).flip
  (ContinuousLinearMap.inl ℝ (Fin k→ℝ) (Euc k))
 exact compL.contDiff.comp_contDiffOn
  ((f.fderivWithin d (m:=∞) (by simp)).comp
   (contDiff_const.prodMk contDiff_id).contDiffOn
   fun _ e=>⟨⟨mBS c,e.1⟩,trivial,e.2⟩)
lemma q41 {k:ℕ} {W:Type u} [TopS W] [ChS (Half k) W] [IsMf (mH k) ∞ W] [MulA (Trs k) W] (d:CMD ((tM k).prod (mH k)) (mH k) ∞
   (fun p:Trs k×W=>p.1•p.2)) (x₀:W) :
  let a:=ecH k x₀
  ∃ (U:Set (Euc k)) (Xch:Euc k→(Fin k→ℝ)→L[ℝ]Euc k),IsOpen U∧a x₀∈U ∧U∩rgH k⊆a.target ∧ContDiffOn ℝ ∞ Xch (U∩rgH k) ∧ ∀ z∈U∩rgH k,
    Xch z=(tcH k (a.symm z) x₀ (a.symm z)).comp (q3n (a.symm z)):=by
 intro a;obtain ⟨g,b,e,c⟩:=q3y d x₀
 exact ⟨oBl (a x₀) g,_,oOB,mBS b,fun z f=>(e 0 z (mBS b) f.1 f.2).1,q40 b c,fun z f =>(q3z b f c).unique (q3x d x₀ (a.symm z)
     (a.map_target (e 0 z (mBS b) f.1 f.2).1))⟩
lemma q42 {k:ℕ} {W:Type u} [TopS W] [ChS (Half k) W] [IsMf (mH k) ∞ W] [MulA (Trs k) W] (f:CMD ((tM k).prod (mH k)) (mH k) ∞
   (fun p:Trs k×W=>p.1•p.2)) :
  Continuous (fun p:W×(Fin k→ℝ) =>(⟨p.1,q3n p.1 p.2⟩:TBH k W)):=by
 rw [continuous_iff_continuousAt];rintro ⟨x₀,c⟩;let a:=ecH k x₀;let b:=trivializationAt (Euc k) (TSH k) x₀
 refine b.continuousAt_of_comp_left continuous_fst.continuousAt (b.mem_source.2 (mCh (Half k) x₀)) (continuous_fst.continuousAt.prodMk ?_)
 obtain ⟨U,Xch,g,d,_,j,h⟩:=q41 f x₀;have e:ContinuousAt (fun p:W×(Fin k→ℝ)=>a p.1) (x₀,c) :=(cEA (I:=mH k) x₀).comp continuous_fst.continuousAt
 have l:a x₀∈U∩rgH k :=⟨d,eTR x₀ (mET x₀)⟩
 have m:ContinuousAt (fun p:W×(Fin k→ℝ)=>Xch (a p.1)) (x₀,c) :=(j.continuousOn _ l).tendsto.comp
   (tNW _ e.tendsto (by
    filter_upwards [e.eventually (g.mem_nhds d),continuous_fst.continuousAt.eventually ((oES (I:=mH k) x₀).mem_nhds
       (mES (I:=mH k) x₀))] with p hp1 hp2
    exact ⟨hp1,eTR x₀ (a.map_source hp2)⟩))
 refine (m.clm_apply continuous_snd.continuousAt).congr ?_
 filter_upwards [e.eventually (g.mem_nhds d),continuous_fst.continuousAt.eventually
   ((oES (I:=mH k) x₀).mem_nhds (mES (I:=mH k) x₀))] with p hp1 hp2
 have n:=dCF (h (a p.1) ⟨hp1,eTR x₀ (a.map_source hp2)⟩) p.2;dsimp only [ContinuousLinearMap.comp_apply] at n;rw [n,a.left_inv hp2];rfl
def q43 (k:ℕ) (W:Type u) [TopS W] [ChS (Half k) W] [MulA (Trs k) W]:Set W :=
 {x:W | Injective (q3n (k:=k) x)}
def q44 (k:ℕ) (W:Type u) [MulA (Trs k) W]:Set W :=
 {x:W | ∀ h:Trs k,h•x=x→h=1}
lemma q45 {k:ℕ} {W:Type u} [TopS W] [ChS (Half k) W] [IsMf (mH k) ∞ W] [MulA (Trs k) W] (a5:CMD ((tM k).prod (mH k)) (mH k) ∞
    (fun p:Trs k×W=>p.1•p.2)) :
  IsOpen (q43 k W):=by
 rw [isOpen_iff_mem_nhds];intro x₀ (hx₀:Injective (q3n x₀));let a:=ecH k x₀;obtain ⟨U,Xch,a6,f,_,a0,e⟩:=q41 a5 x₀
 let M:Euc k→Matrix (Fin k) (Fin k) ℝ:=fun z i j =>
  @inner ℝ (Euc k) _ (Xch z (Pi.single i 1)) (Xch z (Pi.single j 1))
 have a4:a x₀∈U∩rgH k :=⟨f,eTR x₀ (mET x₀)⟩;have ab:Xch (a x₀)=q3n x₀:=by
  rw [e _ a4,a.left_inv (mES x₀)];apply cEx;intro v;exact tCS (I:=mH k) (x:=x₀) (z:=x₀) (v:=(q3n x₀ v:Euc k)) (mES (I:=mH k) x₀)
 have b:∀ L:(Fin k→ℝ)→L[ℝ]Euc k,(Matrix.of fun i j:Fin k =>@inner ℝ (Euc k) _ (L (Pi.single i 1)) (L (Pi.single j 1))).det≠0 ↔
    Injective L:=fun L=>by
  constructor
  · intro s a3 y ad;let v:=a3 - y;have hv:L v=0:=by simp [v,ad]
    suffices v=0 from sub_eq_zero.1 this;have d:(Matrix.of fun i j:Fin k =>@inner ℝ (Euc k) _ (L (Pi.single i 1)) (L (Pi.single j 1))).mulVec v=0:=by
      ext i;simp only [Matrix.mulVec,dotProduct,Matrix.of_apply,Pi.zero_apply]
      have a2 : ∑ j:Fin k,@inner ℝ (Euc k) _ (L (Pi.single i 1)) (L (Pi.single j 1))*v j =
          @inner ℝ (Euc k) _ (L (Pi.single i 1)) (L (∑ j:Fin k,v j•Pi.single j 1)):=by
        simp only [map_sum,mSm,inner_sum,iSR,mul_comm]
      rw [a2,show (∑ j:Fin k,v j•Pi.single j 1)=v by ext l;simp [Pi.single_apply]]
      have q:L v=0:=hv;rw [q,inner_zero_right]
    let M:Matrix (Fin k) (Fin k) ℝ:=Matrix.of fun i j:Fin k =>
      @inner ℝ (Euc k) _ (L (Pi.single i 1)) (L (Pi.single j 1))
    have h:IsUnit M:=(Matrix.isUnit_iff_isUnit_det M).2 (Ne.isUnit s);obtain ⟨Minv,n⟩:=h.exists_left_inv
    calc v=(1:Matrix (Fin k) (Fin k) ℝ).mulVec v:=(Matrix.one_mulVec v).symm
      _=(Minv*M).mulVec v:=by rw [n]
      _=Minv.mulVec (M.mulVec v):=(Matrix.mulVec_mulVec v Minv M).symm
      _=Minv.mulVec 0:=by rw [d]
      _=0:=Matrix.mulVec_zero Minv
  · intro a7 m
    let M:Matrix (Fin k) (Fin k) ℝ:=Matrix.of fun i j:Fin k =>
      @inner ℝ (Euc k) _ (L (Pi.single i 1)) (L (Pi.single j 1))
    obtain ⟨v,g,d⟩:=Matrix.exists_mulVec_eq_zero_iff.2 m;have ae:@inner ℝ (Euc k) _ (L v) (L v)=0:=by
      have t:v = ∑ i:Fin k,v i•Pi.single i 1:=by ext l;simp [Pi.single_apply]
      conv_lhs=>rw [t]
      simp only [map_sum,mSm,sum_inner,iSL,inner_sum,iSR];refine fSz fun i _ => ?_;have hi:=cFn d i
      have ac : ∑ x:Fin k,v x *@inner ℝ (Euc k) _ (L (Pi.single i 1)) (L (Pi.single x 1))=0:=by
        have h0:(M.mulVec v) i=0:=cFn d i;simpa [M,Matrix.mulVec,dotProduct,mul_comm] using h0
      have a8 : ∑ x:Fin k,v x*@inner ℝ (Euc k) _ (L (Pi.single x 1)) (L (Pi.single i 1))=0:=by
        simpa only [real_inner_comm] using ac
      change ∑ x:Fin k,v i*(v x*@inner ℝ (Euc k) _ (L (Pi.single x 1)) (L (Pi.single i 1)))=0;rw [← Finset.mul_sum,a8,mZe]
    exact g (a7 ((inner_self_eq_zero.1 ae).trans L.map_zero.symm))
 have aa:(M (a x₀)).det≠0:=(b (Xch (a x₀))).2 (by rwa [ab])
 have a9:ContinuousAt (fun x:W=>(M (a x)).det) x₀:=by
  have a1:ContinuousAt (fun x:W=>Xch (a x)) x₀ :=(a0.continuousOn _ a4).tendsto.comp (tNW _ (cEA x₀).tendsto
        (by
           filter_upwards [(cEA x₀).eventually (a6.mem_nhds f),
            (oES (I:=mH k) x₀).mem_nhds (mES (I:=mH k) x₀)] with x hx1 hx2
           exact ⟨hx1,eTR x₀ (a.map_source hx2)⟩))
  have r:ContinuousAt (fun x:W=>M (a x)) x₀ :=continuousAt_pi.2 fun i=>continuousAt_pi.2 fun j =>
      (a1.clm_apply continuousAt_const).inner (a1.clm_apply continuousAt_const)
  exact continuous_id.matrix_det.continuousAt.comp r
 filter_upwards [a9.eventually (isOpen_ne.mem_nhds aa),(cEA x₀).eventually (a6.mem_nhds f),
  (oES (I:=mH k) x₀).mem_nhds (mES (I:=mH k) x₀)] with x hx1 hx2 hx3
 have c:Injective (Xch (a x)):=(b (Xch (a x))).1 hx1;rw [e (a x) ⟨hx2,eTR x₀ (a.map_source hx3)⟩,a.left_inv hx3] at c;exact Injective.of_comp c
lemma q46 (k:ℕ) (g:Trs k) : LinearIndependent ℝ (tLF k g):=by
 rw [fLI];intro c hc j;let e:Trs k→Circle:=fun h=>h j;have a8:CMD (tM k) (𝓡 1) ∞ e:=q2q k j;let Dj:=mfderiv (tM k) (𝓡 1) e g
 have y:∀ l:Fin k,Dj (tLF k g l) =
    if l=j then mfderiv 𝓘(ℝ,ℝ) (𝓡 1) (fun t:ℝ=>g j*Circle.exp t) 0 (1:ℝ) else 0:=by
  intro l;let a:ℝ→Trs k:=fun t=>g*update (1:Trs k) l (Circle.exp t)
  have a7:CMD 𝓘(ℝ,ℝ) (tM k) ∞ a :=
    q2p fun r=>by
     by_cases q:r=l
     · subst q
       exact ((contMDiff_const (I := 𝓘(ℝ,ℝ)) (c:=g r)).mul contMDiff_circleExp).congr
        fun t=>by simp [a]
     · simpa [a,q] using contMDiff_const (c:=g r)
  have a5:a 0=g:=by ext r;by_cases q:r=l <;> simp [a,q]
  have aa:HMFD 𝓘(ℝ,ℝ) (tM k) a 0 (mfderiv 𝓘(ℝ,ℝ) (tM k) a 0) :=((a7 0).mdifferentiableAt q27).hasMFDerivAt
  have ac:HMFD (tM k) (𝓡 1) e (a 0) (mfderiv (tM k) (𝓡 1) e (a 0)) :=((a8 (a 0)).mdifferentiableAt q27).hasMFDerivAt;have a6:=ac.comp 0 aa
  have n:Dj (tLF k g l)=mfderiv 𝓘(ℝ,ℝ) (𝓡 1) (e∘a) 0 (1:ℝ):=by
    have hu:=dCF a6.mfderiv.symm (1:ℝ)
    have a2:∀ (h:Trs k) (hh:h=g) (w:TangentSpace (tM k) h),(w:Fin k→EucS ℝ (Fin 1))=tLF k g l →mfderiv (tM k) (𝓡 1) e h w=Dj (tLF k g l):=by
     rintro h rfl w rfl;rfl
    exact (a2 (a 0) a5 _ rfl).symm.trans hu
  rw [n];by_cases b:l=j
  · subst b;rw [if_pos rfl];have:e∘a=fun t:ℝ=>g l*Circle.exp t:=by ext t;simp [e,a]
    rw [this]
  · rw [if_neg b];have:e∘a=fun _:ℝ=>g j:=by ext t;simp [e,a,Ne.symm b]
    rw [this,mfderiv_const];rfl
 have a4:mfderiv 𝓘(ℝ,ℝ) (𝓡 1) (fun t:ℝ=>g j*Circle.exp t) 0 (1:ℝ)≠0:=by
  intro h0;have:Fact (Module.finrank ℝ ℂ=1+1):=⟨Complex.finrank_real_complex⟩
  have a3:CMD (𝓡 1) 𝓘(ℝ,ℂ) ∞ (fun z:Metric.sphere (0:ℂ) 1=>(z:ℂ)) :=contMDiff_coe_sphere;let f:ℝ→Circle:=fun t=>g j*Circle.exp t
  have hf:CMD 𝓘(ℝ,ℝ) (𝓡 1) ∞ f:=(contMDiff_const (I := 𝓘(ℝ,ℝ))).mul contMDiff_circleExp
  have p:=(a3 (f 0)).mdifferentiableAt q27 |>.hasMFDerivAt.comp 0 ((hf 0).mdifferentiableAt q27).hasMFDerivAt
  have a1:(mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) ((fun z:Circle=>(z:ℂ))∘f) 0 (1:ℝ):ℂ)=0 :=(dCF p.mfderiv (1:ℝ)).trans
     (by
         change (mfderiv (𝓡 1) 𝓘(ℝ,ℂ) (fun z:Circle=>(z:ℂ)) (f 0)) (mfderiv 𝓘(ℝ,ℝ) (𝓡 1) f 0 (1:ℝ))=0;rw [h0,mZr])
  have ab:HDA (fun t:ℝ=>(f t:ℂ)) ((g j:ℂ)*Complex.I) 0:=by
    have h1:HDA (fun t:ℝ=>(t:ℂ)*Complex.I) Complex.I 0:=by
     simpa using (Complex.ofRealCLM.hasDerivAt (x:=(0:ℝ))).mul_const Complex.I
    have h2:HDA (fun t:ℝ=>(g j:ℂ)*Complex.exp ((t:ℂ)*Complex.I)) ((g j:ℂ)*(Complex.exp 0*Complex.I)) 0:=by
     simpa using (h1.cexp).const_mul (g j:ℂ)
    simpa [f,Circle.coe_exp] using h2
  have a9:(mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) ((fun z:Circle=>(z:ℂ))∘f) 0 (1:ℝ):ℂ) =(g j:ℂ)*Complex.I:=by
    rw [mfderiv_eq_fderiv];change fderiv ℝ (fun t:ℝ=>(f t:ℂ)) 0 (1:ℝ)=(g j:ℂ)*Complex.I;rw [ab.hasFDerivAt.fderiv];simp
  have a0:(g j:ℂ)*Complex.I=0:=a9.symm.trans a1;have d : ‖(g j:ℂ)*Complex.I‖ = 0:=by rw [a0,nZr]
  rw [norm_mul,Circle.norm_coe,Complex.norm_I,mOn] at d;exact one_ne_zero d
 have s:=cAg Dj hc;simp only [map_sum,map_smul,map_zero,y] at s
 have m:(∑ l:Fin k,c l•(if l=j then
    mfderiv 𝓘(ℝ,ℝ) (𝓡 1) (fun t:ℝ=>g j*Circle.exp t) 0 (1:ℝ) else 0)) =
    c j•mfderiv 𝓘(ℝ,ℝ) (𝓡 1) (fun t:ℝ=>g j*Circle.exp t) 0 (1:ℝ):=by
  rw [fSs j (fun l _ b=>by rw [if_neg b,smul_zero])
    (fun h=>(h (fMu j)).elim),if_pos rfl]
 exact (smul_eq_zero.1 (m.symm.trans s)).resolve_right a4
lemma q47 {k:ℕ} {W:Type u} [TopS W] [ChS (Half k) W] [IsMf (mH k) ∞ W] [MulA (Trs k) W] (a2:CMD ((tM k).prod (mH k)) (mH k) ∞
   (fun p:Trs k×W=>p.1•p.2))
  {a:Trs k→W} (aa:IBI k a) (l:∀ g h:Trs k,g•a h=a (g*h)) (g:Trs k) :
  a g∈q43 k W ∧
  LinearMap.range (q3n (a g):(Fin k→ℝ)→L[ℝ]Euc k).toLinearMap =LinearMap.range (mfderiv (tM k) (mH k) a g :
    TangentSpace (tM k) g→L[ℝ]Euc k).toLinearMap ∧
  LinearMap.range (q3n (a g):(Fin k→ℝ)→L[ℝ]Euc k).toLinearMap =
   {v:Euc k | v.ofLp 0=0}:=by
 have m:LinearIndependent ℝ (fun j:Fin k=>mfderiv (tM k) (mH k) a g (tLF k g j)) :=(q46 k g).map' (mfderiv (tM k) (mH k) a g).toLinearMap
   (LinearMap.ker_eq_bot.2 (aa.2.2.2 g))
 have b9:(2*rPi:ℝ)≠0:=mul_ne_zero two_ne_zero Real.pi_pos.ne';have a9:LinearIndependent ℝ (fun j:Fin k=>q3n (a g) (Pi.single j 1)):=by
  rw [fLI];intro c hc;have : ∑ j:Fin k,(c j*(2*rPi)) •mfderiv (tM k) (mH k) a g (tLF k g j)=0:=by
   have b1 : ∑ j:Fin k,c j•q3n (a g) (Pi.single j 1)=0:=hc
   have b7:∀ j:Fin k,c j•(q3n (a g) (Pi.single j 1):Euc k) =(c j*(2*rPi))•(mfderiv (tM k) (mH k) a g (tLF k g j):Euc k) :=
    fun j=>by
     let w:Euc k:=mfderiv (tM k) (mH k) a g (tLF k g j);have hb:(q3n (a g) (Pi.single j 1):Euc k)=(2*rPi)•w :=q3v a2 aa l g j
     change c j•(q3n (a g) (Pi.single j 1):Euc k)=(c j*(2*rPi))•w;rw [hb,smul_smul]
   exact (fSc rfl fun j _=>(b7 j).symm).trans b1
  intro j;exact (mul_eq_zero.1 (Fintype.linearIndependent_iff.1 m _ this j)).resolve_right b9
 have ai:Injective (q3n (k:=k) (a g)):=by
  intro a1 a0 hv;have h0:q3n (a g) (a1 - a0)=0:=by rw [mSb,sub_eq_zero.2 hv]
  have av : ∑ j:Fin k,(a1 j - a0 j)•q3n (a g) (Pi.single j 1)=0:=by
   have ba:a1 - a0 = ∑ j:Fin k,(a1 j - a0 j)•Pi.single j (1:ℝ):=by
    ext j;simp [Pi.single_apply]
   rw [ba,map_sum] at h0;simpa only [mSm] using h0
  ext j;linarith [Fintype.linearIndependent_iff.1 a9 _ av j]
 have a7:∀ v:Fin k→ℝ,(q3n (a g) v).ofLp 0=0:=fun v=>by
  let e:=ecH k (a g);let c:ℝ→W:=fun t=>q2i k (t•v)•a g;have ab:∀ t:ℝ,c t∈(mH k).boundary W:=fun t=>by
   rw [← aa.2.2.1];exact ⟨q2i k (t•v)*g,(l _ g).symm⟩
  have an:∀ᶠ t in nhds (0:ℝ),(e (c t)).ofLp 0=0:=by
   have ar:∀ᶠ t in nhds (0:ℝ),c t∈e.source :=(q2v a2 (a g)).continuous.comp (continuous_id.smul cCt) |>.continuousAt.eventually ((oES (a g)).mem_nhds
      (by change q2i k ((0:ℝ)•v)•a g∈e.source;rw [zSm,q2j,oSm];exact mES (a g)))
   filter_upwards [ar] with t ht
   have b6:0≤(e (c t)).ofLp 0:=by
    have as:e (c t)∈rgH k :=eTR (a g) (e.map_source ht);rwa [q28] at as
   refine le_antisymm ?_ b6;by_contra ak;push Not at ak;obtain ⟨V,b0,ag⟩:=isOpen_induced_iff.1 (q2d (k:=k) (a g))
   have hV:(⟨e (c t),eTR (a g) (e.map_source ht)⟩ :
     rgH k)∈Subtype.val ⁻¹' V:=by rw [ag];exact e.map_source ht
   have s:IsOpen (V∩{z:Euc k | 0<z.ofLp 0}) :=b0.inter (isOpen_lt cCt (EuclideanSpace.proj 0).continuous)
   have a3:V∩{z:Euc k | 0<z.ofLp 0}⊆e.target:=fun z ⟨hzV,hzp⟩=>by
    have b5:z∈rgH k:=by rw [q28];exact le_of_lt (show 0<z.ofLp 0 from hzp)
    change (⟨z,b5⟩:rgH k)∈Subtype.val ⁻¹' e.target;exact (Set.ext_iff.1 ag _).1 hzV
   have a5:(mH k).IsInteriorPoint (c t):=by
    have b8:e (c t)∈interior (rgH k):=by
     rw [q2a];exact ak
    let b:=ecH k (c t);have aj:HFDW (b∘e.symm) (tcH k (a g) (c t) (c t)) (rgH k) (e (c t)) :=hTC ⟨ht,mES (c t)⟩
    have ad:ContDiffOn ℝ ∞ (b∘e.symm) ((e.symm ≫ b).source):=fun z hz =>contMDiffWithinAt_iff_contDiffWithinAt.1
      ((contMDiffAt_extChartAt' (by simpa [b,extChartAt_source] using hz.2)).comp_contMDiffWithinAt
       z ((dES (n:=∞) (I:=mH k) (x:=a g) z hz.1).mono fun _ hw=>hw.1))
    have f:(e.symm ≫ b).source∈nhds (e (c t)):=by
     have ho:IsOpen ((V∩{z:Euc k | 0<z.ofLp 0})∩e.symm ⁻¹' b.source) :=((cES (a g)).mono a3).isOpen_inter_preimage s (oES (c t))
     exact fSu
      (ho.mem_nhds ⟨⟨hV,ak⟩,by rw [mem_preimage,e.left_inv ht];exact mES _⟩)
      fun z ⟨hz1,al⟩=>⟨a3 hz1,al⟩
    let ay:Euc k≃L[ℝ]Euc k :=
     ContinuousLinearEquiv.equivOfInverse (tcH k (a g) (c t) (c t)) (tcH k (c t) (a g) (c t))
      (fun u=>by
       rw [tCC ⟨⟨ht,mES _⟩,ht⟩,tCS ht])
      (fun u=>by
       rw [tCC ⟨⟨mES _,ht⟩,mES _⟩,tCS (mES _)])
    have a8:HasStrictFDerivAt (b∘e.symm) (ay:Euc k→L[ℝ]Euc k) (e (c t)):=by
     have aq:CDfA ℝ ∞ (b∘e.symm) (e (c t)) :=ad.contDiffAt f;have az:=aj.hasFDerivAt (mem_interior_iff_mem_nhds.1 b8)
     have af:=(aq.differentiableAt q27).hasFDerivAt.unique az;have hs:=aq.hasStrictFDerivAt q27;rwa [af] at hs
    have am:b.target∈nhds (b (c t)):=by
     have ah:(b∘e.symm) '' (e.symm ≫ b).source∈nhds ((b∘e.symm) (e (c t))):=by
      rw [← a8.map_nhds_eq_of_equiv];exact Filter.image_mem_map f
     rw [fCp,e.left_inv ht] at ah;exact fSu ah (by
      rintro _ ⟨z,⟨_,al⟩,rfl⟩;exact b.map_source al)
    exact (mH k).isInteriorPoint_iff.2 (mem_interior_iff_mem_nhds.2 am)
   exact Set.disjoint_left.1 (mH k).disjoint_interior_boundary a5 (ab t)
  have hd:HDA (fun t:ℝ=>(e (c t)).ofLp 0) ((q3n (a g) v).ofLp 0) 0:=by
   have b3:HFD (e∘c) ((cLI ℝ ℝ).smulRight (q3n (a g) v)) 0:=by
    have ap:q2i k ((0:ℝ)•v)•a g=a g:=by rw [zSm,q2j,oSm]
    have ax:=q3p a2 (a g) v 0;rw [ap] at ax;exact q3w ap ax
   have b2:HDA (e∘c) (q3n (a g) v) 0:=by simpa using b3.hasDerivAt
   exact (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin (k+1))).hasFDerivAt.comp_hasDerivAt 0 b2
  have bb:HDA (fun t:ℝ=>(e (c t)).ofLp 0) 0 0 :=(hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq an;exact hd.unique bb
 let H0:Submodule ℝ (Euc k):=LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin (k+1))).toLinearMap;have a6:Module.finrank ℝ H0=k:=by
  have au:=lRK (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin (k+1))).toLinearMap
  have ao:Surjective (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin (k+1))).toLinearMap :=
   fun r=>⟨EuclideanSpace.single 0 r,by simp⟩
  rw [LinearMap.range_eq_top.2 ao,finrank_top,Module.finrank_self,fEF] at au;have bc:1+Module.finrank ℝ H0=k+1:=au;omega
 have a4:LinearMap.range (q3n (a g):(Fin k→ℝ)→L[ℝ]Euc k).toLinearMap≤H0:=by
  rintro _ ⟨v,rfl⟩;exact a7 v
 have d:Module.finrank ℝ (LinearMap.range (q3n (a g):(Fin k→ℝ)→L[ℝ]Euc k).toLinearMap)=k:=by
  rw [LinearMap.finrank_range_of_inj ai,Module.finrank_fin_fun]
 have q:LinearMap.range (q3n (a g):(Fin k→ℝ)→L[ℝ]Euc k).toLinearMap=H0 :=
  Submodule.eq_of_le_of_finrank_eq a4 (by rw [d,a6])
 have ae:LinearMap.range (q3n (a g):(Fin k→ℝ)→L[ℝ]Euc k).toLinearMap ≤ LinearMap.range (mfderiv (tM k) (mH k) a g :
    TangentSpace (tM k) g→L[ℝ]Euc k).toLinearMap:=by
  rintro _ ⟨v,rfl⟩;have hv:v = ∑ j:Fin k,v j•Pi.single j 1:=by ext j;simp [Pi.single_apply]
  rw [hv,map_sum];refine Submodule.sum_mem _ fun j _ => ?_
  have hs:(q3n (a g)).toLinearMap (v j•Pi.single j 1) =(v j*(2*rPi)) •(mfderiv (tM k) (mH k) a g :
      TangentSpace (tM k) g→L[ℝ]Euc k).toLinearMap (tLF k g j):=by
   have h1:(q3n (a g) (v j•Pi.single j 1):Euc k) =v j•(q3n (a g) (Pi.single j 1):Euc k):=mSm (q3n (a g)) _ _
   have h2:(q3n (a g) (Pi.single j 1):Euc k) =(2*rPi)•(mfderiv (tM k) (mH k) a g (tLF k g j):Euc k) :=q3v a2 aa l g j
   let u0:Euc k:=mfderiv (tM k) (mH k) a g (tLF k g j);have b4:(q3n (a g) (Pi.single j 1):Euc k)=(2*rPi)•u0:=h2
   exact h1.trans ((cAg (v j • ·) b4).trans (smul_smul (v j) (2*rPi) u0))
  rw [hs];exact sSM _ _ ⟨tLF k g j,rfl⟩
 have ac:Module.finrank ℝ (LinearMap.range (mfderiv (tM k) (mH k) a g : TangentSpace (tM k) g→L[ℝ]Euc k).toLinearMap)=k:=by
  rw [LinearMap.finrank_range_of_inj (aa.2.2.2 g)];change Module.finrank ℝ (Fin k→EucS ℝ (Fin 1))=k;rw [Module.finrank_pi_fintype];simp
 have y:LinearMap.range (q3n (a g):(Fin k→ℝ)→L[ℝ]Euc k).toLinearMap =LinearMap.range (mfderiv (tM k) (mH k) a g :
    TangentSpace (tM k) g→L[ℝ]Euc k).toLinearMap :=
  by
   let aw:Submodule ℝ (Euc k):=LinearMap.range
    (mfderiv (tM k) (mH k) a g : TangentSpace (tM k) g→L[ℝ]Euc k).toLinearMap
   have:FiniteDimensional ℝ aw:=inferInstance;exact Submodule.eq_of_le_of_finrank_eq (S₂:=aw) ae (d.trans ac.symm)
 exact ⟨ai,y,by ext v;exact SetLike.ext_iff.1 q v⟩
lemma q48 {k:ℕ} {W:Type u} [TopS W] [ChS (Half k) W] [IsMf (mH k) ∞ W] [MulA (Trs k) W] [T2Space W] (f:CMD ((tM k).prod (mH k)) (mH k) ∞
   (fun p:Trs k×W=>p.1•p.2))
  (y:W) {v:Fin k→ℝ} (hv:q3n y v=0) :
  q2i k v•y=y:=by
 let c:ℝ→W:=fun t=>q2i k (t•v)•y;have a3:c 0=y:=by simp [c,q2j]
 have a2:Continuous c :=(q2v f y).continuous.comp (continuous_id.smul cCt);have g:∀ t:ℝ,q3n (c t) v=0:=fun t=>by
  rw [← q3q f (q2i k (t•v)) y v,hv];exact (q2x (q2i k (t•v)) y:Euc k→L[ℝ]Euc k).map_zero
 have a0:IsLocallyConstant c:=by
  rw [IsLocallyConstant.iff_eventually_eq];intro a;let e:=ecH k (c a)
  have z:∀ᶠ t in nhds a,c t∈e.source :=a2.continuousAt.eventually ((oES (c a)).mem_nhds (mES (c a)));obtain ⟨j,a5,d⟩:=Metric.eventually_nhds_iff.1 z
  have x:∀ t∈Icc (a - j/2) (a+j/2),HDA (e∘c) 0 t:=by
   intro t l;have n:c t∈e.source:=d (by rw [rDE,abs_lt];constructor <;> linarith [l.1,l.2])
   have hm:=(q3p f y v t).2;rw [g t] at hm
   have hm:HFD (ecH k (c t)∘c) ((cLI ℝ ℝ).smulRight (0:Euc k)) t :=
    hm.hasFDerivAt (by rw [modelWithCornersSelf_coe,range_id];exact univ_mem)
   have a4:HDA (ecH k (c t)∘c) 0 t:=by
    simpa using hm.hasDerivAt
   have q:HFDW (e∘(ecH k (c t)).symm) (tcH k (c t) (c a) (c t)) (rgH k) ((ecH k (c t)∘c) t) :=hTC ⟨mES (c t),n⟩
   have a1:∀ᶠ s in nhds t,c s∈(ecH k (c t)).source :=a2.continuousAt.eventually ((oES (c t)).mem_nhds (mES (c t)))
   have b:=(q.comp_hasDerivWithinAt t a4.hasDerivWithinAt (s:={s | c s∈(ecH k (c t)).source}) (fun s m=>eTR (c t)
     ((ecH k (c t)).map_source m))).hasDerivAt a1
   simp only [mZr] at b
   exact b.congr_of_eventuallyEq
    (a1.mono fun s m=>by
     simp only [fCp,(ecH k (c t)).left_inv m])
  have r:∀ t∈Icc (a - j/2) (a+j/2),e (c t)=e (c a):=fun t l=>by
   have h:=Convex.is_const_of_fderivWithin_eq_zero (cvI (a - j/2) (a+j/2)) (fun s m=>(x s m).differentiableAt.differentiableWithinAt)
    (fun s m=>by
     have hu:UniqueDiffWithinAt ℝ (Icc (a - j/2) (a+j/2)) s :=
      uniqueDiffOn_Icc (by linarith) s m
     simpa using (x s m).hasFDerivAt.hasFDerivWithinAt.fderivWithin hu)
    (⟨by linarith,by linarith⟩:a∈Icc _ _) l
   exact h.symm
  filter_upwards [Ioo_mem_nhds (by linarith:a - j/2<a) (by linarith:a<a+j/2)]
   with t l
  have n:c t∈e.source:=d (by rw [rDE,abs_lt];constructor <;> linarith [l.1,l.2])
  exact e.injOn n (mES (c a)) (r t ⟨l.1.le,l.2.le⟩)
 simpa [c,a3] using a0.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ 1) (mem_univ 0)
def q49 (a:ℝ) (z:ℝ×ℝ):ℝ×ℝ :=(Real.cos (2*rPi*a)*z.1 - Real.sin (2*rPi*a)*z.2,Real.sin (2*rPi*a)*z.1+Real.cos (2*rPi*a)*z.2)
def q4a (r:ℝ):Set (ℝ×ℝ):={z:ℝ×ℝ | z.1^2+z.2^2≤r^2}
def q4b (k:ℕ):Type:=Euc k
abbrev q4c {k:ℕ} (B:Euc k→L[ℝ]Euc k→L[ℝ]ℝ) (b:∀ u v,B u v=B v u) (a:∀ u,u≠0→0<B u u) :
  InnerProductSpace.Core ℝ (Euc k) where
 inner u v:=B u v
 conj_inner_symm u v:=by simp [b v u]
 re_inner_nonneg u:=by
  by_cases c:u=0
  · subst c;simp
  · exact (a u c).le
 definite u c:=by
  by_contra d;exact (a u d).ne' c
 add_left u v w:=by simp
 smul_left u v r:=by simp
lemma q4d {k:ℕ} {K:Type*} [PseudoMetricSpace K] [CmpS K] [MeasurableSpace K] [OpensMeasurableSpace K] (f:Measure K) (e:f.real univ=1)
   {V:Set (Euc k)} (a0:IsOpen V) {G:K→Euc k→Euc k→L[ℝ]Euc k} (y:ContinuousOn (fun p:K×Euc k=>G p.1 p.2) (univ×ˢV)) :
   ContinuousOn (fun z:Euc k => ∫ h:K,G h z ∂f) V:=fun a g=>by
 have:IsFiniteMeasure f:=⟨by
   have h0:f univ ≠ ⊤ := fun ht=>by simp [Measure.real,ht] at e
   exact lt_top_iff_ne_top.2 h0⟩
 obtain ⟨δ,m,a1⟩:=Metric.isOpen_iff.1 a0 a g;let r:=δ/2;have hr:0<r:=hPs m;have j:cBl a r⊆V :=(cSB (hLS m)).trans a1
 have t:UniformContinuousOn (fun p:K×Euc k=>G p.1 p.2) (univ×ˢcBl a r) :=(isCompact_univ.prod (kCB a r)).uniformContinuousOn_of_continuous
     (y.mono fun p hp=>⟨trivial,j hp.2⟩)
 have d:∀ z∈cBl a r,Integrable (fun h:K=>G h z) f:=fun z hz =>(t.continuousOn.comp_continuous (continuous_id.prodMk cCt)
     fun h=>⟨mem_univ h,hz⟩).integrable_of_hasCompactSupport (hKC _)
 refine (Metric.continuousAt_iff.2 fun x q => ?_).continuousWithinAt;obtain ⟨η,n,l⟩:=Metric.uniformContinuousOn_iff.1 t (x/2) (hPs q)
 refine ⟨min r η,lt_min hr n,fun z s => ?_⟩;have c:z∈cBl a r :=Metric.mem_closedBall.2 (lTL s (mLL _ _)).le;have b:a∈cBl a r:=mCS hr.le
 rw [dED,← integral_sub (d z c) (d a b)]
 calc ‖∫ h:K,(G h z - G h a) ∂f‖
     ≤ ∫ h:K, ‖G h z - G h a‖ ∂f:=norm_integral_le_integral_norm _
   _ ≤ ∫ _:K,x/2 ∂f :=
       integral_mono (((d z c).sub (d a b)).norm) (integrable_const _) fun h=>by
        rw [← dED]
        exact (l (h,z) ⟨mem_univ h,c⟩ (h,a) ⟨mem_univ h,b⟩
         (by simpa [Prod.dist_eq,n] using lTL s (mLR _ _))).le
   _=x/2:=by rw [integral_const,e,oSm]
   _<x:=hLS q
lemma q4e {k:ℕ} {W:Type u} [TopS W] [ChS (Half k) W] [IsMf (mH k) ∞ W] [MulA (Trs k) W] (a6:CMD ((tM k).prod (mH k)) (mH k) ∞
    (fun p:Trs k×W=>p.1•p.2))
  (a:W) {K:Subgroup (Trs k)} {x:ℝ} (d:oBl (ecH k a a) x ⊆(ecH k a).target)
  {j:Set (Euc k)} (a9:IsOpen j) (a5:j⊆oBl (ecH k a a) x)
  (ab:∀ (h:K),∀ z∈j,h.1•(ecH k a).symm z∈(ecH k a).source) :
  ContinuousOn (fun p:K×Euc k =>fderiv ℝ (fun z=>ecH k a (p.1.1•(ecH k a).symm z)) p.2) (univ×ˢj):=by
 let e:=ecH k a;have t:oBl (e a) x⊆rgH k :=d.trans (eTR a);rintro ⟨b,c⟩ ⟨_,l⟩;obtain ⟨ε,ad,_,a2⟩:=q33 a6 b.1 a a c (d (a5 l)) (ab b c l)
 obtain ⟨ac,a4,aa⟩:=Metric.isOpen_iff.1 a9 c l;let δ:=min ε ac;have a3:0<δ:=lt_min ad a4;let r:=extChartAt (tM k) b.1
 let F:q3c k→Euc k:=fun q=>e (r.symm q.1•e.symm q.2);let W':=oBl (r b.1) δ×ˢoBl c δ;have n:IsOpen W':=Metric.isOpen_ball.prod oOB
 have s:ContDiffOn ℝ ∞ F W':=a2.mono fun q hq =>⟨⟨bSB (mLL _ _) hq.1,bSB (mLL _ _) hq.2⟩,trivial,t (a5 (aa (bSB (mLR _ _) hq.2)))⟩
 have a1:ContinuousOn (fderiv ℝ F) W' :=
  (s.fderiv_of_isOpen n (m:=0) (by norm_cast:((0+1:ℕ∞ω)≤∞))).continuousOn
 let y:=ContinuousLinearMap.inr ℝ (Fin k→EucS ℝ (Fin 1)) (Euc k)
 have g:ContinuousAt (fun p:K×Euc k=>(r p.1.1,p.2)) (b,c) :=(ContinuousAt.comp (f:=fun p:K×Euc k=>p.1.1) (cEA (I:=tM k) b.1)
    (continuous_subtype_val.comp cFs).continuousAt).prodMk
    continuous_snd.continuousAt
 have a0:(r b.1,c)∈W':=⟨mBS a3,mBS a3⟩
 have a8:ContinuousAt (fun p:K×Euc k=>(fderiv ℝ F (r p.1.1,p.2)).comp y) (b,c) :=
  ((ContinuousLinearMap.compL ℝ (Euc k) (q3c k) (Euc k)).flip y).continuous.continuousAt.comp (ContinuousAt.comp (f:=fun p:K×Euc k=>(r p.1.1,p.2))
     (a1.continuousAt (n.mem_nhds a0)) g)
 refine (a8.congr ?_).continuousWithinAt
 filter_upwards [g.eventually (n.mem_nhds a0),(continuous_subtype_val.comp cFs).continuousAt.eventually ((oES (I:=tM k) b.1).mem_nhds (mES b.1))]
  with ⟨h,z⟩ hW hgs
 have ae:HFD F (fderiv ℝ F (r h.1,z)) (r h.1,z) :=((s.differentiableOn q27 _ hW).differentiableAt (n.mem_nhds hW)).hasFDerivAt
 exact ((ae.comp z (hasFDerivAt_prodMk_right (r h.1) z)).congr_of_eventuallyEq
  (Eventually.of_forall fun w=>by
    have a7:r.symm (r h.1)=h.1:=r.left_inv hgs;change e (h.1•e.symm w)=e (r.symm (r h.1)•e.symm w);rw [a7])).fderiv.symm
lemma q4f {k:ℕ} {K:Type*} [PseudoMetricSpace K] [CmpS K] [MeasurableSpace K] [OpensMeasurableSpace K] (m:Measure K) [IsFiniteMeasure m]
   {V:Set (Euc k)} (t:IsOpen V) {A:K→Euc k→Euc k} {e:K→Euc k→Euc k→L[ℝ]Euc k} (j:∀ z∈V,Continuous (fun h:K=>A h z))
   (d:ContinuousOn (fun p:K×Euc k=>e p.1 p.2) (univ×ˢV)) (x:∀ (h:K),∀ z∈V,HFD (A h) (e h z) z)
   {a:Euc k} (c:a∈V) :
   HFD (fun z => ∫ h:K,A h z ∂m) (∫ h:K,e h a ∂m) a:=by
 obtain ⟨δ,g,q⟩:=Metric.isOpen_iff.1 t a c;let r:=δ/2;have y:0<r:=hPs g;have b:cBl a r⊆V :=(cSB (hLS g)).trans q
 obtain ⟨M,_,f⟩:=q3e (isCompact_univ.prod (kCB a r)) (fun p:K×Euc k=>e p.1 p.2) (d.mono fun p hp=>⟨trivial,b hp.2⟩)
 refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F:=fun z h=>A h z) (F':=fun z h=>e h z) (bound:=fun _=>M)
   (s:=oBl a r) (bMN a y) ?_ ?_ ?_ ?_ (integrable_const M) ?_
 · filter_upwards [bMN a y] with z l
   exact (j z (b (bSC l))).aestronglyMeasurable
 · exact (j a c).integrable_of_hasCompactSupport (hKC _)
 · have n:Continuous (fun h:K=>e h a) :=
    d.comp_continuous (continuous_id.prodMk cCt) fun h=>⟨mem_univ h,c⟩
   exact n.aestronglyMeasurable
 · exact ae_of_all m fun h z l=>f (h,z) ⟨mem_univ h,bSC l⟩
 · exact ae_of_all m fun h z l=>x h z (b (bSC l))
lemma q4g {k:ℕ} {W:Type u} [TopS W] [ChS (Half k) W] [IsMf (mH k) ∞ W] [MulA (Trs k) W] [T2Space W] (a0:CMD ((tM k).prod (mH k)) (mH k) ∞
   (fun p:Trs k×W=>p.1•p.2))
  (a:W) (ay:a∈(mH k).interior W) (K:Subgroup (Trs k)) (af:IsClosed (K:Set (Trs k)))
  (t:∀ h:K,h.1•a=a) (a1:@Continuous K (Euc k→L[ℝ]Euc k) _ _ (fun h:K=>q2x h.1 a)) :
  let e:=ecH k a
  ∃ (a2:ℝ) (b:Set (Euc k)) (f:Euc k→Euc k) (a7:Euc k→Euc k→L[ℝ]Euc k),0<a2 ∧oBl (e a) a2⊆e.target ∧IsOpen b∧e a∈b∧b⊆oBl (e a) a2 ∧(∀ (h:K),∀ z∈b,
    h.1•e.symm z∈e.source∧e (h.1•e.symm z)∈b) ∧
   (∀ z∈b,HFD f (a7 z) z) ∧
   ContinuousOn a7 b ∧
   ContDiffOn ℝ 1 f b ∧
   f (e a)=0 ∧
   a7 (e a)=cLI ℝ (Euc k) ∧ (∀ (h:K),∀ z∈b,f (e (h.1•e.symm z))=q2x h.1 a (f z)):=by
 intro e;have:CmpS K:=isCompact_iff_compactSpace.1 af.isCompact;let L:K→Euc k→L[ℝ]Euc k:=fun h=>q2x h.1 a
 have a9:∀ (h:K) (u:Euc k),L h⁻¹ (L h u)=u:=fun h u=>by
  have:=q2z a0 h⁻¹.1 h.1 a;rw [t h,Subgroup.coe_inv,inv_mul_cancel,q2y a] at this;exact (dCF this u).symm
 have ax:∀ ak ae:K,L (ak*ae)=(L ak).comp (L ae):=fun ak ae=>by
  have:=q2z a0 ak.1 ae.1 a;rwa [t ae] at this
 let d:=e a;obtain ⟨a2,a8,m⟩:=Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 ((mH k).isInteriorPoint_iff.1 ay))
 have av:oBl d a2⊆rgH k :=m.trans (eTR a);let y:Set W:=e.source∩e ⁻¹' oBl d a2
 have aj:IsOpen y :=(cEO (I:=mH k) a).isOpen_inter_preimage (oES (I:=mH k) a) oOB;have a3:a∈y:=⟨mES a,mBS a8⟩
 have aw:Continuous (fun p:K×W=>p.1.1•p.2) :=a0.continuous.comp ((continuous_subtype_val.comp cFs).prodMk cSd)
 obtain ⟨bc,aq,_,az,am,ag,al⟩:=generalized_tube_lemma isCompact_univ
  isCompact_singleton (aj.preimage aw) (fun p hp=>by
   have:p.2=a:=mem_singleton_iff.1 hp.2;change p.1.1•p.2∈y;rw [this,t p.1];exact a3)
 let r:Set W := ⋃ h:K,(fun x:W=>h.1•x) ⁻¹' (aq∩y)
 have ao:IsOpen r:=isOpen_iUnion fun h =>(az.inter aj).preimage (a0.continuous.comp (continuous_const.prodMk cId));have b1:a∈r:=mem_iUnion.2 ⟨1,by
  change (1:Trs k)•a∈aq∩y;rw [oSm];exact ⟨ag (mem_singleton a),a3⟩⟩
 have ab:r⊆y:=by
  intro x hx;rcases mem_iUnion.1 hx with ⟨h,b8,_⟩
  have:=al (mk_mem_prod (am (mem_univ h⁻¹)) b8);change h⁻¹.1•(h.1•x)∈y at this;rwa [← mul_smul,Subgroup.coe_inv,inv_mul_cancel,oSm] at this
 have ac:∀ (h:K),∀ x∈r,h.1•x∈r:=by
  intro h x hx;rcases mem_iUnion.1 hx with ⟨g,hg⟩
  refine mem_iUnion.2 ⟨g*h⁻¹, ?_⟩;change (g.1*h⁻¹.1)•(h.1•x)∈aq∩y;rwa [mul_smul,← mul_smul h⁻¹.1 h.1 x,Subgroup.coe_inv,inv_mul_cancel,oSm]
 let b:Set (Euc k):=oBl d a2∩e.symm ⁻¹' r;have l:IsOpen b :=((cES a).mono m).isOpen_inter_preimage oOB ao;have as:d∈b:=⟨mBS a8,by
  change e.symm (e a)∈r;rwa [e.left_inv (mES a)]⟩
 have q:∀ (h:K),∀ z∈b,h.1•e.symm z∈y∧e (h.1•e.symm z)∈b:=by
  intro h z hz;have hu:h.1•e.symm z∈r:=ac h _ hz.2;have b3:h.1•e.symm z∈y:=ab hu;refine ⟨b3,b3.2, ?_⟩
  change e.symm (e (h.1•e.symm z))∈r;rwa [e.left_inv b3.1]
 let Kpos:TopologicalSpace.PositiveCompacts K :=
  ⟨⟨univ,isCompact_univ⟩,by simp⟩
 let _:MeasurableSpace K:=borel K;have:BorelSpace K:=⟨rfl⟩;let ad:Measure K:=Measure.haarMeasure Kpos
 have b6:Measure.IsMulLeftInvariant ad:=Measure.isMulLeftInvariant_haarMeasure Kpos;have a6:ad univ=1:=Measure.haarMeasure_self (K₀:=Kpos)
 have b4:IsProbabilityMeasure ad:=⟨a6⟩;have a5:ad.real univ=1:=by simp [Measure.real,a6]
 let c:K→Euc k→Euc k:=fun h z=>e (h.1•e.symm z);let f:Euc k→Euc k:=fun z => ∫ h:K,L h⁻¹ (c h z - d) ∂ad;have ap:f d=0:=by
  have:(fun h:K=>L h⁻¹ (c h d - d))=fun _=>0:=by
   ext h;dsimp only [c,d];rw [e.left_inv (mES a),t h,sSf,mZr]
  dsimp only [f];rw [this,integral_zero]
 have ah:∀ (g:K),∀ z∈b,f (c g z)=L g (f z):=by
  intro g z hz
  have b5:Continuous (fun h:K=>L h⁻¹ (c h z - d)) :=(a1.comp continuous_inv).clm_apply (((cEO (I:=mH k) a).comp_continuous
     (a0.continuous.comp (continuous_subtype_val.prodMk cCt))
     fun h=>(q h z hz).1.1).sub cCt)
  rw [← (L g).integral_comp_comm (b5.integrable_of_hasCompactSupport (hKC _))];dsimp only [f]
  have b7:(fun h:K=>L h⁻¹ (c h (c g z) - d)) =fun h:K=>L g (L (g*h)⁻¹ (c (g*h) z - d)):=by
   ext h;have au:g*h=h*g:=sEx (mul_comm g.1 h.1);have hm:g*(g*h)⁻¹ = h⁻¹ := by
    rw [au,_root_.mul_inv_rev,← mul_assoc,mul_inv_cancel,oMl]
   have h1:L g (L (g*h)⁻¹ (c (g*h) z - d)) =L h⁻¹ (c (g*h) z - d):=by
    have hc:=dCF (ax g (g*h)⁻¹) (c (g*h) z - d);rw [hm] at hc;exact hc.symm
   rw [h1,au];dsimp only [c];rw [e.left_inv (q g z hz).1.1,← mul_smul];rfl
  rw [b7];exact integral_mul_left_eq_self (fun h:K=>L g (L h⁻¹ (c h z - d))) g
 have aa:∀ h:K,ContDiffOn ℝ ∞ (c h) b:=fun h z hz=>by
  have h1:CMDW 𝓘(ℝ,Euc k) (mH k) ∞ e.symm b z :=(dES (n:=∞) (I:=mH k) (x:=a) z (m hz.1)).mono (fun _ hw=>m hw.1)
  have h2:=((q2u a0 h.1) (e.symm z)).comp_contMDiffWithinAt z h1
  have h3:CMDA (mH k) 𝓘(ℝ,Euc k) ∞ e (h.1•e.symm z) :=
   contMDiffAt_extChartAt' (by simpa [e,extChartAt_source] using (q h z hz).1.1)
  exact contMDiffWithinAt_iff_contDiffWithinAt.1 (h3.comp_contMDiffWithinAt z h2)
 have j:ContinuousOn (fun p:K×Euc k=>fderiv ℝ (c p.1) p.2) (univ×ˢb) :=q4e a0 a m l inter_subset_left (fun h z hz=>(q h z hz).1.1)
 let a7:Euc k→Euc k→L[ℝ]Euc k :=
  fun z => ∫ h:K,(L h⁻¹).comp (fderiv ℝ (c h) z) ∂ad
 have an:ContinuousOn (fun p:K×Euc k=>(L p.1⁻¹).comp (fderiv ℝ (c p.1) p.2)) (univ×ˢb) :=isBoundedBilinearMap_comp.continuous.comp_continuousOn
   (((a1.comp continuous_inv).comp cFs).continuousOn.prodMk j)
 have s:∀ ar∈b,HFD f (a7 ar) ar:=fun ar b2 =>q4f ad l (fun z hz=>(a1.comp continuous_inv).clm_apply (((cEO (I:=mH k) a).comp_continuous
     (a0.continuous.comp (continuous_subtype_val.prodMk cCt))
     fun h=>(q h z hz).1.1).sub cCt))
   an (fun h z hz=>(L h⁻¹).hasFDerivAt.comp z ((((aa h).differentiableOn q27 z hz).differentiableAt (l.mem_nhds hz)).hasFDerivAt.sub_const d)) b2
 have a4:ContinuousOn a7 b :=q4d ad a5 l (isBoundedBilinearMap_comp.continuous.comp_continuousOn
    (((a1.comp continuous_inv).comp cFs).continuousOn.prodMk j))
 have b0:ContDiffOn ℝ 1 f b:=by
  rw [show (1:ℕ∞ω)=(0:ℕ)+1 by norm_cast,
   contDiffOn_succ_iff_fderiv_of_isOpen l]
  exact ⟨fun z hz=>(s z hz).differentiableAt.differentiableWithinAt,
   by simp,contDiffOn_zero.2 (a4.congr fun z hz=>(s z hz).fderiv)⟩
 have ai:a7 d=cLI ℝ (Euc k):=by
  have bb:∀ h:K,fderiv ℝ (c h) d=L h:=fun h=>by
   have hm:=(((q2u a0 h.1) a).mdifferentiableAt q27).hasMFDerivAt.2
   have ba:HFDW (c h) (L h) (rgH k) d :=hm.congr
     (fun z _=>by change e (h.1•e.symm z)=ecH k (h.1•a) (h.1•e.symm z);rw [t h]) (by change e (h.1•e.symm d)=ecH k (h.1•a) (h.1•e.symm d);rw [t h])
   exact (ba.hasFDerivAt (fSu (bMN d a8) av)).fderiv
  have b9:(fun h:K=>(L h⁻¹).comp (fderiv ℝ (c h) d)) =fun _=>cLI ℝ (Euc k):=by
   ext h u;rw [bb h,cCA,a9];rfl
  dsimp only [a7];rw [b9,integral_const,a5,oSm]
 exact ⟨a2,b,f,a7,a8,m,l,as,inter_subset_left,fun h z hz=>⟨(q h z hz).1.1,(q h z hz).2⟩,s,a4,b0,ap,ai,ah⟩
lemma q4h {k:ℕ} {U:Set (Euc k)} {D:Euc k→Euc k→L[ℝ]Euc k} (s:ContinuousOn D U) {G:Euc k→Euc k→L[ℝ]Euc k} (n:∀ w∈U,∃ d:Euc k≃L[ℝ]Euc k,
   (d:Euc k→L[ℝ]Euc k)=D w∧G w=(d.symm:Euc k→L[ℝ]Euc k)) :
  ContinuousOn G U:=by
 let b:=EuclideanSpace.basisFun (Fin (k+1)) ℝ
 let a:(Euc k→L[ℝ]Euc k)→Matrix (Fin (k+1)) (Fin (k+1)) ℝ :=
  fun A=>LinearMap.toMatrix b.toBasis b.toBasis A.toLinearMap
 let c:Matrix (Fin (k+1)) (Fin (k+1)) ℝ→Euc k→L[ℝ]Euc k :=
  fun M=>(Matrix.toLin b.toBasis b.toBasis M).toContinuousLinearMap
 have m:Continuous a :=
  cPi fun i=>cPi fun j=>by
   have z:Continuous (fun A:Euc k→L[ℝ]Euc k=>(A (b.toBasis j)).ofLp i) :=(EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
     (ContinuousLinearMap.apply ℝ (Euc k) (b.toBasis j)).continuous
   refine z.congr fun A => ?_;simp [a,LinearMap.toMatrix_apply,b,EuclideanSpace.basisFun_repr]
 have f:Continuous c:=by
  have:c=fun M => ∑ i, ∑ j,M i j•((innerSL ℝ (b j)).smulRight (b i)):=by
   refine funext fun M=>cEx fun u => ?_
   simp only [c,LinearMap.coe_toContinuousLinearMap',Matrix.toLin_apply,Matrix.mulVec,dotProduct,rSu,rSA,cSR,innerSL_apply_apply]
   refine fSc rfl fun i _ => ?_;rw [Finset.sum_smul];refine fSc rfl fun j _ => ?_
   change (M i j*(b.repr u).ofLp j)•b i=M i j•(@inner ℝ (Euc k) _ (b j) u•b i);rw [b.repr_apply_apply,smul_smul]
  rw [this];refine continuous_finsetSum Finset.univ fun i _=>continuous_finsetSum Finset.univ fun j _ => ?_
  have r:Continuous (fun M:Matrix (Fin (k+1)) (Fin (k+1)) ℝ=>M i j) :=(cAp j).comp (cAp i);exact r.smul cCt
 have l:ContinuousOn (fun M:Matrix (Fin (k+1)) (Fin (k+1)) ℝ=>M⁻¹)
   {M | M.det≠0} :=
  ((continuous_id.matrix_det.continuousOn.inv₀ fun _ h=>h).smul
   continuous_id.matrix_adjugate.continuousOn).congr fun M _=>by
    change M⁻¹ = M.det⁻¹ • M.adjugate;rw [Matrix.inv_def,Ring.inverse_eq_inv]
 have e:∀ w∈U,(a (D w)).det≠0:=fun w q=>by
  obtain ⟨d,g,_⟩:=n w q;dsimp only [a];rw [LinearMap.det_toMatrix,← g];exact (LinearEquiv.isUnit_det' d.toLinearEquiv).ne_zero
 refine (f.comp_continuousOn (l.comp (m.comp_continuousOn s) e)).congr fun w q => ?_;obtain ⟨d,g,t⟩:=n w q;rw [t];refine cEx fun u => ?_
 have p:a (D w)*(a (D w))⁻¹ = 1 :=Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (e w q));have x:D w (c (a (D w))⁻¹ u)=u:=by
  change (D w).toLinearMap (Matrix.toLin b.toBasis b.toBasis (a (D w))⁻¹ u)=u
  have:=LinearMap.ext_iff.1 ((Matrix.toLin_mul b.toBasis b.toBasis b.toBasis (a (D w)) (a (D w))⁻¹).symm.trans
    (by rw [p,Matrix.toLin_one])) u
  simpa [a,Matrix.toLin_toMatrix] using this
 exact d.injective (by
  have hl:d (d.symm u)=u:=d.apply_symm_apply u;have y:d (c (a (D w))⁻¹ u)=u:=by
   change (d:Euc k→L[ℝ]Euc k) (c (a (D w))⁻¹ u)=u;rwa [g]
  exact hl.trans y.symm)
lemma q4i {k:ℕ} (B:Euc k→L[ℝ]Euc k→L[ℝ]ℝ) (b:∀ u:Euc k,u≠0→0<B u u) : ∃ c:ℝ,0<c∧∀ w:Euc k,c * ‖w‖ ^ 2≤B w w:=by
 obtain ⟨u,f,d⟩:=(isCompact_sphere (0:Euc k) 1).exists_isMinOn (NormedSpace.sphere_nonempty.2 zero_le_one) (B.continuous.clm_apply cId).continuousOn
 have e : ‖u‖ = 1:=by simpa using f
 refine ⟨B u u,b u fun h=>by simp [h] at e,fun w => ?_⟩
 by_cases j:w=0
 · simp [j]
 · have g:0 < ‖w‖ := norm_pos_iff.2 j;have m : ‖w‖⁻¹ • w∈Metric.sphere (0:Euc k) 1:=by
    rw [mem_sphere_zero_iff_norm,nSM,norm_inv,norm_norm,inv_mul_cancel₀ g.ne']
   have a:=mRN (d m) (sNN ‖w‖);have l:B (‖w‖⁻¹ • w) (‖w‖⁻¹ • w) * ‖w‖ ^ 2=B w w:=by
    simp only [mSm,rSA,sEM];have : ‖w‖ ≠ 0:=g.ne';field_simp
   dsimp only [id_eq] at a;rwa [l] at a
lemma q4j {k:ℕ} (A:Euc k→L[ℝ]Euc k) (r : ‖A - cLI ℝ (Euc k)‖ < (1/2:ℝ)) : ∃ eqv:Euc k≃L[ℝ]Euc k,(eqv:Euc k→L[ℝ]Euc k)=A:=by
 have d:Injective A:=by
  rw [injective_iff_map_eq_zero];intro u q;by_contra n;have s:0 < ‖u‖ := norm_pos_iff.2 n
  have t : ‖A u - u‖ ≤ (1/2:ℝ) * ‖u‖ :=((A - cLI ℝ (Euc k)).le_opNorm u).trans (mRN r.le s.le);rw [q,zero_sub,nNg] at t;linarith
 let b:=EuclideanSpace.basisFun (Fin (k+1)) ℝ;let M:Matrix (Fin (k+1)) (Fin (k+1)) ℝ:=LinearMap.toMatrix b.toBasis b.toBasis A.toLinearMap
 have c:IsUnit M.det:=isUnit_iff_ne_zero.2 fun x=>by
  obtain ⟨v,l,m⟩:=Matrix.exists_mulVec_eq_zero_iff.2 x;let u:Euc k:=b.toBasis.equivFun.symm v
  have f:u≠0:=fun h=>l (b.toBasis.equivFun.symm.injective (h.trans (mZr _).symm));have p:A u=0:=b.toBasis.equivFun.injective (by
   rw [mZr];ext i;have:=cFn m i
   simpa [M,u,Matrix.mulVec,dotProduct,LinearMap.toMatrix_apply,Module.Basis.equivFun_apply,map_sum,map_smul,Finset.sum_apply,mul_comm] using this)
  exact f (d (p.trans A.map_zero.symm))
 let B:Euc k→L[ℝ]Euc k := ∑ i, ∑ j,M⁻¹ i j•(innerSL ℝ (b j)).smulRight (b i);have a:∀ u:Euc k,B u=Matrix.toLin b.toBasis b.toBasis M⁻¹ u:=fun u=>by
  simp only [B,rSu,rSA,cSR,innerSL_apply_apply,Matrix.toLin_apply,Matrix.mulVec,dotProduct];refine fSc rfl fun i _ => ?_
  rw [Finset.sum_smul];refine fSc rfl fun j _ => ?_;change M⁻¹ i j•(@inner ℝ (Euc k) _ (b j) u•b i)=(M⁻¹ i j*(b.repr u).ofLp j)•b i
  rw [b.repr_apply_apply,smul_smul]
 have g:RightInverse B A:=fun u=>by
  rw [a]
  have:=LinearMap.ext_iff.1 ((Matrix.toLin_mul b.toBasis b.toBasis b.toBasis M M⁻¹).symm.trans
   (by rw [Matrix.mul_nonsing_inv M c,Matrix.toLin_one])) u
  simpa [M,Matrix.toLin_toMatrix] using this
 have e:LeftInverse B A:=fun u=>by
  rw [a]
  have:=LinearMap.ext_iff.1 ((Matrix.toLin_mul b.toBasis b.toBasis b.toBasis M⁻¹ M).symm.trans
   (by rw [Matrix.nonsing_inv_mul M c,Matrix.toLin_one])) u
  simpa [M,Matrix.toLin_toMatrix] using this
 exact ⟨ContinuousLinearEquiv.equivOfInverse A B e g,rfl⟩
lemma q4k {k:ℕ} {W:Type u} [TopS W] [ChS (Half k) W] [IsMf (mH k) ∞ W] [MulA (Trs k) W] [T2Space W] (b7:CMD ((tM k).prod (mH k)) (mH k) ∞
   (fun p:Trs k×W=>p.1•p.2))
  (gm:q37 k W) (b:W) (b5:b∈(mH k).interior W) (bf:b∈closure (q44 k W))
  (K:Subgroup (Trs k)) (a4:IsClosed (K:Set (Trs k))) (a1:∀ h:K,h.1•b=b)
  (as:@Continuous K (Euc k→L[ℝ]Euc k) _ _ (fun h:K=>q2x h.1 b)) :
  let e:=ecH k b
  ∃ (a5 c j:ℝ) (m:Set (Euc k)) (a:OpenPartialHomeomorph (Euc k) (Euc k)),0<a5∧0<c∧0<j ∧oBl (e b) a5⊆e.target ∧IsOpen m∧m⊆oBl (e b) a5 ∧(∀ (h:K),∀ z∈m,
     h.1•e.symm z∈e.source∧e (h.1•e.symm z)∈m) ∧
   a.symm 0=e b ∧ (∀ w∈oBl (0:Euc k) c,w∈a.target∧a.symm w∈m) ∧
   (∀ w∈oBl (0:Euc k) c,HasStrictFDerivAt a.symm (fderiv ℝ a.symm w) w) ∧
   fderiv ℝ a.symm 0=cLI ℝ (Euc k) ∧
   ContDiffOn ℝ 1 a.symm (oBl (0:Euc k) c) ∧ ({w:Euc k | gm.g b w w<j^2}⊆oBl (0:Euc k) c) ∧
   (∀ (h:K) (w:Euc k),gm.g b w w<j^2 →h.1•e.symm (a.symm w) =e.symm (a.symm ((q2x h.1 b:Euc k→L[ℝ]Euc k) w))) ∧ (∀ h:K,(q2x h.1 b:Euc k→L[ℝ]Euc k)=cLI ℝ (Euc k)→h=1):=by
 intro e;have:CmpS K:=isCompact_iff_compactSpace.1 a4.isCompact;let L:K→Euc k→L[ℝ]Euc k:=fun h=>q2x h.1 b
 have ar:∀ (h:K) (u v:Euc k),gm.g b (L h u) (L h v)=gm.g b u v:=fun h u v=>by
  have:=gm.inv h.1 b u v;rwa [a1 h] at this
 obtain ⟨a5,m,ag,b3,aw,a6,q,ac,ab,b2,hΦ_fderiv,hDΦ_cont,hΦ_c1,hΦ_z₀,hDΦ_z₀,hΦ_equiv⟩ :=q4g b7 b b5 K a4 a1 as;let ad:=e b
 have f:HasStrictFDerivAt ag (ContinuousLinearEquiv.refl ℝ (Euc k):Euc k→L[ℝ]Euc k) ad:=by
  have hs:=(hΦ_c1.contDiffAt (q.mem_nhds ac)).hasStrictFDerivAt one_ne_zero;rwa [(hΦ_fderiv ad ac).fderiv,hDΦ_z₀] at hs
 let a:=f.toOpenPartialHomeomorph ag;have r:ad∈a.source:=f.mem_toOpenPartialHomeomorph_source;have ai:(0:Euc k)∈a.target:=by
  rw [← hΦ_z₀];exact f.image_mem_toOpenPartialHomeomorph_target
 have l:a.symm 0=ad:=by
  have:=a.left_inv r;rwa [f.toOpenPartialHomeomorph_coe,hΦ_z₀] at this
 have au:IsOpen {w∈a.target | a.symm w∈m ∧ ‖b3 (a.symm w) - cLI ℝ (Euc k)‖ < (1/2:ℝ)}:=by
  have h1:IsOpen (a.target∩a.symm ⁻¹' m) :=a.continuousOn_invFun.isOpen_inter_preimage a.open_target q
  have hc:ContinuousOn (fun w => ‖b3 (a.symm w) - cLI ℝ (Euc k)‖) (a.target∩a.symm ⁻¹' m) :=
   ((hDΦ_cont.comp (a.continuousOn_invFun.mono inter_subset_left) fun _ h=>h.2).sub cOC).norm
  convert hc.isOpen_inter_preimage h1 (isOpen_lt (cId (X:=ℝ)) (cCt (y:=(1/2:ℝ)))) using 1
  ext w;simp only [mem_inter_iff,mem_preimage];exact ⟨fun h=>⟨⟨h.1,h.2.1⟩,h.2.2⟩,fun h=>⟨h.1.1,h.1.2,h.2⟩⟩
 obtain ⟨c,a2,d⟩:=Metric.isOpen_iff.1 au 0
  ⟨ai,by rwa [l],by rw [l,hDΦ_z₀,sSf,nZr];norm_num⟩
 have n:∀ w∈oBl (0:Euc k) c,∃ ak:Euc k≃L[ℝ]Euc k,(ak:Euc k→L[ℝ]Euc k)=b3 (a.symm w) ∧
     HasStrictFDerivAt a.symm (ak.symm:Euc k→L[ℝ]Euc k) w:=fun w hw=>by
  have hg:=d hw;obtain ⟨ak,ah⟩:=q4j (b3 (a.symm w)) hg.2.2;refine ⟨ak,ah,a.hasStrictFDerivAt_symm hg.1 ?_⟩
  have hs:=(hΦ_c1.contDiffAt (q.mem_nhds hg.2.1)).hasStrictFDerivAt one_ne_zero;rwa [(hΦ_fderiv _ hg.2.1).fderiv,← ah] at hs
 have bi:fderiv ℝ a.symm 0=cLI ℝ (Euc k) :=
  (a.hasStrictFDerivAt_symm ai (by rwa [l])).hasFDerivAt.fderiv
 have a3:ContinuousOn (fderiv ℝ a.symm) (oBl (0:Euc k) c) :=q4h (hDΦ_cont.comp (a.continuousOn_invFun.mono fun w hw=>(d hw).1) fun w hw=>(d hw).2.1)
   (fun w hw=>by
     obtain ⟨ak,ah,hs⟩:=n w hw;exact ⟨ak,ah,hs.hasFDerivAt.fderiv⟩)
 have aa:DifferentiableOn ℝ a.symm (oBl (0:Euc k) c):=fun w hw=>by
  obtain ⟨_,_,hs⟩:=n w hw;exact hs.hasFDerivAt.differentiableAt.differentiableWithinAt
 have al:ContDiffOn ℝ 1 a.symm (oBl (0:Euc k) c):=by
  rw [show (1:ℕ∞ω)=(0:ℕ)+1 by norm_cast,
   contDiffOn_succ_iff_fderiv_of_isOpen oOB]
  exact ⟨aa,by simp,contDiffOn_zero.2 a3⟩
 let t:Euc k→W:=fun w=>e.symm (a.symm w)
 have af:ContinuousOn t (oBl (0:Euc k) c) :=(cES b).comp (a.continuousOn_invFun.mono fun w hw=>(d hw).1) fun w hw=>a6 (ab (d hw).2.1)
 let Good:Set (K×Euc k) :=
  {p | p.2∈oBl (0:Euc k) c ∧p.1.1•t p.2∈e.source∧e (p.1.1•t p.2)∈a.source}
 have ax:IsOpen Good:=by
  have bl:ContinuousOn (fun p:K×Euc k=>p.1.1•t p.2) (univ×ˢoBl (0:Euc k) c) :=b7.continuous.comp_continuousOn
     ((continuous_subtype_val.comp cFs).continuousOn.prodMk (af.comp continuous_snd.continuousOn fun p hp=>hp.2))
  have h1:=bl.isOpen_inter_preimage (isOpen_univ.prod oOB) (oES (I:=mH k) b)
  have bn:ContinuousOn (fun p:K×Euc k=>e (p.1.1•t p.2)) ((univ×ˢoBl (0:Euc k) c)∩(fun p=>p.1.1•t p.2) ⁻¹' e.source) :=
   (cEO (I:=mH k) b).comp (bl.mono inter_subset_left) fun _ h=>h.2
  convert bn.isOpen_inter_preimage h1 a.open_source using 1;ext p;exact ⟨fun h=>⟨⟨⟨trivial,h.1⟩,h.2.1⟩,h.2.2⟩,fun h=>⟨h.1.1.2,h.1.2,h.2⟩⟩
 obtain ⟨bq,br,_,ba,ap,bc,aq⟩:=generalized_tube_lemma isCompact_univ
  isCompact_singleton ax (fun p hp=>by
   have be:p.2=0:=mem_singleton_iff.1 hp.2;have b6:t 0=b:=by
     dsimp only [t];rw [l,e.left_inv (mES b)]
   refine ⟨?_, ?_, ?_⟩
   · rw [be];exact mBS a2
   · rw [be,b6,a1 p.1];exact mES b
   · rw [be,b6,a1 p.1];exact r)
 obtain ⟨bg,ay,av⟩:=Metric.isOpen_iff.1 ba 0 (bc (mem_singleton 0));let s:=min (c/2) bg;have b1:0<s:=lt_min (hPs a2) ay
 have ae:s<c:=(mLL _ _).trans_lt (hLS a2);obtain ⟨cg,bb,b4⟩:=q4i (gm.g b) (gm.pos b);let j:ℝ:=Real.sqrt cg*s;have aj:0<j:=mPs (Real.sqrt_pos.2 bb) b1
 have a7:{w:Euc k | gm.g b w w<j^2}⊆oBl (0:Euc k) s :=
  fun w (hw:gm.g b w w<j^2)=>by
   rw [mem_ball_zero_iff]
   have h1:cg * ‖w‖ ^ 2<cg*s^2 :=
     (b4 w).trans_lt (hw.trans_eq (by dsimp [j];rw [mul_pow,Real.sq_sqrt bb.le]))
   have h2 : ‖w‖ ^ 2<s^2:=lt_of_mul_lt_mul_left h1 bb.le;nlinarith [nNn w]
 have x:{w:Euc k | gm.g b w w<j^2}⊆oBl (0:Euc k) c :=a7.trans (bSB ae.le)
 have a0:∀ (h:K) (w:Euc k),gm.g b w w<j^2 →
   h.1•t w=t (L h w):=fun h w hw=>by
  have bo:w∈oBl (0:Euc k) s:=a7 hw;have bm:w∈oBl (0:Euc k) c:=x hw
  have b9:L h w∈oBl (0:Euc k) c :=
   x (show gm.g b (L h w) (L h w)<j^2 by rwa [ar])
  have hg:(h,w)∈Good :=aq (mk_mem_prod (ap (mem_univ h)) (av (bSB (mLR _ _) bo)));have az:a (e (h.1•t w))=a (a.symm (L h w)):=by
   have bj:ag (a.symm w)=w:=by
     rw [← f.toOpenPartialHomeomorph_coe];exact a.right_inv (d bm).1
   rw [a.right_inv (d b9).1,f.toOpenPartialHomeomorph_coe];exact (hΦ_equiv h (a.symm w) (d bm).2.1).trans (cAg (L h) bj)
  have bd:e (h.1•t w)=a.symm (L h w) :=a.injOn hg.2.2 (a.map_target (d b9).1) az;dsimp only [t];rw [← bd,e.left_inv hg.2.1]
 have a8:∀ h:K,L h=cLI ℝ (Euc k)→h=1:=by
  have am:IsOpen {w:Euc k | gm.g b w w<j^2} :=isOpen_lt ((gm.g b).isBoundedBilinearMap.continuous.comp (continuous_id.prodMk cId)) cCt
  let b8:Set W:=e.source∩e ⁻¹' oBl ad a5;have b0:IsOpen b8 :=(cEO (I:=mH k) b).isOpen_inter_preimage (oES (I:=mH k) b) oOB
  let UB:Set W:=b8∩e ⁻¹' (a.source∩a ⁻¹' {w:Euc k | gm.g b w w<j^2})
  have bk:IsOpen UB :=((cEO (I:=mH k) b).mono inter_subset_left).isOpen_inter_preimage b0 (a.continuousOn.isOpen_inter_preimage a.open_source am)
  have ao:b∈UB :=
   ⟨⟨mES b,mBS aw⟩,r,by
     change gm.g b (a (e b)) (a (e b))<j^2;rw [f.toOpenPartialHomeomorph_coe,hΦ_z₀];simp [aj]⟩
  obtain ⟨xf,a9,an⟩:=mem_closure_iff.1 bf UB bk ao;intro h bp;apply sEx;refine an h.1 ?_;have bh:t (a (e xf))=xf:=by
   dsimp only [t];rw [a.left_inv a9.2.1,e.left_inv a9.1.1]
  rw [← bh,a0 h (a (e xf)) a9.2.2,bp,ContinuousLinearMap.id_apply]
 exact ⟨a5,c,j,m,a,aw,a2,aj,a6,q,ab,b2,l,fun w hw=>⟨(d hw).1,(d hw).2.1⟩,
  fun w hw=>by
       obtain ⟨_,_,hs⟩:=n w hw;rwa [hs.hasFDerivAt.fderiv],
  bi,al,x,
  a0,a8⟩
lemma q4l {k:ℕ} {W:Type u} [TopS W] [ChS (Half k) W] [IsMf (mH k) ∞ W] [MulA (Trs k) W] (a6:CMD ((tM k).prod (mH k)) (mH k) ∞
    (fun p:Trs k×W=>p.1•p.2))
  (b:W) (a8:b∈(mH k).interior W) (K:Subgroup (Trs k))
  (c:∀ v∈LinearMap.ker (q3n (k:=k) b).toLinearMap,q2i k v∈K) (hK_fix:∀ h:K,h.1•b=b) :
  let g:Submodule ℝ (Fin k→ℝ):=LinearMap.ker (q3n (k:=k) b).toLinearMap;let L:K→Euc k→L[ℝ]Euc k:=fun h=>q2x h.1 b
  ∃ DL0:(Fin k→ℝ)→L[ℝ]Euc k→L[ℝ]Euc k,∀ (v:g) (a:ℝ),HDA (fun t:ℝ=>L ⟨q2i k (t•v.1),c _ (g.smul_mem t v.2)⟩)
      ((L ⟨q2i k (a•v.1),c _ (g.smul_mem a v.2)⟩).comp (DL0 v.1)) a:=by
 intro g L;have a7:∀ y r:K,L (y*r)=(L y).comp (L r):=fun y r=>by
  have:=q2z a6 y.1 r.1 b;rwa [hK_fix r] at this
 let e:=ecH k b;let d:=e b;obtain ⟨ad,a4,a1⟩:=Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 ((mH k).isInteriorPoint_iff.1 a8))
 have q:oBl d ad⊆rgH k :=a1.trans (eTR b);obtain ⟨ε,aq,_,ah⟩:=q3y a6 b;let x:=min ε ad;have l:0<x:=lt_min aq a4
 let Fexp:(Fin k→ℝ)×Euc k→Euc k:=fun p=>e (q2i k p.1•e.symm p.2);let We:=oBl (0:Fin k→ℝ) x×ˢoBl d x;have aa:IsOpen We:=Metric.isOpen_ball.prod oOB
 have j:ContDiffOn ℝ ∞ Fexp We:=ah.mono fun p hp =>⟨⟨bSB (mLL _ _) hp.1,bSB (mLL _ _) hp.2⟩,trivial,q (bSB (mLR _ _) hp.2)⟩
 let ai:=ContinuousLinearMap.inr ℝ (Fin k→ℝ) (Euc k)
 let a3:((Fin k→ℝ)×Euc k→L[ℝ]Euc k)→L[ℝ]Euc k→L[ℝ]Euc k :=
  (ContinuousLinearMap.compL ℝ (Euc k) ((Fin k→ℝ)×Euc k) (Euc k)).flip ai
 let Lexp:(Fin k→ℝ)→Euc k→L[ℝ]Euc k:=fun s=>a3 (fderiv ℝ Fexp (s,d))
 have a0:∀ s (hs:s∈g),s∈oBl (0:Fin k→ℝ) x →
    Lexp s=L ⟨q2i k s,c s hs⟩:=fun s hs al=>by
  have aj:(s,d)∈We:=⟨al,mBS l⟩
  have ar:HFD Fexp (fderiv ℝ Fexp (s,d)) (s,d) :=((j.differentiableOn q27 _ aj).differentiableAt (aa.mem_nhds aj)).hasFDerivAt
  let a9:Euc k→Euc k:=fun z=>e (q2i k s•e.symm z);have am:HFD a9 (Lexp s) d:=ar.comp d (hasFDerivAt_prodMk_right s d)
  have hm:=(((q2u a6 (q2i k s)) b).mdifferentiableAt q27).hasMFDerivAt.2;have ac:q2i k s•b=b:=hK_fix ⟨q2i k s,c s hs⟩
  have au:HFDW a9 (L ⟨q2i k s,c s hs⟩) (rgH k) d :=
    hm.congr (fun z _=>by change e (q2i k s•e.symm z)=ecH k (q2i k s•b) (q2i k s•e.symm z);rw [ac])
     (by change e (q2i k s•e.symm d)=ecH k (q2i k s•b) (q2i k s•e.symm d);rw [ac])
  exact am.unique (au.hasFDerivAt (fSu (bMN d a4) q))
 have ao:ContDiffOn ℝ ∞ (fderiv ℝ Fexp) We:=j.fderiv_of_isOpen aa (m:=∞) (by simp)
 have af:ContDiffOn ℝ ∞ Lexp (oBl (0:Fin k→ℝ) x) :=a3.contDiff.comp_contDiffOn (ao.comp (contDiff_id.prodMk contDiff_const).contDiffOn
     fun s hs=>⟨hs,mBS l⟩)
 have n:HFD Lexp (fderiv ℝ Lexp 0) 0 :=((af.differentiableOn q27 0 (mBS l)).differentiableAt (bMN 0 l)).hasFDerivAt
 refine ⟨fderiv ℝ Lexp 0,fun v a => ?_⟩;let DL0:=fderiv ℝ Lexp 0;have as:HDA (fun h:ℝ=>L ⟨q2i k (h•v.1),c _ (g.smul_mem h v.2)⟩) (DL0 v.1) 0:=by
  have ab:HDA (fun h:ℝ=>h•v.1) v.1 0:=by
    simpa using (hDI (0:ℝ)).smul_const v.1
  have a2:HFD Lexp DL0 ((0:ℝ)•v.1):=by
    simpa only [zSm] using n
  have ap:∀ᶠ h in nhds (0:ℝ),h•v.1∈oBl (0:Fin k→ℝ) x :=ab.continuousAt.eventually (show oBl (0:Fin k→ℝ) x∈nhds ((0:ℝ)•v.1) by
      rw [zSm];exact bMN 0 l)
  exact (a2.comp_hasDerivAt 0 ab).congr_of_eventuallyEq
    (ap.mono fun h hh=>by dsimp only [Function.comp_apply];exact (a0 _ (g.smul_mem h v.2) hh).symm)
 let ag:K:=⟨q2i k (a•v.1),c _ (g.smul_mem a v.2)⟩
 let a5:(Euc k→L[ℝ]Euc k)→L[ℝ]Euc k→L[ℝ]Euc k :=
  ContinuousLinearMap.compL ℝ (Euc k) (Euc k) (Euc k) (L ag)
 have an:HDA (fun t:ℝ=>t - a) 1 a:=by
  simpa using (hDI a).sub_const a
 have ak:HDA (fun h:ℝ=>L ⟨q2i k (h•v.1),c _ (g.smul_mem h v.2)⟩)
    (DL0 v.1) (a - a):=by rw [sSf];exact as
 have ae:HDA (fun t:ℝ=>L ⟨q2i k ((t - a)•v.1),c _ (g.smul_mem _ v.2)⟩) (DL0 v.1) a:=by
  have hc:=HasFDerivAt.comp_hasDerivAt (f:=fun t:ℝ=>t - a) a ak.hasFDerivAt an
  simpa only [Function.comp_def,ContinuousLinearMap.toSpanSingleton_apply,oSm] using hc
 refine (a5.hasFDerivAt.comp_hasDerivAt a ae).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
 dsimp only [Function.comp_apply,a5,ContinuousLinearMap.compL_apply];rw [← a7];congr 1;apply sEx
 change q2i k (t•v.1)=q2i k (a•v.1)*q2i k ((t - a)•v.1);rw [← q2k];congr 1;rw [sub_smul];abel
lemma q4m {V:Type*} [NACG V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (g:Module.finrank ℝ V=2) :
  ∃ e₁ e₂:V,@inner ℝ V _ e₁ e₁=1∧@inner ℝ V _ e₂ e₂=1∧@inner ℝ V _ e₁ e₂=0 ∧ ∀ a:V,a=(@inner ℝ V _ e₁ a)•e₁+(@inner ℝ V _ e₂ a)•e₂:=by
 let b:=stdOrthonormalBasis ℝ V;let f:Fin (Module.finrank ℝ V):=⟨0,by omega⟩
 let d:Fin (Module.finrank ℝ V):=⟨1,by omega⟩
 have e:f≠d:=fun h=>by have:=cAg Fin.val h;norm_num [f,d] at this
 refine ⟨b f,b d,by simp [b],by simp [b],by simp [b,e],fun a => ?_⟩
 have k:=(b.sum_repr' a).symm;have c:(Finset.univ:Finset (Fin (Module.finrank ℝ V)))={f,d}:=by
  ext j;simp only [fMu,Finset.mem_insert,Finset.mem_singleton,true_iff,Fin.ext_iff,f,d];omega
 rw [c,Finset.sum_pair e] at k;exact k
lemma q4n {k:ℕ} {W:Type u} [TopS W] [ChS (Half k) W] [IsMf (mH k) ∞ W] [MulA (Trs k) W] (aq:∀ (m:ℕ) {V:Type} [NACG V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V],Module.finrank ℝ V=m →
    ∀ (S:Submodule ℝ (V→ₗ[ℝ]V)),(∀ A∈S,∀ x y:V,@inner ℝ V _ (A x) y = -@inner ℝ V _ x (A y)) →(∀ A∈S,∀ B∈S,A.comp B=B.comp A) →Module.finrank ℝ S≤m/2)
   (av:CMD ((tM k).prod (mH k)) (mH k) ∞ (fun p:Trs k×W=>p.1•p.2)) (gm:q37 k W) (e:W) (b5:e∈(mH k).interior W)
   (K:Subgroup (Trs k)) (f:∀ v∈LinearMap.ker (q3n (k:=k) e).toLinearMap,q2i k v∈K)
   (hK_fix:∀ h:K,h.1•e=e) (hL_faithful:∀ h:K,(q2x h.1 e:Euc k→L[ℝ]Euc k) = .id ℝ (Euc k)→h=1)
   (hd_pos:1≤Module.finrank ℝ (LinearMap.ker (q3n (k:=k) e).toLinearMap)) :
   let L:K→Euc k→L[ℝ]Euc k:=fun h=>q2x h.1 e
   ∃ (ab ae:Euc k),gm.g e ab ab=1∧gm.g e ae ae=1∧gm.g e ab ae=0 ∧(∀ w:Fin k→ℝ,gm.g e ab (q3n e w)=0) ∧(∀ w:Fin k→ℝ,gm.g e ae (q3n e w)=0) ∧
    (∀ h:K,L h ab∈Submodule.span ℝ ({ab,ae} : Set (Euc k)) ∧L h ae∈Submodule.span ℝ ({ab,ae} : Set (Euc k))) ∧
    Module.finrank ℝ (LinearMap.ker (q3n (k:=k) e).toLinearMap)=1:=by
 intro L;let l:Submodule ℝ (Fin k→ℝ):=LinearMap.ker (q3n (k:=k) e).toLinearMap;let d:ℕ:=Module.finrank ℝ l;have ah:L 1=cLI ℝ (Euc k):=q2y e
 have an:∀ ao ak:K,L (ao*ak)=(L ao).comp (L ak):=fun ao ak=>by
   have:=q2z av ao.1 ak.1 e;rwa [hK_fix ak] at this
 have aj:∀ (h:K) (u v:Euc k),gm.g e (L h u) (L h v)=gm.g e u v:=fun h u v=>by
   have:=gm.inv h.1 e u v;rwa [hK_fix h] at this
 have a5:∀ (h:K) (w:Fin k→ℝ),L h (q3n e w)=q3n e w:=fun h w=>by
   have:=q3q av h.1 e w;rwa [hK_fix h] at this
 obtain ⟨DL0,ad⟩:=q4l av e b5 K f hK_fix
 have ac:∀ v:l,HDA (fun t:ℝ=>L ⟨q2i k (t•v.1),f _ (l.smul_mem t v.2)⟩)
     (DL0 v.1) 0:=fun v=>by
   have h:=ad v 0
   have b1:(⟨q2i k ((0:ℝ)•v.1),f _ (l.smul_mem 0 v.2)⟩:K)=1 :=
    sEx (by simp [q2j])
   change HDA (fun t:ℝ=>L ⟨q2i k (t•v.1),f _ (l.smul_mem t v.2)⟩) ((L ⟨q2i k ((0:ℝ)•v.1),f _ (l.smul_mem 0 v.2)⟩).comp (DL0 v.1)) 0 at h
   rwa [b1,ah,ContinuousLinearMap.id_comp] at h
 have a4:∀ (v:l) (u:Euc k),HDA (fun t:ℝ=>L ⟨q2i k (t•v.1),f _ (l.smul_mem t v.2)⟩ u) (DL0 v.1 u) 0:=fun v u =>
   (ContinuousLinearMap.apply ℝ (Euc k) u).hasFDerivAt.comp_hasDerivAt 0 (ac v)
 have aa:∀ (v:l) (a b:Euc k),
    gm.g e (DL0 v.1 a) b = -gm.g e a (DL0 v.1 b):=fun v a b=>by
   let a7:ℝ→Euc k→L[ℝ]Euc k :=
    fun t=>L ⟨q2i k (t•v.1),f _ (l.smul_mem t v.2)⟩
   have bk:a7 0 = .id ℝ (Euc k):=by
    have b1:(⟨q2i k ((0:ℝ)•v.1),f _ (l.smul_mem 0 v.2)⟩:K)=1 :=
     sEx (by simp [q2j])
    dsimp only [a7];rw [b1,ah]
   have bj:HDA (fun t:ℝ=>(a7 t a,a7 t b)) (DL0 v.1 a,DL0 v.1 b) 0 :=
    ((a4 v a).hasFDerivAt.prodMk (a4 v b).hasFDerivAt).hasDerivAt.congr_deriv (by simp)
   have ba:HDA (fun t=>gm.g e (a7 t a) (a7 t b)) (gm.g e (a7 0 a) (DL0 v.1 b)+gm.g e (DL0 v.1 a) (a7 0 b)) 0:=by
    have hc:=((gm.g e).isBoundedBilinearMap.hasFDerivAt (a7 0 a,a7 0 b)).comp_hasDerivAt (0:ℝ) bj;exact hc
   have b2:(fun t=>gm.g e (a7 t a) (a7 t b))=fun _=>gm.g e a b :=funext fun _=>aj _ a b;have h0:gm.g e a (DL0 v.1 b)+gm.g e (DL0 v.1 a) b=0:=by
    simpa [bk] using ba.unique (b2▸hasDerivAt_const (0:ℝ) (gm.g e a b))
   linarith
 have af:∀ (v:l) (w:Fin k→ℝ),DL0 v.1 (q3n e w)=0:=fun v w=>by
   have b2:(fun t:ℝ=>L ⟨q2i k (t•v.1),f _ (l.smul_mem t v.2)⟩ (q3n e w))=fun _=>q3n e w:=funext fun _=>a5 _ w
   exact (a4 v (q3n e w)).unique (b2▸hasDerivAt_const (0:ℝ) (q3n e w))
 have am:∀ (v:l) (a:Euc k) (w:Fin k→ℝ),
    gm.g e (q3n e w) a=0→gm.g e (q3n e w) (DL0 v.1 a)=0:=fun v a w h0=>by
   have hs:=aa v (q3n e w) a;rw [af v w,mZr,_root_.zero_apply] at hs;linarith
 have al:∀ a1 q:l,(DL0 a1.1).comp (DL0 q.1)=(DL0 q.1).comp (DL0 a1.1):=by
   intro a1 q
   let a0:ℝ→Euc k→L[ℝ]Euc k :=
    fun s=>L ⟨q2i k (s•a1.1),f _ (l.smul_mem s a1.2)⟩
   let a9:ℝ→Euc k→L[ℝ]Euc k :=
    fun t=>L ⟨q2i k (t•q.1),f _ (l.smul_mem t q.2)⟩
   have b9:∀ s:ℝ,(a0 s).comp (DL0 q.1)=(DL0 q.1).comp (a0 s):=fun s=>by
    let cl:=ContinuousLinearMap.compL ℝ (Euc k) (Euc k) (Euc k) (a0 s);let cr:=(ContinuousLinearMap.compL ℝ (Euc k) (Euc k) (Euc k)).flip (a0 s)
    have ax:=cl.hasFDerivAt.comp_hasDerivAt 0 (ac q);have bd:=cr.hasFDerivAt.comp_hasDerivAt 0 (ac q);have bp:cl∘a9=cr∘a9:=funext fun t=>by
     change (a0 s).comp (a9 t)=(a9 t).comp (a0 s);dsimp only [a0,a9];rw [← an,← an];congr 1;exact sEx (mul_comm _ _)
    rw [bp] at ax;exact ax.unique bd
   let au:=(ContinuousLinearMap.compL ℝ (Euc k) (Euc k) (Euc k)).flip (DL0 q.1);let b0:=ContinuousLinearMap.compL ℝ (Euc k) (Euc k) (Euc k) (DL0 q.1)
   have ax:=au.hasFDerivAt.comp_hasDerivAt 0 (ac a1);have bd:=b0.hasFDerivAt.comp_hasDerivAt 0 (ac a1);rw [show au∘a0=b0∘a0 from funext b9] at ax
   exact ax.unique bd
 have a3:∀ v:l,DL0 v.1=0→v=0:=fun v ap=>by
   have b3:∀ t:ℝ,
     L ⟨q2i k (t•v.1),f _ (l.smul_mem t v.2)⟩ = .id ℝ (Euc k):=fun t=>by
    have bm:∀ s:ℝ,HDA
      (fun r:ℝ=>L ⟨q2i k (r•v.1),f _ (l.smul_mem r v.2)⟩) 0 s:=fun s=>by
     have h:HDA (fun r:ℝ=>L ⟨q2i k (r•v.1),f _ (l.smul_mem r v.2)⟩) ((L ⟨q2i k (s•v.1),f _ (l.smul_mem s v.2)⟩).comp (DL0 v.1)) s :=ad v s
     rwa [ap,ContinuousLinearMap.comp_zero] at h
    have h:=is_const_of_fderiv_eq_zero (fun s=>(bm s).differentiableAt)
     (fun s=>by rw [(bm s).hasFDerivAt.fderiv];exact cEx fun _=>by simp) t 0
    have b1:(⟨q2i k ((0:ℝ)•v.1),f _ (l.smul_mem 0 v.2)⟩:K)=1 :=
     sEx (by simp [q2j])
    rwa [b1,ah] at h
   apply sEx;funext j;by_contra bu;have bg:(v.1 j:ℝ)≠0:=bu;have bc:q2i k ((1/(4*v.1 j))•v.1)=1 :=cAg Subtype.val (hL_faithful _ (b3 (1/(4*v.1 j))))
   obtain ⟨n,hn⟩:=(q2m k _).1 bc j;simp only [pSA,sEM] at hn;have hq:(1:ℝ)/4=(n:ℝ):=by rw [← hn];field_simp [bg]
   have bw:(4*n:ℤ)=1:=by exact_mod_cast (by linarith:4*(n:ℝ)=1)
   omega
 let az:=q4c (gm.g e) (gm.symm e) (gm.pos e);let b6:NACG (q4b k):=az.toNormedAddCommGroup
 let bl:@InnerProductSpace ℝ (q4b k) _ b6.toSeminormedAddCommGroup :=
   InnerProductSpace.ofCore az.toCore
 let _:NACG (q4b k):=b6;let _:InnerProductSpace ℝ (q4b k):=bl
 let a6:Euc k≃ₗ[ℝ]q4b k :=
   {
    toFun:=id,invFun:=id,left_inv:=fun _=>rfl,right_inv:=fun _=>rfl,
    map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl }
 have:FiniteDimensional ℝ (q4b k):=Module.Finite.equiv a6;have b7:Module.finrank ℝ (q4b k)=k+1:=by
   rw [← a6.finrank_eq,fEF]
 let a8:(Fin k→ℝ)→ₗ[ℝ]q4b k:=a6.toLinearMap.comp (q3n e).toLinearMap;let Eorb:Submodule ℝ (q4b k):=LinearMap.range a8
 have ay:Module.finrank ℝ Eorb+d=k:=by
   have br:=lRK a8;have bi:LinearMap.ker a8=l:=rfl;rwa [bi,Module.finrank_fin_fun] at br
 let V:Submodule ℝ (q4b k):=Eorbᗮ;have b4:Module.finrank ℝ V=d+1:=by
   have h1:Module.finrank ℝ Eorb+Module.finrank ℝ V=k+1:=by
    rw [← b7];exact Submodule.finrank_add_finrank_orthogonal Eorb
   have h2:Module.finrank ℝ Eorb+d=k:=ay;omega
 let LW:K→q4b k→ₗ[ℝ]q4b k :=
   fun h=>a6.toLinearMap.comp ((L h).toLinearMap.comp a6.symm.toLinearMap)
 have bv:∀ (h:K),∀ v∈V,LW h v∈V:=fun h v hv=>by
   rintro _ ⟨w,rfl⟩;have h1:=aj h (q3n e w) (a6.symm v);rw [a5 h w] at h1;exact h1.trans (hv (a8 w) ⟨w,rfl⟩)
 let LV:K→V→ₗ[ℝ]V:=fun h=>(LW h).restrict (bv h)
 let DW:(Fin k→ℝ)→q4b k→ₗ[ℝ]q4b k :=
   fun s=>a6.toLinearMap.comp ((DL0 s).toLinearMap.comp a6.symm.toLinearMap)
 have b8:∀ (v:l),∀ a∈V,DW v.1 a∈V:=fun v a ha=>by
   rintro _ ⟨w,rfl⟩;exact am v (a6.symm a) w (ha (a8 w) ⟨w,rfl⟩)
 let ξ : l→ₗ[ℝ]V→ₗ[ℝ]V :=
   {
    toFun:=fun v=>(DW v.1).restrict (b8 v)
    map_add':=fun a1 q=>LinearMap.ext fun a=>sEx (by
     change DL0 (a1.1+q.1) a.1=DL0 a1.1 a.1+DL0 q.1 a.1;rw [mAd];rfl)
    map_smul':=fun c v=>LinearMap.ext fun a=>sEx (by
     change DL0 (c•v.1) a.1=c•DL0 v.1 a.1;rw [mSm];rfl) }
 have as:Injective ξ:=by
   rw [injective_iff_map_eq_zero];intro v bs;refine a3 v (cEx fun x => ?_);have hx:a6 x∈Eorb ⊔ V:=by
    rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection];exact Submodule.mem_top
   obtain ⟨_,⟨w,rfl⟩,b,hb,bf⟩:=Submodule.mem_sup.1 hx;have bo:x=q3n e w+a6.symm b:=bf.symm
   have bq:DL0 v.1 (a6.symm b)=0:=cAg Subtype.val (lCF bs ⟨b,hb⟩);change DL0 v.1 x=0;rw [bo,mAd,af v w,bq,aZe]
 have be:d≤(d+1)/2:=by
   have bn:=aq (d+1) (V:=V) b4 (LinearMap.range ξ)
    (by rintro _ ⟨v,rfl⟩ a b;exact aa v a.1 b.1) (by
      rintro _ ⟨a1,rfl⟩ _ ⟨q,rfl⟩;refine LinearMap.ext fun a=>sEx ?_;exact dCF (al a1 q) a.1)
   rwa [LinearMap.finrank_range_of_inj as] at bn
 have bh:1≤d:=hd_pos;have bt:d=1:=by omega
 obtain ⟨z,a2,ag,ai,ar,aw⟩ :=
   q4m (V:=V) (by omega)
 refine ⟨z.1,a2.1,ag,ai,ar,fun w=>gm.symm e _ _▸z.2 (a8 w) ⟨w,rfl⟩,fun w=>gm.symm e _ _▸a2.2 (a8 w) ⟨w,rfl⟩,fun h=>⟨?_, ?_⟩,bt⟩
 · have bb:(LV h z).1=(@inner ℝ V _ z (LV h z))•z.1 +
     (@inner ℝ V _ a2 (LV h z))•a2.1:=cAg Subtype.val (aw (LV h z))
   change (LV h z).1∈_;rw [bb]
   exact @Submodule.add_mem ℝ (Euc k) _ _ _ _ _ _ (sSM _ _ (sSb (Set.mem_insert (z.1:Euc k) _))) (sSM _ _ (sSb (Set.mem_insert_of_mem _ rfl)))
 · have bb:(LV h a2).1=(@inner ℝ V _ z (LV h a2))•z.1 +
     (@inner ℝ V _ a2 (LV h a2))•a2.1:=cAg Subtype.val (aw (LV h a2))
   change (LV h a2).1∈_;rw [bb]
   exact @Submodule.add_mem ℝ (Euc k) _ _ _ _ _ _ (sSM _ _ (sSb (Set.mem_insert (z.1:Euc k) _))) (sSM _ _ (sSb (Set.mem_insert_of_mem _ rfl)))
lemma q4o {k:ℕ} {W:Type u} [TopS W] [ChS (Half k) W] [IsMf (mH k) ∞ W] [MulA (Trs k) W] (b5:∀ {k:ℕ} (hk:1≤k) (v:Fin k→ℤ),
    Finset.univ.gcd (fun i=>(v i).natAbs)=1 →
    ∃ A:Matrix (Fin k) (Fin k) ℤ,(∀ i:Fin k,A i ⟨0,hk⟩=v i)∧IsUnit A.det)
  (bu:∀ (ρ : ℝ→Matrix (Fin 2) (Fin 2) ℝ),Continuous ρ→ρ 0=1→(∀ s t, ρ (s+t)=ρ s*ρ t) →(∀ t,(ρ t)ᵀ * ρ t=1)→(∀ t,(ρ t).det=1)→(∃ t, ρ t≠1) →
    ∃ a8:ℝ,a8≠0∧∀ t, ρ t=(q00 2) (a8*t))
  (hk:1≤k) (bi:CMD ((tM k).prod (mH k)) (mH k) ∞ (fun p:Trs k×W=>p.1•p.2))
  (gm:q37 k W) (e:W) (K:Subgroup (Trs k))
  (a1:∀ v∈LinearMap.ker (q3n (k:=k) e).toLinearMap,q2i k v∈K) (hK_fix:∀ h:K,h.1•e=e)
  (hL_cont:@Continuous K (Euc k→L[ℝ]Euc k) _ _ (fun h:K=>q2x h.1 e)) (_hL_det:∀ h:K,0<LinearMap.det (q2x h.1 e:Euc k→L[ℝ]Euc k).toLinearMap)
  (hL_faithful:∀ h:K,(q2x h.1 e:Euc k→L[ℝ]Euc k) = .id ℝ (Euc k)→h=1) (hd1:Module.finrank ℝ (LinearMap.ker (q3n (k:=k) e).toLinearMap)=1)
  (u₁ u₂:Euc k) (hu₁_unit:gm.g e u₁ u₁=1) (hu₂_unit:gm.g e u₂ u₂=1) (hu₁₂_orth:gm.g e u₁ u₂=0)
  (hu₁_orb:∀ w:Fin k→ℝ,gm.g e u₁ (q3n e w)=0) (hu₂_orb:∀ w:Fin k→ℝ,gm.g e u₂ (q3n e w)=0)
  (hL_V_span:∀ h:K,q2x h.1 e u₁∈Submodule.span ℝ ({u₁,u₂} : Set (Euc k)) ∧q2x h.1 e u₂∈Submodule.span ℝ ({u₁,u₂} : Set (Euc k))) :
  let a2:Submodule ℝ (Fin k→ℝ):=LinearMap.ker (q3n (k:=k) e).toLinearMap;let L:K→Euc k→L[ℝ]Euc k:=fun h=>q2x h.1 e
  ∃ (A:Matrix (Fin k) (Fin k) ℤ) (m:Fin k→ℝ) (r:m∈a2),m≠0∧IsUnit A.det ∧(fun i:Fin k=>(A i ⟨0,hk⟩:ℝ))=m ∧
    (∀ θ : ℝ,L ⟨q2i k (θ•m),a1 _ (a2.smul_mem θ r)⟩ u₁ =Real.cos (2*rPi*θ)•u₁+Real.sin (2*rPi*θ)•u₂) ∧ (∀ θ : ℝ,L ⟨q2i k (θ•m),a1 _ (a2.smul_mem θ r)⟩ u₂ =(-Real.sin (2*rPi*θ))•u₁+Real.cos (2*rPi*θ)•u₂) ∧
    (∀ (θ : ℝ) (z:ℝ×ℝ),L ⟨q2i k (θ•m),a1 _ (a2.smul_mem θ r)⟩ (z.1•u₁+z.2•u₂) =(q49 θ z).1•u₁+(q49 θ z).2•u₂):=by
 intro a2 L;let d:ℕ:=Module.finrank ℝ a2;have bg:L 1=cLI ℝ (Euc k):=q2y e;have av:∀ a5 a3:K,L (a5*a3)=(L a5).comp (L a3):=fun a5 a3=>by
  have:=q2z bi a5.1 a3.1 e;rwa [hK_fix a3] at this
 have b1:∀ (h:K) (u v:Euc k),gm.g e (L h u) (L h v)=gm.g e u v:=fun h u v=>by
  have:=gm.inv h.1 e u v;rwa [hK_fix h] at this
 have ao:∀ (h:K) (w:Fin k→ℝ),L h (q3n e w)=q3n e w:=fun h w=>by
  have:=q3q bi h.1 e w;rwa [hK_fix h] at this
 have x:∀ (h:K) (u:Euc k),u∈Submodule.span ℝ ({u₁,u₂} : Set (Euc k)) →L h u=gm.g e u₁ (L h u)•u₁+gm.g e u₂ (L h u)•u₂:=by
  intro h u hu;have c6:L h u∈Submodule.span ℝ ({u₁,u₂} : Set (Euc k)):=by
    induction hu using Submodule.span_induction with
    | mem z hz =>
      rcases mem_insert_iff.1 hz with rfl | hz
      · exact (hL_V_span h).1
      · rw [mem_singleton_iff.1 hz];exact (hL_V_span h).2
    | zero=>simp
    | add _ _ _ _ h1 h2=>rw [mAd];exact Submodule.add_mem _ h1 h2
    | smul c _ _ h1=>rw [mSm];exact sSM _ c h1
  rcases Submodule.mem_span_pair.1 c6 with ⟨b8,b4,hc⟩
  have c9:gm.g e u₁ (L h u)=b8:=by
    rw [← hc,mAd,mSm,mSm,hu₁_unit,hu₁₂_orth];simp
  have cc:gm.g e u₂ (L h u)=b4:=by
    rw [← hc,mAd,mSm,mSm,gm.symm e u₂ u₁,hu₁₂_orth,hu₂_unit];simp
  rw [c9,cc,hc]
 let a0:K→Matrix (Fin 2) (Fin 2) ℝ:=fun h =>
  let b:Fin 2→Euc k := ![u₁,u₂]
  fun i j=>gm.g e (b i) (L h (b j))
 have ac:a0 1=1:=by
  ext i j;fin_cases i <;> fin_cases j <;> simp [a0,bg,hu₁_unit,hu₂_unit,hu₁₂_orth,gm.symm e u₂ u₁]
 have as:∀ a5 a3:K,a0 (a5*a3)=a0 a5*a0 a3:=by
  intro a5 a3;have ag:u₁∈Submodule.span ℝ ({u₁,u₂} : Set (Euc k)):=sSb (by simp)
  have af:u₂∈Submodule.span ℝ ({u₁,u₂} : Set (Euc k)):=sSb (by simp)
  ext i j;rw [mMA,Fin.sum_univ_two]
  fin_cases j
  · change gm.g e (![u₁,u₂] i) ((L (a5*a3)) u₁) =
      gm.g e (![u₁,u₂] i) (L a5 u₁)*gm.g e u₁ (L a3 u₁) +gm.g e (![u₁,u₂] i) (L a5 u₂)*gm.g e u₂ (L a3 u₁)
    conv_lhs=>rw [av,cCA,x a3 u₁ ag,mAd,mSm,mSm,mAd,mSm,mSm]
    simp only [sEM];ring
  · change gm.g e (![u₁,u₂] i) ((L (a5*a3)) u₂) =
      gm.g e (![u₁,u₂] i) (L a5 u₁)*gm.g e u₁ (L a3 u₂) +gm.g e (![u₁,u₂] i) (L a5 u₂)*gm.g e u₂ (L a3 u₂)
    conv_lhs=>rw [av,cCA,x a3 u₂ af,mAd,mSm,mSm,mAd,mSm,mSm]
    simp only [sEM];ring
 have am:∀ h:K,(a0 h)ᵀ * a0 h=1:=fun h=>by
  have ag:u₁∈Submodule.span ℝ ({u₁,u₂} : Set (Euc k)):=sSb (by simp)
  have af:u₂∈Submodule.span ℝ ({u₁,u₂} : Set (Euc k)):=sSb (by simp)
  have bf:∀ a b:Euc k,a∈Submodule.span ℝ ({u₁,u₂} : Set (Euc k)) →b∈Submodule.span ℝ ({u₁,u₂} : Set (Euc k)) →
      gm.g e u₁ (L h a)*gm.g e u₁ (L h b)+gm.g e u₂ (L h a)*gm.g e u₂ (L h b) =
      gm.g e a b:=fun a b ha hb=>by
    have:=b1 h a b;rw [← this]
    conv_rhs=>rw [x h a ha,x h b hb]
    simp only [mAd,mSm,_root_.add_apply,rSA,sEM,hu₁_unit,hu₂_unit,hu₁₂_orth,gm.symm e u₂ u₁];ring
  ext i j;rw [mMA,Fin.sum_univ_two,Matrix.one_apply]
  fin_cases i <;> fin_cases j
  · exact (bf u₁ u₁ ag ag).trans hu₁_unit
  · exact (bf u₁ u₂ ag af).trans hu₁₂_orth
  · exact (bf u₂ u₁ af ag).trans ((gm.symm e u₂ u₁).trans hu₁₂_orth)
  · exact (bf u₂ u₂ af af).trans hu₂_unit
 have ap:Continuous a0 :=cPi fun i=>cPi fun j =>(gm.g e (![u₁,u₂] i)).continuous.comp (hL_cont.clm_apply cCt)
 have:Nontrivial a2:=Module.nontrivial_of_finrank_pos (by rw [hd1];exact zero_lt_one)
 obtain ⟨a9,bs⟩:=exists_ne (0:a2);have ad:a9.1≠0:=fun h=>bs (sEx h)
 let y:ℝ→Matrix (Fin 2) (Fin 2) ℝ :=
  fun t=>a0 ⟨q2i k (t•a9.1),a1 _ (a2.smul_mem t a9.2)⟩
 have ah:Continuous y :=ap.comp (Continuous.subtype_mk ((q2t k).comp (continuous_id.smul cCt)) _);have ay:y 0=1:=by
  dsimp only [y];rw [← ac];congr 1;apply sEx;simp [q2j]
 have b7:∀ s t:ℝ,y (s+t)=y s*y t:=fun s t=>by
  dsimp only [y];rw [← as];congr 1;apply sEx;simp [add_smul,q2k]
 have a7:∀ t:ℝ,(y t)ᵀ * y t=1:=fun t=>am _;have b3:∀ t:ℝ,(y t).det=1:=fun t=>by
  have c1:(y t).det^2=1:=by
    have:=cAg Matrix.det (a7 t);rw [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at this;nlinarith
  have cl:0<(y t).det:=by
    by_contra c2;have h1:(y t).det = -1:=(sq_eq_one_iff.1 c1).resolve_left fun h1=>c2 (by linarith)
    have ch:(y 0).det=1:=by rw [ay,Matrix.det_one]
    have ba:Continuous (fun s:ℝ=>(y s).det) :=continuous_id.matrix_det.comp ah
    obtain ⟨s,_,cd⟩:∃ s∈uIcc (0:ℝ) t,(y s).det=0 :=
      intermediate_value_uIcc ba.continuousOn (by
        rw [ch,h1];exact ⟨by norm_num,by norm_num⟩)
    have:=cAg Matrix.det (a7 s);rw [Matrix.det_mul,Matrix.det_transpose,cd,mZe,Matrix.det_one] at this;norm_num at this
  exact (sq_eq_one_iff.1 c1).resolve_right (by linarith)
 have a4:∀ h:K,a0 h=1→h=1:=fun h hm=>by
  refine hL_faithful h ?_;have cf:L h u₁=u₁:=by
    rw [x h u₁ (sSb (by simp))]
    have br:a0 h 0 0=1:=by rw [hm];rfl
    have bm:a0 h 1 0=0:=by rw [hm];rfl
    change (a0 h 0 0)•u₁+(a0 h 1 0)•u₂=u₁;rw [br,bm,oSm,zSm,aZe]
  have c5:L h u₂=u₂:=by
    rw [x h u₂ (sSb (by simp))]
    have bn:a0 h 0 1=0:=by rw [hm];rfl
    have bq:a0 h 1 1=1:=by rw [hm];rfl
    change (a0 h 0 1)•u₁+(a0 h 1 1)•u₂=u₂;rw [bn,bq,zSm,oSm,zAd]
  let Sfix:Submodule ℝ (Euc k) :=
    LinearMap.ker ((L h).toLinearMap - LinearMap.id)
  have aw:LinearMap.range (q3n e).toLinearMap≤Sfix:=by
    rintro _ ⟨w,rfl⟩;exact LinearMap.mem_ker.2 (sub_eq_zero.2 (ao h w))
  have az:u₁∈Sfix:=LinearMap.mem_ker.2 (sub_eq_zero.2 cf);have b6:u₂∈Sfix:=LinearMap.mem_ker.2 (sub_eq_zero.2 c5);have bx:Sfix = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq;apply le_antisymm (Submodule.finrank_le Sfix);rw [fEF];let aa:=LinearMap.range (q3n (k:=k) e).toLinearMap
    have ar:Module.finrank ℝ aa=k - 1:=by
      have bz:=lRK (q3n (k:=k) e).toLinearMap;rw [hd1,Module.finrank_fin_fun] at bz;change Module.finrank ℝ aa+1=k at bz;omega
    let P:=Submodule.span ℝ ({u₁,u₂} : Set (Euc k));have bb:Module.finrank ℝ P=2:=by
      have ci:LinearIndependent ℝ ![u₁,u₂]:=by
        rw [fLI];intro c hc;have h0:c 0=0:=by
          have:=cAg (fun z=>gm.g e u₁ z) hc;simp [Fin.sum_univ_two,hu₁_unit,hu₁₂_orth] at this;exact this
        have h1:c 1=0:=by
          have:=cAg (fun z=>gm.g e u₂ z) hc;simp [Fin.sum_univ_two,h0,hu₂_unit] at this;exact this
        intro i;fin_cases i <;> assumption
      have c7:range ![u₁,u₂]=({u₁,u₂} : Set (Euc k)):=by
        simp [Matrix.range_cons,Matrix.range_empty,pair_comm]
      change Module.finrank ℝ (Submodule.span ℝ {u₁,u₂})=2;rw [← c7,finrank_span_eq_card ci,Fintype.card_fin]
    have bl:aa ⊓ P = ⊥ := by
      rw [Submodule.eq_bot_iff];intro z ⟨⟨w,hw⟩,hzP⟩;rcases Submodule.mem_span_pair.1 hzP with ⟨b8,b4,c4⟩
      have cg:q3n e w=z:=hw
      have cb:gm.g e z z=0 :=
        calc gm.g e z z=gm.g e (b8•u₁+b4•u₂) (q3n e w) :=
              congr_arg₂ (fun a b=>gm.g e a b) c4.symm cg.symm
          _=0:=by
              simp [map_add,map_smul,_root_.add_apply,_root_.smul_apply,hu₁_orb w,hu₂_orb w]
      by_contra bv;exact (gm.pos e z bv).ne' cb
    have bt:Module.finrank ℝ ↥(aa ⊔ P)=k+1:=by
      have ca:=Submodule.finrank_sup_add_finrank_inf_eq aa P;rw [bl,finrank_bot,aZe,ar,bb] at ca;omega
    have bo:aa ⊔ P≤Sfix:=sup_le aw (by
      rw [Submodule.span_le];rintro z (rfl | rfl)
      · exact az
      · exact b6)
    have cm:Module.finrank ℝ ↥(aa ⊔ P)≤Module.finrank ℝ Sfix:=Submodule.finrank_mono bo;omega
  exact cEx fun (z:Euc k) =>sub_eq_zero.1 (LinearMap.mem_ker.1 (show z∈Sfix from bx.symm▸Submodule.mem_top))
 have bc:∃ t:ℝ,y t≠1:=by
  obtain ⟨j,hj⟩:∃ j:Fin k,a9.1 j≠0:=Function.ne_iff.1 ad;refine ⟨1/(4*a9.1 j),fun h1 => ?_⟩;have c0:=cAg Subtype.val (a4 _ h1)
  obtain ⟨n,hn⟩:=(q2m k _).1 c0 j;simp only [pSA,sEM] at hn;have hq:(1:ℝ)/4=(n:ℝ):=by rw [← hn];field_simp
  have cn:(4*n:ℤ)=1:=by exact_mod_cast (by linarith:4*(n:ℝ)=1)
  omega
 obtain ⟨a8,ce,bh⟩:=bu y ah ay b7 a7 b3 bc;let m:Fin k→ℝ:=(2*rPi/a8)•a9.1;have r:m∈a2:=a2.smul_mem _ a9.2
 have ae:m≠0 :=smul_ne_zero (div_ne_zero (mul_ne_zero two_ne_zero Real.pi_pos.ne') ce) ad
 have a6:∀ θ : ℝ,a0 ⟨q2i k (θ•m),a1 _ (a2.smul_mem θ r)⟩ =
      (q00 2) (2*rPi*θ):=fun θ=>by
  have : θ•m=(θ*(2*rPi/a8))•a9.1:=by dsimp [m];rw [smul_smul]
  simp_rw [this]
  change y (θ*(2*rPi/a8))=(q00 2) (2*rPi*θ);rw [bh];congr 1;field_simp
 have aq:q2i k m=1:=by
  have hm:=a6 1;have c3:(q00 2) (2*rPi*1)=1:=by
    ext i j;fin_cases i <;> fin_cases j <;> simp [q00]
  rw [c3] at hm;simpa using cAg Subtype.val (a4 _ hm)
 choose ab au using (q2m k m).1 aq
 have al:(Finset.univ:Finset (Fin k)).gcd (fun i=>(ab i).natAbs)=1:=by
  set gd:=(Finset.univ:Finset (Fin k)).gcd (fun i=>(ab i).natAbs);have b0:gd≠0:=fun h0=>ae <| funext fun i=>by
    have b2:(0:ℕ) ∣ (ab i).natAbs :=h0▸Finset.gcd_dvd (f:=fun l:Fin k=>(ab l).natAbs) (fMu i)
    change m i=0;rw [au i,Int.natAbs_eq_zero.1 (zero_dvd_iff.1 b2),Int.cast_zero]
  have ax:q2i k ((1/(gd:ℝ))•m)=1:=by
    rw [q2m];intro i;have b2:(gd:ℤ) ∣ ab i:=Int.ofNat_dvd_left.2 (Finset.gcd_dvd (f:=fun l:Fin k=>(ab l).natAbs) (fMu i));obtain ⟨q,hq⟩:=b2
    refine ⟨q, ?_⟩;simp only [pSA,sEM,au i,hq,Int.cast_mul,Int.cast_natCast];have:(gd:ℝ)≠0:=Nat.cast_ne_zero.2 b0;field_simp
  have an:(q00 2) (2*rPi*(1/(gd:ℝ)))=1:=by
    rw [← a6 (1/(gd:ℝ))];rw [← ac];congr 1;exact sEx ax
  have bj:Real.cos (2*rPi/(gd:ℝ))=1:=by
    rw [div_eq_mul_inv];simpa [q00] using cFn (cFn an 0) 0
  have bw:Real.sin (2*rPi/(gd:ℝ))=0:=by
    rw [div_eq_mul_inv];simpa [q00] using cFn (cFn an 1) 0
  by_contra cj;by_cases h2:gd=2
  · rw [h2,Nat.cast_ofNat,show 2*rPi/2=rPi by ring,Real.cos_pi] at bj
    norm_num at bj
  · have ck:(3:ℝ)≤(gd:ℝ):=by exact_mod_cast (show 3≤gd by omega)
    have bd:0<2*rPi/(gd:ℝ):=dPs (by positivity) (by linarith)
    have be:2*rPi/(gd:ℝ)<rPi:=by
      rw [div_lt_iff₀ (by linarith)];nlinarith [rPP]
    exact (Real.sin_pos_of_pos_of_lt_pi bd be).ne' bw
 obtain ⟨A,c8,bp⟩:=b5 hk ab al;let bk:Fin k→Fin k→ℝ:=fun j i=>(A i j:ℝ);have b9:bk ⟨0,hk⟩=m:=by ext i;dsimp [bk];rw [c8 i,au i]
 have aj:∀ θ : ℝ,L ⟨q2i k (θ•m),a1 _ (a2.smul_mem θ r)⟩ u₁ =
      Real.cos (2*rPi*θ)•u₁+Real.sin (2*rPi*θ)•u₂:=fun θ=>by
  rw [x _ u₁ (sSb (by simp))]
  have hm:=a6 θ
  have br:a0 ⟨q2i k (θ•m),a1 _ (a2.smul_mem θ r)⟩ 0 0 =
      Real.cos (2*rPi*θ):=by rw [hm];simp [q00]
  have bm:a0 ⟨q2i k (θ•m),a1 _ (a2.smul_mem θ r)⟩ 1 0 =
      Real.sin (2*rPi*θ):=by rw [hm];simp [q00]
  exact congr_arg₂ (· + ·) (cAg (· • u₁) br) (cAg (· • u₂) bm)
 have ai:∀ θ : ℝ,L ⟨q2i k (θ•m),a1 _ (a2.smul_mem θ r)⟩ u₂ =
      (-Real.sin (2*rPi*θ))•u₁+Real.cos (2*rPi*θ)•u₂:=fun θ=>by
  rw [x _ u₂ (sSb (by simp))]
  have hm:=a6 θ
  have bn:a0 ⟨q2i k (θ•m),a1 _ (a2.smul_mem θ r)⟩ 0 1 =
      -Real.sin (2*rPi*θ):=by rw [hm];simp [q00]
  have bq:a0 ⟨q2i k (θ•m),a1 _ (a2.smul_mem θ r)⟩ 1 1 =
      Real.cos (2*rPi*θ):=by rw [hm];simp [q00]
  exact congr_arg₂ (· + ·) (cAg (· • u₁) bn) (cAg (· • u₂) bq)
 have ak:∀ (θ : ℝ) (z:ℝ×ℝ),L ⟨q2i k (θ•m),a1 _ (a2.smul_mem θ r)⟩ (z.1•u₁+z.2•u₂) =
      (q49 θ z).1•u₁+(q49 θ z).2•u₂:=fun θ z=>by
  simp only [mAd,mSm,aj,ai,q49,smul_add,smul_smul];ext l;simp;ring
 exact ⟨A,m,r,ae,bp,b9,aj,ai,ak⟩
lemma q4p {z:ℝ×ℝ} (k:z≠(0,0)) :
  let a:=Real.sqrt (z.1^2+z.2^2)
  0<a∧∃ θ : ℝ,q49 θ (a,0)=z:=by
 intro a;have d:0<a:=Real.sqrt_pos.2 (by
  by_contra h
  exact k (Prod.ext (by nlinarith [sNN z.1,sNN z.2])
   (by nlinarith [sNN z.1,sNN z.2])))
 let c:ℂ:=⟨z.1,z.2⟩;have b:(2*rPi:ℝ)≠0:=mul_ne_zero two_ne_zero Real.pi_pos.ne';refine ⟨d,Complex.arg c/(2*rPi), ?_⟩
 have e:=Complex.norm_mul_exp_arg_mul_I c;have j : ‖c‖ = a:=by
  rw [Complex.norm_def];dsimp only [Complex.normSq_apply,c,a];ring_nf
 rw [j,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin] at e;have g:=cAg Complex.re e;have f:=cAg Complex.im e
 simp only [c,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im] at g f
 dsimp only [q49];rw [mul_div_cancel₀ _ b];exact Prod.ext (by linarith) (by linarith)
lemma q4q {k:ℕ} {f:Fin (k+1)→Euc k} (T:Euc k→L[ℝ]Euc k) (d:(Matrix.of fun l i:Fin (k+1)=>(T (f i)).ofLp l).det≠0) : LinearIndependent ℝ f:=by
 have b:=Matrix.linearIndependent_rows_of_det_ne_zero
  (A:=(Matrix.of fun l i:Fin (k+1)=>(T (f i)).ofLp l)ᵀ) (by rwa [Matrix.det_transpose])
 rw [fLI];intro c e;have a : ∑ i:Fin (k+1),c i•T (f i)=0:=by
  simpa only [map_sum,mSm,mZr] using cAg T e
 refine Fintype.linearIndependent_iff.1 b c (funext fun l => ?_);have g:=cAg (fun v:Euc k=>v.ofLp l) a
 simp only [fSA,pSA,Pi.zero_apply,Matrix.transpose_apply,Matrix.of_apply,sEM]
 simpa only [WithLp.ofLp_sum,WithLp.ofLp_smul,WithLp.ofLp_zero,fSA,pSA,Pi.zero_apply,sEM] using g
lemma q4r {k:ℕ} {W:Type u} [TopS W] [ChS (Half k) W] [IsMf (mH k) ∞ W] [MulA (Trs k) W] (j:CMD ((tM k).prod (mH k)) (mH k) ∞ (fun p:Trs k×W=>p.1•p.2))
  (c:W) {a:(Fin (k - 1)→ℝ)→Trs k} (l:CMD 𝓘(ℝ,Fin (k - 1)→ℝ) (tM k) ∞ a)
  {d:ℝ×ℝ→Euc k} {b:Set (ℝ×ℝ)} (t:ContDiffOn ℝ 1 d b) (f:∀ z∈b,d z∈(ecH k c).target) :
  let e:=ecH k c
  ContDiffOn ℝ 1 (fun q:(Fin (k - 1)→ℝ)×(ℝ×ℝ)=>e (a q.1•e.symm (d q.2)))
   {q | q.2∈b∧a q.1•e.symm (d q.2)∈e.source}:=by
 intro e q y;let S:Set ((Fin (k - 1)→ℝ)×Euc k):={r | r.2∈e.target∧a r.1•e.symm r.2∈e.source};let p:(Fin (k - 1)→ℝ)×Euc k:=(q.1,d q.2)
 have m:CMDW 𝓘(ℝ,(Fin (k - 1)→ℝ)×Euc k) ((tM k).prod (mH k)) ∞ (fun r=>(a r.1,e.symm r.2)) S p :=(ContMDiffAt.comp_contMDiffWithinAt p (l q.1)
   (contDiffWithinAt_fst (s:=S)).contMDiffWithinAt).prodMk
  ((dES (n:=∞) (I:=mH k) (x:=c) p.2 (f q.2 y.1)).comp p (contDiffWithinAt_snd (s:=S)).contMDiffWithinAt fun (r:(Fin (k - 1)→ℝ)×Euc k) (h:r∈S)=>h.1)
 have a0:CMDW 𝓘(ℝ,(Fin (k - 1)→ℝ)×Euc k) (mH k) ∞ (fun r=>a r.1•e.symm r.2) S p :=ContMDiffAt.comp_contMDiffWithinAt p (j (a q.1,e.symm (d q.2))) m
 have a3:CMDA (mH k) 𝓘(ℝ,Euc k) ∞ e (a q.1•e.symm (d q.2)) :=
  contMDiffAt_extChartAt' (by simpa [e,extChartAt_source] using y.2)
 have a1:CDfW ℝ 1 (fun r:(Fin (k - 1)→ℝ)×Euc k=>e (a r.1•e.symm r.2)) S p:=(contMDiffWithinAt_iff_contDiffWithinAt.1
  (ContMDiffAt.comp_contMDiffWithinAt p a3 a0)).of_le (by norm_cast:(1:ℕ∞ω)≤∞)
 have a2:CDfW ℝ 1 (fun r:(Fin (k - 1)→ℝ)×(ℝ×ℝ)=>(r.1,d r.2))
   {r | r.2∈b∧a r.1•e.symm (d r.2)∈e.source} q :=
  contDiff_fst.contDiffWithinAt.prodMk ((t q.2 y.1).comp q contDiff_snd.contDiffWithinAt fun _ h=>h.1)
 exact a1.comp (g:=fun r:(Fin (k - 1)→ℝ)×Euc k=>e (a r.1•e.symm r.2)) q a2 fun r h=>show (r.1,d r.2)∈S from ⟨f r.2 h.1,h.2⟩
lemma q4s {k:ℕ} (hk:1≤k) (g m:Euc k) (v:Fin (k - 1)→Euc k) (a8:LinearIndependent ℝ (fun i:Fin (k+1) =>
      if a:i.1=0 then g else if c:i.1=1 then m else v ⟨i.1 - 2,by omega⟩)) :
   ∃ eqv:((Fin (k - 1)→ℝ)×(ℝ×ℝ))≃L[ℝ]Euc k,(eqv:((Fin (k - 1)→ℝ)×(ℝ×ℝ))→L[ℝ]Euc k) =(∑ l:Fin (k - 1),
          ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin (k - 1)=>ℝ) l).comp (ContinuousLinearMap.fst ℝ (Fin (k - 1)→ℝ) (ℝ×ℝ))).smulRight (v l)) +
        (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (Fin (k - 1)→ℝ) (ℝ×ℝ))).smulRight g +((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
           (ContinuousLinearMap.snd ℝ (Fin (k - 1)→ℝ) (ℝ×ℝ))).smulRight m):=by
 let y:Fin (k+1)→Euc k:=fun i =>
   if a:i.1=0 then g else if c:i.1=1 then m else v ⟨i.1 - 2,by omega⟩
 let D:((Fin (k - 1)→ℝ)×(ℝ×ℝ))→L[ℝ]Euc k :=
   (∑ l:Fin (k - 1),((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin (k - 1)=>ℝ) l).comp
        (ContinuousLinearMap.fst ℝ (Fin (k - 1)→ℝ) (ℝ×ℝ))).smulRight (v l)) +
   (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (Fin (k - 1)→ℝ) (ℝ×ℝ))).smulRight g +((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ (Fin (k - 1)→ℝ) (ℝ×ℝ))).smulRight m)
 let b:Module.Basis (Fin (k+1)) ℝ (Euc k) :=
   basisOfLinearIndependentOfCardEqFinrank a8
      (by rw [fEF,Fintype.card_fin])
 have hb:∀ i,b i=y i:=fun i=>by
   rw [coe_basisOfLinearIndependentOfCardEqFinrank]
 have f:∀ q:(Fin (k - 1)→ℝ)×(ℝ×ℝ),(∑ i:Fin (k+1),
        (if a:i.1=0 then q.2.1 else if c:i.1=1 then q.2.2
         else q.1 ⟨i.1 - 2,by omega⟩)•b i)=D q:=fun ⟨w,p,r⟩=>by
   have a2:(0:Fin (k+1))≠⟨1,by omega⟩ :=
      fun h=>absurd (cAg Fin.val h) (by norm_num)
   rw [← fAE _ _ (fMu (0:Fin (k+1)))];have a3:(⟨1,by omega⟩:Fin (k+1))∈Finset.univ.erase (0:Fin (k+1)):=by
      simp [a2.symm]
   rw [← fAE _ _ a3]
   have x : ∑ i∈(Finset.univ.erase (0:Fin (k+1))).erase ⟨1,by omega⟩,
        (if a:i.1=0 then p else if c:i.1=1 then r
         else w ⟨i.1 - 2,by omega⟩)•b i =
        ∑ l:Fin (k - 1),w l•v l :=
      (Finset.sum_bij (fun l _=>(⟨l.1+2,by omega⟩:Fin (k+1)))
        (fun l _=>by
          simp only [Finset.mem_erase,fMu,and_true,ne_eq,Fin.ext_iff];exact ⟨show l.1+2≠1 by omega,show l.1+2≠0 by omega⟩)
        (fun ac _ aa _ h=>fEx (by have:=cAg Fin.val h;dsimp at this;omega)) (fun i t=>by
          simp only [Finset.mem_erase,fMu,and_true,ne_eq] at t;have ab:i.1≠1:=fun e=>t.1 (fEx e);have a9:i.1≠0:=fun e=>t.2 (fEx e)
          have ad:2 ≤ i.1:=by omega
          have a1:i.1 - 2<k - 1:=by have:=i.2;omega
          exact ⟨⟨i.1 - 2,a1⟩,fMu _,fEx (by dsimp;omega)⟩)
        (fun l _=>by
          have s:l.1+2≠0:=by omega
          have n:l.1+2≠1:=by omega
          rw [hb];dsimp only [y];rw [dNg s,dNg s,dNg n,dNg n];rfl)).symm
   rw [x,hb 0,hb ⟨1,by omega⟩]
   have a5:(if a:(0:Fin (k+1)).1=0 then p else if c:(0:Fin (k+1)).1=1
        then r else w ⟨(0:Fin (k+1)).1 - 2,by omega⟩)•y 0=p•g:=by simp [y]
   have a6:(if a:(⟨1,by omega⟩:Fin (k+1)).1=0 then p
        else if c:(⟨1,by omega⟩:Fin (k+1)).1=1 then r
        else w ⟨(⟨1,by omega⟩:Fin (k+1)).1 - 2,by omega⟩)•y ⟨1,by omega⟩=r•m:=by
      simp [y]
   rw [a5,a6];simp only [D,_root_.add_apply,rSu,cSR,cCA,ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',ContinuousLinearMap.proj_apply]
   abel
 let Dinv:Euc k→L[ℝ]((Fin (k - 1)→ℝ)×(ℝ×ℝ)) :=
   (ContinuousLinearMap.pi fun l:Fin (k - 1) =>
      LinearMap.toContinuousLinearMap (b.coord ⟨l.1+2,by omega⟩)).prod ((LinearMap.toContinuousLinearMap (b.coord 0)).prod
        (LinearMap.toContinuousLinearMap (b.coord ⟨1,by omega⟩)))
 refine ⟨ContinuousLinearEquiv.equivOfInverse D Dinv (fun ⟨w,p,r⟩ => ?_) (fun z => ?_),cEx fun _=>rfl⟩
 · have a7:=(f (w,(p,r))).symm
   have d:∀ i:Fin (k+1),b.coord i (D (w,(p,r))) =
        (if a:i.1=0 then p else if c:i.1=1 then r else w ⟨i.1 - 2,by omega⟩) :=
      fun i=>by
        rw [a7,map_sum,fSs i
          (fun j _ a4=>by
           rw [mSm,b.coord_apply,b.repr_self,
           Finsupp.single_eq_of_ne a4.symm,sEM,mZe])
          (fun hn=>(hn (fMu i)).elim),
          mSm,b.coord_apply,b.repr_self,Finsupp.single_eq_same,sEM,mOn]
   refine Prod.ext (funext fun l => ?_) (Prod.ext ?_ ?_)
   ·
      change b.coord ⟨l.1+2,by omega⟩ (D (w,(p,r)))=w l
      rw [d];have s:(⟨l.1+2,by omega⟩:Fin (k+1)).1≠0:=by dsimp;omega
      have n:(⟨l.1+2,by omega⟩:Fin (k+1)).1≠1:=by dsimp;omega
      rw [dNg s,dNg n];rfl
   · change b.coord 0 (D (w,(p,r)))=p;rw [d];simp
   · change b.coord ⟨1,by omega⟩ (D (w,(p,r)))=r;rw [d];simp
 · rw [← f (Dinv z)];refine (fSc rfl fun i _ => ?_).trans (b.sum_repr z);by_cases a:i.1=0
   ·
      have t:i=0:=fEx a;rw [dPo a,t];rfl
   ·
      by_cases c:i.1=1
      · have t:i=⟨1,by omega⟩:=fEx c
        rw [dNg a,dPo c,t];rfl
      · rw [dNg a,dNg c]
        have a0:(⟨(⟨i.1 - 2,by omega⟩:Fin (k - 1)).1+2,by omega⟩:Fin (k+1))=i :=
          fEx (by dsimp;omega)
        change b.coord ⟨(⟨i.1 - 2,by omega⟩:Fin (k - 1)).1+2,by omega⟩ z•b i=_
        rw [a0,b.coord_apply]
lemma q4t {k:ℕ} {W:Type u} [TopS W] [ChS (Half k) W] [IsMf (mH k) ∞ W] [MulA (Trs k) W] (hk:1≤k) (gm:q37 k W) (a:W)
   (A:Matrix (Fin k) (Fin k) ℤ) (a2:IsUnit A.det) (b:Fin k→ℝ) (s:b∈LinearMap.ker (q3n (k:=k) a).toLinearMap)
   (ha₁_ne:b≠0) (haCol0:(fun i=>(A i ⟨0,hk⟩:ℝ))=b) (hd1:Module.finrank ℝ (LinearMap.ker (q3n (k:=k) a).toLinearMap)=1)
   (u₁ u₂:Euc k) (hu₁_unit:gm.g a u₁ u₁=1) (hu₂_unit:gm.g a u₂ u₂=1) (hu₁₂_orth:gm.g a u₁ u₂=0)
   (hu₁_orb:∀ w,gm.g a u₁ (q3n a w)=0) (hu₂_orb:∀ w,gm.g a u₂ (q3n a w)=0) :
   LinearIndependent ℝ (fun i:Fin (k+1) =>
     if p:i.1=0 then u₁
     else if q:i.1=1 then u₂
     else q3n a (fun m=>(A m ⟨i.1 - 1,by omega⟩:ℝ))):=by
 let a1:=LinearMap.ker (q3n (k:=k) a).toLinearMap;let f:Fin k→(Fin k→ℝ):=fun j i=>(A i j:ℝ)
 let d:Fin (k+1)→Euc k:=fun i =>
   if p:i.1=0 then u₁
   else if q:i.1=1 then u₂
   else q3n a (f ⟨i.1 - 1,by omega⟩)
 have a6:((A.map (Int.cast:ℤ→ℝ))).det≠0:=by
   have hd:(A.map (Int.cast:ℤ→ℝ)).det=(A.det:ℝ):=by
     simpa using ((Int.castRingHom ℝ).map_det A).symm
   rw [hd];exact Int.cast_ne_zero.2 a2.ne_zero
 have y:LinearIndependent ℝ f :=Matrix.linearIndependent_rows_of_det_ne_zero
     (A:=(A.map (Int.cast:ℤ→ℝ))ᵀ) (by rwa [Matrix.det_transpose])
 rw [fLI];intro c hc;have h0:c 0=0:=by
   have h:=cAg (fun z=>gm.g a u₁ z) hc;simp only [map_sum,mSm,mZr] at h;rw [fSs (0:Fin (k+1))] at h
   · simpa [d,hu₁_unit] using h
   · intro i _ p;have a5:i.1≠0:=fun e=>p (fEx e);rw [dNg a5];by_cases q:i.1=1
     · rw [dPo q,hu₁₂_orth,smul_zero]
     · rw [dNg q,hu₁_orb,smul_zero]
   · intro hn;exact (hn (fMu _)).elim
 have h1:c ⟨1,by omega⟩=0:=by
   have h:=cAg (fun z=>gm.g a u₂ z) hc;simp only [map_sum,mSm,mZr] at h;rw [fSs (⟨1,by omega⟩:Fin (k+1))] at h
   · simpa [d,hu₂_unit] using h
   · intro i _ q;by_cases p:i.1=0
     · rw [dPo p,gm.symm a u₂ u₁,hu₁₂_orth,smul_zero]
     · have a4:i.1≠1:=fun e=>q (fEx e);rw [dNg p,dNg a4,hu₂_orb,smul_zero]
   · intro hn;exact (hn (fMu _)).elim
 let n:Fin k→ℝ := ∑ j:Fin k,
   (if hj:j.1=0 then (0:ℝ) else c ⟨j.1+1,by omega⟩)•f j
 have r:n∈a1:=by
   change q3n a n=0;dsimp only [n];rw [map_sum]
   have a8 : ∑ i:Fin (k+1),c i•d i =
       ∑ j:Fin k,(if hj:j.1=0 then (0:ℝ) else c ⟨j.1+1,by omega⟩) •
        q3n a (f j):=by
     rw [Fin.sum_univ_succ,h0,zSm,zAd];refine fSc rfl fun j _ => ?_;by_cases x:j.1=0
     · have aa:j.succ=⟨1,by omega⟩:=fEx (by simp [x])
       rw [dPo x,zSm,aa,h1,zSm]
     · have ac:(j.succ).1≠0:=by simp
       have ab:(j.succ).1≠1:=by simp [x]
       dsimp only [d];rw [dNg ac,dNg ab,dNg x];rfl
   simp_rw [mSm];rw [← a8,hc]
 have l:a1=Submodule.span ℝ {b} :=(Submodule.eq_of_le_of_finrank_eq
     (by rw [Submodule.span_le,Set.singleton_subset_iff];exact s) (by rw [finrank_span_singleton ha₁_ne];exact hd1.symm)).symm
 obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.1 (l▸r)
 have a3 : ∑ j:Fin k,
     (if j.1=0 then -t else c ⟨j.1+1,by omega⟩)•f j=0:=by
   have a0 : ∑ j:Fin k,
       (if j.1=0 then -t else c ⟨j.1+1,by omega⟩)•f j = (-t)•f ⟨0,hk⟩+n:=by
     dsimp only [n];let i0:Fin k:=⟨0,hk⟩;rw [← fAE _ _ (fMu i0)]
     have ad : ∑ j:Fin k,(if hj:j.1=0 then (0:ℝ) else c ⟨j.1+1,by omega⟩)•f j =
        ∑ j∈Finset.univ.erase i0,
         (if hj:j.1=0 then (0:ℝ) else c ⟨j.1+1,by omega⟩)•f j:=by
       rw [← fAE _ _ (fMu i0),dPo rfl,zSm,zAd]
     rw [ad];congr 1;refine fSc rfl fun j hj => ?_;have x:j.1≠0:=fun e=>(Finset.mem_erase.1 hj).1 (fEx e);rw [if_neg x,dNg x]
   have ae:f ⟨0,hk⟩=b:=haCol0;rw [a0,ae,← ht,neg_smul,neg_add_cancel]
 have a7:=Fintype.linearIndependent_iff.1 y _ a3;intro i;by_cases p:i.1=0
 · rw [show i=0 from fEx p];exact h0
 · by_cases q:i.1=1
   · rw [show i=⟨1,by omega⟩ from fEx q];exact h1
   · have hj:=a7 ⟨i.1 - 1,by omega⟩
     have a9:i.1 - 1≠0:=by omega
     simp only [a9, ↓reduceIte] at hj;convert hj;omega
lemma q4u {k:ℕ} {W:Type u} [TopS W] [ChS (Half k) W] [IsMf (mH k) ∞ W] [MulA (Trs k) W] (hk:1≤k) (b6:CMD ((tM k).prod (mH k)) (mH k) ∞
    (fun p:Trs k×W=>p.1•p.2))
  (gm:q37 k W) (a:W) (K:Subgroup (Trs k)) (au:∀ v∈LinearMap.ker (q3n a).toLinearMap,q2i k v∈K)
  (be:∀ h:K,h.1•a=a) (av ab a1 j:ℝ) (bx:0<av) (bh:0<ab) (a4:0<j)
  (c7:j<a1) (b9:Set (Euc k)) (c:OpenPartialHomeomorph (Euc k) (Euc k)) (az:oBl (ecH k a a) av ⊆(ecH k a).target)
  (bb:b9⊆oBl (ecH k a a) av) (b3:∀ w∈oBl (0:Euc k) ab,w∈c.target∧c.symm w∈b9)
  (af:∀ w∈oBl (0:Euc k) ab,HasStrictFDerivAt c.symm (fderiv ℝ c.symm w) w) (aq:fderiv ℝ c.symm 0=cLI ℝ (Euc k))
  (ay:ContDiffOn ℝ 1 c.symm (oBl 0 ab)) (ac:∀ w:Euc k,gm.g a w w<a1^2→w∈oBl (0:Euc k) ab)
  (am:∀ (h:K) (w:Euc k),gm.g a w w<a1^2 →h.1•(ecH k a).symm (c.symm w) =(ecH k a).symm (c.symm (q2x h.1 a w))) (bm:(ecH k a).symm (c.symm 0)=a)
  (a8:Fin k→(Fin k→ℝ)) (a0:Fin k→ℝ) (ae:a0∈LinearMap.ker (q3n a).toLinearMap)
  (d y:Euc k) (an:gm.g a d d=1) (b1:∀ t:ℝ,q2x (q2i k (t•a0)) a d =Real.cos (2*rPi*t)•d+Real.sin (2*rPi*t)•y)
  (ai:∀ (t:ℝ) (z:ℝ×ℝ),q2x (q2i k (t•a0)) a (z.1•d+z.2•y) =(q49 t z).1•d+(q49 t z).2•y) (a3:∀ z:ℝ×ℝ,z.1^2+z.2^2<a1^2 →gm.g a (z.1•d+z.2•y) (z.1•d+z.2•y)<a1^2)
  (b2:LinearIndependent ℝ (fun i:Fin (k+1) =>
    if hi0:i.1=0 then d else if _hi1:i.1=1 then y
    else q3n a (a8 ⟨i.1 - 1,by omega⟩)))
  (aj:ContinuousOn (fun z:ℝ×ℝ=>(ecH k a).symm (c.symm (z.1•d+z.2•y)))
    {z:ℝ×ℝ | z.1^2+z.2^2<a1^2})
  (b4:∀ z:ℝ×ℝ,z.1^2+z.2^2<a1^2 →(ecH k a).symm (c.symm (z.1•d+z.2•y)) ∈ (ecH k a).source ∧ecH k a ((ecH k a).symm (c.symm (z.1•d+z.2•y))) =
     c.symm (z.1•d+z.2•y)) :
  ∃ Ω : Set W,IsOpen Ω∧a∈Ω ∧ ∀ x∈Ω,x∈q44 k W → ∃ (bg:Trs k) (m:ℝ),0<m∧m<j ∧x=bg•(ecH k a).symm (c.symm (m•d+(0:ℝ)•y)):=by
 let e:=ecH k a;let ax:=e a;let bp:=LinearMap.ker (q3n (k:=k) a).toLinearMap;let ak:ℝ×ℝ→Euc k:=fun z=>z.1•d+z.2•y
 let c8:Euc k→W:=fun w=>e.symm (c.symm w);let σ : ℝ×ℝ→W:=fun z=>c8 (ak z);have as : σ (0,0)=a:=by
  change e.symm (c.symm ((0:ℝ)•d+(0:ℝ)•y))=a;rw [zSm,zSm,aZe];exact bm
 let n:ℝ→Set (ℝ×ℝ):=fun r=>{z:ℝ×ℝ | z.1^2+z.2^2<r^2};let Param:=(Fin (k - 1)→ℝ)×(ℝ×ℝ)
 let b:(Fin (k - 1)→ℝ)→Trs k :=
  fun w=>q2i k (∑ l:Fin (k - 1),w l•a8 ⟨l.1+1,by omega⟩)
 let Θ : Param→Euc k:=fun q=>e (b q.1•σ q.2)
 have ag:CMD 𝓘(ℝ,Fin (k - 1)→ℝ) (tM k) ∞ b :=(q2s k).comp (ContDiff.contMDiff (ContDiff.sum fun l _ =>
     ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin (k - 1)=>ℝ) l).contDiff.smul contDiff_const)))
 have aa:b 0=1:=by simp [b,q2j]
 have b7:IsOpen (n j) :=isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) cCt;have a9:n j⊆n a1:=fun z hz=>by
  have cm:z.1^2+z.2^2<j^2:=hz;change z.1^2+z.2^2<a1^2;nlinarith
 let bn:Set Param:={q | q.2∈n j∧b q.1•σ q.2∈e.source};have ap:IsOpen bn:=by
  have hc:ContinuousOn (fun q:Param=>b q.1•σ q.2) (univ×ˢn j) :=b6.continuous.comp_continuousOn ((ag.continuous.comp cFs).continuousOn.prodMk
      ((aj.mono a9).comp continuous_snd.continuousOn fun q hq=>hq.2))
  convert hc.isOpen_inter_preimage (isOpen_univ.prod b7) (oES (I:=mH k) a) using 1;ext q;exact ⟨fun h=>⟨⟨trivial,h.1⟩,h.2⟩,fun h=>⟨h.1.2,h.2⟩⟩
 have ah:((0:Fin (k - 1)→ℝ),((0:ℝ),(0:ℝ)))∈bn:=by
  refine ⟨by simp [n,a4], ?_⟩
  change b 0•σ (0,0)∈e.source;rw [aa,oSm,as];exact mES (I:=mH k) a
 have bi:CDf ℝ 1 ak :=(contDiff_fst.smul contDiff_const).add (contDiff_snd.smul contDiff_const)
 have aw:ContDiffOn ℝ 1 Θ bn :=q4r b6 a ag (ay.comp bi.contDiffOn fun z hz=>ac _ (a3 z (a9 hz))) (fun z hz=>az (bb (b3 _ (ac _ (a3 z (a9 hz)))).2))
 let a5:Param→L[ℝ]Euc k :=
  (∑ l:Fin (k - 1),((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin (k - 1)=>ℝ) l).comp (ContinuousLinearMap.fst ℝ (Fin (k - 1)→ℝ) (ℝ×ℝ))).smulRight
     (q3n a (a8 ⟨l.1+1,by omega⟩))) +
  (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (Fin (k - 1)→ℝ) (ℝ×ℝ))).smulRight d +((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
     (ContinuousLinearMap.snd ℝ (Fin (k - 1)→ℝ) (ℝ×ℝ))).smulRight y)
 have ba:HFD Θ a5 (0,(0,0)):=by
  have ao:DifferentiableAt ℝ Θ (0,(0,0)) :=(aw.contDiffAt (ap.mem_nhds ah)).differentiableAt one_ne_zero
  suffices heq:fderiv ℝ Θ (0,(0,0))=a5 by rw [← heq];exact ao.hasFDerivAt
  refine cEx fun q => ?_;have hq:q=((q.1,(0,0)):Param)+((0,q.2):Param):=by
    rcases q with ⟨w,p,r⟩;simp
  rw [hq,mAd,mAd];congr 1
  ·
    let a2:(Fin (k - 1)→ℝ)→L[ℝ](Fin k→ℝ) :=
     ∑ l:Fin (k - 1),(ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin (k - 1)=>ℝ) l).smulRight
        (a8 ⟨l.1+1,by omega⟩)
    have bf:HFD (fun s:Fin k→ℝ=>e (q2i k s•a)) (q3n a) 0 :=
     q3w (by rw [q2j,oSm]) (q3o b6 a)
    have cl:a2 0=0:=mZr a2;have b5:HFD (fun s:Fin k→ℝ=>e (q2i k s•a)) (q3n a) (a2 0):=cl.symm▸bf
    have bw:HFD (fun w:Fin (k - 1)→ℝ=>Θ (w,(0,0))) ((q3n a).comp a2) 0 :=(b5.comp (0:Fin (k - 1)→ℝ) a2.hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun w=>by
        change e (b w•σ (0,0))=e (q2i k (a2 w)•a);rw [as];simp [b,a2,_root_.sum_apply])
    have bz:HFD (fun w:Fin (k - 1)→ℝ=>Θ (w,(0,0))) ((fderiv ℝ Θ (0,(0,0))).comp (ContinuousLinearMap.inl ℝ (Fin (k - 1)→ℝ) (ℝ×ℝ))) 0 :=
     HasFDerivAt.comp (g:=Θ) (f:=fun w:Fin (k - 1)→ℝ=>(w,((0:ℝ),(0:ℝ)))) (0:Fin (k - 1)→ℝ) ao.hasFDerivAt
      (hasFDerivAt_prodMk_left (0:Fin (k - 1)→ℝ) ((0:ℝ),(0:ℝ)))
    have hu:=dCF (bz.unique bw) q.1
    have hL:((fderiv ℝ Θ (0,(0,0))).comp (ContinuousLinearMap.inl ℝ (Fin (k - 1)→ℝ) (ℝ×ℝ))) q.1 =fderiv ℝ Θ (0,(0,0)) (q.1,(0,0)):=rfl
    have ch:((q3n a).comp a2) q.1=a5 (q.1,(0,0)):=by
     have cg:((q3n a).comp a2) q.1 =
        ∑ l:Fin (k - 1),q.1 l•q3n a (a8 ⟨l.1+1,by omega⟩):=by
      simp [a2,_root_.sum_apply,map_sum,map_smul]
     have bt:a5 (q.1,(0,0)) =
        (∑ l:Fin (k - 1),q.1 l•q3n a (a8 ⟨l.1+1,by omega⟩)) +
          ((0:ℝ)•d+(0:ℝ)•y):=by
      dsimp only [a5];simp only [_root_.add_apply,rSu,cSR,cCA,ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.proj_apply];rfl
     rw [cg,bt,zSm,zSm,aZe,aZe]
    rwa [hL,ch] at hu
  ·
    let a6:(ℝ×ℝ)→L[ℝ]Euc k :=
     (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight d +(ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight y
    have ci:HFD c.symm (.id ℝ (Euc k)) 0:=by
     have h:=(af 0 (mBS bh)).hasFDerivAt;rwa [aq] at h
    have ce:a6 (0,0)=0:=mZr a6;have c9:HFD c.symm (.id ℝ (Euc k)) (a6 (0,0)):=ce.symm▸ci;have hc:HFD (fun z:ℝ×ℝ=>c.symm (a6 z)) a6 (0,0):=by
     simpa only [ContinuousLinearMap.id_comp,Function.comp_def] using c9.comp ((0:ℝ),(0:ℝ)) a6.hasFDerivAt
    have bw:HFD (fun z:ℝ×ℝ=>Θ (0,z)) a6 (0,0):=by
     refine hc.congr_of_eventuallyEq ?_;filter_upwards [b7.mem_nhds (by simp [n,a4])] with z hz
     dsimp only [Θ];rw [aa,oSm];exact (b4 z (a9 hz)).2
    have bz:HFD (fun z:ℝ×ℝ=>Θ (0,z)) ((fderiv ℝ Θ (0,(0,0))).comp (ContinuousLinearMap.inr ℝ _ _)) (0,0) :=
     ao.hasFDerivAt.comp (0,0) (hasFDerivAt_prodMk_right 0 (0,0))
    have hR:a5 (0,q.2)=a6 q.2:=by
     rcases q with ⟨_,p,r⟩
     have bt:a5 (0,(p,r)) =
        (∑ l:Fin (k - 1),(0:ℝ)•q3n a (a8 ⟨l.1+1,by omega⟩)) +
          (p•d+r•y):=by
      dsimp only [a5];simp only [_root_.add_apply,rSu,cSR,cCA,ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.proj_apply];rfl
     rw [bt];simp [a6]
    rw [hR];exact dCF (bz.unique bw) q.2
 obtain ⟨bs,bo⟩:∃ eqv:Param≃L[ℝ]Euc k,(eqv:Param→L[ℝ]Euc k)=a5 :=
  q4s hk d y (fun l=>q3n a (a8 ⟨l.1+1,by omega⟩))
    (by
      convert b2 using 1;ext i;by_cases h0:i.1=0
      · simp [h0]
      · by_cases h1:i.1=1
        · simp [h1]
        · simp only [dNg h0,dNg h1]
          have hj:(⟨(⟨i.1 - 2,by omega⟩:Fin (k - 1)).1+1,by omega⟩:Fin k)=⟨i.1 - 1,by omega⟩:=fEx (show i.1 - 2+1=i.1 - 1 by omega);rw [hj])
 have al:HasStrictFDerivAt Θ (bs:Param→L[ℝ]Euc k) (0,(0,0)):=by
  have hs:=(aw.contDiffAt (ap.mem_nhds ah)).hasStrictFDerivAt one_ne_zero;rwa [ba.fderiv,← bo] at hs
 have bv : Θ (0,(0,0))=ax:=by change e (b 0•σ (0,0))=ax;rw [aa,oSm,as]
 have ar : Θ '' bn∈nhds ax:=by
  rw [← bv,← al.map_nhds_eq_of_equiv];exact Filter.image_mem_map (ap.mem_nhds ah)
 obtain ⟨c0,bu,b0⟩:=Metric.mem_nhds_iff.1 ar;let c2:=min c0 av;have c1:0<c2:=lt_min bu bx;let Ω : Set W:=e.source∩e ⁻¹' oBl ax c2
 have c4:IsOpen Ω :=(cEO (I:=mH k) a).isOpen_inter_preimage (oES (I:=mH k) a) oOB;refine ⟨Ω,c4,⟨mES a,mBS c1⟩,fun x hx cj => ?_⟩
 obtain ⟨⟨w,z⟩,c6,ca⟩:=b0 (bSB (mLL _ _) hx.2);have bc:x=b w•σ z:=e.injOn hx.1 c6.2 ca.symm;let m:ℝ:=Real.sqrt (z.1^2+z.2^2);have bj:m<j:=by
  have hz:z.1^2+z.2^2<j^2:=c6.1;rw [← Real.sqrt_sq a4.le];exact Real.sqrt_lt_sqrt (by positivity) hz
 have br:z≠(0,0):=fun cf=>by
  subst cf;have cc:x=b w•a:=by rwa [as] at bc
  let a7:Trs k:=q2i k ((1/2:ℝ)•a0);have bk:a7•x=x:=by
    rw [cc,← mul_smul,mul_comm a7,mul_smul,be ⟨a7,au _ (bp.smul_mem _ ae)⟩]
  have ck:a7=1:=cj a7 bk;have bq:=b1 (1/2:ℝ)
  rw [show 2*rPi*(1/2:ℝ)=rPi by ring,
    Real.cos_pi,Real.sin_pi,neg_one_smul,zSm,aZe] at bq
  have cd:q2x a7 a d=d:=by rw [ck];exact dCF (q2y a) d
  have c5:(1:ℝ) = -1:=by
    have:=cAg (gm.g a d) (cd.symm.trans bq);rw [mNg,an] at this;exact this
  norm_num at c5
 obtain ⟨bd,ad,bl⟩:=q4p br;have b8 : σ z=q2i k (ad•a0)•σ (m,0):=by
  rw [← bl]
  have c3:gm.g a (ak (m,0)) (ak (m,0))<a1^2 :=
    a3 (m,0) (by nlinarith [Real.sqrt_nonneg (z.1^2+z.2^2)])
  have cb:=am ⟨q2i k (ad•a0),au _ (bp.smul_mem ad ae)⟩ _ c3;rw [cb];exact cAg c8 (ai ad (m,0)).symm
 exact ⟨b w*q2i k (ad•a0),m,bd,bj,
  by rw [bc,b8,mul_smul]⟩
lemma bochner_slice_at_singular {k:ℕ} {W:Type u} [TopS W] [ChS (Half k) W] [IsMf (mH k) ∞ W] [MulA (Trs k) W] (cj:∀ {k:ℕ} (hk:1≤k) (v:Fin k→ℤ),
    (Finset.univ:Finset (Fin k)).gcd (fun i=>(v i).natAbs)=1 →
    ∃ A:Matrix (Fin k) (Fin k) ℤ,(∀ i,A i ⟨0,hk⟩=v i)∧IsUnit A.det)
  (bz:∀ (m:ℕ) {V:Type} [NACG V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],Module.finrank ℝ V=m → ∀ S:Submodule ℝ (V→ₗ[ℝ]V),
      (∀ A∈S,∀ x y:V,@inner ℝ V _ (A x) y = -@inner ℝ V _ x (A y)) → (∀ A∈S,∀ B∈S,A.comp B=B.comp A) →
      Module.finrank ℝ S≤m/2)
  (du:∀ (ρ : ℝ→Matrix (Fin 2) (Fin 2) ℝ),Continuous ρ → ρ 0=1→(∀ s t, ρ (s+t)=ρ s*ρ t) →(∀ t,(ρ t)ᵀ * ρ t=1)→(∀ t,(ρ t).det=1) →
    (∃ t, ρ t≠1)→∃ wz₀:ℝ, wz₀≠0∧∀ t, ρ t=(q00 2) (wz₀*t))
  [T2Space W] [CmpS W] (hk:1≤k) (al:CMD ((tM k).prod (mH k)) (mH k) ∞ (fun p:Trs k×W=>p.1•p.2))
  {N:ℕ}
  {Φ : (x:W)→(TSH k x×(Fin N→ℝ))≃L[ℝ](Fin ((1+k)+N)→ℝ)} (ek:ISF k N Φ)
  (gm:q37 k W)
  {a:W} (bv:a∈(mH k).interior W) (c7:a∉q43 k W)
  (dl:a∈closure (q44 k W)) :
  ∃ (A:Matrix (Fin k) (Fin k) ℤ) (q:ℝ) (σ : ℝ×ℝ→W) (a5 a4:ℝ×ℝ→Euc k) (Ω : Set W),
    let bc:Fin k→Fin k→ℝ:=fun j i=>(A i j:ℝ);let be:Fin k→ℝ:=bc ⟨0,hk⟩
    IsUnit A.det ∧
    0<q ∧
    ContinuousOn σ (q4a q) ∧
    ContinuousOn (fun z=>(⟨σ z,a5 z⟩:TBH k W)) (q4a q) ∧
    ContinuousOn (fun z=>(⟨σ z,a4 z⟩:TBH k W)) (q4a q) ∧ (∀ z∈q4a q,∀ θ : ℝ,σ (q49 θ z)=q2i k (θ•be)•σ z ∧a5 (q49 θ z) =Real.cos (2*rPi*θ)•(q2x (q2i k (θ•be)) (σ z) (a5 z):Euc k) -
         Real.sin (2*rPi*θ)•(q2x (q2i k (θ•be)) (σ z) (a4 z):Euc k) ∧
      a4 (q49 θ z) =Real.sin (2*rPi*θ)•(q2x (q2i k (θ•be)) (σ z) (a5 z):Euc k) +Real.cos (2*rPi*θ)•(q2x (q2i k (θ•be)) (σ z) (a4 z):Euc k)) ∧
    (∀ ρ∈Ioo (0:ℝ) q,(2*ρ)•a4 (ρ,0)=rPi⁻¹ • q3n (σ (ρ,0)) be) ∧ (∀ z∈q4a q,LinearIndependent ℝ (fun i:Fin (k+1) =>
        if b2:i.1=0 then a5 z
        else if _hi1:i.1=1 then a4 z
        else q3n (σ z) (bc ⟨i.1 - 1,by omega⟩))) ∧
    IsOpen Ω∧a∈Ω ∧ (∀ x∈Ω,x∈q44 k W → ∃ (cu:Trs k) (b0:ℝ),0<b0∧b0<q∧x=cu•σ (b0,0)):=by
 let b9:Submodule ℝ (Fin k→ℝ):=LinearMap.ker (q3n a:(Fin k→ℝ)→L[ℝ]Euc k).toLinearMap;let d:ℕ:=Module.finrank ℝ b9;have cy:1≤d:=by
  have ep:b9 ≠ ⊥ := fun hb=>c7 (LinearMap.ker_eq_bot.1 hb);exact Nat.succ_le_of_lt (Module.finrank_pos_iff.2 (Submodule.nontrivial_iff_ne_bot.2 ep))
 let K₀:Subgroup (Trs k) :=
  Subgroup.map (q2l k) (AddSubgroup.toSubgroup b9.toAddSubgroup)
 let K:Subgroup (Trs k):=K₀.topologicalClosure;have ba:IsClosed (K:Set (Trs k)):=K₀.isClosed_topologicalClosure
 have:CmpS K:=isCompact_iff_compactSpace.1 ba.isCompact
 have av:∀ v∈b9,q2i k v∈K:=fun v hv =>Subgroup.le_topologicalClosure K₀ ⟨Multiplicative.ofAdd v,hv,rfl⟩;have ad:∀ h:K,h.1•a=a:=by
  have en:IsClosed {g:Trs k | g•a=a} :=isClosed_eq (al.continuous.comp (continuous_id.prodMk cCt)) cCt;have dk:(K₀:Set (Trs k))⊆{g:Trs k | g•a=a}:=by
    rintro _ ⟨s,hs,rfl⟩;exact q48 al a hs
  exact fun h=>closure_minimal dk en h.2
 let L:K→(Euc k→L[ℝ]Euc k):=fun h=>q2x h.1 a;have bu:L 1=cLI ℝ (Euc k):=q2y a;have bs:∀ az ax:K,L (az*ax)=(L az).comp (L ax):=fun az ax=>by
  change (q2x (az.1*ax.1) a:Euc k→L[ℝ]Euc k) =(q2x az.1 a:Euc k→L[ℝ]Euc k).comp (q2x ax.1 a:Euc k→L[ℝ]Euc k);have h1:=q2z al az.1 ax.1 a
  have eo:ax.1•a=a:=ad ax;have h2:(q2x az.1 (ax.1•a):Euc k→L[ℝ]Euc k)=(q2x az.1 a:Euc k→L[ℝ]Euc k):=by
    rw [eo]
  exact h1.trans (cAg (fun A:Euc k→L[ℝ]Euc k=>A.comp _) h2)
 have d1:∀ (h:K) (u:Euc k),L h⁻¹ (L h u)=u:=fun h u=>by
  have:=dCF (bs h⁻¹ h) u;rw [inv_mul_cancel,bu] at this;exact this.symm
 have co:∀ (h:K) (u:Euc k),L h (L h⁻¹ u)=u:=fun h u=>by
  have:=dCF (bs h h⁻¹) u;rw [mul_inv_cancel,bu] at this;exact this.symm
 have cd:∀ (h:K) (u v:Euc k),gm.g a (L h u) (L h v)=gm.g a u v:=fun h u v=>by
  have h1:gm.g (h.1•a) (L h u) (L h v)=gm.g a u v:=gm.inv h.1 a u v;rwa [ad h] at h1
 have d0:∀ h:K,0<LinearMap.det (L h).toLinearMap :=fun h=>q36 al ek a h.1 (ad h);have da:∀ (h:K) (w:Fin k→ℝ),L h (q3n a w)=q3n a w:=fun h w=>by
  have:=q3q al h.1 a w;rw [ad h] at this;exact this
 have bn:Continuous L:=by
  let aj:=trivializationAt (Euc k) (TSH k) a;have dx:∀ u:Euc k,Continuous (fun h:K=>L h u):=fun u=>by
    have ds:Continuous (fun h:K =>(⟨h.1•a,q2x h.1 a u⟩:TBH k W)) :=(q35 al).comp (continuous_subtype_val.prodMk (cCt (y:=(⟨a,u⟩:TBH k W))))
    have cb:∀ h:K,(⟨h.1•a,q2x h.1 a u⟩:TBH k W) ∈
        aj.source:=fun h=>by
      change h.1•a∈aj.baseSet;rw [ad h];exact mem_baseSet_trivializationAt _ _ a
    have hc:Continuous (fun h:K=>(aj ⟨h.1•a,q2x h.1 a u⟩).2) :=continuous_snd.comp (aj.continuousOn.comp_continuous ds cb);refine hc.congr fun h => ?_
    change tcH k (h.1•a) a (h.1•a) (q2x h.1 a u)=L h u
    have df:tcH k (h.1•a) a (h.1•a) =
        tcH k a a a:=by rw [ad h]
    change (tcH k (h.1•a) a (h.1•a)) (L h u)=L h u;rw [df];exact tCS (I:=mH k) (x:=a) (z:=a) (v:=(L h u:Euc k)) (mES (I:=mH k) a)
  let b:=EuclideanSpace.basisFun (Fin (k+1)) ℝ
  have hc:Continuous (fun h:K => ∑ i:Fin (k+1),(innerSL ℝ (b i)).smulRight (L h (b i))) :=continuous_finsetSum _ fun i _ =>
      (ContinuousLinearMap.smulRightL ℝ (Euc k) (Euc k) (innerSL ℝ (b i))).continuous.comp (dx (b i))
  refine hc.congr fun h=>cEx fun u => ?_;simp only [rSu,cSR,innerSL_apply_apply];change (∑ i:Fin (k+1),@inner ℝ (Euc k) _ (b i) u•L h (b i))=L h u
  have hu:u = ∑ i:Fin (k+1),@inner ℝ (Euc k) _ (b i) u•b i:=(b.sum_repr' u).symm
  conv_rhs=>rw [hu,map_sum]
  exact fSc rfl fun i _=>(mSm (L h) _ _).symm
 let e:=ecH k a;let ee:=e a
 obtain ⟨d4,b3,a6,cc,a0,dn,cv,bk,a7,dt,ab,cw,hsymm_z₀,hball₁,hsymm_strict,hsymm_fd0,hsymm_c1,hBg_ball1,hσB_equiv,hL_faithful⟩ :=
  q4k al gm a bv dl K ba ad bn
 have cn:oBl ee d4⊆rgH k :=a7.trans (eTR a);let a2:Euc k→W:=fun w=>e.symm (a0.symm w);have bt:a2 0=a:=by
  dsimp only [a2];rw [hsymm_z₀,e.left_inv (mES a)]
 let Bg:Set (Euc k):={w:Euc k | gm.g a w w<a6^2};have dr:∀ (h:K),∀ w∈Bg,L h w∈Bg:=fun h w (hw:gm.g a w w<a6^2)=>by
  change gm.g a (L h w) (L h w)<a6^2;rwa [cd]
 let cg:K→Euc k→Euc k:=fun h z=>e (h.1•e.symm z);obtain ⟨am,af,ao,au,ai,b4,b1,bq,c1⟩ :=q4n bz al gm a bv K av ad hL_faithful cy
 obtain ⟨A,a1,ak,bw,ce,bi,bd,bx,ar⟩ :=q4o cj du hk al gm a K av ad bn d0 hL_faithful c1 am af ao au ai b4 b1 bq
 let bc:Fin k→(Fin k→ℝ):=fun j i=>(A i j:ℝ);let n:ℝ×ℝ→Euc k:=fun z=>z.1•am+z.2•af;have c0:∀ z:ℝ×ℝ,gm.g a (n z) (n z)=z.1^2+z.2^2:=fun z=>by
  dsimp only [n];simp only [mAd,mSm,_root_.add_apply,rSA,sEM,ao,au,ai,gm.symm a af am];ring
 have aa:∀ z:ℝ×ℝ,z.1^2+z.2^2<a6^2→n z∈Bg:=fun z hz=>by
  change gm.g a (n z) (n z)<a6^2;rwa [c0]
 let σ : ℝ×ℝ→W:=fun z=>a2 (n z)
 let ac:ℝ×ℝ→(Euc k→L[ℝ]Euc k):=fun z =>
  let w:=n z;(tcH k a (σ z) (σ z)).comp (fderiv ℝ a0.symm w)
 let a5:ℝ×ℝ→Euc k:=fun z=>ac z am;let a4:ℝ×ℝ→Euc k:=fun z=>ac z af
 let aq:Fin (k+1)→Euc k:=fun i =>
  if b2:i.1=0 then am else if bj:i.1=1 then af
  else q3n a (bc ⟨i.1 - 1,by omega⟩)
 have ay:LinearIndependent ℝ aq :=q4t hk gm a A ce a1 ak bw bi c1 am af ao au ai b4 b1;let a3:ℝ→Set (ℝ×ℝ):=fun r=>{z:ℝ×ℝ | z.1^2+z.2^2<r^2}
 have bf:Continuous n :=(continuous_fst.smul cCt).add (continuous_snd.smul cCt)
 have ag:ContinuousOn σ (a3 a6) :=((cES a).mono a7).comp ((a0.continuousOn_invFun.mono fun w hw=>(hball₁ w hw).1).comp bf.continuousOn
      fun z hz=>hBg_ball1 (aa z hz))
    fun z hz=>(ab (hball₁ _ (hBg_ball1 (aa z hz))).2)
 have ae:∀ z∈a3 a6, σ z∈e.source∧e (σ z)=a0.symm (n z):=fun z hz=>by
  have dz:a0.symm (n z)∈e.target :=a7 (ab (hball₁ _ (hBg_ball1 (aa z hz))).2);exact ⟨e.map_target dz,e.right_inv dz⟩
 have aw:∀ u:Euc k,ContinuousOn (fun z:ℝ×ℝ=>(⟨σ z,ac z u⟩:TBH k W))
      (a3 a6):=fun u bb bh=>by
  let aj:=trivializationAt (Euc k) (TSH k) a;have cb:(⟨σ bb,ac bb u⟩:TBH k W)∈aj.source:=by
    change σ bb∈aj.baseSet;have:=(ae bb bh).1;rwa [eSr] at this
  have e4:IsOpen (a3 a6) :=isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) cCt
  have ed:ContinuousAt σ bb:=ag.continuousAt (e4.mem_nhds bh)
  refine (aj.continuousAt_of_comp_left (f:=fun z:ℝ×ℝ=>(⟨σ z,ac z u⟩:TBH k W)) ed cb (ed.prodMk ?_)).continuousWithinAt
  have br:ContinuousOn (fderiv ℝ a0.symm) (oBl (0:Euc k) b3) :=
    (hsymm_c1.fderiv_of_isOpen oOB (m:=0) (by norm_cast)).continuousOn
  have ej:ContinuousAt (fun z:ℝ×ℝ=>fderiv ℝ a0.symm (n z) u) bb :=((br.continuousAt (Metric.isOpen_ball.mem_nhds (hBg_ball1 (aa bb bh)))).comp
      bf.continuousAt).clm_apply continuousAt_const
  refine ej.congr ?_;filter_upwards [e4.mem_nhds bh] with z hz
  symm
  exact (tCC (I:=mH k) ⟨⟨(ae z hz).1,mES _⟩,(ae z hz).1⟩).trans (tCS (I:=mH k) (ae z hz).1)
 let ah:ℝ×ℝ→Fin (k+1)→Euc k:=fun z i =>
  if b2:i.1=0 then a5 z
  else if bj:i.1=1 then a4 z
  else q3n (σ z) (bc ⟨i.1 - 1,by omega⟩)
 let an:ℝ×ℝ→Fin (k+1)→Euc k:=fun z i =>
  tcH k (σ z) a (σ z) (ah z i)
 have b8:an (0,0)=aq:=by
  have ci:n (0,0)=0:=by simp [n]
  have c4 : σ (0,0)=a:=by dsimp [σ];rw [ci,bt]
  ext i l
  have dv:∀ v:Euc k,tcH k (σ (0,0)) a (σ (0,0)) v=v :=
    fun v=>by rw [c4];exact tCS (mES a)
  have c3:∀ v:Euc k,tcH k a (σ (0,0)) (σ (0,0)) v=v :=
    fun v=>by rw [c4];exact tCS (mES a)
  dsimp only [an,ah,aq,a5,a4,ac];rw [dv];by_cases b2:i.1=0
  · rw [dPo b2,dPo b2,cCA,ci,hsymm_fd0,
      ContinuousLinearMap.id_apply,c3]
  · rw [dNg b2,dNg b2];by_cases bj:i.1=1
    · rw [dPo bj,dPo bj,cCA,ci,hsymm_fd0,
        ContinuousLinearMap.id_apply,c3]
    · rw [dNg bj,dNg bj,c4]
 have b5:∀ i:Fin (k+1),
    ContinuousOn (fun z=>an z i) (a3 a6):=fun i=>by
  let aj:=trivializationAt (Euc k) (TSH k) a;have ds:ContinuousOn (fun z =>(⟨σ z,ah z i⟩:TBH k W)) (a3 a6):=by
    by_cases b2:i.1=0
    · exact (aw am).congr fun z _=>by dsimp only [ah,a5];rw [dPo b2]
    · by_cases bj:i.1=1
      · exact (aw af).congr fun z _=>by
         dsimp only [ah,a4];rw [dNg b2,dPo bj]
      · exact ((q42 al).comp_continuousOn
         (ag.prodMk (cOC (c:=bc ⟨i.1 - 1,by omega⟩)))).congr
         fun z _=>by dsimp only [ah,Function.comp_apply];rw [dNg b2,dNg bj]
  exact continuous_snd.comp_continuousOn (aj.continuousOn.comp ds fun z hz=>by
    change σ z∈aj.baseSet;have:=(ae z hz).1;rwa [eSr] at this)
 let bE:=EuclideanSpace.basisFun (Fin (k+1)) ℝ
 let Mfr:ℝ×ℝ→Matrix (Fin (k+1)) (Fin (k+1)) ℝ :=
  fun z l i=>an z i l
 have cq:ContinuousOn (fun z=>(Mfr z).det) (a3 a6) :=continuous_id.matrix_det.comp_continuousOn (continuousOn_pi.2 fun l=>continuousOn_pi.2 fun i =>
      (EuclideanSpace.proj l).continuous.comp_continuousOn (b5 i))
 have cs:(Mfr (0,0)).det≠0:=by
  have e6:Submodule.span ℝ (range aq) = ⊤ :=Submodule.eq_top_of_finrank_eq
      (by rw [finrank_span_eq_card ay,fEF,Fintype.card_fin])
  let bF:=Module.Basis.mk ay e6.ge;have e3:Mfr (0,0)=bE.toBasis.toMatrix bF:=by
    ext l i;simp [Mfr,b8,bE,bF,Module.Basis.toMatrix_apply]
  rw [e3];have ec:bE.toBasis.toMatrix bF*bF.toMatrix bE.toBasis=1:=bE.toBasis.toMatrix_mul_toMatrix_flip bF;intro h0;have:=cAg Matrix.det ec
  rw [Matrix.det_mul,h0,zMl,Matrix.det_one] at this;exact zero_ne_one this
 have e8:IsOpen (a3 a6) :=isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) cCt;have cp:((0:ℝ),(0:ℝ))∈a3 a6:=by simp [a3,bk]
 have bp:IsOpen {z∈a3 a6 | (Mfr z).det≠0} :=cq.isOpen_inter_preimage e8 isOpen_ne;obtain ⟨dp,d9,cl⟩:=Metric.isOpen_iff.1 bp (0,0) ⟨cp,cs⟩
 let q:ℝ:=min (a6/2) (dp/2);have as:0<q:=lt_min (hPs bk) (hPs d9);have b7:q4a q⊆{z∈a3 a6 | (Mfr z).det≠0}:=by
  intro z (hz:z.1^2+z.2^2≤q^2);refine cl ?_;have h1 : |z.1| ≤ q:=by
    have:z.1^2≤q^2:=by nlinarith [sNN z.2]
    exact abs_le_of_sq_le_sq this as.le
  have h2 : |z.2| ≤ q:=by
    have:z.2^2≤q^2:=by nlinarith [sNN z.1]
    exact abs_le_of_sq_le_sq this as.le
  have e7:q<dp:=(mLR _ _).trans_lt (hLS d9);change max (dist z.1 0) (dist z.2 0)<dp;simp only [rDE,sZe];exact max_lt (lLL h1 e7) (lLL h2 e7)
 have a9:q4a q⊆a3 a6:=fun z hz=>(b7 hz).1
 have ap:∀ w∈Bg,∀ u:Euc k,HFD (fun v=>e (a2 v)) (fderiv ℝ a0.symm w) w ∧ ∀ θ : ℝ,
      let a8:=q2i k (θ•a1);let hK:K:=⟨a8,av _ (b9.smul_mem θ ak)⟩;(q2x a8 (a2 w):Euc k→L[ℝ]Euc k) (tcH k a (a2 w) (a2 w) (fderiv ℝ a0.symm w u)) =
      tcH k a (a2 (L hK w)) (a2 (L hK w)) (fderiv ℝ a0.symm (L hK w) (L hK u)):=by
  intro w hw u;have dq:w∈oBl (0:Euc k) b3:=hBg_ball1 hw;have bg:HFD a0.symm (fderiv ℝ a0.symm w) w :=(hsymm_strict w dq).hasFDerivAt
  have dh:∀ᶠ v in nhds w,e (a2 v)=a0.symm v:=by
    filter_upwards [Metric.isOpen_ball.mem_nhds dq] with v hv
    exact e.right_inv (a7 (ab (hball₁ v hv).2))
  have dw:HFD (fun v=>e (a2 v)) (fderiv ℝ a0.symm w) w :=bg.congr_of_eventuallyEq dh;refine ⟨dw,fun θ => ?_⟩;intro a8 hK;have eh:L hK w∈Bg:=dr hK w hw
  have cm:L hK w∈oBl (0:Euc k) b3:=hBg_ball1 eh;have d3:HFD a0.symm (fderiv ℝ a0.symm (L hK w)) (L hK w) :=(hsymm_strict (L hK w) cm).hasFDerivAt
  have dm:IsOpen Bg :=isOpen_lt ((gm.g a).isBoundedBilinearMap.continuous.comp (continuous_id.prodMk cId)) cCt;have ck:HDA (fun t:ℝ=>w+t•u) u 0:=by
    simpa using ((hDI (0:ℝ)).smul_const u).const_add w
  have c6:HDA (fun t:ℝ=>e (a2 (L hK (w+t•u)))) (fderiv ℝ a0.symm (L hK w) (L hK u)) 0:=by
    have h1:HDA (fun t:ℝ=>L hK (w+t•u)) (L hK u) 0 :=(L hK).hasFDerivAt.comp_hasDerivAt 0 ck;have dc:L hK (w+(0:ℝ)•u)=L hK w:=by simp
    have c8:HFD a0.symm (fderiv ℝ a0.symm (L hK w)) (L hK (w+(0:ℝ)•u)):=dc.symm▸d3
    have h2:HDA (fun t:ℝ=>a0.symm (L hK (w+t•u))) (fderiv ℝ a0.symm (L hK w) (L hK u)) 0 :=c8.comp_hasDerivAt 0 h1;refine h2.congr_of_eventuallyEq ?_
    have de:oBl (0:Euc k) b3∈nhds (L hK (w+(0:ℝ)•u)) :=dc.symm▸Metric.isOpen_ball.mem_nhds cm;filter_upwards [h1.continuousAt.eventually de] with t ht
    exact e.right_inv (a7 (ab (hball₁ _ ht).2))
  have c9:∀ᶠ t in nhds (0:ℝ),e (a8•a2 (w+t•u))=e (a2 (L hK (w+t•u))):=by
    have de:Bg∈nhds (w+(0:ℝ)•u):=by simpa only [zSm,aZe] using dm.mem_nhds hw
    filter_upwards [ck.continuousAt.eventually de] with t ht
    exact cAg e (hσB_equiv hK _ ht)
  have bl:a0.symm w∈cc:=(hball₁ w dq).2
  have cz:HFD (cg hK) ((tcH k (a8•a2 w) a (a8•a2 w)).comp ((q2x a8 (a2 w):Euc k→L[ℝ]Euc k).comp (tcH k a (a2 w) (a2 w)))) (a0.symm w):=by
    have ca:a2 w∈e.source:=e.map_target (a7 (ab bl));have er:a8•a2 w∈e.source:=(cw hK (a0.symm w) bl).1;have ef:=q34 al a8 a a (a2 w) ca er
    rw [e.right_inv (a7 (ab bl))] at ef;exact ef.hasFDerivAt (fSu (Metric.isOpen_ball.mem_nhds (ab bl)) cn)
  have e2:w+(0:ℝ)•u=w:=by simp
  have bm:HFD a0.symm (fderiv ℝ a0.symm w) (w+(0:ℝ)•u):=e2.symm▸bg
  have eg:HDA (fun t:ℝ=>a0.symm (w+t•u)) (fderiv ℝ a0.symm w u) 0 :=bm.comp_hasDerivAt (0:ℝ) ck
  have cf:HFD (cg hK) ((tcH k (a8•a2 w) a (a8•a2 w)).comp ((q2x a8 (a2 w):Euc k→L[ℝ]Euc k).comp (tcH k a (a2 w) (a2 w))))
      (a0.symm (w+(0:ℝ)•u)):=by rw [e2];exact cz
  have c5:HDA (fun t:ℝ=>e (a8•a2 (w+t•u))) (tcH k (a8•a2 w) a (a8•a2 w) (q2x a8 (a2 w) (tcH k a (a2 w) (a2 w) (fderiv ℝ a0.symm w u)))) 0 :=
    HasFDerivAt.comp_hasDerivAt (f:=fun t:ℝ=>a0.symm (w+t•u)) (0:ℝ) cf eg
  have dj:=(c6.congr_of_eventuallyEq c9).unique c5;have d2:a8•a2 w=a2 (L hK w):=hσB_equiv hK w hw
  have e1:a2 (L hK w)∈e.source:=e.map_target (a7 (ab (hball₁ (L hK w) cm).2))
  let vL:Euc k:=q2x a8 (a2 w)
    (tcH k a (a2 w) (a2 w) (fderiv ℝ a0.symm w u))
  have ct:tcH k (a8•a2 w) a (a8•a2 w) =
      tcH k (a2 (L hK w)) a (a2 (L hK w)):=by rw [d2]
  have di:tcH k a (a2 (L hK w)) (a2 (L hK w)) (tcH k (a8•a2 w) a (a8•a2 w) vL)=vL:=by
    rw [ct];exact (tCC (I:=mH k) (v:=vL) ⟨⟨mES _,e1⟩,mES _⟩).trans (tCS (I:=mH k) (mES _))
  exact (cAg (tcH k a (a2 (L hK w)) (a2 (L hK w))) dj.symm).symm.trans di |> fun h=>h.symm
 obtain ⟨Ω,e5,c2,bo⟩ :=q4u hk al gm a K av ad d4 b3 a6 q dn cv as ((mLL _ _).trans_lt (hLS bk)) cc a0 a7 ab hball₁
    hsymm_strict hsymm_fd0 hsymm_c1 hBg_ball1 hσB_equiv bt bc a1 ak am af
    ao bd ar aa ay ag ae
 refine ⟨A,q, σ,a5,a4, Ω,ce,as,ag.mono a9,(aw am).mono a9,(aw af).mono a9,?_, ?_, ?_,e5,c2,bo⟩
 ·
  intro z hz θ;dsimp only;rw [bi];have hw:n z∈Bg:=aa z (a9 hz);let a8:=q2i k (θ•a1);let hK:K:=⟨a8,av _ (b9.smul_mem θ ak)⟩
  have b6:n (q49 θ z)=L hK (n z):=(ar θ z).symm;have cx : σ (q49 θ z)=a8•σ z:=by
    dsimp only [σ];rw [b6];exact (hσB_equiv hK (n z) hw).symm
  have c1:=(ap (n z) hw am).2 θ;have es:=(ap (n z) hw af).2 θ;let α:=2*rPi*θ
  have d7:(q2x a8 (σ z) (a5 z):Euc k) =Real.cos α•a5 (q49 θ z)+Real.sin α•a4 (q49 θ z):=by
    change (q2x a8 (a2 (n z)):Euc k→L[ℝ]Euc k) (tcH k a (a2 (n z)) (a2 (n z)) (fderiv ℝ a0.symm (n z) am))=_;rw [c1,← b6,bd θ,mAd,mSm,mSm,mAd,mSm,mSm]
    rfl
  have d6:(q2x a8 (σ z) (a4 z):Euc k) =(-Real.sin α)•a5 (q49 θ z)+Real.cos α•a4 (q49 θ z):=by
    change (q2x a8 (a2 (n z)):Euc k→L[ℝ]Euc k) (tcH k a (a2 (n z)) (a2 (n z)) (fderiv ℝ a0.symm (n z) af))=_;rw [es,← b6,bx θ,mAd,mSm,mSm,mAd,mSm,mSm]
    rfl
  have e9:=rCS α;refine ⟨cx, ?_, ?_⟩
  · change a5 (q49 θ z) =
      Real.cos α•(q2x a8 (σ z) (a5 z):Euc k) - Real.sin α•(q2x a8 (σ z) (a4 z):Euc k)
    rw [d7,d6];refine PiLp.ext fun l => ?_
    change (a5 (q49 θ z)).ofLp l =Real.cos α*(Real.cos α*(a5 (q49 θ z)).ofLp l+Real.sin α*(a4 (q49 θ z)).ofLp l) -
      Real.sin α*(-Real.sin α*(a5 (q49 θ z)).ofLp l+Real.cos α*(a4 (q49 θ z)).ofLp l)
    linear_combination -(a5 (q49 θ z)).ofLp l*e9
  · change a4 (q49 θ z) =
      Real.sin α•(q2x a8 (σ z) (a5 z):Euc k) +Real.cos α•(q2x a8 (σ z) (a4 z):Euc k)
    rw [d7,d6];refine PiLp.ext fun l => ?_
    change (a4 (q49 θ z)).ofLp l =Real.sin α*(Real.cos α*(a5 (q49 θ z)).ofLp l+Real.sin α*(a4 (q49 θ z)).ofLp l) +
      Real.cos α*(-Real.sin α*(a5 (q49 θ z)).ofLp l+Real.cos α*(a4 (q49 θ z)).ofLp l)
    linear_combination -(a4 (q49 θ z)).ofLp l*e9
 ·
  intro ρ ea;dsimp only;rw [bi];have d5:(ρ,(0:ℝ))∈q4a q:=by
    dsimp [q4a];nlinarith [ea.1,ea.2]
  have hw:n (ρ,0)∈Bg:=aa (ρ,0) (a9 d5);have ca : σ (ρ,0)∈e.source:=(ae (ρ,0) (a9 d5)).1;have cr:HDA (fun θ : ℝ=>n (q49 θ (ρ,0))) ((2*rPi*ρ)•af) 0:=by
    have ch:HDA (fun θ : ℝ=>2*rPi*θ) (2*rPi) 0:=by
      simpa using (hDI (0:ℝ)).const_mul (2*rPi)
    have hc:HDA (fun θ : ℝ=>Real.cos (2*rPi*θ)*ρ) 0 0:=by
      simpa using ((Real.hasDerivAt_cos (2*rPi*0)).comp (0:ℝ) ch).mul_const ρ
    have hs:HDA (fun θ : ℝ=>Real.sin (2*rPi*θ)*ρ) (2*rPi*ρ) 0:=by
      simpa [mul_assoc,mul_comm] using ((Real.hasDerivAt_sin (2*rPi*0)).comp (0:ℝ) ch).mul_const ρ
    have d8:HDA (fun θ : ℝ =>(Real.cos (2*rPi*θ)*ρ)•am+(Real.sin (2*rPi*θ)*ρ)•af) ((0:ℝ)•am+(2*rPi*ρ)•af) 0 :=
      (hc.smul_const am).add (hs.smul_const af)
    rw [zSm,zAd] at d8;exact d8.congr_of_eventuallyEq (Eventually.of_forall fun θ=>by simp [n,q49])
  have bg:=(ap (n (ρ,0)) hw af).1;have c6:HDA (fun θ : ℝ=>e (σ (q49 θ (ρ,0)))) (fderiv ℝ a0.symm (n (ρ,0)) ((2*rPi*ρ)•af)) 0:=by
    have em:n (q49 0 (ρ,0))=n (ρ,0):=by simp [q49]
    have bm:HFD (fun v=>e (a2 v)) (fderiv ℝ a0.symm (n (ρ,0))) (n (q49 0 (ρ,0))):=em.symm▸bg
    exact HasFDerivAt.comp_hasDerivAt (f:=fun θ : ℝ=>n (q49 θ (ρ,0))) 0 bm cr
  have c5:HDA (fun θ : ℝ=>e (q2i k (θ•a1)•σ (ρ,0))) (tcH k (σ (ρ,0)) a (σ (ρ,0)) (q3n (σ (ρ,0)) a1)) 0:=by
    let x:=σ (ρ,0);let ex:=ecH k x;have db:=q3p al x a1 0
    rw [show q2i k ((0:ℝ)•a1)•x=x by rw [zSm,q2j,oSm]]
      at db
    have c1:HDA (ex∘fun θ : ℝ=>q2i k (θ•a1)•x) (q3n x a1) 0 :=(q3w
        (by rw [zSm,q2j,oSm]) db).hasDerivAt.congr_deriv (oSm ℝ _)
    have eb:HFDW (e∘ex.symm) (tcH k x a x) (rgH k) (ex x) :=hTC ⟨mES x,ca⟩
    have df:HFDW (e∘ex.symm) (tcH k x a x) (rgH k) ((ex∘fun θ : ℝ=>q2i k (θ•a1)•x) 0):=by
      have ei:(ex∘fun θ : ℝ=>q2i k (θ•a1)•x) 0=ex x:=by
        change ex (q2i k ((0:ℝ)•a1)•x)=ex x;rw [zSm,q2j,oSm]
      rw [ei];exact eb
    have e0:∀ᶠ θ in nhds (0:ℝ),q2i k (θ•a1)•x∈ex.source :=((q2v al x).continuous.comp (continuous_id.smul cCt)).continuousAt.eventually
        ((oES (I:=mH k) x).mem_nhds
         (by
          change q2i k ((0:ℝ)•a1)•x∈ex.source;rw [zSm,q2j,oSm];exact mES x))
    exact ((df.comp_hasDerivWithinAt 0 c1.hasDerivWithinAt (s:={θ | q2i k (θ•a1)•x∈ex.source}) (fun θ dg=>eTR x (ex.map_source dg))).hasDerivAt
      e0).congr_of_eventuallyEq (e0.mono fun θ dg=>by dsimp only [Function.comp_apply,x];rw [ex.left_inv dg])
  have el:∀ θ : ℝ,e (σ (q49 θ (ρ,0)))=e (q2i k (θ•a1)•σ (ρ,0)) :=
    fun θ=>by
      congr 1;dsimp only [σ];rw [show n (q49 θ (ρ,0)) =L ⟨q2i k (θ•a1),av _ (b9.smul_mem θ ak)⟩ (n (ρ,0)) from (ar θ (ρ,0)).symm]
      exact (hσB_equiv _ _ hw).symm
  have dj:=(c5.congr_of_eventuallyEq (Eventually.of_forall el)).unique c6;have dd:=cAg (tcH k a (σ (ρ,0)) (σ (ρ,0))) dj
  rw [tCC ⟨⟨mES _,ca⟩,mES _⟩,tCS (mES _),mSm,mSm] at dd;change (2*ρ)•a4 (ρ,0)=rPi⁻¹ • q3n (σ (ρ,0)) a1;rw [dd,smul_smul];congr 1
  have:=Real.pi_pos.ne';field_simp
 ·
  intro z hz;have dy:(Mfr z).det≠0:=(b7 hz).2;have ca : σ z∈e.source:=(ae z (a9 hz)).1;exact q4q (tcH k (σ z) a (σ z)) dy
local instance instNACGInf5 (k:ℕ):NACG ((Fin k→ℝ)→L[ℝ]Euc k) :=cNG
local instance instNSInf5 (k:ℕ):NSp ℝ ((Fin k→ℝ)→L[ℝ]Euc k) :=cNS
variable {k : ℕ} {W : Type u} [TopologicalSpace W] [ChartedSpace (Half k) W]
  [IsManifold (𝓡∂ (k + 1)) ∞ W] [MulAction (Torus k) W]
structure q4v
  (ι : Trs k→W) (gm:q37 k W) (T:ℝ) (γ : ℝ→W) (γ':ℝ→Euc k):Prop where
 hT:0<T
 init : γ 0=ι 1
 inward:0<(γ' 0).ofLp 0
 mem_int_reg:∀ t∈Ioo 0 T, γ t∈(mH k).interior W∧γ t∈q43 k W
 deriv:∀ t∈Ico 0 T,HMFDW 𝓘(ℝ,ℝ) (mH k) γ (Ico 0 T) t
  ((cLI ℝ ℝ).smulRight (γ' t))
 cont_bundle:ContinuousOn (fun t=>(⟨γ t, γ' t⟩:TBH k W)) (Ico 0 T)
 unit:∀ t∈Ico 0 T,gm.g (γ t) (γ' t) (γ' t)=1
 orth:∀ t∈Ico 0 T,∀ v:Fin k→ℝ,gm.g (γ t) (γ' t) (q3n (γ t) v)=0
def q4w {X Y:Type*} [NACG X] [NACG Y] (s:Set X) (f:X→Y):Prop := ∃ M≥0,∃ L≥0,(∀ x∈s, ‖f x‖ ≤ M)∧∀ x∈s,∀ y∈s, ‖f x - f y‖ ≤ L * ‖x - y‖
lemma q4x {X Y:Type*} [NACG X] [NACG Y] (s:Set X) (c:Y):q4w s (fun _=>c) :=
 ⟨‖c‖,nNn c,0,le_rfl,fun _ _=>le_rfl,fun _ _ _ _=>by simp⟩
lemma q4w.mono {X Y:Type*} [NACG X] [NACG Y]
  {s t:Set X} {f:X→Y} (h:q4w s f) (a:t⊆s):q4w t f:=by
 obtain ⟨M,g,L,c,d,e⟩:=h;exact ⟨M,g,L,c,fun x b=>d x (a b),fun x b y j=>e x (a b) y (a j)⟩
lemma q4w.add {X Y:Type*} [NACG X] [NACG Y]
   {s:Set X} {f g:X→Y} (z:q4w s f) (p:q4w s g) :
   q4w s (fun x=>f x+g x):=by
 obtain ⟨t,q,e,n,b,d⟩:=z;obtain ⟨m,r,c,l,j,h⟩:=p;refine ⟨t+m,by positivity,e+c,by
   positivity,
   fun x a=>(nAL _ _).trans (add_le_add (b x a) (j x a)),
   fun x a y k => ?_⟩
 rw [show (f x+g x) - (f y+g y)=(f x - f y)+(g x - g y) by abel]
 calc ‖(f x - f y)+(g x - g y)‖ ≤ ‖f x - f y‖ + ‖g x - g y‖ := nAL _ _
   _≤e * ‖x - y‖ + c * ‖x - y‖ := add_le_add (d x a y k) (h x a y k)
   _=(e+c) * ‖x - y‖ := by ring
lemma q4w.sub {X Y:Type*} [NACG X] [NACG Y]
  {s:Set X} {f g:X→Y} (m:q4w s f) (l:q4w s g) :
  q4w s (fun x=>f x - g x):=by
 obtain ⟨k,c,j,a,h,e⟩:=l
 have b:q4w s (fun x=>-g x) :=
  ⟨k,c,j,a,fun x d=>by
   simpa using h x d,
   fun x d y n=>by rw [show -g x - -g y = -(g x - g y) by abel,nNg];exact e x d y n⟩
 simpa [sub_eq_add_neg] using m.add b
lemma q4w.smul {X Y:Type*} [NACG X] [NACG Y] [NSp ℝ Y]
   {s:Set X} {c:X→ℝ} {f:X→Y} (p:q4w s c) (z:q4w s f) :
   q4w s (fun x=>c x•f x):=by
 obtain ⟨g,b,l,q,e,k⟩:=p;obtain ⟨h,t,m,r,d,j⟩:=z;refine ⟨g*h,by positivity,l*h+g*m,by
   positivity,
   fun x a=>by rw [nSM];exact mul_le_mul (e x a) (d x a) (nNn _) b,
   fun x a y n => ?_⟩
 rw [show c x•f x - c y•f y=(c x - c y)•f x+c y•(f x - f y) by
   rw [sub_smul,smul_sub];abel]
 calc ‖(c x - c y)•f x+c y•(f x - f y)‖
     ≤ ‖c x - c y‖ * ‖f x‖ + ‖c y‖ * ‖f x - f y‖ := by
       simpa only [nSM] using nAL ((c x - c y)•f x) (c y•(f x - f y))
   _≤(l * ‖x - y‖)*h+g*(m * ‖x - y‖) :=
       add_le_add (mul_le_mul (k x a y n) (d x a) (nNn _) (by positivity))
        (mul_le_mul (e y n) (j x a y n) (nNn _) b)
   _=(l*h+g*m) * ‖x - y‖ := by ring
lemma q4w.bilin {X:Type*} [NACG X] {n:ℕ}
   {s:Set X} {B:X→EucS ℝ (Fin n)→L[ℝ]EucS ℝ (Fin n)→L[ℝ]ℝ}
   {u v:X→EucS ℝ (Fin n)} (hB:q4w s B) (hu:q4w s u) (hv:q4w s v) :
   q4w s (fun x=>B x (u x) (v x)):=by
 obtain ⟨d,h,r,a5,k,z⟩:=hB;obtain ⟨f,a2,p,a4,j,t⟩:=hu;obtain ⟨e,a3,q,a6,l,a0⟩:=hv
 have c:∀ (P:EucS ℝ (Fin n)→L[ℝ]EucS ℝ (Fin n)→L[ℝ]ℝ) a b,
     ‖P a b‖ ≤ ‖P‖ * ‖a‖ * ‖b‖ := fun P a b=>by
   calc ‖P a b‖ ≤ ‖P a‖ * ‖b‖ := (P a).le_opNorm b
     _≤(‖P‖ * ‖a‖) * ‖b‖ := mRN (P.le_opNorm a) (nNn b)
     _ = ‖P‖ * ‖a‖ * ‖b‖ := by ring
 refine ⟨d*f*e,by positivity,r*f*e+d*p*e+d*f*q,by
   positivity,
   fun x g=>(c _ _ _).trans (by
     exact mul_le_mul (mul_le_mul (k x g) (j x g) (nNn _) h)
       (l x g) (nNn _) (by positivity)),
   fun x g y m => ?_⟩
 have a1:B x (u x) (v x) - B y (u y) (v y) =(B x - B y) (u x) (v x)+B y (u x - u y) (v x)+B y (u y) (v x - v y):=by
   simp [sub_eq_add_neg]
 rw [a1]
 have h1 : ‖(B x - B y) (u x) (v x)‖ ≤ r*f*e * ‖x - y‖ :=
   (c _ _ _).trans (by
     calc ‖B x - B y‖ * ‖u x‖ * ‖v x‖
         ≤ (r * ‖x - y‖)*f*e :=
           mul_le_mul (mul_le_mul (z x g y m) (j x g) (nNn _) (by positivity))
            (l x g) (nNn _) (by positivity)
       _=r*f*e * ‖x - y‖ := by ring)
 have h2 : ‖B y (u x - u y) (v x)‖ ≤ d*p*e * ‖x - y‖ :=
   (c _ _ _).trans (by
     calc ‖B y‖ * ‖u x - u y‖ * ‖v x‖
         ≤ d*(p * ‖x - y‖)*e :=mul_le_mul (mul_le_mul (k y m) (t x g y m) (nNn _) h)
            (l x g) (nNn _) (by positivity)
       _=d*p*e * ‖x - y‖ := by ring)
 have h3 : ‖B y (u y) (v x - v y)‖ ≤ d*f*q * ‖x - y‖ :=
   (c _ _ _).trans (by
     calc ‖B y‖ * ‖u y‖ * ‖v x - v y‖
         ≤ d*f*(q * ‖x - y‖) :=mul_le_mul (mul_le_mul (k y m) (j y m) (nNn _) h)
            (a0 x g y m) (nNn _) (by positivity)
       _=d*f*q * ‖x - y‖ := by ring)
 calc ‖(B x - B y) (u x) (v x)+B y (u x - u y) (v x)+B y (u y) (v x - v y)‖
     ≤ ‖(B x - B y) (u x) (v x)‖ + ‖B y (u x - u y) (v x)‖ + ‖B y (u y) (v x - v y)‖ :=(nAL _ _).trans (add_le_add (nAL _ _) le_rfl)
   _≤(r*f*e+d*p*e+d*f*q) * ‖x - y‖ := by linarith
lemma q4w.inv_sqrt {X:Type*} [NACG X] {s:Set X} {f:X→ℝ} (hf:q4w s f) {c:ℝ} (n:0<c) (b:∀ x∈s,c≤f x) : q4w s (fun x=>(Real.sqrt (f x))⁻¹):=by
 obtain ⟨_,_,L,hL,_,p⟩:=hf;have a:0<Real.sqrt c:=Real.sqrt_pos.2 n;refine ⟨(Real.sqrt c)⁻¹,by positivity,L/(2*c*Real.sqrt c),by
   positivity,
   fun x k=>by
     have d:Real.sqrt c≤Real.sqrt (f x):=Real.sqrt_le_sqrt (b x k);rw [rNA,aOP (inv_pos.2 (lTL a d))];exact inv_anti₀ a d,
   fun x k y r => ?_⟩
 have d:Real.sqrt c≤Real.sqrt (f x):=Real.sqrt_le_sqrt (b x k);have l:Real.sqrt c≤Real.sqrt (f y):=Real.sqrt_le_sqrt (b y r)
 have e:0<Real.sqrt (f x):=lTL a d;have j:0<Real.sqrt (f y):=lTL a l
 have q:(Real.sqrt (f x))⁻¹ - (Real.sqrt (f y))⁻¹ =(f y - f x)/(Real.sqrt (f x)*Real.sqrt (f y)*(Real.sqrt (f x)+Real.sqrt (f y))):=by
   have m:(Real.sqrt (f x)+Real.sqrt (f y))≠0:=by positivity
   have h:f y - f x =(Real.sqrt (f y) - Real.sqrt (f x))*(Real.sqrt (f x)+Real.sqrt (f y)):=by
     have h1:=Real.sq_sqrt (lMt n.le (b x k));have z:=Real.sq_sqrt (lMt n.le (b y r));nlinarith
   rw [h];have:=e.ne';have:=j.ne';field_simp
 have g:2*c*Real.sqrt c ≤ Real.sqrt (f x)*Real.sqrt (f y)*(Real.sqrt (f x)+Real.sqrt (f y)):=by
   have h1:c≤Real.sqrt (f x)*Real.sqrt (f y):=by
     rw [← Real.mul_self_sqrt n.le];exact mul_le_mul d l a.le e.le
   have z:2*Real.sqrt c≤Real.sqrt (f x)+Real.sqrt (f y):=by linarith
   calc 2*c*Real.sqrt c=c*(2*Real.sqrt c):=by ring
     _≤(Real.sqrt (f x)*Real.sqrt (f y))*(Real.sqrt (f x)+Real.sqrt (f y)) :=
         mul_le_mul h1 z (by positivity) (by positivity)
 have t:0<Real.sqrt (f x)*Real.sqrt (f y)*(Real.sqrt (f x)+Real.sqrt (f y)) :=
   lTL (by positivity) g
 rw [q,rNA,abs_div,aOP t,abs_sub_comm]
 calc |f x - f y| / (Real.sqrt (f x)*Real.sqrt (f y)*(Real.sqrt (f x)+Real.sqrt (f y)))
     ≤ |f x - f y| / (2*c*Real.sqrt c) :=
       div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) g
   _≤(L * ‖x - y‖)/(2*c*Real.sqrt c) :=
       div_le_div_of_nonneg_right (p x k y r) (by positivity)
   _=(L/(2*c*Real.sqrt c)) * ‖x - y‖ := by ring
lemma q4w.continuousWithinAt {X Y:Type*} [NACG X] [NACG Y]
   {s:Set X} {f:X→Y} (h:q4w s f) {x₀:X} (a:x₀∈s) :
   ContinuousWithinAt f s x₀:=by
 obtain ⟨_,_,L,j,_,d⟩:=h;rw [Metric.continuousWithinAt_iff];intro e c;refine ⟨e/(L+1),dPs c (by positivity),fun x g b => ?_⟩
 rw [dED] at b ⊢
 calc ‖f x - f x₀‖ ≤ L * ‖x - x₀‖ := d x g x₀ a
   _≤(L+1) * ‖x - x₀‖ := mRN (by linarith) (nNn _)
   _<(L+1)*(e/(L+1)):=mul_lt_mul_of_pos_left b (by positivity)
   _=e:=mul_div_cancel₀ _ (by positivity)
def q4y {k:ℕ} (B:Euc k→L[ℝ]Euc k→L[ℝ]ℝ) (c:Fin (k+1)→Euc k) : (j:ℕ)→j<k+1→Euc k
 | j,hj =>
   let a:=c ⟨j,hj⟩
   let proj:=(Finset.univ:Finset (Fin j)).sum fun l:Fin j =>
    let b:=q4y B c l.1 (lTr l.2 hj)
    B a b•b
   let w:=a - proj;(Real.sqrt (B w w))⁻¹ • w
termination_by j=>j
lemma q4z (c8:CMD ((tM k).prod (mH k)) (mH k) ∞ (fun p:Trs k×W=>p.1•p.2)) (gm:q37 k W) {x₀:W} (cf:x₀∈q43 k W) (a8:Euc k) (am:gm.g x₀ a8 a8=1)
  (al:∀ v:Fin k→ℝ,gm.g x₀ a8 (q3n x₀ v)=0) :
  let f:=ecH k x₀;let d:=f x₀
  let G:Euc k→Euc k→L[ℝ]Euc k→L[ℝ]ℝ:=fun z =>
    let x:=f.symm z;let D:=tcH k x₀ x x;(((gm.g x).comp D).flip.comp D).flip
  ∃ (r:ℝ) (M K:NNReal) (ξ : Euc k→Euc k),
    let Kz:=cBl d r∩rgH k
    0<r ∧
    Kz⊆f.target ∧ (∀ z∈Kz,f.symm z∈q43 k W) ∧
    ξ d=a8 ∧
    LipschitzOnWith K ξ Kz ∧ (∀ z∈Kz, ‖ξ z‖ ≤ (M:ℝ)) ∧
    (∀ z∈Kz,G z (ξ z) (ξ z)=1 ∧ ∀ v:Fin k→ℝ,gm.g (f.symm z) (tcH k x₀ (f.symm z) (f.symm z) (ξ z)) (q3n (f.symm z) v)=0) ∧ (∀ z∈Kz,∀ u:Euc k,G z u u=1 →(∀ v:Fin k→ℝ,gm.g (f.symm z) (tcH k x₀ (f.symm z) (f.symm z) u) (q3n (f.symm z) v)=0) →u=ξ z∨u = -ξ z):=by
 intro f d G;obtain ⟨rG,dc,LG,d3,ci,c1⟩:=gm.chart_lip x₀;obtain ⟨UX,Xch,cr,c4,dd,cz,bp⟩:=q41 c8 x₀
 have be:∀ᶠ z in nhdsWithin d (rgH k),f.symm z∈q43 k W :=((cES x₀ d (mET x₀)).tendsto.eventually
    ((q45 c8).mem_nhds (by
      rwa [f.left_inv (mES x₀)]))).filter_mono
    (nhdsWithin_le_iff.2 (extChartAt_target_mem_nhdsWithin x₀))
 obtain ⟨cv,c9,db⟩:=Metric.isOpen_iff.1 cr d c4;obtain ⟨dh,cb,d9⟩:=Metric.mem_nhdsWithin_iff.1 be;let ab:ℝ:=min rG (min (cv/2) (dh/2))
 have bx:0<ab:=lt_min dc (lt_min (hPs c9) (hPs cb));let a1:Set (Euc k):=cBl d ab∩rgH k;have n:d∈a1 :=⟨mCS bx.le,eTR x₀ (mET x₀)⟩
 have aa:a1⊆cBl d rG∩rgH k :=fun z t=>⟨cSC (mLL _ _) t.1,t.2⟩;have aj:a1⊆f.target:=aa.trans ci
 have b4:∀ z∈a1,f.symm z∈q43 k W:=fun z t =>d9 ⟨lLL (Metric.mem_closedBall.1 t.1) (lLL (mLR rG _) (lLL (mLR _ _) (hLS cb))),t.2⟩;have b5:q4w a1 G:=by
  refine ⟨‖G d‖ + LG*ab,by
    positivity,LG,d3,fun z t => ?_,
    fun bc ao ba aq=>c1 bc (aa ao) ba (aa aq)⟩
  have di : ‖G z‖ ≤ ‖G d‖ + ‖G z - G d‖ := by
    have h:=nAL (G d) (G z - G d);rwa [add_sub_cancel] at h
  have dj : ‖G z - G d‖ ≤ LG * ‖z - d‖ := c1 z (aa t) d (aa n);have d8 : ‖z - d‖ ≤ ab:=by simpa only [dED] using Metric.mem_closedBall.1 t.1
  linarith [mLN d8 d3]
 let TX:Set (Euc k):=oBl d cv∩rgH k;have af:TX⊆UX∩rgH k:=fun z t=>⟨db t.1,t.2⟩
 have a2:a1⊆TX:=fun z t =>⟨lLL (Metric.mem_closedBall.1 t.1) (lLL (mLR rG _) (lLL (mLL _ _) (hLS c9))),t.2⟩
 have cm:∀ j:Fin k,q4w a1 (fun z=>Xch z (Pi.single j 1)):=fun j=>by
  let fj:Euc k→Euc k:=fun z=>Xch z (Pi.single j 1);have av:ContDiffOn ℝ ∞ fj TX :=(cz.mono af).clm_apply contDiffOn_const
  have cy:UniqueDiffOn ℝ TX:=by dsimp only [TX];rw [Set.inter_comm];exact (q2c k).inter oOB
  have b9:IsCompact a1 :=(kCB d ab).inter_right (mH k).isClosed_range
  obtain ⟨d0,_,cp⟩:=b9.exists_isMaxOn ⟨d,n⟩ (continuous_norm.comp_continuousOn (av.continuousOn.mono a2))
  obtain ⟨ct,_,cd⟩:=b9.exists_isMaxOn ⟨d,n⟩ (continuous_norm.comp_continuousOn
      ((av.continuousOn_fderivWithin cy (by simp)).mono a2))
  let Lj := ‖fderivWithin ℝ fj TX ct‖;refine ⟨‖fj d0‖,nNn _,Lj,nNn _,fun z t=>cp t,fun bc ao ba aq => ?_⟩
  have cn:Convex ℝ a1:=(cvC d ab).inter (q29 k)
  exact q3b cn a2 (fun w hw=>(av.differentiableOn q27 w (a2 hw)).hasFDerivWithinAt) (fun w hw=>cd hw) ao aq
 let q:Euc k→Fin (k+1)→Euc k:=fun z i =>
  if hi:i.1<k then Xch z (Pi.single ⟨i.1,hi⟩ 1) else a8
 have au:∀ i:Fin (k+1),q4w a1 (fun z=>q z i):=fun i=>by
  by_cases hi:i.1<k
  · simpa [q,hi] using cm ⟨i.1,hi⟩
  · simpa [q,hi] using q4x a1 a8
 have b1:∀ z∈a1,∀ u v,G z u v=G z v u:=fun z _ u v=>gm.symm _ _ _;have bb:∀ z∈a1,∀ u,u≠0→0<G z u u:=fun z t u hu=>by
  apply gm.pos (f.symm z) _;intro h0;apply hu;have b6:f.symm z∈f.source:=f.map_target (aj t)
  have:=tCC (I:=mH k) (w:=x₀) (x:=f.symm z) (y:=x₀) (z:=f.symm z) (v:=u) ⟨⟨b6,mES _⟩,b6⟩;have de:tcH k x₀ (f.symm z) (f.symm z) u=0:=h0
  rw [de,mZr,tCS b6] at this;exact this.symm
 have b0:G d=gm.g x₀ :=
  cEx fun u=>cEx fun v=>by
    change gm.g (f.symm d) (tcH k x₀ (f.symm d) (f.symm d) u) (tcH k x₀ (f.symm d) (f.symm d) v)=gm.g x₀ u v
    have d2:∀ a:Euc k,tcH k x₀ (f.symm d) (f.symm d) a=a :=
      fun a=>by
                 rw [f.left_inv (mES x₀)];exact tCS (I:=mH k) (mES x₀)
    rw [d2 u,d2 v,f.left_inv (mES x₀)]
 have ap:Xch d=q3n x₀:=by
  rw [bp d (af (a2 n)),f.left_inv (mES x₀)];exact cEx fun v=>tCS (I:=mH k) (mES x₀)
 have ai:LinearIndependent ℝ (q d):=by
  rw [fLI];intro c hc;have bj:c (Fin.last k)=0:=by
    have h:=cAg (fun u=>gm.g x₀ a8 u) hc;simp only [map_sum,mSm,mZr] at h;rw [fSs (Fin.last k)] at h
    · simpa [q,am] using h
    · intro i _ hi;have ah:i.1<k:=Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 i.2) (fun e=>hi (fEx e));simp [q,ah,ap,al]
    · intro hn;exact (hn (fMu _)).elim
  have bn:q3n x₀ (∑ j:Fin k,c j.castSucc•Pi.single j 1)=0:=by
    rw [map_sum];simp_rw [mSm,← ap];rw [Fin.sum_univ_castSucc] at hc;simpa [q,bj] using hc
  have df:=cf (bn.trans (mZr _).symm);intro i;refine Fin.lastCases bj (fun j => ?_) i;simpa [Pi.single_apply] using cFn df j
 have bt:∀ (j:ℕ) (hj:j<k+1),∃ r∈Ioc (0:ℝ) ab,
      let Kr:=cBl d r∩rgH k;(∀ (l:ℕ) (hl:l≤j),q4w Kr (fun z=>q4y (G z) (q z) l (lLL hl hj))) ∧
      (∀ z∈Kr,∀ (l:ℕ) (hl:l≤j),G z (q4y (G z) (q z) l (lLL hl hj)) (q4y (G z) (q z) l (lLL hl hj))=1 ∧(∀ (m:ℕ) (hm:m<l),
          G z (q4y (G z) (q z) l (lLL hl hj)) (q4y (G z) (q z) m (lTr hm (lLL hl hj)))=0) ∧
        Submodule.span ℝ (range fun m:Fin (l+1) =>q4y (G z) (q z) m.1 (lTL m.2 (lLL hl hj))) =Submodule.span ℝ (range fun m:Fin (l+1) =>
            q z ⟨m.1,lTL m.2 (lLL hl hj)⟩)):=by
  intro j;induction j with
  | zero =>
    intro hj;let w:Euc k→Euc k:=fun z=>q z ⟨0,hj⟩;have ac:q4w a1 w:=au ⟨0,hj⟩;have ae:q4w a1 (fun z=>G z (w z) (w z)):=b5.bilin ac ac
    have aw:w d≠0:=ai.ne_zero ⟨0,hj⟩;have ad:0<G d (w d) (w d):=bb d n _ aw
    obtain ⟨δ,bm,ce⟩:=Metric.continuousWithinAt_iff.1 (ae.continuousWithinAt n) (G d (w d) (w d)/2) (hPs ad);let r:=min ab (δ/2)
    have hr:r∈Ioc (0:ℝ) ab:=⟨lt_min bx (hPs bm),mLL _ _⟩;let Kr:=cBl d r∩rgH k;have an:Kr⊆a1:=fun z t =>⟨cSC hr.2 t.1,t.2⟩
    have ag:∀ z∈Kr,G d (w d) (w d)/2≤G z (w z) (w z):=fun z t=>by
      have hd:dist z d<δ:=lLL (Metric.mem_closedBall.1 t.1) ((mLR _ _).trans_lt (hLS bm));have:=abs_lt.1 (by simpa [Real.dist_eq] using ce (an t) hd)
      linarith
    have a3:∀ z,q4y (G z) (q z) 0 hj=(Real.sqrt (G z (w z) (w z)))⁻¹ • w z :=
      fun z=>by rw [q4y];simp [w]
    have cu:q4w Kr (fun z=>q4y (G z) (q z) 0 hj):=by
      have:=((ae.mono an).inv_sqrt (hPs ad) ag).smul (ac.mono an);simpa only [← a3] using this
    refine ⟨r,hr,fun l hl=>by cases Nat.le_zero.1 hl;exact cu,fun z t l hl => ?_⟩
    cases Nat.le_zero.1 hl
    have b8:0<G z (w z) (w z):=lTL (hPs ad) (ag z t);have cl:0<Real.sqrt (G z (w z) (w z)):=Real.sqrt_pos.2 b8
    refine ⟨?_,fun m hm=>(Nat.not_lt_zero m hm).elim, ?_⟩
    · rw [a3];simp only [mSm,rSA,sEM];rw [← mul_assoc,← mul_inv,Real.mul_self_sqrt b8.le,inv_mul_cancel₀ b8.ne']
    · apply le_antisymm
      · rw [Submodule.span_le];rintro _ ⟨m,rfl⟩;rcases Fin.eq_zero m with rfl
        change q4y (G z) (q z) 0 hj∈_;rw [a3];exact sSM _ _ (sSb ⟨0,rfl⟩)
      · rw [Submodule.span_le];rintro _ ⟨m,rfl⟩;rcases Fin.eq_zero m with rfl
        have:w z=Real.sqrt (G z (w z) (w z))•q4y (G z) (q z) 0 hj:=by
          rw [a3,smul_smul,mul_inv_cancel₀ cl.ne',oSm]
        change w z∈_;rw [this];exact sSM _ _ (sSb ⟨0,rfl⟩)
  | succ j ih =>
    intro hj;obtain ⟨bo,ay,ar,a5⟩:=ih (Nat.lt_of_succ_lt hj);let a9:=cBl d bo∩rgH k;have a4:a9⊆a1:=fun z t =>⟨cSC ay.2 t.1,t.2⟩
    have ak:d∈a9:=⟨mCS ay.1.le,n.2⟩;let ax:Euc k→Euc k:=fun z=>q z ⟨j+1,hj⟩
    let proj:Euc k→Euc k:=fun z => ∑ l:Fin (j+1),
      G z (ax z) (q4y (G z) (q z) l.1 (lTr l.2 hj)) •q4y (G z) (q z) l.1 (lTr l.2 hj)
    let w:Euc k→Euc k:=fun z=>ax z - proj z;have bf:q4w a9 proj:=by
      have bn:∀ s:Finset (Fin (j+1)),q4w a9 (fun z => ∑ l∈s,G z (ax z) (q4y (G z) (q z) l.1 (lTr l.2 hj)) •q4y (G z) (q z) l.1 (lTr l.2 hj)):=by
        intro s;induction s using Finset.cons_induction with
        | empty=>simpa using q4x a9 (0:Euc k)
        | cons a s ha ihs =>
          simp_rw [Finset.sum_cons]
          have c2:=ar a.1 (Nat.lt_succ_iff.1 a.2);exact (((b5.mono a4).bilin ((au ⟨j+1,hj⟩).mono a4) c2).smul c2).add ihs
      exact bn Finset.univ
    have ac:q4w a9 w:=((au ⟨j+1,hj⟩).mono a4).sub bf;have ae:q4w a9 (fun z=>G z (w z) (w z)) :=(b5.mono a4).bilin ac ac;have aw:w d≠0:=by
      intro h0;have as:ax d∈Submodule.span ℝ (range fun m:Fin (j+1) =>q4y (G d) (q d) m.1 (lTr m.2 hj)):=by
        rw [show ax d=proj d from sub_eq_zero.1 h0];exact Submodule.sum_mem _ fun m _ =>sSM _ _ (sSb ⟨m,rfl⟩)
      rw [(a5 d ak j le_rfl).2.2] at as;apply linearIndependent_iff_notMem_span.1 ai ⟨j+1,hj⟩;refine Submodule.span_mono ?_ as;rintro _ ⟨m,rfl⟩
      exact ⟨⟨m.1,lTr m.2 hj⟩,⟨mem_univ _,fun e=>(nOL m.2) (cAg Fin.val e)⟩,rfl⟩
    have ad:0<G d (w d) (w d):=bb d n _ aw;obtain ⟨δ,bm,ce⟩:=Metric.continuousWithinAt_iff.1 (ae.continuousWithinAt ak) (G d (w d) (w d)/2) (hPs ad)
    let r:=min bo (δ/2);have cj:r∈Ioc (0:ℝ) bo:=⟨lt_min ay.1 (hPs bm),mLL _ _⟩;have hr:r∈Ioc (0:ℝ) ab:=⟨cj.1,cj.2.trans ay.2⟩;let Kr:=cBl d r∩rgH k
    have a6:Kr⊆a9:=fun z t =>⟨cSC cj.2 t.1,t.2⟩;have ag:∀ z∈Kr,G d (w d) (w d)/2≤G z (w z) (w z):=fun z t=>by
      have hd:dist z d<δ:=lLL (Metric.mem_closedBall.1 t.1) ((mLR _ _).trans_lt (hLS bm));have:=abs_lt.1 (by simpa [Real.dist_eq] using ce (a6 t) hd)
      linarith
    have a3:∀ z,q4y (G z) (q z) (j+1) hj =
        (Real.sqrt (G z (w z) (w z)))⁻¹ • w z:=fun z=>by rw [q4y]
    have bk:q4w Kr (fun z=>q4y (G z) (q z) (j+1) hj):=by
      have:=((ae.mono a6).inv_sqrt (hPs ad) ag).smul (ac.mono a6);simpa only [← a3] using this
    refine ⟨r,hr,fun l hl => ?_,fun z t l hl => ?_⟩
    · rcases lt_or_eq_of_le hl with ah | rfl
      · exact (ar l (Nat.lt_succ_iff.1 ah)).mono a6
      · exact bk
    · rcases lt_or_eq_of_le hl with ah | rfl
      · exact a5 z (a6 t) l (Nat.lt_succ_iff.1 ah)
      · have bs:=a6 t;have b8:0<G z (w z) (w z):=lTL (hPs ad) (ag z t);have cl:0<Real.sqrt (G z (w z) (w z)):=Real.sqrt_pos.2 b8;refine ⟨?_, ?_, ?_⟩
        · rw [a3];simp only [mSm,rSA,sEM];rw [← mul_assoc,← mul_inv,Real.mul_self_sqrt b8.le,inv_mul_cancel₀ b8.ne']
        · intro m hm;have c7:m≤j:=Nat.lt_succ_iff.1 hm;rw [a3];dsimp only [w,proj]
          simp only [mSm,mSb,map_sum,rSA,
            _root_.sub_apply,rSu,sEM]
          have bu:(∑ a:Fin (j+1),G z (ax z) (q4y (G z) (q z) a.1 (lTr a.2 hj)) *
              G z (q4y (G z) (q z) a.1 (lTr a.2 hj)) (q4y (G z) (q z) m (lTr hm hj))) =
              G z (ax z) (q4y (G z) (q z) m (lTr hm hj)):=by
            rw [fSs ⟨m,hm⟩]
            · dsimp only;rw [(a5 z bs m c7).1,mOn]
            · intro a _ da;rcases lt_or_gt_of_ne (fun e=>da (fEx e):a.1≠m) with h1 | h2
              · rw [b1 z (a4 bs) (q4y (G z) (q z) a.1 _),
                 (a5 z bs m c7).2.1 a.1 h1,mZe]
              · rw [(a5 z bs a.1 (Nat.lt_succ_iff.1 a.2)).2.1 m h2,mZe]
            · intro hn;exact (hn (fMu _)).elim
          rw [bu,sSf,mZe]
        · have b2:=(a5 z bs j le_rfl).2.2;have bd:proj z∈Submodule.span ℝ (range fun m:Fin (j+1)=>q z ⟨m.1,lTr m.2 hj⟩):=by
            rw [← b2];exact Submodule.sum_mem _ fun m _ =>sSM _ _ (sSb ⟨m,rfl⟩)
          apply le_antisymm
          · rw [Submodule.span_le];rintro _ ⟨m,rfl⟩;rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 m.2) with ah | b7
            · have bw:q4y (G z) (q z) m.1 (lTr ah hj)∈Submodule.span ℝ
                 (range fun a:Fin (j+1) =>q4y (G z) (q z) a.1 (lTr a.2 hj)) :=
                sSb ⟨⟨m.1,ah⟩,rfl⟩
              rw [b2] at bw
              exact Submodule.span_mono
                (by rintro _ ⟨a,rfl⟩;exact ⟨⟨a.1,by omega⟩,rfl⟩) bw
            · rcases m with ⟨mv,d7⟩;dsimp only at b7 ⊢;subst b7
              rw [a3]
              exact sSM _ _ (Submodule.sub_mem _ (sSb ⟨Fin.last (j+1),rfl⟩) (Submodule.span_mono
                 (by rintro _ ⟨a,rfl⟩;exact ⟨⟨a.1,by omega⟩,rfl⟩) bd))
          · rw [Submodule.span_le];rintro _ ⟨m,rfl⟩;rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 m.2) with ah | b7
            · have bw:q z ⟨m.1,lTr ah hj⟩∈Submodule.span ℝ
                 (range fun a:Fin (j+1)=>q z ⟨a.1,lTr a.2 hj⟩) :=
                sSb ⟨⟨m.1,ah⟩,rfl⟩
              rw [← b2] at bw
              exact Submodule.span_mono
                (by rintro _ ⟨a,rfl⟩;exact ⟨⟨a.1,by omega⟩,rfl⟩) bw
            · rcases m with ⟨mv,d7⟩;dsimp only at b7 ⊢;subst b7
              have cx:ax z=Real.sqrt (G z (w z) (w z)) •q4y (G z) (q z) (j+1) hj+proj z:=by
                rw [a3,smul_smul,mul_inv_cancel₀ cl.ne',oSm];dsimp [w];abel
              change ax z∈_;rw [cx]
              exact Submodule.add_mem _ (sSM _ _ (sSb ⟨Fin.last (j+1),rfl⟩)) (Submodule.sum_mem _ fun a _ =>
                 sSM _ _ (sSb ⟨⟨a.1,by omega⟩,rfl⟩))
 obtain ⟨r,hr,c0,a0⟩:=bt k (Nat.lt_succ_self k);let Kz:=cBl d r∩rgH k;have a7:Kz⊆a1:=fun z t =>⟨cSC hr.2 t.1,t.2⟩;have bz:d∈Kz:=⟨mCS hr.1.le,n.2⟩
 let ξ : Euc k→Euc k:=fun z=>q4y (G z) (q z) k (Nat.lt_succ_self k);obtain ⟨d4,ck,cw,co,c6,bi⟩:=c0 k le_rfl
 have bg:∀ z∈Kz,∀ (u:Euc k),(∀ m:Fin k,G z u (q4y (G z) (q z) m.1 (Nat.lt_succ_of_lt m.2))=0) → ∀ v:Fin k→ℝ,gm.g (f.symm z)
        (tcH k x₀ (f.symm z) (f.symm z) u) (q3n (f.symm z) v)=0:=by
  intro z t u hu v;have c3:∀ m:Fin k,G z u (q z ⟨m.1,Nat.lt_succ_of_lt m.2⟩)=0:=by
    rcases Nat.eq_zero_or_pos k with rfl | ch
    · intro m;exact Fin.elim0 m
    · obtain ⟨k',rfl⟩:=Nat.exists_eq_succ_of_ne_zero ch.ne';have cg:=(a0 z t k' (Nat.le_succ k')).2.2
      have ca:Submodule.span ℝ (range fun m:Fin (k'+1) =>q4y (G z) (q z) m.1 (Nat.lt_succ_of_lt m.2)) ≤ LinearMap.ker (G z u).toLinearMap:=by
        rw [Submodule.span_le];rintro _ ⟨m,rfl⟩;exact hu m
      rw [cg] at ca;intro m;exact ca (sSb ⟨m,rfl⟩)
  have b6:f.symm z∈f.source:=f.map_target (aj (a7 t))
  have bq:∀ m:Fin k,tcH k x₀ (f.symm z) (f.symm z) (q z ⟨m.1,Nat.lt_succ_of_lt m.2⟩) =
      q3n (f.symm z) (Pi.single m 1):=fun m=>by
    dsimp only [q];rw [dPo m.2,bp z (af (a2 (a7 t)))];simp only [cCA];rw [tCC ⟨⟨mES _,b6⟩,mES _⟩,tCS (mES _)]
  have hv:v = ∑ m:Fin k,v m•Pi.single m 1:=by ext m;simp [Pi.single_apply]
  rw [hv,map_sum,map_sum];refine fSz fun m _ => ?_;rw [mSm,mSm,sEM,← bq m];exact mul_eq_zero_of_right _ (c3 m)
 refine ⟨r,⟨d4,ck⟩,⟨cw,co⟩, ξ,hr.1,a7.trans aj,fun z t=>b4 z (a7 t), ?_, ?_,c6, ?_, ?_⟩
 ·
  dsimp only [ξ];rw [q4y]
  have cs:(∑ l:Fin k,G d (q d ⟨k,Nat.lt_succ_self k⟩) (q4y (G d) (q d) l.1 (Nat.lt_succ_of_lt l.2)) •
        q4y (G d) (q d) l.1 (Nat.lt_succ_of_lt l.2))=0:=by
    refine fSz fun l _ => ?_
    have az:q4y (G d) (q d) l.1 (Nat.lt_succ_of_lt l.2) ∈ Submodule.span ℝ (range fun m:Fin (l.1+1) =>
          q4y (G d) (q d) m.1 (lTL m.2 (Nat.lt_succ_of_lt l.2))) :=
      sSb ⟨Fin.last l.1,rfl⟩
    rw [(a0 d bz l.1 (Nat.le_of_lt l.2)).2.2] at az;have h0:G d a8 (q4y (G d) (q d) l.1 (Nat.lt_succ_of_lt l.2))=0:=by
      refine (show q4y (G d) (q d) l.1 (Nat.lt_succ_of_lt l.2) ∈ LinearMap.ker (G d a8).toLinearMap from (Submodule.span_le.2 ?_) az);rintro _ ⟨m,rfl⟩
      have bv:m.1<k:=lTL m.2 l.2;change G d a8 (q d ⟨m.1,lTL m.2 (Nat.lt_succ_of_lt l.2)⟩)=0;dsimp only [q];rw [dPo bv,b0,ap];exact al _
    have cq:q d ⟨k,Nat.lt_succ_self k⟩=a8:=by simp [q]
    rw [cq,h0,zSm]
  have cq:q d ⟨k,Nat.lt_succ_self k⟩=a8:=by simp [q]
  rw [cs,cq,sZe,b0,am,Real.sqrt_one,inv_one,oSm]
 ·
  exact LipschitzOnWith.of_dist_le_mul fun bc ao ba aq=>by
    rw [dED,dED];exact bi bc ao ba aq
 ·
  intro z t;refine ⟨(a0 z t k le_rfl).1,bg z t (ξ z) fun m=>(a0 z t k le_rfl).2.1 m.1 m.2⟩
 ·
  intro z t u dg br;let b:Fin (k+1)→Euc k:=fun i=>q4y (G z) (q z) i.1 i.2;have bh:∀ i j:Fin (k+1),G z (b i) (b j)=if i=j then 1 else 0:=fun i j=>by
    rcases lt_trichotomy i.1 j.1 with ah | b7 | d1
    · rw [if_neg (fun e=>ah.ne (cAg Fin.val e)),
        b1 z (a7 t),(a0 z t j.1 (Nat.lt_succ_iff.1 j.2)).2.1 i.1 ah]
    · have d6:i=j:=fEx b7;subst d6;rw [if_pos rfl];exact (a0 z t i.1 (Nat.lt_succ_iff.1 i.2)).1
    · rw [if_neg (fun e=>d1.ne' (cAg Fin.val e))];exact (a0 z t i.1 (Nat.lt_succ_iff.1 i.2)).2.1 j.1 d1
  have cc:LinearIndependent ℝ b:=by
    rw [fLI];intro c hc i;have h:=cAg (fun a=>G z (b i) a) hc;simp [map_sum,map_smul,bh] at h;exact h
  have c5:Submodule.span ℝ (range b) = ⊤ :=Submodule.eq_top_of_finrank_eq
      (by rw [finrank_span_eq_card cc,Fintype.card_fin,fEF])
  obtain ⟨c,hc⟩:=(Submodule.mem_span_range_iff_exists_fun ℝ).1 (c5.symm▸Submodule.mem_top:u∈_);have bl:∀ j:Fin k,c j.castSucc=0:=fun j=>by
    have h1:G z u (b j.castSucc)=c j.castSucc:=by
      rw [← hc];simp [map_sum,map_smul,bh]
    have az:b j.castSucc∈Submodule.span ℝ (range fun m:Fin (j.1+1) =>q4y (G z) (q z) m.1 (lTL m.2 (Nat.lt_succ_of_lt j.2))) :=sSb ⟨Fin.last j.1,rfl⟩
    rw [(a0 z t j.1 (Nat.le_of_lt j.2)).2.2] at az;have h0:G z u (b j.castSucc)=0:=by
      refine (show b j.castSucc∈LinearMap.ker (G z u).toLinearMap from (Submodule.span_le.2 ?_) az);rintro _ ⟨m,rfl⟩;have bv:m.1<k:=lTL m.2 j.2
      have b6:f.symm z∈f.source:=f.map_target (aj (a7 t))
      change gm.g (f.symm z) (tcH k x₀ (f.symm z) (f.symm z) u) (tcH k x₀ (f.symm z) (f.symm z) (q z ⟨m.1,lTL m.2 (Nat.lt_succ_of_lt j.2)⟩))=0
      dsimp only [q];rw [dPo bv,bp z (af (a2 (a7 t)))];simp only [cCA];rw [tCC ⟨⟨mES _,b6⟩,mES _⟩,tCS (mES _)];exact br _
    linarith
  have b3:u=c (Fin.last k)•ξ z:=by
    rw [← hc,Fin.sum_univ_castSucc];simp [bl,b, ξ,Fin.last]
  have d5:c (Fin.last k)^2=1:=by
    have h1:G z (c (Fin.last k)•ξ z) (c (Fin.last k)•ξ z)=1:=b3▸dg;rw [mSm,mSm,rSA,sEM,sEM,(a0 z t k le_rfl).1,mOn] at h1;nlinarith
  rcases sq_eq_one_iff.1 d5 with h1 | h1
  · left;rw [b3,h1,oSm]
  · right;rw [b3,h1,neg_one_smul]
def q50 (k:ℕ) (z:Euc k):Euc k :=WithLp.toLp 2 (update z.ofLp 0 (max 0 (z.ofLp 0)))
lemma q51 {k:ℕ} (z:Euc k):q50 k z∈rgH k:=by
 rw [q28];simp [q50]
lemma q52 {k:ℕ} {z:Euc k} (a:z∈rgH k) : q50 k z=z:=by
 rw [q28] at a;ext i;by_cases b:i=0
 · subst b;simp [q50];exact a
 · simp [q50,b]
lemma q53 (k:ℕ):LipschitzWith 1 (q50 k):=by
 rw [lipschitzWith_iff_norm_sub_le];intro x y;rw [NNReal.coe_one,oMl];have d : ‖q50 k x - q50 k y‖ ^ 2 ≤ ‖x - y‖ ^ 2:=by
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq];refine Finset.sum_le_sum fun i _ => ?_;simp only [rNA,sq_abs,PiLp.sub_apply];by_cases c:i=0
  · subst c;simp only [q50,update_self];rcases le_total 0 (x.ofLp 0) with b | b <;> rcases le_total 0 (y.ofLp 0) with a | a
    · rw [max_eq_right b,max_eq_right a]
    · rw [max_eq_right b,max_eq_left a];nlinarith
    · rw [max_eq_left b,max_eq_right a];nlinarith
    · rw [max_eq_left b,max_eq_left a];nlinarith
  · simp [q50,c]
 nlinarith [nNn (q50 k x - q50 k y),nNn (x - y)]
lemma q54 {k:ℕ} {a z:Euc k} {r:ℝ} (b:a∈rgH k) (c:z∈cBl a r) : q50 k z∈cBl a r∩rgH k:=by
 refine ⟨Metric.mem_closedBall.2 ?_,q51 z⟩;rw [← q52 b];exact ((q53 k).dist_le_mul z a).trans (by simpa using Metric.mem_closedBall.1 c)
structure q55 (gm:q37 k W) (a b:ℝ) (α : ℝ→W) (α':ℝ→Euc k):Prop where
 hab:a≤b
 reg:∀ t∈Icc a b, α t∈q43 k W
 deriv:∀ t∈Icc a b,HMFDW 𝓘(ℝ,ℝ) (mH k) α (Icc a b) t
  ((cLI ℝ ℝ).smulRight (α' t))
 cont_bundle:ContinuousOn (fun t=>(⟨α t, α' t⟩:TBH k W)) (Icc a b)
 unit:∀ t∈Icc a b,gm.g (α t) (α' t) (α' t)=1
 orth:∀ t∈Icc a b,∀ v:Fin k→ℝ,gm.g (α t) (α' t) (q3n (α t) v)=0
lemma q55.continuousOn {d:q37 k W} {a b:ℝ} {α : ℝ→W} {c:ℝ→Euc k} (h:q55 d a b α c):ContinuousOn α (Icc a b) :=
 (fCP (Euc k) (TSH k)).comp_continuousOn h.cont_bundle
omit [IsMf (mH k) ∞ W] [MulA (Trs k) W] in
lemma q56 {s:Set ℝ} {f:ℝ→W} {t:ℝ} {v:Euc k} (g:HMFDW 𝓘(ℝ,ℝ) (mH k) f s t ((cLI ℝ ℝ).smulRight v)) : HasDerivWithinAt (ecH k (f t)∘f) v s t:=by
 have h:=hasFDerivWithinAt_iff_tendsto.1 g.2;rw [hasDerivWithinAt_iff_tendsto]
 refine (h.comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_id.mono_left nhL,fSu sMN fun u e=>⟨e,⟨u,rfl⟩⟩⟩)).congr fun u => ?_
 have b:((cLI ℝ ℝ).smulRight v) (u - t)=(u - t)•v:=by
  simp [ContinuousLinearMap.smulRight_apply]
 have c:∀ r:ℝ,writtenInExtChartAt 𝓘(ℝ,ℝ) (mH k) t f r =ecH k (f t) (f r):=fun _=>rfl;have d:extChartAt 𝓘(ℝ,ℝ) t t=t:=rfl
 dsimp only [Function.comp_apply,id_eq];rw [d,c u,c t];exact cAg (fun a => ‖u - t‖⁻¹ * ‖_ - _ - a‖) b.symm
lemma q55.chart_deriv {p:q37 k W} {a b:ℝ} {α : ℝ→W} {e:ℝ→Euc k} (h:q55 p a b α e) {x₀:W} {t:ℝ} (m:t∈Icc a b) (g : α t∈(ecH k x₀).source) :
  HasDerivWithinAt (fun s=>ecH k x₀ (α s)) (tcH k (α t) x₀ (α t) (e t)) (Icc a b) t:=by
 let c:=ecH k x₀;let d:=ecH k (α t);have n:HasDerivWithinAt (d∘α) (e t) (Icc a b) t :=q56 (h.deriv t m)
 have l:HFDW (c∘d.symm) (tcH k (α t) x₀ (α t)) (rgH k) ((d∘α) t) :=hTC ⟨mES (α t),g⟩
 have f:∀ᶠ s in nhdsWithin t (Icc a b), α s∈d.source :=(h.continuousOn t m).tendsto.eventually ((oES (I:=mH k) (α t)).mem_nhds (mES (α t)))
 exact ((l.comp_hasDerivWithinAt t (n.mono inter_subset_left) (s:=Icc a b∩{s | α s∈d.source})
  (fun s j=>eTR (α t) (d.map_source j.2))).mono_of_mem_nhdsWithin (inter_mem sMN f)).congr_of_eventuallyEq
  (fSu f fun s j=>by change c (α s)=c (d.symm (d (α s)));rw [d.left_inv j]) (by dsimp only [Function.comp_apply,c];rw [d.left_inv (mES (α t))])
lemma q57 [T2Space W] (bg:CMD ((tM k).prod (mH k)) (mH k) ∞ (fun p:Trs k×W=>p.1•p.2)) (gm:q37 k W) {a b:ℝ} {n y:ℝ→W} {m z:ℝ→Euc k}
   (a1:q55 gm a b n m) (ah:q55 gm a b y z) (ha:n a=y a) (bn:m a=z a) :
   ∀ t∈Icc a b,n t=y t∧m t=z t:=by
 have bm:∀ c∈Icc a b,c<b→n c=y c→m c=z c → ∃ δ > 0,∀ t∈Icc c (min b (c+δ)),n t=y t:=by
   intro c q an as bf;let x₀:=n c;let d:=ecH k x₀;let af:=d x₀;let ab:=trivializationAt (Euc k) (TSH k) x₀
   obtain ⟨r,_,K, ξ,hr,br,_,ak,ac,_,_,b5⟩ :=q4z bg gm (a1.reg c q) (m c) (a1.unit c q) (a1.orth c q);let Kz:=cBl af r∩rgH k
   have aq:∀ (α : ℝ→W) (a3:ℝ→Euc k),q55 gm a b α a3 → α c=x₀→a3 c=m c → ∃ δ > 0,∀ t∈Icc c (min b (c+δ)),α t∈d.source∧d (α t)∈Kz ∧
         tcH k (α t) x₀ (α t) (a3 t)=ξ (d (α t)):=by
     intro α a3 am aa bw;have ae:∀ᶠ t in nhdsWithin c (Icc a b), α t∈d.source∧d (α t)∈Kz:=by
       have h1:∀ᶠ t in nhdsWithin c (Icc a b), α t∈d.source :=(am.continuousOn c q).tendsto.eventually
          ((oES (I:=mH k) x₀).mem_nhds (by rw [aa];exact mES x₀))
       have aw:ContinuousAt d (α c):=by
         rw [aa];exact cEA (I:=mH k) x₀
       have h2:∀ᶠ t in nhdsWithin c (Icc a b),d (α t)∈oBl af r :=(aw.tendsto.comp (am.continuousOn c q).tendsto).eventually
          (by
            change oBl af r∈nhds (d (α c));rw [aa];exact bMN af hr)
       filter_upwards [h1,h2] with t bk bq
       exact ⟨bk,bSC bq,eTR x₀ (d.map_source bk)⟩
     have b9:ContinuousWithinAt (fun t=>tcH k (α t) x₀ (α t) (a3 t)) (Icc a b) c:=by
       have hm:(⟨α c,a3 c⟩:TBH k W)∈ab.source:=by
         change α c∈ab.baseSet;rw [aa];exact mem_baseSet_trivializationAt _ _ x₀
       exact (continuous_snd.continuousAt.comp (ab.continuousOn.continuousAt (ab.open_source.mem_nhds hm))).comp_continuousWithinAt
          (f:=fun t=>(⟨α t,a3 t⟩:TBH k W)) (am.cont_bundle c q)
     have al:ContinuousWithinAt (fun t=>ξ (d (α t))) (Icc a b) c:=by
       have bb:ContinuousWithinAt ξ Kz (d (α c)):=by
         rw [aa];exact ac.continuousOn.continuousWithinAt ⟨mCS hr.le,eTR x₀ (mET x₀)⟩
       have aw:ContinuousAt d (α c):=by
         rw [aa];exact cEA (I:=mH k) x₀
       exact bb.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨aw.tendsto.comp (am.continuousOn c q).tendsto,ae.mono fun _ h=>h.2⟩)
     have a8:0 < ‖m c‖ := norm_pos_iff.2 fun h0=>by
       have hu:=a1.unit c q;rw [h0,mZr] at hu;norm_num at hu
     have b2:tcH k (α c) x₀ (α c) (a3 c) - ξ (d (α c))=0:=by
       have bu:tcH k (α c) x₀ (α c) =
          tcH k x₀ x₀ x₀:=by rw [aa]
       rw [bu,tCS (mES x₀),bw,aa,ak,sSf]
     have b4:∀ᶠ t in nhdsWithin c (Icc a b),‖tcH k (α t) x₀ (α t) (a3 t) - ξ (d (α t))‖ < ‖m c‖ ∧ ‖m c‖ / 2 < ‖ξ (d (α t))‖ := by
       have h1:=(b9.sub al).norm.tendsto.eventually
         (Iio_mem_nhds (by change ‖tcH k (α c) x₀ (α c) (a3 c) - ξ (d (α c))‖ < _;rw [b2,nZr];exact a8))
       have h2:=al.norm.tendsto.eventually
         (by rw [aa,show d x₀=af from rfl,ak];exact Ioi_mem_nhds (hLS a8))
       exact h1.and h2
     obtain ⟨δ,b1,bc⟩:=Metric.mem_nhdsWithin_iff.1 (ae.and b4);refine ⟨δ/2,hPs b1,fun t x => ?_⟩;have a9:t∈Icc a b:=⟨lMt q.1 x.1,lMt x.2 (mLL _ _)⟩
     have bo:dist t c<δ:=by
       rw [rDE,aON (sub_nonneg.2 x.1)];have:=lMt x.2 (mLR _ _);linarith
     obtain ⟨⟨ai,bd⟩,b8,c2⟩:=bc ⟨bo,a9⟩;refine ⟨ai,bd, ?_⟩;let ut:=tcH k (α t) x₀ (α t) (a3 t)
     have bl:tcH k x₀ (d.symm (d (α t))) (d.symm (d (α t))) ut =a3 t:=by
       rw [d.left_inv ai];exact (tCC ⟨⟨mES _,ai⟩,mES _⟩).trans (tCS (mES _))
     have bp:=b5 (d (α t)) bd ut
       (by let Du:=tcH k x₀ (d.symm (d (α t))) (d.symm (d (α t))) ut;change gm.g (d.symm (d (α t))) Du Du=1;dsimp only [Du];rw [bl,d.left_inv ai];exact am.unit t a9) (fun v=>by rw [bl,d.left_inv ai];exact am.orth t a9 v)
     refine bp.resolve_right fun be => ?_;change ‖ut - ξ (d (α t))‖ < ‖m c‖ at b8;rw [be,show -ξ (d (α t)) - ξ (d (α t))=(-2:ℝ)•ξ (d (α t)) by
       ext i;simp;ring,nSM,rNA,show |(-2:ℝ)| = 2 by norm_num] at b8
     linarith
   obtain ⟨ax,b0,a7⟩:=aq n m a1 rfl rfl;obtain ⟨ar,b3,a6⟩:=aq y z ah as.symm bf.symm;let δ:=min ax ar;have b1:0<δ:=lt_min b0 b3;let b':=min b (c+δ)
   have a4:Icc c b'⊆Icc c (min b (c+ax)) :=fun t x=>⟨x.1,x.2.trans (min_le_min_left b (add_le_add_right (mLL _ _) c))⟩
   have a5:Icc c b'⊆Icc c (min b (c+ar)) :=fun t x=>⟨x.1,x.2.trans (min_le_min_left b (add_le_add_right (mLR _ _) c))⟩
   have bh:EqOn (d∘n) (d∘y) (Icc c b') :=ODE_solution_unique_of_mem_Icc_right (v:=fun _=>ξ) (s:=fun _=>Kz) (K:=K) (fun _ _=>ac)
       (fun t x=>((a1.chart_deriv ⟨q.1.trans x.1,x.2.trans (mLL _ _)⟩ (a7 t (a4 x)).1).mono fun s hs =>
          ⟨q.1.trans hs.1,hs.2.trans (mLL _ _)⟩).continuousWithinAt)
       (fun t x=>by
         have ap:t∈Icc c b':=⟨x.1,x.2.le⟩;have hd:=a1.chart_deriv ⟨q.1.trans x.1,x.2.le.trans (mLL _ _)⟩ (a7 t (a4 ap)).1
         rw [(a7 t (a4 ap)).2.2] at hd
         exact (hd.mono (Icc_subset_Icc q.1 (mLL _ _))).mono_of_mem_nhdsWithin (fSu (Icc_mem_nhdsGE x.2) fun u hu=>⟨x.1.trans hu.1,hu.2⟩))
       (fun t x=>(a7 t (a4 ⟨x.1,x.2.le⟩)).2.1) (fun t x=>((ah.chart_deriv ⟨q.1.trans x.1,x.2.trans (mLL _ _)⟩ (a6 t (a5 x)).1).mono fun s hs =>
          ⟨q.1.trans hs.1,hs.2.trans (mLL _ _)⟩).continuousWithinAt)
       (fun t x=>by
         have ap:t∈Icc c b':=⟨x.1,x.2.le⟩;have hd:=ah.chart_deriv ⟨q.1.trans x.1,x.2.le.trans (mLL _ _)⟩ (a6 t (a5 ap)).1
         rw [(a6 t (a5 ap)).2.2] at hd
         exact (hd.mono (Icc_subset_Icc q.1 (mLL _ _))).mono_of_mem_nhdsWithin (fSu (Icc_mem_nhdsGE x.2) fun u hu=>⟨x.1.trans hu.1,hu.2⟩))
       (fun t x=>(a6 t (a5 ⟨x.1,x.2.le⟩)).2.1) (by simp [Function.comp_apply,as])
   exact ⟨δ,b1,fun t x=>d.injOn (a7 t (a4 x)).1 (a6 t (a5 x)).1 (bh x)⟩
 have a2:∀ s∈Icc a b,a<s→(∀ t∈Icc a s,n t=y t) → ∀ t∈Icc a s,m t=z t:=by
   intro s hs bv bj t x;have a9:t∈Icc a b:=⟨x.1,x.2.trans hs.2⟩;let et:=ecH k (n t)
   have bx:HasDerivWithinAt (et∘n) (m t) (Icc a s) t :=(q56 (a1.deriv t a9) : HasDerivWithinAt _ _ (Icc a b) t).mono (iSR2 hs.2)
   have au:HasDerivWithinAt (ecH k (y t)∘y) (z t) (Icc a s) t :=(q56 (ah.deriv t a9) : HasDerivWithinAt _ _ (Icc a b) t).mono (iSR2 hs.2)
   have c1:HasDerivWithinAt (et∘n) (z t) (Icc a s) t:=by
     have as:n t=y t:=bj t x;refine (show HasDerivWithinAt (et∘y) (z t) (Icc a s) t by
       dsimp only [et];rw [as];exact au).congr (fun u hu=>by simp [bj u hu]) (by simp [as])
   exact (uniqueDiffOn_Icc bv t x).eq_deriv _ bx c1
 rcases eq_or_lt_of_le a1.hab with rfl | b6
 · intro t x;have:t=a:=le_antisymm x.2 x.1;subst this;exact ⟨ha,bn⟩
 let S:Set ℝ:={s∈Icc a b | ∀ t∈Icc a s,n t=y t};have ba:a∈S:=⟨⟨le_rfl,a1.hab⟩,fun t x=>by
   rw [show t=a from le_antisymm x.2 x.1];exact ha⟩
 let j:=sSup S;have ao:BddAbove S:=⟨b,fun _ h=>h.1.2⟩;have e:j∈Icc a b :=⟨le_csSup ao ba,csSup_le ⟨a,ba⟩ fun _ h=>h.1.2⟩
 have aj:∀ t∈Ico a j,n t=y t:=fun t x=>by
   obtain ⟨s,c0,ai⟩:=exists_lt_of_lt_csSup ⟨a,ba⟩ x.2;exact c0.2 t ⟨x.1,ai.le⟩
 have a0:j∈S:=by
   refine ⟨e,fun t x => ?_⟩;rcases lt_or_eq_of_le x.2 with an | rfl
   · exact aj t ⟨x.1,an⟩
   · rcases eq_or_lt_of_le e.1 with ay | ad
     · rw [← ay];exact ha
     · have bs:ContinuousWithinAt n (Ico a j) j :=
         (a1.continuousOn j e).mono (fun u hu=>⟨hu.1,hu.2.le.trans e.2⟩)
       have bt:ContinuousWithinAt y (Ico a j) j :=(ah.continuousOn j e).mono (fun u hu=>⟨hu.1,hu.2.le.trans e.2⟩)
       have:(nhdsWithin j (Ico a j)).NeBot:=by
         have:(nhdsWithin j (Ioo a j)).NeBot :=
          mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ioo ad.ne];exact ⟨ad.le,le_rfl⟩)
         exact Filter.neBot_of_le (nhdsWithin_mono j Ioo_subset_Ico_self)
       exact tendsto_nhds_unique (f:=n) (l:=_) bs.tendsto
         (bt.tendsto.congr' (by filter_upwards [sMN] with u hu;exact (aj u hu).symm))
 have ag:j=b:=by
   by_contra bz;have an:j<b:=lt_of_le_of_ne e.2 bz;have az:m j=z j:=by
     rcases eq_or_lt_of_le e.1 with ay | ad
     · rw [← ay];exact bn
     · exact a2 j e ad a0.2 j ⟨ad.le,le_rfl⟩
   obtain ⟨δ,b1,bi⟩:=bm j e an (a0.2 j ⟨e.1,le_rfl⟩) az;let b7:=min b (j+δ)
   have av:b7∈S:=⟨⟨e.1.trans (le_min an.le (by linarith)),mLL _ _⟩,
     fun t x=>by
       rcases le_total t j with h1 | h2
       · exact a0.2 t ⟨x.1,h1⟩
       · exact bi t ⟨h2,x.2⟩⟩
   have:j<b7:=lt_min an (by linarith)
   linarith [le_csSup ao av]
 rw [ag] at a0;exact fun t x=>⟨a0.2 t x,a2 b ⟨a1.hab,le_rfl⟩ b6 a0.2 t x⟩
lemma q4v.toSeg {l:Trs k→W} {m:q37 k W} {T:ℝ}
  {j:ℝ→W} {g:ℝ→Euc k} (h:q4v l m T j g) (c:l 1∈q43 k W) {a b:ℝ} (d:0≤a) (hab:a≤b) (e:b<T) :
  q55 m a b j g where
 hab:=hab
 reg t ht:=by
  rcases eq_or_lt_of_le (d.trans ht.1) with p | n
  · rw [← p,h.init];exact c
  · exact (h.mem_int_reg t ⟨n,ht.2.trans_lt e⟩).2
 deriv t ht:=(h.deriv t ⟨d.trans ht.1,ht.2.trans_lt e⟩).mono (fun s f=>⟨d.trans f.1,f.2.trans_lt e⟩)
 cont_bundle:=h.cont_bundle.mono (fun s f=>⟨d.trans f.1,f.2.trans_lt e⟩)
 unit t ht:=h.unit t ⟨d.trans ht.1,ht.2.trans_lt e⟩
 orth t ht:=h.orth t ⟨d.trans ht.1,ht.2.trans_lt e⟩
lemma q55.smul (c:CMD ((tM k).prod (mH k)) (mH k) ∞ (fun p:Trs k×W=>p.1•p.2))
  {f:q37 k W} {a b:ℝ} {α : ℝ→W} {d:ℝ→Euc k} (h:q55 f a b α d) (g:Trs k) :
  q55 f a b (fun t=>g•α t) (fun t=>q2x g (α t) (d t)) where
 hab:=h.hab
 reg t ht v₁ v₂ hv:=(h.reg t ht) ((q32 c g (α t)).1 (by
  rw [q3q c,q3q c,hv]))
 deriv t ht:=by
  have l:HMFD (mH k) (mH k) (fun x:W=>g•x) (α t) (q2x g (α t)) :=
   (((q2u c g) (α t)).mdifferentiableAt (by simp)).hasMFDerivAt
  have j:=l.comp_hasMFDerivWithinAt t (h.deriv t ht)
  have e:(q2x g (α t)).comp ((cLI ℝ ℝ).smulRight (d t)) =(cLI ℝ ℝ).smulRight (q2x g (α t) (d t)) :=
   cEx fun r=>by
    change q2x g (α t) (r•d t)=r•q2x g (α t) (d t);exact mSm _ r _
  exact e▸j
 cont_bundle:=(q35 c).comp_continuousOn (continuousOn_const.prodMk h.cont_bundle)
 unit t ht:=by rw [f.inv];exact h.unit t ht
 orth t ht v:=by rw [← q3q c g (α t) v,f.inv];exact h.orth t ht v
lemma q55.shift {j:q37 k W} {a b:ℝ} {α : ℝ→W} {e:ℝ→Euc k} (h:q55 j a b α e) (c:ℝ) :
  q55 j (a - c) (b - c) (fun s=>α (s+c)) (fun s=>e (s+c)) where
 hab:=by linarith [h.hab]
 reg s d:=h.reg (s+c) ⟨by linarith [d.1],by linarith [d.2]⟩
 deriv s d:=by
  have m:s+c∈Icc a b:=⟨by linarith [d.1],by linarith [d.2]⟩
  have g:HMFDW 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (fun u:ℝ=>u+c) (Icc (a - c) (b - c)) s (cLI ℝ ℝ) :=(((hDI s).add_const c).hasFDerivAt.congr_fderiv
    (cEx fun r=>by simp)).hasMFDerivAt.hasMFDerivWithinAt
  have l:=(h.deriv (s+c) m).comp s g (fun u (hu:u∈Icc (a - c) (b - c))=>show u+c∈Icc a b from
    ⟨by linarith [hu.1],by linarith [hu.2]⟩)
  have f:((cLI ℝ ℝ).smulRight (e (s+c))).comp (cLI ℝ ℝ)=(cLI ℝ ℝ).smulRight (e (s+c)) :=cEx fun _=>rfl;exact f▸l
 cont_bundle:=h.cont_bundle.comp (continuous_id.add cCt).continuousOn
  (fun s d=>⟨by linarith [d.1],by linarith [d.2]⟩)
 unit s d:=h.unit (s+c) ⟨by linarith [d.1],by linarith [d.2]⟩
 orth s d:=h.orth (s+c) ⟨by linarith [d.1],by linarith [d.2]⟩
lemma q55.rev {y:q37 k W} {a b:ℝ} {α : ℝ→W} {e:ℝ→Euc k} (h:q55 y a b α e) :
  q55 y 0 (b - a) (fun s=>α (b - s)) (fun s=>-(e (b - s))) where
 hab:=sub_nonneg.2 h.hab
 reg s hs:=h.reg (b - s) ⟨by linarith [hs.2],by linarith [hs.1]⟩
 deriv s hs:=by
  have ht:b - s∈Icc a b:=⟨by linarith [hs.2],by linarith [hs.1]⟩
  have n:HMFDW 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (fun u:ℝ=>b - u) (Icc 0 (b - a)) s (-cLI ℝ ℝ):=by
   have z:HFD (fun u:ℝ=>b - u) (-cLI ℝ ℝ) s :=((hDI s).const_sub b).hasFDerivAt.congr_fderiv
     (cEx fun r=>by simp)
   exact z.hasMFDerivAt.hasMFDerivWithinAt
  have t:=(h.deriv (b - s) ht).comp s n
   (fun u l=>⟨by linarith [l.2],by linarith [l.1]⟩)
  have m:((cLI ℝ ℝ).smulRight (e (b - s))).comp (-cLI ℝ ℝ) =(cLI ℝ ℝ).smulRight (-(e (b - s))) :=
   cEx fun r=>by simp
  exact m▸t
 cont_bundle:=by
  have q:Continuous (fun p:TBH k W =>(⟨p.1,-p.2⟩:TBH k W)):=by
   rw [continuous_iff_continuousAt];rintro ⟨x₀,g⟩;let c:=trivializationAt (Euc k) (TSH k) x₀
   have j:=(fCP (Euc k) (TSH k)).continuousAt (x:=(⟨x₀,g⟩:TBH k W))
   refine c.continuousAt_of_comp_left j (c.mem_source.2 (mCh (Half k) x₀)) (j.prodMk ?_)
   have d:(⟨x₀,g⟩:TBH k W)∈c.source :=c.mem_source.2 (mCh (Half k) x₀)
   have t:=(continuous_snd.continuousAt.comp (c.continuousOn.continuousAt (c.open_source.mem_nhds d))).neg;refine t.congr ?_
   filter_upwards [c.open_source.mem_nhds d]
    with ⟨x,v⟩ _
   change -(tcH k x x₀ x v) =tcH k x x₀ x (-v);exact (mNg _ v).symm
  exact q.comp_continuousOn (h.cont_bundle.comp (f:=fun u:ℝ=>b - u) (continuous_const.sub cId).continuousOn
   fun u (l:u∈Icc 0 (b - a))=>show b - u∈Icc a b from ⟨by linarith [l.2],by linarith [l.1]⟩)
 unit s hs:=by
  simp only [mNg,_root_.neg_apply,neg_neg];exact h.unit (b - s) ⟨by linarith [hs.2],by linarith [hs.1]⟩
 orth s hs v:=by
  simp only [mNg,_root_.neg_apply,neg_eq_zero];exact h.orth (b - s) ⟨by linarith [hs.2],by linarith [hs.1]⟩ v
omit [MulA (Trs k) W] in
lemma q58 {x₀:W} {I:Set ℝ} {z z':ℝ→Euc k} (e:∀ t∈I,z t∈(ecH k x₀).target) (n:∀ t∈I,HasDerivWithinAt z (z' t) I t) (q:ContinuousOn z' I) :
   let b:=ecH k x₀;let α : ℝ→W:=fun t=>b.symm (z t);let g:ℝ→Euc k:=fun t=>tcH k x₀ (α t) (α t) (z' t);(∀ t∈I,HMFDW 𝓘(ℝ,ℝ) (mH k) α I t ((cLI ℝ ℝ).smulRight (g t))) ∧
   ContinuousOn (fun t=>(⟨α t,g t⟩:TBH k W)) I:=by
 intro b α g;have a0:ContinuousOn z I:=fun t h=>(n t h).continuousWithinAt;have j:ContinuousOn α I:=(cES x₀).comp a0 e;refine ⟨fun t h => ?_, ?_⟩
 · refine ⟨j t h, ?_⟩;have c : α t∈b.source:=b.map_target (e t h);have x:HFDW (ecH k (α t)∘b.symm) (tcH k x₀ (α t) (α t)) (rgH k) (z t):=by
     rw [← b.right_inv (e t h)];exact hTC ⟨c,mES (α t)⟩
   have m:=x.comp_hasDerivWithinAt t (n t h) (fun s l=>eTR x₀ (e s l));have hf:=hasDerivWithinAt_iff_tendsto.1 m
   refine hasFDerivWithinAt_iff_tendsto.2 ?_
   refine (hf.comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_id.mono_left nhL,fSu sMN fun s l=>l.1⟩)).congr fun s => ?_
   have y:((cLI ℝ ℝ).smulRight (g t)) (s - t)=(s - t)•g t:=by
     simp [ContinuousLinearMap.smulRight_apply]
   have hw:∀ r:ℝ,writtenInExtChartAt 𝓘(ℝ,ℝ) (mH k) t α r =ecH k (α t) (α r):=fun _=>rfl;have he:extChartAt 𝓘(ℝ,ℝ) t t=t:=rfl
   dsimp only [Function.comp_apply,id_eq];rw [he,hw s,hw t];exact cAg (fun a => ‖s - t‖⁻¹ * ‖_ - _ - a‖) y.symm
 · let d:=trivializationAt (Euc k) (TSH k) x₀;intro t h
   have p:(⟨α t,g t⟩:TBH k W)∈d.source :=
     d.mem_source.2 (by have:=b.map_target (e t h);rwa [eSr] at this)
   rw [d.continuousWithinAt_iff_continuousWithinAt_comp_left (f:=fun s=>(⟨α s,g s⟩:TBH k W)) p]
   · refine (j t h).prodMk ((q t h).congr (fun s l => ?_) ?_)
     ·
       have c : α s∈b.source:=b.map_target (e s l);change tcH k (α s) x₀ (α s) (tcH k x₀ (α s) (α s) (z' s))=z' s;rw [tCC ⟨⟨c,mES _⟩,c⟩,tCS c]
     ·
       have c : α t∈b.source:=b.map_target (e t h);change tcH k (α t) x₀ (α t) (tcH k x₀ (α t) (α t) (z' t))=z' t;rw [tCC ⟨⟨c,mES _⟩,c⟩,tCS c]
   · exact fSu sMN fun s l =>
       d.mem_source.2 (by have:=b.map_target (e s l);rwa [eSr] at this)
omit [MulA (Trs k) W] in
lemma q59 {x₀ x:W} (b:x∈(ecH k x₀).source) (g:0<(ecH k x₀ x).ofLp 0) : x∈(mH k).interior W:=by
 let a:=ecH k x₀;let e:=ecH k x;obtain ⟨V,y,l⟩:=isOpen_induced_iff.1 (q2d (k:=k) x₀);have a0:a x∈rgH k:=eTR x₀ (a.map_source b);have m:a x∈V:=by
  change (⟨a x,a0⟩:rgH k)∈Subtype.val ⁻¹' V;rw [l];exact a.map_source b
 have c:IsOpen (V∩{z:Euc k | 0<z.ofLp 0}) :=y.inter (isOpen_lt cCt (EuclideanSpace.proj 0).continuous)
 have d:V∩{z:Euc k | 0<z.ofLp 0}⊆a.target:=fun z ⟨hzV,hzp⟩=>by
  have r:0<z.ofLp 0:=hzp;have a1:z∈rgH k:=by rw [q28];exact r.le
  change (⟨z,a1⟩:rgH k)∈Subtype.val ⁻¹' a.target;exact (Set.ext_iff.1 l _).1 hzV
 have f:(a.symm ≫ e).source∈nhds (a x):=by
  have ho:=((cES x₀).mono d).isOpen_inter_preimage c (oES (I:=mH k) x)
  exact fSu
   (ho.mem_nhds ⟨⟨m,g⟩,by rw [mem_preimage,a.left_inv b];exact mES x⟩)
   fun z ⟨hz1,n⟩=>⟨d hz1,n⟩
 have t:HFD (e∘a.symm) (tcH k x₀ x x) (a x) :=(hTC ⟨b,mES x⟩).hasFDerivAt (fSu (c.mem_nhds ⟨m,g⟩) fun z hz =>eTR x₀ (d hz))
 let s:Euc k≃L[ℝ]Euc k:=ContinuousLinearEquiv.equivOfInverse
  (tcH k x₀ x x) (tcH k x x₀ x)
  (fun u=>by
   rw [tCC ⟨⟨b,mES x⟩,b⟩,
   tCS b])
  (fun u=>by
   rw [tCC ⟨⟨mES x,b⟩,mES x⟩,
   tCS (mES x)])
 have p:CDfA ℝ ∞ (e∘a.symm) (a x):=by
  have a3:CMDA (mH k) 𝓘(ℝ,Euc k) ∞ e (a.symm (a x)) :=
   contMDiffAt_extChartAt' (by
    have hm:x∈(chartAt (Half k) x).source:=mCh (Half k) x;rwa [a.left_inv b])
  have a2:CMDW 𝓘(ℝ,Euc k) (mH k) ∞ a.symm a.target (a x) :=dES x₀ (a x) (a.map_source b)
  exact (contMDiffWithinAt_iff_contDiffWithinAt.1 (a3.comp_contMDiffWithinAt (a x) a2)).contDiffAt (fSu (c.mem_nhds ⟨m,g⟩) d)
 have j:HasStrictFDerivAt (e∘a.symm) (s:Euc k→L[ℝ]Euc k) (a x):=by
  have hs:=(p.of_le (by norm_cast:(1:ℕ∞ω)≤∞)).hasStrictFDerivAt one_ne_zero
  rwa [(p.differentiableAt q27).hasFDerivAt.unique t] at hs
 have q:(e∘a.symm) '' (a.symm ≫ e).source∈nhds (e x):=by
  have h:(e∘a.symm) '' (a.symm ≫ e).source∈Filter.map (e∘a.symm) (nhds (a x)) :=Filter.image_mem_map f
  rwa [j.map_nhds_eq_of_equiv,fCp,a.left_inv b] at h
 exact (mH k).isInteriorPoint_iff.2 (mem_interior_iff_mem_nhds.2
  (fSu q (by rintro _ ⟨z,⟨_,n⟩,rfl⟩;exact e.map_source n)))
lemma q5a (d:q37 k W) {x₀:W} (j:x₀∈q43 k W) : ∃ b:Euc k,d.g x₀ b b=1∧∀ v:Fin k→ℝ,d.g x₀ b (q3n x₀ v)=0:=by
 let e:=q4c (d.g x₀) (d.symm x₀) (d.pos x₀);let:NACG (q4b k):=e.toNormedAddCommGroup
 let:InnerProductSpace ℝ (q4b k):=InnerProductSpace.ofCore e.toCore;let c:Euc k≃ₗ[ℝ]q4b k:=LinearEquiv.refl ℝ (Euc k)
 have:FiniteDimensional ℝ (q4b k):=Module.Finite.equiv c
 let S:Submodule ℝ (q4b k) :=
   LinearMap.range (c.toLinearMap.comp (q3n x₀).toLinearMap)
 have p:Module.finrank ℝ S=k:=by
   have m:Injective (c.toLinearMap.comp (q3n x₀).toLinearMap) :=c.injective.comp j;rw [LinearMap.finrank_range_of_inj m,Module.finrank_fin_fun]
 have l:Module.finrank ℝ (Sᗮ : Submodule ℝ (q4b k))=1:=by
   have t:=Submodule.finrank_add_finrank_orthogonal S;have s:Module.finrank ℝ (q4b k)=k+1:=by
    rw [← c.finrank_eq,fEF]
   omega
 have:Nontrivial (Sᗮ : Submodule ℝ (q4b k)) :=Module.nontrivial_of_finrank_pos (l▸zero_lt_one);obtain ⟨u,q⟩:=exists_ne (0:(Sᗮ : Submodule ℝ (q4b k)))
 let a:Euc k:=c.symm u.1;have n:a≠0:=fun h=>q (sEx h);have f:0<d.g x₀ a a:=d.pos x₀ a n;let b:Euc k:=(Real.sqrt (d.g x₀ a a))⁻¹ • a
 refine ⟨b, ?_,fun v => ?_⟩
 · change d.g x₀ ((Real.sqrt (d.g x₀ a a))⁻¹ • a)
    ((Real.sqrt (d.g x₀ a a))⁻¹ • a)=1
   rw [mSm,mSm,rSA,sEM,sEM,← mul_assoc,← mul_inv,Real.mul_self_sqrt f.le,inv_mul_cancel₀ f.ne']
 · change d.g x₀ ((Real.sqrt (d.g x₀ a a))⁻¹ • a) (q3n x₀ v)=0;rw [mSm,rSA,sEM,d.symm x₀ a (q3n x₀ v)]
   have r:d.g x₀ (q3n x₀ v) a=0:=u.2 (c (q3n x₀ v)) ⟨v,rfl⟩;rw [r,mZe]
lemma q5b (f:CMD ((tM k).prod (mH k)) (mH k) ∞ (fun p:Trs k×W=>p.1•p.2))
   {c:Trs k→W} (n:IBI k c) (b:∀ g h:Trs k,g•c h=c (g*h))
   (s:q37 k W) (g:Trs k) :
   ∃ a:Euc k,0<a.ofLp 0∧s.g (c g) a a=1 ∧ ∀ v:Fin k→ℝ,s.g (c g) a (q3n (c g) v)=0:=by
 have ⟨hreg,_,hrg⟩:=q47 f n b g;obtain ⟨a,d,e⟩:=q5a s hreg;have j:a.ofLp 0≠0:=fun t=>by
   have:a∈(LinearMap.range (q3n (k:=k) (c g)).toLinearMap:Set (Euc k)):=by rw [hrg];exact t
   obtain ⟨v,x⟩:=this;have m:q3n (c g) v=a:=x;have l:=e v;rw [m,d] at l;norm_num at l
 rcases lt_or_gt_of_ne j with q | r
 · refine ⟨-a,by simp [q],by simpa using d,fun v=>by simpa using e v⟩
 · exact ⟨a,r,d,e⟩
lemma q5c (ah:CMD ((tM k).prod (mH k)) (mH k) ∞ (fun p:Trs k×W=>p.1•p.2))
   {ι : Trs k→W} (au:IBI k ι) (ab:∀ g h:Trs k,g•ι h=ι (g*h))
   (gm:q37 k W) :
   ∃ (x:ℝ) (γ : ℝ→W) (al:ℝ→Euc k),q4v ι gm x γ al:=by
 have ⟨hreg,_,_⟩:=q47 ah au ab 1;obtain ⟨n,e,a5,a4⟩:=q5b ah au ab gm 1;let x₀:=ι 1;let a2:=ecH k x₀;let b:=a2 x₀;have c:b∈rgH k :=eTR x₀ (mET x₀)
 obtain ⟨r,M,K, ξ,hr,ad,ae,a9,m,aj,aa,_⟩ :=q4z ah gm hreg n a5 a4
 have ap:ContinuousWithinAt (fun z=>(ξ z).ofLp 0) (cBl b r∩rgH k) b :=(EuclideanSpace.proj 0).continuous.continuousAt.comp_continuousWithinAt
     (m.continuousOn.continuousWithinAt ⟨mCS hr.le,c⟩)
 obtain ⟨δ,az,b3⟩:=Metric.continuousWithinAt_iff.1 ap (n.ofLp 0/2) (hPs e);let r':ℝ:=min r (δ/2);have av:0<r':=lt_min hr (hPs az)
 have a:cBl b r'∩rgH k ⊆cBl b r∩rgH k :=fun z hz=>⟨cSC (mLL _ _) hz.1,hz.2⟩
 have a3:∀ z∈cBl b r'∩rgH k,
     n.ofLp 0/2≤(ξ z).ofLp 0:=fun z hz=>by
   have hd:dist z b<δ:=lLL (Metric.mem_closedBall.1 hz.1) ((mLR _ _).trans_lt (hLS az));have:=b3 (a hz) hd;rw [a9,rDE,abs_lt] at this;linarith
 let a7:Euc k→Euc k:=fun z=>ξ (q50 k z);have ac:LipschitzOnWith K a7 (cBl b r'):=by
   have hl:=(m.mono a).comp (q53 k).lipschitzOnWith (s:=cBl b r') (fun z hz=>q54 c hz);rwa [mOn] at hl
 let M':NNReal:=M+1;have a1:(0:ℝ)<(M':ℝ):=by dsimp [M'];positivity
 let x:ℝ:=r'/(M':ℝ);have a0:0<x:=dPs av a1
 have b4:IsPicardLindelof (fun _:ℝ=>a7) (⟨0,le_rfl,a0.le⟩:Icc (0:ℝ) x) b ⟨r',av.le⟩ 0 M' K :=
   {
     lipschitzOnWith:=fun _ _=>ac
     continuousOn:=fun _ _=>cOC
     norm_le:=fun _ _ z hz =>(aj _ (a (q54 c hz))).trans
       (by dsimp [M'];linarith)
     mul_max_le:=by
      simp only [sZe,max_eq_left a0.le,NNReal.coe_zero];dsimp [x];rw [mul_div_cancel₀ _ a1.ne'];exact le_rfl }
 obtain ⟨z,ag,aw⟩:=b4.exists_eq_forall_mem_Icc_hasDerivWithinAt₀;have ay:ContinuousOn z (Icc 0 x):=fun t d=>(aw t d).continuousWithinAt
 obtain ⟨η,b0,ak⟩:=Metric.continuousWithinAt_iff.1 (ay 0 ⟨le_rfl,a0.le⟩) r' av;let j:ℝ:=min x (η/2);have ar:0<j:=lt_min a0 (hPs b0)
 have q:∀ t∈Icc (0:ℝ) j,z t∈cBl b r':=fun t d=>by
   have hd:dist t 0<η:=by
     rw [rDE,sZe,aON d.1];exact lLL d.2 ((mLR _ _).trans_lt (hLS b0))
   have:=ak ⟨d.1,d.2.trans (mLL _ _)⟩ hd;rw [ag] at this;exact bSC this
 have a6:b.ofLp 0=0:=by
   have hb:x₀∈(mH k).boundary W:=by rw [← au.2.2.1];exact ⟨1,rfl⟩
   have hf:b∈frontier (rgH k):=hb;rwa [q2b] at hf
 have a8:∀ t∈Ioc (0:ℝ) j,0<(z t).ofLp 0:=fun t d=>by
   have b2:∀ s∈Icc (0:ℝ) t,
      HasDerivWithinAt (fun u=>-(z u).ofLp 0) (-(a7 (z s)).ofLp 0) (Icc 0 t) s:=fun s l=>by
     have hd:=(aw s ⟨l.1,l.2.trans (d.2.trans (mLL _ _))⟩).mono (iSR2 (d.2.trans (mLL _ _)))
     exact ((EuclideanSpace.proj (𝕜 := ℝ) (0:Fin (k+1))).hasFDerivAt.comp_hasDerivWithinAt s hd).neg
   have b5:∀ s∈Ioo (0:ℝ) t,-(a7 (z s)).ofLp 0 ≤ -(n.ofLp 0/2):=fun s l =>neg_le_neg (a3 _ (q54 c (q s ⟨l.1.le,l.2.le.trans d.2⟩)))
   let f0:ℝ→ℝ:=fun u=>(z u).ofLp 0
   have ao:∀ s∈Icc (0:ℝ) t,HasDerivWithinAt f0 ((a7 (z s)).ofLp 0) (Icc 0 t) s :=
     fun s l=>by
      have h:=(b2 s l).neg;rw [neg_neg] at h;exact h.congr (fun _ _=>(neg_neg _).symm) (neg_neg _).symm
   have ai:∀ s∈Ioo 0 t,HDA f0 ((a7 (z s)).ofLp 0) s :=fun s l=>(ao s ⟨l.1.le,l.2.le⟩).hasDerivAt (Icc_mem_nhds l.1 l.2)
   have am:=Convex.mul_sub_le_image_sub_of_le_deriv (cvI 0 t) (f:=f0) (C:=n.ofLp 0/2) (fun s l=>(ao s l).continuousWithinAt)
     (fun s l=>(ai s (by rwa [interior_Icc] at l)).differentiableAt.differentiableWithinAt) (fun s l=>by
        have as:s∈Ioo 0 t:=by rwa [interior_Icc] at l
        rw [(ai s as).deriv];exact a3 _ (q54 c (q s ⟨as.1.le,as.2.le.trans d.2⟩)))
     0 (left_mem_Icc.2 d.1.le) t (right_mem_Icc.2 d.1.le) d.1.le
   dsimp only [f0] at am;rw [ag,a6] at am;nlinarith [mPs d.1 (hPs e)]
 have y:∀ t∈Icc (0:ℝ) j,
     z t∈cBl b r'∩rgH k:=fun t d=>by
   refine ⟨q t d, ?_⟩;rcases eq_or_lt_of_le d.1 with rfl | hp
   · rw [ag];exact c
   · rw [q28];exact (a8 t ⟨hp,d.2⟩).le
 have ax:∀ t∈Ico (0:ℝ) j,HasDerivWithinAt z (ξ (z t)) (Ico 0 j) t:=fun t d=>by
   have hd:=(aw t ⟨d.1,d.2.le.trans (mLL _ _)⟩).mono (fun s (l:s∈Ico 0 j)=>⟨l.1,l.2.le.trans (mLL _ _)⟩);simpa [a7,q52 (y t ⟨d.1,d.2.le⟩).2] using hd
 have af:=q58 (x₀:=x₀) (I:=Ico (0:ℝ) j) (z:=z) (z':=fun t=>ξ (z t)) (fun t d=>ad (a (y t ⟨d.1,d.2.le⟩))) ax ((m.mono a).continuousOn.comp
     (ay.mono fun s l=>⟨l.1,l.2.le.trans (mLL _ _)⟩) (fun s l=>y s ⟨l.1,l.2.le⟩))
 let γ : ℝ→W:=fun t=>a2.symm (z t);let al:ℝ→Euc k:=fun t=>tcH k x₀ (γ t) (γ t) (ξ (z t));have an : γ 0=x₀:=by dsimp [γ];rw [ag,a2.left_inv (mES x₀)]
 have aq:al 0=n:=by
   change tcH k x₀ (γ 0) (γ 0) (ξ (z 0))=n;rw [an,ag,a9,tCS (mES x₀)]
 refine ⟨j, γ,al,ar,an,by
   rw [aq];exact e,fun t d => ?_,
   af.1,af.2,fun t d => ?_,fun t d => ?_⟩
 · have hK:=a (y t ⟨d.1.le,d.2.le⟩);have b1:=ad hK
   refine ⟨q59 (a2.map_target b1)
     (by rw [a2.right_inv b1];exact a8 t ⟨d.1,d.2.le⟩),ae _ hK⟩
 · exact (aa _ (a (y t ⟨d.1,d.2.le⟩))).1
 · exact (aa _ (a (y t ⟨d.1,d.2.le⟩))).2
lemma q5d [T2Space W] (n:CMD ((tM k).prod (mH k)) (mH k) ∞ (fun p:Trs k×W=>p.1•p.2))
  {f:Trs k→W} (a5:IBI k f) (x:∀ g h:Trs k,g•f h=f (g*h))
  (q:q37 k W)
  {z y:ℝ} {l m:ℝ→W} {c b:ℝ→Euc k} (d:q4v f q z l c) (e:q4v f q y m b) :
  ∀ t∈Ico 0 (min z y),l t=m t∧c t=b t:=by
 have ⟨hreg,_,_⟩:=q47 n a5 x 1;have a3:c 0=b 0:=by
  have a7:q.g (f 1) (c 0) (c 0)=1:=by
    rw [← d.init];exact d.unit 0 ⟨le_rfl,d.hT⟩
  have a2:∀ v,q.g (f 1) (c 0) (q3n (f 1) v)=0:=fun v=>by
    rw [← d.init];exact d.orth 0 ⟨le_rfl,d.hT⟩ v
  have a6:q.g (f 1) (b 0) (b 0)=1:=by
    rw [← e.init];exact e.unit 0 ⟨le_rfl,e.hT⟩
  have a1:∀ v,q.g (f 1) (b 0) (q3n (f 1) v)=0:=fun v=>by
    rw [← e.init];exact e.orth 0 ⟨le_rfl,e.hT⟩ v
  obtain ⟨r,_,_, ξ,hr,_,_,j,_,_,_,a4⟩ :=q4z n q hreg (c 0) a7 a2;let a:=ecH k (f 1)
  have s:a (f 1)∈cBl (a (f 1)) r∩rgH k :=⟨mCS hr.le,eTR (f 1) (mET (f 1))⟩
  have a0:∀ u,tcH k (f 1) (a.symm (a (f 1)))
     (a.symm (a (f 1))) u=u:=fun u=>by
    rw [a.left_inv (mES (f 1))];exact tCS (mES (f 1))
  rcases a4 (a (f 1)) s (b 0)
    (by let Du:=tcH k (f 1) (a.symm (a (f 1))) (a.symm (a (f 1))) (b 0);change q.g (a.symm (a (f 1))) Du Du=1;dsimp only [Du];rw [a0,a.left_inv (mES _)];exact a6) (fun v=>by rw [a0,a.left_inv (mES _)];exact a1 v) with heq | hneg
  · rw [j] at heq;exact heq.symm
  · rw [j] at hneg;have:=d.inward;have:=e.inward;have a8:(b 0).ofLp 0 = -(c 0).ofLp 0:=by rw [hneg];rfl
    linarith
 intro t ht
 exact q57 n q (d.toSeg hreg le_rfl ht.1 (ht.2.trans_le (mLL _ _))) (e.toSeg hreg le_rfl ht.1 (ht.2.trans_le (mLR _ _)))
  (d.init.trans e.init.symm) a3 t ⟨ht.1,le_rfl⟩
lemma q5e [T2Space W] (l:CMD ((tM k).prod (mH k)) (mH k) ∞ (fun p:Trs k×W=>p.1•p.2))
   {ι : Trs k→W} (a3:IBI k ι) (n:∀ g h:Trs k,g•ι h=ι (g*h))
   {N:ℕ}
   {Φ : (x:W)→(TSH k x×(Fin N→ℝ))≃L[ℝ](Fin ((1+k)+N)→ℝ)} (ag:ISF k N Φ)
   (s:q37 k W) {T:ℝ} {γ : ℝ→W} {a4:ℝ→Euc k} (m:q4v ι s T γ a4) {a:ℝ} (d:a∈Ico 0 T) :
   γ a∈q44 k W:=by
 intro g f;have ⟨hreg0,_,_⟩:=q47 l a3 n 1;rcases eq_or_lt_of_le d.1 with rfl | e
 · rw [m.init,n,mOn] at f;exact a3.2.1.injective f
 · have y : γ a∈q43 k W:=(m.mem_int_reg a ⟨e,d.2⟩).2;let x:=γ a;let v:=a4 a;let L:Euc k→L[ℝ]Euc k:=q2x g x;have a0:s.g x (L v) (L v)=1:=by
    have:=s.inv g x v v;change s.g (g•x) (L v) (L v)=s.g x v v at this;rw [show g•x=x from f] at this;rw [this];exact m.unit a d
   have z:∀ w:Fin k→ℝ,s.g x (L v) (q3n x w)=0:=fun w=>by
    have hd:L (q3n x w)=q3n x w:=by
     have:=q3q l g x w;rwa [show g•x=x from f] at this
    rw [← hd];have:=s.inv g x v (q3n x w);change s.g (g•x) (L v) (L (q3n x w))=s.g x v (q3n x w) at this;rw [show g•x=x from f] at this
    rw [this];exact m.orth a d w
   obtain ⟨r,_,_, ξ,hr,_,_,t,_,_,_,ac⟩ :=q4z l s y v (m.unit a d) (m.orth a d);let q:=ecH k x
   have a5:q x∈cBl (q x) r∩rgH k :=⟨mCS hr.le,eTR x (mET x)⟩
   have aa:∀ u,tcH k x (q.symm (q x)) (q.symm (q x)) u=u :=
    fun u=>by
        rw [q.left_inv (mES x)];exact tCS (mES x)
   rcases ac (q x) a5 (L v)
    (by let Du:=tcH k x (q.symm (q x)) (q.symm (q x)) (L v);change s.g (q.symm (q x)) Du Du=1;dsimp only [Du];rw [aa,q.left_inv (mES x)];exact a0) (fun w=>by rw [aa,q.left_inv (mES x)];exact z w)
    with hpos | hneg
   ·
    rw [t] at hpos;have a2:=(m.toSeg hreg0 le_rfl e.le d.2).rev;have a7:=a2.smul l g
    have ad:=q57 l s a7 a2
     (by rw [sZe];exact f) (by
       rw [sZe];exact ((q2x g (γ a)).map_neg (a4 a)).trans (cAg Neg.neg hpos))
     a ⟨e.le,by linarith⟩
    have h0:g•γ 0=γ 0:=by simpa using ad.1
    rw [m.init,n,mOn] at h0;exact a3.2.1.injective h0
   ·
    rw [t] at hneg;exfalso;let b:Fin (k+1)→Euc k:=Fin.cases v (fun j=>q3n x (Pi.single j 1));have a1:LinearIndependent ℝ b:=by
     rw [fLI];intro c hc;rw [Fin.sum_univ_succ] at hc;have a8:c 0=0:=by
      have h:=cAg (fun u=>s.g x v u) hc;simp only [b,Fin.cases_zero,Fin.cases_succ,mAd,mSm,map_sum,mZr,sEM] at h;have af:s.g x v v=1:=m.unit a d
      have ae:∀ j:Fin k,s.g x v (q3n x (Pi.single j 1))=0 :=fun j=>m.orth a d _;simp only [af,ae,mOn,mZe,Finset.sum_const_zero,aZe] at h;exact h
     rw [a8,zSm,zAd] at hc;have a9:q3n x (∑ j:Fin k,c j.succ•Pi.single j 1)=0:=by
      rw [map_sum];simpa [b,map_smul] using hc
     have ab:=y (a9.trans (mZr _).symm);intro i;refine Fin.cases a8 (fun j => ?_) i;simpa [Pi.single_apply] using cFn ab j
    let B:Module.Basis (Fin (k+1)) ℝ (Euc k):=Module.Basis.mk a1 (by
     have:=Submodule.eq_top_of_finrank_eq (show Module.finrank ℝ (Submodule.span ℝ (range b)) =Module.finrank ℝ (Euc k) by
       rw [finrank_span_eq_card a1,Fintype.card_fin,fEF])
     exact this.ge)
    have ah:∀ i:Fin (k+1),L (B i)=(if i=0 then (-1:ℝ) else 1)•B i:=fun i=>by
     simp only [B,Module.Basis.mk_apply];refine Fin.cases (by simp [b,hneg]) (fun j => ?_) i
     rw [if_neg (Fin.succ_ne_zero j),oSm];dsimp [b];have:=q3q l g x (Pi.single j 1);rwa [show g•x=x from f] at this
    have a6:LinearMap.toMatrix B B L.toLinearMap =
      Matrix.diagonal (fun i:Fin (k+1)=>if i=0 then (-1:ℝ) else 1):=by
     ext i j
     rw [LinearMap.toMatrix_apply];change (B.repr (L (B j))) i=_;rw [ah j,mSm,Module.Basis.repr_self,Finsupp.smul_single,
      sEM,mOn,Matrix.diagonal_apply,Finsupp.single_apply,eq_comm]
     by_cases h1:i=j <;> simp [h1,Ne.symm]
    have ai:LinearMap.det L.toLinearMap = -1:=by
     rw [← LinearMap.det_toMatrix B,a6,Matrix.det_diagonal,Finset.prod_eq_single (0:Fin (k+1))
       (fun i _ hi=>if_neg hi) (fun hn=>(hn (fMu _)).elim),if_pos rfl]
    have aj:0<LinearMap.det L.toLinearMap:=q36 l ag x g f;linarith
lemma q5f [T2Space W] (aj:CMD ((tM k).prod (mH k)) (mH k) ∞ (fun p:Trs k×W=>p.1•p.2))
  {ι : Trs k→W} (bl:IBI k ι) (ae:∀ g h:Trs k,g•ι h=ι (g*h))
  {N:ℕ}
  {Φ : (x:W)→(TSH k x×(Fin N→ℝ))≃L[ℝ](Fin ((1+k)+N)→ℝ)} (e0:ISF k N Φ)
  (gm:q37 k W) {L:ℝ} {l:ℝ→W} {a1:ℝ→Euc k} (a6:q4v ι gm L l a1) {y:W} (ci:y∈(mH k).boundary W)
  (b9:Tendsto l (nhdsWithin L (Iio L)) (nhds y)):False:=by
 rw [← bl.2.2.1] at ci;obtain ⟨c,rfl⟩:=ci;have ⟨hreg,_,_⟩:=q47 aj bl ae c;have ⟨hreg1,_,_⟩:=q47 aj bl ae 1;obtain ⟨aa,a5,ax,aw⟩:=q5b aj bl ae gm c
 let e:=ι c;let b:=ecH k e;let a0:=b e;have av:a0.ofLp 0=0:=by
  have hb:e∈(mH k).boundary W:=by rw [← bl.2.2.1];exact ⟨c,rfl⟩
  have hf:a0∈frontier (rgH k):=hb;rwa [q2b] at hf
 obtain ⟨r,_,K, ξ,hr,_,_,bf,ad,_,_,as⟩ :=q4z aj gm hreg aa ax aw;let Kz:=cBl a0 r∩rgH k;have al:a0∈Kz :=⟨mCS hr.le,eTR e (mET e)⟩
 obtain ⟨η,c8,dv⟩:=Metric.continuousWithinAt_iff.1 ((EuclideanSpace.proj 0).continuous.continuousAt.comp_continuousWithinAt
    (ad.continuousOn.continuousWithinAt al))
  (aa.ofLp 0/2) (hPs a5)
 let r':=min r (η/2);have d2:0<r':=lt_min hr (hPs c8);let Kz':=cBl a0 r'∩rgH k;have ag:Kz'⊆Kz:=fun z hz =>⟨cSC (mLL _ _) hz.1,hz.2⟩
 have am:∀ z∈Kz',aa.ofLp 0/2≤(ξ z).ofLp 0:=fun z hz=>by
  have hd:dist z a0<η:=lLL (Metric.mem_closedBall.1 hz.1) ((mLR _ _).trans_lt (hLS c8))
  have h1:=dv (ag hz) hd;change dist ((ξ z).ofLp 0) ((ξ a0).ofLp 0)<_ at h1;rw [bf,rDE,abs_lt] at h1;linarith
 have dy:∀ᶠ t in nhdsWithin L (Iio L),l t∈b.source∧b (l t)∈Kz':=by
  have h1:=b9.eventually ((oES (I:=mH k) e).mem_nhds (mES e));have h2:=((cEA (I:=mH k) e).tendsto.comp b9).eventually (bMN a0 d2)
  filter_upwards [h1,h2] with t dc e2
  exact ⟨dc,bSC e2,eTR e (b.map_source dc)⟩
 obtain ⟨a9,cd,d3⟩:=Metric.mem_nhdsWithin_iff.1 dy;let δ:=min (L/2) (a9/2);have a7:0<δ:=lt_min (hPs a6.hT) (hPs cd)
 have a3:∀ t∈Ico (L - δ) L,l t∈b.source∧b (l t)∈Kz':=fun t ht =>
  d3 ⟨by
            rw [mBl,rDE,abs_of_neg (sub_neg.2 ht.2)];have:=mLR (L/2) (a9/2);linarith [ht.1],ht.2⟩
 let ak:ℝ→Euc k:=fun t=>tcH k (l t) e (l t) (a1 t);have b0:∀ t∈Ico (L - δ) L,ak t=ξ (b (l t))∨ak t = -ξ (b (l t)):=fun t ht=>by
  have ⟨hts,htK⟩:=a3 t ht;have d8:t∈Ico 0 L:=⟨by linarith [ht.1,mLL (L/2) (a9/2)],ht.2⟩
  have dj:tcH k e (b.symm (b (l t))) (b.symm (b (l t))) (ak t)=a1 t:=by
    rw [b.left_inv hts];exact (tCC ⟨⟨mES _,hts⟩,mES _⟩).trans (tCS (mES _))
  exact as (b (l t)) (ag htK) (ak t)
    (by let Du:=tcH k e (b.symm (b (l t))) (b.symm (b (l t))) (ak t);change gm.g (b.symm (b (l t))) Du Du=1;dsimp only [Du];rw [dj,b.left_inv hts];exact a6.unit t d8) (fun v=>by rw [dj,b.left_inv hts];exact a6.orth t d8 v)
 have bb:ContinuousOn ak (Ico (L - δ) L):=by
  let an:=trivializationAt (Euc k) (TSH k ) e
  exact continuous_snd.comp_continuousOn (an.continuousOn.comp
      (a6.cont_bundle.mono fun t ht=>⟨by linarith [ht.1,mLL (L/2) (a9/2)],ht.2⟩)
      fun t ht=>by
        have:=(a3 t ht).1;rw [eSr] at this;exact this)
 have ba:ContinuousOn (fun t=>ξ (b (l t))) (Ico (L - δ) L) :=(ad.mono ag).continuousOn.comp ((cEO (I:=mH k) _).comp
      ((fCP (Euc k) (TSH k)).comp_continuousOn
        (a6.cont_bundle.mono fun t ht=>⟨by linarith [ht.1,mLL (L/2) (a9/2)],ht.2⟩))
      fun t ht=>(a3 t ht).1)
    fun t ht=>(a3 t ht).2
 have cf:∀ t∈Ico (L - δ) L, ξ (b (l t))≠0:=fun t ht h0=>by
  have:=am _ (a3 t ht).2;rw [h0] at this;simp at this;linarith
 let Spos:Set ℝ:={t∈Ico (L - δ) L | ak t=ξ (b (l t))};let Sneg:Set ℝ:={t∈Ico (L - δ) L | ak t = -ξ (b (l t))}
 have ct:(∀ t∈Ico (L - δ) L,ak t=ξ (b (l t))) ∨(∀ t∈Ico (L - δ) L,ak t = -ξ (b (l t))):=by
  by_contra bs;push Not at bs;obtain ⟨⟨c1,ay,cn⟩,⟨bu,b4,cy⟩⟩:=bs;have c5:c1∈Sneg:=⟨ay,(b0 c1 ay).resolve_left cn⟩
  have ca:bu∈Spos:=⟨b4,(b0 bu b4).resolve_right cy⟩
  have bq:Disjoint Spos Sneg:=Set.disjoint_left.2 fun t hp hn =>
    cf t hp.1 (by
      have h : ξ (b (l t)) = -ξ (b (l t)):=hp.2.symm.trans hn.2
      refine PiLp.ext fun i => ?_;have hi:(ξ (b (l t))).ofLp i = -((ξ (b (l t))).ofLp i):=cAg (fun a:Euc k=>a.ofLp i) h;change (ξ (b (l t))).ofLp i=0;linarith)
  have dw:IsClosed ((Subtype.val:Ico (L - δ) L→ℝ) ⁻¹' Spos):=by
    convert isClosed_eq bb.domRestrict ba.domRestrict using 1;ext ⟨t,ht⟩;exact ⟨fun h=>h.2,fun h=>⟨ht,h⟩⟩
  have dz:IsClosed ((Subtype.val:Ico (L - δ) L→ℝ) ⁻¹' Sneg):=by
    convert isClosed_eq bb.domRestrict ba.domRestrict.neg using 1;ext ⟨t,ht⟩;exact ⟨fun h=>h.2,fun h=>⟨ht,h⟩⟩
  have dg:(Subtype.val:Ico (L - δ) L→ℝ) ⁻¹' Spos ∪(Subtype.val:Ico (L - δ) L→ℝ) ⁻¹' Sneg=univ:=by
    ext ⟨t,ht⟩;simp only [mem_union,mem_preimage,mem_univ,iff_true];exact (b0 t ht).imp (fun h=>⟨ht,h⟩) (fun h=>⟨ht,h⟩)
  have e7:IsOpen ((Subtype.val:Ico (L - δ) L→ℝ) ⁻¹' Spos):=by
    rw [← isClosed_compl_iff];convert dz using 1;ext ⟨t,ht⟩;simp only [mem_compl_iff,mem_preimage]
    exact ⟨fun h=>(show ⟨t,ht⟩∈Subtype.val ⁻¹' Spos∪Subtype.val ⁻¹' Sneg from dg.symm▸mem_univ _).resolve_left h,
      fun h hp=>Set.disjoint_left.1 bq hp h⟩
  have dx:PreconnectedSpace ↥(Ico (L - δ) L) :=Subtype.preconnectedSpace isPreconnected_Ico;rcases isClopen_iff.1 ⟨dw,e7⟩ with dh | cw
  · exact Set.eq_empty_iff_forall_notMem.1 dh ⟨bu,b4⟩ ca
  · have:(⟨c1,ay⟩:Ico (L - δ) L)∈Subtype.val ⁻¹' Spos:=cw.symm▸mem_univ _;exact Set.disjoint_left.1 bq this c5
 have c9:∀ t∈Ico (L - δ) L,HasDerivWithinAt (b∘l) (ak t) (Ico (L - δ) L) t:=by
  intro t ht
  have di:=a6.toSeg hreg1 (by linarith [mLL (L/2) (a9/2)]:0≤L - δ)
    (by linarith [ht.1,ht.2]:L - δ≤(t+L)/2) (by linarith [ht.2])
  have hd:=di.chart_deriv ⟨ht.1,by linarith [ht.2]⟩ (a3 t ht).1
  exact hd.mono_of_mem_nhdsWithin (fSu
    (iMN _ (Iic_mem_nhds (by linarith [ht.2]:t<(t+L)/2)))
    fun s n=>⟨n.1.1,n.2⟩)
 rcases ct with bh | ah
 ·
  have cb:L - δ∈Ico (L - δ) L:=⟨le_rfl,by linarith⟩
  have cm:∀ t∈Ioo (L - δ) L,(b (l (L - δ))).ofLp 0+(aa.ofLp 0/2)*(t - (L - δ))≤(b (l t)).ofLp 0:=by
    intro t ht
    have hf:∀ s∈Icc (L - δ) t,HasDerivWithinAt (fun u=>-(b (l u)).ofLp 0) (-(ξ (b (l s))).ofLp 0)
          (Icc (L - δ) t) s:=fun s n=>by
      have db:s∈Ico (L - δ) L:=⟨n.1,n.2.trans_lt ht.2⟩;have hd:=(c9 s db).mono fun u (hu:u∈Icc (L - δ) t)=>⟨hu.1,hu.2.trans_lt ht.2⟩
      rw [bh s db] at hd;exact ((EuclideanSpace.proj (𝕜 := ℝ) (0:Fin (k+1))).hasFDerivAt.comp_hasDerivWithinAt s hd).neg
    let f0:ℝ→ℝ:=fun u=>(b (l u)).ofLp 0
    have dm:∀ s∈Icc (L - δ) t,HasDerivWithinAt f0 ((ξ (b (l s))).ofLp 0) (Icc (L - δ) t) s :=
      fun s n=>by
        have h:=(hf s n).neg;rw [neg_neg] at h;exact h.congr (fun _ _=>(neg_neg _).symm) (neg_neg _).symm
    have c2:∀ s∈Ioo (L - δ) t,HDA f0 ((ξ (b (l s))).ofLp 0) s :=fun s n=>(dm s ⟨n.1.le,n.2.le⟩).hasDerivAt (Icc_mem_nhds n.1 n.2)
    have bt:=Convex.mul_sub_le_image_sub_of_le_deriv (cvI (L - δ) t) (f:=f0) (C:=aa.ofLp 0/2) (fun s n=>(dm s n).continuousWithinAt)
      (fun s n=>(c2 s (by rwa [interior_Icc] at n)).differentiableAt.differentiableWithinAt) (fun s n=>by
                    have d1:s∈Ioo (L - δ) t:=by rwa [interior_Icc] at n
                    rw [(c2 s d1).deriv];exact am _ (a3 s ⟨d1.1.le,d1.2.trans ht.2⟩).2)
      (L - δ) (left_mem_Icc.2 ht.1.le) t (right_mem_Icc.2 ht.1.le) ht.1.le
    dsimp only [f0] at bt;linarith
  have eb:0≤(b (l (L - δ))).ofLp 0:=by
    have:=(a3 (L - δ) cb).2.2;exact (q28 k).subset this
  have cp:Tendsto (fun t=>(b (l t)).ofLp 0) (nhdsWithin L (Iio L)) (nhds 0):=by
    rw [← av];exact ((EuclideanSpace.proj 0).continuous.continuousAt.tendsto.comp ((cEA (I:=mH k) e).tendsto.comp b9))
  have dn:∀ᶠ t in nhdsWithin L (Iio L),(aa.ofLp 0/2)*(δ/2)≤(b (l t)).ofLp 0:=by
    filter_upwards [Ioo_mem_nhdsLT (by linarith:L - δ/2<L)] with t ht
    have:=cm t ⟨by linarith [ht.1],ht.2⟩
    nlinarith [a5,ht.1]
  have e9:=ge_of_tendsto cp dn;nlinarith [mPs (hPs a5) (hPs a7)]
 ·
  let w:ℝ→Euc k:=fun s=>if s=0 then a0 else b (l (L - s))
  have az:∀ s∈Icc (0:ℝ) δ,w s∈Kz':=fun s n=>by
    by_cases b5:s=0
    · dsimp only [w];rw [if_pos b5];exact ⟨mCS d2.le,al.2⟩
    · have bg:0<s:=lt_of_le_of_ne n.1 (Ne.symm b5);simpa [w,b5] using (a3 (L - s) ⟨by linarith [n.2],by linarith⟩).2
  have ap:ContinuousOn w (Icc 0 δ):=by
    intro s n;by_cases b5:s=0
    · subst b5
      have cc:Tendsto (fun u=>b (l (L - u))) (nhdsWithin 0 (Ioi 0)) (nhds a0) :=((cEA (I:=mH k) e).tendsto.comp b9).comp (tendsto_nhdsWithin_iff.2
            ⟨by
                have cb:Tendsto (fun u:ℝ=>L - u) (nhds 0) (nhds (L - 0)) :=(continuous_const.sub cId).continuousAt.tendsto
                rw [sZe] at cb;exact cb.mono_left nhL,
             fSu sMN fun u (hu:0<u)=>by
               change L - u<L;linarith⟩)
      rw [Metric.continuousWithinAt_iff];intro ε bk;obtain ⟨η,c8,hb⟩:=Metric.mem_nhdsWithin_iff.1 (cc.eventually (bMN a0 bk))
      refine ⟨η,c8,fun u hu bp => ?_⟩;by_cases cq:u=0
      · simp [cq,bk]
      · dsimp only [w];rw [if_neg cq,if_pos rfl];exact hb ⟨bp,lt_of_le_of_ne hu.1 (Ne.symm cq)⟩
    · have bg:0<s:=lt_of_le_of_ne n.1 (Ne.symm b5);have c7:L - s∈Ico (L - δ) L:=⟨by linarith [n.2],by linarith⟩
      have hc:=(c9 (L - s) c7).continuousWithinAt.comp (g:=b∘l) (f:=fun u:ℝ=>L - u) (continuous_const.sub cId).continuousWithinAt
        (s:=Ioc 0 δ) (fun u hu=>⟨by linarith [hu.2],by linarith [hu.1]⟩)
      exact (hc.congr (fun u hu=>by simp [w,hu.1.ne']) (by simp [w,b5])).mono_of_mem_nhdsWithin
        (fSu (iMN _ (Ioi_mem_nhds bg)) fun u hu=>⟨hu.2,hu.1.2⟩)
  have bm:∀ s∈Ioo (0:ℝ) δ,HasDerivWithinAt w (ξ (w s)) (Ici s) s:=fun s n=>by
    have c7:L - s∈Ico (L - δ) L:=⟨by linarith [n.2],by linarith [n.1]⟩
    have hd:=c9 (L - s) c7;rw [ah (L - s) c7] at hd;have df:HasDerivWithinAt (fun u:ℝ=>L - u) (-1:ℝ) (Ioc 0 δ) s:=by
      simpa using ((hDI s).const_sub L).hasDerivWithinAt
    have b3:=hd.scomp s df (fun u hu=>⟨by linarith [hu.2],by linarith [hu.1]⟩)
    simp only [neg_smul,oSm,neg_neg] at b3;rw [show ξ (b (l (L - s)))=ξ (w s) by dsimp only [w];rw [if_neg n.1.ne']] at b3
    exact (b3.congr (fun u hu=>by change w u=b (l (L - u));exact if_neg hu.1.ne')
      (by change w s=b (l (L - s));exact if_neg n.1.ne')).mono_of_mem_nhdsWithin (Ioc_mem_nhdsGE_of_mem ⟨n.1,n.2⟩)
  have b7:∀ s∈Ico (0:ℝ) δ,HasDerivWithinAt w (ξ (w s)) (Ici s) s:=fun s n=>by
    rcases eq_or_lt_of_le n.1 with rfl | d0
    ·
      have b8:∀ u∈Ioo (0:ℝ) δ,HDA w (ξ (w u)) u:=fun u hu=>by
        have d5:L - u∈Ico (L - δ) L:=⟨by linarith [hu.2],by linarith [hu.1]⟩
        have hd:=(c9 (L - u) d5).hasDerivAt (Ico_mem_nhds (by linarith [hu.2]) (by linarith [hu.1]))
        rw [ah (L - u) d5] at hd;have hc:=hd.scomp u ((hDI u).const_sub L);simp only [neg_smul,oSm,neg_neg] at hc
        rw [show ξ (b (l (L - u)))=ξ (w u) by dsimp only [w];rw [if_neg hu.1.ne']] at hc
        exact hc.congr_of_eventuallyEq (fSu (Ioo_mem_nhds hu.1 hu.2) fun q hq =>show w q=b (l (L - q)) from if_neg hq.1.ne')
      have bx:Tendsto (fun u=>ξ (w u)) (nhdsWithin 0 (Ioi 0)) (nhds (ξ (w 0))) :=
        ((ad.mono ag).continuousOn.continuousWithinAt (az 0 ⟨le_rfl,a7.le⟩)).tendsto.comp (tendsto_nhdsWithin_iff.2
            ⟨((ap 0 ⟨le_rfl,a7.le⟩).tendsto.mono_left (nhdsWithin_le_iff.2 (fSu (Ioo_mem_nhdsGT a7) fun u hu=>⟨hu.1.le,hu.2.le⟩))),
             fSu (Ioo_mem_nhdsGT a7) fun u hu=>az u ⟨hu.1.le,hu.2.le⟩⟩)
      rw [hasDerivWithinAt_iff_tendsto];refine Metric.tendsto_nhdsWithin_nhds.2 fun ε bk => ?_
      obtain ⟨bw,c3,c0⟩:=Metric.mem_nhdsWithin_iff.1 (bx.eventually (bMN (ξ (w 0)) (hPs bk)));refine ⟨min δ bw,lt_min a7 c3,fun u hu bp => ?_⟩
      have cr:0≤u:=hu;rcases eq_or_lt_of_le cr with rfl | au
      · simp [bk]
      · have ai:u<δ:=by
          rw [rDE,sZe,aOP au] at bp;exact lTL bp (mLL _ _)
        have bn:u<bw:=by
          rw [rDE,sZe,aOP au] at bp;exact lTL bp (mLR _ _)
        let ar:ℝ→Euc k:=fun q=>w q - q•ξ (w 0);have dk:ContinuousOn ar (Icc 0 u) :=(ap.mono (iSR2 ai.le)).sub (continuousOn_id.smul cOC)
        have e8:∀ q∈Ioo 0 u,HasDerivWithinAt ar (ξ (w q) - ξ (w 0)) (Ioo 0 u) q :=fun q hq=>((b8 q ⟨hq.1,hq.2.trans ai⟩).sub
            (by simpa using (hDI q).smul_const (ξ (w 0)))).hasDerivWithinAt
        have cx:∀ q∈Ioo 0 u, ‖ξ (w q) - ξ (w 0)‖ ≤ ε/2:=fun q hq=>by
          rw [← dED];exact (c0 ⟨by
                     rw [mBl,rDE,sZe,aOP hq.1];linarith [hq.2],hq.1⟩).le
        have bt : ‖w u - u•ξ (w 0) - w 0‖ ≤ ε/2*u:=by
          have c6:∀ d∈Ioo (0:ℝ) u, ‖ar u - ar d‖ ≤ ε/2*(u - d):=fun d hd=>by
            have h:=nHD (fun q (hq:q∈Icc d u)=>((b8 q ⟨lTL hd.1 hq.1,lLL hq.2 ai⟩).sub
                (by simpa using (hDI q).smul_const (ξ (w 0)))).hasDerivWithinAt)
              (C:=ε/2) (fun q (hq:q∈Icc d u)=>by
                by_cases d7:q=u
                · rw [d7,← dED];exact (c0 ⟨by
                      rw [mBl,rDE,sZe,aOP au];exact bn,au⟩).le
                · exact cx q ⟨lTL hd.1 hq.1,lt_of_le_of_ne hq.2 d7⟩)
              (cvI d u) (left_mem_Icc.2 hd.2.le) (right_mem_Icc.2 hd.2.le)
            simpa [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.2 hd.2.le)] using h
          have:(nhdsWithin (0:ℝ) (Ioo 0 u)).NeBot :=
            mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ioo au.ne];exact ⟨le_rfl,au.le⟩)
          have hl:Tendsto (fun d => ‖ar u - ar d‖) (nhdsWithin 0 (Ioo 0 u)) (nhds ‖ar u - ar 0‖) :=
            (continuous_const.sub cId).norm.continuousAt.tendsto.comp ((dk 0 ⟨le_rfl,au.le⟩).mono Ioo_subset_Icc_self).tendsto
          have hr:Tendsto (fun d=>ε/2*(u - d)) (nhdsWithin 0 (Ioo 0 u)) (nhds (ε/2*(u - 0))) :=
            ((continuous_const.mul (continuous_const.sub cId)).continuousAt.tendsto).mono_left nhL
          have dr:=le_of_tendsto_of_tendsto hl hr (fSu sMN c6);simpa only [ar,zSm,sZe] using dr
        rw [dist_zero_right,sZe,show w u - w 0 - u•ξ (w 0)=w u - u•ξ (w 0) - w 0 by abel,
          Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 (nNn _)) (nNn _)),
          Real.norm_of_nonneg au.le]
        calc u⁻¹ * ‖w u - u•ξ (w 0) - w 0‖ ≤ u⁻¹ * (ε/2*u) :=
              mLN bt (inv_nonneg.2 au.le)
          _=ε/2:=by field_simp
          _<ε:=hLS bk
    · exact bm s ⟨d0,n.2⟩
  have a4:=(a6.toSeg hreg1 le_rfl a7.le (by linarith [mLL (L/2) (a9/2)])).smul aj c
  have m:c•l 0=e:=by rw [a6.init,ae,mOn]
  have b2:(q2x c (l 0) (a1 0):Euc k)=aa:=by
    have cg:tcH k e (b.symm a0) (b.symm a0) (q2x c (l 0) (a1 0))=q2x c (l 0) (a1 0):=by
      rw [b.left_inv (mES e)];exact tCS (I:=mH k) (mES e)
    have ch:=as a0 al (q2x c (l 0) (a1 0))
      (by
          let Du:=tcH k e (b.symm a0) (b.symm a0) (q2x c (l 0) (a1 0));change gm.g (b.symm a0) Du Du=1;dsimp only [Du];rw [cg,b.left_inv (mES e),← m]
          exact a4.unit 0 ⟨le_rfl,a7.le⟩)
      (fun v=>by
                   rw [cg,b.left_inv (mES e),← m];exact a4.orth 0 ⟨le_rfl,a7.le⟩ v)
    rw [bf] at ch;refine ch.resolve_right fun d6 => ?_
    have dp:=a4.chart_deriv (x₀:=e) ⟨le_rfl,a7.le⟩
      (by rw [m];exact mES e)
    have cv:tcH k (c•l 0) e (c•l 0) (q2x c (l 0) (a1 0)) = -aa:=by
      have he:tcH k (c•l 0) e (c•l 0) =
          tcH k e e e:=by rw [m]
      rw [he,← d6];exact tCS (I:=mH k) (mES e)
    rw [cv] at dp
    have d9:HasDerivWithinAt (fun s=>(b (c•l s)).ofLp 0) (-aa.ofLp 0) (Icc 0 δ) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin (k+1))).hasFDerivAt.comp_hasDerivWithinAt 0 dp
    have cu:∀ᶠ s in nhdsWithin (0:ℝ) (Icc 0 δ),c•l s∈b.source :=(a4.continuousOn 0 ⟨le_rfl,a7.le⟩).tendsto.eventually
        ((oES (I:=mH k) e).mem_nhds (by rw [m];exact mES e))
    have b6:∀ᶠ s in nhdsWithin (0:ℝ) (Ioo 0 δ),0≤s⁻¹ * ((b (c•l s)).ofLp 0 - (b (c•l 0)).ofLp 0):=by
      filter_upwards [cu.filter_mono (nhdsWithin_mono 0 Ioo_subset_Icc_self),
        sMN] with s n d0
      have e1:0≤(b (c•l s)).ofLp 0:=by
        have:=eTR e (b.map_source n);exact (q28 k).subset this
      rw [m,show (b e).ofLp 0=0 from av,sZe];exact mul_nonneg (inv_nonneg.2 d0.1.le) e1
    have:(nhdsWithin (0:ℝ) (Ioo 0 δ)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ioo a7.ne];exact ⟨le_rfl,a7.le⟩)
    have ds:=(hasDerivWithinAt_iff_tendsto_slope.1 (d9.mono Ioo_subset_Icc_self)).mono_left (nhdsWithin_mono 0 fun u hu=>⟨hu,hu.1.ne'⟩)
    have ea:0 ≤ -aa.ofLp 0:=ge_of_tendsto ds (by
      filter_upwards [b6] with s n;rw [slope_def_field,sZe,div_eq_inv_mul];exact n)
    linarith
  have aq:∃ a8∈Ioc (0:ℝ) δ,∀ s∈Icc 0 a8,c•l s∈b.source∧b (c•l s)∈Kz' ∧tcH k (c•l s) e (c•l s) (q2x c (l s) (a1 s)) = ξ (b (c•l s)):=by
    let an:=trivializationAt (Euc k) (TSH k) e
    let v2:ℝ→Euc k:=fun s =>
      tcH k (c•l s) e (c•l s) (q2x c (l s) (a1 s))
    have h1:∀ᶠ s in nhdsWithin (0:ℝ) (Icc 0 δ),c•l s∈b.source∧b (c•l s)∈Kz':=by
      have ha:=(a4.continuousOn 0 ⟨le_rfl,a7.le⟩).tendsto.eventually
        ((oES (I:=mH k) e).mem_nhds (by rw [m];exact mES e))
      have e3:ContinuousAt b (c•l 0):=by
        rw [m];exact cEA (I:=mH k) e
      have hb:=(e3.tendsto.comp (a4.continuousOn 0 ⟨le_rfl,a7.le⟩).tendsto).eventually
        (by
            change oBl a0 r'∈nhds (b (c•l 0));rw [m];exact bMN a0 d2)
      filter_upwards [ha,hb] with s de e6
      exact ⟨de,bSC e6,eTR e (b.map_source de)⟩
    have cz:v2 0=aa:=by
      have he:tcH k (c•l 0) e (c•l 0) =
          tcH k e e e:=by rw [m]
      dsimp only [v2];rw [he,← b2];exact tCS (I:=mH k) (mES e)
    have ce:ContinuousWithinAt (fun s=>(v2 s).ofLp 0) (Icc 0 δ) 0 :=(EuclideanSpace.proj 0).continuous.continuousAt.comp_continuousWithinAt
        (continuous_snd.continuousAt.comp_continuousWithinAt
          ((an.continuousOn.continuousAt (an.open_source.mem_nhds (by
            change c•l 0∈an.baseSet;rw [m];exact mem_baseSet_trivializationAt _ _ e))).comp_continuousWithinAt (a4.cont_bundle 0 ⟨le_rfl,a7.le⟩)))
    have bv:∀ᶠ s in nhdsWithin (0:ℝ) (Icc 0 δ),0<(v2 s).ofLp 0 :=
      ce.tendsto.eventually (Ioi_mem_nhds (by rw [cz];exact a5))
    obtain ⟨bz,be,co⟩:=Metric.mem_nhdsWithin_iff.1 (h1.and bv);let a8:=min δ (bz/2);refine ⟨a8,⟨lt_min a7 (hPs be),mLL _ _⟩,fun s n => ?_⟩
    have e5:dist s 0<bz:=by
      rw [rDE,sZe,aON n.1];exact lLL n.2 ((mLR _ _).trans_lt (hLS be))
    obtain ⟨⟨b1,d4⟩,du⟩:=co ⟨e5,n.1,n.2.trans (mLL _ _)⟩;refine ⟨b1,d4, ?_⟩;have cl:s∈Icc 0 δ:=⟨n.1,n.2.trans (mLL _ _)⟩
    have da:tcH k e (b.symm (b (c•l s))) (b.symm (b (c•l s))) (v2 s)=q2x c (l s) (a1 s):=by
      rw [b.left_inv b1];exact (tCC ⟨⟨mES _,b1⟩,mES _⟩).trans (tCS (mES _))
    rcases as (b (c•l s)) (ag d4) (v2 s)
      (by let Du:=tcH k e (b.symm (b (c•l s))) (b.symm (b (c•l s))) (v2 s);change gm.g (b.symm (b (c•l s))) Du Du=1;dsimp only [Du];rw [da,b.left_inv b1];exact a4.unit s cl) (fun v=>by rw [da,b.left_inv b1];exact a4.orth s cl v) with hp | hn
    · exact hp
    · exfalso;have ec:(v2 s).ofLp 0 = -(ξ (b (c•l s))).ofLp 0:=by rw [hn];rfl
      linarith [am _ d4,du]
  obtain ⟨a8,⟨af,a2⟩,ab⟩:=aq
  have dd:EqOn w (fun s=>b (c•l s)) (Icc 0 a8) :=ODE_solution_unique_of_mem_Icc_right (v:=fun _=>ξ) (s:=fun _=>Kz') (K:=K) (fun _ _=>ad.mono ag)
      (ap.mono (iSR2 a2)) (fun s n=>b7 s ⟨n.1,n.2.trans_le a2⟩)
      (fun s n=>az s ⟨n.1,n.2.le.trans a2⟩) ((cEO (I:=mH k) _).comp (a4.continuousOn.mono (iSR2 a2)) fun s n=>(ab s n).1)
      (fun s n=>by
        have hd:=a4.chart_deriv ⟨n.1,n.2.le.trans a2⟩ (ab s ⟨n.1,n.2.le⟩).1;rw [(ab s ⟨n.1,n.2.le⟩).2.2] at hd
        exact hd.mono_of_mem_nhdsWithin (fSu (Icc_mem_nhdsGE (n.2.trans_le a2)) fun u hu=>⟨n.1.trans hu.1,hu.2⟩))
      (fun s n=>(ab s ⟨n.1,n.2.le⟩).2.1) (by simp [w,m,a0])
  let j:=a8/2;have ao:0<j:=hPs af;have bj:j<δ:=by dsimp [j];linarith
  have br:j<L/2:=lTL bj (mLL (L/2) (a9/2));have ac:∀ s∈Ioc 0 a8,l (L - s)=c•l s:=fun s n=>by
    have he:b (l (L - s))=b (c•l s):=by
      simpa [w,n.1.ne'] using dd ⟨n.1.le,n.2⟩
    exact b.injOn (a3 (L - s) ⟨by linarith [n.2],by linarith [n.1]⟩).1
      (ab s ⟨n.1.le,n.2⟩).1 he
  have ck : -(a1 (L - j))=q2x c (l j) (a1 j):=by
    have bd:j∈Icc 0 a8:=⟨ao.le,(hLS af).le⟩;have c4:L - j∈Ico (L - δ) L:=⟨by linarith,by linarith⟩
    have h1:tcH k (l (L - j)) e (l (L - j)) (-(a1 (L - j))) =tcH k (c•l j) e (c•l j) (q2x c (l j) (a1 j)):=by
      rw [mNg,show tcH k (l (L - j)) e (l (L - j)) (a1 (L - j))=ak (L - j) from rfl,ah _ c4,neg_neg,(ab j bd).2.2,ac j ⟨ao,(hLS af).le⟩]
    have e4:=ac j ⟨ao,(hLS af).le⟩
    have cv:tcH k (l (L - j)) e (l (L - j)) =
        tcH k (c•l j) e (c•l j):=by rw [e4]
    rw [cv] at h1;have b1:=(ab j bd).1;have dq:=cAg (tcH k e (c•l j) (c•l j)) h1
    have dl:∀ u:Euc k,tcH k e (c•l j) (c•l j) (tcH k (c•l j) e (c•l j) u)=u:=fun u =>(tCC (I:=mH k) ⟨⟨mES _,b1⟩,mES _⟩).trans (tCS (I:=mH k) (mES _))
    exact (dl _).symm.trans (dq.trans (dl _))
  have bi:q55 gm 0 (L/2 - j) (fun u=>l (L - j - u)) (fun u=>-(a1 (L - j - u))) :=
    by convert (a6.toSeg hreg1 (hPs a6.hT).le (by linarith:L/2≤L - j)
         (by linarith)).rev using 1;ring
  have bo:q55 gm 0 (L/2 - j) (fun u=>c•l (u+j)) (fun u=>q2x c (l (u+j)) (a1 (u+j))):=by
    have n:=((a6.toSeg hreg1 ao.le br.le (hLS a6.hT)).smul aj c).shift j;rwa [sSf] at n
  have cj:=q57 aj gm bi bo
    (by simp only [sZe,zAd];exact ac j ⟨ao,(hLS af).le⟩) (by rwa [sZe,zAd])
    (L/2 - j) ⟨by linarith,le_rfl⟩
  have cs:l (L/2)=c•l (L/2):=by
    have h:=cj.1;rwa [show L - j - (L/2 - j)=L/2 by ring,show L/2 - j+j=L/2 by ring] at h
  have dt:c=1 :=q5e aj bl ae e0 gm a6 ⟨(hPs a6.hT).le,hLS a6.hT⟩ c cs.symm;have bc : -(a1 (L/2))=(q2x c (l (L/2)) (a1 (L/2)):Euc k):=by
    have hv:=cj.2
    rw [show L - j - (L/2 - j)=L/2 by ring,
        show L/2 - j+j=L/2 by ring] at hv
    exact hv
  rw [dt,show (q2x (1:Trs k) (l (L/2)) (a1 (L/2)):Euc k)=a1 (L/2) from dCF (q2y (l (L/2))) (a1 (L/2))] at bc;have h0:a1 (L/2)=0:=PiLp.ext fun i=>by
    have hi : -(a1 (L/2)).ofLp i=(a1 (L/2)).ofLp i :=cAg (fun a:Euc k=>a.ofLp i) bc;change (a1 (L/2)).ofLp i=0;linarith
  have hu:=a6.unit (L/2) ⟨(hPs a6.hT).le,hLS a6.hT⟩;simp [h0] at hu
variable {k : ℕ} {W : Type u} [TopologicalSpace W] [ChartedSpace (Half k) W]
  [IsManifold (𝓡∂ (k + 1)) ∞ W] [MulAction (Torus k) W]
lemma q5g [T2Space W]
  {ι : Trs k→W} (ac : ι 1∈q43 k W) (gm:q37 k W) {L:ℝ} {d:ℝ→W} {ae:ℝ→Euc k}
  (aa:q4v ι gm L d ae) {tn:ℕ→ℝ} (a1:∀ n:ℕ,tn n∈Ioo 0 L) (ad:Tendsto tn atTop (nhds L))
  {c:W} {φ : ℕ→ℕ} (b2:StrictMono φ) (a4:Tendsto (fun n=>d (tn (φ n))) atTop (nhds c)) :
  Tendsto d (nhdsWithin L (Iio L)) (nhds c):=by
 let a:=ecH k c;let j:=a c
 let G:Euc k→Euc k→L[ℝ]Euc k→L[ℝ]ℝ:=fun z =>
  let x:=a.symm z;let D:=tcH k c x x;(((gm.g x).comp D).flip.comp D).flip
 obtain ⟨r,hr,LG,_,ai,bb⟩:=gm.chart_lip c;let Kz:=cBl j r∩rgH k;have bh:IsCompact Kz :=(kCB j r).inter_right (mH k).isClosed_range
 have bw:ContinuousOn G Kz:=by
  intro z hz;rw [Metric.continuousWithinAt_iff];intro ε b5;refine ⟨ε/(|LG| + 1),dPs b5 (by positivity),fun w hw bi => ?_⟩
  rw [dED] at bi ⊢
  calc ‖G w - G z‖ ≤ LG * ‖w - z‖ := bb w hw z hz
    _≤(|LG| + 1) * ‖w - z‖ :=
        mRN (by linarith [le_abs_self LG]) (nNn _)
    _<(|LG| + 1)*(ε/(|LG| + 1)):=mul_lt_mul_of_pos_left bi (by positivity)
    _=ε:=mul_div_cancel₀ _ (by positivity)
 have b7:∃ f > 0,∀ z∈Kz,∀ u:Euc k,f * ‖u‖ ≤ Real.sqrt (G z u u):=by
  let Sp:=Metric.sphere (0:Euc k) 1
  have bx:(Kz×ˢSp).Nonempty :=⟨(j,EuclideanSpace.single 0 1),⟨mCS hr.le,
        eTR c (mET c)⟩,by simp [Sp]⟩
  have bt:ContinuousOn (fun p:Euc k×Euc k=>G p.1 p.2 p.2) (Kz×ˢSp) :=(((bw.comp continuous_fst.continuousOn fun p hp=>hp.1).clm_apply
      continuous_snd.continuousOn).clm_apply continuous_snd.continuousOn)
  obtain ⟨⟨zm,um⟩,⟨ar,bu⟩,be⟩ :=(bh.prod (isCompact_sphere 0 1)).exists_isMinOn bx bt;have bj : ‖um‖ = 1:=by simpa [Sp] using bu
  have b3:0<G zm um um:=by
    apply gm.pos (a.symm zm);intro h0;have b6:a.symm zm∈a.source:=a.map_target (ai ar)
    have:=tCC (I:=mH k) (w:=c) (x:=a.symm zm) (y:=c) (z:=a.symm zm) (v:=um) ⟨⟨b6,mES _⟩,b6⟩;have bv:tcH k c (a.symm zm) (a.symm zm) um=0:=h0
    rw [bv,mZr,tCS b6] at this;simp [← this] at bj
  refine ⟨Real.sqrt (G zm um um),Real.sqrt_pos.2 b3,fun z hz u => ?_⟩;by_cases bm:u=0
  · subst bm;simp
  · have hn:0 < ‖u‖ := norm_pos_iff.2 bm
    have aj:G zm um um≤G z (‖u‖⁻¹ • u) (‖u‖⁻¹ • u) :=
      by have au : ‖u‖⁻¹ • u∈Sp:=by rw [mem_sphere_zero_iff_norm,nSM,norm_inv,norm_norm,inv_mul_cancel₀ hn.ne']
         exact isMinOn_iff.1 be (z, ‖u‖⁻¹ • u) ⟨hz,au⟩
    simp only [mSm,rSA,sEM] at aj;have h2:G zm um um * ‖u‖ ^ 2≤G z u u:=by
      have:=mLN aj (sNN ‖u‖);have bq : ‖u‖ ^ 2*(‖u‖⁻¹ * (‖u‖⁻¹ * G z u u))=G z u u:=by
        have:=hn.ne';field_simp
      rwa [bq,mul_comm] at this
    rw [← Real.sqrt_sq hn.le,← Real.sqrt_mul b3.le];exact Real.sqrt_le_sqrt h2
 obtain ⟨f,m,am⟩:=b7
 have ao:∀ b∈Ioo 0 L,d b∈a.source →dist (a (d b)) j<r/2→L - b<f*(r/2) → ∀ t∈Ico b L,d t∈a.source ∧dist (a (d t)) (a (d b))≤(t - b)/f:=by
  intro b a3 bg bk c2 t ht;let Sbad:Set ℝ:={s∈Icc b t | ¬ (d s∈a.source∧dist (a (d s)) j<r)};have ag:∀ s∈Icc b t,d s∈a.source∧dist (a (d s)) j<r:=by
    by_contra bl;push Not at bl;obtain ⟨sb,bp,br⟩:=bl;have a2:sb∈Sbad:=⟨bp,fun ⟨h1,h2⟩=>(br h1).not_gt h2⟩;let e:=sInf Sbad
    have a0:BddBelow Sbad:=⟨b,fun _ h=>h.1.1⟩;have l:e∈Icc b t :=⟨le_csInf ⟨sb,a2⟩ fun _ h=>h.1.1,(csInf_le a0 a2).trans bp.2⟩
    have q:∀ s∈Ico b e,d s∈a.source∧dist (a (d s)) j<r:=by
      intro s hs;by_contra hn;exact not_lt.2 (csInf_le a0 ⟨⟨hs.1,hs.2.le.trans l.2⟩,hn⟩) hs.2
    have a8:IsOpen {x∈a.source | dist (a x) j<r} :=(continuous_dist.comp_continuousOn ((cEO (I:=mH k) _).prodMk cOC)).isOpen_inter_preimage
        (oES (I:=mH k) c) (isOpen_lt cId cCt)
    have af:=aa.toSeg ac a3.1.le l.1 (l.2.trans_lt ht.2);have a7:b<e:=lt_of_le_of_ne l.1 fun he=>by
      have bs:=(af.continuousOn b ⟨le_rfl,l.1⟩).tendsto.eventually (a8.mem_nhds ⟨bg,lTr bk (hLS hr)⟩);obtain ⟨η,c3,hb⟩:=Metric.mem_nhdsWithin_iff.1 bs
      have ah:=aa.toSeg ac a3.1.le ht.1 ht.2
      obtain ⟨b4,bf,bd⟩:=Metric.mem_nhdsWithin_iff.1 ((ah.continuousOn b ⟨le_rfl,ht.1⟩).tendsto.eventually (a8.mem_nhds ⟨bg,lTr bk (hLS hr)⟩))
      obtain ⟨s',a6,ba⟩:=(csInf_lt_iff a0 ⟨sb,a2⟩).1
        (show e<b+b4 by rw [← he];linarith)
      exact a6.2 (bd ⟨by
        rw [mBl,rDE,aON (sub_nonneg.2 a6.1.1)];linarith,
        a6.1⟩)
    have av:∀ s∈Ico b e,‖tcH k (d s) c (d s) (ae s)‖ ≤ 1/f:=by
      intro s hs;have ⟨hss,hsd⟩:=q s hs;have c0:a (d s)∈Kz :=⟨bSC hsd,eTR c (a.map_source hss)⟩;let us:=tcH k (d s) c (d s) (ae s)
      have bc:G (a (d s)) us us=1:=by
        dsimp only [G];simp only [a.left_inv hss,ContinuousLinearMap.flip_apply,cCA]
        have bz:tcH k c (d s) (d s) us=ae s :=(tCC ⟨⟨mES _,hss⟩,mES _⟩).trans (tCS (mES _))
        rw [bz];exact aa.unit s ⟨a3.1.le.trans hs.1,lTr (lTL hs.2 l.2) ht.2⟩
      have aj:=am (a (d s)) c0 us;rw [bc,Real.sqrt_one] at aj;rwa [le_div_iff₀ m,mul_comm]
    have al:∀ s∈Ioo b e,dist (a (d s)) j≤r/2+(e - b)/f:=by
      intro s hs
      have aq:=nHD (fun u (hu:u∈Icc b s)=>(af.chart_deriv ⟨hu.1,hu.2.trans hs.2.le⟩ (q u ⟨hu.1,lLL hu.2 hs.2⟩).1).mono (iSR2 hs.2.le))
        (fun u (hu:u∈Icc b s)=>av u ⟨hu.1,lLL hu.2 hs.2⟩) (cvI b s) (left_mem_Icc.2 hs.1.le) (right_mem_Icc.2 hs.1.le)
      have c4:dist (a (d s)) (a (d b))≤(e - b)/f:=by
        rw [dED];exact aq.trans (by
          rw [one_div_mul_eq_div,rNA,aON (sub_nonneg.2 hs.1.le)];exact div_le_div_of_nonneg_right (by linarith [hs.2]) m.le)
      exact (dTR _ (a (d b)) _).trans (by linarith)
    have b1:r/2+(e - b)/f<r:=by
      have:(e - b)/f<r/2:=by
        rw [div_lt_iff₀ m];linarith [l.2,ht.2,mul_comm f (r/2)]
      linarith
    let an:=r/2+(e - b)/f;let Kmid:=cBl j an∩rgH k;have a9:Kmid⊆a.target:=fun z hz =>ai ⟨cSC b1.le hz.1,hz.2⟩
    have ak:IsClosed (a.symm '' Kmid) :=(((kCB j an).inter_right (mH k).isClosed_range).image_of_continuousOn ((cES c).mono a9)).isClosed
    have as:d e∈a.symm '' Kmid:=by
      have:(nhdsWithin e (Ioo b e)).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ioo a7.ne];exact ⟨a7.le,le_rfl⟩)
      exact ak.mem_of_tendsto ((af.continuousOn e ⟨a7.le,le_rfl⟩).mono Ioo_subset_Icc_self).tendsto (fSu sMN fun s hs =>
          ⟨a (d s),⟨Metric.mem_closedBall.2 (al s hs),eTR c (a.map_source (q s ⟨hs.1.le,hs.2⟩).1)⟩,a.left_inv (q s ⟨hs.1.le,hs.2⟩).1⟩)
    obtain ⟨zm,ar,ay⟩:=as;have aw:d e∈a.source∧dist (a (d e)) j<r:=by
      rw [← ay]
      exact ⟨a.map_target (a9 ar),
        by rw [a.right_inv (a9 ar)]
           exact lLL (Metric.mem_closedBall.1 ar.1) b1⟩
    have ah:=aa.toSeg ac a3.1.le ht.1 ht.2;obtain ⟨b4,bf,bd⟩:=Metric.mem_nhdsWithin_iff.1 ((ah.continuousOn e l).tendsto.eventually (a8.mem_nhds aw))
    obtain ⟨s',a6,ba⟩:=(csInf_lt_iff a0 ⟨sb,a2⟩).1
      (by linarith:e<e+b4)
    have az:e≤s':=csInf_le a0 a6;exact a6.2 (bd ⟨by
      rw [mBl,rDE,aON (sub_nonneg.2 az)];linarith,
      a6.1⟩)
  refine ⟨(ag t ⟨ht.1,le_rfl⟩).1, ?_⟩;have af:=aa.toSeg ac a3.1.le ht.1 ht.2
  have aq:=nHD (fun u (hu:u∈Icc b t)=>af.chart_deriv hu (ag u hu).1)
    (fun u (hu:u∈Icc b t)=>by
      have ⟨au,hud⟩:=ag u hu;let uu:=tcH k (d u) c (d u) (ae u);have aj:=am (a (d u)) ⟨bSC hud,eTR c (a.map_source au)⟩ uu
      have bc:G (a (d u)) uu uu=1:=by
        dsimp only [G];simp only [a.left_inv au,ContinuousLinearMap.flip_apply,cCA];rw [tCC ⟨⟨mES _,au⟩,mES _⟩,tCS (mES _)]
        exact aa.unit u ⟨a3.1.le.trans hu.1,lLL hu.2 ht.2⟩
      rw [bc,Real.sqrt_one] at aj;rwa [le_div_iff₀ m,mul_comm])
    (cvI b t) (left_mem_Icc.2 ht.1) (right_mem_Icc.2 ht.1)
  rw [dED];rwa [one_div_mul_eq_div,rNA,aON (sub_nonneg.2 ht.1)] at aq
 have ab:∀ᶠ t in nhdsWithin L (Iio L),d t∈a.source∧a (d t)∈a.target:=by
  have ap:=(a4.eventually ((oES (I:=mH k) c).mem_nhds (mES c))).and ((((cEA (I:=mH k) c).tendsto.comp a4).eventually (bMN j (hPs hr))).and
     ((ad.comp b2.tendsto_atTop).eventually
      (Ioi_mem_nhds (show L - f*(r/2)<L by linarith [mPs m (hPs hr)]))))
  obtain ⟨n,b8,ax,b9⟩:=ap.exists;filter_upwards [Ico_mem_nhdsLT (a1 (φ n)).2] with t ht
  have hs:=(ao (tn (φ n)) (a1 (φ n)) b8 ax (by linarith [show L - f*(r/2)<tn (φ n) from b9]) t ht).1
  exact ⟨hs,a.map_source hs⟩
 have b0:Tendsto (fun t=>a (d t)) (nhdsWithin L (Iio L)) (nhds j):=by
  rw [Metric.tendsto_nhds];intro ε b5;let ρ:=min (r/2) (ε/2);have bo:0<ρ:=lt_min (hPs hr) (hPs b5)
  have ap:=(a4.eventually ((oES (I:=mH k) c).mem_nhds (mES c))).and ((((cEA (I:=mH k) c).tendsto.comp a4).eventually (bMN j bo)).and
     ((ad.comp b2.tendsto_atTop).eventually
      (Ioi_mem_nhds (show L - f*ρ<L by linarith [mPs m bo]))))
  obtain ⟨n,b8,ax,b9⟩:=ap.exists;have bn:L - tn (φ n)<f*ρ:=by linarith [show L - f*ρ<tn (φ n) from b9]
  filter_upwards [Ico_mem_nhdsLT (a1 (φ n)).2] with t ht
  have hd:=(ao (tn (φ n)) (a1 (φ n)) b8 (lTL ax (mLL _ _)) (lTL bn (mLN (mLL _ _) m.le)) t ht).2
  have c1:dist (a (d t)) (a (d (tn (φ n))))<ρ :=
    lLL hd (by rw [div_lt_iff₀ m];linarith [ht.2,mul_comm f ρ])
  exact lLL (dTR _ (a (d (tn (φ n)))) _)
    (by have:=mLR (r/2) (ε/2);linarith [show dist (a (d (tn (φ n)))) j<ρ from ax])
 have a5:=((cES c j (mET c)).tendsto.comp (tNW _ b0 (ab.mono fun t ht=>ht.2)));rw [a.left_inv (mES c)] at a5
 exact a5.congr' (ab.mono fun t ht=>a.left_inv ht.1)
lemma q5h [T2Space W] (bl:CMD ((tM k).prod (mH k)) (mH k) ∞ (fun p:Trs k×W=>p.1•p.2))
  {ι : Trs k→W} (_hreg1 : ι 1∈q43 k W) (gm:q37 k W)
  {L:ℝ} (hL:0<L) {am:ℝ→W} {af:ℝ→Euc k} (a3:q4v ι gm L am af) {n:W}
  (bc:Tendsto am (nhdsWithin L (Iio L)) (nhds n)) (aq:n∈(mH k).interior W)
  {ST:Set ℝ} (bz:∀ T,(∃ γ γ',q4v ι gm T γ γ')→T∈ST) (bp:BddAbove ST) (bi:sSup ST=L) :
  n∉q43 k W:=by
 intro aw;obtain ⟨br,c3,c0⟩:=q5a gm aw;obtain ⟨r,M,K, ξ,hr,bg,b4,_,b0,av,au,b9⟩ :=q4z bl gm aw br c3 c0;let e:=ecH k n;let l:=e n
 obtain ⟨b5,ai,ae⟩:=Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 ((mH k).isInteriorPoint_iff.1 aq));let a:ℝ:=min r (b5/2)
 have ha:0<a:=lt_min hr (hPs ai)
 have a2:cBl l a⊆cBl l r∩rgH k :=fun z hz=>⟨cSC (mLL _ _) hz,eTR n (ae (lLL (Metric.mem_closedBall.1 hz) ((mLR _ _).trans_lt (hLS ai))))⟩
 have b3:∀ z∈cBl l a,e.symm z∈(mH k).interior W:=by
  intro z hz;have bh:z∈oBl l b5:=lLL (Metric.mem_closedBall.1 hz) ((mLR _ _).trans_lt (hLS ai));have c5:0<z.ofLp 0:=by
     have:z∈interior (rgH k) :=interior_mono (eTR n) (mem_interior.2 ⟨_,ae,oOB,bh⟩);rwa [q2a] at this
  exact q59 (e.map_target (ae bh))
     (by rwa [e.right_inv (ae bh)])
 let M':NNReal:=M+1;have b8:(0:ℝ)<(M':ℝ):=by dsimp [M'];positivity
 let ε : ℝ:=(a/2)/(M':ℝ);have bw:0<ε:=dPs (hPs ha) b8
 have bv:=(bc.eventually ((oES (I:=mH k) n).mem_nhds (mES n))).and ((((cEA (I:=mH k) n).tendsto.comp bc).eventually (bMN l (hPs ha))).and
    (Ioo_mem_nhdsLT (max_lt hL (by linarith:L - ε/2<L))))
 obtain ⟨b,b1,bk,f⟩:=bv.exists;have d:0<b:=lLL (le_max_left _ _) f.1;have bd:L - ε/2<b:=lLL (le_max_right _ _) f.1;let m:=e (am b)
 have ac:m∈cBl l (a/2):=bSC bk;have b2:m∈cBl l a :=cSC (hLS ha).le ac;let an:=tcH k (am b) n (am b) (af b)
 have al:tcH k n (e.symm m) (e.symm m) an=af b:=by
  dsimp only [m];rw [e.left_inv b1];exact (tCC ⟨⟨mES _,b1⟩,mES _⟩).trans (tCS (mES _))
 have bm:=b9 m (a2 b2) an
  (by
       let Du:=tcH k n (e.symm m) (e.symm m) an;change gm.g (e.symm m) Du Du=1;dsimp only [Du];rw [al,show e.symm m=am b from e.left_inv b1]
       exact a3.unit b ⟨d.le,f.2⟩)
  (fun v=>by
              rw [al,show e.symm m=am b from e.left_inv b1];exact a3.orth b ⟨d.le,f.2⟩ v)
 obtain ⟨ax,ao,az⟩:∃ ax:ℝ,ax^2=1∧an=ax•ξ m:=by
  rcases bm with hp | hn
  · exact ⟨1,by norm_num,by simpa using hp⟩
  · exact ⟨-1,by norm_num,by simpa using hn⟩
 have aa : |ax| = 1:=by
  rcases sq_eq_one_iff.1 ao with rfl | rfl <;> norm_num
 let a9:Euc k→Euc k:=fun z=>ax•ξ z;have ah:LipschitzOnWith K a9 (cBl l a):=by
  rw [lNS];intro p hp q hq
  rw [show a9 p - a9 q=ax•(ξ p - ξ q) by simp [a9,smul_sub],
     nSM,rNA,aa,oMl]
  simpa only [dED] using (b0.mono a2).dist_le_mul p hp q hq
 have c4:IsPicardLindelof (fun _:ℝ=>a9)
     (⟨b,le_rfl,(by linarith:b≤b+ε)⟩:Icc b (b+ε))
     l ⟨a,ha.le⟩ ⟨a/2,(hPs ha).le⟩ M' K :=
  {
     lipschitzOnWith:=fun _ _=>ah
     continuousOn:=fun _ _=>cOC
     norm_le:=fun _ _ z hz=>by
       dsimp [a9];rw [nSM,rNA,aa,oMl];exact (av z (a2 hz)).trans (by simp [M'])
     mul_max_le:=by
       simp only [add_sub_cancel_left,sSf,max_eq_left bw.le];change (M':ℝ)*ε≤a - a/2;have h1:(M':ℝ)*ε=a/2:=by dsimp [ε];exact mul_div_cancel₀ _ b8.ne'
       linarith }
 obtain ⟨z,a8,ba⟩:=c4.exists_eq_forall_mem_Icc_hasDerivWithinAt ac;have a1:∀ t∈Icc b (b+ε),z t∈cBl l a:=by
  intro t ht;by_contra bs;let Sb:Set ℝ:={s∈Icc b t | a<dist (z s) l};have bf:t∈Sb:=⟨⟨ht.1,le_rfl⟩,not_le.1 (mt Metric.mem_closedBall.2 bs)⟩
  let j:=sInf Sb;have b7:BddBelow Sb:=⟨b,fun _ h=>h.1.1⟩;have c:j∈Icc b t:=⟨le_csInf ⟨t,bf⟩ fun _ h=>h.1.1,csInf_le b7 bf⟩
  have ar:∀ s∈Ico b j,z s∈cBl l a:=fun s x=>by
     rw [mCB];by_contra a5;exact not_lt.2 (csInf_le b7 ⟨⟨x.1,x.2.le.trans c.2⟩,not_le.1 a5⟩) x.2
  have b6:ContinuousOn z (Icc b (b+ε)):=fun s x=>(ba s x).continuousWithinAt;have ag:dist (z j) l=a:=by
     apply le_antisymm
     · rcases eq_or_lt_of_le c.1 with he | a5
       · rw [← he,a8];linarith [Metric.mem_closedBall.1 ac]
       · have:(nhdsWithin j (Ioo b j)).NeBot:=mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ioo a5.ne];exact ⟨a5.le,le_rfl⟩)
         exact le_of_tendsto (((b6 j ⟨c.1,c.2.trans ht.2⟩).mono (fun u (hu:u∈Ioo b j)=>⟨hu.1.le,hu.2.le.trans (c.2.trans ht.2)⟩)).dist
            tendsto_const_nhds)
           (fSu sMN fun u hu =>Metric.mem_closedBall.1 (ar u ⟨hu.1.le,hu.2⟩))
     · by_contra ab;push Not at ab
       obtain ⟨η,c6,hb⟩:=Metric.continuousWithinAt_iff.1
         (b6 j ⟨c.1,c.2.trans ht.2⟩) (a - dist (z j) l) (by linarith)
       obtain ⟨s',as,c2⟩:=(csInf_lt_iff b7 ⟨t,bf⟩).1 (by linarith:j<j+η)
       have bu:=csInf_le b7 as
       have hd:=hb ⟨as.1.1,as.1.2.trans ht.2⟩
         (by rw [rDE,aON (sub_nonneg.2 bu)];linarith)
       linarith [dTR (z s') (z j) l,as.2]
  have ap:∀ w∈cBl l a, ‖a9 w‖ ≤ (M':ℝ):=fun w hw=>by
     dsimp [a9];rw [nSM,rNA,aa,oMl];exact (av w (a2 hw)).trans (by simp [M'])
  have bo:=nHD (fun s (x:s∈Icc b j)=>(ba s ⟨x.1,x.2.trans (c.2.trans ht.2)⟩).mono (iSR2 (c.2.trans ht.2))) (C:=(M':ℝ))
     (fun s (x:s∈Icc b j)=>by
       by_cases he:s=j
       · rw [he];exact ap _ (Metric.mem_closedBall.2 ag.le)
       · exact ap _ (ar s ⟨x.1,lt_of_le_of_ne x.2 he⟩))
     (cvI b j) (left_mem_Icc.2 c.1) (right_mem_Icc.2 c.1)
  have bx:dist (z j) m≤a/2:=by
     have bt:z b=m:=a8;rw [dED,← bt];refine bo.trans ?_;rw [rNA,aON (sub_nonneg.2 c.1)]
     calc (M':ℝ)*(j - b)≤(M':ℝ)*ε :=
           mLN (by linarith [c.2,ht.2]) b8.le
       _=a/2:=by dsimp [ε];exact mul_div_cancel₀ _ b8.ne'
  linarith [dTR (z j) m l,show dist m l<a/2 from bk,ag]
 let L':=b+ε;have bb:L<L':=by dsimp [L'];linarith
 let α : ℝ→W:=fun t=>e.symm (z t);let ay:ℝ→Euc k:=fun t=>tcH k n (α t) (α t) (a9 (z t));have a4 : α b=am b:=by dsimp [α];rw [a8];exact e.left_inv b1
 have a6:ay b=af b:=by
  dsimp only [ay, α];rw [a8,show a9 m=an from az.symm];exact al
 have aj:=q58 (x₀:=n) (I:=Ico b L') (z:=z) (z':=fun t=>a9 (z t)) (fun t ht=>bg (a2 (a1 t ⟨ht.1,ht.2.le⟩)))
  (fun t ht=>(ba t ⟨ht.1,ht.2.le⟩).mono Ico_subset_Icc_self) (ah.continuousOn.comp (ContinuousOn.mono (s:=Icc b L') (fun s x=>(ba s x).continuousWithinAt) Ico_subset_Icc_self) (fun t ht=>a1 t ⟨ht.1,ht.2.le⟩))
 let y:ℝ→W:=fun t=>if t≤b then am t else α t
 let a0:ℝ→Euc k:=fun t=>if t≤b then af t else ay t
 have bq:q4v ι gm L' y a0 :=
  {
     hT:=lTr hL bb
     init:=by simp [y,d.le,a3.init]
     inward:=by simp [a0,d.le,a3.inward]
     mem_int_reg:=fun t ht=>by
       by_cases a7:t≤b
       · simp only [y,if_pos a7];exact a3.mem_int_reg t ⟨ht.1,lLL a7 f.2⟩
       · simp only [y,if_neg a7];have bn:=a1 t ⟨(not_le.1 a7).le,ht.2.le⟩;exact ⟨b3 _ bn,b4 _ (a2 bn)⟩
     deriv:=fun t ht=>by
       rcases lt_trichotomy t b with ab | rfl | a5
       · simp only [a0,if_pos ab.le]
         exact ((a3.deriv t ⟨ht.1,lTr ab f.2⟩).mono_of_mem_nhdsWithin
           (fSu (iMN _ (Iio_mem_nhds ab)) fun s x=>⟨x.1.1,lTr x.2 f.2⟩)).congr_of_eventuallyEq (by
             filter_upwards [nhL (Iio_mem_nhds ab)] with s (x:s<b)
             simp [y,x.le])
           (by simp [y,ab.le])
       · simp only [a0,if_pos le_rfl]
         have ak:HMFDW 𝓘(ℝ,ℝ) (mH k) y (Iic t) t ((cLI ℝ ℝ).smulRight (af t)) :=((a3.deriv t ⟨d.le,f.2⟩).mono_of_mem_nhdsWithin
(fSu (iMN _ (Ioi_mem_nhds d)) fun s x=>⟨x.2.le,lLL x.1 f.2⟩)).congr_of_eventuallyEq
            (by filter_upwards [sMN] with s (x:s≤t);simp [y,x]) (by simp [y])
         have ad:HMFDW 𝓘(ℝ,ℝ) (mH k) y (Ici t) t ((cLI ℝ ℝ).smulRight (af t)):=by
           have be:=(aj.1 t ⟨le_rfl,by dsimp [L'];linarith⟩).mono_of_mem_nhdsWithin
            (Ico_mem_nhdsGE (by dsimp [L'];linarith))
           change HMFDW 𝓘(ℝ,ℝ) (mH k) α (Ici t) t ((cLI ℝ ℝ).smulRight (ay t)) at be;rw [a6] at be
           exact be.congr_of_eventuallyEq
            (by
               filter_upwards [sMN] with s (x:t≤s)
               by_cases he:s=t
               · subst he;simp only [y,if_pos le_rfl];exact a4.symm
               · simp only [y,if_neg (not_le.2 (lt_of_le_of_ne x (Ne.symm he)))])
            (by simp only [y,if_pos le_rfl];exact a4.symm)
         refine ⟨(ak.1.union ad.1).mono (fun s _=>le_total s t), ?_⟩
         exact (ak.2.union ad.2).mono fun s _ =>(le_total s t).imp (fun (h:s≤t)=>⟨show s≤t from h,mem_range_self s⟩)
            (fun (h:t≤s)=>⟨show t≤s from h,mem_range_self s⟩)
       · simp only [a0,if_neg (not_le.2 a5)]
         exact ((aj.1 t ⟨a5.le,ht.2⟩).mono_of_mem_nhdsWithin (fSu (iMN _ (Ioi_mem_nhds a5)) fun s x=>⟨x.2.le,x.1.2⟩)).congr_of_eventuallyEq
           (by
             filter_upwards [nhL (Ioi_mem_nhds a5)] with s (x:b<s)
             simp only [y,if_neg (not_le.2 x)];rfl)
           (by simp only [y,if_neg (not_le.2 a5)];rfl)
     cont_bundle:=fun t ht=>by
       rcases lt_trichotomy t b with ab | rfl | a5
       · exact ((a3.cont_bundle t ⟨ht.1,lTr ab f.2⟩).mono_of_mem_nhdsWithin
           (fSu (iMN _ (Iio_mem_nhds ab)) fun s x=>⟨x.1.1,lTr x.2 f.2⟩)).congr_of_eventuallyEq (by
             filter_upwards [nhL (Iio_mem_nhds ab)] with s (x:s<b)
             exact congrArg₂ (Bundle.TotalSpace.mk' (Euc k)) (if_pos x.le) (if_pos x.le))
           (congrArg₂ (Bundle.TotalSpace.mk' (Euc k)) (if_pos ab.le) (if_pos ab.le))
       · have ak:ContinuousWithinAt
            (fun s=>(⟨y s,a0 s⟩:TBH k W)) (Iic t) t :=
           ((a3.cont_bundle t ⟨d.le,f.2⟩).mono_of_mem_nhdsWithin (fSu (iMN _ (Ioi_mem_nhds d)) fun s x=>⟨x.2.le,lLL x.1 f.2⟩)).congr_of_eventuallyEq
            (by
               filter_upwards [sMN] with s (x:s≤t)
               exact congrArg₂ (Bundle.TotalSpace.mk' (Euc k)) (if_pos x) (if_pos x))
            (congrArg₂ (Bundle.TotalSpace.mk' (Euc k)) (if_pos le_rfl) (if_pos le_rfl))
         have ad:ContinuousWithinAt (fun s=>(⟨y s,a0 s⟩:TBH k W)) (Ici t) t :=
           ((aj.2 t ⟨le_rfl,by dsimp [L'];linarith⟩).mono_of_mem_nhdsWithin
            (Ico_mem_nhdsGE (by dsimp [L'];linarith))).congr_of_eventuallyEq (by
               filter_upwards [sMN] with s (x:t≤s)
               by_cases he:s=t
               · subst he;exact congrArg₂ (Bundle.TotalSpace.mk' (Euc k)) ((if_pos le_rfl).trans a4.symm) ((if_pos le_rfl).trans a6.symm)
               · have hn:=not_le.2 (lt_of_le_of_ne x (Ne.symm he));exact congrArg₂ (Bundle.TotalSpace.mk' (Euc k)) (if_neg hn) (if_neg hn))
            (congrArg₂ (Bundle.TotalSpace.mk' (Euc k)) ((if_pos le_rfl).trans a4.symm) ((if_pos le_rfl).trans a6.symm))
         exact (ak.union ad).mono (fun s _=>le_total s t)
       · exact ((aj.2 t ⟨a5.le,ht.2⟩).mono_of_mem_nhdsWithin
           (fSu (iMN _ (Ioi_mem_nhds a5)) fun s x=>⟨x.2.le,x.1.2⟩)).congr_of_eventuallyEq (by
             filter_upwards [nhL (Ioi_mem_nhds a5)] with s (x:b<s)
             exact congrArg₂ (Bundle.TotalSpace.mk' (Euc k)) (if_neg (not_le.2 x)) (if_neg (not_le.2 x)))
           (congrArg₂ (Bundle.TotalSpace.mk' (Euc k)) (if_neg (not_le.2 a5)) (if_neg (not_le.2 a5)))
     unit:=fun t ht=>by
       by_cases a7:t≤b
       · simp only [y,a0,if_pos a7];exact a3.unit t ⟨ht.1,lLL a7 f.2⟩
       · simp only [y,a0,if_neg a7];dsimp only [α,ay,a9];simp only [mSm,rSA,sEM]
         have c1:gm.g (e.symm (z t)) (tcH k n (e.symm (z t)) (e.symm (z t)) (ξ (z t))) (tcH k n (e.symm (z t)) (e.symm (z t)) (ξ (z t)))=1 :=
           (au _ (a2 (a1 t ⟨(not_le.1 a7).le,ht.2.le⟩))).1
         rw [c1,mOn,← sq,ao]
     orth:=fun t ht v=>by
       by_cases a7:t≤b
       · simp only [y,a0,if_pos a7];exact a3.orth t ⟨ht.1,lLL a7 f.2⟩ v
       · simp only [y,a0,if_neg a7];dsimp only [α,ay,a9];simp only [mSm,rSA,sEM];rw [(au _ (a2 (a1 t ⟨(not_le.1 a7).le,ht.2.le⟩))).2 v,mZe] }
 have bj:L'≤L:=bi▸le_csSup bp (bz L' ⟨y,a0,bq⟩);linarith
lemma q5i [T2Space W] (ao:CMD ((tM k).prod (mH k)) (mH k) ∞ (fun p:Trs k×W=>p.1•p.2))
   {ι : Trs k→W} (b4:IBI k ι) (ai:∀ g h:Trs k,g•ι h=ι (g*h))
   (b0 : ι 1∈q43 k W) (gm:q37 k W)
   {a0:ℝ→W} {a9:ℝ→Euc k} (a3:∀ T > 0,q4v ι gm T a0 a9)
   {tn:ℕ→ℝ} (ap:∀ n:ℕ,1≤tn n)
   {bb:W} {φ : ℕ→ℕ} (aj:Tendsto (fun n=>a0 (tn (φ n))) atTop (nhds bb)) :
   bb∉(mH k).boundary W:=by
 intro b9;rw [← b4.2.2.1] at b9;obtain ⟨ah,rfl⟩:=b9;let y:=ι ah;have ⟨hreg,_,_⟩:=q47 ao b4 ai ah;obtain ⟨aa,a8,c6,c1⟩:=q5b ao b4 ai gm ah
 obtain ⟨r,M,_, ξ,hr,bg,_,b6,am,ak,_,ad⟩ :=q4z ao gm hreg aa c6 c1;let b:=ecH k y;let e:=b y;have aq:e.ofLp 0=0:=by
   have hb:y∈(mH k).boundary W:=by rw [← b4.2.2.1];exact ⟨ah,rfl⟩
   have hf:e∈frontier (rgH k):=hb;rwa [q2b] at hf
 have as:e∈cBl e r∩rgH k :=⟨mCS hr.le,eTR y (mET y)⟩
 obtain ⟨η,bo,bw⟩:=Metric.continuousWithinAt_iff.1 ((EuclideanSpace.proj 0).continuous.continuousAt.comp_continuousWithinAt
    (am.continuousOn.continuousWithinAt as))
   (aa.ofLp 0/2) (hPs a8)
 let r':=min r (η/2);have c7:0<r':=lt_min hr (hPs bo);let Kz':=cBl e r'∩rgH k;have a1:Kz'⊆cBl e r∩rgH k :=fun z hz=>⟨cSC (mLL _ _) hz.1,hz.2⟩
 have m:∀ z∈Kz',aa.ofLp 0/2≤(ξ z).ofLp 0:=fun z hz=>by
   have:=bw (a1 hz) (lLL (Metric.mem_closedBall.1 hz.1) ((mLR _ _).trans_lt (hLS bo)))
   change dist ((ξ z).ofLp 0) ((ξ e).ofLp 0)<_ at this;rw [b6,rDE,abs_lt] at this;linarith
 let a:ℝ:=min (1/2) ((r'/2)/((M:ℝ)+1));have ha:0<a:=lt_min (by norm_num) (dPs (hPs c7) (by positivity))
 let ρ : ℝ:=min (r'/4) ((aa.ofLp 0/2)*a/2);have cc:0<ρ:=lt_min (by positivity) (by positivity)
 obtain ⟨j,aw,bf⟩:=((aj.eventually ((oES (I:=mH k) y).mem_nhds (mES y))).and (((cEA (I:=mH k) y).tendsto.comp aj).eventually
    (bMN e (show 0<ρ by positivity)))).exists
 let t:=tn (φ j);have ca:1≤t:=ap (φ j);have ag:∀ (d:ℝ→W) (a7:ℝ→Euc k),q55 gm 0 a d a7 →d 0=a0 t→∀ s∈Icc 0 a,d s∈b.source∧b (d s)∈Kz':=by
   intro d a7 a5 af;have bz:d 0∈b.source:=by rwa [af]
   have cd:dist (b (d 0)) e<r'/4:=by
    rw [af];exact lTL bf (mLL _ _)
   have b2:∀ s∈Icc 0 a,d s∈b.source→b (d s)∈Kz' → ‖tcH k (d s) y (d s) (a7 s)‖ ≤ (M:ℝ):=by
    intro s f ae b1;let us:=tcH k (d s) y (d s) (a7 s);have br:tcH k y (b.symm (b (d s))) (b.symm (b (d s))) us=a7 s:=by
      rw [b.left_inv ae];exact (tCC ⟨⟨mES _,ae⟩,mES _⟩).trans (tCS (mES _))
    rcases ad (b (d s)) (a1 b1) us
      (by let Du:=tcH k y (b.symm (b (d s))) (b.symm (b (d s))) us;change gm.g (b.symm (b (d s))) Du Du=1;dsimp only [Du];rw [br,b.left_inv ae];exact a5.unit s f) (fun v=>by rw [br,b.left_inv ae];exact a5.orth s f v) with hp | hn
    · change ‖us‖ ≤ _;rw [hp];exact ak _ (a1 b1)
    · change ‖us‖ ≤ _;rw [hn,nNg];exact ak _ (a1 b1)
   intro s f;by_contra c2;let Sb:Set ℝ:={u∈Icc 0 s | ¬ (d u∈b.source∧dist (b (d u)) e<r')}
   have b7:s∈Sb:=⟨⟨f.1,le_rfl⟩,fun ⟨h1,h2⟩ =>c2 ⟨h1,bSC h2,eTR y (b.map_source h1)⟩⟩;let l:=sInf Sb;have an:BddBelow Sb:=⟨0,fun _ h=>h.1.1⟩
   have c:l∈Icc 0 s:=⟨le_csInf ⟨s,b7⟩ fun _ h=>h.1.1,csInf_le an b7⟩;have ar:∀ u∈Ico 0 l,d u∈b.source∧b (d u)∈Kz':=fun u hu=>by
    by_contra hn;exact not_lt.2 (csInf_le an ⟨⟨hu.1,hu.2.le.trans c.2⟩,fun ⟨h1,h2⟩ =>hn ⟨h1,bSC h2,eTR y (b.map_source h1)⟩⟩) hu.2
   have bm:IsOpen {x∈b.source | dist (b x) e<r'} :=(continuous_dist.comp_continuousOn ((cEO (I:=mH k) _).prodMk cOC)).isOpen_inter_preimage
      (oES (I:=mH k) y) (isOpen_lt cId cCt)
   have a2:0<l:=lt_of_le_of_ne c.1 fun he=>by
    obtain ⟨bc,b8,bk⟩:=Metric.mem_nhdsWithin_iff.1 ((a5.continuousOn 0 ⟨le_rfl,ha.le⟩).tendsto.eventually
        (bm.mem_nhds ⟨bz,by linarith⟩))
    obtain ⟨u',a4,ax⟩:=(csInf_lt_iff an ⟨s,b7⟩).1
      (show l<bc by rw [← he];exact b8)
    exact a4.2 (bk ⟨by
      rw [mBl,rDE,sZe,aON a4.1.1];exact ax,
      a4.1.1,a4.1.2.trans f.2⟩)
   have bh:∀ u∈Ioo 0 l,dist (b (d u)) e≤3*r'/4:=fun u hu=>by
    have au:=nHD (fun q (hq:q∈Icc 0 u)=>(a5.chart_deriv ⟨hq.1,hq.2.trans (hu.2.le.trans (c.2.trans f.2))⟩ (ar q ⟨hq.1,lLL hq.2 hu.2⟩).1).mono
        (iSR2 (hu.2.le.trans (c.2.trans f.2))))
      (fun q (hq:q∈Icc 0 u)=>b2 q ⟨hq.1,hq.2.trans (hu.2.le.trans (c.2.trans f.2))⟩ (ar q ⟨hq.1,lLL hq.2 hu.2⟩).1 (ar q ⟨hq.1,lLL hq.2 hu.2⟩).2) (cvI 0 u) (left_mem_Icc.2 hu.1.le) (right_mem_Icc.2 hu.1.le)
    simp only [sZe,rNA,aOP hu.1] at au;have c9:(M:ℝ)*u≤r'/2:=by
      calc (M:ℝ)*u≤((M:ℝ)+1)*((r'/2)/((M:ℝ)+1)) :=
            mul_le_mul (by linarith) ((hu.2.le.trans (c.2.trans f.2)).trans (mLR _ _))
             hu.1.le (by positivity)
        _=r'/2:=mul_div_cancel₀ _ (by positivity)
    exact (dTR _ (b (d 0)) _).trans
      (by rw [dED];linarith)
   let Kmid:=cBl e (3*r'/4)∩rgH k;have ac:Kmid⊆b.target:=fun z hz=>bg (a1 ⟨cSC (by linarith) hz.1,hz.2⟩)
   have al:IsClosed (b.symm '' Kmid) :=(((kCB e (3*r'/4)).inter_right (mH k).isClosed_range).image_of_continuousOn ((cES y).mono ac)).isClosed
   have:(nhdsWithin l (Ioo 0 l)).NeBot:=mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ioo a2.ne];exact ⟨a2.le,le_rfl⟩)
   obtain ⟨zm,bi,b5⟩:=al.mem_of_tendsto ((a5.continuousOn l ⟨a2.le,c.2.trans f.2⟩).mono
      (fun q (hq:q∈Ioo 0 l)=>⟨hq.1.le,hq.2.le.trans (c.2.trans f.2)⟩)).tendsto
    (fSu sMN fun u hu =>⟨b (d u),⟨Metric.mem_closedBall.2 (bh u hu),(ar u ⟨hu.1.le,hu.2⟩).2.2⟩,b.left_inv (ar u ⟨hu.1.le,hu.2⟩).1⟩)
   have av:d l∈b.source∧dist (b (d l)) e<r':=by
    rw [← b5]
    exact ⟨b.map_target (ac bi),
      by rw [b.right_inv (ac bi)]
         exact lLL (Metric.mem_closedBall.1 bi.1) (by linarith)⟩
   obtain ⟨bc,b8,bk⟩:=Metric.mem_nhdsWithin_iff.1 ((a5.continuousOn l ⟨c.1,c.2.trans f.2⟩).tendsto.eventually (bm.mem_nhds av))
   obtain ⟨u',a4,ax⟩:=(csInf_lt_iff an ⟨s,b7⟩).1 (by linarith:l<l+bc)
   have bt:=csInf_le an a4;exact a4.2 (bk ⟨by
    rw [mBl,rDE,aON (sub_nonneg.2 bt)];linarith,
    a4.1.1,a4.1.2.trans f.2⟩)
 have bu:q55 gm 0 a (fun s=>a0 (s+t)) (fun s=>a9 (s+t)):=by
   have bd:a≤1/2:=mLL _ _
   have:=((a3 (t+2) (by linarith)).toSeg b0
    (by linarith:0≤t) (by linarith:t≤t+a) (by linarith)).shift t
   rwa [sSf,add_sub_cancel_left] at this
 have bq:q55 gm 0 a (fun s=>a0 (t - s)) (fun s=>-(a9 (t - s))):=by
   have bd:a≤1/2:=mLL _ _
   have:=((a3 (t+2) (by linarith)).toSeg b0 (by linarith:0≤t - a)
    (by linarith:t - a≤t) (by linarith)).rev
   simpa using this
 have az:∀ (d:ℝ→W) (a7:ℝ→Euc k),q55 gm 0 a d a7 →d 0=a0 t →tcH k (d 0) y (d 0) (a7 0) = -ξ (b (d 0))→False:=by
   intro d a7 a5 af c5;have ab:=ag d a7 a5 af;let a6:ℝ→Euc k:=fun s=>tcH k (d s) y (d s) (a7 s)
   have ay:∀ s∈Icc 0 a,a6 s=ξ (b (d s))∨a6 s = -ξ (b (d s)):=fun s f=>by
    have ⟨ae,b1⟩:=ab s f;have bp:tcH k y (b.symm (b (d s))) (b.symm (b (d s))) (a6 s)=a7 s:=by
      rw [b.left_inv ae];exact (tCC ⟨⟨mES _,ae⟩,mES _⟩).trans (tCS (mES _))
    exact ad (b (d s)) (a1 b1) (a6 s)
      (by let Du:=tcH k y (b.symm (b (d s))) (b.symm (b (d s))) (a6 s);change gm.g (b.symm (b (d s))) Du Du=1;dsimp only [Du];rw [bp,b.left_inv ae];exact a5.unit s f) (fun v=>by rw [bp,b.left_inv ae];exact a5.orth s f v)
   have b3:∀ s∈Icc 0 a,(a6 s).ofLp 0 ≤ -(aa.ofLp 0/2):=by
    let bj:=trivializationAt (Euc k) (TSH k) y
    have bx:ContinuousOn (fun s=>(a6 s).ofLp 0) (Icc 0 a) :=(EuclideanSpace.proj 0).continuous.comp_continuousOn
        (continuous_snd.comp_continuousOn (bj.continuousOn.comp a5.cont_bundle
          fun s f=>by have:=(ab s f).1;rwa [eSr] at this))
    intro s f;by_contra c4;push Not at c4;have bn:0<(a6 s).ofLp 0:=by
      rcases ay s f with hp | hn
      · rw [hp];linarith [m _ (ab s f).2]
      · have:(a6 s).ofLp 0 = -(ξ (b (d s))).ofLp 0:=by rw [hn];rfl
        linarith [m _ (ab s f).2]
    have bs:(a6 0).ofLp 0<0:=by
      have:(a6 0).ofLp 0 = -(ξ (b (d 0))).ofLp 0:=by change (tcH k (d 0) y (d 0) (a7 0)).ofLp 0=_;rw [c5];rfl
      linarith [m _ (ab 0 ⟨le_rfl,ha.le⟩).2]
    obtain ⟨q,hq,bv⟩:=intermediate_value_Icc f.1 (bx.mono (iSR2 f.2)) ⟨bs.le,bn.le⟩;rcases ay q ⟨hq.1,hq.2.trans f.2⟩ with hp | hn
    · have cb:(a6 q).ofLp 0=(ξ (b (d q))).ofLp 0:=cAg (fun u:Euc k=>u.ofLp 0) hp;have c8:(a6 q).ofLp 0=0:=bv
      linarith [m _ (ab q ⟨hq.1,hq.2.trans f.2⟩).2]
    · have:(a6 q).ofLp 0 = -(ξ (b (d q))).ofLp 0:=by rw [hn];rfl
      linarith [m _ (ab q ⟨hq.1,hq.2.trans f.2⟩).2]
   have au:=Convex.image_sub_le_mul_sub_of_deriv_le (cvI 0 a)
    (fun s f=>((EuclideanSpace.proj (𝕜 := ℝ) (0:Fin (k+1))).hasFDerivAt.comp_hasDerivWithinAt s (a5.chart_deriv f (ab s f).1)).continuousWithinAt) (fun s (f:s∈interior (Icc 0 a))=>by
      rw [interior_Icc] at f
      exact (((EuclideanSpace.proj (𝕜 := ℝ) (0:Fin (k+1))).hasFDerivAt.comp_hasDerivWithinAt
        s (a5.chart_deriv ⟨f.1.le,f.2.le⟩ (ab s ⟨f.1.le,f.2.le⟩).1)).hasDerivAt (Icc_mem_nhds f.1 f.2)).differentiableAt.differentiableWithinAt)
    (fun s (f:s∈interior (Icc 0 a))=>by
      rw [interior_Icc] at f
      have hd:=((EuclideanSpace.proj (𝕜 := ℝ) (0:Fin (k+1))).hasFDerivAt.comp_hasDerivWithinAt
        s (a5.chart_deriv ⟨f.1.le,f.2.le⟩ (ab s ⟨f.1.le,f.2.le⟩).1)).hasDerivAt (Icc_mem_nhds f.1 f.2)
      rw [hd.deriv];exact b3 s ⟨f.1.le,f.2.le⟩)
    0 (left_mem_Icc.2 ha.le) a (right_mem_Icc.2 ha.le) ha.le
   have bl:(b (d 0)).ofLp 0<(aa.ofLp 0/2)*a/2:=by
    have hd : ‖b (d 0) - e‖ < ρ:=by rw [← dED,af];exact bf
    have hc : |(b (d 0)).ofLp 0 - e.ofLp 0| ≤ ‖b (d 0) - e‖ := by
      simpa only [rNA,PiLp.sub_apply] using PiLp.norm_apply_le (b (d 0) - e) 0
    rw [aq,sZe] at hc;exact lLL ((le_abs_self _).trans hc) (lTL hd (mLR _ _))
   have c0:0≤(b (d a)).ofLp 0:=by
    have:=(ab a ⟨ha.le,le_rfl⟩).2.2;exact (q28 k).subset this
   have c3:(b (d a)).ofLp 0 - (b (d 0)).ofLp 0 ≤ -(aa.ofLp 0/2)*(a - 0):=au;linarith [mPs (hPs a8) ha]
 have be:b (a0 t)∈Kz' :=
   ⟨Metric.mem_closedBall.2 (lTL bf ((mLL _ _).trans (by linarith))).le,
    eTR y (b.map_source aw)⟩
 let uj:=tcH k (a0 t) y (a0 t) (a9 t);have ba:tcH k y (b.symm (b (a0 t))) (b.symm (b (a0 t))) uj=a9 t:=by
   rw [b.left_inv aw];exact (tCC ⟨⟨mES _,aw⟩,mES _⟩).trans (tCS (mES _))
 rcases ad (b (a0 t)) (a1 be) uj
   (by let Du:=tcH k y (b.symm (b (a0 t))) (b.symm (b (a0 t))) uj;change gm.g (b.symm (b (a0 t))) Du Du=1;dsimp only [Du];rw [ba,b.left_inv aw];exact (a3 (t+1) (by linarith)).unit t ⟨by linarith,by linarith⟩) (fun v=>by rw [ba,b.left_inv aw];exact (a3 (t+1) (by linarith)).orth t ⟨by linarith,by linarith⟩ v)
   with hp | hn
 · exact az (fun s=>a0 (t - s)) (fun s=>-(a9 (t - s))) bq (by simp)
    (by simp only [sZe,mNg];exact cAg Neg.neg hp)
 · exact az (fun s=>a0 (s+t)) (fun s=>a9 (s+t)) bu (by simp)
    (by simp only [zAd];exact hn)
lemma q5j [T2Space W] (a5:CMD ((tM k).prod (mH k)) (mH k) ∞ (fun p:Trs k×W=>p.1•p.2))
  {ι : Trs k→W} (d5:IBI k ι) (bl:∀ g h:Trs k,g•ι h=ι (g*h))
  (ad : ι 1∈q43 k W) (gm:q37 k W)
  {e:ℝ→W} {l:ℝ→Euc k} (a4:∀ T > 0,q4v ι gm T e l)
  (b0:∀ t≥0,e t∈q44 k W)
  {tn:ℕ→ℝ} (bb:∀ n:ℕ,1≤tn n) (b9:∀ m n:ℕ,m<n→tn m+1≤tn n)
  {a1:W} {φ : ℕ→ℕ} (cn:StrictMono φ) (b6:Tendsto (fun n=>e (tn (φ n))) atTop (nhds a1))
  (ay:a1∈(mH k).interior W) :
  a1∉q43 k W:=by
 intro av;obtain ⟨ax,cp,ci⟩:=q5a gm av;obtain ⟨r,M,K, ξ,hr,ar,bh,bo,ai,bq,b8,cs⟩ :=q4z a5 gm av ax cp ci;let a0:=ecH k a1;let al:=a0 a1
 obtain ⟨c9,b7,bj⟩:=Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 ((mH k).isInteriorPoint_iff.1 ay));let af:ℝ:=min r (c9/2)
 have b1:0<af:=lt_min hr (hPs b7)
 have a7:cBl al af⊆cBl al r∩rgH k :=fun z hz=>⟨cSC (mLL _ _) hz,eTR a1 (bj (lLL (Metric.mem_closedBall.1 hz) ((mLR _ _).trans_lt (hLS b7))))⟩
 let M':NNReal:=M+1;have d3:(0:ℝ)<(M':ℝ):=by dsimp [M'];positivity
 let ε : ℝ:=min (1/4) (af/(2*(M':ℝ)));have bc:0<ε:=lt_min (by norm_num) (dPs b1 (by positivity))
 have dd:IsPicardLindelof (fun _:ℝ=>ξ)
    (⟨0,by linarith,bc.le⟩:Icc (-ε) ε) al ⟨af,b1.le⟩ 0 M' K :=
  {
    lipschitzOnWith:=fun _ _=>ai.mono a7
    continuousOn:=fun _ _=>cOC
    norm_le:=fun _ _ z hz=>(bq z (a7 hz)).trans (by simp [M'])
    mul_max_le:=by
      simp only [sZe,zero_sub,neg_neg,max_self,NNReal.coe_zero]
      calc (M':ℝ)*ε≤(M':ℝ)*(af/(2*(M':ℝ))) :=
            mLN (mLR _ _) d3.le
        _=af/2:=by field_simp
        _≤af:=by linarith }
 obtain ⟨z,c2,bm⟩:=dd.exists_eq_forall_mem_Icc_hasDerivWithinAt₀;have c1:ContinuousOn z (Icc (-ε) ε):=fun s hs=>(bm s hs).continuousWithinAt
 obtain ⟨an,ce,cy⟩:=Metric.continuousWithinAt_iff.1 (c1 0 ⟨by linarith,bc.le⟩) af b1
 let y:=min ε (an/2);have aq:0<y:=lt_min bc (hPs ce);have a3:y≤1/4:=(mLL _ _).trans (mLL _ _);have a9:∀ s∈Icc (-y) y,z s∈cBl al af:=fun s hs=>by
  have hd:dist s 0<an:=by
    rw [rDE,sZe,abs_lt];have:=mLR ε (an/2);constructor <;> linarith [hs.1,hs.2]
  have:=cy ⟨by
    linarith [hs.1,mLL ε (an/2)],
    hs.2.trans (mLL _ _)⟩ hd
  rw [c2] at this;exact bSC this
 let α : ℝ→W:=fun s=>a0.symm (z s);let ac:ℝ→Euc k:=fun s=>tcH k a1 (α s) (α s) (ξ (z s))
 have bi:=q58 (x₀:=a1) (I:=Icc (-y) y) (z:=z) (z':=fun s=>ξ (z s)) (fun s hs=>ar (a7 (a9 s hs)))
  (fun s hs=>(bm s ⟨by
    linarith [hs.1,mLL ε (an/2)],
    hs.2.trans (mLL _ _)⟩).mono (fun u hu=>⟨by
      linarith [hu.1,mLL ε (an/2)],
      hu.2.trans (mLL _ _)⟩))
  ((ai.mono a7).continuousOn.comp
    (c1.mono fun u hu=>⟨by
      linarith [hu.1,mLL ε (an/2)],
      hu.2.trans (mLL _ _)⟩) a9)
 have am:q55 gm (-y) y α ac :=
  {
    hab:=by linarith
    reg:=fun s hs=>bh _ (a7 (a9 s hs))
    deriv:=bi.1
    cont_bundle:=bi.2
    unit:=fun s hs=>(b8 _ (a7 (a9 s hs))).1
    orth:=fun s hs=>(b8 _ (a7 (a9 s hs))).2 }
 have aj : α 0=a1:=by dsimp [α];rw [c2,a0.left_inv (mES a1)]
 let a8:ℝ×(Fin k→ℝ)→Euc k:=fun p=>a0 (q2i k p.2•α p.1)
 let Wfb:Set (ℝ×(Fin k→ℝ)) :=
  {p | p.1∈Ioo (-y) y∧q2i k p.2•α p.1∈a0.source}
 have b2:IsOpen Wfb:=by
  have hc:ContinuousOn (fun p:ℝ×(Fin k→ℝ)=>q2i k p.2•α p.1) (Ioo (-y) y×ˢuniv) :=(q2w a5).continuous.comp_continuousOn
      (continuous_snd.continuousOn.prodMk ((am.continuousOn.mono Ioo_subset_Icc_self).comp continuous_fst.continuousOn fun p hp=>hp.1))
  convert hc.isOpen_inter_preimage (isOpen_Ioo.prod isOpen_univ) (oES (I:=mH k) a1) using 1
  ext p;exact ⟨fun h=>⟨⟨h.1,trivial⟩,h.2⟩,fun h=>⟨h.1.1,h.2⟩⟩
 have as:((0:ℝ),(0:Fin k→ℝ))∈Wfb :=
  ⟨⟨by linarith,aq⟩,by rw [q2j,oSm,aj];exact mES a1⟩
 have c5:ContDiffOn ℝ 1 z (Ioo (-y) y):=by
  rw [show (1:ℕ∞ω)=(0:ℕ)+1 by norm_cast,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  have hd:∀ s∈Ioo (-y) y,HDA z (ξ (z s)) s:=fun s hs =>
    (bm s ⟨by
      linarith [hs.1,mLL ε (an/2)],
      hs.2.le.trans (mLL _ _)⟩).hasDerivAt (Icc_mem_nhds (by linarith [hs.1,mLL ε (an/2)])
        (lTL hs.2 (mLL _ _)))
  refine ⟨fun s hs=>(hd s hs).differentiableAt.differentiableWithinAt,by simp, ?_⟩
  have cu:ContinuousOn (fun s=>ξ (z s)) (Ioo (-y) y) :=(ai.mono a7).continuousOn.comp
      (c1.mono fun u hu=>⟨by
        linarith [hu.1,mLL ε (an/2)],
        hu.2.le.trans (mLL _ _)⟩)
      (fun u hu=>a9 u ⟨hu.1.le,hu.2.le⟩)
  simpa [contDiffOn_zero] using cu.congr fun s hs=>(hd s hs).deriv
 have ap:ContDiffOn ℝ 1 a8 Wfb:=by
  intro p hp;have db:z p.1∈a0.target:=ar (a7 (a9 p.1 ⟨hp.1.1.le,hp.1.2.le⟩))
  let Sfb:Set ((Fin k→ℝ)×Euc k) :=
    {q | q.2∈a0.target∧q2i k q.1•a0.symm q.2∈a0.source}
  have dc:CMDW 𝓘(ℝ,(Fin k→ℝ)×Euc k) 𝓘(ℝ,Fin k→ℝ) ∞ (fun q:(Fin k→ℝ)×Euc k=>q.1) Sfb (p.2,z p.1):=contDiff_fst.contDiffWithinAt.contMDiffWithinAt
  have ct:CMDW 𝓘(ℝ,(Fin k→ℝ)×Euc k) (mH k) ∞ (fun q:(Fin k→ℝ)×Euc k=>a0.symm q.2) Sfb (p.2,z p.1) :=(dES a1 (z p.1) db).comp (p.2,z p.1)
      contDiff_snd.contDiffWithinAt.contMDiffWithinAt (fun _ hq=>hq.1)
  have cv:CMDW 𝓘(ℝ,(Fin k→ℝ)×Euc k) (mH k) ∞ (fun q:(Fin k→ℝ)×Euc k=>q2i k q.1•a0.symm q.2) Sfb (p.2,z p.1) :=
    ContMDiffAt.comp_contMDiffWithinAt (p.2,z p.1) ((q2w a5) (p.2,a0.symm (z p.1))) (dc.prodMk ct)
  have d2:CMDA (mH k) 𝓘(ℝ,Euc k) ∞ a0 (q2i k p.2•a0.symm (z p.1)) :=
    contMDiffAt_extChartAt' (by have:=hp.2;rwa [eSr] at this)
  have d8:CMDW 𝓘(ℝ,(Fin k→ℝ)×Euc k) 𝓘(ℝ,Euc k) ∞ (fun q:(Fin k→ℝ)×Euc k=>a0 (q2i k q.1•a0.symm q.2)) Sfb (p.2,z p.1) :=
    ContMDiffAt.comp_contMDiffWithinAt (p.2,z p.1) d2 cv
  have br:CDfW ℝ 1 (fun q:ℝ×(Fin k→ℝ)=>(q.2,z q.1)) Wfb p :=contDiff_snd.contDiffWithinAt.prodMk
      ((c5 p.1 hp.1).comp p contDiff_fst.contDiffWithinAt fun q hq=>hq.1)
  have cm:CDfW ℝ 1 (fun q:(Fin k→ℝ)×Euc k=>a0 (q2i k q.1•a0.symm q.2)) Sfb (p.2,z p.1) :=
    (contMDiffWithinAt_iff_contDiffWithinAt.1 d8).of_le (by norm_cast:(1:ℕ∞ω)≤∞)
  have bx:MapsTo (fun q:ℝ×(Fin k→ℝ)=>(q.2,z q.1)) Wfb Sfb :=fun q hq=>⟨ar (a7 (a9 q.1 ⟨hq.1.1.le,hq.1.2.le⟩)),hq.2⟩
  exact ContDiffWithinAt.comp (f:=fun q:ℝ×(Fin k→ℝ)=>(q.2,z q.1)) (g:=fun q:(Fin k→ℝ)×Euc k=>a0 (q2i k q.1•a0.symm q.2)) p cm br bx
 let Dfb:(ℝ×(Fin k→ℝ))→L[ℝ]Euc k :=
  (ContinuousLinearMap.fst ℝ ℝ (Fin k→ℝ)).smulRight ax +(q3n a1).comp (ContinuousLinearMap.snd ℝ ℝ (Fin k→ℝ))
 have bk:HFD a8 Dfb (0,0):=by
  have az:DifferentiableAt ℝ a8 (0,0) :=(ap.contDiffAt (b2.mem_nhds as)).differentiableAt one_ne_zero
  suffices heq:fderiv ℝ a8 (0,0)=Dfb by rw [← heq];exact az.hasFDerivAt
  apply cEx;rintro ⟨ds,dv⟩;have d7:((ds,dv):ℝ×(Fin k→ℝ))=(ds,0)+(0,dv):=by ext <;> simp
  rw [d7,mAd,mAd];congr 1
  · have ca:HDA (fun s:ℝ=>a8 (s,0)) ax 0:=by
      have cc:HDA z ax 0:=by
        have h:=(bm 0 ⟨by linarith,bc.le⟩).hasDerivAt (Icc_mem_nhds (by linarith) bc)
        rwa [c2,bo] at h
      exact cc.congr_of_eventuallyEq
        (fSu (Ioo_mem_nhds (neg_lt_zero.2 aq) aq) fun s hs=>by
          change a0 (q2i k 0•a0.symm (z s))=z s;rw [q2j,oSm];exact a0.right_inv (ar (a7 (a9 s ⟨hs.1.le,hs.2.le⟩))))
    have bz:HDA (fun s:ℝ=>a8 (s,0)) (fderiv ℝ a8 (0,0) (1,0)) 0:=by
      have hf:HFD (fun s:ℝ=>(s,(0:Fin k→ℝ))) (ContinuousLinearMap.inl ℝ ℝ (Fin k→ℝ)) 0:=hasFDerivAt_prodMk_left 0 0
      exact (HasFDerivAt.comp (g:=a8) (f:=fun s:ℝ=>(s,(0:Fin k→ℝ))) 0 az.hasFDerivAt hf).hasDerivAt
    have hu:=bz.unique ca
    rw [show ((ds,(0:Fin k→ℝ)):ℝ×(Fin k→ℝ))=ds•(1,0) by simp,
      mSm,hu];simp [Dfb]
  · have ca:HFD (fun v:Fin k→ℝ=>a8 (0,v)) (q3n a1) 0:=by
      have ch:HFD (writtenInExtChartAt 𝓘(ℝ,Fin k→ℝ) (mH k) 0 fun s=>q2i k s•a1) (q3n a1) 0 :=
        HasFDerivWithinAt.hasFDerivAt (q3o a5 a1).2 (by simp [range_id])
      exact ch.congr_of_eventuallyEq
        (Eventually.of_forall fun v=>by
          change a0 (q2i k v•α 0)=(ecH k (q2i k 0•a1)) (q2i k v•a1);simp only [aj,q2j,oSm];rfl)
    have bz:HFD (fun v:Fin k→ℝ=>a8 (0,v)) ((fderiv ℝ a8 (0,0)).comp (ContinuousLinearMap.inr ℝ _ _)) 0 :=
      az.hasFDerivAt.comp 0 (hasFDerivAt_prodMk_right 0 0)
    simpa [Dfb] using dCF (bz.unique ca) dv
 have ao:Injective Dfb:=by
  rw [injective_iff_map_eq_zero];rintro ⟨ds,dv⟩ h0;dsimp only [Dfb] at h0
  simp only [_root_.add_apply,cSR,ContinuousLinearMap.coe_fst',cCA,ContinuousLinearMap.coe_snd'] at h0;have bs:ds=0:=by
    have:=cAg (fun u=>gm.g a1 ax u) h0;simp [cp,ci] at this;exact this
  rw [bs,zSm,zAd] at h0;exact Prod.ext bs (av (h0.trans (mZr _).symm))
 have be:Module.finrank ℝ (ℝ×(Fin k→ℝ))=Module.finrank ℝ (Euc k):=by
  simp [add_comm]
 let c6:(ℝ×(Fin k→ℝ))≃L[ℝ]Euc k :=
  (LinearEquiv.ofBijective Dfb.toLinearMap ⟨ao,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank be).1 ao⟩).toContinuousLinearEquiv
 have aw:HasStrictFDerivAt a8 (c6:_→L[ℝ]Euc k) (0,0):=by
  have hs:=(ap.contDiffAt (b2.mem_nhds as)).hasStrictFDerivAt one_ne_zero;rwa [bk.fderiv] at hs
 have bf:a8 '' Wfb∈nhds al:=by
  have cq:a8 (0,0)=al:=by simp [a8,q2j,aj,al]
  rw [← cq,← aw.map_nhds_eq_of_equiv];exact Filter.image_mem_map (b2.mem_nhds as)
 have c8:=(b6.eventually ((oES (I:=mH k) a1).mem_nhds (mES a1))).and (((cEA (I:=mH k) a1).tendsto.comp b6).eventually bf)
 obtain ⟨ae,cb⟩:=Filter.eventually_atTop.1 c8
 have bt:∀ j≥ae,∃ (τ : ℝ) (g:Trs k),
    |τ - tn (φ j)| < y∧0<τ∧e τ=g•a1:=by
  intro j hj;obtain ⟨d4,⟨s,v⟩,a2,ck⟩:=cb j hj;let g:=q2i k v;have ba:e (tn (φ j))=g•α s:=a0.injOn d4 a2.2 ck.symm;have df:1≤tn (φ j):=bb (φ j)
  have ag : |s| < y:=abs_lt.2 a2.1;let x:=e (tn (φ j));have c7:l (tn (φ j))=(q2x g (α s) (ac s):Euc k) ∨l (tn (φ j)) = -(q2x g (α s) (ac s):Euc k):=by
    have bp:x∈q43 k W :=
      ((a4 (tn (φ j)+1) (by linarith)).mem_int_reg (tn (φ j)) ⟨by linarith,by linarith⟩).2
    have da:=(a4 (tn (φ j)+1) (by linarith)).unit (tn (φ j)) ⟨by linarith,by linarith⟩
    have d1:=(a4 (tn (φ j)+1) (by linarith)).orth (tn (φ j)) ⟨by linarith,by linarith⟩
    obtain ⟨rx,_,_,cz,c0,_,_,b5,_,_,_,bd⟩ :=q4z a5 gm bp (l (tn (φ j))) da d1;let ex:=ecH k x
    have bg:∀ u,tcH k x (ex.symm (ex x))
        (ex.symm (ex x)) u=u:=fun u=>by
      rw [ex.left_inv (mES x)];exact tCS (mES x)
    have d:=am.smul a5 g;have cj:s∈Icc (-y) y:=⟨a2.1.1.le,a2.1.2.le⟩
    have:=bd (ex x) ⟨mCS c0.le,eTR x (mET x)⟩ (q2x g (α s) (ac s))
      (by
          have h1:tcH k x (ex.symm (ex x)) (ex.symm (ex x)) (q2x g (α s) (ac s))=q2x g (α s) (ac s):=bg _
          have h2:ex.symm (ex x)=g•α s:=(ex.left_inv (mES x)).trans ba
          change gm.g (ex.symm (ex x)) (tcH k x (ex.symm (ex x)) (ex.symm (ex x)) (q2x g (α s) (ac s)))
            (tcH k x (ex.symm (ex x)) (ex.symm (ex x)) (q2x g (α s) (ac s)))=1
          rw [h1,h2];exact d.unit s cj)
      (fun w=>by
        have h1:tcH k x (ex.symm (ex x)) (ex.symm (ex x)) (q2x g (α s) (ac s))=q2x g (α s) (ac s):=bg _
        have h2:ex.symm (ex x)=g•α s:=(ex.left_inv (mES x)).trans ba;rw [h1,h2];exact d.orth s cj w)
    rw [b5] at this;exact this.imp Eq.symm (fun h=>by rw [h];exact (neg_neg _).symm)
  have d:=am.smul a5 g;rcases c7 with au | ah
  ·
    refine ⟨tn (φ j) - s,g,by
      simpa [abs_neg] using ag,
      by linarith [abs_lt.1 ag,a3], ?_⟩
    rcases le_total 0 s with ak | ak
    · have h1:q55 gm 0 s (fun u=>e (tn (φ j) - u))
          (fun u=>-(l (tn (φ j) - u))):=by
        have:=((a4 (tn (φ j)+1) (by linarith)).toSeg ad
          (by linarith [a2.1.2,a3]:0≤tn (φ j) - s) (by linarith:tn (φ j) - s≤tn (φ j)) (by linarith)).rev
        convert this using 1;ring
      have h2:q55 gm 0 s (fun u=>g•α (s - u)) (fun u=>-(q2x g (α (s - u)) (ac (s - u)))):=by
        have:=(q55.mk ak
          (fun u hu=>d.reg u ⟨by linarith [hu.1],hu.2.trans a2.1.2.le⟩) (fun u hu=>(d.deriv u ⟨by linarith [hu.1],hu.2.trans a2.1.2.le⟩).mono
            fun q hq=>⟨by linarith [hq.1],hq.2.trans a2.1.2.le⟩)
          (d.cont_bundle.mono fun q hq=>⟨by linarith [hq.1],hq.2.trans a2.1.2.le⟩) (fun u hu=>d.unit u ⟨by linarith [hu.1],hu.2.trans a2.1.2.le⟩)
          (fun u hu=>d.orth u ⟨by linarith [hu.1],hu.2.trans a2.1.2.le⟩)).rev
        rwa [sZe] at this
      have he:=q57 a5 gm h1 h2 (by simpa using ba)
        (by
            have h0:s - 0=s:=sZe s;change -(l (tn (φ j) - 0)) = -(q2x g (α (s - 0)) (ac (s - 0)));rw [sZe,h0];exact cAg Neg.neg au)
        s ⟨ak,by linarith⟩
      simpa [aj] using he.1
    · have bv:0 ≤ -s:=neg_nonneg.2 ak;have h1:q55 gm 0 (-s) (fun u=>e (u+tn (φ j))) (fun u=>l (u+tn (φ j))):=by
        have:=((a4 (tn (φ j)+2) (by linarith)).toSeg ad (by linarith)
          (by linarith:tn (φ j)≤tn (φ j) - s) (by linarith [a2.1.1,a3])).shift (tn (φ j))
        rw [sSf] at this;convert this using 1;ring
      have h2:q55 gm 0 (-s) (fun u=>g•α (u+s)) (fun u=>q2x g (α (u+s)) (ac (u+s))):=by
        have:=(q55.mk ak
          (fun u hu=>d.reg u ⟨a2.1.1.le.trans hu.1,by linarith [hu.2]⟩) (fun u hu=>(d.deriv u ⟨a2.1.1.le.trans hu.1,by linarith [hu.2]⟩).mono
            fun q hq=>⟨a2.1.1.le.trans hq.1,by linarith [hq.2]⟩)
          (d.cont_bundle.mono fun q hq=>⟨a2.1.1.le.trans hq.1,by linarith [hq.2]⟩) (fun u hu=>d.unit u ⟨a2.1.1.le.trans hu.1,by linarith [hu.2]⟩)
          (fun u hu=>d.orth u ⟨a2.1.1.le.trans hu.1,by linarith [hu.2]⟩)).shift s
        rwa [sSf,zero_sub] at this
      have he:=q57 a5 gm h1 h2 (by simpa using ba)
        (by
            have h0:0+s=s:=zAd s;change l (0+tn (φ j))=q2x g (α (0+s)) (ac (0+s));rw [zAd,h0];exact au)
        (-s) ⟨bv,le_rfl⟩
      simpa [aj,sub_eq_add_neg,add_comm] using he.1
  ·
    refine ⟨tn (φ j)+s,g,by
      simpa using ag,
      by linarith [abs_lt.1 ag,a3], ?_⟩
    rcases le_total 0 s with ak | ak
    · have h1:q55 gm 0 s (fun u=>e (u+tn (φ j)))
          (fun u=>l (u+tn (φ j))):=by
        have:=((a4 (tn (φ j)+2) (by linarith)).toSeg ad (by linarith)
          (by linarith:tn (φ j)≤tn (φ j)+s) (by linarith [a2.1.2,a3])).shift (tn (φ j))
        rw [sSf] at this;convert this using 1;ring
      have h2:q55 gm 0 s (fun u=>g•α (s - u)) (fun u=>-(q2x g (α (s - u)) (ac (s - u)))):=by
        have:=(q55.mk ak
          (fun u hu=>d.reg u ⟨by linarith [hu.1],hu.2.trans a2.1.2.le⟩) (fun u hu=>(d.deriv u ⟨by linarith [hu.1],hu.2.trans a2.1.2.le⟩).mono
            fun q hq=>⟨by linarith [hq.1],hq.2.trans a2.1.2.le⟩)
          (d.cont_bundle.mono fun q hq=>⟨by linarith [hq.1],hq.2.trans a2.1.2.le⟩) (fun u hu=>d.unit u ⟨by linarith [hu.1],hu.2.trans a2.1.2.le⟩)
          (fun u hu=>d.orth u ⟨by linarith [hu.1],hu.2.trans a2.1.2.le⟩)).rev
        rwa [sZe] at this
      have he:=q57 a5 gm h1 h2 (by simpa using ba)
        (by
            have h0:s - 0=s:=sZe s;change l (0+tn (φ j)) = -(q2x g (α (s - 0)) (ac (s - 0)));rw [zAd,h0];exact ah)
        s ⟨ak,le_rfl⟩
      simpa [aj,add_comm] using he.1
    · have bv:0 ≤ -s:=neg_nonneg.2 ak;have h1:q55 gm 0 (-s) (fun u=>e (tn (φ j) - u)) (fun u=>-(l (tn (φ j) - u))):=by
        have:=((a4 (tn (φ j)+1) (by linarith)).toSeg ad
          (by linarith [a2.1.1,a3]:0≤tn (φ j)+s) (by linarith:tn (φ j)+s≤tn (φ j)) (by linarith)).rev
        convert this using 1;ring
      have h2:q55 gm 0 (-s) (fun u=>g•α (u+s)) (fun u=>q2x g (α (u+s)) (ac (u+s))):=by
        have:=(q55.mk ak
          (fun u hu=>d.reg u ⟨a2.1.1.le.trans hu.1,by linarith [hu.2]⟩) (fun u hu=>(d.deriv u ⟨a2.1.1.le.trans hu.1,by linarith [hu.2]⟩).mono
            fun q hq=>⟨a2.1.1.le.trans hq.1,by linarith [hq.2]⟩)
          (d.cont_bundle.mono fun q hq=>⟨a2.1.1.le.trans hq.1,by linarith [hq.2]⟩) (fun u hu=>d.unit u ⟨a2.1.1.le.trans hu.1,by linarith [hu.2]⟩)
          (fun u hu=>d.orth u ⟨a2.1.1.le.trans hu.1,by linarith [hu.2]⟩)).shift s
        rwa [sSf,zero_sub] at this
      have he:=q57 a5 gm h1 h2 (by simpa using ba)
        (by
            have h0:0+s=s:=zAd s;change -(l (tn (φ j) - 0))=q2x g (α (0+s)) (ac (0+s));rw [sZe,h0,ah];exact neg_neg _)
        (-s) ⟨bv,by linarith⟩
      simpa [aj] using he.1
 obtain ⟨c,cl,bu,a6,b4⟩:=bt ae le_rfl;obtain ⟨b,co,c4,_,b3⟩:=bt (ae+1) (Nat.le_succ ae);have de:(1:ℝ)≤tn (φ (ae+1)) - tn (φ ae):=by
  linarith [b9 (φ ae) (φ (ae+1)) (cn (Nat.lt_succ_self ae))]
 have cr:c<b:=by
  rw [abs_lt] at bu c4;linarith [a3]
 let g:=co*cl⁻¹;have aa:e b=g•e c:=by
  rw [b3,b4];dsimp [g];rw [← mul_smul,mul_assoc,inv_mul_cancel,mOn]
 let Tbig:=b+2;have d6:0<Tbig:=by dsimp [Tbig];linarith
 have ab:=a4 Tbig d6;have bn:l b=(q2x g (e c) (l c):Euc k) ∨l b = -(q2x g (e c) (l c):Euc k):=by
  have cd:e b∈q43 k W :=
    (ab.mem_int_reg b ⟨by linarith,by dsimp [Tbig];linarith⟩).2
  have cx:=ab.unit b ⟨by linarith,by dsimp [Tbig];linarith⟩
  have d0:=ab.orth b ⟨by linarith,by dsimp [Tbig];linarith⟩
  obtain ⟨rx,_,_,cz,c0,_,_,b5,_,_,_,bd⟩ :=q4z a5 gm cd (l b) cx d0;let ex:=ecH k (e b)
  have bg:∀ u,tcH k (e b) (ex.symm (ex (e b)))
      (ex.symm (ex (e b))) u=u:=fun u=>by
    rw [ex.left_inv (mES _)];exact tCS (mES _)
  have:=bd (ex (e b)) ⟨mCS c0.le,eTR _ (mET _)⟩ (q2x g (e c) (l c))
    (by
        have h1:tcH k (e b) (ex.symm (ex (e b))) (ex.symm (ex (e b))) (q2x g (e c) (l c))=q2x g (e c) (l c):=bg _
        have h2:ex.symm (ex (e b))=g•e c :=(ex.left_inv (mES _)).trans aa
        change gm.g (ex.symm (ex (e b))) (tcH k (e b) (ex.symm (ex (e b))) (ex.symm (ex (e b))) (q2x g (e c) (l c))) (tcH k (e b) (ex.symm (ex (e b)))
            (ex.symm (ex (e b))) (q2x g (e c) (l c)))=1
        rw [h1,h2,gm.inv];exact ab.unit c ⟨a6.le,by dsimp [Tbig];linarith⟩)
    (fun w=>by
      have h1:tcH k (e b) (ex.symm (ex (e b))) (ex.symm (ex (e b))) (q2x g (e c) (l c))=q2x g (e c) (l c):=bg _
      have h2:ex.symm (ex (e b))=g•e c :=(ex.left_inv (mES _)).trans aa;rw [h1,h2,← q3q a5,gm.inv];exact ab.orth c ⟨a6.le,by dsimp [Tbig];linarith⟩ w)
  rw [b5] at this;exact this.imp Eq.symm (fun h=>by rw [h];exact (neg_neg _).symm)
 rcases bn with au | ah
 ·
  have h1:q55 gm 0 c (fun u=>e (b - u)) (fun u=>-(l (b - u))):=by
    have:=(ab.toSeg ad (by linarith:0≤b - c) (by linarith:b - c≤b)
      (by dsimp [Tbig];linarith)).rev
    convert this using 1;ring
  have h2:q55 gm 0 c (fun u=>g•e (c - u)) (fun u=>q2x g (e (c - u)) (-(l (c - u)))):=by
    simpa only [sZe] using
      ((ab.toSeg ad le_rfl a6.le (by dsimp [Tbig];linarith)).rev).smul a5 g
  have he:=q57 a5 gm h1 h2 (by simpa using aa)
    (by
        have h0:c - 0=c:=sZe c;have d9:b - 0=b:=sZe b;change -(l (b - 0))=q2x g (e (c - 0)) (-(l (c - 0)))
        rw [d9,h0];exact (cAg Neg.neg au).trans ((q2x g (e c)).map_neg _).symm)
    c ⟨a6.le,by linarith⟩
  have bw:e (b - c)∈(mH k).boundary W:=by
    have hp:e (b - c)=g•e 0:=by simpa only [sSf] using he.1
    rw [hp,ab.init,bl,← d5.2.2.1];exact ⟨_,rfl⟩
  have cg:e (b - c)∈(mH k).interior W :=
    (ab.mem_int_reg (b - c) ⟨by linarith,by dsimp [Tbig];linarith⟩).1
  exact Set.disjoint_left.1 (mH k).disjoint_interior_boundary cg bw
 ·
  let tm:=(c+b)/2
  have h1:=(ab.toSeg ad (by dsimp [tm];linarith:0≤tm)
    (by dsimp [tm];linarith:tm≤b) (by dsimp [Tbig];linarith)).rev
  have h2:q55 gm 0 (b - tm) (fun u=>g•e (u+c)) (fun u=>q2x g (e (u+c)) (l (u+c))):=by
    have:=((ab.toSeg ad a6.le (by dsimp [tm];linarith:c≤tm)
      (by dsimp [Tbig,tm];linarith)).smul a5 g).shift c
    rwa [sSf,show tm - c=b - tm by dsimp [tm];ring] at this
  have he:=q57 a5 gm h1 h2 (by simpa using aa)
    (by
        have h0:0+c=c:=zAd c;rw [sZe,h0,ah];exact neg_neg _)
    (b - tm) ⟨by dsimp [tm];linarith,le_rfl⟩
  have c3:e tm=g•e tm:=by
    have h:=he.1;rwa [show b - (b - tm)=tm by ring,show b - tm+c=tm by dsimp [tm];ring] at h
  have cw:g=1:=b0 tm (by dsimp [tm];linarith) g c3.symm
  have cf : -(l tm)=(q2x g (e tm) (l tm):Euc k):=by
    have hv:=he.2;rw [show b - (b - tm)=tm by ring,show b - tm+c=tm by dsimp [tm];ring] at hv
    exact hv
  rw [cw,show (q2x (1:Trs k) (e tm) (l tm):Euc k)=l tm from dCF (q2y _) _] at cf;have h0:l tm=0:=by
    refine PiLp.ext fun i => ?_;have hi : -(l tm).ofLp i=(l tm).ofLp i:=cAg (fun a:Euc k=>a.ofLp i) cf;change (l tm).ofLp i=0;linarith
  have hu:=ab.unit tm ⟨by dsimp [tm];linarith,by dsimp [Tbig,tm];linarith⟩
  rw [h0,mZr] at hu;exact zero_ne_one hu
lemma exists_singular_hit_by_orthTraj [T2Space W] [CmpS W] (r:CMD ((tM k).prod (mH k)) (mH k) ∞ (fun p:Trs k×W=>p.1•p.2))
   {ι : Trs k→W} (ab:IBI k ι) (c:∀ g h:Trs k,g•ι h=ι (g*h))
   {N:ℕ}
   {Φ : (x:W)→(TSH k x×(Fin N→ℝ))≃L[ℝ](Fin ((1+k)+N)→ℝ)} (aq:ISF k N Φ)
   (gm:q37 k W) :
   ∃ a:W,a∈(mH k).interior W ∧a∉q43 k W ∧a∈closure (q44 k W) ∧ ∀ Ω : Set W,IsOpen Ω→a∈Ω → ∃ (T b:ℝ) (γ : ℝ→W) (a8:ℝ→Euc k),q4v ι gm T γ a8∧b∈Ioo 0 T ∧
      γ b∈Ω∧γ b∈q44 k W:=by
 have:SecondCountableTopology W:=q2h k W;have ⟨hreg1,_,_⟩:=q47 r ab c 1;let ST:Set ℝ:={T:ℝ | ∃ (γ : ℝ→W) (a8:ℝ→Euc k),q4v ι gm T γ a8}
 obtain ⟨ar,ao,ad,aa⟩:=q5c r ab c gm;have ap:ST.Nonempty:=⟨ar,ao,ad,aa⟩;classical
 let aw:ℝ→ℝ:=fun t =>
   if h:∃ T∈ST,t∈Ico 0 T then Classical.choose h else ar
 let a3:ℝ→W:=fun t =>
   if h:∃ T∈ST,t∈Ico 0 T then
    Classical.choose (Classical.choose_spec h).1 t
   else ι 1
 let a2:ℝ→Euc k:=fun t =>
   if h:∃ T∈ST,t∈Ico 0 T then
    Classical.choose (Classical.choose_spec (Classical.choose_spec h).1) t
   else 0
 let _:=aw;have au:∀ {T:ℝ} {γ : ℝ→W} {a8:ℝ→Euc k},q4v ι gm T γ a8 → ∀ t∈Ico 0 T,a3 t=γ t∧a2 t=a8 t:=by
   intro T γ a8 a6 t z;have az:∃ T'∈ST,t∈Ico 0 T':=⟨T,⟨γ,a8,a6⟩,z⟩;simp only [a3,a2,dPo az];have ⟨hT'_mem,ht'⟩:=Classical.choose_spec az
   have b1:=Classical.choose_spec (Classical.choose_spec hT'_mem);exact q5d r ab c gm b1 a6 t ⟨z.1,lt_min ht'.2 z.2⟩
 have ac:∀ {L:ℝ},0<L→(∀ t∈Ico 0 L,∃ T∈ST,t∈Ico 0 T) →q4v ι gm L a3 a2:=by
   intro L hL b0;have af:∀ t∈Ico 0 L,∃ T > t,q4v ι gm T a3 a2:=fun t z=>by
    obtain ⟨T,⟨γ,a8,a6⟩,ax⟩:=b0 t z;have av:0<min T L:=lt_min a6.hT hL
    have a5:∀ s∈Ico 0 (min T L),a3 s=γ s∧a2 s=a8 s :=fun s hs=>au a6 s ⟨hs.1,hs.2.trans_le (mLL _ _)⟩
    refine ⟨min T L,lt_min ax.2 z.2,av,(a5 0 ⟨le_rfl,av⟩).1.trans a6.init,
     by rw [(a5 0 ⟨le_rfl,av⟩).2];exact a6.inward,
     fun s hs=>by rw [(a5 s ⟨hs.1.le,hs.2⟩).1];exact a6.mem_int_reg s ⟨hs.1,hs.2.trans_le (mLL _ _)⟩,
     fun s hs=>by
      rw [(a5 s hs).2]
      exact ((a6.deriv s ⟨hs.1,hs.2.trans_le (mLL _ _)⟩).mono (Ico_subset_Ico_right (mLL _ _))).congr_of_eventuallyEq
       (by filter_upwards [sMN] with u hu;exact (a5 u hu).1) (a5 s hs).1,
     (a6.cont_bundle.mono (Ico_subset_Ico_right (mLL _ _))).congr fun s hs=>congrArg₂ (Bundle.TotalSpace.mk' (Euc k)) (a5 s hs).1 (a5 s hs).2,
     fun s hs=>by rw [(a5 s hs).1,(a5 s hs).2];exact a6.unit s ⟨hs.1,hs.2.trans_le (mLL _ _)⟩,
     fun s hs v=>by rw [(a5 s hs).1,(a5 s hs).2];exact a6.orth s ⟨hs.1,hs.2.trans_le (mLL _ _)⟩ v⟩
   obtain ⟨T0,_,h0⟩:=af 0 ⟨le_rfl,hL⟩
   refine ⟨hL,h0.init,h0.inward,
    fun t z=>by obtain ⟨T',l,h'⟩:=af t ⟨z.1.le,z.2⟩;exact h'.mem_int_reg t ⟨z.1,l⟩,
    fun t z=>by
     obtain ⟨T',l,h'⟩:=af t z;exact (h'.deriv t ⟨z.1,l⟩).mono_of_mem_nhdsWithin (fSu (iMN _ (Iio_mem_nhds l)) fun u hu=>⟨hu.1.1,hu.2⟩),
    fun t z=>by
     obtain ⟨T',l,h'⟩:=af t z;exact (h'.cont_bundle t ⟨z.1,l⟩).mono_of_mem_nhdsWithin (fSu (iMN _ (Iio_mem_nhds l)) fun u hu=>⟨hu.1.1,hu.2⟩),
    fun t z=>by obtain ⟨T',l,h'⟩:=af t z;exact h'.unit t ⟨z.1,l⟩,
    fun t z=>by obtain ⟨T',l,h'⟩:=af t z;exact h'.orth t ⟨z.1,l⟩⟩
 by_cases am:BddAbove ST
 ·
   let L:=sSup ST;have hL:0<L:=lTL aa.hT (le_csSup am ⟨ao,ad,aa⟩);have a9:q4v ι gm L a3 a2:=ac hL fun t z=>by
    obtain ⟨T,b4,ax⟩:=exists_lt_of_lt_csSup ap z.2;exact ⟨T,b4,z.1,ax⟩
   let tn:ℕ→ℝ:=fun n=>L - L/((n:ℝ)+2);have a7:∀ n:ℕ,tn n∈Ioo 0 L:=fun n=>by
    have hd:(0:ℝ)<L/((n:ℝ)+2):=dPs hL (by positivity)
    have b5:L/((n:ℝ)+2)<L:=by
     rw [div_lt_iff₀ (by positivity)];nlinarith
    exact ⟨by linarith,by linarith⟩
   have al:Tendsto tn atTop (nhds L):=by
    have h0:Tendsto (fun n:ℕ=>L/((n:ℝ)+2)) atTop (nhds 0) :=tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
    simpa [tn] using tendsto_const_nhds.sub h0
   obtain ⟨a,_, φ,ai,f⟩ :=isCompact_univ.isSeqCompact (fun n=>mem_univ (a3 (tn n)))
   have an:Tendsto a3 (nhdsWithin L (Iio L)) (nhds a) :=q5g hreg1 gm a9 a7 al ai f;have e:a∉(mH k).boundary W :=fun hb=>q5f r ab c aq gm a9 hb an
   have d:a∈(mH k).interior W :=((mH k).isInteriorPoint_or_isBoundaryPoint a).resolve_right e
   have q:a∉q43 k W :=q5h r hreg1 gm hL a9 an d (fun _ h=>h) am rfl
   have a4:a∈closure (q44 k W) :=mem_closure_of_tendsto f (Eventually.of_forall fun n =>q5e r ab c aq gm a9 ⟨(a7 (φ n)).1.le,(a7 (φ n)).2⟩)
   refine ⟨a,d,q,a4,fun Ω aj ah => ?_⟩;obtain ⟨b,as,ak⟩ :=((an.eventually (aj.mem_nhds ah)).and (Ioo_mem_nhdsLT hL)).exists
   exact ⟨L,b,a3,a2,a9,ak,as,q5e r ab c aq gm a9 ⟨ak.1.le,ak.2⟩⟩
 · have a0:∀ T > 0,q4v ι gm T a3 a2:=fun T hT =>
    ac hT fun t z=>by
     obtain ⟨T',ay,b3⟩:=not_bddAbove_iff.1 am T;exact ⟨T',ay,z.1,lTr z.2 b3⟩
   let tn:ℕ→ℝ:=fun n=>(n:ℝ)+1;obtain ⟨a,_, φ,ai,f⟩ :=isCompact_univ.isSeqCompact (fun n=>mem_univ (a3 (tn n)))
   have a1:∀ n:ℕ,1≤tn n:=fun n=>by dsimp [tn];linarith [Nat.cast_nonneg (α:=ℝ) n]
   have ag:∀ m n:ℕ,m<n→tn m+1≤tn n:=fun m n b2=>by
    have b6:(m:ℝ)+1≤(n:ℝ):=by exact_mod_cast Nat.succ_le_of_lt b2
    dsimp [tn];linarith
   have y:∀ t≥0,a3 t∈q44 k W:=fun t z =>
    q5e r ab c aq gm (a0 (t+1) (by linarith)) ⟨z,by linarith⟩
   have a4:a∈closure (q44 k W) :=mem_closure_of_tendsto f (Eventually.of_forall fun n =>
     y _ (by linarith [a1 (φ n)]))
   have e:a∉(mH k).boundary W :=q5i r ab c hreg1 gm a0 a1 f;have d:a∈(mH k).interior W :=((mH k).isInteriorPoint_or_isBoundaryPoint a).resolve_right e
   have q:a∉q43 k W :=q5j r ab c hreg1 gm a0 y a1 ag ai f d;refine ⟨a,d,q,a4,fun Ω aj ah => ?_⟩;obtain ⟨j,hj⟩:=(f.eventually (aj.mem_nhds ah)).exists
   let b:=tn (φ j);have ae:0<b:=lTL zero_lt_one (a1 (φ j))
   exact ⟨b+1,b,a3,a2,a0 (b+1) (by linarith),
    ⟨ae,by linarith⟩,hj,y b ae.le⟩
def q5k (z:ℝ×ℝ):ℝ:=Real.sqrt (z.1^2+z.2^2)
lemma q5l:Continuous q5k :=Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))
def q5m (z:ℝ×ℝ):Circle :=
 if h:0<q5k z then
  ⟨⟨z.1/q5k z,z.2/q5k z⟩,by
   change (⟨z.1/q5k z,z.2/q5k z⟩:ℂ)∈Metric.sphere 0 1;rw [mem_sphere_zero_iff_norm,Complex.norm_def,Complex.normSq_mk]
   have b:q5k z^2=z.1^2+z.2^2:=Real.sq_sqrt (by positivity)
   have c:q5k z≠0:=h.ne';have a:z.1/q5k z*(z.1/q5k z)+z.2/q5k z*(z.2/q5k z)=1:=by
    field_simp;linarith
   rw [a,Real.sqrt_one]⟩
 else 1
lemma q5n:ContinuousOn q5m {z:ℝ×ℝ | 0<q5k z}:=by
 intro z₀ (hz₀:0<q5k z₀)
 have b:ContinuousAt (fun z:ℝ×ℝ=>(⟨z.1/q5k z,z.2/q5k z⟩:ℂ)) z₀ :=Complex.equivRealProdCLM.symm.continuous.continuousAt.comp
   ((continuous_fst.continuousAt.div q5l.continuousAt hz₀.ne').prodMk (continuous_snd.continuousAt.div q5l.continuousAt hz₀.ne'))
 have a:IsOpen {z:ℝ×ℝ | 0<q5k z}:=isOpen_lt cCt q5l;rw [cWA (a.mem_nhds hz₀)]
 exact Topology.IsInducing.subtypeVal.continuousAt_iff.2
  (b.congr (fSu (a.mem_nhds hz₀) fun z (hz:0<q5k z)=>by
   change _=((q5m z:Circle):ℂ);rw [show q5m z=⟨_,_⟩ from dPo hz]))
lemma q5o (a:ℝ) : q5m (Real.cos (2*rPi*a),Real.sin (2*rPi*a)) =Circle.exp (2*rPi*a):=by
 have b:q5k (Real.cos (2*rPi*a),Real.sin (2*rPi*a))=1:=by
  dsimp [q5k];rw [rCS,Real.sqrt_one]
 apply sEx;have c:0<q5k (Real.cos (2*rPi*a),Real.sin (2*rPi*a)):=by rw [b];norm_num
 rw [show q5m (Real.cos (2*rPi*a),Real.sin (2*rPi*a))=⟨_,_⟩ from dPo c];simp only [b,div_one,Circle.coe_exp,Complex.exp_mul_I]
 rw [← Complex.ofReal_cos,← Complex.ofReal_sin]
 exact Complex.ext
  (by
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im];ring)
  (by
    simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im];ring)
lemma q5p {k:ℕ} {W:Type u} [TopS W] [ChS (Half k) W] [IsMf (mH k) ∞ W] {X:Type} [TopS X] {S:Set X}
  {f:X→W} {c:X→ℝ} {u:X→Euc k} (j:ContinuousOn c S)
  (h:ContinuousOn (fun a=>(⟨f a,u a⟩:TBH k W)) S) :
  ContinuousOn (fun a=>(⟨f a,c a•u a⟩:TBH k W)) S:=by
 intro b e;let d:=trivializationAt (Euc k) (TSH k) (f b);have m:(⟨f b,c b•u b⟩:TBH k W)∈d.source :=d.mem_source.2 (mCh (Half k) (f b))
 have g:ContinuousWithinAt f S b :=(fCP (Euc k) (TSH k)).continuousAt.comp_continuousWithinAt (h b e)
 refine (d.continuousWithinAt_iff_continuousWithinAt_comp_left (f:=fun a=>(⟨f a,c a•u a⟩:TBH k W)) m (fSu (g.tendsto.eventually
   (d.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ _))) fun _ n=>d.mem_source.2 n)).2
  (g.prodMk ?_)
 have l:ContinuousWithinAt (fun a=>c a•(d ⟨f a,u a⟩).2) S b :=(j b e).smul (continuous_snd.continuousAt.comp_continuousWithinAt
   ((d.continuousOn.continuousAt (d.open_source.mem_nhds (d.mem_source.2 (mCh (Half k) _)))).comp_continuousWithinAt (h b e)))
 exact l.congr (fun a _=>(tcH k (f a) (f b) (f a)).map_smul (c a) (u a)) ((tcH k (f b) (f b) (f b)).map_smul (c b) (u b))
lemma q5q {k:ℕ} {W:Type u} [TopS W] [ChS (Half k) W] [IsMf (mH k) ∞ W] {X:Type} [TopS X] {S:Set X}
  {f:X→W} {u v:X→Euc k} (g:ContinuousOn (fun a=>(⟨f a,u a⟩:TBH k W)) S)
  (h:ContinuousOn (fun a=>(⟨f a,v a⟩:TBH k W)) S) :
  ContinuousOn (fun a=>(⟨f a,u a+v a⟩:TBH k W)) S:=by
 intro b d;let c:=trivializationAt (Euc k) (TSH k) (f b);have m:(⟨f b,u b+v b⟩:TBH k W)∈c.source :=c.mem_source.2 (mCh (Half k) (f b))
 have e:ContinuousWithinAt f S b :=(fCP (Euc k) (TSH k)).continuousAt.comp_continuousWithinAt (g b d)
 refine (c.continuousWithinAt_iff_continuousWithinAt_comp_left (f:=fun a=>(⟨f a,u a+v a⟩:TBH k W)) m (fSu (e.tendsto.eventually
   (c.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ _))) fun _ n=>c.mem_source.2 n)).2
  (e.prodMk ?_)
 have j:=continuous_snd.continuousAt.comp_continuousWithinAt ((c.continuousOn.continuousAt
   (c.open_source.mem_nhds (c.mem_source.2 (mCh (Half k) _)))).comp_continuousWithinAt (g b d))
 have l:=continuous_snd.continuousAt.comp_continuousWithinAt ((c.continuousOn.continuousAt
   (c.open_source.mem_nhds (c.mem_source.2 (mCh (Half k) _)))).comp_continuousWithinAt (h b d))
 exact (j.add l).congr (fun a _=>(tcH k (f a) (f b) (f a)).map_add (u a) (v a)) ((tcH k (f b) (f b) (f b)).map_add (u b) (v b))
lemma q5r {k:ℕ} {W:Type u} [TopS W] [ChS (Half k) W] [IsMf (mH k) ∞ W] {X:Type} [TopS X] {S:Set X} {f:X→W} (e:ContinuousOn f S) :
  ContinuousOn (fun a=>(⟨f a,(0:Euc k)⟩:TBH k W)) S:=by
 intro b d;let c:=trivializationAt (Euc k) (TSH k) (f b);have g:(⟨f b,(0:Euc k)⟩:TBH k W)∈c.source :=c.mem_source.2 (mCh (Half k) (f b))
 exact (c.continuousWithinAt_iff_continuousWithinAt_comp_left (f:=fun a=>(⟨f a,(0:Euc k)⟩:TBH k W)) g (fSu ((e b d).tendsto.eventually
   (c.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ _))) fun _ h=>c.mem_source.2 h)).2
  ((e b d).prodMk ((continuousWithinAt_const:ContinuousWithinAt (fun _:X=>(0:Euc k)) S b).congr (fun a _=>(tcH k (f a) (f b) (f a)).map_zero)
    (tcH k (f b) (f b) (f b)).map_zero))
lemma q5s {k:ℕ} {W:Type u} [TopS W] [ChS (Half k) W] [MulA (Trs k) W] (y:1≤k) {a:Fin k→Fin k→ℝ} (g:LinearIndependent ℝ a) (x:W) (u:Euc k)
   (n:u∉LinearMap.range (q3n x).toLinearMap) (m:x∈q43 k W) :
   LinearIndependent ℝ (fun i:Fin (k+1) =>
     if _:i.1=0 then u
     else if _:i.1=1 then rPi⁻¹ • q3n x (a ⟨0,y⟩)
     else q3n x (a ⟨i.1 - 1,by omega⟩)):=by
 let b:=a ⟨0,y⟩;rw [fLI];intro c hc
 have f : ∑ i:Fin (k+1),c i •
     (if _:i.1=0 then u
      else if _:i.1=1 then rPi⁻¹ • q3n x b
      else q3n x (a ⟨i.1 - 1,by omega⟩)) =
     c 0•u+(c ⟨1,by omega⟩*rPi⁻¹)•q3n x b +
       ∑ j∈Finset.univ.filter (fun j:Fin k=>j.1≠0),
         c ⟨j.1+1,by omega⟩•q3n x (a j):=by
   have r:(0:Fin (k+1))≠⟨1,by omega⟩ :=
     fun e=>absurd (cAg Fin.val e) (by norm_num)
   rw [← fAE _ _ (fMu (0:Fin (k+1)))];have a4:(⟨1,by omega⟩:Fin (k+1))∈Finset.univ.erase (0:Fin (k+1)):=by
     simp [r.symm]
   rw [← fAE _ _ a4,add_assoc]
   have a1:(if _:(0:Fin (k+1)).1=0 then u
       else if _:(0:Fin (k+1)).1=1 then rPi⁻¹ • q3n x b
       else q3n x (a ⟨(0:Fin (k+1)).1 - 1,by omega⟩))=u:=rfl
   have a2:(if _:(⟨1,by omega⟩:Fin (k+1)).1=0 then u
       else if _:(⟨1,by omega⟩:Fin (k+1)).1=1 then rPi⁻¹ • q3n x b
       else q3n x (a ⟨1 - 1,by omega⟩))=rPi⁻¹ • q3n x b:=rfl
   rw [a1,a2,smul_smul];congr 2;symm
   refine Finset.sum_bij (fun j _=>(⟨j.1+1,by omega⟩:Fin (k+1)))
     (fun j s=>by
       have q:j.1≠0:=(Finset.mem_filter.1 s).2;refine Finset.mem_erase.2 ⟨fun e => ?_,Finset.mem_erase.2 ⟨fun e => ?_,fMu _⟩⟩
       · have:=cAg Fin.val e;dsimp at this;omega
       · have:=cAg Fin.val e;dsimp at this;omega)
     (fun a9 _ aa _ e=>fEx (by have:=cAg Fin.val e;dsimp at this;omega)) (fun i hi=>by
       have a0:i.1≠1:=fun e=>(Finset.mem_erase.1 hi).1 (fEx e);have z:i.1≠0:=fun e=>(Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1 (fEx e)
       exact ⟨⟨i.1 - 1,by omega⟩,
         Finset.mem_filter.2 ⟨fMu _,by dsimp;omega⟩,
         fEx (by dsimp;omega)⟩)
     (fun j s=>by
       have q:j.1≠0:=(Finset.mem_filter.1 s).2;have a7:¬ j.1+1=0:=by omega
       have a6:¬ j.1+1=1:=by omega
       simp only [dNg a7,dNg a6,Nat.add_sub_cancel])
 have a3:c 0=0:=by
   by_contra a5;apply n
   refine ⟨(-c 0)⁻¹ • ((c ⟨1,by omega⟩*rPi⁻¹)•b +
     ∑ j∈Finset.univ.filter (fun j:Fin k=>j.1≠0),c ⟨j.1+1,by omega⟩•a j), ?_⟩
   change q3n x _=u;simp only [mSm,mAd,map_sum];rw [f] at hc
   have a8:(c ⟨1,by omega⟩*rPi⁻¹)•q3n x b +
       ∑ j∈Finset.univ.filter (fun j:Fin k=>j.1≠0),
         c ⟨j.1+1,by omega⟩•q3n x (a j)=(-c 0)•u:=by
     rw [neg_smul];rw [add_assoc] at hc;exact eq_neg_of_add_eq_zero_right hc
   rw [a8,smul_smul,inv_mul_cancel₀ (neg_ne_zero.2 a5),oSm]
 rw [f,a3,zSm,zAd] at hc;let d:Fin k→ℝ:=fun j=>if j.1=0 then c ⟨1,by omega⟩*rPi⁻¹ else c ⟨j.1+1,by omega⟩
 have l : ∑ j:Fin k,d j•a j=0:=by
   refine m ?_;rw [map_sum,mZr];simp only [mSm];rw [← fAE _ _ (fMu (⟨0,y⟩:Fin k))];have p:d ⟨0,y⟩=c ⟨1,by omega⟩*rPi⁻¹ := if_pos rfl
   rw [p];convert hc using 2;refine fSc (by ext j;simp [Fin.ext_iff]) fun j s => ?_
   have q:j.1≠0:=(Finset.mem_filter.1 s).2;simp only [d,if_neg q]
 have p:=Fintype.linearIndependent_iff.1 g d l;intro i;by_cases z:i.1=0
 · rwa [show i=0 from fEx z]
 · by_cases a0:i.1=1
   · have h:=p ⟨0,y⟩;simp only [d,if_pos rfl] at h;rw [show i=⟨1,by omega⟩ from fEx a0]
     exact (mul_eq_zero.1 h).resolve_right (inv_ne_zero Real.pi_pos.ne')
   · have h:=p ⟨i.1 - 1,by omega⟩
     have t:(⟨i.1 - 1,by omega⟩:Fin k).1≠0:=by dsimp;omega
     simp only [d,if_neg t] at h;rwa [show (⟨i.1 - 1+1,by omega⟩:Fin (k+1))=i from fEx (by dsimp;omega)] at h
def q5t {k:ℕ} {W:Type u} [TopS W] [ChS (Half k) W] [MulA (Trs k) W] (e:1≤k) (b:Fin k→Fin k→ℝ) (z:ℝ×ℝ) (x:W) (a:Euc k) (i:Fin (k+1)):Euc k :=
 let c:=z.1/q5k z;let s:=z.2/q5k z;let d:=rPi⁻¹ • q3n x (b ⟨0,e⟩)
 if _:i.1=0 then c•a - s•d
 else if _:i.1=1 then s•a+c•d
 else q3n x (b ⟨i.1 - 1,by omega⟩)
def q5u {k:ℕ} {W:Type u} [TopS W] [ChS (Half k) W] (N:ℕ) (Φ : (x:W)→(TSH k x×(Fin N→ℝ))≃L[ℝ](Fin ((1+k)+N)→ℝ))
  (x:W) (V:Fin (k+1)→Euc k):Matrix (Fin ((1+k)+N)) (Fin ((1+k)+N)) ℝ :=
 fun l j =>(Fin.addCases (m:=1+k) (n:=N) (motive:=fun _=>Fin ((1+k)+N)→ℝ)
   (fun i:Fin (1+k)=>Φ x (V ⟨i.1,by omega⟩,0)) (fun r:Fin N=>Φ x (0,Pi.single r 1)) j) l
lemma q5v {k:ℕ} {W:Type u} [TopS W] [ChS (Half k) W] [IsMf (mH k) ∞ W] {N:ℕ}
   {Φ : (x:W)→(TSH k x×(Fin N→ℝ))≃L[ℝ](Fin ((1+k)+N)→ℝ)} (a:ISF k N Φ) {S:Set (ℝ×ℝ)} {f:ℝ×ℝ→W}
   {V:ℝ×ℝ→Fin (k+1)→Euc k} (c:ContinuousOn f S) (d:∀ i:Fin (k+1),ContinuousOn (fun z=>(⟨f z,V z i⟩:TBH k W)) S) :
   ContinuousOn (fun z=>q5u N Φ (f z) (V z)) S:=by
 refine continuousOn_pi.2 fun l=>continuousOn_pi.2 fun j => ?_;refine Fin.addCases (fun i:Fin (1+k) => ?_) (fun r:Fin N => ?_) j
 · have b:=(cAp l).comp_continuousOn
    (a.comp_continuousOn ((d ⟨i.1,by omega⟩).prodMk
     (cOC:ContinuousOn (fun _:ℝ×ℝ=>(0:Fin N→ℝ)) S)))
   exact b.congr fun _ _=>by dsimp only [q5u];simp only [Fin.addCases_left];rfl
 · have b:=(cAp l).comp_continuousOn
    (a.comp_continuousOn ((q5r c).prodMk (cOC:ContinuousOn (fun _:ℝ×ℝ=>(Pi.single r 1:Fin N→ℝ)) S)))
   exact b.congr fun _ _=>by dsimp only [q5u];simp only [Fin.addCases_right];rfl
lemma q5w {k:ℕ} {W:Type u} [TopS W] [ChS (Half k) W]
  {N:ℕ} (Φ : (x:W)→(TSH k x×(Fin N→ℝ))≃L[ℝ](Fin ((1+k)+N)→ℝ))
  (x:W) (V:Fin (k+1)→Euc k) (z:LinearIndependent ℝ V) : (q5u N Φ x V).det≠0:=by
 let m:=(1+k)+N;have b:LinearIndependent ℝ (fun j:Fin m=>fun l:Fin m=>q5u N Φ x V l j):=by
  rw [fLI];intro c g
  have e : Φ x (∑ j:Fin m,c j •(Fin.addCases (m:=1+k) (n:=N) (motive:=fun _=>TSH k x×(Fin N→ℝ))
      (fun i:Fin (1+k)=>(V ⟨i.1,by omega⟩,(0:Fin N→ℝ))) (fun r:Fin N=>((0:Euc k),Pi.single r (1:ℝ))) j))=0:=by
   rw [map_sum];simp_rw [mSm];ext l;have p:=cFn g l;simp only [fSA,pSA,Pi.zero_apply] at p ⊢;rw [← p];refine fSc rfl fun j _ => ?_
   refine Fin.addCases (fun i:Fin (1+k) => ?_) (fun r:Fin N => ?_) j
   · dsimp only [q5u];simp only [Fin.addCases_left]
   · dsimp only [q5u];simp only [Fin.addCases_right];rfl
  have a:=(Φ x).injective (e.trans (mZr _).symm);rw [← finSumFinEquiv.sum_comp,Fintype.sum_sum_type] at a
  simp only [finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,Fin.addCases_left,Fin.addCases_right] at a
  have s : ∑ i:Fin (k+1),c (Fin.castAdd N ⟨i.1,by omega⟩)•V i=0:=by
   have h1:(∑ i:Fin (1+k),c (Fin.castAdd N i)•V ⟨i.1,by omega⟩)+0=0:=by
     have t:(∑ i:Fin (1+k),c (Fin.castAdd N i)•(V ⟨i.1,by omega⟩:Euc k)) +
       ∑ r:Fin N,c (Fin.natAdd (1+k) r)•(0:Euc k)=0:=by
      have h:=cAg Prod.fst a;rw [Prod.fst_add,Prod.fst_sum,Prod.fst_sum] at h;exact h
     have hz : ∑ r:Fin N,c (Fin.natAdd (1+k) r)•(0:Euc k)=0 :=fSz fun r _=>smul_zero (c (Fin.natAdd (1+k) r));rwa [hz] at t
   rw [aZe] at h1;rw [← h1];exact Fintype.sum_equiv (finCongr (Nat.add_comm k 1)) _ _ (fun _=>rfl)
  have f : ∑ r:Fin N,c (Fin.natAdd (1+k) r)•(Pi.single r 1:Fin N→ℝ)=0:=by
   have q:=cAg Prod.snd a;simp only [Prod.snd_add,Prod.snd_sum,Prod.snd_zero] at q;simpa using q
  have y:=Fintype.linearIndependent_iff.1 z _ s;intro j
  exact Fin.addCases (fun i:Fin (1+k)=>y ⟨i.1,by omega⟩)
   (fun r:Fin N=>by simpa [Pi.single_apply] using cFn f r) j
 have d:Injective (Matrix.mulVecLin (q5u N Φ x V)):=by
  rw [injective_iff_map_eq_zero];intro c g;ext j;refine Fintype.linearIndependent_iff.1 b c (funext fun l => ?_) j;have p:=cFn g l
  simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Pi.zero_apply,fSA,pSA,sEM] at p ⊢;rw [← p];exact fSc rfl fun _ _=>mul_comm _ _
 intro h0;obtain ⟨c,a0,g⟩:=Matrix.exists_mulVec_eq_zero_iff.2 h0;exact a0 (d (g.trans (mZr (Matrix.mulVecLin (q5u N Φ x V))).symm))
lemma q5x {k:ℕ} {W:Type u} [TopS W] [ChS (Half k) W] [MulA (Trs k) W] (y:1≤k) {b:Fin k→Fin k→ℝ} (f:LinearIndependent ℝ b) (z:ℝ×ℝ) (x:W) (g:Euc k)
   (hr:0<q5k z) (a4:g∉LinearMap.range (q3n x).toLinearMap) (a3:x∈q43 k W) :
   LinearIndependent ℝ (q5t y b z x g):=by
 let d:=b ⟨0,y⟩;let c:=z.1/q5k z;let s:=z.2/q5k z;have a0:c^2+s^2=1:=by
   have ad:q5k z^2=z.1^2+z.2^2:=Real.sq_sqrt (by positivity)
   have aa:q5k z≠0:=hr.ne';dsimp [c,s];field_simp;linarith
 have n:=q5s y f x g a4 a3;rw [fLI];intro a ha
 let p:Fin (k+1)→ℝ:=fun i =>
   if i.1=0 then a 0*c+a ⟨1,by omega⟩*s
   else if i.1=1 then -(a 0*s)+a ⟨1,by omega⟩*c
   else a i
 have r:(0:Fin (k+1))≠⟨1,by omega⟩ :=
   fun e=>absurd (cAg Fin.val e) (by norm_num)
 have t:(⟨1,by omega⟩:Fin (k+1))∈Finset.univ.erase (0:Fin (k+1)):=by
   simp [r.symm]
 have a2 : ∑ i:Fin (k+1),p i •
     (if _:i.1=0 then g
      else if _:i.1=1 then rPi⁻¹ • q3n x d
      else q3n x (b ⟨i.1 - 1,by omega⟩))=0:=by
   rw [← ha];rw [← fAE _ _ (fMu (0:Fin (k+1))),← fAE _ _ t]
   conv_rhs =>rw [← fAE _ _ (fMu (0:Fin (k+1))),← fAE _ _ t]
   rw [← add_assoc,← add_assoc];congr 1
   · have a1:p 0=a 0*c+a ⟨1,by omega⟩*s:=rfl
     have a5:p ⟨1,by omega⟩ = -(a 0*s)+a ⟨1,by omega⟩*c:=rfl
     have a9:q5t y b z x g 0=c•g - s•(rPi⁻¹ • q3n x d):=rfl
     have a6:q5t y b z x g ⟨1,by omega⟩ =
        s•g+c•(rPi⁻¹ • q3n x d):=rfl
     have a7:(if _:(0:Fin (k+1)).1=0 then g
        else if _:(0:Fin (k+1)).1=1 then rPi⁻¹ • q3n x d
        else q3n x (b ⟨(0:Fin (k+1)).1 - 1,by omega⟩))=g:=rfl
     have a8:(if _:(⟨1,by omega⟩:Fin (k+1)).1=0 then g
        else if _:(⟨1,by omega⟩:Fin (k+1)).1=1 then rPi⁻¹ • q3n x d
        else q3n x (b ⟨1 - 1,by omega⟩))=rPi⁻¹ • q3n x d:=rfl
     rw [a1,a5,a9,a6,a7,a8];ext l;simp;ring
   · refine fSc rfl fun i q => ?_;have j:i.1≠1:=fun e=>(Finset.mem_erase.1 q).1 (fEx e)
     have h:i.1≠0:=fun e=>(Finset.mem_erase.1 (Finset.mem_erase.1 q).2).1 (fEx e);simp only [p,q5t,if_neg h,if_neg j,dNg h,dNg j]
 have m:=Fintype.linearIndependent_iff.1 n p a2;have h0:a 0*c+a ⟨1,by omega⟩*s=0:=m 0
 have h1 : -(a 0*s)+a ⟨1,by omega⟩*c=0:=m ⟨1,by omega⟩
 have ab:a 0=0:=by linear_combination -(a 0)*a0+c*h0 - s*h1
 have ac:a ⟨1,by omega⟩=0:=by linear_combination -(a ⟨1,by omega⟩)*a0+s*h0+c*h1
 intro i;by_cases h:i.1=0
 · rwa [show i=0 from fEx h]
 · by_cases j:i.1=1
   · rwa [show i=⟨1,by omega⟩ from fEx j]
   · have q:=m i;simp only [p,if_neg h,if_neg j] at q;exact q
lemma spliced_disk_exists {k:ℕ} {W:Type u} [TopS W] [T2Space W] [ChS (Half k) W] [IsMf (mH k) ∞ W] [MulA (Trs k) W] (hk:1≤k)
  (a7:CMD ((tM k).prod (mH k)) (mH k) ∞ (fun p:Trs k×W=>p.1•p.2))
  {ι : Trs k→W} (dt:IBI k ι) (c7:∀ g h:Trs k,g•ι h=ι (g*h))
  {N:ℕ}
  {Φ : (x:W)→(TSH k x×(Fin N→ℝ))≃L[ℝ](Fin ((1+k)+N)→ℝ)} (d6:ISF k N Φ) (gm:q37 k W)
  {A:Matrix (Fin k) (Fin k) ℤ} {a5 b T e t:ℝ}
  {σ : ℝ×ℝ→W} {a0 a6:ℝ×ℝ→Euc k}
  {n:Trs k} {γ : ℝ→W} {ad:ℝ→Euc k} (az:LinearIndependent ℝ (fun j i:Fin k=>(A i j:ℝ)))
  (de:0<b) (dj:b<a5) (ct:ContinuousOn σ (q4a a5))
  (bi:ContinuousOn (fun z=>(⟨σ z,a0 z⟩:TBH k W)) (q4a a5)) (bg:ContinuousOn (fun z=>(⟨σ z,a6 z⟩:TBH k W)) (q4a a5))
  (bw:∀ (z:ℝ×ℝ),z∈q4a a5→∀ θ : ℝ,
    let ac:Fin k→ℝ:=fun i=>(A i ⟨0,hk⟩:ℝ);let g:=q2i k (θ•ac);let c:=Real.cos (2*rPi*θ);let s:=Real.sin (2*rPi*θ);let z':=(c*z.1 - s*z.2,s*z.1+c*z.2)
    σ z'=g•σ z ∧
    a0 z'=c•(q2x g (σ z) (a0 z):Euc k) - s•(q2x g (σ z) (a6 z):Euc k) ∧
    a6 z'=s•(q2x g (σ z) (a0 z):Euc k)+c•(q2x g (σ z) (a6 z):Euc k))
  (hτ₂_c_eq:(2*b)•a6 (b,0) =rPi⁻¹ • q3n (σ (b,0)) (fun i=>(A i ⟨0,hk⟩:ℝ))) (hfr_li:∀ z∈q4a a5,LinearIndependent ℝ (fun i:Fin (k+1) =>
    if _:i.1=0 then a0 z
    else if _:i.1=1 then a6 z
    else q3n (σ z) (fun l=>(A l ⟨i.1 - 1,by omega⟩:ℝ))))
  (hγ : q4v ι gm T γ ad) (ht_star:e∈Ioo 0 T) (hgc_eq:n⁻¹ • γ e=σ (b,0))
  (hc_reg : σ (b,0)∈q43 k W) (hn_unit:gm.g (σ (b,0)) (q2x n⁻¹ (γ e) (ad e)) (q2x n⁻¹ (γ e) (ad e))=1)
  (hn_orth:∀ v:Fin k→ℝ,gm.g (σ (b,0)) (q2x n⁻¹ (γ e) (ad e)) (q3n (σ (b,0)) v)=0) (hε_sq:t^2=1) (hε_ne:t≠0)
  (hε_pos_ip:0<gm.g (σ (b,0)) ((2*b)•a0 (b,0)) ((-t)•(q2x n⁻¹ (γ e) (ad e):Euc k))) (circleSub:Circle→Trs k) (hcircleSub_cont:Continuous circleSub)
  (hcircleSub_exp:∀ θ : ℝ,circleSub (Circle.exp (2*rPi*θ)) =q2i k (θ•(fun i=>(A i ⟨0,hk⟩:ℝ)))) :
  let al:Fin k→Fin k→ℝ:=fun j i=>(A i j:ℝ);let y:ℝ×ℝ→Trs k:=fun z=>circleSub (q5m z)
  ∃ MD:ℝ×ℝ→Matrix (Fin ((1+k)+N)) (Fin ((1+k)+N)) ℝ,ContinuousOn MD (q4a 1) ∧(∀ z∈q4a 1,(MD z).det≠0) ∧(∀ z∈q4a 1,3/4≤q5k z →
      let s:=e*(4 - 4*q5k z);let Fz:=(y z*n⁻¹)•γ s
      MD z=q5u N Φ Fz (q5t hk al z Fz ((-t)•(q2x (y z*n⁻¹) (γ s) (ad s):Euc k)))):=by
 intro al y;let ac:Fin k→ℝ:=al ⟨0,hk⟩;let d:W:=σ (b,0);let a3:Euc k:=q2x n⁻¹ (γ e) (ad e);have a8:Continuous q5k:=q5l
 have b1:ContinuousOn q5m {z:ℝ×ℝ | 0<q5k z}:=q5n;have c6:=q5o;have ci:=q5s (W:=W) hk az;let a1:=q5t (W:=W) hk al;let a4:=q5u N Φ
 have cw:∀ {X:Type} [TopS X] {S:Set X}
    {f:X→W} {c:X→ℝ} {u:X→Euc k},ContinuousOn c S →
    ContinuousOn (fun a=>(⟨f a,u a⟩:TBH k W)) S →
    ContinuousOn (fun a=>(⟨f a,c a•u a⟩:TBH k W)) S :=
  fun hc hu=>q5p hc hu
 have db:∀ {X:Type} [TopS X] {S:Set X}
    {f:X→W} {u v:X→Euc k},
    ContinuousOn (fun a=>(⟨f a,u a⟩:TBH k W)) S →
    ContinuousOn (fun a=>(⟨f a,v a⟩:TBH k W)) S →
    ContinuousOn (fun a=>(⟨f a,u a+v a⟩:TBH k W)) S :=
  fun hu hv=>q5q hu hv
 have cx:∀ {X:Type} [TopS X] {S:Set X} {f:X→W},ContinuousOn f S →ContinuousOn (fun a=>(⟨f a,(0:Euc k)⟩:TBH k W)) S :=fun hf=>q5r hf;let m:ℕ:=(1+k)+N
 let D:Set (ℝ×ℝ):=q4a 1;let af:Set (ℝ×ℝ):={z∈D | q5k z≤1/2};let ag:Set (ℝ×ℝ):={z∈D | 1/2≤q5k z∧q5k z≤3/4};let ab:Set (ℝ×ℝ):={z∈D | 3/4≤q5k z}
 have bl:IsClosed ((Subtype.val:D→ℝ×ℝ) ⁻¹' af) :=(show ((Subtype.val:D→ℝ×ℝ) ⁻¹' af)={z:D | q5k z.1≤1/2} by
      ext z;exact and_iff_right z.2) ▸
      isClosed_le (a8.comp cSV) cCt
 have bn:IsClosed ((Subtype.val:D→ℝ×ℝ) ⁻¹' ag) :=(show ((Subtype.val:D→ℝ×ℝ) ⁻¹' ag)={z:D | 1/2≤q5k z.1∧q5k z.1≤3/4} by
    ext z;exact and_iff_right z.2) ▸ (isClosed_le cCt (a8.comp cSV)).inter (isClosed_le (a8.comp cSV) cCt)
 have bp:IsClosed ((Subtype.val:D→ℝ×ℝ) ⁻¹' ab) :=(show ((Subtype.val:D→ℝ×ℝ) ⁻¹' ab)={z:D | 3/4≤q5k z.1} by
    ext z;exact and_iff_right z.2) ▸
    isClosed_le cCt (a8.comp cSV)
 have b7:ContinuousOn y {z:ℝ×ℝ | 0<q5k z} :=hcircleSub_cont.comp_continuousOn b1;have cr:∀ {c:ℝ},0<c→∀ z:ℝ×ℝ,c≤q5k z→0<q5k z :=fun hc _ hz=>lTL hc hz
 let aq:ℝ×ℝ→W:=fun z=>σ ((2*b)*z.1,(2*b)*z.2);let ai:ℝ×ℝ→W:=fun z=>y z•d;let ax:ℝ×ℝ→W:=fun z=>(y z*n⁻¹)•γ (e*(4 - 4*q5k z))
 let am:ℝ×ℝ→Fin (k+1)→Euc k:=fun z i =>
  let w:=((2*b)*z.1,(2*b)*z.2)
  if ae:i.1=0 then (2*b)•a0 w
  else if ak:i.1=1 then (2*b)•a6 w
  else q3n (σ w) (al ⟨i.1 - 1,by omega⟩)
 let a2:ℝ→Euc k:=fun r =>
  (3 - 4*r)•((2*b)•a0 (b,0))+(4*r - 2)•((-t)•a3)
 let b9:ℝ×ℝ→Fin (k+1)→Euc k:=fun z =>
  a1 z (ai z) (q2x (y z) d (a2 (q5k z)))
 let bv:ℝ×ℝ→Fin (k+1)→Euc k:=fun z =>
  let s:=e*(4 - 4*q5k z)
  a1 z (ax z) ((-t)•(q2x (y z*n⁻¹) (γ s) (ad s):Euc k))
 let bb:ℝ×ℝ→Matrix (Fin m) (Fin m) ℝ:=fun z=>a4 (aq z) (am z);let ay:ℝ×ℝ→Matrix (Fin m) (Fin m) ℝ:=fun z=>a4 (ai z) (b9 z)
 let b3:ℝ×ℝ→Matrix (Fin m) (Fin m) ℝ:=fun z=>a4 (ax z) (bv z)
 have ap:∀ {S:Set (ℝ×ℝ)} {f:ℝ×ℝ→W} {V:ℝ×ℝ→Fin (k+1)→Euc k},ContinuousOn f S →(∀ i:Fin (k+1),ContinuousOn (fun z=>(⟨f z,V z i⟩:TBH k W)) S) →
    ContinuousOn (fun z=>a4 (f z) (V z)) S:=by
  intro S f V b6 dh;refine continuousOn_pi.2 fun l=>continuousOn_pi.2 fun j => ?_;refine Fin.addCases (fun i:Fin (1+k) => ?_) (fun r:Fin N => ?_) j
  · exact (continuousOn_pi.1 (continuousOn_pi.1 (q5v d6 b6 dh) l)) (Fin.castAdd N i)
  · exact (continuousOn_pi.1 (continuousOn_pi.1 (q5v d6 b6 dh) l)) (Fin.natAdd (1+k) r)
 have aj:∀ {S:Set (ℝ×ℝ)} {f:ℝ×ℝ→W} {rv:ℝ×ℝ→Euc k},(∀ z∈S,0<q5k z) →ContinuousOn f S →ContinuousOn (fun z=>(⟨f z,rv z⟩:TBH k W)) S →
    ContinuousOn (fun z=>a4 (f z) (a1 z (f z) (rv z))) S:=by
  intro S f rv ar b6 ce;refine ap b6 fun i => ?_
  have d5:ContinuousOn (fun z:ℝ×ℝ=>z.1/q5k z) S :=continuousOn_fst.div a8.continuousOn fun z hz=>(ar z hz).ne'
  have bo:ContinuousOn (fun z:ℝ×ℝ=>z.2/q5k z) S :=continuousOn_snd.div a8.continuousOn fun z hz=>(ar z hz).ne'
  have ch:ContinuousOn (fun z =>(⟨f z,rPi⁻¹ • q3n (f z) ac⟩:TBH k W)) S :=q5p (f:=f) (c:=fun _=>rPi⁻¹) cOC ((q42 a7).comp_continuousOn
        (b6.prodMk (cOC:ContinuousOn (fun _=>ac) S)))
  by_cases ae:i.1=0
  · exact (q5q (q5p d5 ce) (q5p bo.neg ch)).congr
      fun z _=>by dsimp only [a1,q5t,Pi.neg_apply];rw [dPo ae,neg_smul,← sub_eq_add_neg]
  · by_cases ak:i.1=1
    · exact (q5q (q5p bo ce) (q5p d5 ch)).congr
        fun z _=>by dsimp only [a1,q5t];rw [dNg ae,dPo ak]
    · have h1:ContinuousOn (fun z =>
           (⟨f z,q3n (f z) (al ⟨i.1 - 1,by omega⟩)⟩:TBH k W)) S :=
        (q42 a7).comp_continuousOn (b6.prodMk cOC)
      exact h1.congr fun z _=>by dsimp only [a1,q5t];rw [dNg ae,dNg ak]
 have a9:∀ z∈af,((2*b)*z.1,(2*b)*z.2)∈q4a a5:=by
  intro z ⟨_,hle⟩;have di:z.1^2+z.2^2≤(1/2)^2:=by
    rw [← Real.sq_sqrt (by positivity:0≤z.1^2+z.2^2)]
    exact sq_le_sq' (by linarith [Real.sqrt_nonneg (z.1^2+z.2^2)]) hle
  dsimp [q4a]
  calc (2*b*z.1)^2+(2*b*z.2)^2
      = 4*b^2*(z.1^2+z.2^2):=by ring
    _≤4*b^2*(1/2)^2:=by gcongr
    _=b^2:=by ring
    _≤a5^2:=by nlinarith
 have c4:ContinuousOn bb af:=by
  have bo:Continuous (fun z:ℝ×ℝ=>((2*b)*z.1,(2*b)*z.2)) :=(continuous_const.mul cFs).prodMk (continuous_const.mul cSd)
  have b5:ContinuousOn aq af:=ct.comp bo.continuousOn a9;refine ap b5 fun i => ?_;by_cases ae:i.1=0
  · have h1:ContinuousOn (fun z:ℝ×ℝ =>
        (⟨aq z,a0 (2*b*z.1,2*b*z.2)⟩:TBH k W)) af :=
      bi.comp bo.continuousOn a9
    exact (q5p (c:=fun _=>2*b) cOC h1).congr
      fun z _=>by dsimp only [am];rw [dPo ae]
  · by_cases ak:i.1=1
    · have h1:ContinuousOn (fun z:ℝ×ℝ =>
           (⟨aq z,a6 (2*b*z.1,2*b*z.2)⟩:TBH k W)) af :=
        bg.comp bo.continuousOn a9
      exact (q5p (c:=fun _=>2*b) cOC h1).congr
        fun z _=>by dsimp only [am];rw [dNg ae,dPo ak]
    · have h1:ContinuousOn (fun z:ℝ×ℝ =>
           (⟨aq z,q3n (aq z) (al ⟨i.1 - 1,by omega⟩)⟩:TBH k W)) af :=
        (q42 a7).comp_continuousOn (b5.prodMk cOC)
      exact h1.congr fun z _=>by dsimp only [am];rw [dNg ae,dNg ak]
 have bq:ContinuousOn ay ag:=by
  have ar:∀ z∈ag,0<q5k z:=fun _ hz=>lTL (by norm_num) hz.2.1
  have d8:ContinuousOn y ag:=b7.mono fun z hz=>ar z hz;have br:ContinuousOn ai ag:=a7.continuous.comp_continuousOn (d8.prodMk cOC)
  have cu:ContinuousOn (fun z:ℝ×ℝ =>(⟨d,a2 (q5k z)⟩:TBH k W)) ag :=q5q (f:=fun _=>d) (q5p (f:=fun _=>d) (c:=fun z:ℝ×ℝ=>3 - 4*q5k z)
        (u:=fun _=>(2*b)•a0 (b,0)) (continuousOn_const.sub (continuousOn_const.mul a8.continuousOn)) cOC)
      (q5p (f:=fun _=>d) (c:=fun z:ℝ×ℝ=>4*q5k z - 2) (u:=fun _=>(-t)•a3) ((continuousOn_const.mul a8.continuousOn).sub cOC) cOC)
  exact aj ar br ((q35 a7).comp_continuousOn (d8.prodMk cu))
 have bs:ContinuousOn b3 ab:=by
  have ar:∀ z∈ab,0<q5k z:=fun _ hz=>lTL (by norm_num) hz.2
  have cy:ContinuousOn (fun z=>y z*n⁻¹) ab :=(b7.mono fun z hz=>ar z hz).mul cOC;have cb:∀ z∈ab,e*(4 - 4*q5k z)∈Ico 0 T:=fun z ⟨hzD,hz3⟩=>by
    have dl:q5k z≤1:=by
      dsimp [q5k];rw [← Real.sqrt_one];exact Real.sqrt_le_sqrt (by simpa [D,q4a] using hzD)
    refine ⟨mul_nonneg ht_star.1.le (by linarith), ?_⟩
    calc e*(4 - 4*q5k z)≤e*1 :=
           mLN (by linarith) ht_star.1.le
      _<T:=by linarith [ht_star.2]
  have d9:Continuous (fun z:ℝ×ℝ=>e*(4 - 4*q5k z)) :=continuous_const.mul (continuous_const.sub (continuous_const.mul a8))
  have bf:ContinuousOn (fun z =>(⟨γ (e*(4 - 4*q5k z)),ad (e*(4 - 4*q5k z))⟩ : TBH k W)) ab :=hγ.cont_bundle.comp d9.continuousOn cb
  have c1:ContinuousOn ax ab :=a7.continuous.comp_continuousOn (cy.prodMk ((fCP (Euc k) (TSH k)).comp_continuousOn bf))
  have dv:ContinuousOn (fun z:ℝ×ℝ =>(⟨ax z,q2x (y z*n⁻¹) (γ (e*(4 - 4*q5k z))) (ad (e*(4 - 4*q5k z)))⟩:TBH k W)) ab :=
    (q35 a7).comp_continuousOn (cy.prodMk bf)
  exact aj ar c1 (q5p (c:=fun _=>-t) cOC dv)
 have be:∀ z∈D,q5k z=1/2→bb z=ay z:=fun z _ hr=>by
  let zc:ℂ:=⟨2*z.1,2*z.2⟩;have cn : ‖zc‖ = 1:=by
    rw [Complex.norm_def,Complex.normSq_mk];have di:z.1^2+z.2^2=1/4:=by
      have:q5k z^2=(1/2)^2:=cAg (· ^ 2) hr
      dsimp [q5k] at this;rw [Real.sq_sqrt (by positivity)] at this;linarith
    rw [show 2*z.1*(2*z.1)+2*z.2*(2*z.2)=4*(z.1^2+z.2^2) by ring,
      di];norm_num
  let θ : ℝ:=Complex.arg zc/(2*rPi);have d4:2*rPi≠0:=mul_ne_zero two_ne_zero Real.pi_pos.ne'
  have ah:Real.cos (2*rPi*θ)=2*z.1∧Real.sin (2*rPi*θ)=2*z.2:=by
    have he:=Complex.norm_mul_exp_arg_mul_I zc;rw [cn,Complex.ofReal_one,oMl,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin] at he
    have dw:=cAg Complex.re he;have e1:=cAg Complex.im he
    simp only [zc,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im] at dw e1
    dsimp only [θ];rw [mul_div_cancel₀ _ d4];exact ⟨by linarith,by linarith⟩
  have d0:q5m z=Circle.exp (2*rPi*θ):=by
    apply sEx;have hp:0<q5k z:=by rw [hr];norm_num
    change ((q5m z:Circle):ℂ)=(Circle.exp (2*rPi*θ):ℂ);rw [show q5m z=⟨_,_⟩ from dPo hp]
    simp only [hr,Circle.coe_exp,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
    exact Complex.ext
      (by
             simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
             Complex.I_re,Complex.I_im,ah.1];ring)
      (by
             simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
             Complex.I_re,Complex.I_im,ah.2];ring)
  have b2:y z=q2i k (θ•ac):=by
    dsimp only [y];rw [d0,hcircleSub_exp]
  have bx:((2*b)*z.1,(2*b)*z.2)=q49 θ (b,0):=by
    dsimp [q49];rw [ah.1,ah.2];apply Prod.ext <;> ring
  have bz:(b,(0:ℝ))∈q4a a5:=by dsimp [q4a];nlinarith
  obtain ⟨dg,c3,bu⟩:=bw (b,0) bz θ;have c5 : σ (q49 θ (b,0))=q2i k (θ•ac)•d:=dg;have c8:aq z=ai z:=by dsimp only [aq,ai];rw [bx,c5,b2]
  have cl:a2 (q5k z)=(2*b)•a0 (b,0):=by
    dsimp [a2];rw [hr];norm_num
  have b0:∀ (g:Trs k) (x:W) (r:ℝ) (u:Euc k),(q2x g x (r•u):Euc k)=r•(q2x g x u:Euc k) :=fun g x r u=>(q2x g x).map_smul r u
  have b4:(2*b)•(q2x (q2i k (θ•ac)) d (a6 (b,0)):Euc k) =rPi⁻¹ • q3n (q2i k (θ•ac)•d) ac:=by
    rw [← b0,show (2*b)•a6 (b,0)=rPi⁻¹ • q3n d ac from hτ₂_c_eq,b0];exact cAg (rPi⁻¹ • ·) (q3q a7 _ _ _)
  have cq:∀ i:Fin (k+1),am z i=b9 z i:=fun i=>by
    dsimp only [am,b9,a1,q5t];have df:a2 (1/2)=(2*b)•a0 (b,0):=by rw [← hr];exact cl
    rw [bx,hr,df,
      show z.1/(1/2:ℝ)=Real.cos (2*rPi*θ) by linarith [ah.1],
      show z.2/(1/2:ℝ)=Real.sin (2*rPi*θ) by linarith [ah.2]]
    let aw:=q2i k (θ•ac);let bk:=Real.cos (2*rPi*θ);let bm:=Real.sin (2*rPi*θ)
    have bj:a0 (q49 θ (b,0)) =bk•(q2x aw d (a0 (b,0)):Euc k) - bm•(q2x aw d (a6 (b,0)):Euc k):=c3
    have bh:a6 (q49 θ (b,0)) =bm•(q2x aw d (a0 (b,0)):Euc k) +bk•(q2x aw d (a6 (b,0)):Euc k):=bu;let d1:Euc k:=q2x aw d (a0 (b,0))
    let d2:Euc k:=q2x aw d (a6 (b,0));by_cases ae:i.1=0
    · simp only [dPo ae];rw [show a0 (q49 θ (b,0))=bk•d1 - bm•d2 from bj,
        smul_sub,smul_comm (2*b) bk d1,smul_comm (2*b) bm d2,
        show (2*b)•d1=q2x aw d ((2*b)•a0 (b,0)) from (b0 _ _ _ _).symm,
        show (2*b)•d2=rPi⁻¹ • q3n (aw•d) ac from b4]
      dsimp only [ai];rw [b2]
    · by_cases ak:i.1=1
      · simp only [dNg ae,dPo ak];rw [show a6 (q49 θ (b,0))=bm•d1+bk•d2 from bh,
           smul_add,smul_comm (2*b) bm d1,smul_comm (2*b) bk d2,
           show (2*b)•d1=q2x aw d ((2*b)•a0 (b,0)) from (b0 _ _ _ _).symm,
           show (2*b)•d2=rPi⁻¹ • q3n (aw•d) ac from b4]
        dsimp only [ai];rw [b2]
      · simp only [dNg ae,dNg ak];exact cAg (fun x=>q3n x (al ⟨i.1 - 1,by omega⟩)) (c5.trans (by dsimp only [ai];rw [b2]))
  have c2:∀ (ba bc:W) (V' V'':Fin (k+1)→Euc k),ba=bc→V'=V''→a4 ba V'=a4 bc V'':=by
    rintro _ _ _ _ rfl rfl;rfl
  exact c2 _ _ _ _ c8 (funext cq)
 have bd:∀ z∈D,q5k z=3/4→ay z=b3 z:=fun z _ hr=>by
  have hs:e*(4 - 4*q5k z)=e:=by rw [hr];ring
  have c8:ai z=ax z:=by
    dsimp only [ai,ax];rw [hs,show d=n⁻¹ • γ e from hgc_eq.symm,← mul_smul]
  have cl:a2 (q5k z)=(-t)•a3:=by
    dsimp [a2];rw [hr];norm_num
  have dk:(q2x (y z) d (a2 (q5k z)):Euc k) =(-t)•(q2x (y z*n⁻¹) (γ e) (ad e):Euc k):=by
    have cs:(q2x (y z) d ((-t)•a3):Euc k) =(-t)•(q2x (y z) d a3:Euc k):=(q2x (y z) d).map_smul _ _;rw [cl,cs];congr 1
    have hm:(q2x (y z*n⁻¹) (γ e) (ad e):Euc k) =q2x (y z) (n⁻¹ • γ e) (q2x n⁻¹ (γ e) (ad e)) :=dCF (q2z a7 (y z) n⁻¹ (γ e)) (ad e)
    have du:(q2x (y z) (n⁻¹ • γ e):Euc k→L[ℝ]Euc k)=q2x (y z) d:=by
      rw [hgc_eq]
    rw [hm];exact dCF du.symm a3
  have cq:b9 z=bv z:=by
    ext i l;dsimp only [b9,bv];rw [hs,c8,dk]
  have c2:∀ (ba bc:W) (V' V'':Fin (k+1)→Euc k),ba=bc→V'=V''→a4 ba V'=a4 bc V'':=by
    rintro _ _ _ _ rfl rfl;rfl
  exact c2 _ _ _ _ c8 cq
 let MD:ℝ×ℝ→Matrix (Fin m) (Fin m) ℝ:=fun z =>
  if q5k z≤1/2 then bb z
  else if q5k z≤3/4 then ay z
  else b3 z
 have au:∀ z∈af,MD z=bb z:=fun z hz=>if_pos hz.2;have as:∀ z∈ag,MD z=ay z:=fun z hz=>by
  dsimp only [MD];by_cases h1:q5k z≤1/2
  · rw [if_pos h1];exact be z hz.1 (le_antisymm h1 hz.2.1)
  · rw [if_neg h1,if_pos hz.2.2]
 have ao:∀ z∈ab,MD z=b3 z:=fun z hz=>by
  dsimp only [MD];have dz:¬ q5k z≤1/2:=by linarith [hz.2]
  rw [if_neg dz];by_cases h2:q5k z≤3/4
  · rw [if_pos h2];exact bd z hz.1 (le_antisymm h2 hz.2)
  · rw [if_neg h2]
 have co:ContinuousOn MD D:=by
  rw [continuousOn_iff_continuous_domRestrict];refine continuous_iff_isClosed.2 fun C e2 => ?_;let cj:Set D:=Subtype.val ⁻¹' af
  let S₂:Set D:=Subtype.val ⁻¹' ag;let cf:Set D:=Subtype.val ⁻¹' ab
  have da:(D.domRestrict MD ⁻¹' C) =(cj∩D.domRestrict bb ⁻¹' C)∪(S₂∩D.domRestrict ay ⁻¹' C)∪(cf∩D.domRestrict b3 ⁻¹' C):=by
    ext ⟨z,hz⟩;simp only [mem_preimage,domRestrict_apply,mem_union,mem_inter_iff,cj,S₂,cf];by_cases h1:q5k z≤1/2
    · have hm:z∈af:=⟨hz,h1⟩;constructor
      · intro h;left;left;exact ⟨hm,by rwa [← au z hm]⟩
      · rintro ((⟨_,h⟩ | ⟨cm,h⟩) | ⟨ck,h⟩)
        · rwa [au z hm]
        · rwa [as z cm]
        · rwa [ao z ck]
    · by_cases h2:q5k z≤3/4
      · have hm:z∈ag:=⟨hz,(not_le.1 h1).le,h2⟩;constructor
        · intro h;left;right;exact ⟨hm,by rwa [← as z hm]⟩
        ·
           rintro ((⟨cv,h⟩ | ⟨_,h⟩) | ⟨ck,h⟩)
           · rwa [au z cv]
           · rwa [as z hm]
           · rwa [ao z ck]
      · have hm:z∈ab:=⟨hz,(not_le.1 h2).le⟩;constructor
        · intro h;right;exact ⟨hm,by rwa [← ao z hm]⟩
        ·
           rintro ((⟨cv,h⟩ | ⟨cm,h⟩) | ⟨_,h⟩)
           · rwa [au z cv]
           · rwa [as z cm]
           · rwa [ao z hm]
  rw [da]
  have an:∀ {S:Set (ℝ×ℝ)} {f:ℝ×ℝ→Matrix (Fin m) (Fin m) ℝ},IsClosed ((Subtype.val:D→ℝ×ℝ) ⁻¹' S)→ContinuousOn f S →
      IsClosed ((Subtype.val ⁻¹' S:Set D)∩D.domRestrict f ⁻¹' C):=by
    intro S f e3 b6
    have dq:Continuous (fun q : ↥((Subtype.val:D→ℝ×ℝ) ⁻¹' S)=>f q.1.1) :=b6.comp_continuous (continuous_subtype_val.comp cSV) fun q=>q.2
    obtain ⟨K₀,cc,b8⟩:=isClosed_induced_iff.1 (e2.preimage dq);convert e3.inter cc using 1;ext q;constructor
    · rintro ⟨bt,dm⟩;refine ⟨bt, ?_⟩;change (⟨q,bt⟩ : ↥(Subtype.val ⁻¹' S))∈Subtype.val ⁻¹' K₀;rw [b8];exact dm
    · rintro ⟨bt,dr⟩;refine ⟨bt, ?_⟩;have:(⟨q,bt⟩ : ↥(Subtype.val ⁻¹' S))∈Subtype.val ⁻¹' K₀:=dr;rw [b8] at this;exact this
  exact ((an bl c4).union (an bn bq)).union (an bp bs)
 have aa:=q5w (k:=k) (W:=W) (N:=N) Φ;have av:=q5x (k:=k) (W:=W) hk az;have c0:∀ z∈D,(MD z).det≠0:=fun z hz=>by
  by_cases h1:q5k z≤1/2
  · rw [au z ⟨hz,h1⟩];refine aa _ _ ?_;have e4:=hfr_li _ (a9 z ⟨hz,h1⟩);rw [fLI];intro c hc
    let c':Fin (k+1)→ℝ:=fun i =>
      if i.1=0∨i.1=1 then c i*(2*b) else c i
    have d3 : ∑ i:Fin (k+1),c' i •
        (if ae:i.1=0 then a0 (2*b*z.1,2*b*z.2)
          else if ak:i.1=1 then a6 (2*b*z.1,2*b*z.2)
          else q3n (σ (2*b*z.1,2*b*z.2)) (al ⟨i.1 - 1,by omega⟩))=0:=by
      rw [← hc];refine fSc rfl fun i _ => ?_;by_cases ae:i.1=0
      · simp only [c',am,if_pos (Or.inl ae),dPo ae,mul_smul]
      · by_cases ak:i.1=1
        · simp only [c',am,if_pos (Or.inr ak),dNg ae,dPo ak,mul_smul]
        ·
           have hn:¬ (i.1=0∨i.1=1):=by omega
           simp only [c',am,if_neg hn,dNg ae,dNg ak]
    have d7:=Fintype.linearIndependent_iff.1 e4 c' d3;intro i;have hi:=d7 i;by_cases cz:i.1=0∨i.1=1
    · simp only [c',if_pos cz] at hi;exact (mul_eq_zero.1 hi).resolve_right (by positivity)
    · simp only [c',if_neg cz] at hi;exact hi
  · by_cases h2:q5k z≤3/4
    · have hm:z∈ag:=⟨hz,(not_le.1 h1).le,h2⟩;rw [as z hm];refine aa _ _ (av z _ _ (by linarith [hm.2.1]) ?_ ?_)
      · rintro ⟨v,hv⟩
        have e5:a2 (q5k z)=q3n d v:=(q32 a7 (y z) d).1
           (by rw [q3q a7];exact hv.symm)
        have ca:0<gm.g d (a2 (q5k z)) ((-t)•a3):=by
           have ds:gm.g d ((-t)•a3) ((-t)•a3)=1:=by
             simp only [mSm,rSA,sEM];have h1:gm.g d a3 a3=1:=hn_unit;rw [h1];nlinarith [hε_sq]
           have dc:gm.g d (a2 (q5k z)) ((-t)•a3) =(3 - 4*q5k z)*gm.g d ((2*b)•a0 (b,0)) ((-t)•a3) +(4*q5k z - 2):=by
             let u1:Euc k:=(2*b)•a0 (b,0);let u2:Euc k:=(-t)•a3;change gm.g d ((3 - 4*q5k z)•u1+(4*q5k z - 2)•u2) u2=_
             have dp:=dCF ((gm.g d).map_add ((3 - 4*q5k z)•u1) ((4*q5k z - 2)•u2)) u2;have dx:=dCF ((gm.g d).map_smul (3 - 4*q5k z) u1) u2
             have e0:=dCF ((gm.g d).map_smul (4*q5k z - 2) u2) u2;exact dp.trans (by
               change gm.g d ((3 - 4*q5k z)•u1) u2+gm.g d ((4*q5k z - 2)•u2) u2=_
               rw [dx,e0];change (3 - 4*q5k z)*gm.g d u1 u2+(4*q5k z - 2)*gm.g d u2 u2=_;rw [show gm.g d u2 u2=1 from ds,mOn])
           rw [dc];have ha:0≤3 - 4*q5k z:=by linarith [hm.2.2]
           have hb:0≤4*q5k z - 2:=by linarith [hm.2.1]
           rcases eq_or_lt_of_le ha with cp | dn
           · rw [← cp,zMl,zAd];linarith
           · linarith [mPs dn (show 0<gm.g d ((2*b)•a0 (b,0)) ((-t)•a3) from hε_pos_ip)]
        rw [e5,mSm,sEM,gm.symm,hn_orth v,mZe] at ca;linarith
      · intro cg dd hv
        exact hc_reg ((q32 a7 (y z) d).1
           (by
               change (q2x (y z) d:Euc k→L[ℝ]Euc k) (q3n d cg)=_;rwa [q3q a7,q3q a7]))
    · have hm:z∈ab:=⟨hz,(not_le.1 h2).le⟩;rw [ao z hm];let s:=e*(4 - 4*q5k z);have dl:q5k z≤1:=by
        dsimp [q5k];rw [← Real.sqrt_one];exact Real.sqrt_le_sqrt (by simpa [D,q4a] using hz)
      have c9:s∈Ico 0 T:=⟨mul_nonneg ht_star.1.le (by linarith),
        by calc s≤e*1:=mLN (by linarith) ht_star.1.le
              _<T:=by linarith [ht_star.2]⟩
      have cd : γ s∈q43 k W:=by
        rcases eq_or_lt_of_le c9.1 with cp | dy
        · rw [← cp,hγ.init];exact (q47 a7 dt c7 1).1
        · exact (hγ.mem_int_reg s ⟨dy,c9.2⟩).2
      refine aa _ _ (av z _ _ (by linarith [hm.2]) ?_ ?_)
      · rintro ⟨v,hv⟩
        have h1:(-t)•ad s=q3n (γ s) v :=
           (q32 a7 (y z*n⁻¹) (γ s)).1 (by
             have cs:(q2x (y z*n⁻¹) (γ s) ((-t)•ad s):Euc k)=(-t)•(q2x (y z*n⁻¹) (γ s) (ad s):Euc k):=(q2x (y z*n⁻¹) (γ s)).map_smul _ _
             change (q2x (y z*n⁻¹) (γ s) ((-t)•ad s):Euc k)=(q2x (y z*n⁻¹) (γ s) (q3n (γ s) v):Euc k);rw [cs,q3q a7];exact hv.symm)
        have ca:=cAg (fun u=>gm.g (γ s) (ad s) u) h1;simp only [mSm,sEM,hγ.unit s c9,mOn,hγ.orth s c9 v] at ca;exact hε_ne (neg_eq_zero.1 ca)
      · intro cg dd hv
        exact cd ((q32 a7 (y z*n⁻¹) (γ s)).1
           (by rwa [q3q a7,q3q a7]))
 exact ⟨MD,co,c0,fun z hz hr=>ao z ⟨hz,hr⟩⟩
theorem not_hasEquivariantActionFramedNullbordism {k:ℕ} (hk:1≤k) : ¬ HasEquivariantActionFramedNullbordism.{u} k:=by
 rintro ⟨W,f9,fy,ee,dm,fa,bz, ι,N, Φ,ac,br,ad,ct,cl⟩;let:=f9;let:=fy;let:=ee;let:=dm;let:=fa;let:=bz
 obtain ⟨gm⟩:=exists_invariantMetric (k:=k) (W:=W) ac;obtain ⟨gc,dr,cq,ef,f5⟩ :=exists_singular_hit_by_orthTraj ac br ad ct gm
 obtain ⟨A,cm, σ,ak,an, Ω,eb,ed,en,ck,cj,hσ_rot,hτ₂_ang,hfr_li,hΩo,hyΩ,hΩ_slice⟩ :=
  bochner_slice_at_singular (fun fo v hg=>exists_unimodular_first_col fo v hg) (fun m {_} _ _ _ hd S hsk hcm=>finrank_comm_skew_le m hd S hsk hcm)
    (fun ρ hc h0 hm ho hd b2=>continuous_hom_so2 ρ hc h0 hm ho hd b2)
    hk ac ct gm dr cq ef
 obtain ⟨T,a6, γ,aj,ay,am,du,cn⟩:=f5 Ω hΩo hyΩ;obtain ⟨a9,y,c1,cc,dv⟩:=hΩ_slice (γ a6) du cn;let a7:Fin k→Fin k→ℝ:=fun j i=>(A i j:ℝ)
 let a8:Fin k→ℝ:=a7 ⟨0,hk⟩;have c8:q2i k a8=1:=q2n k (fun i=>A i ⟨0,hk⟩);let ao:Circle→Trs k:=fun ζ i=>ζ^(A i ⟨0,hk⟩)
 have b5:Continuous ao :=cPi fun i=>continuous_id.zpow (A i ⟨0,hk⟩);have as:∀ θ : ℝ,ao (Circle.exp (2*rPi*θ))=q2i k (θ•a8):=by
  intro θ;ext i;change ((Circle.exp (2*rPi*θ)^(A i ⟨0,hk⟩):Circle):ℂ) =Complex.exp (((2*rPi*(θ*(A i ⟨0,hk⟩:ℝ)):ℝ):ℂ)*Complex.I)
  rw [Circle.coe_zpow,Circle.coe_exp,← Complex.exp_int_mul];congr 1;push_cast;ring
 have fi:Continuous q5k:=q5l;have bk:=q5o;let a2:W:=σ (y,0);have cz:(y,(0:ℝ))∈q4a cm:=by
  dsimp [q4a];nlinarith
 let aa:Euc k:=q2x a9⁻¹ (γ a6) (aj a6);have bd:a9⁻¹ • γ a6=a2:=by rw [dv,inv_smul_smul]
 have bu:gm.g a2 aa aa=1:=by
  rw [← bd];dsimp only [aa];rw [gm.inv];exact ay.unit a6 ⟨am.1.le,am.2⟩
 have bv:∀ v:Fin k→ℝ,gm.g a2 aa (q3n a2 v)=0:=fun v=>by
  rw [← bd];dsimp only [aa];rw [← q3q ac a9⁻¹ (γ a6) v,gm.inv];exact ay.orth a6 ⟨am.1.le,am.2⟩ v
 have aw:LinearIndependent ℝ a7 :=
  Matrix.linearIndependent_rows_of_det_ne_zero (A:=(A.map (Int.cast:ℤ→ℝ))ᵀ) (by
    rw [Matrix.det_transpose];have hd:(A.map (Int.cast:ℤ→ℝ)).det=(A.det:ℝ):=by
       change ((Int.castRingHom ℝ).mapMatrix A).det=(A.det:ℝ);exact ((Int.castRingHom ℝ).map_det A).symm
    rw [hd];exact Int.cast_ne_zero.2 eb.ne_zero)
 have c6:Submodule.span ℝ (range a7) = ⊤ :=Submodule.eq_top_of_finrank_eq
    (by rw [finrank_span_eq_card aw,Fintype.card_fin,Module.finrank_fin_fun])
 have eo:=hfr_li (y,0) cz;have b3:(2*y)•an (y,0)=rPi⁻¹ • q3n a2 a8 :=hτ₂_ang y ⟨c1,cc⟩;have e3:=q5s (W:=W) hk aw
 have bc:ak (y,0)∉LinearMap.range (q3n a2).toLinearMap:=by
  rintro ⟨v,hv⟩;obtain ⟨d,hd⟩:=(Submodule.mem_span_range_iff_exists_fun ℝ).1 (c6.symm▸Submodule.mem_top:v∈_)
  have bx:ak (y,0) =(d ⟨0,hk⟩*(2*y*rPi))•an (y,0) + ∑ j∈Finset.univ.filter (fun j:Fin k=>j.1≠0),d j•q3n a2 (a7 j):=by
    have cv:q3n a2 a8=(2*y*rPi)•an (y,0):=by
       have:=cAg (rPi • ·) b3
       change rPi•(2*y)•an (y,0)=rPi•rPi⁻¹ • q3n a2 a8 at this;rw [smul_smul,smul_smul,mul_inv_cancel₀ Real.pi_pos.ne',oSm,mul_comm] at this
       exact this.symm
    rw [← hv,← hd];change q3n a2 _=_;simp only [map_sum,mSm];rw [← fAE _ _ (fMu (⟨0,hk⟩:Fin k))];change d ⟨0,hk⟩•q3n a2 a8+_=_
    rw [cv,smul_smul];congr 1;refine fSc (by ext j;simp [Fin.ext_iff]) fun _ _=>rfl
  let c:Fin (k+1)→ℝ:=fun i =>
    if au:i.1=0 then (-1:ℝ)
    else if ax:i.1=1 then d ⟨0,hk⟩*(2*y*rPi)
    else d ⟨i.1 - 1,by omega⟩
  have ek : ∑ i:Fin (k+1),c i •
       (if au:i.1=0 then ak (y,0)
         else if ax:i.1=1 then an (y,0)
         else q3n a2 (a7 ⟨i.1 - 1,by omega⟩))=0:=by
    have c9:(0:Fin (k+1))≠⟨1,by omega⟩ :=
       fun e=>absurd (cAg Fin.val e) (by norm_num)
    rw [← fAE _ _ (fMu (0:Fin (k+1)))];have ft:(⟨1,by omega⟩:Fin (k+1))∈Finset.univ.erase (0:Fin (k+1)):=by
       simp [c9.symm]
    rw [← fAE _ _ ft]
    have eh : ∑ i∈(Finset.univ.erase 0).erase ⟨1,by omega⟩,c i •
          (if au:i.1=0 then ak (y,0)
            else if ax:i.1=1 then an (y,0)
            else q3n a2 (a7 ⟨i.1 - 1,by omega⟩)) =
          ∑ j∈Finset.univ.filter (fun j:Fin k=>j.1≠0),d j•q3n a2 (a7 j):=by
       symm
       refine Finset.sum_bij (fun j _=>(⟨j.1+1,by omega⟩:Fin (k+1)))
          (fun j hj=>by
             have dl:j.1≠0:=(Finset.mem_filter.1 hj).2;refine Finset.mem_erase.2 ⟨fun e => ?_,Finset.mem_erase.2 ⟨fun e => ?_,fMu _⟩⟩
             · have:=cAg Fin.val e;dsimp at this;omega
             · have:=cAg Fin.val e;dsimp at this;omega)
          (fun gb _ ga _ e=>fEx (by have:=cAg Fin.val e;dsimp at this;omega)) (fun i hi=>by
             have ax:i.1≠1:=fun e=>(Finset.mem_erase.1 hi).1 (fEx e);have au:i.1≠0:=fun e=>(Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1 (fEx e)
             exact ⟨⟨i.1 - 1,by omega⟩,
               Finset.mem_filter.2 ⟨fMu _,by dsimp;omega⟩,
               fEx (by dsimp;omega)⟩)
          (fun j hj=>by
             have dl:=(Finset.mem_filter.1 hj).2;have fx:j.1+1≠0:=by omega
             have fz:j.1+1≠1:=by omega
             have g0:j.1+1 - 1=j.1:=by omega
             simp only [c,dNg fx,dNg fz,g0])
    rw [eh];have fb:c 0 = -1:=rfl;have f8:c ⟨1,by omega⟩=d ⟨0,hk⟩*(2*y*rPi):=rfl
    have ev:(if _:(0:Fin (k+1)).1=0 then ak (y,0)
          else if _:(0:Fin (k+1)).1=1 then an (y,0)
          else q3n a2 (a7 ⟨(0:Fin (k+1)).1 - 1,by omega⟩))=ak (y,0):=rfl
    have f7:(if _:(⟨1,by omega⟩:Fin (k+1)).1=0 then ak (y,0)
          else if _:(⟨1,by omega⟩:Fin (k+1)).1=1 then an (y,0)
          else q3n a2 (a7 ⟨1 - 1,by omega⟩))=an (y,0):=rfl
    rw [fb,f8,ev,f7,neg_one_smul];rw [bx];abel
  have h0:=Fintype.linearIndependent_iff.1 eo c ek 0;simp [c] at h0
 have ce:a2∈q43 k W:=by
  have h1:=(ay.mem_int_reg a6 am).2;intro cd cg hv;refine h1 ((q32 ac a9⁻¹ (γ a6)).1 ?_)
  change (q2x a9⁻¹ (γ a6):Euc k→L[ℝ]Euc k) (q3n (γ a6) cd) =(q2x a9⁻¹ (γ a6):Euc k→L[ℝ]Euc k) (q3n (γ a6) cg);rwa [q3q ac,q3q ac,bd]
 have dk:gm.g a2 ((2*y)•ak (y,0)) aa≠0:=by
  intro h0;apply bc;let ej:Submodule ℝ (Euc k):=LinearMap.ker (gm.g a2 aa).toLinearMap;have bf:LinearMap.range (q3n a2).toLinearMap≤ej:=by
    rintro _ ⟨v,rfl⟩;exact bv v
  have ds:Module.finrank ℝ (LinearMap.range (q3n (k:=k) a2).toLinearMap)=k:=by
    rw [LinearMap.finrank_range_of_inj ce,Module.finrank_fin_fun]
  have dp:Module.finrank ℝ ej=k:=by
    have fe:=lRK (gm.g a2 aa).toLinearMap
    have er:Surjective (gm.g a2 aa).toLinearMap :=
       fun r=>⟨r•aa,by simp [bu]⟩
    rw [LinearMap.range_eq_top.2 er,finrank_top,Module.finrank_self,fEF] at fe;have:1+Module.finrank ℝ ej=k+1:=fe;omega
  have ec:=Submodule.eq_of_le_of_finrank_eq bf (by rw [ds,dp])
  rw [ec];change gm.g a2 aa (ak (y,0))=0;rw [gm.symm];simp only [mSm,rSA,sEM] at h0;exact (mul_eq_zero.1 h0).resolve_left (by positivity)
 obtain ⟨a0,cb,c3⟩ : ∃ a0:ℝ,a0^2=1 ∧0<gm.g a2 ((2*y)•ak (y,0)) ((-a0)•aa):=by
  rcases lt_or_gt_of_ne dk with gd | fd
  · refine ⟨1,by norm_num, ?_⟩
    simp only [neg_one_smul,mNg];linarith
  · refine ⟨-1,by norm_num, ?_⟩
    simp only [neg_neg,oSm];exact fd
 have ch:a0≠0:=fun h0=>by simp [h0] at cb
 let m:ℕ:=(1+k)+N;let D:Set (ℝ×ℝ):=q4a 1;let bo:ℝ×ℝ→Trs k:=fun z=>ao (q5m z);let az:=q5t (W:=W) hk a7;let ab:=q5u N Φ
 have b6:∀ {X:Type} [TopS X] {S:Set X}
    {f:X→W} {c:X→ℝ} {u:X→Euc k},ContinuousOn c S →
    ContinuousOn (fun a=>(⟨f a,u a⟩:TBH k W)) S →
    ContinuousOn (fun a=>(⟨f a,c a•u a⟩:TBH k W)) S :=
  fun hc hu=>q5p hc hu
 have d6:∀ {X:Type} [TopS X] {S:Set X}
    {f:X→W} {u v:X→Euc k},
    ContinuousOn (fun a=>(⟨f a,u a⟩:TBH k W)) S →
    ContinuousOn (fun a=>(⟨f a,v a⟩:TBH k W)) S →
    ContinuousOn (fun a=>(⟨f a,u a+v a⟩:TBH k W)) S :=
  fun hu hv=>q5q hu hv
 have et:∀ {X:Type} [TopS X] {S:Set X} {f:X→W},ContinuousOn f S →ContinuousOn (fun a=>(⟨f a,(0:Euc k)⟩:TBH k W)) S :=fun hf=>q5r hf
 obtain ⟨MD,e8,d5,dq⟩ :=spliced_disk_exists hk ac br ad ct gm aw c1 cc en ck cj hσ_rot b3 hfr_li ay am bd ce bu bv cb ch c3 ao b5 as
 let e2:Set (ℝ×ℝ):={z∈D | 3/4≤q5k z};let ca:ℝ×ℝ→W:=fun z=>(bo z*a9⁻¹)•γ (a6*(4 - 4*q5k z))
 let cs:ℝ×ℝ→Fin (k+1)→Euc k:=fun z =>
  let s:=a6*(4 - 4*q5k z)
  az z (ca z) ((-a0)•(q2x (bo z*a9⁻¹) (γ s) (aj s):Euc k))
 let cr:ℝ×ℝ→Matrix (Fin m) (Fin m) ℝ:=fun z=>ab (ca z) (cs z);have ep:∀ z∈e2,MD z=cr z:=fun z hz=>dq z hz.1 hz.2;obtain ⟨ν,⟨ea,bt⟩,af,dn,cf,bq⟩:=cl
 let bs:Trs k→Euc k:=fun g=>ν g
 have cx:ContinuousOn (fun M:Matrix (Fin m) (Fin m) ℝ=>M⁻¹) {M | M.det≠0} :=(((continuous_id.matrix_det.continuousOn.inv₀ fun _ h=>h).smul
    continuous_id.matrix_adjugate.continuousOn).congr fun M _=>by
       change M⁻¹ = M.det⁻¹ • M.adjugate;rw [Matrix.inv_def,Ring.inverse_eq_inv])
 let Pmat:uIv×Trs k→Matrix (Fin m) (Fin m) ℝ :=
  fun q i j=>Φ (ι q.2) ((af q.1 q.2).symm (Pi.single j 1)) i
 have d1:Continuous Pmat :=cPi fun i=>cPi fun j =>(cAp i).comp (ct.comp (dn.comp (continuous_fst.prodMk (continuous_snd.prodMk cCt))))
 have b1:∀ q:uIv×Trs k,(Pmat q).det≠0:=fun q=>by
  let e5:=(af q.1 q.2).symm.toLinearEquiv.trans (Φ (ι q.2)).toLinearEquiv
  have g8:Pmat q=LinearMap.toMatrix (Pi.basisFun ℝ (Fin m)) (Pi.basisFun ℝ (Fin m))
       e5.toLinearMap:=by ext i j;dsimp [Pmat,e5,LinearMap.toMatrix_apply]
  rw [g8,LinearMap.det_toMatrix];exact (LinearEquiv.isUnit_det' e5).ne_zero
 have ar:∀ (s:uIv) (g:Trs k) (vw:TSH k (ι g)×(Fin N→ℝ)),
    af s g vw=(Pmat (s,g))⁻¹.mulVec (Φ (ι g) vw):=fun s g vw=>by
  have bz:(Pmat (s,g))⁻¹ * Pmat (s,g)=1:=by
    rw [Matrix.inv_def,Matrix.smul_mul,Matrix.adjugate_mul,smul_smul,Ring.inverse_mul_cancel _ (isUnit_iff_ne_zero.2 (b1 (s,g))),oSm]
  have di:∀ u:Fin m→ℝ,(Pmat (s,g)).mulVec u=Φ (ι g) ((af s g).symm u):=fun u=>by
    have hu:u = ∑ j:Fin m,u j•Pi.single j 1:=by ext j;simp [Pi.single_apply]
    conv_rhs=>rw [hu]
    simp only [map_sum,mSm];ext i;simp [Matrix.mulVec,dotProduct,Pmat,mul_comm]
  have he : Φ (ι g) vw=(Pmat (s,g)).mulVec (af s g vw):=by
    rw [di,(af s g).symm_apply_apply]
  rw [he,Matrix.mulVec_mulVec,bz,Matrix.one_mulVec]
 let ag:(g:Trs k)→Euc k:=fun g =>
  -(show Euc k from q2x g (ι 1) (aj 0))
 have bb:∀ g:Trs k,(ag g).ofLp 0<0:=fun g=>by
  have cp:0≤(show Euc k from q2x g (ι 1) (aj 0)).ofLp 0:=by
    let eg:=ecH k (ι g);have es:=(q47 ac br ad 1).1;have e4:=(ay.toSeg es le_rfl (hPs ay.hT).le (hLS ay.hT)).smul ac g
    have ci:g•γ 0=ι g:=by rw [ay.init,ad,mOn]
    have hd:=e4.chart_deriv (x₀:=ι g) ⟨le_rfl,(hPs ay.hT).le⟩
       (by rw [ci];exact mES (ι g))
    have g1:tcH k (g•γ 0) (ι g) (g•γ 0) (q2x g (γ 0) (aj 0))=(q2x g (ι 1) (aj 0):Euc k):=by
       have h1:tcH k (g•γ 0) (ι g) (g•γ 0) =
             tcH k (ι g) (ι g) (ι g):=by rw [ci]
       have h2:(q2x g (γ 0) (aj 0):Euc k)=(q2x g (ι 1) (aj 0):Euc k):=by
          rw [ay.init]
       have el:tcH k (ι g) (ι g) (ι g) (q2x g (γ 0) (aj 0):Euc k)=(q2x g (γ 0) (aj 0):Euc k):=tCS (mES _);rw [h1];exact el.trans h2
    rw [g1] at hd
    have g4:HasDerivWithinAt (fun s=>(eg (g•γ s)).ofLp 0) ((q2x g (ι 1) (aj 0):Euc k).ofLp 0) (Ioo 0 (T/2)) 0 :=
       ((EuclideanSpace.proj (𝕜 := ℝ) (0:Fin (k+1))).hasFDerivAt.comp_hasDerivWithinAt 0 hd).mono Ioo_subset_Icc_self
    have fw:(eg (g•γ 0)).ofLp 0=0:=by
       rw [ci];have hb : ι g∈(mH k).boundary W:=by rw [← br.2.2.1];exact ⟨g,rfl⟩
       have hf:eg (ι g)∈frontier (rgH k):=hb;rwa [q2b] at hf
    have f2:=(e4.continuousOn 0 ⟨le_rfl,(hPs ay.hT).le⟩).tendsto.eventually
       ((oES (I:=mH k) (ι g)).mem_nhds (by rw [ci];exact mES _))
    have:(nhdsWithin (0:ℝ) (Ioo 0 (T/2))).NeBot :=
       mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ioo (hPs ay.hT).ne];exact ⟨le_rfl,(hPs ay.hT).le⟩)
    have fn:=(hasDerivWithinAt_iff_tendsto_slope.1 g4).mono_left
       (by rw [show (Ioo (0:ℝ) (T/2)) \ {0}=Ioo 0 (T/2) by ext u;exact ⟨fun h=>h.1,fun h=>⟨h,h.1.ne'⟩⟩])
    refine ge_of_tendsto fn ?_
    filter_upwards [f2.filter_mono (nhdsWithin_mono 0 Ioo_subset_Icc_self),
       sMN] with s hs hsp
    have fv:0≤(eg (g•γ s)).ofLp 0:=by
       have:=eTR (ι g) (eg.map_source hs);exact (q28 k).subset this
    simp only [slope_def_field,fw,sZe];exact div_nonneg fv hsp.1.le
  have b2:(show Euc k from q2x g (ι 1) (aj 0)).ofLp 0≠0:=fun h0=>by
    have ⟨_,_,hrg_g⟩:=q47 ac br ad g;have ⟨_,_,hrg_1⟩:=q47 ac br ad 1
    have f3:(q2x g (ι 1) (aj 0):Euc k) ∈ LinearMap.range (q3n (k:=k) (ι g)).toLinearMap:=by
       have fh:(q2x g (ι 1) (aj 0):Euc k)∈{v:Euc k | v.ofLp 0=0}:=h0;rwa [← hrg_g] at fh
    obtain ⟨v,hv⟩:=f3;have e6:g•ι 1=ι g:=by rw [ad,mOn]
    have fq:(q2x g (ι 1) (aj 0):Euc k)=(q2x g (ι 1) (q3n (ι 1) v):Euc k):=by
       rw [q3q ac,e6];exact hv.symm
    have cw:=(q32 ac g (ι 1)).1 fq;have fh:(aj 0).ofLp 0=0:=by
       have fk:aj 0∈(LinearMap.range (q3n (k:=k) (ι 1)).toLinearMap:Set (Euc k)) :=⟨v,cw.symm⟩;rw [hrg_1] at fk;exact fk
    linarith [ay.inward]
  have fd:0<(show Euc k from q2x g (ι 1) (aj 0)).ofLp 0 :=lt_of_le_of_ne cp b2.symm;change -((q2x g (ι 1) (aj 0):Euc k).ofLp 0)<0;linarith
 let a3:ℝ→ℝ×ℝ:=fun t =>
  (Real.cos (2*rPi*(1 - t)),Real.sin (2*rPi*(1 - t)))
 let x:ℝ→Trs k:=fun t=>q2i k ((1 - t)•a8)*a9⁻¹;have al:Continuous x :=((q2t k).comp ((continuous_const.sub cId).smul cCt)).mul cCt;have bw:x 0=x 1:=by
  dsimp [x];simp [q2j,c8]
 have c0:a3 0=a3 1:=by
  dsimp [a3];simp
 have ai:∀ t:ℝ,q5k (a3 t)=1:=fun t=>by
  dsimp [q5k,a3];rw [rCS,Real.sqrt_one]
 let a5:(t:ℝ)→(w:Euc k)→Fin (k+1)→Euc k:=fun t w i =>
  let c:=Real.cos (2*rPi*(1 - t));let s:=Real.sin (2*rPi*(1 - t));let f6:=rPi⁻¹ • q3n (ι (x t)) a8
  if au:i.1=0 then c•(a0•w) - s•f6
  else if ax:i.1=1 then s•(a0•w)+c•f6
  else q3n (ι (x t)) (a7 ⟨i.1 - 1,by omega⟩)
 let a4:(s:uIv)→(t:ℝ)→(w:Euc k)→Matrix (Fin m) (Fin m) ℝ :=
  fun s t w l j =>(Fin.addCases (m:=1+k) (n:=N) (motive:=fun _=>Fin m→ℝ)
       (fun i:Fin (1+k)=>af s (x t) (a5 t w ⟨i.1,by omega⟩,0)) (fun r:Fin N=>af s (x t) (0,Pi.single r 1)) j) l
 let ae:Matrix (Fin m) (Fin m) ℝ:=fun l j =>
  Fin.addCases (fun i:Fin (1+k) =>
       if au:i.1=0 then (if l=Fin.castAdd N 0 then a0 else 0)
       else if ax:i.1=1 then
          Fin.addCases (fun a:Fin (1+k) =>Fin.addCases (fun _:Fin 1=>(0:ℝ)) (fun p:Fin k=>2*(A p ⟨0,hk⟩:ℝ)) a) (fun _:Fin N=>(0:ℝ)) l
       else
          Fin.addCases (fun a:Fin (1+k) =>Fin.addCases (fun _:Fin 1=>(0:ℝ))
               (fun p:Fin k=>(2*rPi)*(A p ⟨i.1 - 1,by omega⟩:ℝ)) a)
             (fun _:Fin N=>(0:ℝ)) l)
    (fun r:Fin N=>if l=Fin.natAdd (1+k) r then 1 else 0) j
 have bl:∀ (g:Trs k) (q:Fin k),af 1 g (q3n (ι g) (a7 q),0) = ∑ p:Fin k,((2*rPi)*(A p q:ℝ)) •(Pi.single (Fin.castAdd N (Fin.natAdd 1 p)) 1:Fin m→ℝ):=by
  intro g q;have g5:a7 q = ∑ p:Fin k,(A p q:ℝ)•Pi.single p 1:=by
    ext p;simp [a7,Pi.single_apply]
  have ex:(q3n (ι g) (a7 q),(0:Fin N→ℝ)) = ∑ p:Fin k,((2*rPi)*(A p q:ℝ)) •stabilizedBoundaryLieFrame k N ι ν g (Fin.castAdd N (Fin.natAdd 1 p)):=by
    rw [g5,map_sum];apply Prod.ext
    ·
       have ew:(∑ p:Fin k,(2*rPi*(A p q:ℝ)) •stabilizedBoundaryLieFrame k N ι ν g (Fin.castAdd N (Fin.natAdd 1 p))).1 = ∑ p:Fin k,(2*rPi*(A p q:ℝ)) •
               (mfderiv (tM k) (mH k) ι g (tLF k g p):Euc k):=by
          rw [Prod.fst_sum];refine fSc rfl fun p _ => ?_;simp only [stabilizedBoundaryLieFrame,Fin.addCases_left,Fin.addCases_right,Prod.smul_fst]
       rw [ew];change ∑ p:Fin k,q3n (ι g) ((A p q:ℝ)•Pi.single p (1:ℝ))=_;refine fSc rfl fun p _ => ?_;rw [mSm,q3v ac br ad g]
       let vp:Euc k:=mfderiv (tM k) (mH k) ι g (tLF k g p);change (A p q:ℝ)•(2*rPi)•vp=(2*rPi*(A p q:ℝ))•vp;rw [smul_smul,mul_comm]
    ·
       rw [Prod.snd_sum];symm;refine fSz fun p _ => ?_;simp [stabilizedBoundaryLieFrame]
  refine (cAg (af 1 g) ex).trans ?_;rw [map_sum];refine fSc rfl fun p _ => ?_;rw [mSm,bq]
 have cu:∀ g:Trs k,af 1 g (ν g,0)=(Pi.single (Fin.castAdd N 0) 1:Fin m→ℝ):=by
  intro g;have:(ν g,(0:Fin N→ℝ))=stabilizedBoundaryLieFrame k N ι ν g (Fin.castAdd N 0):=by
    have h0:(0:Fin (1+k))=Fin.castAdd k (0:Fin 1):=rfl;rw [h0];simp [stabilizedBoundaryLieFrame]
  rw [this,bq]
 have dj:∀ (g:Trs k) (r:Fin N),af 1 g (0,Pi.single r 1)=(Pi.single (Fin.natAdd (1+k) r) 1:Fin m→ℝ):=by
  intro g r;have:((0:TSH k (ι g)),(Pi.single r 1:Fin N→ℝ)) =stabilizedBoundaryLieFrame k N ι ν g (Fin.natAdd (1+k) r):=by
    simp [stabilizedBoundaryLieFrame]
  rw [this,bq]
 have b7:∀ (g:Trs k) (l:Fin m),
    af 1 g (a0•ν g,0) l=ae l ⟨0,by omega⟩:=fun g l=>by
  rw [show (a0•ν g,(0:Fin N→ℝ))=a0•(ν g,0) by simp,mSm,cu]
  have h0:(⟨0,by omega⟩:Fin m)=Fin.castAdd N (0:Fin (1+k)):=rfl
  rw [h0];simp [ae,Pi.single_apply]
 have b9:∀ (g:Trs k) (l:Fin m),
    af 1 g (rPi⁻¹ • q3n (ι g) a8,0) l=ae l ⟨1,by omega⟩:=fun g l=>by
  have dg:=cAg (fun z=>af 1 g z l) (show ((rPi⁻¹ • q3n (ι g) a8:TSH k (ι g)),(0:Fin N→ℝ)) =rPi⁻¹ • ((q3n (ι g) (a7 ⟨0,hk⟩):TSH k (ι g)),
          (0:Fin N→ℝ)) from Prod.ext rfl (by simp))
  have hs:af 1 g (rPi⁻¹ • ((q3n (ι g) (a7 ⟨0,hk⟩):TSH k (ι g)),(0:Fin N→ℝ))) l=rPi⁻¹ * af 1 g (q3n (ι g) (a7 ⟨0,hk⟩),0) l :=
    cFn ((af 1 g).map_smul rPi⁻¹ ((q3n (ι g) (a7 ⟨0,hk⟩):TSH k (ι g)),(0:Fin N→ℝ))) l
  refine (dg.trans hs).trans ?_;rw [bl]
  have h1:ae l ⟨1,by omega⟩=Fin.addCases (fun a:Fin (1+k)=>Fin.addCases (fun _:Fin 1=>(0:ℝ)) (fun p:Fin k=>2*(A p ⟨0,hk⟩:ℝ)) a) (fun _:Fin N=>0) l:=by change ae l (Fin.castAdd N ⟨1,by omega⟩)=_;dsimp only [ae];rw [Fin.addCases_left,dNg (by norm_num:¬ (1:ℕ)=0),dPo rfl]
  rw [h1]
  refine Fin.addCases (fun a:Fin (1+k) =>
    Fin.addCases (fun b:Fin 1=>by
       rw [Subsingleton.elim b 0]
       simp only [fSA,pSA,sEM];rw [fSz fun p _=>by rw [Pi.single_eq_of_ne' (fun e=>by have:=cAg Fin.val e;dsimp at this;omega),mZe],mZe];simp) (fun p:Fin k=>by
          simp only [Fin.addCases_left,Fin.addCases_right,pSA,fSA,sEM]
          rw [fSs p
             (fun q _ hq=>by have b2:Fin.castAdd N (Fin.natAdd 1 q)≠Fin.castAdd N (Fin.natAdd 1 p):=fun e=>hq (fEx (by have:=cAg Fin.val e;dsimp at this;omega));rw [Pi.single_eq_of_ne' b2,mZe]) (fun hn=>(hn (fMu _)).elim)]
          simp only [Pi.single_eq_same,mOn];have:=Real.pi_pos.ne';field_simp) a)
    (fun r:Fin N=>by simp only [fSA,pSA,sEM];rw [fSz fun p _=>by rw [Pi.single_eq_of_ne' (fun e=>by have:=cAg Fin.val e;dsimp at this;omega),mZe],mZe];simp) l
 have be:∀ t:ℝ,
    a4 1 t (ν (x t))=ae*q00 m (2*rPi*t):=fun t=>by
  have dz:Real.cos (2*rPi*(1 - t))=Real.cos (2*rPi*t):=by
    rw [show 2*rPi*(1 - t) = -(2*rPi*t)+2*rPi by ring,
       Real.cos_add_two_pi,Real.cos_neg]
  have dy:Real.sin (2*rPi*(1 - t)) = -Real.sin (2*rPi*t):=by
    rw [show 2*rPi*(1 - t) = -(2*rPi*t)+2*rPi by ring,
       Real.sin_add_two_pi,Real.sin_neg]
  let f0:Fin m:=⟨0,by omega⟩
  let f1:Fin m:=⟨1,by omega⟩
  have c9:f0≠f1:=fun e=>absurd (cAg Fin.val e) (by norm_num)
  ext l j;rw [mMA];refine Fin.addCases (fun i:Fin (1+k) => ?_) (fun r:Fin N => ?_) j
  · by_cases au:i.1=0
    ·
       have dl:Fin.castAdd N i=f0:=fEx au;rw [Fintype.sum_eq_add f0 f1 c9 (fun q ⟨hq0,hq1⟩=>by
          have:q.1≠0∧q.1≠1:=⟨fun e=>hq0 (fEx e),fun e=>hq1 (fEx e)⟩;dsimp only [q00];rw [dl];by_cases h0:q.1=0; · exact (this.1 h0).elim
          by_cases h1:q.1=1; · exact (this.2 h1).elim
          have b2:q≠f0:=hq0;rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg b2,mZe])]
       dsimp only [a4,a5];simp only [Fin.addCases_left,dPo au,dz,dy]
       let pA:TSH k (ι (x t))×(Fin N→ℝ) :=
          (a0•bs (x t),0)
       let pB:TSH k (ι (x t))×(Fin N→ℝ) :=
          (rPi⁻¹ • q3n (ι (x t)) a8,0)
       have fp:=cAg (fun z=>af 1 (x t) z l) (show ((Real.cos (2*rPi*t)•(a0•bs (x t)) - (-Real.sin (2*rPi*t))•(rPi⁻¹ • q3n (ι (x t)) a8) :
               TSH k (ι (x t))),(0:Fin N→ℝ)) =
               Real.cos (2*rPi*t)•pA+Real.sin (2*rPi*t)•pB from
             Prod.ext (show Real.cos (2*rPi*t)•(a0•bs (x t)) - (-Real.sin (2*rPi*t))•(rPi⁻¹ • q3n (ι (x t)) a8)=Real.cos (2*rPi*t)•(a0•bs (x t))+Real.sin (2*rPi*t)•(rPi⁻¹ • q3n (ι (x t)) a8) by rw [sub_eq_add_neg,neg_smul,neg_neg]) (by simp [pA,pB]))
       refine fp.trans ?_;have hA:af 1 (x t) pA l=ae l f0:=b7 _ _;have hB:af 1 (x t) pB l=ae l f1:=b9 _ _;rw [mAd,mSm,mSm,pAA,pSA,pSA,sEM,sEM,hA,hB]
       dsimp only [q00];rw [dl];simp [f0,f1,mul_comm]
    ·
       by_cases ax:i.1=1
       ·
          have fc:Fin.castAdd N i=f1:=fEx ax;rw [Fintype.sum_eq_add f0 f1 c9 (fun q ⟨hq0,hq1⟩=>by
             have:q.1≠0∧q.1≠1:=⟨fun e=>hq0 (fEx e),fun e=>hq1 (fEx e)⟩;dsimp only [q00];rw [fc];by_cases h0:q.1=0; · exact (this.1 h0).elim
             by_cases h1:q.1=1; · exact (this.2 h1).elim
             have b2:q≠f1:=hq1;rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg b2,mZe])]
          dsimp only [a4,a5];simp only [Fin.addCases_left,dNg au,dPo ax,dz,dy]
          let pA:TSH k (ι (x t))×(Fin N→ℝ) :=
             (a0•bs (x t),0)
          let pB:TSH k (ι (x t))×(Fin N→ℝ) :=
             (rPi⁻¹ • q3n (ι (x t)) a8,0)
          have fs:=cAg (fun z=>af 1 (x t) z l) (show (((-Real.sin (2*rPi*t))•(a0•bs (x t)) +Real.cos (2*rPi*t)•(rPi⁻¹ • q3n (ι (x t)) a8) :
                TSH k (ι (x t))),(0:Fin N→ℝ)) = (-Real.sin (2*rPi*t))•pA+Real.cos (2*rPi*t)•pB from
               Prod.ext rfl (by simp [pA,pB]))
          refine fs.trans ?_;have hA:af 1 (x t) pA l=ae l f0:=b7 _ _;have hB:af 1 (x t) pB l=ae l f1:=b9 _ _
          rw [mAd,mSm,mSm,pAA,pSA,pSA,sEM,sEM,hA,hB];dsimp only [q00];rw [fc];simp [f0,f1];ring
       ·
          have dc:(Fin.castAdd N i).1≠0:=au;have cy:(Fin.castAdd N i).1≠1:=ax
          rw [fSs (Fin.castAdd N i)
             (fun q _ hq=>by dsimp only [q00];rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg hq,mZe]) (fun hn=>(hn (fMu _)).elim)]
          dsimp only [q00,a4,a5];simp only [dc,cy,and_false, ↓reduceIte,mOn,Fin.addCases_left,dNg au,dNg ax];rw [bl]
          dsimp only [ae];simp only [Fin.addCases_left,dNg au,dNg ax]
          refine Fin.addCases (fun a:Fin (1+k) =>
             Fin.addCases (fun b:Fin 1=>by
               rw [Subsingleton.elim b 0];simp only [Fin.addCases_left,fSA,pSA,sEM];exact fSz fun p _=>by
                have b2:Fin.castAdd N (Fin.natAdd 1 p)≠Fin.castAdd N (Fin.castAdd k 0) :=
                 fun e=>by have:=cAg Fin.val e;dsimp at this;omega
                rw [Pi.single_eq_of_ne' b2,mZe])
               (fun p:Fin k=>by
                simp only [Fin.addCases_left,Fin.addCases_right,fSA,pSA,sEM]
                rw [fSs p
                 (fun q _ hq=>by
                  have b2:Fin.castAdd N (Fin.natAdd 1 q)≠Fin.castAdd N (Fin.natAdd 1 p) :=
                   fun e=>hq (fEx (by have:=cAg Fin.val e;dsimp at this;omega))
                  rw [Pi.single_eq_of_ne' b2,mZe])
                 (fun hn=>(hn (fMu _)).elim)]
                simp) a)
             (fun r:Fin N=>by
               simp only [Fin.addCases_right,fSA,pSA,sEM];exact fSz fun p _=>by
                have b2:Fin.castAdd N (Fin.natAdd 1 p)≠Fin.natAdd (1+k) r :=
                 fun e=>by have:=cAg Fin.val e;dsimp at this;omega
                rw [Pi.single_eq_of_ne' b2,mZe]) l
  · have dc:(Fin.natAdd (1+k) r).1≠0:=by dsimp;omega
    have cy:(Fin.natAdd (1+k) r).1≠1:=by dsimp;omega
    rw [fSs (Fin.natAdd (1+k) r)
       (fun q _ hq=>by dsimp only [q00];rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg hq,mZe]) (fun hn=>(hn (fMu _)).elim)]
    dsimp only [q00,a4];simp only [dc,cy,and_false, ↓reduceIte,mOn,Fin.addCases_right];rw [dj];simp [ae,Pi.single_apply]
 have aq:∀ (s:uIv) (t:ℝ) (w:Euc k),
    w.ofLp 0<0→(a4 s t w).det≠0:=fun s t w hw=>by
  have ⟨hreg_g,_,hrg_g⟩:=q47 ac br ad (x t);have fj:a0•w∉LinearMap.range (q3n (ι (x t))).toLinearMap:=by
    intro hm;have:(a0•w).ofLp 0=0:=(Set.ext_iff.1 hrg_g _).1 hm;simp only [PiLp.smul_apply,sEM] at this;exact (mul_eq_zero.1 this).elim ch hw.ne
  have g7:LinearIndependent ℝ (a5 t w):=by
    have ec:a5 t w=q5t hk a7 (a3 t) (ι (x t)) (a0•w):=by
       ext i l;dsimp only [a5,q5t,a3];rw [ai t,div_one,div_one]
    rw [ec];exact q5x hk aw (a3 t) _ _ (by rw [ai];norm_num) fj hreg_g
  have e9:a4 s t w=(Pmat (s,x t))⁻¹ * ab (ι (x t)) (a5 t w):=by
    ext l j;rw [mMA];refine Fin.addCases (fun i:Fin (1+k) => ?_) (fun r:Fin N => ?_) j
    · dsimp only [a4,ab,q5u];simp only [Fin.addCases_left,ar,Matrix.mulVec,dotProduct]
    · dsimp only [a4,ab,q5u];simp only [Fin.addCases_right,ar,Matrix.mulVec,dotProduct]
  rw [e9,Matrix.det_mul];have bz:(Pmat (s,x t))⁻¹ * Pmat (s,x t)=1:=by
    rw [Matrix.inv_def,Matrix.smul_mul,Matrix.adjugate_mul,smul_smul,Ring.inverse_mul_cancel _ (isUnit_iff_ne_zero.2 (b1 _)),oSm]
  have em:((Pmat (s,x t))⁻¹).det≠0:=fun h0=>by
    have:=cAg Matrix.det bz;rw [Matrix.det_mul,h0,zMl,Matrix.det_one] at this;norm_num at this
  exact mul_ne_zero em (q5w Φ _ _ g7)
 have c7:ae.det≠0:=by
  have:=aq 1 0 (ν (x 0)) (bt (x 0));rwa [be 0,mZe,q01,mMO] at this
 have av:ae⁻¹ * ae=1:=by
  rw [Matrix.inv_def,Matrix.smul_mul,Matrix.adjugate_mul,smul_smul,Ring.inverse_mul_cancel _ (isUnit_iff_ne_zero.2 c7),oSm]
 have bj:(ae⁻¹).det≠0:=fun h0=>by
  have:=cAg Matrix.det av;rw [Matrix.det_mul,h0,zMl,Matrix.det_one] at this;norm_num at this
 have c5:∀ t:ℝ,a4 0 t (ag (x t))=MD (a3 t):=fun t=>by
  have fu:a3 t∈e2 :=
    ⟨by
      dsimp [D,q4a,a3];rw [rCS];norm_num,
      by rw [ai];norm_num⟩
  rw [ep (a3 t) fu];have dd:bo (a3 t)*a9⁻¹ = x t:=by
    dsimp only [bo,a3,x];rw [bk,as]
  have ff:a6*(4 - 4*q5k (a3 t))=0:=by rw [ai];ring
  have ei:ca (a3 t)=ι (x t):=by
    dsimp only [ca];rw [ff,ay.init,dd,ad,mOn]
  have fl:((-a0)•(q2x (bo (a3 t)*a9⁻¹) (γ 0) (aj 0):Euc k)) =a0•ag (x t):=by
    have fm:a0•ag (x t)=(-a0)•(q2x (x t) (ι 1) (aj 0):Euc k):=by
       let w0:Euc k:=q2x (x t) (ι 1) (aj 0);change a0•(-w0)=(-a0)•w0;rw [smul_neg,neg_smul]
    rw [fm];congr 1;have h1:bo (a3 t)*a9⁻¹ = x t:=dd;have h2 : γ 0=ι 1:=ay.init;rw [h1,h2]
  have g6:cs (a3 t)=a5 t (ag (x t)):=by
    ext i l;dsimp only [cs,a5,az,q5t];rw [ff,ai t,div_one,div_one,ei,fl]
  ext l j;refine Fin.addCases (fun i:Fin (1+k) => ?_) (fun r:Fin N => ?_) j
  · dsimp only [a4,cr,ab,q5u];simp only [Fin.addCases_left,cf]
    have bf:∀ (c2 c4:W) (cd cg:Euc k),c2=c4→cd=cg →
          Φ c2 (cd,0) l=Φ c4 (cg,0) l:=by rintro _ _ _ _ rfl rfl;rfl
    exact bf _ _ _ _ ei.symm (cFn g6.symm _)
  · dsimp only [a4,cr,ab,q5u];simp only [Fin.addCases_right,cf]
    have bf:∀ (c2 c4:W),c2=c4 →
          Φ c2 (0,Pi.single r 1) l=Φ c4 (0,Pi.single r 1) l:=by rintro _ _ rfl;rfl
    exact bf _ _ ei.symm
 have b4:Continuous (fun g:Trs k =>(⟨ι g,ag g⟩:TBH k W)):=by
  have hd:Continuous (fun g:Trs k =>(⟨g•ι 1,q2x g (ι 1) (aj 0)⟩:TBH k W)) :=(q35 ac).comp (continuous_id.prodMk (cCt:Continuous
          (fun _:Trs k=>(⟨ι 1,aj 0⟩:TBH k W))))
  have f4:Continuous (fun g:Trs k =>(⟨ι g,(q2x g (ι 1) (aj 0):Euc k)⟩:TBH k W)) :=
    hd.congr fun g=>by
       have e6:g•ι 1=ι g:=by rw [ad,mOn]
       exact congrArg₂ (Bundle.TotalSpace.mk' (Euc k)) e6 rfl
  have fr:=q5p (f:=ι) (S:=univ) (c:=fun _:Trs k=>(-1:ℝ)) cOC f4.continuousOn
  exact continuousOn_univ.1 (fr.congr fun g _=>congrArg₂ (Bundle.TotalSpace.mk' (Euc k)) rfl (neg_one_smul _ _).symm)
 have b0:∀ (da:ℝ→uIv) (co:ℝ×ℝ→Euc k),Continuous da →Continuous (fun p:ℝ×ℝ =>(⟨ι (x p.2),co p⟩:TBH k W)) →
    Continuous (fun p:ℝ×ℝ=>a4 (da p.1) p.2 (co p)):=by
  intro da co g3 g2
  have d8:Continuous (fun p:ℝ×ℝ=>(Pmat (da p.1,x p.2))⁻¹) :=cx.comp_continuous (d1.comp ((g3.comp cFs).prodMk (al.comp cSd))) fun p=>b1 _
  have e7:Continuous (fun p:ℝ×ℝ=>ι (x p.2)) :=br.1.continuous.comp (al.comp cSd)
  have e0:ContinuousOn (fun p:ℝ×ℝ =>(⟨ι (x p.2),rPi⁻¹ • q3n (ι (x p.2)) a8⟩ : TBH k W)) univ :=q5p (f:=fun p:ℝ×ℝ=>ι (x p.2)) (c:=fun _=>rPi⁻¹) cOC
       ((q42 ac).comp (e7.prodMk (cCt:Continuous (fun _:ℝ×ℝ=>a8)))).continuousOn
  have ey:Continuous (fun p:ℝ×ℝ=>Real.cos (2*rPi*(1 - p.2))) :=Real.continuous_cos.comp (continuous_const.mul (continuous_const.sub cSd))
  have e1:Continuous (fun p:ℝ×ℝ=>Real.sin (2*rPi*(1 - p.2))) :=Real.continuous_sin.comp (continuous_const.mul (continuous_const.sub cSd))
  have dx:ContinuousOn (fun p:ℝ×ℝ =>(⟨ι (x p.2),a0•co p⟩:TBH k W)) univ :=b6 cOC g2.continuousOn
  have dw:Continuous (fun p:ℝ×ℝ =>ab (ι (x p.2)) (a5 p.2 (co p))) :=
    continuousOn_univ.1 (q5v ct e7.continuousOn fun i=>by
       by_cases au:i.1=0
       · exact (q5q (q5p ey.continuousOn dx)
             (q5p e1.neg.continuousOn e0)).congr fun p _=>by
             dsimp only [a5,Pi.neg_apply];rw [dPo au,neg_smul,← sub_eq_add_neg]
       ·
          by_cases ax:i.1=1
          · exact (q5q (q5p e1.continuousOn dx)
               (q5p ey.continuousOn e0)).congr fun p _=>by
               dsimp only [a5];rw [dNg au,dPo ax]
          ·
             have h1:ContinuousOn (fun p:ℝ×ℝ =>
                (⟨ι (x p.2),q3n (ι (x p.2)) (a7 ⟨i.1 - 1,by omega⟩)⟩ :
                 TBH k W)) univ :=
               ((q42 ac).comp (e7.prodMk cCt)).continuousOn
             exact h1.congr fun p _=>by dsimp only [a5];rw [dNg au,dNg ax])
  refine (d8.mul dw).congr fun p => ?_;ext l j;change ((Pmat (da p.1,x p.2))⁻¹ * q5u N Φ (ι (x p.2)) (a5 p.2 (co p))) l j=_;rw [mMA]
  refine Fin.addCases (fun i:Fin (1+k) => ?_) (fun r:Fin N => ?_) j
  · dsimp only [a4,q5u];simp only [Fin.addCases_left,ar,Matrix.mulVec,dotProduct]
  · dsimp only [a4,q5u];simp only [Fin.addCases_right,ar,Matrix.mulVec,dotProduct]
 let a1:ℝ→uIv:=fun u =>
  ⟨max 0 (min 1 u),⟨le_max_left _ _,max_le zero_le_one (mLL _ _)⟩⟩
 have ap:Continuous a1 :=Continuous.subtype_mk (continuous_const.sup (continuous_const.inf cId)) _;have ah:∀ u∈Icc (0:ℝ) 1,(a1 u:ℝ)=u:=fun u hu=>by
  dsimp [a1];rw [min_eq_right hu.2,max_eq_right hu.1]
 let bn:ℝ×ℝ→Matrix (Fin m) (Fin m) ℝ:=fun p =>
  let u:=(a1 p.1:ℝ)
  a4 1 p.2 ((1 - u)•bs (x p.2)+u•ag (x p.2))
 let bm:ℝ×ℝ→Matrix (Fin m) (Fin m) ℝ:=fun p =>
  a4 (a1 (1 - p.1)) p.2 (ag (x p.2))
 let bp:ℝ×ℝ→Matrix (Fin m) (Fin m) ℝ:=fun p =>
  let u:=(a1 p.1:ℝ)
  MD ((1 - u)*(a3 p.2).1,(1 - u)*(a3 p.2).2)
 have d4:Continuous bn :=b0 (fun _=>1) (fun p=>(1 - (a1 p.1:ℝ))•bs (x p.2)+(a1 p.1:ℝ)•ag (x p.2)) cCt (continuousOn_univ.1 (d6
       (b6 (continuous_const.sub (continuous_subtype_val.comp (ap.comp cFs))).continuousOn (ea.comp (al.comp cSd)).continuousOn) (b6 (continuous_subtype_val.comp (ap.comp cFs)).continuousOn (b4.comp (al.comp cSd)).continuousOn)))
 have d7:Continuous bm :=b0 (fun u=>a1 (1 - u)) (fun p=>ag (x p.2)) (ap.comp (continuous_const.sub cId)) (b4.comp (al.comp cSd))
 have bi:∀ p:ℝ×ℝ,
    let u:=(a1 p.1:ℝ);((1 - u)*(a3 p.2).1,(1 - u)*(a3 p.2).2)∈D:=fun p=>by
  have hu:=(a1 p.1).2;dsimp [D,q4a,a3]
  calc ((1 - (a1 p.1:ℝ))*Real.cos (2*rPi*(1 - p.2)))^2 +
          ((1 - (a1 p.1:ℝ))*Real.sin (2*rPi*(1 - p.2)))^2
       = (1 - (a1 p.1:ℝ))^2 *
             (Real.cos (2*rPi*(1 - p.2))^2+Real.sin (2*rPi*(1 - p.2))^2):=by
          ring
    _=(1 - (a1 p.1:ℝ))^2:=by rw [rCS,mOn]
    _≤1^2:=by nlinarith [hu.1,hu.2]
 have d9:Continuous bp:=by
  have fg:Continuous (fun p:ℝ×ℝ =>((1 - (a1 p.1:ℝ))*(a3 p.2).1,(1 - (a1 p.1:ℝ))*(a3 p.2).2)):=by
    have hu:Continuous (fun p:ℝ×ℝ=>1 - (a1 p.1:ℝ)):=continuous_const.sub (continuous_subtype_val.comp (ap.comp cFs))
    have h1:Continuous (fun p:ℝ×ℝ=>Real.cos (2*rPi*(1 - p.2))):=Real.continuous_cos.comp (continuous_const.mul (continuous_const.sub cSd))
    have h2:Continuous (fun p:ℝ×ℝ=>Real.sin (2*rPi*(1 - p.2))):=Real.continuous_sin.comp (continuous_const.mul (continuous_const.sub cSd))
    exact (hu.mul h1).prodMk (hu.mul h2)
  exact e8.comp_continuous fg bi
 let Hraw:uIv×uIv→Matrix (Fin m) (Fin m) ℝ:=fun q =>
  let s:=(q.1:ℝ);let t:=(q.2:ℝ)
  if s≤1/3 then bn (3*s,t)
  else if s≤2/3 then bm (3*s - 1,t)
  else bp (3*s - 2,t)
 have eu:∀ t:ℝ,bn (1,t)=bm (0,t):=fun t=>by
  dsimp only [bn,bm];rw [ah 1 ⟨zero_le_one,le_rfl⟩,sSf,zSm,oSm,zAd,sZe,show a1 1=1 from sEx (ah 1 ⟨zero_le_one,le_rfl⟩)]
 have ez:∀ t:ℝ,bm (1,t)=bp (0,t):=fun t=>by
  dsimp only [bm,bp];rw [sSf,show a1 0=0 from sEx (ah 0 ⟨le_rfl,zero_le_one⟩),Icc.coe_zero,sZe,oMl,oMl,c5]
 have de:Continuous Hraw:=by
  refine Continuous.if_le (d4.comp ((continuous_const.mul (continuous_subtype_val.comp cFs)).prodMk (continuous_subtype_val.comp cSd)))
    (Continuous.if_le (d7.comp (((continuous_const.mul (continuous_subtype_val.comp cFs)).sub cCt).prodMk (continuous_subtype_val.comp cSd)))
       (d9.comp (((continuous_const.mul (continuous_subtype_val.comp cFs)).sub cCt).prodMk (continuous_subtype_val.comp cSd))) (continuous_subtype_val.comp cFs) cCt
       (fun q hq=>by
          rw [hq,show (3:ℝ)*(2/3) - 1=1 by ring,show (3:ℝ)*(2/3) - 2=0 by ring]
          exact ez _))
    (continuous_subtype_val.comp cFs) cCt (fun q hq=>by
       rw [hq,if_pos (by norm_num:(1/3:ℝ)≤2/3)];norm_num;exact eu _)
 let Htot:uIv×uIv→Matrix (Fin m) (Fin m) ℝ :=
  fun q=>ae⁻¹ * Hraw q
 have dt:2≤m:=by dsimp [m];omega
 refine rotMat_not_nullhomotopic dt Htot (continuous_const.mul de) ?_ ?_ ?_ ?_
 ·
  intro q;dsimp only [Htot,Hraw];rw [Matrix.det_mul];refine mul_ne_zero bj ?_
  split_ifs
  · dsimp only [bn];refine aq 1 _ _ ?_;have hu:=(a1 (3*(q.1:ℝ))).2;have h1:=bt (x (q.2:ℝ));have h2:=bb (x (q.2:ℝ))
    change (1 - (a1 (3*(q.1:ℝ)):ℝ))*(ν (x (q.2:ℝ))).ofLp 0 +(a1 (3*(q.1:ℝ)):ℝ)*(ag (x (q.2:ℝ))).ofLp 0<0;rcases eq_or_lt_of_le hu.1 with he | hp
    · rw [← he];linarith
    ·
       have g9:(1 - (a1 (3*(q.1:ℝ)):ℝ))*(ν (x (q.2:ℝ))).ofLp 0≤0 :=mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hu.2) h1.le
       linarith [mul_neg_of_pos_of_neg hp h2]
  · exact aq _ _ _ (bb _)
  · exact d5 _ (bi _)
 ·
  intro t;dsimp only [Htot,Hraw];rw [Icc.coe_zero,if_pos (by norm_num),mZe]
  dsimp only [bn];rw [ah 0 ⟨le_rfl,zero_le_one⟩,sZe,oSm,zSm,aZe,be,← mAs,av,mOM]
 ·
  intro t;dsimp only [Htot,Hraw];have h1:∀ u:uIv,Htot (1,u)=ae⁻¹ * MD (0,0):=fun u=>by
    dsimp only [Htot,Hraw];rw [Icc.coe_one,if_neg (by norm_num),if_neg (by norm_num),
       show (3:ℝ)*1 - 2=1 by ring]
    dsimp only [bp];simp only [ah 1 ⟨zero_le_one,le_rfl⟩,sSf,zMl]
  exact (h1 t).trans (h1 0).symm
 ·
  intro s;dsimp only [Htot,Hraw];congr 1;rw [Icc.coe_zero,Icc.coe_one]
  have bh:∀ (u:uIv) (bg:(g:Trs k)→Euc k),
       a4 u 0 (bg (x 0))=a4 u 1 (bg (x 1)):=fun u bg=>by
    have dh:Real.cos (2*rPi*(1 - (0:ℝ))) =
          Real.cos (2*rPi*(1 - (1:ℝ))):=by simp
    have df:Real.sin (2*rPi*(1 - (0:ℝ))) =
          Real.sin (2*rPi*(1 - (1:ℝ))):=by simp
    have bf:∀ (b8 ba:Trs k) (db d2 d0 d3:ℝ),b8=ba→db=d2→d0=d3 →(fun l j:Fin m =>
             (Fin.addCases (m:=1+k) (n:=N) (motive:=fun _=>Fin m→ℝ) (fun i:Fin (1+k)=>af u b8
               ((if au:i.1=0 then db•(a0•bg b8) - d0•(rPi⁻¹ • q3n (ι b8) a8)
                else if ax:i.1=1 then d0•(a0•bg b8)+db•(rPi⁻¹ • q3n (ι b8) a8)
                else q3n (ι b8) (a7 ⟨i.1 - 1,by omega⟩)),0))
               (fun r:Fin N=>af u b8 (0,Pi.single r 1)) j) l) =
          (fun l j:Fin m =>(Fin.addCases (m:=1+k) (n:=N) (motive:=fun _=>Fin m→ℝ) (fun i:Fin (1+k)=>af u ba
               ((if au:i.1=0 then d2•(a0•bg ba) - d3•(rPi⁻¹ • q3n (ι ba) a8)
                else if ax:i.1=1 then d3•(a0•bg ba)+d2•(rPi⁻¹ • q3n (ι ba) a8)
                else q3n (ι ba) (a7 ⟨i.1 - 1,by omega⟩)),0))
               (fun r:Fin N=>af u ba (0,Pi.single r 1)) j) l):=by
       rintro _ _ _ _ _ _ rfl rfl rfl;rfl
    exact bf _ _ _ _ _ _ bw dh df
  split_ifs
  · exact bh 1 (fun g =>
       (1 - (a1 (3*(s:ℝ)):ℝ))•bs g +(a1 (3*(s:ℝ)):ℝ)•ag g)
  · exact bh (a1 (1 - (3*(s:ℝ) - 1))) ag
  · dsimp only [bp];rw [c0]
end
end MO432398
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_432398.main) := by
  rintro ⟨k, hk, h⟩
  exact MO432398.not_hasEquivariantActionFramedNullbordism (by omega : 1 ≤ k) h
