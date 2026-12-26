import OMAStatements.S_mo_444333
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Formula
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finsupp.Fintype
import Mathlib.Data.Int.Star
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Constructions
import Mathlib.Topology.MetricSpace.Basic
open scoped Polynomial TensorProduct
open OMA.S_mo_444333 Polynomial Filter Topology
namespace BP
open Complex (I I_sq)
open Equiv (Perm)
open Finsupp (single mapDomain)
open Genus2Curve (polyOrd chartAffine chartInf)
abbrev Px:=ℂ[X]
noncomputable abbrev nh:Filter ℂ:=nhdsWithin 0 {0}ᶜ
abbrev m0:=@mul_ne_zero
abbrev w0:=@pow_ne_zero
abbrev d0:=@div_ne_zero
abbrev g0:=@neg_ne_zero
abbrev s0:=@sub_ne_zero
abbrev qE:=@sq_eq_sq_iff_eq_or_eq_neg
abbrev q0:=@sq_eq_zero_iff
abbrev sZ:=@sub_eq_zero
abbrev mZ:=@mul_eq_zero
abbrev dZ:=@div_eq_zero_iff
abbrev dI:=@div_eq_iff
abbrev tK:=@tendsto_const_nhds
abbrev sW:=@self_mem_nhdsWithin
abbrev bN:=@Metric.ball_mem_nhds
abbrev rZ:=@rootMultiplicity_eq_zero
abbrev rX:=@rootMultiplicity_X_sub_C_self
abbrev xN:=@X_sub_C_ne_zero
abbrev lN:=@leadingCoeff_ne_zero
abbrev aS:=@IsAlgClosed.splits
abbrev dR:=@dvd_iff_isRoot
abbrev AE:=@AddMonoid.End
abbrev qM:=@QuotientAddGroup.mk
abbrev qZ:=@QuotientAddGroup.eq_zero_iff
abbrev fI:=@Finset.mem_insert
abbrev fS:=@Finset.mem_singleton
abbrev fR:=@Finset.mem_range
abbrev fL:=@Finset.mem_union_left
abbrev fU:=@Finset.mem_union_right
abbrev fG:=@Finset.sum_congr
abbrev fA:=@Finsupp.coe_add
abbrev fB:=@Finsupp.coe_sub
abbrev fM:=@Finsupp.coe_smul
abbrev fZ:=@Finsupp.coe_zero
abbrev fK:=@Finsupp.mem_support_iff
abbrev mT:=@Multiset.mem_toFinset
abbrev sI:=@Set.mem_singleton_iff
abbrev oG:=@TopologicalSpace.isOpen_generateFrom_of_mem
abbrev fJ:=@Function.Injective
abbrev mL:=@mul_left_cancel₀
abbrev mR:=@mul_right_cancel₀
abbrev nP:=@norm_pos_iff
abbrev gC:=@congr_arg
abbrev oN:=@isOpen_ne
abbrev cN:=@Complex.I_ne_zero
abbrev eF:=@Eventually.of_forall
abbrev eV:=@Polynomial.eval_mul
abbrev eD:=@Polynomial.eval_add
abbrev eS:=@Polynomial.eval_sub
abbrev eW:=@Polynomial.eval_pow
abbrev eG:=@Polynomial.eval_neg
abbrev nU:=@Polynomial.natDegree_mul
abbrev nL:=@Polynomial.natDegree_add_le
abbrev aN:=@add_eq_zero_iff_eq_neg
abbrev iA:=@Pi.add_apply
abbrev iB:=@Pi.sub_apply
abbrev pM:=@Pi.smul_apply
abbrev dN:=@dist_eq_norm
abbrev dR0:=@dist_zero_right
abbrev aH:=@AddMonoidHom.mk'
abbrev fE:=@Finset.mem_image
abbrev fC0:=@Finset.card_insert_of_notMem
abbrev fV:=@Finset.sum_insert
abbrev fU0:=@Finset.mem_biUnion
abbrev eZ:=@Polynomial.eval_zero
abbrev eO:=@Polynomial.eval_one
abbrev eC:=@Polynomial.eval_C
abbrev eX:=@Polynomial.eval_X
abbrev fN0:=@Finset.card_singleton
abbrev fQ:=@Finset.sum_singleton
abbrev nX:=@Polynomial.natDegree_X
abbrev nM:=@Polynomial.natDegree_C_mul_le
abbrev nK:=@Polynomial.natDegree_mul_le
abbrev nP0:=@Polynomial.natDegree_pow_le
abbrev nG:=@Polynomial.natDegree_neg
abbrev cZ:=@Polynomial.coeff_eq_zero_of_natDegree_lt
abbrev mK:=@Metric.mem_ball
abbrev mH:=@Metric.mem_nhds_iff
abbrev tN:=@Metric.tendsto_nhds
abbrev cK:=@continuous_const
abbrev cJ:=@continuous_id
abbrev eY:=@Equiv.apply_symm_apply
abbrev nS:=@Nat.lt_succ_iff
abbrev wZ:=@pow_eq_zero_iff
abbrev zM:=@two_zsmul
abbrev sQ:=@smul_eq_mul
abbrev nQ:=@neg_sq
abbrev mW:=@mul_pow
abbrev pD:=@pow_add
abbrev pS:=@pow_succ'
abbrev mC:=@mul_comm
abbrev mA0:=@mul_assoc
abbrev aZ:=@add_zero
abbrev zA:=@zero_add
abbrev mO:=@mul_one
abbrev oM:=@one_mul
abbrev rP:=@Polynomial.mem_roots
abbrev dE:=@Polynomial.degree_eq_natDegree
abbrev nZ:=@Polynomial.natDegree_eq_zero_iff_degree_le_zero
abbrev tZ:=@tendsto_zero_iff_norm_tendsto_zero
abbrev iR:=@lt_irrefl
abbrev pI:=@Prod.mk.injEq
abbrev fD:=@Finset.sum_add_distrib
abbrev fF:=@Finset.mem_filter
abbrev sP:=@Set.mem_preimage
abbrev lT:=@le_trans
abbrev nN:=@norm_nonneg
abbrev iN:=@inv_ne_zero
abbrev aC0:=@add_comm
abbrev aA:=@add_assoc
abbrev zM0:=@zero_mul
abbrev mZ0:=@mul_zero
abbrev gZ:=@neg_zero
noncomputable def s2:ℂ:=((Real.sqrt 2:ℝ):ℂ)
noncomputable def w:ℂ:=I*s2
noncomputable def z8:ℂ:=(1+I)/s2
lemma bZ:s2^2=2:=by
 unfold s2;norm_cast;exact Real.sq_sqrt (by norm_num)
lemma dM:s2 ≠ 0:=by
 intro h
 have:s2^2=0:=by simp[h]
 rw[bZ] at this;norm_num at this
lemma i8:w^2 = -2:=by
 unfold w;rw[mW,I_sq,bZ];ring
lemma bP:w ≠ 0:=by
 intro h
 have:w^2=0:=by simp[h]
 rw[i8] at this;norm_num at this
lemma eo:z8^2=I:=by
 unfold z8;rw[div_pow,bZ];linear_combination (1/2:ℂ)*I_sq
lemma eN:z8^4 = -1:=by
 calc z8^4=(z8^2)^2:=by ring
   _ = -1:=by rw[eo,I_sq]
lemma aQ:z8 ≠ 0:=by
 intro h
 have:z8^4=0:=by simp[h]
 rw[eN] at this;norm_num at this
noncomputable def a5:WeierstrassCurve.Affine ℂ :=
 { a₁:=0,a₂:=4,a₃:=0,a₄:=2,a₆:=0 }
lemma iOΔ : a5.Δ = 512:=by
 simp[a5,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
  WeierstrassCurve.b₆,WeierstrassCurve.b₈]
 norm_num
lemma gA:a5.IsElliptic:=by
 rw[WeierstrassCurve.isElliptic_iff,iOΔ];exact isUnit_iff_ne_zero.mpr (by norm_num)
lemma i9 (x y:ℂ) :
 a5.Equation x y ↔ y^2=x^3+4*x^2+2*x:=by
 rw[WeierstrassCurve.Affine.equation_iff];simp[a5]
lemma ai (x y:ℂ) :
 a5.Nonsingular x y ↔ y^2=x^3+4*x^2+2*x:=by
 have:a5.IsElliptic:=gA;rw[← a5.equation_iff_nonsingular,i9]
noncomputable def aI (x y:ℂ) (h:y^2=x^3+4*x^2+2*x):a5.Point :=
 WeierstrassCurve.Affine.Point.some x y ((ai x y).mpr h)
lemma cv (x y:ℂ) (h:y^2=x^3+4*x^2+2*x):aI x y h ≠ 0:=by
 unfold aI;intro hc;cases hc
lemma aC {x₁ y₁ x₂ y₂:ℂ} {h₁:y₁^2=x₁^3+4*x₁^2+2*x₁}
 {h₂:y₂^2=x₂^3+4*x₂^2+2*x₂} (hx:x₁=x₂) (hy:y₁=y₂) :
 aI x₁ y₁ h₁=aI x₂ y₂ h₂:=by
 subst hx;subst hy;rfl
lemma cr {x₁ y₁ x₂ y₂:ℂ} {h₁:y₁^2=x₁^3+4*x₁^2+2*x₁}
 {h₂:y₂^2=x₂^3+4*x₂^2+2*x₂} (heq:aI x₁ y₁ h₁=aI x₂ y₂ h₂) :
 x₁=x₂ ∧ y₁=y₂:=by
 unfold aI at heq
 injection heq with hx hy
 exact ⟨hx,hy⟩
lemma fP (x y:ℂ):a5.negY x y = -y:=by
 simp[WeierstrassCurve.Affine.negY,a5]
lemma bn (x y:ℂ) (h:y^2=x^3+4*x^2+2*x) :
 -aI x y h=aI x (-y) (by linear_combination h):=by
 unfold aI;rw[WeierstrassCurve.Affine.Point.neg_some];simp only[fP]
lemma gW {x₁ x₂ y₁ y₂:ℂ} (hx:x₁ ≠ x₂) :
 a5.slope x₁ x₂ y₁ y₂=(y₁-y₂)/(x₁-x₂) :=
 WeierstrassCurve.Affine.slope_of_X_ne hx
lemma gX {x y:ℂ} (hy:y ≠ 0) :
 a5.slope x x y y=(3*x^2+8*x+2)/(2*y):=by
 have q1:y ≠ a5.negY x y:=by
  rw[fP];intro hc;apply hy;linear_combination (1/2:ℂ)*hc
 rw[WeierstrassCurve.Affine.slope_of_Y_ne rfl q1];simp[a5];ring_nf
lemma gS (x₁ x₂ L:ℂ):a5.addX x₁ x₂ L=L^2-4-x₁-x₂:=by
 simp[WeierstrassCurve.Affine.addX,a5]
lemma gT (x₁ x₂ y₁ L:ℂ) :
 a5.addY x₁ x₂ y₁ L=L*(x₁-a5.addX x₁ x₂ L)-y₁:=by
 simp[WeierstrassCurve.Affine.addY,WeierstrassCurve.Affine.addX,WeierstrassCurve.Affine.negY,a5]
 ring
lemma bg {x₁ y₁ x₂ y₂:ℂ}
 (h₁:y₁^2=x₁^3+4*x₁^2+2*x₁)
 (h₂:y₂^2=x₂^3+4*x₂^2+2*x₂) (hx:x₁ ≠ x₂) :
 let L:=(y₁-y₂)/(x₁-x₂);let x₃:=L^2-4-x₁-x₂;let y₃:=L*(x₁-x₃)-y₁
 ∃ h₃:y₃^2=x₃^3+4*x₃^2+2*x₃,aI x₁ y₁ h₁+aI x₂ y₂ h₂=aI x₃ y₃ h₃:=by
 intro L x₃ y₃
 have hsum:=WeierstrassCurve.Affine.Point.add_of_X_ne
  (h₁:=(ai x₁ y₁).mpr h₁) (h₂:=(ai x₂ y₂).mpr h₂) hx
 have hL:a5.slope x₁ x₂ y₁ y₂=L:=gW hx
 have q1:a5.addX x₁ x₂ (a5.slope x₁ x₂ y₁ y₂)=x₃:=by
  rw[hL,gS]
 have q3:a5.addY x₁ x₂ y₁ (a5.slope x₁ x₂ y₁ y₂)=y₃:=by
  rw[gT,q1,hL]
 have q4:a5.Nonsingular x₃ y₃:=by
  rw[← q1,← q3]
  exact WeierstrassCurve.Affine.nonsingular_add
   ((ai x₁ y₁).mpr h₁) ((ai x₂ y₂).mpr h₂) (fun hc=>hx hc.1)
 refine ⟨(ai x₃ y₃).mp q4,?_⟩
 unfold aI;rw[hsum];simp only[q1,q3]
lemma bv {x y:ℂ}
 (h:y^2=x^3+4*x^2+2*x) (hy:y ≠ 0) :
 let L:=(3*x^2+8*x+2)/(2*y);let x₃:=L^2-4-2*x;let y₃:=L*(x-x₃)-y
 ∃ h₃:y₃^2=x₃^3+4*x₃^2+2*x₃,aI x y h+aI x y h=aI x₃ y₃ h₃:=by
 intro L x₃ y₃
 have q4:y ≠ a5.negY x y:=by
  rw[fP];intro hc;apply hy;linear_combination (1/2:ℂ)*hc
 have hsum:=WeierstrassCurve.Affine.Point.add_self_of_Y_ne
  (h₁:=(ai x y).mpr h) q4
 have hL:a5.slope x x y y=L:=gX hy
 have q1:a5.addX x x (a5.slope x x y y)=x₃:=by
  rw[hL,gS];ring
 have q3:a5.addY x x y (a5.slope x x y y)=y₃:=by
  rw[gT,q1,hL]
 have q5:a5.Nonsingular x₃ y₃:=by
  rw[← q1,← q3]
  exact WeierstrassCurve.Affine.nonsingular_add
   ((ai x y).mpr h) ((ai x y).mpr h) (fun hc=>q4 hc.2)
 refine ⟨(ai x₃ y₃).mp q5,?_⟩
 unfold aI;rw[hsum];simp only[q1,q3]
lemma bl {x:ℂ} (h:(0:ℂ)^2=x^3+4*x^2+2*x) :
 aI x 0 h+aI x 0 h=0:=by
 have q1 : -aI x 0 h=aI x 0 h:=by
  rw[bn];exact aC rfl (by ring)
 nth_rw 2 [← q1]
 exact add_neg_cancel _
lemma dB {x y:ℂ} (h:y^2=x^3+4*x^2+2*x) (hy:y ≠ 0) :
 ((3*x^2+8*x+2)/(2*y))^2-4-2*x =(x^2-2)^2/(4*(x^3+4*x^2+2*x)):=by
 rw[← h];field_simp[hy];rw[h];ring
noncomputable def T0:a5.Point:=aI 0 0 (by norm_num)
lemma hO:(0:ℂ)^2=(-2+s2)^3+4*(-2+s2)^2+2*(-2+s2):=by
 linear_combination (-2+s2)*(-bZ)
lemma iw:(0:ℂ)^2=(-2-s2)^3+4*(-2-s2)^2+2*(-2-s2):=by
 linear_combination (-2-s2)*(-bZ)
noncomputable def Tp:a5.Point:=aI (-2+s2) 0 hO
noncomputable def Tm:a5.Point:=aI (-2-s2) 0 iw
lemma ee:T0 ≠ 0:=cv 0 0 _
lemma g9:T0+T0=0:=bl _
lemma iG:Tp+Tp=0:=bl _
lemma iH:Tm+Tm=0:=bl _
lemma iI:Tp+Tm=T0:=by
 have hne:(-2+s2:ℂ) ≠ -2-s2:=by
  intro hc;apply dM;linear_combination (1/2:ℂ)*hc
 obtain ⟨_,heq⟩:=bg hO iw hne;change aI (-2+s2) 0 hO+aI (-2-s2) 0 iw=aI 0 0 _;rw[heq]
 exact aC (by simp;ring) (by simp)
lemma bW {x:ℂ} (h:x^3+4*x^2+2*x=0) :
 x=0 ∨ x = -2+s2 ∨ x = -2-s2:=by
 have q1:x*(x-(-2+s2))*(x-(-2-s2))=0:=by
  linear_combination h-x*bZ
 rcases mZ.mp q1 with h1 | h3
 · rcases mZ.mp h1 with h0 | h2
   · exact Or.inl h0
   · exact Or.inr (Or.inl (sZ.mp h2))
 · exact Or.inr (Or.inr (sZ.mp h3))
lemma ff {x y:ℂ} (h:y^2=x^3+4*x^2+2*x) (hx:x ≠ 0) :
 ∃ h':(-2*y/x^2)^2=(2/x)^3+4*(2/x)^2+2*(2/x),aI x y h+T0=aI (2/x) (-2*y/x^2) h':=by
 have h0:(0:ℂ)^2=0^3+4*0^2+2*0:=by norm_num
 obtain ⟨h₃,heq⟩:=bg h h0 hx
 have q1:((y-0)/(x-0))^2-4-x-0=2/x:=by
  simp only[sub_zero];field_simp[hx];rw[h];ring
 have q3:((y-0)/(x-0))*(x-(((y-0)/(x-0))^2-4-x-0))-y = -2*y/x^2:=by
  rw[q1];field_simp[hx];ring
 refine ⟨by rw[← q1,← q3];exact h₃,?_⟩
 change aI x y h+aI 0 0 h0=_;rw[heq];exact aC q1 q3
noncomputable def aE (x:ℂ):ℂ := -(x^2+4*x+2)/(2*x)
noncomputable def aT (x y:ℂ):ℂ := -y*(x^2-2)/(2*w*x^2)
lemma bw {x y:ℂ} (h:y^2=x^3+4*x^2+2*x) (hx:x ≠ 0) :
 (aT x y)^2=(aE x)^3+4*(aE x)^2+2*aE x:=by
 unfold aE aT;have hw:=bP;field_simp[hx,hw];rw[i8,h];ring
noncomputable def ar:a5.Point → a5.Point
 | 0=>0
 | .some x y h =>
  if hx:x=0 then 0
  else aI (aE x) (aT x y) (bw ((ai x y).mp h) hx)
lemma bH:ar 0=0:=rfl
lemma bC:ar T0=0:=by simp[ar,T0,aI]
lemma aq {x y:ℂ} (h:y^2=x^3+4*x^2+2*x) (hx:x ≠ 0) :
 ar (aI x y h)=aI (aE x) (aT x y) (bw h hx):=by
 simp[ar,aI,hx]
lemma gB (P:a5.Point):ar (-P) = -ar P:=by
 rcases P with _ | @⟨x,y,h⟩
 · change ar (-0) = -ar 0;simp[bH]
 · have heq:=(ai x y).mp h;change ar (-aI x y heq) = -ar (aI x y heq)
   by_cases hx:x=0
   · subst hx;have hy:y=0:=(wZ (by norm_num:2 ≠ 0)).mp (by simpa using heq);subst hy
     have hT:aI 0 0 heq=T0:=aC rfl rfl;rw[hT,bC,gZ]
     have : -T0=T0:=by unfold T0;rw[bn];exact aC rfl (by ring)
     rw[this,bC]
   · rw[bn,aq _ hx,aq _ hx,bn];exact aC rfl (by unfold aT;ring)
lemma de (P:a5.Point):ar (P+T0)=ar P:=by
 rcases P with _ | @⟨x,y,h⟩
 · change ar (0+T0)=ar 0;rw[zA,bC,bH]
 · have heq:=(ai x y).mp h;change ar (aI x y heq+T0)=ar (aI x y heq)
   by_cases hx:x=0
   · subst hx;have hy:y=0:=(wZ (by norm_num:2 ≠ 0)).mp (by simpa using heq);subst hy
     change ar (T0+T0)=ar T0;rw[g9,bH,bC]
   · obtain ⟨h',hadd⟩:=ff heq hx;have q1:(2:ℂ)/x ≠ 0:=d0 (by norm_num) hx
     rw[hadd,aq h' q1,aq heq hx]
     refine aC ?_ ?_
     · unfold aE;field_simp[hx];ring
     · unfold aT;have hw:=bP;field_simp[hx,hw];ring
lemma fq (P:a5.Point):ar (P+P)=ar P+ar P:=by
 rcases P with _ | @⟨x,y,h⟩
 · change ar (0+0)=ar 0+ar 0;simp[bH]
 · have heq:=(ai x y).mp h;change ar (aI x y heq+aI x y heq)=ar (aI x y heq)+ar (aI x y heq)
   by_cases hy:y=0
   · subst hy;rw[bl heq,bH]
     by_cases hx:x=0
     · subst hx;change 0=ar T0+ar T0;simp[bC]
     · rw[aq heq hx]
       have hdy:aT x 0=0:=by simp[aT]
       have hd:(0:ℂ)^2=(aE x)^3+4*(aE x)^2+2*aE x:=by
        rw[← hdy];exact bw heq hx
       rw[aC rfl hdy (h₂:=hd),bl]
   · have hx:x ≠ 0:=by
      intro hc;subst hc;apply hy;exact (wZ (by norm_num:2 ≠ 0)).mp (by simpa using heq)
     obtain ⟨h₃,qc⟩:=bv heq hy;rw[qc,aq heq hx];set L:=(3*x^2+8*x+2)/(2*y);set x₃:=L^2-4-2*x
     set y₃:=L*(x-x₃)-y;have qd:y^2 ≠ 0:=w0 2 hy
     have q1:x₃=(x^2-2)^2/(4*y^2):=by
      show L^2-4-2*x=_
      rw[dB heq hy,← heq]
     by_cases hx2:x^2-2=0
     · have hx₃0:x₃=0:=by rw[q1,hx2];simp
       have q7:y₃=0:=(wZ (by norm_num:2 ≠ 0)).mp
        (by have:=h₃;rw[hx₃0] at this;simpa using this)
       rw[aC hx₃0 q7 (h₂:=by norm_num),show aI 0 0 _=T0 from rfl,bC]
       have q8:aT x y=0:=by unfold aT;rw[hx2];simp
       have hd:(0:ℂ)^2=(aE x)^3+4*(aE x)^2+2*aE x:=by
        rw[← q8];exact bw heq hx
       rw[aC rfl q8 (h₂:=hd),bl]
     · have q5:x₃ ≠ 0:=by
        rw[q1];exact d0 (w0 2 hx2) (m0 (by norm_num) qd)
       have q6:aT x y ≠ 0:=by
        unfold aT
        exact d0 (m0 (g0.mpr hy) hx2)
         (m0 (m0 (by norm_num) bP) (w0 2 hx))
       rw[aq h₃ q5];obtain ⟨_,qb⟩:=bv (bw heq hx) q6;rw[qb];have hw:=bP
       set M:=(3*(aE x)^2+8*aE x+2)/(2*aT x y)
       have q4:aE x₃=M^2-4-2*aE x:=by
        have qa:M^2-4-2*aE x =((aE x)^2-2)^2/(4*(aT x y)^2):=by
         rw[dB (bw heq hx) q6,← bw heq hx]
        rw[qa];unfold aE aT;rw[q1];field_simp[hx,hy,hx2,hw];ring_nf
        simp only[i8,heq,show y^4=(x^3+4*x^2+2*x)^2 from by rw[← heq];ring];ring
       refine aC q4 ?_
       show aT x₃ y₃=M*(aE x-(M^2-4-2*aE x))-aT x y
       rw[← q4]
       have q3:y₃=(x^6+8*x^5+10*x^4-20*x^2-32*x-8) /(8*y^3):=by
        show L*(x-x₃)-y=_
        rw[q1];dsimp only[L];field_simp[hy];ring_nf
        simp only[heq,show y^4=(x^3+4*x^2+2*x)^2 from by rw[← heq];ring];ring
       have q9:M = -w*(3*x^4+8*x^3+4*x^2+16*x+12) /(4*y*(x^2-2)):=by
        dsimp only[M];unfold aE aT;field_simp[hx,hy,hx2,hw];ring
       rw[q9];unfold aT aE;rw[q1,q3];field_simp[hx,hy,hx2,hw];ring_nf
       simp only[i8,heq,show y^4=(x^3+4*x^2+2*x)^2 from by rw[← heq];ring];ring
lemma fT {x₁ y₁ x₂ y₂:ℂ}
 (h₁:y₁^2=x₁^3+4*x₁^2+2*x₁)
 (h₂:y₂^2=x₂^3+4*x₂^2+2*x₂)
 (hx₁:x₁ ≠ 0) (hx₂:x₂ ≠ 0) (hne:x₁ ≠ x₂) (qf:x₁*x₂ ≠ 2) :
 ar (aI x₁ y₁ h₁+aI x₂ y₂ h₂) =ar (aI x₁ y₁ h₁)+ar (aI x₂ y₂ h₂):=by
 have q3:x₁-x₂ ≠ 0:=s0.mpr hne;have qn:x₁*x₂-2 ≠ 0:=s0.mpr qf
 have q7:aE x₁-aE x₂ = -(x₁-x₂)*(x₁*x₂-2)/(2*x₁*x₂):=by
  unfold aE;field_simp[hx₁,hx₂];ring
 have qc:aE x₁-aE x₂ ≠ 0:=by
  rw[q7]
  exact d0 (m0 (g0.mpr q3) qn)
   (m0 (m0 (by norm_num) hx₁) hx₂)
 have qi:aE x₁ ≠ aE x₂:=s0.mp qc;obtain ⟨h₃,hadd⟩:=bg h₁ h₂ hne;set L:=(y₁-y₂)/(x₁-x₂)
 set x₃:=L^2-4-x₁-x₂;set y₃:=L*(x₁-x₃)-y₁
 have q4:x₃ ≠ 0:=by
  intro hx₃0
  have qh:y₃=0:=(wZ (by norm_num:2 ≠ 0)).mp
   (by have:=h₃;rw[hx₃0] at this;simpa using this)
  have hT:aI x₁ y₁ h₁+aI x₂ y₂ h₂=T0:=by
   rw[hadd];exact aC hx₃0 qh
  have hQ:aI x₂ y₂ h₂ = -aI x₁ y₁ h₁+T0:=by
   rw[← hT];abel
  rw[bn] at hQ;obtain ⟨_,qq⟩:=ff (y := -y₁) (by linear_combination h₁) hx₁;rw[qq] at hQ
  apply qf;rw[(cr hQ).1];field_simp[hx₁]
 rw[hadd,aq h₃ q4,aq h₁ hx₁,aq h₂ hx₂];obtain ⟨_,qm⟩:=bg (bw h₁ hx₁) (bw h₂ hx₂) qi;rw[qm]
 have hw:=bP;set q:=x₁*x₂*(x₁+x₂)+8*x₁*x₂+2*(x₁+x₂)-2*y₁*y₂
 have q5:x₃*(x₁-x₂)^2=q:=by
  dsimp only[x₃,L,q];field_simp[q3];linear_combination h₁+h₂
 have qg:q ≠ 0:=by rw[← q5];exact m0 q4 (w0 2 q3)
 have q1:x₃=q/(x₁-x₂)^2:=by rw[← q5];field_simp[q3]
 set M:=(aT x₁ y₁-aT x₂ y₂)/(aE x₁-aE x₂)
 have ql:M=(y₁*x₂^2*(x₁^2-2)-y₂*x₁^2*(x₂^2-2)) /(w*x₁*x₂*(x₁-x₂)*(x₁*x₂-2)):=by
  dsimp only[M];rw[q7];unfold aT;field_simp[hx₁,hx₂,q3,qn,hw];ring
 set g₁:=x₁^3+4*x₁^2+2*x₁;set g₂:=x₂^3+4*x₂^2+2*x₂;set p:=x₁*x₂*(x₁+x₂)+8*x₁*x₂+2*(x₁+x₂)
 have qj:q=p-2*y₁*y₂:=rfl
 have qk:q^2=p^2+4*g₁*g₂-4*p*y₁*y₂:=by
  rw[qj]
  calc (p-2*y₁*y₂)^2=p^2+4*y₁^2*y₂^2-4*p*y₁*y₂:=by ring
    _=p^2+4*g₁*g₂-4*p*y₁*y₂:=by rw[h₁,h₂]
 have q8:aE x₃=M^2-4-aE x₁-aE x₂:=by
  have qr:M^2=(g₁*x₂^4*(x₁^2-2)^2+g₂*x₁^4*(x₂^2-2)^2 - 2*x₁^2*x₂^2*(x₁^2-2)*(x₂^2-2)*y₁*y₂) /
   (-2*x₁^2*x₂^2*(x₁-x₂)^2*(x₁*x₂-2)^2):=by
   rw[ql,div_pow];congr 1
   · calc (y₁*x₂^2*(x₁^2-2)-y₂*x₁^2*(x₂^2-2))^2
      = y₁^2*x₂^4*(x₁^2-2)^2+y₂^2*x₁^4*(x₂^2-2)^2 - 2*x₁^2*x₂^2*(x₁^2-2)*(x₂^2-2)*y₁*y₂:=by ring
      _=_:=by rw[h₁,h₂]
   · calc (w*x₁*x₂*(x₁-x₂)*(x₁*x₂-2))^2
      = w^2*x₁^2*x₂^2*(x₁-x₂)^2*(x₁*x₂-2)^2:=by ring
      _=_:=by rw[i8]
  rw[qr];unfold aE;rw[q1];field_simp[hx₁,hx₂,q3,qn,qg];simp only[qj];dsimp only[p];ring_nf
  simp only[h₁,h₂];dsimp only[g₁,g₂];ring
 refine aC q8 ?_
 show aT x₃ y₃=M*(aE x₁-(M^2-4-aE x₁-aE x₂))-aT x₁ y₁
 rw[← q8,ql]
 have qd:y₃=((y₁-y₂)*(x₁*(x₁-x₂)^2-q)-y₁*(x₁-x₂)^3) /(x₁-x₂)^3:=by
  show L*(x₁-x₃)-y₁=_;dsimp only[L];rw[q1];field_simp[q3]
 unfold aT aE;rw[q1,qd];field_simp[hx₁,hx₂,q3,qn,hw,qg]
 have q6 :
  -(x₁^2*x₂*((y₁-y₂)*(x₁*(x₁-x₂)^2-q)-y₁*(x₁-x₂)^3) *(q^2-(x₁-x₂)^4*2)*(x₁*x₂-2)) -
   q*((y₁*x₂^2*(x₁^2-2)-y₂*x₁^2*(x₂^2-2)) *(-((x₁-x₂)^2*q*(x₁*(x₁+4)+2)) -
     -(x₁*(q*(q+(x₁-x₂)^2*4)+(x₁-x₂)^4*2))) -
    -(y₁*x₂*(x₁-x₂)^3*q*(x₁^2-2)*(x₁*x₂-2)))=0:=by
  have qo:∀ (u₁ u₂:ℂ),let qv:=p-2*y₁*y₂
   let q2:=p^2+4*u₁*u₂-4*p*y₁*y₂;let a0:=x₁*(x₁-x₂)^2-p-(x₁-x₂)^3;let b0 := -(x₁*(x₁-x₂)^2-p)
   let p0:=p^2+4*u₁*u₂-2*(x₁-x₂)^4;let aL:=(a0-2*u₂)*p0-4*p*(b0+2*u₁)*u₂
   let bL:=(b0+2*u₁)*p0-4*p*(a0-2*u₂)*u₁
   let qe := -(x₁^2+4*x₁+2)*p*(x₁-x₂)^2 +(p^2+4*u₁*u₂+4*p*(x₁-x₂)^2+2*(x₁-x₂)^4)*x₁
   let q9:=2*(x₁^2+4*x₁+2)*(x₁-x₂)^2-(4*p+8*(x₁-x₂)^2)*x₁;let jv:=(x₁^2-2)*x₂*(x₁-x₂)^3*(x₁*x₂-2)
   let qb:=x₂^2*(x₁^2-2);let qa:=x₁^2*(x₂^2-2)
   let aR:=p*(qb*qe-qa*q9*u₂)-2*(-qa*qe+qb*q9*u₁)*u₂ +jv*(p^2+4*u₁*u₂)
   let bR:=p*(-qa*qe+qb*q9*u₁)-2*(qb*qe-qa*q9*u₂)*u₁ - 4*p*jv*u₁
   u₁=y₁^2 → u₂=y₂^2 →
   -(x₁^2*x₂*((y₁-y₂)*(x₁*(x₁-x₂)^2-qv)-y₁*(x₁-x₂)^3) *(q2-(x₁-x₂)^4*2)*(x₁*x₂-2)) -
    qv*((y₁*x₂^2*(x₁^2-2)-y₂*x₁^2*(x₂^2-2)) *(-((x₁-x₂)^2*qv*(x₁*(x₁+4)+2)) -
      -(x₁*(q2+qv*((x₁-x₂)^2*4)+(x₁-x₂)^4*2))) -
     -(y₁*x₂*(x₁-x₂)^3*qv*(x₁^2-2)*(x₁*x₂-2))) =
   (-(x₁^2*x₂*(x₁*x₂-2))*aL-aR)*y₁ +
   (-(x₁^2*x₂*(x₁*x₂-2))*bL-bR)*y₂:=by
   intro u₁ u₂;dsimp only;intro hu₁ hu₂;rw[hu₁,hu₂];ring
  have hs:=qo g₁ g₂ h₁.symm h₂.symm
  have qp:q*(q+(x₁-x₂)^2*4)=q^2+q*((x₁-x₂)^2*4):=by ring
  rw[qp,qk,qj,hs];dsimp only[p,g₁,g₂];ring
 linear_combination q6
noncomputable def a9:AE a5.Point where
 toFun:=ar
 map_zero':=bH
 map_add' P Q:=by
  rcases P with _ | @⟨x₁,y₁,h₁'⟩
  · change ar (0+Q)=ar 0+ar Q;simp[bH]
  rcases Q with _ | @⟨x₂,y₂,h₂'⟩
  · change ar (_+0)=ar _+ar 0;simp[bH]
  have h₁:=(ai x₁ y₁).mp h₁';have h₂:=(ai x₂ y₂).mp h₂';set P₁:=aI x₁ y₁ h₁;set P₂:=aI x₂ y₂ h₂
  change ar (P₁+P₂)=ar P₁+ar P₂
  by_cases hx₁:x₁=0
  · subst hx₁;have hy₁:y₁=0:=(wZ (by norm_num:2 ≠ 0)).mp (by simpa using h₁);subst hy₁
    have hP₁:P₁=T0:=aC rfl rfl;rw[hP₁,aC0,de,bC,zA]
  by_cases hx₂:x₂=0
  · subst hx₂;have hy₂:y₂=0:=(wZ (by norm_num:2 ≠ 0)).mp (by simpa using h₂);subst hy₂
    have hP₂:P₂=T0:=aC rfl rfl;rw[hP₂,de,bC,aZ]
  by_cases hne:x₁=x₂
  · subst hne;have hy_eq:y₁=y₂ ∨ y₁ = -y₂:=qE.mp (h₁.trans h₂.symm);rcases hy_eq with rfl | rfl
    · exact fq P₁
    · have hP₂:P₂ = -P₁:=by
       dsimp only[P₁,P₂];rw[bn];exact aC rfl (by ring)
      rw[hP₂,add_neg_cancel,gB,add_neg_cancel,bH]
  by_cases hprod:x₁*x₂=2
  · obtain ⟨h',hT⟩:=ff h₁ hx₁
    have hx₂_eq:x₂=2/x₁:=by field_simp[hx₁];linear_combination hprod
    have hy₂_sq:y₂^2=(-2*y₁/x₁^2)^2:=by rw[h₂,hx₂_eq,h']
    rcases qE.mp hy₂_sq with hy₂ | hy₂
    · have hP₂:P₂=P₁+T0:=by rw[hT];exact aC hx₂_eq hy₂
      rw[hP₂,← aA,de,de,fq]
    · have hP₂:P₂ = -P₁+T0:=by
       have hTneg : -T0=T0:=(neg_eq_iff_add_eq_zero.mpr g9)
       have : -(P₁+T0) = -P₁+T0:=by rw[neg_add,hTneg]
       rw[← this,hT,bn];exact aC hx₂_eq hy₂
      rw[hP₂,← aA,add_neg_cancel,zA,bC,de,gB,add_neg_cancel]
  exact fT h₁ h₂ hx₁ hx₂ hne hprod
lemma dP:a9*a9 = -(2:AE a5.Point):=by
 ext P
 change ar (ar P) = -(P+P);rcases P with _ | @⟨x,y,h'⟩
 · change ar (ar 0) = -(0+0);simp[bH]
 have h:=(ai x y).mp h';change ar (ar (aI x y h)) = -(aI x y h+aI x y h)
 by_cases hy:y=0
 · subst hy;rw[bl h,gZ];rcases bW (by simpa using h.symm) with rfl | rfl | rfl
   · change ar (ar T0)=0;simp[bC,bH]
   · have hx:(-2+s2:ℂ) ≠ 0:=by
      intro hc;have:s2^2=4:=by
       have:s2=2:=by linear_combination hc
       rw[this];norm_num
      rw[bZ] at this;norm_num at this
     rw[aq h hx]
     have hdx:aE (-2+s2)=0:=by
      unfold aE;rw[dZ];left;linear_combination -bZ
     have hd0:(0:ℂ)^2=(0:ℂ)^3+4*0^2+2*0:=by norm_num
     rw[aC hdx (by simp[aT]) (h₂:=hd0)];exact bC
   · have hx:(-2-s2:ℂ) ≠ 0:=by
      intro hc;have:s2^2=4:=by
       have:s2 = -2:=by linear_combination -hc
       rw[this];norm_num
      rw[bZ] at this;norm_num at this
     rw[aq h hx]
     have hdx:aE (-2-s2)=0:=by
      unfold aE;rw[dZ];left;linear_combination -bZ
     have hd0:(0:ℂ)^2=(0:ℂ)^3+4*0^2+2*0:=by norm_num
     rw[aC hdx (by simp[aT]) (h₂:=hd0)];exact bC
 have hx:x ≠ 0:=by
  intro hc;subst hc;apply hy;exact (wZ (by norm_num:2 ≠ 0)).mp (by simpa using h)
 have q3:aE x ≠ 0:=by
  unfold aE;intro hc
  have q1:x^2+4*x+2=0:=by
   have:=(dZ.mp hc).resolve_right (m0 (by norm_num) hx);linear_combination -this
  apply hy;apply (wZ (by norm_num:2 ≠ 0)).mp;rw[h];linear_combination x*q1
 rw[aq h hx,aq (bw h hx) q3];obtain ⟨h₃,q8⟩:=bv h hy;rw[q8,bn];have hw:=bP
 have q1:x^2+4*x+2 ≠ 0:=by
  intro hc;apply q3;unfold aE;rw[hc];simp
 have q4:aE (aE x)=((3*x^2+8*x+2)/(2*y))^2-4-2*x:=by
  rw[dB h hy];unfold aE;field_simp[hx,q1];ring
 refine aC q4 ?_
 show aT (aE x) (aT x y) = -(((3*x^2+8*x+2)/(2*y)) *(x-(((3*x^2+8*x+2)/(2*y))^2-4-2*x))-y)
 rw[← q4]
 have q6:x*(x+4)+2 ≠ 0:=by intro hc;apply q1;linear_combination hc
 have q5:aE (aE x)=(x^2-2)^2/(4*x*(x^2+4*x+2)):=by
  unfold aE;field_simp[hx,q1];ring
 have q7:aT (aE x) (aT x y) = -y*(x^2-2)*((x^2+4*x+2)^2-8*x^2) /(8*x^2*(x^2+4*x+2)^2):=by
  unfold aT aE;field_simp[hx,hw,q1,q6];ring_nf;rw[i8];ring
 rw[q7,q5];field_simp[hx,hy,q1];rw[h];ring
lemma fW:a9 Tp=T0:=by
 have hx:(-2+s2:ℂ) ≠ 0:=by
  intro hc
  have hs:s2=2:=by linear_combination hc
  have:=bZ;rw[hs] at this;norm_num at this
 change ar (aI (-2+s2) 0 hO)=T0;rw[aq hO hx]
 have hdx:aE (-2+s2)=0:=by
  unfold aE;rw[dZ];left;linear_combination -bZ
 exact aC hdx (by simp[aT])
lemma f7 {α : Type*} (q3 q1 : α → Option (ℂ × ℂ)) {U:Set α}
 (h:∀ p ∈ U,(∃ V:Set (ℂ × ℂ),IsOpen V ∧ p ∈ q3 ⁻¹' (some '' V) ∧ q3 ⁻¹' (some '' V) ⊆ U) ∨
  (∃ V:Set (ℂ × ℂ),IsOpen V ∧ p ∈ q1 ⁻¹' (some '' V) ∧ q1 ⁻¹' (some '' V) ⊆ U)) :
 @IsOpen α (TopologicalSpace.generateFrom
  ({W | ∃ V,IsOpen V ∧ W=q3 ⁻¹' (some '' V)} ∪
   {W | ∃ V,IsOpen V ∧ W=q1 ⁻¹' (some '' V)})) U:=by
 let τ : TopologicalSpace α:=TopologicalSpace.generateFrom
  ({W | ∃ V,IsOpen V ∧ W=q3 ⁻¹' (some '' V)} ∪
   {W | ∃ V,IsOpen V ∧ W=q1 ⁻¹' (some '' V)})
 rw[@isOpen_iff_forall_mem_open α τ];intro p hp;rcases h p hp with ⟨V,hV,q5,q4⟩ | ⟨V,hV,q5,q4⟩
 · exact ⟨q3 ⁻¹' (some '' V),q4,oG (Or.inl ⟨V,hV,rfl⟩),q5⟩
 · exact ⟨q1 ⁻¹' (some '' V),q4,oG (Or.inr ⟨V,hV,rfl⟩),q5⟩
lemma cO {α β : Type*} (q1 q3 : α → Option (ℂ × ℂ))
 (q4 q5 : β → Option (ℂ × ℂ)) (f : α → β)
 (h:∀ p : α,(∀ q:ℂ × ℂ,q4 (f p)=some q → ∀ V,IsOpen V → q ∈ V →
   (∃ W,IsOpen W ∧ p ∈ q1 ⁻¹' (some '' W) ∧ q1 ⁻¹' (some '' W) ⊆ f ⁻¹' (q4 ⁻¹' (some '' V))) ∨
   (∃ W,IsOpen W ∧ p ∈ q3 ⁻¹' (some '' W) ∧ q3 ⁻¹' (some '' W) ⊆ f ⁻¹' (q4 ⁻¹' (some '' V)))) ∧
  (∀ q:ℂ × ℂ,q5 (f p)=some q → ∀ V,IsOpen V → q ∈ V →
   (∃ W,IsOpen W ∧ p ∈ q1 ⁻¹' (some '' W) ∧ q1 ⁻¹' (some '' W) ⊆ f ⁻¹' (q5 ⁻¹' (some '' V))) ∨
   (∃ W,IsOpen W ∧ p ∈ q3 ⁻¹' (some '' W) ∧ q3 ⁻¹' (some '' W) ⊆ f ⁻¹' (q5 ⁻¹' (some '' V))))) :
 @Continuous α β
  (TopologicalSpace.generateFrom
   ({U | ∃ V,IsOpen V ∧ U=q1 ⁻¹' (some '' V)} ∪
    {U | ∃ V,IsOpen V ∧ U=q3 ⁻¹' (some '' V)}))
  (TopologicalSpace.generateFrom
   ({U | ∃ V,IsOpen V ∧ U=q4 ⁻¹' (some '' V)} ∪
    {U | ∃ V,IsOpen V ∧ U=q5 ⁻¹' (some '' V)})) f:=by
 rw[continuous_generateFrom_iff];rintro _ (⟨V,hV,rfl⟩ | ⟨V,hV,rfl⟩)
 · refine f7 q1 q3 (fun p hp => ?_)
   rcases hp with ⟨q,hqV,q6⟩;exact (h p).1 q q6.symm V hV hqV
 · refine f7 q1 q3 (fun p hp => ?_)
   rcases hp with ⟨q,hqV,q6⟩;exact (h p).2 q q6.symm V hV hqV
lemma bF {f:ℂ × ℂ → ℂ × ℂ} {p:ℂ × ℂ} {V:Set (ℂ × ℂ)}
 (hf:ContinuousAt f p) (hV:IsOpen V) (q4:f p ∈ V) :
 ∃ W:Set (ℂ × ℂ),IsOpen W ∧ p ∈ W ∧ ∀ z ∈ W,f z ∈ V:=by
 obtain ⟨W,q1,hW,q3⟩:=mem_nhds_iff.mp (hf.preimage_mem_nhds (hV.mem_nhds q4))
 exact ⟨W,hW,q3,fun z hz=>q1 hz⟩
lemma ga {x y t z:ℂ} (h:y^2=x^3+4*x^2+2*x)
 (hy:y ≠ 0) (ht:x/y=t) (hz:y⁻¹ = z) :
 z=t^3+4*t^2*z+2*t*z^2 ∧ x=t/z ∧ y=z⁻¹ ∧ z ≠ 0:=by
 have q1:z ≠ 0:=by rw[← hz];exact iN hy
 have q3:y=z⁻¹:=by rw[← hz,inv_inv]
 have q4:x=t/z:=by rw[← ht,← hz];field_simp[hy]
 refine ⟨?_,q4,q3,q1⟩
 rw[← ht,← hz];field_simp[hy];linear_combination h
lemma gb:Continuous (a9:a5.Point → a5.Point):=by
 refine cO (ellipticChartAffine a5) (ellipticChartInf a5)
  (ellipticChartAffine a5) (ellipticChartInf a5) ar (fun P => ?_)
 rcases P with _ | @⟨x₀,y₀,h₀'⟩
 · refine ⟨fun q hq=>(by change (none:Option (ℂ × ℂ))=some q at hq;cases hq),?_⟩
   intro q hq V hV hqV;have qD:(0,0)=q:=Option.some.inj hq;subst qD;right
   let F:ℂ × ℂ → ℂ × ℂ:=fun p =>
    let t:=p.1;let z:=p.2
    (w*t*(t^2+4*t*z+2*z^2)/(t^2-2*z^2),-2*w*z*t^2/(t^2-2*z^2))
   have qH:=Metric.isOpen_iff.mp hV (0,0) hqV;rcases qH with ⟨ε,hε,hball⟩
   let δ : ℝ:=min (1/16) (ε / (16*(‖w‖ + 1)))
   have hδ : 0 < δ:=by positivity
   refine ⟨Metric.ball (0,0) δ,Metric.isOpen_ball,by simp[ellipticChartInf,hδ],?_⟩
   rintro Q ⟨⟨t,z⟩,htz,hQ⟩
   have q3 : ‖t‖ < δ ∧ ‖z‖ < δ:=by
    have hd:dist (t,z) (0,0) < δ:=htz;rw[Prod.dist_eq,max_lt_iff] at hd;simpa using hd
   have ht1 : ‖t‖ < 1/16:=lt_of_lt_of_le q3.1 (min_le_left _ _)
   have qN : ‖z‖ < 1/16:=lt_of_lt_of_le q3.2 (min_le_left _ _)
   have htε : ‖t‖ < ε / (16*(‖w‖ + 1)):=lt_of_lt_of_le q3.1 (min_le_right _ _)
   have hzε : ‖z‖ < ε / (16*(‖w‖ + 1)):=lt_of_lt_of_le q3.2 (min_le_right _ _)
   rcases Q with _ | @⟨x,y,h'⟩
   · exact ⟨(0,0),hqV,rfl⟩
   simp only[ellipticChartInf] at hQ
   by_cases hy:y=0
   · simp[hy] at hQ
   simp only[hy,↓reduceIte,Option.some.injEq,pI] at hQ;have heq:=(ai x y).mp h'
   obtain ⟨qw,qt,qA,qi⟩:=ga heq hy hQ.1.symm hQ.2.symm
   have qx:t ≠ 0:=by
    intro ht0;apply qi;rw[qw,ht0];ring
   have qB : ‖z‖ ≤ 2 * ‖t‖ ^ 3:=by
    have h1 : ‖z‖ ≤ ‖t‖ ^ 3+4 * ‖t‖ ^ 2 * ‖z‖ + 2 * ‖t‖ * ‖z‖ ^ 2:=by
     calc ‖z‖ = ‖t^3+4*t^2*z+2*t*z^2‖:=by rw[← qw]
       _ ≤ ‖t^3+4*t^2*z‖ + ‖2*t*z^2‖:=norm_add_le _ _
       _ ≤ ‖t^3‖ + ‖4*t^2*z‖ + ‖2*t*z^2‖:=by
        gcongr;exact norm_add_le _ _
       _ = ‖t‖ ^ 3+4 * ‖t‖ ^ 2 * ‖z‖ + 2 * ‖t‖ * ‖z‖ ^ 2:=by
        simp[norm_pow]
    have h2:4 * ‖t‖ ^ 2+2 * ‖t‖ * ‖z‖ ≤ 1/2:=by nlinarith[nN t,nN z]
    nlinarith[nN z]
   have qf:2 < ‖x‖:=by
    have qp:0 < ‖t‖:=nP.mpr qx;have qm:0 < ‖z‖:=nP.mpr qi;rw[qt,norm_div,lt_div_iff₀ qm]
    have qG:4 * ‖t‖ ^ 2 < 1:=by nlinarith
    have:4 * ‖t‖ ^ 3 < ‖t‖:=by nlinarith[mul_lt_mul_of_pos_right qG qp]
    linarith
   have qc:x ≠ 0:=by intro hc;simp[hc] at qf;linarith
   have q1:x^2-2 ≠ 0:=by
    intro hc
    have : ‖x‖ ^ 2=2:=by
     rw[← norm_pow,sZ.mp hc];norm_num
    nlinarith
   have qa:aT x y ≠ 0:=by
    unfold aT
    exact d0 (m0 (g0.mpr hy) q1)
     (m0 (m0 (by norm_num) bP) (w0 2 qc))
   change ellipticChartInf a5 (ar (aI x y heq)) ∈ some '' V;rw[aq heq qc]
   simp only[ellipticChartInf,aI,qa,↓reduceIte]
   refine ⟨(aE x/aT x y,(aT x y)⁻¹),hball ?_,rfl⟩
   rw[mK,Prod.dist_eq,max_lt_iff];simp only[dR0]
   have qz : ‖x⁻¹‖ < 1/2:=by
    rw[norm_inv,inv_lt_comm₀ (by positivity) (by norm_num)];norm_num;exact qf
   have qy:1/2 ≤ ‖1-2*(x⁻¹)^2‖:=by
    have h1 : ‖(1:ℂ)‖ - ‖2*(x⁻¹)^2‖ ≤ ‖1-2*(x⁻¹)^2‖:=norm_sub_norm_le _ _
    simp only[norm_one,norm_mul,norm_pow,Complex.norm_ofNat] at h1;nlinarith[nN x⁻¹]
   have q8:0 < ‖1-2*(x⁻¹)^2‖:=by linarith
   have qh : ‖1+4*x⁻¹ + 2*(x⁻¹)^2‖ ≤ 4:=by
    calc ‖1+4*x⁻¹ + 2*(x⁻¹)^2‖
            ≤ ‖1+4*x⁻¹‖ + ‖2*(x⁻¹)^2‖:=norm_add_le _ _
      _ ≤ ‖(1:ℂ)‖ + ‖4*x⁻¹‖ + ‖2*(x⁻¹)^2‖:=by gcongr;exact norm_add_le _ _
      _ ≤ 4:=by
       simp only[norm_one,norm_mul,norm_pow,Complex.norm_ofNat];nlinarith[nN x⁻¹]
   constructor
   · have h1:aE x/aT x y =w*t*(1+4*x⁻¹ + 2*(x⁻¹)^2)/(1-2*(x⁻¹)^2):=by
      unfold aE aT;rw[hQ.1];have hw:=bP;field_simp[qc,hy,q1,hw]
     rw[h1,norm_div,norm_mul,norm_mul,div_lt_iff₀ q8]
     have h2 : ‖w‖ * ‖t‖ * ‖1+4*x⁻¹ + 2*(x⁻¹)^2‖ ≤ 4*(‖w‖ + 1) * ‖t‖:=by
      have:=mul_le_mul_of_nonneg_left qh (mul_nonneg (nN w) (nN t));nlinarith[nN w,nN t]
     have h3:4*(‖w‖ + 1) * ‖t‖ < ε / 4:=by
      have ql:0 < 16*(‖w‖ + 1):=by positivity
      have:=(lt_div_iff₀ ql).mp htε;linarith
     nlinarith
   · have h1:(aT x y)⁻¹ = -2*w*z/(1-2*(x⁻¹)^2):=by
      unfold aT;rw[hQ.2];have hw:=bP;field_simp[qc,hy,q1,hw]
     rw[h1,norm_div,norm_mul,norm_mul,norm_neg,Complex.norm_ofNat,div_lt_iff₀ q8]
     have h3:2*(‖w‖ + 1) * ‖z‖ < ε / 4:=by
      have ql:0 < 16*(‖w‖ + 1):=by positivity
      have:=(lt_div_iff₀ ql).mp hzε;linarith
     nlinarith[nN w,nN z]
 · have qk:=(ai x₀ y₀).mp h₀'
   by_cases hx₀:x₀=0
   · subst hx₀;have qu:y₀=0:=(wZ (by norm_num:2 ≠ 0)).mp (by simpa using qk);subst qu
     have hT:WeierstrassCurve.Affine.Point.some 0 0 h₀'=T0:=rfl;rw[hT]
     refine ⟨fun q hq=>by simp[bC,ellipticChartAffine] at hq,?_⟩
     intro q hq V hV hqV;simp[bC,ellipticChartInf] at hq;subst hq;left
     let G:ℂ × ℂ → ℂ × ℂ:=fun p =>
      (w*p.2/(p.1^2-2),-2*w*p.1*p.2/((p.1^2+4*p.1+2)*(p.1^2-2)))
     have qF:G (0,0)=(0,0):=by simp[G]
     have qq:ContinuousAt G (0,0):=by
      have qC:((0:ℂ)^2-2) ≠ 0:=by norm_num
      have qK:(((0:ℂ)^2+4*0+2)*((0:ℂ)^2-2)) ≠ 0:=by norm_num
      refine ContinuousAt.prodMk ?_ ?_
      · fun_prop (disch:=assumption)
      · fun_prop (disch:=assumption)
     obtain ⟨qd,q7,qo,qj⟩:=bF qq hV (by rw[qF];exact hqV);let W:=qd ∩ Metric.ball (0,0) (1/4)
     refine ⟨W,q7.inter Metric.isOpen_ball,⟨(0,0),⟨qo,by simp⟩,rfl⟩,?_⟩
     rintro Q ⟨⟨x₂,y₂⟩,⟨hxyW₁,hxyB⟩,hQ⟩;rcases Q with _ | @⟨x₃,y₃,h'⟩
     · simp[ellipticChartAffine] at hQ
     simp only[ellipticChartAffine,Option.some.injEq,pI] at hQ
     rcases hQ with ⟨h1,h2⟩;subst h1;subst h2;have heq:=(ai x₂ y₂).mp h'
     change ellipticChartInf a5 (ar (aI x₂ y₂ heq)) ∈ some '' V
     by_cases qs:x₂=0
     · subst qs;have qL:y₂=0:=(wZ (by norm_num:2 ≠ 0)).mp (by simpa using heq);subst qL
       have qI:aI 0 0 heq=T0:=aC rfl rfl;exact ⟨(0,0),hqV,by rw[qI,bC];rfl⟩
     have hxb : ‖x₂‖ < 1/4:=by
      have hd:dist (x₂,y₂) (0,0) < 1/4:=hxyB;rw[Prod.dist_eq,max_lt_iff] at hd;simpa using hd.1
     have q1:x₂^2-2 ≠ 0:=by
      intro hc
      have : ‖x₂‖ ^ 2=2:=by rw[← norm_pow,sZ.mp hc];norm_num
      nlinarith[nN x₂]
     have qg:x₂^2+4*x₂+2 ≠ 0:=by
      intro hc
      have h1 : ‖(2:ℂ)‖ ≤ ‖x₂^2+4*x₂‖:=by
       have:(2:ℂ) = -(x₂^2+4*x₂):=by linear_combination hc
       rw[this,norm_neg]
      have h2 : ‖x₂^2+4*x₂‖ ≤ ‖x₂‖ ^ 2+4 * ‖x₂‖:=by
       calc ‖x₂^2+4*x₂‖ ≤ ‖x₂^2‖ + ‖4*x₂‖:=norm_add_le _ _
         _ = ‖x₂‖ ^ 2+4 * ‖x₂‖:=by simp[norm_pow]
      simp only[Complex.norm_ofNat] at h1;nlinarith[nN x₂]
     have q9:y₂ ≠ 0:=by
      intro hy0;apply m0 qs qg;linear_combination -heq+y₂*hy0
     have qa:aT x₂ y₂ ≠ 0:=by
      unfold aT
      exact d0 (m0 (g0.mpr q9) q1)
       (m0 (m0 (by norm_num) bP) (w0 2 qs))
     rw[aq heq qs];simp only[ellipticChartInf,aI,qa,↓reduceIte]
     have qJ:(aE x₂/aT x₂ y₂,(aT x₂ y₂)⁻¹)=G (x₂,y₂):=by
      have hw:=bP
      ext1
      · dsimp only[G];unfold aE aT;field_simp[qs,q9,q1,hw];rw[heq];ring
      · dsimp only[G];unfold aT
        have qr:x₂*(x₂+4)+2 ≠ 0:=by intro hc;apply qg;linear_combination hc
        field_simp[qs,q9,q1,qg,qr,hw];rw[heq];ring
     rw[qJ];exact ⟨G (x₂,y₂),qj (x₂,y₂) hxyW₁,rfl⟩
   · have hP:ar (.some x₀ y₀ h₀') =aI (aE x₀) (aT x₀ y₀) (bw qk hx₀):=aq qk hx₀
     have q6:ContinuousAt (fun p:ℂ × ℂ => (aE p.1,aT p.1 p.2)) (x₀,y₀):=by
      unfold aE aT;have qC:2*x₀ ≠ 0:=m0 (by norm_num) hx₀
      have qK:2*w*x₀^2 ≠ 0 :=m0 (m0 (by norm_num) bP) (w0 2 hx₀)
      refine ContinuousAt.prodMk ?_ ?_
      · fun_prop (disch:=assumption)
      · fun_prop (disch:=assumption)
     constructor
     · intro q hq V hV hqV;rw[hP] at hq;simp only[ellipticChartAffine,aI,Option.some.injEq] at hq
       subst hq;left;obtain ⟨qd,q7,qb,q5⟩:=bF q6 hV hqV
       refine ⟨qd ∩ {p | p.1 ≠ 0},q7.inter (oN.preimage continuous_fst),⟨(x₀,y₀),⟨qb,hx₀⟩,rfl⟩,?_⟩
       rintro Q ⟨⟨x₁,y₁⟩,⟨hW,hx⟩,hQ⟩;rcases Q with _ | @⟨x',y',h'⟩
       · simp[ellipticChartAffine] at hQ
       simp only[ellipticChartAffine,Option.some.injEq,pI] at hQ
       rcases hQ with ⟨h1,h2⟩;subst h1;subst h2;have heq:=(ai x₁ y₁).mp h'
       change ellipticChartAffine a5 (ar (aI x₁ y₁ heq)) ∈ some '' V;rw[aq heq hx]
       exact ⟨(aE x₁,aT x₁ y₁),q5 (x₁,y₁) hW,rfl⟩
     · intro q hq V hV hqV;rw[hP] at hq;simp only[ellipticChartInf,aI] at hq
       by_cases q4:aT x₀ y₀=0
       · simp[q4] at hq
       simp only[q4,↓reduceIte,Option.some.injEq] at hq;subst hq;left
       let H:ℂ × ℂ → ℂ × ℂ:=fun p=>(aE p.1/aT p.1 p.2,(aT p.1 p.2)⁻¹)
       have qn:ContinuousAt H (x₀,y₀):=by
        refine ContinuousAt.prodMk ?_ ?_
        · exact q6.fst.div q6.snd q4
        · exact q6.snd.inv₀ q4
       obtain ⟨qd,q7,qb,q5⟩:=bF qn hV hqV
       have qe:IsOpen {p:ℂ × ℂ | p.1 ≠ 0 ∧ -p.2*(p.1^2-2) ≠ 0} :=
        (oN.preimage continuous_fst).inter (oN.preimage (by fun_prop))
       refine ⟨qd ∩ {p | p.1 ≠ 0 ∧ -p.2*(p.1^2-2) ≠ 0},q7.inter qe,
        ⟨(x₀,y₀),⟨qb,hx₀,fun hc=>q4 (by unfold aT;rw[hc,zero_div])⟩,rfl⟩,?_⟩
       rintro Q ⟨⟨x₁,y₁⟩,⟨hW,hx,hnum_dy⟩,hQ⟩;rcases Q with _ | @⟨x',y',h'⟩
       · simp[ellipticChartAffine] at hQ
       simp only[ellipticChartAffine,Option.some.injEq,pI] at hQ
       rcases hQ with ⟨h1,h2⟩;subst h1;subst h2
       have hdy:aT x₁ y₁ ≠ 0:=d0 hnum_dy
        (m0 (m0 (by norm_num) bP) (w0 2 hx))
       have heq:=(ai x₁ y₁).mp h';change ellipticChartInf a5 (ar (aI x₁ y₁ heq)) ∈ some '' V
       rw[aq heq hx];simp only[ellipticChartInf,aI,hdy,↓reduceIte]
       exact ⟨H (x₁,y₁),q5 (x₁,y₁) hW,rfl⟩
lemma fX:IsAlgebraicEnd a5 a9:=by
 refine ⟨gb,Or.inr ?_⟩
 refine ⟨⟨-(X^2+C 4*X+C 2),0,C 2*X⟩,⟨0,-(X^2-C 2),C (2*w)*X^2⟩,?_,?_,∅,?_⟩
 · intro hc;have:=gC (eval 1) hc;simp at this
 · intro hc;have:=gC (eval 1) hc;simp[bP] at this
 · intro x y h _ hdx _
   have hx:x ≠ 0:=by intro hc;apply hdx;simp[hc]
   have heq:=(ai x y).mp h
   have q3:RatCoord.eval ⟨-(X^2+C 4*X+C 2),0,C 2*X⟩ x y=aE x:=by
    simp[RatCoord.eval,aE]
   have q1:RatCoord.eval ⟨0,-(X^2-C 2),C (2*w)*X^2⟩ x y=aT x y:=by
    simp[RatCoord.eval,aT];ring
   refine ⟨(ai _ _).mpr (by rw[q3,q1];exact bw heq hx),?_⟩
   change ar (aI x y heq)=_;rw[aq heq hx];unfold aI;simp only[q3,q1]
lemma fY:a9 ∈ endRing a5 :=Subring.subset_closure fX
noncomputable def gE:Px:=X^3+C 4*X^2+C 2*X
lemma cd (x:ℂ):gE.eval x=x^3+4*x^2+2*x:=by simp[gE]
lemma bM:gE.natDegree=3:=by unfold gE;compute_degree!
lemma fr:gE.leadingCoeff=1:=by
 rw[leadingCoeff,bM];simp[gE]
lemma bQ:gE ≠ 0:=by intro hc;have:=bM;simp[hc] at this
lemma ae (x:ℂ):∃ y:ℂ,y^2=x^3+4*x^2+2*x :=
 IsAlgClosed.exists_pow_nat_eq (x^3+4*x^2+2*x) (by norm_num:0 < 2)
lemma b6 {p:Px} {S:Finset ℂ}
 (h:∀ x:ℂ,x ∉ S → p.eval x=0):p=0:=by
 classical
 by_contra hp
 have q1:(S:Set ℂ)ᶜ ⊆ (p.roots.toFinset:Set ℂ):=by
  intro x hx;simp only[Finset.mem_coe,mT,rP hp,IsRoot];exact h x hx
 exact Set.Infinite.not_finite S.finite_toSet.infinite_compl
  (p.roots.toFinset.finite_toSet.subset q1)
lemma b5 (S:Finset ℂ):∃ x:ℂ,x ∉ S:=by
 by_contra q1;push Not at q1
 exact (Set.infinite_univ (α:=ℂ)) (S.finite_toSet.subset (fun x _=>q1 x))
lemma bc {p q:Px} :
 IsCoprime p q ↔ ∀ z:ℂ,p.eval z ≠ 0 ∨ q.eval z ≠ 0:=by
 refine ⟨fun ⟨u,v,huv⟩ z => ?_,fun h => ?_⟩
 · by_contra hc;push Not at hc;have:=gC (eval z) huv;simp[hc.1,hc.2] at this
 · let u:=EuclideanDomain.gcd p q
   by_cases q4:u=0
   · have q8:p=0:=zero_dvd_iff.mp (q4 ▸ EuclideanDomain.gcd_dvd_left p q)
     have qa:q=0:=zero_dvd_iff.mp (q4 ▸ EuclideanDomain.gcd_dvd_right p q);rcases h 0 with h1 | h2
     · exact False.elim (h1 (by simp[q8]))
     · exact False.elim (h2 (by simp[qa]))
   by_cases q6:u.natDegree=0
   · obtain ⟨c,hc⟩:=natDegree_eq_zero.mp q6
     have q7:c ≠ 0:=fun h0=>q4 (by rw[← hc,h0,C_0])
     refine ⟨C c⁻¹ * EuclideanDomain.gcdA p q,C c⁻¹ * EuclideanDomain.gcdB p q,?_⟩
     have q5:C c=p*EuclideanDomain.gcdA p q+q*EuclideanDomain.gcdB p q:=by
      rw[hc];exact EuclideanDomain.gcd_eq_gcd_ab p q
     calc C c⁻¹ * EuclideanDomain.gcdA p q*p+C c⁻¹ * EuclideanDomain.gcdB p q*q
             = C c⁻¹ * (p*EuclideanDomain.gcdA p q+q*EuclideanDomain.gcdB p q):=by ring
       _=C (c⁻¹ * c):=by rw[← q5,← C_mul]
       _=1:=by rw[inv_mul_cancel₀ q7,C_1]
   · obtain ⟨z,hz⟩:=IsAlgClosed.exists_root u
      (by rw[dE q4];exact (WithBot.coe_pos.mpr (Nat.pos_of_ne_zero q6)).ne')
     rcases EuclideanDomain.gcd_dvd_left p q with ⟨q9,q3⟩
     rcases EuclideanDomain.gcd_dvd_right p q with ⟨qb,q1⟩;rcases h z with h1 | h2
     · exact False.elim (h1 (by rw[q3,eV,hz.eq_zero,zM0]))
     · exact False.elim (h2 (by rw[q1,eV,hz.eq_zero,zM0]))
lemma hY {f g:Px} {d:ℕ} (hf:f.natDegree ≤ d) (hg:g.natDegree ≤ d) :
 (f^3+C (4:ℂ)*f^2*g+C (2:ℂ)*f*g^2).natDegree ≤ 3*d:=by
 refine (nL _ _).trans (max_le ((nL _ _).trans (max_le ?_ ?_)) ?_)
 · exact nP0.trans (by omega)
 · refine nK.trans ?_
   have h1:(C (4:ℂ)*f^2).natDegree ≤ 2*d :=(nM _ _).trans (nP0.trans (by omega));omega
 · refine nK.trans ?_
   have h1:(C (2:ℂ)*f).natDegree ≤ d:=(nM _ _).trans hf
   have h2:(g^2).natDegree ≤ 2*d:=nP0.trans (by omega);omega
lemma eP (γ : AE a5.Point) :
 γ + γ = (2:AE a5.Point) * γ:=by ext P;rfl
lemma ef (m:ℤ) :
 m • (1:AE a5.Point)=(m:AE a5.Point):=by
 ext P;change m • P=(m:AE a5.Point) P
 induction m using Int.induction_on with
 | zero=>rfl
 | succ k ih =>
  rw[add_zsmul,one_zsmul,ih];exact (add_zsmul P (k:ℤ) 1).symm.trans (by simp)
 | pred k ih =>
  rw[sub_zsmul,one_zsmul,ih];exact (sub_zsmul P (-(k:ℤ)) 1).symm.trans (by simp)
lemma ep (m:ℤ) (γ : AE a5.Point) :
 m • γ = (m:AE a5.Point) * γ:=by
 ext P;change m • (γ P)=(m:AE a5.Point) (γ P)
 exact gC (fun f:AE a5.Point=>f (γ P)) (ef m)
structure CleanRep (α : AE a5.Point) where
 f:Px
 g:Px
 h:Px
 k:Px
 g_ne:g ≠ 0
 k_ne:k ≠ 0
 fg_cop:IsCoprime f g
 hk_cop:IsCoprime h k
 S:Finset ℂ
 spec:∀ (x y:ℂ) (heq:y^2=x^3+4*x^2+2*x),x ∉ S → g.eval x ≠ 0 ∧ k.eval x ≠ 0 ∧
   ∃ heq':(y*h.eval x/k.eval x)^2 =
    (f.eval x/g.eval x)^3+4*(f.eval x/g.eval x)^2+2*(f.eval x/g.eval x),
    α (aI x y heq)=aI (f.eval x/g.eval x) (y*h.eval x/k.eval x) heq'
def an (α : AE a5.Point):Prop := α = 0 ∨ Nonempty (CleanRep α)
lemma dX (a d:Px) (hd:d ≠ 0) :
 ∃ f g:Px,g ≠ 0 ∧ IsCoprime f g ∧
  ∀ x:ℂ,d.eval x ≠ 0 → g.eval x ≠ 0 ∧ a.eval x/d.eval x=f.eval x/g.eval x:=by
 let c:=EuclideanDomain.gcd a d;obtain ⟨f,hf⟩:=EuclideanDomain.gcd_dvd_left a d
 obtain ⟨g,hg⟩:=EuclideanDomain.gcd_dvd_right a d
 have q1:c ≠ 0:=by intro h0;apply hd;change d=c*g at hg;rw[hg,h0,zM0]
 have q3:g ≠ 0:=by intro h0;apply hd;change d=c*g at hg;rw[hg,h0,mZ0]
 have q4:IsCoprime f g:=by
  set u:=EuclideanDomain.gcd f g
  have q7:c*u ∣ c:=EuclideanDomain.dvd_gcd
   (by change a=c*f at hf;rw[hf];exact mul_dvd_mul_left c (EuclideanDomain.gcd_dvd_left f g))
   (by change d=c*g at hg;rw[hg];exact mul_dvd_mul_left c (EuclideanDomain.gcd_dvd_right f g))
  obtain ⟨v,hv⟩:=q7;have huv:u*v=1:=mL q1 (by linear_combination -hv)
  refine ⟨v*EuclideanDomain.gcdA f g,v*EuclideanDomain.gcdB f g,?_⟩
  have q5:u=f*EuclideanDomain.gcdA f g+g*EuclideanDomain.gcdB f g :=
   EuclideanDomain.gcd_eq_gcd_ab f g
  linear_combination -v*q5+huv
 refine ⟨f,g,q3,q4,fun x hdx => ?_⟩
 change a=c*f at hf;change d=c*g at hg
 have q8:c.eval x ≠ 0:=fun h0=>hdx (by rw[hg,eV,h0,zM0])
 have q6:g.eval x ≠ 0:=fun h0=>hdx (by rw[hg,eV,h0,mZ0])
 exact ⟨q6,by rw[hf,hg,eV,eV];exact mul_div_mul_left _ _ q8⟩
lemma hZ (S:Finset a5.Point) :
 ∃ T:Finset ℂ,∀ (x y:ℂ) (h:a5.Nonsingular x y),
  x ∉ T → WeierstrassCurve.Affine.Point.some x y h ∉ S:=by
 classical
 refine ⟨S.biUnion (fun P=>match P with | 0 => ∅ | .some x _ _ => {x}),?_⟩
 intro x y h hx hmem;exact hx (fU0.mpr ⟨.some x y h,hmem,Finset.mem_singleton_self x⟩)
lemma ek {α : AE a5.Point} (rx ry:RatCoord)
 (hdx:rx.d ≠ 0) (hdy:ry.d ≠ 0) (T:Finset ℂ)
 (q1:∀ (x y:ℂ) (heq:y^2=x^3+4*x^2+2*x),x ∉ T → rx.d.eval x ≠ 0 → ry.d.eval x ≠ 0 →
   ∃ heq':(ry.eval x y)^2 =(rx.eval x y)^3+4*(rx.eval x y)^2+2*(rx.eval x y),
    α (aI x y heq)=aI (rx.eval x y) (ry.eval x y) heq') :
 Nonempty (CleanRep α):=by
 classical
 let Bad:Finset ℂ:=T ∪ rx.d.roots.toFinset ∪ ry.d.roots.toFinset ∪ gE.roots.toFinset
 have q9:∀ x:ℂ,x ∉ Bad → x ∉ T ∧ rx.d.eval x ≠ 0 ∧ ry.d.eval x ≠ 0 ∧ x^3+4*x^2+2*x ≠ 0:=by
  intro x hx;simp only[Bad,Finset.mem_union,mT,rP hdx,rP hdy,rP bQ,IsRoot,cd,not_or] at hx
  exact ⟨hx.1.1.1,hx.1.1.2,hx.1.2,hx.2⟩
 have qh:rx.b=0:=by
  refine b6 (S:=Bad) (fun x hx => ?_)
  obtain ⟨hxT,hrdx,hrdy,qi⟩:=q9 x hx;obtain ⟨y,hy⟩:=ae x
  have qb:y ≠ 0:=fun h0=>qi (by rw[← hy,h0];norm_num)
  have qf:(-y)^2=x^3+4*x^2+2*x:=by linear_combination hy
  obtain ⟨_,h1⟩:=q1 x y hy hxT hrdx hrdy;obtain ⟨_,h2⟩:=q1 x (-y) qf hxT hrdx hrdy
  have q3 : α (aI x (-y) qf) = -α (aI x y hy):=by rw[← bn,map_neg]
  rw[h1,h2,bn] at q3;have q7:=(cr q3).1;simp only[RatCoord.eval] at q7
  have q8:rx.a.eval x+rx.b.eval x*(-y)=rx.a.eval x+rx.b.eval x*y:=by
   field_simp[hrdx] at q7;linear_combination q7
  exact mR (m0 (by norm_num:(2:ℂ) ≠ 0) qb)
   (by linear_combination -q8)
 have qg:ry.a=0:=by
  refine b6 (S:=Bad) (fun x hx => ?_)
  obtain ⟨hxT,hrdx,hrdy,_⟩:=q9 x hx;obtain ⟨y,hy⟩:=ae x
  have qf:(-y)^2=x^3+4*x^2+2*x:=by linear_combination hy
  obtain ⟨_,h1⟩:=q1 x y hy hxT hrdx hrdy;obtain ⟨_,h2⟩:=q1 x (-y) qf hxT hrdx hrdy
  have q3 : α (aI x (-y) qf) = -α (aI x y hy):=by rw[← bn,map_neg]
  rw[h1,h2,bn] at q3;have q6:=(cr q3).2;simp only[RatCoord.eval] at q6
  have q8:ry.a.eval x+ry.b.eval x*(-y) = -(ry.a.eval x+ry.b.eval x*y):=by
   field_simp[hrdy] at q6;linear_combination q6
  linear_combination (1/2:ℂ)*q8
 obtain ⟨f,g,qd,q4,hfg⟩:=dX rx.a rx.d hdx;obtain ⟨h,k,qe,q5,ql⟩:=dX ry.b ry.d hdy
 let S':Finset ℂ:=T ∪ rx.d.roots.toFinset ∪ ry.d.roots.toFinset
 refine ⟨⟨f,g,h,k,qd,qe,q4,q5,S',?_⟩⟩
 intro x y heq hx;simp only[S',Finset.mem_union,mT,rP hdx,rP hdy,IsRoot,not_or] at hx
 rcases hx with ⟨⟨hxT,hrdx⟩,hrdy⟩;obtain ⟨qi,qk⟩:=hfg x hrdx;obtain ⟨qj,qm⟩:=ql x hrdy
 have qa:rx.eval x y=f.eval x/g.eval x:=by simp[RatCoord.eval,qh,qk]
 have qc:ry.eval x y=y*h.eval x/k.eval x:=by
  simp only[RatCoord.eval,qg,eZ,zA];rw[mC (ry.b.eval x) y,mul_div_assoc,qm,mul_div_assoc]
 obtain ⟨heq',hα⟩:=q1 x y heq hxT hrdx hrdy;exact ⟨qi,qj,by rwa[← qa,← qc],by rw[hα];exact aC qa qc⟩
lemma eL {α : AE a5.Point}
 (hα : IsAlgebraicEnd a5 α):an α:=by
 rcases hα.2 with rfl | ⟨rx,ry,hdx,hdy,S,hS⟩
 · exact Or.inl rfl
 · right;obtain ⟨T,hT⟩:=hZ S
   refine ek rx ry hdx hdy T (fun x y heq hxT hrdx hrdy => ?_)
   have q1:=(ai x y).mpr heq;obtain ⟨h',hαP⟩:=hS x y q1 (hT x y q1 hxT) hrdx hrdy
   exact ⟨(ai _ _).mp h',hαP⟩
lemma cV (Q:a5.Point) (s:ℂ) :
 Set.Finite {x:ℂ | ∃ y heq y' heq',Q+aI x y heq=aI s y' heq'}:=by
 classical
 obtain ⟨ys,q3⟩:=ae s;let R₁:=aI s ys q3;let R₂:=aI s (-ys) (by linear_combination q3)
 let q1:a5.Point → Finset ℂ:=fun P =>
  match P with | 0 => ∅ | .some x _ _ => {x}
 refine ((q1 (R₁-Q) ∪ q1 (R₂-Q)).finite_toSet).subset ?_
 rintro x ⟨y,heq,y',heq',hadd⟩;have hP:aI x y heq=aI s y' heq'-Q:=eq_sub_of_add_eq' hadd
 have q4:y'=ys ∨ y' = -ys:=qE.mp (heq'.trans q3.symm)
 simp only[Finset.coe_union,Set.mem_union,Finset.mem_coe];rcases q4 with rfl | rfl
 · left;have:aI x y heq=R₁-Q:=hP.trans (by congr 1);rw[← this];simp[q1,aI]
 · right;have:aI x y heq=R₂-Q:=hP.trans (by congr 1);rw[← this];simp[q1,aI]
lemma d4 {α β : AE a5.Point} (S:Finset ℂ)
 (h:∀ (x y:ℂ) (heq:y^2=x^3+4*x^2+2*x),x ∉ S → α (aI x y heq) = β (aI x y heq)) : α = β:=by
 ext Q
 have q1:Set.Finite ((S:Set ℂ) ∪
  {x | ∃ y heq,Q+aI x y heq=0} ∪
  ⋃ s ∈ (S:Set ℂ),{x | ∃ y heq y' heq',Q+aI x y heq=aI s y' heq'}):=by
  refine ((S.finite_toSet.union ?_).union
   (S.finite_toSet.biUnion fun s _=>cV Q s))
  rcases hv : -Q with _ | @⟨x₀,_,_⟩
  · refine Set.finite_empty.subset ?_
    rintro x ⟨y,heq,h0⟩;exact cv x y heq ((eq_neg_of_add_eq_zero_right h0).trans hv)
  · refine (Set.finite_singleton x₀).subset ?_
    rintro x ⟨y,heq,h0⟩;have:=(eq_neg_of_add_eq_zero_right h0).trans hv
    exact (WeierstrassCurve.Affine.Point.some.inj this).1
 obtain ⟨x,hx⟩:=q1.infinite_compl.nonempty
 simp only[Set.mem_compl_iff,Set.mem_union,Finset.mem_coe,Set.mem_iUnion,
  Set.mem_ofPred_eq,not_or,not_exists] at hx
 rcases hx with ⟨⟨hxS,hne0⟩,hnotS⟩;obtain ⟨y,heq⟩:=ae x
 rcases hsum:Q+aI x y heq with _ | @⟨x',y',h'⟩
 · exact False.elim (hne0 y heq hsum)
 · have heq':=(ai x' y').mp h'
   have q3:x' ∉ S:=fun hs=>hnotS x' hs y heq y' heq' hsum
   have h1 : α Q + α (aI x y heq) = α (aI x' y' heq'):=by rw[← map_add];exact gC α hsum
   have h2 : β Q + β (aI x y heq) = β (aI x' y' heq'):=by rw[← map_add];exact gC β hsum
   rw[h x y heq hxS,h x' y' heq' q3] at h1;exact add_right_cancel (h1.trans h2.symm)
lemma dF {α : AE a5.Point} (r:CleanRep α) :
 gE*r.h^2*r.g^3=r.k^2*(r.f^3+C 4*r.f^2*r.g+C 2*r.f*r.g^2):=by
 rw[← sZ]
 refine b6 (S:=r.S) (fun x hx => ?_)
 obtain ⟨y,hy⟩:=ae x;obtain ⟨q3,q1,heq',_⟩:=r.spec x y hy hx;simp only[eS,eV,eD,eW,eC,cd]
 field_simp[q3,q1] at heq';rw[hy] at heq';linear_combination heq'
lemma bT {α : AE a5.Point} (hα : α ≠ 0) (r:CleanRep α):r.f ≠ 0:=by
 intro hf0;apply hα
 have hT:∀ x y heq,x ∉ r.S → α (aI x y heq)=T0:=by
  intro x y heq hx;obtain ⟨_,_,heq',hP⟩:=r.spec x y heq hx
  have q5:r.f.eval x/r.g.eval x=0:=by simp[hf0]
  have q6:y*r.h.eval x/r.k.eval x=0 :=(wZ (by norm_num:2 ≠ 0)).mp (by rw[heq',q5];norm_num)
  rw[hP];exact aC q5 q6
 refine d4 r.S (fun x y heq hx => ?_)
 have q3:Set.Finite ((r.S:Set ℂ) ∪ {x' | ∃ y' heq',aI x y heq+aI x' y' heq'=0} ∪
  ⋃ s ∈ (r.S:Set ℂ),{x' | ∃ y' heq' y'' heq'',aI x y heq+aI x' y' heq'=aI s y'' heq''}):=by
  refine ((r.S.finite_toSet.union ?_).union
   (r.S.finite_toSet.biUnion fun s _=>cV (aI x y heq) s))
  refine (Set.finite_singleton x).subset ?_
  rintro x' ⟨y',heq',h0⟩;have:=eq_neg_of_add_eq_zero_right h0;rw[bn] at this;exact (cr this).1
 obtain ⟨x',q1⟩:=q3.infinite_compl.nonempty
 simp only[Set.mem_compl_iff,Set.mem_union,Finset.mem_coe,Set.mem_iUnion,
  Set.mem_ofPred_eq,not_or,not_exists] at q1
 obtain ⟨y',heq'⟩:=ae x';rcases hsum:aI x y heq+aI x' y' heq' with _ | @⟨x'',y'',h''⟩
 · exact False.elim (q1.1.2 y' heq' hsum)
 · have heq'':=(ai x'' y'').mp h''
   have q4:x'' ∉ r.S:=fun hs=>q1.2 x'' hs y' heq' y'' heq'' hsum
   have:=gC α hsum;rw[map_add,hT x y heq hx,hT x' y' heq' q1.1.1,g9] at this
   change 0 = α (aI x'' y'' heq'') at this;rw[hT x'' y'' heq'' q4] at this
   exact False.elim (ee this.symm)
lemma cE {α : AE a5.Point} (hα : α ≠ 0) (r:CleanRep α):r.h ≠ 0:=by
 intro hh0;have qb:=dF r
 have q6:r.k^2*(r.f^3+C (4:ℂ)*r.f^2*r.g+C (2:ℂ)*r.f*r.g^2)=0:=by
  rw[← qb,hh0];ring
 have qe:r.f^3+C (4:ℂ)*r.f^2*r.g+C (2:ℂ)*r.f*r.g^2=0 :=(mZ.mp q6).resolve_left (w0 2 r.k_ne)
 have hf:=bT hα r
 have hq:r.f^2+C (4:ℂ)*r.f*r.g+C (2:ℂ)*r.g^2=0:=by
  have:r.f*(r.f^2+C (4:ℂ)*r.f*r.g+C (2:ℂ)*r.g^2)=0:=by
   rw[← qe];ring
  exact (mZ.mp this).resolve_left hf
 have qa:(r.f-C (-2+s2)*r.g)*(r.f-C (-2-s2)*r.g)=0:=by
  have hc1:C (-2+s2)+C (-2-s2) = -(C (4:ℂ)):=by
   rw[← map_add,← map_neg];congr 1;ring
  have hc2:C (-2+s2)*C (-2-s2)=C (2:ℂ):=by
   rw[← map_mul];congr 1;linear_combination -bZ
  calc (r.f-C (-2+s2)*r.g)*(r.f-C (-2-s2)*r.g)
          = r.f^2-(C (-2+s2)+C (-2-s2))*r.f*r.g +(C (-2+s2)*C (-2-s2))*r.g^2:=by ring
    _=r.f^2+C 4*r.f*r.g+C 2*r.g^2:=by rw[hc1,hc2];ring
    _=0:=hq
 have q5:∃ c:ℂ,c^3+4*c^2+2*c=0 ∧ r.f=C c*r.g:=by
  rcases mZ.mp qa with h1 | h2
  · exact ⟨-2+s2,by simpa using hO.symm,sZ.mp h1⟩
  · exact ⟨-2-s2,by simpa using iw.symm,sZ.mp h2⟩
 rcases q5 with ⟨c,qg,qf⟩;let Tc:a5.Point:=aI c 0 (by simpa using qg.symm);have q7:Tc ≠ 0:=cv c 0 _
 have qd:Tc+Tc=0:=bl _
 have hT:∀ x y heq,x ∉ r.S → α (aI x y heq)=Tc:=by
  intro x y heq hx;obtain ⟨qh,_,_,hP⟩:=r.spec x y heq hx;rw[hP];refine aC ?_ (by simp[hh0])
  rw[qf,eV,eC,mul_div_cancel_right₀ _ qh]
 have qi:Set.Finite ((r.S:Set ℂ) ∪
  {x' | ∃ y' heq',T0+aI x' y' heq'=0} ∪
  ⋃ s ∈ (r.S:Set ℂ),{x' | ∃ y' heq' y'' heq'',T0+aI x' y' heq'=aI s y'' heq''}):=by
  refine ((r.S.finite_toSet.union ?_).union
   (r.S.finite_toSet.biUnion fun s _=>cV T0 s))
  refine (Set.finite_singleton 0).subset ?_
  rintro x' ⟨y',heq',h0⟩;have qc : -T0=T0:=neg_eq_iff_add_eq_zero.mpr g9
  have:=(eq_neg_of_add_eq_zero_right h0).trans qc;exact (cr this).1
 obtain ⟨x₁,hx₁⟩:=b5 r.S;obtain ⟨y₁,q4⟩:=ae x₁;let P₁:=aI x₁ y₁ q4
 have q9:Set.Finite ((r.S:Set ℂ) ∪ {x₁} ∪
  ⋃ s ∈ (r.S:Set ℂ),{x₂ | ∃ y₂ q1 y₃ q3,P₁+aI x₂ y₂ q1=aI s y₃ q3}) :=
  (r.S.finite_toSet.union (Set.finite_singleton x₁)).union
   (r.S.finite_toSet.biUnion fun s _=>cV P₁ s)
 obtain ⟨x₂,hx₂⟩:=q9.infinite_compl.nonempty
 simp only[Set.mem_compl_iff,Set.mem_union,Finset.mem_coe,sI,
  Set.mem_iUnion,Set.mem_ofPred_eq,not_or,not_exists] at hx₂
 obtain ⟨y₂,q1⟩:=ae x₂;obtain ⟨q3,hadd⟩:=bg q4 q1 (Ne.symm hx₂.1.2)
 have q8:_ ∉ r.S:=fun hs=>hx₂.2 _ hs y₂ q1 _ q3 hadd
 have:=gC α hadd;rw[map_add,hT x₁ y₁ q4 hx₁,hT x₂ y₂ q1 hx₂.1.1,qd,hT _ _ q3 q8] at this
 exact q7 this.symm
lemma c7 {p q:Px} (hq:q ≠ 0) (hd:p.natDegree ≤ q.natDegree) :
 Tendsto (fun n:ℕ => p.eval (n:ℂ)/q.eval (n:ℂ)) atTop
  (nhds (p.coeff q.natDegree/q.leadingCoeff)):=by
 let d:=q.natDegree
 have q5:∀ᶠ n:ℕ in atTop,p.eval (n:ℂ)/q.eval (n:ℂ) =
  (∑ i ∈ Finset.range (d+1),p.coeff i*((n:ℂ)⁻¹)^(d-i)) /
  (∑ i ∈ Finset.range (d+1),q.coeff i*((n:ℂ)⁻¹)^(d-i)):=by
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  have hnc:(n:ℂ) ≠ 0:=Nat.cast_ne_zero.mpr (by omega);have q3:(n:ℂ)^d ≠ 0:=w0 d hnc
  have hsum:∀ r:Px,r.natDegree ≤ d → (∑ i ∈ Finset.range (d+1),r.coeff i*((n:ℂ)⁻¹)^(d-i))*(n:ℂ)^d =
    r.eval (n:ℂ):=by
   intro r hr;rw[Finset.sum_mul,eval_eq_sum_range' (Nat.lt_succ_of_le hr)]
   refine fG rfl (fun i hi => ?_)
   have q6:i ≤ d:=nS.mp (fR.mp hi);rw[mA0,inv_pow]
   have:(n:ℂ)^d=(n:ℂ)^(d-i)*(n:ℂ)^i:=by rw[← pD];congr 1;omega
   rw[this,inv_mul_cancel_left₀ (w0 _ hnc)]
  symm;rw[← mul_div_mul_right _ _ q3,hsum p hd,hsum q le_rfl]
 refine Tendsto.congr' (by filter_upwards [q5] with n hn;exact hn.symm) ?_
 have hinv:Tendsto (fun n:ℕ => (n:ℂ)⁻¹) atTop (nhds 0):=by
  rw[tZ]
  have:Tendsto (fun n:ℕ => ((n:ℝ))⁻¹) atTop (nhds 0) :=
   tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  exact this.congr fun n=>by simp
 have q1:∀ r:Px,Tendsto (fun n:ℕ => ∑ i ∈ Finset.range (d+1),r.coeff i*((n:ℂ)⁻¹)^(d-i))
   atTop (nhds (r.coeff d)):=by
  intro r
  have:r.coeff d = ∑ i ∈ Finset.range (d+1),if i=d then r.coeff d else 0:=by simp
  rw[this]
  refine tendsto_finsetSum _ (fun i hi => ?_)
  have q6:i ≤ d:=nS.mp (fR.mp hi)
  by_cases he:i=d
  · subst he;simp
  · simp only[he,↓reduceIte]
    have q4:d-i ≠ 0:=by omega
    simpa [zero_pow q4] using (hinv.pow (d-i)).const_mul (r.coeff i)
 exact (q1 p).div (q1 q) (lN.mpr hq)
lemma bB {α : AE a5.Point} (hα : α ≠ 0) (r:CleanRep α) :
 r.f.natDegree=r.g.natDegree+1 ∧ r.h.natDegree=r.k.natDegree:=by
 have hf:=bT hα r;have hh:=cE hα r;have q8:=dF r
 have h2α : ∀ᶠ n:ℕ in atTop,let x:ℂ:=(n:ℂ)
  let x₂:ℂ:=(x^2-2)^2/(4*(x^3+4*x^2+2*x));let u:ℂ:=r.f.eval x/r.g.eval x
  r.f.eval x₂/r.g.eval x₂=(u^2-2)^2/(4*(u^3+4*u^2+2*u)):=by
  classical
  have q4:∀ B:ℝ,∀ᶠ n:ℕ in atTop,B < ‖(((n:ℂ)^2-2)^2/(4*((n:ℂ)^3+4*(n:ℂ)^2+2*(n:ℂ))))‖:=by
   intro B;filter_upwards [Filter.eventually_gt_atTop (max 4 (Nat.ceil (8*max B 1)))] with n hn
   have zl:(4:ℝ) < (n:ℝ):=by exact_mod_cast lt_of_le_of_lt (le_max_left _ _) hn
   have qS:8*max B 1 < (n:ℝ):=by
    have h1:Nat.ceil (8*max B 1) < n:=lt_of_le_of_lt (le_max_right _ _) hn
    exact lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast h1)
   have qI:(((n:ℂ)^2-2)^2 /(4*((n:ℂ)^3+4*(n:ℂ)^2+2*(n:ℂ)))) =
    ((((n:ℝ)^2-2)^2/(4*((n:ℝ)^3+4*(n:ℝ)^2+2*(n:ℝ))):ℝ):ℂ):=by
    push_cast;rfl
   rw[qI,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
   have qp:0 < 4*((n:ℝ)^3+4*(n:ℝ)^2+2*(n:ℝ)):=by positivity
   rw[lt_div_iff₀ qp];have hB:B ≤ max B 1:=le_max_left _ _;have h1:1 ≤ max B 1:=le_max_right _ _
   have hm:max B 1 < (n:ℝ)/8:=by linarith
   have:B*(4*((n:ℝ)^3+4*(n:ℝ)^2+2*(n:ℝ))) ≤ ((n:ℝ)/8)*(4*(2*(n:ℝ)^3)):=by
    have:(n:ℝ)^3+4*(n:ℝ)^2+2*(n:ℝ) ≤ 2*(n:ℝ)^3:=by nlinarith
    nlinarith
   nlinarith
  let q5:ℝ:=(r.S.sup (fun z=>Nat.ceil ‖z‖):ℕ)+1
  have hnotS:∀ z:ℂ,q5 < ‖z‖ → z ∉ r.S:=by
   intro z hz hmem
   have h1:Nat.ceil ‖z‖ ≤ r.S.sup (fun w=>Nat.ceil ‖w‖) :=
    Finset.le_sup (f:=fun w=>Nat.ceil ‖w‖) hmem
   have h2 : ‖z‖ ≤ (Nat.ceil ‖z‖ : ℝ):=Nat.le_ceil _
   have h3:(Nat.ceil ‖z‖ : ℝ) ≤ (r.S.sup (fun w=>Nat.ceil ‖w‖):ℕ):=by exact_mod_cast h1
   dsimp only[q5] at hz;linarith
  filter_upwards [Filter.eventually_gt_atTop (max 2 (Nat.ceil q5+1)),q4 q5,
   Filter.eventually_gt_atTop (r.h.roots.toFinset.sup (fun z=>Nat.ceil ‖z‖)+1)] with
   n hn1 hx2n hnh
  have hnS:(n:ℂ) ∉ r.S:=by
   refine hnotS _ ?_
   rw[Complex.norm_natCast];have:Nat.ceil q5+1 < n:=lt_of_le_of_lt (le_max_right _ _) hn1
   have:q5 ≤ Nat.ceil q5:=Nat.le_ceil q5
   linarith[show (Nat.ceil q5+1:ℝ) < (n:ℝ) from by exact_mod_cast ‹Nat.ceil q5+1 < n›]
  have zt:r.h.eval (n:ℂ) ≠ 0:=by
   intro h0
   have hmem:(n:ℂ) ∈ r.h.roots.toFinset:=by
    simp[rP hh,IsRoot,h0]
   have hle:=Finset.le_sup (f:=fun z=>Nat.ceil ‖z‖) hmem
   simp only[Complex.norm_natCast,Nat.ceil_natCast] at hle;omega
  have hn2:2 < n:=lt_of_le_of_lt (le_max_left _ _) hn1;obtain ⟨y,hy⟩:=ae (n:ℂ)
  have qA:((n:ℂ)^3+4*(n:ℂ)^2+2*(n:ℂ)) ≠ 0:=by
   have:(0:ℝ) < (n:ℝ)^3+4*(n:ℝ)^2+2*(n:ℝ):=by positivity
   intro hc
   have zs:(((n:ℝ)^3+4*(n:ℝ)^2+2*(n:ℝ):ℝ):ℂ)=0:=by
    push_cast;exact hc
   exact (ne_of_gt this) (Complex.ofReal_eq_zero.mp zs)
  have qe:y ≠ 0:=fun h0=>qA (by rw[← hy,h0];norm_num)
  obtain ⟨h₃,zn⟩:=bv hy qe;have ql:=dB hy qe;obtain ⟨_,zx,qw,hαP⟩:=r.spec (n:ℂ) y hy hnS
  have qs:y*r.h.eval (n:ℂ)/r.k.eval (n:ℂ) ≠ 0 :=d0 (m0 qe zt) zx;obtain ⟨_,h2αP⟩:=bv qw qs
  have qf:=dB qw qs;set x₂:=((n:ℂ)^2-2)^2/(4*((n:ℂ)^3+4*(n:ℂ)^2+2*(n:ℂ)))
  have z6:x₂ ∉ r.S:=hnotS x₂ hx2n
  have qH : α (aI (n:ℂ) y hy+aI (n:ℂ) y hy) = α (aI (n:ℂ) y hy) + α (aI (n:ℂ) y hy):=map_add α _ _
  rw[zn,hαP,h2αP] at qH;have qg:((3*(n:ℂ)^2+8*(n:ℂ)+2)/(2*y))^2-4-2*(n:ℂ)=x₂ :=ql
  obtain ⟨_,_,_,hα2P⟩:=r.spec _ _ h₃ (by rwa[qg]);rw[hα2P] at qH;have qK:=(cr qH).1;rw[qg] at qK
  exact qK.trans qf
 have hgt:r.g.natDegree < r.f.natDegree:=by
  by_contra hle;push Not at hle;let q1:ℂ:=r.f.coeff r.g.natDegree/r.g.leadingCoeff
  have q9:Tendsto (fun n:ℕ => r.f.eval (n:ℂ)/r.g.eval (n:ℂ)) atTop (nhds q1) :=c7 r.g_ne hle
  have zh:q1^3+4*q1^2+2*q1=0:=by
   by_contra qz;let Qp:Px:=r.f^3+C (4:ℂ)*r.f^2*r.g+C (2:ℂ)*r.f*r.g^2
   have qW:Qp.natDegree=3*r.g.natDegree:=by
    have zb:Qp.natDegree ≤ 3*r.g.natDegree:=hY hle le_rfl
    have qB:Qp.coeff (3*r.g.natDegree) ≠ 0:=by
     let d:=r.g.natDegree
     have qt:∀ (a b:Px) (da db:ℕ),a.natDegree ≤ da → b.natDegree ≤ db →
      (a*b).coeff (da+db)=a.coeff da*b.coeff db:=by
      intro a b da db ha hb;rw[coeff_mul,Finset.sum_eq_single (da,db)]
      · rintro ⟨i,j⟩ zg hne
        have zg:i+j=da+db:=by simpa using zg
        by_cases hi:da < i
        · simp[cZ (lt_of_le_of_lt ha hi)]
        · have hj:db < j:=by
           have:i ≠ da:=fun h=>hne (Prod.ext h (by omega))
           omega
          simp[cZ (lt_of_le_of_lt hb hj)]
      · intro h;simp at h
     have qj:∀ a b e:Px,a.natDegree ≤ d → b.natDegree ≤ d → e.natDegree ≤ d →
      (a*b*e).coeff (3*d)=a.coeff d*b.coeff d*e.coeff d:=by
      intro a b e ha hb he;have hab:(a*b).natDegree ≤ 2*d:=lT nK (by omega)
      rw[show 3*d=2*d+d by omega,qt _ _ _ _ hab he,show 2*d=d+d by omega,qt _ _ _ _ ha hb]
     simp only[Qp,coeff_add,pow_succ,pow_zero,oM,mA0];have h1:=qj r.f r.f r.f hle hle hle
     have h2:=qj r.f r.f r.g hle hle le_rfl;have h3:=qj r.f r.g r.g hle le_rfl le_rfl
     have zf:∀ (z:ℂ) (p:Px),(C z*p).coeff (3*d)=z*p.coeff (3*d) :=fun z p=>coeff_C_mul p
     rw[show r.f*(r.f*r.f)=r.f*r.f*r.f by ring,
      show C (4:ℂ)*(r.f*(r.f*r.g))=C 4*(r.f*r.f*r.g) by ring,
      show C (2:ℂ)*(r.f*(r.g*r.g))=C 2*(r.f*r.g*r.g) by ring,
      zf,zf,h1,h2,h3]
     have zz:r.g.coeff d ≠ 0:=lN.mpr r.g_ne;intro hc;apply qz
     have z4:q1=r.f.coeff d/r.g.coeff d:=rfl;rw[z4];field_simp[zz];linear_combination hc
    exact le_antisymm zb (le_natDegree_of_ne_zero qB)
   have hQne:Qp ≠ 0:=fun h0=>by
    have:=gC (fun p=>p) q8
    simp only[Qp] at h0;rw[h0,mZ0] at q8;exact m0 (m0 bQ (w0 2 hh)) (w0 3 r.g_ne) q8
   have hdeg:=gC natDegree q8
   rw[nU (m0 bQ (w0 2 hh)) (w0 3 r.g_ne),nU bQ (w0 2 hh),nU (w0 2 r.k_ne) hQne,
    bM,natDegree_pow,natDegree_pow,natDegree_pow,qW] at hdeg
   omega
  have hc2:(q1^2-2)^2 ≠ 0:=by
   refine w0 2 (fun hc => ?_)
   have z7:q1^2=2:=sZ.mp hc
   have:4*(q1+2)=0:=by
    calc 4*(q1+2)=q1*q1^2+4*q1^2+2*q1:=by rw[z7];ring
      _=0:=by linear_combination zh
   have zq:q1 = -2:=by linear_combination (1/4:ℂ)*this
   rw[zq] at z7;norm_num at z7
  have qn:Tendsto (fun n:ℕ => ((r.f.eval (n:ℂ)/r.g.eval (n:ℂ))^2-2)^2)
   atTop (nhds ((q1^2-2)^2)) :=
   (((q9.pow 2).sub tK).pow 2)
  have qh:Tendsto (fun n:ℕ =>
   let u:=r.f.eval (n:ℂ)/r.g.eval (n:ℂ)
   4*(u^3+4*u^2+2*u)) atTop (nhds 0):=by
   have:(0:ℂ)=4*(q1^3+4*q1^2+2*q1):=by rw[zh,mZ0]
   rw[this]
   exact (((q9.pow 3).add ((q9.pow 2).const_mul 4)).add
    (q9.const_mul 2)).const_mul 4
  have qd:∀ᶠ n:ℕ in atTop,let x:ℂ:=(n:ℂ)
   let x₂:ℂ:=(x^2-2)^2/(4*(x^3+4*x^2+2*x))
   ‖r.f.eval x₂/r.g.eval x₂‖ ≤ ‖q1‖ + 2:=by
   let d:=r.g.natDegree
   have qG:Tendsto (fun z:ℂ =>
    (∑ i ∈ Finset.range (d+1),r.f.coeff i*z^(d-i)) /
    (∑ i ∈ Finset.range (d+1),r.g.coeff i*z^(d-i))) (nhds 0) (nhds q1):=by
    have qu:∀ p:Px,Tendsto
     (fun z:ℂ => ∑ i ∈ Finset.range (d+1),p.coeff i*z^(d-i))
     (nhds 0) (nhds (p.coeff d)):=by
     intro p
     have:p.coeff d = ∑ i ∈ Finset.range (d+1),if i=d then p.coeff d else 0:=by simp
     rw[this]
     refine tendsto_finsetSum _ (fun i hi => ?_)
     have z0:i ≤ d:=nS.mp (fR.mp hi)
     by_cases he:i=d
     · subst he;simp
     · simp only[he,↓reduceIte]
       have qX:d-i ≠ 0:=by omega
       simpa [zero_pow qX] using
        ((continuous_pow (d-i)).continuousAt (x:=(0:ℂ))).tendsto.const_mul (p.coeff i)
    exact (qu r.f).div (qu r.g) (lN.mpr r.g_ne)
   obtain ⟨δ,hδ,hδball⟩:=Metric.tendsto_nhds_nhds.mp qG 1 one_pos
   filter_upwards [Filter.eventually_gt_atTop (max 8 (Nat.ceil (16 / δ)+1))] with n hn
   have zl:(8:ℝ) < (n:ℝ):=by exact_mod_cast lt_of_le_of_lt (le_max_left _ _) hn
   have hnδ : 16 / δ < (n:ℝ):=by
    have h1:Nat.ceil (16 / δ)+1 < n:=lt_of_le_of_lt (le_max_right _ _) hn
    have:16 / δ ≤ Nat.ceil (16 / δ):=Nat.le_ceil _
    linarith[show (Nat.ceil (16 / δ)+1:ℝ) < (n:ℝ) from by exact_mod_cast h1]
   intro x x₂
   have q4:1 / δ < ‖x₂‖:=by
    have qI:x₂ =((((n:ℝ)^2-2)^2/(4*((n:ℝ)^3+4*(n:ℝ)^2+2*(n:ℝ))):ℝ):ℂ):=by
     push_cast;rfl
    rw[qI,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    have za:0 < 4*((n:ℝ)^3+4*(n:ℝ)^2+2*(n:ℝ)):=by positivity
    rw[lt_div_iff₀ za]
    have h1:1 / δ < (n:ℝ)/16:=by
     have:=(div_lt_iff₀ hδ).mp hnδ;rw[div_lt_iff₀ hδ];linarith
    have z5:4*((n:ℝ)^3+4*(n:ℝ)^2+2*(n:ℝ)) ≤ 8*(n:ℝ)^3:=by
     have:4*(n:ℝ)+2 ≤ (n:ℝ)^2:=by nlinarith
     nlinarith[mul_le_mul_of_nonneg_left this (show (0:ℝ) ≤ (n:ℝ) by linarith)]
    have h2:(1 / δ)*(4*((n:ℝ)^3+4*(n:ℝ)^2+2*(n:ℝ))) <((n:ℝ)/16)*(8*(n:ℝ)^3) :=
     lt_of_le_of_lt (mul_le_mul_of_nonneg_left z5 (by positivity))
      (mul_lt_mul_of_pos_right h1 (by positivity))
    have h3:(n:ℝ)^4/2 < ((n:ℝ)^2-2)^2:=by
     nlinarith[show (4:ℝ) < (n:ℝ)^2 by nlinarith]
    linarith
   have q3:x₂ ≠ 0:=fun h0=>by simp[h0] at q4;linarith[one_div_pos.mpr hδ]
   have hinvδ : dist x₂⁻¹ 0 < δ:=by
    rw[dR0,norm_inv];exact (inv_lt_comm₀ (by positivity) hδ).mpr (by simpa using q4)
   have hsum:∀ p:Px,p.natDegree ≤ d →
    (∑ i ∈ Finset.range (d+1),p.coeff i*(x₂⁻¹)^(d-i))*x₂^d=p.eval x₂:=by
    intro p hp;rw[Finset.sum_mul,eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
    refine fG rfl (fun i hi => ?_)
    have z0:i ≤ d:=nS.mp (fR.mp hi);rw[mA0,inv_pow]
    have:x₂^d=x₂^(d-i)*x₂^i:=by rw[← pD];congr 1;omega
    rw[this,inv_mul_cancel_left₀ (w0 _ q3)]
   have qP:r.f.eval x₂/r.g.eval x₂ =(∑ i ∈ Finset.range (d+1),r.f.coeff i*(x₂⁻¹)^(d-i)) /
    (∑ i ∈ Finset.range (d+1),r.g.coeff i*(x₂⁻¹)^(d-i)):=by
    symm;rw[← mul_div_mul_right _ _ (w0 d q3),hsum r.f hle,hsum r.g le_rfl]
   rw[qP];have zm:=hδball hinvδ;rw[dN] at zm
   have:=norm_sub_norm_le ((∑ i ∈ Finset.range (d+1),r.f.coeff i*(x₂⁻¹)^(d-i)) /
    (∑ i ∈ Finset.range (d+1),r.g.coeff i*(x₂⁻¹)^(d-i))) q1
   linarith
  have hε : (0:ℝ) < ‖(q1^2-2)^2‖ / 2:=half_pos (nP.mpr hc2);have h1:=qn.eventually (bN _ hε)
  have h2:=qh.eventually (bN _
   (show (0:ℝ) < ‖(q1^2-2)^2‖ / (4*(‖q1‖ + 3)) by positivity))
  have qC:r.f^3+C 4*r.f^2*r.g+C 2*r.f*r.g^2 ≠ 0:=fun h0=>by
   have hp:=q8;rw[h0,mZ0] at hp;exact m0 (m0 bQ (w0 2 hh)) (w0 3 r.g_ne) hp
  have h3:∀ᶠ n:ℕ in atTop,let u:=r.f.eval (n:ℂ)/r.g.eval (n:ℂ)
   4*(u^3+4*u^2+2*u) ≠ 0:=by
   let B:=(r.f^3+C 4*r.f^2*r.g+C 2*r.f*r.g^2).roots.toFinset ∪
    r.g.roots.toFinset
   filter_upwards [Filter.eventually_gt_atTop (B.sup (fun z=>Nat.ceil ‖z‖)+1)] with n hn
   have qS:(n:ℂ) ∉ B:=fun hm=>by
    have hle:=Finset.le_sup (f:=fun z=>Nat.ceil ‖z‖) hm
    simp only[Complex.norm_natCast,Nat.ceil_natCast] at hle;omega
   simp only[B,Finset.mem_union,mT,rP qC,rP r.g_ne,IsRoot,not_or] at qS
   dsimp only;refine m0 (by norm_num) (fun h0=>qS.1 ?_)
   simp only[eD,eV,eW,eC];have zB:=qS.2;field_simp[zB] at h0;linear_combination h0
  rcases (h2α.and (qd.and (h1.and (h2.and h3)))).exists with ⟨n,qY,qJ,qy,qx,hd0⟩
  change dist _ _ < _ at qy qx;set u:=r.f.eval (n:ℂ)/r.g.eval (n:ℂ)
  have qU : ‖(q1^2-2)^2‖ / 2 < ‖(u^2-2)^2‖:=by
   rw[dN,norm_sub_rev] at qy;have:=norm_sub_norm_le ((q1^2-2)^2) ((u^2-2)^2);linarith
  have qV : ‖4*(u^3+4*u^2+2*u)‖ < ‖(q1^2-2)^2‖ / (4*(‖q1‖ + 3)):=by
   simpa [dR0] using qx
  have qF : ‖(u^2-2)^2‖ ≤ (‖q1‖ + 2) * ‖4*(u^3+4*u^2+2*u)‖:=by
   have za:0 < ‖4*(u^3+4*u^2+2*u)‖:=nP.mpr hd0;rw[← div_le_iff₀ za,← norm_div,← qY];exact qJ
  have zi:(‖q1‖ + 2) * ‖4*(u^3+4*u^2+2*u)‖ ≤ (‖q1‖ + 3)*(‖(q1^2-2)^2‖ / (4*(‖q1‖ + 3))):=by
   have:0 ≤ ‖4*(u^3+4*u^2+2*u)‖:=nN _;nlinarith[nN q1]
  have zk:(‖q1‖ + 3)*(‖(q1^2-2)^2‖ / (4*(‖q1‖ + 3))) = ‖(q1^2-2)^2‖ / 4:=by
   have : ‖q1‖ + 3 ≠ 0:=by positivity
   field_simp[this]
  linarith
 set m:=r.f.natDegree-r.g.natDegree
 have z9:1 ≤ m:=by omega
 have zp:r.f.natDegree=r.g.natDegree+m:=by omega
 let a:ℂ:=r.f.leadingCoeff/r.g.leadingCoeff;have qk:a ≠ 0:=d0 (lN.mpr hf) (lN.mpr r.g_ne)
 have qa:Tendsto (fun n:ℕ => (r.f.eval (n:ℂ)/r.g.eval (n:ℂ))/(n:ℂ)^m)
  atTop (nhds a):=by
  have qR:r.g*X^m ≠ 0:=m0 r.g_ne (w0 m X_ne_zero)
  have qT:(r.g*X^m).natDegree=r.f.natDegree:=by
   rw[nU r.g_ne (w0 m X_ne_zero),natDegree_X_pow];omega
  have z3:(r.g*X^m).leadingCoeff=r.g.leadingCoeff:=by
   rw[leadingCoeff_mul,leadingCoeff_X_pow,mO]
  have qQ:=c7 qR (le_of_eq qT.symm);rw[qT,coeff_natDegree,z3] at qQ
  refine qQ.congr (fun n => ?_)
  simp[div_div]
 have qo:Tendsto (fun n:ℕ =>
  let u:=r.f.eval (n:ℂ)/r.g.eval (n:ℂ)
  ((u^2-2)^2/(4*(u^3+4*u^2+2*u)))/(n:ℂ)^m)
  atTop (nhds (a/4)):=by
  have qm:Tendsto (fun n:ℕ => (r.f.eval (n:ℂ)/r.g.eval (n:ℂ))⁻¹)
   atTop (nhds 0):=by
   have qD:Tendsto (fun n:ℕ => ((n:ℂ)^m)⁻¹) atTop (nhds 0):=by
    have h1:Tendsto (fun n:ℕ => (n:ℂ)⁻¹) atTop (nhds 0):=by
     rw[tZ]
     exact (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr fun n=>by simp
    simpa [inv_pow,zero_pow (by omega:m ≠ 0)] using h1.pow m
   have:=(qa.inv₀ qk).mul qD;rw[mZ0] at this
   refine this.congr' ?_
   filter_upwards [Filter.eventually_gt_atTop 0] with n hn
   have hnc:(n:ℂ)^m ≠ 0:=w0 m (Nat.cast_ne_zero.mpr (by omega));field_simp[hnc]
  have qG:Tendsto (fun n:ℕ =>
   let v:=(r.f.eval (n:ℂ)/r.g.eval (n:ℂ))⁻¹
   (1-2*v^2)^2/(4*(1+4*v+2*v^2))) atTop (nhds (1/4)):=by
   have ze:=qm.pow 2
   have zc:Tendsto (fun n:ℕ =>
    (1-2*((r.f.eval (n:ℂ)/r.g.eval (n:ℂ))⁻¹)^2)^2) atTop (nhds 1):=by
    simpa using ((tK (x:=(1:ℂ)).sub (ze.const_mul 2)).pow 2)
   have z1:Tendsto (fun n:ℕ =>
    let v:=(r.f.eval (n:ℂ)/r.g.eval (n:ℂ))⁻¹
    4*(1+4*v+2*v^2)) atTop (nhds 4):=by
    simpa using (((tK (x:=(1:ℂ)).add (qm.const_mul 4)).add
     (ze.const_mul 2)).const_mul 4)
   exact zc.div z1 (by norm_num)
  have qF:=qa.mul qG;rw[show a*(1/4)=a/4 by ring] at qF
  refine qF.congr' ?_
  have hu_ne:∀ᶠ n:ℕ in atTop,r.f.eval (n:ℂ)/r.g.eval (n:ℂ) ≠ 0:=by
   filter_upwards [qa.eventually_ne qk] with n hn h0;apply hn;simp[h0]
  filter_upwards [hu_ne] with n hun;dsimp only;set u:=r.f.eval (n:ℂ)/r.g.eval (n:ℂ)
  have qq:(u^2-2)^2=u^4*(1-2*u⁻¹ ^ 2)^2:=by field_simp[hun]
  have qr:4*(u^3+4*u^2+2*u)=u^3*(4*(1+4*u⁻¹ + 2*u⁻¹ ^ 2)):=by
   field_simp[hun]
  rw[qq,qr,show u^4=u^3*u by ring,mA0 (u^3),mul_div_mul_left _ _ (w0 3 hun)]
  change u/(n:ℂ)^m*(_/_)=(u*_)/_/(n:ℂ)^m;ring
 have qi:Tendsto (fun n:ℕ =>
  let x:ℂ:=(n:ℂ);let x₂:ℂ:=(x^2-2)^2/(4*(x^3+4*x^2+2*x))
  (r.f.eval x₂/r.g.eval x₂)/x^m) atTop (nhds (a/4^m)):=by
  let df:=r.f.natDegree;let dg:=r.g.natDegree
  have qc:Tendsto (fun n:ℕ =>
   (((n:ℂ)^2-2)^2/(4*((n:ℂ)^3+4*(n:ℂ)^2+2*(n:ℂ))))⁻¹)
   atTop (nhds 0):=by
   have hp:((X^2-C 2)^2:Px) ≠ 0:=by
    intro hc;have:=gC (eval 0) hc;norm_num at this
   have zC:((X^2-C (2:ℂ))^2:Px).natDegree=4:=by compute_degree!
   have zE:(C (4:ℂ)*gE).natDegree ≤ 3 :=(nM (4:ℂ) gE).trans bM.le
   have hle:(C (4:ℂ)*gE).natDegree ≤ ((X^2-C (2:ℂ))^2).natDegree:=by omega
   have h1:=c7 hp hle;have z4:(C (4:ℂ)*gE).coeff ((X^2-C (2:ℂ))^2).natDegree=0 :=cZ (by omega)
   rw[z4,zero_div] at h1
   refine h1.congr (fun n => ?_)
   simp[cd,inv_div]
  have q7:Tendsto (fun n:ℕ =>
   (((n:ℂ)^2-2)^2/(4*((n:ℂ)^3+4*(n:ℂ)^2+2*(n:ℂ))))/(n:ℂ))
   atTop (nhds (1/4)):=by
   have hq:(C (4:ℂ)*gE*X) ≠ 0 :=m0 (m0 (by simp) bQ) X_ne_zero
   have qT:(C (4:ℂ)*gE*X).natDegree=4:=by
    rw[nU (m0 (by simp) bQ) X_ne_zero,natDegree_C_mul (by norm_num:(4:ℂ) ≠ 0),bM,nX]
   have zw:((X^2-C (2:ℂ))^2:Px).natDegree=4:=by compute_degree!
   have h1:=c7 (p:=(X^2-C (2:ℂ))^2) hq (by omega)
   have zu:((X^2-C 2)^2:Px).coeff 4=1:=by
    rw[← zw,← leadingCoeff,leadingCoeff_pow]
    have:(X^2-C 2:Px).leadingCoeff=1:=by
     rw[leadingCoeff,show (X^2-C 2:Px).natDegree=2 by compute_degree!];simp
    rw[this,one_pow]
   have z3:(C (4:ℂ)*gE*X).leadingCoeff=4:=by
    rw[leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_C,fr,leadingCoeff_X];norm_num
   rw[qT,zu,z3] at h1
   exact h1.congr (fun n=>by simp[cd,div_div])
  have q6:∀ (p:Px),p ≠ 0 → Tendsto (fun n:ℕ =>
    let z:=(((n:ℂ)^2-2)^2 /(4*((n:ℂ)^3+4*(n:ℂ)^2+2*(n:ℂ))))⁻¹
    ∑ i ∈ Finset.range (p.natDegree+1),p.coeff i*z^(p.natDegree-i))
    atTop (nhds p.leadingCoeff):=by
   intro p _
   have:p.leadingCoeff = ∑ i ∈ Finset.range (p.natDegree+1),
    if i=p.natDegree then p.coeff p.natDegree else 0:=by
    rw[Finset.sum_ite_eq',if_pos (fR.mpr (Nat.lt_succ_self _))];rfl
   rw[this]
   refine tendsto_finsetSum _ (fun i hi => ?_)
   have z0:i ≤ p.natDegree:=nS.mp (fR.mp hi)
   by_cases he:i=p.natDegree
   · subst he;simp
   · simp only[he,↓reduceIte]
     simpa [zero_pow (by omega:p.natDegree-i ≠ 0)] using
      (qc.pow (p.natDegree-i)).const_mul (p.coeff i)
  have qO:=((q6 r.f hf).div (q6 r.g r.g_ne)
   (lN.mpr r.g_ne)).mul (q7.pow m)
  have qL:a/(4:ℂ)^m=(r.f.leadingCoeff/r.g.leadingCoeff)*(1/4:ℂ)^m:=by
   dsimp only[a];rw[one_div,inv_pow,div_eq_mul_inv]
  rw[qL]
  refine qO.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 2,
   q7.eventually (oN.mem_nhds (by norm_num:(1/4:ℂ) ≠ 0))] with n hn hxr
  dsimp only at hxr ⊢;set x₂:=((n:ℂ)^2-2)^2/(4*((n:ℂ)^3+4*(n:ℂ)^2+2*(n:ℂ)))
  have hnc:(n:ℂ) ≠ 0:=Nat.cast_ne_zero.mpr (by omega)
  have q3:x₂ ≠ 0:=fun h0=>hxr (by rw[h0,zero_div])
  have hsum:∀ p:Px,(∑ i ∈ Finset.range (p.natDegree+1),p.coeff i*(x₂⁻¹)^(p.natDegree-i)) *
    x₂^p.natDegree=p.eval x₂:=by
   intro p;rw[Finset.sum_mul,eval_eq_sum_range]
   refine fG rfl (fun i hi => ?_)
   have z0:i ≤ p.natDegree:=nS.mp (fR.mp hi);rw[mA0,inv_pow]
   have:x₂^p.natDegree=x₂^(p.natDegree-i)*x₂^i:=by
    rw[← pD];congr 1;omega
   rw[this,inv_mul_cancel_left₀ (w0 _ q3)]
  change ((∑ i ∈ Finset.range (r.f.natDegree+1),r.f.coeff i*x₂⁻¹ ^ (r.f.natDegree-i)) /
   (∑ i ∈ Finset.range (r.g.natDegree+1),r.g.coeff i*x₂⁻¹ ^ (r.g.natDegree-i))) *
   (x₂/(n:ℂ))^m=(r.f.eval x₂/r.g.eval x₂)/(n:ℂ)^m
  rw[div_pow,← hsum r.f,← hsum r.g,zp,pD];have h1:=w0 r.g.natDegree q3;have h2:=w0 m q3
  have h3:=w0 m hnc;field_simp[h1,h2,h3]
 have qN:Tendsto (fun n:ℕ =>
  let x:ℂ:=(n:ℂ);let x₂:ℂ:=(x^2-2)^2/(4*(x^3+4*x^2+2*x))
  (r.f.eval x₂/r.g.eval x₂)/x^m) atTop (nhds (a/4)) :=
  qo.congr' (by filter_upwards [h2α] with n hn;dsimp only;rw[hn])
 have qb:a/(4:ℂ)^m=a/4:=tendsto_nhds_unique qi qN
 have zv:(4:ℂ)^m=4:=by
  have z2:(4:ℂ)^m ≠ 0:=w0 m (by norm_num);rw[div_eq_div_iff z2 (by norm_num)] at qb
  exact mL qk (by linear_combination -qb)
 have zD:m=1:=by
  by_contra zj
  have zy:2 ≤ m:=by omega
  have zd:(4:ℝ)^m=4:=by exact_mod_cast zv
  have:(16:ℝ) ≤ (4:ℝ)^m:=by
   calc (16:ℝ)=(4:ℝ)^2:=by norm_num
     _ ≤ (4:ℝ)^m:=pow_le_pow_right₀ (by norm_num) zy
  linarith
 have zo:r.f.natDegree=r.g.natDegree+1:=by omega
 refine ⟨zo,?_⟩
 let Qp:=r.f^3+C 4*r.f^2*r.g+C 2*r.f*r.g^2
 have qW:Qp.natDegree=3*r.f.natDegree:=by
  have h1:(r.f^3).natDegree=3*r.f.natDegree:=natDegree_pow r.f 3
  have h2:(C 4*r.f^2*r.g+C 2*r.f*r.g^2).natDegree < 3*r.f.natDegree:=by
   refine lt_of_le_of_lt (nL _ _) (max_lt ?_ ?_)
   · refine lt_of_le_of_lt nK ?_
     have:=lT (nM (4:ℂ) (r.f^2)) nP0;omega
   · refine lt_of_le_of_lt nK ?_
     have:=nM (2:ℂ) r.f;have := @nP0 _ _ r.g 2;omega
  have zr:Qp=r.f^3+(C 4*r.f^2*r.g+C 2*r.f*r.g^2):=by dsimp[Qp];ring
  rw[zr,natDegree_add_eq_left_of_natDegree_lt (by omega),h1]
 have hQne:Qp ≠ 0:=fun h0=>by
  have:0 < 3*r.f.natDegree:=by omega
  rw[← qW,h0,natDegree_zero] at this;omega
 have hdeg:=gC natDegree q8
 rw[nU (m0 bQ (w0 2 hh)) (w0 3 r.g_ne),nU bQ (w0 2 hh),nU (w0 2 r.k_ne) hQne,
  bM,natDegree_pow,natDegree_pow,natDegree_pow,qW] at hdeg
 omega
lemma gc {α : AE a5.Point} (q3 q1:CleanRep α) :
 q3.f.natDegree=q1.f.natDegree ∧ q3.g.natDegree=q1.g.natDegree:=by
 classical
 have q4:q3.f*q1.g=q1.f*q3.g:=by
  rw[← sZ]
  refine b6 (S:=q3.S ∪ q1.S) (fun x hx => ?_)
  simp only[Finset.mem_union,not_or] at hx;obtain ⟨y,hy⟩:=ae x
  obtain ⟨q9,_,_,hα₁⟩:=q3.spec x y hy hx.1;obtain ⟨q7,_,_,hα₂⟩:=q1.spec x y hy hx.2
  have q8:=(cr (hα₁.symm.trans hα₂)).1;simp only[eS,eV];field_simp[q9,q7] at q8
  linear_combination q8
 have qc:q3.g ∣ q1.g:=q3.fg_cop.symm.dvd_of_dvd_mul_left ⟨q1.f,by linear_combination q4⟩
 have qa:q1.g ∣ q3.g:=q1.fg_cop.symm.dvd_of_dvd_mul_left ⟨q3.f,by linear_combination -q4⟩
 have qb:q3.g.natDegree=q1.g.natDegree :=
  le_antisymm (natDegree_le_of_dvd qc q1.g_ne) (natDegree_le_of_dvd qa q3.g_ne)
 by_cases q5:q3.f=0
 · have q6:q1.f=0:=by simp[q5] at q4;exact q4.resolve_right q3.g_ne
   simp[q5,q6,qb]
 · have q6:q1.f ≠ 0:=fun h0=>by simp[h0] at q4;exact q5 (q4.resolve_right q1.g_ne)
   have qd:=gC natDegree q4;rw[nU q5 q1.g_ne,nU q6 q3.g_ne,qb] at qd;exact ⟨by omega,qb⟩
noncomputable def gD:CleanRep (1:AE a5.Point) where
 f:=X
 g:=1
 h:=1
 k:=1
 g_ne:=one_ne_zero
 k_ne:=one_ne_zero
 fg_cop:=isCoprime_one_right
 hk_cop:=isCoprime_one_right
 S := ∅
 spec x y heq _:=by simp only[eO,ne_eq,one_ne_zero,not_false_eq_true,eX,
  div_one,mO,true_and];exact ⟨heq,rfl⟩
noncomputable def c0:CleanRep a9 where
 f := -(X^2+C 4*X+C 2)
 g:=C 2*X
 h := -(X^2-C 2)
 k:=C (2*w)*X^2
 g_ne:=m0 (by simp) X_ne_zero
 k_ne:=m0 (by simp[bP]) (w0 2 X_ne_zero)
 fg_cop:=bc.mpr fun z=>by
  by_contra h;push Not at h
  have hz:z=0:=by simpa using h.2
  rcases h with ⟨hh1,_⟩;subst hz;norm_num at hh1
 hk_cop:=by
  have hw:=bP
  refine ⟨C (1/2:ℂ),C ((4*w)⁻¹),?_⟩
  have hc:C ((4*w)⁻¹)*(C (2*w)*X^2)=C (1/2:ℂ)*X^2:=by
   rw[← mA0,← C_mul];congr 1;field_simp[hw];ring
  rw[hc]
  ext n;rcases n with _ | _ | _ | n <;> simp[coeff_one,coeff_X_pow]
 S:={0}
 spec x y heq hx:=by
  have hx0:x ≠ 0:=Finset.notMem_singleton.mp hx
  have hgx:(C (2:ℂ)*X).eval x ≠ 0:=by simp[hx0]
  have hkx:(C (2*w)*X^2).eval x ≠ 0:=by simp[hx0,bP]
  have hfx:(-(X^2+C (4:ℂ)*X+C 2)).eval x/(C (2:ℂ)*X).eval x=aE x:=by
   simp[aE]
  have hhx:y*(-(X^2-C (2:ℂ))).eval x/(C (2*w)*X^2).eval x=aT x y:=by
   simp[aT];ring
  refine ⟨hgx,hkx,by rw[hfx,hhx];exact bw heq hx0,?_⟩
  change ar (aI x y heq)=_;rw[aq heq hx0];exact aC hfx.symm hhx.symm
noncomputable def fg {α : AE a5.Point} (r:CleanRep α) :
 CleanRep (-α) where
 f:=r.f
 g:=r.g
 h := -r.h
 k:=r.k
 g_ne:=r.g_ne
 k_ne:=r.k_ne
 fg_cop:=r.fg_cop
 hk_cop:=r.hk_cop.neg_left
 S:=r.S
 spec x y heq hx:=by
  obtain ⟨hgx,hkx,heq',hP⟩:=r.spec x y heq hx
  refine ⟨hgx,hkx,by simp only[eG];linear_combination heq',?_⟩
  change -α (aI x y heq)=_;rw[hP,bn];exact aC rfl (by simp;ring)
noncomputable def cy:CleanRep (2:AE a5.Point) where
 f:=(X^2-C 2)^2
 g:=C 4*gE
 h:=X^6+C 8*X^5+C 10*X^4-C 20*X^2-C 32*X-C 8
 k:=C 8*gE^2
 g_ne:=m0 (by simp) bQ
 k_ne:=m0 (by simp) (w0 2 bQ)
 fg_cop:=by
  rw[bc];intro z;simp only[eW,eS,eX,eC,eV,cd];by_contra h;push Not at h;rcases h with ⟨hh1,hh2⟩
  have hz2:z^2=2:=sZ.mp ((wZ (by norm_num:2 ≠ 0)).mp hh1)
  have hgz:4*(z+2)=0:=by
   have h2:=(mZ.mp hh2).resolve_left (by norm_num:(4:ℂ) ≠ 0)
   calc 4*(z+2)=z*z^2+4*z^2+2*z:=by rw[hz2];ring
     _=0:=by linear_combination h2
  have hz:z = -2:=by linear_combination (1/4:ℂ)*hgz
  rw[hz] at hz2;norm_num at hz2
 hk_cop:=by
  rw[bc];intro z;simp only[eS,eD,eV,eW,eX,eC,cd];by_contra h;push Not at h
  have hgz:z^3+4*z^2+2*z=0 :=(wZ (by norm_num:2 ≠ 0)).mp ((mZ.mp h.2).resolve_left (by norm_num))
  have hfac : -(3*z^2+8*z+2)*(z^2-2)^2=0:=by
   calc -(3*z^2+8*z+2)*(z^2-2)^2
           = (z^6+8*z^5+10*z^4-20*z^2-32*z-8) - (4*z*(3*z^2+8*z+2)-8*(z^3+4*z^2+2*z)) *
             (z^3+4*z^2+2*z):=by ring
     _=0:=by rw[h.1,hgz];ring
  rcases mZ.mp hfac with hd0 | hz2
  · rcases bW hgz with rfl | rfl | rfl
    · norm_num at hd0
    · have hs:s2=1:=by linear_combination (1/4:ℂ)*(hd0+3*bZ)
      have:=bZ;rw[hs] at this;norm_num at this
    · have hs:s2 = -1:=by linear_combination -(1/4:ℂ)*(hd0+3*bZ)
      have:=bZ;rw[hs] at this;norm_num at this
  · have hsq:z^2=2:=sZ.mp ((wZ (by norm_num:2 ≠ 0)).mp hz2)
    have hz:z = -2:=by
     have:4*(z+2)=0:=by
      calc 4*(z+2)=z*z^2+4*z^2+2*z:=by rw[hsq];ring
        _=0:=by linear_combination hgz
     linear_combination (1/4:ℂ)*this
    rw[hz] at hsq;norm_num at hsq
 S:={0,-2+s2,-2-s2}
 spec x y heq hx:=by
  simp only[fI,fS,not_or] at hx
  have hgx_ne:x^3+4*x^2+2*x ≠ 0:=fun hc=>by
   rcases bW hc with h | h | h
   · exact hx.1 h
   · exact hx.2.1 h
   · exact hx.2.2 h
  have hy_ne:y ≠ 0:=fun h0=>hgx_ne (by rw[← heq,h0];norm_num)
  obtain ⟨h₃,h2P⟩:=bv heq hy_ne
  have hfx:(((X:Px)^2-C (2:ℂ))^2).eval x/(C (4:ℂ)*gE).eval x =((3*x^2+8*x+2)/(2*y))^2-4-2*x:=by
   rw[dB heq hy_ne];simp[cd]
  have hfy:y*((X:Px)^6+C (8:ℂ)*X^5+C 10*X^4 - C 20*X^2-C 32*X-C 8).eval x/(C (8:ℂ)*gE^2).eval x =
   ((3*x^2+8*x+2)/(2*y)) *(x-(((3*x^2+8*x+2)/(2*y))^2-4-2*x))-y:=by
   rw[← hfx]
   have hnum_ev:((X:Px)^6+C (8:ℂ)*X^5+C 10*X^4 - C 20*X^2-C 32*X-C 8).eval x =
    x^6+8*x^5+10*x^4-20*x^2-32*x-8:=by simp
   have hden_ev:(C (8:ℂ)*gE^2).eval x=8*(x^3+4*x^2+2*x)^2:=by
    simp[cd]
   have hfx_ev:(((X:Px)^2-C (2:ℂ))^2).eval x/(C (4:ℂ)*gE).eval x =
    (x^2-2)^2/(4*(x^3+4*x^2+2*x)):=by simp[cd]
   rw[hnum_ev,hden_ev,hfx_ev];set G:=x^3+4*x^2+2*x
   have hsub1:x-(x^2-2)^2/(4*G) =(4*x*G-(x^2-2)^2)/(4*G):=by field_simp[hgx_ne]
   have hd1:8*G^2 ≠ 0:=m0 (by norm_num) (w0 2 hgx_ne)
   have hd2:2*y*(4*G) ≠ 0 :=m0 (m0 (by norm_num) hy_ne) (m0 (by norm_num) hgx_ne)
   rw[hsub1,div_mul_div_comm,div_sub' hd2,div_eq_div_iff hd1 hd2];have hy2:y^2=G:=heq
   ring_nf;rw[hy2];dsimp only[G];ring
  refine ⟨by simp[cd,hgx_ne],by simp[cd,hgx_ne],by rwa[hfx,hfy],?_⟩
  change aI x y heq+aI x y heq=_;rw[h2P];exact aC hfx.symm hfy.symm
noncomputable def dj (p:Px) (d:ℕ) (f g:Px):Px := ∑ i ∈ Finset.range (d+1),C (p.coeff i)*f^i*g^(d-i)
lemma cs (p:Px) {d:ℕ} (hp:p.natDegree ≤ d) (f g:Px) {x:ℂ}
 (q1:g.eval x ≠ 0) :
 (dj p d f g).eval x=p.eval (f.eval x/g.eval x)*(g.eval x)^d:=by
 rw[dj,eval_finsetSum,eval_eq_sum_range' (Nat.lt_succ_of_le hp),Finset.sum_mul]
 refine fG rfl (fun i hi => ?_)
 have q4:i ≤ d:=nS.mp (fR.mp hi);simp only[eV,eC,eW,div_pow,mA0];congr 1
 have:(g.eval x)^d=(g.eval x)^i*(g.eval x)^(d-i):=by
  rw[← pD];congr 1;omega
 have q3:=w0 i q1;field_simp[q3];rw[this];ring
lemma g1 {p f g:Px} (hp:p ≠ 0) (_:f ≠ 0) (_:g ≠ 0)
 (hfg:g.natDegree < f.natDegree) :
 (dj p p.natDegree f g).natDegree=p.natDegree*f.natDegree:=by
 let d:=p.natDegree
 by_cases hd0:d=0
 · simp[dj,d,hd0,natDegree_C]
 have q1:dj p d f g =(∑ i ∈ Finset.range d,C (p.coeff i)*f^i*g^(d-i)) +C p.leadingCoeff*f^d:=by
  unfold dj;rw[Finset.sum_range_succ,Nat.sub_self,pow_zero,mO];rfl
 have q3:(C p.leadingCoeff*f^d).natDegree=d*f.natDegree:=by
  rw[natDegree_C_mul (lN.mpr hp),natDegree_pow]
 have q4:1 ≤ d*f.natDegree:=Nat.mul_pos (by omega) (by omega)
 have q7:(∑ i ∈ Finset.range d,C (p.coeff i)*f^i*g^(d-i)).natDegree <d*f.natDegree:=by
  refine lt_of_le_of_lt
   (natDegree_sum_le_of_forall_le _ _ (n:=d*f.natDegree-1) (fun i hi => ?_)) (by omega)
  have q5:i < d:=fR.mp hi
  refine lT nK ?_
  have h1:(C (p.coeff i)*f^i).natDegree ≤ i*f.natDegree :=(nM _ _).trans nP0
  have h2:(g^(d-i)).natDegree ≤ (d-i)*(f.natDegree-1) :=nP0.trans (Nat.mul_le_mul_left _ (by omega))
  have q6:1 ≤ f.natDegree:=by omega
  have:i*f.natDegree+(d-i)*(f.natDegree-1) ≤ d*f.natDegree-1:=by
   zify [q6,le_of_lt q5,q4];nlinarith
  omega
 rw[q1,aC0,natDegree_add_eq_left_of_natDegree_lt (by rwa[q3]),q3]
lemma gY {p q:Px} {d:ℕ} (hp:p.natDegree ≤ d) (hq:q.natDegree ≤ d)
 (q3:p.coeff d ≠ 0 ∨ q.coeff d ≠ 0) (hpq:IsCoprime p q)
 {f g:Px} (hfg:IsCoprime f g) :
 IsCoprime (dj p d f g) (dj q d f g):=by
 rw[bc];intro z
 by_cases q1:g.eval z=0
 · have q4:f.eval z ≠ 0:=by
    have:=(bc).mp hfg z;exact this.resolve_right (not_not.mpr q1)
   have q5:∀ r:Px,(dj r d f g).eval z=r.coeff d*(f.eval z)^d:=by
    intro r;simp only[dj,eval_finsetSum,eV,eC,eW];rw[Finset.sum_range_succ,Nat.sub_self,pow_zero,mO]
    have h0 : ∑ i ∈ Finset.range d,r.coeff i*f.eval z^i*g.eval z^(d-i)=0 :=
     Finset.sum_eq_zero fun i hi=>by
      have:d-i ≠ 0:=by have:=fR.mp hi;omega
      rw[q1,zero_pow this,mZ0]
    rw[h0,zA]
   rw[q5 p,q5 q];rcases q3 with h1 | h2
   · exact Or.inl (m0 h1 (w0 d q4))
   · exact Or.inr (m0 h2 (w0 d q4))
 · rw[cs p hp f g q1,cs q hq f g q1];have:=(bc).mp hpq (f.eval z/g.eval z);rcases this with h1 | h2
   · exact Or.inl (m0 h1 (w0 d q1))
   · exact Or.inr (m0 h2 (w0 d q1))
lemma dY {α β : AE a5.Point} (hα : α ≠ 0) (hβ : β ≠ 0)
 (q3:CleanRep α) (q1:CleanRep β) :
 ∃ q5:CleanRep (α * β),q5.f.natDegree=q3.f.natDegree*q1.f.natDegree:=by
 classical
 have qk:=bT hα q3;have qx:=bT hβ q1;have qG:=cE hα q3;obtain ⟨qH,qB⟩:=bB hα q3
 obtain ⟨qJ,_⟩:=bB hβ q1;let qb:=q3.f.natDegree;let q8:=dj q3.f qb q1.f q1.g
 let q7:=dj q3.g qb q1.f q1.g
 have q6:q7 ≠ 0:=by
  intro h0;obtain ⟨z,hz⟩:=b5 (q1.g.roots.toFinset ∪ q3.g.roots.toFinset)
  have qf:∀ s ∈ q3.g.roots.toFinset,q1.f-C s*q1.g ≠ 0:=fun s _ hc=>by
   have:q1.f.natDegree ≤ q1.g.natDegree:=by
    rw[sZ.mp hc];exact lT (nM _ _) le_rfl
   omega
  let B:=q1.g.roots.toFinset ∪
   q3.g.roots.toFinset.biUnion (fun s=>(q1.f-C s*q1.g).roots.toFinset)
  obtain ⟨x,hx⟩:=b5 B
  simp only[B,Finset.mem_union,fU0,mT,rP q1.g_ne,rP q3.g_ne,IsRoot,not_or,not_exists,not_and] at hx
  have qA:q3.g.natDegree ≤ qb:=by dsimp[qb];omega
  have qq:=cs q3.g qA q1.f q1.g hx.1;change q7.eval x=_ at qq;rw[h0,eZ] at qq
  have qw:=(mZ.mp qq.symm).resolve_right (w0 qb hx.1);apply hx.2 _ qw
  rw[rP (qf _ (by simp[rP q3.g_ne,IsRoot,qw])),IsRoot]
  simp only[eS,eV,eC,div_mul_cancel₀ _ hx.1,sub_self]
 have qj:IsCoprime q8 q7 :=gY le_rfl (by omega) (Or.inl (lN.mpr qk)) q3.fg_cop q1.fg_cop
 have ql:q8.natDegree=q3.f.natDegree*q1.f.natDegree :=g1 qk qx q1.g_ne (by omega)
 let m₁:=q3.k.natDegree;let h₃:=q1.h*dj q3.h m₁ q1.f q1.g;let qh:=q1.k*dj q3.k m₁ q1.f q1.g
 have q9:qh ≠ 0:=by
  refine m0 q1.k_ne (fun h0 => ?_)
  have qf:∀ s ∈ q3.k.roots.toFinset,q1.f-C s*q1.g ≠ 0:=fun s _ hc=>by
   have:q1.f.natDegree ≤ q1.g.natDegree:=by
    rw[sZ.mp hc];exact lT (nM _ _) le_rfl
   omega
  let B:=q1.g.roots.toFinset ∪
   q3.k.roots.toFinset.biUnion (fun s=>(q1.f-C s*q1.g).roots.toFinset)
  obtain ⟨x,hx⟩:=b5 B
  simp only[B,Finset.mem_union,fU0,mT,rP q1.g_ne,rP q3.k_ne,IsRoot,not_or,not_exists,not_and] at hx
  have qq:=cs q3.k le_rfl q1.f q1.g hx.1;rw[h0,eZ] at qq
  have qy:=(mZ.mp qq.symm).resolve_right (w0 m₁ hx.1);apply hx.2 _ qy
  rw[rP (qf _ (by simp[rP q3.k_ne,IsRoot,qy])),IsRoot]
  simp only[eS,eV,eC,div_mul_cancel₀ _ hx.1,sub_self]
 let qi:Finset ℂ:=q1.S ∪
  q3.S.biUnion (fun s=>(q1.f-C s*q1.g).roots.toFinset)
 have qg:∀ s:ℂ,q1.f-C s*q1.g ≠ 0:=fun s hc=>by
  have:q1.f.natDegree ≤ q1.g.natDegree:=by
   rw[sZ.mp hc];exact lT (nM _ _) le_rfl
  omega
 obtain ⟨q5⟩:=ek (α := α * β) ⟨q8,0,q7⟩ ⟨0,h₃,qh⟩ q6 q9 qi
  (fun x y heq hx hgx₃ hkx₃=>by
   simp only[qi,Finset.mem_union,fU0,mT,not_or,not_exists,not_and] at hx
   obtain ⟨q4,qn,qc,hβP⟩:=q1.spec x y heq hx.1
   have qC:q1.f.eval x/q1.g.eval x ∉ q3.S:=fun hs =>
    hx.2 _ hs ((rP (qg _)).mpr (by
     simp[IsRoot,div_mul_cancel₀ _ q4]))
   obtain ⟨qD,qp,qF,hαP⟩:=q3.spec _ _ qc qC
   have qr:RatCoord.eval ⟨q8,0,q7⟩ x y =
    q3.f.eval (q1.f.eval x/q1.g.eval x)/q3.g.eval (q1.f.eval x/q1.g.eval x):=by
    simp only[RatCoord.eval,eZ,zM0,aZ,q8,q7]
    rw[cs q3.f le_rfl q1.f q1.g q4,cs q3.g (by omega) q1.f q1.g q4,mul_div_mul_right _ _ (w0 qb q4)]
   have qt:RatCoord.eval ⟨0,h₃,qh⟩ x y =
    (y*q1.h.eval x/q1.k.eval x)*q3.h.eval (q1.f.eval x/q1.g.eval x) /
     q3.k.eval (q1.f.eval x/q1.g.eval x):=by
    simp only[RatCoord.eval,eZ,zA,h₃,qh,eV]
    rw[cs q3.h (by omega) q1.f q1.g q4,cs q3.k le_rfl q1.f q1.g q4];have hp:=w0 m₁ q4
    field_simp[qn,qp,hp];ring
   refine ⟨by rwa[qr,qt],?_⟩
   show α (β (aI x y heq))=_
   rw[hβP,hαP];exact aC qr.symm qt.symm)
 have qe:q5.f*q7=q8*q5.g:=by
  rw[← sZ]
  refine b6 (S:=q5.S ∪ qi ∪ q7.roots.toFinset ∪ qh.roots.toFinset)
   (fun x hx => ?_)
  simp only[Finset.mem_union,mT,rP q6,rP q9,IsRoot,not_or] at hx
  rcases hx with ⟨⟨⟨hxr₃,hxS₃⟩,hgx₃⟩,_⟩;obtain ⟨y,hy⟩:=ae x;obtain ⟨qo,_,_,qu⟩:=q5.spec x y hy hxr₃
  simp only[qi,Finset.mem_union,fU0,mT,not_or,not_exists,not_and] at hxS₃
  obtain ⟨q4,_,qc,hβP⟩:=q1.spec x y hy hxS₃.1
  have qC:q1.f.eval x/q1.g.eval x ∉ q3.S:=fun hs =>
   hxS₃.2 _ hs ((rP (qg _)).mpr (by simp[IsRoot,div_mul_cancel₀ _ q4]))
  obtain ⟨_,_,_,hαP⟩:=q3.spec _ _ qc qC;have qI:(α * β) (aI x y hy) = α (β (aI x y hy)):=rfl
  rw[qu,hβP,hαP] at qI;have qm:=(cr qI).1
  have qz:q8.eval x/q7.eval x =
   q3.f.eval (q1.f.eval x/q1.g.eval x)/q3.g.eval (q1.f.eval x/q1.g.eval x):=by
   rw[cs q3.f le_rfl q1.f q1.g q4,cs q3.g (by omega) q1.f q1.g q4,mul_div_mul_right _ _ (w0 qb q4)]
  rw[← qz] at qm;simp only[eS,eV];field_simp[qo,hgx₃] at qm;linear_combination qm
 have qN:q5.g ∣ q7:=q5.fg_cop.symm.dvd_of_dvd_mul_left ⟨q8,by linear_combination qe⟩
 have qK:q7 ∣ q5.g:=qj.symm.dvd_of_dvd_mul_left ⟨q5.f,by linear_combination -qe⟩
 have qL:q5.g.natDegree=q7.natDegree :=
  le_antisymm (natDegree_le_of_dvd qN q6) (natDegree_le_of_dvd qK q5.g_ne)
 have qa:q8 ≠ 0:=fun h0=>by
  rw[h0,natDegree_zero] at ql
  have:1 ≤ q3.f.natDegree:=by omega
  have:1 ≤ q1.f.natDegree:=by omega
  nlinarith
 have qd:q5.f ≠ 0:=fun h0=>by
  simp[h0] at qe;exact qa (qe.resolve_right q5.g_ne)
 have qs:=gC natDegree qe;rw[nU qd q6,nU qa q5.g_ne,qL] at qs;exact ⟨q5,by omega⟩
lemma gF {fp gp fm gm D S N:Px}
 (qc:fp ≠ 0) (qe:gp ≠ 0) (qa:fm ≠ 0) (qf:gm ≠ 0)
 (hD:D ≠ 0) (hN:N ≠ 0) (q7:IsCoprime fp gp) (q8:IsCoprime fm gm)
 (h1:D*(fp*gm+fm*gp)=S*(gp*gm))
 (h2:D*(fp*fm)=N*(gp*gm)):fp*fm ∣ N:=by
 have qq:∀ z:ℂ,(fp*fm).rootMultiplicity z ≤ N.rootMultiplicity z:=by
  intro z
  have q1:∀ {a b:Px},a ≠ 0 → b ≠ 0 → IsCoprime a b →
   a.rootMultiplicity z=0 ∨ b.rootMultiplicity z=0:=by
   intro a b ha hb hc;by_contra h;push Not at h
   exact (bc.mp hc z).elim
    (fun h1=>h1 ((rootMultiplicity_pos ha).mp (Nat.pos_of_ne_zero h.1)))
    (fun h2=>h2 ((rootMultiplicity_pos hb).mp (Nat.pos_of_ne_zero h.2)))
  have qr:=q1 qc qe q7;have qo:=q1 qa qf q8;have qd:fp*fm ≠ 0:=m0 qc qa;have qj:gp*gm ≠ 0:=m0 qe qf
  rw[rootMultiplicity_mul qd];have ql:=gC (rootMultiplicity z) h2
  rw[rootMultiplicity_mul (m0 hD qd),rootMultiplicity_mul qd,
   rootMultiplicity_mul (m0 hN qj),rootMultiplicity_mul qj] at ql
  have q5:∀ {a1 b1 a2 b2:Px},a1 ≠ 0 → b1 ≠ 0 → a2 ≠ 0 → b2 ≠ 0 →
   a1.rootMultiplicity z=0 → 0 < b1.rootMultiplicity z →
   0 < a2.rootMultiplicity z → b2.rootMultiplicity z=0 →
   D*(a1*b2+a2*b1)=S*(b1*b2) →
   b1.rootMultiplicity z ≤ D.rootMultiplicity z:=by
   intro a1 b1 a2 b2 ha1 hb1 ha2 hb2 _ _ hpa2 h0b2 heq
   have qs:(a1*b2).eval z ≠ 0:=fun hz=>by
    have:=(rootMultiplicity_pos (m0 ha1 hb2)).mpr hz
    rw[rootMultiplicity_mul (m0 ha1 hb2)] at this;omega
   have qp:(a2*b1).eval z=0:=by
    rw[eV];exact mul_eq_zero_of_left ((rootMultiplicity_pos ha2).mp hpa2) _
   have q4:(a1*b2+a2*b1).eval z ≠ 0:=by rwa[eD,qp,aZ]
   have q3:a1*b2+a2*b1 ≠ 0:=fun h0=>q4 (by simp[h0])
   have q9:S ≠ 0:=fun h0=>by
    rw[h0,zM0] at heq;exact m0 hD q3 heq
   have qn:=gC (rootMultiplicity z) heq
   rw[rootMultiplicity_mul (m0 hD q3),rZ q4,aZ,rootMultiplicity_mul (m0 q9 (m0 hb1 hb2)),
    rootMultiplicity_mul (m0 hb1 hb2),h0b2,aZ] at qn
   omega
  rcases qr with qg | qk <;> rcases qo with qh | qi
  · omega
  · by_cases qk:gp.rootMultiplicity z=0
    · omega
    · by_cases qh:fm.rootMultiplicity z=0
      · omega
      · have:=q5 qc qe qa qf qg (by omega) (by omega) qi h1;omega
  · by_cases qg:fp.rootMultiplicity z=0
    · omega
    · by_cases qi:gm.rootMultiplicity z=0
      · omega
      · have qm:D*(fm*gp+fp*gm)=S*(gm*gp):=by
         rw[aC0 (fm*gp),mC gm gp];exact h1
        have:=q5 qa qf qc qe qh (by omega) (by omega) qk qm;omega
  · omega
 have qd:fp*fm ≠ 0:=m0 qc qa
 have hle:(fp*fm).roots ≤ N.roots:=Multiset.le_iff_count.mpr fun z=>by
  rw[count_roots,count_roots];exact qq z
 obtain ⟨q6,qb⟩:=Multiset.le_iff_exists_add.mp hle
 rw[(aS (fp*fm)).eq_prod_roots,(aS N).eq_prod_roots,qb,Multiset.map_add,Multiset.prod_add]
 refine ⟨C ((fp*fm).leadingCoeff⁻¹ * N.leadingCoeff)*(q6.map (fun a=>X-C a)).prod,?_⟩
 rw[map_mul]
 have hinv:C (fp*fm).leadingCoeff*C (fp*fm).leadingCoeff⁻¹ = 1:=by
  rw[← C_mul,mul_inv_cancel₀ (lN.mpr qd),C_1]
 calc C N.leadingCoeff*(((fp*fm).roots.map fun a=>X-C a).prod *(q6.map fun a=>X-C a).prod)
         = (C (fp*fm).leadingCoeff*C (fp*fm).leadingCoeff⁻¹)*C N.leadingCoeff *
          ((fp*fm).roots.map fun a=>X-C a).prod *
          (q6.map fun a=>X-C a).prod:=by rw[hinv,oM];ring
   _=_:=by ring
lemma ex {α β : AE a5.Point}
 (hα : α ≠ 0) (hβ : β ≠ 0) (hsum : α + β ≠ 0) (qn : α - β ≠ 0)
 (q1:CleanRep α) (q3:CleanRep β) :
 ∃ (rp:CleanRep (α + β)) (rm:CleanRep (α - β)),
  rp.f.natDegree+rm.f.natDegree ≤ 2*(q1.f.natDegree+q3.f.natDegree):=by
 classical
 have qi:q1.f*q3.g-q3.f*q1.g ≠ 0:=by
  intro h0;have qB:q1.f*q3.g=q3.f*q1.g:=sZ.mp h0
  have qY:(q1.h*q3.k-q3.h*q1.k)*(q1.h*q3.k+q3.h*q1.k)=0:=by
   refine b6 (S:=q1.S ∪ q3.S ∪ gE.roots.toFinset) (fun x hx => ?_)
   simp only[Finset.mem_union,mT,rP bQ,IsRoot,cd,not_or] at hx;obtain ⟨y,hy⟩:=ae x
   have zh:y^2 ≠ 0:=by rw[hy];exact hx.2
   obtain ⟨q5,q9,q8,_⟩:=q1.spec x y hy hx.1.1;obtain ⟨q6,qb,q7,_⟩:=q3.spec x y hy hx.1.2
   have z1:q1.f.eval x/q1.g.eval x=q3.f.eval x/q3.g.eval x:=by
    have:=gC (eval x) qB;simp only[eV] at this;field_simp[q5,q6];linear_combination this
   have qQ:(y*q1.h.eval x/q1.k.eval x)^2=(y*q3.h.eval x/q3.k.eval x)^2:=by
    rw[q8,z1,← q7]
   field_simp[q9,qb] at qQ
   have qo:=mL zh (by linear_combination qQ :
                      y^2*((q1.h.eval x*q3.k.eval x)^2-(q3.h.eval x*q1.k.eval x)^2)=y^2*0)
   simp only[eV,eS,eD];linear_combination qo
  rcases mZ.mp qY with hm | hp
  · apply qn
    have qh : α = β:=d4 (q1.S ∪ q3.S) (fun x y hy hx=>by
     simp only[Finset.mem_union,not_or] at hx;obtain ⟨q5,q9,_,qd⟩:=q1.spec x y hy hx.1
     obtain ⟨q6,qb,_,qe⟩:=q3.spec x y hy hx.2;rw[qd,qe];refine aC ?_ ?_
     · rw[div_eq_div_iff q5 q6];have:=gC (eval x) qB;simp only[eV] at this;linear_combination this
     · rw[div_eq_div_iff q9 qb];have:=gC (eval x) (sZ.mp hm);simp only[eV] at this
       linear_combination y*this)
    rw[qh,sub_self]
  · apply hsum
    have qh : α = -β:=d4 (q1.S ∪ q3.S) (fun x y hy hx=>by
     simp only[Finset.mem_union,not_or] at hx;obtain ⟨q5,q9,_,qd⟩:=q1.spec x y hy hx.1
     obtain ⟨q6,qb,_,qe⟩:=q3.spec x y hy hx.2;change α (aI x y hy) = -β (aI x y hy)
     rw[qd,qe,bn];refine aC ?_ ?_
     · rw[div_eq_div_iff q5 q6];have:=gC (eval x) qB;simp only[eV] at this;linear_combination this
     · rw[dI q9]
       have : -(y*q3.h.eval x/q3.k.eval x)*q1.k.eval x =
        -(y*q3.h.eval x*q1.k.eval x)/q3.k.eval x:=by ring
       rw[this,eq_div_iff qb];have:=gC (eval x) hp;simp only[eD,eV,eZ] at this
       linear_combination y*this)
    rw[qh,neg_add_cancel]
 have qr:∀ (γ : AE a5.Point) (r₂':CleanRep (γ - α)),
  r₂'.f=q3.f → r₂'.g=q3.g → Nonempty (CleanRep γ):=by
  intro γ r₂' hrf hrg;let q4:=q1.f*r₂'.g-r₂'.f*q1.g
  have qj:q4 ≠ 0:=by simp[q4,hrf,hrg,qi]
  let qc:=q1.h*r₂'.k-r₂'.h*q1.k;let dx:=q1.g*r₂'.g*(q1.k*r₂'.k*q4)^2
  let ax:=gE*(q1.g*r₂'.g)^3*qc^2 - (C 4*q1.g*r₂'.g+q1.f*r₂'.g+r₂'.f*q1.g)*(q1.k*r₂'.k*q4)^2
  let dy:=q1.k*r₂'.k*q4*dx;let ay:=qc*r₂'.g*(q1.f*dx-q1.g*ax)-q1.h*r₂'.k*q4*dx
  have hdx:dx ≠ 0:=m0 (m0 q1.g_ne r₂'.g_ne)
   (w0 2 (m0 (m0 q1.k_ne r₂'.k_ne) qj))
  have hdy:dy ≠ 0:=m0 (m0 (m0 q1.k_ne r₂'.k_ne) qj) hdx
  refine ek ⟨ax,0,dx⟩ ⟨0,ay,dy⟩ hdx hdy (q1.S ∪ r₂'.S)
   (fun x y heq hx hdx_ev hdy_ev => ?_)
  simp only[Finset.mem_union,not_or] at hx;obtain ⟨q5,q9,q8,qd⟩:=q1.spec x y heq hx.1
  obtain ⟨q6,qb,q7,qe⟩:=r₂'.spec x y heq hx.2
  have qa:q4.eval x ≠ 0:=fun h0=>hdx_ev (by simp[dx,h0])
  have qw:q1.f.eval x/q1.g.eval x ≠ r₂'.f.eval x/r₂'.g.eval x:=fun hc=>by
   apply qa;simp only[q4,eS,eV];field_simp[q5,q6] at hc;linear_combination hc
  obtain ⟨h₃,hadd⟩:=bg q8 q7 qw
  have qU:q1.f.eval x/q1.g.eval x-r₂'.f.eval x/r₂'.g.eval x ≠ 0 :=s0.mpr qw
  set L:=(y*q1.h.eval x/q1.k.eval x-y*r₂'.h.eval x/r₂'.k.eval x) /
   (q1.f.eval x/q1.g.eval x-r₂'.f.eval x/r₂'.g.eval x)
  have hL:L=y*qc.eval x*q1.g.eval x*r₂'.g.eval x /(q1.k.eval x*r₂'.k.eval x*q4.eval x):=by
   have ze:q4.eval x=q1.f.eval x*r₂'.g.eval x-r₂'.f.eval x*q1.g.eval x:=by
    simp[q4]
   have z7:qc.eval x=q1.h.eval x*r₂'.k.eval x-r₂'.h.eval x*q1.k.eval x:=by
    simp[qc]
   dsimp only[L]
   have z0:y*q1.h.eval x/q1.k.eval x-y*r₂'.h.eval x/r₂'.k.eval x =
    y*qc.eval x/(q1.k.eval x*r₂'.k.eval x):=by
    rw[z7];field_simp[q9,qb]
   have qX:q1.f.eval x/q1.g.eval x-r₂'.f.eval x/r₂'.g.eval x =
    q4.eval x/(q1.g.eval x*r₂'.g.eval x):=by
    rw[ze];field_simp[q5,q6]
   rw[z0,qX];field_simp[q5,q6,q9,qb,qa]
  have qp:RatCoord.eval ⟨ax,0,dx⟩ x y =L^2-4-q1.f.eval x/q1.g.eval x-r₂'.f.eval x/r₂'.g.eval x:=by
   rw[hL];simp only[RatCoord.eval,eZ,zM0,aZ,ax,dx,eS,eD,eV,eW,eC,cd,← heq]
   field_simp[q5,q6,q9,qb,qa];ring
  have qA:RatCoord.eval ⟨0,ay,dy⟩ x y =L*(q1.f.eval x/q1.g.eval x-RatCoord.eval ⟨ax,0,dx⟩ x y) -
    y*q1.h.eval x/q1.k.eval x:=by
   rw[hL];simp only[RatCoord.eval,eZ,zM0,aZ,zA]
   have zd:ay.eval x=qc.eval x*r₂'.g.eval x *(q1.f.eval x*dx.eval x-q1.g.eval x*ax.eval x) -
    q1.h.eval x*r₂'.k.eval x*q4.eval x*dx.eval x:=by simp[ay]
   have qT:dy.eval x=q1.k.eval x*r₂'.k.eval x*q4.eval x*dx.eval x:=by
    simp[dy]
   have qW:dx.eval x =q1.g.eval x*r₂'.g.eval x*(q1.k.eval x*r₂'.k.eval x*q4.eval x)^2:=by
    simp[dx]
   have qC:q1.f.eval x/q1.g.eval x-ax.eval x/dx.eval x =
    (q1.f.eval x*dx.eval x-q1.g.eval x*ax.eval x)/(q1.g.eval x*dx.eval x) :=
    div_sub_div _ _ q5 hdx_ev
   rw[zd,qT,qC]
   have z9:q1.k.eval x*r₂'.k.eval x*q4.eval x*dx.eval x ≠ 0 :=m0 (m0 (m0 q9 qb) qa) hdx_ev
   have z6:q1.k.eval x*r₂'.k.eval x*q4.eval x*(q1.g.eval x*dx.eval x) ≠ 0 :=
    m0 (m0 (m0 q9 qb) qa) (m0 q5 hdx_ev)
   rw[div_mul_div_comm,div_sub_div _ _ z6 q9,div_eq_div_iff z9 (m0 z6 q9),qW];ring
  refine ⟨by rw[qp] at qA;rwa[qp,qA],?_⟩
  have hγ : γ (aI x y heq) = α (aI x y heq)+(γ - α) (aI x y heq):=by
   change γ _ = α _+(γ _ - α _);abel
  rw[hγ,qd,qe,hadd];exact aC qp.symm (by rw[← qp];exact qA.symm)
 have qu:∀ {γ₁ γ₂:AE a5.Point},γ₁ = γ₂ → ∀ r:CleanRep γ₁,∃ r':CleanRep γ₂,r'.f=r.f ∧ r'.g=r.g:=by
  rintro _ _ rfl r;exact ⟨r,rfl,rfl⟩
 obtain ⟨qI,qK,qD⟩:=qu (show β = α + β - α by abel) q3;obtain ⟨rp⟩:=qr (α + β) qI qK qD
 obtain ⟨qP,qN,qJ⟩:=qu (show -β = α - β - α by abel) (fg q3);obtain ⟨rm⟩:=qr (α - β) qP qN qJ
 obtain ⟨z2,_⟩:=bB hα q1;obtain ⟨z3,_⟩:=bB hβ q3;obtain ⟨zj,_⟩:=bB hsum rp;obtain ⟨zi,_⟩:=bB qn rm
 let D:Px:=(q1.f*q3.g-q3.f*q1.g)^2
 let S:Px:=C 2*(q1.f*q3.g+q3.f*q1.g)*(q1.f*q3.f+C 2*q1.g*q3.g) +C 16*q1.f*q1.g*q3.f*q3.g
 let N:Px:=(q1.f*q3.f-C 2*q1.g*q3.g)^2
 have qH:D*(rp.f*rm.g+rm.f*rp.g)=S*(rp.g*rm.g) ∧ D*(rp.f*rm.f)=N*(rp.g*rm.g):=by
  let Bad:=q1.S ∪ q3.S ∪ rp.S ∪ rm.S ∪ (q1.f*q3.g-q3.f*q1.g).roots.toFinset
  have qt:∀ x:ℂ,x ∉ Bad → (D*(rp.f*rm.g+rm.f*rp.g)-S*(rp.g*rm.g)).eval x=0 ∧
   (D*(rp.f*rm.f)-N*(rp.g*rm.g)).eval x=0:=by
   intro x hx;simp only[Bad,Finset.mem_union,mT,rP qi,IsRoot,not_or] at hx
   rcases hx with ⟨⟨⟨⟨hx₁,hx₂⟩,hxp⟩,hxm⟩,qa⟩;obtain ⟨y,hy⟩:=ae x
   obtain ⟨q5,_,q8,qd⟩:=q1.spec x y hy hx₁;obtain ⟨q6,_,q7,qe⟩:=q3.spec x y hy hx₂
   obtain ⟨z5,_,_,zg⟩:=rp.spec x y hy hxp;obtain ⟨z4,_,_,za⟩:=rm.spec x y hy hxm
   set x₁:=q1.f.eval x/q1.g.eval x;set y₁:=y*q1.h.eval x/q1.k.eval x;set x₂:=q3.f.eval x/q3.g.eval x
   set y₂:=y*q3.h.eval x/q3.k.eval x
   have qx:x₁ ≠ x₂:=fun hc=>qa (by
    change q1.f.eval x/q1.g.eval x=q3.f.eval x/q3.g.eval x at hc;rw[div_eq_div_iff q5 q6] at hc
    simp only[eS,eV];linear_combination hc)
   have qs:x₁-x₂ ≠ 0:=s0.mpr qx;obtain ⟨_,qO⟩:=bg q8 q7 qx
   obtain ⟨_,qF⟩:=bg q8 (y₂ := -y₂) (by linear_combination q7) qx
   have qm:rp.f.eval x/rp.g.eval x =((y₁-y₂)/(x₁-x₂))^2-4-x₁-x₂:=by
    have:(α + β) (aI x y hy) = α (aI x y hy) + β (aI x y hy):=rfl
    rw[zg,qd,qe,qO] at this;exact (cr this).1
   have ql:rm.f.eval x/rm.g.eval x =((y₁ - -y₂)/(x₁-x₂))^2-4-x₁-x₂:=by
    have:(α - β) (aI x y hy) = α (aI x y hy) + -β (aI x y hy):=by
     change α _ - β _=_;abel
    rw[za,qd,qe,bn,qF] at this;exact (cr this).1
   have qg:(x₁-x₂)^2*(rp.f.eval x/rp.g.eval x+rm.f.eval x/rm.g.eval x) =
    2*(x₁+x₂)*(x₁*x₂+2)+16*x₁*x₂:=by
    rw[qm,ql];field_simp[qs];linear_combination 2*q8+2*q7
   have qf:(x₁-x₂)^2*((rp.f.eval x/rp.g.eval x)*(rm.f.eval x/rm.g.eval x)) =(x₁*x₂-2)^2:=by
    rw[qm,ql];field_simp[qs]
    have h12:y₁^2*y₂^2 =(x₁^3+4*x₁^2+2*x₁)*(x₂^3+4*x₂^2+2*x₂):=by rw[q8,q7]
    have zf:y₁^4=(x₁^3+4*x₁^2+2*x₁)^2:=by rw[← q8];ring
    have zc:y₂^4=(x₂^3+4*x₂^2+2*x₂)^2:=by rw[← q7];ring
    linear_combination zf+zc-2*h12 +(-2*(4+x₁+x₂)*(x₁-x₂)^2)*q8 +(-2*(4+x₁+x₂)*(x₁-x₂)^2)*q7
   dsimp only[x₁,x₂] at qg qf;constructor
   · simp only[D,S,eS,eD,eV,eW,eC];field_simp[q5,q6,z5,z4] at qg;linear_combination qg
   · simp only[D,N,eS,eV,eW,eC];field_simp[q5,q6,z5,z4] at qf;linear_combination qf
  exact ⟨sZ.mp (b6 fun x hx=>(qt x hx).1),sZ.mp (b6 fun x hx=>(qt x hx).2)⟩
 have qG:=bT hsum rp;have qL:=bT qn rm;have qS:=bT hα q1;have qR:=bT hβ q3
 have qq:N ≠ 0:=by
  refine w0 2 (fun h0 => ?_)
  have qV:q1.f*q3.f=C 2*q1.g*q3.g:=sZ.mp h0;have zb:=gC natDegree qV
  rw[nU qS qR,mA0,natDegree_C_mul (by norm_num:(2:ℂ) ≠ 0),nU q1.g_ne q3.g_ne] at zb;omega
 have qy:N.natDegree=2*(q1.f.natDegree+q3.f.natDegree):=by
  dsimp only[N];rw[natDegree_pow]
  have h1:(q1.f*q3.f).natDegree=q1.f.natDegree+q3.f.natDegree :=nU qS qR
  have h2:(C (2:ℂ)*q1.g*q3.g).natDegree < q1.f.natDegree+q3.f.natDegree:=by
   rw[mA0,natDegree_C_mul (by norm_num:(2:ℂ) ≠ 0),nU q1.g_ne q3.g_ne];omega
  rw[natDegree_sub_eq_left_of_natDegree_lt (by rwa[h1]),h1]
 have qz:rp.f*rm.f ∣ N :=gF qG rp.g_ne qL rm.g_ne (w0 2 qi) qq
   rp.fg_cop rm.fg_cop qH.1 qH.2
 have qk:=natDegree_le_of_dvd qz qq;rw[nU qG qL,qy] at qk;exact ⟨rp,rm,qk⟩
lemma fs:(2:AE a5.Point) ≠ 0:=by
 intro h0;obtain ⟨x,hx⟩:=b5 cy.S;obtain ⟨y,hy⟩:=ae x;obtain ⟨_,_,_,hP⟩:=cy.spec x y hy hx
 have q1:(2:AE a5.Point) (aI x y hy)=0:=by rw[h0];rfl
 exact cv _ _ _ (hP.symm.trans q1)
noncomputable def bE:Subring (AE a5.Point) where
 carrier:={α | an α}
 zero_mem':=Or.inl rfl
 one_mem':=Or.inr ⟨gD⟩
 neg_mem' {α} hα:=by
  by_cases h0 : α = 0
  · exact Or.inl (by rw[h0];ext;rfl)
  · rcases hα.resolve_left h0 with ⟨r⟩;exact Or.inr ⟨fg r⟩
 mul_mem' {α β} hα hβ:=by
  by_cases h1 : α = 0
  · subst h1;exact (zM0 β).symm ▸ Or.inl rfl
  by_cases h2 : β = 0
  · subst h2;exact (mZ0 α).symm ▸ Or.inl rfl
  rcases hα.resolve_left h1 with ⟨r₁⟩;rcases hβ.resolve_left h2 with ⟨r₂⟩
  obtain ⟨r₃,_⟩:=dY h1 h2 r₁ r₂;exact Or.inr ⟨r₃⟩
 add_mem' {α β} hα hβ:=by
  by_cases h1 : α = 0
  · subst h1;exact (zA β).symm ▸ hβ
  by_cases h2 : β = 0
  · subst h2;exact (aZ α).symm ▸ hα
  by_cases hs : α + β = 0
  · exact Or.inl hs
  obtain ⟨r₁⟩:=hα.resolve_left h1;obtain ⟨r₂⟩:=hβ.resolve_left h2
  by_cases hd : α - β = 0
  · have : α = β:=sZ.mp hd;subst this;have h2a : α + α = (2:AE a5.Point) * α:=eP α;rw[h2a]
    obtain ⟨r₃,_⟩:=dY fs h1 cy r₁;exact Or.inr ⟨r₃⟩
  obtain ⟨rp,_,_⟩:=ex h1 h2 hs hd r₁ r₂;exact Or.inr ⟨rp⟩
lemma c4 {α β : AE a5.Point} (hα : an α) (hβ : an β):an (α + β) :=bE.add_mem hα hβ
lemma cM {α β : AE a5.Point} (hα : an α) (hβ : an β):an (α - β) :=bE.sub_mem hα hβ
lemma ft {α : AE a5.Point} (hα : an α):an (-α) :=bE.neg_mem hα
lemma fu {α β : AE a5.Point} (hα : an α) (hβ : an β):an (α * β) :=bE.mul_mem hα hβ
lemma aX {α : AE a5.Point} (hα : an α) (n:ℤ):an (n • α) :=bE.zsmul_mem hα n
lemma cY:a9 ≠ 0:=by
 intro h0
 have:a9 Tp=0:=by rw[h0];rfl
 exact ee (fW.symm.trans this)
lemma gK:∀ α ∈ endRing a5,an α:=fun _ hα =>
 (Subring.closure_le (s:={β | IsAlgebraicEnd a5 β}) (t:=bE)).mpr
  (fun _ hβ => eL hβ) hα
noncomputable def bo (α : AE a5.Point):ℕ :=by classical
 exact if h : α ≠ 0 ∧ Nonempty (CleanRep α) then h.2.some.f.natDegree else 0
lemma c8:bo 0=0:=by simp[bo]
lemma bI {α : AE a5.Point} (hα : α ≠ 0) (r:CleanRep α) :
 bo α = r.f.natDegree:=by
 classical
 have h : α ≠ 0 ∧ Nonempty (CleanRep α):=⟨hα,⟨r⟩⟩;simp only[bo,dif_pos h];exact (gc h.2.some r).1
lemma fh {α : AE a5.Point} (hc:an α) (hα : α ≠ 0) :
 0 < bo α:=by
 obtain ⟨r⟩:=hc.resolve_left hα;rw[bI hα r];have:=(bB hα r).1;omega
lemma ey {α : AE a5.Point} (hc:an α) :
 bo α = 0 ↔ α = 0 :=
 ⟨fun h0=>by by_contra hne;have:=fh hc hne;omega,fun h=>by rw[h,c8]⟩
lemma d5:bo 1=1:=by
 have h1:(1:AE a5.Point) ≠ 0:=fun h0 =>
  ee (by change (1:AE a5.Point) T0=0;rw[h0];rfl)
 rw[bI h1 gD];exact nX
lemma fi:bo 2=4:=by
 rw[bI fs cy];change ((X^2-C (2:ℂ))^2).natDegree=4;compute_degree!
lemma cz:bo a9=2:=by
 rw[bI cY c0];change (-(X^2+C (4:ℂ)*X+C 2)).natDegree=2;rw[nG];compute_degree!
lemma fj {α : AE a5.Point} (hc:an α) :
 bo (-α)=bo α:=by
 by_cases hα : α = 0
 · rw[hα,show -(0:AE a5.Point)=0 by ext;rfl]
 obtain ⟨r⟩:=hc.resolve_left hα;rw[bI (g0.mpr hα) (fg r),bI hα r];rfl
lemma cp {α β : AE a5.Point} (hα : an α) (hβ : an β) :
 bo (α * β)=bo α * bo β:=by
 by_cases h1 : α = 0
 · simp[h1,c8]
 by_cases h2 : β = 0
 · simp[h2,c8]
 obtain ⟨q4⟩:=hα.resolve_left h1;obtain ⟨q3⟩:=hβ.resolve_left h2;obtain ⟨q1,hd⟩:=dY h1 h2 q4 q3
 have h12 : α * β ≠ 0:=fun h0=>by
  obtain ⟨x,hx⟩:=b5 q1.S;obtain ⟨y,hy⟩:=ae x;obtain ⟨_,_,_,hP⟩:=q1.spec x y hy hx
  have q5:(α * β) (aI x y hy)=0:=by rw[h0];rfl
  exact cv _ _ _ (hP.symm.trans q5)
 rw[bI h12 q1,bI h1 q4,bI h2 q3,hd]
lemma dQ {α β : AE a5.Point}
 (hα : an α) (hβ : an β) :
 bo (α + β)+bo (α - β) ≤ 2*(bo α + bo β):=by
 by_cases h1 : α = 0
 · rw[h1,show (0:AE a5.Point) + β = β from zA β,show (0:AE a5.Point) - β = -β from zero_sub β,
    c8,fj hβ];omega
 by_cases h2 : β = 0
 · rw[h2,show α + 0 = α from aZ α,show α - 0 = α from sub_zero α,c8];omega
 by_cases hs : α + β = 0
 · have : β = -α:=eq_neg_of_add_eq_zero_right hs
   subst this;rw[hs,c8,sub_neg_eq_add,eP,cp (Or.inr ⟨cy⟩) hα,fi,fj hα];omega
 by_cases hd : α - β = 0
 · have : α = β:=sZ.mp hd;subst this;rw[hd,c8,eP,cp (Or.inr ⟨cy⟩) hα,fi];omega
 obtain ⟨q3⟩:=hα.resolve_left h1;obtain ⟨q1⟩:=hβ.resolve_left h2
 obtain ⟨rp,rm,hle⟩:=ex h1 h2 hs hd q3 q1;rw[bI hs rp,bI hd rm,bI h1 q3,bI h2 q1];exact hle
lemma cP {α β : AE a5.Point}
 (hα : an α) (hβ : an β) :
 bo (α + β)+bo (α - β)=2*(bo α + bo β):=by
 have h1:=dQ hα hβ;have hp:an (α + β):=c4 hα hβ;have hm:an (α - β):=cM hα hβ;have h2:=dQ hp hm
 have hadd:(α + β)+(α - β)=2 * α:=by ext P;change (α P + β P)+(α P - β P) = α P + α P;abel
 have q1:(α + β)-(α - β)=2 * β:=by ext P;change (α P + β P)-(α P - β P) = β P + β P;abel
 rw[hadd,q1,cp (Or.inr ⟨cy⟩) hα,cp (Or.inr ⟨cy⟩) hβ,fi] at h2;omega
noncomputable def b8 (α β : AE a5.Point):ℤ :=(bo (α + β):ℤ)-bo α - bo β
lemma aU (α β : AE a5.Point):b8 α β = b8 β α:=by
 unfold b8;rw[aC0 α β];ring
lemma cQ {α β γ : AE a5.Point}
 (hα : an α) (hβ : an β) (hγ : an γ) :
 b8 (α + β) γ = b8 α γ + b8 β γ:=by
 have c:∀ x ∈ bE,an x:=fun _ h=>h
 have p1:=cP (c4 hα hγ) hβ;have p2:=cP hα hβ;have p3:=cP (c4 hβ hγ) hα
 have r1 : α + γ + β = α + β + γ:=by abel
 have r2 : β + γ + α = α + β + γ:=by abel
 have r3 : α + γ - β = α - β + γ:=by abel
 have r4 : β + γ - α = γ - (α - β):=by abel
 rw[r1,r3] at p1;rw[r2,r4] at p3;have p4:=cP hγ (cM hα hβ)
 rw[show γ + (α - β) = α - β + γ by abel] at p4;unfold b8;omega
lemma e0 {α β : AE a5.Point}
 (hα : an α) (hβ : an β) :
 b8 (-α) β = -b8 α β:=by
 have:=cQ hα (ft hα) hβ;rw[add_neg_cancel] at this
 have h0:b8 0 β = 0:=by
  unfold b8;rw[show (0:AE a5.Point) + β = β from zA β,c8];ring
 linarith
lemma aV (m:ℤ) {α β : AE a5.Point}
 (hα : an α) (hβ : an β) :
 b8 (m • α) β = m*b8 α β:=by
 induction m using Int.induction_on with
 | zero=>unfold b8;rw[zero_zsmul,show (0:AE a5.Point) + β = β from zA β,c8];ring
 | succ k ih =>
  have hk:an ((k:ℤ) • α):=aX hα k;rw[add_zsmul,one_zsmul,cQ hk hα hβ,ih];ring
 | pred k ih =>
  have hk:an (-(k:ℤ) • α):=aX hα _
  rw[sub_zsmul,one_zsmul,sub_eq_add_neg,cQ hk (ft hα) hβ,ih,e0 hα hβ];ring
lemma ce (m:ℤ) {α : AE a5.Point} (hα : an α) :
 (bo (m • α):ℤ)=m^2*bo α:=by
 have h1:b8 (m • α) (m • α)=m^2*b8 α α:=by
  rw[aV m hα (aX hα m),aU α,aV m hα hα];ring
 have q1:∀ γ,an γ → b8 γ γ = 2*(bo γ : ℤ):=fun γ hγ => by
  unfold b8;rw[eP,cp (Or.inr ⟨cy⟩) hγ,fi];push_cast;ring
 rw[q1 _ (aX hα m),q1 _ hα] at h1;linarith
lemma c3 {α β : AE a5.Point} :
 (bo (α + β):ℤ)=bo α + bo β + b8 α β:=by
 unfold b8;ring
lemma d6 {α : AE a5.Point} (hα : an α) :
 α * α - b8 α 1 • α + (bo α : ℤ) • (1:AE a5.Point)=0:=by
 set t:=b8 α 1;set d:=(bo α : ℤ);have h1:an 1:=bE.one_mem;have hα2:an (α * α):=fu hα hα
 have hdα2:(bo (α * α):ℤ)=d^2:=by
  rw[cp hα hα];dsimp[d];ring
 have hb1:b8 (α * α) α = d*t:=by
  unfold b8
  rw[show α * α + α = α * (α + 1) by ext P;exact (map_add α (α P) P).symm,cp hα (c4 hα h1),cp hα hα]
  have ht:(bo (α + 1):ℤ)=d+1+t:=by
   dsimp[t,b8,d];rw[d5];push_cast;ring
  push_cast;rw[ht];dsimp[d];ring
 have hb2:b8 (α * α) 1=t^2-2*d:=by
  have q3 : α * α - 1=(α - 1)*(α + 1):=by
   ext P;change α (α P)-P = α (α P+P)-(α P+P);rw[map_add];abel
  have q4:(bo (α - 1):ℤ)=d+1-t:=by
   rw[sub_eq_add_neg,c3,fj h1,d5,aU,e0 h1 hα,aU 1 α];push_cast;ring
  have q6:(bo (α + 1):ℤ)=d+1+t:=by
   rw[c3,d5];push_cast;ring
  have q5:(bo (α * α - 1):ℤ)=d^2+1-b8 (α * α) 1:=by
   rw[sub_eq_add_neg,c3,hdα2,fj h1,d5,aU,e0 h1 hα2,aU 1];push_cast;ring
  have q7:(bo (α * α - 1):ℤ)=(d+1-t)*(d+1+t):=by
   rw[q3,cp (cM hα h1) (c4 hα h1)];push_cast;rw[q4,q6]
  linarith
 set γ := α * α - t • α + d • (1:AE a5.Point)
 have hγ : an γ:=c4
  (cM hα2 (aX hα t))
  (aX h1 d)
 have hdγ : (bo γ : ℤ)=0:=by
  have q1:an (α * α - t • α) :=cM hα2 (aX hα t);dsimp only[γ]
  rw[c3,sub_eq_add_neg,c3,show -(t • α)=(-t) • α from (neg_smul t α).symm,
   ce (-t) hα,ce d h1,hdα2,d5,
   aU (α * α),aV (-t) hα hα2,aU α (α * α),
   cQ hα2 (aX hα (-t)) (aX h1 d),
   aU (α * α) (d • 1),aV d h1 hα2,aU 1 (α * α),
   aV (-t) hα (aX h1 d),
   aU α,aV d h1 hα,aU 1 α,
   hb1,hb2]
  push_cast;dsimp[d,t];ring
 exact (ey hγ).mp (by exact_mod_cast hdγ)
noncomputable def c6 {α : AE a5.Point} (r:CleanRep α):ℂ :=
 (r.f.leadingCoeff*r.k.leadingCoeff)/(r.g.leadingCoeff*r.h.leadingCoeff)
lemma ev {α : AE a5.Point} (hα : α ≠ 0) (r:CleanRep α) :
 c6 r ≠ 0 :=
 d0
  (m0 (lN.mpr (bT hα r)) (lN.mpr r.k_ne))
  (m0 (lN.mpr r.g_ne) (lN.mpr (cE hα r)))
lemma iJ {α : AE a5.Point} (hα : α ≠ 0) (r:CleanRep α) :
 (c6 r)^2=r.g.leadingCoeff/r.f.leadingCoeff:=by
 have hf:=bT hα r;have hh:=cE hα r;obtain ⟨q9,_⟩:=bB hα r;have q1:=gC leadingCoeff (dF r)
 let Qp:=r.f^3+C 4*r.f^2*r.g+C 2*r.f*r.g^2
 have q3:(C 4*r.f^2*r.g+C 2*r.f*r.g^2).natDegree < (r.f^3).natDegree:=by
  rw[natDegree_pow]
  refine lt_of_le_of_lt (nL _ _) (max_lt ?_ ?_)
  · refine lt_of_le_of_lt nK ?_
    have:=lT (nM (4:ℂ) (r.f^2)) nP0;omega
  · refine lt_of_le_of_lt nK ?_
    have:=nM (2:ℂ) r.f;have := @nP0 _ _ r.g 2;omega
 have q4:Qp.leadingCoeff=r.f.leadingCoeff^3:=by
  have q5:Qp=(C (4:ℂ)*r.f^2*r.g+C (2:ℂ)*r.f*r.g^2)+r.f^3:=by
   dsimp[Qp];ring
  rw[q5,leadingCoeff_add_of_degree_lt (degree_lt_degree q3),leadingCoeff_pow]
 simp only[leadingCoeff_mul,leadingCoeff_pow,fr,oM] at q1
 change r.h.leadingCoeff^2*r.g.leadingCoeff^3=r.k.leadingCoeff^2*Qp.leadingCoeff at q1;rw[q4] at q1
 have q7:=lN.mpr hf;have q8:=lN.mpr r.g_ne;have q6:=lN.mpr hh
 unfold c6;field_simp[q7,q8,q6];linear_combination -q1
lemma d7 {α : AE a5.Point} (hα : α ≠ 0) (r:CleanRep α) :
 Tendsto (fun n:ℕ => (r.f.eval (n:ℂ)/r.g.eval (n:ℂ))/(n:ℂ))
  atTop (nhds ((c6 r)⁻¹ ^ 2)) ∧
 Tendsto (fun n:ℕ => r.h.eval (n:ℂ)/r.k.eval (n:ℂ))
  atTop (nhds ((c6 r)⁻¹ ^ 3)):=by
 have hf:=bT hα r;have hh:=cE hα r;obtain ⟨q9,q4⟩:=bB hα r;have q6:=lN.mpr hf;have q7:=lN.mpr r.g_ne
 have q5:=lN.mpr hh;have q8:=lN.mpr r.k_ne;have hc:=ev hα r;have q1:=iJ hα r;constructor
 · have hq:r.g*X ≠ 0:=m0 r.g_ne X_ne_zero
   have q3:(r.g*X).natDegree=r.f.natDegree:=by
    rw[nU r.g_ne X_ne_zero,nX];omega
   have h1:=c7 hq (le_of_eq q3.symm);rw[q3,coeff_natDegree,leadingCoeff_mul,leadingCoeff_X,mO] at h1
   have hval:r.f.leadingCoeff/r.g.leadingCoeff=(c6 r)⁻¹ ^ 2:=by
    rw[inv_pow,q1,inv_div]
   rw[← hval]
   exact h1.congr (fun n=>by simp[div_div])
 · have h1:=c7 r.k_ne (le_of_eq q4);rw[← q4,coeff_natDegree] at h1
   have hval:r.h.leadingCoeff/r.k.leadingCoeff=(c6 r)⁻¹ ^ 3:=by
    rw[inv_pow,show (c6 r)^3=(c6 r)^2*c6 r by ring,q1];unfold c6;field_simp[q6,q7,q5,q8]
   rwa[hval] at h1
lemma f3 {α₁ α₂:AE a5.Point}
 (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0) (q1:CleanRep α₁) (q3:CleanRep α₂)
 (qC:c6 q1=c6 q3) : α₁ = α₂:=by
 classical
 by_contra hne;have qi : α₁ - α₂ ≠ 0:=s0.mpr hne
 obtain ⟨q6⟩:=(cM (Or.inr ⟨q1⟩) (Or.inr ⟨q3⟩)).resolve_left qi;set c:=c6 q1;have hc:c ≠ 0:=ev h₁ q1
 obtain ⟨hx₁,hy₁⟩:=d7 h₁ q1;obtain ⟨hx₂,qh⟩:=d7 h₂ q3;rw[← qC] at hx₂ qh;obtain ⟨qp,_⟩:=d7 qi q6
 have qe:Tendsto (fun n:ℕ =>
  (q1.f.eval (n:ℂ)/q1.g.eval (n:ℂ)-q3.f.eval (n:ℂ)/q3.g.eval (n:ℂ))/(n:ℂ))
  atTop (nhds 0):=by
  have:=hx₁.sub hx₂;rw[sub_self] at this
  exact this.congr fun n=>(sub_div _ _ _).symm
 have qc:Tendsto (fun n:ℕ =>
  q1.h.eval (n:ℂ)/q1.k.eval (n:ℂ)+q3.h.eval (n:ℂ)/q3.k.eval (n:ℂ))
  atTop (nhds (2*c⁻¹ ^ 3)):=by
  simpa [two_mul] using hy₁.add qh
 have qg:(0:ℝ) < ‖c⁻¹ ^ 3‖:=nP.mpr (w0 3 (iN hc));let M:ℝ := ‖(c6 q6)⁻¹ ^ 2‖ + 2 * ‖c⁻¹ ^ 2‖ + 10
 have qx:0 < M:=by positivity
 let ε : ℝ := ‖c⁻¹ ^ 3‖ / Real.sqrt (M+1)
 have hε_pos:0 < ε:=by positivity
 let qj:Finset ℂ:=q1.S ∪ q3.S ∪ q6.S
 have qB:∀ᶠ n:ℕ in atTop,(n:ℂ) ∉ qj:=by
  filter_upwards [Filter.eventually_gt_atTop
   (qj.sup (fun z=>Nat.ceil ‖z‖)+1)] with n hn hmem
  have hle:=Finset.le_sup (f:=fun z=>Nat.ceil ‖z‖) hmem
  simp only[Complex.norm_natCast,Nat.ceil_natCast] at hle;omega
 have qA:=qe.eventually (bN _ hε_pos);have qy:=qc.eventually (bN _ qg)
 have qD:=hx₁.eventually (bN _ one_pos);have qz:=hx₂.eventually (bN _ one_pos)
 have qt:=qp.eventually (bN _ one_pos)
 rcases ((Filter.eventually_gt_atTop 4).and
  (qB.and (qA.and (qy.and (qD.and (qz.and qt)))))).exists with
  ⟨n,hn4,hnS,hs1,ha2,hb1,hb2,hb3⟩
 change dist _ _ < _ at hs1 ha2 hb1 hb2 hb3;simp only[qj,Finset.mem_union,not_or] at hnS
 rcases hnS with ⟨⟨hn1,hn2⟩,hn3⟩;obtain ⟨y,hy⟩:=ae (n:ℂ);obtain ⟨_,_,q8,qo⟩:=q1.spec (n:ℂ) y hy hn1
 obtain ⟨_,_,q9,qq⟩:=q3.spec (n:ℂ) y hy hn2;obtain ⟨_,_,_,qs⟩:=q6.spec (n:ℂ) y hy hn3
 set u₁:=q1.f.eval (n:ℂ)/q1.g.eval (n:ℂ);set v₁:=y*q1.h.eval (n:ℂ)/q1.k.eval (n:ℂ)
 set u₂:=q3.f.eval (n:ℂ)/q3.g.eval (n:ℂ);set v₂:=y*q3.h.eval (n:ℂ)/q3.k.eval (n:ℂ)
 set q5:=q6.f.eval (n:ℂ)/q6.g.eval (n:ℂ)
 have qJ:(4:ℝ) < (n:ℝ):=by exact_mod_cast hn4
 have qb:(n:ℝ)^3 ≤ ‖y‖ ^ 2:=by
  have : ‖y‖ ^ 2=(n:ℝ)^3+4*(n:ℝ)^2+2*(n:ℝ):=by
   rw[← norm_pow,hy]
   have:((n:ℂ)^3+4*(n:ℂ)^2+2*(n:ℂ)) =(((n:ℝ)^3+4*(n:ℝ)^2+2*(n:ℝ):ℝ):ℂ):=by push_cast;rfl
   rw[this,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  nlinarith
 have qm : ‖c⁻¹ ^ 3‖ < ‖q1.h.eval (n:ℂ)/q1.k.eval (n:ℂ) +q3.h.eval (n:ℂ)/q3.k.eval (n:ℂ)‖:=by
  rw[dN,norm_sub_rev] at ha2
  have:=norm_sub_norm_le (2*c⁻¹ ^ 3)
   (q1.h.eval (n:ℂ)/q1.k.eval (n:ℂ)+q3.h.eval (n:ℂ)/q3.k.eval (n:ℂ))
  have qK : ‖(2:ℂ)*c⁻¹ ^ 3‖ = 2 * ‖c⁻¹ ^ 3‖:=by rw[norm_mul,Complex.norm_ofNat]
  linarith
 have qn:v₁+v₂ =y*(q1.h.eval (n:ℂ)/q1.k.eval (n:ℂ)+q3.h.eval (n:ℂ)/q3.k.eval (n:ℂ)):=by
  dsimp only[v₁,v₂];ring
 have qd:(n:ℝ)^3 * ‖c⁻¹ ^ 3‖ ^ 2 < ‖v₁+v₂‖ ^ 2:=by
  rw[qn,norm_mul,mW]
  have h1 : ‖c⁻¹ ^ 3‖ ^ 2 < ‖q1.h.eval (n:ℂ)/q1.k.eval (n:ℂ)+q3.h.eval (n:ℂ)/q3.k.eval (n:ℂ)‖ ^ 2 :=
   sq_lt_sq' (by linarith) qm
  calc (n:ℝ)^3 * ‖c⁻¹ ^ 3‖ ^ 2
          ≤ ‖y‖ ^ 2 * ‖c⁻¹ ^ 3‖ ^ 2 :=mul_le_mul_of_nonneg_right qb (sq_nonneg _)
    _ < ‖y‖ ^ 2 * ‖q1.h.eval (n:ℂ)/q1.k.eval (n:ℂ)+q3.h.eval (n:ℂ)/q3.k.eval (n:ℂ)‖ ^ 2 :=
     mul_lt_mul_of_pos_left h1 (lt_of_lt_of_le (by positivity) qb)
 have q7:(-v₂)^2=u₂^3+4*u₂^2+2*u₂:=by
  rw[nQ];exact q9
 have q4:(α₁ - α₂) (aI (n:ℂ) y hy) =aI u₁ v₁ q8+aI u₂ (-v₂) q7:=by
  rw[← bn (h:=q9),← qo,← qq];change α₁ _ - α₂ _=_;abel
 rw[qs] at q4
 have hu_ne:u₁ ≠ u₂:=by
  intro hue;have qH:v₁=v₂ ∨ v₁ = -v₂ :=qE.mp (q8.trans (by rw[hue,← q9]));rcases qH with hve | hve
  · have:aI u₂ (-v₂) q7 = -aI u₁ v₁ q8:=by
     rw[bn];exact aC hue.symm (by rw[hve])
    rw[this,add_neg_cancel] at q4;exact cv _ _ _ q4
  · have h0:v₁+v₂=0:=by linear_combination hve
    have qG:(0:ℝ) < (n:ℝ)^3 * ‖c⁻¹ ^ 3‖ ^ 2:=by positivity
    rw[h0,norm_zero,zero_pow (by norm_num)] at qd;linarith
 obtain ⟨_,ql⟩:=bg q8 (y₂ := -v₂) q7 hu_ne;rw[ql] at q4
 have qk:q5=((v₁+v₂)/(u₁-u₂))^2-4-u₁-u₂:=by
  have:=(cr q4).1;rw[sub_neg_eq_add] at this;exact this
 have qw:(M+1)*(n:ℝ) < ‖(v₁+v₂)/(u₁-u₂)‖ ^ 2:=by
  rw[norm_div,div_pow];have qa:0 < ‖u₁-u₂‖ ^ 2:=sq_pos_of_pos (nP.mpr (s0.mpr hu_ne))
  rw[lt_div_iff₀ qa]
  have qf : ‖u₁-u₂‖ < ε * (n:ℝ):=by
   simp only[dR0,norm_div,Complex.norm_natCast] at hs1;exact (div_lt_iff₀ (by linarith)).mp hs1
  have qu : ‖u₁-u₂‖ ^ 2 ≤ (ε * (n:ℝ))^2 :=pow_le_pow_left₀ (nN _) (le_of_lt qf) 2
  have qr:(M+1) * ε ^ 2 = ‖c⁻¹ ^ 3‖ ^ 2:=by
   dsimp only[ε];rw[div_pow,Real.sq_sqrt (by positivity)];exact mul_div_cancel₀ _ (by positivity)
  calc (M+1)*(n:ℝ) * ‖u₁-u₂‖ ^ 2
          ≤ (M+1)*(n:ℝ)*(ε * (n:ℝ))^2 :=mul_le_mul_of_nonneg_left qu (by positivity)
    _=(n:ℝ)^3*((M+1) * ε ^ 2):=by ring
    _=(n:ℝ)^3 * ‖c⁻¹ ^ 3‖ ^ 2:=by rw[qr]
    _ < ‖v₁+v₂‖ ^ 2:=qd
 have qI : ‖u₁‖ < (‖c⁻¹ ^ 2‖ + 1)*(n:ℝ) ∧ ‖u₂‖ < (‖c⁻¹ ^ 2‖ + 1)*(n:ℝ) ∧
  ‖q5‖ < (‖(c6 q6)⁻¹ ^ 2‖ + 1)*(n:ℝ):=by
  refine ⟨?_,?_,?_⟩
  · rw[dN] at hb1;have:=norm_sub_norm_le (u₁/(n:ℂ)) (c⁻¹ ^ 2)
    rw[norm_div,Complex.norm_natCast] at this
    have : ‖u₁‖ / (n:ℝ) < ‖c⁻¹ ^ 2‖ + 1:=by linarith
    exact (div_lt_iff₀ (by linarith)).mp this
  · rw[dN] at hb2;have:=norm_sub_norm_le (u₂/(n:ℂ)) (c⁻¹ ^ 2)
    rw[norm_div,Complex.norm_natCast] at this
    have : ‖u₂‖ / (n:ℝ) < ‖c⁻¹ ^ 2‖ + 1:=by linarith
    exact (div_lt_iff₀ (by linarith)).mp this
  · rw[dN] at hb3;have:=norm_sub_norm_le (q5/(n:ℂ)) ((c6 q6)⁻¹ ^ 2)
    rw[norm_div,Complex.norm_natCast] at this
    have : ‖q5‖ / (n:ℝ) < ‖(c6 q6)⁻¹ ^ 2‖ + 1:=by linarith
    exact (div_lt_iff₀ (by linarith)).mp this
 have qF : ‖(v₁+v₂)/(u₁-u₂)‖ ^ 2 ≤ ‖q5‖ + 4 + ‖u₁‖ + ‖u₂‖:=by
  have:((v₁+v₂)/(u₁-u₂))^2=q5+4+u₁+u₂:=by linear_combination -qk
  rw[← norm_pow,this]
  calc ‖q5+4+u₁+u₂‖ ≤ ‖q5+4+u₁‖ + ‖u₂‖:=norm_add_le _ _
    _ ≤ ‖q5+4‖ + ‖u₁‖ + ‖u₂‖:=by gcongr;exact norm_add_le _ _
    _ ≤ ‖q5‖ + ‖(4:ℂ)‖ + ‖u₁‖ + ‖u₂‖:=by gcongr;exact norm_add_le _ _
    _ = ‖q5‖ + 4 + ‖u₁‖ + ‖u₂‖:=by norm_num
 have : ‖q5‖ + 4 + ‖u₁‖ + ‖u₂‖ < (M+1)*(n:ℝ):=by dsimp only[M];nlinarith
 linarith
lemma i0 {α β : AE a5.Point} (hα : α ≠ 0) (hβ : β ≠ 0)
 (hαβ : α * β ≠ 0) (q3:CleanRep α) (q1:CleanRep β) (q4:CleanRep (α * β)) :
 c6 q4=c6 q3*c6 q1:=by
 classical
 have q5:∀ {γ : AE a5.Point} (hγ : γ ≠ 0) (r:CleanRep γ)
  (u:ℕ → ℂ),Tendsto (fun n=>(u n)⁻¹) atTop (nhds 0) → (∀ᶠ n in atTop,u n ≠ 0) →
  Tendsto (fun n=>(r.f.eval (u n)*r.k.eval (u n)) /
   (u n*r.g.eval (u n)*r.h.eval (u n))) atTop (nhds (c6 r)):=by
  intro γ hγ r u hu hu_ne;have hf:=bT hγ r;have hh:=cE hγ r;obtain ⟨qV,qW⟩:=bB hγ r;let p:=r.f*r.k
  let q:=X*r.g*r.h;have hp:p ≠ 0:=m0 hf r.k_ne;have hq:q ≠ 0:=m0 (m0 X_ne_zero r.g_ne) hh
  let d:=q.natDegree
  have qA:p.natDegree=d:=by
   dsimp only[p,q,d];rw[nU hf r.k_ne,nU (m0 X_ne_zero r.g_ne) hh,nU X_ne_zero r.g_ne,nX];omega
  have qC:∀ s:Px,s.natDegree=d →
   Tendsto (fun n => ∑ i ∈ Finset.range (d+1),s.coeff i*(u n)⁻¹ ^ (d-i))
    atTop (nhds s.leadingCoeff):=by
   intro s hsd
   have:s.leadingCoeff = ∑ i ∈ Finset.range (d+1),
    if i=d then s.coeff d else 0:=by simp[leadingCoeff,hsd]
   rw[this]
   refine tendsto_finsetSum _ (fun i hi => ?_)
   have qJ:i ≤ d:=nS.mp (fR.mp hi)
   by_cases he:i=d
   · subst he;simp
   · simp only[he,↓reduceIte]
     simpa [zero_pow (by omega:d-i ≠ 0)] using (hu.pow (d-i)).const_mul (s.coeff i)
  have qu:=(qC p qA).div (qC q rfl) (lN.mpr hq)
  have qN:p.leadingCoeff/q.leadingCoeff=c6 r:=by
   dsimp only[p,q,c6];simp only[leadingCoeff_mul,leadingCoeff_X,oM]
  rw[qN] at qu
  refine qu.congr' ?_
  filter_upwards [hu_ne] with n hun
  have hsum:∀ s:Px,s.natDegree=d → (∑ i ∈ Finset.range (d+1),s.coeff i*(u n)⁻¹ ^ (d-i))*(u n)^d =
    s.eval (u n):=by
   intro s hsd;rw[Finset.sum_mul,eval_eq_sum_range,hsd]
   refine fG rfl (fun i hi => ?_)
   have qJ:i ≤ d:=nS.mp (fR.mp hi);rw[mA0,inv_pow]
   have:(u n)^d=(u n)^(d-i)*(u n)^i:=by rw[← pD];congr 1;omega
   rw[this,inv_mul_cancel_left₀ (w0 _ hun)]
  change (∑ i ∈ Finset.range (d+1),p.coeff i*(u n)⁻¹ ^ (d-i)) /
   (∑ i ∈ Finset.range (d+1),q.coeff i*(u n)⁻¹ ^ (d-i))=_
  rw[← mul_div_mul_right _ _ (w0 d hun),hsum p qA,hsum q rfl];simp[p,q]
 have q8:Tendsto (fun n:ℕ => ((n:ℂ))⁻¹) atTop (nhds 0):=by
  rw[tZ]
  exact (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr fun n=>by simp
 let u₂:ℕ → ℂ:=fun n=>q1.f.eval (n:ℂ)/q1.g.eval (n:ℂ)
 have qa:Tendsto (fun n=>(u₂ n)⁻¹) atTop (nhds 0):=by
  obtain ⟨hx₂,_⟩:=d7 hβ q1;have qc:(c6 q1)⁻¹ ^ 2 ≠ 0:=w0 2 (iN (ev hβ q1))
  have:=(hx₂.inv₀ qc).mul q8;rw[mZ0] at this
  refine this.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  have hnc:(n:ℂ) ≠ 0:=Nat.cast_ne_zero.mpr (by omega);dsimp only[u₂];field_simp[hnc]
 have qi:∀ᶠ n:ℕ in atTop,(n:ℂ) ≠ 0:=by
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn;exact_mod_cast (by omega:n ≠ 0)
 have q7:∀ᶠ n:ℕ in atTop,u₂ n ≠ 0:=by
  obtain ⟨hx₂,_⟩:=d7 hβ q1;have qc:(c6 q1)⁻¹ ^ 2 ≠ 0:=w0 2 (iN (ev hβ q1))
  filter_upwards [hx₂.eventually (oN.mem_nhds qc)] with n hn h0
  apply hn;change u₂ n/(n:ℂ)=0;rw[h0,zero_div]
 have qs:=q5 hαβ q4 (fun n=>(n:ℂ)) q8 qi
 have qt:=q5 hβ q1 (fun n=>(n:ℂ)) q8 qi
 have qr:=q5 hα q3 u₂ qa q7;have qj:=qr.mul qt
 refine tendsto_nhds_unique qs (qj.congr' ?_)
 let B₁:ℝ:=(q3.S.sup fun z=>Nat.ceil ‖z‖ : ℕ)+2
 have qq:0 < B₁:=by dsimp[B₁];positivity
 obtain ⟨qf,_⟩:=d7 hβ q1;have q6:0 < ‖(c6 q1)⁻¹ ^ 2‖ :=nP.mpr (w0 2 (iN (ev hβ q1)))
 have q9:∀ᶠ n:ℕ in atTop,B₁ < ‖u₂ n‖:=by
  filter_upwards [qf.eventually (bN _ (half_pos q6)),
   Filter.eventually_gt_atTop (Nat.ceil (2*B₁ / ‖(c6 q1)⁻¹ ^ 2‖)+1)] with n h1 h2
  change dist _ _ < _ at h1;rw[dN] at h1
  have qP : ‖(c6 q1)⁻¹ ^ 2‖ / 2 < ‖u₂ n/(n:ℂ)‖:=by
   rw[norm_sub_rev] at h1
   have:=norm_sub_norm_le ((c6 q1)⁻¹ ^ 2) (u₂ n/(n:ℂ));dsimp[u₂] at *;linarith
  have qB:2*B₁ / ‖(c6 q1)⁻¹ ^ 2‖ < (n:ℝ) :=
   lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast (by omega:Nat.ceil _ < n))
  have qm:(0:ℝ) < (n:ℝ):=lt_trans (by positivity) qB
  rw[norm_div,Complex.norm_natCast,lt_div_iff₀ qm] at qP;have:=(div_lt_iff₀ q6).mp qB;nlinarith
 let ql:=q1.S ∪ q4.S ∪ q1.h.roots.toFinset ∪ q4.h.roots.toFinset
 filter_upwards [Filter.eventually_gt_atTop (max 2 (ql.sup (fun z=>Nat.ceil ‖z‖)+1)),q9,
  (d7 hα q3).2.eventually_ne (w0 3 (iN (ev hα q3)))] with
  n hn hu2b hh1_ev
 have qe:(n:ℂ) ∉ ql:=fun hmem=>by
  have hle:=Finset.le_sup (f:=fun z=>Nat.ceil ‖z‖) hmem
  simp only[Complex.norm_natCast,Nat.ceil_natCast] at hle
  have:=lt_of_le_of_lt (le_max_right _ _) hn;omega
 have qK:=cE hβ q1;have qQ:=cE hαβ q4
 simp only[ql,Finset.mem_union,mT,rP qK,rP qQ,IsRoot,not_or] at qe
 rcases qe with ⟨⟨⟨hn2,hn3⟩,hhn2⟩,hhn3⟩
 have qG:u₂ n ∉ q3.S:=fun hmem=>by
  have hle : ‖u₂ n‖ ≤ (q3.S.sup fun z=>Nat.ceil ‖z‖ : ℕ) :=
   lT (Nat.le_ceil _) (by exact_mod_cast Finset.le_sup (f:=fun z=>Nat.ceil ‖z‖) hmem)
  dsimp only[B₁] at hu2b;linarith
 have hnc:(n:ℂ) ≠ 0:=Nat.cast_ne_zero.mpr (by have:=lt_of_le_of_lt (le_max_left _ _) hn;omega)
 obtain ⟨y,hy⟩:=ae (n:ℂ)
 have qb:y ≠ 0:=fun h0=>by
  have h2:2 < n:=lt_of_le_of_lt (le_max_left _ _) hn
  have qw:(0:ℝ) < (n:ℝ)^3+4*(n:ℝ)^2+2*(n:ℝ):=by positivity
  rw[h0] at hy;norm_num at hy
  have qT:(((n:ℝ)^3+4*(n:ℝ)^2+2*(n:ℝ):ℝ):ℂ)=0:=by
   push_cast;exact hy.symm
  exact (ne_of_gt qw) (Complex.ofReal_eq_zero.mp qT)
 obtain ⟨qz,qF,qx,qH⟩:=q1.spec (n:ℂ) y hy hn2;obtain ⟨qU,qO,_,qL⟩:=q3.spec (u₂ n) _ qx qG
 obtain ⟨qS,qD,_,qR⟩:=q4.spec (n:ℂ) y hy hn3
 have qg : α (β (aI (n:ℂ) y hy))=(α * β) (aI (n:ℂ) y hy):=rfl;rw[qH,qL,qR] at qg
 obtain ⟨qI,hye⟩:=cr qg
 have qd:u₂ n ≠ 0:=fun h0=>by simp[h0] at hu2b;dsimp[B₁] at hu2b;linarith
 have qo:y*q4.h.eval (n:ℂ)/q4.k.eval (n:ℂ) ≠ 0 :=d0 (m0 qb hhn3) qD
 have qy:y*q1.h.eval (n:ℂ)/q1.k.eval (n:ℂ) ≠ 0 :=d0 (m0 qb hhn2) qF
 have qh:(q3.f.eval (u₂ n)/q3.g.eval (u₂ n)) /
  ((y*q1.h.eval (n:ℂ)/q1.k.eval (n:ℂ))*q3.h.eval (u₂ n)/q3.k.eval (u₂ n)) =
  (q4.f.eval (n:ℂ)/q4.g.eval (n:ℂ))/(y*q4.h.eval (n:ℂ)/q4.k.eval (n:ℂ)):=by
  rw[qI,hye]
 have qp:q3.h.eval (u₂ n) ≠ 0:=fun h0=>by
  rw[h0,mZ0,zero_div] at hye;exact qo hye.symm
 have qk:q1.f.eval (n:ℂ) ≠ 0:=fun h0=>qd (by simp[u₂,h0])
 set v:=u₂ n;have qn:v*q1.g.eval (n:ℂ)=q1.f.eval (n:ℂ):=div_mul_cancel₀ _ qz
 field_simp[qU,qO,qz,qF,qS,qD,qb,hhn2,hhn3,qp,hnc,qd,qk]
  at qh ⊢
 linear_combination q1.f.eval (n:ℂ)*qh -
  q3.g.eval v*q1.h.eval (n:ℂ)*q3.h.eval v*q4.f.eval (n:ℂ)*q4.k.eval (n:ℂ) *qn
lemma gd {α : AE a5.Point} (hα : an α) :
 α * a9=a9 * α:=by
 by_cases h0 : α = 0
 · simp[h0]
 obtain ⟨r⟩:=hα.resolve_left h0
 have h1 : α * a9 ≠ 0:=fun hc=>by
  have:=cp hα (Or.inr ⟨c0⟩);rw[hc,c8,cz] at this;have:=fh hα h0;omega
 have h2:a9 * α ≠ 0:=fun hc=>by
  have:=cp (Or.inr ⟨c0⟩) hα;rw[hc,c8,cz] at this;have:=fh hα h0;omega
 obtain ⟨q1,_⟩:=dY h0 cY r c0;obtain ⟨q3,_⟩:=dY cY h0 c0 r
 refine f3 h1 h2 q1 q3 ?_
 rw[i0 h0 cY h1 r c0 q1,i0 cY h0 h2 c0 r q3,mC]
lemma ez:b8 1 a9=0:=by
 have h1:an 1:=bE.one_mem;have hδ : an a9:=Or.inr ⟨c0⟩;have q3:=d6 hδ;rw[dP,cz] at q3
 have h0:b8 a9 1 • a9=0:=by
  have : -(2:AE a5.Point)+(2:ℕ) • (1:AE a5.Point)=0:=by
   ext P;change -(P+P)+(P+P)=0;abel
  have h2:b8 a9 1 • a9 = -(2:AE a5.Point)+((2:ℕ):ℤ) • (1:AE a5.Point) :=eq_of_sub_eq_zero (by
    have q1 : -(2:AE a5.Point)-b8 a9 1 • a9 +((2:ℕ):ℤ) • (1:AE a5.Point)=0:=q3
    have h1:b8 a9 1 • a9 - (-(2:AE a5.Point)+((2:ℕ):ℤ) • 1) = -(-(2:AE a5.Point)-b8 a9 1 • a9 +
      ((2:ℕ):ℤ) • 1):=by abel
    rw[h1,q1];ext;rfl)
  rw[h2,natCast_zsmul,this]
 have hd:=ce (b8 a9 1) hδ;rw[h0,c8,cz] at hd;push_cast at hd
 have:b8 a9 1=0:=by nlinarith
 rw[aU];exact this
lemma gr {α : AE a5.Point} (hα : an α) :
 ∃ a b:ℤ,α = a • (1:AE a5.Point)+b • a9:=by
 by_cases h0 : α = 0
 · exact ⟨0,0,by simp[h0]⟩
 have h1:an 1:=bE.one_mem;have hδ : an a9:=Or.inr ⟨c0⟩;have hδα : an (a9 * α):=fu hδ hα
 have qb : α * a9=a9 * α:=gd hα;set d:=(bo α : ℤ);have qj:0 < d:=Int.natCast_pos.mpr (fh hα h0)
 set q1:=b8 α 1;set s:=b8 (a9 * α) 1;have qi:=d6 hα;have qk:=d6 hδα
 have hd_δα : (bo (a9 * α):ℤ)=2*d:=by
  rw[cp hδ hα,cz];push_cast;rfl
 have hsq_δα : (a9 * α)*(a9 * α)=(-2:ℤ) • (α * α):=by
  calc (a9 * α)*(a9 * α)
          = a9*(α * a9) * α:=by noncomm_ring
    _=(a9*a9)*(α * α):=by rw[qb];noncomm_ring
    _ = -(2:AE a5.Point)*(α * α):=by rw[dP]
    _=(-2:ℤ) • (α * α):=by
     ext P;change -((α * α) P+(α * α) P)=(-2:ℤ) • (α * α) P
     rw[show (-2:ℤ) = -(2:ℤ) by norm_num,neg_smul,zM]
 have hα2_eq : α * α = q1 • α - d • 1:=by
  exact eq_of_sub_eq_zero (by
   calc α * α - (q1 • α - d • 1) = α * α - q1 • α + d • 1:=by abel
     _=0:=qi)
 have qd:s • (a9 * α)=(-2*q1) • α + (4*d) • 1:=by
  have qe:(-2:ℤ) • (q1 • α - d • 1)-s • (a9 * α)+(2*d) • 1=0:=by
   rw[← hα2_eq,← hsq_δα,← hd_δα];exact qk
  ext P
  have hP:=gC (fun γ : AE a5.Point => γ P) qe
  change (-2:ℤ) • (q1 • α P-(d:ℤ) • P)-s • (a9 * α) P+(2*(d:ℤ)) • P=0 at hP
  change s • (a9 * α) P=(-2*q1) • α P+(4*(d:ℤ)) • P
  have h1:(-2:ℤ) • (q1 • α P-(d:ℤ) • P)=(-2*q1) • α P+(2*(d:ℤ)) • P:=by
   rw[zsmul_sub,smul_smul,smul_smul,show (-2:ℤ)*(d:ℤ) = -(2*(d:ℤ)) by ring,neg_zsmul,sub_neg_eq_add]
  have h2:(4*(d:ℤ)) • P=(2*(d:ℤ)) • P+(2*(d:ℤ)) • P:=by
   rw[← add_zsmul];congr 1;ring
  rw[h1] at hP;rw[h2]
  have h3:s • (a9 * α) P-((-2*q1) • α P+((2*(d:ℤ)) • P+(2*(d:ℤ)) • P)) =
   -((-2*q1) • α P+(2*(d:ℤ)) • P-s • (a9 * α) P+(2*(d:ℤ)) • P):=by
   abel
  exact eq_of_sub_eq_zero (by rw[h3,hP,gZ])
 have q6:=gC (fun γ => (bo γ : ℤ)) qd
 rw[ce s hδα,hd_δα,c3,ce (-2*q1) hα,ce (4*d) h1,d5,aV (-2*q1) hα (aX h1 (4*d)),
  aU α,aV (4*d) h1 hα,aU 1 α] at q6
 change s^2*(2*d)=(-2*q1)^2*d+(4*d)^2 * ↑1+(-2*q1)*((4*d)*q1) at q6
 have qh:2*q1^2+s^2=8*d:=by nlinarith
 have q3:∀ x:ℤ,(∃ k:ℤ,x^2=2*k) → 2 ∣ x:=fun x ⟨k,hk⟩ =>
  even_iff_two_dvd.mp (Int.even_pow.mp (even_iff_two_dvd.mpr ⟨k,hk⟩)).1
 rcases q3 s ⟨4*d-q1^2,by linarith⟩ with ⟨qc,q7⟩
 rcases q3 q1 ⟨2*d-qc^2,by rw[q7] at qh;linarith⟩ with ⟨a,q4⟩
 rcases q3 qc ⟨d-a^2,by rw[q7,q4] at qh;linarith⟩ with ⟨b,qm⟩
 have hs:s=4*b:=by linarith
 have qa:(d:ℤ)=a^2+2*b^2:=by rw[hs,q4] at qh;linarith
 have hb_αδ : b8 α a9 = -s:=by
  have q5:a9*(α + a9)=a9 * α + (-2:ℤ) • 1:=by
   have qn:a9*(α + a9)=a9 * α + a9*a9:=by
    ext P;exact map_add a9 (α P) (a9 P)
   rw[qn,dP];ext P;change (a9 * α) P + -(P+P)=(a9 * α) P+(-2:ℤ) • P
   exact congrArg _ ((neg_zsmul P 2).trans (congrArg _ (zM P))).symm
  have ql:=gC (fun γ => (bo γ : ℤ)) q5
  rw[cp hδ (c4 hα hδ),cz,Nat.cast_mul,c3,c3,hd_δα,cz,ce (-2) h1,d5,aU (a9 * α),aV (-2) h1 hδα,
   aU 1 (a9 * α)] at ql
  push_cast at ql;dsimp only[d,s] at ql;linarith
 set qg := α + (-a) • (1:AE a5.Point)+b • a9
 have q8:an qg:=c4
  (c4 hα (aX h1 (-a)))
  (aX hδ b)
 have q9:(bo qg:ℤ)=0:=by
  dsimp only[qg]
  rw[c3,c3,ce (-a) h1,ce b hδ,d5,cz,aU α,aV (-a) h1 hα,aU 1 α,cQ hα (aX h1 (-a)) (aX hδ b),
   aU α (b • a9),aV b hδ hα,aU a9 α,
   aV (-a) h1 (aX hδ b),
   aU 1,aV b hδ h1,aU a9 1,
   ez,hb_αδ]
  push_cast;dsimp only[d,q1] at *;rw[qa,q4,hs];ring
 have qf:qg=0:=(ey q8).mp (by exact_mod_cast q9)
 refine ⟨a,-b,?_⟩
 exact eq_of_sub_eq_zero (by
  calc α - (a • 1+(-b) • a9)=qg:=by
           ext P
           change α P-(a • P+(-b) • a9 P) = α P+(-a) • P+b • a9 P;rw[neg_zsmul,neg_zsmul];abel
    _=0:=qf)
lemma gL {a b:ℤ}
 (h:a • (1:AE a5.Point)+b • a9=0):a=0 ∧ b=0:=by
 have h1:an 1:=bE.one_mem;have hδ : an a9:=Or.inr ⟨c0⟩
 have hd:=gC (fun γ => (bo γ : ℤ)) h
 rw[c8,c3,ce a h1,ce b hδ,d5,cz,aV a h1 (aX hδ b),aU 1,aV b hδ h1,aU a9 1,ez] at hd;push_cast at hd
 exact ⟨by nlinarith,by nlinarith⟩
noncomputable def aJ:endRing a5:=⟨a9,fY⟩
lemma ij:aJ*aJ = -2:=by
 ext1;exact dP
lemma ah (x:endRing a5):∃ a b:ℤ,x=a+b*aJ:=by
 obtain ⟨a,b,hab⟩:=gr (gK x.1 x.2)
 refine ⟨a,b,?_⟩
 ext1;change x.1=(a:AE a5.Point)+(b:AE a5.Point)*a9
 rw[← ef,← ep];exact hab
lemma dm {a b:ℤ} (h:(a:endRing a5)+b*aJ=0):a=0 ∧ b=0:=by
 apply gL;have h1:(a:AE a5.Point)+(b:AE a5.Point)*a9=0 :=gC Subtype.val h;rwa[← ef,← ep] at h1
noncomputable def d8:endRing a5 →+* ℂ where
 toFun x :=let a:=(ah x).choose
  let b:=(ah x).choose_spec.choose
  (a:ℂ)+(b:ℂ)*w
 map_zero':=by
  have h:=(ah 0).choose_spec.choose_spec;obtain ⟨ha,hb⟩:=dm h.symm;set a0:=(ah 0).choose
  set b0:=(ah 0).choose_spec.choose;change (a0:ℂ)+(b0:ℂ)*w=0;have hb':b0=0:=hb;have ha':a0=0:=ha
  rw[hb',ha'];simp
 map_one':=by
  have h:=(ah 1).choose_spec.choose_spec
  have:(((ah 1).choose-1:ℤ):endRing a5) +(ah 1).choose_spec.choose*aJ=0:=by
   push_cast;have hspec1:=(ah 1).choose_spec.choose_spec
   exact (by
    calc ((ah 1).choose:endRing a5)-1 +(ah 1).choose_spec.choose*aJ
            = ((ah 1).choose +(ah 1).choose_spec.choose*aJ)-1:=by abel
      _=0:=by rw[← h,sub_self])
  obtain ⟨ha,hb⟩:=dm this
  have ha1:(ah 1).choose=1:=by omega
  set a1:=(ah 1).choose;set b1:=(ah 1).choose_spec.choose;change (a1:ℂ)+(b1:ℂ)*w=1
  have hb':b1=0:=hb;have ha':a1=1:=ha1;rw[hb',ha'];simp
 map_add' x y:=by
  set ax:=(ah x).choose;set bx:=(ah x).choose_spec.choose
  have hx:x=ax+bx*aJ:=(ah x).choose_spec.choose_spec;set ay:=(ah y).choose
  set by_:=(ah y).choose_spec.choose;have hy:y=ay+by_*aJ:=(ah y).choose_spec.choose_spec
  set az:=(ah (x+y)).choose;set bz:=(ah (x+y)).choose_spec.choose
  have hz:x+y=az+bz*aJ:=(ah (x+y)).choose_spec.choose_spec
  have hdiff:((az-ax-ay:ℤ):endRing a5)+(bz-bx-by_:ℤ)*aJ=0:=by
   push_cast
   have:(az:endRing a5)+bz*aJ-((ax+bx*aJ)+(ay+by_*aJ))=0:=by
    rw[← hz,← hx,← hy,sub_self]
   rw[← this];noncomm_ring
  obtain ⟨ha,hb⟩:=dm hdiff
  have haz:az=ax+ay:=by omega
  have hbz:bz=bx+by_:=by omega
  change (az:ℂ)+(bz:ℂ)*w=((ax:ℂ)+(bx:ℂ)*w)+((ay:ℂ)+(by_:ℂ)*w);rw[haz,hbz];push_cast;ring
 map_mul' x y:=by
  set ax:=(ah x).choose;set bx:=(ah x).choose_spec.choose
  have hx:x=ax+bx*aJ:=(ah x).choose_spec.choose_spec;set ay:=(ah y).choose
  set by_:=(ah y).choose_spec.choose;have hy:y=ay+by_*aJ:=(ah y).choose_spec.choose_spec
  set az:=(ah (x*y)).choose;set bz:=(ah (x*y)).choose_spec.choose
  have hz:x*y=az+bz*aJ:=(ah (x*y)).choose_spec.choose_spec
  have hprod:x*y=((ax*ay-2*bx*by_:ℤ):endRing a5) +(ax*by_+bx*ay:ℤ)*aJ:=by
   rw[hx,hy];push_cast;have hc1:aJ*(ay:endRing a5)=ay*aJ:=(Int.cast_comm ay aJ).symm
   have hc2:aJ*(by_:endRing a5)=by_*aJ:=(Int.cast_comm by_ aJ).symm
   calc ((ax:endRing a5)+bx*aJ)*(ay+by_*aJ)
           = ax*ay+ax*by_*aJ+bx*(aJ*ay) +bx*(aJ*by_)*aJ:=by noncomm_ring
     _=ax*ay+(ax*by_+bx*ay)*aJ+bx*by_*(aJ*aJ):=by
      rw[hc1,hc2];noncomm_ring
     _=_:=by rw[ij];noncomm_ring
  have hdiff:((az-(ax*ay-2*bx*by_):ℤ):endRing a5) +(bz-(ax*by_+bx*ay):ℤ)*aJ=0:=by
   push_cast
   have:((az:endRing a5)+bz*aJ) - (((ax*ay-2*bx*by_:ℤ):endRing a5) +
     (ax*by_+bx*ay:ℤ)*aJ)=0:=by rw[← hz,← hprod,sub_self]
   push_cast at this;rw[← this];noncomm_ring
  obtain ⟨ha,hb⟩:=dm hdiff
  have haz:az=ax*ay-2*bx*by_:=by omega
  have hbz:bz=ax*by_+bx*ay:=by omega
  change (az:ℂ)+(bz:ℂ)*w=((ax:ℂ)+(bx:ℂ)*w)*((ay:ℂ)+(by_:ℂ)*w)
  rw[haz,hbz];push_cast;linear_combination -(bx:ℂ)*(by_:ℂ)*i8
lemma h5 (a b:ℤ) :
 d8 ((a:endRing a5)+b*aJ)=(a:ℂ)+(b:ℂ)*w:=by
 have hd:d8 aJ=w:=by
  set ad:=(ah aJ).choose;set bd:=(ah aJ).choose_spec.choose
  have h:aJ=ad+bd*aJ:=(ah aJ).choose_spec.choose_spec
  have:(ad:endRing a5)+(bd-1:ℤ)*aJ=0:=by
   push_cast
   calc (ad:endRing a5)+(bd-1)*aJ=(ad+bd*aJ)-aJ:=by noncomm_ring
     _=0:=by rw[← h,sub_self]
  obtain ⟨ha,hb⟩:=dm this
  have hb1:bd=1:=by omega
  change (ad:ℂ)+(bd:ℂ)*w=w;simp[ha,hb1]
 simp[map_add,map_mul,map_intCast,hd]
lemma dk (z:endAlgebra a5) :
 ∃ p q:ℚ,z=p ⊗ₜ[ℤ] 1+q ⊗ₜ[ℤ] aJ:=by
 induction z using TensorProduct.induction_on with
 | zero=>exact ⟨0,0,by simp⟩
 | tmul r x =>
  obtain ⟨a,b,rfl⟩:=ah x
  refine ⟨r*a,r*b,?_⟩
  rw[TensorProduct.tmul_add]
  have h1:r ⊗ₜ[ℤ] (a:endRing a5)=(r*a) ⊗ₜ[ℤ] (1:endRing a5):=by
   rw[show (a:endRing a5)=a • (1:endRing a5) by simp,
    ← TensorProduct.smul_tmul,zsmul_eq_mul,mC (a:ℚ) r]
  have h2:r ⊗ₜ[ℤ] ((b:endRing a5)*aJ)=(r*b) ⊗ₜ[ℤ] aJ:=by
   rw[show (b:endRing a5)*aJ=b • aJ by simp[zsmul_eq_mul],
    ← TensorProduct.smul_tmul,zsmul_eq_mul,mC (b:ℚ) r]
  rw[h1,h2]
 | add z₁ z₂ ih₁ ih₂ =>
  rcases ih₁ with ⟨q1,q5,rfl⟩;rcases ih₂ with ⟨q4,q3,rfl⟩
  refine ⟨q1+q4,q5+q3,?_⟩
  rw[TensorProduct.add_tmul,TensorProduct.add_tmul];abel
noncomputable def gk:endAlgebra a5 →+* ℂ :=(Algebra.TensorProduct.lift (Algebra.ofId ℚ ℂ)
  { d8 with commutes':=fun n=>map_intCast d8 n }
  (fun _ _=>mC _ _)).toRingHom
lemma eA (p q:ℚ) :
 gk (p ⊗ₜ[ℤ] (1:endRing a5)+q ⊗ₜ[ℤ] aJ)=(p:ℂ)+(q:ℂ)*w:=by
 have h1:d8 1=1:=map_one d8
 have hd:d8 aJ=w:=by simpa using h5 0 1
 rw[map_add];change (p:ℂ)*d8 1+(q:ℂ)*d8 aJ=_;rw[h1,hd,mO]
lemma ia {p q:ℚ} (h:(p:ℂ)+(q:ℂ)*w=0):p=0 ∧ q=0:=by
 have q1:(p:ℝ)=0:=by
  have:=gC Complex.re h;simp[w,s2,Complex.add_re,Complex.mul_re] at this;exact_mod_cast this
 have hp:p=0:=by exact_mod_cast q1
 subst hp;simp only[Rat.cast_zero,zA,mZ,bP,or_false] at h;exact ⟨rfl,by exact_mod_cast h⟩
lemma eQ {p q:ℚ}
 (h:p ⊗ₜ[ℤ] (1:endRing a5)+q ⊗ₜ[ℤ] aJ=0):p=0 ∧ q=0:=by
 apply ia;rw[← eA p q,h,map_zero]
lemma ix:fJ (includeEnd a5):=by
 intro x y hxy
 have h0:includeEnd a5 (x-y)=0:=by rw[map_sub,hxy,sub_self]
 obtain ⟨a,b,hx⟩:=ah (x-y)
 have heq:(a:ℚ) ⊗ₜ[ℤ] (1:endRing a5)+(b:ℚ) ⊗ₜ[ℤ] aJ=0:=by
  have:includeEnd a5 ((a:endRing a5)+b*aJ) =(a:ℚ) ⊗ₜ[ℤ] 1+(b:ℚ) ⊗ₜ[ℤ] aJ:=by
   change (1:ℚ) ⊗ₜ[ℤ] ((a:endRing a5)+b*aJ)=_
   rw[TensorProduct.tmul_add,
    show (a:endRing a5)=a • (1:endRing a5) by simp,← TensorProduct.smul_tmul,
    show (b:endRing a5)*aJ=b • aJ by simp[zsmul_eq_mul],
    ← TensorProduct.smul_tmul,zsmul_eq_mul,zsmul_eq_mul,mO,mO]
  rw[← this,← hx,h0]
 obtain ⟨ha,hb⟩:=eQ heq
 have q1:a=0:=by exact_mod_cast ha
 have q3:b=0:=by exact_mod_cast hb
 exact sZ.mp (by rw[hx,q1,q3];simp)
lemma e4 (q4 q3 q5 q1:ℚ) :
 (q4 ⊗ₜ[ℤ] (1:endRing a5)+q3 ⊗ₜ[ℤ] aJ) *(q5 ⊗ₜ[ℤ] (1:endRing a5)+q1 ⊗ₜ[ℤ] aJ) =
  (q4*q5-2*q3*q1) ⊗ₜ[ℤ] 1+(q4*q1+q3*q5) ⊗ₜ[ℤ] aJ:=by
 simp only[add_mul,mul_add,Algebra.TensorProduct.tmul_mul_tmul,mO,oM,ij]
 have h2:(q3*q1) ⊗ₜ[ℤ] (-2:endRing a5)=(-2*q3*q1) ⊗ₜ[ℤ] (1:endRing a5):=by
  rw[show (-2:endRing a5)=(-2:ℤ) • (1:endRing a5) by simp,
   ← TensorProduct.smul_tmul,zsmul_eq_mul];congr 1;push_cast;ring
 rw[h2,sub_eq_add_neg,TensorProduct.add_tmul,TensorProduct.add_tmul,
  show -(2*q3*q1) = -2*q3*q1 by ring];abel
lemma iv:IsMaximalOrder a5:=by
 constructor
 · refine ⟨⟨0,1,fun h => ?_⟩,?_,?_⟩
   · have qm:(1:ℚ) ⊗ₜ[ℤ] (1:endRing a5)=0:=h.symm
     have:(1:ℚ) ⊗ₜ[ℤ] (1:endRing a5)+(0:ℚ) ⊗ₜ[ℤ] aJ=0:=by simp[qm]
     exact one_ne_zero (eQ this).1
   · intro x y;obtain ⟨qq,qj,rfl⟩:=dk x;obtain ⟨ql,qk,rfl⟩:=dk y;rw[e4,e4]
     congr 2 <;> ring
   · intro x hx;obtain ⟨p,q,rfl⟩:=dk x
     have hpq:p ≠ 0 ∨ q ≠ 0:=by
      by_contra hc;push Not at hc;apply hx;simp[hc.1,hc.2]
     have hn:p^2+2*q^2 ≠ 0:=by
      rcases hpq with hp | hq
      · positivity
      · have:0 < q^2:=sq_pos_of_ne_zero hq;positivity
     refine ⟨(p/(p^2+2*q^2)) ⊗ₜ[ℤ] 1+(-q/(p^2+2*q^2)) ⊗ₜ[ℤ] aJ,?_⟩
     rw[e4]
     have h1:p*(p/(p^2+2*q^2))-2*q*(-q/(p^2+2*q^2))=1:=by
      field_simp[hn];ring
     have h2:p*(-q/(p^2+2*q^2))+q*(p/(p^2+2*q^2))=0:=by
      field_simp[hn];ring
     rw[h1,h2,TensorProduct.zero_tmul,aZ];rfl
 · intro z hz;obtain ⟨p,q,rfl⟩:=dk z
   have qg:IsIntegral ℤ ((p:ℂ)+(q:ℂ)*w):=by
    rw[← eA p q];rcases hz with ⟨P,qe,hP⟩
    refine ⟨P,qe,?_⟩
    have h1:=gC gk hP
    simp only[map_zero,eval₂_eq_sum_range,map_sum,map_mul,map_pow,eq_intCast,map_intCast] at h1 ⊢
    exact h1
   have q9:IsIntegral ℤ ((p:ℂ)-(q:ℂ)*w):=by
    rcases qg with ⟨P,qe,qb⟩
    refine ⟨P,qe,?_⟩
    have h1:=gC (starRingEnd ℂ) qb
    simp only[map_zero,Polynomial.eval₂_eq_sum_range,map_sum,map_mul,map_pow] at h1 ⊢
    have qh:∀ i,(starRingEnd ℂ) ((algebraMap ℤ ℂ) (P.coeff i)) =
     (algebraMap ℤ ℂ) (P.coeff i):=fun i=>by simp
    have q7:(starRingEnd ℂ) ((p:ℂ)+(q:ℂ)*w)=(p:ℂ)-(q:ℂ)*w:=by
     simp[w,s2,sub_eq_add_neg]
    simpa only [qh,q7] using h1
   have qn:IsIntegral ℤ ((2*p:ℚ):ℂ):=by
    have:((2*p:ℚ):ℂ)=((p:ℂ)+(q:ℂ)*w)+((p:ℂ)-(q:ℂ)*w):=by
     push_cast;ring
    rw[this];exact qg.add q9
   have qo:IsIntegral ℤ ((p^2+2*q^2:ℚ):ℂ):=by
    have:((p^2+2*q^2:ℚ):ℂ) =((p:ℂ)+(q:ℂ)*w)*((p:ℂ)-(q:ℂ)*w):=by
     push_cast;linear_combination (q:ℂ)^2*i8
    rw[this];exact qg.mul q9
   have q1:∀ r:ℚ,IsIntegral ℤ (r:ℂ) → ∃ m:ℤ,r=m:=by
    intro r ⟨P,qe,qb⟩
    have qp:IsIntegral ℤ r:=⟨P,qe,by
     apply (algebraMap ℚ ℂ).injective
     rw[map_zero,← qb,Polynomial.eval₂_eq_sum_range,Polynomial.eval₂_eq_sum_range]
     simp[map_sum,map_mul,map_pow]⟩
    rcases IsIntegrallyClosed.isIntegral_iff.mp qp with ⟨m,hm⟩;exact ⟨m,by exact_mod_cast hm.symm⟩
   obtain ⟨t,ht⟩:=q1 (2*p) qn;obtain ⟨n,hn⟩:=q1 (p^2+2*q^2) qo
   have q3:p=(t:ℚ)/2:=by linarith
   have qi:(8:ℚ)*q^2=(4*n-t^2:ℤ):=by
    push_cast;rw[q3] at hn;linarith
   have hq2:IsIntegral ℤ (4*q):=by
    refine ⟨X^2-C (2*(4*n-t^2)),monic_X_pow_sub_C _ (by norm_num),?_⟩
    rw[eval₂_sub,eval₂_X_pow,eval₂_C,eq_intCast];push_cast at qi ⊢;linarith
   obtain ⟨q8,qf⟩:=IsIntegrallyClosed.isIntegral_iff.mp hq2
   have q4:(q8:ℚ)=4*q:=by exact_mod_cast qf
   have q6:q8^2=2*(4*n-t^2):=by
    have:(q8:ℚ)^2=((2*(4*n-t^2):ℤ):ℚ):=by
     rw[q4];push_cast at qi ⊢;linarith
    exact_mod_cast this
   obtain ⟨s,rfl⟩ : 2 ∣ q8:=even_iff_two_dvd.mp
    (Int.even_pow.mp (even_iff_two_dvd.mpr ⟨4*n-t^2,q6⟩)).1
   have qa:q=(s:ℚ)/2:=by push_cast at q4;linarith
   have qr:t^2+2*s^2=4*n:=by
    have:(t:ℚ)^2+2*(s:ℚ)^2=4*(n:ℚ):=by
     rw[q3,qa] at hn;linarith
    exact_mod_cast this
   have q5:∀ x:ℤ,(∃ k:ℤ,x^2=2*k) → 2 ∣ x:=fun x ⟨k,hk⟩ =>
    even_iff_two_dvd.mp (Int.even_pow.mp (even_iff_two_dvd.mpr ⟨k,hk⟩)).1
   rcases q5 t ⟨2*n-s^2,by linarith⟩ with ⟨a,rfl⟩;rcases q5 s ⟨n-a^2,by linarith⟩ with ⟨b,rfl⟩
   have qc:p=a:=by rw[q3];push_cast;ring
   have qd:q=b:=by rw[qa];push_cast;ring
   refine ⟨(a:endRing a5)+b*aJ,?_⟩
   rw[qc,qd];change (1:ℚ) ⊗ₜ[ℤ] ((a:endRing a5)+b*aJ)=_
   rw[TensorProduct.tmul_add,
    show (a:endRing a5)=a • (1:endRing a5) by simp,← TensorProduct.smul_tmul,
    show (b:endRing a5)*aJ=b • aJ by simp[zsmul_eq_mul],
    ← TensorProduct.smul_tmul,zsmul_eq_mul,zsmul_eq_mul,mO,mO]
noncomputable def bb (A B:Px):a5.Point → ℤ
 | 0 => -((A^2-B^2*gE).natDegree:ℤ)
 | .some u₀ v₀ _ =>
  let N:=A^2-B^2*gE
  if v₀=0 then (N.rootMultiplicity u₀:ℤ)
  else
   let k :=if A=0 then B.rootMultiplicity u₀
    else if B=0 then A.rootMultiplicity u₀
    else min (A.rootMultiplicity u₀) (B.rootMultiplicity u₀)
   let A₁:=A /ₘ (X-C u₀)^k;let B₁:=B /ₘ (X-C u₀)^k
   if A₁.eval u₀+B₁.eval u₀*v₀ ≠ 0 then (k:ℤ)
   else (N.rootMultiplicity u₀:ℤ)-(k:ℤ)
lemma br {p:Px} (hp:p ≠ 0) (x₀:ℂ) :
 ¬(X-C x₀)^(p.rootMultiplicity x₀+1) ∣ p:=fun hc =>
 Nat.not_succ_le_self _ ((le_rootMultiplicity_iff hp).mpr hc)
lemma eB {p:Px} (hp:p ≠ 0) {x₀:ℂ} {r:ℕ}
 (h1:(X-C x₀)^r ∣ p) (h2 : ¬(X-C x₀)^(r+1) ∣ p) :
 p.rootMultiplicity x₀=r :=
 le_antisymm (nS.mp (not_le.mp fun hc=>h2 ((le_rootMultiplicity_iff hp).mp hc)))
  ((le_rootMultiplicity_iff hp).mpr h1)
lemma er {p:Px} {x₀:ℂ} {k:ℕ}
 (hk:(X-C x₀)^k ∣ p) :
 p=(X-C x₀)^k*(p /ₘ (X-C x₀)^k):=by
 have hm:((X-C x₀)^k).Monic:=(monic_X_sub_C x₀).pow k
 have q1:p %ₘ (X-C x₀)^k=0:=(modByMonic_eq_zero_iff_dvd hm).mpr hk
 have:=modByMonic_add_div p ((X-C x₀)^k);rw[q1,zA] at this;exact this.symm
lemma d1 {A B g:Px} {x₀ y₀:ℂ} (_hy:y₀^2=g.eval x₀) (hy0:y₀ ≠ 0)
 (hN:A^2-B^2*g ≠ 0) :
 let k :=if A=0 then B.rootMultiplicity x₀
  else if B=0 then A.rootMultiplicity x₀
  else min (A.rootMultiplicity x₀) (B.rootMultiplicity x₀)
 let A₁:=A /ₘ (X-C x₀)^k;let B₁:=B /ₘ (X-C x₀)^k
 A=(X-C x₀)^k*A₁ ∧ B=(X-C x₀)^k*B₁ ∧ (A₁.eval x₀ ≠ 0 ∨ B₁.eval x₀ ≠ 0) ∧
  (A₁.eval x₀+B₁.eval x₀*y₀ ≠ 0 ∨ A₁.eval x₀-B₁.eval x₀*y₀ ≠ 0) ∧
  (A₁.eval x₀+B₁.eval x₀*y₀=0 → (A^2-B^2*g).rootMultiplicity x₀ =
    2*k+(A₁^2-B₁^2*g).rootMultiplicity x₀):=by
 have q8:A ≠ 0 ∨ B ≠ 0:=by
  by_contra hc;push Not at hc;apply hN;simp[hc.1,hc.2]
 intro k A₁ B₁
 have q1:(X-C x₀)^k ∣ A ∧ (X-C x₀)^k ∣ B ∧ (¬(X-C x₀)^(k+1) ∣ A ∨ ¬(X-C x₀)^(k+1) ∣ B):=by
  by_cases hA:A=0
  · have hB:B ≠ 0:=q8.resolve_left (not_not.mpr hA)
    have hk:k=B.rootMultiplicity x₀:=by simp[k,hA]
    rw[hk];exact ⟨by simp[hA],pow_rootMultiplicity_dvd B x₀,Or.inr (br hB x₀)⟩
  · by_cases hB:B=0
    · have hk:k=A.rootMultiplicity x₀:=by simp[k,hA,hB]
      rw[hk];exact ⟨pow_rootMultiplicity_dvd A x₀,by simp[hB],Or.inl (br hA x₀)⟩
    · have hk:k=min (A.rootMultiplicity x₀) (B.rootMultiplicity x₀):=by simp[k,hA,hB]
      refine ⟨(pow_dvd_pow _ (by omega)).trans (pow_rootMultiplicity_dvd A x₀),
       (pow_dvd_pow _ (by omega)).trans (pow_rootMultiplicity_dvd B x₀),?_⟩
      rcases min_cases (A.rootMultiplicity x₀) (B.rootMultiplicity x₀) with ⟨h1,_⟩ | ⟨h1,_⟩
      · exact Or.inl (by rw[hk,h1];exact br hA x₀)
      · exact Or.inr (by rw[hk,h1];exact br hB x₀)
 have q3:A=(X-C x₀)^k*A₁:=er q1.1;have q4:B=(X-C x₀)^k*B₁:=er q1.2.1
 have q9:A₁.eval x₀ ≠ 0 ∨ B₁.eval x₀ ≠ 0:=by
  by_contra hc;push Not at hc;rcases dR.mpr hc.1 with ⟨u,hu⟩;rcases dR.mpr hc.2 with ⟨v,hv⟩
  rcases q1.2.2 with hna | hnb
  · exact hna ⟨u,by rw[q3,hu,pow_succ,mA0]⟩
  · exact hnb ⟨v,by rw[q4,hv,pow_succ,mA0]⟩
 have q6:A₁.eval x₀+B₁.eval x₀*y₀ ≠ 0 ∨ A₁.eval x₀-B₁.eval x₀*y₀ ≠ 0:=by
  by_contra hc;push Not at hc
  have qa:A₁.eval x₀=0:=by linear_combination (1/2:ℂ)*(hc.1+hc.2)
  have qb:B₁.eval x₀=0:=mR hy0
   (by linear_combination (1/2:ℂ)*(hc.1-hc.2))
  tauto
 refine ⟨q3,q4,q9,q6,fun _ => ?_⟩
 have q5:A^2-B^2*g=(X-C x₀)^(2*k)*(A₁^2-B₁^2*g):=by
  calc A^2-B^2*g
          = ((X-C x₀)^k*A₁)^2-((X-C x₀)^k*B₁)^2*g:=by rw[← q3,← q4]
    _=(X-C x₀)^(k+k)*(A₁^2-B₁^2*g):=by rw[pD];ring
    _=_:=by rw[two_mul]
 have q7:A₁^2-B₁^2*g ≠ 0:=fun h0=>hN (by rw[q5,h0,mZ0])
 rw[q5,rootMultiplicity_mul (m0 (w0 _ (xN x₀)) q7),rootMultiplicity_X_sub_C_pow]
lemma i1 {g:Px} {x₀ y₀:ℂ} (hy:y₀^2=g.eval x₀)
 (_hg_sep:y₀=0 → g.rootMultiplicity x₀=1)
 {A₁ B₁ A₂ B₂:Px} (q5:A₁^2-B₁^2*g ≠ 0) (q3:A₂^2-B₂^2*g ≠ 0) :
 let qf:=fun A B:Px =>
  let N:=A^2-B^2*g
  if y₀=0 then (N.rootMultiplicity x₀:ℤ)
  else
   let k :=if A=0 then B.rootMultiplicity x₀
    else if B=0 then A.rootMultiplicity x₀
    else min (A.rootMultiplicity x₀) (B.rootMultiplicity x₀)
   let a₁:=A /ₘ (X-C x₀)^k;let b₁:=B /ₘ (X-C x₀)^k
   if a₁.eval x₀+b₁.eval x₀*y₀ ≠ 0 then (k:ℤ)
   else (N.rootMultiplicity x₀:ℤ)-(k:ℤ)
 (A₁*A₂+B₁*B₂*g)^2-(A₁*B₂+A₂*B₁)^2*g ≠ 0 ∧ qf (A₁*A₂+B₁*B₂*g) (A₁*B₂+A₂*B₁)=qf A₁ B₁+qf A₂ B₂:=by
 have qa:(A₁*A₂+B₁*B₂*g)^2-(A₁*B₂+A₂*B₁)^2*g =(A₁^2-B₁^2*g)*(A₂^2-B₂^2*g):=by ring
 have qk:(A₁*A₂+B₁*B₂*g)^2-(A₁*B₂+A₂*B₁)^2*g ≠ 0:=by
  rw[qa];exact m0 q5 q3
 intro qf
 refine ⟨qk,?_⟩
 by_cases hy0:y₀=0
 · simp only[qf,hy0,↓reduceIte,qa,rootMultiplicity_mul (m0 q5 q3),Nat.cast_add]
 ·
  have q9:∀ M:ℕ,∃ S:Px,S.eval x₀=y₀ ∧ (X-C x₀)^M ∣ S^2-g:=by
   intro M
   induction M with
   | zero=>exact ⟨C y₀,eC,by simp⟩
   | succ n ih =>
    rcases ih with ⟨S,hS0,q,hq⟩
    by_cases hn:n=0
    · subst hn
      refine ⟨C y₀,eC,?_⟩
      rw[zA,pow_one,dR,IsRoot,eS,eW,eC,hy,sub_self]
    · let c:ℂ := -q.eval x₀/(2*y₀)
      refine ⟨S+C c*(X-C x₀)^n,?_,?_⟩
      · simp[hS0,zero_pow hn]
      · have h1:(S+C c*(X-C x₀)^n)^2-g =(X-C x₀)^n*(q+C (2*c)*S+C (c^2)*(X-C x₀)^n):=by
         calc (S+C c*(X-C x₀)^n)^2-g
                 = (S^2-g)+(X-C x₀)^n *(C (2*c)*S+C (c^2)*(X-C x₀)^n):=by
                  simp only[map_mul,map_ofNat,map_pow];ring
           _=_:=by rw[hq];ring
        rw[h1,pow_succ]
        refine mul_dvd_mul_left _ (dR.mpr ?_)
        simp only[IsRoot,eD,eV,eC,eW,eS,eX,sub_self,zero_pow hn,mZ0,aZ,hS0]
        dsimp only[c];field_simp[hy0];ring
  let M:=(A₁^2-B₁^2*g).rootMultiplicity x₀ +(A₂^2-B₂^2*g).rootMultiplicity x₀+2
  obtain ⟨S,hS0,qd⟩:=q9 M
  have q7:∀ A B:Px,A^2-B^2*g ≠ 0 → (A^2-B^2*g).rootMultiplicity x₀ < M →
   A+B*S ≠ 0 ∧ qf A B=((A+B*S).rootMultiplicity x₀:ℤ):=by
   intro A B hN hlt;obtain ⟨qA,qB,_,qK,qz⟩:=d1 hy hy0 hN
   set k:=if A=0 then B.rootMultiplicity x₀
    else if B=0 then A.rootMultiplicity x₀
    else min (A.rootMultiplicity x₀) (B.rootMultiplicity x₀)
   set a₁:=A /ₘ (X-C x₀)^k;set b₁:=B /ₘ (X-C x₀)^k
   have qy:A+B*S=(X-C x₀)^k*(a₁+b₁*S):=by
    calc A+B*S=(X-C x₀)^k*a₁+(X-C x₀)^k*b₁*S:=by rw[← qA,← qB]
      _=_:=by ring
   have q8:(A+B*S)*(A-B*S)=(A^2-B^2*g)-B^2*(S^2-g):=by
    ring
   have q6:A+B*S ≠ 0 ∧ A-B*S ≠ 0:=by
    by_contra hc
    have h0:(A+B*S)*(A-B*S)=0:=by
     by_cases h1:A+B*S=0
     · simp[h1]
     · simp[not_not.mp (not_and.mp hc h1)]
    rw[h0] at q8
    have qw:(X-C x₀)^M ∣ A^2-B^2*g:=by
     have:A^2-B^2*g=B^2*(S^2-g):=sZ.mp q8.symm;rw[this];exact dvd_mul_of_dvd_right qd _
    have hle:=(le_rootMultiplicity_iff hN).mpr qw;omega
   refine ⟨q6.1,?_⟩
   dsimp only[qf];simp only[hy0,↓reduceIte]
   change (if a₁.eval x₀+b₁.eval x₀*y₀ ≠ 0 then (k:ℤ)
    else ((A^2-B^2*g).rootMultiplicity x₀:ℤ)-k)=_
   by_cases qm:a₁.eval x₀+b₁.eval x₀*y₀ ≠ 0
   · rw[if_pos qm]
     have qn:a₁+b₁*S ≠ 0:=fun h0=>qm (by
      have:=gC (eval x₀) h0;simpa [hS0] using this)
     have qD:(a₁+b₁*S).rootMultiplicity x₀=0 :=rZ (by simpa [IsRoot,hS0] using qm)
     rw[qy,rootMultiplicity_mul (m0 (w0 k (xN x₀)) qn),rootMultiplicity_X_sub_C_pow,qD,aZ]
   · simp only[qm,↓reduceIte];push Not at qm
     have qi:a₁.eval x₀-b₁.eval x₀*y₀ ≠ 0:=qK.resolve_left (not_not.mpr qm)
     have qq:A-B*S=(X-C x₀)^k*(a₁-b₁*S):=by
      calc A-B*S=(X-C x₀)^k*a₁-(X-C x₀)^k*b₁*S:=by rw[← qA,← qB]
        _=_:=by ring
     have qt:(A-B*S).rootMultiplicity x₀=k:=by
      have qu:a₁-b₁*S ≠ 0:=fun h0=>qi (by
       have:=gC (eval x₀) h0;simpa [hS0] using this)
      rw[qq,rootMultiplicity_mul (m0 (w0 k (xN x₀)) qu),rootMultiplicity_X_sub_C_pow,
       rZ (by simpa [IsRoot,hS0] using qi),aZ]
     have q4:(A+B*S)*(A-B*S) ≠ 0:=m0 q6.1 q6.2
     have qe:((A+B*S)*(A-B*S)).rootMultiplicity x₀ =(A^2-B^2*g).rootMultiplicity x₀:=by
      set r:=(A^2-B^2*g).rootMultiplicity x₀
      have q1:(X-C x₀)^(r+1) ∣ B^2*(S^2-g) :=
       dvd_mul_of_dvd_right ((pow_dvd_pow _ (by omega)).trans qd) _
      apply eB q4
      · rw[q8]
        exact dvd_sub (pow_rootMultiplicity_dvd _ x₀)
         ((pow_dvd_pow _ (Nat.le_succ r)).trans q1)
      · intro hc;rw[q8] at hc
        have:(X-C x₀)^(r+1) ∣ A^2-B^2*g:=by
         simpa using dvd_add hc q1
        exact br hN x₀ this
     rw[rootMultiplicity_mul q4,qt] at qe;omega
  have ql:(A₁^2-B₁^2*g).rootMultiplicity x₀ < M:=by dsimp[M];omega
  have qo:(A₂^2-B₂^2*g).rootMultiplicity x₀ < M:=by dsimp[M];omega
  have qp:((A₁*A₂+B₁*B₂*g)^2-(A₁*B₂+A₂*B₁)^2*g).rootMultiplicity x₀ <M:=by
   rw[qa,rootMultiplicity_mul (m0 q5 q3)];dsimp[M];omega
  obtain ⟨qc,qj⟩:=q7 A₁ B₁ q5 ql;obtain ⟨qb,qg⟩:=q7 A₂ B₂ q3 qo;obtain ⟨qx,qs⟩:=q7 _ _ qk qp
  rw[qj,qg,qs]
  have qh:(A₁*A₂+B₁*B₂*g)+(A₁*B₂+A₂*B₁)*S =(A₁+B₁*S)*(A₂+B₂*S)-B₁*B₂*(S^2-g):=by ring
  have qH:((A₁+B₁*S)*(A₂+B₂*S)).rootMultiplicity x₀ < M:=by
   rw[rootMultiplicity_mul (m0 qc qb)]
   have qI:∀ (A B:Px) (hN:A^2-B^2*g ≠ 0)
    (ho:qf A B=((A+B*S).rootMultiplicity x₀:ℤ)),
    (A+B*S).rootMultiplicity x₀ ≤ (A^2-B^2*g).rootMultiplicity x₀:=by
    intro A B hN ho;obtain ⟨qA,qB,_,_,_⟩:=d1 hy hy0 hN
    set k:=if A=0 then B.rootMultiplicity x₀
     else if B=0 then A.rootMultiplicity x₀
     else min (A.rootMultiplicity x₀) (B.rootMultiplicity x₀)
    dsimp only[qf] at ho;simp only[hy0,↓reduceIte] at ho
    change (if (A /ₘ (X-C x₀)^k).eval x₀+(B /ₘ (X-C x₀)^k).eval x₀*y₀ ≠ 0
     then (k:ℤ) else ((A^2-B^2*g).rootMultiplicity x₀:ℤ)-k)=_ at ho
    split_ifs at ho with qm
    · have qG:A^2-B^2*g=(X-C x₀)^(2*k) *((A /ₘ (X-C x₀)^k)^2-(B /ₘ (X-C x₀)^k)^2*g):=by
       conv_lhs=>rw[qA,qB]
       rw[pow_mul'];ring
      have:=(le_rootMultiplicity_iff hN).mpr ⟨_,qG⟩;omega
    · omega
   have h1:=qI A₁ B₁ q5 qj;have h2:=qI A₂ B₂ q3 qg;dsimp[M];omega
  have qr:((A₁*A₂+B₁*B₂*g)+(A₁*B₂+A₂*B₁)*S).rootMultiplicity x₀ =
   ((A₁+B₁*S)*(A₂+B₂*S)).rootMultiplicity x₀:=by
   set r:=((A₁+B₁*S)*(A₂+B₂*S)).rootMultiplicity x₀;have qF:(A₁+B₁*S)*(A₂+B₂*S) ≠ 0:=m0 qc qb
   have q1:(X-C x₀)^(r+1) ∣ B₁*B₂*(S^2-g) :=
    dvd_mul_of_dvd_right ((pow_dvd_pow _ (by omega)).trans qd) _
   have qJ:(X-C x₀)^r ∣ (A₁*A₂+B₁*B₂*g)+(A₁*B₂+A₂*B₁)*S:=by
    rw[qh]
    exact dvd_sub (pow_rootMultiplicity_dvd _ x₀)
     ((pow_dvd_pow _ (Nat.le_succ r)).trans q1)
   refine eB qx qJ (fun hc => ?_)
   have qC:(X-C x₀)^(r+1) ∣ (A₁+B₁*S)*(A₂+B₂*S):=by
    have:=dvd_add hc q1;rwa[qh,sub_add_cancel] at this
   exact br qF x₀ qC
  rw[qr,rootMultiplicity_mul (m0 qc qb),Nat.cast_add]
lemma i2 {A₁ B₁ A₂ B₂:Px}
 (q1:A₁^2-B₁^2*gE ≠ 0) (q3:A₂^2-B₂^2*gE ≠ 0) (Q:a5.Point) :
 bb (A₁*A₂+B₁*B₂*gE) (A₁*B₂+A₂*B₁) Q=bb A₁ B₁ Q+bb A₂ B₂ Q:=by
 rcases Q with _ | @⟨u₀,v₀,h'⟩
 · simp only[bb,show (A₁*A₂+B₁*B₂*gE)^2-(A₁*B₂+A₂*B₁)^2*gE =(A₁^2-B₁^2*gE)*(A₂^2-B₂^2*gE) by ring,
    nU q1 q3,Nat.cast_add];ring
 · have heq:v₀^2=gE.eval u₀:=by rw[cd];exact (ai u₀ v₀).mp h'
   exact (i1 heq (fun _=>le_antisymm (by
    by_contra hgt;push Not at hgt;have q6:(X-C u₀)^2 ∣ gE:=(le_rootMultiplicity_iff bQ).mp hgt
    have q7:u₀^3+4*u₀^2+2*u₀=0:=by
     rw[← cd,← heq,‹v₀=0›];norm_num
    have q4:3*u₀^2+8*u₀+2=0:=by
     rcases q6 with ⟨q,hq⟩
     have:=gC (fun p=>(derivative p).eval u₀) hq
     have q5:derivative gE=C 3*X^2+C 8*X+C 2:=by
      unfold gE;simp[derivative_pow,map_ofNat];ring
     have h1:(derivative gE).eval u₀=0:=by
      rw[hq];simp[sq,derivative_mul]
     rw[q5] at h1;simpa using h1
    rcases bW q7 with rfl | rfl | rfl
    · norm_num at q4
    · have hs:s2=1:=by linear_combination -(1/4:ℂ)*(q4-3*bZ)
      have:=bZ;rw[hs] at this;norm_num at this
    · have hs:s2 = -1:=by linear_combination (1/4:ℂ)*(q4-3*bZ)
      have:=bZ;rw[hs] at this;norm_num at this)
    ((rootMultiplicity_pos bQ).mpr (by rw[IsRoot,← heq,‹v₀=0›];norm_num)))
    q1 q3).2
lemma dO {A B:Px} (hN:A^2-B^2*gE ≠ 0)
 {u₀ v₀:ℂ} (h:a5.Nonsingular u₀ v₀) :
 0 ≤ bb A B (.some u₀ v₀ h):=by
 have heq:v₀^2=gE.eval u₀:=by rw[cd];exact (ai u₀ v₀).mp h
 dsimp only[bb]
 by_cases hv:v₀=0
 · simp[hv]
 · simp only[hv,↓reduceIte]
   set k:=if A=0 then B.rootMultiplicity u₀
    else if B=0 then A.rootMultiplicity u₀
    else min (A.rootMultiplicity u₀) (B.rootMultiplicity u₀)
   by_cases q1:(A /ₘ (X-C u₀)^k).eval u₀+(B /ₘ (X-C u₀)^k).eval u₀*v₀ ≠ 0
   · rw[if_pos q1];exact Nat.cast_nonneg _
   · rw[if_neg q1];obtain ⟨_,_,_,_,q3⟩:=d1 heq hv hN;have:=q3 (not_not.mp q1);omega
lemma h6 {A B:Px} (hN:A^2-B^2*gE ≠ 0) (u₀:ℂ) :
 ∃ (v₀:ℂ) (hv:v₀^2=u₀^3+4*u₀^2+2*u₀),(if hv0:v₀=0 then bb A B (aI u₀ 0 (by rw[← hv0];exact hv))
   else bb A B (aI u₀ v₀ hv)+bb A B (aI u₀ (-v₀) (by rw[nQ];exact hv))) =
    ((A^2-B^2*gE).rootMultiplicity u₀:ℤ):=by
 obtain ⟨v₀,hv⟩:=ae u₀
 refine ⟨v₀,hv,?_⟩
 by_cases hv0:v₀=0
 · subst hv0;simp[bb,aI]
 · rw[dif_neg hv0]
   have heq:v₀^2=gE.eval u₀:=by rw[cd];exact hv
   obtain ⟨_,_,_,q4,q9⟩:=d1 heq hv0 hN;have q3 : -v₀ ≠ 0:=g0.mpr hv0
   set k:=if A=0 then B.rootMultiplicity u₀
    else if B=0 then A.rootMultiplicity u₀
    else min (A.rootMultiplicity u₀) (B.rootMultiplicity u₀)
   simp only[bb,aI,hv0,q3,↓reduceIte,mul_neg,← sub_eq_add_neg]
   change (if (A /ₘ (X-C u₀)^k).eval u₀+(B /ₘ (X-C u₀)^k).eval u₀*v₀ ≠ 0 then (k:ℤ)
    else ((A^2-B^2*gE).rootMultiplicity u₀:ℤ)-k) +
    (if (A /ₘ (X-C u₀)^k).eval u₀-(B /ₘ (X-C u₀)^k).eval u₀*v₀ ≠ 0 then (k:ℤ)
     else ((A^2-B^2*gE).rootMultiplicity u₀:ℤ)-k)=_
   by_cases h1:(A /ₘ (X-C u₀)^k).eval u₀+(B /ₘ (X-C u₀)^k).eval u₀*v₀ ≠ 0
   · by_cases h2:(A /ₘ (X-C u₀)^k).eval u₀-(B /ₘ (X-C u₀)^k).eval u₀*v₀ ≠ 0
     · rw[if_pos h1,if_pos h2];obtain ⟨q5,q7,_,_,_⟩:=d1 heq hv0 hN;set a₁:=A /ₘ (X-C u₀)^k
       set b₁:=B /ₘ (X-C u₀)^k
       have q8:A^2-B^2*gE=(X-C u₀)^(2*k)*(a₁^2-b₁^2*gE):=by
        calc A^2-B^2*gE
                = ((X-C u₀)^k*a₁)^2-((X-C u₀)^k*b₁)^2*gE:=by rw[← q5,← q7]
          _=(X-C u₀)^(k+k)*(a₁^2-b₁^2*gE):=by rw[pD];ring
          _=_:=by rw[two_mul]
       have q1:(a₁^2-b₁^2*gE).eval u₀ ≠ 0:=by
        have:(a₁^2-b₁^2*gE).eval u₀ =(a₁.eval u₀+b₁.eval u₀*v₀)*(a₁.eval u₀-b₁.eval u₀*v₀):=by
         simp only[eS,eW,eV,← heq];ring
        rw[this];exact m0 h1 h2
       have q6:a₁^2-b₁^2*gE ≠ 0:=fun h0=>q1 (by simp[h0])
       rw[q8,rootMultiplicity_mul (m0 (w0 _ (xN u₀)) q6),rootMultiplicity_X_sub_C_pow,rZ q1]
       push_cast;ring
     · rw[if_pos h1,if_neg h2];ring
   · have h2:=q4.resolve_left h1;rw[if_neg h1,if_pos h2];ring
noncomputable def cw (A B:Px):a5.Point:=by
 classical
 let N:=A^2-B^2*gE
 exact N.roots.toFinset.sum fun u₀ =>
  let v₀:=(ae u₀).choose;let hv:=(ae u₀).choose_spec
  if hv0:v₀=0 then
   bb A B (aI u₀ 0 (by rw[← hv0];exact hv)) • aI u₀ 0 (by rw[← hv0];exact hv)
  else
   bb A B (aI u₀ v₀ hv) • aI u₀ v₀ hv +bb A B (aI u₀ (-v₀) (by rw[nQ];exact hv)) •
     aI u₀ (-v₀) (by rw[nQ];exact hv)
lemma cn {A B:Px} {u₀ v₀:ℂ} (h:a5.Nonsingular u₀ v₀)
 (q1:(A^2-B^2*gE).eval u₀ ≠ 0) :
 bb A B (.some u₀ v₀ h)=0:=by
 have hN:A^2-B^2*gE ≠ 0:=fun h0=>q1 (by simp[h0])
 have q3:(A^2-B^2*gE).rootMultiplicity u₀=0:=rZ q1;have q4:=dO hN h;obtain ⟨v₁,hv₁,hsum⟩:=h6 hN u₀
 rw[q3,Nat.cast_zero] at hsum;have heq:=(ai u₀ v₀).mp h
 rcases qE.mp (heq.trans hv₁.symm) with rfl | rfl
 · by_cases hv0:v₀=0
   · subst hv0;simpa [aI] using hsum
   · rw[dif_neg hv0] at hsum;have h2:=dO hN ((ai u₀ (-v₀)).mpr (by rw[nQ];exact hv₁))
     simp only[aI] at hsum;omega
 · by_cases hv0:v₁=0
   · subst hv0;simpa [aI] using hsum
   · rw[dif_neg hv0] at hsum;have h1:=dO hN ((ai u₀ v₁).mpr hv₁);simp only[aI] at hsum;omega
lemma ci {A B:Px} (hN:A^2-B^2*gE ≠ 0) (T:Finset ℂ)
 (hT:∀ u₀,(A^2-B^2*gE).eval u₀=0 → u₀ ∈ T) :
 cw A B=T.sum fun u₀ =>
  let v₀:=(ae u₀).choose;let hv:=(ae u₀).choose_spec
  if hv0:v₀=0 then
   bb A B (aI u₀ 0 (by rw[← hv0];exact hv)) • aI u₀ 0 (by rw[← hv0];exact hv)
  else
   bb A B (aI u₀ v₀ hv) • aI u₀ v₀ hv +bb A B (aI u₀ (-v₀) (by rw[nQ];exact hv)) •
     aI u₀ (-v₀) (by rw[nQ];exact hv):=by
 classical
 unfold cw
 refine Finset.sum_subset (fun u hu => ?_) (fun u _ hnu => ?_)
 · simp only[mT,rP hN,IsRoot] at hu;exact hT u hu
 · have q1:(A^2-B^2*gE).eval u ≠ 0:=by
    simpa [mT,rP hN,IsRoot] using hnu
   set vu:=(ae u).choose;set q3:=(ae u).choose_spec;dsimp only;split_ifs with hvu0
   · have h0:bb A B (aI u 0 (by rw[← hvu0];exact q3))=0 :=cn _ q1
     exact (congrArg (· • _) h0).trans (zero_zsmul _)
   · have h1:bb A B (aI u vu q3)=0:=cn _ q1
     have h2:bb A B (aI u (-vu) (by rw[nQ];exact q3))=0 :=cn _ q1
     simp only[aI] at h1 h2 ⊢;rw[h1,h2,zero_zsmul,zero_zsmul,aZ]
lemma dh {A₁ B₁ A₂ B₂:Px}
 (q1:A₁^2-B₁^2*gE ≠ 0) (q3:A₂^2-B₂^2*gE ≠ 0) :
 cw (A₁*A₂+B₁*B₂*gE) (A₁*B₂+A₂*B₁) =cw A₁ B₁+cw A₂ B₂:=by
 classical
 have q4:(A₁*A₂+B₁*B₂*gE)^2-(A₁*B₂+A₂*B₁)^2*gE =(A₁^2-B₁^2*gE)*(A₂^2-B₂^2*gE):=by ring
 have q5:(A₁*A₂+B₁*B₂*gE)^2-(A₁*B₂+A₂*B₁)^2*gE ≠ 0:=by
  rw[q4];exact m0 q1 q3
 let T:=(A₁^2-B₁^2*gE).roots.toFinset ∪ (A₂^2-B₂^2*gE).roots.toFinset
 rw[ci q5 T (fun u hu=>by
  rw[q4,eV] at hu;simp only[T,Finset.mem_union,mT,rP q1,rP q3,IsRoot]
  exact mZ.mp hu),
  ci q1 T (fun u hu=>by
   simp[T,rP q1,IsRoot,hu]),
  ci q3 T (fun u hu=>by
   simp[T,rP q3,IsRoot,hu]),
  ← fD]
 refine fG rfl (fun u _ => ?_)
 set vu:=(ae u).choose;set q6:=(ae u).choose_spec;dsimp only;split_ifs with hv0
 · have h:=i2 q1 q3 (aI u 0 (by rw[← hv0];exact q6));simp only[aI] at h ⊢;rw[h,add_zsmul]
 · have h1:=i2 q1 q3 (aI u vu q6);have h2:=i2 q1 q3 (aI u (-vu) (by rw[nQ];exact q6))
   simp only[aI] at h1 h2 ⊢;rw[h1,h2,add_zsmul,add_zsmul];abel
lemma el {c:ℂ} (hc:c ≠ 0):cw (C c) 0=0:=by
 have hN:(C c)^2-(0:Px)^2*gE ≠ 0:=by simp[hc]
 rw[ci hN ∅ (fun u hu=>by simp[hc] at hu),Finset.sum_empty]
lemma eR (u₀:ℂ):cw (X-C u₀) 0=0:=by
 classical
 have hN:(X-C u₀)^2-(0:Px)^2*gE ≠ 0 :=by simpa using w0 2 (xN u₀)
 rw[ci hN {u₀} (fun u hu=>by
  simp only[sq,zM0,sub_zero,eV,eS,eX,eC,mul_self_eq_zero] at hu
  exact fS.mpr (sZ.mp hu)),fQ]
 set v₀:=(ae u₀).choose;have hv:=(ae u₀).choose_spec;dsimp only;split_ifs with hv0
 · have ho:bb (X-C u₀) 0 (aI u₀ 0 (by rw[← hv0];exact hv))=2:=by
    simp[bb,aI,rootMultiplicity_X_sub_C_pow]
   rw[ho,zM,bl]
 · have q1:∀ (v:ℂ) (h:v^2=u₀^3+4*u₀^2+2*u₀),v ≠ 0 → bb (X-C u₀) 0 (aI u₀ v h)=1:=by
    intro v h hvn
    have q3:(X-C u₀) /ₘ (X-C u₀)=1:=by
     have h1:=modByMonic_add_div (X-C u₀) (X-C u₀)
     rw[(modByMonic_eq_zero_iff_dvd (monic_X_sub_C u₀)).mpr dvd_rfl,zA] at h1
     exact mL (xN u₀) (by rw[mO];exact h1)
    simp[bb,aI,hvn,xN u₀,rootMultiplicity_X_sub_C,q3]
   rw[q1 v₀ hv hv0,q1 (-v₀) (by rw[nQ];exact hv) (g0.mpr hv0),one_smul,one_smul,← bn (h:=hv),
    add_neg_cancel]
lemma es {A:Px} (hA:A ≠ 0):cw A 0=0:=by
 have q4:=(aS A).eq_prod_roots;rw[q4];have q3:A.leadingCoeff ≠ 0:=lN.mpr hA
 have q1:∀ M:Multiset ℂ,(M.map fun r=>X-C r).prod ≠ 0 ∧ cw (M.map fun r=>X-C r).prod 0=0:=by
  intro M
  induction M using Multiset.induction_on with
  | empty =>
   simp only[Multiset.map_zero,Multiset.prod_zero];exact ⟨one_ne_zero,by simpa using el one_ne_zero⟩
  | cons r M ih =>
   simp only[Multiset.map_cons,Multiset.prod_cons]
   refine ⟨m0 (xN r) ih.1,?_⟩
   have h:=dh (A₁:=X-C r) (B₁:=0) (A₂:=(M.map fun a=>X-C a).prod)
    (B₂:=0) (by simpa using w0 2 (xN r))
    (by simpa using w0 2 ih.1)
   simpa [eR r,ih.2] using h
 have h:=dh (A₁:=C A.leadingCoeff) (B₁:=0)
  (A₂:=(A.roots.map fun a=>X-C a).prod) (B₂:=0)
  (by simp[q3]) (by simpa using w0 2 (q1 A.roots).1)
 simpa [el q3,(q1 A.roots).2] using h
lemma g2 (m c:ℂ):cw (-(C m*X+C c)) 1=0:=by
 classical
 let A := -(C m*X+C c);let N:=A^2-(1:Px)^2*gE
 have qu:N.natDegree=3:=by
  have qF:(A^2).natDegree ≤ 2:=by
   rw[natDegree_pow]
   have:A.natDegree ≤ 1:=by
    dsimp only[A];rw[nG]
    refine lT (nL _ _) (max_le ?_ (by simp))
    exact lT (nM _ _) (by simp)
   omega
  have h1:N = -gE+A^2:=by dsimp only[N];ring
  rw[h1,natDegree_add_eq_left_of_natDegree_lt (by rw[nG,bM];omega),nG,bM]
 have hN:N ≠ 0:=fun h0=>by rw[h0,natDegree_zero] at qu;omega
 have qw:N.leadingCoeff = -1:=by
  rw[leadingCoeff,qu]
  have qz:(A^2).coeff 3=0:=cZ (by
   rw[natDegree_pow]
   have:A.natDegree ≤ 1:=by
    dsimp only[A];rw[nG]
    exact lT (nL _ _)
     (max_le (lT (nM _ _) (by simp)) (by simp))
   omega)
  dsimp only[N];simp[qz,gE]
 have qt:N.roots.card=3:=by
  have:=(aS N).natDegree_eq_card_roots;omega
 obtain ⟨u₁,u₂,q1,q3⟩ : ∃ u₁ u₂ q1:ℂ,N.roots = {u₁,u₂,q1}:=by
  obtain ⟨u₁,hu₁⟩:=Multiset.card_pos_iff_exists_mem.mp (by omega:0 < Multiset.card N.roots)
  set q9:=N.roots.erase u₁;have qd:N.roots=u₁ ::ₘ q9:=(Multiset.cons_erase hu₁).symm
  have hc1:Multiset.card q9=2:=by have:=gC Multiset.card qd;simp at this;omega
  obtain ⟨u₂,hu₂⟩:=Multiset.card_pos_iff_exists_mem.mp (by omega:0 < Multiset.card q9)
  set M₂:=q9.erase u₂;have qe:q9=u₂ ::ₘ M₂:=(Multiset.cons_erase hu₂).symm
  have hc2:Multiset.card M₂=1:=by have:=gC Multiset.card qe;simp at this;omega
  obtain ⟨q1,qo⟩:=Multiset.card_eq_one.mp hc2;exact ⟨u₁,u₂,q1,by rw[qd,qe,qo];rfl⟩
 have qk:N = -((X-C u₁)*(X-C u₂)*(X-C q1)):=by
  have qC:=(aS N).eq_prod_roots;rw[qC,qw,q3];simp;ring
 have q5:u₁+u₂+q1=m^2-4 ∧ u₁*u₂+u₂*q1+q1*u₁=2-2*m*c:=by
  have hc2:=gC (fun p=>p.coeff 2) qk
  have hc1:=gC (fun p=>p.coeff 1) qk
  have qx:N.coeff 2=m^2-4:=by
   dsimp only[N,A,gE]
   have q7:(-(C m*X+C c))^2-1^2*(X^3+C 4*X^2+C 2*X) = -X^3+C (m^2-4)*X^2+C (2*m*c-2)*X+C (c^2):=by
    simp only[map_sub,map_mul,map_pow,map_ofNat];ring
   rw[q7];simp only[coeff_add,coeff_neg,coeff_X_pow,coeff_C_mul,coeff_X,coeff_C];norm_num
  have qD:N.coeff 1=2*m*c-2:=by
   dsimp only[N,A,gE]
   have q7:(-(C m*X+C c))^2-1^2*(X^3+C 4*X^2+C 2*X) = -X^3+C (m^2-4)*X^2+C (2*m*c-2)*X+C (c^2):=by
    simp only[map_sub,map_mul,map_pow,map_ofNat];ring
   rw[q7];simp only[coeff_add,coeff_neg,coeff_X_pow,coeff_C_mul,coeff_X,coeff_C];norm_num
  have hR : -((X-C u₁)*(X-C u₂)*(X-C q1)) = -X^3+C (u₁+u₂+q1)*X^2 +
    C (-(u₁*u₂+u₂*q1+q1*u₁))*X+C (u₁*u₂*q1):=by
   simp only[map_add,map_neg,map_mul];ring
  rw[qx,hR] at hc2;rw[qD,hR] at hc1
  simp only[coeff_add,coeff_neg,coeff_X_pow,coeff_C_mul,coeff_X,coeff_C] at hc2 hc1
  norm_num at hc2 hc1;exact ⟨hc2.symm,by linear_combination hc1⟩
 have qh:∀ u ∈ ({u₁,u₂,q1} : Multiset ℂ),(m*u+c)^2=u^3+4*u^2+2*u:=by
  intro u hu;have h0:N.eval u=0:=(rP hN).mp (by rwa[q3]);dsimp only[N,A] at h0
  simp only[eS,eW,eG,eD,eV,eC,eX,eO,cd] at h0;linear_combination h0
 have h1:=qh u₁ (by simp);have h2:=qh u₂ (by simp);have h3:=qh q1 (by simp)
 let Q₁:=aI u₁ (m*u₁+c) h1;let Q₂:=aI u₂ (m*u₂+c) h2;let qb:=aI q1 (m*q1+c) h3
 have qn:∀ (u:ℂ) (hu:(m*u+c)^2=u^3+4*u^2+2*u),let v₀:=(ae u).choose
  let hv:=(ae u).choose_spec
  (if hv0:v₀=0 then
   bb A 1 (aI u 0 (by rw[← hv0];exact hv)) • aI u 0 (by rw[← hv0];exact hv)
   else
    bb A 1 (aI u v₀ hv) • aI u v₀ hv +bb A 1 (aI u (-v₀) (by rw[nQ];exact hv)) •
      aI u (-v₀) (by rw[nQ];exact hv)) =
    (N.rootMultiplicity u:ℤ) • aI u (m*u+c) hu:=by
  intro u hu v₀ hv;split_ifs with hv0
  · have qA:m*u+c=0 :=
     (wZ (by norm_num:2 ≠ 0)).mp (by have hv':v₀^2=u^3+4*u^2+2*u:=hv;rw[hu,← hv',hv0];norm_num)
    have he:aI u (m*u+c) hu=aI u 0 (by rw[← hv0];exact hv):=aC rfl qA;rw[he];simp[bb,aI,N]
  · have qj : -v₀ ≠ 0:=g0.mpr hv0
    have q4:∀ (v:ℂ) (h':v^2=u^3+4*u^2+2*u),v ≠ 0 → v ≠ m*u+c → bb A 1 (aI u v h')=0:=by
     intro v h' hvn hvne
     simp only[bb,aI,hvn,↓reduceIte,one_ne_zero,rZ (by simp:(1:Px).eval u ≠ 0),min_zero,
      ite_self,pow_zero,divByMonic_one,eO,oM]
     have hne:A.eval u+v ≠ 0:=by
      dsimp only[A];simp only[eG,eD,eV,eC,eX]
      exact fun hc=>hvne (by linear_combination hc)
     simp[hne]
    have q6:∀ (v:ℂ) (h':v^2=u^3+4*u^2+2*u),
     v ≠ 0 → v=m*u+c → bb A 1 (aI u v h')=(N.rootMultiplicity u:ℤ):=by
     intro v h' hvn hve
     simp only[bb,aI,hvn,↓reduceIte,one_ne_zero,rZ (by simp:(1:Px).eval u ≠ 0),min_zero,
      ite_self,pow_zero,divByMonic_one,eO,oM]
     have qB:A.eval u+v=0:=by
      dsimp only[A];simp[hve]
     simp[qB,N]
    rcases qE.mp (hv.trans hu.symm) with hve | hve
    · have hne : -v₀ ≠ m*u+c:=fun hc=>hv0 (by linear_combination (1/2:ℂ)*(hve-hc))
      have ha:=q6 v₀ hv hv0 hve;have hb:=q4 (-v₀) (by rw[nQ];exact hv) qj hne
      simp only[aI] at ha hb ⊢;rw[ha,hb,zero_zsmul,aZ]
      exact congrArg _ (aC (h₁:=hv) (h₂:=hu) rfl hve)
    · have hne:v₀ ≠ m*u+c:=fun hc=>hv0 (by linear_combination (1/2:ℂ)*(hve+hc))
      have qm : -v₀=m*u+c:=by linear_combination -hve
      have ha:=q4 v₀ hv hv0 hne;have hb:=q6 (-v₀) (by rw[nQ];exact hv) qj qm
      simp only[aI] at ha hb ⊢;rw[ha,hb,zero_zsmul,zA]
      exact congrArg _ (aC (h₁:=by rw[nQ];exact hv) (h₂:=hu) rfl qm)
 have qi:cw A 1=Q₁+Q₂+qb:=by
  unfold cw;change (N.roots.toFinset.sum _)=_
  have qg:N.roots.toFinset.sum (fun u =>
   let v₀:=(ae u).choose;let hv:=(ae u).choose_spec
   if hv0:v₀=0 then
    bb A 1 (aI u 0 (by rw[← hv0];exact hv)) • aI u 0 (by rw[← hv0];exact hv)
   else
    bb A 1 (aI u v₀ hv) • aI u v₀ hv +bb A 1 (aI u (-v₀) (by rw[nQ];exact hv)) •
      aI u (-v₀) (by rw[nQ];exact hv)) =
   N.roots.toFinset.sum (fun u =>
    if hu:u ∈ N.roots then (Multiset.count u N.roots:ℤ) •
     aI u (m*u+c) (qh u (by rwa[← q3])) else 0):=by
   refine fG rfl (fun u hu => ?_)
   have qs:u ∈ N.roots:=mT.mp hu;simp only[qs,↓reduceDIte,count_roots]
   exact qn u (qh u (by rwa[← q3]))
  rw[qg]
  let pt:ℂ → a5.Point:=fun u =>
   if hu:(m*u+c)^2=u^3+4*u^2+2*u then aI u (m*u+c) hu else 0
  have qp:∀ (u:ℂ) (hu:(m*u+c)^2=u^3+4*u^2+2*u),pt u=aI u (m*u+c) hu:=fun u hu=>by simp[pt,hu]
  have h2s:N.roots.toFinset.sum (fun u =>
   if hu:u ∈ N.roots then (Multiset.count u N.roots:ℤ) •
    aI u (m*u+c) (qh u (by rwa[← q3])) else 0) =
   (N.roots.map pt).sum:=by
   rw[Finset.sum_multiset_map_count]
   refine fG rfl (fun u hu => ?_)
   have qs:u ∈ N.roots:=mT.mp hu;simp only[qs,↓reduceDIte,qp u (qh u (by rwa[← q3])),natCast_zsmul]
  rw[h2s,q3];simp[qp u₁ h1,qp u₂ h2,qp q1 h3,Q₁,Q₂,qb,aA]
 rw[qi]
 have qf:∀ {x₁ x₂ x₃:ℂ}
  (hx1:(m*x₁+c)^2=x₁^3+4*x₁^2+2*x₁)
  (hx2:(m*x₂+c)^2=x₂^3+4*x₂^2+2*x₂)
  (hx3:(m*x₃+c)^2=x₃^3+4*x₃^2+2*x₃),
  x₁+x₂+x₃=m^2-4 → x₁ ≠ x₂ →
  aI x₁ (m*x₁+c) hx1+aI x₂ (m*x₂+c) hx2+aI x₃ (m*x₃+c) hx3=0:=by
  intro x₁ x₂ x₃ hx1 hx2 hx3 hv1 hne;obtain ⟨_,hadd⟩:=bg hx1 hx2 hne
  have hL:(m*x₁+c-(m*x₂+c))/(x₁-x₂)=m:=by
   field_simp[s0.mpr hne];ring
  have qa:m^2-4-x₁-x₂=x₃:=by linear_combination -hv1
  have ql:aI x₁ (m*x₁+c) hx1+aI x₂ (m*x₂+c) hx2 = -aI x₃ (m*x₃+c) hx3:=by
   rw[hadd,bn];refine aC (by rw[hL,qa]) (by rw[hL,qa];ring)
  rw[ql,neg_add_cancel]
 by_cases h12:u₁ ≠ u₂
 · exact qf h1 h2 h3 q5.1 h12
 push Not at h12;subst h12
 by_cases qr:u₁ ≠ q1
 · rw[show Q₁+Q₂+qb=Q₁+qb+Q₂ by abel];exact qf h1 h3 h2 (by linear_combination q5.1) qr
 push Not at qr;subst qr
 have q8:3*u₁^2+8*u₁+2=2*m*(m*u₁+c):=by
  linear_combination 2*u₁*q5.1-q5.2
 by_cases qc:m*u₁+c=0
 ·
  have hd0:3*u₁^2+8*u₁+2=0:=by rw[q8,qc,mZ0]
  have qy:u₁^3+4*u₁^2+2*u₁=0:=by rw[← h1,qc];norm_num
  rcases bW qy with rfl | rfl | rfl
  · norm_num at hd0
  · have:(4:ℂ)-4*s2=0:=by linear_combination hd0-3*bZ
    have hs:s2=1:=by linear_combination -(1/4:ℂ)*this
    have:=bZ;rw[hs] at this;norm_num at this
  · have:(4:ℂ)+4*s2=0:=by linear_combination hd0-3*bZ
    have hs:s2 = -1:=by linear_combination (1/4:ℂ)*this
    have:=bZ;rw[hs] at this;norm_num at this
 · obtain ⟨_,hadd⟩:=bv h1 qc
   have hL:(3*u₁^2+8*u₁+2)/(2*(m*u₁+c))=m:=by
    rw[q8];field_simp[qc]
   have qa:m^2-4-2*u₁=u₁:=by linear_combination -q5.1
   have qq:Q₁+Q₁ = -Q₁:=by
    dsimp only[Q₁];rw[hadd,bn];exact aC (by rw[hL,qa]) (by rw[hL,qa];ring)
   change Q₁+Q₁+Q₁=0;rw[qq,neg_add_cancel]
lemma gG (A B:Px) (hN:A^2-B^2*gE ≠ 0) :
 cw A B=0:=by
 classical
 generalize hd_def:(A^2-B^2*gE).natDegree=d
 induction d using Nat.strong_induction_on generalizing A B with
 | h d ih =>
  by_cases hB:B=0
  · subst hB
    have hA:A ≠ 0:=fun h0=>hN (by simp[h0])
    exact es hA
  have qL:d=max (2*A.natDegree) (2*B.natDegree+3):=by
   have qy:(B^2*gE).natDegree=2*B.natDegree+3:=by
    rw[nU (w0 2 hB) bQ,natDegree_pow,bM]
   by_cases hA:A=0
   · subst hA
     have:(0:Px)^2-B^2*gE = -(B^2*gE):=by ring
     rw[← hd_def,this,nG,qy];simp
   · have qB:(A^2).natDegree=2*A.natDegree:=natDegree_pow A 2;rw[← hd_def,sub_eq_add_neg]
     rcases lt_trichotomy (2*A.natDegree) (2*B.natDegree+3) with hlt | heq | hgt
     · rw[natDegree_add_eq_right_of_natDegree_lt (by rwa[nG,qB,qy]),nG,qy];omega
     · omega
     · rw[natDegree_add_eq_left_of_natDegree_lt (by rwa[nG,qB,qy]),qB];omega
  by_cases qW:d ≤ 3
  · have qT:B.natDegree=0:=by omega
    have qR:A.natDegree ≤ 1:=by omega
    have qA:B=C (B.coeff 0):=eq_C_of_natDegree_eq_zero qT
    have qm:B.coeff 0 ≠ 0:=fun h0=>hB (by rw[qA,h0,C_0])
    let m := -(A.coeff 1/B.coeff 0);let c := -(A.coeff 0/B.coeff 0)
    have qP:A=C (B.coeff 0)*(-(C m*X+C c)):=by
     ext n
     rcases n with _ | _ | n
     · simp[c,mul_div_cancel₀ _ qm]
     · simp[m,mul_div_cancel₀ _ qm]
     · have:A.coeff (n+2)=0:=cZ (by omega);simp[this]
    have qa:=dh (A₁:=C (B.coeff 0)) (B₁:=0)
     (A₂ := -(C m*X+C c)) (B₂:=1) (by simp[qm]) (by
      intro h0
      have:(C (B.coeff 0))^2*((-(C m*X+C c))^2-1^2*gE) =
       A^2-B^2*gE:=by set b0:=B.coeff 0;symm;rw[qP,qA];ring
      rw[h0,mZ0] at this;exact hN this.symm)
    have h1:C (B.coeff 0) * -(C m*X+C c)+0*1*gE=A:=by rw[← qP];ring
    have h2:C (B.coeff 0)*1 + -(C m*X+C c)*0=B:=by rw[← qA];ring
    rw[h1,h2,el qm,g2 m c,aZ] at qa;exact qa
  by_cases qg:∃ u:ℂ,(X-C u) ∣ A ∧ (X-C u) ∣ B
  · rcases qg with ⟨u,⟨A',hA'⟩,⟨B',hB'⟩⟩
    have hN':A'^2-B'^2*gE ≠ 0:=fun h0=>hN (by
     have:A^2-B^2*gE=(X-C u)^2*(A'^2-B'^2*gE):=by
      rw[hA',hB'];ring
     rw[this,h0,mZ0])
    have qD:(A'^2-B'^2*gE).natDegree < d:=by
     have:A^2-B^2*gE=(X-C u)^2*(A'^2-B'^2*gE):=by
      rw[hA',hB'];ring
     have hdeg:=gC natDegree this
     rw[hd_def,nU (w0 2 (xN u)) hN',natDegree_pow,natDegree_X_sub_C] at hdeg;omega
    have qa:=dh (A₁:=X-C u) (B₁:=0) (A₂:=A') (B₂:=B')
     (by simpa using w0 2 (xN u)) hN'
    have h1:(X-C u)*A'+0*B'*gE=A:=by rw[hA'];ring
    have h2:(X-C u)*B'+A'*0=B:=by rw[hB'];ring
    rw[h1,h2,eR u,ih _ qD A' B' hN' rfl,zA] at qa;exact qa
  push Not at qg
  have qn:∀ u v:ℂ,v ≠ 0 → ¬(A.eval u+B.eval u*v=0 ∧ A.eval u+B.eval u*(-v)=0):=by
   intro u v hv ⟨h1,h2⟩
   have ha:A.eval u=0:=by linear_combination (1/2:ℂ)*(h1+h2)
   have hb:B.eval u=0:=mR hv (by linear_combination (1/2:ℂ)*(h1-h2))
   exact qg u (dR.mpr ha) (dR.mpr hb)
  let N:=A^2-B^2*gE
  have qN:N.roots.card=d:=by
   exact ((aS N).natDegree_eq_card_roots.symm.trans hd_def)
  obtain ⟨u₁,u₂,q9⟩ : ∃ u₁ u₂:ℂ,({u₁,u₂} : Multiset ℂ) ≤ N.roots:=by
   obtain ⟨u₁,hu₁⟩:=Multiset.card_pos_iff_exists_mem.mp (by omega:0 < N.roots.card)
   set qh:=N.roots.erase u₁;have qQ:N.roots=u₁ ::ₘ qh:=(Multiset.cons_erase hu₁).symm
   have hc1:qh.card=d-1:=by have:=gC Multiset.card qQ;simp at this;omega
   obtain ⟨u₂,hu₂⟩:=Multiset.card_pos_iff_exists_mem.mp (by omega:0 < qh.card)
   refine ⟨u₁,u₂,?_⟩
   rw[qQ,(Multiset.cons_erase hu₂).symm]
   exact Multiset.le_iff_exists_add.mpr ⟨qh.erase u₂,by simp[Multiset.cons_add]⟩
  have qp:∃ m c:ℂ,let LA := -(C m*X+C c)
   (X-C u₁)*(X-C u₂) ∣ A*LA+B*gE ∧
   (X-C u₁)*(X-C u₂) ∣ A+B*LA:=by
   have qk:N.eval u₁=0:=(rP hN).mp
    (Multiset.mem_of_le q9 (by simp))
   have ql:N.eval u₂=0:=(rP hN).mp
    (Multiset.mem_of_le q9 (by simp))
   have qj:∀ u,N.eval u=0 → ∃ v:ℂ,v^2=gE.eval u ∧ A.eval u+B.eval u*v=0 ∧ B.eval u ≠ 0:=by
    intro u hu
    have hb:B.eval u ≠ 0:=fun qm=>by
     dsimp only[N] at hu;simp only[eS,eV,qm,sq,zM0,sub_zero] at hu
     have qJ:A.eval u=0:=(q0.mp (by simpa [sq] using hu));exact qg u (dR.mpr qJ) (dR.mpr qm)
    refine ⟨-A.eval u/B.eval u,?_,by field_simp[hb];ring,hb⟩
    dsimp only[N] at hu;simp only[eS,eW,eV] at hu;field_simp[hb];linear_combination hu
   obtain ⟨v₁,hv₁,q1,qi⟩:=qj u₁ qk;obtain ⟨v₂,qo,qc,qO⟩:=qj u₂ ql
   by_cases hne:u₁ ≠ u₂
   ·
    let m:=(-v₁ - -v₂)/(u₁-u₂);let c := -v₁-m*u₁
    have qt:(-(C m*X+C c)).eval u₁=v₁:=by simp[c]
    have qr:(-(C m*X+C c)).eval u₂=v₂:=by
     simp only[eG,eD,eV,eC,eX,c,m];field_simp[s0.mpr hne];ring
    have qs:IsCoprime (X-C u₁) (X-C u₂) :=
     isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (s0.mpr hne))
    refine ⟨m,c,qs.mul_dvd (dR.mpr ?_) (dR.mpr ?_),qs.mul_dvd (dR.mpr ?_) (dR.mpr ?_)⟩
    · simp only[IsRoot,eD,eV,qt,← hv₁];linear_combination v₁*q1
    · simp only[IsRoot,eD,eV,qr,← qo];linear_combination v₂*qc
    · simp only[IsRoot,eD,eV,qt];exact q1
    · simp only[IsRoot,eD,eV,qr];exact qc
   ·
    push Not at hne;subst hne
    have qK:2 ≤ N.rootMultiplicity u₁:=by
     rw[← count_roots]
     exact lT (by simp:Multiset.count u₁ ({u₁,u₁} : Multiset ℂ)=2).ge
      (Multiset.count_le_of_le u₁ q9)
    have q4:(Polynomial.derivative N).eval u₁=0:=by
     obtain ⟨q,hq⟩:=(pow_dvd_pow _ qK).trans (pow_rootMultiplicity_dvd N u₁)
     rw[hq,derivative_mul,derivative_pow,derivative_X_sub_C];simp
    have q3:2*A.eval u₁*(derivative A).eval u₁ - 2*B.eval u₁*(derivative B).eval u₁*gE.eval u₁ -
     (B.eval u₁)^2*(derivative gE).eval u₁=0:=by
     dsimp only[N] at q4;simp only[sq,derivative_sub,derivative_mul,eS,eD,eV] at q4
     linear_combination q4
    have q6:v₁ ≠ 0:=fun hv0=>by
     have qF:gE.eval u₁=0:=by rw[← hv₁,hv0];norm_num
     have qJ:A.eval u₁=0:=by simpa [hv0] using q1
     rw[qJ,qF] at q3
     have qw:(derivative gE).eval u₁=0 :=(mZ.mp (by linear_combination -q3 :
                 B.eval u₁^2*(derivative gE).eval u₁=0)).resolve_left (w0 2 qi)
     have q8:3*u₁^2+8*u₁+2=0:=by
      have qI:derivative gE=C 3*X^2+C 8*X+C 2:=by
       unfold gE;simp[derivative_pow,map_ofNat];ring
      rw[qI] at qw;simpa using qw
     rw[cd] at qF;rcases bW qF with rfl | rfl | rfl
     · norm_num at q8
     · have hs:s2=1:=by linear_combination -(1/4:ℂ)*(q8-3*bZ)
       have:=bZ;rw[hs] at this;norm_num at this
     · have hs:s2 = -1:=by linear_combination (1/4:ℂ)*(q8-3*bZ)
       have:=bZ;rw[hs] at this;norm_num at this
    let m := -(derivative gE).eval u₁/(2*v₁);let c := -v₁-m*u₁;let LA := -(C m*X+C c)
    have q5:LA.eval u₁=v₁:=by simp[LA,c]
    have qd:(derivative LA).eval u₁ = -m:=by simp[LA]
    have qb:∀ P:Px,P.eval u₁=0 → (derivative P).eval u₁=0 → (X-C u₁)^2 ∣ P:=by
     intro P h0 hd0;obtain ⟨Q,hQ⟩:=dR.mpr h0
     have qV:Q.eval u₁=0:=by
      rw[hQ,derivative_mul,derivative_X_sub_C] at hd0;simpa using hd0
     obtain ⟨R,hR⟩:=dR.mpr qV;exact ⟨R,by rw[hQ,hR,sq,mA0]⟩
    have qz:(derivative (A+B*LA)).eval u₁=0:=by
     simp only[derivative_add,derivative_mul,eD,eV,q5,qd];dsimp only[m]
     have qq:A.eval u₁ = -B.eval u₁*v₁:=by linear_combination q1
     field_simp[q6];rw[← hv₁,qq] at q3;exact mL qi (by linear_combination -q3)
    have qS:(derivative (A*LA+B*gE)).eval u₁=0:=by
     have qH:(derivative A).eval u₁+(derivative B).eval u₁*v₁ +B.eval u₁*(-m)=0:=by
      simp only[derivative_add,derivative_mul,eD,eV] at qz;rw[q5,qd] at qz;linear_combination qz
     simp only[derivative_add,derivative_mul,eD,eV,q5,qd,← hv₁]
     have qx:(derivative gE).eval u₁ = -2*m*v₁:=by
      dsimp only[m];field_simp[q6]
     rw[qx];linear_combination v₁*qH+(-m)*q1
    refine ⟨m,c,?_,?_⟩
    · rw[← sq];refine qb _ ?_ qS
      rw[eD,eV,eV,q5,← hv₁];linear_combination v₁*q1
    · rw[← sq];refine qb _ ?_ qz
      rw[eD,eV,q5];exact q1
  rcases qp with ⟨m,c,⟨A',hA'⟩,⟨B',hB'⟩⟩;let LA := -(C m*X+C c);let P:=(X-C u₁)*(X-C u₂)
  have qe:P ≠ 0:=m0 (xN u₁) (xN u₂)
  have qC:LA^2-(1:Px)^2*gE ≠ 0:=fun h0=>by
   have qR:(LA^2).natDegree ≤ 2:=by
    rw[natDegree_pow]
    have:LA.natDegree ≤ 1:=by
     dsimp only[LA];rw[nG]
     exact lT (nL _ _)
      (max_le (lT (nM _ _) (by simp)) (by simp))
    omega
   have:(LA^2-gE).natDegree=3:=by
    rw[sub_eq_add_neg,natDegree_add_eq_right_of_natDegree_lt
     (by rw[nG,bM];omega),nG,bM]
   simp only[one_pow,oM] at h0;rw[h0,natDegree_zero] at this;omega
  have qf:(LA^2-(1:Px)^2*gE).natDegree=3:=by
   have qR:(LA^2).natDegree ≤ 2:=by
    rw[natDegree_pow]
    have:LA.natDegree ≤ 1:=by
     dsimp only[LA];rw[nG]
     exact lT (nL _ _)
      (max_le (lT (nM _ _) (by simp)) (by simp))
    omega
   simp only[one_pow,oM]
   rw[sub_eq_add_neg,natDegree_add_eq_right_of_natDegree_lt
    (by rw[nG,bM];omega),nG,bM]
  have q7:P^2*(A'^2-B'^2*gE) =(A^2-B^2*gE)*(LA^2-1^2*gE):=by
   calc P^2*(A'^2-B'^2*gE)
           = (P*A')^2-(P*B')^2*gE:=by ring
     _=(A*LA+B*1*gE)^2-(A*1+B*LA)^2*gE:=by
      rw[← hA',← hB'];ring
     _=_:=by ring
  have hN':A'^2-B'^2*gE ≠ 0:=fun h0=>by
   rw[h0,mZ0] at q7;exact m0 hN qC q7.symm
  have qD:(A'^2-B'^2*gE).natDegree < d:=by
   have hdeg:=gC natDegree q7
   have qU:(P^2).natDegree=4:=by
    dsimp only[P];rw[natDegree_pow,nU (xN _) (xN _),natDegree_X_sub_C,natDegree_X_sub_C]
   rw[nU (w0 2 qe) hN',qU,nU hN qC,hd_def,qf] at hdeg;omega
  have qu:=dh hN qC
  have qG:=dh (A₁:=P) (B₁:=0) (A₂:=A') (B₂:=B')
   (by simpa using w0 2 qe) hN'
  have h1:A*LA+B*1*gE=P*A'+0*B'*gE:=by rw[← hA'];ring
  have h2:A*1+LA*B=P*B'+A'*0:=by dsimp only[LA,P];rw[← hB'];ring
  rw[h1,h2,qG,es qe,ih _ qD A' B' hN' rfl,g2 m c,aZ,aZ] at qu;exact qu.symm
noncomputable def fC:Px:=X^5+X
lemma ab (x:ℂ):fC.eval x=x^5+x:=by simp[fC]
lemma bG:fC.natDegree=5:=by unfold fC;compute_degree!
lemma bX:fC ≠ 0:=fun h=>by have:=bG;simp[h] at this
lemma i3:fC.coeff 6=0 :=cZ (by rw[bG];omega)
noncomputable def a3:Genus2Curve where
 f:=fC
 separable:=by
  refine ⟨-(C (25/4:ℂ)*X^3),1+C (5/4:ℂ)*X^4,?_⟩
  have hd:derivative fC=C 5*X^4+1:=by
   unfold fC;simp[derivative_pow,map_ofNat]
  rw[hd];unfold fC
  have h25:C (25/4:ℂ)=C (5:ℂ)*C (5/4:ℂ):=by rw[← C_mul];norm_num
  have h4:C (5/4:ℂ)+C (5:ℂ)-C (25/4:ℂ)=0:=by
   rw[← C_add,← C_sub];norm_num
  calc -(C (25/4:ℂ)*X^3)*(X^5+X)+(1+C (5/4:ℂ)*X^4)*(C 5*X^4+1)
          = 1+(C (5/4:ℂ)+C 5-C (25/4:ℂ))*X^4 +(C (5:ℂ)*C (5/4:ℂ)-C (25/4:ℂ))*X^8:=by ring
    _=1:=by rw[h4,h25];simp
 deg:=Or.inl bG
noncomputable def al (x y:ℂ) (h:y^2=x^5+x):a3.Point := .affine x y (by change y^2=fC.eval x;rwa[ab])
noncomputable def aa:a3.Point := .inf 0 (by change (0:ℂ)^2=fC.coeff 6;rw[i3];norm_num)
noncomputable def co:a3.Point:=al 0 0 (by norm_num)
lemma ac (v:ℂ) (hv:v^2=a3.f.coeff 6) :
 Genus2Curve.Point.inf v hv=aa:=by
 have hv0:v=0:=(wZ (by norm_num:2 ≠ 0)).mp
  (by change v^2=fC.coeff 6 at hv;rwa[i3] at hv)
 subst hv0;rfl
lemma aY {x₁ y₁ x₂ y₂:ℂ} {h₁:y₁^2=x₁^5+x₁} {h₂:y₂^2=x₂^5+x₂}
 (hx:x₁=x₂) (hy:y₁=y₂):al x₁ y₁ h₁=al x₂ y₂ h₂:=by
 subst hx;subst hy;rfl
lemma aw {x₁ y₁ x₂ y₂:ℂ} {h₁:y₁^2=x₁^5+x₁} {h₂:y₂^2=x₂^5+x₂}
 (h:al x₁ y₁ h₁=al x₂ y₂ h₂):x₁=x₂ ∧ y₁=y₂:=by
 unfold al at h;injection h with hx hy;exact ⟨hx,hy⟩
lemma aB (x y:ℂ) (h:y^2=x^5+x):al x y h ≠ aa:=by
 unfold al aa;intro hc;cases hc
lemma af (x:ℂ):∃ y:ℂ,y^2=x^5+x :=IsAlgClosed.exists_pow_nat_eq (x^5+x) (by norm_num:0 < 2)
lemma bO (x:ℂ) :
 x^5+x=0 ↔ x=0 ∨ x=z8 ∨ x=z8^3 ∨ x = -z8 ∨ x = -z8^3:=by
 have q1:x^5+x=x*(x-z8)*(x-z8^3)*(x+z8)*(x+z8^3):=by
  have h4:z8^4 = -1:=eN
  have h8:z8^8=1:=by calc z8^8=(z8^4)^2:=by ring
   _=1:=by rw[h4];norm_num
  linear_combination x^3*z8^2*h4-x*h8
 rw[q1];simp only[mZ,sZ,aN]
 tauto
lemma bh {x:ℂ} (hx:x^5+x=0):fC.rootMultiplicity x=1 :=
 le_antisymm (Polynomial.rootMultiplicity_le_one_of_separable a3.separable x)
  ((rootMultiplicity_pos bX).mpr (by rw[IsRoot,ab];exact hx))
noncomputable def bs:a3.Point → a3.Point
 | .affine x y h => .affine x (-y) (by linear_combination h)
 | .inf v h => .inf v h
lemma i4 (P:a3.Point):bs (bs P)=P:=by
 rcases P with ⟨x,y,h⟩ | ⟨v,h⟩
 · simp[bs]
 · rfl
lemma be {x y:ℂ} (h:y^2=x^5+x) :
 (z8*y)^2=(I*x)^5+I*x:=by
 rw[mW,eo,mW,show I^5=(I^2)^2*I by ring,I_sq,h];ring
noncomputable def a4:a3.Point → a3.Point
 | .affine x y h=>al (I*x) (z8*y) (be (by simpa [a3,ab] using h))
 | .inf _ _=>aa
lemma cF (P:a3.Point):a4^[8] P=P:=by
 rcases P with ⟨x,y,h⟩ | ⟨v,h⟩
 · have heq:y^2=x^5+x:=by simpa [a3,ab] using h
   change a4^[8] (al x y heq)=al x y heq
   simp only[Function.iterate_succ_apply',Function.iterate_zero_apply,a4,al,
    Genus2Curve.Point.affine.injEq]
   refine ⟨?_,?_⟩
   · calc I*(I*(I*(I *(I*(I*(I*(I*x)))))))
      = (I^2)^4*x:=by ring
      _=x:=by rw[I_sq];ring
   · calc z8*(z8*(z8*(z8*(z8*(z8*(z8*(z8*y)))))))
      = (z8^4)^2*y:=by ring
      _=y:=by rw[eN];ring
 · rw[ac v h];rfl
noncomputable def aj:Perm a3.Point where
 toFun:=a4
 invFun:=a4^[7]
 left_inv P:=by
  have:a4^[7] (a4 P)=a4^[8] P:=by
   rw[← Function.iterate_succ_apply]
  rw[this,cF]
 right_inv P:=by
  have:a4 (a4^[7] P)=a4^[8] P:=by
   exact (Function.iterate_succ_apply' a4 7 P).symm
  rw[this,cF]
noncomputable def aD (x:ℂ):ℂ := -I*(x-I)^2/x
noncomputable def b4 (x y:ℂ):ℂ:=z8*y*(x-I)/x^2
lemma ao {x y:ℂ} (h:y^2=x^5+x) (hx:x ≠ 0) :
 (b4 x y)^2=(aD x)^3+4*(aD x)^2+2*aD x:=by
 unfold aD b4;field_simp[hx];rw[eo,h];have q3:(I:ℂ)^2 = -1:=I_sq
 have q4:(I:ℂ)^3 = -I:=by rw[pow_succ,q3];ring
 have q1:(I:ℂ)^4=1:=by calc _=(I^2)^2:=by ring
  _=1:=by rw[q3];norm_num
 ring_nf
 simp only[q3,q4,q1,show I^5=I from by rw[pow_succ,q1];ring,
  show I^6 = -1 from by rw[show 6=4+2 by rfl,pD,q1,q3];ring,
  show I^7 = -I from by rw[show 7=4+3 by rfl,pD,q1,q4];ring,
  show I^8=1 from by rw[show 8=4+4 by rfl,pD,q1];ring,
  show I^9=I from by rw[show 9=4+4+1 by rfl,pD,pD,q1];ring]
 ring
noncomputable def a6:a3.Point → a5.Point
 | .inf _ _=>0
 | .affine x y h =>
  if hx:x=0 then 0
  else aI (aD x) (b4 x y) (ao (by simpa [a3,ab] using h) hx)
noncomputable def am:a3.Point → a5.Point :=fun P=>a6 (a4 (a4 P))
lemma bf:a6 aa=0:=rfl
lemma bK:a6 co=0:=by simp[a6,co,al]
lemma av {x y:ℂ} (h:y^2=x^5+x) (hx:x ≠ 0) :
 a6 (al x y h)=aI (aD x) (b4 x y) (ao h hx):=by
 simp[a6,al,hx]
lemma aW {x y:ℂ} (h:y^2=x^5+x) :
 a4 (a4 (al x y h)) =al (-x) (I*y) (by
   rw[mW,I_sq,show (-x)^5 = -x^5 by ring,h];ring):=by
 simp only[a4,al,Genus2Curve.Point.affine.injEq]
 exact ⟨by rw[← mA0,← sq,I_sq];ring,by rw[← mA0,← sq,eo]⟩
lemma ct:a4 (a4 aa)=aa:=rfl
lemma dn:a4 (a4 co)=co:=by
 unfold co;rw[aW];exact aY (by ring) (by ring)
lemma bU {x y:ℂ} (h:y^2=x^5+x) (hx:x ≠ 0) :
 (I*y/x^3)^2=(-x⁻¹)^5+(-x⁻¹):=by
 field_simp[hx];rw[I_sq,h];ring
noncomputable def bi:a3.Point → a3.Point
 | .inf _ _=>co
 | .affine x y h =>
  if hx:x=0 then aa
  else al (-x⁻¹) (I*y/x^3)
   (bU (by simpa [a3,ab] using h) hx)
lemma bV (P:a3.Point):a6 (bi P)=a6 P:=by
 rcases P with ⟨x,y,h⟩ | ⟨v,h⟩
 · have heq:y^2=x^5+x:=by simpa [a3,ab] using h
   change a6 (bi (al x y heq))=a6 (al x y heq)
   by_cases hx:x=0
   · subst hx;have hy:y=0:=(wZ (by norm_num:2 ≠ 0)).mp (by simpa using heq)
     subst hy;simp[bi,aa,al,a6]
   · have q1 : -x⁻¹ ≠ 0:=g0.mpr (iN hx)
     have hi:bi (al x y heq)=al (-x⁻¹) (I*y/x^3) (bU heq hx):=by
      simp[bi,al,hx]
     rw[hi,av _ q1,av _ hx]
     refine aC ?_ ?_
     · unfold aD;rw[div_eq_div_iff q1 hx]
       have h1:(-x⁻¹ - I)^2*x=(1+I*x)^2*x⁻¹:=by field_simp[hx];ring
       calc -I*(-x⁻¹ - I)^2*x
               = -I*((1+I*x)^2*x⁻¹):=by rw[← h1];ring
         _ = -I*(x-I)^2 * -x⁻¹:=by
          linear_combination -(x^2+1)*x⁻¹ * I*I_sq
     · unfold b4;field_simp[hx];linear_combination -x*y*z8*I_sq
 · rw[ac v h];simp[bi,aa,co,al,a6]
lemma dS (P:a3.Point):a6 (bs P) = -a6 P:=by
 rcases P with ⟨x,y,h⟩ | ⟨v,h⟩
 · have heq:y^2=x^5+x:=by simpa [a3,ab] using h
   change a6 (al x (-y) (by rw[nQ];exact heq)) = -a6 (al x y heq)
   by_cases hx:x=0
   · subst hx;simp[a6,al]
   · rw[av _ hx,av _ hx,bn];exact aC rfl (by unfold b4;ring)
 · rw[ac v h];simp[bs,aa,a6]
lemma ik:(2*w)^2=(-4:ℂ)^3+4*(-4)^2+2*(-4):=by
 rw[mW,i8];norm_num
lemma iP:(-2*w)^2=(-4:ℂ)^3+4*(-4)^2+2*(-4):=by
 rw[mW,i8];norm_num
noncomputable def Bp:a5.Point:=aI (-4) (2*w) ik
noncomputable def Bm:a5.Point:=aI (-4) (-2*w) iP
lemma g3:(1-I)^2=(-I)^5+(-I):=by
 have h2:=I_sq
 calc (1-I)^2=1-2*I+I^2:=by ring
   _ = -2*I:=by rw[h2];ring
   _ = -((I^2)^2*I)-I:=by rw[h2];ring
   _=(-I)^5+(-I):=by ring
noncomputable def Rp:a3.Point:=al (-I) (1-I) g3
noncomputable def Rm:a3.Point:=al (-I) (-(1-I)) (by linear_combination g3)
lemma cx:a6 ⁻¹' {0} = {aa,co}:=by
 ext P;simp only[sP,sI,Set.mem_insert_iff]
 constructor
 · intro hP;rcases P with ⟨x,y,h⟩ | ⟨v,h⟩
   · by_cases hx:x=0
     · subst hx
       have heq:y^2=0:=by simpa [a3,ab] using h
       have hy:y=0:=(wZ (by norm_num:2 ≠ 0)).mp heq;subst hy;exact Or.inr rfl
     · simp[a6,hx] at hP;exact False.elim (cv _ _ _ hP)
   · exact Or.inl (ac v h)
 · rintro (rfl | rfl)
   · exact bf
   · exact bK
lemma em :
 let P₁:=al I (1+I) (by
  calc (1+I)^2=1+2*I+I^2:=by ring
    _=((I^2)^2+1)*I:=by rw[I_sq];ring
    _=I^5+I:=by ring)
 let P₂:=al I (-(1+I)) (by
  calc (-(1+I))^2=1+2*I+I^2:=by ring
    _=((I^2)^2+1)*I:=by rw[I_sq];ring
    _=I^5+I:=by ring)
 P₁ ≠ P₂ ∧ P₂=bi P₁ ∧ a6 ⁻¹' {T0} = {P₁,P₂}:=by
 intro P₁ P₂
 have q4:(1+I:ℂ) ≠ 0:=fun hc=>by
  have:=gC Complex.re hc;simp at this
 have hne:P₁ ≠ P₂:=fun hc=>q4 (by
  have:=(aw hc).2;linear_combination (1/2:ℂ)*this)
 have q3:P₂=bi P₁:=by
  have hI:(I:ℂ) ≠ 0:=cN
  dsimp only[P₁,P₂];simp only[bi,al,hI,↓reduceDIte,Genus2Curve.Point.affine.injEq]
  refine ⟨by rw[Complex.inv_I,neg_neg],?_⟩
  field_simp[hI];rw[I_sq];norm_num
 refine ⟨hne,q3,?_⟩
 ext P;simp only[sP,sI,Set.mem_insert_iff]
 constructor
 · intro hP;rcases P with ⟨x,y,h⟩ | ⟨v,h⟩
   · by_cases hx:x=0
     · simp[a6,hx] at hP;exact False.elim (ee hP.symm)
     · have heq:y^2=x^5+x:=by simpa [a3,ab] using h
       change a6 (al x y heq)=T0 at hP;rw[av heq hx] at hP;have q6:=(cr hP).1;unfold aD at q6
       have q7:x=I:=by
        have:=(dZ.mp q6).resolve_right hx;have q8:=(mZ.mp this).resolve_left (g0.mpr cN)
        exact sZ.mp ((wZ (by norm_num:2 ≠ 0)).mp q8)
       subst q7
       have q5:y^2=(1+I)^2:=by
        rw[heq];calc I^5+I
         = ((I^2)^2+1)*I:=by ring
         _=1+2*I+I^2:=by rw[I_sq];ring
         _=(1+I)^2:=by ring
       rcases qE.mp q5 with rfl | rfl
       · exact Or.inl rfl
       · exact Or.inr rfl
   · rw[ac v h,bf] at hP;exact False.elim (ee hP.symm)
 · have q1:a6 P₁=T0:=by
    dsimp only[P₁];rw[av _ cN];exact aC (by simp[aD]) (by simp[b4])
   rintro (rfl | rfl)
   · exact q1
   · rw[q3,bV,q1]
lemma aO :
 a6 ⁻¹' {Bp} = {Rp} ∧ a6 ⁻¹' {Bm} = {Rm} ∧ ∀ (v:ℂ) (hv:v^2=(-4:ℂ)^3+4*(-4)^2+2*(-4)),
   aI (-4) v hv=Bp ∨ aI (-4) v hv=Bm:=by
 have q1:a6 Rp=Bp:=by
  have hx:(-I:ℂ) ≠ 0:=g0.mpr cN;dsimp only[Rp,Bp];rw[av _ hx]
  refine aC ?_ ?_
  · unfold aD;rw[dI hx];linear_combination -4*I*I_sq
  · unfold b4 z8 w;have hs:=dM
    rw[show (-I:ℂ)^2 = -1 by rw[nQ,I_sq],dI (by norm_num:(-1:ℂ) ≠ 0),
     div_mul_eq_mul_div,div_mul_eq_mul_div,dI hs]
    linear_combination 2*I*I_sq+2*I*bZ
 have q9:a6 Rm=Bm:=by
  have:Rm=bs Rp:=rfl;rw[this,dS,q1];dsimp only[Bp,Bm];rw[bn];exact aC rfl (by ring)
 have q6:∀ (v:ℂ) (hv:v^2=(-4:ℂ)^3+4*(-4)^2+2*(-4)),aI (-4) v hv=Bp ∨ aI (-4) v hv=Bm:=by
  intro v hv;rcases qE.mp (hv.trans ik.symm) with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (aC rfl (by ring))
 have q3:∀ (ε : ℂ) (hε : ε = 1 ∨ ε = -1),∀ P,a6 P=aI (-4) (ε * (2*w)) (by
   rcases hε with rfl | rfl <;> simp[ik]) →
   P=al (-I) (ε * (1-I)) (by
    rcases hε with rfl | rfl <;> [simpa using g3; (rw[neg_one_mul,nQ];exact g3)]):=by
  intro ε hε P hP;rcases P with ⟨x,y,h⟩ | ⟨v,h⟩
  · by_cases hx:x=0
    · simp[a6,hx] at hP;exact False.elim (cv _ _ _ hP.symm)
    have heq:y^2=x^5+x:=by simpa [a3,ab] using h
    change a6 (al x y heq)=_ at hP;rw[av heq hx] at hP;obtain ⟨hu,hv⟩:=cr hP
    have q7:x = -I:=by
     unfold aD at hu;field_simp[hx] at hu
     have q8:(x+I)^2=0:=by
      have h1:I*(-I*(x-I)^2+4*x)=0:=by
       linear_combination I*hu
      linear_combination h1+(x^2-2*I*x+I^2)*I_sq
     exact eq_neg_of_add_eq_zero_left ((wZ (by norm_num:2 ≠ 0)).mp q8)
    subst q7
    have q4:b4 (-I) (1-I)=2*w:=by
     dsimp only[Rp,Bp] at q1;rw[av _ hx] at q1;exact (cr q1).2
    have hye:y = ε * (1-I):=by
     have q5:b4 (-I) (ε * (1-I)) = ε * (2*w):=by
      rw[← q4];unfold b4;ring
     rw[← q5] at hv;unfold b4 at hv;have hd:(-I:ℂ)^2 ≠ 0:=w0 2 hx
     have hc:z8*(-I-I) ≠ 0:=m0 aQ
      (by rw[show -I-I = -2*I by ring]
          exact m0 (by norm_num) cN)
     rw[div_eq_div_iff hd hd] at hv;exact mL hc (mR hd (by linear_combination hv))
    subst hye;rfl
  · rw[ac v h,bf] at hP;exact False.elim (cv _ _ _ hP.symm)
 refine ⟨?_,?_,q6⟩
 · ext P;simp only[sP,sI]
   exact ⟨fun h=>by simpa [Rp] using q3 1 (Or.inl rfl) P (by simpa [Bp] using h),fun h=>by rw[h,q1]⟩
 · ext P;simp only[sP,sI]
   exact ⟨fun h=>by
    simpa [Rm] using q3 (-1) (Or.inr rfl) P (by
     have:Bm=aI (-4) (-1*(2*w)) (by simpa using ik):=aC rfl (by ring)
     rwa[← this]),
    fun h=>by rw[h,q9]⟩
lemma dq {u v:ℂ} (hv:v^2=u^3+4*u^2+2*u)
 (qj:u ≠ 0) (ql:u ≠ -4) :
 ∃ P₁ P₂:a3.Point,P₁ ≠ P₂ ∧ P₂=bi P₁ ∧ a6 ⁻¹' {aI u v hv} = {P₁,P₂}:=by
 obtain ⟨d,hd⟩:=IsAlgClosed.exists_pow_nat_eq (-u*(u+4)) (by norm_num:0 < 2)
 have qf:d ≠ 0:=fun h0=>by
  rw[h0] at hd;norm_num at hd;rcases hd with rfl | h4;exacts [qj rfl,ql (by linear_combination h4)]
 let x₁:=(I*(u+2)+d)/2
 have q3:x₁^2-I*(u+2)*x₁-1=0:=by
  dsimp only[x₁]
  calc ((I*(u+2)+d)/2)^2 - I*(u+2)*((I*(u+2)+d)/2)-1
          = (-I^2*(u+2)^2+d^2-4)/4:=by ring
    _=0:=by rw[I_sq,hd];ring
 have q1:x₁ ≠ 0:=fun h0=>by rw[h0] at q3;norm_num at q3
 have qd:x₁ ≠ I:=fun hi=>by
  rw[hi,I_sq] at q3
  have : -(I^2)*(u+2)-2=0:=by linear_combination q3
  rw[I_sq] at this;exact qj (by linear_combination this)
 have qa:aD x₁=u:=by
  unfold aD;rw[dI q1];linear_combination -I*q3-(u*x₁+I)*I_sq
 let y₁:=v*x₁^2/(z8*(x₁-I));have q7:x₁-I ≠ 0:=s0.mpr qd
 have q6:b4 x₁ y₁=v:=by
  unfold b4;dsimp only[y₁];field_simp[q1,aQ,q7]
 have qh:y₁^2=x₁^5+x₁:=by
  have h1:(b4 x₁ y₁)^2=(aD x₁)^3+4*(aD x₁)^2+2*aD x₁:=by
   rw[q6,qa];exact hv
  have h2:(aD x₁)^3+4*(aD x₁)^2+2*aD x₁ =z8^2*(x₁^5+x₁)*(x₁-I)^2/x₁^4:=by
   have h0:=ao (x:=x₁) (y:=(af x₁).choose)
    (af x₁).choose_spec q1
   rw[← h0];unfold b4;rw[div_pow,mW,mW,(af x₁).choose_spec];ring
  rw[h2] at h1;unfold b4 at h1;have qe:x₁^4 ≠ 0:=w0 4 q1
  have qk:z8^2*(x₁-I)^2 ≠ 0 :=m0 (w0 2 aQ) (w0 2 q7)
  rw[div_pow,show (x₁^2)^2=x₁^4 by ring,div_eq_div_iff qe qe] at h1
  exact mL qk (mR qe (by linear_combination h1))
 let P₁:=al x₁ y₁ qh;let P₂:=bi P₁
 have q9 : -x₁⁻¹ = (I*(u+2)-d)/2:=by
  have hm:x₁ * -((I*(u+2)-d)/2)=1:=by
   dsimp only[x₁]
   calc (I*(u+2)+d)/2 * -((I*(u+2)-d)/2)
           = (d^2-I^2*(u+2)^2)/4:=by ring
     _=1:=by rw[hd,I_sq];ring
  have hinv:=inv_eq_of_mul_eq_one_right hm;linear_combination -hinv
 have hne:P₁ ≠ P₂:=fun hc=>by
  have:P₂=al (-x₁⁻¹) (I*y₁/x₁^3) (bU qh q1):=by
   simp[P₂,P₁,bi,al,q1]
  rw[this] at hc;have qb:=(aw hc).1;rw[q9] at qb;dsimp only[x₁] at qb
  exact qf (by linear_combination qb)
 have q8:a6 P₁=aI u v hv:=by
  dsimp only[P₁];rw[av qh q1];exact aC qa q6
 refine ⟨P₁,P₂,hne,rfl,?_⟩
 ext P;simp only[sP,sI,Set.mem_insert_iff]
 refine ⟨fun hP => ?_,fun hP=>by rcases hP with rfl | rfl;exact q8;rw[bV,q8]⟩
 rcases P with ⟨x,y,h⟩ | ⟨v',h⟩
 · by_cases hx:x=0
   · simp[a6,hx] at hP;exact False.elim (cv _ _ _ hP.symm)
   have heq:y^2=x^5+x:=by simpa [a3,ab] using h
   change a6 (al x y heq)=aI u v hv at hP;rw[av heq hx] at hP;obtain ⟨qg,qc⟩:=cr hP
   have qm:(x-x₁)*(x-(-x₁⁻¹))=0:=by
    have h1:x^2-I*(u+2)*x-1=0:=by
     unfold aD at qg;rw[dI hx] at qg;linear_combination I*qg+(x^2-2*I*x+I^2-1)*I_sq
    rw[q9];dsimp only[x₁]
    calc (x-(I*(u+2)+d)/2)*(x-(I*(u+2)-d)/2)
            = x^2-I*(u+2)*x+(I^2*(u+2)^2-d^2)/4:=by ring
      _=x^2-I*(u+2)*x-1:=by rw[I_sq,hd];ring
      _=0:=h1
   rcases mZ.mp qm with hxa | hxb
   · left;have qb:x=x₁:=sZ.mp hxa;subst qb
     have hye:y=y₁:=by
      rw[← q6] at qc;unfold b4 at qc;rw[div_eq_div_iff (w0 2 q1) (w0 2 q1)] at qc
      exact mL (m0 aQ q7) (mR (w0 2 q1) (by linear_combination qc))
     subst hye;rfl
   · right;have qb:x = -x₁⁻¹:=sZ.mp hxb
     have q5:P₂=al (-x₁⁻¹) (I*y₁/x₁^3) (bU qh q1):=by
      simp[P₂,P₁,bi,al,q1]
     have q4:a6 P₂=aI u v hv:=by rw[bV,q8]
     rw[q5,av _ (by rwa[← qb])] at q4;have qn:=(cr q4).2;subst qb
     have qi : -x₁⁻¹ - I ≠ 0:=fun hc=>qj (by
      rw[← qg];unfold aD;rw[hc];simp)
     have hye:y=I*y₁/x₁^3:=by
      rw[← qn] at qc;unfold b4 at qc;rw[div_eq_div_iff (w0 2 hx) (w0 2 hx)] at qc
      exact mL (m0 aQ qi) (mR (w0 2 hx) (by linear_combination qc))
     subst hye;rw[q5];rfl
 · rw[ac v' h,bf] at hP;exact False.elim (cv _ _ _ hP.symm)
lemma b3 (Q:a5.Point) :
 ∃ P₁ P₂:a3.Point,IsDegree2Fiber a6 Q P₁ P₂:=by
 rcases Q with _ | @⟨u,v,h'⟩
 · exact ⟨aa,co,Or.inr ⟨(aB 0 0 _).symm,cx⟩⟩
 · have hv:=(ai u v).mp h';change ∃ P₁ P₂,IsDegree2Fiber a6 (aI u v hv) P₁ P₂
   by_cases q4:u=0
   · subst q4;have hv0:v=0:=(wZ (by norm_num:2 ≠ 0)).mp (by simpa using hv);subst hv0
     have ⟨hne,_,q1⟩:=em;exact ⟨_,_,Or.inr ⟨hne,q1⟩⟩
   by_cases q3:u = -4
   · subst q3;rcases aO.2.2 v hv with he | he
     · rw[he];exact ⟨Rp,Rp,Or.inl ⟨rfl,aO.1⟩⟩
     · rw[he];exact ⟨Rm,Rm,Or.inl ⟨rfl,aO.2.1⟩⟩
   obtain ⟨P₁,P₂,hne,_,q1⟩:=dq hv q4 q3;exact ⟨P₁,P₂,Or.inr ⟨hne,q1⟩⟩
lemma fz {C:Genus2Curve} {W:WeierstrassCurve.Affine ℂ}
 {φ : C.Point → W.Point} {Q:W.Point} {P₁ P₂ q1 q3:C.Point}
 (h:IsDegree2Fiber φ Q P₁ P₂) (h':IsDegree2Fiber φ Q q1 q3) :
 single P₁ (1:ℤ)+single P₂ 1 =single q1 1+single q3 1:=by
 rcases h with ⟨rfl,hf⟩ | ⟨hne,hf⟩ <;> rcases h' with ⟨rfl,q4⟩ | ⟨hne',q4⟩
 · have:P₁=q1:=Set.singleton_eq_singleton_iff.mp (hf.symm.trans q4);subst this;rfl
 · exfalso;apply hne';have heq:=hf.symm.trans q4;have h1:q1=P₁:=sI.mp (heq.symm.subset (by simp))
   have h2:q3=P₁:=sI.mp (heq.symm.subset (by simp));rw[h1,h2]
 · exfalso;apply hne;have heq:=hf.symm.trans q4;have h1:P₁=q1:=sI.mp (heq.subset (by simp))
   have h2:P₂=q1:=sI.mp (heq.subset (by simp));rw[h1,h2]
 · have heq:=hf.symm.trans q4
   have h1:q1=P₁ ∨ q1=P₂:=by simpa using heq.symm.subset (by simp:q1 ∈ ({q1,q3} : Set C.Point))
   have h2:q3=P₁ ∨ q3=P₂:=by simpa using heq.symm.subset (by simp:q3 ∈ ({q1,q3} : Set C.Point))
   rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
   · exact False.elim (hne' rfl)
   · rfl
   · exact aC0 _ _
   · exact False.elim (hne' rfl)
lemma en:∀ (k:ℕ) (p:Px),(∀ x:ℂ,x ≠ 0 → x^(2*k)*p.eval (-x⁻¹)=(-1:ℂ)^k*p.eval x) →
 ∃ A:Px,∀ x:ℂ,x ≠ 0 → p.eval x=x^k*A.eval (aD x)
 | 0,p,hp=>by
  have hd0:p.natDegree=0:=by
   by_contra q8;let d:=p.natDegree;let q:Px := ∑ i ∈ Finset.range (d+1),C (p.coeff i*(-1)^i)*X^(d-i)
   have qg:q=X^d*p:=by
    rw[← sZ]
    refine b6 (S:={0}) (fun x hx => ?_)
    have hxn:x ≠ 0:=Finset.notMem_singleton.mp hx
    have qb:q.eval x=x^d*p.eval (-x⁻¹):=by
     conv_rhs=>rw[eval_eq_sum_range,Finset.mul_sum]
     dsimp only[q];rw[eval_finsetSum]
     refine fG rfl (fun i hi => ?_)
     simp only[eV,eC,eW,eX];have qf:i ≤ d:=nS.mp (fR.mp hi)
     rw[show -x⁻¹ = (-1:ℂ)*x⁻¹ by ring,mW,inv_pow,
      show x^d=x^i*x^(d-i) from by rw[← pD];congr 1;omega]
     field_simp[w0 i hxn]
    have h0:=hp x hxn;simp only[Nat.mul_zero,pow_zero,oM] at h0;simp[qb,h0]
   have qd:q.natDegree ≤ d :=natDegree_sum_le_of_forall_le _ _ fun i hi=>by
     have qf:i ≤ d:=nS.mp (fR.mp hi);exact lT (nM _ _) (by rw[natDegree_X_pow];omega)
   have qa:p ≠ 0:=fun h0=>q8 (by simp[h0])
   rw[qg,nU (w0 d X_ne_zero) qa,natDegree_X_pow] at qd;exact q8 (by dsimp[d] at qd;omega)
  exact ⟨C (p.coeff 0),fun x _=>by
   conv_lhs=>rw[eq_C_of_natDegree_eq_zero hd0]
   simp⟩
 | k+1,p,hp=>by
  let q1:Px := -C I*(X-C I)^2
  have q5:∀ x:ℂ,x ≠ 0 → q1.eval x=x*aD x:=by
   intro x hx;simp[q1,aD];field_simp[hx]
  have q3:∀ x:ℂ,x ≠ 0 → x^2*q1.eval (-x⁻¹) = -q1.eval x:=by
   intro x hx;simp only[q1,eV,eG,eC,eW,eS,eX]
   have h1:x^2*(-x⁻¹ - I)^2=(-1-I*x)^2:=by
    rw[← mW];congr 1;field_simp[hx]
   calc x^2*(-I*(-x⁻¹ - I)^2)
           = -I*(x^2*(-x⁻¹ - I)^2):=by ring
     _ = -(-I*(x-I)^2):=by
      rw[h1];linear_combination -(x^2+1)*I*I_sq
  have q6:q1.eval 0=I:=by simp[q1,I_sq]
  let α:=p.eval 0*(-I)^(k+1);let r:=p-C α * q1^(k+1)
  have qe:r.eval 0=0:=by
   simp only[r,eS,eV,eC,eW,q6]
   dsimp only[α];rw[mA0,← mW,show -I*I=(1:ℂ) from by rw[neg_mul,← sq,I_sq];norm_num,
    one_pow,mO,sub_self]
  have qc:X ∣ r:=by simpa using dR.mpr qe
  rcases qc with ⟨q,hq⟩
  have q7:∀ x:ℂ,x ≠ 0 → x^(2*k)*q.eval (-x⁻¹)=(-1:ℂ)^k*q.eval x:=by
   intro x hx
   have q4:x^(2*(k+1))*r.eval (-x⁻¹)=(-1:ℂ)^(k+1)*r.eval x:=by
    simp only[r,eS,eV,eC,eW];rw[mul_sub,hp x hx,mul_sub];congr 1
    have h1:x^(2*(k+1))*(q1.eval (-x⁻¹))^(k+1) =(-1:ℂ)^(k+1)*(q1.eval x)^(k+1):=by
     rw[pow_mul,← mW,q3 x hx,show -q1.eval x=(-1:ℂ)*q1.eval x by ring,mW]
    calc x^(2*(k+1))*(α * q1.eval (-x⁻¹)^(k+1))
            = α * (x^(2*(k+1))*q1.eval (-x⁻¹)^(k+1)):=by ring
      _=(-1:ℂ)^(k+1)*(α * q1.eval x^(k+1)):=by rw[h1];ring
   have q9:∀ z:ℂ,r.eval z=z*q.eval z:=fun z=>by rw[hq];simp
   rw[q9,q9] at q4
   have h1:(-x)*(x^(2*k)*q.eval (-x⁻¹))=(-x)*((-1:ℂ)^k*q.eval x):=by
    calc (-x)*(x^(2*k)*q.eval (-x⁻¹))
            = x^(2*(k+1))*(-x⁻¹ * q.eval (-x⁻¹)):=by
             rw[show 2*(k+1)=2*k+2 by omega,pD];field_simp[hx]
      _=(-1:ℂ)^(k+1)*(x*q.eval x):=q4
      _=(-x)*((-1:ℂ)^k*q.eval x):=by rw[pow_succ];ring
   exact mL (g0.mpr hx) h1
  obtain ⟨A',hA'⟩:=en k q q7
  refine ⟨A'+C α * X^(k+1),fun x hx => ?_⟩
  have qh:p.eval x=x*q.eval x + α * (q1.eval x)^(k+1):=by
   have:p=r+C α * q1^(k+1):=by simp[r]
   rw[this,hq];simp
  rw[qh,hA' x hx,q5 x hx];simp[mW];ring
lemma fH (a b:Px) (hN:a^2-b^2*fC ≠ 0) :
 ∃ (d:ℕ) (a' b' A B:Px),Even d ∧ 4 ≤ d ∧ A^2-B^2*gE ≠ 0 ∧ a'^2-b'^2*fC ≠ 0 ∧ (∀ x:ℂ,x ≠ 0 →
   a'.eval x=x^d*a.eval (-x⁻¹) ∧
   b'.eval x=I*x^(d-3)*b.eval (-x⁻¹)) ∧
  (∀ (x y:ℂ),y^2=x^5+x → x ≠ 0 → (a.eval x+b.eval x*y)*(a'.eval x+b'.eval x*y) =
    x^d*(A.eval (aD x)+B.eval (aD x)*b4 x y)):=by
 let m:=max a.natDegree (b.natDegree+3)+2;let d:=2*m;have qa:Even d:=⟨m,by omega⟩
 have qG:4 ≤ d:=by omega
 have qC:a.natDegree ≤ d:=by omega
 have qF:b.natDegree ≤ d-3:=by omega
 let a':Px := ∑ j ∈ Finset.range (d+1),C (a.coeff j*(-1)^j)*X^(d-j)
 let b':Px := ∑ j ∈ Finset.range (d-3+1),C (I*b.coeff j*(-1)^j)*X^(d-3-j)
 have q4:∀ x:ℂ,x ≠ 0 → a'.eval x=x^d*a.eval (-x⁻¹):=by
  intro x hx
  simp only[a',eval_finsetSum,eV,eC,eW,eX,eval_eq_sum_range' (Nat.lt_succ_of_le qC),Finset.mul_sum]
  refine fG rfl (fun j hj => ?_)
  have qH:j ≤ d:=nS.mp (fR.mp hj)
  rw[show -x⁻¹ = (-1:ℂ)*x⁻¹ by ring,mW,inv_pow,show x^d=x^j*x^(d-j) from by rw[← pD];congr 1;omega]
  field_simp[w0 j hx]
 have q6:∀ x:ℂ,x ≠ 0 → b'.eval x=I*x^(d-3)*b.eval (-x⁻¹):=by
  intro x hx
  simp only[b',eval_finsetSum,eV,eC,eW,eX,eval_eq_sum_range' (Nat.lt_succ_of_le qF),Finset.mul_sum]
  refine fG rfl (fun j hj => ?_)
  have qH:j ≤ d-3:=nS.mp (fR.mp hj)
  rw[show -x⁻¹ = (-1:ℂ)*x⁻¹ by ring,mW,inv_pow,
   show x^(d-3)=x^j*x^(d-3-j) from by rw[← pD];congr 1;omega]
  field_simp[w0 j hx]
 have qg:(-1:ℂ)^d=1:=qa.neg_one_pow
 have hN':a'^2-b'^2*fC ≠ 0:=fun h0=>by
  obtain ⟨x,hx⟩:=b5 (insert 0 (a^2-b^2*fC).roots.toFinset)
  simp only[fI,mT,rP hN,IsRoot,not_or] at hx;have qo : -x⁻¹ ≠ 0:=g0.mpr (iN hx.1)
  have qA:=gC (eval (-x⁻¹)) h0
  simp only[eZ,eS,eW,eV,q4 (-x⁻¹) qo,
   q6 (-x⁻¹) qo,show -(-x⁻¹)⁻¹ = x from by field_simp[hx.1],ab] at qA
  have qq:(-x⁻¹)^(2*d)*(a^2-b^2*fC).eval x=0:=by
   simp only[eS,eW,eV,ab]
   have h1:((-x⁻¹)^(d-3))^2*((-x⁻¹)^5 + -x⁻¹) = -((-x⁻¹)^(2*d)*(x^5+x)):=by
    have h3:d=(d-3)+3:=by omega
    have qw:2*d=2*(d-3)+6:=by omega
    rw[← pow_mul,qw,pD];field_simp[w0 (2*(d-3)) qo,hx.1];ring
   have h2p:((-x⁻¹)^d)^2=(-x⁻¹)^(2*d):=by rw[← pow_mul];congr 1;ring
   linear_combination qA-h2p*a.eval x^2 +I^2*b.eval x^2*h1 - b.eval x^2*(-x⁻¹)^(2*d)*(x^5+x)*I_sq
  exact m0 (w0 (2*d) qo) hx.2 qq
 let M:Px:=a*a'+b*b'*fC;let K:Px:=a*b'+a'*b
 have q9:∀ x:ℂ,x ≠ 0 → x^d*a'.eval (-x⁻¹)=a.eval x:=by
  intro x hx
  rw[q4 (-x⁻¹) (g0.mpr (iN hx)),show -(-x⁻¹)⁻¹ = x by field_simp[hx],
   ← mA0,← mW,show x * -x⁻¹ = (-1:ℂ) by field_simp[hx],qg,oM]
 have q8:∀ x:ℂ,x ≠ 0 → x^(d-3)*b'.eval (-x⁻¹) = -I*b.eval x:=by
  intro x hx
  have qs:(-1:ℂ)^(d-3) = -1:=by
   have:Odd (d-3):=⟨m-2,by omega⟩;exact this.neg_one_pow
  rw[q6 (-x⁻¹) (g0.mpr (iN hx)),show -(-x⁻¹)⁻¹ = x by field_simp[hx]]
  calc x^(d-3)*(I*(-x⁻¹)^(d-3)*b.eval x)
          = I*(x * -x⁻¹)^(d-3)*b.eval x:=by rw[mW];ring
    _ = -I*b.eval x:=by rw[show x * -x⁻¹ = (-1:ℂ) by field_simp[hx],qs];ring
 have qi:∀ x:ℂ,x ≠ 0 → x^(2*d)*M.eval (-x⁻¹)=(-1:ℂ)^d*M.eval x:=by
  intro x hx;rw[qg,oM];have qo : -x⁻¹ ≠ 0:=g0.mpr (iN hx);simp only[M,eD,eV,ab]
  have h1:x^(2*d)*(a.eval (-x⁻¹)*a'.eval (-x⁻¹))=a.eval x*a'.eval x:=by
   rw[two_mul,pD]
   calc (x^d*x^d)*(a.eval (-x⁻¹)*a'.eval (-x⁻¹))
           = (x^d*a.eval (-x⁻¹))*(x^d*a'.eval (-x⁻¹)):=by ring
     _=a.eval x*a'.eval x:=by rw[← q4 x hx,q9 x hx,mC]
  have h2:x^(2*d)*(b.eval (-x⁻¹)*b'.eval (-x⁻¹)*((-x⁻¹)^5 + -x⁻¹)) =b.eval x*b'.eval x*(x^5+x):=by
   have qw:2*d=(d-3)+(d-3)+6:=by omega
   have qm:x^6*((-x⁻¹)^5 + -x⁻¹) = -(x^5+x):=by field_simp[hx];ring
   rw[qw,pD,pD]
   calc x^(d-3)*x^(d-3)*x^6 *(b.eval (-x⁻¹)*b'.eval (-x⁻¹)*((-x⁻¹)^5 + -x⁻¹))
           = (x^(d-3)*b.eval (-x⁻¹))*(x^(d-3)*b'.eval (-x⁻¹)) *(x^6*((-x⁻¹)^5 + -x⁻¹)):=by ring
     _=(x^(d-3)*b.eval (-x⁻¹))*(-I*b.eval x) * -(x^5+x):=by
      rw[q8 x hx,qm]
     _=b.eval x*(I*x^(d-3)*b.eval (-x⁻¹))*(x^5+x):=by ring
     _=b.eval x*b'.eval x*(x^5+x):=by rw[q6 x hx]
  rw[mul_add,h1,h2]
 obtain ⟨A,hA⟩:=en d M qi
 have q7:∀ x:ℂ,x ≠ 0 → I*x^(2*d-3)*K.eval (-x⁻¹)=K.eval x:=by
  intro x hx;simp only[K,eD,eV];rw[show 2*d-3=d+(d-3) by omega,pD]
  calc I*(x^d*x^(d-3)) *(a.eval (-x⁻¹)*b'.eval (-x⁻¹)+a'.eval (-x⁻¹)*b.eval (-x⁻¹))
          = I*(x^d*a.eval (-x⁻¹))*(x^(d-3)*b'.eval (-x⁻¹)) +
           (x^d*a'.eval (-x⁻¹))*(I*x^(d-3)*b.eval (-x⁻¹)):=by ring
    _=I*a'.eval x*(-I*b.eval x)+a.eval x*b'.eval x:=by
     rw[← q4 x hx,q8 x hx,q9 x hx,← q6 x hx]
    _=a.eval x*b'.eval x+a'.eval x*b.eval x:=by
     have:I * -I=(1:ℂ):=by rw[mul_neg,← sq,I_sq];norm_num
     linear_combination a'.eval x*b.eval x*this
 have qB:K.eval I=0:=by
  have h:=q7 I cN
  have hinv : -(I:ℂ)⁻¹ = I:=by
   field_simp[cN];linear_combination -I_sq
  have qt:I*I^(2*d-3)=(-1:ℂ):=by
   rw[← pS,show 2*d-3+1=2*(2*m-1) by omega,pow_mul,I_sq];exact Odd.neg_one_pow ⟨m-1,by omega⟩
  have h':(I*I^(2*d-3))*K.eval I=K.eval I:=by
   rw[← hinv];simpa [mA0] using h
  rw[qt,neg_one_mul] at h';have h:=h';linear_combination -(1/2:ℂ)*h
 obtain ⟨ql,qp⟩:=dR.mpr qB;let q1:=C z8⁻¹ * ql
 have qd:K=C z8*(X-C I)*q1:=by
  dsimp only[q1];rw[qp]
  calc (X-C I)*ql=C (z8*z8⁻¹)*(X-C I)*ql:=by
           rw[mul_inv_cancel₀ aQ,C_1,oM]
    _=_:=by rw[map_mul];ring
 have qc:∀ x:ℂ,x ≠ 0 → x^(2*(d-2))*q1.eval (-x⁻¹)=(-1:ℂ)^(d-2)*q1.eval x:=by
  intro x hx;have h1:(-1:ℂ)^(d-2)=1:=Even.neg_one_pow ⟨m-1,by omega⟩;rw[h1,oM]
  by_cases qz:x=I
  ·
   subst qz
   have qf:∀ z:ℂ,z ≠ 0 → z ≠ I → z^(2*(d-2))*q1.eval (-z⁻¹)=q1.eval z:=by
    intro z hz hzi;have hk:=q7 z hz;rw[qd] at hk;simp only[eV,eC,eS,eX] at hk
    have qk:z8*(z-I) ≠ 0:=m0 aQ (s0.mpr hzi);apply mL qk
    calc z8*(z-I)*(z^(2*(d-2))*q1.eval (-z⁻¹))
            = I*z^(2*d-3)*(z8*(-z⁻¹ - I)*q1.eval (-z⁻¹)):=by
             rw[show 2*d-3=2*(d-2)+1 by omega,pD];field_simp[hz]
             linear_combination z8*z*q1.eval (-(1/z))*I_sq
      _=z8*(z-I)*q1.eval z:=hk
   let qh:ℕ → ℂ:=fun n=>I+((n:ℂ)+2)⁻¹
   have q5:Tendsto qh atTop (nhds I):=by
    have h0:Tendsto (fun n:ℕ => ((n:ℂ)+2)⁻¹) atTop (nhds 0):=by
     rw[tZ]
     refine squeeze_zero (fun _=>nN _)
      (fun n=>show ‖((n:ℂ)+2)⁻¹‖ ≤ ((n:ℝ)+1)⁻¹ from ?_) ?_
     · rw[norm_inv]
       have:(n:ℝ)+1 ≤ ‖(n:ℂ)+2‖:=by
        have:((n:ℂ)+2)=(((n:ℝ)+2:ℝ):ℂ):=by push_cast;rfl
        rw[this,Complex.norm_real,Real.norm_of_nonneg (by positivity)];linarith
       exact inv_anti₀ (by positivity) this
     · exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tK)
    simpa [qh] using tK.add h0
   have qn:Tendsto (fun n=>(qh n)^(2*(d-2))*q1.eval (-(qh n)⁻¹)) atTop
    (nhds (I^(2*(d-2))*q1.eval (-I⁻¹))) :=
    (q5.pow _).mul ((q1.continuous.continuousAt).tendsto.comp
     ((q5.inv₀ cN).neg))
   have qj:Tendsto (fun n=>q1.eval (qh n)) atTop (nhds (q1.eval I)) :=
    q1.continuous.continuousAt.tendsto.comp q5
   refine tendsto_nhds_unique qn (qj.congr' ?_)
   filter_upwards [Filter.eventually_gt_atTop 0] with n _
   have qr:((n:ℂ)+2) ≠ 0:=by exact_mod_cast (by omega:n+2 ≠ 0)
   have qy:qh n ≠ I:=by simp[qh,qr]
   have qx:qh n ≠ 0:=fun h0=>by
    have:=gC Complex.im h0
    have qD:(((n:ℂ)+2)⁻¹).im=0:=by
     have:((n:ℂ)+2)⁻¹ = ((((n:ℝ)+2)⁻¹ : ℝ):ℂ):=by push_cast;rfl
     rw[this,Complex.ofReal_im]
    simp[qh,qD] at this
   exact (qf (qh n) qx qy).symm
  · have hk:=q7 x hx;rw[qd] at hk;simp only[eV,eC,eS,eX] at hk
    have qk:z8*(x-I) ≠ 0:=m0 aQ (s0.mpr qz);apply mL qk
    calc z8*(x-I)*(x^(2*(d-2))*q1.eval (-x⁻¹))
            = I*x^(2*d-3)*(z8*(-x⁻¹ - I)*q1.eval (-x⁻¹)):=by
             rw[show 2*d-3=2*(d-2)+1 by omega,pD];field_simp[hx];ring_nf;rw[I_sq];ring
      _=z8*(x-I)*q1.eval x:=hk
 obtain ⟨B,hB⟩:=en (d-2) q1 qc
 have q3:∀ (x y:ℂ),y^2=x^5+x → x ≠ 0 → (a.eval x+b.eval x*y)*(a'.eval x+b'.eval x*y) =
   x^d*(A.eval (aD x)+B.eval (aD x)*b4 x y):=by
  intro x y hy hx
  have h1:(a.eval x+b.eval x*y)*(a'.eval x+b'.eval x*y) =M.eval x+K.eval x*y:=by
   simp only[M,K,eD,eV,ab,← hy];ring
  rw[h1,hA x hx,qd];simp only[eV,eC,eS,eX];rw[hB x hx];unfold b4
  have h2:x^d=x^(d-2)*x^2:=by rw[← pD,show d-2+2=d by omega]
  rw[h2];field_simp[hx]
 have qu:A^2-B^2*gE ≠ 0:=fun h0=>by
  classical
  let Bad:Finset ℂ:={0} ∪ (a^2-b^2*fC).roots.toFinset ∪
   (a'^2-b'^2*fC).roots.toFinset
  obtain ⟨x,hx⟩:=b5 Bad;simp only[Bad,Finset.mem_union,fS,mT,rP hN,rP hN',IsRoot,not_or] at hx
  rcases hx with ⟨⟨hx0,hxN⟩,hxN'⟩;obtain ⟨y,hy⟩:=af x;have h1:=q3 x y hy hx0
  have h2:=q3 x (-y) (by linear_combination hy) hx0
  have qb:b4 x (-y) = -b4 x y:=by unfold b4;ring
  have qe:=congr_arg₂ (· * ·) h1 h2
  rw[qb] at qe
  have qn:(a.eval x+b.eval x*y)*(a'.eval x+b'.eval x*y) *
   ((a.eval x+b.eval x * -y)*(a'.eval x+b'.eval x * -y)) =
   (a^2-b^2*fC).eval x*(a'^2-b'^2*fC).eval x:=by
   simp only[eS,eW,eV,ab,← hy];ring
  have qj:x^d*(A.eval (aD x)+B.eval (aD x)*b4 x y) *(x^d*(A.eval (aD x)+B.eval (aD x) * -b4 x y)) =
   x^(2*d)*(A^2-B^2*gE).eval (aD x):=by
   simp only[eS,eW,eV,cd,two_mul,pD];linear_combination -(x^d)^2*B.eval (aD x)^2*ao hy hx0
  rw[qn,qj,h0,eZ,mZ0] at qe;exact m0 hxN hxN' qe
 exact ⟨d,a',b',A,B,qa,qG,qu,hN',fun x hx=>⟨q4 x hx,q6 x hx⟩,q3⟩
lemma ak {α : Type*} {a b : α} {v:ℤ} (h:a ≠ b) :
 (single a v) b=0:=by
 classical
 exact Finsupp.single_eq_of_ne h.symm
noncomputable def ir:DecidableEq a3.Point:=Classical.decEq _
lemma bY (a b:a3.Point) (v:ℤ) :
 (single a v) b = @ite _ (a=b) (ir a b) v 0:=by
 let _:=ir
 by_cases h:a=b
 · subst h;simp
 · simp[h,Finsupp.single_eq_of_ne (Ne.symm h)]
lemma d9 (p:Px) (n:ℕ) (x:ℂ) :
 (p^n).rootMultiplicity x=n*p.rootMultiplicity x:=by
 by_cases hp:p=0
 · rcases n with _ | n <;> simp[hp,zero_pow (Nat.succ_ne_zero _)]
 · induction n with
   | zero=>simp[rZ (by simp:(1:Px).eval x ≠ 0)]
   | succ k ih =>
    rw[pow_succ,rootMultiplicity_mul (m0 (w0 k hp) hp),ih,Nat.succ_mul]
lemma fk (p:Px) (x:ℂ):(-p).rootMultiplicity x=p.rootMultiplicity x:=by
 by_cases hp:p=0
 · simp[hp]
 · have h1 : -p=C (-1)*p:=by simp
   rw[h1,rootMultiplicity_mul (m0 (by simp) hp),rZ (by simp:(C (-1:ℂ)).eval x ≠ 0),zA]
lemma ej {p q:Px} {x:ℂ} (hp:p ≠ 0)
 (hlt:p.rootMultiplicity x < q.rootMultiplicity x) :
 (p+q).rootMultiplicity x=p.rootMultiplicity x:=by
 set k:=p.rootMultiplicity x;rcases pow_rootMultiplicity_dvd p x with ⟨u,hu⟩
 rcases (pow_dvd_pow _ hlt).trans (pow_rootMultiplicity_dvd q x) with ⟨v,hv⟩
 have h1:(X-C x)^k ∣ p+q :=
  ⟨u+(X-C x)*v,by rw[show p+q=(X-C x)^k*u+(X-C x)^k.succ*v by rw[← hu,← hv],pow_succ];ring⟩
 have h2 : ¬(X-C x)^(p.rootMultiplicity x+1) ∣ p+q:=fun ⟨w,hw⟩ =>
  br hp x ⟨w-v,by
   calc p=(p+q)-q:=(add_sub_cancel_right p q).symm
     _=(X-C x)^(p.rootMultiplicity x+1)*(w-v):=by rw[hw,hv,Nat.succ_eq_add_one];ring⟩
 have hne:p+q ≠ 0:=fun h0=>h2 (h0 ▸ dvd_zero _)
 exact le_antisymm (nS.mp (not_le.mp fun hc =>
  h2 ((le_rootMultiplicity_iff hne).mp hc))) ((le_rootMultiplicity_iff hne).mpr h1)
noncomputable abbrev aK (a b:Px) (P:a3.Point):ℤ:=a3.polyOrd a b P
def a7 (F:ℂ → ℂ) (m:ℕ):Prop := ∃ c:ℂ,c ≠ 0 ∧ Tendsto (fun t:ℂ => F t/t^m) (nh) (nhds c)
lemma cB {k:ℕ} (hk:0 < k) :
 Tendsto (fun t:ℂ => t^k) (nh) (nhds 0) :=
 ((by simpa [zero_pow hk.ne'] using ((continuous_pow k:Continuous fun t:ℂ => t^k).continuousAt
      (x:=0)).tendsto :
      Tendsto (fun t:ℂ => t^k) (nhds 0) (nhds 0))).mono_left nhdsWithin_le_nhds
lemma a8 {F G:ℂ → ℂ} {m:ℕ} (h:a7 F m)
 (heq:∀ᶠ t in nh,F t=G t):a7 G m:=by
 rcases h with ⟨c,hc,ht⟩;exact ⟨c,hc,ht.congr' (by filter_upwards [heq] with t ht';rw[ht'])⟩
lemma au {F:ℂ → ℂ} :
 a7 F 0 ↔ ∃ c:ℂ,c ≠ 0 ∧ Tendsto F (nh) (nhds c):=by
 simp[a7]
lemma fl:a7 (fun t:ℂ => t) 1 :=⟨1,one_ne_zero,tK.congr' (by
  filter_upwards [sW] with t (ht:t ≠ 0);simp[div_self ht])⟩
lemma bt {F:ℂ → ℂ} {m n:ℕ} (hm:a7 F m) (hn:a7 F n) :
 m=n:=by
 wlog hlt:m ≤ n generalizing m n
 · exact (this hn hm (by omega)).symm
 by_cases heq:m=n
 · exact heq
 rcases hm with ⟨c,hc,q1⟩;rcases hn with ⟨d,_,q3⟩
 have h0:Tendsto (fun t:ℂ => (F t/t^n)*t^(n-m))
  (nh) (nhds (d*0)) :=
  q3.mul (cB (by omega))
 have h1:Tendsto (fun t:ℂ => (F t/t^n)*t^(n-m))
  (nh) (nhds c):=q1.congr' (by
  filter_upwards [sW] with t (ht:t ≠ 0)
  have hp:t^n=t^m*t^(n-m):=by rw[← pD];congr 1;omega
  rw[hp];field_simp[ht])
 rw[mZ0] at h0;exact absurd (tendsto_nhds_unique h1 h0) hc
lemma ap {F G:ℂ → ℂ} {m n:ℕ} (hF:a7 F m) (hG:a7 G n) :
 a7 (fun t=>F t*G t) (m+n):=by
 rcases hF with ⟨c,hc,q1⟩;rcases hG with ⟨d,hd,q3⟩
 refine ⟨c*d,m0 hc hd,(q1.mul q3).congr' ?_⟩
 filter_upwards [sW] with t (_:t ≠ 0);rw[pD,div_mul_div_comm]
lemma bk {F:ℂ → ℂ} {m:ℕ} (h:a7 F m) (k:ℕ) :
 a7 (fun t=>(F t)^k) (k*m):=by
 rcases h with ⟨c,hc,ht⟩
 refine ⟨c^k,w0 k hc,(ht.pow k).congr' ?_⟩
 filter_upwards [sW] with t (_:t ≠ 0);rw[div_pow,← pow_mul,mC]
lemma gl {F:ℂ → ℂ} {m:ℕ} (h:a7 F m) :
 a7 (fun t => -F t) m:=by
 rcases h with ⟨c,hc,ht⟩;exact ⟨-c,g0.mpr hc,by simpa [neg_div] using ht.neg⟩
lemma fN {F G:ℂ → ℂ} {n:ℕ} (hF:a7 F 0)
 (q5:a7 (fun t=>F t*G t) n):a7 G n:=by
 rcases au.mp hF with ⟨c,hc,q3⟩;rcases q5 with ⟨d,hd,q1⟩
 have q4:∀ᶠ t in nh,F t ≠ 0 :=q3.eventually (oN.mem_nhds hc)
 refine ⟨d/c,d0 hd hc,(q1.div q3 hc).congr' ?_⟩
 filter_upwards [q4] with t hFt;change (F t*G t/t^n)/F t=G t/t^n;field_simp[hFt]
lemma bp {F G:ℂ → ℂ} {m n:ℕ} (hF:a7 F m) (hG:a7 G n)
 (hlt:m < n):a7 (fun t=>F t+G t) m:=by
 rcases hF with ⟨c,hc,q1⟩;rcases hG with ⟨d,_,q3⟩
 have q4:Tendsto (fun t:ℂ => G t/t^m) (nh) (nhds 0):=by
  have h1:=q3.mul (cB (show 0 < n-m by omega));rw[mZ0] at h1
  refine h1.congr' ?_
  filter_upwards [sW] with t (ht:t ≠ 0)
  have hp:t^n=t^m*t^(n-m):=by rw[← pD];congr 1;omega
  rw[hp];field_simp[ht]
 refine ⟨c,hc,(by simpa using q1.add q4 :
                  Tendsto (fun t=>F t/t^m+G t/t^m) _ (nhds c)).congr' ?_⟩
 filter_upwards [sW] with t _;rw[add_div]
lemma cj {p:Px} (hp:p ≠ 0) {x:ℂ → ℂ} {x₀:ℂ} {e:ℕ}
 (hx:Tendsto x (nh) (nhds x₀))
 (q3:a7 (fun t=>x t-x₀) e) :
 a7 (fun t=>p.eval (x t)) (e*p.rootMultiplicity x₀):=by
 set k:=p.rootMultiplicity x₀;have q4:(X-C x₀)^k ∣ p:=pow_rootMultiplicity_dvd p x₀
 rcases q4 with ⟨q,hq⟩
 have q5:q.eval x₀ ≠ 0:=by
  intro h0;obtain ⟨r,hr⟩:=dR.mpr h0;have q1:(X-C x₀)^(k+1) ∣ p:=⟨r,by rw[hq,hr,pow_succ];ring⟩
  exact absurd ((le_rootMultiplicity_iff hp).mpr q1) (by omega)
 have h1:a7 (fun t=>(x t-x₀)^k) (k*e):=bk q3 k
 have h2:a7 (fun t=>q.eval (x t)) 0 :=
  au.mpr ⟨q.eval x₀,q5,q.continuous.continuousAt.tendsto.comp hx⟩
 rw[mC e k,← aZ (k*e)]
 refine a8 (ap h1 h2) (eF fun t => ?_)
 simp[hq]
lemma e5 {f:ℂ → ℂ} {y₀:ℂ} (q5:y₀ ≠ 0) (hf:ContinuousAt f 0)
 (hf0:f 0=y₀^2) :
 ∃ y:ℂ → ℂ,ContinuousAt y 0 ∧ y 0=y₀ ∧ ∀ᶠ t in nhds (0:ℂ),(y t)^2=f t:=by
 have q7:y₀^2 ≠ 0:=w0 2 q5
 let g:ℂ → ℂ:=fun t=>f t/y₀^2
 have hg:ContinuousAt g 0:=hf.div_const _
 have q6:g 0=1:=by simp[g,hf0,q7]
 let y:ℂ → ℂ:=fun t=>y₀*Complex.exp ((1/2:ℂ)*Complex.log (g t))
 have q4:(1:ℂ) ∈ Complex.slitPlane:=by simp[Complex.mem_slitPlane_iff]
 have q3:ContinuousAt y 0 :=continuousAt_const.mul (Complex.continuous_exp.continuousAt.comp
   (continuousAt_const.mul (ContinuousAt.comp_of_eq (Complex.hasStrictDerivAt_log
     q4).hasDerivAt.continuousAt hg q6)))
 have q1:y 0=y₀:=by simp[y,q6]
 have q8:∀ᶠ t in nhds (0:ℂ),g t ≠ 0 :=hg.eventually (oN.mem_nhds (by rw[q6];exact one_ne_zero))
 refine ⟨y,q3,q1,?_⟩
 filter_upwards [q8] with t hgt;dsimp only[y];rw[mW,← Complex.exp_nat_mul]
 have h2:((2:ℕ):ℂ)*(1/2*Complex.log (g t))=Complex.log (g t):=by push_cast;ring
 rw[h2,Complex.exp_log hgt];dsimp only[g];field_simp[q7]
lemma dK {a b g:Px} {x₀ y₀:ℂ} (hy:y₀^2=g.eval x₀) (hy0:y₀ ≠ 0)
 (hN:a^2-b^2*g ≠ 0) :
 ∃ (k:ℕ) (a₁ b₁:Px),k=(if a=0 then b.rootMultiplicity x₀
   else if b=0 then a.rootMultiplicity x₀
   else min (a.rootMultiplicity x₀) (b.rootMultiplicity x₀)) ∧
  a₁=a /ₘ (X-C x₀)^k ∧ b₁=b /ₘ (X-C x₀)^k ∧
  a=(X-C x₀)^k*a₁ ∧ b=(X-C x₀)^k*b₁ ∧
  ¬(a₁.eval x₀=0 ∧ b₁.eval x₀=0) ∧
  a^2-b^2*g=(X-C x₀)^(2*k)*(a₁^2-b₁^2*g) ∧
  2*k ≤ (a^2-b^2*g).rootMultiplicity x₀:=by
 obtain ⟨ha,hb,q3,_,_⟩:=d1 (A:=a) (B:=b) (g:=g) hy hy0 hN
 set k:=if a=0 then b.rootMultiplicity x₀
  else if b=0 then a.rootMultiplicity x₀
  else min (a.rootMultiplicity x₀) (b.rootMultiplicity x₀)
 have q1:a^2-b^2*g =(X-C x₀)^(2*k)*((a /ₘ (X-C x₀)^k)^2-(b /ₘ (X-C x₀)^k)^2*g):=by
  conv_lhs=>rw[ha,hb]
  rw[pow_mul'];ring
 exact ⟨k,_,_,rfl,rfl,rfl,ha,hb,fun ⟨h1,h2⟩=>q3.elim (fun h=>h h1) (fun h=>h h2),
  q1,(le_rootMultiplicity_iff hN).mpr ⟨_,q1⟩⟩
lemma bA {a b g:Px} (hN:a^2-b^2*g ≠ 0)
 {x₀ y₀:ℂ} (q8:y₀^2=g.eval x₀)
 (qj:y₀=0 → g.rootMultiplicity x₀=1)
 {x y:ℂ → ℂ} {e:ℕ} (he:0 < e)
 (q1:Tendsto x (nh) (nhds x₀))
 (qa:Tendsto y (nh) (nhds y₀))
 (q7:∀ᶠ t in nh,(y t)^2=g.eval (x t))
 (qd:(y₀ ≠ 0 ∧ a7 (fun t=>x t-x₀) e) ∨ (y₀=0 ∧ a7 (fun t=>x t-x₀) (2*e) ∧ a7 y e)) :
 let m:ℤ :=let N:=a^2-b^2*g
  if y₀=0 then (N.rootMultiplicity x₀:ℤ)
  else
   let k :=if a=0 then b.rootMultiplicity x₀
    else if b=0 then a.rootMultiplicity x₀
    else min (a.rootMultiplicity x₀) (b.rootMultiplicity x₀)
   let a₁:=a /ₘ (X-C x₀)^k;let b₁:=b /ₘ (X-C x₀)^k
   if a₁.eval x₀+b₁.eval x₀*y₀ ≠ 0 then (k:ℤ)
   else (N.rootMultiplicity x₀:ℤ)-(k:ℤ)
 0 ≤ m ∧ a7 (fun t=>a.eval (x t)+b.eval (x t)*y t) (e*m.toNat):=by
 rcases qd with ⟨hy0,q3⟩ | ⟨hy0,q3,hyord⟩
 · obtain ⟨k,a₁,b₁,qq,q6,qc,ha,hb,qo,qb,qz⟩ :=dK q8 hy0 hN;set N:=a^2-b^2*g
   have qp:a₁^2-b₁^2*g ≠ 0:=fun h0=>hN (by rw[qb,h0,mZ0])
   have qm:(a₁^2-b₁^2*g).rootMultiplicity x₀=N.rootMultiplicity x₀-2*k:=by
    have:=gC (rootMultiplicity x₀) qb
    rw[rootMultiplicity_mul (qb ▸ hN),rootMultiplicity_X_sub_C_pow] at this;omega
   have q9:a7 (fun t =>
    (a₁.eval (x t)+b₁.eval (x t)*y t)*(a₁.eval (x t)-b₁.eval (x t)*y t))
    (e*(N.rootMultiplicity x₀-2*k)):=by
    rw[← qm]
    refine a8 (cj qp q1 q3) ?_
    filter_upwards [q7] with t ht;simp only[eS,eW,eV,← ht];ring
   have qh:Tendsto (fun t=>a₁.eval (x t)+b₁.eval (x t)*y t)
    (nh) (nhds (a₁.eval x₀+b₁.eval x₀*y₀)) :=
    (a₁.continuous.continuousAt.tendsto.comp q1).add
     ((b₁.continuous.continuousAt.tendsto.comp q1).mul qa)
   have qe:Tendsto (fun t=>a₁.eval (x t)-b₁.eval (x t)*y t)
    (nh) (nhds (a₁.eval x₀-b₁.eval x₀*y₀)) :=
    (a₁.continuous.continuousAt.tendsto.comp q1).sub
     ((b₁.continuous.continuousAt.tendsto.comp q1).mul qa)
   have qA:a7 (fun t=>(x t-x₀)^k) (e*k):=by
    rw[mC];exact bk q3 k
   have qu:∀ t,a.eval (x t)+b.eval (x t)*y t =
    (x t-x₀)^k*(a₁.eval (x t)+b₁.eval (x t)*y t):=fun t=>by
    conv_lhs=>rw[ha,hb]
    simp only[eV,eW,eS,eX,eC];ring
   dsimp only;simp only[hy0,↓reduceIte,← qq,← q6,← qc]
   by_cases hp:a₁.eval x₀+b₁.eval x₀*y₀ ≠ 0
   · rw[if_pos hp];refine ⟨Int.natCast_nonneg k,?_⟩;rw[Int.toNat_natCast]
     have h0:a7 (fun t=>a₁.eval (x t)+b₁.eval (x t)*y t) 0 :=au.mpr ⟨_,hp,qh⟩
     have hm:=ap qA h0;rw[aZ] at hm
     exact a8 hm (eF fun t=>(qu t).symm)
   · simp only[hp,↓reduceIte];push Not at hp
     have qt:a₁.eval x₀-b₁.eval x₀*y₀ ≠ 0:=by
      intro hm0
      have qg:a₁.eval x₀=0:=by linear_combination (hp+hm0)/2
      have qx:b₁.eval x₀*y₀=0:=by linear_combination (hp-hm0)/2
      exact qo ⟨qg,(mZ.mp qx).resolve_right hy0⟩
     have hm0:a7 (fun t=>a₁.eval (x t)-b₁.eval (x t)*y t) 0 :=au.mpr ⟨_,qt,qe⟩
     have q5:a7 (fun t =>
      (a₁.eval (x t)-b₁.eval (x t)*y t)*(a₁.eval (x t)+b₁.eval (x t)*y t))
      (e*(N.rootMultiplicity x₀-2*k)) :=
      a8 q9 (eF fun t=>mC _ _)
     have qi:=fN hm0 q5;have ql:=ap qA qi
     have hle:(k:ℤ) ≤ (N.rootMultiplicity x₀:ℤ):=by exact_mod_cast (by omega:k ≤ N.rootMultiplicity
       x₀)
     refine ⟨by omega,?_⟩
     have qy:e*k+e*(N.rootMultiplicity x₀-2*k) =e*((N.rootMultiplicity x₀:ℤ)-(k:ℤ)).toNat:=by
      rw[← mul_add];congr 1;omega
     rw[qy] at ql
     exact a8 ql (eF fun t=>(qu t).symm)
 · dsimp only;simp only[hy0,↓reduceIte,Int.natCast_nonneg,Int.toNat_natCast,true_and]
   have qB:=qj hy0
   have qr:∀ (sa sb:ℂ),sa=1 → sb=1 ∨ sb = -1 →
    ∃ m:ℕ,a7 (fun t=>a.eval (x t)+sb*(b.eval (x t)*y t)) (e*m) ∧ (∀ s':ℂ,s'=1 ∨ s' = -1 →
      a7 (fun t=>a.eval (x t)+s'*(b.eval (x t)*y t)) (e*m)):=by
    intro _ _ _ _
    by_cases qg:a=0
    · have qk:b ≠ 0:=fun qk=>hN (by simp[qg,qk])
      refine ⟨2*b.rootMultiplicity x₀+1,?_⟩
      have q4:∀ s':ℂ,s'=1 ∨ s' = -1 → a7 (fun t=>a.eval (x t)+s'*(b.eval (x t)*y t))
        (e*(2*b.rootMultiplicity x₀+1)):=by
       intro s' hs';have h1:=ap (cj qk q1 q3) hyord
       rw[show 2*e*b.rootMultiplicity x₀+e =e*(2*b.rootMultiplicity x₀+1) by ring] at h1
       rcases hs' with rfl | rfl
       · exact a8 h1 (eF fun t=>by simp[qg])
       · exact a8 (gl h1) (eF fun t=>by simp[qg])
      exact ⟨q4 _ (by assumption),q4⟩
    · by_cases qk:b=0
      · refine ⟨2*a.rootMultiplicity x₀,?_⟩
        have q4:∀ s':ℂ,s'=1 ∨ s' = -1 → a7 (fun t=>a.eval (x t)+s'*(b.eval (x t)*y t))
          (e*(2*a.rootMultiplicity x₀)):=by
         intro s' _;have h1:=cj qg q1 q3
         rw[show 2*e*a.rootMultiplicity x₀=e*(2*a.rootMultiplicity x₀) by ring] at h1
         exact a8 h1 (eF fun t=>by simp[qk])
        exact ⟨q4 _ (by assumption),q4⟩
      · let ka:=a.rootMultiplicity x₀;let kb:=b.rootMultiplicity x₀
        refine ⟨min (2*ka) (2*kb+1),?_⟩
        have q4:∀ s':ℂ,s'=1 ∨ s' = -1 → a7 (fun t=>a.eval (x t)+s'*(b.eval (x t)*y t))
          (e*min (2*ka) (2*kb+1)):=by
         intro s' hs';have hA:=cj qg q1 q3;rw[show 2*e*a.rootMultiplicity x₀=e*(2*ka) by ring] at hA
         have qw:=ap (cj qk q1 q3) hyord
         rw[show 2*e*b.rootMultiplicity x₀+e=e*(2*kb+1) by ring] at qw
         have hB:a7 (fun t=>s'*(b.eval (x t)*y t)) (e*(2*kb+1)):=by
          rcases hs' with rfl | rfl
          · simpa using qw
          · exact a8 (gl qw) (eF fun _=>by ring)
         by_cases hlt:2*ka < 2*kb+1
         · rw[min_eq_left hlt.le];exact bp hA hB (Nat.mul_lt_mul_of_pos_left hlt he)
         · have qn:2*kb+1 < 2*ka:=by omega
           rw[min_eq_right qn.le]
           exact a8 (bp hB hA (Nat.mul_lt_mul_of_pos_left qn he))
            (eF fun _=>aC0 _ _)
        exact ⟨q4 _ (by assumption),q4⟩
   obtain ⟨m,_,q4⟩:=qr 1 1 rfl (Or.inl rfl);have hp:=q4 1 (Or.inl rfl);have hm:=q4 (-1) (Or.inr rfl)
   have q9:=ap hp hm;have qf:=cj hN q1 q3
   have q5:a7 (fun t=>(a^2-b^2*g).eval (x t)) (e*m+e*m) :=a8 q9 (by
     filter_upwards [q7] with t ht
     simp only[eS,eW,eV,← ht];ring)
   have heq:=bt q5 qf
   have qs:m=(a^2-b^2*g).rootMultiplicity x₀:=by
    have:2*e*m=2*e*(a^2-b^2*g).rootMultiplicity x₀:=by linarith
    exact Nat.eq_of_mul_eq_mul_left (by positivity) this
   rw[← qs];simpa using hp
lemma b7 {x₀ y₀:ℂ} (q7:y₀^2=x₀^5+x₀) :
 ∃ x y:ℂ → ℂ,Tendsto x (nh) (nhds x₀) ∧ Tendsto y (nh) (nhds y₀) ∧
  (∀ᶠ t in nh,(y t)^2=(x t)^5+x t) ∧
  ((y₀ ≠ 0 ∧ a7 (fun t=>x t-x₀) 1) ∨ (y₀=0 ∧ a7 (fun t=>x t-x₀) (2*1) ∧ a7 y 1)):=by
 by_cases hy0:y₀=0
 · subst hy0
   have qe:fC.eval x₀=0:=by rw[ab];linear_combination -q7
   obtain ⟨q,hq⟩:=dR.mpr qe
   have qg:q.eval x₀ ≠ 0:=by
    intro h0;obtain ⟨r,hr⟩:=dR.mpr h0;have qf:(X-C x₀)^2 ∣ fC:=⟨r,by rw[hq,hr];ring⟩
    have hle:=(le_rootMultiplicity_iff bX).mpr qf;rw[bh (by linear_combination -q7)] at hle;omega
   obtain ⟨q8,qb⟩:=IsAlgClosed.exists_eq_mul_self (q.eval x₀)
   have q5:q8^2=q.eval x₀:=by rw[sq,← qb]
   have q4:q8 ≠ 0:=fun h=>qg (by rw[← q5,h];norm_num)
   let x:ℂ → ℂ:=fun t=>x₀+t^2
   have q1:Continuous x:=cK.add (continuous_pow 2)
   obtain ⟨u,q6,qh,qc⟩:=e5 q4
    (q.continuous.continuousAt.comp q1.continuousAt)
    (by simp[x,q5])
   let y:ℂ → ℂ:=fun t=>t*u t
   have q3:ContinuousAt y 0:=cJ.continuousAt.mul q6
   refine ⟨x,y,(by simpa [x] using (q1.continuousAt (x:=0)).mono_left nhdsWithin_le_nhds),
    (by simpa [y] using q3.mono_left nhdsWithin_le_nhds),
    ?_,Or.inr ⟨rfl,?_,?_⟩⟩
   · filter_upwards [qc.filter_mono nhdsWithin_le_nhds] with t ht
     have hf:(x t)^5+x t=(x t-x₀)*q.eval (x t):=by
      rw[← ab,hq];simp
     rw[hf];change (t*u t)^2=(x₀+t^2-x₀)*q.eval (x₀+t^2);rw[mW,ht];change t^2*q.eval (x₀+t^2)=_;ring
   · simpa [x] using bk fl 2
   · have qa:a7 u 0:=au.mpr
      ⟨q8,q4,by simpa [qh] using q6.mono_left nhdsWithin_le_nhds⟩
     simpa [y] using ap fl qa
 · let x:ℂ → ℂ:=fun t=>x₀+t
   have q1:Continuous x:=cK.add cJ
   obtain ⟨y,q3,q9,qd⟩:=e5 hy0
    ((fC.continuous.comp q1).continuousAt)
    (by simp[x,ab,q7])
   refine ⟨x,y,(by simpa [x] using (q1.continuousAt (x:=0)).mono_left nhdsWithin_le_nhds),
    (by simpa [q9] using q3.mono_left nhdsWithin_le_nhds),
    ?_,Or.inl ⟨hy0,by simpa [x] using fl⟩⟩
   filter_upwards [qd.filter_mono nhdsWithin_le_nhds] with t ht;simpa [ab] using ht
lemma aG {a b:Px} (hN:a^2-b^2*fC ≠ 0)
 {x₀ y₀:ℂ} (q1:y₀^2=x₀^5+x₀)
 {x y:ℂ → ℂ}
 (q4:Tendsto x (nh) (nhds x₀))
 (q6:Tendsto y (nh) (nhds y₀))
 (q5:∀ᶠ t in nh,(y t)^2=(x t)^5+x t)
 (q3:(y₀ ≠ 0 ∧ a7 (fun t=>x t-x₀) 1) ∨ (y₀=0 ∧ a7 (fun t=>x t-x₀) (2*1) ∧ a7 y 1)) :
 0 ≤ aK a b (al x₀ y₀ q1) ∧ a7 (fun t=>a.eval (x t)+b.eval (x t)*y t)
   (aK a b (al x₀ y₀ q1)).toNat:=by
 have h:=bA (a:=a) (b:=b) (g:=fC) hN
  (by rwa[ab])
  (fun hy0=>bh (by rw[← q1,hy0];norm_num))
  Nat.one_pos q4 q6
  (by filter_upwards [q5] with t ht;rwa[ab]) q3
 simpa [aK,polyOrd,al,a3] using h
lemma et {u₀:ℂ} (hu:u₀^3+4*u₀^2+2*u₀=0) :
 gE.rootMultiplicity u₀=1:=by
 refine le_antisymm ?_ ((rootMultiplicity_pos bQ).mpr (by rwa[IsRoot,cd]))
 by_contra hgt;push Not at hgt;rcases (le_rootMultiplicity_iff bQ).mp hgt with ⟨q,hq⟩
 have h1:(derivative gE).eval u₀=0:=by rw[hq];simp[sq,derivative_mul]
 have hd:derivative gE=C 3*X^2+C 8*X+C 2:=by
  unfold gE;simp[derivative_pow,map_ofNat];ring
 rw[hd] at h1
 have q1:3*u₀^2+8*u₀+2=0:=by simpa using h1
 rcases bW hu with rfl | rfl | rfl
 · norm_num at q1
 · have hs:s2=1:=by linear_combination -(1/4:ℂ)*(q1-3*bZ)
   have:=bZ;rw[hs] at this;norm_num at this
 · have hs:s2 = -1:=by linear_combination (1/4:ℂ)*(q1-3*bZ)
   have:=bZ;rw[hs] at this;norm_num at this
lemma cR {x₀:ℂ} (hx₀:x₀ ≠ 0):ContinuousAt aD x₀ :=((cK.mul ((cJ.sub cK).pow 2)).continuousAt).div
  continuousAt_id hx₀
lemma eT {x₀ y₀:ℂ} (hx₀:x₀ ≠ 0) :
 ContinuousAt (fun p:ℂ × ℂ => b4 p.1 p.2) (x₀,y₀) :=
 (((cK.mul continuous_snd).mul
  (continuous_fst.sub cK)).continuousAt).div
  ((continuous_fst.pow 2).continuousAt) (w0 2 hx₀)
lemma cL {A B:Px} (hN:A^2-B^2*gE ≠ 0)
 {u₀ v₀:ℂ} (hv₀:v₀^2=u₀^3+4*u₀^2+2*u₀)
 {u v:ℂ → ℂ} {e:ℕ} (he:0 < e)
 (q4:Tendsto u (nh) (nhds u₀))
 (q5:Tendsto v (nh) (nhds v₀))
 (q3:∀ᶠ t in nh,(v t)^2=(u t)^3+4*(u t)^2+2*u t)
 (q1:(v₀ ≠ 0 ∧ a7 (fun t=>u t-u₀) e) ∨ (v₀=0 ∧ a7 (fun t=>u t-u₀) (2*e) ∧ a7 v e)) :
 0 ≤ bb A B (aI u₀ v₀ hv₀) ∧ a7 (fun t=>A.eval (u t)+B.eval (u t)*v t)
   (e*(bb A B (aI u₀ v₀ hv₀)).toNat):=by
 have h:=bA (a:=A) (b:=B) (g:=gE) hN
  (by rwa[cd])
  (fun hv0=>et (by rw[← hv₀,hv0];norm_num))
  he q4 q5
  (by filter_upwards [q3] with t ht;rwa[cd]) q1
 simpa [bb,aI] using h
lemma g4 {A B:Px} (qb:A^2-B^2*gE ≠ 0)
 {x₀ y₀:ℂ} (q3:y₀^2=x₀^5+x₀) (hx₀:x₀ ≠ 0) (qa:x₀ = -I)
 {x y:ℂ → ℂ}
 (q1:Tendsto x (nh) (nhds x₀))
 (q6:Tendsto y (nh) (nhds y₀))
 (q7:∀ᶠ t in nh,(y t)^2=(x t)^5+x t)
 (q4:(y₀ ≠ 0 ∧ a7 (fun t=>x t-x₀) 1) ∨ (y₀=0 ∧ a7 (fun t=>x t-x₀) (2*1) ∧ a7 y 1)) :
 0 ≤ bb A B (aI (aD x₀) (b4 x₀ y₀) (ao q3 hx₀)) ∧
  a7 (fun t=>A.eval (aD (x t))+B.eval (aD (x t))*b4 (x t) (y t))
   (2*(bb A B (aI (aD x₀) (b4 x₀ y₀) (ao q3 hx₀))).toNat):=by
 have q5:∀ᶠ t in nh,x t ≠ 0 :=q1.eventually (oN.mem_nhds hx₀)
 have hy0:y₀ ≠ 0:=fun h0=>by
  have h1:(-I:ℂ)^5+(-I)=0:=by rw[← qa,← q3,h0];norm_num
  have h2:(-I:ℂ)^5+(-I) = -2*I:=by
   calc (-I:ℂ)^5 + -I = -I*((I^2)^2+1):=by ring
     _ = -2*I:=by rw[I_sq];ring
  rw[h2] at h1;exact m0 (by norm_num:(-2:ℂ) ≠ 0) cN h1
 have hv0:b4 x₀ y₀ ≠ 0:=by
  unfold b4
  refine d0 (m0 (m0 aQ hy0) ?_) (w0 2 hx₀)
  rw[qa];intro h;exact m0 (by norm_num:(-2:ℂ) ≠ 0) cN (by linear_combination h)
 have q9:a7 (fun t=>x t-x₀) 1:=(q4.resolve_right fun h=>hy0 h.1).2
 have q8:a7 (fun t=>aD (x t)-aD x₀) 2:=by
  have qe:a7 (fun t=>(x t-x₀)^2) (2*1):=bk q9 2
  have qd:a7 (fun t => -I/x t) 0:=au.mpr
   ⟨-I/x₀,d0 (g0.mpr cN) hx₀,tK.div q1 hx₀⟩
  have hm:=ap qe qd;simp only[mO,aZ] at hm
  refine a8 hm ?_
  filter_upwards [q5] with t hxt;rw[qa];unfold aD;have hI:(-I:ℂ) ≠ 0:=g0.mpr cN
  rw[div_sub_div _ _ hxt hI,mul_div_assoc',div_eq_div_iff hxt (m0 hxt hI)];ring
 have qf:Tendsto (fun t=>aD (x t)) (nh) (nhds (aD x₀)) :=(cR hx₀).tendsto.comp q1
 have qc:Tendsto (fun t=>b4 (x t) (y t)) (nh) (nhds (b4 x₀ y₀)) :=
  ((tK.mul q6).mul (q1.sub tK)).div (q1.pow 2) (w0 2 hx₀)
 exact cL (u:=fun t=>aD (x t)) (v:=fun t=>b4 (x t) (y t))
  qb (ao q3 hx₀) Nat.zero_lt_two qf qc
  (by filter_upwards [q7,q5] with t hc hxt;exact ao hc hxt)
  (Or.inl ⟨hv0,q8⟩)
lemma gf {A B:Px} (qd:A^2-B^2*gE ≠ 0)
 {x₀ y₀:ℂ} (q3:y₀^2=x₀^5+x₀) (hx₀:x₀ ≠ 0) (qb:x₀=I)
 {x y:ℂ → ℂ}
 (q1:Tendsto x (nh) (nhds x₀))
 (q4:Tendsto y (nh) (nhds y₀))
 (q9:∀ᶠ t in nh,(y t)^2=(x t)^5+x t)
 (q5:(y₀ ≠ 0 ∧ a7 (fun t=>x t-x₀) 1) ∨ (y₀=0 ∧ a7 (fun t=>x t-x₀) (2*1) ∧ a7 y 1)) :
 0 ≤ bb A B (aI (aD x₀) (b4 x₀ y₀) (ao q3 hx₀)) ∧
  a7 (fun t=>A.eval (aD (x t))+B.eval (aD (x t))*b4 (x t) (y t))
   (1*(bb A B (aI (aD x₀) (b4 x₀ y₀) (ao q3 hx₀))).toNat):=by
 have q7:∀ᶠ t in nh,x t ≠ 0 :=q1.eventually (oN.mem_nhds hx₀)
 have hy0:y₀ ≠ 0:=fun h0=>by
  have h1:(I:ℂ)^5+I=0:=by rw[← qb,← q3,h0];norm_num
  have h2:(I:ℂ)^5+I=2*I:=by
   calc (I:ℂ)^5+I=I*((I^2)^2+1):=by ring
     _=2*I:=by rw[I_sq];ring
  rw[h2] at h1;exact m0 (by norm_num:(2:ℂ) ≠ 0) cN h1
 have q6:a7 (fun t=>x t-x₀) 1:=(q5.resolve_right fun h=>hy0 h.1).2
 have hv0:b4 x₀ y₀=0:=by unfold b4;simp[qb]
 have qa:a7 (fun t=>aD (x t)-aD x₀) (2*1):=by
  have qc:a7 (fun t => -I/x t) 0:=au.mpr
   ⟨-I/x₀,d0 (g0.mpr cN) hx₀,tK.div q1 hx₀⟩
  have hm:=ap (bk q6 2) qc;simp only[aZ] at hm
  refine a8 hm ?_
  filter_upwards [q7] with t hxt
  rw[qb];unfold aD;simp only[sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
   zero_pow,mZ0,zero_div,sub_zero];ring
 have q8:a7 (fun t=>b4 (x t) (y t)) 1:=by
  have qc:a7 (fun t=>z8*y t/(x t)^2) 0:=au.mpr
   ⟨z8*y₀/x₀^2,d0 (m0 aQ hy0) (w0 2 hx₀),(tK.mul q4).div (q1.pow 2) (w0 2 hx₀)⟩
  have hm:=ap q6 qc;simp only[aZ] at hm
  exact a8 hm (eF fun t=>by unfold b4;rw[qb];ring)
 have qf:Tendsto (fun t=>aD (x t)) (nh) (nhds (aD x₀)) :=(cR hx₀).tendsto.comp q1
 have qe:Tendsto (fun t=>b4 (x t) (y t)) (nh) (nhds (b4 x₀ y₀)) :=
  ((tK.mul q4).mul (q1.sub tK)).div (q1.pow 2) (w0 2 hx₀)
 exact cL (u:=fun t=>aD (x t)) (v:=fun t=>b4 (x t) (y t))
  qd (ao q3 hx₀) Nat.one_pos qf qe
  (by filter_upwards [q9,q7] with t hc hxt;exact ao hc hxt)
  (Or.inr ⟨hv0,qa,q8⟩)
lemma f8 {A B:Px} (qb:A^2-B^2*gE ≠ 0)
 {x₀ y₀:ℂ} (q3:y₀^2=x₀^5+x₀) (hx₀:x₀ ≠ 0)
 {x y:ℂ → ℂ}
 (q1:Tendsto x (nh) (nhds x₀))
 (q5:Tendsto y (nh) (nhds y₀))
 (q6:∀ᶠ t in nh,(y t)^2=(x t)^5+x t)
 (q4:(y₀ ≠ 0 ∧ a7 (fun t=>x t-x₀) 1) ∨ (y₀=0 ∧ a7 (fun t=>x t-x₀) (2*1) ∧ a7 y 1)) :
 let e:ℕ:=if x₀ = -I then 2 else 1
 0 ≤ bb A B (a6 (al x₀ y₀ q3)) ∧ a7 (fun t=>A.eval (aD (x t))+B.eval (aD (x t))*b4 (x t) (y t))
   (e*(bb A B (a6 (al x₀ y₀ q3))).toNat):=by
 dsimp only;rw[av q3 hx₀]
 by_cases qh:x₀ = -I
 · rw[if_pos qh];exact g4 qb q3 hx₀ qh q1 q5 q6 q4
 simp only[qh,↓reduceIte]
 by_cases qi:x₀=I
 · exact gf qb q3 hx₀ qi q1 q5 q6 q4
 have qd:∀ᶠ t in nh,x t ≠ 0 :=q1.eventually (oN.mem_nhds hx₀)
 have q7:∀ᶠ t in nh,aD (x t)-aD x₀=(x t-x₀)*(-I*(x t*x₀+1)/(x t*x₀)):=by
  filter_upwards [qd] with t hxt;unfold aD
  rw[div_sub_div _ _ hxt hx₀,mul_div_assoc',div_eq_div_iff (m0 hxt hx₀) (m0 hxt hx₀)]
  linear_combination I*(x t-x₀)*(x t*x₀)*I_sq
 have qf:x₀*x₀+1 ≠ 0:=fun h0=>by
  rcases mZ.mp (show (x₀-I)*(x₀+I)=0 by
   linear_combination h0-I_sq) with h | h
  · exact qi (sZ.mp h)
  · exact qh (by linear_combination h)
 have qc:a7 (fun t => -I*(x t*x₀+1)/(x t*x₀)) 0 :=au.mpr ⟨-I*(x₀*x₀+1)/(x₀*x₀),
   d0 (m0 (g0.mpr cN) qf) (m0 hx₀ hx₀),
   (tK.mul ((q1.mul tK).add tK)).div
    (q1.mul tK) (m0 hx₀ hx₀)⟩
 have q9:Tendsto (fun t=>aD (x t)) (nh) (nhds (aD x₀)) :=(cR hx₀).tendsto.comp q1
 have qa:Tendsto (fun t=>b4 (x t) (y t)) (nh) (nhds (b4 x₀ y₀)) :=
  ((tK.mul q5).mul (q1.sub tK)).div (q1.pow 2) (w0 2 hx₀)
 have qg:∀ᶠ t in nh,(b4 (x t) (y t))^2=(aD (x t))^3+4*(aD (x t))^2+2*aD (x t):=by
  filter_upwards [q6,qd] with t hc hxt;exact ao hc hxt
 rcases q4 with ⟨hy0,q8⟩ | ⟨hy0,q8,hyord⟩
 · have hv0:b4 x₀ y₀ ≠ 0:=d0
    (m0 (m0 aQ hy0) (s0.mpr qi)) (w0 2 hx₀)
   have hm:=ap q8 qc;simp only[aZ] at hm
   exact cL qb (ao q3 hx₀) Nat.one_pos q9 qa qg
    (Or.inl ⟨hv0,a8 hm (by filter_upwards [q7] with t hd;exact hd.symm)⟩)
 · have hv0:b4 x₀ y₀=0:=by unfold b4;simp[hy0]
   have hm:=ap q8 qc;simp only[aZ] at hm
   have qe:a7 (fun t=>z8*(x t-I)/(x t)^2) 0 :=au.mpr ⟨z8*(x₀-I)/x₀^2,
     d0 (m0 aQ (s0.mpr qi)) (w0 2 hx₀),
     (tK.mul (q1.sub tK)).div
      (q1.pow 2) (w0 2 hx₀)⟩
   have qj:=ap hyord qe;simp only[aZ] at qj
   exact cL qb (ao q3 hx₀) Nat.one_pos q9 qa qg
    (Or.inr ⟨hv0,a8 hm (by filter_upwards [q7] with t hd;exact hd.symm),
     a8 qj (eF fun t=>by unfold b4;ring)⟩)
lemma eE {a b a' b' A B:Px} {d:ℕ}
 (hN:a^2-b^2*fC ≠ 0) (hN':a'^2-b'^2*fC ≠ 0)
 (qr:A^2-B^2*gE ≠ 0) (hd:4 ≤ d)
 (qp:∀ x:ℂ,x ≠ 0 → a'.eval x=x^d*a.eval (-x⁻¹) ∧ b'.eval x=I*x^(d-3)*b.eval (-x⁻¹))
 (qm:∀ (x y:ℂ),y^2=x^5+x → x ≠ 0 → (a.eval x+b.eval x*y)*(a'.eval x+b'.eval x*y) =
   x^d*(A.eval (aD x)+B.eval (aD x)*b4 x y))
 {x₀ y₀:ℂ} (q1:y₀^2=x₀^5+x₀) (hx₀:x₀ ≠ 0) :
 aK a b (al x₀ y₀ q1)+aK a b (bi (al x₀ y₀ q1)) =
  (if x₀ = -I then (2:ℤ) else 1)*bb A B (a6 (al x₀ y₀ q1)):=by
 obtain ⟨x,y,q3,q6,q5,q4⟩:=b7 q1;have q8:∀ᶠ t in nh,x t ≠ 0 :=q3.eventually (oN.mem_nhds hx₀)
 obtain ⟨qn,qi⟩:=aG hN q1 q3 q6 q5 q4;obtain ⟨qs,q9⟩:=aG hN' q1 q3 q6 q5 q4
 obtain ⟨ql,qk⟩:=f8 qr q1 hx₀ q3 q6 q5 q4
 have q7:bi (al x₀ y₀ q1) =al (-x₀⁻¹) (I*y₀/x₀^3) (bU q1 hx₀):=by
  simp[bi,al,hx₀]
 let xi:ℂ → ℂ:=fun t => -(x t)⁻¹
 let yi:ℂ → ℂ:=fun t=>I*y t/(x t)^3
 have qg:Tendsto xi (nh) (nhds (-x₀⁻¹)):=(q3.inv₀ hx₀).neg
 have qf:Tendsto yi (nh) (nhds (I*y₀/x₀^3)) :=(tK.mul q6).div (q3.pow 3) (w0 3 hx₀)
 have qd:∀ᶠ t in nh,(yi t)^2=(xi t)^5+xi t:=by
  filter_upwards [q5,q8] with t hc hxt;exact bU hc hxt
 have qa:a7 (fun t=>(x t*x₀)⁻¹) 0:=au.mpr
  ⟨(x₀*x₀)⁻¹,iN (m0 hx₀ hx₀),(q3.mul tK).inv₀ (m0 hx₀ hx₀)⟩
 have qc:(I*y₀/x₀^3 ≠ 0 ∧ a7 (fun t=>xi t-(-x₀⁻¹)) 1) ∨
  (I*y₀/x₀^3=0 ∧ a7 (fun t=>xi t-(-x₀⁻¹)) (2*1) ∧ a7 yi 1):=by
  rcases q4 with ⟨hy0,qe⟩ | ⟨hy0,qe,hyord⟩
  · left
    refine ⟨d0 (m0 cN hy0) (w0 3 hx₀),?_⟩
    refine a8 (by simpa using ap qe qa) ?_
    filter_upwards [q8] with t hxt;dsimp only[xi];field_simp[hxt,hx₀];ring
  · right
    refine ⟨by simp[hy0],?_,?_⟩
    · refine a8 (by simpa using ap qe qa) ?_
      filter_upwards [q8] with t hxt;dsimp only[xi];field_simp[hxt,hx₀];ring
    · have qy:a7 (fun t=>I/(x t)^3) 0:=au.mpr
       ⟨I/x₀^3,d0 cN (w0 3 hx₀),tK.div (q3.pow 3) (w0 3 hx₀)⟩
      exact a8 (by simpa using ap hyord qy)
       (eF fun t=>by dsimp only[yi];ring)
 obtain ⟨qw,qh⟩ :=aG hN (bU q1 hx₀) qg qf qd qc
 have qb:a7 (fun t=>(x t)^d) 0:=au.mpr
  ⟨x₀^d,w0 d hx₀,q3.pow d⟩
 have qj:(aK a' b' (al x₀ y₀ q1)).toNat =(aK a b (bi (al x₀ y₀ q1))).toNat:=by
  rw[q7]
  refine bt q9 (a8 (by simpa using ap qb qh) ?_)
  filter_upwards [q8] with t hxt;rcases qp (x t) hxt with ⟨qx,qz⟩;rw[qx,qz];dsimp only[xi,yi]
  have qq:(x t)^d=(x t)^(d-3)*(x t)^3:=by rw[← pD];congr 1;omega
  rw[qq];field_simp[hxt]
 have qt:=ap qi q9
 have qu:a7
  (fun t=>(a.eval (x t)+b.eval (x t)*y t)*(a'.eval (x t)+b'.eval (x t)*y t))
  ((if x₀ = -I then 2 else 1)*(bb A B (a6 (al x₀ y₀ q1))).toNat) :=
  a8 (by simpa using ap qb qk) (by
   filter_upwards [q5,q8] with t hc hxt;exact (qm (x t) (y t) hc hxt).symm)
 have qo:=bt qt qu;rw[qj] at qo
 have hz:((aK a b (al x₀ y₀ q1)).toNat:ℤ) +((aK a b (bi (al x₀ y₀ q1))).toNat:ℤ) =
  ((if x₀ = -I then (2:ℕ) else 1):ℤ) *((bb A B (a6 (al x₀ y₀ q1))).toNat:ℤ):=by exact_mod_cast qo
 rw[Int.toNat_of_nonneg qn,Int.toNat_of_nonneg (by rwa[q7]),Int.toNat_of_nonneg ql] at hz
 split_ifs at hz ⊢ <;> simpa using hz
lemma f9:a6 Rp=Bp:=by
 have:Rp ∈ a6 ⁻¹' {Bp}:=by rw[aO.1];simp
 exact this
lemma fa:a6 Rm=Bm:=by
 have:Rm ∈ a6 ⁻¹' {Bm}:=by rw[aO.2.1];simp
 exact this
lemma g5 {a b a' b' A B:Px} {d:ℕ}
 (hN:a^2-b^2*fC ≠ 0) (hN':a'^2-b'^2*fC ≠ 0)
 (qe:A^2-B^2*gE ≠ 0) (hd:4 ≤ d)
 (qd:∀ x:ℂ,x ≠ 0 → a'.eval x=x^d*a.eval (-x⁻¹) ∧ b'.eval x=I*x^(d-3)*b.eval (-x⁻¹))
 (q8:∀ (x y:ℂ),y^2=x^5+x → x ≠ 0 → (a.eval x+b.eval x*y)*(a'.eval x+b'.eval x*y) =
   x^d*(A.eval (aD x)+B.eval (aD x)*b4 x y))
 (D:a3.Point →₀ ℤ) (hD:∀ P,D P=aK a b P)
 (Q:a5.Point) (hQ:Q ≠ 0) :
 (D.support.filter (fun P=>a6 P=Q)).sum (fun P=>D P • a6 P) =bb A B Q • Q:=by
 have qf:∀ (P₁:a3.Point),P₁=Rp ∨ P₁=Rm → a6 ⁻¹' {Q} = {P₁} →
  (D.support.filter (fun P=>a6 P=Q)).sum (fun P=>D P • a6 P) =bb A B Q • Q:=by
  intro P₁ hR q9
  have q5:a6 P₁=Q:=by
   have:P₁ ∈ a6 ⁻¹' {Q}:=by rw[q9];simp
   simpa using this
  have q7:D.support.filter (fun P=>a6 P=Q) ⊆ {P₁}:=fun P hP=>by
   simp only[fF] at hP;have:P ∈ a6 ⁻¹' {Q}:=hP.2;rw[q9] at this;simpa using this
  rw[Finset.sum_subset q7 (fun P hPs hP=>by
   have hne0:P ∉ D.support:=fun hm =>
    hP (fF.mpr ⟨hm,by rw[fS.mp hPs,q5]⟩)
   rw[Finsupp.notMem_support_iff.mp hne0,zero_zsmul]),
   fQ,hD,q5]
  have hnf:aK a b P₁+aK a b (bi P₁)=2*bb A B (a6 P₁):=by
   rcases hR with rfl | rfl
   · simpa [Rp] using eE hN hN' qe hd qd q8 g3
      (g0.mpr cN)
   · simpa [Rm] using eE hN hN' qe hd qd q8
      (by linear_combination g3) (g0.mpr cN)
  have hfix:bi P₁=P₁:=by
   have:bi P₁ ∈ a6 ⁻¹' {Q}:=by simp[bV,q5]
   rw[q9] at this;simpa using this
  rw[hfix,q5] at hnf
  have:aK a b P₁=bb A B Q:=by omega
  rw[this]
 obtain ⟨P₁,P₂,q9⟩:=b3 Q;rcases q9 with ⟨rfl,q4⟩ | ⟨hne,hpair⟩
 · have qa:P₁ ∈ a6 ⁻¹' {Q}:=by rw[q4];simp
   have q5:a6 P₁=Q:=qa;rcases P₁ with ⟨x₀,y₀,q6⟩ | ⟨v,hv⟩
   · have q1:y₀^2=x₀^5+x₀:=by simpa [a3,ab] using q6
     have hx₀:x₀ ≠ 0:=fun h0=>hQ (by rw[← q5];subst h0;have:y₀=0:=q0.mp (by simpa using
                                     q1);subst this;exact bK)
     have hfix:bi (al x₀ y₀ q1)=al x₀ y₀ q1:=by
      have:bi (al x₀ y₀ q1) ∈ a6 ⁻¹' {Q}:=by
       simp[bV];exact q5
      rw[q4] at this;exact this
     simp only[bi,al,hx₀,↓reduceDIte,Genus2Curve.Point.affine.injEq] at hfix
     have qi:x₀ = -I:=by
      have hx2:x₀^2 = -1:=by have h1:=hfix.1;field_simp[hx₀] at h1;linear_combination -h1
      have:(x₀-I)*(x₀+I)=0:=by
       linear_combination hx2-I_sq
      rcases mZ.mp this with h | h
      · exfalso;have qj:=sZ.mp h;subst qj
        have qg:y₀^2=2*I:=by
         rw[q1]
         calc (I:ℂ)^5+I=I*((I^2)^2+1):=by ring
           _=2*I:=by rw[I_sq];ring
        have hy0:y₀ ≠ 0:=fun h0=>by
         rw[h0] at qg;exact cN (by linear_combination -qg/2)
        have h3:(I:ℂ)^3 = -I:=by
         calc I^3=I^2*I:=by ring
           _ = -I:=by rw[I_sq];ring
        have h2:=hfix.2;rw[h3,dI (g0.mpr cN)] at h2;exact hy0 (mL cN (by linear_combination h2/2))
      · linear_combination h
     subst qi;have qb:y₀^2=(1-I)^2:=q1.trans g3.symm;rcases qE.mp qb with rfl | rfl
     · exact qf Rp (Or.inl rfl) q4
     · exact qf Rm (Or.inr rfl) q4
   · exfalso;rw[ac v hv] at q5;exact hQ q5.symm
 · have q3:a6 P₁=Q:=by
    have:P₁ ∈ a6 ⁻¹' {Q}:=by rw[hpair];simp
    simpa using this
   have qc:a6 P₂=Q:=by
    have:P₂ ∈ a6 ⁻¹' {Q}:=by rw[hpair];simp
    simpa using this
   rcases P₁ with ⟨x₀,y₀,q6⟩ | ⟨v,hv⟩
   · have q1:y₀^2=x₀^5+x₀:=by simpa [a3,ab] using q6
     have hx₀:x₀ ≠ 0:=fun h0=>hQ (by rw[← q3];subst h0;have:y₀=0:=q0.mp (by simpa using
                                     q1);subst this;exact bK)
     have qi:x₀ ≠ -I:=fun h0=>by
      subst h0;have qb:y₀^2=(1-I)^2:=q1.trans g3.symm;rcases qE.mp qb with rfl | rfl
      · have qm:Q=Bp:=by rw[← q3];exact f9
        change a6 ⁻¹' {Q} = _ at hpair;rw[qm,aO.1] at hpair
        have:P₂ ∈ ({Rp} : Set a3.Point):=hpair ▸ Set.mem_insert_of_mem _ (Set.mem_singleton P₂)
        exact hne (by simpa [Rp,al] using this.symm)
      · have qn:Q=Bm:=by rw[← q3];exact fa
        change a6 ⁻¹' {Q} = _ at hpair;rw[qn,aO.2.1] at hpair
        have:P₂ ∈ ({Rm} : Set a3.Point):=hpair ▸ Set.mem_insert_of_mem _ (Set.mem_singleton P₂)
        exact hne (by simpa [Rm,al] using this.symm)
     have qh:bi (al x₀ y₀ q1)=P₂:=by
      have ql:bi (al x₀ y₀ q1) ∈ a6 ⁻¹' {Q}:=by
       simp[bV];exact q3
      rw[hpair] at ql;rcases ql with h1 | h2
      · exfalso;simp only[bi,al,hx₀,↓reduceDIte,Genus2Curve.Point.affine.injEq] at h1
        have hx2:x₀^2 = -1:=by have qk:=h1.1;field_simp[hx₀] at qk;linear_combination -qk
        have:(x₀-I)*(x₀+I)=0:=by
         linear_combination hx2-I_sq
        rcases mZ.mp this with h | h
        · have qj:=sZ.mp h;subst qj
          have qg:y₀^2=2*I:=by
           rw[q1]
           calc (I:ℂ)^5+I=I*((I^2)^2+1):=by ring
             _=2*I:=by rw[I_sq];ring
          have h3:(I:ℂ)^3 = -I:=by
           calc I^3=I^2*I:=by ring
             _ = -I:=by rw[I_sq];ring
          have h2:=h1.2;rw[h3,dI (g0.mpr cN)] at h2
          have hy0:y₀=0:=mL cN (by linear_combination h2/2)
          rw[hy0] at qg;exact cN (by linear_combination -qg/2)
        · exact qi (by linear_combination h)
      · exact h2
     classical
     have q7:D.support.filter (fun P=>a6 P=Q) ⊆ {al x₀ y₀ q1,P₂}:=by
      intro P hP;simp only[fF] at hP;have:P ∈ a6 ⁻¹' {Q}:=hP.2
      rw[hpair] at this;simpa [al] using this
     classical
     rw[Finset.sum_subset q7 (fun P hP hnf=>by
      have h0:D P=0:=by
       by_contra hd;apply hnf;refine fF.mpr ⟨fK.mpr hd,?_⟩
       rcases fI.mp hP with rfl | h2
       · exact q3
       · rw[fS.mp h2];exact qc
      rw[h0,zero_zsmul])]
     rw[Finset.sum_pair (by exact hne),hD,hD,show a6 (al x₀ y₀ q1)=Q from q3,qc,← add_zsmul]
     have hnf:=eE hN hN' qe hd qd q8 q1 hx₀;simp only[qi,↓reduceIte,oM,qh] at hnf
     rw[hnf,show a6 (al x₀ y₀ q1)=Q from q3]
   · exfalso;rw[ac v hv] at q3;exact hQ q3.symm
lemma dT {a b:Px} {D:a3.Point →₀ ℤ}
 (hD:a3.IsPolyDiv a b D) :
 D.sum (fun P n=>n • a6 P)=0:=by
 classical
 rcases hD with ⟨hN,hDeq⟩;obtain ⟨d,a',b',A,B,_,qg,q5,hN',qb,q9⟩:=fH a b hN
 let U:Finset ℂ:=(A^2-B^2*gE).roots.toFinset ∪
  (D.support.image a6).biUnion (fun Q =>
   match Q with
   | 0 => ∅
   | .some u _ _ => {u})
 have q3:∀ u₀,(A^2-B^2*gE).eval u₀=0 → u₀ ∈ U:=fun u₀ hu =>
  fL _ (by simp[rP q5,IsRoot,hu])
 let q1:Finset a5.Point:=U.biUnion fun u₀ =>
  let v₀:=(ae u₀).choose;let hv:=(ae u₀).choose_spec
  if hv0:v₀=0 then {aI u₀ 0 (by rw[← hv0];exact hv)}
  else {aI u₀ v₀ hv,aI u₀ (-v₀) (by rw[nQ];exact hv)}
 have qc:(0:a5.Point) ∉ q1:=by
  simp only[q1,fU0,not_exists,not_and]
  intro u₀ _;split_ifs <;> simp[aI]
 have q4:D.sum (fun P n=>n • a6 P) =q1.sum (fun Q=>bb A B Q • Q):=by
  change D.support.sum (fun P=>D P • a6 P)=_
  have q7:D.support.sum (fun P=>D P • a6 P) =
   (D.support.filter (fun P=>a6 P ≠ 0)).sum (fun P=>D P • a6 P):=by
   symm
   refine Finset.sum_subset (Finset.filter_subset _ _) (fun P hP hnf => ?_)
   simp only[fF,hP,true_and,not_not] at hnf;rw[hnf,zsmul_zero]
  rw[q7]
  have q8:∀ P ∈ D.support.filter (fun P=>a6 P ≠ 0),a6 P ∈ q1:=by
   intro P hP;simp only[fF] at hP;rcases hQ:a6 P with _ | @⟨u₀,v₁,h₁⟩
   · exact absurd hQ hP.2
   have qe:u₀ ∈ U:=fU _ (fU0.mpr
    ⟨.some u₀ v₁ h₁,fE.mpr ⟨P,hP.1,hQ⟩,by simp⟩)
   simp only[q1,fU0]
   refine ⟨u₀,qe,?_⟩
   set v₀:=(ae u₀).choose;have hv:v₀^2=u₀^3+4*u₀^2+2*u₀:=(ae u₀).choose_spec
   have hv₁:=(ai u₀ v₁).mp h₁;split_ifs with hv0
   · have:v₁=0:=(wZ (by norm_num:2 ≠ 0)).mp
      (by linear_combination hv₁-hv+v₀*hv0)
     subst this;exact Finset.mem_singleton_self _
   · rcases qE.mp (hv₁.trans hv.symm) with rfl | rfl
     · exact Finset.mem_insert_self _ _
     · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  rw[← Finset.sum_fiberwise_of_maps_to q8]
  refine fG rfl fun Q hQ => ?_
  have hQne:Q ≠ 0:=fun h0=>qc (h0 ▸ hQ)
  have qa:(D.support.filter (fun P=>a6 P ≠ 0)).filter (fun P=>a6 P=Q) =
   D.support.filter (fun P=>a6 P=Q):=by
   ext P;simp only[fF];constructor
   · rintro ⟨⟨h1,_⟩,h3⟩;exact ⟨h1,h3⟩
   · rintro ⟨h1,h2⟩;exact ⟨⟨h1,h2 ▸ hQne⟩,h2⟩
  rw[qa];exact g5 hN hN' q5 (by omega) qb q9 D hDeq Q hQne
 have q6:q1.sum (fun Q=>bb A B Q • Q)=cw A B:=by
  rw[ci q5 U q3];simp only[q1];rw[Finset.sum_biUnion]
  · refine fG rfl fun u₀ _ => ?_
    split_ifs with hv0
    · simp
    · rw[Finset.sum_pair];intro heq;exact hv0 (by linear_combination (cr heq).2/2)
  · intro u₁ _ u₂ _ hne S hS₁ hS₂ Q hQ;have h1:=hS₁ hQ;have h2:=hS₂ hQ
    have hu:∀ u (h:Q ∈ (let v₀:=(ae u).choose
     let hv:=(ae u).choose_spec
     if hv0:v₀=0 then {aI u 0 (by rw[← hv0];exact hv)}
     else {aI u v₀ hv,aI u (-v₀) (by rw[nQ];exact hv)})),
     ∃ v hv,Q=aI u v hv:=fun u h=>by
     dsimp only at h;split_ifs at h
     · exact ⟨_,_,fS.mp h⟩
     · rcases fI.mp h with rfl | h
       · exact ⟨_,_,rfl⟩
       · exact ⟨_,_,fS.mp h⟩
    rcases hu u₁ h1 with ⟨_,_,qd⟩;rcases hu u₂ h2 with ⟨_,_,qf⟩
    exact (hne (cr (qd.symm.trans qf)).1).elim
 rw[q4,q6,gG A B q5]
lemma dJ (a b:Px) (hN:a^2-b^2*fC ≠ 0) (P:a3.Point) :
 let aσ:=a.comp (C I*X);let bσ:=C z8*b.comp (C I*X)
 aσ ^ 2-bσ ^ 2*fC ≠ 0 ∧ aK a b (a4 P)=aK aσ bσ P:=by
 set aσ:=a.comp (C I*X);set bσ:=C z8*b.comp (C I*X)
 have q6:fC.comp (C I*X)=C I*fC:=by
  unfold fC;simp only[add_comp,pow_comp,X_comp,mW,← map_pow]
  have qn:(I:ℂ)^5=I:=by
   calc I^5=(I^2)^2*I:=by ring
     _=I:=by rw[I_sq];ring
  rw[qn];ring
 have q3:aσ ^ 2-bσ ^ 2*fC=(a^2-b^2*fC).comp (C I*X):=by
  dsimp only[aσ,bσ];simp only[sub_comp,pow_comp,mul_comp,q6];rw[mW,← map_pow,eo];ring
 have qa:(C I*X).natDegree=1:=by
  have:C I*X=C I*X^1:=by simp
  compute_degree!
 have hNσ : aσ ^ 2-bσ ^ 2*fC ≠ 0:=by
  rw[q3];intro h0;apply hN
  have:a^2-b^2*fC =((a^2-b^2*fC).comp (C I*X)).comp (C (-I)*X):=by
   rw[comp_assoc]
   have:(C I*X).comp (C (-I)*X)=X:=by
    simp only[mul_comp,C_comp,X_comp,← mA0,← map_mul]
    have:I * -I=(1:ℂ):=by
     rw[mul_neg,← sq,I_sq];norm_num
    rw[this,C_1,oM]
   rw[this,comp_X]
  rw[this,h0];simp
 refine ⟨hNσ,?_⟩
 rcases P with ⟨x₀,y₀,qf⟩ | ⟨v,hv⟩
 · have q1:y₀^2=x₀^5+x₀:=by simpa [a3,ab] using qf
   obtain ⟨x,y,q8,qc,q7,q4⟩:=b7 q1;obtain ⟨qj,qg⟩:=aG hNσ q1 q8 qc q7 q4
   let xs:ℂ → ℂ:=fun t=>I*x t
   let ys:ℂ → ℂ:=fun t=>z8*y t
   have qe:Tendsto xs (nh) (nhds (I*x₀)) :=tK.mul q8
   have qd:Tendsto ys (nh) (nhds (z8*y₀)) :=tK.mul qc
   have qb:∀ᶠ t in nh,(ys t)^2=(xs t)^5+xs t:=by
    filter_upwards [q7] with t hc;exact be hc
   have qm:a7 (fun _:ℂ => I) 0 :=au.mpr ⟨I,cN,tK⟩
   have qo:a7 (fun _:ℂ => z8) 0 :=au.mpr ⟨z8,aQ,tK⟩
   have q5:(z8*y₀ ≠ 0 ∧ a7 (fun t=>xs t-I*x₀) 1) ∨
    (z8*y₀=0 ∧ a7 (fun t=>xs t-I*x₀) (2*1) ∧ a7 ys 1):=by
    rcases q4 with ⟨hy0,q9⟩ | ⟨hy0,q9,hyord⟩
    · exact Or.inl ⟨m0 aQ hy0,a8 (by simpa using ap qm q9)
        (eF fun _=>by dsimp only[xs];ring)⟩
    · exact Or.inr ⟨by simp[hy0],a8 (by simpa using ap qm q9)
                        (eF fun _=>by dsimp only[xs];ring),
                       a8 (by simpa using ap qo hyord)
                        (eF fun _=>rfl)⟩
   obtain ⟨qk,qi⟩:=aG hN (be q1)
    qe qd qb q5
   have qh:∀ t,a.eval (xs t)+b.eval (xs t)*ys t =aσ.eval (x t)+bσ.eval (x t)*y t:=fun t=>by
    simp[aσ,bσ,xs,ys,eval_comp];ring
   have ql:=bt qi (a8 qg
    (eF fun t=>(qh t).symm))
   have hz:((aK a b (al (I*x₀) (z8*y₀) (be q1))).toNat:ℤ) =
    ((aK aσ bσ (al x₀ y₀ q1)).toNat:ℤ):=by exact_mod_cast ql
   rw[Int.toNat_of_nonneg qk,Int.toNat_of_nonneg qj] at hz;exact hz
 · rw[ac v hv];change aK a b aa=aK aσ bσ aa;simp only[aK,aa,polyOrd,↓reduceIte,a3]
   rw[q3,natDegree_comp,qa,mO]
lemma fb {a b:Px} {D:a3.Point →₀ ℤ}
 (hD:a3.IsPolyDiv a b D) :
 D.sum (fun P n=>n • am P)=0:=by
 let e:Perm a3.Point:=aj*aj
 have he:∀ P,e P=a4 (a4 P):=fun _=>rfl
 let D':a3.Point →₀ ℤ:=D.mapDomain e;rcases hD with ⟨hN,hDeq⟩;obtain ⟨qa,h1⟩:=dJ a b hN aa
 set a₁:=a.comp (C I*X);set b₁:=C z8*b.comp (C I*X)
 have q5:∀ (p q:Px),p^2-q^2*fC ≠ 0 → ∃ p' q':Px,p'^2-q'^2*fC ≠ 0 ∧
   ∀ P,aK p q (a4 P)=aK p' q' P:=fun p q hpq =>
  ⟨_,_,(dJ p q hpq aa).1,fun P=>(dJ p q hpq P).2⟩
 have q8:∀ k:ℕ,∃ p' q':Px,p'^2-q'^2*fC ≠ 0 ∧ ∀ P,aK a b (a4^[k] P)=aK p' q' P:=by
  intro k;induction k with
  | zero=>exact ⟨a,b,hN,fun _=>rfl⟩
  | succ k ih =>
   rcases ih with ⟨p,q,hpq,hP⟩;rcases q5 p q hpq with ⟨p',q',q9,qc⟩
   exact ⟨p',q',q9,fun P=>by rw[Function.iterate_succ_apply,hP,qc]⟩
 obtain ⟨a',b',hN',q7⟩:=q8 6
 have q3:a3.IsPolyDiv a' b' D':=by
  refine ⟨hN',fun P => ?_⟩
  have q4:D' (e (e.symm P))=D (e.symm P):=Finsupp.mapDomain_apply e.injective D (e.symm P)
  rw[eY] at q4;have q6:=hDeq (e.symm P);rw[q4,q6]
  have qb:e.symm P=a4^[6] P:=by
   change a4^[7] (a4^[7] P)=a4^[6] P
   rw[← Function.iterate_add_apply,show (7:ℕ)+7=6+8 by norm_num,Function.iterate_add_apply,cF]
  rw[qb];exact q7 P
 have q1:=dT q3
 unfold D' at q1;rw[Finsupp.sum_mapDomain_index (fun _=>zero_zsmul _) (fun _ _ _=>add_zsmul _ _ _)]
   at q1
 exact q1
lemma gs (φ : a3.Point → a5.Point)
 (q1:∀ {a b:Px} {D:a3.Point →₀ ℤ},a3.IsPolyDiv a b D → D.sum (fun P n=>n • φ P)=0) :
 ∀ D ∈ a3.principalSubgroup,D.sum (fun P n=>n • φ P)=0:=by
 let L:(a3.Point →₀ ℤ) →+ a5.Point :=Finsupp.liftAddHom (fun P:a3.Point =>
   { toFun:=fun n:ℤ => n • φ P
     map_zero':=zero_zsmul (φ P)
     map_add':=fun m n=>add_zsmul (φ P) m n })
 intro D hD;change L D=0
 refine AddSubgroup.closure_induction (p:=fun D _=>L D=0) ?_ (map_zero L)
  (fun _ _ _ _ hx hy=>by rw[map_add,hx,hy,aZ])
  (fun _ _ hx=>by rw[map_neg,hx,gZ]) hD
 rintro D ⟨a,b,hab⟩;exact q1 hab
noncomputable def gn (φ : a3.Point → a5.Point)
 (hpoly:∀ {a b:Px} {D:a3.Point →₀ ℤ},a3.IsPolyDiv a b D → D.sum (fun P n=>n • φ P)=0) :
 a3.Jacobian →+ a5.Point :=
 QuotientAddGroup.lift (a3.principalSubgroup.comap a3.degZeroSubgroup.subtype)
  ((Finsupp.liftAddHom (fun P:a3.Point =>
   { toFun:=fun n:ℤ => n • φ P
     map_zero':=zero_zsmul (φ P)
     map_add':=fun m n=>add_zsmul (φ P) m n })).comp
   a3.degZeroSubgroup.subtype)
  (fun D hD=>gs φ hpoly D.1 hD)
noncomputable def cU:a3.Jacobian →+ a5.Point :=gn a6 dT
noncomputable def cS:a3.Jacobian →+ a5.Point :=gn am fb
lemma eH:IsPushforward a3 a5 a6 cU:=fun _=>rfl
lemma eI:IsPushforward a3 a5 am cS:=fun _=>rfl
lemma bD:Continuous a4:=by
 refine cO a3.chartAffine a3.chartInf
  a3.chartAffine a3.chartInf a4 (fun P => ?_)
 rcases P with ⟨x₀,y₀,qa⟩ | ⟨v₀,hv₀⟩
 · constructor
   · intro q hq V hV hqV;change some (I*x₀,z8*y₀)=some q at hq;rw[Option.some.injEq] at hq;cases hq
     left
     let F:ℂ × ℂ → ℂ × ℂ:=fun p=>(I*p.1,z8*p.2)
     have hF:ContinuousAt F (x₀,y₀):=by dsimp only[F];fun_prop
     obtain ⟨W,hW,q6,q9⟩:=bF hF hV hqV
     refine ⟨W,hW,⟨(x₀,y₀),q6,rfl⟩,?_⟩
     rintro Q ⟨⟨x,y⟩,hxy,hQ⟩;rcases Q with ⟨x',y',h'⟩ | ⟨v,hv⟩
     · simp only[chartAffine,Option.some.injEq,pI] at hQ
       rcases hQ with ⟨rfl,rfl⟩;exact ⟨F (x,y),q9 _ hxy,rfl⟩
     · cases hQ
   · intro q hq V hV hqV;simp only[a4,chartInf] at hq
     by_cases hx₀:x₀=0
     · subst hx₀;change (if (I*0:ℂ)=0 then none else _)=some q at hq;simp at hq
     have q5:I*x₀ ≠ 0:=m0 cN hx₀;change (if I*x₀=0 then none else some _)=some q at hq
     rw[if_neg q5,Option.some.injEq] at hq;cases hq;left
     let F:ℂ × ℂ → ℂ × ℂ:=fun p=>((I*p.1)⁻¹,z8*p.2/(I*p.1)^3)
     have qc:(I*x₀)^3 ≠ 0:=w0 3 q5
     have hF:ContinuousAt F (x₀,y₀):=by dsimp only[F];fun_prop (disch:=assumption)
     obtain ⟨q7,q4,q3,q1⟩:=bF hF hV hqV;let W:=q7 ∩ {p:ℂ × ℂ | p.1 ≠ 0}
     refine ⟨W,q4.inter (oN.preimage continuous_fst),⟨(x₀,y₀),⟨q3,hx₀⟩,rfl⟩,?_⟩
     rintro Q ⟨⟨x,y⟩,⟨hxy,hx⟩,hQ⟩;rcases Q with ⟨x',y',h'⟩ | ⟨v,hv⟩
     · simp only[chartAffine,Option.some.injEq,pI] at hQ;rcases hQ with ⟨rfl,rfl⟩
       have q8:I*x ≠ 0:=m0 cN hx
       refine ⟨F (x,y),q1 _ hxy,?_⟩
       symm;change (if I*x=0 then none else some _)=some (F (x,y));rw[if_neg q8]
     · cases hQ
 · rw[ac v₀ hv₀]
   refine ⟨(fun q hq=>by cases hq),?_⟩
   intro q hq V hV hqV;simp only[a4,aa,chartInf,Option.some.injEq] at hq;subst hq;right
   let F:ℂ × ℂ → ℂ × ℂ:=fun p=>(-I*p.1,I*z8*p.2)
   have hF:ContinuousAt F (0,0):=by dsimp only[F];fun_prop
   obtain ⟨W,hW,q6,q9⟩:=bF hF hV (by simpa [F] using hqV)
   refine ⟨W,hW,⟨(0,0),q6,rfl⟩,?_⟩
   rintro Q ⟨⟨u,s⟩,hus,hQ⟩;rcases Q with ⟨x,y,h'⟩ | ⟨v,hv⟩
   · simp only[chartInf] at hQ
     by_cases hx:x=0
     · simp[hx] at hQ
     simp only[hx,↓reduceIte,Option.some.injEq,pI] at hQ;have q5:I*x ≠ 0:=m0 cN hx
     refine ⟨F (u,s),q9 _ hus,?_⟩
     symm;change (if I*x=0 then none else some _)=some (F (u,s))
     rw[if_neg q5,Option.some.injEq,pI];dsimp only[F];rw[hQ.1,hQ.2];constructor
     · field_simp[hx,cN];linear_combination I_sq
     · have qb:(I:ℂ)^3 = -I:=by
        calc I^3=I^2*I:=by ring
          _ = -I:=by rw[I_sq];ring
       rw[mW,qb];field_simp[hx,cN];linear_combination -y*z8*I_sq
   · rw[ac v hv] at hQ ⊢;exact ⟨(0,0),hqV,rfl⟩
lemma dD {z:ℂ} (hz : ‖z‖ < 1/2):z^4+1 ≠ 0:=fun h0=>by
 have h1 : ‖z‖ ^ 4=1:=by
  rw[← norm_pow,show z^4 = -1 by linear_combination h0];norm_num
 have h2 : ‖z‖ ^ 2 < 1/4:=by nlinarith[nN z]
 nlinarith[sq_nonneg (‖z‖ ^ 2)]
def iy (P:a3.Point):Prop :=(∀ q,ellipticChartAffine a5 (a6 P)=some q → ∀ V,IsOpen V → q ∈ V →
  (∃ W,IsOpen W ∧ P ∈ a3.chartAffine ⁻¹' (some '' W) ∧
   a3.chartAffine ⁻¹' (some '' W) ⊆ a6 ⁻¹' (ellipticChartAffine a5 ⁻¹' (some '' V))) ∨
  (∃ W,IsOpen W ∧ P ∈ a3.chartInf ⁻¹' (some '' W) ∧
   a3.chartInf ⁻¹' (some '' W) ⊆ a6 ⁻¹' (ellipticChartAffine a5 ⁻¹' (some '' V)))) ∧
 (∀ q,ellipticChartInf a5 (a6 P)=some q → ∀ V,IsOpen V → q ∈ V →
  (∃ W,IsOpen W ∧ P ∈ a3.chartAffine ⁻¹' (some '' W) ∧
   a3.chartAffine ⁻¹' (some '' W) ⊆ a6 ⁻¹' (ellipticChartInf a5 ⁻¹' (some '' V))) ∨
  (∃ W,IsOpen W ∧ P ∈ a3.chartInf ⁻¹' (some '' W) ∧
   a3.chartInf ⁻¹' (some '' W) ⊆ a6 ⁻¹' (ellipticChartInf a5 ⁻¹' (some '' V))))
lemma gM (q1:(0:ℂ)^2=a3.f.eval 0) :
 iy (.affine 0 0 q1):=by
 refine ⟨fun q hq=>by simp[a6,ellipticChartAffine] at hq,fun q hq V hV hqV => ?_⟩
 have h0:a6 (.affine 0 0 q1)=0:=by simp[a6]
 rw[h0] at hq;change some ((0:ℂ),(0:ℂ))=some q at hq;rw[Option.some.injEq] at hq;cases hq;left
 let G:ℂ × ℂ → ℂ × ℂ:=fun p =>
  (-I*z8⁻¹ * p.2*(p.1-I)/(p.1^4+1),z8⁻¹ * p.1*p.2/((p.1-I)*(p.1^4+1)))
 have qa:((0:ℂ)^4+1) ≠ 0:=by norm_num
 have qc:((0:ℂ)-I)*((0:ℂ)^4+1) ≠ 0 :=m0 (s0.mpr (Ne.symm cN)) qa
 have hG:ContinuousAt G (0,0):=by dsimp only[G];fun_prop (disch:=assumption)
 obtain ⟨q6,q5,q4,q3⟩:=bF hG hV (by simpa [G] using hqV)
 refine ⟨q6 ∩ Metric.ball (0,0) (1/2),q5.inter Metric.isOpen_ball,⟨(0,0),⟨q4,by simp⟩,rfl⟩,?_⟩
 rintro Q ⟨⟨x,y⟩,⟨hxy,hball⟩,hQ⟩;rcases Q with ⟨x',y',h'⟩ | ⟨v,hv⟩
 · simp only[chartAffine,Option.some.injEq,pI] at hQ;rcases hQ with ⟨rfl,rfl⟩
   have heq:y^2=x^5+x:=by simpa [a3,ab] using h'
   by_cases hx:x=0
   · subst hx;exact ⟨(0,0),hqV,by simp[a6,ellipticChartInf]⟩
   have hxn : ‖x‖ < 1/2:=by
    have hd:dist (x,y) (0,0) < 1/2:=hball;rw[Prod.dist_eq,max_lt_iff] at hd;simpa using hd.1
   have q7:x-I ≠ 0:=fun h0=>by
    rw[sZ.mp h0,Complex.norm_I] at hxn;linarith
   have q8:x^4+1 ≠ 0:=dD hxn
   have hy:y ≠ 0:=fun h0=>m0 hx q8 (by linear_combination -heq+y*h0)
   have qb:b4 x y ≠ 0 :=d0 (m0 (m0 aQ hy) q7) (w0 2 hx)
   refine ⟨G (x,y),q3 _ hxy,?_⟩
   symm;change ellipticChartInf a5 (a6 (al x y heq))=some (G (x,y));rw[av heq hx]
   simp only[aI,ellipticChartInf,qb,↓reduceIte,Option.some.injEq,G,pI];have q9:=aQ
   exact ⟨by unfold aD b4;field_simp[hx,hy,q7,q8,q9]
             linear_combination heq,
             by unfold b4;field_simp[hx,hy,q7,q8,q9];linear_combination -heq⟩
 · cases hQ
lemma eg {x y:ℂ} (h:y^2=a3.f.eval x):y^2=x^5+x:=by
 simpa [a3,ab] using h
lemma gu {x₀ y₀:ℂ} (q1:y₀^2=a3.f.eval x₀) (hx₀:x₀ ≠ 0) :
 ∀ q,ellipticChartAffine a5 (a6 (.affine x₀ y₀ q1))=some q → ∀ V,IsOpen V → q ∈ V →
   (∃ W,IsOpen W ∧ .affine x₀ y₀ q1 ∈ a3.chartAffine ⁻¹' (some '' W) ∧
    a3.chartAffine ⁻¹' (some '' W) ⊆
     a6 ⁻¹' (ellipticChartAffine a5 ⁻¹' (some '' V))) ∨
   (∃ W,IsOpen W ∧ .affine x₀ y₀ q1 ∈ a3.chartInf ⁻¹' (some '' W) ∧ a3.chartInf ⁻¹' (some '' W) ⊆
     a6 ⁻¹' (ellipticChartAffine a5 ⁻¹' (some '' V))):=by
 have q3:=eg q1
 have hD:ContinuousAt (fun p:ℂ × ℂ => (aD p.1,b4 p.1 p.2)) (x₀,y₀) :=
  (ContinuousAt.comp (cR hx₀) continuous_fst.continuousAt).prodMk
   (eT hx₀)
 intro q hq V hV hqV
 have q8:(aD x₀,b4 x₀ y₀)=q:=by
  change ellipticChartAffine a5 (a6 (al x₀ y₀ q3))=some q at hq
  rw[av q3 hx₀] at hq;exact Option.some.inj hq
 rw[← q8] at hqV;left;obtain ⟨q7,q6,q4,q5⟩:=bF hD hV hqV
 refine ⟨q7 ∩ {p:ℂ × ℂ | p.1 ≠ 0},q6.inter (oN.preimage continuous_fst),⟨(x₀,y₀),⟨q4,hx₀⟩,rfl⟩,?_⟩
 rintro Q ⟨⟨x,y⟩,⟨hxy,hx⟩,hQ⟩;rcases Q with ⟨x',y',h'⟩ | ⟨v,hv⟩
 · rcases Prod.mk.inj (Option.some.inj hQ) with ⟨rfl,rfl⟩
   refine ⟨(aD x,b4 x y),q5 (x,y) hxy,?_⟩
   symm;change ellipticChartAffine a5 (a6 (al x y (eg h')))=_;rw[av (eg h') hx];rfl
 · cases hQ
lemma gv {x₀ y₀:ℂ} (q1:y₀^2=a3.f.eval x₀) (hx₀:x₀ ≠ 0) :
 ∀ q,ellipticChartInf a5 (a6 (.affine x₀ y₀ q1))=some q → ∀ V,IsOpen V → q ∈ V →
   (∃ W,IsOpen W ∧ .affine x₀ y₀ q1 ∈ a3.chartAffine ⁻¹' (some '' W) ∧
    a3.chartAffine ⁻¹' (some '' W) ⊆
     a6 ⁻¹' (ellipticChartInf a5 ⁻¹' (some '' V))) ∨
   (∃ W,IsOpen W ∧ .affine x₀ y₀ q1 ∈ a3.chartInf ⁻¹' (some '' W) ∧ a3.chartInf ⁻¹' (some '' W) ⊆
     a6 ⁻¹' (ellipticChartInf a5 ⁻¹' (some '' V))):=by
 have q5:=eg q1
 have hD:ContinuousAt (fun p:ℂ × ℂ => (aD p.1,b4 p.1 p.2)) (x₀,y₀) :=
  (ContinuousAt.comp (cR hx₀) continuous_fst.continuousAt).prodMk
   (eT hx₀)
 intro q hq V hV hqV;change ellipticChartInf a5 (a6 (al x₀ y₀ q5))=some q at hq
 rw[av q5 hx₀] at hq;simp only[aI,ellipticChartInf] at hq
 by_cases q3:b4 x₀ y₀=0
 · simp[q3] at hq
 simp only[q3,↓reduceIte,Option.some.injEq] at hq;rw[← hq] at hqV;left
 let H:ℂ × ℂ → ℂ × ℂ:=fun p=>(aD p.1/b4 p.1 p.2,(b4 p.1 p.2)⁻¹)
 have hH:ContinuousAt H (x₀,y₀):=(hD.fst.div hD.snd q3).prodMk (hD.snd.inv₀ q3)
 obtain ⟨qc,qa,q7,q6⟩:=bF hH hV hqV
 obtain ⟨qb,q4,q9,q8⟩:=mem_nhds_iff.mp (hD.snd.eventually (oN.mem_nhds q3))
 refine ⟨qc ∩ qb ∩ {p:ℂ × ℂ | p.1 ≠ 0},(qa.inter q9).inter (oN.preimage continuous_fst),
  ⟨(x₀,y₀),⟨⟨q7,q8⟩,hx₀⟩,rfl⟩,?_⟩
 rintro Q ⟨⟨x,y⟩,⟨⟨hxy,hxy2⟩,hx⟩,hQ⟩;rcases Q with ⟨x',y',h'⟩ | ⟨v,hv⟩
 · rcases Prod.mk.inj (Option.some.inj hQ) with ⟨rfl,rfl⟩;have qd:b4 x y ≠ 0:=q4 hxy2
   refine ⟨H (x,y),q6 (x,y) hxy,?_⟩
   symm;change ellipticChartInf a5 (a6 (al x y (eg h')))=_
   rw[av (eg h') hx];simp[aI,ellipticChartInf,qd,H]
 · cases hQ
lemma eU:Continuous a6:=by
 refine cO a3.chartAffine a3.chartInf
  (ellipticChartAffine a5) (ellipticChartInf a5) a6 (fun P => ?_)
 rcases P with ⟨x₀,y₀,q1⟩ | ⟨v₀,hv₀⟩
 · by_cases hx₀:x₀=0
   · subst hx₀
     have q8:y₀^2=0:=by simpa [a3,ab] using q1
     have hy0:y₀=0:=(wZ (by norm_num:2 ≠ 0)).mp q8;subst hy0;exact gM q1
   · exact ⟨gu q1 hx₀,gv q1 hx₀⟩
 · rw[ac v₀ hv₀]
   refine ⟨fun q hq=>by simp[a6,aa,ellipticChartAffine] at hq,fun q hq V hV hqV => ?_⟩
   simp only[a6,aa,ellipticChartInf,Option.some.injEq] at hq;subst hq;right
   let F:ℂ × ℂ → ℂ × ℂ:=fun p =>
    (-I*z8⁻¹ * p.2*(1-I*p.1)/(1+p.1^4),z8⁻¹ * p.1*p.2/((1-I*p.1)*(1+p.1^4)))
   have qh:(1+(0:ℂ)^4) ≠ 0:=by norm_num
   have qi:(1-I*(0:ℂ))*(1+(0:ℂ)^4) ≠ 0:=by norm_num
   have hF:ContinuousAt F (0,0):=by dsimp only[F];fun_prop (disch:=assumption)
   obtain ⟨qa,q7,q6,q5⟩:=bF hF hV (by simpa [F] using hqV)
   refine ⟨qa ∩ Metric.ball (0,0) (1/2),q7.inter Metric.isOpen_ball,⟨(0,0),⟨q6,by simp⟩,rfl⟩,?_⟩
   rintro Q ⟨⟨u,s⟩,⟨hus,hball⟩,hQ⟩;rcases Q with ⟨x,y,h'⟩ | ⟨v,hv⟩
   · simp only[chartInf] at hQ
     by_cases hx:x=0
     · simp[hx] at hQ
     simp only[hx,↓reduceIte,Option.some.injEq,pI] at hQ;rcases hQ with ⟨hu,hs⟩
     have heq:y^2=x^5+x:=by simpa [a3,ab] using h'
     have hun : ‖u‖ < 1/2:=by
      have hd:dist (u,s) (0,0) < 1/2:=hball;rw[Prod.dist_eq,max_lt_iff] at hd;simpa using hd.1
     have hu_ne:u ≠ 0:=by rw[hu];exact iN hx
     have q4:s^2=u+u^5:=by
      rw[hu,hs];field_simp[hx];linear_combination heq
     have h1u:1-I*u ≠ 0:=fun h0=>by
      have h1 : ‖I*u‖ = 1:=by
       rw[show I*u=1 by linear_combination -h0];norm_num
      rw[norm_mul,Complex.norm_I,oM] at h1;linarith
     have qb:1+u^4 ≠ 0:=by rw[aC0];exact dD hun
     have q3:s ≠ 0:=fun h0=>m0 hu_ne qb (by linear_combination -q4+s*h0)
     have hy:y ≠ 0:=fun h0=>q3 (by rw[hs,h0];simp)
     have qf:x-I ≠ 0:=fun h0=>h1u (by
      rw[hu,sZ.mp h0];field_simp[cN];ring)
     have qg:b4 x y ≠ 0 :=d0 (m0 (m0 aQ hy) qf) (w0 2 hx)
     refine ⟨F (u,s),q5 _ hus,?_⟩
     symm;change ellipticChartInf a5 (a6 (al x y heq))=_;rw[av heq hx]
     simp only[aI,ellipticChartInf,qg,↓reduceIte,Option.some.injEq,F,pI];have qd:=aQ
     have qc:x=u⁻¹:=by rw[hu,inv_inv]
     have qe:y=s/u^3:=by rw[hs,qc];field_simp[hu_ne]
     have q9:1-u*I ≠ 0:=by rwa[mC]
     exact ⟨by unfold aD b4;rw[qc,qe];field_simp[hu_ne,q3,h1u,q9,qb,qd]
               linear_combination q4,
               by unfold b4;rw[qc,qe];field_simp[hu_ne,q3,h1u,q9,qb,qd]
                  linear_combination -q4⟩
   · rw[ac v hv];exact ⟨(0,0),hqV,rfl⟩
lemma dU:IsQuadraticCover a3 a5 a6:=by
 classical
 refine ⟨eU,?_,⟨{Bp,Bm},fun Q hQ => ?_⟩⟩
 · let rx:RatCoord:=⟨C (-I)*(X-C I)^2,0,X⟩;let ry:RatCoord:=⟨0,C z8*(X-C I),X^2⟩
   refine ⟨rx,ry,X_ne_zero,w0 2 X_ne_zero,∅,fun x y h _ hdx _ => ?_⟩
   have hx:x ≠ 0:=by simpa [rx] using hdx
   have hy:y^2=x^5+x:=by simpa [a3,ab] using h
   have q3:rx.eval x y=aD x:=by simp[rx,RatCoord.eval,aD]
   have q5:ry.eval x y=b4 x y:=by simp[ry,RatCoord.eval,b4];ring
   refine ⟨by rw[q3,q5];exact (ai _ _).mpr (ao hy hx),?_⟩
   have:=av hy hx;simp only[al,aI,← q3,← q5] at this;exact this
 · simp only[fI,fS,not_or] at hQ;rcases Q with _ | @⟨u,v,hv'⟩
   · change (a6 ⁻¹' {0}).ncard=2;rw[cx];exact Set.ncard_pair (aB _ _ _).symm
   · have hv:=(ai u v).mp hv';have q7:WeierstrassCurve.Affine.Point.some u v hv'=aI u v hv:=rfl
     rw[q7] at hQ ⊢
     by_cases q4:u=0
     · subst q4;have hv0:v=0:=(wZ (by norm_num:2 ≠ 0)).mp (by simpa using hv);subst hv0
       obtain ⟨hne,_,q1⟩:=em;change (a6 ⁻¹' {T0}).ncard=2;rw[q1,Set.ncard_pair hne]
     · by_cases q6:u = -4
       · subst q6;have q8:v^2=(2*w)^2:=hv.trans ik.symm;rcases qE.mp q8 with rfl | rfl
         · exact absurd rfl hQ.1
         · exact absurd (aC rfl (by ring):aI (-4) (-(2*w)) hv=Bm) hQ.2
       · rcases dq hv q4 q6 with ⟨P₁,P₂,hne,_,q1⟩;rw[q1,Set.ncard_pair hne]
lemma fc:IsQuadraticCover a3 a5 am:=by
 classical
 refine ⟨eU.comp (bD.comp bD),?_,⟨{Bp,Bm},fun Q hQ => ?_⟩⟩
 · let rx:RatCoord:=⟨C I*(X+C I)^2,0,X⟩;let ry:RatCoord:=⟨0,C (-I*z8)*(X+C I),X^2⟩
   refine ⟨rx,ry,X_ne_zero,w0 2 X_ne_zero,∅,fun x y h _ hdx _ => ?_⟩
   have hx:x ≠ 0:=by simpa [rx] using hdx
   have hy:y^2=x^5+x:=by simpa [a3,ab] using h
   have q6:rx.eval x y=aD (-x):=by
    simp only[rx,RatCoord.eval,aD,eV,eC,eW,eD,eX,eZ,zM0,aZ];field_simp[hx];ring
   have q8:ry.eval x y=b4 (-x) (I*y):=by
    simp only[ry,RatCoord.eval,b4,eV,eC,eD,eX,eW,eZ,zA];field_simp[hx];ring
   have qa:a5.Nonsingular (rx.eval x y) (ry.eval x y):=by
    rw[q6,q8]
    refine (ai _ _).mpr (ao ?_ (g0.mpr hx))
    rw[mW,I_sq,hy];ring
   refine ⟨qa,?_⟩
   change a6 (a4 (a4 (al x y hy)))=_;rw[aW,av _ (g0.mpr hx)];simp only[aI,← q6,← q8]
 · let e:Perm a3.Point:=aj*aj
   have q3:am ⁻¹' {Q} = e.symm '' (a6 ⁻¹' {Q}):=by
    ext P;simp only[sP,sI,Set.mem_image]
    exact ⟨fun h=>⟨e P,h,e.symm_apply_apply P⟩,
     fun ⟨R,hR,hP⟩=>by subst hP;simpa [am,show a4 (a4 (e.symm R))=R
      from e.apply_symm_apply R] using hR⟩
   rw[q3,Set.ncard_image_of_injective _ e.symm.injective];rcases dU with ⟨_,_,T,hT⟩
   simp only[fI,fS,not_or] at hQ;obtain ⟨P₁,P₂,q4⟩:=b3 Q;rcases q4 with ⟨rfl,hs⟩ | ⟨hne,hp⟩
   · exfalso;have q1:a6 P₁=Q:=sP.mp (hs ▸ Set.mem_singleton P₁);rcases P₁ with ⟨x,y,h'⟩ | ⟨v,hv⟩
     · have hy:y^2=x^5+x:=by simpa [a3,ab] using h'
       by_cases hx:x=0
       · subst hx;have hy0:y=0:=(wZ (by norm_num:2 ≠ 0)).mp (by simpa using hy);subst hy0
         have h0:Q=0:=q1.symm.trans bK;rw[h0,cx] at hs
         have:aa ∈ ({co} : Set a3.Point):=hs ▸ Set.mem_insert aa _;exact aB 0 0 _ this.symm
       · by_cases q5:x = -I
         · subst q5;rcases qE.mp (hy.trans g3.symm) with rfl | rfl
           · exact hQ.1 (q1.symm.trans f9)
           · exact hQ.2 (q1.symm.trans fa)
         · have:bi (al x y hy) ∈ ({al x y hy} : Set a3.Point):=by
            have:bi (al x y hy) ∈ a6 ⁻¹' {Q}:=by change a6 _=Q;rw[bV];exact q1
            rwa[hs] at this
           simp only[sI,bi,al,hx,↓reduceDIte,Genus2Curve.Point.affine.injEq] at this
           have hx2:x^2 = -1:=by have q7:=this.1;field_simp[hx] at q7;linear_combination -q7
           have hf:(x-I)*(x+I)=0:=by
            linear_combination hx2-I_sq
           rcases mZ.mp hf with h1 | h1
           · have q9:=sZ.mp h1;subst q9
             have h3:(I:ℂ)^3 = -I:=by
              calc I^3=I^2*I:=by ring
                _ = -I:=by rw[I_sq];ring
             have h2:=this.2;rw[h3,dI (g0.mpr cN)] at h2
             have hy0:y=0:=mL cN (by linear_combination h2/2);rw[hy0] at hy
             have:(I:ℂ)^5+I=2*I:=by
              calc (I:ℂ)^5+I =I*((I^2)^2+1):=by ring
                _=2*I:=by rw[I_sq];ring
             rw[this] at hy;exact m0 (by norm_num:(2:ℂ) ≠ 0) cN (by simpa using hy.symm)
           · exact q5 (by linear_combination h1)
     · rw[ac v hv] at q1 hs;have h0:Q=0:=q1.symm;rw[h0,cx] at hs
       have:co ∈ ({aa} : Set a3.Point):=hs ▸ Set.mem_insert_of_mem _ (Set.mem_singleton co)
       exact aB 0 0 _ this
   · rw[hp,Set.ncard_pair hne]
lemma cC {a b:Px} (hN:a^2-b^2*fC ≠ 0) (x₀ y₀:ℂ)
 (q1:y₀^2=x₀^5+x₀) :
 (if hy:y₀=0 then aK a b (al x₀ 0 (by rw[← hy];exact q1))
  else aK a b (al x₀ y₀ q1)+aK a b (al x₀ (-y₀) (by rw[nQ];exact q1))) =
   ((a^2-b^2*fC).rootMultiplicity x₀:ℤ):=by
 split_ifs with hy
 · simp[aK,polyOrd,al,a3]
 · obtain ⟨k,a₁,b₁,q8,q3,q4,_,_,q7,q5,qa⟩ :=dK (g:=fC) (by rwa[ab]) hy hN
   simp only[aK,polyOrd,al,a3,hy,g0.mpr hy,↓reduceIte,← q8,← q3,← q4,mul_neg,← sub_eq_add_neg]
   by_cases hp:a₁.eval x₀+b₁.eval x₀*y₀ ≠ 0
   · by_cases hm:a₁.eval x₀-b₁.eval x₀*y₀ ≠ 0
     · rw[if_pos hp,if_pos hm]
       have q6:(a₁^2-b₁^2*fC).eval x₀ ≠ 0:=by
        have:(a₁^2-b₁^2*fC).eval x₀ =(a₁.eval x₀+b₁.eval x₀*y₀)*(a₁.eval x₀-b₁.eval x₀*y₀):=by
         simp only[eS,eW,eV,ab,← q1];ring
        rw[this];exact m0 hp hm
       have qb:=gC (rootMultiplicity x₀) q5
       rw[rootMultiplicity_mul (q5 ▸ hN),rZ q6,aZ,rootMultiplicity_X_sub_C_pow] at qb
       rw[qb];push_cast;ring
     · rw[if_pos hp,if_neg hm];ring
   · have q9:a₁.eval x₀+b₁.eval x₀*y₀=0:=not_not.mp hp
     have hm:a₁.eval x₀-b₁.eval x₀*y₀ ≠ 0:=fun hm0 =>
      q7 ⟨by linear_combination (q9+hm0)/2,
             (mZ.mp (show b₁.eval x₀*y₀=0 by linear_combination (q9-hm0)/2)).resolve_right hy⟩
     rw[if_neg hp,if_pos hm];ring
lemma b9 {a b:Px} (hN:a^2-b^2*fC ≠ 0)
 {x₀ y₀:ℂ} (q1:y₀^2=x₀^5+x₀) (q6:(a^2-b^2*fC).eval x₀ ≠ 0) :
 aK a b (al x₀ y₀ q1)=0:=by
 have hsum:=cC hN x₀ y₀ q1;rw[rZ q6,Nat.cast_zero] at hsum;obtain ⟨x,y,q4,q8,hc,hb⟩:=b7 q1
 have q9:=(aG hN q1 q4 q8 hc hb).1
 by_cases hy:y₀=0
 · subst hy;simpa using hsum
 · rw[dif_neg hy] at hsum
   have q3:(-y₀)^2=x₀^5+x₀:=by rw[nQ];exact q1
   obtain ⟨x2,y2,hx2,q7,hc2,hb2⟩:=b7 q3;have q5:=(aG hN q3 hx2 q7 hc2 hb2).1
   have h1:aK a b (al x₀ y₀ q1)+aK a b (al x₀ (-y₀) q3)=0:=hsum;omega
noncomputable def aP (a b:Px) (hN:a^2-b^2*fC ≠ 0) :
 a3.Point →₀ ℤ:=by
 classical
 let S:Finset a3.Point:={aa} ∪
  (a^2-b^2*fC).roots.toFinset.biUnion (fun x₀ =>
   let y₀:=(af x₀).choose;let hy:=(af x₀).choose_spec
   if hy0:y₀=0 then {al x₀ 0 (by rw[← hy0];exact hy)}
   else {al x₀ y₀ hy,al x₀ (-y₀) (by rw[nQ];exact hy)})
 exact Finsupp.onFinset S (aK a b) (fun P hP=>by
  rcases P with ⟨x₀,y₁,q1⟩ | ⟨v,hv⟩
  · have hy₁:y₁^2=x₀^5+x₀:=by simpa [a3,ab] using q1
    by_cases hr:(a^2-b^2*fC).eval x₀=0
    · refine fU _ (fU0.mpr
       ⟨x₀,by simp[rP hN,IsRoot,hr],?_⟩)
      dsimp only;set y₀:=(af x₀).choose;have hy:y₀^2=x₀^5+x₀:=(af x₀).choose_spec;split_ifs with hy0
      · have:y₁=0:=(wZ (by norm_num:2 ≠ 0)).mp
         (by linear_combination hy₁-hy+(y₀+0)*hy0)
        subst this;exact Finset.mem_singleton_self _
      · rcases qE.mp (hy₁.trans hy.symm) with rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · exact absurd (b9 hN hy₁ hr) hP
  · rw[ac v hv];exact fL _ (by simp))
lemma c9 (a b:Px) (hN:a^2-b^2*fC ≠ 0) (P:a3.Point) :
 aP a b hN P=aK a b P:=rfl
lemma f4 (a b:Px) (hN:a^2-b^2*fC ≠ 0) :
 a3.IsPolyDiv a b (aP a b hN) :=
 ⟨hN,fun _=>rfl⟩
lemma bu (a b:Px) (hN:a^2-b^2*fC ≠ 0) :
 aP a b hN ∈ a3.principalSubgroup :=
 AddSubgroup.subset_closure ⟨a,b,f4 a b hN⟩
lemma aF (a b:Px) (hN:a^2-b^2*fC ≠ 0) :
 aP a b hN ∈ a3.degZeroSubgroup:=by
 classical
 set N:=a^2-b^2*fC
 let fiber:ℂ → Finset a3.Point:=fun x₀ =>
  let y₀:=(af x₀).choose;let hy:=(af x₀).choose_spec
  if hy0:y₀=0 then {al x₀ 0 (by rw[← hy0];exact hy)}
  else {al x₀ y₀ hy,al x₀ (-y₀) (by rw[nQ];exact hy)}
 let S:Finset a3.Point:=insert aa (N.roots.toFinset.biUnion fiber)
 have q4:(aP a b hN).support ⊆ S:=fun P hP=>by
  rw[fK] at hP
  have h:=(aP a b hN).mem_support_iff.mpr hP;exact by
   rcases P with ⟨x₀,y₁,q1⟩ | ⟨v,hv⟩
   · have hy₁:y₁^2=x₀^5+x₀:=by simpa [a3,ab] using q1
     have hr:N.eval x₀=0:=by
      by_contra q7;exact hP (b9 hN hy₁ q7)
     refine Finset.mem_insert_of_mem (fU0.mpr
      ⟨x₀,by simp[rP hN,IsRoot,hr],?_⟩)
     dsimp only[fiber];set y₀:=(af x₀).choose;have hy:y₀^2=x₀^5+x₀:=(af x₀).choose_spec
     split_ifs with hy0
     · have:y₁=0:=(wZ (by norm_num:2 ≠ 0)).mp
        (by linear_combination hy₁-hy+(y₀+0)*hy0)
       subst this;exact Finset.mem_singleton_self _
     · rcases qE.mp (hy₁.trans hy.symm) with rfl | rfl
       · exact Finset.mem_insert_self _ _
       · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
   · rw[ac v hv];exact Finset.mem_insert_self _ _
 change (aP a b hN).sum (fun _ n=>n)=0
 rw[Finsupp.sum,Finset.sum_subset q4 (fun _ _ h=>by simpa using h)]
 have hni:aa ∉ N.roots.toFinset.biUnion fiber:=by
  simp only[fU0,not_exists,not_and]
  intro x₀ _;dsimp only[fiber];split_ifs <;> simp[Ne.symm (aB _ _ _)]
 rw[fV hni,Finset.sum_biUnion]
 · have q5:(N.roots.toFinset.sum fun x₀=>(fiber x₀).sum (aK a b)) =(N.natDegree:ℤ):=by
    have h1:∀ x₀ ∈ N.roots.toFinset,(fiber x₀).sum (aK a b)=(N.rootMultiplicity x₀:ℤ):=fun x₀ _=>by
     dsimp only[fiber];set y₀:=(af x₀).choose;have hy:y₀^2=x₀^5+x₀:=(af x₀).choose_spec
     have hs:=cC hN x₀ y₀ hy;split_ifs with hy0
     · rw[fQ];rw[dif_pos hy0] at hs;exact hs
     · rw[Finset.sum_pair (fun h=>hy0 (by linear_combination (aw h).2/2))]
       rw[dif_neg hy0] at hs;exact hs
    rw[fG rfl h1,← Nat.cast_sum]
    have q3:N.roots.toFinset.sum (fun x₀=>N.rootMultiplicity x₀)=N.roots.card:=by
     rw[← Multiset.toFinset_sum_count_eq N.roots]
     exact fG rfl fun x₀ _=>(count_roots N).symm
    rw[q3,(aS N).natDegree_eq_card_roots.symm]
   change aK a b aa+(N.roots.toFinset.sum fun x₀=>(fiber x₀).sum (aK a b))=0
   rw[q5]
   have q8:aK a b aa = -(N.natDegree:ℤ):=by
    simp[aK,aa,polyOrd,a3,N]
   omega
 · intro x₁ _ x₂ _ hne T hT₁ hT₂ P hP;have h1:=hT₁ hP;have h2:=hT₂ hP
   have hx1:∃ y h,P=al x₁ y h:=by
    dsimp only[fiber] at h1;split_ifs at h1
    · exact ⟨_,_,fS.mp h1⟩
    · rcases fI.mp h1 with rfl | h
      · exact ⟨_,_,rfl⟩
      · exact ⟨_,_,fS.mp h⟩
   have hx2:∃ y h,P=al x₂ y h:=by
    dsimp only[fiber] at h2;split_ifs at h2
    · exact ⟨_,_,fS.mp h2⟩
    · rcases fI.mp h2 with rfl | h
      · exact ⟨_,_,rfl⟩
      · exact ⟨_,_,fS.mp h⟩
   rcases hx1 with ⟨_,_,q6⟩;rcases hx2 with ⟨_,_,q9⟩;exact (hne (aw (q6.symm.trans q9)).1).elim
lemma a3.deg_single (P:a3.Point) (n:ℤ) :
 a3.divisorDeg (single P n)=n:=by
 change (single P n).sum (fun _ m=>m)=n
 simp
noncomputable def dr (D:a3.Point →₀ ℤ) (hD:a3.divisorDeg D=0) :
 a3.Jacobian :=
 qM ⟨D,hD⟩
lemma d2 {D₁ D₂:a3.Point →₀ ℤ} (h₁:a3.divisorDeg D₁=0)
 (h₂:a3.divisorDeg D₂=0) :
 dr D₁ h₁+dr D₂ h₂=dr (D₁+D₂) (by rw[map_add,h₁,h₂,aZ]):=rfl
lemma il {D:a3.Point →₀ ℤ} (h:a3.divisorDeg D=0) :
 -dr D h=dr (-D) (by rw[map_neg,h,gZ]):=rfl
lemma eJ {D:a3.Point →₀ ℤ} (h:a3.divisorDeg D=0)
 (hp:D ∈ a3.principalSubgroup):dr D h=0 :=
 (qZ _).mpr hp
lemma dc (a b:Px) (hN:a^2-b^2*fC ≠ 0) :
 dr (aP a b hN) (aF a b hN)=0 :=
 eJ _ (bu a b hN)
noncomputable def ag (P:a3.Point):a3.Jacobian :=dr (single P 1-single aa 1)
  (by simp[map_sub,a3.deg_single])
lemma cm:ag aa=0:=by
 refine (qZ _).mpr ?_
 change single aa (1:ℤ)-single aa 1 ∈ a3.principalSubgroup;rw[sub_self];exact zero_mem _
lemma cq (P:a3.Point):cU (ag P)=a6 P:=by
 refine (eH _).trans ?_
 change (single P (1:ℤ)-single aa 1).sum (fun Q n=>n • a6 Q)=_
 rw[sub_eq_add_neg,← Finsupp.single_neg,
  Finsupp.sum_add_index' (fun _=>zero_zsmul _) (fun _ _ _=>add_zsmul _ _ _),
  Finsupp.sum_single_index (zero_zsmul _),Finsupp.sum_single_index (zero_zsmul _)]
 simp[bf]
lemma cH (P:a3.Point):cS (ag P)=am P:=by
 refine (eI _).trans ?_
 change (single P (1:ℤ)-single aa 1).sum (fun Q n=>n • am Q)=_
 rw[sub_eq_add_neg,← Finsupp.single_neg,
  Finsupp.sum_add_index' (fun _=>zero_zsmul _) (fun _ _ _=>add_zsmul _ _ _),
  Finsupp.sum_single_index (zero_zsmul _),Finsupp.sum_single_index (zero_zsmul _)]
 simp[am,ct,bf]
lemma cc (z:a3.Jacobian) :
 ∃ D:a3.Point →₀ ℤ,z=D.sum (fun P n=>n • ag P):=by
 obtain ⟨⟨D,hD⟩,rfl⟩:=QuotientAddGroup.mk_surjective z
 refine ⟨D,?_⟩
 have q1:D.sum (fun _ n=>n)=0:=hD
 have hDeq:D=D.sum (fun P n=>n • (single P (1:ℤ)-single aa 1)):=by
  simp only[smul_sub,Finsupp.smul_single,sQ,mO,Finsupp.sum_sub]
  have h2:D.sum (fun _ n=>single aa n)=0:=by
   have:∀ E:a3.Point →₀ ℤ,E.sum (fun _ n=>single aa n) =single aa (E.sum (fun _ n=>n)):=fun E=>by
    induction E using Finsupp.induction with
    | zero=>simp
    | single_add a b f ha hb ih =>
     rw[Finsupp.sum_add_index' (by simp) (fun _ _ _=>Finsupp.single_add _ _ _),
      Finsupp.sum_add_index' (by simp) (fun _ _ _=>rfl),ih,
      Finsupp.sum_single_index (by simp),Finsupp.sum_single_index (by simp),
      Finsupp.single_add]
   rw[this D,q1,Finsupp.single_zero]
  rw[h2,sub_zero,Finsupp.sum_single]
 let π : a3.degZeroSubgroup →+ a3.Jacobian:=QuotientAddGroup.mk' _;change π ⟨D,hD⟩=_
 have:(⟨D,hD⟩ : a3.degZeroSubgroup)=D.sum (fun P n =>
  n • (⟨single P 1-single aa 1,by change a3.divisorDeg _=0;simp[map_sub,a3.deg_single]⟩ :
      a3.degZeroSubgroup)):=by
  apply Subtype.ext;change D=_;conv_lhs=>rw[hDeq]
  simp[Finsupp.sum]
 rw[this,Finsupp.sum,map_sum]
 exact fG rfl fun P _=>map_zsmul π _ _
lemma io:aP X 0 (by simp[X_ne_zero]) =(2:ℤ) • (single co 1-single aa 1):=by
 have hN:(X:Px)^2-0^2*fC ≠ 0:=by simp[X_ne_zero]
 ext P
 rw[c9];rcases P with ⟨x,y,h'⟩ | ⟨v,hv⟩
 · have hy:y^2=x^5+x:=by simpa [a3,ab] using h'
   by_cases hx:x=0
   · subst hx;have hy0:y=0:=(wZ (by norm_num:2 ≠ 0)).mp (by simpa using hy);subst hy0
     have q3:((X:Px)^2).rootMultiplicity 0=2:=by
      rw[show (X:Px)=X-C 0 by simp,rootMultiplicity_X_sub_C_pow]
     have hne:co ≠ aa:=aB _ _ _;have q1:Genus2Curve.Point.affine 0 0 h'=co:=rfl;rw[q1]
     have hc:aK X 0 co=2:=by simp[aK,co,al,polyOrd,q3]
     rw[hc];simp[ak hne.symm]
   · have h0:aK X 0 (al x y hy)=0 :=b9 hN hy (by simp[w0 2 hx])
     have h1:al x y hy ≠ co:=fun h=>hx (aw h).1
     have h2:al x y hy ≠ aa:=aB _ _ _
     have q1:Genus2Curve.Point.affine x y h'=al x y hy:=rfl;rw[q1,h0];simp[ak h1.symm,ak h2.symm]
 · rw[ac v hv];have hne:co ≠ aa:=aB _ _ _
   have hc:aK X 0 aa = -2:=by simp[aK,aa,polyOrd]
   rw[hc];simp[ak hne]
lemma fv {x₀ y₀:ℂ} (q1:y₀^2=x₀^5+x₀) :
 aP (X-C x₀) 0 (by simp[xN x₀]) =single (al x₀ y₀ q1) 1+single (bs (al x₀ y₀ q1)) 1 -
   (2:ℤ) • single aa 1:=by
 have hN:(X-C x₀)^2-0^2*fC ≠ 0:=by simp[xN x₀]
 ext P;rw[c9]
 have q8:((X-C x₀)^2).rootMultiplicity x₀=2:=rootMultiplicity_X_sub_C_pow x₀ 2
 rcases P with ⟨x,y,h'⟩ | ⟨v,hv⟩
 · have hy:y^2=x^5+x:=by simpa [a3,ab] using h'
   have q7:Genus2Curve.Point.affine x y h'=al x y hy:=rfl;rw[q7];have hni:al x y hy ≠ aa:=aB _ _ _
   by_cases hx:x=x₀
   · subst hx
     by_cases hy0:y₀=0
     · subst hy0;have q6:y=0:=(wZ (by norm_num:2 ≠ 0)).mp (by simpa [← q1] using hy);subst q6
       have hh:bs (al x 0 q1)=al x 0 q1:=by simp[bs,al]
       rw[hh]
       have hc:aK (X-C x) 0 (al x 0 q1)=2:=by simp[aK,al,polyOrd,q8]
       rw[hc];simp only[fB,fA,fM,iB,iA,pM,sQ,Finsupp.single_eq_same,ak hni.symm];norm_num
     · have q4:∀ (y₁:ℂ) (hy₁:y₁^2=x^5+x),y₁ ≠ 0 → aK (X-C x) 0 (al x y₁ hy₁)=1:=fun y₁ hy₁ hy₁0=>by
        have hk:(X-C x).rootMultiplicity x=1:=rX
        have hd:(X-C x) /ₘ (X-C x)^1=1:=by
         rw[pow_one];have h2:=modByMonic_add_div (X-C x) (X-C x)
         rw[(modByMonic_eq_zero_iff_dvd (monic_X_sub_C x)).mpr dvd_rfl,zA] at h2
         exact mL (xN x) (by rw[h2,mO])
        unfold aK al polyOrd;simp only[hy₁0,↓reduceIte,xN x,hk,pow_one]
        rw[pow_one] at hd;rw[hd,zero_divByMonic];simp
       have q3:al x y₀ q1 ≠ al x (-y₀) (by rw[nQ];exact q1) :=
        fun h=>hy0 (by linear_combination (aw h).2/2)
       rcases qE.mp (hy.trans q1.symm) with rfl | rfl
       · rw[q4 y hy hy0]
         change (1:ℤ)=((single (al x y hy) 1 +single (al x (-y) (by rw[nQ];exact hy)) 1 -
          (2:ℤ) • single aa 1:a3.Point →₀ ℤ)) (al x y hy)
         simp only[fB,fA,fM,iB,iA,pM,sQ,Finsupp.single_eq_same,ak q3.symm,ak hni.symm];norm_num
       · rw[q4 (-y₀) hy (g0.mpr hy0)]
         change (1:ℤ)=((single (al x y₀ q1) 1 +single (al x (-y₀) hy) 1 -
          (2:ℤ) • single aa 1:a3.Point →₀ ℤ)) (al x (-y₀) hy)
         simp only[fB,fA,fM,iB,iA,pM,sQ,Finsupp.single_eq_same,ak q3,ak hni.symm];norm_num
   · rw[b9 hN hy (by simp[s0.mpr hx])]
     have h1:al x y hy ≠ al x₀ y₀ q1:=fun h=>hx (aw h).1
     have h2:al x y hy ≠ bs (al x₀ y₀ q1):=fun h=>hx (Genus2Curve.Point.affine.inj h).1
     simp[ak h1.symm,ak h2.symm,ak hni.symm]
 · rw[ac v hv]
   have hdeg:((X-C x₀)^2-(0:Px)^2*fC).natDegree=2:=by
    simp[natDegree_pow]
   have h1:al x₀ y₀ q1 ≠ aa:=aB _ _ _
   have h2:bs (al x₀ y₀ q1) ≠ aa:=by intro hc;cases hc
   have q5:aK (X-C x₀) 0 aa = -2:=by
    simp[aK,aa,polyOrd,a3,show ((X-C x₀)^2).natDegree=2 by
     rw[natDegree_pow,natDegree_X_sub_C]]
   rw[q5];simp[ak h1,ak h2]
lemma cf (P:a3.Point):ag P+ag (bs P)=0:=by
 rcases P with ⟨x₀,y₀,q3⟩ | ⟨v,hv⟩
 · have q1:y₀^2=x₀^5+x₀:=by simpa [a3,ab] using q3
   have h:=dc (X-C x₀) 0 (by simp[xN x₀])
   have heq:ag (al x₀ y₀ q1)+ag (bs (al x₀ y₀ q1)) =dr (aP (X-C x₀) 0 (by simp[xN x₀]))
     (aF _ _ _):=by
    unfold ag;rw[d2];apply gC qM;apply Subtype.ext;ext Q
    change ((single (al x₀ y₀ q1) (1:ℤ)-single aa 1 +(single (bs (al x₀ y₀ q1)) 1-single aa 1) :
      a3.Point →₀ ℤ)) Q=aP (X-C x₀) 0 (by simp[xN x₀]) Q
    rw[fv q1];simp only[fA,fB,fM,iA,iB,pM,sQ];ring
   exact heq.trans h
 · rw[ac v hv];change ag aa+ag aa=0;simp[cm]
lemma eK (P:a3.Point):ag (bs P) = -ag P :=eq_neg_of_add_eq_zero_right (cf P)
lemma ib:(2:ℤ) • ag co=0:=by
 have h:=dc X 0 (by simp[X_ne_zero])
 have heq:(2:ℤ) • ag co =dr (aP X 0 (by simp[X_ne_zero])) (aF _ _ _):=by
  rw[zM];unfold ag;rw[d2];congr 1;ext Q;rw[io];simp;ring
 exact heq.trans h
noncomputable def ba (Q:a5.Point):a3.Point →₀ ℤ :=let P₁:=(b3 Q).choose
 let P₂:=(b3 Q).choose_spec.choose
 single P₁ 1+single P₂ 1
lemma dd {Q:a5.Point} {P₁ P₂:a3.Point}
 (h:IsDegree2Fiber a6 Q P₁ P₂) :
 ba Q=single P₁ 1+single P₂ 1:=by
 exact fz (b3 Q).choose_spec.choose_spec h
lemma ds:ba 0=single aa 1+single co 1 :=dd (Or.inr ⟨(aB 0 0 _).symm,cx⟩)
lemma dL (Q:a5.Point) (P:a3.Point) :
 open Classical in
 ba Q P =if a6 P=Q then (if P=Rp ∨ P=Rm then 2 else 1) else 0:=by
 classical
 obtain ⟨P₁,P₂,q6⟩:=b3 Q;rw[dd q6];rcases q6 with ⟨rfl,hs⟩ | ⟨hne,hp⟩
 · have q1:a6 P₁=Q:=sP.mp (hs ▸ Set.mem_singleton P₁)
   have hR:P₁=Rp ∨ P₁=Rm:=by
    by_contra q3;push Not at q3
    have hQne:Q ∉ ({Bp,Bm} : Finset a5.Point):=by
     simp only[fI,fS,not_or]
     refine ⟨fun h=>q3.1 ?_,fun h=>q3.2 ?_⟩
     · have:P₁ ∈ a6 ⁻¹' {Bp}:=h ▸ q1;rw[aO.1] at this;exact this
     · have:P₁ ∈ a6 ⁻¹' {Bm}:=h ▸ q1;rw[aO.2.1] at this;exact this
    have hc:(a6 ⁻¹' {Q}).ncard=2:=by
     rcases Q with _ | @⟨u,v,hv'⟩
     · change (a6 ⁻¹' {0}).ncard=2;rw[cx];exact Set.ncard_pair (aB _ _ _).symm
     · have hv:=(ai u v).mp hv'
       by_cases qb:u=0
       · subst qb;have hv0:v=0:=(wZ (by norm_num:2 ≠ 0)).mp (by simpa using hv);subst hv0
         have qa:=em;have hab:=qa.1;have hf:=qa.2.2
         change (a6 ⁻¹' {T0}).ncard=2;rw[hf];exact Set.ncard_pair hab
       · by_cases qd:u = -4
         · subst qd;rcases qE.mp (hv.trans ik.symm) with rfl | rfl
           · exact absurd (by simp:Bp ∈ ({Bp,Bm} : Finset a5.Point)) hQne
           · exact absurd (by simp[Bm,aI] :
                              aI (-4) (-(2*w)) hv ∈ ({Bp,Bm} : Finset a5.Point)) hQne
         · rcases dq hv qb qd with ⟨a,b,hab,_,hf⟩;have q7:a6 ⁻¹' {aI u v hv} = {a,b}:=hf
           change (a6 ⁻¹' {aI u v hv}).ncard=2;rw[q7];exact Set.ncard_pair hab
    rw[hs,Set.ncard_singleton] at hc;omega
   by_cases hP:P=P₁
   · subst hP;simp only[fA,iA,Finsupp.single_eq_same,q1,hR,↓reduceIte];norm_num
   · have q8:a6 P ≠ Q:=fun h=>hP (by
      have:P ∈ a6 ⁻¹' {Q}:=h;rwa[hs,sI] at this)
     simp[q8,ak (Ne.symm hP)]
 · have q5:∀ R ∈ ({P₁,P₂} : Set a3.Point),¬(R=Rp ∨ R=Rm):=by
    rintro R hR (rfl | rfl)
    · have hQ:Q=Bp:=by
       have:Rp ∈ a6 ⁻¹' {Q}:=by rw[hp];exact hR
       exact this.symm.trans f9
      rw[hQ,aO.1] at hp;have h1:P₁=Rp:=sI.mp (hp.symm ▸ Set.mem_insert P₁ _)
      have h2:P₂=Rp:=sI.mp (hp.symm ▸ Set.mem_insert_of_mem P₁ (Set.mem_singleton P₂))
      exact hne (h1.trans h2.symm)
    · have hQ:Q=Bm:=by
       have:Rm ∈ a6 ⁻¹' {Q}:=by rw[hp];exact hR
       exact this.symm.trans fa
      rw[hQ,aO.2.1] at hp;have h1:P₁=Rm:=sI.mp (hp.symm ▸ Set.mem_insert P₁ _)
      have h2:P₂=Rm:=sI.mp (hp.symm ▸ Set.mem_insert_of_mem P₁ (Set.mem_singleton P₂))
      exact hne (h1.trans h2.symm)
   by_cases q4:a6 P=Q
   · have qc:P ∈ ({P₁,P₂} : Set a3.Point):=by rw[← hp];exact q4
     have q9:=q5 P qc;rcases qc with rfl | rfl
     · simp only[fA,iA,Finsupp.single_eq_same,ak hne.symm,q4,q9,↓reduceIte,aZ]
     · simp only[fA,iA,Finsupp.single_eq_same,ak hne,q4,q9,↓reduceIte,zA]
   · have h1:P ≠ P₁:=fun h=>q4 (by subst h;change P ∈ a6 ⁻¹' {Q};rw[hp];simp)
     have h2:P ≠ P₂:=fun h=>q4 (by subst h;change P ∈ a6 ⁻¹' {Q};rw[hp];simp)
     simp[q4,ak h1.symm,ak h2.symm]
noncomputable def bm (Q:a5.Point):a3.Jacobian :=dr (ba Q-ba 0) (by
  obtain ⟨P₁,P₂,h⟩:=b3 Q;rw[dd h,ds]
  simp[map_sub,map_add,a3.deg_single])
lemma e6:bm 0=0 :=(qZ _).mpr (by
  change ba 0-ba 0 ∈ a3.principalSubgroup
  rw[sub_self];exact zero_mem _)
lemma eh {Q:a5.Point} {P₁ P₂:a3.Point}
 (h:IsDegree2Fiber a6 Q P₁ P₂) :
 bm Q=ag P₁+ag P₂-ag co:=by
 unfold bm ag;rw[d2,show dr _ _-dr _ _=dr _ _ + -dr _ _ from sub_eq_add_neg _ _,il,d2]
 congr 1;ext R;rw[dd h,ds];simp;ring
lemma di {A B a b:Px} {r:ℕ}
 (qh:A^2-B^2*gE ≠ 0) (hab:a^2-b^2*fC ≠ 0)
 (qn:∀ (x y:ℂ),y^2=x^5+x → x ≠ 0 → a.eval x+b.eval x*y=x^r*(A.eval (aD x)+B.eval (aD x)*b4 x y))
 (h0:aK a b co-2*(r:ℤ)=bb A B 0)
 (qr:aK a b aa+2*(r:ℤ)=bb A B 0)
 (S:Finset a5.Point) (hS0:(0:a5.Point) ∉ S)
 (hS:∀ Q:a5.Point,Q ≠ 0 → bb A B Q ≠ 0 → Q ∈ S)
 (hdeg:S.sum (fun Q=>bb A B Q)+bb A B 0=0) :
 S.sum (fun Q=>bb A B Q • bm Q)=0:=by
 have q9:aP a b hab-(r:ℤ) • aP X 0 (by simp[X_ne_zero]) =S.sum (fun Q=>bb A B Q • (ba Q-ba 0)):=by
  ext P
  simp only[fM,pM,sQ,io,Finsupp.finsetSum_apply,sub_eq_add_neg]
  have q3:∀ P₀,P₀=co ∨ P₀=aa → S.sum (fun Q=>bb A B Q*(ba Q P₀ + -ba 0 P₀))=bb A B 0:=by
   intro P₀ hP₀
   have qo:∀ Q ∈ S,ba Q P₀=0:=fun Q hQ=>by
    rw[dL]
    have:a6 P₀=0:=by rcases hP₀ with rfl | rfl <;> simp[bK,bf]
    have hne:(0:a5.Point) ≠ Q:=fun h=>hS0 (h ▸ hQ)
    simp only[this,hne,↓reduceIte]
   have qp:ba 0 P₀=1:=by
    rw[ds];have hne:co ≠ aa:=aB _ _ _
    rcases hP₀ with rfl | rfl <;> simp[ak hne,ak hne.symm]
   have:S.sum (fun Q=>bb A B Q*(ba Q P₀ + -ba 0 P₀)) = -(S.sum fun Q=>bb A B Q):=by
    rw[← Finset.sum_neg_distrib]
    exact fG rfl fun Q hQ=>by rw[qo Q hQ,qp];ring
   rw[this];omega
  rcases P with ⟨x₀,y₀,q4⟩ | ⟨v,hv⟩
  · have q1:y₀^2=x₀^5+x₀:=by simpa [a3,ab] using q4
    by_cases hx₀:x₀=0
    · subst hx₀;have hy0:y₀=0:=(wZ (by norm_num:2 ≠ 0)).mp (by simpa using q1);subst hy0
      change aK a b co+_=S.sum (fun Q=>bb A B Q*(ba Q co + -ba 0 co))
      rw[q3 co (Or.inl rfl)];have hne:co ≠ aa:=aB _ _ _
      have qi:(((2:ℤ) • (single co 1-single aa 1):a3.Point →₀ ℤ)) co=2:=by
       simp[ak hne.symm]
      change aK a b co + -((r:ℤ)*(((2:ℤ) • (single co 1-single aa 1):a3.Point →₀ ℤ)) co)=bb A B 0
      rw[qi];linarith
    · change aK a b (al x₀ y₀ q1)+_ =
       S.sum (fun Q=>bb A B Q*(ba Q (al x₀ y₀ q1) + -ba 0 (al x₀ y₀ q1)))
      have h1:al x₀ y₀ q1 ≠ co:=fun h=>hx₀ (aw h).1
      have h2:al x₀ y₀ q1 ≠ aa:=aB _ _ _;simp only[Finsupp.coe_neg,Pi.neg_apply]
      have ql:ba 0 (al x₀ y₀ q1)=0:=by
       rw[ds,fA,iA,ak h2.symm,ak h1.symm,aZ]
      simp only[ql,gZ,aZ];obtain ⟨x,y,qf,qk,hc,hb⟩:=b7 q1
      have qb:∀ᶠ t in nh,x t ≠ 0 :=qf.eventually (oN.mem_nhds hx₀)
      obtain ⟨qd,q7⟩:=aG hab q1 qf qk hc hb;obtain ⟨qc,qa⟩:=f8 qh q1 hx₀ qf qk hc hb
      have hxr:a7 (fun t=>(x t)^r) 0 :=au.mpr ⟨x₀^r,w0 r hx₀,qf.pow r⟩
      have qj:=bt q7 (a8 (by have h:=ap hxr qa;simp only[zA] at h;exact h)
       (by filter_upwards [hc,qb] with t hct hxt;exact (qn (x t) (y t) hct hxt).symm))
      have q5:aK a b (al x₀ y₀ q1) =(if x₀ = -I then (2:ℤ) else 1)*bb A B (a6 (al x₀ y₀ q1)):=by
       have hz:((aK a b (al x₀ y₀ q1)).toNat:ℤ) =((if x₀ = -I then (2:ℕ) else 1):ℤ) *
         ((bb A B (a6 (al x₀ y₀ q1))).toNat:ℤ):=by exact_mod_cast qj
       rw[Int.toNat_of_nonneg qd,Int.toNat_of_nonneg qc] at hz
       split_ifs at hz ⊢ <;> simpa using hz
      have q8:(al x₀ y₀ q1=Rp ∨ al x₀ y₀ q1=Rm) ↔ x₀ = -I:=by
       constructor
       · rintro (h | h) <;> exact (aw h).1
       · intro h;subst h;rcases qE.mp (q1.trans g3.symm) with rfl | rfl
         · exact Or.inl rfl
         · exact Or.inr rfl
      have hQne:a6 (al x₀ y₀ q1) ≠ 0:=by rw[av q1 hx₀];simp[aI]
      have qq:Genus2Curve.Point.affine x₀ y₀ q4=al x₀ y₀ q1:=rfl
      simp only[qq,fM,fA,Finsupp.coe_neg,pM,iA,Pi.neg_apply,sQ,ak h1.symm,ak h2.symm,gZ,aZ,mZ0]
      rw[q5]
      by_cases qg:a6 (al x₀ y₀ q1) ∈ S
      · rw[Finset.sum_eq_single (a6 (al x₀ y₀ q1))]
        · rw[dL];simp only[↓reduceIte,q8]
          split_ifs <;> ring
        · intro Q _ hne;rw[dL];simp[hne.symm]
        · intro hn;exact absurd qg hn
      · have qm:bb A B (a6 (al x₀ y₀ q1))=0:=by
         by_contra hne;exact qg (hS _ hQne hne)
        rw[qm,mZ0];symm
        refine Finset.sum_eq_zero fun Q hQ => ?_
        have hne:a6 (al x₀ y₀ q1) ≠ Q:=fun h=>qg (h ▸ hQ)
        rw[dL];simp[hne]
  · rw[ac v hv]
    change aK a b aa+_ =S.sum (fun Q=>bb A B Q*(ba Q aa + -ba 0 aa))
    rw[q3 aa (Or.inr rfl)];have hne:co ≠ aa:=aB _ _ _
    have qi:(((2:ℤ) • (single co 1-single aa 1):a3.Point →₀ ℤ)) aa = -2:=by
     simp[ak hne]
    change aK a b aa + -((r:ℤ)*(((2:ℤ) • (single co 1-single aa 1):a3.Point →₀ ℤ)) aa)=bb A B 0
    rw[qi];linarith
 have qe:S.sum (fun Q=>bb A B Q • (ba Q-ba 0)) ∈ a3.principalSubgroup:=by
  rw[← q9]
  exact sub_mem (bu a b hab)
   (zsmul_mem (bu X 0 _) r)
 let π : a3.degZeroSubgroup →+ a3.Jacobian:=QuotientAddGroup.mk' _
 have q6:S.sum (fun Q=>bb A B Q • bm Q) = π ⟨S.sum (fun Q=>bb A B Q • (ba Q-ba 0)),by
   rw[← q9]
   exact sub_mem (aF a b hab)
    (zsmul_mem (aF X 0 _) r)⟩:=by
  symm
  have:(⟨S.sum (fun Q=>bb A B Q • (ba Q-ba 0)),
    (by rw[← q9];exact sub_mem (aF a b hab) (zsmul_mem (aF X 0 _) r))⟩ :
   a3.degZeroSubgroup)=S.sum (fun Q=>bb A B Q • (⟨ba Q-ba 0,by
     obtain ⟨P₁,P₂,h⟩:=b3 Q;rw[dd h,ds]
     change a3.divisorDeg _=0;simp[map_sub,map_add,a3.deg_single]⟩ : a3.degZeroSubgroup)):=by
   ext P;simp
  rw[this,map_sum];exact fG rfl fun Q _=>map_zsmul π _ _
 rw[q6];exact (qZ _).mpr qe
lemma g6 (Q:a5.Point):bm (-Q) = -bm Q:=by
 classical
 rcases Q with _ | @⟨u₀,v₀,hv₀'⟩
 · change bm (-0) = -bm 0;simp[e6]
 have hv₀:=(ai u₀ v₀).mp hv₀';change bm (-aI u₀ v₀ hv₀) = -bm (aI u₀ v₀ hv₀);let A:Px:=X-C u₀
 let a:Px:=C (-I)*(X-C I)^2-C u₀*X
 have q8:A^2-(0:Px)^2*gE ≠ 0:=by simp[A,xN u₀]
 have q1:a.natDegree=2:=by
  have:a=C (-I)*X^2+C (-2-u₀)*X+C I:=by
   dsimp only[a];rw[sub_sq,show C I^2=C (-1) by rw[← map_pow,I_sq]]
   have qe:C (-I)*C I=C 1:=by
    rw[← C_mul];congr 1;linear_combination -I_sq
   calc C (-I)*(X^2-2*X*C I+C (-1))-C u₀*X
           = C (-I)*X^2+(-2*(C (-I)*C I)-C u₀)*X +C (-I)*C (-1):=by ring
     _=C (-I)*X^2+C (-2-u₀)*X+C I:=by
      rw[qe,← C_mul];simp only[map_sub,map_neg,map_one,map_ofNat,mul_neg,mO,neg_neg]
  rw[this];compute_degree
  · exact g0.mpr cN
  · norm_num
 have q5:a ≠ 0:=fun h=>by simp[h] at q1
 have hab:a^2-(0:Px)^2*fC ≠ 0:=by simp[q5]
 have qc:∀ x y:ℂ,y^2=x^5+x → x ≠ 0 → a.eval x+(0:Px).eval x*y =
   x^1*(A.eval (aD x)+(0:Px).eval (aD x)*b4 x y):=by
  intro x y _ hx;simp only[a,A,aD,eS,eV,eC,eW,eX,eZ,zM0,aZ,pow_one];field_simp[hx]
 have qd:a.eval 0 ≠ 0:=by
  have:a.eval 0=I:=by
   simp only[a,eS,eV,eC,eW,eX];rw[zero_sub,nQ,I_sq];ring
  rw[this];exact cN
 have h0:aK a 0 co-2*(1:ℤ)=bb A 0 0:=by
  rw[show aK a 0 co=0 from b9 hab (by norm_num)
   (by simp[w0 2 qd])]
  simp[bb,A,natDegree_pow]
 have q7:aK a 0 aa+2*(1:ℤ)=bb A 0 0:=by
  simp[aK,aa,polyOrd,a3,q1,bb,A,natDegree_pow]
 have qb:bb A 0 0 = -2:=by simp[bb,A,natDegree_pow]
 let P:=aI u₀ v₀ hv₀;let S:Finset a5.Point:=if v₀=0 then {P} else {P,-P}
 have hS0:(0:a5.Point) ∉ S:=by
  dsimp only[S];split_ifs <;> simp[P,aI]
 have hS:∀ Q:a5.Point,Q ≠ 0 → bb A 0 Q ≠ 0 → Q ∈ S:=by
  intro Q _ heQ;rcases Q with _ | @⟨u,v,hv'⟩
  · exact absurd rfl ‹_›
  have hu:u=u₀:=by
   by_contra hne;exact heQ (cn hv' (by simp[A,s0.mpr hne]))
  subst hu;have hv:=(ai u v).mp hv';dsimp only[S];split_ifs with hv0
  · subst hv0;have:v=0:=(wZ (by norm_num:2 ≠ 0)).mp (by simpa [← hv₀] using hv)
    subst this;simp[P,aI]
  · rcases qE.mp (hv.trans hv₀.symm) with rfl | rfl
    · exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem (fS.mpr ?_)
      dsimp only[P];rw[bn];rfl
 by_cases hv0:v₀=0
 · subst hv0
   have qa : -P=P:=by rw[bn];exact aC rfl (by norm_num)
   have q4:bb A 0 P=2:=by
    simp[bb,P,aI,A,rootMultiplicity_X_sub_C_pow]
   have hp:=di (r:=1) q8 hab qc h0 q7 S hS0 hS
    (by simp[S,q4,qb])
   simp only[S,↓reduceIte,fQ,q4] at hp;rw[qa];rw[zM] at hp;exact eq_neg_of_add_eq_zero_left hp
 · have hne:P ≠ -P:=fun h=>hv0 (by rw[bn] at h;linear_combination (cr h).2/2)
   have q3:∀ (v₁:ℂ) (hv₁:v₁^2=u₀^3+4*u₀^2+2*u₀),v₁ ≠ 0 →
    bb A 0 (aI u₀ v₁ hv₁)=1:=fun v₁ hv₁ hv₁0=>by
    have hk:A.rootMultiplicity u₀=1:=rX
    have hd:A /ₘ (X-C u₀)^1=1:=by
     rw[pow_one];have h2:=modByMonic_add_div A A
     rw[(modByMonic_eq_zero_iff_dvd (monic_X_sub_C u₀)).mpr dvd_rfl,zA] at h2
     exact mL (xN u₀) (by rw[h2,mO])
    unfold bb aI;simp only[hv₁0,↓reduceIte,show A ≠ 0 from xN u₀,hk,pow_one]
    rw[pow_one] at hd;rw[hd,zero_divByMonic];simp
   have q4:bb A 0 P=1:=q3 v₀ hv₀ hv0
   have q6:bb A 0 (-P)=1:=by rw[bn];exact q3 (-v₀) _ (g0.mpr hv0)
   have q9:S.sum (fun Q=>bb A 0 Q)+bb A 0 0=0:=by
    simp only[S,hv0,↓reduceIte,Finset.sum_pair hne,q4,q6,qb];norm_num
   have hp:=di (r:=1) q8 hab qc h0 q7 S hS0 hS q9
   simp only[S,hv0,↓reduceIte,Finset.sum_pair hne,q4,q6,one_zsmul] at hp
   exact eq_neg_of_add_eq_zero_right hp
lemma gH (m c:ℂ) :
 let A:Px := -(C m*X+C c)
 ∀ (S:Finset a5.Point),(0:a5.Point) ∉ S → (∀ Q:a5.Point,Q ≠ 0 → bb A 1 Q ≠ 0 → Q ∈ S) →
  S.sum (fun Q=>bb A 1 Q)=3 →
  S.sum (fun Q=>bb A 1 Q • bm Q)=0:=by
 intro A S hS0 hS hdeg;let a:Px:=C (I*m)*X*(X-C I)^2-C c*X^2;let b:Px:=C z8*(X-C I)
 have q1:(A^2-(1:Px)^2*gE).natDegree=3:=by
  have qa:(A^2).natDegree ≤ 2:=by
   rw[natDegree_pow];dsimp only[A];rw[nG]
   have:(C m*X+C c).natDegree ≤ 1:=by compute_degree
   omega
  have hg:((1:Px)^2*gE).natDegree=3:=by simp[bM]
  rw[sub_eq_add_neg,natDegree_add_eq_right_of_natDegree_lt (by rw[nG,hg];omega),nG,hg]
 have q9:A^2-(1:Px)^2*gE ≠ 0:=fun h=>by rw[h] at q1;simp at q1
 have qc:(a^2).natDegree ≤ 6:=by
  rw[natDegree_pow];have h1:(X-C I).natDegree=1:=natDegree_X_sub_C _
  have:a.natDegree ≤ 3:=by
   dsimp only[a]
   refine (natDegree_sub_le _ _).trans (max_le ?_ ((nM _ _).trans (by simp)))
   refine (nK.trans ?_)
   rw[natDegree_pow,h1];have:(C (I*m)*X).natDegree ≤ 1:=by compute_degree
   omega
  omega
 have q4:(b^2*fC).natDegree=7:=by
  have hb1:b.natDegree=1:=by dsimp only[b];rw[natDegree_C_mul aQ,natDegree_X_sub_C]
  have q5:b ≠ 0:=fun h=>by simp[h] at hb1
  rw[nU (w0 2 q5) bX,natDegree_pow,hb1,bG]
 have q3:(a^2-b^2*fC).natDegree=7:=by
  rw[sub_eq_add_neg,natDegree_add_eq_right_of_natDegree_lt (by rw[nG,q4];omega),nG,q4]
 have hab:a^2-b^2*fC ≠ 0:=fun h=>by simp[h] at q3
 have qg:∀ x y:ℂ,y^2=x^5+x → x ≠ 0 → a.eval x+b.eval x*y =
   x^2*(A.eval (aD x)+(1:Px).eval (aD x)*b4 x y):=by
  intro x y _ hx;simp only[a,b,A,aD,b4,eS,eD,eG,eV,eC,eX,eW,eO,oM];field_simp[hx];ring
 have qb:bb A 1 0 = -3:=by simp only[bb,q1];norm_num
 have q7:(a^2-b^2*fC).rootMultiplicity 0=1:=by
  let q:Px:=X*(C (I*m)*(X-C I)^2-C c*X)^2 - b^2*(X^4+1)
  have q6:a^2-b^2*fC=(X-C 0)*q:=by
   simp only[C_0,sub_zero];dsimp only[q,a,fC];ring
  have qe:q.eval 0 ≠ 0:=by
   have:q.eval 0 = -(z8 * -I)^2:=by simp[q,b]
   rw[this,g0];exact w0 2 (m0 aQ (g0.mpr cN))
  rw[q6,rootMultiplicity_mul (by rwa[← q6]),rX,rZ qe]
 have h0:aK a b co-2*(2:ℤ)=bb A 1 0:=by
  have qf:aK a b co=1:=by simp[aK,co,al,polyOrd,a3,q7]
  rw[qf,qb];norm_num
 have q8:aK a b aa+2*(2:ℤ)=bb A 1 0:=by
  have qd:aK a b aa = -7:=by
   simp[aK,aa,polyOrd,a3,q3]
  rw[qd,qb];norm_num
 exact di (r:=2) q9 hab qg h0 q8 S hS0 hS (by omega)
noncomputable def gw:a5.Point →+ a3.Jacobian where
 toFun:=bm
 map_zero':=e6
 map_add' P₁ P₂:=by
  classical
  rcases P₁ with _ | @⟨u₁,v₁,h₁'⟩
  · change bm (0+P₂)=bm 0+bm P₂;simp[e6]
  rcases P₂ with _ | @⟨u₂,v₂,h₂'⟩
  · change bm (_+0)=bm _+bm 0;simp[e6]
  have h₁:=(ai u₁ v₁).mp h₁';have h₂:=(ai u₂ v₂).mp h₂'
  change bm (aI u₁ v₁ h₁+aI u₂ v₂ h₂) =bm (aI u₁ v₁ h₁)+bm (aI u₂ v₂ h₂)
  have hline:∀ (m c u₃ v₃:ℂ) (h₃:v₃^2=u₃^3+4*u₃^2+2*u₃),v₁=m*u₁+c → v₂=m*u₂+c → v₃=m*u₃+c →
   (C m*X+C c)^2-gE = -(X-C u₁)*(X-C u₂)*(X-C u₃) →
   bm (aI u₁ v₁ h₁)+bm (aI u₂ v₂ h₂)+bm (aI u₃ v₃ h₃)=0:=by
   intro m c u₃ v₃ h₃ hl₁ hl₂ hl₃ hfac;let A:Px := -(C m*X+C c)
   have hN:A^2-(1:Px)^2*gE = -(X-C u₁)*(X-C u₂)*(X-C u₃):=by
    rw[← hfac];dsimp only[A];ring
   have hN_ne:A^2-(1:Px)^2*gE ≠ 0:=by
    rw[hN]
    exact m0 (m0 (g0.mpr (xN _)) (xN _))
     (xN _)
   let Q₁:=aI u₁ v₁ h₁;let Q₂:=aI u₂ v₂ h₂;let Q₃:=aI u₃ v₃ h₃;let M:Multiset a5.Point:={Q₁,Q₂,Q₃}
   let S:Finset a5.Point:=M.toFinset
   have hord_eq:∀ Q:a5.Point,Q ≠ 0 → bb A 1 Q=(M.count Q:ℤ):=by
    intro Q hQne;rcases Q with _ | @⟨u,v,hv'⟩
    · exact absurd rfl hQne
    have hv:=(ai u v).mp hv'
    have hrm:(A^2-(1:Px)^2*gE).rootMultiplicity u =(({u₁,u₂,u₃} : Multiset ℂ).count u):=by
     rw[hN,show -(X-C u₁)*(X-C u₂)*(X-C u₃) =
       C (-1)*((X-C u₁)*(X-C u₂)*(X-C u₃)) by simp only[map_neg,map_one];ring,
      rootMultiplicity_mul (by
       refine m0 (by simp) (m0 (m0
        (xN _) (xN _)) (xN _))),
      rootMultiplicity_C,zA,
      rootMultiplicity_mul (m0 (m0 (xN _)
       (xN _)) (xN _)),
      rootMultiplicity_mul (m0 (xN _) (xN _))]
     have hc1:∀ a:ℂ,(X-C a).rootMultiplicity u=if u=a then 1 else 0:=fun a=>by
      split_ifs with h
      · subst h;exact rX
      · exact rZ (by simp[s0.mpr h])
     rw[hc1,hc1,hc1];simp only[Multiset.insert_eq_cons,Multiset.count_cons,Multiset.count_singleton]
     split_ifs <;> omega
    have hcnt:M.count (aI u v hv) =if v=m*u+c then ({u₁,u₂,u₃} : Multiset ℂ).count u else 0:=by
     have hiff:∀ (a b:ℂ) (hb:b^2=a^3+4*a^2+2*a),b=m*a+c → (aI u v hv=aI a b hb ↔ v=m*u+c ∧ u=a):=by
      intro a b hb hbl;constructor
      · intro h;rcases cr h with ⟨rfl,rfl⟩;exact ⟨hbl,rfl⟩
      · rintro ⟨hvl,rfl⟩;exact aC rfl (hvl.trans hbl.symm)
     simp only[M,Q₁,Q₂,Q₃,Multiset.insert_eq_cons,Multiset.count_cons,
      Multiset.count_singleton,hiff u₁ v₁ h₁ hl₁,hiff u₂ v₂ h₂ hl₂,hiff u₃ v₃ h₃ hl₃]
     by_cases hvl:v=m*u+c <;> simp[hvl]
    change bb A 1 (aI u v hv)=(M.count (aI u v hv):ℤ);rw[hcnt]
    by_cases hv0:v=0
    · subst hv0;simp only[bb,aI,↓reduceIte,hrm]
      by_cases hvl:(0:ℂ)=m*u+c
      · simp[hvl]
      · simp only[hvl,↓reduceIte]
        have hne0:(A^2-(1:Px)^2*gE).eval u ≠ 0:=by
         have:(A^2-(1:Px)^2*gE).eval u=(m*u+c)^2:=by
          simp only[A,eS,eW,eG,eD,eV,eC,eX,eO,cd,← hv];ring
         rw[this];exact w0 2 (Ne.symm hvl)
        have h0:=rZ hne0;rw[hrm] at h0;rw[h0]
    · have hk0:(1:Px).rootMultiplicity u=0:=rZ (by simp)
      have hmin:(if A=0 then (1:Px).rootMultiplicity u
       else if (1:Px)=0 then A.rootMultiplicity u
       else min (A.rootMultiplicity u) ((1:Px).rootMultiplicity u))=0:=by
       have h10:(1:Px) ≠ 0:=one_ne_zero
       by_cases hA0:A=0 <;> simp[hA0,h10,hk0]
      simp only[bb,aI,hv0,↓reduceIte,hmin,pow_zero,divByMonic_one,eO,oM]
      have hev:A.eval u+v=v-(m*u+c):=by simp[A];ring
      rw[hev]
      by_cases hvl:v=m*u+c
      · have hrm':(A^2-gE).rootMultiplicity u=({u₁,u₂,u₃} : Multiset ℂ).count u:=by simpa using hrm
        simp[hvl,hrm']
      · simp[s0.mpr hvl,hvl]
   have hS0:(0:a5.Point) ∉ S:=by
    simp[S,M,Q₁,Q₂,Q₃,aI]
   have hS_mem:∀ Q:a5.Point,Q ≠ 0 → bb A 1 Q ≠ 0 → Q ∈ S:=fun Q hQ he=>by
    rw[hord_eq Q hQ] at he;exact mT.mpr (Multiset.count_pos.mp (by omega))
   have hdeg:S.sum (fun Q=>bb A 1 Q)=3:=by
    have:S.sum (fun Q=>bb A 1 Q)=S.sum (fun Q=>(M.count Q:ℤ)) :=
     fG rfl fun Q hQ=>hord_eq Q (fun h=>hS0 (h ▸ hQ))
    rw[this,← Nat.cast_sum,Multiset.toFinset_sum_count_eq];simp[M]
   have hz:=gH m c S hS0 hS_mem hdeg
   have hsum_eq:S.sum (fun Q=>bb A 1 Q • bm Q) =bm Q₁+bm Q₂+bm Q₃:=by
    have:S.sum (fun Q=>bb A 1 Q • bm Q) =S.sum (fun Q=>M.count Q • bm Q) :=fG rfl fun Q hQ=>by
      rw[hord_eq Q (fun h=>hS0 (h ▸ hQ)),natCast_zsmul]
    rw[this,← Finset.sum_multiset_map_count];simp[M,aA]
   rwa[← hsum_eq]
  by_cases hu:u₁=u₂
  · subst hu
    by_cases hv:v₁ = -v₂
    · have hneg:aI u₁ v₂ h₂ = -aI u₁ v₁ h₁:=by rw[bn];exact aC rfl (by linear_combination hv)
      rw[hneg,add_neg_cancel,e6,g6,add_neg_cancel]
    · have hv_eq:v₁=v₂:=(qE.mp (h₁.trans h₂.symm)).resolve_right hv
      have hPeq:aI u₁ v₂ h₂=aI u₁ v₁ h₁:=aC rfl hv_eq.symm
      have hv1:v₁ ≠ 0:=fun h0=>hv (by rw[← hv_eq,h0];norm_num)
      rw[hPeq];obtain ⟨h₃,h2P⟩:=bv h₁ hv1;rw[h2P];set m:=(3*u₁^2+8*u₁+2)/(2*v₁);set c:=v₁-m*u₁
      set u₃:=m^2-4-2*u₁;set v₃ := -(m*(u₁-u₃)-v₁)
      have h₃':v₃^2=u₃^3+4*u₃^2+2*u₃:=by dsimp only[v₃];linear_combination h₃
      have hfac:(C m*X+C c)^2-gE = -(X-C u₁)*(X-C u₁)*(X-C u₃):=by
       have hc1:m^2-4=2*u₁+u₃:=by dsimp only[u₃];ring
       have hc2:2*m*c-2 = -(u₁^2+2*u₁*u₃):=by
        dsimp only[c,u₃,m];field_simp[hv1];ring
       have hc3:c^2=u₁^2*u₃:=by
        dsimp only[c,u₃,m];field_simp[hv1];linear_combination 4*v₁^2*h₁
       unfold gE
       ext n
       have hpoly:(C m*X+C c)^2-(X^3+C 4*X^2+C 2*X) - (-(X-C u₁)*(X-C u₁)*(X-C u₃)) =
        C (m^2-4-(2*u₁+u₃))*X^2 +
        C (2*m*c-2+(u₁^2+2*u₁*u₃))*X +
        C (c^2-u₁^2*u₃):=by
        simp only[map_add,map_sub,map_mul,map_pow,map_ofNat];ring
       have hz:(C m*X+C c)^2-(X^3+C 4*X^2+C 2*X) - (-(X-C u₁)*(X-C u₁)*(X-C u₃))=0:=by
        rw[hpoly,show m^2-4-(2*u₁+u₃)=0 by linear_combination hc1,
         show 2*m*c-2+(u₁^2+2*u₁*u₃)=0 by linear_combination hc2,
         show c^2-u₁^2*u₃=0 by linear_combination hc3];simp
       exact gC (fun p=>p.coeff n) (sZ.mp hz)
      have hz:=hline m c u₃ v₃ h₃' (by dsimp[c];ring) (by rw[← hv_eq];dsimp[c];ring)
       (by dsimp[v₃,c];ring) hfac
      rw[hPeq] at hz
      have hneg3:aI u₃ (m*(u₁-u₃)-v₁) h₃ = -aI u₃ v₃ h₃':=by
       rw[bn];exact aC rfl (by dsimp[v₃];ring)
      change bm (aI u₃ (m*(u₁-u₃)-v₁) h₃)=_;rw[hneg3,g6]
      exact eq_of_sub_eq_zero (by rw[← neg_eq_zero,← hz];module)
  · obtain ⟨h₃,hadd⟩:=bg h₁ h₂ hu;rw[hadd];have hsub:u₁-u₂ ≠ 0:=s0.mpr hu;set m:=(v₁-v₂)/(u₁-u₂)
    set c:=v₁-m*u₁;set u₃:=m^2-4-u₁-u₂;set v₃ := -(m*(u₁-u₃)-v₁)
    have h₃':v₃^2=u₃^3+4*u₃^2+2*u₃:=by dsimp only[v₃];linear_combination h₃
    have hl₂:v₂=m*u₂+c:=by dsimp only[c,m];field_simp[hsub];ring
    have hfac:(C m*X+C c)^2-gE = -(X-C u₁)*(X-C u₂)*(X-C u₃):=by
     have hc1:m^2-4-(u₁+u₂+u₃)=0:=by dsimp only[u₃];ring
     have hc2:2*m*c-2+(u₁*u₂+u₁*u₃+u₂*u₃)=0:=by
      dsimp only[c,u₃,m];field_simp[hsub];linear_combination (u₁-u₂)*(h₁-h₂)
     have hc3:c^2-u₁*u₂*u₃=0:=by
      dsimp only[c,u₃,m];field_simp[hsub];linear_combination -u₂*(u₁-u₂)*h₁+u₁*(u₁-u₂)*h₂
     unfold gE
     have hpoly:(C m*X+C c)^2-(X^3+C 4*X^2+C 2*X) - (-(X-C u₁)*(X-C u₂)*(X-C u₃)) =
      C (m^2-4-(u₁+u₂+u₃))*X^2 +
      C (2*m*c-2+(u₁*u₂+u₁*u₃+u₂*u₃))*X +
      C (c^2-u₁*u₂*u₃):=by
      simp only[map_add,map_sub,map_mul,map_pow,map_ofNat];ring
     exact sZ.mp (by rw[hpoly,hc1,hc2,hc3];simp)
    have hz:=hline m c u₃ v₃ h₃' (by dsimp[c];ring) hl₂ (by dsimp[v₃,c];ring) hfac
    have hneg3:aI u₃ (m*(u₁-u₃)-v₁) h₃ = -aI u₃ v₃ h₃':=by
     rw[bn];exact aC rfl (by dsimp[v₃];ring)
    change bm (aI u₃ (m*(u₁-u₃)-v₁) h₃)=_;rw[hneg3,g6]
    exact eq_of_sub_eq_zero (by rw[← neg_eq_zero,← hz];module)
lemma fw:IsPullback a3 a5 a6 gw:=by
 intro Q P₁ P₂ R₁ R₂ D hQ h0 hD;change bm Q=qM D;unfold bm dr;apply gC qM;apply Subtype.ext;ext P
 change (ba Q-ba 0) P=D.1 P;rw[hD,dd hQ,dd h0,sub_sub]
lemma eM (k:ℕ) {D:a3.Point →₀ ℤ}
 (hD:D ∈ a3.principalSubgroup) :
 D.mapDomain (aj^k) ∈ a3.principalSubgroup:=by
 let L:(a3.Point →₀ ℤ) →+ (a3.Point →₀ ℤ) :=mapDomain.addMonoidHom (aj^k:Perm a3.Point)
 change L D ∈ a3.principalSubgroup
 refine AddSubgroup.closure_induction (p:=fun D _=>L D ∈ a3.principalSubgroup)
  ?_ (by rw[map_zero];exact zero_mem _)
  (fun _ _ _ _ h1 h2=>by rw[map_add];exact add_mem h1 h2)
  (fun _ _ h1=>by rw[map_neg];exact neg_mem h1) hD
 rintro D ⟨a,b,hN,hDeq⟩
 have q3:∀ m:ℕ,∃ a' b':Px,a'^2-b'^2*fC ≠ 0 ∧ ∀ P,aK a b (a4^[m] P)=aK a' b' P:=by
  intro m;induction m with
  | zero=>exact ⟨a,b,hN,fun _=>rfl⟩
  | succ m ih =>
   rcases ih with ⟨p,q,hpq,hP⟩
   exact ⟨_,_,(dJ p q hpq aa).1,fun P=>by rw[Function.iterate_succ_apply,hP,(dJ p q hpq P).2]⟩
 obtain ⟨a',b',hN',q1⟩:=q3 (7*k)
 refine AddSubgroup.subset_closure ⟨a',b',hN',fun P => ?_⟩
 let e:Perm a3.Point:=aj^k
 have hm:(D.mapDomain e) (e (e.symm P))=D (e.symm P) :=
  Finsupp.mapDomain_apply e.injective D (e.symm P)
 rw[eY] at hm;change (D.mapDomain e) P=aK a' b' P;rw[hm,hDeq,← q1];congr 1
 have q4:∀ m:ℕ,∀ Q,((aj⁻¹ : Perm a3.Point)^m) Q=a4^[7*m] Q:=by
  intro m;induction m with
  | zero=>intro Q;rfl
  | succ m ih =>
   intro Q;rw[pS,Perm.mul_apply,ih];change a4^[7] (a4^[7*m] Q)=_
   rw[← Function.iterate_add_apply];congr 1;ring
 change (e⁻¹) P=_;dsimp only[e];rw[← inv_pow];exact q4 k P
noncomputable def e7 (k:ℕ):a3.Jacobian →+ a3.Jacobian :=
 QuotientAddGroup.lift (a3.principalSubgroup.comap a3.degZeroSubgroup.subtype)
  { toFun:=fun D=>qM ⟨D.1.mapDomain (aj^k),by
    change (D.1.mapDomain (aj^k)).sum (fun _ n=>n)=0
    rw[Finsupp.sum_mapDomain_index (fun _=>rfl) (fun _ _ _=>rfl)]
    exact D.2⟩
    map_zero':=(qZ _).mpr (by
     change (0:a3.Point →₀ ℤ).mapDomain (aj^k) ∈ a3.principalSubgroup
     simp)
    map_add':=fun D₁ D₂=>by
     let π:=QuotientAddGroup.mk' (a3.principalSubgroup.comap a3.degZeroSubgroup.subtype)
     refine (gC π ?_).trans (map_add π _ _)
     apply Subtype.ext;ext;simp[Finsupp.mapDomain_add] }
  (fun D hD=>(qZ _).mpr (eM k hD))
lemma dt (k:ℕ) (P:a3.Point) :
 e7 k (ag P)=ag (a4^[k] P):=by
 have q1:∀ m Q,((aj:Perm a3.Point)^m) Q=a4^[m] Q:=by
  intro m;induction m with
  | zero=>intro _;rfl
  | succ m ih=>intro Q;rw[pS,Perm.mul_apply,ih,Function.iterate_succ_apply'];rfl
 have q3:((aj:Perm a3.Point)^k) aa=aa:=by
  rw[q1];induction k with
  | zero=>rfl
  | succ m ih=>rw[Function.iterate_succ_apply',ih];rfl
 unfold e7 ag dr;change qM _=qM _;congr 1;ext Q
 simp[Finsupp.mapDomain_sub,Finsupp.mapDomain_single,q3,q1]
noncomputable def iD:a5.Point →+ a3.Jacobian :=(e7 6).comp gw
lemma h9:IsPullback a3 a5 am iD:=by
 intro Q P₁ P₂ R₁ R₂ D hQ h0 hD;let e:Perm a3.Point:=aj*aj
 have q5:∀ P,((aj:Perm a3.Point)^6) P=e.symm P:=fun P=>by
  have:e (a4^[6] P)=P:=by
   change a4^[2] (a4^[6] P)=P;rw[← Function.iterate_add_apply];exact cF P
  exact e.injective (by rw[e.apply_symm_apply];exact this)
 have q4:∀ {Q₀ A B},IsDegree2Fiber am Q₀ A B → IsDegree2Fiber a6 Q₀ (e A) (e B):=by
  intro Q₀ A B h
  have q3:∀ S:Set a3.Point,am ⁻¹' {Q₀} = S → a6 ⁻¹' {Q₀} = e '' S:=by
   intro S hS;ext P;simp only[sP,sI,Set.mem_image]
   exact ⟨fun hP=>⟨e.symm P,by rw[← hS];simpa [am,
     (show a4 (a4 (e.symm P))=P from e.apply_symm_apply P)] using hP,e.apply_symm_apply P⟩,
    fun ⟨R,hR,hP⟩=>by subst hP;have:R ∈ am ⁻¹' {Q₀}:=hS ▸ hR;exact this⟩
  rcases h with ⟨rfl,hs⟩ | ⟨hne,hp⟩
  · exact Or.inl ⟨rfl,by simpa using q3 _ hs⟩
  · exact Or.inr ⟨e.injective.ne hne,by simpa [Set.image_pair] using q3 _ hp⟩
 let Dφ : a3.degZeroSubgroup :=⟨single (e P₁) 1+single (e P₂) 1 - single (e R₁) 1-single (e R₂) 1,
   by change a3.divisorDeg _=0;simp[map_sub,map_add,a3.deg_single]⟩
 change e7 6 (gw Q)=qM D;rw[fw Q (e P₁) (e P₂) (e R₁) (e R₂) Dφ (q4 hQ) (q4 h0) rfl]
 change qM _=qM D;congr 1;ext P;have q1:(aj^6:Perm a3.Point)=e.symm:=Equiv.ext q5
 simp[Dφ,hD,Finsupp.mapDomain_sub,Finsupp.mapDomain_add,Finsupp.mapDomain_single,q1]
lemma gN (Q:a5.Point):cU (gw Q)=(2:ℤ) • Q:=by
 obtain ⟨P₁,P₂,q1⟩:=b3 Q
 have h1:a6 P₁=Q:=by
  rcases q1 with ⟨_,hs⟩ | ⟨_,hp⟩
  · change P₁ ∈ a6 ⁻¹' {Q};rw[hs];rfl
  · change P₁ ∈ a6 ⁻¹' {Q};rw[hp];exact Set.mem_insert P₁ _
 have h2:a6 P₂=Q:=by
  rcases q1 with ⟨rfl,_⟩ | ⟨_,hp⟩
  · exact h1
  · change P₂ ∈ a6 ⁻¹' {Q};rw[hp];exact Set.mem_insert_of_mem P₁ rfl
 change cU (bm Q)=_;rw[eh q1,map_sub,map_add,cq,cq,cq,h1,h2,bK,sub_zero,zM]
lemma gO (P:a3.Point):am P+am (bi P)=0:=by
 rcases P with ⟨x,y,h'⟩ | ⟨v,hv⟩
 · have hy:y^2=x^5+x:=by simpa [a3,ab] using h'
   by_cases hx:x=0
   · subst hx;have hy0:y=0:=(wZ (by norm_num:2 ≠ 0)).mp (by simpa using hy);subst hy0
     have q4:Genus2Curve.Point.affine 0 0 h'=co:=rfl;rw[q4,show bi co=aa by simp[bi,co,al]]
     simp[am,dn,ct,bK,bf]
   · have hi:bi (al x y hy) =al (-x⁻¹) (I*y/x^3) (bU hy hx):=by simp[bi,al,hx]
     change am (al x y hy)+am (bi (al x y hy))=0;rw[hi];unfold am;simp only[aW]
     rw[av _ (g0.mpr hx),av _ (g0.mpr (g0.mpr (iN hx)))]
     have hc1:(I*y)^2=(-x)^5 + -x:=by
      rw[mW,I_sq,hy];ring
     have hc2:(I*(I*y/x^3))^2=(- -x⁻¹)^5 + - -x⁻¹:=by
      rw[mW,I_sq];have q3:=bU hy hx;linear_combination -q3
     have q1:aI (aD (- -x⁻¹)) (b4 (- -x⁻¹) (I*(I*y/x^3)))
      (ao hc2 (g0.mpr (g0.mpr (iN hx)))) =
      -aI (aD (-x)) (b4 (-x) (I*y)) (ao hc1 (g0.mpr hx)):=by
      rw[bn];refine aC ?_ ?_
      · unfold aD;field_simp[hx];ring_nf;rw[I_sq];ring
      · unfold b4;field_simp[hx];ring_nf;rw[I_sq];ring
     rw[q1,add_neg_cancel]
 · rw[ac v hv];change am aa+am co=0;simp[am,dn,ct,bK,bf]
lemma go {P:a3.Point} (h:bi P=P):P=Rp ∨ P=Rm:=by
 rcases P with ⟨x,y,h'⟩ | ⟨v,hv⟩
 · have hy:y^2=x^5+x:=by simpa [a3,ab] using h'
   by_cases hx:x=0
   · subst hx;simp[bi,aa] at h
   have q1 : -x⁻¹ = x ∧ I*y/x^3=y:=by simpa [bi,hx,al] using h
   have hx2:x^2 = -1:=by have h1:=q1.1;field_simp[hx] at h1;linear_combination -h1
   rcases mZ.mp (show (x-I)*(x+I)=0 by
    linear_combination hx2-I_sq) with h1 | h1
   · have q4:=sZ.mp h1;subst q4
     have h3:(I:ℂ)^3 = -I:=by
      calc I^3=I^2*I:=by ring
        _ = -I:=by rw[I_sq];ring
     have h2:=q1.2;rw[h3] at h2;field_simp[cN] at h2
     have hy0:y=0:=by linear_combination -h2/2
     have hc:(I:ℂ)^5+I=2*I:=by
      calc (I:ℂ)^5+I=I*((I^2)^2+1):=by ring
        _=2*I:=by rw[I_sq];ring
     rw[hy0,hc] at hy;exact (m0 (by norm_num:(2:ℂ) ≠ 0) cN (by simpa using hy.symm)).elim
   · have q3:x = -I:=by linear_combination h1
     subst q3;rcases qE.mp (hy.trans g3.symm) with rfl | rfl
     · exact Or.inl rfl
     · exact Or.inr rfl
 · rw[ac v hv] at h;exact absurd h (aB 0 0 (by norm_num))
lemma gP (Q:a5.Point):cS (gw Q)=0:=by
 rcases Q with _ | @⟨u,v,hv'⟩
 · exact (gC cS (map_zero gw)).trans (map_zero cS)
 have hv:=(ai u v).mp hv';obtain ⟨P₁,P₂,q3⟩:=b3 (aI u v hv);change cS (bm (aI u v hv))=0
 rw[eh q3,map_sub,map_add,cH,cH,cH,show am co=0 by simp[am,dn,bK],sub_zero]
 have q1:P₂=bi P₁:=by
  rcases q3 with ⟨rfl,hs⟩ | ⟨hne,hp⟩
  · have h1:a6 P₁=aI u v hv:=sP.mp (by rw[hs];rfl)
    have:bi P₁ ∈ ({P₁} : Set _):=by rw[← hs];simp[bV,h1]
    exact this.symm
  · have h1:a6 P₁=aI u v hv:=sP.mp (by rw[hp];exact Set.mem_insert P₁ _)
    have q4:bi P₁ ∈ ({P₁,P₂} : Set _):=by rw[← hp];simp[bV,h1]
    rcases q4 with hfix | h2
    · exfalso;rcases go hfix with rfl | rfl
      · rw[h1.symm.trans f9,aO.1] at hp;exact hne (sI.mp (hp ▸ Set.mem_insert_of_mem Rp rfl)).symm
      · rw[h1.symm.trans fa,aO.2.1] at hp;exact hne (sI.mp (hp ▸ Set.mem_insert_of_mem Rm rfl)).symm
    · exact h2.symm
 rw[q1,gO]
lemma e8 (P:a3.Point) :
 a6 (a4^[6] P) = -am P ∧ am (a4^[6] P)=a6 P:=by
 have h4:∀ Q,a4^[4] Q=bs Q:=fun Q=>by
  rcases Q with ⟨x,y,h'⟩ | ⟨v,hv⟩
  · have hy:y^2=x^5+x:=by simpa [a3,ab] using h'
    change a4 (a4 (a4 (a4 (al x y hy)))) =al x (-y) (by rw[nQ];exact hy)
    rw[aW,aW];refine aY (by ring) ?_
    calc I*(I*y)=I^2*y:=by ring
      _ = -y:=by rw[I_sq];ring
  · rw[ac v hv];rfl
 constructor
 · rw[show (6:ℕ)=4+2 by norm_num,Function.iterate_add_apply,h4,dS];rfl
 · change a6 (a4^[2] (a4^[6] P))=a6 P;rw[← Function.iterate_add_apply,cF]
lemma i5 (z:a3.Jacobian):cU (e7 6 z) = -cS z:=by
 obtain ⟨D,rfl⟩:=cc z
 simp only[Finsupp.sum,map_sum,map_zsmul,dt,cq,cH,fun P=>(e8 P).1,zsmul_neg,Finset.sum_neg_distrib]
lemma i6 (z:a3.Jacobian):cS (e7 6 z)=cU z:=by
 obtain ⟨D,rfl⟩:=cc z;simp only[Finsupp.sum,map_sum,map_zsmul,dt,cq,cH,(e8 _).2]
lemma ip (Q:a5.Point):cU (iD Q)=0:=by
 change cU (e7 6 (gw Q))=0;rw[i5,gP,gZ]
lemma iq (Q:a5.Point):cS (iD Q)=(2:ℤ) • Q:=by
 change cS (e7 6 (gw Q))=_;rw[i6,gN]
lemma gU (P:a3.Point) :
 gw (a6 P)=ag P+ag (bi P)-ag co:=by
 obtain ⟨P₁,P₂,q1⟩:=b3 (a6 P);change bm (a6 P)=_
 have hpair:IsDegree2Fiber a6 (a6 P) P (bi P):=by
  by_cases heq:P=bi P
  · refine Or.inl ⟨heq,?_⟩
    rcases q1 with ⟨rfl,hs⟩ | ⟨hne,hp⟩
    · have h1:P=P₁:=sI.mp (hs ▸ rfl);rwa[← h1] at hs
    · exfalso;rcases go heq.symm with rfl | rfl
      · rw[f9,aO.1] at hp
        exact hne ((sI.mp (hp ▸ Set.mem_insert P₁ _)).trans
         (sI.mp (hp ▸ Set.mem_insert_of_mem P₁ rfl)).symm)
      · rw[fa,aO.2.1] at hp
        exact hne ((sI.mp (hp ▸ Set.mem_insert P₁ _)).trans
         (sI.mp (hp ▸ Set.mem_insert_of_mem P₁ rfl)).symm)
  · refine Or.inr ⟨heq,?_⟩
    rcases q1 with ⟨rfl,hs⟩ | ⟨hne,hp⟩
    · have h1:P=P₁:=sI.mp (hs ▸ rfl);have h2:bi P=P₁:=sI.mp (hs ▸ (bV P))
      exact absurd (h1.trans h2.symm) heq
    · have h1:P ∈ ({P₁,P₂} : Set _):=hp ▸ rfl;have h2:bi P ∈ ({P₁,P₂} : Set _):=hp ▸ (bV P)
      rw[hp];ext R;simp only[Set.mem_insert_iff,sI]
      rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2
      · exact absurd h2.symm heq
      · rw[h2]
      · rw[h2];tauto
      · exact absurd h2.symm heq
 exact eh hpair
lemma gg (P:a3.Point) :
 a4^[6] (bi (a4 (a4 P)))=bs (bi P):=by
 have q3:∀ {x y:ℂ} (h:y^2=x^5+x),a4^[6] (al x y h)=al (-x) (-I*y)
   (by rw[mW,nQ,I_sq,h];ring):=by
  intro x y h;change a4 (a4 (a4 (a4 (a4 (a4 (al x y h))))))=_;rw[aW,aW,aW]
  refine aY (by ring) ?_
  calc I*(I*(I*y))=I^2*I*y:=by ring
    _ = -I*y:=by rw[I_sq];ring
 rcases P with ⟨x,y,h'⟩ | ⟨v,hv⟩
 · have hy:y^2=x^5+x:=by simpa [a3,ab] using h'
   by_cases hx:x=0
   · subst hx;have hy0:y=0:=(wZ (by norm_num:2 ≠ 0)).mp (by simpa using hy);subst hy0
     change a4^[6] (bi (a4 (a4 co)))=bs (bi co);rw[dn,show bi co=aa by simp[bi,co,al]]
     rfl
   · change a4^[6] (bi (a4 (a4 (al x y hy))))=bs (bi (al x y hy));rw[aW];have q1 : -x ≠ 0:=g0.mpr hx
     have hc1:(I*y)^2=(-x)^5 + -x:=by rw[mW,I_sq,hy];ring
     have q5:bi (al (-x) (I*y) hc1) =al (-(-x)⁻¹) (I*(I*y)/(-x)^3) (bU hc1 q1):=by
      simp[bi,al,q1]
     have q4:bi (al x y hy) =al (-x⁻¹) (I*y/x^3) (bU hy hx):=by
      simp[bi,al,hx]
     rw[q5,q4,q3];refine aY (h₂:=by rw[nQ];exact bU hy hx) (by field_simp[hx]) ?_
     field_simp[hx];ring_nf;rw[I_sq];ring
 · rw[ac v hv];change a4^[6] co=bs co
   rw[co,q3];exact aY (h₂:=by norm_num) (by norm_num) (by norm_num)
lemma dV (z:a3.Jacobian) :
 gw (cU z)+iD (cS z)=(2:ℤ) • z:=by
 have q3:∀ P:a3.Point,gw (a6 P)+iD (am P)=(2:ℤ) • ag P:=fun P=>by
  change gw (a6 P)+e7 6 (gw (a6 (a4 (a4 P))))=_
  rw[gU,gU,map_sub,map_add,dt,dt,dt,show a4^[6] (a4 (a4 P))=P from by
    change a4^[6] (a4^[2] P)=P
    rw[← Function.iterate_add_apply];exact cF P,
   gg,
   show a4^[6] co=co from by
    change (a4^[2] (a4^[2] (a4^[2] co)))=co
    simp[dn],
   eK]
  have q1:=ib;rw[zM] at q1 ⊢
  calc (ag P+ag (bi P)-ag co)+(ag P + -ag (bi P)-ag co)
          = (ag P+ag P)-(ag co+ag co):=by abel
    _=ag P+ag P:=by rw[q1,sub_zero]
 obtain ⟨D,rfl⟩:=cc z;simp only[Finsupp.sum,map_sum,map_zsmul,cq,cH,Finset.smul_sum,← fD]
 refine fG rfl fun P _ => ?_
 rw[← smul_add,q3,smul_comm]
lemma fd {a₁ b₁ a₂ b₂:Px}
 (h₁:a₁^2-b₁^2*fC ≠ 0) (h₂:a₂^2-b₂^2*fC ≠ 0) :
 let a₃:=a₁*a₂+b₁*b₂*fC;let q3:=a₁*b₂+a₂*b₁
 a₃^2-q3^2*fC ≠ 0 ∧ ∀ P:a3.Point,aK a₃ q3 P=aK a₁ b₁ P+aK a₂ b₂ P:=by
 intro a₃ q3
 have q4:a₃^2-q3^2*fC=(a₁^2-b₁^2*fC)*(a₂^2-b₂^2*fC):=by
  dsimp only[a₃,q3];ring
 have h₃:a₃^2-q3^2*fC ≠ 0:=by rw[q4];exact m0 h₁ h₂
 refine ⟨h₃,fun P => ?_⟩
 rcases P with ⟨x₀,y₀,q5⟩ | ⟨v,hv⟩
 · have q1:y₀^2=x₀^5+x₀:=by simpa [a3,ab] using q5
   obtain ⟨x,y,q6,q8,hc,hb⟩:=b7 q1;obtain ⟨hn1,qa⟩:=aG h₁ q1 q6 q8 hc hb
   obtain ⟨hn2,q9⟩:=aG h₂ q1 q6 q8 hc hb;obtain ⟨hn3,qb⟩:=aG h₃ q1 q6 q8 hc hb
   have q7:=bt qb (a8 (ap qa q9) (by
    filter_upwards [hc] with t hct
    simp only[a₃,q3,eD,eV,ab,← hct];ring))
   have hz:((aK a₃ q3 (al x₀ y₀ q1)).toNat:ℤ) =((aK a₁ b₁ (al x₀ y₀ q1)).toNat:ℤ) +
     ((aK a₂ b₂ (al x₀ y₀ q1)).toNat:ℤ):=by exact_mod_cast q7
   rwa[Int.toNat_of_nonneg hn3,Int.toNat_of_nonneg hn1,Int.toNat_of_nonneg hn2] at hz
 · rw[ac v hv];simp only[aK,aa,polyOrd,a3,↓reduceIte];rw[q4,nU h₁ h₂];push_cast;ring
lemma g7 {D:a3.Point →₀ ℤ} (hD:D ∈ a3.principalSubgroup) :
 ∃ a b m:Px,a^2-b^2*fC ≠ 0 ∧ m ≠ 0 ∧ ∀ P:a3.Point,D P=aK a b P-aK m 0 P:=by
 refine AddSubgroup.closure_induction
  (p:=fun D _ => ∃ a b m:Px,a^2-b^2*fC ≠ 0 ∧ m ≠ 0 ∧ ∀ P,D P=aK a b P-aK m 0 P) ?_ ?_ ?_ ?_ hD
 · rintro D ⟨a,b,hN,hDeq⟩
   refine ⟨a,b,1,hN,one_ne_zero,fun P => ?_⟩
   have hc1:aK 1 0 P=0:=by
    rcases P with ⟨x,y,h'⟩ | ⟨v,hv⟩
    · exact b9 (by simp) (by simpa [a3,ab] using h') (by simp)
    · rw[ac v hv];simp[aK,aa,polyOrd]
   rw[hDeq,hc1,sub_zero]
 · exact ⟨1,0,1,by simp,one_ne_zero,fun P=>by simp⟩
 · rintro D₁ D₂ _ _ ⟨a₁,b₁,m₁,h₁,hm₁,hD₁⟩ ⟨a₂,b₂,m₂,h₂,hm₂,hD₂⟩;obtain ⟨h₃,q5⟩:=fd h₁ h₂
   obtain ⟨q9,q3⟩:=fd (a₁:=m₁) (b₁:=0) (a₂:=m₂) (b₂:=0)
    (by simp[hm₁]) (by simp[hm₂])
   refine ⟨_,_,m₁*m₂,h₃,m0 hm₁ hm₂,fun P => ?_⟩
   have q7:aK (m₁*m₂) 0 P=aK m₁ 0 P+aK m₂ 0 P:=by simpa using q3 P
   rw[Finsupp.add_apply,hD₁,hD₂,q5,q7];ring
 · rintro D _ ⟨a,b,m,hN,hm,hDeq⟩;let N:=a^2-b^2*fC
   have q1:a^2-(-b)^2*fC ≠ 0:=by simpa using hN
   obtain ⟨qa,q4⟩:=fd (a₁:=a) (b₁:=b) (a₂:=a) (b₂ := -b) hN q1
   obtain ⟨q8,q6⟩:=fd (a₁:=m) (b₁:=0) (a₂:=a) (b₂ := -b)
    (by simp[hm]) q1
   refine ⟨_,_,N,q8,hN,fun P => ?_⟩
   have hp:aK N 0 P=aK a b P+aK a (-b) P:=by
    have:=q4 P
    have ha:a*a+b*(-b)*fC=N:=by dsimp[N];ring
    have hb:a*(-b)+a*b=0:=by ring
    rwa[ha,hb] at this
   rw[Finsupp.neg_apply,hDeq,q6,hp];ring
lemma cg {D:a3.Point →₀ ℤ} (hD:D ∈ a3.principalSubgroup)
 (qk:∀ (x y:ℂ) (hy:y^2=x^5+x),0 ≤ D (al x y hy)) :
 ∃ a b:Px,a^2-b^2*fC ≠ 0 ∧ ∀ P,D P=aK a b P:=by
 obtain ⟨A,B,M,hN,hM,hDeq⟩:=g7 hD
 have qx:M^2-(0:Px)^2*fC ≠ 0:=by simp[hM]
 have q4:∀ p:Px,(∀ x₀:ℂ,M.rootMultiplicity x₀ ≤ p.rootMultiplicity x₀) → M ∣ p:=by
  intro p hle
  suffices hgen:∀ {K:Px},K ≠ 0 → ∀ (q:Px),
   (∀ x₀:ℂ,K.rootMultiplicity x₀ ≤ q.rootMultiplicity x₀) → K ∣ q from hgen hM p hle
  intro K hK q hle'
  by_cases hq:q=0
  · subst hq;exact dvd_zero K
  revert hle'
  induction hdeg:K.natDegree using Nat.strong_induction_on generalizing K q with
  | h n ih =>
   intro hle'
   by_cases hn:n=0
   · exact (isUnit_iff_degree_eq_zero.mpr
      ((nZ.mp (hdeg.trans hn)).antisymm
       (Nat.WithBot.coe_nonneg.trans (dE hK).ge))).dvd
   · obtain ⟨r,hr⟩:=IsAlgClosed.exists_root K (by rw[dE hK,hdeg];simp[hn])
     have qz:1 ≤ K.rootMultiplicity r:=(rootMultiplicity_pos hK).mpr hr;obtain ⟨qg,q5⟩:=dR.mpr hr
     obtain ⟨qn,q9⟩:=dR.mpr
      ((rootMultiplicity_pos hq).mp (lt_of_lt_of_le Nat.zero_lt_one (qz.trans (hle' r))))
     have q7:qg ≠ 0:=fun h=>hK (by rw[q5,h,mZ0])
     have qd:qn ≠ 0:=fun h=>hq (by rw[q9,h,mZ0])
     have qC:qg.natDegree < n:=by
      have:=nU (xN r) q7;rw[← q5,hdeg,natDegree_X_sub_C] at this;omega
     have ql:∀ x₀,qg.rootMultiplicity x₀ ≤ qn.rootMultiplicity x₀:=fun x₀=>by
      have h1:=hle' x₀
      rw[q5,q9,rootMultiplicity_mul (by rwa[← q5]),rootMultiplicity_mul (by rwa[← q9])] at h1;omega
     rw[q5,q9];exact mul_dvd_mul_left (X-C r) (ih qg.natDegree qC q7 qn qd rfl ql)
 have qe:∀ x₀:ℂ,(A=0 ∨ M.rootMultiplicity x₀ ≤ A.rootMultiplicity x₀) ∧
  (B=0 ∨ M.rootMultiplicity x₀ ≤ B.rootMultiplicity x₀):=by
  intro x₀;set m:=M.rootMultiplicity x₀;obtain ⟨y₀,q1⟩:=af x₀
  by_cases hy0:y₀=0
  · subst hy0
    have qG:aK M 0 (al x₀ 0 q1) ≤ aK A B (al x₀ 0 q1):=by
     have:=qk x₀ 0 q1;rw[hDeq] at this;omega
    have q8:aK M 0 (al x₀ 0 q1)=2*(m:ℤ):=by
     simp[aK,al,polyOrd,d9 _ _,m]
    have qp:aK A B (al x₀ 0 q1)=((A^2-B^2*fC).rootMultiplicity x₀:ℤ):=by
     simp[aK,al,polyOrd,a3]
    have qi:2*m ≤ (A^2-B^2*fC).rootMultiplicity x₀:=by omega
    have qy:fC.rootMultiplicity x₀=1:=bh (by simpa using q1.symm)
    by_cases qf:A=0
    · have qb:B ≠ 0:=fun h=>hN (by simp[qf,h])
      refine ⟨Or.inl qf,Or.inr ?_⟩
      simp only[qf,zero_pow (by norm_num:2 ≠ 0),zero_sub,fk,rootMultiplicity_mul (m0 (w0 2 qb) bX),
       d9 _ _,qy] at qi
      omega
    · by_cases qb:B=0
      · refine ⟨Or.inr ?_,Or.inl qb⟩
        simp only[qb,zero_pow (by norm_num:2 ≠ 0),zM0,sub_zero,d9 _ _] at qi;omega
      · refine ⟨Or.inr ?_,Or.inr ?_⟩
        all_goals
         have qs:(A^2).rootMultiplicity x₀=2*A.rootMultiplicity x₀ :=d9 A 2 x₀
         have qt:(-(B^2*fC)).rootMultiplicity x₀=2*B.rootMultiplicity x₀+1:=by
          rw[fk,rootMultiplicity_mul (m0 (w0 2 qb) bX),d9 _ _,qy]
         have qA:(A^2-B^2*fC).rootMultiplicity x₀ =
          min (2*A.rootMultiplicity x₀) (2*B.rootMultiplicity x₀+1):=by
          rw[sub_eq_add_neg]
          by_cases hlt:2*A.rootMultiplicity x₀ < 2*B.rootMultiplicity x₀+1
          · rw[min_eq_left hlt.le,← qs];exact ej (w0 2 qf) (by rw[qs,qt];exact hlt)
          · have qo:2*B.rootMultiplicity x₀+1 < 2*A.rootMultiplicity x₀:=by omega
            rw[min_eq_right qo.le,aC0,← qt]
            exact ej (g0.mpr (m0 (w0 2 qb) bX)) (by rw[qt,qs];exact qo)
         omega
  · have q3:(-y₀)^2=x₀^5+x₀:=by linear_combination q1
    have qw:aK M 0 (al x₀ y₀ q1) ≤ aK A B (al x₀ y₀ q1):=by
     have:=qk x₀ y₀ q1;rw[hDeq] at this;omega
    have qu:aK M 0 (al x₀ (-y₀) q3) ≤ aK A B (al x₀ (-y₀) q3):=by
     have:=qk x₀ (-y₀) q3;rw[hDeq] at this;omega
    have q8:∀ (y₁:ℂ) (hy₁:y₁^2=x₀^5+x₀),y₁ ≠ 0 → aK M 0 (al x₀ y₁ hy₁)=(m:ℤ):=fun y₁ hy₁ hy₁0=>by
     obtain ⟨k,a₁,b₁,hk,q6,qa,_,hb,qc,_,_⟩ :=dK (a:=M) (b:=0) (g:=fC) (by rwa[ab]) hy₁0 qx
     have qq:k=m:=by simp[hk,hM,m]
     have qj:b₁=0:=by
      have:(X-C x₀)^k*b₁=0:=hb.symm;exact (mZ.mp this).resolve_left (w0 k (xN x₀))
     have qm:a₁.eval x₀ ≠ 0:=fun h0=>qc ⟨h0,by simp[qj]⟩
     unfold aK al polyOrd;rw[qq] at q6;simp only[hy₁0,↓reduceIte,hM,zero_divByMonic,eZ,zM0,aZ]
     rw[← q6,if_pos qm]
    rw[q8 y₀ q1 hy0] at qw;rw[q8 (-y₀) q3 (g0.mpr hy0)] at qu
    obtain ⟨k,a₁,b₁,hk,q6,qa,_,_,qc,_,_⟩ :=dK (a:=A) (b:=B) (g:=fC) (by rwa[ab]) hy0 hN
    have qh:m ≤ k:=by
     by_cases hp:a₁.eval x₀+b₁.eval x₀*y₀ ≠ 0
     · have:aK A B (al x₀ y₀ q1)=(k:ℤ):=by
        simp[aK,al,polyOrd,a3,hy0,← hk,← q6,← qa,hp]
       omega
     · push Not at hp
       have qD:a₁.eval x₀+b₁.eval x₀*(-y₀) ≠ 0:=fun h0 =>
        qc ⟨by linear_combination (hp+h0)/2,
               (mZ.mp (show b₁.eval x₀*y₀=0 by linear_combination (hp-h0)/2)).resolve_right hy0⟩
       have:aK A B (al x₀ (-y₀) q3)=(k:ℤ):=by
        unfold aK al polyOrd;simp only[g0.mpr hy0,↓reduceIte];rw[← hk,← q6,← qa];rw[if_pos qD]
       omega
    constructor
    · by_cases qf:A=0
      · exact Or.inl qf
      · refine Or.inr (qh.trans ?_);rw[hk];split_ifs <;> omega
    · by_cases qb:B=0
      · exact Or.inl qb
      · refine Or.inr (qh.trans ?_);rw[hk];split_ifs <;> omega
 have qF:M ∣ A:=by
  by_cases qf:A=0
  · subst qf;exact dvd_zero M
  · exact q4 A fun x₀=>(qe x₀).1.resolve_left qf
 have qB:M ∣ B:=by
  by_cases qb:B=0
  · subst qb;exact dvd_zero M
  · exact q4 B fun x₀=>(qe x₀).2.resolve_left qb
 rcases qF with ⟨a,rfl⟩;rcases qB with ⟨b,rfl⟩
 have hab:a^2-b^2*fC ≠ 0:=fun h0 =>
  hN (by rw[show (M*a)^2-(M*b)^2*fC=M^2*(a^2-b^2*fC) by ring,h0,mZ0])
 obtain ⟨_,qr⟩:=fd (a₁:=M) (b₁:=0) (a₂:=a) (b₂:=b) qx hab
 refine ⟨a,b,hab,fun P => ?_⟩
 rw[hDeq]
 have h1:aK (M*a) (M*b) P=aK M 0 P+aK a b P:=by simpa using qr P
 linarith
lemma cu {a b:Px} (hN:a^2-b^2*fC ≠ 0)
 (hle:(a^2-b^2*fC).natDegree ≤ 4):b=0 ∧ a ≠ 0 ∧ a.natDegree ≤ 2:=by
 have q4:b=0:=by
  by_contra hb
  have q1:(b^2*fC).natDegree=2*b.natDegree+5:=by
   rw[nU (w0 2 hb) bX,natDegree_pow,bG]
  by_cases ha:a=0
  · simp[ha,q1] at hle
  · have q3:(a^2).natDegree=2*a.natDegree:=natDegree_pow a 2
    have hne:(a^2).natDegree ≠ (-(b^2*fC)).natDegree:=by
     rw[nG,q3,q1];omega
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · rw[sub_eq_add_neg,natDegree_add_eq_right_of_natDegree_lt hlt,nG,q1] at hle;omega
    · rw[sub_eq_add_neg,natDegree_add_eq_left_of_natDegree_lt hlt,q3] at hle
      rw[nG,q3,q1] at hlt;omega
 subst q4
 have ha:a ≠ 0:=fun h=>hN (by simp[h])
 simp only[zero_pow (by norm_num:2 ≠ 0),zM0,sub_zero,natDegree_pow] at hle;exact ⟨rfl,ha,by omega⟩
lemma cW (P₁ P₂:a3.Point) :
 ag P₁+ag P₂=0 ↔ P₂=bs P₁:=by
 refine ⟨fun h => ?_,fun h=>by rw[h,cf]⟩
 let D:a3.Point →₀ ℤ :=single P₁ 1+single P₂ 1-(2:ℤ) • single aa 1
 have q3:D ∈ a3.principalSubgroup:=by
  have q5:D ∈ a3.degZeroSubgroup:=by
   change a3.divisorDeg D=0;simp[D,map_sub,map_add,a3.deg_single]
  have:ag P₁+ag P₂=dr D q5:=by
   unfold ag;rw[d2];apply gC qM;apply Subtype.ext;ext Q;simp only[D,fA,fB,fM,iA,iB,pM,sQ];ring
  rw[this] at h;exact (qZ (⟨D,q5⟩ : a3.degZeroSubgroup)).mp h
 have qc:∀ x y (hy:y^2=x^5+x),0 ≤ D (al x y hy):=fun x y hy=>by
  have hni:al x y hy ≠ aa:=aB _ _ _;simp only[D,fB,fA,fM,iB,iA,pM,ak hni.symm,smul_zero,sub_zero,bY]
  split_ifs <;> omega
 obtain ⟨a,b,hN,hDeq⟩:=cg q3 qc;have qf:=hDeq aa
 have qi:aK a b aa = -((a^2-b^2*fC).natDegree:ℤ):=by
  simp[aK,aa,polyOrd,a3]
 have ql : -2 ≤ D aa:=by
  simp only[D,fB,fA,fM,iB,iA,pM,Finsupp.single_eq_same,sQ,mO,bY]
  split_ifs <;> omega
 have q4:(a^2-b^2*fC).natDegree ≤ 2:=by omega
 obtain ⟨rfl,ha,_⟩:=cu hN (by omega)
 simp only[zero_pow (by norm_num:2 ≠ 0),zM0,sub_zero,natDegree_pow] at q4
 have qk:a.natDegree ≤ 1:=by omega
 by_cases qh:a.natDegree=0
 · have qb:D aa=0:=by
    rw[qf,qi];simp[natDegree_pow,qh]
   have h1:P₁=aa ∧ P₂=aa:=by
    simp only[D,fB,fA,fM,iB,iA,pM,Finsupp.single_eq_same,sQ,mO,bY] at qb
    by_cases qj:P₁=aa <;> by_cases qm:P₂=aa <;> simp_all
   rw[h1.1,h1.2];rfl
 · have ha1:a.natDegree=1:=by omega
   obtain ⟨x₀,hx₀⟩:=IsAlgClosed.exists_root a
    (by rw[dE ha,ha1];norm_num)
   obtain ⟨c,hc⟩:=dR.mpr hx₀
   have q7:c.natDegree=0:=by
    have q9:c ≠ 0:=fun h=>ha (by rw[hc,h,mZ0])
    have:=nU (xN x₀) q9;rw[← hc,ha1,natDegree_X_sub_C] at this;omega
   have q6:c=C (c.coeff 0):=eq_C_of_natDegree_eq_zero q7
   have qe:c.coeff 0 ≠ 0:=fun h=>ha (by rw[hc,q6,h];simp)
   obtain ⟨y₀,q1⟩:=af x₀
   have qa:D=single (al x₀ y₀ q1) 1 +single (bs (al x₀ y₀ q1)) 1-(2:ℤ) • single aa 1:=by
    rw[← fv q1];ext P;rw[hDeq,c9]
    have qd:=(fd (a₁:=X-C x₀) (b₁:=0) (a₂:=C (c.coeff 0)) (b₂:=0)
     (by simp[xN x₀]) (by simp[qe])).2 P
    have qg:aK (C (c.coeff 0)) 0 P=0:=by
     rcases P with ⟨x,y,h'⟩ | ⟨v,hv⟩
     · exact b9 (by simp[qe]) (by simpa [a3,ab] using h')
        (by simp[qe])
     · rw[ac v hv];simp[aK,aa,polyOrd]
    rw[hc,q6];simpa [qg] using qd
   have hsum:single P₁ (1:ℤ)+single P₂ 1 =single (al x₀ y₀ q1) 1+single (bs (al x₀ y₀ q1)) 1:=by
    ext P;have:=gC (fun f:a3.Point →₀ ℤ => f P) qa
    simp only[D,fB,iB] at this;omega
   have q8:P₁=al x₀ y₀ q1 ∨ P₁=bs (al x₀ y₀ q1):=by
    have:=gC (fun f:a3.Point →₀ ℤ => f P₁) hsum
    simp only[fA,iA,bY,↓reduceIte] at this
    by_cases h1:al x₀ y₀ q1=P₁
    · exact Or.inl h1.symm
    · by_cases h2:bs (al x₀ y₀ q1)=P₁
      · exact Or.inr h2.symm
      · simp[h1,h2] at this;omega
   rcases q8 with rfl | rfl
   · have:single P₂ (1:ℤ)=single (bs (al x₀ y₀ q1)) 1:=by
      ext P;have:=gC (fun f:a3.Point →₀ ℤ => f P) hsum
      simp only[fA,iA] at this;omega
     have:=gC (fun f:a3.Point →₀ ℤ => f P₂) this
     simp only[bY,↓reduceIte] at this
     by_cases h2:bs (al x₀ y₀ q1)=P₂
     · exact h2.symm
     · simp[h2] at this
   · have:single P₂ (1:ℤ)=single (al x₀ y₀ q1) 1:=by
      ext P;have:=gC (fun f:a3.Point →₀ ℤ => f P) hsum
      simp only[fA,iA] at this;omega
     have:=gC (fun f:a3.Point →₀ ℤ => f P₂) this
     simp only[bY,↓reduceIte] at this;rw[i4]
     by_cases h2:al x₀ y₀ q1=P₂
     · exact h2.symm
     · simp[h2] at this
lemma gx {x₁ x₂ x₃:ℂ} (h12:x₁ ≠ x₂) (q5:x₁ ≠ x₃) (q6:x₂ ≠ x₃)
 (y₁ y₂ y₃:ℂ) :
 ∃ q:Px,q.natDegree ≤ 2 ∧ q.eval x₁=y₁ ∧ q.eval x₂=y₂ ∧ q.eval x₃=y₃:=by
 let q1:Px:=C (y₁/((x₁-x₂)*(x₁-x₃)))*((X-C x₂)*(X-C x₃))
 let q3:Px:=C (y₂/((x₂-x₁)*(x₂-x₃)))*((X-C x₁)*(X-C x₃))
 let q4:Px:=C (y₃/((x₃-x₁)*(x₃-x₂)))*((X-C x₁)*(X-C x₂))
 have hdeg:∀ a b c:ℂ,(C a*((X-C b)*(X-C c))).natDegree ≤ 2:=fun a b c =>
  (nM _ _).trans (nK.trans (by simp))
 refine ⟨q1+q3+q4,(nL _ _).trans (max_le ((nL _ _).trans
   (max_le (hdeg _ _ _) (hdeg _ _ _))) (hdeg _ _ _)),?_,?_,?_⟩
 · simp[q1,q3,q4,div_mul_cancel₀ _ (m0 (s0.mpr h12) (s0.mpr q5))]
 · simp[q1,q3,q4,div_mul_cancel₀ _ (m0 (s0.mpr h12.symm) (s0.mpr q6))]
 · simp[q1,q3,q4,div_mul_cancel₀ _ (m0 (s0.mpr q5.symm) (s0.mpr q6.symm))]
lemma gh (P₁ P₂ qj:a3.Point) :
 ∃ Q₁ Q₂:a3.Point,ag P₁+ag P₂+ag qj=ag Q₁+ag Q₂:=by
 classical
 rcases P₁ with ⟨x₁,y₁,h₁'⟩ | ⟨v,hv⟩
 · rcases P₂ with ⟨x₂,y₂,h₂'⟩ | ⟨v,hv⟩
   · rcases qj with ⟨x₃,y₃,qt⟩ | ⟨v,hv⟩
     · have h₁:y₁^2=x₁^5+x₁:=by simpa [a3,ab] using h₁'
       have h₂:y₂^2=x₂^5+x₂:=by simpa [a3,ab] using h₂'
       have h₃:y₃^2=x₃^5+x₃:=by simpa [a3,ab] using qt
       let A₁:=al x₁ y₁ h₁;let A₂:=al x₂ y₂ h₂;let q1:=al x₃ y₃ h₃
       change ∃ Q₁ Q₂,ag A₁+ag A₂+ag q1=ag Q₁+ag Q₂
       have qs:(A₂=bs A₁) ∨ (q1=bs A₁) ∨ (q1=bs A₂) ∨ ∃ q:Px,q.natDegree ≤ 2 ∧ ∀ x y (hy:y^2=x^5+x),
          (({A₁,A₂,q1} : Multiset a3.Point).count (al x y hy):ℤ) ≤ aK q (-1) (al x y hy):=by
        by_cases qd:A₂=bs A₁
        · exact Or.inl qd
        by_cases qb:q1=bs A₁
        · exact Or.inr (Or.inl qb)
        by_cases qh:q1=bs A₂
        · exact Or.inr (Or.inr (Or.inl qh))
        right;right;right
        have q9:∃ q:Px,q.natDegree ≤ 2 ∧ (∀ P ∈ ({A₁,A₂,q1} : Multiset a3.Point),
          ∀ x y (h:y^2=x^5+x),P=al x y h → q.eval x=y) ∧
         (A₁=A₂ → y₁ ≠ 0 → (derivative q).eval x₁=(5*x₁^4+1)/(2*y₁)) ∧
         (A₁=q1 → y₁ ≠ 0 → (derivative q).eval x₁=(5*x₁^4+1)/(2*y₁)) ∧
         (A₂=q1 → y₂ ≠ 0 → (derivative q).eval x₂=(5*x₂^4+1)/(2*y₂)) ∧
         (A₁=A₂ ∧ A₂=q1 → y₁ ≠ 0 → (q^2-fC).rootMultiplicity x₁ ≥ 3):=by
         have q7:∀ {a b c d:ℂ} {ha:b^2=a^5+a} {hc:d^2=c^5+c},
          al c d hc ≠ bs (al a b ha) → a=c → al a b ha=al c d hc:=by
          intro a b c d ha hc hnc hac;subst hac;rcases qE.mp (hc.trans ha.symm) with rfl | rfl
          · rfl
          · exact absurd rfl hnc
         by_cases h12:x₁=x₂
         · have qc:A₁=A₂:=q7 qd h12
           have qn:y₁ ≠ 0:=fun h0=>qd (by
            rw[← qc];exact aY (h₂:=by rw[nQ];exact h₁) rfl (by simp[h0]))
           let m₁:=(5*x₁^4+1)/(2*y₁)
           by_cases qg:x₁=x₃
           · have qe:A₁=q1:=q7 qb qg;let m₂:=(10*x₁^3-m₁^2)/(2*y₁)
             let q:Px:=C y₁+C m₁*(X-C x₁)+C m₂*(X-C x₁)^2
             have q8:q.natDegree ≤ 2:=by
              dsimp only[q]
              refine (nL _ _).trans (max_le ((nL _ _).trans
               (max_le (by simp[natDegree_C]) ((nM _ _).trans (by simp)))) ?_)
              exact (nM _ _).trans (by simp[natDegree_pow])
             have hq1:q.eval x₁=y₁:=by simp[q]
             have ql:(derivative q).eval x₁=m₁:=by dsimp only[q];simp[derivative_pow]
             have qo:3 ≤ (q^2-fC).rootMultiplicity x₁:=by
              have q3:q^2-fC ≠ 0:=by
               intro h0
               have:(q^2).natDegree ≤ 4:=by rw[natDegree_pow];omega
               have hf:=gC natDegree (sZ.mp h0);rw[bG] at hf;omega
              refine (le_rootMultiplicity_iff q3).mpr ?_
              let t:=X-C x₁
              have hX:X=t+C x₁:=by simp[t]
              have qD:fC=C (x₁^5+x₁)+C (5*x₁^4+1)*t +C (10*x₁^3)*t^2 +
               t^3*(C (10*x₁^2)+C (5*x₁)*t+t^2):=by
               have z5:fC=(t+C x₁)^5+(t+C x₁):=by unfold fC;rw[← hX]
               rw[z5];simp only[map_add,map_mul,map_pow,map_ofNat,map_one];ring
              have qG:q^2=C (y₁^2)+C (2*y₁*m₁)*t +C (m₁^2+2*y₁*m₂)*t^2 +
               t^3*(C (2*m₁*m₂)+C (m₂^2)*t):=by
               dsimp only[q];simp only[map_add,map_mul,map_pow,map_ofNat];ring
              have qA:y₁^2=x₁^5+x₁:=h₁
              have hc1:2*y₁*m₁=5*x₁^4+1:=by
               dsimp[m₁];field_simp[qn]
              have hc2:m₁^2+2*y₁*m₂=10*x₁^3:=by
               dsimp[m₂];field_simp[qn];ring
              refine ⟨(C (2*m₁*m₂)+C (m₂^2)*t) - (C (10*x₁^2)+C (5*x₁)*t+t^2),?_⟩
              change q^2-fC=t^3*_;rw[qG,qD,qA,hc1,hc2];ring
             refine ⟨q,q8,?_,fun _ _=>ql,fun _ _=>ql,
              fun _ _=>by rcases aw qc with ⟨rfl,rfl⟩;exact ql,
              fun _ _=>qo⟩
             intro P hP x y hy hPeq
             simp only[Multiset.insert_eq_cons,Multiset.mem_cons,Multiset.mem_singleton,
              ← qc,← qe,or_self] at hP
             rcases aw (hP.symm.trans hPeq) with ⟨rfl,rfl⟩;exact hq1
           · have qa:x₃-x₁ ≠ 0:=s0.mpr (Ne.symm qg);let m₂:=(y₃-y₁-m₁*(x₃-x₁))/(x₃-x₁)^2
             let q:Px:=C y₁+C m₁*(X-C x₁)+C m₂*(X-C x₁)^2
             have q8:q.natDegree ≤ 2:=by
              dsimp only[q]
              refine (nL _ _).trans (max_le ((nL _ _).trans
               (max_le (by simp[natDegree_C]) ((nM _ _).trans (by simp))))
               ((nM _ _).trans (by simp[natDegree_pow])))
             refine ⟨q,q8,?_,fun _ _=>by dsimp only[q,m₁];simp[derivative_pow],
              fun h=>absurd (aw h).1 qg,
              fun h=>absurd (aw (qc.trans h)).1 qg,
              fun h=>absurd (aw (h.1.trans h.2)).1 qg⟩
             intro P hP x y hy hPeq
             simp only[Multiset.insert_eq_cons,Multiset.mem_cons,Multiset.mem_singleton,← qc] at hP
             rcases hP with rfl | rfl | rfl
             · rcases aw hPeq with ⟨rfl,rfl⟩;simp[q]
             · rcases aw hPeq with ⟨rfl,rfl⟩;simp[q]
             · rcases aw hPeq with ⟨rfl,rfl⟩;simp only[q,eD,eV,eW,eS,eX,eC]
               dsimp[m₂];field_simp[qa];ring
         · by_cases qg:x₁=x₃
           · have qe:A₁=q1:=q7 qb qg
             have qn:y₁ ≠ 0:=fun h0=>qb (by rw[← qe]
                                            exact aY (h₂:=by rw[nQ];exact h₁) rfl (by simp[h0]))
             let m₁:=(5*x₁^4+1)/(2*y₁);have qa:x₂-x₁ ≠ 0:=s0.mpr (Ne.symm h12)
             let m₂:=(y₂-y₁-m₁*(x₂-x₁))/(x₂-x₁)^2;let q:Px:=C y₁+C m₁*(X-C x₁)+C m₂*(X-C x₁)^2
             have q8:q.natDegree ≤ 2:=by
              dsimp only[q]
              refine (nL _ _).trans (max_le ((nL _ _).trans
               (max_le (by simp[natDegree_C]) ((nM _ _).trans (by simp))))
               ((nM _ _).trans (by simp[natDegree_pow])))
             refine ⟨q,q8,?_,fun h=>absurd (aw h).1 h12,
              fun _ _=>by dsimp only[q,m₁];simp[derivative_pow],
              fun h=>absurd (aw (h.trans qe.symm)).1 (Ne.symm h12),
              fun h=>absurd (aw h.1).1 h12⟩
             intro P hP x y hy hPeq
             simp only[Multiset.insert_eq_cons,Multiset.mem_cons,Multiset.mem_singleton,← qe] at hP
             rcases hP with rfl | rfl | rfl
             · rcases aw hPeq with ⟨rfl,rfl⟩;simp[q]
             · rcases aw hPeq with ⟨rfl,rfl⟩;simp only[q,eD,eV,eW,eS,eX,eC]
               dsimp[m₂];field_simp[qa];ring
             · rcases aw hPeq with ⟨rfl,rfl⟩;simp[q]
           · by_cases qF:x₂=x₃
             · have qz:A₂=q1:=q7 qh qF
               have z6:y₂ ≠ 0:=fun h0=>
                qh (by rw[← qz];exact aY (h₂:=by rw[nQ];exact h₂) rfl (by simp[h0]))
               let m₁:=(5*x₂^4+1)/(2*y₂);have qa:x₁-x₂ ≠ 0:=s0.mpr h12
               let m₂:=(y₁-y₂-m₁*(x₁-x₂))/(x₁-x₂)^2;let q:Px:=C y₂+C m₁*(X-C x₂)+C m₂*(X-C x₂)^2
               have q8:q.natDegree ≤ 2:=by
                dsimp only[q]
                refine (nL _ _).trans (max_le ((nL _ _).trans
                 (max_le (by simp[natDegree_C]) ((nM _ _).trans (by simp))))
                 ((nM _ _).trans (by simp[natDegree_pow])))
               refine ⟨q,q8,?_,fun h=>absurd (aw h).1 h12,fun h=>absurd (aw h).1 qg,
                fun _ _=>by dsimp only[q,m₁];simp[derivative_pow],fun h=>absurd (aw h.1).1 h12⟩
               intro P hP x y hy hPeq
               simp only[Multiset.insert_eq_cons,Multiset.mem_cons,Multiset.mem_singleton,
                ← qz] at hP
               rcases hP with rfl | rfl | rfl
               · rcases aw hPeq with ⟨rfl,rfl⟩;simp only[q,eD,eV,eW,eS,eX,eC]
                 dsimp[m₂];field_simp[qa];ring
               · rcases aw hPeq with ⟨rfl,rfl⟩;simp[q]
               · rcases aw hPeq with ⟨rfl,rfl⟩;simp[q]
             · obtain ⟨q,q8,hq1,hq2,z7⟩:=gx h12 qg qF y₁ y₂ y₃
               refine ⟨q,q8,?_,fun h=>absurd (aw h).1 h12,
                fun h=>absurd (aw h).1 qg,fun h=>absurd (aw h).1 qF,
                fun h=>absurd (aw h.1).1 h12⟩
               intro P hP x y hy hPeq
               simp only[Multiset.insert_eq_cons,Multiset.mem_cons,Multiset.mem_singleton] at hP
               rcases hP with rfl | rfl | rfl
               · rcases aw hPeq with ⟨rfl,rfl⟩;exact hq1
               · rcases aw hPeq with ⟨rfl,rfl⟩;exact hq2
               · rcases aw hPeq with ⟨rfl,rfl⟩;exact z7
        obtain ⟨q,q8,z1,qR,qH,qI,qo⟩:=q9
        have q4:(q^2-(-1:Px)^2*fC).natDegree=5:=by
         have hq2:(q^2).natDegree ≤ 4:=by rw[natDegree_pow];omega
         simp only[nQ,one_pow,oM,sub_eq_add_neg]
         rw[natDegree_add_eq_right_of_natDegree_lt (by rw[nG,bG];omega),nG,bG]
        have q3:q^2-(-1:Px)^2*fC ≠ 0:=fun h=>by rw[h] at q4;simp at q4
        have qi:∀ x y (hy:y^2=x^5+x),q.eval x=y →
         aK q (-1) (al x y hy)=((q^2-fC).rootMultiplicity x:ℤ):=fun x y hy qf=>by
         by_cases hy0:y=0
         · simp[aK,al,polyOrd,a3,hy0]
         · have z9:(-1:Px).rootMultiplicity x=0:=rZ (by simp)
           have qC:(if q=0 then (-1:Px).rootMultiplicity x
            else if (-1:Px)=0 then q.rootMultiplicity x
            else min (q.rootMultiplicity x) ((-1:Px).rootMultiplicity x))=0:=by
            have z2:(-1:Px) ≠ 0:=by norm_num
            by_cases qT:q=0 <;> simp[qT,z2,z9]
           unfold aK al polyOrd
           simp only[a3,hy0,↓reduceIte,qC,pow_zero,divByMonic_one,eG,
            eO,qf,neg_one_mul,add_neg_cancel,ne_eq,not_true_eq_false,nQ,
            one_pow,oM,Nat.cast_zero,sub_zero]
        have qm:∀ x y (hy:y^2=x^5+x),y ≠ 0 → q.eval x=y → (derivative q).eval x=(5*x^4+1)/(2*y) →
         2 ≤ (q^2-fC).rootMultiplicity x:=fun x y hy hy0 qf hqdy=>by
         have hN':q^2-fC ≠ 0:=by simpa using q3
         have zc:(q^2-fC).eval x=0:=by simp[qf,ab,hy]
         have z3:(derivative (q^2-fC)).eval x=0:=by
          have qU:derivative fC=C 5*X^4+1:=by
           unfold fC;rw[derivative_add,derivative_X_pow,derivative_X];simp
          have zd:derivative (q^2-fC)=C 2*q*derivative q-derivative fC:=by
           rw[derivative_sub,derivative_pow];simp
          rw[zd,qU];simp only[eS,eV,eD,eW,eC,eX,eO,qf,hqdy];field_simp[hy0];ring
         obtain ⟨r,hr⟩:=dR.mpr zc
         have ze:(derivative (q^2-fC)).eval x=r.eval x:=by
          rw[hr,derivative_mul,derivative_X_sub_C];simp
         obtain ⟨s,hs⟩:=dR.mpr (show IsRoot r x from ze.symm.trans z3)
         exact (le_rootMultiplicity_iff hN').mpr ⟨s,by rw[hr,hs];ring⟩
        refine ⟨q,q8,fun x y hy => ?_⟩
        set P:=al x y hy;set qw:=({A₁,A₂,q1} : Multiset a3.Point).count P
        by_cases qA:qw=0
        · rw[qA,Nat.cast_zero];obtain ⟨xb,yb,z4,z0,qY,za⟩:=b7 hy;exact (aG q3 hy z4 z0 qY za).1
        · have hmem:P ∈ ({A₁,A₂,q1} : Multiset a3.Point) :=
           Multiset.count_pos.mp (Nat.pos_of_ne_zero qA)
          have qf:q.eval x=y:=z1 P hmem x y hy rfl;rw[qi x y hy qf]
          have hN':q^2-fC ≠ 0:=by simpa using q3
          have qB:qw ≤ 3 :=(Multiset.count_le_card P {A₁,A₂,q1}).trans (by simp)
          by_cases hc1:qw=1
          · rw[hc1];exact_mod_cast (rootMultiplicity_pos hN').mpr
             (by simp[IsRoot,qf,ab,hy])
          · by_cases hc2:qw=2
            · rw[hc2]
              have hpair:(A₁=A₂ ∧ P=A₁) ∨ (A₁=q1 ∧ P=A₁) ∨ (A₂=q1 ∧ P=A₂):=by
               have h2:({A₁,A₂,q1} : Multiset a3.Point).count P=2:=hc2
               simp only[Multiset.insert_eq_cons,Multiset.count_cons,Multiset.count_singleton] at h2
               have qJ:(P=A₁)=(A₁=P):=propext eq_comm;have qL:(P=A₂)=(A₂=P):=propext eq_comm
               have qQ:(P=q1)=(q1=P):=propext eq_comm;simp only[qJ,qL,qQ] at h2
               by_cases e1:A₁=P <;> by_cases e2:A₂=P <;> by_cases e3:q1=P <;>
                simp only[e1,e2,e3,↓reduceIte] at h2
               · omega
               · exact Or.inl ⟨e1.trans e2.symm,e1.symm⟩
               · exact Or.inr (Or.inl ⟨e1.trans e3.symm,e1.symm⟩)
               · omega
               · exact Or.inr (Or.inr ⟨e2.trans e3.symm,e2.symm⟩)
               · omega
               · omega
               · omega
              rcases hpair with ⟨he,hp⟩ | ⟨he,hp⟩ | ⟨he,hp⟩
              · rcases aw hp with ⟨rfl,rfl⟩
                have hy0:y ≠ 0:=fun h0=>qd (by
                 rw[← he];exact aY (h₂:=by rw[nQ];exact hy) rfl (by simp[h0]))
                exact_mod_cast qm x y hy hy0 qf (qR he hy0)
              · rcases aw hp with ⟨rfl,rfl⟩
                have hy0:y ≠ 0:=fun h0=>qb (by
                 rw[← he];exact aY (h₂:=by rw[nQ];exact hy) rfl (by simp[h0]))
                exact_mod_cast qm x y hy hy0 qf (qH he hy0)
              · rcases aw hp with ⟨rfl,rfl⟩
                have hy0:y ≠ 0:=fun h0=>qh (by
                 rw[← he];exact aY (h₂:=by rw[nQ];exact hy) rfl (by simp[h0]))
                exact_mod_cast qm x y hy hy0 qf (qI he hy0)
            · have qS:qw=3:=by omega
              rw[qS];have h3:({A₁,A₂,q1} : Multiset a3.Point).count P=3:=qS
              simp only[Multiset.insert_eq_cons,Multiset.count_cons,Multiset.count_singleton] at h3
              have e1:P=A₁:=by
               by_contra h;simp only[h,↓reduceIte] at h3;split_ifs at h3 <;> omega
              have e2:P=A₂:=by
               by_contra h;simp only[h,↓reduceIte] at h3;split_ifs at h3 <;> omega
              have e3:P=q1:=by
               by_contra h;simp only[h,↓reduceIte] at h3;split_ifs at h3 ;omega
              have qx:A₁=A₂:=e1.symm.trans e2;have qN:A₂=q1:=e2.symm.trans e3
              rcases aw e1 with ⟨rfl,rfl⟩
              have hy0:y ≠ 0:=fun h0=>qd (by
               rw[← qx];exact aY (h₂:=by rw[nQ];exact hy) rfl (by simp[h0]))
              exact_mod_cast qo ⟨qx,qN⟩ hy0
       rcases qs with h | h | h | h
       · exact ⟨q1,aa,by rw[h,cf,zA,cm,aZ]⟩
       · exact ⟨A₂,aa,by
          rw[h,show ag A₁+ag A₂+ag (bs A₁) =(ag A₁+ag (bs A₁))+ag A₂ by abel,cf,zA,cm,aZ]⟩
       · exact ⟨A₁,aa,by
          rw[h,aA,cf,aZ,cm,aZ]⟩
       · rcases h with ⟨q,q8,hle⟩
         have q4:(q^2-(-1:Px)^2*fC).natDegree=5:=by
          have hq2:(q^2).natDegree ≤ 4:=by rw[natDegree_pow];omega
          simp only[nQ,one_pow,oM,sub_eq_add_neg]
          rw[natDegree_add_eq_right_of_natDegree_lt (by rw[nG,bG];omega),nG,bG]
         have q3:q^2-(-1:Px)^2*fC ≠ 0:=fun h=>by rw[h] at q4;simp at q4
         let D:=aP q (-1) q3
         let R:a3.Point →₀ ℤ:=D - (single A₁ 1+single A₂ 1+single q1 1) +(5:ℤ) • single aa 1
         have q5:∀ P,0 ≤ R P:=fun P=>by
          rcases P with ⟨x,y,h'⟩ | ⟨v,hv⟩
          · have hy:y^2=x^5+x:=by simpa [a3,ab] using h'
            have hni:al x y hy ≠ aa:=aB _ _ _;have hc:=hle x y hy
            have q6:((single A₁ (1:ℤ)+single A₂ 1 +single q1 1:a3.Point →₀ ℤ)) (al x y hy) =
             (({A₁,A₂,q1} : Multiset a3.Point).count (al x y hy):ℤ):=by
             simp only[Multiset.insert_eq_cons,Multiset.count_cons,Multiset.count_singleton]
             by_cases e1:A₁=al x y hy <;> by_cases e2:A₂=al x y hy <;>
              by_cases e3:q1=al x y hy <;>
              simp[e1,e2,e3,eq_comm (a:=al x y hy)]
            change 0 ≤ R (al x y hy)
            change 0 ≤ aK q (-1) (al x y hy) - ((single A₁ (1:ℤ)+single A₂ 1+single q1 1 :
              a3.Point →₀ ℤ)) (al x y hy)+(5:ℤ)*single aa 1 (al x y hy)
            rw[q6,ak hni.symm];omega
          · rw[ac v hv]
            have qV:D aa = -5:=by
             have zb:(q^2-fC).natDegree=5:=by simpa using q4
             change aK q (-1) aa = -5;simp[aK,aa,polyOrd,a3,zb]
            simp only[R,fA,fB,fM,iA,iB,pM,sQ,qV,Finsupp.single_eq_same,
             show single A₁ (1:ℤ) aa=0 from ak (aB _ _ _),
             show single A₂ (1:ℤ) aa=0 from ak (aB _ _ _),
             show single q1 (1:ℤ) aa=0 from ak (aB _ _ _)]
            norm_num
         have qP:a3.divisorDeg R=2:=by
          have qX:a3.divisorDeg D=0:=aF q (-1) q3
          simp only[R,map_add,map_sub,map_zsmul,qX,a3.deg_single];norm_num
         have qy:∃ B₁ B₂:a3.Point,R=single B₁ 1+single B₂ 1:=by
          let M:Multiset a3.Point:=R.support.val.bind (fun P =>
           Multiset.replicate (R P).toNat P)
          have q6:∀ P,(M.count P:ℤ)=R P:=fun P=>by
           simp only[M,Multiset.count_bind,Multiset.count_replicate]
           by_cases hP:P ∈ R.support
           · rw[Multiset.map_congr rfl (g:=fun Q=>if P=Q then (R P).toNat else 0)
              (fun Q _=>by by_cases h:P=Q <;> simp[h,eq_comm])]
             have zf:=R.support.nodup
             have hs:(R.support.val.map fun Q=>if P=Q then (R P).toNat else 0).sum =(R P).toNat:=by
              change R.support.sum (fun Q=>if P=Q then (R P).toNat else 0)=_
              simp[hP]
             rw[hs,Int.toNat_of_nonneg (q5 P)]
           · simp only[fK,not_not] at hP
             have qW:(R.support.val.map fun Q=>if Q=P then (R Q).toNat else 0).sum=0 :=
              Finset.sum_eq_zero fun Q hQ=>if_neg (fun h=>by subst h;exact fK.mp hQ hP)
             rw[qW,hP];rfl
          have qk:M.card=2:=by
           have:(M.card:ℤ)=a3.divisorDeg R:=by
            rw[← Multiset.toFinset_sum_count_eq M,Nat.cast_sum]
            change (M.toFinset.sum fun P=>(M.count P:ℤ))=R.support.sum (fun P=>R P)
            have heq:M.toFinset=R.support:=by
             ext P;simp only[mT,fK,← Multiset.count_pos]
             have:=q6 P;have:=q5 P;omega
            rw[heq];exact fG rfl fun P _=>q6 P
           omega
          obtain ⟨B₁,qp⟩:=Multiset.card_pos_iff_exists_mem.mp (by omega:0 < M.card)
          set qr:=M.erase B₁;have qO:M=B₁ ::ₘ qr:=(Multiset.cons_erase qp).symm;rw[qO] at qk q6
          have hc1:qr.card=1:=by simpa using qk
          obtain ⟨B₂,qq⟩:=Multiset.card_eq_one.mp hc1;rw[qq] at q6
          refine ⟨B₁,B₂,?_⟩
          ext P;rw[← q6 P]
          simp only[Multiset.count_cons,Multiset.count_singleton,fA,iA,bY]
          by_cases h1:B₁=P <;> by_cases h2:B₂=P
          · subst h1;subst h2;simp
          · subst h1;simp[h2,Ne.symm h2]
          · subst h2;simp[h1,Ne.symm h1]
          · simp[h1,h2,Ne.symm h1,Ne.symm h2]
         rcases qy with ⟨B₁,B₂,qK⟩
         refine ⟨bs B₁,bs B₂,?_⟩
         rw[eK,eK]
         have qu:ag A₁+ag A₂+ag q1+ag B₁+ag B₂=0:=by
          have:ag A₁+ag A₂+ag q1+ag B₁+ag B₂ =dr D (aF q (-1) q3):=by
           unfold ag;simp only[d2];congr 1;ext P
           have:=gC (fun f:a3.Point →₀ ℤ => f P) qK
           simp only[R,fA,fB,fM,iA,iB,pM,sQ] at this ⊢;linarith
          rw[this];exact dc q (-1) q3
         exact eq_of_sub_eq_zero (by
          have:(ag A₁+ag A₂+ag q1)-(-ag B₁ + -ag B₂) =ag A₁+ag A₂+ag q1+ag B₁+ag B₂:=by abel
          rw[this,qu])
     · rw[ac v hv];exact ⟨.affine x₁ y₁ h₁',.affine x₂ y₂ h₂',by rw[cm,aZ]⟩
   · rw[ac v hv];exact ⟨.affine x₁ y₁ h₁',qj,by rw[cm,aZ]⟩
 · rw[ac v hv];exact ⟨P₂,qj,by rw[cm,zA]⟩
lemma iz (z:a3.Jacobian) :
 ∃ P₁ P₂:a3.Point,z=ag P₁+ag P₂:=by
 obtain ⟨D,rfl⟩:=cc z
 have hadd:∀ (z₀:a3.Jacobian) (Q:a3.Point),(∃ P₁ P₂,z₀=ag P₁+ag P₂) →
  ∃ P₁ P₂,z₀+ag Q=ag P₁+ag P₂:=by
  rintro z₀ Q ⟨P₁,P₂,rfl⟩;exact gh P₁ P₂ Q
 have q1:∀ (n:ℤ) (Q:a3.Point) (z₀:a3.Jacobian),(∃ P₁ P₂,z₀=ag P₁+ag P₂) →
  ∃ P₁ P₂,z₀+n • ag Q=ag P₁+ag P₂:=by
  intro n Q
  have q3:∀ (k:ℕ) (R:a3.Point) (z₀:a3.Jacobian),(∃ P₁ P₂,z₀=ag P₁+ag P₂) →
   ∃ P₁ P₂,z₀+k • ag R=ag P₁+ag P₂:=by
   intro k R;induction k with
   | zero=>intro z₀ hz;simpa using hz
   | succ k ih =>
    intro z₀ hz;rw[succ_nsmul,← aA];exact hadd _ R (ih z₀ hz)
  intro z₀ hz;rcases Int.eq_nat_or_neg n with ⟨k,rfl | rfl⟩
  · simpa [natCast_zsmul] using q3 k Q z₀ hz
  · rw[neg_zsmul,← smul_neg,← eK];simpa [natCast_zsmul] using q3 k (bs Q) z₀ hz
 induction D using Finsupp.induction with
 | zero=>exact ⟨aa,aa,by simp[cm]⟩
 | single_add P n f hPf hn ih =>
  rw[Finsupp.sum_add_index' (fun _=>zero_zsmul _) (fun _ _ _=>add_zsmul _ _ _),
   Finsupp.sum_single_index (zero_zsmul _),aC0]
  exact q1 n P _ ih
def cG (P:a3.Point):Prop:=bs P=P
lemma gQ {P₁ P₂:a3.Point}
 (h:(2:ℤ) • (ag P₁+ag P₂)=0) :
 P₂=bs P₁ ∨ (cG P₁ ∧ cG P₂):=by
 by_cases q1:P₂=bs P₁
 · exact Or.inl q1
 right;let D:a3.Point →₀ ℤ :=(2:ℤ) • single P₁ 1+(2:ℤ) • single P₂ 1 - (4:ℤ) • single aa 1
 have q3:D ∈ a3.principalSubgroup:=by
  have q4:D ∈ a3.degZeroSubgroup:=by
   change a3.divisorDeg D=0;simp[D,map_sub,map_add,a3.deg_single]
  have:(2:ℤ) • (ag P₁+ag P₂)=dr D q4:=by
   rw[zM];unfold ag;simp only[d2];apply gC qM;apply Subtype.ext;ext Q
   simp only[D,fA,fB,fM,iA,iB,pM,sQ];ring
  rw[this] at h;exact (qZ (⟨D,q4⟩ : a3.degZeroSubgroup)).mp h
 have q6:∀ x y (hy:y^2=x^5+x),0 ≤ D (al x y hy):=fun x y hy=>by
  have hni:al x y hy ≠ aa:=aB _ _ _;simp only[D,fB,fA,fM,iB,iA,pM,ak hni.symm,bY,sQ]
  split_ifs <;> omega
 obtain ⟨a,b,hN,hDeq⟩:=cg q3 q6
 have qa : -4 ≤ D aa:=by
  simp only[D,fB,fA,fM,iB,iA,pM,Finsupp.single_eq_same,sQ,mO,bY]
  split_ifs <;> omega
 have q8:D aa = -((a^2-b^2*fC).natDegree:ℤ):=by
  rw[hDeq];simp[aK,aa,polyOrd,a3]
 obtain ⟨rfl,ha,_⟩:=cu hN (by omega)
 have q5:∀ Q:a3.Point,D (bs Q)=D Q:=fun Q=>by
  rw[hDeq,hDeq];rcases Q with ⟨x,y,h'⟩ | ⟨v,hv⟩
  · have hy:y^2=x^5+x:=by simpa [a3,ab] using h'
    by_cases hy0:y=0
    · subst hy0;simp[bs]
    · simp[aK,bs,polyOrd,hy0,ha]
  · rw[ac v hv];rfl
 have hW:∀ Q,Q=P₁ ∨ Q=P₂ → Q ≠ aa → bs Q=Q:=by
  classical
  intro Q hQ hQi
  have h1:2 ≤ D Q:=by
   simp only[D,fB,fA,fM,iB,iA,pM,ak hQi.symm,sQ,mZ0,sub_zero,bY];rcases hQ with hq1 | hq2
   · subst hq1;by_cases h12:P₂=Q <;> simp[h12]
   · subst hq2;by_cases h12:P₁=Q <;> simp[h12]
  have h2:2 ≤ D (bs Q):=by rwa[q5]
  have q9:bs Q ≠ aa:=by
   rcases Q with ⟨x,y,h'⟩ | ⟨v,hv⟩
   · intro hc;cases hc
   · exact absurd (ac v hv) hQi
  simp only[D,fB,fA,fM,iB,iA,pM,ak q9.symm,sQ,bY] at h2
  have h1:∀ h:bs Q ≠ P₁,@ite ℤ (P₁=bs Q) (ir P₁ (bs Q)) 1 0=0 :=fun h=>by simp[h.symm]
  have q7:∀ h:bs Q ≠ P₂,@ite ℤ (P₂=bs Q) (ir P₂ (bs Q)) 1 0=0 :=fun h=>by simp[h.symm]
  rcases hQ with hQP | hQP
  · by_cases e1:bs Q=P₁
    · exact hQP ▸ e1
    · by_cases e2:bs Q=P₂
      · exact absurd (hQP ▸ e2.symm) q1
      · rw[h1 e1,q7 e2] at h2;omega
  · by_cases e2:bs Q=P₂
    · exact hQP ▸ e2
    · by_cases e1:bs Q=P₁
      · exact absurd (by rw[← hQP,← e1,i4]) q1
      · rw[h1 e1,q7 e2] at h2;omega
 refine ⟨?_,?_⟩
 · by_cases hi:P₁=aa
   · subst hi;rfl
   · exact hW P₁ (Or.inl rfl) hi
 · by_cases hi:P₂=aa
   · subst hi;rfl
   · exact hW P₂ (Or.inr rfl) hi
lemma du (k:Fin 4) :
 let x:ℂ:=match k with
  | 0=>z8 | 1=>I*z8 | 2 => -z8 | 3 => -I*z8
 (0:ℂ)^2=x^5+x:=by
 have q1:z8^4 = -1:=eN
 have q3:(I:ℂ)^4=1:=by
  calc I^4=(I^2)^2:=by ring
    _=1:=by rw[I_sq];norm_num
 fin_cases k <;> dsimp only
 · linear_combination -z8*q1
 · calc (0:ℂ)^2 = -(I*z8*(I^4*z8^4+1)):=by
         rw[q3,q1];norm_num
    _=(I*z8)^5+I*z8:=by
     rw[show (I*z8)^5=I^4*I*z8^4*z8 by ring,q3,q1];ring
 · linear_combination z8*q1
 · calc (0:ℂ)^2=I*z8*(I^4*z8^4+1):=by
         rw[q3,q1];norm_num
    _=(-I*z8)^5+(-I*z8):=by
     rw[show (-I*z8)^5 = -(I^4*I*z8^4*z8) by ring,q3,q1];ring
noncomputable def e9:a3.Point:=al z8 0 (du 0)
noncomputable def eu:a3.Point:=al (I*z8) 0 (du 1)
noncomputable def dG:a3.Point:=al (-z8) 0 (du 2)
noncomputable def ed:a3.Point:=al (-I*z8) 0 (du 3)
lemma dH {P:a3.Point} (h:cG P) :
 P=aa ∨ P=co ∨ P=e9 ∨ P=eu ∨ P=dG ∨ P=ed:=by
 rcases P with ⟨x,y,q3⟩ | ⟨v,hv⟩
 · have hy:y^2=x^5+x:=by simpa [a3,ab] using q3
   simp only[cG,bs,Genus2Curve.Point.affine.injEq,true_and] at h
   have hy0:y=0:=by linear_combination -h/2
   subst hy0;have q5:Genus2Curve.Point.affine x 0 q3=al x 0 hy:=rfl;rw[q5]
   have q4:z8^3=I*z8:=by rw[show z8^3=z8^2*z8 by ring,eo]
   have q1:=(bO x).mp (by linear_combination -hy);rw[q4] at q1
   rcases q1 with rfl | rfl | rfl | rfl | rfl
   · exact Or.inr (Or.inl rfl)
   · exact Or.inr (Or.inr (Or.inl rfl))
   · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
   · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
   · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))));exact aY (by ring) rfl
 · exact Or.inl (ac v hv)
lemma gR :
 (a6 e9=Tp ∧ am e9=Tm) ∧
 (a6 eu=Tp ∧ am eu=Tm) ∧
 (a6 dG=Tm ∧ am dG=Tp) ∧
 (a6 ed=Tm ∧ am ed=Tp):=by
 have hz:z8 ≠ 0:=aQ;have hI:I ≠ 0:=cN;have q3:s2 ≠ 0:=dM
 have q1:(1:ℂ)+I ≠ 0:=fun h=>by
  have:=gC Complex.im h;simp at this
 have q5:aD z8 = -2+s2:=by
  unfold aD;rw[dI hz]
  calc -I*(z8-I)^2
          = -I*(z8^2-2*I*z8+I^2):=by ring
    _ = -2*z8+(1+I):=by
     linear_combination -I*eo+(2*z8-I-1)*I_sq
    _=(-2+s2)*z8:=by unfold z8;field_simp[q3]
 have q7:aD (-z8) = -2-s2:=by
  unfold aD;rw[dI (g0.mpr hz)]
  calc -I*(-z8-I)^2
          = -I*(z8^2+2*I*z8+I^2):=by ring
    _=2*z8+(1+I):=by
     linear_combination -I*eo+(-2*z8-I-1)*I_sq
    _=(-2-s2) * -z8:=by unfold z8;field_simp[q3];ring
 have h1:a6 e9=Tp:=by
  unfold e9;rw[av _ hz];exact aC q5 (by simp[b4])
 have h3:a6 dG=Tm:=by
  unfold dG;rw[av _ (g0.mpr hz)];exact aC q7 (by simp[b4])
 have qa:bi e9=eu:=by
  simp only[e9,eu,bi,al,hz,↓reduceDIte,Genus2Curve.Point.affine.injEq]
  refine ⟨?_,by simp⟩
  unfold z8;field_simp[q3,q1];linear_combination -bZ-(2+I)*I_sq
 have q8:bi dG=ed:=by
  simp only[dG,ed,bi,al,g0.mpr hz,↓reduceDIte,Genus2Curve.Point.affine.injEq]
  refine ⟨?_,by simp⟩
  unfold z8;field_simp[q3,q1];linear_combination bZ+(2+I)*I_sq
 have h2:a6 eu=Tp:=by rw[← qa,bV,h1]
 have h4:a6 ed=Tm:=by rw[← q8,bV,h3]
 have hs1:a4 (a4 e9)=dG:=by unfold e9 dG;rw[aW];simp
 have q4:a4 (a4 eu)=ed:=by
  unfold eu ed;rw[aW];exact aY (by ring) (by simp)
 have q9:a4 (a4 dG)=e9:=by
  unfold dG e9;rw[aW];exact aY (by ring) (by simp)
 have q6:a4 (a4 ed)=eu:=by
  unfold ed eu;rw[aW];exact aY (by ring) (by simp)
 exact ⟨⟨h1,by change a6 _=_;rw[hs1,h3]⟩,⟨h2,by change a6 _=_;rw[q4,h4]⟩,
  ⟨h3,by change a6 _=_;rw[q9,h1]⟩,
  ⟨h4,by change a6 _=_;rw[q6,h2]⟩⟩
lemma iC:ag co+ag e9+ag eu+ag dG+ag ed=0:=by
 have hN:(0:Px)^2-(1:Px)^2*fC ≠ 0:=by simp[bX]
 have q5:aP 0 1 hN =single co 1+single e9 1+single eu 1 +
   single dG 1+single ed 1-(5:ℤ) • single aa 1:=by
  have q1:∀ (a b:ℂ),a ≠ b → ∀ ha hb,al a 0 ha ≠ al b 0 hb :=fun _ _ h _ _ heq=>h (aw heq).1
  have hz:z8 ≠ 0:=aQ;have hI:I ≠ 0:=cN
  have q8:I ≠ 1:=fun h=>by have:=gC Complex.re h;simp at this
  have q3:I ≠ -1:=fun h=>by have:=gC Complex.re h;simp at this
  ext P;rw[c9]
  rcases P with ⟨x,y,q7⟩ | ⟨v,hv⟩
  · have hy:y^2=x^5+x:=by simpa [a3,ab] using q7
    change aK 0 1 (al x y hy)=_;have hni:al x y hy ≠ aa:=aB _ _ _
    by_cases hy0:y=0
    · subst hy0
      have hr:x^5+x=0:=by linear_combination -hy
      have q4:aK 0 1 (al x 0 hy)=1:=by
       simp[aK,al,polyOrd,a3,fk,bh hr]
      have q6:Genus2Curve.Point.affine x 0 q7=al x 0 hy:=rfl;rw[q6,q4];have qr:(0:ℂ) ≠ z8:=hz.symm
      have qk:(0:ℂ) ≠ I*z8:=(m0 hI hz).symm;have ql:(0:ℂ) ≠ -z8:=(g0.mpr hz).symm
      have qj:(0:ℂ) ≠ -I*z8:=(m0 (g0.mpr hI) hz).symm
      have h12:z8 ≠ I*z8:=fun h=>q8 (mR hz (by linear_combination -h))
      have qp:z8 ≠ -z8:=fun h=>hz (by linear_combination h/2)
      have qq:z8 ≠ -I*z8:=fun h =>
       q3 (by linear_combination (mZ.mp (show (I+1)*z8=0 by linear_combination h)).resolve_right hz)
      have qm:I*z8 ≠ -z8:=fun h =>
       q3 (by linear_combination (mZ.mp (show (I+1)*z8=0 by linear_combination h)).resolve_right hz)
      have qo:I*z8 ≠ -I*z8:=fun h=>m0 hI hz (by linear_combination h/2)
      have qs : -z8 ≠ -I*z8:=fun h=>q8 (mR hz (by linear_combination h))
      simp only[fB,fA,fM,iB,iA,pM,sQ,ak hni.symm,mZ0,sub_zero]
      have qn:z8^3=I*z8:=by rw[show z8^3=z8^2*z8 by ring,eo]
      have hrf:=(bO x).mp hr;rw[qn] at hrf
      have qa:co ≠ e9:=q1 _ _ qr _ _;have qh:co ≠ eu:=q1 _ _ qk _ _
      have qc:co ≠ dG:=q1 _ _ ql _ _;have qb:co ≠ ed:=q1 _ _ qj _ _
      have qe:e9 ≠ eu:=q1 _ _ h12 _ _;have qg:e9 ≠ dG:=q1 _ _ qp _ _
      have qi:e9 ≠ ed:=q1 _ _ qq _ _;have qd:eu ≠ dG:=q1 _ _ qm _ _
      have qf:eu ≠ ed:=q1 _ _ qo _ _;have q9:dG ≠ ed:=q1 _ _ qs _ _
      rcases hrf with rfl | rfl | rfl | rfl | rfl
      · have hw:al 0 0 hy=co:=rfl;rw[hw]
        simp only[Finsupp.single_eq_same,ak qa.symm,ak qh.symm,ak qc.symm,ak qb.symm];norm_num
      · have hw:al z8 0 hy=e9:=rfl;rw[hw]
        simp only[Finsupp.single_eq_same,ak qa,ak qe.symm,ak qg.symm,ak qi.symm];norm_num
      · have hw:al (I*z8) 0 hy=eu:=rfl;rw[hw]
        simp only[Finsupp.single_eq_same,ak qh,ak qe,ak qd.symm,ak qf.symm];norm_num
      · have hw:al (-z8) 0 hy=dG:=rfl;rw[hw]
        simp only[Finsupp.single_eq_same,ak qc,ak qg,ak qd,ak q9.symm];norm_num
      · have hw:al (-(I*z8)) 0 hy=ed:=aY (by ring) rfl;rw[hw]
        simp only[Finsupp.single_eq_same,ak qb,ak qi,ak qf,ak q9];norm_num
    · have hne0:∀ Q,Q=co ∨ Q=e9 ∨ Q=eu ∨ Q=dG ∨ Q=ed → Q ≠ al x y hy:=by
       rintro Q (rfl | rfl | rfl | rfl | rfl) h <;> exact hy0 (aw h).2.symm
      have q6:Genus2Curve.Point.affine x y q7=al x y hy:=rfl
      rw[q6,b9 hN hy (by simp[ab,← hy,w0 2 hy0])]
      simp only[fB,fA,fM,iB,iA,pM,sQ,ak (hne0 co (by simp)),
       ak (hne0 e9 (by simp)),ak (hne0 eu (by simp)),
       ak (hne0 dG (by simp)),ak (hne0 ed (by simp)),ak hni.symm];norm_num
  · rw[ac v hv]
    have hc:aK 0 1 aa = -5:=by
     simp[aK,aa,polyOrd,a3,bG]
    change aK 0 1 aa=_;rw[hc]
    simp only[fB,fA,fM,iB,iA,pM,sQ,Finsupp.single_eq_same,
     show single co (1:ℤ) aa=0 from ak (aB _ _ _),
     show single e9 (1:ℤ) aa=0 from ak (aB _ _ _),
     show single eu (1:ℤ) aa=0 from ak (aB _ _ _),
     show single dG (1:ℤ) aa=0 from ak (aB _ _ _),
     show single ed (1:ℤ) aa=0 from ak (aB _ _ _)];norm_num
 have heq:ag co+ag e9+ag eu+ag dG+ag ed =dr (aP 0 1 hN) (aF 0 1 hN):=by
  unfold ag;simp only[d2];apply gC qM;apply Subtype.ext;ext P;change _=aP 0 1 hN P;rw[q5]
  simp only[fA,fB,fM,iA,iB,pM,sQ];ring
 exact heq.trans (dc 0 1 hN)
lemma it :
 (2:ℤ) • ag co=0 ∧ (2:ℤ) • ag e9=0 ∧ (2:ℤ) • ag eu=0 ∧
 (2:ℤ) • ag dG=0 ∧ (2:ℤ) • ag ed=0:=by
 have hw:∀ P,cG P → (2:ℤ) • ag P=0:=fun P hP=>by
  rw[zM];conv_lhs=>arg 2;rw[← hP]
  exact cf P
 have h0:∀ a (ha:(0:ℂ)^2=a^5+a),cG (al a 0 ha):=fun a ha=>by simp[cG,bs,al]
 exact ⟨hw co (h0 _ _),hw e9 (h0 _ _),hw eu (h0 _ _),hw dG (h0 _ _),hw ed (h0 _ _)⟩
lemma gI:Nonempty ((cU.prod cS).ker ≃+ ZMod 2 × ZMod 2):=by
 let e₁:a3.Jacobian:=ag co;let e₂:a3.Jacobian:=ag e9+ag eu
 rcases gR with ⟨⟨h1p,h1q⟩,⟨h2p,h2q⟩,⟨h3p,h3q⟩,⟨h4p,h4q⟩⟩;rcases it with ⟨ht0,ht1,ht2,qo,qn⟩
 have qj:am co=0:=by simp[am,dn,bK]
 have q8:e₁ ∈ (cU.prod cS).ker:=by
  simp[AddMonoidHom.mem_ker,AddMonoidHom.prod_apply,e₁,cq,cH,bK,qj]
 have q7:e₂ ∈ (cU.prod cS).ker:=by
  simp[AddMonoidHom.mem_ker,AddMonoidHom.prod_apply,e₂,cq,cH,h1p,h1q,h2p,h2q,iG,iH]
 have qb:e₁+e₁=0:=by rwa[← zM]
 have qc:e₂+e₂=0:=by
  have:e₂+e₂=(2:ℤ) • ag e9+(2:ℤ) • ag eu:=by simp[e₂,zM];abel
  rw[this,ht1,ht2,aZ]
 have q3:e₁+e₂=ag dG+ag ed:=by
  have hs:=iC
  have qp:(ag dG+ag ed)+(ag dG+ag ed)=0:=by
   have:(ag dG+ag ed)+(ag dG+ag ed) =(2:ℤ) • ag dG+(2:ℤ) • ag ed:=by simp[zM];abel
   rw[this,qo,qn,aZ]
  calc e₁+e₂=(e₁+e₂)+((ag dG+ag ed)+(ag dG+ag ed)):=by
           rw[qp,aZ]
    _=(ag co+ag e9+ag eu+ag dG+ag ed) +(ag dG+ag ed):=by dsimp[e₁,e₂];abel
    _=ag dG+ag ed:=by rw[hs,zA]
 have q9:e₁ ≠ 0:=by
  intro h
  have:ag co+ag aa=0:=by simpa [e₁,cm] using h
  have hc:=(cW co aa).mp this;simp[co,aa,bs,al] at hc
 have qa:e₂ ≠ 0:=by
  intro h;have heq:=(cW e9 eu).mp h;have hx:I*z8=z8:=(Genus2Curve.Point.affine.inj heq).1
  have:I=1:=mR aQ (by linear_combination hx);have:=gC Complex.re this;simp at this
 have q5:e₁+e₂ ≠ 0:=by
  rw[q3];intro h;have heq:=(cW dG ed).mp h
  have hx : -I*z8 = -z8:=(Genus2Curve.Point.affine.inj heq).1
  have:I=1:=mR aQ (by linear_combination -hx);have:=gC Complex.re this;simp at this
 have qg:Tp ≠ 0:=by simp[Tp,aI]
 have qe:Tm ≠ 0:=by simp[Tm,aI]
 have qf:T0 ≠ 0:=ee;have qm:Tp+Tm=T0:=iI
 have q6:∀ z ∈ (cU.prod cS).ker,z=0 ∨ z=e₁ ∨ z=e₂ ∨ z=e₁+e₂:=by
  intro z hz;change (cU z,cS z)=(0,0) at hz;rw[pI] at hz
  have qq:(2:ℤ) • z=0:=by
   rw[← dV,hz.1,hz.2,map_zero,map_zero,aZ]
  obtain ⟨P₁,P₂,rfl⟩:=iz z;rcases gQ qq with rfl | ⟨hw1,hw2⟩
  · exact Or.inl (cf P₁)
  have q1:=hz.1;rw[map_add,cq,cq] at q1
  have h12:∀ A B:a3.Point,(A=aa ∨ A=co) → (B=e9 ∨ B=eu ∨ B=dG ∨ B=ed) → a6 A+a6 B ≠ 0:=by
   rintro A B (rfl | rfl) (rfl | rfl | rfl | rfl) <;>
    simp[bf,bK,h1p,h2p,h3p,h4p,qg,qe]
  have qd:∀ A B:a3.Point,(A=e9 ∨ A=eu) → (B=dG ∨ B=ed) → a6 A+a6 B ≠ 0:=by
   rintro A B (rfl | rfl) (rfl | rfl) <;> simp[h1p,h2p,h3p,h4p,qm,qf]
  rcases dH hw1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
   rcases dH hw2 with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (by simp[cm])
  · exact Or.inr (Or.inl (by simp[e₁,cm]))
  · exact absurd q1 (h12 aa e9 (by simp) (by simp))
  · exact absurd q1 (h12 aa eu (by simp) (by simp))
  · exact absurd q1 (h12 aa dG (by simp) (by simp))
  · exact absurd q1 (h12 aa ed (by simp) (by simp))
  · exact Or.inr (Or.inl (by simp[e₁,cm]))
  · exact Or.inl (by rw[← zM];exact ht0)
  · exact absurd q1 (h12 co e9 (by simp) (by simp))
  · exact absurd q1 (h12 co eu (by simp) (by simp))
  · exact absurd q1 (h12 co dG (by simp) (by simp))
  · exact absurd q1 (h12 co ed (by simp) (by simp))
  · exact absurd (by rwa[aC0] at q1) (h12 aa e9 (by simp) (by simp))
  · exact absurd (by rwa[aC0] at q1) (h12 co e9 (by simp) (by simp))
  · exact Or.inl (by rw[← zM];exact ht1)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact absurd q1 (qd e9 dG (by simp) (by simp))
  · exact absurd q1 (qd e9 ed (by simp) (by simp))
  · exact absurd (by rwa[aC0] at q1) (h12 aa eu (by simp) (by simp))
  · exact absurd (by rwa[aC0] at q1) (h12 co eu (by simp) (by simp))
  · exact Or.inr (Or.inr (Or.inl (aC0 _ _)))
  · exact Or.inl (by rw[← zM];exact ht2)
  · exact absurd q1 (qd eu dG (by simp) (by simp))
  · exact absurd q1 (qd eu ed (by simp) (by simp))
  · exact absurd (by rwa[aC0] at q1) (h12 aa dG (by simp) (by simp))
  · exact absurd (by rwa[aC0] at q1) (h12 co dG (by simp) (by simp))
  · exact absurd (by rwa[aC0] at q1) (qd e9 dG (by simp) (by simp))
  · exact absurd (by rwa[aC0] at q1) (qd eu dG (by simp) (by simp))
  · exact Or.inl (by rw[← zM];exact qo)
  · exact Or.inr (Or.inr (Or.inr q3.symm))
  · exact absurd (by rwa[aC0] at q1) (h12 aa ed (by simp) (by simp))
  · exact absurd (by rwa[aC0] at q1) (h12 co ed (by simp) (by simp))
  · exact absurd (by rwa[aC0] at q1) (qd e9 ed (by simp) (by simp))
  · exact absurd (by rwa[aC0] at q1) (qd eu ed (by simp) (by simp))
  · exact Or.inr (Or.inr (Or.inr ((aC0 _ _).trans q3.symm)))
  · exact Or.inl (by rw[← zM];exact qn)
 let g₁:(cU.prod cS).ker:=⟨e₁,q8⟩;let g₂:(cU.prod cS).ker:=⟨e₂,q7⟩
 let q4:ZMod 2 × ZMod 2 →+ (cU.prod cS).ker :=
  { toFun:=fun p=>p.1.val • g₁+p.2.val • g₂
    map_zero':=by simp
    map_add':=fun p q=>by
     have qk:∀ (a b:ZMod 2) (g:(cU.prod cS).ker),g+g=0 → (a+b).val • g=a.val • g+b.val • g:=by
      intro a b g hg
      fin_cases a <;> fin_cases b
      · change (0:ℕ) • g=(0:ℕ) • g+(0:ℕ) • g;simp
      · change (1:ℕ) • g=(0:ℕ) • g+(1:ℕ) • g;simp
      · change (1:ℕ) • g=(1:ℕ) • g+(0:ℕ) • g;simp
      · change (0:ℕ) • g=(1:ℕ) • g+(1:ℕ) • g;simp[hg]
     have qi:g₁+g₁=0:=Subtype.ext qb;have qh:g₂+g₂=0:=Subtype.ext qc
     simp only[Prod.fst_add,Prod.snd_add,qk _ _ g₁ qi,qk _ _ g₂ qh];abel }
 have ql:Function.Bijective q4:=by
  refine ⟨?_,?_⟩
  · intro p q hpq
    have h0:q4 (p-q)=0:=by rw[map_sub,hpq,sub_self]
    set r:=p-q
    have hr:r=0:=by
     rcases r with ⟨a,b⟩;have hv:=gC Subtype.val h0
     fin_cases a <;> fin_cases b
     · rfl
     · change (0:ℕ) • e₁+(1:ℕ) • e₂=0 at hv;simp only[zero_smul,one_smul,zA] at hv
       exact absurd hv qa
     · change (1:ℕ) • e₁+(0:ℕ) • e₂=0 at hv;simp only[zero_smul,one_smul,aZ] at hv
       exact absurd hv q9
     · change (1:ℕ) • e₁+(1:ℕ) • e₂=0 at hv;simp only[one_smul] at hv;exact absurd hv q5
    exact sZ.mp hr
  · rintro ⟨z,hz⟩;rcases q6 z hz with rfl | rfl | rfl | rfl
    · exact ⟨(0,0),Subtype.ext (by simp[q4])⟩
    · exact ⟨(1,0),Subtype.ext (by simp[q4,g₁,g₂,ZMod.val_zero,ZMod.val_one])⟩
    · exact ⟨(0,1),Subtype.ext (by simp[q4,g₁,g₂,ZMod.val_zero,ZMod.val_one])⟩
    · exact ⟨(1,1),Subtype.ext (by simp[q4,g₁,g₂,ZMod.val_one])⟩
 exact ⟨(AddEquiv.ofBijective q4 ql).symm⟩
lemma hJ :
 IsComplementaryCovers a3 a5 a6 am cU cS gw iD:=by
 refine ⟨dU,fc,eH,eI,fw,h9,?_,dV,gI⟩
 rintro ⟨Q₁,Q₂⟩;simp only[map_add,gN,ip,gP,iq,aZ,zA]
 rfl
noncomputable def hC (p q:Px × Px):Px × Px :=(p.1*q.1+p.2*q.2*fC,p.1*q.2+p.2*q.1)
lemma fe (p q:Px × Px) {x y:ℂ} (hy:y^2=x^5+x) :
 (hC p q).1.eval x+(hC p q).2.eval x*y =(p.1.eval x+p.2.eval x*y)*(q.1.eval x+q.2.eval x*y):=by
 simp only[hC,eD,eV,ab,← hy];ring
noncomputable def iu (p:Px × Px):ℕ → Px × Px
 | 0=>(1,0)
 | n+1=>hC (iu p n) p
lemma iK (p:Px × Px) (n:ℕ) {x y:ℂ} (hy:y^2=x^5+x) :
 (iu p n).1.eval x+(iu p n).2.eval x*y=(p.1.eval x+p.2.eval x*y)^n:=by
 induction n with
 | zero=>simp[iu]
 | succ n ih=>rw[iu,fe _ _ hy,ih,pow_succ]
noncomputable def d3 (a:Px) (k:ℕ) (rx:Px × Px) (d:Px):Px × Px :=(Finset.range (k+1)).sum fun i =>
  (C (a.coeff i)*d^(k-i)*(iu rx i).1,C (a.coeff i)*d^(k-i)*(iu rx i).2)
lemma ei (a:Px) {k:ℕ} (hk:a.natDegree ≤ k) (rx:Px × Px) (d:Px)
 {x y:ℂ} (hy:y^2=x^5+x) (hd:d.eval x ≠ 0) :
 (d3 a k rx d).1.eval x+(d3 a k rx d).2.eval x*y =
  (d.eval x)^k*a.eval ((rx.1.eval x+rx.2.eval x*y)/d.eval x):=by
 simp only[d3,Prod.fst_sum,Prod.snd_sum,eval_finsetSum,Finset.sum_mul,
  ← fD,eval_eq_sum_range' (Nat.lt_succ_of_le hk),Finset.mul_sum]
 refine fG rfl fun i hi => ?_
 have q4:i ≤ k:=nS.mp (fR.mp hi)
 have he:(C (a.coeff i)*d^(k-i)*(iu rx i).1).eval x +(C (a.coeff i)*d^(k-i)*(iu rx i).2).eval x*y =
  a.coeff i*(d.eval x)^(k-i)*(rx.1.eval x+rx.2.eval x*y)^i:=by
  rw[← iK rx i hy];simp only[eV,eC,eW];ring
 rw[he,div_pow];have q1:=w0 i hd
 have q3:(d.eval x)^k=(d.eval x)^(k-i)*(d.eval x)^i:=by
  rw[← pD];congr 1;omega
 field_simp[q1];rw[q3];ring
lemma ch (f:a3.Point → a3.Point)
 (hf:a3.IsNonconstSelfMorphism f) (q9:fJ f)
 (a b:Px) (hN:a^2-b^2*fC ≠ 0) :
 ∃ (A B d:Px) (k:ℕ) (Bad:Finset ℂ),A^2-B^2*fC ≠ 0 ∧ d ≠ 0 ∧ ∀ (x y:ℂ) (hy:y^2=x^5+x),x ∉ Bad →
   ∃ (x' y':ℂ) (q4:y'^2=x'^5+x'),f (al x y hy)=al x' y' q4 ∧ d.eval x ≠ 0 ∧
    A.eval x+B.eval x*y=(d.eval x)^k*(a.eval x'+b.eval x'*y'):=by
 classical
 rcases hf with ⟨_,rx,ry,hdx,hdy,S,hS⟩;let d:Px:=rx.d*ry.d;have hd:d ≠ 0:=m0 hdx hdy
 let px:Px × Px:=(rx.a*ry.d,rx.b*ry.d);let py:Px × Px:=(ry.a*rx.d,ry.b*rx.d)
 let k:ℕ:=max a.natDegree (b.natDegree+1);let pA:=d3 a k px d;let pB:=hC (d3 b (k-1) px d) py
 let A:Px:=pA.1+pB.1;let B:Px:=pA.2+pB.2
 let qg:a3.Point → Finset ℂ:=fun P =>
  match P with | .affine x _ _ => {x} | .inf _ _ => ∅
 let Bad:Finset ℂ:=d.roots.toFinset ∪ S.biUnion qg
 have q3:∀ (x y:ℂ) (hy:y^2=x^5+x),x ∉ Bad → ∃ (x' y':ℂ) (q4:y'^2=x'^5+x'),
   f (al x y hy)=al x' y' q4 ∧ d.eval x ≠ 0 ∧
   A.eval x+B.eval x*y=(d.eval x)^k*(a.eval x'+b.eval x'*y'):=by
  intro x y hy hx
  have hdx_ev:rx.d.eval x ≠ 0:=fun h0=>hx (fL _
   ((mT).mpr ((rP hd).mpr (by simp[IsRoot,d,h0]))))
  have hdy_ev:ry.d.eval x ≠ 0:=fun h0=>hx (fL _
   ((mT).mpr ((rP hd).mpr (by simp[IsRoot,d,h0]))))
  have q1:d.eval x ≠ 0:=by simp[d,hdx_ev,hdy_ev]
  have hnS:al x y hy ∉ S:=fun hm=>hx (fU _
   (fU0.mpr ⟨al x y hy,hm,by simp[qg,al]⟩))
  obtain ⟨h',qf⟩:=hS x y (by simpa [a3,ab] using hy) hnS hdx_ev hdy_ev
  have q4:(ry.eval x y)^2=(rx.eval x y)^5+rx.eval x y:=by
   simpa [a3,ab] using h'
  have qk:(px.1.eval x+px.2.eval x*y)/d.eval x=rx.eval x y:=by
   simp only[px,d,RatCoord.eval,eV];field_simp[hdx_ev,hdy_ev]
  have ql:py.1.eval x+py.2.eval x*y=d.eval x*ry.eval x y:=by
   simp only[py,d,RatCoord.eval,eV];field_simp[hdx_ev,hdy_ev]
  refine ⟨rx.eval x y,ry.eval x y,q4,qf,q1,?_⟩
  have h1:=ei a (k:=k) (le_max_left _ _) px d hy q1
  have h2:=ei b (by dsimp[k];omega:b.natDegree ≤ k-1) px d hy q1;have h3:=fe (d3 b (k-1) px d) py hy
  simp only[A,B,pB,eD]
  have qi:(d.eval x)^k=(d.eval x)^(k-1)*d.eval x:=by
   rw[← pow_succ];congr 1;dsimp[k];omega
  calc pA.1.eval x+(hC (d3 b (k-1) px d) py).1.eval x +
           (pA.2.eval x+(hC (d3 b (k-1) px d) py).2.eval x)*y
          = (pA.1.eval x+pA.2.eval x*y) +((hC (d3 b (k-1) px d) py).1.eval x +
            (hC (d3 b (k-1) px d) py).2.eval x*y):=by ring
    _=(d.eval x)^k*a.eval (rx.eval x y) +
     (d.eval x)^(k-1)*b.eval (rx.eval x y)*(d.eval x*ry.eval x y):=by
     rw[h1,h3,h2,qk,ql]
    _=(d.eval x)^k*(a.eval (rx.eval x y)+b.eval (rx.eval x y)*ry.eval x y):=by
     rw[qi];ring
 have qc:A^2-B^2*fC ≠ 0:=fun h0=>by
  let N:=a^2-b^2*fC
  let Z:Finset a3.Point:=N.roots.toFinset.biUnion fun x' =>
   let y':=(af x').choose;let q4:=(af x').choose_spec
   {al x' y' q4,al x' (-y') (by linear_combination q4)}
  have qe:(f ⁻¹' (Z:Set a3.Point)).Finite :=Z.finite_toSet.preimage q9.injOn
  let q8:Set ℂ:=(Bad:Set ℂ) ∪
   (fun P:a3.Point=>match P with | .affine x _ _=>x | .inf _ _=>0) ''
    (f ⁻¹' (Z:Set a3.Point))
  have qa:q8.Finite:=Bad.finite_toSet.union (qe.image _);obtain ⟨x,hx⟩:=qa.infinite_compl.nonempty
  simp only[q8,Set.mem_compl_iff,Set.mem_union,Finset.mem_coe,not_or] at hx;obtain ⟨y,hy⟩:=af x
  obtain ⟨x',y',q4,qf,q1,qh⟩:=q3 x y hy hx.1
  have qo:a.eval x'+b.eval x'*y' ≠ 0:=fun hz=>by
   have hr:N.eval x'=0:=by
    have:N.eval x'=(a.eval x'+b.eval x'*y')*(a.eval x'-b.eval x'*y'):=by
     simp only[N,eS,eW,eV,ab,← q4];ring
    rw[this,hz,zM0]
   apply hx.2
   refine ⟨al x y hy,?_,rfl⟩
   change f (al x y hy) ∈ (Z:Set a3.Point);rw[qf];simp only[Z,Finset.mem_coe,fU0,mT,fI,fS]
   refine ⟨x',(rP hN).mpr hr,?_⟩
   rcases qE.mp (q4.trans (af x').choose_spec.symm)
    with rfl | rfl <;> simp[al]
  have q7:A.eval x+B.eval x*y ≠ 0:=by
   rw[qh];exact m0 (w0 k q1) qo
  have qn:=q3 x (-y) (by linear_combination hy) hx.1
  have q6:(A^2-B^2*fC).eval x =(A.eval x+B.eval x*y)*(A.eval x-B.eval x*y):=by
   simp only[eS,eW,eV,ab,← hy];ring
  rw[h0,eZ] at q6;rcases mZ.mp q6.symm with h1 | h2
  · exact q7 h1
  · rcases qn with ⟨x₂,y₂,q5,qm,qj,qd⟩
    have qb:A.eval x+B.eval x*(-y) ≠ 0:=by
     rw[qd];refine m0 (w0 k qj) fun hz =>
      hx.2 ⟨al x (-y) (by linear_combination hy),?_,rfl⟩
     change f _ ∈ (Z:Set a3.Point);rw[qm]
     have hr:N.eval x₂=0:=by
      have:N.eval x₂=(a.eval x₂+b.eval x₂*y₂)*(a.eval x₂-b.eval x₂*y₂):=by
       simp only[N,eS,eW,eV,ab,← q5];ring
      rw[this,hz,zM0]
     simp only[Z,Finset.mem_coe,fU0,mT,fI,fS]
     refine ⟨x₂,(rP hN).mpr hr,?_⟩
     rcases qE.mp (q5.trans (af x₂).choose_spec.symm)
      with rfl | rfl <;> simp[al]
    exact qb (by linear_combination h2)
 exact ⟨A,B,d,k,Bad,qc,hd,q3⟩
def dv (γ : ℂ → a3.Point) (R:a3.Point) (e:ℕ):Prop :=0 < e ∧ Tendsto γ (nh) (nhds R) ∧
  match R with
  | .affine x₁ y₁ _ =>
   ∃ x y:ℂ → ℂ,Tendsto x (nh) (nhds x₁) ∧ Tendsto y (nh) (nhds y₁) ∧ (∀ᶠ t in nh,
     ∃ h:(y t)^2=(x t)^5+x t,γ t=al (x t) (y t) h) ∧
    ((y₁ ≠ 0 ∧ a7 (fun t=>x t-x₁) e) ∨ (y₁=0 ∧ a7 (fun t=>x t-x₁) (2*e) ∧ a7 y e))
  | .inf _ _ =>
   ∃ x y:ℂ → ℂ,(∀ᶠ t in nh,x t ≠ 0 ∧ ∃ h:(y t)^2=(x t)^5+x t,γ t=al (x t) (y t) h) ∧
    Tendsto (fun t=>(x t)⁻¹) (nh) (nhds 0) ∧
    Tendsto (fun t=>y t/(x t)^3) (nh) (nhds 0) ∧
    a7 (fun t=>(x t)⁻¹) (2*e) ∧
    a7 (fun t=>y t/(x t)^3) e
lemma cT {γ : ℂ → a3.Point} {R Q:a3.Point} {e:ℕ}
 (hRQ:R=Q) (h:dv γ R e):dv γ Q e:=hRQ ▸ h
lemma cX {φ val:ℂ → ℂ} {e nA nD:ℕ} (he:0 < e)
 (hA:a7 (fun t => φ t*val t) (e*nA))
 (hD:a7 φ (e*nD))
 (hv0:Tendsto val (nh) (nhds 0)) :
 ∃ m:ℕ,0 < m ∧ a7 val (e*m):=by
 rcases hA with ⟨cA,q3,q4⟩;rcases hD with ⟨cD,q7,q5⟩
 have hlt:nD < nA:=by
  by_contra hle;push Not at hle
  have h0:Tendsto (fun t:ℂ => (φ t/t^(e*nD))*val t)
   (nh) (nhds 0):=by simpa using q5.mul hv0
  by_cases heq:nD=nA
  · subst heq
    exact q3 (tendsto_nhds_unique
     (q4.congr' (eF fun _=>by ring)) h0)
  · have q6:=cB (k:=e*(nD-nA)) (Nat.mul_pos he (by omega))
    have q1:=(h0.div q4 q3).mul q6;simp only[zero_div,zM0] at q1
    refine one_ne_zero (tendsto_nhds_unique
     ((tK (x:=(1:ℂ))).congr' ?_) q1)
    filter_upwards [sW,q4.eventually (oN.mem_nhds q3)]
     with t (ht:t ≠ 0) hne
    have qa : φ t*val t ≠ 0:=fun h=>hne (by rw[h,zero_div])
    have hp:t^(e*nD)=t^(e*nA)*t^(e*(nD-nA)):=by
     rw[← pD];congr 1;rw[← mul_add];congr 1;omega
    symm;change (φ t/t^(e*nD))*val t/(φ t*val t/t^(e*nA)) *t^(e*(nD-nA))=1
    have q9:=w0 (e*nA) ht;have q8:=w0 (e*(nD-nA)) ht
    rw[hp,div_mul_eq_mul_div,dI hne,oM];field_simp[q9,q8]
 refine ⟨nA-nD,by omega,cA/cD,d0 q3 q7,(q4.div q5 q7).congr' ?_⟩
 filter_upwards [sW,q5.eventually (oN.mem_nhds q7)]
  with t (ht:t ≠ 0) hne
 have hφ : φ t ≠ 0:=fun h=>hne (by rw[h,zero_div])
 have hp:t^(e*nA)=t^(e*nD)*t^(e*(nA-nD)):=by
  rw[← pD];congr 1;rw[← mul_add];congr 1;omega
 change (φ t*val t/t^(e*nA))/(φ t/t^(e*nD))=val t/t^(e*(nA-nD));rw[hp];field_simp[ht,hφ]
lemma ea {f:a3.Point → a3.Point}
 (hf:a3.IsNonconstSelfMorphism f) (q6:fJ f)
 {γ : ℂ → a3.Point} {P:a3.Point} {e:ℕ}
 (hγ : dv γ P e)
 (qe:∀ (Bad:Finset ℂ),∀ᶠ t in nh,∀ x y h,γ t=al x y h → x ∉ Bad) :
 ∃ e':ℕ,0 < e' ∧ dv (f ∘ γ) (f P) (e*e'):=by
 have qb:∀ (a b:Px),a^2-b^2*fC ≠ 0 → ∀ (val:ℂ → ℂ),(∀ᶠ t in nh,
   ∀ x' y' (h':y'^2=x'^5+x'),f (γ t)=al x' y' h' → val t=a.eval x'+b.eval x'*y') →
  Tendsto val (nh) (nhds 0) →
  ∃ m:ℕ,0 < m ∧ a7 val (e*m):=by
  intro a b hN val hval hv0;obtain ⟨A,B,d,k,Bad,qq,hd,qh⟩:=ch f hf q6 a b hN
  have zd:d^2-(0:Px)^2*fC ≠ 0:=by simp[hd]
  have z6:∃ nA nD:ℕ,∃ φ : ℂ → ℂ,a7 (fun t => φ t*val t) (e*nA) ∧ a7 φ (e*nD):=by
   rcases P with ⟨x₀,y₀,qd⟩ | ⟨v₀,hv₀⟩
   · have q7:y₀^2=x₀^5+x₀:=by simpa [a3,ab] using qd
     rcases hγ with ⟨he,_,x,y,qy,qF,hγeq,qz⟩
     have qc:∀ᶠ t in nh,(y t)^2=fC.eval (x t):=by
      filter_upwards [hγeq] with t ⟨h,_⟩;rwa[ab]
     obtain ⟨_,qi⟩:=bA (a:=A) (b:=B) (g:=fC) qq
      (by rwa[ab]) (fun hy0=>bh (by rw[← q7,hy0];norm_num))
      he qy qF qc qz
     obtain ⟨_,qx⟩:=bA (a:=d) (b:=0) (g:=fC) zd
      (by rwa[ab]) (fun hy0=>bh (by rw[← q7,hy0];norm_num))
      he qy qF qc qz
     obtain ⟨mD,zq⟩ : ∃ mD:ℕ,a7 (fun t=>d.eval (x t)) (e*mD) :=⟨_,by simpa using qx⟩
     have qA:a7 (fun t=>(d.eval (x t))^k) (e*(k*mD)) :=(show k*(e*mD)=e*(k*mD) by ring) ▸ bk zq k
     refine ⟨_,_,fun t=>(d.eval (x t))^k,a8 qi ?_,qA⟩
     filter_upwards [hγeq,qe Bad,hval] with t ⟨ht,hγt⟩ hmb hvt
     obtain ⟨x',y',zg,qD,_,qg⟩:=qh (x t) (y t) ht (hmb _ _ ht hγt);rw[qg,hvt x' y' zg (by rwa[hγt])]
   · rcases hγ with ⟨he,_,x,y,hγeq,qj,_,z1,qO⟩
     have q3:∀ (p:Px) (M:ℕ),p ≠ 0 → p.natDegree ≤ M →
      a7 (fun t=>(x t)⁻¹ ^ M*p.eval (x t)) (2*e*(M-p.natDegree)):=by
      intro p M hp hpM;let dp:=p.natDegree
      have qs:a7 (fun t =>
       (Finset.range (dp+1)).sum fun i=>p.coeff i*(x t)⁻¹ ^ (dp-i)) 0:=by
       refine au.mpr ⟨p.leadingCoeff,lN.mpr hp,?_⟩
       have:p.leadingCoeff=(Finset.range (dp+1)).sum
        (fun i=>if i=dp then p.coeff dp else 0):=by
        rw[Finset.sum_ite_eq',if_pos (fR.mpr (Nat.lt_succ_self _))];rfl
       rw[this]
       refine tendsto_finsetSum _ fun i hi => ?_
       have qg:i ≤ dp:=nS.mp (fR.mp hi)
       by_cases heq:i=dp
       · subst heq;simp
       · simp only[heq,↓reduceIte]
         simpa [zero_pow (by omega:dp-i ≠ 0)] using (qj.pow (dp-i)).const_mul (p.coeff i)
      have qJ:=bk z1 (M-dp);rw[show (M-dp)*(2*e)=2*e*(M-dp) by ring] at qJ
      refine a8 (by simpa using ap qJ qs) ?_
      filter_upwards [hγeq] with t ⟨hxt,_⟩;rw[eval_eq_sum_range,Finset.mul_sum,Finset.mul_sum]
      refine fG rfl fun i hi => ?_
      have qg:i ≤ dp:=nS.mp (fR.mp hi)
      have hM:(x t)⁻¹ ^ M=(x t)⁻¹ ^ (M-dp)*(x t)⁻¹ ^ (dp-i)*(x t)⁻¹ ^ i:=by
       rw[← pD,← pD];congr 1;omega
      rw[hM];simp only[inv_pow];field_simp[w0 i hxt]
     let M:ℕ:=max (max A.natDegree (B.natDegree+3)) (k*d.natDegree)
     have qk:∀ (hB:B ≠ 0),a7 (fun t =>
      (x t)⁻¹ ^ M*(B.eval (x t)*y t)) (e*(2*(M-(B.natDegree+3))+1)):=by
      intro hB;have h1:=ap (q3 B (M-3) hB (by dsimp[M];omega)) qO
      have zo:B.natDegree+3 ≤ M:=lT (le_max_right _ _) (le_max_left _ _)
      rw[show 2*e*(M-3-B.natDegree)+e =e*(2*(M-(B.natDegree+3))+1) by
        rw[show M-3-B.natDegree=M-(B.natDegree+3) by omega];ring] at h1
      refine a8 h1 ?_
      filter_upwards [hγeq] with t ⟨hxt,_⟩
      have zn:(x t)⁻¹ ^ M=(x t)⁻¹ ^ (M-3)*(x t)⁻¹ ^ 3:=by
       rw[← pD];congr 1;omega
      rw[zn,inv_pow];field_simp[hxt]
     have qC:∃ nA:ℕ,a7 (fun t =>
      (x t)⁻¹ ^ M*(A.eval (x t)+B.eval (x t)*y t)) (e*nA):=by
      by_cases hA:A=0
      · exact ⟨_,a8 (qk fun hB=>qq (by simp[hA,hB]))
         (eF fun _=>by simp[hA])⟩
      · have qn:=q3 A M hA (by dsimp[M];omega)
        rw[show 2*e*(M-A.natDegree)=e*(2*(M-A.natDegree)) by ring] at qn
        by_cases hB:B=0
        · exact ⟨_,a8 qn (eF fun _=>by simp[hB])⟩
        · have qH:=qk hB
          by_cases hlt:2*(M-A.natDegree) < 2*(M-(B.natDegree+3))+1
          · exact ⟨_,a8 (bp qn qH
             (Nat.mul_lt_mul_of_pos_left hlt he)) (eF fun _=>by ring)⟩
          · exact ⟨_,a8 (bp qH qn
             (Nat.mul_lt_mul_of_pos_left (by omega) he))
             (eF fun _=>by ring)⟩
     rcases qC with ⟨nA,qi⟩
     have qx:=q3 (d^k) M (w0 k hd)
      (by rw[natDegree_pow];exact le_max_right _ _)
     rw[show 2*e*(M-(d^k).natDegree)=e*(2*(M-(d^k).natDegree)) by ring]
      at qx
     refine ⟨nA,2*(M-(d^k).natDegree),fun t=>(x t)⁻¹ ^ M*(d.eval (x t))^k,a8 qi ?_,
      a8 qx (eF fun t=>by simp)⟩
     filter_upwards [hγeq,qe Bad,hval] with t ⟨_,ht,hγt⟩ hmb hvt
     obtain ⟨x',y',zg,qD,_,qg⟩:=qh (x t) (y t) ht (hmb _ _ ht hγt)
     rw[qg,hvt x' y' zg (by rwa[hγt]),mA0]
  rcases z6 with ⟨nA,nD,φ,z7,qx⟩;exact cX hγ.1 z7 qx hv0
 have q4:Tendsto (f ∘ γ) (nh) (nhds (f P)) :=(hf.1.tendsto P).comp hγ.2.1
 have z7:∀ V,IsOpen V → IsOpen (a3.chartAffine ⁻¹' (some '' V)) :=fun V hV=>oG (Or.inl ⟨V,hV,rfl⟩)
 have zm:∀ V,IsOpen V → IsOpen (a3.chartInf ⁻¹' (some '' V)) :=fun V hV=>oG (Or.inr ⟨V,hV,rfl⟩)
 rcases qD:f P with ⟨x₁,y₁,qN⟩ | ⟨v₁,hv₁⟩
 · have hy₁:y₁^2=x₁^5+x₁:=by simpa [a3,ab] using qN
   let x':ℂ → ℂ:=fun t=>match f (γ t) with | .affine x _ _=>x | .inf _ _=>x₁
   let y':ℂ → ℂ:=fun t=>match f (γ t) with | .affine _ y _=>y | .inf _ _=>y₁
   have qo:∀ᶠ t in nh,∃ h':(y' t)^2=(x' t)^5+x' t,f (γ t)=al (x' t) (y' t) h':=by
    filter_upwards [q4.eventually ((z7 Set.univ isOpen_univ).mem_nhds
     ⟨(x₁,y₁),trivial,by simp[qD,chartAffine]⟩)] with t ⟨_,_,hq⟩
    rcases hfg:f (γ t) with ⟨xa,ya,ha⟩ | ⟨_,_⟩
    · exact ⟨by simpa [x',y',hfg,a3,ab] using ha,by simp[x',y',hfg,al]⟩
    · simp[hfg,chartAffine] at hq
   have qm:Tendsto (fun t=>(x' t,y' t)) (nh) (nhds (x₁,y₁)):=by
    rw[tN];intro ε hε
    filter_upwards [q4.eventually ((z7 (Metric.ball (x₁,y₁) ε) Metric.isOpen_ball).mem_nhds
     ⟨(x₁,y₁),by simp[hε],by simp[qD,chartAffine]⟩)] with t ⟨q,hq,hc⟩
    rcases hfg:f (γ t) with ⟨xa,ya,_⟩ | ⟨_,_⟩
    · simp only[Function.comp_apply,hfg,chartAffine,Option.some.injEq] at hc
      rw[hc] at hq;simpa [x',y',hfg] using hq
    · simp[hfg,chartAffine] at hc
   have q5:Tendsto x' (nh) (nhds x₁) :=(continuous_fst.tendsto (x₁,y₁)).comp qm
   have qf:Tendsto y' (nh) (nhds y₁) :=(continuous_snd.tendsto (x₁,y₁)).comp qm
   by_cases z3:y₁=0
   · subst z3
     obtain ⟨e',qI,qX⟩:=qb 0 1 (by simp[bX]) y'
      (by filter_upwards [qo] with t ⟨_,hg⟩ xa ya _ h
          rcases aw (h.symm.trans hg) with ⟨_,rfl⟩;simp)
      qf
     obtain ⟨mx,_,qP⟩:=qb (X-C x₁) 0 (by simp[xN x₁])
      (fun t=>x' t-x₁)
      (by filter_upwards [qo] with t ⟨_,hg⟩ xa ya _ h
          rcases aw (h.symm.trans hg) with ⟨rfl,_⟩;simp)
      (by simpa using q5.sub (tK (x:=x₁)))
     have zv:mx=2*e':=by
      obtain ⟨q,hq⟩:=dR.mpr
       (show fC.eval x₁=0 by rw[ab];linear_combination -hy₁)
      have zp:q.eval x₁ ≠ 0:=fun h0=>by
       obtain ⟨r,hr⟩:=dR.mpr h0
       have hle:2 ≤ fC.rootMultiplicity x₁ :=(le_rootMultiplicity_iff bX).mpr ⟨r,by rw[hq,hr];ring⟩
       rw[bh (by linear_combination -hy₁)] at hle;omega
      have zs:a7 (fun t=>q.eval (x' t)) 0:=au.mpr
       ⟨q.eval x₁,zp,q.continuous.continuousAt.tendsto.comp q5⟩
      have zf:=bk qX 2
      have zj:=a8 (by simpa using ap qP zs) (by
       filter_upwards [qo] with t ⟨ht,_⟩
       have:(x' t)^5+x' t=(x' t-x₁)*q.eval (x' t):=by
        rw[← ab,hq];simp
       rw[← this,← ht])
      have:=bt zj zf;exact Nat.eq_of_mul_eq_mul_left hγ.1 (by linarith)
     rw[zv,show e*(2*e')=2*(e*e') by ring] at qP
     refine ⟨e',qI,?_⟩
     exact ⟨Nat.mul_pos hγ.1 qI,qD ▸ q4,x',y',q5,qf,qo,Or.inr ⟨rfl,qP,qX⟩⟩
   · obtain ⟨e',qI,qP⟩:=qb (X-C x₁) 0 (by simp[xN x₁])
      (fun t=>x' t-x₁)
      (by filter_upwards [qo] with t ⟨_,hg⟩ xa ya _ h
          rcases aw (h.symm.trans hg) with ⟨rfl,_⟩;simp)
      (by simpa using q5.sub (tK (x:=x₁)))
     refine ⟨e',qI,?_⟩
     exact ⟨Nat.mul_pos hγ.1 qI,qD ▸ q4,x',y',q5,qf,qo,Or.inl ⟨z3,qP⟩⟩
 · have hv0:v₁=0:=by have:=ac v₁ hv₁;cases this;rfl
   let x':ℂ → ℂ:=fun t=>match f (γ t) with | .affine x _ _=>x | .inf _ _=>1
   let y':ℂ → ℂ:=fun t=>match f (γ t) with | .affine _ y _=>y | .inf _ _=>0
   have qt:∀ᶠ t in nh,f (γ t) ≠ aa:=by
    rcases hγ with ⟨he,_,qK⟩;rcases P with ⟨x₀,y₀,_⟩ | ⟨_,_⟩
    · rcases qK with ⟨x,y,qy,_,hγeq,qz⟩
      have qP:∃ m,0 < m ∧ a7 (fun t=>x t-x₀) m:=by
       rcases qz with ⟨_,h⟩ | ⟨_,h,_⟩
       · exact ⟨e,he,h⟩
       · exact ⟨2*e,by omega,h⟩
      rcases qP with ⟨m,_,c,hc,zt⟩
      have qw:∀ᶠ z in nhds x₀,z ≠ x₀ → ∀ ya (ha:ya^2=z^5+z),f (al z ya ha) ≠ aa:=by
       by_cases qT:∃ Q₀,f Q₀=aa
       · rcases qT with ⟨⟨xa,ya₀,ha₀⟩ | ⟨va,hva⟩,hQ₀⟩
         · by_cases hxa:xa=x₀
           · exact eF fun z hz ya ha hfi=>hz (by
              have he:=q6 (hfi.trans hQ₀.symm);cases he;exact hxa)
           · filter_upwards [oN.mem_nhds (Ne.symm hxa)] with z hz _ ya ha hfi
             have he:=q6 (hfi.trans hQ₀.symm);cases he;exact hz rfl
         · exact eF fun _ _ _ _ hfi=>by
            have he:=q6 (hfi.trans hQ₀.symm);cases he
       · exact eF fun _ _ _ _ hfi=>qT ⟨_,hfi⟩
      filter_upwards [hγeq,zt.eventually (oN.mem_nhds hc),qy.eventually qw]
       with t ⟨ht,hγt⟩ hne haw hfi
      exact haw (fun h0=>hne (by simp[h0])) (y t) ht (hγt ▸ hfi)
    · rcases qK with ⟨x,y,hγeq,qj,_,_,_⟩
      have qw:∀ᶠ z:ℂ in nhds 0,z ≠ 0 → ∀ xa ya (ha:ya^2=xa^5+xa),xa⁻¹ = z → f (al xa ya ha) ≠ aa:=by
       by_cases qT:∃ Q₀,f Q₀=aa
       · rcases qT with ⟨⟨xa₀,ya₀,ha₀⟩ | ⟨va,hva⟩,hQ₀⟩
         · by_cases z4:xa₀=0
           · exact eF fun z hz xa ya ha hxz hfi=>by
              have he:=q6 (hfi.trans hQ₀.symm);cases he;exact hz (by simp[← hxz,z4])
           · filter_upwards [oN.mem_nhds (iN z4).symm]
              with z hz _ xa ya ha hxz hfi
             have he:=q6 (hfi.trans hQ₀.symm);cases he;exact hz hxz.symm
         · exact eF fun _ _ _ _ _ _ hfi=>by
            have he:=q6 (hfi.trans hQ₀.symm);cases he
       · exact eF fun _ _ _ _ _ _ hfi=>qT ⟨_,hfi⟩
      filter_upwards [hγeq,qj.eventually qw] with t ⟨hxt,ht,hγt⟩ haw hfi
      exact haw (iN hxt) (x t) (y t) ht rfl (hγt ▸ hfi)
   have q1:∀ᶠ t in nh,x' t ≠ 0 ∧ ∃ h':(y' t)^2=(x' t)^5+x' t,f (γ t)=al (x' t) (y' t) h':=by
    filter_upwards [qt,q4.eventually ((zm Set.univ isOpen_univ).mem_nhds
     ⟨(0,0),trivial,by simp[qD,hv0,chartInf]⟩)] with t hni ⟨_,_,hc⟩
    rcases hfg:f (γ t) with ⟨xa,ya,ha⟩ | ⟨va,hva⟩
    · simp only[Function.comp_apply,hfg,chartInf] at hc
      by_cases hxa:xa=0
      · simp[hxa] at hc
      · exact ⟨by simpa [x',hfg] using hxa,
                  by simpa [x',y',hfg,a3,ab] using ha,by simp[x',y',hfg,al]⟩
    · exact False.elim (hni (hfg ▸ ac va hva))
   have ql:Tendsto (fun t=>((x' t)⁻¹,y' t/(x' t)^3))
    (nh) (nhds (0,0)):=by
    rw[tN];intro ε hε
    filter_upwards [q1,q4.eventually
     ((zm (Metric.ball (0,0) ε) Metric.isOpen_ball).mem_nhds
      ⟨(0,0),by simp[hε],by simp[qD,hv0,chartInf]⟩)]
     with t ⟨hxt,ht,hfg⟩ ⟨q,hq,hc⟩
    simp only[Function.comp_apply,hfg,al,chartInf,hxt,↓reduceIte,Option.some.injEq] at hc;rwa[← hc]
   have q9:Tendsto (fun t=>(x' t)⁻¹) (nh) (nhds 0) :=(continuous_fst.tendsto (0,0)).comp ql
   have q8:Tendsto (fun t=>y' t/(x' t)^3) (nh) (nhds 0) :=(continuous_snd.tendsto (0,0)).comp ql
   obtain ⟨mu,zy,qa⟩ : ∃ mu,0 < mu ∧ a7 (fun t=>(x' t)⁻¹) (e*mu):=by
    obtain ⟨A,B,d,k,Bad,qq,hd,qh⟩ :=ch f hf q6 X 0 (by simp[X_ne_zero])
    have h1:∀ᶠ t in nh,∀ xa ya (ha:ya^2=xa^5+xa),f (γ t)=al xa ya ha →
      xa ≠ 0 ∧ (y' t/(x' t)^3)^2=(x' t)⁻¹ * (1+(x' t)⁻¹ ^ 4):=by
     filter_upwards [q1] with t ⟨hxt,ht,hfg⟩ xa ya _ h;rcases aw (hfg.symm.trans h) with ⟨rfl,rfl⟩
     refine ⟨hxt,?_⟩;rw[div_pow,ht];field_simp[hxt]
    let f':a3.Point → a3.Point:=bi ∘ f
    have qR:∃ mu,0 < mu ∧ a7 (fun t=>(x' t)⁻¹) (e*mu):=by
     have zd:d^2-(0:Px)^2*fC ≠ 0:=by simp[hd]
     rcases P with ⟨x₀,y₀,qd⟩ | ⟨_,_⟩
     · have q7:y₀^2=x₀^5+x₀:=by simpa [a3,ab] using qd
       rcases hγ with ⟨he,_,x,y,qy,qF,hγeq,qz⟩
       have qc:∀ᶠ t in nh,(y t)^2=fC.eval (x t):=by
        filter_upwards [hγeq] with t ⟨h,_⟩;rwa[ab]
       obtain ⟨_,qi⟩:=bA qq (by rwa[ab])
        (fun hy0=>bh (by rw[← q7,hy0];norm_num))
        he qy qF qc qz
       obtain ⟨_,qx⟩:=bA (a:=d) (b:=0) zd (by rwa[ab])
        (fun hy0=>bh (by rw[← q7,hy0];norm_num))
        he qy qF qc qz
       have qA:=bk (by simpa using qx) k;set nA:=(if y₀=0 then _ else _:ℤ).toNat
       set nD:=k*(if y₀=0 then _ else _:ℤ).toNat
       have zb:a7 (fun t=>(A.eval (x t)+B.eval (x t)*y t)*(x' t)⁻¹)
        (e*nD):=by
        rw[show k*(e*_)=e*nD by dsimp[nD];ring] at qA
        refine a8 qA ?_
        filter_upwards [hγeq,qe Bad,q1] with t ⟨ht,hγt⟩ hmb ⟨hxt',_,hfg⟩
        obtain ⟨xa,ya,_,qQ,_,qg⟩:=qh (x t) (y t) ht (hmb _ _ ht hγt)
        have hxa:xa=x' t:=(aw ((hγt ▸ qQ).symm.trans hfg)).1;simp only[eX,eZ,zM0,aZ,hxa] at qg
        rw[qg];field_simp[hxt']
       exact cX he zb qi q9
     ·
      rcases hγ with ⟨he,_,x,y,hγeq,qj,_,z1,qO⟩
      let M:ℕ:=max (max A.natDegree (B.natDegree+3)) (k*d.natDegree)
      have q3:∀ (p:Px) (K:ℕ),p ≠ 0 → p.natDegree ≤ K →
       a7 (fun t=>(x t)⁻¹ ^ K*p.eval (x t)) (2*e*(K-p.natDegree)):=by
       intro p K hp hpK;let dp:=p.natDegree
       have qs:a7 (fun t =>
        (Finset.range (dp+1)).sum fun i=>p.coeff i*(x t)⁻¹ ^ (dp-i)) 0:=by
        refine au.mpr ⟨p.leadingCoeff,lN.mpr hp,?_⟩
        have:p.leadingCoeff=(Finset.range (dp+1)).sum
         (fun i=>if i=dp then p.coeff dp else 0):=by
         rw[Finset.sum_ite_eq',if_pos (fR.mpr (Nat.lt_succ_self _))];rfl
        rw[this];refine tendsto_finsetSum _ fun i hi => ?_
        have qg:i ≤ dp:=nS.mp (fR.mp hi)
        by_cases heq:i=dp
        · subst heq;simp
        · simp only[heq,↓reduceIte]
          simpa [zero_pow (by omega:dp-i ≠ 0)] using (qj.pow (dp-i)).const_mul (p.coeff i)
       have qJ:=bk z1 (K-dp);rw[show (K-dp)*(2*e)=2*e*(K-dp) by ring] at qJ
       refine a8 (by simpa using ap qJ qs) ?_
       filter_upwards [hγeq] with t ⟨hxt,_⟩;rw[eval_eq_sum_range,Finset.mul_sum,Finset.mul_sum]
       refine fG rfl fun i hi => ?_
       have qg:i ≤ dp:=nS.mp (fR.mp hi)
       have hK:(x t)⁻¹ ^ K=(x t)⁻¹ ^ (K-dp)*(x t)⁻¹ ^ (dp-i)*(x t)⁻¹ ^ i:=by
        rw[← pD,← pD];congr 1;omega
       rw[hK];simp only[inv_pow];field_simp[w0 i hxt]
      have qU:∀ hB:B ≠ 0,a7 (fun t=>(x t)⁻¹ ^ M*(B.eval (x t)*y t))
       (e*(2*(M-(B.natDegree+3))+1)):=fun hB=>by
       have h1:=ap (q3 B (M-3) hB (by dsimp[M];omega)) qO
       have zo:B.natDegree+3 ≤ M:=lT (le_max_right _ _) (le_max_left _ _)
       rw[show 2*e*(M-3-B.natDegree)+e =e*(2*(M-(B.natDegree+3))+1) by
         rw[show M-3-B.natDegree=M-(B.natDegree+3) by omega];ring] at h1
       refine a8 h1 ?_
       filter_upwards [hγeq] with t ⟨hxt,_⟩
       rw[show (x t)⁻¹ ^ M=(x t)⁻¹ ^ (M-3)*(x t)⁻¹ ^ 3 by
        rw[← pD];congr 1;omega,inv_pow];field_simp[hxt]
      have qL:∃ nA,a7 (fun t =>
       (x t)⁻¹ ^ M*(A.eval (x t)+B.eval (x t)*y t)) (e*nA):=by
       by_cases hA:A=0
       · exact ⟨_,a8 (qU fun hB=>qq (by simp[hA,hB]))
          (eF fun _=>by simp[hA])⟩
       · have qn:=q3 A M hA (by dsimp[M];omega)
         rw[show 2*e*(M-A.natDegree)=e*(2*(M-A.natDegree)) by ring] at qn
         by_cases hB:B=0
         · exact ⟨_,a8 qn (eF fun _=>by simp[hB])⟩
         · have qH:=qU hB
           by_cases hlt:2*(M-A.natDegree) < 2*(M-(B.natDegree+3))+1
           · exact ⟨_,a8 (bp qn qH
              (Nat.mul_lt_mul_of_pos_left hlt he)) (eF fun _=>by ring)⟩
           · exact ⟨_,a8 (bp qH qn
              (Nat.mul_lt_mul_of_pos_left (by omega) he))
              (eF fun _=>by ring)⟩
      rcases qL with ⟨nA,qi⟩;set nD:=2*(M-(d^k).natDegree)
      have qx:a7 (fun t =>
       (x t)⁻¹ ^ M*(A.eval (x t)+B.eval (x t)*y t)*(x' t)⁻¹) (e*nD):=by
       have h0:=q3 (d^k) M (w0 k hd)
        (by rw[natDegree_pow];exact le_max_right _ _)
       rw[show 2*e*(M-(d^k).natDegree)=e*nD by dsimp[nD];ring] at h0
       refine a8 h0 ?_
       filter_upwards [hγeq,qe Bad,q1] with t ⟨_,ht,hγt⟩ hmb ⟨hxt',_,hfg⟩
       obtain ⟨xa,ya,_,qQ,_,qg⟩:=qh (x t) (y t) ht (hmb _ _ ht hγt)
       have hxa:xa=x' t:=(aw ((hγt ▸ qQ).symm.trans hfg)).1;simp only[eX,eZ,zM0,aZ,hxa] at qg
       rw[eW,qg];field_simp[hxt']
      exact cX he qx qi q9
    exact qR
   have qY:∃ e',0 < e' ∧ mu=2*e' ∧ a7 (fun t=>y' t/(x' t)^3) (e*e'):=by
    have zw:a7 (fun t=>1+(x' t)⁻¹ ^ 4) 0:=au.mpr
     ⟨1,one_ne_zero,by simpa using tK.add (q9.pow 4)⟩
    have z5:a7 (fun t=>(y' t/(x' t)^3)^2) (e*mu) :=a8 (by simpa using ap qa zw) (by
      filter_upwards [q1] with t ⟨hxt,ht,_⟩
      rw[div_pow,ht];field_simp[hxt])
    obtain ⟨my,qB,qX⟩ : ∃ ms,0 < ms ∧ a7 (fun t=>y' t/(x' t)^3) (e*ms):=by
     have zr:Tendsto (fun t=>(x' t)^3*(y' t/(x' t)^3)*(x' t)⁻¹ ^ 3)
      (nh) (nhds 0):=by
      refine q8.congr' ?_
      filter_upwards [q1] with t ⟨hxt,_⟩;simp[inv_pow];field_simp[hxt]
     clear zr
     have hv:Tendsto (fun t=>(y' t/(x' t)^3)/(x' t)⁻¹ ^ 3*(x' t)⁻¹ ^ 3)
      (nh) (nhds 0):=by
      refine q8.congr' ?_
      filter_upwards [q1] with t ⟨hxt,_⟩;have h3:(x' t)⁻¹ ^ 3 ≠ 0:=w0 3 (iN hxt);field_simp[h3]
     clear hv
     obtain ⟨zx,qr,za⟩ :
      ∃ ms,0 < ms ∧ a7 (fun t=>(x' t)⁻¹ ^ 3*y' t) (e*ms):=by
      obtain ⟨Ay,By,dy,ky,qW,qG,hdy,qp⟩ :=ch f hf q6 0 1 (by simp[bX])
      have qV:a7 (fun t=>(x' t)⁻¹ ^ 3) (e*(3*mu)):=by
       rw[show e*(3*mu)=3*(e*mu) by ring];exact bk qa 3
      have z2:Tendsto (fun t=>(x' t)⁻¹ ^ 3*y' t)
       (nh) (nhds 0):=q8.congr' (by
       filter_upwards [q1] with t ⟨hxt,_⟩;rw[inv_pow];field_simp[hxt])
      have zh:dy^2-(0:Px)^2*fC ≠ 0:=by simp[hdy]
      have hq2:∃ n1 n2:ℕ,∃ φ : ℂ → ℂ,a7 (fun t => φ t*((x' t)⁻¹ ^ 3*y' t)) (e*n1) ∧ a7 φ (e*n2):=by
       rcases P with ⟨x₀,y₀,qd⟩ | ⟨_,_⟩
       · have q7:y₀^2=x₀^5+x₀:=by simpa [a3,ab] using qd
         rcases hγ with ⟨he,_,x,y,qy,qF,hγeq,qz⟩
         have hc:∀ᶠ t in nh,(y t)^2=fC.eval (x t):=by
          filter_upwards [hγeq] with t ⟨h,_⟩;rwa[ab]
         obtain ⟨_,zl⟩:=bA qG (by rwa[ab])
          (fun h0=>bh (by rw[← q7,h0];norm_num)) he qy qF hc qz
         obtain ⟨_,z9⟩:=bA (a:=dy) (b:=0) zh (by rwa[ab])
          (fun h0=>bh (by rw[← q7,h0];norm_num)) he qy qF hc qz
         have qu:=ap qV zl;rw[← mul_add] at qu
         obtain ⟨m2,zu⟩ : ∃ m2:ℕ,a7 (fun t=>dy.eval (x t)) (e*m2) :=⟨_,by simpa using z9⟩
         have zk:a7 (fun t=>(dy.eval (x t))^ky) (e*(ky*m2)) :=
          (show ky*(e*m2)=e*(ky*m2) by ring) ▸ bk zu ky
         refine ⟨_,_,fun t=>(dy.eval (x t))^ky,a8 qu ?_,zk⟩
         filter_upwards [hγeq,qe qW,q1] with t ⟨ht,hγt⟩ hmb ⟨_,_,hfg⟩
         obtain ⟨xa,ya,_,qQ,_,qg⟩:=qp (x t) (y t) ht (hmb _ _ ht hγt)
         have zc:ya=y' t:=(aw ((hγt ▸ qQ).symm.trans hfg)).2;simp only[eZ,eO,oM,zA,zc] at qg
         rw[qg];ring
       ·
        rcases hγ with ⟨he,_,x,y,hγeq,qj,_,z1,qO⟩
        let M:=max (max Ay.natDegree (By.natDegree+3)) (ky*dy.natDegree)
        have ze:∀ (p:Px) (K:ℕ),p ≠ 0 → p.natDegree ≤ K →
         a7 (fun t=>(x t)⁻¹ ^ K*p.eval (x t)) (2*e*(K-p.natDegree)):=by
         intro p K hp hpK;let dp:=p.natDegree
         have hl:a7 (fun t=>(Finset.range (dp+1)).sum fun i =>
          p.coeff i*(x t)⁻¹ ^ (dp-i)) 0:=by
          refine au.mpr ⟨p.leadingCoeff,lN.mpr hp,?_⟩
          rw[show p.leadingCoeff=(Finset.range (dp+1)).sum
           (fun i=>if i=dp then p.coeff dp else 0) from by
            rw[Finset.sum_ite_eq',if_pos (fR.mpr (Nat.lt_succ_self _))];rfl]
          refine tendsto_finsetSum _ fun i hi => ?_
          have:i ≤ dp:=nS.mp (fR.mp hi)
          by_cases h:i=dp
          · subst h;simp
          · simp only[h,↓reduceIte]
            simpa [zero_pow (by omega:dp-i ≠ 0)] using (qj.pow (dp-i)).const_mul (p.coeff i)
         have qJ:=bk z1 (K-dp);rw[show (K-dp)*(2*e)=2*e*(K-dp) by ring] at qJ
         refine a8 (by simpa using ap qJ hl) ?_
         filter_upwards [hγeq] with t ⟨hxt,_⟩;rw[eval_eq_sum_range,Finset.mul_sum,Finset.mul_sum]
         refine fG rfl fun i hi => ?_
         have:i ≤ dp:=nS.mp (fR.mp hi)
         rw[show (x t)⁻¹ ^ K=(x t)⁻¹ ^ (K-dp)*(x t)⁻¹ ^ (dp-i)*(x t)⁻¹ ^ i
          by rw[← pD,← pD];congr 1;omega]
         simp only[inv_pow];field_simp[w0 i hxt]
        have qH:∀ hB:By ≠ 0,a7 (fun t=>(x t)⁻¹ ^ M*(By.eval (x t)*y t))
         (e*(2*(M-(By.natDegree+3))+1)):=fun hB=>by
         have h1:=ap (ze By (M-3) hB (by dsimp[M];omega)) qO
         have:By.natDegree+3 ≤ M:=lT (le_max_right _ _) (le_max_left _ _)
         rw[show 2*e*(M-3-By.natDegree)+e =e*(2*(M-(By.natDegree+3))+1) by
           rw[show M-3-By.natDegree=M-(By.natDegree+3) by omega];ring] at h1
         refine a8 h1 ?_
         filter_upwards [hγeq] with t ⟨hxt,_⟩
         rw[show (x t)⁻¹ ^ M=(x t)⁻¹ ^ (M-3)*(x t)⁻¹ ^ 3 by
          rw[← pD];congr 1;omega,inv_pow];field_simp[hxt]
        have zi:∃ nA,a7 (fun t =>
         (x t)⁻¹ ^ M*(Ay.eval (x t)+By.eval (x t)*y t)) (e*nA):=by
         by_cases hA:Ay=0
         · exact ⟨_,a8 (qH fun hB=>qG (by simp[hA,hB]))
            (eF fun _=>by simp[hA])⟩
         · have qn:=ze Ay M hA (by dsimp[M];omega)
           rw[show 2*e*(M-Ay.natDegree)=e*(2*(M-Ay.natDegree)) by ring] at qn
           by_cases hB:By=0
           · exact ⟨_,a8 qn (eF fun _=>by simp[hB])⟩
           · have hB':=qH hB
             by_cases hlt:2*(M-Ay.natDegree) < 2*(M-(By.natDegree+3))+1
             · exact ⟨_,a8 (bp qn hB'
                (Nat.mul_lt_mul_of_pos_left hlt he)) (eF fun _=>by ring)⟩
             · exact ⟨_,a8 (bp hB' qn
                (Nat.mul_lt_mul_of_pos_left (by omega) he)) (eF fun _=>by ring)⟩
        rcases zi with ⟨nA,zl⟩;have qu:=ap qV zl;rw[← mul_add] at qu
        have z9:=ze (dy^ky) M (w0 ky hdy)
         (by rw[natDegree_pow];exact le_max_right _ _)
        rw[show 2*e*(M-(dy^ky).natDegree) =e*(2*(M-(dy^ky).natDegree)) by ring] at z9
        refine ⟨_,_,fun t=>(x t)⁻¹ ^ M*(dy.eval (x t))^ky,a8 qu ?_,a8 z9 (eF fun _=>by simp)⟩
        filter_upwards [hγeq,qe qW,q1] with t ⟨_,ht,hγt⟩ hmb ⟨_,_,hfg⟩
        obtain ⟨xa,ya,_,qQ,_,qg⟩:=qp (x t) (y t) ht (hmb _ _ ht hγt)
        have zc:ya=y' t:=(aw ((hγt ▸ qQ).symm.trans hfg)).2;simp only[eZ,eO,oM,zA,zc] at qg
        rw[qg];ring
      rcases hq2 with ⟨n1,n2,φ,⟨c1,hc1,ht1⟩,⟨c2,hc2,ht2⟩⟩;exact cX hγ.1 ⟨c1,hc1,ht1⟩ ⟨c2,hc2,ht2⟩ z2
     refine ⟨zx,qr,a8 za ?_⟩
     filter_upwards [q1] with t ⟨hxt,_⟩;rw[inv_pow];field_simp[hxt]
    have h2:=bt (bk qX 2) z5;exact ⟨my,qB,Nat.eq_of_mul_eq_mul_left hγ.1 (by linarith),qX⟩
   rcases qY with ⟨e',qI,qS,qO⟩
   have z0:a7 (fun t=>(x' t)⁻¹) (2*(e*e')) :=(show e*mu=2*(e*e') by rw[qS];ring) ▸ qa
   refine ⟨e',qI,?_⟩
   exact ⟨Nat.mul_pos hγ.1 qI,qD ▸ q4,x',y',q1,q9,q8,z0,qO⟩
lemma cI {x₀ y₀:ℂ} (q1:y₀^2=x₀^5+x₀) :
 ∃ γ : ℂ → a3.Point,dv γ (al x₀ y₀ q1) 1 ∧ ∀ Bad:Finset ℂ,∀ᶠ t in nh,
   ∀ x y h,γ t=al x y h → x ∉ Bad:=by
 obtain ⟨x,y,q3,q7,qc,q8⟩:=b7 q1
 classical
 let γ : ℂ → a3.Point:=fun t =>
  if h:(y t)^2=(x t)^5+x t then al (x t) (y t) h else aa
 have hγeq:∀ᶠ t in nh,∃ h:(y t)^2=(x t)^5+x t,γ t=al (x t) (y t) h:=by
  filter_upwards [qc] with t ht;exact ⟨ht,dif_pos ht⟩
 have q5:Tendsto γ (nh) (nhds (al x₀ y₀ q1)):=by
  rw[Tendsto,TopologicalSpace.nhds_generateFrom]
  refine le_iInf₂ fun U ⟨hPU,hU⟩=>Filter.le_principal_iff.mpr (Filter.mem_map.mpr ?_)
  rcases hU with ⟨V,hV,rfl⟩ | ⟨V,hV,rfl⟩
  · rcases hPU with ⟨q,hqV,hq⟩;cases Option.some.inj hq
    filter_upwards [hγeq,(q3.prodMk_nhds q7).eventually (hV.mem_nhds hqV)] with t ⟨_,hg⟩ hn
    exact ⟨_,hn,by simp[hg,al,chartAffine]⟩
  · rcases hPU with ⟨q,hqV,hq⟩;simp only[al,chartInf] at hq
    by_cases hx₀:x₀=0
    · simp[hx₀] at hq
    simp only[hx₀,↓reduceIte,Option.some.injEq] at hq;subst hq
    filter_upwards [hγeq,q3.eventually (oN.mem_nhds hx₀),
     ((q3.inv₀ hx₀).prodMk_nhds (q7.div (q3.pow 3) (w0 3 hx₀))).eventually
      (hV.mem_nhds hqV)] with t ⟨_,hg⟩ hxt hn
    exact ⟨_,hn,by simp[hg,al,chartInf,hxt]⟩
 have q4:∀ Bad:Finset ℂ,∀ᶠ t in nh,∀ xa ya ha,γ t=al xa ya ha → xa ∉ Bad:=by
  intro Bad
  have q9:∃ m,0 < m ∧ a7 (fun t=>x t-x₀) m:=by
   rcases q8 with ⟨_,h⟩ | ⟨_,h,_⟩
   · exact ⟨1,Nat.one_pos,h⟩
   · exact ⟨2,by norm_num,h⟩
  rcases q9 with ⟨m,_,c,hc,qb⟩
  have hne0:∀ᶠ t in nh,x t ≠ x₀:=by
   filter_upwards [qb.eventually (oN.mem_nhds hc)] with t ht h0;exact ht (by simp[h0])
  have q6:∀ b ∈ Bad,∀ᶠ t in nh,x t ≠ b:=fun b _=>by
   by_cases hb:b=x₀
   · subst hb;exact hne0
   · exact q3.eventually (oN.mem_nhds (Ne.symm hb))
  filter_upwards [hγeq,(Filter.eventually_all_finset Bad).mpr q6]
   with t ⟨_,hg⟩ ha xa ya _ h1 hb
  rcases aw (hg.symm.trans h1) with ⟨qa,_⟩;exact ha xa hb qa
 exact ⟨γ,⟨Nat.one_pos,q5,x,y,q3,q7,hγeq,q8⟩,q4⟩
lemma dl (e:Perm a3.Point)
 (he:a3.IsNonconstSelfMorphism e) (qT:a3.IsNonconstSelfMorphism e.symm) :
 ∀ D ∈ a3.principalSubgroup,D.mapDomain e ∈ a3.principalSubgroup:=by
 let L:(a3.Point →₀ ℤ) →+ (a3.Point →₀ ℤ):=mapDomain.addMonoidHom e
 intro D hD;change L D ∈ a3.principalSubgroup
 refine AddSubgroup.closure_induction (p:=fun D _=>L D ∈ a3.principalSubgroup)
  ?_ (by rw[map_zero];exact zero_mem _)
  (fun _ _ _ _ h1 h2=>by rw[map_add];exact add_mem h1 h2)
  (fun _ _ h1=>by rw[map_neg];exact neg_mem h1) hD
 rintro D ⟨a,b,hN',hDeq⟩;have hN:a^2-b^2*fC ≠ 0:=hN'
 have qq:D=aP a b hN:=by
  ext P;rw[hDeq];exact (c9 a b hN P).symm
 let f:a3.Point → a3.Point:=e.symm;obtain ⟨A,B,d,k,Bad,q8,hd,qa⟩:=ch f qT e.symm.injective a b hN
 have qw:d^2-(0:Px)^2*fC ≠ 0:=by simp[hd]
 let R:a3.Point →₀ ℤ :=aP A B q8-(k:ℤ) • aP d 0 qw
 have qc:∀ (x₀ y₀:ℂ) (q1:y₀^2=x₀^5+x₀),R (al x₀ y₀ q1)=aK a b (f (al x₀ y₀ q1)):=by
  intro x₀ y₀ q1;let P:=al x₀ y₀ q1;obtain ⟨γ,hγ,q4⟩:=cI q1
  obtain ⟨e₁,qn,hfγ⟩:=ea qT e.symm.injective hγ q4;rw[oM] at hfγ
  have q7:∀ Bad':Finset ℂ,∀ᶠ t in nh,∀ xa ya ha,(f ∘ γ) t=al xa ya ha → xa ∉ Bad':=by
   intro Bad';rcases qg:f P with ⟨x₁,y₁,_⟩ | ⟨_,_⟩
   · have qj:=(cT qg hfγ).2.2;rcases qj with ⟨x',_,qf,_,hfγeq,q5⟩
     have z9:∃ m,0 < m ∧ a7 (fun t=>x' t-x₁) m:=by
      rcases q5 with ⟨_,h⟩ | ⟨_,h,_⟩
      · exact ⟨e₁,qn,h⟩
      · exact ⟨2*e₁,by omega,h⟩
     rcases z9 with ⟨_,_,c,hc,z3⟩
     have qG:∀ b' ∈ Bad',∀ᶠ t in nh,x' t ≠ b':=fun b' _=>by
      by_cases hb:b'=x₁
      · subst hb;filter_upwards [z3.eventually (oN.mem_nhds hc)] with t ht h0;exact ht (by simp[h0])
      · exact qf.eventually (oN.mem_nhds (Ne.symm hb))
     filter_upwards [hfγeq,(Filter.eventually_all_finset Bad').mpr qG]
      with t ⟨_,hg⟩ ha xa ya _ h1 hb
     rcases aw (hg.symm.trans h1) with ⟨z1,_⟩;exact ha xa hb z1
   · have qj:=(cT qg hfγ).2.2;rcases qj with ⟨x',_,hfγeq,qi,_,_,_⟩
     let B:ℝ:=(Bad'.sup (fun z=>Nat.ceil ‖z‖):ℕ)+1
     have qU:0 < B:=Nat.cast_add_one_pos _
     filter_upwards [hfγeq,qi.eventually (bN (0:ℂ)
      (one_div_pos.mpr qU))] with t ⟨hxt,_,hg⟩ hlt xa ya _ h1 hb
     rcases aw (hg.symm.trans h1) with ⟨rfl,_⟩;change dist _ _ < _ at hlt;rw[dR0,norm_inv] at hlt
     have qJ:B < ‖x' t‖:=by
      rwa[lt_div_iff₀ qU,inv_mul_lt_iff₀ (nP.mpr hxt),mO] at hlt
     have zb:(‖x' t‖) ≤ (Bad'.sup (fun z=>Nat.ceil ‖z‖):ℕ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Finset.le_sup (f:=fun z=>Nat.ceil ‖z‖) hb)
     dsimp[B] at qJ;linarith
  obtain ⟨e₂,qV,hffγ⟩:=ea he e.injective hfγ q7
  have z0:e₁=1:=by
   have qm:(e ∘ f ∘ γ) = γ:=funext fun t=>e.apply_symm_apply (γ t)
   have qg:e (f P)=P:=e.apply_symm_apply P;have h1:=hγ.2.2;have h2:=hffγ.2.2
   rw[show e (f (al x₀ y₀ q1))=al x₀ y₀ q1 from qg,qm] at h2;rcases h1 with ⟨x₁,y₁,_,_,z5,hb1⟩
   rcases h2 with ⟨x₂,y₂,_,_,qY,hb2⟩
   have qt:∀ᶠ t in nh,x₁ t-x₀=x₂ t-x₀:=by
    filter_upwards [z5,qY] with t ⟨_,h1⟩ ⟨_,h2⟩;rw[(aw (h1.symm.trans h2)).1]
   rcases hb1 with ⟨hy0,qH⟩ | ⟨hy0,qH,_⟩
   · have qA:=(hb2.resolve_right fun h=>hy0 h.1).2
     exact Nat.eq_one_of_mul_eq_one_right (bt (a8 qH qt) qA).symm
   · have qA:=(hb2.resolve_left fun h=>h.1 hy0).2.1
     have:=bt (a8 qH qt) qA;exact Nat.eq_one_of_mul_eq_one_right (by omega:e₁*e₂=1)
  rw[z0] at hfγ;rcases hγ.2.2 with ⟨x,y,qK,qO,hγeq,qj⟩
  have hc:∀ᶠ t in nh,(y t)^2=(x t)^5+x t:=by
   filter_upwards [hγeq] with t ⟨h,_⟩;exact h
  obtain ⟨qk,qp⟩:=aG q8 q1 qK qO hc qj;obtain ⟨qS,qW⟩:=aG qw q1 qK qO hc qj;have ql:=bk qW k
  simp only[R,fB,fM,iB,pM,sQ,c9];rcases qg:f (al x₀ y₀ q1) with ⟨x₁,y₁,qe⟩ | ⟨v₁,hv₁⟩
  · have hy₁:y₁^2=x₁^5+x₁:=by simpa [a3,ab] using qe
    have q5:=(cT qg hfγ).2.2;rcases q5 with ⟨x',y',qf,qC,hfγeq,za⟩
    have qX:∀ᶠ t in nh,(y' t)^2=(x' t)^5+x' t:=by
     filter_upwards [hfγeq] with t ⟨h,_⟩;exact h
    obtain ⟨qB,qF⟩:=aG hN hy₁ qf qC qX za
    have qh:=bt qp (a8 (ap ql qF) (by
     filter_upwards [hγeq,q4 Bad,hfγeq] with t ⟨ht,hγt⟩ hmb ⟨_,hfg⟩
     obtain ⟨xa,ya,_,qI,_,qm⟩:=qa (x t) (y t) ht (hmb _ _ ht hγt)
     rcases aw ((hγt ▸ qI).symm.trans hfg) with ⟨rfl,rfl⟩
     simp only[eZ,zM0,aZ] at *;exact qm.symm))
    change aK A B (al x₀ y₀ q1)-k*aK d 0 (al x₀ y₀ q1) =aK a b (al x₁ y₁ hy₁)
    have hz:((aK A B (al x₀ y₀ q1)).toNat:ℤ) =(k:ℤ)*((aK d 0 (al x₀ y₀ q1)).toNat:ℤ) +
      ((aK a b (al x₁ y₁ hy₁)).toNat:ℤ):=by exact_mod_cast qh
    rw[Int.toNat_of_nonneg qk,Int.toNat_of_nonneg qS,Int.toNat_of_nonneg qB] at hz;omega
  · have q5:=(cT qg hfγ).2.2;rcases q5 with ⟨x',y',hfγeq,qi,_,qN,z7⟩;rw[ac v₁ hv₁]
    let M:ℕ:=max a.natDegree (b.natDegree+3)
    have qR:∀ (p:Px) (K:ℕ),p ≠ 0 → p.natDegree ≤ K →
     a7 (fun t=>(x' t)⁻¹ ^ K*p.eval (x' t)) (2*(K-p.natDegree)):=by
     intro p K hp hpK;let dp:=p.natDegree
     have hl:a7 (fun t=>(Finset.range (dp+1)).sum fun i =>
      p.coeff i*(x' t)⁻¹ ^ (dp-i)) 0:=by
      refine au.mpr ⟨p.leadingCoeff,lN.mpr hp,?_⟩
      rw[show p.leadingCoeff=(Finset.range (dp+1)).sum
       (fun i=>if i=dp then p.coeff dp else 0) from by
        rw[Finset.sum_ite_eq',if_pos (fR.mpr (Nat.lt_succ_self _))];rfl]
      refine tendsto_finsetSum _ fun i hi => ?_
      have:i ≤ dp:=nS.mp (fR.mp hi)
      by_cases h:i=dp
      · subst h;simp
      · simp only[h,↓reduceIte]
        simpa [zero_pow (by omega:dp-i ≠ 0)] using (qi.pow (dp-i)).const_mul (p.coeff i)
     have qP:=bk qN (K-dp);rw[show (K-dp)*(2*1)=2*(K-dp) by ring] at qP
     refine a8 (by simpa using ap qP hl) ?_
     filter_upwards [hfγeq] with t ⟨hxt,_⟩;rw[eval_eq_sum_range,Finset.mul_sum,Finset.mul_sum]
     refine fG rfl fun i hi => ?_
     have:i ≤ dp:=nS.mp (fR.mp hi)
     rw[show (x' t)⁻¹ ^ K=(x' t)⁻¹ ^ (K-dp)*(x' t)⁻¹ ^ (dp-i)*(x' t)⁻¹ ^ i by
      rw[← pD,← pD];congr 1;omega]
     simp only[inv_pow];field_simp[w0 i hxt]
    have q9:a7 (fun t=>(x' t)⁻¹ ^ M*(a.eval (x' t)+b.eval (x' t)*y' t))
     (2*M-(a^2-b^2*fC).natDegree):=by
     have qL:∀ q3:b ≠ 0,a7 (fun t=>(x' t)⁻¹ ^ M*(b.eval (x' t)*y' t))
      (2*M-(2*b.natDegree+5)):=fun q3=>by
      have h1:=ap (qR b (M-3) q3 (by dsimp[M];omega)) z7;have:b.natDegree+3 ≤ M:=le_max_right _ _
      rw[show 2*(M-3-b.natDegree)+1=2*M-(2*b.natDegree+5) by omega] at h1
      refine a8 h1 ?_
      filter_upwards [hfγeq] with t ⟨hxt,_⟩
      rw[show (x' t)⁻¹ ^ M=(x' t)⁻¹ ^ (M-3)*(x' t)⁻¹ ^ 3 by
       rw[← pD];congr 1;omega,inv_pow];field_simp[hxt]
     by_cases qx:a=0
     · have q3:b ≠ 0:=fun h=>hN (by simp[qx,h])
       have qr:(a^2-b^2*fC).natDegree=2*b.natDegree+5:=by
        simp[qx,nU (w0 2 q3) bX,natDegree_pow,bG]
       rw[qr];exact a8 (qL q3) (eF fun _=>by simp[qx])
     · have qu:=qR a M qx (le_max_left _ _);have:a.natDegree ≤ M:=le_max_left _ _
       rw[show 2*(M-a.natDegree)=2*M-2*a.natDegree by omega] at qu
       by_cases q3:b=0
       · have qr:(a^2-b^2*fC).natDegree=2*a.natDegree:=by
          simp[q3,natDegree_pow]
         rw[qr];exact a8 qu (eF fun _=>by simp[q3])
       · have hB':=qL q3
         have qQ:(b^2*fC).natDegree=2*b.natDegree+5:=by
          rw[nU (w0 2 q3) bX,natDegree_pow,bG]
         have qs:(a^2).natDegree ≠ (-(b^2*fC)).natDegree:=by
          rw[nG,natDegree_pow,qQ];omega
         have qr:(a^2-b^2*fC).natDegree =max (2*a.natDegree) (2*b.natDegree+5):=by
          have qz:(a^2-b^2*fC).natDegree =max (a^2).natDegree (b^2*fC).natDegree:=by
           rw[sub_eq_add_neg];rcases lt_or_gt_of_ne qs with hlt | hgt
           · rw[natDegree_add_eq_right_of_natDegree_lt hlt,nG,max_eq_right (nG (b^2*fC) ▸ hlt).le]
           · rw[natDegree_add_eq_left_of_natDegree_lt hgt,max_eq_left (nG (b^2*fC) ▸ hgt).le]
          rw[qz,natDegree_pow,qQ]
         have:b.natDegree+3 ≤ M:=le_max_right _ _;rw[qr]
         by_cases hlt:2*b.natDegree+5 < 2*a.natDegree
         · rw[max_eq_left hlt.le]
           exact a8 (bp qu hB' (by omega))
            (eF fun _=>by ring)
         · have qy:2*a.natDegree < 2*b.natDegree+5:=by omega
           rw[max_eq_right qy.le]
           exact a8 (bp hB' qu (by omega))
            (eF fun _=>by ring)
    have z2:=bk qN M
    have qh:=bt (ap z2 qp)
     (a8 (ap ql q9) (by
      filter_upwards [hγeq,q4 Bad,hfγeq] with t ⟨ht,hγt⟩ hmb ⟨_,_,hfg⟩
      obtain ⟨xa,ya,_,qI,_,qm⟩:=qa (x t) (y t) ht (hmb _ _ ht hγt)
      rcases aw ((hγt ▸ qI).symm.trans hfg) with ⟨rfl,rfl⟩
      simp only[eZ,zM0,aZ] at *;rw[qm];ring))
    have z4:(a^2-b^2*fC).natDegree ≤ 2*M:=by
     dsimp[M]
     refine (natDegree_sub_le _ _).trans (max_le (nP0.trans (by omega)) ?_)
     by_cases q3:b=0
     · simp[q3]
     · rw[nU (w0 2 q3) bX,natDegree_pow,bG];omega
    have z6:aK a b aa = -((a^2-b^2*fC).natDegree:ℤ):=by
     simp[aK,aa,polyOrd,a3]
    rw[z6]
    have hz:(M*2:ℤ)+((aK A B (al x₀ y₀ q1)).toNat:ℤ) =(k:ℤ)*((aK d 0 (al x₀ y₀ q1)).toNat:ℤ) +
      ((2*M:ℤ)-((a^2-b^2*fC).natDegree:ℤ)):=by
     have:M*(2*1)+(aK A B (al x₀ y₀ q1)).toNat =
      k*(aK d 0 (al x₀ y₀ q1)).toNat+(2*M-(a^2-b^2*fC).natDegree):=qh
     omega
    rw[Int.toNat_of_nonneg qk,Int.toNat_of_nonneg qS] at hz;linarith
 have qo:L D=R:=by
  have qD:∀ P:a3.Point,P ≠ aa → (L D) P=R P:=by
   intro P hPi;rcases P with ⟨x₀,y₀,qd⟩ | ⟨v,hv⟩
   · have q1:y₀^2=x₀^5+x₀:=by simpa [a3,ab] using qd
     have hm:(D.mapDomain e) (e (e.symm (al x₀ y₀ q1)))=D (e.symm (al x₀ y₀ q1)) :=
      Finsupp.mapDomain_apply e.injective D _
     rw[eY] at hm;change (D.mapDomain e) (al x₀ y₀ q1)=R (al x₀ y₀ q1);rw[hm,hDeq,qc]
   · exact absurd (ac v hv) hPi
  have q6:L D-R=single aa ((L D-R) aa):=by
   ext P
   by_cases hP:P=aa
   · subst hP;simp
   · simp[qD P hP,Finsupp.single_eq_of_ne hP]
  have qb:a3.divisorDeg (L D-R)=0:=by
   rw[map_sub]
   have h1:a3.divisorDeg (L D)=0:=by
    change (D.mapDomain e).sum (fun _ n=>n)=0
    rw[Finsupp.sum_mapDomain_index (fun _=>rfl) (fun _ _ _=>rfl),qq]
    exact aF a b hN
   have h2:a3.divisorDeg R=0 :=sub_mem (aF A B q8)
     (zsmul_mem (aF d 0 qw) k)
   rw[h1,h2,sub_self]
  rw[q6,a3.deg_single] at qb;rw[qb,Finsupp.single_zero] at q6;exact sZ.mp q6
 rw[qo]
 exact sub_mem (bu A B q8)
  (zsmul_mem (bu d 0 qw) k)
lemma dW (g:a3.autGroup) :
 ∀ D ∈ a3.principalSubgroup,D.mapDomain g.1 ∈ a3.principalSubgroup:=by
 have q1:∀ e ∈ a3.autGroup,(∀ D ∈ a3.principalSubgroup,D.mapDomain e ∈ a3.principalSubgroup) ∧
  (∀ D ∈ a3.principalSubgroup,D.mapDomain e.symm ∈ a3.principalSubgroup):=by
  intro e he;induction he using Subgroup.closure_induction with
  | mem e h=>exact ⟨dl e h.1 h.2,dl e.symm h.2 h.1⟩
  | one=>exact ⟨fun D hD=>by change D.mapDomain id ∈ _;rwa[Finsupp.mapDomain_id],
   fun D hD=>by change D.mapDomain id ∈ _;rwa[Finsupp.mapDomain_id]⟩
  | mul e₁ e₂ _ _ h₁ h₂=>exact
   ⟨fun D hD=>by
    change D.mapDomain (e₁ ∘ e₂) ∈ _;rw[Finsupp.mapDomain_comp];exact h₁.1 _ (h₂.1 D hD),
    fun D hD=>by
     change D.mapDomain (e₂.symm ∘ e₁.symm) ∈ _
     rw[Finsupp.mapDomain_comp];exact h₂.2 _ (h₁.2 D hD)⟩
  | inv _ _ h=>exact ⟨h.2,h.1⟩
 exact (q1 g.1 g.2).1
noncomputable def bJ:a3.autGroup →* AE a3.Jacobian where
 toFun g:=QuotientAddGroup.lift (a3.principalSubgroup.comap a3.degZeroSubgroup.subtype)
  { toFun:=fun D=>qM ⟨D.1.mapDomain g.1,by
    change (D.1.mapDomain g.1).sum (fun _ n=>n)=0
    rw[Finsupp.sum_mapDomain_index (fun _=>rfl) (fun _ _ _=>rfl)];exact D.2⟩
    map_zero':=(qZ _).mpr (by
     change mapDomain g.1 0 ∈ a3.principalSubgroup
     rw[Finsupp.mapDomain_zero];exact zero_mem _)
    map_add':=fun D₁ D₂=>by
     let hmap:∀ E:a3.degZeroSubgroup,E.1.mapDomain g.1 ∈ a3.degZeroSubgroup :=fun E=>by
       change (E.1.mapDomain g.1).sum (fun _ n=>n)=0
       rw[Finsupp.sum_mapDomain_index (fun _=>rfl) (fun _ _ _=>rfl)];exact E.2
     symm;refine (d2 (hmap D₁) (hmap D₂)).trans ?_
     congr 1;ext;simp[Finsupp.mapDomain_add] }
  (fun D hD=>(qZ _).mpr (dW g D.1 hD))
 map_one':=by
  ext z;obtain ⟨D,rfl⟩:=QuotientAddGroup.mk_surjective z
  change qM _=qM D;congr 1;ext;simp
 map_mul' g₁ g₂:=by
  ext z;obtain ⟨D,rfl⟩:=QuotientAddGroup.mk_surjective z
  change qM _=qM _;congr 1;ext;simp[← Finsupp.mapDomain_comp]
lemma f0:a3.IsAutAction bJ:=by
 intro g D D' hD';change qM _=qM D';congr 1;ext P;simp[hD']
lemma eb (g:a3.autGroup) (P:a3.Point) :
 bJ g (ag P)=ag (g.1 P)-ag (g.1 aa):=by
 have h:ag (g.1 P)-ag (g.1 aa) =dr (single (g.1 P) 1-single (g.1 aa) 1)
   (by simp[map_sub,a3.deg_single]):=by
  unfold ag;rw[sub_eq_add_neg,il,d2];congr 1;ext Q;simp
 rw[h];refine f0 g _ _ ?_
 rw[Finsupp.mapDomain_sub,Finsupp.mapDomain_single,Finsupp.mapDomain_single]
lemma f5 (g:a3.autGroup) (P:a3.Point) :
 g.1 (bs P)=bs (g.1 P):=by
 have hsum:∀ Q,ag (g.1 Q)+ag (g.1 (bs Q))=(2:ℤ) • ag (g.1 aa):=fun Q=>by
  have h0:=gC (bJ g) (cf Q);rw[map_add,map_zero,eb,eb] at h0
  rw[zM];exact eq_of_sub_eq_zero (by rw[← h0];abel)
 have hW:(2:ℤ) • ag (g.1 aa)=0:=by
  by_contra hne;set R:=g.1 aa
  have q7:bs R ≠ R:=fun h=>hne (by
   rw[zM];conv_lhs=>arg 2;rw[← h]
   exact cf R)
  have q6:R ≠ aa:=fun h=>q7 (by rw[h];rfl)
  have q1:∀ Q,g.1 Q=R:=fun Q=>by
   let D:a3.Point →₀ ℤ :=single (g.1 Q) 1+single (g.1 (bs Q)) 1 +
     (2:ℤ) • single (bs R) 1-(4:ℤ) • single aa 1
   have q8:D ∈ a3.principalSubgroup:=by
    have h0:ag (g.1 Q)+ag (g.1 (bs Q))+(2:ℤ) • ag (bs R)=0:=by
     rw[hsum Q,eK,smul_neg,add_neg_cancel]
    have heq:ag (g.1 Q)+ag (g.1 (bs Q))+(2:ℤ) • ag (bs R) =
     dr D (by simp[D,map_sub,map_add,a3.deg_single]):=by
     classical
     rw[zM];unfold ag;simp only[d2]
     congr 1;ext S;simp[D,bY];split_ifs <;> ring
    have qb:a3.divisorDeg D=0:=by
     simp[D,map_sub,map_add,a3.deg_single]
    rw[heq] at h0;exact (qZ (⟨D,qb⟩ : a3.degZeroSubgroup)).mp h0
   obtain ⟨a,b,hN,hDeq⟩:=cg q8 (fun x y hy=>by
    classical
    simp only[D,fB,fA,fM,iB,iA,pM,sQ,bY]
    rw[if_neg (aB x y hy).symm];split_ifs <;> omega)
   have qc : -4 ≤ D aa:=by
    classical
    simp only[D,fB,fA,fM,iB,iA,pM,sQ,bY];split_ifs <;> omega
   have q9:D aa = -((a^2-b^2*fC).natDegree:ℤ):=by
    rw[hDeq];simp[aK,aa,polyOrd,a3]
   obtain ⟨rfl,ha,_⟩:=cu hN (by omega)
   have q5:D R=D (bs R):=by
    rw[hDeq,hDeq];rcases hR:R with ⟨x,y,h'⟩ | ⟨v,hv⟩
    · by_cases hy0:y=0
      · subst hy0;simp[bs]
      · simp[aK,bs,polyOrd,hy0,ha]
    · exact absurd (hR.trans (ac v hv)) q6
   have qa:bs R ≠ aa:=by
    rcases hR:R with ⟨_,_,_⟩ | ⟨v,hv⟩
    · intro hc;cases hc
    · exact absurd (hR.trans (ac v hv)) q6
   have q4:2 ≤ D (bs R):=by
    classical
    simp only[D,fB,fA,fM,iB,iA,pM,sQ,bY]
    rw[if_neg qa.symm];split_ifs <;> omega
   rw[← q5] at q4
   classical
   have q3:(if g.1 Q=R then (1:ℤ) else 0) +(if g.1 (bs Q)=R then 1 else 0) ≥ 2:=by
    simp only[D,fB,fA,fM,iB,iA,pM,sQ,bY] at q4
    simp only[if_neg q7,if_neg q6.symm,mZ0,aZ,sub_zero] at q4;exact q4
   by_cases h1:g.1 Q=R
   · exact h1
   · rw[if_neg h1] at q3;split_ifs at q3 <;> omega
  exact aB 0 0 (by norm_num) (g.1.injective ((q1 co).trans (q1 aa).symm))
 exact (cW _ _).mp ((hsum P).trans hW)
lemma fO (g:a3.autGroup) (z9:g.1 aa=aa) :
 ∃ k:Fin 8,g.1=aj^(k:ℕ):=by
 have kg:∀ c:ℂ,∃ r:ℂ,∀ x y (hy:y^2=x^5+x),(∃ y' q7,g.1 (al x y hy)=al c y' q7) ↔ x=r:=by
  intro c
  have zV:(X-C c)^2-(0:Px)^2*fC ≠ 0:=by simp[xN c]
  let D:=(aP (X-C c) 0 zV).mapDomain g.1.symm
  have vk:D ∈ a3.principalSubgroup:=dW g⁻¹ _
   (bu _ _ zV)
  have zG:∀ P,D P=aK (X-C c) 0 (g.1 P):=fun P=>by
   have hm:=Finsupp.mapDomain_apply g.1.symm.injective (aP (X-C c) 0 zV) (g.1 P)
   rw[Equiv.symm_apply_apply] at hm;exact hm
  have jg:∀ x y (hy:y^2=x^5+x),0 ≤ D (al x y hy):=fun x y hy=>by
   rw[zG];rcases qN:g.1 (al x y hy) with ⟨x',y',h'⟩ | ⟨v,hv⟩
   · have q7:y'^2=x'^5+x':=by simpa [a3,ab] using h'
     obtain ⟨xb,yb,zQ,v7,v6,jR⟩:=b7 q7;exact (aG zV q7 zQ v7 v6 jR).1
   · exfalso;exact aB x y hy (g.1.injective
      ((qN.trans (ac v hv)).trans z9.symm))
  obtain ⟨a,b,hN,hDeq⟩:=cg vk jg
  have vn:D aa = -2:=by
   rw[zG,z9];simp[aK,aa,polyOrd,a3,natDegree_pow]
  have jY:D aa = -((a^2-b^2*fC).natDegree:ℤ):=by
   rw[hDeq];simp[aK,aa,polyOrd,a3]
  obtain ⟨rfl,ha,_⟩:=cu hN (by omega)
  have jE:a.natDegree=1:=by
   simp only[zero_pow (by norm_num:2 ≠ 0),zM0,sub_zero,natDegree_pow] at jY;omega
  obtain ⟨r,hr⟩:=IsAlgClosed.exists_root a (by rw[dE ha,jE];norm_num);obtain ⟨q,hq⟩:=dR.mpr hr
  have qs:q ≠ 0:=fun h=>ha (by rw[hq,h,mZ0])
  have kO:q.natDegree=0:=by
   have:=nU (xN r) qs;rw[← hq,jE,natDegree_X_sub_C] at this;omega
  obtain ⟨u,hu⟩:=natDegree_eq_zero.mp kO
  have kI:u ≠ 0:=fun h=>qs (by rw[← hu,h,C_0])
  refine ⟨r,fun x y hy => ?_⟩
  have z5:0 < aK a 0 (al x y hy) ↔ x=r:=by
   constructor
   · intro hp;by_contra hne
     exact (ne_of_gt hp) (b9 hN hy
      (by simp[hq,← hu,kI,s0.mpr hne]))
   · rintro rfl;have hsum:=cC hN x y hy
     have kX:(a^2-0^2*fC).rootMultiplicity x=2:=by
      simp only[zero_pow (by norm_num:2 ≠ 0),zM0,sub_zero,hq,← hu,mW,
       rootMultiplicity_mul (m0 (w0 2 (xN x))
        (w0 2 (C_ne_zero.mpr kI))),
       d9,rX,
       rZ (p:=C u^2) (by simp[w0 2 kI])]
     rw[kX] at hsum
     by_cases hy0:y=0
     · subst hy0;simp only[↓reduceDIte] at hsum;omega
     · have z3:aK a 0 (al x (-y) (by linear_combination hy)) =
        aK a 0 (al x y hy):=by simp[aK,al,polyOrd,hy0,ha]
       simp only[hy0,↓reduceDIte,z3] at hsum;omega
  rw[← z5,← hDeq,zG];rcases qN:g.1 (al x y hy) with ⟨x',y',h'⟩ | ⟨v,hv⟩
  · have q7:y'^2=x'^5+x':=by simpa [a3,ab] using h'
    have jt:Genus2Curve.Point.affine x' y' h'=al x' y' q7:=rfl;symm;constructor
    · intro hp;rw[jt] at hp
      have zY:x'=c:=by
       by_contra hne;have h0:aK (X-C c) 0 (al x' y' q7)=0 :=b9 zV q7 (by simpa using s0.mpr hne)
       rw[h0] at hp;exact iR 0 hp
      subst zY;exact ⟨y',q7,rfl⟩
    · rintro ⟨_,_,heq⟩;rw[jt] at heq ⊢;rcases aw heq with ⟨rfl,_⟩;have hsum:=cC zV x' y' q7
      have kX:((X-C x')^2-0^2*fC).rootMultiplicity x'=2:=by
       simp[d9,rX]
      rw[kX] at hsum
      by_cases hy0:y'=0
      · subst hy0;simp only[↓reduceDIte] at hsum;omega
      · have hc2:aK (X-C x') 0 (al x' (-y') (by linear_combination q7)) =
         aK (X-C x') 0 (al x' y' q7):=by
         simp[aK,al,polyOrd,hy0,xN x']
        simp only[hy0,↓reduceDIte,hc2] at hsum;omega
  · exfalso;exact aB x y hy (g.1.injective
     ((qN.trans (ac v hv)).trans z9.symm))
 have vp:(X:Px)^2-(0:Px)^2*fC ≠ 0:=by simp[X_ne_zero]
 obtain ⟨v8,jB⟩:=kg 0
 let xg:ℂ → ℂ:=fun x =>
  let y:=(af x).choose;let hy:=(af x).choose_spec
  match g.1 (al x y hy) with | .affine x' _ _=>x' | .inf _ _=>0
 have q3:∀ x y (hy:y^2=x^5+x),∃ y' q7,g.1 (al x y hy)=al (xg x) y' q7:=by
  intro x y hy;set y₀:=(af x).choose;have q8:y₀^2=x^5+x:=(af x).choose_spec
  rcases qN:g.1 (al x y₀ q8) with ⟨x',y',h'⟩ | ⟨v,hv⟩
  · have q7:y'^2=x'^5+x':=by simpa [a3,ab] using h'
    have kV:xg x=x':=by dsimp[xg];rw[qN]
    rw[kV];rcases qE.mp (hy.trans q8.symm) with rfl | rfl
    · exact ⟨y',q7,qN⟩
    · have hh:al x (-y₀) hy=bs (al x y₀ q8):=rfl
      rw[hh,f5,qN];exact ⟨-y',by linear_combination q7,rfl⟩
  · exact False.elim (aB x y₀ q8 (g.1.injective
     ((qN.trans (ac v hv)).trans z9.symm)))
 have zm:∃ α β : ℂ,α ≠ 0 ∧ ∀ x,xg x = α * x + β:=by
  have zo:∀ e ∈ a3.autGroup,∃ (p q r:Px) (S:Finset ℂ),r ≠ 0 ∧ ∀ x y (hy:y^2=x^5+x),x ∉ S →
     ∃ x' y' q7,e (al x y hy)=al x' y' q7 ∧ r.eval x ≠ 0 ∧ x'=(p.eval x+q.eval x*y)/r.eval x:=by
   have hgen:∀ (e:Perm a3.Point),a3.IsNonconstSelfMorphism e → ∃ (p q r:Px) (S:Finset ℂ),r ≠ 0 ∧
     ∀ x y (hy:y^2=x^5+x),x ∉ S → ∃ x' y' q7,e (al x y hy)=al x' y' q7 ∧
       r.eval x ≠ 0 ∧ x'=(p.eval x+q.eval x*y)/r.eval x:=by
    intro e ⟨_,rx,ry,hdx,hdy,S,hS⟩
    classical
    let Bad:Finset ℂ:=rx.d.roots.toFinset ∪ ry.d.roots.toFinset ∪
     S.biUnion (fun P=>match P with | .affine x _ _ => {x} | .inf _ _ => ∅)
    refine ⟨rx.a,rx.b,rx.d,Bad,hdx,fun x y hy hx => ?_⟩
    have h1:rx.d.eval x ≠ 0:=fun h0=>hx (fL _
     (fL _ (by simp[rP hdx,IsRoot,h0])))
    have h2:ry.d.eval x ≠ 0:=fun h0=>hx (fL _
     (fU _ (by simp[rP hdy,IsRoot,h0])))
    have h3:al x y hy ∉ S:=fun hm=>hx (fU _
     (fU0.mpr ⟨al x y hy,hm,by simp[al]⟩))
    obtain ⟨h',kD⟩:=hS x y (by simpa [a3,ab] using hy) h3 h1 h2
    exact ⟨rx.eval x y,ry.eval x y,by simpa [a3,ab] using h',kD,h1,rfl⟩
   have k1:∀ e ∈ a3.autGroup,a3.IsNonconstSelfMorphism e ∧ a3.IsNonconstSelfMorphism e.symm:=by
    have zs:∀ (e₁ e₂:Perm a3.Point),a3.IsNonconstSelfMorphism e₁ → a3.IsNonconstSelfMorphism e₂ →
     a3.IsNonconstSelfMorphism (e₁*e₂):=by
     classical
     intro e₁ e₂ h₁ h₂;rcases h₁ with ⟨kv,q6,q4,zc,qQ,zk,hS₁⟩;rcases h₂ with ⟨qG,q1,q5,qe,qf,qV,hS₂⟩
     obtain ⟨Ax,Bx,dx,kx,zD,_,j1,jQ⟩ :=ch e₂ ⟨qG,q1,q5,qe,qf,qV,hS₂⟩ e₂.injective
       q6.a q6.b (by
        by_cases h0:q6.a^2-q6.b^2*fC=0
        · exfalso
          have jw:q6.b=0:=by
           by_contra hb
           have vi:(q6.b^2*fC).natDegree=2*q6.b.natDegree+5:=by
            rw[nU (w0 2 hb) bX,natDegree_pow,bG]
           have:=gC natDegree (sZ.mp h0);rw[natDegree_pow,vi] at this;omega
          have jX:q6.a=0:=q0.mp (by simpa [jw] using h0)
          let B0:Finset ℂ:=q6.d.roots.toFinset ∪ q4.d.roots.toFinset ∪
           zk.biUnion (fun P=>match P with | .affine x _ _ => {x} | .inf _ _ => ∅)
          obtain ⟨z₁,k0⟩:=b5 B0;obtain ⟨z₂,qi⟩:=b5 (insert z₁ B0)
          obtain ⟨vh,jG⟩:=b5 (insert z₂ (insert z₁ B0))
          have zr:∀ z ∉ B0,∃ w hw,e₁ (al z w hw)=co:=fun z hz=>by
           obtain ⟨w,hw⟩:=af z
           have j0:q6.d.eval z ≠ 0:=fun h=>hz (fL _
            (fL _ (by simp[rP zc,IsRoot,h])))
           have zT:q4.d.eval z ≠ 0:=fun h=>hz (fL _
            (fU _ (by simp[rP qQ,IsRoot,h])))
           have jW:al z w hw ∉ zk:=fun hm=>hz (fU _
            (fU0.mpr ⟨_,hm,by simp[al]⟩))
           obtain ⟨h',kD⟩:=hS₁ z w (by simpa [a3,ab] using hw) jW j0 zT
           have hx0:q6.eval z w=0:=by simp[RatCoord.eval,jX,jw]
           have hy0:q4.eval z w=0:=q0.mp
            (by simpa [a3,ab,hx0] using h')
           exact ⟨w,hw,kD.trans (aY (h₁:=by simpa [a3,ab] using h')
            (h₂:=by norm_num) hx0 hy0)⟩
          obtain ⟨w₁,jx,zR⟩:=zr z₁ k0;simp only[fI,not_or] at qi;obtain ⟨w₂,jr,j8⟩:=zr z₂ qi.2
          exact qi.1
           (aw (e₁.injective (j8.trans zR.symm))).1
        · exact h0)
     obtain ⟨Dx,Ex,zS,zz,qT,kC,jp,jh⟩ :=ch e₂ ⟨qG,q1,q5,qe,qf,qV,hS₂⟩ e₂.injective
       q6.d 0 (by simp[zc])
     let qJ:=hC (zS^zz*Ax,zS^zz*Bx) (Dx,-Ex);let qO:=dx^kx*(Dx^2-Ex^2*fC)
     have kh:qO ≠ 0:=m0 (w0 kx j1) kC;let q9:=q1.d*q5.d;let qa:Px × Px:=(q1.a*q5.d,q1.b*q5.d)
     let qq:Px × Px:=(q5.a*q1.d,q5.b*q1.d);let ky:ℕ:=max q4.a.natDegree (q4.b.natDegree+1)
     let je:=d3 q4.a ky qa q9;let jc:=hC (d3 q4.b (ky-1) qa q9) qq
     let Ay:=je.1+jc.1;let By:=je.2+jc.2
     obtain ⟨Dy,Ey,zU,zB,qS,kY,jm,jd⟩ :=ch e₂ ⟨qG,q1,q5,qe,qf,qV,hS₂⟩ e₂.injective
       q4.d 0 (by simp[qQ])
     let qL:=hC (zU^zB*Ay,zU^zB*By) (Dy,-Ey);let qK:=q9^ky*(Dy^2-Ey^2*fC)
     have zX:qK ≠ 0 :=m0 (w0 ky (m0 qe qf)) kY
     let k5:Finset ℂ → Finset a3.Point:=fun B=>B.biUnion fun z =>
      let w:=(af z).choose;let hw:=(af z).choose_spec
      {al z w hw,al z (-w) (by linear_combination hw)}
     let zj:Finset a3.Point:=qV ∪ zk.image e₂.symm ∪
      k5 (zD ∪ qT ∪ qS ∪ q1.d.roots.toFinset ∪ q5.d.roots.toFinset)
     refine ⟨kv.comp qG,⟨qJ.1,qJ.2,qO⟩,⟨qL.1,qL.2,qK⟩,
      kh,zX,zj,fun x y h hnS hdenx_ev hdeny_ev => ?_⟩
     have hy:y^2=x^5+x:=by simpa [a3,ab] using h
     have qc:∀ z ∈ zD ∪ qT ∪ qS ∪ q1.d.roots.toFinset ∪ q5.d.roots.toFinset,x ≠ z:=fun z hz heq=>by
      subst heq;apply hnS;refine fU _ (fU0.mpr ⟨x,hz,?_⟩)
      rcases qE.mp (hy.trans (af x).choose_spec.symm)
       with rfl | rfl <;> simp[al]
     have v0:al x y hy ∉ qV:=fun hm =>
      hnS (fL _ (fL _ hm))
     have zg:q1.d.eval x ≠ 0:=fun h0=>qc x (fL _
      (fU _ (by simp[rP qe,IsRoot,h0]))) rfl
     have zp:q5.d.eval x ≠ 0:=fun h0=>qc x (fU _
      (by simp[rP qf,IsRoot,h0])) rfl
     obtain ⟨h₂',qb⟩:=hS₂ x y h v0 zg zp
     have jT:Genus2Curve.Point.affine (q1.eval x y) (q5.eval x y) h₂' ∉ zk:=fun hm =>
      hnS (fL _ (fU _
       (fE.mpr ⟨_,hm,e₂.symm_apply_eq.mpr qb.symm⟩)))
     have j4:x ∉ zD:=fun hm=>qc x (fL _
      (fL _ (fL _ (fL _ hm)))) rfl
     have kk:x ∉ qT:=fun hm=>qc x (fL _
      (fL _ (fL _ (fU _ hm)))) rfl
     have zZ:x ∉ qS:=fun hm=>qc x (fL _
      (fL _ (fU _ hm))) rfl
     obtain ⟨x',y',_,kW,hdx_ev,kP⟩:=jQ x y hy j4;obtain ⟨vo,_,_,kc,zh,zb⟩:=jh x y hy kk
     obtain ⟨v1,_,_,k8,zq,qU⟩:=jd x y hy zZ
     rcases aw (h₁:=by simpa [a3,ab] using h₂') (qb.symm.trans kW) with ⟨rfl,rfl⟩
     rcases aw (h₁:=by simpa [a3,ab] using h₂') (qb.symm.trans kc) with ⟨ja,_⟩;subst ja
     rcases aw (h₁:=by simpa [a3,ab] using h₂') (qb.symm.trans k8) with ⟨kl,_⟩;subst kl
     simp only[eZ,zM0,aZ] at zb qU
     have qH:(Dx^2-Ex^2*fC).eval x ≠ 0 :=fun h0=>hdenx_ev (by simp[qO,h0])
     have qI:(Dy^2-Ey^2*fC).eval x ≠ 0 :=fun h0=>hdeny_ev (by simp[qK,h0])
     have qk:(Dx^2-Ex^2*fC).eval x =(Dx.eval x+Ex.eval x*y)*(Dx.eval x-Ex.eval x*y):=by
      simp only[eS,eW,eV,ab,← hy];ring
     have qn:(Dy^2-Ey^2*fC).eval x =(Dy.eval x+Ey.eval x*y)*(Dy.eval x-Ey.eval x*y):=by
      simp only[eS,eW,eV,ab,← hy];ring
     have zE:Dx.eval x+Ex.eval x*y ≠ 0:=fun h0 =>
      qH (by rw[qk,h0,zM0])
     have zL:Dy.eval x+Ey.eval x*y ≠ 0:=fun h0 =>
      qI (by rw[qn,h0,zM0])
     have kw:q6.d.eval (q1.eval x y) ≠ 0:=fun h0 =>
      zE (by rw[zb,h0,mZ0])
     have kt:q4.d.eval (q1.eval x y) ≠ 0:=fun h0 =>
      zL (by rw[qU,h0,mZ0])
     obtain ⟨h₁',zy⟩:=hS₁ _ _ h₂' jT kw kt
     have z0:RatCoord.eval ⟨qJ.1,qJ.2,qO⟩ x y =q6.eval (q1.eval x y) (q5.eval x y):=by
      change ((qJ.1.eval x+qJ.2.eval x*y)/qO.eval x) =
       (q6.a.eval (q1.eval x y)+q6.b.eval (q1.eval x y)*q5.eval x y) /q6.d.eval (q1.eval x y)
      simp only[qO,eV,eW];rw[fe _ _ hy,qk];simp only[eV,eW,eG]
      have h1:(zS.eval x)^zz*Ax.eval x+(zS.eval x)^zz*Bx.eval x*y =(zS.eval x)^zz*(dx.eval x)^kx *
        (q6.a.eval (q1.eval x y)+q6.b.eval (q1.eval x y)*q5.eval x y):=by
       linear_combination (zS.eval x)^zz*kP
      have kj:Dx.eval x-Ex.eval x*y ≠ 0:=fun h0 =>
       qH (by rw[qk,h0,mZ0])
      rw[show Dx.eval x + -Ex.eval x*y=Dx.eval x-Ex.eval x*y by ring,h1,zb]
      have kQ:=w0 kx hdx_ev;have j3:=w0 zz zh;field_simp[kQ,j3,kw,kj]
     have z6:RatCoord.eval ⟨qL.1,qL.2,qK⟩ x y =q4.eval (q1.eval x y) (q5.eval x y):=by
      have qC:q9.eval x ≠ 0:=by simp[q9,zg,zp]
      have jb:Ay.eval x+By.eval x*y=(q9.eval x)^ky *
       (q4.a.eval (q1.eval x y)+q4.b.eval (q1.eval x y)*q5.eval x y):=by
       have h1:=ei (k:=ky) q4.a (le_max_left _ _) qa q9 hy qC
       have h2:=ei (k:=ky-1) q4.b (by dsimp[ky];omega) qa q9 hy qC
       have h3:=fe (d3 q4.b (ky-1) qa q9) qq hy
       have ve:(qa.1.eval x+qa.2.eval x*y)/q9.eval x=q1.eval x y:=by
        simp only[qa,q9,RatCoord.eval,eV];field_simp[zg,zp]
       have v5:qq.1.eval x+qq.2.eval x*y=q9.eval x*q5.eval x y:=by
        simp only[qq,q9,RatCoord.eval,eV];field_simp[zg,zp]
       simp only[Ay,By,je,jc,eD]
       rw[add_mul,add_add_add_comm,h1,h3,h2,ve,v5,show (q9.eval x)^ky=(q9.eval x)^(ky-1)*q9.eval x
        from (pow_sub_one_mul (by dsimp[ky];omega) (q9.eval x)).symm];ring
      change ((qL.1.eval x+qL.2.eval x*y)/qK.eval x) =
       (q4.a.eval (q1.eval x y)+q4.b.eval (q1.eval x y)*q5.eval x y) /q4.d.eval (q1.eval x y)
      simp only[qK,eV,eW];rw[fe _ _ hy,qn];simp only[eV,eW,eG]
      have h1:(zU.eval x)^zB*Ay.eval x+(zU.eval x)^zB*By.eval x*y =(zU.eval x)^zB*(q9.eval x)^ky *
        (q4.a.eval (q1.eval x y)+q4.b.eval (q1.eval x y)*q5.eval x y):=by
       linear_combination (zU.eval x)^zB*jb
      have kz:Dy.eval x-Ey.eval x*y ≠ 0:=fun h0 =>
       qI (by rw[qn,h0,mZ0])
      rw[show Dy.eval x + -Ey.eval x*y=Dy.eval x-Ey.eval x*y by ring,h1,qU]
      have kQ:=w0 ky qC;have j3:=w0 zB zq;field_simp[kQ,j3,kt,kz]
     refine ⟨by rwa[z0,z6],?_⟩
     change e₁ (e₂ _)=_;rw[qb,zy];simp only[z0,z6]
    have zv:a3.IsNonconstSelfMorphism (1:Perm a3.Point) :=
     ⟨cJ,⟨X,0,1⟩,⟨0,1,1⟩,one_ne_zero,one_ne_zero,∅,
      fun x y h _ _ _=>⟨by simpa [RatCoord.eval] using h,by simp[RatCoord.eval]⟩⟩
    exact fun e he=>Subgroup.closure_induction (fun _ h=>h) ⟨zv,zv⟩
     (fun e₁ e₂ _ _ h₁ h₂=>⟨zs e₁ e₂ h₁.1 h₂.1,zs e₂.symm e₁.symm h₂.2 h₁.2⟩)
     (fun _ _ h=>⟨h.2,h.1⟩) he
   exact fun e he=>hgen e (k1 e he).1
  obtain ⟨p,q,r,S,hr,hS⟩:=zo g.1 g.2
  have v3:q=0:=by
   classical
   refine b6 (S:=S ∪ fC.roots.toFinset) fun x hx => ?_
   simp only[Finset.mem_union,mT,rP bX,IsRoot,ab,not_or] at hx;obtain ⟨y,hy⟩:=af x
   have hy0:y ≠ 0:=fun h0=>hx.2 (by rw[← hy,h0];norm_num)
   obtain ⟨x₁,_,_,h1,zP,zR⟩:=hS x y hy hx.1
   obtain ⟨x₂,_,_,h2,_,j8⟩:=hS x (-y) (by linear_combination hy) hx.1;rcases q3 x y hy with ⟨_,_,kA⟩
   rcases q3 x (-y) (by linear_combination hy) with ⟨_,_,jO⟩
   have k9:x₁=x₂ :=(aw (h1.symm.trans kA)).1.trans (aw (jO.symm.trans h2)).1
   rw[zR,j8,div_eq_div_iff zP zP] at k9
   exact mR (m0 (m0 (by norm_num:(2:ℂ) ≠ 0) hy0) zP)
    (by linear_combination k9)
  subst v3;obtain ⟨f,d,hd,jj,jo⟩:=dX p r hr
  have qA:∀ x ∉ S,d.eval x ≠ 0 ∧ xg x=f.eval x/d.eval x:=fun x hx=>by
   obtain ⟨y,hy⟩:=af x;obtain ⟨x₁,_,_,h1,zP,zR⟩:=hS x y hy hx;rcases q3 x y hy with ⟨_,_,kA⟩
   have vc:xg x=x₁:=(aw (kA.symm.trans h1)).1;simp only[eZ,zM0,aZ] at zR
   exact ⟨(jo x zP).1,vc.trans (zR.trans (jo x zP).2)⟩
  have zJ:d.natDegree=0:=by
   by_contra zl
   obtain ⟨z,hz⟩:=IsAlgClosed.exists_root d
    (by rw[dE hd];exact (WithBot.coe_pos.mpr (Nat.pos_of_ne_zero zl)).ne')
   have js:f.eval z ≠ 0:=(bc.mp jj z).resolve_right (not_not.mpr hz);obtain ⟨yz,jl⟩:=af z
   obtain ⟨γ,hγ,qD⟩:=cI jl;rcases q3 z yz jl with ⟨kH,q7,jP⟩
   have kq:Tendsto (g.1 ∘ γ) (nh) (nhds (al (xg z) kH q7)):=by
    have k2:Continuous g.1:=by
     have j5:∀ e ∈ a3.autGroup,Continuous e ∧ Continuous e.symm:=fun e he =>
      Subgroup.closure_induction (fun _ h=>⟨h.1.1,h.2.1⟩)
       ⟨cJ,cJ⟩
       (fun _ _ _ _ h1 h2=>⟨h1.1.comp h2.1,h2.2.comp h1.2⟩)
       (fun _ _ h=>⟨h.2,h.1⟩) he
     exact (j5 g.1 g.2).1
    rw[← jP];exact (k2.tendsto _).comp hγ.2.1
   have zW:IsOpen (a3.chartAffine ⁻¹' (some '' Metric.ball (xg z,kH) 1)) :=
    oG (Or.inl ⟨_,Metric.isOpen_ball,rfl⟩)
   rcases hγ.2.2 with ⟨xb,yb,zQ,_,hγeq,_⟩
   have j6:∀ᶠ t in nh,‖f.eval (xb t)/d.eval (xb t)‖ < ‖xg z‖ + 1:=by
    filter_upwards [hγeq,qD S,kq.eventually (zW.mem_nhds
     ⟨(xg z,kH),by simp,rfl⟩)] with t ⟨ht,hγt⟩ kd ⟨q,hq,hc⟩
    rcases q3 (xb t) (yb t) ht with ⟨ya,kJ,hgt⟩
    have kZ:(g.1 ∘ γ) t=al (xg (xb t)) ya kJ:=by dsimp;rw[hγt,hgt]
    simp only[kZ,al,chartAffine,Option.some.injEq] at hc;rw[hc] at hq
    have j0:dist (xg (xb t)) (xg z) < 1:=by
     rw[mK,Prod.dist_eq,max_lt_iff] at hq;exact hq.1
    rw[← (qA (xb t) (kd _ _ ht hγt)).2];rw[dN] at j0
    have:=norm_sub_norm_le (xg (xb t)) (xg z);linarith
   have k4:=(f.continuous.continuousAt.tendsto.comp zQ).eventually
    (bN (f.eval z) (half_pos (nP.mpr js)))
   have kM:d.eval z=0:=by assumption
   have zF:Tendsto (fun t=>d.eval (xb t)) (nh) (nhds 0):=by
    have h1:Tendsto (fun w=>d.eval w) (nhds z) (nhds 0):=by
     rw[← kM];exact d.continuous.tendsto z
    exact h1.comp zQ
   have k7:=zF.eventually (bN (0:ℂ)
    (show 0 < ‖f.eval z‖ / (4*(‖xg z‖ + 2)) from div_pos (nP.mpr js) (by positivity)))
   rcases (j6.and (k4.and (k7.and ((qD S).and hγeq)))).exists with ⟨t,jU,jk,j7,kd,ht,hγt⟩
   have jS:d.eval (xb t) ≠ 0:=(qA (xb t) (kd _ _ ht hγt)).1
   change dist _ _ < _ at jk j7;rw[dN] at jk;rw[dR0] at j7
   have jC : ‖f.eval z‖ / 2 < ‖f.eval (xb t)‖:=by
    have h1:=norm_sub_norm_le (f.eval z) (f.eval (xb t))
    have h2 : ‖f.eval z-f.eval (xb t)‖ < ‖f.eval z‖ / 2:=by rwa[norm_sub_rev]
    linarith
   rw[norm_div,div_lt_iff₀ (nP.mpr jS)] at jU
   have:=(lt_div_iff₀ (show (0:ℝ) < 4*(‖xg z‖ + 2) by positivity)).mp j7
   have : ‖d.eval (xb t)‖ * (‖xg z‖ + 1) ≤ ‖d.eval (xb t)‖ * (‖xg z‖ + 2):=by
    nlinarith[nN (d.eval (xb t))]
   nlinarith[nN (d.eval (xb t)),nN (xg z)]
  obtain ⟨c,hc⟩:=natDegree_eq_zero.mp zJ
  have vq:c ≠ 0:=fun h0=>hd (by rw[← hc,h0,C_0])
  let P:Px:=C c⁻¹ * f
  have za:∀ x,xg x=P.eval x:=by
   have kp:∀ x ∉ S,xg x=P.eval x:=fun x hx=>by
    rw[(qA x hx).2,← hc];simp[P,div_eq_inv_mul]
   intro x
   by_cases hxS:x ∈ S
   ·
    have k2:Continuous g.1:=by
     have j5:∀ e ∈ a3.autGroup,Continuous e ∧ Continuous e.symm:=fun e he =>
      Subgroup.closure_induction (fun _ h=>⟨h.1.1,h.2.1⟩) ⟨cJ,cJ⟩
       (fun _ _ _ _ h1 h2=>⟨h1.1.comp h2.1,h2.2.comp h1.2⟩) (fun _ _ h=>⟨h.2,h.1⟩) he
     exact (j5 g.1 g.2).1
    obtain ⟨y,hy⟩:=af x;obtain ⟨γ,hγ,qD⟩:=cI hy;rcases q3 x y hy with ⟨y',q7,jI⟩
    have vj:Tendsto (g.1 ∘ γ) (nh) (nhds (al (xg x) y' q7)):=by
     rw[← jI];exact (k2.tendsto _).comp hγ.2.1
    rcases hγ.2.2 with ⟨xb,yb,zQ,_,hγeq,_⟩
    have jZ:Tendsto (fun t=>P.eval (xb t)) (nh) (nhds (P.eval x)) :=
     P.continuous.continuousAt.tendsto.comp zQ
    have jf:Tendsto (fun t=>P.eval (xb t)) (nh) (nhds (xg x)):=by
     rw[tN];intro ε hε
     have zW:IsOpen (a3.chartAffine ⁻¹' (some '' Metric.ball (xg x,y') ε)) :=
      oG (Or.inl ⟨_,Metric.isOpen_ball,rfl⟩)
     filter_upwards [hγeq,qD S,vj.eventually (zW.mem_nhds ⟨_,by simp[hε],rfl⟩)]
      with t ⟨ht,hγt⟩ kd ⟨q,hq,hcq⟩
     rcases q3 (xb t) (yb t) ht with ⟨ya,kJ,hgt⟩
     have kZ:(g.1 ∘ γ) t=al (xg (xb t)) ya kJ:=by dsimp;rw[hγt,hgt]
     simp only[kZ,al,chartAffine,Option.some.injEq] at hcq;rw[hcq,mK,Prod.dist_eq,max_lt_iff] at hq
     rw[← kp (xb t) (kd _ _ ht hγt)];exact hq.1
    exact tendsto_nhds_unique jf jZ
   · exact kp x hxS
  have qt:fJ P.eval:=fun x₁ x₂ h12=>by
   obtain ⟨r,hr⟩:=kg (P.eval x₁);obtain ⟨y₁,hy₁⟩:=af x₁;obtain ⟨y₂,zu⟩:=af x₂
   have h1:=(hr x₁ y₁ hy₁).mp (by rw[← za x₁];exact q3 x₁ y₁ hy₁);have ji:P.eval x₁=P.eval x₂:=h12
   have h2:=(hr x₂ y₂ zu).mp (by rw[ji,← za x₂];exact q3 x₂ y₂ zu);exact h1.trans h2.symm
  have z7:P.natDegree ≠ 0:=fun h0=>by
   obtain ⟨a,ha⟩:=natDegree_eq_zero.mp h0;exact one_ne_zero (qt (by simp[← ha]:P.eval 1=P.eval 0))
  have kL:P.natDegree ≤ 1:=by
   by_contra hgt;push Not at hgt;have ju:(P-C (P.eval 0)).natDegree=P.natDegree :=natDegree_sub_C
   have kN:P-C (P.eval 0) ≠ 0:=fun h=>by rw[h,natDegree_zero] at ju;omega
   obtain ⟨q,hq⟩:=dR.mpr (show (P-C (P.eval 0)).eval 0=0 by simp)
   have qs:q ≠ 0:=fun h=>kN (by rw[hq,h,mZ0])
   have kO:1 ≤ q.natDegree:=by
    have:=nU (xN 0) qs;rw[← hq,ju,natDegree_X_sub_C] at this;omega
   obtain ⟨z,hz⟩:=IsAlgClosed.exists_root q
    (by rw[dE qs];exact (WithBot.coe_pos.mpr kO).ne')
   have vb:z=0:=qt (sZ.mp (by
    have:(P-C (P.eval 0)).eval z=0:=by rw[hq,eV,hz.eq_zero,mZ0]
    simpa using this))
   subst vb
   have v2:derivative P ≠ 0:=fun h0=>by
    rw[eq_C_of_derivative_eq_zero h0,natDegree_C] at z7;exact z7 rfl
   obtain ⟨qY,ks⟩:=b5 (derivative P).roots.toFinset
   have jN:(derivative P).eval qY ≠ 0:=fun h =>
    ks (by simp[rP v2,IsRoot,h])
   let Q:=P-C (P.eval qY);have jy:Q.natDegree=P.natDegree:=natDegree_sub_C
   have hQne:Q ≠ 0:=fun h=>by rw[h,natDegree_zero] at jy;omega
   obtain ⟨zd,qF⟩:=dR.mpr (show Q.eval qY=0 by simp[Q])
   have qr:zd ≠ 0:=fun h=>hQne (by rw[qF,h,mZ0])
   have zK:1 ≤ zd.natDegree:=by
    have:=nU (xN qY) qr;rw[← qF,jy,natDegree_X_sub_C] at this;omega
   obtain ⟨z₂,qi⟩:=IsAlgClosed.exists_root zd
    (by rw[dE qr];exact (WithBot.coe_pos.mpr zK).ne')
   have vm:z₂=qY:=qt (sZ.mp (by
    have:Q.eval z₂=0:=by rw[qF,eV,qi.eq_zero,mZ0]
    simpa [Q] using this))
   subst vm
   have:(derivative Q).eval z₂=zd.eval z₂:=by
    rw[qF,derivative_mul,derivative_X_sub_C];simp
   rw[show derivative Q=derivative P by simp[Q],qi.eq_zero] at this;exact jN this
  have kE:P.natDegree=1:=by omega
  refine ⟨P.coeff 1,P.coeff 0,fun h0 => ?_,fun x => ?_⟩
  · have:P.leadingCoeff ≠ 0:=lN.mpr (fun h=>by simp[h] at kE)
    rw[leadingCoeff,kE] at this;exact this h0
  · rw[za,eval_eq_sum_range,kE,Finset.sum_range_succ,Finset.sum_range_succ,
     Finset.sum_range_zero];ring
 rcases zm with ⟨α,β,hα,qu⟩
 have z2:∀ x,x^5+x=0 → (α * x + β)^5+(α * x + β)=0:=fun x hx=>by
  have hy:(0:ℂ)^2=x^5+x:=by rw[hx];norm_num
  have hW:bs (g.1 (al x 0 hy))=g.1 (al x 0 hy):=by
   rw[← f5];congr 1;exact aY (h₁:=by rw[nQ];exact hy) rfl (by simp)
  rcases q3 x 0 hy with ⟨y',q7,qN⟩;rw[qN] at hW
  have hy0:y'=0:=by linear_combination -(aw (h₁:=by rw[nQ];exact q7) hW).2/2
  rw[← qu,← q7,hy0];norm_num
 have jA:z8^4 = -1:=by calc z8^4=(z8^2)^2:=by ring
  _ = -1:=by rw[eo,I_sq]
 have zi:z8^3=I*z8:=by rw[← eo];ring
 have hβ0 : β = 0:=by
  let W5:Finset ℂ:={0,z8,z8^3,-z8,-z8^3};have hz:=aQ;have hI:=cN
  have jn:I ≠ 1:=fun h=>by have:=gC Complex.re h;simp at this
  have ku:I ≠ -1:=fun h=>by have:=gC Complex.re h;simp at this
  have jD:(0:ℂ) ∉ ({z8,z8^3,-z8,-z8^3} : Finset ℂ):=by
   simp[hz,hz.symm,(w0 3 hz).symm]
  have hn1:z8 ∉ ({z8^3,-z8,-z8^3} : Finset ℂ):=by
   simp only[fI,fS,not_or,zi]
   exact ⟨fun h=>jn (mR hz (by linear_combination -h)),fun h=>hz (by linear_combination h/2),
    fun h=>ku (mR hz (by linear_combination h))⟩
  have hn2:z8^3 ∉ ({-z8,-z8^3} : Finset ℂ):=by
   simp only[fI,fS,not_or,zi]
   exact ⟨fun h=>ku (mR hz (by linear_combination h)),fun h=>m0 hI hz (by linear_combination h/2)⟩
  have hn3 : -z8 ∉ ({-z8^3} : Finset ℂ):=by
   rw[fS,zi]
   exact fun h=>jn (mR hz (by linear_combination h))
  have kn:W5.card=5:=by
   dsimp only[W5];rw[fC0 jD,fC0 hn1,fC0 hn2,fC0 hn3,fN0]
  have zt:W5.sum id=0:=by
   dsimp only[W5];rw[fV jD,fV hn1,fV hn2,fV hn3,fQ];simp only[id];ring
  let qh:ℂ → ℂ:=fun x => α * x + β
  have k6:fJ qh:=fun a b h =>
   mL hα (by dsimp[qh] at h;linear_combination h)
  have kF:W5.image qh ⊆ W5:=fun y hy=>by
   rcases fE.mp hy with ⟨x,hx,rfl⟩
   have hxr:x^5+x=0:=(bO x).mpr (by
    simpa only [W5,fI,fS] using hx)
   simpa only [W5,fI,fS] using (bO (α * x + β)).mp (z2 x hxr)
  have heq:W5.image qh=W5 :=
   Finset.eq_of_subset_of_card_le kF (by rw[Finset.card_image_of_injective _ k6])
  have hs:(W5.image qh).sum id=W5.sum id:=gC (Finset.sum · id) heq
  rw[Finset.sum_image (fun a _ b _ h=>k6 h),zt] at hs
  simp only[id,qh,fD,Finset.sum_const,kn] at hs
  rw[← Finset.mul_sum,show (∑ i ∈ W5,i)=0 from zt,mZ0,zA,nsmul_eq_mul] at hs
  exact (mZ.mp hs).resolve_left (by norm_num)
 subst hβ0
 have hα_cases : α = 1 ∨ α = I ∨ α = -1 ∨ α = -I:=by
  have hr:=(bO (α * z8)).mp (by
   simpa using z2 z8 (by rw[show z8^5=z8^4*z8 by ring,jA];ring))
  have hz:=aQ;rw[zi] at hr;rcases hr with h | h | h | h | h
  · exact absurd ((mZ.mp h).resolve_right hz) hα
  · exact Or.inl (mR hz (by linear_combination h))
  · exact Or.inr (Or.inl (mR hz h))
  · exact Or.inr (Or.inr (Or.inl (mR hz (by linear_combination h))))
  · exact Or.inr (Or.inr (Or.inr (mR hz (by linear_combination h))))
 obtain ⟨j,hαj⟩ : ∃ j:Fin 4,α = I^(j:ℕ):=by
  rcases hα_cases with rfl | rfl | rfl | rfl
  · exact ⟨0,by simp⟩
  · exact ⟨1,by simp⟩
  · exact ⟨2,by simp[I_sq]⟩
  · exact ⟨3,by
     change -I=I^3
     calc -I=I^2*I:=by rw[I_sq];ring
       _=I^3:=by ring⟩
 have qR:∀ (m:ℕ) {x y:ℂ},y^2=x^5+x → (z8^m*y)^2=(I^m*x)^5+I^m*x:=fun m=>by
  induction m with
  | zero=>intro x y hy;simpa using hy
  | succ m ih=>intro x y hy;simpa only [pS,mA0] using be (ih hy)
 have qo:∀ (m:ℕ) {x y:ℂ} (hy:y^2=x^5+x),((aj:Perm a3.Point)^m) (al x y hy) =
   al (I^m*x) (z8^m*y) (qR m hy):=fun m=>by
  induction m with
  | zero=>intro x y hy;exact aY (h₁:=hy) (by simp) (by simp)
  | succ m ih =>
   intro x y hy;rw[pS,Perm.mul_apply,ih hy]
   exact aY (h₁:=be (qR m hy)) (by simp[pS,mA0])
    (by simp[pS,mA0])
 have qP:∀ (m:ℕ) (h:m=j.val ∨ m=j.val+4),I^m = α ∧ (z8^m)^2 = α:=by
  intro m hm
  have kf:(I:ℂ)^4=1:=by
   calc I^4=(I^2)^2:=by ring
     _=1:=by rw[I_sq];norm_num
  have jz:I^m = α:=by
   rcases hm with rfl | rfl
   · exact hαj.symm
   · rw[pD,kf,mO,hαj]
  exact ⟨jz,by rw[← pow_mul,mC,pow_mul,eo,jz]⟩
 let y1:ℂ:=(s2:ℂ)
 have zN:y1^2=(1:ℂ)^5+1:=by dsimp[y1];rw[bZ];norm_num
 rcases q3 1 y1 zN with ⟨jH,kR,kA⟩
 have hx1:xg 1 = α:=by rw[qu];ring
 have zO:jH^2=(z8^j.val*y1)^2:=by
  rw[kR,hx1,mW,(qP j.val (Or.inl rfl)).2,zN,hαj]
  have kf:(I:ℂ)^4=1:=by
   calc I^4=(I^2)^2:=by ring
     _=1:=by rw[I_sq];norm_num
  calc (I^(j:ℕ))^5+I^(j:ℕ)
          = I^(j:ℕ)*((I^4)^(j:ℕ)+1):=by
           rw[show (5:ℕ)=1+4 by rfl,pD,pow_one,pow_right_comm];ring
    _=I^(j:ℕ)*(1^5+1):=by rw[kf];norm_num
 obtain ⟨k,z1⟩ : ∃ k:Fin 8,jH=z8^(k:ℕ)*y1 ∧ I^(k:ℕ) = α:=by
  rcases qE.mp zO with h | h
  · exact ⟨⟨j.val,by omega⟩,h,(qP j.val (Or.inl rfl)).1⟩
  · refine ⟨⟨j.val+4,by omega⟩,?_,(qP (j.val+4) (Or.inr rfl)).1⟩
    dsimp only;rw[h,pD,jA];ring
 refine ⟨k,Equiv.ext fun P => ?_⟩
 let s:Perm a3.Point:=(aj^(k:ℕ))⁻¹ * g.1
 suffices hs_id:∀ Q,s Q=Q by
  have:=gC (aj^(k:ℕ)) (hs_id P);simpa [s] using this
 have qp:∀ x y (hy:y^2=x^5+x),s (al x y hy)=al x y hy ∨ s (al x y hy)=bs (al x y hy):=by
  intro x y hy;rcases q3 x y hy with ⟨y',q7,qN⟩
  have j9:xg x=I^(k:ℕ)*x:=by rw[qu,aZ,z1.2]
  have zH:y'^2=(z8^(k:ℕ)*y)^2:=by
   have vd:(z8^(k:ℕ))^2=I^(k:ℕ):=by
    rw[← pow_mul,mC,pow_mul,eo]
   have kf:(I:ℂ)^4=1:=by
    calc I^4=(I^2)^2:=by ring
      _=1:=by rw[I_sq];norm_num
   rw[q7,j9,mW,mW,vd,hy,show (I^(k:ℕ))^5=I^(k:ℕ)*(I^4)^(k:ℕ) by
     rw[show (5:ℕ)=1+4 by rfl,pD,pow_one,pow_right_comm],
    kf,one_pow];ring
  rcases qE.mp zH with hye | hye
  · left;refine (aj^(k:ℕ)).injective ?_
    change (aj^(k:ℕ)) ((aj^(k:ℕ))⁻¹ (g.1 (al x y hy)))=_;rw[Perm.inv_def,eY,qN,qo];exact aY j9 hye
  · right;refine (aj^(k:ℕ)).injective ?_
    change (aj^(k:ℕ)) ((aj^(k:ℕ))⁻¹ (g.1 (al x y hy))) =
     ((aj:Perm a3.Point)^(k:ℕ)) (al x (-y) (by linear_combination hy))
    rw[Perm.inv_def,eY,qN,qo];exact aY j9 (by rw[hye];ring)
 have kG:s (al 1 y1 zN)=al 1 y1 zN:=by
  refine (aj^(k:ℕ)).injective ?_
  change (aj^(k:ℕ)) ((aj^(k:ℕ))⁻¹ (g.1 (al 1 y1 zN)))=_;rw[Perm.inv_def,eY,kA,qo]
  exact aY (by rw[hx1,z1.2,mO]) z1.1
 have ze:Continuous s:=by
  have k2:Continuous g.1:=by
   suffices h:Continuous g.1 ∧ Continuous g.1.symm from h.1
   exact Subgroup.closure_induction (p:=fun (e:Perm a3.Point) _ =>
    Continuous e ∧ Continuous e.symm) (fun _ h=>⟨h.1.1,h.2.1⟩)
    ⟨cJ,cJ⟩
    (fun _ _ _ _ h1 h2=>⟨h1.1.comp h2.1,h2.2.comp h1.2⟩) (fun _ _ h=>⟨h.2,h.1⟩) g.2
  have ke:Continuous ((aj^(k:ℕ))⁻¹ : Perm a3.Point):=by
   have h7:∀ m:ℕ,Continuous (a4^[m]):=fun m=>by
    induction m with
    | zero=>exact cJ
    | succ m ih=>rw[Function.iterate_succ'];exact bD.comp ih
   have heq : ⇑((aj^(k:ℕ))⁻¹ : Perm a3.Point)=a4^[7*(k:ℕ)]:=by
    ext Q;rw[← inv_pow]
    have:∀ n Q,((aj⁻¹ : Perm a3.Point)^n) Q=a4^[7*n] Q:=by
     intro n;induction n with
     | zero=>intro _;rfl
     | succ n ih =>
      intro Q;rw[pS,Perm.mul_apply,ih];change a4^[7] (a4^[7*n] Q)=_
      rw[← Function.iterate_add_apply];congr 1;ring
    exact this k Q
   rw[heq];exact h7 _
  exact ke.comp k2
 let F5:Finset ℂ:={0,z8,z8^3,-z8,-z8^3};let U:Set ℂ:=(F5:Set ℂ)ᶜ
 have zx:IsOpen U:=F5.finite_toSet.isClosed.isOpen_compl
 have zn:IsConnected U:=IsPathConnected.isConnected (by
  have ha:(1:ℂ) ∈ U:=fun h=>by
   have:=(bO 1).mpr (by simpa [F5] using h);norm_num at this
  refine ⟨1,ha,fun b hb => ?_⟩
  let a:ℂ:=1
  let M:ℝ:=F5.sup' ⟨0,by simp[F5]⟩ (fun z => |z.im|) + |a.im| + |b.im| + 1
  have jJ:∀ z ∈ F5,z.im < M:=fun z hz=>by
   have h1 : |z.im| ≤ F5.sup' ⟨0,by simp[F5]⟩ (fun w => |w.im|) :=
    Finset.le_sup' (fun w:ℂ => |w.im|) hz
   have:=le_abs_self z.im;have:=abs_nonneg a.im;have:=abs_nonneg b.im;dsimp[M];linarith
  have kr:∀ c:ℂ,c ∈ U → (c=a ∨ c=b) → ∃ r:ℝ,∀ t:ℝ,0 ≤ t → t ≤ 1 →
   c+(t:ℂ)*((r:ℂ)+(M-c.im:ℝ)*I) ∈ U:=fun c hc hcab=>by
   have zl:0 < M-c.im:=by
    have h0:0 ≤ F5.sup' ⟨0,by simp[F5]⟩ (fun w => |w.im|):=(abs_nonneg _).trans
     (Finset.le_sup' (fun w:ℂ => |w.im|) (by simp[F5]:(0:ℂ) ∈ F5))
    have:=le_abs_self a.im;have:=le_abs_self b.im;have:=abs_nonneg a.im;have:=abs_nonneg b.im
    rcases hcab with rfl | rfl <;> (dsimp[M];linarith)
   let kU:Finset ℝ:=F5.image fun z=>(z.re-c.re)*(M-c.im)/(z.im-c.im)
   let r:ℝ:=(kU.sup (fun u=>Nat.ceil |u|):ℕ)+1
   refine ⟨r,fun t ht0 ht1 hz => ?_⟩
   have qW:0 < t:=lt_of_le_of_ne ht0 fun h0=>hc (by simpa [← h0] using hz)
   have ko:(c+(t:ℂ)*((r:ℂ)+(M-c.im:ℝ)*I)).im =
    c.im+t*(M-c.im):=by simp[Complex.add_im,Complex.mul_im]
   have kS:(c+(t:ℂ)*((r:ℂ)+(M-c.im:ℝ)*I)).re =c.re+t*r:=by simp[Complex.add_re,Complex.mul_re]
   have zw:(c+(t:ℂ)*((r:ℂ)+(M-c.im:ℝ)*I)).im-c.im ≠ 0 :=by rw[ko];linarith[mul_pos qW zl]
   have hmem:r ∈ kU:=fE.mpr ⟨_,hz,by
    rw[kS,ko];field_simp[qW.ne',zl.ne',zw];ring⟩
   have hle:r ≤ (kU.sup (fun u=>Nat.ceil |u|):ℕ) :=(le_abs_self r).trans ((Nat.le_ceil _).trans
     (by exact_mod_cast Finset.le_sup (f:=fun u=>Nat.ceil |u|) hmem))
   dsimp[r] at hle;linarith
  obtain ⟨ra,jV⟩:=kr a ha (Or.inl rfl);obtain ⟨rb,v4⟩:=kr b hb (Or.inr rfl)
  let pa:ℂ:=a+((ra:ℂ)+(M-a.im:ℝ)*I);let pb:ℂ:=b+((rb:ℂ)+(M-b.im:ℝ)*I)
  have vf:JoinedIn U a pa:=⟨⟨⟨fun t:unitInterval =>
   a+((t:ℝ):ℂ)*((ra:ℂ)+(M-a.im:ℝ)*I),
   by fun_prop⟩,by simp,by simp[pa]⟩,fun t=>jV t t.2.1 t.2.2⟩
  have jM:JoinedIn U b pb:=⟨⟨⟨fun t:unitInterval =>
   b+((t:ℝ):ℂ)*((rb:ℂ)+(M-b.im:ℝ)*I),
   by fun_prop⟩,by simp,by simp[pb]⟩,fun t=>v4 t t.2.1 t.2.2⟩
  have kK:JoinedIn U pa pb:=⟨⟨⟨fun t:unitInterval =>
   ((1-(t:ℝ):ℝ):ℂ)*pa+((t:ℝ):ℂ)*pb,
   by fun_prop⟩,by simp,by simp⟩,fun t hz=>by
   have kT:=jJ _ hz
   have h1:(((1-(t:ℝ):ℝ):ℂ)*pa+((t:ℝ):ℂ)*pb).im=M:=by
    simp only[pa,pb,Complex.add_im,Complex.mul_im,Complex.ofReal_re,
     Complex.ofReal_im,Complex.I_re,Complex.I_im];ring
   exact iR M (h1 ▸ kT)⟩
  exact (vf.trans kK).trans jM.symm)
 let ql:Set ℂ:={x ∈ U | ∀ y (hy:y^2=x^5+x),s (al x y hy)=al x y hy}
 let qw:Set ℂ:={x ∈ U | ∀ y (hy:y^2=x^5+x),s (al x y hy)=bs (al x y hy)}
 have qj:U ⊆ ql ∪ qw:=fun x hx=>by
  obtain ⟨y,hy⟩:=af x;rcases qp x y hy with h | h
  · left;refine ⟨hx,fun y' q7 => ?_⟩
    rcases qE.mp (q7.trans hy.symm) with rfl | rfl
    · exact h
    · rcases qp x (-y) q7 with h2 | h2
      · exact h2
      · exfalso
        have hy0:y ≠ 0:=fun h0=>hx (by
         have:=(bO x).mp (by rw[← hy,h0];norm_num)
         simpa [U,F5] using this)
        have vg:s (al x (-y) q7)=al x y hy:=h2.trans (aY (h₁:=by simpa using hy) rfl (neg_neg y))
        exact hy0 (by linear_combination -(aw (s.injective (vg.trans h.symm))).2/2)
  · right;refine ⟨hx,fun y' q7 => ?_⟩
    rcases qE.mp (q7.trans hy.symm) with rfl | rfl
    · exact h
    · rcases qp x (-y) q7 with h2 | h2
      · exfalso
        have hy0:y ≠ 0:=fun h0=>hx (by
         simpa [U,F5] using (bO x).mp (by rw[← hy,h0];norm_num))
        have h':s (al x y hy)=al x (-y) q7:=h
        exact hy0 (by linear_combination -(aw (s.injective (h2.trans h'.symm))).2/2)
      · exact h2
 have km:Disjoint ql qw:=Set.disjoint_left.mpr fun x hp hn=>by
  obtain ⟨y,hy⟩:=af x
  have hy0:y ≠ 0:=fun h0=>hp.1 (by
   simpa [U,F5] using (bO x).mp (by rw[← hy,h0];norm_num))
  have:=(hp.2 y hy).symm.trans (hn.2 y hy)
  exact hy0 (by linear_combination (aw (h₂:=by rw[nQ];exact hy) this).2/2)
 have qg:∀ (ε : ℂ) (hε : ε = 1 ∨ ε = -1),IsOpen {x ∈ U | ∀ y (hy:y^2=x^5+x),
   s (al x y hy)=al x (ε * y) (by rcases hε with rfl | rfl <;>
                                  simpa using hy)}:=by
  intro ε hε;rw[Metric.isOpen_iff];intro x₀ ⟨hx₀,hsx₀⟩;obtain ⟨y₀,q8⟩:=af x₀
  have qd:y₀ ≠ 0:=fun h0=>hx₀ (by
   simpa [U,F5] using (bO x₀).mp (by rw[← q8,h0];norm_num))
  obtain ⟨yb,z4,qm,qx⟩:=e5 (f:=fun t=>fC.eval (x₀+t)) qd
   ((fC.continuous.comp (cK.add cJ)).continuousAt)
   (by simp[ab,q8])
  have zW:IsOpen (a3.chartAffine ⁻¹'
   (some '' Metric.ball (x₀,ε * y₀) ‖y₀‖)) :=
   oG (Or.inl ⟨_,Metric.isOpen_ball,rfl⟩)
  have vl:=(ze.tendsto (al x₀ y₀ q8)).eventually (zW.mem_nhds
   ⟨(x₀,ε * y₀),by simp[nP.mpr qd],by
    rw[hsx₀ y₀ q8];rfl⟩)
  have hγc:ContinuousAt (fun t:ℂ =>
   if h:(yb t)^2=(x₀+t)^5+(x₀+t) then al (x₀+t) (yb t) h else aa) 0:=by
   rw[ContinuousAt,dif_pos (by simp[qm,q8]),TopologicalSpace.nhds_generateFrom]
   refine le_iInf₂ fun W ⟨hPW,hW⟩=>Filter.le_principal_iff.mpr (Filter.mem_map.mpr ?_)
   rcases hW with ⟨V,hV,rfl⟩ | ⟨V,hV,rfl⟩
   · rcases hPW with ⟨q,hqV,hq⟩;cases Option.some.inj hq
     have hc2:ContinuousAt (fun t:ℂ => (x₀+t,yb t)) 0 :=(cK.add cJ).continuousAt.prodMk z4
     filter_upwards [qx,hc2.eventually (hV.mem_nhds (by simpa [qm] using hqV))]
      with t ht hn
     have ht':(yb t)^2=(x₀+t)^5+(x₀+t):=by simpa [ab] using ht
     exact ⟨_,hn,by simp[dif_pos ht',al,chartAffine]⟩
   · rcases hPW with ⟨q,hqV,hq⟩
     have qB:x₀ ≠ 0:=fun h=>hx₀ (by simp[F5,h])
     change some q=(if x₀+0=0 then none else some ((x₀+0)⁻¹,yb 0/(x₀+0)^3)) at hq
     rw[aZ,qm,if_neg qB,Option.some.injEq] at hq;subst hq
     have zY:ContinuousAt (fun t:ℂ => x₀+t) 0 :=(cK.add cJ).continuousAt
     have hc2:ContinuousAt (fun t:ℂ => ((x₀+t)⁻¹,yb t/(x₀+t)^3)) 0 :=
      (zY.inv₀ (by simpa)).prodMk (z4.div (zY.pow 3) (by simp[w0 3 qB]))
     filter_upwards [qx,zY.eventually (oN.mem_nhds (by simpa using qB)),
      hc2.eventually (hV.mem_nhds (by simpa [qm] using hqV))] with t ht (hxt:x₀+t ≠ 0) hn
     have ht':(yb t)^2=(x₀+t)^5+(x₀+t):=by simpa [ab] using ht
     exact ⟨_,hn,by simp[dif_pos ht',al,chartInf,hxt]⟩
  have hγ0:(if h:(yb 0)^2=(x₀+0)^5+(x₀+0) then al (x₀+0) (yb 0) h
   else aa)=al x₀ y₀ q8:=by
   rw[dif_pos (by simp[qm,q8])];exact aY (aZ x₀) qm
  have jL:=(hγc.eventually (hγ0.symm ▸ vl)).and (qx.and
   (((z4.eventually (bN (yb 0)
    (half_pos (nP.mpr (qm.symm ▸ qd)))))).and
    ((cK.add cJ).continuousAt.eventually
     (zx.mem_nhds (by simpa using hx₀)))))
  obtain ⟨δ,hδ,hδs⟩:=mH.mp jL
  refine ⟨δ,hδ,fun x hxδ => ?_⟩
  have htδ : x-x₀ ∈ Metric.ball (0:ℂ) δ:=by
   rwa[mK,dR0,← dN]
  rcases hδs htδ with ⟨⟨q,hq,hcq⟩,hteq,hybt,zf⟩
  have qX:x₀+(x-x₀)=x:=by ring
  change x₀+(x-x₀) ∈ U at zf;rw[qX] at hteq zf
  have ht':(yb (x-x₀))^2=x^5+x:=by simpa [ab] using hteq
  have k3:(if h:(yb (x-x₀))^2=(x₀+(x-x₀))^5+(x₀+(x-x₀)) then
   al (x₀+(x-x₀)) (yb (x-x₀)) h else aa)=al x (yb (x-x₀)) ht':=by
   rw[dif_pos (by rwa[qX])];exact aY qX rfl
  rw[k3] at hcq
  have jF:s (al x (yb (x-x₀)) ht')=al x (ε * yb (x-x₀))
   (by rcases hε with rfl | rfl <;> simpa using ht'):=by
   rcases qp x (yb (x-x₀)) ht' with hp | hn
   · rcases hε with rfl | rfl
     · simpa using hp
     · exfalso;rw[hp] at hcq;injection hcq with hcq;rw[hcq,mK,Prod.dist_eq,max_lt_iff] at hq
       have zT:=hq.2;simp only[neg_one_mul,dN,sub_neg_eq_add] at zT
       change dist _ _ < _ at hybt;rw[qm,dN] at hybt
       have : ‖yb (x-x₀)+y₀‖ = ‖(2:ℂ)*y₀+(yb (x-x₀)-y₀)‖:=by congr 1;ring
       have kB:=norm_sub_norm_le ((2:ℂ)*y₀) (-(yb (x-x₀)-y₀))
       simp only[sub_neg_eq_add,norm_neg,norm_mul,Complex.norm_ofNat] at kB
       rw[← this] at kB;linarith[nN y₀]
   · rcases hε with rfl | rfl
     · exfalso;rw[hn] at hcq;injection hcq with hcq;rw[hcq,mK,Prod.dist_eq,max_lt_iff] at hq
       have zT:=hq.2;simp only[oM,dN] at zT;change dist _ _ < _ at hybt;rw[qm,dN] at hybt
       have : ‖-yb (x-x₀)-y₀‖ = ‖-((2:ℂ)*y₀+(yb (x-x₀)-y₀))‖:=by congr 1;ring
       rw[this,norm_neg] at zT;have kB:=norm_sub_norm_le ((2:ℂ)*y₀) (-(yb (x-x₀)-y₀))
       simp only[sub_neg_eq_add,norm_neg,norm_mul,Complex.norm_ofNat] at kB;linarith[nN y₀]
     · exact hn.trans (aY (h₁:=by rw[nQ];exact ht') rfl (by ring))
  have hmem:x ∈ ql ∪ qw:=qj zf
  refine ⟨zf,fun y hy => ?_⟩
  rcases hε with rfl | rfl
  · have:x ∈ ql:=hmem.resolve_right fun hn=>by
     have:=(jF.trans (aY (h₂:=ht') rfl (oM _))).symm.trans (hn.2 _ ht')
     have zC:yb (x-x₀) ≠ 0:=fun h0=>zf (by
      simpa [U,F5] using (bO x).mp (by rw[← ht',h0];norm_num))
     exact zC (by linear_combination (aw (h₂:=by rw[nQ];exact ht') this).2/2)
    simpa using this.2 y hy
  · have:x ∈ qw:=hmem.resolve_left fun hp=>by
     have:=(hp.2 _ ht').symm.trans jF
     have zC:yb (x-x₀) ≠ 0:=fun h0=>zf (by
      simpa [U,F5] using (bO x).mp (by rw[← ht',h0];norm_num))
     exact zC (by linear_combination (aw this).2/2)
    exact (this.2 y hy).trans (aY (h₁:=by rw[nQ];exact hy) rfl (by ring))
 have qz:IsOpen ql:=by simpa [ql] using qg 1 (Or.inl rfl)
 have qy:IsOpen qw:=by
  convert qg (-1) (Or.inr rfl) using 1
  ext x;simp[qw,bs,al]
 have jq:(1:ℂ) ∈ U:=fun h=>by
  have:=(bO 1).mpr (by simpa [U,F5] using h);norm_num at this
 have ki:(1:ℂ) ∈ ql:=(qj jq).resolve_right fun hn=>by
  have:=kG.symm.trans (hn.2 y1 zN);have h2:y1 = -y1:=(aw (h₂:=by rw[nQ];exact zN) this).2
  exact dM (by dsimp[y1] at h2;linear_combination h2/2)
 have zI:U ⊆ ql:=fun x hx =>
  (qj hx).resolve_right fun hxn=>by
   rcases zn.isPreconnected ql qw qz qy qj ⟨1,jq,ki⟩
    ⟨x,hx,hxn⟩ with ⟨z,_,hzp,hzn⟩
   exact Set.disjoint_left.mp km hzp hzn
 intro Q;rcases Q with ⟨x,y,h'⟩ | ⟨v,hv⟩
 · have hy:y^2=x^5+x:=by simpa [a3,ab] using h'
   by_cases zf:x ∈ U
   · exact (zI zf).2 y hy
   · have jK:x ∈ F5:=by by_contra h;exact zf h
     have hr:x^5+x=0:=(bO x).mpr (by
      simpa only [F5,fI,fS] using jK)
     have hy0:y=0:=q0.mp (hy.trans hr);subst hy0;rcases qp x 0 hy with h | h
     · exact h
     · exact h.trans (aY (h₁:=by rw[nQ];exact hy) (h₂:=hy) rfl (by simp))
 · rw[ac v hv]
   have v9:((aj:Perm a3.Point)^(k:ℕ)) aa=aa:=by
    have:∀ n:ℕ,((aj:Perm a3.Point)^n) aa=aa:=fun n=>by
     induction n with
     | zero=>rfl
     | succ n ih=>rw[pS,Perm.mul_apply,ih];rfl
    exact this k
   exact (aj^(k:ℕ)).injective (by simp[s,z9,v9])
noncomputable def cl (x:ℂ):ℂ:=z8*(x-z8)/(x+z8)
noncomputable def ec (x y:ℂ):ℂ:=2*s2*z8*y/(x+z8)^3
lemma iF:z8^4 = -1:=by
 calc z8^4=(z8^2)^2:=by ring
   _ = -1:=by rw[eo,I_sq]
lemma dC {x y:ℂ} (hy:y^2=x^5+x) (hx:x+z8 ≠ 0) :
 (ec x y)^2=(cl x)^5+cl x:=by
 unfold cl ec;field_simp[hx];rw[hy]
 linear_combination 4*z8^2*(x^5+x)*bZ +(-z8*(x+z8)*(x-z8)^5+8*z8^2*x)*iF
noncomputable def aM:a3.Point → a3.Point
 | .affine x y h =>
  if hx:x+z8=0 then aa
  else al (cl x) (ec x y) (dC (by simpa [a3,ab] using h) hx)
 | .inf _ _=>e9
lemma fn:aM aa=e9:=rfl
lemma dw:aM dG=aa:=by simp[aM,dG,al]
lemma bq {x y:ℂ} (hy:y^2=x^5+x) (hx:x+z8 ≠ 0) :
 aM (al x y hy)=al (cl x) (ec x y) (dC hy hx):=by
 simp[aM,al,hx]
lemma dz (P:a3.Point) :
 aM (a4 (a4 (aM P)))=a4^[6] P:=by
 have hz:z8 ≠ 0:=aQ
 have q3:∀ {x y:ℂ} (hy:y^2=x^5+x),a4^[6] (al x y hy)=al (-x) (-I*y)
   (by rw[mW,nQ,I_sq,hy];ring):=by
  intro x y hy;change a4 (a4 (a4 (a4 (a4 (a4 (al x y hy))))))=_;rw[aW,aW,aW]
  exact aY (by ring) (by
   calc I*(I*(I*y))=I^2*(I*y):=by ring
     _ = -I*y:=by rw[I_sq];ring)
 rcases P with ⟨x,y,h'⟩ | ⟨v,hv⟩
 · have hy:y^2=x^5+x:=by simpa [a3,ab] using h'
   change aM (a4 (a4 (aM (al x y hy))))=a4^[6] (al x y hy)
   by_cases hx:x+z8=0
   · have q4:x = -z8:=by linear_combination hx
     subst q4;have hy0:y=0:=q0.mp (by linear_combination hy-du 2);subst hy0
     change aM (a4 (a4 (aM dG)))=_;rw[dw,ct,fn];dsimp only[e9,dG];rw[q3]
     exact aY (by ring) (by simp)
   · rw[bq hy hx,aW]
     have q5 : -cl x+z8 ≠ 0:=by
      unfold cl;field_simp[hx];intro h0;rw[dZ] at h0
      exact m0 two_ne_zero (w0 2 hz)
       (by linear_combination h0.resolve_right hx)
     rw[bq _ q5,q3]
     refine aY ?_ ?_
     · have q7:(2:ℂ)*z8^2 ≠ 0:=m0 (by norm_num) (w0 2 hz)
       have q1 : -(cl x)+z8=2*z8^2/(x+z8):=by unfold cl;field_simp[hx];ring
       unfold cl;rw[show -(z8*(x-z8)/(x+z8))+z8=2*z8^2/(x+z8) from q1]
       rw[dI (d0 q7 hx)];field_simp[hx];ring
     · unfold cl ec
       have q1 : -((z8*(x-z8))/(x+z8))+z8=2*z8^2/(x+z8):=by
        field_simp[hx];ring
       rw[q1];have q6:2*z8^2/(x+z8) ≠ 0 :=d0 (m0 (by norm_num) (w0 2 hz)) hx
       rw[dI (w0 3 q6),div_pow];field_simp[hx];linear_combination y*bZ+2*y*iF
 · rw[ac v hv]
   have:a4 (a4 e9)=dG:=by unfold e9 dG;rw[aW];simp
   rw[fn,this,dw];rfl
noncomputable def c5:Perm a3.Point where
 toFun:=aM
 invFun P:=a4 (a4 (aM (a4 (a4 P))))
 left_inv P:=by
  have:=gC (a4^[2]) (dz P);change a4^[2] (aM (a4^[2] (aM P)))=a4^[2] (a4^[6] P) at this
  rw[← Function.iterate_add_apply,cF] at this;exact this
 right_inv P:=by
  change aM (a4 (a4 (aM (a4 (a4 P)))))=P;rw[dz];change a4^[6] (a4^[2] P)=P
  rw[← Function.iterate_add_apply,cF]
lemma f1:Continuous aM:=by
 refine cO a3.chartAffine a3.chartInf
  a3.chartAffine a3.chartInf aM (fun P => ?_)
 have hz:=aQ;have qw:=dM;rcases P with ⟨x₀,y₀,qh⟩ | ⟨v₀,hv₀⟩
 · have q6:y₀^2=x₀^5+x₀:=by simpa [a3,ab] using qh
   by_cases hx₀:x₀+z8=0
   · have qp:x₀ = -z8:=by linear_combination hx₀
     subst qp;have hy0:y₀=0:=q0.mp (by linear_combination q6-du 2);subst hy0
     refine ⟨fun q hq=>by simp[aM,aa,chartAffine] at hq,?_⟩
     intro q hq V hV hqV
     simp only[aM,neg_add_cancel,↓reduceDIte,aa,chartInf,Option.some.injEq] at hq;subst q;left
     let G:ℂ × ℂ → ℂ × ℂ:=fun p =>
      ((p.1+z8)/(z8*(p.1-z8)),2*s2*z8*p.2/(z8*(p.1-z8))^3)
     have qq:z8*(-z8-z8) ≠ 0:=m0 hz (by intro h;exact hz (by linear_combination -h/2))
     have qs:(z8*(-z8-z8))^3 ≠ 0:=w0 3 qq
     have hG:ContinuousAt G (-z8,0):=by dsimp only[G];fun_prop (disch:=assumption)
     obtain ⟨q5,q3,q1,qc⟩:=bF hG hV (by simpa [G] using hqV);let W:=q5 ∩ {p:ℂ × ℂ | p.1-z8 ≠ 0}
     refine ⟨W,q3.inter (oN.preimage (continuous_fst.sub cK)),
      ⟨(-z8,0),⟨q1,fun h=>hz (by linear_combination -h/2)⟩,rfl⟩,?_⟩
     rintro Q ⟨⟨x,y⟩,⟨hxy,hxz⟩,hQ⟩;rcases Q with ⟨x',y',h'⟩ | ⟨_,_⟩
     · simp only[chartAffine,Option.some.injEq,pI] at hQ;rcases hQ with ⟨rfl,rfl⟩
       have heq:y^2=x^5+x:=by simpa [a3,ab] using h'
       by_cases hxp:x+z8=0
       · have qo:x = -z8:=by linear_combination hxp
         subst qo;have qr:y=0:=q0.mp (by linear_combination heq-du 2)
         subst qr;exact ⟨(0,0),hqV,by simp[aM,aa,chartInf]⟩
       have qj:cl x ≠ 0:=d0 (m0 hz hxz) hxp
       refine ⟨G (x,y),qc _ hxy,?_⟩
       symm;change a3.chartInf (aM (al x y heq))=_;rw[bq heq hxp]
       simp only[al,chartInf,qj,↓reduceIte,Option.some.injEq,G,pI];unfold cl ec
       exact ⟨by field_simp[hz,hxz,hxp],by field_simp[hz,hxz,hxp]⟩
     · cases hQ
   · have hD:ContinuousAt (fun p:ℂ × ℂ => (cl p.1,ec p.1 p.2)) (x₀,y₀):=by
      have hx3:(x₀+z8)^3 ≠ 0:=w0 3 hx₀;unfold cl ec;fun_prop (disch:=assumption)
     constructor
     · intro q hq V hV hqV;change a3.chartAffine (aM (al x₀ y₀ q6))=some q at hq;rw[bq q6 hx₀] at hq
       simp only[al,chartAffine,Option.some.injEq] at hq;subst hq;left
       obtain ⟨q5,q3,q1,qd⟩:=bF hD hV hqV
       refine ⟨q5 ∩ {p | p.1+z8 ≠ 0},q3.inter (oN.preimage (continuous_fst.add cK)),
        ⟨(x₀,y₀),⟨q1,hx₀⟩,rfl⟩,?_⟩
       rintro Q ⟨⟨x,y⟩,⟨hxy,hxp⟩,hQ⟩;rcases Q with ⟨_,_,h'⟩ | ⟨_,_⟩
       · rcases Prod.mk.inj (Option.some.inj hQ) with ⟨rfl,rfl⟩
         have heq:y^2=x^5+x:=by simpa [a3,ab] using h'
         exact ⟨_,qd _ hxy,by
          symm;change a3.chartAffine (aM (al x y heq))=some _
          rw[bq heq hxp];rfl⟩
       · cases hQ
     · intro q hq V hV hqV;change a3.chartInf (aM (al x₀ y₀ q6))=some q at hq;rw[bq q6 hx₀] at hq
       simp only[al,chartInf] at hq
       by_cases q8:cl x₀=0
       · simp[q8] at hq
       simp only[q8,↓reduceIte,Option.some.injEq] at hq;subst hq;left
       let H:ℂ × ℂ → ℂ × ℂ:=fun p=>((cl p.1)⁻¹,ec p.1 p.2/(cl p.1)^3)
       have hH:ContinuousAt H (x₀,y₀) :=
        (hD.fst.inv₀ q8).prodMk (hD.snd.div (hD.fst.pow 3) (w0 3 q8))
       obtain ⟨q5,q3,q1,qf⟩:=bF hH hV hqV
       obtain ⟨qg,q4,q9,q7⟩:=mem_nhds_iff.mp
        (hD.fst.eventually (oN.mem_nhds q8))
       refine ⟨q5 ∩ qg ∩ {p | p.1+z8 ≠ 0},(q3.inter q9).inter (oN.preimage (continuous_fst.add cK)),
        ⟨(x₀,y₀),⟨⟨q1,q7⟩,hx₀⟩,rfl⟩,?_⟩
       rintro Q ⟨⟨x,y⟩,⟨⟨hxy,hxy2⟩,hxp⟩,hQ⟩;rcases Q with ⟨_,_,h'⟩ | ⟨_,_⟩
       · rcases Prod.mk.inj (Option.some.inj hQ) with ⟨rfl,rfl⟩
         have heq:y^2=x^5+x:=by simpa [a3,ab] using h'
         have qj:cl x ≠ 0:=q4 hxy2
         exact ⟨H (x,y),qf _ hxy,by
          symm;change a3.chartInf (aM (al x y heq))=some (H (x,y))
          rw[bq heq hxp];simp[al,chartInf,qj,H]⟩
       · cases hQ
 · rw[ac v₀ hv₀]
   let F:ℂ × ℂ → ℂ × ℂ:=fun p =>
    (z8*(1-z8*p.1)/(1+z8*p.1),2*s2*z8*p.2/(1+z8*p.1)^3)
   have qn:(1:ℂ)+z8*0 ≠ 0:=by norm_num
   have qu:((1:ℂ)+z8*0)^3 ≠ 0:=by norm_num
   have hF:ContinuousAt F (0,0):=by dsimp only[F];fun_prop (disch:=assumption)
   have ql:F (0,0)=(z8,0):=by simp[F]
   have qa:∀ {u s x y:ℂ} (heq:y^2=x^5+x),x ≠ 0 → x⁻¹ = u → y/x^3=s → 1+z8*u ≠ 0 →
    ∃ hF':(F (u,s)).2^2=(F (u,s)).1^5+(F (u,s)).1,aM (al x y heq)=al (F (u,s)).1 (F (u,s)).2 hF':=by
    intro u s x y heq hx hu hs h1u
    have hxp:x+z8 ≠ 0:=fun h=>h1u (by rw[← hu];field_simp[hx];linear_combination h)
    have h1:(F (u,s)).1=cl x:=by
     dsimp only[F];rw[← hu];unfold cl
     have qm:1+z8*x⁻¹ ≠ 0:=by rwa[hu]
     rw[div_eq_div_iff qm hxp];field_simp[hx]
    have h2:(F (u,s)).2=ec x y:=by
     dsimp only[F];rw[← hu,← hs];unfold ec
     have qm:1+z8*x⁻¹ ≠ 0:=by rwa[hu]
     rw[div_eq_div_iff (w0 3 qm) (w0 3 hxp)];field_simp[hx]
    exact ⟨by rw[h1,h2];exact dC heq hxp,(bq heq hxp).trans (aY h1.symm h2.symm)⟩
   refine ⟨?_,?_⟩
   · intro q hq V hV hqV;simp only[aM,aa,e9,al,chartAffine,Option.some.injEq] at hq;subst q;right
     obtain ⟨q5,q3,q1,qb⟩:=bF hF hV (by rwa[ql])
     refine ⟨q5 ∩ {p | 1+z8*p.1 ≠ 0},q3.inter (oN.preimage (cK.add (cK.mul continuous_fst))),
      ⟨(0,0),⟨q1,qn⟩,rfl⟩,?_⟩
     rintro Q ⟨⟨u,s⟩,⟨hus,h1u⟩,hQ⟩;rcases Q with ⟨x,y,h'⟩ | ⟨v,hv⟩
     · simp only[chartInf] at hQ
       by_cases hx:x=0
       · simp[hx] at hQ
       simp only[hx,↓reduceIte,Option.some.injEq,pI] at hQ
       have heq:y^2=x^5+x:=by simpa [a3,ab] using h'
       exact ⟨F (u,s),qb _ hus,by
        obtain ⟨_,qk⟩:=qa heq hx hQ.1.symm hQ.2.symm h1u
        symm;change a3.chartAffine (aM (al x y heq))=some (F (u,s))
        rw[qk];rfl⟩
     · rw[ac v hv] at hQ ⊢;cases Option.some.inj hQ;exact ⟨(z8,0),hqV,rfl⟩
   · intro q hq V hV hqV
     simp only[aM,aa,e9,al,chartInf,hz,↓reduceIte,Option.some.injEq] at hq;subst hq;right
     let K:ℂ × ℂ → ℂ × ℂ:=fun p=>((F p).1⁻¹,(F p).2/(F p).1^3)
     have qi:(F (0,0)).1 ≠ 0:=by rw[ql];exact hz
     have hK:ContinuousAt K (0,0) :=(hF.fst.inv₀ qi).prodMk (hF.snd.div (hF.fst.pow 3) (w0 3 qi))
     obtain ⟨q5,q3,q1,qe⟩:=bF hK hV (by simpa [K,ql] using hqV)
     obtain ⟨qg,q4,q9,q7⟩:=mem_nhds_iff.mp
      (hF.fst.eventually (oN.mem_nhds qi))
     refine ⟨q5 ∩ qg ∩ {p | 1+z8*p.1 ≠ 0},(q3.inter q9).inter (oN.preimage
       (cK.add (cK.mul continuous_fst))),
      ⟨(0,0),⟨⟨q1,q7⟩,qn⟩,rfl⟩,?_⟩
     rintro Q ⟨⟨u,s⟩,⟨⟨hus,hus2⟩,h1u⟩,hQ⟩;rcases Q with ⟨x,y,h'⟩ | ⟨v,hv⟩
     · simp only[chartInf] at hQ
       by_cases hx:x=0
       · simp[hx] at hQ
       simp only[hx,↓reduceIte,Option.some.injEq,pI] at hQ
       have heq:y^2=x^5+x:=by simpa [a3,ab] using h'
       have qt:(F (u,s)).1 ≠ 0:=q4 hus2
       exact ⟨K (u,s),qe _ hus,by
        obtain ⟨_,qk⟩:=qa heq hx hQ.1.symm hQ.2.symm h1u
        symm;change a3.chartInf (aM (al x y heq))=some (K (u,s))
        rw[qk];simp[al,chartInf,qt,K]⟩
     · rw[ac v hv] at hQ ⊢
       cases Option.some.inj hQ;exact ⟨(z8⁻¹,0/z8^3),hqV,by simp[aM,aa,e9,al,chartInf,hz]⟩
lemma f6:a3.IsNonconstSelfMorphism aj :=⟨bD,⟨C I*X,0,1⟩,⟨0,C z8,1⟩,one_ne_zero,one_ne_zero,∅,
  fun x y h _ _ _=>⟨by
   have hy:y^2=x^5+x:=by simpa [a3,ab] using h
   simpa [RatCoord.eval,a3,ab] using be hy,
   by have hy:y^2=x^5+x:=by simpa [a3,ab] using h
      have h2:(RatCoord.eval ⟨0,C z8,1⟩ x y)^2 =(RatCoord.eval ⟨C I*X,0,1⟩ x y)^5 +
        RatCoord.eval ⟨C I*X,0,1⟩ x y:=by
       simpa [RatCoord.eval] using be hy
      exact aY (h₁:=be hy) (h₂:=h2)
       (by simp[RatCoord.eval]) (by simp[RatCoord.eval])⟩⟩
lemma bj:aj ∈ a3.autGroup:=by
 have hinv:aj.symm=aj^7:=Equiv.ext fun _=>rfl
 refine Subgroup.subset_closure ⟨f6,?_⟩
 rw[hinv]
 have q6:Continuous (aj^7:Perm a3.Point):=by
  have : ⇑(aj^7:Perm a3.Point)=a4^[7]:=rfl;rw[this]
  have hc:∀ n,Continuous (a4^[n]):=fun n=>by
   induction n with
   | zero=>exact cJ
   | succ n ih=>rw[Function.iterate_succ'];exact bD.comp ih
  exact hc 7
 refine ⟨q6,⟨C (I^7)*X,0,1⟩,⟨0,C (z8^7),1⟩,one_ne_zero,one_ne_zero,∅,fun x y h _ _ _ => ?_⟩
 have hy:y^2=x^5+x:=by simpa [a3,ab] using h
 have q1:∀ n,∃ hn:(z8^n*y)^2=(I^n*x)^5+I^n*x,a4^[n] (al x y hy)=al (I^n*x) (z8^n*y) hn:=fun n=>by
  induction n with
  | zero=>exact ⟨by simpa using hy,aY (by simp) (by simp)⟩
  | succ n ih =>
   rcases ih with ⟨hn,heq⟩;have q5:(z8*(z8^n*y))^2 =(I*(I^n*x))^5+I*(I^n*x) :=be hn
   refine ⟨by simpa only [pS,mA0] using q5,?_⟩
   rw[Function.iterate_succ_apply',heq]
   exact aY (h₁:=be hn) (by simp[pS,mA0])
    (by simp[pS,mA0])
 rcases q1 7 with ⟨h7,q3⟩
 refine ⟨by simpa [RatCoord.eval,a3,ab] using h7,?_⟩
 change a4^[7] (al x y hy)=_
 have q4:(RatCoord.eval ⟨0,C (z8^7),1⟩ x y)^2 =(RatCoord.eval ⟨C (I^7)*X,0,1⟩ x y)^5 +
   RatCoord.eval ⟨C (I^7)*X,0,1⟩ x y:=by
  simpa [RatCoord.eval] using h7
 rw[q3];exact aY (h₁:=h7) (h₂:=q4)
  (by simp[RatCoord.eval]) (by simp[RatCoord.eval])
lemma fo:a3.IsNonconstSelfMorphism c5 :=⟨f1,⟨C z8*(X-C z8),0,X+C z8⟩,⟨0,C (2*s2*z8),(X+C z8)^3⟩,
  X_add_C_ne_zero z8,w0 3 (X_add_C_ne_zero z8),∅,
  fun x y h _ hdx _=>by
   have hy:y^2=x^5+x:=by simpa [a3,ab] using h
   have hx:x+z8 ≠ 0:=by simpa using hdx
   have q3:RatCoord.eval ⟨C z8*(X-C z8),0,X+C z8⟩ x y=cl x:=by
    simp[RatCoord.eval,cl]
   have q1:RatCoord.eval ⟨0,C (2*s2*z8),(X+C z8)^3⟩ x y=ec x y:=by
    simp[RatCoord.eval,ec,mA0]
   refine ⟨by rw[q3,q1];simpa [a3,ab] using dC hy hx,?_⟩
   change aM (al x y hy)=_;rw[bq hy hx]
   simp only[al,← q3,← q1]⟩
lemma bS:c5 ∈ a3.autGroup:=by
 have q5:aj*aj ∈ a3.autGroup :=mul_mem bj bj
 have q4:a3.IsNonconstSelfMorphism c5.symm:=by
  have hc:Continuous c5.symm :=bD.comp (bD.comp
    (f1.comp (bD.comp bD)))
  refine ⟨hc,⟨C (-z8)*(C (-1)*X-C z8),0,C (-1)*X+C z8⟩,⟨0,C (-2*s2*z8),(C (-1)*X+C z8)^3⟩,
   fun h=>by have:=gC (eval 0) h;simp[aQ] at this,
   w0 3 fun h=>by have:=gC (eval 0) h;simp[aQ] at this,
   ∅,fun x y h _ hdx _ => ?_⟩
  have hy:y^2=x^5+x:=by simpa [a3,ab] using h
  have hx : -x+z8 ≠ 0:=by simpa using hdx
  have q3:RatCoord.eval ⟨C (-z8)*(C (-1)*X-C z8),0,C (-1)*X+C z8⟩ x y =
   -cl (-x):=by simp[RatCoord.eval,cl,neg_div,neg_mul]
  have q1:RatCoord.eval ⟨0,C (-2*s2*z8),(C (-1)*X+C z8)^3⟩ x y =I*ec (-x) (I*y):=by
   simp only[RatCoord.eval,ec,eZ,eV,eC,eW,eD,eX,zA];field_simp[hx];ring_nf;rw[I_sq];ring
  have heq':(I*ec (-x) (I*y))^2 =(-cl (-x))^5 + -cl (-x):=by
   have h1:(I*y)^2=(-x)^5 + -x:=by
    rw[mW,I_sq,hy];ring
   rw[mW,I_sq,dC h1 hx];ring
  refine ⟨by rw[q3,q1];simpa [a3,ab] using heq',?_⟩
  change a4 (a4 (aM (a4 (a4 (al x y hy)))))=_;rw[aW,bq _ hx,aW];simp only[al,← q3,← q1]
 exact Subgroup.subset_closure ⟨fo,q4⟩
lemma gi (g:a3.autGroup) :
 g.1 ∈ Subgroup.closure ({aj,c5} : Set (Perm a3.Point)):=by
 set H:=Subgroup.closure ({aj,c5} : Set (Perm a3.Point))
 have q3:aj ∈ H:=Subgroup.subset_closure (by simp);have q4:c5 ∈ H:=Subgroup.subset_closure (by simp)
 have q5:aj ∈ a3.autGroup:=bj;have q1:c5 ∈ a3.autGroup:=bS
 have hfix:∀ (h:Perm a3.Point),h ∈ H → h ∈ a3.autGroup →
  (h*g.1) aa=aa → g.1 ∈ H:=fun h hhH hhG hfi=>by
  obtain ⟨k,hk⟩:=fO ⟨h*g.1,mul_mem hhG g.2⟩ hfi
  have q6:h*g.1 ∈ H:=by rw[show h*g.1=aj^(k:ℕ) from hk];exact pow_mem q3 _
  simpa using mul_mem (inv_mem hhH) q6
 have hW:cG (g.1 aa):=by
  change bs (g.1 aa)=g.1 aa;rw[← f5];rfl
 have ht0:aM co=dG:=by
  unfold co;rw[bq _ (by simpa using aQ)]
  refine aY ?_ (by simp[ec])
  unfold cl;have hz:=aQ;field_simp[hz];ring
 rcases dH hW with h | h | h | h | h | h
 · exact hfix 1 (one_mem H) (one_mem _) h
 · refine hfix (c5*c5) (mul_mem q4 q4) (mul_mem q1 q1) ?_
   change aM (aM (g.1 aa))=aa;rw[h,ht0,dw]
 · refine hfix (c5*aj^2) (mul_mem q4 (pow_mem q3 2))
    (mul_mem q1 (pow_mem q5 2)) ?_
   change aM (a4 (a4 (g.1 aa)))=aa
   have hs:a4 (a4 e9)=dG:=by
    unfold e9 dG;rw[aW];exact aY rfl (by simp)
   rw[h,hs,dw]
 · refine hfix (c5*aj) (mul_mem q4 q3) (mul_mem q1 q5) ?_
   change aM (a4 (g.1 aa))=aa
   have hs:a4 eu=dG:=by
    unfold eu dG a4;refine aY ?_ (by simp)
    calc I*(I*z8)=I^2*z8:=by ring
      _ = -z8:=by rw[I_sq];ring
   rw[h,hs,dw]
 · refine hfix c5 q4 q1 ?_
   change aM (g.1 aa)=aa;rw[h,dw]
 · refine hfix (c5*(aj*(aj*aj)))
    (mul_mem q4 (mul_mem q3 (mul_mem q3 q3)))
    (mul_mem q1 (mul_mem q5 (mul_mem q5 q5))) ?_
   change aM (a4 (a4 (a4 (g.1 aa))))=aa
   have hs:a4 (a4 (a4 ed))=dG:=by
    unfold ed dG;rw[aW];unfold a4;refine aY ?_ (by simp)
    calc I * -(-I*z8)=I^2*z8:=by ring
      _ = -z8:=by rw[I_sq];ring
   rw[h,hs,dw]
lemma iL:z8^2=I ∧ z8^4 = -1 ∧ s2=z8-z8^3 ∧ w=z8+z8^3:=by
 have q3:z8^2=I:=eo
 have q5:z8^4 = -1:=by calc z8^4=(z8^2)^2:=by ring
  _ = -1:=by rw[q3,I_sq]
 have q4:z8^3=(-1+I)/s2:=by
  calc z8^3=z8^2*z8:=by ring
    _=I*((1+I)/s2):=by rw[q3];rfl
    _=(-1+I)/s2:=by
     rw[← mul_div_assoc];congr 1;linear_combination I_sq
 have q1:s2 ≠ 0:=dM
 refine ⟨q3,q5,?_,?_⟩
 · rw[q4];unfold z8;field_simp[q1];linear_combination bZ
 · rw[q4];unfold z8 w;field_simp[q1];linear_combination I*bZ
lemma gV:a9 Tm=T0:=by
 have hx : -2-s2 ≠ 0:=fun h=>by
  have:(-2-s2)*(-2+s2)=2:=by linear_combination -bZ
  rw[h,zM0] at this;norm_num at this
 change ar Tm=T0;unfold Tm;rw[aq _ hx]
 refine aC ?_ (by simp[aT])
 unfold aE;rw[dZ];left;linear_combination -bZ
lemma dA (P:a3.Point) :
 a6 P+(-am P) = -a9 (a6 (a4 P)):=by
 obtain ⟨q9,q8,qG,qi⟩:=iL;have hz:z8 ≠ 0:=aQ;have hw:w ≠ 0:=bP;have hI:I ≠ 0:=cN
 rcases P with ⟨x,y,qH⟩ | ⟨v,hv⟩
 · have hy:y^2=x^5+x:=by simpa [a3,ab] using qH
   change a6 (al x y hy)+(-am (al x y hy)) = -ar (a6 (a4 (al x y hy)))
   by_cases hx0:x=0
   · subst hx0;have hy0:y=0:=q0.mp (by linear_combination hy);subst hy0;have h0:al 0 0 hy=co:=rfl
     have qF:a4 co=co:=by unfold co a4;exact aY (by simp) (by simp)
     rw[h0,bK,show am co=0 by simp[am,dn,bK],qF,bK,bH,gZ,aZ]
   have qb : -x ≠ 0:=g0.mpr hx0;have qu:I*x ≠ 0:=m0 hI hx0
   have qo:a6 (al x y hy)=aI (aD x) (b4 x y) (ao hy hx0) :=av hy hx0
   have qd:(I*y)^2=(-x)^5 + -x:=by
    rw[mW,I_sq,hy];ring
   have qx:am (al x y hy) =aI (aD (-x)) (b4 (-x) (I*y)) (ao qd qb):=by
    unfold am;rw[aW,av qd qb]
   have qn:a6 (a4 (al x y hy)) =aI (aD (I*x)) (b4 (I*x) (z8*y))
     (ao (be hy) qu):=by
    change a6 (al (I*x) (z8*y) (be hy))=_;rw[av (be hy) qu]
   rw[qo,qx,qn,bn]
   by_cases hx1:x=1
   · subst hx1
     have qf:aD (I*1)=0:=by simp[aD]
     have qC:aI (aD (I*1)) (b4 (I*1) (z8*y))
      (ao (be hy) qu)=T0 :=
      aC qf (by simp[b4])
     rw[qC,bC,gZ]
     have qk:I^3 = -I:=by
      calc I^3=I^2*I:=by ring
        _ = -I:=by rw[I_sq];ring
     have hu:aD (-1)=aD 1:=by
      unfold aD;norm_num;ring_nf;rw[qk];ring
     have hv1 : -b4 (-1) (I*y) = -b4 1 y:=by
      unfold b4;norm_num;ring_nf;rw[I_sq];ring
     have qr:aI (aD (-1)) (-b4 (-1) (I*y))
      (by rw[nQ];exact ao qd qb) =
      -aI (aD 1) (b4 1 y) (ao hy hx0):=by
      rw[bn];exact aC hu hv1
     rw[qr,add_neg_cancel]
   by_cases qg:x = -1
   · subst qg
     have hy0:y ≠ 0:=fun h0=>by rw[h0] at hy;norm_num at hy
     have qf:aD (I*(-1)) = -4:=by
      unfold aD;field_simp[hI];ring_nf;rw[I_sq];ring
     have qy:aE (-4)=1/4:=by unfold aE;norm_num
     rw[aq _ (by rw[qf];norm_num),bn]
     have qk:I^3 = -I:=by
      calc I^3=I^2*I:=by ring
        _ = -I:=by rw[I_sq];ring
     have qc:aD (-1) = -2:=by
      unfold aD;norm_num;ring_nf;try rw[qk];try rw[I_sq];ring
     have qD:aD (- -1) = -2:=by
      unfold aD;norm_num;ring_nf;simp only[I_sq,qk];ring
     have qt : -b4 (- -1) (I*y)=b4 (-1) y:=by
      unfold b4;norm_num;ring_nf;rw[I_sq];ring
     have q3:b4 (-1) y ≠ 0:=by
      unfold b4;norm_num
      exact ⟨⟨hz,hy0⟩,fun hc=>by have:=gC Complex.re hc;simp at this⟩
     have qh:aI (aD (- -1)) (-b4 (- -1) (I*y))
      (by rw[nQ];exact ao qd qb) =
      aI (aD (-1)) (b4 (-1) y) (ao hy hx0) :=
      aC (qD.trans qc.symm) qt
     rw[qh];obtain ⟨_,qw⟩:=bv (ao hy hx0) q3;rw[qw];refine aC ?_ ?_
     · have ql:(b4 (-1) y)^2=4:=by rw[ao hy hx0,qc];norm_num
       rw[qc,qf,qy];field_simp[q3];linear_combination -ql
     · have ql:(b4 (-1) y)^2=4:=by rw[ao hy hx0,qc];norm_num
       have qq : -aT (aD (I * -1)) (b4 (I * -1) (z8*y)) = -(7/16)*b4 (-1) y:=by
        have qj:z8+z8^3 ≠ 0:=qi ▸ hw
        have qp:1+z8^2 ≠ 0:=fun hc=>qj (by linear_combination z8*hc)
        have qm:z8^2 ≠ 0:=q9.symm ▸ hI;rw[qf];unfold aT b4
        rw[qi,show z8+z8^3=z8*(1+z8^2) by ring,← q9];field_simp[qp,qm,hz];ring_nf
        rw[show z8^6 = -z8^2 by linear_combination z8^2*q8,q8];ring
       rw[qq,qc];field_simp[q3];ring_nf
       rw[show b4 (-1) y^4=16 by linear_combination (b4 (-1) y^2+4)*ql,ql];ring
   have q7:x^2-1 ≠ 0:=fun hc=>by
    rcases mZ.mp (show (x-1)*(x+1)=0 by linear_combination hc) with h | h
    · exact hx1 (sZ.mp h)
    · exact qg (eq_neg_of_add_eq_zero_left h)
   have q1:x-1 ≠ 0:=s0.mpr hx1
   have qz:z8^6 = -z8^2:=by linear_combination z8^2*q8
   have qB:z8^8=1:=by linear_combination (z8^4-1)*q8
   have qs:aD x ≠ aD (-x):=fun hc=>q7 (by
    unfold aD at hc;field_simp[hx0,qb] at hc;rw[← q9] at hc;ring_nf at hc;simp only[q8] at hc
    have h0:x^2-1=0:=by linear_combination -hc/2
    exact h0)
   have q4:aD (I*x)=(x-1)^2/x:=by
    unfold aD;field_simp[hx0,hI];rw[← q9];ring_nf;simp only[q8];ring
   have qa:aD (I*x) ≠ 0:=by
    rw[q4];exact d0 (w0 2 q1) hx0
   rw[aq _ qa,bn]
   obtain ⟨_,hadd⟩:=bg (ao hy hx0)
    (y₂ := -b4 (-x) (I*y))
    (by rw[nQ];exact ao qd qb) qs
   rw[hadd]
   have q6:aE (aD (I*x)) = -(x^4+1)/(2*x*(x-1)^2):=by
    rw[q4];unfold aE;field_simp[hx0,q1];ring
   have q5:aD x-aD (-x) = -2*z8^2*(x^2-1)/x:=by
    unfold aD;rw[← q9];field_simp[hx0];ring_nf;simp only[q8];ring
   have qA:((b4 x y - -b4 (-x) (I*y))/(aD x-aD (-x)))^2 - 4-aD x-aD (-x)=aE (aD (I*x)):=by
    rw[q6,q5];unfold b4 aD;rw[← q9];field_simp[hx0,q1,q7,hz];rw[hy];ring_nf;simp only[q8,qz,qB];ring
   refine aC qA ?_
   rw[qA,q6,q5];have qj:z8+z8^3 ≠ 0:=qi ▸ hw;have qm:z8^2 ≠ 0:=q9.symm ▸ hI
   have hdy : -aT (aD (I*x)) (b4 (I*x) (z8*y)) =y*((x-1)^4-2*x^2)/(2*(z8+z8^3)*x^2*(x-1)^3):=by
    rw[q4];unfold aT b4;rw[qi,← q9];field_simp[hx0,q1,qj,qm,hz]
   have qp:1+z8^2 ≠ 0:=fun h=>qj (by linear_combination z8*h)
   rw[show z8+z8^3=z8*(1+z8^2) by ring] at hdy;rw[hdy];unfold b4 aD;rw[← q9]
   field_simp[hx0,q1,q7,qp,qm,hz];ring_nf
   simp only[show z8^12 = -1 by linear_combination (z8^8-z8^4+1)*q8,
    show z8^10=z8^2 by linear_combination z8^2*(z8^4-1)*q8,
    qB,qz,q8];ring
 · rw[ac v hv];change a6 aa+(-am aa) = -ar (a6 (a4 aa));have:a4 aa=aa:=rfl
   have qe:am aa=0:=by simp[am,ct,bf]
   rw[bf,qe,this,bf,bH,gZ,aZ]
lemma fx (P:a3.Point) :
 (2:ℤ) • a6 (a4 P)=a9 (a6 P)-a9 (am P) ∧
 (2:ℤ) • am (a4 P)=a9 (a6 P)+a9 (am P):=by
 have q1:∀ Q:a3.Point,(2:ℤ) • a6 (a4 Q)=a9 (a6 Q)-a9 (am Q):=fun Q=>by
  have h1:=gC a9 (dA Q);rw[map_add,map_neg,map_neg] at h1
  have q4:a9 (a9 (a6 (a4 Q))) = -((2:ℤ) • a6 (a4 Q)):=by
   have:=gC (fun γ : AE a5.Point => γ (a6 (a4 Q))) dP
   change a9 (a9 (a6 (a4 Q))) = -(a6 (a4 Q)+a6 (a4 Q)) at this;rw[this,zM]
  rw[q4,neg_neg,← sub_eq_add_neg] at h1;exact h1.symm
 refine ⟨q1 P,?_⟩
 have h2:=q1 (a4 (a4 P));have q5:a6 (a4 (a4 (a4 P)))=am (a4 P):=rfl;have q6:a6 (a4 (a4 P))=am P:=rfl
 have q3:am (a4 (a4 P)) = -a6 P:=by
  rcases P with ⟨x,y,q7⟩ | ⟨v,hv⟩
  · have hy:y^2=x^5+x:=by simpa [a3,ab] using q7
    change a6 (a4 (a4 (a4 (a4 (al x y hy))))) = -a6 (al x y hy)
    have q8:a4 (a4 (a4 (a4 (al x y hy))))=bs (al x y hy):=by
     rw[aW,aW];unfold bs al;congr 1
     · ring
     · calc I*(I*y)=I^2*y:=by ring
        _ = -y:=by rw[I_sq];ring
    rw[q8,dS]
  · rw[ac v hv];simp[am,ct,bf]
 rw[q5,q6,q3,map_neg,sub_neg_eq_add] at h2;rw[h2,aC0]
noncomputable def g8:Matrix (Fin 2) (Fin 2) (endRing a5) := !![aJ,-aJ;aJ,aJ]
lemma gj (z:a3.Jacobian) :
 applyMat2 a5 g8 ((cU.prod cS) z) =(2:ℕ) • (cU.prod cS) (bJ ⟨aj,bj⟩ z):=by
 induction z using QuotientAddGroup.induction_on with
 | H D =>
  have q5:∀ P:a3.Point,applyMat2 a5 g8 ((cU.prod cS) (ag P)) =
    (2:ℕ) • (cU.prod cS) (bJ ⟨aj,bj⟩ (ag P)):=by
   intro P
   have q4:bJ ⟨aj,bj⟩ (ag P) =ag (a4 P):=by
    refine f0 ⟨aj,bj⟩ _ _ ?_
    rw[Finsupp.mapDomain_sub,Finsupp.mapDomain_single,Finsupp.mapDomain_single];rfl
   rw[q4]
   simp only[AddMonoidHom.prod_apply,cq,cH,applyMat2,g8,
    Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,
    Subring.coe_neg,Prod.smul_mk,pI]
   obtain ⟨h1,h2⟩:=fx P
   change a9 (a6 P) + -a9 (am P)=(2:ℕ) • a6 (a4 P) ∧ a9 (a6 P)+a9 (am P)=(2:ℕ) • am (a4 P)
   rw[← sub_eq_add_neg,← natCast_zsmul,← natCast_zsmul];exact ⟨h1.symm,h2.symm⟩
  let q1:a3.Jacobian →+ a5.Point × a5.Point:=aH
   (fun w=>applyMat2 a5 g8 ((cU.prod cS) w)) (fun w₁ w₂=>by
    simp only[applyMat2,AddMonoidHom.prod_apply,map_add,Prod.mk_add_mk,pI]
    exact ⟨by abel,by abel⟩)
  let q3:a3.Jacobian →+ a5.Point × a5.Point:=aH
   (fun w=>(2:ℕ) • (cU.prod cS) (bJ ⟨aj,bj⟩ w))
   (fun w₁ w₂=>by simp[map_add,nsmul_add])
  change q1 (qM D)=q3 (qM D);obtain ⟨E,hE⟩:=cc (qM D);rw[hE,Finsupp.sum,map_sum,map_sum]
  exact fG rfl fun P _=>by
   simp only[map_zsmul];exact congrArg (E P • ·) (q5 P)
lemma gy (P:a3.Point) :
 a6 P+am (a4 P) = -a9 (a6 (aM P))+T0:=by
 have q9 : -T0=T0:=by unfold T0;rw[bn];exact aC rfl (by norm_num)
 obtain ⟨qb,q1,qJ,qO⟩:=iL;have hz:z8 ≠ 0:=aQ;have hw:w ≠ 0:=bP;have hI:I ≠ 0:=cN;have qF:s2 ≠ 0:=dM
 obtain ⟨⟨h1p,h1s⟩,⟨h2p,h2s⟩,⟨h3p,h3s⟩,⟨h4p,h4s⟩⟩:=gR
 have qq:Tp+Tm=T0:=by
  have hne : -2+s2 ≠ -2-s2:=fun h=>qF (by linear_combination h/2)
  obtain ⟨_,hadd⟩:=bg hO iw hne;unfold Tp Tm;rw[hadd];refine aC ?_ (by simp[sub_self])
  simp only[sub_self,zero_div];norm_num;ring
 have qm:T0+T0=0:=bl _;have qI:Tp+Tp=0:=bl _;have qD:Tm+Tm=0:=bl _
 have q5:a4 e9=eu ∧ a4 eu=dG ∧ a4 dG=ed ∧ a4 ed=e9:=by
  refine ⟨?_,?_,?_,?_⟩
  · unfold e9 eu a4;exact aY rfl (by simp)
  · unfold eu dG a4;refine aY ?_ (by simp)
    calc I*(I*z8)=I^2*z8:=by ring
      _ = -z8:=by rw[I_sq];ring
  · unfold dG ed a4;exact aY (by ring) (by simp)
  · unfold ed e9 a4;refine aY ?_ (by simp)
    calc I*(-I*z8) = -I^2*z8:=by ring
      _=z8:=by rw[I_sq];ring
 have q6:aM co=dG ∧ aM e9=co ∧ aM eu=eu ∧ aM ed=ed:=by
  have qR:z8+z8 ≠ 0:=fun h=>hz (by linear_combination h/2)
  have qC:I+1 ≠ 0:=fun h=>by have:=gC Complex.re h;simp at this
  have qw : -I+1 ≠ 0:=fun h=>by have:=gC Complex.re h;simp at this
  refine ⟨?_,?_,?_,?_⟩
  · unfold co;rw[bq _ (by simpa using hz)]
    refine aY ?_ (by simp[ec]);unfold cl;field_simp[hz];ring
  · unfold e9;rw[bq _ qR];exact aY (by simp[cl]) (by simp[ec])
  · have hd:I*z8+z8 ≠ 0:=fun h =>
     m0 qC hz (by linear_combination h)
    unfold eu;rw[bq _ hd];refine aY ?_ (by simp[ec])
    unfold cl;field_simp[hd];rw[← qb];ring_nf;rw[q1];ring
  · have hd : -I*z8+z8 ≠ 0:=fun h =>
     m0 qw hz (by linear_combination h)
    unfold ed;rw[bq _ hd];refine aY ?_ (by simp[ec])
    unfold cl;field_simp[hd];rw[← qb];ring_nf;rw[q1];ring
 rcases P with ⟨x,y,qU⟩ | ⟨v,hv⟩
 · have hy:y^2=x^5+x:=by simpa [a3,ab] using qU
   have q7:∀ {a:ℂ} (ha:(0:ℂ)^2=a^5+a),x=a → al x y hy=al a 0 ha:=fun ha hxa=>by
    subst hxa;have hy0:y=0:=q0.mp (by linear_combination hy-ha);subst hy0;rfl
   change a6 (al x y hy)+am (a4 (al x y hy)) = -a9 (a6 (aM (al x y hy)))+T0
   by_cases hx0:x=0
   · rw[q7 (by norm_num) hx0];change a6 co+am (a4 co) = -a9 (a6 (aM co))+T0
     have qT:a4 co=co:=by unfold co a4;exact aY (by simp) (by simp)
     rw[bK,qT,show am co=0 by simp[am,dn,bK],q6.1,h3p,gV,q9,qm,aZ]
   by_cases hx3:x+z8=0
   · rw[q7 (du 2) (eq_neg_of_add_eq_zero_left hx3)];change a6 dG+am (a4 dG) = -a9 (a6 (aM dG))+T0
     rw[h3p,q5.2.2.1,h4s,dw,bf,map_zero,gZ,zA,aC0,qq]
   by_cases hx1:x=z8
   · rw[q7 (du 0) hx1];change a6 e9+am (a4 e9) = -a9 (a6 (aM e9))+T0
     rw[h1p,q5.1,h2s,q6.2.1,bK,map_zero,gZ,zA,qq]
   by_cases hx2:x=I*z8
   · rw[q7 (du 1) hx2];change a6 eu+am (a4 eu) = -a9 (a6 (aM eu))+T0
     rw[h2p,q5.2.1,h3s,q6.2.2.1,h2p,fW,q9,qm,qI]
   by_cases qN:x = -I*z8
   · rw[q7 (du 3) qN];change a6 ed+am (a4 ed) = -a9 (a6 (aM ed))+T0
     rw[h4p,q5.2.2.2,h1s,q6.2.2.2,h4p,gV,q9,qm,qD]
   have qx:x^2+I ≠ 0:=fun hc=>by
    have:(x-I*z8)*(x+I*z8)=0:=by
     linear_combination hc-I*I_sq-I^2*eo
    rcases mZ.mp this with h | h
    · exact hx2 (sZ.mp h)
    · exact qN (by linear_combination h)
   have q4:cl x ≠ 0:=by
    unfold cl;exact d0 (m0 hz (s0.mpr hx1)) hx3
   have ql : -(I*x) ≠ 0:=g0.mpr (m0 hI hx0)
   have qA:a6 (al x y hy)=aI (aD x) (b4 x y) (ao hy hx0) :=av hy hx0;have qP:z8^2 ≠ 0:=qb.symm ▸ hI
   have qS:z8+z8^3 ≠ 0:=qO ▸ hw
   have qQ:1+z8^2 ≠ 0:=fun hc=>qS (by linear_combination z8*hc)
   have qe:(I*(z8*y))^2=(-(I*x))^5 + -(I*x):=by
    have hs:=be hy;rw[mW,I_sq,show (-(I*x))^5 + -(I*x) = -((I*x)^5+I*x) by ring,← hs];ring
   have qy:am (a4 (al x y hy)) =aI (aD (-(I*x))) (b4 (-(I*x)) (I*(z8*y)))
     (ao qe ql):=by
    change a6 (a4 (a4 (al (I*x) (z8*y) (be hy))))=_;rw[aW,av qe ql]
   have qs:(ec x y)^2=(cl x)^5+cl x:=dC hy hx3
   have qK:a6 (aM (al x y hy)) =aI (aD (cl x)) (b4 (cl x) (ec x y)) (ao qs q4):=by
    rw[bq hy hx3,av qs q4]
   have qd:aD (-(I*x)) = -(x+1)^2/x:=by
    unfold aD;rw[← qb];field_simp[hx0,qP];ring_nf;rw[q1];ring
   have qf:aD x-aD (-(I*x))=(1-z8^2)*(x^2+z8^2)/x:=by
    rw[qd];unfold aD;rw[← qb];field_simp[hx0];ring_nf
    rw[show z8^6 = -z8^2 by linear_combination z8^2*q1];rw[q1];ring
   have qj:(1:ℂ)-z8^2 ≠ 0:=by
    rw[qb];intro hc;have:=gC Complex.re hc;simp at this
   have hxp:x^2+z8^2 ≠ 0:=qb.symm ▸ qx;have hxz:x-z8 ≠ 0:=s0.mpr hx1
   have qu:aD x ≠ aD (-(I*x)):=fun hc=>by
    have h0:(1-z8^2)*(x^2+z8^2)/x=0:=by rw[← qf,sZ.mpr hc]
    exact hxp ((mZ.mp ((dZ.mp h0).resolve_right hx0)).resolve_left qj)
   obtain ⟨_,hadd⟩:=bg (ao hy hx0) (ao qe ql) qu;rw[qA,qy,hadd,qK]
   set L:=(b4 x y-b4 (-(I*x)) (I*(z8*y))) /(aD x-aD (-(I*x)))
   have qi:L=z8*y*(x-z8^2+z8*(x+1)) /(x*(1-z8^2)*(x^2+z8^2)):=by
    dsimp only[L];rw[qf];unfold b4;rw[← qb];field_simp[hx0,qP,qj,hxp,hz];ring
   by_cases qg:cl x=I
   · have qB:aD (cl x)=0:=by simp[aD,qg]
     have hT:aI (aD (cl x)) (b4 (cl x) (ec x y)) (ao qs q4)=T0 :=aC qB (by simp[b4,qg])
     rw[hT];change _ = -ar T0+T0;rw[bC,gZ,zA]
     have qH:(1-z8)*x=z8*(1+z8):=by
      unfold cl at qg;rw[dI hx3,← qb] at qg;exact mL hz (by linear_combination qg)
     have qG:(1:ℂ)-z8 ≠ 0:=fun hc=>by
      have h1:z8=1:=(sZ.mp hc).symm;rw[h1] at q1;norm_num at q1
     have qr:x=z8^2+z8^3-1:=by
      apply mL qG;linear_combination qH+q1
     have qz:L^2-4-aD x-aD (-(I*x))=0:=by
      rw[qi,qd];unfold aD;rw[← qb];field_simp[hx0,qj,hxp];rw[hy,qr];ring_nf
      rw[show z8^27=z8^3 by linear_combination z8^3*(-1+z8^4-z8^8+z8^12-z8^16+z8^20)*q1]
      rw[show z8^26=z8^2 by linear_combination z8^2*(-1+z8^4-z8^8+z8^12-z8^16+z8^20)*q1]
      rw[show z8^25=z8 by linear_combination z8*(-1+z8^4-z8^8+z8^12-z8^16+z8^20)*q1]
      rw[show z8^24=1 by linear_combination (-1+z8^4-z8^8+z8^12-z8^16+z8^20)*q1]
      rw[show z8^23 = -z8^3 by linear_combination z8^3*(1-z8^4+z8^8-z8^12+z8^16)*q1]
      rw[show z8^22 = -z8^2 by linear_combination z8^2*(1-z8^4+z8^8-z8^12+z8^16)*q1]
      rw[show z8^21 = -z8 by linear_combination z8*(1-z8^4+z8^8-z8^12+z8^16)*q1]
      rw[show z8^20 = -1 by linear_combination (1-z8^4+z8^8-z8^12+z8^16)*q1]
      rw[show z8^19=z8^3 by linear_combination z8^3*(-1+z8^4-z8^8+z8^12)*q1]
      rw[show z8^18=z8^2 by linear_combination z8^2*(-1+z8^4-z8^8+z8^12)*q1]
      rw[show z8^17=z8 by linear_combination z8*(-1+z8^4-z8^8+z8^12)*q1]
      rw[show z8^16=1 by linear_combination (-1+z8^4-z8^8+z8^12)*q1]
      rw[show z8^15 = -z8^3 by linear_combination z8^3*(1-z8^4+z8^8)*q1]
      rw[show z8^14 = -z8^2 by linear_combination z8^2*(1-z8^4+z8^8)*q1]
      rw[show z8^13 = -z8 by linear_combination z8*(1-z8^4+z8^8)*q1]
      rw[show z8^12 = -1 by linear_combination (1-z8^4+z8^8)*q1]
      rw[show z8^11=z8^3 by linear_combination z8^3*(-1+z8^4)*q1]
      rw[show z8^10=z8^2 by linear_combination z8^2*(-1+z8^4)*q1]
      rw[show z8^9=z8 by linear_combination z8*(-1+z8^4)*q1]
      rw[show z8^8=1 by linear_combination (-1+z8^4)*q1]
      rw[show z8^7 = -z8^3 by linear_combination z8^3*q1]
      rw[show z8^6 = -z8^2 by linear_combination z8^2*q1]
      rw[show z8^5 = -z8 by linear_combination z8*q1];rw[q1];ring
     refine aC qz ?_
     have qa:=(bg (ao hy hx0) (ao qe ql) qu).choose
     change (L*(aD x-(L^2-4-aD x-aD (-(I*x))))-b4 x y)^2=_
      at qa
     rw[qz] at qa ⊢;exact q0.mp (by linear_combination qa)
   set qh:ℂ:=(1-z8)*x-z8*(1+z8)
   have q3:qh ≠ 0:=fun hc=>qg (by
    unfold cl;rw[dI hx3,← qb];dsimp only[qh] at hc
    linear_combination z8*hc)
   have qc:aD (cl x) = -z8^3*qh^2/((x-z8)*(x+z8)):=by
    unfold aD cl;dsimp only[qh];rw[← qb];field_simp[hx3,hxz,hz];ring
   have qk:aD (cl x) ≠ 0:=by
    rw[qc]
    exact d0 (m0 (g0.mpr (w0 3 hz)) (w0 2 q3))
     (m0 hxz hx3)
   change _ = -ar (aI (aD (cl x)) (b4 (cl x) (ec x y))
    (ao qs q4))+T0
   rw[aq (ao qs q4) qk,bn]
   have q8:aE (aD (cl x)) =4*x*(x^2+z8^2)/((x-z8)*(x+z8)*qh^2):=by
    rw[qc];unfold aE;dsimp only[qh];field_simp[hxz,hx3,q3,hz];ring_nf
    rw[show z8^14 = -z8^2 by linear_combination z8^2*(1-z8^4+z8^8)*q1]
    rw[show z8^13 = -z8 by linear_combination z8*(1-z8^4+z8^8)*q1]
    rw[show z8^12 = -1 by linear_combination (1-z8^4+z8^8)*q1]
    rw[show z8^11=z8^3 by linear_combination z8^3*(-1+z8^4)*q1]
    rw[show z8^10=z8^2 by linear_combination z8^2*(-1+z8^4)*q1]
    rw[show z8^9=z8 by linear_combination z8*(-1+z8^4)*q1]
    rw[show z8^8=1 by linear_combination (-1+z8^4)*q1]
    rw[show z8^7 = -z8^3 by linear_combination z8^3*q1]
    rw[show z8^6 = -z8^2 by linear_combination z8^2*q1]
    rw[show z8^5 = -z8 by linear_combination z8*q1];rw[q1];ring
   have qn:aE (aD (cl x)) ≠ 0:=by
    rw[q8]
    exact d0 (m0 (m0 (by norm_num) hx0) hxp)
     (m0 (m0 hxz hx3) (w0 2 q3))
   obtain ⟨_,qt⟩:=ff
    (y := -aT (aD (cl x)) (b4 (cl x) (ec x y)))
    (by rw[nQ];exact bw (ao qs q4) qk) qn
   rw[qt]
   have qL:L^2-4-aD x-aD (-(I*x)) =2/aE (aD (cl x)):=by
    rw[qi,qd,q8];unfold aD;rw[← qb];field_simp[hx0,qj,hxp,hxz,hx3,q3];rw[hy];dsimp only[qh];ring_nf
    rw[show z8^14 = -z8^2 by linear_combination z8^2*(1-z8^4+z8^8)*q1]
    rw[show z8^12 = -1 by linear_combination (1-z8^4+z8^8)*q1]
    rw[show z8^11=z8^3 by linear_combination z8^3*(-1+z8^4)*q1]
    rw[show z8^10=z8^2 by linear_combination z8^2*(-1+z8^4)*q1]
    rw[show z8^9=z8 by linear_combination z8*(-1+z8^4)*q1]
    rw[show z8^8=1 by linear_combination (-1+z8^4)*q1]
    rw[show z8^7 = -z8^3 by linear_combination z8^3*q1]
    rw[show z8^6 = -z8^2 by linear_combination z8^2*q1]
    rw[show z8^5 = -z8 by linear_combination z8*q1];rw[q1];ring
   refine aC qL ?_
   have qp:b4 (cl x) (ec x y) =2*(1+z8^2)*y*qh/((x-z8)^2*(x+z8)^2):=by
    unfold b4 cl ec;rw[qJ,← qb];dsimp only[qh];field_simp[hx3,hxz,hz];ring_nf
    rw[show z8^6 = -z8^2 by linear_combination z8^2*q1]
    rw[show z8^5 = -z8 by linear_combination z8*q1];rw[q1];ring
   have qo : -aT (aD (cl x)) (b4 (cl x) (ec x y)) =z8*y*(-z8^2*qh^4-2*((x-z8)*(x+z8))^2) /
     ((x-z8)^2*(x+z8)^2*qh^3):=by
    rw[qc,qp];unfold aT;rw[qO,show z8+z8^3=z8*(1+z8^2) by ring];field_simp[hxz,hx3,q3,hz,qQ];ring_nf
    rw[show z8^12 = -1 by linear_combination (1-z8^4+z8^8)*q1]
    rw[show z8^10=z8^2 by linear_combination z8^2*(-1+z8^4)*q1]
    rw[show z8^8=1 by linear_combination (-1+z8^4)*q1]
    rw[show z8^6 = -z8^2 by linear_combination z8^2*q1];rw[q1];ring
   change L*(aD x-(L^2-4-aD x-aD (-(I*x))))-b4 x y=_;rw[qL,qo,q8,qi];unfold aD b4;rw[← qb]
   field_simp[hx0,qj,hxp,hxz,hx3,q3,hz];dsimp only[qh];ring_nf
   rw[show z8^14 = -z8^2 by linear_combination z8^2*(1-z8^4+z8^8)*q1]
   rw[show z8^13 = -z8 by linear_combination z8*(1-z8^4+z8^8)*q1]
   rw[show z8^12 = -1 by linear_combination (1-z8^4+z8^8)*q1]
   rw[show z8^11=z8^3 by linear_combination z8^3*(-1+z8^4)*q1]
   rw[show z8^10=z8^2 by linear_combination z8^2*(-1+z8^4)*q1]
   rw[show z8^9=z8 by linear_combination z8*(-1+z8^4)*q1]
   rw[show z8^8=1 by linear_combination (-1+z8^4)*q1]
   rw[show z8^7 = -z8^3 by linear_combination z8^3*q1]
   rw[show z8^6 = -z8^2 by linear_combination z8^2*q1]
   rw[show z8^5 = -z8 by linear_combination z8*q1];rw[q1];ring
 · rw[ac v hv];change a6 aa+am (a4 aa) = -a9 (a6 (aM aa))+T0;have hs:a4 aa=aa:=rfl
   rw[bf,hs,show am aa=0 by simp[am,ct,bf],fn,h1p,fW,q9,qm,aZ]
lemma ic (P:a3.Point) :
 (6:ℤ) • a6 (aM P) =(3:ℤ) • (-a6 P+a9 (a6 P))-(3:ℤ) • am P ∧
 (6:ℤ) • am (aM P) = -(3:ℤ) • a6 P+(3:ℤ) • (am P+a9 (am P)):=by
 have q1:∀ R:a5.Point,a9 (a9 R) = -((2:ℤ) • R):=fun R=>by
  have:=gC (fun γ : AE a5.Point => γ R) dP
  change a9 (a9 R) = -(R+R) at this;rwa[zM]
 have q3:∀ Q:a3.Point,(2:ℤ) • a6 (aM Q) = -a6 Q+a9 (a6 Q)-am Q:=fun Q=>by
  have h1:=gC a9 (gy Q);rw[map_add,map_add,map_neg,show a9 T0=0 from bC,aZ,q1,neg_neg] at h1
  have h2:=gC a9 (fx Q).2;rw[map_zsmul,map_add,q1,q1] at h2
  have h3:a9 (am (a4 Q)) = -(a6 Q+am Q):=by
   have hs:=dA (a4 Q);have qh:a6 (a4 (a4 Q))=am Q:=rfl;have qi:am (a4 Q)=a6 (a4 (a4 (a4 Q))):=rfl
   have qb:=dA (a4 (a4 Q));have qe:a6 (a4 (a4 Q))=am Q:=rfl
   have hq2:am (a4 (a4 Q)) = -a6 Q:=by
    rcases Q with ⟨x,y,q6⟩ | ⟨v,hv⟩
    · have hy:y^2=x^5+x:=by simpa [a3,ab] using q6
      change a6 (a4 (a4 (a4 (a4 (al x y hy))))) = -a6 (al x y hy)
      have qd:a4 (a4 (a4 (a4 (al x y hy)))) =bs (al x y hy):=by
       rw[aW,aW];unfold bs al;congr 1
       · ring
       · calc I*(I*y)=I^2*y:=by ring
          _ = -y:=by rw[I_sq];ring
      rw[qd,dS]
    · rw[ac v hv];simp[am,ct,bf]
   have qf:a6 (a4 (a4 (a4 Q)))=am (a4 Q):=rfl;rw[qe,hq2,neg_neg,qf] at qb
   rw[← neg_inj,neg_neg,← qb];abel
  rw[h3] at h1;rw[← h1];abel
 have qg:(6:ℤ) • a6 (aM P) =(3:ℤ) • (-a6 P+a9 (a6 P))-(3:ℤ) • am P:=by
  rw[show (6:ℤ)=3*2 by norm_num,mul_zsmul,q3 P,zsmul_sub]
 refine ⟨qg,?_⟩
 have q4:a6 (a4^[6] P) = -am P:=by
  rcases P with ⟨x,y,q6⟩ | ⟨v,hv⟩
  · have hy:y^2=x^5+x:=by simpa [a3,ab] using q6
    change a6 (a4 (a4 (a4 (a4 (a4 (a4 (al x y hy))))))) = -a6 (a4 (a4 (al x y hy)))
    have:a4 (a4 (a4 (a4 (a4 (a4 (al x y hy)))))) =bs (a4 (a4 (al x y hy))):=by
     rw[aW,aW,aW];unfold bs al;congr 1
     · ring
     · calc I*(I*(I*y))
        = I^2*(I*y):=by ring
        _ = -(I*y):=by rw[I_sq];ring
    rw[this,dS]
  · rw[ac v hv];change a6 aa = -am aa;simp[am,ct,bf]
 have qa:am (a4 (a4 (aM P))) = -a6 (aM P):=by
  set Q:=aM P;rcases Q with ⟨x,y,q6⟩ | ⟨v,hv⟩
  · have hy:y^2=x^5+x:=by simpa [a3,ab] using q6
    change a6 (a4 (a4 (a4 (a4 (al x y hy))))) = -a6 (al x y hy)
    have:a4 (a4 (a4 (a4 (al x y hy))))=bs (al x y hy):=by
     rw[aW,aW];unfold bs al;congr 1
     · ring
     · calc I*(I*y)=I^2*y:=by ring
        _ = -y:=by rw[I_sq];ring
    rw[this,dS]
  · rw[ac v hv];simp[am,ct,bf]
 have hinv:=q3 (a4 (a4 (aM P)))
 rw[dz,q4,show a6 (a4 (a4 (aM P))) =am (aM P) from rfl,qa,sub_neg_eq_add] at hinv
 have q5:(2:ℤ) • (-am (aM P)+a9 (am (aM P))) =a6 P-a9 (a6 P)-(3:ℤ) • am P:=by
  have hd:=gC ((2:ℤ) • ·) hinv;rw[zsmul_add,q3 P,← mul_zsmul,zsmul_neg] at hd
  have h4 : -((2*2:ℤ) • am P) = -((3:ℤ) • am P)-am P:=by
   rw[show (2*2:ℤ)=3+1 by norm_num,add_zsmul,one_zsmul];abel
  rw[h4] at hd
  exact eq_of_sub_eq_zero (by
   have:(2:ℤ) • (-am (aM P)+a9 (am (aM P))) - (a6 P-a9 (a6 P)-(3:ℤ) • am P) =
    ((2:ℤ) • (-am (aM P)+a9 (am (aM P))) +(-a6 P+a9 (a6 P)-am P)) - (-((3:ℤ) • am P)-am P):=by abel
   rw[this,← hd,sub_self])
 have q8:∀ R:a5.Point,-(-R+a9 R)-a9 (-R+a9 R)=(3:ℤ) • R:=fun R=>by
  rw[map_add,map_neg,q1,show (3:ℤ)=1+2 by norm_num,add_zsmul,one_zsmul];abel
 have q9:∀ R:a5.Point,-((2:ℤ) • R)-a9 ((2:ℤ) • R) =(2:ℤ) • (-R-a9 R):=fun R=>by
  rw[map_zsmul,zsmul_sub,zsmul_neg]
 have q7:=q9 (-am (aM P)+a9 (am (aM P)));rw[q8,← mul_zsmul,show (2*3:ℤ)=6 by norm_num] at q7
 rw[← q7,q5,map_sub,map_sub,map_zsmul,q1]
 have qc:(3:ℤ) • a6 P=a6 P+(2:ℤ) • a6 P:=by
  rw[show (3:ℤ)=1+2 by norm_num,add_zsmul,one_zsmul]
 rw[neg_zsmul,qc];abel
noncomputable def gJ:Matrix (Fin 2) (Fin 2) (endRing a5) :=
 !![(3:endRing a5)*(-1+aJ),-(3:endRing a5);
  -(3:endRing a5),(3:endRing a5)*(1+aJ)]
lemma gz (z:a3.Jacobian) :
 applyMat2 a5 gJ ((cU.prod cS) z) =(6:ℕ) • (cU.prod cS) (bJ ⟨c5,bS⟩ z):=by
 obtain ⟨⟨h1p,h1s⟩,_,_,_⟩:=gR
 have q7:(6:ℕ) • Tp=0:=by
  dsimp only[Tp];rw[show (6:ℕ)=3*2 by rfl,mul_nsmul',two_nsmul,bl,nsmul_zero]
 have q3:(6:ℕ) • Tm=0:=by
  dsimp only[Tm];rw[show (6:ℕ)=3*2 by rfl,mul_nsmul',two_nsmul,bl,nsmul_zero]
 have qb:∀ P:a3.Point,applyMat2 a5 gJ ((cU.prod cS) (ag P)) =
   (6:ℕ) • (cU.prod cS) (bJ ⟨c5,bS⟩ (ag P)):=by
  intro P
  have q8:bJ ⟨c5,bS⟩ (ag P) =ag (aM P)-ag e9:=by
   exact eb ⟨c5,bS⟩ P
  rw[q8,map_sub,nsmul_sub]
  have q6:(6:ℕ) • (cU.prod cS) (ag e9)=0:=by
   simp[cq,cH,h1p,h1s,Prod.smul_mk,q7,q3]
  rw[q6,sub_zero]
  simp only[AddMonoidHom.prod_apply,cq,cH,applyMat2,gJ,
   Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,
   Prod.smul_mk,pI,← natCast_zsmul]
  obtain ⟨qa,q9⟩:=ic P
  have q1:∀ R:a5.Point,((3:endRing a5):AE a5.Point) R =(3:ℤ) • R:=fun R=>by
   have:(3:endRing a5)=1+1+1:=by norm_num
   rw[this];change R+R+R=(3:ℤ) • R;rw[show (3:ℤ)=1+1+1 by rfl,add_zsmul,add_zsmul,one_zsmul]
  change ((3:endRing a5)*(-1+aJ)).1 (a6 P) +(-(3:endRing a5)).1 (am P)=(6:ℤ) • a6 (aM P) ∧
   (-(3:endRing a5)).1 (a6 P) +((3:endRing a5)*(1+aJ)).1 (am P)=(6:ℤ) • am (aM P)
  refine ⟨?_,?_⟩
  · rw[qa]
    change ((3:endRing a5):AE a5.Point)
     (-a6 P+a9 (a6 P)) +
     (-((3:endRing a5):AE a5.Point) (am P))=_
    rw[q1,q1,sub_eq_add_neg]
  · rw[q9]
    change (-((3:endRing a5):AE a5.Point) (a6 P)) +((3:endRing a5):AE a5.Point)
      (am P+a9 (am P))=_
    rw[q1,q1,neg_zsmul]
 induction z using QuotientAddGroup.induction_on with
 | H D =>
  let q4:a3.Jacobian →+ a5.Point × a5.Point:=aH
   (fun w=>applyMat2 a5 gJ ((cU.prod cS) w)) (fun w₁ w₂=>by
    simp only[applyMat2,AddMonoidHom.prod_apply,map_add,Prod.mk_add_mk,pI]
    exact ⟨by abel,by abel⟩)
  let q5:a3.Jacobian →+ a5.Point × a5.Point:=aH
   (fun w=>(6:ℕ) • (cU.prod cS) (bJ ⟨c5,bS⟩ w))
   (fun w₁ w₂=>by simp[map_add,nsmul_add])
  change q4 (qM D)=q5 (qM D);obtain ⟨E,hE⟩:=cc (qM D);rw[hE,Finsupp.sum,map_sum,map_sum]
  exact fG rfl fun P _=>by
   simp only[map_zsmul];exact congrArg (E P • ·) (qb P)
def ew (e:Perm a3.Point):Prop :=e ∈ a3.autGroup ∧ ∃ (d:ℕ) (M:Matrix (Fin 2) (Fin 2) (endRing a5)),
   d ≠ 0 ∧ ∀ (he:e ∈ a3.autGroup) (z:a3.Jacobian),applyMat2 a5 M ((cU.prod cS) z) =
     d • (cU.prod cS) (bJ ⟨e,he⟩ z)
lemma ie (M:Matrix (Fin 2) (Fin 2) (endRing a5))
 (Q₁ Q₂:a5.Point × a5.Point) :
 applyMat2 a5 M (Q₁+Q₂)=applyMat2 a5 M Q₁+applyMat2 a5 M Q₂:=by
 simp only[applyMat2,Prod.fst_add,Prod.snd_add,map_add,Prod.mk_add_mk,pI];exact ⟨by abel,by abel⟩
lemma fy (M:Matrix (Fin 2) (Fin 2) (endRing a5)) (n:ℕ)
 (Q:a5.Point × a5.Point) :
 applyMat2 a5 M (n • Q)=n • applyMat2 a5 M Q:=by
 induction n with
 | zero=>simp[applyMat2]
 | succ k ih=>rw[succ_nsmul,ie,ih,succ_nsmul]
lemma gq (q1 M₂:Matrix (Fin 2) (Fin 2) (endRing a5))
 (Q:a5.Point × a5.Point) :
 applyMat2 a5 (q1*M₂) Q=applyMat2 a5 q1 (applyMat2 a5 M₂ Q):=by
 simp only[applyMat2,Matrix.mul_apply,Fin.sum_univ_two,Fin.isValue,Subring.coe_add,
  Subring.coe_mul,map_add,pI]
 exact ⟨by change (q1 0 0).1 ((M₂ 0 0).1 Q.1)+(q1 0 1).1 ((M₂ 1 0).1 Q.1) +
           ((q1 0 0).1 ((M₂ 0 1).1 Q.2)+(q1 0 1).1 ((M₂ 1 1).1 Q.2)) =
           (q1 0 0).1 ((M₂ 0 0).1 Q.1)+(q1 0 0).1 ((M₂ 0 1).1 Q.2) +
           ((q1 0 1).1 ((M₂ 1 0).1 Q.1)+(q1 0 1).1 ((M₂ 1 1).1 Q.2));abel,
           by change (q1 1 0).1 ((M₂ 0 0).1 Q.1)+(q1 1 1).1 ((M₂ 1 0).1 Q.1) +
              ((q1 1 0).1 ((M₂ 0 1).1 Q.2)+(q1 1 1).1 ((M₂ 1 1).1 Q.2)) =
              (q1 1 0).1 ((M₂ 0 0).1 Q.1)+(q1 1 0).1 ((M₂ 0 1).1 Q.2) +
              ((q1 1 1).1 ((M₂ 1 0).1 Q.1)+(q1 1 1).1 ((M₂ 1 1).1 Q.2));abel⟩
lemma ig:ew 1 :=⟨one_mem _,1,1,one_ne_zero,fun he z=>by
  have hg:(⟨1,he⟩ : a3.autGroup)=1:=rfl
  rw[hg,map_one,one_nsmul];simp[applyMat2]⟩
lemma ii {e₁ e₂:Perm a3.Point}
 (h₁:ew e₁) (h₂:ew e₂):ew (e₁*e₂):=by
 rcases h₁ with ⟨q3,q5,qa,q8,q6⟩;rcases h₂ with ⟨q1,q7,M₂,q4,q9⟩
 refine ⟨mul_mem q3 q1,q5*q7,qa*M₂,m0 q8 q4,fun he z => ?_⟩
 have qb:(⟨e₁*e₂,he⟩ : a3.autGroup)=⟨e₁,q3⟩*⟨e₂,q1⟩:=rfl
 rw[gq,q9 q1 z,fy,q6 q3,qb,map_mul,mC q5 q7,mul_smul]
 rfl
lemma ck (g:a3.autGroup):ew g.1:=by
 let S:Submonoid (Perm a3.Point) :=
  { carrier:={e | ew e}
    one_mem':=ig
    mul_mem':=ii }
 let K:Subgroup (Perm a3.Point) :=
  { carrier:={e | e ∈ S ∧ e⁻¹ ∈ S}
    one_mem':=⟨one_mem S,by rw[inv_one];exact one_mem S⟩
    mul_mem':=fun {a b} ha hb =>
     ⟨mul_mem ha.1 hb.1,by rw[mul_inv_rev];exact mul_mem hb.2 ha.2⟩
    inv_mem':=fun {a} ha=>⟨ha.2,by simpa using ha.1⟩ }
 have q1:aj ∈ S :=⟨bj,2,g8,by norm_num,fun _ z=>gj z⟩
 have q3:c5 ∈ S :=⟨bS,6,gJ,by norm_num,fun _ z=>gz z⟩
 have q5:aj ∈ K:=⟨q1,show aj⁻¹ ∈ S by
  have:aj⁻¹ = aj^7:=by ext P;rfl
  rw[this];exact pow_mem q1 7⟩
 have q4:c5 ∈ K:=⟨q3,show c5⁻¹ ∈ S by
  have:c5⁻¹ = aj^2*c5*aj^2:=by ext P;rfl
  rw[this];exact mul_mem (mul_mem (pow_mem q1 2) q3) (pow_mem q1 2)⟩
 have hle:Subgroup.closure ({aj,c5} : Set (Perm a3.Point)) ≤ K :=
  (Subgroup.closure_le K).mpr fun e he=>by
   rcases Set.mem_insert_iff.mp he with rfl | h
   · exact q5
   · rw[sI.mp h];exact q4
 exact (hle (gi g)).1
lemma f2 {g:a3.autGroup}
 {q1 q3:ℕ} {q4 M₂:Matrix (Fin 2) (Fin 2) (endRing a5)}
 (q7:q1 ≠ 0) (qa:q3 ≠ 0)
 (h₁:∀ z,applyMat2 a5 q4 ((cU.prod cS) z)=q1 • (cU.prod cS) (bJ g z))
 (h₂:∀ z,applyMat2 a5 M₂ ((cU.prod cS) z)=q3 • (cU.prod cS) (bJ g z)) :
 q4.map (fun α => (q1:ℚ)⁻¹ ⊗ₜ[ℤ] α)=M₂.map (fun α => (q3:ℚ)⁻¹ ⊗ₜ[ℤ] α):=by
 have heq:∀ Q:a5.Point × a5.Point,
  q3 • applyMat2 a5 q4 ((2:ℕ) • Q)=q1 • applyMat2 a5 M₂ ((2:ℕ) • Q):=by
  intro Q
  have hΦ : (cU.prod cS) (gw Q.1+iD Q.2)=(2:ℕ) • Q:=by
   rw[two_nsmul]
   ext <;> (simp[map_add,gN,ip,gP,iq];exact (two_nsmul _).symm)
  rw[← hΦ,h₁,h₂,← mul_smul,← mul_smul,mC q3 q1]
 have q6:∀ i j:Fin 2,((2*q3:ℕ):endRing a5)*q4 i j =((2*q1:ℕ):endRing a5)*M₂ i j:=by
  have q5:∀ (n:ℕ) (α : endRing a5) (R:a5.Point),(((n:endRing a5) * α : endRing a5):AE a5.Point) R =
    n • (α.1 R):=fun n α R=>by
   induction n with
   | zero=>simp
   | succ k ih =>
    rw[Nat.cast_succ,add_mul,oM];change ((k:endRing a5) * α).1 R + α.1 R=_;rw[ih,succ_nsmul]
  intro i j;apply Subtype.ext;ext R
  rw[q5,q5,mC 2 q3,mC 2 q1,mul_smul,mul_smul,← map_nsmul,← map_nsmul];fin_cases j
  · have h:=heq (R,0);rw[show (2:ℕ) • (R,(0:a5.Point))=((2:ℕ) • R,0) by simp[Prod.smul_mk]] at h
    simp only[applyMat2,map_zero,aZ,Prod.smul_mk,pI] at h
    simp only[map_nsmul] at h ⊢;fin_cases i;exacts [h.1,h.2]
  · have h:=heq (0,R);rw[show (2:ℕ) • ((0:a5.Point),R)=(0,(2:ℕ) • R) by simp[Prod.smul_mk]] at h
    simp only[applyMat2,map_zero,zA,Prod.smul_mk,pI,map_nsmul] at h
    simp only[map_nsmul];fin_cases i;exacts [h.1,h.2]
 ext i j;simp only[Matrix.map_apply]
 have q9:(q1:ℚ) ≠ 0:=Nat.cast_ne_zero.mpr q7;have q8:(q3:ℚ) ≠ 0:=Nat.cast_ne_zero.mpr qa
 have h1:(q1:ℚ)⁻¹ ⊗ₜ[ℤ] q4 i j =((2*(q1:ℚ)*(q3:ℚ))⁻¹ * ((2*q3:ℕ):ℚ)) ⊗ₜ[ℤ] q4 i j:=by
  congr 1;push_cast;field_simp[q9,q8]
 have h2:(q3:ℚ)⁻¹ ⊗ₜ[ℤ] M₂ i j =((2*(q1:ℚ)*(q3:ℚ))⁻¹ * ((2*q1:ℕ):ℚ)) ⊗ₜ[ℤ] M₂ i j:=by
  congr 1;push_cast;field_simp[q9,q8]
 have qb:∀ (n:ℕ) (q:ℚ) (α : endRing a5),
  (q*(n:ℚ)) ⊗ₜ[ℤ] α = q ⊗ₜ[ℤ] ((n:endRing a5) * α):=fun n q α => by
  have hq:q*(n:ℚ)=(n:ℤ) • q:=by simp[zsmul_eq_mul,mC]
  have ha:(n:endRing a5) * α = (n:ℤ) • α:=by simp
  rw[hq,ha,TensorProduct.smul_tmul]
 rw[h1,h2,qb,qb,q6]
lemma i7 (q4 q3:ℕ) (q1 M₂:Matrix (Fin 2) (Fin 2) (endRing a5)) :
 (q1*M₂).map (fun α => ((q4*q3:ℕ):ℚ)⁻¹ ⊗ₜ[ℤ] α) =
  q1.map (fun α => (q4:ℚ)⁻¹ ⊗ₜ[ℤ] α)*M₂.map (fun α => (q3:ℚ)⁻¹ ⊗ₜ[ℤ] α):=by
 ext i j
 simp only[Matrix.map_apply,Matrix.mul_apply,Fin.sum_univ_two,TensorProduct.tmul_add,
  Algebra.TensorProduct.tmul_mul_tmul,Nat.cast_mul,mul_inv]
noncomputable def iM:a3.autGroup →* Matrix (Fin 2) (Fin 2) (endAlgebra a5) where
 toFun g :=let h:=(ck g).2
  h.choose_spec.choose.map (fun α => (h.choose:ℚ)⁻¹ ⊗ₜ[ℤ] α)
 map_one':=by
  have h:=(ck 1).2;have hspec:=h.choose_spec.choose_spec
  have hu:=f2 (M₂:=1) hspec.1 one_ne_zero (hspec.2 (one_mem _))
   (fun z=>by rw[map_one,one_nsmul];simp[applyMat2])
  refine hu.trans ?_
  ext i j;fin_cases i <;> fin_cases j <;>
   simp[Algebra.TensorProduct.one_def]
 map_mul' g₁ g₂:=by
  have h₁:=(ck g₁).2;have hs₁:=h₁.choose_spec.choose_spec;have h₂:=(ck g₂).2
  have hs₂:=h₂.choose_spec.choose_spec;have h₁₂:=(ck (g₁*g₂)).2
  have hs₁₂:=h₁₂.choose_spec.choose_spec
  have hprod:∀ z,applyMat2 a5 (h₁.choose_spec.choose*h₂.choose_spec.choose)
   ((cU.prod cS) z) =
   (h₁.choose*h₂.choose) • (cU.prod cS) (bJ (g₁*g₂) z):=fun z=>by
   rw[gq,hs₂.2 g₂.2 z,fy,hs₁.2 g₁.2,map_mul,mC h₁.choose h₂.choose,mul_smul];rfl
  exact (f2 hs₁₂.1 (m0 hs₁.1 hs₂.1) (hs₁₂.2 (g₁*g₂).2) hprod).trans
   (i7 _ _ _ _)
lemma iE :
 IsInducedRepresentation a3 a5 (cU.prod cS) bJ iM:=fun g=>by
 have h:=(ck g).2;have hs:=h.choose_spec.choose_spec
 exact ⟨h.choose,h.choose_spec.choose,hs.1,rfl,hs.2 g.2⟩
end BP
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_444333.main):=by
  intro hmain
  have hsub:=hmain BP.a3 BP.a5 BP.gA
    BP.a6 BP.am BP.cU BP.cS
    BP.gw BP.iD BP.hJ
    BP.iv BP.bJ BP.iM
    BP.f0 BP.iE
  let gσ : BP.a3.autGroup:=⟨BP.aj,BP.bj⟩
  obtain ⟨N,hN⟩:=hsub ⟨gσ,rfl⟩
  have hrep:BP.iM gσ =
      BP.g8.map (fun α => (2:ℚ)⁻¹ ⊗ₜ[ℤ] α):=by
    have h:=(BP.ck gσ).2
    have hs:=h.choose_spec.choose_spec
    exact BP.f2 hs.1 (by norm_num) (hs.2 gσ.2)
      BP.gj
  have h00:=congr_fun (congr_fun (hN.trans hrep) 0) 0
  simp only[OMA.S_mo_444333.embedMat2,OMA.S_mo_444333.includeEnd,Matrix.map_apply,
    BP.g8,Matrix.of_apply,Matrix.cons_val_zero] at h00
  change (1:ℚ) ⊗ₜ[ℤ] N 0 0=(2:ℚ)⁻¹ ⊗ₜ[ℤ] BP.aJ at h00
  have hmul:=congr_arg (((2:ℚ) ⊗ₜ[ℤ] (1:OMA.S_mo_444333.endRing BP.a5)) * ·) h00
  simp only[Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul,
    mul_inv_cancel₀ (by norm_num:(2:ℚ) ≠ 0)] at hmul
  have h2:(2:ℚ) ⊗ₜ[ℤ] N 0 0=(1:ℚ) ⊗ₜ[ℤ] (2*N 0 0):=by
    have hq:(2:ℚ)=(2:ℤ) • (1:ℚ):=by norm_num
    have ha:(2:OMA.S_mo_444333.endRing BP.a5)*N 0 0=(2:ℤ) • N 0 0 :=
      (two_mul (N 0 0)).trans (two_zsmul (N 0 0)).symm
    rw[hq,ha,TensorProduct.smul_tmul]
  rw[h2] at hmul
  have heq:2*N 0 0=BP.aJ:=BP.ix hmul
  have hTp:BP.a9 BP.Tp=0:=by
    change (BP.aJ:AddMonoid.End BP.a5.Point) BP.Tp=0
    rw[← heq]
    change (N 0 0).1 BP.Tp+(N 0 0).1 BP.Tp=0
    dsimp only[BP.Tp];rw[← map_add,BP.bl,map_zero]
  exact BP.ee (BP.fW.symm.trans hTp)
