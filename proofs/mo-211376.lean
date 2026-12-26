import OMAStatements.S_mo_211376
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.IntermediateValue
open MeasureTheory Set Filter Topology
open Real (sqrt cos sin log exp sq_sqrt sqrt_pos sqrt_nonneg sqrt_sq dist_eq volume_Ioc volume_Icc rpow_neg rpow_natCast rpow_mul cos_zero sin_zero continuous_cos continuous_sin sqrt_le_sqrt rpow_pos_of_pos)
open ENNReal (ofReal ofReal_ne_top ofReal_lt_top ofReal_mul ofReal_add ofReal_pos ofReal_zero ofReal_one ofReal_of_nonpos ofReal_toReal toReal_mono toReal_add toReal_nonneg toReal_mul mul_lt_top add_lt_top)
open Finset (sum_congr ne_of_mem_erase mul_sum add_sum_erase mem_erase mem_of_mem_erase sum_const card_univ sum_add_distrib sum_sub_distrib sum_mul sum_eq_zero card_erase_of_mem mem_filter sum_nonneg sum_pos single_le_sum sum_le_sum sum_ite_eq' sum_erase_add sum_add_sum_compl smul_sum countable_toSet prod_congr mem_offDiag mem_product sum_comm sum_subset subset_univ sum_neg_distrib mul_prod_erase affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one weightedVSubOfPoint_apply)
open Metric (ball closedBall mem_ball mem_closedBall isOpen_ball isClosed_closedBall ball_mem_nhds ball_subset_closedBall)
open Submodule (span mem_orthogonal subset_span mem_span_pair eq_of_le_of_finrank_eq span_induction finrank_add_finrank_orthogonal orthogonal_orthogonal mem_orthogonal_singleton_iff_inner_right reflection_mem_subspace_eq_self reflection_mem_subspace_orthogonal_precomplement_eq_neg mem_span_singleton_self smul_mem)
open LinearMap (finrank_range_of_inj toMatrix toMatrix_apply det_toMatrix)
open EuclideanSpace (single equiv proj inner_single_left inner_single_right basisFun basisFun_apply norm_sq_eq)
open Function (Injective update update_of_ne update_self comp_apply)
open Fintype (card_fin)
open PiLp (inner_apply volume_preserving_ofLp volume_preserving_toLp norm_apply_le)
open Module (finrank)
open scoped ENNReal BigOperators RealInnerProductSpace Pointwise Matrix
noncomputable section
namespace MO211376
abbrev I:=ℝ
abbrev uE {α:Type*} [Fintype α] [DecidableEq α] (a:α):=Finset.univ.erase a
abbrev S1 (k:ℕ):=EuclideanSpace I (Fin (k+1))
abbrev S2 (k:ℕ):=EuclideanSpace I (Fin (k+2))
abbrev S3 (k:ℕ):=EuclideanSpace I (Fin (k+3))
abbrev F4 (k:ℕ):=Fin (k+4)
abbrev cB {α:Type*} [PseudoMetricSpace α]:=Metric.closedBall (α:=α)
abbrev Mb {α β:Type*} [MeasurableSpace α] [MeasurableSpace β]:=Measurable (α:=α) (β:=β)
abbrev MS {α:Type*} [MeasurableSpace α]:=MeasurableSet (α:=α)
abbrev Ct {X Y:Type*} [TopologicalSpace X] [TopologicalSpace Y]:=Continuous (X:=X) (Y:=Y)
section
variable {V:Type*} [SeminormedAddCommGroup V] [InnerProductSpace I V]
lemma iSR (x y:V) (r:I):⟪x,r•y⟫=r*⟪x,y⟫:=inner_smul_right x y r
lemma iSL (x y:V) (r:I):⟪r•x,y⟫=r*⟪x,y⟫:=by rw [inner_smul_left,conj_trivial]
lemma iSL1 (x y:V) (r:I):⟪r•x,y⟫=starRingEnd I r*⟪x,y⟫:=inner_smul_left x y r
lemma iAR (x y z:V):⟪x,y+z⟫=⟪x,y⟫+⟪x,z⟫:=inner_add_right x y z
lemma iAL (x y z:V):⟪x+y,z⟫=⟪x,z⟫+⟪y,z⟫:=inner_add_left x y z
lemma iSuR (x y z:V):⟪x,y-z⟫=⟪x,y⟫-⟪x,z⟫:=inner_sub_right x y z
lemma iSuL (x y z:V):⟪x-y,z⟫=⟪x,z⟫-⟪y,z⟫:=inner_sub_left x y z
lemma iSelf (x:V):⟪x,x⟫=‖x‖^2:=real_inner_self_eq_norm_sq x
lemma iComm (x y:V):⟪y,x⟫=⟪x,y⟫:=real_inner_comm x y
lemma nS2 (x y:V):‖x-y‖^2=‖x‖^2-2*⟪x,y⟫+‖y‖^2:=norm_sub_sq_real x y
lemma nA2 (x y:V):‖x+y‖^2=‖x‖^2+2*⟪x,y⟫+‖y‖^2:=norm_add_sq_real x y
lemma aRI (x y:V):|⟪x,y⟫|<=‖x‖*‖y‖:=abs_real_inner_le_norm x y
lemma i0L (x:V):⟪(0:V),x⟫=0:=inner_zero_left x
end
lemma cTr (r:I):starRingEnd I r=r:=conj_trivial r
lemma iSgL {ι:Type*} [Fintype ι] [DecidableEq ι] (i:ι) (a:I) (v:EuclideanSpace I ι):⟪single i a,v⟫=a*v i:=by rw [inner_single_left,conj_trivial]
lemma nSmul {V:Type*} [SeminormedAddCommGroup V] [NormedSpace I V] (r:I) (x:V):‖r•x‖=|r| * ‖x‖:=by rw [norm_smul,Real.norm_eq_abs]
lemma nNN {V:Type*} [SeminormedAddCommGroup V] (x:V):0<=‖x‖:=norm_nonneg x
lemma d0R {V:Type*} [SeminormedAddCommGroup V] (x:V):dist x 0=‖x‖:=dist_zero_right x
lemma nP {V:Type*} [NormedAddCommGroup V] {x:V} (h:x≠0):0<‖x‖:=norm_pos_iff.mpr h
lemma fAFO {V:Type*} [NormedAddCommGroup V] [InnerProductSpace I V] [FiniteDimensional I V] (K:Submodule I V):finrank I K+finrank I Kᗮ=finrank I V:=K.finrank_add_finrank_orthogonal
lemma mOSI {V:Type*} [NormedAddCommGroup V] [InnerProductSpace I V] {v w:V}:w∈(I ∙ v)ᗮ↔⟪v,w⟫=0:=Submodule.mem_orthogonal_singleton_iff_inner_right
lemma mCB {α:Type*} [PseudoMetricSpace α] {x y:α} {r:I}:x∈cB y r↔dist x y<=r:=Metric.mem_closedBall
lemma mBl {α:Type*} [PseudoMetricSpace α] {x y:α} {r:I}:x∈ball y r↔dist x y<r:=Metric.mem_ball
lemma sCg {ι β:Type*} [AddCommMonoid β] {s t:Finset ι} {f g:ι->β} (h1:s=t) (h2:∀ x∈t,f x=g x):∑ x∈s,f x=∑ x∈t,g x:=Finset.sum_congr h1 h2
lemma aSE {ι β:Type*} [AddCommMonoid β] [DecidableEq ι] (s:Finset ι) (f:ι->β) {a:ι} (h:a∈s):f a+∑ x∈s.erase a,f x=∑ x∈s,f x:=Finset.add_sum_erase s f h
lemma mML {a b c:I} (h:a<=b) (hc:0<=c):c*a<=c*b:=mul_le_mul_of_nonneg_left h hc
lemma mMR {a b c:I} (h:a<=b) (hc:0<=c):a*c<=b*c:=mul_le_mul_of_nonneg_right h hc
lemma aOP {a:I} (h:0<a):|a|=a:=abs_of_pos h
lemma aON {a:I} (h:0<=a):|a|=a:=abs_of_nonneg h
lemma rNA (a:I):‖a‖=|a|:=Real.norm_eq_abs a
lemma fES {n:ℕ}:finrank I (EuclideanSpace I (Fin n))=n:=finrank_euclideanSpace_fin
lemma tRoR {a:I} (h:0<=a):(ofReal a).toReal=a:=ENNReal.toReal_ofReal h
lemma oRL {a b:I} (h:a<=b):ofReal a<=ofReal b:=ENNReal.ofReal_le_ofReal h
lemma inM {α β:Type*} [Zero β] {s:Set α} {a:α} (h:a∈s) (f:α->β):s.indicator f a=f a:=Set.indicator_of_mem h f
lemma inN {α β:Type*} [Zero β] {s:Set α} {a:α} (h:a∉s) (f:α->β):s.indicator f a=0:=Set.indicator_of_notMem h f
lemma mMn {α:Type*} [MeasurableSpace α] {μ:Measure α} {s t:Set α} (h:s⊆t):μ s<=μ t:=measure_mono h
lemma mMN {α:Type*} [MeasurableSpace α] {μ:Measure α} {s t:Set α} (h:s⊆t) (ht:μ t=0):μ s=0:=measure_mono_null h ht
lemma mBLT {α:Type*} [PseudoMetricSpace α] [MeasurableSpace α] {μ:Measure α} [IsLocallyFiniteMeasure μ] [ProperSpace α] {x:α} {r:I}:μ (ball x r)<⊤:=measure_ball_lt_top
lemma nWL {α:Type*} [TopologicalSpace α] {a:α} {s:Set α}:𝓝[s] a<=𝓝 a:=nhdsWithin_le_nhds
lemma ntL {a b:ℝ≥0∞} (hb:b≠⊤) (h:a<=b):a≠⊤:=ne_top_of_le_ne_top hb h
lemma lLL {α:Type*} [Preorder α] {a b c:α} (h1:a<b) (h2:b<=c):a<c:=lt_of_lt_of_le h1 h2
lemma lLe {α:Type*} [Preorder α] {a b c:α} (h1:a<=b) (h2:b<c):a<c:=lt_of_le_of_lt h1 h2
lemma lTr {α:Type*} [Preorder α] {a b c:α} (h1:a<=b) (h2:b<=c):a<=c:=le_trans h1 h2
lemma lLN {α:Type*} [PartialOrder α] {a b:α} (h1:a<=b) (h2:a≠b):a<b:=lt_of_le_of_ne h1 h2
lemma nME {α:Type*} [DecidableEq α] {s:Finset α} {a b:α} (h:a∈s.erase b):a≠b:=Finset.ne_of_mem_erase h
lemma mEr {α:Type*} [DecidableEq α] {s:Finset α} {a b:α} (h:a≠b/\a∈s):a∈s.erase b:=Finset.mem_erase.mpr h
lemma iII {α E:Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ:Measure α} {s:Set α} {f:α->E} (hs:MS s):Integrable (s.indicator f) μ↔IntegrableOn f s μ:=integrable_indicator_iff hs
lemma iIC {α E:Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace I E] [CompleteSpace E] {μ:Measure α} {s:Set α} (e:E) (hs:MS s):∫ a,s.indicator (fun _=>e) a ∂μ=μ.real s•e:=integral_indicator_const e hs
lemma mSL {α:Type*} [MeasurableSpace α] {f g:α->I} (hf:Mb f) (hg:Mb g):MS {a | f a<=g a}:=measurableSet_le hf hg
lemma mSLt {α:Type*} [MeasurableSpace α] {f g:α->I} (hf:Mb f) (hg:Mb g):MS {a | f a<g a}:=measurableSet_lt hf hg
lemma mNN {a b:I} (ha:0<=a) (hb:0<=b):0<=a*b:=mul_nonneg ha hb
lemma abN (a:I):0<=|a|:=abs_nonneg a
lemma mIC {a:I} (h:a≠0):a*a⁻¹=1:=mul_inv_cancel₀ h
lemma iMC {a:I} (h:a≠0):a⁻¹*a=1:=inv_mul_cancel₀ h
lemma mRD {α:Type*} [MeasurableSpace α] (μ:Measure α) (s:Set α):μ.real s=(μ s).toReal:=Measure.real_def μ s
lemma evF {α:Type*} {l:Filter α} {p:α->Prop} (h:∀ x,p x):∀ᶠ x in l,p x:=Eventually.of_forall h
lemma fMU {α:Type*} [Fintype α] (a:α):a∈Finset.univ:=Finset.mem_univ a
lemma msC {α β:Type*} [MeasurableSpace α] [MeasurableSpace β] {b:β}:Mb (fun _:α=>b):=measurable_const
lemma ctC {α β:Type*} [TopologicalSpace α] [TopologicalSpace β] {y:β}:Ct (fun _:α=>y):=continuous_const
lemma iOC {α E:Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ:Measure α} {s:Set α} {c:E} (hs:μ s≠⊤):IntegrableOn (fun _=>c) s μ:=integrableOn_const hs
lemma tCN {α β:Type*} [TopologicalSpace β] {l:Filter α} {b:β}:Tendsto (fun _=>b) l (𝓝 b):=tendsto_const_nhds
lemma sEM (a b:I):a•b=a*b:=smul_eq_mul a b
lemma aSM {α E:Type*} [MeasurableSpace α] [TopologicalSpace E] {μ:Measure α} {b:E}:AEStronglyMeasurable (fun _=>b) μ:=aestronglyMeasurable_const
lemma m1 {α:Type*} [MulOneClass α] (a:α):a*1=a:=mul_one a
lemma aZ {α:Type*} [AddZeroClass α] (a:α):a+0=a:=add_zero a
lemma m0 {α:Type*} [MulZeroClass α] (a:α):a*0=0:=mul_zero a
lemma zA {α:Type*} [AddZeroClass α] (a:α):0+a=a:=zero_add a
lemma oM {α:Type*} [MulOneClass α] (a:α):1*a=a:=one_mul a
lemma zM0 {α:Type*} [MulZeroClass α] (a:α):0*a=0:=zero_mul a
lemma sS {α:Type*} [AddGroup α] (a:α):a-a=0:=sub_self a
lemma sZ {α:Type*} [SubNegZeroMonoid α] (a:α):a-0=a:=sub_zero a
lemma sSm {M α:Type*} [Monoid M] [MulAction M α] (a b:M) (x:α):a•b•x=(a*b)•x:=smul_smul a b x
lemma cA {α β:Type*} {a₁ a₂:α} (f:α->β) (h:a₁=a₂):f a₁=f a₂:=congrArg f h
lemma iP {a:I} (h:0<a):0<a⁻¹:=inv_pos.mpr h
lemma sP {a b:I} (h:a<b):0<b-a:=sub_pos.mpr h
lemma sNN {a b:I} (h:a<=b):0<=b-a:=sub_nonneg.mpr h
lemma sqP {a:I} (h:0<a):0<a^2:=sq_pos_of_pos h
lemma aLM {a b:I} (h:|a|<b):-b<a/\a<b:=abs_lt.mp h
lemma mPs {a b:I} (ha:0<a) (hb:0<b):0<a*b:=mul_pos ha hb
lemma dPs {a b:I} (ha:0<a) (hb:0<b):0<a/b:=div_pos ha hb
lemma aNN {a b:I} (ha:0<=a) (hb:0<=b):0<=a+b:=add_nonneg ha hb
lemma abM (a b:I):|a*b|=|a| * |b|:=abs_mul a b
lemma sqA (a:I):|a|^2=a^2:=sq_abs a
lemma oP (n:ℕ):(1:I)^n=1:=one_pow n
lemma zL1:(0:I)<=1:=zero_le_one
lemma zLt1:(0:I)<1:=zero_lt_one
lemma tN0:(2:ℕ)≠0:=two_ne_zero
lemma mSCB {α:Type*} [PseudoMetricSpace α] [MeasurableSpace α] [OpensMeasurableSpace α] {x:α} {r:I}:MS (cB x r):=measurableSet_closedBall
lemma mSIcc {a b:I}:MS (Icc a b):=measurableSet_Icc
lemma mSIoc {a b:I}:MS (Ioc a b):=measurableSet_Ioc
lemma ctI {α:Type*} [TopologicalSpace α]:Ct (id:α->α):=continuous_id
lemma msI {α:Type*} [MeasurableSpace α]:Mb (id:α->α):=measurable_id
abbrev Sp (n:ℕ):=OMA.S_mo_211376.Space n
def cC {D N:ℕ} (U:Fin N->Sp D) (t:I):Set (Sp D) :={x:Sp D | ‖x‖<1/\∀ i:Fin N,⟪U i,x⟫<=t*‖x‖}
def RegT {D N:ℕ} (V:Fin N->Sp D):Prop :=(∀ i,‖V i‖=1)/\∀ i j,i≠j->⟪V i,V j⟫=-((N-1:I)⁻¹)
abbrev SO (n:ℕ):={A:Matrix (Fin n) (Fin n) I // Aᵀ*A=1/\A.det=1}
lemma so_mul_transpose {n:ℕ} (A:SO n):A.1*A.1ᵀ=1 :=mul_eq_one_comm.mp A.2.1
instance (n:ℕ):Group (SO n) where
 one:=⟨1,by simp,by simp⟩
 mul A B:=⟨A.1*B.1,by
  rw[Matrix.transpose_mul,Matrix.mul_assoc,<-Matrix.mul_assoc A.1ᵀ A.1 B.1,A.2.1,Matrix.one_mul,B.2.1],
  by rw[Matrix.det_mul,A.2.2,B.2.2,m1]⟩
 inv A:=⟨A.1ᵀ,by rw[Matrix.transpose_transpose,so_mul_transpose A],
  by rw[Matrix.det_transpose,A.2.2]⟩
 mul_assoc A B C:=Subtype.ext (Matrix.mul_assoc A.1 B.1 C.1)
 one_mul A:=Subtype.ext (Matrix.one_mul A.1)
 mul_one A:=Subtype.ext (Matrix.mul_one A.1)
 inv_mul_cancel A:=Subtype.ext A.2.1
instance (n:ℕ):IsTopologicalGroup (SO n) where
 continuous_mul:=by
  refine Continuous.subtype_mk ?_ _
  exact(continuous_subtype_val.comp continuous_fst).mul
   (continuous_subtype_val.comp continuous_snd)
 continuous_inv:=by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun i=>continuous_pi fun j=>?_
  exact((continuous_apply i).comp ((continuous_apply j).comp continuous_subtype_val))
lemma isCompact_SO_set (n:ℕ) :
 IsCompact {A:Matrix (Fin n) (Fin n) I | Aᵀ*A=1/\A.det=1}:=by
 have d:IsClosed {A:Matrix (Fin n) (Fin n) I | Aᵀ*A=1/\A.det=1}:=by
  have l:IsClosed {A:Matrix (Fin n) (Fin n) I | Aᵀ*A=1}:=by
   have w:Ct (fun A:Matrix (Fin n) (Fin n) I=>Aᵀ) :=continuous_pi fun i=>continuous_pi fun j =>
    (continuous_apply i).comp (continuous_apply j)
   exact isClosed_eq (w.mul ctI) ctC
  have z:IsClosed {A:Matrix (Fin n) (Fin n) I | A.det=1} :=isClosed_eq (ctI.matrix_det) ctC;exact l.inter z
 have g:{A:Matrix (Fin n) (Fin n) I | Aᵀ*A=1/\A.det=1} ⊆univ.pi fun _=>univ.pi fun _=>Icc (-1:I) 1:=(by intro A ⟨F,_⟩ i _ j _;have e:(Aᵀ*A) j j=1:=(by rw[F];simp);have h:∑ k:Fin n,(A k j)^2=1:=(by simpa [Matrix.mul_apply,sq] using e);have B:(A i j)^2<=1:=(by rw[<-h];exact single_le_sum (fun k _=>sq_nonneg (A k j)) (fMU i));exact ⟨by nlinarith,by nlinarith⟩);exact(isCompact_univ_pi fun _=>isCompact_univ_pi fun _=>isCompact_Icc).of_isClosed_subset
  d g
instance (n:ℕ):CompactSpace (SO n) :=isCompact_iff_compactSpace.mp (isCompact_SO_set n)
def soToLI {n:ℕ} (A:SO n):Sp n ≃ₗᵢ[I] Sp n :=
 { toLinearEquiv:=LinearEquiv.ofLinearMap
    ((equiv (Fin n) I).symm.toLinearEquiv.toLinearMap.comp ((Matrix.toLin' A.1).comp (equiv (Fin n) I).toLinearEquiv.toLinearMap))
    ((equiv (Fin n) I).symm.toLinearEquiv.toLinearMap.comp ((Matrix.toLin' A.1ᵀ).comp (equiv (Fin n) I).toLinearEquiv.toLinearMap))
    (by
     ext x i
     simp only[LinearMap.comp_apply,LinearEquiv.coe_coe,LinearMap.id_apply,Matrix.toLin'_apply]
     have h:A.1.mulVec (A.1ᵀ.mulVec (equiv (Fin n) I x)) =(A.1*A.1ᵀ).mulVec (equiv (Fin n) I x) :=Matrix.mulVec_mulVec _ _ _
     change (A.1.mulVec (A.1ᵀ.mulVec (equiv (Fin n) I x))) i=x i
     rw[h,so_mul_transpose A,Matrix.one_mulVec];rfl)
    (by
     ext x i
     simp only[LinearMap.comp_apply,LinearEquiv.coe_coe,LinearMap.id_apply,Matrix.toLin'_apply]
     have h:A.1ᵀ.mulVec (A.1.mulVec (equiv (Fin n) I x)) =(A.1ᵀ*A.1).mulVec (equiv (Fin n) I x) :=Matrix.mulVec_mulVec _ _ _
     change (A.1ᵀ.mulVec (A.1.mulVec (equiv (Fin n) I x))) i=x i
     rw[h,A.2.1,Matrix.one_mulVec];rfl)
   norm_map':=fun x=>by
    change ‖(equiv (Fin n) I).symm
     (A.1.mulVec (equiv (Fin n) I x))‖=‖x‖
    have hsq:‖((equiv (Fin n) I).symm (A.1.mulVec (equiv (Fin n) I x)))‖^2=‖x‖^2:=by
     rw[norm_sq_eq,norm_sq_eq];simp only[rNA,sqA];have d:∑ i,((equiv (Fin n) I).symm (A.1.mulVec (equiv (Fin n) I x)) i)^2 =(A.1.mulVec (equiv (Fin n) I x)) ⬝ᵥ
      (A.1.mulVec (equiv (Fin n) I x)):=by simp[dotProduct,sq]
     have e:(A.1.mulVec (equiv (Fin n) I x)) ⬝ᵥ
      (A.1.mulVec (equiv (Fin n) I x)) =
      (equiv (Fin n) I x) ⬝ᵥ
       ((A.1ᵀ*A.1).mulVec (equiv (Fin n) I x)):=by
      rw[Matrix.dotProduct_mulVec,<-Matrix.mulVec_transpose,Matrix.mulVec_mulVec,dotProduct_comm]
     rw[d,e,A.2.1,Matrix.one_mulVec];simp[dotProduct,sq]
    nlinarith[nNN ((equiv (Fin n) I).symm (A.1.mulVec (equiv (Fin n) I x))),nNN x] }
lemma soToLI_apply {n:ℕ} (A:SO n) (x:Sp n) (i:Fin n) :
 soToLI A x i=∑ j:Fin n,A.1 i j*x j:=rfl
lemma soToLI_mul {n:ℕ} (A B:SO n) (x:Sp n) :
 soToLI (A*B) x=soToLI A (soToLI B x):=by
 ext i;simp only[soToLI_apply];change ∑ j,(A.1*B.1) i j*x j=∑ k,A.1 i k*∑ j,B.1 k j*x j;simp_rw[Matrix.mul_apply,sum_mul,mul_sum];rw[sum_comm];refine sCg rfl fun k _=>sCg rfl fun j _=>by ring
lemma soToLI_one {n:ℕ} (x:Sp n):soToLI (1:SO n) x=x:=by ext i;change ∑ j,(1:Matrix (Fin n) (Fin n) I) i j*x j=x i;simp[Matrix.one_apply]
lemma soToLI_det {n:ℕ} (A:SO n) :
 LinearMap.det (soToLI A).toLinearEquiv.toLinearMap=1:=by
 let b:=basisFun (Fin n) I;rw[<-det_toMatrix b.toBasis];have d:toMatrix b.toBasis b.toBasis (soToLI A).toLinearEquiv.toLinearMap=A.1:=(by ext i j;rw[toMatrix_apply];change (soToLI A (b j)) i=A.1 i j;rw[soToLI_apply];simp[b,basisFun_apply]);rw[d,A.2.2]
def liToSO {n:ℕ} (U:Sp n ≃ₗᵢ[I] Sp n)
 (hdet:LinearMap.det U.toLinearEquiv.toLinearMap=1):SO n :=
 let b:=basisFun (Fin n) I
 let M:Matrix (Fin n) (Fin n) I:=toMatrix b.toBasis b.toBasis U.toLinearEquiv.toLinearMap
 ⟨M,by
  ext i j
  rw[Matrix.mul_apply,Matrix.one_apply]
  have hcol:∀ k l,M k l=⟪b k,U (b l)⟫:=by intro k l;dsimp[M];rw[toMatrix_apply];simp[b,inner_single_left]
  have d:∑ k:Fin n,Mᵀ i k*M k j=⟪U (b i),U (b j)⟫:=by simp_rw[Matrix.transpose_apply,hcol];rw[<-b.sum_inner_mul_inner (U (b i)) (U (b j))];refine sCg rfl fun k _=>by rw[iComm (U (b i)) (b k)]
  rw[d,U.inner_map_map,orthonormal_iff_ite.mp b.orthonormal i j],
  by rw[det_toMatrix,hdet]⟩
lemma soToLI_liToSO {n:ℕ} (U:Sp n ≃ₗᵢ[I] Sp n)
 (d:LinearMap.det U.toLinearEquiv.toLinearMap=1) :
 soToLI (liToSO U d)=U:=by
 ext x i;let b:=basisFun (Fin n) I;rw[soToLI_apply];have e:∀ k l,(liToSO U d).1 k l=U (b l) k:=(by intro k l;change (toMatrix b.toBasis b.toBasis U.toLinearEquiv.toLinearMap) k l=U (b l) k;rw[toMatrix_apply];simp[b]);simp_rw[e];have g:x=∑ j:Fin n,x j•b j:=by ext k;simp[b,basisFun_apply,Pi.single_apply]
 conv_rhs=>rw[g,map_sum]
 simp[Finset.sum_apply,mul_comm]
lemma continuous_soToLI_apply {n:ℕ} :
 Ct (fun p:SO n × Sp n=>soToLI p.1 p.2):=by
 have e:(fun p:SO n × Sp n=>soToLI p.1 p.2) =(equiv (Fin n) I).symm ∘
  (fun p:SO n × Sp n=>fun i=>∑ j,p.1.1 i j*p.2 j):=by
  ext ⟨B,y⟩ i;exact soToLI_apply B y i
 rw[e];refine(equiv (Fin n) I).symm.continuous.comp ?_
 refine continuous_pi fun i=>continuous_finsetSum _ fun j _=>?_
 have g:Ct (fun p:SO n × Sp n=>p.1.1 i j):=(by have d:Ct (fun A:SO n=>(A.1:Matrix (Fin n) (Fin n) I)) :=continuous_subtype_val;exact(continuous_apply j).comp ((continuous_apply i).comp (d.comp continuous_fst)));have h:Ct (fun p:SO n × Sp n=>p.2 j) :=((proj j:Sp n →L[I] I).continuous).comp continuous_snd;exact g.mul h
lemma det_reflection_orth_span {n:ℕ} {v:Sp n} (d:v≠0) :
 LinearMap.det ((I ∙ v)ᗮ.reflection.toLinearEquiv.toLinearMap)=-1:=by
 have h:=(I ∙ v)ᗮ.det_reflection;rw[orthogonal_orthogonal,finrank_span_singleton d,pow_one] at h;exact h
lemma det_sq_eq_one_of_linearIsometryEquiv {n:ℕ} (U:Sp n ≃ₗᵢ[I] Sp n) :
 LinearMap.det U.toLinearEquiv.toLinearMap=1 \/ LinearMap.det U.toLinearEquiv.toLinearMap=-1:=by
 let b:=basisFun (Fin n) I;let M:Matrix (Fin n) (Fin n) I:=toMatrix b.toBasis b.toBasis U.toLinearEquiv.toLinearMap;have w:Mᵀ*M=1:=(by ext i j;rw[Matrix.mul_apply,Matrix.one_apply];have e:∀ k l,M k l=⟪b k,U (b l)⟫:=(by intro k l;dsimp[M];rw[toMatrix_apply];simp[b,inner_single_left]);have g:∑ k:Fin n,Mᵀ i k*M k j=⟪U (b i),U (b j)⟫:=(by simp_rw[Matrix.transpose_apply,e];rw[<-b.sum_inner_mul_inner (U (b i)) (U (b j))];refine sCg rfl fun k _=>by rw[iComm (U (b i)) (b k)]);rw[g,U.inner_map_map,orthonormal_iff_ite.mp b.orthonormal i j]);have h:M.det*M.det=1:=(by have:=cA Matrix.det w;rwa[Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at this);have d:M.det=LinearMap.det U.toLinearEquiv.toLinearMap:=det_toMatrix b.toBasis _;rw[<-d];exact mul_self_eq_one_iff.mp h
lemma so_transitive {n:ℕ} (g:2<=n) {x y:Sp n} (e:‖x‖=1) (d:‖y‖=1) :
 ∃ A:SO n,soToLI A x=y:=by
 by_cases N:x=y;{exact ⟨1,by rw[soToLI_one,N]⟩}
 . have T:x-y≠0:=sub_ne_zero.mpr N;let j:Sp n ≃ₗᵢ[I] Sp n:=(I ∙ (x-y))ᗮ.reflection
   have z:j x=y:=by
    have F:x+y∈(I ∙ (x-y))ᗮ:=(by rw[mOSI,iSuL,iAR,iAR,iSelf,iSelf,e,d,iComm y x];ring);have X:j (x+y)=x+y:=reflection_mem_subspace_eq_self F;have Y:j (x-y)=-(x-y) :=reflection_mem_subspace_orthogonal_precomplement_eq_neg
     (mem_span_singleton_self _)
    have O:j (x+y)+j (x-y)=j ((x+y)+(x-y)):=(map_add j _ _).symm;rw[X,Y] at O;have Z:(x+y)+(x-y)=(2:I)•x:=(by module);have h5:(x+y)+-(x-y)=(2:I)•y:=(by module);rw[Z,h5,map_smul] at O;exact smul_right_injective (Sp n) (by norm_num:(2:I)≠0) O.symm
   have Q:y≠0:=fun h=>(by simp[h] at d);have J:0<finrank I (I ∙ y)ᗮ:=(by have K:=fAFO (I ∙ y);rw[finrank_span_singleton Q,fES] at K;omega);obtain⟨⟨w,hw⟩,S⟩:=Module.finrank_pos_iff_exists_ne_zero.mp J;have G:w≠0:=fun h=>S (Subtype.ext h);let l:Sp n ≃ₗᵢ[I] Sp n:=(I ∙ w)ᗮ.reflection
   have B:l y=y:=by
    refine reflection_mem_subspace_eq_self ?_
    rw[mOSI];have:=mem_orthogonal_singleton_iff_inner_right.mp hw;rwa[iComm]
   let U:Sp n ≃ₗᵢ[I] Sp n:=j.trans l;have M:LinearMap.det U.toLinearEquiv.toLinearMap=1:=(by have H:U.toLinearEquiv.toLinearMap =l.toLinearEquiv.toLinearMap.comp j.toLinearEquiv.toLinearMap:=rfl;rw[H,LinearMap.det_comp,det_reflection_orth_span G,det_reflection_orth_span T];norm_num);refine⟨liToSO U M,?_⟩
   rw[soToLI_liToSO];change l (j x)=y;rw[z,B]
lemma riML {n:ℕ} (j:2<=n)
 (d:Measure (Sp n)) [IsFiniteMeasure d]
 (g:OMA.S_mo_211376.RotationInvariant d)
 {E:Set (Sp n)} (e:MS E) :
 d E=∫⁻ x:Sp n,(if x=0 then E.indicator 1 0 else volume {y:Sp n | ‖y‖<1/\y≠0/\(‖x‖/‖y‖)•y∈E} / volume (ball (0:Sp n) 1)) ∂d:=by
 let:MeasurableSpace (SO n):=borel (SO n)
 have:BorelSpace (SO n):=⟨rfl⟩;let q9:TopologicalSpace.PositiveCompacts (SO n):=⟨⟨univ,isCompact_univ⟩,by simp⟩;let w:Measure (SO n):=Measure.haarMeasure q9;have:Measure.IsHaarMeasure w:=Measure.isHaarMeasure_haarMeasure q9;have F:w univ=1:=Measure.haarMeasure_self;have:IsProbabilityMeasure w:=⟨F⟩;have H:Mb (fun p:SO n × Sp n=>soToLI p.1⁻¹ p.2) :=(continuous_soToLI_apply.comp (continuous_inv.prodMap ctI)).measurable
 have X:Mb (fun p:SO n × Sp n =>
  E.indicator (1:Sp n->ℝ≥0∞) (soToLI p.1⁻¹ p.2)) :=
  (msC.indicator e).comp H
 let Φ:Sp n->ℝ≥0∞:=fun x=>∫⁻ A:SO n,E.indicator 1 (soToLI A⁻¹ x) ∂w
 have q1:d E=∫⁻ x,Φ x ∂d:=by
  have N:∀ A:SO n,d E=∫⁻ x,E.indicator 1 (soToLI A⁻¹ x) ∂d:=by intro A;have qc:=g (soToLI A⁻¹) (soToLI_det A⁻¹);have h1:d E=Measure.map (soToLI A⁻¹) d E:=(by rw[qc]);rw[h1,Measure.map_apply (soToLI A⁻¹).continuous.measurable e,<- lintegral_indicator_one ((soToLI A⁻¹).continuous.measurable e)];rfl
  calc
    d E=∫⁻ _:SO n,d E ∂w:=by simp[F]
    _ = ∫⁻ A:SO n,∫⁻ x:Sp n,E.indicator 1 (soToLI A⁻¹ x) ∂d ∂w :=lintegral_congr N
    _ = ∫⁻ x:Sp n,Φ x ∂d:=lintegral_lintegral_swap X.aemeasurable
 rw[q1];refine lintegral_congr fun x=>?_
 by_cases qb:x=0;{subst qb;rw[if_pos rfl];dsimp[Φ];simp_rw[map_zero];simp[F]}
 . rw[if_neg qb]
   have q5:∀ y:Sp n,y≠0->Φ x=Φ ((‖x‖/‖y‖)•y):=by
    intro y q7;have J:0<‖x‖:=nP qb;have Q:0<‖y‖:=nP q7;obtain⟨B,hB⟩:=so_transitive j (x:=(‖y‖⁻¹)•y) (y:=(‖x‖⁻¹)•x)
     (by rw[nSmul,aOP (iP Q),iMC Q.ne'])
     (by rw[nSmul,aOP (iP J),iMC J.ne'])
    have qf:soToLI B ((‖x‖/‖y‖)•y)=x:=(by rw[div_eq_mul_inv,mul_smul,map_smul,hB,sSm,mIC J.ne',one_smul]);dsimp[Φ];have qa:=MeasureTheory.lintegral_mul_left_eq_self (μ:=w)
     (fun A:SO n=>E.indicator (1:Sp n->ℝ≥0∞) (soToLI A⁻¹ ((‖x‖/‖y‖)•y))) B⁻¹
    rw[<-qa];refine lintegral_congr fun A=>?_
    have qd:soToLI A⁻¹ x=soToLI (B⁻¹*A)⁻¹ ((‖x‖/‖y‖)•y):=(by rw[mul_inv_rev,inv_inv,soToLI_mul,qf]);rw[qd]
   let K:Set (Sp n):={y:Sp n | ‖y‖<1/\y≠0/\(‖x‖/‖y‖)•y∈E};have G:MS K:=(by have h1:MS {y:Sp n | ‖y‖<1} :=mSLt continuous_norm.measurable msC;have h2:MS {y:Sp n | y≠0}:=(measurableSet_singleton 0).compl;have h3:MS {y:Sp n | (‖x‖/‖y‖)•y∈E} :=((msC.div continuous_norm.measurable).smul msI) e;exact h1.inter (h2.inter h3));have Y:0<volume (ball (0:Sp n) 1) :=Metric.measure_ball_pos volume 0 zLt1;have Z:volume (ball (0:Sp n) 1)≠⊤:=measure_ball_lt_top.ne;let l:Measure (Sp n):=volume.restrict (ball (0:Sp n) 1);have:IsFiniteMeasure l:=⟨by simp[l,mBLT]⟩;have S:∀ A:SO n,Measure.map (soToLI A) l=l:=by intro A;have q2:(soToLI A) ⁻¹' ball (0:Sp n) 1=ball 0 1:=(by ext z;simp[mBl]);ext s hs;rw[Measure.map_apply (soToLI A).continuous.measurable hs,Measure.restrict_apply ((soToLI A).continuous.measurable hs),Measure.restrict_apply hs,<-q2,<-Set.preimage_inter];rw[(soToLI A).measurePreserving.measure_preimage (hs.inter measurableSet_ball).nullMeasurableSet];rw[q2]
   have T:Mb (fun p:SO n × Sp n =>
    K.indicator (1:Sp n->ℝ≥0∞) (soToLI p.1⁻¹ p.2)) :=
    (msC.indicator G).comp H
   have q3:l K=∫⁻ y,(∫⁻ A:SO n,K.indicator 1 (soToLI A⁻¹ y) ∂w) ∂l:=by
    have N:∀ A:SO n,l K=∫⁻ y,K.indicator 1 (soToLI A⁻¹ y) ∂l:=by intro A;have h1:l K=Measure.map (soToLI A⁻¹) l K:=(by rw[S A⁻¹]);rw[h1,Measure.map_apply (soToLI A⁻¹).continuous.measurable G,<- lintegral_indicator_one ((soToLI A⁻¹).continuous.measurable G)];rfl
    calc
      l K=∫⁻ _:SO n,l K ∂w:=by simp[F]
      _ = ∫⁻ A:SO n,∫⁻ y:Sp n,K.indicator 1 (soToLI A⁻¹ y) ∂l ∂w :=lintegral_congr N
      _ = ∫⁻ y:Sp n,∫⁻ A:SO n,K.indicator 1 (soToLI A⁻¹ y) ∂w ∂l :=lintegral_lintegral_swap T.aemeasurable
   have q4:K⊆ball (0:Sp n) 1:=fun y hy=>(by simpa [mBl] using hy.1);have U:l K=volume K:=by rw[Measure.restrict_apply G,inter_eq_self_of_subset_left q4]
   have q6:∀ᵐ y ∂l,(∫⁻ A:SO n,K.indicator 1 (soToLI A⁻¹ y) ∂w)=Φ x:=by
    have qe:∀ᵐ y ∂l,y∈ball (0:Sp n) 1/\y≠0:=(by have h1:∀ᵐ y ∂l,y∈ball (0:Sp n) 1:=ae_restrict_mem measurableSet_ball;have h2:∀ᵐ y ∂l,y≠0:=(by have:l {0}=0:=(by rw[Measure.restrict_apply (measurableSet_singleton 0)];have:NeZero n:=⟨by omega⟩;exact mMN Set.inter_subset_left (measure_singleton 0));exact ae_iff.mpr (by simpa using this));exact h1.and h2);filter_upwards [qe] with y ⟨q8,q7⟩;rw[q5 y q7];refine lintegral_congr fun A=>?_
    have M:soToLI A⁻¹ y∈K↔soToLI A⁻¹ ((‖x‖/‖y‖)•y)∈E:=by simp only[K,mem_ofPred_eq,LinearIsometryEquiv.norm_map,map_smul];have h1:‖y‖<1:=(by simpa [mBl] using q8);have h2:soToLI A⁻¹ y≠0:=fun h=>q7 ((soToLI A⁻¹).injective (by simpa using h));exact ⟨fun h=>h.2.2,fun h=>⟨h1,h2,h⟩⟩
    by_cases h:soToLI A⁻¹ ((‖x‖/‖y‖)•y)∈E;{have h':(‖x‖/‖y‖)•soToLI A⁻¹ y∈E:=(by rwa[<-map_smul]);simp[h',M.mpr h]};{have h':(‖x‖/‖y‖)•soToLI A⁻¹ y ∉ E:=(by rwa[<-map_smul]);simp[h',mt M.mp h]}
   have O:l univ=volume (ball (0:Sp n) 1):=(by simp[l]);have q0:volume K=Φ x*volume (ball (0:Sp n) 1):=(by rw[<-U,q3,lintegral_congr_ae q6,lintegral_const,O]);rw[q0,ENNReal.mul_div_cancel_right Y.ne' Z]
def fN {n:ℕ} [NeZero n] (s:Affine.Simplex I (Sp n) n) (i:Fin (n+1)) :
 Sp n :=
 (s.inradius)⁻¹•s.touchpoint ∅ i
lemma facetNormal_norm {n:ℕ} [NeZero n] (s:Affine.Simplex I (Sp n) n)
 (d:s.incenter=0) (i:Fin (n+1)):‖fN s i‖=1:=by
 have h:0<s.inradius:=s.inradius_pos;have g:‖s.touchpoint ∅ i‖=s.inradius:=(by have e:=s.touchpoint_mem_insphere i;rw[EuclideanGeometry.mem_sphere,Affine.Simplex.insphere_center,Affine.Simplex.insphere_radius,d,d0R] at e;exact e);rw[fN,nSmul,aOP (iP h),g,iMC h.ne']
lemma affineSpan_simplex_eq_top {n:ℕ} (s:Affine.Simplex I (Sp n) n) :
 affineSpan I (Set.range s.points)=⊤:=by
 have d:finrank I (vectorSpan I (Set.range s.points))=n :=s.independent.finrank_vectorSpan (card_fin (n+1));have e:(affineSpan I (Set.range s.points)).direction=⊤:=(by rw[direction_affineSpan];exact Submodule.eq_top_of_finrank_eq (by rw[d,fES]));rw[eq_top_iff];intro x _;have g:x -ᵥ s.points 0∈(affineSpan I (Set.range s.points)).direction:=(by rw[e];trivial);simpa using AffineSubspace.vadd_mem_of_mem_direction g (subset_affineSpan I _ ⟨0,rfl⟩)
lemma sidEq {n:ℕ} [NeZero n]
 (s:Affine.Simplex I (Sp n) n) (d:s.incenter=0) (i:Fin (n+1)) (x:Sp n) :
 s.signedInfDist i x=s.inradius-⟪fN s i,x⟫:=by
 have N:0<s.inradius:=s.inradius_pos;let p:=s.touchpoint ∅ i;have e:p∈affineSpan I (Set.range (s.faceOpposite i).points) :=s.touchpoint_mem_affineSpan ∅ i;have F:s.signedInfDist i p=0:=(by rw[s.range_faceOpposite_points i] at e;rw[Affine.Simplex.signedInfDist,AffineSubspace.signedInfDist_eq_signedDist_of_mem e,signedDist_self]);have G:s.signedInfDist i 0=s.inradius:=(by rw[<-d];exact s.signedInfDist_incenter i);have:Fact (finrank I (Sp n)=n):=⟨fES⟩;have l:affineSpan I (Set.range (s.faceOpposite i).points) =s.insphere.orthRadius p:=s.affineSpan_faceOpposite_eq_orthRadius_insphere i;let u:=fN s i;have g:‖u‖=1:=facetNormal_norm s d i;have j:p=s.inradius•u:=(by dsimp[u,fN];rw[sSm,mIC N.ne',one_smul]);let w:Sp n:=(x-p)-⟪u,x-p⟫•u;have z:⟪w,p⟫=0:=(by dsimp[w];rw[j,iSR,iSuL,iSL,iSelf,g,iComm (x-s.inradius•u) u];ring);have h:p+w∈affineSpan I (Set.range (s.faceOpposite i).points):=(by rw[l,EuclideanGeometry.Sphere.mem_orthRadius_iff_inner_left,Affine.Simplex.insphere_center,d];simpa [vsub_eq_sub,sZ,add_sub_cancel_left] using z);have A:s.signedInfDist i (p+w)=0:=(by rw[s.range_faceOpposite_points i] at h;rw[Affine.Simplex.signedInfDist,AffineSubspace.signedInfDist_eq_signedDist_of_mem h,signedDist_self]);have H:x=(p+w)+(1-⟪u,x⟫/s.inradius)•(0-p):=(by have O:⟪u,x-p⟫=⟪u,x⟫-s.inradius:=(by rw[iSuR,j,iSR,iSelf,g];ring);have Q:(1-⟪u,x⟫/s.inradius)•(0-p)=(⟪u,x⟫-s.inradius)•u:=(by rw[zero_sub,smul_neg,j,sSm];have:-((1-⟪u,x⟫/s.inradius)*s.inradius)=⟪u,x⟫-s.inradius:=(by field_simp[N.ne'];ring);rw[<-neg_smul,this]);rw[Q];dsimp[w];rw[O];abel);have K:=(s.signedInfDist i).toAffineMap.map_vadd (p+w)
  ((1-⟪u,x⟫/s.inradius)•((0:Sp n) -ᵥ p))
 have M:(s.signedInfDist i).toAffineMap.linear ((1-⟪u,x⟫/s.inradius)•((0:Sp n) -ᵥ p)) =(1-⟪u,x⟫/s.inradius)*(s.signedInfDist i 0-s.signedInfDist i p):=(by rw[map_smul,AffineMap.linearMap_vsub,vsub_eq_sub,sEM];rfl);have B:((1-⟪u,x⟫/s.inradius)•((0:Sp n) -ᵥ p)) +ᵥ (p+w)=x:=by simpa [vadd_eq_add,vsub_eq_sub,add_comm] using H.symm
 have J:s.signedInfDist i x =(1-⟪u,x⟫/s.inradius)*(s.signedInfDist i 0-s.signedInfDist i p)+s.signedInfDist i (p+w):=by
  change (s.signedInfDist i).toAffineMap x=_
  conv_lhs=>rw[<-B]
  rw[K,M];rfl
 rw[J,A,G,F];simp only[sZ,aZ];dsimp[u];field_simp[N.ne']
lemma mCIff {n:ℕ} [NeZero n]
 (s:Affine.Simplex I (Sp n) n) (d:s.incenter=0) (x:Sp n) :
 x∈s.closedInterior↔∀ i:Fin (n+1),⟪fN s i,x⟫<=s.inradius:=by
 have e:x∈affineSpan I (Set.range s.points):=(by rw[affineSpan_simplex_eq_top];trivial);obtain⟨w,z,rfl⟩:=eq_affineCombination_of_mem_affineSpan_of_fintype e;rw[s.affineCombination_mem_closedInterior_iff z];have g:∀ i:Fin (n+1),s.inradius-⟪fN s i,Finset.univ.affineCombination I s.points w⟫ =w i*s.height i:=fun i=>(by have A:=s.signedInfDist_affineCombination i z;rw[sidEq s d i] at A;simpa [Affine.Simplex.height,Affine.Simplex.altitudeFoot,dist_eq_norm_vsub] using A);constructor;{intro hw i;have h:0<s.height i:=s.height_pos i;linarith[mNN (hw i).1 h.le,g i]}
 . intro hin
   have l:∀ i:Fin (n+1),0<=w i:=fun i =>
    nonneg_of_mul_nonneg_left (by linarith[hin i,g i]) (s.height_pos i)
   intro i;refine⟨l i,?_⟩
   have B:w i<=∑ j:Fin (n+1),w j :=single_le_sum (fun j _=>l j) (fMU i);linarith
lemma isClosed_closedInterior {n:ℕ} [NeZero n]
 (s:Affine.Simplex I (Sp n) n) (d:s.incenter=0) :
 IsClosed s.closedInterior:=by
 have e:s.closedInterior=⋂ i:Fin (n+1),{x:Sp n | ⟪fN s i,x⟫<=s.inradius}:=(by ext x;simp[mCIff s d]);rw[e];exact isClosed_iInter fun i=>isClosed_le (ctC.inner ctI) ctC
lemma pmFOI {n:ℕ} [NeZero n]
 (s:Affine.Simplex I (Sp n) n) (e:s.incenter=0) {i j:Fin (n+1)} (d:j≠i) :
 ⟪fN s i,s.points j⟫=s.inradius:=by
 have g:=s.signedInfDist_apply_of_ne d;rw[sidEq s e i] at g;linarith
lemma htEq {n:ℕ} [NeZero n]
 (s:Affine.Simplex I (Sp n) n) (d:s.incenter=0) (i:Fin (n+1)) :
 s.height i=s.inradius-⟪fN s i,s.points i⟫:=by
 have e:=s.signedInfDist_apply_self i;rw[sidEq s d i] at e;exact e.symm
lemma sInvHt {n:ℕ} [NeZero n]
 (s:Affine.Simplex I (Sp n) n) :
 ∑ i:Fin (n+1),(s.height i)⁻¹=(s.inradius)⁻¹:=by
 have h:=s.inradius_eq_abs_inv_sum;have d:0<∑ i:Fin (n+1),(s.height i)⁻¹ :=sum_pos (fun i _=>iP (s.height_pos i)) Finset.univ_nonempty;simp only[Affine.Simplex.excenterWeightsUnnorm_empty_apply] at h;rw[aOP (iP d)] at h;rw[h,inv_inv]
lemma eqPr {n:ℕ} [NeZero n]
 (s:Affine.Simplex I (Sp n) n) (g:s.Equilateral) (e:s.incenter=0) :
 RegT (fN s) /\
 (∀ i,s.points i=-((n:I)*s.inradius)•fN s i) /\
 s.closedInterior⊆cB (0:Sp n) ((n:I)*s.inradius):=by
 have h:(0:I)<n:=Nat.cast_pos.mpr (NeZero.pos n);have hr:0<s.inradius:=s.inradius_pos;let Z:Fin (n+1):=0;let q0:Fin (n+1):=⟨1,Nat.succ_lt_succ (NeZero.pos n)⟩;have qn:Z≠q0:=(by simp[Z,q0,Fin.ext_iff]);let d:I:=dist (s.points Z) (s.points q0);have q1:∀ i j:Fin (n+1),i≠j->‖s.points i-s.points j‖=d:=(by intro i j q7;rw[<-dist_eq_norm];exact g.dist_eq q7 qn);have q8:0<d:=dist_pos.mpr (s.independent.injective.ne qn);let c:Sp n:=((n+1:I)⁻¹)•∑ i:Fin (n+1),s.points i;have T:∑ i:Fin (n+1),(s.points i-c)=0:=(by rw[sum_sub_distrib,sum_const,card_univ,card_fin,<- Nat.cast_smul_eq_nsmul I];dsimp[c];rw[sSm];have:((n+1:ℕ):I)*((n+1:I)⁻¹)=1:=(by push_cast;exact mIC (by positivity));rw[this,one_smul,sS]);have H:∀ i:Fin (n+1),∑ j:Fin (n+1),‖s.points i-s.points j‖^2=(n:I)*d^2:=by intro i;rw[<-aSE _ _ (fMU i)];simp only[sS,norm_zero,sq,m0,zA];have q9:∑ j∈uE i,‖s.points i-s.points j‖*‖s.points i-s.points j‖ =∑ _∈uE i,d*d :=sCg rfl fun j hj=>(by rw[q1 i j (nME hj).symm]);rw[q9,sum_const,card_erase_of_mem (fMU i),card_univ,card_fin];simp
 have J:∀ i:Fin (n+1),‖s.points i-c‖^2=(n:I)/(2*((n:I)+1))*d^2:=by
  have K:∀ i:Fin (n+1),((n:I)+1)*‖s.points i-c‖^2+∑ j:Fin (n+1),‖s.points j-c‖^2 =(n:I)*d^2:=by
   intro i;rw[<-H i];have q2:∀ j:Fin (n+1),‖s.points i-s.points j‖^2 =‖s.points i-c‖^2+‖s.points j-c‖^2-2*⟪s.points i-c,s.points j-c⟫:=(by intro j;have:s.points i-s.points j=(s.points i-c)-(s.points j-c):=(by abel);rw[this,nS2];ring);simp_rw[q2,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,card_fin,nsmul_eq_mul,<-mul_sum,<-inner_sum,T,inner_zero_right,m0,sZ]
   push_cast;ring
  have qm:2*((n:I)+1)*∑ j:Fin (n+1),‖s.points j-c‖^2 =((n:I)+1)*((n:I)*d^2):=by
   have U:∑ i:Fin (n+1),(((n:I)+1)*‖s.points i-c‖^2 +∑ j:Fin (n+1),‖s.points j-c‖^2)=∑ _:Fin (n+1),(n:I)*d^2 :=sCg rfl fun i _=>K i;simp only[sum_add_distrib,<-mul_sum,sum_const,card_univ,card_fin,nsmul_eq_mul] at U
   push_cast at U;linarith
  have X:∑ j:Fin (n+1),‖s.points j-c‖^2=(n:I)/2*d^2:=(by have qa:(n:I)+1≠0:=(by positivity);nlinarith);intro i;have hi:=K i;rw[X] at hi;have qa:(n:I)+1≠0:=(by positivity);field_simp[qa];linarith
 let R:I:=sqrt ((n:I)/(2*((n:I)+1)))*d;have qs:0<R:=mPs (sqrt_pos.mpr (by positivity)) q8;have q3:R^2=(n:I)/(2*((n:I)+1))*d^2:=(by dsimp[R];rw[mul_pow,sq_sqrt (by positivity)]);have G:∀ i,‖s.points i-c‖=R:=fun i=>(by have U:=J i;rw[<-q3] at U;nlinarith[nNN (s.points i-c)]);have A:∀ i j:Fin (n+1),i≠j -> ⟪s.points i-c,s.points j-c⟫=-R^2/(n:I):=(by intro i j q7;have U:d^2=‖(s.points i-c)-(s.points j-c)‖^2:=(by have:(s.points i-c)-(s.points j-c)=s.points i-s.points j:=(by abel);rw[this,q1 i j q7]);rw[nS2,G i,G j] at U;have h2:d^2=2*((n:I)+1)/(n:I)*R^2:=(by rw[q3];field_simp[h.ne']);rw[h2] at U;field_simp[h.ne'] at U ⊢;linarith);have l:∀ i:Fin (n+1),
  let q:=c-((n:I)⁻¹)•(s.points i-c)
  q∈affineSpan I (Set.range (s.faceOpposite i).points) /\
  (s.points i-c)∈(affineSpan I (Set.range (s.faceOpposite i).points)).directionᗮ:=by
  intro i;let q:=c-((n:I)⁻¹)•(s.points i-c)
  have qb:q=((n:I)⁻¹)•∑ j∈uE i,s.points j:=by
   have M:∑ j∈uE i,(s.points j-c)=-(s.points i-c):=by have:=aSE Finset.univ (fun j=>s.points j-c) (fMU i);rw[T] at this;exact eq_neg_of_add_eq_zero_right this
   have U:∑ j∈uE i,s.points j=(n:I)•c-(s.points i-c):=by
    rw[sum_sub_distrib,sum_const,card_erase_of_mem (fMU i),card_univ,card_fin,Nat.add_sub_cancel,<-Nat.cast_smul_eq_nsmul I] at M
    calc
      ∑ j∈uE i,s.points j
        = (∑ j∈uE i,s.points j-(n:I)•c)+(n:I)•c:=by abel
      _ = -(s.points i-c)+(n:I)•c:=by rw[M]
      _ = (n:I)•c-(s.points i-c):=by abel
   rw[U,smul_sub,sSm,iMC h.ne',one_smul]
  refine⟨?_,?_⟩
  . have qt:q∈affineSpan I (s.points '' {i}ᶜ):=by
     let p':{j:Fin (n+1) // j≠i}->Sp n:=fun j=>s.points j.1;have qc:Set.range p'=s.points '' {i}ᶜ:=(by ext y;simp[p']);have Y:∑ _:{j:Fin (n+1) // j≠i},(n:I)⁻¹=1:=by rw[sum_const,card_univ,Fintype.card_subtype_compl,card_fin,Fintype.card_unique,Nat.add_sub_cancel,nsmul_eq_mul,mIC h.ne']
     have qd:q=Finset.univ.affineCombination I p' (fun _=>(n:I)⁻¹):=by
      rw[affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ Y (0:Sp n)];simp only[weightedVSubOfPoint_apply,vsub_eq_sub,sZ,vadd_eq_add,aZ,<- smul_sum,qb];congr 1;exact Finset.sum_subtype (uE i)
       (fun j=>by simp) (fun j=>s.points j)
     rw[qd,<-qc];exact affineCombination_mem_affineSpan Y p'
    rwa[s.range_faceOpposite_points i]
  . rw[s.range_faceOpposite_points i,direction_affineSpan,mem_orthogonal];intro v hv;have qp:∀ u∈vectorSpan I (s.points '' {i}ᶜ),⟪u,s.points i-c⟫=0:=by intro u hu;rw[vectorSpan_def] at hu;refine span_induction (p:=fun u _=>⟪u,s.points i-c⟫=0) ?_ ?_ ?_ ?_ hu;{rintro _ ⟨a,⟨j₁,hj₁,rfl⟩,b,⟨j₂,hj₂,rfl⟩,rfl⟩;simp only[vsub_eq_sub];have q2:s.points j₁-s.points j₂=(s.points j₁-c)-(s.points j₂-c):=(by abel);rw[q2,iSuL,iComm (s.points i-c) (s.points j₁-c),iComm (s.points i-c) (s.points j₂-c),A i j₁ (Ne.symm hj₁),A i j₂ (Ne.symm hj₂),sS]};{simp};{intro x y _ _ hx hy;rw[iAL,hx,hy,aZ]};{intro r x _ hx;rw[iSL1,hx,m0]}
    exact qp v hv
 have N:∀ i:Fin (n+1),s.height i=((n:I)+1)/(n:I)*R:=by
  intro i;let F:=affineSpan I (Set.range (s.faceOpposite i).points);let q:=c-((n:I)⁻¹)•(s.points i-c);have qh:q∈F:=(l i).1;have q4:s.points i -ᵥ q=(((n:I)+1)/(n:I))•(s.points i-c):=(by simp only[vsub_eq_sub,q];rw[show ((n:I)+1)/(n:I)=1+(n:I)⁻¹ by field_simp[h.ne'],add_smul,one_smul];abel);have O:s.points i -ᵥ q∈F.directionᗮ:=by rw[q4];exact smul_mem _ _ (l i).2
  have Q:(EuclideanGeometry.orthogonalProjection F (s.points i):Sp n)=q:=by
   have S:(EuclideanGeometry.orthogonalProjection F q:Sp n)=q :=EuclideanGeometry.orthogonalProjection_eq_self_iff.mpr qh;rw[<-S];exact cA Subtype.val
    (EuclideanGeometry.orthogonalProjection_eq_orthogonalProjection_iff_vsub_mem.mpr O)
  have qi:s.altitudeFoot i=q:=Q;rw[Affine.Simplex.height,qi,dist_eq_norm_vsub,q4,nSmul,aOP (by positivity),G i]
 have qe:c=Finset.univ.affineCombination I s.points (fun _=>((n+1:I)⁻¹)):=by
  rw[affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ _ (0:Sp n)]
  . simp only[weightedVSubOfPoint_apply,vsub_eq_sub,sZ,vadd_eq_add,aZ,<- smul_sum,c]
  . simp[sum_const,mIC (by positivity:(n:I)+1≠0)]
 have qf:c∈affineSpan I (Set.range s.points):=(by rw[affineSpan_simplex_eq_top];trivial);have q5:∀ i:Fin (n+1),s.signedInfDist i c=R/(n:I):=(by intro i;rw[qe,s.signedInfDist_affineCombination i (by simp[sum_const,mIC (by positivity:(n:I)+1≠0)])];have hh:‖s.points i -ᵥ ↑((s.faceOpposite i).orthogonalProjectionSpan (s.points i))‖=s.height i:=(by rw[Affine.Simplex.height,Affine.Simplex.altitudeFoot,dist_eq_norm_vsub]);rw[hh,N i];field_simp[h.ne',(by positivity:(n:I)+1≠0)]);have z:c=0:=(by have qq:=(s.exists_forall_signedInfDist_eq_iff_eq_incenter qf).mp ⟨R/(n:I),q5⟩;rw[qq,e]);have qj:R=(n:I)*s.inradius:=by have h0:=q5 0;rw[z,<-e,s.signedInfDist_incenter 0] at h0;field_simp[h.ne'] at h0;linarith
 have qg:∀ i:Fin (n+1),s.touchpoint ∅ i=-((n:I)⁻¹)•s.points i:=by
  intro i;let F:=affineSpan I (Set.range (s.faceOpposite i).points);let q:=-((n:I)⁻¹)•s.points i;have qk:q=c-((n:I)⁻¹)•(s.points i-c):=(by simp[q,z]);have qh:q∈F:=qk ▸ (l i).1;have O:(0:Sp n) -ᵥ q∈F.directionᗮ:=by have:(0:Sp n) -ᵥ q=((n:I)⁻¹)•(s.points i-c):=(by simp[q,z,vsub_eq_sub]);rw[this];exact smul_mem _ _ (l i).2
  have Q:(EuclideanGeometry.orthogonalProjection F (0:Sp n):Sp n)=q:=by
   have S:(EuclideanGeometry.orthogonalProjection F q:Sp n)=q :=EuclideanGeometry.orthogonalProjection_eq_self_iff.mpr qh;rw[<-S];exact cA Subtype.val
    (EuclideanGeometry.orthogonalProjection_eq_orthogonalProjection_iff_vsub_mem.mpr O)
  change (EuclideanGeometry.orthogonalProjection F s.incenter:Sp n)=q;rw[e,Q]
 have B:∀ i,s.points i=-((n:I)*s.inradius)•fN s i:=(by intro i;rw[fN,qg i,sSm,sSm];have:-((n:I)*s.inradius)*s.inradius⁻¹*-((n:I)⁻¹)=1:=(by field_simp[h.ne',hr.ne']);rw[this,one_smul]);refine⟨⟨facetNormal_norm s e,?_⟩,B,?_⟩;{intro i j q7;have U:=A i j q7;rw[z,sZ,sZ,B i,B j,iSL1,iSR,qj] at U;simp only[cTr] at U;have qa:(n:I)*s.inradius≠0:=(mPs h hr).ne';have h2:((n:I)*s.inradius)^2*⟪fN s i,fN s j⟫ =((n:I)*s.inradius)^2*(-((n:I)⁻¹)):=(by have:-((n:I)*s.inradius)*(-((n:I)*s.inradius)*⟪fN s i,fN s j⟫) =((n:I)*s.inradius)^2*⟪fN s i,fN s j⟫:=(by ring);rw[<-this,U];field_simp[h.ne']);have h3:=mul_left_cancel₀ (pow_ne_zero 2 qa) h2;simpa [Nat.cast_add,Nat.cast_one,add_sub_cancel_right] using h3}
 . intro x hx;rw[mCB,d0R];have q6:x∈affineSpan I (Set.range s.points):=(by rw[affineSpan_simplex_eq_top];trivial);obtain⟨w,Y,rfl⟩:=eq_affineCombination_of_mem_affineSpan_of_fintype q6;have qr:∀ i,0<=w i:=fun i=>((s.affineCombination_mem_closedInterior_iff Y).mp hx i).1;rw[affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ Y (0:Sp n)];simp only[weightedVSubOfPoint_apply,vsub_eq_sub,sZ,vadd_eq_add,aZ]
   calc
     ‖∑ i:Fin (n+1),w i•s.points i‖
       <= ∑ i:Fin (n+1),‖w i•s.points i‖:=norm_sum_le _ _
     _ = ∑ i:Fin (n+1),w i*((n:I)*s.inradius):=by
           refine sCg rfl fun i _=>?_
           rw[nSmul,aON (qr i),B i,nSmul,abs_neg,aOP (mPs h hr),facetNormal_norm s e i,m1]
     _ = (∑ i:Fin (n+1),w i)*((n:I)*s.inradius):=(sum_mul _ _ _).symm
     _ = (n:I)*s.inradius:=by rw[Y,oM]
lemma neqPt {n:ℕ} [NeZero n]
 (s:Affine.Simplex I (Sp n) n) (e:¬ s.Equilateral) (d:s.incenter=0) :
 ∃ i:Fin (n+1),(n:I)*s.inradius<‖s.points i‖:=by
 by_contra B;push Not at B;have G:0<s.inradius:=s.inradius_pos;have g:(0:I)<n:=Nat.cast_pos.mpr (NeZero.pos n);have J:∀ i:Fin (n+1),s.height i<=((n:I)+1)*s.inradius:=by intro i;rw[htEq s d i];have Q:-⟪fN s i,s.points i⟫<=‖s.points i‖:=(by have:=aRI (fN s i) (s.points i);rw[facetNormal_norm s d i,oM] at this;linarith[(abs_le.mp this).1]);linarith[B i]
 have w:∀ i:Fin (n+1),(((n:I)+1)*s.inradius)⁻¹<=(s.height i)⁻¹:=fun i =>
  inv_anti₀ (s.height_pos i) (J i)
 have z:∑ i:Fin (n+1),(s.height i)⁻¹ =∑ _:Fin (n+1),(((n:I)+1)*s.inradius)⁻¹:=by
  rw[sInvHt s,sum_const,card_univ,card_fin,nsmul_eq_mul]
  push_cast;field_simp[(by positivity:(n:I)+1≠0),G.ne']
 have A:∀ i:Fin (n+1),(s.height i)⁻¹=(((n:I)+1)*s.inradius)⁻¹:=(by intro i;exact((Finset.sum_eq_sum_iff_of_le (fun j _=>w j)).mp z.symm i (fMU i)).symm);have h:∀ i:Fin (n+1),s.points i=-((n:I)*s.inradius)•fN s i:=(by intro i;have S:s.height i=((n:I)+1)*s.inradius:=inv_injective (A i);rw[htEq s d i] at S;have F:⟪fN s i,s.points i⟫=-((n:I)*s.inradius):=(by linarith);have H:=B i;have T:‖s.points i+((n:I)*s.inradius)•fN s i‖^2<=0:=(by rw[nA2,nSmul,aOP (mPs g G),facetNormal_norm s d i,m1,iSR,iComm (fN s i) (s.points i),F];nlinarith[nNN (s.points i)]);have U:s.points i+((n:I)*s.inradius)•fN s i=0 :=norm_eq_zero.mp (le_antisymm (by nlinarith[nNN (s.points i+((n:I)*s.inradius)•fN s i)]) (nNN _));rw[neg_smul];exact eq_neg_of_add_eq_zero_left U);have l:∀ i j:Fin (n+1),i≠j->⟪fN s i,fN s j⟫=-((n:I)⁻¹):=(by intro i j M;have O:=pmFOI s d M.symm;rw[h j,iSR] at O;have e:(n:I)*s.inradius≠0:=(mPs g G).ne';field_simp[g.ne',G.ne'] at O ⊢;nlinarith);apply e;rw[Affine.Simplex.Equilateral];refine⟨sqrt (2*(n:I)*((n:I)+1))*s.inradius,fun a b N=>?_⟩
 have K:dist (s.points a) (s.points b)^2 =(sqrt (2*(n:I)*((n:I)+1))*s.inradius)^2:=(by rw[dist_eq_norm,h a,h b,<-smul_sub,nSmul,abs_neg,aOP (mPs g G),mul_pow,nS2,facetNormal_norm s d a,facetNormal_norm s d b,l a b N,mul_pow (sqrt _),sq_sqrt (by positivity)];field_simp[g.ne'];ring);nlinarith[dist_nonneg (x:=s.points a) (y:=s.points b),mNN (sqrt_nonneg (2*(n:I)*((n:I)+1))) G.le]
lemma neqFC {n:ℕ} [NeZero n] (g:2<=n)
 (s:Affine.Simplex I (Sp n) n) (e:¬ s.Equilateral) (d:s.incenter=0) :
 ∃ F:Finset (SO n),cB (0:Sp n) ((n:I)*s.inradius) ⊆⋃ A∈F,(soToLI A) '' s.closedInterior:=by
 obtain⟨J,G⟩:=neqPt s e d;let v:=s.points J;have X:0<s.inradius:=s.inradius_pos;have l:0<‖v‖:=lt_trans (mPs (Nat.cast_pos.mpr (NeZero.pos n)) X) G
 have N:cB (0:Sp n) ((n:I)*s.inradius) ⊆⋃ A:SO n,(soToLI A) '' interior s.closedInterior:=by
  intro x Y;rw[mCB,d0R] at Y;let t:I:=‖x‖/‖v‖;have Q:0<=t:=div_nonneg (nNN x) l.le;have S:t<1:=(div_lt_one l).mpr (lLe Y G);let z:Sp n:=t•v
  have B:z∈interior s.closedInterior:=by
   rw[mem_interior_iff_mem_nhds,Metric.mem_nhds_iff];refine⟨(1-t)*s.inradius,mPs (sP S) X,fun w hw=>?_⟩
   rw[mCIff s d];intro i;have T:‖w-z‖<(1-t)*s.inradius:=(by simpa [mBl,dist_eq_norm] using hw);have Z:⟪fN s i,v⟫<=s.inradius:=(by have H:v∈s.closedInterior:=s.point_mem_closedInterior J;exact(mCIff s d v).mp H i);have q0:⟪fN s i,w-z⟫<=‖w-z‖:=(by have:=real_inner_le_norm (fN s i) (w-z);rwa[facetNormal_norm s d i,oM] at this);have O:⟪fN s i,w⟫=⟪fN s i,w-z⟫+t*⟪fN s i,v⟫:=(by rw[<-iSR,<-iAR,sub_add_cancel]);nlinarith
  by_cases M:x=0
  . refine mem_iUnion.mpr ⟨1,?_⟩
    have U:z=0:=(by simp[z,t,M]);exact ⟨z,B,by rw[soToLI_one,U,M]⟩
  . have h:0<‖x‖:=nP M;have j:‖z‖=‖x‖:=(by rw[nSmul,aON Q,div_mul_cancel₀ _ l.ne']);obtain⟨A,hA⟩:=so_transitive g (x:=(‖z‖⁻¹)•z) (y:=(‖x‖⁻¹)•x)
     (by rw[nSmul,aOP (iP (j ▸ h)),iMC (j ▸ h).ne'])
     (by rw[nSmul,aOP (iP h),iMC h.ne'])
    refine mem_iUnion.mpr ⟨A,z,B,?_⟩
    have:=cA (‖x‖•·) hA;rw[<-map_smul,sSm,j,mIC h.ne',one_smul,sSm,mIC h.ne',one_smul] at this;exact this
 have K:∀ A:SO n,IsOpen ((soToLI A) '' interior s.closedInterior):=fun A =>
  (soToLI A).toHomeomorph.isOpenMap _ isOpen_interior
 obtain⟨F,hF⟩:=(isCompact_closedBall (0:Sp n) ((n:I)*s.inradius)).elim_finite_subcover
  (fun A:SO n=>(soToLI A) '' interior s.closedInterior) K N
 refine⟨F,subset_trans hF ?_⟩
 exact iUnion₂_mono fun A _=>Set.image_mono interior_subset
lemma eqCSO {n:ℕ} [NeZero n] (G:2<=n)
 (e d:Affine.Simplex I (Sp n) n)
 (z:e.Equilateral) (B:d.Equilateral)
 (l:e.incenter=0) (w:d.incenter=0)
 (F:e.inradius=d.inradius) :
 ∃ A:SO n,(soToLI A) '' e.closedInterior=d.closedInterior:=by
 have q1:(0:I)<n:=Nat.cast_pos.mpr (NeZero.pos n);have J:=(eqPr e z l).1;have Q:=(eqPr d B w).1;let H:=fN e;let K:=fN d;have X:∀ u:Fin (n+1)->Sp n,RegT u->∑ i:Fin (n+1),u i=0:=by intro u hu;have qx:‖∑ i:Fin (n+1),u i‖^2=0:=(by rw[<-iSelf,sum_inner];simp_rw[inner_sum];have qn:∀ i:Fin (n+1),∑ j:Fin (n+1),⟪u i,u j⟫=0:=(by intro i;rw[<-aSE _ _ (fMU i),iSelf,hu.1 i];have qc:∑ j∈uE i,⟪u i,u j⟫=-1:=(by have q6:∑ j∈uE i,⟪u i,u j⟫ =∑ _∈uE i,-((n:I)⁻¹) :=sCg rfl fun j hj=>(by have:=hu.2 i j (nME hj).symm;simpa [Nat.cast_add,Nat.cast_one,add_sub_cancel_right] using this);rw[q6,sum_const,card_erase_of_mem (fMU i),card_univ,card_fin,Nat.add_sub_cancel,nsmul_eq_mul,mul_neg,mIC q1.ne']);rw[qc];ring);simp[qn]);exact norm_eq_zero.mp (sq_eq_zero_iff.mp qx)
 have qp:∀ u:Fin (n+1)->Sp n,RegT u -> LinearIndependent I (fun k:Fin n=>u k.castSucc):=by
  intro u hu;rw[Fintype.linearIndependent_iff];intro g hg k;have h1:⟪∑ j:Fin n,g j•u j.castSucc,u k.castSucc-u (Fin.last n)⟫=0:=(by rw[hg,i0L]);rw[sum_inner] at h1
  have qd:∀ j:Fin n,⟪g j•u j.castSucc,u k.castSucc-u (Fin.last n)⟫ = if j=k then g k*(1+(n:I)⁻¹) else 0:=by
   intro j;rw[iSL1,iSuR];have q3:⟪u j.castSucc,u (Fin.last n)⟫=-((n:I)⁻¹):=by have:=hu.2 j.castSucc (Fin.last n) (Fin.castSucc_ne_last j);simpa [Nat.cast_add,Nat.cast_one,add_sub_cancel_right] using this
   by_cases qm:j=k;{subst qm;rw[if_pos rfl,iSelf,hu.1,q3];simp};{rw[if_neg qm];have q7:j.castSucc≠k.castSucc:=fun h=>qm (Fin.castSucc_injective n h);have qq:=hu.2 j.castSucc k.castSucc q7;simp only[Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at qq;rw[qq,q3];ring}
  simp_rw[qd] at h1;simp only[sum_ite_eq',fMU,↓reduceIte] at h1;exact(mul_eq_zero.mp h1).resolve_right (by positivity)
 let S:Module.Basis (Fin n) I (Sp n) :=
  basisOfLinearIndependentOfCardEqFinrank (qp H J)
   (by rw[card_fin,fES])
 let q4:Module.Basis (Fin n) I (Sp n) :=
  basisOfLinearIndependentOfCardEqFinrank (qp K Q)
   (by rw[card_fin,fES])
 let Y:Sp n ≃ₗ[I] Sp n:=S.equiv q4 (Equiv.refl (Fin n));have T:∀ k:Fin n,Y (H k.castSucc)=K k.castSucc:=fun k=>by have qe:S k=H k.castSucc:=(by simp[S]);have qf:q4 k=K k.castSucc:=(by simp[q4]);rw[<-qe,<-qf];simp[Y]
 have q0:∀ x y:Sp n,⟪Y x,Y y⟫=⟪x,y⟫:=by
  intro x y;have hx:=(S.sum_repr x).symm;have hy:=(S.sum_repr y).symm
  conv_lhs=>rw[hx,hy]
  conv_rhs=>rw[hx,hy]
  simp only[map_sum,map_smul,sum_inner,inner_sum,iSL1,inner_smul_right,cTr];refine sCg rfl fun j _=>cA (_ * ·) (sCg rfl fun i _=>?_)
  congr 1;have q8:S i=H i.castSucc:=(by simp[S]);have q9:S j=H j.castSucc:=(by simp[S]);rw[q8,q9,T i,T j]
  by_cases qs:i=j;{subst qs;rw[iSelf,iSelf,J.1,Q.1]};{have q7:i.castSucc≠j.castSucc:=fun h=>qs (Fin.castSucc_injective n h);rw[J.2 _ _ q7,Q.2 _ _ q7]}
 let U:Sp n ≃ₗᵢ[I] Sp n:={
   toLinearEquiv:=Y
   norm_map':=fun x=>by have h:=q0 x x;rw[iSelf,iSelf] at h;nlinarith[nNN (Y x),nNN x]
 }
 have M:∀ i:Fin (n+1),U (H i)=K i:=by
  intro i;refine Fin.lastCases ?_ (fun k=>T k) i
  have h1:H (Fin.last n)=-(∑ k:Fin n,H k.castSucc):=(by have hs:=X H J;rw[Fin.sum_univ_castSucc] at hs;exact eq_neg_of_add_eq_zero_right hs);have h2:K (Fin.last n)=-(∑ k:Fin n,K k.castSucc):=(by have hs:=X K Q;rw[Fin.sum_univ_castSucc] at hs;exact eq_neg_of_add_eq_zero_right hs);rw[h1,h2,map_neg,map_sum];congr 1;exact sCg rfl fun k _=>T k
 have q2:∀ W:Sp n ≃ₗᵢ[I] Sp n,(∀ i,∃ j,W (H i)=K j)->(∀ j,∃ i,W (H i)=K j) -> W '' e.closedInterior=d.closedInterior:=by
  intro W qv qw;ext y;constructor;{rintro⟨x,hx,rfl⟩;rw[mCIff d w];intro j;obtain⟨i,hi⟩:=qw j;change ⟪K j,W x⟫<=d.inradius;rw[<-hi,W.inner_map_map,<-F];exact(mCIff e l x).mp hx i}
  . intro hy;refine⟨W.symm y,?_,W.apply_symm_apply y⟩
    rw[mCIff e l];intro i;obtain⟨j,hj⟩:=qv i;have:⟪H i,W.symm y⟫=⟪W (H i),y⟫:=(by simpa using (W.inner_map_map (H i) (W.symm y)).symm);rw[this,hj,F];exact(mCIff d w y).mp hy j
 rcases det_sq_eq_one_of_linearIsometryEquiv U with q5 | q5
 . refine⟨liToSO U q5,?_⟩
   rw[soToLI_liToSO];exact q2 U (fun i=>⟨i,M i⟩) (fun j=>⟨j,M j⟩)
 ·
  let O:Fin (n+1):=0;let N:Fin (n+1):=⟨1,by omega⟩;have qy:O≠N:=(by simp[O,N,Fin.ext_iff]);have hv:H O-H N≠0:=(by intro h0;have qg:H O=H N:=sub_eq_zero.mp h0;have qz:⟪H O,H N⟫=-(((n+1:ℕ)-1:I)⁻¹):=J.2 O N qy;rw[qg,iSelf,J.1 N] at qz;have z0:(0:I)<(((n+1:ℕ)-1:I)⁻¹):=(by simp[q1]);linarith);let R:Sp n ≃ₗᵢ[I] Sp n:=(I ∙ (H O-H N))ᗮ.reflection
  have qh:R (H O)=H N:=by
   have qi:H O+H N∈(I ∙ (H O-H N))ᗮ:=(by rw[mOSI,iSuL,iAR,iAR,iSelf,iSelf,J.1,J.1,iComm (H N)];ring);have h1:R (H O+H N)=H O+H N:=reflection_mem_subspace_eq_self qi;have h2:R (H O-H N)=-(H O-H N) :=reflection_mem_subspace_orthogonal_precomplement_eq_neg
    (mem_span_singleton_self _)
   have h3:R (H O+H N)+R (H O-H N)=R ((H O+H N)+(H O-H N)) :=(map_add R _ _).symm;rw[h1,h2] at h3;have h4:(H O+H N)+(H O-H N)=(2:I)•H O:=(by module);have h5:(H O+H N)+-(H O-H N)=(2:I)•H N:=(by module);rw[h4,h5,map_smul] at h3;exact smul_right_injective (Sp n) (by norm_num:(2:I)≠0) h3.symm
  have qr:R (H N)=H O:=by have:=cA R qh;simpa [R] using this.symm
  have Z:∀ i:Fin (n+1),i≠O->i≠N->R (H i)=H i:=by
   intro i qa qb;refine reflection_mem_subspace_eq_self ?_
   rw[mOSI,iSuL,J.2 O i qa.symm,J.2 N i qb.symm,sS]
  let W:Sp n ≃ₗᵢ[I] Sp n:=R.trans U;have qj:LinearMap.det W.toLinearEquiv.toLinearMap=1:=(by have qk:W.toLinearEquiv.toLinearMap =U.toLinearEquiv.toLinearMap.comp R.toLinearEquiv.toLinearMap:=rfl;rw[qk,LinearMap.det_comp,q5,det_reflection_orth_span hv];norm_num);refine⟨liToSO W qj,?_⟩
  rw[soToLI_liToSO];refine q2 W ?_ ?_
  . intro i
    by_cases qa:i=O;{subst qa;exact ⟨N,by change U (R (H O))=K N;rw[qh,M]⟩}
    . by_cases qb:i=N
      . subst qb;exact ⟨O,by change U (R (H N))=K O;rw[qr,M]⟩
      . exact ⟨i,by change U (R (H i))=K i;rw[Z i qa qb,M]⟩
  . intro j
    by_cases qt:j=O;{subst qt;exact ⟨N,by change U (R (H N))=K O;rw[qr,M]⟩}
    . by_cases qu:j=N
      . subst qu;exact ⟨O,by change U (R (H O))=K N;rw[qh,M]⟩
      . exact ⟨j,by change U (R (H j))=K j;rw[Z j qt qu,M]⟩
lemma cIEq1 (d e:Affine.Simplex I (Sp 1) 1)
 (g:d.incenter=0) (j:e.incenter=0) (l:d.inradius=e.inradius) :
 d.closedInterior=e.closedInterior:=by
 have n:∀ (s:Affine.Simplex I (Sp 1) 1),s.incenter=0 -> s.closedInterior={x:Sp 1 | |x 0|<=s.inradius}:=by
  intro s M;have w:∀ i:Fin 2,|fN s i 0|=1:=fun i=>(by have h:=facetNormal_norm s M i;have F:‖fN s i‖^2=(fN s i 0)^2:=(by rw[norm_sq_eq];simp[rNA]);rw[h,oP] at F;have : |fN s i 0|^2=1:=(by rw[sqA];exact F.symm);nlinarith[abN (fN s i 0)]);have H:fN s 0≠fN s 1:=(by intro K;have J:s.touchpoint ∅ 0=s.touchpoint ∅ 1 :=smul_right_injective (Sp 1) (inv_ne_zero s.inradius_pos.ne') K;exact absurd (s.touchpoint_empty_injective J) (by decide));have z:fN s 0 0≠fN s 1 0:=by intro h;apply H;ext k;fin_cases k;exact h
  have B:(fN s 0 0=1/\fN s 1 0=-1) \/ (fN s 0 0=-1/\fN s 1 0=1):=by
   rcases eq_or_eq_neg_of_abs_eq (w 0) with h0 | h0 <;>
    rcases eq_or_eq_neg_of_abs_eq (w 1) with A | A
   . exact absurd (h0.trans A.symm) z
   . exact Or.inl ⟨h0,A⟩
   . exact Or.inr ⟨h0,A⟩
   . exact absurd (h0.trans A.symm) z
  ext x;rw[mCIff s M,mem_ofPred_eq,abs_le];have G:(∀ i:Fin 2,⟪fN s i,x⟫<=s.inradius) ↔(fN s 0 0*x 0<=s.inradius/\fN s 1 0*x 0<=s.inradius):=(by simp only[Fin.forall_fin_two,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_one,star_trivial,mul_comm (x 0)]);rw[G]
  rcases B with⟨h0,A⟩ | ⟨h0,A⟩ <;> rw[h0,A] <;>
   exact ⟨fun⟨a,b⟩=>⟨by linarith,by linarith⟩,fun⟨a,b⟩=>⟨by linarith,by linarith⟩⟩
 rw[n d g,n e j,l]
theorem mSC
 (g:∀ (D:ℕ) [NeZero D],2<=D -> ∀ (V U:Fin (D+1)->Sp D) (t:I),RegT V->(∀ i,‖U i‖=1) -> volume (cC V t)<=volume (cC U t)) :
 ∀ (n:ℕ) [NeZero n] (μ:Measure (Sp n))
  (d e:Affine.Simplex I (Sp n) n),
  OMA.S_mo_211376.RotationInvariant μ->d.Equilateral ->
  d.incenter=0->e.incenter=0 ->
  d.inradius=e.inradius ->
  μ d.closedInterior<=μ e.closedInterior:=by
 intro n _ μ d e q8 q2 j h Q
 by_cases qg:n=1;{subst qg;rw[cIEq1 d e j h Q]}
 have T:2<=n:=by have:=NeZero.pos n;omega
 by_cases K:e.Equilateral;{obtain⟨A,hA⟩:=eqCSO T d e q2 K j h Q;have X:=q8 (soToLI A) (soToLI_det A);have M:MS e.closedInterior:=(isClosed_closedInterior e h).measurableSet;have Y:(soToLI A) ⁻¹' e.closedInterior=d.closedInterior:=(by rw[<-hA,Set.preimage_image_eq _ (soToLI A).injective]);have qf:μ d.closedInterior=μ e.closedInterior:=(by rw[<-Y,<-Measure.map_apply (soToLI A).continuous.measurable M,X]);exact qf.le}
 . by_cases q6:μ e.closedInterior=⊤
   . rw[q6];exact le_top
   ·
    obtain⟨F,hF⟩:=neqFC T e K h;let B:Set (Sp n):=cB (0:Sp n) ((n:I)*e.inradius)
    have q3:μ B<⊤:=by
     have h1:μ B<=∑ A∈F,μ ((soToLI A) '' e.closedInterior) :=lTr (mMn hF) (measure_biUnion_finset_le _ _)
     have h2:∀ A∈F,μ ((soToLI A) '' e.closedInterior)=μ e.closedInterior:=by
      intro A _;have X:=q8 (soToLI A) (soToLI_det A);have M:MS ((soToLI A) '' e.closedInterior) :=((soToLI A).toHomeomorph.isClosed_image.mpr (isClosed_closedInterior e h)).measurableSet;have Y:(soToLI A) ⁻¹' ((soToLI A) '' e.closedInterior)=e.closedInterior :=Set.preimage_image_eq _ (soToLI A).injective
      calc
        μ ((soToLI A) '' e.closedInterior)
          = Measure.map (soToLI A) μ ((soToLI A) '' e.closedInterior):=by rw[X]
        _ = μ ((soToLI A) ⁻¹' ((soToLI A) '' e.closedInterior)) :=Measure.map_apply (soToLI A).continuous.measurable M
        _ = μ e.closedInterior:=by rw[Y]
     have Z:∑ A∈F,μ ((soToLI A) '' e.closedInterior) =F.card*μ e.closedInterior:=(by rw[sCg rfl h2,sum_const,nsmul_eq_mul]);refine lLe (h1.trans_eq Z) ?_
     exact mul_lt_top (ENNReal.natCast_lt_top F.card) (lt_top_iff_ne_top.mpr q6)
    let ν:Measure (Sp n):=μ.restrict B;have:IsFiniteMeasure ν:=⟨by simp[ν,q3]⟩;have J:OMA.S_mo_211376.RotationInvariant ν:=(by intro U qc;have O:U ⁻¹' B=B:=(by ext z;simp[B,mCB]);ext s hs;rw[Measure.map_apply U.continuous.measurable hs,Measure.restrict_apply (U.continuous.measurable hs),Measure.restrict_apply hs,<-O,<-Set.preimage_inter,<- Measure.map_apply U.continuous.measurable (hs.inter mSCB),q8 U qc,O]);have S:d.closedInterior⊆B:=(by dsimp[B];rw[<-Q];exact(eqPr d q2 j).2.2);have G:MS d.closedInterior :=(isClosed_closedInterior d j).measurableSet;have N:MS e.closedInterior :=(isClosed_closedInterior e h).measurableSet;have q0:μ d.closedInterior=ν d.closedInterior:=(by rw[Measure.restrict_apply G,inter_eq_self_of_subset_left S]);have q1:ν e.closedInterior<=μ e.closedInterior :=Measure.restrict_le_self _;rw[q0];refine lTr ?_ q1
    rw[riML T ν J G,riML T ν J N];refine lintegral_mono fun x=>?_
    by_cases q7:x=0;{subst q7;have q4:(0:Sp n)∈d.closedInterior:=(by rw[<-j];exact d.interior_subset_closedInterior d.incenter_mem_interior);have q5:(0:Sp n)∈e.closedInterior:=(by rw[<-h];exact e.interior_subset_closedInterior e.incenter_mem_interior);simp only[↓reduceIte,inM q4,inM q5,le_refl]}
    . simp only[if_neg q7];refine ENNReal.div_le_div_right ?_ _
      have w:0<‖x‖:=nP q7;let t:I:=d.inradius/‖x‖
      have H:∀ (s:Affine.Simplex I (Sp n) n),s.incenter=0 -> s.inradius=d.inradius -> volume {y:Sp n | ‖y‖<1/\y≠0/\(‖x‖/‖y‖)•y∈s.closedInterior} =volume (cC (fN s) t):=by
       intro s qd qe
       have q9:{y:Sp n | ‖y‖<1/\y≠0/\(‖x‖/‖y‖)•y∈s.closedInterior} =cC (fN s) t \ {0}:=by
        ext y;simp only[mem_ofPred_eq,Set.mem_sdiff,cC];constructor
        . rintro⟨hy1,hy0,hymem⟩;refine⟨⟨hy1,fun i=>?_⟩,hy0⟩
          have hi:=(mCIff s qd _).mp hymem i;rw[iSR,qe] at hi;have l:0<‖y‖:=nP hy0;dsimp[t];have qa:=mML hi (dPs l w).le;have qh:‖y‖/‖x‖*(‖x‖/‖y‖*⟪fN s i,y⟫) =⟪fN s i,y⟫:=(by field_simp[w.ne',l.ne']);have qb:‖y‖/‖x‖*d.inradius=d.inradius/‖x‖*‖y‖:=(by ring);linarith
        . rintro⟨⟨hy1,hyi⟩,hy0⟩;refine⟨hy1,hy0,(mCIff s qd _).mpr fun i=>?_⟩
          rw[iSR,qe];have l:0<‖y‖:=nP hy0;have hi:=hyi i;dsimp[t] at hi;have qa:=mML hi (dPs w l).le;have qb:‖x‖/‖y‖*(d.inradius/‖x‖*‖y‖)=d.inradius:=(by field_simp[w.ne',l.ne']);linarith
       rw[q9,measure_sdiff_null (measure_singleton (0:Sp n))]
      rw[H d j rfl,H e h Q.symm];exact g n T (fN d) (fN e) t
       (eqPr d q2 j).1 (facetNormal_norm e h)
def bD (m:ℕ) (z:Fin (m+1)->I):ℝ≥0∞ := if 0<z 0 then ofReal (((z 0)^(m+1))⁻¹) else 0
lemma mBD (m:ℕ):Mb (bD m):=by unfold bD;refine Measurable.ite ?_ ?_ msC;{exact mSLt msC (measurable_pi_apply 0)};{exact(((measurable_pi_apply 0).pow_const (m+1)).inv).ennreal_ofReal}
def bM (m:ℕ):Measure (Fin (m+1)->I) :=volume.withDensity (bD m)
lemma bMApp {m:ℕ} {s:Set (Fin (m+1)->I)} (hs:MS s) :
 bM m s=∫⁻ z in s,bD m z :=
 withDensity_apply _ hs
lemma volume_hyperplane_zero (m:ℕ) (k:Fin (m+1)) (c:I) :
 volume {z:Fin (m+1)->I | z k=c}=0:=by
 have d:=volume_preserving_piFinSuccAbove (fun _:Fin (m+1)=>I) k;have e:{z:Fin (m+1)->I | z k=c} =(MeasurableEquiv.piFinSuccAbove (fun _:Fin (m+1)=>I) k) ⁻¹'
  ({c} ×ˢ (univ:Set (Fin m->I))):=by
  ext z;simp[MeasurableEquiv.piFinSuccAbove];rfl
 rw[e,d.measure_preimage ((measurableSet_singleton c).prod MeasurableSet.univ).nullMeasurableSet];rw[Measure.volume_eq_prod,Measure.prod_prod];simp
lemma bMHyp0 (m:ℕ) (k:Fin (m+1)) (c:I) :
 bM m {z:Fin (m+1)->I | z k=c}=0:=by
 rw[bMApp (measurableSet_eq_fun (measurable_pi_apply k) msC)];exact setLIntegral_measure_zero _ _ (volume_hyperplane_zero m k c)
lemma bMSplit {m:ℕ} (S:Set (Fin (m+1)->I)) (k:Fin (m+1)) (c:I) :
 bM m (S∩{z | z k<=c})+bM m (S∩{z | c<=z k})<=bM m S:=by
 let H:Set (Fin (m+1)->I):={z | z k<c};have n:MS H:=mSLt (measurable_pi_apply k) msC
 have w:bM m (S∩{z | z k<=c})<=bM m (S∩H):=by
  have g:S∩{z | z k<=c}⊆(S∩H)∪{z | z k=c}:=by
   rintro z ⟨d,e⟩;have h:z k<=c:=e
   rcases lt_or_eq_of_le h with j | l;{exact Or.inl ⟨d,j⟩};{exact Or.inr l}
  calc
    bM m (S∩{z | z k<=c})
      <= bM m ((S∩H)∪{z | z k=c}):=mMn g
    _ <=bM m (S∩H)+bM m {z | z k=c}:=measure_union_le _ _
    _ = bM m (S∩H):=by rw[bMHyp0,aZ]
 have A:bM m (S∩{z | c<=z k})<=bM m (S \ H) :=mMn fun z ⟨d,e⟩=>⟨d,show ¬ z k<c from not_lt.mpr e⟩
 calc
   bM m (S∩{z | z k<=c})+bM m (S∩{z | c<=z k})
     <= bM m (S∩H)+bM m (S \ H):=add_le_add w A
   _ = bM m S:=measure_inter_add_sdiff S n
structure PB (m:ℕ) where
 lo:Fin (m+1)->I
 hi:Fin (m+1)->I
 lLH:∀ i,lo i<hi i
 lzP:0<lo 0
namespace PB
def tS {m:ℕ} (B:PB m):Set (Fin (m+1)->I) :=univ.pi fun i=>Icc (B.lo i) (B.hi i)
def oS {m:ℕ} (B:PB m):Set (Fin (m+1)->I) :=univ.pi fun i=>Ioo (B.lo i) (B.hi i)
lemma measurableSet_toSet {m:ℕ} (B:PB m):MS B.tS :=MeasurableSet.univ_pi fun _=>mSIcc
lemma bMDiff {m:ℕ} (B:PB m) :
 bM m (B.tS \ B.oS)=0:=by
 have g:B.tS \ B.oS ⊆⋃ k:Fin (m+1),({z | z k=B.lo k}∪{z | z k=B.hi k}):=by
  intro z ⟨d,e⟩;simp only[tS,oS,mem_univ_pi,mem_Icc,mem_Ioo,not_forall] at d e
  rcases e with⟨k,n⟩;refine mem_iUnion.mpr ⟨k,?_⟩
  have j:=(d k).1;have l:=(d k).2;by_contra h;simp only[mem_union,mem_ofPred_eq,not_or] at h;exact n ⟨lLN j (Ne.symm h.1),lLN l h.2⟩
 refine mMN g ?_
 refine measure_iUnion_null fun k=>?_
 exact measure_union_null (bMHyp0 m k (B.lo k))
  (bMHyp0 m k (B.hi k))
def rI (m:ℕ) (a b:I):I := if m=0 then log (b/a)
 else ((a^m)⁻¹-(b^m)⁻¹)/m
lemma radInt_eq_integral {m:ℕ} {a b:I} (e:0<a) (d:a<=b) :
 rI m a b=∫ t in a..b,(t^(m+1))⁻¹:=by
 unfold rI;split_ifs with hm;{subst hm;simp only[zA,pow_one];rw[integral_inv_of_pos e (lLL e d)]}
 . have h:(0:I)<m:=Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm);let F:I->I:=fun t=>-((t^m)⁻¹ / m)
   have j:∀ t∈uIcc a b,HasDerivAt F ((t^(m+1))⁻¹) t:=by
    intro t z;rw[uIcc_of_le d] at z;have l:0<t:=lLL e z.1;have g:t≠0:=l.ne';have A:HasDerivAt (fun x:I=>x^m) ((m:I)*t^(m-1)) t :=hasDerivAt_pow m t;have B:HasDerivAt (fun x:I=>(x^m)⁻¹)
     (-((m:I)*t^(m-1))/(t^m)^2) t :=
     A.inv (pow_ne_zero m g)
    have G:HasDerivAt F (-(-((m:I)*t^(m-1))/(t^m)^2/m)) t :=(B.div_const (m:I)).neg
    convert G using 1
    have n:(t^m)^2=t^(m-1)*t^(m+1):=(by rw[<-pow_mul,<-pow_add];congr 1;omega);rw[n];field_simp[g,h.ne']
   have w:IntervalIntegrable (fun t:I=>(t^(m+1))⁻¹) volume a b:=by
    refine ContinuousOn.intervalIntegrable ?_
    rw[uIcc_of_le d];intro t z;exact((continuousAt_id.pow (m+1)).inv₀ (pow_ne_zero _ (lLL e z.1).ne')).continuousWithinAt
   rw[intervalIntegral.integral_eq_sub_of_hasDerivAt j w];simp only[F];ring
lemma rIP {m:ℕ} {a b:I} (d:0<a) (e:a<b):0<rI m a b:=by
 unfold rI;split_ifs with hm;{exact Real.log_pos (by rwa[one_lt_div d])}
 . have g:0<m:=Nat.pos_of_ne_zero hm;refine dPs ?_ (Nat.cast_pos.mpr g)
   rw[sub_pos];exact inv_strictAnti₀ (pow_pos d m) (pow_lt_pow_left₀ e d.le hm)
def tV {m:ℕ} (B:PB m):I :=∏ i:Fin m,(B.hi i.succ-B.lo i.succ)
lemma tVP {m:ℕ} (B:PB m):0<B.tV :=Finset.prod_pos fun i _=>sP (B.lLH i.succ)
lemma bMSet {m:ℕ} (B:PB m) :
 bM m B.tS=ofReal (rI m (B.lo 0) (B.hi 0)*B.tV):=by
 rw[bMApp B.measurableSet_toSet];have l:=volume_preserving_piFinSuccAbove (fun _:Fin (m+1)=>I) 0;let e:=MeasurableEquiv.piFinSuccAbove (fun _:Fin (m+1)=>I) 0;let s0:Set I:=Icc (B.lo 0) (B.hi 0);let w:Set (Fin m->I):=univ.pi fun i=>Icc (B.lo i.succ) (B.hi i.succ);have A:B.tS=e ⁻¹' (s0 ×ˢ w):=(by ext z;simp only[tS,s0,w,e,mem_univ_pi,mem_preimage,mem_prod,MeasurableEquiv.piFinSuccAbove_apply,Fin.insertNthEquiv_symm_apply];constructor;{intro h;exact ⟨h 0,fun i=>h i.succ⟩};{rintro⟨h0,H⟩ i;refine Fin.cases h0 (fun j=>H j) i});rw[A]
 let g:I × (Fin m->I)->ℝ≥0∞:=fun p =>
  if 0<p.1 then ofReal (((p.1)^(m+1))⁻¹) else 0
 have n:∀ z,bD m z=g (e z):=fun _=>rfl;simp_rw[n];rw[l.setLIntegral_comp_preimage_emb e.measurableEmbedding g (s0 ×ˢ w)];rw[Measure.volume_eq_prod,setLIntegral_prod_symm]
 . have d:∀ y∈w,∫⁻ t in s0,g (t,y)=ofReal (rI m (B.lo 0) (B.hi 0)):=by
    intro y _;have H:∀ t∈s0,g (t,y)=ofReal ((t^(m+1))⁻¹) := fun t G=>if_pos (lLL B.lzP G.1);rw[setLIntegral_congr_fun mSIcc H];rw[radInt_eq_integral B.lzP (B.lLH 0).le];rw[intervalIntegral.integral_of_le (B.lLH 0).le];rw[<-ofReal_integral_eq_lintegral_ofReal]
    . congr 1;exact MeasureTheory.integral_Icc_eq_integral_Ioc (μ:=(volume:Measure I))
       (f:=fun t:I=>(t^(m+1))⁻¹)
    . refine ContinuousOn.integrableOn_Icc ?_
      intro t G;exact((continuousAt_id.pow (m+1)).inv₀ (pow_ne_zero _ (lLL B.lzP G.1).ne')).continuousWithinAt
    . refine ae_restrict_of_forall_mem mSIcc fun t G=>?_
      positivity [lLL B.lzP G.1]
   rw[setLIntegral_congr_fun (MeasurableSet.univ_pi fun _=>mSIcc) d];rw[setLIntegral_const];have F:volume w=ofReal B.tV:=(by simp only[w,tV];rw[show (volume:Measure (Fin m->I))=Measure.pi (fun _=>volume) from rfl,Measure.pi_pi];simp_rw[volume_Icc];rw[ENNReal.ofReal_prod_of_nonneg (fun i _=>sNN (B.lLH i.succ).le)]);rw[F,<-ofReal_mul (rIP B.lzP (B.lLH 0)).le]
 . refine Measurable.aemeasurable ?_
   refine Measurable.ite (mSLt msC measurable_fst) ?_ msC
   exact(((measurable_fst.pow_const (m+1)).inv).ennreal_ofReal)
def comb {m:ℕ} (X Y:PB m) {t:I} (ht0:0<t) (ht1:t<1):PB m where
 lo i:=(1-t)*X.lo i+t*Y.lo i
 hi i:=(1-t)*X.hi i+t*Y.hi i
 lLH i:=by have d:(1-t)*X.lo i<(1-t)*X.hi i :=mul_lt_mul_of_pos_left (X.lLH i) (sP ht1);have e:t*Y.lo i<t*Y.hi i :=mul_lt_mul_of_pos_left (Y.lLH i) ht0;linarith
 lzP:=by have d:0<(1-t)*X.lo 0:=mPs (sP ht1) X.lzP;have e:0<t*Y.lo 0:=mPs ht0 Y.lzP;linarith
lemma comb_toSet_subset {m:ℕ} (X Y:PB m) {t:I} (d:0<t) (e:t<1) :
 (comb X Y d e).tS⊆(1-t)•X.tS+t•Y.tS:=by
 intro z w;simp only[comb,tS,mem_univ_pi,mem_Icc] at w;have j:∀ i,∃ x∈Icc (X.lo i) (X.hi i),∃ y∈Icc (Y.lo i) (Y.hi i),(1-t)*x+t*y=z i:=by intro i;have l:=(w i).1;have F:=(w i).2;let g:=(1-t)*(X.hi i-X.lo i)+t*(Y.hi i-Y.lo i);have h:0<g:=(by have H:0<(1-t)*(X.hi i-X.lo i) :=mPs (sP e) (sP (X.lLH i));have J:0<t*(Y.hi i-Y.lo i) :=mPs d (sP (Y.lLH i));linarith);let α:=(z i-((1-t)*X.lo i+t*Y.lo i))/g;have A:0<=α:=div_nonneg (sNN l) h.le;have B:α<=1:=(by rw[div_le_one h];dsimp[g];linarith);refine⟨X.lo i+α*(X.hi i-X.lo i),?_,Y.lo i+α*(Y.hi i-Y.lo i),?_,?_⟩;{exact ⟨by nlinarith[X.lLH i],by nlinarith[X.lLH i]⟩};{exact ⟨by nlinarith[Y.lLH i],by nlinarith[Y.lLH i]⟩};{have n:α*g=z i-((1-t)*X.lo i+t*Y.lo i) :=div_mul_cancel₀ _ h.ne';dsimp[g] at n;linarith}
 choose x G y hy hxy using j;refine⟨(1-t)•x,⟨x,fun i _=>G i,rfl⟩,t•y,⟨y,fun i _=>hy i,rfl⟩,?_⟩
 ext i;exact hxy i
lemma prod_comb_rpow_ge {m:ℕ} (j:0<m) {u v:Fin m->I}
 (d:∀ i,0<u i) (e:∀ i,0<v i) {t:I} (g:0<t) (h:t<1) :
 (1-t)*(∏ i,u i)^(1/(m:I))+t*(∏ i,v i)^(1/(m:I)) <=(∏ i,((1-t)*u i+t*v i))^(1/(m:I)):=by
 let w:Fin m->I:=fun i=>(1-t)*u i+t*v i;have z:∀ i,0<w i:=fun i=>add_pos (mPs (sP h) (d i)) (mPs g (e i));have A:0<∏ i,w i:=Finset.prod_pos fun i _=>z i;have B:0<(∏ i,w i)^(1/(m:I)):=rpow_pos_of_pos A _;rw[<-div_le_one B];have n:(0:I)<m:=Nat.cast_pos.mpr j;have l:∑ _:Fin m,(1/(m:I))=1:=by simp[sum_const,n.ne']
 have F:(∏ i,u i)^(1/(m:I))/(∏ i,w i)^(1/(m:I)) <=∑ i:Fin m,(1/(m:I))*(u i/w i):=by
  rw[<-Real.div_rpow (Finset.prod_nonneg fun i _=>(d i).le) A.le,<- Finset.prod_div_distrib,<- Real.finsetProd_rpow Finset.univ (fun i=>u i/w i) (fun i _=>div_nonneg (d i).le (z i).le)];exact Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _=>1/(m:I))
   (fun i=>u i/w i) (fun _ _=>by positivity) l
   (fun i _=>div_nonneg (d i).le (z i).le)
 have G:(∏ i,v i)^(1/(m:I))/(∏ i,w i)^(1/(m:I)) <=∑ i:Fin m,(1/(m:I))*(v i/w i):=by
  rw[<-Real.div_rpow (Finset.prod_nonneg fun i _=>(e i).le) A.le,<- Finset.prod_div_distrib,<- Real.finsetProd_rpow Finset.univ (fun i=>v i/w i) (fun i _=>div_nonneg (e i).le (z i).le)];exact Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _=>1/(m:I))
   (fun i=>v i/w i) (fun _ _=>by positivity) l
   (fun i _=>div_nonneg (e i).le (z i).le)
 calc
   ((1-t)*(∏ i,u i)^(1/(m:I))+t*(∏ i,v i)^(1/(m:I))) / (∏ i,w i)^(1/(m:I))
     = (1-t)*((∏ i,u i)^(1/(m:I))/(∏ i,w i)^(1/(m:I))) +t*((∏ i,v i)^(1/(m:I))/(∏ i,w i)^(1/(m:I))):=by ring
   _ <=(1-t)*(∑ i:Fin m,(1/(m:I))*(u i/w i)) +t*(∑ i:Fin m,(1/(m:I))*(v i/w i)):=by gcongr
   _ = ∑ i:Fin m,(1/(m:I))*(((1-t)*u i+t*v i)/w i):=by
         rw[mul_sum,mul_sum,<-sum_add_distrib];refine sCg rfl fun i _=>?_
         ring
   _ = ∑ i:Fin m,(1/(m:I)):=by
         refine sCg rfl fun i _=>?_
         have:((1-t)*u i+t*v i)/w i=1:=div_self (z i).ne';rw[this,m1]
   _ = 1:=l
lemma pow_comb_le {m:ℕ} (n:0<m) {p q d e t:I}
 (w:0<p) (z:0<q) (g:0<d) (h:0<e) (l:0<t) (j:t<1) :
 ((1-t)*p+t*q)^(m+1) <=((1-t)*d^(1/(m:I))+t*e^(1/(m:I)))^m * ((1-t)*(p^(m+1)/d)+t*(q^(m+1)/e)):=by
 have K:(0:I)<m:=Nat.cast_pos.mpr n;let A:=d^(1/(m:I));let B:=e^(1/(m:I));have H:0<A:=rpow_pos_of_pos g _;have J:0<B:=rpow_pos_of_pos h _;have N:A^m=d:=(by dsimp[A];rw[<-rpow_natCast,<-rpow_mul g.le];simp[K.ne']);have O:B^m=e:=(by dsimp[B];rw[<-rpow_natCast,<-rpow_mul h.le];simp[K.ne']);let S:=(1-t)*A+t*B;have hS:0<S:=add_pos (mPs (sP j) H) (mPs l J);let F:=(1-t)*A/S;let G:=t*B/S;have T:0<=F:=(by positivity [sP j]);have U:0<=G:=(by positivity);have X:F+G=1:=(by dsimp[F,G,S];rw[<-add_div,div_self hS.ne']);have M:=(convexOn_pow (m+1)).2
  (show p/A∈Ici (0:I) from div_nonneg w.le H.le)
  (show q/B∈Ici (0:I) from div_nonneg z.le J.le) T U X
 simp only[sEM] at M;have Q:=mML M (pow_nonneg hS.le (m+1));have Y:S^(m+1)*(F*(p/A)+G*(q/B))^(m+1) =((1-t)*p+t*q)^(m+1):=(by rw[<-mul_pow];congr 1;dsimp[F,G];field_simp[hS.ne',H.ne',J.ne']);have Z:S^(m+1)*(F*(p/A)^(m+1)+G*(q/B)^(m+1)) =S^m*((1-t)*(p^(m+1)/d)+t*(q^(m+1)/e)):=(by rw[pow_succ,div_pow,div_pow];have h1:A^(m+1)=A*d:=(by rw[pow_succ',N]);have h2:B^(m+1)=B*e:=(by rw[pow_succ',O]);rw[h1,h2];dsimp[F,G];field_simp[hS.ne',H.ne',J.ne',g.ne',h.ne']);rw[Y,Z] at Q;exact Q
lemma bMComb {m:ℕ} (X Y:PB m) {t:I} (e:0<t) (d:t<1) :
 min (bM m X.tS) (bM m Y.tS) <=bM m (comb X Y e d).tS:=by
 rw[X.bMSet,Y.bMSet,(comb X Y e d).bMSet];have q1:min (ofReal (rI m (X.lo 0) (X.hi 0)*X.tV))
  (ofReal (rI m (Y.lo 0) (Y.hi 0)*Y.tV)) =
  ofReal (min (rI m (X.lo 0) (X.hi 0)*X.tV) (rI m (Y.lo 0) (Y.hi 0)*Y.tV)):=by
  rcases le_total (rI m (X.lo 0) (X.hi 0)*X.tV)
   (rI m (Y.lo 0) (Y.hi 0)*Y.tV) with h | h
  . rw[min_eq_left h,min_eq_left (oRL h)]
  . rw[min_eq_right h,min_eq_right (oRL h)]
 rw[q1];refine oRL ?_
 by_cases hm:m=0
 . subst hm;simp only[rI,↓reduceIte,tV,Finset.univ_eq_empty,Finset.prod_empty,m1,comb];let r:=min (X.hi 0/X.lo 0) (Y.hi 0/Y.lo 0);have z7:r*X.lo 0<=X.hi 0:=(le_div_iff₀ X.lzP).mp (min_le_left _ _);have z8:r*Y.lo 0<=Y.hi 0:=(le_div_iff₀ Y.lzP).mp (min_le_right _ _);have qg:0<r:=lt_min (dPs (lt_trans X.lzP (X.lLH 0)) X.lzP)
    (dPs (lt_trans Y.lzP (Y.lLH 0)) Y.lzP)
   have qh:0<(1-t)*X.lo 0+t*Y.lo 0 :=add_pos (mPs (sP d) X.lzP) (mPs e Y.lzP);have qi:r<=((1-t)*X.hi 0+t*Y.hi 0)/((1-t)*X.lo 0+t*Y.lo 0):=(by rw[le_div_iff₀ qh];nlinarith[sP d]);have z5:=Real.log_le_log qg qi
   have q9:min (log (X.hi 0/X.lo 0)) (log (Y.hi 0/Y.lo 0))=log r:=by
    dsimp[r]
    rcases le_total (X.hi 0/X.lo 0) (Y.hi 0/Y.lo 0) with h | h;{rw[min_eq_left h,min_eq_left (Real.log_le_log (dPs (lt_trans X.lzP (X.lLH 0)) X.lzP) h)]};{rw[min_eq_right h,min_eq_right (Real.log_le_log (dPs (lt_trans Y.lzP (Y.lLH 0)) Y.lzP) h)]}
   rwa[q9]
 . have q2:0<m:=Nat.pos_of_ne_zero hm;have g:(0:I)<m:=Nat.cast_pos.mpr q2;let N:=X.lo 0;let T:=X.hi 0;let O:=Y.lo 0;let U:=Y.hi 0;let IX:=rI m N T;let IY:=rI m O U;let LX:=X.tV;let LY:=Y.tV;let LZ:=(comb X Y e d).tV;let M:=min (IX*LX) (IY*LY);have A:0<N:=X.lzP;have B:0<O:=Y.lzP;have q6:0<T:=lt_trans A (X.lLH 0);have q7:0<U:=lt_trans B (Y.lLH 0);have z0:0<IX:=rIP A (X.lLH 0);have z1:0<IY:=rIP B (Y.lLH 0);have qp:0<LX:=X.tVP;have qq:0<LY:=Y.tVP;have z2:0<LZ:=(comb X Y e d).tVP;have hM:0<M:=lt_min (mPs z0 qp) (mPs z1 qq)
   have qj:((1-t)*LX^(1/(m:I))+t*LY^(1/(m:I)))^m<=LZ:=by
    have q5:LZ=∏ i:Fin m,((1-t)*(X.hi i.succ-X.lo i.succ)+t*(Y.hi i.succ-Y.lo i.succ)):=by dsimp[LZ,tV,comb];refine prod_congr rfl fun i _=>?_;ring
    rw[q5];have h1:=prod_comb_rpow_ge q2 (u:=fun i=>X.hi i.succ-X.lo i.succ)
     (v:=fun i=>Y.hi i.succ-Y.lo i.succ)
     (fun i=>sP (X.lLH i.succ)) (fun i=>sP (Y.lLH i.succ))
     e d
    have h2:=pow_le_pow_left₀ (by positivity [sP d]) h1 m;refine lTr h2 ?_
    rw[<-rpow_natCast,<-rpow_mul (Finset.prod_nonneg fun i _ =>
     by positivity [sP d,sP (X.lLH i.succ),sP (Y.lLH i.succ)])]
    simp[g.ne']
   let Q:I->I:=fun s=>(N^m)⁻¹-(m:I)*IX*s;let S:I->I:=fun s=>(O^m)⁻¹-(m:I)*IY*s;have Z:∀ s,Q s=(1-s)*(N^m)⁻¹+s*(T^m)⁻¹:=(by intro s;dsimp[Q,IX,rI];rw[if_neg hm];field_simp[g.ne'];ring);have q0:∀ s,S s=(1-s)*(O^m)⁻¹+s*(U^m)⁻¹:=(by intro s;dsimp[S,IY,rI];rw[if_neg hm];field_simp[g.ne'];ring);have F:∀ s∈Icc (0:I) 1,0<Q s:=(by intro s z;rw[Z];have h1:0<(N^m)⁻¹:=iP (pow_pos A m);have h2:0<(T^m)⁻¹:=iP (pow_pos q6 m);have h3:(T^m)⁻¹<=(N^m)⁻¹:=inv_anti₀ (pow_pos A m) (pow_le_pow_left₀ A.le (X.lLH 0).le m);nlinarith[z.1,z.2]);have H:∀ s∈Icc (0:I) 1,0<S s:=(by intro s z;rw[q0];have h1:0<(O^m)⁻¹:=iP (pow_pos B m);have h2:0<(U^m)⁻¹:=iP (pow_pos q7 m);have h3:(U^m)⁻¹<=(O^m)⁻¹:=inv_anti₀ (pow_pos B m) (pow_le_pow_left₀ B.le (Y.lLH 0).le m);nlinarith[z.1,z.2]);let j:I->I:=fun s=>(Q s)^(-(1/(m:I)));let l:I->I:=fun s=>(S s)^(-(1/(m:I)));let f:I->I:=fun s=>(1-t)*j s+t*l s;have n:∀ s∈Icc (0:I) 1,0<j s := fun s z=>rpow_pos_of_pos (F s z) _;have w:∀ s∈Icc (0:I) 1,0<l s := fun s z=>rpow_pos_of_pos (H s z) _;have q8:∀ s∈Icc (0:I) 1,0<f s := fun s z=>add_pos (mPs (sP d) (n s z)) (mPs e (w s z));have qa:j 0=N:=(by dsimp[j,Q];rw[m0,sZ,<-rpow_natCast,<-rpow_neg A.le,<- rpow_mul A.le];simp[g.ne']);have qb:j 1=T:=(by dsimp[j];rw[Z 1];simp only[sS,zM0,oM,zA];rw[<-rpow_natCast,<-rpow_neg q6.le,<-rpow_mul q6.le];simp[g.ne']);have qc:l 0=O:=(by dsimp[l,S];rw[m0,sZ,<-rpow_natCast,<-rpow_neg B.le,<- rpow_mul B.le];simp[g.ne']);have qd:l 1=U:=by dsimp[l];rw[q0 1];simp only[sS,zM0,oM,zA];rw[<-rpow_natCast,<-rpow_neg q7.le,<-rpow_mul q7.le];simp[g.ne']
   have q3:∀ s∈Icc (0:I) 1,HasDerivAt j (IX*(j s)^(m+1)) s:=by
    intro s z;have qr:HasDerivAt Q (-(m:I)*IX) s:=(by simpa [Q] using ((hasDerivAt_id s).const_mul ((m:I)*IX)).const_sub ((N^m)⁻¹));have qs:=qr.rpow_const (p:=-(1/(m:I))) (Or.inl (F s z).ne')
    convert qs using 1
    have qt:=F s z;dsimp[j];rw[<-rpow_natCast,<-rpow_mul qt.le];have qe:-(1/(m:I))*((m+1:ℕ):I)=-(1/(m:I))-1:=(by push_cast;field_simp[g.ne'];ring);rw[qe];field_simp[g.ne']
   have q4:∀ s∈Icc (0:I) 1,HasDerivAt l (IY*(l s)^(m+1)) s:=by
    intro s z;have qr:HasDerivAt S (-(m:I)*IY) s:=(by simpa [S] using ((hasDerivAt_id s).const_mul ((m:I)*IY)).const_sub ((O^m)⁻¹));have qs:=qr.rpow_const (p:=-(1/(m:I))) (Or.inl (H s z).ne')
    convert qs using 1
    have qt:=H s z;dsimp[l];rw[<-rpow_natCast,<-rpow_mul qt.le];have qe:-(1/(m:I))*((m+1:ℕ):I)=-(1/(m:I))-1:=(by push_cast;field_simp[g.ne'];ring);rw[qe];field_simp[g.ne']
   let G:I->I:=fun s=>-LZ*(((f s)^m)⁻¹ / (m:I))-M*s;have J:∀ s∈Icc (0:I) 1,HasDerivAt G
    (LZ*(((1-t)*(IX*(j s)^(m+1))+t*(IY*(l s)^(m+1))) / (f s)^(m+1))-M) s:=by
    intro s z;have qv:HasDerivAt f ((1-t)*(IX*(j s)^(m+1))+t*(IY*(l s)^(m+1))) s :=((q3 s z).const_mul (1-t)).add ((q4 s z).const_mul t);have qk:=q8 s z;have qm:=qv.pow m;have qn:=qm.inv (pow_ne_zero m qk.ne');have h1:=((qn.div_const (m:I)).const_mul (-LZ)).sub ((hasDerivAt_id s).const_mul M);refine h1.congr_deriv ?_
    have qu:((f s)^m)^2=(f s)^(m-1)*(f s)^(m+1):=(by rw[<-pow_mul,<-pow_add];congr 1;omega);simp only[Pi.pow_apply,m1];rw[qu];field_simp[qk.ne',g.ne']
   have K:∀ s∈Icc (0:I) 1,0<=LZ*(((1-t)*(IX*(j s)^(m+1))+t*(IY*(l s)^(m+1))) / (f s)^(m+1))-M:=by
    intro s z;rw[sub_nonneg];have qk:=q8 s z
    have h1:M*((1-t)*((j s)^(m+1)/LX)+t*((l s)^(m+1)/LY)) <=(1-t)*(IX*(j s)^(m+1))+t*(IY*(l s)^(m+1)):=by
     have z9:M/LX<=IX:=(div_le_iff₀ qp).mpr (min_le_left _ _);have w1:M/LY<=IY:=(div_le_iff₀ qq).mpr (min_le_right _ _);have qy:0<=(j s)^(m+1):=pow_nonneg (n s z).le _;have qz:0<=(l s)^(m+1):=pow_nonneg (w s z).le _;have ha:(1-t)*(M/LX*(j s)^(m+1))<=(1-t)*(IX*(j s)^(m+1)):=(by gcongr);have hb:t*(M/LY*(l s)^(m+1))<=t*(IY*(l s)^(m+1)):=by gcongr
     calc
       M*((1-t)*((j s)^(m+1)/LX)+t*((l s)^(m+1)/LY))
         = (1-t)*(M/LX*(j s)^(m+1))+t*(M/LY*(l s)^(m+1)):=by ring
       _ <=(1-t)*(IX*(j s)^(m+1))+t*(IY*(l s)^(m+1)):=add_le_add ha hb
    have h2:=pow_comb_le q2 (n s z) (w s z) qp qq e d;have h3:(f s)^(m+1) <=LZ*((1-t)*((j s)^(m+1)/LX)+t*((l s)^(m+1)/LY)) :=lTr h2 (mMR qj (by positivity [sP d,n s z,w s z]));rw[<-mul_div_assoc,le_div_iff₀ (pow_pos qk (m+1))]
    calc
      M*(f s)^(m+1)
        <= M*(LZ*((1-t)*((j s)^(m+1)/LX)+t*((l s)^(m+1)/LY))) :=mML h3 hM.le
      _ = LZ*(M*((1-t)*((j s)^(m+1)/LX)+t*((l s)^(m+1)/LY))):=by ring
      _ <=LZ*((1-t)*(IX*(j s)^(m+1))+t*(IY*(l s)^(m+1))) :=mML h1 z2.le
   have qf:MonotoneOn G (Icc 0 1):=by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
    . exact fun s z=>(J s z).continuousAt.continuousWithinAt
    . exact fun s z=>(J s (interior_subset z)).differentiableAt.differentiableWithinAt
    . intro s z;rw[(J s (interior_subset z)).deriv];exact K s (interior_subset z)
   have qw:=qf ⟨le_refl 0,zL1⟩ ⟨zL1,le_refl 1⟩ zL1;dsimp[G] at qw;have z3:f 0=(comb X Y e d).lo 0:=(by dsimp[f,comb];rw[qa,qc]);have z4:f 1=(comb X Y e d).hi 0:=(by dsimp[f,comb];rw[qb,qd]);rw[z3,z4] at qw;change M<=rI m ((comb X Y e d).lo 0) ((comb X Y e d).hi 0)*LZ;have qx:rI m ((comb X Y e d).lo 0) ((comb X Y e d).hi 0) =(((comb X Y e d).lo 0^m)⁻¹-((comb X Y e d).hi 0^m)⁻¹)/m:=(by unfold rI;rw[if_neg hm]);rw[qx];have z6:(((comb X Y e d).lo 0^m)⁻¹-((comb X Y e d).hi 0^m)⁻¹) / ↑m*LZ =-LZ*(((comb X Y e d).hi 0^m)⁻¹ / ↑m)-(-LZ*(((comb X Y e d).lo 0^m)⁻¹ / ↑m)):=(by ring);linarith
def uOf {m:ℕ} (L:List (PB m)):Set (Fin (m+1)->I) :=⋃ B∈L,B.tS
lemma measurableSet_unionOf {m:ℕ} (L:List (PB m)):MS (uOf L):=by
 induction L with
 | nil=>simp[uOf]
 | cons A rest ih =>
  have d:uOf (A :: rest)=A.tS∪uOf rest:=(by ext z;simp[uOf]);rw[d];exact A.measurableSet_toSet.union ih
abbrev PDO {m:ℕ} (L:List (PB m)):Prop :=L.Pairwise fun A B=>Disjoint A.oS B.oS
lemma exists_sep_coord {m:ℕ} {A B:PB m} (h:Disjoint A.oS B.oS) :
 ∃ k:Fin (m+1),A.hi k<=B.lo k\/B.hi k<=A.lo k:=by
 by_contra d;push Not at d;let z:Fin (m+1)->I:=fun k=>(max (A.lo k) (B.lo k)+min (A.hi k) (B.hi k))/2;have e:∀ k,max (A.lo k) (B.lo k)<min (A.hi k) (B.hi k):=fun k=>(by simp[(d k).1,(d k).2,A.lLH k,B.lLH k]);have g:z∈A.oS:=fun k _=>(by have:=e k;have l:A.lo k<=max (A.lo k) (B.lo k):=le_max_left _ _;have n:min (A.hi k) (B.hi k)<=A.hi k:=min_le_left _ _;exact ⟨by dsimp[z];linarith,by dsimp[z];linarith⟩);have j:z∈B.oS:=fun k _=>(by have:=e k;have l:B.lo k<=max (A.lo k) (B.lo k):=le_max_right _ _;have n:min (A.hi k) (B.hi k)<=B.hi k:=min_le_right _ _;exact ⟨by dsimp[z];linarith,by dsimp[z];linarith⟩);exact disjoint_left.mp h g j
lemma bMBiU0 {m:ℕ} (L:List (PB m))
 {f:PB m->Set (Fin (m+1)->I)} (d:∀ B∈L,bM m (f B)=0) :
 bM m (⋃ B∈L,f B)=0:=by
 induction L with
 | nil=>simp
 | cons A rest ih =>
  have e:(⋃ B∈A :: rest,f B)=f A∪⋃ B∈rest,f B:=(by ext z;simp);rw[e];exact measure_union_null (d A List.mem_cons_self)
   (ih fun B g=>d B (List.mem_cons_of_mem A g))
lemma bMUSum {m:ℕ} {L:List (PB m)} (d:PDO L) :
 bM m (uOf L)=(L.map fun B=>bM m B.tS).sum:=by
 induction L with
 | nil=>simp[uOf]
 | cons A rest ih =>
  rw[PDO,List.pairwise_cons] at d;have j:=ih d.2;have e:uOf (A :: rest)=A.tS∪uOf rest:=(by ext z;simp[uOf]);rw[e,List.map_cons,List.sum_cons,<-j]
  have g:bM m (A.tS∩uOf rest)=0:=by
   have l:A.tS∩uOf rest ⊆(A.tS \ A.oS)∪⋃ B∈rest,(B.tS \ B.oS):=by
    intro z ⟨F,w⟩
    by_cases n:z∈A.oS
    . right;simp only[uOf,mem_iUnion] at w
      rcases w with⟨B,H,G⟩;exact mem_iUnion₂.mpr ⟨B,H,G,disjoint_left.mp (d.1 B H) n⟩
    . exact Or.inl ⟨F,n⟩
   refine mMN l (measure_union_null A.bMDiff ?_)
   exact bMBiU0 rest fun B _=>B.bMDiff
  have h:=measure_union_add_inter A.tS (measurableSet_unionOf rest) (μ:=bM m);rw[g,aZ] at h;exact h
def cBL {m:ℕ} (B:PB m) (k:Fin (m+1)) (c:I):Option (PB m) := if h:B.lo k<c then
 some {
  lo:=B.lo
  hi:=update B.hi k (min (B.hi k) c)
  lLH:=fun i=>by by_cases hi:i=k;{subst hi;simp[B.lLH i,h]};{simp[hi,B.lLH i]}
  lzP:=B.lzP
 }
 else none
def cBG {m:ℕ} (B:PB m) (k:Fin (m+1)) (c:I):Option (PB m) := if h:c<B.hi k then
 some {
  lo:=update B.lo k (max (B.lo k) c)
  hi:=B.hi
  lLH:=fun i=>by by_cases hi:i=k;{subst hi;simp[B.lLH i,h]};{simp[hi,B.lLH i]}
  lzP:=by by_cases d:(0:Fin (m+1))=k;{subst d;simp[lLL B.lzP (le_max_left _ _)]};{simp[d,B.lzP]}
 }
 else none
def cL {m:ℕ} (L:List (PB m)) (k:Fin (m+1)) (c:I):List (PB m) :=L.filterMap fun B=>cBL B k c
def cG {m:ℕ} (L:List (PB m)) (k:Fin (m+1)) (c:I):List (PB m) :=L.filterMap fun B=>cBG B k c
lemma cBLOS {m:ℕ} {B d:PB m} {k:Fin (m+1)} {c:I}
 (h:cBL B k c=some d):d.oS⊆B.oS:=by
 unfold cBL at h;split_ifs at h with hlt;injection h with hEq;subst hEq;intro z g i _;have hi:=g i (mem_univ i)
 by_cases e:i=k;{subst e;simp only[update_self,mem_Ioo,lt_min_iff] at hi;exact ⟨hi.1,hi.2.1⟩};{simp only[update_of_ne e,mem_Ioo] at hi;exact hi}
lemma cBGOS {m:ℕ} {B d:PB m} {k:Fin (m+1)} {c:I}
 (h:cBG B k c=some d):d.oS⊆B.oS:=by
 unfold cBG at h;split_ifs at h with hlt;injection h with hEq;subst hEq;intro z g i _;have hi:=g i (mem_univ i)
 by_cases e:i=k;{subst e;simp only[update_self,mem_Ioo,max_lt_iff] at hi;exact ⟨hi.1.1,hi.2⟩};{simp only[update_of_ne e,mem_Ioo] at hi;exact hi}
lemma cBLTS {m:ℕ} {B d:PB m} {k:Fin (m+1)} {c:I}
 (h:cBL B k c=some d):d.tS⊆B.tS∩{z | z k<=c}:=by
 unfold cBL at h;split_ifs at h with hlt;injection h with hEq;subst hEq;intro z j;refine⟨fun i _=>?_,?_⟩
 . have hi:=j i (mem_univ i)
   by_cases e:i=k;{subst e;simp only[update_self,mem_Icc,le_min_iff] at hi;exact ⟨hi.1,hi.2.1⟩};{simp only[update_of_ne e,mem_Icc] at hi;exact hi}
 . have g:=j k (mem_univ k);simp only[update_self,mem_Icc,le_min_iff] at g;exact g.2.2
lemma cBGTS {m:ℕ} {B d:PB m} {k:Fin (m+1)} {c:I}
 (h:cBG B k c=some d):d.tS⊆B.tS∩{z | c<=z k}:=by
 unfold cBG at h;split_ifs at h with hlt;injection h with hEq;subst hEq;intro z j;refine⟨fun i _=>?_,?_⟩
 . have hi:=j i (mem_univ i)
   by_cases e:i=k;{subst e;simp only[update_self,mem_Icc,max_le_iff] at hi;exact ⟨hi.1.1,hi.2⟩};{simp only[update_of_ne e,mem_Icc] at hi;exact hi}
 . have g:=j k (mem_univ k);simp only[update_self,mem_Icc,max_le_iff] at g;exact g.1.2
lemma cLPw {m:ℕ} {L:List (PB m)} (d:PDO L)
 (k:Fin (m+1)) (c:I):PDO (cL L k c):=by
 induction L with
 | nil=>simp[cL,PDO]
 | cons A rest ih =>
  rw[PDO,List.pairwise_cons] at d;have e:=ih d.2;simp only[cL,List.filterMap_cons]
  cases hA:cBL A k c with
  | none=>exact e
  | some A' =>
   refine List.pairwise_cons.mpr ⟨?_,e⟩
   intro l g;rw[List.mem_filterMap] at g
   rcases g with⟨B,j,h⟩;exact(d.1 B j).mono (cBLOS hA) (cBLOS h)
lemma cGPw {m:ℕ} {L:List (PB m)} (d:PDO L)
 (k:Fin (m+1)) (c:I):PDO (cG L k c):=by
 induction L with
 | nil=>simp[cG,PDO]
 | cons A rest ih =>
  rw[PDO,List.pairwise_cons] at d;have e:=ih d.2;simp only[cG,List.filterMap_cons]
  cases hA:cBG A k c with
  | none=>exact e
  | some A' =>
   refine List.pairwise_cons.mpr ⟨?_,e⟩
   intro l g;rw[List.mem_filterMap] at g
   rcases g with⟨B,j,h⟩;exact(d.1 B j).mono (cBGOS hA) (cBGOS h)
lemma cLLe {m:ℕ} (L:List (PB m)) (k:Fin (m+1)) (c:I) :
 (cL L k c).length<=L.length:=List.length_filterMap_le _ _
lemma cGLe {m:ℕ} (L:List (PB m)) (k:Fin (m+1)) (c:I) :
 (cG L k c).length<=L.length:=List.length_filterMap_le _ _
lemma cLLt {m:ℕ} {L:List (PB m)} {k:Fin (m+1)} {c:I}
 {B:PB m} (d:B∈L) (e:c<=B.lo k):(cL L k c).length<L.length:=by
 induction L with
 | nil=>simp at d
 | cons A rest ih =>
  simp only[cL,List.filterMap_cons,List.length_cons]
  rcases List.mem_cons.mp d with rfl | g;{have:cBL B k c=none:=(by unfold cBL;rw[dif_neg (not_lt.mpr e)]);rw[this];exact Nat.lt_succ_of_le (List.length_filterMap_le _ _)}
  . cases cBL A k c with
    | none=>exact Nat.lt_succ_of_le (List.length_filterMap_le _ _)
    | some _=>exact Nat.succ_lt_succ (ih g)
lemma cGLt {m:ℕ} {L:List (PB m)} {k:Fin (m+1)} {c:I}
 {B:PB m} (d:B∈L) (e:B.hi k<=c):(cG L k c).length<L.length:=by
 induction L with
 | nil=>simp at d
 | cons A rest ih =>
  simp only[cG,List.filterMap_cons,List.length_cons]
  rcases List.mem_cons.mp d with rfl | g;{have:cBG B k c=none:=(by unfold cBG;rw[dif_neg (not_lt.mpr e)]);rw[this];exact Nat.lt_succ_of_le (List.length_filterMap_le _ _)}
  . cases cBG A k c with
    | none=>exact Nat.lt_succ_of_le (List.length_filterMap_le _ _)
    | some _=>exact Nat.succ_lt_succ (ih g)
lemma bMCBAdd {m:ℕ} (B:PB m) (k:Fin (m+1)) (c:I) :
 (cBL B k c).elim 0 (fun B'=>bM m B'.tS) +(cBG B k c).elim 0 (fun B'=>bM m B'.tS) =bM m B.tS:=by
 by_cases w:c<=B.lo k;{have z:cBL B k c=none:=(by unfold cBL;rw[dif_neg (not_lt.mpr w)]);have Y:c<B.hi k:=lLe w (B.lLH k);have A:cBG B k c=some B:=(by unfold cBG;rw[dif_pos Y];congr 1;cases B;simp only[PB.mk.injEq,and_true];ext i;by_cases n:i=k <;> simp[n,max_eq_left w]);rw[z,A];simp}
 . push Not at w
   by_cases T:B.hi k<=c;{have A:cBG B k c=none:=(by unfold cBG;rw[dif_neg (not_lt.mpr T)]);have z:cBL B k c=some B:=(by unfold cBL;rw[dif_pos w];congr 1;cases B;simp only[PB.mk.injEq,true_and];ext i;by_cases n:i=k <;> simp[n,min_eq_left T]);rw[z,A];simp}
   . push Not at T
     let d:PB m:={
       lo:=B.lo
       hi:=update B.hi k (min (B.hi k) c)
       lLH:=fun i=>by by_cases n:i=k <;> simp[n,B.lLH i,B.lLH k,w]
       lzP:=B.lzP
     }
     let e:PB m:={
       lo:=update B.lo k (max (B.lo k) c)
       hi:=B.hi
       lLH:=fun i=>by by_cases n:i=k <;> simp[n,B.lLH i,B.lLH k,T]
       lzP:=by by_cases Z:(0:Fin (m+1))=k;{subst Z;simp[lLL B.lzP (le_max_left _ _)]};{simp[Z,B.lzP]}
     }
     have z:cBL B k c=some d:=(by unfold cBL;rw[dif_pos w]);have A:cBG B k c=some e:=(by unfold cBG;rw[dif_pos T]);rw[z,A];simp only[Option.elim_some,bMSet];rw[<-ofReal_add (mNN (rIP d.lzP (d.lLH 0)).le d.tVP.le) (mNN (rIP e.lzP (e.lLH 0)).le e.tVP.le)];congr 1
     by_cases X:k=0
     . subst X;have J:d.lo 0=B.lo 0:=rfl;have g:d.hi 0=c:=(by simp[d,min_eq_right T.le]);have K:e.lo 0=c:=(by simp[e,max_eq_right w.le]);have l:e.hi 0=B.hi 0:=rfl;have M:d.tV=B.tV:=by unfold tV;refine prod_congr rfl fun i _=>?_;simp[d,Fin.succ_ne_zero]
       have N:e.tV=B.tV:=by unfold tV;refine prod_congr rfl fun i _=>?_;simp[e,Fin.succ_ne_zero]
       rw[J,g,K,l,M,N,<-add_mul];congr 1;unfold rI;split_ifs with hm;{rw[<-Real.log_mul (dPs (lt_trans B.lzP w) B.lzP).ne' (dPs (lt_trans (lt_trans B.lzP w) T) (lt_trans B.lzP w)).ne'];congr 1;field_simp[(lt_trans B.lzP w).ne']};{ring}
     . rcases Fin.exists_succ_eq.mpr X with⟨j,rfl⟩;have F:(0:Fin (m+1))≠j.succ:=(Fin.succ_ne_zero j).symm;have G:d.lo 0=B.lo 0:=rfl;have g:d.hi 0=B.hi 0:=(by simp[d,F]);have H:e.lo 0=B.lo 0:=(by simp[e,F]);have l:e.hi 0=B.hi 0:=rfl;rw[G,g,H,l,<-mul_add];congr 1;unfold tV
       have O:∏ i:Fin m,(d.hi i.succ-d.lo i.succ) =(c-B.lo j.succ)*∏ i∈uE j,(B.hi i.succ-B.lo i.succ):=by
        rw[<-mul_prod_erase Finset.univ _ (fMU j)];simp only[d,update_self,min_eq_right T.le];congr 1;refine prod_congr rfl fun i hi=>?_
        have U:i.succ≠j.succ:=fun h=>(nME hi) (Fin.succ_injective _ h);simp[U]
       have Q:∏ i:Fin m,(e.hi i.succ-e.lo i.succ) =(B.hi j.succ-c)*∏ i∈uE j,(B.hi i.succ-B.lo i.succ):=by
        rw[<-mul_prod_erase Finset.univ _ (fMU j)];simp only[e,update_self,max_eq_right w.le];congr 1;refine prod_congr rfl fun i hi=>?_
        have U:i.succ≠j.succ:=fun h=>(nME hi) (Fin.succ_injective _ h);simp[U]
       have S:∏ i:Fin m,(B.hi i.succ-B.lo i.succ) =(B.hi j.succ-B.lo j.succ)*∏ i∈uE j,(B.hi i.succ-B.lo i.succ) :=(mul_prod_erase Finset.univ _ (fMU j)).symm;rw[O,Q,S];ring
lemma bMCAdd {m:ℕ} {L:List (PB m)} (d:PDO L)
 (k:Fin (m+1)) (c:I) :
 bM m (uOf (cL L k c))+bM m (uOf (cG L k c)) =bM m (uOf L):=by
 rw[bMUSum (cLPw d k c),bMUSum (cGPw d k c),bMUSum d]
 induction L with
 | nil=>simp[cL,cG]
 | cons A rest ih =>
  rw[PDO,List.pairwise_cons] at d;have e:=ih d.2;simp only[cL,cG] at e ⊢;simp only[List.filterMap_cons,List.map_cons,List.sum_cons];have g:=bMCBAdd A k c
  cases h1:cBL A k c <;> cases h2:cBG A k c <;> simp only[h1,h2,Option.elim_none,Option.elim_some,zA,aZ,List.map_cons,List.sum_cons] at g ⊢
  . rw[<-g,zA];exact e
  . calc
      _ = bM m _+(((List.filterMap (fun B=>cBL B k c) rest).map _).sum +((List.filterMap (fun B=>cBG B k c) rest).map _).sum):=by ring
      _ = _:=by rw[e,g]
  . calc
      _ = bM m _+(((List.filterMap (fun B=>cBL B k c) rest).map _).sum +((List.filterMap (fun B=>cBG B k c) rest).map _).sum):=by ring
      _ = _:=by rw[e,g]
  . rename_i A₁ A₂
    calc
      (bM m A₁.tS+((List.filterMap (fun B=>cBL B k c) rest).map _).sum) +(bM m A₂.tS+((List.filterMap (fun B=>cBG B k c) rest).map _).sum)
        = (bM m A₁.tS+bM m A₂.tS) +(((List.filterMap (fun B=>cBL B k c) rest).map _).sum +((List.filterMap (fun B=>cBG B k c) rest).map _).sum):=by ring
      _ = bM m A.tS+(rest.map _).sum:=by rw[g,e]
lemma list_sum_ne_top {m:ℕ} (L:List (PB m)) :
 (L.map fun B=>bM m B.tS).sum≠⊤:=by
 induction L with
 | nil=>simp
 | cons A rest ih =>
  rw[List.map_cons,List.sum_cons,A.bMSet];exact ENNReal.add_ne_top.mpr ⟨ofReal_ne_top,ih⟩
lemma bMUFin {m:ℕ} {L:List (PB m)} (d:PDO L) :
 bM m (uOf L)≠⊤:=by
 rw[bMUSum d];exact list_sum_ne_top L
lemma bMUPos {m:ℕ} {L:List (PB m)} (e:PDO L)
 (d:L≠[]):0<bM m (uOf L):=by
 rw[bMUSum e]
 cases L with
 | nil=>exact absurd rfl d
 | cons A rest =>
  rw[List.map_cons,List.sum_cons,A.bMSet];exact lLL (ofReal_pos.mpr (mPs (rIP A.lzP (A.lLH 0)) A.tVP)) le_self_add
def cBLR {m:ℕ} (B:PB m) (k:Fin (m+1)) (c:I):I := if c<=B.lo k then 0
 else if B.hi k<=c then rI m (B.lo 0) (B.hi 0)*B.tV
 else if k=0 then rI m (B.lo 0) c*B.tV
 else rI m (B.lo 0) (B.hi 0)*((c-B.lo k)/(B.hi k-B.lo k)*B.tV)
lemma cBLMeq {m:ℕ} (B:PB m) (k:Fin (m+1)) (c:I) :
 ((cBL B k c).elim 0 (fun B'=>bM m B'.tS)).toReal=cBLR B k c:=by
 unfold cBLR
 by_cases A:c<=B.lo k;{rw[if_pos A];have:cBL B k c=none:=(by unfold cBL;rw[dif_neg (not_lt.mpr A)]);simp[this]}
 . rw[if_neg A];push Not at A
   by_cases G:B.hi k<=c;{rw[if_pos G];have:cBL B k c=some B:=(by unfold cBL;rw[dif_pos A];congr 1;cases B;simp only[PB.mk.injEq,true_and];ext i;by_cases F:i=k <;> simp[F,min_eq_left G]);rw[this,Option.elim_some,B.bMSet,tRoR (mNN (rIP B.lzP (B.lLH 0)).le B.tVP.le)]}
   . rw[if_neg G];push Not at G
     let d:PB m:={
       lo:=B.lo
       hi:=update B.hi k (min (B.hi k) c)
       lLH:=fun i=>by by_cases F:i=k <;> simp[F,B.lLH i,B.lLH k,A]
       lzP:=B.lzP
     }
     have l:cBL B k c=some d:=(by unfold cBL;rw[dif_pos A]);rw[l,Option.elim_some,d.bMSet,tRoR (mNN (rIP d.lzP (d.lLH 0)).le d.tVP.le)];split_ifs with hk0
     . subst hk0;have e:d.lo 0=B.lo 0:=rfl;have g:d.hi 0=c:=(by simp[d,min_eq_right G.le]);have n:d.tV=B.tV:=by unfold tV;refine prod_congr rfl fun i _=>?_;simp[d,Fin.succ_ne_zero]
       rw[e,g,n]
     . rcases Fin.exists_succ_eq.mpr hk0 with⟨j,rfl⟩;have w:(0:Fin (m+1))≠j.succ:=(Fin.succ_ne_zero j).symm;have e:d.lo 0=B.lo 0:=rfl;have g:d.hi 0=B.hi 0:=(by simp[d,w]);rw[e,g];congr 1;unfold tV;rw[<-mul_prod_erase Finset.univ (fun i:Fin m=>d.hi i.succ-d.lo i.succ) (fMU j),<- mul_prod_erase Finset.univ (fun i:Fin m=>B.hi i.succ-B.lo i.succ) (fMU j)];simp only[d,update_self,min_eq_right G.le]
       have z:∏ i∈uE j,(update B.hi j.succ c i.succ-B.lo i.succ) =∏ i∈uE j,(B.hi i.succ-B.lo i.succ):=by
        refine prod_congr rfl fun i hi=>?_
        have H:i.succ≠j.succ:=fun h=>(nME hi) (Fin.succ_injective _ h);simp[H]
       rw[z];have J:B.hi j.succ-B.lo j.succ≠0:=(sP (B.lLH j.succ)).ne';field_simp[J]
lemma cCBLR {m:ℕ} (B:PB m) (k:Fin (m+1)) :
 Ct (cBLR B k):=by
 let d:I->I:=fun c=>min (max c (B.lo k)) (B.hi k);have e:Ct d:=(ctI.max ctC).min ctC
 by_cases w:k=0
 . subst w
   have n:cBLR B 0 = fun c=>rI m (B.lo 0) (d c)*B.tV:=by
    ext c;unfold cBLR d;have j:=B.lLH 0
    by_cases h:c<=B.lo 0;{rw[if_pos h,max_eq_right h,min_eq_left j.le];unfold rI;split_ifs <;> simp[div_self B.lzP.ne']}
    . push Not at h;rw[if_neg (not_le.mpr h),max_eq_left h.le]
      by_cases l:B.hi 0<=c;{rw[if_pos l,min_eq_right l]};{rw[if_neg l,if_pos rfl,min_eq_left (not_le.mp l).le]}
   rw[n];refine Continuous.mul ?_ ctC
   unfold rI;split_ifs with hm
   . refine Continuous.log (e.div_const _) fun c=>?_
     have g:B.lo 0<=d c:=le_min (le_max_right _ _) (B.lLH 0).le;exact(dPs (lLL B.lzP g) B.lzP).ne'
   . refine(ctC.sub ((e.pow m).inv₀ fun c=>?_)).div_const _
     have g:B.lo 0<=d c:=le_min (le_max_right _ _) (B.lLH 0).le;exact pow_ne_zero m (lLL B.lzP g).ne'
 . have n:cBLR B k = fun c =>
    rI m (B.lo 0) (B.hi 0)*((d c-B.lo k)/(B.hi k-B.lo k)*B.tV):=by
    ext c;unfold cBLR d;have j:=B.lLH k
    by_cases h:c<=B.lo k;{rw[if_pos h,max_eq_right h,min_eq_left j.le];simp}
    . push Not at h;rw[if_neg (not_le.mpr h),max_eq_left h.le]
      by_cases l:B.hi k<=c;{rw[if_pos l,min_eq_right l,div_self (sP j).ne',oM]};{rw[if_neg l,if_neg w,min_eq_left (not_le.mp l).le]}
   rw[n];exact ctC.mul (((e.sub ctC).div_const _).mul ctC)
lemma cCLtR {m:ℕ} {L:List (PB m)} (d:PDO L)
 (k:Fin (m+1)):Ct (fun c=>(bM m (uOf (cL L k c))).toReal):=by
 have l:(fun c=>(bM m (uOf (cL L k c))).toReal) = fun c=>(L.map fun B=>cBLR B k c).sum:=by
  ext c;rw[bMUSum (cLPw d k c)]
  induction L with
  | nil=>simp[cL]
  | cons A rest ih =>
   rw[PDO,List.pairwise_cons] at d;have g:=ih d.2;simp only[cL] at g ⊢;simp only[List.filterMap_cons,List.map_cons,List.sum_cons];have e:((List.filterMap (fun B=>cBL B k c) rest).map fun B=>bM m B.tS).sum≠⊤ :=list_sum_ne_top _
   cases hA:cBL A k c with
   | none =>
    have w:cBLR A k c=0:=(by rw[<-cBLMeq,hA];simp);simp only[w,zA];exact g
   | some A' =>
    have n:cBLR A k c=(bM m A'.tS).toReal:=(by rw[<-cBLMeq,hA];simp);have j:bM m A'.tS≠⊤:=(by rw[A'.bMSet];exact ofReal_ne_top);rw[List.map_cons,List.sum_cons,toReal_add j e,<-n,g]
 rw[l];clear d l
 induction L with
 | nil=>simpa using ctC
 | cons A rest ih =>
  have h:Ct (fun c=>cBLR A k c+(rest.map fun B=>cBLR B k c).sum) :=Continuous.add (cCBLR A k) ih;simpa only[List.map_cons,List.sum_cons] using h
lemma foldr_min_le (d:List I) (x:I) (e:x∈d):d.foldr min 0<=x:=by
 induction d with
 | nil=>simp at e
 | cons y ys ih =>
  rcases List.mem_cons.mp e with rfl | g;{exact min_le_left _ _};{exact lTr (min_le_right _ _) (ih g)}
lemma le_foldr_max (d:List I) (x:I) (e:x∈d):x<=d.foldr max 0:=by
 induction d with
 | nil=>simp at e
 | cons y ys ih =>
  rcases List.mem_cons.mp e with rfl | g;{exact le_max_left _ _};{exact lTr (ih g) (le_max_right _ _)}
lemma cLEqS {m:ℕ} (L:List (PB m)) (k:Fin (m+1)) (b:I)
 (d:∀ B∈L,B.hi k<=b):cL L k b=L:=by
 induction L with
 | nil=>rfl
 | cons B rest ih =>
  simp only[cL,List.filterMap_cons];have h:B.hi k<=b:=d B List.mem_cons_self;have e:cBL B k b=some B:=(by unfold cBL;rw[dif_pos (lLL (B.lLH k) h)];congr 1;cases B;simp only[PB.mk.injEq,true_and];ext i;by_cases g:i=k <;> simp[g,min_eq_left h]);rw[e];exact cA (B :: ·) (ih fun C j=>d C (List.mem_cons_of_mem B j))
lemma bMCStep {m:ℕ} {t:I} (G:0<t) (n:t<1)
 {d j:List (PB m)} (g:PDO d) (e:PDO j)
 (w:d≠[]) (l:2<=j.length)
 (F:∀ L₁' L₂':List (PB m),L₁'.length+L₂'.length<d.length+j.length -> PDO L₁'->PDO L₂' -> min (bM m (uOf L₁')) (bM m (uOf L₂')) <=bM m ((1-t)•uOf L₁'+t•uOf L₂')) :
 min (bM m (uOf d)) (bM m (uOf j)) <=bM m ((1-t)•uOf d+t•uOf j):=by
 rcases j with _ | ⟨q3,_ | ⟨q5,qf⟩⟩;{simp at l};{simp at l}
 . have qw:Disjoint q3.oS q5.oS :=(List.pairwise_cons.mp e).1 q5 List.mem_cons_self
   rcases exists_sep_coord qw with⟨k,z4⟩;let L₂':=q3 :: q5 :: qf;have z1:∃ c:I,(cL L₂' k c).length<L₂'.length /\ (cG L₂' k c).length<L₂'.length:=by rcases z4 with h | h;{exact ⟨q3.hi k,cLLt (List.mem_cons_of_mem q3 List.mem_cons_self) h,cGLt List.mem_cons_self le_rfl⟩};{exact ⟨q5.hi k,cLLt List.mem_cons_self h,cGLt (List.mem_cons_of_mem q3 List.mem_cons_self) le_rfl⟩}
   rcases z1 with⟨c,w3,w4⟩;have Y:0<bM m (uOf L₂') :=bMUPos e (List.cons_ne_nil _ _);have M:bM m (uOf L₂')≠⊤:=bMUFin e;have Z:bM m (uOf d)≠⊤:=bMUFin g;let N:=(bM m (uOf L₂')).toReal;have H:0<N:=ENNReal.toReal_pos Y.ne' M;let α:=(bM m (uOf (cL L₂' k c))).toReal/N;have q0:=bMCAdd e k c;have qk:bM m (uOf (cL L₂' k c))<=bM m (uOf L₂'):=(by rw[<-q0];exact le_self_add);have q4:0<=α:=div_nonneg toReal_nonneg H.le;have q9:α<=1:=(div_le_one H).mpr (toReal_mono M qk);let J:=(bM m (uOf d)).toReal;have Q:0<=J:=toReal_nonneg;let f:=fun O=>(bM m (uOf (cL d k O))).toReal;have qa:Ct f:=cCLtR g k;let a:=(d.map fun B=>B.lo k).foldr min 0;let b:=(d.map fun B=>B.hi k).foldr max 0;have ha:f a=0:=(by have q6:cL d k a=[]:=(by rw[cL,List.filterMap_eq_nil_iff];intro B hB;have z6:a<=B.lo k:=foldr_min_le _ _ (List.mem_map_of_mem hB);unfold cBL;rw[dif_neg (not_lt.mpr z6)]);simp[f,q6,uOf]);have hb:f b=J:=by have qb:cL d k b=d :=cLEqS d k b fun B hB=>le_foldr_max _ _ (List.mem_map_of_mem hB);simp[f,qb,J]
   have z7:a<=b:=by
    cases hL₁:d with
    | nil=>exact absurd hL₁ w
    | cons A _ =>
     have qv:A∈d:=(by rw[hL₁];exact List.mem_cons_self);have w5:a<=A.lo k:=foldr_min_le _ _ (List.mem_map_of_mem qv);have w6:A.hi k<=b:=le_foldr_max _ _ (List.mem_map_of_mem qv);linarith[A.lLH k]
   have q7:α*J∈Icc (f a) (f b):=by rw[ha,hb];exact ⟨mNN q4 Q,by nlinarith⟩
   rcases intermediate_value_Icc z7 qa.continuousOn q7 with⟨O,_,z5⟩;have qm:(cL d k O).length+(cL L₂' k c).length<d.length+L₂'.length:=(by have:=cLLe d k O;omega);have qn:(cG d k O).length+(cG L₂' k c).length<d.length+L₂'.length:=(by have:=cGLe d k O;omega);have z2:=F (cL d k O) (cL L₂' k c) qm
    (cLPw g k O) (cLPw e k c)
   have z3:=F (cG d k O) (cG L₂' k c) qn
    (cGPw g k O) (cGPw e k c)
   let T:=(1-t)*O+t*c;let S:=(1-t)•uOf d+t•uOf L₂'
   have qp:(1-t)•uOf (cL d k O)+t•uOf (cL L₂' k c) ⊆S∩{z | z k<=T}:=by
    rintro z ⟨x,⟨x',U,rfl⟩,y,⟨y',X,rfl⟩,rfl⟩;simp only[uOf,mem_iUnion] at U X
    rcases U with⟨A',qg,U⟩;rcases X with⟨B',qh,X⟩;rw[cL,List.mem_filterMap] at qg qh
    rcases qg with⟨A,hA,qi⟩;rcases qh with⟨B,hB,qj⟩;have q1:=cBLTS qi U;have q2:=cBLTS qj X;refine⟨⟨(1-t)•x',⟨x',mem_iUnion₂.mpr ⟨A,hA,q1.1⟩,rfl⟩,t•y',⟨y',mem_iUnion₂.mpr ⟨B,hB,q2.1⟩,rfl⟩,rfl⟩,?_⟩
    change (1-t)*x' k+t*y' k<=(1-t)*O+t*c;have z8:x' k<=O:=q1.2;have z9:y' k<=c:=q2.2;nlinarith[sP n]
   have qq:(1-t)•uOf (cG d k O)+t•uOf (cG L₂' k c) ⊆S∩{z | T<=z k}:=by
    rintro z ⟨x,⟨x',U,rfl⟩,y,⟨y',X,rfl⟩,rfl⟩;simp only[uOf,mem_iUnion] at U X
    rcases U with⟨A',qg,U⟩;rcases X with⟨B',qh,X⟩;rw[cG,List.mem_filterMap] at qg qh
    rcases qg with⟨A,hA,qi⟩;rcases qh with⟨B,hB,qj⟩;have q1:=cBGTS qi U;have q2:=cBGTS qj X;refine⟨⟨(1-t)•x',⟨x',mem_iUnion₂.mpr ⟨A,hA,q1.1⟩,rfl⟩,t•y',⟨y',mem_iUnion₂.mpr ⟨B,hB,q2.1⟩,rfl⟩,rfl⟩,?_⟩
    change (1-t)*O+t*c<=(1-t)*x' k+t*y' k;have z8:O<=x' k:=q1.2;have z9:c<=y' k:=q2.2;nlinarith[sP n]
   have qc:=bMCAdd g k O;have qr:bM m (uOf (cL d k O))=ofReal (α*J):=(by rw[<-z5];exact(ofReal_toReal (bMUFin (cLPw g k O))).symm);have qs:bM m (uOf (cL L₂' k c))=ofReal (α*N):=(by have:α*N=(bM m (uOf (cL L₂' k c))).toReal:=div_mul_cancel₀ _ H.ne';rw[this];exact(ofReal_toReal (bMUFin (cLPw e k c))).symm);have qt:bM m (uOf (cG d k O))=ofReal ((1-α)*J):=(by have qx:=bMUFin (cLPw g k O);have qd:=bMUFin (cGPw g k O);have w1:(bM m (uOf (cL d k O))).toReal +(bM m (uOf (cG d k O))).toReal=J:=(by rw[<-toReal_add qx qd,qc]);have qy:(bM m (uOf (cG d k O))).toReal=(1-α)*J:=(by have:(bM m (uOf (cL d k O))).toReal=α*J:=z5;linarith);rw[<-qy];exact(ofReal_toReal qd).symm);have qu:bM m (uOf (cG L₂' k c))=ofReal ((1-α)*N):=by have qz:=bMUFin (cLPw e k c);have qe:=bMUFin (cGPw e k c);have w1:(bM m (uOf (cL L₂' k c))).toReal +(bM m (uOf (cG L₂' k c))).toReal=N:=(by rw[<-toReal_add qz qe,q0]);have w2:(bM m (uOf (cL L₂' k c))).toReal=α*N :=(div_mul_cancel₀ _ H.ne').symm;have z0:(bM m (uOf (cG L₂' k c))).toReal=(1-α)*N:=(by linarith);rw[<-z0];exact(ofReal_toReal qe).symm
   have K:∀ x y:I,min (ofReal x) (ofReal y)=ofReal (min x y):=by
    intro x y
    rcases le_total x y with h | h;{rw[min_eq_left h,min_eq_left (oRL h)]};{rw[min_eq_right h,min_eq_right (oRL h)]}
   have q8:min (bM m (uOf d)) (bM m (uOf L₂')) =min (bM m (uOf (cL d k O))) (bM m (uOf (cL L₂' k c))) +min (bM m (uOf (cG d k O))) (bM m (uOf (cG L₂' k c))):=by rw[qr,qs,qt,qu,K,K,<- ofReal_add (le_min (mNN q4 Q) (mNN q4 H.le)) (le_min (mNN (sNN q9) Q) (mNN (sNN q9) H.le)),<- mul_min_of_nonneg _ _ q4,<-mul_min_of_nonneg _ _ (sNN q9),<- add_mul,add_sub_cancel,oM,<-K,ofReal_toReal Z,ofReal_toReal M]
   calc
     min (bM m (uOf d)) (bM m (uOf L₂'))
       = min (bM m (uOf (cL d k O))) (bM m (uOf (cL L₂' k c))) +min (bM m (uOf (cG d k O))) (bM m (uOf (cG L₂' k c))):=q8
     _ <=bM m ((1-t)•uOf (cL d k O)+t•uOf (cL L₂' k c)) +bM m ((1-t)•uOf (cG d k O)+t•uOf (cG L₂' k c)) :=add_le_add z2 z3
     _ <=bM m (S∩{z | z k<=T})+bM m (S∩{z | T<=z k}) :=add_le_add (mMn qp) (mMn qq)
     _ <=bM m S:=bMSplit S k T
lemma bMUComb {m:ℕ} :
 ∀ (N:ℕ) (d e:List (PB m)) (t:I),0<t->t<1 -> d.length+e.length<=N -> PDO d->PDO e -> min (bM m (uOf d)) (bM m (uOf e)) <=bM m ((1-t)•uOf d+t•uOf e):=by
 intro N
 induction N with
 | zero =>
  intro d e t _ _ T _ _;have O:d=[]:=List.eq_nil_of_length_eq_zero (by omega);simp[O,uOf]
 | succ N ih =>
  intro d e t n w T H J
  by_cases O:d=[];{simp[O,uOf]}
  by_cases U:e=[];{simp[U,uOf]}
  by_cases Q:2<=e.length
  . exact bMCStep n w H J O Q fun j l X g h =>
     ih j l t n w (by omega) g h
  . by_cases S:2<=d.length
    . have F:=bMCStep (t:=1-t) (sP w) (sub_lt_self 1 n)
       J H U S fun l j X h g =>
        ih l j (1-t) (sP w) (sub_lt_self 1 n) (by omega) h g
      have G:(1-(1-t))•uOf e+(1-t)•uOf d =(1-t)•uOf d+t•uOf e:=(by rw[add_comm ((1-(1-t))•uOf e) ((1-t)•uOf d)];congr 2;ring);rw[min_comm,G] at F;exact F
    . have K:d.length=1:=by
       have:0<d.length:=List.length_pos_of_ne_nil O;omega
      have M:e.length=1:=by have:0<e.length:=List.length_pos_of_ne_nil U;omega
      rcases List.length_eq_one_iff.mp K with⟨A,rfl⟩
      rcases List.length_eq_one_iff.mp M with⟨B,rfl⟩;have Y:uOf [A]=A.tS:=(by ext z;simp[uOf]);have Z:uOf [B]=B.tS:=(by ext z;simp[uOf]);rw[Y,Z];exact lTr (bMComb A B n w)
       (mMn (comb_toSet_subset A B n w))
def dB {m:ℕ} (k:ℕ) (a:Fin (m+1)->ℤ) (ha0:0<a 0):PB m where
 lo i:=(a i:I)/(2:I)^k
 hi i:=((a i:I)+1)/(2:I)^k
 lLH i:=div_lt_div_of_pos_right (by linarith) (pow_pos two_pos k)
 lzP:=dPs (Int.cast_pos.mpr ha0) (pow_pos two_pos k)
lemma dBDisj {m:ℕ} (k:ℕ) {a b:Fin (m+1)->ℤ}
 (d:0<a 0) (e:0<b 0) (g:a≠b) :
 Disjoint (dB k a d).oS (dB k b e).oS:=by
 have j:∃ i,a i≠b i:=Function.ne_iff.mp g
 rcases j with⟨i,hi⟩;refine disjoint_left.mpr fun z F G=>?_
 have l:=F i (mem_univ i);have n:=G i (mem_univ i);simp only[dB,mem_Ioo] at l n;have h:(0:I)<(2:I)^k:=pow_pos two_pos k;have H:(a i:I)<z i*(2:I)^k:=(div_lt_iff₀ h).mp l.1;have J:z i*(2:I)^k<(a i:I)+1:=(lt_div_iff₀ h).mp l.2;have K:(b i:I)<z i*(2:I)^k:=(div_lt_iff₀ h).mp n.1;have M:z i*(2:I)^k<(b i:I)+1:=(lt_div_iff₀ h).mp n.2
 rcases lt_or_gt_of_ne hi with A | B;{have w:(a i:I)+1<=(b i:I):=(by exact_mod_cast Int.add_one_le_iff.mpr A);linarith};{have w:(b i:I)+1<=(a i:I):=(by exact_mod_cast Int.add_one_le_iff.mpr B);linarith}
lemma pwDy {m:ℕ} (k:ℕ) (g:List (Fin (m+1)->ℤ))
 (e:g.Nodup) (d:∀ a∈g,0<a 0) :
 PDO (g.pmap (fun a ha=>dB k a ha) d):=by
 induction g with
 | nil=>simp[PDO]
 | cons a rest ih =>
  rw[List.nodup_cons] at e;simp only[List.pmap_cons,PDO,List.pairwise_cons];refine⟨?_,ih e.2 (fun b j=>d b (List.mem_cons_of_mem a j))⟩
  intro B n;rw[List.mem_pmap] at n
  rcases n with⟨b,j,rfl⟩;have l:a≠b:=fun h=>e.1 (h ▸ j);exact dBDisj k (d a List.mem_cons_self)
   (d b (List.mem_cons_of_mem a j)) l
lemma exDyC {m:ℕ} {K:Set (Fin (m+1)->I)} (e:IsCompact K)
 {δ:I} (_hδ:0<δ) (d:∀ z∈K,δ<=z 0)
 (k:ℕ) (g:2/(2:I)^k<δ) :
 ∃ L:List (PB m),PDO L/\K⊆uOf L /\ ∀ z∈uOf L,∃ w∈K,∀ i,|z i-w i|<=1/(2:I)^k:=by
 classical
 have A:(0:I)<(2:I)^k:=pow_pos two_pos k;have T:Bornology.IsBounded K:=e.isBounded
 rcases T.subset_closedBall 0 with⟨R,q3⟩;let M:ℤ:=Int.ceil (max R 0*(2:I)^k)+1
 let n:Finset (Fin (m+1)->ℤ) :=
  Fintype.piFinset fun _=>Finset.Icc (-M) M
 let h:=n.filter fun a =>
  ∃ w∈K,∀ i,(a i:I)/(2:I)^k<=w i/\w i<=((a i:I)+1)/(2:I)^k
 have l:∀ a∈h.toList,0<a 0:=by
  intro a ha;have U:a∈h:=Finset.mem_toList.mp ha;rw[mem_filter] at U
  rcases U.2 with⟨w,G,F⟩;have Z:δ<=w 0:=d w G;have q0:=(F 0).2;have X:δ*(2:I)^k<=(a 0:I)+1:=(le_div_iff₀ A).mp (lTr Z q0);have h2:2<δ*(2:I)^k:=(div_lt_iff₀ A).mp g;have h3:(0:I)<(a 0:I):=(by linarith);exact Int.cast_pos.mp h3
 let L:List (PB m):=h.toList.pmap (fun a ha=>dB k a ha) l;refine⟨L,pwDy k h.toList (Finset.nodup_toList h) l,?_,?_⟩;{intro w G;let a:Fin (m+1)->ℤ:=fun i=>Int.floor (w i*(2:I)^k);have F:∀ i,(a i:I)/(2:I)^k<=w i/\w i<=((a i:I)+1)/(2:I)^k:=(by intro i;constructor;{rw[div_le_iff₀ A];exact Int.floor_le (w i*(2:I)^k)};{rw[le_div_iff₀ A];exact(Int.lt_floor_add_one (w i*(2:I)^k)).le});have H:a∈n:=(by rw[Fintype.mem_piFinset];intro i;rw[Finset.mem_Icc];have O:‖w‖<=R:=(by have:=q3 G;rwa[mCB,d0R] at this);have Y : |w i|<=max R 0:=(by have X:‖w i‖<=‖w‖:=norm_le_pi_norm w i;rw[rNA] at X;exact lTr X (lTr O (le_max_left R 0)));have N : |w i*(2:I)^k|<=max R 0*(2:I)^k:=(by rw[abM,aOP A];exact mMR Y A.le);have q1:max R 0*(2:I)^k<=(Int.ceil (max R 0*(2:I)^k):I) :=Int.le_ceil _;have Q:-(M:I)<=(a i:I):=(by have X:-(max R 0*(2:I)^k)<=w i*(2:I)^k:=(abs_le.mp N).1;have h2:w i*(2:I)^k<(a i:I)+1:=Int.lt_floor_add_one _;have hM:(M:I)=(Int.ceil (max R 0*(2:I)^k):I)+1:=(by dsimp[M];push_cast;ring);linarith);have S:(a i:I)<=(M:I):=(by have X:w i*(2:I)^k<=max R 0*(2:I)^k:=(abs_le.mp N).2;have h2:(a i:I)<=w i*(2:I)^k:=Int.floor_le _;have hM:(M:I)=(Int.ceil (max R 0*(2:I)^k):I)+1:=(by dsimp[M];push_cast;ring);linarith);exact ⟨by exact_mod_cast Q,by exact_mod_cast S⟩);have j:a∈h.toList :=Finset.mem_toList.mpr (mem_filter.mpr ⟨H,⟨w,G,F⟩⟩);refine mem_iUnion₂.mpr ⟨dB k a (l a j),?_,?_⟩;{exact List.mem_pmap.mpr ⟨a,j,rfl⟩};{intro i _;exact F i}}
 . intro z hz;simp only[uOf,mem_iUnion] at hz
   rcases hz with⟨B,q4,q5⟩
   rcases List.mem_pmap.mp q4 with⟨a,J,rfl⟩;have j:a∈h:=Finset.mem_toList.mp J
   rcases (mem_filter.mp j).2 with⟨w,G,F⟩;refine⟨w,G,fun i=>?_⟩
   have q2:=q5 i (mem_univ i);simp only[dB,mem_Icc] at q2;have Y:=F i;rw[abs_le];constructor <;> linarith[show ((a i:I)+1)/(2:I)^k-(a i:I)/(2:I)^k =1/(2:I)^k by ring]
theorem bMComp {m:ℕ} {X Y:Set (Fin (m+1)->I)}
 (l:IsCompact X) (A:IsCompact Y)
 (g:∀ z∈X,0<z 0) (h:∀ z∈Y,0<z 0)
 {t:I} (j:0<t) (e:t<1) :
 min (bM m X) (bM m Y)<=bM m ((1-t)•X+t•Y):=by
 by_cases qx:X=∅;{simp[qx]}
 by_cases qy:Y=∅;{simp[qy]}
 have qs:X.Nonempty:=Set.nonempty_iff_ne_empty.mpr qx;have qt:Y.Nonempty:=Set.nonempty_iff_ne_empty.mpr qy
 rcases l.exists_isMinOn qs (continuous_apply 0).continuousOn with⟨qi,qe,q6⟩
 rcases A.exists_isMinOn qt (continuous_apply 0).continuousOn with⟨qj,qf,q7⟩;let δ:=min (qi 0) (qj 0);have qc:0<δ:=lt_min (g qi qe) (h qj qf);have qg:∀ z∈X,δ<=z 0:=fun z hz=>lTr (min_le_left _ _) (q6 hz);have qh:∀ z∈Y,δ<=z 0:=fun z hz=>lTr (min_le_right _ _) (q7 hz)
 have q8:∃ F:ℕ,2/(2:I)^F<δ:=by
  rcases exists_pow_lt_of_lt_one (dPs qc two_pos) (show (1/2:I)<1 by norm_num) with⟨F,Q⟩;refine⟨F,?_⟩
  rw[one_div_pow] at Q;have h1:=(div_lt_div_iff₀ (pow_pos two_pos F) two_pos).mp Q;rw[div_lt_iff₀ (pow_pos two_pos F)];linarith
 rcases q8 with⟨F,Q⟩;let Z:Set (Fin (m+1)->I):=(1-t)•X+t•Y
 let G:ℕ->Set (Fin (m+1)->I) :=
  fun n=>{z | ∃ w∈Z,∀ i,|z i-w i|<=1/(2:I)^(F+n)}
 have H:IsCompact Z:=(l.smul (1-t)).add (A.smul t);have q0:IsClosed Z:=H.isClosed
 have q5:∀ n:ℕ,min (bM m X) (bM m Y)<=bM m (G n):=by
  intro n
  have qu:2/(2:I)^(F+n)<δ:=by
   refine lLe ?_ Q
   gcongr
   . norm_num
   . omega
  rcases exDyC l qc qg (F+n) qu with⟨q3,qq,qa,q1⟩
  rcases exDyC A qc qh (F+n) qu with⟨q4,qr,qb,q2⟩;have h1:=bMUComb (q3.length+q4.length) q3 q4 t j e le_rfl qq qr;have qk:min (bM m X) (bM m Y) <=min (bM m (uOf q3)) (bM m (uOf q4)) :=min_le_min (mMn qa) (mMn qb)
  have qm:(1-t)•uOf q3+t•uOf q4⊆G n:=by
   rintro z ⟨_,⟨u,hu,rfl⟩,_,⟨v,hv,rfl⟩,rfl⟩
   rcases q1 u hu with⟨x,hx,z4⟩
   rcases q2 v hv with⟨y,hy,z5⟩;refine⟨(1-t)•x+t•y,⟨(1-t)•x,⟨x,hx,rfl⟩,t•y,⟨y,hy,rfl⟩,rfl⟩,fun i=>?_⟩
   have qn:((1-t)•u+t•v) i-((1-t)•x+t•y) i =(1-t)*(u i-x i)+t*(v i-y i):=(by simp;ring);rw[qn];have qz:(1-t) * |u i-x i|<=(1-t)*(1/(2:I)^(F+n)) :=mML (z4 i) (sNN e.le);have z0:t * |v i-y i|<=t*(1/(2:I)^(F+n)) :=mML (z5 i) j.le
   calc
     |(1-t)*(u i-x i)+t*(v i-y i)|
       <= |(1-t)*(u i-x i)| + |t*(v i-y i)|:=abs_add_le _ _
     _ = (1-t) * |u i-x i|+t * |v i-y i|:=by rw[abM,abM,aOP (sP e),aOP j]
     _ <=(1-t)*(1/(2:I)^(F+n))+t*(1/(2:I)^(F+n)):=add_le_add qz z0
     _ = 1/(2:I)^(F+n):=by ring
  exact lTr qk (lTr h1 (mMn qm))
 have J:∀ n,IsClosed (G n):=by
  intro n
  have qn:G n=Z+cB 0 (1/(2:I)^(F+n)):=by
   ext z;constructor
   . rintro⟨w,hw,U⟩;refine⟨w,hw,z-w,?_,add_sub_cancel w z⟩
     rw[mCB,d0R,pi_norm_le_iff_of_nonneg (by positivity)];intro i;rw[rNA];exact U i
   . rintro⟨w,hw,d,hd,rfl⟩;refine⟨w,hw,fun i=>?_⟩
     change |(w+d) i-w i|<=1/(2:I)^(F+n);rw[Pi.add_apply,add_sub_cancel_left];rw[mCB,d0R,pi_norm_le_iff_of_nonneg (by positivity)] at hd;have:=hd i;rwa[rNA] at this
  rw[qn];exact(H.add (isCompact_closedBall (0:Fin (m+1)->I) _)).isClosed
 have M:Antitone G:=by
  intro a b w3 z ⟨w,hw,U⟩;refine⟨w,hw,fun i=>lTr (U i) ?_⟩
  gcongr;norm_num
 have K:⋂ n,G n=Z:=by
  ext z;constructor
  . intro hz;rw[mem_iInter] at hz
    have qv:∀ n,∃ w∈Z,dist z w<=1/(2:I)^(F+n):=by
     intro n
     rcases hz n with⟨w,hw,U⟩;refine⟨w,hw,?_⟩
     rw[dist_eq_norm,pi_norm_le_iff_of_nonneg (by positivity)];intro i;rw[rNA];exact U i
    choose w hw hdist using qv
    have O:Tendsto w atTop (𝓝 z):=by
     rw[Metric.tendsto_atTop];intro ε z2
     rcases exists_pow_lt_of_lt_one z2 (show (1/2:I)<1 by norm_num) with⟨N,hN⟩;refine⟨N,fun n hn=>?_⟩
     rw[dist_comm]
     calc
       dist z (w n)<=1/(2:I)^(F+n):=hdist n
       _ <=1/(2:I)^n:=by gcongr;norm_num;omega
       _ <=1/(2:I)^N:=by gcongr;norm_num
       _ = (1/2:I)^N:=by rw[one_div_pow]
       _ < ε:=hN
    exact q0.mem_of_tendsto O (evF hw)
  . intro hz;rw[mem_iInter];intro n;exact ⟨z,hz,fun i=>by simp⟩
 have S:bM m (G 0)≠⊤:=by
  rcases H.isBounded.subset_closedBall 0 with⟨R,z6⟩;let R':=max R 0+1/(2:I)^F+1;have z7:0<R':=(by positivity);have qw:0<δ/2:=half_pos qc
  let B:PB m:={
    lo:=update (fun _=>-R') 0 (δ/2)
    hi:=fun _=>max R' (δ/2+1)
    lLH:=fun i=>by by_cases q9:i=0;{subst q9;simp[lt_max_of_lt_right (by linarith:δ/2<δ/2+1)]};{simp only[update_of_ne q9];exact lLL (by linarith) (le_max_left _ _)}
    lzP:=by simp[qw]
  }
  have qp:G 0⊆B.tS:=by
   rintro z ⟨w,z3,U⟩ i _
   rcases z3 with⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩;have z8:δ<=((1-t)•x+t•y) 0:=(by change δ<=(1-t)*x 0+t*y 0;have z9:=qg x hx;have w1:=qh y hy;nlinarith[sP e]);have qd:‖(1-t)•x+t•y‖<=R:=(by have:=z6 ⟨(1-t)•x,⟨x,hx,rfl⟩,t•y,⟨y,hy,rfl⟩,rfl⟩;rwa[mCB,d0R] at this);have z1 : |((1-t)•x+t•y) i|<=max R 0:=by have h1:‖((1-t)•x+t•y) i‖<=‖(1-t)•x+t•y‖:=norm_le_pi_norm _ i;rw[rNA] at h1;exact lTr h1 (lTr qd (le_max_left R 0))
   have T : |z i|<=max R 0+1/(2:I)^F:=by
    have h1:=U i;simp only[aZ] at h1
    calc
      |z i| = |(z i-((1-t)•x+t•y) i)+((1-t)•x+t•y) i|:=by ring_nf
      _ <= |z i-((1-t)•x+t•y) i| + |((1-t)•x+t•y) i|:=abs_add_le _ _
      _ <=1/(2:I)^F+max R 0:=add_le_add h1 z1
      _ = max R 0+1/(2:I)^F:=add_comm _ _
   constructor
   . by_cases q9:i=0
     . subst q9;simp only[B,update_self];have h1:=U 0;simp only[aZ] at h1;have h2:-(1/(2:I)^F)<=z 0-((1-t)•x+t•y) 0:=(abs_le.mp h1).1;have h3:1/(2:I)^F<δ/2:=(by have w2:2/(2:I)^F=2*(1/(2:I)^F):=(by ring);linarith);linarith
     . simp only[B,update_of_ne q9];have:=(abs_le.mp T).1;dsimp[R'];linarith
   . simp only[B];have:=(abs_le.mp T).2;exact lTr (by dsimp[R'];linarith) (le_max_left _ _)
  refine ntL ?_ (mMn qp)
  rw[B.bMSet];exact ofReal_ne_top
 have O:Tendsto (fun n=>bM m (G n)) atTop (𝓝 (bM m (⋂ n,G n))) :=tendsto_measure_iInter_atTop (fun n=>(J n).measurableSet.nullMeasurableSet)
  M ⟨0,S⟩
 rw[K] at O;exact ge_of_tendsto O (evF q5)
end PB
def tC (D:ℕ):I:=(D:I)⁻¹
def tP (D:ℕ):I:=sqrt (((D:I)-1)/(2*(D:I)))
lemma tP_lt_inv_sqrt_two {D:ℕ} (d:2<=D):tP D<(sqrt 2)⁻¹:=by
 have e:(0:I)<D:=(by positivity);unfold tP;rw[<-Real.sqrt_inv]
 refine Real.sqrt_lt_sqrt (by
  have g:(2:I)<=D:=by exact_mod_cast d
  exact div_nonneg (by linarith) (by positivity)) ?_
 rw[inv_eq_one_div,div_lt_div_iff₀ (by positivity) two_pos];linarith
lemma tP_lt_one {D:ℕ} (d:2<=D):tP D<1:=by
 refine lt_trans (tP_lt_inv_sqrt_two d) ?_
 rw[inv_lt_one_iff₀];right
 calc (1:I)=sqrt 1:=by simp
   _ < sqrt 2:=Real.sqrt_lt_sqrt zL1 (by norm_num)
lemma tC_eq_tP_of_two:tC 2=tP 2:=by unfold tC tP;norm_num;rw[show (4:I)=2^2 by norm_num,sqrt_sq (by norm_num)];norm_num
lemma exLI1 {D:ℕ} {u v:Sp D} (d:‖u‖=1) (e:‖v‖=1) :
 ∃ R:Sp D ≃ₗᵢ[I] Sp D,R u=v:=by
 by_cases j:u=v;{exact ⟨LinearIsometryEquiv.refl I (Sp D),by simp[j]⟩}
 . let R:Sp D ≃ₗᵢ[I] Sp D:=(I ∙ (u-v))ᗮ.reflection;refine⟨R,?_⟩
   have g:u+v∈(I ∙ (u-v))ᗮ:=(by rw[mOSI,iSuL,iAR,iAR,iSelf,iSelf,d,e,iComm v u];ring);have l:R (u+v)=u+v:=reflection_mem_subspace_eq_self g;have n:R (u-v)=-(u-v) :=reflection_mem_subspace_orthogonal_precomplement_eq_neg
    (mem_span_singleton_self _)
   have h:R (u+v)+R (u-v)=R ((u+v)+(u-v)):=(map_add R _ _).symm;rw[l,n] at h;have w:(u+v)+(u-v)=(2:I)•u:=(by module);have z:(u+v)+-(u-v)=(2:I)•v:=(by module);rw[w,z,map_smul] at h;exact smul_right_injective (Sp D) (by norm_num:(2:I)≠0) h.symm
lemma regular_sum_eq_zero {D:ℕ} [NeZero D] {V:Fin (D+1)->Sp D}
 (d:RegT V):∑ i:Fin (D+1),V i=0:=by
 have e:(0:I)<D:=Nat.cast_pos.mpr (NeZero.pos D);have n:‖∑ i:Fin (D+1),V i‖^2=0:=(by rw[<-iSelf,sum_inner];simp_rw[inner_sum];have l:∀ i:Fin (D+1),∑ j:Fin (D+1),⟪V i,V j⟫=0:=(by intro i;rw[<-aSE _ _ (fMU i),iSelf,d.1 i];have h:∑ j∈uE i,⟪V i,V j⟫=-1:=(by have g:∑ j∈uE i,⟪V i,V j⟫ =∑ _∈uE i,-((D:I)⁻¹) :=sCg rfl fun j w=>(by have:=d.2 i j (nME w).symm;simpa [Nat.cast_add,Nat.cast_one,add_sub_cancel_right] using this);rw[g,sum_const,card_erase_of_mem (fMU i),card_univ,card_fin,Nat.add_sub_cancel,nsmul_eq_mul,mul_neg,mIC e.ne']);rw[h];ring);simp[l]);exact norm_eq_zero.mp (sq_eq_zero_iff.mp n)
lemma regular_parseval {D:ℕ} [NeZero D] {V:Fin (D+1)->Sp D}
 (d:RegT V) (x:Sp D) :
 ∑ i:Fin (D+1),⟪V i,x⟫^2=((D:I)+1)/(D:I)*‖x‖^2:=by
 have w:(0:I)<D:=Nat.cast_pos.mpr (NeZero.pos D);have B:∑ i:Fin (D+1),V i=0:=regular_sum_eq_zero d
 have J:LinearIndependent I (fun k:Fin D=>V k.castSucc):=by
  rw[Fintype.linearIndependent_iff];intro g S k;have M:⟪∑ j:Fin D,g j•V j.castSucc,V k.castSucc-V (Fin.last D)⟫=0:=(by rw[S,i0L]);rw[sum_inner] at M
  have F:∀ j:Fin D,⟪g j•V j.castSucc,V k.castSucc-V (Fin.last D)⟫ = if j=k then g k*(1+(D:I)⁻¹) else 0:=by
   intro j;rw[iSL1,iSuR];have e:⟪V j.castSucc,V (Fin.last D)⟫=-((D:I)⁻¹):=by have:=d.2 j.castSucc (Fin.last D) (Fin.castSucc_ne_last j);simpa [Nat.cast_add,Nat.cast_one,add_sub_cancel_right] using this
   by_cases H:j=k;{subst H;rw[if_pos rfl,iSelf,d.1,e];simp};{rw[if_neg H];have N:j.castSucc≠k.castSucc:=fun h=>H (Fin.castSucc_injective D h);have K:=d.2 j.castSucc k.castSucc N;simp only[Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at K;rw[K,e];ring}
  simp_rw[F] at M;simp only[sum_ite_eq',fMU,↓reduceIte] at M;exact(mul_eq_zero.mp M).resolve_right (by positivity)
 let b:Module.Basis (Fin D) I (Sp D) :=
  basisOfLinearIndependentOfCardEqFinrank J (by rw[card_fin,fES])
 have z:∑ i:Fin (D+1),⟪V i,x⟫•V i=(((D:I)+1)/(D:I))•x:=by
  have A:∀ k:Fin D,∑ i:Fin (D+1),⟪V i,V k.castSucc⟫•V i =(((D:I)+1)/(D:I))•V k.castSucc:=by
   intro k;rw[<-aSE _ _ (fMU k.castSucc),iSelf,d.1,oP,one_smul]
   have G:∑ i∈uE k.castSucc,⟪V i,V k.castSucc⟫•V i =-((D:I)⁻¹)•∑ i∈uE k.castSucc,V i:=by
    rw[smul_sum];refine sCg rfl fun i hi=>?_
    have:=d.2 i k.castSucc (nME hi);simp only[Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at this;rw[this]
   have l:∑ i∈uE k.castSucc,V i=-V k.castSucc:=(by have:=aSE Finset.univ V (fMU k.castSucc);rw[B] at this;exact eq_neg_of_add_eq_zero_right this);rw[G,l,smul_neg,neg_smul,neg_neg];rw[show ((D:I)+1)/(D:I)=1+(D:I)⁻¹ by field_simp[w.ne'],add_smul,one_smul]
  have Q:=(b.sum_repr x).symm
  conv_lhs=>rw[Q]
  conv_rhs=>rw[Q]
  simp_rw[inner_sum,iSR,Finset.sum_smul,mul_smul];rw[sum_comm,smul_sum];refine sCg rfl fun k _=>?_
  rw[<-smul_sum];have O:b k=V k.castSucc :=congrFun (coe_basisOfLinearIndependentOfCardEqFinrank J (by rw[card_fin,fES])) k;rw[O,A k,smul_comm]
 have n:=cA (fun y=>⟪y,x⟫) z;rw[sum_inner,iSL,iSelf] at n;simpa [iSL1,sq] using n
lemma cCCov0 {D:ℕ} [NeZero D] (g:2<=D)
 {V:Fin (D+1)->Sp D} (d:RegT V) {t:I} (e:t<=tC D) :
 volume (cC V t)=0:=by
 have J:(0:I)<D:=Nat.cast_pos.mpr (NeZero.pos D);have G:∑ i:Fin (D+1),V i=0:=regular_sum_eq_zero d
 have T:cC V t⊆⋃ i:Fin (D+1),(I ∙ V i:Set (Sp D)):=by
  intro x ⟨_,hx⟩
  by_cases Y:x=0;{subst Y;exact mem_iUnion.mpr ⟨0,Submodule.zero_mem _⟩}
  . have A:0<‖x‖:=nP Y;let y:Sp D:=‖x‖⁻¹•x;have l:‖y‖=1:=by rw[nSmul,aOP (iP A),iMC A.ne']
    have M:∀ i:Fin (D+1),⟪V i,y⟫<=(D:I)⁻¹:=fun i=>by
     rw[iSR];have hi:⟪V i,x⟫<=(D:I)⁻¹*‖x‖:=lTr (hx i) (mMR e A.le)
     calc ‖x‖⁻¹*⟪V i,x⟫<=‖x‖⁻¹*((D:I)⁻¹*‖x‖):=mML hi (iP A).le
       _ = (D:I)⁻¹:=by field_simp[A.ne']
    have N:∀ i:Fin (D+1),-1<=⟪V i,y⟫:=fun i=>by have h:=aRI (V i) y;rw[d.1 i,l,m1] at h;exact(abs_le.mp h).1
    have B:∀ i:Fin (D+1),0<=(1+⟪V i,y⟫)*((D:I)⁻¹-⟪V i,y⟫):=fun i =>
     mNN (by linarith[N i]) (by linarith[M i])
    have n:∑ i:Fin (D+1),(1+⟪V i,y⟫)*((D:I)⁻¹-⟪V i,y⟫)=0:=by
     have U:∀ i:Fin (D+1),(1+⟪V i,y⟫)*((D:I)⁻¹-⟪V i,y⟫) =(D:I)⁻¹+((D:I)⁻¹-1)*⟪V i,y⟫-⟪V i,y⟫^2:=fun i=>(by ring);simp_rw[U,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,card_fin,nsmul_eq_mul,<-mul_sum,<-sum_inner,G,i0L,m0,aZ,regular_parseval d y,l,oP,m1]
     push_cast;field_simp[J.ne'];ring
    have w:∀ i:Fin (D+1),⟪V i,y⟫=-1\/⟪V i,y⟫=(D:I)⁻¹:=fun i=>by
     have h0:=(Finset.sum_eq_zero_iff_of_nonneg (fun j _=>B j)).mp n i (fMU i)
     rcases mul_eq_zero.mp h0 with h1 | h2;{exact Or.inl (by linarith)};{exact Or.inr (by linarith)}
    have H:∃ i:Fin (D+1),⟪V i,y⟫=-1:=by
     by_contra K;push Not at K
     have F:∀ i:Fin (D+1),⟪V i,y⟫=(D:I)⁻¹:=fun i =>
      (w i).resolve_left (K i)
     have z:∑ i:Fin (D+1),⟪V i,y⟫=0:=(by rw[<-sum_inner,G,i0L]);simp_rw[F] at z;rw[sum_const,card_univ,card_fin,nsmul_eq_mul] at z;have q1:(0:I)<((D+1:ℕ):I)*(D:I)⁻¹:=(by positivity);linarith
    rcases H with⟨i,hi⟩;have q0:‖y+V i‖^2=0:=(by rw[nA2,l,d.1 i,iComm (V i) y,hi];ring);have O:y=-V i:=eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp q0));refine mem_iUnion.mpr ⟨i,?_⟩
    have Q:x=(-‖x‖)•V i:=(by have:=cA (‖x‖•·) O;dsimp[y] at this;rw[sSm,mIC A.ne',one_smul,smul_neg,<-neg_smul] at this;exact this);rw[Q];exact smul_mem _ _ (mem_span_singleton_self _)
 refine mMN T (measure_iUnion_null fun i=>?_)
 refine Measure.addHaar_submodule volume (I ∙ V i) ?_
 intro Z;have X:=cA (fun S:Submodule I (Sp D)=>finrank I S) Z;rw[finrank_top,fES] at X;have q2:finrank I (I ∙ V i)<=1:=(by have:=finrank_span_le_card (R:=I) ({V i}:Set (Sp D));simpa using this);omega
lemma cCCovLe {D:ℕ} [NeZero D] (d:2<=D)
 {V U:Fin (D+1)->Sp D} (e:RegT V) {t:I} (g:t<=tC D) :
 volume (cC V t)<=volume (cC U t):=by
 rw[cCCov0 d e g];exact bot_le
lemma mSCC {D N:ℕ} (U:Fin N->Sp D) (t:I) :
 MS (cC U t):=by
 have d:cC U t =ball (0:Sp D) 1∩⋂ i:Fin N,{x:Sp D | ⟪U i,x⟫<=t*‖x‖}:=(by ext x;simp[cC,mBl]);rw[d]
 exact measurableSet_ball.inter (MeasurableSet.iInter fun i =>
  mSL (ctC.inner ctI).measurable
   (ctC.mul continuous_norm).measurable)
lemma cCPakLe {D:ℕ} [NeZero D] (e:2<=D)
 {V U:Fin (D+1)->Sp D} (d:RegT V) (g:∀ i,‖U i‖=1)
 {t:I} (h:tP D<=t) :
 volume (cC V t)<=volume (cC U t):=by
 have N:(0:I)<D:=Nat.cast_pos.mpr (NeZero.pos D);let l:Sp D->Set (Sp D):=fun u=>{x:Sp D | ‖x‖<1/\t*‖x‖<⟪u,x⟫}
 have n:∀ u:Sp D,MS (l u):=fun u =>
  (mSLt continuous_norm.measurable msC).inter
   (mSLt (ctC.mul continuous_norm).measurable (ctC.inner ctI).measurable)
 have O:∀ W:Fin (D+1)->Sp D,ball (0:Sp D) 1 \ cC W t=⋃ i:Fin (D+1),l (W i):=by
  intro W;ext x;simp only[Set.mem_sdiff,mBl,d0R,cC,mem_ofPred_eq,not_and,not_forall,not_le,mem_iUnion,l];constructor
  . rintro⟨hx1,hnot⟩
    rcases hnot hx1 with⟨i,hi⟩;exact ⟨i,hx1,hi⟩
  . rintro⟨i,hx1,hi⟩;exact ⟨hx1,fun _=>⟨i,hi⟩⟩
 have J:∀ u v:Sp D,‖u‖=1->‖v‖=1->volume (l u)=volume (l v):=by intro u v hu hv;obtain⟨R,hR⟩:=exLI1 hu hv;have q0:R ⁻¹' l v=l u:=(by ext x;simp only[mem_preimage,l,mem_ofPred_eq,LinearIsometryEquiv.norm_map];rw[<-hR,R.inner_map_map]);rw[<-q0];exact R.measurePreserving.measure_preimage (n v).nullMeasurableSet
 have Q:Pairwise fun i j:Fin (D+1)=>Disjoint (l (V i)) (l (V j)):=by
  intro i j q7;refine disjoint_left.mpr fun x q8 q9=>?_
  have T:t*‖x‖<⟪V i,x⟫:=q8.2;have h2:t*‖x‖<⟪V j,x⟫:=q9.2;have q4:0<‖x‖:=(by by_contra h0;have q6:‖x‖=0:=le_antisymm (not_lt.mp h0) (nNN x);rw[norm_eq_zero.mp q6,inner_zero_right,norm_zero,m0] at T;exact lt_irrefl 0 T);have qa:2*t*‖x‖<⟪V i+V j,x⟫:=(by rw[iAL];linarith);have qb:⟪V i+V j,x⟫<=‖V i+V j‖*‖x‖:=real_inner_le_norm _ _;have X:‖V i+V j‖^2=(2*tP D)^2:=(by have qc:(2:I)<=D:=(by exact_mod_cast e);rw[nA2,d.1 i,d.1 j];have q1:=d.2 i j q7;simp only[Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at q1;rw[q1,mul_pow,tP,sq_sqrt (div_nonneg (by linarith) (by positivity))];field_simp[N.ne'];ring);have Y:‖V i+V j‖<=2*t:=(by have q5:0<=tP D:=sqrt_nonneg _;have Z:‖V i+V j‖=2*tP D:=(by nlinarith[nNN (V i+V j)]);linarith);nlinarith
 have w:volume (⋃ i:Fin (D+1),l (V i)) =∑ i:Fin (D+1),volume (l (V i)):=(by rw[measure_iUnion Q (fun i=>n (V i)),tsum_fintype]);have z:volume (⋃ i:Fin (D+1),l (U i)) <=∑ i:Fin (D+1),volume (l (U i)) :=measure_iUnion_fintype_le _ _;have K:∑ i:Fin (D+1),volume (l (V i)) =∑ i:Fin (D+1),volume (l (U i)) :=sCg rfl fun i _=>J (V i) (U i) (d.1 i) (g i);have A:volume (⋃ i:Fin (D+1),l (U i)) <=volume (⋃ i:Fin (D+1),l (V i)):=(by rw[w,K];exact z);have B:∀ W:Fin (D+1)->Sp D,volume (cC W t)+volume (⋃ i:Fin (D+1),l (W i)) =volume (ball (0:Sp D) 1):=(by intro W;rw[<-O W];have q2:cC W t⊆ball (0:Sp D) 1:=fun x hx=>(by simpa [mBl] using hx.1);have q3:=measure_inter_add_sdiff (μ:=volume) (ball (0:Sp D) 1) (mSCC W t);rwa[inter_eq_right.mpr q2] at q3);have F:volume (ball (0:Sp D) 1)≠⊤:=measure_ball_lt_top.ne;have T:=B V;have h2:=B U;have M:volume (⋃ i:Fin (D+1),l (V i))≠⊤ :=ntL F (T ▸ le_add_self);have S:volume (⋃ i:Fin (D+1),l (U i))≠⊤ :=ntL F (h2 ▸ le_add_self);have G:volume (cC V t)≠⊤:=ntL F (T ▸ le_self_add);have H:volume (cC U t)≠⊤:=ntL F (h2 ▸ le_self_add);rw[<-ENNReal.toReal_le_toReal G H];have qd:(volume (cC V t)).toReal+(volume (⋃ i,l (V i))).toReal =(volume (ball (0:Sp D) 1)).toReal:=(by rw[<-toReal_add G M,T]);have qe:(volume (cC U t)).toReal+(volume (⋃ i,l (U i))).toReal =(volume (ball (0:Sp D) 1)).toReal:=(by rw[<-toReal_add H S,h2]);have qf:(volume (⋃ i,l (U i))).toReal<=(volume (⋃ i,l (V i))).toReal :=toReal_mono M A;linarith
lemma vCon0S (m:ℕ) {t:I} (d:0<t) (e:t<1) :
 volume {y:Sp (m+1) | y 0=t*‖y‖}=0:=by
 have n:MeasurePreserving (WithLp.ofLp (p:=2) (V:=Fin (m+1)->I)) volume volume :=volume_preserving_ofLp (Fin (m+1));let B:=(MeasurableEquiv.piFinSuccAbove (fun _:Fin (m+1)=>I) 0) ∘
  (WithLp.ofLp (p:=2) (V:=Fin (m+1)->I))
 have F:MeasurePreserving B volume volume :=(volume_preserving_piFinSuccAbove (fun _:Fin (m+1)=>I) 0).comp n
 let S:Set (I × (Fin m->I)) :=
  {p | p.1=t*sqrt (p.1^2+∑ i:Fin m,(p.2 i)^2)}
 have w:{y:Sp (m+1) | y 0=t*‖y‖}=B ⁻¹' S:=by ext y;simp only[mem_ofPred_eq,mem_preimage,S,B,comp_apply];have l:‖y‖=sqrt ((y 0)^2+∑ i:Fin m,(y i.succ)^2):=(by rw[EuclideanSpace.norm_eq,Fin.sum_univ_succ];simp[rNA,sqA]);rw[l];rfl
 have g:MS S:=by
  refine measurableSet_eq_fun measurable_fst ?_
  refine msC.mul (Real.continuous_sqrt.measurable.comp ?_)
  exact(measurable_fst.pow_const 2).add
   (Finset.measurable_sum _ fun i _=>((measurable_pi_apply i).comp measurable_snd).pow_const 2)
 rw[w,F.measure_preimage g.nullMeasurableSet,Measure.volume_eq_prod,Measure.prod_apply_symm g]
 trans (∫⁻ _:Fin m->I,(0:ℝ≥0∞) ∂volume)
 . refine lintegral_congr fun z=>?_
   let c:=t/sqrt (1-t^2)*sqrt (∑ i:Fin m,(z i)^2);have h:(Prod.mk · z) ⁻¹' S⊆{c}:=(by intro a N;have A:a=t*sqrt (a^2+∑ i:Fin m,(z i)^2):=N;have G:0<=a:=(by rw[A];positivity);have M:a^2=t^2*(a^2+∑ i:Fin m,(z i)^2):=(by have K:=cA (·^2) A;rw[mul_pow,sq_sqrt (by positivity)] at K;exact K);have j:0<1-t^2:=(by nlinarith);have H:0<=c:=(by positivity);have J:a^2=c^2:=(by dsimp[c];rw[mul_pow,div_pow,sq_sqrt j.le,sq_sqrt (sum_nonneg fun i _=>sq_nonneg _)];field_simp[j.ne'];linarith);exact mem_singleton_iff.mpr (by nlinarith));exact mMN h (measure_singleton c)
 . simp
lemma vCon0 {D:ℕ} [NeZero D] {u:Sp D} (g:‖u‖=1)
 {t:I} (d:0<t) (e:t<1) :
 volume {x:Sp D | ⟪u,x⟫=t*‖x‖}=0:=by
 let l:Sp D:=single 0 1;have w:‖l‖=1:=(by simp[l]);have h:∀ y:Sp D,⟪l,y⟫=y 0:=fun y=>(by dsimp[l];rw[inner_single_left];simp);obtain⟨R,z⟩:=exLI1 w g;have n:{x:Sp D | ⟪u,x⟫=t*‖x‖}=R.symm ⁻¹' {y:Sp D | y 0=t*‖y‖}:=(by ext x;simp only[mem_ofPred_eq,mem_preimage,LinearIsometryEquiv.norm_map];rw[<-h (R.symm x),<-z];have:⟪R l,x⟫=⟪l,R.symm x⟫:=(by simpa using R.inner_map_map l (R.symm x));rw[this]);have j:MS {y:Sp D | y 0=t*‖y‖} :=measurableSet_eq_fun (proj (𝕜:=I) 0).continuous.measurable
  (ctC.mul continuous_norm).measurable
 rw[n,R.symm.measurePreserving.measure_preimage j.nullMeasurableSet];obtain⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (NeZero.ne D);exact vCon0S m d e
lemma cCCV {D:ℕ} [NeZero D] {t:I} (d:0<t) (e:t<1) :
 ContinuousOn (fun U:Fin (D+1)->Sp D=>(volume (cC U t)).toReal)
  {U | ∀ i,‖U i‖=1}:=by
 rw[Metric.continuousOn_iff];intro U hU ε q1
 have O:∀ (u:ℕ->Fin (D+1)->Sp D),(∀ n,∀ i,‖u n i‖=1)->Tendsto u atTop (𝓝 U) -> Tendsto (fun n=>(volume (cC (u n) t)).toReal) atTop (𝓝 (volume (cC U t)).toReal):=by
  intro u hu g;have z:∀ W:Fin (D+1)->Sp D,(volume (cC W t)).toReal=∫ x:Sp D,(cC W t).indicator (1:Sp D->I) x:=(by intro W;rw[integral_indicator_one (mSCC W t)];rfl);simp_rw[z];refine tendsto_integral_of_dominated_convergence
   (bound:=(ball (0:Sp D) 1).indicator (fun _=>(1:I))) ?_ ?_ ?_ ?_
  . intro n;exact(aSM.indicator (mSCC (u n) t))
  . exact(iII measurableSet_ball).mpr
     (iOC (mBLT (x:=(0:Sp D)) (r:=1)).ne)
  . intro n;refine evF fun x=>?_
    by_cases H:x∈cC (u n) t;{have Y:x∈ball (0:Sp D) 1:=(by simpa [mBl] using H.1);simp[H,Y]};{simp only[inN H,norm_zero];exact indicator_nonneg (fun _ _=>zL1) x}
  ·
   have K:volume (⋃ i:Fin (D+1),{x:Sp D | ⟪U i,x⟫=t*‖x‖})=0 :=measure_iUnion_null fun i=>vCon0 (hU i) d e
   have Z:∀ᵐ x ∂volume,∀ i:Fin (D+1),⟪U i,x⟫≠t*‖x‖:=by
    rw[ae_iff];refine mMN (fun x H=>?_) K
    simp only[mem_ofPred_eq,not_forall,not_not] at H;exact mem_iUnion.mpr H
   filter_upwards [Z] with x H
   by_cases l:x∈cC U t
   . have A:∀ i:Fin (D+1),⟪U i,x⟫<t*‖x‖:=fun i =>
      lLN (l.2 i) (H i)
     have M:∀ᶠ n in atTop,x∈cC (u n) t:=by
      have Q:∀ i:Fin (D+1),∀ᶠ n in atTop,⟪u n i,x⟫<t*‖x‖:=fun i=>by
       have j:Tendsto (fun n=>⟪u n i,x⟫) atTop (𝓝 ⟪U i,x⟫) :=((ctI.inner ctC).tendsto (U i)).comp
        ((continuous_apply i).tendsto U |>.comp g)
       exact j.eventually (gt_mem_nhds (A i))
      have B:∀ᶠ n in atTop,∀ i:Fin (D+1),⟪u n i,x⟫<t*‖x‖ :=eventually_all.mpr Q;filter_upwards [B] with n J;exact ⟨l.1,fun i=>(J i).le⟩
     refine tCN.congr' ?_
     filter_upwards [M] with n J;simp[l,J]
   . by_cases S:‖x‖<1
     . have q0:∃ i:Fin (D+1),t*‖x‖<⟪U i,x⟫:=by
        simp only[cC,mem_ofPred_eq,S,true_and,not_forall,not_le] at l;exact l
       rcases q0 with⟨i,hi⟩
       have M:∀ᶠ n in atTop,x ∉ cC (u n) t:=by
        have j:Tendsto (fun n=>⟪u n i,x⟫) atTop (𝓝 ⟪U i,x⟫) :=((ctI.inner ctC).tendsto (U i)).comp
         ((continuous_apply i).tendsto U |>.comp g)
        filter_upwards [j.eventually (lt_mem_nhds hi)] with n J T;linarith[T.2 i]
       refine tCN.congr' ?_
       filter_upwards [M] with n J;simp[l,J]
     . refine tCN.congr' (evF fun n=>?_)
       have w:x ∉ cC (u n) t:=fun h=>S h.1;simp[l,w]
 by_contra w;push Not at w;have F:∀ n:ℕ,∃ V∈{W:Fin (D+1)->Sp D | ∀ i,‖W i‖=1},dist V U<(n+1:I)⁻¹/\ε<=dist (volume (cC V t)).toReal (volume (cC U t)).toReal := fun n=>w ((n+1:I)⁻¹) (by positivity);choose v hv hdist hfar using F
 have g:Tendsto v atTop (𝓝 U):=by
  rw[Metric.tendsto_atTop];intro δ q2;obtain⟨N,X⟩:=exists_nat_one_div_lt q2;refine⟨N,fun n J=>lt_trans (hdist n) ?_⟩
  rw[one_div] at X;refine lLe ?_ X
  exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right J 1)
 have G:=O v hv g;rw[Metric.tendsto_atTop] at G;obtain⟨N,X⟩:=G ε q1;exact not_lt.mpr (hfar N) (X N le_rfl)
lemma exCCM {D:ℕ} [NeZero D] {t:I} (d:0<t) (e:t<1) :
 ∃ U:Fin (D+1)->Sp D,(∀ i,‖U i‖=1) /\ ∀ U':Fin (D+1)->Sp D,(∀ i,‖U' i‖=1) -> volume (cC U t)<=volume (cC U' t):=by
 let S:Set (Fin (D+1)->Sp D):={U | ∀ i,‖U i‖=1};have j:IsCompact S:=(by have F:S=univ.pi fun _:Fin (D+1)=>Metric.sphere (0:Sp D) 1:=(by ext U;simp[S]);rw[F];exact isCompact_univ_pi fun _=>isCompact_sphere (0:Sp D) 1);have n:S.Nonempty:=⟨fun _=>single 0 1,fun _=>by simp⟩;have w:ContinuousOn (fun U:Fin (D+1)->Sp D=>(volume (cC U t)).toReal) S :=cCCV d e;obtain⟨U,G,A⟩:=j.exists_isMinOn n w;refine⟨U,G,fun U' H=>?_⟩
 have B:U'∈S:=H;have g:volume (ball (0:Sp D) 1)≠⊤ :=(mBLT (x:=(0:Sp D)) (r:=1)).ne;have z:volume (cC U t)≠⊤ :=ntL g (mMn fun x J=>by simpa [mBl] using J.1);have l:volume (cC U' t)≠⊤ :=ntL g (mMn fun x J=>by simpa [mBl] using J.1);have h:(volume (cC U t)).toReal<=(volume (cC U' t)).toReal:=A B;exact(ENNReal.toReal_le_toReal z l).mp h
lemma exUD {D:ℕ} [NeZero D] (g:2<=D)
 {U:Fin (D+1)->Sp D} (d:∀ i,‖U i‖=1) {t:I} (e:tC D<t) :
 ∃ v:Sp D,‖v‖=1/\∀ i:Fin (D+1),⟪U i,v⟫<t:=by
 have Q:(0:I)<D:=Nat.cast_pos.mpr (NeZero.pos D);have q6:0<t:=lt_trans (iP Q) e;by_contra qg;push Not at qg
 have J:cB (0:Sp D) t⊆convexHull I (Set.range U):=by
  intro y hy;by_contra qn;have qp:IsCompact (convexHull I (Set.range U)) :=(Set.finite_range U).isCompact_convexHull (𝕜:=I);obtain⟨f,c,w1,w2⟩:=geometric_hahn_banach_closed_point (convex_convexHull I (Set.range U))
   qp.isClosed qn
  let w:Sp D:=(InnerProductSpace.toDual I (Sp D)).symm f
  have T:∀ z:Sp D,f z=⟪w,z⟫:=fun z =>
   (InnerProductSpace.toDual_symm_apply (𝕜:=I) (E:=Sp D) (y:=f) (x:=z)).symm
  have K:w≠0:=(by intro h0;have h1:=w1 (U 0) (subset_convexHull I _ ⟨0,rfl⟩);rw[T,h0,i0L] at h1;rw[T,h0,i0L] at w2;linarith);have F:0<‖w‖:=nP K;let v:Sp D:=‖w‖⁻¹•w;have M:‖v‖=1:=(by rw[nSmul,aOP (iP F),iMC F.ne']);obtain⟨i,hi⟩:=qg v M;have h1:⟪w,U i⟫<c:=(by rw[<-T];exact w1 (U i) (subset_convexHull I _ ⟨i,rfl⟩));have h2:c<⟪w,y⟫:=(by rw[<-T];exact w2);have h3:⟪w,y⟫<=‖w‖*t:=(by have w5:‖y‖<=t:=(by simpa [mCB] using hy);exact lTr (real_inner_le_norm w y) (mML w5 F.le));have h4:⟪w,U i⟫=‖w‖*⟪U i,v⟫:=(by rw[iSR,iComm w (U i),<-mul_assoc,mIC F.ne',oM]);nlinarith
 have q7:(0:Sp D)∈convexHull I (Set.range U) :=J (by simp[mCB,q6.le]);rw[convexHull_range_eq_exists_affineCombination] at q7;obtain⟨s,β,qv,q9,w3⟩:=q7;let A:Fin (D+1)->I:=fun i => if i∈s then β i else 0;have Z:∀ i,0<=A i:=fun i=>by dsimp[A];split_ifs with h;exact qv i h;exact le_refl 0
 have qb:∑ i:Fin (D+1),A i=1:=by
  rw[<-q9,<-sum_subset (subset_univ s)]
  . exact sCg rfl fun i hi=>if_pos hi
  . intro i _ hi;exact if_neg hi
 have N:∑ i:Fin (D+1),A i•U i=0:=by
  have q0:=affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one s β U q9 (0:Sp D);simp only[weightedVSubOfPoint_apply,vsub_eq_sub,sZ,vadd_eq_add,aZ] at q0;rw[<-w3,q0,<-sum_subset (subset_univ s)]
  . exact sCg rfl fun i hi=>by dsimp[A];rw[if_pos hi]
  . intro i _ hi;dsimp[A];rw[if_neg hi,zero_smul]
 have O:∀ i:Fin (D+1),0<A i:=by
  intro B;by_contra z5;have h0:A B=0:=le_antisymm (not_lt.mp z5) (Z B);have qq:∃ l∈uE B,A l≠0:=by by_contra qh;push Not at qh;have w6:∑ i:Fin (D+1),A i=0:=(by rw[<-aSE _ _ (fMU B),h0,zA];exact sum_eq_zero qh);linarith
  rcases qq with⟨l,Y,qi⟩
  have q1:U l∈span I (U '' ((uE B).erase l:Set (Fin (D+1)))):=by
   have qd:∑ j∈uE B,A j•U j=0:=(by have:=aSE Finset.univ (fun i=>A i•U i) (fMU B);rw[h0,zero_smul,zA,N] at this;exact this);rw[<-aSE _ _ Y] at qd;have qr:U l=∑ j∈(uE B).erase l,(-(A j/A l))•U j:=(by have h1:A l•U l=-(∑ j∈(uE B).erase l,A j•U j) :=eq_neg_of_add_eq_zero_left qd;have h2:=cA ((A l)⁻¹•·) h1;rw[sSm,iMC qi,one_smul,smul_neg,smul_sum,<- sum_neg_distrib] at h2;rw[h2];refine sCg rfl fun j _=>by rw[sSm,<-neg_smul];congr 1;ring);rw[qr];refine Submodule.sum_mem _ fun j hj=>smul_mem _ _ ?_
   exact subset_span ⟨j,hj,rfl⟩
  let S:=span I (U '' ((uE B).erase l:Set (Fin (D+1))))
  have w7:finrank I S<D:=by
   have qs:((uE B).erase l).card=D-1:=by rw[card_erase_of_mem Y,card_erase_of_mem (fMU B),card_univ,card_fin];omega
   have qz:finrank I S<=((uE B).erase l).card:=by
    have h1:=finrank_span_le_card (R:=I) (U '' ((uE B).erase l:Set (Fin (D+1))));refine lTr h1 ?_
    calc
      (U '' ((uE B).erase l:Set (Fin (D+1)))).toFinset.card
        <= (((uE B).erase l).image U).card:=by
            refine Finset.card_le_card fun x hx=>?_
            rw[Set.mem_toFinset] at hx
            rcases hx with⟨a,ha,rfl⟩;exact Finset.mem_image_of_mem U ha
      _ <=((uE B).erase l).card:=Finset.card_image_le
   omega
  have G:0<finrank I Sᗮ:=(by have:=fAFO S;rw[fES] at this;omega);obtain⟨⟨w,hw⟩,qw⟩:=Module.finrank_pos_iff_exists_ne_zero.mp G;have K:w≠0:=fun h=>qw (Subtype.ext h);have F:0<‖w‖:=nP K;let q2:Sp D:=‖w‖⁻¹•w;let v:Sp D := if ⟪U B,q2⟫<=0 then q2 else -q2;have M:‖v‖=1:=(by have qt:‖q2‖=1:=(by rw[nSmul,aOP (iP F),iMC F.ne']);dsimp[v];split_ifs <;> simp[qt]);have qe:∀ j≠B,⟪U j,v⟫=0:=(by intro j hj;have z0:U j∈S:=(by by_cases H:j=l;{subst H;exact q1};{exact subset_span ⟨j,mEr ⟨H,mEr ⟨hj,fMU j⟩⟩,rfl⟩});have w8:⟪U j,w⟫=0:=(mem_orthogonal S w).mp hw (U j) z0;dsimp[v,q2];split_ifs <;> simp[iSR,inner_neg_right,w8]);have z1:⟪U B,v⟫<=0:=(by dsimp[v];split_ifs with h;{exact h};{rw[inner_neg_right];linarith});obtain⟨i,hi⟩:=qg v M
  by_cases q8:i=B;{subst q8;linarith};{rw[qe i q8] at hi;linarith}
 have qj:∀ i:Fin (D+1),(1-A i)*t<=A i:=by
  intro i;have qc:∃ l:Fin (D+1),l≠i:=by by_cases z8:i=0;{exact ⟨⟨1,by omega⟩,by simp[z8,Fin.ext_iff]⟩};{exact ⟨0,Ne.symm z8⟩}
  rcases qc with⟨l,Y⟩;let X:=((uE i).erase l).image (fun j=>U j-U l);let V:=span I (X:Set (Sp D))
  have w9:finrank I V<D:=by
   have qs:X.card<=D-1:=by
    refine lTr Finset.card_image_le ?_
    rw[card_erase_of_mem (mEr ⟨Y,fMU l⟩),card_erase_of_mem (fMU i),card_univ,card_fin];omega
   have h1:finrank I V<=X.card:=(by have:=finrank_span_le_card (R:=I) (X:Set (Sp D));simpa using this);omega
  have G:0<finrank I Vᗮ:=(by have:=fAFO V;rw[fES] at this;omega);obtain⟨⟨w,hw⟩,qw⟩:=Module.finrank_pos_iff_exists_ne_zero.mp G;have K:w≠0:=fun h=>qw (Subtype.ext h);have F:0<‖w‖:=nP K;let q3:Sp D:=‖w‖⁻¹•w;let nᵢ:Sp D := if 0<=⟪q3,U l⟫ then q3 else -q3;have hnᵢ_norm:‖nᵢ‖=1:=by have qu:‖q3‖=1:=(by rw[nSmul,aOP (iP F),iMC F.ne']);dsimp[nᵢ];split_ifs <;> simp[qu]
  have hnᵢ_const:∀ j≠i,⟪nᵢ,U j⟫=⟪nᵢ,U l⟫:=by
   intro j hj
   by_cases H:j=l;{subst H;rfl}
   . have z2:U j-U l∈V:=subset_span
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (mEr ⟨H,mEr ⟨hj,fMU j⟩⟩)))
     have z3:⟪U j-U l,w⟫=0:=(mem_orthogonal V w).mp hw _ z2;have z4:⟪nᵢ,U j-U l⟫=0:=(by rw[iComm];dsimp[nᵢ,q3];split_ifs <;> simp[iSR,inner_neg_right,z3]);rw[iSuR] at z4;linarith
  let hᵢ:=⟪nᵢ,U l⟫;have hhᵢ_nn:0<=hᵢ:=(by dsimp[hᵢ,nᵢ];split_ifs with h;{exact h};{rw[inner_neg_left];linarith});have p3:A i*⟪nᵢ,U i⟫+(1-A i)*hᵢ=0:=(by have h0:⟪nᵢ,∑ j:Fin (D+1),A j•U j⟫=0:=(by rw[N,inner_zero_right]);rw[inner_sum,<-aSE _ _ (fMU i),iSR] at h0;have p0:∑ j∈uE i,⟪nᵢ,A j•U j⟫=(1-A i)*hᵢ:=(by have qk:∑ j∈uE i,⟪nᵢ,A j•U j⟫ =∑ j∈uE i,A j*hᵢ :=sCg rfl fun j hj=>(by rw[iSR,hnᵢ_const j (nME hj)]);rw[qk,<-sum_mul];congr 1;have:=aSE Finset.univ A (fMU i);linarith);linarith);have p1:0<=1-A i:=(by have z5:A i<=∑ j:Fin (D+1),A j :=single_le_sum (fun j _=>Z j) (fMU i);linarith);have qm:⟪nᵢ,U i⟫<=hᵢ:=by have p4:0<A i:=O i;nlinarith
  have z6:t<=hᵢ:=by
   have q4:t•nᵢ∈convexHull I (Set.range U):=by
    refine J ?_
    rw[mCB,d0R,nSmul,aOP q6,hnᵢ_norm,m1]
   rw[convexHull_range_eq_exists_affineCombination] at q4;obtain⟨s',γ,qx,qa,qy⟩:=q4;have q0:=affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one s' γ U qa (0:Sp D);simp only[weightedVSubOfPoint_apply,vsub_eq_sub,sZ,vadd_eq_add,aZ] at q0;have qf:⟪nᵢ,t•nᵢ⟫=∑ j∈s',γ j*⟪nᵢ,U j⟫:=(by rw[<-qy,q0,inner_sum];exact sCg rfl fun j _=>iSR nᵢ (U j) (γ j));have z7:⟪nᵢ,t•nᵢ⟫=t:=(by rw[iSR,iSelf,hnᵢ_norm];ring);rw[z7] at qf
   calc
     t=∑ j∈s',γ j*⟪nᵢ,U j⟫:=qf
     _ <=∑ j∈s',γ j*hᵢ:=by
           refine sum_le_sum fun j hj=>mML ?_ (qx j hj)
           by_cases z9:j=i;{subst z9;exact qm};{rw[hnᵢ_const j z9]}
     _ = (∑ j∈s',γ j)*hᵢ:=(sum_mul _ _ _).symm
     _ = hᵢ:=by rw[qa,oM]
  have p5:-1<=⟪nᵢ,U i⟫:=(by have h:=aRI nᵢ (U i);rw[hnᵢ_norm,d i,m1] at h;exact(abs_le.mp h).1);nlinarith[O i]
 have q5:∑ i:Fin (D+1),(1-A i)*t<=∑ i:Fin (D+1),A i :=sum_le_sum fun i _=>qj i;rw[<-sum_mul,sum_sub_distrib,sum_const,card_univ,card_fin,nsmul_eq_mul,m1,qb] at q5
 push_cast at q5
 have p2:(D:I)*t<=1:=by linarith
 have w4:t<=tC D:=by
  unfold tC
  calc
    t=(D:I)*t*(D:I)⁻¹:=by field_simp[Q.ne']
    _ <=1*(D:I)⁻¹:=mMR p2 (iP Q).le
    _ = (D:I)⁻¹:=oM _
 linarith
lemma minInj {D:ℕ} [NeZero D] (h:2<=D)
 {t:I} (e:tC D<t) (l:t<1)
 {U:Fin (D+1)->Sp D} (g:∀ i,‖U i‖=1)
 (d:∀ U':Fin (D+1)->Sp D,(∀ i,‖U' i‖=1) -> volume (cC U t)<=volume (cC U' t)) :
 Injective U:=by
 by_contra F;rw[Injective] at F;push Not at F;obtain⟨i,j,J,K⟩:=F;obtain⟨v,n,A⟩:=exUD h g e;let U':Fin (D+1)->Sp D:=update U j v;have q0:∀ k,‖U' k‖=1:=fun k=>by by_cases hk:k=j;{subst hk;simp[U',n]};{simp[U',hk,g k]}
 have M:cC U' t⊆cC U t:=by
  intro x ⟨S,Z⟩;refine⟨S,fun k=>?_⟩
  by_cases X:k=j;{subst X;rw[<-J];simpa [U',K] using Z i};{simpa [U',X] using Z k}
 let W:Set (Sp D) :=
  {x:Sp D | ‖x‖<1/\t*‖x‖<⟪v,x⟫/\∀ k:Fin (D+1),⟪U k,x⟫<t*‖x‖}
 have B:IsOpen W:=by
  have h1:IsOpen {x:Sp D | ‖x‖<1}:=isOpen_lt continuous_norm ctC;have h2:IsOpen {x:Sp D | t*‖x‖<⟪v,x⟫} :=isOpen_lt (ctC.mul continuous_norm) (ctC.inner ctI)
  have h3:IsOpen (⋂ k:Fin (D+1),{x:Sp D | ⟪U k,x⟫<t*‖x‖}) :=isOpen_iInter_of_finite fun k =>
   isOpen_lt (ctC.inner ctI) (ctC.mul continuous_norm)
  have q1:W={x:Sp D | ‖x‖<1}∩({x:Sp D | t*‖x‖<⟪v,x⟫} ∩⋂ k:Fin (D+1),{x:Sp D | ⟪U k,x⟫<t*‖x‖}):=(by ext x;simp[W]);rw[q1];exact h1.inter (h2.inter h3)
 have O:W.Nonempty:=by refine⟨(1/2:I)•v,?_,?_,?_⟩;{rw[nSmul,aOP (by norm_num),n];norm_num};{rw[nSmul,aOP (by norm_num),n,iSR,iSelf,n];nlinarith};{intro k;rw[nSmul,aOP (by norm_num),n,iSR];linarith[A k]}
 have G:W⊆cC U t \ cC U' t:=by
  intro x ⟨S,q4,q3⟩;refine⟨⟨S,fun k=>(q3 k).le⟩,fun Y=>?_⟩
  have:=Y.2 j;simp only[U',update_self] at this;linarith
 have H:0<volume W:=B.measure_pos volume O;have N:=measure_inter_add_sdiff (μ:=volume) (cC U t) (mSCC U' t);rw[inter_eq_right.mpr M] at N;have w:volume (ball (0:Sp D) 1)≠⊤ :=(mBLT (x:=(0:Sp D)) (r:=1)).ne;have T:volume (cC U t)≠⊤ :=ntL w (mMn fun x Z=>by simpa [mBl] using Z.1);have q2:volume (cC U' t)<volume (cC U t):=(by rw[<-N];have z:0<volume (cC U t \ cC U' t):=lLL H (mMn G);have Q:volume (cC U' t)≠⊤:=ntL T (mMn M);exact ENNReal.lt_add_right Q z.ne');exact not_lt.mpr (d U' q0) q2
lemma exLI2 {m:ℕ} {u w:Sp (m+2)}
 (e:‖u‖=1) (g:‖w‖=1) (d:⟪u,w⟫=0) :
 ∃ R:Sp (m+2) ≃ₗᵢ[I] Sp (m+2),R (single 0 1)=u/\R (single 1 1)=w:=by
 let F:Sp (m+2):=single 0 1;let l:Sp (m+2):=single 1 1;have K:‖F‖=1:=(by simp[F]);have M:‖l‖=1:=(by simp[l]);have N:⟪F,l⟫=0:=(by dsimp[F,l];rw[inner_single_left];simp);obtain⟨j,z⟩:=exLI1 K e;let n:Sp (m+2):=j.symm w;have O:‖n‖=1:=(by simp[n,g]);have H:⟪F,n⟫=0:=by dsimp[n];have:=j.inner_map_map F (j.symm w);rw[z,j.apply_symm_apply] at this;rw[<-this,d]
 by_cases S:l=n
 . refine⟨j,z,?_⟩
   change j l=w;rw[S];exact j.apply_symm_apply w
 . let h:Sp (m+2) ≃ₗᵢ[I] Sp (m+2):=(I ∙ (l-n))ᗮ.reflection;have G:F∈(I ∙ (l-n))ᗮ:=(by rw[mOSI,iSuL,iComm F l,iComm F n,N,H,sZ]);have A:h F=F:=reflection_mem_subspace_eq_self G
   have B:h l=n:=by
    have J:l+n∈(I ∙ (l-n))ᗮ:=(by rw[mOSI,iSuL,iAR,iAR,iSelf,iSelf,M,O,iComm n l];ring);have T:h (l+n)=l+n:=reflection_mem_subspace_eq_self J;have U:h (l-n)=-(l-n) :=reflection_mem_subspace_orthogonal_precomplement_eq_neg
     (mem_span_singleton_self _)
    have Q:h (l+n)+h (l-n)=h ((l+n)+(l-n)):=(map_add h _ _).symm;rw[T,U] at Q;have X:(l+n)+(l-n)=(2:I)•l:=(by module);have Y:(l+n)+-(l-n)=(2:I)•n:=(by module);rw[X,Y,map_smul] at Q;exact smul_right_injective (Sp (m+2)) (by norm_num:(2:I)≠0) Q.symm
   refine⟨h.trans j,?_,?_⟩;{change j (h F)=u;rw[A,z]};{change j (h l)=w;rw[B];exact j.apply_symm_apply w}
def sf (n:ℕ):Sp (n+1) ≃ᵐ I × Sp n :=((MeasurableEquiv.toLp 2 (Fin (n+1)->I)).symm.trans (MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1)=>I) 0)).trans
 (MeasurableEquiv.prodCongr (MeasurableEquiv.refl I) (MeasurableEquiv.toLp 2 (Fin n->I)))
lemma sfMP (n:ℕ) :
 MeasurePreserving (sf n) volume volume:=by
 have d:MeasurePreserving (MeasurableEquiv.toLp 2 (Fin (n+1)->I)).symm volume volume :=volume_preserving_ofLp (Fin (n+1));have e:MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1)=>I) 0)
  volume volume:=volume_preserving_piFinSuccAbove (fun _:Fin (n+1)=>I) 0
 have g:MeasurePreserving (MeasurableEquiv.prodCongr (MeasurableEquiv.refl I) (MeasurableEquiv.toLp 2 (Fin n->I))) volume volume:=(by rw[Measure.volume_eq_prod,Measure.volume_eq_prod];exact(MeasurePreserving.id volume).prod (volume_preserving_toLp (Fin n)));exact g.comp (e.comp d)
lemma sf1 {n:ℕ} (x:Sp (n+1)):(sf n x).1=x 0:=rfl
lemma sf2 {n:ℕ} (x:Sp (n+1)) (i:Fin n) :
 (sf n x).2 i=x i.succ:=rfl
lemma sf0 {n:ℕ} (a:I) (y:Sp n) :
 (sf n).symm (a,y) 0=a:=by
 simp[sf,MeasurableEquiv.piFinSuccAbove_symm_apply];rfl
lemma sfS {n:ℕ} (a:I) (y:Sp n) (i:Fin n) :
 (sf n).symm (a,y) i.succ=y i:=by
 simp[sf,MeasurableEquiv.piFinSuccAbove_symm_apply];rfl
lemma splitFirst_symm_eq_add {n:ℕ} (a:I) (y:Sp n) :
 (sf n).symm (a,y) =a•single (0:Fin (n+1)) 1+(sf n).symm (0,y):=by
 ext i;refine Fin.cases ?_ ?_ i;{simp[sf0]};{intro j;simp[sfS,Fin.succ_ne_zero]}
lemma sfN2 {n:ℕ} (a:I) (y:Sp n) :
 ‖(sf n).symm (a,y)‖^2=a^2+‖y‖^2:=by
 rw[norm_sq_eq,norm_sq_eq,Fin.sum_univ_succ,sf0];simp[sfS,rNA,sqA]
def eT (n:ℕ):Sp n →ₗᵢ[I] Sp (n+1) where
 toLinearMap :=
  { toFun:=fun y=>(sf n).symm (0,y)
    map_add':=fun y z=>by ext i;refine Fin.cases ?_ ?_ i;{simp[sf0]};{intro j;simp[sfS]}
    map_smul':=fun r y=>by
     ext i;refine Fin.cases ?_ ?_ i;{simp[sf0]}
     . intro j;simp[sfS] }
 norm_map':=fun y=>by
  change ‖(sf n).symm (0,y)‖=‖y‖
  have h:=sfN2 0 y
  rw[zero_pow tN0,zA] at h
  nlinarith[nNN ((sf n).symm (0,y)),nNN y]
lemma eT0 {n:ℕ} (y:Sp n):eT n y 0=0 :=sf0 0 y
lemma eTS {n:ℕ} (y:Sp n) (i:Fin n):eT n y i.succ=y i :=sfS 0 y i
lemma inE0 {n:ℕ} (y:Sp n) :
 ⟪single (0:Fin (n+1)) 1,eT n y⟫=0:=by
 rw[inner_single_left];simp[eT0]
lemma sfAdd {n:ℕ} (a:I) (y:Sp n) :
 (sf n).symm (a,y) =a•single (0:Fin (n+1)) 1+eT n y :=
 splitFirst_symm_eq_add a y
lemma vHyp0 {n:ℕ} {w:Sp (n+1)} (d:w≠0) (c:I) :
 volume {x:Sp (n+1) | ⟪w,x⟫=c}=0:=by
 have g:0<‖w‖:=nP d;let u:Sp (n+1):=‖w‖⁻¹•w;have A:‖u‖=1:=(by rw[nSmul,aOP (iP g),iMC g.ne']);let h:Sp (n+1):=single 0 1;have l:‖h‖=1:=(by simp[h]);obtain⟨R,F⟩:=exLI1 l A;have j:{x:Sp (n+1) | ⟪w,x⟫=c} =(sf n ∘ R.symm) ⁻¹' {p:I × Sp n | p.1=c/‖w‖}:=(by ext x;simp only[mem_ofPred_eq,mem_preimage,comp_apply,sf1];have B:(R.symm x) 0=⟪u,x⟫:=(by have:(R.symm x) 0=⟪h,R.symm x⟫:=(by dsimp[h];rw[inner_single_left];simp);rw[this,<-F,<-R.inner_map_map h (R.symm x),R.apply_symm_apply]);rw[B];dsimp[u];rw[iSL];constructor;{intro hx;rw[hx];ring};{intro hx;have:=cA (‖w‖ * ·) hx;field_simp[g.ne'] at this;linarith});have e:MS ({p:I × Sp n | p.1=c/‖w‖}) :=measurableSet_eq_fun measurable_fst msC;have z:MeasurePreserving (sf n ∘ R.symm) volume volume :=(sfMP n).comp R.symm.measurePreserving;rw[j,z.measure_preimage e.nullMeasurableSet,Measure.volume_eq_prod,Measure.prod_apply_symm e]
 trans (∫⁻ _:Sp n,(0:ℝ≥0∞) ∂volume)
 . refine lintegral_congr fun y=>?_
   have:(Prod.mk · y) ⁻¹' {p:I × Sp n | p.1=c/‖w‖}={c/‖w‖}:=(by ext a;simp);rw[this];exact measure_singleton _
 . simp
lemma vSph0 {n:ℕ} (r:I) :
 volume {x:Sp (n+1) | ‖x‖=r}=0:=by
 let S:Set (I × Sp n):={p | p.1^2+‖p.2‖^2=r^2};have g:{x:Sp (n+1) | ‖x‖=r}⊆(sf n) ⁻¹' S:=(by intro x z;simp only[mem_preimage,S,mem_ofPred_eq];have:=sfN2 (sf n x).1 (sf n x).2;rw[(sf n).symm_apply_apply] at this;rw[<-this,z]);have d:MS S :=measurableSet_eq_fun ((measurable_fst.pow_const 2).add (continuous_norm.measurable.comp measurable_snd |>.pow_const 2))
    msC
 refine mMN g ?_
 rw[(sfMP n).measure_preimage d.nullMeasurableSet,Measure.volume_eq_prod,Measure.prod_apply_symm d]
 trans (∫⁻ _:Sp n,(0:ℝ≥0∞) ∂volume)
 . refine lintegral_congr fun y=>?_
   let c:=sqrt (max 0 (r^2-‖y‖^2))
   have e:(Prod.mk · y) ⁻¹' S⊆{c,-c}:=by
    intro a A;have l:a^2=r^2-‖y‖^2:=(by have:a^2+‖y‖^2=r^2:=A;linarith);have j:0<=r^2-‖y‖^2:=(by nlinarith);have w:c^2=a^2:=by dsimp[c];rw[max_eq_right j,sq_sqrt j,l]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp w.symm with h | h;{exact Or.inl h};{exact Or.inr h}
   refine mMN e ?_
   rw[show ({c,-c}:Set I)={c}∪{-c} from rfl,measure_union_null_iff];exact ⟨measure_singleton _,measure_singleton _⟩
 . simp
lemma vCon0G {n:ℕ} {w:Sp (n+2)} (d:w≠0) (s:I) :
 volume {x:Sp (n+2) | ⟪w,x⟫=s*‖x‖}=0:=by
 have A:0<‖w‖:=nP d;let u:Sp (n+2):=‖w‖⁻¹•w;have G:‖u‖=1:=(by rw[nSmul,aOP (iP A),iMC A.ne']);let q:I:=s/‖w‖;have Z:{x:Sp (n+2) | ⟪w,x⟫=s*‖x‖}={x:Sp (n+2) | ⟪u,x⟫=q*‖x‖}:=(by ext x;simp only[mem_ofPred_eq,u,q,iSL];constructor;{intro X;rw[X];ring};{intro X;have:=cA (‖w‖ * ·) X;field_simp[A.ne'] at this;linarith});rw[Z]
 by_cases q5:q=0;{rw[q5];simp only[zM0];exact vHyp0 (by intro h;rw[h,norm_zero] at G;norm_num at G) 0}
 . by_cases T:1 <= |q|
   ·
    have H:{x:Sp (n+2) | ⟪u,x⟫=q*‖x‖}⊆(I ∙ u:Set (Sp (n+2))):=by
     intro x X;have B:⟪u,x⟫=q*‖x‖:=X
     by_cases U:x=0;{subst U;exact Submodule.zero_mem _}
     . have F:0<‖x‖:=nP U;have J : |⟪u,x⟫|<=‖x‖:=(by have:=aRI u x;rwa[G,oM] at this);have q0 : |q| * ‖x‖<=‖x‖:=(by rw[B,abM,aOP F] at J;exact J);have K : |q|=1:=le_antisymm (by nlinarith) T
       rcases abs_eq (by norm_num:(0:I)<=1) |>.mp K with q6 | q7
       . have g:‖x-‖x‖•u‖^2=0:=by
          rw[nS2,nSmul,aOP F,G,m1,iSR,iComm u x,B,q6,oM];ring
         have j:x=‖x‖•u:=sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp g));rw[j];exact smul_mem _ _ (mem_span_singleton_self _)
       . have g:‖x+‖x‖•u‖^2=0:=by
          rw[nA2,nSmul,aOP F,G,m1,iSR,iComm u x,B,q7];ring
         have j:x=(-‖x‖)•u:=(by rw[neg_smul];exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp g)));rw[j];exact smul_mem _ _ (mem_span_singleton_self _)
    refine mMN H (Measure.addHaar_submodule volume (I ∙ u) ?_)
    intro Y;have M:=cA (fun S:Submodule I (Sp (n+2))=>finrank I S) Y;rw[finrank_top,fES] at M;have q8:finrank I (I ∙ u)<=1:=(by simpa using finrank_span_le_card (R:=I) ({u}:Set (Sp (n+2))));omega
   . have N : |q| < 1:=lt_of_not_ge T;let O:Sp (n+2):=single 0 1;have q1:‖O‖=1:=(by simp[O]);obtain⟨R,hR⟩:=exLI1 q1 G;have q2:MeasurePreserving (sf (n+1) ∘ R.symm) volume volume :=(sfMP (n+1)).comp R.symm.measurePreserving;let S:Set (I × Sp (n+1)):={p | p.1=q*sqrt (p.1^2+‖p.2‖^2)}
     have Q:{x:Sp (n+2) | ⟪u,x⟫=q*‖x‖}=(sf (n+1) ∘ R.symm) ⁻¹' S:=by
      ext x;simp only[mem_ofPred_eq,mem_preimage,comp_apply,S,sf1];have h1:(R.symm x) 0=⟪u,x⟫:=by have:(R.symm x) 0=⟪O,R.symm x⟫:=(by dsimp[O];rw[inner_single_left];simp);rw[this,<-hR,<-R.inner_map_map O (R.symm x),R.apply_symm_apply]
      have h2:‖x‖=sqrt (((R.symm x) 0)^2+‖(sf (n+1) (R.symm x)).2‖^2):=by
       have g:=sfN2 (sf (n+1) (R.symm x)).1
        (sf (n+1) (R.symm x)).2
       rw[(sf (n+1)).symm_apply_apply,LinearIsometryEquiv.norm_map,sf1] at g;rw[<-g,sqrt_sq (nNN x)]
      rw[h2,h1]
     have e:MS S:=by
      refine measurableSet_eq_fun measurable_fst ?_
      exact msC.mul (Real.continuous_sqrt.measurable.comp ((measurable_fst.pow_const 2).add ((continuous_norm.measurable.comp measurable_snd).pow_const 2)))
     rw[Q,q2.measure_preimage e.nullMeasurableSet,Measure.volume_eq_prod,Measure.prod_apply_symm e]
     trans (∫⁻ _:Sp (n+1),(0:ℝ≥0∞) ∂volume)
     . refine lintegral_congr fun y=>?_
       let c:=q/sqrt (1-q^2)*‖y‖;have z:0<1-q^2:=by have:=aLM N;nlinarith
       have l:(Prod.mk · y) ⁻¹' S⊆{c,-c}:=by
        intro a ha;have q3:a=q*sqrt (a^2+‖y‖^2):=ha;have g:a^2=q^2*(a^2+‖y‖^2):=(by have:=cA (·^2) q3;rwa[mul_pow,sq_sqrt (by positivity)] at this);have q4:a^2=c^2:=by dsimp[c];rw[mul_pow,div_pow,sq_sqrt z.le];field_simp[z.ne'];linarith
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp q4 with h | h;{exact Or.inl h};{exact Or.inr h}
       refine mMN l ?_
       rw[show ({c,-c}:Set I)={c}∪{-c} from rfl,measure_union_null_iff];exact ⟨measure_singleton _,measure_singleton _⟩
     . simp
lemma no3U {d:ℕ} {u v w:Sp d}
 (l:‖u‖=1) (n:‖v‖=1) (A:‖w‖=1)
 (g : |⟪u,v⟫| < 1) (h:w≠u) (j:w≠v)
 (e:w∈span I ({u,v}:Set (Sp d)))
 {t:I} (B:0<t)
 (z:⟪w,(t/(1+⟪u,v⟫))•(u+v)⟫=t):False:=by
 have h1pc:0<1+⟪u,v⟫:=(by linarith[(aLM g).1]);have h1mc:0<1-⟪u,v⟫:=(by linarith[(aLM g).2]);rw[mem_span_pair] at e;obtain⟨α,β,F⟩:=e;rw[iSR,<-F,iAR,iAL,iAL,iSL1,iSL1,iSL1,iSL1,cTr,cTr,iSelf,iSelf,l,n] at z;have M:⟪v,u⟫=⟪u,v⟫:=iComm u v;rw[M] at z;have N:α+β=1:=(by have S:t/(1+⟪u,v⟫)*((α+β)*(1+⟪u,v⟫))=t:=(by linarith);field_simp[h1pc.ne'] at S;nlinarith);have G:‖α•u+β•v‖^2=1:=(by rw[F,A,oP]);rw[nA2,norm_smul,nSmul,rNA,l,n,m1,m1,sqA,sqA,iSL1,iSR,cTr] at G;have H:α*β=0:=by have:α^2+β^2+2*(α*β)*⟪u,v⟫=(α+β)^2-2*α*β*(1-⟪u,v⟫):=(by ring);nlinarith
 rcases mul_eq_zero.mp H with O | Q;{have J:β=1:=(by linarith);rw[O,J,zero_smul,one_smul,zA] at F;exact j F.symm};{have K:α=1:=(by linarith);rw[K,Q,zero_smul,one_smul,aZ] at F;exact h F.symm}
def plP {d N:ℕ} (U:Fin N->Sp d) (t:I):Set (Sp d) :={x:Sp d | ∀ k:Fin N,⟪U k,x⟫<=t}
def rC {d:ℕ} (u v:Sp d) (t:I):Sp d :=(t/(1+⟪u,v⟫))•(u+v)
lemma rCc {d:ℕ} (u v:Sp d) (t:I) :
 rC u v t=rC v u t:=by
 simp only[rC,iComm u v,add_comm]
lemma inner_ridgeCenter_left {d:ℕ} {u v:Sp d} (g:‖u‖=1)
 (e:1+⟪u,v⟫≠0) (t:I) :
 ⟪u,rC u v t⟫=t:=by
 rw[rC,iSR,iAR,iSelf,g,oP];field_simp[e]
lemma inner_ridgeCenter_right {d:ℕ} {u v:Sp d} (e:‖v‖=1)
 (g:1+⟪u,v⟫≠0) (t:I) :
 ⟪v,rC u v t⟫=t:=by
 rw[rCc];exact inner_ridgeCenter_left e (by rwa[iComm]) t
lemma rCN2 {d:ℕ} {u v:Sp d} (g:‖u‖=1) (h:‖v‖=1)
 (e:0<1+⟪u,v⟫) (t:I) :
 ‖rC u v t‖^2=2*t^2/(1+⟪u,v⟫):=by
 rw[rC,nSmul,mul_pow,sqA,nA2,g,h];field_simp[e.ne'];ring
def rF {k:ℕ} (u v:S3 k) (hu:‖u‖=1) (hv:‖v‖=1)
 (huv : |⟪u,v⟫| < 1):S1 k →ₗᵢ[I] S3 k :=
 let c:=⟪u,v⟫
 have h1mc2:0<1-c^2:=by have:=aLM huv;nlinarith
 let w:S3 k:=(sqrt (1-c^2))⁻¹•(v-c•u)
 have h:‖w‖=1:=by have e:‖v-c•u‖^2=1-c^2:=(by rw[nS2,hv,nSmul,hu,m1,sqA,iSR,iComm u v];change 1^2-2*(c*c)+c^2=1-c^2;ring);have d:‖v-c•u‖=sqrt (1-c^2):=(by rw[<-sqrt_sq (nNN _),e]);rw[nSmul,aOP (iP (sqrt_pos.mpr h1mc2)),d,iMC (sqrt_pos.mpr h1mc2).ne']
 have g:⟪u,w⟫=0:=by dsimp[w];rw[iSR,iSuR,iSR,iSelf,hu];ring
 let R:=Classical.choose (exLI2 (m:=k+1) hu h g)
 R.toLinearIsometry.comp ((eT (k+2)).comp (eT (k+1)))
lemma rFiL {k:ℕ} {u v:S3 k} (d:‖u‖=1) (g:‖v‖=1)
 (e : |⟪u,v⟫| < 1) (z:S1 k) :
 ⟪u,rF u v d g e z⟫=0:=by
 unfold rF;set c:=⟪u,v⟫;have h1mc2:0<1-c^2:=(by have:=aLM e;nlinarith);set w:S3 k:=(sqrt (1-c^2))⁻¹•(v-c•u);have n:‖w‖=1:=(by have l:‖v-c•u‖^2=1-c^2:=(by rw[nS2,g,nSmul,d,m1,sqA,iSR,iComm u v];change 1^2-2*(c*c)+c^2=1-c^2;ring);have h:‖v-c•u‖=sqrt (1-c^2):=(by rw[<-sqrt_sq (nNN _),l]);rw[nSmul,aOP (iP (sqrt_pos.mpr h1mc2)),h,iMC (sqrt_pos.mpr h1mc2).ne']);have j:⟪u,w⟫=0:=(by dsimp[w];rw[iSR,iSuR,iSR,iSelf,d];ring);have A:=Classical.choose_spec (exLI2 (m:=k+1) d n j);set R:=Classical.choose (exLI2 (m:=k+1) d n j);change ⟪u,R (eT (k+2) (eT (k+1) z))⟫=0;rw[<-A.1,R.inner_map_map,inE0]
lemma rFiR {k:ℕ} {u v:S3 k} (e:‖u‖=1) (g:‖v‖=1)
 (d : |⟪u,v⟫| < 1) (z:S1 k) :
 ⟪v,rF u v e g d z⟫=0:=by
 have h:=rFiL e g d z;unfold rF at h ⊢;set c:=⟪u,v⟫;have h1mc2:0<1-c^2:=(by have:=aLM d;nlinarith);set w:S3 k:=(sqrt (1-c^2))⁻¹•(v-c•u);have G:‖w‖=1:=(by have F:‖v-c•u‖^2=1-c^2:=(by rw[nS2,g,nSmul,e,m1,sqA,iSR,iComm u v];change 1^2-2*(c*c)+c^2=1-c^2;ring);have n:‖v-c•u‖=sqrt (1-c^2):=(by rw[<-sqrt_sq (nNN _),F]);rw[nSmul,aOP (iP (sqrt_pos.mpr h1mc2)),n,iMC (sqrt_pos.mpr h1mc2).ne']);have B:⟪u,w⟫=0:=(by dsimp[w];rw[iSR,iSuR,iSR,iSelf,e];ring);have H:=Classical.choose_spec (exLI2 (m:=k+1) e G B);set R:=Classical.choose (exLI2 (m:=k+1) e G B);set x:=R (eT (k+2) (eT (k+1) z));have j:⟪w,x⟫=0:=(by dsimp[x];rw[<-H.2,R.inner_map_map,inner_single_left];have J:(eT (k+2) (eT (k+1) z)) (1:Fin (k+3))=0:=(by change (eT (k+2) (eT (k+1) z)) (Fin.succ 0)=0;rw[eTS,eT0]);rw[J];simp);have A:v=sqrt (1-c^2)•w+c•u:=(by dsimp[w];rw[sSm,mIC (sqrt_pos.mpr h1mc2).ne',one_smul,sub_add_cancel]);have l:⟪u,x⟫=0:=h;change ⟪v,x⟫=0;rw[A,iAL,iSL1 (x:=w),iSL1 (x:=u),cTr,cTr,j,l];ring
lemma rFR {k:ℕ} {u v:S3 k} (e:‖u‖=1) (h:‖v‖=1)
 (d : |⟪u,v⟫| < 1) :
 LinearMap.range (rF u v e h d).toLinearMap =(span I ({u,v}:Set (S3 k)))ᗮ:=by
 have G:LinearMap.range (rF u v e h d).toLinearMap <=(span I ({u,v}:Set (S3 k)))ᗮ:=by
  rintro _ ⟨z,rfl⟩;rw[mem_orthogonal];intro x N;rw[mem_span_pair] at N
  rcases N with⟨a,b,rfl⟩;rw[iAL,iSL1,iSL,cTr];change a*⟪u,rF u v e h d z⟫+b*⟪v,rF u v e h d z⟫=0;rw[rFiL,rFiR];ring
 refine eq_of_le_of_finrank_eq G ?_
 have H:finrank I (LinearMap.range (rF u v e h d).toLinearMap)=k+1:=(by rw[finrank_range_of_inj (rF u v e h d).injective,fES]);have J:LinearIndependent I ![u,v]:=(by rw[Fintype.linearIndependent_iff];intro g O;have w:g 0•u+g 1•v=0:=(by simpa [Fin.sum_univ_two] using O);have M:=cA (fun x=>⟪u,x⟫) w;have F:=cA (fun x=>⟪v,x⟫) w;simp only[iAR,inner_smul_right,inner_zero_right,iSelf,e,h,oP,m1] at M F;have K:⟪v,u⟫=⟪u,v⟫:=iComm u v;rw[K] at F;have h1mc2:0<1-⟪u,v⟫^2:=(by have:=aLM d;nlinarith);have n:g 0=0:=(by have:g 0*(1-⟪u,v⟫^2)=0:=(by linear_combination M-⟪u,v⟫*F);exact(mul_eq_zero.mp this).resolve_right h1mc2.ne');have A:g 1=0:=(by linear_combination F-⟪u,v⟫*n);intro i;fin_cases i;exact n;exact A);have l:span I ({u,v}:Set (S3 k)) =span I (Set.range ![u,v]):=(by congr 1;ext x;simp[or_comm]);have j:finrank I (span I ({u,v}:Set (S3 k)))=2:=(by rw[l,finrank_span_eq_card J,card_fin]);have B:=fAFO (span I ({u,v}:Set (S3 k)));rw[j,fES] at B;omega
lemma volume_preimage_linearIsometry_eq {g j:ℕ}
 (d e:Sp g →ₗᵢ[I] Sp j)
 (h:LinearMap.range d.toLinearMap=LinearMap.range e.toLinearMap)
 (S:Set (Sp j)) :
 volume (d ⁻¹' S)=volume (e ⁻¹' S):=by
 have F:∀ z:Sp g,∃ w:Sp g,e w=d z:=fun z=>(by have K:d z∈LinearMap.range e.toLinearMap:=h ▸ ⟨z,rfl⟩;exact K);have A:∀ w:Sp g,∃ z:Sp g,d z=e w:=fun w=>(by have K:e w∈LinearMap.range d.toLinearMap:=h.symm ▸ ⟨w,rfl⟩;exact K);let l:Sp g->Sp g:=fun z=>Classical.choose (F z);have B:∀ z,e (l z)=d z:=fun z=>Classical.choose_spec (F z);let n:Sp g->Sp g:=fun w=>Classical.choose (A w);have J:∀ w,d (n w)=e w:=fun w=>Classical.choose_spec (A w)
 let G:Sp g ≃ₗ[I] Sp g :=
  LinearEquiv.ofLinearMap
   { toFun:=l
     map_add':=fun x y=>e.injective (by simp[B])
     map_smul':=fun r x=>e.injective (by simp[B]) }
   { toFun:=n
     map_add':=fun x y=>d.injective (by simp[J])
     map_smul':=fun r x=>d.injective (by simp[J]) }
   (LinearMap.ext fun w=>e.injective (by change e (l (n w))=e w;rw[B,J]))
   (LinearMap.ext fun x=>d.injective (by change d (n (l x))=d x;rw[J,B]))
 let Q:Sp g ≃ₗᵢ[I] Sp g :=
  { toLinearEquiv:=G
    norm_map':=fun x=>by
     change ‖l x‖=‖x‖
     rw[<-e.norm_map,B,d.norm_map] }
 have H:d ⁻¹' S=Q ⁻¹' (e ⁻¹' S):=(by ext z;simp only[mem_preimage];change d z∈S↔e (l z)∈S;rw[B]);rw[H];exact Q.measurePreserving.measure_preimage_emb Q.toHomeomorph.measurableEmbedding _
def rA {k:ℕ} (U:F4 k->S3 k) (t:I) (i j:F4 k):I := if h:‖U i‖=1/\‖U j‖=1 /\ |⟪U i,U j⟫| < 1 then
 (volume ((rF (U i) (U j) h.1 h.2.1 h.2.2) ⁻¹' {x:S3 k | rC (U i) (U j) t+x∈plP U t /\ ‖rC (U i) (U j) t+x‖<1})).toReal
 else 0
lemma rAEq {k:ℕ} {U:F4 k->S3 k} {t:I}
 {i j:F4 k} (hi:‖U i‖=1) (h:‖U j‖=1) (e : |⟪U i,U j⟫| < 1)
 (g:S1 k →ₗᵢ[I] S3 k)
 (d:LinearMap.range g.toLinearMap =(span I ({U i,U j}:Set (S3 k)))ᗮ) :
 rA U t i j =(volume (g ⁻¹' {x:S3 k | rC (U i) (U j) t+x∈plP U t /\ ‖rC (U i) (U j) t+x‖<1})).toReal:=by
 unfold rA;rw[dif_pos ⟨hi,h,e⟩];congr 1;exact volume_preimage_linearIsometry_eq _ g
  (by rw[rFR hi h e,d]) _
lemma rANN {k:ℕ} (U:F4 k->S3 k) (t:I) (i j:F4 k) :
 0<=rA U t i j:=by
 unfold rA;split_ifs;exact toReal_nonneg;exact le_refl 0
lemma rAS {k:ℕ} (U:F4 k->S3 k) (t:I) (i j:F4 k) :
 rA U t i j=rA U t j i:=by
 by_cases h:‖U i‖=1/\‖U j‖=1 /\ |⟪U i,U j⟫| < 1
 . have d:‖U j‖=1/\‖U i‖=1 /\ |⟪U j,U i⟫| < 1 :=⟨h.2.1,h.1,by rw[iComm];exact h.2.2⟩;refine(rAEq h.1 h.2.1 h.2.2 (rF (U j) (U i) d.1 d.2.1 d.2.2) (by rw[rFR d.1 d.2.1 d.2.2,pair_comm])).trans ?_
   unfold rA;rw[dif_pos d,rCc]
 . have d:¬ (‖U j‖=1/\‖U i‖=1 /\ |⟪U j,U i⟫| < 1):=by
    intro⟨a,b,c⟩;exact h ⟨b,a,by rwa[iComm]⟩
   unfold rA;rw[dif_neg h,dif_neg d]
def W_off {k:ℕ} (U:F4 k->S3 k) (t:I) (i j:F4 k):I := if |⟪U i,U j⟫| < 1 then rA U t i j/sqrt (1-⟪U i,U j⟫^2) else 0
def W {k:ℕ} (U:F4 k->S3 k) (t:I) (i j:F4 k):I := if i=j then -(∑ l∈uE i,⟪U i,U l⟫*W_off U t i l) else W_off U t i j
lemma W_off_nonneg {k:ℕ} (U:F4 k->S3 k) (t:I) (i j:F4 k) :
 0<=W_off U t i j:=by
 unfold W_off;split_ifs;exact div_nonneg (rANN U t i j) (sqrt_nonneg _);exact le_refl 0
lemma W_off_symm {k:ℕ} (U:F4 k->S3 k) (t:I) (i j:F4 k) :
 W_off U t i j=W_off U t j i:=by
 unfold W_off;simp only[iComm (U i) (U j),rAS U t i j]
lemma W_symm {k:ℕ} (U:F4 k->S3 k) (t:I) (i j:F4 k) :
 W U t i j=W U t j i:=by
 unfold W
 by_cases d:i=j;{subst d;simp};{rw[if_neg d,if_neg (Ne.symm d),W_off_symm]}
lemma W_eq_W_off {k:ℕ} (U:F4 k->S3 k) (t:I) {i j:F4 k}
 (d:i≠j):W U t i j=W_off U t i j:=by
 unfold W;rw[if_neg d]
lemma W_diag {k:ℕ} (U:F4 k->S3 k) (t:I) (i:F4 k) :
 W U t i i=-(∑ l∈uE i,⟪U i,U l⟫*W U t i l):=by
 unfold W;rw[if_pos rfl];congr 1;refine sCg rfl fun l d=>by rw[if_neg (nME d).symm]
def gsW1 {d:ℕ} (u' v':Sp d):Sp d :=‖v'-⟪u',v'⟫•u'‖⁻¹•(v'-⟪u',v'⟫•u')
def gsProj {d:ℕ} (u' v' x:Sp d):Sp d :=x-⟪u',x⟫•u'-⟪gsW1 u' v',x⟫•gsW1 u' v'
lemma continuousAt_finset_sum_aux {X E d:Type*} [TopologicalSpace X] [AddCommMonoid E]
 [TopologicalSpace E] [ContinuousAdd E] {s:Finset d} {f:d->X->E} {x:X}
 (e:∀ i∈s,ContinuousAt (f i) x) :
 ContinuousAt (fun y=>∑ i∈s,f i y) x:=by
 classical
 induction s using Finset.induction_on with
 | empty=>simpa using continuousAt_const
 | insert a s ha ih =>
  simp_rw[Finset.sum_insert ha];exact(e a (Finset.mem_insert_self a s)).add
   (ih fun i hi=>e i (Finset.mem_insert_of_mem hi))
lemma continuousAt_smul_fun {X E:Type*} [TopologicalSpace X] [AddCommMonoid E] [Module I E]
 [TopologicalSpace E] [ContinuousSMul I E] {f:X->I} {g:X->E} {x:X}
 (hf:ContinuousAt f x) (hg:ContinuousAt g x) :
 ContinuousAt (fun y=>f y•g y) x:=hf.smul hg
lemma continuousAt_inner_fun {X E:Type*} [TopologicalSpace X] [SeminormedAddCommGroup E]
 [InnerProductSpace I E] {f g:X->E} {x:X}
 (hf:ContinuousAt f x) (hg:ContinuousAt g x) :
 ContinuousAt (fun y=>⟪f y,g y⟫) x:=hf.inner hg
lemma continuousAt_gsW1 {d:ℕ} {u v:Sp d} (h:‖v-⟪u,v⟫•u‖≠0) :
 ContinuousAt (fun p:Sp d × Sp d=>gsW1 p.1 p.2) (u,v):=by
 have e:ContinuousAt (fun p:Sp d × Sp d=>p.2-⟪p.1,p.2⟫•p.1) (u,v) :=continuous_snd.continuousAt.sub
  (continuousAt_smul_fun (continuousAt_inner_fun continuous_fst.continuousAt continuous_snd.continuousAt) continuous_fst.continuousAt)
 change ContinuousAt (fun p:Sp d × Sp d =>
  ‖p.2-⟪p.1,p.2⟫•p.1‖⁻¹•(p.2-⟪p.1,p.2⟫•p.1)) (u,v)
 exact continuousAt_smul_fun (e.norm.inv₀ h) e
lemma continuousAt_gsProj {d:ℕ} {u v:Sp d} (h:‖v-⟪u,v⟫•u‖≠0) (x:Sp d) :
 ContinuousAt (fun p:Sp d × Sp d=>gsProj p.1 p.2 x) (u,v):=by
 have e:=continuousAt_gsW1 h;have g:ContinuousAt (fun p:Sp d × Sp d=>⟪p.1,x⟫•p.1) (u,v) :=continuousAt_smul_fun (continuousAt_inner_fun continuous_fst.continuousAt continuousAt_const)
  continuous_fst.continuousAt
 have j:ContinuousAt (fun p:Sp d × Sp d=>⟪gsW1 p.1 p.2,x⟫•gsW1 p.1 p.2) (u,v) :=continuousAt_smul_fun (continuousAt_inner_fun e continuousAt_const) e
 change ContinuousAt (fun p:Sp d × Sp d =>
  x-⟪p.1,x⟫•p.1-⟪gsW1 p.1 p.2,x⟫•gsW1 p.1 p.2) (u,v)
 exact(continuousAt_const.sub g).sub j
def gsVec {k:ℕ} (b:Fin (k+1)->S3 k) (u' v':S3 k) :
 (m:ℕ)->m<=k+1->S3 k
 | 0,_=>0
 | m+1,hm =>
  let prev:=Finset.univ.sum fun j:Fin m =>
   let ej:=gsVec b u' v' (j.1+1) (by omega)
   ⟪ej,gsProj u' v' (b ⟨m,hm⟩)⟫•ej
  let r:=gsProj u' v' (b ⟨m,hm⟩)-prev
  ‖r‖⁻¹•r
lemma exCRF {k:ℕ} {u v:S3 k}
 (e:‖u‖=1) (n:‖v‖=1) (d : |⟪u,v⟫| < 1) :
 ∃ (δ:I),0<δ /\ ∃ (F:S3 k->S3 k->S1 k->S3 k),(∀ u' v',dist u' u<δ->dist v' v<δ->‖u'‖=1->‖v'‖=1 -> |⟪u',v'⟫| < 1 /\ ∃ ι:S1 k →ₗᵢ[I] S3 k,(∀ z,ι z=F u' v' z) /\ LinearMap.range ι.toLinearMap =(span I ({u',v'}:Set (S3 k)))ᗮ) /\ (∀ z:S1 k,ContinuousAt (fun p:S3 k × S3 k=>F p.1 p.2 z) (u,v)):=by
 let qc:=rF u v e n d;let b:Fin (k+1)->S3 k:=fun a=>qc (single a 1)
 let F:S3 k->S3 k->S1 k->S3 k :=
  fun u' v' z=>∑ a:Fin (k+1),z a•gsVec b u' v' (a.1+1) (by omega)
 have T:∀ a:Fin (k+1),⟪u,b a⟫=0:=fun a=>rFiL e n d _;have q5:∀ a:Fin (k+1),⟪v,b a⟫=0:=fun a=>rFiR e n d _;have q0:Orthonormal I b:=(by rw[orthonormal_iff_ite];intro Q Z;dsimp[b];rw[qc.inner_map_map,inner_single_left];simp);have qg:0<‖v-⟪u,v⟫•u‖:=(by have qv:‖v-⟪u,v⟫•u‖^2=1-⟪u,v⟫^2:=(by rw[nS2,n,nSmul,e,m1,sqA,iSR,iComm u v];ring);have h1mc2:0<1-⟪u,v⟫^2:=(by have:=aLM d;nlinarith);nlinarith[nNN (v-⟪u,v⟫•u)]);have A:∀ x:S3 k,ContinuousAt (fun p:S3 k × S3 k=>gsProj p.1 p.2 x) (u,v) :=continuousAt_gsProj qg.ne';have K:∀ a:Fin (k+1),gsProj u v (b a)=b a:=fun a=>by unfold gsProj gsW1;have h1:⟪v-⟪u,v⟫•u,b a⟫=0:=(by rw[iSuL,iSL,q5 a,T a];ring);rw[T a,iSL,h1,m0,zero_smul,zero_smul,sZ,sZ]
 have M:∀ (m:ℕ) (N:m<k+1),gsVec b u v (m+1) (by omega)=b ⟨m,N⟩ /\ ContinuousAt (fun p:S3 k × S3 k=>gsVec b p.1 p.2 (m+1) (by omega)) (u,v):=by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
   intro N
   have q9:(Finset.univ.sum fun j:Fin m =>
    let G:=gsVec b u v (j.1+1) (by omega)
    ⟪G,gsProj u v (b ⟨m,N⟩)⟫•G)=0:=by
    refine sum_eq_zero fun j _=>?_
    have hj:=(ih j.1 j.2 (by omega)).1;rw[hj,K];have q6:(⟨j.1,by omega⟩:Fin (k+1))≠⟨m,N⟩:=(by intro h;exact Nat.ne_of_lt j.2 (cA Fin.val h));dsimp only;rw[orthonormal_iff_ite.mp q0 _ _,if_neg q6,zero_smul]
   have qd:gsProj u v (b ⟨m,N⟩)-(Finset.univ.sum fun j:Fin m =>
    let G:=gsVec b u v (j.1+1) (by omega)
    ⟪G,gsProj u v (b ⟨m,N⟩)⟫•G)=b ⟨m,N⟩:=by
    rw[q9,sZ,K]
   have q3:‖b ⟨m,N⟩‖=1:=q0.1 ⟨m,N⟩;have qw:gsVec b u v (m+1) (by omega)=b ⟨m,N⟩:=by rw[gsVec];dsimp only;rw[qd,q3,inv_one,one_smul]
   have H:ContinuousAt (fun p:S3 k × S3 k =>
    Finset.univ.sum fun j:Fin m =>
     let G:=gsVec b p.1 p.2 (j.1+1) (by omega)
     ⟪G,gsProj p.1 p.2 (b ⟨m,N⟩)⟫•G) (u,v):=by
    refine continuousAt_finset_sum_aux fun j _=>?_
    have qe:=(ih j.1 j.2 (by omega)).2;exact continuousAt_smul_fun (continuousAt_inner_fun qe (A (b ⟨m,N⟩))) qe
   have B:ContinuousAt (fun p:S3 k × S3 k =>
    gsProj p.1 p.2 (b ⟨m,N⟩)-Finset.univ.sum fun j:Fin m =>
     let G:=gsVec b p.1 p.2 (j.1+1) (by omega)
     ⟪G,gsProj p.1 p.2 (b ⟨m,N⟩)⟫•G) (u,v) :=
    (A (b ⟨m,N⟩)).sub H
   have qx:‖gsProj u v (b ⟨m,N⟩)-Finset.univ.sum fun j:Fin m =>
    let G:=gsVec b u v (j.1+1) (by omega)
    ⟪G,gsProj u v (b ⟨m,N⟩)⟫•G‖≠0:=by
    rw[qd,q3];exact one_ne_zero
   refine⟨qw,?_⟩
   have qy:(fun p:S3 k × S3 k=>gsVec b p.1 p.2 (m+1) (by omega)) =(fun p:S3 k × S3 k =>
    ‖gsProj p.1 p.2 (b ⟨m,N⟩)-Finset.univ.sum fun j:Fin m =>
     let G:=gsVec b p.1 p.2 (j.1+1) (by omega)
     ⟪G,gsProj p.1 p.2 (b ⟨m,N⟩)⟫•G‖⁻¹ •
    (gsProj p.1 p.2 (b ⟨m,N⟩)-Finset.univ.sum fun j:Fin m =>
     let G:=gsVec b p.1 p.2 (j.1+1) (by omega)
     ⟪G,gsProj p.1 p.2 (b ⟨m,N⟩)⟫•G)):=funext fun p=>by rw[gsVec]
   rw[qy];exact continuousAt_smul_fun (B.norm.inv₀ qx) B
 have q1:∀ᶠ p:S3 k × S3 k in 𝓝 (u,v),|⟪p.1,p.2⟫| < 1 :=((continuous_abs.comp (continuous_fst.inner continuous_snd)).continuousAt).eventually
  (gt_mem_nhds d)
 have qa:∀ a:Fin (k+1),∀ᶠ p:S3 k × S3 k in 𝓝 (u,v),0<‖gsProj p.1 p.2 (b a)-Finset.univ.sum fun j:Fin a.1 =>
  let G:=gsVec b p.1 p.2 (j.1+1) (by omega)
  ⟪G,gsProj p.1 p.2 (b a)⟫•G‖:=fun a=>by
  have H:ContinuousAt (fun p:S3 k × S3 k =>
   Finset.univ.sum fun j:Fin a.1 =>
    let G:=gsVec b p.1 p.2 (j.1+1) (by omega)
    ⟪G,gsProj p.1 p.2 (b a)⟫•G) (u,v):=by
   refine continuousAt_finset_sum_aux fun j _=>?_
   have qe:=(M j.1 (by omega)).2;exact continuousAt_smul_fun (continuousAt_inner_fun qe (A (b a))) qe
  have B:ContinuousAt (fun p:S3 k × S3 k =>
   ‖gsProj p.1 p.2 (b a)-Finset.univ.sum fun j:Fin a.1 =>
    let G:=gsVec b p.1 p.2 (j.1+1) (by omega)
    ⟪G,gsProj p.1 p.2 (b a)⟫•G‖) (u,v) :=
   ((A (b a)).sub H).norm
  have qk:0<‖gsProj u v (b a)-Finset.univ.sum fun j:Fin a.1 =>
   let G:=gsVec b u v (j.1+1) (by omega)
   ⟪G,gsProj u v (b a)⟫•G‖:=by
   have qh:(Finset.univ.sum fun j:Fin a.1 =>
    let G:=gsVec b u v (j.1+1) (by omega)
    ⟪G,gsProj u v (b a)⟫•G)=0:=by
    refine sum_eq_zero fun j _=>?_
    rw[(M j.1 (by omega)).1,K];have q6:(⟨j.1,by omega⟩:Fin (k+1))≠a:=(by intro h;exact Nat.ne_of_lt j.2 (cA Fin.val h));dsimp only;rw[orthonormal_iff_ite.mp q0 _ _,if_neg q6,zero_smul]
   rw[qh,sZ,K,q0.1 a];exact zLt1
  exact B.eventually (lt_mem_nhds qk)
 have q4:∀ᶠ p:S3 k × S3 k in 𝓝 (u,v),|⟪p.1,p.2⟫| < 1 /\ ∀ a:Fin (k+1),0<‖gsProj p.1 p.2 (b a)-Finset.univ.sum fun j:Fin a.1 =>
  let G:=gsVec b p.1 p.2 (j.1+1) (by omega)
  ⟪G,gsProj p.1 p.2 (b a)⟫•G‖ :=
  q1.and (eventually_all.mpr qa)
 rw[Metric.eventually_nhds_iff] at q4;obtain⟨δ,z8,qq⟩:=q4;refine⟨δ,z8,F,?_,?_⟩
 . intro u' v' hu' hv' hu'n hv'n;have qm:dist (u',v') (u,v)<δ:=max_lt hu' hv';obtain⟨qr,qs⟩:=qq qm;refine⟨qr,?_⟩
   have U:0<‖v'-⟪u',v'⟫•u'‖:=(by have qv:‖v'-⟪u',v'⟫•u'‖^2=1-⟪u',v'⟫^2:=(by rw[nS2,hv'n,nSmul,hu'n,m1,sqA,iSR,iComm u' v'];ring);have h1mc2:0<1-⟪u',v'⟫^2:=(by have:=aLM qr;nlinarith);nlinarith[nNN (v'-⟪u',v'⟫•u')]);have q2:‖gsW1 u' v'‖=1:=(by unfold gsW1;rw[nSmul,aOP (iP U),iMC U.ne']);have O:⟪u',gsW1 u' v'⟫=0:=(by unfold gsW1;rw[iSR,iSuR,iSR,iSelf,hu'n];ring);have J:∀ x,⟪u',gsProj u' v' x⟫=0:=fun x=>(by unfold gsProj;rw[iSuR,iSuR,iSR,iSR,iSelf,hu'n,O];ring);have X:∀ x,⟪gsW1 u' v',gsProj u' v' x⟫=0:=fun x=>(by unfold gsProj;rw[iSuR,iSuR,iSR,iSR,iComm u' (gsW1 u' v'),O,iSelf,q2];ring);have Y:∀ x,⟪v',gsProj u' v' x⟫=0:=fun x=>by have qi:v'=‖v'-⟪u',v'⟫•u'‖•gsW1 u' v'+⟪u',v'⟫•u':=(by unfold gsW1;rw[sSm,mIC U.ne',one_smul,sub_add_cancel]);have h1:=cA (fun y=>⟪y,gsProj u' v' x⟫) qi;rw[iAL,iSL1 (x:=gsW1 u' v'),iSL1 (x:=u'),cTr,cTr,X,J] at h1;linarith
   have w:∀ (m:ℕ) (N:m<k+1),‖gsVec b u' v' (m+1) (by omega)‖=1 /\ ⟪u',gsVec b u' v' (m+1) (by omega)⟫=0 /\ ⟪v',gsVec b u' v' (m+1) (by omega)⟫=0 /\ ∀ (j:ℕ) (hj:j<m),⟪gsVec b u' v' (j+1) (by omega),gsVec b u' v' (m+1) (by omega)⟫=0:=by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
     intro N
     set r:=gsProj u' v' (b ⟨m,N⟩)-Finset.univ.sum fun j:Fin m =>
      let G:=gsVec b u' v' (j.1+1) (by omega)
      ⟪G,gsProj u' v' (b ⟨m,N⟩)⟫•G
     have qz:0<‖r‖:=qs ⟨m,N⟩;have S:gsVec b u' v' (m+1) (by omega)=‖r‖⁻¹•r:=(by rw[gsVec]);refine⟨?_,?_,?_,?_⟩;{rw[S,nSmul,aOP (iP qz),iMC qz.ne']};{rw[S,iSR];have:⟪u',r⟫=0:=(by dsimp[r];rw[iSuR,J,inner_sum];have h0:∑ j:Fin m,⟪u',⟪gsVec b u' v' (j.1+1) (by omega),gsProj u' v' (b ⟨m,N⟩)⟫ •gsVec b u' v' (j.1+1) (by omega)⟫=0 :=sum_eq_zero fun j _=>(by rw[iSR,(ih j.1 j.2 (by omega)).2.1,m0]);rw[h0,sZ]);rw[this,m0]};{rw[S,iSR];have:⟪v',r⟫=0:=(by dsimp[r];rw[iSuR,Y,inner_sum];have h0:∑ j:Fin m,⟪v',⟪gsVec b u' v' (j.1+1) (by omega),gsProj u' v' (b ⟨m,N⟩)⟫ •gsVec b u' v' (j.1+1) (by omega)⟫=0 :=sum_eq_zero fun j _=>(by rw[iSR,(ih j.1 j.2 (by omega)).2.2.1,m0]);rw[h0,sZ]);rw[this,m0]}
     . intro j hj;rw[S,iSR]
       have:⟪gsVec b u' v' (j+1) (by omega),r⟫=0:=by
        dsimp[r];rw[iSuR,inner_sum]
        have qf:∑ l:Fin m,⟪gsVec b u' v' (j+1) (by omega),⟪gsVec b u' v' (l.1+1) (by omega),gsProj u' v' (b ⟨m,N⟩)⟫ •gsVec b u' v' (l.1+1) (by omega)⟫ =⟪gsVec b u' v' (j+1) (by omega),gsProj u' v' (b ⟨m,N⟩)⟫:=by
         rw[Finset.sum_eq_single ⟨j,hj⟩]
         . rw[iSR,iSelf,(ih j hj (by omega)).1,oP,m1]
         . intro l _ hlj;rw[iSR];have q6:l.1≠j:=fun h=>hlj (Fin.ext h);have qn:⟪gsVec b u' v' (j+1) (by omega),gsVec b u' v' (l.1+1) (by omega)⟫=0:=(by rcases lt_or_gt_of_ne q6 with qt | qu;{rw[iComm];exact(ih j hj (by omega)).2.2.2 l.1 qt};{exact(ih l.1 l.2 (by omega)).2.2.2 j qu});rw[qn,m0]
         . intro h;exact absurd (fMU _) h
        rw[qf,sS]
       rw[this,m0]
   let e':Fin (k+1)->S3 k:=fun a=>gsVec b u' v' (a.1+1) (by omega)
   have q8:Orthonormal I e':=by
    rw[orthonormal_iff_ite];intro Q Z
    by_cases qp:Q=Z;{subst qp;rw[if_pos rfl,iSelf,(w Q.1 Q.2).1,oP]}
    . rw[if_neg qp];have q6:Q.1≠Z.1:=fun h=>qp (Fin.ext h)
      rcases lt_or_gt_of_ne q6 with qt | qu;{exact(w Z.1 Z.2).2.2.2 Q.1 qt};{rw[iComm];exact(w Q.1 Q.2).2.2.2 Z.1 qu}
   let ι:S1 k →ₗᵢ[I] S3 k :=
    { toLinearMap :=
       { toFun:=fun z=>∑ a:Fin (k+1),z a•e' a
         map_add':=fun x y=>by simp[add_smul,sum_add_distrib]
         map_smul':=fun r x=>by simp[smul_sum,mul_smul] }
      norm_map':=fun z=>by
       have qv:‖∑ a:Fin (k+1),z a•e' a‖^2=‖z‖^2:=by
        rw[<-iSelf,sum_inner];simp_rw[inner_sum,iSL1,iSR,cTr]
        have z0:∀ a:Fin (k+1),∑ c:Fin (k+1),z a*(z c*⟪e' a,e' c⟫)=(z a)^2:=fun a=>by
         rw[Finset.sum_eq_single a]
         . rw[orthonormal_iff_ite.mp q8 a a,if_pos rfl];ring
         . intro c _ hca;rw[orthonormal_iff_ite.mp q8 a c,if_neg (Ne.symm hca)];ring
         . intro h;exact absurd (fMU a) h
        simp_rw[z0];rw[norm_sq_eq];refine sCg rfl fun a _=>by simp[rNA,sqA]
       change ‖∑ a:Fin (k+1),z a•e' a‖=‖z‖
       nlinarith[nNN (∑ a:Fin (k+1),z a•e' a),nNN z] }
   refine⟨ι,fun _=>rfl,?_⟩
   have z5:LinearMap.range ι.toLinearMap <=(span I ({u',v'}:Set (S3 k)))ᗮ:=by
    rintro _ ⟨z,rfl⟩;rw[mem_orthogonal];intro x hx;rw[mem_span_pair] at hx
    rcases hx with⟨α,β,rfl⟩;have h1:⟪u',ι z⟫=0:=(by change ⟪u',∑ a:Fin (k+1),z a•e' a⟫=0;rw[inner_sum];exact sum_eq_zero fun a _=>by rw[iSR,(w a.1 a.2).2.1,m0]);have h2:⟪v',ι z⟫=0:=(by change ⟪v',∑ a:Fin (k+1),z a•e' a⟫=0;rw[inner_sum];exact sum_eq_zero fun a _=>by rw[iSR,(w a.1 a.2).2.2.1,m0]);rw[iAL,iSL1,iSL,cTr];change α*⟪u',ι z⟫+β*⟪v',ι z⟫=0;rw[h1,h2];ring
   refine eq_of_le_of_finrank_eq z5 ?_
   have z6:finrank I (LinearMap.range ι.toLinearMap)=k+1:=(by rw[finrank_range_of_inj ι.injective,fES]);have z7:LinearIndependent I ![u',v']:=(by rw[Fintype.linearIndependent_iff];intro g hg;have z1:g 0•u'+g 1•v'=0:=(by simpa [Fin.sum_univ_two] using hg);have h1:=cA (fun x=>⟪u',x⟫) z1;have h2:=cA (fun x=>⟪v',x⟫) z1;simp only[iAR,inner_smul_right,inner_zero_right,iSelf,hu'n,hv'n,oP,m1] at h1 h2;have z2:⟪v',u'⟫=⟪u',v'⟫:=iComm u' v';rw[z2] at h2;have h1mc2:0<1-⟪u',v'⟫^2:=(by have:=aLM qr;nlinarith);have qj:g 0=0:=(by have:g 0*(1-⟪u',v'⟫^2)=0:=(by linear_combination h1-⟪u',v'⟫*h2);exact(mul_eq_zero.mp this).resolve_right h1mc2.ne');have z3:g 1=0:=(by linear_combination h2-⟪u',v'⟫*qj);intro i;fin_cases i;exact qj;exact z3);have qb:span I ({u',v'}:Set (S3 k)) =span I (Set.range ![u',v']):=(by congr 1;ext x;simp[or_comm]);have q7:finrank I (span I ({u',v'}:Set (S3 k)))=2:=(by rw[qb,finrank_span_eq_card z7,card_fin]);have z4:=fAFO (span I ({u',v'}:Set (S3 k)));rw[q7,fES] at z4;omega
 . intro z;refine continuousAt_finset_sum_aux fun a _=>?_
   exact continuousAt_smul_fun continuousAt_const (M a.1 a.2).2
lemma cWOff {k:ℕ} {t:I} (d:0<t) (w:t<1)
 (i j:F4 k) (e:i≠j) :
 ContinuousOn (fun U:F4 k->S3 k=>W_off U t i j)
  {U | (∀ l,‖U l‖=1)/\Injective U}:=by
 rw[Metric.continuousOn_iff];intro U ⟨hU,qf⟩ ε pd;have qr:U i≠U j:=fun h=>e (qf h);have z3:⟪U i,U j⟫<1:=(by have qj:0<‖U i-U j‖^2:=sqP (nP (sub_ne_zero.mpr qr));rw[nS2,hU i,hU j] at qj;linarith);have w2:-1<=⟪U i,U j⟫:=by have:=aRI (U i) (U j);rw[hU i,hU j,m1] at this;exact(abs_le.mp this).1
 by_cases qy:⟪U i,U j⟫=-1
 ·
  have p7:∀ᶠ V:F4 k->S3 k in 𝓝 U,1+⟪V i,V j⟫<2*t^2:=(by have w3:Ct (fun V:F4 k->S3 k=>1+⟪V i,V j⟫) :=ctC.add ((continuous_apply i).inner (continuous_apply j));exact w3.continuousAt.eventually (gt_mem_nhds (by dsimp only;rw[qy];nlinarith)));rw[Metric.eventually_nhds_iff] at p7;obtain⟨δ,p2,p3⟩:=p7;refine⟨δ,p2,fun V ⟨hV,_⟩ qg=>?_⟩
  have pm:=p3 qg;have w4:W_off U t i j=0:=(by unfold W_off;rw[if_neg (by rw[qy];norm_num)]);have pn:W_off V t i j=0:=(by unfold W_off;split_ifs with Z;{have h1pc:0<1+⟪V i,V j⟫:=(by linarith[(aLM Z).1]);have pv:1<‖rC (V i) (V j) t‖^2:=(by rw[rCN2 (hV i) (hV j) h1pc t,one_lt_div h1pc];exact pm);have O:((rF (V i) (V j) (hV i) (hV j) Z) ⁻¹' {x:S3 k | rC (V i) (V j) t+x∈plP V t /\ ‖rC (V i) (V j) t+x‖<1})=∅:=(by ext z;simp only[mem_preimage,mem_ofPred_eq,mem_empty_iff_false,iff_false,not_and,not_lt];intro _;have Y:⟪rC (V i) (V j) t,rF (V i) (V j) (hV i) (hV j) Z z⟫=0:=(by rw[rC,iSL1,iAL,cTr,rFiL,rFiR];ring);have qj:‖rC (V i) (V j) t+rF (V i) (V j) (hV i) (hV j) Z z‖^2 =‖rC (V i) (V j) t‖^2+‖z‖^2:=(by rw[nA2,Y,LinearIsometry.norm_map];ring);nlinarith[nNN (rC (V i) (V j) t+rF (V i) (V j) (hV i) (hV j) Z z),sq_nonneg ‖z‖]);have z4:rA V t i j=0:=(by unfold rA;rw[dif_pos ⟨hV i,hV j,Z⟩,O,measure_empty,ENNReal.toReal_zero]);rw[z4,zero_div]};{rfl});rw[w4,pn,dist_self];exact pd
 ·
  have qk : |⟪U i,U j⟫| < 1:=abs_lt.mpr ⟨lLN w2 (Ne.symm qy),z3⟩;obtain⟨B,J,F,K,z1⟩:=exCRF (hU i) (hU j) qk
  have p8:∀ (u:ℕ->F4 k->S3 k),(∀ n,(∀ l,‖u n l‖=1)/\Injective (u n))->Tendsto u atTop (𝓝 U) -> Tendsto (fun n=>W_off (u n) t i j) atTop (𝓝 (W_off U t i j)):=by
   intro u hu qe
   have A:∀ l,Tendsto (fun n=>u n l) atTop (𝓝 (U l)):=fun l =>
    ((continuous_apply l).tendsto U).comp qe
   have M:∀ᶠ n in atTop,dist (u n i) (U i)<B/\dist (u n j) (U j)<B :=((A i).eventually (ball_mem_nhds _ J)).and
    ((A j).eventually (ball_mem_nhds _ J))
   have qb:0<1-⟪U i,U j⟫^2:=(by have:=aLM qk;nlinarith);have qc:Tendsto (fun n=>sqrt (1-⟪u n i,u n j⟫^2)) atTop
    (𝓝 (sqrt (1-⟪U i,U j⟫^2))) :=
    (Real.continuous_sqrt.tendsto _).comp
     (tCN.sub (((A i).inner (A j)).pow 2))
   let S:(F4 k->S3 k)->Set (S1 k):=fun V =>
    {z:S1 k |
     rC (V i) (V j) t+F (V i) (V j) z∈plP V t /\
     ‖rC (V i) (V j) t+F (V i) (V j) z‖<1}
   have q8:∀ V,dist (V i) (U i)<B->dist (V j) (U j)<B -> (∀ l,‖V l‖=1)->MS (S V):=by
    intro V qp qq hV;obtain⟨_,ι,z2,_⟩:=K (V i) (V j) qp qq (hV i) (hV j);have qh:Ct (fun z:S1 k=>F (V i) (V j) z):=(by have:(fun z=>F (V i) (V j) z) = fun z=>ι z:=funext fun z=>(z2 z).symm;rw[this];exact ι.continuous);have w5:S V=(⋂ l:F4 k,{z | ⟪V l,rC (V i) (V j) t+F (V i) (V j) z⟫<=t}) ∩{z | ‖rC (V i) (V j) t+F (V i) (V j) z‖<1}:=(by ext z;simp[S,plP]);rw[w5];refine(MeasurableSet.iInter fun l=>mSL (ctC.inner (ctC.add qh)).measurable msC).inter
     (mSLt (ctC.add qh).norm.measurable msC)
   have qs:∀ V,dist (V i) (U i)<B->dist (V j) (U j)<B -> (∀ l,‖V l‖=1)->S V⊆ball (0:S1 k) 1:=(by intro V qp qq hV z hz;obtain⟨Z,ι,z2,hr⟩:=K (V i) (V j) qp qq (hV i) (hV j);have Y:⟪rC (V i) (V j) t,ι z⟫=0:=(by have q1:ι z∈(span I ({V i,V j}:Set (S3 k)))ᗮ :=hr ▸ ⟨z,rfl⟩;have q2:rC (V i) (V j) t∈span I ({V i,V j}:Set (S3 k)):=(by rw[rC,mem_span_pair];exact ⟨t/(1+⟪V i,V j⟫),t/(1+⟪V i,V j⟫),by rw[smul_add]⟩);exact(mem_orthogonal _ _).mp q1 _ q2);have p6:‖rC (V i) (V j) t+ι z‖<1:=(by rw[z2 z];exact hz.2);have qj:‖rC (V i) (V j) t+ι z‖^2=‖rC (V i) (V j) t‖^2+‖z‖^2:=(by rw[nA2,Y,ι.norm_map];ring);rw[mBl,d0R];nlinarith[nNN z,nNN (rC (V i) (V j) t+ι z),sq_nonneg ‖rC (V i) (V j) t‖]);have q6:∀ V,dist (V i) (U i)<B->dist (V j) (U j)<B -> (∀ l,‖V l‖=1)->rA V t i j=∫ z:S1 k,(S V).indicator (1:S1 k->I) z:=(by intro V qp qq hV;obtain⟨Z,ι,z2,hr⟩:=K (V i) (V j) qp qq (hV i) (hV j);rw[rAEq (hV i) (hV j) Z ι hr,integral_indicator_one (q8 V qp qq hV)];congr 2;ext z;simp[S,z2 z]);obtain⟨_,G,pe,p4⟩:=K (U i) (U j) (by simpa using J) (by simpa using J) (hU i) (hU j)
   have qd:volume {z:S1 k | ‖rC (U i) (U j) t+G z‖=1}=0:=by
    have Y:∀ z,⟪rC (U i) (U j) t,G z⟫=0:=fun z=>by have q1:G z∈(span I ({U i,U j}:Set (S3 k)))ᗮ:=p4 ▸ ⟨z,rfl⟩;have q2:rC (U i) (U j) t∈span I ({U i,U j}:Set (S3 k)):=(by rw[rC,mem_span_pair];exact ⟨t/(1+⟪U i,U j⟫),t/(1+⟪U i,U j⟫),by rw[smul_add]⟩);exact(mem_orthogonal _ _).mp q1 _ q2
    by_cases pu:1<‖rC (U i) (U j) t‖^2
    . have O:{z:S1 k | ‖rC (U i) (U j) t+G z‖=1}=∅:=by
       ext z;simp only[mem_ofPred_eq,mem_empty_iff_false,iff_false];intro h1;have qj:‖rC (U i) (U j) t+G z‖^2=‖rC (U i) (U j) t‖^2+‖z‖^2:=(by rw[nA2,Y z,G.norm_map];ring);nlinarith[sq_nonneg ‖z‖]
      rw[O,measure_empty]
    . let r:=sqrt (1-‖rC (U i) (U j) t‖^2);have p9:{z:S1 k | ‖rC (U i) (U j) t+G z‖=1} ⊆{z:S1 k | ‖z‖=r}:=(by intro z hz;change ‖z‖=r;have pp:‖rC (U i) (U j) t+G z‖=1:=hz;have qj:‖rC (U i) (U j) t+G z‖^2=‖rC (U i) (U j) t‖^2+‖z‖^2:=(by rw[nA2,Y z,G.norm_map];ring);have pt:‖z‖^2=1-‖rC (U i) (U j) t‖^2:=(by rw[pp,oP] at qj;linarith);have pw:r^2=1-‖rC (U i) (U j) t‖^2:=sq_sqrt (by linarith);nlinarith[nNN z,sqrt_nonneg (1-‖rC (U i) (U j) t‖^2)]);exact mMN p9 (vSph0 r)
   have q9:∀ l:F4 k,l≠i->l≠j -> volume {z:S1 k | ⟪U l,rC (U i) (U j) t+G z⟫=t}=0:=by
    intro l T X
    let wl:S1 k :=
     WithLp.toLp 2 (fun a:Fin (k+1)=>⟪U l,G (single a 1)⟫)
    have w6:∀ z,⟪wl,z⟫=⟪U l,G z⟫:=fun z=>by
     have w7:z=∑ a:Fin (k+1),z a•single a 1:=by ext a;simp[Finset.sum_apply,Pi.single_apply]
     conv_rhs=>rw[w7,map_sum]
     rw[inner_sum,inner_apply];refine sCg rfl fun a _=>?_
     rw[map_smul,iSR];dsimp[wl];simp
    by_cases qz:wl=0
    ·
     have w8:U l∈span I ({U i,U j}:Set (S3 k)):=by rw[<-orthogonal_orthogonal (span I ({U i,U j}:Set (S3 k))),<- p4,mem_orthogonal];rintro _ ⟨z,rfl⟩;change ⟪G z,U l⟫=0;rw[iComm,<-w6 z,qz,i0L]
     have pa:⟪U l,rC (U i) (U j) t⟫≠t:=fun hp =>
      no3U (hU i) (hU j) (hU l) qk
       (fun h=>T (qf h)) (fun h=>X (qf h)) w8 d hp
     have O:{z:S1 k | ⟪U l,rC (U i) (U j) t+G z⟫=t}=∅:=(by ext z;simp only[mem_ofPred_eq,mem_empty_iff_false,iff_false];rw[iAR,<-w6 z,qz,i0L,aZ];exact pa);rw[O,measure_empty]
    . have w5:{z:S1 k | ⟪U l,rC (U i) (U j) t+G z⟫=t} ={z:S1 k | ⟪wl,z⟫=t-⟪U l,rC (U i) (U j) t⟫}:=by
       ext z;simp only[mem_ofPred_eq,iAR,<-w6 z];constructor <;> intro h <;> linarith
      rw[w5];exact vHyp0 qz _
   have qa:Tendsto (fun n=>rA (u n) t i j) atTop (𝓝 (rA U t i j)):=by
    rw[q6 U (by simpa using J) (by simpa using J) hU]
    let g:ℕ->S1 k->I:=fun n =>
     if dist (u n i) (U i)<B/\dist (u n j) (U j)<B then
      (S (u n)).indicator (1:S1 k->I)
     else 0
    have z5:(fun n=>rA (u n) t i j) =ᶠ[atTop] (fun n=>∫ z,g n z):=(by filter_upwards [M] with n ⟨h1,h2⟩;rw[q6 (u n) h1 h2 (hu n).1];dsimp[g];rw[if_pos ⟨h1,h2⟩]);refine Tendsto.congr' z5.symm ?_
    refine tendsto_integral_of_dominated_convergence
     (bound:=(ball (0:S1 k) 1).indicator (fun _=>(1:I))) ?_ ?_ ?_ ?_
    . intro n;dsimp[g];split_ifs with h;{exact aSM.indicator (q8 (u n) h.1 h.2 (hu n).1)};{exact aestronglyMeasurable_zero}
    . exact(iII measurableSet_ball).mpr
       (iOC (mBLT (x:=(0:S1 k)) (r:=1)).ne)
    . intro n;refine evF fun z=>?_
      dsimp[g];split_ifs with h
      . by_cases hz:z∈S (u n)
        . simp[hz,qs (u n) h.1 h.2 (hu n).1 hz]
        . simp only[inN hz,abs_zero];exact indicator_nonneg (fun _ _=>zL1) z
      . simp only[Pi.zero_apply,abs_zero];exact indicator_nonneg (fun _ _=>zL1) z
    ·
     have w9:volume ({z:S1 k | ‖rC (U i) (U j) t+G z‖=1} ∪⋃ l∈(uE i).erase j,{z:S1 k | ⟪U l,rC (U i) (U j) t+G z⟫=t})=0:=by
      refine measure_union_null qd (measure_iUnion_null fun l=>measure_iUnion_null fun hl=>?_)
      exact q9 l (nME (mem_of_mem_erase hl))
       (nME hl)
     have pq:∀ᵐ z ∂volume,‖rC (U i) (U j) t+G z‖≠1 /\ ∀ l:F4 k,l≠i->l≠j->⟪U l,rC (U i) (U j) t+G z⟫≠t:=by
      rw[ae_iff];refine mMN (fun z hz=>?_) w9
      simp only[mem_ofPred_eq,not_and,not_forall,not_not] at hz
      by_cases h1:‖rC (U i) (U j) t+G z‖=1;{exact Or.inl h1};{obtain⟨l,T,X,hl⟩:=hz h1;exact Or.inr (mem_biUnion (mEr ⟨X,mEr ⟨T,fMU l⟩⟩) hl)}
     filter_upwards [pq] with z ⟨ph,z7⟩;have qm:Tendsto (fun n=>rC (u n i) (u n j) t) atTop
      (𝓝 (rC (U i) (U j) t)):=by
      unfold rC;have h1pc:1+⟪U i,U j⟫≠0:=(by linarith[(aLM qk).1]);exact(tCN.div (tCN.add ((A i).inner (A j))) h1pc).smul
       ((A i).add (A j))
     have qt:Tendsto (fun n=>F (u n i) (u n j) z) atTop (𝓝 (F (U i) (U j) z)) :=(z1 z).tendsto.comp ((A i).prodMk_nhds (A j));have H:Tendsto (fun n=>rC (u n i) (u n j) t+F (u n i) (u n j) z) atTop
      (𝓝 (rC (U i) (U j) t+F (U i) (U j) z)) :=
      qm.add qt
     have Q:F (U i) (U j) z=G z:=(pe z).symm
     by_cases z0:z∈S U
     . have pc:‖rC (U i) (U j) t+F (U i) (U j) z‖<1:=z0.2
       have p0:∀ l:F4 k,l≠i->l≠j -> ⟪U l,rC (U i) (U j) t+F (U i) (U j) z⟫<t:=fun l T X =>
        lLN (z0.1 l) (by rw[Q];exact z7 l T X)
       have z6:∀ᶠ n in atTop,dist (u n i) (U i)<B/\dist (u n j) (U j)<B/\z∈S (u n):=by
        have h1:∀ᶠ n in atTop,‖rC (u n i) (u n j) t+F (u n i) (u n j) z‖<1 :=(H.norm).eventually (gt_mem_nhds pc);have h2:∀ l:F4 k,l≠i->l≠j -> ∀ᶠ n in atTop,⟪u n l,rC (u n i) (u n j) t+F (u n i) (u n j) z⟫<t := fun l T X=>((A l).inner H).eventually (gt_mem_nhds (p0 l T X))
        have p1:∀ᶠ n in atTop,∀ l:F4 k,l≠i->l≠j -> ⟪u n l,rC (u n i) (u n j) t+F (u n i) (u n j) z⟫<t:=by
         have:=eventually_all.mpr fun l:F4 k =>
          if h:l≠i/\l≠j then
           (h2 l h.1 h.2).mono fun n hn _ _=>hn
          else evF fun _ T X=>absurd ⟨T,X⟩ h
         exact this
        filter_upwards [M,h1,p1] with n ⟨pj,pk⟩ q7 p5;refine⟨pj,pk,?_,q7⟩
        obtain⟨Z,pr,w1,ps⟩:=K (u n i) (u n j) pj pk ((hu n).1 i) ((hu n).1 j);have qi:1+⟪u n i,u n j⟫≠0:=(by linarith[(aLM Z).1]);have q3:pr z∈(span I ({u n i,u n j}:Set (S3 k)))ᗮ :=ps ▸ ⟨z,rfl⟩
        have q4:⟪u n i,F (u n i) (u n j) z⟫=0:=by
         rw[<-w1 z];exact(mem_orthogonal _ _).mp q3 (u n i)
          (subset_span (Set.mem_insert _ _))
        have q5:⟪u n j,F (u n i) (u n j) z⟫=0:=by
         rw[<-w1 z];exact(mem_orthogonal _ _).mp q3 (u n j)
          (subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        intro l
        by_cases T:l=i;{subst T;rw[iAR,inner_ridgeCenter_left ((hu n).1 l) qi t,q4,aZ]}
        . by_cases X:l=j
          . subst X;rw[iAR,inner_ridgeCenter_right ((hu n).1 l) qi t,q5,aZ]
          . exact(p5 l T X).le
       refine tCN.congr' ?_
       filter_upwards [z6] with n ⟨h1,h2,h3⟩;dsimp[g];rw[if_pos ⟨h1,h2⟩];simp[z0,h3]
     ·
      have qu:1<‖rC (U i) (U j) t+F (U i) (U j) z‖ \/ ∃ l:F4 k,l≠i/\l≠j/\t<⟪U l,rC (U i) (U j) t+F (U i) (U j) z⟫:=by
       by_cases q7:‖rC (U i) (U j) t+F (U i) (U j) z‖<1
       . right;have qv:¬ (∀ l:F4 k,⟪U l,rC (U i) (U j) t+F (U i) (U j) z⟫<=t) := fun hP=>z0 ⟨hP,q7⟩;push Not at qv;obtain⟨l,hl⟩:=qv;have h1pc:1+⟪U i,U j⟫≠0:=(by linarith[(aLM qk).1]);have q0:G z∈(span I ({U i,U j}:Set (S3 k)))ᗮ :=p4 ▸ ⟨z,rfl⟩
         have q4:⟪U i,F (U i) (U j) z⟫=0:=by
          rw[Q];exact(mem_orthogonal _ _).mp q0 (U i)
           (subset_span (Set.mem_insert _ _))
         have q5:⟪U j,F (U i) (U j) z⟫=0:=by
          rw[Q];exact(mem_orthogonal _ _).mp q0 (U j)
           (subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
         have T:l≠i:=(by intro h;subst h;rw[iAR,inner_ridgeCenter_left (hU l) h1pc t,q4,aZ] at hl;exact lt_irrefl t hl);have X:l≠j:=(by intro h;subst h;rw[iAR,inner_ridgeCenter_right (hU l) h1pc t,q5,aZ] at hl;exact lt_irrefl t hl);exact ⟨l,T,X,hl⟩
       . left;refine lLN (not_lt.mp q7) ?_
         rw[Q];exact ph.symm
      have qw:∀ᶠ n in atTop,z ∉ S (u n):=(by rcases qu with pf | ⟨l,_,_,pg⟩;{filter_upwards [(H.norm).eventually (lt_mem_nhds pf)] with n hn q1;linarith[q1.2]};{filter_upwards [((A l).inner H).eventually (lt_mem_nhds pg)] with n hn q1;linarith[q1.1 l]});refine tCN.congr' ?_
      filter_upwards [qw] with n hn;dsimp[g];split_ifs <;> simp[z0,hn]
   have w4:W_off U t i j=rA U t i j/sqrt (1-⟪U i,U j⟫^2):=(by unfold W_off;rw[if_pos qk]);have qn:(fun n=>W_off (u n) t i j) =ᶠ[atTop]
    (fun n=>rA (u n) t i j/sqrt (1-⟪u n i,u n j⟫^2)):=by
    filter_upwards [M] with n ⟨h1,h2⟩;obtain⟨Z,_⟩:=K (u n i) (u n j) h1 h2 ((hu n).1 i) ((hu n).1 j);unfold W_off;rw[if_pos Z]
   rw[w4];exact Tendsto.congr' qn.symm (qa.div qc (sqrt_pos.mpr qb).ne')
  by_contra z9;push Not at z9;have qx:∀ n:ℕ,∃ V∈{V:F4 k->S3 k | (∀ l,‖V l‖=1)/\Injective V},dist V U<(n+1:I)⁻¹/\ε<=dist (W_off V t i j) (W_off U t i j) := fun n=>z9 ((n+1:I)⁻¹) (by positivity);choose v hv qg hfar using qx
  have qe:Tendsto v atTop (𝓝 U):=by
   rw[Metric.tendsto_atTop];intro δ p2;obtain⟨N,hN⟩:=exists_nat_one_div_lt p2;refine⟨N,fun n hn=>lt_trans (qg n) ?_⟩
   rw[one_div] at hN;refine lLe ?_ hN
   exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
  have z8:=p8 v hv qe;rw[Metric.tendsto_atTop] at z8;obtain⟨N,hN⟩:=z8 ε pd;exact not_lt.mpr (hfar N) (hN N le_rfl)
def rMp {k:ℕ} (α:I) (z:S2 k):S2 k :=(1+α*z 0)•z
def rMD {k:ℕ} (α:I) (z:S2 k):S2 k →L[I] S2 k :=(1+α*z 0)•ContinuousLinearMap.id I (S2 k) +(α•(proj (𝕜:=I) (0:Fin (k+2)))).smulRight z
lemma rMFDeriv {k:ℕ} (α:I) (z:S2 k) :
 HasFDerivAt (rMp α) (rMD α z) z:=by
 have e:HasFDerivAt (fun w:S2 k=>1+α*w 0)
  (α•proj (𝕜:=I) (0:Fin (k+2))) z:=by
  have d:HasFDerivAt (fun w:S2 k=>w 0)
   (proj (𝕜:=I) (0:Fin (k+2))) z :=
   (proj (𝕜:=I) (0:Fin (k+2))).hasFDerivAt
  have g:=(hasFDerivAt_const (1:I) z).add (d.const_mul α);rwa[zA] at g
 exact e.smul (hasFDerivAt_id z)
lemma rMDet {k:ℕ} (α:I) (z:S2 k) :
 (rMD α z).det=(1+2*α*z 0)*(1+α*z 0)^(k+1):=by
 let b:=basisFun (Fin (k+2)) I;rw[ContinuousLinearMap.det,<-det_toMatrix b.toBasis]
 let M:Matrix (Fin (k+2)) (Fin (k+2)) I :=
  toMatrix b.toBasis b.toBasis (rMD α z).toLinearMap
 have l:∀ i j:Fin (k+2),M i j=(1+α*z 0)*(if i=j then 1 else 0)+α*(if j=0 then 1 else 0)*z i:=(by intro i j;dsimp[M];rw[toMatrix_apply];change (rMD α z (b j)) i=_;have e:(proj (𝕜:=I) (0:Fin (k+2))) (single j (1:I)) = if j=0 then 1 else 0:=(by change (single j (1:I)) 0=_;simp[PiLp.single_apply,eq_comm]);simp only[rMD,add_apply,smul_apply,ContinuousLinearMap.id_apply,ContinuousLinearMap.smulRight_apply,PiLp.add_apply,PiLp.smul_apply,sEM,b,basisFun_apply,e,PiLp.single_apply]);have n:M.IsLowerTriangular:=(by intro i j A;have d:i<j:=A;rw[l i j,if_neg (ne_of_lt d)];have w:j≠0:=(by intro h;rw[h] at d;exact Nat.not_lt_zero i.1 d);rw[if_neg w];ring);rw[Matrix.det_of_isLowerTriangular M n,Fin.prod_univ_succ];have B:M 0 0=1+2*α*z 0:=(by rw[l 0 0];simp;ring);have g:∀ j:Fin (k+1),M j.succ j.succ=1+α*z 0:=fun j=>(by rw[l j.succ j.succ,if_pos rfl,if_neg (Fin.succ_ne_zero j)];ring);rw[B];simp_rw[g,Finset.prod_const,card_univ,card_fin]
lemma rMInj {k:ℕ} {R α:I} (d : |α| * R<1/4) :
 Set.InjOn (rMp α) (ball (0:S2 k) R):=by
 intro z B w F e;rw[mBl,d0R] at B F;have l : |z 0| < R:=lLe (norm_apply_le z 0) B;have G : |w 0| < R:=lLe (norm_apply_le w 0) F;have H:=cA (fun x:S2 k=>x 0) e;simp only[rMp,PiLp.smul_apply,sEM] at H;have g:(z 0-w 0)*(1+α*(z 0+w 0))=0:=(by linarith);have h:0<1+α*(z 0+w 0):=(by have n : |α*(z 0+w 0)| <= |α| * (|z 0| + |w 0|):=(by rw[abM];exact mML (abs_add_le _ _) (abN α));have J : |α| * (|z 0| + |w 0|) <= |α| * (2*R) :=mML (by linarith) (abN α);have K:-(1/2:I)<α*(z 0+w 0):=(by have:=(abs_le.mp (lTr n J)).1;linarith);linarith);have j:z 0=w 0:=sub_eq_zero.mp ((mul_eq_zero.mp g).resolve_right h.ne');have A:0<1+α*z 0:=(by have n : |α*z 0| <= |α| * R:=(by rw[abM];exact mML l.le (abN α));linarith[(abs_le.mp n).1]);unfold rMp at e;rw[j] at e A;exact smul_right_injective (S2 k) (by linarith:1+α*w 0≠0) e
lemma volume_annulus_le {k:ℕ} {R d:I} (h:0<R) (g:0<d) (e:d<=R) :
 (volume (ball (0:S2 k) R \ ball (0:S2 k) d)).toReal <=(k+2:I)*R^(k+1)*(R-d)*(volume (ball (0:S2 k) 1)).toReal:=by
 let Q:=(volume (ball (0:S2 k) 1)).toReal;let z:=ball (0:S2 k) R \ ball (0:S2 k) d;have F:=measure_inter_add_sdiff (μ:=volume) (ball (0:S2 k) R)
  (measurableSet_ball (x:=(0:S2 k)) (ε:=d))
 have A:ball (0:S2 k) d⊆ball (0:S2 k) R :=Metric.ball_subset_ball e;rw[inter_eq_right.mpr A] at F;have l:∀ O:I,0<O -> (volume (ball (0:S2 k) O)).toReal=O^(k+2)*Q:=fun O N=>(by rw[Measure.addHaar_ball volume (0:S2 k) N.le,fES,toReal_mul,tRoR (pow_nonneg N.le _)]);have G:volume (ball (0:S2 k) R)≠⊤ :=(mBLT (x:=(0:S2 k)) (r:=R)).ne;have B:volume (ball (0:S2 k) d)≠⊤ :=(mBLT (x:=(0:S2 k)) (r:=d)).ne;have H:volume z≠⊤:=ntL G (mMn sdiff_subset);have n:(volume z).toReal=(R^(k+2)-d^(k+2))*Q:=(by have S:(volume (ball (0:S2 k) d)).toReal+(volume z).toReal =(volume (ball (0:S2 k) R)).toReal:=(by rw[<-toReal_add B H];exact cA ENNReal.toReal F);rw[l R h,l d g] at S;linarith);rw[show ball (0:S2 k) R \ ball (0:S2 k) d=z from rfl,n]
 have w:R^(k+2)-d^(k+2)<=(k+2:I)*R^(k+1)*(R-d):=by
  have J:R^(k+2)-d^(k+2) =(R-d)*∑ j∈Finset.range (k+2),R^j*d^(k+1-j):=(by rw[mul_comm];simpa [Nat.add_sub_cancel] using (geom_sum₂_mul R d (k+2)).symm);rw[J]
  have K:∑ j∈Finset.range (k+2),R^j*d^(k+1-j) <=(k+2:I)*R^(k+1):=by
   calc ∑ j∈Finset.range (k+2),R^j*d^(k+1-j)
     <= ∑ _∈Finset.range (k+2),R^(k+1):=by
         refine sum_le_sum fun j T=>?_
         have M:j<=k+1:=Nat.lt_succ_iff.mp (Finset.mem_range.mp T)
         calc R^j*d^(k+1-j)
           <= R^j*R^(k+1-j):=mML
               (pow_le_pow_left₀ g.le e _) (pow_nonneg h.le _)
           _ = R^(j+(k+1-j)):=(pow_add R j (k+1-j)).symm
           _ = R^(k+1):=by rw[Nat.add_sub_of_le M]
     _ = (k+2:I)*R^(k+1):=by rw[sum_const,Finset.card_range,nsmul_eq_mul];push_cast;rfl
  nlinarith[sNN e]
 exact mMR w toReal_nonneg
lemma rMPR {k:ℕ} :
 ∃ C₀:I,0<=C₀/\∀ α x:I,|α*x|<=1/4 -> |(1+2*α*x)*(1+α*x)^(k+1)-1-(k+3:I)*(α*x)|<=C₀*(α*x)^2:=by
 suffices h:∀ m:ℕ,∃ C:I,0<=C/\∀ u:I,|u|<=1/4 -> |(1+2*u)*(1+u)^m-1-((m:I)+2)*u|<=C*u^2 by
  obtain⟨C,w,e⟩:=h (k+1);refine⟨C,w,fun α x j=>?_⟩
  have:=e (α*x) j
  push_cast at this ⊢
  rw[show (k:I)+1+2=(k:I)+3 by ring] at this;simpa [mul_assoc] using this
 intro m
 induction m with
 | zero =>
  refine⟨0,le_refl 0,fun u _=>?_⟩
  simp
 | succ m ih =>
  obtain⟨g,z,e⟩:=ih;refine⟨g*(5/4)+((m:I)+2),by positivity,fun u l=>?_⟩
  have d:(1+2*u)*(1+u)^(m+1)-1-((m+1:ℕ)+2:I)*u =((1+2*u)*(1+u)^m-1-((m:I)+2)*u)*(1+u) +((m:I)+2)*u^2:=(by push_cast;ring);rw[d];have n : |1+u|<=5/4:=by have:=abs_le.mp l;rw[abs_le];constructor <;> linarith
  calc |((1+2*u)*(1+u)^m-1-((m:I)+2)*u)*(1+u)+((m:I)+2)*u^2|
    <= |((1+2*u)*(1+u)^m-1-((m:I)+2)*u)*(1+u)| + |((m:I)+2)*u^2| :=abs_add_le _ _
    _ = |(1+2*u)*(1+u)^m-1-((m:I)+2)*u| * |1+u|+((m:I)+2)*u^2:=by rw[abM,aON (show 0<=((m:I)+2)*u^2 by positivity)]
    _ <=(g*u^2)*(5/4)+((m:I)+2)*u^2:=by gcongr;exact e u l
    _ = (g*(5/4)+((m:I)+2))*u^2:=by ring
lemma rDPT {k:ℕ} {R c:I} (g:0<R) (h:0<c)
 {K:Set (S2 k)} (e:MS K)
 (d:K⊆ball (0:S2 k) R) :
 Tendsto (fun ε:I =>
  ε⁻¹*((∫ z in K,(1+2*(ε*c/R^2)*z 0)*(1+(ε*c/R^2)*z 0)^(k+1)) - (volume K).toReal)) (𝓝[≠] 0)
  (𝓝 (((k+3:I)*c/R^2)*∫ z in K,z 0)):=by
 have M:volume K≠⊤ :=ntL (mBLT (x:=(0:S2 k)) (r:=R)).ne (mMn d);let L:=((k+3:I)*c/R^2)*∫ z in K,z 0;have q0:(volume K).toReal=∫ _ in K,(1:I):=(by simp[mRD]);obtain⟨j,q8,Y⟩:=rMPR (k:=k);rw[Metric.tendsto_nhds];intro δ q7;have q4:0<R/(4*c):=(by positivity);let B:I:=j*(c/R)^2*(volume K).toReal;have q5:0<=B:=(by positivity);let η:I:=min (R/(4*c)) (δ/(B+1));have Q:0<η:=lt_min q4 (dPs q7 (by linarith));refine mem_of_superset (inter_mem_nhdsWithin _ (ball_mem_nhds (0:I) Q)) ?_
 intro ε ⟨Z,O⟩;rw[mem_ofPred_eq];have A:ε≠0:=Z;have N : |ε| < η:=(by simpa [mBl,dist_eq] using O);have S : |ε| < R/(4*c):=lLL N (min_le_left _ _);have T : |ε| < δ/(B+1):=lLL N (min_le_right _ _);set α:=ε*c/R^2
 have U:IntegrableOn (fun z:S2 k =>
  (1+2*α*z 0)*(1+α*z 0)^(k+1)) K volume:=by
  have q1:Ct (fun z:S2 k=>(1+2*α*z 0)*(1+α*z 0)^(k+1)):=by
   have h0:Ct (fun z:S2 k=>z 0) :=(proj (𝕜:=I) (0:Fin (k+2))).continuous;exact(ctC.add (ctC.mul h0)).mul
    ((ctC.add (ctC.mul h0)).pow (k+1))
  exact(q1.continuousOn.integrableOn_compact (isCompact_closedBall (0:S2 k) R)).mono_set
   (d.trans ball_subset_closedBall)
 have l:IntegrableOn (fun _:S2 k=>(1:I)) K volume :=iOC M;have X:IntegrableOn (fun z:S2 k=>z 0) K volume :=(((proj (𝕜:=I) (0:Fin (k+2))).continuous).continuousOn.integrableOn_compact (isCompact_closedBall (0:S2 k) R)).mono_set
  (d.trans ball_subset_closedBall)
 have n:IntegrableOn (fun z:S2 k =>
  (1+2*α*z 0)*(1+α*z 0)^(k+1)-1) K volume:=U.sub l
 have w:IntegrableOn (fun z:S2 k=>(k+3:I)*(α*z 0)) K volume:=(by have:(fun z:S2 k=>(k+3:I)*(α*z 0)) = fun z=>((k+3:I)*α)*z 0:=funext fun z=>(by ring);rw[this];exact X.const_mul _);have J:ε⁻¹*((∫ z in K,(1+2*α*z 0)*(1+α*z 0)^(k+1))-(volume K).toReal)-L =ε⁻¹*∫ z in K,((1+2*α*z 0)*(1+α*z 0)^(k+1)-1-(k+3:I)*(α*z 0)):=(by rw[q0,<-integral_sub U l];have q2:L=ε⁻¹*∫ z in K,(k+3:I)*(α*z 0):=(by dsimp[L,α];have:(fun z:S2 k=>(k+3:I)*(ε*c/R^2*z 0)) = fun z=>((k+3:I)*(ε*c/R^2))*z 0:=funext fun z=>(by ring);rw[this,integral_const_mul];field_simp[A,g.ne']);rw[q2,<-mul_sub,<-integral_sub n w]);rw[dist_eq,J,abM,abs_inv]
 have F : |∫ z in K,((1+2*α*z 0)*(1+α*z 0)^(k+1)-1-(k+3:I)*(α*z 0))| <=∫ z in K,j*(|ε| * c/R)^2:=by
  calc |∫ z in K,((1+2*α*z 0)*(1+α*z 0)^(k+1)-1-(k+3:I)*(α*z 0))|
    <= ∫ z in K,|(1+2*α*z 0)*(1+α*z 0)^(k+1)-1-(k+3:I)*(α*z 0)| :=abs_integral_le_integral_abs
    _ <=∫ z in K,j*(|ε| * c/R)^2:=by
        refine setIntegral_mono_on (n.sub w).abs (iOC M) e fun z hz=>?_
        have q9 : |z 0|<=R:=lTr (norm_apply_le z 0)
          (show ‖z‖<R by simpa [mBl] using d hz).le
        have q6 : |α*z 0| <= |ε| * c/R:=by
          dsimp[α];rw[abM,abs_div,abM,aOP h,aOP (sqP g)]
          calc |ε| * c/R^2 * |z 0| <= |ε| * c/R^2*R:=by gcongr
            _ = |ε| * c/R:=by field_simp[g.ne']
        have q3 : |α*z 0|<=1/4:=by
          have h1 : |ε| * c<R/4:=by have:=(lt_div_iff₀ (by positivity:(0:I)<4*c)).mp S;linarith
          calc |α*z 0| <= |ε| * c/R:=q6
            _ <=(R/4)/R:=by gcongr
            _ = 1/4:=by field_simp[g.ne']
        calc |(1+2*α*z 0)*(1+α*z 0)^(k+1)-1-(k+3:I)*(α*z 0)|
          <= j*(α*z 0)^2:=Y α (z 0) q3
          _ = j * |α*z 0|^2:=by rw[sqA]
          _ <=j*(|ε| * c/R)^2:=by gcongr
 have G:∫ _ in K,j*(|ε| * c/R)^2=B*ε^2:=(by rw[setIntegral_const,sEM,mRD];dsimp[B];rw[mul_div_assoc,mul_pow,sqA];ring);rw[G] at F;have H:0 < |ε|:=abs_pos.mpr A
 calc |ε|⁻¹ * |∫ z in K,((1+2*α*z 0)*(1+α*z 0)^(k+1)-1-(k+3:I)*(α*z 0))|
   <= |ε|⁻¹*(B*ε^2):=mML F (iP H).le
   _ = B * |ε|:=by rw[<-sqA ε];field_simp[H.ne']
   _ <=(B+1) * |ε|:=by nlinarith
   _ < (B+1)*(δ/(B+1)):=mul_lt_mul_of_pos_left T (by linarith)
   _ = δ:=mul_div_cancel₀ δ (by linarith)
lemma rDDA {k:ℕ} {R c:I} (d:0<R) (l:0<c)
 {C:Set (S2 k)} (e:MS C)
 (j:∀ z∈C,∀ r:I,0<r->r•z∈C) :
 HasDerivAt (fun ε:I=>(volume {z∈C | ‖z-(ε*c)•single (0:Fin (k+2)) 1‖<R}).toReal)
  (((k+3:I)*c/R^2)*∫ z in C∩ball (0:S2 k) R,z 0) 0:=by
 let e0:S2 k:=single 0 1;have J:‖e0‖=1:=(by simp[e0]);have X:∀ z:S2 k,⟪e0,z⟫=z 0:=fun z=>(by dsimp[e0];rw[inner_single_left];simp);let K:Set (S2 k):=C∩ball 0 R;have w:MS K:=e.inter measurableSet_ball;have qy:volume K≠⊤ :=ntL (mBLT (x:=(0:S2 k)) (r:=R)).ne
  (mMn inter_subset_right)
 let Q:I->Set (S2 k):=fun ε=>{z∈C | ‖z-(ε*c)•e0‖<R}
 have p0:∀ ε,MS (Q ε):=fun ε =>
  e.inter (mSLt (ctI.sub ctC).norm.measurable msC)
 have p1:∀ ε:I,|ε| < R/(4*c) -> (volume (rMp (ε*c/R^2) '' K)).toReal =∫ z in K,(1+2*(ε*c/R^2)*z 0)*(1+(ε*c/R^2)*z 0)^(k+1):=by
  intro ε w9;set α:=ε*c/R^2
  have S : |α| * R<1/4:=by
   dsimp[α];rw[abs_div,abM,aOP l,aOP (sqP d)];have N : |ε| * c<R/4:=by have:=(lt_div_iff₀ (by positivity:(0:I)<4*c)).mp w9;linarith
   calc |ε| * c/R^2*R=(|ε| * c)/R:=by field_simp[d.ne']
     _ < (R/4)/R:=div_lt_div_of_pos_right N d
     _ = 1/4:=by field_simp[d.ne']
  have p2:Set.InjOn (rMp α) K:=(rMInj S).mono inter_subset_right
  have qq:∀ z∈K,HasFDerivWithinAt (rMp α) (rMD α z) K z:=fun z _ =>
   (rMFDeriv α z).hasFDerivWithinAt
  have p3:=MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image volume w qq p2;rw[<-p3]
  have q6:∀ z∈K,|(rMD α z).det|=(1+2*α*z 0)*(1+α*z 0)^(k+1):=fun z hz=>by
   rw[rMDet];have qc : |z 0| < R:=lLe (norm_apply_le z 0) (by simpa [mBl] using hz.2)
   have N : |α*z 0| < 1/4:=by
    rw[abM];calc |α| * |z 0| <= |α| * R:=mML qc.le (abN α)
     _ < 1/4:=S
   have qr:0<1+2*α*z 0:=(by linarith[(aLM N).1]);have q5:0<1+α*z 0:=(by linarith[(aLM N).1]);exact aOP (mPs qr (pow_pos q5 _))
  have qs:∀ z∈K,0<=(1+2*α*z 0)*(1+α*z 0)^(k+1):=fun z hz=>by rw[<-q6 z hz];exact abN _
  have p4:IntegrableOn (fun z:S2 k =>
   (1+2*α*z 0)*(1+α*z 0)^(k+1)) K volume:=by
   have z6:Ct (fun z:S2 k =>
    (1+2*α*z 0)*(1+α*z 0)^(k+1)):=by
    have h0:Ct (fun z:S2 k=>z 0) :=(proj (𝕜:=I) (0:Fin (k+2))).continuous;exact(ctC.add (ctC.mul h0)).mul
     ((ctC.add (ctC.mul h0)).pow (k+1))
   exact(z6.continuousOn.integrableOn_compact (isCompact_closedBall (0:S2 k) R)).mono_set
    (inter_subset_right.trans ball_subset_closedBall)
  have qg:∫⁻ z in K,ofReal |(rMD α z).det| =∫⁻ z in K,ofReal ((1+2*α*z 0)*(1+α*z 0)^(k+1)) :=setLIntegral_congr_fun w fun z hz=>(by rw[q6 z hz]);rw[qg,<-integral_eq_lintegral_of_nonneg_ae]
  . exact(ae_restrict_iff' w).mpr (evF qs)
  . exact p4.aestronglyMeasurable
 have qh:∃ M:I,0<=M/\∀ ε:I,|ε| < R/(4*c) -> |(volume (Q ε)).toReal-(volume (rMp (ε*c/R^2) '' K)).toReal|<=M*ε^2:=by
  let V1:=(volume (ball (0:S2 k) 1)).toReal;let M:I:=2^(k+2)*(k+2:I)*R^(k+1)*(2*c^2/R)*V1;refine⟨M,by positivity,fun ε w9=>?_⟩
  set α:=ε*c/R^2;have qt : |ε| * c<R/4:=by have:=(lt_div_iff₀ (by positivity:(0:I)<4*c)).mp w9;linarith
  have S : |α| * R<1/4:=by
   dsimp[α];rw[abs_div,abM,aOP l,aOP (sqP d)]
   calc |ε| * c/R^2*R = |ε| * c/R:=by field_simp[d.ne']
     _ < (R/4)/R:=div_lt_div_of_pos_right qt d
     _ = 1/4:=by field_simp[d.ne']
  have z7:Q ε \ {0}⊆rMp α '' K:=by intro z ⟨⟨pr,hzB⟩,qc⟩;have G:0<‖z‖:=nP qc;let r:=‖z‖;let n:S2 k:=r⁻¹•z;have B:‖n‖=1:=(by rw[nSmul,aOP (iP G),iMC G.ne']);have qu:z=r•n:=(by dsimp[n,r];rw[sSm,mIC G.ne',one_smul]);have H : |n 0|<=1:=(by have:=norm_apply_le n 0;rwa[B] at this);have pw:‖z-(ε*c)•e0‖^2=(r-ε*c*n 0)^2+(ε*c)^2*(1-(n 0)^2):=(by rw[nS2,nSmul,J,m1,sqA,iSR,iComm e0 z,X z];have qz:z 0=r*n 0:=(by rw[qu];rfl);rw[qz];change r^2-2*(ε*c*(r*n 0))+(ε*c)^2=_;ring);have pj:0<=1-(n 0)^2:=(by have:=abs_le.mp H;nlinarith);have z8:r<R+ε*c*n 0:=(by have N:(r-ε*c*n 0)^2<R^2:=(by have:‖z-(ε*c)•e0‖^2<R^2:=(by nlinarith[nNN (z-(ε*c)•e0)]);nlinarith[sq_nonneg (ε*c)]);have h2:=aLM (sq_lt_sq.mp N);rw[aOP d] at h2;linarith[h2.2]);let g:I->I:=fun s=>(1+α*n 0*s)*s;have qv:ContinuousOn g (Icc 0 R):=(by fun_prop);have pk:g 0=0:=(by simp[g]);have pm:g R=R+ε*c*n 0:=(by dsimp[g,α];field_simp[d.ne']);have qi:r∈Ioo (g 0) (g R):=⟨by rw[pk];exact G,by rw[pm];exact z8⟩;obtain⟨s,⟨pf,pt⟩,pu⟩:=intermediate_value_Ioo d.le qv qi;refine⟨s•n,⟨?_,?_⟩,?_⟩;{have:s•n=(s/r)•z:=(by dsimp[n];rw[sSm];congr 1);rw[this];exact j z pr (s/r) (dPs pf G)};{rw[mBl,d0R,nSmul,aOP pf,B,m1];exact pt};{unfold rMp;have z9:(s•n) 0=s*n 0:=rfl;rw[z9,sSm];have:(1+α*(s*n 0))*s=g s:=(by dsimp[g];ring);rw[this,pu,<-qu]}
  have pg:ε^2*c^2<R^2/16:=(by have p5:(|ε| * c)^2<(R/4)^2:=pow_lt_pow_left₀ qt (by positivity) tN0;rw[mul_pow,sqA] at p5;linarith);let r':I:=R-2*ε^2*c^2/R;have qw:0<r':=(by dsimp[r'];have h2:2*ε^2*c^2/R<R/8:=(by rw[div_lt_div_iff₀ d (by norm_num:(0:I)<8)];linarith);linarith);have z0:r'<=R:=by dsimp[r'];linarith[show 0<=2*ε^2*c^2/R by positivity]
  have w1:rMp α '' K \ Q ε⊆rMp α '' (ball 0 R \ ball 0 r'):=by
   rintro _ ⟨⟨y,⟨pd,z1⟩,rfl⟩,pe⟩;refine⟨y,⟨z1,?_⟩,rfl⟩
   intro z5;apply pe;rw[mBl,d0R] at z1 z5
   by_cases pa:y=0
   . subst pa;rw[rMp,smul_zero];refine⟨pd,?_⟩
     simp only[zero_sub,norm_neg,nSmul,abM,aOP l,J,m1];linarith
   . have T:0<‖y‖:=nP pa;let s:=‖y‖;let n:S2 k:=s⁻¹•y;have B:‖n‖=1:=(by rw[nSmul,aOP (iP T),iMC T.ne']);have H : |n 0|<=1:=(by have:=norm_apply_le n 0;rwa[B] at this);have qf:y 0=s*n 0:=(by have w2:y=s•n:=(by dsimp[n,s];rw[sSm,mIC T.ne',one_smul]);rw[w2];rfl);have q1:0<1+α*y 0:=(by have : |α*y 0| < 1/4:=(by rw[abM];exact lLe (mML (lTr (norm_apply_le y 0) z1.le) (abN α)) S);linarith[(aLM this).1]);refine⟨j y pd (1+α*y 0) q1,?_⟩
     have q2:‖rMp α y‖=s+ε*c*n 0*(s^2/R^2):=(by unfold rMp;rw[nSmul,aOP q1,qf];dsimp[α,s];field_simp[d.ne']);have qd:⟪e0,rMp α y⟫=‖rMp α y‖*n 0:=(by rw[X,q2];unfold rMp;rw[PiLp.smul_apply,sEM,qf];dsimp[α,s];field_simp[d.ne']);have qj:‖rMp α y-(ε*c)•e0‖^2 =(‖rMp α y‖-ε*c*n 0)^2+(ε*c)^2*(1-(n 0)^2):=by rw[nS2,nSmul,J,m1,sqA,iSR,iComm e0 (rMp α y),qd];ring
     have q7 : |‖rMp α y‖-ε*c*n 0| < R-ε^2*c^2/R:=by
      have qk:‖rMp α y‖-ε*c*n 0=s-ε*c*n 0*(1-s^2/R^2):=(by rw[q2];ring);have p6:s<R:=z1;have z3:0<=1-s^2/R^2:=(by have:s^2<=R^2:=(by nlinarith[T]);rw[sub_nonneg,div_le_one (sqP d)];exact this);have qx:1-s^2/R^2<=2*(R-s)/R:=by have N:1-s^2/R^2=(R-s)*(R+s)/R^2:=(by field_simp[d.ne'];ring);rw[N,div_le_div_iff₀ (sqP d) d];have qm:0<=(R-s)*R:=mNN (by linarith) d.le;have pv:(R-s)*R*(R+s)<=(R-s)*R*(2*R) :=mML (by linarith) qm;linarith
      have w3 : |ε*c*n 0*(1-s^2/R^2)|<=(1/2)*(R-s):=by
       rw[abM,abM,abM,aOP l,aON z3]
       have N : |ε| * c * |n 0|<=R/4:=by
        calc |ε| * c * |n 0| <= |ε| * c*1:=mML H (by positivity)
          _ = |ε| * c:=m1 _
          _ <=R/4:=qt.le
       calc |ε| * c * |n 0| * (1-s^2/R^2)
         <= (R/4)*(2*(R-s)/R):=mul_le_mul N qx z3 (by positivity)
         _ = (1/2)*(R-s):=by field_simp[d.ne'];ring
      have pn:‖rMp α y‖-ε*c*n 0<R-ε^2*c^2/R:=by rw[qk];have px:-(1/2*(R-s))<=ε*c*n 0*(1-s^2/R^2):=(abs_le.mp w3).1;have py:2*(ε^2*c^2/R)<R-s:=(by have:2*(ε^2*c^2/R)=2*ε^2*c^2/R:=(by ring);dsimp[r',s] at z5;linarith);linarith
      have pp:-(R-ε^2*c^2/R)<‖rMp α y‖-ε*c*n 0:=by
       have N : |ε*c*n 0|<=R/4:=by
        rw[abM,abM,aOP l]
        calc |ε| * c * |n 0| <= |ε| * c*1:=mML H (by positivity)
          _ <=R/4:=by linarith
       have h2:ε^2*c^2/R<R/16:=(by rw[div_lt_div_iff₀ d (by norm_num:(0:I)<16)];linarith);have pz:=(abs_le.mp N).2;linarith[nNN (rMp α y)]
      exact abs_lt.mpr ⟨pp,pn⟩
     have ph:‖rMp α y-(ε*c)•e0‖^2<R^2:=by
      rw[qj];have w4:0<=R-ε^2*c^2/R:=(by have h2:ε^2*c^2/R<R/16:=(by rw[div_lt_div_iff₀ d (by norm_num:(0:I)<16)];linarith);linarith);have N:(‖rMp α y‖-ε*c*n 0)^2<(R-ε^2*c^2/R)^2:=(by rw[<-sqA];exact pow_lt_pow_left₀ q7 (abN _) tN0);have h2:(R-ε^2*c^2/R)^2=R^2-2*ε^2*c^2+(ε^2*c^2/R)^2:=by field_simp[d.ne'];ring
      have h3:(ε^2*c^2/R)^2<=ε^2*c^2:=by
       rw[div_pow,div_le_iff₀ (sqP d)];have qs:0<=ε^2*c^2:=by positivity
       calc (ε^2*c^2)^2=(ε^2*c^2)*(ε^2*c^2):=sq _
         _ <=(ε^2*c^2)*R^2:=mML (by linarith) qs
      have h4:(ε*c)^2*(1-(n 0)^2)<=ε^2*c^2:=by
       have h5:(ε*c)^2=ε^2*c^2:=mul_pow ε c 2;rw[h5];have h6:1-(n 0)^2<=1:=(by linarith[sq_nonneg (n 0)]);have qs:0<=ε^2*c^2:=by positivity
       calc ε^2*c^2*(1-(n 0)^2)<=ε^2*c^2*1:=mML h6 qs
         _ = ε^2*c^2:=m1 _
      linarith
     have w5:‖rMp α y-(ε*c)•e0‖<R:=(by by_contra pc;push Not at pc;have:R^2<=‖rMp α y-(ε*c)•e0‖^2:=pow_le_pow_left₀ d.le pc 2;linarith);exact w5
  have q8:volume (Q ε)<=volume (rMp α '' K):=by
   calc volume (Q ε)=volume (Q ε \ {0}):=by
         symm;exact measure_sdiff_null (measure_singleton 0)
     _ <=volume (rMp α '' K):=mMn z7
  have q3:volume (rMp α '' K)≠⊤:=by
   have qq:∀ z∈K,HasFDerivWithinAt (rMp α) (rMD α z) K z:=fun z _ =>
    (rMFDeriv α z).hasFDerivWithinAt
   rw[<-MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image volume w qq ((rMInj S).mono inter_subset_right)]
   have w6:∀ z∈K,ofReal |(rMD α z).det|<=ofReal (2^(k+2)):=fun z hz=>by
    refine oRL ?_
    rw[rMDet];have qc : |z 0| < R:=lLe (norm_apply_le z 0) (by simpa [mBl] using hz.2);have N : |α*z 0| < 1/4:=(by rw[abM];exact lLe (mML qc.le (abN α)) S);have qr:0<1+2*α*z 0:=(by linarith[(aLM N).1]);have q5:0<1+α*z 0:=(by linarith[(aLM N).1]);rw[aOP (mPs qr (pow_pos q5 _))]
    calc (1+2*α*z 0)*(1+α*z 0)^(k+1)
      <= 2*2^(k+1):=mul_le_mul (by linarith[(aLM N).2])
          (pow_le_pow_left₀ q5.le (by linarith[(aLM N).2]) _) (pow_nonneg q5.le _) (by norm_num)
      _ = 2^(k+2):=by ring
   have p7:=setLIntegral_mono' (μ:=volume) w w6;rw[setLIntegral_const] at p7;exact ntL (ENNReal.mul_ne_top ofReal_ne_top qy) p7
  have q9:volume (Q ε)≠⊤:=ntL q3 q8;let A:=ball (0:S2 k) R \ ball (0:S2 k) r';have Y:MS A:=measurableSet_ball.diff measurableSet_ball
  have q4:volume (rMp α '' A)<=ofReal (2^(k+2))*volume A:=by
   have qq:∀ z∈A,HasFDerivWithinAt (rMp α) (rMD α z) A z:=fun z _ =>
    (rMFDeriv α z).hasFDerivWithinAt
   rw[<-MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image volume Y qq ((rMInj S).mono sdiff_subset)]
   have w6:∀ z∈A,ofReal |(rMD α z).det|<=ofReal (2^(k+2)):=fun z hz=>by
    refine oRL ?_
    rw[rMDet];have qc : |z 0| < R:=lLe (norm_apply_le z 0) (by simpa [mBl] using hz.1);have N : |α*z 0| < 1/4:=(by rw[abM];exact lLe (mML qc.le (abN α)) S);have qr:0<1+2*α*z 0:=(by linarith[(aLM N).1]);have q5:0<1+α*z 0:=(by linarith[(aLM N).1]);rw[aOP (mPs qr (pow_pos q5 _))]
    calc (1+2*α*z 0)*(1+α*z 0)^(k+1)
      <= 2*2^(k+1):=mul_le_mul (by linarith[(aLM N).2])
          (pow_le_pow_left₀ q5.le (by linarith[(aLM N).2]) _) (pow_nonneg q5.le _) (by norm_num)
      _ = 2^(k+2):=by ring
   calc ∫⁻ z in A,ofReal |(rMD α z).det|
     <= ∫⁻ _ in A,ofReal (2^(k+2)):=setLIntegral_mono' Y w6
     _ = ofReal (2^(k+2))*volume A:=setLIntegral_const _ _
  have qe:(volume A).toReal<=(k+2:I)*R^(k+1)*(R-r')*V1 :=volume_annulus_le d qw z0
  have qn:(volume (rMp α '' K)).toReal-(volume (Q ε)).toReal <=(volume (rMp α '' A)).toReal:=by
   have N:volume (rMp α '' K)<=volume (Q ε)+volume (rMp α '' A):=by
    have p8:rMp α '' K⊆Q ε∪(rMp α '' K \ Q ε):=fun z hz=>by by_cases h:z∈Q ε;exact Or.inl h;exact Or.inr ⟨hz,h⟩
    calc volume (rMp α '' K)
      <= volume (Q ε∪(rMp α '' K \ Q ε)):=mMn p8
      _ <=volume (Q ε)+volume (rMp α '' K \ Q ε):=measure_union_le _ _
      _ <=volume (Q ε)+volume (rMp α '' A):=add_le_add le_rfl (mMn w1)
   have F:volume (rMp α '' A)≠⊤ :=ntL (ENNReal.mul_ne_top ofReal_ne_top (ntL (mBLT (x:=(0:S2 k)) (r:=R)).ne (mMn sdiff_subset))) q4;have h2:=toReal_mono (ENNReal.add_ne_top.mpr ⟨q9,F⟩) N;rw[toReal_add q9 F] at h2;linarith
  have q0:(volume (Q ε)).toReal<=(volume (rMp α '' K)).toReal :=toReal_mono q3 q8;rw[abs_of_nonpos (sub_nonpos.mpr q0),neg_sub];have F:volume A≠⊤ :=ntL (mBLT (x:=(0:S2 k)) (r:=R)).ne
   (mMn sdiff_subset)
  have Z:(volume (rMp α '' A)).toReal<=2^(k+2)*(volume A).toReal:=(by have N:=toReal_mono (ENNReal.mul_ne_top ofReal_ne_top F) q4;rwa[toReal_mul,tRoR (by positivity)] at N);have w7:R-r'=(2*c^2/R)*ε^2:=by dsimp[r'];ring
  calc (volume (rMp α '' K)).toReal-(volume (Q ε)).toReal
    <= (volume (rMp α '' A)).toReal:=qn
    _ <=2^(k+2)*(volume A).toReal:=Z
    _ <=2^(k+2)*((k+2:I)*R^(k+1)*(R-r')*V1) :=mML qe (by positivity)
    _ = M*ε^2:=by dsimp[M];rw[w7];ring
 rw[hasDerivAt_iff_tendsto_slope_zero];have p9:Q 0=K:=(by ext z;simp[Q,K,mBl]);change Tendsto (fun t:I=>t⁻¹•((volume (Q (0+t))).toReal-(volume (Q 0)).toReal))
  (𝓝[≠] 0) (𝓝 _)
 simp only[zA,p9];have qa:=rDPT d l w (inter_subset_right:K⊆ball 0 R);obtain⟨M,hM,qp⟩:=qh
 have w8:Tendsto (fun ε:I =>
  ε⁻¹*((volume (Q ε)).toReal-(volume (rMp (ε*c/R^2) '' K)).toReal)) (𝓝[≠] 0) (𝓝 0):=by
  rw[Metric.tendsto_nhds];intro δ ps;let η:=min (R/(4*c)) (δ/(M+1));have pq:0<η:=lt_min (by positivity) (dPs ps (by linarith));refine mem_of_superset (inter_mem_nhdsWithin _ (ball_mem_nhds (0:I) pq)) ?_
  intro ε ⟨z2,O⟩;rw[mem_ofPred_eq];have U : |ε| < η:=(by simpa [mBl,dist_eq] using O);have qb:0 < |ε|:=abs_pos.mpr z2;rw[dist_eq,sZ,abM,abs_inv]
  calc |ε|⁻¹ * |(volume (Q ε)).toReal-(volume (rMp (ε*c/R^2) '' K)).toReal|
    <= |ε|⁻¹*(M*ε^2):=mML
        (qp ε (lLL U (min_le_left _ _))) (iP qb).le
    _ = M * |ε|:=by rw[<-sqA ε];field_simp[qb.ne']
    _ <=(M+1) * |ε|:=by nlinarith
    _ < (M+1)*(δ/(M+1)):=mul_lt_mul_of_pos_left (lLL U (min_le_right _ _)) (by linarith)
    _ = δ:=mul_div_cancel₀ δ (by linarith)
 have z4:=qa.add w8;rw[aZ] at z4;refine z4.congr' ?_
 refine mem_of_superset (inter_mem_nhdsWithin _ (ball_mem_nhds (0:I) (by positivity:0<R/(4*c)))) ?_
 intro ε ⟨_,O⟩;rw[mem_ofPred_eq];have U : |ε| < R/(4*c):=(by simpa [mBl,dist_eq] using O);dsimp only;rw[<-p1 ε U];simp only[sEM];ring
lemma rDD {k:ℕ} {R:I} (g:0<R) (v:S2 k)
 {C:Set (S2 k)} (d:MS C)
 (e:∀ z∈C,∀ r:I,0<r->r•z∈C) :
 HasDerivAt (fun ε:I=>(volume {z∈C | ‖z-ε•v‖<R}).toReal)
  (((k+3:I)/R^2)*∫ z in C∩ball (0:S2 k) R,⟪v,z⟫) 0:=by
 by_cases T:v=0;{subst T;have H:(fun ε:I=>(volume {z∈C | ‖z-ε•(0:S2 k)‖<R}).toReal) = fun _=>(volume {z∈C | ‖z‖<R}).toReal:=(by ext ε;simp);rw[H];simpa using hasDerivAt_const (0:I) (volume {z∈C | ‖z‖<R}).toReal}
 . have O:0<‖v‖:=nP T;let u:S2 k:=‖v‖⁻¹•v;have U:‖u‖=1:=(by rw[nSmul,aOP (iP O),iMC O.ne']);let K:S2 k:=single 0 1;have S:‖K‖=1:=(by simp[K]);obtain⟨Q,X⟩:=exLI1 S U;let G:Set (S2 k):=Q ⁻¹' C;have j:MS G:=Q.continuous.measurable d;have l:∀ z∈G,∀ r:I,0<r->r•z∈G:=fun z Y r Z=>(by change Q (r•z)∈C;rw[map_smul];exact e (Q z) Y r Z);have M:=rDDA g O j l;have n:v=‖v‖•Q K:=(by rw[X];dsimp[u];rw[sSm,mIC O.ne',one_smul]);have w:∀ ε:I,(volume {z∈C | ‖z-ε•v‖<R}).toReal =(volume {z∈G | ‖z-(ε*‖v‖)•K‖<R}).toReal:=fun ε=>by congr 1;have N:Q ⁻¹' {z∈C | ‖z-ε•v‖<R}={z∈G | ‖z-(ε*‖v‖)•K‖<R}:=(by ext z;simp only[mem_preimage,mem_ofPred_eq,G];have A:Q z-ε•v=Q (z-(ε*‖v‖)•K):=(by rw[map_sub,map_smul,mul_smul,<-n]);rw[A,Q.norm_map]);rw[<-N];exact(Q.measurePreserving.measure_preimage_emb Q.toHomeomorph.measurableEmbedding _).symm
   have B:((k+3:I)/R^2)*∫ z in C∩ball 0 R,⟪v,z⟫ =((k+3:I)*‖v‖/R^2)*∫ z in G∩ball 0 R,z 0:=by
    have J:Q ⁻¹' (C∩ball (0:S2 k) R)=G∩ball 0 R:=(by ext z;simp[G,mBl]);have F:∫ z in C∩ball (0:S2 k) R,⟪v,z⟫ =∫ z in G∩ball 0 R,⟪v,Q z⟫:=(by rw[<-J];exact(Q.measurePreserving.setIntegral_preimage_emb Q.toHomeomorph.measurableEmbedding (fun z=>⟪v,z⟫) (C∩ball 0 R)).symm);rw[F]
    have h:(fun z:S2 k=>⟪v,Q z⟫) = fun z=>‖v‖*z 0:=by
     ext z
     conv_lhs=>rw[n]
     rw[iSL,Q.inner_map_map];dsimp[K];rw[inner_single_left];simp
    rw[h,integral_const_mul];ring
   rw[B];exact M.congr_of_eventuallyEq (evF w)
lemma gwS1D {k N:ℕ} {R L s0 κ:I} (H:0<R) (g:0<L)
 (e v:S2 k) (G:‖e‖=1) (h α:I)
 (w:Fin N->S2 k) (b β:Fin N->I)
 (Q:S2 k ≃ₗᵢ[I] S2 k) (F:Q (single 0 1)=e)
 (j:volume {y:S1 k | ‖h•e+Q (eT (k+1) y)‖=R}=0)
 (z:volume {y:S1 k | s0+κ*(h•e+Q (eT (k+1) y)) 0=L⁻¹}=0)
 (B:∀ l:Fin N,volume {y:S1 k | ⟪w l,h•e+Q (eT (k+1) y)⟫=b l}=0) :
 let s:S2 k->I:=fun y=>s0+κ*y 0
 let A1:I->Set (S2 k):=fun d =>
  {y | ‖y-d•v‖<R/\L⁻¹<=s y/\⟪e,y⟫<=h+d*α*s y /\ ∀ l:Fin N,⟪w l,y⟫<=b l+d*β l*s y}
 let A0:I->Set (S2 k):=fun d =>
  {y | ‖y-d•v‖<R/\L⁻¹<=s y/\⟪e,y⟫<=h /\ ∀ l:Fin N,⟪w l,y⟫<=b l+d*β l*s y}
 let Slice:Set (S1 k) :=
  {y | ‖h•e+Q (eT (k+1) y)‖<R /\ L⁻¹<s (h•e+Q (eT (k+1) y)) /\ ∀ l:Fin N,⟪w l,h•e+Q (eT (k+1) y)⟫<=b l}
 HasDerivAt (fun d:I =>
  (∫⁻ y in A1 d,ofReal (s y)⁻¹).toReal -
  (∫⁻ y in A0 d,ofReal (s y)⁻¹).toReal)
  (α*(volume Slice).toReal) 0:=by
 intro s A1 A0 Slice;have M:Ct s:=ctC.add (ctC.mul (PiLp.continuous_apply 2 _ 0))
 have z0:∀ (d c_e:I),MS {y:S2 k | ‖y-d•v‖<R/\L⁻¹<=s y /\ ⟪e,y⟫<=h+c_e*s y/\∀ l:Fin N,⟪w l,y⟫<=b l+d*β l*s y}:=fun d c_e=>by
  have p7:{y:S2 k | ‖y-d•v‖<R/\L⁻¹<=s y /\ ⟪e,y⟫<=h+c_e*s y/\∀ l:Fin N,⟪w l,y⟫<=b l+d*β l*s y} ={y | ‖y-d•v‖<R}∩({y | L⁻¹<=s y}∩({y | ⟪e,y⟫<=h+c_e*s y} ∩⋂ l:Fin N,{y | ⟪w l,y⟫<=b l+d*β l*s y})):=(by ext y;simp);rw[p7];exact(mSLt (ctI.sub ctC).norm.measurable msC).inter
   ((mSL msC M.measurable).inter ((mSL (ctC.inner ctI).measurable (msC.add (msC.mul M.measurable))).inter (MeasurableSet.iInter fun l=>mSL (ctC.inner ctI).measurable (msC.add (msC.mul M.measurable)))))
 have qe:∀ d,MS (A1 d):=fun d=>z0 d (d*α);have qf:∀ d,MS (A0 d):=fun d=>by simpa [A0] using z0 d 0
 have qv:MS Slice:=by
  have p7:Slice={y:S1 k | ‖h•e+Q (eT (k+1) y)‖<R} ∩({y | L⁻¹<s (h•e+Q (eT (k+1) y))} ∩⋂ l:Fin N,{y | ⟪w l,h•e+Q (eT (k+1) y)⟫<=b l}):=(by ext y;simp[Slice]);rw[p7];have qh:Ct fun y:S1 k=>h•e+Q (eT (k+1) y) :=ctC.add (Q.continuous.comp (eT (k+1)).continuous);exact(mSLt qh.norm.measurable msC).inter
   ((mSLt msC (M.comp qh).measurable).inter (MeasurableSet.iInter fun l=>mSL (ctC.inner qh).measurable msC))
 let K:I × S1 k->S2 k:=fun p=>Q ((sf (k+1)).symm p);have S:∀ a J,K (a,J)=a•e+Q (eT (k+1) J):=fun a J=>(by dsimp[K];rw[sfAdd,map_add,map_smul,F]);have U:∀ a J,⟪e,K (a,J)⟫=a:=fun a J=>(by rw[S,iAR,iSR,iSelf,G,oP,m1,<- F,Q.inner_map_map,inE0,aZ]);have p1:MeasurePreserving K volume volume :=Q.measurePreserving.comp (sfMP (k+1)).symm;have q1:MeasurableEmbedding K :=Q.toHomeomorph.measurableEmbedding.comp (sf (k+1)).symm.measurableEmbedding;let Z:Set (S2 k)->S2 k->I:=fun A y=>A.indicator (fun y=>(s y)⁻¹) y;let ms:I:=κ*e 0;let cs:S1 k->I:=fun J=>s0+κ*(Q (eT (k+1) J)) 0;have p8:∀ a J,s (K (a,J))=cs J+ms*a:=fun a J=>(by dsimp[s,cs,ms];rw[S,PiLp.add_apply,PiLp.smul_apply,sEM];ring);let q3:I:=min (2*(|α*ms|+1))⁻¹ (‖v‖+1)⁻¹;have pt:0<q3:=lt_min (by positivity) (by positivity);have p9:∀ {d:I},|d| < q3 -> |d| * ‖v‖<1:=fun {d} qy=>by have h1 : |d| < (‖v‖+1)⁻¹:=lLL qy (min_le_right _ _);have z1:0<‖v‖+1:=(by positivity);have h2:=mul_lt_mul_of_pos_right h1 z1;rw[iMC z1.ne'] at h2;nlinarith[abN d]
 have z2:∀ (A:Set (S2 k)),MS A -> (∀ y∈A,‖y‖<=R+1/\L⁻¹<=s y) -> Integrable (Z A) volume/\(∫⁻ y in A,ofReal (s y)⁻¹).toReal=∫ y,Z A y:=by
  intro A ps w9;have hbd:∀ y:S2 k,‖Z A y‖<=(cB (0:S2 k) (R+1)).indicator (fun _=>L) y:=fun y=>(by dsimp[Z];by_cases hy:y∈A;{obtain⟨hyR,hyL⟩:=w9 y hy;have z3:0<s y:=lLL (iP g) hyL;rw[inM hy,inM (by simpa [mCB] using hyR),aOP (iP z3)];exact(inv_le_comm₀ z3 g).mpr hyL};{rw[inN hy,abs_zero];exact indicator_nonneg (fun _ _=>g.le) y});have w5:Integrable ((cB (0:S2 k) (R+1)).indicator (fun _=>L)) volume :=(iII mSCB).mpr
   (iOC (measure_closedBall_lt_top (x:=(0:S2 k)) (r:=R+1)).ne)
  have z4:Integrable (Z A) volume :=Integrable.mono' w5 ((M.measurable.inv.aestronglyMeasurable).indicator ps) (evF hbd);refine⟨z4,?_⟩
  have pa:IntegrableOn (fun y=>(s y)⁻¹) A volume :=z4.integrableOn.congr_fun (fun y hy=>inM hy _) ps;have hnn:∀ᵐ y ∂(volume.restrict A),0<=(s y)⁻¹:=(by filter_upwards [ae_restrict_mem ps] with y hy;exact(iP (lLL (iP g) (w9 y hy).2)).le);rw[<-ofReal_integral_eq_lintegral_ofReal pa hnn,tRoR (setIntegral_nonneg ps fun y hy=>(iP (lLL (iP g) (w9 y hy).2)).le),<- integral_indicator ps]
 have pc:∀ {d:I},|d| < q3 -> (∫⁻ y in A1 d,ofReal (s y)⁻¹).toReal-(∫⁻ y in A0 d,ofReal (s y)⁻¹).toReal =∫ J:S1 k,∫ a:I,(Z (A1 d) (K (a,J))-Z (A0 d) (K (a,J))):=by
  intro d qy
  have qr:∀ y:S2 k,‖y-d•v‖<R->‖y‖<=R+1:=fun y hy=>by
   have h1:‖y‖<=‖y-d•v‖+‖d•v‖:=by
    calc ‖y‖=‖(y-d•v)+d•v‖:=by abel_nf
      _ <=_:=norm_add_le _ _
   rw[nSmul] at h1;linarith[p9 qy]
  obtain⟨h1i,h1e⟩:=z2 (A1 d) (qe d) (fun y hy=>⟨qr y hy.1,hy.2.1⟩);obtain⟨h0i,h0e⟩:=z2 (A0 d) (qf d) (fun y hy=>⟨qr y hy.1,hy.2.1⟩);rw[h1e,h0e,<-integral_sub h1i h0i,<-p1.integral_comp q1];have p2:Integrable (fun p:I × S1 k=>Z (A1 d) (K p)-Z (A0 d) (K p)) volume :=(p1.integrable_comp_emb q1).mpr (h1i.sub h0i);rw[Measure.volume_eq_prod] at p2 ⊢;exact MeasureTheory.integral_prod_symm _ p2
 let φ:S1 k->I->I:=fun J d=>(h+d*α*cs J)/(1-d*α*ms);have z5:∀ {d:I},|d| < q3->(1/2:I)<1-d*α*ms:=fun {d} qy=>(by have h1 : |d| < (2*(|α*ms|+1))⁻¹:=lLL qy (min_le_left _ _);have z1:0<2*(|α*ms|+1):=(by positivity);have h2:=mul_lt_mul_of_pos_right h1 z1;rw[iMC z1.ne'] at h2;have h3 : |d*α*ms| <= |d| * (|α*ms|+1):=(by rw[mul_assoc,abM];nlinarith[abN d]);linarith[(abs_le.mp h3).2]);have Y:∀ {d:I},|d| < q3->∀ (a:I) (J:S1 k),⟪e,K (a,J)⟫<=h+d*α*s (K (a,J))↔a<=φ J d:=(by intro d qy a J;have q6:0<1-d*α*ms:=(by linarith[z5 qy]);rw[U,p8];dsimp[φ];rw[le_div_iff₀ q6];constructor <;> intro h1 <;> linarith);let qs:I := |s0| + |κ| * (|h|+R+1);let qq:I:=2 * |α| * (qs + |ms*h|+1);have qag:0<=qq:=by dsimp[qq,qs];positivity
 have p5:∀ {d:I},|d| < q3->∀ J:S1 k,‖J‖<=R+1 -> |φ J d-h|<=qq * |d|:=by
  intro d qy J qan;have pd:=z5 qy;have q6:0<1-d*α*ms:=(by linarith);have qah:φ J d-h=d*α*(cs J+ms*h)/(1-d*α*ms):=(by dsimp[φ];field_simp[q6.ne'];ring);rw[qah,abs_div,aOP q6,abM,abM]
  have qaq : |cs J|<=qs:=by
   dsimp[cs,qs]
   have qar : |(Q (eT (k+1) J)) 0|<=R+1:=by
    have h1 : |(Q (eT (k+1) J)) 0| = |⟪single 0 1,Q (eT (k+1) J)⟫|:=(by rw[inner_single_left];simp);rw[h1]
    calc _<=‖(single 0 1:S2 k)‖*‖Q (eT (k+1) J)‖:=aRI _ _
      _ = ‖J‖:=by simp[Q.norm_map,(eT (k+1)).norm_map]
      _ <=R+1:=qan
   have h2:=abs_add_le s0 (κ*(Q (eT (k+1) J)) 0);rw[abM] at h2;have h3 : |κ| * |(Q (eT (k+1) J)) 0| <= |κ| * (|h|+R+1) :=mML (by linarith[abN h]) (abN κ);linarith
  have pe : |cs J+ms*h|<=qs + |ms*h|+1:=by have:=abs_add_le (cs J) (ms*h);linarith
  calc |d| * |α| * |cs J+ms*h| / (1-d*α*ms)
    <= |d| * |α| * (qs + |ms*h|+1)/(1/2) :=div_le_div₀ (by positivity) (mML pe (by positivity)) (by norm_num) pd.le
    _ = qq * |d|:=by dsimp[qq];ring
 rw[hasDerivAt_iff_tendsto_slope];have z6:α*(volume Slice).toReal=∫ J:S1 k,Slice.indicator (fun _=>α) J:=(by rw[iIC _ qv,sEM,mRD,mul_comm]);rw[z6,tendsto_iff_seq_tendsto];intro u qz;have qw:∀ᶠ n in atTop,u n≠0:=qz.eventually self_mem_nhdsWithin
 have q9:Tendsto u atTop (𝓝 0):=qz.mono_right nWL;have q8:∀ᶠ n in atTop,|u n| < q3 :=(q9.eventually (ball_mem_nhds 0 pt)).mono fun n hn=>by simpa [mBl,dist_eq] using hn
 let Fn:ℕ->S1 k->I:=fun n J =>
  if u n≠0 /\ |u n| < q3 then
   (u n)⁻¹*∫ a:I,(Z (A1 (u n)) (K (a,J))-Z (A0 (u n)) (K (a,J)))
  else 0
 have pu:(fun n=>slope (fun d =>
  (∫⁻ y in A1 d,ofReal (s y)⁻¹).toReal -
  (∫⁻ y in A0 d,ofReal (s y)⁻¹).toReal) 0 (u n)) =ᶠ[atTop]
  fun n=>∫ J:S1 k,Fn n J:=by
  filter_upwards [qw,q8] with n w4 qc;rw[slope_def_field,sZ];have qa7:A1 0=A0 0:=(by ext y;simp[A1,A0]);rw[qa7,sS,sZ,pc qc,div_eq_inv_mul,<-integral_const_mul];refine integral_congr_ae (evF fun J=>?_)
  dsimp[Fn];rw[if_pos ⟨w4,qc⟩]
 refine Tendsto.congr' pu.symm ?_
 refine tendsto_integral_of_dominated_convergence
  (bound:=(cB (0:S1 k) (R+1)).indicator (fun _=>L*qq)) ?_ ?_ ?_ ?_
 . intro n;dsimp[Fn];split_ifs
   . have hm:StronglyMeasurable (fun p:I × S1 k =>
      Z (A1 (u n)) (K p)-Z (A0 (u n)) (K p)) :=
      ((M.measurable.inv.stronglyMeasurable.indicator (qe (u n))).comp_measurable q1.measurable).sub
       ((M.measurable.inv.stronglyMeasurable.indicator (qf (u n))).comp_measurable q1.measurable)
     exact(hm.integral_prod_left.const_mul (u n)⁻¹).aestronglyMeasurable
   . exact aestronglyMeasurable_zero
 . exact(iII mSCB).mpr
    (iOC (measure_closedBall_lt_top (x:=(0:S1 k)) (r:=R+1)).ne)
 . intro n;refine evF fun J=>?_
   dsimp[Fn];split_ifs with hcond
   . rcases hcond with⟨w4,qc⟩;have q7:0 < |u n|:=abs_pos.mpr w4
     by_cases pz:J∈cB (0:S1 k) (R+1)
     . rw[inM pz,abM,abs_inv];have hyR:‖J‖<=R+1:=(by simpa [mCB] using pz);let lo:=min h (φ J (u n));let hi:=max h (φ J (u n))
       have qa8:∀ a:I,a ∉ Icc lo hi -> Z (A1 (u n)) (K (a,J))-Z (A0 (u n)) (K (a,J))=0:=by
        intro a ha
        have q4:K (a,J)∈A1 (u n)↔K (a,J)∈A0 (u n):=by
         simp only[A1,A0,mem_ofPred_eq];rw[Y qc a J,U];constructor <;> rintro⟨h1,h2,h3,h4⟩ <;> refine⟨h1,h2,?_,h4⟩
         . by_contra q5;push Not at q5;exact ha ⟨lTr (min_le_left _ _) q5.le,lTr h3 (le_max_right _ _)⟩
         . by_contra q5;push Not at q5;exact ha ⟨lTr (min_le_right _ _) q5.le,lTr h3 (le_max_left _ _)⟩
        dsimp[Z];by_cases hm:K (a,J)∈A0 (u n);{rw[inM (q4.mpr hm),inM hm,sS]};{rw[inN (mt q4.mp hm),inN hm,sS]}
       have pf:∀ a:I,|Z (A1 (u n)) (K (a,J))-Z (A0 (u n)) (K (a,J))| <=(Icc lo hi).indicator (fun _=>L) a:=fun a=>by
        by_cases ha:a∈Icc lo hi
        . rw[inM ha];dsimp[Z]
          by_cases h1:K (a,J)∈A1 (u n) <;> by_cases h0:K (a,J)∈A0 (u n)
          . simp[h1,h0,g.le]
          . rw[inM h1,inN h0,sZ];have q0:0<s (K (a,J)):=lLL (iP g) h1.2.1;rw[aOP (iP q0)];exact(inv_le_comm₀ q0 g).mpr h1.2.1
          . rw[inN h1,inM h0,zero_sub,abs_neg];have q0:0<s (K (a,J)):=lLL (iP g) h0.2.1;rw[aOP (iP q0)];exact(inv_le_comm₀ q0 g).mpr h0.2.1
          . simp[h1,h0,g.le]
        . rw[inN ha,qa8 a ha,abs_zero]
       have qt:Integrable ((Icc lo hi).indicator (fun _:I=>L)) volume :=(iII mSIcc).mpr
        (iOC (by rw[volume_Icc];exact ofReal_ne_top))
       have w6:Integrable (fun a:I=>Z (A1 (u n)) (K (a,J))-Z (A0 (u n)) (K (a,J))) volume:=by
        refine Integrable.mono' qt ?_ (evF fun a=>by simpa [rNA] using pf a)
        have qa2:Mb (fun a:I=>K (a,J)):=q1.measurable.comp (msI.prodMk msC);exact((M.measurable.inv.aestronglyMeasurable.indicator (qe (u n))).comp_measurable qa2).sub
         ((M.measurable.inv.aestronglyMeasurable.indicator (qf (u n))).comp_measurable qa2)
       have pg : |∫ a:I,(Z (A1 (u n)) (K (a,J))-Z (A0 (u n)) (K (a,J)))|<=L*(qq * |u n|):=by
        calc _<=∫ a:I,|Z (A1 (u n)) (K (a,J))-Z (A0 (u n)) (K (a,J))|:=abs_integral_le_integral_abs
          _ <=∫ a:I,(Icc lo hi).indicator (fun _=>L) a:=integral_mono w6.abs qt pf
          _ = (volume (Icc lo hi)).toReal*L:=by rw[iIC _ mSIcc,sEM,mRD]
          _ = L * |φ J (u n)-h|:=by
              rw[volume_Icc,tRoR (sNN min_le_max),mul_comm];congr 1
              rcases le_total h (φ J (u n)) with X | X;{rw[max_eq_right X,min_eq_left X,aON (sNN X)]};{rw[max_eq_left X,min_eq_right X,abs_of_nonpos (sub_nonpos.mpr X)];ring}
          _ <=L*(qq * |u n|):=mML (p5 qc J hyR) g.le
       calc |u n|⁻¹*_ <= |u n|⁻¹*(L*(qq * |u n|)):=mML pg (iP q7).le
         _ = L*qq:=by field_simp[q7.ne']
     . rw[inN pz];have qau:R+1<‖J‖:=by simpa [mCB] using pz
       have qa9:∀ a:I,Z (A1 (u n)) (K (a,J))-Z (A0 (u n)) (K (a,J))=0:=fun a=>by
        have qu:R<‖K (a,J)-u n•v‖:=by
         have X:‖J‖<=‖K (a,J)‖:=by change ‖J‖<=‖Q ((sf (k+1)).symm (a,J))‖;rw[Q.norm_map];have hsq:=sfN2 a J;nlinarith[nNN J,nNN ((sf (k+1)).symm (a,J)),sq_nonneg a]
         have qa3:‖K (a,J)‖<=‖K (a,J)-u n•v‖+‖u n•v‖:=by
          calc ‖K (a,J)‖=‖(K (a,J)-u n•v)+u n•v‖:=by abel_nf
            _ <=_:=norm_add_le _ _
         rw[nSmul] at qa3;linarith[p9 qc]
        have h1:K (a,J) ∉ A1 (u n):=fun hm=>not_lt.mpr hm.1.le qu;have h0:K (a,J) ∉ A0 (u n):=fun hm=>not_lt.mpr hm.1.le qu;dsimp[Z];rw[inN h1,inN h0,sS]
       simp_rw[qa9];simp
   . simp only[abs_zero];exact indicator_nonneg (fun _ _=>by positivity) J
 . have qaa:volume ({J:S1 k | ‖h•e+Q (eT (k+1) J)‖=R} ∪({J:S1 k | s (h•e+Q (eT (k+1) J))=L⁻¹} ∪⋃ l:Fin N,{J:S1 k | ⟪w l,h•e+Q (eT (k+1) J)⟫=b l}))=0 :=measure_union_null j (measure_union_null z (measure_iUnion_null B))
   have hae:∀ᵐ J:S1 k ∂volume,‖h•e+Q (eT (k+1) J)‖≠R /\ s (h•e+Q (eT (k+1) J))≠L⁻¹ /\ ∀ l:Fin N,⟪w l,h•e+Q (eT (k+1) J)⟫≠b l:=by
    rw[ae_iff];refine mMN (fun J hy=>?_) qaa
    simp only[mem_ofPred_eq,not_and,not_forall,not_not] at hy
    by_cases h1:‖h•e+Q (eT (k+1) J)‖=R;{exact Or.inl h1}
    . by_cases h2:s (h•e+Q (eT (k+1) J))=L⁻¹
      . exact Or.inr (Or.inl h2)
      . exact Or.inr (Or.inr (mem_iUnion.mpr (hy h1 h2)))
   filter_upwards [hae] with J ⟨qao,qaf,qa1⟩;set T:=s (h•e+Q (eT (k+1) J));have pv:T=cs J+ms*h:=by dsimp[T];rw[<-S h J];exact p8 h J
   have qi:HasDerivAt (fun d:I=>φ J d) (α*T) 0:=by
    have qai:HasDerivAt (fun d:I=>h+d*α*cs J) (α*cs J) 0:=by
     simpa [mul_comm,mul_assoc] using (hasDerivAt_const (0:I) h).fun_add
      (((hasDerivAt_id (0:I)).mul_const α).mul_const (cs J))
    have pd:HasDerivAt (fun d:I=>1-d*α*ms) (-(α*ms)) 0:=by
     simpa [mul_comm,mul_assoc] using (hasDerivAt_const (0:I) (1:I)).fun_sub
      (((hasDerivAt_id (0:I)).mul_const α).mul_const ms)
    have hq:=qai.fun_div pd (by simp);have qaj:(α*cs J*(1-0*α*ms)-(h+0*α*cs J)*-(α*ms))/(1-0*α*ms)^2=α*T:=(by rw[pv];ring);rwa[qaj] at hq
   have z7:Tendsto (fun n=>φ J (u n)) atTop (𝓝 h):=(by have h0:φ J 0=h:=(by dsimp[φ];simp);have:=qi.continuousAt.tendsto.comp q9;rwa[h0] at this);have qa:Ct fun p:I × I=>K (p.1,J):=by have p7:(fun p:I × I=>K (p.1,J)) = fun p=>p.1•e+Q (eT (k+1) J) :=funext fun p=>S p.1 J;rw[p7];fun_prop
   by_cases w8:J∈Slice
   . rw[inM w8];have q2:0<T:=lt_trans (iP g) w8.2.1
     have ph:∀ᶠ p:I × I in 𝓝 (h,(0:I)),‖K (p.1,J)-p.2•v‖<R/\L⁻¹<=s (K (p.1,J)) /\ ∀ l:Fin N,⟪w l,K (p.1,J)⟫<=b l+p.2*β l*s (K (p.1,J)):=by
      have h1:∀ᶠ p:I × I in 𝓝 (h,(0:I)),‖K (p.1,J)-p.2•v‖<R:=(by have hc:Ct fun p:I × I=>‖K (p.1,J)-p.2•v‖ :=(qa.sub (continuous_snd.smul ctC)).norm;have h0:(fun p:I × I=>‖K (p.1,J)-p.2•v‖) (h,0)<R:=(by dsimp only;rw[zero_smul,sZ,S];exact w8.1);exact hc.continuousAt.eventually (gt_mem_nhds h0));have h2:∀ᶠ p:I × I in 𝓝 (h,(0:I)),L⁻¹<=s (K (p.1,J)):=by have h0:L⁻¹<(fun p:I × I=>s (K (p.1,J))) (h,0):=(by dsimp only;rw[S];exact w8.2.1);exact((M.comp qa).continuousAt.eventually (lt_mem_nhds h0)).mono fun _ hp=>hp.le
      have h3:∀ᶠ p:I × I in 𝓝 (h,(0:I)),∀ l:Fin N,⟪w l,K (p.1,J)⟫<=b l+p.2*β l*s (K (p.1,J)):=by
       refine eventually_all.mpr fun l=>?_
       have hc:Ct fun p:I × I=>(b l+p.2*β l*s (K (p.1,J)))-⟪w l,K (p.1,J)⟫ :=(ctC.add ((continuous_snd.mul ctC).mul (M.comp qa))).sub
        (ctC.inner qa)
       have h0:0<(fun p:I × I=>(b l+p.2*β l*s (K (p.1,J)))-⟪w l,K (p.1,J)⟫) (h,0):=(by dsimp only;rw[S,zM0,zM0,aZ];exact sP (lLN (w8.2.2 l) (qa1 l)));exact(hc.continuousAt.eventually (lt_mem_nhds h0)).mono fun _ hp=>by linarith
      exact h1.and (h2.and h3)
     rw[Metric.eventually_nhds_iff] at ph;obtain⟨δ,hδ,qp⟩:=ph;rw[Metric.tendsto_nhds];intro ε hε
     have z8:Tendsto (fun n=>(u n)⁻¹*(φ J (u n)-h)) atTop (𝓝 (α*T)):=by
      have hsl:=(hasDerivAt_iff_tendsto_slope.mp qi).comp qz;refine hsl.congr' (qw.mono fun n _=>?_)
      simp only[comp_apply,slope_def_field,sZ,div_eq_inv_mul];have h0:φ J 0=h:=(by dsimp[φ];simp);rw[h0]
     have pj:ContinuousAt (fun a:I=>(s (K (a,J)))⁻¹) h:=by
      have qak:Ct fun a:I=>K (a,J):=qa.comp (ctI.prodMk (ctC (y:=(0:I))));exact(M.comp qak).continuousAt.inv₀
       (by dsimp only[comp_apply];rw[S];exact q2.ne')
     obtain⟨qae,qa0,p6⟩:=Metric.continuousAt_iff.mp pj (ε/(2*(|α*T|+1))) (by positivity);let qg:=min δ qae;have z9:0<qg:=lt_min hδ qa0;have qx:∀ᶠ n in atTop,|φ J (u n)-h| < qg :=(z7.eventually (ball_mem_nhds h z9)).mono fun n hn=>(by simpa [mBl,dist_eq] using hn);have qj:∀ᶠ n in atTop,|u n| < qg :=(q9.eventually (ball_mem_nhds 0 z9)).mono fun n hn=>(by simpa [mBl,dist_eq] using hn);have pw:∀ᶠ n in atTop,|(u n)⁻¹*(φ J (u n)-h)-α*T| < min (ε*T/2) 1 :=(Metric.tendsto_nhds.mp z8 (min (ε*T/2) 1) (lt_min (by positivity) zLt1)).mono
      fun n hn=>by simpa [dist_eq] using hn
     filter_upwards [qw,q8,qx,qj,pw] with n w4 qc qd p0 p4;rw[dist_eq];dsimp[Fn];rw[if_pos ⟨w4,qc⟩];have q7:0 < |u n|:=abs_pos.mpr w4;set O:=φ J (u n)
     have qk:∀ a:I,min h O<=a->a<=max h O -> (‖K (a,J)-u n•v‖<R/\L⁻¹<=s (K (a,J)) /\ ∀ l:Fin N,⟪w l,K (a,J)⟫<=b l+u n*β l*s (K (a,J))) /\ |(s (K (a,J)))⁻¹-T⁻¹| < ε/(2*(|α*T|+1)):=by
      intro a hlo hhi;have qb : |a-h| < qg:=by rcases le_total h O with X | X;{rw[min_eq_left X] at hlo;rw[max_eq_right X] at hhi;rw[aON (by linarith)] at qd;rw[aON (by linarith)];linarith};{rw[min_eq_right X] at hlo;rw[max_eq_left X] at hhi;rw[abs_of_nonpos (by linarith)] at qd;rw[abs_of_nonpos (by linarith)];linarith}
      refine⟨qp (y:=(a,u n)) (by
       rw[Prod.dist_eq,dist_eq,dist_eq,sZ]
       exact max_lt (lLL qb (min_le_left _ _)) (lLL p0 (min_le_left _ _))),?_⟩
      have hwt:=p6 (by rw[dist_eq];exact lLL qb (min_le_right _ _));rw[dist_eq,S h J] at hwt;exact hwt
     let lo:=min h O;let hi:=max h O;let σ:I := if h<=O then 1 else -1;have qm : |σ|=1:=(by dsimp[σ];split_ifs <;> norm_num);have w1:(hi-lo)*σ=O-h:=by dsimp[lo,hi,σ];split_ifs with X;{rw[max_eq_right X,min_eq_left X];ring};{have w2:O<=h:=le_of_not_ge X;rw[max_eq_left w2,min_eq_right w2];ring}
     have qab:∀ a:I,Z (A1 (u n)) (K (a,J))-Z (A0 (u n)) (K (a,J)) =(Ioc lo hi).indicator (fun a=>σ*(s (K (a,J)))⁻¹) a:=fun a=>by
      by_cases ha:a∈Ioc lo hi
      . rw[inM ha];obtain⟨⟨h1,h2,h3⟩,_⟩:=qk a ha.1.le ha.2;dsimp[σ,lo,hi] at ha ⊢;split_ifs with X
        . rw[min_eq_left X,max_eq_right X] at ha;have hm1:K (a,J)∈A1 (u n):=⟨h1,h2,(Y qc a J).mpr ha.2,h3⟩;have hm0:K (a,J) ∉ A0 (u n):=fun hm=>not_lt.mpr (by have:=hm.2.2.1;rwa[U] at this) ha.1;dsimp[Z];rw[inM hm1,inN hm0,sZ,oM]
        . have w2:O<=h:=le_of_not_ge X;rw[min_eq_right w2,max_eq_left w2] at ha;have hm0:K (a,J)∈A0 (u n):=⟨h1,h2,by rw[U];exact ha.2,h3⟩;have hm1:K (a,J) ∉ A1 (u n):=fun hm=>not_lt.mpr ((Y qc a J).mp hm.2.2.1) ha.1;dsimp[Z];rw[inN hm1,inM hm0,zero_sub,neg_one_mul]
      . rw[inN ha]
        have q4:K (a,J)∈A1 (u n)↔K (a,J)∈A0 (u n):=by
         simp only[A1,A0,mem_ofPred_eq];rw[Y qc a J,U];constructor <;> rintro⟨h1,h2,h3,h4⟩ <;> refine⟨h1,h2,?_,h4⟩
         . by_contra q5;push Not at q5;exact ha ⟨by dsimp[lo];exact lLe (min_le_left _ _) q5,lTr h3 (le_max_right _ _)⟩
         . by_contra q5;push Not at q5;exact ha ⟨by dsimp[lo];exact lLe (min_le_right _ _) q5,lTr h3 (le_max_left _ _)⟩
        dsimp[Z];by_cases hm:K (a,J)∈A0 (u n);{rw[inM (q4.mpr hm),inM hm,sS]};{rw[inN (mt q4.mp hm),inN hm,sS]}
     have w7:Mb (fun a:I=>K (a,J)) :=q1.measurable.comp (msI.prodMk msC)
     have pk:Integrable ((Ioc lo hi).indicator (fun a=>σ*(s (K (a,J)))⁻¹)) volume:=by
      refine Integrable.mono'
       ((iII mSIoc).mpr (iOC (by rw[volume_Ioc];exact ofReal_ne_top) : IntegrableOn (fun _:I=>L) (Ioc lo hi) volume))
       (((msC.mul (M.measurable.comp w7).inv).aestronglyMeasurable).indicator mSIoc)
       (evF fun a=>?_)
      by_cases ha:a∈Ioc lo hi;{rw[inM ha,inM ha,rNA,abM,qm,oM];obtain⟨⟨_,h2,_⟩,_⟩:=qk a ha.1.le ha.2;have q0:0<s (K (a,J)):=lLL (iP g) h2;rw[aOP (iP q0)];exact(inv_le_comm₀ q0 g).mpr h2};{rw[inN ha,inN ha,norm_zero]}
     have pm:Integrable ((Ioc lo hi).indicator (fun _:I=>σ*T⁻¹)) volume :=(iII mSIoc).mpr
      (iOC (by rw[volume_Ioc];exact ofReal_ne_top))
     have pn:Integrable ((Ioc lo hi).indicator (fun _:I=>ε/(2*(|α*T|+1)))) volume :=(iII mSIoc).mpr
      (iOC (by rw[volume_Ioc];exact ofReal_ne_top))
     have px:(O-h)*T⁻¹=∫ a:I,(Ioc lo hi).indicator (fun _=>σ*T⁻¹) a:=by rw[iIC _ mSIoc,sEM,mRD,volume_Ioc,tRoR (sNN min_le_max),<-mul_assoc,w1]
     have qn : |(∫ a:I,(Z (A1 (u n)) (K (a,J))-Z (A0 (u n)) (K (a,J))))-(O-h)*T⁻¹| <=|O-h| * (ε/(2*(|α*T|+1))):=by
      simp_rw[qab];rw[px,<-integral_sub pk pm]
      calc _<=∫ a:I,|(Ioc lo hi).indicator (fun a=>σ*(s (K (a,J)))⁻¹) a - (Ioc lo hi).indicator (fun _=>σ*T⁻¹) a|:=abs_integral_le_integral_abs
        _ <=∫ a:I,(Ioc lo hi).indicator (fun _=>ε/(2*(|α*T|+1))) a:=by
            refine integral_mono (pk.sub pm).abs pn fun a=>?_
            by_cases ha:a∈Ioc lo hi;{rw[inM ha,inM ha,inM ha,<-mul_sub,abM,qm,oM];exact(qk a ha.1.le ha.2).2.le};{rw[inN ha,inN ha,inN ha,sS,abs_zero]}
        _ = |O-h| * (ε/(2*(|α*T|+1))):=by rw[iIC _ mSIoc,sEM,mRD,volume_Ioc,tRoR (sNN min_le_max)];have qal:hi-lo = |O-h|:=(by have:=cA abs w1;rw[abM,qm,m1,aON (sNN min_le_max)] at this;exact this);rw[qal]
     have py:(u n)⁻¹*(∫ a:I,(Z (A1 (u n)) (K (a,J))-Z (A0 (u n)) (K (a,J))))-α =(u n)⁻¹*((∫ a:I,(Z (A1 (u n)) (K (a,J))-Z (A0 (u n)) (K (a,J))))-(O-h)*T⁻¹) +((u n)⁻¹*(O-h)-α*T)*T⁻¹:=(by field_simp[q2.ne'];ring);rw[py]
     have pp : |(u n)⁻¹*(O-h)| < |α*T|+1:=by
      have h1 : |(u n)⁻¹*(O-h)-α*T| < 1:=lLL p4 (min_le_right _ _)
      have qa3 : |(u n)⁻¹*(O-h)| <= |α*T| + |(u n)⁻¹*(O-h)-α*T|:=by
       have:(u n)⁻¹*(O-h)=α*T+((u n)⁻¹*(O-h)-α*T):=by ring
       conv_lhs=>rw[this]
       exact abs_add_le _ _
      linarith
     have qas : |(u n)⁻¹*((∫ a:I,(Z (A1 (u n)) (K (a,J))-Z (A0 (u n)) (K (a,J))))-(O-h)*T⁻¹)| <=ε/2:=by
      rw[abM,abs_inv]
      calc |u n|⁻¹*_ <= |u n|⁻¹*(|O-h| * (ε/(2*(|α*T|+1)))) :=mML qn (iP q7).le
        _ = |(u n)⁻¹*(O-h)| * (ε/(2*(|α*T|+1))):=by rw[abM (u n)⁻¹,abs_inv,mul_assoc]
        _ <=(|α*T|+1)*(ε/(2*(|α*T|+1))) :=mMR pp.le (by positivity)
        _ = ε/2:=by field_simp[(by positivity : |α*T|+1≠0)]
     have qat : |((u n)⁻¹*(O-h)-α*T)*T⁻¹| < ε/2:=by
      rw[abM,abs_inv,aOP q2];have h1 : |(u n)⁻¹*(O-h)-α*T| < ε*T/2:=lLL p4 (min_le_left _ _)
      calc _ < (ε*T/2)*T⁻¹:=mul_lt_mul_of_pos_right h1 (iP q2)
        _ = ε/2:=by field_simp[q2.ne']
     exact lLe (abs_add_le _ _) (by linarith)
   . rw[inN w8]
     have qam:R<‖K (h,J)‖\/s (K (h,J))<L⁻¹\/∃ l:Fin N,b l<⟪w l,K (h,J)⟫:=by
      rw[S]
      by_cases qa5:‖h•e+Q (eT (k+1) J)‖<R
      . by_cases qa6:L⁻¹<s (h•e+Q (eT (k+1) J))
        . right;right;have qa4:¬ (∀ l:Fin N,⟪w l,h•e+Q (eT (k+1) J)⟫<=b l) := fun qap=>w8 ⟨qa5,qa6,qap⟩;push Not at qa4;exact qa4
        . right;left;exact lLN (not_lt.mp qa6) qaf
      . left;exact lLN (not_lt.mp qa5) qao.symm
     have w3:∀ᶠ p:I × I in 𝓝 (h,(0:I)),R<‖K (p.1,J)-p.2•v‖\/s (K (p.1,J))<L⁻¹ \/ ∃ l:Fin N,b l+p.2*β l*s (K (p.1,J))<⟪w l,K (p.1,J)⟫:=by
      rcases qam with h1 | h2 | ⟨l,h3⟩;{have hc:Ct fun p:I × I=>‖K (p.1,J)-p.2•v‖ :=(qa.sub (continuous_snd.smul ctC)).norm;have h0:R<(fun p:I × I=>‖K (p.1,J)-p.2•v‖) (h,0):=(by dsimp only;rw[zero_smul,sZ];exact h1);exact(hc.continuousAt.eventually (lt_mem_nhds h0)).mono fun _ hp=>Or.inl hp};{have h0:(fun p:I × I=>s (K (p.1,J))) (h,0)<L⁻¹:=h2;exact((M.comp qa).continuousAt.eventually (gt_mem_nhds h0)).mono fun _ hp=>Or.inr (Or.inl hp)}
      . have hc:Ct fun p:I × I=>⟪w l,K (p.1,J)⟫-(b l+p.2*β l*s (K (p.1,J))) :=(ctC.inner qa).sub
         (ctC.add ((continuous_snd.mul ctC).mul (M.comp qa)))
        have h0:0<(fun p:I × I=>⟪w l,K (p.1,J)⟫-(b l+p.2*β l*s (K (p.1,J)))) (h,0):=(by dsimp only;rw[zM0,zM0,aZ];linarith);exact(hc.continuousAt.eventually (lt_mem_nhds h0)).mono fun _ hp=>Or.inr (Or.inr ⟨l,by linarith⟩)
     rw[Metric.eventually_nhds_iff] at w3;obtain⟨δ,hδ,qp⟩:=w3;have qx:∀ᶠ n in atTop,|φ J (u n)-h| < δ :=(z7.eventually (ball_mem_nhds h hδ)).mono fun n hn=>(by simpa [mBl,dist_eq] using hn);have qj:∀ᶠ n in atTop,|u n| < δ :=(q9.eventually (ball_mem_nhds 0 hδ)).mono fun n hn=>(by simpa [mBl,dist_eq] using hn);refine tCN.congr' ?_
     filter_upwards [qw,q8,qx,qj] with n w4 qc qd p0;dsimp[Fn];rw[if_pos ⟨w4,qc⟩];set O:=φ J (u n)
     have pq:∀ a:I,Z (A1 (u n)) (K (a,J))-Z (A0 (u n)) (K (a,J))=0:=fun a=>by
      by_cases p3:min h O<=a/\a<=max h O
      . have qb : |a-h| < δ:=by
         rcases le_total h O with X | X;{rw[min_eq_left X,max_eq_right X] at p3;rw[aON (by linarith)] at qd;rw[aON (by linarith)];linarith};{rw[min_eq_right X,max_eq_left X] at p3;rw[abs_of_nonpos (by linarith)] at qd;rw[abs_of_nonpos (by linarith)];linarith}
        have pr:=qp (y:=(a,u n)) (by
         rw[Prod.dist_eq,dist_eq,dist_eq,sZ]
         exact max_lt qb p0)
        have qac:K (a,J) ∉ A1 (u n):=fun hm=>(by rcases pr with h1 | h2 | ⟨l,h3⟩;{linarith[hm.1]};{linarith[hm.2.1]};{linarith[hm.2.2.2 l]});have qad:K (a,J) ∉ A0 (u n):=fun hm=>(by rcases pr with h1 | h2 | ⟨l,h3⟩;{linarith[hm.1]};{linarith[hm.2.1]};{linarith[hm.2.2.2 l]});dsimp[Z];rw[inN qac,inN qad,sS]
      . have q4:K (a,J)∈A1 (u n)↔K (a,J)∈A0 (u n):=by
         simp only[A1,A0,mem_ofPred_eq];rw[Y qc a J,U];constructor <;> rintro⟨h1,h2,h3,h4⟩ <;> refine⟨h1,h2,?_,h4⟩
         . by_contra q5;push Not at q5;exact p3 ⟨lTr (min_le_left _ _) q5.le,lTr h3 (le_max_right _ _)⟩
         . by_contra q5;push Not at q5;exact p3 ⟨lTr (min_le_right _ _) q5.le,lTr h3 (le_max_left _ _)⟩
        dsimp[Z];by_cases hm:K (a,J)∈A0 (u n);{rw[inM (q4.mpr hm),inM hm,sS]};{rw[inN (mt q4.mp hm),inN hm,sS]}
     simp_rw[pq];simp
lemma wS1D {k N:ℕ} {R:I} (j:0<R)
 (e v:S2 k) (n:‖e‖=1) (h α:I)
 (w:Fin N->S2 k) (b β:Fin N->I)
 (Q:S2 k ≃ₗᵢ[I] S2 k) (A:Q (single 0 1)=e)
 (d:volume {y:S1 k | ‖h•e+Q (eT (k+1) y)‖=R}=0)
 (g:∀ l:Fin N,volume {y:S1 k | ⟪w l,h•e+Q (eT (k+1) y)⟫=b l}=0) :
 HasDerivAt (fun ε:I =>
  (volume {z:S2 k | ‖z-ε•v‖<R/\⟪e,z⟫<=h+ε*α /\ ∀ l:Fin N,⟪w l,z⟫<=b l+ε*β l}).toReal -
  (volume {z:S2 k | ‖z-ε•v‖<R/\⟪e,z⟫<=h /\ ∀ l:Fin N,⟪w l,z⟫<=b l+ε*β l}).toReal)
  (α*(volume {y:S1 k | ‖h•e+Q (eT (k+1) y)‖<R /\ ∀ l:Fin N,⟪w l,h•e+Q (eT (k+1) y)⟫<=b l}).toReal) 0:=by
 have F:volume {y:S1 k | (1:I)+0*(h•e+Q (eT (k+1) y)) 0=(2:I)⁻¹}=0:=(by have:{y:S1 k | (1:I)+0*(h•e+Q (eT (k+1) y)) 0=(2:I)⁻¹}=∅:=(by ext y;norm_num);rw[this,measure_empty]);have H:=gwS1D (L:=2) (s0:=1) (κ:=0) j two_pos e v n h α w b β Q A
  d F g
 have G:(fun ε:I =>
  (∫⁻ y in {y | ‖y-ε•v‖<R/\(2:I)⁻¹<=1+0*y 0/\⟪e,y⟫<=h+ε*α*(1+0*y 0) /\ ∀ l:Fin N,⟪w l,y⟫<=b l+ε*β l*(1+0*y 0)},ofReal (1+0*y 0)⁻¹).toReal -
  (∫⁻ y in {y | ‖y-ε•v‖<R/\(2:I)⁻¹<=1+0*y 0/\⟪e,y⟫<=h /\ ∀ l:Fin N,⟪w l,y⟫<=b l+ε*β l*(1+0*y 0)},ofReal (1+0*y 0)⁻¹).toReal) =
  fun ε:I =>
   (volume {z:S2 k | ‖z-ε•v‖<R/\⟪e,z⟫<=h+ε*α /\ ∀ l:Fin N,⟪w l,z⟫<=b l+ε*β l}).toReal -
   (volume {z:S2 k | ‖z-ε•v‖<R/\⟪e,z⟫<=h /\ ∀ l:Fin N,⟪w l,z⟫<=b l+ε*β l}).toReal:=by
  ext ε;simp only[zM0,aZ,m1,inv_one,ofReal_one,setLIntegral_one];have B:(2:I)⁻¹<=1:=(by norm_num);have K:{y:S2 k | ‖y-ε•v‖<R/\(2:I)⁻¹<=1/\⟪e,y⟫<=h+ε*α/\∀ l,⟪w l,y⟫<=b l+ε*β l} ={z | ‖z-ε•v‖<R/\⟪e,z⟫<=h+ε*α/\∀ l,⟪w l,z⟫<=b l+ε*β l}:=(by ext z;simp[B]);have M:{y:S2 k | ‖y-ε•v‖<R/\(2:I)⁻¹<=1/\⟪e,y⟫<=h/\∀ l,⟪w l,y⟫<=b l+ε*β l} ={z | ‖z-ε•v‖<R/\⟪e,z⟫<=h/\∀ l,⟪w l,z⟫<=b l+ε*β l}:=(by ext z;simp[B]);rw[K,M]
 have J:{y:S1 k | ‖h•e+Q (eT (k+1) y)‖<R /\ (2:I)⁻¹<1+0*(h•e+Q (eT (k+1) y)) 0 /\ ∀ l:Fin N,⟪w l,h•e+Q (eT (k+1) y)⟫<=b l} ={y | ‖h•e+Q (eT (k+1) y)‖<R/\∀ l,⟪w l,h•e+Q (eT (k+1) y)⟫<=b l}:=(by ext y;have B:(2:I)⁻¹<1:=(by norm_num);simp[B]);dsimp only at H;rw[G,J] at H;exact H
def cR (t q r h:I):I :=
 let sh:=sin h/cos h
 let th:=t/cos h
 (-sh*q+th*sqrt ((1-th^2)*r^2+(sh*q)^2))/(1-th^2)
lemma cR0 {t q r:I} (d:0<t) (e:t<1) (g:0<=r) :
 cR t q r 0=(t/sqrt (1-t^2))*r:=by
 unfold cR;have h:0<1-t^2:=(by nlinarith);simp only[sin_zero,cos_zero,div_one,neg_zero,zM0,zA,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,aZ];rw[Real.sqrt_mul h.le,sqrt_sq g];have j:sqrt (1-t^2)≠0:=(sqrt_pos.mpr h).ne';have l:sqrt (1-t^2)*sqrt (1-t^2)=1-t^2:=Real.mul_self_sqrt h.le;field_simp[j,h.ne'];rw[sq_sqrt h.le]
lemma cRIff {t q r h a:I} (e:0<t) (_hr:0<=r)
 (d:t<cos h) :
 a*cos h+q*sin h<=t*sqrt (a^2+r^2)↔a<=cR t q r h:=by
 have g:0<cos h:=lt_trans e d;set l:=sin h/cos h;set j:=t/cos h;have w:0<j:=dPs e g;have O:j<1:=(div_lt_one g).mpr d;have N:0<1-j^2:=(by nlinarith);have A:0<=(1-j^2)*r^2+(l*q)^2:=(by positivity);set D:=sqrt ((1-j^2)*r^2+(l*q)^2);have B:D^2=(1-j^2)*r^2+(l*q)^2:=sq_sqrt A;have n : |l*q|<=D:=by have X:(l*q)^2<=D^2:=(by rw[B];nlinarith[sq_nonneg r]);rw[<-sqA] at X;nlinarith[abN (l*q),sqrt_nonneg ((1-j^2)*r^2+(l*q)^2)]
 have Q:a*cos h+q*sin h<=t*sqrt (a^2+r^2) ↔a+l*q<=j*sqrt (a^2+r^2):=by
  constructor <;> intro G
  . have F:=div_le_div_of_nonneg_right G g.le;have Y:(a*cos h+q*sin h)/cos h=a+l*q:=(by dsimp[l];field_simp[g.ne']);have K:t*sqrt (a^2+r^2)/cos h=j*sqrt (a^2+r^2):=(by dsimp[j];ring);rwa[Y,K] at F
  . have F:=mMR G g.le;have Y:(a+l*q)*cos h=a*cos h+q*sin h:=(by dsimp[l];field_simp[g.ne']);have K:j*sqrt (a^2+r^2)*cos h=t*sqrt (a^2+r^2):=(by dsimp[j];field_simp[g.ne']);rwa[Y,K] at F
 rw[Q];change a+l*q<=j*sqrt (a^2+r^2)↔a<=(-l*q+j*D)/(1-j^2);set J:=(-l*q+j*D)/(1-j^2);set z:=(-l*q-j*D)/(1-j^2);have U:-l*q<=J:=(by dsimp[J];rw[le_div_iff₀ N];have G:l*q<=D:=lTr (le_abs_self _) n;have F:-(l*q)<=D:=lTr (neg_le_abs _) n;have Z:j*(l*q)<=D:=(by nlinarith);have h4:j^2*(l*q)<=j*D:=(by nlinarith);linarith);have S:z<=-l*q:=(by dsimp[z];rw[div_le_iff₀ N];have G:l*q<=D:=lTr (le_abs_self _) n;have F:-(l*q)<=D:=lTr (neg_le_abs _) n;have Z:-(j*(l*q))<=D:=(by nlinarith);have h4:-(j^2*(l*q))<=j*D:=(by nlinarith);linarith);have q0:(1-j^2)*(a-J)*(a-z)=(a+l*q)^2-j^2*(a^2+r^2):=by dsimp[J,z];have G:(1-j^2)*(a-(-l*q+j*D)/(1-j^2)) * (a-(-l*q-j*D)/(1-j^2)) =((1-j^2)*a+l*q)^2/(1-j^2)-j^2*D^2/(1-j^2):=(by field_simp[N.ne'];ring);rw[G,B];field_simp[N.ne'];ring
 by_cases M:a+l*q<=0
 . constructor
   . intro _;linarith
   . intro _;exact lTr M (mNN w.le (sqrt_nonneg _))
 . push Not at M;have T:0<a-z:=(by linarith);have H:a+l*q<=j*sqrt (a^2+r^2) ↔(a+l*q)^2<=j^2*(a^2+r^2):=(by constructor;{intro G;have F:=pow_le_pow_left₀ M.le G 2;rwa[mul_pow,sq_sqrt (by positivity)] at F};{intro G;have F:(a+l*q)^2<=(j*sqrt (a^2+r^2))^2:=(by rwa[mul_pow,sq_sqrt (by positivity)]);nlinarith[mNN w.le (sqrt_nonneg (a^2+r^2))]});rw[H];constructor;{intro G;have F:(1-j^2)*(a-J)*(a-z)<=0:=(by linarith);have Z:(1-j^2)*(a-J)<=0:=nonpos_of_mul_nonpos_left F T;have h4:a-J<=0:=nonpos_of_mul_nonpos_right Z N;linarith};{intro G;have F:(1-j^2)*(a-J)*(a-z)<=0 :=mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos N.le (by linarith)) T.le;linarith}
lemma cRDeriv {t q r:I} (d:0<t) (e:t<1) (g:0<r) :
 HasDerivAt (fun h:I=>cR t q r h) (-q/(1-t^2)) 0:=by
 have j:0<1-t^2:=(by nlinarith);have w:HasDerivAt (fun h:I=>sin h/cos h) 1 0:=(by simpa [sin_zero,cos_zero] using (Real.hasDerivAt_sin 0).fun_div (Real.hasDerivAt_cos 0) (by simp));have z:HasDerivAt (fun h:I=>t/cos h) 0 0:=(by simpa [sin_zero,cos_zero] using (hasDerivAt_const (0:I) t).fun_div (Real.hasDerivAt_cos 0) (by simp));have H:HasDerivAt (fun h:I=>1-(t/cos h)^2) 0 0:=(by simpa [cos_zero] using (hasDerivAt_const (0:I) (1:I)).fun_sub (z.fun_pow 2));have A:HasDerivAt (fun h:I=>(1-(t/cos h)^2)*r^2 +((sin h/cos h)*q)^2) 0 0:=(by simpa [sin_zero,cos_zero] using (H.mul_const (r^2)).fun_add ((w.mul_const q).fun_pow 2));have l:(1-(t/cos 0)^2)*r^2+((sin 0/cos 0)*q)^2≠0:=(by simp only[cos_zero,div_one,sin_zero,zM0,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,aZ];exact(mPs j (sqP g)).ne');have n:HasDerivAt (fun h:I=>sqrt ((1-(t/cos h)^2)*r^2 +((sin h/cos h)*q)^2)) 0 0:=(by simpa using A.sqrt l);have B:HasDerivAt (fun h:I=>-(sin h/cos h)*q +(t/cos h)*sqrt ((1-(t/cos h)^2)*r^2 +((sin h/cos h)*q)^2)) (-q) 0:=(by simpa [sin_zero,cos_zero] using (w.fun_neg.mul_const q).fun_add (z.fun_mul n));have F:=B.fun_div H (by simp[j.ne']);have G:(-q*(1-(t/cos 0)^2)-(-(sin 0/cos 0)*q +t/cos 0*sqrt ((1-(t/cos 0)^2)*r^2 +(sin 0/cos 0*q)^2))*0)/(1-(t/cos 0)^2)^2=-q/(1-t^2):=(by simp only[cos_zero,div_one,m0,sZ];field_simp[j.ne']);rwa[G] at F
lemma cRLip {t:I} (d:0<t) (e:t<1) :
 ∃ h₀ M:I,0<h₀/\0<=M /\ (∀ h,|h| < h₀->(1+t)/2<cos h) /\ ∀ q r h:I,|q|<=r->r<=1 -> |h| < h₀ -> |cR t q r h-cR t q r 0|<=M * |h|:=by
 have K:∀ᶠ h:I in 𝓝 0,(1+t)/2<cos h :=continuous_cos.continuousAt.eventually (lt_mem_nhds (by simp;linarith));rw[Metric.eventually_nhds_iff] at K;obtain⟨δ,w7,qv⟩:=K;let h₀:=min δ 1;have qp:0<h₀:=lt_min w7 zLt1
 have N:∀ h,|h| < h₀->(1+t)/2<cos h:=fun h hh =>
  qv (by simpa [mBl,dist_eq] using lLL hh (min_le_left _ _))
 have w:0<(1+t)/2:=(by linarith);have q4:2*t/(1+t)<1:=(by rw[div_lt_one (by linarith)];linarith);let j:=1-(2*t/(1+t))^2;have A:0<j:=(by dsimp[j];nlinarith[div_nonneg (by positivity:0<=2*t) (by linarith:0<=1+t)]);have O:0<1-t^2:=(by nlinarith);let g:=(1+t)/2;let M:I:=(3/g+(2/g)/sqrt j)/j+(2/g)/(j*j);refine⟨h₀,M,qp,by positivity,N,fun q r h qw qk hh=>?_⟩
 have J:0<=r:=lTr (abN q) qw;have Y:g<cos h:=N h hh;have n:0<cos h:=lt_trans w Y;have qx:cos h<=1:=Real.cos_le_one h;have q5 : |sin h| <= |h|:=Real.abs_sin_le_abs;have qc:0<=1-cos h:=(by linarith);have U:1-cos h <= |h|:=(by have h1:1-cos h<=h^2/2:=(by have z6:=Real.one_sub_sq_div_two_le_cos (x:=h);linarith);have w9 : |h|<=1:=(lLL hh (min_le_right _ _)).le;have:h^2 <= |h|:=(by rw[<-sqA];nlinarith[abN h]);linarith);set G:=sin h/cos h;set l:=t/cos h;have Z : |G|<=(1/g) * |h|:=(by dsimp[G];rw[abs_div,aOP n,div_eq_mul_inv,one_div,mul_comm];exact mul_le_mul (inv_anti₀ w Y.le) q5 (abN _) (iP w).le);have z:t<=l:=(by dsimp[l];exact le_div_iff₀ n |>.mpr (by nlinarith));have qd:l<=2*t/(1+t):=(by dsimp[l];rw[div_le_div_iff₀ n (by linarith)];dsimp[g] at Y;nlinarith);have q6:l<1:=lLe qd q4;have q7:0<l:=lLL d z;have X:j<=1-l^2:=(by dsimp[j];nlinarith);have B:0<1-l^2:=lLL A X
 have H:l-t<=(1/g) * |h|:=by
  have h1:l-t=t*(1-cos h)/cos h:=(by dsimp[l];field_simp[n.ne']);rw[h1,div_eq_mul_inv]
  calc t*(1-cos h)*(cos h)⁻¹
    <= 1 * |h| * g⁻¹:=mul_le_mul (mul_le_mul e.le U qc zL1)
        (inv_anti₀ w Y.le) (inv_nonneg.mpr n.le) (by positivity)
    _ = (1/g) * |h|:=by ring
 have Q:(1-t^2)-(1-l^2)<=(2/g) * |h|:=by
  have:(1-t^2)-(1-l^2)=(l+t)*(l-t):=(by ring);rw[this];have q8:l+t<=2:=(by linarith);have q1:0<=l-t:=by linarith
  calc (l+t)*(l-t)<=2*((1/g) * |h|):=mul_le_mul q8 H q1 (by norm_num)
    _ = (2/g) * |h|:=by ring
 set D:=sqrt ((1-l^2)*r^2+(G*q)^2)
 have qe : |D-sqrt (1-t^2)*r|<=(1/g+(2/g)/sqrt j) * |h|:=by
  have h1:0<=D-sqrt (1-l^2)*r:=(by have:sqrt (1-l^2)*r=sqrt ((1-l^2)*r^2):=(by rw[Real.sqrt_mul B.le,sqrt_sq J]);rw[this];exact sNN (sqrt_le_sqrt (by linarith[sq_nonneg (G*q)])));have h2:D-sqrt (1-l^2)*r <= |G*q|:=(by have z6:D^2-(sqrt (1-l^2)*r)^2=(G*q)^2:=(by rw[sq_sqrt (by positivity),mul_pow (sqrt (1-l^2)) r 2,sq_sqrt B.le];ring);have qy:D-sqrt (1-l^2)*r<=D+sqrt (1-l^2)*r:=(by linarith[mNN (sqrt_nonneg (1-l^2)) J]);have qq:(D-sqrt (1-l^2)*r)^2<=(G*q)^2:=(by nlinarith);rw[<-sqA (G*q)] at qq;nlinarith[abN (G*q)]);have F:t^2<=l^2:=pow_le_pow_left₀ d.le z 2;have h3:0<=sqrt (1-t^2)*r-sqrt (1-l^2)*r:=by have:sqrt (1-l^2)<=sqrt (1-t^2):=sqrt_le_sqrt (by linarith);nlinarith
  have h4:sqrt (1-t^2)*r-sqrt (1-l^2)*r<=(2/g)/sqrt j * |h|:=by
   have q2:sqrt j<=sqrt (1-t^2)+sqrt (1-l^2):=by have w8:sqrt j<=sqrt (1-l^2):=sqrt_le_sqrt X;linarith[sqrt_nonneg (1-t^2)]
   have q3:(sqrt (1-t^2)-sqrt (1-l^2)) * (sqrt (1-t^2)+sqrt (1-l^2))=(1-t^2)-(1-l^2):=by
    have q9:sqrt (1-t^2)^2=1-t^2:=sq_sqrt O.le;have qz:sqrt (1-l^2)^2=1-l^2:=sq_sqrt B.le
    calc (sqrt (1-t^2)-sqrt (1-l^2)) * (sqrt (1-t^2)+sqrt (1-l^2))
      = sqrt (1-t^2)^2-sqrt (1-l^2)^2:=by ring
      _ = (1-t^2)-(1-l^2):=by rw[q9,qz]
   have qa:sqrt (1-t^2)-sqrt (1-l^2)<=((2/g)/sqrt j) * |h|:=by
    have qr:0<sqrt j:=sqrt_pos.mpr A;rw[div_mul_eq_mul_div,le_div_iff₀ qr];have z7:0<=sqrt (1-t^2)-sqrt (1-l^2) :=sNN (sqrt_le_sqrt (by linarith only[F]))
    calc (sqrt (1-t^2)-sqrt (1-l^2))*sqrt j
      <= (sqrt (1-t^2)-sqrt (1-l^2)) * (sqrt (1-t^2)+sqrt (1-l^2)):=mML q2 z7
      _ = (1-t^2)-(1-l^2):=q3
      _ <=(2/g) * |h|:=Q
   calc sqrt (1-t^2)*r-sqrt (1-l^2)*r
     = (sqrt (1-t^2)-sqrt (1-l^2))*r:=by ring
     _ <=(sqrt (1-t^2)-sqrt (1-l^2))*1 :=mML qk (sNN (sqrt_le_sqrt (by linarith only[F])))
     _ = sqrt (1-t^2)-sqrt (1-l^2):=m1 _
     _ <=(2/g)/sqrt j * |h|:=qa
  have z0 : |G*q|<=(1/g) * |h|:=by
   rw[abM]
   calc |G| * |q| <= |G| * 1:=mML (lTr qw qk) (abN _)
     _ = |G|:=m1 _
     _ <=(1/g) * |h|:=Z
  have qf:D-sqrt (1-t^2)*r =(D-sqrt (1-l^2)*r)-(sqrt (1-t^2)*r-sqrt (1-l^2)*r):=(by ring);rw[qf];have q0:=abs_sub (D-sqrt (1-l^2)*r) (sqrt (1-t^2)*r-sqrt (1-l^2)*r);rw[aON h1,aON h3] at q0;linarith only[q0,h2,z0,h4]
 rw[cR0 d e J]
 change |(-G*q+l*D)/(1-l^2)-t/sqrt (1-t^2)*r|<=M * |h|
 have qs:t/sqrt (1-t^2)*r=(t*(sqrt (1-t^2)*r))/(1-t^2):=(by have z8:=(sqrt_pos.mpr O).ne';field_simp[z8,O.ne'];rw[sq_sqrt O.le]);rw[qs];have qt:∀ (N1 N0 T A2 B1 B2:I),0<T->0<A2->j<=T->T<=A2 -> |N1-N0|<=B1 -> |N0|<=1->A2-T<=B2->0<=B1->0<=B2 -> |N1/T-N0/A2|<=B1/j+B2/(j*j):=(by intro N1 N0 T A2 B1 B2 qh z5 qb qn qi w4 qj w5 w6;have qr:N1/T-N0/A2=(N1-N0)/T+N0*(A2-T)/(T*A2):=(by field_simp[qh.ne',z5.ne'];ring);rw[qr];have e : |(N1-N0)/T|<=B1/j:=(by rw[abs_div,aOP qh];exact div_le_div₀ w5 qi A qb);have z9 : |N0*(A2-T)/(T*A2)|<=B2/(j*j):=(by have S:0<=A2-T:=sNN qn;rw[abs_div,abM,aOP (mPs qh z5),aON S];have z1 : |N0| * (A2-T)<=B2:=lTr (mMR w4 S) (by linarith only[qj]);have z2:j*j<=T*A2:=mul_le_mul qb (lTr qb qn) A.le qh.le;exact div_le_div₀ w6 z1 (mPs A A) z2);exact lTr (abs_add_le _ _) (add_le_add e z9));have qm:sqrt (1-t^2)*r<=1:=by have q9:sqrt (1-t^2)<=1:=Real.sqrt_le_one.mpr (by nlinarith[d]);exact lTr (mul_le_mul q9 qk J zL1) (by norm_num)
 have z3 : |(-G*q+l*D)-t*(sqrt (1-t^2)*r)| <=(3/g+(2/g)/sqrt j) * |h|:=by
  have h1:(-G*q+l*D)-t*(sqrt (1-t^2)*r) =(-G*q)+(l-t)*(sqrt (1-t^2)*r)+l*(D-sqrt (1-t^2)*r):=(by ring);rw[h1];have w1 : |-G*q|<=(1/g) * |h|:=(by rw[neg_mul,abs_neg,abM];exact lTr (mML (lTr qw qk) (abN _)) (by linarith only[Z]));have w2 : |(l-t)*(sqrt (1-t^2)*r)|<=(1/g) * |h|:=(by rw[abM,aON (sNN z),aON (by positivity:0<=sqrt (1-t^2)*r)];exact lTr (mML qm (sNN z)) (by linarith only[H]));have w3 : |l*(D-sqrt (1-t^2)*r)|<=(1/g+(2/g)/sqrt j) * |h|:=(by rw[abM,aOP q7];exact lTr (mMR q6.le (abN _)) (by linarith only[qe]));have q0:=lTr
   (abs_add_le (-G*q+(l-t)*(sqrt (1-t^2)*r)) (l*(D-sqrt (1-t^2)*r)))
   (add_le_add (abs_add_le (-G*q) ((l-t)*(sqrt (1-t^2)*r))) le_rfl)
  have q8:(1/g) * |h|+(1/g) * |h|+(1/g+(2/g)/sqrt j) * |h| =(3/g+(2/g)/sqrt j) * |h|:=(by ring);linarith only[q0,w1,w2,w3,q8]
 have qg : |t*(sqrt (1-t^2)*r)|<=1:=(by rw[aON (by positivity:0<=t*(sqrt (1-t^2)*r))];exact lTr (mul_le_mul e.le qm (by positivity) zL1) (by norm_num));have F:t^2<=l^2:=pow_le_pow_left₀ d.le z 2;have z4:=qt (-G*q+l*D) (t*(sqrt (1-t^2)*r)) (1-l^2) (1-t^2)
  ((3/g+(2/g)/sqrt j) * |h|) ((2/g) * |h|)
  B O X (by linarith only[F]) z3 qg Q (by positivity) (by positivity)
 have qu:(3/g+(2/g)/sqrt j) * |h| / j+(2/g) * |h| / (j*j)=M * |h|:=(by dsimp[M];ring);rwa[qu] at z4
lemma vCISLe {k:ℕ} {R δ:I} (g:0<R) (h:0<=δ) (l:δ<R/2)
 {B:Set (S2 k)} (d:MS B)
 (e:∀ z∈B,∀ r:I,0<r->r•z∈B) :
 (volume (B∩{z:S2 k | R-δ<=‖z‖/\‖z‖<=R+δ})).toReal <=(2*(k+2:I)*(3/2:I)^(k+1)/R)*δ * (volume (B∩ball (0:S2 k) R)).toReal:=by
 let S:=B∩{z:S2 k | R-δ<=‖z‖/\‖z‖<=R+δ};let F:=B∩cB (0:S2 k) (R+δ);let K:=B∩ball (0:S2 k) (R-δ);have q3:S⊆F \ K:=by intro z ⟨Q,qj,qk⟩;exact ⟨⟨Q,by simpa [mCB] using qk⟩, fun hm=>not_lt.mpr qj (by simpa [mBl] using hm.2)⟩
 have H:K⊆F:=fun z ⟨Q,hz⟩ =>
  ⟨Q,by rw[mCB,d0R];rw[mBl,d0R] at hz;linarith⟩
 have N:MS K:=d.inter measurableSet_ball;have q7:MS F:=d.inter mSCB;have J:volume F≠⊤ :=ntL (measure_closedBall_lt_top (x:=(0:S2 k)) (r:=R+δ)).ne
  (mMn inter_subset_right)
 have T:volume K≠⊤:=ntL J (mMn H)
 have n:∀ ρ:I,0<ρ -> volume (B∩ball (0:S2 k) ρ) =ofReal ((ρ/R)^(k+2))*volume (B∩ball (0:S2 k) R):=by
  intro ρ qi;let r:=ρ/R;have hr:0<r:=dPs qi g
  have q8:r•(B∩ball (0:S2 k) R)=B∩ball 0 ρ:=by
   ext z;simp only[Set.mem_smul_set,mem_inter_iff,mBl,d0R];constructor
   . rintro⟨w,⟨hwB,hwR⟩,rfl⟩;refine⟨e w hwB r hr,?_⟩
     rw[nSmul,aOP hr]
     calc r*‖w‖<r*R:=mul_lt_mul_of_pos_left hwR hr
       _ = ρ:=div_mul_cancel₀ ρ g.ne'
   . rintro⟨Q,hzρ⟩;refine⟨r⁻¹•z,⟨e z Q r⁻¹ (iP hr),?_⟩,smul_inv_smul₀ hr.ne' z⟩
     rw[nSmul,aOP (iP hr)]
     calc r⁻¹*‖z‖<r⁻¹*ρ:=mul_lt_mul_of_pos_left hzρ (iP hr)
       _ = R:=by dsimp[r];field_simp[g.ne',qi.ne']
  rw[<-q8,Measure.addHaar_smul volume r (B∩ball 0 R),fES,abs_pow,aOP hr]
 have U:volume F =ofReal (((R+δ)/R)^(k+2))*volume (B∩ball (0:S2 k) R):=by
  have q4:volume (F \ (B∩ball (0:S2 k) (R+δ)))=0:=by
   have h0:volume (cB (0:S2 k) (R+δ) \ ball (0:S2 k) (R+δ))=0:=by
    have X:volume (cB (0:S2 k) (R+δ)) =volume (ball (0:S2 k) (R+δ)):=(by rw[EuclideanSpace.volume_closedBall,EuclideanSpace.volume_ball]);have A:=measure_inter_add_sdiff (μ:=(volume:Measure (S2 k)))
     (cB (0:S2 k) (R+δ))
     (measurableSet_ball (x:=(0:S2 k)) (ε:=R+δ))
    rw[inter_eq_right.mpr ball_subset_closedBall,X] at A;have qc:volume (ball (0:S2 k) (R+δ))≠⊤ :=(mBLT (x:=(0:S2 k)) (r:=R+δ)).ne;have Y:volume (cB (0:S2 k) (R+δ) \ ball (0:S2 k) (R+δ))≠⊤ :=ntL (measure_closedBall_lt_top (x:=(0:S2 k)) (r:=R+δ)).ne
     (mMn sdiff_subset)
    have q9:=cA ENNReal.toReal A;rw[toReal_add qc Y] at q9;have qa:(volume (cB (0:S2 k) (R+δ) \ ball (0:S2 k) (R+δ))).toReal=0:=(by linarith);exact((ENNReal.toReal_eq_zero_iff _).mp qa).resolve_right Y
   refine mMN (fun z hz=>?_) h0
   exact ⟨hz.1.2,fun hb=>hz.2 ⟨hz.1.1,hb⟩⟩
  have q5:B∩ball (0:S2 k) (R+δ)⊆F:=fun z ⟨Q,hz⟩ =>
   ⟨Q,ball_subset_closedBall hz⟩
  have A:=measure_inter_add_sdiff (μ:=(volume:Measure (S2 k))) F
   (d.inter (measurableSet_ball (x:=(0:S2 k)) (ε:=R+δ)))
  rw[inter_eq_right.mpr q5,q4,aZ] at A;rw[<-A];exact n (R+δ) (by linarith)
 have Z:volume K =ofReal (((R-δ)/R)^(k+2))*volume (B∩ball (0:S2 k) R) :=n (R-δ) (by linarith);have A:=measure_inter_add_sdiff (μ:=volume) F N;rw[inter_eq_right.mpr H] at A;have G:volume (F \ K)≠⊤:=ntL J (mMn sdiff_subset);have qd:volume (B∩ball (0:S2 k) R)≠⊤ :=ntL (mBLT (x:=(0:S2 k)) (r:=R)).ne
  (mMn inter_subset_right)
 have M:(volume (F \ K)).toReal =(((R+δ)/R)^(k+2)-((R-δ)/R)^(k+2)) * (volume (B∩ball (0:S2 k) R)).toReal:=by have h1:=cA ENNReal.toReal A;have qe:0<=((R+δ)/R)^(k+2):=pow_nonneg (div_nonneg (by linarith) g.le) _;have qf:0<=((R-δ)/R)^(k+2):=pow_nonneg (div_nonneg (by linarith) g.le) _;rw[toReal_add T G,U,Z,toReal_mul,toReal_mul,tRoR qe,tRoR qf] at h1;linarith
 have q0:((R+δ)/R)^(k+2)-((R-δ)/R)^(k+2) <=(2*(k+2:I)*(3/2:I)^(k+1)/R)*δ:=by
  set u:=(R+δ)/R;set v:=(R-δ)/R;have O:0<=v:=div_nonneg (by linarith) g.le;have qg:v<=u:=div_le_div_of_nonneg_right (by linarith) g.le;have q1:u<=3/2:=(by dsimp[u];rw[div_le_iff₀ g];linarith);have qb:u^(k+2)-v^(k+2) =(u-v)*∑ j∈Finset.range (k+2),u^j*v^(k+1-j):=(by rw[mul_comm];simpa [Nat.add_sub_cancel] using (geom_sum₂_mul u v (k+2)).symm);rw[qb]
  have q2:∑ j∈Finset.range (k+2),u^j*v^(k+1-j) <=(k+2:I)*(3/2:I)^(k+1):=by
   calc ∑ j∈Finset.range (k+2),u^j*v^(k+1-j)
     <= ∑ _∈Finset.range (k+2),(3/2:I)^(k+1):=by
         refine sum_le_sum fun j hj=>?_
         have qh:j<=k+1:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
         calc u^j*v^(k+1-j)
           <= (3/2:I)^j*(3/2:I)^(k+1-j) :=mul_le_mul (pow_le_pow_left₀ (lTr O qg) q1 _)
                 (pow_le_pow_left₀ O (lTr qg q1) _) (pow_nonneg O _) (by positivity)
           _ = (3/2:I)^(j+(k+1-j)):=(pow_add _ _ _).symm
           _ = (3/2:I)^(k+1):=by rw[Nat.add_sub_of_le qh]
     _ = (k+2:I)*(3/2:I)^(k+1):=by rw[sum_const,Finset.card_range,nsmul_eq_mul];push_cast;rfl
  have q6:u-v=2*δ/R:=(by dsimp[u,v];field_simp[g.ne'];ring);rw[q6]
  calc 2*δ/R*∑ j∈Finset.range (k+2),u^j*v^(k+1-j)
    <= 2*δ/R*((k+2:I)*(3/2:I)^(k+1)) :=mML q2 (by positivity)
    _ = (2*(k+2:I)*(3/2:I)^(k+1)/R)*δ:=by ring
 calc (volume S).toReal<=(volume (F \ K)).toReal:=toReal_mono G (mMn q3)
   _ = (((R+δ)/R)^(k+2)-((R-δ)/R)^(k+2)) * (volume (B∩ball (0:S2 k) R)).toReal:=M
   _ <=(2*(k+2:I)*(3/2:I)^(k+1)/R)*δ * (volume (B∩ball (0:S2 k) R)).toReal :=mMR q0 toReal_nonneg
lemma rAPos {k:ℕ} {t:I} (A:0<t)
 {U:F4 k->S3 k} (w:∀ l,‖U l‖=1) (_hUinj:Injective U)
 {i j:F4 k} (F:i≠j)
 (B:2*t^2-1<⟪U i,U j⟫)
 (e:∀ l:F4 k,l≠i->l≠j->⟪U i,U l⟫+⟪U j,U l⟫<1+⟪U i,U j⟫)
 (d:S1 k →ₗᵢ[I] S3 k)
 (g:∀ z,⟪U i,d z⟫=0) (n:∀ z,⟪U j,d z⟫=0) :
 0<(volume (d ⁻¹' {x:S3 k | rC (U i) (U j) t+x∈plP U t /\ ‖rC (U i) (U j) t+x‖<1})).toReal:=by
 have h1pc:0<1+⟪U i,U j⟫:=(by nlinarith);let p:S3 k:=rC (U i) (U j) t;have G:‖p‖<1:=(by have q7:‖p‖^2=2*t^2/(1+⟪U i,U j⟫):=(by dsimp[p,rC];rw[nSmul,mul_pow,sqA,nA2,w i,w j];field_simp[h1pc.ne'];ring);have q6:‖p‖^2<1:=(by rw[q7,div_lt_one h1pc];linarith);nlinarith[nNN p]);have q0:⟪U i,p⟫=t:=(by dsimp[p,rC];rw[iSR,iAR,iSelf,w i,oP];field_simp[h1pc.ne']);have q1:⟪U j,p⟫=t:=by dsimp[p,rC];rw[iSR,iAR,iSelf,w j,oP,iComm (U i) (U j)];field_simp[h1pc.ne'];ring
 have M:∀ l:F4 k,l≠i->l≠j->⟪U l,p⟫<t:=fun l J K=>by
  dsimp[p,rC];rw[iSR,iAR,iComm (U i) (U l),iComm (U j) (U l)];have q8:=e l J K;have h1:t/(1+⟪U i,U j⟫)*(⟪U i,U l⟫+⟪U j,U l⟫) <
   t/(1+⟪U i,U j⟫)*(1+⟪U i,U j⟫) :=
   mul_lt_mul_of_pos_left q8 (dPs A h1pc)
  rwa[div_mul_cancel₀ _ h1pc.ne'] at h1
 have Y:∃ r:I,0<r/\r<1-‖p‖ /\ ∀ l:F4 k,l≠i->l≠j->r<t-⟪U l,p⟫:=by
  have q2:∀ᶠ r:I in 𝓝[>] 0,0<r:=self_mem_nhdsWithin
  have q3:∀ᶠ r:I in 𝓝[>] 0,r<1-‖p‖ :=nWL (gt_mem_nhds (sP G))
  have q4:∀ᶠ r:I in 𝓝[>] 0,∀ l:F4 k,l≠i->l≠j->r<t-⟪U l,p⟫:=by
   refine eventually_all.mpr fun l=>?_
   by_cases J:l=i;{exact evF fun _ h=>absurd J h}
   . by_cases K:l=j
     . exact evF fun _ _ h=>absurd K h
     . have Z:∀ᶠ r:I in 𝓝[>] 0,r<t-⟪U l,p⟫ :=nWL (gt_mem_nhds (sP (M l J K)));exact Z.mono fun r hr _ _=>hr
  exact(q2.and (q3.and q4)).exists
 obtain⟨r,X,q5,O⟩:=Y;let S:Set (S1 k):=d ⁻¹' {x:S3 k | p+x∈plP U t/\‖p+x‖<1}
 have H:ball (0:S1 k) r⊆S:=by
  intro z hz;have q9:‖z‖<r:=(by simpa [mBl] using hz);refine⟨fun l=>?_,?_⟩
  . by_cases J:l=i
    . subst J;rw[iAR,q0,g z,aZ]
    . by_cases K:l=j
      . subst K;rw[iAR,q1,n z,aZ]
      . rw[iAR]
        have qa:⟪U l,d z⟫<=‖z‖:=by
         calc ⟪U l,d z⟫ <= |⟪U l,d z⟫|:=le_abs_self _
           _ <=‖U l‖*‖d z‖:=aRI _ _
           _ = ‖z‖:=by rw[w l,d.norm_map,oM]
        linarith[O l J K]
  . calc ‖p+d z‖<=‖p‖+‖d z‖:=norm_add_le _ _
      _ = ‖p‖+‖z‖:=by rw[d.norm_map]
      _ < 1:=by linarith
 have Q:S⊆ball (0:S1 k) 2:=by
  intro z hz;rw[mBl,d0R]
  have h1:‖d z‖<=‖p+d z‖+‖p‖:=by
   calc ‖d z‖=‖(p+d z)-p‖:=by congr 1;abel
     _ <=‖p+d z‖+‖p‖:=norm_sub_le _ _
  rw[d.norm_map] at h1;linarith[hz.2]
 have T:volume S≠⊤ :=ntL (mBLT (x:=(0:S1 k)) (r:=2)).ne (mMn Q);have N:0<volume S :=lLL (Metric.measure_ball_pos volume (0:S1 k) X) (mMn H);exact ENNReal.toReal_pos N.ne' T
lemma cCSCD {k:ℕ} {t:I} (e:0<t) (g:t<1)
 {U:F4 k->S3 k} (F:∀ l,‖U l‖=1) (w:Injective U)
 (i:F4 k) (v:S3 k) (_hv:‖v‖=1) (G:⟪U i,v⟫=0)
 (d:S3 k ≃ₗᵢ[I] S3 k)
 (B:d (single 0 1)=U i)
 (H:d (single 1 1)=v) :
 let Rad:=sqrt (1-t^2)
 let ι:S2 k →ₗᵢ[I] S3 k:=d.toLinearIsometry.comp (eT (k+2))
 let v₀:S2 k:=single 0 1
 let C_i:Set (S2 k) :=
  {z:S2 k | ∀ j∈uE i,(t/Rad)*‖z‖*⟪U j,U i⟫+⟪U j,ι z⟫<=(t/Rad)*‖z‖}
 HasDerivAt (fun h:I =>
  (volume (cC (update U i (cos h•U i+sin h•v)) t)).toReal)
  (-(1/Rad^2)*∫ z in C_i∩ball (0:S2 k) Rad,⟪v₀,z⟫) 0:=by
 have qb:∀ {q r},0<=r->cR t q r 0=(t/sqrt (1-t^2))*r:=fun hr=>cR0 e g hr;have q5:∀ {q r h a},0<=r->t<cos h -> (a*cos h+q*sin h<=t*sqrt (a^2+r^2)↔a<=cR t q r h):=fun hr hc=>cRIff e hr hc;have Z:∀ {q r},0<r->HasDerivAt (fun h:I=>cR t q r h) (-q/(1-t^2)) 0:=fun hr=>cRDeriv e g hr;have qn:=cRLip e g;have qx:∀ (u:S2 k),‖u‖=1->∀ q:I,volume {z:S2 k | ⟪u,z⟫=q*‖z‖}=0 := fun u hu q=>vCon0G (norm_ne_zero_iff.mp (by rw[hu];exact one_ne_zero)) q;have qc:=@vSph0 (k+1);intro Rad ι v₀ C_i;have p4:0<1-t^2:=(by nlinarith);have qp:0<Rad:=sqrt_pos.mpr p4;have qy:Rad^2=1-t^2:=sq_sqrt p4.le
 have pe:ι v₀=v:=by
  change d (eT (k+2) (single 0 1))=v
  have z6:eT (k+2) (single (0:Fin (k+2)) (1:I)) =single (1:Fin (k+3)) (1:I):=by
   ext m;refine Fin.cases ?_ ?_ m;{simp[eT0]}
   . intro j;change (sf (k+2)).symm (0,single (0:Fin (k+2)) (1:I)) j.succ=_;rw[sfS]
     by_cases hj:j=0;{subst hj;simp};{have qs:j.succ≠(1:Fin (k+3)):=fun h=>hj (Fin.succ_injective _ h);simp[hj,qs]}
  rw[z6,H]
 have p2:∀ y:S2 k,⟪U i,ι y⟫=0:=fun y=>(by change ⟪U i,d (eT (k+2) y)⟫=0;rw[<-B,d.inner_map_map,inE0]);have qt:∀ y:S2 k,⟪v,ι y⟫=y 0:=fun y=>(by rw[<-pe,ι.inner_map_map];dsimp[v₀];rw[inner_single_left];simp);let N:I × S2 k->S3 k:=fun p=>d ((sf (k+2)).symm p);have qd:∀ a y,N (a,y)=a•U i+ι y:=fun a y=>(by dsimp[N,ι];rw[sfAdd,map_add,map_smul,B]);have Q:∀ a y,‖N (a,y)‖=sqrt (a^2+‖y‖^2):=fun a y=>(by dsimp[N];rw[d.norm_map];have pf:=sfN2 a y;rw[<-pf,sqrt_sq (nNN _)]);have qu:MeasurePreserving N volume volume :=d.measurePreserving.comp (sfMP (k+2)).symm;have T:MeasurableEmbedding N :=d.toHomeomorph.measurableEmbedding.comp (sf (k+2)).symm.measurableEmbedding
 let A:I->Set (S3 k):=fun h =>
  cC (update U i (cos h•U i+sin h•v)) t
 have S:∀ h,MS (A h):=fun h=>by
  have z6:A h={x:S3 k | ‖x‖<1} ∩⋂ l:F4 k,{x:S3 k | ⟪update U i (cos h•U i+sin h•v) l,x⟫<=t*‖x‖}:=(by ext x;simp[A,cC]);rw[z6];exact(mSLt continuous_norm.measurable msC).inter
   (MeasurableSet.iInter fun l=>mSL (ctC.inner ctI).measurable (msC.mul continuous_norm.measurable))
 have hA0:A 0=cC U t:=by dsimp[A];congr 1;ext l;by_cases p3:l=i;{subst p3;simp};{simp[update_of_ne p3]}
 have q7:∀ h:I,(volume (A h)).toReal =∫ y:S2 k,∫ a:I,(A h).indicator (1:S3 k->I) (N (a,y)):=fun h=>by
  have p5:volume (A h)≠⊤ :=ntL (mBLT (x:=(0:S3 k)) (r:=1)).ne
   (mMn fun x hx=>by simpa [mBl] using hx.1)
  have h1:(volume (A h)).toReal=∫ x:S3 k,(A h).indicator (1:S3 k->I) x:=(by change (volume (A h)).toReal=∫ x:S3 k,(A h).indicator (fun _=>(1:I)) x;rw[iIC _ (S h),sEM,m1,mRD]);rw[h1,<-qu.integral_comp T];have pr:Integrable (fun p:I × S2 k=>(A h).indicator (1:S3 k->I) (N p)) volume:=(by have pg:Integrable ((A h).indicator (1:S3 k->I)) volume :=(iII (S h)).mpr (iOC p5);exact(qu.integrable_comp_emb T).mpr pg);rw[Measure.volume_eq_prod] at pr ⊢;exact MeasureTheory.integral_prod_symm _ pr
 rw[hasDerivAt_iff_tendsto_slope]
 have z7:∀ h:I,h≠0 -> slope (fun h'=>(volume (A h')).toReal) 0 h =∫ y:S2 k,h⁻¹*∫ a:I,((A h).indicator (1:S3 k->I) (N (a,y)) - (A 0).indicator (1:S3 k->I) (N (a,y))):=by
  intro h hh;rw[slope_def_field,sZ,q7 h,q7 0]
  have w6:∀ h':I,Integrable (fun y:S2 k =>
   ∫ a:I,(A h').indicator (1:S3 k->I) (N (a,y))) volume:=fun h'=>by
   have p5:volume (A h')≠⊤ :=ntL (mBLT (x:=(0:S3 k)) (r:=1)).ne
    (mMn fun x hx=>by simpa [mBl] using hx.1)
   have ph:Integrable (fun p:I × S2 k =>
    (A h').indicator (1:S3 k->I) (N p)) (volume.prod volume):=by
    rw[<-Measure.volume_eq_prod];exact(qu.integrable_comp_emb T).mpr
     ((iII (S h')).mpr (iOC p5))
   exact ph.integral_prod_right
  rw[div_eq_inv_mul,<-integral_sub (w6 h) (w6 0),<-integral_const_mul];refine integral_congr_ae (evF fun y=>?_)
  dsimp only;congr 1
  have w7:∀ h':I,Integrable (fun a:I =>
   (A h').indicator (1:S3 k->I) (N (a,y))) volume:=fun h'=>by
   have qa3:(fun a:I=>N (a,y)) ⁻¹' A h'⊆Icc (-1:I) 1:=fun a ha=>(by have pj:‖N (a,y)‖<1:=ha.1;rw[Q] at pj;have pf:a^2+‖y‖^2<1:=(by have:=sq_sqrt (by positivity:0<=a^2+‖y‖^2);nlinarith[sqrt_nonneg (a^2+‖y‖^2)]);have ha2:a^2<=1:=(by nlinarith[sq_nonneg ‖y‖]);exact ⟨by nlinarith,by nlinarith⟩);have hbd:∀ a:I,‖(A h').indicator (1:S3 k->I) (N (a,y))‖ <=(Icc (-1:I) 1).indicator (fun _=>(1:I)) a:=fun a=>(by by_cases hm:N (a,y)∈A h';{rw[inM hm,inM (qa3 hm)];simp};{rw[inN hm,norm_zero];exact indicator_nonneg (fun _ _=>zL1) a});have q4:Integrable ((Icc (-1:I) 1).indicator (fun _:I=>(1:I))) volume :=(iII mSIcc).mpr
    (iOC (by rw[volume_Icc];exact ofReal_ne_top))
   refine Integrable.mono' q4 ?_ (evF hbd)
   exact(aSM.indicator (S h')).comp_measurable
    (T.measurable.comp (msI.prodMk msC))
  exact(integral_sub (w7 h) (w7 0)).symm
 have qe:MS C_i:=by
  have z6:C_i=⋂ j∈uE i,{z:S2 k |
   (t/Rad)*‖z‖*⟪U j,U i⟫+⟪U j,ι z⟫<=(t/Rad)*‖z‖}:=by
   ext z;simp[C_i]
  rw[z6]
  exact MeasurableSet.biInter (countable_toSet _) fun j _ =>
   mSL (((msC.mul continuous_norm.measurable).mul msC).add (ctC.inner ι.continuous).measurable) (msC.mul continuous_norm.measurable)
 have qz:-(1/Rad^2)*∫ z in C_i∩ball (0:S2 k) Rad,⟪v₀,z⟫ =∫ y:S2 k,(C_i∩ball (0:S2 k) Rad).indicator
  (fun y=>-(y 0)/(1-t^2)) y:=by
  rw[integral_indicator (qe.inter measurableSet_ball),<-integral_const_mul];refine setIntegral_congr_fun (qe.inter measurableSet_ball) fun y _=>?_
  have p6:⟪v₀,y⟫=y 0:=(by dsimp[v₀];rw[inner_single_left];simp);rw[p6,qy];ring
 rw[qz,tendsto_iff_seq_tendsto];intro u qw;have qv:∀ᶠ n in atTop,u n≠0:=qw.eventually self_mem_nhdsWithin
 have z0:Tendsto u atTop (𝓝 0):=qw.mono_right nWL;obtain⟨p1,M,q3,qa2,pd,qa7⟩:=qn;have q6:∀ᶠ n in atTop,|u n| < p1 :=z0.abs.eventually (gt_mem_nhds (by simpa using q3))
 have K:∀ h:I,|h| < p1->∀ (a:I) (y:S2 k),N (a,y)∈A h↔a^2+‖y‖^2<1/\a<=cR t (y 0) ‖y‖ h /\ ∀ j∈uE i,a*⟪U j,U i⟫+⟪U j,ι y⟫<=t*sqrt (a^2+‖y‖^2):=by
  intro h hh a y;have qf:t<cos h:=(by linarith[pd h hh]);have z8:‖N (a,y)‖<1↔a^2+‖y‖^2<1:=(by rw[Q];constructor;{intro h1;have h2:=pow_lt_pow_left₀ h1 (sqrt_nonneg _) tN0;rwa[sq_sqrt (by positivity),oP] at h2};{intro h1;rw[<-Real.sqrt_one];exact Real.sqrt_lt_sqrt (by positivity) h1});have qq:⟪cos h•U i+sin h•v,N (a,y)⟫=a*cos h+y 0*sin h:=(by simp only[qd,iAL,iAR,iSL1,inner_smul_right,cTr,iSelf,F i,p2 y,iComm (U i) v,G,qt y];ring);have qr:∀ j:F4 k,⟪U j,N (a,y)⟫=a*⟪U j,U i⟫+⟪U j,ι y⟫:=fun j=>(by rw[qd,iAR,iSR]);simp only[A,cC,mem_ofPred_eq,z8];constructor
  . rintro⟨h1,hall⟩;refine⟨h1,?_,fun j hj=>?_⟩
    . have hi:=hall i;simp only[update_self,qq,Q] at hi;exact(q5 (nNN y) qf).mp hi
    . have hj':=hall j;rw[update_of_ne (nME hj),qr,Q] at hj';exact hj'
  . rintro⟨h1,hroot,hrest⟩;refine⟨h1,fun l=>?_⟩
    by_cases p3:l=i;{subst p3;simp only[update_self,qq,Q];exact(q5 (nNN y) qf).mpr hroot};{rw[update_of_ne p3,qr,Q];exact hrest l (mEr ⟨p3,fMU l⟩)}
 let Fn:ℕ->S2 k->I:=fun n y =>
  if |u n| < p1/\u n≠0 then
   (u n)⁻¹*∫ a:I,((A (u n)).indicator (1:S3 k->I) (N (a,y)) - (A 0).indicator (1:S3 k->I) (N (a,y)))
  else 0
 have pk:(fun n=>slope (fun h'=>(volume (A h')).toReal) 0 (u n)) =ᶠ[atTop]
  fun n=>∫ y:S2 k,Fn n y:=by
  filter_upwards [q6,qv] with n h1 h2;rw[z7 (u n) h2];refine integral_congr_ae (evF fun y=>?_)
  dsimp[Fn];rw[if_pos ⟨h1,h2⟩]
 refine Tendsto.congr' pk.symm ?_
 refine tendsto_integral_of_dominated_convergence
  (bound:=(ball (0:S2 k) 1).indicator (fun _=>M)) ?_ ?_ ?_ ?_
 . intro n;dsimp[Fn];split_ifs
   . have hm:StronglyMeasurable (fun p:I × S2 k =>
      (A (u n)).indicator (1:S3 k->I) (N p) -
      (A 0).indicator (1:S3 k->I) (N p)) :=
      ((stronglyMeasurable_const.indicator (S (u n))).comp_measurable T.measurable).sub
       ((stronglyMeasurable_const.indicator (S 0)).comp_measurable T.measurable)
     exact(hm.integral_prod_left.const_mul (u n)⁻¹).aestronglyMeasurable
   . exact aestronglyMeasurable_zero
 . exact(iII measurableSet_ball).mpr
    (iOC (mBLT (x:=(0:S2 k)) (r:=1)).ne)
 . intro n;refine evF fun y=>?_
   dsimp[Fn];split_ifs with hcond
   . rcases hcond with⟨qa,qs⟩
     by_cases pq:y∈ball (0:S2 k) 1
     . rw[inM pq,abM,abs_inv];have hy1:‖y‖<=1:=(by simpa [mBl] using pq:‖y‖<1).le;have pm : |y 0|<=‖y‖:=(by have p6:⟪v₀,y⟫=y 0:=(by dsimp[v₀];rw[inner_single_left];simp);rw[<-p6];have h1:=aRI v₀ y;have qa4:‖v₀‖=1:=(by simp[v₀]);rwa[qa4,oM] at h1);let lo:=min (cR t (y 0) ‖y‖ 0) (cR t (y 0) ‖y‖ (u n));let hi:=max (cR t (y 0) ‖y‖ 0) (cR t (y 0) ‖y‖ (u n))
       have pv:∀ a:I,a ∉ Icc lo hi -> (A (u n)).indicator (1:S3 k->I) (N (a,y)) - (A 0).indicator (1:S3 k->I) (N (a,y))=0:=by
        intro a ha
        have X:N (a,y)∈A (u n)↔N (a,y)∈A 0:=by
         rw[K (u n) qa a y,K 0 (by simpa using q3) a y];constructor <;> rintro⟨h1,h2,h3⟩ <;> refine⟨h1,?_,h3⟩
         . by_contra q2;push Not at q2;exact ha ⟨lTr (min_le_left _ _) q2.le,lTr h2 (le_max_right _ _)⟩
         . by_contra q2;push Not at q2;exact ha ⟨lTr (min_le_right _ _) q2.le,lTr h2 (le_max_left _ _)⟩
        by_cases hm:N (a,y)∈A 0;{simp[hm,X.mpr hm]};{simp[hm,mt X.mp hm]}
       have p7:∀ a:I,|(A (u n)).indicator (1:S3 k->I) (N (a,y)) - (A 0).indicator (1:S3 k->I) (N (a,y))| <=(Icc lo hi).indicator (fun _=>(1:I)) a:=fun a=>by
        by_cases ha:a∈Icc lo hi
        . rw[inM ha]
          by_cases h1:N (a,y)∈A (u n) <;> by_cases h0:N (a,y)∈A 0 <;> simp[h1,h0]
        . rw[inN ha,pv a ha,abs_zero]
       have q4:Integrable ((Icc lo hi).indicator (fun _:I=>(1:I))) volume :=(iII mSIcc).mpr
        (iOC (by rw[volume_Icc];exact ofReal_ne_top))
       have z9:Integrable (fun a:I =>
        (A (u n)).indicator (1:S3 k->I) (N (a,y)) -
        (A 0).indicator (1:S3 k->I) (N (a,y))) volume:=by
        refine Integrable.mono' q4 ?_
         (evF fun a=>by simpa [rNA] using p7 a)
        have ps:Mb (fun a:I=>N (a,y)) :=T.measurable.comp (msI.prodMk msC);exact((aSM.indicator (S (u n))).comp_measurable ps).sub
         ((aSM.indicator (S 0)).comp_measurable ps)
       have p8 : |∫ a:I,((A (u n)).indicator (1:S3 k->I) (N (a,y)) - (A 0).indicator (1:S3 k->I) (N (a,y)))|<=M * |u n|:=by
        calc _<=∫ a:I,|(A (u n)).indicator (1:S3 k->I) (N (a,y)) - (A 0).indicator (1:S3 k->I) (N (a,y))|:=abs_integral_le_integral_abs
          _ <=∫ a:I,(Icc lo hi).indicator (fun _=>(1:I)) a :=integral_mono z9.abs q4 p7
          _ = (volume (Icc lo hi)).toReal:=by rw[iIC _ mSIcc,sEM,m1,mRD]
          _ = |cR t (y 0) ‖y‖ (u n)-cR t (y 0) ‖y‖ 0|:=by
                rw[volume_Icc,tRoR (sNN min_le_max)];dsimp[lo,hi]
                rcases le_total (cR t (y 0) ‖y‖ 0) (cR t (y 0) ‖y‖ (u n)) with O | O;{rw[max_eq_right O,min_eq_left O,aON (sNN O)]};{rw[max_eq_left O,min_eq_right O,abs_of_nonpos (sub_nonpos.mpr O)];ring}
          _ <=M * |u n|:=qa7 (y 0) ‖y‖ (u n) pm hy1 qa
       have w8:0 < |u n|:=abs_pos.mpr qs
       calc |u n|⁻¹*_ <= |u n|⁻¹*(M * |u n|):=mML p8 (iP w8).le
         _ = M:=by field_simp[w8.ne']
     . rw[inN pq];have qa9:1<=‖y‖:=(by simpa [mBl] using pq);have qg:∀ a:I,(A (u n)).indicator (1:S3 k->I) (N (a,y)) - (A 0).indicator (1:S3 k->I) (N (a,y))=0:=fun a=>(by have z1:∀ h':I,N (a,y) ∉ A h':=fun h' hm=>(by have pj:=hm.1;rw[Q] at pj;have h1:1<=sqrt (a^2+‖y‖^2):=(by rw[<-Real.sqrt_one];exact sqrt_le_sqrt (by nlinarith[sq_nonneg a]));linarith);simp only[inN (z1 (u n)),inN (z1 0),sS]);simp_rw[qg];simp
   . simp only[abs_zero];exact indicator_nonneg (fun _ _=>qa2) y
 ·
  have z2:∀ j∈uE i,volume {y:S2 k | (t/Rad)*‖y‖*⟪U j,U i⟫+⟪U j,ι y⟫=(t/Rad)*‖y‖}=0:=by
   intro j hj;have hji:j≠i:=nME hj;let wj:S2 k:=(sf (k+2) (d.symm (U j))).2;have w1:∀ y:S2 k,⟪wj,y⟫=⟪U j,ι y⟫:=fun y=>(by have h1:⟪U j,ι y⟫=⟪d.symm (U j),eT (k+2) y⟫:=(by change ⟪U j,d (eT (k+2) y)⟫=_;rw[<-d.inner_map_map (d.symm (U j)),d.apply_symm_apply]);rw[h1];have p9:d.symm (U j) =(sf (k+2) (d.symm (U j))).1•single 0 1+eT (k+2) wj:=(by dsimp[wj];rw[<-sfAdd,(sf (k+2)).symm_apply_apply]);rw[p9,iAL,iSL,inE0,m0,zA,(eT (k+2)).inner_map_map]);have pa:{y:S2 k | (t/Rad)*‖y‖*⟪U j,U i⟫+⟪U j,ι y⟫=(t/Rad)*‖y‖} ={y:S2 k | ⟪wj,y⟫=((t/Rad)*(1-⟪U j,U i⟫))*‖y‖}:=(by ext y;simp only[mem_ofPred_eq,<-w1 y];constructor <;> intro h <;> linarith);rw[pa]
   by_cases pt:wj=0
   ·
    have qaa:⟪U j,U i⟫<1:=(by have pf:0<‖U j-U i‖^2:=sqP (nP (sub_ne_zero.mpr fun h=>hji (w h)));rw[nS2,F j,F i] at pf;linarith);have qa8:0<(t/Rad)*(1-⟪U j,U i⟫):=mPs (dPs e qp) (by linarith);have pw:{y:S2 k | ⟪wj,y⟫=((t/Rad)*(1-⟪U j,U i⟫))*‖y‖}⊆{0}:=(by intro y hy;simp only[mem_ofPred_eq,pt,i0L] at hy;have hny:‖y‖=0:=(by nlinarith);exact mem_singleton_iff.mpr (norm_eq_zero.mp hny));exact mMN pw (measure_singleton 0)
   . have px:0<‖wj‖:=nP pt;let uj:S2 k:=‖wj‖⁻¹•wj;have huj:‖uj‖=1:=(by rw[nSmul,aOP (iP px),iMC px.ne']);have py:{y:S2 k | ⟪wj,y⟫=((t/Rad)*(1-⟪U j,U i⟫))*‖y‖} ={y:S2 k | ⟪uj,y⟫=(((t/Rad)*(1-⟪U j,U i⟫))/‖wj‖)*‖y‖}:=(by ext y;simp only[mem_ofPred_eq,uj,iSL];constructor;{intro h;rw[h];ring};{intro h;have:=cA (‖wj‖ * ·) h;field_simp[px.ne',qp.ne'] at this ⊢;linarith});rw[py];exact qx uj huj _
  have w2:volume ({y:S2 k | ‖y‖=0} ∪({y:S2 k | ‖y‖=Rad} ∪⋃ j∈uE i,{y:S2 k |
   (t/Rad)*‖y‖*⟪U j,U i⟫+⟪U j,ι y⟫=(t/Rad)*‖y‖}))=0 :=
   measure_union_null (qc 0) (measure_union_null (qc Rad) ((measure_biUnion_null_iff (countable_toSet _)).mpr z2))
  have hae:∀ᵐ y:S2 k ∂volume,‖y‖≠0/\‖y‖≠Rad /\ ∀ j∈uE i,(t/Rad)*‖y‖*⟪U j,U i⟫+⟪U j,ι y⟫≠(t/Rad)*‖y‖:=by
   rw[ae_iff];refine mMN (fun y hy=>?_) w2
   simp only[mem_ofPred_eq,not_and,not_forall,not_not] at hy
   by_cases h0:‖y‖=0;{exact Or.inl h0}
   . by_cases hR:‖y‖=Rad
     . exact Or.inr (Or.inl hR)
     . obtain⟨j,hj,z6⟩:=hy h0 hR;exact Or.inr (Or.inr (mem_biUnion hj z6))
  filter_upwards [hae] with y ⟨hy0,hyR,hyW⟩;have w9:0<‖y‖:=lLN (nNN y) (Ne.symm hy0);set J:=cR t (y 0) ‖y‖ 0;have q8:J=(t/Rad)*‖y‖:=qb (nNN y);have Y:J^2+‖y‖^2=‖y‖^2/Rad^2:=(by rw[q8,mul_pow,div_pow,qy];field_simp[p4.ne'];ring);have q9:sqrt (J^2+‖y‖^2)=‖y‖/Rad:=(by rw[Y,Real.sqrt_div (sq_nonneg _),sqrt_sq (nNN y),sqrt_sq qp.le]);have qh:Tendsto (fun n=>cR t (y 0) ‖y‖ (u n)) atTop (𝓝 J) :=((Z w9).continuousAt.tendsto).comp z0
  by_cases z4:y∈C_i∩ball (0:S2 k) Rad
  ·
   rw[inM z4];have pn:‖y‖<Rad:=(by simpa [mBl] using z4.2);have w3:J^2+‖y‖^2<1:=(by rw[Y,div_lt_one (sqP qp)];exact pow_lt_pow_left₀ pn (nNN y) tN0);have w4:∀ j∈uE i,J*⟪U j,U i⟫+⟪U j,ι y⟫<t*sqrt (J^2+‖y‖^2):=fun j hj=>by rw[q9,q8];have O:=z4.1 j hj;have qs:=hyW j hj;have pj:(t/Rad)*‖y‖*⟪U j,U i⟫+⟪U j,ι y⟫<(t/Rad)*‖y‖:=lLN O qs;have:t*(‖y‖/Rad)=(t/Rad)*‖y‖:=(by ring);linarith
   have qi:∀ᶠ a:I in 𝓝 J,a^2+‖y‖^2<1 /\ ∀ j∈uE i,a*⟪U j,U i⟫+⟪U j,ι y⟫<=t*sqrt (a^2+‖y‖^2):=by
    have h1:∀ᶠ a:I in 𝓝 J,a^2+‖y‖^2<1 :=(by fun_prop:Ct fun a:I=>a^2+‖y‖^2).continuousAt.eventually (gt_mem_nhds w3)
    have h2:∀ᶠ a:I in 𝓝 J,∀ j∈uE i,a*⟪U j,U i⟫+⟪U j,ι y⟫<=t*sqrt (a^2+‖y‖^2):=by
     refine eventually_all.mpr fun j=>?_
     by_cases hj:j∈uE i
     . have hc:Ct fun a:I=>t*sqrt (a^2+‖y‖^2)-(a*⟪U j,U i⟫+⟪U j,ι y⟫):=by
        fun_prop
       exact(hc.continuousAt.eventually (lt_mem_nhds (sP (w4 j hj)))).mono
        fun a ha _=>by linarith
     . exact evF fun _ h=>absurd h hj
    exact h1.and h2
   rw[Metric.eventually_nhds_iff] at qi;obtain⟨δ,hδ,qm⟩:=qi;have qj:∀ᶠ n in atTop,|cR t (y 0) ‖y‖ (u n)-J| < δ:=(by have:=qh.eventually (ball_mem_nhds J hδ);exact this.mono fun n hn=>by simpa [mBl,dist_eq] using hn);have z3:Tendsto (fun n=>(u n)⁻¹*(cR t (y 0) ‖y‖ (u n)-J)) atTop
    (𝓝 (-(y 0)/(1-t^2))):=by
    have pp:=(hasDerivAt_iff_tendsto_slope.mp (Z (q:=y 0) w9)).comp qw;refine pp.congr' (qv.mono fun n hn=>?_)
    simp only[comp_apply,slope_def_field,sZ,div_eq_inv_mul];rfl
   refine z3.congr' ?_
   filter_upwards [q6,qv,qj] with n qa qs z5;dsimp[Fn];rw[if_pos ⟨qa,qs⟩];congr 1;set q0:=cR t (y 0) ‖y‖ (u n)
   have qk:∀ a:I,min J q0<=a->a<=max J q0 -> a^2+‖y‖^2<1/\∀ j∈uE i,a*⟪U j,U i⟫+⟪U j,ι y⟫<=t*sqrt (a^2+‖y‖^2):=fun a hlo hhi=>by
    apply qm;rw[dist_eq]
    rcases le_total J q0 with O | O;{rw[min_eq_left O] at hlo;rw[max_eq_right O] at hhi;rw[aON (by linarith)] at z5;rw[aON (by linarith)];linarith};{rw[min_eq_right O] at hlo;rw[max_eq_left O] at hhi;rw[abs_of_nonpos (by linarith)] at z5;rw[abs_of_nonpos (by linarith)];linarith}
   rcases le_total J q0 with O | O
   . have w5:∀ a:I,(A (u n)).indicator (1:S3 k->I) (N (a,y)) - (A 0).indicator (1:S3 k->I) (N (a,y)) =(Ioc J q0).indicator (fun _=>(1:I)) a:=fun a=>by
      by_cases ha:a∈Ioc J q0
      . rw[inM ha];obtain⟨h1,h2⟩:=qk a (by rw[min_eq_left O];exact ha.1.le) (by rw[max_eq_right O];exact ha.2);have pz:N (a,y)∈A (u n):=(K (u n) qa a y).mpr ⟨h1,ha.2,h2⟩
        have q1:N (a,y) ∉ A 0:=fun hm =>
         not_lt.mpr ((K 0 (by simpa using q3) a y).mp hm).2.1 ha.1
        simp[pz,q1]
      . rw[inN ha]
        have X:N (a,y)∈A (u n)↔N (a,y)∈A 0:=by
         rw[K (u n) qa a y,K 0 (by simpa using q3) a y];constructor <;> rintro⟨h1,h2,h3⟩ <;> refine⟨h1,?_,h3⟩
         . by_contra q2;push Not at q2;exact ha ⟨q2,h2⟩
         . linarith
        by_cases q1:N (a,y)∈A 0;{simp[q1,X.mpr q1]};{simp[q1,mt X.mp q1]}
     simp_rw[w5];rw[iIC _ mSIoc,sEM,m1,mRD,volume_Ioc,tRoR (sNN O)]
   . have w5:∀ a:I,(A (u n)).indicator (1:S3 k->I) (N (a,y)) - (A 0).indicator (1:S3 k->I) (N (a,y)) =(Ioc q0 J).indicator (fun _=>(-1:I)) a:=fun a=>by
      by_cases ha:a∈Ioc q0 J
      . rw[inM ha];obtain⟨h1,h2⟩:=qk a (by rw[min_eq_right O];exact ha.1.le) (by rw[max_eq_left O];exact ha.2);have q1:N (a,y)∈A 0:=(K 0 (by simpa using q3) a y).mpr ⟨h1,ha.2,h2⟩
        have pz:N (a,y) ∉ A (u n):=fun hm =>
         not_lt.mpr ((K (u n) qa a y).mp hm).2.1 ha.1
        simp[pz,q1]
      . rw[inN ha]
        have X:N (a,y)∈A (u n)↔N (a,y)∈A 0:=by
         rw[K (u n) qa a y,K 0 (by simpa using q3) a y];constructor <;> rintro⟨h1,h2,h3⟩ <;> refine⟨h1,?_,h3⟩
         . linarith
         . by_contra q2;push Not at q2;exact ha ⟨q2,h2⟩
        by_cases q1:N (a,y)∈A 0;{simp[q1,X.mpr q1]};{simp[q1,mt X.mp q1]}
     simp_rw[w5];rw[iIC _ mSIoc,sEM,mRD,volume_Ioc,tRoR (sNN O)];ring
  ·
   rw[inN z4]
   have qa5:1<J^2+‖y‖^2 \/ ∃ j∈uE i,t*sqrt (J^2+‖y‖^2)<J*⟪U j,U i⟫+⟪U j,ι y⟫:=by
    by_cases pu:‖y‖<Rad
    . right;have pc:¬ (∀ j∈uE i,(t/Rad)*‖y‖*⟪U j,U i⟫+⟪U j,ι y⟫<=(t/Rad)*‖y‖) := fun hC=>z4 ⟨hC,by simpa [mBl] using pu⟩;push Not at pc;obtain⟨j,hj,q2⟩:=pc;refine⟨j,hj,?_⟩
      rw[q9,q8];have:t*(‖y‖/Rad)=(t/Rad)*‖y‖:=(by ring);linarith
    . left;have qa6:Rad<‖y‖:=lLN (not_lt.mp pu) hyR.symm;rw[Y,one_lt_div (sqP qp)];exact pow_lt_pow_left₀ qa6 qp.le tN0
   have qi:∀ᶠ a:I in 𝓝 J,1<a^2+‖y‖^2 \/ ∃ j∈uE i,t*sqrt (a^2+‖y‖^2)<a*⟪U j,U i⟫+⟪U j,ι y⟫:=by
    rcases qa5 with h1 | ⟨j,hj,h2⟩;{exact((by fun_prop:Ct fun a:I=>a^2+‖y‖^2).continuousAt.eventually (lt_mem_nhds h1)).mono fun a ha=>Or.inl ha}
    . have hc:Ct fun a:I=>(a*⟪U j,U i⟫+⟪U j,ι y⟫)-t*sqrt (a^2+‖y‖^2):=by
       fun_prop
      exact(hc.continuousAt.eventually (lt_mem_nhds (sP h2))).mono fun a ha =>
       Or.inr ⟨j,hj,by linarith⟩
   rw[Metric.eventually_nhds_iff] at qi;obtain⟨δ,hδ,qm⟩:=qi;have qj:∀ᶠ n in atTop,|cR t (y 0) ‖y‖ (u n)-J| < δ :=(qh.eventually (ball_mem_nhds J hδ)).mono fun n hn=>(by simpa [mBl,dist_eq] using hn);refine tCN.congr' ?_
   filter_upwards [q6,qv,qj] with n qa qs z5;dsimp[Fn];rw[if_pos ⟨qa,qs⟩];set q0:=cR t (y 0) ‖y‖ (u n)
   have qg:∀ a:I,(A (u n)).indicator (1:S3 k->I) (N (a,y)) - (A 0).indicator (1:S3 k->I) (N (a,y))=0:=fun a=>by
    by_cases p0:min J q0<=a/\a<=max J q0
    . have qa0:dist a J<δ:=by
       rw[dist_eq]
       rcases le_total J q0 with O | O;{rw[min_eq_left O,max_eq_right O] at p0;rw[aON (by linarith)] at z5;rw[aON (by linarith)];linarith};{rw[min_eq_right O,max_eq_left O] at p0;rw[abs_of_nonpos (by linarith)] at z5;rw[abs_of_nonpos (by linarith)];linarith}
      have qa1:=qm qa0
      have z1:∀ h':I,|h'| < p1->N (a,y) ∉ A h':=fun h' hh' hm=>by
       obtain⟨h1,_,h3⟩:=(K h' hh' a y).mp hm
       rcases qa1 with qab | ⟨j,hj,qac⟩;{linarith};{linarith[h3 j hj]}
      simp[z1 (u n) qa,z1 0 (by simpa using q3)]
    . have X:N (a,y)∈A (u n)↔N (a,y)∈A 0:=by
       rw[K (u n) qa a y,K 0 (by simpa using q3) a y];constructor <;> rintro⟨h1,h2,h3⟩ <;> refine⟨h1,?_,h3⟩
       . by_contra q2;push Not at q2;exact p0 ⟨lTr (min_le_left _ _) q2.le,lTr h2 (le_max_right _ _)⟩
       . by_contra q2;push Not at q2;exact p0 ⟨lTr (min_le_right _ _) q2.le,lTr h2 (le_max_left _ _)⟩
      by_cases q1:N (a,y)∈A 0;{simp[q1,X.mpr q1]};{simp[q1,mt X.mp q1]}
   simp[qg]
lemma fBVCD {k:ℕ} {t:I} (B:0<t) (H:t<1)
 {U:F4 k->S3 k} (w:∀ l,‖U l‖=1) (G:Injective U)
 (i:F4 k)
 (d:S3 k ≃ₗᵢ[I] S3 k)
 (_hR0:d (single 0 1)=U i)
 (e:S2 k) (g:‖e‖=1) :
 let Rad:=sqrt (1-t^2)
 let ι:S2 k →ₗᵢ[I] S3 k:=d.toLinearIsometry.comp (eT (k+2))
 let C_i:Set (S2 k) :=
  {z:S2 k | ∀ j∈uE i,(t/Rad)*‖z‖*⟪U j,U i⟫+⟪U j,ι z⟫<=(t/Rad)*‖z‖}
 let Q1:I->Set (S2 k):=fun ε =>
  {z:S2 k | ‖z-ε•e‖<Rad /\ ∀ j∈uE i,t*⟪U j,U i⟫+⟪U j,ι z⟫<=t}
 HasDerivAt (fun ε:I=>(volume (Q1 ε)).toReal)
  (((k+3:I)/Rad^2)*∫ z in C_i∩ball (0:S2 k) Rad,⟪e,z⟫) 0:=by
 have z1:=@rDD k;have w6:=@vCISLe k;have qd:∀ (u:S2 k),‖u‖=1->∀ q:I,volume {z:S2 k | ⟪u,z⟫=q*‖z‖}=0 := fun u hu q=>vCon0G (norm_ne_zero_iff.mp (by rw[hu];exact one_ne_zero)) q;intro Rad ι C_i Q1;have pt:0<1-t^2:=(by nlinarith);have Q:0<Rad:=sqrt_pos.mpr pt
 have q2:MS C_i:=by
  have qh:C_i=⋂ j∈uE i,{z:S2 k |
   (t/Rad)*‖z‖*⟪U j,U i⟫+⟪U j,ι z⟫<=(t/Rad)*‖z‖}:=by ext z;simp[C_i]
  rw[qh]
  exact MeasurableSet.biInter (countable_toSet _) fun j _ =>
   mSL (((msC.mul continuous_norm.measurable).mul msC).add (ctC.inner ι.continuous).measurable) (msC.mul continuous_norm.measurable)
 have qi:∀ z∈C_i,∀ r:I,0<r->r•z∈C_i:=fun z hz r hr j hj=>(by have hjz:=hz j hj;rw[nSmul,aOP hr,map_smul,iSR];have pu:=mML hjz hr.le;linarith);let K1:I->Set (S2 k):=fun ε=>{z∈C_i | ‖z-ε•e‖<Rad};have qw:=z1 Q e q2 qi
 let K:Set (S2 k) :=
  {z:S2 k | ∀ j∈uE i,t*⟪U j,U i⟫+⟪U j,ι z⟫<=t}
 have qj:MS K:=by
  have qh:K=⋂ j∈uE i,{z:S2 k | t*⟪U j,U i⟫+⟪U j,ι z⟫<=t}:=(by ext z;simp[K]);rw[qh]
  exact MeasurableSet.biInter (countable_toSet _) fun j _ =>
   mSL (msC.add (ctC.inner ι.continuous).measurable) msC
 let M:I->Set (S2 k):=fun O =>
  ⋃ j∈uE i,{z:S2 k | |⟪U j,ι z⟫-(t/Rad)*(1-⟪U j,U i⟫)*‖z‖|<=O*‖z‖}
 have T:∀ O,MS (M O):=fun O =>
  MeasurableSet.biUnion (countable_toSet _) fun j _ =>
   mSL (((ctC.inner ι.continuous).sub (ctC.mul continuous_norm)).abs.measurable) (msC.mul continuous_norm.measurable)
 have qk:∀ O,∀ z∈M O,∀ r:I,0<r->r•z∈M O:=fun O z hz r hr=>by
  obtain⟨j,hj,w4⟩:=mem_iUnion₂.mp hz;refine mem_iUnion₂.mpr ⟨j,hj,?_⟩
  simp only[mem_ofPred_eq,map_smul,inner_smul_right,nSmul,aOP hr];have h1:r*⟪U j,ι z⟫-t/Rad*(1-⟪U j,U i⟫)*(r*‖z‖) =r*(⟪U j,ι z⟫-t/Rad*(1-⟪U j,U i⟫)*‖z‖):=(by ring);rw[h1,abM,aOP hr];have pu:=mML w4 hr.le;linarith
 have qm:Tendsto (fun n:ℕ=>(volume (M (1/((n:I)+1))∩ball (0:S2 k) Rad)).toReal)
  atTop (𝓝 0):=by
  let F:ℕ->Set (S2 k):=fun n=>M (1/((n:I)+1))∩ball 0 Rad
  have pd:Antitone F:=fun m n hmn z ⟨hzB,hzR⟩=>by
   refine⟨?_,hzR⟩
   obtain⟨j,hj,w4⟩:=mem_iUnion₂.mp hzB;refine mem_iUnion₂.mpr ⟨j,hj,?_⟩
   have qx:(1:I)/((n:I)+1)<=1/((m:I)+1) :=one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1);have:=mMR qx (nNN z);simp only[mem_ofPred_eq] at w4 ⊢;linarith
  have q7:volume (⋂ n:ℕ,F n)=0:=by
   have pv:(⋂ n:ℕ,F n)⊆⋃ j∈uE i,{z:S2 k | ⟪U j,ι z⟫=(t/Rad)*(1-⟪U j,U i⟫)*‖z‖}:=by
    intro z hz;have w7:∀ n:ℕ,∃ j∈uE i,|⟪U j,ι z⟫-(t/Rad)*(1-⟪U j,U i⟫)*‖z‖|<=(1/((n:I)+1))*‖z‖:=fun n=>(by obtain⟨j,hj,w4⟩:=mem_iUnion₂.mp (mem_iInter.mp hz n).1;exact ⟨j,hj,w4⟩);by_contra pc;simp only[mem_iUnion,mem_ofPred_eq,not_exists] at pc
    have w8:∀ j∈uE i,0 < |⟪U j,ι z⟫-(t/Rad)*(1-⟪U j,U i⟫)*‖z‖|:=fun j hj =>
     abs_pos.mpr (sub_ne_zero.mpr (pc j hj))
    have pw:(uE i).Nonempty:=by
     refine⟨if i=0 then 1 else 0,mEr ⟨?_,fMU _⟩⟩
     split_ifs with hi0;{rw[hi0];exact Fin.zero_ne_one.symm};{exact Ne.symm hi0}
    let q3:=(uE i).inf' pw
     (fun j => |⟪U j,ι z⟫-(t/Rad)*(1-⟪U j,U i⟫)*‖z‖|)
    have qn:0<q3:=(Finset.lt_inf'_iff pw).mpr w8;obtain⟨n,hn⟩:=exists_nat_gt (‖z‖/q3);obtain⟨j,hj,qx⟩:=w7 n;have hmj:q3 <= |⟪U j,ι z⟫-(t/Rad)*(1-⟪U j,U i⟫)*‖z‖|:=Finset.inf'_le _ hj;have h1:q3<=‖z‖/((n:I)+1):=(by have:1/((n:I)+1)*‖z‖=‖z‖/((n:I)+1):=(by ring);linarith);have h2:(n:I)+1>‖z‖/q3:=(by linarith);have h3:‖z‖<((n:I)+1)*q3:=(div_lt_iff₀ qn).mp h2;have h4:q3*((n:I)+1)<=‖z‖:=(le_div_iff₀ (by positivity:(0:I)<(n:I)+1)).mp h1;linarith
   refine mMN pv ((measure_biUnion_null_iff (countable_toSet _)).mpr fun j hj=>?_)
   have hji:j≠i:=nME hj;let wj:S2 k:=(sf (k+2) (d.symm (U j))).2;have qp:∀ y:S2 k,⟪wj,y⟫=⟪U j,ι y⟫:=fun y=>(by have h1:⟪U j,ι y⟫=⟪d.symm (U j),eT (k+2) y⟫:=(by change ⟪U j,d (eT (k+2) y)⟫=_;rw[<-d.inner_map_map (d.symm (U j)),d.apply_symm_apply]);rw[h1];have z2:d.symm (U j) =(sf (k+2) (d.symm (U j))).1•single 0 1+eT (k+2) wj:=(by dsimp[wj];rw[<-sfAdd,(sf (k+2)).symm_apply_apply]);rw[z2,iAL,iSL,inE0,m0,zA,(eT (k+2)).inner_map_map]);simp_rw[<-qp]
   by_cases pa:wj=0
   . have qa4:⟪U j,U i⟫<1:=by
      have hsq:0<‖U j-U i‖^2:=sqP (nP (sub_ne_zero.mpr fun h=>hji (G h)));rw[nS2,w j,w i] at hsq;linarith
     have qa2:0<(t/Rad)*(1-⟪U j,U i⟫):=mPs (dPs B Q) (by linarith);refine mMN (fun z hz=>?_) (measure_singleton (0:S2 k))
     simp only[mem_ofPred_eq,pa,i0L] at hz;exact mem_singleton_iff.mpr (norm_eq_zero.mp (by nlinarith))
   . have pe:0<‖wj‖:=nP pa;let uj:S2 k:=‖wj‖⁻¹•wj;have huj:‖uj‖=1:=(by rw[nSmul,aOP (iP pe),iMC pe.ne']);have pf:{z:S2 k | ⟪wj,z⟫=(t/Rad)*(1-⟪U j,U i⟫)*‖z‖} ={z:S2 k | ⟪uj,z⟫=((t/Rad)*(1-⟪U j,U i⟫)/‖wj‖)*‖z‖}:=(by ext z;simp only[mem_ofPred_eq,uj,iSL];constructor;{intro h;rw[h];ring};{intro h;have:=cA (‖wj‖ * ·) h;field_simp[pe.ne',Q.ne'] at this ⊢;linarith});rw[pf];exact qd uj huj _
  have qt:=tendsto_measure_iInter_atTop (μ:=(volume:Measure (S2 k)))
   (fun n=>((T _).inter measurableSet_ball).nullMeasurableSet) pd
   ⟨0,(lLe (mMn inter_subset_right) (mBLT (x:=(0:S2 k)) (r:=Rad))).ne⟩
  rw[q7] at qt;have z3:=(ENNReal.continuousAt_toReal (by simp)).tendsto.comp qt;simpa only[Function.comp_def,ENNReal.toReal_zero] using z3
 have qy:∀ (ε O:I),|ε| < Rad/2->(4*t/Rad^2) * |ε|<=O -> |((volume (Q1 ε)).toReal-(volume (Q1 0)).toReal) - ((volume (K1 ε)).toReal-(volume (K1 0)).toReal)| <=(volume (M O∩{z:S2 k | Rad - |ε|<=‖z‖/\‖z‖<=Rad + |ε|})).toReal:=by
  intro ε O q9 qv;let J:Set (S2 k):={z | ‖z-ε•e‖<Rad};let N:Set (S2 k):={z | ‖z‖<Rad};have qu:MS J:=mSLt (ctI.sub ctC).norm.measurable msC;have z4:MS N:=mSLt continuous_norm.measurable msC;have w9:Q1 ε=K∩J:=(by ext z;exact and_comm);have p0:Q1 0=K∩N:=(by ext z;simp only[Q1,K,N,mem_inter_iff,mem_ofPred_eq,zero_smul,sZ];exact and_comm);have p1:K1 ε=C_i∩J:=rfl;have p2:K1 0=C_i∩N:=(by ext z;simp only[K1,N,mem_inter_iff,mem_ofPred_eq,zero_smul,sZ]);have q0:volume J≠⊤:=(by have qh:J=ball (ε•e) Rad:=(by ext z;simp[J,mBl,dist_eq_norm]);rw[qh];exact(mBLT (x:=ε•e) (r:=Rad)).ne);have X:volume N≠⊤:=(by have qh:N=ball (0:S2 k) Rad:=(by ext z;simp[N,mBl]);rw[qh];exact(mBLT (x:=(0:S2 k)) (r:=Rad)).ne);have q1:∀ A:Set (S2 k),(volume (A∩J)).toReal-(volume (A∩N)).toReal =(volume (A∩(J \ N))).toReal-(volume (A∩(N \ J))).toReal:=fun A=>(by have h1:=measure_inter_add_sdiff (μ:=(volume:Measure (S2 k))) (A∩J) z4;have h2:=measure_inter_add_sdiff (μ:=(volume:Measure (S2 k))) (A∩N) qu;have z5:(A∩J)∩N=A∩(J∩N):=inter_assoc A J N;have z6:(A∩J) \ N=A∩(J \ N):=Set.inter_sdiff_assoc A J N;have px:(A∩N)∩J=A∩(J∩N):=(by rw[inter_assoc,inter_comm N J]);have py:(A∩N) \ J=A∩(N \ J):=Set.inter_sdiff_assoc A N J;rw[z5,z6] at h1;rw[px,py] at h2;have p3:volume (A∩(J∩N))≠⊤:=ntL X (mMn fun z hz=>hz.2.2);have pg:volume (A∩(J \ N))≠⊤:=ntL q0 (mMn fun z hz=>hz.2.1);have hf3:volume (A∩(N \ J))≠⊤:=ntL X (mMn fun z hz=>hz.2.1);have ph:=cA ENNReal.toReal h1;rw[toReal_add p3 pg] at ph;have pj:=cA ENNReal.toReal h2;rw[toReal_add p3 hf3] at pj;linarith);rw[w9,p0,p1,p2,q1 K,q1 C_i];let qq:Set (S2 k):={z | Rad - |ε|<=‖z‖/\‖z‖<=Rad + |ε|};have q4:J \ N⊆qq:=fun z ⟨h1,h2⟩=>by have h1':‖z-ε•e‖<Rad:=h1;have hge:Rad<=‖z‖:=not_lt.mp h2;have pz:‖z‖ - |ε|<=‖z-ε•e‖:=(by have:=norm_sub_norm_le z (ε•e);rwa[nSmul,g,m1] at this);exact ⟨by linarith[abN ε],by linarith⟩
  have q5:N \ J⊆qq:=fun z ⟨h1,h2⟩=>by
   have h1':‖z‖<Rad:=h1;have hge:Rad<=‖z-ε•e‖:=not_lt.mp h2
   have pz:‖z-ε•e‖<=‖z‖ + |ε|:=by
    calc ‖z-ε•e‖<=‖z‖+‖ε•e‖:=norm_sub_le _ _
      _ = ‖z‖ + |ε|:=by rw[nSmul,g,m1]
   exact ⟨by linarith,by linarith[abN ε]⟩
  have q6:∀ z∈qq,(z∈K \ C_i\/z∈C_i \ K)->z∈M O:=by
   intro z ⟨hlo,hhi⟩ pr;have p4:Rad/2<‖z‖:=(by linarith);have qa3 : |‖z‖-Rad| <= |ε|:=abs_le.mpr ⟨by linarith,by linarith⟩
   have pk:∃ j∈uE i,|⟪U j,ι z⟫-(t/Rad)*(1-⟪U j,U i⟫)*‖z‖|<=(2*t/Rad) * |ε|:=by
    rcases pr with⟨hP,qa⟩ | ⟨hC,qb⟩
    . simp only[C_i,mem_ofPred_eq,not_forall] at qa;obtain⟨j,hj,hgt⟩:=qa;have qx:=hP j hj;have qr:1-⟪U j,U i⟫<=2:=(by have:=aRI (U j) (U i);rw[w j,w i,m1] at this;linarith[(abs_le.mp this).1]);have pm:0<=1-⟪U j,U i⟫:=(by have:=aRI (U j) (U i);rw[w j,w i,m1] at this;linarith[(abs_le.mp this).2]);refine⟨j,hj,?_⟩
      rw[aOP (by linarith:0<⟪U j,ι z⟫-(t/Rad)*(1-⟪U j,U i⟫)*‖z‖)];have h1:⟪U j,ι z⟫-(t/Rad)*(1-⟪U j,U i⟫)*‖z‖ <=(t/Rad)*(1-⟪U j,U i⟫)*(Rad-‖z‖):=(by have z7:(t/Rad)*(1-⟪U j,U i⟫)*Rad=t*(1-⟪U j,U i⟫):=(by field_simp[Q.ne']);linarith);have h2:Rad-‖z‖ <= |ε|:=by linarith
      calc _<=(t/Rad)*(1-⟪U j,U i⟫) * |ε| :=lTr h1 (mML h2 (by positivity))
        _ <=(t/Rad)*2 * |ε|:=mMR
            (mML qr (dPs B Q).le) (abN ε)
        _ = (2*t/Rad) * |ε|:=by ring
    . simp only[K,mem_ofPred_eq,not_forall] at qb;obtain⟨j,hj,hgt⟩:=qb;have qx:=hC j hj;have qr:1-⟪U j,U i⟫<=2:=(by have:=aRI (U j) (U i);rw[w j,w i,m1] at this;linarith[(abs_le.mp this).1]);have pm:0<=1-⟪U j,U i⟫:=(by have:=aRI (U j) (U i);rw[w j,w i,m1] at this;linarith[(abs_le.mp this).2]);refine⟨j,hj,?_⟩
      rw[abs_of_nonpos (by linarith:⟪U j,ι z⟫-(t/Rad)*(1-⟪U j,U i⟫)*‖z‖<=0),neg_sub];have h1:(t/Rad)*(1-⟪U j,U i⟫)*‖z‖-⟪U j,ι z⟫ <=(t/Rad)*(1-⟪U j,U i⟫)*(‖z‖-Rad):=(by have z7:(t/Rad)*(1-⟪U j,U i⟫)*Rad=t*(1-⟪U j,U i⟫):=(by field_simp[Q.ne']);linarith);have h2:‖z‖-Rad <= |ε|:=by linarith
      calc _<=(t/Rad)*(1-⟪U j,U i⟫) * |ε| :=lTr h1 (mML h2 (by positivity))
        _ <=(t/Rad)*2 * |ε|:=mMR
            (mML qr (dPs B Q).le) (abN ε)
        _ = (2*t/Rad) * |ε|:=by ring
   obtain⟨j,hj,hbd⟩:=pk;refine mem_iUnion₂.mpr ⟨j,hj,?_⟩
   have h1:(2*t/Rad) * |ε|=((4*t/Rad^2) * |ε|)*(Rad/2):=(by field_simp[Q.ne'];ring);have h2:((4*t/Rad^2) * |ε|)*(Rad/2)<=O*‖z‖ :=mul_le_mul qv p4.le (by positivity) (lTr (by positivity) qv);simp only[mem_ofPred_eq];linarith
  have qe:∀ S:Set (S2 k),S⊆qq->volume S≠⊤ -> |(volume (K∩S)).toReal-(volume (C_i∩S)).toReal|<=(volume (M O∩S)).toReal:=fun S hSA qc=>by
   have h1:=measure_inter_add_sdiff (μ:=(volume:Measure (S2 k))) (K∩S) q2;have h2:=measure_inter_add_sdiff (μ:=(volume:Measure (S2 k))) (C_i∩S) qj;have z5:(K∩S)∩C_i=(K∩C_i)∩S:=(by rw[inter_assoc,inter_comm S C_i,<-inter_assoc]);have z6:(C_i∩S)∩K=(K∩C_i)∩S:=(by rw[inter_assoc,inter_comm S K,<-inter_assoc,inter_comm C_i K]);rw[z5] at h1;rw[z6] at h2;have hf0:volume ((K∩C_i)∩S)≠⊤:=ntL qc (mMn inter_subset_right);have p3:volume ((K∩S) \ C_i)≠⊤:=ntL qc (mMn fun z hz=>hz.1.2);have pg:volume ((C_i∩S) \ K)≠⊤:=ntL qc (mMn fun z hz=>hz.1.2);have ph:=cA ENNReal.toReal h1;rw[toReal_add hf0 p3] at ph;have pj:=cA ENNReal.toReal h2;rw[toReal_add hf0 pg] at pj
   have pn:(K∩S) \ C_i⊆M O∩S:=fun z ⟨⟨hzP,w5⟩,qa⟩ =>
    ⟨q6 z (hSA w5) (Or.inl ⟨hzP,qa⟩),w5⟩
   have pp:(C_i∩S) \ K⊆M O∩S:=fun z ⟨⟨hzC,w5⟩,qb⟩ =>
    ⟨q6 z (hSA w5) (Or.inr ⟨hzC,qb⟩),w5⟩
   have qf:volume (M O∩S)≠⊤:=ntL qc (mMn inter_subset_right);have hb1:=toReal_mono qf (mMn pn);have hb2:=toReal_mono qf (mMn pp);rw[abs_le];constructor <;> linarith[toReal_nonneg (a:=volume ((K∩S) \ C_i)),toReal_nonneg (a:=volume ((C_i∩S) \ K))]
  have pq:Disjoint (M O∩(J \ N)) (M O∩(N \ J)) :=disjoint_left.mpr fun z ⟨_,_,ps⟩ ⟨_,h0,_⟩=>ps h0;have qz:volume (M O∩qq)≠⊤ :=ntL (measure_closedBall_lt_top (x:=(0:S2 k)) (r:=Rad + |ε|)).ne
   (mMn fun z ⟨_,_,qx⟩=>by simpa [mCB] using qx)
  have qg:(M O∩(J \ N))∪(M O∩(N \ J))⊆M O∩qq :=Set.union_subset (fun z ⟨hB,hS⟩=>⟨hB,q4 hS⟩) (fun z ⟨hB,hS⟩=>⟨hB,q5 hS⟩);have p5:=measure_union (μ:=(volume:Measure (S2 k))) pq ((T O).inter (z4.diff qu));have z8:volume (M O∩(J \ N))≠⊤:=ntL q0 (mMn fun z hz=>hz.2.1);have z9:volume (M O∩(N \ J))≠⊤:=ntL X (mMn fun z hz=>hz.2.1);have qa0:(volume (M O∩(J \ N))).toReal+(volume (M O∩(N \ J))).toReal <=(volume (M O∩qq)).toReal:=(by rw[<-toReal_add z8 z9,<-p5];exact toReal_mono qz (mMn qg));have h1:=qe (J \ N) q4 (ntL q0 (mMn sdiff_subset));have h2:=qe (N \ J) q5 (ntL X (mMn sdiff_subset));have z7:((volume (K∩(J \ N))).toReal-(volume (K∩(N \ J))).toReal) - ((volume (C_i∩(J \ N))).toReal-(volume (C_i∩(N \ J))).toReal) =((volume (K∩(J \ N))).toReal-(volume (C_i∩(J \ N))).toReal) - ((volume (K∩(N \ J))).toReal-(volume (C_i∩(N \ J))).toReal):=(by ring);rw[z7];exact lTr (abs_sub _ _) (by linarith)
 have q8:HasDerivAt (fun ε:I=>((volume (Q1 ε)).toReal-(volume (K1 ε)).toReal)) 0 0:=by
  rw[hasDerivAt_iff_tendsto_slope,Metric.tendsto_nhds];intro δ hδ;let Y:I:=2*(k+2:I)*(3/2:I)^(k+1)/Rad;have Z:0<Y:=(by positivity);obtain⟨n,hn⟩:=(qm.eventually (gt_mem_nhds (dPs hδ Z))).exists;set O:=(1:I)/((n:I)+1);have qa1:0<O:=(by positivity);let p8:=min (Rad/2) (O*Rad^2/(4*t));have qs:0<p8:=lt_min (by positivity) (by positivity);refine mem_of_superset (inter_mem_nhdsWithin _ (ball_mem_nhds (0:I) qs)) ?_
  intro ε ⟨p7,z0⟩;rw[mem_ofPred_eq,dist_eq,sZ,slope_def_field,sZ,abs_div];have q9 : |ε| < p8:=(by simpa [mBl,dist_eq] using z0);have w1 : |ε| < Rad/2:=lLL q9 (min_le_left _ _);have p6:(4*t/Rad^2) * |ε|<=O:=(by have h1 : |ε| < O*Rad^2/(4*t):=lLL q9 (min_le_right _ _);have h2:=(lt_div_iff₀ (by positivity:0<4*t)).mp h1;have h3:(4*t/Rad^2) * |ε|=(|ε| * (4*t))/Rad^2:=(by ring);rw[h3,div_le_iff₀ (sqP Q)];linarith);have w2:((volume (Q1 ε)).toReal-(volume (K1 ε)).toReal) - ((volume (Q1 0)).toReal-(volume (K1 0)).toReal) =((volume (Q1 ε)).toReal-(volume (Q1 0)).toReal) - ((volume (K1 ε)).toReal-(volume (K1 0)).toReal):=(by ring);rw[w2];have w3:0 < |ε|:=abs_pos.mpr p7;have h1:=qy ε O w1 p6;have h2:=w6 Q (abN ε) w1 (T O) (qk O)
  have h3 : |((volume (Q1 ε)).toReal-(volume (Q1 0)).toReal) - ((volume (K1 ε)).toReal-(volume (K1 0)).toReal)| / |ε| <=Y*(volume (M O∩ball (0:S2 k) Rad)).toReal:=by
   rw[div_le_iff₀ w3]
   calc _<=Y * |ε| * (volume (M O∩ball (0:S2 k) Rad)).toReal:=lTr h1 h2
     _ = Y*(volume (M O∩ball (0:S2 k) Rad)).toReal * |ε|:=by ring
  have h4:Y*(volume (M O∩ball (0:S2 k) Rad)).toReal<δ:=(by have:=(lt_div_iff₀' Z).mp hn;linarith);linarith
 have p9:=qw.fun_add q8;rw[aZ] at p9;refine p9.congr_of_eventuallyEq (evF fun ε=>by ring)
lemma fWTD {k:ℕ} {t:I} (B:0<t) (G:t<1)
 {U:F4 k->S3 k} (n:∀ l,‖U l‖=1) (w:Injective U)
 (i:F4 k) (v:S3 k) (_hv:‖v‖=1) (F:⟪U i,v⟫=0)
 (d:S3 k ≃ₗᵢ[I] S3 k)
 (A:d (single 0 1)=U i)
 (_hR1:d (single 1 1)=v) :
 let Rad:=sqrt (1-t^2)
 let ι:S2 k →ₗᵢ[I] S3 k:=d.toLinearIsometry.comp (eT (k+2))
 let v₀:S2 k:=single 0 1
 let Qshift:I->Set (S2 k):=fun ε =>
  {z:S2 k | ‖z-ε•v₀‖<Rad /\ ∀ j∈uE i,t*⟪U j,U i⟫+⟪U j,ι z⟫<=t+ε*⟪U j,v⟫}
 let Q1:I->Set (S2 k):=fun ε =>
  {z:S2 k | ‖z-ε•v₀‖<Rad /\ ∀ j∈uE i,t*⟪U j,U i⟫+⟪U j,ι z⟫<=t}
 HasDerivAt (fun ε:I=>(volume (Qshift ε)).toReal-(volume (Q1 ε)).toReal)
  (∑ j∈uE i,W_off U t i j*⟪v,U j⟫) 0:=by
 have qr:=@wS1D k (k+4);have qs:=@exLI1;have qf:=@vHyp0 k;have qg:=@vSph0 k;have pa:∀ {u₁ u₂ u₃:S3 k},‖u₁‖=1->‖u₂‖=1->‖u₃‖=1 -> |⟪u₁,u₂⟫| < 1 -> u₃≠u₁->u₃≠u₂->u₃∈span I ({u₁,u₂}:Set (S3 k)) -> ⟪u₃,rC u₁ u₂ t⟫=t->False := fun p7 p8 p9 q8 h31 h32 hsp hp=>no3U p7 p8 p9 q8 h31 h32 hsp B hp;have qz:∀ j,⟪U i,U j⟫=-1->W_off U t i j=0:=fun j hj=>(by dsimp[W_off];rw[hj,abs_neg,abs_one,if_neg (lt_irrefl _)]);have z0:∀ j,j≠i -> |⟪U i,U j⟫| < 1->∀ (ir:S1 k →ₗᵢ[I] S3 k),LinearMap.range ir.toLinearMap=(span I ({U i,U j}:Set (S3 k)))ᗮ -> W_off U t i j=(volume (ir ⁻¹' {x:S3 k | rC (U i) (U j) t+x∈plP U t /\ ‖rC (U i) (U j) t+x‖<1})).toReal/sqrt (1-⟪U i,U j⟫^2) := fun j _ q8 ir hr=>(by dsimp[W_off];rw[if_pos q8,rAEq (n i) (n j) q8 ir hr];rfl);intro Rad ι v₀ Qshift Q1;have w4:0<1-t^2:=(by nlinarith);have w5:0<Rad:=sqrt_pos.mpr w4;have z1:Rad^2=1-t^2:=sq_sqrt w4.le;let J:F4 k->S2 k:=fun l=>(sf (k+2) (d.symm (U l))).2;have M:∀ l z,⟪J l,z⟫=⟪U l,ι z⟫:=fun l z=>by have h1:⟪U l,ι z⟫=⟪d.symm (U l),eT (k+2) z⟫:=(by change ⟪U l,d (eT (k+2) z)⟫=_;rw[<-d.inner_map_map (d.symm (U l)),d.apply_symm_apply]);rw[h1];have Z:d.symm (U l) =(sf (k+2) (d.symm (U l))).1•single 0 1+eT (k+2) (J l):=(by dsimp[J];rw[<-sfAdd,(sf (k+2)).symm_apply_apply]);rw[Z,iAL,iSL,inE0,m0,zA,(eT (k+2)).inner_map_map]
 have z2:∀ l,ι (J l)=U l-⟪U i,U l⟫•U i:=fun l=>by
  have h1:(sf (k+2) (d.symm (U l))).1=⟪U i,U l⟫:=by
   have ha:(d.symm (U l)) 0=⟪single 0 1,d.symm (U l)⟫:=by rw[inner_single_left];simp
   have pc:(sf (k+2) (d.symm (U l))).1=(d.symm (U l)) 0:=by
    have:=sf0 (sf (k+2) (d.symm (U l))).1
     (sf (k+2) (d.symm (U l))).2
    rwa[(sf (k+2)).symm_apply_apply] at this
   rw[pc,ha,<-d.inner_map_map,A,d.apply_symm_apply]
  have Z:d.symm (U l) =⟪U i,U l⟫•single 0 1+eT (k+2) (J l):=(by rw[<-h1];dsimp[J];rw[<-sfAdd,(sf (k+2)).symm_apply_apply]);have w6:=cA d Z;rw[d.apply_symm_apply,map_add,map_smul,A] at w6;change d (eT (k+2) (J l))=U l-⟪U i,U l⟫•U i;exact eq_sub_of_add_eq' w6.symm
 have qe:∀ l,‖J l‖^2=1-⟪U i,U l⟫^2:=fun l=>by rw[<-ι.norm_map,z2 l,nS2,n l,nSmul,n i,m1,sqA,iSR,iComm (U i) (U l)];ring
 let S:ℕ->I->Set (S2 k):=fun m ε =>
  {z:S2 k | ‖z-ε•v₀‖<Rad /\ ∀ l∈uE i,⟪J l,z⟫<=t*(1-⟪U i,U l⟫)+(if l.1<m then ε*⟪U l,v⟫ else 0)}
 have pt:∀ ε,S 0 ε=Q1 ε:=fun ε=>by
  ext z;simp only[S,Q1,mem_ofPred_eq,Nat.not_lt_zero,↓reduceIte,aZ];refine and_congr_right fun _=>forall₂_congr fun l _=>?_
  rw[M l z,iComm (U l) (U i)];constructor <;> intro h <;> linarith
 have w8:∀ ε,S (k+4) ε=Qshift ε:=fun ε=>by
  ext z;simp only[S,Qshift,mem_ofPred_eq];refine and_congr_right fun _=>forall₂_congr fun l _=>?_
  rw[if_pos l.isLt,M l z,iComm (U l) (U i)];constructor <;> intro h <;> linarith
 have w9:∀ j:F4 k,HasDerivAt (fun ε:I=>(volume (S (j.1+1) ε)).toReal-(volume (S j.1 ε)).toReal)
  (if j=i then 0 else W_off U t i j*⟪v,U j⟫) 0:=by
  intro j
  by_cases qp:j=i
  . rw[if_pos qp]
    have z3:∀ ε,S (j.1+1) ε=S j.1 ε:=fun ε=>by
     ext z;simp only[S,mem_ofPred_eq];refine and_congr_right fun _=>forall₂_congr fun l Y=>?_
     have p0:l.1≠j.1:=fun h=>(nME Y) (by rw[<-qp];exact Fin.ext h);have z4:l.1<j.1+1↔l.1<j.1:=(by omega);simp[z4]
    have h0:(fun ε:I=>(volume (S (j.1+1) ε)).toReal-(volume (S j.1 ε)).toReal) = fun _=>0:=(by ext ε;rw[z3 ε,sS]);rw[h0];exact hasDerivAt_const 0 0
  . rw[if_neg qp];have pd:⟪U i,U j⟫<1:=(by have q7:0<‖U i-U j‖^2:=sqP (nP (sub_ne_zero.mpr fun h=>qp (w h).symm));rw[nS2,n i,n j] at q7;linarith);have z9:-1<=⟪U i,U j⟫:=by have:=aRI (U i) (U j);rw[n i,n j,m1] at this;exact(abs_le.mp this).1
    rcases eq_or_lt_of_le z9 with ps | w3
    ·
     have w1:U j=-U i:=(by have q7:‖U j+U i‖^2=0:=(by rw[nA2,n j,n i,iComm (U i) (U j),<-ps];ring);exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp q7)));have pe:⟪U j,v⟫=0:=by rw[w1,inner_neg_left,F,neg_zero]
     have z3:∀ ε,S (j.1+1) ε=S j.1 ε:=fun ε=>by
      ext z;simp only[S,mem_ofPred_eq];refine and_congr_right fun _=>forall₂_congr fun l _=>?_
      by_cases q1:l=j;{subst q1;simp[pe]};{have p0:l.1≠j.1:=fun h=>q1 (Fin.ext h);have z4:l.1<j.1+1↔l.1<j.1:=(by omega);simp[z4]}
     have h0:(fun ε:I=>(volume (S (j.1+1) ε)).toReal-(volume (S j.1 ε)).toReal) = fun _=>0:=(by ext ε;rw[z3 ε,sS]);rw[h0,qz j ps.symm,zM0];exact hasDerivAt_const 0 0
    ·
     have q8 : |⟪U i,U j⟫| < 1:=abs_lt.mpr ⟨w3,pd⟩;have h1mc2:0<1-⟪U i,U j⟫^2:=(by nlinarith);have h1pc:0<1+⟪U i,U j⟫:=(by linarith);set s:=sqrt (1-⟪U i,U j⟫^2);have K:0<s:=sqrt_pos.mpr h1mc2;have qt:‖J j‖=s:=(by have q7:=qe j;rw[<-sqrt_sq (nNN (J j)),q7]);let e:S2 k:=s⁻¹•J j;have q9:‖e‖=1:=(by rw[nSmul,aOP (iP K),qt,iMC K.ne']);let H:I:=t*(1-⟪U i,U j⟫)/s;let α:I:=⟪U j,v⟫/s;let O:F4 k->S2 k:=fun l => if l=i\/l=j then 0 else J l;let T:F4 k->I:=fun l => if l=i\/l=j then 1 else t*(1-⟪U i,U l⟫);let X:F4 k->I:=fun l => if l=i\/l=j then 0 else if l.1<j.1 then ⟪U l,v⟫ else 0;have pu:‖(single 0 1:S2 k)‖=1:=(by simp);obtain⟨Q,hQ⟩:=qs pu q9;have q2:t•U i+ι (H•e)=rC (U i) (U j) t:=by rw[map_smul];dsimp[e,H];rw[map_smul,sSm,z2 j];have w2:t*(1-⟪U i,U j⟫)/s*s⁻¹=t/(1+⟪U i,U j⟫):=(by have pv:s*s=1-⟪U i,U j⟫^2:=Real.mul_self_sqrt h1mc2.le;have pw:(1-⟪U i,U j⟫)*(1+⟪U i,U j⟫)=s*s:=(by rw[pv];ring);field_simp[K.ne',h1pc.ne'];nlinarith);rw[w2,rC];have h1:t•U i+(t/(1+⟪U i,U j⟫))•(U j-⟪U i,U j⟫•U i) =(t-t/(1+⟪U i,U j⟫)*⟪U i,U j⟫)•U i+(t/(1+⟪U i,U j⟫))•U j:=(by module);rw[h1];have h2:t-t/(1+⟪U i,U j⟫)*⟪U i,U j⟫=t/(1+⟪U i,U j⟫):=(by field_simp[h1pc.ne'];ring);rw[h2,<-smul_add]
     have qh:volume {y:S1 k | ‖H•e+Q (eT (k+1) y)‖=Rad}=0:=by
      have p1:∀ y:S1 k,⟪e,Q (eT (k+1) y)⟫=0:=fun y=>(by rw[<-hQ,Q.inner_map_map,inE0]);have qc:∀ y:S1 k,‖H•e+Q (eT (k+1) y)‖^2=H^2+‖y‖^2:=fun y=>by rw[nA2,nSmul,q9,m1,sqA,iSL,p1 y,m0,m0,aZ,Q.norm_map,(eT (k+1)).norm_map]
      by_cases pr:Rad^2<H^2
      . refine mMN (fun y hy=>?_) measure_empty
        have q7:=cA (·^2) (hy:‖H•e+Q (eT (k+1) y)‖=Rad);rw[qc y] at q7;linarith[sq_nonneg ‖y‖]
      . push Not at pr;have pf:{y:S1 k | ‖H•e+Q (eT (k+1) y)‖=Rad} ⊆{y:S1 k | ‖y‖=sqrt (Rad^2-H^2)}:=fun y hy=>(by have q7:=cA (·^2) (hy:‖H•e+Q (eT (k+1) y)‖=Rad);rw[qc y] at q7;have px:‖y‖^2=Rad^2-H^2:=(by linarith);change ‖y‖=sqrt (Rad^2-H^2);rw[<-sqrt_sq (nNN y),px]);exact mMN pf (qg _)
     let ir:S1 k →ₗᵢ[I] S3 k :=
      (ι.comp Q.toLinearIsometry).comp (eT (k+1))
     have q3:∀ y,⟪U i,ir y⟫=0:=fun y=>(by change ⟪U i,d (eT (k+2) (Q (eT (k+1) y)))⟫=0;rw[<-A,d.inner_map_map,inE0]);have q4:∀ y,⟪U j,ir y⟫=0:=fun y=>by have h1:⟪U j,ir y⟫=⟪J j,Q (eT (k+1) y)⟫:=(M j _).symm;rw[h1];have pg:J j=s•e:=(by dsimp[e];rw[sSm,mIC K.ne',one_smul]);rw[pg,iSL,<-hQ,Q.inner_map_map,inE0,m0]
     have q6:LinearMap.range ir.toLinearMap =(span I ({U i,U j}:Set (S3 k)))ᗮ:=by
      have py:LinearMap.range ir.toLinearMap <=(span I ({U i,U j}:Set (S3 k)))ᗮ:=by
       rintro _ ⟨y,rfl⟩;rw[mem_orthogonal];intro x hx;rw[mem_span_pair] at hx
       rcases hx with⟨a,b,rfl⟩;rw[iAL,iSL1,iSL,cTr];change a*⟪U i,ir y⟫+b*⟪U j,ir y⟫=0;rw[q3 y,q4 y];ring
      refine eq_of_le_of_finrank_eq py ?_
      have pz:finrank I (LinearMap.range ir.toLinearMap)=k+1:=(by rw[finrank_range_of_inj ir.injective,fES]);have qi:LinearIndependent I ![U i,U j]:=(by rw[Fintype.linearIndependent_iff];intro g hg;have ph:g 0•U i+g 1•U j=0:=(by simpa [Fin.sum_univ_two] using hg);have h1:=cA (fun x=>⟪U i,x⟫) ph;have h2:=cA (fun x=>⟪U j,x⟫) ph;simp only[iAR,inner_smul_right,inner_zero_right,iSelf,n i,n j,oP,m1,iComm (U i) (U j)] at h1 h2;have w7:g 0=0:=(by have:g 0*(1-⟪U i,U j⟫^2)=0:=(by linear_combination h1-⟪U i,U j⟫*h2);exact(mul_eq_zero.mp this).resolve_right h1mc2.ne');have pj:g 1=0:=(by linear_combination h2-⟪U i,U j⟫*w7);intro m;fin_cases m;exact w7;exact pj);have qu:span I ({U i,U j}:Set (S3 k)) =span I (Set.range ![U i,U j]):=(by congr 1;ext x;simp[or_comm]);have qj:finrank I (span I ({U i,U j}:Set (S3 k)))=2:=(by rw[qu,finrank_span_eq_card qi,card_fin]);have pk:=fAFO (span I ({U i,U j}:Set (S3 k)));rw[qj,fES] at pk;omega
     have z5:∀ l:F4 k,volume {y:S1 k | ⟪O l,H•e+Q (eT (k+1) y)⟫=T l}=0:=by
      intro l;dsimp[O,T]
      by_cases Y:l=i\/l=j;{rw[if_pos Y,if_pos Y];have qd:{y:S1 k | ⟪(0:S2 k),H•e+Q (eT (k+1) y)⟫=1}=∅:=(by ext y;simp);rw[qd,measure_empty]}
      . rw[if_neg Y,if_neg Y];push Not at Y;rcases Y with⟨qi,q1⟩;have pm:∀ y:S1 k,(⟪J l,H•e+Q (eT (k+1) y)⟫=t*(1-⟪U i,U l⟫)) ↔(⟪U l,rC (U i) (U j) t+ir y⟫=t):=fun y=>(by rw[M l,map_add];have h1:⟪U l,rC (U i) (U j) t+ir y⟫ =t*⟪U i,U l⟫+⟪U l,ι (H•e)+ι (Q (eT (k+1) y))⟫:=(by rw[<-q2,add_assoc,iAR,iSR,iComm (U i) (U l)];rfl);rw[h1];constructor <;> intro h <;> linarith);simp_rw[pm];let qv:S1 k:=(sf (k+1) (Q.symm (J l))).2;have q0:∀ y:S1 k,⟪qv,y⟫=⟪U l,ir y⟫:=fun y=>by change ⟪qv,y⟫=⟪U l,ι (Q (eT (k+1) y))⟫;rw[<-M l];have p2:⟪J l,Q (eT (k+1) y)⟫=⟪Q.symm (J l),eT (k+1) y⟫:=(by rw[<-Q.inner_map_map (Q.symm (J l)),Q.apply_symm_apply]);rw[p2];have Z:Q.symm (J l) =(sf (k+1) (Q.symm (J l))).1•single 0 1+eT (k+1) qv:=(by dsimp[qv];rw[<-sfAdd,(sf (k+1)).symm_apply_apply]);rw[Z,iAL,iSL,inE0,m0,zA,(eT (k+1)).inner_map_map]
        by_cases z8:qv=0
        ·
         have p3:U l∈span I ({U i,U j}:Set (S3 k)):=by rw[<-orthogonal_orthogonal (span I ({U i,U j}:Set (S3 k)))];rw[mem_orthogonal];intro x hx;rw[<-q6] at hx;obtain⟨y,rfl⟩:=hx;rw[iComm];change ⟪U l,ir y⟫=0;rw[<-q0 y,z8,i0L]
         have p4:⟪U l,rC (U i) (U j) t⟫≠t:=fun z3 =>
          pa (n i) (n j) (n l) q8 (fun h=>qi (w h)) (fun h=>q1 (w h)) p3 z3
         have qd:{y:S1 k | ⟪U l,rC (U i) (U j) t+ir y⟫=t}=∅:=(by ext y;simp only[mem_ofPred_eq,mem_empty_iff_false,iff_false];rw[iAR,<-q0 y,z8,i0L,aZ];exact p4);rw[qd,measure_empty]
        . have z6:{y:S1 k | ⟪U l,rC (U i) (U j) t+ir y⟫=t} ={y:S1 k | ⟪qv,y⟫=t-⟪U l,rC (U i) (U j) t⟫}:=by
           ext y;simp only[mem_ofPred_eq,iAR,<-q0 y];constructor <;> intro h <;> linarith
          rw[z6];exact qf z8 _
     have hd:=qr w5 e v₀ q9 H α O T X Q hQ qh z5
     have p5:∀ ε,S (j.1+1) ε={z:S2 k | ‖z-ε•v₀‖<Rad /\ ⟪e,z⟫<=H+ε*α/\∀ l:F4 k,⟪O l,z⟫<=T l+ε*X l}:=fun ε=>by
      ext z;simp only[S,mem_ofPred_eq]
      have q5:⟪e,z⟫<=H+ε*α↔⟪J j,z⟫<=t*(1-⟪U i,U j⟫)+ε*⟪U j,v⟫:=by
       dsimp[e,H,α];rw[iSL];constructor <;> intro h
       . have:=mML h K.le;field_simp[K.ne'] at this;linarith
       . have:=div_le_div_of_nonneg_right h K.le;field_simp[K.ne'] at this ⊢;linarith
      constructor
      . rintro⟨hB,hall⟩;refine⟨hB,q5.mpr (by simpa [Nat.lt_succ_self] using hall j (mEr ⟨qp,fMU j⟩)),fun l=>?_⟩
        dsimp[O,T,X];by_cases Y:l=i\/l=j;{rw[if_pos Y,if_pos Y,if_pos Y];simp};{rw[if_neg Y,if_neg Y,if_neg Y];push Not at Y;have qa:l.1<j.1+1↔l.1<j.1:=(by have p0:l.1≠j.1:=fun h=>Y.2 (Fin.ext h);omega);simpa [qa] using hall l (mEr ⟨Y.1,fMU l⟩)}
      . rintro⟨hB,he_le,hall⟩;refine⟨hB,fun l Y=>?_⟩
        by_cases q1:l=j;{subst q1;simpa [Nat.lt_succ_self] using q5.mp he_le};{have qb:¬ (l=i\/l=j):=not_or.mpr ⟨nME Y,q1⟩;have qa:l.1<j.1+1↔l.1<j.1:=(by have p0:l.1≠j.1:=fun h=>q1 (Fin.ext h);omega);have:=hall l;dsimp[O,T,X] at this;rw[if_neg qb,if_neg qb,if_neg qb] at this;simpa [qa] using this}
     have p6:∀ ε,S j.1 ε={z:S2 k | ‖z-ε•v₀‖<Rad /\ ⟪e,z⟫<=H/\∀ l:F4 k,⟪O l,z⟫<=T l+ε*X l}:=fun ε=>by
      ext z;simp only[S,mem_ofPred_eq]
      have q5:⟪e,z⟫<=H↔⟪J j,z⟫<=t*(1-⟪U i,U j⟫):=by
       dsimp[e,H];rw[iSL];constructor <;> intro h
       . have:=mML h K.le;field_simp[K.ne'] at this;linarith
       . have:=div_le_div_of_nonneg_right h K.le;field_simp[K.ne'] at this ⊢;linarith
      constructor
      . rintro⟨hB,hall⟩;refine⟨hB,q5.mpr (by simpa [lt_irrefl] using hall j (mEr ⟨qp,fMU j⟩)),fun l=>?_⟩
        dsimp[O,T,X];by_cases Y:l=i\/l=j;{rw[if_pos Y,if_pos Y,if_pos Y];simp};{rw[if_neg Y,if_neg Y,if_neg Y];push Not at Y;simpa [mul_ite] using hall l (mEr ⟨Y.1,fMU l⟩)}
      . rintro⟨hB,he_le,hall⟩;refine⟨hB,fun l Y=>?_⟩
        by_cases q1:l=j;{subst q1;simpa [lt_irrefl] using q5.mp he_le};{have qb:¬ (l=i\/l=j):=not_or.mpr ⟨nME Y,q1⟩;have:=hall l;dsimp[O,T,X] at this;rw[if_neg qb,if_neg qb,if_neg qb] at this;simpa [mul_ite] using this}
     have qk:{y:S1 k | ‖H•e+Q (eT (k+1) y)‖<Rad /\ ∀ l:F4 k,⟪O l,H•e+Q (eT (k+1) y)⟫<=T l} =ir ⁻¹' {x:S3 k | rC (U i) (U j) t+x∈plP U t /\ ‖rC (U i) (U j) t+x‖<1}:=by
      ext y;simp only[mem_ofPred_eq,mem_preimage,plP]
      have qm:‖H•e+Q (eT (k+1) y)‖<Rad↔‖rC (U i) (U j) t+ir y‖<1:=by
       have h1:rC (U i) (U j) t+ir y=t•U i+ι (H•e+Q (eT (k+1) y)):=(by rw[<-q2,add_assoc,map_add];rfl);have qw:⟪U i,ι (H•e+Q (eT (k+1) y))⟫=0:=(by change ⟪U i,d (eT (k+2) _)⟫=0;rw[<-A,d.inner_map_map,inE0]);have q7:‖rC (U i) (U j) t+ir y‖^2=t^2+‖H•e+Q (eT (k+1) y)‖^2:=(by rw[h1,nA2,nSmul,n i,m1,sqA,iSL,qw,m0,m0,aZ,ι.norm_map]);constructor <;> intro h
       . have z7:=pow_lt_pow_left₀ h (nNN _) tN0;rw[z1] at z7;nlinarith[nNN (rC (U i) (U j) t+ir y)]
       . have z7:=pow_lt_pow_left₀ h (nNN _) tN0;rw[q7,oP] at z7;have qa0:‖H•e+Q (eT (k+1) y)‖^2<Rad^2:=(by linarith);nlinarith[nNN (H•e+Q (eT (k+1) y)),w5]
      rw[qm,and_comm];refine and_congr_left fun _=>?_
      have pn:⟪U i,rC (U i) (U j) t⟫=t:=(by dsimp[rC];rw[iSR,iAR,iSelf,n i,oP];field_simp[h1pc.ne']);have pp:⟪U j,rC (U i) (U j) t⟫=t:=(by dsimp[rC];rw[iSR,iAR,iSelf,n j,oP,iComm (U i) (U j)];field_simp[h1pc.ne'];ring);constructor
      . intro hall l
        by_cases qi:l=i;{subst qi;rw[iAR,pn,q3 y,aZ]}
        . by_cases q1:l=j
          . subst q1;rw[iAR,pp,q4 y,aZ]
          . have h1:=hall l;dsimp[O,T] at h1;rw[if_neg (not_or.mpr ⟨qi,q1⟩),if_neg (not_or.mpr ⟨qi,q1⟩),M l,map_add] at h1;have h2:⟪U l,rC (U i) (U j) t+ir y⟫ =t*⟪U i,U l⟫+⟪U l,ι (H•e)+ι (Q (eT (k+1) y))⟫:=(by rw[<-q2,add_assoc,iAR,iSR,iComm (U i) (U l)];rfl);linarith
      . intro hall l;dsimp[O,T];by_cases Y:l=i\/l=j;{rw[if_pos Y,if_pos Y];simp}
        . rw[if_neg Y,if_neg Y,M l,map_add];have h1:=hall l;have h2:⟪U l,rC (U i) (U j) t+ir y⟫ =t*⟪U i,U l⟫+⟪U l,ι (H•e)+ι (Q (eT (k+1) y))⟫:=(by rw[<-q2,add_assoc,iAR,iSR,iComm (U i) (U l)];rfl);linarith
     have qn:α*(volume {y:S1 k | ‖H•e+Q (eT (k+1) y)‖<Rad /\ ∀ l:F4 k,⟪O l,H•e+Q (eT (k+1) y)⟫<=T l}).toReal =W_off U t i j*⟪v,U j⟫:=(by rw[qk,z0 j qp q8 ir q6];dsimp[α];rw[iComm (U j) v];ring);rw[<-qn];exact hd.congr_of_eventuallyEq (evF fun ε=>by dsimp only;rw[p5 ε,p6 ε])
 have qq:=HasDerivAt.fun_sum (u:=(Finset.univ:Finset (F4 k))) fun j _=>w9 j
 have qx:(fun ε:I=>∑ j:F4 k,((volume (S (j.1+1) ε)).toReal-(volume (S j.1 ε)).toReal)) = fun ε:I=>(volume (Qshift ε)).toReal-(volume (Q1 ε)).toReal:=by
  ext ε
  have pq:∀ N:ℕ,∑ j:Fin N,((volume (S (j.1+1) ε)).toReal-(volume (S j.1 ε)).toReal) =(volume (S N ε)).toReal-(volume (S 0 ε)).toReal:=by
   intro N;induction N with
   | zero=>simp
   | succ N ih =>
    rw[Fin.sum_univ_castSucc];simp only[Fin.val_castSucc,Fin.val_last];rw[ih];ring
  rw[pq (k+4),w8 ε,pt ε]
 have qy:∑ j:F4 k,(if j=i then 0 else W_off U t i j*⟪v,U j⟫) =∑ j∈uE i,W_off U t i j*⟪v,U j⟫:=(by rw[<-aSE _ _ (fMU i),if_pos rfl,zA];exact sCg rfl fun j hj=>if_neg (nME hj));rw[qx,qy] at qq;exact qq
lemma fvCC {k:ℕ} {t:I} (e:0<t) (g:t<1)
 (U:F4 k->S3 k) (w:∀ l,‖U l‖=1) (d:Injective U)
 (i:F4 k) (v:S3 k) (A:‖v‖=1) (n:⟪U i,v⟫=0) :
 HasDerivAt (fun h:I=>((k+3:I) * (volume (cC (update U i (cos h•U i+sin h•v)) t)).toReal))
  (∑ j∈uE i,W U t i j*⟪v,U j⟫) 0:=by
 obtain⟨B,Y,Z⟩:=exLI2 (w i) A n;have Q:=cCSCD e g w d i v A n B Y Z;have S:=fBVCD e g w d i B Y (single 0 1) (by simp);have T:=fWTD e g w d i v A n B Y Z;let M:=sqrt (1-t^2);let ι:S2 k →ₗᵢ[I] S3 k:=B.toLinearIsometry.comp (eT (k+2));let H:S2 k:=single 0 1
 let F:I->Set (S2 k):=fun ε =>
  {z:S2 k | ‖z-ε•H‖<M /\ ∀ j∈uE i,t*⟪U j,U i⟫+⟪U j,ι z⟫<=t+ε*⟪U j,v⟫}
 let Q1:I->Set (S2 k):=fun ε =>
  {z:S2 k | ‖z-ε•H‖<M /\ ∀ j∈uE i,t*⟪U j,U i⟫+⟪U j,ι z⟫<=t}
 have X:ι H=v:=by
  change B (eT (k+2) (single 0 1))=v
  have q2:eT (k+2) (single (0:Fin (k+2)) (1:I)) =single (1:Fin (k+3)) (1:I):=by
   ext m;refine Fin.cases ?_ ?_ m;{simp[eT0]}
   . intro j;change (sf (k+2)).symm (0,single (0:Fin (k+2)) (1:I)) j.succ=_;rw[sfS]
     by_cases hj:j=0;{subst hj;simp};{have q3:j.succ≠(1:Fin (k+3)):=fun h=>hj (Fin.succ_injective _ h);simp[hj,q3]}
  rw[q2,Z]
 have G:∀ ε:I,(volume (F ε)).toReal=(volume (Q1 0)).toReal:=fun ε=>by
  congr 1
  have q0:(fun z:S2 k=>z+-(ε•H)) ⁻¹' Q1 0=F ε:=by
   ext z;simp only[mem_preimage,Q1,F,mem_ofPred_eq,zero_smul,sZ,<-sub_eq_add_neg];refine and_congr_right fun _=>forall₂_congr fun j _=>?_
   rw[map_sub,map_smul,X,iSuR,iSR];constructor <;> intro h <;> linarith
  rw[<-q0];exact MeasureTheory.measure_preimage_add_right volume (-(ε•H)) (Q1 0)
 have J:HasDerivAt (fun ε:I=>(volume (F ε)).toReal) 0 0 :=(hasDerivAt_const 0 (volume (Q1 0)).toReal).congr_of_eventuallyEq (evF G);have K:=(J.sub S).unique T;have N:=Q.const_mul (k+3:I);have q1:(k+3:I)*(-(1/M^2)*∫ z in {z:S2 k | ∀ j∈uE i,(t/M)*‖z‖*⟪U j,U i⟫+⟪U j,ι z⟫<=(t/M)*‖z‖}∩ball 0 M,⟪H,z⟫) =∑ j∈uE i,W U t i j*⟪v,U j⟫:=(by have O:∑ j∈uE i,W_off U t i j*⟪v,U j⟫ =∑ j∈uE i,W U t i j*⟪v,U j⟫ :=sCg rfl fun j hj=>(by rw[W_eq_W_off U t (nME hj).symm]);rw[<-O,<-K];ring);rwa[q1] at N
lemma uwZero {k:ℕ} {t:I} (n:0<t) (z:t<1)
 {U:F4 k->S3 k} (g:∀ l,‖U l‖=1) (d:Injective U)
 (e:∀ U':F4 k->S3 k,(∀ l,‖U' l‖=1) -> volume (cC U t)<=volume (cC U' t)) :
 ∀ i:F4 k,∑ j:F4 k,W U t i j•U j=0:=by
 let W:=fun (V:F4 k->S3 k)=>MO211376.W V t;have K:∀ V i,W V i i=-(∑ l∈uE i,⟪V i,V l⟫*W V i l):=fun V i=>W_diag V t i;have O:=fvCC (k:=k) n z;intro i;let w:S3 k:=∑ j∈uE i,W U i j•U j
 have Q:∀ v:S3 k,⟪U i,v⟫=0->⟪v,w⟫=0:=by
  intro v hv
  by_cases q2:v=0;{subst q2;simp}
  . have S:0<‖v‖:=nP q2;let A:S3 k:=‖v‖⁻¹•v;have B:‖A‖=1:=(by rw[nSmul,aOP (iP S),iMC S.ne']);have F:⟪U i,A⟫=0:=(by dsimp[A];rw[iSR,hv,m0]);have hd:=O U g d i A B F
    have M:IsLocalMin (fun h:I=>((k+3:I) * (volume (cC (update U i (cos h•U i+sin h•A)) t)).toReal)) 0:=by
     refine evF fun h=>?_
     dsimp only;have q3:∀ l,‖update U i (cos h•U i+sin h•A) l‖=1:=fun l=>(by by_cases hl:l=i;{subst hl;simp only[update_self];have q5:‖cos h•U l+sin h•A‖^2=1:=(by rw[nA2,norm_smul,nSmul,rNA,g l,B,m1,m1,sqA,sqA,iSL1,iSR,cTr,F,m0,m0,m0,aZ];exact Real.cos_sq_add_sin_sq h);nlinarith[nNN (cos h•U l+sin h•A)]};{simp[update_of_ne hl,g l]});have T:update U i (cos 0•U i+sin 0•A)=U:=(by ext l;by_cases hl:l=i;{subst hl;simp};{simp[update_of_ne hl]});rw[T];have H:volume (ball (0:S3 k) 1)≠⊤ :=(mBLT (x:=(0:S3 k)) (r:=1)).ne;have X:volume (cC (update U i (cos h•U i+sin h•A)) t)≠⊤ :=ntL H (mMn fun x hx=>by simpa [mBl] using hx.1);exact mML (toReal_mono X (e _ q3)) (by positivity)
    have Y:∑ j∈uE i,W U i j*⟪A,U j⟫=0 :=M.hasDerivAt_eq_zero hd;have q1:⟪A,w⟫=0:=(by dsimp[w];rw[inner_sum];simpa only[iSR] using Y);have Z:v=‖v‖•A:=(by dsimp[A];rw[sSm,mIC S.ne',one_smul]);rw[Z,iSL,q1,m0]
 let r:S3 k:=w-⟪U i,w⟫•U i;have G:⟪U i,r⟫=0:=(by dsimp[r];rw[iSuR,iSR,iSelf,g i];ring);have N:⟪r,r⟫=0:=(by have h1:⟪r,w⟫=0:=Q r G;have h2:⟪r,U i⟫=0:=(by rw[iComm];exact G);dsimp[r];rw[iSuR,iSR];change ⟪r,w⟫-⟪U i,w⟫*⟪r,U i⟫=0;rw[h1,h2];ring);have q4:r=0:=inner_self_eq_zero.mp N;have q0:w=⟪U i,w⟫•U i:=sub_eq_zero.mp q4;have J:⟪U i,w⟫=-W U i i:=(by dsimp[w];rw[inner_sum,K U i];simp only[inner_smul_right,neg_neg];refine sCg rfl fun j _=>by ring);rw[<-aSE _ _ (fMU i)];change W U i i•U i+w=0;rw[q0,J,neg_smul,add_neg_cancel]
lemma exCPA {k:ℕ} {t:I} (e:0<t) (n:t<tP (k+3))
 {U:F4 k->S3 k} (g:∀ l,‖U l‖=1) (d:Injective U) :
 ∃ i j:F4 k,i≠j/\2*t^2-1<⟪U i,U j⟫ /\ ∀ l:F4 k,l≠i->l≠j->⟪U i,U l⟫+⟪U j,U l⟫<1+⟪U i,U j⟫:=by
 let S:Finset (F4 k × F4 k):=Finset.offDiag Finset.univ;have H:S.Nonempty:=⟨(0,1),mem_offDiag.mpr ⟨fMU _,fMU _,Fin.zero_ne_one⟩⟩;obtain⟨⟨i,j⟩,N,O⟩:=S.exists_max_image (fun p=>⟪U p.1,U p.2⟫) H;have Q:i≠j:=(mem_offDiag.mp N).2.2
 have z:∀ a b:F4 k,a≠b->⟪U a,U b⟫<=⟪U i,U j⟫:=fun a b Z =>
  O (a,b) (mem_offDiag.mpr ⟨fMU _,fMU _,Z⟩)
 have w:0<=‖∑ l:F4 k,U l‖^2:=sq_nonneg _;rw[<-iSelf,sum_inner] at w;simp_rw[inner_sum] at w
 have K:∑ a:F4 k,∑ b:F4 k,⟪U a,U b⟫ <=(k+4:I)+((k+4:I)*(k+3:I))*⟪U i,U j⟫:=by
  have M:∀ a:F4 k,∑ b:F4 k,⟪U a,U b⟫<=1+(k+3:I)*⟪U i,U j⟫:=by
   intro a;rw[<-aSE _ _ (fMU a),iSelf,g a,oP]
   have T:∑ b∈uE a,⟪U a,U b⟫<=(k+3:I)*⟪U i,U j⟫:=by
    calc ∑ b∈uE a,⟪U a,U b⟫
      <= ∑ _∈uE a,⟪U i,U j⟫ :=sum_le_sum fun b hb=>z a b (nME hb).symm
      _ = (k+3:I)*⟪U i,U j⟫:=by
          rw[sum_const,card_erase_of_mem (fMU a),card_univ,card_fin,show k+4-1=k+3 by omega,nsmul_eq_mul]
          push_cast;ring
   linarith
  calc ∑ a:F4 k,∑ b:F4 k,⟪U a,U b⟫
    <= ∑ _:F4 k,(1+(k+3:I)*⟪U i,U j⟫):=sum_le_sum fun a _=>M a
    _ = (k+4:I)+((k+4:I)*(k+3:I))*⟪U i,U j⟫:=by
        rw[sum_const,card_univ,card_fin,nsmul_eq_mul]
        push_cast;ring
 have A:-((k+3:I)⁻¹)<=⟪U i,U j⟫:=by
  have q2:(0:I)<k+4:=(by positivity);have B:(0:I)<k+3:=(by positivity);have h1:0<=1+(k+3:I)*⟪U i,U j⟫:=(by nlinarith);have h2:-(1:I)<=(k+3:I)*⟪U i,U j⟫:=by linarith
  calc -((k+3:I)⁻¹)=-(1:I)/(k+3:I):=by ring
    _ <=((k+3:I)*⟪U i,U j⟫)/(k+3:I):=div_le_div_of_nonneg_right h2 B.le
    _ = ⟪U i,U j⟫:=by field_simp[B.ne']
 have F:2*t^2-1 < -((k+3:I)⁻¹):=by
  have J:t^2<(tP (k+3))^2:=pow_lt_pow_left₀ n e.le tN0
  have G:(tP (k+3))^2=((k+3:I)-1)/(2*(k+3:I)):=by
   unfold tP;rw[sq_sqrt (div_nonneg (by push_cast;linarith) (by positivity))]
   push_cast;ring
  rw[G] at J;have B:(0:I)<k+3:=(by positivity);have h1:2*(((k+3:I)-1)/(2*(k+3:I)))-1=-((k+3:I)⁻¹):=(by field_simp[B.ne'];ring);linarith
 refine⟨i,j,Q,lLL F A,fun l q0 q1=>?_⟩
 have h1:⟪U i,U l⟫<=⟪U i,U j⟫:=z i l q0.symm;have h2:⟪U j,U l⟫<1:=(by have X:U j≠U l:=fun h=>q1 (d h).symm;have Y:0<‖U j-U l‖^2:=sqP (nP (sub_ne_zero.mpr X));rw[nS2,g j,g l] at Y;linarith);linarith
lemma abs_cos_sub_one_le (x:I) : |cos x-1|<=x^2/2:=by rw[abs_of_nonpos (by linarith[Real.cos_le_one x]),neg_sub];linarith[Real.one_sub_sq_div_two_le_cos (x:=x)]
lemma abs_sin_sub_self_le (x:I) : |sin x-x| <= |x|^3/2:=by
 have B:∀ a b:I,a<=b -> |sin b-sin a-(b-a)|<=(max |a| |b|)^2/2*(b-a):=by
  intro a b w;have G:∀ y∈Icc a b,HasDerivAt (fun s=>sin s-s) (cos y-1) y := fun y _=>(Real.hasDerivAt_sin y).sub (hasDerivAt_id y);have e:ContinuousOn (fun s=>sin s-s) (Icc a b):=by fun_prop
  rcases eq_or_lt_of_le w with rfl | l;{simp}
  . obtain⟨c,F,d⟩:=exists_hasDerivAt_eq_slope (fun s=>sin s-s)
     (fun y=>cos y-1) l e (fun y M=>G y (Set.Ioo_subset_Icc_self M))
    have h:sin b-sin a-(b-a)=(cos c-1)*(b-a):=(by have z:b-a≠0:=sub_ne_zero.mpr l.ne';field_simp[z] at d;linarith);rw[h,abM,aOP (sP l)];have j : |c|<=max |a| |b|:=(by rw[abs_le];have H:=neg_abs_le a;have J:=le_abs_self b;exact ⟨by linarith[F.1,le_max_left |a| |b|],by linarith[F.2,le_max_right |a| |b|]⟩);have A : |cos c-1|<=(max |a| |b|)^2/2 :=lTr (abs_cos_sub_one_le c)
     (div_le_div_of_nonneg_right (by rw[<-sqA c];exact pow_le_pow_left₀ (abN c) j 2) (by norm_num))
    exact mMR A (sNN w)
 rcases le_total 0 x with g | g;{have n:=B 0 x g;simp only[sin_zero,sZ,abs_zero,aON g,max_eq_right g] at n;rw[aON g];have:x^2/2*x=x^3/2:=(by ring);rwa[this] at n};{have n:=B x 0 g;simp only[sin_zero,zero_sub,abs_zero,max_eq_left (abN x)] at n;have K : |-sin x - -x| = |sin x-x|:=(by rw[show -sin x - -x=-(sin x-x) by ring,abs_neg]);rw[K,abs_of_nonpos g] at n;rw[abs_of_nonpos g];have:(-x)^2/2*(-x)=(-x)^3/2:=(by ring);rwa[this] at n}
lemma dSAE {a b c h u:I} (g : |c|<=1)
 (d:0<h) (e:0<=u) (j:u<=1) :
 (|(-(sin (h*u*a))*cos (h*b)*c +cos (h*u*a)*sin (h*b))/h-(b-u*a*c)| <=(|a|^3 + |b|^3 + |a| * |b|^2 + |a|^2 * |b|+1)*h^2) /\
 (|(-(sin (h*u*a))*c)/h-(-u*a*c)| <=(|a|^3 + |b|^3 + |a| * |b|^2 + |a|^2 * |b|+1)*h^2):=by
 set C := |a|^3 + |b|^3 + |a| * |b|^2 + |a|^2 * |b|+1
 have n : |sin (h*u*a)-h*u*a|<=h^3 * |a|^3/2:=by
  have w:=abs_sin_sub_self_le (h*u*a);rw[abM,abM,aOP d,aON e] at w
  have N:h*u * |a|<=h * |a|:=by
   calc h*u * |a|=h*(u * |a|):=by ring
     _ <=h * |a|:=mML (by nlinarith[abN a]) d.le
  have Q:(h*u * |a|)^3<=(h * |a|)^3:=pow_le_pow_left₀ (by positivity) N 3;have S:(h * |a|)^3/2=h^3 * |a|^3/2:=(by ring);linarith
 have B : |cos (h*u*a)-1|<=h^2 * |a|^2/2:=by
  have w:=abs_cos_sub_one_le (h*u*a)
  have N:(h*u*a)^2<=h^2 * |a|^2:=by
   rw[mul_pow,mul_pow,<-sqA a]
   calc h^2*u^2 * |a|^2<=h^2*1 * |a|^2 :=mMR (mML (by nlinarith) (sq_nonneg h)) (sq_nonneg |a|)
     _ = h^2 * |a|^2:=by ring
  linarith
 have F : |sin (h*b)-h*b|<=h^3 * |b|^3/2:=(by have w:=abs_sin_sub_self_le (h*b);rw[abM,aOP d,mul_pow] at w;exact w);have G : |cos (h*b)-1|<=h^2 * |b|^2/2:=(by have w:=abs_cos_sub_one_le (h*b);rw[mul_pow,<-sqA b] at w;exact w);have l : |sin (h*b)|<=h * |b|:=(by have w : |sin (h*b)| <= |h*b|:=Real.abs_sin_le_abs;rwa[abM,aOP d] at w);have z:C*h^2*h=h^3*(|a|^3 + |b|^3 + |a| * |b|^2 + |a|^2 * |b|+1):=(by dsimp[C];ring);constructor
 . have A:(-(sin (h*u*a))*cos (h*b)*c +cos (h*u*a)*sin (h*b))/h-(b-u*a*c) =((-(sin (h*u*a)-h*u*a)*cos (h*b) - (h*u*a)*(cos (h*b)-1))*c +(cos (h*u*a)-1)*sin (h*b) +(sin (h*b)-h*b))/h:=(by field_simp[d.ne'];ring);rw[A,abs_div,aOP d,div_le_iff₀ d]
   have J : |-(sin (h*u*a)-h*u*a)*cos (h*b)|<=h^3 * |a|^3/2:=by
    rw[neg_mul,abs_neg,abM]
    calc _<=(h^3 * |a|^3/2)*1:=mul_le_mul n (Real.abs_cos_le_one _) (abN _) (by positivity)
      _ = h^3 * |a|^3/2:=m1 _
   have K : |(h*u*a)*(cos (h*b)-1)|<=h^3 * |a| * |b|^2/2:=by
    rw[abM,abM,abM,aOP d,aON e]
    have w:h*u * |a|<=h * |a|:=by
     calc h*u * |a|=h*(u * |a|):=by ring
       _ <=h * |a|:=mML (by nlinarith[abN a]) d.le
    calc _<=(h * |a|)*(h^2 * |b|^2/2):=mul_le_mul w G (abN _) (by positivity)
      _ = h^3 * |a| * |b|^2/2:=by ring
   have H : |(-(sin (h*u*a)-h*u*a)*cos (h*b) - (h*u*a)*(cos (h*b)-1))*c| <=h^3 * |a|^3/2+h^3 * |a| * |b|^2/2:=by
    rw[abM]
    calc _<=(h^3 * |a|^3/2+h^3 * |a| * |b|^2/2)*1 :=mul_le_mul (lTr (abs_sub _ _) (add_le_add J K)) g (abN _) (by positivity)
      _ = _:=m1 _
   have M : |(cos (h*u*a)-1)*sin (h*b)|<=h^3 * |a|^2 * |b| / 2:=by
    rw[abM]
    calc _<=(h^2 * |a|^2/2)*(h * |b|):=mul_le_mul B l (abN _) (by positivity)
      _ = h^3 * |a|^2 * |b| / 2:=by ring
   have O:=lTr (abs_add_le _ _) (add_le_add (lTr (abs_add_le _ _) (add_le_add H M)) F);rw[z];nlinarith[pow_pos d 3,pow_nonneg (abN a) 3,pow_nonneg (abN b) 3,mNN (abN a) (sq_nonneg |b|),mNN (sq_nonneg |a|) (abN b)]
 . have A:(-(sin (h*u*a))*c)/h-(-u*a*c) =(-(sin (h*u*a)-h*u*a)*c)/h:=(by field_simp[d.ne'];ring);rw[A,abs_div,aOP d,div_le_iff₀ d,neg_mul,abs_neg,abM]
   have w : |sin (h*u*a)-h*u*a| * |c|<=h^3 * |a|^3/2:=by
    calc _<=(h^3 * |a|^3/2)*1:=mul_le_mul n g (abN _) (by positivity)
      _ = h^3 * |a|^3/2:=m1 _
   rw[z];nlinarith[pow_pos d 3,pow_nonneg (abN a) 3,pow_nonneg (abN b) 3,mNN (abN a) (sq_nonneg |b|),mNN (sq_nonneg |a|) (abN b)]
lemma dSST {k:ℕ} {t:I} (J:0<t) (K:t<1)
 {U:F4 k->S3 k} (B:∀ l,‖U l‖=1) (H:Injective U)
 {e:S3 k} (z:‖e‖=1) (w:∀ j:F4 k,⟪U j,e⟫=0)
 (d:F4 k->I) {g:I} (F:0<g)
 (A:∀ h:I,|h| < g->∀ (m:F4 k) (s:I),|s| <= |h| -> Injective (update (fun j:F4 k => if j.1<m.1 then cos (h*d j)•U j+sin (h*d j)•e else U j) m (cos (s*d m)•U m+sin (s*d m)•e)))
 (m:F4 k) :
 Tendsto (fun h:I =>
  ((k+3:I)*(volume (cC (fun j:F4 k =>
   if j.1<m.1+1 then cos (h*d j)•U j+sin (h*d j)•e else U j) t)).toReal -
   (k+3:I)*(volume (cC (fun j:F4 k =>
    if j.1<m.1 then cos (h*d j)•U j+sin (h*d j)•e else U j) t)).toReal)/h^2)
  (𝓝[>] 0)
  (𝓝 (d m*∑ j∈uE m,W U t m j * (if j.1<m.1 then d j-(1/2:I)*d m*⟪U m,U j⟫ else -(1/2:I)*d m*⟪U m,U j⟫))):=by
 let W:=fun (V:F4 k->S3 k)=>MO211376.W V t;have q6:∀ i j,i≠j->ContinuousOn (fun V=>W V i j)
  {V | (∀ l,‖V l‖=1)/\Injective V} :=
  fun i j ps=>(cWOff J K i j ps).congr fun V _=>W_eq_W_off V t ps
 have p1:=fvCC (k:=k) J K
 let q4:I->F4 k->S3 k:=fun s j =>
  cos (s*d j)•U j+sin (s*d j)•e
 have q7:∀ s j,‖q4 s j‖=1:=fun s j=>by have z2:‖q4 s j‖^2=1:=(by dsimp[q4];rw[nA2,norm_smul,nSmul,rNA,B j,z,m1,m1,sqA,sqA,iSL1,iSR,cTr,w j,m0,m0,m0,aZ];exact Real.cos_sq_add_sin_sq (s*d j));nlinarith[nNN (q4 s j)]
 let T:I->ℕ->F4 k->S3 k:=fun h n j =>
  if j.1<n then q4 h j else U j
 let Q:I->I->F4 k->S3 k:=fun h s =>
  update (T h m.1) m (q4 s m)
 have q1:∀ h s j,‖Q h s j‖=1:=fun h s j=>(by dsimp[Q,T];by_cases X:j=m;{subst X;simp[q7]};{simp[update_of_ne X];split_ifs;exact q7 h j;exact B j});let f:(F4 k->S3 k)->I:=fun V=>(k+3:I)*(volume (cC V t)).toReal
 let M:I->S3 k:=fun s =>
  -(sin (s*d m))•U m+cos (s*d m)•e
 have qs:∀ h:I,0<h->h<g->∀ s∈uIcc 0 h,HasDerivAt (fun s':I=>f (Q h s'))
  (d m*∑ j∈uE m,W (Q h s) m j*⟪M s,Q h s j⟫) s:=by
  intro h O q9 s hs;have qt : |s| <= |h|:=(by rw[Set.uIcc_of_le O.le] at hs;rw[aON hs.1,aOP O];exact hs.2);have p2:Injective (Q h s):=A h (by rwa[aOP O]) m s qt;have qg:‖M s‖=1:=(by have z2:‖M s‖^2=1:=(by dsimp[M];rw[nA2,norm_smul,nSmul,rNA,abs_neg,B m,z,m1,m1,sqA,sqA,iSL1,iSR,cTr,w m,m0,m0,m0,aZ];have:=Real.sin_sq_add_cos_sq (s*d m);linarith);nlinarith[nNN (M s)]);have qh:⟪Q h s m,M s⟫=0:=(by dsimp[Q,M,q4];rw[update_self];simp only[iAL,iAR,iSL1,inner_smul_right,cTr,iSelf,B m,z,w m,iComm (U m) e];ring);have hd0:=p1 (Q h s) (q1 h s) p2 m (M s) qg qh;have ph:HasDerivAt (fun h':I=>f (update (Q h s) m (cos h'•Q h s m+sin h'•M s)))
   (∑ j∈uE m,W (Q h s) m j*⟪M s,Q h s j⟫) ((s-s)*d m):=by
   rwa[sS,zM0]
  have pj:HasDerivAt (fun s':I=>(s'-s)*d m) (d m) s:=(by simpa using ((hasDerivAt_id s).sub_const s).mul_const (d m));have q3:=ph.comp s pj
  have z3:(fun s':I=>f (update (Q h s) m (cos ((s'-s)*d m)•Q h s m+sin ((s'-s)*d m)•M s))) = fun s':I=>f (Q h s'):=by
   ext s';congr 1;funext j
   by_cases X:j=m;{subst X;simp only[Q,update_self,q4,M];have qi:s'*d j=s*d j+(s'-s)*d j:=(by ring);rw[qi,Real.cos_add,Real.sin_add];ext i;simp only[PiLp.add_apply,PiLp.smul_apply,sEM];ring};{simp[Q,update_of_ne X]}
  dsimp only[Function.comp_def] at q3;rw[z3] at q3;simpa [mul_comm] using q3
 let G:I->I->I:=fun h u =>
  d m*∑ j∈uE m,W (Q h (h*u)) m j*(⟪M (h*u),Q h (h*u) j⟫/h)
 let G0:I->I:=fun u =>
  d m*∑ j∈uE m,W U m j * (if j.1<m.1 then d j-u*d m*⟪U m,U j⟫ else -u*d m*⟪U m,U j⟫)
 have z4:∫ u in (0:I)..1,G0 u =d m*∑ j∈uE m,W U m j * (if j.1<m.1 then d j-(1/2:I)*d m*⟪U m,U j⟫ else -(1/2:I)*d m*⟪U m,U j⟫):=by
  have p3:∀ u:I,G0 u =(d m*∑ j∈uE m,W U m j*(if j.1<m.1 then d j else 0)) +(d m*∑ j∈uE m,W U m j*(-(d m*⟪U m,U j⟫)))*u:=fun u=>by
   dsimp[G0];rw[mul_assoc (d m),sum_mul,mul_sum,mul_sum,mul_sum,<-sum_add_distrib];refine sCg rfl fun j _=>?_
   split_ifs <;> ring
  simp_rw[p3];have qw:IntervalIntegrable
   (fun u:I=>(d m*∑ j∈uE m,W U m j*-(d m*⟪U m,U j⟫))*u) volume 0 1 :=
   (by fun_prop:Ct _).intervalIntegrable 0 1
  rw[intervalIntegral.integral_add intervalIntegrable_const qw,intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_id];have pv:(1:I)-0=1:=(by norm_num);have pw:((1:I)^2-(0:I)^2)/2=1/2:=(by norm_num);rw[pv,one_smul,pw,mul_assoc (d m),sum_mul,mul_sum,mul_sum,mul_sum,<-sum_add_distrib];refine sCg rfl fun j _=>?_
  split_ifs <;> ring
 have q2:(uE m).Nonempty:=by
  refine⟨if m=0 then 1 else 0,mEr ⟨?_,fMU _⟩⟩
  split_ifs with hm0;{rw[hm0];exact Fin.zero_ne_one.symm};{exact Ne.symm hm0}
 have p8:∀ ε>0,∃ δ>0,δ<=g/\∀ h:I,0<h->h<δ->∀ u∈Icc (0:I) 1,|G h u-G0 u| < ε:=by
  intro ε pd;have qj:∀ j∈uE m,∃ z7>0,z7<=g/\∀ h:I,0<h->h<z7->∀ u∈Icc (0:I) 1,|W (Q h (h*u)) m j*(⟪M (h*u),Q h (h*u) j⟫/h) - W U m j*(if j.1<m.1 then d j-u*d m*⟪U m,U j⟫ else -u*d m*⟪U m,U j⟫)| <
   ε/((|d m|+1)*(k+4:I)):=by
   intro j hj;have X:j≠m:=nME hj;set q5:=ε/((|d m|+1)*(k+4:I));have qa0:0<q5:=(by positivity);let Z:I := |d j| + |d m|+1;have qv:0<Z:=(by positivity);obtain⟨w8,w9,p0⟩:=Metric.continuousOn_iff.mp (q6 m j X.symm) U ⟨B,H⟩
    (q5/(2*Z)) (by positivity)
   have qa:∀ h u:I,⟪M (h*u),Q h (h*u) j⟫ = if j.1<m.1 then
    -(sin (h*u*d m))*cos (h*d j)*⟪U m,U j⟫ +cos (h*u*d m)*sin (h*d j)
    else -(sin (h*u*d m))*⟪U m,U j⟫:=fun h u=>by
    dsimp[M,Q,T];rw[update_of_ne X];split_ifs;{dsimp[q4];simp only[iAL,iAR,iSL1,inner_smul_right,cTr,w m,iComm (U j) e,w j,iSelf,z];ring};{simp only[iAL,iSL,iComm (U j) e,w j];ring}
   let Cj:I:=(|d m|^3 + |d j|^3 + |d m| * |d j|^2 + |d m|^2 * |d j|)+1;have z5:0<Cj:=(by positivity);have qk:∀ h:I,0<h->∀ u∈Icc (0:I) 1,|⟪M (h*u),Q h (h*u) j⟫/h - (if j.1<m.1 then d j-u*d m*⟪U m,U j⟫ else -u*d m*⟪U m,U j⟫)|<=Cj*h^2:=(by intro h hh u ⟨py,pz⟩;rw[qa];have qu : |⟪U m,U j⟫|<=1:=(by have:=aRI (U m) (U j);rwa[B m,B j,m1] at this);have z6:=dSAE (a:=d m) (b:=d j) (c:=⟪U m,U j⟫) qu hh py pz;split_ifs;{exact z6.1};{exact z6.2});let qm:I:=(Finset.univ.sup' ⟨0,fMU 0⟩ (fun l:F4 k => |d l|))+1;have pf:0<qm:=(by have:0<=Finset.univ.sup' ⟨0,fMU 0⟩ (fun l:F4 k => |d l|) :=lTr (abN (d 0)) (Finset.le_sup' (fun l:F4 k => |d l|) (fMU 0));linarith);let z7:I:=min g (min (w8/(2*qm)) (min (sqrt (q5/(2*Cj*(|W U m j|+1)))) (sqrt (1/Cj))));have qx:0<z7 :=lt_min F (lt_min (dPs w9 (by positivity)) (lt_min (sqrt_pos.mpr (by positivity)) (sqrt_pos.mpr (by positivity))));refine⟨z7,qx,min_le_left _ _,fun h O qf u hu=>?_⟩
   have qn:h<g:=lLL qf (min_le_left _ _);have p9:h<w8/(2*qm):=lLL qf (lTr (min_le_right _ _) (min_le_left _ _));have z8:h<sqrt (q5/(2*Cj*(|W U m j|+1))) :=lLL qf (lTr (min_le_right _ _) (lTr (min_le_right _ _) (min_le_left _ _)));have z9:h<sqrt (1/Cj) :=lLL qf (lTr (min_le_right _ _) (lTr (min_le_right _ _) (min_le_right _ _)));have pg:Cj*h^2<1:=(by have z2:h^2<1/Cj:=(by have:=pow_lt_pow_left₀ z9 O.le tN0;rwa[sq_sqrt (by positivity)] at this);have:=(lt_div_iff₀ z5).mp z2;linarith);have qp:Cj*h^2*(|W U m j|+1)<q5/2:=by have z2:h^2<q5/(2*Cj*(|W U m j|+1)):=(by have:=pow_lt_pow_left₀ z8 O.le tN0;rwa[sq_sqrt (by positivity)] at this);have:=(lt_div_iff₀ (by positivity:0<2*Cj*(|W U m j|+1))).mp z2;linarith
   have qy:dist (Q h (h*u)) U<w8:=by
    rw[dist_pi_lt_iff w9];intro l;rw[dist_eq_norm]
    have q8:∀ s:I,|s|<=h->‖q4 s l-U l‖<w8:=fun s hs=>by
     dsimp[q4];have pk:cos (s*d l)•U l+sin (s*d l)•e-U l =(cos (s*d l)-1)•U l+sin (s*d l)•e:=(by module);rw[pk]
     have h1:‖(cos (s*d l)-1)•U l+sin (s*d l)•e‖ <=|cos (s*d l)-1| + |sin (s*d l)|:=by
      calc _<=‖(cos (s*d l)-1)•U l‖+‖sin (s*d l)•e‖:=norm_add_le _ _
        _ = |cos (s*d l)-1| + |sin (s*d l)|:=by rw[norm_smul,nSmul,rNA,B l,z,m1,m1]
     have h2 : |cos (s*d l)-1| <= |s*d l|:=(by simpa [cos_zero] using Real.abs_cos_sub_cos_le (s*d l) 0);have h3 : |sin (s*d l)| <= |s*d l|:=Real.abs_sin_le_abs;have h4 : |d l| < qm:=(by have:=Finset.le_sup' (fun q:F4 k => |d q|) (fMU l);dsimp[qm];linarith);have h5 : |s*d l|<=h*qm:=(by rw[abM];exact mul_le_mul hs h4.le (abN _) O.le);have h6:2*(h*qm)<w8:=(by have:=(lt_div_iff₀ (by positivity:0<2*qm)).mp p9;linarith);linarith
    dsimp[Q,T];by_cases pr:l=m;{subst pr;rw[update_self];exact q8 (h*u) (by rw[abM,aOP O,aON hu.1];nlinarith[hu.2])}
    . rw[update_of_ne pr];split_ifs
      . exact q8 h (by rw[aOP O])
      . simp[w9]
   have qb : |h*u| <= |h|:=(by rw[abM,aOP O,aON hu.1];nlinarith[hu.2]);have w1 : |W (Q h (h*u)) m j-W U m j| < q5/(2*Z):=(by have:=p0 (Q h (h*u)) ⟨q1 h (h*u),A h (by rwa[aOP O]) m (h*u) qb⟩ qy;simpa [dist_eq] using this);set S := if j.1<m.1 then d j-u*d m*⟪U m,U j⟫ else -u*d m*⟪U m,U j⟫;set N:=⟪M (h*u),Q h (h*u) j⟫/h
   have p6 : |S| <= |d j| + |d m|:=by
    have qu : |⟪U m,U j⟫|<=1:=by have:=aRI (U m) (U j);rwa[B m,B j,m1] at this
    have pm : |u*d m*⟪U m,U j⟫| <= |d m|:=by
     rw[abM,abM,aON hu.1]
     calc u * |d m| * |⟪U m,U j⟫|<=1 * |d m| * 1 :=mul_le_mul (mul_le_mul hu.2 le_rfl (abN _) zL1) qu (abN _) (by positivity)
       _ = |d m|:=by ring
    dsimp[S];split_ifs;{exact lTr (abs_sub _ _) (add_le_add le_rfl pm)};{rw[neg_mul,neg_mul,abs_neg];linarith[abN (d j)]}
   have qz : |N-S|<=Cj*h^2:=qk h O u hu
   have w2 : |N|<=Z:=by
    have h1 : |N| <= |S| + |N-S|:=by
     have:N=S+(N-S):=by ring
     conv_lhs=>rw[this]
     exact abs_add_le _ _
    dsimp[Z];linarith
   have p4:W (Q h (h*u)) m j*N-W U m j*S =(W (Q h (h*u)) m j-W U m j)*N+W U m j*(N-S):=(by ring);rw[p4]
   have pt : |(W (Q h (h*u)) m j-W U m j)*N| < q5/2:=by
    rw[abM]
    calc _ <= |W (Q h (h*u)) m j-W U m j| * Z:=mML w2 (abN _)
      _ < (q5/(2*Z))*Z:=mul_lt_mul_of_pos_right w1 qv
      _ = q5/2:=by field_simp[qv.ne']
   have pu : |W U m j*(N-S)| < q5/2:=by
    rw[abM]
    calc _<=(|W U m j|+1)*(Cj*h^2):=mul_le_mul (by linarith) qz (abN _) (by positivity)
      _ = Cj*h^2*(|W U m j|+1):=mul_comm _ _
      _ < q5/2:=qp
   exact lLe (abs_add_le _ _) (by linarith)
  choose pc qe using qj;let qc:I:=(uE m).inf' q2
   (fun j => if hj:j∈uE m then pc j hj else g)
  have qd:0<qc:=(by rw[Finset.lt_inf'_iff];intro j hj;simp only[dif_pos hj];exact(qe j hj).1);have qq:qc<=g:=(by obtain⟨j,hj⟩:=q2;exact lTr (Finset.inf'_le _ hj) (by simp only[dif_pos hj];exact(qe j hj).2.1));refine⟨qc,qd,qq,fun h O q9 u hu=>?_⟩
  dsimp[G,G0];rw[<-mul_sub,<-sum_sub_distrib,abM];have w3 : |∑ j∈uE m,(W (Q h (h*u)) m j*(⟪M (h*u),Q h (h*u) j⟫/h) - W U m j*(if j.1<m.1 then d j-u*d m*⟪U m,U j⟫ else -u*d m*⟪U m,U j⟫))| <
   ((k+3:I)*(ε/((|d m|+1)*(k+4:I)))):=by
   calc _<=∑ j∈uE m,|W (Q h (h*u)) m j*(⟪M (h*u),Q h (h*u) j⟫/h) - W U m j*(if j.1<m.1 then d j-u*d m*⟪U m,U j⟫ else -u*d m*⟪U m,U j⟫)| :=Finset.abs_sum_le_sum_abs _ _
     _ < ∑ _∈uE m,(ε/((|d m|+1)*(k+4:I))) :=Finset.sum_lt_sum_of_nonempty q2 fun j hj =>
           (qe j hj).2.2 h O (lLL q9 (lTr (Finset.inf'_le _ hj) (by simp only[dif_pos hj];exact le_rfl))) u hu
     _ = (k+3:I)*(ε/((|d m|+1)*(k+4:I))):=by
         rw[sum_const,card_erase_of_mem (fMU m),card_univ,card_fin,show k+4-1=k+3 by omega,nsmul_eq_mul]
         push_cast;ring
  calc |d m| * _<=(|d m|+1)*((k+3:I)*(ε/((|d m|+1)*(k+4:I)))) :=mul_le_mul (by linarith) w3.le (abN _) (by positivity)
    _ = ((k+3:I)/(k+4:I))*ε:=by field_simp[(by positivity:(|d m|+1)≠0),(by positivity:(k+4:I)≠0)]
    _ < 1*ε:=by refine mul_lt_mul_of_pos_right ?_ pd;rw[div_lt_one (by positivity)];linarith
    _ = ε:=oM ε
 have pn:∀ h:I,0<h->h<g -> (f (T h (m.1+1))-f (T h m.1))/h^2=∫ u in (0:I)..1,G h u:=by
  intro h O q9;have pp:Q h 0=T h m.1:=(by ext j;dsimp[Q,T];by_cases X:j=m;{subst X;simp[q4]};{simp[update_of_ne X]});have pq:Q h h=T h (m.1+1):=by ext j;dsimp[Q,T];by_cases X:j=m;{subst X;simp};{rw[update_of_ne X];have w4:j.1<m.1+1↔j.1<m.1:=(by have hne:j.1≠m.1:=fun h=>X (Fin.ext h);omega);simp[w4]}
  have z0:ContinuousOn (fun s:I =>
   d m*∑ j∈uE m,W (Q h s) m j*⟪M s,Q h s j⟫) (uIcc 0 h):=by
   have Y:Ct (fun s:I=>Q h s):=by
    refine continuous_pi fun j=>?_
    dsimp[Q,T];by_cases X:j=m
    . subst X;simp only[update_self];exact((continuous_cos.comp (ctI.mul ctC)).smul ctC).add
       ((continuous_sin.comp (ctI.mul ctC)).smul ctC)
    . simp only[update_of_ne X];exact ctC
   have q0:Ct M :=(((continuous_sin.comp (ctI.mul ctC)).neg).smul ctC).add
    ((continuous_cos.comp (ctI.mul ctC)).smul ctC)
   refine continuousOn_const.mul (continuousOn_finsetSum _ fun j hj=>?_)
   have X:j≠m:=nME hj
   have w5:ContinuousOn (fun s:I=>W (Q h s) m j) (uIcc 0 h):=by
    refine(q6 m j X.symm).comp Y.continuousOn fun s hs=>?_
    have qt : |s| <= |h|:=(by rw[Set.uIcc_of_le O.le] at hs;rw[aON hs.1,aOP O];exact hs.2);exact ⟨q1 h s,A h (by rwa[aOP O]) m s qt⟩
   exact w5.mul ((q0.inner ((continuous_apply j).comp Y)).continuousOn)
  have qr:=intervalIntegral.integral_eq_sub_of_hasDerivAt (qs h O q9) z0.intervalIntegrable;rw[pp,pq] at qr;rw[<-qr];have q3:=intervalIntegral.integral_comp_mul_left (a:=(0:I)) (b:=1) (c:=h)
   (f:=fun s:I=>d m*∑ j∈uE m,W (Q h s) m j*⟪M s,Q h s j⟫) O.ne'
  simp only[m0,m1,sEM] at q3;have pa:(fun u:I=>G h u) = fun u=>h⁻¹*(d m*∑ j∈uE m,W (Q h (h*u)) m j*⟪M (h*u),Q h (h*u) j⟫):=(by ext u;dsimp[G];rw[mul_comm h⁻¹,mul_assoc,sum_mul];congr 1;refine sCg rfl fun j _=>by ring);rw[pa];rw[intervalIntegral.integral_const_mul (r:=h⁻¹),q3];field_simp[O.ne']
 rw[<-z4,Metric.tendsto_nhds];intro ε pd;obtain⟨δ,hδ,pe,hbd⟩:=p8 (ε/2) (half_pos pd);refine mem_of_superset (inter_mem_nhdsWithin _ (ball_mem_nhds (0:I) hδ)) ?_
 intro h ⟨p5,w7⟩;rw[mem_ofPred_eq];have O:0<h:=p5;have q9:h<δ:=(by simpa [mBl,dist_eq,aOP O] using w7);have qn:h<g:=lLL q9 pe;rw[dist_eq,pn h O qn]
 have w6:ContinuousOn (G h) (uIcc 0 1):=by
  have Y:Ct (fun u:I=>Q h (h*u)):=by
   refine continuous_pi fun j=>?_
   dsimp[Q,T];by_cases X:j=m
   . subst X;simp only[update_self];exact((continuous_cos.comp ((ctC.mul ctI).mul ctC)).smul ctC).add
      ((continuous_sin.comp ((ctC.mul ctI).mul ctC)).smul ctC)
   . simp only[update_of_ne X];exact ctC
  have q0:Ct (fun u:I=>M (h*u)) :=(((continuous_sin.comp ((ctC.mul ctI).mul ctC)).neg).smul ctC).add
   ((continuous_cos.comp ((ctC.mul ctI).mul ctC)).smul ctC)
  refine continuousOn_const.mul (continuousOn_finsetSum _ fun j hj=>?_)
  have X:j≠m:=nME hj
  have w5:ContinuousOn (fun u:I=>W (Q h (h*u)) m j) (uIcc 0 1):=by
   refine(q6 m j X.symm).comp Y.continuousOn fun u hu=>?_
   rw[Set.uIcc_of_le zL1] at hu;have qb : |h*u| <= |h|:=(by rw[abM,aOP O,aON hu.1];nlinarith[hu.2]);exact ⟨q1 h (h*u),A h (by rwa[aOP O]) m (h*u) qb⟩
  exact w5.mul (((q0.inner ((continuous_apply j).comp Y)).div_const h).continuousOn)
 have z1:Ct G0:=by
  refine ctC.mul (continuous_finsetSum _ fun j _=>ctC.mul ?_)
  split_ifs <;> fun_prop
 rw[<-intervalIntegral.integral_sub w6.intervalIntegrable z1.continuousOn.intervalIntegrable]
 have p7 : |∫ u in (0:I)..1,(G h u-G0 u)|<=ε/2:=by
  have h1:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:I)) (b:=1)
   (C:=ε/2) (f:=fun u=>G h u-G0 u) fun u hu=>by rw[Set.uIoc_of_le zL1] at hu;have px:u∈Icc (0:I) 1:=⟨hu.1.le,hu.2⟩;simpa [rNA] using (hbd h O q9 u px).le
  simpa [rNA] using h1
 linarith
lemma wPSD {k:ℕ} {t:I} (z:0<t) (A:t<1)
 {U:F4 k->S3 k} (n:∀ l,‖U l‖=1) (d:Injective U)
 (w:∀ U':F4 k->S3 k,(∀ l,‖U' l‖=1) -> volume (cC U t)<=volume (cC U' t))
 (B:∀ i:F4 k,∑ j:F4 k,W U t i j•U j=0)
 (g:∃ i₀ j₀:F4 k,i₀≠j₀/\0<W U t i₀ j₀) :
 ∀ η:F4 k->I,0<=∑ i:F4 k,∑ j:F4 k,η i*W U t i j*η j:=by
 let W:=fun (V:F4 k->S3 k)=>MO211376.W V t;have Z:∀ V i j,W V i j=W V j i:=fun V i j=>W_symm V t i j;have q6:∀ V i j,i≠j->0<=W V i j:=fun V i j z5=>(by dsimp[W];rw[W_eq_W_off V t z5];exact W_off_nonneg V t i j);have q0:∀ V i,W V i i=-(∑ l∈uE i,⟪V i,V l⟫*W V i l):=fun V i=>W_diag V t i;intro η;let G:Submodule I (S3 k):=span I (Set.range U)
 by_cases p2:finrank I G=k+3
 ·
  let L:(F4 k->I) →ₗ[I] S3 k :=
   { toFun:=fun x=>∑ j:F4 k,x j•U j
     map_add':=fun x y=>by simp[add_smul,sum_add_distrib]
     map_smul':=fun r x=>by simp[smul_sum,mul_smul] }
  have z4:LinearMap.range L=G:=by
   refine le_antisymm ?_ ?_
   . rintro _ ⟨x,rfl⟩;change ∑ j:F4 k,x j•U j∈G
     exact Submodule.sum_mem G fun j _ =>
      smul_mem G (x j) (subset_span ⟨j,rfl⟩)
   . rw[Submodule.span_le];rintro _ ⟨j,rfl⟩;refine⟨(Pi.single j (1:I):F4 k->I),?_⟩
     change ∑ l:F4 k,(Pi.single j (1:I):F4 k->I) l•U l=U j;simp[Pi.single_apply]
  have qj:finrank I (LinearMap.ker L)=1:=(by have pj:=LinearMap.finrank_range_add_finrank_ker L;rw[z4,p2,Module.finrank_fin_fun] at pj;omega);obtain⟨⟨v,qg⟩,qh⟩:=Module.finrank_pos_iff_exists_ne_zero.mp (by omega:0<finrank I (LinearMap.ker L));have w7:v≠0:=fun h=>qh (Subtype.ext h)
  have q7:∀ x:F4 k->I,x∈LinearMap.ker L->∃ c:I,x=c•v:=by
   intro x hx
   have qt:span I ({(⟨v,qg⟩:LinearMap.ker L)}:Set (LinearMap.ker L))=⊤:=by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw[finrank_span_singleton qh,qj]
   have w4:(⟨x,hx⟩:LinearMap.ker L)∈span I ({(⟨v,qg⟩:LinearMap.ker L)}:Set _):=(by rw[qt];trivial);rw[Submodule.mem_span_singleton] at w4;obtain⟨c,hc⟩:=w4;exact ⟨c,(cA Subtype.val hc).symm⟩
  have qk:∀ i:F4 k,(fun j=>W U i j)∈LinearMap.ker L:=fun i=>B i;have qu:∀ i:F4 k,∃ c:I,∀ j:F4 k,W U i j=c*v j:=fun i=>(by obtain⟨c,hc⟩:=q7 (fun j=>W U i j) (qk i);exact ⟨c,fun j=>congrFun hc j⟩);choose c hc using qu;have w8:∃ M:F4 k,v M≠0:=(by by_contra q3;push Not at q3;exact w7 (funext q3));obtain⟨M,p3⟩:=w8;let O:I:=c M/v M;have Q:∀ i j:F4 k,W U i j=O*v i*v j:=(by intro i j;have p9:=Z U i M;rw[hc i M,hc M i] at p9;have pk:c i=O*v i:=(by dsimp[O];field_simp[p3];linarith);rw[hc i j,pk]);have qm:0<∑ i:F4 k,∑ j:F4 k,W U i j:=(by have qn:∀ i:F4 k,∑ j:F4 k,W U i j=∑ j∈uE i,(1-⟪U i,U j⟫)*W U i j:=(by intro i;rw[<-aSE _ _ (fMU i),q0 U i];have:-(∑ l∈uE i,⟪U i,U l⟫*W U i l) +∑ l∈uE i,W U i l =∑ l∈uE i,(1-⟪U i,U l⟫)*W U i l:=(by rw[<-sum_neg_distrib,<-sum_add_distrib];exact sCg rfl fun l _=>by ring);exact this);simp_rw[qn];obtain⟨i₀,j₀,qi,p4⟩:=g;have S:∀ i:F4 k,∀ j∈uE i,0<=(1-⟪U i,U j⟫)*W U i j:=(by intro i j hj;have z5:i≠j:=(nME hj).symm;have pa:⟪U i,U j⟫<1:=(by have q8:U i≠U j:=fun h=>z5 (d h);have z6:0<‖U i-U j‖^2:=sqP (nP (sub_ne_zero.mpr q8));rw[nS2,n i,n j] at z6;linarith);exact mNN (by linarith) (q6 U i j z5));have qv:0<∑ j∈uE i₀,(1-⟪U i₀,U j⟫)*W U i₀ j:=(by have pa:⟪U i₀,U j₀⟫<1:=(by have q8:U i₀≠U j₀:=fun h=>qi (d h);have z6:0<‖U i₀-U j₀‖^2:=sqP (nP (sub_ne_zero.mpr q8));rw[nS2,n i₀,n j₀] at z6;linarith);have z7:0<(1-⟪U i₀,U j₀⟫)*W U i₀ j₀:=mPs (by linarith) p4;exact lLL z7 (single_le_sum (S i₀) (mEr ⟨qi.symm,fMU j₀⟩)));exact lLL qv (single_le_sum (fun i _=>sum_nonneg (S i)) (fMU i₀)));have qw:∑ i:F4 k,∑ j:F4 k,W U i j=O*(∑ i:F4 k,v i)^2:=(by simp_rw[Q];have:∀ i:F4 k,∑ j:F4 k,O*v i*v j=(O*v i)*∑ j,v j := fun i=>(mul_sum _ _ _).symm;simp_rw[this,<-sum_mul,<-mul_sum];ring);have p6:0<O:=(by rw[qw] at qm;have pg:0<=(∑ i:F4 k,v i)^2:=sq_nonneg _;nlinarith);have qp:∑ i:F4 k,∑ j:F4 k,η i*W U i j*η j =O*(∑ i:F4 k,η i*v i)^2:=(by simp_rw[Q];have:∀ i:F4 k,∑ j:F4 k,η i*(O*v i*v j)*η j =(O*(η i*v i))*∑ j:F4 k,η j*v j:=fun i=>(by rw[mul_sum];exact sCg rfl fun j _=>by ring);simp_rw[this,<-sum_mul,<-mul_sum];ring);rw[qp];positivity
 ·
  have pc:finrank I G<k+3:=(by have pu:finrank I G<=k+3:=(by simpa [fES] using Submodule.finrank_le G);omega);have q9:0<finrank I Gᗮ:=(by have:=fAFO G;rw[fES] at this;omega);obtain⟨⟨T,p5⟩,qd⟩:=Module.finrank_pos_iff_exists_ne_zero.mp q9;have qq:T≠0:=fun h=>qd (Subtype.ext h);have J:0<‖T‖:=nP qq;let e:S3 k:=‖T‖⁻¹•T;have q1:‖e‖=1:=by rw[nSmul,aOP (iP J),iMC J.ne']
  have q2:∀ j:F4 k,⟪U j,e⟫=0:=fun j=>by
   have h1:⟪U j,T⟫=0:=(mem_orthogonal G T).mp p5 (U j)
    (subset_span (Set.mem_range_self j))
   dsimp[e];rw[iSR,h1,m0]
  let K:I->F4 k->S3 k:=fun s j =>
   cos (s*η j)•U j+sin (s*η j)•e
  have H:∀ s j,‖K s j‖=1:=fun s j=>by have z6:‖K s j‖^2=1:=(by dsimp[K];rw[nA2,norm_smul,nSmul,rNA,n j,q1,m1,m1,sqA,sqA,iSL1,iSR,cTr,q2 j,m0,m0,m0,aZ];exact Real.cos_sq_add_sin_sq (s*η j));nlinarith[nNN (K s j)]
  let F:I->ℕ->F4 k->S3 k:=fun h m j =>
   if j.1<m then K h j else U j
  let γ:I->F4 k->I->F4 k->S3 k:=fun h m s =>
   update (F h m.1) m (K s m)
  have p7:∀ h m s j,‖γ h m s j‖=1:=fun h m s j=>by dsimp[γ,F];by_cases z1:j=m;{subst z1;simp[H]};{simp[update_of_ne z1];split_ifs;exact H h j;exact n j}
  have z8:∃ δ:I,0<δ/\∀ h:I,|h| < δ->∀ (m:F4 k) (s:I),|s| <= |h| -> Injective (γ h m s):=by
   let qx:Finset (F4 k × F4 k):=Finset.offDiag Finset.univ;have w9:qx.Nonempty:=⟨(0,1),mem_offDiag.mpr ⟨fMU _,fMU _,Fin.zero_ne_one⟩⟩;obtain⟨⟨w5,w6⟩,w1,w2⟩:=qx.exists_min_image (fun p=>‖U p.1-U p.2‖) w9;have ph:0<‖U w5-U w6‖ :=nP (sub_ne_zero.mpr fun h=>(mem_offDiag.mp w1).2.2 (d h));let qe:=‖U w5-U w6‖
   have qa:∀ j:F4 k,Ct (fun s:I=>K s j):=fun j =>
    ((continuous_cos.comp (ctI.mul ctC)).smul ctC).add
     ((continuous_sin.comp (ctI.mul ctC)).smul ctC)
   have p0:∀ j:F4 k,∀ᶠ s:I in 𝓝 0,‖K s j-U j‖<qe/3:=fun j=>(by have h1:ContinuousAt (fun s:I=>‖K s j-U j‖) 0:=((qa j).sub ctC).norm.continuousAt;have h0:‖K 0 j-U j‖<qe/3:=(by dsimp[K];simp only[zM0,cos_zero,one_smul,sin_zero,zero_smul,aZ,sS,norm_zero];linarith);exact h1.eventually (gt_mem_nhds h0));have q3:=eventually_all.mpr p0;rw[Metric.eventually_nhds_iff] at q3;obtain⟨δ,pq,z2⟩:=q3;refine⟨δ,pq,fun h hh m s hs a b ps=>?_⟩
   by_contra q8;have pm:qe<=‖U a-U b‖:=w2 (a,b) (mem_offDiag.mpr ⟨fMU _,fMU _,q8⟩)
   have qf:∀ j:F4 k,‖γ h m s j-U j‖<qe/3:=fun j=>by
    dsimp[γ,F];by_cases z1:j=m;{subst z1;rw[update_self];exact z2 (by simpa [mBl,dist_eq] using lLe hs hh) j}
    . rw[update_of_ne z1];split_ifs
      . exact z2 (by simpa [mBl,dist_eq] using hh) j
      . simp;linarith
   have pt:‖U a-U b‖<=‖γ h m s a-U a‖+‖γ h m s b-U b‖:=by
    have h1:U a-U b=(γ h m s b-U b)-(γ h m s a-U a):=(by rw[ps];abel);rw[h1]
    calc ‖(γ h m s b-U b)-(γ h m s a-U a)‖
      <= ‖γ h m s b-U b‖+‖γ h m s a-U a‖:=norm_sub_le _ _
      _ = ‖γ h m s a-U a‖+‖γ h m s b-U b‖:=add_comm _ _
   linarith[qf a,qf b]
  obtain⟨pr,w3,z3⟩:=z8;let f:(F4 k->S3 k)->I:=fun V=>(k+3:I)*(volume (cC V t)).toReal;have qy:∀ m:F4 k,Tendsto (fun h:I=>(f (F h (m.1+1))-f (F h m.1))/h^2)
   (𝓝[>] 0)
   (𝓝 (η m*∑ j∈uE m,W U m j * (if j.1<m.1 then η j-(1/2:I)*η m*⟪U m,U j⟫ else -(1/2:I)*η m*⟪U m,U j⟫))):=fun m =>
   dSST z A n d q1 q2 η w3 z3 m
  have qb:Tendsto (fun h:I=>∑ m:F4 k,(f (F h (m.1+1))-f (F h m.1))/h^2)
   (𝓝[>] 0)
   (𝓝 (∑ m:F4 k,η m*∑ j∈uE m,W U m j * (if j.1<m.1 then η j-(1/2:I)*η m*⟪U m,U j⟫ else -(1/2:I)*η m*⟪U m,U j⟫))) :=
   tendsto_finsetSum _ fun m _=>qy m
  have pd:∀ h:I,∑ m:F4 k,(f (F h (m.1+1))-f (F h m.1))/h^2 =(f (F h (k+4))-f (F h 0))/h^2:=fun h=>by
   rw[<-Finset.sum_div];congr 1
   have:∀ N:ℕ,∑ m:Fin N,(f (F h (m.1+1))-f (F h m.1)) =f (F h N)-f (F h 0):=by
    intro N;induction N with
    | zero=>simp
    | succ N ih =>
     rw[Fin.sum_univ_castSucc];simp only[Fin.val_castSucc,Fin.val_last];rw[ih];ring
   exact this (k+4)
  have qz:∑ m:F4 k,η m*∑ j∈uE m,W U m j * (if j.1<m.1 then η j-(1/2:I)*η m*⟪U m,U j⟫ else -(1/2:I)*η m*⟪U m,U j⟫) =(1/2:I)*∑ m:F4 k,∑ j:F4 k,η m*W U m j*η j:=by
   have qr:∀ m:F4 k,η m*∑ j∈uE m,W U m j * (if j.1<m.1 then η j-(1/2:I)*η m*⟪U m,U j⟫ else -(1/2:I)*η m*⟪U m,U j⟫) =(∑ j∈uE m,if j.1<m.1 then η m*W U m j*η j else 0) +(1/2:I)*(η m*W U m m*η m):=by
    intro m;have q4:(1/2:I)*(η m*W U m m*η m) =η m*∑ j∈uE m,W U m j*(-(1/2:I)*η m*⟪U m,U j⟫):=(by rw[q0 U m];have:-(∑ l∈uE m,⟪U m,U l⟫*W U m l) =∑ l∈uE m,-(⟪U m,U l⟫*W U m l):=(by rw[sum_neg_distrib]);rw[this,mul_comm (η m),mul_assoc,sum_mul,mul_sum,mul_sum];exact sCg rfl fun j _=>by ring);rw[q4,mul_sum,mul_sum,<-sum_add_distrib];refine sCg rfl fun j _=>?_
    split_ifs <;> ring
   simp_rw[qr,sum_add_distrib]
   have X:2*∑ m:F4 k,∑ j∈uE m,(if j.1<m.1 then η m*W U m j*η j else 0) =∑ m:F4 k,∑ j∈uE m,η m*W U m j*η j:=by
    have h1:∀ m:F4 k,∑ j∈uE m,(if j.1<m.1 then η m*W U m j*η j else 0) =∑ j:F4 k,(if j.1<m.1 then η m*W U m j*η j else 0):=fun m=>(by rw[<-aSE _ _ (fMU m)];simp);simp_rw[h1]
    have pn:∑ m:F4 k,∑ j:F4 k,(if j.1<m.1 then η m*W U m j*η j else 0) =∑ m:F4 k,∑ j:F4 k,(if m.1<j.1 then η m*W U m j*η j else 0):=by
     rw[sum_comm];refine sCg rfl fun m _=>sCg rfl fun j _=>?_
     split_ifs;{rw[Z U j m];ring};{rfl}
    have p8:(∑ m:F4 k,∑ j:F4 k,(if j.1<m.1 then η m*W U m j*η j else 0)) +(∑ m:F4 k,∑ j:F4 k,(if m.1<j.1 then η m*W U m j*η j else 0)) =∑ m:F4 k,∑ j∈uE m,η m*W U m j*η j:=by
     rw[<-sum_add_distrib];refine sCg rfl fun m _=>?_
     rw[<-sum_add_distrib,<-aSE _ _ (fMU m)];simp only[lt_irrefl,↓reduceIte,aZ,zA];refine sCg rfl fun j hj=>?_
     have q8:j.1≠m.1:=fun h=>nME hj (Fin.ext h)
     rcases lt_or_gt_of_ne q8 with pe | pf;{rw[if_pos pe,if_neg (not_lt.mpr pe.le),aZ]};{rw[if_neg (not_lt.mpr pf.le),if_pos pf,zA]}
    linarith
   have Y:∑ m:F4 k,∑ j:F4 k,η m*W U m j*η j =(∑ m:F4 k,∑ j∈uE m,η m*W U m j*η j) +∑ m:F4 k,η m*W U m m*η m:=by
    rw[<-sum_add_distrib];refine sCg rfl fun m _=>?_
    rw[<-aSE _ _ (fMU m)];ring
   rw[<-mul_sum,Y,mul_add];linarith[X]
  have z9:∀ᶠ h:I in 𝓝[>] 0,0<=∑ m:F4 k,(f (F h (m.1+1))-f (F h m.1))/h^2:=by
   refine mem_of_superset self_mem_nhdsWithin fun h hh=>?_
   rw[mem_ofPred_eq,pd h];have pp:F h 0=U:=(by ext j;simp[F]);have q5:∀ j,‖F h (k+4) j‖=1:=fun j=>(by dsimp[F];rw[if_pos j.isLt];exact H h j);have qc:volume (ball (0:S3 k) 1)≠⊤ :=(mBLT (x:=(0:S3 k)) (r:=1)).ne;have qs:volume (cC (F h (k+4)) t)≠⊤ :=ntL qc (mMn fun x hx=>by simpa [mBl] using hx.1);have p1:f (F h 0)<=f (F h (k+4)):=(by rw[pp];dsimp[f];exact mML (toReal_mono qs (w _ q5)) (by positivity));exact div_nonneg (sNN p1) (sq_nonneg h)
  have z0:=ge_of_tendsto qb z9;rw[qz] at z0;linarith
lemma wConn {k:ℕ} {t:I} (w:0<t) (A:t<tP (k+3))
 (e:∀ (U:F4 k->S3 k),(∀ l,‖U l‖=1)->Injective U -> ∀ i j,i≠j->2*t^2-1<⟪U i,U j⟫ -> (∀ l,l≠i->l≠j->⟪U i,U l⟫+⟪U j,U l⟫<1+⟪U i,U j⟫)->0<W U t i j)
 {U:F4 k->S3 k} (n:∀ l,‖U l‖=1) (d:Injective U)
 (B:∀ i:F4 k,∑ j:F4 k,W U t i j•U j=0)
 (g:∃ i₀ j₀:F4 k,i₀≠j₀/\0<W U t i₀ j₀) :
 ∀ a b:F4 k,Relation.ReflTransGen (fun x y=>x≠y/\0<W U t x y) a b:=by
 let W:=fun (V:F4 k->S3 k)=>MO211376.W V t;have N:∀ V i j,W V i j=W V j i:=fun V i j=>W_symm V t i j;have H:∀ V i j,i≠j->0<=W V i j:=fun V i j qt=>(by dsimp[W];rw[W_eq_W_off V t qt];exact W_off_nonneg V t i j);have q4:∀ V i,W V i i=-(∑ l∈uE i,⟪V i,V l⟫*W V i l):=fun V i=>W_diag V t i;let qd:F4 k->F4 k->Prop:=fun x y=>x≠y/\0<W U x y;have K:∀ x y,qd x y->qd y x:=fun x y ⟨qh,hp⟩=>⟨qh.symm,N U x y ▸ hp⟩;let G:=Relation.ReflTransGen qd
 have M:∀ x y,G x y->G y x:=fun x y h=>by
  induction h with
  | refl=>exact Relation.ReflTransGen.refl
  | tail _ hstep ih=>exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single (K _ _ hstep)) ih
 obtain⟨i₀,j₀,Z,qa⟩:=g
 classical
 let J:Finset (F4 k):=Finset.univ.filter (fun x=>G i₀ x);have qe:i₀∈J:=mem_filter.mpr ⟨fMU _,Relation.ReflTransGen.refl⟩;have qf:j₀∈J:=mem_filter.mpr ⟨fMU _,Relation.ReflTransGen.single ⟨Z,qa⟩⟩
 have F:∀ x∈J,∀ y ∉ J,W U x y=0:=by
  intro x hx y hy;have qu:x≠y:=fun h=>hy (h ▸ hx);refine le_antisymm ?_ (H U x y qu)
  by_contra qn;push Not at qn;apply hy;exact mem_filter.mpr ⟨fMU _,Relation.ReflTransGen.tail (mem_filter.mp hx).2 ⟨qu,qn⟩⟩
 have q1:∀ x∈J,0<∑ y∈J,W U x y:=by
  intro x hx
  have qg:∃ y∈J,qd x y:=by
   by_cases qz:x=i₀;{subst qz;exact ⟨j₀,qf,Z,qa⟩}
   . have z2:G i₀ x:=(mem_filter.mp hx).2
     cases z2 with
     | refl=>exact absurd rfl qz
     | tail hrz hzx =>
      rename_i z
      exact ⟨z,mem_filter.mpr ⟨fMU _,hrz⟩,K z x hzx⟩
  obtain⟨qb,qk,q0,qm⟩:=qg
  have q5:∑ y∈J,W U x y=∑ y∈J.erase x,(1-⟪U x,U y⟫)*W U x y:=by
   rw[<-aSE _ _ hx,q4 U x]
   have q6:∑ l∈uE x,⟪U x,U l⟫*W U x l =∑ l∈J.erase x,⟪U x,U l⟫*W U x l:=by
    refine(sum_subset (Finset.erase_subset_erase x (subset_univ J)) ?_).symm
    intro l hl z1;have qr:l ∉ J:=fun hm=>z1 (mEr ⟨nME hl,hm⟩);rw[F x hx l qr,m0]
   rw[q6,<-sum_neg_distrib,<-sum_add_distrib];exact sCg rfl fun l _=>by ring
  rw[q5];have z3:∀ y∈J.erase x,0<=(1-⟪U x,U y⟫)*W U x y:=fun y hy=>(by have qh:x≠y:=(nME hy).symm;have qv:⟪U x,U y⟫<1:=(by have O:0<‖U x-U y‖^2:=sqP (nP (sub_ne_zero.mpr fun h=>qh (d h)));rw[nS2,n x,n y] at O;linarith);exact mNN (by linarith) (H U x y qh));have qv:⟪U x,U qb⟫<1:=(by have O:0<‖U x-U qb‖^2:=sqP (nP (sub_ne_zero.mpr fun h=>q0 (d h)));rw[nS2,n x,n qb] at O;linarith);exact lLL (mPs (by linarith) qm)
   (single_le_sum z3 (mEr ⟨q0.symm,qk⟩))
 have T:∑ x∈J,(∑ y∈J,W U x y)•U x=0:=by
  have qs:∑ x∈J,(∑ y∈J,W U x y)•U x=∑ y∈J,∑ x∈J,W U y x•U x:=(by simp_rw[Finset.sum_smul];rw[sum_comm];exact sCg rfl fun y _=>sCg rfl fun x _=>by rw[N U x y]);rw[qs];refine sum_eq_zero fun y hy=>?_
  have q7:=B y;rw[<-q7];refine sum_subset (subset_univ J) fun x _ hx=>?_
  rw[F y hy x hx,zero_smul]
 have Q:J=Finset.univ:=by
  by_contra q3;let Jc:Finset (F4 k):=Finset.univ \ J;have X:Jc.Nonempty:=(by by_contra Y;rw[Finset.not_nonempty_iff_eq_empty] at Y;apply q3;ext x;simp only[fMU,iff_true];by_contra hx;exact Finset.notMem_empty x (Y ▸ Finset.mem_sdiff.mpr ⟨fMU x,hx⟩));have q2:(J ×ˢ Jc).Nonempty:=⟨(i₀,X.choose),mem_product.mpr ⟨qe,X.choose_spec⟩⟩;obtain⟨⟨i,j⟩,qq,qc⟩:=(J ×ˢ Jc).exists_max_image (fun p=>⟪U p.1,U p.2⟫) q2;have qi:i∈J:=(mem_product.mp qq).1;have q8:j∈Jc:=(mem_product.mp qq).2;have S:j ∉ J:=(Finset.mem_sdiff.mp q8).2;have qt:i≠j:=fun h=>S (h ▸ qi)
  have z8:0<=⟪U i,U j⟫:=by
   by_contra qp;push Not at qp;have h0:⟪∑ x∈J,(∑ y∈J,W U x y)•U x,U j⟫=0:=(by rw[T,i0L]);rw[sum_inner] at h0
   have qw:∑ x∈J,⟪(∑ y∈J,W U x y)•U x,U j⟫<∑ _∈J,(0:I):=by
    refine Finset.sum_lt_sum_of_nonempty ⟨i,qi⟩ fun x hx=>?_
    rw[iSL];have z4:⟪U x,U j⟫<=⟪U i,U j⟫:=qc (x,j) (mem_product.mpr ⟨hx,q8⟩);exact mul_neg_of_pos_of_neg (q1 x hx) (lLe z4 qp)
   simp only[Finset.sum_const_zero] at qw;linarith
  have qx:2*t^2-1<⟪U i,U j⟫:=by have q9:t<(sqrt 2)⁻¹:=lt_trans A (tP_lt_inv_sqrt_two (by omega));have O:t^2<1/2:=(by have h1:=pow_lt_pow_left₀ q9 w.le tN0;rw[inv_pow,sq_sqrt (by norm_num)] at h1;linarith);linarith
  have qj:∀ l:F4 k,l≠i->l≠j->⟪U i,U l⟫+⟪U j,U l⟫<1+⟪U i,U j⟫:=by
   intro l z6 z7
   by_cases z0:l∈J
   . have h1:⟪U j,U l⟫<=⟪U i,U j⟫:=by
      rw[iComm];exact qc (l,j) (mem_product.mpr ⟨z0,q8⟩)
     have h2:⟪U i,U l⟫<1:=(by have O:0<‖U i-U l‖^2:=sqP (nP (sub_ne_zero.mpr fun h=>z6 (d h).symm));rw[nS2,n i,n l] at O;linarith);linarith
   . have qy:l∈Jc:=Finset.mem_sdiff.mpr ⟨fMU l,z0⟩;have h1:⟪U i,U l⟫<=⟪U i,U j⟫:=qc (i,l) (mem_product.mpr ⟨qi,qy⟩);have h2:⟪U j,U l⟫<1:=(by have O:0<‖U j-U l‖^2:=sqP (nP (sub_ne_zero.mpr fun h=>z7 (d h).symm));rw[nS2,n j,n l] at O;linarith);linarith
  have z5:=e U n d i j qt qx qj;have z9:=F i qi j S;linarith
 intro a b;have ha:G i₀ a:=(mem_filter.mp (Q ▸ fMU a)).2;have hb:G i₀ b:=(mem_filter.mp (Q ▸ fMU b)).2;exact Relation.ReflTransGen.trans (M i₀ a ha) hb
def pI {k:ℕ} (s0 κ:I) (z:S2 k):S2 k :=(sf (k+1)).symm ((1/z 0-s0)/κ,(z 0)⁻¹•(sf (k+1) z).2)
def pF {k:ℕ} (s0 κ:I) (y:S2 k):S2 k :=(sf (k+1)).symm (1/(s0+κ*y 0),(s0+κ*y 0)⁻¹•(sf (k+1) y).2)
lemma pI0 {k:ℕ} (s0 κ:I) (z:S2 k) :
 pI s0 κ z 0=(1/z 0-s0)/κ :=
 sf0 _ _
lemma pIS {k:ℕ} (s0 κ:I) (z:S2 k) (m:Fin (k+1)) :
 pI s0 κ z m.succ=(z 0)⁻¹*z m.succ:=by
 rw[pI,sfS,PiLp.smul_apply,sEM,sf2]
lemma s_of_projInv {k:ℕ} {s0 κ:I} (d:κ≠0) {z:S2 k} (e:z 0≠0) :
 s0+κ*pI s0 κ z 0=(z 0)⁻¹:=by
 rw[pI0];field_simp[d,e];ring
lemma pFpI {k:ℕ} {s0 κ:I} (d:κ≠0) {z:S2 k} (e:z 0≠0) :
 pF s0 κ (pI s0 κ z)=z:=by
 ext m;refine Fin.cases ?_ ?_ m;{rw[pF,sf0,s_of_projInv d e,one_div,inv_inv]};{intro r;rw[pF,sfS,PiLp.smul_apply,sEM,sf2,pIS,s_of_projInv d e,inv_inv,<-mul_assoc,mIC e,oM]}
lemma pIInj {k:ℕ} {s0 κ:I} (hκ:κ≠0) :
 Set.InjOn (pI s0 κ) {z:S2 k | 0<z 0}:=fun z₁ hz₁ z₂ hz₂ h=>by
 have h1:=cA (pF s0 κ) h
 rwa[pFpI hκ hz₁.ne',pFpI hκ hz₂.ne'] at h1
def pIFD {k:ℕ} (κ:I) (z:S2 k):S2 k →L[I] S2 k :=LinearMap.toContinuousLinearMap
 { toFun:=fun h=>(sf (k+1)).symm
    (-κ⁻¹*(z 0^2)⁻¹*h 0,(-(z 0^2)⁻¹*h 0)•(sf (k+1) z).2+(z 0)⁻¹•(sf (k+1) h).2)
   map_add':=fun h₁ h₂=>by ext m;refine Fin.cases ?_ ?_ m;{simp only[sf0,PiLp.add_apply];ring};{intro r;simp only[sfS,PiLp.add_apply,PiLp.smul_apply,sEM,sf2];ring}
   map_smul':=fun r h=>by
    ext m;refine Fin.cases ?_ ?_ m;{simp only[sf0,PiLp.smul_apply,sEM,RingHom.id_apply];ring}
    . intro j;simp only[sfS,PiLp.add_apply,PiLp.smul_apply,sEM,sf2,RingHom.id_apply];ring }
lemma pIFDeriv {k:ℕ} {s0 κ:I} (_hκ:κ≠0) {z:S2 k} (d:z 0≠0) :
 HasFDerivAt (pI s0 κ) (pIFD κ z) z:=by
 have e:∀ m:Fin (k+2),HasFDerivAt (fun w:S2 k=>pI s0 κ w m)
  ((proj m).comp (pIFD κ z)) z:=by
  intro m;refine Fin.cases ?_ ?_ m
  . have F:(fun w:S2 k=>pI s0 κ w 0) = fun w=>((proj (𝕜:=I) (0:Fin (k+2)) w)⁻¹-s0)*κ⁻¹:=by
     ext w;rw[pI0,one_div,div_eq_mul_inv];rfl
    rw[F];have G:HasFDerivAt (proj (𝕜:=I) (0:Fin (k+2)))
     (proj (𝕜:=I) (0:Fin (k+2))) z :=
     (proj (𝕜:=I) (0:Fin (k+2))).hasFDerivAt
    have l:=(((hasDerivAt_inv d).comp_hasFDerivAt z G).sub_const s0).mul_const κ⁻¹;refine l.congr_fderiv ?_
    ext h;simp only[ContinuousLinearMap.comp_apply,PiLp.proj_apply,FunLike.coe_smul,Pi.smul_apply,sEM,pIFD,LinearMap.coe_toContinuousLinearMap',LinearMap.coe_mk,AddHom.coe_mk,sf0];ring
  . intro r;have H:(fun w:S2 k=>pI s0 κ w r.succ) = fun w=>(proj (𝕜:=I) (0:Fin (k+2)) w)⁻¹ * proj (𝕜:=I) r.succ w:=(by ext w;exact pIS s0 κ w r);rw[H];have G:HasFDerivAt (proj (𝕜:=I) (0:Fin (k+2)))
     (proj (𝕜:=I) (0:Fin (k+2))) z :=
     (proj (𝕜:=I) (0:Fin (k+2))).hasFDerivAt
    have J:HasFDerivAt (proj (𝕜:=I) r.succ)
     (proj (𝕜:=I) r.succ) z :=
     (proj (𝕜:=I) r.succ).hasFDerivAt
    have n:=((hasDerivAt_inv d).comp_hasFDerivAt z G).mul J;refine n.congr_fderiv ?_
    ext h;simp only[ContinuousLinearMap.comp_apply,PiLp.proj_apply,add_apply,FunLike.coe_smul,Pi.smul_apply,sEM,pIFD,LinearMap.coe_toContinuousLinearMap',LinearMap.coe_mk,AddHom.coe_mk,sfS,PiLp.add_apply,PiLp.smul_apply,sf2,comp_apply];ring
 have hpi:=hasFDerivAt_pi.mpr e;let g:(Fin (k+2)->I) ≃L[I] S2 k:=(PiLp.continuousLinearEquiv 2 I (fun _:Fin (k+2)=>I)).symm;have j:=g.hasFDerivAt.comp z hpi;have A:(g ∘ fun w m=>pI s0 κ w m)=pI s0 κ:=(by ext w m;rfl);have B:g.toContinuousLinearMap.comp (ContinuousLinearMap.pi fun m=>(proj m).comp (pIFD κ z)) =pIFD κ z:=(by ext h m;rfl);rwa[A,B] at j
lemma pIDet {k:ℕ} {κ:I} (d:0<κ) {z:S2 k} (e:0<z 0) :
 |(pIFD κ z).det|=κ⁻¹*((z 0)^(k+3))⁻¹:=by
 let b:=basisFun (Fin (k+2)) I;rw[ContinuousLinearMap.det,<-det_toMatrix b.toBasis]
 let M:Matrix (Fin (k+2)) (Fin (k+2)) I :=
  toMatrix b.toBasis b.toBasis (pIFD κ z).toLinearMap
 have g:∀ i j:Fin (k+2),M i j=pIFD κ z (single j 1) i:=fun i j=>by dsimp[M];rw[toMatrix_apply,OrthonormalBasis.coe_toBasis_repr_apply,EuclideanSpace.basisFun_repr];have G:b.toBasis j=single j (1:I):=(by ext m;simp[b,basisFun_apply,PiLp.single_apply,eq_comm]);rw[G];rfl
 have w:M.IsLowerTriangular:=by
  intro i j F;have A:i<j:=F;rw[g i j];have h:j≠0:=by intro h0;subst h0;exact not_lt_zero A
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨r,rfl⟩;{simp only[pIFD,LinearMap.coe_toContinuousLinearMap',LinearMap.coe_mk,AddHom.coe_mk,sf0,PiLp.single_apply,if_neg h.symm,m0]};{simp only[pIFD,LinearMap.coe_toContinuousLinearMap',LinearMap.coe_mk,AddHom.coe_mk,sfS,PiLp.add_apply,PiLp.smul_apply,sEM,sf2,PiLp.single_apply,if_neg h.symm,m0,zM0,zA];have B:r.succ≠j:=ne_of_lt A;rw[if_neg B,m0]}
 rw[Matrix.det_of_isLowerTriangular M w,Fin.prod_univ_succ];have n:M 0 0=-κ⁻¹*(z 0^2)⁻¹:=(by rw[g 0 0];simp only[pIFD,LinearMap.coe_toContinuousLinearMap',LinearMap.coe_mk,AddHom.coe_mk,sf0,PiLp.single_apply,↓reduceIte,m1]);have l:∀ r:Fin (k+1),M r.succ r.succ=(z 0)⁻¹:=fun r=>(by rw[g r.succ r.succ];simp only[pIFD,LinearMap.coe_toContinuousLinearMap',LinearMap.coe_mk,AddHom.coe_mk,sfS,PiLp.add_apply,PiLp.smul_apply,sEM,sf2,PiLp.single_apply,if_neg (Fin.succ_ne_zero r).symm,↓reduceIte,m0,zM0,zA,m1]);rw[n,prod_congr rfl fun r _=>l r,Finset.prod_const,card_univ,card_fin];rw[abM,abM,abs_neg,aOP (iP d),aOP (iP (sqP e)),aOP (pow_pos (iP e) (k+1)),inv_pow,mul_assoc,<-mul_inv,<-pow_add];have:2+(k+1)=k+3:=(by omega);rw[this]
lemma pILint {k:ℕ} {s0 κ:I} (g:0<κ)
 {S:Set (S2 k)} (e:MS S) (d:∀ z∈S,0<z 0) :
 ∫⁻ y in pI s0 κ '' S,ofReal (s0+κ*y 0)⁻¹ =∫⁻ z in S,ofReal (κ⁻¹*((z 0)^(k+2))⁻¹):=by
 have j:=MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume e
  (fun z l=>(pIFDeriv (s0:=s0) g.ne' (d z l).ne').hasFDerivWithinAt)
  ((pIInj (s0:=s0) g.ne').mono fun z l=>d z l)
  (fun y=>ofReal (s0+κ*y 0)⁻¹)
 rw[j];refine setLIntegral_congr_fun e fun z l=>?_
 have h:0<z 0:=d z l;rw[pIDet g h,s_of_projInv g.ne' h.ne',inv_inv,<- ofReal_mul (by positivity)];congr 1;rw[show k+3=(k+2)+1 by omega,pow_succ];field_simp[g.ne',h.ne',(pow_pos h (k+2)).ne']
lemma wwS1D {k N:ℕ} {R L s0 κ:I} (z:0<R) (A:0<L)
 (e:S2 k) (B:‖e‖=1) (h α:I)
 (w:Fin N->S2 k) (b β:Fin N->I)
 (Q:S2 k ≃ₗᵢ[I] S2 k) (F:Q (single 0 1)=e)
 (d:volume {y:S1 k | ‖h•e+Q (eT (k+1) y)‖=R}=0)
 (g:volume {y:S1 k | s0+κ*(h•e+Q (eT (k+1) y)) 0=L⁻¹}=0)
 (j:∀ l:Fin N,volume {y:S1 k | ⟪w l,h•e+Q (eT (k+1) y)⟫=b l}=0) :
 let s:S2 k->I:=fun y=>s0+κ*y 0
 let A1:I->Set (S2 k):=fun n =>
  {y | ‖y‖<=R/\L⁻¹<=s y/\⟪e,y⟫<=h+n*α*s y /\ ∀ l:Fin N,⟪w l,y⟫<=b l+n*β l*s y}
 let A0:I->Set (S2 k):=fun n =>
  {y | ‖y‖<=R/\L⁻¹<=s y/\⟪e,y⟫<=h /\ ∀ l:Fin N,⟪w l,y⟫<=b l+n*β l*s y}
 let Slice:Set (S1 k) :=
  {y | ‖h•e+Q (eT (k+1) y)‖<R /\ L⁻¹<s (h•e+Q (eT (k+1) y)) /\ ∀ l:Fin N,⟪w l,h•e+Q (eT (k+1) y)⟫<=b l}
 HasDerivWithinAt (fun n:I =>
  (∫⁻ y in A1 n,ofReal (s y)⁻¹).toReal -
  (∫⁻ y in A0 n,ofReal (s y)⁻¹).toReal)
  (α*(volume Slice).toReal) (Ici 0) 0:=by
 intro s A1 A0 Slice;have O:=(gwS1D (s0:=s0) (κ:=κ) z A e 0 B h α w b β Q F d g j).hasDerivWithinAt (s:=Ici 0)
 have G:∀ (P:S2 k->Prop),∫⁻ y in {y | ‖y‖<=R/\P y},ofReal (s y)⁻¹ =∫⁻ y in {y | ‖y‖<R/\P y},ofReal (s y)⁻¹:=fun P=>by
  refine setLIntegral_congr ?_
  rw[ae_eq_set];refine⟨mMN (fun y H=>?_) (vSph0 R),mMN (fun y H=>by exact(H.2 ⟨H.1.1.le,H.1.2⟩).elim) measure_empty⟩
  have K:‖y‖<=R:=H.1.1;have J:¬ ‖y‖<R:=fun M=>H.2 ⟨M,H.1.2⟩;exact le_antisymm K (not_lt.mp J)
 refine O.congr (fun n _=>?_) ?_
 . dsimp only[A1,A0];simp only[smul_zero,sZ];rw[G,G]
 . dsimp only[A1,A0];simp only[smul_zero,sZ];rw[G,G]
lemma tnESC {k:ℕ} {t:I} (_ht0:0<t)
 {U:F4 k->S3 k} (S:∀ l,‖U l‖=1)
 {i j m:F4 k} (Q:i≠j) (T:m≠i) (N:m≠j)
 (J : |⟪U i,U j⟫| < 1) (F : |⟪U i,U m⟫| < 1)
 {h n:S3 k}
 (O:‖h‖<1) (G:⟪U i,h⟫=t) (H:⟪U m,h⟫=t)
 (w:∀ l:F4 k,l≠i->l≠m->⟪U l,h⟫<t)
 (z:1<‖n‖) (K:⟪U i,n⟫=t) (M:⟪U m,n⟫=t)
 (A:∀ l:F4 k,⟪U l,n⟫<=t)
 (B:∀ (e:I),0<e->e<1->∀ x:S3 k,⟪U i,x⟫=t->⟪U j,x⟫<t->‖x‖=1 -> (∀ l∈(uE i).erase j,0<=(t-⟪U l,x⟫)+e*((⟪U i,U l⟫-⟪U j,U l⟫)/(1-⟪U i,U j⟫))*(t-⟪U j,x⟫)) -> (∀ l∈(uE i).erase j,0<=t-⟪U l,x⟫) /\ (∀ l∈(uE i).erase j,0<=(t-⟪U l,x⟫)+((⟪U i,U l⟫-⟪U j,U l⟫)/(1-⟪U i,U j⟫))*(t-⟪U j,x⟫))) :
 ⟪U i,U m⟫=⟪U j,U m⟫:=by
 have h1mc:0<1-⟪U i,U j⟫:=(by linarith[(aLM J).2]);have qx:0<1-⟪U i,U m⟫^2:=(by have:=aLM F;nlinarith);let δ:F4 k->I:=fun l=>(⟪U i,U l⟫-⟪U j,U l⟫)/(1-⟪U i,U j⟫);let s:S3 k->I:=fun x=>t-⟪U j,x⟫;let d:F4 k->S3 k->I:=fun l x=>t-⟪U l,x⟫
 have qd:∃ X:S3 k,1<‖X‖/\⟪U i,X⟫=t/\⟪U m,X⟫=t /\ ∀ l:F4 k,l≠i->l≠m->⟪U l,X⟫<t:=by
  have z9:Ct fun η:I=>‖(1-η)•n+η•h‖:=(by fun_prop);have h0:1<‖(1-(0:I))•n+(0:I)•h‖:=(by simpa using z);have w6:∀ᶠ η:I in 𝓝[>] 0,0<η:=self_mem_nhdsWithin
  have qq:∀ᶠ η:I in 𝓝[>] 0,η<1:=nWL (gt_mem_nhds zLt1);have qr:∀ᶠ η:I in 𝓝[>] 0,1<‖(1-η)•n+η•h‖ :=nWL (z9.continuousAt.eventually (lt_mem_nhds h0));have p6:∀ᶠ η:I in 𝓝[>] 0,0<η/\η<1/\1<‖(1-η)•n+η•h‖ :=w6.and (qq.and qr);obtain⟨η,pd,pe,w4⟩:=p6.exists;refine⟨(1-η)•n+η•h,w4,?_,?_,fun l qz qe=>?_⟩;{rw[iAR,iSR,iSR,K,G];ring};{rw[iAR,iSR,iSR,M,H];ring};{rw[iAR,iSR,iSR];have h1:=A l;have h2:=w l qz qe;nlinarith}
 obtain⟨X,qw,qg,qh,q0⟩:=qd
 let g:I->S3 k:=fun e =>
  -(U m-⟪U i,U m⟫•U i)-(e*δ m)•(U j-⟪U i,U j⟫•U i)
 have q9:∀ e,⟪U i,g e⟫=0:=fun e=>(by dsimp[g];simp only[iSuR,inner_neg_right,inner_smul_right,iSelf,S i];ring);have q7:‖g 0‖^2=1-⟪U i,U m⟫^2:=(by dsimp[g];simp only[zM0,zero_smul,sZ,norm_neg];rw[nS2,S m,nSmul,S i,m1,sqA,iSR,iComm (U i) (U m)];ring);have qa:0<‖g 0‖^2:=by rw[q7];exact qx
 let proj:I->S3 k->S3 k:=fun e y =>
  y-((d m y+e*δ m*s y)/‖g e‖^2)•g e
 have qb:∀ e y,⟪U i,y⟫=t->⟪U i,proj e y⟫=t:=fun e y hy=>by dsimp[proj];rw[iSuR,iSR,q9 e,m0,sZ,hy]
 have q3:∀ e y,0<‖g e‖^2->d m (proj e y)+e*δ m*s (proj e y)=0:=fun e y q8=>by
  have qk:⟪U m,g e⟫+e*δ m*⟪U j,g e⟫=-(‖g e‖^2):=by
   have h1:g e=-(U m+(e*δ m)•U j)+(⟪U i,U m⟫+e*δ m*⟪U i,U j⟫)•U i:=by dsimp[g];module
   have h2:⟪g e,g e⟫=⟪-(U m+(e*δ m)•U j),g e⟫ :=
    calc ⟪g e,g e⟫=⟪-(U m+(e*δ m)•U j)+(⟪U i,U m⟫+e*δ m*⟪U i,U j⟫)•U i,g e⟫:=by rw[<-h1]
      _ = ⟪-(U m+(e*δ m)•U j),g e⟫+(⟪U i,U m⟫+e*δ m*⟪U i,U j⟫)*⟪U i,g e⟫:=by rw[iAL,iSL]
      _ = ⟪-(U m+(e*δ m)•U j),g e⟫:=by rw[q9 e,m0,aZ]
   rw[iSelf] at h2;rw[h2,inner_neg_left,iAL,iSL];ring
  dsimp[proj,d,s];rw[iSuR,iSuR,iSR,iSR];have q4:t-(⟪U m,y⟫-(t-⟪U m,y⟫+e*δ m*(t-⟪U j,y⟫))/‖g e‖^2*⟪U m,g e⟫) +e*δ m*(t-(⟪U j,y⟫-(t-⟪U m,y⟫+e*δ m*(t-⟪U j,y⟫))/‖g e‖^2*⟪U j,g e⟫)) =(t-⟪U m,y⟫+e*δ m*(t-⟪U j,y⟫)) * (1+(⟪U m,g e⟫+e*δ m*⟪U j,g e⟫)/‖g e‖^2):=(by ring);rw[q4,qk,neg_div,div_self q8.ne',add_neg_cancel,m0]
 have q5:Ct g:=by dsimp[g];fun_prop
 have Y:∀ y:S3 k,ContinuousAt (fun e:I=>proj e y) 0:=fun y=>by
  have h1:ContinuousAt (fun e:I=>(d m y+e*δ m*s y)/‖g e‖^2) 0 :=(by fun_prop:Ct fun e:I=>d m y+e*δ m*s y).continuousAt.div
   (q5.norm.pow 2).continuousAt qa.ne'
  exact continuousAt_const.sub (h1.smul q5.continuousAt)
 have q1:proj 0 h=h:=(by dsimp[proj,d];rw[H];simp);have Z:proj 0 X=X:=by dsimp[proj,d];rw[qh];simp
 have qy:∃ e:I,0<e/\e<1/\0<‖g e‖^2 /\ ‖proj e h‖<1/\1<‖proj e X‖ /\ 0<s (proj e h)/\0<s (proj e X) /\ (∀ l∈(uE i).erase j,l≠m -> 0<d l (proj e h)+e*δ l*s (proj e h) /\ 0<d l (proj e X)+e*δ l*s (proj e X)):=by
  have qq:∀ᶠ e:I in 𝓝[>] 0,0<e:=self_mem_nhdsWithin
  have qr:∀ᶠ e:I in 𝓝[>] 0,e<1:=nWL (gt_mem_nhds zLt1);have w7:∀ᶠ e:I in 𝓝[>] 0,0<‖g e‖^2 :=nWL ((q5.norm.pow 2).continuousAt.eventually (lt_mem_nhds qa));have w8:∀ᶠ e:I in 𝓝[>] 0,‖proj e h‖<1 :=nWL ((Y h).norm.eventually (gt_mem_nhds (by dsimp only;rwa[q1])));have w9:∀ᶠ e:I in 𝓝[>] 0,1<‖proj e X‖ :=nWL ((Y X).norm.eventually (lt_mem_nhds (by dsimp only;rwa[Z])));have q2:Ct s:=ctC.sub (ctC.inner ctI);have p0:∀ᶠ e:I in 𝓝[>] 0,0<s (proj e h) :=nWL ((q2.continuousAt.comp (Y h)).eventually (lt_mem_nhds (by dsimp only[comp_apply];rw[q1];exact sP (w j Q.symm N.symm))));have p1:∀ᶠ e:I in 𝓝[>] 0,0<s (proj e X) :=nWL ((q2.continuousAt.comp (Y X)).eventually (lt_mem_nhds (by dsimp only[comp_apply];rw[Z];exact sP (q0 j Q.symm N.symm))))
  have p2:∀ᶠ e:I in 𝓝[>] 0,∀ l∈(uE i).erase j,l≠m -> 0<d l (proj e h)+e*δ l*s (proj e h) /\ 0<d l (proj e X)+e*δ l*s (proj e X):=by
   refine eventually_all.mpr fun l=>?_
   by_cases hl:l∈(uE i).erase j/\l≠m
   . have qz:l≠i:=nME (mem_of_mem_erase hl.1);have qe:l≠m:=hl.2;have qc:Ct (d l):=ctC.sub (ctC.inner ctI);have z0:ContinuousAt (fun e:I=>d l (proj e h)+e*δ l*s (proj e h)) 0 :=(qc.continuousAt.comp (Y h)).add
      ((continuousAt_id.mul continuousAt_const).mul (q2.continuousAt.comp (Y h)))
     have z1:ContinuousAt (fun e:I=>d l (proj e X)+e*δ l*s (proj e X)) 0 :=(qc.continuousAt.comp (Y X)).add
      ((continuousAt_id.mul continuousAt_const).mul (q2.continuousAt.comp (Y X)))
     have w1:0<d l (proj 0 h)+0*δ l*s (proj 0 h):=(by rw[q1,zM0,zM0,aZ];exact sP (w l qz qe));have w2:0<d l (proj 0 X)+0*δ l*s (proj 0 X):=(by rw[Z,zM0,zM0,aZ];exact sP (q0 l qz qe));have ha:∀ᶠ e:I in 𝓝[>] 0,0<d l (proj e h)+e*δ l*s (proj e h) :=nWL (z0.eventually (lt_mem_nhds w1));have hb:∀ᶠ e:I in 𝓝[>] 0,0<d l (proj e X)+e*δ l*s (proj e X) :=nWL (z1.eventually (lt_mem_nhds w2));exact(ha.and hb).mono fun e pc _ _=>pc
   . exact evF fun _ h1 h2=>absurd ⟨h1,h2⟩ hl
  exact(qq.and (qr.and (w7.and (w8.and (w9.and (p0.and (p1.and p2))))))).exists
 obtain⟨e,qu,z8,q8,qn,qp,w5,p7,p5⟩:=qy;let q6:I->S3 k:=fun u=>(1-u)•proj e h+u•proj e X;have qf:ContinuousOn (fun u:I=>‖q6 u‖) (Icc 0 1):=(by dsimp[q6];fun_prop);have z2:(1:I)∈Icc (‖q6 0‖) (‖q6 1‖):=(by dsimp[q6];simp only[sZ,one_smul,zero_smul,aZ,sS,zA];exact ⟨qn.le,qp.le⟩);obtain⟨u,⟨p8,pg⟩,qv⟩:=intermediate_value_Icc zL1 qf z2;let x:=q6 u;have p3:⟪U i,x⟫=t:=(by dsimp[x,q6];rw[iAR,iSR,iSR,qb e h G,qb e X qg];ring);have z5:0<s x:=(by dsimp[x,q6,s];rw[iAR,iSR,iSR];have q4:t-((1-u)*⟪U j,proj e h⟫+u*⟪U j,proj e X⟫) =(1-u)*s (proj e h)+u*s (proj e X):=(by dsimp[s];ring);rw[q4];rcases eq_or_lt_of_le p8 with rfl | pf;{simp[w5]};{nlinarith});have z6:d m x+e*δ m*s x=0:=by have q4:d m x+e*δ m*s x =(1-u)*(d m (proj e h)+e*δ m*s (proj e h)) +u*(d m (proj e X)+e*δ m*s (proj e X)):=(by dsimp[x,q6,d,s];simp only[iAR,inner_smul_right];ring);rw[q4,q3 e h q8,q3 e X q8];ring
 have qm:∀ l∈(uE i).erase j,0<=d l x+e*δ l*s x:=fun l hl=>by
  by_cases qe:l=m;{subst qe;exact z6.ge}
  . have q4:d l x+e*δ l*s x =(1-u)*(d l (proj e h)+e*δ l*s (proj e h)) +u*(d l (proj e X)+e*δ l*s (proj e X)):=by
     dsimp[x,q6,d,s];simp only[iAR,inner_smul_right];ring
    rw[q4];obtain⟨h1,h2⟩:=p5 l hl qe;nlinarith
 obtain⟨p9,pa⟩:=B e qu z8 x p3 (sub_pos.mp z5) qv qm;have qi:m∈(uE i).erase j :=mEr ⟨N,mEr ⟨T,fMU m⟩⟩;have z3:0<=d m x:=p9 m qi;have qs:0<=d m x+δ m*s x:=pa m qi;have qj:(1-e)*d m x+e*(d m x+δ m*s x)=0:=(by linarith only[z6]);have z7:d m x=0:=(by nlinarith only[qj,z3,qs,qu,z8]);have z4:d m x+δ m*s x=0:=(by nlinarith only[qj,z7,qu]);have qt:δ m=0:=(by have p4:δ m*s x=0:=(by linarith only[z7,z4]);exact(mul_eq_zero.mp p4).resolve_right z5.ne');dsimp[δ] at qt;have w3:⟪U i,U m⟫-⟪U j,U m⟫=0:=(div_eq_zero_iff.mp qt).resolve_right h1mc.ne';exact sub_eq_zero.mp w3
lemma hdTT
 {f:I->I} (B:f 0=0)
 (l:I->I->I) (D:I->I) (e C g:I) (_hC:0<=C) (w:0<g)
 (j:∀ L:I,g<L->HasDerivWithinAt (l L) (D L) (Ici 0) 0)
 (A:∀ L:I,g<L->l L 0=0)
 (n:Tendsto D atTop (𝓝 e))
 (z:∀ (d L:I),0<=d->g<L -> |f d-l L d|<=C*(d/L)) :
 HasDerivWithinAt f e (Ici 0) 0:=by
 rw[hasDerivWithinAt_iff_tendsto_slope];have G:𝓝[Ici (0:I) \ {0}] 0=𝓝[>] 0:=(by congr 1;ext x;simp only[Set.mem_sdiff,mem_Ici,mem_singleton_iff,mem_Ioi];constructor;{rintro⟨X,Y⟩;exact lLN X (Ne.symm Y)};{intro h;exact ⟨h.le,h.ne'⟩});rw[G,Metric.tendsto_nhds];intro ε Z;have Q:∀ᶠ L:I in atTop,|D L-e| < ε/3 :=(Metric.tendsto_nhds.mp n (ε/3) (by positivity)).mono fun L hL=>(by simpa [dist_eq] using hL);have S:∀ᶠ L:I in atTop,max g (3*C/ε+1)<L:=Ioi_mem_atTop _;obtain⟨L,q2,O⟩:=(Q.and S).exists;have F:g<L:=lLe (le_max_left _ _) O;have M:0<L:=lt_trans w F;have q1:C/L<ε/3:=(by have X:3*C/ε<L:=lLL (by linarith) (lTr (le_max_right _ _) O.le);rw[div_lt_iff₀ M];have Y:=(div_lt_iff₀ Z).mp X;linarith);have H:=hasDerivWithinAt_iff_tendsto_slope.mp (j L F);rw[G,Metric.tendsto_nhds] at H;have J:∀ᶠ d:I in 𝓝[>] 0,0<d:=self_mem_nhdsWithin
 filter_upwards [J,H (ε/3) (by positivity)] with d K U;rw[dist_eq,slope_def_field,sZ,B,sZ];rw[dist_eq,slope_def_field,sZ,A L F,sZ] at U;have T : |(f d-l L d)/d|<=C/L:=(by rw[abs_div,aOP K,div_le_iff₀ K];have X:=z d L K.le F;have Y:C*(d/L)=C/L*d:=(by ring);linarith);have N:f d/d-e=(f d-l L d)/d+(l L d/d-D L)+(D L-e):=(by ring);rw[N];have q0 : |((f d-l L d)/d+(l L d/d-D L))+(D L-e)| <=|(f d-l L d)/d| + |l L d/d-D L| + |D L-e| :=lTr (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl);linarith
lemma uwFS {k:ℕ}
 {U:F4 k->S3 k} (g:∀ l,‖U l‖=1)
 (W:F4 k->F4 k->I)
 (d:∀ i:F4 k,∑ l:F4 k,W i l•U l=0)
 {i j:F4 k} (e:i≠j) (h1mc:1-⟪U i,U j⟫≠0) :
 ∑ l∈(uE i).erase j,((⟪U i,U l⟫-⟪U j,U l⟫)/(1-⟪U i,U j⟫))*W i l=W i j-W i i:=by
 have B:⟪U i-U j,∑ l:F4 k,W i l•U l⟫=0:=(by rw[d i,inner_zero_right]);rw[inner_sum,<-aSE _ _ (fMU i),<- aSE _ _ (mEr ⟨e.symm,fMU j⟩)] at B;have h:⟪U i-U j,W i i•U i⟫=(1-⟪U i,U j⟫)*W i i:=(by rw[iSR,iSuL,iSelf,g i,oP,iComm (U i) (U j)];ring);have n:⟪U i-U j,W i j•U j⟫=-(1-⟪U i,U j⟫)*W i j:=by rw[iSR,iSuL,iSelf,g j,oP];ring
 have w:∑ l∈(uE i).erase j,⟪U i-U j,W i l•U l⟫ =(1-⟪U i,U j⟫)*∑ l∈(uE i).erase j,((⟪U i,U l⟫-⟪U j,U l⟫)/(1-⟪U i,U j⟫))*W i l:=by
  rw[mul_sum];refine sCg rfl fun l _=>?_
  rw[iSR,iSuL];field_simp[h1mc]
 rw[h,n,w] at B;have z:(1-⟪U i,U j⟫)*((∑ l∈(uE i).erase j,((⟪U i,U l⟫-⟪U j,U l⟫)/(1-⟪U i,U j⟫))*W i l)-(W i j-W i i))=0:=(by linarith);have A:=(mul_eq_zero.mp z).resolve_left h1mc;linarith
lemma hd1Rev {f:I->I} {d:I}
 (g:HasDerivWithinAt (fun e:I=>f (1-e)-f 1) d (Ici 0) 0) :
 HasDerivWithinAt f (-d) (Iic 1) 1:=by
 have w:HasDerivWithinAt (fun e:I=>1-e) (-1) (Iic 1) 1:=by
  rw[hasDerivWithinAt_iff_tendsto_slope]
  have B:∀ᶠ e:I in 𝓝[Iic (1:I) \ {1}] 1,slope (fun e:I=>1-e) 1 e=-1:=by
   refine eventually_of_mem self_mem_nhdsWithin fun e n=>?_
   have F:e-1≠0:=sub_ne_zero.mpr n.2;rw[slope_def_field];field_simp[F];ring
  exact tCN.congr' (B.mono fun _ h=>h.symm)
 have j:Set.MapsTo (fun e:I=>1-e) (Iic 1) (Ici 0):=fun e n=>by simp only[mem_Iic] at n;simp only[mem_Ici];linarith
 have l:=(show HasDerivWithinAt (fun e:I=>f (1-e)-f 1) d (Ici 0) (1-1) by
  simpa using g).comp 1 w j
 have z:=l.fun_add (hasDerivWithinAt_const (1:I) (Iic 1) (f 1));have G:(fun e:I=>((fun e=>f (1-e)-f 1) ∘ fun e=>1-e) e+f 1)=f :=funext fun e=>(by simp only[comp_apply,sub_sub_cancel,sub_add_cancel]);have A:d*-1+0=-d:=(by ring);simpa only[G,A] using z
structure Chart (k:ℕ) where
 t:I
 ht0:0<t
 ht1:t<1
 U:F4 k->S3 k
 hU:∀ l,‖U l‖=1
 hUinj:Injective U
 i:F4 k
 j:F4 k
 hij:i≠j
 hc_abs : |⟪U i,U j⟫| < 1
 ir:S1 k →ₗᵢ[I] S3 k
 hι_i:∀ y,⟪U i,ir y⟫=0
 hι_j:∀ y,⟪U j,ir y⟫=0
namespace Chart
variable {k:ℕ} (P:Chart k)
def c:I:=⟪P.U P.i,P.U P.j⟫
lemma h1mc2:0<1-P.c^2:=by have:=aLM P.hc_abs;change -1<P.c/\P.c<1 at this;nlinarith
lemma h1pc:0<1+P.c:=by have:=aLM P.hc_abs;change -1<P.c/\P.c<1 at this;linarith
lemma h1mc:0<1-P.c:=by have:=aLM P.hc_abs;change -1<P.c/\P.c<1 at this;linarith
def κ:I:=sqrt (1-P.c^2)
lemma hκP:0<P.κ:=sqrt_pos.mpr P.h1mc2
lemma hκ2:P.κ^2=1-P.c^2:=sq_sqrt P.h1mc2.le
def s0:I:=P.t*(1-P.c)
lemma hs0P:0<P.s0:=mPs P.ht0 P.h1mc
def w0:S3 k:=P.κ⁻¹•(P.c•P.U P.i-P.U P.j)
lemma hw0N:‖P.w0‖=1:=by have e:‖P.c•P.U P.i-P.U P.j‖^2=1-P.c^2:=(by rw[nS2,nSmul,P.hU P.i,P.hU P.j,m1,sqA,iSL];change P.c^2-2*(P.c*P.c)+1^2=1-P.c^2;ring);have d:‖P.c•P.U P.i-P.U P.j‖=P.κ:=(by rw[<-sqrt_sq (nNN _),e];rfl);rw[w0,nSmul,aOP (iP P.hκP),d,iMC P.hκP.ne']
lemma hUiw0:⟪P.U P.i,P.w0⟫=0:=by rw[w0,iSR,iSuR,iSR,iSelf,P.hU P.i];change P.κ⁻¹*(P.c*1^2-P.c)=0;ring
lemma hUjw0:⟪P.U P.j,P.w0⟫=-P.κ:=by rw[w0,iSR,iSuR,iSR,iSelf,P.hU P.j,iComm (P.U P.i) (P.U P.j)];change P.κ⁻¹*(P.c*P.c-1^2)=-P.κ;have d:P.c*P.c-1^2=-(P.κ^2):=(by rw[P.hκ2];ring);rw[d];field_simp[P.hκP.ne']
lemma hw0i (y:S1 k):⟪P.w0,P.ir y⟫=0:=by rw[w0,iSL,iSuL,iSL,P.hι_i y,P.hι_j y];ring
def p:S3 k:=rC (P.U P.i) (P.U P.j) P.t
lemma hUip:⟪P.U P.i,P.p⟫=P.t:=by rw[p,rC,iSR,iAR,iSelf,P.hU P.i,oP];change P.t/(1+P.c)*(1+P.c)=P.t;exact div_mul_cancel₀ P.t P.h1pc.ne'
lemma hUjp:⟪P.U P.j,P.p⟫=P.t:=by rw[p,rC,iSR,iAR,iSelf,P.hU P.j,oP,iComm (P.U P.i) (P.U P.j)];change P.t/(1+P.c)*(P.c+1)=P.t;have:P.c+1=1+P.c:=add_comm _ _;rw[this];exact div_mul_cancel₀ P.t P.h1pc.ne'
lemma hpi (y:S1 k):⟪P.p,P.ir y⟫=0:=by rw[p,rC,iSL,iAL,P.hι_i y,P.hι_j y];ring
def Xa (z:S2 k):S3 k :=(1/P.κ)•P.w0+(z 0)•P.p+P.ir (sf (k+1) z).2
lemma cXa:Ct P.Xa:=by have e:Ct fun z:S2 k=>z 0:=PiLp.continuous_apply 2 _ 0;have g:Ct fun z:S2 k=>(sf (k+1) z).2:=(by have d:(fun z:S2 k=>(sf (k+1) z).2) = fun z=>(WithLp.equiv 2 (Fin (k+1)->I)).symm (fun m=>z m.succ):=(by ext z m;exact sf2 z m);rw[d];exact(PiLp.continuous_toLp 2 _).comp (continuous_pi fun m=>PiLp.continuous_apply 2 _ m.succ));exact(ctC.add (e.smul ctC)).add (P.ir.continuous.comp g)
lemma XaCC (a b:I) (g:a+b=1) (d e:S2 k) :
 P.Xa (a•d+b•e)=a•P.Xa d+b•P.Xa e:=by
 have h:(sf (k+1) (a•d+b•e)).2 =a•(sf (k+1) d).2+b•(sf (k+1) e).2:=(by ext m;simp only[sf2,PiLp.add_apply,PiLp.smul_apply,sEM]);unfold Xa;rw[h,map_add,map_smul,map_smul];have l:(a•d+b•e) 0=a*d 0+b*e 0:=(by simp only[PiLp.add_apply,PiLp.smul_apply,sEM]);rw[l];have j:(1/P.κ)•P.w0=a•((1/P.κ)•P.w0)+b•((1/P.κ)•P.w0):=by rw[<-add_smul,g,one_smul]
 conv_lhs=>rw[j]
 module
lemma hUiX (z:S2 k):⟪P.U P.i,P.Xa z⟫=P.t*z 0:=by rw[Xa,iAR,iAR,iSR,iSR,P.hUiw0,P.hUip,P.hι_i];ring
lemma hUjX (z:S2 k):⟪P.U P.j,P.Xa z⟫=P.t*z 0-1:=by rw[Xa,iAR,iAR,iSR,iSR,P.hUjw0,P.hUjp,P.hι_j];field_simp[P.hκP.ne'];ring
lemma hUiUjX (z:S2 k):⟪P.U P.i-P.U P.j,P.Xa z⟫=1:=by rw[iSuL,P.hUiX,P.hUjX];ring
def zMn:I:=‖P.U P.i-P.U P.j‖⁻¹
lemma hUiUjP:0<‖P.U P.i-P.U P.j‖ :=nP (sub_ne_zero.mpr fun h=>P.hij (P.hUinj h))
lemma hzMP:0<P.zMn:=iP P.hUiUjP
def Ks:Set (S2 k):={z:S2 k | 0<z 0/\‖P.Xa z‖<=z 0}
lemma zMinK {z:S2 k} (d:z∈P.Ks):P.zMn<=z 0:=by have e:(1:I)<=‖P.U P.i-P.U P.j‖*‖P.Xa z‖:=(by rw[<-P.hUiUjX z];exact lTr (le_abs_self _) (aRI _ _));have g:(1:I)<=‖P.U P.i-P.U P.j‖*z 0 :=lTr e (mML d.2 (nNN _));dsimp[zMn];rw[inv_eq_one_div,div_le_iff₀ P.hUiUjP];linarith
lemma nSndK {z:S2 k} (d:z∈P.Ks) :
 ‖(sf (k+1) z).2‖<=z 0:=by
 have e:⟪(1/P.κ)•P.w0+(z 0)•P.p,P.ir (sf (k+1) z).2⟫=0:=(by rw[iAL,iSL1,iSL,cTr,P.hw0i,P.hpi];ring);have g:‖P.Xa z‖^2=‖(1/P.κ)•P.w0+(z 0)•P.p‖^2+‖(sf (k+1) z).2‖^2:=(by unfold Xa;rw[nA2,e,m0,aZ,P.ir.norm_map]);have h:‖(sf (k+1) z).2‖^2<=(z 0)^2:=(by have j:‖P.Xa z‖^2<=(z 0)^2:=pow_le_pow_left₀ (nNN _) d.2 2;nlinarith[sq_nonneg ‖(1/P.κ)•P.w0+(z 0)•P.p‖]);nlinarith[nNN (sf (k+1) z).2,d.1]
lemma nS2K {z:S2 k} (d:z∈P.Ks) :
 ‖z‖<=sqrt 2*z 0:=by
 have g:‖z‖^2=(z 0)^2+‖(sf (k+1) z).2‖^2:=(by have:=sfN2 (sf (k+1) z).1 (sf (k+1) z).2;rwa[(sf (k+1)).symm_apply_apply,sf1] at this);have h:=pow_le_pow_left₀ (nNN _) (P.nSndK d) 2;have e:‖z‖^2<=(sqrt 2*z 0)^2:=(by rw[mul_pow,sq_sqrt (by norm_num)];linarith);nlinarith[nNN z,mNN (sqrt_nonneg 2) d.1.le]
lemma clKs:IsClosed P.Ks:=by have d:P.Ks={z:S2 k | P.zMn<=z 0/\‖P.Xa z‖<=z 0}:=(by ext z;constructor;{intro hz;exact ⟨P.zMinK hz,hz.2⟩};{intro⟨h1,h2⟩;exact ⟨lLL P.hzMP h1,h2⟩});rw[d];have e:Ct fun z:S2 k=>z 0:=PiLp.continuous_apply 2 _ 0;exact(isClosed_le ctC e).inter (isClosed_le P.cXa.norm e)
lemma cvKs:Convex I P.Ks:=by
 intro d h e g a b l w n;refine⟨?_,?_⟩
 . change 0<a*d 0+b*e 0
   rcases eq_or_lt_of_le l with rfl | z;{have j:b=1:=(by linarith);rw[j];simp[g.1]};{nlinarith[h.1,g.1]}
 . rw[P.XaCC a b n d e]
   calc ‖a•P.Xa d+b•P.Xa e‖
     <= ‖a•P.Xa d‖+‖b•P.Xa e‖:=norm_add_le _ _
     _ = a*‖P.Xa d‖+b*‖P.Xa e‖:=by rw[norm_smul,nSmul,rNA,aON l,aON w]
     _ <=a*d 0+b*e 0:=add_le_add (mML h.2 l)
         (mML g.2 w)
     _ = (a•d+b•e) 0:=by simp[PiLp.add_apply,PiLp.smul_apply]
def ll (l:F4 k) (z:S2 k):I :=P.t*z 0-⟪P.U l,P.Xa z⟫
def δ (l:F4 k):I :=(⟪P.U P.i,P.U l⟫-⟪P.U P.j,P.U l⟫)/(1-P.c)
def pb (u:S3 k):S1 k :=(WithLp.equiv 2 (Fin (k+1)->I)).symm fun m=>⟪u,P.ir (single m 1)⟫
lemma inPb (u:S3 k) (y:S1 k) :
 ⟪P.pb u,y⟫=⟪u,P.ir y⟫:=by
 have d:y=∑ m:Fin (k+1),y m•single m (1:I):=by ext m;simp[Pi.single_apply]
 conv_rhs=>rw[d,map_sum,inner_sum]
 rw[inner_apply];refine sCg rfl fun m _=>?_
 rw[map_smul,iSR,RCLike.inner_apply,cTr];rfl
def vW (l:F4 k):S2 k :=(sf (k+1)).symm (P.t-⟪P.U l,P.p⟫,-(P.pb (P.U l)))
lemma lIn (l:F4 k) (z:S2 k) :
 P.ll l z=⟪P.vW l,z⟫-(1/P.κ)*⟪P.U l,P.w0⟫:=by
 have h:⟪P.vW l,z⟫=(P.t-⟪P.U l,P.p⟫)*z 0-⟪P.U l,P.ir (sf (k+1) z).2⟫:=by
  have e:z=(sf (k+1)).symm (z 0,(sf (k+1) z).2):=by rw[<-sf1 z,(sf (k+1)).symm_apply_apply]
  conv_lhs=>rw[e]
  rw[vW,inner_apply,Fin.sum_univ_succ,sf0,sf0];simp only[sfS,RCLike.inner_apply,cTr];have g:∑ m:Fin (k+1),(sf (k+1) z).2 m * (-(P.pb (P.U l))) m =-⟪P.U l,P.ir (sf (k+1) z).2⟫:=(by have d:⟪-(P.pb (P.U l)),(sf (k+1) z).2⟫ =∑ m:Fin (k+1),(sf (k+1) z).2 m*(-(P.pb (P.U l))) m:=(by rw[inner_apply];simp only[RCLike.inner_apply,cTr]);rw[<-d,inner_neg_left,P.inPb]);rw[g];ring
 rw[h,ll,Xa,iAR,iAR,iSR,iSR];ring
lemma ctL (l:F4 k):Ct (P.ll l):=by have d:Ct fun z:S2 k=>z 0:=PiLp.continuous_apply 2 _ 0;exact(ctC.mul d).sub (ctC.inner P.cXa)
lemma lCC (l:F4 k) (a b:I) (g:a+b=1) (d e:S2 k) :
 P.ll l (a•d+b•e)=a*P.ll l d+b*P.ll l e:=by
 rw[ll,P.XaCC a b g,iAR,iSR,iSR];have h:(a•d+b•e) 0=a*d 0+b*e 0:=(by simp[PiLp.add_apply,PiLp.smul_apply]);rw[h,ll,ll];ring
def C (θ:I):Set (S2 k) :={z∈P.Ks | ∀ l∈(uE P.i).erase P.j,0<=P.ll l z+θ*P.δ l}
lemma clC (d:I):IsClosed (P.C d):=by
 have e:P.C d=P.Ks∩⋂ l∈(uE P.i).erase P.j,{z:S2 k | 0<=P.ll l z+d*P.δ l}:=(by ext z;simp[C]);rw[e]
 exact P.clKs.inter (isClosed_biInter fun l _ =>
  isClosed_le ctC ((P.ctL l).add ctC))
lemma cvC (d:I):Convex I (P.C d):=by
 intro e g h j a b A B n;refine⟨P.cvKs g.1 j.1 A B n,fun l z=>?_⟩
 rw[P.lCC l a b n e h];have F:=g.2 l z;have G:=j.2 l z;have w:a*P.ll l e+b*P.ll l h+d*P.δ l =a*(P.ll l e+d*P.δ l)+b*(P.ll l h+d*P.δ l):=(by have:d*P.δ l=(a+b)*(d*P.δ l):=(by rw[n,oM]);linarith);rw[w];nlinarith
lemma combCS {α β d:I} (e:0<=d) (g:d<=1) :
 (1-d)•P.C α+d•P.C β⊆P.C ((1-d)*α+d*β):=by
 rintro _ ⟨_,⟨h,j,rfl⟩,_,⟨n,w,rfl⟩,rfl⟩;have z:(1-d)+d=1:=(by ring);refine⟨P.cvKs j.1 w.1 (by linarith) e z,fun l B=>?_⟩
 rw[P.lCC l (1-d) d z h n];have F:=j.2 l B;have G:=w.2 l B;have A:(1-d)*P.ll l h+d*P.ll l n+((1-d)*α+d*β)*P.δ l =(1-d)*(P.ll l h+α*P.δ l)+d*(P.ll l n+β*P.δ l):=(by ring);rw[A];nlinarith
lemma clCombK {A B:Set (S2 k)} (l:IsClosed A) (z:IsClosed B)
 (g:A⊆P.Ks) (h:B⊆P.Ks) {d:I} (e:0<d) (j:d<1) :
 IsClosed ((1-d)•A+d•B):=by
 rw[<-isSeqClosed_iff_isClosed];intro u w hu hw;have qa:∀ n,∃ a∈A,∃ b∈B,u n=(1-d)•a+d•b:=fun n=>(by rcases hu n with⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,q5⟩;exact ⟨a,ha,b,hb,q5.symm⟩);choose a ha b hb hab_eq using qa
 have Y:∃ F:I,0<F/\∀ n,(u n) 0<=F:=by
  have Z:Tendsto (fun n=>(u n) 0) atTop (𝓝 (w 0)) :=(PiLp.continuous_apply 2 (fun _:Fin (k+2)=>I) 0).continuousAt.tendsto.comp hw;obtain⟨N,hN⟩:=(Z.eventually (gt_mem_nhds (lt_add_one (w 0)))).exists_forall_of_atTop;let S:Finset ℕ:=Finset.range (N+1);let q7:I:=S.sup' ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ (fun n=>(u n) 0);refine⟨max (max q7 (w 0+1)) 1,lLL zLt1 (le_max_right _ _),fun n=>?_⟩
  by_cases hn:n<N+1
  . exact lTr (Finset.le_sup' (fun m=>(u m) 0) (Finset.mem_range.mpr hn))
     (lTr (le_max_left _ _) (le_max_left _ _))
  . exact lTr (hN n (by omega)).le (lTr (le_max_right _ _) (le_max_left _ _))
 obtain⟨F,qc,G⟩:=Y
 have q3:∀ n,‖a n‖<=sqrt 2*(F/(1-d)):=fun n=>by
  have h1:=G n;rw[hab_eq n] at h1;have qb:(1-d)*(a n) 0+d*(b n) 0<=F:=(by simpa [PiLp.add_apply,PiLp.smul_apply] using h1);have q8:0<(b n) 0:=(h (hb n)).1;have q9:(a n) 0<=F/(1-d):=(le_div_iff₀ (by linarith:0<1-d)).mpr (by nlinarith);exact lTr (P.nS2K (g (ha n)))
   (mML q9 (sqrt_nonneg 2))
 have q4:∀ n,‖b n‖<=sqrt 2*(F/d):=fun n=>by
  have h1:=G n;rw[hab_eq n] at h1;have qb:(1-d)*(a n) 0+d*(b n) 0<=F:=(by simpa [PiLp.add_apply,PiLp.smul_apply] using h1);have q9:0<(a n) 0:=(g (ha n)).1;have q8:(b n) 0<=F/d:=(le_div_iff₀ e).mpr (by nlinarith);exact lTr (P.nS2K (h (hb n)))
   (mML q8 (sqrt_nonneg 2))
 have q0:IsCompact (cB (0:S2 k) (sqrt 2*(F/(1-d)))) :=isCompact_closedBall _ _;have q1:IsCompact (cB (0:S2 k) (sqrt 2*(F/d))) :=isCompact_closedBall _ _
 obtain⟨H,_,φ,X,q2⟩:=q0.tendsto_subseq (fun n=>by
  simpa [mCB] using q3 n)
 obtain⟨M,_,ψ,J,U⟩:=q1.tendsto_subseq (fun n=>by
  simpa [mCB] using q4 (φ n))
 have K:Tendsto (fun n=>a (φ (ψ n))) atTop (𝓝 H):=q2.comp J.tendsto_atTop;have O:H∈A:=l.mem_of_tendsto K (evF fun n=>ha _);have Q:M∈B:=z.mem_of_tendsto U (evF fun n=>hb _);have T:Tendsto (fun n=>u (φ (ψ n))) atTop (𝓝 ((1-d)•H+d•M)):=(by have q5:(fun n=>u (φ (ψ n))) = fun n=>(1-d)•a (φ (ψ n))+d•b (φ (ψ n)) :=funext fun n=>hab_eq (φ (ψ n));rw[q5];exact(tCN.smul K).add (tCN.smul U));have q6:w=(1-d)•H+d•M :=tendsto_nhds_unique (hw.comp (X.comp J).tendsto_atTop) T;rw[q6];exact ⟨(1-d)•H,⟨H,O,rfl⟩,d•M,⟨M,Q,rfl⟩,rfl⟩
def pD (z:S2 k):ℝ≥0∞ := if 0<z 0 then ofReal (P.κ⁻¹*((z 0)^(k+2))⁻¹) else 0
lemma mPD:Mb P.pD:=by
 unfold pD;have d:Mb fun z:S2 k=>z 0:=(PiLp.continuous_apply 2 _ 0).measurable;refine Measurable.ite (mSLt msC d) ?_ msC
 exact(msC.mul ((d.pow_const (k+2)).inv)).ennreal_ofReal
def uP:Measure (S2 k):=volume.withDensity P.pD
lemma uPApp {S:Set (S2 k)} (hS:MS S) :
 P.uP S=∫⁻ z in S,P.pD z :=
 withDensity_apply _ hS
lemma uPKF (d:I):P.uP (P.Ks∩{z:S2 k | z 0<=d})<⊤:=by
 have h:Mb fun z:S2 k=>z 0:=(PiLp.continuous_apply 2 _ 0).measurable;have j:MS (P.Ks∩{z:S2 k | z 0<=d}) :=P.clKs.measurableSet.inter (mSL h msC);rw[P.uPApp j];have l:∀ z∈P.Ks∩{z:S2 k | z 0<=d},P.pD z<=ofReal (P.κ⁻¹*(P.zMn^(k+2))⁻¹):=fun z ⟨g,_⟩=>by unfold pD;rw[if_pos g.1];exact oRL (mML (inv_anti₀ (pow_pos P.hzMP (k+2)) (pow_le_pow_left₀ P.hzMP.le (P.zMinK g) (k+2))) (iP P.hκP).le)
 have e:P.Ks∩{z:S2 k | z 0<=d} ⊆cB (0:S2 k) (sqrt 2*max d 0):=fun z ⟨g,n⟩=>by
  rw[mCB,d0R];exact lTr (P.nS2K g)
   (mML (lTr n (le_max_left _ _)) (sqrt_nonneg 2))
 calc ∫⁻ z in P.Ks∩{z | z 0<=d},P.pD z
   <= ∫⁻ _ in P.Ks∩{z | z 0<=d},ofReal (P.κ⁻¹*(P.zMn^(k+2))⁻¹) :=setLIntegral_mono' j l
   _ = ofReal (P.κ⁻¹*(P.zMn^(k+2))⁻¹)*volume (P.Ks∩{z | z 0<=d}):=by rw[setLIntegral_const]
   _ < ⊤:=mul_lt_top ofReal_lt_top
       (lLe (mMn e) (measure_closedBall_lt_top (x:=(0:S2 k)) (r:=_)))
lemma slTL
 {v:S2 k} (j:v≠0) (d:I) {h L:I} (g:0<=h) (e:0<L) :
 P.uP {z∈P.Ks | L<=z 0/\d<=⟪v,z⟫/\⟪v,z⟫<=d+h} <=ofReal (2*P.κ⁻¹*(2*sqrt 2)^(k+1) * (volume (cB (0:S1 k) 1)).toReal/‖v‖*(h/L)):=by
 have K:=@exLI1;have F:0<‖v‖:=nP j;let u:S2 k:=‖v‖⁻¹•v;have hu:‖u‖=1:=(by rw[nSmul,aOP (iP F),iMC F.ne']);have qd:‖(single 0 1:S2 k)‖=1:=(by simp);obtain⟨Q,hQ⟩:=K qd hu;let A:Set (S2 k):={z∈P.Ks | L<=z 0/\d<=⟪v,z⟫/\⟪v,z⟫<=d+h}
 let l:ℕ->Set (S2 k):=fun m =>
  {z∈A | (2:I)^m*L<=z 0/\z 0<(2:I)^(m+1)*L}
 have G:A⊆⋃ m:ℕ,l m:=by
  intro z hz;have qc:1<=z 0/L:=(one_le_div e).mpr hz.2.1;let N:ℕ:=Nat.floor (z 0/L)
  have qm:1<=N:=Nat.one_le_iff_ne_zero.mpr (by
   intro h0;have:z 0/L<1:=by have M:=Nat.lt_floor_add_one (z 0/L);change z 0/L<(N:I)+1 at M;rw[h0] at M;norm_num at M;exact M
   linarith)
  let m:ℕ:=Nat.log 2 N;have qe:2^m<=N:=Nat.pow_log_le_self 2 (by omega);have qf:N<2^(m+1):=Nat.lt_pow_succ_log_self (by norm_num) N;refine mem_iUnion.mpr ⟨m,hz,?_,?_⟩;{have h1:(2:I)^m<=z 0/L :=lTr (by exact_mod_cast qe) (Nat.floor_le (by linarith));exact(le_div_iff₀ e).mp h1}
  . have h2:z 0/L<(2:I)^(m+1):=by
     have qn:z 0/L<(N:I)+1:=Nat.lt_floor_add_one (z 0/L);have qp:(N:I)+1<=(2:I)^(m+1):=(by exact_mod_cast qf);linarith
    exact(div_lt_iff₀ e).mp h2
 let ω:=(volume (cB (0:S1 k) 1)).toReal;have q4:0<=ω:=toReal_nonneg;have n:volume (cB (0:S1 k) 1)≠⊤ :=(measure_closedBall_lt_top (x:=(0:S1 k)) (r:=1)).ne
 have Y:∀ m:ℕ,P.uP (l m) <=ofReal ((P.κ⁻¹*(2*sqrt 2)^(k+1)*ω/‖v‖*(h/L))*((1/2:I)^m)):=by
  intro m;set Z:I:=(2:I)^m*L;have q5:0<Z:=(by positivity);set J:I:=2*sqrt 2*Z;have O:0<J:=(by positivity);let q0:Set (S2 k):=(sf (k+1) ∘ Q.symm) ⁻¹'
   (Icc (d/‖v‖) ((d+h)/‖v‖) ×ˢ cB (0:S1 k) J)
  have q6:MS q0 :=((sf (k+1)).measurable.comp Q.symm.continuous.measurable)
   (mSIcc.prod mSCB)
  have q3:l m⊆q0:=by intro z ⟨⟨qi,_,qj,qk⟩,_,M⟩;simp only[q0,mem_preimage,comp_apply,mem_prod,mem_Icc,mCB,d0R];have q9:(sf (k+1) (Q.symm z)).1=⟪v,z⟫/‖v‖:=(by rw[sf1];have h1:(Q.symm z) 0=⟪single 0 1,Q.symm z⟫:=(by rw[inner_single_left];simp);rw[h1,<-Q.inner_map_map,hQ,Q.apply_symm_apply];dsimp[u];rw[iSL,div_eq_inv_mul]);have qa:‖(sf (k+1) (Q.symm z)).2‖<=J:=(by have h1:‖(sf (k+1) (Q.symm z)).2‖<=‖Q.symm z‖:=(by have qg:=sfN2 (sf (k+1) (Q.symm z)).1 (sf (k+1) (Q.symm z)).2;rw[(sf (k+1)).symm_apply_apply] at qg;nlinarith[nNN (Q.symm z),nNN (sf (k+1) (Q.symm z)).2,sq_nonneg (sf (k+1) (Q.symm z)).1]);rw[Q.symm.norm_map] at h1;have h2:=P.nS2K qi;have h3:z 0<=2*Z:=(by dsimp[Z];rw[pow_succ'] at M;linarith);have h4:sqrt 2*z 0<=J:=(by dsimp[J];have:=mML h3 (sqrt_nonneg 2);linarith);linarith);rw[q9];exact ⟨⟨div_le_div_of_nonneg_right qj F.le,div_le_div_of_nonneg_right qk F.le⟩,qa⟩
  have S:volume q0=ofReal ((h/‖v‖)*(J^(k+1)*ω)):=by
   have qh:MeasurePreserving (sf (k+1) ∘ Q.symm) volume volume :=(sfMP (k+1)).comp Q.symm.measurePreserving;rw[qh.measure_preimage (mSIcc.prod mSCB).nullMeasurableSet,Measure.volume_eq_prod,Measure.prod_prod,volume_Icc];have qb:(d+h)/‖v‖-d/‖v‖=h/‖v‖:=by field_simp[F.ne'];ring
   have T:volume (cB (0:S1 k) J) =ofReal (J^(k+1)*ω):=by
    have q7:J•cB (0:S1 k) 1=cB 0 J:=by
     ext y;constructor;{rintro⟨w,hw,rfl⟩;rw[mCB,d0R] at hw ⊢;rw[nSmul,aOP O];nlinarith}
     . intro hy;rw[mCB,d0R] at hy;refine⟨J⁻¹•y,?_,smul_inv_smul₀ O.ne' y⟩
       rw[mCB,d0R,nSmul,aOP (iP O)];exact(inv_mul_le_iff₀ O).mpr (by linarith)
    rw[<-q7,Measure.addHaar_smul volume J,fES,abs_pow,aOP O,ofReal_mul (pow_nonneg O.le _),ofReal_toReal n]
   rw[qb,T,<-ofReal_mul (div_nonneg g F.le)]
  have q8:∀ z∈l m,P.pD z<=ofReal (P.κ⁻¹*(Z^(k+2))⁻¹):=fun z hz=>by
   unfold pD;rw[if_pos hz.1.1.1];refine oRL (mML ?_ (iP P.hκP).le)
   exact inv_anti₀ (pow_pos q5 (k+2)) (pow_le_pow_left₀ q5.le hz.2.1 (k+2))
  have B:MS (l m):=by
   have h0:Mb fun z:S2 k=>z 0:=(PiLp.continuous_apply 2 _ 0).measurable;have U:A=P.Ks∩({z | L<=z 0} ∩({z | d<=⟪v,z⟫}∩{z | ⟪v,z⟫<=d+h})):=by ext z;simp only[A,mem_inter_iff,mem_ofPred_eq]
   have q1:MS A:=by
    rw[U];exact P.clKs.measurableSet.inter
     ((mSL msC h0).inter ((mSL msC (ctC.inner ctI).measurable).inter (mSL (ctC.inner ctI).measurable msC)))
   have q2:l m=A∩({z | (2:I)^m*L<=z 0}∩{z | z 0<(2:I)^(m+1)*L}):=(by ext z;simp only[l,mem_inter_iff,mem_ofPred_eq]);rw[q2];exact q1.inter ((mSL msC h0).inter (mSLt h0 msC))
  have H:0<=P.κ⁻¹*(Z^(k+2))⁻¹:=mNN (iP P.hκP).le (iP (pow_pos q5 _)).le
  calc P.uP (l m)=∫⁻ z in l m,P.pD z:=P.uPApp B
    _ <=∫⁻ _ in l m,ofReal (P.κ⁻¹*(Z^(k+2))⁻¹) :=setLIntegral_mono' B q8
    _ = ofReal (P.κ⁻¹*(Z^(k+2))⁻¹)*volume (l m):=by rw[setLIntegral_const]
    _ <=ofReal (P.κ⁻¹*(Z^(k+2))⁻¹)*volume q0:=by gcongr
    _ = ofReal ((P.κ⁻¹*(Z^(k+2))⁻¹)*((h/‖v‖)*(J^(k+1)*ω))):=by rw[S,<-ofReal_mul H]
    _ = ofReal ((P.κ⁻¹*(2*sqrt 2)^(k+1)*ω/‖v‖*(h/L))*((1/2:I)^m)):=by congr 1;dsimp[J,Z];rw[mul_pow (2*sqrt 2),mul_pow ((2:I)^m) L (k+1),mul_pow ((2:I)^m) L (k+2),pow_succ ((2:I)^m) (k+1),pow_succ L (k+1),one_div,inv_pow];field_simp[P.hκP.ne',F.ne',e.ne',(pow_pos (by norm_num:(0:I)<2) m).ne',(pow_pos e (k+1)).ne']
 have X:0<=P.κ⁻¹*(2*sqrt 2)^(k+1)*ω/‖v‖*(h/L) :=mNN (div_nonneg (mNN (mNN (iP P.hκP).le (by positivity)) q4) F.le)
  (div_nonneg g e.le)
 calc P.uP A<=P.uP (⋃ m:ℕ,l m):=mMn G
   _ <=∑' m:ℕ,P.uP (l m):=measure_iUnion_le l
   _ <=∑' m:ℕ,ofReal ((P.κ⁻¹*(2*sqrt 2)^(k+1)*ω/‖v‖*(h/L))*((1/2:I)^m)) :=ENNReal.tsum_le_tsum Y
   _ = ofReal (∑' m:ℕ,(P.κ⁻¹*(2*sqrt 2)^(k+1)*ω/‖v‖*(h/L))*((1/2:I)^m)):=by rw[ENNReal.ofReal_tsum_of_nonneg (fun m=>mNN X (by positivity)) ((summable_geometric_two).mul_left _)]
   _ = ofReal (2*P.κ⁻¹*(2*sqrt 2)^(k+1)*ω/‖v‖*(h/L)):=by rw[tsum_mul_left,tsum_geometric_two];congr 1;ring
lemma sdCTL
 (e:∀ l∈(uE P.i).erase P.j,P.vW l≠0) :
 ∃ C_tot:I,0<=C_tot/\∀ (d L:I),0<=d->0<L -> P.uP (((P.C d \ P.C 0)∪(P.C 0 \ P.C d))∩{z:S2 k | L<=z 0}) <=ofReal (C_tot*(d/L)):=by
 let g:=(uE P.i).erase P.j;let ω:=(volume (cB (0:S1 k) 1)).toReal;have H:0<=ω:=toReal_nonneg
 let w:F4 k->I:=fun l =>
  4*P.κ⁻¹*(2*sqrt 2)^(k+1)*ω/‖P.vW l‖ * |P.δ l|
 have A:∀ l:F4 k,0<=w l:=fun l =>
  mNN (div_nonneg (mNN (mNN (mNN (by norm_num) (iP P.hκP).le) (by positivity)) H) (nNN _)) (abN _)
 let C_tot:I:=∑ l∈g,w l;refine⟨C_tot,sum_nonneg fun l _=>A l,fun d L Q hL=>?_⟩
 have S:((P.C d \ P.C 0)∪(P.C 0 \ P.C d))∩{z:S2 k | L<=z 0} ⊆⋃ l∈g,{z∈P.Ks | L<=z 0 /\ (1/P.κ)*⟪P.U l,P.w0⟫-d * |P.δ l|<=⟪P.vW l,z⟫ /\ ⟪P.vW l,z⟫<=(1/P.κ)*⟪P.U l,P.w0⟫+d * |P.δ l|}:=by
  intro z ⟨F,q2⟩;have K:z∈P.Ks:=by rcases F with⟨h1,_⟩ | ⟨h1,_⟩ <;> exact h1.1
  have M:∃ l∈g,|P.ll l z|<=d * |P.δ l|:=by
   rcases F with⟨Z,O⟩ | ⟨q3,J⟩
   . have n:¬ (∀ l∈g,0<=P.ll l z):=fun h =>
      O ⟨K,fun l G=>by simpa using h l G⟩
     push Not at n;obtain⟨l,G,Y⟩:=n;have T:=Z.2 l G;refine⟨l,G,?_⟩
     rw[abs_of_neg Y];have h1:d*P.δ l<=d * |P.δ l|:=mML (le_abs_self _) Q;linarith
   . have n:¬ (∀ l∈g,0<=P.ll l z+d*P.δ l):=fun h=>J ⟨K,h⟩;push Not at n;obtain⟨l,G,Y⟩:=n;have T:0<=P.ll l z:=(by simpa using q3.2 l G);refine⟨l,G,?_⟩
     rw[aON T];have h1:-(d * |P.δ l|)<=d*P.δ l:=(by have:=mML (neg_abs_le (P.δ l)) Q;linarith);linarith
  obtain⟨l,G,B⟩:=M;refine mem_biUnion G ⟨K,q2,?_,?_⟩;{rw[P.lIn l z] at B;linarith[(abs_le.mp B).1]};{rw[P.lIn l z] at B;linarith[(abs_le.mp B).2]}
 have N:∀ l∈g,P.uP {z∈P.Ks | L<=z 0 /\ (1/P.κ)*⟪P.U l,P.w0⟫-d * |P.δ l|<=⟪P.vW l,z⟫ /\ ⟪P.vW l,z⟫<=(1/P.κ)*⟪P.U l,P.w0⟫+d * |P.δ l|} <=ofReal (w l*(d/L)):=by
  intro l G;have X:(1/P.κ)*⟪P.U l,P.w0⟫+d * |P.δ l| =((1/P.κ)*⟪P.U l,P.w0⟫-d * |P.δ l|)+(2*d * |P.δ l|):=(by ring);rw[X];have q0:=P.slTL (e l G) ((1/P.κ)*⟪P.U l,P.w0⟫-d * |P.δ l|)
   (by positivity:0<=2*d * |P.δ l|) hL
  have q1:2*P.κ⁻¹*(2*sqrt 2)^(k+1)*ω/‖P.vW l‖*(2*d * |P.δ l| / L) =w l*(d/L):=(by dsimp[w];ring);rwa[q1] at q0
 calc P.uP (((P.C d \ P.C 0)∪(P.C 0 \ P.C d))∩{z | L<=z 0})
   <= P.uP (⋃ l∈g,{z∈P.Ks | L<=z 0 /\ (1/P.κ)*⟪P.U l,P.w0⟫-d * |P.δ l|<=⟪P.vW l,z⟫ /\ ⟪P.vW l,z⟫<=(1/P.κ)*⟪P.U l,P.w0⟫+d * |P.δ l|}):=mMn S
   _ <=∑ l∈g,P.uP {z∈P.Ks | L<=z 0 /\ (1/P.κ)*⟪P.U l,P.w0⟫-d * |P.δ l|<=⟪P.vW l,z⟫ /\ ⟪P.vW l,z⟫<=(1/P.κ)*⟪P.U l,P.w0⟫+d * |P.δ l|}:=measure_biUnion_finset_le _ _
   _ <=∑ l∈g,ofReal (w l*(d/L)):=sum_le_sum N
   _ = ofReal (∑ l∈g,w l*(d/L)) :=(ENNReal.ofReal_sum_of_nonneg fun l _=>mNN (A l) (div_nonneg Q hL.le)).symm
   _ = ofReal (C_tot*(d/L)):=by rw[<-sum_mul]
lemma vWNe0
 (d:LinearMap.range P.ir.toLinearMap =(span I ({P.U P.i,P.U P.j}:Set (S3 k)))ᗮ)
 {l:F4 k} (e:l∈(uE P.i).erase P.j) :
 P.vW l≠0:=by
 have J:∀ {u₁ u₂ u₃:S3 k},‖u₁‖=1->‖u₂‖=1->‖u₃‖=1 -> |⟪u₁,u₂⟫| < 1 -> u₃≠u₁->u₃≠u₂->u₃∈span I ({u₁,u₂}:Set (S3 k)) -> ⟪u₃,rC u₁ u₂ P.t⟫=P.t->False := fun F G H M Q S T Z=>no3U F G H M Q S T P.ht0 Z;intro K;have N:l≠P.j:=nME e;have O:l≠P.i:=nME (mem_of_mem_erase e);have X:=cA (fun z:S2 k=>z 0) K;simp only[vW,sf0,PiLp.zero_apply] at X;have g:⟪P.U l,rC (P.U P.i) (P.U P.j) P.t⟫=P.t:=(by change ⟪P.U l,P.p⟫=P.t;linarith);have n:∀ y:S1 k,⟪P.U l,P.ir y⟫=0:=fun y=>(by have w:∀ m:Fin (k+1),(-(P.pb (P.U l))) m=0:=fun m=>(by have Y:=cA (fun z:S2 k=>z m.succ) K;simpa [vW,sfS] using Y);have A:P.pb (P.U l)=0:=(by ext m;have:=w m;simp only[PiLp.neg_apply,neg_eq_zero] at this;exact this);rw[<-P.inPb,A,i0L]);have B:P.U l∈span I ({P.U P.i,P.U P.j}:Set (S3 k)):=(by rw[<-orthogonal_orthogonal (span I ({P.U P.i,P.U P.j}:Set (S3 k)))];rw[mem_orthogonal];intro x hx;rw[<-d] at hx;obtain⟨y,rfl⟩:=hx;change ⟪P.ir y,P.U l⟫=0;rw[iComm,n y]);exact J (P.hU P.i) (P.hU P.j) (P.hU l) P.hc_abs
  (fun h=>O (P.hUinj h)) (fun h=>N (P.hUinj h)) B g
def wR:I :=P.κ⁻¹*(volume {y:S1 k | ‖P.p+P.ir y‖<1 /\ ∀ l:F4 k,⟪P.U l,P.p+P.ir y⟫<=P.t}).toReal
def rM (A:Set (S2 k)):I :=∫ z:S2 k,(A.indicator (fun _=>(1:I)) z-(P.C 0).indicator (fun _=>(1:I)) z) ∂P.uP
lemma shF
 (e:LinearMap.range P.ir.toLinearMap =(span I ({P.U P.i,P.U P.j}:Set (S3 k)))ᗮ)
 {A:Set (S2 k)} (d:MS A) (F:A⊆P.Ks)
 (w:P.uP ((A \ P.C 0)∪(P.C 0 \ A))<⊤)
 {v:I} (G:0<v) :
 Tendsto (fun H:I =>
  (P.uP (A∩{z:S2 k | z 0<=v*H})).toReal -
  (P.uP (P.C 0∩{z:S2 k | z 0<=H})).toReal)
  atTop (𝓝 (P.rM A+P.wR*log v)):=by
 have qn:=@vHyp0 k;have qp:=@vSph0 k;have ps:∀ {u₁ u₂ u₃:S3 k},‖u₁‖=1->‖u₂‖=1->‖u₃‖=1 -> |⟪u₁,u₂⟫| < 1 -> u₃≠u₁->u₃≠u₂->u₃∈span I ({u₁,u₂}:Set (S3 k)) -> ⟪u₃,rC u₁ u₂ P.t⟫=P.t->False := fun pm pn pp qac h31 h32 hsp hp=>no3U pm pn pp qac h31 h32 hsp P.ht0 hp
 let N:I->I:=fun h =>
  P.κ⁻¹*(volume {y:S1 k | ‖P.p+(h/P.κ)•P.w0+P.ir y‖<=1 /\ ∀ l∈(uE P.i).erase P.j,⟪P.U l,P.p+(h/P.κ)•P.w0+P.ir y⟫<=P.t}).toReal
 have w4:Tendsto N (𝓝[>] 0) (𝓝 P.wR):=by
  let S0:Set (S1 k) :=
   {y | ‖P.p+P.ir y‖<1/\∀ l:F4 k,⟪P.U l,P.p+P.ir y⟫<=P.t}
  let Sh:I->Set (S1 k):=fun h =>
   {y | ‖P.p+(h/P.κ)•P.w0+P.ir y‖<=1 /\ ∀ l∈(uE P.i).erase P.j,⟪P.U l,P.p+(h/P.κ)•P.w0+P.ir y⟫<=P.t}
  have qb:∀ h,MS (Sh h):=fun h=>by
   have q2:Sh h={y:S1 k | ‖P.p+(h/P.κ)•P.w0+P.ir y‖<=1} ∩⋂ l∈(uE P.i).erase P.j,{y:S1 k | ⟪P.U l,P.p+(h/P.κ)•P.w0+P.ir y⟫<=P.t}:=(by ext y;simp[Sh]);rw[q2];exact(mSL (ctC.add P.ir.continuous).norm.measurable msC).inter
    (MeasurableSet.biInter (countable_toSet _) fun l _ =>
     mSL (ctC.inner (ctC.add P.ir.continuous)).measurable msC)
  have qw:MS S0:=by
   have q2:S0={y:S1 k | ‖P.p+P.ir y‖<1} ∩⋂ l:F4 k,{y:S1 k | ⟪P.U l,P.p+P.ir y⟫<=P.t}:=(by ext y;simp[S0]);rw[q2];exact(mSLt (ctC.add P.ir.continuous).norm.measurable msC).inter
    (MeasurableSet.iInter fun l =>
     mSL (ctC.inner (ctC.add P.ir.continuous)).measurable msC)
  have qh:volume {y:S1 k | ‖P.p+P.ir y‖=1}=0:=by
   have pt:∀ y:S1 k,‖P.p+P.ir y‖^2=‖P.p‖^2+‖y‖^2:=fun y=>by rw[nA2,P.hpi y,m0,aZ,P.ir.norm_map]
   by_cases hp1:1<‖P.p‖^2
   . refine mMN (fun y hy=>?_) measure_empty
     have:=cA (·^2) (hy:‖P.p+P.ir y‖=1);rw[pt y,oP] at this;linarith[sq_nonneg ‖y‖]
   . push Not at hp1;refine mMN (fun y hy=>?_) (qp (sqrt (1-‖P.p‖^2)))
     have:=cA (·^2) (hy:‖P.p+P.ir y‖=1);rw[pt y,oP] at this;have hy2:‖y‖^2=1-‖P.p‖^2:=(by linarith);change ‖y‖=sqrt (1-‖P.p‖^2);rw[<-sqrt_sq (nNN y),hy2]
  have qe:∀ l∈(uE P.i).erase P.j,volume {y:S1 k | ⟪P.U l,P.p+P.ir y⟫=P.t}=0:=by
   intro l hl;have w5:l≠P.j:=nME hl;have w6:l≠P.i:=nME (mem_of_mem_erase hl);let ul:S1 k:=P.pb (P.U l)
   have p8:∀ y:S1 k,⟪ul,y⟫=⟪P.U l,P.ir y⟫:=fun y =>
    P.inPb (P.U l) y
   by_cases w1:ul=0
   . have p9:P.U l∈span I ({P.U P.i,P.U P.j}:Set (S3 k)):=by
      rw[<-orthogonal_orthogonal (span I ({P.U P.i,P.U P.j}:Set (S3 k)))];rw[mem_orthogonal];intro x hx;rw[<-e] at hx;obtain⟨y,rfl⟩:=hx;change ⟪P.ir y,P.U l⟫=0;rw[iComm,<-p8 y,w1,i0L]
     have hne:⟪P.U l,P.p⟫≠P.t:=fun q2 =>
      ps (P.hU P.i) (P.hU P.j) (P.hU l) P.hc_abs (fun h=>w6 (P.hUinj h)) (fun h=>w5 (P.hUinj h)) p9 q2
     refine mMN (fun y hy=>?_) measure_empty
     simp only[mem_ofPred_eq,iAR,<-p8 y,w1,i0L,aZ] at hy;exact hne hy
   . have q2:{y:S1 k | ⟪P.U l,P.p+P.ir y⟫=P.t} ={y:S1 k | ⟪ul,y⟫=P.t-⟪P.U l,P.p⟫}:=by
      ext y;simp only[mem_ofPred_eq,iAR,<-p8 y];constructor <;> intro h <;> linarith
     rw[q2];exact qn w1 _
  suffices hvol_lim:Tendsto (fun h=>(volume (Sh h)).toReal) (𝓝[>] 0) (𝓝 (volume S0).toReal) by
   simpa only[N,wR] using hvol_lim.const_mul P.κ⁻¹
  rw[tendsto_iff_seq_tendsto];intro u p1;have X:Tendsto u atTop (𝓝 0):=p1.mono_right nWL;have qz:∀ᶠ n in atTop,|u n| < P.κ :=X.abs.eventually (gt_mem_nhds (by simpa using P.hκP));have qx:∀ h:I,(volume (Sh h)).toReal=∫ y:S1 k,(Sh h).indicator (fun _=>(1:I)) y:=fun h=>(by rw[iIC _ (qb h),sEM,m1,mRD]);have z0:(volume S0).toReal=∫ y:S1 k,S0.indicator (fun _=>(1:I)) y:=(by rw[iIC _ qw,sEM,m1,mRD]);simp_rw[Function.comp_def,qx,z0]
  let Fn:ℕ->S1 k->I:=fun n y =>
   if |u n| < P.κ then (Sh (u n)).indicator (fun _=>(1:I)) y else 0
  have w7:(fun n=>∫ y:S1 k,(Sh (u n)).indicator (fun _=>(1:I)) y) =ᶠ[atTop]
   fun n=>∫ y:S1 k,Fn n y:=by
   filter_upwards [qz] with n hn;refine integral_congr_ae (evF fun y=>?_);dsimp[Fn];rw[if_pos hn]
  refine Tendsto.congr' w7.symm ?_
  refine tendsto_integral_of_dominated_convergence
   (bound:=(cB (0:S1 k) (‖P.p‖+2)).indicator (fun _=>(1:I))) ?_ ?_ ?_ ?_
  . intro n;dsimp[Fn];split_ifs
    . exact aSM.indicator (qb (u n))
    . exact aestronglyMeasurable_zero
  . exact(iII mSCB).mpr
     (iOC (measure_closedBall_lt_top (x:=(0:S1 k)) (r:=‖P.p‖+2)).ne)
  . intro n;refine evF fun y=>?_
    dsimp[Fn];split_ifs with hn
    . by_cases hy:y∈Sh (u n)
      . have z1:y∈cB (0:S1 k) (‖P.p‖+2):=by
         rw[mCB,d0R,<-P.ir.norm_map]
         have Z:‖P.ir y‖<=‖P.p+(u n/P.κ)•P.w0+P.ir y‖+‖P.p‖ + |u n/P.κ|:=by
          calc ‖P.ir y‖=‖(P.p+(u n/P.κ)•P.w0+P.ir y)-P.p-(u n/P.κ)•P.w0‖:=by congr 1;abel
            _ <=‖(P.p+(u n/P.κ)•P.w0+P.ir y)-P.p‖+‖(u n/P.κ)•P.w0‖:=norm_sub_le _ _
            _ <=‖P.p+(u n/P.κ)•P.w0+P.ir y‖+‖P.p‖+‖(u n/P.κ)•P.w0‖:=by gcongr;exact norm_sub_le _ _
            _ = ‖P.p+(u n/P.κ)•P.w0+P.ir y‖+‖P.p‖ + |u n/P.κ|:=by rw[nSmul,P.hw0N,m1]
         have h2 : |u n/P.κ| < 1:=(by rw[abs_div,aOP P.hκP,div_lt_one P.hκP];exact hn);linarith[hy.1]
        rw[inM hy,inM z1,abs_one]
      . rw[inN hy,abs_zero];exact indicator_nonneg (fun _ _=>zL1) y
    . simp only[abs_zero];exact indicator_nonneg (fun _ _=>zL1) y
  . have pa:volume ({y:S1 k | ‖P.p+P.ir y‖=1} ∪⋃ l∈(uE P.i).erase P.j,{y:S1 k | ⟪P.U l,P.p+P.ir y⟫=P.t})=0 :=measure_union_null qh ((measure_biUnion_null_iff (countable_toSet _)).mpr qe)
    have hae:∀ᵐ y:S1 k ∂volume,‖P.p+P.ir y‖≠1 /\ ∀ l∈(uE P.i).erase P.j,⟪P.U l,P.p+P.ir y⟫≠P.t:=by
     rw[ae_iff];refine mMN (fun y hy=>?_) pa
     simp only[mem_ofPred_eq,not_and,not_forall,not_not] at hy
     by_cases Z:‖P.p+P.ir y‖=1;{exact Or.inl Z};{obtain⟨l,hl,q2⟩:=hy Z;exact Or.inr (mem_biUnion hl q2)}
    filter_upwards [hae] with y ⟨qab,p3⟩
    by_cases w2:y∈S0
    . rw[inM w2];have pu:∀ᶠ n in atTop,‖P.p+(u n/P.κ)•P.w0+P.ir y‖<=1:=by have hc:Ct fun h:I=>‖P.p+(h/P.κ)•P.w0+P.ir y‖:=(by fun_prop);have pc:‖P.p+(0/P.κ)•P.w0+P.ir y‖<1:=(by simpa using w2.1);exact((hc.continuousAt.tendsto.comp X).eventually (gt_mem_nhds pc)).mono fun _ h=>h.le
      have pv:∀ᶠ n in atTop,∀ l∈(uE P.i).erase P.j,⟪P.U l,P.p+(u n/P.κ)•P.w0+P.ir y⟫<=P.t:=by
       refine eventually_all.mpr fun l=>?_
       by_cases hl:l∈(uE P.i).erase P.j;{have hc:Ct fun h:I=>⟪P.U l,P.p+(h/P.κ)•P.w0+P.ir y⟫:=(by fun_prop);have pc:⟪P.U l,P.p+(0/P.κ)•P.w0+P.ir y⟫<P.t:=(by simpa using lLN (w2.2 l) (p3 l hl));exact((hc.continuousAt.tendsto.comp X).eventually (gt_mem_nhds pc)).mono fun _ h _=>h.le};{exact evF fun _ h=>absurd h hl}
      refine tCN.congr' ?_
      filter_upwards [qz,pu,pv] with n hn Z h2;have pw:y∈Sh (u n):=⟨Z,h2⟩;dsimp[Fn];rw[if_pos hn,inM pw]
    . rw[inN w2]
      have px:1<‖P.p+P.ir y‖ \/ ∃ l∈(uE P.i).erase P.j,P.t<⟪P.U l,P.p+P.ir y⟫:=by
       by_cases p7:‖P.p+P.ir y‖<1
       . right
         have p4:¬ (∀ l∈(uE P.i).erase P.j,⟪P.U l,P.p+P.ir y⟫<=P.t):=by
          intro qa6;apply w2;refine⟨p7,fun l=>?_⟩
          by_cases w6:l=P.i;{subst w6;rw[iAR,P.hUip,P.hι_i y,aZ]}
          . by_cases w5:l=P.j
            . subst w5;rw[iAR,P.hUjp,P.hι_j y,aZ]
            . exact qa6 l (mEr ⟨w5,mEr ⟨w6,fMU l⟩⟩)
         push Not at p4;exact p4
       . left;exact lLN (not_lt.mp p7) qab.symm
      have z2:∀ᶠ n in atTop,y ∉ Sh (u n):=by
       rcases px with qa7 | ⟨l,hl,qa8⟩
       . have hc:Ct fun h:I=>‖P.p+(h/P.κ)•P.w0+P.ir y‖:=(by fun_prop);have h0:1<‖P.p+(0/P.κ)•P.w0+P.ir y‖:=(by simpa using qa7);exact((hc.continuousAt.tendsto.comp X).eventually (lt_mem_nhds h0)).mono
          fun n hn hm=>not_le.mpr hn hm.1
       . have hc:Ct fun h:I=>⟪P.U l,P.p+(h/P.κ)•P.w0+P.ir y⟫:=(by fun_prop);have h0:P.t<⟪P.U l,P.p+(0/P.κ)•P.w0+P.ir y⟫:=(by simpa using qa8);exact((hc.continuousAt.tendsto.comp X).eventually (lt_mem_nhds h0)).mono
          fun n hn hm=>not_le.mpr hn (hm.2 l hl)
      refine tCN.congr' ?_
      filter_upwards [z2] with n hn;dsimp[Fn];split_ifs;{rw[inN hn]};{rfl}
 have q3:=P.uPKF
 have qa:∀ Q S:I,0<Q->Q<=S -> P.uP (P.C 0∩{z:S2 k | Q<z 0/\z 0<=S}) =∫⁻ J in Ioc Q S,ofReal (J⁻¹*N J⁻¹):=by
  intro Q S pj _;let qc:Set (S2 k):=P.C 0∩{z:S2 k | Q<z 0/\z 0<=S};have q4:Mb fun z:S2 k=>z 0:=(PiLp.continuous_apply 2 _ 0).measurable;have Y:MS qc :=(P.clC 0).measurableSet.inter ((mSLt msC q4).inter (mSL q4 msC));rw[P.uPApp Y]
  let f:I × S1 k->ℝ≥0∞:=fun p =>
   qc.indicator P.pD ((sf (k+1)).symm p)
  have hmp:=(sfMP (k+1)).symm;have py:=(sf (k+1)).symm.measurableEmbedding;have Z:∫⁻ z in qc,P.pD z=∫⁻ p:I × S1 k,f p:=(by rw[<-lintegral_indicator Y,<-hmp.lintegral_comp_emb py]);rw[Z,Measure.volume_eq_prod,lintegral_prod]
  . rw[<-lintegral_indicator mSIoc];refine lintegral_congr fun J=>?_
    by_cases O:J∈Ioc Q S
    . rw[inM O];have K:0<J:=lt_trans pj O.1
      let M:Set (S1 k) :=
       {y | ‖P.p+(J⁻¹ / P.κ)•P.w0+P.ir y‖<=1 /\ ∀ l∈(uE P.i).erase P.j,⟪P.U l,P.p+(J⁻¹ / P.κ)•P.w0+P.ir y⟫<=P.t}
      have q5:∀ zt:S1 k,(sf (k+1)).symm (J,zt)∈qc↔zt∈J•M:=fun zt=>by
       have z3:P.Xa ((sf (k+1)).symm (J,zt)) =J•(P.p+(J⁻¹ / P.κ)•P.w0+P.ir (J⁻¹•zt)):=(by unfold Xa;rw[sf0,(sf (k+1)).apply_symm_apply,map_smul,smul_add,smul_add,sSm,sSm,mIC K.ne',one_smul];have:J*(J⁻¹ / P.κ)=1/P.κ:=(by field_simp[K.ne',P.hκP.ne']);rw[this];abel);have qq:zt∈J•M↔J⁻¹•zt∈M:=(by constructor;{rintro⟨y,hy,rfl⟩;rwa[inv_smul_smul₀ K.ne']};{intro hy;exact ⟨J⁻¹•zt,hy,smul_inv_smul₀ K.ne' zt⟩});rw[qq];simp only[qc,C,Ks,M,mem_inter_iff,mem_ofPred_eq,sf0,zM0,aZ,O.1,O.2,and_true,K,true_and];rw[z3,nSmul,aOP K];refine and_congr ?_ (forall₂_congr fun l _=>?_)
       . constructor <;> intro h
         . exact(mul_le_iff_le_one_right K).mp h
         . exact(mul_le_iff_le_one_right K).mpr h
       . unfold ll;rw[sf0,z3,iSR];constructor <;> intro h <;> nlinarith
      have pd:∀ zt:S1 k,f (J,zt) =(J•M).indicator (fun _=>ofReal (P.κ⁻¹*(J^(k+2))⁻¹)) zt:=fun zt=>by
       dsimp[f]
       by_cases hm:zt∈J•M;{rw[inM ((q5 zt).mpr hm),inM hm];unfold pD;rw[sf0,if_pos K]};{rw[inN (mt (q5 zt).mp hm),inN hm]}
      simp_rw[pd]
      have qf:MS M:=by
       have q2:M={y:S1 k | ‖P.p+(J⁻¹ / P.κ)•P.w0+P.ir y‖<=1} ∩⋂ l∈(uE P.i).erase P.j,{y:S1 k | ⟪P.U l,P.p+(J⁻¹ / P.κ)•P.w0+P.ir y⟫<=P.t}:=(by ext y;simp[M]);rw[q2];exact(mSL (ctC.add P.ir.continuous).norm.measurable msC).inter
        (MeasurableSet.biInter (countable_toSet _) fun l _ =>
         mSL (ctC.inner (ctC.add P.ir.continuous)).measurable msC)
      have qi:MS (J•M):=by have q2:J•M=(fun zt:S1 k=>J⁻¹•zt) ⁻¹' M:=(by ext zt;constructor;{rintro⟨y,hy,rfl⟩;simp[inv_smul_smul₀ K.ne',hy]};{intro hy;exact ⟨J⁻¹•zt,hy,smul_inv_smul₀ K.ne' zt⟩});rw[q2];exact measurable_const_smul J⁻¹ qf
      have qj:volume M≠⊤:=by
       have pz:M⊆cB (0:S1 k) (‖P.p+(J⁻¹ / P.κ)•P.w0‖+1):=by
        intro y hy;rw[mCB,d0R,<-P.ir.norm_map]
        have Z:‖P.ir y‖<=‖P.p+(J⁻¹ / P.κ)•P.w0+P.ir y‖+‖P.p+(J⁻¹ / P.κ)•P.w0‖:=by
         calc ‖P.ir y‖=‖(P.p+(J⁻¹ / P.κ)•P.w0+P.ir y)-(P.p+(J⁻¹ / P.κ)•P.w0)‖:=by congr 1;abel
           _ <=_:=norm_sub_le _ _
        linarith[hy.1]
       exact(lLe (mMn pz) (measure_closedBall_lt_top (x:=(0:S1 k)) (r:=‖P.p+(J⁻¹ / P.κ)•P.w0‖+1))).ne
      have qr:volume (J•M)=ofReal (J^(k+1)*(volume M).toReal):=(by rw[Measure.addHaar_smul volume J M,fES,abs_pow,aOP K,<- ofReal_toReal qj,<-ofReal_mul (pow_nonneg K.le _),tRoR toReal_nonneg]);have qs:0<=P.κ⁻¹*(J^(k+2))⁻¹ :=mNN (iP P.hκP).le (iP (pow_pos K _)).le;rw[lintegral_indicator qi,setLIntegral_const,qr,<-ofReal_mul qs];congr 1;dsimp[N];have qt:M ={y | ‖P.p+(1/(P.κ*J))•P.w0+P.ir y‖<=1 /\ ∀ l∈(uE P.i).erase P.j,⟪P.U l,P.p+(1/(P.κ*J))•P.w0+P.ir y⟫<=P.t}:=(by have hk:J⁻¹ / P.κ=1/(P.κ*J):=(by field_simp[K.ne',P.hκP.ne']);simp only[M,hk]);rw[qt,pow_succ J (k+1)];field_simp[K.ne',P.hκP.ne',(pow_pos K (k+1)).ne']
    . rw[inN O];have h0:∀ zt:S1 k,f (J,zt)=0:=fun zt=>(by dsimp[f];rw[inN];intro hm;exact O (by simpa [qc,sf0] using hm.2));simp[h0]
  . exact((P.mPD.indicator Y).comp (sf (k+1)).symm.measurable).aemeasurable
 have q6:∀ a b:I,0<a->a<b -> Tendsto (fun H:I=>(P.uP (P.C 0∩{z:S2 k | a*H<z 0/\z 0<=b*H})).toReal)
  atTop (𝓝 (P.wR*log (b/a))):=by
  intro a b ha pk;have hb:0<b:=lt_trans ha pk;have q0:0<log (b/a):=Real.log_pos ((one_lt_div ha).mpr pk);rw[Metric.tendsto_nhds];intro ε hε;set q7:=ε/(2*log (b/a));have qa0:0<q7:=(by positivity);have z4:=eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp w4 q7 qa0);rw[Metric.eventually_nhds_iff] at z4;obtain⟨δ,hδ,w3⟩:=z4;refine mem_of_superset (Ioi_mem_atTop (1/(a*δ)+1)) ?_
  intro H hH;rw[mem_ofPred_eq,dist_eq];have q1:0<H:=lt_trans (by positivity) hH;have T:0<a*H:=mPs ha q1;have z5:0<b*H:=mPs hb q1;have p5:a*H<=b*H:=mMR pk.le q1.le;rw[qa (a*H) (b*H) T p5];have q8:∀ c:I,0<=c -> ∫⁻ J in Ioc (a*H) (b*H),ofReal (J⁻¹*c)=ofReal (c*log (b/a)):=by intro c hc;have pe:ContinuousOn (fun J:I=>J⁻¹*c) (Icc (a*H) (b*H)) :=(continuousOn_inv₀.mono fun J O=>(lLL T O.1).ne').mul continuousOn_const;have qa1:IntegrableOn (fun J:I=>J⁻¹*c) (Ioc (a*H) (b*H)) volume :=(pe.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self;rw[<-ofReal_integral_eq_lintegral_ofReal qa1 (by filter_upwards [ae_restrict_mem mSIoc] with J O;exact mNN (iP (lt_trans T O.1)).le hc)];congr 1;rw[integral_mul_const,<-intervalIntegral.integral_of_le p5,integral_inv_of_pos T z5,mul_comm];congr 2;field_simp[q1.ne']
  have hpt:∀ J∈Ioc (a*H) (b*H),|N J⁻¹-P.wR| < q7:=by
   intro J ⟨hlo,_⟩;have K:0<J:=lt_trans T hlo;have z6:J⁻¹<δ:=(by have qad:1/(a*δ)+1<H:=hH;have Z:1/(a*δ)<H:=(by linarith);have h2:1/δ<a*H:=(by have:=mul_lt_mul_of_pos_left Z ha;have q2:a*(1/(a*δ))=1/δ:=(by field_simp[ha.ne',hδ.ne']);linarith);have h3:1/δ<J:=lt_trans h2 hlo;rw[inv_eq_one_div];rwa[one_div_lt K hδ]);simpa [dist_eq] using w3
    (by simpa [mBl,dist_eq,aOP K] using z6)
    (iP K)
  have qae:0<=P.wR:=by dsimp[wR];exact mNN (iP P.hκP).le toReal_nonneg
  have qk:∫⁻ J in Ioc (a*H) (b*H),ofReal (J⁻¹*N J⁻¹) <=ofReal ((P.wR+q7)*log (b/a)):=by
   rw[<-q8 (P.wR+q7) (by linarith)];refine setLIntegral_mono' mSIoc fun J O=>oRL ?_
   have K:0<J:=lt_trans T O.1;have Z:=(aLM (hpt J O)).2;exact mML (by linarith) (iP K).le
  have z7:ofReal (max 0 (P.wR-q7)*log (b/a)) <=∫⁻ J in Ioc (a*H) (b*H),ofReal (J⁻¹*N J⁻¹):=by
   rw[<-q8 (max 0 (P.wR-q7)) (le_max_left _ _)];refine setLIntegral_mono' mSIoc fun J O=>oRL ?_
   have K:0<J:=lt_trans T O.1;have Z:=(aLM (hpt J O)).1;have pf:0<=N J⁻¹:=(by dsimp[N];exact mNN (iP P.hκP).le toReal_nonneg);exact mML (max_le pf (by linarith)) (iP K).le
  have qy:∫⁻ J in Ioc (a*H) (b*H),ofReal (J⁻¹*N J⁻¹)≠⊤ :=ntL ofReal_ne_top qk;have pq:(∫⁻ J in Ioc (a*H) (b*H),ofReal (J⁻¹*N J⁻¹)).toReal <=(P.wR+q7)*log (b/a):=(by have:=toReal_mono ofReal_ne_top qk;rwa[tRoR (mNN (by linarith) q0.le)] at this);have pr:(P.wR-q7)*log (b/a) <=(∫⁻ J in Ioc (a*H) (b*H),ofReal (J⁻¹*N J⁻¹)).toReal:=(by have:=toReal_mono qy z7;rw[tRoR (mNN (le_max_left _ _) q0.le)] at this;exact lTr (mMR (le_max_right _ _) q0.le) this);have qaf:q7*log (b/a)=ε/2:=(by dsimp[q7];field_simp[q0.ne']);rw[abs_lt];constructor <;> linarith
 have qu:Tendsto (fun H:I =>
  (P.uP (P.C 0∩{z:S2 k | z 0<=v*H})).toReal -
  (P.uP (P.C 0∩{z:S2 k | z 0<=H})).toReal)
  atTop (𝓝 (P.wR*log v)):=by
  have q4:Mb fun z:S2 k=>z 0:=(PiLp.continuous_apply 2 _ 0).measurable
  have qd:∀ Q S:I,Q<=S -> (P.uP (P.C 0∩{z:S2 k | z 0<=S})).toReal - (P.uP (P.C 0∩{z:S2 k | z 0<=Q})).toReal =(P.uP (P.C 0∩{z:S2 k | Q<z 0/\z 0<=S})).toReal:=fun Q S h12=>by
   have p6:=measure_inter_add_sdiff (μ:=P.uP)
    (P.C 0∩{z:S2 k | z 0<=S}) (mSL q4 msC:MS {z:S2 k | z 0<=Q})
   have qa2:(P.C 0∩{z | z 0<=S})∩{z | z 0<=Q}=P.C 0∩{z | z 0<=Q}:=(by ext z;simp only[mem_inter_iff,mem_ofPred_eq];constructor;{rintro⟨⟨hC,_⟩,Z⟩;exact ⟨hC,Z⟩};{rintro⟨hC,Z⟩;exact ⟨⟨hC,lTr Z h12⟩,Z⟩});have qa3:(P.C 0∩{z | z 0<=S}) \ {z | z 0<=Q}=P.C 0∩{z | Q<z 0/\z 0<=S}:=(by ext z;simp only[Set.mem_sdiff,mem_inter_iff,mem_ofPred_eq,not_le];tauto);rw[qa2,qa3] at p6;have hf1:P.uP (P.C 0∩{z | z 0<=Q})≠⊤ :=(lLe (mMn (inter_subset_inter_left _ fun _ hz=>hz.1)) (q3 Q)).ne;have hf2:P.uP (P.C 0∩{z | Q<z 0/\z 0<=S})≠⊤ :=(lLe (mMn (inter_subset_inter (fun _ hz=>hz.1) (fun _ hz=>hz.2))) (q3 S)).ne;have hr:=cA ENNReal.toReal p6;rw[toReal_add hf1 hf2] at hr;linarith
  rcases lt_trichotomy v 1 with qa9 | rfl | qaa
  . have Z:=(q6 v 1 G qa9).neg;have q9:-(P.wR*log (1/v))=P.wR*log v:=(by rw[one_div,Real.log_inv];ring);rw[q9] at Z;refine Z.congr' (mem_of_superset (Ioi_mem_atTop (0:I)) fun H hH=>?_)
    have q1:0<H:=hH;have pg:v*H<=1*H:=(by nlinarith);have hd:=qd (v*H) (1*H) pg;rw[mem_ofPred_eq];rw[oM] at hd ⊢;linarith
  . simp only[oM,sS,Real.log_one,m0];exact tCN
  . have Z:=q6 1 v zLt1 qaa;have q9:P.wR*log (v/1)=P.wR*log v:=(by rw[div_one]);rw[q9] at Z;refine Z.congr' (mem_of_superset (Ioi_mem_atTop (0:I)) fun H hH=>?_)
    have q1:0<H:=hH;have pg:1*H<=v*H:=(by nlinarith);have hd:=qd (1*H) (v*H) pg;rw[mem_ofPred_eq];rw[oM] at hd ⊢;exact hd.symm
 have z8:Tendsto (fun H:I =>
  (P.uP (A∩{z:S2 k | z 0<=v*H})).toReal -
  (P.uP (P.C 0∩{z:S2 k | z 0<=v*H})).toReal)
  atTop (𝓝 (P.rM A)):=by
  have q4:Mb fun z:S2 k=>z 0:=(PiLp.continuous_apply 2 _ 0).measurable
  let g:S2 k->I:=fun z =>
   A.indicator (fun _=>(1:I)) z-(P.C 0).indicator (fun _=>(1:I)) z
  have qg:MS ((A \ P.C 0)∪(P.C 0 \ A)) :=(d.diff (P.clC 0).measurableSet).union ((P.clC 0).measurableSet.diff d);have qm:Integrable (((A \ P.C 0)∪(P.C 0 \ A)).indicator (fun _=>(1:I))) P.uP :=(iII qg).mpr (iOC w.ne)
  have ph:∀ z:S2 k,‖g z‖<=((A \ P.C 0)∪(P.C 0 \ A)).indicator (fun _=>(1:I)) z:=fun z=>by
   dsimp[g]
   by_cases Z:z∈A <;> by_cases h2:z∈P.C 0
   . simp[Z,h2]
   . have hm:z∈(A \ P.C 0)∪(P.C 0 \ A):=Or.inl ⟨Z,h2⟩;rw[inM Z,inN h2,inM hm];norm_num
   . have hm:z∈(A \ P.C 0)∪(P.C 0 \ A):=Or.inr ⟨h2,Z⟩;rw[inN Z,inM h2,inM hm];norm_num
   . simp[Z,h2]
  have z9:∀ H:I,(P.uP (A∩{z:S2 k | z 0<=v*H})).toReal - (P.uP (P.C 0∩{z:S2 k | z 0<=v*H})).toReal =∫ z:S2 k,{z:S2 k | z 0<=v*H}.indicator g z ∂P.uP:=fun H=>by
   let B:Set (S2 k):={z | z 0<=v*H};have qv:MS B:=mSL q4 msC;have w8:P.uP (A∩B)≠⊤ :=(lLe (mMn (inter_subset_inter_left B F)) (q3 (v*H))).ne;have w9:P.uP (P.C 0∩B)≠⊤ :=(lLe (mMn (inter_subset_inter_left B fun _ hz=>hz.1)) (q3 (v*H))).ne;have Z:(P.uP (A∩B)).toReal=∫ z,(A∩B).indicator (fun _=>(1:I)) z ∂P.uP:=(by rw[iIC _ (d.inter qv),sEM,m1,mRD]);have h2:(P.uP (P.C 0∩B)).toReal=∫ z,(P.C 0∩B).indicator (fun _=>(1:I)) z ∂P.uP:=(by rw[iIC _ ((P.clC 0).measurableSet.inter qv),sEM,m1,mRD]);rw[Z,h2,<-integral_sub ((iII (d.inter qv)).mpr (iOC w8)) ((iII ((P.clC 0).measurableSet.inter qv)).mpr (iOC w9))];refine integral_congr_ae (evF fun z=>?_)
   dsimp[g];by_cases p0:z∈B
   . rw[inM p0]
     by_cases Z:z∈A <;> by_cases h2:z∈P.C 0 <;> simp[Z,h2,p0]
   . rw[inN p0];simp[p0]
  simp_rw[z9];rw[tendsto_iff_seq_tendsto];intro u p2;refine tendsto_integral_of_dominated_convergence
   (bound:=((A \ P.C 0)∪(P.C 0 \ A)).indicator (fun _=>(1:I))) ?_ qm ?_ ?_
  . intro n;have hBm:MS {z:S2 k | z 0<=v*u n}:=mSL q4 msC;exact((aSM.indicator d).sub (aSM.indicator (P.clC 0).measurableSet)).indicator hBm
  . intro n;refine evF fun z=>?_
    by_cases hz:z∈{z:S2 k | z 0<=v*u n};{rw[inM hz];exact ph z};{rw[inN hz,norm_zero];exact indicator_nonneg (fun _ _=>zL1) z}
  . refine evF fun z=>?_
    have hev:∀ᶠ n in atTop,z∈{z:S2 k | z 0<=v*u n}:=(by have qa4:Tendsto (fun n=>v*u n) atTop atTop :=Tendsto.const_mul_atTop G p2;exact qa4.eventually (Ici_mem_atTop (z 0)));exact tCN.congr' (hev.mono fun n hn=>(inM hn g).symm)
 have qa5:=z8.add qu;refine qa5.congr (fun H=>by ring)
def ii:S2 k →ₗᵢ[I] S3 k where
 toLinearMap :=
  { toFun:=fun y=>y 0•P.w0+P.ir (sf (k+1) y).2
    map_add':=fun y₁ y₂=>by
     have hs:(sf (k+1) (y₁+y₂)).2=(sf (k+1) y₁).2+(sf (k+1) y₂).2:=by ext m;simp[sf2]
     rw[hs,map_add];simp only[PiLp.add_apply,add_smul];abel
    map_smul':=fun r y=>by
     have hs:(sf (k+1) (r•y)).2=r•(sf (k+1) y).2:=by ext m;simp[sf2]
     rw[hs,map_smul];simp only[PiLp.smul_apply,sEM,RingHom.id_apply,smul_add,sSm] }
 norm_map':=fun y=>by
  change ‖y 0•P.w0+P.ir (sf (k+1) y).2‖=‖y‖
  have d:‖y 0•P.w0+P.ir (sf (k+1) y).2‖^2=‖y‖^2:=by rw[nA2,iSL,P.hw0i,m0,m0,aZ,nSmul,P.hw0N,m1,sqA,P.ir.norm_map];have h:=sfN2 (sf (k+1) y).1 (sf (k+1) y).2;rw[(sf (k+1)).symm_apply_apply,sf1] at h;exact h.symm
  nlinarith[nNN (y 0•P.w0+P.ir (sf (k+1) y).2),nNN y]
lemma hiUi (y:S2 k):⟪P.U P.i,P.ii y⟫=0:=by change ⟪P.U P.i,y 0•P.w0+P.ir (sf (k+1) y).2⟫=0;rw[iAR,iSR,P.hUiw0,P.hι_i];ring
lemma hiRng :
 LinearMap.range P.ii.toLinearMap=(span I ({P.U P.i}:Set (S3 k)))ᗮ:=by
 apply eq_of_le_of_finrank_eq
 . rintro _ ⟨y,rfl⟩;rw[mem_orthogonal];intro v hv;refine span_induction (fun z g=>?_) (by simp)
    (fun a b _ _ d h=>by rw[iAL,d,h,aZ])
    (fun r a _ d=>by rw[iSL,d,m0]) hv
   rw[Set.mem_singleton_iff.mp g];exact P.hiUi y
 . rw[finrank_range_of_inj P.ii.injective,fES];have e:=fAFO (span I ({P.U P.i}:Set (S3 k)));rw[fES,finrank_span_singleton (norm_ne_zero_iff.mp (by rw[P.hU P.i];exact one_ne_zero))] at e;omega
lemma hUisw0:P.t•P.U P.i-(P.s0/P.κ)•P.w0=P.p:=by have e:P.s0/P.κ*P.κ⁻¹=P.t/(1+P.c):=(by dsimp[s0];have d:P.κ^2=(1-P.c)*(1+P.c):=(by rw[P.hκ2];ring);field_simp[P.hκP.ne',P.h1pc.ne',P.h1mc.ne'];rw[d];ring);have g:P.t-P.t/(1+P.c)*P.c=P.t/(1+P.c):=(by field_simp[P.h1pc.ne'];ring);change P.t•P.U P.i-(P.s0/P.κ)•(P.κ⁻¹•(P.c•P.U P.i-P.U P.j))=(P.t/(1+P.c))•(P.U P.i+P.U P.j);rw[sSm,e,smul_sub,sSm,smul_add];have h:P.t•P.U P.i-((P.t/(1+P.c)*P.c)•P.U P.i-(P.t/(1+P.c))•P.U P.j) =(P.t-P.t/(1+P.c)*P.c)•P.U P.i+(P.t/(1+P.c))•P.U P.j:=(by module);rw[h,g]
lemma hXpI {z:S2 k} (d:z 0≠0) :
 P.t•P.U P.i+P.ii (pI P.s0 P.κ z)=(z 0)⁻¹•P.Xa z:=by
 change P.t•P.U P.i+((pI P.s0 P.κ z) 0•P.w0+P.ir (sf (k+1) (pI P.s0 P.κ z)).2)=_;have g:(pI P.s0 P.κ z) 0=(1/z 0-P.s0)/P.κ:=sf0 _ _;have h:(sf (k+1) (pI P.s0 P.κ z)).2=(z 0)⁻¹•(sf (k+1) z).2:=(by ext m;rw[sf2,pI,sfS]);rw[g,h,map_smul,sub_div,sub_smul,<-add_assoc,<-add_sub_assoc,add_sub_right_comm,P.hUisw0];unfold Xa;rw[smul_add,smul_add,sSm,sSm,iMC d,one_smul];have e:1/z 0/P.κ=(z 0)⁻¹*(1/P.κ):=(by field_simp[d,P.hκP.ne']);rw[e];abel
lemma hsIn (y:S2 k) :
 P.s0+P.κ*y 0=P.t-⟪P.U P.j,P.t•P.U P.i+P.ii y⟫:=by
 change P.s0+P.κ*y 0=P.t-⟪P.U P.j,P.t•P.U P.i+(y 0•P.w0+P.ir (sf (k+1) y).2)⟫;rw[iAR,iAR,iSR,iSR,P.hUjw0,P.hι_j,iComm (P.U P.i) (P.U P.j)];dsimp[s0,c];ring
def pbI (u:S3 k):S2 k :=(sf (k+1)).symm (⟪u,P.w0⟫,P.pb u)
lemma inPbI (u:S3 k) (y:S2 k) :
 ⟪P.pbI u,y⟫=⟪u,P.ii y⟫:=by
 change ⟪(sf (k+1)).symm (⟪u,P.w0⟫,P.pb u),y⟫ =⟪u,y 0•P.w0+P.ir (sf (k+1) y).2⟫;rw[inner_apply,Fin.sum_univ_succ,sf0,RCLike.inner_apply,cTr]
 have d:∑ m:Fin (k+1),inner I ((sf (k+1)).symm (⟪u,P.w0⟫,P.pb u) m.succ) (y m.succ) =⟪P.pb u,(sf (k+1) y).2⟫:=by
  rw[inner_apply];refine sCg rfl fun m _=>?_
  rw[sfS,sf2]
 rw[d,P.inPb,iAR,iSR]
lemma iIPbI (u:S3 k) :
 P.ii (P.pbI u)=u-⟪P.U P.i,u⟫•P.U P.i:=by
 have d:u-⟪P.U P.i,u⟫•P.U P.i∈(span I ({P.U P.i}:Set (S3 k)))ᗮ:=by
  rw[mem_orthogonal];intro v hv;refine span_induction (fun z j=>?_) (by simp)
   (fun a b _ _ g l=>by rw[iAL,g,l,aZ])
   (fun r a _ g=>by rw[iSL,g,m0]) hv
  rw[Set.mem_singleton_iff.mp j,iSuR,iSR,iSelf,P.hU P.i];ring
 rw[<-P.hiRng] at d;obtain⟨w,h⟩:=d;have e:w=P.pbI u:=(by apply ext_inner_right I;intro y;rw[P.inPbI,<-P.ii.inner_map_map];change ⟪P.ii.toLinearMap w,P.ii y⟫=⟪u,P.ii y⟫;rw[h,iSuL,iSL,P.hiUi,m0,sZ]);rw[<-e];exact h
lemma nPbI2 (u:S3 k) :
 ‖P.pbI u‖^2=‖u‖^2-⟪P.U P.i,u⟫^2:=by
 rw[<-P.ii.norm_map,P.iIPbI,nS2,nSmul,P.hU P.i,m1,sqA,iSR,iComm u (P.U P.i)];ring
lemma vIW0 {k:ℕ} {t:I} (n:0<t)
 {U:F4 k->S3 k} (w:∀ l,‖U l‖=1) (e:Injective U)
 {i l m:F4 k} (j : |⟪U i,U l⟫| < 1) (z:m≠i) (A:m≠l)
 (g:S1 k →ₗᵢ[I] S3 k)
 (d:LinearMap.range g.toLinearMap=(span I ({U i,U l}:Set (S3 k)))ᗮ) :
 volume {y:S1 k | ⟪U m,rC (U i) (U l) t+g y⟫=t}=0:=by
 let G:S1 k :=
  (WithLp.equiv 2 (Fin (k+1)->I)).symm fun r=>⟪U m,g (single r 1)⟫
 have B:∀ y:S1 k,⟪G,y⟫=⟪U m,g y⟫:=fun y=>by
  have Q:y=∑ r:Fin (k+1),y r•single r (1:I):=by ext r;simp[Pi.single_apply]
  conv_rhs=>rw[Q,map_sum,inner_sum]
  rw[inner_apply];refine sCg rfl fun r _=>?_
  rw[map_smul,iSR,RCLike.inner_apply,cTr];rfl
 by_cases F:G=0
 . have H:U m∈span I ({U i,U l}:Set (S3 k)):=by
    rw[<-orthogonal_orthogonal (span I ({U i,U l}:Set (S3 k))),mem_orthogonal];intro x O;rw[<-d] at O;obtain⟨y,rfl⟩:=O;change ⟪g y,U m⟫=0;rw[iComm,<-B,F,i0L]
   have J:⟪U m,rC (U i) (U l) t⟫≠t:=fun h =>
    no3U (w i) (w l) (w m) j
     (fun N=>z (e N)) (fun N=>A (e N)) H n h
   have K:{y:S1 k | ⟪U m,rC (U i) (U l) t+g y⟫=t}=∅:=(by ext y;simp only[mem_ofPred_eq,mem_empty_iff_false,iff_false,iAR];rw[<-B,F,i0L,aZ];exact J);rw[K,measure_empty]
 . have M:{y:S1 k | ⟪U m,rC (U i) (U l) t+g y⟫=t} ={y:S1 k | ⟪G,y⟫=t-⟪U m,rC (U i) (U l) t⟫}:=by
    ext y;simp only[mem_ofPred_eq,iAR,<-B];constructor <;> intro h <;> linarith
   rw[M];exact vHyp0 F _
lemma hcIl {l:F4 k} (d : |⟪P.U P.i,P.U l⟫| < 1) :
 let κl:=‖P.pbI (P.U l)‖
 let el:=κl⁻¹•P.pbI (P.U l)
 let hl:=P.t*(1-⟪P.U l,P.U P.i⟫)/κl
 P.t•P.U P.i+P.ii (hl•el)=rC (P.U P.i) (P.U l) P.t:=by
 intro κl el hl;have h1mc2:0<1-⟪P.U P.i,P.U l⟫^2:=(by have:=aLM d;nlinarith);have e:κl^2=1-⟪P.U P.i,P.U l⟫^2:=(by dsimp[κl];rw[P.nPbI2,P.hU l,oP]);have h:0<κl:=(by nlinarith[nNN (P.pbI (P.U l))]);have n:hl*κl⁻¹=P.t/(1+⟪P.U P.i,P.U l⟫):=(by dsimp[hl];rw[iComm (P.U P.i) (P.U l)];have j:1-⟪P.U P.i,P.U l⟫≠0:=(by have:=aLM d;linarith);have g:1+⟪P.U P.i,P.U l⟫≠0:=(by have:=aLM d;linarith);field_simp[h.ne',j,g];rw[e];ring);have w:P.t-P.t/(1+⟪P.U P.i,P.U l⟫)*⟪P.U P.i,P.U l⟫=P.t/(1+⟪P.U P.i,P.U l⟫):=(by have g:1+⟪P.U P.i,P.U l⟫≠0:=(by have:=aLM d;linarith);field_simp[g];ring);rw[map_smul];dsimp[el];rw[map_smul,P.iIPbI,sSm,n,smul_sub,sSm];dsimp[rC];rw[smul_add];have z:P.t•P.U P.i+((P.t/(1+⟪P.U P.i,P.U l⟫))•P.U l - (P.t/(1+⟪P.U P.i,P.U l⟫)*⟪P.U P.i,P.U l⟫)•P.U P.i) =(P.t-P.t/(1+⟪P.U P.i,P.U l⟫)*⟪P.U P.i,P.U l⟫)•P.U P.i +(P.t/(1+⟪P.U P.i,P.U l⟫))•P.U l:=(by module);rw[z,w]
lemma hiIlR {l:F4 k} (d : |⟪P.U P.i,P.U l⟫| < 1)
 (Q:S2 k ≃ₗᵢ[I] S2 k)
 (e:Q (single 0 1)=‖P.pbI (P.U l)‖⁻¹•P.pbI (P.U l)) :
 LinearMap.range (P.ii.comp (Q.toLinearIsometry.comp (eT (k+1)))).toLinearMap =(span I ({P.U P.i,P.U l}:Set (S3 k)))ᗮ:=by
 have h1mc2:0<1-⟪P.U P.i,P.U l⟫^2:=(by have:=aLM d;nlinarith);have w:‖P.pbI (P.U l)‖^2=1-⟪P.U P.i,P.U l⟫^2:=(by rw[P.nPbI2,P.hU l,oP]);have A:0<‖P.pbI (P.U l)‖:=(by nlinarith[nNN (P.pbI (P.U l))]);apply eq_of_le_of_finrank_eq
 . rintro _ ⟨y,rfl⟩;rw[mem_orthogonal];intro v hv;refine span_induction (fun z S=>?_) (by simp)
    (fun a b _ _ G T=>by rw[iAL,G,T,aZ])
    (fun r a _ G=>by rw[iSL,G,m0]) hv
   rcases S with rfl | rfl;{exact P.hiUi _};{change ⟪P.U l,P.ii (Q (eT (k+1) y))⟫=0;rw[<-P.inPbI];have n:P.pbI (P.U l)=‖P.pbI (P.U l)‖•Q (single 0 1):=(by rw[e,sSm,mIC A.ne',one_smul]);rw[n,iSL,Q.inner_map_map,inner_single_left];simp[eT,sf0]}
 . rw[finrank_range_of_inj (P.ii.comp (Q.toLinearIsometry.comp (eT (k+1)))).injective,fES];have K:=fAFO (span I ({P.U P.i,P.U l}:Set (S3 k)));rw[fES] at K;have B:LinearIndependent I ![P.U P.i,P.U l]:=(by rw[Fintype.linearIndependent_iff];intro g hg;rw[Fin.sum_univ_two] at hg;simp only[Matrix.cons_val_zero,Matrix.cons_val_one] at hg;have M:⟪P.U P.i,g 0•P.U P.i+g 1•P.U l⟫=0:=(by rw[hg,inner_zero_right]);have H:⟪P.U l,g 0•P.U P.i+g 1•P.U l⟫=0:=(by rw[hg,inner_zero_right]);rw[iAR,iSR,iSR,iSelf,P.hU P.i] at M;rw[iAR,iSR,iSR,iSelf,P.hU l,iComm (P.U P.i) (P.U l)] at H;have N:g 1=0:=(by have j:g 0=-(g 1*⟪P.U P.i,P.U l⟫):=(by linarith);rw[j] at H;have F:(1-⟪P.U P.i,P.U l⟫^2)*g 1=0:=(by linarith);exact(mul_eq_zero.mp F).resolve_left h1mc2.ne');have O:g 0=0:=(by nlinarith);intro a;fin_cases a <;> assumption);have h:Set.range ![P.U P.i,P.U l]=({P.U P.i,P.U l}:Set (S3 k)):=(by ext x;simp;tauto);have J:finrank I (span I ({P.U P.i,P.U l}:Set (S3 k)))=2:=(by rw[<-h,finrank_span_eq_card B,card_fin]);omega
def swap:Chart k where
 t:=P.t
 ht0:=P.ht0
 ht1:=P.ht1
 U:=P.U
 hU:=P.hU
 hUinj:=P.hUinj
 i:=P.j
 j:=P.i
 hij:=P.hij.symm
 hc_abs:=by rw[iComm];exact P.hc_abs
 ir:=P.ir
 hι_i:=P.hι_j
 hι_j:=P.hι_i
lemma swap_c:P.swap.c=P.c:=iComm _ _
lemma swap_κ:P.swap.κ=P.κ:=by simp[κ,P.swap_c]
lemma swap_p:P.swap.p=P.p:=by change rC (P.U P.j) (P.U P.i) P.t=rC (P.U P.i) (P.U P.j) P.t;dsimp[rC];rw[iComm,add_comm (P.U P.j)]
lemma swap_μ_proj:P.swap.uP=P.uP:=by unfold uP pD;simp only[P.swap_κ]
lemma swap_δ (l:F4 k):P.swap.δ l=-P.δ l:=by change (⟪P.U P.j,P.U l⟫-⟪P.U P.i,P.U l⟫)/(1-P.swap.c)=-((⟪P.U P.i,P.U l⟫-⟪P.U P.j,P.U l⟫)/(1-P.c));rw[P.swap_c];ring
lemma swXEq (z:S2 k) :
 P.swap.Xa z=P.Xa z-(1/(1-P.c))•(P.U P.i-P.U P.j):=by
 unfold Xa;rw[P.swap_κ,P.swap_p]
 have e:(1/P.κ)•P.swap.w0=(1/P.κ)•P.w0-(1/(1-P.c))•(P.U P.i-P.U P.j):=by
  change (1/P.κ)•(P.swap.κ⁻¹•(P.swap.c•P.U P.j-P.U P.i)) =(1/P.κ)•(P.κ⁻¹•(P.c•P.U P.i-P.U P.j))-(1/(1-P.c))•(P.U P.i-P.U P.j);rw[P.swap_κ,P.swap_c,sSm,sSm];have d:1/P.κ*P.κ⁻¹=1/(1-P.c^2):=(by rw[<-P.hκ2,sq];field_simp[P.hκP.ne']);rw[d];have h:(1:I)/(1-P.c^2)*P.c-1/(1-P.c)=-(1/(1-P.c^2)):=(by have g:1-P.c^2=(1-P.c)*(1+P.c):=(by ring);rw[g];field_simp[P.h1mc.ne',P.h1pc.ne'];ring);have l:-(1/(1-P.c^2))+1/(1-P.c)=1/(1-P.c^2)*P.c:=by linarith
  calc (1/(1-P.c^2))•(P.c•P.U P.j-P.U P.i)
    = (1/(1-P.c^2)*P.c)•P.U P.j-(1/(1-P.c^2))•P.U P.i:=by module
    _ = (-(1/(1-P.c^2))+1/(1-P.c))•P.U P.j +(1/(1-P.c^2)*P.c-1/(1-P.c))•P.U P.i:=by rw[h,l];module
    _ = _:=by module
 change (1/P.κ)•P.swap.w0+z 0•P.p+P.ir (sf (k+1) z).2=_;rw[e];abel
lemma swNX (z:S2 k):‖P.swap.Xa z‖=‖P.Xa z‖:=by have g:‖P.swap.Xa z‖^2=‖P.Xa z‖^2:=(by rw[P.swXEq,nS2,nSmul,aOP (dPs one_pos P.h1mc)];have d:‖P.U P.i-P.U P.j‖^2=2*(1-P.c):=(by rw[nS2,P.hU P.i,P.hU P.j];change 1^2-2*P.c+1^2=_;ring);have e:⟪P.Xa z,P.U P.i-P.U P.j⟫=1:=(by rw[iComm,iSuL];have hi:⟪P.U P.i,P.Xa z⟫=P.t*z 0:=(by rw[Xa,iAR,iAR,iSR,iSR,P.hUiw0,P.hUip,P.hι_i];ring);have h:⟪P.U P.j,P.Xa z⟫=P.t*z 0-1:=(by rw[Xa,iAR,iAR,iSR,iSR,P.hUjw0,P.hUjp,P.hι_j];field_simp[P.hκP.ne'];ring);linarith);rw[iSR,e,mul_pow,d];field_simp[P.h1mc.ne'];ring);nlinarith[nNN (P.swap.Xa z),nNN (P.Xa z)]
lemma swKs:P.swap.Ks=P.Ks:=by ext z;simp only[Ks,mem_ofPred_eq,P.swNX]
lemma swap_ℓ (l:F4 k) (z:S2 k):P.swap.ll l z=P.ll l z+P.δ l:=by change P.t*z 0-⟪P.U l,P.swap.Xa z⟫=P.t*z 0-⟪P.U l,P.Xa z⟫+P.δ l;rw[P.swXEq,iSuR,iSR,iSuR,iComm (P.U P.i) (P.U l),iComm (P.U P.j) (P.U l)];dsimp[δ];ring
lemma swap_C (d:I):P.swap.C d=P.C (1-d):=by
 ext z;have e:(uE P.j).erase P.i=(uE P.i).erase P.j :=Finset.erase_right_comm;change (z∈P.swap.Ks/\∀ l∈(uE P.j).erase P.i,0<=P.swap.ll l z+d*P.swap.δ l) ↔(z∈P.Ks/\∀ l∈(uE P.i).erase P.j,0<=P.ll l z+(1-d)*P.δ l);rw[P.swKs,e];refine and_congr_right fun _=>forall₂_congr fun l _=>?_
 rw[P.swap_ℓ,P.swap_δ];have h:P.ll l z+P.δ l+d*-P.δ l=P.ll l z+(1-d)*P.δ l:=(by ring);rw[h]
lemma swRMC
 (e:∀ d,0<=d->d<=1->P.uP ((P.C d \ P.C 0)∪(P.C 0 \ P.C d))<⊤)
 {d:I} (g:0<=d) (h:d<=1) :
 P.swap.rM (P.swap.C d)=P.rM (P.C (1-d))-P.rM (P.C 1):=by
 have j:=P.clC
 have l:∀ α,0<=α->α<=1 -> Integrable (fun z=>(P.C α).indicator (fun _=>(1:I)) z-(P.C 0).indicator (fun _=>(1:I)) z) P.uP:=by
  intro α A B;have H:MS ((P.C α \ P.C 0)∪(P.C 0 \ P.C α)) :=((j α).measurableSet.diff (j 0).measurableSet).union
   ((j 0).measurableSet.diff (j α).measurableSet)
  have F:Integrable (((P.C α \ P.C 0)∪(P.C 0 \ P.C α)).indicator (fun _=>(1:I))) P.uP :=(iII H).mpr (iOC (e α A B).ne);refine Integrable.mono' F
   ((aSM.indicator (j α).measurableSet).sub (aSM.indicator (j 0).measurableSet))
   (evF fun z=>?_)
  by_cases n:z∈P.C α <;> by_cases w:z∈P.C 0
  . simp[n,w]
  . have G:z∈(P.C α \ P.C 0)∪(P.C 0 \ P.C α):=Or.inl ⟨n,w⟩;rw[inM n,inN w,inM G];norm_num
  . have G:z∈(P.C α \ P.C 0)∪(P.C 0 \ P.C α):=Or.inr ⟨w,n⟩;rw[inN n,inM w,inM G];norm_num
  . simp[n,w]
 dsimp[rM];rw[P.swap_μ_proj,P.swap_C d,P.swap_C 0,sZ,<- integral_sub (l (1-d) (by linarith) (by linarith)) (l 1 zL1 le_rfl)];congr 1;ext z;ring
lemma μPCTP {L:I} (d:0<L) (e:I) :
 P.uP (P.C e∩{z:S2 k | z 0<=L}) =∫⁻ y in {y:S2 k | ‖y‖<=sqrt (1-P.t^2)/\L⁻¹<=P.s0+P.κ*y 0 /\ ∀ l∈(uE P.i).erase P.j,⟪P.pbI (P.U l),y⟫<=P.t*(1-⟪P.U l,P.U P.i⟫)+e*P.δ l*(P.s0+P.κ*y 0)},ofReal (P.s0+P.κ*y 0)⁻¹:=by
 have G:=P.clC;have B:=@pILint k P.s0 P.κ P.hκP;let M:I:=sqrt (1-P.t^2);have T:0<M:=sqrt_pos.mpr (by nlinarith[P.ht0,P.ht1]);have F:M^2=1-P.t^2:=sq_sqrt (by nlinarith[P.ht0,P.ht1]);have Z:Mb fun z:S2 k=>z 0:=(PiLp.continuous_apply 2 _ 0).measurable;have Q:MS (P.C e∩{z | z 0<=L}) :=(G e).measurableSet.inter (mSL Z msC)
 have N:P.uP (P.C e∩{z | z 0<=L}) =∫⁻ z in P.C e∩{z | z 0<=L},ofReal (P.κ⁻¹*((z 0)^(k+2))⁻¹):=by
  rw[uP,withDensity_apply _ Q];refine setLIntegral_congr_fun Q fun z hz=>?_
  unfold pD;rw[if_pos hz.1.1.1]
 rw[N,<-B Q (fun z hz=>hz.1.1.1)];congr 1;congr 1;ext y;constructor;{rintro⟨z,⟨⟨⟨A,hzX⟩,hwalls⟩,hzL⟩,rfl⟩;have X:P.s0+P.κ*(pI P.s0 P.κ z) 0=(z 0)⁻¹:=(by dsimp[pI];rw[sf0];field_simp[P.hκP.ne',A.ne'];ring);have w:=P.hXpI A.ne';have K:‖pI P.s0 P.κ z‖<=M:=(by have q0:P.t^2+‖pI P.s0 P.κ z‖^2<=1:=(by have h1:‖P.t•P.U P.i+P.ii (pI P.s0 P.κ z)‖^2=P.t^2+‖pI P.s0 P.κ z‖^2:=(by rw[nA2,iSL,P.hiUi,m0,m0,aZ,nSmul,P.hU P.i,m1,sqA,P.ii.norm_map]);rw[<-h1,w,nSmul,aOP (iP A)];have q1:(z 0)⁻¹*‖P.Xa z‖<=1:=(inv_mul_le_one₀ A).mpr hzX;nlinarith[mNN (iP A).le (nNN (P.Xa z))]);nlinarith[nNN (pI P.s0 P.κ z),T,F]);refine⟨K,?_,fun l hl=>?_⟩;{rw[X];exact inv_anti₀ A hzL};{have J:=hwalls l hl;dsimp[ll] at J;have S:⟪P.pbI (P.U l),pI P.s0 P.κ z⟫=(z 0)⁻¹*⟪P.U l,P.Xa z⟫-P.t*⟪P.U l,P.U P.i⟫:=(by rw[P.inPbI];have:=cA (fun v=>⟪P.U l,v⟫) w;rw[iAR,iSR,iSR] at this;linarith);rw[S,X];have Y:=mML J (iP A).le;have:(z 0)⁻¹*(P.t*z 0-⟪P.U l,P.Xa z⟫+e*P.δ l) =P.t-(z 0)⁻¹*⟪P.U l,P.Xa z⟫+e*P.δ l*(z 0)⁻¹:=(by field_simp[A.ne']);linarith}}
 . rintro⟨hyR,hyL,hwalls⟩;have h:0<P.s0+P.κ*y 0:=lLL (iP d) hyL;let z:=pF P.s0 P.κ y;have A:z 0=(P.s0+P.κ*y 0)⁻¹:=(by dsimp[z,pF];rw[sf0,one_div]);have g:0<z 0:=A.symm ▸ iP h;have n:pI P.s0 P.κ z=y:=by ext m;refine Fin.cases ?_ ?_ m;{dsimp[pI,z,pF];rw[sf0,sf0];field_simp[h.ne',P.hκP.ne'];ring};{intro r;dsimp[pI,z,pF];rw[sfS,sf0,PiLp.smul_apply,sEM,(sf (k+1)).apply_symm_apply,PiLp.smul_apply,sEM,sf2];field_simp[h.ne']}
   refine⟨z,⟨⟨⟨g,?_⟩,?_⟩,?_⟩,n⟩;{have w:=P.hXpI g.ne';rw[n] at w;have H:‖P.t•P.U P.i+P.ii y‖<=1:=(by have q0:‖P.t•P.U P.i+P.ii y‖^2=P.t^2+‖y‖^2:=(by rw[nA2,iSL,P.hiUi,m0,m0,aZ,nSmul,P.hU P.i,m1,sqA,P.ii.norm_map]);have q2:‖y‖^2<=M^2:=pow_le_pow_left₀ (nNN _) hyR 2;nlinarith[nNN (P.t•P.U P.i+P.ii y),F]);rw[w,nSmul,aOP (iP g)] at H;exact(inv_mul_le_one₀ g).mp H};{intro l hl;have J:=hwalls l hl;have w:=P.hXpI g.ne';rw[n] at w;have S:⟪P.pbI (P.U l),y⟫=(z 0)⁻¹*⟪P.U l,P.Xa z⟫-P.t*⟪P.U l,P.U P.i⟫:=(by rw[P.inPbI];have:=cA (fun v=>⟪P.U l,v⟫) w;rw[iAR,iSR,iSR] at this;linarith);rw[S] at J;dsimp[ll];have O:P.s0+P.κ*y 0=(z 0)⁻¹:=(by rw[A,inv_inv]);rw[O] at J;have Y:=mML J g.le;have h1:z 0*((z 0)⁻¹*⟪P.U l,P.Xa z⟫-P.t*⟪P.U l,P.U P.i⟫) =⟪P.U l,P.Xa z⟫-z 0*(P.t*⟪P.U l,P.U P.i⟫):=(by field_simp[g.ne']);have h2:z 0*(P.t*(1-⟪P.U l,P.U P.i⟫)+e*P.δ l*(z 0)⁻¹) =P.t*z 0-z 0*(P.t*⟪P.U l,P.U P.i⟫)+e*P.δ l:=(by field_simp[g.ne']);linarith}
   . show z 0<=L;rw[A];exact(inv_le_iff_one_le_mul₀ h).mpr
      (by have:=mML hyL d.le;rwa[mIC d.ne'] at this)
lemma rMTB
 {j:I} (n:0<=j)
 (e:∀ (d L:I),0<=d->0<L -> P.uP (((P.C d \ P.C 0)∪(P.C 0 \ P.C d))∩{z:S2 k | L<=z 0}) <=ofReal (j*(d/L)))
 {d L:I} (w:0<=d) (l:0<L) :
 |P.rM (P.C d)-((P.uP (P.C d∩{z:S2 k | z 0<=L})).toReal - (P.uP (P.C 0∩{z:S2 k | z 0<=L})).toReal)|<=j*(d/L):=by
 have A:=P.clC;have J:=P.uPKF;have q6:Mb fun z:S2 k=>z 0:=(PiLp.continuous_apply 2 _ 0).measurable;let B:Set (S2 k):={z | z 0<=L};have T:MS B:=mSL q6 msC;let F:Set (S2 k):=(P.C d \ P.C 0)∪(P.C 0 \ P.C d);have H:MS F :=((A d).measurableSet.diff (A 0).measurableSet).union
    ((A 0).measurableSet.diff (A d).measurableSet)
 have K:P.uP F<⊤:=by
  have q7:F⊆(P.Ks∩{z | z 0<=L})∪(F∩{z | L<=z 0}):=by intro z hz;by_cases q4:z 0<=L;{left;refine⟨?_,q4⟩;rcases hz with⟨U,_⟩ | ⟨U,_⟩ <;> exact U.1};{right;exact ⟨hz,le_of_not_ge q4⟩}
  calc P.uP F<=P.uP ((P.Ks∩{z | z 0<=L})∪(F∩{z | L<=z 0})):=mMn q7
    _ <=P.uP (P.Ks∩{z | z 0<=L})+P.uP (F∩{z | L<=z 0}):=measure_union_le _ _
    _ < ⊤:=add_lt_top.mpr ⟨J L,lLe (e d L w l) ofReal_lt_top⟩
 let g:S2 k->I:=fun z =>
  (P.C d).indicator (fun _=>(1:I)) z-(P.C 0).indicator (fun _=>(1:I)) z
 have Y:Integrable (F.indicator (fun _=>(1:I))) P.uP :=(iII H).mpr (iOC K.ne)
 have O:∀ z,‖g z‖<=F.indicator (fun _=>(1:I)) z:=fun z=>by
  dsimp[g,F];by_cases U:z∈P.C d <;> by_cases Z:z∈P.C 0
  . simp[U,Z]
  . have hm:z∈(P.C d \ P.C 0)∪(P.C 0 \ P.C d):=Or.inl ⟨U,Z⟩;rw[inM U,inN Z,inM hm];norm_num
  . have hm:z∈(P.C d \ P.C 0)∪(P.C 0 \ P.C d):=Or.inr ⟨Z,U⟩;rw[inN U,inM Z,inM hm];norm_num
  . simp[U,Z]
 have G:Integrable g P.uP :=Integrable.mono' Y ((aSM.indicator (A d).measurableSet).sub (aSM.indicator (A 0).measurableSet)) (evF O)
 have q0:(P.uP (P.C d∩B)).toReal-(P.uP (P.C 0∩B)).toReal =∫ z,B.indicator g z ∂P.uP:=by
  have q1:P.uP (P.C d∩B)≠⊤ :=(lLe (mMn (inter_subset_inter_left B fun _ hz=>hz.1)) (J L)).ne;have q2:P.uP (P.C 0∩B)≠⊤ :=(lLe (mMn (inter_subset_inter_left B fun _ hz=>hz.1)) (J L)).ne;have U:(P.uP (P.C d∩B)).toReal=∫ z,(P.C d∩B).indicator (fun _=>(1:I)) z ∂P.uP:=(by rw[iIC _ ((A d).measurableSet.inter T),sEM,m1,mRD]);have Z:(P.uP (P.C 0∩B)).toReal=∫ z,(P.C 0∩B).indicator (fun _=>(1:I)) z ∂P.uP:=(by rw[iIC _ ((A 0).measurableSet.inter T),sEM,m1,mRD]);rw[U,Z,<-integral_sub ((iII ((A d).measurableSet.inter T)).mpr (iOC q1)) ((iII ((A 0).measurableSet.inter T)).mpr (iOC q2))];refine integral_congr_ae (evF fun z=>?_)
  dsimp[g];by_cases N:z∈B
  . rw[inM N]
    by_cases U:z∈P.C d <;> by_cases Z:z∈P.C 0 <;> simp[U,Z,N]
  . rw[inN N];simp[N]
 have X:P.rM (P.C d)-((P.uP (P.C d∩B)).toReal-(P.uP (P.C 0∩B)).toReal) =∫ z,(g z-B.indicator g z) ∂P.uP:=(by dsimp[rM];rw[q0,<-integral_sub G (G.indicator T)]);rw[X];have M:MS (F∩{z | L<=z 0}) :=H.inter (mSL msC q6);have Q:P.uP (F∩{z | L<=z 0})≠⊤ :=(lLe (e d L w l) ofReal_lt_top).ne;have S:Integrable ((F∩{z | L<=z 0}).indicator (fun _=>(1:I))) P.uP :=(iII M).mpr (iOC Q)
 have q3:∀ z,‖g z-B.indicator g z‖<=(F∩{z | L<=z 0}).indicator (fun _=>(1:I)) z:=fun z=>by
  by_cases N:z∈B;{rw[inM N,sS,norm_zero];exact indicator_nonneg (fun _ _=>zL1) z}
  . rw[inN N,sZ];have q4:L<=z 0:=le_of_not_ge N
    by_cases q5:z∈F;{have hm:z∈F∩{z | L<=z 0}:=⟨q5,q4⟩;rw[inM hm];have:=O z;rwa[inM q5] at this};{have:=O z;rw[inN q5] at this;rw[inN (fun h=>q5 h.1)];exact this}
 calc |∫ z,(g z-B.indicator g z) ∂P.uP|
   <= ∫ z,‖g z-B.indicator g z‖ ∂P.uP:=by rw[<-rNA];exact norm_integral_le_integral_norm _
   _ <=∫ z,(F∩{z | L<=z 0}).indicator (fun _=>(1:I)) z ∂P.uP :=integral_mono (G.sub (G.indicator T)).norm S q3
   _ = (P.uP (F∩{z | L<=z 0})).toReal:=by rw[iIC _ M,sEM,m1,mRD]
   _ <=j*(d/L):=by have:=toReal_mono ofReal_ne_top (e d L w l);rwa[tRoR (mNN n (div_nonneg w l.le))] at this
lemma rMDLW
 {l:F4 k} (e:l∈(uE P.i).erase P.j) (d : |⟪P.U P.i,P.U l⟫| < 1)
 (Q:S2 k ≃ₗᵢ[I] S2 k)
 (g:Q (single 0 1)=‖P.pbI (P.U l)‖⁻¹•P.pbI (P.U l)) :
 let S_idx:=(uE P.i).erase P.j
 let Rad:=sqrt (1-P.t^2)
 let κl:=‖P.pbI (P.U l)‖
 let el:=κl⁻¹•P.pbI (P.U l)
 let hl_val:=P.t*(1-⟪P.U l,P.U P.i⟫)/κl
 Tendsto (fun L:I=>κl⁻¹*(volume {y:S1 k |
  ‖hl_val•el+Q (eT (k+1) y)‖<Rad /\
  L⁻¹<P.s0+P.κ*(hl_val•el+Q (eT (k+1) y)) 0 /\
  ∀ m:F4 k,⟪if m∈S_idx/\m≠l then P.pbI (P.U m) else 0,hl_val•el+Q (eT (k+1) y)⟫ <= if m∈S_idx/\m≠l then P.t*(1-⟪P.U m,P.U P.i⟫) else 1}).toReal)
  atTop (𝓝 (W P.U P.t P.i l)):=by
 intro S_idx Rad κl el hl_val;have q1:=@vHyp0 k;have qs:∀ {u₁ u₂ u₃:S3 k},‖u₁‖=1->‖u₂‖=1->‖u₃‖=1 -> |⟪u₁,u₂⟫| < 1 -> u₃≠u₁->u₃≠u₂->u₃∈span I ({u₁,u₂}:Set (S3 k)) -> ⟪u₃,rC u₁ u₂ P.t⟫=P.t->False := fun q6 q7 q8 d qp qq qr hp=>no3U q6 q7 q8 d qp qq qr P.ht0 hp;have X:∀ l:F4 k,l≠P.i -> |⟪P.U P.i,P.U l⟫| < 1 -> ∀ (w:S1 k →ₗᵢ[I] S3 k),LinearMap.range w.toLinearMap=(span I ({P.U P.i,P.U l}:Set (S3 k)))ᗮ -> W P.U P.t P.i l=(volume (w ⁻¹' {x:S3 k | rC (P.U P.i) (P.U l) P.t+x∈plP P.U P.t /\ ‖rC (P.U P.i) (P.U l) P.t+x‖<1})).toReal/sqrt (1-⟪P.U P.i,P.U l⟫^2) := fun l q2 d w hr=>(by rw[W_eq_W_off P.U P.t q2.symm];dsimp[W_off];rw[if_pos d,rAEq (P.hU P.i) (P.hU l) d w hr];rfl);have qi:l≠P.j:=nME e;have q2:l≠P.i:=nME (mem_of_mem_erase e);have q9:0<Rad:=sqrt_pos.mpr (by nlinarith[P.ht0,P.ht1]);have F:Rad^2=1-P.t^2:=sq_sqrt (by nlinarith[P.ht0,P.ht1]);have J:κl=sqrt (1-⟪P.U P.i,P.U l⟫^2):=(by dsimp[κl];rw[<-sqrt_sq (nNN _),P.nPbI2,P.hU l,oP]);let w:S1 k →ₗᵢ[I] S3 k:=P.ii.comp (Q.toLinearIsometry.comp (eT (k+1)));have hcIl:P.t•P.U P.i+P.ii (hl_val•el)=rC (P.U P.i) (P.U l) P.t:=P.hcIl d;have hiIlR:LinearMap.range w.toLinearMap =(span I ({P.U P.i,P.U l}:Set (S3 k)))ᗮ:=P.hiIlR d Q g
 let z:Set (S1 k) :=
  w ⁻¹' {x:S3 k | rC (P.U P.i) (P.U l) P.t+x∈plP P.U P.t /\ ‖rC (P.U P.i) (P.U l) P.t+x‖<1}
 let B:I->Set (S1 k):=fun L =>
  {y:S1 k | ‖hl_val•el+Q (eT (k+1) y)‖<Rad /\ L⁻¹<P.s0+P.κ*(hl_val•el+Q (eT (k+1) y)) 0 /\ ∀ m:F4 k,⟪if m∈S_idx/\m≠l then P.pbI (P.U m) else 0,hl_val•el+Q (eT (k+1) y)⟫ <= if m∈S_idx/\m≠l then P.t*(1-⟪P.U m,P.U P.i⟫) else 1}
 have G:∀ L:I,0<L -> B L=z∩{y:S1 k | L⁻¹<P.t-⟪P.U P.j,rC (P.U P.i) (P.U l) P.t+w y⟫}:=by
  intro L q4;ext y;have N:rC (P.U P.i) (P.U l) P.t+w y =P.t•P.U P.i+P.ii (hl_val•el+Q (eT (k+1) y)):=(by rw[map_add,<-add_assoc,hcIl];rfl);have qa:P.s0+P.κ*(hl_val•el+Q (eT (k+1) y)) 0 =P.t-⟪P.U P.j,rC (P.U P.i) (P.U l) P.t+w y⟫:=by rw[P.hsIn,N]
  have K:‖hl_val•el+Q (eT (k+1) y)‖<Rad ↔‖rC (P.U P.i) (P.U l) P.t+w y‖<1:=by
   have qj:‖rC (P.U P.i) (P.U l) P.t+w y‖^2 =P.t^2+‖hl_val•el+Q (eT (k+1) y)‖^2:=(by rw[N,nA2,iSL,P.hiUi,m0,m0,aZ,nSmul,P.hU P.i,m1,sqA,P.ii.norm_map]);constructor <;> intro h
   . have h2:=pow_lt_pow_left₀ h (nNN _) tN0;rw[F] at h2;nlinarith[nNN (rC (P.U P.i) (P.U l) P.t+w y)]
   . have h2:=pow_lt_pow_left₀ h (nNN _) tN0;rw[qj,oP] at h2;nlinarith[nNN (hl_val•el+Q (eT (k+1) y)),q9,F]
  have qb:⟪P.U P.i,rC (P.U P.i) (P.U l) P.t+w y⟫=P.t:=(by have h1:⟪P.U P.i,w y⟫=0:=P.hiUi _;rw[iAR,h1,aZ,rC,iSR,iAR,iSelf,P.hU P.i,oP];exact div_mul_cancel₀ P.t (by have:=aLM d;linarith));have qc:⟪P.U l,rC (P.U P.i) (P.U l) P.t+w y⟫=P.t:=(by have h1:⟪P.U l,w y⟫=0:=(by have O:w y∈LinearMap.range w.toLinearMap:=⟨y,rfl⟩;rw[hiIlR,mem_orthogonal] at O;exact O (P.U l) (subset_span (Or.inr rfl)));rw[iAR,h1,aZ,rC,iSR,iAR,iSelf,P.hU l,oP,iComm (P.U P.i) (P.U l),add_comm ⟪P.U P.i,P.U l⟫ 1];exact div_mul_cancel₀ P.t (by have:=aLM d;linarith));simp only[B,z,mem_inter_iff,mem_preimage,plP,mem_ofPred_eq,qa,K];constructor
  . rintro⟨hR,hLgt,hwalls⟩;refine⟨⟨fun m=>?_,hR⟩,hLgt⟩
    by_cases qf:m=P.i;{subst qf;linarith[qb]}
    . by_cases qg:m=P.j
      . subst qg;linarith[iP q4]
      . by_cases qh:m=l
        . subst qh;linarith[qc]
        . have qd:m∈S_idx/\m≠l :=⟨mEr ⟨qg,mEr ⟨qf,fMU m⟩⟩,qh⟩;have h1:=hwalls m;rw[if_pos qd,if_pos qd,P.inPbI] at h1;rw[N,iAR,iSR];linarith
  . rintro⟨⟨hpoly,hR⟩,hLgt⟩;refine⟨hR,hLgt,fun m=>?_⟩
    by_cases O:m∈S_idx/\m≠l;{rw[if_pos O,if_pos O,P.inPbI];have h1:=hpoly m;rw[N,iAR,iSR] at h1;linarith};{rw[if_neg O,if_neg O,i0L];exact zL1}
 have A:MS z:=by
  have qk:z={y:S1 k | ‖rC (P.U P.i) (P.U l) P.t+w y‖<1} ∩⋂ m:F4 k,{y:S1 k | ⟪P.U m,rC (P.U P.i) (P.U l) P.t+w y⟫<=P.t}:=(by ext y;simp only[z,plP,mem_preimage,mem_inter_iff,mem_iInter,mem_ofPred_eq];tauto);rw[qk];exact(mSLt (ctC.add w.continuous).norm.measurable msC).inter
   (MeasurableSet.iInter fun m =>
    mSL (ctC.inner (ctC.add w.continuous)).measurable msC)
 have M:volume z≠⊤:=by
  have qe:z⊆cB (0:S1 k) (‖rC (P.U P.i) (P.U l) P.t‖+1):=by
   intro y hy;rw[mCB,d0R,<-w.norm_map]
   have h1:‖w y‖<=‖rC (P.U P.i) (P.U l) P.t+w y‖+‖rC (P.U P.i) (P.U l) P.t‖:=by
    calc ‖w y‖=‖(rC (P.U P.i) (P.U l) P.t+w y)-rC (P.U P.i) (P.U l) P.t‖:=by congr 1;abel
      _ <=_:=norm_sub_le _ _
   linarith[hy.2]
  exact(lLe (mMn qe) (measure_closedBall_lt_top (x:=(0:S1 k)) (r:=_))).ne
 have Y:volume {y:S1 k | ⟪P.U P.j,rC (P.U P.i) (P.U l) P.t+w y⟫=P.t}=0 :=vIW0 P.ht0 P.hU P.hUinj d P.hij.symm qi.symm w hiIlR
 have S:Tendsto (fun L:I=>(volume (B L)).toReal) atTop (𝓝 (volume z).toReal):=by
  rw[tendsto_iff_seq_tendsto];intro u hu_top;have Z:∀ᶠ n in atTop,0<u n:=hu_top.eventually (Ioi_mem_atTop 0);have q3:(volume z).toReal=∫ y:S1 k,z.indicator (fun _=>(1:I)) y:=(by rw[iIC _ A,sEM,m1,mRD]);rw[q3];have H:Integrable (z.indicator (fun _=>(1:I))) volume :=(iII A).mpr (iOC M)
  let Fn:ℕ->S1 k->I:=fun n =>
   (z∩{y:S1 k | (u n)⁻¹<P.t-⟪P.U P.j,rC (P.U P.i) (P.U l) P.t+w y⟫}).indicator (fun _=>(1:I))
  have T:Tendsto (fun n=>∫ y:S1 k,Fn n y) atTop
   (𝓝 (∫ y:S1 k,z.indicator (fun _=>(1:I)) y)):=by
   refine tendsto_integral_of_dominated_convergence (bound:=z.indicator (fun _=>(1:I))) ?_ H ?_ ?_
   . intro n;have O:MS (z∩{y | (u n)⁻¹<P.t-⟪P.U P.j,rC (P.U P.i) (P.U l) P.t+w y⟫}) :=A.inter (mSLt msC (msC.sub (ctC.inner (ctC.add w.continuous)).measurable));exact aSM.indicator O
   . intro n;refine evF fun y=>?_
     dsimp[Fn];by_cases hy:y∈z
     . rw[inM hy]
       by_cases h2:y∈z∩{y | (u n)⁻¹<P.t-⟪P.U P.j,rC (P.U P.i) (P.U l) P.t+w y⟫};{rw[inM h2];norm_num};{rw[inN h2];norm_num}
     . rw[inN hy,inN (fun h=>hy h.1)];norm_num
   . have qm:∀ᵐ y:S1 k,⟪P.U P.j,rC (P.U P.i) (P.U l) P.t+w y⟫≠P.t:=by
      rw[ae_iff];simpa using Y
     filter_upwards [qm] with y q5
     by_cases hy:y∈z
     . rw[inM hy];have q0:0<P.t-⟪P.U P.j,rC (P.U P.i) (P.U l) P.t+w y⟫ :=sP (lLN (hy.1 P.j) q5);have qn:∀ᶠ n in atTop,(u n)⁻¹<P.t-⟪P.U P.j,rC (P.U P.i) (P.U l) P.t+w y⟫ :=(tendsto_inv_atTop_zero.comp hu_top).eventually (gt_mem_nhds q0);refine tCN.congr' (qn.mono fun n hn=>?_)
       have O:y∈z∩{y | (u n)⁻¹<P.t-⟪P.U P.j,rC (P.U P.i) (P.U l) P.t+w y⟫}:=⟨hy,hn⟩;exact(inM O (fun _=>(1:I))).symm
     . rw[inN hy];exact tCN.congr fun n=>(inN (fun h=>hy h.1) (fun _=>(1:I))).symm
  refine T.congr' (Z.mono fun n hn=>?_)
  dsimp only[comp_apply];rw[G (u n) hn];have O:MS (z∩{y | (u n)⁻¹<P.t-⟪P.U P.j,rC (P.U P.i) (P.U l) P.t+w y⟫}) :=A.inter (mSLt msC (msC.sub (ctC.inner (ctC.add w.continuous)).measurable));dsimp[Fn];rw[iIC _ O,sEM,m1,mRD]
 rw[X l q2 d w hiIlR,<-J,div_eq_inv_mul];exact S.const_mul κl⁻¹
lemma rMD0
 (e:∃ C_tot:I,0<=C_tot/\∀ (d L:I),0<=d->0<L -> P.uP (((P.C d \ P.C 0)∪(P.C 0 \ P.C d))∩{z:S2 k | L<=z 0}) <=ofReal (C_tot*(d/L)))
 (g:∑ l∈(uE P.i).erase P.j,P.δ l*W P.U P.t P.i l=W P.U P.t P.i P.j-W P.U P.t P.i P.i) :
 HasDerivWithinAt (fun d:I=>P.rM (P.C d)) (W P.U P.t P.i P.j-W P.U P.t P.i P.i) (Ici 0) 0:=by
 have q8:=@wwS1D k (k+4);have qb:=@hdTT;have qy:=@exLI1;have qj:=@vHyp0 k;have qk:=@vSph0 k;have qa0:∀ {u₁ u₂ u₃:S3 k},‖u₁‖=1->‖u₂‖=1->‖u₃‖=1 -> |⟪u₁,u₂⟫| < 1 -> u₃≠u₁->u₃≠u₂->u₃∈span I ({u₁,u₂}:Set (S3 k)) -> ⟪u₃,rC u₁ u₂ P.t⟫=P.t->False := fun pj pk pm J h31 h32 hsp hp=>no3U pj pk pm J h31 h32 hsp P.ht0 hp;have z0:∀ l:F4 k,⟪P.U P.i,P.U l⟫=-1->W P.U P.t P.i l=0:=fun l h=>(by have pz:P.i≠l:=fun he=>(by subst he;rw[iSelf,P.hU P.i,oP] at h;linarith);rw[W_eq_W_off P.U P.t pz];dsimp[W_off];rw[h,abs_neg,abs_one,if_neg (lt_irrefl _)]);let B:=(uE P.i).erase P.j;let K:I:=sqrt (1-P.t^2);have z1:0<K:=sqrt_pos.mpr (by nlinarith[P.ht0,P.ht1]);let s:S2 k->I:=fun y=>P.s0+P.κ*y 0;let A:F4 k->S2 k:=fun l=>P.pbI (P.U l);let F:F4 k->I:=fun l=>P.t*(1-⟪P.U l,P.U P.i⟫)
 let O:F4 k->I:=fun l =>
  if h:P.t-⟪P.U P.j,rC (P.U P.i) (P.U l) P.t⟫>0 then
   (P.t-⟪P.U P.j,rC (P.U P.i) (P.U l) P.t⟫)⁻¹ else 0
 let qg:I:=1+∑ l:F4 k,|O l|
 have qc:0<qg:=(by have:0<=∑ l:F4 k,|O l|:=sum_nonneg fun _ _=>abN _;dsimp[qg];linarith);have qm:∀ L:I,qg<L->∀ l:F4 k,L⁻¹≠P.t-⟪P.U P.j,rC (P.U P.i) (P.U l) P.t⟫:=by intro L hL l q5;have Z:0<L:=lt_trans qc hL;have w4:0<P.t-⟪P.U P.j,rC (P.U P.i) (P.U l) P.t⟫:=(by rw[<-q5];exact iP Z);have pp:O l=L:=(by dsimp[O];rw[if_pos w4,<-q5,inv_inv]);have pq : |O l|<=∑ m:F4 k,|O m| :=single_le_sum (fun m _=>abN (O m)) (fMU l);rw[pp,aOP Z] at pq;dsimp[qg] at hL;linarith
 have p7:∀ l:F4 k,∃ Q:S2 k ≃ₗᵢ[I] S2 k,(l∈B -> |⟪P.U P.i,P.U l⟫| < 1->Q (single 0 1)=‖A l‖⁻¹•A l):=by
  intro l
  by_cases hl:l∈B /\ |⟪P.U P.i,P.U l⟫| < 1
  . have qa:0<‖A l‖:=by
     have qn:‖A l‖^2=1-⟪P.U P.i,P.U l⟫^2:=(by dsimp[A];rw[P.nPbI2,P.hU l,oP]);have:=aLM hl.2;nlinarith[nNN (A l)]
    have z2:‖‖A l‖⁻¹•A l‖=1:=(by rw[nSmul,aOP (iP qa),iMC qa.ne']);obtain⟨Q,hQ⟩:=qy (by simp:‖single (0:Fin (k+2)) (1:I)‖=1) z2;exact ⟨Q,fun _ _=>hQ⟩
  . exact ⟨LinearIsometryEquiv.refl I (S2 k),fun h1 h2=>absurd ⟨h1,h2⟩ hl⟩
 choose X pw using p7
 let fL:I->I->I:=fun L d =>
  (P.uP (P.C d∩{z:S2 k | z 0<=L})).toReal -
  (P.uP (P.C 0∩{z:S2 k | z 0<=L})).toReal
 let q9:I->F4 k->I:=fun L l =>
  if h:l∈B /\ |⟪P.U P.i,P.U l⟫| < 1 then
   let M:=‖A l‖;let T:=M⁻¹•A l;let hl:=F l/M
   M⁻¹*(volume {y:S1 k | ‖hl•T+X l (eT (k+1) y)‖<K /\ L⁻¹<s (hl•T+X l (eT (k+1) y)) /\ ∀ m:F4 k,⟪if m∈B/\m≠l then A m else 0,hl•T+X l (eT (k+1) y)⟫ <= if m∈B/\m≠l then F m else 1}).toReal
  else 0
 let D:I->I:=fun L=>∑ l∈B,P.δ l*q9 L l;obtain⟨C_tot,qx,qt⟩:=e;refine qb (by dsimp[rM];simp) fL D (W P.U P.t P.i P.j-W P.U P.t P.i P.i) C_tot qg qx qc ?_ (fun _ _=>sS _) ?_
  (fun d L hθ hL=>P.rMTB qx qt hθ (lt_trans qc hL))
 ·
  intro L hL;have Z:0<L:=lt_trans qc hL
  let w:ℕ->I->Set (S2 k):=fun m d =>
   {y:S2 k | ‖y‖<=K/\L⁻¹<=s y /\ ∀ l∈B,⟪A l,y⟫<=F l+(if l.1<m then d*P.δ l*s y else 0)}
  have hS0:∀ d,w 0 d={y | ‖y‖<=K/\L⁻¹<=s y/\∀ l∈B,⟪A l,y⟫<=F l}:=fun d=>(by ext y;simp[w]);have p8:∀ d,w (k+4) d={y | ‖y‖<=K/\L⁻¹<=s y /\ ∀ l∈B,⟪A l,y⟫<=F l+d*P.δ l*s y}:=fun d=>by ext y;simp only[w,mem_ofPred_eq];exact and_congr_right fun _=>and_congr_right fun _=>forall₂_congr fun l _=>by rw[if_pos l.2]
  have p9:∀ l:F4 k,HasDerivWithinAt (fun d:I =>
   (∫⁻ y in w (l.1+1) d,ofReal (s y)⁻¹).toReal -
   (∫⁻ y in w l.1 d,ofReal (s y)⁻¹).toReal)
   (if l∈B then P.δ l*q9 L l else 0) (Ici 0) 0:=by
   intro l
   by_cases hl:l∈B
   . rw[if_pos hl];have pa:l≠P.i:=nME (mem_of_mem_erase hl)
     have z3 : |⟪P.U P.i,P.U l⟫|<=1:=by
      calc |⟪P.U P.i,P.U l⟫|<=‖P.U P.i‖*‖P.U l‖:=aRI _ _
        _ = 1:=by rw[P.hU P.i,P.hU l,m1]
     by_cases J : |⟪P.U P.i,P.U l⟫| < 1
     . set M:=‖A l‖;have qh:0<M:=(by have qn:M^2=1-⟪P.U P.i,P.U l⟫^2:=(by dsimp[M,A];rw[P.nPbI2,P.hU l,oP]);have:=aLM J;nlinarith[nNN (A l)]);let T:S2 k:=M⁻¹•A l;have pr:‖T‖=1:=(by dsimp[T];rw[nSmul,aOP (iP qh),iMC qh.ne']);let n:I:=F l/M;let z4:I:=P.δ l/M;let G:F4 k->S2 k:=fun m => if m∈B/\m≠l then A m else 0;let H:F4 k->I:=fun m => if m∈B/\m≠l then F m else 1;let S:F4 k->I:=fun m => if m∈B/\m.1<l.1 then P.δ m else 0;have qd:X l (single 0 1)=T:=pw l hl J
       let q0:S1 k →ₗᵢ[I] S3 k :=
        P.ii.comp ((X l).toLinearIsometry.comp (eT (k+1)))
       have hcIl:P.t•P.U P.i+P.ii (n•T)=rC (P.U P.i) (P.U l) P.t:=P.hcIl J;have hiIlR:LinearMap.range q0.toLinearMap =(span I ({P.U P.i,P.U l}:Set (S3 k)))ᗮ:=P.hiIlR J (X l) qd
       have qp:volume {y:S1 k | ‖n•T+X l (eT (k+1) y)‖=K}=0:=by
        have q1:∀ y:S1 k,‖n•T+X l (eT (k+1) y)‖^2=n^2+‖y‖^2:=fun y=>by rw[nA2,nSmul,pr,m1,sqA,(X l).norm_map,(eT (k+1)).norm_map,<-qd,iSL,(X l).inner_map_map,inner_single_left];simp[eT,sf0]
        by_cases pq:n^2<=K^2
        . have q5:{y:S1 k | ‖n•T+X l (eT (k+1) y)‖=K} ={y:S1 k | ‖y‖=sqrt (K^2-n^2)}:=by
           ext y;simp only[mem_ofPred_eq];constructor <;> intro h
           . have h2:‖y‖^2=K^2-n^2:=(by have:=q1 y;rw[h] at this;linarith);rw[<-sqrt_sq (nNN y),h2]
           . have h2:‖n•T+X l (eT (k+1) y)‖^2=K^2:=by
              rw[q1,h,sq_sqrt (by linarith)];ring
             nlinarith[nNN (n•T+X l (eT (k+1) y)),z1]
          rw[q5];exact qk _
        . have qi:{y:S1 k | ‖n•T+X l (eT (k+1) y)‖=K}=∅:=by
           ext y;simp only[mem_ofPred_eq,mem_empty_iff_false,iff_false];intro h;have:=q1 y;rw[h] at this;nlinarith[sq_nonneg ‖y‖]
          rw[qi,measure_empty]
       have z5:volume {y:S1 k | s (n•T+X l (eT (k+1) y))=L⁻¹}=0:=by
        let w5:S1 k :=
         (WithLp.equiv 2 (Fin (k+1)->I)).symm fun r=>⟪P.U P.j,q0 (single r 1)⟫
        have w6:∀ y:S1 k,⟪w5,y⟫=⟪P.U P.j,q0 y⟫:=fun y=>by
         have hy:y=∑ r:Fin (k+1),y r•single r (1:I):=by ext r;simp[Pi.single_apply]
         conv_rhs=>rw[hy,map_sum,inner_sum]
         rw[inner_apply];refine sCg rfl fun r _=>?_
         rw[map_smul,iSR,RCLike.inner_apply,cTr];rfl
        have qu:∀ y:S1 k,s (n•T+X l (eT (k+1) y)) =(P.t-⟪P.U P.j,rC (P.U P.i) (P.U l) P.t⟫)-⟪w5,y⟫:=fun y=>by change P.s0+P.κ*(n•T+X l (eT (k+1) y)) 0=_;rw[P.hsIn,map_add,<-add_assoc,hcIl,iAR,w6];exact sub_add_eq_sub_sub _ _ _
        by_cases p6:w5=0
        . have qi:{y:S1 k | s (n•T+X l (eT (k+1) y))=L⁻¹}=∅:=by
           ext y;simp only[mem_ofPred_eq,mem_empty_iff_false,iff_false];rw[qu,p6,i0L,sZ];exact(qm L hL l).symm
          rw[qi,measure_empty]
        . have q5:{y:S1 k | s (n•T+X l (eT (k+1) y))=L⁻¹} ={y:S1 k | ⟪w5,y⟫=(P.t-⟪P.U P.j,rC (P.U P.i) (P.U l) P.t⟫)-L⁻¹}:=by
           ext y;simp only[mem_ofPred_eq,qu];constructor <;> intro h <;> linarith
          rw[q5];exact qj p6 _
       have z6:∀ m:F4 k,volume {y:S1 k | ⟪G m,n•T+X l (eT (k+1) y)⟫=H m}=0:=by
        intro m
        by_cases hm:m∈B/\m≠l;{dsimp[G,H];rw[if_pos hm,if_pos hm];have hmi:m≠P.i:=nME (mem_of_mem_erase hm.1);have q2:m≠l:=hm.2;have z7:{y:S1 k | ⟪A m,n•T+X l (eT (k+1) y)⟫=F m} ={y:S1 k | ⟪P.U m,rC (P.U P.i) (P.U l) P.t+q0 y⟫=P.t}:=(by ext y;simp only[mem_ofPred_eq];dsimp[A,F];rw[P.inPbI,map_add,iAR];have:=cA (fun v=>⟪P.U m,v⟫) hcIl;rw[iAR,iSR] at this;change ⟪P.U m,P.ii (n•T)⟫+⟪P.U m,q0 y⟫=P.t*(1-⟪P.U m,P.U P.i⟫)↔_;rw[iAR];constructor <;> intro h <;> linarith);rw[z7];exact vIW0 P.ht0 P.hU P.hUinj J hmi q2 q0 hiIlR};{dsimp[G,H];rw[if_neg hm,if_neg hm];have qi:{y:S1 k | ⟪(0:S2 k),n•T+X l (eT (k+1) y)⟫=1}=∅:=(by ext y;simp);rw[qi,measure_empty]}
       have hd:=q8 z1 Z T pr n z4 G H S (X l) qd qp z5 z6
       have q4:∀ (d:I) (qf:I) (q3:ℕ),(q3=l.1+1/\qf=d*P.δ l\/q3=l.1/\qf=0) -> w q3 d ={y:S2 k | ‖y‖<=K/\L⁻¹<=s y /\ ⟪T,y⟫<=n+qf/M*s y /\ ∀ m:F4 k,⟪G m,y⟫<=H m+d*S m*s y}:=by
        intro d qf q3 w3;ext y;simp only[w,mem_ofPred_eq];refine and_congr_right fun _=>and_congr_right fun _=>?_
        have qv:⟪A l,y⟫<=F l+qf*s y↔⟪T,y⟫<=n+qf/M*s y:=(by dsimp[T,n];rw[iSL];have ps:F l/M+qf/M*s y=M⁻¹*(F l+qf*s y):=(by field_simp[qh.ne']);rw[ps];exact ⟨fun h=>mML h (iP qh).le, fun h=>le_of_mul_le_mul_left h (iP qh)⟩);have q6:∀ m:F4 k,m≠l->(m.1<q3↔m.1<l.1):=fun m q2=>(by rcases w3 with⟨rfl,_⟩ | ⟨rfl,_⟩;{exact ⟨fun h=>lLN (Nat.lt_succ_iff.mp h) (fun he=>q2 (Fin.ext he)),Nat.lt_succ_of_lt⟩};{exact Iff.rfl});have q7:(if l.1<q3 then d*P.δ l*s y else 0)=qf*s y:=(by rcases w3 with⟨rfl,rfl⟩ | ⟨rfl,rfl⟩;{rw[if_pos (Nat.lt_succ_self _)]};{rw[if_neg (Nat.lt_irrefl _),zM0]});constructor
        . intro hall;refine⟨qv.mp (by have h1:=hall l hl;rwa[q7] at h1),fun m=>?_⟩
          by_cases hm:m∈B/\m≠l
          . dsimp[G,H,S];rw[if_pos hm,if_pos hm];have h1:=hall m hm.1;simp only[q6 m hm.2] at h1
            by_cases Y:m.1<l.1;{rw[if_pos ⟨hm.1,Y⟩];rwa[if_pos Y] at h1};{rw[if_neg (fun h=>Y h.2),m0,zM0,aZ];rwa[if_neg Y,aZ] at h1}
          . dsimp[G,H,S];rw[if_neg hm,if_neg hm];have pt:¬ (m∈B/\m.1<l.1):=fun h=>hm ⟨h.1,fun he=>Nat.lt_irrefl _ (he ▸ h.2)⟩;rw[if_neg pt];simp
        . rintro⟨hl_in,hoth⟩ m hm
          by_cases q2:m=l;{rw[q2,q7];exact qv.mpr hl_in}
          . have h1:=hoth m;dsimp[G,H,S] at h1;rw[if_pos ⟨hm,q2⟩,if_pos ⟨hm,q2⟩] at h1;simp only[q6 m q2]
            by_cases Y:m.1<l.1;{rw[if_pos Y];rwa[if_pos ⟨hm,Y⟩] at h1};{rw[if_neg Y,aZ];rwa[if_neg (fun h=>Y h.2),m0,zM0,aZ] at h1}
       have z8:∀ d:I,w (l.1+1) d ={y:S2 k | ‖y‖<=K/\L⁻¹<=s y/\⟪T,y⟫<=n+d*z4*s y /\ ∀ m:F4 k,⟪G m,y⟫<=H m+d*S m*s y}:=fun d=>by
        convert q4 d (d*P.δ l) (l.1+1) (Or.inl ⟨rfl,rfl⟩) using 4;dsimp[z4];ring
       have z9:∀ d:I,w l.1 d ={y:S2 k | ‖y‖<=K/\L⁻¹<=s y/\⟪T,y⟫<=n /\ ∀ m:F4 k,⟪G m,y⟫<=H m+d*S m*s y}:=fun d=>(by simpa [zero_div,zM0,aZ] using q4 d 0 l.1 (Or.inr ⟨rfl,rfl⟩));have w7:z4*(volume {y:S1 k | ‖n•T+X l (eT (k+1) y)‖<K /\ L⁻¹<s (n•T+X l (eT (k+1) y)) /\ ∀ m:F4 k,⟪G m,n•T+X l (eT (k+1) y)⟫<=H m}).toReal =P.δ l*q9 L l:=(by dsimp[q9];rw[if_pos ⟨hl,J⟩];dsimp[z4,G,H,T,n,M];rw[div_eq_mul_inv,mul_assoc]);rw[<-w7];exact hd.congr (fun d _=>by rw[z8 d,z9 d]) (by rw[z8 0,z9 0])
     . have w1:⟪P.U P.i,P.U l⟫≠1:=fun h1=>by
        have qn:‖P.U P.i-P.U l‖^2=0:=(by rw[nS2,P.hU P.i,P.hU l,h1];ring);exact pa (P.hUinj (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp qn)))).symm
       have w8:⟪P.U P.i,P.U l⟫=-1:=by
        have h:=abs_le.mp z3;have qq:¬ |⟪P.U P.i,P.U l⟫| < 1:=J;rw[abs_lt] at qq;push Not at qq
        rcases lt_or_eq_of_le h.1 with ph | q5;{exfalso;exact w1 (le_antisymm h.2 (qq ph))};{exact q5.symm}
       have hUl:P.U l=-P.U P.i:=(by have qn:‖P.U l+P.U P.i‖^2=0:=(by rw[nA2,P.hU l,P.hU P.i,iComm,w8];ring);exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp qn)));have pu:A l=0:=(by apply ext_inner_right I;intro y;rw[i0L];dsimp[A];rw[P.inPbI,hUl,inner_neg_left,P.hiUi,neg_zero]);have hbl:F l=2*P.t:=(by dsimp[F];rw[iComm,w8];ring);let qe:I:=P.s0+P.κ*K;have py:0<=qe:=aNN P.hs0P.le (mNN P.hκP.le z1.le)
       have pc:∀ y:S2 k,‖y‖<=K -> |s y|<=qe:=fun y hy=>by
        dsimp[s,qe];have h0 : |y 0|<=K:=lTr (by simpa [rNA] using norm_apply_le y 0) hy
        calc |P.s0+P.κ*y 0| <= |P.s0| + |P.κ*y 0|:=abs_add_le _ _
          _ = P.s0+P.κ * |y 0|:=by rw[aOP P.hs0P,abM,aOP P.hκP]
          _ <=P.s0+P.κ*K:=by nlinarith[P.hκP]
       let qr:I:=P.t/(|P.δ l| * qe+1);have w9:0<qr:=dPs P.ht0 (by positivity)
       have p0:(fun d:I =>
        (∫⁻ y in w (l.1+1) d,ofReal (s y)⁻¹).toReal -
        (∫⁻ y in w l.1 d,ofReal (s y)⁻¹).toReal) =ᶠ[𝓝[Ici 0] 0] fun _=>0:=by
        refine eventually_of_mem (inter_mem self_mem_nhdsWithin (nWL (Iio_mem_nhds w9)))
         fun d ⟨px,pn⟩=>?_
        have qs:0<=d:=px;have p1:d<qr:=pn
        have pd:w (l.1+1) d=w l.1 d:=by
         ext y;simp only[w,mem_ofPred_eq];refine and_congr_right fun hyR=>and_congr_right fun _=>forall₂_congr fun m _=>?_
         by_cases q2:m=l;{rw[q2,if_pos (Nat.lt_succ_self _),if_neg (Nat.lt_irrefl _),pu,i0L,hbl,aZ];have qz:0<=2*P.t+d*P.δ l*s y:=(by have h1 : |d*P.δ l*s y|<=d*(|P.δ l| * qe):=(by rw[abM,abM,aON qs,mul_assoc];exact mML (mML (pc y hyR) (abN _)) qs);have p4:0 < |P.δ l| * qe+1:=(by positivity);have h2:d*(|P.δ l| * qe)<=P.t:=(by have h3:d*(|P.δ l| * qe+1)<P.t:=(by have:=mul_lt_mul_of_pos_right p1 p4;dsimp[qr] at this;rwa[div_mul_cancel₀ _ p4.ne'] at this);nlinarith[qs]);have pe:-(d*(|P.δ l| * qe))<=d*P.δ l*s y:=(abs_le.mp h1).1;linarith[pe,h2,P.ht0]);exact iff_of_true qz (by linarith[P.ht0])};{have w2:m.1<l.1+1↔m.1<l.1 :=⟨fun h=>lLN (Nat.lt_succ_iff.mp h) (fun he=>q2 (Fin.ext he)),Nat.lt_succ_of_lt⟩;simp only[w2]}
        dsimp only;rw[pd,sS]
       have hW0:q9 L l=0:=(by dsimp[q9];rw[if_neg (fun h=>J h.2)]);rw[hW0,m0];have pv:w (l.1+1) 0=w l.1 0:=(by ext y;simp[w]);exact(hasDerivWithinAt_const 0 (Ici 0) (0:I)).congr_of_eventuallyEq p0 (by rw[pv,sS])
   . rw[if_neg hl]
     have q5:∀ d:I,w (l.1+1) d=w l.1 d:=fun d=>by
      ext y;simp only[w,mem_ofPred_eq];refine and_congr_right fun _=>and_congr_right fun _=>forall₂_congr fun m hm=>?_
      have q2:m≠l:=fun h=>hl (h ▸ hm);have w2:m.1<l.1+1↔m.1<l.1 :=⟨fun h=>lLN (Nat.lt_succ_iff.mp h) (fun he=>q2 (Fin.ext he)),Nat.lt_succ_of_lt⟩;simp only[w2]
     have pf:(fun d:I =>
      (∫⁻ y in w (l.1+1) d,ofReal (s y)⁻¹).toReal -
      (∫⁻ y in w l.1 d,ofReal (s y)⁻¹).toReal) = fun _=>0 :=
      funext fun d=>by rw[q5 d,sS]
     rw[pf];exact hasDerivWithinAt_const 0 (Ici 0) (0:I)
  have qw:=HasDerivWithinAt.fun_sum (u:=(Finset.univ:Finset (F4 k))) fun l _=>p9 l
  have p5:∀ d:I,∑ l:F4 k,((∫⁻ y in w (l.1+1) d,ofReal (s y)⁻¹).toReal - (∫⁻ y in w l.1 d,ofReal (s y)⁻¹).toReal)=fL L d:=fun d=>by
   have p2:∀ N:ℕ,∑ l:Fin N,((∫⁻ y in w (l.1+1) d,ofReal (s y)⁻¹).toReal - (∫⁻ y in w l.1 d,ofReal (s y)⁻¹).toReal) =(∫⁻ y in w N d,ofReal (s y)⁻¹).toReal - (∫⁻ y in w 0 d,ofReal (s y)⁻¹).toReal:=fun N=>by
    induction N with
    | zero=>simp
    | succ N ih=>rw[Fin.sum_univ_castSucc];simp only[Fin.val_castSucc,Fin.val_last];rw[ih];ring
   rw[p2 (k+4),p8 d,hS0 d];dsimp[fL];rw[P.μPCTP Z d,P.μPCTP Z 0];simp only[zM0,aZ];rfl
  have pg:∑ l:F4 k,(if l∈B then P.δ l*q9 L l else 0)=D L:=(by dsimp[D];rw[Finset.sum_ite_mem,Finset.univ_inter]);rw[pg] at qw;exact qw.congr (fun d _=>(p5 d).symm) (p5 0).symm
 ·
  rw[<-g];refine tendsto_finsetSum B fun l hl=>Tendsto.const_mul (P.δ l) ?_
  have pa:l≠P.i:=nME (mem_of_mem_erase hl)
  have z3 : |⟪P.U P.i,P.U l⟫|<=1:=by
   calc |⟪P.U P.i,P.U l⟫|<=‖P.U P.i‖*‖P.U l‖:=aRI _ _
     _ = 1:=by rw[P.hU P.i,P.hU l,m1]
  by_cases J : |⟪P.U P.i,P.U l⟫| < 1
  . have p3:(fun L=>q9 L l) = fun L =>
     let M:=‖P.pbI (P.U l)‖;let T:=M⁻¹•P.pbI (P.U l);let n:=P.t*(1-⟪P.U l,P.U P.i⟫)/M
     M⁻¹*(volume {y:S1 k | ‖n•T+X l (eT (k+1) y)‖<K /\ L⁻¹<P.s0+P.κ*(n•T+X l (eT (k+1) y)) 0 /\ ∀ m:F4 k,⟪if m∈B/\m≠l then P.pbI (P.U m) else 0,n•T+X l (eT (k+1) y)⟫ <= if m∈B/\m≠l then P.t*(1-⟪P.U m,P.U P.i⟫) else 1}).toReal :=
     funext fun L=>by change (if l∈B /\ |⟪P.U P.i,P.U l⟫| < 1 then _ else 0)=_;rw[if_pos ⟨hl,J⟩]
    rw[p3];exact P.rMDLW hl J (X l) (pw l hl J)
  . have w1:⟪P.U P.i,P.U l⟫≠1:=fun h1=>by
     have qn:‖P.U P.i-P.U l‖^2=0:=(by rw[nS2,P.hU P.i,P.hU l,h1];ring);exact pa (P.hUinj (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp qn)))).symm
    have w8:⟪P.U P.i,P.U l⟫=-1:=by
     have h:=abs_le.mp z3;have qq:¬ |⟪P.U P.i,P.U l⟫| < 1:=J;rw[abs_lt] at qq;push Not at qq
     rcases lt_or_eq_of_le h.1 with ph | q5;{exfalso;exact w1 (le_antisymm h.2 (qq ph))};{exact q5.symm}
    rw[z0 l w8];have h0:(fun L=>q9 L l) = fun _=>0:=funext fun L=>(by dsimp[q9];rw[if_neg (fun h=>J h.2)]);rw[h0];exact tCN
lemma arSIP {k:ℕ} {t:I} (j:0<t)
 {U:F4 k->S3 k} (w:∀ l,‖U l‖=1) (h:Injective U)
 {i m:F4 k} (_him:i≠m) (g : |⟪U i,U m⟫| < 1)
 (d:S1 k →ₗᵢ[I] S3 k)
 (e:LinearMap.range d.toLinearMap=(span I ({U i,U m}:Set (S3 k)))ᗮ)
 (n:0<(volume (d ⁻¹' {x:S3 k | rC (U i) (U m) t+x∈plP U t /\ ‖rC (U i) (U m) t+x‖<1})).toReal) :
 ∃ y₀:S1 k,‖rC (U i) (U m) t+d y₀‖<1 /\ ∀ l:F4 k,l≠i->l≠m->⟪U l,rC (U i) (U m) t+d y₀⟫<t:=by
 have G:=@vHyp0 k;have q5:∀ {u₁ u₂ u₃:S3 k},‖u₁‖=1->‖u₂‖=1->‖u₃‖=1 -> |⟪u₁,u₂⟫| < 1 -> u₃≠u₁->u₃≠u₂->u₃∈span I ({u₁,u₂}:Set (S3 k)) -> ⟪u₃,rC u₁ u₂ t⟫=t->False := fun J K M Q q0 q1 q2 hp=>no3U J K M Q q0 q1 q2 j hp
 let S:Set (S1 k):=d ⁻¹' {x:S3 k | rC (U i) (U m) t+x∈plP U t /\
  ‖rC (U i) (U m) t+x‖<1}
 let B:Set (S1 k):=⋃ l∈(uE i).erase m,
  {y:S1 k | ⟪U l,rC (U i) (U m) t+d y⟫=t}
 have X:volume B=0:=by
  refine le_antisymm ?_ bot_le
  calc volume B<=∑ l∈(uE i).erase m,volume {y:S1 k | ⟪U l,rC (U i) (U m) t+d y⟫=t}:=measure_biUnion_finset_le _ _
    _ = 0:=sum_eq_zero fun l hl =>
        vIW0 j w h g
          (nME (mem_of_mem_erase hl))
          (nME hl) d e
 have A:0<volume S:=(ENNReal.toReal_pos_iff.mp n).1;have z:(S \ B).Nonempty:=(by by_contra F;rw[Set.not_nonempty_iff_eq_empty] at F;have N:S⊆B:=fun x hx=>by_contra fun T=>Set.eq_empty_iff_forall_notMem.mp F x ⟨hx,T⟩;have H:volume S<=0:=X ▸ mMn N;exact not_lt.mpr H A);obtain⟨y₀,O,Z⟩:=z;refine⟨y₀,O.2,fun l q3 q4=>?_⟩
 have H:⟪U l,rC (U i) (U m) t+d y₀⟫<=t:=O.1 l
 have Y:⟪U l,rC (U i) (U m) t+d y₀⟫≠t:=fun he =>
  Z (Set.mem_biUnion (mEr ⟨q4,mEr ⟨q3,fMU l⟩⟩) he)
 exact lLN H Y
lemma cCNI
 (d:∃ y₀:S1 k,‖P.p+P.ir y₀‖<1 /\ ∀ l∈(uE P.i).erase P.j,⟪P.U l,P.p+P.ir y₀⟫<P.t)
 (e:I) :
 ∃ z₀:S2 k,∃ r>0,ball z₀ r⊆P.C e:=by
 have g:=P.cXa;obtain⟨y₀,h,F⟩:=d;let n:=(uE P.i).erase P.j;let G:I->S2 k:=fun H=>(sf (k+1)).symm (H,H•y₀);have J:∀ H:I,P.Xa (G H)=(1/P.κ)•P.w0+H•(P.p+P.ir y₀):=fun H=>by unfold Xa;dsimp[G];rw[sf0,(sf (k+1)).apply_symm_apply,map_smul,smul_add,add_assoc]
 have B:∀ᶠ H:I in atTop,‖P.Xa (G H)‖<H:=by
  have K:0<1-‖P.p+P.ir y₀‖:=sP h;refine mem_of_superset (Ioi_mem_atTop (max 1 ((1/P.κ)/(1-‖P.p+P.ir y₀‖)))) fun H hH=>?_
  change ‖P.Xa (G H)‖<H;have q1:1<H:=lLe (le_max_left _ _) hH;have Z:(1/P.κ)/(1-‖P.p+P.ir y₀‖)<H:=lLe (le_max_right _ _) hH;have w:0<H:=(by linarith);rw[J]
  calc ‖(1/P.κ)•P.w0+H•(P.p+P.ir y₀)‖
    <= ‖(1/P.κ)•P.w0‖+‖H•(P.p+P.ir y₀)‖:=norm_add_le _ _
    _ = 1/P.κ+H*‖P.p+P.ir y₀‖:=by rw[norm_smul,nSmul,rNA,aOP (dPs one_pos P.hκP),aOP w,P.hw0N,m1]
    _ < H:=by have:=(div_lt_iff₀ K).mp Z;linarith
 have A:∀ᶠ H:I in atTop,∀ l∈n,0<P.ll l (G H)+e*P.δ l:=by
  refine Filter.eventually_all_finset n |>.mpr fun l hl=>?_
  have K:0<P.t-⟪P.U l,P.p+P.ir y₀⟫:=sP (F l hl);have q0:∀ H:I,P.ll l (G H)+e*P.δ l =H*(P.t-⟪P.U l,P.p+P.ir y₀⟫)+(e*P.δ l-(1/P.κ)*⟪P.U l,P.w0⟫):=fun H=>(by dsimp[ll,G];rw[J,sf0,iAR,iSR,iSR];ring);simp_rw[q0];have Y:Tendsto (fun H:I=>H*(P.t-⟪P.U l,P.p+P.ir y₀⟫)+(e*P.δ l-(1/P.κ)*⟪P.U l,P.w0⟫))
   atTop atTop:=(tendsto_id.atTop_mul_const K).atTop_add tCN
  exact Y.eventually (Ioi_mem_atTop 0)
 obtain⟨H,w,T,Q⟩:=((Filter.eventually_gt_atTop (0:I)).and (B.and A)).exists
 let M:Set (S2 k) :=
  {z | 0<z 0}∩{z | ‖P.Xa z‖<z 0}∩⋂ l∈n,{z | 0<P.ll l z+e*P.δ l}
 have N:IsOpen M:=by
  have h0:Ct fun z:S2 k=>z 0:=PiLp.continuous_apply 2 _ 0;refine((isOpen_lt ctC h0).inter (isOpen_lt g.norm h0)).inter ?_
  refine isOpen_biInter_finset fun l _=>isOpen_lt ctC ?_
  exact((ctC.mul h0).sub (ctC.inner g)).add ctC
 have S:G H∈M:=by refine⟨⟨?_,?_⟩,?_⟩;{dsimp[G];rw[sf0];exact w};{dsimp[G];rw[sf0];exact T};{exact mem_iInter₂.mpr Q}
 obtain⟨r,hr,X⟩:=Metric.isOpen_iff.mp N (G H) S;refine⟨G H,r,hr,fun z hz=>?_⟩
 have O:=X hz;refine⟨⟨O.1.1,O.1.2.le⟩,fun l hl=>(mem_iInter₂.mp O.2 l hl).le⟩
lemma cMPB {z:S2 k} {r:I} (e:0<r) (d:ball z r⊆P.Ks) :
 0<P.uP (ball z r):=by
 have h:0<z 0+r:=(by have J:=d (Metric.mem_ball_self e);linarith[J.1]);let g:I:=P.κ⁻¹*((z 0+r)^(k+2))⁻¹;have l:0<g:=mPs (iP P.hκP) (iP (pow_pos h _))
 have n:∀ w∈ball z r,ofReal g<=P.pD w:=fun w H=>by
  have A:=d H;unfold pD;rw[if_pos A.1];refine oRL (mML ?_ (iP P.hκP).le)
  have j:w 0<=z 0+r:=(by have B : |w 0-z 0|<=‖w-z‖:=(by simpa [rNA] using norm_apply_le (w-z) 0);have F:‖w-z‖<r:=(by simpa [mBl,dist_eq_norm] using H);linarith[(abs_le.mp (lTr B F.le)).2]);exact inv_anti₀ (pow_pos A.1 _) (pow_le_pow_left₀ A.1.le j _)
 rw[uP,withDensity_apply _ isOpen_ball.measurableSet];have G:ofReal g*volume (ball z r)<=∫⁻ w in ball z r,P.pD w:=(by rw[<-setLIntegral_const];exact setLIntegral_mono' isOpen_ball.measurableSet n);exact lLL (ENNReal.mul_pos (ofReal_pos.mpr l).ne' (Metric.measure_ball_pos volume z e).ne') G
lemma cSCP
 (g:LinearMap.range P.ir.toLinearMap =(span I ({P.U P.i,P.U P.j}:Set (S3 k)))ᗮ)
 (d:∀ {e:I},0<e->e<1->∀ {z:S2 k},z∈(1-e)•P.C 0+e•P.C 1->0<z 0->‖P.Xa z‖=z 0->z∈P.C 0/\z∈P.C 1)
 (n:∀ e:I,0<e->e<1->P.C e=(1-e)•P.C 0+e•P.C 1)
 {e:I} (A:0<e) (B:e<1) {x:S3 k}
 (G:⟪P.U P.i,x⟫=P.t) (H:⟪P.U P.j,x⟫<P.t) (h:‖x‖=1)
 (F:∀ l∈(uE P.i).erase P.j,0<=(P.t-⟪P.U l,x⟫)+e*P.δ l*(P.t-⟪P.U P.j,x⟫)) :
 (∀ l∈(uE P.i).erase P.j,0<=P.t-⟪P.U l,x⟫) /\
 (∀ l∈(uE P.i).erase P.j,0<=(P.t-⟪P.U l,x⟫)+P.δ l*(P.t-⟪P.U P.j,x⟫)):=by
 have M:0<P.t-⟪P.U P.j,x⟫:=sP H;let J:I:=(P.t-⟪P.U P.j,x⟫)⁻¹;have K:0<J:=iP M;have N:(x-P.p-(J⁻¹ / P.κ)•P.w0) ∈
  (span I ({P.U P.i,P.U P.j}:Set (S3 k)))ᗮ:=by
  rw[mem_orthogonal];intro v hv;refine span_induction (fun w hw=>?_) (by simp)
   (fun a b _ _ ha hb=>by rw[iAL,ha,hb,aZ])
   (fun r a _ ha=>by rw[iSL,ha,m0]) hv
  rcases hw with rfl | rfl;{rw[iSuR,iSuR,iSR,G,P.hUip,P.hUiw0];ring};{rw[iSuR,iSuR,iSR,P.hUjp,P.hUjw0];dsimp[J];rw[inv_inv];field_simp[P.hκP.ne'];ring}
 rw[<-g] at N;obtain⟨y',q0⟩:=N;let z:S2 k:=(sf (k+1)).symm (J,J•y');have T:z 0=J:=sf0 _ _;have O:P.Xa z=J•x:=(by unfold Xa;dsimp[z];rw[sf0,(sf (k+1)).apply_symm_apply,map_smul];change (1/P.κ)•P.w0+J•P.p+J•P.ir.toLinearMap y'=J•x;rw[q0,smul_sub,smul_sub,sSm];have X:J*(J⁻¹ / P.κ)=1/P.κ:=(by field_simp[K.ne',P.hκP.ne']);rw[X];abel);have Q:‖P.Xa z‖=z 0:=by rw[O,T,nSmul,aOP K,h,m1]
 have S:z∈P.C e:=by
  refine⟨⟨T.symm ▸ K,Q.le⟩,fun l hl=>?_⟩
  dsimp[ll];rw[T,O,iSR];have X:=mNN K.le (F l hl);have h2:J*((P.t-⟪P.U l,x⟫)+e*P.δ l*(P.t-⟪P.U P.j,x⟫)) =P.t*J-J*⟪P.U l,x⟫+e*P.δ l:=(by dsimp[J];field_simp[M.ne']);linarith
 rw[n e A B] at S;obtain⟨Y,Z⟩:=d A B S (T.symm ▸ K) Q;constructor;{intro l hl;have X:=Y.2 l hl;dsimp[ll] at X;rw[T,O,iSR,zM0,aZ] at X;have h2:=mNN M.le X;have h3:(P.t-⟪P.U P.j,x⟫)*(P.t*J-J*⟪P.U l,x⟫)=P.t-⟪P.U l,x⟫:=(by dsimp[J];field_simp[M.ne']);linarith};{intro l hl;have X:=Z.2 l hl;dsimp[ll] at X;rw[T,O,iSR,oM] at X;have h2:=mNN M.le X;have h3:(P.t-⟪P.U P.j,x⟫)*(P.t*J-J*⟪P.U l,x⟫+P.δ l) =(P.t-⟪P.U l,x⟫)+P.δ l*(P.t-⟪P.U P.j,x⟫):=(by dsimp[J];field_simp[M.ne']);linarith}
end Chart
lemma rPC {k:ℕ} (P:Chart k)
 (n:LinearMap.range P.ir.toLinearMap =(span I ({P.U P.i,P.U P.j}:Set (S3 k)))ᗮ)
 (a b:I) (T:0<a) (O:0<b) (J:0<P.wR) (Q:P.wR^2<=a*b)
 (g:∀ e,0<=e->e<=1->P.uP ((P.C e \ P.C 0)∪(P.C 0 \ P.C e))<⊤)
 (l:∀ e,0<e->e<1->∃ z₀:S2 k,∃ r>0,ball z₀ r⊆P.C e)
 (N:∀ {X Y:Set (S2 k)},IsCompact X->IsCompact Y->X⊆P.Ks->Y⊆P.Ks -> ∀ {d:I},0<d->d<1->min (P.uP X) (P.uP Y)<=P.uP ((1-d)•X+d•Y))
 (F:HasDerivWithinAt (fun e:I=>P.rM (P.C e)) (P.wR-a) (Ici 0) 0)
 (G:HasDerivWithinAt (fun e:I=>P.rM (P.C e)) (b-P.wR) (Iic 1) 1) :
 P.wR^2=a*b/\∀ e:I,0<e->e<1->P.C e=(1-e)•P.C 0+e•P.C 1:=by
 let μ:=P.uP;let K:=P.Ks;let C:=P.C;let w:=P.wR;have qag:∀ z∈K,0<z 0:=fun _ hz=>hz.1;have qa1:IsClosed K:=P.clKs
 have pp:∀ H:I,∃ R:I,K∩{z:S2 k | z 0<=H}⊆cB 0 R:=fun H =>
  ⟨sqrt 2*max H 0,fun z ⟨hzK,hzH⟩=>by
   rw[mCB,d0R];exact lTr (P.nS2K hzK)
    (mML (lTr hzH (le_max_left _ _)) (sqrt_nonneg 2))⟩
 have q0:∀ e,C e⊆K:=fun _ _ hz=>hz.1;have Z:∀ e,IsClosed (C e):=P.clC;have z2:∀ e,Convex I (C e):=P.cvC;have qf:=@Chart.combCS k P;have q6:=@Chart.clCombK k P;have z3:=P.uPKF;have qm:=@Chart.cMPB k P;have qr:=@Chart.shF k P n;let m:Set (S2 k)->I:=P.rM;let E:Set (S2 k)->I:=fun A=>exp (-m A/w);have q9:∀ A,0<E A:=fun A=>Real.exp_pos _
 have qv:∀ {A B:Set (S2 k)},MS A->MS B -> μ ((A \ C 0)∪(C 0 \ A))<⊤->μ ((B \ C 0)∪(C 0 \ B))<⊤ -> A⊆B->m B-m A=(μ (B \ A)).toReal:=by
  intro A B pv pw hAf hBf hAB;have hSA:MS ((A \ C 0)∪(C 0 \ A)) :=(pv.diff (Z 0).measurableSet).union ((Z 0).measurableSet.diff pv);have hSB:MS ((B \ C 0)∪(C 0 \ B)) :=(pw.diff (Z 0).measurableSet).union ((Z 0).measurableSet.diff pw)
  have qg:∀ {S:Set (S2 k)},MS S->μ ((S \ C 0)∪(C 0 \ S))<⊤ -> Integrable (fun z=>S.indicator (fun _=>(1:I)) z-(C 0).indicator (fun _=>(1:I)) z) μ:=by
   intro S hSm hSf;have hSS:MS ((S \ C 0)∪(C 0 \ S)) :=(hSm.diff (Z 0).measurableSet).union ((Z 0).measurableSet.diff hSm);have pq:Integrable (((S \ C 0)∪(C 0 \ S)).indicator (fun _=>(1:I))) μ :=(iII hSS).mpr (iOC hSf.ne);refine Integrable.mono' pq
    ((aSM.indicator hSm).sub (aSM.indicator (Z 0).measurableSet))
    (evF fun z=>?_)
   by_cases h1:z∈S <;> by_cases h2:z∈C 0
   . simp[h1,h2]
   . have hm:z∈(S \ C 0)∪(C 0 \ S):=Or.inl ⟨h1,h2⟩;rw[inM h1,inN h2,inM hm];norm_num
   . have hm:z∈(S \ C 0)∪(C 0 \ S):=Or.inr ⟨h2,h1⟩;rw[inN h1,inM h2,inM hm];norm_num
   . simp[h1,h2]
  dsimp[m,Chart.rM];rw[<-integral_sub (qg pw hBf) (qg pv hAf)]
  have heq:(fun z:S2 k =>
   (B.indicator (fun _=>(1:I)) z-(C 0).indicator (fun _=>(1:I)) z) -
   (A.indicator (fun _=>(1:I)) z-(C 0).indicator (fun _=>(1:I)) z)) =
   (B \ A).indicator (fun _=>(1:I)):=by
   ext z;by_cases hB:z∈B <;> by_cases hA:z∈A
   . simp[hB,hA]
   . simp[hB,hA]
   . exact absurd (hAB hA) hB
   . simp[hB,hA]
  rw[heq,iIC _ (pw.diff pv),sEM,m1,mRD]
 have qw:∀ {α β d:I},0<=α->α<=1->0<=β->β<=1->0<d->d<1 ->
  let M:=(1-d)•C α+d•C β;let γ:=(1-d)*α+d*β
  μ ((M \ C 0)∪(C 0 \ M))<⊤/\E (C γ)<=E M/\E M<=(1-d)*E (C α)+d*E (C β):=by
  intro α β d w4 w5 w6 w7 q4 q8;intro M γ;have pz:0<=γ:=(by dsimp[γ];nlinarith);have qa0:γ<=1:=(by dsimp[γ];nlinarith);have q3:M⊆C γ:=qf q4.le q8.le;have qn:M⊆K:=Set.Subset.trans q3 (q0 γ);have qh:IsClosed M:=q6 (Z α) (Z β) (q0 α) (q0 β) q4 q8;have z4:C α∩C β⊆M:=fun z ⟨w3,pm⟩=>by have qa2:z=(1-d)•z+d•z:=(by module);rw[qa2];exact ⟨(1-d)•z,⟨z,w3,rfl⟩,d•z,⟨z,pm,rfl⟩,rfl⟩
  have qs:μ ((M \ C 0)∪(C 0 \ M))<⊤:=by
   have p4:(M \ C 0)∪(C 0 \ M) ⊆((C γ \ C 0)∪(C 0 \ C γ))∪(((C α \ C 0)∪(C 0 \ C α))∪((C β \ C 0)∪(C 0 \ C β))):=by
    intro z hz;rcases hz with⟨hzM,qa7⟩ | ⟨ph,qj⟩;{exact Or.inl (Or.inl ⟨q3 hzM,qa7⟩)}
    . by_cases w3:z∈C α
      . exact Or.inr (Or.inr (Or.inr ⟨ph,fun pm=>qj (z4 ⟨w3,pm⟩)⟩))
      . exact Or.inr (Or.inl (Or.inr ⟨ph,w3⟩))
   refine lLe (mMn p4) ?_
   exact lLe (measure_union_le _ _)
    (add_lt_top.mpr ⟨g γ pz qa0,lLe (measure_union_le _ _) (add_lt_top.mpr ⟨g α w4 w5,g β w6 w7⟩)⟩)
  have hlo:E (C γ)<=E M:=(by have qai:=qv qh.measurableSet (Z γ).measurableSet qs (g γ pz qa0) q3;have qaj:m M<=m (C γ):=(by linarith[toReal_nonneg (a:=μ (C γ \ M))]);dsimp[E];exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) J.le));set v:=(1-d)*E (C α)+d*E (C β);have hv:0<v:=(by dsimp[v];nlinarith[q9 (C α),q9 (C β)]);have p5:Ct fun z:S2 k=>z 0:=PiLp.continuous_apply 2 _ 0
  have qa:∀ e H:I,IsCompact (C e∩{z:S2 k | z 0<=H}):=fun e H=>by
   obtain⟨R,hR⟩:=pp H;refine(isCompact_closedBall (0:S2 k) R).of_isClosed_subset
    ((Z e).inter (isClosed_le p5 ctC)) ?_
   intro z hz;exact hR ⟨q0 e hz.1,hz.2⟩
  have p6:∀ H:I,min ((μ (C α∩{z:S2 k | z 0<=E (C α)*H})).toReal - (μ (C 0∩{z:S2 k | z 0<=H})).toReal)
   ((μ (C β∩{z:S2 k | z 0<=E (C β)*H})).toReal - (μ (C 0∩{z:S2 k | z 0<=H})).toReal) <=
   (μ (M∩{z:S2 k | z 0<=v*H})).toReal -
   (μ (C 0∩{z:S2 k | z 0<=H})).toReal:=by
   intro H;let X:=C α∩{z:S2 k | z 0<=E (C α)*H};let Y:=C β∩{z:S2 k | z 0<=E (C β)*H}
   have w8:(1-d)•X+d•Y⊆M∩{z:S2 k | z 0<=v*H}:=by
    rintro _ ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩;refine⟨⟨(1-d)•x,⟨x,hx.1,rfl⟩,d•y,⟨y,hy.1,rfl⟩,rfl⟩,?_⟩
    change (1-d)*x 0+d*y 0<=v*H;have h1:(1-d)*x 0<=(1-d)*(E (C α)*H):=mML hx.2 (by linarith);have h2:d*y 0<=d*(E (C β)*H):=mML hy.2 q4.le;dsimp[v];linarith
   have w1:=lTr (N (qa α (E (C α)*H)) (qa β (E (C β)*H)) (fun z hz=>q0 α hz.1) (fun z hz=>q0 β hz.1) q4 q8) (mMn w8);have q7:μ (M∩{z:S2 k | z 0<=v*H})≠⊤ :=(lLe (mMn (fun z hz=>⟨qn hz.1,hz.2⟩ : M∩{z:S2 k | z 0<=v*H}⊆K∩{z:S2 k | z 0<=v*H})) (z3 (v*H))).ne;have qa8:min (μ X).toReal (μ Y).toReal<=(μ (M∩{z:S2 k | z 0<=v*H})).toReal:=(by rcases le_total (μ X) (μ Y) with p0 | p0;{rw[min_eq_left p0] at w1;exact lTr (min_le_left _ _) (toReal_mono q7 w1)};{rw[min_eq_right p0] at w1;exact lTr (min_le_right _ _) (toReal_mono q7 w1)});rw[min_sub_sub_right];linarith
  have p7:=qr (Z α).measurableSet (q0 α) (g α w4 w5) (q9 (C α));have p8:=qr (Z β).measurableSet (q0 β) (g β w6 w7) (q9 (C β));have qa9:=qr qh.measurableSet qn qs hv;have qb:∀ A:Set (S2 k),P.rM A+P.wR*log (E A)=0:=fun A=>(by dsimp[E,m,w];rw[Real.log_exp];field_simp[J.ne'];ring);rw[qb (C α)] at p7;rw[qb (C β)] at p8
  have pr:Tendsto (fun H:I =>
   min ((μ (C α∩{z:S2 k | z 0<=E (C α)*H})).toReal - (μ (C 0∩{z:S2 k | z 0<=H})).toReal)
    ((μ (C β∩{z:S2 k | z 0<=E (C β)*H})).toReal - (μ (C 0∩{z:S2 k | z 0<=H})).toReal)) atTop (𝓝 0):=by
   simpa using p7.min p8
  have qal:0<=m M+w*log v:=le_of_tendsto_of_tendsto pr qa9 (evF p6)
  have hhi:E M<=v:=by
   dsimp[E];have h1:-m M/w<=log v:=(div_le_iff₀ J).mpr (by linarith)
   calc exp (-m M/w)<=exp (log v):=Real.exp_le_exp.mpr h1
     _ = v:=Real.exp_log hv
  exact ⟨qs,hlo,hhi⟩
 let q:I->I:=fun e=>E (C e);have w9:q 0=1:=(by dsimp[q,E,m,Chart.rM,C];simp);have qah:∀ e,0<q e:=fun e=>q9 (C e)
 have qi:∀ {α β d:I},0<=α->α<=1->0<=β->β<=1->0<=d->d<=1 -> q ((1-d)*α+d*β)<=(1-d)*q α+d*q β:=by
  intro α β d w4 w5 w6 w7 q4 q8
  rcases eq_or_lt_of_le q4 with rfl | px;{simp}
  . rcases eq_or_lt_of_le q8 with rfl | py
    . simp
    . obtain⟨_,hlo,hhi⟩:=qw w4 w5 w6 w7 px py;exact lTr hlo hhi
 have p9:HasDerivWithinAt q (a/w-1) (Ici 0) 0:=(by have h1:HasDerivWithinAt (fun e=>-m (C e)/w) (-(w-a)/w) (Ici 0) 0 :=(F.neg).div_const w;have h2:=(Real.hasDerivAt_exp (-m (C 0)/w)).comp_hasDerivWithinAt 0 h1;have pa:exp (-m (C 0)/w)*(-(w-a)/w)=a/w-1:=(by have hm0:m (C 0)=0:=(by dsimp[m,Chart.rM,C];simp);rw[hm0,neg_zero,zero_div,Real.exp_zero,oM];dsimp[w];field_simp[J.ne'];ring);rwa[pa] at h2);have qa3:HasDerivWithinAt q (q 1*(1-b/w)) (Iic 1) 1:=by have h1:HasDerivWithinAt (fun e=>-m (C e)/w) (-(b-w)/w) (Iic 1) 1 :=(G.neg).div_const w;have h2:=(Real.hasDerivAt_exp (-m (C 1)/w)).comp_hasDerivWithinAt 1 h1;have pa:exp (-m (C 1)/w)*(-(b-w)/w)=q 1*(1-b/w):=(by change q 1*(-(b-w)/w)=q 1*(1-b/w);dsimp[w];field_simp[J.ne'];ring);rwa[pa] at h2
 have z5:a/w<=q 1:=by
  have qx:=hasDerivWithinAt_iff_tendsto_slope.mp p9
  have qt:∀ᶠ h:I in 𝓝[>] 0,slope q 0 h<=q 1-1:=by
   refine mem_of_superset (Ioo_mem_nhdsGT zLt1) fun h ⟨pn,hh1⟩=>?_
   dsimp only[mem_ofPred_eq];rw[slope_def_field,sZ,w9];have pc:=qi le_rfl zL1 zL1 le_rfl pn.le hh1.le;simp only[m0,zA,m1,w9] at pc;exact(div_le_iff₀ pn).mpr (by linarith)
  have q1:𝓝[Ici (0:I) \ {0}] 0=𝓝[>] 0:=(by congr 1;ext x;simp only[Set.mem_sdiff,mem_Ici,mem_singleton_iff,mem_Ioi];constructor;{rintro⟨h1,h2⟩;exact lLN h1 (Ne.symm h2)};{intro h;exact ⟨h.le,h.ne'⟩});rw[q1] at qx;have p0:=le_of_tendsto qx qt;linarith
 have z6:q 1<=w/b:=by
  have qx:=hasDerivWithinAt_iff_tendsto_slope.mp qa3
  have ps:∀ᶠ x:I in 𝓝[<] 1,q 1-1<=slope q 1 x:=by
   refine mem_of_superset (Ioo_mem_nhdsLT zLt1) fun x ⟨hx0,hx1⟩=>?_
   dsimp only[mem_ofPred_eq];rw[slope_def_field];have pc:=qi le_rfl zL1 zL1 le_rfl hx0.le hx1.le;simp only[m0,zA,m1,w9] at pc;have qaa:x-1<0:=sub_neg.mpr hx1;rw[le_div_iff_of_neg qaa];nlinarith
  have q1:𝓝[Iic (1:I) \ {1}] 1=𝓝[<] 1:=(by congr 1;ext x;simp only[Set.mem_sdiff,mem_Iic,mem_singleton_iff,mem_Iio];constructor;{rintro⟨h1,h2⟩;exact lLN h1 h2};{intro h;exact ⟨h.le,h.ne⟩});rw[q1] at qx;have hge:=ge_of_tendsto qx ps;have h1:q 1*(b/w)<=1:=(by linarith);have h2:q 1<=1/(b/w):=(le_div_iff₀ (dPs O J)).mpr h1;rwa[one_div_div] at h2
 have pt:w^2=a*b:=(by have qab:a/w<=w/b:=lTr z5 z6;have h1:a*b<=w^2:=(by have:=(div_le_div_iff₀ J O).mp qab;linarith);linarith);have pu:q 1=a/w:=(by have hwb:w/b=a/w:=(by dsimp[w];field_simp[O.ne',J.ne'];linarith);linarith);refine⟨pt,fun e q2 qk=>?_⟩
 have p1:(1-e)*q 0+e*q 1<=q e:=by
  have qx:=hasDerivWithinAt_iff_tendsto_slope.mp p9
  have qt:∀ᶠ h:I in 𝓝[>] 0,slope q 0 h<=(q e-1)/e:=by
   refine mem_of_superset (Ioo_mem_nhdsGT q2) fun h ⟨pn,qaf⟩=>?_
   dsimp only[mem_ofPred_eq];rw[slope_def_field,sZ,w9];have q4:0<=h/e:=div_nonneg pn.le q2.le;have q8:h/e<=1:=(div_le_one q2).mpr qaf.le;have pc:=qi le_rfl zL1 q2.le qk.le q4 q8;have qac:(1-h/e)*0+(h/e)*e=h:=(by field_simp[q2.ne'];ring);rw[qac,w9] at pc;have h1:q h-1<=(h/e)*(q e-1):=(by linarith);rw[div_le_iff₀ pn];field_simp[q2.ne'] at h1 ⊢;linarith
  have q1:𝓝[Ici (0:I) \ {0}] 0=𝓝[>] 0:=(by congr 1;ext x;simp only[Set.mem_sdiff,mem_Ici,mem_singleton_iff,mem_Ioi];constructor;{rintro⟨h1,h2⟩;exact lLN h1 (Ne.symm h2)};{intro h;exact ⟨h.le,h.ne'⟩});rw[q1] at qx;have p0:=le_of_tendsto qx qt;rw[le_div_iff₀ q2] at p0;rw[w9,pu];linarith
 let qd:=(1-e)•C 0+e•C 1;obtain⟨qq,pj,qa6⟩:=qw le_rfl zL1 zL1 le_rfl q2 qk;have w2:(1-e)*0+e*1=e:=(by ring);rw[w2] at pj;have pd:E (C e)=E qd:=le_antisymm pj (lTr qa6 p1);have qak:m (C e)=m qd:=(by dsimp[E,w] at pd;have:=Real.exp_injective pd;field_simp[J.ne'] at this;linarith);have qp:qd⊆C e:=(by simpa [w2] using qf (α:=0) (β:=1) q2.le qk.le);have qc:IsClosed qd:=q6 (Z 0) (Z 1) (q0 0) (q0 1) q2 qk;have qy:(μ (C e \ qd)).toReal=0:=(by have:=qv qc.measurableSet (Z e).measurableSet qq (g e q2.le qk.le) qp;linarith);have z7:μ (C e \ qd)≠⊤:=(by have p4:C e \ qd⊆((C e \ C 0)∪(C 0 \ C e))∪((qd \ C 0)∪(C 0 \ qd)):=(by intro z ⟨hzC,qj⟩;by_cases ph:z∈C 0;{exact Or.inr (Or.inr ⟨ph,qj⟩)};{exact Or.inl (Or.inl ⟨hzC,ph⟩)});exact(lLe (mMn p4) (lLe (measure_union_le _ _) (add_lt_top.mpr ⟨g e q2.le qk.le,qq⟩))).ne);have qz:μ (C e \ qd)=0:=((ENNReal.toReal_eq_zero_iff _).mp qy).resolve_right z7;refine Set.Subset.antisymm ?_ qp
 intro z hzC;by_contra qj;obtain⟨z₀,r,hr,z9⟩:=l e q2 qk;have qu:IsOpen qdᶜ:=qc.isOpen_compl;obtain⟨ρ,hρ,pk⟩:=Metric.isOpen_iff.mp qu z qj;have z0:Ct fun ε:I=>(1-ε)•z+ε•z₀:=(by fun_prop);have qa4:∀ᶠ ε:I in 𝓝[>] 0,dist ((1-ε)•z+ε•z₀) z<ρ/2:=(by have h0:dist ((1-(0:I))•z+(0:I)•z₀) z<ρ/2:=(by simp[half_pos hρ]);exact nWL ((z0.dist ctC).continuousAt.eventually (gt_mem_nhds h0)));have qad:∀ᶠ ε:I in 𝓝[>] 0,0<ε:=self_mem_nhdsWithin
 have qae:∀ᶠ ε:I in 𝓝[>] 0,ε<1:=nWL (gt_mem_nhds zLt1);have pe:∀ᶠ ε:I in 𝓝[>] 0,0<ε/\ε<1/\dist ((1-ε)•z+ε•z₀) z<ρ/2 :=qad.and (qae.and qa4);obtain⟨ε,z1,qam,p3⟩:=pe.exists;let qe:=(1-ε)•z+ε•z₀;let r':=min (ε*r) (ρ/2);have hr':0<r':=lt_min (mPs z1 hr) (half_pos hρ)
 have q5:ball qe r'⊆C e \ qd:=by
  intro y hy;have pf:dist y qe<r':=mem_ball.mp hy;refine⟨?_,?_⟩
  ·
   let w:=z₀+ε⁻¹•(y-qe);have pg:w∈ball z₀ r:=(by rw[mBl,dist_eq_norm];have:w-z₀=ε⁻¹•(y-qe):=(by dsimp[w];abel);rw[this,nSmul,aOP (iP z1)];have hlt:‖y-qe‖<ε*r :=lLL (by rwa[<-dist_eq_norm]:‖y-qe‖<r') (min_le_left _ _);exact(inv_mul_lt_iff₀ z1).mpr hlt);have qa5:y=(1-ε)•z+ε•w:=(by dsimp[w,qe];rw[smul_add,sSm,mIC z1.ne',one_smul];abel);rw[qa5];exact z2 e hzC (z9 pg) (by linarith) z1.le (by ring)
  . have hdz:dist y z<ρ :=
     calc dist y z<=dist y qe+dist qe z:=dist_triangle y qe z
       _ < ρ/2+ρ/2:=add_lt_add (lLL pf (min_le_right _ _)) p3
       _ = ρ:=add_halves ρ
    exact pk (mem_ball.mpr hdz)
 have z8:0<μ (ball qe r') :=qm hr' (Set.Subset.trans q5 (fun y hy=>q0 e hy.1));have p2:μ (ball qe r')<=0:=qz ▸ mMn q5;exact not_lt.mpr p2 z8
lemma sphC {k:ℕ}
 (Xa:S2 k->S3 k)
 (n:∀ a b:I,a+b=1->∀ z₁ z₂,Xa (a•z₁+b•z₂)=a•Xa z₁+b•Xa z₂)
 (l:Injective Xa)
 (g:S3 k) (e:∀ z,⟪g,Xa z⟫=1)
 {C0 C1:Set (S2 k)}
 (B:∀ z∈C0,0<z 0/\‖Xa z‖<=z 0)
 (F:∀ z∈C1,0<z 0/\‖Xa z‖<=z 0)
 {j:I} (G:0<j) (H:j<1)
 {z:S2 k} (w:z∈(1-j)•C0+j•C1)
 (d:0<z 0) (A:‖Xa z‖=z 0) :
 z∈C0/\z∈C1:=by
 rcases w with⟨_,⟨O,q0,rfl⟩,_,⟨z₁,q1,rfl⟩,rfl⟩;have h0:=B O q0;have h1:=F z₁ q1;set z:=(1-j)•O+j•z₁;have q2:z 0=(1-j)*O 0+j*z₁ 0:=(by simp[z,PiLp.add_apply,PiLp.smul_apply]);set K:=(1-j)*O 0/z 0;set M:=j*z₁ 0/z 0;have q3:0<K:=dPs (mPs (by linarith) h0.1) d;have q4:0<M:=dPs (mPs G h1.1) d;have q5:K+M=1:=(by dsimp[K,M];rw[<-add_div,<-q2,div_self d.ne']);let x:=(z 0)⁻¹•Xa z;let J:=(O 0)⁻¹•Xa O;let N:=(z₁ 0)⁻¹•Xa z₁;have q6:‖x‖=1:=(by dsimp[x];rw[nSmul,aOP (iP d),A,iMC d.ne']);have q9:‖J‖<=1:=(by dsimp[J];rw[nSmul,aOP (iP h0.1)];exact(inv_mul_le_one₀ h0.1).mpr h0.2);have qa:‖N‖<=1:=(by dsimp[N];rw[nSmul,aOP (iP h1.1)];exact(inv_mul_le_one₀ h1.1).mpr h1.2);have U:x=K•J+M•N:=(by dsimp[x,J,N,K,M];rw[n (1-j) j (by ring) O z₁,smul_add,sSm,sSm,sSm,sSm];have qh:(z 0)⁻¹*(1-j)=(1-j)*O 0/z 0*(O 0)⁻¹:=(by field_simp[d.ne',h0.1.ne']);have qi:(z 0)⁻¹*j=j*z₁ 0/z 0*(z₁ 0)⁻¹:=(by field_simp[d.ne',h1.1.ne']);rw[qh,qi]);have qb:‖x‖^2+K*M*‖J-N‖^2=K*‖J‖^2+M*‖N‖^2:=(by rw[U,nA2,nS2,norm_smul K J,norm_smul M N,rNA,rNA,aOP q3,aOP q4,iSL1,iSR,cTr];have qc:K^2+K*M=K:=(by nlinarith);have qd:M^2+K*M=M:=(by nlinarith);nlinarith);have qf:‖J‖^2<=1:=(by nlinarith[nNN J]);have qg:‖N‖^2<=1:=(by nlinarith[nNN N]);have q8:‖J-N‖=0:=(by have h1:K*M*‖J-N‖^2<=0:=(by rw[q6,oP] at qb;nlinarith);have h2:‖J-N‖^2<=0:=nonpos_of_mul_nonpos_right h1 (mPs q3 q4);nlinarith[nNN (J-N)]);have T:J=N:=sub_eq_zero.mp (norm_eq_zero.mp q8);have Q:J=x:=(by rw[U,<-T,<-add_smul,q5,one_smul]);have S:O 0=z 0:=(by have q7:⟪g,J⟫=(O 0)⁻¹:=(by dsimp[J];rw[iSR,e O,m1]);have qe:⟪g,x⟫=(z 0)⁻¹:=(by dsimp[x];rw[iSR,e z,m1]);rw[Q,qe] at q7;exact inv_injective q7.symm);have X:z₁ 0=z 0:=by rw[S] at q2;nlinarith
 have Y:O=z:=l (by
  have h:=cA (z 0•·) Q;dsimp[J,x] at h;rw[S,sSm,sSm,mIC d.ne',one_smul,one_smul] at h
  exact h)
 have Z:z₁=z:=l (by
  have h:=cA (z 0•·) (T.symm.trans Q);dsimp[N,x] at h;rw[X,sSm,sSm,mIC d.ne',one_smul,one_smul] at h
  exact h)
 rw[Y] at q0;rw[Z] at q1;exact ⟨q0,q1⟩
lemma wRk1 {k:ℕ}
 (W:F4 k->F4 k->I)
 (d:∀ i j,W i j=W j i)
 (g:∀ η:F4 k->I,0<=∑ i:F4 k,∑ j:F4 k,η i*W i j*η j)
 (e:∀ a b:F4 k,Relation.ReflTransGen (fun x y=>x≠y/\0<W x y) a b)
 (n:∀ i j:F4 k,i≠j->0<W i j->W i j^2=W i i*W j j) :
 ∃ v:F4 k->I,(∀ i,0<v i)/\∀ i j,W i j=v i*v j:=by
 have G:∀ i:F4 k,0<=W i i:=fun i=>(by have h:=g (Pi.single i (1:I));have q2:∑ a:F4 k,∑ b:F4 k,(Pi.single i (1:I):F4 k->I) a*W a b*(Pi.single i (1:I):F4 k->I) b=W i i:=(by simp[Pi.single_apply]);linarith);have w:∀ i:F4 k,0<W i i:=fun i=>(by let K:F4 k := if i=0 then 1 else 0;have Q:i≠K:=(by dsimp[K];split_ifs with hi0;{rw[hi0];exact Fin.zero_ne_one};{exact hi0});have M:∃ j:F4 k,i≠j/\0<W i j:=(by rcases Relation.ReflTransGen.cases_head (e i K) with q2 | ⟨j,F,_⟩;{exact absurd q2 Q};{exact ⟨j,F.1,F.2⟩});obtain⟨j,q1,J⟩:=M;have q3:=n i j q1 J;have X:0<W i i*W j j:=(by rw[<-q3];exact sqP J);have q4:=G i;have q5:=G j;nlinarith);let v:F4 k->I:=fun i=>sqrt (W i i);have z:∀ i,0<v i:=fun i=>sqrt_pos.mpr (w i);have B:∀ i,v i^2=W i i:=fun i=>sq_sqrt (w i).le
 have H:∀ i j:F4 k,i≠j->0<W i j -> ∀ l:F4 k,v j*W i l=v i*W j l:=by
  intro i j q1 J l;have N:W i j=v i*v j:=by have q3:(v i*v j)^2=W i j^2:=(by rw[mul_pow,B i,B j,n i j q1 J]);nlinarith[mPs (z i) (z j),J]
  have O:∀ s:I,0<=2*s*(v j*W i l-v i*W j l)+s^2*W l l:=by
   intro s
   let η:F4 k->I:=fun x =>
    (if x=i then v j else 0)+(if x=j then -v i else 0)+(if x=l then s else 0)
   have Y:=g η;have A:∀ (f:F4 k->I),∑ x:F4 k,η x*f x=v j*f i-v i*f j+s*f l:=fun f=>by dsimp[η];simp only[add_mul,sum_add_distrib,ite_mul,zM0,sum_ite_eq',fMU,if_true];ring
   have h1:∀ a:F4 k,∑ b:F4 k,η a*W a b*η b =η a*(v j*W a i-v i*W a j+s*W a l):=fun a=>by
    have h:=A (fun b=>W a b)
    calc ∑ b,η a*W a b*η b=η a*∑ b,η b*W a b:=by
          rw[mul_sum];exact sCg rfl fun b _=>by ring
      _ = η a*(v j*W a i-v i*W a j+s*W a l):=by rw[h]
   simp_rw[h1] at Y;rw[A] at Y;rw[d j i,d l i,d l j,<-B i,<-B j,N] at Y;linarith
  by_contra q6;set Z:=v j*W i l-v i*W j l;have S:Z≠0:=sub_ne_zero.mpr q6;let s0:I:=-Z/(W l l+1);have h:=O s0;have U:0<W l l+1:=(by linarith[w l]);have q0:2*s0*Z+s0^2*W l l=-(Z^2*(W l l+2))/(W l l+1)^2:=(by dsimp[s0];field_simp[U.ne'];ring);rw[q0] at h
  have q7:-(Z^2*(W l l+2))/(W l l+1)^2<0:=by
   refine div_neg_of_neg_of_pos ?_ (sqP U)
   have:0<Z^2*(W l l+2):=mPs (sqP (abs_pos.mpr S) |>.trans_eq (sqA Z)) (by linarith[w l]);linarith
  linarith
 have T:∀ i j l:F4 k,W i l/v i=W j l/v j:=by
  intro i j l
  induction (e i j) with
  | refl=>rfl
  | @tail b c _ F ih =>
   rw[ih];have h:=H b c F.1 F.2 l;rw[div_eq_div_iff (z b).ne' (z c).ne'];linarith
 refine⟨v,z,fun i j=>?_⟩
 have h:=T i j j;rw[<-B j,sq,mul_div_cancel_right₀ (v j) (z j).ne'] at h;exact(div_eq_iff (z i).ne').mp h |>.trans (mul_comm _ _)
lemma regGR {k:ℕ} {t:I} (F:0<t)
 {U:F4 k->S3 k} (K:∀ l,‖U l‖=1) (_hUinj:Injective U)
 (W:F4 k->F4 k->I)
 (A:∀ i j,W i j=W j i)
 (G:∀ η:F4 k->I,0<=∑ i:F4 k,∑ j:F4 k,η i*W i j*η j)
 (B:∀ a b:F4 k,Relation.ReflTransGen (fun x y=>x≠y/\0<W x y) a b)
 (J:∀ i:F4 k,∑ j:F4 k,W i j•U j=0)
 (H:∃ u₀:S3 k,‖u₀‖=1/\∀ l:F4 k,⟪U l,u₀⟫<t)
 (g:∀ i m:F4 k,i≠m->0<W i m -> ∃ x_in:S3 k,‖x_in‖<1/\⟪U i,x_in⟫=t/\⟪U m,x_in⟫=t /\ ∀ l:F4 k,⟪U l,x_in⟫<=t)
 (n:∀ i j:F4 k,i≠j->0<W i j->W i j^2=W i i*W j j)
 (d:∀ i j m:F4 k,i≠j->m≠i->m≠j->0<W i j->0<W i m -> (∃ x_ext:S3 k,(∀ l:F4 k,⟪U l,x_ext⟫<=t) /\ ⟪U i,x_ext⟫=t/\⟪U m,x_ext⟫=t/\1<‖x_ext‖) -> ⟪U i,U m⟫=⟪U j,U m⟫) :
 ∀ i j:F4 k,i≠j->⟪U i,U j⟫=-((k+3:I)⁻¹):=by
 obtain⟨v,X,z3⟩:=wRk1 W A G B n;have N:∀ i j:F4 k,0<W i j:=fun i j=>(by rw[z3 i j];exact mPs (X i) (X j));have w5:∑ j:F4 k,v j•U j=0:=by have h0:=J 0;simp_rw[z3 0,mul_smul,<-smul_sum] at h0;exact(smul_eq_zero.mp h0).resolve_left (X 0).ne'
 have qs:∃ c:I,∀ i j:F4 k,i≠j->⟪U i,U j⟫=c:=by
  let M:Submodule I (S3 k):=span I (Set.range U)
  by_cases p3:finrank I M=k+3
  ·
   have qm:M=⊤ :=Submodule.eq_top_of_finrank_eq (by rw[p3,fES]);let w6:I:=∑ j:F4 k,v j;have qa:0<w6:=sum_pos (fun j _=>X j) Finset.univ_nonempty;let β:F4 k->I:=fun j=>v j/w6;have S:∀ j,0<β j:=fun j=>dPs (X j) qa;have qt:∑ j:F4 k,β j=1:=(by dsimp[β];rw[<-Finset.sum_div,div_self qa.ne']);have qf:∑ j:F4 k,β j•U j=0:=by dsimp[β];simp_rw[div_eq_inv_mul,mul_smul,<-smul_sum,w5,smul_zero]
   have qn:∀ l:F4 k,∃ x:S3 k,(∀ m:F4 k,m≠l->⟪U m,x⟫=t)/\⟪U l,x⟫=t-t/β l:=by
    intro l
    let T:S3 k →ₗ[I] ({m:F4 k // m≠l}->I) :=
     { toFun:=fun x m=>⟪U m.1,x⟫
       map_add':=fun x y=>by ext m;exact iAR _ _ _
       map_smul':=fun r x=>by ext m;exact iSR _ _ _ }
    have z6:Injective T:=by
     rw[injective_iff_map_eq_zero];intro x hx;have q9:∀ m:F4 k,m≠l->⟪U m,x⟫=0:=fun m hm=>congrFun hx ⟨m,hm⟩;have qu:⟪U l,x⟫=0:=(by have h0:⟪∑ j:F4 k,β j•U j,x⟫=0:=(by rw[qf,i0L]);rw[sum_inner,<-aSE _ _ (fMU l)] at h0;have Y:∑ j∈uE l,⟪β j•U j,x⟫=0 :=sum_eq_zero fun j hj=>(by rw[iSL,q9 j (nME hj),m0]);rw[Y,aZ,iSL] at h0;exact(mul_eq_zero.mp h0).resolve_left (S l).ne');have qg:∀ j:F4 k,⟪U j,x⟫=0:=fun j=>by by_cases z2:j=l;exact z2 ▸ qu;exact q9 j z2
     have qc:x∈Mᗮ:=by
      rw[mem_orthogonal];intro y hy;refine span_induction (fun z hz=>?_) (by simp)
       (fun a b _ _ ha hb=>by rw[iAL,ha,hb,aZ])
       (fun r a _ ha=>by rw[iSL,ha,m0]) hy
      rcases hz with⟨j,rfl⟩;exact qg j
     rw[qm] at qc;exact inner_self_eq_zero.mp ((mem_orthogonal ⊤ x).mp qc x trivial)
    have w8:Fintype.card {m:F4 k // m≠l}=k+3:=(by rw[Fintype.card_subtype_compl,card_fin,Fintype.card_unique];omega);have qv:Function.Surjective T :=LinearMap.injective_iff_surjective_of_finrank_eq_finrank
     (by rw[fES,Module.finrank_pi,w8]) |>.mp z6
    obtain⟨x,hx⟩:=qv (fun _=>t);have qw:∀ m:F4 k,m≠l->⟪U m,x⟫=t:=fun m hm=>congrFun hx ⟨m,hm⟩;have z7:⟪U l,x⟫=t-t/β l:=(by have h0:⟪∑ j:F4 k,β j•U j,x⟫=0:=(by rw[qf,i0L]);rw[sum_inner,<-aSE _ _ (fMU l)] at h0;have Y:∑ j∈uE l,⟪β j•U j,x⟫=(1-β l)*t:=(by have h1:∀ j∈uE l,⟪β j•U j,x⟫=β j*t:=fun j hj=>(by rw[iSL,qw j (nME hj)]);rw[sCg rfl h1,<-sum_mul];have q5:∑ j∈uE l,β j=1-β l:=(by have:=aSE Finset.univ β (fMU l);linarith);rw[q5]);rw[Y,iSL] at h0;field_simp[(S l).ne'];linarith);exact ⟨x,qw,z7⟩
   choose xV q4 hxV_self using qn;obtain⟨u₀,qd,qq⟩:=H
   have w9:∃ R:I,1<R/\∀ j:F4 k,R*⟪U j,u₀⟫<=t:=by
    have pa:∀ᶠ R:I in 𝓝[>] 1,1<R:=self_mem_nhdsWithin
    have pc:∀ᶠ R:I in 𝓝[>] 1,∀ j:F4 k,R*⟪U j,u₀⟫<=t:=by
     refine eventually_all.mpr fun j=>?_
     have hc:Ct fun R:I=>R*⟪U j,u₀⟫:=ctI.mul ctC;have h1:(1:I)*⟪U j,u₀⟫<t:=(by simpa using qq j);have p0:∀ᶠ R:I in 𝓝[>] 1,R*⟪U j,u₀⟫<t :=nWL (hc.continuousAt.eventually (gt_mem_nhds h1));exact p0.mono fun _ h=>h.le
    exact(pa.and pc).exists
   obtain⟨R,pt,z4⟩:=w9;let O:S3 k:=R•u₀;have z8:1<‖O‖:=(by dsimp[O];rw[nSmul,aOP (by linarith),qd,m1];exact pt);let w:F4 k->I:=fun l=>β l*(t-⟪U l,O⟫)/t;have qx:∀ l,0<=w l:=fun l=>(by dsimp[w,O];rw[iSR];exact div_nonneg (mNN (S l).le (by linarith[z4 l])) F.le);have z9:∑ l:F4 k,w l=1:=by dsimp[w];rw[<-Finset.sum_div];have pd:∑ l:F4 k,β l*(t-⟪U l,O⟫)=t:=(by have h1:∀ l:F4 k,β l*(t-⟪U l,O⟫)=β l*t-⟪β l•U l,O⟫:=fun l=>(by rw[iSL];ring);simp_rw[h1,sum_sub_distrib,<-sum_mul,qt,oM,<-sum_inner,qf,i0L,sZ]);rw[pd,div_self F.ne']
   have qb:∑ l:F4 k,w l•xV l=O:=by
    have p1:∀ m:F4 k,⟪U m,∑ l:F4 k,w l•xV l-O⟫=0:=fun m=>by rw[iSuR,inner_sum,<-aSE _ _ (fMU m)];have Y:∑ l∈uE m,⟪U m,w l•xV l⟫=(1-w m)*t:=(by have h1:∀ l∈uE m,⟪U m,w l•xV l⟫=w l*t:=fun l hl=>(by rw[iSR,q4 l m (nME hl).symm]);rw[sCg rfl h1,<-sum_mul];have q5:∑ l∈uE m,w l=1-w m:=(by have:=aSE Finset.univ w (fMU m);linarith);rw[q5]);rw[Y,iSR,hxV_self m];dsimp[w];field_simp[F.ne',(S m).ne'];ring
    have q3:∑ l:F4 k,w l•xV l-O∈Mᗮ:=by
     rw[mem_orthogonal];intro y hy;refine span_induction (fun z hz=>?_) (by simp)
      (fun a b _ _ ha hb=>by rw[iAL,ha,hb,aZ])
      (fun r a _ ha=>by rw[iSL,ha,m0]) hy
     rcases hz with⟨m,rfl⟩;exact p1 m
    rw[qm] at q3;exact sub_eq_zero.mp (inner_self_eq_zero.mp ((mem_orthogonal ⊤ _).mp q3 _ trivial))
   have qy:∃ ll:F4 k,1<‖xV ll‖:=by
    by_contra w7;push Not at w7
    have pu:‖O‖<=1:=by
     rw[<-qb]
     calc ‖∑ l:F4 k,w l•xV l‖
       <= ∑ l:F4 k,‖w l•xV l‖:=norm_sum_le _ _
       _ = ∑ l:F4 k,w l*‖xV l‖:=by
           refine sCg rfl fun l _=>?_
           rw[nSmul,aON (qx l)]
       _ <=∑ l:F4 k,w l*1:=sum_le_sum fun l _ =>
           mML (w7 l) (qx l)
       _ = 1:=by simp[z9]
    linarith
   obtain⟨ll,hℓ_norm⟩:=qy;have qp:∀ j:F4 k,⟪U j,xV ll⟫<=t:=fun j=>by by_cases z2:j=ll;{subst z2;rw[hxV_self j];have:0<t/β j:=dPs F (S j);linarith};{rw[q4 ll j z2]}
   have q6:∀ i m:F4 k,i≠ll->m≠i->m≠ll->⟪U i,U m⟫=⟪U ll,U m⟫ := fun i m hiℓ w3 hmℓ =>
    d i ll m hiℓ w3 hmℓ (N i ll) (N i m)
     ⟨xV ll,qp,q4 ll i hiℓ,q4 ll m hmℓ,hℓ_norm⟩
   let Q:F4 k := if ll=0 then 1 else 0;have qz:Q≠ll:=(by dsimp[Q];split_ifs with h0;{rw[h0];exact Fin.zero_ne_one.symm};{exact Ne.symm h0});refine⟨⟪U ll,U Q⟫,fun a b qk=>?_⟩
   have q1:∀ x:F4 k,x≠ll->⟪U ll,U x⟫=⟪U ll,U Q⟫:=by
    intro x hxℓ
    by_cases pq:x=Q;{rw[pq]}
    ·
     have w1:({ll,Q,x}:Finset (F4 k)).card<=3 :=lTr (Finset.card_insert_le _ _) (Nat.succ_le_succ (lTr (Finset.card_insert_le _ _) (by simp)));have q2:(Finset.univ \ ({ll,Q,x}:Finset (F4 k))).Nonempty:=(by rw[Finset.nonempty_iff_ne_empty];intro hemp;have pe:Finset.univ⊆({ll,Q,x}:Finset (F4 k)):=Finset.sdiff_eq_empty_iff_subset.mp hemp;have w2:=Finset.card_le_card pe;rw[card_univ,card_fin] at w2;omega);obtain⟨z,hz⟩:=q2;have Z:=(Finset.mem_sdiff.mp hz).2;simp only[Finset.mem_insert,Finset.mem_singleton,not_or] at Z
     rcases Z with⟨hzℓ,hza₀,z5⟩
     calc ⟪U ll,U x⟫=⟪U z,U x⟫:=(q6 z x hzℓ (Ne.symm z5) hxℓ).symm
       _ = ⟪U x,U z⟫:=iComm _ _
       _ = ⟪U ll,U z⟫:=q6 x z hxℓ z5 hzℓ
       _ = ⟪U Q,U z⟫:=(q6 Q z qz hza₀ hzℓ).symm
       _ = ⟪U z,U Q⟫:=iComm _ _
       _ = ⟪U ll,U Q⟫:=q6 z Q hzℓ (Ne.symm hza₀) qz
   by_cases haℓ:a=ll;{subst haℓ;exact q1 b qk.symm}
   . by_cases hbℓ:b=ll
     . subst hbℓ;rw[iComm];exact q1 a qk
     . rw[q6 a b haℓ qk.symm hbℓ];exact q1 b hbℓ
  ·
   have pf:finrank I M<k+3:=(by have w2:finrank I M<=k+3:=(by simpa [fES] using Submodule.finrank_le M);omega);have qh:0<finrank I Mᗮ:=(by have:=fAFO M;rw[fES] at this;omega);obtain⟨⟨qe,p6⟩,qj⟩:=Module.finrank_pos_iff_exists_ne_zero.mp qh;have q7:0<‖qe‖:=nP fun h=>qj (Subtype.ext h);let e:S3 k:=‖qe‖⁻¹•qe;have z0:‖e‖=1:=(by rw[nSmul,aOP (iP q7),iMC q7.ne']);have q8:∀ l:F4 k,⟪U l,e⟫=0:=fun l=>(by have h1:⟪U l,qe⟫=0:=(mem_orthogonal M qe).mp p6 (U l) (subset_span ⟨l,rfl⟩);dsimp[e];rw[iSR,h1,m0]);have q0:∀ i j m:F4 k,i≠j->m≠i->m≠j->⟪U i,U m⟫=⟪U j,U m⟫:=by intro i j m p5 w3 ps;obtain⟨x_in,p9,p7,p8,qr⟩:=g i m w3.symm (N i m);let x_ext:S3 k:=x_in+(2:I)•e;have qi:1<‖x_ext‖:=(by have pg:=norm_sub_norm_le ((2:I)•e) (-x_in);rw[sub_neg_eq_add,add_comm ((2:I)•e) x_in,norm_neg,nSmul,aOP two_pos,z0,m1] at pg;linarith);refine d i j m p5 w3 ps (N i j) (N i m) ⟨x_ext,?_,?_,?_,qi⟩;{intro l;dsimp[x_ext];rw[iAR,iSR,q8 l,m0,aZ];exact qr l};{dsimp[x_ext];rw[iAR,iSR,q8 i,m0,aZ];exact p7};{dsimp[x_ext];rw[iAR,iSR,q8 m,m0,aZ];exact p8}
   refine⟨⟪U 0,U 1⟫,fun a b qk=>?_⟩
   have h0:∀ x:F4 k,x≠0->⟪U 0,U x⟫=⟪U 0,U 1⟫:=by
    intro x pm
    by_cases pr:x=1;{rw[pr]}
    . have w1:({0,1,x}:Finset (F4 k)).card<=3 :=lTr (Finset.card_insert_le _ _) (Nat.succ_le_succ (lTr (Finset.card_insert_le _ _) (by simp)));have q2:(Finset.univ \ ({0,1,x}:Finset (F4 k))).Nonempty:=(by rw[Finset.nonempty_iff_ne_empty];intro hemp;have w2:=Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp);rw[card_univ,card_fin] at w2;omega);obtain⟨z,hz⟩:=q2;have Z:=(Finset.mem_sdiff.mp hz).2;simp only[Finset.mem_insert,Finset.mem_singleton,not_or] at Z
      rcases Z with⟨w4,pn,z5⟩
      calc ⟪U 0,U x⟫=⟪U z,U x⟫:=q0 0 z x (Ne.symm w4) pm (Ne.symm z5)
        _ = ⟪U x,U z⟫:=iComm _ _
        _ = ⟪U 0,U z⟫:=q0 x 0 z pm z5 w4
        _ = ⟪U 1,U z⟫:=q0 0 1 z Fin.zero_ne_one w4 pn
        _ = ⟪U z,U 1⟫:=iComm _ _
        _ = ⟪U 0,U 1⟫:=q0 z 0 1 w4 (Ne.symm pn) Fin.zero_ne_one.symm
   by_cases pk:a=0;{subst pk;exact h0 b qk.symm}
   . by_cases p4:b=0
     . subst p4;rw[iComm];exact h0 a qk
     . rw[q0 a 0 b pk qk.symm p4];exact h0 b p4
 obtain⟨c,hc⟩:=qs;have qa:0<∑ j:F4 k,v j:=sum_pos (fun j _=>X j) Finset.univ_nonempty;have ph:∀ i:F4 k,(1-c)*v i+c*(∑ j:F4 k,v j)=0:=fun i=>by have h0:⟪U i,∑ j:F4 k,v j•U j⟫=0:=(by rw[w5,inner_zero_right]);rw[inner_sum,<-aSE _ _ (fMU i),iSR,iSelf,K i,oP,m1] at h0;have Y:∑ j∈uE i,⟪U i,v j•U j⟫=c*(∑ j:F4 k,v j-v i):=(by have h1:∀ j∈uE i,⟪U i,v j•U j⟫=v j*c:=fun j hj=>(by rw[iSR,hc i j (nME hj).symm]);rw[sCg rfl h1,<-sum_mul,mul_comm];congr 1;have:=aSE Finset.univ v (fMU i);linarith);rw[Y] at h0;linarith
 have pj:(1+(k+3:I)*c)*(∑ j:F4 k,v j)=0:=by
  have z1:∑ i:F4 k,((1-c)*v i+c*(∑ j:F4 k,v j))=0 :=sum_eq_zero fun i _=>ph i;rw[sum_add_distrib,<-mul_sum,sum_const,card_univ,card_fin,nsmul_eq_mul] at z1
  push_cast at z1;linarith
 have p2:c=-((k+3:I)⁻¹):=(by have h1:1+(k+3:I)*c=0:=(mul_eq_zero.mp pj).resolve_right qa.ne';have pp:(k+3:I)≠0:=(by positivity);field_simp[pp];linarith);intro i j p5;rw[hc i j p5,p2]
lemma cCVEqRG {k:ℕ} {t:I}
 {U V:F4 k->S3 k}
 (n:∀ l,‖U l‖=1) (w:∀ l,‖V l‖=1)
 (d:∀ i j:F4 k,i≠j->⟪U i,U j⟫=-((k+3:I)⁻¹))
 (e:∀ i j:F4 k,i≠j->⟪V i,V j⟫=-((k+3:I)⁻¹)) :
 volume (cC U t)=volume (cC V t):=by
 have A:∀ (W:F4 k->S3 k),(∀ l,‖W l‖=1) -> (∀ i j,i≠j->⟪W i,W j⟫=-((k+3:I)⁻¹))->∑ l:F4 k,W l=0:=by
  intro W hW X
  have H:‖∑ l:F4 k,W l‖^2=0:=by
   rw[<-iSelf,sum_inner]
   have J:∀ a:F4 k,⟪W a,∑ b:F4 k,W b⟫=0:=fun a=>by
    rw[inner_sum,<-aSE _ _ (fMU a),iSelf,hW a,oP]
    have K:∑ b∈uE a,⟪W a,W b⟫=-1:=by
     rw[sCg rfl fun b hb=>X a b (nME hb).symm,sum_const,card_erase_of_mem (fMU a),card_univ,card_fin,show k+4-1=k+3 by omega,nsmul_eq_mul]
     push_cast;field_simp[(by positivity:(k+3:I)≠0)]
    linarith
   exact sum_eq_zero fun a _=>J a
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp H)
 have Z:∀ (W:F4 k->S3 k),(∀ l,‖W l‖=1) -> (∀ i j,i≠j->⟪W i,W j⟫=-((k+3:I)⁻¹)) -> LinearIndependent I (fun m:Fin (k+3)=>W m.castSucc):=by intro W hW X;rw[Fintype.linearIndependent_iff];intro g hg;have H:‖∑ m:Fin (k+3),g m•W m.castSucc‖^2=0:=(by rw[hg,norm_zero,zero_pow tN0]);rw[<-iSelf,sum_inner] at H;have M:∑ a:Fin (k+3),⟪g a•W a.castSucc,∑ b:Fin (k+3),g b•W b.castSucc⟫ =(1+(k+3:I)⁻¹)*(∑ a:Fin (k+3),g a^2)-(k+3:I)⁻¹*(∑ a:Fin (k+3),g a)^2:=(by have J:∀ a:Fin (k+3),⟪g a•W a.castSucc,∑ b:Fin (k+3),g b•W b.castSucc⟫ =(1+(k+3:I)⁻¹)*g a^2-(k+3:I)⁻¹*g a*(∑ b:Fin (k+3),g b):=fun a=>(by rw[inner_sum,<-aSE _ _ (fMU a),iSL1,iSR,cTr,iSelf,hW a.castSucc,oP,m1];have K:∑ b∈uE a,⟪g a•W a.castSucc,g b•W b.castSucc⟫ =-((k+3:I)⁻¹)*g a*(∑ b:Fin (k+3),g b-g a):=(by have h1:∀ b∈uE a,⟪g a•W a.castSucc,g b•W b.castSucc⟫ =-((k+3:I)⁻¹)*g a*g b:=fun b hb=>(by rw[iSL1,iSR,cTr,X a.castSucc b.castSucc (fun h=>nME hb (Fin.castSucc_injective _ h).symm)];ring);rw[sCg rfl h1,<-mul_sum];congr 1;have:=aSE Finset.univ g (fMU a);linarith);rw[K];ring);simp_rw[J,sum_sub_distrib,<-mul_sum,<-sum_mul];rw[<-mul_sum];ring);rw[M] at H;have q7:(∑ a:Fin (k+3),g a)^2<=(k+3:I)*∑ a:Fin (k+3),g a^2:=(by have q8:0<=∑ a:Fin (k+3),∑ b:Fin (k+3),(g a-g b)^2 :=sum_nonneg fun a _=>sum_nonneg fun b _=>sq_nonneg _;have q6:∑ a:Fin (k+3),∑ b:Fin (k+3),(g a-g b)^2 =2*(k+3:I)*∑ a:Fin (k+3),g a^2-2*(∑ a:Fin (k+3),g a)^2:=(by have h1:∀ a:Fin (k+3),∑ b:Fin (k+3),(g a-g b)^2 =(k+3:I)*g a^2-2*g a*∑ b:Fin (k+3),g b+∑ b:Fin (k+3),g b^2:=fun a=>(by have:∀ b:Fin (k+3),(g a-g b)^2=g a^2-2*g a*g b+g b^2:=fun b=>(by ring);simp_rw[this,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,card_fin,nsmul_eq_mul,<-mul_sum];push_cast;ring);simp_rw[h1,sum_add_distrib,sum_sub_distrib,<-mul_sum,<-sum_mul,sum_const,card_univ,card_fin,nsmul_eq_mul];rw[<-mul_sum];push_cast;ring);linarith);have F:∑ a:Fin (k+3),g a^2=0:=(by have q0:(0:I)<k+3:=(by positivity);have h2:(k+3:I)⁻¹*(∑ a:Fin (k+3),g a)^2<=∑ a:Fin (k+3),g a^2:=(by rw[inv_mul_le_iff₀ q0];linarith);have h3:(k+3:I)⁻¹*(∑ a:Fin (k+3),g a^2)<=0:=(by linarith);have h4:∑ a:Fin (k+3),g a^2<=0:=nonpos_of_mul_nonpos_right h3 (iP q0);exact le_antisymm h4 (sum_nonneg fun a _=>sq_nonneg _));intro m;have q1:g m^2<=0 :=lTr (single_le_sum (fun a _=>sq_nonneg (g a)) (fMU m)) F.le;exact sq_eq_zero_iff.mp (le_antisymm q1 (sq_nonneg _))
 let Y:Module.Basis (Fin (k+3)) I (S3 k) :=
  basisOfLinearIndependentOfCardEqFinrank (Z U n d) (by rw[card_fin,fES])
 let bV:Module.Basis (Fin (k+3)) I (S3 k) :=
  basisOfLinearIndependentOfCardEqFinrank (Z V w e) (by rw[card_fin,fES])
 have T:∀ m:Fin (k+3),Y m=U m.castSucc:=fun m=>(by simp[Y,coe_basisOfLinearIndependentOfCardEqFinrank]);have q5:∀ m:Fin (k+3),bV m=V m.castSucc:=fun m=>(by simp[bV,coe_basisOfLinearIndependentOfCardEqFinrank]);let B:S3 k ≃ₗ[I] S3 k:=Y.equiv bV (Equiv.refl _);have z:∀ m:Fin (k+3),B (U m.castSucc)=V m.castSucc:=fun m=>by rw[<-T m,<-q5 m];simp[B]
 have G:∀ x y:S3 k,⟪B x,B y⟫=⟪x,y⟫:=fun x y=>by
  have hx:=(Y.sum_repr x).symm;have hy:=(Y.sum_repr y).symm
  conv_lhs=>rw[hx,hy]
  conv_rhs=>rw[hx,hy]
  simp only[map_sum,map_smul,sum_inner,inner_sum,iSL1,inner_smul_right,cTr];refine sCg rfl fun a _=>cA ((Y.repr y a) * ·) (sCg rfl fun b _=>?_)
  rw[T a,T b,z a,z b]
  by_cases q4:b=a;{subst q4;rw[iSelf,iSelf,n _,w _]};{have q2:b.castSucc≠a.castSucc:=fun h=>q4 (Fin.castSucc_injective _ h);rw[d _ _ q2,e _ _ q2]}
 let Q:S3 k ≃ₗᵢ[I] S3 k :=
  { toLinearEquiv:=B
    norm_map':=fun x=>by
     have H:‖B x‖^2=‖x‖^2:=by rw[<-iSelf,<-iSelf,G]
     nlinarith[nNN (B x),nNN x] }
 have N:∀ l:F4 k,Q (U l)=V l:=fun l=>by
  refine Fin.lastCases ?_ z l
  have O:U (Fin.last (k+3))=-(∑ m:Fin (k+3),U m.castSucc):=(by have h0:=A U n d;rw[Fin.sum_univ_castSucc] at h0;exact eq_neg_of_add_eq_zero_right h0);have S:V (Fin.last (k+3))=-(∑ m:Fin (k+3),V m.castSucc):=(by have h0:=A V w e;rw[Fin.sum_univ_castSucc] at h0;exact eq_neg_of_add_eq_zero_right h0);rw[O,S,map_neg,map_sum];congr 1;exact sCg rfl fun m _=>z m
 have q3:Q ⁻¹' cC V t=cC U t:=by
  ext x;simp only[mem_preimage,cC,mem_ofPred_eq,Q.norm_map];refine and_congr_right fun _=>forall_congr' fun l=>?_
  rw[<-N l,Q.inner_map_map]
 rw[<-q3];exact Q.measurePreserving.measure_preimage_emb Q.toHomeomorph.measurableEmbedding _
lemma active_abs_inner_lt_one {k:ℕ} {t:I} {U:F4 k->S3 k}
 {i j:F4 k} (e:i≠j) (d:0<W U t i j) : |⟪U i,U j⟫| < 1:=by
 by_contra h;rw[W_eq_W_off U t e] at d;dsimp[W_off] at d;rw[if_neg h] at d;exact lt_irrefl 0 d
lemma active_point_of_W_pos {k:ℕ} {t:I} (j:0<t)
 {U:F4 k->S3 k} (e:∀ l,‖U l‖=1) (g:Injective U)
 {i m:F4 k} (h:i≠m) (d:0<W U t i m) :
 ∃ x_in:S3 k,‖x_in‖<1/\⟪U i,x_in⟫=t/\⟪U m,x_in⟫=t /\ ∀ l:F4 k,l≠i->l≠m->⟪U l,x_in⟫<t:=by
 have n : |⟪U i,U m⟫| < 1:=active_abs_inner_lt_one h d;let z:=rF (U i) (U m) (e i) (e m) n;have B:=rFR (e i) (e m) n;have F:0<(volume (z ⁻¹' {x:S3 k | rC (U i) (U m) t+x∈plP U t /\ ‖rC (U i) (U m) t+x‖<1})).toReal:=(by rw[W_eq_W_off U t h] at d;dsimp[W_off] at d;rw[if_pos n] at d;rw[<-rAEq (e i) (e m) n z B];have H:0<sqrt (1-⟪U i,U m⟫^2):=sqrt_pos.mpr (by have:=aLM n;nlinarith);exact(div_pos_iff_of_pos_right H).mp d);obtain⟨G,A,w⟩:=Chart.arSIP j e g h n z B F;have h1pc:1+⟪U i,U m⟫≠0:=(by have:=aLM n;linarith);refine⟨rC (U i) (U m) t+z G,A,?_,?_,w⟩;{rw[iAR,rFiL,aZ,rC,iSR,iAR,iSelf,e i,oP];exact div_mul_cancel₀ t h1pc};{rw[iAR,rFiR,aZ,rC,iSR,iAR,iSelf,e m,oP,iComm (U i) (U m),add_comm ⟪U i,U m⟫ 1];exact div_mul_cancel₀ t h1pc}
lemma l31AP {k:ℕ} {t:I} (B:0<t) (G:t<1)
 {U:F4 k->S3 k} (g:∀ l,‖U l‖=1) (n:Injective U)
 (F:∀ i:F4 k,∑ j:F4 k,W U t i j•U j=0)
 (A:∀ η:F4 k->I,0<=∑ i:F4 k,∑ j:F4 k,η i*W U t i j*η j)
 {i j:F4 k} (w:i≠j) (d:0<W U t i j) :
 W U t i j^2=W U t i i*W U t j j /\
 ∀ m:F4 k,m≠i->m≠j->0<W U t i m -> (∃ x_ext:S3 k,(∀ l:F4 k,⟪U l,x_ext⟫<=t) /\ ⟪U i,x_ext⟫=t/\⟪U m,x_ext⟫=t/\1<‖x_ext‖) -> ⟪U i,U m⟫=⟪U j,U m⟫:=by
 have J : |⟪U i,U j⟫| < 1:=active_abs_inner_lt_one w d;let ir:=rF (U i) (U j) (g i) (g j) J;have H:=rFR (g i) (g j) J
 let P:Chart k:=⟨t,B,G,U,g,n,i,j,w,J,ir,
  rFiL (g i) (g j) J,rFiR (g i) (g j) J⟩
 have Q:P.wR=W U t i j:=(by rw[W_eq_W_off U t w];dsimp[Chart.wR,Chart.κ,Chart.p,Chart.c,W_off];rw[if_pos J,rAEq (g i) (g j) J ir H,div_eq_inv_mul];congr 3;ext y;exact and_comm);have K:∀ a:F4 k,0<=W U t a a:=fun a=>by have h:=A (Pi.single a 1);simpa [Pi.single_apply] using h
 have qk:W U t i j^2<=W U t i i*W U t j j:=by
  have hq:∀ s:I,0<=W U t i i+2*s*W U t i j+s^2*W U t j j:=fun s=>by
   let η:F4 k->I:=fun x=>(if x=i then 1 else 0)+(if x=j then s else 0);have h:=A η;have hs:∀ f:F4 k->I,∑ x:F4 k,η x*f x=f i+s*f j:=fun f=>by dsimp[η];simp only[add_mul,sum_add_distrib,ite_mul,zM0,oM,sum_ite_eq',fMU,if_true]
   have h1:∀ a,∑ b,η a*W U t a b*η b=η a*(W U t a i+s*W U t a j):=fun a=>by
    calc ∑ b,η a*W U t a b*η b=η a*∑ b,η b*W U t a b:=by
          rw[mul_sum];exact sCg rfl fun b _=>by ring
      _ = η a*(W U t a i+s*W U t a j):=by rw[hs]
   simp_rw[h1] at h;rw[hs] at h;rw[W_symm U t j i] at h;linarith
  by_cases qv:W U t j j=0;{have h1:=hq (-(W U t i i+1)/(2*W U t i j));rw[qv,m0,aZ] at h1;have qg:2*(-(W U t i i+1)/(2*W U t i j))*W U t i j=-(W U t i i+1):=(by field_simp[d.ne']);linarith};{have qx:0<W U t j j:=lLN (K j) (Ne.symm qv);have h1:=hq (-(W U t i j)/W U t j j);have qg:W U t i i+2*(-(W U t i j)/W U t j j)*W U t i j +(-(W U t i j)/W U t j j)^2*W U t j j=(W U t i i*W U t j j-W U t i j^2)/W U t j j:=(by field_simp[qx.ne'];ring);rw[qg] at h1;have:=(div_nonneg_iff.mp h1).resolve_right (by rintro⟨_,h⟩;linarith);linarith}
 have p0:0<W U t i i:=(by nlinarith[K i,K j,sqP d]);have qx:0<W U t j j:=(by nlinarith[K i,K j,sqP d]);have Z:=P.sdCTL (fun l hl=>P.vWNe0 H hl)
 have T:∀ N,0<=N->N<=1->P.uP ((P.C N \ P.C 0)∪(P.C 0 \ P.C N))<⊤:=by
  intro N q2 _;obtain⟨p7,_,z4⟩:=Z;let Sd:=(P.C N \ P.C 0)∪(P.C 0 \ P.C N);have z9:Sd⊆(P.Ks∩{z | z 0<=1})∪(Sd∩{z | 1<=z 0}):=fun z hz=>by by_cases h1:z 0<=1;{left;exact ⟨by rcases hz with⟨ha,_⟩ | ⟨ha,_⟩ <;> exact ha.1,h1⟩};{right;exact ⟨hz,le_of_not_ge h1⟩}
  calc P.uP Sd<=P.uP ((P.Ks∩{z | z 0<=1})∪(Sd∩{z | 1<=z 0})):=mMn z9
    _ <=P.uP (P.Ks∩{z | z 0<=1})+P.uP (Sd∩{z | 1<=z 0}):=measure_union_le _ _
    _ < ⊤:=add_lt_top.mpr ⟨P.uPKF 1,lLe (z4 N 1 q2 zLt1) ofReal_lt_top⟩
 have q4:HasDerivWithinAt (fun N:I=>P.rM (P.C N)) (P.wR-W U t i i) (Ici 0) 0:=by rw[Q];exact P.rMD0 Z (uwFS g (W U t) F w P.h1mc.ne')
 have q5:HasDerivWithinAt (fun N:I=>P.rM (P.C N)) (W U t j j-P.wR) (Iic 1) 1:=by
  have q6:LinearMap.range P.swap.ir.toLinearMap =(span I ({P.swap.U P.swap.i,P.swap.U P.swap.j}:Set (S3 k)))ᗮ:=(by change LinearMap.range ir.toLinearMap=(span I ({U j,U i}:Set (S3 k)))ᗮ;rw[pair_comm,H]);have q0:=P.swap.sdCTL (fun l hl=>P.swap.vWNe0 q6 hl);have w1:=P.swap.rMD0 q0 (uwFS g (W U t) F w.symm P.swap.h1mc.ne');have qm:(fun N:I=>P.swap.rM (P.swap.C N)) =ᶠ[𝓝[Ici 0] 0]
   fun N:I=>P.rM (P.C (1-N))-P.rM (P.C 1):=by
   refine eventually_of_mem (inter_mem self_mem_nhdsWithin (nWL (Iio_mem_nhds zLt1)))
    fun N ⟨h0,h1⟩=>P.swRMC T h0 h1.le
  have qy:HasDerivWithinAt (fun N:I=>P.rM (P.C (1-N))-P.rM (P.C 1))
   (W U t j i-W U t j j) (Ici 0) 0 :=
   w1.congr_of_eventuallyEq qm.symm (P.swRMC T le_rfl zL1).symm
  have h1:=hd1Rev (f:=fun N=>P.rM (P.C N)) qy;have w2:-(W U t j i-W U t j j)=W U t j j-P.wR:=(by rw[W_symm U t j i,Q];ring);rwa[w2] at h1
 have w3:∀ {X Y:Set (S2 k)},IsCompact X->IsCompact Y->X⊆P.Ks->Y⊆P.Ks -> ∀ {M:I},0<M->M<1->min (P.uP X) (P.uP Y)<=P.uP ((1-M)•X+M•Y):=by
  intro X Y hX hY z1 z2 M w8 p5;let e:=WithLp.equiv 2 (Fin (k+2)->I);have p1:MeasurePreserving e volume volume:=volume_preserving_ofLp (Fin (k+2));have qu:MeasurableEmbedding e:=(MeasurableEquiv.toLp 2 (Fin (k+2)->I)).symm.measurableEmbedding
  have O:∀ {S:Set (S2 k)},MS S->(∀ z∈S,0<z 0) -> P.uP S=ofReal P.κ⁻¹*bM (k+1) (e '' S):=by
   intro S z3 p6;have w4:MS (e '' S):=qu.measurableSet_image.mpr z3;rw[P.uPApp z3,bMApp w4,<-lintegral_const_mul _ (mBD (k+1))];rw[<-p1.setLIntegral_comp_preimage_emb qu,e.preimage_image];refine setLIntegral_congr_fun z3 fun z hz=>?_
   have w5:0<z 0:=p6 z hz;unfold Chart.pD bD;rw[if_pos w5,if_pos (show 0<e z 0 from w5),<-ofReal_mul (iP P.hκP).le];rfl
  have p2:IsCompact (e '' X):=hX.image (PiLp.continuous_ofLp 2 _);have p3:IsCompact (e '' Y):=hY.image (PiLp.continuous_ofLp 2 _);have qd:e '' ((1-M)•X+M•Y)=(1-M)•(e '' X)+M•(e '' Y):=(by ext v;constructor;{rintro⟨_,⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩,rfl⟩;exact ⟨_,⟨e x,⟨x,hx,rfl⟩,rfl⟩,_,⟨e y,⟨y,hy,rfl⟩,rfl⟩,rfl⟩};{rintro⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,_,⟨_,⟨y,hy,rfl⟩,rfl⟩,rfl⟩;exact ⟨(1-M)•x+M•y,⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩,rfl⟩});have q7:(1-M)•X+M•Y⊆P.Ks:=(by rintro _ ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩;exact P.cvKs (z1 hx) (z2 hy) (by linarith) w8.le (by ring));have q1:IsCompact ((1-M)•X+M•Y) :=(hX.image (continuous_const_smul (1-M))).add (hY.image (continuous_const_smul M));rw[O hX.measurableSet (fun z hz=>(z1 hz).1),O hY.measurableSet (fun z hz=>(z2 hz).1),O q1.measurableSet (fun z hz=>(q7 hz).1),qd];have qh:=PB.bMComp (m:=k+1) p2 p3
   (fun v ⟨z,hz,hv⟩=>hv ▸ (z1 hz).1) (fun v ⟨z,hz,hv⟩=>hv ▸ (z2 hz).1) w8 p5
  rcases le_total (bM (k+1) (e '' X)) (bM (k+1) (e '' Y)) with z7 | z7;{rw[min_eq_left z7] at qh;exact lTr (min_le_left _ _) (by gcongr)};{rw[min_eq_right z7] at qh;exact lTr (min_le_right _ _) (by gcongr)}
 have qz:∃ qa:S1 k,‖P.p+P.ir qa‖<1 /\ ∀ l∈(uE P.i).erase P.j,⟪P.U l,P.p+P.ir qa⟫<P.t:=(by have qe:0<(volume (ir ⁻¹' {x:S3 k | rC (U i) (U j) t+x∈plP U t /\ ‖rC (U i) (U j) t+x‖<1})).toReal:=(by have h:=Q.symm ▸ d;dsimp[Chart.wR] at h;have z0:{y:S1 k | ‖P.p+P.ir y‖<1/\∀ l,⟪P.U l,P.p+P.ir y⟫<=P.t} =ir ⁻¹' {x:S3 k | rC (U i) (U j) t+x∈plP U t /\ ‖rC (U i) (U j) t+x‖<1}:=(by ext y;exact and_comm);rw[z0] at h;exact(mul_pos_iff_of_pos_left (iP P.hκP)).mp h);obtain⟨qa,p8,p9⟩:=Chart.arSIP B g n w J ir H qe;exact ⟨qa,p8,fun l hl=>p9 l (nME (mem_of_mem_erase hl)) (nME hl)⟩);obtain⟨qq,qr⟩:=rPC P H
  (W U t i i) (W U t j j) p0 qx (Q.symm ▸ d) (Q.symm ▸ qk)
  T (fun N _ _=>P.cCNI qz N) w3 q4 q5
 refine⟨Q ▸ qq,fun m z8 pa qw ⟨x_ext,q8,qs,qt,q9⟩=>?_⟩
 have qi : |⟪U i,U m⟫| < 1:=active_abs_inner_lt_one z8.symm qw;obtain⟨pf,qf,z5,z6,q3⟩:=active_point_of_W_pos B g n z8.symm qw;have qn:Injective P.Xa:=fun qb qc h=>by have h0:qb 0=qc 0:=(by have w6:=P.hUiX qb;have p4:=P.hUiX qc;rw[h] at w6;exact mul_left_cancel₀ B.ne' (w6.symm.trans p4));have w7:(sf (k+1) qb).2=(sf (k+1) qc).2:=(by apply P.ir.injective;unfold Chart.Xa at h;rw[h0] at h;exact add_left_cancel h);have z0:sf (k+1) qb=sf (k+1) qc:=Prod.ext (by rw[sf1,sf1,h0]) w7;exact(sf (k+1)).injective z0
 have qp:∀ {N:I},0<N->N<1->∀ {z:S2 k},z∈(1-N)•P.C 0+N•P.C 1->0<z 0->‖P.Xa z‖=z 0->z∈P.C 0/\z∈P.C 1 := fun {N} q2 qj {_} hz hpos hsph =>
  sphC P.Xa P.XaCC qn (U i-U j) P.hUiUjX
   (C0:=P.C 0) (C1:=P.C 1) (fun _ h=>h.1) (fun _ h=>h.1) q2 qj hz hpos hsph
 exact tnESC B g w z8 pa J qi
  qf z5 z6 q3 q9 qs qt q8
  (fun N q2 qj x pc pd pe w9=>P.cSCP H qp qr q2 qj pc pd pe w9)
lemma cCInt {k:ℕ} {V g:F4 k->S3 k} {t:I}
 (w:RegT V) (n:∀ l,‖g l‖=1) (d:tC (k+3)<t) (e:t<tP (k+3)) :
 volume (cC V t)<=volume (cC g t):=by
 have H:0<t:=lt_trans (by dsimp[tC];positivity) d;have S:t<1:=lt_trans e (tP_lt_one (by omega));obtain⟨U,X,Q⟩:=exCCM (D:=k+3) H S;have B:Injective U:=minInj (D:=k+3) (by omega) d S X Q;have q3:∃ u₀:S3 k,‖u₀‖=1/\∀ l:F4 k,⟪U l,u₀⟫<t :=exUD (D:=k+3) (by omega) X d;have Y:=uwZero H S X B Q
 have K:∀ (z:F4 k->S3 k),(∀ l,‖z l‖=1)->Injective z -> ∀ i j,i≠j->2*t^2-1<⟪z i,z j⟫ -> (∀ l,l≠i->l≠j->⟪z i,z l⟫+⟪z j,z l⟫<1+⟪z i,z j⟫)->0<W z t i j:=by
  intro z A q0 i j G q1 h3
  have q4:⟪z i,z j⟫<1:=by
   have qb:⟪z i,z j⟫<=1:=by
    calc ⟪z i,z j⟫ <= |⟪z i,z j⟫|:=le_abs_self _
      _ <=‖z i‖*‖z j‖:=aRI _ _
      _ = 1:=by rw[A i,A j,m1]
   refine lLN qb fun h1=>G (q0 (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ?_))))
   rw[nS2,A i,A j,h1];ring
  have F : |⟪z i,z j⟫| < 1:=abs_lt.mpr ⟨by nlinarith[sqP H],q4⟩;let ir:=rF (z i) (z j) (A i) (A j) F;have T:=rAPos H A q0 G q1 h3 ir
   (rFiL (A i) (A j) F) (rFiR (A i) (A j) F)
  rw[W_eq_W_off z t G];dsimp[W_off];rw[if_pos F,rAEq (A i) (A j) F ir (rFR (A i) (A j) F)];exact dPs T (sqrt_pos.mpr (by have:=aLM F;nlinarith))
 have M:∃ N O:F4 k,N≠O/\0<W U t N O:=(by obtain⟨N,O,G,q1,h3⟩:=exCPA H e X B;exact ⟨N,O,G,K U X B N O G q1 h3⟩);have J:=wPSD H S X B Q Y M;have Z:=wConn H e K X B Y M;have qc:=regGR H X B (W U t)
  (W_symm U t) J Z Y q3
  (fun i m qe q2=>by
   obtain⟨q8,h1,h2,h3,h4⟩:=active_point_of_W_pos H X B qe q2
   exact ⟨q8,h1,h2,h3,fun l=>by
    by_cases q6:l=i;{subst q6;exact h2.le}
    . by_cases q7:l=m
      . subst q7;exact h3.le
      . exact(h4 l q6 q7).le⟩)
  (fun i j G q2=>(l31AP H S X B Y J G q2).1)
  (fun i j m G qf qg q9 qa qh =>
   (l31AP H S X B Y J G q9).2 m qf qg qa qh)
 have qd:∀ i j:F4 k,i≠j->⟪V i,V j⟫=-((k+3:I)⁻¹):=fun i j G=>(by have h:=w.2 i j G;have q5:((k+4:ℕ):I)-1=(k+3:I):=(by push_cast;ring);rwa[q5] at h);rw[<-cCVEqRG X w.1 qc qd];exact Q g n
lemma cCMinR {D:ℕ} [NeZero D] (e:2<=D)
 {V U:Fin (D+1)->Sp D} {t:I} (d:RegT V) (g:∀ i,‖U i‖=1) :
 volume (cC V t)<=volume (cC U t):=by
 by_cases j:t<=tC D;{exact cCCovLe e d j}
 . by_cases l:tP D<=t
   . exact cCPakLe e d g l
   . push Not at j l;have n:3<=D:=(by by_contra w;have h:D=2:=(by omega);subst h;linarith[tC_eq_tP_of_two]);obtain⟨k,rfl⟩:∃ k:ℕ,D=k+3:=⟨D-3,by omega⟩;exact cCInt d g j l
end MO211376
end
theorem OMA.solution : type_of% @OMA.S_mo_211376.main := by
 exact MO211376.mSC (fun D _ hD V U t hV hU=>MO211376.cCMinR hD hV hU)
