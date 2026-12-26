-- Credit: @longvvy
import OMAReductions.R_wp_quantum_unique_ergodicity_conjecture_R3_H1_R2
section
open scoped BigOperators ContDiff Manifold Topology Matrix ENNReal NNReal ComplexConjugate
open Filter Manifold MeasureTheory Set Metric
open OMA.S_wp_quantum_unique_ergodicity_conjecture
open OMA.R_wp_quantum_unique_ergodicity_conjecture_R3
private abbrev O:=ℝ
private abbrev X:=ℂ
lemma Z0{n:ℕ∞}:(n:WithTop ℕ∞)<=(⊤:ℕ∞):=WithTop.coe_le_coe.mpr le_top
alias Z1:=HasCompactSupport.of_compactSpace
alias Z2:=HasCompactSupport.of_support_subset_isCompact
abbrev Z5(d:ℕ)(M:Type)[TopologicalSpace M][ChartedSpace (Coordinates d) M](f:M->ℝ):=ContMDiff (𝓘(ℝ,Coordinates d)) (𝓘(ℝ,ℝ)) (↑(⊤:ℕ∞):WithTop ℕ∞) f
abbrev Z6(d:ℕ)(M:Type)[TopologicalSpace M][ChartedSpace (Coordinates d) M]:=IsManifold.maximalAtlas (𝓘(ℝ,Coordinates d)) (↑(⊤:ℕ∞):WithTop ℕ∞) M
abbrev Z7(d:ℕ){e:ℕ}{M:Type}[TopologicalSpace M][ChartedSpace (Coordinates d) M](embed:M->Ambient e):=IsSmoothEmbedding (𝓘(ℝ,Coordinates d)) (𝓘(ℝ,Ambient e)) (↑(⊤:ℕ∞):WithTop ℕ∞) embed
abbrev Q2:=Coordinates
abbrev Z8:WithTop ℕ∞:=↑(⊤:ℕ∞)
noncomputable abbrev Z9:=Real.sqrt
abbrev Zt:=TopologicalSpace
abbrev Zs:=SecondCountableTopology
abbrev Zm:=MeasurableSpace
abbrev Zk:=CompactSpace
abbrev Zb:=BorelSpace
lemma Za{α β:Type*}[Zero β]{f:α->β}{x:α}(h:x ∉ Function.support f):f x=0:=Function.notMem_support.mp h
alias Ze:=Complex.continuous_ofReal
abbrev z0{E F:Type*}[NormedAddCommGroup E][NormedSpace O E][NormedAddCommGroup F][NormedSpace O F](f:E->F):=ContDiff O Z8 f
lemma z0i{E F:Type*}[NormedAddCommGroup E][NormedSpace O E][NormedAddCommGroup F][NormedSpace O F]{f:E->F}:z0 f↔∀ x,ContDiffAt O Z8 f x:=contDiff_iff_contDiffAt
noncomputable abbrev zvI:Measure O:=(volume:Measure O).restrict (Ioc (0:O) 1)
alias zd:=isClosed_tsupport
alias y9:=continuous_const
alias yi:=Real.sqrt_nonneg
alias yp:=Finset.sum_congr
alias yq:=Finset.sum_le_sum
alias yr:=Finset.sum_nonneg
alias j5:=image_eq_zero_of_notMem_tsupport
alias j6:=mul_le_mul_of_nonneg_left
alias j7:=mul_le_mul_of_nonneg_right
lemma j9:0<=Real.pi:=Real.pi_pos.le
abbrev jh:=Finset.range
noncomputable abbrev jk:=Complex.exp
lemma zg{α E:Type*}[Zt α][Zk α][Zm α][OpensMeasurableSpace α][NormedAddCommGroup E]{μ:Measure α}[IsFiniteMeasure μ]{f:α->E}(hf:Continuous f):Integrable f μ:=hf.integrable_of_hasCompactSupport (Z1 _)
alias Zf:=Finset.single_le_sum
noncomputable abbrev Zp:=Real.pi
noncomputable abbrev Zi:=Complex.I
alias Q0:=image_eq_zero_of_notMem_tsupport
alias Q1:=HasCompactSupport
alias Q3:=mul_le_mul_of_nonneg_left
alias Q4:=sq_nonneg
alias Q5:=mul_nonneg
alias Q6:=Metric.ball_subset_closedBall
alias Q7:=norm_nonneg
alias Q8:=mul_le_mul_of_nonneg_right
alias Q9:=contDiffAt_comp_chart_symm
alias Qa:=integral_const_mul
alias Qb:=integral_congr_ae
alias Qc:=fderiv_embed_chart_injective
alias Qd:=ae_of_all
alias Qf:=Finset.sum_congr
alias Qg:=Complex.norm_real
alias Qh:=Finset.mem_univ
alias Qi:=integral_nonneg
alias Qj:=Real.sq_sqrt
alias Qk:=continuous_const
alias Ql:=Finset.mul_sum
alias Qm:=Real.sqrt_nonneg
alias Qn:=Real.norm_of_nonneg
alias Qo:=contDiff_const
alias Qp:=norm_mul
alias Qq:=closure_mono
alias Qr:=Finset.sum_mul
alias Qs:=Metric.ball_subset_ball
alias Qt:=pow_nonneg
alias Qu:=volumeDensity_contDiffAt
alias Qv:=mem_chart_source
alias Qw:=subset_closure
alias Qx:=integrable_finsetSum
alias Qy:=integral_add
alias Qz:=Finset.sum_add_distrib
alias QA:=integral_mono_of_nonneg
alias QB:=contDiffAt_const
alias QC:=MeasureTheory.integral_indicator
alias QD:=closure_minimal
alias QE:=Nat.cast_nonneg
alias QF:=mul_assoc
alias QG:=mul_pow
alias QH:=subset_tsupport
alias QI:=abs_nonneg
alias QJ:=Real.norm_eq_abs
alias QK:=tendsto_finset_sum
alias QL:=ENNReal.toReal_ofNat
alias QM:=measurableSet_Ioc
alias QN:=le_max_right
alias QO:=integrable_finset_sum
alias QP:=le_max_left
alias QQ:=Real.sqrt_le_sqrt
alias QR:=Finset.sum_nonneg
alias QS:=chart_transition_contDiffAt
alias QU:=tsupport_fderiv_subset
alias QV:=tsum_congr
alias QW:=one_mul
alias QX:=integral_finset_sum
alias QY:=isCompact_closedBall
alias QZ:=MeasurableSet
alias K0:=continuous_finset_sum
alias K1:=MeasurableSet.univ_pi
alias K2:=add_nonneg
alias K3:=tsum_mul_left
alias K4:=div_le_div_of_nonneg_right
alias K5:=Eventually.of_forall
alias K6:=ENNReal.ofReal_tsum_of_nonneg
alias K7:=Finset.abs_sum_le_sum_abs
alias K8:=tsum_nonneg
alias K9:=continuous_finsetSum
alias Ka:=add_sub_cancel_right
alias Kb:=MeasureTheory.integral_add_right_eq_self
alias Kc:=IsInducedVolume
alias Kd:=UniformSpace.Completion.denseRange_coe
alias Ke:=summable_of_sum_le
alias Kf:=ContDiffAt
alias Kh:=pow_mul
alias Ki:=continuous_iff_continuousAt
alias Kj:=abs_mul
alias Kk:=mul_le_of_le_one_left
alias Kl:=dist_eq_norm
alias Km:=abs_of_nonneg
alias Kn:=zero_mul
alias Ko:=isCompactOperator_iff_isCompact_closure_image_closedBall
alias Kp:=Metric.closedBall_subset_ball
alias Kr:=mul_comm
alias Ks:=Function.iterate_succ_apply
alias Ku:=integral_finsetSum
alias Kv:=HasFDerivAt
alias Kw:=Complex.norm_intCast
alias Kx:=Ioo_subset_Ioc_self
alias Ky:=Complex.ofReal_zero
alias Kz:=sub_add_cancel
alias KA:=contMDiff_const
alias KB:=abs_integral_le_integral_abs
alias KC:=Complex.norm_ofNat
alias KD:=Fintype.card_fin
alias KE:=Finset.card_univ
alias KF:=sq_abs
alias KG:=metricMatrix_inv_entry_contDiffAt
alias KH:=isCompact_Icc
alias KI:=mul_lt_mul_of_pos_left
alias KJ:=mul_le_mul
alias KM:=add_le_add
alias KN:=abs_of_pos
alias KO:=Finset.sum_neg_distrib
alias KP:=Finset.sum_le_sum
alias KQ:=Complex.norm_I
alias KR:=dist_zero_right
alias KS:=tendsto_const_nhds
alias KT:=continuous_apply
alias KU:=Finset.sum_mul_sq_le_sq_mul_sq
alias KV:=ContDiff.sum
alias KW:=pow_le_pow_of_le_one
alias KX:=ne_of_gt
alias KY:=volumeDensity_pos
alias KZ:=isCompact_univ_pi
alias W0:=IsCompactOperator
alias W1:=Fin.exists_succAbove_eq
alias W2:=Complex.real_smul
alias W3:=Complex.ofRealCLM_apply
alias W4:=tendsto_nhds_unique
alias W5:=HasFDerivAt.fun_sum
alias W6:=le_add_of_nonneg_right
alias W7:=ContinuousLinearMap.smulRight_apply
alias W8:=continuousAt_const
alias W9:=Finset.sum_eq_zero
alias Wa:=measurePreserving_piFinSuccAbove
alias Wb:=smul_apply
alias Wc:=UniformSpace.Completion.isUniformInducing_coe
alias Wd:=lt_of_le_of_lt
alias We:=dist_pi_lt_iff
alias Wf:=Summable.tsum_finsetSum
alias Wg:=ContinuousLinearMap.smulRightL
alias Wh:=ContinuousLinearMap.proj_apply
alias Wi:=MeasureTheory.lintegral_const
alias Wj:=Measure.restrict_pi_pi
alias Wk:=ContinuousOn
alias Wl:=Complex.ofReal_one
alias Wm:=global_grad_inner_continuous
alias Wn:=Metric.mem_ball
alias Wo:=Function.iterate_succ_apply'
alias Wp:=Metric.mem_closedBall
alias Wq:=measure_mono_null
alias Wr:=Measure.restrict_apply_univ
alias Ws:=sub_self
alias Wt:=le_abs_self
alias Wv:=Metric.isClosed_closedBall
alias Ww:=Function.support_sub
alias Wx:=mul_add
alias Wy:=add_apply
alias Wz:=Function.uncurry
alias WA:=UniformSpace.Completion.induction_on
alias WB:=MeasureTheory.integrable_map_measure
alias WC:=Ioc_subset_Icc_self
alias WD:=isOpen_set_pi
alias WE:=closure_union
alias WF:=Summable.of_nonneg_of_le
alias WG:=ContinuousLinearMap.opNorm_le_bound
alias WH:=lintegral_congr
alias WI:=Set.finite_univ
alias WJ:=IntervalIntegrable
alias WK:=Complex.ofReal_mul
alias WL:=ofReal_norm
alias WM:=Measure.restrict_apply'
alias WN:=ContMDiff
alias WO:=UniformSpace.Completion.inner_coe
alias WP:=union_subset
alias WQ:=nsmul_eq_mul
alias WR:=continuous_fst
alias WS:=Subsingleton.elim
alias WT:=MeasureTheory.integral_prod_symm
alias WU:=Matrix.conjTranspose_nonsing_inv
alias WV:=InnerProductSpace.Core
alias WW:=UniformSpace.Completion.coe_sub
alias WX:=MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
alias WY:=Finset.sum_const_zero
alias WZ:=Finset.sum_const
alias X0:=DifferentiableAt
alias X1:=ContinuousLinearMap.smul_apply
alias X2:=le_of_tendsto
alias X3:=zero_le_one
alias X4:=pow_zero
alias X5:=pow_succ
alias X6:=Nat.zero_le
alias X7:=ContinuousLinearMap.sum_apply
alias X8:=ContinuousLinearMap.extend_eq
alias X9:=Complex.norm_exp_ofReal_mul_I
alias Xa:=norm_le_pi_norm
alias Xb:=Pi.single_apply
alias Xd:=lintegral_indicator
alias Xe:=Complex.conj_ofReal
alias Xf:=integral_neg
alias Xg:=add_mul
alias Xi:=MeasureTheory.integral_tsum
alias Xj:=sq_le_sq'
alias Xk:=zero_pow
alias Xl:=isOpen_Ioo
alias Xm:=div_eq_mul_inv
alias Xn:=continuous_snd
alias Xo:=abs_zero
alias Xp:=abs_lt
alias Xq:=abs_le_of_sq_le_sq
alias Xr:=Metric.isOpen_ball
alias Xs:=ENNReal.ofReal_pow
alias Xt:=ContinuousLinearMap.apply
alias Xu:=two_ne_zero
alias Xw:=le_antisymm
alias Xx:=fourier_coe_apply
alias Xy:=continuous_pi_iff
alias Xz:=le_rfl
alias XA:=le_of_tendsto_of_tendsto
alias XB:=integral_mono
alias XC:=hasDerivAt_id
alias XD:=dist_triangle
alias XE:=contDiff_succ_iff_fderiv
alias XF:=Measure.pi_pi
alias XG:=sum_apply
alias XH:=setIntegral_le_integral
alias XJ:=SmoothPartitionOfUnity.exists_isSubordinate
alias XK:=summable_sum
alias XL:=norm_tsum_le_tsum_norm
alias XM:=div_pos
alias XO:=Finset.sum_sub_distrib
alias XP:=setIntegral_congr_fun
alias XQ:=ENNReal.ofReal_lt_top
alias XR:=ContinuousMap.evalCLM
alias XT:=Metric.mem_ball_self
alias XU:=Finset.sum_div
alias XV:=ENNReal.tsum_le_tsum
alias XW:=Complex.ofReal
alias XX:=AddCircle.volume_eq_smul_haarAddCircle
alias XY:=one_pow
alias XZ:=Fin.elim0
alias Y1:=Finset.prod_eq_zero
alias Y2:=ofReal_integral_eq_lintegral_ofReal
alias Y3:=Real.rpow_two
alias Y4:=Equiv.subLeft
alias Y5:=setIntegral_nonneg
alias Y6:=Nat.pos_of_ne_zero
alias Y7:=MeasurableSet.univ
alias Y8:=Function.Injective
alias Y9:=ENNReal.ofReal_mul
alias Ya:=Measure.map_apply_of_aemeasurable
alias Yb:=star_trivial
alias Yc:=norm_pow
alias Yd:=min_le_right
alias Ye:=mem_univ
alias Yf:=map_sum
alias Yg:=div_one
alias Yi:=Pi.add_apply
alias Yj:=Finset.mem_filter
alias Yk:=laplaceBeltrami_chart_invariant
alias Yl:=contMDiffAt_of_mem_maximalAtlas
alias Ym:=MeasurableEmbedding.subtype_coe
alias Yn:=isClosed_closure
alias Yo:=integral_eq_zero_iff_of_nonneg
alias Yp:=IsManifold.subset_maximalAtlas
alias Yq:=zero_lt_one
alias Yr:=min_le_left
alias Ys:=cauchySeq_tendsto_of_complete
alias Yt:=Subtype.val
alias Yu:=ContMDiffAt
alias Yv:=volumeDensity_change_of_vars
alias Yw:=ENNReal.ofReal_eq_ofReal_iff
alias Yx:=Complex.exp_add
alias Yy:=one_pos
alias Yz:=mul_sub
alias YA:=map_mul
alias YB:=map_smul
alias YC:=lt_of_lt_of_le
alias YD:=lt_of_le_of_ne
alias YE:=le_of_sq_le_sq
alias YG:=hasFDerivAt_id
alias YH:=closure_pi_set
alias YI:=Metric.mem_closedBall_self
alias YJ:=Complex.conj_I
alias YK:=ae_restrict_of_forall_mem
alias YL:=ConnectedSpace.toNonempty
alias YM:=mul_left_comm
alias YN:=integral_zero
alias YO:=finsum_eq_sum_of_fintype
alias YP:=SubNegMonoid.zsmul_succ'
alias YQ:=Fintype.equivFinOfCardEq
alias YR:=Finset.le_sup
alias YS:=ENNReal.ofReal_le_ofReal
alias YT:=isOpen_lt
alias YU:=SubNegMonoid.zsmul_neg'
alias YV:=Measure.finsetSum_apply
alias YW:=Matrix.of
alias YX:=Finset.exists_max_image
alias YY:=ENNReal.summable_toReal
alias YZ:=setLIntegral_congr_fun
alias Zj:=ball_subset_closedBall
alias Zn:=Matrix.mul_nonsing_inv
alias Zo:=LinearMap.det_toMatrix
alias Zq:=Finset.sum_range_succ'
alias Zv:=Filter.mem_of_superset
alias Zx:=AEMeasurable
alias Zy:=le_add_of_nonneg_left
alias Zz:=Nat.choose_zero_right
alias ZA:=Measure.restrict_univ
alias ZB:=Measure.prod_restrict
alias ZC:=Finset.sum_range_succ
alias ZD:=ENNReal.ofReal_ne_top
alias ZE:=Continuous.matrix_det
alias ZF:=norm_sum_le
alias ZG:=norm_inv
alias ZH:=norm_div
alias ZI:=norm_add_le
alias ZJ:=neg_one_mul
alias ZK:=le_of_eq
alias ZL:=closure_Ioc
alias ZM:=Matrix.mulVec_mulVec
alias ZN:=Function.support_add
alias ZO:=Finset.sum_eq_single
alias ZP:=AddCircle.coe_period
alias ZQ:=setIntegral_mono_on
alias ZR:=metricMatrix_posDef
alias ZS:=measure_iUnion_null
alias ZT:=OfNat.ofNat_ne_zero
alias ZU:=subset_rfl
alias ZV:=neg_le_abs
alias ZW:=integrableOn_const
alias ZX:=div_nonneg
alias ZY:=abs_add_le
alias ZZ:=Finset.prod_nonneg
alias J1:=Fin.prod_univ_succ
alias J2:=Complex.ofReal_sub
alias J3:=not_false_eq_true
alias J4:=inter_subset_left
alias J5:=hasFDerivAt_const
alias J6:=abs_neg
alias J7:=Metric.mem_sphere
alias J8:=Matrix.one_mulVec
alias J9:=Finset.mem_attach
alias Ja:=sub_apply
alias Jb:=norm_zero
alias Jc:=neg_apply
alias Jd:=map_ofNat
alias Je:=hasDerivAt_const
alias Jf:=continuousAt_snd
alias Jg:=Finset.sum_apply
namespace TorusSobolev
noncomputable section
abbrev xH (d:ℕ):=Fin d->O
abbrev xL (d:ℕ):=Fin d->ℤ
abbrev x9 (d:ℕ):Set (xH d):=Set.univ.pi λ _:Fin d=>Set.Ioo (0:O) 1
abbrev x4 (d:ℕ):Set (xH d):=Set.univ.pi λ _:Fin d=>Set.Ioc (0:O) 1
abbrev xB (d:ℕ):=lp (λ _:xL d=>X) 2
lemma x5 {d:ℕ}:closure (x4 d)=Set.univ.pi λ _:Fin d=>Icc (0:O) 1:=by simp[x4,YH,ZL (by norm_num:(0:O) ≠ 1)]
lemma xg {d:ℕ}:IsCompact (closure (x4 d)):=by rw[x5];exact KZ λ _=>KH
lemma xE {o β:Type*} [Zt o][R1Space o][Zero β] {g:o->β}(hg:Q1 g) (f:o->β) (h0:∀ z,g z=0->f z=0):Q1 f:=Z2 hg.isCompact λ z hz=>by by_contra hn;exact hz (h0 z (j5 hn))
lemma xc {E F:Type*} [NormedAddCommGroup E][NormedSpace O E][NormedAddCommGroup F][NormedSpace O F] {m:WithTop ℕ∞}{f:E->F}(hf:ContDiff O m f) (x:E) (hm:m ≠ 0:=by simp) :
 Kv f (fderiv O f x) x:=
 (hf.differentiable hm x).hasFDerivAt
lemma wW {E F:Type*} [NormedAddCommGroup E][NormedSpace O E][NormedAddCommGroup F][NormedSpace O F] {f:E->F}(hf:ContDiff O Z8 f) (v:E):ContDiff O Z8 (λ x=>fderiv O f x v):=(hf.fderiv_right (m:=Z8) (by simp)).clm_apply Qo
lemma wT {E F:Type*} [NormedAddCommGroup E][NormedSpace O E][NormedAddCommGroup F][NormedSpace O F] {m:WithTop ℕ∞}{f:E->F}(hf:ContDiff O m f) (v:E) (hm:m ≠ 0:=by simp) :
 Continuous (λ x=>fderiv O f x v):=
 (hf.continuous_fderiv hm).clm_apply y9
lemma xy {E:Type*} [PseudoMetricSpace E] {x y:E}{r s:O}(hy:y ∈ Metric.ball x r) (h:r<=s:=by norm_num):y ∈ Metric.ball x s:=Qs h hy
lemma xr {E:Type*} [PseudoMetricSpace E] {x y:E}{r s:O}(hy:y ∈ Metric.closedBall x r) (h:r < s:=by norm_num):y ∈ Metric.ball x s:=Kp h hy
lemma xA {o β:Type*} [Zt o][Zero β] {g f:o->β}(h0:∀ z,g z=0->f z=0):tsupport f ⊆ tsupport g:=QD (λ z hz=>by by_contra hn;exact hz (h0 z (j5 hn))) (zd g)
lemma io_cs2 {o:Type*} [Zt o][Zk o][Zm o][OpensMeasurableSpace o] {μ:Measure o} [IsFiniteMeasure μ] {f:o->O}(hf:Continuous f):Integrable (λ x=>(f x)^2) μ:=zg (hf.pow 2)
lemma x2 {E:Type*} [NormedAddCommGroup E][NormedSpace O E][Zm E][OpensMeasurableSpace E] {μ:Measure E} [IsFiniteMeasureOnCompacts μ] {f:E->O}(hf:Continuous f) (hcs:Q1 f):Integrable (λ x=>(f x)^2) μ:=(hf.pow 2).integrable_of_hasCompactSupport (xE hcs _ λ _ h0=>by simp[h0])
lemma xv {E:Type*} [NormedAddCommGroup E][NormedSpace O E] {n:WithTop ℕ∞}{f:E->O}(hf:ContDiff O n f):ContDiff O n (Complex.ofRealCLM ∘ f):=Complex.ofRealCLM.contDiff.comp hf
lemma xt {E:Type*} [NormedAddCommGroup E][NormedSpace O E] {f:E->O}{f':E →L[O] O}{x:E}(hf:Kv f f' x):Kv (Complex.ofRealCLM ∘ f) (Complex.ofRealCLM.comp f') x:=Complex.ofRealCLM.hasFDerivAt.comp x hf
def xi {d:ℕ}(n:xL d):O:=1+∑ j:Fin d,(2*Zp*(n j:O))^2
lemma kZ {d:ℕ}(n:xL d):1<=xi n:=by
 unfold xi;linarith [QR (s:=Finset.univ) λ j _=>Q4 (2*Real.pi*(n j:O))]
lemma wF {d:ℕ}(n:xL d):0 < xi n:=YC Yq (kZ n)
lemma ka {d:ℕ}(n:xL d):1<=Real.sqrt (xi n):=by simpa using QQ (kZ n)
lemma kE {d:ℕ}(n:xL d):0 < Real.sqrt (xi n):=Real.sqrt_pos.mpr (wF n)
lemma kH {d:ℕ}(n:xL d) (j:Fin d):(2*Zp*(n j:O))^2<=xi n:=by
 unfold xi;have h1:(2*Zp*(n j:O))^2 ≤ ∑ k:Fin d,(2*Zp*(n k:O))^2:=Zf (f:=λ k:Fin d=>(2*Zp*(n k:O))^2) (λ k _=>Q4 _) (Qh j);linarith
lemma q2 {d:ℕ}(n:xL d) (j:Fin d) :
 |2*Zp*(n j:O)| <= Real.sqrt (xi n):=by
 rw[<-Real.sqrt_sq_eq_abs];exact QQ (kH n j)
lemma kV {d:ℕ}(n m:xL d):xi (n+m)<=2*xi n*xi m:=by
 unfold xi;have hsum:∑ j:Fin d,(2*Zp*((n+m) j:O))^2 ≤
  2*∑ j:Fin d,(2*Zp*(n j:O))^2 +2*∑ j:Fin d,(2*Zp*(m j:O))^2:=by
  rw[Ql,Ql,<-Qz];refine yq λ j _=>?_;simp only[Yi,Int.cast_add];nlinarith [Q4 (2*Real.pi*(n j:O)-2*Real.pi*(m j:O))]
 have hn0:0 ≤ ∑ j:Fin d,(2*Zp*(n j:O))^2:=yr λ _ _=>Q4 _;have hm0:0 ≤ ∑ j:Fin d,(2*Zp*(m j:O))^2:=yr λ _ _=>Q4 _;nlinarith
lemma kg {d:ℕ}(n m:xL d):Real.sqrt (xi (n+m))<=Real.sqrt 2*Real.sqrt (xi n)*Real.sqrt (xi m):=by
 rw[<-Real.sqrt_mul (by positivity:(0:O)<=2),<-Real.sqrt_mul (by linarith [kZ n]:(0:O)<=2*xi n)];exact QQ (kV n m)
lemma qv {d:ℕ}(s:ℕ) (n m:xL d):Z9 (xi (n+m))^s<=Z9 2^s*Z9 (xi n)^s*Z9 (xi m)^s:=by
 calc Real.sqrt (xi (n+m))^s
     <= (Real.sqrt 2*Real.sqrt (xi n)*Real.sqrt (xi m))^s:=pow_le_pow_left₀ (yi _) (kg n m) s
   _=Real.sqrt 2^s*Real.sqrt (xi n)^s*Real.sqrt (xi m)^s:=by ring
lemma qd:Summable (λ n:ℤ=>(1+(n:O)^2)⁻¹):=by
 have h0:Summable (λ k:ℕ=>(1+(k:O)^2)⁻¹):=by
  rw[<-summable_nat_add_iff 1];refine WF (λ k=>by positivity) (λ k=>?_) ((Real.summable_one_div_nat_pow.mpr (by norm_num:1 < 2)).comp_injective Nat.succ_injective)
  simp only[Function.comp_apply,Nat.cast_succ,one_div];exact inv_anti₀ (by positivity) (by nlinarith)
 rw[summable_int_iff_summable_nat_and_neg];exact ⟨h0,h0.congr λ k=>by push_cast;ring⟩
lemma ky {f:ℤ->O}(h4:∀ n,0 ≤ f n) (hf:Summable f) (d:ℕ):Summable (λ n:xL d=>∏ j:Fin d,f (n j)):=by
 induction d with
 | zero =>
   have:(λ n:xL 0=>∏ j:Fin 0,f (n j))=λ _=>1:=by funext _;simp
   rw[this];refine summable_of_ne_finset_zero (s:={0}) λ b hb=>?_;exact (hb (by simp[WS b 0])).elim
 | succ d ih =>
   have h1:∀ n:xL d,0 ≤ ∏ j:Fin d,f (n j):=λ n=>ZZ λ j _=>h4 (n j)
   have h3:Summable (λ p:ℤ × xL d=>f p.1*∏ j:Fin d,f (p.2 j)):=by
    rw[summable_prod_of_nonneg (λ p=>Q5 (h4 p.1) (h1 p.2))];refine ⟨λ a=>ih.mul_left (f a),?_⟩;simpa only [K3] using hf.mul_right (∑' b:xL d,∏ j:Fin d,f (b j))
   let g:xL (d+1)->ℤ × xL d:=λ n=>(n 0,λ j=>n j.succ)
   have h2:Y8 g:=λ a b h=>by
    funext j;refine Fin.cases ?_ ?_ j
    · exact congrArg Prod.fst h
    · intro k;exact congrFun (congrArg Prod.snd h) k
   have h0:=h3.comp_injective h2;exact h0.congr λ n=>(J1 (λ j=>f (n j))).symm
lemma qa (d:ℕ):Summable (λ n:xL d=>(xi n)⁻¹^d):=by
 refine WF (λ n=>Qt (inv_nonneg.mpr (wF n).le) d) (λ n=>?_) (ky (λ k=>by positivity) qd d)
 rw[inv_pow]
 have hle:∏ j:Fin d,(1+(n j:O)^2) ≤ xi n^d:=by
  calc ∏ j:Fin d,(1+(n j:O)^2)
      ≤ ∏ _j:Fin d,xi n:=Finset.prod_le_prod (λ j _=>by positivity) λ j _=>by
        have hpi:(1:O)<=2*Real.pi:=by linarith [Real.pi_gt_three]
        have hsq:(n j:O)^2<=(2*Real.pi*(n j:O))^2:=by nlinarith [Q4 (n j:O),Q4 (2*Real.pi-1)]
        have h0:=kH n j;unfold xi at h0 ⊢;have hsum_le:(2*Zp*(n j:O))^2 ≤ ∑ k:Fin d,(2*Zp*(n k:O))^2:=Zf (f:=λ k:Fin d=>(2*Zp*(n k:O))^2) (λ k _=>Q4 _) (Qh j);linarith
    _=xi n^d:=by simp
 calc (xi n^d)⁻¹
     ≤ (∏ j:Fin d,(1+(n j:O)^2))⁻¹:=inv_anti₀ (Finset.prod_pos λ j _=>by positivity) hle
   _ = ∏ j:Fin d,(1+(n j:O)^2)⁻¹:=by rw[<-Finset.prod_inv_distrib]
def wU {d:ℕ}(n:xL d) (z:xH d):X:=jk (2*Zp*Zi*∑ j:Fin d,(n j:X)*(z j:X))
lemma w8 {d:ℕ}(z:xH d):wU (0:xL d) z=1:=by simp[wU]
lemma w9 {d:ℕ}(n m:xL d) (z:xH d):wU (n+m) z=wU n z*wU m z:=by
 unfold wU;rw[<-Yx];congr 1;simp only[Yi,Int.cast_add,Xg,Qz,Wx]
lemma kX {d:ℕ}(n:xL d) (z:xH d):‖wU n z‖=1:=by
 unfold wU;have h:(2*(Zp:X)*Zi*∑ j:Fin d,(n j:X)*(z j:X)) =
  ↑(2*Zp*∑ j:Fin d,(n j:O)*z j)*Zi:=by
  push_cast;ring
 rw[h,X9]
lemma kC {d:ℕ}(n:xL d) (z:xH d):wU n z=∏ j:Fin d,(fourier (T:=(1:O)) (n j) (z j:AddCircle (1:O))):=by
 unfold wU;simp only[Xx,Yg,Wl];rw[<-Complex.exp_sum];congr 1;rw[Ql];refine Qf rfl λ j _=>by ring
def xh {d:ℕ}(w:xL d->X) (B:O) (hB:0 ≤ B) (hw:∀ n,‖w n‖ ≤ B):xB d →L[X] xB d:=
 let mulMem:∀ c:xB d,Memℓp (λ n=>w n*c n) 2:=λ c=>by
  rw[memℓp_gen_iff (by norm_num:(0:O) < (2:ℝ≥0∞).toReal)];simp only[QL];have h0:Summable (λ n:xL d=>‖c n‖^2):=by simpa[QL] using (lp.memℓp c).summable (by norm_num:(0:O) < (2:ℝ≥0∞).toReal)
  refine WF (λ _=>by positivity) (λ n=>?_) (h0.mul_left (B^2))
  rw[show (‖w n*c n‖:O)^(2:O)=‖w n*c n‖^2 by norm_cast,Qp,QG];exact Q8 (pow_le_pow_left₀ (Q7 _) (hw n) 2) (by positivity)
 LinearMap.mkContinuous
  {
   toFun:=λ c=>⟨λ n=>w n*c n,mulMem c⟩
   map_add':=λ c e=>by ext n;change w n*(c n+e n)=w n*c n+w n*e n;ring
   map_smul':=λ a c=>by ext n;change w n*(a*c n)=a*(w n*c n);ring }
  B (λ c=>by
   have h0:Summable (λ n:xL d=>‖c n‖^2):=by simpa[QL] using (lp.memℓp c).summable (by norm_num:(0:O) < (2:ℝ≥0∞).toReal)
   have hc:‖c‖^2=∑' n:xL d,‖c n‖^2:=by
    have:=lp.norm_rpow_eq_tsum (by norm_num:(0:O) < (2:ℝ≥0∞).toReal) c
    simp only[QL] at this;simpa using this
   let res:xB d:=⟨λ n=>w n*c n,mulMem c⟩
   have h1:‖res‖^2=∑' n:xL d,‖w n*c n‖^2:=by
    have:=lp.norm_rpow_eq_tsum (by norm_num:(0:O) < (2:ℝ≥0∞).toReal) res
    simp only[QL] at this;simpa[res] using this
   have hsq:‖res‖^2<=(B*‖c‖)^2:=by
    rw[h1,QG,hc,<-K3];refine Summable.tsum_le_tsum (λ n=>?_) ?_ (h0.mul_left _)
    · rw[Qp,QG]
      exact Q8 (pow_le_pow_left₀ (Q7 _) (hw n) 2) (by positivity)
    · exact WF (λ _=>by positivity) (λ n=>by
        rw[Qp,QG]
        exact Q8 (pow_le_pow_left₀ (Q7 _) (hw n) 2) (by positivity))
       (h0.mul_left _)
   change ‖res‖<=B*‖c‖
   nlinarith [Q7 c,Q7 res,Q5 hB (Q7 c)])
@[simp]
lemma wg {d:ℕ}(w:xL d->X) (B:O) (hB:0 ≤ B) (hw:∀ n,‖w n‖ ≤ B) (c:xB d) (n:xL d):xh w B hB hw c n=w n*c n:=rfl
lemma q1 {E F:Type*} [NormedAddCommGroup E][NormedSpace X E][NormedAddCommGroup F][NormedSpace X F] (T:E →L[X] F) (hfin:FiniteDimensional X (LinearMap.range T.toLinearMap)):W0 T:=by
 have h:ProperSpace (LinearMap.range T.toLinearMap):=FiniteDimensional.proper X _;refine ⟨closedBall (0:F) ‖T‖ ∩ (LinearMap.range T.toLinearMap:Set F),?_,?_⟩
 · have hc:IsCompact (closedBall (0:LinearMap.range T.toLinearMap) ‖T‖):=
    QY 0 ‖T‖
   have h0:=hc.image (continuous_subtype_val:Continuous (Yt:LinearMap.range T.toLinearMap->F));convert h0 using 1;ext y;simp[mem_closedBall,KR]
 · refine Zv (ball_mem_nhds (0:E) Yq) λ x hx=>?_
   refine ⟨?_,⟨x,rfl⟩⟩;rw[mem_closedBall,KR];exact (T.le_opNorm x).trans (mul_le_of_le_one_right (Q7 T) (mem_ball_zero_iff.mp hx).le)
def wX (d:ℕ):xB d →L[X] xB d:=
 xh (λ n=>((Real.sqrt (xi n))⁻¹:X)) 1 X3 λ n=>by
  rw[ZG,Qg,Qn (Qm _)];exact inv_le_one_of_one_le₀ (ka n)
def w6 (d R:ℕ):xB d →L[X] xB d:=
 xh (λ n=>if ∀ j:Fin d,|n j| ≤ R then ((Z9 (xi n))⁻¹:X) else 0)
  1 X3 λ n=>by
   split_ifs
   · rw[ZG,Qg,Qn (Qm _)]
     exact inv_le_one_of_one_le₀ (ka n)
   · simp
lemma qf (d:ℕ):W0 (wX d):=by
 refine isCompactOperator_of_tendsto (l:=atTop) (F:=w6 d) ?_ ?_
 · rw[Metric.tendsto_atTop]
   intro Q hε;obtain ⟨R,hR⟩:=exists_nat_gt ((2*Zp*Q)⁻¹+1);refine ⟨R,λ N hN=>?_⟩;rw[Kl];let B:O:=(Z9 (1+(2*Zp*(N:O))^2))⁻¹;have h8:0<=B:=by positivity
   have h3:‖w6 d N-wX d‖<=B:=by
    refine WG _ h8 λ c=>?_;have hsc:Summable (λ n:xL d=>‖c n‖^2):=by simpa[QL] using (lp.memℓp c).summable (by norm_num:(0:O) < (2:ℝ≥0∞).toReal)
    have hc:‖c‖^2=∑' n:xL d,‖c n‖^2:=by
     have:=lp.norm_rpow_eq_tsum (by norm_num:(0:O) < (2:ℝ≥0∞).toReal) c
     simp only[QL] at this;simpa using this
    have hpt:∀ n:xL d,‖((w6 d N-wX d) c) n‖^2 ≤ B^2*‖c n‖^2:=by
     intro n;simp only[FunLike.coe_sub,Pi.sub_apply,lp.coeFn_sub,w6,wX,wg]
     by_cases h0:∀ j:Fin d,|n j| ≤ (N:ℤ)
     · rw[if_pos h0,Ws,Jb,Xk Xu];positivity
     · rw[if_neg h0,Kn,zero_sub,norm_neg,Qp,ZG,Qg,Qn (Qm _),QG]
       refine Q8 ?_ (by positivity)
       push Not at h0
       obtain ⟨j,hj⟩:=h0
       have hge:1+(2*Zp*(N:O))^2<=xi n:=by
        have hjn:(N:O) <= |(n j:O)|:=by exact_mod_cast hj.le
        have hsq:(2*Zp*(N:O))^2<=(2*Zp*(n j:O))^2:=by
         have h1:2*Zp*(N:O) <= |2*Zp*(n j:O)|:=by
          rw[Kj,KN (by positivity:(0:O) < 2*Real.pi)];exact Q3 hjn (by positivity)
         have h2:=Xj (by linarith [show (0:O)<=2*Real.pi*(N:O) by positivity]) h1;rw[KF] at h2;exact h2
        unfold xi;have hsum_le:(2*Zp*(n j:O))^2 ≤ ∑ k:Fin d,(2*Zp*(n k:O))^2:=Zf (f:=λ k:Fin d=>(2*Zp*(n k:O))^2) (λ k _=>Q4 _) (Qh j);linarith
       exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) (QQ hge)) 2
    have h6:‖(w6 d N-wX d) c‖^2 =
     ∑' n:xL d,‖((w6 d N-wX d) c) n‖^2:=by
     have:=lp.norm_rpow_eq_tsum (by norm_num:(0:O) < (2:ℝ≥0∞).toReal) ((w6 d N-wX d) c)
     simp only[QL] at this;simpa using this
    have hsq:‖(w6 d N-wX d) c‖^2<=(B*‖c‖)^2:=by
     rw[h6,QG,hc,<-K3];exact Summable.tsum_le_tsum hpt (by simpa[QL] using (lp.memℓp ((w6 d N-wX d) c)).summable (by norm_num:(0:O) < (2:ℝ≥0∞).toReal)) (hsc.mul_left _)
    nlinarith [Q7 ((w6 d N-wX d) c),Q7 c,Q5 h8 (Q7 c)]
   have hlt:B < Q:=by
    have hNR:(R:O)<=N:=Nat.cast_le.mpr hN;have hpi:(2*Real.pi*Q)⁻¹ < (N:O):=by linarith
    have h1:Q⁻¹ < 2*Zp*(N:O):=by
     have:=KI hpi (by positivity:(0:O) < 2*Real.pi)
     have hlhs:2*Real.pi*(2*Real.pi*Q)⁻¹=Q⁻¹:=by field_simp
     linarith
    have h2:Q⁻¹ < Real.sqrt (1+(2*Zp*(N:O))^2):=by
     calc Q⁻¹=Real.sqrt ((Q⁻¹)^2):=(Real.sqrt_sq (by positivity)).symm
       _ < Real.sqrt (1+(2*Real.pi*(N:O))^2):=Real.sqrt_lt_sqrt (by positivity) (by nlinarith [show (0:O) < Q⁻¹ by positivity])
    rw[<-inv_inv Q];exact inv_strictAnti₀ (by positivity) h2
   exact Wd h3 hlt
 · refine K5 λ N=>?_
   classical
   let S:Finset (xL d):=Fintype.piFinset λ _:Fin d=>Finset.Icc (-(N:ℤ)) (N:ℤ);have h7:LinearMap.range (w6 d N).toLinearMap ≤
    Submodule.span X ((S.image λ n=>lp.single 2 n (1:X):Finset (xB d)):Set (xB d)):=by
    rintro _ ⟨c,rfl⟩
    have heq:w6 d N c=∑ n ∈ S,(w6 d N c n) • lp.single 2 n (1:X):=by
     ext m;simp only[lp.coeFn_sum,lp.coeFn_smul,lp.single_apply,Jg,Pi.smul_apply,smul_eq_mul]
     by_cases hm:m ∈ S
     · rw[ZO m]
       · simp
       · intro b _ hb;simp[Pi.single_eq_of_ne (Ne.symm hb)]
       · intro h;exact (h hm).elim
     · rw[W9]
       · have h5:¬ ∀ j:Fin d,|m j| ≤ (N:ℤ):=λ h0 =>
          hm (Fintype.mem_piFinset.mpr λ j=>Finset.mem_Icc.mpr (abs_le.mp (h0 j)))
         simp only[w6,wg,if_neg h5,Kn]
       · intro b hb;simp[Pi.single_eq_of_ne (show m ≠ b from λ h=>hm (h ▸ hb))]
    change w6 d N c ∈ _;rw[heq];refine Submodule.sum_mem _ λ n hn=>Submodule.smul_mem _ _ ?_;exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hn))
   have h4:FiniteDimensional X (LinearMap.range (w6 d N).toLinearMap):=Submodule.finiteDimensional_of_le h7;exact q1 (w6 d N) h4
def wQ {d:ℕ}(j:Fin d):xB d →L[X] xB d:=
 xh (λ n=>(2*Zp*Zi*(n j:X))/(Z9 (xi n):X))
  1 X3 λ n=>by
   rw[ZH,Qp,Qp,Qp,KC,Qg,KQ,Kw,Qg,
    Qn j9,Qn (yi _),mul_one]
   have habs:2*Real.pi*|(n j:O)|=|2*Real.pi*(n j:O)|:=by rw[Kj,KN (by positivity:(0:O) < 2*Real.pi)]
   rw[habs];exact (div_le_one (kE n)).mpr (q2 n j)
lemma qS (θ:O):‖jk (θ*Zi)-1‖ <= |θ|:=by
 have h:jk (θ*Zi)-1 =
  ∫ t in (0:O)..θ,Zi*jk (t*Zi):=by
  have hd:∀ t ∈ Set.uIcc 0 θ,HasDerivAt (λ s:O=>jk ((s:X)*Zi))
    (Zi*jk ((t:X)*Zi)) t:=λ t _=>by
   have h1:HasDerivAt (λ s:O=>(s:X)*Complex.I) Complex.I t:=by simpa using (Complex.ofRealCLM.hasDerivAt (x:=t)).mul_const Complex.I
   simpa[Kr] using h1.cexp
  have h0:Continuous (λ t:O=>Complex.I*Complex.exp ((t:X)*Complex.I)):=by fun_prop
  rw[intervalIntegral.integral_eq_sub_of_hasDerivAt hd (h0.intervalIntegrable _ _)];simp
 rw[h]
 calc ‖∫ t in (0:O)..θ,Zi*jk ((t:X)*Zi)‖
     <= 1*|θ - 0|:=intervalIntegral.norm_integral_le_of_norm_le_const λ t _=>by rw[Qp,KQ,QW,X9]
   _ = |θ|:=by simp
def xl {d:ℕ}(f:xH d->X) (n:xL d):X:=∫ z in x4 d,f z*wU (-n) z
abbrev xm {d:ℕ}(f:xH d->O):xL d->X:=xl (λ z=>(f z:X))
lemma wI {d:ℕ}{f g:xH d->X}{n:xL d}(hf:IntegrableOn (λ z=>f z*wU (-n) z) (x4 d)) (hg:IntegrableOn (λ z=>g z*wU (-n) z) (x4 d)):xl (f+g) n=xl f n+xl g n:=by
 unfold xl;simp only[Yi,Xg];exact Qy hf hg
lemma kI {d:ℕ}(m n:xL d):xl (wU m) n=if m=n then 1 else 0:=by
 unfold xl;have h1:∀ z:xH d,wU m z*wU (-n) z =
  ∏ j:Fin d,(fourier (T:=(1:O)) (m j-n j) (z j:AddCircle (1:O))):=λ z=>by
  rw[<-w9,kC];refine Finset.prod_congr rfl λ j _=>by simp[sub_eq_add_neg]
 simp_rw[h1];have h5:(volume:Measure (xH d)).restrict (x4 d) =
  Measure.pi (λ _:Fin d=>zvI):=
  Wj (λ _:Fin d=>(volume:Measure O)) (λ _=>Ioc (0:O) 1)
 rw[<-MeasureTheory.setIntegral_univ,ZA,h5];rw[MeasureTheory.integral_fintype_prod_eq_prod (f:=λ (j:Fin d) (x:O)=>fourier (T:=(1:O)) (m j-n j) (x:AddCircle (1:O)))];have h1d:∀ k:ℤ,∫ x in Ioc (0:O) 1,fourier (T:=(1:O)) k (x:AddCircle (1:O)) =
  if k=0 then 1 else 0:=λ k=>by
  rw[<-intervalIntegral.integral_of_le (by norm_num:(0:O)<=1)]
  by_cases hk:k=0
  · subst hk;simp
  · rw[if_neg hk]
    have h0:(2*(Real.pi:X)*Complex.I*(k:X)) ≠ 0:=by simp[Real.pi_ne_zero,Complex.I_ne_zero,hk]
    have hd:∀ x ∈ uIcc (0:O) 1,HasDerivAt (λ y:O=>(2*Zp*Zi*(k:X))⁻¹ *
      fourier (T:=(1:O)) k (y:AddCircle (1:O))) (fourier (T:=(1:O)) k (x:AddCircle (1:O))) x:=λ x _=>by
     have h6:=hasDerivAt_fourier (1:O) k x;simp only[Wl,Yg] at h6;have h:=h6.const_mul (2*Zp*Zi*(k:X))⁻¹
     rwa[<-QF,inv_mul_cancel₀ h0,QW] at h
    have h2:Continuous (λ x:O=>fourier (T:=(1:O)) k (x:AddCircle (1:O))):=by simp only[Xx,Yg,Wl];fun_prop
    rw[intervalIntegral.integral_eq_sub_of_hasDerivAt hd (h2.intervalIntegrable _ _)];have h3:fourier (T:=(1:O)) k ((1:O):AddCircle (1:O)) =
     fourier (T:=(1:O)) k ((0:O):AddCircle (1:O)):=by
     congr 1;exact ZP (p:=(1:O))
    rw[h3,Ws]
 simp_rw[h1d]
 by_cases h4:m=n
 · subst h4;simp
 · rw[if_neg h4]
   obtain ⟨j,hj⟩:∃ j:Fin d,m j ≠ n j:=by by_contra hall;push Not at hall;exact h4 (funext hall)
   exact Y1 (Qh j) (if_neg (sub_ne_zero.mpr hj))
lemma kU {g g':O->X}(k:ℤ) (hd:∀ x ∈ uIcc (0:O) 1,HasDerivAt g (g' x) x) (h4:Wk g' (uIcc (0:O) 1)) (h7:g 0=g 1):∫ x in Ioc (0:O) 1,g' x*fourier (T:=(1:O)) (-k) (x:AddCircle (1:O))=(2*Zp*Zi*(k:X)) * ∫ x in Ioc (0:O) 1,g x*fourier (T:=(1:O)) (-k) (x:AddCircle (1:O)):=by
 have h1:∀ x ∈ uIcc (0:O) 1,HasDerivAt (λ y:O=>g y*fourier (T:=(1:O)) (-k) (y:AddCircle (1:O)))
   (g' x*fourier (T:=(1:O)) (-k) (x:AddCircle (1:O)) +g x*(-(2*Zp*Zi*(k:X)) *
     fourier (T:=(1:O)) (-k) (x:AddCircle (1:O)))) x:=by
  intro x hx;have h8:=hasDerivAt_fourier (1:O) (-k) x;simp only[Wl,Yg,Int.cast_neg,mul_neg] at h8;exact (hd x hx).mul h8
 have h2:Wk g (uIcc (0:O) 1):=λ x hx=>(hd x hx).continuousAt.continuousWithinAt;have h0:Continuous (λ y:O=>fourier (T:=(1:O)) (-k) (y:AddCircle (1:O))):=by simp only[Xx,Yg,Wl];fun_prop
 have h9:WJ
  (λ x:O=>g' x*fourier (T:=(1:O)) (-k) (x:AddCircle (1:O))) volume 0 1:=
  (h4.mul h0.continuousOn).intervalIntegrable
 have ha:WJ
  (λ x:O=>g x*(-(2*Zp*Zi*(k:X)) * fourier (T:=(1:O)) (-k) (x:AddCircle (1:O)))) volume 0 1:=
  (h2.mul (continuousOn_const.mul h0.continuousOn)).intervalIntegrable
 have h3:=intervalIntegral.integral_eq_sub_of_hasDerivAt h1 (h9.add ha);have h6:fourier (T:=(1:O)) (-k) ((1:O):AddCircle (1:O)) =
  fourier (T:=(1:O)) (-k) ((0:O):AddCircle (1:O)):=by
  congr 1;exact ZP (p:=(1:O))
 rw[h6,h7,Ws,intervalIntegral.integral_add h9 ha] at h3;have h5:∫ x in (0:O)..1,g x*(-(2*Zp*Zi*(k:X)) * fourier (T:=(1:O)) (-k) (x:AddCircle (1:O))) =
  -(2*Zp*Zi*(k:X)) * ∫ x in (0:O)..1,g x*fourier (T:=(1:O)) (-k) (x:AddCircle (1:O)):=by
  rw[<-intervalIntegral.integral_const_mul];exact intervalIntegral.integral_congr λ x _=>by ring
 rw[h5] at h3;rw[<-intervalIntegral.integral_of_le (by norm_num:(0:O)<=1),<-intervalIntegral.integral_of_le (by norm_num:(0:O)<=1)]
 linear_combination h3
lemma wn {d:ℕ}{f:xH d->X}(j:Fin d) (n:xL d) (h7:ContDiff O 1 f) (hk:∀ z:xH d,f (Function.update z j 0)=f (Function.update z j 1)):xl (λ z=>fderiv O f z (Pi.single j 1)) n=(2*Zp*Zi*(n j:X))*xl f n:=by
 cases d with
 | zero=>exact XZ j
 | succ d =>
   unfold xl;let e:=MeasurableEquiv.piFinSuccAbove (λ _:Fin (d+1)=>O) j;have hl:MeasurePreserving e
    ((volume:Measure (xH (d+1))).restrict (x4 (d+1))) ((zvI).prod ((volume:Measure (xH d)).restrict (x4 d))):=by
    have hd:(volume:Measure (xH (d+1))).restrict (x4 (d+1)) =
     Measure.pi (λ _:Fin (d+1)=>zvI):=
     Wj (λ _=>volume) (λ _=>Ioc 0 1)
    have he:(volume:Measure (xH d)).restrict (x4 d) =
     Measure.pi (λ _:Fin d=>zvI):=
     Wj (λ _=>volume) (λ _=>Ioc 0 1)
    rw[hd,he];exact Wa (λ _:Fin (d+1)=>(volume:Measure O).restrict (Ioc 0 1)) j
   have h6:Continuous (e.symm:O × xH d->xH (d+1)):=by
    rw[Xy];intro k
    by_cases h8:k=j
    · subst h8
      have hc:(λ p:O × xH d=>e.symm p k)=Prod.fst:=by funext p;simp[e,MeasurableEquiv.piFinSuccAbove_symm_apply]
      rw[hc];exact WR
    · obtain ⟨l,rfl⟩:=W1 h8
      have hc:(λ p:O × xH d=>e.symm p (j.succAbove l))=λ p=>p.2 l:=by funext p;simp[e,MeasurableEquiv.piFinSuccAbove_symm_apply]
      rw[hc];exact (KT l).comp Xn
   have h9:∀ (g:xH (d+1)->X),Continuous g →∫ z in x4 (d+1),g z =
     ∫ y in x4 d,∫ x in Ioc (0:O) 1,g (e.symm (x,y)):=by
    intro g hg;have h1:=hl.integral_comp' (g:=λ p=>g (e.symm p));simp only[e.symm_apply_apply] at h1;rw[h1]
    have hf:IsCompact (closure (x4 (d+1))):=by
     have:closure (x4 (d+1))=Set.univ.pi λ _:Fin (d+1)=>Icc (0:O) 1:=by simp[x4,YH,ZL (by norm_num:(0:O) ≠ 1)]
     rw[this];exact KZ λ _=>KH
    have hj:Integrable (λ p=>g (e.symm p))
     ((zvI).prod ((volume:Measure (xH d)).restrict (x4 d))):=by
     rw[<-hl.map_eq,WB]
     · have h:=(hg.continuousOn.integrableOn_compact (μ:=(volume:Measure (xH (d+1)))) hf).mono_set Qw
       exact h.congr (Qd _ λ z=>by simp[Function.comp_apply,e.symm_apply_apply])
     · exact (hg.comp h6).aestronglyMeasurable
     · exact e.measurable.aemeasurable
    rw[WT _ hj]
   have h3:Continuous (wU (-n)):=by unfold wU;fun_prop
   have ha:Continuous f:=h7.continuous;have h4:Continuous (λ z=>fderiv O f z (Pi.single j 1)):=(wT h7 _);have h1:=h9 (λ z=>fderiv O f z (Pi.single j 1)*wU (-n) z) (h4.mul h3);have h2:=h9 (λ z=>f z*wU (-n) z) (ha.mul h3);rw[h1,h2,<-Qa];refine Qb (Qd _ λ y=>?_);have hh:∀ x:O,wU (-n) (e.symm (x,y)) =
    fourier (T:=(1:O)) (-n j) (x:AddCircle (1:O)) * ∏ k:Fin d,fourier (T:=(1:O)) (-(n (j.succAbove k))) (y k:AddCircle (1:O)):=by
    intro x;rw[kC,Fin.prod_univ_succAbove _ j];simp[e]
   simp_rw[hh,<-QF];have hb:∀ (h:O->X) (C:X),∫ x in Ioc (0:O) 1,h x*C=(∫ x in Ioc (0:O) 1,h x)*C:=λ h C=>integral_mul_const C h;let C:=∏ k:Fin d,fourier (T:=(1:O)) (-(n (j.succAbove k))) (y k:AddCircle (1:O))
   change ∫ x in Ioc (0:O) 1,(fderiv O f (e.symm (x,y)) (Pi.single j 1) *
     fourier (T:=(1:O)) (-n j) (x:AddCircle (1:O)))*C =
    (2*Zp*Zi*(n j:X)) * ∫ x in Ioc (0:O) 1,(f (e.symm (x,y))*fourier (T:=(1:O)) (-n j) (x:AddCircle (1:O)))*C
   rw[hb,hb,<-QF];congr 1;refine kU (n j) (λ x _=>?_) ?_ ?_
   · have hi:HasDerivAt (λ t:O=>e.symm (t,y)) (Pi.single j 1) x:=by
      rw[hasDerivAt_pi];intro k
      by_cases h8:k=j
      · subst h8
        have hc:(λ t:O=>e.symm (t,y) k)=id:=by funext t;simp[e]
        rw[hc];simpa[Pi.single_eq_same] using XC x
      · have:∃ l:Fin d,j.succAbove l=k:=W1 h8
        obtain ⟨l,rfl⟩:=this;have hc:(λ t:O=>e.symm (t,y) (j.succAbove l))=λ _=>y l:=by funext t;simp[e]
        rw[hc];simpa[Pi.single_eq_of_ne (Fin.succAbove_ne j l)] using Je x (y l)
     exact (xc h7 _).comp_hasDerivAt x hi
   · have h5:Continuous (λ t:O=>e.symm (t,y)):=
      h6.comp (continuous_id.prodMk y9)
     exact (h4.comp h5).continuousOn
   · have h0:e.symm (0,y)=Function.update (e.symm (0,y)) j 0:=by
      ext k;by_cases h8:k=j
      · subst h8;simp[e]
      · simp[Function.update_of_ne h8]
     have h1:e.symm (1,y)=Function.update (e.symm (0,y)) j 1:=by
      ext k;by_cases h8:k=j
      · subst h8;simp[e]
      · obtain ⟨l,rfl⟩:=W1 h8;simp[e]
     rw[h0,h1];exact hk _
lemma qz:∀ (d:ℕ) (f:xH d->X),
 Continuous f →∑' n:xL d,‖xl f n‖ₑ^2=∫⁻ z in x4 d,‖f z‖ₑ^2
 | 0,f,_=>by
   have hcube:x4 0=Set.univ:=by ext z;simp[x4]
   have hE:(volume:Measure (xH 0)) Set.univ=1:=by
    have h:(Measure.pi λ _:Fin 0=>(volume:Measure O)) (Set.univ.pi λ _=>Set.univ)=1:=by rw[XF];simp
    have hN:(Set.univ.pi λ _:Fin 0=>(Set.univ:Set O))=Set.univ:=by ext z;simp
    rw[hN] at h;exact h
   have h4:∀ z:xH 0,f z=f 0:=λ z=>congrArg f (WS z 0)
   have hD:∀ n:xL 0,xl f n=f 0:=by
    intro n;unfold xl;rw[hcube,setIntegral_univ];have h1:∀ z:xH 0,f z*wU (-n) z=f 0:=λ z=>by rw[h4 z,show -n=0 from WS _ _,w8,mul_one]
    simp_rw[h1];rw[MeasureTheory.integral_const,Measure.real,hE];simp
   have hq:∑' n:xL 0,‖xl f n‖ₑ^2=‖f 0‖ₑ^2:=by rw[tsum_eq_single (0:xL 0) (λ b hb=>(hb (WS b 0)).elim),hD 0]
   have hr:∫⁻ z in x4 0,‖f z‖ₑ^2=‖f 0‖ₑ^2:=by
    rw[hcube,ZA];simp_rw[h4];rw[Wi,hE,mul_one]
   rw[hq,hr]
 | d+1,f,hf=>by
   let e:=MeasurableEquiv.piFinSuccAbove (λ _:Fin (d+1)=>O) 0;have hA:(volume:Measure (xH (d+1))).restrict (x4 (d+1)) =
    Measure.pi (λ _:Fin (d+1)=>zvI):=
    Wj (λ _=>volume) (λ _=>Ioc 0 1)
   have hB:(volume:Measure (xH d)).restrict (x4 d) =
    Measure.pi (λ _:Fin d=>zvI):=
    Wj (λ _=>volume) (λ _=>Ioc 0 1)
   have hK:MeasurePreserving e
    ((volume:Measure (xH (d+1))).restrict (x4 (d+1))) ((zvI).prod ((volume:Measure (xH d)).restrict (x4 d))):=by
    rw[hA,hB];exact Wa (λ _:Fin (d+1)=>(volume:Measure O).restrict (Ioc 0 1)) 0
   have h0:Continuous (e.symm:O × xH d->xH (d+1)):=by
    rw[Xy];intro i
    cases i using Fin.cases with
    | zero =>
      have hH:(λ p:O × xH d=>e.symm p 0)=Prod.fst:=by funext p;simp[e]
      rw[hH];exact WR
    | succ j =>
      have hH:(λ p:O × xH d=>e.symm p j.succ)=λ p=>p.2 j:=by funext p;simp[e]
      rw[hH];exact (KT j).comp Xn
   let g:ℤ->xH d->X:=λ k y => ∫ x in Ioc (0:O) 1,f (e.symm (x,y))*fourier (T:=(1:O)) (-k) (x:AddCircle (1:O))
   have h8:∀ k:ℤ,Continuous (g k):=by
    intro k
    have hp:Continuous (λ p:O × xH d =>
     f (e.symm p)*fourier (T:=(1:O)) (-k) (p.1:AddCircle (1:O))):=by
     have hf':Continuous (λ p:O × xH d=>f (e.symm p)):=hf.comp h0;have hch:Continuous (λ p:O × xH d=>fourier (T:=(1:O)) (-k) (p.1:AddCircle (1:O))):=by simp only[Xx,Yg,Wl];fun_prop
     exact hf'.mul hch
    have hc:∀ y₀:xH d,∃ C:O,∀ y ∈ closedBall y₀ 1,∀ x ∈ Ioc (0:O) 1,‖f (e.symm (x,y))*fourier (T:=(1:O)) (-k) (x:AddCircle (1:O))‖ ≤ C:=by
     intro y₀;have hw:IsCompact (Icc (0:O) 1 ×ˢ closedBall y₀ 1):=isCompact_Icc.prod (QY y₀ 1);obtain ⟨C,hC⟩:=hw.exists_bound_of_continuousOn hp.continuousOn;exact ⟨C,λ y hy x hx=>hC (x,y) ⟨WC hx,hy⟩⟩
    rw[Ki];intro y₀;obtain ⟨C,hC⟩:=hc y₀
    refine continuousAt_of_dominated (bound:=λ _=>C) (K5 λ y=>(hp.comp (continuous_id.prodMk y9)).aestronglyMeasurable) (Zv (closedBall_mem_nhds y₀ Yq) λ y hy =>
      YK QM λ x hx=>hC y hy x hx)
     (ZW (hs:=measure_Ioc_lt_top.ne)) (YK QM λ x _ => (hp.comp (y9.prodMk continuous_id)).continuousAt)
   let ef:xL (d+1) ≃ ℤ × xL d:=
    {
     toFun:=λ n=>(n 0,λ j=>n j.succ)
     invFun:=λ p=>Fin.cons p.1 p.2
     left_inv:=λ n=>by ext j;cases j using Fin.cases <;> simp
     right_inv:=λ ⟨k,m⟩=>by simp }
   have hl:∀ (k:ℤ) (m:xL d),xl f (Fin.cons k m)=xl (g k) m:=by
    intro k m;unfold xl;have h1:=hK.integral_comp' (g:=λ p=>f (e.symm p)*wU (-(Fin.cons k m)) (e.symm p));simp only[e.symm_apply_apply] at h1;rw[h1]
    have hF:IsCompact (closure (x4 (d+1))):=by
     have:closure (x4 (d+1))=Set.univ.pi λ _:Fin (d+1)=>Icc (0:O) 1:=by simp[x4,YH,ZL (by norm_num:(0:O) ≠ 1)]
     rw[this];exact KZ λ _=>KH
    have h2:Continuous (wU (-(Fin.cons k m))):=by unfold wU;fun_prop
    have hJ:Integrable (λ p=>f (e.symm p)*wU (-(Fin.cons k m)) (e.symm p))
     ((zvI).prod ((volume:Measure (xH d)).restrict (x4 d))):=by
     rw[<-hK.map_eq,WB]
     · have h:=(((hf.mul h2).continuousOn.integrableOn_compact (μ:=(volume:Measure (xH (d+1)))) hF).mono_set Qw)
       exact h.congr (Qd _ λ z=>by simp[Function.comp_apply,e.symm_apply_apply])
     · exact ((hf.mul h2).comp h0).aestronglyMeasurable
     · exact e.measurable.aemeasurable
    rw[WT _ hJ];refine Qb (Qd _ λ y=>?_);have hI:∀ x:O,wU (-(Fin.cons k m)) (e.symm (x,y)) =
     fourier (T:=(1:O)) (-k) (x:AddCircle (1:O))*wU (-m) y:=λ x=>by
     rw[kC,kC,J1];simp[e]
    simp_rw[hI,<-QF];exact integral_mul_const _ _
   have h1d:∀ y:xH d,∑' k:ℤ,‖g k y‖ₑ^2=∫⁻ x in Ioc (0:O) 1,‖f (e.symm (x,y))‖ₑ^2:=by
    intro y;have h3:Continuous (λ x:O=>f (e.symm (x,y))):=hf.comp (h0.comp (continuous_id.prodMk y9));let eqI:=AddCircle.equivIoc (1:O) 0;have hL:=AddCircle.measurePreserving_mk (1:O) 0;let h5:AddCircle (1:O)->X:=λ t=>f (e.symm ((eqI t).1,y))
    have h7:∀ x ∈ Ioc (0:O) 1,h5 (x:AddCircle (1:O))=f (e.symm (x,y)):=by
     intro x hx
     have hG:(eqI (x:AddCircle (1:O))).1=x:=by
      have:eqI ((⟨x,by simpa using hx⟩:Ioc (0:O) (0+1)):AddCircle (1:O))=⟨x,by simpa using hx⟩:=eqI.apply_symm_apply _
      exact congrArg Yt this
     simp[h5,hG]
    obtain ⟨M,hM⟩:=(KH (a:=(0:O)) (b:=1)).exists_bound_of_continuousOn h3.continuousOn;have hd:AEStronglyMeasurable h5 AddCircle.haarAddCircle:=(h3.measurable.comp (Measurable.subtype_val (AddCircle.measurableEquivIoc (1:O) 0).measurable)).aestronglyMeasurable
    have hn:MemLp h5 2 AddCircle.haarAddCircle:=by
     refine MemLp.of_bound hd M (Qd _ λ t=>?_);exact hM (eqI t).1 (WC (by simpa using (eqI t).2))
    let h6:Lp X 2 AddCircle.haarAddCircle:=hn.toLp h5;have ha:(AddCircle.haarAddCircle (T:=(1:O)))=(volume:Measure (AddCircle (1:O))):=by simpa[XX] using (XX (T:=(1:O))).symm
    have he:MeasurePreserving (QuotientAddGroup.mk:O->AddCircle (1:O))
     (zvI) (AddCircle.haarAddCircle (T:=(1:O))):=by
     have h:MeasurePreserving (QuotientAddGroup.mk:O->AddCircle (1:O))
      ((volume:Measure O).restrict (Ioc (0:O) 1)) (volume:Measure (AddCircle (1:O))):=by simpa[zero_add] using hL
     rwa[<-ha] at h
    have hk:∀ᵐ x ∂(zvI),h6 (QuotientAddGroup.mk x:AddCircle (1:O))=f (e.symm (x,y)):=by
     have hu:∀ᵐ t ∂(AddCircle.haarAddCircle (T:=(1:O))),h6 t=h5 t:=hn.coeFn_toLp;have hv:∀ᵐ x ∂(zvI),h6 (QuotientAddGroup.mk x:AddCircle (1:O))=h5 (QuotientAddGroup.mk x:AddCircle (1:O)):=he.quasiMeasurePreserving.ae hu
     filter_upwards [hv,ae_restrict_mem QM] with x hx hxI
     exact hx.trans (h7 x hxI)
    have hm:∀ k:ℤ,fourierCoeff (h6:AddCircle (1:O)->X) k=g k y:=by
     intro k;rw[fourierCoeff_eq_intervalIntegral _ k 0];simp only[zero_add,one_div,inv_one,one_smul];rw[intervalIntegral.integral_of_le (by norm_num:(0:O)<=1)];refine Qb ?_
     filter_upwards [hk] with x hx
     simp only[smul_eq_mul,hx,Kr]
    have h9:=hasSum_sq_fourierCoeff h6;simp_rw[hm] at h9;have hz:∫ t:AddCircle (1:O),‖h6 t‖^2 ∂AddCircle.haarAddCircle =
     ∫ x in Ioc (0:O) 1,‖f (e.symm (x,y))‖^2:=by
     have ho:∫ t:AddCircle (1:O),‖h6 t‖^2 ∂AddCircle.haarAddCircle =
      ∫ t:AddCircle (1:O),‖h5 t‖^2 ∂AddCircle.haarAddCircle:=
      Qb (by
        filter_upwards [hn.coeFn_toLp] with t ht;rw[ht])
     rw[ho,ha,<-AddCircle.integral_preimage (T:=(1:O)) 0,zero_add];refine XP QM λ x hx=>?_;rw[h7 x hx]
    rw[hz] at h9;have hj:(∑' k:ℤ,‖g k y‖^2)=∫ x in Ioc (0:O) 1,‖f (e.symm (x,y))‖^2:=h9.tsum_eq
    have hg:∑' k:ℤ,‖g k y‖ₑ^2=ENNReal.ofReal (∑' k:ℤ,‖g k y‖^2):=by
     rw[K6 (λ _=>Q4 _) h9.summable];refine QV λ k=>?_;rw[Xs (Q7 _),WL]
    have hh:∫⁻ x in Ioc (0:O) 1,‖f (e.symm (x,y))‖ₑ^2 =
     ENNReal.ofReal (∫ x in Ioc (0:O) 1,‖f (e.symm (x,y))‖^2):=by
     have hi:IntegrableOn (λ x:O=>‖f (e.symm (x,y))‖^2) (Ioc (0:O) 1) volume:=((h3.norm.pow 2).continuousOn.integrableOn_compact KH).mono_set WC;rw[Y2 hi (Qd _ λ _=>Q4 _)];refine WH λ x=>?_;rw[Xs (Q7 _),WL]
    rw[hg,hh,hj]
   calc ∑' n:xL (d+1),‖xl f n‖ₑ^2
       = ∑' p:ℤ × xL d,‖xl f (Fin.cons p.1 p.2)‖ₑ^2:=by rw[<-ef.symm.tsum_eq];rfl
     _ = ∑' k:ℤ,∑' m:xL d,‖xl (g k) m‖ₑ^2:=by
         rw[ENNReal.tsum_prod'];exact QV λ k=>QV λ m=>by rw[hl k m]
     _ = ∑' k:ℤ,∫⁻ y in x4 d,‖g k y‖ₑ^2:=QV λ k=>qz d (g k) (h8 k)
     _ = ∫⁻ y in x4 d,∑' k:ℤ,‖g k y‖ₑ^2:=(lintegral_tsum λ k=>(h8 k).enorm.measurable.pow_const 2 |>.aemeasurable).symm
     _ = ∫⁻ y in x4 d,∫⁻ x in Ioc (0:O) 1,‖f (e.symm (x,y))‖ₑ^2:=WH h1d
     _ = ∫⁻ z in x4 (d+1),‖f z‖ₑ^2:=by
      have h1:=hK.lintegral_comp_emb e.measurableEmbedding (λ p=>‖f (e.symm p)‖ₑ^2);simp only[e.symm_apply_apply] at h1;rw[h1,MeasureTheory.lintegral_prod_symm];exact ((hf.comp h0).enorm.measurable.pow_const 2).aemeasurable
lemma kO {d:ℕ}{f:xH d->X}(hf:Continuous f):Summable (λ n:xL d=>‖xl f n‖^2) ∧ ∑' n:xL d,‖xl f n‖^2=∫ z in x4 d,‖f z‖^2:=by
 have h5:IsCompact (closure (x4 d)):=by exact xg
 have h0:IntegrableOn (λ z:xH d=>‖f z‖^2) (x4 d) volume:=((hf.norm.pow 2).continuousOn.integrableOn_compact (μ:=volume) h5).mono_set Qw
 have h7:∫⁻ z in x4 d,‖f z‖ₑ^2=ENNReal.ofReal (∫ z in x4 d,‖f z‖^2):=by
  rw[Y2 h0 (Qd _ λ _=>Q4 _)];refine WH λ z=>?_;rw[Xs (Q7 _),WL]
 have h4:=qz d f hf;rw[h7] at h4
 have h3:Summable (λ n:xL d=>‖xl f n‖^2):=by
  have hne:∑' n:xL d,‖xl f n‖ₑ^2 ≠ ⊤:=by rw[h4];exact ZD
  have h1:=YY hne;refine h1.congr λ n=>?_;simp[ENNReal.toReal_pow,toReal_enorm]
 refine ⟨h3,?_⟩
 have h6:∑' n:xL d,‖xl f n‖ₑ^2=ENNReal.ofReal (∑' n:xL d,‖xl f n‖^2):=by
  rw[K6 (λ _=>Q4 _) h3];refine QV λ n=>?_;rw[Xs (Q7 _),WL]
 rw[h6] at h4;have h1:0 ≤ ∑' n:xL d,‖xl f n‖^2:=K8 λ _=>Q4 _;have h2:0 <= ∫ z in x4 d,‖f z‖^2:=Y5 (K1 λ _=>QM) λ _ _=>Q4 _;exact (Yw h1 h2).mp h4
lemma kd {d:ℕ}(u:xB d):‖wX d u‖^2+∑ j:Fin d,‖wQ j u‖^2=‖u‖^2:=by
 have h0:∀ c:xB d,‖c‖^2=∑' n:xL d,‖c n‖^2:=λ c=>by
  have:=lp.norm_rpow_eq_tsum (by norm_num:(0:O) < (2:ℝ≥0∞).toReal) c
  simp only[QL] at this;simpa using this
 have h1:∀ c:xB d,Summable (λ n:xL d=>‖c n‖^2):=λ c=>by simpa[QL] using (lp.memℓp c).summable (by norm_num:(0:O) < (2:ℝ≥0∞).toReal)
 rw[h0 (wX d u),h0 u];simp_rw[h0 (wQ _ u)];rw[<-Wf (λ j _=>h1 (wQ j u)),<- (h1 (wX d u)).tsum_add (XK λ j _=>h1 (wQ j u))];refine QV λ n=>?_
 simp only[wX,wQ,wg,Qp,ZH,ZG,Qg,KC,KQ,Kw,
  Qn (yi _),Qn j9,mul_one,QG,inv_pow,div_pow,Qj (wF n).le]
 rw[<-Qr,<-Xg]
 have h2:(xi n)⁻¹+∑ j:Fin d,2^2*Zp^2*|(n j:O)|^2/xi n=1:=by
  rw[<-XU,inv_eq_one_div,<-add_div];have hsq:∀ j:Fin d,2^2*Real.pi^2*|(n j:O)|^2=(2*Real.pi*(n j:O))^2:=by intro j;rw[KF];ring
  simp_rw[hsq];exact div_self (KX (wF n))
 rw[h2,QW]
def wp (d:ℕ):O:=Real.sqrt (∑' n:xL d,(xi n)⁻¹^d)
lemma ki (d:ℕ):0<=wp d:=yi _
lemma qr {d:ℕ}(c:xB d):Summable (λ n:xL d=>(Z9 (xi n))⁻¹^d*‖c n‖) ∧ ∑' n:xL d,(Z9 (xi n))⁻¹^d*‖c n‖ ≤ wp d*‖c‖:=by
 have h4:=qa d;have h3:Summable (λ n:xL d=>‖c n‖^2):=by simpa[QL] using (lp.memℓp c).summable (by norm_num:(0:O) < (2:ℝ≥0∞).toReal)
 have h0:‖c‖^2=∑' n:xL d,‖c n‖^2:=by
  have:=lp.norm_rpow_eq_tsum (by norm_num:(0:O) < (2:ℝ≥0∞).toReal) c
  simp only[QL] at this;simpa using this
 have h5:∀ S:Finset (xL d),∑ n ∈ S,(Z9 (xi n))⁻¹^d*‖c n‖ ≤ wp d*‖c‖:=by
  intro S;have hcs:=KU S
   (λ n=>(Z9 (xi n))⁻¹^d) (λ n=>‖c n‖)
  have h1:∑ n ∈ S,((Z9 (xi n))⁻¹^d)^2 ≤ ∑' n:xL d,(xi n)⁻¹^d:=by
   calc ∑ n ∈ S,((Real.sqrt (xi n))⁻¹^d)^2
       = ∑ n ∈ S,(xi n)⁻¹^d:=Qf rfl λ n _=>by rw[<-Kh,Kr,Kh,inv_pow,Qj (wF n).le]
     _ ≤ ∑' n:xL d,(xi n)⁻¹^d:=h4.sum_le_tsum S (λ _ _=>Qt (inv_nonneg.mpr (wF _).le) d)
  have h2:∑ n ∈ S,‖c n‖^2 ≤ ‖c‖^2:=by rw[h0];exact h3.sum_le_tsum S (λ _ _=>Q4 _)
  have hsq:(∑ n ∈ S,(Real.sqrt (xi n))⁻¹^d*‖c n‖)^2 ≤ (wp d*‖c‖)^2:=by
   rw[QG,wp,Qj (K8 λ _=>Qt (inv_nonneg.mpr (wF _).le) d)];exact hcs.trans (KJ h1 h2 (yr λ _ _=>Q4 _) (K8 λ _=>Qt (inv_nonneg.mpr (wF _).le) d))
  have hlhs0:0 ≤ ∑ n ∈ S,(Real.sqrt (xi n))⁻¹^d*‖c n‖:=yr λ _ _=>Q5 (Qt (inv_nonneg.mpr (yi _)) d) (Q7 _);have hrhs0:0<=wp d*‖c‖:=Q5 (ki d) (Q7 c);nlinarith
 have h6:Summable (λ n:xL d=>(Real.sqrt (xi n))⁻¹^d*‖c n‖):=Ke (λ _=>Q5 (Qt (inv_nonneg.mpr (yi _)) d) (Q7 _)) h5;exact ⟨h6,h6.tsum_le_of_sum_le h5⟩
def x1 (d s:ℕ) (c:xB d) (z:xH d):X:=∑' n:xL d,((Real.sqrt (xi n))⁻¹^s:X)*c n*wU n z
lemma q5 {d:ℕ}(n:xL d) (s:ℕ):‖(((Real.sqrt (xi n))⁻¹^s:X))‖=(Real.sqrt (xi n))⁻¹^s:=by rw[Yc,Qg,Qn (inv_nonneg.mpr (Qm _))]
lemma wb (d s:ℕ) (hds:d<=s) (c e:xB d) (z:xH d):x1 d s (c+e) z=x1 d s c z+x1 d s e z:=by
 have h0:∀ u:xB d,Summable (λ n:xL d=>((Z9 (xi n))⁻¹^s:X)*u n*wU n z):=by
  intro u;refine (qr u).1.of_norm_bounded λ n=>?_;rw[Qp,Qp,kX,mul_one,q5];refine j7 ?_ (Q7 _);exact KW (by positivity) (inv_le_one_of_one_le₀ (ka n)) hds
 unfold x1;rw[<- (h0 c).tsum_add (h0 e)];refine QV λ n=>?_;change _*(c n+e n)*_=_;ring
lemma w2 (d s:ℕ) (a:X) (c:xB d) (z:xH d):x1 d s (a • c) z=a*x1 d s c z:=by
 unfold x1;rw[<-K3];refine QV λ n=>?_;change _*(a*c n)*_=_;ring
lemma kB (d s:ℕ) (hds:d<=s) (c:xB d) (z:xH d):‖x1 d s c z‖<=wp d*‖c‖:=by
 unfold x1;obtain ⟨h0,hle⟩:=qr c;have h1:∀ n:xL d,‖((Z9 (xi n))⁻¹^s:X)*c n*wU n z‖ ≤
   (Z9 (xi n))⁻¹^d*‖c n‖:=λ n=>by
  rw[Qp,Qp,kX,mul_one,q5];exact Q8 (KW (by positivity) (inv_le_one_of_one_le₀ (ka n)) hds) (Q7 _)
 have h2:Summable (λ n:xL d=>‖((Z9 (xi n))⁻¹^s:X)*c n*wU n z‖):=h0.of_nonneg_of_le (λ _=>Q7 _) h1
 calc ‖∑' n:xL d,((Real.sqrt (xi n))⁻¹^s:X)*c n*wU n z‖
     ≤ ∑' n:xL d,‖((Z9 (xi n))⁻¹^s:X)*c n*wU n z‖:=XL h2
   _ ≤ ∑' n:xL d,(Z9 (xi n))⁻¹^d*‖c n‖:=h2.tsum_le_tsum h1 h0
   _<=wp d*‖c‖:=hle
lemma k5 (d s:ℕ) (hds:d<=s) (c:xB d):Continuous (x1 d s c):=by
 unfold x1;refine continuous_tsum (λ n=>by unfold wU;fun_prop) (qr c).1 λ n z=>?_
 rw[Qp,Qp,kX,mul_one,q5];exact Q8 (KW (by positivity) (inv_le_one_of_one_le₀ (ka n)) hds) (Q7 _)
lemma kD (d s:ℕ) (hds:d<=s) (c:xB d) (n:xL d):xl (x1 d s c) n=((Z9 (xi n))⁻¹^s:X)*c n:=by
 unfold xl x1;have h0:∀ m:xL d,∀ z:xH d,‖((Z9 (xi m))⁻¹^s:X)*c m*wU m z*wU (-n) z‖ ≤
   (Z9 (xi m))⁻¹^d*‖c m‖:=λ m z=>by
  rw[Qp,Qp,Qp,kX,kX,mul_one,mul_one,q5];exact Q8 (KW (by positivity) (inv_le_one_of_one_le₀ (ka m)) hds) (Q7 _)
 have h1:(volume:Measure (xH d)) (x4 d)=1:=by
  have h:(Measure.pi λ _:Fin d=>(volume:Measure O)) (Set.univ.pi λ _=>Ioc (0:O) 1)=1:=by rw[XF];simp
  exact h
 haveI:IsFiniteMeasure ((volume:Measure (xH d)).restrict (x4 d)):=⟨by rw[Wr,h1];exact ENNReal.one_lt_top⟩
 have h5:∀ m:xL d,IntegrableOn
  (λ z=>((Z9 (xi m))⁻¹^s:X)*c m*wU m z*wU (-n) z) (x4 d) volume:=λ m=>by
  have h3:Continuous (λ z=>((Z9 (xi m))⁻¹^s:X)*c m*wU m z*wU (-n) z):=by unfold wU;fun_prop
  exact Integrable.of_bound h3.aestronglyMeasurable ((Z9 (xi m))⁻¹^d*‖c m‖) (Qd _ (h0 m))
 have h2:∀ z:xH d,(∑' m:xL d,((Z9 (xi m))⁻¹^s:X)*c m*wU m z)*wU (-n) z =
   ∑' m:xL d,((Z9 (xi m))⁻¹^s:X)*c m*wU m z*wU (-n) z:=
  λ z=>tsum_mul_right.symm
 simp_rw[h2];rw[Xi (λ m=>(h5 m).aestronglyMeasurable)]
 · have h4:∀ m:xL d,∫ z in x4 d,((Z9 (xi m))⁻¹^s:X)*c m*wU m z*wU (-n) z =
     if m=n then ((Z9 (xi n))⁻¹^s:X)*c n else 0:=λ m=>by
    have:∫ z in x4 d,((Z9 (xi m))⁻¹^s:X)*c m*wU m z*wU (-n) z =
     ((Z9 (xi m))⁻¹^s:X)*c m*xl (wU m) n:=by
     unfold xl;rw[<-Qa];exact Qb (Qd _ λ z=>by ring)
    rw[this,kI];split_ifs with h
    · subst h;simp
    · simp
   simp_rw[h4];rw[tsum_ite_eq]
 · refine ne_of_lt (Wd (XV (g:=λ m=>ENNReal.ofReal ((Z9 (xi m))⁻¹^d*‖c m‖)) λ m=>?_) ?_)
   · calc ∫⁻ z in x4 d,‖((Z9 (xi m))⁻¹^s:X)*c m*wU m z*wU (-n) z‖ₑ
         <= ∫⁻ _z in x4 d,ENNReal.ofReal ((Z9 (xi m))⁻¹^d*‖c m‖):=lintegral_mono λ z=>by rw[<-WL];exact YS (h0 m z)
       _=ENNReal.ofReal ((Real.sqrt (xi m))⁻¹^d*‖c m‖):=by rw[Wi,Wr,h1,mul_one]
   · rw[<-K6 (λ _=>Q5 (Qt (inv_nonneg.mpr (Qm _)) d) (Q7 _)) (qr c).1]
     exact XQ
lemma qU (d s:ℕ) (hds:d+1 ≤ s) (c:xB d) (z:xH d):Kv (x1 d s c) (∑ j:Fin d,(Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R:=O) (φ:=λ _:Fin d=>O) j)).smulRight (x1 d (s-1) (wQ j c) z)) z:=by
 let pj:Fin d->(xH d →L[O] X):=λ j => Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R:=O) (φ:=λ _:Fin d=>O) j);let L:xL d->xH d->xH d →L[O] X:=λ n w => ∑ j:Fin d,(ContinuousLinearMap.proj (R:=O) (φ:=λ _:Fin d=>O) j).smulRight (((Z9 (xi n))⁻¹^s:X)*c n*(2*Zp*Zi*(n j:X))*wU n w)
 have h8:∀ (n:xL d) (w:xH d),Kv (λ x:xH d=>((Z9 (xi n))⁻¹^s:X)*c n*wU n x) (L n w) w:=by
  intro n w;have ha:Kv
   (λ x:xH d=>(2*Zp*Zi:X)*∑ j:Fin d,(n j:X)*(x j:X)) ((2*Zp*Zi:X) • ∑ j:Fin d,(n j:X) • (pj j)) w:=by
   refine (W5 λ j _=>?_).const_mul _;exact (pj j).hasFDerivAt.const_mul (n j:X)
  have h9:=ha.cexp.const_mul (((Z9 (xi n))⁻¹^s:X)*c n);refine h9.congr_fderiv ?_;ext v
  simp only[L,pj,X7,W7,ContinuousLinearMap.comp_apply,Wh,
   W3,X1,smul_eq_mul,W2,Ql,wU]
  refine Qf rfl λ j _=>by ring
 let u:xL d->O:=λ n=>(d:O)*((Z9 (xi n))⁻¹^d*‖c n‖);have h3:Summable u:=(qr c).1.mul_left (d:O)
 have h2:∀ (n:xL d) (w:xH d),‖L n w‖ ≤ u n:=by
  intro n w;refine WG _ (Q5 (QE d) (Q5 (Qt (inv_nonneg.mpr (yi _)) d) (Q7 _))) λ v=>?_;simp only[L,X7,W7,Wh,W2]
  calc ‖∑ j:Fin d,(v j:X)*(((Real.sqrt (xi n))⁻¹^s:X)*c n * (2*Zp*Zi*(n j:X))*wU n w)‖
      ≤ ∑ j:Fin d,‖(v j:X)*(((Z9 (xi n))⁻¹^s:X)*c n * (2*Zp*Zi*(n j:X))*wU n w)‖:=ZF _ _
    _ ≤ ∑ _j:Fin d,(Z9 (xi n))⁻¹^d*‖c n‖*‖v‖:=by
        refine yq λ j _=>?_
        rw[Qp,Qp,Qp,Qp,kX,mul_one,Qg,QJ,q5,
         Qp,Qp,Qp,KC,Qg,KQ,Kw,Qn j9,mul_one]
        have h5:2*Zp*|(n j:O)| <= Z9 (xi n):=by
         have:=q2 n j
         rwa[Kj,KN (by positivity:(0:O) < 2*Real.pi)] at this
        have h4:(Z9 (xi n))⁻¹^s*(2*Zp*|(n j:O)|) ≤
         (Z9 (xi n))⁻¹^d:=by
         have h0:(Z9 (xi n))⁻¹^s =
          (Z9 (xi n))⁻¹^(s-1)*(Z9 (xi n))⁻¹:=by
          rw[<-X5,show s-1+1=s by omega]
         rw[h0,QF]
         calc (Real.sqrt (xi n))⁻¹^(s-1)*((Real.sqrt (xi n))⁻¹*(2*Zp*|(n j:O)|))
             <= (Z9 (xi n))⁻¹^(s-1)*1:=by
               refine Q3 ?_ (by positivity);rw[inv_mul_le_iff₀ (kE n),mul_one];exact h5
           _=(Real.sqrt (xi n))⁻¹^(s-1):=mul_one _
           _<=(Z9 (xi n))⁻¹^d:=KW (by positivity) (inv_le_one_of_one_le₀ (ka n)) (by omega)
        have hvj : |v j| <= ‖v‖:=Xa v j
        calc |v j| *((Real.sqrt (xi n))⁻¹^s*‖c n‖*(2*Zp*|(n j:O)|))
            = ((Z9 (xi n))⁻¹^s*(2*Real.pi*|(n j:O)|))*‖c n‖*|v j|:=by ring
          _<=(Z9 (xi n))⁻¹^d*‖c n‖*‖v‖:=KJ (Q8 h4 (Q7 _)) hvj (QI _) (Q5 (by positivity) (Q7 _))
    _=u n*‖v‖:=by simp[u];ring
 have h6:Summable (λ n:xL d=>((Z9 (xi n))⁻¹^s:X)*c n*wU n 0):=
  (qr c).1.of_norm_bounded λ n=>by
   rw[Qp,Qp,kX,mul_one,q5];exact Q8 (KW (by positivity) (inv_le_one_of_one_le₀ (ka n)) (by omega)) (Q7 _)
 have hd:=hasFDerivAt_tsum_of_isPreconnected h3 isOpen_univ isPreconnected_univ
  (λ n w _=>h8 n w) (λ n w _=>h2 n w) (Ye 0) h6 (Ye z)
 refine hd.congr_fderiv ?_;ext v;have h7:Summable (λ n:xL d=>L n z):=h3.of_norm_bounded (λ n=>h2 n z);rw[show (∑' n:xL d,L n z) v=∑' n:xL d,L n z v from (Xt O X v).map_tsum h7]
 simp only[L,X7,W7,ContinuousLinearMap.comp_apply,Wh,
  W3,smul_eq_mul,W2]
 have h1:∀ j:Fin d,Summable (λ n:xL d =>
  (v j:X)*(((Z9 (xi n))⁻¹^s:X)*c n * (2*Zp*Zi*(n j:X))*wU n z)):=by
  intro j;refine ((qr (wQ j c)).1.mul_left |v j|).of_norm_bounded λ n=>?_;have heq:((Z9 (xi n))⁻¹^s:X)*c n * (2*Zp*Zi*(n j:X))*wU n z =
   ((Z9 (xi n))⁻¹^(s-1):X)*wQ j c n*wU n z:=by
   simp only[wQ,wg];have h0:((Z9 (xi n))⁻¹^s:X) =
    ((Z9 (xi n))⁻¹^(s-1):X)*((Z9 (xi n))⁻¹:X):=by
    rw[show s=(s-1)+1 by omega,X5];push_cast;rfl
   rw[h0,Xm];push_cast;ring
  rw[heq,Qp,Qp,Qp,kX,mul_one,Qg,QJ,q5];exact Q3 (Q8 (KW (by positivity) (inv_le_one_of_one_le₀ (ka n)) (by omega)) (Q7 _)) (QI _)
 rw[Wf (λ j _=>h1 j)];refine yp rfl λ j _=>?_;rw[K3];congr 1;unfold x1;refine QV λ n=>?_;simp only[wQ,wg];have h0:((Z9 (xi n))⁻¹^s:X) =
  ((Z9 (xi n))⁻¹^(s-1):X)*((Z9 (xi n))⁻¹:X):=by
  rw[show s=(s-1)+1 by omega,X5];push_cast;rfl
 rw[h0,Xm];push_cast;ring
lemma qC (d s:ℕ) (h1:d+1<=s) (c:xB d):ContDiff O 1 (x1 d s c):=by
 let pr:Fin d->StrongDual O (xH d):=λ j => ContinuousLinearMap.proj (R:=O) (φ:=λ _:Fin d=>O) j;rw[contDiff_one_iff_fderiv];refine ⟨λ z=>(qU d s h1 c z).differentiableAt,?_⟩
 have h0:fderiv O (x1 d s c)=λ z =>
  ∑ j:Fin d,(pr j).smulRight (x1 d (s-1) (wQ j c) z):=by
  funext z;rw[(qU d s h1 c z).fderiv];ext v;simp[pr,W2]
 rw[h0];refine K9 _ λ j _=>?_;exact (Wg O (xH d) X (pr j)).continuous.comp (k5 d (s-1) (by omega) (wQ j c))
lemma qI (d s:ℕ) (hds:d+2<=s) (c:xB d):ContDiff O 2 (x1 d s c):=by
 let pr:Fin d->StrongDual O (xH d):=λ j => ContinuousLinearMap.proj (R:=O) (φ:=λ _:Fin d=>O) j;rw[show (2:WithTop ℕ∞)=(1:ℕ)+1 by norm_num,XE];refine ⟨λ z=>(qU d s (by omega) c z).differentiableAt,by simp,?_⟩
 have h0:fderiv O (x1 d s c)=λ z =>
  ∑ j:Fin d,(pr j).smulRight (x1 d (s-1) (wQ j c) z):=by
  funext z;rw[(qU d s (by omega) c z).fderiv];ext v;simp[pr,W2]
 rw[h0];refine KV λ j _=>?_;exact (Wg O (xH d) X (pr j)).contDiff.comp (qC d (s-1) (by omega) (wQ j c))
lemma kw (d s:ℕ) (hds:d+1<=s) (c:xB d) (j:Fin d) (z:xH d):fderiv O (x1 d s c) z (Pi.single j 1)=x1 d (s-1) (wQ j c) z:=by
 rw[(qU d s hds c z).fderiv]
 simp only[XG,W7,ContinuousLinearMap.comp_apply,Wh,
  W3,smul_eq_mul]
 rw[ZO j]
 · simp
 · intro k _ hk;simp[Pi.single_eq_of_ne hk]
 · intro h;exact (h (Qh j)).elim
lemma kt {d:ℕ}(j:Fin d) (c:xB d):‖wQ j c‖<=‖c‖:=by
 have hsplit:=kd c;have hle:‖wQ j c‖^2 ≤ ∑ k:Fin d,‖wQ k c‖^2:=Zf (f:=λ k=>‖wQ k c‖^2) (λ _ _=>Q4 _) (Qh j);nlinarith [Q4 ‖wX d c‖,Q7 (wQ j c),Q7 c]
lemma qk (d s:ℕ) (hds:d+1<=s) (c:xB d) (j:Fin d) (z:xH d):‖fderiv O (x1 d s c) z (Pi.single j 1)‖<=wp d*‖c‖:=by
 rw[kw d s hds c j z];exact (kB d (s-1) (by omega) _ z).trans (j6 (kt j c) (ki d))
lemma qg (d s:ℕ) (hds:d+2<=s) (c:xB d) (i j:Fin d) (z:xH d):‖fderiv O (λ w=>fderiv O (x1 d s c) w (Pi.single j 1)) z (Pi.single i 1)‖<=wp d*‖c‖:=by
 have h1:(λ w=>fderiv O (x1 d s c) w (Pi.single j 1)) =
  x1 d (s-1) (wQ j c):=by
  funext w;exact kw d s (by omega) c j w
 rw[h1];exact (qk d (s-1) (by omega) _ i z).trans (j6 (kt j c) (ki d))
lemma q0 {d:ℕ}{f:xH d->X}(h0:Continuous f) (hj:Summable (λ n:xL d=>‖xl f n‖)):∀ z ∈ x9 d,∑' n:xL d,xl f n*wU n z=f z:=by
 let g:xH d->X:=λ z=>∑' n:xL d,xl f n*wU n z
 have h1:Continuous g:=
  continuous_tsum (λ n=>by unfold wU;fun_prop) hj
   λ n z=>by rw[Qp,kX,mul_one]
 have ha:∀ n:xL d,xl g n=xl f n:=by
  intro n;unfold xl g
  have h9:(volume:Measure (xH d)) (x4 d)=1:=by
   have h:(Measure.pi λ _:Fin d=>(volume:Measure O)) (Set.univ.pi λ _=>Ioc (0:O) 1)=1:=by rw[XF];simp
   exact h
  have h8:∀ z:xH d,(∑' m:xL d,xl f m*wU m z)*wU (-n) z =
    ∑' m:xL d,xl f m*wU m z*wU (-n) z:=
   λ z=>tsum_mul_right.symm
  simp_rw[h8];rw[Xi]
  · have hh:∀ m:xL d,∫ z in x4 d,xl f m*wU m z*wU (-n) z =
      if m=n then xl f n else 0:=λ m=>by
     have:∫ z in x4 d,xl f m*wU m z*wU (-n) z =
      xl f m*xl (wU m) n:=by
      unfold xl;rw[<-Qa];exact Qb (Qd _ λ z=>by ring)
     rw[this,kI];split_ifs with h
     · subst h;simp
     · simp
    simp_rw[hh,tsum_ite_eq];rfl
  · intro m;exact (by unfold wU;fun_prop:Continuous _).aestronglyMeasurable
  · refine ne_of_lt (Wd (XV (g:=λ m=>ENNReal.ofReal ‖xl f m‖) λ m=>?_) ?_)
    · calc ∫⁻ z in x4 d,‖xl f m*wU m z*wU (-n) z‖ₑ
          <= ∫⁻ _z in x4 d,ENNReal.ofReal ‖xl f m‖:=lintegral_mono λ z=>by rw[<-WL,Qp,Qp,kX,kX,mul_one,mul_one]
        _=ENNReal.ofReal ‖xl f m‖:=by rw[Wi,Wr,h9,mul_one]
    · rw[<-K6 (λ _=>Q7 _) hj]
      exact XQ
 have h5:∫ z in x4 d,‖g z-f z‖^2=0:=by
  have he:=(kO (h1.sub h0)).2;change ∑' n:xL d,‖xl (g-f) n‖^2=∫ z in x4 d,‖g z-f z‖^2 at he;rw[<-he];have hb:IsCompact (closure (x4 d)):=by exact xg
  have h6:∀ n:xL d,‖xl (g-f) n‖^2=0:=λ n=>by
   have hf:xl (g-f) n=xl g n-xl f n:=by
    unfold xl;simp only[Pi.sub_apply,sub_mul];have hd:Continuous (wU (-n)):=by unfold wU;fun_prop
    exact integral_sub (((h1.mul hd).continuousOn.integrableOn_compact (μ:=volume) hb).mono_set Qw) (((h0.mul hd).continuousOn.integrableOn_compact (μ:=volume) hb).mono_set Qw)
   rw[hf,ha n,Ws,Jb,Xk Xu]
  simp_rw[h6,tsum_zero]
 have h4:Continuous (λ z:xH d=>‖g z-f z‖^2):=(h1.sub h0).norm.pow 2
 have hae:∀ᵐ z ∂((volume:Measure (xH d)).restrict (x4 d)),‖g z-f z‖^2=0:=by
  have hb:IsCompact (closure (x4 d)):=by exact xg
  have hk:=(h4.continuousOn.integrableOn_compact (μ:=volume) hb).mono_set Qw;exact (Yo (λ _=>Q4 _) hk).mp h5
 intro z hz
 by_contra hne
 have hn:0 < ‖g z-f z‖^2:=by positivity [sub_ne_zero.mpr hne]
 have hg:IsOpen (x9 d ∩ {w|0 < ‖g w-f w‖^2}):=(WD finite_univ λ _ _=>Xl).inter (YT y9 h4);have hl:z ∈ x9 d ∩ {w|0 < ‖g w-f w‖^2}:=⟨hz,hn⟩;have h7:x9 d ∩ {w|0 < ‖g w-f w‖^2} ⊆ x4 d:=λ w hw=>λ j _=>Kx (hw.1 j trivial)
 have hc:(volume:Measure (xH d)) (x9 d ∩ {w|0 < ‖g w-f w‖^2})=0:=by
  have h2:((volume:Measure (xH d)).restrict (x4 d)) {w|‖g w-f w‖^2 ≠ 0}=0:=by simpa[ae_iff] using hae
  have h3:(volume:Measure (xH d)) ({w|‖g w-f w‖^2 ≠ 0} ∩ x4 d)=0:=by rwa[WM (K1 λ _=>QM)] at h2
  have hi:x9 d ∩ {w|0 < ‖g w-f w‖^2} ⊆ {w|‖g w-f w‖^2 ≠ 0} ∩ x4 d:=λ w hw=>⟨KX hw.2,h7 hw⟩;exact Wq hi h3
 have hm:(x9 d ∩ {w|0 < ‖g w-f w‖^2}).Nonempty:=⟨z,hl⟩;exact (hg.measure_pos volume hm).ne' hc
end
end TorusSobolev
namespace TorusElliptic
open TorusSobolev
abbrev xe {d:ℕ}(j:Fin d):Fin d->O:=Pi.single j 1
noncomputable def dq {d:ℕ}(j:Fin d) (h:O) (f:(Fin d->O)->O) (z:Fin d->O):O:=(f (z+h • xe j)-f z)/h
lemma wA {d:ℕ}(j:Fin d) (h:O) (f:(Fin d->O)->O) (z:Fin d->O):dq j (-h) f z=dq j h f (z-h • xe j):=by
 unfold dq;have heq:z+(-h) • xe j=z-h • xe j:=by simp[sub_eq_add_neg]
 have h0:z-h • xe j+h • xe j=z:=by simp
 rw[heq,h0];ring
lemma xq {d:ℕ}(j:Fin d) (h:O) (a b:(Fin d->O)->O) (z:Fin d->O):dq j h (λ x=>a x*b x) z=a (z+h • xe j)*dq j h b z+dq j h a z*b z:=by unfold dq;ring
lemma qw {d:ℕ}{f:(Fin d->O)->O}(j:Fin d) {h M:O}(hh:h ≠ 0) (hf:ContDiff O 1 f) (z:Fin d->O) (hM:∀ t ∈ Icc (0:O) 1,|fderiv O f (z+(t*h) • xe j) (xe j)| ≤ M) :
 |dq j h f z| <= M:=by
 let γ:O->O:=λ t=>f (z+(t*h) • xe j)
 have hγ_d:∀ t:O,HasDerivAt γ (h*fderiv O f (z+(t*h) • xe j) (xe j)) t:=by
  intro t
  have h6:HasDerivAt (λ s:O=>z+(s*h) • xe j) (h • xe j) t:=by
   have h1:HasDerivAt (λ s:O=>s*h) h t:=by simpa using (XC t).mul_const h
   exact (h1.smul_const (xe j)).const_add z
  exact ((xc hf _).comp_hasDerivAt t h6).congr_deriv (by simp[YB,smul_eq_mul])
 have h4:Wk γ (Icc 0 1):=λ t _=>(hγ_d t).continuousAt.continuousWithinAt;have h5:DifferentiableOn O γ (Ioo 0 1):=λ t _=>(hγ_d t).differentiableAt.differentiableWithinAt;obtain ⟨c,hc,h2⟩:=exists_deriv_eq_slope γ Yq h4 h5;have h0:deriv γ c=h*fderiv O f (z+(c*h) • xe j) (xe j):=(hγ_d c).deriv
 have h3:dq j h f z=fderiv O f (z+(c*h) • xe j) (xe j):=by
  unfold dq;have h1:γ 1 - γ 0=f (z+h • xe j)-f z:=by simp[γ]
  rw[h0,h1,sub_zero,Yg] at h2;rw[<-h2,mul_div_cancel_left₀ _ hh]
 rw[h3];exact hM c (Ioo_subset_Icc_self hc)
lemma qm {d:ℕ}{f:(Fin d->O)->O}(j:Fin d) (hcs:Q1 f):Q1 (λ z=>fderiv O f z (xe j)):=by
 refine Z2 (hcs.fderiv O).isCompact λ z hz=>?_
 by_contra hnot
 apply hz;change fderiv O f z (xe j)=0;rw[Q0 hnot];simp
lemma ww {d:ℕ}{f:(Fin d->O)->O}(j:Fin d) {h:O}(hh:h ≠ 0) (hf:ContDiff O 1 f) (hcs:Q1 f):∫ z,(dq j h f z)^2 <= ∫ z,(fderiv O f z (xe j))^2:=by
 let g:(Fin d->O)->O->O:=λ z t=>fderiv O f (z+(t*h) • xe j) (xe j);have h4:Continuous (λ z=>fderiv O f z (xe j)):=(wT hf _);have h9:Q1 (λ z=>fderiv O f z (xe j)):=qm j hcs;have h8:Continuous (Wz g):=h4.comp (continuous_fst.add ((continuous_snd.mul y9).smul y9));have h3:Integrable (Wz λ z t=>(g z t)^2)
  (volume.prod (volume.restrict (Ioc (0:O) 1))):=by
  let h2:Set (Fin d->O):=(λ p:(Fin d->O) × O=>p.1-(p.2*h) • xe j) '' (tsupport (λ z=>fderiv O f z (xe j)) ×ˢ Icc (0:O) 1);have ha:IsCompact h2:=(h9.isCompact.prod KH).image
   (continuous_fst.sub ((continuous_snd.mul y9).smul y9))
  have hl:∀ p:(Fin d->O) × O,p.2 ∈ Ioc (0:O) 1->p.1 ∉ h2->(g p.1 p.2)^2=0:=by
   intro p hp hnot
   have he:p.1+(p.2*h) • xe j ∉ tsupport (λ z=>fderiv O f z (xe j)):=by
    intro h7;apply hnot;exact ⟨(p.1+(p.2*h) • xe j,p.2),⟨h7,WC hp⟩,by simp⟩
   have h0:g p.1 p.2=0:=by exact j5 (f:=λ z=>fderiv O f z (xe j)) he
   rw[h0,Xk Xu]
  have hc:IntegrableOn (Wz λ z t=>(g z t)^2) (h2 ×ˢ Icc (0:O) 1)
   (volume.prod volume):=
   (h8.pow 2).continuousOn.integrableOn_compact (ha.prod KH)
  have h6:IntegrableOn (Wz λ z t=>(g z t)^2) (h2 ×ˢ Ioc (0:O) 1)
   (volume.prod volume):=
   hc.mono_set (Set.prod_mono Subset.rfl WC)
  have h1:IntegrableOn (Wz λ z t=>(g z t)^2) (h2 ×ˢ Set.univ)
   ((volume:Measure (Fin d->O)).prod (zvI)):=by
   have hm:((volume:Measure (Fin d->O)).prod (zvI)).restrict (h2 ×ˢ Set.univ) =
    ((volume:Measure (Fin d->O)).prod (volume:Measure O)).restrict (h2 ×ˢ Ioc (0:O) 1):=by
    rw[<-ZB,<-ZB,Measure.restrict_restrict Y7,Set.univ_inter]
   rw[IntegrableOn,hm];exact h6
  have hb:∀ᵐ p ∂((volume:Measure (Fin d->O)).prod (zvI)),p ∉ h2 ×ˢ Set.univ->(g p.1 p.2)^2=0:=by
   have hae:∀ᵐ p ∂((volume:Measure (Fin d->O)).prod (zvI)),p.2 ∈ Ioc (0:O) 1:=by
    rw[Measure.ae_prod_iff_ae_ae (measurable_snd QM)];exact Qd _ λ _=>ae_restrict_mem QM
   filter_upwards [hae] with p hp hnot
   exact hl p hp (λ h=>hnot ⟨h,trivial⟩)
  have ho:Integrable ((h2 ×ˢ Set.univ).indicator (Wz λ z t=>(g z t)^2))
   ((volume:Measure (Fin d->O)).prod (zvI)):=
   h1.integrable_indicator (ha.isClosed.measurableSet.prod Y7)
  refine ho.congr ?_
  filter_upwards [hb] with p hp
  by_cases h7:p ∈ h2 ×ˢ Set.univ
  · rw[Set.indicator_of_mem h7]
  · rw[Set.indicator_of_notMem h7];exact (hp h7).symm
 have hpt:∀ z:Fin d->O,(dq j h f z)^2 ≤ ∫ t in Ioc (0:O) 1,(g z t)^2:=by
  intro z;have h5:Continuous (g z):=h4.comp (y9.add ((continuous_id.mul y9).smul y9))
  have hn:dq j h f z=∫ t in (0:O)..1,g z t:=by
   have hd:∀ t ∈ uIcc (0:O) 1,HasDerivAt (λ s:O=>f (z+(s*h) • xe j)) (h*g z t) t:=λ t _=>by
    have hj:HasDerivAt (λ s:O=>z+(s*h) • xe j) (h • xe j) t:=by
     have h1:HasDerivAt (λ s:O=>s*h) h t:=by simpa using (XC t).mul_const h
     exact (h1.smul_const (xe j)).const_add z
    exact ((xc hf _).comp_hasDerivAt t hj).congr_deriv (by simp[g,YB,smul_eq_mul])
   have hi:=intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((y9.mul h5).intervalIntegrable _ _)
   rw[intervalIntegral.integral_const_mul] at hi;simp only[QW,Kn,zero_smul,add_zero] at hi;unfold dq;rw[<-hi,mul_div_cancel_left₀ _ hh]
  rw[hn,<-intervalIntegral.integral_of_le (by norm_num:(0:O)<=1)];have hnonneg:0 <= ∫ t in (0:O)..1,(g z t - ∫ s in (0:O)..1,g z s)^2:=intervalIntegral.integral_nonneg (by norm_num) λ _ _=>Q4 _
  set m:O:=∫ s in (0:O)..1,g z s
  have hexp:∫ t in (0:O)..1,(g z t-m)^2=(∫ t in (0:O)..1,(g z t)^2)-m^2:=by
   have hq:WJ (λ t=>(g z t)^2) volume 0 1:=(h5.pow 2).intervalIntegrable _ _;have hr:WJ (λ t=>(2*m)*g z t) volume 0 1:=(y9.mul h5).intervalIntegrable _ _;have hi3:WJ (λ _:O=>m^2) volume 0 1:=y9.intervalIntegrable _ _;have heq:(λ t=>(g z t-m)^2)=λ t=>((g z t)^2-(2*m)*g z t)+m^2:=by funext t;ring
   rw[heq,intervalIntegral.integral_add (hq.sub hr) hi3,intervalIntegral.integral_sub hq hr,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const]
   simp only[sub_zero,smul_eq_mul,QW];change (∫ x:O in (0:O)..1,(g z x)^2)-2*m*m+m^2=_;ring
  linarith
 have hk:=MeasureTheory.integral_integral_swap h3;have hg:∀ t:O,∫ z,(g z t)^2=∫ z,(fderiv O f z (xe j))^2:=λ t => Kb (μ:=(volume:Measure (Fin d->O))) (λ z=>(fderiv O f z (xe j))^2) ((t*h) • xe j)
 calc ∫ z,(dq j h f z)^2
     <= ∫ z,∫ t in Ioc (0:O) 1,(g z t)^2:=QA (Qd _ λ _=>Q4 _) h3.integral_prod_left (Qd _ hpt)
   _ = ∫ t in Ioc (0:O) 1,∫ z,(g z t)^2:=hk
   _ = ∫ _t in Ioc (0:O) 1,∫ z,(fderiv O f z (xe j))^2:=by simp_rw[hg]
   _ = ∫ z,(fderiv O f z (xe j))^2:=by simp
lemma wP {a b ε:O}(hε:0 < ε) :
 |a*b| <= ε*a^2+b^2/(4*ε):=by
 have h1:0<=(2*ε*|a| - |b|)^2:=Q4 _;rw[Kj];have h2:4*ε*(|a| *|b|)<=4*ε^2*a^2+b^2:=by nlinarith [KF a,KF b]
 rw[show ε*a^2+b^2/(4*ε)=(4*ε^2*a^2+b^2)/(4*ε) by field_simp];rw[le_div_iff₀ (by positivity)];linarith
lemma xs {d:ℕ}(j:Fin d) (h:O) {u v:(Fin d->O)->O}(hu:Integrable (λ z=>u (z+h • xe j)*v z)) (hv:Integrable (λ z=>u z*v z)):∫ z,u z*dq j (-h) v z=-∫ z,dq j h u z*v z:=by
 have h3:∫ z,u z*v (z-h • xe j)=∫ z,u (z+h • xe j)*v z:=by
  have h1:=Kb (μ:=(volume:Measure (Fin d->O)))
   (λ z=>u z*v (z-h • xe j)) (h • xe j)
  simpa[Ka] using h1.symm
 have h1:(λ z=>u z*dq j (-h) v z) =
  λ z=>h⁻¹*(u z*v z-u z*v (z-h • xe j)):=by
  funext z;unfold dq
  have:z+(-h) • xe j=z-h • xe j:=by simp[sub_eq_add_neg]
  rw[this];ring
 have h2:(λ z=>dq j h u z*v z) =
  λ z=>h⁻¹*(u (z+h • xe j)*v z-u z*v z):=by
  funext z;unfold dq;ring
 have h0:Integrable (λ z=>u z*v (z-h • xe j)):=by
  have:=hu.comp_sub_right (h • xe j)
  simpa[Kz] using this
 rw[h1,h2,Qa,Qa,integral_sub hv h0,integral_sub hu hv,h3];ring
lemma w3 {d:ℕ}{f:(Fin d->O)->O}(j k:Fin d) (h:O) (hf:ContDiff O 1 f) (z:Fin d->O):fderiv O (dq j h f) z (xe k)=dq j h (λ x=>fderiv O f x (xe k)) z:=by
 have hd1:=(hf.differentiable (by simp) (z+h • xe j)).hasFDerivAt;have hd2:=(xc hf z);have hsh:Kv (λ x:Fin d->O=>x+h • xe j) (ContinuousLinearMap.id O _) z:=(YG z).add_const (h • xe j);have h0:=((hd1.comp z hsh).sub hd2).const_mul h⁻¹;have heq:dq j h f=λ y=>h⁻¹*((f ∘ λ x=>x+h • xe j)-f) y:=by funext x;unfold dq;simp[Function.comp_apply];ring
 rw[heq,h0.fderiv];simp only[dq,X1,ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,smul_eq_mul];ring
lemma k3 {d:ℕ}{K U:Set (Fin d->O)}(hK:IsCompact K) (hU:IsOpen U) (hKU:K ⊆ U):∃ χ:(Fin d->O)->O,ContDiff O Z8 χ ∧ (∀ z,0 ≤ χ z ∧ χ z ≤ 1) ∧ (∀ z ∈ K,χ z=1) ∧ Q1 χ ∧ tsupport χ ⊆ U:=by
 classical
 have hpt:∀ x ∈ K,∃ r:O,0 < r ∧ closedBall x (2*r) ⊆ U:=by
  intro x hx;obtain ⟨Q,hδ,hg⟩:=Metric.isOpen_iff.mp hU x (hKU hx);refine ⟨Q/3,by positivity,λ y hy=>hg ?_⟩;exact Wd (mem_closedBall.mp hy) (by linarith)
 choose r hr_pos hr_sub using hpt;obtain ⟨F,hk,h8,hj⟩:=hK.elim_finite_subcover_image (c:=λ x:Fin d->O=>if hx:x ∈ K then ball x (r x hx) else ∅) (λ x _=>by by_cases hx:x ∈ K <;> simp[hx,isOpen_ball,isOpen_empty]) (λ x hx=>mem_iUnion₂.mpr ⟨x,hx,by simp[hx,mem_ball_self (hr_pos x hx)]⟩)
 let Fs:Finset (Fin d->O):=h8.toFinset;have h2:∀ x ∈ Fs,x ∈ K:=λ x hx=>hk (h8.mem_toFinset.mp hx);let b:(x:Fin d->O)->x ∈ K->ContDiffBump x:=λ x hx => { rIn:=r x hx,rOut:=2*r x hx,rIn_pos:=hr_pos x hx,rIn_lt_rOut:=by linarith [hr_pos x hx] }
 let χ:(Fin d->O)->O:=λ z => 1 - ∏ x ∈ Fs.attach,(1-(b x.1 (h2 x.1 x.2)) z);have hf:∀ x:Fs,z0 (b x.1 (h2 x.1 x.2)):=λ x=>(b x.1 (h2 x.1 x.2)).contDiff
 have hχ_cd:ContDiff O Z8 χ:=by
  have h9:∀ (s:Finset Fs),z0 (λ z=>∏ x ∈ s,(1-(b x.1 (h2 x.1 x.2)) z)):=by
   intro s;refine Finset.induction_on s (by simpa using Qo) λ a s ha ih=>?_;have heq:(λ z=>∏ x ∈ insert a s,(1-(b x.1 (h2 x.1 x.2)) z)) =
    λ z=>(1-(b a.1 (h2 a.1 a.2)) z)*∏ x ∈ s,(1-(b x.1 (h2 x.1 x.2)) z):=by
    funext z;exact Finset.prod_insert ha
   rw[heq];exact (contDiff_const.sub (hf a)).mul ih
  exact contDiff_const.sub (h9 Fs.attach)
 have hχ_bdd:∀ z,0 ≤ χ z ∧ χ z ≤ 1:=by
  intro z;have hprod0:0 ≤ ∏ x ∈ Fs.attach,(1-(b x.1 (h2 x.1 x.2)) z):=ZZ λ x _=>sub_nonneg.mpr (b x.1 (h2 x.1 x.2)).le_one;have he:∏ x ∈ Fs.attach,(1-(b x.1 (h2 x.1 x.2)) z) ≤ 1:=Finset.prod_le_one (λ x _=>sub_nonneg.mpr (b x.1 (h2 x.1 x.2)).le_one) (λ x _=>sub_le_self 1 (b x.1 (h2 x.1 x.2)).nonneg);exact ⟨by dsimp[χ];linarith,by dsimp[χ];linarith⟩
 have hχ_one:∀ z ∈ K,χ z=1:=by
  intro z hz;obtain ⟨x,hl,hi⟩:=mem_iUnion₂.mp (hj hz);simp only[dif_pos (hk hl)] at hi;have hd:x ∈ Fs:=h8.mem_toFinset.mpr hl
  have hh:(1-(b x (h2 x hd)) z)=0:=by
   have h1:(b x (h2 x hd)) z=1:=(b x (h2 x hd)).one_of_mem_closedBall (Zj hi);linarith
  have hprod:∏ y ∈ Fs.attach,(1-(b y.1 (h2 y.1 y.2)) z)=0:=Y1 (J9 Fs ⟨x,hd⟩) hh;dsimp[χ];linarith
 let hc:Set (Fin d->O):=⋃ x ∈ Fs.attach,closedBall x.1 (2*r x.1 (h2 x.1 x.2));have h3:IsCompact hc:=Fs.attach.isCompact_biUnion λ x _=>QY _ _
 have h5:hc ⊆ U:=by
  intro z hz;obtain ⟨x,_,hi⟩:=mem_iUnion₂.mp hz;exact hr_sub x.1 (h2 x.1 x.2) hi
 have h7:Function.support χ ⊆ hc:=by
  intro z hz
  by_contra hnot
  apply hz
  have he:∏ x ∈ Fs.attach,(1-(b x.1 (h2 x.1 x.2)) z)=1:=by
   refine Finset.prod_eq_one λ x _=>?_;have h6:z ∉ ball x.1 (2*r x.1 (h2 x.1 x.2)):=λ hb => hnot (mem_iUnion₂.mpr ⟨x,J9 Fs x,Zj hb⟩);have h0:(b x.1 (h2 x.1 x.2)) z=0:=(b x.1 (h2 x.1 x.2)).zero_of_le_dist (not_lt.mp (by simpa[mem_ball] using h6));linarith
  dsimp[χ];linarith
 have h4:tsupport χ ⊆ hc:=QD h7 h3.isClosed;exact ⟨χ,hχ_cd,hχ_bdd,hχ_one,h3.of_isClosed_subset Yn h4,h4.trans h5⟩
lemma sq_sum_le_card_mul_sum_sq {ι:Type*}(s:Finset ι) (x:ι -> O):(∑ i ∈ s,x i)^2 ≤ s.card*∑ i ∈ s,(x i)^2:=by simpa using KU s (λ _=>(1:O)) x
lemma qV {d:ℕ}{f g:(Fin d->O)->O}(hf:Continuous f) (hg:Continuous g) (hcs:Q1 g):Integrable (λ z=>f z*g z):=(hf.mul hg).integrable_of_hasCompactSupport (xE hcs _ λ z h0=>by simp[h0])
lemma ks {d:ℕ}{c χ g w:(Fin d->O)->O}{U:Set (Fin d->O)}
 {lam Mc Mdχ h:O}(j:Fin d) (hlam:0 < lam) (hMc:0 ≤ Mc) (hMdχ:0 ≤ Mdχ) (hh:h ≠ 0) (he:QZ U) (hχ_cs:Q1 χ) (hχ_cd:ContDiff O 2 χ) (hχ_bdd:∀ z,0 ≤ χ z ∧ χ z ≤ 1) (hχ_d_bdd:∀ z k,|fderiv O χ z (xe k)| ≤ Mdχ) (hc_cont:Continuous c) (hg_cont:Continuous g) (hr:IntegrableOn (λ z=>(g z)^2) U) (h7:ContDiff O 2 w) (hf:Q1 w) (hj:∀ z ∈ U,|c z| ≤ Mc) (hd:∀ z ∈ tsupport χ,z ∈ U ∧ z+h • xe j ∈ U ∧ z-h • xe j ∈ U) :
 let v:(Fin d->O)->O:=λ z=>(χ z)^2*dq j h w z;let G:O:=∫ z,(χ z)^2*∑ i:Fin d,(dq j h (λ x=>fderiv O w x (xe i)) z)^2
 |∫ z,(c z*w z-g z)*dq j (-h) v z| <= (lam/4)*G+lam*Mdχ^2*(∫ z,(fderiv O w z (xe j))^2) +(2/lam)*(2*Mc^2*(∫ z,(w z)^2)+2*(∫ z in U,(g z)^2)):=by
 intro v G;let dw:Fin d->(Fin d->O)->O:=λ i z=>fderiv O w z (xe i);let dχ:Fin d->(Fin d->O)->O:=λ k z=>fderiv O χ z (xe k);let dv:Fin d->(Fin d->O)->O:=λ k z=>fderiv O v z (xe k);have hc:∀ i,Continuous (dw i):=λ i=>(wT h7 _);have h5:ContDiff O 2 (dq j h w):=by unfold dq;exact ((h7.comp (contDiff_id.add Qo)).sub h7).div_const h
 have hn:ContDiff O 2 v:=(hχ_cd.pow 2).mul h5;have hx:Q1 v:=Z2 hχ_cs.isCompact λ z hz=>by by_contra hnot;exact hz (by simp[v,Q0 hnot])
 have hq:∀ z,dv j z=(χ z)^2*dq j h (dw j) z+2*χ z*dχ j z*dq j h w z:=λ z=>by
  have h1:=((hχ_cd.differentiable (by simp) z).hasFDerivAt.pow 2).mul
   (xc h5 z)
  have hD:v=(λ x=>(χ x)^2)*dq j h w:=rfl;change fderiv O v z (xe j)=_;rw[hD,h1.fderiv];simp only[Wy,Wb,smul_eq_mul];rw[w3 j j h (h7.of_le (by norm_num)) z];dsimp[dw,dχ];ring
 have h9:∀ i,Continuous (dq j h (dw i)):=λ i=>by unfold dq;exact (((hc i).comp (continuous_id.add Qk)).sub (hc i)).div_const _
 have hi:Integrable (λ z=>(χ z)^2*∑ i:Fin d,(dq j h (dw i) z)^2):=((hχ_cd.continuous.pow 2).mul (K9 _ λ i _=>(h9 i).pow 2)).integrable_of_hasCompactSupport (Z2 hχ_cs.isCompact λ z hz=>by by_contra hnot;exact hz (by simp[Q0 hnot]))
 have h4:Integrable (λ z=>(dq j h w z)^2):=
  (h5.continuous.pow 2).integrable_of_hasCompactSupport (Z2 ((hf.isCompact.image (continuous_id.sub (y9:Continuous λ _:Fin d->O=>h • xe j))).union hf.isCompact) λ z hz=>by
     by_contra hnot;apply hz
     have h1:z ∉ tsupport w:=λ hm=>hnot (Or.inr hm);have h2:z+h • xe j ∉ tsupport w:=λ hm=>hnot (Or.inl ⟨z+h • xe j,hm,by simp⟩)
     simp[dq,Q0 h1,Q0 h2])
 have h8:Integrable (λ z=>(w z)^2):=x2 h7.continuous hf;have ha:∫ z,(dq j h w z)^2 <= ∫ z,(dw j z)^2:=ww j hh (h7.of_le (by norm_num)) hf
 have hk:∫ z,(dq j (-h) v z)^2<=2*G+8*Mdχ^2*∫ z,(dw j z)^2:=by
  have h1:∫ z,(dq j (-h) v z)^2 <= ∫ z,(dv j z)^2:=ww j (neg_ne_zero.mpr hh) (hn.of_le (by norm_num)) hx;have hw:∀ z,(dv j z)^2 ≤
   2*((χ z)^2*∑ i:Fin d,(dq j h (dw i) z)^2)+8*Mdχ^2*(dq j h w z)^2:=λ z=>by
   rw[hq z];have hsq:((χ z)^2*dq j h (dw j) z+2*χ z*dχ j z*dq j h w z)^2 ≤
    2*((χ z)^2*dq j h (dw j) z)^2+2*(2*χ z*dχ j z*dq j h w z)^2:=by
    nlinarith only [Q4 ((χ z)^2*dq j h (dw j) z-2*χ z*dχ j z*dq j h w z)]
   have hχ0:=(hχ_bdd z).1;have hχ1:=(hχ_bdd z).2;have hχsq:(χ z)^2<=1:=by nlinarith only [hχ0,hχ1]
   have hχ4:(χ z)^4<=(χ z)^2:=by nlinarith only [hχsq,Q4 (χ z)]
   have hp:(dq j h (dw j) z)^2 ≤ ∑ i:Fin d,(dq j h (dw i) z)^2:=Zf (f:=λ i=>(dq j h (dw i) z)^2) (λ _ _=>Q4 _) (Qh j)
   have ht1:((χ z)^2*dq j h (dw j) z)^2 ≤ (χ z)^2*∑ i:Fin d,(dq j h (dw i) z)^2:=by
    calc ((χ z)^2*dq j h (dw j) z)^2=(χ z)^4*(dq j h (dw j) z)^2:=by ring
      _<=(χ z)^2*(dq j h (dw j) z)^2:=j7 hχ4 (Q4 _)
      _ ≤ (χ z)^2*∑ i:Fin d,(dq j h (dw i) z)^2:=j6 hp (Q4 _)
   have ht2:(2*χ z*dχ j z*dq j h w z)^2<=4*Mdχ^2*(dq j h w z)^2:=by
    have hχsq:(χ z)^2<=1:=by nlinarith only [hχ0,hχ1]
    have hs:(dχ j z)^2<=Mdχ^2:=by
     have:=Xj (by linarith only [QI (dχ j z),hχ_d_bdd z j]) (hχ_d_bdd z j)
     simpa[KF] using this
    have hv:(χ z)^2*(dχ j z)^2<=Mdχ^2:=by
     calc (χ z)^2*(dχ j z)^2<=1*Mdχ^2:=
           KJ hχsq hs (Q4 _) X3
       _=Mdχ^2:=QW _
    rw[show (2*χ z*dχ j z*dq j h w z)^2=4*((χ z)^2*(dχ j z)^2)*(dq j h w z)^2 by ring];exact Q8 (Q3 hv (by norm_num)) (Q4 _)
   linarith only [hsq,ht1,ht2]
  have h2:∫ z,(dv j z)^2<=2*G+8*Mdχ^2*∫ z,(dq j h w z)^2:=by
   calc ∫ z,(dv j z)^2
       ≤ ∫ z,(2*((χ z)^2*∑ i:Fin d,(dq j h (dw i) z)^2)+8*Mdχ^2*(dq j h w z)^2):=QA (Qd _ λ _=>Q4 _) ((hi.const_mul 2).add (h4.const_mul _)) (Qd _ hw)
     _=2*G+8*Mdχ^2*∫ z,(dq j h w z)^2:=by rw[Qy (hi.const_mul 2) (h4.const_mul _),Qa,Qa]
  have h3:8*Mdχ^2*∫ z,(dq j h w z)^2<=8*Mdχ^2*∫ z,(dw j z)^2:=Q3 ha (by positivity);linarith only [h1,h2,h3]
 have ho:Q1 (dq j (-h) v):=
  Z2 ((hχ_cs.isCompact.image (continuous_id.add (y9:Continuous λ _:Fin d->O=>h • xe j))).union hχ_cs.isCompact) λ z hz=>by
    by_contra hnot;apply hz
    have h1:z ∉ tsupport χ:=λ hm=>hnot (Or.inr hm);have h2:z-h • xe j ∉ tsupport χ:=λ hm=>hnot (Or.inl ⟨z-h • xe j,hm,by simp⟩);rw[wA,dq];simp[v,Q0 h1,Q0 h2]
 have hg:Continuous (dq j (-h) v):=by unfold dq;exact ((hn.continuous.comp (continuous_id.add Qk)).sub hn.continuous).div_const _
 have hb:Integrable (λ z=>(dq j (-h) v z)^2):=x2 hg ho;have h6:Integrable (U.indicator λ x=>(g x)^2):=hr.integrable_indicator he;have hF:∀ z,|(c z*w z-g z)*dq j (-h) v z| ≤
  (lam/8)*(dq j (-h) v z)^2 +(2/lam)*(2*Mc^2*(w z)^2+2*U.indicator (λ x=>(g x)^2) z):=by
  intro z
  by_cases h0:dq j (-h) v z=0
  · simp only[h0,mul_zero,Xo,Xk Xu,zero_add]
    have hind:0<=U.indicator (λ x=>(g x)^2) z:=Set.indicator_nonneg (s:=U) (f:=λ x=>(g x)^2) (λ x _=>Q4 (g x)) z;positivity
  · have hG:z ∈ U:=by
     by_contra hnot
     have h1:z ∉ tsupport χ:=λ hm=>hnot (hd z hm).1
     have h2:z-h • xe j ∉ tsupport χ:=λ hm=>hnot (by
      have heq:z=(z-h • xe j)+h • xe j:=by simp
      rw[heq];exact (hd (z-h • xe j) hm).2.1)
     exact h0 (by rw[wA,dq];simp[v,Q0 h1,Q0 h2])
    have hy:=wP (a:=dq j (-h) v z) (b:=c z*w z-g z) (by positivity:0 < lam/8);rw[Kr] at hy;have hC:(c z*w z-g z)^2/(4*(lam/8))=(2/lam)*(c z*w z-g z)^2:=by field_simp;ring
    rw[hC] at hy
    have hB:(c z)^2<=Mc^2:=by
     have:=Xj (by linarith only [QI (c z),hj z hG]) (hj z hG)
     simpa[KF] using this
    have h1:(c z*w z-g z)^2<=2*Mc^2*(w z)^2+2*U.indicator (λ x=>(g x)^2) z:=by
     rw[Set.indicator_of_mem hG]
     have:(c z)^2*(w z)^2<=Mc^2*(w z)^2:=j7 hB (Q4 _)
     nlinarith only [Q4 (c z*w z+g z),this]
    have h2:=Q3 h1 (by positivity:0<=2/lam);linarith only [hy,h2]
 have ht:Integrable (λ z=>(lam/8)*(dq j (-h) v z)^2):=hb.const_mul _;have hu:Integrable (λ z=>(2/lam)*(2*Mc^2*(w z)^2+2*U.indicator (λ x=>(g x)^2) z)):=((h8.const_mul _).add (h6.const_mul 2)).const_mul _;have hl:∫ z,|(c z*w z-g z)*dq j (-h) v z| ≤
  ∫ z,((lam/8)*(dq j (-h) v z)^2 +(2/lam)*(2*Mc^2*(w z)^2+2*U.indicator (λ x=>(g x)^2) z)):=
  QA (Qd _ λ _=>QI _) (ht.add hu) (Qd _ hF)
 rw[Qy ht hu,Qa,Qa,Qy (h8.const_mul _) (h6.const_mul 2),
  Qa,Qa,QC he] at hl
 have hA:=KB (μ:=(volume:Measure (Fin d->O)))
  (f:=λ z=>(c z*w z-g z)*dq j (-h) v z)
 have hE:=Q3 hk (by positivity:0<=lam/8);linarith only [hA,hl,hE]
lemma kq {d:ℕ}
 {a:Fin d->Fin d->(Fin d->O)->O}{χ w:(Fin d->O)->O}
 {lam Mda h:O}(j:Fin d) (h5:0 < d) (hlam:0 < lam) (h6:0 ≤ Mda) (hχ_bdd:∀ z,0 ≤ χ z ∧ χ z ≤ 1) (h3:∀ z ∈ tsupport χ,∀ i k,|dq j h (a i k) z| ≤ Mda) (h4:Integrable (λ z=>(χ z)^2*∑ i:Fin d,(dq j h (λ x=>fderiv O w x (xe i)) z)^2)) (h2:∀ i,Integrable (λ z=>(fderiv O w z (xe i))^2)) :
 let dw:Fin d->(Fin d->O)->O:=λ i z=>fderiv O w z (xe i)
 |∫ z,∑ i:Fin d,∑ k:Fin d,dq j h (a i k) z*dw i z*((χ z)^2*dq j h (dw k) z)| ≤ (lam/8)*(∫ z,(χ z)^2*∑ i:Fin d,(dq j h (dw i) z)^2) +(2*(d:O)^2*Mda^2/lam)*∑ i:Fin d,∫ z,(dw i z)^2:=by
 intro dw;have ha:(0:O) < d:=Nat.cast_pos.mpr h5;have hε1:0 < lam/(8*(d:O)):=by positivity
 have h9:∀ z,|∑ i:Fin d,∑ k:Fin d,dq j h (a i k) z*dw i z*((χ z)^2*dq j h (dw k) z)| ≤
  (lam/8)*((χ z)^2*∑ k:Fin d,(dq j h (dw k) z)^2) +(2*(d:O)^2*Mda^2/lam)*∑ i:Fin d,(dw i z)^2:=by
  intro z
  by_cases hz:z ∈ tsupport χ
  · calc |∑ i:Fin d,∑ k:Fin d,dq j h (a i k) z*dw i z*((χ z)^2*dq j h (dw k) z)|
        ≤ ∑ i:Fin d,∑ k:Fin d,|dq j h (a i k) z*dw i z*((χ z)^2*dq j h (dw k) z)|:=(K7 _ _).trans (yq λ i _=>K7 _ _)
      _ ≤ ∑ i:Fin d,∑ k:Fin d,((lam/(8*(d:O)))*(χ z*dq j h (dw k) z)^2 + (Mda*dw i z)^2/(4*(lam/(8*(d:O))))):=by
          refine yq λ i _=>yq λ k _=>?_;have hy:=wP (a:=χ z*dq j h (dw k) z) (b:=Mda*dw i z) hε1;have hχle:χ z<=1:=(hχ_bdd z).2;have hχ0:0 <= χ z:=(hχ_bdd z).1;have h1 : |dq j h (a i k) z*dw i z*((χ z)^2*dq j h (dw k) z)| ≤
           |(χ z*dq j h (dw k) z)*(Mda*dw i z)|:=by
           rw[show dq j h (a i k) z*dw i z*((χ z)^2*dq j h (dw k) z)=(χ z*dq j h (dw k) z)*(χ z*dq j h (a i k) z*dw i z) by ring,Kj (χ z*dq j h (dw k) z),Kj (χ z*dq j h (dw k) z)];refine j6 ?_ (QI _);rw[Kj (χ z*dq j h (a i k) z),Kj (χ z),Kj Mda,Km hχ0,Km h6];exact Q8 (by nlinarith only [hχ0,hχle,h6,h3 z hz i k,QI (dq j h (a i k) z)]) (QI _)
          exact h1.trans hy
      _=(lam/8)*((χ z)^2*∑ k:Fin d,(dq j h (dw k) z)^2) +(2*(d:O)^2*Mda^2/lam)*∑ i:Fin d,(dw i z)^2:=by
       simp_rw[Qz,WZ,KE,KD,WQ,<-Ql,QG];have h7:(d:O)*(lam/(8*(d:O))*∑ x:Fin d,χ z^2*dq j h (dw x) z^2) =
        lam/8*(χ z^2*∑ k:Fin d,dq j h (dw k) z^2):=by
        rw[<-Ql];have:=KX ha;field_simp
       have h8:(d:O)*∑ x:Fin d,Mda^2*dw x z^2/(4*(lam/(8*(d:O)))) =
        2*(d:O)^2*Mda^2/lam*∑ i:Fin d,dw i z^2:=by
        rw[<-XU,<-Ql];have:=KX ha;field_simp;ring
       rw[h7,h8]
  · have h0:χ z=0:=j5 hz
    simp only[h0,Xk Xu,Kn,mul_zero,zero_add,WY,Xo];exact Q5 (by positivity) (QR λ _ _=>Q4 _)
 calc |∫ z,∑ i:Fin d,∑ k:Fin d,dq j h (a i k) z*dw i z*((χ z)^2*dq j h (dw k) z)|
     ≤ ∫ z,|∑ i:Fin d,∑ k:Fin d,dq j h (a i k) z*dw i z*((χ z)^2*dq j h (dw k) z)|:=KB
   _ ≤ ∫ z,((lam/8)*((χ z)^2*∑ k:Fin d,(dq j h (dw k) z)^2) +(2*(d:O)^2*Mda^2/lam)*∑ i:Fin d,(dw i z)^2):=QA (Qd _ λ _=>QI _) ((h4.const_mul _).add ((QO _ λ i _=>h2 i).const_mul _)) (Qd _ h9)
   _=(lam/8)*(∫ z,(χ z)^2*∑ i:Fin d,(dq j h (dw i) z)^2) +(2*(d:O)^2*Mda^2/lam)*∑ i:Fin d,∫ z,(dw i z)^2:=by rw[Qy (h4.const_mul _) ((QO _ λ i _=>h2 i).const_mul _),Qa,Qa,QX _ λ i _=>h2 i]
lemma kk {d:ℕ}
 {a:Fin d->Fin d->(Fin d->O)->O}{χ w:(Fin d->O)->O}
 {U:Set (Fin d->O)}{lam Ma Mdχ h:O}(j:Fin d) (h6:0 < d) (hlam:0 < lam) (hMa:0 ≤ Ma) (hMdχ:0 ≤ Mdχ) (hχ_d_bdd:∀ z k,|fderiv O χ z (xe k)| ≤ Mdχ) (h5:∀ z ∈ U,∀ i k,|a i k z| ≤ Ma) (h4:∀ z ∈ tsupport χ,z ∈ U ∧ z+h • xe j ∈ U ∧ z-h • xe j ∈ U) (h3:Integrable (λ z=>(χ z)^2*∑ i:Fin d,(dq j h (λ x=>fderiv O w x (xe i)) z)^2)) (h2:Integrable (λ z=>(dq j h w z)^2)) (hdq_w_sq_le:∫ z,(dq j h w z)^2 ≤ ∫ z,(fderiv O w z (xe j))^2) :
 let dw:Fin d->(Fin d->O)->O:=λ i z=>fderiv O w z (xe i);let dχ:Fin d->(Fin d->O)->O:=λ k z=>fderiv O χ z (xe k)
 |∫ z,∑ i:Fin d,∑ k:Fin d,a i k (z+h • xe j)*dq j h (dw i) z*(2*χ z*dχ k z*dq j h w z)| ≤ (lam/8)*(∫ z,(χ z)^2*∑ i:Fin d,(dq j h (dw i) z)^2) +(8*(d:O)^3*Ma^2*Mdχ^2/lam)*∫ z,(dw j z)^2:=by
 intro dw dχ;have ha:(0:O) < d:=Nat.cast_pos.mpr h6;have hε1:0 < lam/(8*(d:O)):=by positivity
 have h9:∀ z,|∑ i:Fin d,∑ k:Fin d,a i k (z+h • xe j)*dq j h (dw i) z*(2*χ z*dχ k z*dq j h w z)| ≤
  (lam/8)*((χ z)^2*∑ i:Fin d,(dq j h (dw i) z)^2) +(8*(d:O)^3*Ma^2*Mdχ^2/lam)*(dq j h w z)^2:=by
  intro z
  by_cases hz:z ∈ tsupport χ
  · calc |∑ i:Fin d,∑ k:Fin d,a i k (z+h • xe j)*dq j h (dw i) z*(2*χ z*dχ k z*dq j h w z)|
        ≤ ∑ i:Fin d,∑ k:Fin d,|a i k (z+h • xe j)*dq j h (dw i) z*(2*χ z*dχ k z*dq j h w z)|:=(K7 _ _).trans (yq λ i _=>K7 _ _)
      _ ≤ ∑ i:Fin d,∑ _k:Fin d,((lam/(8*(d:O)))*(χ z*dq j h (dw i) z)^2 + (2*Ma*Mdχ*dq j h w z)^2/(4*(lam/(8*(d:O))))):=by
          refine yq λ i _=>yq λ k _=>?_;have hy:=wP (a:=χ z*dq j h (dw i) z) (b:=2*Ma*Mdχ*dq j h w z) hε1;have h1 : |a i k (z+h • xe j)*dq j h (dw i) z*(2*χ z*dχ k z*dq j h w z)| ≤
           |(χ z*dq j h (dw i) z)*(2*Ma*Mdχ*dq j h w z)|:=by
           rw[show a i k (z+h • xe j)*dq j h (dw i) z*(2*χ z*dχ k z*dq j h w z)=(χ z*dq j h (dw i) z)*(2*a i k (z+h • xe j)*dχ k z*dq j h w z) by ring,Kj (χ z*dq j h (dw i) z),Kj (χ z*dq j h (dw i) z)];refine j6 ?_ (QI _)
           rw[Kj (2*a i k (z+h • xe j)*dχ k z),Kj (2*a i k (z+h • xe j)),Kj (2:O),KN (by norm_num:(0:O) < 2),
            Kj (2*Ma*Mdχ),Km (by positivity:0<=2*Ma*Mdχ)]
           refine j7 ?_ (QI _);exact KJ (Q3 (h5 _ (h4 z hz).2.1 i k) (by norm_num)) (hχ_d_bdd z k) (QI _) (by positivity)
          exact h1.trans hy
      _=(lam/8)*((χ z)^2*∑ i:Fin d,(dq j h (dw i) z)^2) +(8*(d:O)^3*Ma^2*Mdχ^2/lam)*(dq j h w z)^2:=by
       simp_rw[Qz,WZ,KE,KD,WQ,<-Ql,QG];have h8:(d:O)*(lam/(8*(d:O))*(χ z^2*∑ i:Fin d,dq j h (dw i) z^2)) =
        lam/8*(χ z^2*∑ i:Fin d,dq j h (dw i) z^2):=by
        have:=KX ha;field_simp
       have h7:(d:O)*((d:O)*(2^2*Ma^2*Mdχ^2*dq j h w z^2/(4*(lam/(8*(d:O)))))) =
        8*(d:O)^3*Ma^2*Mdχ^2/lam*dq j h w z^2:=by
        have:=KX ha;field_simp;ring
       rw[<-Ql,h8,h7]
  · have h0:χ z=0:=j5 hz
    simp only[h0,Xk Xu,Kn,mul_zero,zero_add,WY,Xo];exact Q5 (by positivity) (Q4 _)
 calc |∫ z,∑ i:Fin d,∑ k:Fin d,a i k (z+h • xe j)*dq j h (dw i) z*(2*χ z*dχ k z*dq j h w z)|
     ≤ ∫ z,|∑ i:Fin d,∑ k:Fin d,a i k (z+h • xe j)*dq j h (dw i) z*(2*χ z*dχ k z*dq j h w z)|:=KB
   _ ≤ ∫ z,((lam/8)*((χ z)^2*∑ i:Fin d,(dq j h (dw i) z)^2) +(8*(d:O)^3*Ma^2*Mdχ^2/lam)*(dq j h w z)^2):=QA (Qd _ λ _=>QI _) ((h3.const_mul _).add (h2.const_mul _)) (Qd _ h9)
   _=(lam/8)*(∫ z,(χ z)^2*∑ i:Fin d,(dq j h (dw i) z)^2) +(8*(d:O)^3*Ma^2*Mdχ^2/lam)*∫ z,(dq j h w z)^2:=by rw[Qy (h3.const_mul _) (h2.const_mul _),Qa,Qa]
   _ ≤ (lam/8)*(∫ z,(χ z)^2*∑ i:Fin d,(dq j h (dw i) z)^2) +(8*(d:O)^3*Ma^2*Mdχ^2/lam)*∫ z,(dw j z)^2:=by
    have hm:=Q3 hdq_w_sq_le (by positivity:0<=8*(d:O)^3*Ma^2*Mdχ^2/lam);linarith only [hm]
lemma kr {d:ℕ}
 {a:Fin d->Fin d->(Fin d->O)->O}{χ w:(Fin d->O)->O}
 {Mda Mdχ h:O}(j:Fin d) (h4:0 ≤ Mda) (hMdχ:0 ≤ Mdχ) (hχ_bdd:∀ z,0 ≤ χ z ∧ χ z ≤ 1) (hχ_d_bdd:∀ z k,|fderiv O χ z (xe k)| ≤ Mdχ) (h3:∀ z ∈ tsupport χ,∀ i k,|dq j h (a i k) z| ≤ Mda) (h0:∀ i,Integrable (λ z=>(fderiv O w z (xe i))^2)) (h2:Integrable (λ z=>(dq j h w z)^2)) (hdq_w_sq_le:∫ z,(dq j h w z)^2 ≤ ∫ z,(fderiv O w z (xe j))^2) :
 let dw:Fin d->(Fin d->O)->O:=λ i z=>fderiv O w z (xe i);let dχ:Fin d->(Fin d->O)->O:=λ k z=>fderiv O χ z (xe k)
 |∫ z,∑ i:Fin d,∑ k:Fin d,dq j h (a i k) z*dw i z*(2*χ z*dχ k z*dq j h w z)| ≤ (d:O)*Mda*Mdχ*(∑ i:Fin d,∫ z,(dw i z)^2) +(d:O)^2*Mda*Mdχ*∫ z,(dw j z)^2:=by
 intro dw dχ;have h5:∀ z,|∑ i:Fin d,∑ k:Fin d,dq j h (a i k) z*dw i z*(2*χ z*dχ k z*dq j h w z)| ≤
  (d:O)*Mda*Mdχ*(∑ i:Fin d,(dw i z)^2) +(d:O)^2*Mda*Mdχ*(dq j h w z)^2:=by
  intro z
  by_cases hz:z ∈ tsupport χ
  · calc |∑ i:Fin d,∑ k:Fin d,dq j h (a i k) z*dw i z*(2*χ z*dχ k z*dq j h w z)|
        ≤ ∑ i:Fin d,∑ k:Fin d,|dq j h (a i k) z*dw i z*(2*χ z*dχ k z*dq j h w z)|:=(K7 _ _).trans (yq λ i _=>K7 _ _)
      _ ≤ ∑ i:Fin d,∑ _k:Fin d,(Mda*Mdχ*(dw i z)^2+Mda*Mdχ*(dq j h w z)^2):=by
          refine yq λ i _=>yq λ k _=>?_;have h1 : |dq j h (a i k) z*dw i z*(2*χ z*dχ k z*dq j h w z)| ≤
           Mda*Mdχ*(2*|dw i z| *|dq j h w z|):=by
           rw[Kj,Kj,Kj,Kj,Kj,KN (by norm_num:(0:O) < 2),Km (hχ_bdd z).1];have hχ1:χ z<=1:=(hχ_bdd z).2;have ha1:=h3 z hz i k;have hd1:=hχ_d_bdd z k
           calc |dq j h (a i k) z| *|dw i z| *(2*χ z*|dχ k z| *|dq j h w z|)
               = (|dq j h (a i k) z| *χ z*|dχ k z|)*(2*|dw i z| *|dq j h w z|):=by ring
             _<=(Mda*1*Mdχ)*(2*|dw i z| *|dq j h w z|):=by
                 refine Q8 ?_ (by positivity);exact KJ (KJ ha1 hχ1 (hχ_bdd z).1 h4) hd1 (QI _) (by positivity)
             _=Mda*Mdχ*(2*|dw i z| *|dq j h w z|):=by ring
          have ham:2*|dw i z| *|dq j h w z| <= (dw i z)^2+(dq j h w z)^2:=by nlinarith only [Q4 (|dw i z| - |dq j h w z|),KF (dw i z),KF (dq j h w z)]
          have hm:=j6 ham (Q5 h4 hMdχ);linarith only [h1,hm]
      _=(d:O)*Mda*Mdχ*(∑ i:Fin d,(dw i z)^2) +(d:O)^2*Mda*Mdχ*(dq j h w z)^2:=by simp_rw[Qz,WZ,KE,KD,WQ,<-Ql];ring
  · simp only[Q0 hz,mul_zero,Kn,WY,Xo]
    exact K2 (Q5 (by positivity) (QR λ _ _=>Q4 _)) (Q5 (by positivity) (Q4 _))
 calc |∫ z,∑ i:Fin d,∑ k:Fin d,dq j h (a i k) z*dw i z*(2*χ z*dχ k z*dq j h w z)|
     ≤ ∫ z,|∑ i:Fin d,∑ k:Fin d,dq j h (a i k) z*dw i z*(2*χ z*dχ k z*dq j h w z)|:=KB
   _ ≤ ∫ z,((d:O)*Mda*Mdχ*(∑ i:Fin d,(dw i z)^2) +(d:O)^2*Mda*Mdχ*(dq j h w z)^2):=QA (Qd _ λ _=>QI _) (((QO _ λ i _=>h0 i).const_mul _).add (h2.const_mul _)) (Qd _ h5)
   _=(d:O)*Mda*Mdχ*(∑ i:Fin d,∫ z,(dw i z)^2) +(d:O)^2*Mda*Mdχ*∫ z,(dq j h w z)^2:=by rw[Qy ((QO _ λ i _=>h0 i).const_mul _) (h2.const_mul _),Qa,Qa,QX _ λ i _=>h0 i]
   _ ≤ (d:O)*Mda*Mdχ*(∑ i:Fin d,∫ z,(dw i z)^2) +(d:O)^2*Mda*Mdχ*∫ z,(dw j z)^2:=by
    have hm:=Q3 hdq_w_sq_le (by positivity:0<=(d:O)^2*Mda*Mdχ);linarith only [hm]
lemma qA {d:ℕ}
 {a:Fin d->Fin d->(Fin d->O)->O}{c χ g w:(Fin d->O)->O}
 {U:Set (Fin d->O)}{lam Ma Mda Mc Mdχ h:O}(j:Fin d) (hlam:0 < lam) (hMa:0 ≤ Ma) (hS:0 ≤ Mda) (hMc:0 ≤ Mc) (hMdχ:0 ≤ Mdχ) (hh:h ≠ 0) (hr:QZ U) (hχ_cs:Q1 χ) (hχ_cd:ContDiff O 2 χ) (hχ_bdd:∀ z,0 ≤ χ z ∧ χ z ≤ 1) (hχ_d_bdd:∀ z k,|fderiv O χ z (xe k)| ≤ Mdχ) (ha_cd:∀ i k,ContDiff O 1 (a i k)) (hw:Continuous c) (hx:Continuous g) (hW:IntegrableOn (λ z=>(g z)^2) U) (hi:ContDiff O 2 w) (hq:Q1 w) (ha_ell:∀ z ∈ U,∀ ξ:Fin d->O,lam*∑ i:Fin d,(ξ i)^2 ≤ ∑ i:Fin d,∑ k:Fin d,a i k z*ξ i*ξ k) (hT:∀ z ∈ U,∀ i k,|a i k z| ≤ Ma) (hI:∀ z ∈ tsupport χ,∀ t ∈ Icc (0:O) 1,∀ i k,
  |fderiv O (a i k) (z+(t*h) • xe j) (xe j)| <= Mda)
 (hU:∀ z ∈ U,|c z| ≤ Mc) (ho:∀ z ∈ tsupport χ,z ∈ U ∧ z+h • xe j ∈ U ∧ z-h • xe j ∈ U) :
 let v:(Fin d->O)->O:=λ z=>(χ z)^2*dq j h w z;let φ:(Fin d->O)->O:=λ z=>-dq j (-h) v z
 let rem:O:=∫ z,((∑ i:Fin d,∑ k:Fin d,a i k z*fderiv O w z (xe i)*fderiv O φ z (xe k)) +
  c z*w z*φ z-g z*φ z)
 (lam/2)*∫ z,(χ z)^2*∑ i:Fin d,(dq j h (λ x=>fderiv O w x (xe i)) z)^2 ≤
  |rem| +(16*(d:O)^2*Mda^2/lam +
   32*(d:O)^3*Ma^2*Mdχ^2/lam +8*(d:O)^2*Mda*Mdχ +
   lam*Mdχ^2 +16/lam*(2*Mc^2+2)) * ((∫ z,(w z)^2)+(∫ z in U,(g z)^2) +∑ i:Fin d,∫ z,(fderiv O w z (xe i))^2):=by
 intro v φ rem;let dw:Fin d->(Fin d->O)->O:=λ i z=>fderiv O w z (xe i);let dχ:Fin d->(Fin d->O)->O:=λ k z=>fderiv O χ z (xe k);let dv:Fin d->(Fin d->O)->O:=λ k z=>fderiv O v z (xe k);have h4:∀ i,Continuous (dw i):=λ i=>(wT hi _);have hdχ_cont:∀ k,Continuous (dχ k):=λ k=>(hχ_cd.continuous_fderiv (by simp)).clm_apply Qk;have h7:ContDiff O 2 (dq j h w):=by unfold dq;exact ((hi.comp (contDiff_id.add Qo)).sub hi).div_const h
 have hp:ContDiff O 2 v:=(hχ_cd.pow 2).mul h7;have u3:Q1 v:=Z2 hχ_cs.isCompact λ z hz=>by by_contra hnot;exact hz (by simp[v,Q0 hnot])
 have h6:∀ k,Continuous (dv k):=λ k=>(wT hp _);have h8:∀ k,Q1 (dv k):=λ k=>qm k u3;have hV:∀ z k,dv k z =
  (χ z)^2*dq j h (dw k) z+2*χ z*dχ k z*dq j h w z:=λ z k=>by
  have h1:=((hχ_cd.differentiable (by simp) z).hasFDerivAt.pow 2).mul
   (xc h7 z)
  have ua:v=(λ x=>(χ x)^2)*dq j h w:=rfl;change fderiv O v z (xe k)=_;rw[ua,h1.fderiv];simp only[ContinuousLinearMap.add_apply,X1,smul_eq_mul];rw[w3 j k h (hi.of_le (by norm_num)) z];dsimp[dw,dχ];ring
 have hdφ_eq:∀ z k,fderiv O φ z (xe k)=-dq j (-h) (dv k) z:=λ z k=>by
  have ue:Kv φ (-(fderiv O (dq j (-h) v) z)) z:=by
   have h1:ContDiff O 1 (dq j (-h) v):=by unfold dq;exact (((hp.comp (contDiff_id.add Qo)).sub hp).div_const _).of_le (by norm_num)
   exact (xc h1 z).neg
  rw[ue.fderiv,ContinuousLinearMap.neg_apply,w3 j k (-h) (hp.of_le (by norm_num)) z]
 have hφ_cs:Q1 φ:=
  Z2 ((hχ_cs.isCompact.image (continuous_id.add (y9:Continuous λ _:Fin d->O=>h • xe j))).union hχ_cs.isCompact) λ z hz=>by
    by_contra hnot;apply hz
    have h1:z ∉ tsupport χ:=λ hm=>hnot (Or.inr hm);have h2:z-h • xe j ∉ tsupport χ:=λ hm => hnot (Or.inl ⟨z-h • xe j,hm,by simp⟩);change -dq j (-h) v z=0;rw[wA,dq];simp[v,Q0 h1,Q0 h2]
 have hφ_cont:Continuous φ:=by
  unfold φ dq;exact (((hp.continuous.comp (continuous_id.add y9)).sub hp.continuous).div_const _).neg
 have hcs_χ:∀ f:(Fin d->O)->O,(∀ z,z ∉ tsupport χ -> f z=0)->Q1 f:=λ f hf=>Z2 hχ_cs.isCompact λ z hz=>by by_contra hnot;exact hz (hf z hnot)
 have hj:∀ i k,Continuous (dq j h (a i k)):=λ i k=>by unfold dq;exact (((ha_cd i k).continuous.comp (continuous_id.add Qk)).sub (ha_cd i k).continuous).div_const _
 have h0:∀ i,Continuous (dq j h (dw i)):=λ i=>by unfold dq;exact (((h4 i).comp (continuous_id.add Qk)).sub (h4 i)).div_const _
 let G:O:=∫ z,(χ z)^2*∑ i:Fin d,(dq j h (dw i) z)^2;let E:O:=(∫ z,(w z)^2)+(∫ z in U,(g z)^2)+∑ i:Fin d,∫ z,(dw i z)^2;have hH:∀ i,Integrable (λ z=>(χ z)^2*(dq j h (dw i) z)^2):=λ i => ((hχ_cd.continuous.pow 2).mul ((h0 i).pow 2)).integrable_of_hasCompactSupport (hcs_χ _ λ z hz=>by simp[Q0 hz])
 have hD:Integrable (λ z=>(χ z)^2*∑ i:Fin d,(dq j h (dw i) z)^2):=by simp_rw[Ql];exact QO _ λ i _=>hH i
 have hG_nn:0<=G:=Qi λ z=>Q5 (Q4 _) (yr λ _ _=>Q4 _);have hl:∀ i,Integrable (λ z=>(dw i z)^2):=λ i => ((h4 i).pow 2).integrable_of_hasCompactSupport (Z2 (qm i hq).isCompact λ z hz=>by by_contra hnot;exact hz (by simp[dw,Q0 hnot]))
 have hw_sq_int:Integrable (λ z=>(w z)^2):=x2 hi.continuous hq;have hg:∫ z,(dq j h w z)^2 <= ∫ z,(dw j z)^2:=ww j hh (hi.of_le (by norm_num)) hq
 have hb:Integrable (λ z=>(dq j h w z)^2):=
  (h7.continuous.pow 2).integrable_of_hasCompactSupport (Z2 ((hq.isCompact.image (continuous_id.sub (y9:Continuous λ _:Fin d->O=>h • xe j))).union hq.isCompact) λ z hz=>by
     by_contra hnot;apply hz
     have h1:z ∉ tsupport w:=λ hm=>hnot (Or.inr hm);have h2:z+h • xe j ∉ tsupport w:=λ hm => hnot (Or.inl ⟨z+h • xe j,hm,by simp⟩)
     simp[dq,Q0 h1,Q0 h2])
 have h9:∫ z,(dw j z)^2<=E:=by
  have h1:∫ z,(dw j z)^2 ≤ ∑ i:Fin d,∫ z,(dw i z)^2:=Zf (f:=λ i=>∫ z,(dw i z)^2) (λ _ _=>Qi λ _=>Q4 _) (Qh j);have h2:0 <= ∫ z,(w z)^2:=Qi λ _=>Q4 _;have h3:0 <= ∫ z in U,(g z)^2:=Y5 hr λ _ _=>Q4 _;dsimp[E];linarith
 let hu:O:=∫ z,∑ i:Fin d,∑ k:Fin d,a i k (z+h • xe j)*(χ z*dq j h (dw i) z)*(χ z*dq j h (dw k) z);let I1:O:=∫ z,∑ i:Fin d,∑ k:Fin d,dq j h (a i k) z*dw i z*((χ z)^2*dq j h (dw k) z);let I2:O:=∫ z,∑ i:Fin d,∑ k:Fin d,a i k (z+h • xe j)*dq j h (dw i) z*(2*χ z*dχ k z*dq j h w z);let I3:O:=∫ z,∑ i:Fin d,∑ k:Fin d,dq j h (a i k) z*dw i z*(2*χ z*dχ k z*dq j h w z);let I4:O:=∫ z,(c z*w z-g z)*dq j (-h) v z;have hv:∀ i k:Fin d,∫ z,a i k z*dw i z*fderiv O φ z (xe k) =
   ∫ z,dq j h (λ x=>a i k x*dw i x) z*dv k z:=λ i k=>by
  have hZ:(λ z=>a i k z*dw i z*fderiv O φ z (xe k)) =
   λ z=>-((a i k z*dw i z)*dq j (-h) (dv k) z):=by
   funext z;rw[hdφ_eq z k];ring
  rw[hZ,Xf];have hn:Continuous (λ z=>a i k z*dw i z):=(ha_cd i k).continuous.mul (h4 i);rw[xs j h (qV (hn.comp (continuous_id.add Qk)) (h6 k) (h8 k)) (qV hn (h6 k) (h8 k)),neg_neg]
 have hF:hu=rem+I4-I1-I2-I3:=by
  have hA:Integrable (λ z=>∑ i:Fin d,∑ k:Fin d,a i k (z+h • xe j)*(χ z*dq j h (dw i) z)*(χ z*dq j h (dw k) z)):=
   (K9 _ λ i _=>K9 _ λ k _ => (((ha_cd i k).continuous.comp (continuous_id.add Qk)).mul (hχ_cd.continuous.mul (h0 i))).mul (hχ_cd.continuous.mul (h0 k))).integrable_of_hasCompactSupport (hcs_χ _ λ z hz=>by simp[Q0 hz])
  have ug:Integrable (λ z=>∑ i:Fin d,∑ k:Fin d,dq j h (a i k) z*dw i z*((χ z)^2*dq j h (dw k) z)):=
   (K9 _ λ i _=>K9 _ λ k _ => ((hj i k).mul (h4 i)).mul ((hχ_cd.continuous.pow 2).mul (h0 k))).integrable_of_hasCompactSupport (hcs_χ _ λ z hz=>by simp[Q0 hz])
  have uh:Integrable (λ z=>∑ i:Fin d,∑ k:Fin d,a i k (z+h • xe j)*dq j h (dw i) z*(2*χ z*dχ k z*dq j h w z)):=
   (K9 _ λ i _=>K9 _ λ k _ => (((ha_cd i k).continuous.comp (continuous_id.add Qk)).mul (h0 i)).mul (((continuous_const.mul hχ_cd.continuous).mul (hdχ_cont k)).mul h7.continuous)).integrable_of_hasCompactSupport (hcs_χ _ λ z hz=>by simp[Q0 hz])
  have hi3:Integrable (λ z=>∑ i:Fin d,∑ k:Fin d,dq j h (a i k) z*dw i z*(2*χ z*dχ k z*dq j h w z)):=
   (K9 _ λ i _=>K9 _ λ k _ => ((hj i k).mul (h4 i)).mul (((continuous_const.mul hχ_cd.continuous).mul (hdχ_cont k)).mul h7.continuous)).integrable_of_hasCompactSupport (hcs_χ _ λ z hz=>by simp[Q0 hz])
  have hi4:Integrable (λ z=>(c z*w z-g z)*dq j (-h) v z):=
   qV ((hw.mul hi.continuous).sub hx) (by
     have u9:dq j (-h) v=λ z=>-φ z:=by funext z;dsimp[φ];ring
     rw[u9];exact hφ_cont.neg)
    (by
     have u9:dq j (-h) v=λ z=>-φ z:=by funext z;dsimp[φ];ring
     rw[u9];exact hφ_cs.neg)
  have hrem_split:rem=(∫ z,∑ i:Fin d,∑ k:Fin d,a i k z*dw i z*fderiv O φ z (xe k))-I4:=by
   have hiA:Integrable (λ z=>∑ i:Fin d,∑ k:Fin d,a i k z*dw i z*fderiv O φ z (xe k)):=
    QO _ λ i _=>QO _ λ k _ =>
     qV ((ha_cd i k).continuous.mul (h4 i)) (by
       have:(λ z=>fderiv O φ z (xe k))=λ z=>-dq j (-h) (dv k) z:=funext λ z=>hdφ_eq z k
       rw[this];unfold dq
       exact ((((h6 k).comp (continuous_id.add y9)).sub (h6 k)).div_const _).neg)
      (Z2 ((h8 k).isCompact.image (continuous_id.add (y9:Continuous λ _:Fin d->O=>h • xe j)) |>.union (h8 k).isCompact) λ z hz=>by
        by_contra hnot;apply hz;change fderiv O φ z (xe k)=0;rw[hdφ_eq z k,wA,dq]
        have h1:z ∉ tsupport (dv k):=λ hm=>hnot (Or.inr hm);have h2:z-h • xe j ∉ tsupport (dv k):=λ hm => hnot (Or.inl ⟨z-h • xe j,hm,by simp⟩)
        simp[Q0 h1,Q0 h2])
   have hZ:(λ z=>(∑ i:Fin d,∑ k:Fin d,a i k z*dw i z*fderiv O φ z (xe k)) +c z*w z*φ z-g z*φ z) =
    λ z=>(∑ i:Fin d,∑ k:Fin d,a i k z*dw i z*fderiv O φ z (xe k)) - (c z*w z-g z)*dq j (-h) v z:=by funext z;dsimp[φ];ring
   dsimp only[rem];rw[hZ,integral_sub hiA hi4]
  have hsum_ibp:∫ z,∑ i:Fin d,∑ k:Fin d,a i k z*dw i z*fderiv O φ z (xe k) =
   hu+I1+I2+I3:=by
   have ub:∫ z,∑ i:Fin d,∑ k:Fin d,a i k z*dw i z*fderiv O φ z (xe k) =
    ∫ z,∑ i:Fin d,∑ k:Fin d,dq j h (λ x=>a i k x*dw i x) z*dv k z:=by
    have ui:∀ i k,Integrable (λ z=>a i k z*dw i z*fderiv O φ z (xe k)):=λ i k =>
     qV ((ha_cd i k).continuous.mul (h4 i)) (by
       have:(λ z=>fderiv O φ z (xe k))=λ z=>-dq j (-h) (dv k) z:=funext λ z=>hdφ_eq z k
       rw[this];unfold dq
       exact ((((h6 k).comp (continuous_id.add y9)).sub (h6 k)).div_const _).neg)
      (Z2 ((h8 k).isCompact.image (continuous_id.add (y9:Continuous λ _:Fin d->O=>h • xe j)) |>.union (h8 k).isCompact) λ z hz=>by
        by_contra hnot;apply hz;change fderiv O φ z (xe k)=0;rw[hdφ_eq z k,wA,dq]
        have h1:z ∉ tsupport (dv k):=λ hm=>hnot (Or.inr hm);have h2:z-h • xe j ∉ tsupport (dv k):=λ hm => hnot (Or.inl ⟨z-h • xe j,hm,by simp⟩)
        simp[Q0 h1,Q0 h2])
    have uj:∀ i k,Integrable (λ z=>dq j h (λ x=>a i k x*dw i x) z*dv k z):=λ i k => qV (by unfold dq;exact ((((ha_cd i k).continuous.mul (h4 i)).comp (continuous_id.add Qk)).sub ((ha_cd i k).continuous.mul (h4 i))).div_const _) (h6 k) (h8 k);rw[QX _ λ i _=>QO _ λ k _=>ui i k,QX _ λ i _=>QO _ λ k _=>uj i k];refine yp rfl λ i _=>?_;rw[QX _ λ k _=>ui i k,QX _ λ k _=>uj i k];exact yp rfl λ k _=>hv i k
   rw[ub];have hY:∀ z,∑ i:Fin d,∑ k:Fin d,dq j h (λ x=>a i k x*dw i x) z*dv k z =
    (∑ i:Fin d,∑ k:Fin d,a i k (z+h • xe j)*(χ z*dq j h (dw i) z)*(χ z*dq j h (dw k) z)) +(∑ i:Fin d,∑ k:Fin d,dq j h (a i k) z*dw i z*((χ z)^2*dq j h (dw k) z)) + (∑ i:Fin d,∑ k:Fin d,a i k (z+h • xe j)*dq j h (dw i) z*(2*χ z*dχ k z*dq j h w z)) +(∑ i:Fin d,∑ k:Fin d,dq j h (a i k) z*dw i z*(2*χ z*dχ k z*dq j h w z)):=by
    intro z;simp_rw[<-Qz];exact Qf rfl λ i _=>Qf rfl λ k _=>by rw[xq,hV z k];dsimp[dw,dχ];ring
   simp_rw[hY];have uf:Integrable (λ z => (∑ i:Fin d,∑ k:Fin d,a i k (z+h • xe j)*(χ z*dq j h (dw i) z)*(χ z*dq j h (dw k) z)) +(∑ i:Fin d,∑ k:Fin d,dq j h (a i k) z*dw i z*((χ z)^2*dq j h (dw k) z))):=hA.add ug;have u4:Integrable (λ z => ((∑ i:Fin d,∑ k:Fin d,a i k (z+h • xe j)*(χ z*dq j h (dw i) z)*(χ z*dq j h (dw k) z)) +(∑ i:Fin d,∑ k:Fin d,dq j h (a i k) z*dw i z*((χ z)^2*dq j h (dw k) z))) + (∑ i:Fin d,∑ k:Fin d,a i k (z+h • xe j)*dq j h (dw i) z*(2*χ z*dχ k z*dq j h w z))):=uf.add uh;rw[Qy u4 hi3,Qy uf uh,Qy hA ug]
  linarith
 have u1:lam*G<=hu:=by
  rw[show lam*G=∫ z,lam*((χ z)^2*∑ i:Fin d,(dq j h (dw i) z)^2) from (Qa lam _).symm];refine QA (Qd _ λ z => Q5 hlam.le (Q5 (Q4 _) (yr λ _ _=>Q4 _))) ?_ ?_
  · exact (K9 _ λ i _=>K9 _ λ k _ => (((ha_cd i k).continuous.comp (continuous_id.add Qk)).mul (hχ_cd.continuous.mul (h0 i))).mul (hχ_cd.continuous.mul (h0 k))).integrable_of_hasCompactSupport (hcs_χ _ λ z hz=>by simp[Q0 hz])
  · refine Qd _ λ z=>?_
    by_cases hz:z ∈ tsupport χ
    · have he:=ha_ell (z+h • xe j) (ho z hz).2.1 (λ i=>χ z*dq j h (dw i) z)
      have hsq:∑ i:Fin d,(χ z*dq j h (dw i) z)^2=(χ z)^2*∑ i:Fin d,(dq j h (dw i) z)^2:=by rw[Ql];exact Qf rfl λ i _=>by ring
      rwa[hsq] at he
    · simp[Q0 hz]
 have u2:d=0 ∨ 0 < d:=Nat.eq_zero_or_pos d;rcases u2 with rfl|hd_pos
 · exact XZ j
 have hk:∀ z ∈ tsupport χ,∀ i k,|dq j h (a i k) z| ≤ Mda:=λ z hz i k => qw j hh (ha_cd i k) z (λ t ht=>hI z hz t ht i k);have hO : |I1| ≤ (lam/8)*G+(2*(d:O)^2*Mda^2/lam)*∑ i:Fin d,∫ z,(dw i z)^2:=kq j hd_pos hlam hS hχ_bdd hk hD hl;have hP : |I2| <= (lam/8)*G+(8*(d:O)^3*Ma^2*Mdχ^2/lam)*∫ z,(dw j z)^2:=kk j hd_pos hlam hMa hMdχ hχ_d_bdd hT ho hD hb hg;have hQ : |I3| ≤ (d:O)*Mda*Mdχ*(∑ i:Fin d,∫ z,(dw i z)^2) +(d:O)^2*Mda*Mdχ*∫ z,(dw j z)^2:=kr j hS hMdχ hχ_bdd hχ_d_bdd hk hl hb hg
 have hR : |I4| <= (lam/4)*G+lam*Mdχ^2*(∫ z,(dw j z)^2) +(2/lam)*(2*Mc^2*(∫ z,(w z)^2)+2*(∫ z in U,(g z)^2)):=
  ks j hlam hMc hMdχ hh hr hχ_cs hχ_cd hχ_bdd hχ_d_bdd
   hw hx hW hi hq hU ho
 have ha:0 ≤ ∑ i:Fin d,∫ z,(dw i z)^2:=yr λ _ _=>Qi λ _=>Q4 _;have hB:0 <= ∫ z,(w z)^2:=Qi λ _=>Q4 _;have hy:0 <= ∫ z in U,(g z)^2:=Y5 hr λ _ _=>Q4 _;have hd_ge1:(1:O)<=d:=by exact_mod_cast hd_pos
 have hE:(d:O)<=(d:O)^2:=by nlinarith
 have u5 : |I1| <= (lam/8)*G+(2*(d:O)^2*Mda^2/lam)*E:=by
  have hs:∑ i:Fin d,∫ z,(dw i z)^2 ≤ E:=by dsimp[E];linarith only [hB,hy]
  have hm:=Q3 hs (by positivity:0<=2*(d:O)^2*Mda^2/lam);linarith only [hO,hm]
 have u6 : |I2| <= (lam/8)*G+(8*(d:O)^3*Ma^2*Mdχ^2/lam)*E:=by
  have hm:=Q3 h9 (by positivity:0<=8*(d:O)^3*Ma^2*Mdχ^2/lam);linarith only [hP,hm]
 have u7 : |I3| <= (2*(d:O)^2*Mda*Mdχ)*E:=by
  have hs:∑ i:Fin d,∫ z,(dw i z)^2 ≤ E:=by dsimp[E];linarith only [hB,hy]
  have uc:=Q3 hs (by positivity:0<=(d:O)*Mda*Mdχ);have ud:=Q3 h9 (by positivity:0<=(d:O)^2*Mda*Mdχ);have hN:0<=E:=by dsimp[E];linarith only [hB,hy,ha]
  have hc:=j7 (j7 hE (Q5 hS hMdχ)) hN;linarith only [hQ,uc,ud,hc]
 have u8 : |I4| <= (lam/4)*G+(lam*Mdχ^2+2/lam*(2*Mc^2+2))*E:=by
  have uc:=Q3 h9 (by positivity:0<=lam*Mdχ^2);have ud:=Q3 (show ∫ z,(w z)^2<=E by dsimp[E];linarith only [hy,ha])
   (by positivity:0<=2/lam*(2*Mc^2))
  have hm3:=Q3 (show ∫ z in U,(g z)^2<=E by dsimp[E];linarith only [hB,ha])
   (by positivity:0<=2/lam*2)
  linarith only [hR,uc,ud,hm3]
 have hG:rem <= |rem|:=Wt _;have hJ : -I1 <= |I1|:=ZV _;have hK : -I2 <= |I2|:=ZV _;have hL : -I3 <= |I3|:=ZV _;have hM:I4 <= |I4|:=Wt _;have u0:0<=E:=by dsimp[E];linarith
 have hC :
  2*(d:O)^2*Mda^2/lam +8*(d:O)^3*Ma^2*Mdχ^2/lam +
  2*(d:O)^2*Mda*Mdχ +lam*Mdχ^2 +
  2/lam*(2*Mc^2+2) ≤
  16*(d:O)^2*Mda^2/lam +32*(d:O)^3*Ma^2*Mdχ^2/lam +
  8*(d:O)^2*Mda*Mdχ +lam*Mdχ^2 +
  16/lam*(2*Mc^2+2):=by
  have h1:2*(d:O)^2*Mda^2/lam<=16*(d:O)^2*Mda^2/lam:=K4 (by nlinarith only [Q4 ((d:O)*Mda)]) hlam.le
  have h2:8*(d:O)^3*Ma^2*Mdχ^2/lam<=32*(d:O)^3*Ma^2*Mdχ^2/lam:=
   K4 (by
    have:0<=(d:O)^3*Ma^2*Mdχ^2:=by positivity
    linarith only [this]) hlam.le
  have h3:2*(d:O)^2*Mda*Mdχ <= 8*(d:O)^2*Mda*Mdχ:=by
   have:0<=(d:O)^2*Mda*Mdχ:=by positivity
   linarith only [this]
  have h5:2/lam*(2*Mc^2+2)<=16/lam*(2*Mc^2+2):=Q8 (K4 (by norm_num) hlam.le) (by positivity);linarith only [h1,h2,h3,h5]
 have hX:=j7 hC u0;linarith only [u1,hF,hG,hJ,hK,hL,hM,u5,u6,u7,u8,hX]
end TorusElliptic
namespace TorusBridge
open TorusSobolev TorusElliptic
noncomputable section
lemma wS {d:ℕ}{w:xH d->O}(j:Fin d) {δ h:O}(hδ:0 < δ) (hh:h ≠ 0) (hh_lt:|h| < δ) (h6:Continuous w) (h3:∀ z:xH d,(∃ k:Fin d,z k ≤ δ ∨ 1 - δ ≤ z k)->w z=0) (n:xL d):xm (dq j h w) n=((jk ((2*Zp*h*(n j:O):O)*Zi)-1)/(h:X)) * xm w n:=by
 have h7:∫ z in x4 d,(w (z+h • xe j):X)*wU (-n) z =
  jk ((2*Zp*h*(n j:O):O)*Zi) * ∫ z in x4 d,(w z:X)*wU (-n) z:=by
  have hb:=Kb
   (μ:=(volume:Measure (xH d))) (f:=λ z:xH d=>(w z:X)*wU (-n) (z-h • xe j)) (h • xe j)
  have h5:∀ (f:xH d->X),(∀ z:xH d,(∃ k:Fin d,z k ≤ 0 ∨ 1 ≤ z k)->f z=0) →
   ∫ z in x4 d,f z=∫ z,f z:=λ f hf=>by
   rw[<-QC (K1 λ _=>QM)];refine Qb (Qd _ λ z=>?_)
   by_cases hz:z ∈ x4 d
   · simp[hz]
   · simp only[Set.indicator_of_notMem hz]
     have hd:∃ k:Fin d,z k ≤ 0 ∨ 1 < z k:=by
      by_contra hall;push Not at hall
      exact hz (λ k _=>⟨hall k |>.1,hall k |>.2⟩)
     obtain ⟨k,hk⟩:=hd;exact (hf z ⟨k,hk.imp id le_of_lt⟩).symm
  have h1:∫ z in x4 d,(w (z+h • xe j):X)*wU (-n) z =
   ∫ z,(w (z+h • xe j):X)*wU (-n) z:=h5 _ λ z ⟨k,hk⟩=>by
   by_cases h9:k=j
   · subst h9
     exact by
      have:(w (z+h • xe k):X)=0:=by
       congr 1;apply h3;refine ⟨k,?_⟩;have h8:(z+h • xe k) k=z k+h:=by simp[xe]
       rw[h8];rcases hk with hle|hge
       · left;linarith [abs_lt.mp hh_lt]
       · right;linarith [abs_lt.mp hh_lt]
      simp[this]
   · have:(w (z+h • xe j):X)=0:=by
      congr 1;apply h3;refine ⟨k,?_⟩;have h8:(z+h • xe j) k=z k:=by simp[xe,Pi.single_eq_of_ne h9]
      rw[h8];exact hk.imp (λ h=>by linarith) (λ h=>by linarith)
     simp[this]
  have h2:∫ z in x4 d,(w z:X)*wU (-n) z =
   ∫ z,(w z:X)*wU (-n) z:=h5 _ λ z ⟨k,hk⟩=>by
   have:(w z:X)=0:=by congr 1;apply h3;exact ⟨k,hk.imp (λ h=>by linarith) (λ h=>by linarith)⟩
   simp[this]
  rw[h1,h2];have hc:(λ z:xH d=>(w (z+h • xe j):X)*wU (-n) z) =
   λ z=>(w (z+h • xe j):X)*wU (-n) ((z+h • xe j)-h • xe j):=by
   funext z;simp
  rw[hc,hb];have h4:∀ z:xH d,wU (-n) (z-h • xe j) =
    jk ((2*Zp*h*(n j:O):O)*Zi)*wU (-n) z:=λ z=>by
   unfold wU;rw[<-Yx];congr 1;have hg:∑ k:Fin d,((-n) k:X)*((z-h • xe j) k:X) =
    (∑ k:Fin d,((-n) k:X)*(z k:X))+(n j:X)*(h:X):=by
    have hpt:∀ k:Fin d,((-n) k:X)*((z-h • xe j) k:X) =
     ((-n) k:X)*(z k:X)+if k=j then (n j:X)*(h:X) else 0:=λ k=>by
     by_cases h9:k=j
     · subst h9;simp only[xe,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.single_eq_same,Pi.neg_apply,Int.cast_neg,mul_one,ite_true];push_cast;ring
     · simp only[xe,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.single_eq_of_ne h9,mul_zero,sub_zero,if_neg h9,add_zero]
    simp_rw[hpt,Qz,Finset.sum_ite_eq',Qh,ite_true]
   rw[hg];push_cast;ring
  simp_rw[h4];rw[<-Qa];exact Qb (Qd _ λ z=>by ring)
 unfold xm xl dq;have he:(λ z:xH d=>(((w (z+h • xe j)-w z)/h:O):X)*wU (-n) z) =
  λ z=>(h:X)⁻¹*((w (z+h • xe j):X)*wU (-n) z - (w z:X)*wU (-n) z):=by
  funext z;push_cast;ring
 rw[he,Qa];have ha:IsCompact (closure (x4 d)):=by exact xg
 have h0:Continuous (wU (-n)):=by unfold wU;fun_prop
 have hi1:IntegrableOn (λ z=>(w (z+h • xe j):X)*wU (-n) z) (x4 d):=((((Ze.comp (h6.comp (continuous_id.add y9))).mul h0).continuousOn.integrableOn_compact ha).mono_set Qw);have hi2:IntegrableOn (λ z=>(w z:X)*wU (-n) z) (x4 d):=((((Ze.comp h6).mul h0).continuousOn.integrableOn_compact ha).mono_set Qw);rw[integral_sub hi1 hi2,h7];have hhC:(h:X) ≠ 0:=by exact_mod_cast hh
 field_simp [hhC]
lemma kp {d:ℕ}{w:xH d->O}(j:Fin d) {δ h:O}(hδ:0 < δ) (hh:h ≠ 0) (hh_lt:|h| < δ) (h0:Continuous w) (h1:∀ z:xH d,(∃ k:Fin d,z k ≤ δ ∨ 1 - δ ≤ z k)->w z=0):∑' n:xL d,‖(jk ((2*Zp*h*(n j:O):O)*Zi)-1)/(h:X)‖^2 * ‖xm w n‖^2 = ∫ z,(dq j h w z)^2:=by
 have h2:Continuous (λ z=>(dq j h w z:X)):=Ze.comp (by unfold dq;exact ((h0.comp (continuous_id.add Qk)).sub h0).div_const _);have hp:=(kO h2).2;have h5:∑' n:xL d,‖xm (dq j h w) n‖^2 =
  ∑' n:xL d,‖(jk ((2*Zp*h*(n j:O):O)*Zi)-1)/(h:X)‖^2 *
    ‖xm w n‖^2:=by
  refine QV λ n=>?_;rw[wS j hδ hh hh_lt h0 h1 n,Qp,QG]
 rw[<-h5,hp];have h3:∀ z:xH d,‖(dq j h w z:X)‖^2=(dq j h w z)^2:=λ z=>by rw[Qg,QJ,KF]
 simp_rw[h3];rw[<-QC (K1 λ _=>QM)];refine Qb (Qd _ λ z=>?_)
 by_cases hz:z ∈ x4 d
 · simp[hz]
 · simp only[Set.indicator_of_notMem hz]
   have h6:∃ k:Fin d,z k ≤ 0 ∨ 1 < z k:=by
    by_contra hall;push Not at hall
    exact hz (λ k _=>⟨(hall k).1,(hall k).2⟩)
   obtain ⟨k,hk⟩:=h6;have h0a:w z=0:=h1 z ⟨k,hk.imp (λ h=>by linarith) (λ h=>by linarith)⟩
   have h0b:w (z+h • xe j)=0:=h1 _ ⟨k,by
    by_cases h7:k=j
    · subst h7
      have h4:(z+h • xe k) k=z k+h:=by simp[xe]
      rw[h4];rcases hk with hle|hgt
      · left;linarith [abs_lt.mp hh_lt]
      · right;linarith [abs_lt.mp hh_lt]
    · have h4:(z+h • xe j) k=z k:=by simp[xe,Pi.single_eq_of_ne h7]
      rw[h4];exact hk.imp (λ h=>by linarith) (λ h=>by linarith)⟩
   simp[dq,h0a,h0b]
lemma qb {d:ℕ}(j:Fin d) {u:xL d->X}{δ M:O}(hδ:0 < δ) (hM:0 ≤ M) (hbd:∀ h ∈ Ioo (0:O) δ,Summable (λ n:xL d => ‖(jk ((2*Zp*h*(n j:O):O)*Zi)-1)/(h:X)‖^2 * ‖u n‖^2) ∧ ∑' n:xL d,‖(jk ((2*Zp*h*(n j:O):O)*Zi)-1)/(h:X)‖^2 * ‖u n‖^2 ≤ M^2):Summable (λ n:xL d=>(2*Zp*(n j:O))^2*‖u n‖^2) ∧ ∑' n:xL d,(2*Zp*(n j:O))^2*‖u n‖^2 ≤ M^2:=by
 have h0:∀ n:xL d,Tendsto (λ h:O =>
   ‖(jk ((2*Zp*h*(n j:O):O)*Zi)-1)/(h:X)‖^2*‖u n‖^2) (𝓝[>] 0) (𝓝 ((2*Zp*(n j:O))^2*‖u n‖^2)):=by
  intro n;have hd:HasDerivAt (λ h:O=>jk ((2*Zp*h*(n j:O):O)*Zi))
   ((2*Zp*(n j:O):O)*Zi) 0:=by
   have h1:HasDerivAt (λ h:O=>((2*Real.pi*(n j:O))*h:O)) (2*Real.pi*(n j:O)) 0:=by simpa using (XC (0:O)).const_mul (2*Real.pi*(n j:O))
   have h2:HasDerivAt (λ h:O=>(((2*Zp*(n j:O))*h:O):X)*Zi)
    (((2*Zp*(n j:O):O):X)*Zi) 0:=by
    simpa[W3,QW] using ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 h1).mul_const Complex.I)
   have h3:=h2.cexp;convert h3 using 1
   · funext h;congr 1;push_cast;ring
   · simp
  have ha:=hd.tendsto_slope_zero_right
  have h8:(λ h:O=>h⁻¹ • (jk ((2*Zp*(0+h)*(n j:O):O)*Zi) -
   jk ((2*Zp*(0:O)*(n j:O):O)*Zi))) =
   λ h:O=>(jk ((2*Zp*h*(n j:O):O)*Zi)-1)/(h:X):=by
   funext h;simp[W2,div_eq_inv_mul]
  rw[h8] at ha;have h6:=ha.norm.pow 2 |>.mul_const (‖u n‖^2);have h9:‖((2*Real.pi*(n j:O):O):X)*Complex.I‖^2=(2*Real.pi*(n j:O))^2:=by rw[Qp,KQ,mul_one,Qg,QJ,KF]
  rwa[h9] at h6
 have h4:∀ F:Finset (xL d),∑ n ∈ F,(2*Zp*(n j:O))^2*‖u n‖^2 ≤ M^2:=λ F=>by
  have h5:Tendsto (λ h:O=>∑ n ∈ F,‖(jk ((2*Zp*h*(n j:O):O)*Zi)-1)/(h:X)‖^2*‖u n‖^2)
   (𝓝[>] 0) (𝓝 (∑ n ∈ F,(2*Zp*(n j:O))^2*‖u n‖^2)):=
   QK F λ n _=>h0 n
  have hev:∀ᶠ h:O in 𝓝[>] 0,∑ n ∈ F,‖(jk ((2*Zp*h*(n j:O):O)*Zi)-1)/(h:X)‖^2*‖u n‖^2 ≤ M^2:=by
   filter_upwards [Ioo_mem_nhdsGT hδ] with h hh
   have ⟨hs,hle⟩:=hbd h hh;exact (hs.sum_le_tsum F λ _ _=>Q5 (Q4 _) (Q4 _)).trans hle
  exact X2 h5 hev
 have h7:Summable (λ n:xL d=>(2*Zp*(n j:O))^2*‖u n‖^2):=Ke (λ _=>Q5 (Q4 _) (Q4 _)) h4;exact ⟨h7,h7.tsum_le_of_sum_le h4⟩
lemma wC {d:ℕ}{b u:xL d->X}{B:O}(hb:Summable (λ m:xL d=>‖b m‖)) (hu:Summable (λ m:xL d=>‖u m‖^2)) (hB:B=∑' m:xL d,‖b m‖) (n:xL d):Summable (λ m:xL d=>‖b (n-m)‖*‖u m‖) ∧ (∑' m:xL d,‖b (n-m)‖*‖u m‖)^2 ≤ B*∑' m:xL d,‖b (n-m)‖*‖u m‖^2:=by
 have h3:0<=B:=by rw[hB];exact K8 λ _=>Q7 _
 have h1:Summable (λ m:xL d=>‖b (n-m)‖*‖u m‖^2):=
  (hu.mul_left B).of_nonneg_of_le (λ _=>Q5 (Q7 _) (Q4 _))
   λ m=>Q8 (by rw[hB];exact hb.le_tsum (n-m) λ _ _=>Q7 _) (Q4 _)
 have h2:Summable (λ m:xL d=>‖b (n-m)‖):=(Y4 n).summable_iff.mpr hb;have h4:∑' m:xL d,‖b (n-m)‖=B:=by rw[hB];exact (Y4 n).tsum_eq (λ k=>‖b k‖)
 let S:O:=B*∑' m:xL d,‖b (n-m)‖*‖u m‖^2;have h5:0<=S:=Q5 h3 (K8 λ _=>Q5 (Q7 _) (Q4 _))
 have h0:∀ F:Finset (xL d),∑ m ∈ F,‖b (n-m)‖*‖u m‖ ≤ Z9 S:=λ F=>by
  refine Real.le_sqrt_of_sq_le ?_;have hc:=KU F
   (λ m=>Z9 ‖b (n-m)‖) (λ m=>Z9 ‖b (n-m)‖*‖u m‖)
  have h6:∑ m ∈ F,Z9 ‖b (n-m)‖*(Z9 ‖b (n-m)‖*‖u m‖) =
   ∑ m ∈ F,‖b (n-m)‖*‖u m‖:=
   Qf rfl λ m _=>by rw[<-QF,Real.mul_self_sqrt (Q7 _)]
  have hr1:∑ m ∈ F,Z9 ‖b (n-m)‖^2 ≤ B:=(yp rfl λ m _=>Qj (Q7 _)).le.trans ((h2.sum_le_tsum F λ _ _=>Q7 _).trans_eq h4);have hr2:∑ m ∈ F,(Real.sqrt ‖b (n-m)‖*‖u m‖)^2 ≤ ∑' m:xL d,‖b (n-m)‖*‖u m‖^2:=(Qf rfl λ m _=>by rw[QG,Qj (Q7 _)]).le.trans (h1.sum_le_tsum F λ _ _=>Q5 (Q7 _) (Q4 _))
  rw[h6] at hc;exact hc.trans (KJ hr1 hr2 (yr λ _ _=>Q4 _) h3)
 have hs:Summable (λ m:xL d=>‖b (n-m)‖*‖u m‖):=Ke (λ _=>Q5 (Q7 _) (Q7 _)) h0;have hle:∑' m:xL d,‖b (n-m)‖*‖u m‖ ≤ Z9 S:=hs.tsum_le_of_sum_le h0;refine ⟨hs,?_⟩
 calc (∑' m:xL d,‖b (n-m)‖*‖u m‖)^2
     <= Z9 S^2:=pow_le_pow_left₀ (K8 λ _=>Q5 (Q7 _) (Q7 _)) hle 2
   _=S:=Qj h5
lemma we {d:ℕ}{b u:xL d->X}(hb:Summable (λ m:xL d=>‖b m‖)) (hu:Summable (λ m:xL d=>‖u m‖^2)):Summable (λ n:xL d=>∑' m:xL d,‖b (n-m)‖*‖u m‖^2) ∧ ∑' n:xL d,∑' m:xL d,‖b (n-m)‖*‖u m‖^2=(∑' m:xL d,‖b m‖)*∑' m:xL d,‖u m‖^2:=by
 have h3:∑' n:xL d,∑' m:xL d,ENNReal.ofReal (‖b (n-m)‖*‖u m‖^2) =
  ENNReal.ofReal ((∑' m:xL d,‖b m‖)*∑' m:xL d,‖u m‖^2):=by
  rw[ENNReal.tsum_comm];have h2:∀ m:xL d,∑' n:xL d,ENNReal.ofReal (‖b (n-m)‖*‖u m‖^2) =
    ENNReal.ofReal (∑' k:xL d,‖b k‖)*ENNReal.ofReal (‖u m‖^2):=λ m=>by
   simp_rw[Y9 (Q7 _),ENNReal.tsum_mul_right];congr 1;have hsh:∑' i:xL d,ENNReal.ofReal ‖b (i-m)‖ =
    ∑' k:xL d,ENNReal.ofReal ‖b k‖:=
    (Equiv.subRight m).tsum_eq (λ k=>ENNReal.ofReal ‖b k‖)
   rw[hsh,K6 (λ _=>Q7 _) hb]
  have h4:∑' m:xL d,ENNReal.ofReal (∑' k:xL d,‖b k‖)*ENNReal.ofReal (‖u m‖^2) =
   ENNReal.ofReal (∑' k:xL d,‖b k‖)*∑' m:xL d,ENNReal.ofReal (‖u m‖^2):=
   ENNReal.tsum_mul_left
  simp_rw[h2];rw[h4,<-K6 (λ _=>Q4 _) hu,<-Y9 (K8 λ _=>Q7 _)]
 have h5:∑' n:xL d,∑' m:xL d,ENNReal.ofReal (‖b (n-m)‖*‖u m‖^2) ≠ ⊤:=by rw[h3];exact ZD
 have h1:∀ n:xL d,Summable (λ m:xL d=>‖b (n-m)‖*‖u m‖^2):=λ n =>
  (hu.mul_left (∑' k:xL d,‖b k‖)).of_nonneg_of_le (λ _=>Q5 (Q7 _) (Q4 _))
   λ m=>j7 (hb.le_tsum (n-m) λ _ _=>Q7 _) (Q4 _)
 have h0:∀ n:xL d,ENNReal.ofReal (∑' m:xL d,‖b (n-m)‖*‖u m‖^2) =
   ∑' m:xL d,ENNReal.ofReal (‖b (n-m)‖*‖u m‖^2):=λ n =>
  K6 (λ _=>Q5 (Q7 _) (Q4 _)) (h1 n)
 have h6:Summable (λ n:xL d=>∑' m:xL d,‖b (n-m)‖*‖u m‖^2):=
  YY (by simpa only [<-h0] using h5) |>.congr λ n => ENNReal.toReal_ofReal (K8 λ _=>Q5 (Q7 _) (Q4 _))
 refine ⟨h6,?_⟩;have heq:ENNReal.ofReal (∑' n:xL d,∑' m:xL d,‖b (n-m)‖*‖u m‖^2) =
  ENNReal.ofReal ((∑' m:xL d,‖b m‖)*∑' m:xL d,‖u m‖^2):=by
  rw[K6 (λ _=>K8 λ _=>Q5 (Q7 _) (Q4 _)) h6];simp_rw[h0];exact h3
 exact Yw (K8 λ _=>K8 λ _=>Q5 (Q7 _) (Q4 _)) (Q5 (K8 λ _=>Q7 _) (K8 λ _=>Q4 _)) |>.mp heq
lemma kx {d:ℕ}{b u:xL d->X}(hb:Summable (λ m:xL d=>‖b m‖)) (hu:Summable (λ m:xL d=>‖u m‖^2)):(∀ n:xL d,Summable (λ m:xL d=>b (n-m)*u m)) ∧ Summable (λ n:xL d=>‖∑' m:xL d,b (n-m)*u m‖^2) ∧ ∑' n:xL d,‖∑' m:xL d,b (n-m)*u m‖^2 ≤ (∑' m:xL d,‖b m‖)^2*∑' m:xL d,‖u m‖^2:=by
 let B:O:=∑' m:xL d,‖b m‖;have hB_nn:0<=B:=K8 λ _=>Q7 _;have h3:∀ n:xL d,Summable (λ m:xL d=>‖b (n-m)‖*‖u m‖) ∧
  (∑' m:xL d,‖b (n-m)‖*‖u m‖)^2 ≤
   B*∑' m:xL d,‖b (n-m)‖*‖u m‖^2:=λ n=>wC hb hu rfl n
 have h0:∀ n:xL d,Summable (λ m:xL d=>b (n-m)*u m):=λ n => (h3 n).1.of_norm_bounded λ m=>by rw[Qp]
 obtain ⟨h6,h5⟩:=we hb hu
 have h2:∀ n:xL d,‖∑' m:xL d,b (n-m)*u m‖^2 ≤ B*∑' m:xL d,‖b (n-m)‖*‖u m‖^2:=λ n=>by
  have h1:‖∑' m:xL d,b (n-m)*u m‖ ≤ ∑' m:xL d,‖b (n-m)‖*‖u m‖:=(XL (h0 n).norm).trans_eq (QV λ m=>Qp _ _);exact (pow_le_pow_left₀ (Q7 _) h1 2).trans (h3 n).2
 have h4:Summable (λ n:xL d=>‖∑' m:xL d,b (n-m)*u m‖^2):=(h6.mul_left B).of_nonneg_of_le (λ _=>Q4 _) h2;refine ⟨h0,h4,?_⟩
 calc ∑' n:xL d,‖∑' m:xL d,b (n-m)*u m‖^2
     ≤ ∑' n:xL d,B*∑' m:xL d,‖b (n-m)‖*‖u m‖^2:=h4.tsum_le_tsum h2 (h6.mul_left B)
   _=B*∑' n:xL d,∑' m:xL d,‖b (n-m)‖*‖u m‖^2:=K3
   _=B^2*∑' m:xL d,‖u m‖^2:=by rw[h5];ring
lemma kz {d:ℕ}(s:ℕ) {b u:xL d->X}(hb:Summable (λ m:xL d=>Z9 (xi m)^s*‖b m‖)) (hu:Summable (λ m:xL d=>(Z9 (xi m)^s*‖u m‖)^2)):(∀ n:xL d,Summable (λ m:xL d=>b (n-m)*u m)) ∧ Summable (λ n:xL d=>(Z9 (xi n)^s*‖∑' m:xL d,b (n-m)*u m‖)^2) ∧ ∑' n:xL d,(Z9 (xi n)^s*‖∑' m:xL d,b (n-m)*u m‖)^2 ≤ (Z9 2^s*∑' m:xL d,Z9 (xi m)^s*‖b m‖)^2 * ∑' m:xL d,(Z9 (xi m)^s*‖u m‖)^2:=by
 let b':xL d->X:=λ m=>(Z9 (xi m)^s:X)*b m;let u':xL d->X:=λ m=>(Real.sqrt (xi m)^s:X)*u m;have h8:∀ m,‖b' m‖=Real.sqrt (xi m)^s*‖b m‖:=λ m=>by simp only[b',Qp,Yc,Qg,Qn (Qm _)]
 have h9:∀ m,‖u' m‖=Real.sqrt (xi m)^s*‖u m‖:=λ m=>by simp only[u',Qp,Yc,Qg,Qn (Qm _)]
 have hc:Summable (λ m=>‖b' m‖):=hb.congr λ m=>(h8 m).symm;have hd:Summable (λ m=>‖u' m‖^2):=hu.congr λ m=>by rw[h9 m]
 have hy:=kx hc hd
 have h0:∀ n:xL d,Summable (λ m:xL d=>b (n-m)*u m):=λ n =>
  (hy.1 n).norm.of_norm_bounded λ m=>by
   rw[Qp,Qp,h8,h9];have h1:1<=Z9 (xi (n-m))^s:=one_le_pow₀ (ka (n-m));have h2:1<=Z9 (xi m)^s:=one_le_pow₀ (ka m)
   calc ‖b (n-m)‖*‖u m‖
       = (1*‖b (n-m)‖)*(1*‖u m‖):=by ring
     _<=(Z9 (xi (n-m))^s*‖b (n-m)‖) * (Z9 (xi m)^s*‖u m‖):=KJ (Q8 h1 (Q7 _)) (Q8 h2 (Q7 _)) (Q5 X3 (Q7 _)) (by positivity)
 have hpt:∀ n:xL d,Z9 (xi n)^s*‖∑' m:xL d,b (n-m)*u m‖ ≤
   Z9 2^s*‖∑' m:xL d,(‖b' (n-m)‖:X)*(‖u' m‖:X)‖:=λ n=>by
  have ha:∀ m:xL d,Z9 (xi n)^s*‖b (n-m)*u m‖ ≤
   Z9 2^s*(‖b' (n-m)‖*‖u' m‖):=λ m=>by
   rw[Qp,h8,h9];have hp:=qv s (n-m) m;rw[Kz] at hp;have hm:=j7 hp (Q5 (Q7 (b (n-m))) (Q7 (u m)));linarith only [hm]
  have h7:Summable (λ m:xL d=>‖b' (n-m)‖*‖u' m‖):=(hy.1 n).norm.congr λ m=>Qp _ _;have hts:Z9 (xi n)^s*‖∑' m:xL d,b (n-m)*u m‖ ≤
   Z9 2^s*∑' m:xL d,‖b' (n-m)‖*‖u' m‖:=by
   calc Real.sqrt (xi n)^s*‖∑' m:xL d,b (n-m)*u m‖
       ≤ Z9 (xi n)^s*∑' m:xL d,‖b (n-m)*u m‖:=Q3 (XL (h0 n).norm) (by positivity)
     _ = ∑' m:xL d,Real.sqrt (xi n)^s*‖b (n-m)*u m‖:=tsum_mul_left.symm
     _ ≤ ∑' m:xL d,Z9 2^s*(‖b' (n-m)‖*‖u' m‖):=((h0 n).norm.mul_left _).tsum_le_tsum ha (h7.mul_left _)
     _=Real.sqrt 2^s*∑' m:xL d,‖b' (n-m)‖*‖u' m‖:=K3
  have h6:‖∑' m:xL d,(‖b' (n-m)‖:X)*(‖u' m‖:X)‖ =
   ∑' m:xL d,‖b' (n-m)‖*‖u' m‖:=by
   have:(∑' m:xL d,(‖b' (n-m)‖:X)*(‖u' m‖:X))=((∑' m:xL d,‖b' (n-m)‖*‖u' m‖:O):X):=by rw[Complex.ofReal_tsum];exact QV λ m=>by push_cast;rfl
   rw[this,Qg,Qn (K8 λ _=>by positivity)]
  rwa[h6]
 have h4:=kx (b:=λ m=>(‖b' m‖:X)) (u:=λ m=>(‖u' m‖:X))
  (by simpa[Qg,Qn (Q7 _)] using hc) (by simpa[Qg,Qn (Q7 _)] using hd)
 have h5:∀ n:xL d,(Z9 (xi n)^s*‖∑' m:xL d,b (n-m)*u m‖)^2 ≤
   (Z9 2^s)^2*‖∑' m:xL d,(‖b' (n-m)‖:X)*(‖u' m‖:X)‖^2:=λ n=>by
  rw[<-QG];exact pow_le_pow_left₀ (by positivity) (hpt n) 2
 have h3:Summable (λ n:xL d=>(Z9 (xi n)^s*‖∑' m:xL d,b (n-m)*u m‖)^2):=(h4.2.1.mul_left _).of_nonneg_of_le (λ _=>Q4 _) h5;refine ⟨h0,h3,?_⟩
 calc ∑' n:xL d,(Real.sqrt (xi n)^s*‖∑' m:xL d,b (n-m)*u m‖)^2
     ≤ ∑' n:xL d,(Z9 2^s)^2*‖∑' m:xL d,(‖b' (n-m)‖:X)*(‖u' m‖:X)‖^2:=h3.tsum_le_tsum h5 (h4.2.1.mul_left _)
   _=(Real.sqrt 2^s)^2*∑' n:xL d,‖∑' m:xL d,(‖b' (n-m)‖:X)*(‖u' m‖:X)‖^2:=K3
   _ ≤ (Z9 2^s)^2*((∑' m:xL d,‖(‖b' m‖:X)‖)^2*∑' m:xL d,‖(‖u' m‖:X)‖^2):=j6 h4.2.2 (Q4 _)
   _=(Real.sqrt 2^s*∑' m:xL d,Real.sqrt (xi m)^s*‖b m‖)^2 * ∑' m:xL d,(Real.sqrt (xi m)^s*‖u m‖)^2:=by
    have h1:∀ m,‖(‖b' m‖:X)‖=Z9 (xi m)^s*‖b m‖:=λ m=>by rw[Qg,Qn (Q7 _),h8]
    have h2:∀ m,‖(‖u' m‖:X)‖^2=(Z9 (xi m)^s*‖u m‖)^2:=λ m=>by rw[Qg,Qn (Q7 _),h9]
    simp_rw[h1,h2];ring
end
noncomputable section
lemma kj {d:ℕ}{f:xH d->X}{M:O}(hM:0 ≤ M) (hf:∀ z ∈ x4 d,‖f z‖ ≤ M) (n:xL d):‖xl f n‖ ≤ M:=by
 unfold xl
 have h0:(volume:Measure (xH d)) (x4 d)=1:=by
  have h:(Measure.pi λ _:Fin d=>(volume:Measure O)) (Set.univ.pi λ _=>Ioc (0:O) 1)=1:=by rw[XF];simp
  exact h
 have hle:‖∫ z in x4 d,f z*wU (-n) z‖ ≤
  M*((volume:Measure (xH d)) (x4 d)).toReal:=by
  refine norm_setIntegral_le_of_norm_le_const (by rw[h0];simp) λ z hz=>?_;rw[Qp,kX,mul_one];exact hf z hz
 simpa[h0] using hle
def wz {d:ℕ}(j:Fin d):ℕ -> (xH d->X)->(xH d->X)
 | 0,f=>f
 | k+1,f=>wz j k (λ z=>fderiv O f z (xe j))
lemma qZ {d:ℕ}(j:Fin d) (k:ℕ) {f:xH d->X}(hf:z0 f):z0 (wz j k f):=by
 induction k generalizing f with
 | zero=>exact hf
 | succ k ih =>
   apply ih;exact (wW hf _)
lemma ko {d:ℕ}(j:Fin d) (k:ℕ) {f:xH d->X}(hf:z0 f) (hcs:Q1 f) (h2:tsupport f ⊆ x9 d) (n:xL d):xl (wz j k f) n=(2*Zp*Zi*(n j:X))^k*xl f n:=by
 induction k generalizing f with
 | zero=>simp[wz]
 | succ k ih =>
   have h6:∀ z:xH d,f (Function.update z j 0)=f (Function.update z j 1):=λ z=>by
    have h0:Function.update z j 0 ∉ x9 d:=λ hm=>(lt_irrefl 0) (by simpa using (hm j trivial).1);have h1:Function.update z j 1 ∉ x9 d:=λ hm=>(lt_irrefl 1) (by simpa using (hm j trivial).2);rw[Q0 (λ hm=>h0 (h2 hm)),Q0 (λ hm=>h1 (h2 hm))]
   have h5:Q1 (λ z=>fderiv O f z (xe j)):=by
    refine Z2 (hcs.fderiv O).isCompact λ z hz=>?_
    by_contra hnot;apply hz;simp[Q0 hnot]
   have h3:tsupport (λ z=>fderiv O f z (xe j)) ⊆ x9 d:=by
    refine (Qq ?_).trans ((QU O).trans h2);intro z hz;by_contra hnot;apply hz;simp[Za hnot]
   have h4:z0 (λ z=>fderiv O f z (xe j)):=(wW hf _);change xl (wz j k (λ z=>fderiv O f z (xe j))) n=_;rw[ih h4 h5 h3,wn j n (hf.of_le (by simp)) h6,X5];ring
lemma kf {d:ℕ}{b:xH d->X}(hb:z0 b) (hcs:Q1 b) (hc:tsupport b ⊆ x9 d) (s:ℕ):Summable (λ n:xL d=>Z9 (xi n)^s*‖xl b n‖):=by
 let p:ℕ:=s+d;have hK:IsCompact (closure (x4 d)):=by exact xg
 obtain ⟨M0,h4,hM0⟩:∃ M:O,0 ≤ M ∧ ∀ z ∈ x4 d,‖b z‖ ≤ M:=by
  obtain ⟨M,hM⟩:=hK.exists_bound_of_continuousOn hb.continuous.continuousOn;exact ⟨max M 0,QN _ _,λ z hz=>(hM z (Qw hz)).trans (QP _ _)⟩
 have hMj:∀ j:Fin d,∃ M:O,0 ≤ M ∧ ∀ n:xL d,(2*Zp*(n j:O))^(2*p)*‖xl b n‖ ≤ M:=λ j=>by
  obtain ⟨M,hM⟩:=hK.exists_bound_of_continuousOn (qZ j (2*p) hb).continuous.continuousOn;refine ⟨max M 0,QN _ _,λ n=>?_⟩;have h9:=kj (QN M 0)
   (λ z hz=>(hM z (Qw hz)).trans (QP _ _)) n
  rw[ko j (2*p) hb hcs hc n,Qp,Yc,Qp,Qp,Qp,KC,Qg,
   KQ,Kw,Qn j9,mul_one] at h9
  have heq:(2*Real.pi*|(n j:O)|)^(2*p)=(2*Real.pi*(n j:O))^(2*p):=by rw[<-KN (by positivity:(0:O) < 2*Real.pi),<-Kj,Kh,Kh,KF,KN (by positivity:(0:O) < 2*Real.pi)]
  rwa[heq] at h9
 choose Mj hMj_nn hMj_bd using hMj;have h5:∀ n:xL d,xi n^p ≤
  ((d:O)+1)^p*(1+∑ j:Fin d,(2*Zp*(n j:O))^(2*p)):=λ n=>by
  let t:Fin d->O:=λ j=>(2*Zp*(n j:O))^2;have ht_nn:∀ j,0 ≤ t j:=λ j=>Q4 _;have h8:xi n=1+∑ j:Fin d,t j:=rfl
  have h3:∃ m:O,(∀ j,t j ≤ m) ∧ (m=1 ∨ ∃ j:Fin d,m=t j):=by
   by_cases hd:d=0
   · subst hd;exact ⟨1,λ j=>XZ j,Or.inl rfl⟩
   · have hne:(Finset.univ:Finset (Fin d)).Nonempty:=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Y6 hd))
     obtain ⟨j₀,_,hj₀⟩:=YX Finset.univ t hne;exact ⟨t j₀,λ j=>hj₀ j (Qh j),Or.inr ⟨j₀,rfl⟩⟩
  obtain ⟨m,h7,h6⟩:=h3;have hm1:1<=max 1 m:=QP _ _
  have ha:xi n<=((d:O)+1)*max 1 m:=by
   rw[h8]
   have hsum:∑ j:Fin d,t j ≤ (d:O)*max 1 m:=by
    calc ∑ j:Fin d,t j ≤ ∑ _j:Fin d,max 1 m:=
          yq λ j _=>(h7 j).trans (QN _ _)
      _=(d:O)*max 1 m:=by simp
   linarith
  have hmp:(max 1 m)^p ≤ 1+∑ j:Fin d,(2*Zp*(n j:O))^(2*p):=by
   rcases max_choice 1 m with h1|hm
   · rw[h1,XY]
     linarith [QR λ j (_:j ∈ Finset.univ) => (show 0<=(2*Real.pi*(n j:O))^(2*p) by rw[Kh];exact Qt (Q4 _) p)]
   · rw[hm]
     rcases h6 with rfl|⟨j₀,rfl⟩
     · rw[XY]
       linarith [QR λ j (_:j ∈ Finset.univ) => (show 0<=(2*Real.pi*(n j:O))^(2*p) by rw[Kh];exact Qt (Q4 _) p)]
     · have:t j₀^p ≤ ∑ j:Fin d,(2*Zp*(n j:O))^(2*p):=by
        have:=Finset.single_le_sum (f:=λ j=>(2*Real.pi*(n j:O))^(2*p)) (λ j _=>by rw[Kh];exact Qt (Q4 _) p) (Qh j₀)
        simpa only [t,<-Kh] using this
       linarith
  calc xi n^p<=(((d:O)+1)*max 1 m)^p:=pow_le_pow_left₀ (wF n).le ha p
    _=((d:O)+1)^p*(max 1 m)^p:=QG _ _ _
    _ ≤ ((d:O)+1)^p*(1+∑ j:Fin d,(2*Real.pi*(n j:O))^(2*p)):=Q3 hmp (by positivity)
 let C:O:=((d:O)+1)^p*(M0+∑ j:Fin d,Mj j);refine ((qa d).mul_left C).of_nonneg_of_le (λ n=>by positivity) λ n=>?_
 have h1:Real.sqrt (xi n)^s<=xi n^s:=
  pow_le_pow_left₀ (yi _) (by
   have:=kZ n
   calc Real.sqrt (xi n)<=Real.sqrt (xi n^2):=
         QQ (by nlinarith)
     _=xi n:=Real.sqrt_sq (by linarith)) s
 have h2:xi n^p*‖xl b n‖<=C:=by
  calc xi n^p*‖xl b n‖
      ≤ ((d:O)+1)^p*(1+∑ j:Fin d,(2*Zp*(n j:O))^(2*p))*‖xl b n‖:=j7 (h5 n) (Q7 _)
    _=((d:O)+1)^p*(‖xl b n‖+∑ j:Fin d,(2*Real.pi*(n j:O))^(2*p)*‖xl b n‖):=by rw[QF,Xg,QW,Qr]
    _ ≤ ((d:O)+1)^p*(M0+∑ j:Fin d,Mj j):=Q3 (KM (kj h4 hM0 n) (KP λ j _=>hMj_bd j n)) (by positivity)
 have hsp:xi n^s*xi n^d=xi n^p:=by rw[<-pow_add]
 have h0:0 < xi n^d:=pow_pos (wF n) d;rw[show C*(xi n)⁻¹^d=C/xi n^d by rw[inv_pow,Xm]];rw[le_div_iff₀ h0]
 calc Real.sqrt (xi n)^s*‖xl b n‖*xi n^d
     <= xi n^s*‖xl b n‖*xi n^d:=j7 (j7 h1 (Q7 _)) h0.le
   _=xi n^p*‖xl b n‖:=by rw[<-hsp];ring
   _<=C:=h2
lemma kn {d:ℕ}{b u:xH d->X}(hb:z0 b) (hcs:Q1 b) (ha:tsupport b ⊆ x9 d) (hu:Continuous u) (n:xL d):xl (λ z=>b z*u z) n=∑' m:xL d,xl b (n-m)*xl u m:=by
 have h1:Summable (λ k:xL d=>‖xl b k‖):=by simpa using kf hb hcs ha 0
 have h8:=q0 hb.continuous h1
 have hd:(volume:Measure (xH d)) (x4 d)=1:=by
  have h:(Measure.pi λ _:Fin d=>(volume:Measure O)) (Set.univ.pi λ _=>Ioc (0:O) 1)=1:=by rw[XF];simp
  exact h
 have h0:∀ᵐ z ∂((volume:Measure (xH d)).restrict (x4 d)),z ∈ x9 d:=by
  rw[ae_iff];have h6:{z:xH d|z ∉ x9 d} ∩ x4 d ⊆
   ⋃ j:Fin d,{z:xH d|z j=1}:=λ z ⟨hnot,hunit⟩=>by
   have:∃ j:Fin d,¬ (0 < z j ∧ z j < 1):=by by_contra hall;push Not at hall;exact hnot (λ j _=>hall j)
   obtain ⟨j,hj⟩:=this;have hm:=hunit j trivial;exact mem_iUnion.mpr ⟨j,Xw hm.2 (not_lt.mp λ hlt=>hj ⟨hm.1,hlt⟩)⟩
  have h7:(volume:Measure (xH d)) (⋃ j:Fin d,{z:xH d|z j=1})=0:=by
   refine ZS λ j=>?_
   cases d with
   | zero=>exact XZ j
   | succ d =>
     have hmp:=Wa (λ _:Fin (d+1)=>(volume:Measure O)) j;have h9:{z:xH (d+1)|z j=1} =
      (MeasurableEquiv.piFinSuccAbove (λ _:Fin (d+1)=>O) j) ⁻¹' ({(1:O)} ×ˢ Set.univ):=by
      ext z;simp[MeasurableEquiv.piFinSuccAbove,Fin.insertNthEquiv]
     change (Measure.pi λ _:Fin (d+1)=>(volume:Measure O)) {z|z j=1}=0;rw[h9,hmp.measure_preimage ((measurableSet_singleton 1).prod Y7).nullMeasurableSet,Measure.prod_prod];simp
  rw[WM (K1 λ _=>QM)];exact Wq h6 h7
 have hK:IsCompact (closure (x4 d)):=by exact xg
 obtain ⟨Mu,h2,hMu⟩:∃ M:O,0 ≤ M ∧ ∀ z ∈ x4 d,‖u z‖ ≤ M:=by
  obtain ⟨M,hM⟩:=hK.exists_bound_of_continuousOn hu.continuousOn;exact ⟨max M 0,QN _ _,λ z hz=>(hM z (Qw hz)).trans (QP _ _)⟩
 have h4:xl (λ z=>b z*u z) n =
  ∑' k:xL d,xl b k*xl u (n-k):=by
  unfold xl;have h3:∫ z in x4 d,b z*u z*wU (-n) z =
   ∫ z in x4 d,∑' k:xL d,xl b k*(u z*wU (-(n-k)) z):=by
   refine Qb ?_
   filter_upwards [h0] with z hz
   rw[<-h8 z hz,<-tsum_mul_right,<-tsum_mul_right];refine QV λ k=>?_;have h5:wU k z*wU (-n) z=wU (-(n-k)) z:=by rw[<-w9];congr 1;funext j;simp;ring
   rw[QF,QF,Kr (u z),<-QF (wU k z),h5];ring
  rw[h3,Xi]
  · refine QV λ k=>?_
    rw[Qa];rfl
  · intro k
    have hc:Continuous (λ z=>xl b k*(u z*wU (-(n-k)) z)):=continuous_const.mul (hu.mul (by unfold wU;fun_prop));exact hc.aestronglyMeasurable
  · refine ne_of_lt (Wd (XV (g:=λ k=>ENNReal.ofReal (‖xl b k‖*Mu)) λ k=>?_) ?_)
    · calc ∫⁻ z in x4 d,‖xl b k*(u z*wU (-(n-k)) z)‖ₑ
          <= ∫⁻ _z in x4 d,ENNReal.ofReal (‖xl b k‖*Mu):=
            setLIntegral_mono' (K1 λ _=>QM) λ z hz=>by
              rw[<-WL,Qp,Qp,kX,mul_one];exact YS (j6 (hMu z hz) (Q7 _))
        _=ENNReal.ofReal (‖xl b k‖*Mu):=by rw[Wi,Wr,hd,mul_one]
    · rw[<-K6 (λ _=>Q5 (Q7 _) h2) (h1.mul_right Mu)]
      exact XQ
 rw[h4];have heq:=(Y4 n).tsum_eq (λ k=>xl b k*xl u (n-k));rw[<-heq];exact QV λ m=>by simp[Y4]
lemma kR {d:ℕ}(s:ℕ) {u:xL d->X}(hs:Summable (λ n:xL d=>xi n^(s+1)*‖u n‖^2)):Summable (λ n:xL d=>xi n^s*‖u n‖^2) ∧ (∀ j:Fin d,Summable (λ n:xL d=>xi n^s*(2*Zp*(n j:O))^2*‖u n‖^2)) ∧ ∑' n:xL d,xi n^(s+1)*‖u n‖^2=(∑' n:xL d,xi n^s*‖u n‖^2) + ∑ j:Fin d,∑' n:xL d,xi n^s*(2*Zp*(n j:O))^2*‖u n‖^2:=by
 have h0:Summable (λ n:xL d=>xi n^s*‖u n‖^2):=
  hs.of_nonneg_of_le (λ n=>Q5 (Qt (wF n).le s) (Q4 _)) λ n=>by
   rw[X5];exact j7 (le_mul_of_one_le_right (Qt (wF n).le s) (kZ n)) (Q4 _)
 have hj:∀ j:Fin d,Summable (λ n:xL d=>xi n^s*(2*Zp*(n j:O))^2*‖u n‖^2):=
  λ j=>hs.of_nonneg_of_le (λ n=>Q5 (Q5 (Qt (wF n).le s) (Q4 _)) (Q4 _))
   λ n=>by
    have hle:(2*Zp*(n j:O))^2<=xi n:=by
     unfold xi;linarith [Finset.single_le_sum (f:=λ k:Fin d=>(2*Real.pi*(n k:O))^2) (λ _ _=>Q4 _) (Qh j)]
    have h1:xi n^s*(2*Zp*(n j:O))^2*‖u n‖^2 ≤
     xi n^s*xi n*‖u n‖^2:=
     j7 (j6 hle (Qt (wF n).le s)) (Q4 _)
    rwa[<-X5] at h1
 refine ⟨h0,hj,?_⟩;have hpt:∀ n:xL d,xi n^(s+1)*‖u n‖^2 =
  xi n^s*‖u n‖^2+∑ j:Fin d,xi n^s*(2*Zp*(n j:O))^2*‖u n‖^2:=λ n=>by
  rw[X5];unfold xi;rw[Wx,mul_one,Xg,Ql,Qr]
 simp_rw[hpt];rw[h0.tsum_add (XK λ j _=>hj j),Wf λ j _=>hj j]
lemma qD (d:ℕ) (r:ℕ):∀ s:ℕ,d+r ≤ s -> ∀ c:xB d,ContDiff O r (x1 d s c):=by
 induction r with
 | zero =>
   intro s hds c;exact contDiff_zero.mpr (k5 d s hds c)
 | succ r ih =>
   intro s hds c;let pr:Fin d->StrongDual O (xH d):=λ j => ContinuousLinearMap.proj (R:=O) (φ:=λ _:Fin d=>O) j;rw[show ((r+1:ℕ):WithTop ℕ∞)=(r:ℕ)+1 by norm_cast,XE];refine ⟨λ z=>(qU d s (by omega) c z).differentiableAt,by simp,?_⟩
   have h0:fderiv O (x1 d s c)=λ z =>
    ∑ j:Fin d,(pr j).smulRight (x1 d (s-1) (wQ j c) z):=by
    funext z;rw[(qU d s (by omega) c z).fderiv];ext v;simp[pr,W2]
   rw[h0];refine KV λ j _=>?_;exact (Wg O (xH d) X (pr j)).contDiff.comp (ih (s-1) (by omega) (wQ j c))
end
noncomputable section
lemma w7 {d:ℕ}(j:Fin d) {h:O}(hh:h ≠ 0) {f:xH d->O}(h4:Continuous f) (h5:Q1 f):∫ z,(dq j h f z)^2<=(4/h^2)*∫ z,(f z)^2:=by
 have h0:Integrable (λ z=>(f z)^2):=x2 h4 h5;have h3:Integrable (λ z=>(f (z+h • xe j))^2):=h0.comp_add_right (h • xe j);have hpt:∀ z,(dq j h f z)^2 ≤
  (2/h^2)*(f (z+h • xe j))^2+(2/h^2)*(f z)^2:=λ z=>by
  unfold dq;rw[div_pow];have h1:(f (z+h • xe j)-f z)^2 ≤
   2*(f (z+h • xe j))^2+2*(f z)^2:=by
   nlinarith only [Q4 (f (z+h • xe j)+f z)]
  have h2:(f (z+h • xe j)-f z)^2/h^2 ≤
   (2*(f (z+h • xe j))^2+2*(f z)^2)/h^2:=
   K4 h1 (Q4 h)
  calc (f (z+h • xe j)-f z)^2/h^2
      <= (2*(f (z+h • xe j))^2+2*(f z)^2)/h^2:=h2
    _=(2/h^2)*(f (z+h • xe j))^2+(2/h^2)*(f z)^2:=by ring
 calc ∫ z,(dq j h f z)^2
     <= ∫ z,((2/h^2)*(f (z+h • xe j))^2+(2/h^2)*(f z)^2):=QA (Qd _ λ _=>Q4 _) ((h3.const_mul _).add (h0.const_mul _)) (Qd _ hpt)
   _=(2/h^2)*(∫ z,(f (z+h • xe j))^2)+(2/h^2)*∫ z,(f z)^2:=by rw[Qy (h3.const_mul _) (h0.const_mul _),Qa,Qa]
   _=(4/h^2)*∫ z,(f z)^2:=by rw[Kb (λ z=>(f z)^2) (h • xe j)];ring
lemma kK {d:ℕ}(j:Fin d) {h Mdχ:O}(hh:h ≠ 0) (hMdχ:0<=Mdχ)
 {χ w:xH d->O}(hχ_cd:ContDiff O 2 χ) (hχ_cs:Q1 χ) (hχ_bdd:∀ z,0 ≤ χ z ∧ χ z ≤ 1) (hχ_d_bdd:∀ z k,|fderiv O χ z (xe k)| ≤ Mdχ) (ha:ContDiff O 2 w) (hf:Q1 w) :
 let v:xH d->O:=λ z=>(χ z)^2*dq j h w z;let φ:xH d->O:=λ z=>-dq j (-h) v z
 (∫ z,(φ z)^2)+∑ k:Fin d,(∫ z,(fderiv O φ z (xe k))^2) ≤ ((4/h^2)+(d:O)*(4/h^2)*(8*Mdχ^2+8/h^2)) * ((∫ z,(w z)^2)+∑ k:Fin d,∫ z,(fderiv O w z (xe k))^2):=by
 intro v φ;let dw:Fin d->xH d->O:=λ k z=>fderiv O w z (xe k);let dχ:Fin d->xH d->O:=λ k z=>fderiv O χ z (xe k);have h8:∀ k,Continuous (dw k):=λ k=>(wT ha _);have hdχ_cont:∀ k,Continuous (dχ k):=λ k=>(hχ_cd.continuous_fderiv (by simp)).clm_apply Qk;have hg:∀ k,Q1 (dw k):=λ k=>qm k hf;have h5:ContDiff O 2 (dq j h w):=by unfold dq;exact ((ha.comp (contDiff_id.add Qo)).sub ha).div_const _
 have hb:Q1 (dq j h w):=
  Z2 ((hf.isCompact.image (continuous_id.sub (y9:Continuous λ _:xH d=>h • xe j))).union hf.isCompact)
   λ z hz=>by
    by_contra hn;apply hz
    have h1:z ∉ tsupport w:=λ hm=>hn (Or.inr hm);have h2:z+h • xe j ∉ tsupport w:=λ hm=>hn (Or.inl ⟨z+h • xe j,hm,by simp⟩);simp[dq,Q0 h1,Q0 h2]
 have he:ContDiff O 2 v:=(hχ_cd.pow 2).mul h5;have hj:Q1 v:=Z2 hχ_cs.isCompact λ z hz=>by by_contra hn;exact hz (by simp[v,Q0 hn])
 have hφ_sq_eq:(λ z=>(φ z)^2)=λ z=>(dq j (-h) v z)^2:=by funext z;simp[φ]
 have h6:∀ k,∫ z,(dw k z)^2 ≤ (∫ z,(w z)^2)+∑ i:Fin d,∫ z,(dw i z)^2:=λ k=>by
  have h1:=Zf (f:=λ i=>∫ z,(dw i z)^2)
   (λ _ _=>Qi λ _=>Q4 _) (Qh k)
  have h0:0 <= ∫ z,(w z)^2:=Qi λ z=>Q4 (w z);linarith only [h1,h0]
 have hφ_bd:∫ z,(φ z)^2<=(4/h^2)*∫ z,(dw j z)^2:=by
  rw[hφ_sq_eq];have h1:=w7 j (neg_ne_zero.mpr hh) he.continuous hj;rw[neg_sq] at h1
  have h2:∫ z,(v z)^2 <= ∫ z,(dq j h w z)^2:=by
   refine QA (Qd _ λ _=>Q4 _) (x2 h5.continuous hb) (Qd _ λ z=>?_)
   have hχ4:(χ z)^4<=1:=by
    have h0:=(hχ_bdd z).1;have h1:=(hχ_bdd z).2;have hr:(χ z)^2<=1:=by nlinarith only [h0,h1]
    nlinarith only [hr,Q4 (χ z)]
   dsimp[v];rw[show ((χ z)^2*dq j h w z)^2=(χ z)^4*(dq j h w z)^2 by ring];exact Kk (Q4 _) hχ4
  have h3:=ww j hh (ha.of_le (by norm_num)) hf;have h4:=Q3 (h2.trans h3) (by positivity:0<=4/h^2);linarith only [h1,h4]
 have hdφ_bd:∀ k:Fin d,∫ z,(fderiv O φ z (xe k))^2 ≤
  (4/h^2)*(8*Mdχ^2+8/h^2) * ((∫ z,(w z)^2)+∑ i:Fin d,∫ z,(dw i z)^2):=λ k=>by
  have hdφ_eq:∀ z,fderiv O φ z (xe k)=-dq j (-h) (λ x=>fderiv O v x (xe k)) z:=λ z=>by
   have h1:ContDiff O 1 (dq j (-h) v):=by unfold dq;exact (((he.comp (contDiff_id.add Qo)).sub he).div_const _).of_le (by norm_num)
   change fderiv O (-dq j (-h) v) z (xe k)=_;rw[((xc h1 z).neg).fderiv,Jc,w3 j k (-h) (he.of_le (by norm_num)) z]
  have ho:(λ z=>(fderiv O φ z (xe k))^2) =
   λ z=>(dq j (-h) (λ x=>fderiv O v x (xe k)) z)^2:=by
   funext z;rw[hdφ_eq z,neg_sq]
  rw[ho];have h1:=w7 j (neg_ne_zero.mpr hh)
   ((wT he _)) (qm k hj)
  rw[neg_sq] at h1;have hl:∀ z,fderiv O v z (xe k) =
   (χ z)^2*dq j h (dw k) z+2*χ z*dχ k z*dq j h w z:=λ z=>by
   have hd:=((hχ_cd.differentiable (by simp) z).hasFDerivAt.pow 2).mul
    (xc h5 z)
   change fderiv O ((λ x=>(χ x)^2)*dq j h w) z (xe k)=_;rw[hd.fderiv];simp only[Wy,Wb,smul_eq_mul];rw[w3 j k h (ha.of_le (by norm_num)) z];dsimp[dw,dχ];ring
  have h7:Integrable (λ z=>(dq j h (dw k) z)^2):=by
   have hc:Continuous (dq j h (dw k)):=by unfold dq;exact (((h8 k).comp (continuous_id.add Qk)).sub (h8 k)).div_const _
   refine (hc.pow 2).integrable_of_hasCompactSupport (Z2 (((hg k).isCompact.image (continuous_id.sub (y9:Continuous λ _:xH d=>h • xe j))).union (hg k).isCompact)
     λ z hz=>by
      by_contra hn;apply hz
      have h1:z ∉ tsupport (dw k):=λ hm=>hn (Or.inr hm);have h2:z+h • xe j ∉ tsupport (dw k):=λ hm=>hn (Or.inl ⟨z+h • xe j,hm,by simp⟩)
      simp[dq,Q0 h1,Q0 h2])
  have h9:Integrable (λ z=>(dq j h w z)^2):=x2 h5.continuous hb;have hk:∫ z,(fderiv O v z (xe k))^2 ≤
   2*(∫ z,(dq j h (dw k) z)^2)+8*Mdχ^2*∫ z,(dq j h w z)^2:=by
   calc ∫ z,(fderiv O v z (xe k))^2
       <= ∫ z,(2*(dq j h (dw k) z)^2+8*Mdχ^2*(dq j h w z)^2):=
         QA (Qd _ λ _=>Q4 _) ((h7.const_mul 2).add (h9.const_mul _)) (Qd _ λ z=>by
             dsimp only;rw[hl z];have hr:((χ z)^2*dq j h (dw k) z+2*χ z*dχ k z*dq j h w z)^2 ≤
              2*((χ z)^2*dq j h (dw k) z)^2+2*(2*χ z*dχ k z*dq j h w z)^2:=by
              nlinarith only [Q4 ((χ z)^2*dq j h (dw k) z-2*χ z*dχ k z*dq j h w z)]
             have hχsq:(χ z)^2<=1:=by nlinarith only [(hχ_bdd z).1,(hχ_bdd z).2]
             have hχ4:(χ z)^4<=1:=by nlinarith only [hχsq,Q4 (χ z)]
             have ht1:((χ z)^2*dq j h (dw k) z)^2<=(dq j h (dw k) z)^2:=by
              rw[show ((χ z)^2*dq j h (dw k) z)^2=(χ z)^4*(dq j h (dw k) z)^2 by ring];exact Kk (Q4 _) hχ4
             have ht2:(2*χ z*dχ k z*dq j h w z)^2<=4*Mdχ^2*(dq j h w z)^2:=by
              have hq:(dχ k z)^2<=Mdχ^2:=by
               have:=Xj (by linarith only [QI (dχ k z),hχ_d_bdd z k]) (hχ_d_bdd z k)
               simpa[KF] using this
              have hp:(χ z)^2*(dχ k z)^2<=Mdχ^2:=(KJ hχsq hq (Q4 _) X3).trans_eq (QW _);rw[show (2*χ z*dχ k z*dq j h w z)^2=4*((χ z)^2*(dχ k z)^2)*(dq j h w z)^2 by ring];exact Q8 (Q3 hp (by norm_num)) (Q4 _)
             linarith only [hr,ht1,ht2])
     _=2*(∫ z,(dq j h (dw k) z)^2)+8*Mdχ^2*∫ z,(dq j h w z)^2:=by rw[Qy (h7.const_mul 2) (h9.const_mul _),Qa,Qa]
  have hr1:=w7 j hh (h8 k) (hg k);have hr2:∫ z,(dq j h w z)^2 <= ∫ z,(dw j z)^2:=ww j hh (ha.of_le (by norm_num)) hf;have hi:∫ z,(fderiv O v z (xe k))^2 ≤
   (8*Mdχ^2+8/h^2)*((∫ z,(w z)^2)+∑ i:Fin d,∫ z,(dw i z)^2):=by
   have h2r:2*∫ z,(dq j h (dw k) z)^2<=(8/h^2)*∫ z,(dw k z)^2:=by
    calc 2*∫ z,(dq j h (dw k) z)^2<=2*((4/h^2)*∫ z,(dw k z)^2):=
          Q3 hr1 (by norm_num)
      _=(8/h^2)*∫ z,(dw k z)^2:=by ring
   have h8r:=Q3 hr2 (by positivity:0<=8*Mdχ^2);have hm1:=Q3 (h6 k) (by positivity:0<=8/h^2);have hm2:=Q3 (h6 j) (by positivity:0<=8*Mdχ^2);linarith only [hk,h2r,h8r,hm1,hm2]
  have hm:=Q3 hi (by positivity:0<=4/h^2);linarith only [h1,hm]
 have h1:=Q3 (h6 j) (by positivity:0<=4/h^2);have h2:∑ k:Fin d,∫ z,(fderiv O φ z (xe k))^2 ≤
  (d:O)*(4/h^2)*(8*Mdχ^2+8/h^2) * ((∫ z,(w z)^2)+∑ i:Fin d,∫ z,(dw i z)^2):=by
  calc ∑ k:Fin d,∫ z,(fderiv O φ z (xe k))^2
      ≤ ∑ _k:Fin d,(4/h^2)*(8*Mdχ^2+8/h^2) * ((∫ z,(w z)^2)+∑ i:Fin d,∫ z,(dw i z)^2):=yq λ k _=>hdφ_bd k
    _=_:=by simp;ring
 linarith only [hφ_bd,h1,h2]
lemma k6 {d:ℕ}(hd_pos:0 < d)
 {a:Fin d->Fin d->xH d->O}{c χ:xH d->O}
 {U:Set (xH d)}{lam Ma Mda Mc Mdχ δ B G:O}(hlam:0 < lam) (hMa:0 ≤ Ma) (hX:0 ≤ Mda) (hMc:0 ≤ Mc) (hMdχ:0 ≤ Mdχ) (hδ:0 < δ) (hB:0 ≤ B) (hG:0 ≤ G) (ho:QZ U) (hχ_cs:Q1 χ) (hχ_cd:ContDiff O Z8 χ) (hχ_bdd:∀ z,0 ≤ χ z ∧ χ z ≤ 1) (hχ_d_bdd:∀ z k,|fderiv O χ z (xe k)| ≤ Mdχ) (hχ_cube:∀ z ∈ tsupport χ,∀ k:Fin d,2*δ < z k ∧ z k < 1-2*δ) (ha_cd:∀ i k,ContDiff O 1 (a i k)) (hq:Continuous c) (ha_ell:∀ z ∈ U,∀ ξ:Fin d->O,lam*∑ i:Fin d,(ξ i)^2 ≤ ∑ i:Fin d,∑ k:Fin d,a i k z*ξ i*ξ k) (hE:∀ z ∈ U,∀ i k,|a i k z| ≤ Ma) (hr:∀ z ∈ tsupport χ,∀ h:O,|h| < δ -> ∀ t ∈ Icc (0:O) 1,∀ i j k,
  |fderiv O (a i k) (z+(t*h) • xe j) (xe j)| <= Mda)
 (hF:∀ z ∈ U,|c z| ≤ Mc) (h7:∀ z ∈ tsupport χ,∀ h:O,|h| < δ -> ∀ j:Fin d,z ∈ U ∧ z+h • xe j ∈ U ∧ z-h • xe j ∈ U)
 {g w:ℕ -> xH d->O}{ε : ℕ -> O}{wd:Fin d->xL d->X}(hu:∀ N,Continuous (g N)) (hH:∀ N,IntegrableOn (λ z=>(g N z)^2) U) (hO:∀ N,∫ z in U,(g N z)^2 ≤ G^2) (ha:∀ N,z0 (w N)) (hj:∀ N,Q1 (w N)) (h8:∀ N,(∫ z,(w N z)^2)+∑ i:Fin d,(∫ z,(fderiv O (w N) z (xe i))^2) ≤ B^2) (hx:∀ i:Fin d,∀ n:xL d,Tendsto (λ N=>xl (λ z=>(χ z*fderiv O (w N) z (xe i):X)) n) atTop (𝓝 (wd i n))) (hε_nn:∀ N,0 ≤ ε N) (hε_lim:Tendsto ε atTop (𝓝 0)) (hW:∀ N,∀ φ:xH d->O,ContDiff O Z8 φ -> Q1 φ -> tsupport φ ⊆ U →
  |∫ z,((∑ i:Fin d,∑ k:Fin d,a i k z*fderiv O (w N) z (xe i)*fderiv O φ z (xe k)) +
   c z*w N z*φ z-g N z*φ z)| ≤
  ε N*Z9 ((∫ z,(φ z)^2)+∑ k:Fin d,∫ z,(fderiv O φ z (xe k))^2)) :
 let Cn:O:=
  16*(d:O)^2*Mda^2/lam +32*(d:O)^3*Ma^2*Mdχ^2/lam +
  8*(d:O)^2*Mda*Mdχ +lam*Mdχ^2 +
  16/lam*(2*Mc^2+2)
 ∀ i j:Fin d,Summable (λ n:xL d=>(2*Zp*(n j:O))^2*‖wd i n‖^2) ∧
  ∑' n:xL d,(2*Zp*(n j:O))^2*‖wd i n‖^2 ≤ (4/lam)*Cn*(B^2+G^2)+2*Mdχ^2*B^2:=by
 intro Cn i j;let Msq:O:=(4/lam)*Cn*(B^2+G^2)+2*Mdχ^2*B^2
 have he:0<=Msq:=by
  have hCn:0<=Cn:=by positivity
  positivity
 have hl:Msq=(Z9 Msq)^2:=(Qj he).symm;change Summable (λ n:xL d=>(2*Zp*(n j:O))^2*‖wd i n‖^2) ∧∑' n:xL d,(2*Zp*(n j:O))^2*‖wd i n‖^2 ≤ Msq;rw[hl];refine qb j hδ (yi Msq) λ h hh=>?_;have h9:h ≠ 0:=KX hh.1;have h5 : |h| < δ:=by rw[KN hh.1];exact hh.2
 have hsupp_χ:∀ (f:xH d->O),(∀ z,z ∉ tsupport χ -> f z=0) →∀ z:xH d,(∃ k:Fin d,z k ≤ δ ∨ 1 - δ ≤ z k)->f z=0:=λ f hf z ⟨k,hk⟩=>by
  apply hf;intro hm;have hc:=hχ_cube z hm k;rcases hk with hle|hge <;> linarith
 let Ch:O:=Z9 (((4/h^2)+(d:O)*(4/h^2)*(8*Mdχ^2+8/h^2))*B^2);have hL:∀ N:ℕ,∫ z,(dq j h (λ x=>χ x*fderiv O (w N) x (xe i)) z)^2 ≤
   (4/lam)*(ε N*Ch)+Msq:=λ N=>by
  let dwN:Fin d->xH d->O:=λ k x=>fderiv O (w N) x (xe k);have h3:∀ k,Continuous (dwN k):=λ k => ((ha N).continuous_fderiv (by simp)).clm_apply Qk;have hs:∀ k,Q1 (dwN k):=λ k=>qm k (hj N);let vN:xH d->O:=λ z=>(χ z)^2*dq j h (w N) z;let φN:xH d->O:=λ z=>-dq j (-h) vN z;have u6:ContDiff O 2 (w N):=(ha N).of_le (Z0)
  have hφN_cd:ContDiff O Z8 φN:=by
   have hZ:ContDiff O Z8 (dq j h (w N)):=by unfold dq;exact (((ha N).comp (contDiff_id.add Qo)).sub (ha N)).div_const _
   have hv:z0 vN:=(hχ_cd.pow 2).mul hZ;unfold φN dq;exact (((hv.comp (contDiff_id.add Qo)).sub hv).div_const _).neg
  have hφN_cs:Q1 φN:=
   Z2 ((hχ_cs.isCompact.image (continuous_id.add (y9:Continuous λ _:xH d=>h • xe j))).union hχ_cs.isCompact)
    λ z hz=>by
     by_contra hn;apply hz
     have h1:z ∉ tsupport χ:=λ hm=>hn (Or.inr hm);have h2:z-h • xe j ∉ tsupport χ:=λ hm => hn (Or.inl ⟨z-h • xe j,hm,by change (z-h • xe j)+h • xe j=z;exact Kz _ _⟩);change -dq j (-h) vN z=0;rw[wA,dq];dsimp[vN];rw[Kz,Q0 h1,Q0 h2];ring
  have hφN_sub:tsupport φN ⊆ U:=by
   have hK:IsClosed (tsupport χ ∪ ((λ z=>z+h • xe j) '' tsupport χ)):=(zd χ).union (hχ_cs.isCompact.image (continuous_id.add y9)).isClosed
   have hD:tsupport χ ∪ ((λ z=>z+h • xe j) '' tsupport χ) ⊆ U:=by
    rintro z (hz|⟨y,hy,rfl⟩)
    · exact (h7 z hz h h5 j).1
    · exact (h7 y hy h h5 j).2.1
   refine (QD (λ z hz=>?_) hK).trans hD
   by_cases h1:z ∈ tsupport χ
   · exact Or.inl h1
   · have h2:z-h • xe j ∈ tsupport χ:=by
      by_contra hn;apply hz
      change -dq j (-h) vN z=0;rw[wA,dq];dsimp[vN];rw[Kz,Q0 h1,Q0 hn];ring
     exact Or.inr ⟨z-h • xe j,h2,Kz z (h • xe j)⟩
  have u2:=qA j hlam hMa hX hMc hMdχ h9 ho hχ_cs
   (hχ_cd.of_le (Z0))
   hχ_bdd hχ_d_bdd
   ha_cd hq (hu N) (hH N) u6 (hj N) ha_ell hE (λ z hz t ht p q=>hr z hz h h5 t ht p j q) hF (λ z hz=>h7 z hz h h5 j)
  have hφN_h1:Real.sqrt ((∫ z,(φN z)^2)+∑ k:Fin d,∫ z,(fderiv O φN z (xe k))^2) ≤ Ch:=by
   refine QQ ?_;have hb:=kK j h9 hMdχ
    (hχ_cd.of_le (Z0))
    hχ_cs hχ_bdd hχ_d_bdd u6 (hj N)
   exact hb.trans (Q3 (h8 N) (by positivity))
  have hw : |∫ z,((∑ p:Fin d,∑ q:Fin d,a p q z*fderiv O (w N) z (xe p)*fderiv O φN z (xe q)) +
   c z*w N z*φN z-g N z*φN z)| <= ε N*Ch:=
   (hW N φN hφN_cd hφN_cs hφN_sub).trans (j6 hφN_h1 (hε_nn N))
  have hJ:∫ z,(χ z)^2*(dq j h (dwN i) z)^2 ≤
   (2/lam)*(ε N*Ch+Cn*(B^2+G^2)):=by
   have h1:∫ z,(χ z)^2*(dq j h (dwN i) z)^2 ≤
    ∫ z,(χ z)^2*∑ p:Fin d,(dq j h (dwN p) z)^2:=by
    have u1:∀ p:Fin d,Integrable (λ z=>(χ z)^2*(dq j h (dwN p) z)^2):=λ p=>by
     have hc:Continuous (dq j h (dwN p)):=by unfold dq;exact (((h3 p).comp (continuous_id.add Qk)).sub (h3 p)).div_const _
     exact ((hχ_cd.continuous.pow 2).mul (hc.pow 2)).integrable_of_hasCompactSupport (Z2 hχ_cs.isCompact λ z hz=>by by_contra hn;exact hz (by simp[Q0 hn]))
    refine QA (Qd _ λ z=>Q5 (Q4 _) (Q4 _)) (by simp_rw[Ql];exact Qx _ λ p _=>u1 p) (Qd _ λ z=>Q3 (Finset.single_le_sum (f:=λ p=>(dq j h (dwN p) z)^2) (λ _ _=>Q4 _) (Qh i)) (Q4 _))
   have hI:(∫ z,(w N z)^2)+(∫ z in U,(g N z)^2)+∑ p:Fin d,∫ z,(dwN p z)^2 ≤
    B^2+G^2:=by linarith only [h8 N,hO N]
   have hC:0<=Cn:=by positivity
   have hS:=j6 hI hC;have hP:(lam/2)*∫ z,(χ z)^2*(dq j h (dwN i) z)^2 ≤
    ε N*Ch+Cn*(B^2+G^2):=by
    have hlm:=Q3 h1 (by positivity:0<=lam/2);dsimp[Cn] at hS ⊢;linarith only [hlm,u2,hw,hS]
   calc ∫ z,(χ z)^2*(dq j h (dwN i) z)^2
       = (2/lam)*((lam/2)*∫ z,(χ z)^2*(dq j h (dwN i) z)^2):=by field_simp [KX hlam]
     _<=(2/lam)*(ε N*Ch+Cn*(B^2+G^2)):=Q3 hP (by positivity)
  have hd:∫ z,(dq j h (λ x=>χ x*dwN i x) z)^2 ≤
   2*(∫ z,(χ z)^2*(dq j h (dwN i) z)^2)+2*Mdχ^2*B^2:=by
   have u3:Integrable (λ z=>(χ z)^2*(dq j h (dwN i) z)^2):=by
    have hc:Continuous (dq j h (dwN i)):=by unfold dq;exact (((h3 i).comp (continuous_id.add Qk)).sub (h3 i)).div_const _
    exact ((hχ_cd.continuous.pow 2).mul (hc.pow 2)).integrable_of_hasCompactSupport (Z2 hχ_cs.isCompact λ z hz=>by by_contra hn;exact hz (by simp[Q0 hn]))
   have u4:Integrable (λ z=>(dwN i (z+h • xe j))^2):=(((h3 i).pow 2).integrable_of_hasCompactSupport (xE (hs i) _ λ z h0=>by simp[h0])).comp_add_right _
   calc ∫ z,(dq j h (λ x=>χ x*dwN i x) z)^2
       <= ∫ z,(2*((χ z)^2*(dq j h (dwN i) z)^2)+2*Mdχ^2*(dwN i (z+h • xe j))^2):=
         QA (Qd _ λ _=>Q4 _) ((u3.const_mul 2).add (u4.const_mul _)) (Qd _ λ z=>by
             dsimp only;have hT:dq j h (λ x=>χ x*dwN i x) z =
              χ z*dq j h (dwN i) z+dq j h χ z*dwN i (z+h • xe j):=by
              unfold dq;ring
             rw[hT];have u5:(χ z*dq j h (dwN i) z+dq j h χ z*dwN i (z+h • xe j))^2 ≤
              2*(χ z*dq j h (dwN i) z)^2+2*(dq j h χ z*dwN i (z+h • xe j))^2:=by
              nlinarith only [Q4 (χ z*dq j h (dwN i) z-dq j h χ z*dwN i (z+h • xe j))]
             have hdqχ : |dq j h χ z| <= Mdχ:=qw j h9 (hχ_cd.of_le (by norm_num)) z λ t _=>hχ_d_bdd _ j
             have u0:(dq j h χ z)^2<=Mdχ^2:=by
              have:=Xj (by linarith only [QI (dq j h χ z),hdqχ]) hdqχ
              simpa[KF] using this
             have ht2:=j7 u0 (Q4 (dwN i (z+h • xe j)));rw[QG,QG] at u5
             linarith only [u5,ht2])
     _=2*(∫ z,(χ z)^2*(dq j h (dwN i) z)^2)+2*Mdχ^2*∫ z,(dwN i z)^2:=by rw[Qy (u3.const_mul 2) (u4.const_mul _),Qa,Qa,Kb (λ z=>(dwN i z)^2) (h • xe j)]
     _<=2*(∫ z,(χ z)^2*(dq j h (dwN i) z)^2)+2*Mdχ^2*B^2:=by
      have hY:∫ z,(dwN i z)^2<=B^2:=by
       have h1:=Zf (f:=λ p=>∫ z,(dwN p z)^2)
        (λ _ _=>Qi λ _=>Q4 _) (Qh i)
       have h0:0 <= ∫ z,(w N z)^2:=Qi λ z=>Q4 (w N z);linarith only [h1,h8 N,h0]
      have hm:=Q3 hY (by positivity:0<=2*Mdχ^2);linarith only [hm]
  have h2G:=Q3 hJ (by norm_num:(0:O)<=2);have h4:2*((2/lam)*(ε N*Ch+Cn*(B^2+G^2)))+2*Mdχ^2*B^2 =
   (4/lam)*(ε N*Ch)+Msq:=by dsimp[Msq];ring
  linarith only [hd,h2G,h4]
 have hN:∀ F:Finset (xL d),∑ n ∈ F,‖(jk ((2*Zp*h*(n j:O):O)*Zi)-1)/(h:X)‖^2 *
   ‖wd i n‖^2<=Msq:=λ F=>by
  let sym:xL d->O:=λ n => ‖(jk ((2*Zp*h*(n j:O):O)*Zi)-1)/(h:X)‖^2;have hQ:Tendsto (λ N=>∑ n ∈ F,sym n * ‖xl (λ z=>(χ z*fderiv O (w N) z (xe i):X)) n‖^2)
   atTop (𝓝 (∑ n ∈ F,sym n*‖wd i n‖^2)):=
   QK F λ n _=>((hx i n).norm.pow 2).const_mul (sym n)
  have hR:Tendsto (λ N=>(4/lam)*(ε N*Ch)+Msq) atTop (𝓝 Msq):=by simpa using ((hε_lim.mul_const Ch).const_mul (4/lam)).add_const Msq
  refine XA hQ hR (K5 λ N=>?_);have hg:Continuous (λ z=>χ z*fderiv O (w N) z (xe i)):=hχ_cd.continuous.mul (((ha N).continuous_fderiv (by simp)).clm_apply Qk);have hA:=hsupp_χ (λ z=>χ z*fderiv O (w N) z (xe i))
   (λ z hz=>by simp[Q0 hz])
  have hp:=kp j hδ h9 h5 hg hA;have h6:(λ z:xH d=>(χ z*fderiv O (w N) z (xe i):X)) =
   λ z:xH d=>((χ z*fderiv O (w N) z (xe i):O):X):=by
   funext z;exact (WK _ _).symm
  have hi:Summable (λ n:xL d=>sym n * ‖xl (λ z=>(χ z*fderiv O (w N) z (xe i):X)) n‖^2):=by
   have hM:Continuous (λ z=>(dq j h (λ x=>χ x*fderiv O (w N) x (xe i)) z:X)):=Ze.comp (by unfold dq;exact ((hg.comp (continuous_id.add Qk)).sub hg).div_const _);exact (kO hM).1.congr λ n=>by have hV:=wS j hδ h9 h5 hg hA n;dsimp only[xm] at hV;rw[hV,Qp,QG,<-h6]
  rw[h6] at hi;dsimp only;rw[h6];exact ((hi.sum_le_tsum F λ _ _=>Q5 (Q4 _) (Q4 _)).trans_eq hp).trans (hL N)
 have hU:Summable (λ n:xL d =>
  ‖(jk ((2*Zp*h*(n j:O):O)*Zi)-1)/(h:X)‖^2*‖wd i n‖^2):=
  Ke (λ _=>Q5 (Q4 _) (Q4 _)) hN
 exact ⟨hU,(hU.tsum_le_of_sum_le hN).trans_eq (Qj he).symm⟩
end
noncomputable section
def xI {d:ℕ}(s:ℕ) (u:xL d->X):O:=∑' n:xL d,xi n^s*‖u n‖^2
abbrev xz {d:ℕ}(s:ℕ) (f:xH d->O) (n:xL d):O:=xi n^s*‖xm f n‖^2
lemma wu {d:ℕ}(s:ℕ) (u:xL d->X):0<=xI s u:=K8 λ n=>Q5 (Qt (wF n).le s) (Q4 _)
lemma qN {d:ℕ}(s:ℕ) {u:xL d->X}(h0:Summable (λ n:xL d=>xi n^s*‖u n‖^2)) (hj:∀ j:Fin d,Summable (λ n:xL d=>xi n^s*(2*Zp*(n j:O))^2*‖u n‖^2)):Summable (λ n:xL d=>xi n^(s+1)*‖u n‖^2) ∧ xI (s+1) u=xI s u+∑ j:Fin d,∑' n:xL d,xi n^s*(2*Zp*(n j:O))^2*‖u n‖^2:=by
 have h1:∀ n:xL d,xi n^(s+1)*‖u n‖^2 =
  xi n^s*‖u n‖^2+∑ j:Fin d,xi n^s*(2*Zp*(n j:O))^2*‖u n‖^2:=λ n=>by
  rw[X5];unfold xi;rw[Wx,mul_one,Xg,Ql,Qr]
 have hs:Summable (λ n:xL d=>xi n^(s+1)*‖u n‖^2):=(h0.add (XK λ j _=>hj j)).congr λ n=>(h1 n).symm;refine ⟨hs,?_⟩;unfold xI;simp_rw[h1];rw[h0.tsum_add (XK λ j _=>hj j),Wf λ j _=>hj j]
lemma k9 {d:ℕ}(ℓ:Fin d) {r:O}{a:Fin d->Fin d->xH d->O}{c g w φ:xH d->O}(ha_cd:∀ i k,ContDiff O 1 (a i k)) (h0:Continuous c) (h3:Continuous g) (h4:ContDiff O 2 w) (hφ_cd:ContDiff O 2 φ) (hφ_cs:Q1 φ):(∫ z,((∑ i:Fin d,∑ k:Fin d,a i k (z+r • xe ℓ)*fderiv O (dq ℓ r w) z (xe i)*fderiv O φ z (xe k)) + c (z+r • xe ℓ)*dq ℓ r w z*φ z - dq ℓ r g z*φ z + (∑ i:Fin d,∑ k:Fin d,dq ℓ r (a i k) z*fderiv O w z (xe i)*fderiv O φ z (xe k)) + dq ℓ r c z*w z*φ z)) = ∫ z,((∑ i:Fin d,∑ k:Fin d,a i k z*fderiv O w z (xe i)*fderiv O (λ x=>-dq ℓ (-r) φ x) z (xe k)) + c z*w z*(-dq ℓ (-r) φ z) - g z*(-dq ℓ (-r) φ z)):=by
 let dw:Fin d->xH d->O:=λ i z=>fderiv O w z (xe i);let dφ:Fin d->xH d->O:=λ k z=>fderiv O φ z (xe k);have h5:∀ i,Continuous (dw i):=λ i=>(wT h4 _);have hdφ_cont:∀ k,Continuous (dφ k):=λ k=>(hφ_cd.continuous_fderiv (by simp)).clm_apply Qk;have hdφ_cs:∀ k,Q1 (dφ k):=λ k=>qm k hφ_cs
 have hg:∀ i k:Fin d,∫ z,(a i k (z+r • xe ℓ)*fderiv O (dq ℓ r w) z (xe i)*dφ k z +
   dq ℓ r (a i k) z*dw i z*dφ k z) =
  ∫ z,a i k z*dw i z*fderiv O (λ x=>-dq ℓ (-r) φ x) z (xe k):=λ i k=>by
  have hk:∀ z,a i k (z+r • xe ℓ)*fderiv O (dq ℓ r w) z (xe i)*dφ k z +dq ℓ r (a i k) z*dw i z*dφ k z =
   dq ℓ r (λ x=>a i k x*dw i x) z*dφ k z:=λ z=>by
   rw[w3 ℓ i r (h4.of_le (by norm_num)) z,xq];dsimp[dw];ring
  simp_rw[hk];have h9:Continuous (λ z=>a i k z*dw i z):=(ha_cd i k).continuous.mul (h5 i);have he:=xs ℓ r
   (qV (h9.comp (continuous_id.add y9)) (hdφ_cont k) (hdφ_cs k)) (qV h9 (hdφ_cont k) (hdφ_cs k))
  rw[show ∫ z,dq ℓ r (λ x=>a i k x*dw i x) z*dφ k z =
   -∫ z,(a i k z*dw i z)*dq ℓ (-r) (dφ k) z by linarith only [he],<-Xf]
  refine Qb (Qd _ λ z=>?_)
  have hd:fderiv O (λ x=>-dq ℓ (-r) φ x) z (xe k)=-dq ℓ (-r) (dφ k) z:=by
   have h1:ContDiff O 1 (dq ℓ (-r) φ):=by unfold dq;exact (((hφ_cd.comp (contDiff_id.add Qo)).sub hφ_cd).div_const _).of_le (by norm_num)
   change fderiv O (-dq ℓ (-r) φ) z (xe k)=_;rw[((xc h1 z).neg).fderiv,Jc,w3 ℓ k (-r) (hφ_cd.of_le (by norm_num)) z]
  dsimp only;rw[hd];ring
 have hcw:∫ z,(c (z+r • xe ℓ)*dq ℓ r w z*φ z+dq ℓ r c z*w z*φ z) =
  ∫ z,c z*w z*(-dq ℓ (-r) φ z):=by
  have hk:∀ z,c (z+r • xe ℓ)*dq ℓ r w z*φ z+dq ℓ r c z*w z*φ z =
   dq ℓ r (λ x=>c x*w x) z*φ z:=λ z=>by rw[xq];ring
  simp_rw[hk];have h7:Continuous (λ z=>c z*w z):=h0.mul h4.continuous;have he:=xs ℓ r
   (qV (h7.comp (continuous_id.add y9)) hφ_cd.continuous hφ_cs) (qV h7 hφ_cd.continuous hφ_cs)
  rw[show ∫ z,dq ℓ r (λ x=>c x*w x) z*φ z=-∫ z,(c z*w z)*dq ℓ (-r) φ z by linarith only [he],<-Xf];exact Qb (Qd _ λ z=>by ring)
 have hcg:∫ z,-(dq ℓ r g z*φ z)=∫ z,-(g z*(-dq ℓ (-r) φ z)):=by
  have he:=xs ℓ r
   (qV (h3.comp (continuous_id.add y9)) hφ_cd.continuous hφ_cs) (qV h3 hφ_cd.continuous hφ_cs)
  rw[Xf,Xf];have h1 : -∫ z,dq ℓ r g z*φ z=∫ z,g z*dq ℓ (-r) φ z:=he.symm;rw[h1,<-Xf];exact Qb (Qd _ λ z=>by ring)
 have ha:∀ i k,Integrable (λ z =>
  a i k (z+r • xe ℓ)*fderiv O (dq ℓ r w) z (xe i)*dφ k z +dq ℓ r (a i k) z*dw i z*dφ k z):=λ i k=>by
  have h1:Continuous (λ z=>a i k (z+r • xe ℓ)*fderiv O (dq ℓ r w) z (xe i)):=
   ((ha_cd i k).continuous.comp (continuous_id.add y9)).mul (by
     have:ContDiff O 1 (dq ℓ r w):=by unfold dq;exact (((h4.comp (contDiff_id.add Qo)).sub h4).div_const _).of_le (by norm_num)
     exact (wT this _))
  have h2:Continuous (λ z=>dq ℓ r (a i k) z*dw i z):=((show Continuous (dq ℓ r (a i k)) by unfold dq;exact (((ha_cd i k).continuous.comp (continuous_id.add Qk)).sub (ha_cd i k).continuous).div_const _)).mul (h5 i);exact (qV h1 (hdφ_cont k) (hdφ_cs k)).add (qV h2 (hdφ_cont k) (hdφ_cs k))
 have hf:Integrable (λ z=>c (z+r • xe ℓ)*dq ℓ r w z*φ z+dq ℓ r c z*w z*φ z):=by
  have h1:Continuous (λ z=>c (z+r • xe ℓ)*dq ℓ r w z):=(h0.comp (continuous_id.add Qk)).mul (show Continuous (dq ℓ r w) by unfold dq;exact ((h4.continuous.comp (continuous_id.add Qk)).sub h4.continuous).div_const _);have h2:Continuous (λ z=>dq ℓ r c z*w z):=(show Continuous (dq ℓ r c) by unfold dq;exact ((h0.comp (continuous_id.add Qk)).sub h0).div_const _).mul h4.continuous;exact (qV h1 hφ_cd.continuous hφ_cs).add (qV h2 hφ_cd.continuous hφ_cs)
 have hj:Integrable (λ z=>-(dq ℓ r g z*φ z)):=
  (qV (by unfold dq;exact ((h3.comp (continuous_id.add Qk)).sub h3).div_const _)
   hφ_cd.continuous hφ_cs).neg
 have hL:(∫ z,((∑ i:Fin d,∑ k:Fin d,a i k (z+r • xe ℓ)*fderiv O (dq ℓ r w) z (xe i)*dφ k z) +
  c (z+r • xe ℓ)*dq ℓ r w z*φ z-dq ℓ r g z*φ z +(∑ i:Fin d,∑ k:Fin d,dq ℓ r (a i k) z*dw i z*dφ k z) +
  dq ℓ r c z*w z*φ z))=(∑ i:Fin d,∑ k:Fin d,∫ z,(a i k (z+r • xe ℓ)*fderiv O (dq ℓ r w) z (xe i)*dφ k z +dq ℓ r (a i k) z*dw i z*dφ k z)) + (∫ z,(c (z+r • xe ℓ)*dq ℓ r w z*φ z+dq ℓ r c z*w z*φ z)) +(∫ z,-(dq ℓ r g z*φ z)):=by
  have hh:(λ z=>(∑ i:Fin d,∑ k:Fin d,a i k (z+r • xe ℓ)*fderiv O (dq ℓ r w) z (xe i)*dφ k z) +
   c (z+r • xe ℓ)*dq ℓ r w z*φ z-dq ℓ r g z*φ z +(∑ i:Fin d,∑ k:Fin d,dq ℓ r (a i k) z*dw i z*dφ k z) +
   dq ℓ r c z*w z*φ z) =
   λ z=>((∑ i:Fin d,∑ k:Fin d,(a i k (z+r • xe ℓ)*fderiv O (dq ℓ r w) z (xe i)*dφ k z +
     dq ℓ r (a i k) z*dw i z*dφ k z)) +
   (c (z+r • xe ℓ)*dq ℓ r w z*φ z+dq ℓ r c z*w z*φ z)) +(-(dq ℓ r g z*φ z)):=by
   funext z;simp_rw[Qz];ring
  have hc:=Qx (μ:=(volume:Measure (xH d))) Finset.univ
   λ i (_:i ∈ Finset.univ)=>Qx (μ:=(volume:Measure (xH d))) Finset.univ
    λ k (_:k ∈ Finset.univ)=>ha i k
  rw[hh,Qy (f:=λ z=>(∑ i:Fin d,∑ k:Fin d,(a i k (z+r • xe ℓ)*fderiv O (dq ℓ r w) z (xe i)*dφ k z +
    dq ℓ r (a i k) z*dw i z*dφ k z)) +
   (c (z+r • xe ℓ)*dq ℓ r w z*φ z+dq ℓ r c z*w z*φ z)) (hc.add hf) hj,Qy (f:=λ z=>∑ i:Fin d,∑ k:Fin d,(a i k (z+r • xe ℓ)*fderiv O (dq ℓ r w) z (xe i)*dφ k z +dq ℓ r (a i k) z*dw i z*dφ k z)) hc hf,
   Ku _ λ i _=>Qx _ λ k _=>ha i k]
  congr 1;congr 1;exact yp rfl λ i _=>Ku _ λ k _=>ha i k
 have h6:∀ i k,Integrable (λ z =>
  a i k z*dw i z*fderiv O (λ x=>-dq ℓ (-r) φ x) z (xe k)):=λ i k=>by
  have hdφr_cs:Q1 (λ z=>fderiv O (λ x=>-dq ℓ (-r) φ x) z (xe k)):=
   qm k (Z2 ((hφ_cs.isCompact.image (continuous_id.add (y9:Continuous λ _:xH d=>r • xe ℓ))).union hφ_cs.isCompact)
    λ z hz=>by
     by_contra hn;apply hz
     have h1:z ∉ tsupport φ:=λ hm=>hn (Or.inr hm);have h2:z-r • xe ℓ ∉ tsupport φ:=λ hm => hn (Or.inl ⟨z-r • xe ℓ,hm,Kz _ _⟩);change -dq ℓ (-r) φ z=0;rw[wA,dq]
     rw[Kz,Q0 h1,Q0 h2];ring)
  have hdφr_c:Continuous (λ z=>fderiv O (λ x=>-dq ℓ (-r) φ x) z (xe k)):=by
   have h1:ContDiff O 1 (dq ℓ (-r) φ):=by unfold dq;exact (((hφ_cd.comp (contDiff_id.add Qo)).sub hφ_cd).div_const _).of_le (by norm_num)
   exact (wT h1.neg _)
  exact qV ((ha_cd i k).continuous.mul (h5 i)) hdφr_c hdφr_cs
 have hφr_cs:Q1 (λ z=>-dq ℓ (-r) φ z):=
  Z2 ((hφ_cs.isCompact.image (continuous_id.add (y9:Continuous λ _:xH d=>r • xe ℓ))).union hφ_cs.isCompact)
   λ z hz=>by
    by_contra hn;apply hz
    have h1:z ∉ tsupport φ:=λ hm=>hn (Or.inr hm);have h2:z-r • xe ℓ ∉ tsupport φ:=λ hm => hn (Or.inl ⟨z-r • xe ℓ,hm,Kz _ _⟩);change -dq ℓ (-r) φ z=0;rw[wA,dq];rw[Kz,Q0 h1,Q0 h2];ring
 have hφr_c:Continuous (λ z=>-dq ℓ (-r) φ z):=by unfold dq;exact (((hφ_cd.continuous.comp (continuous_id.add Qk)).sub hφ_cd.continuous).div_const _).neg
 have hR:∫ z,((∑ i:Fin d,∑ k:Fin d,a i k z*dw i z*fderiv O (λ x=>-dq ℓ (-r) φ x) z (xe k)) +
  c z*w z*(-dq ℓ (-r) φ z)-g z*(-dq ℓ (-r) φ z))=(∑ i:Fin d,∑ k:Fin d,∫ z,a i k z*dw i z*fderiv O (λ x=>-dq ℓ (-r) φ x) z (xe k)) +(∫ z,c z*w z*(-dq ℓ (-r) φ z)) + (∫ z,-(g z*(-dq ℓ (-r) φ z))):=by
  have hh:(λ z=>(∑ i:Fin d,∑ k:Fin d,a i k z*dw i z*fderiv O (λ x=>-dq ℓ (-r) φ x) z (xe k)) +
   c z*w z*(-dq ℓ (-r) φ z)-g z*(-dq ℓ (-r) φ z)) =
   λ z=>((∑ i:Fin d,∑ k:Fin d,a i k z*dw i z*fderiv O (λ x=>-dq ℓ (-r) φ x) z (xe k)) +
   c z*w z*(-dq ℓ (-r) φ z))+(-(g z*(-dq ℓ (-r) φ z))):=by funext z;ring
  have h8:=Qx (μ:=(volume:Measure (xH d))) Finset.univ
   λ i (_:i ∈ Finset.univ)=>Qx (μ:=(volume:Measure (xH d))) Finset.univ
    λ k (_:k ∈ Finset.univ)=>h6 i k
  have hb:Integrable (λ z=>c z*w z*(-dq ℓ (-r) φ z)) volume:=qV (h0.mul h4.continuous) hφr_c hφr_cs;have hi:Integrable (λ z=>-(g z*(-dq ℓ (-r) φ z))):=(qV h3 hφr_c hφr_cs).neg
  rw[hh,Qy (f:=λ z=>(∑ i:Fin d,∑ k:Fin d,a i k z*dw i z*fderiv O (λ x=>-dq ℓ (-r) φ x) z (xe k)) +
   c z*w z*(-dq ℓ (-r) φ z)) (h8.add hb) hi,Qy (f:=λ z=>∑ i:Fin d,∑ k:Fin d,
    a i k z*dw i z*fderiv O (λ x=>-dq ℓ (-r) φ x) z (xe k))
    h8 hb,
   Ku _ λ i _=>Qx _ λ k _=>h6 i k]
  congr 1;congr 1;exact yp rfl λ i _=>Ku _ λ k _=>h6 i k
 rw[hL,hR,hcw,hcg];congr 1;congr 1;exact yp rfl λ i _=>yp rfl λ k _=>hg i k
lemma wa {d:ℕ}(ℓ:Fin d) {r:O}(hr:r ≠ 0) {φ:xH d->O}(hφ_cd:ContDiff O 2 φ) (hφ_cs:Q1 φ):Z9 ((∫ z,(-dq ℓ (-r) φ z)^2) + ∑ k:Fin d,∫ z,(fderiv O (λ x=>-dq ℓ (-r) φ x) z (xe k))^2) ≤ (2/|r|)*Z9 ((∫ z,(φ z)^2) + ∑ k:Fin d,∫ z,(fderiv O φ z (xe k))^2):=by
 have h1:∫ z,(-dq ℓ (-r) φ z)^2<=(4/r^2)*∫ z,(φ z)^2:=by
  have h4:(λ z=>(-dq ℓ (-r) φ z)^2)=λ z=>(dq ℓ (-r) φ z)^2:=by funext z;ring
  rw[h4]
  have:=w7 ℓ (neg_ne_zero.mpr hr) hφ_cd.continuous hφ_cs
  rwa[neg_sq] at this
 have h2:∀ k:Fin d,∫ z,(fderiv O (λ x=>-dq ℓ (-r) φ x) z (xe k))^2 ≤
  (4/r^2)*∫ z,(fderiv O φ z (xe k))^2:=λ k=>by
  have h4:(λ z=>(fderiv O (λ x=>-dq ℓ (-r) φ x) z (xe k))^2) =
   λ z=>(dq ℓ (-r) (λ x=>fderiv O φ x (xe k)) z)^2:=by
   funext z;have h3:ContDiff O 1 (dq ℓ (-r) φ):=by unfold dq;exact (((hφ_cd.comp (contDiff_id.add Qo)).sub hφ_cd).div_const _).of_le (by norm_num)
   change (fderiv O (-dq ℓ (-r) φ) z (xe k))^2=_;rw[((xc h3 z).neg).fderiv,Jc,w3 ℓ k (-r) (hφ_cd.of_le (by norm_num)) z];ring
  rw[h4]
  have:=w7 ℓ (neg_ne_zero.mpr hr) ((hφ_cd.continuous_fderiv (by simp)).clm_apply Qk) (qm k hφ_cs)
  rwa[neg_sq] at this
 have h5:(∫ z,(-dq ℓ (-r) φ z)^2) +∑ k:Fin d,∫ z,(fderiv O (λ x=>-dq ℓ (-r) φ x) z (xe k))^2 ≤
  (2/|r|)^2*((∫ z,(φ z)^2)+∑ k:Fin d,∫ z,(fderiv O φ z (xe k))^2):=by
  have h0:(2/|r|)^2=4/r^2:=by rw[div_pow,KF];norm_num
  rw[h0,Wx,Ql];exact KM h1 (yq λ k _=>h2 k)
 calc Real.sqrt ((∫ z,(-dq ℓ (-r) φ z)^2) +∑ k:Fin d,∫ z,(fderiv O (λ x=>-dq ℓ (-r) φ x) z (xe k))^2)
     ≤ Real.sqrt ((2/|r|)^2*((∫ z,(φ z)^2) +∑ k:Fin d,∫ z,(fderiv O φ z (xe k))^2)):=QQ h5
   _=(2/|r|)*Real.sqrt ((∫ z,(φ z)^2) +∑ k:Fin d,∫ z,(fderiv O φ z (xe k))^2):=by rw[Real.sqrt_mul (Q4 _),Real.sqrt_sq (by positivity)]
lemma qJ {d:ℕ}(s:ℕ) {u:xL d->X}{δ M:O}(hδ:0 < δ) (hM:0 ≤ M) (h0:Summable (λ n:xL d=>xi n^s*‖u n‖^2)) (hbd:∀ ℓ:Fin d,∀ r ∈ Ioo (0:O) δ,Summable (λ n:xL d => xi n^s*‖(jk ((2*Zp*r*(n ℓ:O):O)*Zi)-1)/(r:X)‖^2 * ‖u n‖^2) ∧ ∑' n:xL d,xi n^s*‖(jk ((2*Zp*r*(n ℓ:O):O)*Zi)-1)/(r:X)‖^2 * ‖u n‖^2 ≤ M^2):Summable (λ n:xL d=>xi n^(s+1)*‖u n‖^2) ∧ xI (s+1) u ≤ xI s u+(d:O)*M^2:=by
 let v:xL d->X:=λ n=>((Z9 (xi n)^s:O):X)*u n
 have h4:∀ n:xL d,‖v n‖^2=xi n^s*‖u n‖^2:=λ n=>by
  simp only[v,Qp,Yc,Qg,Qn (Qm _),QG];congr 1;rw[<-Kh,Kr s 2,Kh,Qj (wF n).le]
 have h1:∀ ℓ:Fin d,Summable (λ n:xL d=>xi n^s*(2*Zp*(n ℓ:O))^2*‖u n‖^2) ∧
  ∑' n:xL d,xi n^s*(2*Zp*(n ℓ:O))^2*‖u n‖^2 ≤ M^2:=λ ℓ=>by
  have h:=qb ℓ hδ hM (u:=v) λ r hr=>by
   have ⟨hs,hle⟩:=hbd ℓ r hr
   have heq:(λ n:xL d =>
    ‖(jk ((2*Zp*r*(n ℓ:O):O)*Zi)-1)/(r:X)‖^2*‖v n‖^2) =
    λ n=>xi n^s * ‖(jk ((2*Zp*r*(n ℓ:O):O)*Zi)-1)/(r:X)‖^2*‖u n‖^2:=by
    funext n;rw[h4 n];ring
   rw[heq];exact ⟨hs,hle⟩
  have h3:(λ n:xL d=>(2*Zp*(n ℓ:O))^2*‖v n‖^2) =
   λ n=>xi n^s*(2*Zp*(n ℓ:O))^2*‖u n‖^2:=by
   funext n;rw[h4 n];ring
  rwa[h3] at h
 obtain ⟨hs,h2⟩:=qN s h0 λ ℓ=>(h1 ℓ).1;refine ⟨hs,?_⟩;rw[h2];have hsum_le:∑ ℓ:Fin d,∑' n:xL d,xi n^s*(2*Zp*(n ℓ:O))^2*‖u n‖^2 ≤
  (d:O)*M^2:=by
  calc ∑ ℓ:Fin d,∑' n:xL d,xi n^s*(2*Zp*(n ℓ:O))^2*‖u n‖^2
      ≤ ∑ _ℓ:Fin d,M^2:=yq λ ℓ _=>(h1 ℓ).2
    _=(d:O)*M^2:=by simp
 linarith
end
noncomputable section
lemma kv {d:ℕ}(s:ℕ) {b:xH d->X}(hb:z0 b) (h4:Q1 b) (h3:tsupport b ⊆ x9 d):∃ C:O,0 ≤ C ∧ ∀ w:xH d->X,Continuous w->Summable (λ n:xL d=>xi n^s*‖xl w n‖^2)->Summable (λ n:xL d=>xi n^s*‖xl (λ z=>b z*w z) n‖^2) ∧ xI s (xl (λ z=>b z*w z)) ≤ C*xI s (xl w):=by
 have h2:Summable (λ m:xL d=>Z9 (xi m)^s*‖xl b m‖):=kf hb h4 h3 s;let C:O:=(Z9 2^s*∑' m:xL d,Z9 (xi m)^s*‖xl b m‖)^2;refine ⟨C,Q4 _,λ w hw_c hw_s=>?_⟩;have h0:∀ (x:X) (n:xL d),(Real.sqrt (xi n)^s*‖x‖)^2=xi n^s*‖x‖^2:=λ x n=>by rw[QG,<-Kh,Kr s 2,Kh,Qj (wF n).le]
 have hy:=kz s h2 (hw_s.congr λ n=>(h0 _ n).symm);have h1:∀ n:xL d,xl (λ z=>b z*w z) n =
  ∑' m:xL d,xl b (n-m)*xl w m:=
  λ n=>kn hb h4 h3 hw_c n
 refine ⟨hy.2.1.congr λ n=>by rw[h0,<-h1 n],?_⟩
 unfold xI
 calc ∑' n:xL d,xi n^s*‖xl (λ z=>b z*w z) n‖^2
     = ∑' n:xL d,(Z9 (xi n)^s*‖∑' m:xL d,xl b (n-m)*xl w m‖)^2:=QV λ n=>by rw[h1 n,<-h0]
   _ ≤ C*∑' m:xL d,(Z9 (xi m)^s*‖xl w m‖)^2:=hy.2.2
   _=C*∑' m:xL d,xi m^s*‖xl w m‖^2:=by congr 1;exact QV λ m=>h0 _ m
lemma qG {d:ℕ}(s:ℕ) {b:xH d->O}(hb:z0 b) (hcs:Q1 b) (h3:tsupport b ⊆ x9 d):∃ C:O,0 ≤ C ∧ ∀ w:xH d->O,Continuous w->Summable (λ n:xL d=>xz s w n)->Summable (λ n:xL d=>xz s (λ z=>b z*w z) n) ∧ xI s (xm (λ z=>b z*w z)) ≤ C*xI s (xm w):=by
 have hbC:z0 (λ z=>(b z:X)):=xv hb;have h2:Q1 (λ z=>(b z:X)):=hcs.comp_left Ky;have h1:tsupport (λ z=>(b z:X)) ⊆ x9 d:=(Qq λ z hz=>by by_contra hn;exact hz (by simp[Za hn])).trans h3
 obtain ⟨C,h0,hC⟩:=kv s hbC h2 h1;refine ⟨C,h0,λ w hw_c hw_s=>?_⟩;have h:=hC (λ z=>(w z:X)) (Ze.comp hw_c) hw_s;have heq:(λ z:xH d=>((b z:X)*(w z:X)))=λ z=>((b z*w z:O):X):=by funext z;exact (WK _ _).symm
 rwa[heq] at h
lemma qR {d:ℕ}(s:ℕ) (j:Fin d) {w:xH d->O}(h3:ContDiff O 1 w) (h5:tsupport w ⊆ x9 d) (hs:Summable (λ n:xL d=>xz (s+1) w n)):Summable (λ n:xL d=>xi n^s*‖xl (λ z=>(fderiv O w z (xe j):X)) n‖^2) ∧ xI s (xl (λ z=>(fderiv O w z (xe j):X)))<=xI (s+1) (xm w):=by
 have hwC:ContDiff O 1 (λ z=>(w z:X)):=xv h3
 have h7:∀ z:xH d,((w (Function.update z j 0):O):X)=(w (Function.update z j 1):X):=λ z=>by
  have h0:Function.update z j 0 ∉ x9 d:=λ hm=>(lt_irrefl 0) (by simpa using (hm j trivial).1);have h1:Function.update z j 1 ∉ x9 d:=λ hm=>(lt_irrefl 1) (by simpa using (hm j trivial).2);rw[Q0 (λ hm=>h0 (h5 hm)),Q0 (λ hm=>h1 (h5 hm))]
 have h4:∀ z:xH d,fderiv O (λ x=>(w x:X)) z (xe j)=(fderiv O w z (xe j):X):=λ z=>by
  have:=(xt (xc h3 z)).fderiv
  change (fderiv O (Complex.ofRealCLM ∘ w) z) (xe j)=_;rw[this];rfl
 have h8:∀ n:xL d,‖xl (λ z=>(fderiv O w z (xe j):X)) n‖^2 =
   (2*Zp*(n j:O))^2*‖xm w n‖^2:=λ n=>by
  have h:=wn j n hwC h7;simp_rw[h4] at h
  rw[h,Qp,QG,Qp,Qp,Qp,KC,Qg,KQ,Kw,
   Qn j9,mul_one,QG,QG,KF]
  ring
 have ⟨h0,hj,heq⟩:=kR s hs;refine ⟨(hj j).congr λ n=>by rw[h8 n];ring,?_⟩
 unfold xI;have h2:∑' n:xL d,xi n^s*‖xl (λ z=>(fderiv O w z (xe j):X)) n‖^2 =
  ∑' n:xL d,xi n^s*(2*Zp*(n j:O))^2*‖xm w n‖^2:=
  QV λ n=>by rw[h8 n];ring
 rw[h2,heq];have h6:∑' n:xL d,xi n^s*(2*Zp*(n j:O))^2*‖xm w n‖^2 ≤
  ∑ k:Fin d,∑' n:xL d,xi n^s*(2*Zp*(n k:O))^2*‖xm w n‖^2:=
  Zf (f:=λ k:Fin d=>∑' n:xL d,xi n^s*(2*Zp*(n k:O))^2*‖xm w n‖^2) (λ k _=>K8 λ n => Q5 (Q5 (Qt (wF n).le s) (Q4 _)) (Q4 _)) (Qh j)
 have hnn:0 ≤ ∑' n:xL d,xz s w n:=K8 λ n=>Q5 (Qt (wF n).le s) (Q4 _);linarith only [h6,hnn]
lemma k1 {d:ℕ}{w:xH d->O}(h4:ContDiff O 1 w) (h6:tsupport w ⊆ x9 d):Summable (λ n:xL d=>xz 1 w n) ∧ xI 1 (xm w)=(∫ z,(w z)^2)+∑ j:Fin d,∫ z,(fderiv O w z (xe j))^2:=by
 have hi:ContDiff O 1 (λ z=>(w z:X)):=xv h4
 have hd:∀ j:Fin d,∀ z:xH d,((w (Function.update z j 0):O):X)=(w (Function.update z j 1):X):=
  λ j z=>by
   have h0:Function.update z j 0 ∉ x9 d:=λ hm=>(lt_irrefl 0) (by simpa using (hm j trivial).1);have h1:Function.update z j 1 ∉ x9 d:=λ hm=>(lt_irrefl 1) (by simpa using (hm j trivial).2);rw[Q0 (λ hm=>h0 (h6 hm)),Q0 (λ hm=>h1 (h6 hm))]
 have h2:∀ (f:xH d->O),tsupport f ⊆ x9 d →∫ z in x4 d,‖(f z:X)‖^2=∫ z,(f z)^2:=λ f hf=>by
  have ha:∀ z:xH d,‖(f z:X)‖^2=(f z)^2:=λ z=>by rw[Qg,QJ,KF]
  simp_rw[ha];rw[<-QC (K1 λ _=>QM)];refine Qb (Qd _ λ z=>?_)
  by_cases hz:z ∈ x4 d
  · simp[hz]
  · rw[Set.indicator_of_notMem hz]
    have hno:z ∉ x9 d:=λ ho=>hz λ k _=>Kx (ho k trivial);simp[Q0 (λ hm=>hno (hf hm))]
 have he:=kO hi.continuous;have hb:Summable (λ n:xL d=>xz 0 w n):=by simpa[xz,xm] using he.1
 have h8:xI 0 (xm w)=∫ z,(w z)^2:=by unfold xI;simp only[X4,QW];rw[he.2,h2 w h6]
 have h3:∀ j:Fin d,Summable (λ n:xL d=>xi n^0*(2*Zp*(n j:O))^2*‖xm w n‖^2) ∧
  ∑' n:xL d,xi n^0*(2*Zp*(n j:O))^2*‖xm w n‖^2 =
   ∫ z,(fderiv O w z (xe j))^2:=λ j=>by
  have h7:∀ z:xH d,fderiv O (λ x=>(w x:X)) z (xe j)=(fderiv O w z (xe j):X):=λ z=>by
   have:=(xt (xc h4 z)).fderiv
   change (fderiv O (Complex.ofRealCLM ∘ w) z) (xe j)=_;rw[this];rfl
  have hh:∀ n:xL d,‖xl (λ z=>(fderiv O w z (xe j):X)) n‖^2 =
    xi n^0*(2*Zp*(n j:O))^2*‖xm w n‖^2:=λ n=>by
   have h:=wn j n hi (hd j);simp_rw[h7] at h
   rw[h,Qp,QG,Qp,Qp,Qp,KC,Qg,KQ,Kw,
    Qn Real.pi_pos.le,mul_one,QG,QG,KF,X4,QW];ring
  have h9:Continuous (λ z=>(fderiv O w z (xe j):X)):=Ze.comp ((wT h4 _));have hg:=kO h9;have h5:tsupport (λ z=>fderiv O w z (xe j)) ⊆ x9 d:=(Qq λ z hz=>by by_contra hn;apply hz;simp[Za hn]).trans ((QU O).trans h6)
  refine ⟨hg.1.congr hh,?_⟩;rw[QV (λ n=>(hh n).symm),hg.2,h2 _ h5]
 obtain ⟨hs1,hc⟩:=qN 0 hb (λ j=>(h3 j).1);refine ⟨hs1,?_⟩;rw[hc,h8];congr 1;exact yp rfl λ j _=>(h3 j).2
lemma qc {d:ℕ}(s:ℕ) {w:xH d->O}(h1:ContDiff O 1 w) (h3:tsupport w ⊆ x9 d) (h0:Summable (λ n:xL d=>xz s w n)) (hj:∀ j:Fin d,Summable (λ n:xL d=>xi n^s*‖xl (λ z=>(fderiv O w z (xe j):X)) n‖^2)):Summable (λ n:xL d=>xz (s+1) w n) ∧ xI (s+1) (xm w)=xI s (xm w) + ∑ j:Fin d,xI s (xl (λ z=>(fderiv O w z (xe j):X))):=by
 have hwC:ContDiff O 1 (λ z=>(w z:X)):=xv h1;have h5:∀ j:Fin d,∀ n:xL d,xi n^s*‖xl (λ z=>(fderiv O w z (xe j):X)) n‖^2 =
   xi n^s*(2*Zp*(n j:O))^2*‖xm w n‖^2:=λ j n=>by
  have h4:∀ z:xH d,((w (Function.update z j 0):O):X)=(w (Function.update z j 1):X):=λ z=>by
   have h0':Function.update z j 0 ∉ x9 d:=λ hm=>(lt_irrefl 0) (by simpa using (hm j trivial).1);have h1':Function.update z j 1 ∉ x9 d:=λ hm=>(lt_irrefl 1) (by simpa using (hm j trivial).2);rw[Q0 (λ hm=>h0' (h3 hm)),Q0 (λ hm=>h1' (h3 hm))]
  have h2:∀ z:xH d,fderiv O (λ x=>(w x:X)) z (xe j)=(fderiv O w z (xe j):X):=λ z=>by
   have:=(xt (xc h1 z)).fderiv
   change (fderiv O (Complex.ofRealCLM ∘ w) z) (xe j)=_;rw[this];rfl
  have h:=wn j n hwC h4;simp_rw[h2] at h
  rw[h,Qp,QG,Qp,Qp,Qp,KC,Qg,KQ,Kw,
   Qn Real.pi_pos.le,mul_one,QG,QG,KF];ring
 obtain ⟨hs,heq⟩:=qN s h0 λ j=>(hj j).congr (h5 j);refine ⟨hs,?_⟩;rw[heq];congr 1;exact Qf rfl λ j _=>QV λ n=>(h5 j n).symm
end
noncomputable section
def wx (d:ℕ):xH d:=λ _=>(1/2:O)
structure U2 (d:ℕ) (R:O) where
 a:Fin d->Fin d->xH d->O
 c:xH d->O
 lam:O
 hlam:0 < lam
 ha_cd:∀ i k,z0 (a i k)
 hc_cd:z0 c
 ha_ell:∀ z ∈ Metric.ball (wx d) R,∀ ξ:Fin d->O,lam*∑ i:Fin d,(ξ i)^2 ≤ ∑ i:Fin d,∑ k:Fin d,a i k z*ξ i*ξ k
def wE {d:ℕ}{R:O}(L:U2 d R) (g w φ:xH d->O):O:=
 ∫ z,((∑ i:Fin d,∑ k:Fin d,L.a i k z*fderiv O w z (xe i)*fderiv O φ z (xe k)) +
  L.c z*w z*φ z-g z*φ z)
lemma k2 {d:ℕ}(s:ℕ) (ℓ:Fin d) {b:xH d->O}{δ:O}(hδ:0 < δ) (hb:z0 b) (hp:Q1 b) (h0:∀ z ∈ tsupport b,∀ k:Fin d,2*δ < z k ∧ z k < 1-2*δ):∃ C:O,0 ≤ C ∧ ∀ (r:O),r ≠ 0 -> |r| < δ -> ∀ (w:xH d->O),Continuous w->Summable (λ n:xL d=>xz s w n)->Summable (λ n:xL d=>xz s (λ z=>dq ℓ r b z*w z) n) ∧ xI s (xm (λ z=>dq ℓ r b z*w z)) ≤ C*xI s (xm w):=by
 have hj:tsupport b ⊆ x9 d:=λ z hz k _=>by have:=h0 z hz k;exact ⟨by linarith,by linarith⟩
 have hbC:z0 (λ z=>(b z:X)):=xv hb;have hq:Q1 (λ z=>(b z:X)):=hp.comp_left Ky;have hl:tsupport (λ z=>(b z:X)) ⊆ x9 d:=(Qq λ z hz=>by by_contra hn;exact hz (by simp[Za hn])).trans hj
 have h6:Summable (λ m:xL d=>Z9 (xi m)^(s+1)*‖xm b m‖):=kf hbC hq hl (s+1);let C:O:=(Z9 2^s*∑' m:xL d,Z9 (xi m)^(s+1)*‖xm b m‖)^2;refine ⟨C,Q4 _,λ r hr hr_lt w hw_c hw_s=>?_⟩
 have h8:∀ z:xH d,(∃ k:Fin d,z k ≤ δ ∨ 1 - δ ≤ z k)->b z=0:=λ z ⟨k,hk⟩=>by
  by_contra hne;have hc:=h0 z (QH _ hne) k
  rcases hk with hle|hge <;> linarith
 have he:z0 (λ z=>(dq ℓ r b z:X)):=xv (by exact ((hb.comp (contDiff_id.add Qo)).sub hb).div_const _)
 have hf:Q1 (λ z=>(dq ℓ r b z:X)):=
  Z2 ((hp.isCompact.image (continuous_id.sub (y9:Continuous λ _:xH d=>r • xe ℓ))).union hp.isCompact)
   λ z hz=>by
    by_contra hn;apply hz
    have h1:z ∉ tsupport b:=λ hm=>hn (Or.inr hm);have h2:z+r • xe ℓ ∉ tsupport b:=λ hm => hn (Or.inl ⟨z+r • xe ℓ,hm,Ka z _⟩);simp[dq,Q0 h1,Q0 h2]
 have h7:tsupport (λ z=>(dq ℓ r b z:X)) ⊆ x9 d:=by
  have hh:IsClosed (tsupport b ∪ ((λ z=>z-r • xe ℓ) '' tsupport b)):=(zd b).union (hp.isCompact.image (continuous_id.sub y9)).isClosed
  have ha:tsupport b ∪ ((λ z=>z-r • xe ℓ) '' tsupport b) ⊆ x9 d:=by
   rintro z (hz|⟨y,hy,rfl⟩)
   · exact hj hz
   · intro k _
     have hc:=h0 y hy k
     have hd:(y-r • xe ℓ) k=y k-if k=ℓ then r else 0:=by
      by_cases hk:k=ℓ <;> simp[xe,hk]
     dsimp only;rw[hd];split_ifs
     · exact ⟨by linarith [(abs_lt.mp hr_lt).2],by linarith [(abs_lt.mp hr_lt).1]⟩
     · exact ⟨by linarith,by linarith⟩
  refine (QD (λ z hz=>?_) hh).trans ha
  by_cases h1:z ∈ tsupport b
  · exact Or.inl h1
  · have h2:z+r • xe ℓ ∈ tsupport b:=by
     by_contra hn;apply hz
     simp[dq,Q0 h1,Q0 hn]
    exact Or.inr ⟨z+r • xe ℓ,h2,Ka z _⟩
 have h5:∀ m:xL d,Z9 (xi m)^s*‖xl (λ z=>(dq ℓ r b z:X)) m‖ ≤
   Z9 (xi m)^(s+1)*‖xm b m‖:=λ m=>by
  have ho:=wS ℓ hδ hr hr_lt hb.continuous h8 m;dsimp only[xm] at ho;rw[ho,Qp,<-QF,X5];refine j7 ?_ (Q7 _);refine j6 ?_ (Qt (yi _) s);rw[ZH,Qg,QJ];have hi:=qS (2*Zp*r*(m ℓ:O));rw[show 2*Real.pi*r*(m ℓ:O)=r*(2*Real.pi*(m ℓ:O)) by ring,Kj] at hi
  calc ‖jk ((2*Zp*r*(m ℓ:O):O)*Zi)-1‖/|r|
      = ‖Complex.exp ((r*(2*Real.pi*(m ℓ:O)):O)*Complex.I)-1‖/|r|:=by congr 2;push_cast;ring
    _ <= |r| *|2*Zp*(m ℓ:O)|/|r|:=K4 hi (QI r)
    _ = |2*Zp*(m ℓ:O)|:=mul_div_cancel_left₀ _ (abs_ne_zero.mpr hr)
    _<=Z9 (xi m):=q2 m ℓ
 have h4:Summable (λ m:xL d=>Z9 (xi m)^s*‖xl (λ z=>(dq ℓ r b z:X)) m‖):=h6.of_nonneg_of_le (λ _=>by positivity) h5
 have h3:∀ (x:X) (n:xL d),(Real.sqrt (xi n)^s*‖x‖)^2=xi n^s*‖x‖^2:=λ x n=>by rw[QG,<-Kh,Kr s 2,Kh,Qj (wF n).le]
 have hy:=kz s h4 (hw_s.congr λ n=>(h3 _ n).symm);have h9:∀ n:xL d,xm (λ z=>dq ℓ r b z*w z) n =
  ∑' m:xL d,xl (λ z=>(dq ℓ r b z:X)) (n-m)*xm w m:=λ n=>by
  have heq:(λ z:xH d=>((dq ℓ r b z*w z:O):X)) =
   λ z=>(dq ℓ r b z:X)*(w z:X):=by funext z;exact WK _ _
  dsimp only[xm];rw[heq];exact kn he hf h7 (Ze.comp hw_c) n
 have hg:∑' m:xL d,Z9 (xi m)^s*‖xl (λ z=>(dq ℓ r b z:X)) m‖ ≤
  ∑' m:xL d,Z9 (xi m)^(s+1)*‖xm b m‖:=
  h4.tsum_le_tsum h5 h6
 refine ⟨hy.2.1.congr λ n=>by rw[h3,<-h9 n],?_⟩
 unfold xI
 calc ∑' n:xL d,xz s (λ z=>dq ℓ r b z*w z) n
     = ∑' n:xL d,(Real.sqrt (xi n)^s * ‖∑' m:xL d,xl (λ z=>(dq ℓ r b z:X)) (n-m)*xm w m‖)^2:=QV λ n=>by dsimp only[xz];rw[h9 n,<-h3]
   _ ≤ (Z9 2^s*∑' m:xL d,Z9 (xi m)^s*‖xl (λ z=>(dq ℓ r b z:X)) m‖)^2 * ∑' m:xL d,(Z9 (xi m)^s*‖xm w m‖)^2:=hy.2.2
   _ ≤ C*∑' m:xL d,(Z9 (xi m)^s*‖xm w m‖)^2:=Q8 (pow_le_pow_left₀ (Q5 (by positivity) (K8 λ _=>by positivity)) (Q3 hg (by positivity)) 2) (K8 λ _=>Q4 _)
   _=C*∑' m:xL d,xz s w m:=by congr 1;exact QV λ m=>h3 _ m
lemma qO {d:ℕ}{g:xH d->O}(h0:Continuous g) (h1:tsupport g ⊆ x9 d):xI 0 (xm g)=∫ z,(g z)^2:=by
 have hp:∑' n:xL d,‖xm g n‖^2 =
  ∫ z in x4 d,‖(g z:X)‖^2:=
  (kO (Ze.comp h0)).2
 unfold xI;simp only[X4,QW];rw[hp];have hn:∀ z:xH d,‖(g z:X)‖^2=(g z)^2:=λ z=>by rw[Qg,QJ,KF]
 simp_rw[hn];rw[<-QC (K1 λ _=>QM)];refine Qb (Qd _ λ z=>?_)
 by_cases hz:z ∈ x4 d
 · simp[hz]
 · rw[Set.indicator_of_notMem hz]
   have hno:z ∉ x9 d:=λ ho=>hz λ k _=>Kx (ho k trivial);simp[Q0 (λ hm=>hno (h1 hm))]
lemma qi {d:ℕ}(hq:0 < d) {R:O}(L:U2 d R) {χ:xH d->O}{δ:O}(hδ:0 < δ) (hχ_cs:Q1 χ) (hχ_cd:ContDiff O Z8 χ) (hχ_bdd:∀ z,0 ≤ χ z ∧ χ z ≤ 1) (hχ_cube:∀ z ∈ tsupport χ,∀ k:Fin d,2*δ < z k ∧ z k < 1-2*δ) (hχ_ball:∀ z ∈ tsupport χ,∀ h:O,|h| < δ -> ∀ j:Fin d,z ∈ Metric.ball (wx d) R ∧
  z+h • xe j ∈ Metric.ball (wx d) R ∧z-h • xe j ∈ Metric.ball (wx d) R)
 {Ma Mda Mc Mdχ:O}(hMa:0 ≤ Ma) (hA:0 ≤ Mda) (hMc:0 ≤ Mc) (hMdχ:0 ≤ Mdχ) (hn:∀ z ∈ Metric.ball (wx d) R,∀ i k,|L.a i k z| ≤ Ma) (hf:∀ z ∈ Metric.ball (wx d) R,∀ i j k,|fderiv O (L.a i k) z (xe j)| ≤ Mda) (ho:∀ z ∈ Metric.ball (wx d) R,|L.c z| ≤ Mc) (hχ_d_bdd:∀ z k,|fderiv O χ z (xe k)| ≤ Mdχ)
 {Cχ1:O}(hCχ1_nn:0 ≤ Cχ1) (hCχ1:∀ w:xH d->O,Continuous w->Summable (λ n:xL d=>xz 1 w n) →
  Summable (λ n:xL d=>xz 1 (λ z=>χ z*w z) n) ∧xI 1 (xm (λ z=>χ z*w z))<=Cχ1*xI 1 (xm w))
 {Cdi:Fin d->O}(h7:∀ i,0 ≤ Cdi i) (hy:∀ i:Fin d,∀ f:xH d->O,Continuous f->Summable (λ n:xL d=>xz 1 f n) →
  Summable (λ n:xL d=>xi n^1*‖xm (λ z=>fderiv O χ z (xe i)*f z) n‖^2) ∧xI 1 (xm (λ z=>fderiv O χ z (xe i)*f z)) ≤
   Cdi i*xI 1 (xm f)) :
 let Cn:O:=
  16*(d:O)^2*Mda^2/L.lam +32*(d:O)^3*Ma^2*Mdχ^2/L.lam +
  8*(d:O)^2*Mda*Mdχ +L.lam*Mdχ^2 +
  16/L.lam*(2*Mc^2+2)
 let Cbase:O:=(4/L.lam)*Cn+2*Mdχ^2;let Cwd:O:=1+(d:O)*Cbase;let Ctot:O:=Cχ1+2*(d:O)*Cwd+2*∑ i:Fin d,Cdi i
 ∀ {B G:O}{g w:ℕ -> xH d->O}{ε : ℕ -> O}
  {u:xL d->X}{wd:Fin d->xL d->X},0 ≤ B->0 ≤ G->(∀ N,Continuous (g N))->(∀ N,tsupport (g N) ⊆ x9 d) →(∀ N,∫ z,(g N z)^2 ≤ G^2)->(∀ N,z0 (w N))->(∀ N,Q1 (w N)) →(∀ N,tsupport (w N) ⊆ x9 d)->(∀ N,(∫ z,(w N z)^2)+∑ i:Fin d,(∫ z,(fderiv O (w N) z (xe i))^2) ≤ B^2) →(∀ n:xL d,Tendsto (λ N=>xm (λ z=>χ z*w N z) n) atTop (𝓝 (u n)))->(∀ i:Fin d,∀ n:xL d,Tendsto (λ N=>xl (λ z=>(χ z*fderiv O (w N) z (xe i):X)) n) atTop (𝓝 (wd i n)))->(∀ N,0 ≤ ε N)->Tendsto ε atTop (𝓝 0) →(∀ N,∀ φ:xH d->O,ContDiff O Z8 φ -> Q1 φ →
   tsupport φ ⊆ Metric.ball (wx d) R →
   |wE L (g N) (w N) φ| ≤
    ε N*Z9 ((∫ z,(φ z)^2)+∑ k:Fin d,∫ z,(fderiv O φ z (xe k))^2)) →
  Summable (λ n:xL d=>xi n^2*‖u n‖^2) ∧xI 2 u<=Ctot*(B^2+G^2):=by
 intro Cn Cbase Cwd Ctot B G g w ε u wd hB hG hg_c hg_sub hg_bd hw_cd hw_cs hw_sub hw_bd hu_conv hwd_conv hε_nn hε_lim hweak;let U:=Metric.ball (wx d) R;have hCn_nn:0<=Cn:=by have:=L.hlam;positivity
 have hCbase_nn:0<=Cbase:=by have:=L.hlam;positivity
 have hsubχ:tsupport χ ⊆ x9 d:=λ z hz k _=>by have:=hχ_cube z hz k;exact ⟨by linarith,by linarith⟩
 have h9:∀ N,IntegrableOn (λ z=>(g N z)^2) U:=λ N=>by
  have hE:IsCompact (closure (x4 d)):=by exact xg
  have hK:IsCompact (tsupport (g N)):=hE.of_isClosed_subset (zd (g N)) ((hg_sub N).trans λ z hz=>Qw λ k _=>Kx (hz k trivial));have hb:Q1 (g N):=Z2 hK (QH (g N));exact (((hg_c N).pow 2).integrable_of_hasCompactSupport (xE hb _ λ z h0=>by simp[h0])).integrableOn
 have hw:∀ N,∫ z in U,(g N z)^2 ≤ G^2:=λ N=>by
  refine (XH ?_ (Qd _ λ _=>Q4 _)).trans (hg_bd N);have hE:IsCompact (closure (x4 d)):=by exact xg
  have hb:Q1 (g N):=Z2 (hE.of_isClosed_subset (zd (g N)) ((hg_sub N).trans λ z hz=>Qw λ k _=>Kx (hz k trivial))) (QH (g N));exact ((hg_c N).pow 2).integrable_of_hasCompactSupport (xE hb _ λ z h0=>by simp[h0])
 have hj:Summable (λ n:xL d=>xi n^1*‖u n‖^2) ∧xI 1 u<=Cχ1*B^2:=by
  have h4:∀ F:Finset (xL d),∑ n ∈ F,xi n^1*‖u n‖^2 ≤ Cχ1*B^2:=λ F=>by
   refine X2 (QK F λ n _=>((hu_conv n).norm.pow 2).const_mul (xi n^1)) (K5 λ N=>?_);have ⟨hsN,heqN⟩:=k1 ((hw_cd N).of_le (Z0)) (hw_sub N);have ⟨hsχ,hleχ⟩:=hCχ1 (w N) (hw_cd N).continuous hsN;exact (hsχ.sum_le_tsum F λ n _=>Q5 (Qt (wF n).le 1) (Q4 _)).trans (hleχ.trans (Q3 (by rw[heqN];exact hw_bd N) hCχ1_nn))
  have hs:=Ke (λ n=>Q5 (Qt (wF n).le 1) (Q4 _)) h4;exact ⟨hs,hs.tsum_le_of_sum_le h4⟩
 have hd:=k6 hq L.hlam hMa hA hMc hMdχ hδ hB hG
  Metric.isOpen_ball.measurableSet hχ_cs hχ_cd
  hχ_bdd hχ_d_bdd hχ_cube (λ i k=>(L.ha_cd i k).of_le (Z0))
  L.hc_cd.continuous L.ha_ell hn (λ z hz h hh_lt t ht i j k=>by
   have hJ:z+(t*h) • xe j ∈ U:=by
    have hth : |t*h| < δ:=by
     rw[Kj,Km ht.1];exact Wd (Kk (QI h) ht.2) hh_lt
    exact (hχ_ball z hz (t*h) hth j).2.1
   exact hf _ hJ i j k)
  ho hχ_ball hg_c h9 hw hw_cd hw_cs hw_bd hwd_conv hε_nn hε_lim hweak
 have hk:∀ i:Fin d,Summable (λ n:xL d=>‖wd i n‖^2) ∧∑' n:xL d,‖wd i n‖^2 ≤ B^2:=λ i=>by
  have h4:∀ F:Finset (xL d),∑ n ∈ F,‖wd i n‖^2 ≤ B^2:=λ F=>by
   refine X2 (QK F λ n _=>(hwd_conv i n).norm.pow 2) (K5 λ N=>?_);have hc:Continuous (λ z=>(χ z*fderiv O (w N) z (xe i):X)):=(Ze.comp hχ_cd.continuous).mul (Ze.comp (((hw_cd N).continuous_fderiv (by simp)).clm_apply Qk));have hp:=kO hc
   have he:∫ z in x4 d,‖(χ z*fderiv O (w N) z (xe i):X)‖^2<=B^2:=by
    calc ∫ z in x4 d,‖(χ z*fderiv O (w N) z (xe i):X)‖^2
        = ∫ z in x4 d,(χ z)^2*(fderiv O (w N) z (xe i))^2:=
          Qb (Qd _ λ z=>by
            dsimp only
            rw[Qp,Qg,Qg,QJ,QJ,QG,KF,KF])
      _ <= ∫ z,(fderiv O (w N) z (xe i))^2:=by
          have hl:Continuous (λ z=>fderiv O (w N) z (xe i)):=((hw_cd N).continuous_fderiv (by simp)).clm_apply Qk;have h8:Integrable (λ z=>(fderiv O (w N) z (xe i))^2):=(hl.pow 2).integrable_of_hasCompactSupport (xE (qm i (hw_cs N)) _ λ z h0=>by simp[h0])
          exact (XH (h8.mono' ((hχ_cd.continuous.pow 2).mul (hl.pow 2)).aestronglyMeasurable (Qd _ λ z=>by
             change ‖(χ z)^2*(fderiv O (w N) z (xe i))^2‖<=_;rw[Qn (Q5 (Q4 _) (Q4 _))]
             exact Kk (Q4 _) (by change (χ z)^2<=1;nlinarith [(hχ_bdd z).1,(hχ_bdd z).2])))
           (Qd _ λ z=>Q5 (Q4 _) (Q4 _))).trans (QA (Qd _ λ z=>Q5 (Q4 _) (Q4 _))
            h8 (Qd _ λ z=>Kk (Q4 _) (by change (χ z)^2<=1;nlinarith [(hχ_bdd z).1,(hχ_bdd z).2])))
      _<=B^2:=by
       have h1:=Zf (f:=λ k=>∫ z,(fderiv O (w N) z (xe k))^2)
        (λ _ _=>Qi λ _=>Q4 _) (Qh i)
       have h0:0 <= ∫ z,(w N z)^2:=Qi λ z=>Q4 (w N z);linarith only [h1,h0,hw_bd N]
   exact ((hp.1.sum_le_tsum F λ _ _=>Q4 _).trans_eq hp.2).trans he
  have hs:=Ke (λ _=>Q4 _) h4;exact ⟨hs,hs.tsum_le_of_sum_le h4⟩
 have h6:∀ i:Fin d,Summable (λ n:xL d=>xi n^1*‖wd i n‖^2) ∧xI 1 (wd i) ≤ Cwd*(B^2+G^2):=λ i=>by
  have ⟨hs,hle⟩:=qN 0 (u:=wd i) (by simpa using (hk i).1)
   (λ j=>by simpa using (hd i j).1)
  refine ⟨hs,?_⟩;rw[hle];have hh:0<=G^2:=Q4 G;have hu:xI 0 (wd i)<=B^2+G^2:=by unfold xI;simp only[X4,QW];linarith [(hk i).2,hh]
  have hg:∑ j:Fin d,∑' n:xL d,xi n^0*(2*Zp*(n j:O))^2*‖wd i n‖^2 ≤
   (d:O)*(Cbase*(B^2+G^2)):=by
   calc ∑ j:Fin d,∑' n:xL d,xi n^0*(2*Zp*(n j:O))^2*‖wd i n‖^2
       ≤ ∑ _j:Fin d,Cbase*(B^2+G^2):=yq λ j _=>by
         simp only[X4,QW];refine (hd i j).2.trans ?_;have hI:=Q3 (show B^2<=B^2+G^2 by linarith) (by positivity:0<=2*Mdχ^2);dsimp[Cbase];linarith only [hI]
     _=(d:O)*(Cbase*(B^2+G^2)):=by simp
  dsimp[Cwd];linarith only [hu,hg]
 have hi:∀ i:Fin d,Summable (λ n:xL d=>xi n^1*(2*Zp*(n i:O))^2*‖u n‖^2) ∧
  ∑' n:xL d,xi n^1*(2*Zp*(n i:O))^2*‖u n‖^2 ≤
   2*xI 1 (wd i)+2*Cdi i*B^2:=λ i=>by
  let wdi:xL d->X:=λ n=>(2*Zp*Zi*(n i:X))*u n-wd i n
  have ha:∀ n:xL d,Tendsto (λ N=>xm (λ z=>fderiv O χ z (xe i)*w N z) n) atTop (𝓝 (wdi n)):=by
   intro n;have hH:=((hu_conv n).const_mul (2*Zp*Zi*(n i:X))).sub (hwd_conv i n);refine hH.congr λ N=>?_;have hχw_cd:ContDiff O 1 (λ z=>((χ z*w N z:O):X)):=xv ((hχ_cd.mul (hw_cd N)).of_le (Z0));have hL:∀ z:xH d,((χ (Function.update z i 0)*w N (Function.update z i 0):O):X) =
    ((χ (Function.update z i 1)*w N (Function.update z i 1):O):X):=λ z=>by
    have h0':Function.update z i 0 ∉ x9 d:=λ hm=>(lt_irrefl 0) (by simpa using (hm i trivial).1);have h1':Function.update z i 1 ∉ x9 d:=λ hm=>(lt_irrefl 1) (by simpa using (hm i trivial).2);rw[Q0 (λ hm=>h0' (hsubχ hm)),Q0 (λ hm=>h1' (hsubχ hm))];simp
   have hr:=wn i n hχw_cd hL;have hx:∀ z:xH d,fderiv O (λ x=>((χ x*w N x:O):X)) z (xe i) =
     (χ z*fderiv O (w N) z (xe i):X) +((fderiv O χ z (xe i)*w N z:O):X):=λ z=>by
    have hd1:=((hχ_cd.differentiable (by simp) z).hasFDerivAt.mul (xc (hw_cd N) z));have hd2:=xt hd1;change fderiv O (Complex.ofRealCLM ∘ (χ*w N)) z (xe i)=_;rw[hd2.fderiv];simp only[ContinuousLinearMap.comp_apply,Wy,Wb,smul_eq_mul,W3];push_cast;ring
   simp_rw[hx] at hr;have hK:IsCompact (closure (x4 d)):=by exact xg
   have hO:Continuous (wU (-n)):=by unfold wU;fun_prop
   have hD:=wI
    (f:=λ z=>(χ z*fderiv O (w N) z (xe i):X)) (g:=λ z=>((fderiv O χ z (xe i)*w N z:O):X)) ((((Ze.comp hχ_cd.continuous).mul (Ze.comp (((hw_cd N).continuous_fderiv (by simp)).clm_apply Qk))).mul hO).continuousOn.integrableOn_compact hK |>.mono_set Qw) (((Ze.comp (((hχ_cd.continuous_fderiv (by simp)).clm_apply Qk).mul (hw_cd N).continuous)).mul hO).continuousOn.integrableOn_compact hK |>.mono_set Qw)
   have hv:xl (λ z=>(χ z*fderiv O (w N) z (xe i):X) +((fderiv O χ z (xe i)*w N z:O):X)) n =
    xl (λ z=>(χ z*fderiv O (w N) z (xe i):X)) n +xm (λ z=>fderiv O χ z (xe i)*w N z) n:=hD
   rw[hv] at hr
   linear_combination -hr
  have h3:Summable (λ n:xL d=>xi n^1*‖wdi n‖^2) ∧xI 1 wdi<=Cdi i*B^2:=by
   have h4:∀ F:Finset (xL d),∑ n ∈ F,xi n^1*‖wdi n‖^2 ≤ Cdi i*B^2:=λ F=>by
    refine X2 (QK F λ n _=>((ha n).norm.pow 2).const_mul (xi n^1)) (K5 λ N=>?_);have ⟨hsN,heqN⟩:=k1
     ((hw_cd N).of_le (Z0)) (hw_sub N)
    have ⟨hsd,hled⟩:=hy i (w N) (hw_cd N).continuous hsN;exact (hsd.sum_le_tsum F λ n _=>Q5 (Qt (wF n).le 1) (Q4 _)).trans (hled.trans (Q3 (by rw[heqN];exact hw_bd N) (h7 i)))
   have hs:=Ke (λ n=>Q5 (Qt (wF n).le 1) (Q4 _)) h4;exact ⟨hs,hs.tsum_le_of_sum_le h4⟩
  have hx:∀ n:xL d,xi n^1*(2*Zp*(n i:O))^2*‖u n‖^2 ≤
    2*(xi n^1*‖wd i n‖^2)+2*(xi n^1*‖wdi n‖^2):=λ n=>by
   have heq:(2*Real.pi*Complex.I*(n i:X))*u n=wd i n+wdi n:=by dsimp[wdi];ring
   have hM:(2*Zp*(n i:O))^2*‖u n‖^2=‖wd i n+wdi n‖^2:=by
    rw[<-heq,Qp,Qp,Qp,Qp,KC,Qg,KQ,Kw,
     Qn j9,mul_one]
    simp only[QG,KF]
   have hN:‖wd i n+wdi n‖^2<=2*‖wd i n‖^2+2*‖wdi n‖^2:=by
    have:=ZI (wd i n) (wdi n)
    nlinarith [Q7 (wd i n),Q7 (wdi n),Q7 (wd i n+wdi n),Q4 (‖wd i n‖ - ‖wdi n‖)]
   have hm:=j6 (hM.le.trans hN) (Qt (wF n).le 1);linarith only [hm]
  have h5:Summable (λ n:xL d=>2*(xi n^1*‖wd i n‖^2)+2*(xi n^1*‖wdi n‖^2)):=((h6 i).1.mul_left 2).add (h3.1.mul_left 2);have hs:=h5.of_nonneg_of_le (λ n=>Q5 (Q5 (Qt (wF n).le 1) (Q4 _)) (Q4 _)) hx;refine ⟨hs,?_⟩
  calc ∑' n:xL d,xi n^1*(2*Zp*(n i:O))^2*‖u n‖^2
      ≤ ∑' n:xL d,(2*(xi n^1*‖wd i n‖^2)+2*(xi n^1*‖wdi n‖^2)):=hs.tsum_le_tsum hx h5
    _=2*xI 1 (wd i)+2*xI 1 wdi:=by rw[((h6 i).1.mul_left 2).tsum_add (h3.1.mul_left 2),K3,K3];rfl
    _<=2*xI 1 (wd i)+2*Cdi i*B^2:=by linarith [h3.2]
 obtain ⟨hs2,hF⟩:=qN 1 hj.1 λ i=>(hi i).1;refine ⟨hs2,?_⟩;rw[hF];have hh:0<=G^2:=Q4 G;have h1:xI 1 u<=Cχ1*(B^2+G^2):=hj.2.trans (Q3 (by linarith) hCχ1_nn);have h2:∑ i:Fin d,∑' n:xL d,xi n^1*(2*Zp*(n i:O))^2*‖u n‖^2 ≤
  (2*(d:O)*Cwd+2*∑ i:Fin d,Cdi i)*(B^2+G^2):=by
  calc ∑ i:Fin d,∑' n:xL d,xi n^1*(2*Zp*(n i:O))^2*‖u n‖^2
      ≤ ∑ i:Fin d,(2*Cwd*(B^2+G^2)+2*Cdi i*(B^2+G^2)):=
        yq λ i _=>by
          have:=(hi i).2
          have hm1:=Q3 (h6 i).2 (by norm_num:(0:O)<=2);have hI:=Q3 (show B^2<=B^2+G^2 by linarith)
           (Q5 (by norm_num:(0:O)<=2) (h7 i))
          linarith only [this,hm1,hI]
    _=(2*(d:O)*Cwd+2*∑ i:Fin d,Cdi i)*(B^2+G^2):=by rw[Qz,WZ,KE,KD,WQ,<-Qr,<-Ql];ring
 dsimp[Ctot];linarith only [h1,h2]
end
noncomputable section
lemma wv {d:ℕ}(ℓ:Fin d) {u v:xH d->O}(hu:ContDiff O 1 u) (hv:ContDiff O 1 v) (h5:Q1 v):∫ z,fderiv O u z (xe ℓ)*v z=-∫ z,u z*fderiv O v z (xe ℓ):=by
 have h2:ContDiff O 1 (λ z=>u z*v z):=hu.mul hv;have h3:Q1 (λ z=>u z*v z):=xE h5 _ λ z h0=>by simp[h0]
 have h6:∫ z,fderiv O (λ x=>u x*v x) z (xe ℓ)=0:=by
  cases d with
  | zero=>exact XZ ℓ
  | succ d =>
    let e:=MeasurableEquiv.piFinSuccAbove (λ _:Fin (d+1)=>O) ℓ;have hh:MeasurePreserving e volume (volume.prod volume):=Wa (λ _:Fin (d+1)=>(volume:Measure O)) ℓ;have h7:Continuous (λ z=>fderiv O (λ x=>u x*v x) z (xe ℓ)):=(wT h2 _);have hc:Q1 (λ z=>fderiv O (λ x=>u x*v x) z (xe ℓ)):=qm ℓ h3;have h8:Integrable (λ z=>fderiv O (λ x=>u x*v x) z (xe ℓ)):=h7.integrable_of_hasCompactSupport hc;have h1:=hh.integral_comp' (g:=λ p=>fderiv O (λ x=>u x*v x) (e.symm p) (xe ℓ));simp only[e.symm_apply_apply] at h1;rw[h1]
    have ha:Integrable (λ p:O × xH d =>
     fderiv O (λ x=>u x*v x) (e.symm p) (xe ℓ)) (volume.prod volume):=by
     rw[<-hh.map_eq,WB]
     · exact h8.congr (Qd _ λ z=>by simp[Function.comp_apply,e.symm_apply_apply])
     · exact (h7.comp (by
        rw[Xy];intro k
        by_cases hk:k=ℓ
        · subst hk;exact continuous_fst.congr λ p=>by simp[e,MeasurableEquiv.piFinSuccAbove_symm_apply]
        · obtain ⟨j,rfl⟩:=W1 hk
          exact ((KT j).comp Xn).congr λ p=>by simp[e,MeasurableEquiv.piFinSuccAbove_symm_apply])).aestronglyMeasurable
     · exact e.measurable.aemeasurable
    rw[WT _ ha]
    have hb:∀ y:xH d,∫ x:O,fderiv O (λ z=>u z*v z) (e.symm (x,y)) (xe ℓ)=0:=λ y=>by
     let γ:O->O:=λ x=>u (e.symm (x,y))*v (e.symm (x,y))
     have hγ_d:∀ x:O,HasDerivAt γ (fderiv O (λ z=>u z*v z) (e.symm (x,y)) (xe ℓ)) x:=λ x=>by
      have hd:HasDerivAt (λ t:O=>e.symm (t,y)) (xe ℓ) x:=by
       rw[hasDerivAt_pi];intro k
       by_cases hk:k=ℓ
       · subst hk
         have h9:HasDerivAt (λ t:O=>t) 1 x:=XC x;simpa[e,MeasurableEquiv.piFinSuccAbove_symm_apply,xe] using h9
       · obtain ⟨j,rfl⟩:=W1 hk
         simpa[e,MeasurableEquiv.piFinSuccAbove_symm_apply,xe,Pi.single_eq_of_ne hk] using
          Je x (y j)
      exact (h2.differentiable (by simp) (e.symm (x,y))).hasFDerivAt.comp_hasDerivAt x hd
     have hγ_cs:Q1 γ:=by
      have hf:Continuous (e:xH (d+1)->O × xH d):=(KT ℓ).prodMk (continuous_pi λ j=>KT (ℓ.succAbove j));have hK:IsCompact (Prod.fst '' (e '' tsupport (λ z=>u z*v z))):=(h3.isCompact.image hf).image WR;refine Z2 hK λ x hx=>?_;exact ⟨e (e.symm (x,y)),⟨e.symm (x,y),QH _ hx,rfl⟩,by simp⟩
     obtain ⟨R,h4,hR⟩:∃ R:O,0 < R ∧ ∀ x:O,R-1 < |x| -> γ x=0:=by
      obtain ⟨R₀,hR₀⟩:=hγ_cs.isCompact.isBounded.subset_closedBall (0:O);refine ⟨max R₀ 0+2,by positivity,λ x hx=>?_⟩
      by_contra hne
      have hm:=hR₀ (QH _ hne);simp only[Wp,KR,QJ] at hm;linarith [QP R₀ 0]
     have he:∫ x:O,fderiv O (λ z=>u z*v z) (e.symm (x,y)) (xe ℓ) =
      ∫ x in (-R)..R,fderiv O (λ z=>u z*v z) (e.symm (x,y)) (xe ℓ):=by
      rw[intervalIntegral.integral_of_le (by linarith),<-QC QM];refine Qb (Qd _ λ x=>?_)
      by_cases hx:x ∈ Ioc (-R) R
      · simp[hx]
      · rw[Set.indicator_of_notMem hx]
        have hlt:R-1 < |x|:=by
         by_contra hle;push Not at hle;rw[abs_le] at hle
         by_cases hg:x=-R
         · linarith [hg,hle.1]
         · exact hx ⟨by linarith,by linarith⟩
        have hev:γ =ᶠ[𝓝 x] λ _=>(0:O):=by
         filter_upwards [(YT y9 continuous_abs).mem_nhds hlt] with t ht
         exact hR t ht
        exact (hγ_d x).deriv.symm.trans (by rw[hev.deriv_eq,deriv_const])
     rw[he,intervalIntegral.integral_eq_sub_of_hasDerivAt (λ x _=>hγ_d x) ((h7.comp (by
       rw[Xy];intro k
       by_cases hk:k=ℓ
       · subst hk;exact continuous_id.congr λ t=>by simp[e,MeasurableEquiv.piFinSuccAbove_symm_apply]
       · obtain ⟨j,rfl⟩:=W1 hk
         exact (Qk (y:=y j)).congr λ t=>by simp[e,MeasurableEquiv.piFinSuccAbove_symm_apply])).intervalIntegrable _ _)]
     rw[hR R (by rw[KN h4];linarith),hR (-R) (by rw[J6,KN h4];linarith),Ws]
    simp_rw[hb,YN]
 have hpt:∀ z:xH d,fderiv O (λ x=>u x*v x) z (xe ℓ) =
  fderiv O u z (xe ℓ)*v z+u z*fderiv O v z (xe ℓ):=λ z=>by
  have h:=(xc hu z).mul (xc hv z);change fderiv O (u*v) z (xe ℓ)=_;rw[h.fderiv];simp only[Wy,Wb,smul_eq_mul];ring
 simp_rw[hpt] at h6;rw[Qy (qV ((wT hu _)) hv.continuous h5) (qV hu.continuous ((wT hv _)) (qm ℓ h5))] at h6;linarith only [h6]
end
noncomputable section
def xj {d:ℕ}(φ:xH d->O):O:=Z9 ((∫ z,(φ z)^2)+∑ k:Fin d,∫ z,(fderiv O φ z (xe k))^2)
def U2.shift {d:ℕ}{R:O}(L:U2 d R) (t:xH d)
 {R_new:O}(hsub:∀ z ∈ Metric.ball (wx d) R_new,z+t ∈ Metric.ball (wx d) R) :
 U2 d R_new where
 a i k z:=L.a i k (z+t)
 c z:=L.c (z+t)
 lam:=L.lam
 hlam:=L.hlam
 ha_cd i k:=(L.ha_cd i k).comp (contDiff_id.add Qo)
 hc_cd:=L.hc_cd.comp (contDiff_id.add Qo)
 ha_ell z hz ξ:=L.ha_ell (z+t) (hsub z hz) ξ
lemma km {d:ℕ}{R_in R_out:O}(hpos:0 < R_in) (hlt:R_in < R_out):∃ η:xH d->O,ContDiff O Z8 η ∧ Q1 η ∧ (∀ z,0 ≤ η z ∧ η z ≤ 1) ∧ (∀ z ∈ Metric.closedBall (wx d) R_in,η z=1) ∧ tsupport η ⊆ Metric.ball (wx d) R_out:=by
 obtain ⟨η,h1,h2,h3,h4,h5⟩:=k3 (QY (wx d) R_in) Xr (Kp hlt);exact ⟨η,h1,h4,h2,h3,h5⟩
lemma k8 {d:ℕ}{R:O}(hpos:0 < R) (hhalf:R < 1/2):Metric.ball (wx d) R ⊆ x9 d:=λ z hz k _=>by
 have hm:=(We hpos).mp (Metric.mem_ball.mp hz) k;simp only[Real.dist_eq,wx] at hm;rw[Xp] at hm;exact ⟨by linarith,by linarith⟩
lemma wV {d:ℕ}{s₁ s₂:ℕ}(hle:s₁ <= s₂) {u:xL d->X}(hs:Summable (λ n:xL d=>xi n^s₂*‖u n‖^2)):Summable (λ n:xL d=>xi n^s₁*‖u n‖^2) ∧ xI s₁ u<=xI s₂ u:=by
 have h0:∀ n:xL d,xi n^s₁*‖u n‖^2 ≤ xi n^s₂*‖u n‖^2:=λ n => j7 (pow_le_pow_right₀ (kZ n) hle) (Q4 _);have h1:=hs.of_nonneg_of_le (λ n=>Q5 (Qt (wF n).le s₁) (Q4 _)) h0;exact ⟨h1,h1.tsum_le_tsum h0 hs⟩
lemma qB {d:ℕ}(k:ℕ) {f:xH d->O}(h3:z0 f) (h4:Q1 f) (h1:tsupport f ⊆ x9 d):Summable (λ n:xL d=>xz k f n):=by
 have hfC:z0 (λ z=>(f z:X)):=xv h3;have h6:Q1 (λ z=>(f z:X)):=h4.comp_left Ky;have h5:tsupport (λ z=>(f z:X)) ⊆ x9 d:=(Qq λ z hz=>by by_contra hn;exact hz (by simp[Za hn])).trans h1
 have h2:=kf hfC h6 h5 (2*k);refine (h2.mul_right (∑' m:xL d,Z9 (xi m)^(2*k)*‖xm f m‖)).of_nonneg_of_le (λ n=>Q5 (Qt (wF n).le k) (Q4 _)) λ n=>?_;have h7:xz k f n =
  (Z9 (xi n)^k*‖xm f n‖) * (Z9 (xi n)^k*‖xm f n‖):=by
  rw[<-sq,QG,<-Kh,Kr k 2,Kh,Qj (wF n).le]
 rw[h7];have h0:Z9 (xi n)^k*‖xm f n‖ ≤
  Z9 (xi n)^(2*k)*‖xm f n‖:=
  j7 (pow_le_pow_right₀ (ka n) (by omega)) (Q7 _)
 exact KJ h0 (h0.trans (h2.le_tsum n λ _ _=>by positivity)) (by positivity) (by positivity)
lemma wB {d:ℕ}(k:ℕ) {f₁ f₂:xH d->O}(hc1:Continuous f₁) (hc2:Continuous f₂) (h6:Summable (λ n:xL d=>xi n^k*‖xl (λ z=>(f₁ z:X)) n‖^2)) (h7:Summable (λ n:xL d=>xi n^k*‖xl (λ z=>(f₂ z:X)) n‖^2)):Summable (λ n:xL d=>xz k (λ z=>f₁ z+f₂ z) n) ∧ xI k (xm (λ z=>f₁ z+f₂ z))<=2*xI k (xl (λ z=>(f₁ z:X)))+2*xI k (xl (λ z=>(f₂ z:X))):=by
 have hK:IsCompact (closure (x4 d)):=by exact xg
 have h5:∀ n:xL d,xz k (λ z=>f₁ z+f₂ z) n ≤
   2*(xi n^k*‖xl (λ z=>(f₁ z:X)) n‖^2) +2*(xi n^k*‖xl (λ z=>(f₂ z:X)) n‖^2):=λ n=>by
  have h4:Continuous (wU (-n)):=by unfold wU;fun_prop
  have h2:xm (λ z=>f₁ z+f₂ z) n =
   xl (λ z=>(f₁ z:X)) n+xl (λ z=>(f₂ z:X)) n:=by
   have h:=wI (f:=λ z=>(f₁ z:X)) (g:=λ z=>(f₂ z:X)) (n:=n)
    (((Ze.comp hc1).mul h4).continuousOn.integrableOn_compact hK |>.mono_set Qw) (((Ze.comp hc2).mul h4).continuousOn.integrableOn_compact hK |>.mono_set Qw)
   dsimp[xm];simp_rw[Complex.ofReal_add];exact h
  dsimp only[xz];rw[h2];have h3:‖xl (λ z=>(f₁ z:X)) n+xl (λ z=>(f₂ z:X)) n‖^2 ≤
   2*‖xl (λ z=>(f₁ z:X)) n‖^2+2*‖xl (λ z=>(f₂ z:X)) n‖^2:=by
   have:=ZI (xl (λ z=>(f₁ z:X)) n) (xl (λ z=>(f₂ z:X)) n)
   nlinarith [Q7 (xl (λ z=>(f₁ z:X)) n),Q7 (xl (λ z=>(f₂ z:X)) n),
    Q7 (xl (λ z=>(f₁ z:X)) n+xl (λ z=>(f₂ z:X)) n),Q4 (‖xl (λ z=>(f₁ z:X)) n‖ - ‖xl (λ z=>(f₂ z:X)) n‖)]
  have hm:=j6 h3 (Qt (wF n).le k);linarith only [hm]
 have h1:=(h6.mul_left 2).add (h7.mul_left 2);have h0:=h1.of_nonneg_of_le (λ n=>Q5 (Qt (wF n).le k) (Q4 _)) h5;refine ⟨h0,(h0.tsum_le_tsum h5 h1).trans_eq ?_⟩;rw[(h6.mul_left 2).tsum_add (h7.mul_left 2),K3,K3];rfl
lemma wt {d:ℕ}{ι:Type*}(F:Finset ι) (k:ℕ) (f:ι -> xH d->O) (hc:∀ i ∈ F,Continuous (f i)) (hs:∀ i ∈ F,Summable (λ n:xL d=>xz k (f i) n)):Summable (λ n:xL d=>xz k (λ z=>∑ i ∈ F,f i z) n) ∧ xI k (xm (λ z=>∑ i ∈ F,f i z)) ≤ (F.card:O)*∑ i ∈ F,xI k (xm (f i)):=by
 have hK:IsCompact (closure (x4 d)):=by exact xg
 have h6:∀ n:xL d,xz k (λ z=>∑ i ∈ F,f i z) n ≤
   (F.card:O)*∑ i ∈ F,xz k (f i) n:=λ n=>by
  have hch:Continuous (wU (-n)):=by unfold wU;fun_prop
  have h5:xm (λ z=>∑ i ∈ F,f i z) n =
   ∑ i ∈ F,xm (f i) n:=by
   unfold xm xl;have h4:(λ z=>((∑ i ∈ F,f i z:O):X)*wU (-n) z) =
    λ z=>∑ i ∈ F,(f i z:X)*wU (-n) z:=by
    funext z;push_cast;rw[Qr]
   rw[h4];exact QX _ λ i hi => (((Ze.comp (hc i hi)).mul hch).continuousOn.integrableOn_compact hK |>.mono_set Qw)
  dsimp only[xz];rw[h5];have h1:‖∑ i ∈ F,xm (f i) n‖^2 ≤
   (∑ i ∈ F,‖xm (f i) n‖)^2:=
   pow_le_pow_left₀ (Q7 _) (ZF F _) 2
  have h2:(∑ i ∈ F,‖xm (f i) n‖)^2 ≤
   (F.card:O)*∑ i ∈ F,‖xm (f i) n‖^2:=
   sq_sum_le_card_mul_sum_sq
  have hm:=j6 (h1.trans h2) (Qt (wF n).le k);have h4:xi n^k*((F.card:O)*∑ i ∈ F,‖xm (f i) n‖^2) =
   (F.card:O)*∑ i ∈ F,xz k (f i) n:=by
   rw[YM,Ql]
  linarith only [hm,h4]
 have h3:Summable (λ n:xL d=>(F.card:O)*∑ i ∈ F,xz k (f i) n):=(XK hs).mul_left _;have h0:=h3.of_nonneg_of_le (λ n=>Q5 (Qt (wF n).le k) (Q4 _)) h6;refine ⟨h0,(h0.tsum_le_tsum h6 h3).trans_eq ?_⟩;rw[K3,Wf hs];rfl
lemma wH {d:ℕ}(s:ℕ) (ℓ:Fin d) {δ:O}(hδ:0 < δ) {r:O}(hr:r ≠ 0) (hr_lt:|r| < δ) {g:xH d->O}(h5:Continuous g) (h0:∀ z:xH d,(∃ k:Fin d,z k ≤ δ ∨ 1 - δ ≤ z k)->g z=0) (hs:Summable (λ n:xL d=>xz (s+1) g n)):Summable (λ n:xL d=>xi n^s*‖xl (λ z=>(dq ℓ r g z:X)) n‖^2) ∧ xI s (xl (λ z=>(dq ℓ r g z:X))) ≤ xI (s+1) (xm g):=by
 have h6:∀ n:xL d,xi n^s*‖xl (λ z=>(dq ℓ r g z:X)) n‖^2 ≤
   xz (s+1) g n:=λ n=>by
  have h4:=wS ℓ hδ hr hr_lt h5 h0 n;dsimp only[xm] at h4;rw[h4,Qp,QG,<-QF,X5];refine j7 ?_ (Q4 _);refine j6 ?_ (Qt (wF n).le s);rw[ZH,Qg,QJ];have h2:=qS (2*Zp*r*(n ℓ:O));rw[show 2*Real.pi*r*(n ℓ:O)=r*(2*Real.pi*(n ℓ:O)) by ring,Kj] at h2;have h1:‖jk ((2*Zp*r*(n ℓ:O):O)*Zi)-1‖/|r| ≤
   Z9 (xi n):=
   calc ‖jk ((2*Zp*r*(n ℓ:O):O)*Zi)-1‖/|r|
       = ‖Complex.exp ((r*(2*Real.pi*(n ℓ:O)):O)*Complex.I)-1‖/|r|:=by congr 2;push_cast;ring
     _ <= |r| *|2*Zp*(n ℓ:O)|/|r|:=K4 h2 (QI r)
     _ = |2*Zp*(n ℓ:O)|:=mul_div_cancel_left₀ _ (abs_ne_zero.mpr hr)
     _<=Z9 (xi n):=q2 n ℓ
  exact (pow_le_pow_left₀ (by positivity) h1 2).trans_eq (Qj (wF n).le)
 have h3:=hs.of_nonneg_of_le (λ n=>Q5 (Qt (wF n).le s) (Q4 _)) h6;exact ⟨h3,h3.tsum_le_tsum h6 hs⟩
def x0 {d:ℕ}(M:ℕ) (u:xL d->X):xL d->X:=λ n=>if ∀ k:Fin d,|n k| ≤ (M:ℤ) then u n else 0
lemma qq {d:ℕ}(M:ℕ) (u:xL d->X):(Function.support (x0 M u)).Finite:=by
 refine (Set.Finite.pi λ _:Fin d=>Set.finite_Icc (-(M:ℤ)) (M:ℤ)).subset λ n hn k _=>?_
 by_contra hnot;apply hn
 simp only[x0];split_ifs with hall
 · exact absurd (abs_le.mp (hall k)) hnot
 · rfl
def x7 {d:ℕ}(M:ℕ) (u:xL d->X) (z:xH d):X:=∑ n ∈ (qq M u).toFinset,x0 M u n*wU n z
lemma kY {d:ℕ}(M:ℕ) {u:xL d->X}(h0:∀ n:xL d,u (-n)=starRingEnd X (u n)) (z:xH d):(x7 M u z).im=0:=by
 let S:Finset (xL d):=(qq M u).toFinset;change (∑ n ∈ S,x0 M u n*wU n z).im=0
 have h3:∀ n ∈ S,-n ∈ S:=λ n hn=>by
  simp only[S,Set.Finite.mem_toFinset,Function.mem_support] at hn ⊢;simp only[x0] at hn ⊢
  by_cases h1:∀ k:Fin d,|n k| ≤ (M:ℤ)
  · have h2:∀ k:Fin d,|(-n) k| ≤ (M:ℤ):=λ k=>by simpa[J6] using h1 k
    simp only[x0,if_pos h1,if_pos h2] at hn ⊢;rw[h0 n];exact (map_ne_zero (starRingEnd X)).mpr hn
  · simp only[x0,if_neg h1] at hn;exact absurd rfl hn
 have h4:starRingEnd X (∑ n ∈ S,x0 M u n*wU n z) =
  ∑ n ∈ S,x0 M u n*wU n z:=by
  rw[Yf];refine (Finset.sum_bij (λ n _=>-n) (λ n hn=>h3 n hn) (λ a _ b _ h=>neg_injective h) (λ b hb=>⟨-b,h3 b hb,neg_neg b⟩) λ n _=>?_).symm;rw[YA]
  have h1:x0 M u (-n)=starRingEnd X (x0 M u n):=by
   by_cases hk:∀ k:Fin d,|n k| ≤ (M:ℤ)
   · have h5:∀ k:Fin d,|(-n) k| ≤ (M:ℤ):=λ k=>by simpa[J6] using hk k
     simp[x0,hk,h5,h0 n]
   · have h5:¬∀ k:Fin d,|(-n) k| ≤ (M:ℤ):=λ h=>hk λ k=>by simpa[J6] using h k
     simp[x0,hk,h5]
  have h2:wU (-n) z=starRingEnd X (wU n z):=by
   unfold wU;rw[<-Complex.exp_conj];congr 1;simp[YA,Yf,YJ,Xe,Jd]
  rw[h1,h2];simp[Complex.conj_conj]
 exact Complex.conj_eq_iff_im.mp h4
lemma qy {d:ℕ}(M:ℕ) (u:xL d->X):z0 (λ z=>(x7 M u z).re):=by
 let S:Finset (xL d):=(qq M u).toFinset;have h0:(λ z=>(x7 M u z).re)=λ z=>∑ n ∈ S,(x0 M u n*wU n z).re:=by funext z;exact Complex.re_sum S _
 rw[h0];refine KV λ n _=>Complex.reCLM.contDiff.comp (contDiff_const.mul ?_);unfold wU;exact Complex.contDiff_exp.comp ((contDiff_const.mul (KV λ k _=>contDiff_const.mul (xv (contDiff_apply O O k)))))
lemma qK {d:ℕ}(M:ℕ) {u:xL d->X}(h0:∀ n:xL d,u (-n)=starRingEnd X (u n)) (m:xL d):xl (λ z=>((x7 M u z).re:X)) m=x0 M u m:=by
 have h3:(λ z=>((x7 M u z).re:X))=x7 M u:=by funext z;exact Complex.ext rfl (by simp[kY M h0 z])
 rw[h3];let S:Finset (xL d):=(qq M u).toFinset;unfold xl x7;have h4:(λ z=>(∑ n ∈ S,x0 M u n*wU n z)*wU (-m) z) =
  λ z=>∑ n ∈ S,x0 M u n*wU (n-m) z:=by
  funext z;rw[Qr];refine Qf rfl λ n _=>?_;rw[QF,<-w9,sub_eq_add_neg]
 rw[h4,QX _ λ n _=>by
  have hch:Continuous (wU (n-m)):=by unfold wU;fun_prop
  have hK:IsCompact (closure (x4 d)):=by exact xg
  exact ((y9.mul hch).continuousOn.integrableOn_compact hK).mono_set Qw]
 have h1:∀ n:xL d,∫ z in x4 d,wU (n-m) z=if n=m then 1 else 0:=λ n=>by
  have h:=kI n m;unfold xm xl at h;have h2:(λ z=>wU n z*wU (-m) z)=wU (n-m):=by funext z;rw[<-w9,sub_eq_add_neg]
  rwa[h2] at h
 calc ∑ n ∈ S,∫ z in x4 d,x0 M u n*wU (n-m) z
     = ∑ n ∈ S,x0 M u n*(if n=m then 1 else 0):=Qf rfl λ n _=>by rw[Qa,h1 n]
   _=x0 M u m:=by
       by_cases hm:m ∈ S
       · simp[hm]
       · simp only[S,Set.Finite.mem_toFinset,Function.mem_support,not_not] at hm
         rw[hm];refine W9 λ n hn=>?_;have hne:n ≠ m:=λ h3=>by subst h3;simp only[S,Set.Finite.mem_toFinset,Function.mem_support] at hn;exact hn hm
         simp[hne]
lemma kG {d:ℕ}(f:xH d->O) (n:xL d):xm f (-n)=starRingEnd X (xm f n):=by
 unfold xm xl
 rw[show starRingEnd X (∫ z in x4 d,(f z:X)*wU (-n) z) =
  ∫ z in x4 d,starRingEnd X ((f z:X)*wU (-n) z) from (integral_conj (f:=λ z=>(f z:X)*wU (-n) z)).symm]
 refine Qb (Qd _ λ z=>?_);dsimp only;rw[YA,Xe,neg_neg];congr 1;unfold wU;rw[<-Complex.exp_conj];congr 1;simp[YA,Yf,YJ,Xe,Jd]
lemma qu {d:ℕ}(s:ℕ) {u:xL d->X}(hs:Summable (λ n:xL d=>xi n^s*‖u n‖^2)):Tendsto (λ M:ℕ=>xI s (λ n=>u n-x0 M u n)) atTop (𝓝 0):=by
 rw[Metric.tendsto_atTop];intro Q hε;obtain ⟨F,hF⟩:=(summable_iff_vanishing_norm.mp hs) (Q/2) (half_pos hε);let M₀ : ℕ:=F.sup λ n=>(Finset.univ:Finset (Fin d)).sup λ k=>(n k).natAbs;refine ⟨M₀,λ M hM=>?_⟩;rw[Real.dist_eq,sub_zero,Km (wu s _)]
 have h3:∀ G:Finset (xL d),∑ n ∈ G,xi n^s*‖u n-x0 M u n‖^2 ≤ Q/2:=λ G=>by
  let G':Finset (xL d):=G.filter λ n=>¬∀ k:Fin d,|n k| ≤ (M:ℤ)
  have h0:Disjoint G' F:=by
   rw[Finset.disjoint_left];intro n hn hnf;simp only[G',Yj] at hn;apply hn.2;intro k;have h1:(n k).natAbs<=M₀:=(YR (f:=λ k=>(n k).natAbs) (Qh k)).trans (YR (f:=λ m:xL d=>(Finset.univ:Finset (Fin d)).sup λ k=>(m k).natAbs) hnf);have h2 : |n k|=((n k).natAbs:ℤ):=Int.abs_eq_natAbs (n k);omega
  have heq:∑ n ∈ G,xi n^s*‖u n-x0 M u n‖^2 =
   ∑ n ∈ G',xi n^s*‖u n‖^2:=by
   rw[<-Finset.sum_filter_add_sum_filter_not G (λ n=>¬∀ k:Fin d,|n k| ≤ (M:ℤ))];have h4:∑ n ∈ G.filter (λ n=>¬¬∀ k:Fin d,|n k| ≤ (M:ℤ)),xi n^s*‖u n-x0 M u n‖^2=0:=W9 λ n hn=>by simp only[Yj,not_not] at hn;simp[x0,hn.2]
   rw[h4,add_zero];refine yp rfl λ n hn=>?_;simp only[G',Yj] at hn;simp[x0,hn.2]
  rw[heq];have h5:=hF G' h0;rw[Qn (QR λ n _=>Q5 (Qt (wF n).le s) (Q4 _))] at h5;exact h5.le
 have hS:=Ke (λ n=>Q5 (Qt (wF n).le s) (Q4 _)) h3;exact (hS.tsum_le_of_sum_le h3).trans_lt (half_lt_self hε)
lemma ql {d:ℕ}(s:ℕ) {K:O}(h5:0 ≤ K):∃ C:O,0 ≤ C ∧ ∀ {b:xH d->X},z0 b->Q1 b->tsupport b ⊆ x9 d->(∀ z ∈ x4 d,‖b z‖ ≤ K)->(∀ j:Fin d,∀ z ∈ x4 d,‖wz j (2*(s+d)) b z‖ ≤ K)->Summable (λ n:xL d=>Z9 (xi n)^s*‖xl b n‖) ∧ ∑' n:xL d,Z9 (xi n)^s*‖xl b n‖ ≤ C:=by
 let p:ℕ:=s+d;have h8:∀ n:xL d,xi n^p ≤
  ((d:O)+1)^p*(1+∑ j:Fin d,(2*Zp*(n j:O))^(2*p)):=λ n=>by
  let t:Fin d->O:=λ j=>(2*Zp*(n j:O))^2;have he:xi n=1+∑ j:Fin d,t j:=rfl
  have h4:∃ m:O,(∀ j,t j ≤ m) ∧ (m=1 ∨ ∃ j:Fin d,m=t j):=by
   by_cases hd:d=0
   · subst hd;exact ⟨1,λ j=>XZ j,Or.inl rfl⟩
   · obtain ⟨j₀,_,hj₀⟩:=YX Finset.univ t (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Y6 hd)))
     exact ⟨t j₀,λ j=>hj₀ j (Qh j),Or.inr ⟨j₀,rfl⟩⟩
  obtain ⟨m,ha,h6⟩:=h4;have hm_nn:0<=m:=by rcases h6 with rfl|⟨j,rfl⟩ <;> positivity
  have h9:1<=max m 1:=QN _ _
  have hc:max m 1<=m ∨ max m 1=1:=by
   rcases max_choice m 1 with h|h
   · exact Or.inl h.le
   · exact Or.inr h
  have hf:xi n<=((d:O)+1)*max m 1:=by
   rw[he]
   calc 1+∑ j:Fin d,t j ≤ max m 1+∑ _j:Fin d,max m 1:=
         KM h9 (yq λ j _=>(ha j).trans (QP _ _))
     _=((d:O)+1)*max m 1:=by simp;ring
  have hh:max m 1^p ≤ 1+∑ j:Fin d,(2*Zp*(n j:O))^(2*p):=by
   rcases hc with h|h
   · rcases h6 with rfl|⟨j,rfl⟩
     · have:max (1:O) 1^p=1:=by simp
       rw[this];linarith [QR λ j (_:j ∈ Finset.univ) => show 0<=(2*Real.pi*(n j:O))^(2*p) by rw[Kh];exact Qt (Q4 _) p]
     · have hle:max (t j) 1^p<=t j^p:=pow_le_pow_left₀ (by positivity) h p
       have htj:t j^p=(2*Real.pi*(n j:O))^(2*p):=by dsimp[t];rw[<-Kh]
       have hmem:=Zf
        (f:=λ j:Fin d=>(2*Real.pi*(n j:O))^(2*p)) (λ j _=>by rw[Kh];exact Qt (Q4 _) p) (Qh j)
       linarith
   · rw[h,XY]
     linarith [QR λ j (_:j ∈ Finset.univ) => show 0<=(2*Real.pi*(n j:O))^(2*p) by rw[Kh];exact Qt (Q4 _) p]
  exact (pow_le_pow_left₀ (wF n).le hf p).trans (by rw[QG];exact Q3 hh (by positivity))
 let A:O:=((d:O)+1)^p*(1+(d:O))*K;let C:O:=A*∑' n:xL d,(xi n)⁻¹^d;have h2:Summable (λ n:xL d=>(xi n)⁻¹^d):=qa d;refine ⟨C,Q5 (by positivity) (K8 λ n=>by positivity [wF n]),λ {b} hb hcs hsub hM0 hMj=>?_⟩
 have hi:∀ n:xL d,Z9 (xi n)^s*‖xl b n‖ ≤ A*(xi n)⁻¹^d:=λ n=>by
  have h0:‖xl b n‖<=K:=kj h5 hM0 n
  have hj:∀ j:Fin d,(2*Zp*(n j:O))^(2*p)*‖xl b n‖ ≤ K:=λ j=>by
   have hg:=kj h5 (hMj j) n
   rw[ko j (2*p) hb hcs hsub n,Qp,Yc,Qp,Qp,Qp,KC,Qg,
    KQ,Kw,Qn j9,mul_one] at hg
   have heq:(2*Real.pi*|(n j:O)|)^(2*p)=(2*Real.pi*(n j:O))^(2*p):=by rw[<-KN (by positivity:(0:O) < 2*Real.pi),<-Kj,Kh,Kh,KF,KN (by positivity:(0:O) < 2*Real.pi)]
   rwa[heq] at hg
  have hsp:xi n^p*‖xl b n‖<=A:=by
   calc xi n^p*‖xl b n‖
       ≤ ((d:O)+1)^p*(1+∑ j:Fin d,(2*Zp*(n j:O))^(2*p))*‖xl b n‖:=j7 (h8 n) (Q7 _)
     _=((d:O)+1)^p*(‖xl b n‖+∑ j:Fin d,(2*Real.pi*(n j:O))^(2*p)*‖xl b n‖):=by rw[QF,Xg,QW,Qr]
     _ ≤ ((d:O)+1)^p*(K+∑ _j:Fin d,K):=Q3 (KM h0 (KP λ j _=>hj j)) (by positivity)
     _=A:=by simp[A];ring
  have h3:Real.sqrt (xi n)^s*‖xl b n‖<=xi n^s*‖xl b n‖:=
   j7 (pow_le_pow_left₀ (yi _) (by
     have h1:=kZ n
     calc Real.sqrt (xi n)<=Real.sqrt (xi n^2):=
           QQ (by nlinarith)
       _=xi n:=Real.sqrt_sq (wF n).le) s) (Q7 _)
  have h7:xi n^s*‖xl b n‖ =
   (xi n^p*‖xl b n‖)*(xi n)⁻¹^d:=by
   change xi n^s*‖xl b n‖=(xi n^(s+d)*‖xl b n‖)*(xi n)⁻¹^d;rw[pow_add,inv_pow];have hne:xi n^d ≠ 0:=pow_ne_zero _ (wF n).ne';field_simp [hne]
  exact h3.trans (h7.le.trans (Q8 hsp (by positivity [wF n])))
 have hS:=(h2.mul_left A).of_nonneg_of_le (λ _=>by positivity) hi
 exact ⟨hS,(hS.tsum_le_tsum hi (h2.mul_left A)).trans_eq K3⟩
end
noncomputable section
def wl {d:ℕ}(j:Fin d):ℕ -> (xH d->O)->(xH d->O)
 | 0,f=>f
 | k+1,f=>wl j k (λ z=>fderiv O f z (xe j))
lemma qL {d:ℕ}(j:Fin d) (k:ℕ) {f:xH d->O}(hf:z0 f):z0 (wl j k f):=by
 induction k generalizing f with
 | zero=>exact hf
 | succ k ih=>exact ih ((wW hf _))
lemma qT {d:ℕ}(j:Fin d) (k:ℕ) {f:xH d->O}(hf:z0 f):wz j k (λ z=>(f z:X))=λ z=>(wl j k f z:X):=by
 induction k generalizing f with
 | zero=>rfl
 | succ k ih =>
   have hfd:(λ z=>fderiv O (λ x=>(f x:X)) z (xe j)) =
    λ z=>(fderiv O f z (xe j):X):=by
    funext z;have h:=(xt (xc hf z)).fderiv;change (fderiv O (Complex.ofRealCLM ∘ f) z) (xe j)=_;rw[h];rfl
   change wz j k (λ z=>fderiv O (λ x=>(f x:X)) z (xe j))=_;rw[hfd];exact ih ((wW hf _))
lemma kN {d:ℕ}(j ℓ:Fin d) (k:ℕ) (r:O) {f:xH d->O}(hf:z0 f):wl j k (dq ℓ r f)=dq ℓ r (wl j k f):=by
 induction k generalizing f with
 | zero=>rfl
 | succ k ih =>
   have h0:(λ z=>fderiv O (dq ℓ r f) z (xe j)) =
    dq ℓ r (λ z=>fderiv O f z (xe j)):=by
    funext z;exact w3 ℓ j r (hf.of_le (Z0)) z
   change wl j k (λ z=>fderiv O (dq ℓ r f) z (xe j))=_;rw[h0];exact ih ((wW hf _))
lemma kl {d:ℕ}(j:Fin d) (k:ℕ) (t:xH d) {f:xH d->O}(hf:z0 f):wl j k (λ z=>f (z+t))=λ z=>wl j k f (z+t):=by
 induction k generalizing f with
 | zero=>rfl
 | succ k ih =>
   have h0:(λ z=>fderiv O (λ x=>f (x+t)) z (xe j)) =
    λ z=>fderiv O f (z+t) (xe j):=by
    funext z
    have h:=((hf.differentiable (by simp) (z+t)).hasFDerivAt.comp z
     ((YG z).add (J5 t z))).fderiv
    change fderiv O (f ∘ (id+λ _=>t)) z (xe j)=_;rw[h];simp
   change wl j k (λ z=>fderiv O (λ x=>f (x+t)) z (xe j))=_;rw[h0];exact ih ((wW hf _))
lemma kJ {d:ℕ}(j:Fin d) (k:ℕ) {u v:xH d->O}(hu:z0 u) (hv:z0 v) (z:xH d):wl j k (λ x=>u x*v x) z = ∑ m ∈ jh (k+1),(Nat.choose k m:O) * wl j m u z*wl j (k-m) v z:=by
 induction k generalizing u v z with
 | zero=>simp[wl]
 | succ k ih =>
   have h3:(λ x=>fderiv O (λ y=>u y*v y) x (xe j)) =
    λ x=>fderiv O u x (xe j)*v x+u x*fderiv O v x (xe j):=by
    funext x
    have h:=((xc hu x).mul
     (xc hv x)).fderiv
    change fderiv O (u*v) x (xe j)=_;rw[h];simp only[Wy,Wb,smul_eq_mul];ring
   have h5:∀ (f₁ f₂:xH d->O),z0 f₁->z0 f₂->wl j k (λ x=>f₁ x+f₂ x) z=wl j k f₁ z+wl j k f₂ z:=by
    clear*-
    intro f₁ f₂ hf₁ hf₂
    induction k generalizing f₁ f₂ with
    | zero=>rfl
    | succ k ihk =>
      have h4:(λ x=>fderiv O (λ y=>f₁ y+f₂ y) x (xe j)) =
       λ x=>fderiv O f₁ x (xe j)+fderiv O f₂ x (xe j):=by
       funext x
       have h:=((hf₁.differentiable (by simp) x).hasFDerivAt.add
        (hf₂.differentiable (by simp) x).hasFDerivAt).fderiv
       change fderiv O (f₁+f₂) x (xe j)=_;rw[h];simp
      change wl j k _ z=_;rw[h4];exact ihk _ _ ((hf₁.fderiv_right (m:=Z8) (by simp)).clm_apply Qo) ((hf₂.fderiv_right (m:=Z8) (by simp)).clm_apply Qo)
   have h8:=(hu.fderiv_right (m:=Z8) (by simp)).clm_apply (Qo (c:=xe j));have h9:=(hv.fderiv_right (m:=Z8) (by simp)).clm_apply (Qo (c:=xe j));change wl j k (λ x=>fderiv O (λ y=>u y*v y) x (xe j)) z=_;rw[h3,h5 _ _ (h8.mul hv) (hu.mul h9),ih h8 hv z,ih hu h9 z];have h0:∀ (m:ℕ) (f:xH d->O),wl j m (λ x=>fderiv O f x (xe j)) z=wl j (m+1) f z:=λ _ _=>rfl;simp_rw[h0];rw[Zq _ (k+1),ZC _ k];simp only[Zz,Nat.cast_one,QW,Nat.sub_zero,Nat.choose_self,Nat.sub_self,mul_one];have h2:=Zq (λ m=>(Nat.choose k m:O)*wl j m u z*wl j (k-m+1) v z) k;simp only[Zz,Nat.cast_one,QW,Nat.sub_zero] at h2;rw[h2];have h6:∑ m ∈ jh k,(Nat.choose k m:O)*wl j (m+1) u z*wl j (k-m) v z +∑ m ∈ jh k,(Nat.choose k (m+1):O)*wl j (m+1) u z*wl j (k-(m+1)+1) v z =
    ∑ m ∈ jh k,(Nat.choose (k+1) (m+1):O)*wl j (m+1) u z*wl j (k-m) v z:=by
    rw[<-Qz];refine yp rfl λ m hm=>?_;have hlt:m < k:=Finset.mem_range.mp hm;have h7:k-(m+1)+1=k-m:=by omega
    rw[h7,Nat.choose_succ_succ k m,Nat.cast_add];ring
   have h1:∑ m ∈ jh (k+1),(Nat.choose (k+1) (m+1):O) * wl j (m+1) u z*wl j (k+1-(m+1)) v z =
    (∑ m ∈ jh k,(Nat.choose (k+1) (m+1):O) * wl j (m+1) u z*wl j (k-m) v z) +
    wl j (k+1) u z*v z:=by
    rw[ZC];simp[wl]
   have h0v:wl j 0 v z=v z:=rfl;have h0u:wl j 0 u z=u z:=rfl;rw[h1,h0v,h0u];linarith only [h6]
lemma q7 {d:ℕ}(s:ℕ) {ζ:xH d->O}{R_ζ K:O}(h4:0 ≤ K) (hζ_cd:ContDiff O Z8 ζ) (hζ_cs:Q1 ζ) (hζ_sub:tsupport ζ ⊆ Metric.ball (wx d) R_ζ) (hRζ_cube:Metric.ball (wx d) R_ζ ⊆ x9 d):∃ C:O,0 ≤ C ∧ ∀ {a:xH d->O},z0 a->(∀ z ∈ tsupport ζ,|a z| ≤ K)->(∀ j:Fin d,∀ m ≤ 2*(s+d),∀ z ∈ tsupport ζ,|wl j m a z| ≤ K) -> ∀ (w:xH d->O),Continuous w->Summable (λ n:xL d=>xz s w n)->Summable (λ n:xL d=>xi n^s*‖xm (λ z=>(ζ z*a z)*w z) n‖^2) ∧ xI s (xm (λ z=>(ζ z*a z)*w z)) ≤ C*xI s (xm w):=by
 let N:ℕ:=2*(s+d)
 have h6:∀ (f:xH d->O),Continuous f →∃ M:O,0 ≤ M ∧ ∀ z ∈ tsupport ζ,|f z| ≤ M:=λ f hf=>by
  obtain ⟨M,hM⟩:=hζ_cs.isCompact.exists_bound_of_continuousOn hf.continuousOn;exact ⟨max M 0,QN _ _,λ z hz=>(hM z hz).trans (QP _ _)⟩
 obtain ⟨Mζ0,hMζ0_nn,hMζ0⟩:=h6 ζ hζ_cd.continuous;choose Mζ hMζ_nn hMζ using λ (j:Fin d) (m:ℕ) => h6 (wl j m ζ) (qL j m hζ_cd).continuous;let hb:O:=Mζ0*K+∑ j:Fin d,∑ m ∈ jh (N+1),(Nat.choose N m:O)*Mζ j m*K;have h0:0<=hb:=K2 (Q5 hMζ0_nn h4)
  (yr λ j _=>yr λ m _ => Q5 (Q5 (QE _) (hMζ_nn j m)) h4)
 obtain ⟨Cb,hCb_nn,hCb⟩:=ql (d:=d) s h0;let C:O:=(Z9 2^s*Cb)^2;refine ⟨C,Q4 _,λ {a} ha_cd ha0 ham w hw_c hw_s=>?_⟩;let b:xH d->O:=λ z=>ζ z*a z;have h9:z0 b:=hζ_cd.mul ha_cd;have hh:Q1 b:=Z2 hζ_cs.isCompact λ z hz=>by by_contra hn;exact hz (by simp[b,Q0 hn])
 have hd:tsupport b ⊆ x9 d:=(Qq λ z hz=>by by_contra hn;exact hz (by simp[b,Za hn])).trans (hζ_sub.trans hRζ_cube)
 have h7:z0 (λ z=>(b z:X)):=xv h9;have h8:Q1 (λ z=>(b z:X)):=hh.comp_left Ky;have h5:tsupport (λ z=>(b z:X)) ⊆ x9 d:=(Qq λ z hz=>by by_contra hn;exact hz (by simp[Za hn])).trans hd
 have he:∀ z ∈ x4 d,‖(b z:X)‖ ≤ hb:=λ z _=>by
  rw[Qg,QJ]
  by_cases hz:z ∈ tsupport ζ
  · have h1 : |b z| <= Mζ0*K:=by
     dsimp[b];rw[Kj];exact KJ (hMζ0 z hz) (ha0 z hz) (QI _) hMζ0_nn
    exact h1.trans (W6 (yr λ j _=>yr λ m _ => Q5 (Q5 (QE _) (hMζ_nn j m)) h4))
  · simp only[b,Q0 hz,Kn,Xo];exact h0
 have hg:∀ j:Fin d,∀ z ∈ x4 d,‖wz j N (λ x=>(b x:X)) z‖ ≤ hb:=λ j z _=>by
  rw[qT j N h9,Qg,QJ]
  by_cases hz:z ∈ tsupport ζ
  · rw[kJ j N hζ_cd ha_cd z]
    have h1 : |∑ m ∈ jh (N+1),(Nat.choose N m:O) * wl j m ζ z*wl j (N-m) a z| ≤
     ∑ m ∈ jh (N+1),(Nat.choose N m:O)*Mζ j m*K:=by
     calc _ ≤ ∑ m ∈ jh (N+1),|(Nat.choose N m:O) * wl j m ζ z*wl j (N-m) a z|:=K7 _ _
       _ ≤ ∑ m ∈ jh (N+1),(Nat.choose N m:O)*Mζ j m*K:=
           yq λ m _=>by
             rw[Kj,Kj,Km (QE _)];exact KJ (j6 (hMζ j m z hz) (QE _)) (ham j (N-m) (Nat.sub_le N m) z hz) (QI _) (Q5 (QE _) (hMζ_nn j m))
    have h2:=Zf
     (f:=λ j:Fin d=>∑ m ∈ jh (N+1),(Nat.choose N m:O)*Mζ j m*K) (λ j _=>yr λ m _ => Q5 (Q5 (QE _) (hMζ_nn j m)) h4) (Qh j)
    linarith only [h1,h2,Q5 hMζ0_nn h4]
  · have hj:∀ (m:ℕ) (f:xH d->O),z ∉ tsupport f->wl j m f z=0:=by
     intro m;induction m with
     | zero=>intro f hf;exact j5 hf
     | succ m ihm =>
       intro f hf;apply ihm;intro hm
       have:tsupport (λ x=>fderiv O f x (xe j)) ⊆ tsupport f:=(Qq λ x hx=>by by_contra hn;apply hx;simp[Za hn]).trans (QU O)
       exact hf (this hm)
    have hzb:z ∉ tsupport b:=λ hm=>hz <|
     (Qq λ x hx=>by by_contra hn;apply hx;simp[b,Za hn]) hm
    rw[hj N b hzb,Xo];exact h0
 obtain ⟨hc,hi⟩:=hCb h7 h8 h5 he hg;have h3:∀ (x:X) (n:xL d),(Real.sqrt (xi n)^s*‖x‖)^2=xi n^s*‖x‖^2:=λ x n=>by rw[QG,<-Kh,Kr s 2,Kh,Qj (wF n).le]
 have hy:=kz s hc (hw_s.congr λ n=>(h3 _ n).symm);have ha:∀ n:xL d,xm (λ z=>(b z)*w z) n =
  ∑' m:xL d,xm b (n-m)*xm w m:=λ n=>by
  have heq:(λ z:xH d=>((b z*w z:O):X))=λ z=>(b z:X)*(w z:X):=by funext z;exact WK _ _
  dsimp[xm];rw[heq];exact kn h7 h8 h5 (Ze.comp hw_c) n
 refine ⟨hy.2.1.congr λ n=>by rw[h3,<-ha n],?_⟩
 unfold xI
 calc ∑' n:xL d,xz s (λ z=>b z*w z) n
     = ∑' n:xL d,(Real.sqrt (xi n)^s * ‖∑' m:xL d,xm b (n-m)*xm w m‖)^2:=QV λ n=>by dsimp[xz];rw[ha n,<-h3]
   _ ≤ (Z9 2^s*∑' m:xL d,Z9 (xi m)^s*‖xm b m‖)^2 * ∑' m:xL d,(Z9 (xi m)^s*‖xm w m‖)^2:=hy.2.2
   _ ≤ C*∑' m:xL d,(Z9 (xi m)^s*‖xm w m‖)^2:=Q8 (pow_le_pow_left₀ (Q5 (by positivity) (K8 λ _=>by positivity)) (Q3 hi (by positivity)) 2) (K8 λ _=>Q4 _)
   _=C*∑' m:xL d,xz s w m:=by congr 1;exact QV λ m=>h3 _ m
lemma qh {d:ℕ}(s:ℕ) (ℓ:Fin d) {ζ a:xH d->O}{R_ζ R_out ρ δ:O}(hζ_cd:ContDiff O Z8 ζ) (hζ_cs:Q1 ζ) (hζ_sub:tsupport ζ ⊆ Metric.ball (wx d) R_ζ) (hRζ_cube:Metric.ball (wx d) R_ζ ⊆ x9 d) (ha_cd:z0 a) (h5:∀ z ∈ tsupport ζ,∀ t:xH d,dist t 0 < ρ -> ∀ s':O,|s'| < δ -> z+t+s' • xe ℓ ∈ Metric.closedBall (wx d) R_out):∃ C:O,0 ≤ C ∧ ∀ (t:xH d),dist t 0 < ρ -> ∀ (r:O),r ≠ 0 -> |r| < δ -> ∀ (w:xH d->O),Continuous w->Summable (λ n:xL d=>xz s w n)->Summable (λ n:xL d=>xi n^s*‖xm (λ z=>(ζ z*dq ℓ r a (z+t))*w z) n‖^2) ∧ xI s (xm (λ z=>(ζ z*dq ℓ r a (z+t))*w z)) ≤ C*xI s (xm w):=by
 let N:ℕ:=2*(s+d);have hcb:IsCompact (Metric.closedBall (wx d) R_out):=QY _ _
 have h3:∀ (f:xH d->O),Continuous f →∃ M:O,0 ≤ M ∧ ∀ y ∈ Metric.closedBall (wx d) R_out,|f y| ≤ M:=λ f hf=>by
  obtain ⟨M,hM⟩:=hcb.exists_bound_of_continuousOn hf.continuousOn;exact ⟨max M 0,QN _ _,λ y hy=>(hM y hy).trans (QP _ _)⟩
 choose Ma hMa_nn hMa using λ (j:Fin d) (m:ℕ) => h3 (λ y=>fderiv O (wl j m a) y (xe ℓ)) (((qL j m ha_cd).continuous_fderiv (by simp)).clm_apply Qk);obtain ⟨Ma0,h0,h8⟩:=h3 (λ y=>fderiv O a y (xe ℓ)) ((wT ha_cd _));let K:O:=Ma0+∑ j:Fin d,∑ m ∈ jh (N+1),Ma j m;have h7:0<=K:=K2 h0 (yr λ _ _=>yr λ _ _=>hMa_nn _ _);obtain ⟨C,h6,hC⟩:=q7 s h7 hζ_cd hζ_cs hζ_sub hRζ_cube;refine ⟨C,h6,λ t ht r hr hr_lt w hw_c hw_s=>?_⟩;have h9:z0 (λ z=>dq ℓ r a (z+t)):=(((ha_cd.comp (contDiff_id.add Qo)).sub ha_cd).div_const _).comp (contDiff_id.add Qo);have hcd1:ContDiff O 1 (λ z=>dq ℓ r a (z+t)):=h9.of_le (Z0);have h4:∀ (f:xH d->O) (M:O),z0 f →(∀ y ∈ Metric.closedBall (wx d) R_out,|fderiv O f y (xe ℓ)| ≤ M) →
  ∀ z ∈ tsupport ζ,|dq ℓ r f (z+t)| ≤ M:=λ f M hf hM z hz =>
  qw ℓ hr (hf.of_le (Z0)) (z+t)
   λ τ hτ=>hM _ (h5 z hz t ht (τ*r) (by rw[Kj,Km hτ.1];exact Wd (Kk (QI r) hτ.2) hr_lt))
 refine hC h9 (λ z hz=>(h4 a Ma0 ha_cd h8 z hz).trans (W6 (yr λ _ _=>yr λ _ _=>hMa_nn _ _))) (λ j m hm z hz=>?_) w hw_c hw_s
 have heq:wl j m (λ x=>dq ℓ r a (x+t)) z=dq ℓ r (wl j m a) (z+t):=by
  have h1:=kl j m t (f:=dq ℓ r a)
   (((ha_cd.comp (contDiff_id.add Qo)).sub ha_cd).div_const _)
  rw[congrFun h1 z,congrFun (kN j ℓ m r ha_cd) (z+t)]
 rw[heq];refine (h4 (wl j m a) (Ma j m) (qL j m ha_cd) (hMa j m) z hz).trans ?_;have h1:=Zf (f:=λ m=>Ma j m) (λ _ _=>hMa_nn j _)
  (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
 have h2:=Zf (f:=λ j:Fin d=>∑ m ∈ jh (N+1),Ma j m)
  (λ _ _=>yr λ _ _=>hMa_nn _ _) (Qh j)
 linarith only [h1,h2,h0]
end
noncomputable section
lemma k7 {d:ℕ}{f:xH d->O}{t:xH d}(h4:tsupport f ⊆ x9 d) (h3:tsupport (λ z=>f (z+t)) ⊆ x9 d) (n:xL d):‖xl (λ z=>(f (z+t):X)) n‖=‖xm f n‖:=by
 have heq:xl (λ z=>(f (z+t):X)) n =
  jk ((2*Zp*∑ k:Fin d,(n k:O)*t k:O)*Zi) * xm f n:=by
  unfold xm xl;have h1:∫ z in x4 d,(f (z+t):X)*wU (-n) z =
   ∫ z,(f (z+t):X)*wU (-n) z:=by
   rw[<-QC (K1 λ _=>QM)];refine Qb (Qd _ λ z=>?_)
   by_cases hz:z ∈ x4 d
   · simp[hz]
   · rw[Set.indicator_of_notMem hz]
     have h0:f (z+t)=0:=j5 (f:=λ x=>f (x+t))
      λ hm=>hz λ k _=>Kx (h3 hm k trivial)
     simp[h0]
  have h2:∫ z in x4 d,(f z:X)*wU (-n) z =
   ∫ z,(f z:X)*wU (-n) z:=by
   rw[<-QC (K1 λ _=>QM)];refine Qb (Qd _ λ z=>?_)
   by_cases hz:z ∈ x4 d
   · simp[hz]
   · rw[Set.indicator_of_notMem hz]
     have h0:f z=0:=j5 λ hm => hz λ k _=>Kx (h4 hm k trivial);simp[h0]
  rw[h1,h2,<-Qa];have h5:=Kb (μ:=(volume:Measure (xH d)))
   (λ y:xH d=>(f y:X)*wU (-n) (y-t)) t
  simp only[Ka] at h5
  rw[show ∫ z,(f (z+t):X)*wU (-n) z =
   ∫ y,(f y:X)*wU (-n) (y-t) from h5]
  refine Qb (Qd _ λ y=>?_);have hch:wU (-n) (y-t) =
   jk ((2*Zp*∑ k:Fin d,(n k:O)*t k:O)*Zi)*wU (-n) y:=by
   unfold wU;rw[<-Yx];congr 1;push_cast;simp only[Pi.neg_apply,Int.cast_neg,Pi.sub_apply,J2];have hs:∑ k:Fin d,(-(n k:X))*((y k:X)-(t k:X)) =
    (∑ k:Fin d,(n k:X)*(t k:X))+∑ k:Fin d,(-(n k:X))*(y k:X):=by
    rw[<-Qz];exact Qf rfl λ _ _=>by ring
   rw[hs];ring
  dsimp only;rw[hch];ring
 rw[heq,Qp,X9,QW]
lemma ku {d:ℕ}(k:ℕ) {f:ℕ -> xH d->O}{u:xL d->X}{ε:ℕ -> O}(h0:∀ N,z0 (f N)) (h6:∀ N,Q1 (f N)) (h3:∀ N,tsupport (f N) ⊆ x9 d) (h8:∀ n,Tendsto (λ N=>xm (f N) n) atTop (𝓝 (u n))) (h4:∀ N M,xI k (xm (λ z=>f N z-f M z)) ≤ (ε N+ε M)^2) (hε_lim:Tendsto ε atTop (𝓝 0)) (N:ℕ):Summable (λ n:xL d=>xi n^k*‖xm (f N) n-u n‖^2) ∧ xI k (λ n=>xm (f N) n-u n) ≤ ε N^2:=by
 have hK:IsCompact (closure (x4 d)):=by exact xg
 have h5:∀ M n,xm (λ z=>f N z-f M z) n =
  xm (f N) n-xm (f M) n:=λ M n=>by
  have h9:Continuous (wU (-n)):=by unfold wU;fun_prop
  unfold xm xl;have hi1:IntegrableOn (λ z=>(f N z:X)*wU (-n) z) (x4 d):=(((Ze.comp (h0 N).continuous).mul h9).continuousOn.integrableOn_compact hK).mono_set Qw;have hi2:IntegrableOn (λ z=>(f M z:X)*wU (-n) z) (x4 d):=(((Ze.comp (h0 M).continuous).mul h9).continuousOn.integrableOn_compact hK).mono_set Qw
  rw[show (λ z=>((f N z-f M z:O):X)*wU (-n) z) =
   λ z=>(f N z:X)*wU (-n) z-(f M z:X)*wU (-n) z by
   funext z;push_cast;ring,integral_sub hi1 hi2]
 have h7:∀ F:Finset (xL d),∑ n ∈ F,xi n^k*‖xm (f N) n-u n‖^2 ≤ ε N^2:=λ F=>by
  refine XA (QK F λ n _=>((tendsto_const_nhds.sub (h8 n)).norm.pow 2).const_mul (xi n^k)) (by simpa using ((KS (x:=ε N)).add hε_lim).pow 2) (K5 λ M=>?_);have hsM:Summable (λ n:xL d=>xz k (λ z=>f N z-f M z) n):=qB k ((h0 N).sub (h0 M)) ((h6 N).sub (h6 M)) ((Qq (Ww (f N) (f M))).trans (by rw[WE];exact WP (h3 N) (h3 M)));have h1:=hsM.sum_le_tsum F λ n _=>Q5 (Qt (wF n).le k) (Q4 _);have h2:=h4 N M;unfold xI at h2;simp_rw[h5 M] at h1 h2;exact h1.trans h2
 have hS:=Ke (λ n=>Q5 (Qt (wF n).le k) (Q4 _)) h7;exact ⟨hS,hS.tsum_le_of_sum_le h7⟩
lemma qF {d:ℕ}{f g:xH d->O}(h8:Continuous f) (h7:Continuous g) (h4:Q1 g) (h3:Integrable (λ z=>(f z)^2)) :
 |∫ z,f z*g z| <= Z9 (∫ z,(f z)^2)*Z9 (∫ z,(g z)^2):=by
 have h6:Integrable (λ z=>(g z)^2):=x2 h7 h4;have h1:Integrable (λ z=>f z*g z):=qV h8 h7 h4
 have h5:∀ t:O,0 ≤ (∫ z,(f z)^2)*t^2+2*(∫ z,f z*g z)*t+∫ z,(g z)^2:=λ t=>by
  have ha:0 <= ∫ z,(t*f z+g z)^2:=Qi λ _=>Q4 _;have h9:(λ z=>(t*f z+g z)^2)=λ z=>t^2*(f z)^2+(2*t)*(f z*g z)+(g z)^2:=by funext z;ring
  rw[h9,Qy (f:=λ z=>t^2*(f z)^2+(2*t)*(f z*g z)) ((h3.const_mul _).add (h1.const_mul _)) h6,Qy (f:=λ z=>t^2*(f z)^2) (h3.const_mul _) (h1.const_mul _),
   Qa,Qa] at ha
  linarith only [ha]
 have hcs:(∫ z,f z*g z)^2<=(∫ z,(f z)^2)*∫ z,(g z)^2:=by
  by_cases hA:∫ z,(f z)^2=0
  · rw[hA,Kn];by_contra hpos;push Not at hpos
    have hne:∫ z,f z*g z ≠ 0:=λ h0=>by simp[h0] at hpos
    have hq:=h5 (-((∫ z,(g z)^2)+1)/(2*∫ z,f z*g z));rw[hA,Kn,zero_add] at hq;have hs:2*(∫ z,f z*g z)*(-((∫ z,(g z)^2)+1)/(2*∫ z,f z*g z))=-((∫ z,(g z)^2)+1):=by field_simp [hne]
    rw[hs] at hq;linarith
  · have h2:0 < ∫ z,(f z)^2:=YD (Qi λ _=>Q4 _) (Ne.symm hA)
    have hq:=h5 (-(∫ z,f z*g z)/∫ z,(f z)^2);have hm:=j6 hq h2.le;have hs:(∫ z,(f z)^2)*((∫ z,(f z)^2)*(-(∫ z,f z*g z)/∫ z,(f z)^2)^2 +2*(∫ z,f z*g z)*(-(∫ z,f z*g z)/∫ z,(f z)^2)+∫ z,(g z)^2) =
     (∫ z,(f z)^2)*(∫ z,(g z)^2)-(∫ z,f z*g z)^2:=by
     field_simp [KX h2];ring
    linarith only [hm,hs]
 exact Xq (by rwa[QG,Qj (Qi λ _=>Q4 _),Qj (Qi λ _=>Q4 _)]) (Q5 (Qm _) (Qm _))
lemma k0 {d:ℕ}{R_U R_out ρ:O}(L:U2 d R_out) (hb:∀ z ∈ Metric.ball (wx d) R_U,∀ t:xH d,dist t 0 < ρ -> z+t ∈ Metric.closedBall (wx d) R_out) :
 ∃ C:O,0 ≤ C ∧∀ (t:xH d),dist t 0 < ρ →
  ∀ {w φ:xH d->O},z0 w->Q1 w->ContDiff O Z8 φ -> Q1 φ -> tsupport φ ⊆ Metric.ball (wx d) R_U →
   |∫ z,((∑ i:Fin d,∑ k:Fin d,L.a i k (z+t)*fderiv O w z (xe i)*fderiv O φ z (xe k)) +L.c (z+t)*w z*φ z)| ≤ C*xj w*xj φ:=by
 have hcb:IsCompact (Metric.closedBall (wx d) R_out):=QY _ _
 have he:∀ f:xH d->O,Continuous f -> ∃ M:O,0 ≤ M ∧ ∀ y ∈ Metric.closedBall (wx d) R_out,|f y| ≤ M:=
  λ f hf=>by
   obtain ⟨M,hM⟩:=hcb.exists_bound_of_continuousOn hf.continuousOn;exact ⟨max M 0,QN _ _,λ y hy=>(hM y hy).trans (QP _ _)⟩
 choose Mai hMai_nn hMai using λ i k=>he (L.a i k) (L.ha_cd i k).continuous;let Ma:O:=∑ i:Fin d,∑ k:Fin d,Mai i k;have h2:0<=Ma:=yr λ _ _=>yr λ _ _=>hMai_nn _ _;have hMa:∀ y ∈ Metric.closedBall (wx d) R_out,∀ i k,|L.a i k y| ≤ Ma:=λ y hy i k => (hMai i k y hy).trans ((Zf (f:=λ q=>Mai i q) (λ _ _=>hMai_nn _ _) (Qh k)).trans (Zf (f:=λ p=>∑ q,Mai p q) (λ _ _=>yr λ _ _=>hMai_nn _ _) (Qh i)));obtain ⟨Mc,h3,hMc⟩:=he L.c L.hc_cd.continuous;refine ⟨(d:O)^2*Ma+Mc,by positivity,λ t ht {w φ} hw_cd hw_cs hφ_cd hφ_cs hφ_sub=>?_⟩;have h1:∀ i,Continuous (λ z=>fderiv O w z (xe i)):=λ i => (wT hw_cd _);have hdφ_c:∀ k,Continuous (λ z=>fderiv O φ z (xe k)):=λ k => (hφ_cd.continuous_fderiv (by simp)).clm_apply Qk;have ha:∀ i,Q1 (λ z=>fderiv O w z (xe i)):=λ i=>qm i hw_cs;have hdφ_cs:∀ k,Q1 (λ z=>fderiv O φ z (xe k)):=λ k=>qm k hφ_cs;have h5:Real.sqrt (∫ z,(w z)^2)<=xj w:=QQ (W6 (yr λ _ _=>Qi λ _=>Q4 _));have hnorm_φ0:Real.sqrt (∫ z,(φ z)^2)<=xj φ:=QQ (W6 (yr λ _ _=>Qi λ _=>Q4 _));have h6:∀ i,Real.sqrt (∫ z,(fderiv O w z (xe i))^2) ≤ xj w:=λ i => QQ ((Zf (f:=λ i=>∫ z,(fderiv O w z (xe i))^2) (λ _ _=>Qi λ _=>Q4 _) (Qh i)).trans (Zy (Qi λ _=>Q4 _)));have hnorm_φk:∀ k,Real.sqrt (∫ z,(fderiv O φ z (xe k))^2) ≤ xj φ:=λ k => QQ ((Zf (f:=λ k=>∫ z,(fderiv O φ z (xe k))^2) (λ _ _=>Qi λ _=>Q4 _) (Qh k)).trans (Zy (Qi λ _=>Q4 _)));have h4:∀ i k,Integrable (λ z=>L.a i k (z+t)*fderiv O w z (xe i)*fderiv O φ z (xe k)):=λ i k=>qV (((L.ha_cd i k).continuous.comp (continuous_id.add y9)).mul (h1 i)) (hdφ_c k) (hdφ_cs k);have hc:Integrable (λ z=>L.c (z+t)*w z*φ z):=qV ((L.hc_cd.continuous.comp (continuous_id.add y9)).mul hw_cd.continuous) hφ_cd.continuous hφ_cs;rw[Qy (Qx _ λ i _=>Qx _ λ k _=>h4 i k) hc,Ku _ λ i _=>Qx _ λ k _=>h4 i k];have h7:∀ i k,|∫ z,L.a i k (z+t)*fderiv O w z (xe i)*fderiv O φ z (xe k)| ≤
  Ma*xj w*xj φ:=λ i k=>by
  calc |∫ z,L.a i k (z+t)*fderiv O w z (xe i)*fderiv O φ z (xe k)|
      <= ∫ z,|L.a i k (z+t)*fderiv O w z (xe i)*fderiv O φ z (xe k)|:=KB
    _ <= ∫ z,Ma*|fderiv O w z (xe i)| *|fderiv O φ z (xe k)|:=
        QA (Qd _ λ _=>QI _) (qV (y9.mul (h1 i).abs) (hdφ_c k).abs (Z2 (hdφ_cs k).isCompact λ z hz=>by
              by_contra hn;exact hz (by simp[Q0 hn])))
          (Qd _ λ z=>by
           by_cases hz:z ∈ tsupport φ
           · dsimp only;rw[Kj,Kj]
             exact j7 (j7 (hMa _ (hb z (hφ_sub hz) t ht) i k) (QI _)) (QI _)
           · have h0:fderiv O φ z (xe k)=0:=by
              have hfz:fderiv O φ z=0:=j5 λ hm=>hz (QU O hm);simp[hfz]
             simp[h0])
    _=Ma*∫ z,|fderiv O w z (xe i)| *|fderiv O φ z (xe k)|:=by rw[<-Qa];exact Qb (Qd _ λ z=>by ring)
    _<=Ma*(Z9 (∫ z,|fderiv O w z (xe i)|^2)*Z9 (∫ z,|fderiv O φ z (xe k)|^2)):=
     j6 ((Wt _).trans (qF (h1 i).abs (hdφ_c k).abs (Z2 (hdφ_cs k).isCompact λ z hz=>by
        by_contra hn;exact hz (by simp[Q0 hn]))
       (((h1 i).abs.pow 2).integrable_of_hasCompactSupport (xE (ha i) _ λ z h0=>by simp[h0])))) h2
    _<=Ma*(xj w*xj φ):=by
     simp_rw[KF];exact j6 (KJ (h6 i) (hnorm_φk k) (yi _) (yi _)) h2
    _=Ma*xj w*xj φ:=by ring
 have h9 : |∫ z,L.c (z+t)*w z*φ z| <= Mc*xj w*xj φ:=by
  calc |∫ z,L.c (z+t)*w z*φ z|
      <= ∫ z,|L.c (z+t)*w z*φ z|:=KB
    _ <= ∫ z,Mc*|w z| *|φ z|:=
        QA (Qd _ λ _=>QI _) (qV (y9.mul hw_cd.continuous.abs) hφ_cd.continuous.abs (Z2 hφ_cs.isCompact λ z hz=>by
              by_contra hn;exact hz (by simp[Q0 hn])))
          (Qd _ λ z=>by
           by_cases hz:z ∈ tsupport φ
           · dsimp only;rw[Kj,Kj]
             exact j7 (j7 (hMc _ (hb z (hφ_sub hz) t ht)) (QI _)) (QI _)
           · simp[Q0 hz])
    _=Mc*∫ z,|w z| *|φ z|:=by rw[<-Qa];exact Qb (Qd _ λ z=>by ring)
    _<=Mc*(Z9 (∫ z,|w z|^2)*Z9 (∫ z,|φ z|^2)):=
     j6 ((Wt _).trans (qF hw_cd.continuous.abs hφ_cd.continuous.abs (Z2 hφ_cs.isCompact λ z hz=>by
        by_contra hn;exact hz (by simp[Q0 hn]))
       (x2 hw_cd.continuous.abs (hw_cs.comp_left Xo)))) h3
    _<=Mc*(xj w*xj φ):=by
     simp_rw[KF];exact j6 (KJ h5 hnorm_φ0 (yi _) (yi _)) h3
    _=Mc*xj w*xj φ:=by ring
 have h8 : |∑ i:Fin d,∫ z,∑ k:Fin d,L.a i k (z+t)*fderiv O w z (xe i)*fderiv O φ z (xe k)| ≤
  (d:O)^2*Ma*xj w*xj φ:=by
  calc _ ≤ ∑ i:Fin d,|∫ z,∑ k:Fin d,L.a i k (z+t)*fderiv O w z (xe i)*fderiv O φ z (xe k)|:=
        K7 _ _
    _ = ∑ i:Fin d,|∑ k:Fin d,∫ z,L.a i k (z+t)*fderiv O w z (xe i)*fderiv O φ z (xe k)|:=Qf rfl λ i _=>by rw[Ku _ λ k _=>h4 i k]
    _ ≤ ∑ i:Fin d,∑ k:Fin d,|∫ z,L.a i k (z+t)*fderiv O w z (xe i)*fderiv O φ z (xe k)|:=yq λ i _=>K7 _ _
    _ ≤ ∑ _i:Fin d,∑ _k:Fin d,Ma*xj w*xj φ:=yq λ i _=>yq λ k _=>h7 i k
    _=(d:O)^2*Ma*xj w*xj φ:=by simp;ring
 exact (ZY _ _).trans (by linarith only [h8,h9])
end
noncomputable section
lemma xf {d:ℕ}:IsCompact (closure (x4 d)):=by exact xg
lemma wh {d:ℕ}{f:xH d->O}(hf:Continuous f) (n:xL d):IntegrableOn (λ z=>(f z:X)*wU (-n) z) (x4 d):=(((Ze.comp hf).mul (by unfold wU;fun_prop)).continuousOn.integrableOn_compact xf).mono_set Qw
lemma xn {d:ℕ}{f g:xH d->O}(hf:Continuous f) (hg:Continuous g) (n:xL d):xm (λ z=>f z-g z) n=xm f n-xm g n:=by
 unfold xm xl
 rw[show (λ z=>((f z-g z:O):X)*wU (-n) z) =
  λ z=>(f z:X)*wU (-n) z-(g z:X)*wU (-n) z by funext z;push_cast;ring,integral_sub (wh hf n) (wh hg n)]
lemma xo {d:ℕ}{f g:xH d->O}(hf:Continuous f) (hg:Continuous g) (n:xL d):xm (λ z=>f z+g z) n=xm f n+xm g n:=by
 unfold xm xl
 rw[show (λ z=>((f z+g z:O):X)*wU (-n) z) =
  λ z=>(f z:X)*wU (-n) z+(g z:X)*wU (-n) z by funext z;push_cast;ring,Qy (wh hf n) (wh hg n)]
lemma x6 {d:ℕ}{f g:xH d->O}(hf:Q1 f):Q1 (λ z=>f z*g z):=xE hf _ λ z h0=>by simp[h0]
lemma xa {d:ℕ}{f g:xH d->O}{S:Set (xH d)}(hf:tsupport f ⊆ S):tsupport (λ z=>f z*g z) ⊆ S:=(Qq λ z hz=>by by_contra hn;exact hz (by simp[Za hn])).trans hf
lemma xd {d:ℕ}{f g:xH d->O}{S:Set (xH d)}(hf:tsupport f ⊆ S) (hg:tsupport g ⊆ S):tsupport (λ z=>f z-g z) ⊆ S:=(Qq (Ww f g)).trans (by rw[WE];exact WP hf hg)
lemma x8 {d:ℕ}{f g:xH d->O}{S:Set (xH d)}(hf:tsupport f ⊆ S) (hg:tsupport g ⊆ S):tsupport (λ z=>f z+g z) ⊆ S:=(Qq (ZN f g)).trans (by rw[WE];exact WP hf hg)
lemma xu {d:ℕ}(k:Fin d) {f:xH d->O}{S:Set (xH d)}(hf:tsupport f ⊆ S):tsupport (λ z=>fderiv O f z (xe k)) ⊆ S:=(Qq λ z hz=>by by_contra hn;apply hz;simp[Za hn]).trans ((QU O).trans hf)
lemma wq {d:ℕ}{φ:xH d->O}{z:xH d}(hz:z ∉ tsupport φ) (k:Fin d):fderiv O φ z (xe k)=0:=by
 have:fderiv O φ z=0:=j5 λ hm=>hz (QU O hm)
 simp[this]
lemma wY {d:ℕ}(n:ℕ) {f:xH d->O}(hf:z0 f):ContDiff O n f:=hf.of_le (Z0)
lemma xM {d:ℕ}(k:Fin d) {f:xH d->O}(hf:z0 f):z0 (λ z=>fderiv O f z (xe k)):=(wW hf _)
lemma xF {d:ℕ}(ℓ:Fin d) (r:O) {f:xH d->O}(hf:z0 f):z0 (dq ℓ r f):=((hf.comp (contDiff_id.add Qo)).sub hf).div_const _
lemma wR {d:ℕ}(ℓ:Fin d) (r:O):dist (r • xe ℓ) (0:xH d) <= |r|:=by rw[dist_pi_le_iff (QI r)];intro k;by_cases hk:k=ℓ <;> simp[Real.dist_eq,xe,hk]
lemma wO {d:ℕ}{z t:xH d}{r ρ R:O}(hz:z ∈ Metric.ball (wx d) r) (ht:dist t 0 < ρ) (h:r+ρ <= R):z+t ∈ Metric.ball (wx d) R:=by
 rw[Wn] at hz ⊢;have h1:=XD (z+t) z (wx d);have h2:dist (z+t) z=dist t 0:=by simpa using dist_add_left z t 0
 linarith
lemma xD {d:ℕ}(ℓ:Fin d) (r:O) {f:xH d->O}(hf:Q1 f):Q1 (dq ℓ r f):=
 Z2 ((hf.isCompact.image (continuous_id.sub y9)).union hf.isCompact) λ z hz=>by
   by_contra hn;apply hz
   have h1:z ∉ tsupport f:=λ hm=>hn (Or.inr hm);have h2:z+r • xe ℓ ∉ tsupport f:=λ hm=>hn (Or.inl ⟨z+r • xe ℓ,hm,Ka z _⟩);simp[dq,Q0 h1,Q0 h2]
lemma xb {d:ℕ}(ℓ:Fin d) {r δ:O}(hr:|r| < δ) {f:xH d->O}(hf:Q1 f) (h0:∀ z ∈ tsupport f,∀ k:Fin d,2*δ < z k ∧ z k < 1-2*δ):tsupport (dq ℓ r f) ⊆ x9 d:=by
 have hcl:IsClosed (tsupport f ∪ ((λ z=>z-r • xe ℓ) '' tsupport f)):=(zd f).union (hf.isCompact.image (continuous_id.sub y9)).isClosed;refine (QD (λ z hz=>?_) hcl).trans λ z hz=>?_
 · by_cases h1:z ∈ tsupport f
   · exact Or.inl h1
   · refine Or.inr ⟨z+r • xe ℓ,?_,Ka z _⟩
     by_contra hn;apply hz;simp[dq,Q0 h1,Q0 hn]
 · intro k _;rcases hz with h1|⟨y,hy,rfl⟩
   · have hc:=h0 z h1 k;exact ⟨by linarith [QI r],by linarith [QI r]⟩
   · have hc:=h0 y hy k
     have hd:(y-r • xe ℓ) k=y k-if k=ℓ then r else 0:=by by_cases hk:k=ℓ <;> simp[xe,hk]
     dsimp only;rw[hd];split_ifs <;> rw[Xp] at hr <;> exact ⟨by linarith,by linarith⟩
lemma w4 (a b:X):‖a-b‖^2<=2*‖a‖^2+2*‖b‖^2:=by have:=norm_sub_le a b;nlinarith [Q7 a,Q7 b,Q7 (a-b),Q4 (‖a‖ - ‖b‖)]
lemma w1 (a b:X):‖a+b‖^2<=2*‖a‖^2+2*‖b‖^2:=by have:=ZI a b;nlinarith [Q7 a,Q7 b,Q7 (a+b),Q4 (‖a‖ - ‖b‖)]
lemma wG {d:ℕ}(k:ℕ) {f₁ f₂:xH d->O}(hc1:Continuous f₁) (hc2:Continuous f₂) (h1:Summable (λ n:xL d=>xi n^k*‖xl (λ z=>(f₁ z:X)) n‖^2)) (h2:Summable (λ n:xL d=>xi n^k*‖xl (λ z=>(f₂ z:X)) n‖^2)):Summable (λ n:xL d=>xz k (λ z=>f₁ z-f₂ z) n) ∧ xI k (xm (λ z=>f₁ z-f₂ z))<=2*xI k (xl (λ z=>(f₁ z:X)))+2*xI k (xl (λ z=>(f₂ z:X))):=by
 have h0:∀ n:xL d,xz k (λ z=>f₁ z-f₂ z) n ≤
  2*(xi n^k*‖xl (λ z=>(f₁ z:X)) n‖^2) +2*(xi n^k*‖xl (λ z=>(f₂ z:X)) n‖^2):=λ n=>by
  dsimp[xz];rw[xn hc1 hc2 n];have hns:=w4 (xl (λ z=>(f₁ z:X)) n) (xl (λ z=>(f₂ z:X)) n);linarith only [Q3 hns (Qt (wF n).le k)]
 have h4:=(h1.mul_left 2).add (h2.mul_left 2);have h3:=h4.of_nonneg_of_le (λ n=>by positivity [wF n]) h0
 exact ⟨h3,(h3.tsum_le_tsum h0 h4).trans_eq (by rw[(h1.mul_left 2).tsum_add (h2.mul_left 2),K3,K3];rfl)⟩
lemma q8 {d:ℕ}{f:ℕ -> xH d->O}{ε:ℕ -> O}(h0:∀ N,z0 (f N)) (h5:∀ N,Q1 (f N)) (h3:∀ N,tsupport (f N) ⊆ x9 d) (h4:∀ N M,xI 0 (xm (λ z=>f N z-f M z)) ≤ (ε N+ε M)^2) (hε_nn:∀ N,0 ≤ ε N) (hε_lim:Tendsto ε atTop (𝓝 0)):∃ u:xL d->X,∀ n:xL d,Tendsto (λ N=>xm (f N) n) atTop (𝓝 (u n)):=by
 have hcs:∀ n:xL d,CauchySeq (λ N=>xm (f N) n):=λ n=>by
  rw[Metric.cauchySeq_iff];intro Q hδ;obtain ⟨N₀,hN₀⟩:=(Metric.tendsto_atTop.mp hε_lim) (Q/2) (half_pos hδ);refine ⟨N₀,λ N hN M hM=>?_⟩;have h6:=qB 0 ((h0 N).sub (h0 M)) ((h5 N).sub (h5 M)) (xd (h3 N) (h3 M))
  have hle:‖xm (f N) n-xm (f M) n‖^2<=(ε N+ε M)^2:=by
   rw[<-xn (h0 N).continuous (h0 M).continuous n];have h1:=h6.le_tsum n λ m _=>by positivity [wF m]
   simp only[xz,X4,QW] at h1;have h2:=h4 N M;unfold xI at h2;simp only[X4,QW] at h2;exact h1.trans h2
  have hd:dist (xm (f N) n) (xm (f M) n) <= ε N+ε M:=by rw[Kl];simpa[Km (Q7 _)] using Xq hle (K2 (hε_nn N) (hε_nn M))
  have h1:=hN₀ N hN;have h2:=hN₀ M hM;rw[Real.dist_eq,sub_zero,Km (hε_nn N)] at h1;rw[Real.dist_eq,sub_zero,Km (hε_nn M)] at h2;linarith
 choose u hu using λ n=>Ys (hcs n);exact ⟨u,hu⟩
lemma q3 {d:ℕ}{χ:xH d->O}(hχ_cd:ContDiff O Z8 χ) (hχ_cs:Q1 χ) (hsubχ:tsupport χ ⊆ x9 d) {w:ℕ -> xH d->O}{ε:ℕ -> O}{uw:xL d->X}(h0:∀ N,z0 (w N)) (h5:∀ N,Q1 (w N)) (h2:∀ N,tsupport (w N) ⊆ x9 d) (h1:∀ N M,xI 1 (xm (λ z=>w N z-w M z)) ≤ (ε N+ε M)^2) (hε_nn:∀ N,0 ≤ ε N) (hε_lim:Tendsto ε atTop (𝓝 0)) (h4:∀ n,Tendsto (λ N=>xm (λ z=>χ z*w N z) n) atTop (𝓝 (uw n))):∃ wd:Fin d->xL d->X,∀ i n,Tendsto (λ N=>xl (λ z=>(χ z*fderiv O (w N) z (xe i):X)) n) atTop (𝓝 (wd i n)):=by
 choose Cdi hCdi_nn hCdi using λ i:Fin d => qG 0 (xM i hχ_cd) (qm i hχ_cs) (xu i hsubχ)
 have hex:∀ i:Fin d,∃ wdi:xL d->X,∀ n,Tendsto (λ N=>xm (λ z=>fderiv O χ z (xe i)*w N z) n) atTop (𝓝 (wdi n)):=λ i =>
  q8 (λ N=>(xM i hχ_cd).mul (h0 N)) (λ N=>x6 (qm i hχ_cs)) (λ N=>xa (xu i hsubχ)) (λ N M=>by
    rw[show (λ z=>fderiv O χ z (xe i)*w N z-fderiv O χ z (xe i)*w M z) =
     λ z=>fderiv O χ z (xe i)*(w N z-w M z) by funext z;ring]
    have hs1:=qB 1 ((h0 N).sub (h0 M)) ((h5 N).sub (h5 M)) (xd (h2 N) (h2 M));have ⟨hs0,hle0⟩:=wV (s₁:=0) (s₂:=1) (by omega) hs1;refine ((hCdi i _ ((h0 N).continuous.sub (h0 M).continuous) hs0).2.trans (j6 (hle0.trans (h1 N M)) (hCdi_nn i))).trans_eq ?_
    rw[show Real.sqrt (Cdi i)*ε N+Real.sqrt (Cdi i)*ε M=Real.sqrt (Cdi i)*(ε N+ε M) by ring,QG,Qj (hCdi_nn i)])
   (λ N=>Q5 (Qm _) (hε_nn N)) (by simpa using hε_lim.const_mul (Real.sqrt (Cdi i)))
 choose wdi hwdi_conv using hex;refine ⟨λ i n=>(2*Zp*Zi*(n i:X))*uw n-wdi i n,λ i n=>?_⟩;refine (((h4 n).const_mul _).sub (hwdi_conv i n)).congr λ N=>?_;have h9:∀ z:xH d,((χ (Function.update z i 0)*w N (Function.update z i 0):O):X) =
  ((χ (Function.update z i 1)*w N (Function.update z i 1):O):X):=λ z=>by
  have h0':Function.update z i 0 ∉ x9 d:=λ hm=>(lt_irrefl 0) (by simpa using (hm i trivial).1);have h1':Function.update z i 1 ∉ x9 d:=λ hm=>(lt_irrefl 1) (by simpa using (hm i trivial).2);rw[Q0 (λ hm=>h0' (hsubχ hm)),Q0 (λ hm=>h1' (hsubχ hm))];simp
 have h3:=wn i n (xv (wY 1 (hχ_cd.mul (h0 N)))) h9;have hpt:(λ z:xH d=>fderiv O (Complex.ofRealCLM ∘ λ x=>χ x*w N x) z (Pi.single i 1)) =
  λ z=>((χ z*fderiv O (w N) z (xe i):O):X)+((fderiv O χ z (xe i)*w N z:O):X):=by
  funext z;have hd:=xt ((hχ_cd.differentiable (by simp) z).hasFDerivAt.mul (xc (h0 N) z));change fderiv O (Complex.ofRealCLM ∘ (χ*w N)) z (xe i)=_;rw[hd.fderiv];simp only[ContinuousLinearMap.comp_apply,Wy,Wb,smul_eq_mul,W3];push_cast;ring
 rw[hpt] at h3;have h8:=xo (hχ_cd.continuous.mul (xM i (h0 N)).continuous) ((xM i hχ_cd).continuous.mul (h0 N).continuous) n;have h7:∀ z,(χ z*fderiv O (w N) z (xe i):X)=((χ z*fderiv O (w N) z (xe i):O):X):=λ z=>(WK _ _).symm;simp_rw[h7];have h6:xl (λ z=>((χ z*fderiv O (w N) z (xe i):O):X)+((fderiv O χ z (xe i)*w N z:O):X)) n =
  xm (λ z=>χ z*fderiv O (w N) z (xe i)) n +xm (λ z=>fderiv O χ z (xe i)*w N z) n:=by
  rw[show (λ z=>((χ z*fderiv O (w N) z (xe i):O):X)+((fderiv O χ z (xe i)*w N z:O):X)) =
   λ z=>((χ z*fderiv O (w N) z (xe i)+fderiv O χ z (xe i)*w N z:O):X) by funext z;push_cast;ring]
  exact h8
 rw[h6] at h3;change _=2*Zp*Zi*(n i:X)*xm (λ z=>χ z*w N z) n at h3
 linear_combination -h3
lemma kQ {d s k:ℕ}(hk:k ≤ 1) {uwη:xL d->X}{M:ℕ}{f:xH d->O}(h7:Continuous f) (h5:∀ n,uwη (-n)=starRingEnd X (uwη n)) (h0:Summable (λ n:xL d=>xi n^(s+2)*‖uwη n-x0 M uwη n‖^2)) (h4:Summable (λ n:xL d=>xi n^1*‖xm f n-uwη n‖^2)):Summable (λ n:xL d=>xi n^k*‖xm (λ z=>(x7 M uwη z).re-f z) n‖^2) ∧ xI k (xm (λ z=>(x7 M uwη z).re-f z)) ≤ 2*xI (s+2) (λ n=>uwη n-x0 M uwη n) + 2*xI 1 (λ n=>xm f n-uwη n):=by
 have h8:∀ n,xi n^k*‖xm (λ z=>(x7 M uwη z).re-f z) n‖^2 ≤
  2*(xi n^(s+2)*‖uwη n-x0 M uwη n‖^2) +2*(xi n^1*‖xm f n-uwη n‖^2):=λ n=>by
  rw[xn (f:=λ z=>(x7 M uwη z).re) (g:=f) (qy M uwη).continuous h7 n];dsimp[xm]
  rw[qK M h5 n,show x0 M uwη n-xm f n =
    -(uwη n-x0 M uwη n)-(xm f n-uwη n) by ring]
  have h6:=w4 (-(uwη n-x0 M uwη n)) (xm f n-uwη n);rw[norm_neg] at h6;have h1:=j6 h6 (Qt (wF n).le k);have h2:xi n^k*‖uwη n-x0 M uwη n‖^2<=xi n^(s+2)*‖uwη n-x0 M uwη n‖^2:=j7 (pow_le_pow_right₀ (kZ n) (by omega)) (Q4 _);have h3:xi n^k*‖xm f n-uwη n‖^2<=xi n^1*‖xm f n-uwη n‖^2:=j7 (pow_le_pow_right₀ (kZ n) hk) (Q4 _);linarith only [h1,h2,h3]
 have ha:=(h0.mul_left 2).add (h4.mul_left 2);have h9:=ha.of_nonneg_of_le (λ n=>by positivity [wF n]) h8
 refine ⟨h9,(h9.tsum_le_tsum h8 ha).trans_eq ?_⟩;rw[(h0.mul_left 2).tsum_add (h4.mul_left 2),K3,K3];rfl
lemma wo {d:ℕ}(h4:0 < d)
 {R_in R_U ρ R_out:O}(h5:0 < R_in) (h9:R_in < R_U) (_hρ:0 < ρ) (hRU:R_U+ρ < R_out) (hhalf:R_out < 1/2) (L:U2 d R_out) {χ:xH d->O}(hχ_cd:ContDiff O Z8 χ) (hχ_cs:Q1 χ) (hχ_bdd:∀ z,0 ≤ χ z ∧ χ z ≤ 1) (hχ_sub:tsupport χ ⊆ Metric.ball (wx d) R_in) :
 ∃ C:O,0 ≤ C ∧∀ (h0:R_U+ρ < R_out) (t:xH d) (ht:dist t 0 < ρ),
  ∀ {g w:ℕ -> xH d->O}{ε : ℕ -> O}{B G:O}{uw:xL d->X},0 ≤ B->0 ≤ G->(∀ N,0 ≤ ε N)->Tendsto ε atTop (𝓝 0)->(∀ N,z0 (g N) ∧ Q1 (g N) ∧ tsupport (g N) ⊆ x9 d) →(∀ N,z0 (w N) ∧ Q1 (w N) ∧ tsupport (w N) ⊆ x9 d)->(∀ N,xI 1 (xm (w N)) ≤ B^2) →(∀ N,xI 0 (xm (g N)) ≤ G^2)->(∀ N M,xI 1 (xm (λ z=>w N z-w M z)) ≤ (ε N+ε M)^2) →(∀ N M,xI 0 (xm (λ z=>g N z-g M z)) ≤ (ε N+ε M)^2)->(∀ n,Tendsto (λ N=>xm (λ z=>χ z*w N z) n) atTop (𝓝 (uw n))) →(∀ N φ,ContDiff O Z8 φ -> Q1 φ -> tsupport φ ⊆ Metric.ball (wx d) R_U →
    |wE (U2.shift L t (λ z hz=>wO hz ht h0.le)) (g N) (w N) φ| <= ε N*xj φ) →
   Summable (λ n:xL d=>xi n^2*‖uw n‖^2) ∧xI 2 uw<=C*(B^2+G^2):=by
 let Q:O:=min (R_U-R_in) (1/2-R_in)/4;have hδ:0 < Q:=XM (lt_min (sub_pos.mpr h9) (sub_pos.mpr (by linarith))) (by norm_num);have hsubχ:tsupport χ ⊆ x9 d:=hχ_sub.trans (k8 h5 (by linarith))
 have hχ_cube:∀ z ∈ tsupport χ,∀ k:Fin d,2*Q < z k ∧ z k < 1-2*Q:=λ z hz k=>by
  have hm:=(We h5).mp (Metric.mem_ball.mp (hχ_sub hz)) k;have hd1:Q<=(1/2-R_in)/4:=K4 (Yd _ _) (by norm_num);simp only[Real.dist_eq,wx] at hm;rw[Xp] at hm;exact ⟨by linarith,by linarith⟩
 have hχ_ball:∀ z ∈ tsupport χ,∀ h:O,|h| < Q -> ∀ j:Fin d,z ∈ Metric.ball (wx d) R_U ∧
  z+h • xe j ∈ Metric.ball (wx d) R_U ∧z-h • xe j ∈ Metric.ball (wx d) R_U:=λ z hz h hh j=>by
  have hd1:Q<=(R_U-R_in)/4:=K4 (Yr _ _) (by norm_num)
  exact ⟨Qs h9.le (hχ_sub hz),wO (hχ_sub hz) ((wR j h).trans_lt hh) (by linarith),
   by simpa[sub_eq_add_neg] using wO (hχ_sub hz) ((wR j (-h)).trans_lt (by simpa using hh)) (by linarith)⟩
 have hcb:IsCompact (Metric.closedBall (wx d) R_out):=QY _ _;have h8:∀ f:xH d->O,Continuous f -> ∃ M:O,0 ≤ M ∧ ∀ y ∈ Metric.closedBall (wx d) R_out,|f y| ≤ M:=λ f hf=>by obtain ⟨M,hM⟩:=hcb.exists_bound_of_continuousOn hf.continuousOn;exact ⟨max M 0,QN _ _,λ y hy=>(hM y hy).trans (QP _ _)⟩
 choose Mai hMai_nn hMai using λ i k=>h8 (L.a i k) (L.ha_cd i k).continuous;let Ma:O:=∑ i:Fin d,∑ k:Fin d,Mai i k;have hMa:∀ y ∈ Metric.closedBall (wx d) R_out,∀ i k,|L.a i k y| ≤ Ma:=λ y hy i k => (hMai i k y hy).trans ((Zf (f:=λ q=>Mai i q) (λ _ _=>hMai_nn _ _) (Qh k)).trans (Zf (f:=λ p=>∑ q,Mai p q) (λ _ _=>yr λ _ _=>hMai_nn _ _) (Qh i)));choose Mdai hMdai_nn hMdai using λ i j k=>h8 (λ y=>fderiv O (L.a i k) y (xe j)) (xM j (L.ha_cd i k)).continuous;let Mda:O:=∑ i:Fin d,∑ j:Fin d,∑ k:Fin d,Mdai i j k;have h7:∀ y ∈ Metric.closedBall (wx d) R_out,∀ i j k,|fderiv O (L.a i k) y (xe j)| ≤ Mda:=λ y hy i j k => (hMdai i j k y hy).trans ((Zf (f:=λ q=>Mdai i j q) (λ _ _=>hMdai_nn _ _ _) (Qh k)).trans ((Zf (f:=λ p=>∑ q,Mdai i p q) (λ _ _=>yr λ _ _=>hMdai_nn _ _ _) (Qh j)).trans (Zf (f:=λ r=>∑ p,∑ q,Mdai r p q) (λ _ _=>yr λ _ _=>yr λ _ _=>hMdai_nn _ _ _) (Qh i))));obtain ⟨Mc,h3,hMc⟩:=h8 L.c L.hc_cd.continuous
 have hex_dχ:∀ k:Fin d,∃ M:O,0 ≤ M ∧ ∀ z:xH d,|fderiv O χ z (xe k)| ≤ M:=λ k=>by
  obtain ⟨M,hM⟩:=hχ_cs.isCompact.exists_bound_of_continuousOn (xM k hχ_cd).continuous.continuousOn;refine ⟨max M 0,QN _ _,λ z=>?_⟩
  by_cases hz:z ∈ tsupport χ
  · exact (hM z hz).trans (QP _ _)
  · rw[wq hz k,Xo];exact QN _ _
 choose Mdχi hMdχi_nn hMdχi using hex_dχ;let Mdχ:O:=∑ k:Fin d,Mdχi k;obtain ⟨Cχ1,hCχ1_nn,hCχ1⟩:=qG 1 hχ_cd hχ_cs hsubχ;choose Cdi hCdi_nn hCdi using λ i:Fin d => qG 1 (xM i hχ_cd) (qm i hχ_cs) (xu i hsubχ);let Cn:O:=16*(d:O)^2*Mda^2/L.lam+32*(d:O)^3*Ma^2*Mdχ^2/L.lam +8*(d:O)^2*Mda*Mdχ+L.lam*Mdχ^2+16/L.lam*(2*Mc^2+2);let h2:O:=Cχ1+2*(d:O)*(1+(d:O)*((4/L.lam)*Cn+2*Mdχ^2))+2*∑ i:Fin d,Cdi i
 refine ⟨h2,by
  have hlam:=L.hlam;have hMa_nn:0<=Ma:=yr λ _ _=>yr λ _ _=>hMai_nn _ _;have hMda_nn:0<=Mda:=yr λ _ _=>yr λ _ _=>yr λ _ _=>hMdai_nn _ _ _;have hMdχ_nn:0<=Mdχ:=yr λ _ _=>hMdχi_nn _;have hSC_nn:0 ≤ ∑ i:Fin d,Cdi i:=yr λ i _=>hCdi_nn i
  dsimp[h2,Cn];positivity,λ h0 t ht {g w ε B G uw} hB hG hε_nn hε_lim hg hw hw_bd hg_bd hw_c _ hu_conv hweak=>?_⟩
 obtain ⟨wd,h1⟩:=q3 hχ_cd hχ_cs hsubχ (λ N=>(hw N).1) (λ N=>(hw N).2.1) (λ N=>(hw N).2.2) hw_c hε_nn hε_lim hu_conv;let Lsh:U2 d R_U:=U2.shift L t (λ z hz=>wO hz ht h0.le);have h6:=qi h4 Lsh hδ hχ_cs hχ_cd hχ_bdd hχ_cube hχ_ball
  (Ma:=Ma) (Mda:=Mda) (Mc:=Mc) (Mdχ:=Mdχ) (yr λ _ _=>yr λ _ _=>hMai_nn _ _) (yr λ _ _=>yr λ _ _=>yr λ _ _=>hMdai_nn _ _ _)
  h3 (QR λ _ _=>hMdχi_nn _) (λ z hz i k=>by dsimp only[Lsh,U2.shift];exact hMa _ (Q6 (wO hz ht h0.le)) i k) (λ z hz i j k=>by
   dsimp only[Lsh,U2.shift]
   have h:=(((L.ha_cd i k).differentiable (by simp) (z+t)).hasFDerivAt.comp z
    ((YG z).add (J5 t z))).fderiv
   change |fderiv O (L.a i k ∘ (id+λ _=>t)) z (xe j)| <= Mda
   rw[h];simpa using h7 _ (Q6 (wO hz ht h0.le)) i j k)
  (λ z hz=>by dsimp only[Lsh,U2.shift];exact hMc _ (Q6 (wO hz ht h0.le))) (λ z k=>(hMdχi k z).trans (Finset.single_le_sum (f:=Mdχi) (λ _ _=>hMdχi_nn _) (Qh k)))
  hCχ1_nn hCχ1 hCdi_nn hCdi (B:=B) (G:=G) (g:=g) (w:=w) (ε:=ε) (u:=uw) (wd:=wd) hB hG (λ N=>(hg N).1.continuous) (λ N=>(hg N).2.2) (λ N=>by rw[<-qO (hg N).1.continuous (hg N).2.2];exact hg_bd N) (λ N=>(hw N).1) (λ N=>(hw N).2.1) (λ N=>(hw N).2.2) (λ N=>by rw[<- (k1 (wY 1 (hw N).1) (hw N).2.2).2];exact hw_bd N)
  hu_conv h1 hε_nn hε_lim hweak
 exact ⟨h6.1,h6.2.trans (ZK (by have hlam:Lsh.lam=L.lam:=rfl;dsimp only[h2,Cn];rw[hlam]))⟩
private noncomputable abbrev xw {d:ℕ}{R_out:O}(ζ:xH d->O) (ℓ:Fin d) (r:O) (L:U2 d R_out) (t:xH d) (uv:xH d->O) (i k:Fin d) (z:xH d):O:=fderiv O (λ x=>(ζ x*dq ℓ r (L.a i k) (x+t))*fderiv O uv x (xe i)) z (xe k)
lemma wm {d:ℕ}{R_m4 R_out:O}(L:U2 d R_out) {ζ:xH d->O}(hζ_cd:ContDiff O Z8 ζ) (hζ_cs:Q1 ζ) (hζ_sub:tsupport ζ ⊆ Metric.ball (wx d) R_m4) (h1:Metric.ball (wx d) R_m4 ⊆ x9 d)
 {δ:O}(hζ_cube:∀ z ∈ tsupport ζ,∀ k:Fin d,2*δ < z k ∧ z k < 1-2*δ)
 {ℓ:Fin d}{t:xH d}{r:O}(hr_abs : |r| < δ)
 {gv uv:xH d->O}(h8:z0 gv) (h3:z0 uv) :
 let gt:xH d->O:=λ z => dq ℓ r (λ x=>ζ x*gv x) z +(∑ i:Fin d,∑ k:Fin d,xw ζ ℓ r L t uv i k z) - (ζ z*dq ℓ r L.c (z+t))*uv z
 z0 gt ∧ Q1 gt ∧ tsupport gt ⊆ x9 d:=by
 have hf:∀ i k,z0 (λ x=>ζ x*dq ℓ r (L.a i k) (x+t)):=λ i k=>hζ_cd.mul ((xF ℓ r (L.ha_cd i k)).comp (contDiff_id.add Qo));have hg:z0 (λ x=>ζ x*dq ℓ r L.c (x+t)):=hζ_cd.mul ((xF ℓ r L.hc_cd).comp (contDiff_id.add Qo));have h9:=xF ℓ r (hζ_cd.mul h8);have hb:tsupport (dq ℓ r (λ x=>ζ x*gv x)) ⊆ x9 d:=xb ℓ hr_abs (x6 hζ_cs) (λ z hz=>hζ_cube z (xa ZU hz));have h7:∀ i k,z0 (λ z=>xw ζ ℓ r L t uv i k z):=λ i k=>xM k ((hf i k).mul (xM i h3));have h4:=KV λ i (_:i ∈ Finset.univ)=>KV λ k (_:k ∈ Finset.univ)=>h7 i k;have h2:∀ i k,tsupport (λ z=>xw ζ ℓ r L t uv i k z) ⊆ tsupport ζ:=λ i k=>xu k (xa (xa ZU))
 have h5:Q1 (λ z=>∑ i:Fin d,∑ k:Fin d,xw ζ ℓ r L t uv i k z):=
  Z2 hζ_cs.isCompact λ z hz=>by
   by_contra hn;apply hz;exact W9 λ i _=>W9 λ k _=>by by_contra h0;exact hn (h2 i k (QH _ h0))
 have h6:tsupport (λ z=>∑ i:Fin d,∑ k:Fin d,xw ζ ℓ r L t uv i k z) ⊆ x9 d:=
  (QD (λ z hz=>by
   by_contra hn;apply hz;exact W9 λ i _=>W9 λ k _=>by by_contra h0;exact hn (h2 i k (QH _ h0))) (zd ζ)).trans (hζ_sub.trans h1)
 have hc:z0 (λ z=>(ζ z*dq ℓ r L.c (z+t))*uv z):=hg.mul h3;have ha:Q1 (dq ℓ r (λ x=>ζ x*gv x)):=xD ℓ r (x6 hζ_cs);have hd:Q1 (λ z=>(ζ z*dq ℓ r L.c (z+t))*uv z):=x6 (x6 hζ_cs);have he:tsupport (λ z=>(ζ z*dq ℓ r L.c (z+t))*uv z) ⊆ x9 d:=xa (xa (hζ_sub.trans h1));exact ⟨(h9.add h4).sub hc,(ha.add h5).sub hd,xd (x8 hb h6) he⟩
lemma wJ {d s:ℕ}{R_m4 R_out ρ δ:O}(hδ:0 < δ) (L:U2 d R_out) {ζ:xH d->O}(hζ_cd:ContDiff O Z8 ζ) (hζ_cs:Q1 ζ) (hζ_sub:tsupport ζ ⊆ Metric.ball (wx d) R_m4) (hd:Metric.ball (wx d) R_m4 ⊆ x9 d) (hζ_cube:∀ z ∈ tsupport ζ,∀ k:Fin d,2*δ < z k ∧ z k < 1-2*δ)
 {Cζ_sp1:O}(hCζ_sp1_nn:0 ≤ Cζ_sp1) (hCζ_sp1:∀ v:xH d->O,Continuous v->Summable (λ n:xL d=>xz (s+1) v n) →
  Summable (λ n:xL d=>xz (s+1) (λ z=>ζ z*v z) n) ∧xI (s+1) (xm (λ z=>ζ z*v z))<=Cζ_sp1*xI (s+1) (xm v))
 {Ca:Fin d->Fin d->Fin d->O}(h7:∀ ℓ i k,0 ≤ Ca ℓ i k) (hCa:∀ ℓ i k (t:xH d),dist t 0 < ρ -> ∀ r:O,r ≠ 0 -> |r| < δ →∀ v:xH d->O,Continuous v →
  Summable (λ n:xL d=>xz (s+1) v n)->Summable (λ n:xL d=>xi n^(s+1)*‖xm (λ z=>(ζ z*dq ℓ r (L.a i k) (z+t))*v z) n‖^2) ∧
  xI (s+1) (xm (λ z=>(ζ z*dq ℓ r (L.a i k) (z+t))*v z))<=Ca ℓ i k*xI (s+1) (xm v))
 {Cc:Fin d->O}(h8:∀ ℓ,0 ≤ Cc ℓ) (hCc:∀ ℓ (t:xH d),dist t 0 < ρ -> ∀ r:O,r ≠ 0 -> |r| < δ →∀ v:xH d->O,Continuous v →
  Summable (λ n:xL d=>xz s v n)->Summable (λ n:xL d=>xi n^s*‖xm (λ z=>(ζ z*dq ℓ r L.c (z+t))*v z) n‖^2) ∧
  xI s (xm (λ z=>(ζ z*dq ℓ r L.c (z+t))*v z))<=Cc ℓ*xI s (xm v))
 {ℓ:Fin d}{t:xH d}(ht:dist t 0 < ρ) {r:O}(hi:r ≠ 0) (hr_abs : |r| < δ)
 {gv uv:xH d->O}(h3:z0 gv) (hw:Q1 gv) (hx:tsupport gv ⊆ x9 d) (h2:z0 uv) (hy:Q1 uv) (hj:tsupport uv ⊆ x9 d) :
 let gt:xH d->O:=λ z => dq ℓ r (λ x=>ζ x*gv x) z +(∑ i:Fin d,∑ k:Fin d,xw ζ ℓ r L t uv i k z) - (ζ z*dq ℓ r L.c (z+t))*uv z
 (z0 gt ∧ Q1 gt ∧ tsupport gt ⊆ x9 d) ∧xI s (xm gt) ≤ (4*(Cζ_sp1+(d:O)^2*∑ ℓ':Fin d,∑ i:Fin d,∑ k:Fin d,Ca ℓ' i k+∑ ℓ':Fin d,Cc ℓ')) * (xI (s+1) (xm gv)+xI (s+2) (xm uv)):=by
 refine ⟨wm L hζ_cd hζ_cs hζ_sub hd hζ_cube hr_abs h3 h2,?_⟩;have hg:0 ≤ ∑ ℓ':Fin d,∑ i:Fin d,∑ k:Fin d,Ca ℓ' i k:=yr λ _ _=>yr λ _ _=>yr λ _ _=>h7 _ _ _;have hh:0 ≤ ∑ ℓ':Fin d,Cc ℓ':=yr λ _ _=>h8 _;have hD:∀ i k,z0 (λ x=>ζ x*dq ℓ r (L.a i k) (x+t)):=λ i k=>hζ_cd.mul ((xF ℓ r (L.ha_cd i k)).comp (contDiff_id.add Qo));have hE:z0 (λ x=>ζ x*dq ℓ r L.c (x+t)):=hζ_cd.mul ((xF ℓ r L.hc_cd).comp (contDiff_id.add Qo));have ho:=xF ℓ r (hζ_cd.mul h3);have h5:∀ i k,z0 (λ z=>xw ζ ℓ r L t uv i k z):=λ i k=>xM k ((hD i k).mul (xM i h2));have he:=KV λ i (_:i ∈ Finset.univ)=>KV λ k (_:k ∈ Finset.univ)=>h5 i k;have hl:=qB (s+1) h3 hw hx;have hf:=qB (s+2) h2 hy hj;have ⟨hsζ,hbdζ⟩:=hCζ_sp1 gv h3.continuous hl;have hn:=wH s ℓ hδ hi hr_abs (hζ_cd.continuous.mul h3.continuous)
  (λ z ⟨k,hk⟩=>by by_contra hne;have hc:=hζ_cube z (QH ζ λ h0=>hne (by simp[h0])) k;rcases hk with ha|hb <;> linarith) hsζ
 have h6:∀ i k:Fin d,Summable (λ n:xL d=>xi n^s*‖xl (λ z=>(xw ζ ℓ r L t uv i k z:X)) n‖^2) ∧
  xI s (xl (λ z=>(xw ζ ℓ r L t uv i k z:X))) ≤
   Ca ℓ i k*xI (s+2) (xm uv):=λ i k=>by
  have ⟨hsdi,hbddi⟩:=qR (s+1) i (wY 1 h2) hj hf;have ⟨hsm,hbdm⟩:=hCa ℓ i k t ht r hi hr_abs _ (xM i h2).continuous hsdi;have ⟨hsdk,hbddk⟩:=qR s k (wY 1 ((hD i k).mul (xM i h2))) (xa (xa (hζ_sub.trans hd))) hsm;exact ⟨hsdk,hbddk.trans (hbdm.trans (j6 hbddi (h7 ℓ i k)))⟩
 have ⟨h2_s,h2_sum⟩:=wt (Finset.univ:Finset (Fin d)) s
  (λ i z=>∑ k:Fin d,xw ζ ℓ r L t uv i k z) (λ i _=>K0 _ λ k _=>(h5 i k).continuous) (λ i _=>(wt Finset.univ s _ (λ k _=>(h5 i k).continuous) λ k _=>(h6 i k).1).1)
 have hA:xI s (xm (λ z=>∑ i:Fin d,∑ k:Fin d,xw ζ ℓ r L t uv i k z)) ≤
  (d:O)^2*(∑ i:Fin d,∑ k:Fin d,Ca ℓ i k)*xI (s+2) (xm uv):=
  h2_sum.trans (by
   simp only[KE,KD]
   calc (d:O)*∑ i:Fin d,xI s _
       ≤ (d:O)*∑ i:Fin d,(d:O)*∑ k:Fin d,Ca ℓ i k*xI (s+2) (xm uv):=
         Q3 (KP λ i _ => (wt Finset.univ s _ (λ k _=>(h5 i k).continuous) λ k _=>(h6 i k).1).2.trans (by simp only[KE,KD];exact Q3 (KP λ k _=>(h6 i k).2) (QE d))) (QE d)
     _=_:=by simp_rw[<-Qr,<-Ql];rw[<-Qr];ring)
 have ⟨huv_s,huv_le⟩:=wV (s₁:=s) (s₂:=s+2) (by omega) hf;have hp:=hCc ℓ t ht r hi hr_abs uv h2.continuous huv_s;have ⟨h12_s,h12_bd⟩:=wB s ho.continuous he.continuous hn.1 h2_s;have ⟨_,h123_bd⟩:=wG s (ho.add he).continuous (hE.mul h2).continuous h12_s hp.1;have hq:=Zf (f:=λ ℓ'=>∑ i,∑ k,Ca ℓ' i k) (λ _ _=>yr λ _ _=>yr λ _ _=>h7 _ _ _) (Qh ℓ);have hr:=Zf (f:=Cc) (λ _ _=>h8 _) (Qh ℓ);have hz:xI s (xl (λ z=>(dq ℓ r (λ x=>ζ x*gv x) z:X)))<=Cζ_sp1*xI (s+1) (xm gv):=hn.2.trans hbdζ;have hB:xI s (xm (λ z=>(ζ z*dq ℓ r L.c (z+t))*uv z))<=Cc ℓ*xI (s+2) (xm uv):=hp.2.trans (j6 huv_le (h8 ℓ));have h9:0<=xI (s+1) (xm gv):=wu _ _;have h4:0<=xI (s+2) (xm uv):=wu _ _;have hu:(d:O)^2*(∑ i:Fin d,∑ k:Fin d,Ca ℓ i k)*xI (s+2) (xm uv) ≤
  (d:O)^2*(∑ ℓ':Fin d,∑ i:Fin d,∑ k:Fin d,Ca ℓ' i k)*xI (s+2) (xm uv):=
  j7 (j6 hq (Q4 _)) h4
 have hv:Cc ℓ*xI (s+2) (xm uv) ≤ (∑ ℓ':Fin d,Cc ℓ')*xI (s+2) (xm uv):=j7 hr h4
 have hm:xI s (xm (λ z=>dq ℓ r (λ x=>ζ x*gv x) z +∑ i:Fin d,∑ k:Fin d,xw ζ ℓ r L t uv i k z -
  (ζ z*dq ℓ r L.c (z+t))*uv z)) ≤
  4*(Cζ_sp1*xI (s+1) (xm gv) +(d:O)^2*(∑ ℓ':Fin d,∑ i:Fin d,∑ k:Fin d,Ca ℓ' i k)*xI (s+2) (xm uv) + (∑ ℓ':Fin d,Cc ℓ')*xI (s+2) (xm uv)):=by
  have h0:=h123_bd;have h1:=h12_bd;have hF:=Q5 hCζ_sp1_nn h9;have hG:=Q5 (Q5 (Q4 (d:O)) hg) h4;have hH:=Q5 hh h4;linarith [h0,h1,hz,hA,hB,hu,hv,hF,hG,hH]
 refine hm.trans ?_;have hF:=Q5 hCζ_sp1_nn h4;have hG:=Q5 (Q5 (Q4 (d:O)) hg) h9;have hH:=Q5 hh h9;linarith [hF,hG,hH]
lemma wi {d s:ℕ}(hd_pos:0 < d) {R_in R_U ρ R_out δ:O}(hδ:0 < δ) (hδ1:δ ≤ (R_U-R_in)/8) (hδ2:δ ≤ (R_out-R_U - ρ)/8) (hpos:0 < R_in) (hρ:0 < ρ) (hRU:R_U+ρ < R_out) (hhalf:R_out < 1/2) (L:U2 d R_out) {χ ζ:xH d->O}(hχ_cd:ContDiff O Z8 χ) (hχ_cs:Q1 χ) (hχ_sub:tsupport χ ⊆ Metric.ball (wx d) R_in) (hsubχ:tsupport χ ⊆ x9 d) (hζ_cd:ContDiff O Z8 ζ) (hζ_cs:Q1 ζ) (hζ_one:∀ z ∈ Metric.closedBall (wx d) (R_in+4.5*δ),ζ z=1) (hζ_sub:tsupport ζ ⊆ Metric.ball (wx d) (R_in+5*δ)) (hP:Metric.ball (wx d) (R_in+3*δ) ⊆ x9 d) (hQ:Metric.ball (wx d) (R_in+5*δ) ⊆ x9 d) (hf:∀ {R':O},R' ≤ R_in+5*δ -> ∀ z ∈ Metric.ball (wx d) R',∀ k:Fin d,2*δ < z k ∧ z k < 1-2*δ) (hζ_cube:∀ z ∈ tsupport ζ,∀ k:Fin d,2*δ < z k ∧ z k < 1-2*δ) (hχ_cube:∀ z ∈ tsupport χ,∀ k:Fin d,2*δ < z k ∧ z k < 1-2*δ)
 {Cχ Cχ0 Cζ_sp1 Cηt Klin Kg Cℓ:O}{Ca:Fin d->Fin d->Fin d->O}{Cc Cdχ:Fin d->O}(hCζ_sp1_nn:0 ≤ Cζ_sp1) (hCζ_sp1:∀ (f:xH d->O),Continuous f->Summable (λ n:xL d=>xz (s+1) f n)->Summable (λ n:xL d=>xz (s+1) (λ z=>ζ z*f z) n) ∧
  xI (s+1) (xm (λ z=>ζ z*f z))<=Cζ_sp1*xI (s+1) (xm f))
 (hCχ0_nn:0 ≤ Cχ0) (hCχ0:∀ (f:xH d->O),Continuous f->Summable (λ n:xL d=>xz 0 f n)->Summable (λ n:xL d=>xz 0 (λ z=>χ z*f z) n) ∧
  xI 0 (xm (λ z=>χ z*f z))<=Cχ0*xI 0 (xm f))
 (u9:∀ ℓ i k,0 ≤ Ca ℓ i k) (hCa:∀ (ℓ i k:Fin d) (t:xH d) (_:dist t 0 < ρ) (r:O) (_:r ≠ 0) (_ : |r| < δ) (f:xH d->O) (_:Continuous f) (_:Summable (λ n:xL d=>xz (s+1) f n)),Summable (λ n:xL d=>xi n^(s+1)*‖xm (λ z=>ζ z*dq ℓ r (L.a i k) (z+t)*f z) n‖^2) ∧
  xI (s+1) (xm (λ z=>ζ z*dq ℓ r (L.a i k) (z+t)*f z))<=Ca ℓ i k*xI (s+1) (xm f))
 (ua:∀ ℓ,0 ≤ Cc ℓ) (hCc:∀ (ℓ:Fin d) (t:xH d) (_:dist t 0 < ρ) (r:O) (_:r ≠ 0) (_ : |r| < δ) (f:xH d->O) (_:Continuous f) (_:Summable (λ n:xL d=>xz s f n)),Summable (λ n:xL d=>xi n^s*‖xm (λ z=>ζ z*dq ℓ r L.c (z+t)*f z) n‖^2) ∧
  xI s (xm (λ z=>ζ z*dq ℓ r L.c (z+t)*f z))<=Cc ℓ*xI s (xm f))
 (hCdχ_nn:∀ ℓ,0 ≤ Cdχ ℓ) (hCdχ:∀ (ℓ:Fin d) (r:O) (_:r ≠ 0) (_ : |r| < δ) (f:xH d->O) (_:Continuous f) (_:Summable (λ n:xL d=>xz (s+2) f n)),Summable (λ n:xL d=>xz (s+2) (λ z=>dq ℓ r χ z*f z) n) ∧
  xI (s+2) (xm (λ z=>dq ℓ r χ z*f z))<=Cdχ ℓ*xI (s+2) (xm f))
 (hCχ:∀ (ur:(R_in+δ)+(ρ+δ) < R_out) (t:xH d) (ht:dist t 0 < ρ+δ),∀ {g w:ℕ -> xH d->O}{ε : ℕ -> O}{B G:O}{uw:xL d->X},
   0 ≤ B->0 ≤ G->(∀ N,0 ≤ ε N)->Tendsto ε atTop (𝓝 0) →(∀ N,z0 (g N) ∧ Q1 (g N) ∧ tsupport (g N) ⊆ x9 d)->(∀ N,z0 (w N) ∧ Q1 (w N) ∧ tsupport (w N) ⊆ x9 d) →(∀ N,xI 1 (xm (w N)) ≤ B^2)->(∀ N,xI s (xm (g N)) ≤ G^2) →(∀ N M,xI 1 (xm (λ z=>w N z-w M z)) ≤ (ε N+ε M)^2)->(∀ N M,xI s (xm (λ z=>g N z-g M z)) ≤ (ε N+ε M)^2) →(∀ n,Tendsto (λ N=>xm (λ z=>χ z*w N z) n) atTop (𝓝 (uw n)))->(∀ N φ,ContDiff O Z8 φ -> Q1 φ -> tsupport φ ⊆ Metric.ball (wx d) (R_in+δ) →
    |wE (U2.shift L t (λ z hz=>wO hz ht ur.le)) (g N) (w N) φ| <= ε N*xj φ) →
   Summable (λ n:xL d=>xi n^(s+2)*‖uw n‖^2) ∧ xI (s+2) uw<=Cχ*(B^2+G^2))
 (hG:Klin=4*(Cζ_sp1+(d:O)^2*∑ ℓ:Fin d,∑ i:Fin d,∑ k:Fin d,Ca ℓ i k+∑ ℓ:Fin d,Cc ℓ)) (ub:Kg=Klin*(1+Cηt)) (hCℓ_eq:Cℓ=Cχ*(Cηt+Kg)) (hh:0 ≤ Klin) (hCηt_nn:0 ≤ Cηt) (hF:0 ≤ Kg) (t:xH d) (ht:dist t 0 < ρ) (hD:∀ z ∈ Metric.ball (wx d) R_U,z+t ∈ Metric.ball (wx d) R_out) (hH:R_in+2.5*δ ≤ R_U)
 {g uM:ℕ -> xH d->O}{ε εu εr:ℕ -> O}{B G:O}{uw:xL d->X}(u3:0 ≤ B^2+G^2) (hε_nn:∀ N,0 ≤ ε N) (hε_lim:Tendsto ε atTop (𝓝 0)) (hεu_nn:∀ N,0 ≤ εu N) (hεu_lim:Tendsto εu atTop (𝓝 0)) (hεr_nn:∀ N,0 ≤ εr N) (hεr_lim:Tendsto εr atTop (𝓝 0)) (hg:∀ N,z0 (g N) ∧ Q1 (g N) ∧ tsupport (g N) ⊆ x9 d) (uo:∀ N,xI (s+1) (xm (g N)) ≤ G^2) (uu:∀ N M,xI (s+1) (xm (λ z=>g N z-g M z)) ≤ (ε N+ε M)^2) (h3:∀ M,z0 (uM M)) (h4:∀ M,Q1 (uM M)) (he:∀ M,tsupport (uM M) ⊆ Metric.ball (wx d) (R_in+3*δ)) (h8:∀ M,tsupport (uM M) ⊆ x9 d) (hj:∀ M,Summable (λ n:xL d=>xz (s+2) (uM M) n) ∧xI (s+2) (xm (uM M)) ≤ Cηt*(B^2+G^2)) (hM:∀ M M',xI (s+2) (xm (λ z=>uM M z-uM M' z)) ≤ (εu M+εu M')^2) (hE:∀ n,Tendsto (λ M=>xm (λ z=>χ z*uM M z) n) atTop (𝓝 (uw n))) (u2:∀ M φ,ContDiff O Z8 φ -> Q1 φ -> tsupport φ ⊆ Metric.ball (wx d) (R_in+2.5*δ) →
  |wE (U2.shift L t (λ z hz=>hD z (Qs hH hz))) (g M) (uM M) φ| <= εr M*xj φ)
 {Mr:O}(uc:Mr^2=(2*Cℓ+2*(∑ ℓ:Fin d,Cdχ ℓ)*Cηt)*(B^2+G^2)) (ℓ:Fin d) (r:O) (hr:0 < r ∧ r < δ) :
 Summable (λ n:xL d=>xi n^(s+2) * ‖(jk ((2*Zp*r*(n ℓ:O):O)*Zi)-1)/(r:X)‖^2*‖uw n‖^2) ∧ (∑' n:xL d,xi n^(s+2) * ‖(jk ((2*Zp*r*(n ℓ:O):O)*Zi)-1)/(r:X)‖^2*‖uw n‖^2) ≤ Mr^2:=by
 let hp:=R_in+δ;let hO:=R_in+3*δ;let ul:=R_in+5*δ;have hm:r ≠ 0:=KX hr.1;have h6 : |r| < δ:=by rw[KN hr.1];exact hr.2
 have u5:dist (t+r • xe ℓ) 0 < ρ+δ:=by
  have:=XD (t+r • xe ℓ) t 0
  have h2:dist (t+r • xe ℓ) t=dist (r • xe ℓ) 0:=by simpa using dist_add_left t (r • xe ℓ) 0
  linarith [wR ℓ r]
 have hB:∀ z ∈ Metric.ball (wx d) hp,z+(t+r • xe ℓ) ∈ Metric.ball (wx d) R_out:=λ z hz=>wO hz u5 (by dsimp[hp];linarith);let h9:(xH d->O)->(xH d->O)->xH d->O:=λ gv uv z => dq ℓ r (λ x=>ζ x*gv x) z +(∑ i:Fin d,∑ k:Fin d,xw ζ ℓ r L t uv i k z) - (ζ z*dq ℓ r L.c (z+t))*uv z;let wr:ℕ -> xH d->O:=λ M=>dq ℓ r (uM M);let h5:ℕ -> xH d->O:=λ M=>h9 (g M) (uM M);have h7:∀ M,z0 (wr M):=λ M=>xF ℓ r (h3 M);have hu:∀ M,Q1 (wr M):=λ M=>xD ℓ r (h4 M);have hw:∀ M,tsupport (wr M) ⊆ x9 d:=λ M=>xb ℓ h6 (h4 M) λ z hz=>hf (by linarith) z (he M hz);have hN:∀ (v:xH d->O),z0 v->Q1 v->tsupport v ⊆ Metric.ball (wx d) hO->Summable (λ n:xL d=>xz (s+2) v n) →
  xI 1 (xl (λ z=>(dq ℓ r v z:X)))<=xI (s+2) (xm v):=λ v hv _ hb hsv=>by
  have hvs:∀ z,(∃ k:Fin d,z k ≤ δ ∨ 1 - δ ≤ z k)->v z=0:=λ z ⟨k,hk⟩=>by
   by_contra uk;have hc:=hf (by dsimp[hO,ul];linarith) z (hb (QH v uk)) k
   rcases hk with h1|h2 <;> linarith
  have ⟨hs2,hle2⟩:=wV (s₁:=2) (s₂:=s+2) (by omega) hsv;exact (wH 1 ℓ hδ hm h6 hv.continuous hvs hs2).2.trans hle2
 have uj:∀ M,xI 1 (xm (wr M)) ≤ (Z9 (Cηt*(B^2+G^2)))^2:=λ M=>by
  rw[Qj (Q5 hCηt_nn (K2 (Q4 B) (Q4 G)))];exact (hN _ (h3 M) (h4 M) (he M) (hj M).1).trans (hj M).2
 have u8:∀ M M',xI 1 (xm (λ z=>wr M z-wr M' z)) ≤ (εu M+εu M')^2:=λ M M'=>by
  rw[show (λ z=>wr M z-wr M' z)=λ z=>dq ℓ r (λ x=>uM M x-uM M' x) z by funext z;simp[wr,dq];ring];exact (hN _ ((h3 M).sub (h3 M')) ((h4 M).sub (h4 M')) (xd (he M) (he M')) (qB (s+2) ((h3 M).sub (h3 M')) ((h4 M).sub (h4 M')) (xd (h8 M) (h8 M')))).trans (hM M M')
 have hi:∀ gv uv,z0 gv->Q1 gv->tsupport gv ⊆ x9 d->z0 uv->Q1 uv->tsupport uv ⊆ x9 d →
  (z0 (h9 gv uv) ∧ Q1 (h9 gv uv) ∧ tsupport (h9 gv uv) ⊆ x9 d) ∧xI s (xm (h9 gv uv)) ≤
   Klin*(xI (s+1) (xm gv)+xI (s+2) (xm uv)):=
  λ gv uv hgv_cd hgv_cs hgv_oc huv_cd huv_cs huv_oc =>
   (hG ▸ wJ (ℓ:=ℓ) hδ L hζ_cd hζ_cs hζ_sub hQ hζ_cube hCζ_sp1_nn hCζ_sp1 u9 hCa ua hCc
    ht hm h6 hgv_cd hgv_cs hgv_oc huv_cd huv_cs huv_oc)
 let ε_r:ℕ -> O:=λ M=>max (max (εu M) (Z9 Klin*(ε M+εu M))) (εr M*(2/r));have hεr_nn':∀ M,0 ≤ ε_r M:=λ M=>(hεu_nn M).trans ((QP _ _).trans (QP _ _))
 have hεr_lim':Tendsto ε_r atTop (𝓝 0):=by
  have h0:Tendsto (λ M=>ε M+εu M) atTop (𝓝 (0+0)):=hε_lim.add hεu_lim;rw[add_zero] at h0;have h1:Tendsto (λ M=>Z9 Klin*(ε M+εu M)) atTop (𝓝 (Z9 Klin*0)):=h0.const_mul (Z9 Klin);rw[mul_zero] at h1;have h2:Tendsto (λ M=>εr M*(2/r)) atTop (𝓝 (0*(2/r))):=hεr_lim.mul_const (2/r);rw[Kn] at h2;have ux:Tendsto (λ M=>max (εu M) (Z9 Klin*(ε M+εu M))) atTop (𝓝 (max 0 0)):=hεu_lim.max h1;rw[max_self] at ux;have uq:Tendsto ε_r atTop (𝓝 (max 0 0)):=ux.max h2
  rwa[max_self] at uq
 have ug:∀ M,xI s (xm (h5 M)) ≤ (Z9 (Kg*(B^2+G^2)))^2:=λ M=>by
  rw[Qj (Q5 hF u3)];have us:xI (s+1) (xm (g M))+xI (s+2) (xm (uM M)) ≤
   (1+Cηt)*(B^2+G^2):=by
   have hg':=uo M;have hu':=(hj M).2;have hB2:=Q4 B;have hG2:=Q4 G;linarith [hg',hu',hB2,hG2]
  exact ((hi _ _ (hg M).1 (hg M).2.1 (hg M).2.2 (h3 M) (h4 M) (h8 M)).2.trans (Q3 us hh)).trans_eq (by rw[ub];ring)
 have up:∀ M M',xI s (xm (λ z=>h5 M z-h5 M' z)) ≤ (ε_r M+ε_r M')^2:=λ M M'=>by
  have hY:(λ z=>h5 M z-h5 M' z)=h9 (λ x=>g M x-g M' x) (λ x=>uM M x-uM M' x):=by
   funext z;dsimp[h5,h9];have hd1:dq ℓ r (λ x=>ζ x*g M x) z-dq ℓ r (λ x=>ζ x*g M' x) z=dq ℓ r (λ x=>ζ x*(g M x-g M' x)) z:=by unfold dq;ring
   have ui:(∑ i:Fin d,∑ k:Fin d,fderiv O (λ x=>(ζ x*dq ℓ r (L.a i k) (x+t))*fderiv O (uM M) x (xe i)) z (xe k)) -
    (∑ i:Fin d,∑ k:Fin d,fderiv O (λ x=>(ζ x*dq ℓ r (L.a i k) (x+t))*fderiv O (uM M') x (xe i)) z (xe k)) =
    ∑ i:Fin d,∑ k:Fin d,fderiv O (λ x=>(ζ x*dq ℓ r (L.a i k) (x+t))*fderiv O (λ y=>uM M y-uM M' y) x (xe i)) z (xe k):=by
    rw[<-XO];refine Qf rfl λ i _=>?_;rw[<-XO];refine Qf rfl λ k _=>?_;have uy:z0 (λ x=>ζ x*dq ℓ r (L.a i k) (x+t)):=hζ_cd.mul ((xF ℓ r (L.ha_cd i k)).comp (contDiff_id.add Qo));have ut:(λ x=>(ζ x*dq ℓ r (L.a i k) (x+t))*fderiv O (λ y=>uM M y-uM M' y) x (xe i)) =
     (λ x=>(ζ x*dq ℓ r (L.a i k) (x+t))*fderiv O (uM M) x (xe i)) - (λ x=>(ζ x*dq ℓ r (L.a i k) (x+t))*fderiv O (uM M') x (xe i)):=by
     funext x;have ue:=((xc (h3 M) x).sub (xc (h3 M') x)).fderiv
     show (ζ x*dq ℓ r (L.a i k) (x+t))*fderiv O (uM M-uM M') x (xe i)=(ζ x*dq ℓ r (L.a i k) (x+t))*fderiv O (uM M) x (xe i) - (ζ x*dq ℓ r (L.a i k) (x+t))*fderiv O (uM M') x (xe i)
     rw[ue,Ja];ring
    have hR:=(((uy.mul (xM i (h3 M))).differentiable (by simp) z).hasFDerivAt.sub
     ((uy.mul (xM i (h3 M'))).differentiable (by simp) z).hasFDerivAt).fderiv
    rw[ut,hR,Ja]
   linarith only [hd1,ui]
  rw[show (λ z=>h5 M z-h5 M' z) =
   λ z=>h9 (λ x=>g M x-g M' x) (λ x=>uM M x-uM M' x) z by funext z;exact congrFun hY z]
  have h:=(hi _ _ ((hg M).1.sub (hg M').1) ((hg M).2.1.sub (hg M').2.1) (xd (hg M).2.2 (hg M').2.2)
   ((h3 M).sub (h3 M')) ((h4 M).sub (h4 M')) (xd (h8 M) (h8 M'))).2
  have uh:(Real.sqrt Klin*(ε M+εu M)+Real.sqrt Klin*(ε M'+εu M'))^2<=(ε_r M+ε_r M')^2:=pow_le_pow_left₀ (K2 (Q5 (yi _) (K2 (hε_nn M) (hεu_nn M))) (Q5 (yi _) (K2 (hε_nn M') (hεu_nn M')))) (KM ((QN _ _).trans (QP _ _)) ((QN _ _).trans (QP _ _))) 2;have hq:Klin*((ε M+εu M)+(ε M'+εu M'))^2=(Real.sqrt Klin*(ε M+εu M)+Real.sqrt Klin*(ε M'+εu M'))^2:=by rw[<-Wx,QG,Qj hh]
  have u0:(ε M+ε M')^2+(εu M+εu M')^2<=((ε M+εu M)+(ε M'+εu M'))^2:=by
   have h1:0<=(ε M+ε M')*(εu M+εu M'):=Q5 (K2 (hε_nn M) (hε_nn M')) (K2 (hεu_nn M) (hεu_nn M'));have heq:((ε M+εu M)+(ε M'+εu M'))^2=(ε M+ε M')^2+(εu M+εu M')^2+2*((ε M+ε M')*(εu M+εu M')):=by ring
   linarith
  exact (h.trans (j6 ((KM (uu M M') (hM M M')).trans u0) hh)).trans (hq.le.trans uh)
 have hT:∀ M φ,ContDiff O Z8 φ -> Q1 φ -> tsupport φ ⊆ Metric.ball (wx d) hp →
  |wE (U2.shift L (t+r • xe ℓ) hB) (h5 M) (wr M) φ| <= ε_r M*xj φ:=
  λ M φ hφ_cd hφ_cs hφ_sub=>by
   have uf:wE (U2.shift L (t+r • xe ℓ) hB) (h5 M) (wr M) φ =
    wE (U2.shift L t (λ z hz=>hD z (Qs hH hz))) (g M) (uM M) (λ x=>-dq ℓ (-r) φ x):=by
    have hid:=k9 ℓ (r:=r) (a:=λ i k z=>L.a i k (z+t)) (c:=λ z=>L.c (z+t))
     (g:=g M) (w:=uM M) (φ:=φ) (λ i k=>wY 1 ((L.ha_cd i k).comp (contDiff_id.add Qo))) (L.hc_cd.continuous.comp (by fun_prop)) (hg M).1.continuous (wY 2 (h3 M)) (wY 2 hφ_cd) hφ_cs
    have hζ1:∀ z ∈ tsupport φ,ζ z=1 ∧ ζ (z+r • xe ℓ)=1:=λ z hz => ⟨hζ_one z (Q6 (Qs (by dsimp[hp];linarith) (hφ_sub hz))),hζ_one _ (Q6 (wO (hφ_sub hz) ((wR ℓ r).trans_lt h6) (by dsimp[hp];linarith)))⟩;have hK:∀ i k,Integrable (λ z=>fderiv O (λ x=>(ζ x*dq ℓ r (L.a i k) (x+t))*fderiv O (uM M) x (xe i)) z (xe k)*φ z):=λ i k=>qV (xM k ((hζ_cd.mul ((xF ℓ r (L.ha_cd i k)).comp (by fun_prop))).mul (xM i (h3 M)))).continuous hφ_cd.continuous hφ_cs;have hJ:∀ i k,Integrable (λ z=>dq ℓ r (λ x=>L.a i k (x+t)) z*fderiv O (uM M) z (xe i)*fderiv O φ z (xe k)):=λ i k=>qV ((xF ℓ r ((L.ha_cd i k).comp (by fun_prop))).continuous.mul (xM i (h3 M)).continuous) (xM k hφ_cd).continuous (qm k hφ_cs);have hZ : -∫ z,(∑ i:Fin d,∑ k:Fin d,fderiv O (λ x=>(ζ x*dq ℓ r (L.a i k) (x+t))*fderiv O (uM M) x (xe i)) z (xe k))*φ z =
     ∫ z,∑ i:Fin d,∑ k:Fin d,dq ℓ r (λ x=>L.a i k (x+t)) z*fderiv O (uM M) z (xe i)*fderiv O φ z (xe k):=by
     simp_rw[Qr];rw[QX _ λ i _=>QO _ λ k _=>hK i k,QX _ λ i _=>QO _ λ k _=>hJ i k,<-KO];refine yp rfl λ i _=>?_;rw[QX _ λ k _=>hK i k,QX _ λ k _=>hJ i k,<-KO];refine yp rfl λ k _=>?_;have ud:z0 (λ x=>(ζ x*dq ℓ r (L.a i k) (x+t))*fderiv O (uM M) x (xe i)):=(hζ_cd.mul ((xF ℓ r (L.ha_cd i k)).comp (contDiff_id.add Qo))).mul (xM i (h3 M));rw[wv k (wY 1 ud) (wY 1 hφ_cd) hφ_cs,neg_neg];refine Qb (Qd _ λ z=>?_)
     by_cases hz:z ∈ tsupport φ
     · dsimp only;rw[(hζ1 z hz).1,QW];unfold dq;simp[add_right_comm]
     · simp[wq hz k]
    have hx:Integrable (λ z=>(∑ i:Fin d,∑ k:Fin d,L.a i k (z+r • xe ℓ+t)*fderiv O (dq ℓ r (uM M)) z (xe i)*fderiv O φ z (xe k)) +L.c (z+r • xe ℓ+t)*dq ℓ r (uM M) z*φ z-dq ℓ r (g M) z*φ z+dq ℓ r (λ x=>L.c (x+t)) z*uM M z*φ z):=
     (((Qx _ λ i _=>Qx _ λ k _ => qV (((L.ha_cd i k).continuous.comp (by fun_prop)).mul (xM i (h7 M)).continuous) (xM k hφ_cd).continuous (qm k hφ_cs)).add (qV ((L.hc_cd.continuous.comp (by fun_prop)).mul (h7 M).continuous) hφ_cd.continuous hφ_cs)).sub (qV (xF ℓ r (hg M).1).continuous hφ_cd.continuous hφ_cs)).add (qV ((xF ℓ r (L.hc_cd.comp (by fun_prop))).continuous.mul (h3 M).continuous) hφ_cd.continuous hφ_cs)
    unfold wE;dsimp only[U2.shift];have hL1:(∫ z,((∑ i:Fin d,∑ k:Fin d,L.a i k (z+(t+r • xe ℓ))*fderiv O (wr M) z (xe i)*fderiv O φ z (xe k)) +L.c (z+(t+r • xe ℓ))*wr M z*φ z-h5 M z*φ z)) =
     (∫ z,((∑ i:Fin d,∑ k:Fin d,L.a i k (z+r • xe ℓ+t)*fderiv O (dq ℓ r (uM M)) z (xe i)*fderiv O φ z (xe k)) +L.c (z+r • xe ℓ+t)*dq ℓ r (uM M) z*φ z-dq ℓ r (g M) z*φ z+dq ℓ r (λ x=>L.c (x+t)) z*uM M z*φ z)) -
     ∫ z,(∑ i:Fin d,∑ k:Fin d,fderiv O (λ x=>(ζ x*dq ℓ r (L.a i k) (x+t))*fderiv O (uM M) x (xe i)) z (xe k))*φ z:=by
     rw[<-integral_sub hx (by simp_rw[Qr];exact QO _ λ i _=>QO _ λ k _=>hK i k)];refine Qb (Qd _ λ z=>?_)
     by_cases hz:z ∈ tsupport φ
     · dsimp[h5,h9,wr]
       rw[show z+(t+r • xe ℓ)=z+r • xe ℓ+t by abel,show dq ℓ r (λ x=>ζ x*g M x) z=dq ℓ r (g M) z by unfold dq;dsimp only;rw[(hζ1 z hz).1,(hζ1 z hz).2];ring,(hζ1 z hz).1,QW,show dq ℓ r L.c (z+t)=dq ℓ r (λ x=>L.c (x+t)) z by unfold dq;simp[add_right_comm]];ring
     · simp[Q0 hz,wq hz]
    rw[show (∫ z,((∑ i:Fin d,∑ k:Fin d,L.a i k (z+(t+r • xe ℓ))*fderiv O (wr M) z (xe i)*fderiv O φ z (xe k)) +L.c (z+(t+r • xe ℓ))*wr M z*φ z-h5 M z*φ z))=_ from hL1,
     sub_eq_add_neg,hZ,<-Qy hx (QO _ λ i _=>QO _ λ k _=>hJ i k)]
    exact (Qb (Qd _ λ z=>by ring)).trans hid
   rw[uf]
   have hφr_sub:tsupport (λ x=>-dq ℓ (-r) φ x) ⊆ Metric.ball (wx d) (R_in+2.5*δ):=by
    have hcl:IsClosed (tsupport φ ∪ ((λ z=>z+r • xe ℓ) '' tsupport φ)):=(zd φ).union (hφ_cs.isCompact.image (continuous_id.add y9)).isClosed;refine (QD (λ z hz=>?_) hcl).trans λ z hz=>?_
    · by_cases h1:z ∈ tsupport φ
      · exact Or.inl h1
      · refine Or.inr ⟨z-r • xe ℓ,?_,Kz _ _⟩
        by_contra hn;apply hz;change -dq ℓ (-r) φ z=0
        rw[wA,dq,Kz,Q0 h1,Q0 hn];ring
    · rcases hz with h1|⟨y,hy,rfl⟩
      · exact Qs (by dsimp[hp];linarith) (hφ_sub h1)
      · exact wO (hφ_sub hy) ((wR ℓ r).trans_lt h6) (by dsimp[hp];linarith)
   have h1:=u2 M _ (xF ℓ (-r) hφ_cd).neg (xD ℓ (-r) hφ_cs).neg hφr_sub;have h2:=wa ℓ hm (wY 2 hφ_cd) hφ_cs;rw[KN hr.1] at h2
   calc |wE _ (g M) (uM M) (λ x=>-dq ℓ (-r) φ x)|
       <= εr M*((2/r)*xj φ):=h1.trans (j6 h2 (hεr_nn M))
     _ <= ε_r M*xj φ:=by rw[<-QF];exact Q8 (QN _ _) (Qm _)
 obtain ⟨uw_r,u7⟩:=q8 (λ M=>hχ_cd.mul (h7 M)) (λ M=>x6 hχ_cs) (λ M=>xa hsubχ) (λ M M'=>by
   rw[show (λ z=>χ z*wr M z - χ z*wr M' z)=λ z=>χ z*(wr M z-wr M' z) by funext z;ring];have ⟨hs0,hle0⟩:=wV (X6 1) (qB 1 ((h7 M).sub (h7 M')) ((hu M).sub (hu M')) (xd (hw M) (hw M')))
   exact ((hCχ0 _ ((h7 M).continuous.sub (h7 M').continuous) hs0).2.trans (Q3 (hle0.trans (u8 M M')) hCχ0_nn)).trans_eq (by rw[show (Real.sqrt Cχ0*εu M+Real.sqrt Cχ0*εu M')^2=Cχ0*(εu M+εu M')^2 by rw[<-Wx,QG,Qj hCχ0_nn]]))
  (λ M=>Q5 (Qm _) (hεu_nn M)) (by have h:=hεu_lim.const_mul (Real.sqrt Cχ0);rwa[mul_zero] at h)
 have hL:=hCχ (by linarith) (t+r • xe ℓ) u5 (Qm _) (Qm _) hεr_nn' hεr_lim'
  (λ M=>(hi _ _ (hg M).1 (hg M).2.1 (hg M).2.2 (h3 M) (h4 M) (h8 M)).1) (λ M=>⟨h7 M,hu M,hw M⟩) uj ug (λ M M'=>(u8 M M').trans (pow_le_pow_left₀ (K2 (hεu_nn M) (hεu_nn M')) (KM ((QP _ _).trans (QP _ _)) ((QP _ _).trans (QP _ _))) 2))
  up u7 hT
 let rem:ℕ -> xH d->O:=λ M z=>dq ℓ r χ z*uM M (z+r • xe ℓ);have hl:∀ (v:xH d->O),z0 v->Q1 v->tsupport v ⊆ Metric.ball (wx d) hO->Summable (λ n:xL d=>xz (s+2) v n) →
  Summable (λ n:xL d=>xi n^(s+2)*‖xm (λ z=>dq ℓ r χ z*v (z+r • xe ℓ)) n‖^2) ∧xI (s+2) (xm (λ z=>dq ℓ r χ z*v (z+r • xe ℓ))) ≤
   Cdχ ℓ*xI (s+2) (xm v):=λ v hv hcs hb hsv=>by
  have ⟨hsq,hbdq⟩:=hCdχ ℓ (-r) (neg_ne_zero.mpr hm) (by simpa using h6) v hv.continuous hsv;have uk:∀ n,‖xm (λ z=>dq ℓ r χ z*v (z+r • xe ℓ)) n‖ =
   ‖xl (λ y=>((dq ℓ (-r) χ y*v y:O):X)) n‖:=λ n=>by
   have un:tsupport (λ y=>dq ℓ (-r) χ y*v y) ⊆ x9 d:=(Qq λ z hz=>by by_contra hn;apply hz;simp[Za hn]).trans (hb.trans hP)
   have u4:(λ z=>dq ℓ (-r) χ (z+r • xe ℓ)*v (z+r • xe ℓ)) =
    λ z=>dq ℓ r χ z*v (z+r • xe ℓ):=by
    funext z;rw[wA,Ka]
   have hft_oc:tsupport (λ z=>dq ℓ r χ z*v (z+r • xe ℓ)) ⊆ x9 d:=
    (QD (λ z hz=>show z ∈ (λ y=>y-r • xe ℓ) '' tsupport v from ⟨z+r • xe ℓ,QH v (λ h0=>(Function.mem_support.mp hz) (by simp[h0])),Ka z _⟩) (hcs.isCompact.image (continuous_id.sub Qk)).isClosed).trans (by
      rintro z ⟨y,hy,rfl⟩ k _;have hc:=hf (by dsimp[hO,ul];linarith) y (hb hy) k;have hd:(y-r • xe ℓ) k=y k-if k=ℓ then r else 0:=by by_cases hk:k=ℓ <;> simp[xe,hk]
      show 0 < (y-r • xe ℓ) k ∧ (y-r • xe ℓ) k < 1
      rw[hd];split_ifs <;> rw[Xp] at h6 <;> exact ⟨by linarith,by linarith⟩)
   have h1:=k7 (f:=λ y=>dq ℓ (-r) χ y*v y) (t:=r • xe ℓ) un (by rwa[u4]) n;have um:(λ z=>(((dq ℓ (-r) χ (z+r • xe ℓ)*v (z+r • xe ℓ):O):X))) =
    λ z=>((dq ℓ r χ z*v (z+r • xe ℓ):O):X):=by
    funext z;exact congrArg XW (congrFun u4 z)
   simpa only [um] using h1
  exact ⟨hsq.congr λ n=>by rw[uk n],(QV λ n=>by rw[uk n]).le.trans hbdq⟩
 have hA:∀ M,z0 (rem M):=λ M=>(xF ℓ r hχ_cd).mul ((h3 M).comp (contDiff_id.add Qo))
 have hW:∀ M,Q1 (rem M):=λ M =>
  Z2 ((h4 M).isCompact.image (continuous_id.sub Qk)) λ z hz => ⟨z+r • xe ℓ,QH _ (λ h0=>hz (by simp[rem,h0])),Ka z _⟩
 have hX:∀ M,tsupport (rem M) ⊆ x9 d:=λ M =>
  (QD (λ z hz=>show z ∈ (λ y=>y-r • xe ℓ) '' tsupport (uM M) from ⟨z+r • xe ℓ,QH _ (λ h0=>(Function.mem_support.mp hz) (by simp[rem,h0])),Ka z _⟩) ((h4 M).isCompact.image (continuous_id.sub Qk)).isClosed).trans (by
    rintro z ⟨y,hy,rfl⟩ k _;have hc:=hf (by linarith) y (he M hy) k;have hd:(y-r • xe ℓ) k=y k-if k=ℓ then r else 0:=by by_cases hk:k=ℓ <;> simp[xe,hk]
    show 0 < (y-r • xe ℓ) k ∧ (y-r • xe ℓ) k < 1
    rw[hd];split_ifs <;> rw[Xp] at h6 <;> exact ⟨by linarith,by linarith⟩)
 obtain ⟨urem,u6⟩:=q8 hA hW hX (λ M M'=>by
   rw[show (λ z=>rem M z-rem M' z)=λ z=>dq ℓ r χ z*(uM M (z+r • xe ℓ)-uM M' (z+r • xe ℓ)) by funext z;dsimp[rem];ring];have ⟨hs,hbd⟩:=hl (λ x=>uM M x-uM M' x) ((h3 M).sub (h3 M')) ((h4 M).sub (h4 M'))
    (xd (he M) (he M')) (qB (s+2) ((h3 M).sub (h3 M')) ((h4 M).sub (h4 M')) (xd (h8 M) (h8 M')))
   have hq:Cdχ ℓ*(εu M+εu M')^2=(Real.sqrt (Cdχ ℓ)*εu M+Real.sqrt (Cdχ ℓ)*εu M')^2:=by rw[show Real.sqrt (Cdχ ℓ)*εu M+Real.sqrt (Cdχ ℓ)*εu M'=Real.sqrt (Cdχ ℓ)*(εu M+εu M') by ring,QG,Qj (hCdχ_nn ℓ)]
   exact ((wV (X6 _) hs).2.trans (hbd.trans (j6 (hM M M') (hCdχ_nn ℓ)))).trans_eq hq)
  (λ M=>Q5 (Qm _) (hεu_nn M)) (by simpa using hεu_lim.const_mul (Real.sqrt (Cdχ ℓ)))
 have ho:Summable (λ n:xL d=>xi n^(s+2)*‖urem n‖^2) ∧ xI (s+2) urem<=Cdχ ℓ*Cηt*(B^2+G^2):=by
  have hI:∀ F:Finset (xL d),∑ n ∈ F,xi n^(s+2)*‖urem n‖^2 ≤ Cdχ ℓ*Cηt*(B^2+G^2):=λ F =>
   X2 (QK F λ n _=>((u6 n).norm.pow 2).const_mul (xi n^(s+2))) (K5 λ M=>by
     have ⟨hsM,hbdM⟩:=hl (uM M) (h3 M) (h4 M) (he M) (hj M).1
     exact (hsM.sum_le_tsum F λ n _=>Q5 (Qt (wF n).le _) (Q4 _)).trans (hbdM.trans ((Q3 (hj M).2 (hCdχ_nn ℓ)).trans_eq (by ring))))
  have hs:=Ke (λ n=>Q5 (Qt (wF n).le _) (Q4 _)) hI;exact ⟨hs,hs.tsum_le_of_sum_le hI⟩
 have u1:∀ n:xL d,((jk ((2*Zp*r*(n ℓ:O):O)*Zi)-1)/(r:X))*uw n=uw_r n+urem n:=λ n =>
  W4 ((hE n).const_mul _) (((u7 n).add (u6 n)).congr λ M=>by
   have uz:=wS (w:=λ x=>χ x*uM M x) ℓ hδ hm h6 (hχ_cd.continuous.mul (h3 M).continuous)
    (λ z ⟨k,hk⟩=>by by_contra uk;have hc:=hχ_cube z (QH χ λ h0=>uk (by simp[h0])) k;rcases hk with ha|hb <;> linarith) n
   dsimp only[xm] at uz ⊢;rw[<-uz,show (λ z=>((dq ℓ r (λ x=>χ x*uM M x) z:O):X))=λ z=>(((χ z*wr M z)+rem M z:O):X) by funext z;exact congrArg XW (by dsimp only[wr,rem,dq];ring)]
   exact (xo (f:=λ z=>χ z*wr M z) (g:=rem M) (hχ_cd.continuous.mul (h7 M).continuous) (hA M).continuous n).symm)
 have hI:∀ F:Finset (xL d),∑ n ∈ F,xi n^(s+2) * ‖(jk ((2*Zp*r*(n ℓ:O):O)*Zi)-1)/(r:X)‖^2*‖uw n‖^2 ≤ Mr^2:=λ F=>by
  have hU:xI (s+2) uw_r<=Cℓ*(B^2+G^2):=
   hL.2.trans (by
    rw[Qj (Q5 hCηt_nn (K2 (Q4 B) (Q4 G))),Qj (Q5 hF (K2 (Q4 B) (Q4 G)))]
    rw[hCℓ_eq];linarith)
  have hsum_dχ_le:=Zf (f:=Cdχ) (λ _ _=>hCdχ_nn _) (Qh ℓ)
  calc ∑ n ∈ F,xi n^(s+2)*‖(jk ((2*Zp*r*(n ℓ:O):O)*Zi)-1)/(r:X)‖^2*‖uw n‖^2
      ≤ ∑ n ∈ F,(2*(xi n^(s+2)*‖uw_r n‖^2)+2*(xi n^(s+2)*‖urem n‖^2)):=
        yq λ n _=>by
          have h1:‖(Complex.exp ((2*Real.pi*r*(n ℓ:O):O)*Complex.I)-1)/(r:X)‖^2*‖uw n‖^2=‖uw_r n+urem n‖^2:=by rw[<-u1 n,Qp,QG]
          have hns:=w1 (uw_r n) (urem n);linarith only [Q3 (h1.le.trans hns) (Qt (wF n).le (s+2))]
    _=2*(∑ n ∈ F,xi n^(s+2)*‖uw_r n‖^2)+2*(∑ n ∈ F,xi n^(s+2)*‖urem n‖^2):=by rw[Qz,<-Ql,<-Ql]
    _<=2*xI (s+2) uw_r+2*xI (s+2) urem:=KM (Q3 (hL.1.sum_le_tsum F λ n _=>Q5 (Qt (wF n).le _) (Q4 _)) (by norm_num)) (Q3 (ho.1.sum_le_tsum F λ n _=>Q5 (Qt (wF n).le _) (Q4 _)) (by norm_num))
    _<=Mr^2:=by
     rw[uc];have hV:xI (s+2) urem ≤ (∑ ℓ':Fin d,Cdχ ℓ')*Cηt*(B^2+G^2):=ho.2.trans (j7 (j7 hsum_dχ_le hCηt_nn) u3);linarith [hU,hV]
 have hS:=Ke (λ n=>by positivity [wF n]) hI
 exact ⟨hS,hS.tsum_le_of_sum_le hI⟩
lemma qx {d:ℕ}(hp:0 < d) (s:ℕ) :
 ∀ {R_in R_U ρ R_out:O},0 < R_in->R_in < R_U->0 < ρ -> R_U+ρ < R_out->R_out < 1/2 →∀ (L:U2 d R_out) {χ:xH d->O},
  ContDiff O Z8 χ -> Q1 χ -> (∀ z,0 ≤ χ z ∧ χ z ≤ 1)->tsupport χ ⊆ Metric.ball (wx d) R_in →
 ∃ C:O,0 ≤ C ∧∀ (hQ:R_U+ρ < R_out) (t:xH d) (ht:dist t 0 < ρ),
  ∀ {g w:ℕ -> xH d->O}{ε : ℕ -> O}{B G:O}{uw:xL d->X},0 ≤ B->0 ≤ G->(∀ N,0 ≤ ε N)->Tendsto ε atTop (𝓝 0)->(∀ N,z0 (g N) ∧ Q1 (g N) ∧ tsupport (g N) ⊆ x9 d) →(∀ N,z0 (w N) ∧ Q1 (w N) ∧ tsupport (w N) ⊆ x9 d)->(∀ N,xI 1 (xm (w N)) ≤ B^2) →(∀ N,xI s (xm (g N)) ≤ G^2)->(∀ N M,xI 1 (xm (λ z=>w N z-w M z)) ≤ (ε N+ε M)^2) →(∀ N M,xI s (xm (λ z=>g N z-g M z)) ≤ (ε N+ε M)^2)->(∀ n,Tendsto (λ N=>xm (λ z=>χ z*w N z) n) atTop (𝓝 (uw n))) →(∀ N φ,ContDiff O Z8 φ -> Q1 φ -> tsupport φ ⊆ Metric.ball (wx d) R_U →
    |wE (U2.shift L t (λ z hz=>wO hz ht hQ.le)) (g N) (w N) φ| <= ε N*xj φ) →
   Summable (λ n:xL d=>xi n^(s+2)*‖uw n‖^2) ∧xI (s+2) uw<=C*(B^2+G^2):=by
 induction s with
 | zero =>
   intro R_in R_U ρ R_out hpos hlt hρ hRU hhalf L χ hχ_cd hχ_cs hχ_bdd hχ_sub;obtain ⟨C,hV,hC⟩:=wo hp hpos hlt hρ hRU hhalf L hχ_cd hχ_cs hχ_bdd hχ_sub
   exact ⟨C,hV,λ hQ t ht {g w ε B G uw} hB hG hε_nn hε_lim hg hw hw_bd hg_bd hw_c hg_c hu_conv hweak=>by
    have h:=hC hQ t ht (g:=g) (w:=w) (ε:=ε) (B:=B) (G:=G) (uw:=uw)
     hB hG hε_nn hε_lim hg hw hw_bd hg_bd hw_c hg_c hu_conv (by exact hweak)
    exact h⟩
 | succ s ih =>
   intro R_in R_U ρ R_out hpos hlt hρ hRU hhalf L χ hχ_cd hχ_cs hχ_bdd hχ_sub;let W:O:=min (R_U-R_in) (R_out-R_U - ρ)/8;have hδ:0 < W:=XM (lt_min (sub_pos.mpr hlt) (by linarith)) (by norm_num);have hδ1:W<=(R_U-R_in)/8:=K4 (Yr _ _) (by norm_num);have hδ2:W<=(R_out-R_U - ρ)/8:=K4 (Yd _ _) (by norm_num);let hN:=R_in+W;let hl:=R_in+3*W;let he:=R_in+4.5*W;let h9:=R_in+5*W;have hsubχ:tsupport χ ⊆ x9 d:=hχ_sub.trans (k8 hpos (by linarith));obtain ⟨η₂,hη2_cd,hη2_cs,hη2_bdd,hη2_one,hη2_sub⟩:=km (by linarith:0 < R_in+2.5*W) (by dsimp[hl];linarith:R_in+2.5*W < hl);obtain ⟨η,hη_cd,hη_cs,hη_bdd,hη_one,hη_sub⟩:=km (by linarith:0 < R_in+3.5*W) (by dsimp[he];linarith:R_in+3.5*W < he);obtain ⟨Q,hζ_cd,hζ_cs,hζ_bdd,hζ_one,hζ_sub⟩:=km (by linarith:0 < R_in+4.5*W) (by dsimp[h9];linarith:R_in+4.5*W < h9);have h5:Metric.ball (wx d) hl ⊆ x9 d:=k8 (by dsimp[hl];linarith) (by dsimp[hl];linarith);have h6:Metric.ball (wx d) he ⊆ x9 d:=k8 (by dsimp[he];linarith) (by dsimp[he];linarith);have ha:Metric.ball (wx d) h9 ⊆ x9 d:=k8 (by dsimp[h9];linarith) (by dsimp[h9];linarith)
   have hc:∀ {R':O},R' ≤ h9 -> ∀ z ∈ Metric.ball (wx d) R',∀ k:Fin d,2*W < z k ∧ z k < 1-2*W:=
    λ hT z hz k=>by
     have hm:=(We (by dsimp[h9] at hT;linarith)).mp (Metric.mem_ball.mp (Qs hT hz)) k;simp only[Real.dist_eq,wx] at hm;rw[Xp] at hm;dsimp[h9] at hm;exact ⟨by linarith,by linarith⟩
   have hζ_cube:∀ z ∈ tsupport Q,∀ k:Fin d,2*W < z k ∧ z k < 1-2*W:=λ z hz=>hc Xz z (hζ_sub hz);have hχ_cube:∀ z ∈ tsupport χ,∀ k:Fin d,2*W < z k ∧ z k < 1-2*W:=λ z hz=>hc (by dsimp[h9];linarith) z (hχ_sub hz);have hζ_out:∀ (ℓ:Fin d) z (_:z ∈ tsupport Q) (t:xH d) (_:dist t 0 < ρ) (s':O) (_ : |s'| < W),z+t+s' • xe ℓ ∈ Metric.closedBall (wx d) R_out:=λ ℓ z hz t ht s' hs' => Q6 (wO (wO (hζ_sub hz) ht (Xz:h9+ρ ≤ h9+ρ)) ((wR ℓ s').trans_lt hs') (by dsimp[h9];linarith));obtain ⟨Cη,hCη_nn,hCη⟩:=ih (by dsimp[he];linarith) (by dsimp[he];linarith:he < R_U) hρ hRU hhalf L hη_cd hη_cs hη_bdd hη_sub;obtain ⟨Cχ,hCχ_nn,hCχ⟩:=ih hpos (by dsimp[hN];linarith:R_in < hN) (by linarith:0 < ρ+W) (by dsimp[hN];linarith) hhalf L hχ_cd hχ_cs hχ_bdd hχ_sub;obtain ⟨Cη2_2,hCη2_2_nn,hCη2_2⟩:=qG (s+2) hη2_cd hη2_cs (hη2_sub.trans h5);obtain ⟨Cη2_1,hCη2_1_nn,hCη2_1⟩:=qG 1 hη2_cd hη2_cs (hη2_sub.trans h5);obtain ⟨Cη1,hCη1_nn,hCη1⟩:=qG 1 hη_cd hη_cs (hη_sub.trans h6);obtain ⟨Cζ_sp1,hCζ_sp1_nn,hCζ_sp1⟩:=qG (s+1) hζ_cd hζ_cs (hζ_sub.trans ha);obtain ⟨Cχ_s2,hCχ_s2_nn,hCχ_s2⟩:=qG (s+2) hχ_cd hχ_cs hsubχ;obtain ⟨Cχ0,hCχ0_nn,hCχ0⟩:=qG 0 hχ_cd hχ_cs hsubχ;choose Ca hCa_nn hCa using λ (ℓ i k:Fin d)=>qh (s+1) ℓ hζ_cd hζ_cs hζ_sub ha (L.ha_cd i k) (hζ_out ℓ);choose Cc hCc_nn hCc using λ (ℓ:Fin d)=>qh s ℓ hζ_cd hζ_cs hζ_sub ha L.hc_cd (hζ_out ℓ);choose Cdχ hCdχ_nn hCdχ using λ (ℓ:Fin d)=>k2 (s+2) ℓ hδ hχ_cd hχ_cs hχ_cube;obtain ⟨CB,hO,hCB⟩:=k0 L (R_U:=R_in+2.5*W) (ρ:=ρ) (λ z hz t ht=>Q6 (wO hz ht (by linarith)));let Cηt:=Cη2_2*Cη;let hL:=4*(Cζ_sp1+(d:O)^2*∑ ℓ:Fin d,∑ i:Fin d,∑ k:Fin d,Ca ℓ i k+∑ ℓ:Fin d,Cc ℓ);let Kg:=hL*(1+Cηt);let Cℓ:=Cχ*(Cηt+Kg);let hU:=Cχ_s2*Cηt+(d:O)*(2*Cℓ+2*(∑ ℓ:Fin d,Cdχ ℓ)*Cηt);have hSA_nn:0 ≤ ∑ ℓ:Fin d,∑ i:Fin d,∑ k:Fin d,Ca ℓ i k:=yr λ _ _=>yr λ _ _=>yr λ _ _=>hCa_nn _ _ _;have hSc_nn:0 ≤ ∑ ℓ:Fin d,Cc ℓ:=yr λ _ _=>hCc_nn _;have hR:0 ≤ ∑ ℓ:Fin d,Cdχ ℓ:=yr λ _ _=>hCdχ_nn _;have hn:0<=hL:=by dsimp[hL];positivity
   have hCηt_nn:0<=Cηt:=Q5 hCη2_2_nn hCη_nn;have hP:0<=Kg:=by dsimp[Kg];positivity
   have hCℓ_nn:0<=Cℓ:=by dsimp[Cℓ];positivity
   refine ⟨hU,by dsimp[hU];positivity,λ _ t ht {g w ε B G uw} hB hG hε_nn hε_lim hg hw hw_bd hg_bd hw_c hg_c hu_conv hweak=>?_⟩;have hW:0<=B^2+G^2:=by positivity
   have hηw_c:∀ N M,xI 1 (xm (λ z=>η z*w N z - η z*w M z)) ≤
    (Z9 Cη1*ε N+Z9 Cη1*ε M)^2:=λ N M=>by
    rw[show (λ z=>η z*w N z - η z*w M z)=λ z=>η z*(w N z-w M z) by funext z;ring];have u4:=qB 1 ((hw N).1.sub (hw M).1) ((hw N).2.1.sub (hw M).2.1) (xd (hw N).2.2 (hw M).2.2);exact ((hCη1 _ ((hw N).1.continuous.sub (hw M).1.continuous) u4).2.trans (Q3 (hw_c N M) hCη1_nn)).trans_eq (by rw[<-Wx,QG,Qj hCη1_nn])
   obtain ⟨uwη,huwη⟩:=q8 (λ N=>hη_cd.mul (hw N).1) (λ N=>x6 hη_cs) (λ N=>xa (hη_sub.trans h6)) (λ N M=>(wV (X6 1) (qB 1 ((hη_cd.mul (hw N).1).sub (hη_cd.mul (hw M).1)) ((x6 hη_cs).sub (x6 hη_cs)) (xd (xa (hη_sub.trans h6)) (xa (hη_sub.trans h6))))).2.trans (hηw_c N M)) (λ N=>Q5 (Qm _) (hε_nn N)) (by simpa using hε_lim.const_mul (Real.sqrt Cη1));have hη_reg:=hCη hRU t ht hB hG hε_nn hε_lim hg hw hw_bd
    (λ N=>(wV (Nat.le_succ s) (qB (s+1) (hg N).1 (hg N).2.1 (hg N).2.2)).2.trans (hg_bd N))
    hw_c (λ N M=>(wV (Nat.le_succ s) (qB (s+1) ((hg N).1.sub (hg M).1) ((hg N).2.1.sub (hg M).2.1) (xd (hg N).2.2 (hg M).2.2))).2.trans (hg_c N M))
    huwη hweak
   have hj:∀ n,uwη (-n)=starRingEnd X (uwη n):=λ n => W4 (huwη (-n)) (((continuous_star.tendsto _).comp (huwη n)).congr λ N=>(kG _ n).symm);have hηw_d:=ku 1 (λ N=>hη_cd.mul (hw N).1) (λ N=>x6 hη_cs)
    (λ N=>xa (hη_sub.trans h6)) huwη hηw_c (by simpa using hε_lim.const_mul (Real.sqrt Cη1))
   let tail:ℕ -> O:=λ M=>xI (s+2) (λ n=>uwη n-x0 M uwη n);have h8:Tendsto tail atTop (𝓝 0):=qu (s+2) hη_reg.1;have h7:∀ M,Summable (λ n:xL d=>xi n^(s+2)*‖uwη n-x0 M uwη n‖^2):=λ M => hη_reg.1.of_nonneg_of_le (λ n=>by positivity [wF n]) λ n=>by simp only[x0];split_ifs <;> simp;positivity [wF n]
   let uM:ℕ -> xH d->O:=λ M z=>η₂ z*(x7 M uwη z).re;have h4:∀ M,z0 (uM M):=λ M=>hη2_cd.mul (qy M uwη);have hy:∀ M,Q1 (uM M):=λ M=>x6 hη2_cs;have hK:∀ M,tsupport (uM M) ⊆ Metric.ball (wx d) hl:=λ M=>xa hη2_sub;have hA:∀ M,tsupport (uM M) ⊆ x9 d:=λ M=>(hK M).trans h5
   have hi:∀ M,Summable (λ n:xL d=>xz (s+2) (uM M) n) ∧xI (s+2) (xm (uM M)) ≤ Cηt*(B^2+G^2):=λ M=>by
    have u0:∀ n,xi n^(s+2)*‖xl (λ z=>((x7 M uwη z).re:X)) n‖^2 ≤ xi n^(s+2)*‖uwη n‖^2:=λ n=>by rw[qK M hj n];simp only[x0];split_ifs <;> simp;positivity [wF n]
    have hs:=hη_reg.1.of_nonneg_of_le (λ n=>by positivity [wF n]) u0
    have ⟨hsm,hbdm⟩:=hCη2_2 _ (qy M uwη).continuous hs;exact ⟨hsm,hbdm.trans ((Q3 ((hs.tsum_le_tsum u0 hη_reg.1).trans hη_reg.2) hCη2_2_nn).trans_eq (by dsimp[Cηt];ring))⟩
   let εu:ℕ -> O:=λ M=>Z9 (2*Cη2_2)*Z9 (tail M);have hεu_nn:∀ M,0 ≤ εu M:=λ M=>by positivity
   have hεu_lim:Tendsto εu atTop (𝓝 0):=by simpa[εu] using ((Real.continuous_sqrt.tendsto 0).comp h8).const_mul (Real.sqrt (2*Cη2_2))
   have u1:∀ M M',xI (s+2) (xm (λ z=>uM M z-uM M' z)) ≤ (εu M+εu M')^2:=λ M M'=>by
    rw[show (λ z=>uM M z-uM M' z)=λ z=>η₂ z*((x7 M uwη z).re-(x7 M' uwη z).re) by funext z;dsimp[uM];ring];have u0:∀ n,xi n^(s+2)*‖xm (λ z=>(x7 M uwη z).re-(x7 M' uwη z).re) n‖^2 ≤
     2*(xi n^(s+2)*‖uwη n-x0 M uwη n‖^2)+2*(xi n^(s+2)*‖uwη n-x0 M' uwη n‖^2):=λ n=>by
     rw[xn (qy M uwη).continuous (qy M' uwη).continuous n];dsimp[xm];rw[qK M hj n,qK M' hj n,show x0 M uwη n-x0 M' uwη n=(uwη n-x0 M' uwη n)-(uwη n-x0 M uwη n) by ring];have hns:=w4 (uwη n-x0 M' uwη n) (uwη n-x0 M uwη n);linarith only [Q3 hns (Qt (wF n).le (s+2))]
    have u8:=((h7 M).mul_left 2).add ((h7 M').mul_left 2);have u7:=u8.of_nonneg_of_le (λ n=>by positivity [wF n]) u0
    have hT:=(u7.tsum_le_tsum u0 u8).trans_eq (by rw[((h7 M).mul_left 2).tsum_add ((h7 M').mul_left 2),K3,K3]);have u2:2*tail M+2*tail M'<=2*(Real.sqrt (tail M)+Real.sqrt (tail M'))^2:=by rw[add_sq,Qj (wu _ _),Qj (wu _ _)];nlinarith [Qm (tail M),Qm (tail M')]
    exact ((hCη2_2 _ ((qy M uwη).continuous.sub (qy M' uwη).continuous) u7).2.trans (Q3 (hT.trans u2) hCη2_2_nn)).trans_eq (by dsimp[εu];rw[<-Wx,QG,Qj (by positivity)];ring)
   have htr_sub_ηw:∀ (k:ℕ),k ≤ 1 -> ∀ M N,Summable (λ n:xL d=>xi n^k*‖xm (λ z=>(x7 M uwη z).re - η z*w N z) n‖^2) ∧
    xI k (xm (λ z=>(x7 M uwη z).re - η z*w N z))<=2*tail M+2*Cη1*ε N^2:=
    λ k hk M N=>by
     have ⟨hs,hbd⟩:=kQ hk (hη_cd.continuous.mul (hw N).1.continuous) hj (h7 M) (hηw_d N).1;have hd:=(hηw_d N).2;rw[QG,Qj hCη1_nn] at hd;exact ⟨hs,hbd.trans (by rw[QF];exact KM Xz (Q3 hd (by norm_num:(0:O)<=2)))⟩
   have hb:∀ n,Tendsto (λ M=>xm (λ z=>χ z*uM M z) n) atTop (𝓝 (uw n)):=λ n=>by
    have hX:∀ M,‖xm (λ z=>χ z*uM M z) n-uw n‖^2 ≤ 2*Cχ0*tail M:=λ M =>
     XA ((tendsto_const_nhds.sub (hu_conv n)).norm.pow 2) (by simpa using (((hε_lim.pow 2).const_mul Cη1).const_add (tail M)).const_mul (2*Cχ0)) (K5 λ N=>by
       dsimp only
       rw[<-xn (f:=λ z=>χ z*uM M z) (g:=λ z=>χ z*w N z) (hχ_cd.continuous.mul (h4 M).continuous) (hχ_cd.continuous.mul (hw N).1.continuous) n,show (λ z=>χ z*uM M z - χ z*w N z)=λ z=>χ z*((x7 M uwη z).re - η z*w N z) by
         funext z;by_cases hz:z ∈ tsupport χ
         · dsimp[uM];rw[hη2_one z (Q6 (Qs (by linarith) (hχ_sub hz))),hη_one z (Q6 (Qs (by linarith) (hχ_sub hz)))];push_cast;ring
         · simp[Q0 hz]]
       have ⟨hs0,hbd0⟩:=htr_sub_ηw 0 (by omega) M N;have ⟨hsm,hbdm⟩:=hCχ0 _ ((qy M uwη).continuous.sub (hη_cd.continuous.mul (hw N).1.continuous)) hs0;have h1:‖xm (λ z=>χ z*((x7 M uwη z).re - η z*w N z)) n‖^2 ≤
        xI 0 (xm (λ z=>χ z*((x7 M uwη z).re - η z*w N z))):=by
        have hT:=hsm.le_tsum n λ m _=>by positivity [wF m]
        simpa[xI,xz] using hT
       linarith only [(h1.trans hbdm).trans (Q3 hbd0 hCχ0_nn)])
    rw[Metric.tendsto_atTop];intro γ hγ
    obtain ⟨M₀,hM₀⟩:=(Metric.tendsto_atTop.mp (show Tendsto (λ M=>Z9 (2*Cχ0*tail M)) atTop (𝓝 0) by
     have h0:Tendsto (λ M=>2*Cχ0*tail M) atTop (𝓝 0):=by simpa using h8.const_mul (2*Cχ0)
     have h1:Tendsto (λ M=>Real.sqrt (2*Cχ0*tail M)) atTop (𝓝 (Real.sqrt 0)):=(Real.continuous_sqrt.tendsto 0).comp h0
     rwa[Real.sqrt_zero] at h1)) γ hγ
    refine ⟨M₀,λ M hM=>?_⟩;rw[Kl];have h1:=Xq ((hX M).trans_eq (Qj (Q5 (by linarith [hCχ0_nn]) (wu _ _))).symm) (Qm _);have h2:=hM₀ M hM;rw[Real.dist_eq,sub_zero,Km (Qm _)] at h2;rw[Km (Q7 _)] at h1;linarith
   have hD:Summable (λ n:xL d=>xi n^(s+2)*‖uw n‖^2) ∧ xI (s+2) uw<=Cχ_s2*Cηt*(B^2+G^2):=by
    have hY:∀ F:Finset (xL d),∑ n ∈ F,xi n^(s+2)*‖uw n‖^2 ≤ Cχ_s2*Cηt*(B^2+G^2):=λ F =>
     X2 (QK F λ n _=>((hb n).norm.pow 2).const_mul (xi n^(s+2))) (K5 λ M=>by
       have ⟨hsM,hbdM⟩:=hCχ_s2 (uM M) (h4 M).continuous (hi M).1
       exact (hsM.sum_le_tsum F λ n _=>by positivity [wF n]).trans (hbdM.trans ((Q3 (hi M).2 hCχ_s2_nn).trans_eq (by ring))))
    have hs:=Ke (λ n=>by positivity [wF n]) hY
    exact ⟨hs,hs.tsum_le_of_sum_le hY⟩
   have h3:∀ z ∈ Metric.ball (wx d) R_U,z+t ∈ Metric.ball (wx d) R_out:=λ z hz=>wO hz ht hRU.le;let εr:ℕ -> O:=λ M=>CB*Z9 (2*Cη2_1)*Z9 (tail M)+ε M;have hεr_nn:∀ M,0 ≤ εr M:=λ M=>K2 (by positivity) (hε_nn M);have hεr_lim:Tendsto εr atTop (𝓝 0):=by simpa[εr] using (((Real.continuous_sqrt.tendsto 0).comp h8).const_mul (CB*Real.sqrt (2*Cη2_1))).add hε_lim
   have hh:R_in+2.5*W<=R_U:=by norm_num;linarith [hδ,hδ1]
   have hH:∀ M φ,ContDiff O Z8 φ -> Q1 φ -> tsupport φ ⊆ Metric.ball (wx d) (R_in+2.5*W) →
    |wE (U2.shift L t (λ z hz=>h3 z (Qs hh hz))) (g M) (uM M) φ| <= εr M*xj φ:=
    λ M φ hφ_cd hφ_cs hφ_sub=>by
     refine ge_of_tendsto (show Tendsto (λ N=>(ε N+CB*Z9 (2*Cη2_1*(tail M+Cη1*ε N^2))+(ε N+ε M))*xj φ)
      atTop (𝓝 (εr M*xj φ)) by
      have hsq:Tendsto (λ N=>Real.sqrt (2*Cη2_1*(tail M+Cη1*ε N^2))) atTop (𝓝 (Real.sqrt (2*Cη2_1)*Real.sqrt (tail M))):=((Real.continuous_sqrt.tendsto _).comp (by simpa using (((hε_lim.pow 2).const_mul Cη1).const_add (tail M)).const_mul (2*Cη2_1))).trans_eq (by rw[Real.sqrt_mul (by positivity)])
      simpa[εr,QF] using ((hε_lim.add (hsq.const_mul CB)).add (hε_lim.add_const (ε M))).mul_const (xj φ)) (K5 λ N=>?_)
     have hI:∀ z ∈ Metric.ball (wx d) (R_in+2.5*W),η₂ z*(η z*w N z)=w N z:=λ z hz=>by rw[hη2_one z (Q6 hz),hη_one z (Q6 (Qs (by linarith) hz)),QW,QW]
     have hZ:∀ (v:xH d->O) (gv:xH d->O),z0 v->Continuous gv->Integrable (λ z=>(∑ i:Fin d,∑ k:Fin d,L.a i k (z+t)*fderiv O v z (xe i)*fderiv O φ z (xe k))+L.c (z+t)*v z*φ z) ∧
      Integrable (λ z=>gv z*φ z):=λ v gv hv hgv =>
      ⟨(Qx _ λ i _=>Qx _ λ k _ => qV (((L.ha_cd i k).continuous.comp (by fun_prop)).mul (xM i hv).continuous) (xM k hφ_cd).continuous (qm k hφ_cs)).add (qV ((L.hc_cd.continuous.comp (by fun_prop)).mul hv.continuous) hφ_cd.continuous hφ_cs),qV hgv hφ_cd.continuous hφ_cs⟩
     have hq:wE (U2.shift L t (λ z hz=>h3 z (Qs hh hz))) (g M) (uM M) φ =
      wE (U2.shift L t h3) (g N) (w N) φ +(∫ z,((∑ i:Fin d,∑ k:Fin d,L.a i k (z+t)*fderiv O (λ x=>uM M x - η₂ x*(η x*w N x)) z (xe i)*fderiv O φ z (xe k)) +
       L.c (z+t)*(uM M z - η₂ z*(η z*w N z))*φ z)) +
      (∫ z,(g N z-g M z)*φ z):=by
      have u6:=hZ (w N) (g N) (hw N).1 (hg N).1.continuous;have u3:=hZ (λ x=>uM M x - η₂ x*(η x*w N x)) (λ x=>g N x-g M x)
       ((h4 M).sub (hη2_cd.mul (hη_cd.mul (hw N).1))) ((hg N).1.continuous.sub (hg M).1.continuous)
      unfold wE;dsimp only[U2.shift];have hu:Integrable (λ z=>((∑ i:Fin d,∑ k:Fin d,L.a i k (z+t)*fderiv O (w N) z (xe i)*fderiv O φ z (xe k))+L.c (z+t)*w N z*φ z)-g N z*φ z):=u6.1.sub u6.2;rw[<-Qy (f:=λ z=>((∑ i:Fin d,∑ k:Fin d,L.a i k (z+t)*fderiv O (w N) z (xe i)*fderiv O φ z (xe k))+L.c (z+t)*w N z*φ z)-g N z*φ z) hu u3.1,<-Qy (f:=λ z=>(((∑ i:Fin d,∑ k:Fin d,L.a i k (z+t)*fderiv O (w N) z (xe i)*fderiv O φ z (xe k))+L.c (z+t)*w N z*φ z)-g N z*φ z)+((∑ i:Fin d,∑ k:Fin d,L.a i k (z+t)*fderiv O (λ x=>uM M x - η₂ x*(η x*w N x)) z (xe i)*fderiv O φ z (xe k))+L.c (z+t)*(uM M z - η₂ z*(η z*w N z))*φ z)) (hu.add u3.1) u3.2];refine Qb (Qd _ λ z=>?_)
      by_cases hz:z ∈ tsupport φ
      · have hE:∀ i:Fin d,fderiv O (λ x=>uM M x - η₂ x*(η x*w N x)) z (xe i) =
         fderiv O (uM M) z (xe i)-fderiv O (w N) z (xe i):=λ i=>by
         have hev:(λ x=>η₂ x*(η x*w N x)) =ᶠ[𝓝 z] w N:=by
          filter_upwards [Metric.isOpen_ball.mem_nhds (hφ_sub hz)] with x hx;exact hI x hx
         have h:=((xc (h4 M) z).sub
          ((hη2_cd.mul (hη_cd.mul (hw N).1)).differentiable (by simp) z).hasFDerivAt).fderiv
         change fderiv O (uM M-λ x=>η₂ x*(η x*w N x)) z (xe i)=_;rw[h,Ja,hev.fderiv_eq]
        simp_rw[hE,hI z (hφ_sub hz),Yz,sub_mul,XO];ring
      · simp[Q0 hz,wq hz]
     rw[hq];have ht1:=hweak N φ hφ_cd hφ_cs (hφ_sub.trans (Qs (by linarith)));have hF:=xd (hA M) (xa (hη2_sub.trans h5):tsupport (λ x=>η₂ x*(η x*w N x)) ⊆ x9 d)
     have hS:xj (λ x=>uM M x - η₂ x*(η x*w N x))<=Z9 (2*Cη2_1*(tail M+Cη1*ε N^2)):=by
      unfold xj;rw[<- (k1 (wY 1 ((h4 M).sub (hη2_cd.mul (hη_cd.mul (hw N).1)))) hF).2];refine QQ ?_;rw[show (λ x=>uM M x - η₂ x*(η x*w N x))=λ x=>η₂ x*((x7 M uwη x).re - η x*w N x) by funext x;dsimp[uM];ring];have ⟨u4,hbd1⟩:=htr_sub_ηw 1 Xz M N;exact (hCη2_1 _ ((qy M uwη).continuous.sub (hη_cd.continuous.mul (hw N).1.continuous)) u4).2.trans ((Q3 hbd1 hCη2_1_nn).trans_eq (by ring))
     have ht2:=(hCB t ht ((h4 M).sub (hη2_cd.mul (hη_cd.mul (hw N).1))) ((hy M).sub (x6 hη2_cs)) hφ_cd hφ_cs hφ_sub).trans
      (j7 (j6 hS hO) (yi _))
     have ht3 : |∫ z,(g N z-g M z)*φ z| <= (ε N+ε M)*xj φ:=by
      have hJ:=xd (hg N).2.2 (hg M).2.2;have hcs:=qF ((hg N).1.continuous.sub (hg M).1.continuous) hφ_cd.continuous hφ_cs
       ((((hg N).1.continuous.sub (hg M).1.continuous).pow 2).integrable_of_hasCompactSupport (xE ((hg N).2.1.sub (hg M).2.1) _ λ z h0=>by simp[h0]))
      have hg0:∫ z,(g N z-g M z)^2<=(ε N+ε M)^2:=by
       rw[<-qO (g:=λ z=>g N z-g M z) ((hg N).1.continuous.sub (hg M).1.continuous) hJ];exact (wV (X6 _) (qB (s+1) ((hg N).1.sub (hg M).1) ((hg N).2.1.sub (hg M).2.1) hJ)).2.trans (hg_c N M)
      exact hcs.trans (KJ ((QQ hg0).trans_eq (Real.sqrt_sq (K2 (hε_nn N) (hε_nn M)))) (QQ (W6 (yr λ _ _=>Qi λ _=>Q4 _))) (yi _) (K2 (hε_nn N) (hε_nn M)))
     have u5:=(ZY
      (wE (U2.shift L t h3) (g N) (w N) φ +∫ z,((∑ i:Fin d,∑ k:Fin d,L.a i k (z+t)*fderiv O (λ x=>uM M x - η₂ x*(η x*w N x)) z (xe i)*fderiv O φ z (xe k)) +
        L.c (z+t)*(uM M z - η₂ z*(η z*w N z))*φ z))
      (∫ z,(g N z-g M z)*φ z)).trans (KM (ZY (wE (U2.shift L t h3) (g N) (w N) φ) _) Xz)
     linarith only [u5,ht1,ht2,ht3]
   have hf:0 ≤ (2*Cℓ+2*(∑ ℓ:Fin d,Cdχ ℓ)*Cηt)*(B^2+G^2):=Q5 (K2 (Q5 (by norm_num) hCℓ_nn) (Q5 (Q5 (by norm_num) hR) hCηt_nn)) (K2 (Q4 B) (Q4 G));let Mr:O:=Z9 ((2*Cℓ+2*(∑ ℓ:Fin d,Cdχ ℓ)*Cηt)*(B^2+G^2));have ho:Mr^2=(2*Cℓ+2*(∑ ℓ:Fin d,Cdχ ℓ)*Cηt)*(B^2+G^2):=Qj hf
   refine (qJ (s+2) (M:=Mr) hδ (yi _) hD.1 ?_).imp id λ h=>h.trans (by
    rw[ho];change xI (s+2) uw+(d:O)*((2*Cℓ+2*(∑ ℓ:Fin d,Cdχ ℓ)*Cηt)*(B^2+G^2)) ≤ (Cχ_s2*Cηt+(d:O)*(2*Cℓ+2*(∑ ℓ:Fin d,Cdχ ℓ)*Cηt))*(B^2+G^2)
    linarith only [hD.2])
   intro ℓ r hr;exact wi hp hδ hδ1 hδ2 hpos hρ hRU hhalf L hχ_cd hχ_cs hχ_sub hsubχ
    hζ_cd hζ_cs hζ_one hζ_sub h5 ha hc hζ_cube hχ_cube
    hCζ_sp1_nn hCζ_sp1 hCχ0_nn hCχ0 hCa_nn hCa hCc_nn hCc hCdχ_nn hCdχ hCχ
    rfl rfl rfl hn hCηt_nn hP t ht h3 hh hW
    hε_nn hε_lim hεu_nn hεu_lim hεr_nn hεr_lim hg hg_bd hg_c
    h4 hy hK hA hi u1 hb hH ho ℓ r hr
end
end TorusBridge
namespace ManifoldElliptic
noncomputable section
def wM {d e:ℕ}{M:Type} [Zt M][ChartedSpace (Q2 d) M] (embed:M->Ambient e) (u:M->O) (x:M):O:=u x-laplaceBeltrami (embed ∘ (chartAt (Q2 d) x).symm) (u ∘ (chartAt (Q2 d) x).symm) ((chartAt (Q2 d) x) x)
def wZ {d e:ℕ}{M:Type} [Zt M][ChartedSpace (Q2 d) M] (embed:M->Ambient e) (u v:M->O) (x:M):O:=
 let φ:=chartAt (Q2 d) x
 ∑ i:Fin d,∑ j:Fin d,((metricMatrix (embed ∘ φ.symm) (φ x))⁻¹) i j *
   fderiv O (u ∘ φ.symm) (φ x) (coordinateVector i) * fderiv O (v ∘ φ.symm) (φ x) (coordinateVector j)
lemma kM {d:ℕ}{M:Type} [Zt M][ChartedSpace (Q2 d) M][IsManifold (𝓘(O,Q2 d)) Z8 M] (x:M):chartAt (Q2 d) x ∈ Z6 d M:=Yp (chart_mem_atlas _ x)
lemma k4 {d e:ℕ}{M:Type} [Zt M][T2Space M][Zs M][Zk M][ChartedSpace (Q2 d) M][IsManifold (𝓘(O,Q2 d)) Z8 M] {embed:M->Ambient e}(h4:Z7 d embed) {u:M->O}(hu:Z5 d M u):Z5 d M (wM (d:=d) embed u):=by
 intro x₀;let Q:=chartAt (Q2 d) x₀;have hφ_mem:Q ∈ Z6 d M:=kM x₀;have h0:Kf O Z8
  (laplaceBeltrami (embed ∘ Q.symm) (u ∘ Q.symm)) (Q x₀):=
  laplaceBeltrami_contDiffAt (Q9 hφ_mem h4.contMDiff (Q.map_source (Qv _ x₀))) (Qc h4 hφ_mem (Q.map_source (Qv _ x₀))) (Q9 hφ_mem hu (Q.map_source (Qv _ x₀)))
 have h3:Yu (𝓘(O,Q2 d)) (𝓘(O,O)) Z8
  (λ x=>laplaceBeltrami (embed ∘ Q.symm) (u ∘ Q.symm) (Q x)) x₀:=by
  have h1:Yu (𝓘(O,Q2 d)) (𝓘(O,O)) Z8
   (laplaceBeltrami (embed ∘ Q.symm) (u ∘ Q.symm)) (Q x₀):=h0.contMDiffAt
  have h2:Yu (𝓘(O,Q2 d)) (𝓘(O,Q2 d)) Z8 Q x₀:=(contMDiffOn_chart (I:=𝓘(O,Q2 d)) (H:=Q2 d) (x:=x₀)).contMDiffAt (Q.open_source.mem_nhds (Qv _ x₀));exact h1.comp x₀ h2
 have hev:(λ x=>laplaceBeltrami (embed ∘ (chartAt (Q2 d) x).symm)
  (u ∘ (chartAt (Q2 d) x).symm) ((chartAt (Q2 d) x) x)) =ᶠ[𝓝 x₀]
  λ x=>laplaceBeltrami (embed ∘ Q.symm) (u ∘ Q.symm) (Q x):=by
  filter_upwards [Q.open_source.mem_nhds (Qv _ x₀)] with x hx
  exact Yk h4 (kM x) hφ_mem hu (Qv _ x) hx
 exact (hu x₀).sub (h3.congr_of_eventuallyEq hev)
lemma qj {d e:ℕ}{M:Type} [Zt M][T2Space M][Zs M][Zk M][ChartedSpace (Q2 d) M][IsManifold (𝓘(O,Q2 d)) Z8 M] {embed:M->Ambient e}(h0:Z7 d embed) (k:ℕ) {u:M->O}(hu:Z5 d M u):Z5 d M ((wM (d:=d) embed)^[k] u):=by
 induction k generalizing u with
 | zero=>exact hu
 | succ k ih=>exact ih (k4 h0 hu)
lemma qo {d e:ℕ}{F:Q2 d->Ambient e}{u v:Q2 d->O}{z:Q2 d}(a b:O) (hF:Kf O Z8 F z) (h6:Y8 (fderiv O F z)) (hu:Kf O Z8 u z) (hv:Kf O Z8 v z):laplaceBeltrami F (λ w=>a*u w+b*v w) z=a*laplaceBeltrami F u z+b*laplaceBeltrami F v z:=by
 have hfd:∀ᶠ w in 𝓝 z,fderiv O (λ x=>a*u x+b*v x) w=a • fderiv O u w+b • fderiv O v w:=by
  have hue:=(hu.of_le (by simp:(1:WithTop ℕ∞)<=(Z8:WithTop ℕ∞))).eventually (by simp);have hve:=(hv.of_le (by simp:(1:WithTop ℕ∞)<=(Z8:WithTop ℕ∞))).eventually (by simp)
  filter_upwards [hue,hve] with w huw hvw
  exact (((huw.differentiableAt (by simp)).hasFDerivAt.const_mul a).fun_add ((hvw.differentiableAt (by simp)).hasFDerivAt.const_mul b)).fderiv
 have h4:Kf O Z8 (volumeDensity F) z:=Qu hF h6;have h3:∀ i j,Kf O Z8 (λ w=>((metricMatrix F w)⁻¹) i j) z:=λ i j=>KG hF h6 i j;let flux (i:Fin d) (g:Q2 d->O) (w:Q2 d):O:=volumeDensity F w*∑ j:Fin d,((metricMatrix F w)⁻¹) i j*fderiv O g w (coordinateVector j)
 have h0:∀ i g,Kf O Z8 g z->Kf O Z8 (flux i g) z:=λ i g hg =>
  h4.mul (ContDiffAt.sum λ j _ => (h3 i j).mul ((hg.fderiv_right (m:=Z8) (by simp)).clm_apply QB))
 unfold laplaceBeltrami;rw[YM a,YM b,<-Wx];congr 1;rw[Ql,Ql,<-Qz];refine yp rfl λ i _=>?_
 have hev:flux i (λ x=>a*u x+b*v x) =ᶠ[𝓝 z] λ w=>a*flux i u w+b*flux i v w:=by
  filter_upwards [hfd] with w hw
  dsimp[flux];rw[hw];simp only[Wy,Wb,smul_eq_mul,Wx,Qz];have h1:∑ j:Fin d,((metricMatrix F w)⁻¹) i j*(a*fderiv O u w (coordinateVector j)) =
   a*∑ j:Fin d,((metricMatrix F w)⁻¹) i j*fderiv O u w (coordinateVector j):=by
   rw[Ql];exact Qf rfl λ _ _=>by ring
  have h2:∑ j:Fin d,((metricMatrix F w)⁻¹) i j*(b*fderiv O v w (coordinateVector j)) =
   b*∑ j:Fin d,((metricMatrix F w)⁻¹) i j*fderiv O v w (coordinateVector j):=by
   rw[Ql];exact Qf rfl λ _ _=>by ring
  rw[h1,h2];ring
 change fderiv O (flux i (λ x=>a*u x+b*v x)) z (coordinateVector i) =
  a*fderiv O (flux i u) z (coordinateVector i)+b*fderiv O (flux i v) z (coordinateVector i)
 have h5:=(((h0 i u hu).differentiableAt (by simp)).hasFDerivAt.const_mul a).fun_add
  (((h0 i v hv).differentiableAt (by simp)).hasFDerivAt.const_mul b)
 rw[hev.fderiv_eq,h5.fderiv];simp[smul_eq_mul]
section
variable {d e:ℕ}{M:Type}
 [Zt M][ChartedSpace (Q2 d) M][IsManifold (𝓘(O,Q2 d)) Z8 M]
 {embed:M->Ambient e}(hemb:Z7 d embed)
include hemb
lemma kh (a b:O) {u v:M->O}(hu:Z5 d M u) (hv:Z5 d M v):wM (d:=d) embed (λ x=>a*u x+b*v x) =
  λ x=>a*wM (d:=d) embed u x+b*wM (d:=d) embed v x:=by
 funext x;let Q:=chartAt (Q2 d) x;have hφ:Q ∈ Z6 d M:=kM x;have h0:Q x ∈ Q.target:=Q.map_source (Qv _ x);have hl:=qo a b
  (Q9 hφ hemb.contMDiff h0) (Qc hemb hφ h0) (Q9 hφ hu h0) (Q9 hφ hv h0)
 change (a*u x+b*v x)-laplaceBeltrami (embed ∘ Q.symm) (λ w=>a*(u ∘ Q.symm) w+b*(v ∘ Q.symm) w) (Q x)=_;rw[hl];dsimp[wM];ring
lemma w5 {u v:M->O}(hu:Z5 d M u) (hv:Z5 d M v):wM (d:=d) embed (u+v)=wM (d:=d) embed u+wM (d:=d) embed v:=by
 change wM (d:=d) embed (λ x=>u x+v x)=λ x=>wM (d:=d) embed u x+wM (d:=d) embed v x;simpa using kh hemb 1 1 hu hv
lemma kL (a:O) {u:M->O}(hu:Z5 d M u):wM (d:=d) embed (a • u)=a • wM (d:=d) embed u:=by
 have:=kh hemb a 0 hu (KA (c:=(0:O)))
 change wM (d:=d) embed (λ x=>a*u x)=λ x=>a*wM (d:=d) embed u x;simpa using this
end
section
variable {d e:ℕ}{M:Type}
 [Zt M][T2Space M][Zs M][Zk M]
 [ChartedSpace (Q2 d) M][IsManifold (𝓘(O,Q2 d)) Z8 M]
 [Zm M][Zb M]
 {embed:M->Ambient e}(hemb:Z7 d embed)
 {μ:Measure M} [IsFiniteMeasure μ] (hvol:Kc (d:=d) embed μ)
include hemb hvol
lemma kF {u v:M->O}(hu:Z5 d M u) (hv:Z5 d M v):∫ x,u x*wM (d:=d) embed v x ∂μ = (∫ x,u x*v x ∂μ)+∫ x,wZ (d:=d) embed u v x ∂μ:=by
 have h1:Integrable (λ x=>u x*v x) μ:=zg (hu.continuous.mul hv.continuous)
 have h2:Integrable (λ x=>u x*laplaceBeltrami (embed ∘ (chartAt (Q2 d) x).symm)
  (v ∘ (chartAt (Q2 d) x).symm) ((chartAt (Q2 d) x) x)) μ:=
  zg (hu.continuous.mul (global_laplaceBeltrami_continuous hemb hv))
 have h0:(λ x=>u x*wM (d:=d) embed v x) =
  λ x=>u x*v x-u x*laplaceBeltrami (embed ∘ (chartAt (Q2 d) x).symm) (v ∘ (chartAt (Q2 d) x).symm) ((chartAt (Q2 d) x) x):=by
  funext x;dsimp[wM];ring
 rw[h0,integral_sub h1 h2,greens_first_identity hemb hvol hu hv,sub_neg_eq_add];rfl
end
lemma kW {d e:ℕ}{M:Type} [Zt M][ChartedSpace (Q2 d) M] (embed:M->Ambient e) (u v:M->O) (x:M):wZ (d:=d) embed u v x=wZ (d:=d) embed v u x:=by
 dsimp[wZ];have h0:∀ i j:Fin d,((metricMatrix (embed ∘ (chartAt (Q2 d) x).symm) ((chartAt (Q2 d) x) x))⁻¹) i j =
  ((metricMatrix (embed ∘ (chartAt (Q2 d) x).symm) ((chartAt (Q2 d) x) x))⁻¹) j i:=by
  intro i j;have hM:(metricMatrix (embed ∘ (chartAt (Q2 d) x).symm) ((chartAt (Q2 d) x) x)).IsHermitian:=by ext a b;simp[metricMatrix,real_inner_comm]
  have hI:((metricMatrix (embed ∘ (chartAt (Q2 d) x).symm) ((chartAt (Q2 d) x) x))⁻¹).IsHermitian:=by rw[Matrix.IsHermitian,WU,hM.eq]
  simpa[Matrix.conjTranspose_apply] using (congrFun (congrFun hI.eq j) i)
 rw[Finset.sum_comm];refine yp rfl λ i _=>yp rfl λ j _=>?_;rw[h0 j i];ring
lemma qQ {d e:ℕ}{M:Type} [Zt M][ChartedSpace (Q2 d) M][IsManifold (𝓘(O,Q2 d)) Z8 M] {embed:M->Ambient e}(h4:Z7 d embed) (u:M->O) (x:M):0<=wZ (d:=d) embed u u x:=by
 let Q:=chartAt (Q2 d) x;have hG:(metricMatrix (embed ∘ Q.symm) (Q x)).PosDef:=ZR (Qc h4 (kM x) (Q.map_source (Qv _ x)))
 have h2:(metricMatrix (embed ∘ Q.symm) (Q x))⁻¹.PosDef:=by
  have h3:(metricMatrix (embed ∘ Q.symm) (Q x)).det ≠ 0:=KX hG.det_pos;have h1:IsUnit (metricMatrix (embed ∘ Q.symm) (Q x)).det:=isUnit_iff_ne_zero.mpr h3;rw[Matrix.posDef_iff_dotProduct_mulVec];refine ⟨by rw[Matrix.IsHermitian,WU,hG.isHermitian.eq],λ v hv=>?_⟩;let w:=(metricMatrix (embed ∘ Q.symm) (Q x))⁻¹.mulVec v;have h5:(metricMatrix (embed ∘ Q.symm) (Q x)).mulVec w=v:=by dsimp[w];rw[ZM,Zn _ h1,J8]
  have hw:w ≠ 0:=λ h0=>hv (by rw[<-h5,h0,Matrix.mulVec_zero]);have hp:=(Matrix.posDef_iff_dotProduct_mulVec.mp hG).2 hw;simp only[Yb] at hp ⊢
  rwa[dotProduct_comm,h5] at hp
 let ξ:Fin d->O:=λ i=>fderiv O (u ∘ Q.symm) (Q x) (coordinateVector i)
 have heq:wZ (d:=d) embed u u x=ξ ⬝ᵥ (metricMatrix (embed ∘ Q.symm) (Q x))⁻¹.mulVec ξ:=by
  simp only[wZ,ξ,dotProduct,Matrix.mulVec,Ql];exact Qf rfl λ i _=>Qf rfl λ j _=>by ring
 rw[heq]
 by_cases hξ:ξ=0
 · simp[hξ]
 · exact le_of_lt (by simpa[Yb] using (Matrix.posDef_iff_dotProduct_mulVec.mp h2).2 hξ)
section
variable {d e:ℕ}{M:Type}
 [Zt M][T2Space M][Zs M][Zk M]
 [ChartedSpace (Q2 d) M][IsManifold (𝓘(O,Q2 d)) Z8 M]
 [Zm M][Zb M]
 {embed:M->Ambient e}(hemb:Z7 d embed)
 {μ:Measure M} [IsFiniteMeasure μ] (hvol:Kc (d:=d) embed μ)
include hemb hvol
lemma kP {u v:M->O}(hu:Z5 d M u) (hv:Z5 d M v):∫ x,u x*wM (d:=d) embed v x ∂μ=∫ x,wM (d:=d) embed u x*v x ∂μ:=by
 rw[kF hemb hvol hu hv];have h0:∫ x,wM (d:=d) embed u x*v x ∂μ=∫ x,v x*wM (d:=d) embed u x ∂μ:=Qb (Qd _ λ x=>Kr _ _);rw[h0,kF hemb hvol hv hu];congr 1
 · exact Qb (Qd _ λ x=>Kr _ _)
 · exact Qb (Qd _ λ x=>kW embed u v x)
lemma kc {u:M->O}(hu:Z5 d M u):∫ x,(u x)^2 ∂μ <= ∫ x,u x*wM (d:=d) embed u x ∂μ:=by
 rw[kF hemb hvol hu hu];have hsq:∫ x,(u x)^2 ∂μ=∫ x,u x*u x ∂μ:=Qb (Qd _ λ x=>sq (u x));have hnn:0 <= ∫ x,wZ (d:=d) embed u u x ∂μ:=Qi λ x=>qQ hemb u x;linarith
end
lemma qP {d e:ℕ}{M:Type} [Zt M][T2Space M][Zs M][Zk M][ChartedSpace (Q2 d) M][IsManifold (𝓘(O,Q2 d)) Z8 M][Zm M][Zb M] {embed:M->Ambient e}(hg:Z7 d embed):∃ (μ:Measure M),IsFiniteMeasure μ ∧ Kc (d:=d) embed μ:=by
 classical
 obtain ⟨Y,hρ_sub⟩:=SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source (I:=𝓘(O,Q2 d)) (M:=M);have hp:{o:M|(Function.support (Y o) ∩ Set.univ).Nonempty}.Finite:=Y.locallyFinite.finite_nonempty_inter_compact isCompact_univ;let S:Finset M:=hp.toFinset
 have hρ_zero_off:∀ o ∉ S,∀ x:M,Y o x=0:=λ o hα x=>by
  by_contra hne
  exact hα (hp.mem_toFinset.mpr ⟨x,hne,Ye x⟩)
 have hρ_sum:∀ x:M,∑ o ∈ S,Y o x=1:=λ x=>by
  have h1:=Y.sum_eq_one (Ye x);rw[finsum_eq_sum_of_support_subset _ (λ o hα=>by by_contra hn;exact hα (hρ_zero_off o hn x))] at h1
  exact h1
 let h3:M->Q2 d->O:=λ o z =>
  if z ∈ (chartAt (Q2 d) o).target then
   Y o ((chartAt (Q2 d) o).symm z) * volumeDensity (embed ∘ (chartAt (Q2 d) o).symm) z
  else 0
 have he:∀ o z,0 ≤ h3 o z:=λ o z=>by
  dsimp[h3];split_ifs with hz
  · exact Q5 (Y.nonneg o _) (yi _)
  · exact Xz
 have hd:∀ o,Q1 (h3 o):=λ o=>by
  let Qα:=chartAt (Q2 d) o;have hv:IsCompact (tsupport (Y o)):=IsClosed.isCompact (zd _);have hK:IsCompact (Qα '' tsupport (Y o)):=hv.image_of_continuousOn (Qα.continuousOn.mono (hρ_sub o));refine Z2 hK λ z hz=>?_;rw[Function.mem_support] at hz;dsimp[h3] at hz;split_ifs at hz with h7
  · have hρne:Y o (Qα.symm z) ≠ 0:=λ h0=>hz (by simp[Qα,h0])
    exact ⟨Qα.symm z,QH _ hρne,Qα.right_inv h7⟩
  · exact (hz rfl).elim
 have h5:∀ o,Continuous (h3 o):=λ o=>by
  let Qα:=chartAt (Q2 d) o;rw[Ki];intro z
  by_cases h7:z ∈ Qα.target
  · have hρ_cd:Kf O Z8 (Y o ∘ Qα.symm) z:=
     Q9 (kM o) (Y o).contMDiff h7
    have hr:Kf O Z8 (volumeDensity (embed ∘ Qα.symm)) z:=Qu (Q9 (kM o) hg.contMDiff h7) (Qc hg (kM o) h7)
    have hA:h3 o =ᶠ[𝓝 z] λ w=>(Y o ∘ Qα.symm) w*volumeDensity (embed ∘ Qα.symm) w:=by
     filter_upwards [Qα.open_target.mem_nhds h7] with w hw
     simp[h3,Qα,hw]
    exact ((hρ_cd.mul hr).continuousAt).congr hA.symm
  · have hK:IsCompact (Qα '' tsupport (Y o)):=
     (zd _).isCompact.image_of_continuousOn (Qα.continuousOn.mono (hρ_sub o))
    have hn:z ∉ Qα '' tsupport (Y o):=by rintro ⟨x,hx,rfl⟩;exact h7 (Qα.map_source (hρ_sub o hx))
    have hA:h3 o =ᶠ[𝓝 z] 0:=by
     filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hn] with w hw
     dsimp[h3];split_ifs with hj
     · have h0:Y o (Qα.symm w)=0:=by
        by_contra hne
        exact hw ⟨Qα.symm w,QH _ hne,Qα.right_inv hj⟩
       show Y o (Qα.symm w)*volumeDensity (embed ∘ Qα.symm) w=0
       rw[h0,Kn]
     · rfl
    exact continuousAt_const.congr hA.symm
 let μo:M->Measure M:=λ o =>
  let Qα:=chartAt (Q2 d) o;let ν:=volume.withDensity (λ z=>ENNReal.ofReal (h3 o z))
  Measure.map Qα.symm (ν.restrict Qα.target)
 let μ:Measure M:=∑ o ∈ S,μo o;have hlint_α:∀ (o:M) (f:M->ENNReal),Measurable f →∫⁻ x,f x ∂(μo o) =
   ∫⁻ z in (chartAt (Q2 d) o).target,f ((chartAt (Q2 d) o).symm z)*ENNReal.ofReal (h3 o z):=by
  intro o f hf;let Qα:=chartAt (Q2 d) o;let ν:=volume.withDensity (λ z=>ENNReal.ofReal (h3 o z));have hk:Measurable (λ z=>ENNReal.ofReal (h3 o z)):=(h5 o).measurable.ennreal_ofReal
  have hl:Zx Qα.symm (ν.restrict Qα.target):=
   (Qα.continuousOn_symm.aemeasurable Qα.open_target.measurableSet).mono_ac (Measure.restrict_mono ZU Xz |>.absolutelyContinuous.trans (Measure.AbsolutelyContinuous.mk λ s hs h0=>by
      rw[Measure.restrict_apply hs] at h0 ⊢
      exact withDensity_absolutelyContinuous _ _ (by exact h0)))
  have hG:∫⁻ x,f x ∂(μo o)=∫⁻ z,f (Qα.symm z) ∂(ν.restrict Qα.target):=lintegral_map' hf.aemeasurable hl;rw[hG,restrict_withDensity Qα.open_target.measurableSet,lintegral_withDensity_eq_lintegral_mul₀ hk.aemeasurable]
  · exact WH λ z=>Kr _ _
  · exact hf.comp_aemeasurable (Qα.continuousOn_symm.aemeasurable Qα.open_target.measurableSet)
 have hfin_α:∀ o,μo o univ < ⊤:=λ o=>by
  have h:=hlint_α o (λ _=>1) measurable_const;simp only[lintegral_one,QW] at h;rw[h];have hD:Integrable (h3 o) volume:=(h5 o).integrable_of_hasCompactSupport (hd o)
  exact Wd (setLIntegral_le_lintegral _ _) (by
   have hfi:∫⁻ z,‖h3 o z‖ₑ < ⊤:=hD.hasFiniteIntegral
   simpa only [<-WL,Qn (he o _)] using hfi)
 refine ⟨μ,?_,?_⟩
 · refine ⟨?_⟩
   change (∑ o ∈ S,μo o) univ < ⊤;rw[YV];exact ENNReal.sum_lt_top.mpr λ o _=>hfin_α o
 · intro x₀
   let Q:=chartAt (Q2 d) x₀;have hφ_mem:Q ∈ Z6 d M:=kM x₀;have hφ_aem:Zx Q (μ.restrict Q.source):=Q.continuousOn.aemeasurable Q.open_source.measurableSet;ext B hB;rw[Ya hφ_aem hB,WM Q.open_source.measurableSet,Measure.restrict_apply hB,withDensity_apply _ (hB.inter Q.open_target.measurableSet)]
   have h4:QZ (Q ⁻¹' B ∩ Q.source):=by
    have h6:Q ⁻¹' B ∩ Q.source=Yt '' ((Q.source.restrict Q) ⁻¹' B):=by
     ext x;constructor
     · rintro ⟨hxB,hxS⟩;exact ⟨⟨x,hxS⟩,hxB,rfl⟩
     · rintro ⟨⟨x,hxS⟩,hxB,rfl⟩;exact ⟨hxB,hxS⟩
    have h9:Continuous (Q.source.restrict Q):=continuousOn_iff_continuous_restrict.mp Q.continuousOn;rw[h6];exact (Ym Q.open_source.measurableSet).measurableSet_image.mpr (h9.measurable hB)
   have hF:μ (Q ⁻¹' B ∩ Q.source) =
    ∑ o ∈ S,∫⁻ z in (chartAt (Q2 d) o).target,((Q ⁻¹' B ∩ Q.source).indicator (λ _=>(1:ENNReal))) ((chartAt (Q2 d) o).symm z) *
      ENNReal.ofReal (h3 o z):=by
    rw[show μ=∑ o ∈ S,μo o from rfl,YV];refine yp rfl λ o _=>?_;have h1:μo o (Q ⁻¹' B ∩ Q.source) =
     ∫⁻ x,(Q ⁻¹' B ∩ Q.source).indicator (λ _=>(1:ENNReal)) x ∂(μo o):=
     (lintegral_indicator_one h4).symm
    rw[h1,hlint_α o _ (measurable_const.indicator h4)]
   have hq:∀ o ∈ S,∫⁻ z in (chartAt (Q2 d) o).target,
     ((Q ⁻¹' B ∩ Q.source).indicator (λ _=>(1:ENNReal))) ((chartAt (Q2 d) o).symm z) * ENNReal.ofReal (h3 o z) =
    ∫⁻ w in B ∩ Q.target,ENNReal.ofReal (Y o (Q.symm w)*volumeDensity (embed ∘ Q.symm) w):=by
    intro o _;let Qα:=chartAt (Q2 d) o;have hφα_mem:Qα ∈ Z6 d M:=kM o;let τ:OpenPartialHomeomorph (Q2 d) (Q2 d):=Q.symm.trans Qα;have hτ_src:τ.source=Q.target ∩ Q.symm ⁻¹' Qα.source:=rfl;have hτ_tgt:τ.target=Qα.target ∩ Qα.symm ⁻¹' Q.source:=rfl;let W:Set (Q2 d):=B ∩ τ.source;have h8:QZ W:=hB.inter τ.open_source.measurableSet
    have hC:τ '' W=Qα.target ∩ (Qα.symm ⁻¹' (Q ⁻¹' B ∩ Q.source)):=by
     ext z;constructor
     · rintro ⟨w,⟨hwB,hj⟩,rfl⟩
       have h7:τ w ∈ τ.target:=τ.map_source hj;refine ⟨h7.1,?_,h7.2⟩;change Q (Qα.symm (Qα (Q.symm w))) ∈ B;have h1:Qα.symm (Qα (Q.symm w))=Q.symm w:=Qα.left_inv hj.2;rw[h1,Q.right_inv hj.1];exact hwB
     · rintro ⟨h7,hzB,hzs⟩
       refine ⟨Q (Qα.symm z),⟨hzB,Q.map_source hzs,by simpa[Q.left_inv hzs] using Qα.map_target h7⟩,?_⟩;change Qα (Q.symm (Q (Qα.symm z)))=z;rw[Q.left_inv hzs,Qα.right_inv h7]
    have ha:QZ (Qα.target ∩ (Qα.symm ⁻¹' (Q ⁻¹' B ∩ Q.source))):=by
     have h6:Qα.target ∩ (Qα.symm ⁻¹' (Q ⁻¹' B ∩ Q.source)) =
      Yt '' ((Qα.target.restrict Qα.symm) ⁻¹' (Q ⁻¹' B ∩ Q.source)):=by
      ext z;constructor
      · rintro ⟨h7,hm⟩;exact ⟨⟨z,h7⟩,hm,rfl⟩
      · rintro ⟨⟨z,h7⟩,hm,rfl⟩;exact ⟨h7,hm⟩
     rw[h6];exact (Ym Qα.open_target.measurableSet).measurableSet_image.mpr ((continuousOn_iff_continuous_restrict.mp Qα.continuousOn_symm).measurable h4)
    have hb :
     ∫⁻ z in Qα.target,((Q ⁻¹' B ∩ Q.source).indicator (λ _=>(1:ENNReal))) (Qα.symm z) *
       ENNReal.ofReal (h3 o z) =
     ∫⁻ z in τ '' W,ENNReal.ofReal (h3 o z):=by
     rw[hC,<-Xd Qα.open_target.measurableSet,<-Xd ha];refine WH λ z=>?_
     by_cases h7:z ∈ Qα.target
     · by_cases hm:Qα.symm z ∈ Q ⁻¹' B ∩ Q.source
       · have hH:z ∈ Qα.target ∩ Qα.symm ⁻¹' (Q ⁻¹' B ∩ Q.source):=⟨h7,hm⟩
         rw[Set.indicator_of_mem h7,Set.indicator_of_mem hm,QW,Set.indicator_of_mem hH]
       · have hh:z ∉ Qα.target ∩ Qα.symm ⁻¹' (Q ⁻¹' B ∩ Q.source):=λ h=>hm h.2
         rw[Set.indicator_of_mem h7,Set.indicator_of_notMem hm,Kn,Set.indicator_of_notMem hh]
     · have hh:z ∉ Qα.target ∩ Qα.symm ⁻¹' (Q ⁻¹' B ∩ Q.source):=λ h=>h7 h.1
       rw[Set.indicator_of_notMem h7,Set.indicator_of_notMem hh]
    rw[hb];have hy:=lintegral_image_eq_lintegral_abs_det_fderiv_mul volume h8
     (λ w hw=>((QS hφ_mem hφα_mem hw.2).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt) (τ.injOn.mono λ _ hw=>hw.2) (λ z=>ENNReal.ofReal (h3 o z))
    rw[hy];have hc :
     ∫⁻ w in W,ENNReal.ofReal |(fderiv O τ w).det| *ENNReal.ofReal (h3 o (τ w)) =
     ∫⁻ w in W,ENNReal.ofReal (Y o (Q.symm w)*volumeDensity (embed ∘ Q.symm) w):=by
     refine YZ h8 λ w hw=>?_;have hj:w ∈ τ.source:=hw.2;have hτw_t:τ w ∈ Qα.target:=(τ.map_source hj).1
     have hi:Qα.symm (τ w)=Q.symm w:=by
      change Qα.symm (Qα (Q.symm w))=Q.symm w;exact Qα.left_inv hj.2
     have hvd:=Yv
      (F₁:=embed ∘ Q.symm) (F₂:=embed ∘ Qα.symm) (τ:=τ) (z:=w) ((Q9 hφα_mem hg.contMDiff hτw_t).differentiableAt (by simp)) ((QS hφ_mem hφα_mem hj).differentiableAt (by simp)) (by
       filter_upwards [τ.open_source.mem_nhds hj] with u hu
       change embed (Q.symm u)=embed (Qα.symm (Qα (Q.symm u)));have hE:Qα.symm (Qα (Q.symm u))=Q.symm u:=Qα.left_inv hu.2
       rw[hE])
     rw[<-Y9 (QI _)];congr 1;dsimp[h3];rw[if_pos hτw_t];change |(fderiv O τ w).det| *(Y o (Qα.symm (τ w))*volumeDensity (embed ∘ Qα.symm) (τ w)) =
      Y o (Q.symm w)*volumeDensity (embed ∘ Q.symm) w
     rw[hi,hvd];ring
    rw[hc];rw[<-Xd h8,<-Xd (hB.inter Q.open_target.measurableSet)];refine WH λ w=>?_
    by_cases hw:w ∈ B ∩ Q.target
    · by_cases ht:w ∈ W
      · rw[Set.indicator_of_mem ht,Set.indicator_of_mem hw]
      · rw[Set.indicator_of_notMem ht,Set.indicator_of_mem hw]
        have hw_not_φo:Q.symm w ∉ Qα.source:=λ h=>ht ⟨hw.1,hw.2,h⟩
        have hρ0:Y o (Q.symm w)=0:=by
         by_contra hne
         exact hw_not_φo (hρ_sub o (QH _ hne))
        simp[hρ0]
    · have ht:w ∉ W:=λ h=>hw ⟨h.1,h.2.1⟩
      rw[Set.indicator_of_notMem ht,Set.indicator_of_notMem hw]
   rw[hF,Qf rfl hq]
   rw[<-lintegral_finsetSum' _ λ o _ =>
    (by
     have ho:Wk (λ w=>Y o (Q.symm w)*volumeDensity (embed ∘ Q.symm) w) Q.target:=by
      intro w hw;have h1:=Q9 hφ_mem (Y o).contMDiff hw;have h2:=Qu
       (Q9 hφ_mem hg.contMDiff hw) (Qc hg hφ_mem hw)
      exact (h1.mul h2).continuousAt.continuousWithinAt
     exact ((ho.mono inter_subset_right).aemeasurable (hB.inter Q.open_target.measurableSet)).ennreal_ofReal)]
   refine YZ (hB.inter Q.open_target.measurableSet) λ w hw=>?_;change ∑ b ∈ S,ENNReal.ofReal (Y b (Q.symm w)*volumeDensity (embed ∘ Q.symm) w) =
    ENNReal.ofReal (volumeDensity (embed ∘ Q.symm) w)
   rw[<-ENNReal.ofReal_sum_of_nonneg (f:=λ b=>Y b (Q.symm w)*volumeDensity (embed ∘ Q.symm) w) (λ o _=>Q5 (Y.nonneg o _) (Qm _)),<-Qr,hρ_sum (Q.symm w),QW]
end
noncomputable section
def wL (d:ℕ):Q2 d:=λ _=>(1/2:O)
lemma qe (d:ℕ):Metric.ball (wL d) (1/2:O)={z:Q2 d | ∀ k:Fin d,0 < z k ∧ z k < 1}:=by
 ext z;simp only[Wn,We (by norm_num:(0:O) < 1/2),Real.dist_eq,wL,Set.mem_setOf_eq];refine forall_congr' λ k=>?_;rw[Xp];constructor <;> intro ⟨h1,h2⟩ <;> constructor <;> linarith
lemma qW {d:ℕ}{M:Type} [Zt M][ChartedSpace (Q2 d) M][IsManifold (𝓘(O,Q2 d)) Z8 M] (x:M):∃ ψ:OpenPartialHomeomorph M (Q2 d),ψ ∈ Z6 d M ∧ x ∈ ψ.source ∧ ψ x=wL d ∧ ψ.target=Metric.ball (wL d) (1/2:O):=by
 let Q:=chartAt (Q2 d) x;have hφ_mem:Q ∈ Z6 d M:=kM x;have hc:IsOpen Q.target:=Q.open_target;have hd:Q x ∈ Q.target:=Q.map_source (Qv _ x);obtain ⟨r,h0,h7⟩:=Metric.isOpen_iff.mp hc (Q x) hd
 let A:Q2 d ≃ₜ Q2 d:=
  {
   toFun:=λ z=>(1/(2*r)) • (z - Q x)+wL d
   invFun:=λ w=>(2*r) • (w-wL d)+Q x
   left_inv:=λ z=>by ext k;simp[smul_eq_mul];field_simp [KX h0];ring
   right_inv:=λ w=>by ext k;simp[smul_eq_mul];field_simp [KX h0];ring
   continuous_toFun:=by fun_prop
   continuous_invFun:=by fun_prop }
 have h9:z0 (A:Q2 d->Q2 d):=by
  change ContDiff O Z8 (λ z:Q2 d=>(1/(2*r)) • (z - Q x)+wL d);exact ((contDiff_id.sub Qo).const_smul _).add Qo
 have h4:z0 (A.symm:Q2 d->Q2 d):=by
  change ContDiff O Z8 (λ w:Q2 d=>(2*r) • (w-wL d)+Q x);exact ((contDiff_id.sub Qo).const_smul _).add Qo
 have h8:A '' Metric.ball (Q x) r=Metric.ball (wL d) (1/2:O):=by
  ext w;constructor
  · rintro ⟨z,hz,rfl⟩
    rw[Wn] at hz ⊢;rw[We (by norm_num:(0:O) < 1/2)];intro k;have hzk : |z k - Q x k| < r:=by simpa[Real.dist_eq] using (We h0).mp hz k
    change |((1/(2*r))*(z k - Q x k)+1/2)-1/2| < 1/2;rw[Ka,Kj,KN (by positivity:0 < 1/(2*r))]
    calc (1/(2*r))*|z k - Q x k| < (1/(2*r))*r:=
          KI hzk (by positivity)
      _=1/2:=by field_simp [KX h0]
  · intro hw
    refine ⟨A.symm w,?_,A.apply_symm_apply w⟩;rw[Wn] at hw ⊢;rw[We h0];intro k;have hwk : |w k-1/2| < 1/2:=by simpa[Real.dist_eq,wL] using (We (by norm_num:(0:O) < 1/2)).mp hw k
    change |((2*r)*(w k-1/2)+Q x k) - Q x k| < r;rw[Ka,Kj,KN (by positivity:0 < 2*r)]
    calc (2*r)*|w k-1/2| < (2*r)*(1/2):=
          KI hwk (by positivity)
      _=r:=by ring
 let B:OpenPartialHomeomorph (Q2 d) (Q2 d):=A.toOpenPartialHomeomorph.restrOpen (Metric.ball (Q x) r) Xr;let ψ:OpenPartialHomeomorph M (Q2 d):=Q.trans B
 have h5:B.target=Metric.ball (wL d) (1/2:O):=by
  rw[show B.target=A.symm ⁻¹' Metric.ball (Q x) r by simp[B],<-h8];ext w;constructor
  · intro hw;exact ⟨A.symm w,hw,A.apply_symm_apply w⟩
  · rintro ⟨z,hz,rfl⟩;simpa[A.symm_apply_apply] using hz
 have hψ_src:ψ.source=Q.source ∩ Q ⁻¹' Metric.ball (Q x) r:=by ext y;simp[ψ,B,OpenPartialHomeomorph.trans_source]
 have hψ_tgt:ψ.target=Metric.ball (wL d) (1/2:O):=by
  ext w;constructor
  · intro hw
    exact h5 ▸ hw.1
  · intro hw
    have he:w ∈ B.target:=h5.symm ▸ hw;refine ⟨he,?_⟩;have hb:B.symm w ∈ B.source:=B.map_target he;exact h7 hb.2
 have hψ_mem:ψ ∈ Z6 d M:=by
  refine mem_maximalAtlas_iff.mpr ?_;intro W hθ;have hθ_max:W ∈ Z6 d M:=Yp hθ
  have h1:ContDiffOn O Z8 (W ∘ ψ.symm) (ψ.target ∩ ψ.symm ⁻¹' W.source):=by
   intro w hw;have ha:A.symm w ∈ Q.target:=h7 (B.map_target hw.1.1).2;have h6:Kf O Z8 (W ∘ Q.symm) (A.symm w):=QS hφ_mem hθ_max ⟨ha,hw.2⟩;exact (h6.comp w h4.contDiffAt).contDiffWithinAt
  have h2:ContDiffOn O Z8 (ψ ∘ W.symm) (W.target ∩ W.symm ⁻¹' ψ.source):=by
   intro z hz;have h6:Kf O Z8 (Q ∘ W.symm) z:=QS hθ_max hφ_mem ⟨hz.1,hz.2.1⟩;exact (h9.contDiffAt.comp z h6).contDiffWithinAt
  have h3:∀ (e:OpenPartialHomeomorph (Q2 d) (Q2 d)),ContDiffOn O Z8 e e.source->ContDiffOn O Z8 e.symm e.target →
   e ∈ contDiffGroupoid Z8 (𝓘(O,Q2 d)):=λ e he1 he2 =>
   ⟨by simpa[contDiffPregroupoid] using he1,by simpa[contDiffPregroupoid] using he2⟩
  exact ⟨h3 (ψ.symm.trans W) h1 h2,h3 (W.symm.trans ψ) h2 h1⟩
 refine ⟨ψ,hψ_mem,?_,?_,hψ_tgt⟩
 · rw[hψ_src];exact ⟨Qv _ x,XT h0⟩
 · change A (Q x)=wL d;simp[A]
lemma qt {d:ℕ}{M:Type} [Zt M][T2Space M][Zs M][Zk M][ChartedSpace (Q2 d) M][IsManifold (𝓘(O,Q2 d)) Z8 M]:∃ (K:ℕ) (ψ:Fin K->OpenPartialHomeomorph M (Q2 d)) (ρ:Fin K->M->O),(∀ o,ψ o ∈ Z6 d M) ∧ (∀ o,(ψ o).target=Metric.ball (wL d) (1/2:O)) ∧ (∀ o,Z5 d M (ρ o)) ∧ (∀ o x,0 ≤ ρ o x) ∧ (∀ x,∑ o:Fin K,ρ o x=1) ∧ (∀ o,tsupport (ρ o) ⊆ (ψ o).symm '' Metric.ball (wL d) (1/4:O)) ∧ (∀ o,tsupport (ρ o) ⊆ (ψ o).source):=by
 classical
 choose ψx hψx_mem hψx_src hψx_val hψx_tgt using λ x:M=>qW (d:=d) x;let Vx:M->Set M:=λ x=>(ψx x).source ∩ ψx x ⁻¹' Metric.ball (wL d) (1/4:O);have h0:∀ x,IsOpen (Vx x):=λ x => (ψx x).continuousOn.isOpen_inter_preimage (ψx x).open_source Xr
 have h2:∀ x,x ∈ Vx x:=λ x=>by
  refine ⟨hψx_src x,?_⟩;simp[hψx_val x,XT (by norm_num:(0:O) < 1/4)]
 obtain ⟨t,h4⟩:=isCompact_univ.elim_finite_subcover Vx h0 λ x _ => mem_iUnion.mpr ⟨x,h2 x⟩;let e:Fin t.card ≃ t:=(YQ (Fintype.card_coe t)).symm;let ψ:Fin t.card->OpenPartialHomeomorph M (Q2 d):=λ o=>ψx (e o).1;let V:Fin t.card->Set M:=λ o=>Vx (e o).1
 have h3:Set.univ ⊆ ⋃ o:Fin t.card,V o:=λ x hx=>by
  obtain ⟨y,hy,hxy⟩:=mem_iUnion₂.mp (h4 hx);exact mem_iUnion.mpr ⟨e.symm ⟨y,hy⟩,by simpa[V] using hxy⟩
 obtain ⟨ρpou,hρ_sub⟩:=XJ (I:=𝓘(O,Q2 d)) (M:=M) (s:=Set.univ) isClosed_univ V (λ o=>h0 (e o).1) h3;refine ⟨t.card,ψ,λ o=>ρpou o,λ o=>hψx_mem (e o).1,λ o=>hψx_tgt (e o).1,λ o=>(ρpou o).contMDiff,λ o x=>ρpou.nonneg o x,?_,?_,?_⟩
 · intro x
   have h1:=ρpou.sum_eq_one (Ye x);rw[YO] at h1;exact h1
 · intro o x hx
   have h5:x ∈ V o:=hρ_sub o hx;refine ⟨ψ o x,h5.2,(ψ o).left_inv h5.1⟩
 · intro o x hx
   exact (hρ_sub o hx).1
lemma q9 {d e:ℕ}{M:Type} [Zt M][ChartedSpace (Q2 d) M][IsManifold (𝓘(O,Q2 d)) Z8 M][Zm M][Zb M] {embed:M->Ambient e}(h6:Z7 d embed) {μ:Measure M}(he:Kc (d:=d) embed μ)
 {U:Set M}(h4:IsOpen U) (h8:U.Nonempty) :
 0 < μ U:=by
 obtain ⟨x₀,hx₀⟩:=h8;let Q:=chartAt (Q2 d) x₀;let W:Set (Q2 d):=Q.target ∩ Q.symm ⁻¹' U;have h2:IsOpen W:=Q.continuousOn_symm.isOpen_inter_preimage Q.open_target h4;have ha:W.Nonempty:=⟨Q x₀,Q.map_source (Qv _ x₀),by simpa[Q.left_inv (Qv _ x₀)] using hx₀⟩
 have hc:(Measure.map Q (μ.restrict Q.source)) W <= μ U:=by
  have hφ_aem:Zx Q (μ.restrict Q.source):=Q.continuousOn.aemeasurable Q.open_source.measurableSet;rw[Ya hφ_aem h2.measurableSet,WM Q.open_source.measurableSet]
  exact measure_mono λ x ⟨hxW,hxs⟩=>by
   have h1:Q.symm (Q x) ∈ U:=hxW.2
   rwa[Q.left_inv hxs] at h1
 rw[he x₀,Measure.restrict_apply h2.measurableSet,withDensity_apply _ (h2.measurableSet.inter Q.open_target.measurableSet)] at hc;have h9:W ∩ Q.target=W:=inter_eq_left.mpr J4;rw[h9] at hc;have h7:0 < volume W:=h2.measure_pos volume ha
 have h3:0 < ∫⁻ z in W,ENNReal.ofReal (volumeDensity (embed ∘ Q.symm) z):=by
  rw[pos_iff_ne_zero];intro h0;have hb:Wk (volumeDensity (embed ∘ Q.symm)) W:=λ z hz => (Qu (Q9 (kM x₀) h6.contMDiff hz.1) (Qc h6 (kM x₀) hz.1)).continuousAt.continuousWithinAt
  have hae:=(lintegral_eq_zero_iff'
   (hb.aemeasurable h2.measurableSet).ennreal_ofReal).mp h0
  have hd:W ⊆ {z|ENNReal.ofReal (volumeDensity (embed ∘ Q.symm) z) ≠ 0}:=λ z hz => KX (ENNReal.ofReal_pos.mpr (KY (Qc h6 (kM x₀) hz.1)));have h5:(volume.restrict W) W=0:=Wq (λ z hz=>hd hz) (ae_iff.mp hae);rw[Measure.restrict_apply_self] at h5;exact h7.ne' h5
 exact h3.trans_le hc
lemma q6 {d e:ℕ}{M:Type} [Zt M][Zk M][ChartedSpace (Q2 d) M][IsManifold (𝓘(O,Q2 d)) Z8 M][Zm M][Zb M] {embed:M->Ambient e}(h3:Z7 d embed) {μ:Measure M} [IsFiniteMeasure μ] (h6:Kc (d:=d) embed μ)
 {f:M->O}(hf:Continuous f) (h0:∫ x,(f x)^2 ∂μ=0) :
 f=0:=by
 funext x
 by_contra hne
 have h5:0 < (f x)^2:=sq_pos_of_ne_zero (λ h0=>hne (by simpa using h0));let U:Set M:={y|0 < (f y)^2};have h1:IsOpen U:=YT y9 (hf.pow 2);have hμ_pos:0 < μ U:=q9 h3 h6 h1 ⟨x,h5⟩;have h4:Integrable (λ y=>(f y)^2) μ:=TorusSobolev.io_cs2 hf;have h7:∀ᵐ y ∂μ,(f y)^2=0:=(Yo (λ _=>Q4 _) h4).mp h0;have h2:μ U=0:=by rw[ae_iff] at h7;exact Wq (λ y hy=>KX hy) h7
 exact hμ_pos.ne' h2
end
noncomputable section
lemma H1_dim_zero (e:ℕ) (M:Type) [Zt M][T2Space M][Zs M][Zk M][ConnectedSpace M][ChartedSpace (Q2 0) M][IsManifold (𝓘(O,Q2 0)) Z8 M] (embed:M->Ambient e) (_hemb:IsSmoothEmbedding (𝓘(O,Q2 0)) (𝓘(O,Ambient e)) Z8 embed):∃ (H:Type) (_:NormedAddCommGroup H) (_:InnerProductSpace O H) (_:CompleteSpace H) (J:H →L[O] C(M,O)) (T:H →L[O] H),W0 T ∧ T.IsSymmetric ∧ (∀ a:M->O,WN (𝓘(O,Q2 0)) (𝓘(O,O)) Z8 a -> ∃ u,∀ x,J (T u) x=a x) ∧ ∀ v:H,WN (𝓘(O,Q2 0)) (𝓘(O,O)) 2 (J (T v)) ∧ ∀ x:M,let chart:=chartAt (Q2 0) x
    laplaceBeltrami (embed ∘ chart.symm) (J (T v) ∘ chart.symm) (chart x) =
     J (T v) x-J v x:=by
 haveI:Nonempty M:=YL
 have h3:Subsingleton M:=by
  refine ⟨λ x y=>?_⟩
  have h0:IsOpen ({x}:Set M):=by
   let Q:=chartAt (Q2 0) x
   have heq:({x}:Set M)=Q.source:=by
    ext z;constructor
    · rintro rfl;exact Qv _ _
    · intro hz
      have h1:Q z=Q x:=WS _ _;exact Q.injOn hz (Qv _ x) h1
   rw[heq];exact Q.open_source
  have hcl:IsClosed ({x}:Set M):=isClosed_singleton;have h2:({x}:Set M)=Set.univ:=(isClopen_iff.mp ⟨hcl,h0⟩).resolve_left (Set.singleton_ne_empty x);exact ((by simpa[h2] using (Set.mem_univ y):y ∈ ({x}:Set M)):y=x).symm
 let J:O →L[O] C(M,O):=
  (LinearMap.mkContinuous
   {
    toFun:=λ c=>ContinuousMap.const M c
    map_add':=λ a b=>by ext;simp
    map_smul':=λ a b=>by ext;simp }
   1 λ c=>by
    simp only[QW,LinearMap.coe_mk,AddHom.coe_mk]
    exact (ContinuousMap.norm_le _ (Q7 c)).mpr λ _=>Xz)
 let T:O →L[O] O:=ContinuousLinearMap.id O O;refine ⟨O,inferInstance,inferInstance,inferInstance,J,T,?_,?_,?_,?_⟩
 · exact isCompactOperator_id (E:=O)
 · intro u v;simp[T]
 · intro a _
   obtain ⟨x₀⟩:=(inferInstance:Nonempty M);exact ⟨a x₀,λ x=>by simp[J,T,h3.elim x x₀]⟩
 · intro v
   refine ⟨KA,λ x=>?_⟩;simp[laplaceBeltrami,J,T]
structure U1 {d e:ℕ}{M:Type}
 [Zt M][T2Space M][Zs M][Zk M]
 [ChartedSpace (Q2 d) M][IsManifold (𝓘(O,Q2 d)) Z8 M]
 [Zm M][Zb M] (embed:M->Ambient e) (μ:Measure M) where
 fn:M->O
 smooth:Z5 d M fn
namespace U1
variable {d e:ℕ}{M:Type}
 [Zt M][T2Space M][Zs M][Zk M]
 [ChartedSpace (Q2 d) M][IsManifold (𝓘(O,Q2 d)) Z8 M]
 [Zm M][Zb M]
 {embed:M->Ambient e}{μ:Measure M}
lemma ext {u v:U1 (d:=d) embed μ}(h:u.fn=v.fn):u=v:=by cases u;cases v;congr
instance:Zero (U1 (d:=d) embed μ):=⟨⟨0,KA⟩⟩
instance:Add (U1 (d:=d) embed μ):=⟨λ u v=>⟨u.fn+v.fn,u.smooth.add v.smooth⟩⟩
instance:Neg (U1 (d:=d) embed μ):=⟨λ u=>⟨-u.fn,u.smooth.neg⟩⟩
instance:Sub (U1 (d:=d) embed μ):=⟨λ u v=>⟨u.fn-v.fn,u.smooth.sub v.smooth⟩⟩
instance:SMul O (U1 (d:=d) embed μ):=⟨λ a u=>⟨a • u.fn,contMDiff_const.mul u.smooth⟩⟩
instance:SMul ℕ (U1 (d:=d) embed μ):=⟨λ n u=>⟨n • u.fn,by
 have:n • u.fn=λ x=>(n:O)*u.fn x:=by funext x;simp[WQ]
 rw[this];exact contMDiff_const.mul u.smooth⟩⟩
instance:SMul ℤ (U1 (d:=d) embed μ):=⟨λ n u=>⟨n • u.fn,by
 have:n • u.fn=λ x=>(n:O)*u.fn x:=by funext x;simp[zsmul_eq_mul]
 rw[this];exact contMDiff_const.mul u.smooth⟩⟩
instance:AddCommGroup (U1 (d:=d) embed μ) where
 add_assoc u v w:=ext (add_assoc u.fn v.fn w.fn)
 zero_add u:=ext (zero_add u.fn)
 add_zero u:=ext (add_zero u.fn)
 nsmul:=(· • ·)
 nsmul_zero u:=ext (zero_nsmul u.fn)
 nsmul_succ n u:=ext (succ_nsmul u.fn n)
 zsmul:=(· • ·)
 zsmul_zero' u:=ext (zero_zsmul u.fn)
 zsmul_succ' n u:=ext (YP n u.fn)
 zsmul_neg' n u:=ext (YU n u.fn)
 neg_add_cancel u:=ext (neg_add_cancel u.fn)
 add_comm u v:=ext (add_comm u.fn v.fn)
 sub_eq_add_neg u v:=ext (sub_eq_add_neg u.fn v.fn)
instance:Module O (U1 (d:=d) embed μ) where
 one_smul u:=ext (one_smul O u.fn)
 mul_smul a b u:=ext (mul_smul a b u.fn)
 smul_zero a:=ext (smul_zero a)
 smul_add a u v:=ext (smul_add a u.fn v.fn)
 add_smul a b u:=ext (add_smul a b u.fn)
 zero_smul u:=ext (zero_smul O u.fn)
def h1Inner (u v:U1 (d:=d) embed μ):O:=∫ x,u.fn x*wM (d:=d) embed v.fn x ∂μ
def h1Core [IsFiniteMeasure μ] (h1:Z7 d embed) (h2:Kc (d:=d) embed μ) :
 WV O (U1 (d:=d) embed μ) where
 inner:=h1Inner
 conj_inner_symm u v:=by
  change ∫ x,v.fn x*wM (d:=d) embed u.fn x ∂μ =
   ∫ x,u.fn x*wM (d:=d) embed v.fn x ∂μ
  rw[kP h1 h2 v.smooth u.smooth];exact Qb (Qd _ λ x=>Kr _ _)
 re_inner_nonneg u:=by
  change 0 <= ∫ x,u.fn x*wM (d:=d) embed u.fn x ∂μ;exact (Qi λ x=>Q4 (u.fn x)).trans (kc h1 h2 u.smooth)
 add_left u v w:=by
  change ∫ x,(u.fn x+v.fn x)*wM (d:=d) embed w.fn x ∂μ = (∫ x,u.fn x*wM (d:=d) embed w.fn x ∂μ) +∫ x,v.fn x*wM (d:=d) embed w.fn x ∂μ;simp_rw[Xg];have h3:Continuous (wM (d:=d) embed w.fn):=(k4 h1 w.smooth).continuous;exact Qy (zg (u.smooth.continuous.mul h3)) ((v.smooth.continuous.mul h3).integrable_of_hasCompactSupport (Z1 _))
 smul_left u v r:=by
  change ∫ x,(r*u.fn x)*wM (d:=d) embed v.fn x ∂μ =
   r*∫ x,u.fn x*wM (d:=d) embed v.fn x ∂μ
  simp_rw[QF];exact Qa r _
 definite u hu:=by
  have h0:∫ x,(u.fn x)^2 ∂μ=0:=Xw ((kc h1 h2 u.smooth).trans_eq hu) (Qi λ x=>Q4 (u.fn x));exact ext (q6 h1 h2 u.smooth.continuous h0)
def h1Norm (u:U1 (d:=d) embed μ):O:=Real.sqrt (h1Inner u u)
lemma exists_weak_solution [IsFiniteMeasure μ] (hg:Z7 d embed) (hk:Kc (d:=d) embed μ) (f:M->O) (hf:Continuous f) :
 ∃ (u:ℕ -> U1 (d:=d) embed μ) (ε : ℕ -> O),(∀ N,0 ≤ ε N) ∧ Tendsto ε atTop (𝓝 0) ∧ (∀ N,h1Norm (u N) ≤ Z9 (∫ x,(f x)^2 ∂μ)+ε N) ∧(∀ N (v:U1 (d:=d) embed μ),
   |h1Inner (u N) v - ∫ x,f x*v.fn x ∂μ| <= ε N*h1Norm v) ∧
  (∀ N M,h1Norm (u N-u M) ≤ ε N+ε M):=by
 let core:WV O (U1 (d:=d) embed μ):=h1Core hg hk
 letI:NormedAddCommGroup (U1 (d:=d) embed μ):=core.toNormedAddCommGroup
 letI:InnerProductSpace O (U1 (d:=d) embed μ):=InnerProductSpace.ofCore core.toCore
 have h5:∀ v:U1 (d:=d) embed μ,‖v‖=h1Norm v:=λ v=>by
  have hn:‖v‖^2=h1Inner v v:=by rw[<-real_inner_self_eq_norm_sq];rfl
  rw[h1Norm,<-hn,Real.sqrt_sq (Q7 v)]
 let H1:=UniformSpace.Completion (U1 (d:=d) embed μ)
 let Lf0:U1 (d:=d) embed μ →ₗ[O] O:=
  {
   toFun:=λ v=>∫ x,f x*v.fn x ∂μ
   map_add':=λ v w=>by
    simp only[show (v+w).fn=λ x=>v.fn x+w.fn x from rfl,Wx];exact Qy (zg (hf.mul v.smooth.continuous)) ((hf.mul w.smooth.continuous).integrable_of_hasCompactSupport (Z1 _))
   map_smul':=λ r v=>by
    simp only[show (r • v).fn=λ x=>r*v.fn x from rfl,RingHom.id_apply,smul_eq_mul];rw[<-Qa];exact Qb (Qd _ λ x=>by ring) }
 let L2f:O:=Real.sqrt (∫ x,(f x)^2 ∂μ);have h6:0<=L2f:=yi _
 have h8:∀ v:U1 (d:=d) embed μ,|Lf0 v| ≤ L2f*‖v‖:=λ v=>by
  have hcs:(∫ x,f x*v.fn x ∂μ)^2<=(∫ x,(f x)^2 ∂μ)*∫ x,(v.fn x)^2 ∂μ:=by
   have hb:∀ t:O,0 ≤ (∫ x,(f x)^2 ∂μ)*t^2+2*(∫ x,f x*v.fn x ∂μ)*t +∫ x,(v.fn x)^2 ∂μ:=λ t=>by
    have hp:Integrable (λ x=>(f x)^2) μ:=TorusSobolev.io_cs2 hf;have hiv:Integrable (λ x=>(v.fn x)^2) μ:=TorusSobolev.io_cs2 v.smooth.continuous;have hh:Integrable (λ x=>f x*v.fn x) μ:=zg (hf.mul v.smooth.continuous);have hr:0 <= ∫ x,(t*f x+v.fn x)^2 ∂μ:=Qi λ _=>Q4 _;have hl:(λ x=>(t*f x+v.fn x)^2) =
     λ x=>t^2*(f x)^2+(2*t)*(f x*v.fn x)+(v.fn x)^2:=by
     funext x;ring
    rw[hl,Qy (f:=λ x=>t^2*(f x)^2+(2*t)*(f x*v.fn x)) ((hp.const_mul _).add (hh.const_mul _)) hiv,Qy (f:=λ x=>t^2*(f x)^2) (hp.const_mul _) (hh.const_mul _),
     Qa,Qa] at hr
    linarith only [hr]
   by_cases hA:∫ x,(f x)^2 ∂μ=0
   · rw[hA,Kn]
     by_contra hpos;push Not at hpos
     have hne:∫ x,f x*v.fn x ∂μ ≠ 0:=λ h0=>by simp[h0] at hpos
     have hq:=hb (-(∫ x,(v.fn x)^2 ∂μ+1)/(2*∫ x,f x*v.fn x ∂μ));rw[hA,Kn,zero_add] at hq;have hi:2*(∫ x,f x*v.fn x ∂μ) * (-(∫ x,(v.fn x)^2 ∂μ+1)/(2*∫ x,f x*v.fn x ∂μ)) =
      -(∫ x,(v.fn x)^2 ∂μ+1):=by field_simp [hne]
     rw[hi] at hq;linarith
   · have h7:0 < ∫ x,(f x)^2 ∂μ:=
      YD (Qi λ _=>Q4 _) (Ne.symm hA)
     have hq:=hb (-(∫ x,f x*v.fn x ∂μ)/∫ x,(f x)^2 ∂μ);have hm:=j6 hq h7.le
     have:(∫ x,(f x)^2 ∂μ) * ((∫ x,(f x)^2 ∂μ)*(-(∫ x,f x*v.fn x ∂μ)/∫ x,(f x)^2 ∂μ)^2 +
       2*(∫ x,f x*v.fn x ∂μ)*(-(∫ x,f x*v.fn x ∂μ)/∫ x,(f x)^2 ∂μ) +∫ x,(v.fn x)^2 ∂μ) =
      (∫ x,(f x)^2 ∂μ)*(∫ x,(v.fn x)^2 ∂μ)-(∫ x,f x*v.fn x ∂μ)^2:=by
      field_simp [KX h7];ring
     linarith only [hm,this]
  have hj:∫ x,(v.fn x)^2 ∂μ <= ‖v‖^2:=by
   have hn:‖v‖^2=h1Inner v v:=by rw[<-real_inner_self_eq_norm_sq];rfl
   rw[hn];exact kc hg hk v.smooth
  have he:(Lf0 v)^2<=(L2f*‖v‖)^2:=by
   rw[QG,Qj (Qi λ _=>Q4 _)];exact hcs.trans (j6 hj (Qi λ _=>Q4 _))
  exact Xq he (Q5 h6 (Q7 v))
 let Lf:StrongDual O (U1 (d:=d) embed μ):=Lf0.mkContinuous L2f h8;let h4:StrongDual O H1:=(ContinuousLinearMap.extend Lf (UniformSpace.Completion.toComplL:U1 (d:=d) embed μ →L[O] H1))
 have h3:∀ v:U1 (d:=d) embed μ,h4 (v:H1)=Lf0 v:=λ v=>by
  have h9:DenseRange (UniformSpace.Completion.toComplL:U1 (d:=d) embed μ →L[O] H1):=Kd;have ho:IsUniformInducing (UniformSpace.Completion.toComplL:U1 (d:=d) embed μ →L[O] H1):=Wc _;exact X8 Lf h9 ho v
 let w:H1:=(InnerProductSpace.toDual O H1).symm h4
 have ha:‖w‖<=L2f:=by
  have heq:‖w‖=‖h4‖:=(InnerProductSpace.toDual O H1).symm.norm_map h4;rw[heq];refine WG _ h6 λ z=>?_;refine WA z (isClosed_le h4.continuous.norm (y9.mul continuous_norm)) λ v=>?_;dsimp only[Pi.mul_apply];rw[h3 v,UniformSpace.Completion.norm_coe];exact h8 v
 have hc:Dense (Set.range (UniformSpace.Completion.coe':U1 (d:=d) embed μ -> H1)):=Kd
 have hex:∀ N:ℕ,∃ uN:U1 (d:=d) embed μ,dist (uN:H1) w < 1/((N:O)+1):=λ N=>by
  obtain ⟨y,⟨uN,rfl⟩,hdy⟩:=hc.exists_mem_open Xr ⟨w,XT (by positivity:0 < 1/((N:O)+1))⟩;exact ⟨uN,by simpa[Wn] using hdy⟩
 choose u hu_d using hex;let ε : ℕ -> O:=λ N=>1/((N:O)+1);refine ⟨u,ε,λ N=>by positivity,?_,?_,?_,?_⟩
 · exact tendsto_one_div_add_atTop_nhds_zero_nat
 · intro N
   have h1:‖(u N:H1)‖<=‖w‖+dist (u N:H1) w:=by
    have:=XD (u N:H1) w 0
    rw[KR,KR] at this;linarith
   have h2:h1Norm (u N)=‖(u N:H1)‖:=by rw[<-h5 (u N),UniformSpace.Completion.norm_coe]
   linarith [hu_d N,ha]
 · intro N v
   have hd:h1Inner (u N) v-Lf0 v=inner O ((u N:H1)-w) (v:H1):=by
    rw[inner_sub_left];congr 1
    · exact (WO (u N) v).symm
    · change Lf0 v=(InnerProductSpace.toDual O H1 w) (v:H1)
      simp[w,h3 v]
   change |h1Inner (u N) v-Lf0 v| <= ε N*h1Norm v;rw[hd]
   calc |inner O ((u N:H1)-w) (v:H1)|
       <= ‖(u N:H1)-w‖*‖(v:H1)‖:=abs_real_inner_le_norm _ _
     _=dist (u N:H1) w*h1Norm v:=by rw[Kl,UniformSpace.Completion.norm_coe,h5 v]
     _ <= ε N*h1Norm v:=j7 (hu_d N).le (yi _)
 · intro N M
   have h1:h1Norm (u N-u M)=dist (u N:H1) (u M:H1):=by rw[<-h5,<-UniformSpace.Completion.norm_coe,WW,<-Kl]
   rw[h1];have h2:dist (u N:H1) (u M:H1)<=dist (u N:H1) w+dist w (u M:H1):=XD _ _ _;rw[dist_comm w] at h2;linarith [h2,hu_d N,hu_d M]
end U1
end
end ManifoldElliptic
namespace TorusBridge
open TorusSobolev TorusElliptic
noncomputable section
lemma qn {d:ℕ}(s:ℕ):∀ {τ τinv:xH d->xH d}{W:Set (xH d)}{b:xH d->O},IsOpen W->IsOpen (τ '' W)->(∀ z ∈ W,Kf O Z8 τ z)->(∀ z ∈ W,τinv (τ z)=z)->(∀ y ∈ τ '' W,τ (τinv y)=y)->(∀ y ∈ τ '' W,Kf O Z8 τinv y)->z0 b->Q1 b->tsupport b ⊆ W->tsupport b ⊆ x9 d -> ∃ C:O,0 ≤ C ∧ ∀ f:xH d->O,z0 f->Q1 f->tsupport f ⊆ x9 d->xI s (xm (λ z=>b z*f (τ z))) ≤ C*xI s (xl (λ y=>(f y:X))):=by
 induction s with
 | zero =>
   intro τ τinv W b hW hτW_open hτ_cd hτ_linv hτ_rinv hτinv_cd hb_cd hb_cs hb_W hb_oc;have hi:IsCompact (τ '' tsupport b):=hb_cs.isCompact.image_of_continuousOn λ z hz=>(hτ_cd z (hb_W hz)).continuousAt.continuousWithinAt;have h6:τ '' tsupport b ⊆ τ '' W:=Set.image_mono hb_W;obtain ⟨Mb,hMb⟩:=hb_cs.isCompact.exists_bound_of_continuousOn hb_cd.continuous.continuousOn;let Mb0:O:=max Mb 0;have hMb0_nn:0<=Mb0:=QN _ _
   have hC:Wk (λ y:xH d=>|(fderiv O τinv y).toLinearMap.det|) (τ '' tsupport b):=by
    intro y hy;have hT:ContinuousAt (λ x=>fderiv O τinv x) y:=(hτinv_cd y (h6 hy)).continuousAt_fderiv (by simp)
    have hB:Continuous (λ L:xH d →L[O] xH d=>|L.toLinearMap.det|):=by
     have hS:(λ L:xH d →L[O] xH d=>L.toLinearMap.det) =
      λ L=>(YW λ i j:Fin d=>L (xe j) i).det:=by
      funext L;rw[<-Zo (Pi.basisFun O (Fin d))];rfl
     simp_rw[show ∀ L:xH d →L[O] xH d,L.toLinearMap.det=(YW λ i j:Fin d=>L (xe j) i).det from congrFun hS];refine Continuous.abs (ZE (continuous_matrix λ i j=>?_));exact (KT i).comp (Xt O (xH d) (xe j)).continuous
    exact (hB.continuousAt.comp hT).continuousWithinAt
   obtain ⟨MJ,hMJ⟩:=hi.exists_bound_of_continuousOn hC;let MJ0:O:=max MJ 0;have ho:0<=MJ0:=QN _ _;refine ⟨Mb0^2*MJ0,by positivity,λ f hf_cd hf_cs hf_oc=>?_⟩
   have hu:Continuous (λ z=>b z*f (τ z)):=by
    rw[Ki];intro z
    by_cases hz:z ∈ W
    · exact hb_cd.continuous.continuousAt.mul (hf_cd.continuous.continuousAt.comp (hτ_cd z hz).continuousAt)
    · have hq:(λ x=>b x*f (τ x)) =ᶠ[𝓝 z] 0:=by
       filter_upwards [(zd b).isOpen_compl.mem_nhds (λ hm=>hz (hb_W hm))] with x hx
       simp[Q0 hx]
      exact continuousAt_const.congr hq.symm
   have hl:tsupport (λ z=>b z*f (τ z)) ⊆ x9 d:=(Qq λ z hz=>by by_contra hn;exact hz (by simp[Za hn])).trans hb_oc
   rw[qO hu hl,qO hf_cd.continuous hf_oc]
   have hcov:∫ z in W,(b z*f (τ z))^2<=Mb0^2*MJ0*∫ y,(f y)^2:=by
    have hτinv_inj:Set.InjOn τinv (τ '' W):=λ y₁ hy₁ y₂ hy₂ hxy=>by have:=congrArg τ hxy;rwa[hτ_rinv y₁ hy₁,hτ_rinv y₂ hy₂] at this
    have hD:τinv '' (τ '' W)=W:=by
     ext z;constructor
     · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩;rwa[hτ_linv w hw]
     · intro hz;exact ⟨τ z,⟨z,hz,rfl⟩,hτ_linv z hz⟩
    have hK:=WX volume
     (s:=τ '' W) (f:=τinv) (f':=fderiv O τinv) (hs:=hτW_open.measurableSet) (hf':=λ y hy=>((hτinv_cd y hy).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt) (hf:=hτinv_inj) (g:=λ z=>(b z*f (τ z))^2)
    rw[hD] at hK;rw[hK];have hpt:∀ y ∈ τ '' W,
     |(fderiv O τinv y).toLinearMap.det| • (b (τinv y)*f (τ (τinv y)))^2 ≤
      Mb0^2*MJ0*(f y)^2:=λ y hy=>by
     rw[smul_eq_mul,hτ_rinv y hy]
     by_cases hN:y ∈ τ '' tsupport b
     · have hJ:τinv y ∈ tsupport b:=by
        obtain ⟨z,hz,rfl⟩:=hN;rwa[hτ_linv z (hb_W hz)]
       have hH:(b (τinv y))^2<=Mb0^2:=by
        have:=(hMb (τinv y) hJ).trans (QP Mb 0)
        rw[QJ] at this;simpa[KF] using Xj (by linarith [QI (b (τinv y))]) this
       have hF : |(fderiv O τinv y).toLinearMap.det| <= MJ0:=by
        have:=(hMJ y hN).trans (QP MJ 0)
        rw[QJ,abs_abs] at this;exact this
       rw[QG];have h1:=KJ hF hH (Q4 _) ho;have h2:=j7 h1 (Q4 (f y));linarith only [h2]
     · have hJ:τinv y ∉ tsupport b:=λ hm=>hN ⟨τinv y,hm,hτ_rinv y hy⟩
       simp[Q0 hJ];positivity
    have hc:Integrable (λ y=>(f y)^2):=x2 hf_cd.continuous hf_cs;have hv:∫ y in τ '' W,|(fderiv O τinv y).toLinearMap.det| • (b (τinv y)*f (τ (τinv y)))^2 ≤
     ∫ y in τ '' W,Mb0^2*MJ0*(f y)^2:=
     ZQ (by
      have hp:Wk (λ y=>|(fderiv O τinv y).toLinearMap.det| • (b (τinv y)*f (τ (τinv y)))^2) (τ '' tsupport b):=
       λ y hy=>by
        have hM:=h6 hy;have hT:ContinuousAt (λ x=>fderiv O τinv x) y:=(hτinv_cd y hM).continuousAt_fderiv (by simp)
        have hB:Continuous (λ L:xH d →L[O] xH d=>|L.toLinearMap.det|):=by
         have hS:(λ L:xH d →L[O] xH d=>L.toLinearMap.det) =
          λ L=>(YW λ i j:Fin d=>L (xe j) i).det:=by
          funext L;rw[<-Zo (Pi.basisFun O (Fin d))];rfl
         simp_rw[show ∀ L:xH d →L[O] xH d,L.toLinearMap.det=(YW λ i j:Fin d=>L (xe j) i).det from congrFun hS];exact Continuous.abs (ZE (continuous_matrix λ i j => (KT i).comp (Xt O (xH d) (xe j)).continuous))
        have hc1:ContinuousWithinAt (λ x=>|(fderiv O τinv x).toLinearMap.det| *(b (τinv x)*f x)^2) (τ '' tsupport b) y:=((hB.continuousAt.comp hT).mul (((hb_cd.continuous.continuousAt.comp (hτinv_cd y hM).continuousAt).mul hf_cd.continuous.continuousAt).pow 2)).continuousWithinAt;exact hc1.congr (λ x hx=>by rw[smul_eq_mul,hτ_rinv x (h6 hx)]) (by rw[smul_eq_mul,hτ_rinv y hM])
      have hg:∀ y ∈ (τ '' W) \ (τ '' tsupport b),
       |(fderiv O τinv y).toLinearMap.det| • (b (τinv y)*f (τ (τinv y)))^2=0:=λ y ⟨hM,hN⟩=>by
       have hJ:τinv y ∉ tsupport b:=λ hm=>hN ⟨τinv y,hm,hτ_rinv y hM⟩;simp[Q0 hJ]
      have hio:IntegrableOn (λ y=>|(fderiv O τinv y).toLinearMap.det| • (b (τinv y)*f (τ (τinv y)))^2) (τ '' tsupport b):=hp.integrableOn_compact hi;rw[show τ '' W=(τ '' tsupport b) ∪ ((τ '' W) \ (τ '' tsupport b)) from (union_diff_cancel h6).symm]
      exact hio.union (integrableOn_zero.congr_fun (λ y hy=>(hg y hy).symm) (hτW_open.sdiff hi.isClosed).measurableSet)) (hc.const_mul _).integrableOn hτW_open.measurableSet hpt
    refine hv.trans ?_;rw[Qa];exact Q3 (XH hc (Qd _ λ _=>Q4 _)) (by positivity)
   have hG:∫ z,(b z*f (τ z))^2=∫ z in W,(b z*f (τ z))^2:=by
    rw[<-QC hW.measurableSet];refine Qb (Qd _ λ z=>?_)
    by_cases hz:z ∈ W
    · simp[hz]
    · simp[hz,Q0 λ hm=>hz (hb_W hm)]
   rwa[hG]
 | succ s ih =>
   intro τ τinv W b hW hτW_open hτ_cd hτ_linv hτ_rinv hτinv_cd hb_cd hb_cs hb_W hb_oc;have h4:∀ j:Fin d,tsupport (λ z=>fderiv O b z (xe j)) ⊆ W ∧tsupport (λ z=>fderiv O b z (xe j)) ⊆ x9 d:=λ j => ⟨(Qq λ z hz=>by by_contra hn;apply hz;simp[Za hn]).trans ((QU O).trans hb_W),(Qq λ z hz=>by by_contra hn;apply hz;simp[Za hn]).trans ((QU O).trans hb_oc)⟩
   obtain ⟨C0,hh,hC0⟩:=ih hW hτW_open hτ_cd hτ_linv hτ_rinv hτinv_cd hb_cd hb_cs hb_W hb_oc;choose Cd hCd_nn hCd using λ j:Fin d => ih hW hτW_open hτ_cd hτ_linv hτ_rinv hτinv_cd ((wW hb_cd _)) (qm j hb_cs) (h4 j).1 (h4 j).2;let bτ:Fin d->Fin d->xH d->O:=λ j i z=>b z*fderiv O τ z (xe j) i
   have hbτ_cd:∀ j i,z0 (bτ j i):=λ j i=>by
    rw[z0i];intro z
    by_cases hz:z ∈ W
    · exact hb_cd.contDiffAt.mul (((ContinuousLinearMap.proj (R:=O) (φ:=λ _:Fin d=>O) i).contDiff.contDiffAt.comp z (((hτ_cd z hz).fderiv_right (m:=Z8) (by simp)).clm_apply QB)))
    · have hq:bτ j i =ᶠ[𝓝 z] 0:=by
       filter_upwards [(zd b).isOpen_compl.mem_nhds (λ hm=>hz (hb_W hm))] with x hx
       simp[bτ,Q0 hx]
      exact contDiffAt_const.congr_of_eventuallyEq hq
   have hbτ_cs:∀ j i,Q1 (bτ j i):=λ j i => Z2 hb_cs.isCompact λ z hz=>by by_contra hn;exact hz (by simp[bτ,Q0 hn])
   have hbτ_W:∀ j i,tsupport (bτ j i) ⊆ W:=λ j i => (Qq λ z hz=>by by_contra hn;exact hz (by simp[bτ,Za hn])).trans hb_W
   have hbτ_oc:∀ j i,tsupport (bτ j i) ⊆ x9 d:=λ j i => (Qq λ z hz=>by by_contra hn;exact hz (by simp[bτ,Za hn])).trans hb_oc
   choose Cji hCji_nn hCji using λ j i => ih hW hτW_open hτ_cd hτ_linv hτ_rinv hτinv_cd (hbτ_cd j i) (hbτ_cs j i) (hbτ_W j i) (hbτ_oc j i)
   refine ⟨C0+∑ j:Fin d,(2*Cd j+2*(d:O)*∑ i:Fin d,Cji j i),K2 hh (QR λ j _=>K2 (by positivity [hCd_nn j]) (Q5 (by positivity) (QR λ i _=>hCji_nn j i))),
    λ f hf_cd hf_cs hf_oc=>?_⟩
   have hk:=qB (s+1) hf_cd hf_cs hf_oc;have ⟨hf_s,hf_sle⟩:=wV (Nat.le_succ s) hk
   have h7:z0 (λ z=>b z*f (τ z)):=by
    rw[z0i];intro z
    by_cases hz:z ∈ W
    · exact hb_cd.contDiffAt.mul (hf_cd.contDiffAt.comp z (hτ_cd z hz))
    · have hq:(λ x=>b x*f (τ x)) =ᶠ[𝓝 z] 0:=by
       filter_upwards [(zd b).isOpen_compl.mem_nhds (λ hm=>hz (hb_W hm))] with x hx
       simp[Q0 hx]
      exact contDiffAt_const.congr_of_eventuallyEq hq
   have hj:Q1 (λ z=>b z*f (τ z)):=xE hb_cs _ λ z h0=>by simp[h0]
   have h8:tsupport (λ z=>b z*f (τ z)) ⊆ x9 d:=(Qq λ z hz=>by by_contra hn;exact hz (by simp[Za hn])).trans hb_oc
   have ⟨_,hsplit⟩:=qc s
    (h7.of_le (Z0)) h8 (qB s h7 hj h8) (λ j=>qB s ((wW h7 _)) (qm j hj) ((Qq λ z hz=>by by_contra hn;apply hz;simp[Za hn]).trans ((QU O).trans h8)))
   rw[hsplit];have hE:xI s (xm (λ z=>b z*f (τ z)))<=C0*xI (s+1) (xl (λ y=>(f y:X))):=(hC0 f hf_cd hf_cs hf_oc).trans (j6 hf_sle hh);have hL:∀ j:Fin d,xI s (xl (λ z=>(fderiv O (λ x=>b x*f (τ x)) z (xe j):X))) ≤
     (2*Cd j+2*(d:O)*∑ i:Fin d,Cji j i)*xI (s+1) (xl (λ y=>(f y:X))):=λ j=>by
    have hA:(λ z=>fderiv O (λ x=>b x*f (τ x)) z (xe j)) =
     λ z=>fderiv O b z (xe j)*f (τ z) +∑ i:Fin d,bτ j i z*fderiv O f (τ z) (xe i):=by
     funext z
     by_cases hz:z ∈ W
     · have hd1:=(xc hb_cd z).mul ((hf_cd.differentiable (by simp) (τ z)).hasFDerivAt.comp z ((hτ_cd z hz).differentiableAt (by simp)).hasFDerivAt)
       change fderiv O (b*(f ∘ τ)) z (xe j)=_;rw[hd1.fderiv];simp only[Wy,Wb,smul_eq_mul,ContinuousLinearMap.comp_apply];have hU:fderiv O τ z (xe j)=∑ i:Fin d,fderiv O τ z (xe j) i • xe i:=by ext k;simp[xe,Jg,Xb]
       rw[hU,Yf];simp_rw[YB,smul_eq_mul];rw[add_comm (b z*_),Kr ((f ∘ τ) z)];congr 1;rw[Ql];exact Qf rfl λ i _=>by dsimp only[bτ];ring
     · have h0b:fderiv O b z=0:=j5 λ hm=>hz (QU O hm |> hb_W)
       have hO:fderiv O (λ x=>b x*f (τ x)) z=0:=j5 λ hm=>hz (hb_W ((Qq λ x hx=>by by_contra hn;apply hx;exact mul_eq_zero_of_left (Za hn) _) (QU O hm)))
       have h0:b z=0:=j5 λ hm=>hz (hb_W hm);simp[h0b,hO,bτ,h0]
    change xI s (xm (λ z=>fderiv O (λ x=>b x*f (τ x)) z (xe j)))<=_;simp_rw[congrFun hA]
    have h5:z0 (λ z=>fderiv O b z (xe j)*f (τ z)):=by
     rw[z0i];intro z
     by_cases hz:z ∈ W
     · exact (((wW hb_cd _)).contDiffAt).mul (hf_cd.contDiffAt.comp z (hτ_cd z hz))
     · have hq:(λ x=>fderiv O b x (xe j)*f (τ x)) =ᶠ[𝓝 z] 0:=by
        filter_upwards [(zd (λ x=>fderiv O b x (xe j))).isOpen_compl.mem_nhds (λ hm=>hz ((h4 j).1 hm))] with x hx
        simp[Q0 hx]
       exact contDiffAt_const.congr_of_eventuallyEq hq
    have hd:Q1 (λ z=>fderiv O b z (xe j)*f (τ z)):=xE (qm j hb_cs) _ λ z h0=>by simp[h0]
    have he:tsupport (λ z=>fderiv O b z (xe j)*f (τ z)) ⊆ x9 d:=(Qq λ z hz=>by by_contra hn;exact hz (by simp[Za hn])).trans (h4 j).2
    have h3:∀ i:Fin d,z0 (λ z=>bτ j i z*fderiv O f (τ z) (xe i)):=λ i=>by
     rw[z0i];intro z
     by_cases hz:z ∈ W
     · exact (hbτ_cd j i).contDiffAt.mul ((((wW hf_cd _)).contDiffAt).comp z (hτ_cd z hz))
     · have hq:(λ x=>bτ j i x*fderiv O f (τ x) (xe i)) =ᶠ[𝓝 z] 0:=by
        filter_upwards [(zd (bτ j i)).isOpen_compl.mem_nhds (λ hm=>hz (hbτ_W j i hm))] with x hx
        simp[Q0 hx]
       exact contDiffAt_const.congr_of_eventuallyEq hq
    have h9:∀ i:Fin d,Q1 (λ z=>bτ j i z*fderiv O f (τ z) (xe i)):=λ i => Z2 (hbτ_cs j i).isCompact λ z hz=>by by_contra hn;exact hz (by simp[Q0 hn])
    have ha:∀ i:Fin d,tsupport (λ z=>bτ j i z*fderiv O f (τ z) (xe i)) ⊆ x9 d:=λ i => (Qq λ z hz=>by by_contra hn;exact hz (by simp[Za hn])).trans (hbτ_oc j i)
    have h1s:=qB s h5 hd he;have hQ:=λ i=>qB s (h3 i) (h9 i) (ha i);have ⟨h2s,h2sum⟩:=wt (Finset.univ:Finset (Fin d)) s (λ i z=>bτ j i z*fderiv O f (τ z) (xe i))
     (λ i _=>(h3 i).continuous) (λ i _=>hQ i)
    have ⟨_,hadd⟩:=wB s h5.continuous (K0 _ λ i _=>(h3 i).continuous) h1s h2s;have hR:xI s (xm (λ z=>fderiv O b z (xe j)*f (τ z))) ≤
     Cd j*xI (s+1) (xl (λ y=>(f y:X))):=
     (hCd j f hf_cd hf_cs hf_oc).trans (j6 hf_sle (hCd_nn j))
    have hI:∀ i:Fin d,xI s (xm (λ z=>bτ j i z*fderiv O f (τ z) (xe i))) ≤
     Cji j i*xI (s+1) (xl (λ y=>(f y:X))):=λ i=>by
     have hr:z0 (λ y=>fderiv O f y (xe i)):=(wW hf_cd _);have ht:tsupport (λ y=>fderiv O f y (xe i)) ⊆ x9 d:=(Qq λ z hz=>by by_contra hn;apply hz;simp[Za hn]).trans ((QU O).trans hf_oc)
     exact (hCji j i _ hr (qm i hf_cs) ht).trans (j6 (qR s i (hf_cd.of_le (Z0))
       hf_oc hk).2 (hCji_nn j i))
    simp only[KE,KD] at h2sum;have hP:xI s (xm (λ z=>∑ i:Fin d,bτ j i z*fderiv O f (τ z) (xe i))) ≤
     (d:O)*(∑ i:Fin d,Cji j i)*xI (s+1) (xl (λ y=>(f y:X))):=
     h2sum.trans (by
      rw[QF,Qr]
      exact j6 (yq λ i _=>hI i) (QE d))
    linarith only [hadd,hR,hP]
   rw[Xg,Qr];exact KM hE (yq λ j _=>hL j)
end
end TorusBridge
namespace ManifoldElliptic
open TorusSobolev TorusElliptic TorusBridge
noncomputable section
lemma q4 {d e:ℕ}{M:Type} [Zt M][T2Space M][Zs M][Zk M][ChartedSpace (Q2 d) M][IsManifold (𝓘(O,Q2 d)) Z8 M][Zm M][Zb M] {embed:M->Ambient e}(h5:Z7 d embed) {μ:Measure M} [IsFiniteMeasure μ] (hq:Kc (d:=d) embed μ)
 {ψ:OpenPartialHomeomorph M (Q2 d)}(hψ:ψ ∈ Z6 d M)
 {g:M->O}(hg:Continuous g) (h8:tsupport g ⊆ ψ.source) :
 ∫ x,g x ∂μ =
  ∫ z:Q2 d,Set.indicator ψ.target (g ∘ ψ.symm) z*volumeDensity (embed ∘ ψ.symm) z:=by
 classical
 obtain ⟨t,hb⟩:=isCompact_univ.elim_finite_subcover (λ y:M=>(chartAt (Q2 d) y).source) (λ y=>(chartAt (Q2 d) y).open_source) (λ x _=>mem_iUnion.mpr ⟨x,Qv _ x⟩);let eqv:Fin t.card ≃ t:=(YQ (Fintype.card_coe t)).symm;let y:Fin t.card->M:=λ j=>(eqv j).1;let Q:Fin t.card->OpenPartialHomeomorph M (Q2 d):=λ j=>chartAt (Q2 d) (y j)
 obtain ⟨σ,hσ_sub⟩:=XJ (I:=𝓘(O,Q2 d)) (M:=M) (s:=Set.univ) isClosed_univ (λ j=>(Q j).source) (λ j=>(Q j).open_source) (λ x hx=>by
   obtain ⟨z,hz,hxz⟩:=mem_iUnion₂.mp (hb hx)
   exact mem_iUnion.mpr ⟨eqv.symm ⟨z,hz⟩,by simpa[Q,y] using hxz⟩)
 have hσ_sum:∀ x,∑ j:Fin t.card,σ j x=1:=λ x=>by have h1:=σ.sum_eq_one (Ye x);rw[YO] at h1;exact h1
 have hgx:g=λ x=>∑ j:Fin t.card,σ j x*g x:=by funext x;rw[<-Qr,hσ_sum x,QW]
 have hj:∀ j:Fin t.card,∫ x,σ j x*g x ∂μ =
  ∫ z:Q2 d,Set.indicator ψ.target ((λ x=>σ j x*g x) ∘ ψ.symm) z * volumeDensity (embed ∘ ψ.symm) z:=λ j=>by
  have hsub_φ:tsupport (λ x=>σ j x*g x) ⊆ (Q j).source:=(Qq λ x hx=>by by_contra hn;exact hx (by simp[Za hn])).trans (hσ_sub j)
  have hsub_ψ:tsupport (λ x=>σ j x*g x) ⊆ ψ.source:=(Qq λ x hx=>by by_contra hn;exact hx (by simp[Za hn])).trans h8
  have he:Continuous (λ x=>σ j x*g x):=(σ j).contMDiff.continuous.mul hg;rw[integral_eq_chart_integral_of_tsupport_subset h5 hq (y j) he hsub_φ];let W:Set (Q2 d):=(Q j).target ∩ (Q j).symm ⁻¹' ψ.source;let V:Set (Q2 d):=ψ.target ∩ ψ.symm ⁻¹' (Q j).source;let τ:Q2 d->Q2 d:=ψ ∘ (Q j).symm;have h0:IsOpen W:=(Q j).continuousOn_symm.isOpen_inter_preimage (Q j).open_target ψ.open_source;have h4:IsOpen V:=ψ.continuousOn_symm.isOpen_inter_preimage ψ.open_target (Q j).open_source;have hφ_max:Q j ∈ Z6 d M:=IsManifold.chart_mem_maximalAtlas (y j)
  have hτ_im:τ '' W=V:=by
   ext z;constructor
   · rintro ⟨w,⟨hw1,hw2⟩,rfl⟩
     exact ⟨ψ.map_source hw2,by simpa[τ,ψ.left_inv hw2] using (Q j).map_target hw1⟩
   · rintro ⟨hz1,hz2⟩
     exact ⟨Q j (ψ.symm z),⟨(Q j).map_source hz2,by simpa[(Q j).left_inv hz2] using ψ.map_target hz1⟩,by simp[τ,(Q j).left_inv hz2,ψ.right_inv hz1]⟩
  have hτ_inj:Set.InjOn τ W:=λ w₁ hw₁ w₂ hw₂ h=>by
   have h1:=congrArg (λ z=>Q j (ψ.symm z)) h;simpa[τ,ψ.left_inv hw₁.2,ψ.left_inv hw₂.2,(Q j).right_inv hw₁.1,(Q j).right_inv hw₂.1] using h1
  have hτ_cd:∀ w ∈ W,Kf O Z8 τ w:=λ w hw=>QS hφ_max hψ hw;have hL:∫ w:Q2 d,Set.indicator (Q j).target ((λ x=>σ j x*g x) ∘ (Q j).symm) w * volumeDensity (embed ∘ (Q j).symm) w =
   ∫ w in W,(σ j ((Q j).symm w)*g ((Q j).symm w))*volumeDensity (embed ∘ (Q j).symm) w:=by
   rw[<-QC h0.measurableSet];refine Qb (Qd _ λ w=>?_)
   by_cases hw:w ∈ W
   · simp[hw,hw.1]
   · simp only[Set.indicator_of_notMem hw]
     by_cases hr:w ∈ (Q j).target
     · have hl:(Q j).symm w ∉ ψ.source:=λ hm=>hw ⟨hr,hm⟩
       simp[hr,Q0 λ hm=>hl (hsub_ψ hm)]
     · simp[hr]
  have hR:∫ z:Q2 d,Set.indicator ψ.target ((λ x=>σ j x*g x) ∘ ψ.symm) z * volumeDensity (embed ∘ ψ.symm) z =
   ∫ z in V,(σ j (ψ.symm z)*g (ψ.symm z))*volumeDensity (embed ∘ ψ.symm) z:=by
   rw[<-QC h4.measurableSet];refine Qb (Qd _ λ z=>?_)
   by_cases hz:z ∈ V
   · simp[hz,hz.1]
   · simp only[Set.indicator_of_notMem hz]
     by_cases h2:z ∈ ψ.target
     · have hl:ψ.symm z ∉ (Q j).source:=λ hm=>hz ⟨h2,hm⟩
       simp[h2,Q0 λ hm=>hl (hsub_φ hm)]
     · simp[h2]
  rw[hL,hR];have hh:=WX volume
   (s:=W) (f:=τ) (f':=fderiv O τ) (hs:=h0.measurableSet) (hf':=λ w hw=>((hτ_cd w hw).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt) (hf:=hτ_inj) (g:=λ z=>(σ j (ψ.symm z)*g (ψ.symm z))*volumeDensity (embed ∘ ψ.symm) z)
  rw[hτ_im] at hh;rw[hh];refine XP h0.measurableSet λ w hw=>?_;rw[smul_eq_mul];have hψsym:ψ.symm (τ w)=(Q j).symm w:=ψ.left_inv hw.2
  have hi:embed ∘ (Q j).symm =ᶠ[𝓝 w] (embed ∘ ψ.symm) ∘ τ:=by
   filter_upwards [h0.mem_nhds hw] with u hu
   exact congrArg embed (ψ.left_inv hu.2).symm
  have h6:volumeDensity (embed ∘ (Q j).symm) w =
   |(fderiv O τ w).det| *volumeDensity (embed ∘ ψ.symm) (τ w):=by
   have h1:volumeDensity (embed ∘ (Q j).symm) w=volumeDensity ((embed ∘ ψ.symm) ∘ τ) w:=by unfold volumeDensity metricMatrix;simp_rw[hi.fderiv_eq]
   rw[h1];exact Yv ((Q9 hψ h5.contMDiff (ψ.map_source hw.2)).differentiableAt (by simp)) ((hτ_cd w hw).differentiableAt (by simp))
    Filter.EventuallyEq.rfl
  rw[hψsym,h6];ring
 rw[hgx,show (∫ x,(λ x=>∑ j:Fin t.card,σ j x*g x) x ∂μ) =
  ∫ x,∑ j:Fin t.card,(σ j x*g x) ∂μ from rfl,QX (s:=Finset.univ) (f:=λ j x=>σ j x*g x) λ j _ => zg ((σ j).contMDiff.continuous.mul hg)]
 simp_rw[hj]
 have ha:∀ j:Fin t.card,Integrable (λ z:Q2 d =>
  Set.indicator ψ.target ((λ x=>σ j x*g x) ∘ ψ.symm) z*volumeDensity (embed ∘ ψ.symm) z):=λ j=>by
  have h3:tsupport (λ x=>σ j x*g x) ⊆ ψ.source:=(Qq λ x hx=>by by_contra hn;exact hx (by simp[Za hn])).trans h8
  have h7:IsCompact (ψ '' tsupport (λ x=>σ j x*g x)):=(zd _).isCompact.image_of_continuousOn (ψ.continuousOn.mono h3);have h9:ψ '' tsupport (λ x=>σ j x*g x) ⊆ ψ.target:=by rintro _ ⟨x,hx,rfl⟩;exact ψ.map_source (h3 hx)
  have hc:Continuous (λ z:Q2 d =>
   Set.indicator ψ.target ((λ x=>σ j x*g x) ∘ ψ.symm) z*volumeDensity (embed ∘ ψ.symm) z):=by
   rw[Ki];intro z
   by_cases h2:z ∈ ψ.target
   · have hk:Set.indicator ψ.target ((λ x=>σ j x*g x) ∘ ψ.symm) =ᶠ[𝓝 z] ((λ x=>σ j x*g x) ∘ ψ.symm):=by
      filter_upwards [ψ.open_target.mem_nhds h2] with u hu;simp[hu]
     exact ((((σ j).contMDiff.continuous.mul hg).continuousAt.comp (ψ.continuousOn_symm.continuousAt (ψ.open_target.mem_nhds h2))).mul (Qu (Q9 hψ h5.contMDiff h2) (Qc h5 hψ h2)).continuousAt).congr (hk.symm.mul EventuallyEq.rfl)
   · have hd:z ∉ ψ '' tsupport (λ x=>σ j x*g x):=λ hm=>h2 (h9 hm)
     have hk:(λ u=>Set.indicator ψ.target ((λ x=>σ j x*g x) ∘ ψ.symm) u*volumeDensity (embed ∘ ψ.symm) u) =ᶠ[𝓝 z] 0:=by
      filter_upwards [h7.isClosed.isOpen_compl.mem_nhds hd] with u hu
      by_cases hp:u ∈ ψ.target
      · have ho:ψ.symm u ∉ tsupport (λ x=>σ j x*g x):=λ hm=>hu ⟨ψ.symm u,hm,ψ.right_inv hp⟩
        simp[hp,Q0 ho]
      · simp[hp]
     exact continuousAt_const.congr hk.symm
  exact hc.integrable_of_hasCompactSupport (Z2 h7 λ z hz=>by
   by_contra hn;apply hz
   by_cases h2:z ∈ ψ.target
   · have ho:ψ.symm z ∉ tsupport (λ x=>σ j x*g x):=λ hm=>hn ⟨ψ.symm z,hm,ψ.right_inv h2⟩
     simp[h2,Q0 ho]
   · simp[h2])
 rw[<-QX _ λ j _=>ha j];refine Qb (Qd _ λ z=>?_)
 by_cases h2:z ∈ ψ.target
 · simp only[Set.indicator_of_mem h2,Function.comp_apply,<-Qr,hσ_sum (ψ.symm z),QW]
 · simp[h2]
def xx {d:ℕ}{M:Type} [Zt M] (ψ:OpenPartialHomeomorph M (Q2 d)) (ρ f:M->O) (z:Q2 d):O:=
 by classical exact if z ∈ ψ.target then ρ (ψ.symm z)*f (ψ.symm z) else 0
def xp {d:ℕ}{M:Type} [Zt M] (ψ:OpenPartialHomeomorph M (Q2 d)) (φ:Q2 d->O) (x:M):O:=
 by classical exact if x ∈ ψ.source then φ (ψ x) else 0
lemma wf {d:ℕ}{M:Type} [Zt M][T2Space M][Zk M][ChartedSpace (Q2 d) M][IsManifold (𝓘(O,Q2 d)) Z8 M] {ψ:OpenPartialHomeomorph M (Q2 d)}(hψ:ψ ∈ Z6 d M) {ρ f:M->O}(hρ:Z5 d M ρ) (hf:Z5 d M f) {r:O}(hr:0 < r) (h0:r < 1/2) (hψ_tgt:ψ.target=Metric.ball (wL d) (1/2:O)) (hρ_sub:tsupport ρ ⊆ ψ.symm '' Metric.ball (wL d) r):z0 (xx ψ ρ f) ∧ Q1 (xx ψ ρ f) ∧ tsupport (xx ψ ρ f) ⊆ x9 d:=by
 classical
 have hK:IsCompact (ψ '' tsupport ρ):=(isClosed_tsupport ρ).isCompact.image_of_continuousOn (ψ.continuousOn.mono λ x hx=>by obtain ⟨z,hz,rfl⟩:=hρ_sub hx;exact ψ.map_target (by rw[hψ_tgt];exact Qs h0.le hz))
 have h2:ψ '' tsupport ρ ⊆ Metric.ball (wL d) r:=by
  rintro _ ⟨x,hx,rfl⟩;obtain ⟨z,hz,rfl⟩:=hρ_sub hx
  rwa[ψ.right_inv (by rw[hψ_tgt];exact Qs h0.le hz)]
 have h3:ψ '' tsupport ρ ⊆ ψ.target:=h2.trans (by rw[hψ_tgt];exact Qs h0.le)
 have hcd:z0 (xx ψ ρ f):=by
  rw[z0i];intro z
  by_cases h1:z ∈ ψ.target
  · have h4:xx ψ ρ f =ᶠ[𝓝 z] (λ x=>ρ x*f x) ∘ ψ.symm:=by
     filter_upwards [ψ.open_target.mem_nhds h1] with u hu;exact if_pos hu
    exact (Q9 hψ (hρ.mul hf) h1).congr_of_eventuallyEq h4
  · have hnz:z ∉ ψ '' tsupport ρ:=λ hm=>h1 (h3 hm)
    have h4:xx ψ ρ f =ᶠ[𝓝 z] 0:=by
     filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hnz] with u hu
     by_cases h6:u ∈ ψ.target
     · have h5:ψ.symm u ∉ tsupport ρ:=λ hm=>hu ⟨ψ.symm u,hm,ψ.right_inv h6⟩
       change (if u ∈ ψ.target then ρ (ψ.symm u)*f (ψ.symm u) else 0)=0;rw[if_pos h6,Q0 h5,Kn]
     · exact if_neg h6
    exact contDiffAt_const.congr_of_eventuallyEq h4
 have h7:tsupport (xx ψ ρ f) ⊆ ψ '' tsupport ρ:=
  QD (λ z hz=>by
   by_contra hn;apply hz
   by_cases h1:z ∈ ψ.target
   · have h5:ψ.symm z ∉ tsupport ρ:=λ hm=>hn ⟨ψ.symm z,hm,ψ.right_inv h1⟩
     change (if z ∈ ψ.target then ρ (ψ.symm z)*f (ψ.symm z) else 0)=0;rw[if_pos h1,Q0 h5,Kn]
   · exact if_neg h1) hK.isClosed
 exact ⟨hcd,Z2 hK ((QH _).trans h7),h7.trans (h2.trans (k8 hr h0))⟩
lemma wc {d:ℕ}{M:Type} [Zt M][T2Space M][ChartedSpace (Q2 d) M][IsManifold (𝓘(O,Q2 d)) Z8 M] {ψ:OpenPartialHomeomorph M (Q2 d)}(hψ:ψ ∈ Z6 d M) {φ:Q2 d->O}(hφ:ContDiff O Z8 φ) (hφ_cs:Q1 φ) (hφ_sub:tsupport φ ⊆ ψ.target):Z5 d M (xp ψ φ) ∧ tsupport (xp ψ φ) ⊆ ψ.source:=by
 classical
 have hK:IsCompact (ψ.symm '' tsupport φ):=hφ_cs.isCompact.image_of_continuousOn (ψ.continuousOn_symm.mono hφ_sub);have h1:ψ.symm '' tsupport φ ⊆ ψ.source:=by rintro _ ⟨z,hz,rfl⟩;exact ψ.map_target (hφ_sub hz)
 have hmd:Z5 d M (xp ψ φ):=by
  intro x
  by_cases h0:x ∈ ψ.source
  · have h2:xp ψ φ =ᶠ[𝓝 x] φ ∘ ψ:=by
     filter_upwards [ψ.open_source.mem_nhds h0] with y hy;exact if_pos hy
    have hψ_md:Yu (𝓘(O,Q2 d)) (𝓘(O,Q2 d)) Z8 ψ x:=Yl hψ h0;exact (hφ.contDiffAt.contMDiffAt.comp x hψ_md).congr_of_eventuallyEq h2
  · have hnx:x ∉ ψ.symm '' tsupport φ:=λ hm=>h0 (h1 hm)
    have h2:xp ψ φ =ᶠ[𝓝 x] 0:=by
     filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hnx] with y hy
     by_cases h4:y ∈ ψ.source
     · have h3:ψ y ∉ tsupport φ:=λ hm=>hy ⟨ψ y,hm,ψ.left_inv h4⟩
       change (if y ∈ ψ.source then φ (ψ y) else 0)=0;rw[if_pos h4,Q0 h3]
     · exact if_neg h4
    exact contMDiffAt_const.congr_of_eventuallyEq h2
 refine ⟨hmd,(QD (λ x hx=>by
  by_contra hn;apply hx
  by_cases h0:x ∈ ψ.source
  · have h3:ψ x ∉ tsupport φ:=λ hm=>hn ⟨ψ x,hm,ψ.left_inv h0⟩
    change (if x ∈ ψ.source then φ (ψ x) else 0)=0;rw[if_pos h0,Q0 h3]
  · exact if_neg h0) hK.isClosed).trans h1⟩
end
noncomputable section
lemma qX {d e:ℕ}(h9:0 < d) {M:Type} [Zt M][ChartedSpace (Q2 d) M][IsManifold (𝓘(O,Q2 d)) Z8 M] {embed:M->Ambient e}(hn:Z7 d embed) {ψ:OpenPartialHomeomorph M (Q2 d)}(hψ:ψ ∈ Z6 d M) (hψ_tgt:ψ.target=Metric.ball (wL d) (1/2:O)):∃ (L:U2 d (7/16:O)) (h5:O),0 < h5 ∧ (∀ z ∈ Metric.closedBall (wL d) (13/32:O),(∀ i k:Fin d,L.a i k z=volumeDensity (embed ∘ ψ.symm) z*((metricMatrix (embed ∘ ψ.symm) z)⁻¹) i k) ∧ L.c z=volumeDensity (embed ∘ ψ.symm) z) ∧ (∀ z ∈ Metric.closedBall (wL d) (7/16:O),∀ ξ:Fin d->O,h5*∑ i:Fin d,(ξ i)^2 ≤ volumeDensity (embed ∘ ψ.symm) z * ∑ i:Fin d,∑ k:Fin d,((metricMatrix (embed ∘ ψ.symm) z)⁻¹) i k*ξ i*ξ k):=by
 obtain ⟨W,hζ_cd,hζ_cs,hζ_bdd,hζ_one,hζ_sub⟩:=km (d:=d) (R_in:=13/32) (R_out:=7/16) (by norm_num) (by norm_num);have h3:Metric.closedBall (wL d) (7/16:O) ⊆ ψ.target:=by rw[hψ_tgt];exact Kp (by norm_num)
 have h6:∀ z ∈ ψ.target,Kf O Z8 (embed ∘ ψ.symm) z:=λ z hz => Q9 hψ hn.contMDiff hz;have h4:∀ z ∈ ψ.target,Y8 (fderiv O (embed ∘ ψ.symm) z):=λ z hz => Qc hn hψ hz;let h8:Fin d->Fin d->Q2 d->O:=λ i k z => volumeDensity (embed ∘ ψ.symm) z*((metricMatrix (embed ∘ ψ.symm) z)⁻¹) i k;let hi:Q2 d->O:=volumeDensity (embed ∘ ψ.symm);let a:Fin d->Fin d->Q2 d->O:=λ i k z => W z*h8 i k z+(1 - W z)*(if i=k then 1 else 0);let c:Q2 d->O:=λ z=>W z*hi z+(1 - W z)
 have ha_cd:∀ i k,z0 (a i k):=λ i k=>by
  rw[z0i];intro z
  by_cases hz:z ∈ ψ.target
  · exact (hζ_cd.contDiffAt.mul ((Qu (h6 z hz) (h4 z hz)).mul (KG (h6 z hz) (h4 z hz) i k))).add ((contDiffAt_const.sub hζ_cd.contDiffAt).mul QB)
  · have hq:a i k =ᶠ[𝓝 z] λ _=>if i=k then (1:O) else 0:=by
     filter_upwards [hζ_cs.isCompact.isClosed.isOpen_compl.mem_nhds λ hm => hz (h3 (Q6 (hζ_sub hm)))] with u hu
     simp[a,Q0 hu]
    exact contDiffAt_const.congr_of_eventuallyEq hq
 have hc_cd:z0 c:=by
  rw[z0i];intro z
  by_cases hz:z ∈ ψ.target
  · exact (hζ_cd.contDiffAt.mul (Qu (h6 z hz) (h4 z hz))).add (contDiffAt_const.sub hζ_cd.contDiffAt)
  · have hq:c =ᶠ[𝓝 z] λ _=>(1:O):=by
     filter_upwards [hζ_cs.isCompact.isClosed.isOpen_compl.mem_nhds λ hm => hz (h3 (Q6 (hζ_sub hm)))] with u hu
     simp[c,Q0 hu]
    exact contDiffAt_const.congr_of_eventuallyEq hq
 let S:Set (Q2 d × (Fin d->O)):=Metric.closedBall (wL d) (7/16:O) ×ˢ Metric.sphere (0:Fin d->O) 1;have he:IsCompact S:=(QY _ _).prod (isCompact_sphere _ _)
 have hl:S.Nonempty:=by
  let i0:Fin d:=⟨0,h9⟩;refine ⟨(wL d,xe i0),YI (by norm_num),?_⟩;rw[J7,KR,Pi.norm_def];have hle:(Finset.univ.sup λ k:Fin d=>‖xe i0 k‖₊)<=1:=Finset.sup_le λ k _=>by by_cases hk:k=i0 <;> simp[xe,hk]
  have hge:(1:ℝ≥0)<=Finset.univ.sup λ k:Fin d=>‖xe i0 k‖₊:=by
   have h0:(1:ℝ≥0)<=‖xe i0 i0‖₊:=by
    change (1:ℝ≥0)<=‖(Pi.single i0 (1:O):Fin d->O) i0‖₊;rw[Pi.single_eq_same];simp
   exact h0.trans (YR (f:=λ k:Fin d=>‖xe i0 k‖₊) (Qh i0))
  have heq:Finset.univ.sup (λ k:Fin d=>‖xe i0 k‖₊)=(1:ℝ≥0):=Xw hle hge;exact congrArg (λ r:ℝ≥0=>(r:O)) heq
 let Q:Q2 d × (Fin d->O)->O:=λ p=>∑ i:Fin d,∑ k:Fin d,h8 i k p.1*p.2 i*p.2 k
 have hd:Wk Q S:=λ p hp =>
  ContinuousAt.continuousWithinAt <|
   QK _ λ i _=>QK _ λ k _ => ((((Qu (h6 p.1 (h3 hp.1)) (h4 p.1 (h3 hp.1))).continuousAt.mul (KG (h6 p.1 (h3 hp.1)) (h4 p.1 (h3 hp.1)) i k).continuousAt).comp continuousAt_fst).mul ((KT i).continuousAt.comp Jf)).mul ((KT k).continuousAt.comp Jf)
 obtain ⟨p₀,hp₀,hs⟩:=he.exists_isMinOn hl hd
 have hg:0 < Q p₀:=by
  have hG:=ZR (h4 p₀.1 (h3 hp₀.1))
  have ho:(metricMatrix (embed ∘ ψ.symm) p₀.1)⁻¹.PosDef:=by
   rw[Matrix.posDef_iff_dotProduct_mulVec];refine ⟨by rw[Matrix.IsHermitian,WU,hG.isHermitian.eq],λ v hv=>?_⟩;let w:=(metricMatrix (embed ∘ ψ.symm) p₀.1)⁻¹.mulVec v;have hx:(metricMatrix (embed ∘ ψ.symm) p₀.1).mulVec w=v:=by dsimp[w];rw[ZM,Zn _ (isUnit_iff_ne_zero.mpr (KX hG.det_pos)),J8]
   have hw:w ≠ 0:=λ h0=>hv (by rw[<-hx,h0,Matrix.mulVec_zero]);have hp:=(Matrix.posDef_iff_dotProduct_mulVec.mp hG).2 hw;simp only[Yb] at hp ⊢;rwa[dotProduct_comm,hx] at hp
  have hne:p₀.2 ≠ 0:=λ h0=>by have:=Metric.mem_sphere.mp hp₀.2;simp[h0] at this
  have hc:=(Matrix.posDef_iff_dotProduct_mulVec.mp ho).2 hne;simp only[Yb] at hc
  have ht:Q p₀=volumeDensity (embed ∘ ψ.symm) p₀.1*(p₀.2 ⬝ᵥ (metricMatrix (embed ∘ ψ.symm) p₀.1)⁻¹.mulVec p₀.2):=by
   simp only[Q,h8,dotProduct,Matrix.mulVec,Ql];exact Qf rfl λ i _=>Qf rfl λ k _=>by ring
  rw[ht];exact mul_pos (KY (h4 p₀.1 (h3 hp₀.1))) hc
 let h5:O:=Q p₀/(d:O);have hb:0 < h5:=XM hg (Nat.cast_pos.mpr h9)
 have h7:∀ z ∈ Metric.closedBall (wL d) (7/16:O),∀ ξ:Fin d->O,h5*∑ i:Fin d,(ξ i)^2 ≤ Q (z,ξ):=λ z hz ξ=>by
  by_cases hξ:ξ=0
  · simp[hξ,Q]
  · have ha:0 < ‖ξ‖:=norm_pos_iff.mpr hξ
    let ξ':Fin d->O:=(‖ξ‖⁻¹) • ξ;have hj:Q p₀ <= Q (z,ξ'):=hs ⟨hz,by rw[J7,KR,norm_smul,Qn (inv_nonneg.mpr ha.le),inv_mul_cancel₀ ha.ne']⟩
    have hr:Q (z,ξ)=‖ξ‖^2*Q (z,ξ'):=by
     dsimp only[Q,ξ'];simp_rw[Ql];refine yp rfl λ i _=>yp rfl λ k _=>?_;have h1:(‖ξ‖⁻¹ • ξ) i=‖ξ‖⁻¹*ξ i:=rfl;have h2:(‖ξ‖⁻¹ • ξ) k=‖ξ‖⁻¹*ξ k:=rfl;rw[h1,h2];field_simp [ha.ne']
    have hf:∑ i:Fin d,(ξ i)^2 ≤ (d:O)*‖ξ‖^2:=by
     calc ∑ i:Fin d,(ξ i)^2 ≤ ∑ _i:Fin d,‖ξ‖^2:=yq λ i _=>by
           have:=Xa ξ i;rw[QJ] at this
           simpa[KF] using Xj (by linarith [QI (ξ i)]) this
       _=(d:O)*‖ξ‖^2:=by simp
    calc h5*∑ i:Fin d,(ξ i)^2 ≤ h5*((d:O)*‖ξ‖^2):=j6 hf hb.le
      _ = ‖ξ‖^2*Q p₀:=by dsimp[h5];field_simp [KX (Nat.cast_pos.mpr h9)]
      _<=‖ξ‖^2*Q (z,ξ'):=j6 hj (Q4 _)
      _=Q (z,ξ):=hr.symm
 let lam:O:=min h5 1
 refine ⟨⟨a,c,lam,lt_min hb Yy,ha_cd,hc_cd,λ z hz ξ=>by
  have hh:∑ i:Fin d,∑ k:Fin d,a i k z*ξ i*ξ k =
   W z*Q (z,ξ)+(1 - W z)*∑ i:Fin d,(ξ i)^2:=by
   dsimp[a,Q];have h1:∀ i k:Fin d,(W z*h8 i k z+(1 - W z)*(if i=k then 1 else 0))*ξ i*ξ k =
    W z*(h8 i k z*ξ i*ξ k)+(1 - W z)*(if i=k then (ξ i)^2 else 0):=λ i k=>by
    by_cases hik:i=k <;> simp[hik] <;> ring
   simp_rw[h1,Qz,<-Ql];simp
  rw[hh];have hy:0 ≤ ∑ i:Fin d,(ξ i)^2:=yr λ _ _=>Q4 _
  calc lam*∑ i:Fin d,(ξ i)^2
      = W z*(lam*∑ i:Fin d,(ξ i)^2)+(1 - W z)*(lam*∑ i:Fin d,(ξ i)^2):=by ring
    _ ≤ W z*Q (z,ξ)+(1 - W z)*∑ i:Fin d,(ξ i)^2:=KM (Q3 ((Q8 (Yr _ _) hy).trans (h7 z (Q6 hz) ξ)) (hζ_bdd z).1) (Q3 (Kk hy (Yd _ _)) (by linarith [(hζ_bdd z).2]))⟩,
  h5,hb,λ z hz=>⟨λ i k=>by simp[a,h8,hζ_one z hz],by simp[c,hi,hζ_one z hz]⟩,
  λ z hz ξ=>(h7 z hz ξ).trans_eq (by simp only[Q,h8,Ql];exact Qf rfl λ i _=>Qf rfl λ k _=>by ring)⟩
lemma qH {d e:ℕ}{M:Type} [Zt M][T2Space M][Zs M][Zk M][ChartedSpace (Q2 d) M][IsManifold (𝓘(O,Q2 d)) Z8 M][Zm M][Zb M] {embed:M->Ambient e}(h4:Z7 d embed) {μ:Measure M} [IsFiniteMeasure μ] (hf:Kc (d:=d) embed μ)
 {ψ:OpenPartialHomeomorph M (Q2 d)}(hψ:ψ ∈ Z6 d M) (hψ_tgt:ψ.target=Metric.ball (wL d) (1/2:O))
 {L:U2 d (7/16:O)}(h7:∀ z ∈ Metric.closedBall (wL d) (13/32:O),(∀ i k:Fin d,L.a i k z=volumeDensity (embed ∘ ψ.symm) z*((metricMatrix (embed ∘ ψ.symm) z)⁻¹) i k) ∧
  L.c z=volumeDensity (embed ∘ ψ.symm) z)
 {θ φ:Q2 d->O}(hθ_one:∀ z ∈ Metric.closedBall (wL d) (13/32:O),θ z=1) (hφ_cd:ContDiff O Z8 φ) (hφ_cs:Q1 φ) (hφ_sub:tsupport φ ⊆ Metric.ball (wL d) (3/8:O)) (u f:U1 (d:=d) embed μ) :
 let φM:U1 (d:=d) embed μ:=⟨xp ψ φ,(wc hψ hφ_cd hφ_cs (hφ_sub.trans (by rw[hψ_tgt];exact Qs (by norm_num)))).1⟩;let w:Q2 d->O:=λ z=>by classical exact if z ∈ ψ.target then θ z*u.fn (ψ.symm z) else 0
 let g:Q2 d->O:=λ z=>by classical exact if z ∈ ψ.target then θ z*volumeDensity (embed ∘ ψ.symm) z*f.fn (ψ.symm z) else 0
 wE L g w φ=U1.h1Inner u φM - ∫ x,f.fn x*φM.fn x ∂μ:=by
 classical
 intro φM w g;have hφ_ts:tsupport φM.fn ⊆ ψ.source:=(wc hψ hφ_cd hφ_cs (hφ_sub.trans (by rw[hψ_tgt];exact Qs (by norm_num)))).2;have h2:∀ (h:M->O),tsupport (λ x=>h x*φM.fn x) ⊆ ψ.source:=λ _=>(Qq λ x hx=>by by_contra hn;exact hx (by simp[Za hn])).trans hφ_ts
 have h1:U1.h1Inner u φM - ∫ x,f.fn x*φM.fn x ∂μ =
  ∫ x,(wZ (d:=d) embed u.fn φM.fn x+u.fn x*φM.fn x-f.fn x*φM.fn x) ∂μ:=by
  unfold U1.h1Inner;rw[kF h4 hf u.smooth φM.smooth];have hk:Integrable (λ x=>u.fn x*φM.fn x) μ:=zg (u.smooth.continuous.mul φM.smooth.continuous);have hl:Integrable (λ x=>wZ (d:=d) embed u.fn φM.fn x) μ:=zg (Wm h4 u.smooth φM.smooth);have hi3:Integrable (λ x=>f.fn x*φM.fn x) μ:=zg (f.smooth.continuous.mul φM.smooth.continuous);have h6:∫ x,u.fn x*φM.fn x ∂μ+∫ x,wZ (d:=d) embed u.fn φM.fn x ∂μ =
   ∫ x,(u.fn x*φM.fn x+wZ (d:=d) embed u.fn φM.fn x) ∂μ:=(Qy hk hl).symm
  rw[h6,<-integral_sub (f:=λ x=>u.fn x*φM.fn x+wZ (d:=d) embed u.fn φM.fn x) (g:=λ x=>f.fn x*φM.fn x) (hk.add hl) hi3];exact Qb (Qd _ λ x=>by dsimp only;ring)
 have h5:tsupport (λ x=>wZ (d:=d) embed u.fn φM.fn x) ⊆ ψ.source:=
  (QD (λ x hx=>by
   by_contra hn;apply hx
   have ha:φM.fn =ᶠ[𝓝 x] 0:=by
    filter_upwards [(zd φM.fn).isOpen_compl.mem_nhds hn] with y hy;exact j5 hy
   have hb:φM.fn ∘ (chartAt (Q2 d) x).symm =ᶠ[𝓝 ((chartAt (Q2 d) x) x)] 0:=by
    have hc:=(chartAt (Q2 d) x).continuousOn_symm.continuousAt
     ((chartAt (Q2 d) x).open_target.mem_nhds ((chartAt (Q2 d) x).map_source (Qv _ x)))
    have he:(chartAt (Q2 d) x).symm ((chartAt (Q2 d) x) x)=x:=(chartAt (Q2 d) x).left_inv (Qv _ x);exact (hc.tendsto.mono_right (by rw[he])).eventually ha
   simp[wZ,hb.fderiv_eq]) (isClosed_tsupport φM.fn)).trans hφ_ts
 have h9:=q4 h4 hf hψ
  (((Wm h4 u.smooth φM.smooth).add (u.smooth.continuous.mul φM.smooth.continuous)).sub (f.smooth.continuous.mul φM.smooth.continuous)) ((Qq (Ww _ _)).trans (by rw[WE];exact WP ((Qq (ZN _ _)).trans (by rw[WE];exact WP h5 (h2 u.fn))) (h2 f.fn)))
 rw[h1];have hh:(∫ x,(wZ (d:=d) embed u.fn φM.fn x+u.fn x*φM.fn x-f.fn x*φM.fn x) ∂μ) =
  ∫ z:Q2 d,Set.indicator ψ.target ((λ x=>wZ (d:=d) embed u.fn φM.fn x+u.fn x*φM.fn x-f.fn x*φM.fn x) ∘ ψ.symm) z*volumeDensity (embed ∘ ψ.symm) z:=h9
 rw[hh];unfold wE;refine Qb (Qd _ λ z=>?_)
 by_cases hz:z ∈ tsupport φ
 · have hi:=hφ_sub hz
   have h3:z ∈ ψ.target:=by rw[hψ_tgt];exact xy hi
   have hj:z ∈ Metric.closedBall (wL d) (13/32:O):=Q6 (xy hi);have hφ_eq:φM.fn (ψ.symm z)=φ z:=by simp[φM,xp,ψ.map_target h3,ψ.right_inv h3]
   have h8:∀ i:Fin d,fderiv O w z (xe i)=fderiv O (u.fn ∘ ψ.symm) z (xe i):=λ i=>by
    have ha:w =ᶠ[𝓝 z] u.fn ∘ ψ.symm:=by
     filter_upwards [Metric.isOpen_ball.mem_nhds (Qs (by norm_num:(3/8:O)<=13/32) hi)] with y hy
     simp[w,show y ∈ ψ.target by rw[hψ_tgt];exact xy hy,hθ_one y (Q6 hy)]
    rw[ha.fderiv_eq]
   have hfd_φ:∀ k:Fin d,fderiv O (φM.fn ∘ ψ.symm) z (xe k)=fderiv O φ z (xe k):=λ k=>by
    have ha:φM.fn ∘ ψ.symm =ᶠ[𝓝 z] φ:=by
     filter_upwards [ψ.open_target.mem_nhds h3] with y hy;simp[φM,xp,ψ.map_target hy,ψ.right_inv hy]
    rw[ha.fderiv_eq]
   have h0:=grad_inner_chart_invariant h4 (kM (ψ.symm z)) hψ u.smooth φM.smooth (Qv _ (ψ.symm z)) (ψ.map_target h3);rw[ψ.right_inv h3] at h0;simp only[Set.indicator_of_mem h3,Function.comp_apply,hφ_eq,w,g,if_pos h3,hθ_one z hj,QW,(h7 z hj).1,(h7 z hj).2,h8,hfd_φ];unfold wZ;rw[h0];simp only[h8,hfd_φ,Xg,sub_mul,Qr,Ql,xe,coordinateVector];refine congrArg₂ (· - ·) (congrArg₂ (·+·) (Qf rfl λ i _=>Qf rfl λ k _=>by ring) (by ring)) (by ring)
 · have hφ0:φ z=0:=j5 hz
   have hd:∀ k,fderiv O φ z (xe k)=0:=λ k=>by
    have:fderiv O φ z=0:=j5 λ hm=>hz (QU O hm)
    simp[this]
   by_cases h3:z ∈ ψ.target
   · have hφM0:φM.fn (ψ.symm z)=0:=by simp[φM,xp,ψ.map_target h3,ψ.right_inv h3,hφ0]
     have hg:wZ (d:=d) embed u.fn φM.fn (ψ.symm z)=0:=by
      have ha:φM.fn ∘ ψ.symm =ᶠ[𝓝 z] 0:=by
       filter_upwards [(zd φ).isOpen_compl.mem_nhds hz,ψ.open_target.mem_nhds h3] with y hy hyt
       simp[φM,xp,ψ.map_target hyt,ψ.right_inv hyt,Q0 hy]
      have h0:=grad_inner_chart_invariant h4 (kM (ψ.symm z)) hψ u.smooth φM.smooth (Qv _ (ψ.symm z)) (ψ.map_target h3);rw[ψ.right_inv h3] at h0;unfold wZ;rw[h0];simp[ha.fderiv_eq]
     simp[h3,hφ0,hφM0,hg,hd]
   · simp[h3,hφ0,hd]
end
noncomputable section
lemma qD {d m:ℕ}:∀ {s:ℕ},d+m ≤ s -> ∀ c:xB d,ContDiff O m (x1 d s c):=by
 induction m with
 | zero=>intro s hds c;exact (contDiff_zero (𝕜:=O)).mpr (k5 d s (by omega) c)
 | succ m ih =>
   intro s hds c;let pr:Fin d->StrongDual O (xH d):=λ j => ContinuousLinearMap.proj (R:=O) (φ:=λ _:Fin d=>O) j;rw[show ((m+1:ℕ):WithTop ℕ∞)=(m:ℕ)+1 by norm_cast,XE];refine ⟨λ z=>(qU d s (by omega) c z).differentiableAt,by simp,?_⟩
   have h0:fderiv O (x1 d s c)=λ z =>
    ∑ j:Fin d,(pr j).smulRight (x1 d (s-1) (wQ j c) z):=by
    funext z;rw[(qU d s (by omega) c z).fderiv];ext v;simp[pr,W2]
   rw[h0];exact KV λ j _ => (Wg O (xH d) X (pr j)).contDiff.comp (ih (by omega) (wQ j c))
lemma qp {d:ℕ}{K:Set (xH d)}(h0:IsCompact K) (h4:K ⊆ x9 d) {f:ℕ -> xH d->O}{ε:ℕ -> O}{uw:xL d->X}(h3:∀ N,z0 (f N)) (hf:∀ N,Q1 (f N)) (he:∀ N,tsupport (f N) ⊆ K) (hu:∀ n,Tendsto (λ N=>xm (f N) n) atTop (𝓝 (uw n))) (ho:∀ N M,xI 1 (xm (λ z=>f N z-f M z)) ≤ (ε N+ε M)^2) (hε_lim:Tendsto ε atTop (𝓝 0)) (hw:∀ s:ℕ,Summable (λ n:xL d=>xi n^s*‖uw n‖^2)):∃ v:xH d->O,z0 v ∧ Q1 v ∧ tsupport v ⊆ K ∧ (∀ n,xm v n=uw n) ∧ (∀ N,∫ z,(f N z-v z)^2 ≤ ε N^2):=by
 let mkC:∀ s:ℕ,xB d:=λ s =>
  ⟨λ n=>((Real.sqrt (xi n)^s:O):X)*uw n,(memℓp_gen_iff (by norm_num:(0:O) < (2:ENNReal).toReal)).mpr <| by
    simpa using (hw s).congr λ n=>by rw[Km (Qm _),QG,<-Kh,Kr s 2,Kh,Qj (wF n).le]⟩
 let g:xH d->X:=x1 d d (mkC d)
 have hB:∀ s:ℕ,x1 d s (mkC s)=g:=λ s=>by
  funext z;unfold g x1;refine QV λ n=>?_;change ((Z9 (xi n))⁻¹^s:X)*(((Z9 (xi n)^s:O):X)*uw n)*_=((Z9 (xi n))⁻¹^d:X)*(((Z9 (xi n)^d:O):X)*uw n)*_;have hc:∀ k:ℕ,((Z9 (xi n))⁻¹^k:X)*((Z9 (xi n)^k:O):X)=1:=λ k=>by push_cast;rw[<-QG,inv_mul_cancel₀ (by exact_mod_cast (kE n).ne'),XY]
  rw[<-QF,hc s,QW,<-QF,hc d,QW]
 have h5:ContDiff O Z8 g:=by
  rw[contDiff_infty];intro m;rw[<-hB (d+m)];exact qD Xz (mkC (d+m))
 have hi:∀ n:xL d,uw (-n)=starRingEnd X (uw n):=λ n => W4 (hu (-n)) (((Complex.continuous_conj.tendsto _).comp (hu n)).congr λ N=>by exact (kG (f N) n).symm)
 have ha:∀ z:xH d,((g z).re:X)=g z:=λ z=>by
  have hF:∀ n:xL d,((Z9 (xi n))⁻¹^d:X)*(mkC d n)*wU n z=uw n*wU n z:=λ n=>by
   change ((Z9 (xi n))⁻¹^d:X)*(((Z9 (xi n)^d:O):X)*uw n)*_=_;rw[<-QF,show ((Real.sqrt (xi n))⁻¹^d:X)*((Real.sqrt (xi n)^d:O):X)=1 by push_cast;rw[<-QG,inv_mul_cancel₀ (by exact_mod_cast (kE n).ne'),XY],QW]
  have hA:starRingEnd X (g z)=g z:=by
   unfold g x1;simp_rw[hF];rw[Complex.conj_tsum]
   have h1:∀ n:xL d,starRingEnd X (uw n*wU n z)=uw (-n)*wU (-n) z:=λ n=>by
    rw[YA,<-hi n];congr 1;unfold wU;rw[<-Complex.exp_conj];congr 1;simp only[YA,Jd,Xe,YJ,Yf,map_intCast,Pi.neg_apply,Int.cast_neg];rw[show (∑ x:Fin d,(n x:X)*(z x:X))=-(∑ x:Fin d,(-(n x:X))*(z x:X)) by rw[<-KO];exact Qf rfl λ _ _=>by ring];ring
   simp_rw[h1];exact (Equiv.neg (xL d)).tsum_eq (λ n=>uw n*wU n z)
  exact Complex.conj_eq_iff_re.mp hA
 have hr:∀ n:xL d,xl g n=uw n:=λ n=>by
  have h:=kD d d Xz (mkC d) n;change xl g n=((Z9 (xi n))⁻¹^d:X)*(((Z9 (xi n)^d:O):X)*uw n) at h;rw[h,<-QF,show ((Real.sqrt (xi n))⁻¹^d:X)*((Real.sqrt (xi n)^d:O):X)=1 by push_cast;rw[<-QG,inv_mul_cancel₀ (by exact_mod_cast (kE n).ne'),XY],QW]
 have hd:∀ N M,xI 0 (xm (λ z=>f N z-f M z)) ≤ (ε N+ε M)^2:=λ N M => (wV (s₁:=0) (s₂:=1) (by omega) (qB 1 ((h3 N).sub (h3 M)) ((hf N).sub (hf M)) ((Qq (Ww _ _)).trans (by rw[WE];exact WP ((he N).trans h4) ((he M).trans h4))))).2.trans (ho N M)
 have h9:∀ N,∫ z in x4 d,(f N z-(g z).re)^2 ≤ ε N^2:=λ N=>by
  have hp:=(kO (f:=λ z=>((f N z-(g z).re:O):X))
   (Ze.comp ((h3 N).continuous.sub (Complex.continuous_re.comp h5.continuous)))).2
  have hq:∀ n:xL d,xm (λ z=>f N z-(g z).re) n =
   xm (f N) n-uw n:=λ n=>by
   have h8:IsCompact (closure (x4 d)):=by
    rw[x5];exact KZ λ _=>KH
   have hO:Continuous (wU (-n)):=by unfold wU;fun_prop
   unfold xm xl
   rw[show (λ z=>((f N z-(g z).re:O):X)*wU (-n) z) =
    λ z=>(f N z:X)*wU (-n) z-g z*wU (-n) z by funext z;rw[J2,ha z];ring]
   rw[integral_sub (f:=λ z=>(f N z:X)*wU (-n) z) (g:=λ z=>g z*wU (-n) z) (((Ze.comp (h3 N).continuous).mul hO).continuousOn.integrableOn_compact h8 |>.mono_set Qw) ((h5.continuous.mul hO).continuousOn.integrableOn_compact h8 |>.mono_set Qw)];exact congrArg (_ - ·) (hr n)
  have hbd:=(ku 0 h3 hf (λ M=>(he M).trans h4) hu hd hε_lim N).2
  have hJ:∫ z in x4 d,(f N z-(g z).re)^2=xI 0 (λ n=>xm (f N) n-uw n):=by
   unfold xI;simp only[X4,QW];simp_rw[<-hq];rw[hp];exact Qb (Qd _ λ z=>by dsimp only;rw[Qg,QJ,KF])
  rwa[hJ]
 have hb:∀ z ∈ x9 d,z ∉ K->(g z).re=0:=λ z hz hx=>by
  by_contra hne
  have hE:0 < |(g z).re|/2:=by positivity [abs_pos.mpr hne]
  have hD:IsOpen (x9 d ∩ Kᶜ ∩ {y | |(g z).re|/2 < |(g y).re|}):=((WD WI λ _ _=>Xl).inter h0.isClosed.isOpen_compl).inter (YT y9 (Complex.continuous_re.comp h5.continuous).abs);obtain ⟨r,hv,h7⟩:=Metric.isOpen_iff.mp hD z ⟨⟨hz,hx⟩,by dsimp;linarith [abs_pos.mpr hne]⟩;have hl:0 < (volume:Measure (xH d)) (Metric.ball z r):=Metric.measure_ball_pos volume z hv;have h6:(volume:Measure (xH d)) (Metric.ball z r) ≠ ⊤:=measure_ball_lt_top.ne
  have hlb:∀ N:ℕ,(|(g z).re|/2)^2*((volume:Measure (xH d)) (Metric.ball z r)).toReal ≤ ε N^2:=λ N=>by
   have h8:IsCompact (closure (x4 d)):=by
    rw[x5];exact KZ λ _=>KH
   have hh:Metric.ball z r ⊆ x4 d:=λ y hy k _=>Kx ((h7 hy).1.1 k trivial);have hg:IntegrableOn (λ y=>(f N y-(g y).re)^2) (x4 d):=((((h3 N).continuous.sub (Complex.continuous_re.comp h5.continuous)).pow 2).continuousOn.integrableOn_compact h8).mono_set Qw
   calc (|(g z).re|/2)^2*((volume:Measure (xH d)) (Metric.ball z r)).toReal
       = ∫ _y in Metric.ball z r,(|(g z).re|/2)^2:=by rw[setIntegral_const,smul_eq_mul,Kr];rfl
     _ <= ∫ y in Metric.ball z r,(f N y-(g y).re)^2:=
         ZQ (ZW (hs:=measure_ball_lt_top.ne)) (hg.mono_set hh)
           Metric.isOpen_ball.measurableSet λ y hy=>by
             have hy0:f N y=0:=j5 λ hm=>(h7 hy).1.2 (he N hm);rw[hy0,zero_sub,neg_sq];have h2:(|(g z).re|/2)^2 <= |(g y).re|^2:=pow_le_pow_left₀ hE.le (h7 hy).2.le 2
             rwa[KF] at h2
     _ <= ∫ y in x4 d,(f N y-(g y).re)^2:=setIntegral_mono_set hg (Qd _ λ _=>Q4 _) hh.eventuallyLE
     _ <= ε N^2:=h9 N
  exact (lt_irrefl (0:O)) (by
   have hc:0 < (|(g z).re|/2)^2*((volume:Measure (xH d)) (Metric.ball z r)).toReal:=mul_pos (sq_pos_of_pos hE) (ENNReal.toReal_pos hl.ne' h6);have hle0:(|(g z).re|/2)^2*((volume:Measure (xH d)) (Metric.ball z r)).toReal<=0:=ge_of_tendsto (by simpa using hε_lim.pow 2) (K5 hlb)
   linarith)
 let v:xH d->O:=λ z=>by classical exact if z ∈ x9 d then (g z).re else 0
 have hG:z0 v:=by
  classical
  rw[z0i];intro z
  by_cases hz:z ∈ x9 d
  · exact (Complex.reCLM.contDiff.comp h5).contDiffAt.congr_of_eventuallyEq (by
    filter_upwards [(WD WI λ _ _=>Xl).mem_nhds hz] with y hy;dsimp only[v];rw[if_pos hy];rfl)
  · have hx:z ∉ K:=λ hm=>hz (h4 hm)
    exact contDiffAt_const.congr_of_eventuallyEq (by
      filter_upwards [h0.isClosed.isOpen_compl.mem_nhds hx] with y hy
      dsimp only[v]
      by_cases hN:y ∈ x9 d
      · rw[if_pos hN,hb y hN hy]
      · rw[if_neg hN])
 have hk:tsupport v ⊆ K:=by
  classical
  exact QD (λ z hz=>by
   by_contra hn;apply hz;dsimp only[v]
   by_cases hH:z ∈ x9 d
   · rw[if_pos hH,hb z hH hn]
   · rw[if_neg hH]) h0.isClosed
 have ht:(λ z=>(v z:X)) =ᵐ[(volume:Measure (xH d)).restrict (x4 d)] g:=by
  classical
  have hC:(volume:Measure (xH d)) (x4 d \ x9 d)=0:=by
   have hM:x4 d \ x9 d ⊆ ⋃ j:Fin d,{z:xH d|z j=1}:=by
    intro z ⟨hz1,hz2⟩;simp only[x9,mem_univ_pi,Set.mem_Ioo,not_forall] at hz2;obtain ⟨j,hj⟩:=hz2;have h:=hz1 j trivial;exact mem_iUnion.mpr ⟨j,Xw h.2 (by by_contra hn;push_neg at hn;exact hj ⟨h.1,hn⟩)⟩
   refine Wq hM (ZS λ j=>?_);have hL:{z:xH d|z j=1}=(Set.univ.pi λ k:Fin d=>if k=j then ({1}:Set O) else Set.univ):=by ext z;simp[eq_comm]
   rw[hL];change (Measure.pi λ _:Fin d=>(volume:Measure O)) _=0;rw[MeasureTheory.Measure.pi_pi];exact Y1 (Qh j) (by simp)
  rw[Filter.EventuallyEq,ae_restrict_iff' (K1 λ _=>QM)];have hK:∀ᵐ z:xH d ∂volume,z ∉ x4 d \ x9 d:=by rw[ae_iff];exact Wq (λ z hz=>by push Not at hz;exact hz) hC
  filter_upwards [hK] with z hz hI
  have hH:z ∈ x9 d:=by by_contra hn;exact hz ⟨hI,hn⟩
  dsimp only[v];rw[if_pos hH,ha z]
 refine ⟨v,hG,Z2 h0 ((QH _).trans hk),hk,λ n=>?_,λ N=>?_⟩
 · rw[<-hr n];unfold xm xl
   exact Qb (ht.mono λ z hz=>by dsimp only at hz ⊢;rw[hz])
 · have heq:∫ z,(f N z-v z)^2=∫ z in x4 d,(f N z-(g z).re)^2:=by
    have h1:∫ z,(f N z-v z)^2=∫ z in x4 d,(f N z-v z)^2:=by
     rw[<-QC (K1 λ _=>QM)];refine Qb (Qd _ λ z=>?_)
     by_cases hI:z ∈ x4 d
     · simp[hI]
     · rw[Set.indicator_of_notMem hI]
       have hx:z ∉ K:=λ hm=>hI λ k _=>Kx (h4 hm k trivial);simp[Q0 λ hm=>hx (he N hm),Q0 λ hm=>hx (hk hm)]
    rw[h1];exact Qb (ht.mono λ z hz=>by dsimp only at hz ⊢;have:=congrArg Complex.re hz;simp at this;rw[this])
   rw[heq];exact h9 N
end
noncomputable section
abbrev xK {d K:ℕ}{M:Type} [Zt M][T2Space M][Zk M][ChartedSpace (Q2 d) M][IsManifold (𝓘(O,Q2 d)) Z8 M] {ψ:Fin K->OpenPartialHomeomorph M (Q2 d)}{ρ:Fin K->M->O}(hψ:∀ o,ψ o ∈ Z6 d M) (hρ_md:∀ o,Z5 d M (ρ o)) (hψ_tgt:∀ o,(ψ o).target=Metric.ball (wL d) (1/2:O)) (hρ_sub:∀ o,tsupport (ρ o) ⊆ (ψ o).symm '' Metric.ball (wL d) (1/4:O)) (o:Fin K) {f:M->O}(hf:Z5 d M f):=
 wf (hψ o) (hρ_md o) hf (by norm_num) (by norm_num) (hψ_tgt o) (hρ_sub o)
noncomputable abbrev xJ {d e K:ℕ}{M:Type} [Zt M][ChartedSpace (Q2 d) M] (embed:M->Ambient e) (ψ:Fin K->OpenPartialHomeomorph M (Q2 d)) (o:Fin K) (z:Q2 d):O:=volumeDensity (embed ∘ (ψ o).symm) z
lemma xG {d K:ℕ}{M:Type} [Zt M] {ψ:Fin K->OpenPartialHomeomorph M (Q2 d)}(hψ_tgt:∀ o,(ψ o).target=Metric.ball (wL d) (1/2:O)) (o:Fin K) {r:O}(hr:r ≤ 1/2:=by norm_num) :
 Metric.ball (wL d) r ⊆ (ψ o).target:=by
 rw[hψ_tgt o];exact Qs hr
lemma xC {d K:ℕ}{M:Type} [Zt M] {ψ:Fin K->OpenPartialHomeomorph M (Q2 d)}(hψ_tgt:∀ o,(ψ o).target=Metric.ball (wL d) (1/2:O)) (o:Fin K) {r:O}(hr:r < 1/2:=by norm_num) :
 Metric.closedBall (wL d) r ⊆ (ψ o).target:=by
 rw[hψ_tgt o];exact Kp hr
def wN {d K:ℕ}{M:Type} [Zt M] (ψ:Fin K->OpenPartialHomeomorph M (Q2 d)) (ρ:Fin K->M->O) (s:ℕ) (f:M->O):O:=∑ o:Fin K,xI s (xl (λ z=>(xx (ψ o) (ρ o) f z:X)))
lemma kb {d e:ℕ}{M:Type} [Zt M][T2Space M][Zs M][Zk M][ConnectedSpace M][ChartedSpace (Q2 d) M][IsManifold (𝓘(O,Q2 d)) Z8 M][Zm M][Zb M] {embed:M->Ambient e}(h5:Z7 d embed) {μ:Measure M} [IsFiniteMeasure μ] (h8:Kc (d:=d) embed μ) (u:U1 (d:=d) embed μ) :
 ∫ x,(u.fn x)^2 ∂μ <= ∫ x,(wM (d:=d) embed u.fn x)^2 ∂μ ∧U1.h1Inner u u <= ∫ x,(wM (d:=d) embed u.fn x)^2 ∂μ:=by
 let a:=wM (d:=d) embed u.fn;have h4:Continuous a:=(k4 h5 u.smooth).continuous;have ha:Integrable (λ x=>(u.fn x)^2) μ:=io_cs2 u.smooth.continuous;have hia:Integrable (λ x=>(a x)^2) μ:=io_cs2 h4;have h6:Integrable (λ x=>u.fn x*a x) μ:=zg (u.smooth.continuous.mul h4)
 have h9:(U1.h1Inner u u)^2<=(∫ x,(u.fn x)^2 ∂μ)*∫ x,(a x)^2 ∂μ:=by
  have h7:∀ t:O,0 ≤ t^2*∫ x,(u.fn x)^2 ∂μ+2*t*U1.h1Inner u u+∫ x,(a x)^2 ∂μ:=λ t=>by
   have h:=Qi (μ:=μ) (f:=λ x=>(t*u.fn x+a x)^2) λ x=>Q4 (t*u.fn x+a x)
   rw[show (λ x=>(t*u.fn x+a x)^2)=λ x=>(t^2*(u.fn x)^2+(2*t)*(u.fn x*a x))+(a x)^2 by funext x;ring,Qy (f:=λ x=>t^2*(u.fn x)^2+(2*t)*(u.fn x*a x)) ((ha.const_mul _).add (h6.const_mul _)) hia,
    Qy (f:=λ x=>t^2*(u.fn x)^2) (ha.const_mul _) (h6.const_mul _),Qa,Qa] at h
   exact h
  by_cases h0:∫ x,(u.fn x)^2 ∂μ=0
  · rw[h0,Kn];by_contra hp;push Not at hp
    have hne:U1.h1Inner u u ≠ 0:=λ h=>by simp[h] at hp
    have hq:=h7 (-((∫ x,(a x)^2 ∂μ)+1)/(2*U1.h1Inner u u));rw[h0,mul_zero,zero_add] at hq;have hs:2*(-((∫ x,(a x)^2 ∂μ)+1)/(2*U1.h1Inner u u))*U1.h1Inner u u=-((∫ x,(a x)^2 ∂μ)+1):=by field_simp [hne]
    rw[hs] at hq;linarith
  · have hp:0 < ∫ x,(u.fn x)^2 ∂μ:=YD (Qi λ _=>Q4 _) (Ne.symm h0)
    have hq:=h7 (-(U1.h1Inner u u)/∫ x,(u.fn x)^2 ∂μ);have hm:=j6 hq hp.le;have hs:(∫ x,(u.fn x)^2 ∂μ)*((-(U1.h1Inner u u)/∫ x,(u.fn x)^2 ∂μ)^2*∫ x,(u.fn x)^2 ∂μ +2*(-(U1.h1Inner u u)/∫ x,(u.fn x)^2 ∂μ)*U1.h1Inner u u+∫ x,(a x)^2 ∂μ) =
     (∫ x,(u.fn x)^2 ∂μ)*(∫ x,(a x)^2 ∂μ)-(U1.h1Inner u u)^2:=by field_simp [hp.ne'];ring
    linarith only [hm,hs]
 have hc:∫ x,(u.fn x)^2 ∂μ <= U1.h1Inner u u:=kc h5 h8 u.smooth;have h3:=Qi (μ:=μ) (f:=λ x=>(u.fn x)^2) λ x=>Q4 (u.fn x);have h2:=Qi (μ:=μ) (f:=λ x=>(a x)^2) λ x=>Q4 (a x)
 have hb:∫ x,(u.fn x)^2 ∂μ <= ∫ x,(a x)^2 ∂μ:=by
  have h1:(∫ x,(u.fn x)^2 ∂μ)^2<=(U1.h1Inner u u)^2:=by nlinarith only [hc,h3]
  nlinarith only [h9,h1,h3,h2]
 exact ⟨hb,by
  have h1:(U1.h1Inner u u)^2<=(∫ x,(a x)^2 ∂μ)^2:=by nlinarith only [h9,hb,h2]
  have h7:0<=U1.h1Inner u u:=h3.trans hc
  nlinarith only [h1,h7,h2]⟩
lemma qs {d e:ℕ}{M:Type} [Zt M][T2Space M][Zs M][Zk M][ConnectedSpace M][ChartedSpace (Q2 d) M][IsManifold (𝓘(O,Q2 d)) Z8 M][Zm M][Zb M] {embed:M->Ambient e}(h0:Z7 d embed) {μ:Measure M} [IsFiniteMeasure μ] (h1:Kc (d:=d) embed μ)
 {m j:ℕ}(hmj:m<=j) (u:U1 (d:=d) embed μ) :
 ∫ x,((wM (d:=d) embed)^[m] u.fn x)^2 ∂μ ≤
  ∫ x,((wM (d:=d) embed)^[j] u.fn x)^2 ∂μ:=by
 induction hmj with
 | refl=>exact Xz
 | @step k _ ih =>
   refine ih.trans ?_;rw[Wo];exact (kb h0 h1 ⟨(wM (d:=d) embed)^[k] u.fn,qj h0 k u.smooth⟩).1
lemma x3 {d K:ℕ}{M:Type} [Zt M][ChartedSpace (Q2 d) M] {ψ:Fin K->OpenPartialHomeomorph M (Q2 d)}{ρ:Fin K->M->O}(hρ_sum:∀ x,∑ o:Fin K,ρ o x=1) (hρ_src:∀ o,tsupport (ρ o) ⊆ (ψ o).source) (v:M->O) (x:M):(v x)^2 ≤ (K:O)*∑ o:Fin K,(xp (ψ o) (xx (ψ o) (ρ o) v) x)^2:=by
 classical
 have h0:v x=∑ o:Fin K,xp (ψ o) (xx (ψ o) (ρ o) v) x:=by
  have ht:∀ o,xp (ψ o) (xx (ψ o) (ρ o) v) x=ρ o x*v x:=λ o=>by
   by_cases h1:x ∈ (ψ o).source
   · simp[xp,xx,h1,(ψ o).map_source h1,(ψ o).left_inv h1]
   · simp[xp,xx,h1,Q0 λ hm=>h1 (hρ_src o hm)]
  simp_rw[ht,<-Qr,hρ_sum x,QW]
 rw[h0];simpa using KU (Finset.univ:Finset (Fin K)) (λ _=>(1:O)) (λ o=>xp (ψ o) (xx (ψ o) (ρ o) v) x)
open Classical in
lemma kT {d e K:ℕ}{M:Type} [Zt M][T2Space M][Zs M][Zk M][ConnectedSpace M][ChartedSpace (Q2 d) M][IsManifold (𝓘(O,Q2 d)) Z8 M][Zm M][Zb M] {embed:M->Ambient e}(h7:Z7 d embed) {μ:Measure M} [IsFiniteMeasure μ] (h8:Kc (d:=d) embed μ)
 {ψ:Fin K->OpenPartialHomeomorph M (Q2 d)}(hψ:∀ o,ψ o ∈ Z6 d M) (hψ_tgt:∀ o,(ψ o).target=Metric.ball (wL d) (1/2:O))
 {ζb:Q2 d->O}{χ:Fin K->Q2 d->O}(hχ_info:∀ o,z0 (χ o) ∧ Q1 (χ o) ∧ tsupport (χ o) ⊆ Metric.ball (wL d) (1/4:O) ∧ ∀ z,0 ≤ χ o z ∧ χ o z ≤ 1) (hζb_one:∀ z ∈ Metric.closedBall (wL d) (1/4:O),ζb z=1) (o:Fin K) {p v:Q2 d->O}{h:M->O}(hp_c:Continuous p) (hv_c:Continuous v) (h0:Continuous h) (h5:tsupport p ⊆ tsupport (χ o)) (h6:tsupport v ⊆ tsupport (χ o)) (h1:Z5 d M (xp (ψ o) p) ∧ tsupport (xp (ψ o) p) ⊆ (ψ o).source) (h2:Z5 d M (xp (ψ o) v) ∧ tsupport (xp (ψ o) v) ⊆ (ψ o).source) :
 ∫ x,xp (ψ o) p x*h x ∂μ - ∫ x,xp (ψ o) v x*h x ∂μ =
  ∫ z,(p z-v z)*(if z ∈ (ψ o).target then ζb z*h ((ψ o).symm z)*xJ embed ψ o z else 0):=by
 have h3:tsupport (λ x=>xp (ψ o) p x*h x-xp (ψ o) v x*h x) ⊆ (ψ o).source:=
  (Qq (Ww _ _)).trans <| by
   rw[WE];exact WP ((Qq λ x hx=>by by_contra hn;exact hx (by simp[Za hn])).trans h1.2) ((Qq λ x hx=>by by_contra hn;exact hx (by simp[Za hn])).trans h2.2)
 rw[<-integral_sub (f:=λ x=>xp (ψ o) p x*h x) (g:=λ x=>xp (ψ o) v x*h x) ((h1.1.continuous.mul h0).integrable_of_hasCompactSupport (Z1 _)) ((h2.1.continuous.mul h0).integrable_of_hasCompactSupport (Z1 _))]
 exact (q4 h7 h8 (hψ o) (g:=λ x=>xp (ψ o) p x*h x-xp (ψ o) v x*h x) ((h1.1.continuous.mul h0).sub (h2.1.continuous.mul h0)) h3).trans (by
  refine Qb (Qd _ λ z=>?_)
  by_cases hz:z ∈ tsupport (χ o)
  · have hb:=(hχ_info o).2.2.1 hz
    have h4:z ∈ (ψ o).target:=by rw[hψ_tgt o];exact xy hb
    simp only[Set.indicator_of_mem h4,Function.comp_apply,if_pos h4,hζb_one z (Q6 hb),QW,xp,(ψ o).map_target h4,(ψ o).right_inv h4,if_true];ring
  · have h9:p z=0:=j5 λ hm=>hz (h5 hm)
    have ha:v z=0:=j5 λ hm=>hz (h6 hm)
    by_cases h4:z ∈ (ψ o).target
    · simp[Set.indicator_of_mem h4,h9,ha,xp,(ψ o).map_target h4,(ψ o).right_inv h4]
    · simp[Set.indicator_of_notMem h4,h9,ha])
open Classical in
lemma wk {d e K:ℕ}{M:Type}
 [Zt M][T2Space M][Zs M][Zk M][ConnectedSpace M]
 [ChartedSpace (Q2 d) M][IsManifold (𝓘(O,Q2 d)) Z8 M]
 {embed:M->Ambient e}(h0:Z7 d embed)
 {ψ:Fin K->OpenPartialHomeomorph M (Q2 d)}(hψ:∀ o,ψ o ∈ Z6 d M)
 {ζb:Q2 d->O}(hζb_cd:ContDiff O Z8 ζb) (hζb_cs:Q1 ζb) (hζb_tgt:∀ o,tsupport ζb ⊆ (ψ o).target)
 {h:M->O}(h2:Continuous h) (o:Fin K) :
 let gv:Q2 d->O:=λ z=>if z ∈ (ψ o).target then ζb z*h ((ψ o).symm z)*xJ embed ψ o z else 0
 Continuous gv ∧ Q1 gv:=by
 intro gv;refine ⟨?_,Z2 hζb_cs.isCompact λ z hz=>by by_contra hn;exact hz (by simp[gv,Q0 hn])⟩
 rw[Ki];intro z
 by_cases h1:z ∈ (ψ o).target
 · exact ((hζb_cd.continuous.continuousAt.mul (h2.continuousAt.comp ((ψ o).continuousOn_symm.continuousAt ((ψ o).open_target.mem_nhds h1)))).mul (Qu (Q9 (hψ o) h0.contMDiff h1) (Qc h0 (hψ o) h1)).continuousAt).congr (by
   filter_upwards [(ψ o).open_target.mem_nhds h1] with y hy;simp[gv,hy])
 · exact (W8 (y:=(0:O))).congr (by
    filter_upwards [hζb_cs.isCompact.isClosed.isOpen_compl.mem_nhds λ hm=>h1 (hζb_tgt o hm)] with y hy
    by_cases h3:y ∈ (ψ o).target
    · simp[gv,h3,Q0 hy]
    · simp[gv,h3])
section
open Classical
variable {d e K:ℕ}{M:Type}
 [Zt M][T2Space M][Zs M][Zk M][ConnectedSpace M]
 [ChartedSpace (Q2 d) M][IsManifold (𝓘(O,Q2 d)) Z8 M]
 [Zm M][Zb M]
 {embed:M->Ambient e}(hemb:Z7 d embed)
 {μ:Measure M} [IsFiniteMeasure μ] (hvol:Kc (d:=d) embed μ)
 {ψ:Fin K->OpenPartialHomeomorph M (Q2 d)}{ρ:Fin K->M->O}(hψ:∀ o,ψ o ∈ Z6 d M) (hψ_tgt:∀ o,(ψ o).target=Metric.ball (wL d) (1/2:O))
include hemb hvol hψ hψ_tgt
lemma kS (hρ_md:∀ o,Z5 d M (ρ o)) (hρ_sub:∀ o,tsupport (ρ o) ⊆ (ψ o).symm '' Metric.ball (wL d) (1/4:O)) {v1:Fin K->O}(h2:∀ o,∀ z ∈ Metric.closedBall (wL d) (7/16:O),xJ embed ψ o z ≤ v1 o) {v:M->O}(hv:Z5 d M v) (o:Fin K) (h0:tsupport (xx (ψ o) (ρ o) v) ⊆ Metric.ball (wL d) (1/4:O)):∫ x,(xp (ψ o) (xx (ψ o) (ρ o) v) x)^2 ∂μ ≤ v1 o*xI 0 (xl (λ z=>(xx (ψ o) (ρ o) v z:X))):=by
 classical
 have h3:=xK hψ hρ_md hψ_tgt hρ_sub o hv;have h5:Continuous (xp (ψ o) (xx (ψ o) (ρ o) v)):=(wc (hψ o) h3.1 h3.2.1 (h0.trans (xG hψ_tgt o))).1.continuous;have h4:tsupport (λ x=>(xp (ψ o) (xx (ψ o) (ρ o) v) x)^2) ⊆ (ψ o).source:=(Qq λ x hx=>by by_contra hn;exact hx (by simp[Za hn])).trans (wc (hψ o) h3.1 h3.2.1 (h0.trans (xG hψ_tgt o))).2
 rw[q4 hemb hvol (hψ o) (g:=λ x=>(xp (ψ o) (xx (ψ o) (ρ o) v) x)^2) (h5.pow 2) h4,qO h3.1.continuous h3.2.2,<-Qa]
 refine QA (Qd _ λ z=>by
  by_cases h1:z ∈ (ψ o).target
  · simp[h1];exact Q5 (Q4 _) (KY (Qc hemb (hψ o) h1)).le
  · simp[h1]) (((h3.1.continuous.pow 2).integrable_of_hasCompactSupport (Z2 h3.2.1.isCompact λ z hz=>by by_contra hn;exact (Function.mem_support.mp hz) (by change xx (ψ o) (ρ o) v z^2=0;rw[Q0 hn];ring))).const_mul _) (Qd _ λ z=>by
   by_cases hz:z ∈ tsupport (xx (ψ o) (ρ o) v)
   · have h1:z ∈ (ψ o).target:=by rw[hψ_tgt o];exact xy (h0 hz)
     simp only[Set.indicator_of_mem h1,Function.comp_apply,xp,(ψ o).map_target h1,(ψ o).right_inv h1,if_true];rw[Kr (v1 o)];exact j6 (h2 o z (Q6 (xy (h0 hz)))) (Q4 _)
   · by_cases h1:z ∈ (ψ o).target
     · have hp0:xp (ψ o) (xx (ψ o) (ρ o) v) ((ψ o).symm z)=0:=by
        simp[xp,(ψ o).map_target h1,(ψ o).right_inv h1,Q0 hz]
       simp[Set.indicator_of_mem h1,hp0,Q0 hz]
     · simp[Set.indicator_of_notMem h1,Q0 hz])
lemma wj (hρ_md:∀ o,Z5 d M (ρ o)) (hρ_sum:∀ x,∑ o:Fin K,ρ o x=1) (hρ_sub:∀ o,tsupport (ρ o) ⊆ (ψ o).symm '' Metric.ball (wL d) (1/4:O)) (hρ_src:∀ o,tsupport (ρ o) ⊆ (ψ o).source) {v1:Fin K->O}(hb:∀ o,0 ≤ v1 o) (h2:∀ o,∀ z ∈ Metric.closedBall (wL d) (7/16:O),xJ embed ψ o z ≤ v1 o):∃ D0:O,0 ≤ D0 ∧ ∀ v:M->O,Z5 d M v->∫ x,(v x)^2 ∂μ ≤ D0*wN ψ ρ 0 v:=by
 classical
 refine ⟨(K:O)*∑ o,v1 o,Q5 (QE K) (yr λ o _=>hb o),λ v hv=>?_⟩;let pf:Fin K->M->O:=λ o=>xp (ψ o) (xx (ψ o) (ρ o) v)
 have h1:∀ o,tsupport (xx (ψ o) (ρ o) v) ⊆ Metric.ball (wL d) (1/4:O):=λ o=>by
  have h8:IsCompact ((ψ o) '' tsupport (ρ o)):=(zd (ρ o)).isCompact.image_of_continuousOn ((ψ o).continuousOn.mono (hρ_src o));refine (QD (λ z hz=>?_) h8.isClosed).trans ?_
  · by_cases h9:z ∈ (ψ o).target
    · have hnz:ρ o ((ψ o).symm z) ≠ 0:=λ h0=>(Function.mem_support.mp hz) (by simp[xx,h9,h0])
      exact ⟨(ψ o).symm z,QH _ hnz,(ψ o).right_inv h9⟩
    · exact absurd (by simp[xx,h9]) (Function.mem_support.mp hz)
  · rintro z ⟨x,hx,rfl⟩
    obtain ⟨w,hw,rfl⟩:=hρ_sub o hx;have hwt:w ∈ (ψ o).target:=by rw[hψ_tgt o];exact xy hw
    rwa[(ψ o).right_inv hwt]
 have h3:∀ o,Continuous (pf o):=λ o=>by
  have ha:=xK hψ hρ_md hψ_tgt hρ_sub o hv;exact (wc (hψ o) ha.1 ha.2.1 ((h1 o).trans (xG hψ_tgt o))).1.continuous
 have hpt:∀ x:M,(v x)^2 ≤ (K:O)*∑ o:Fin K,(pf o x)^2:=λ x=>x3 hρ_sum hρ_src v x;have h4:∫ x,(v x)^2 ∂μ ≤ ∫ x,(K:O)*∑ o:Fin K,(pf o x)^2 ∂μ:=XB (io_cs2 hv.continuous) ((Qx _ λ o _=>zg ((h3 o).pow 2)).const_mul _) hpt
 have h5:∫ x,(K:O)*∑ o:Fin K,(pf o x)^2 ∂μ=(K:O)*∑ o:Fin K,∫ x,(pf o x)^2 ∂μ:=by
  rw[Qa];exact congrArg _ (Ku Finset.univ λ o _=>zg ((h3 o).pow 2))
 have h6:(K:O)*∑ o:Fin K,∫ x,(pf o x)^2 ∂μ ≤
  (K:O)*∑ o:Fin K,v1 o*xI 0 (xl (λ z=>(xx (ψ o) (ρ o) v z:X))):=
  j6 (yq λ o _ => kS hemb hvol hψ hψ_tgt hρ_md hρ_sub h2 hv o (h1 o)) (QE K)
 have h7:(K:O)*∑ o:Fin K,v1 o*xI 0 (xl (λ z=>(xx (ψ o) (ρ o) v z:X))) ≤
  (K:O)*∑ o:Fin K,v1 o*wN ψ ρ 0 v:=
  j6 (yq λ o _=>j6 (Zf (f:=λ γ=>xI 0 (xl (λ z=>(xx (ψ γ) (ρ γ) v z:X)))) (λ _ _=>wu _ _) (Qh o)) (hb o)) (QE K)
 exact (h4.trans_eq h5).trans ((h6.trans h7).trans_eq (by rw[<-Qr,QF]))
open Classical in
lemma wy (hρ_md:∀ o,Z5 d M (ρ o)) (hρ_sub:∀ o,tsupport (ρ o) ⊆ (ψ o).symm '' Metric.ball (wL d) (1/4:O)) {ζb:Q2 d->O}{χ:Fin K->Q2 d->O}(hχ_info:∀ o,z0 (χ o) ∧ Q1 (χ o) ∧ tsupport (χ o) ⊆ Metric.ball (wL d) (1/4:O) ∧ ∀ z,0 ≤ χ o z ∧ χ o z ≤ 1) (hζb_cd:ContDiff O Z8 ζb) (hζb_cs:Q1 ζb) (hζb_one:∀ z ∈ Metric.closedBall (wL d) (1/4:O),ζb z=1) (hζb_tgt:∀ o,tsupport ζb ⊆ (ψ o).target) {wα:Fin K->(M->O)->Q2 d->O}(hχ_wα:∀ o (u:M->O),(λ z=>χ o z*wα o u z)=xx (ψ o) (ρ o) u) (uN:ℕ -> U1 (d:=d) embed μ) (v:Fin K->Q2 d->O) (εv:Fin K -> ℕ -> O) (h3:∀ o,z0 (v o)) (h8:∀ o,Q1 (v o)) (h9:∀ o,tsupport (v o) ⊆ tsupport (χ o)) (hεv_nn:∀ o N,0 ≤ εv o N) (hεv_lim:∀ o,Tendsto (εv o) atTop (𝓝 0)) (h5:∀ o N,∫ z,(xx (ψ o) (ρ o) (uN N).fn z-v o z)^2 ≤ εv o N^2) (h:M->O) (hd:Continuous h) (o:Fin K) :
 Tendsto (λ N=>∫ x,xp (ψ o) (xx (ψ o) (ρ o) (uN N).fn) x*h x ∂μ)
  atTop (𝓝 (∫ x,xp (ψ o) (v o) x*h x ∂μ)):=by
 let gv:Q2 d->O:=λ z=>if z ∈ (ψ o).target then ζb z*h ((ψ o).symm z)*xJ embed ψ o z else 0;obtain ⟨hc,ha⟩:=wk hemb hψ hζb_cd hζb_cs hζb_tgt hd o;have h4:∀ (N:ℕ),|∫ x,xp (ψ o) (xx (ψ o) (ρ o) (uN N).fn) x*h x ∂μ -
  ∫ x,xp (ψ o) (v o) x*h x ∂μ| <= εv o N*Z9 (∫ z,(gv z)^2):=λ N=>by
  have hb:=xK hψ hρ_md hψ_tgt hρ_sub o (uN N).smooth
  have h7:tsupport (xx (ψ o) (ρ o) (uN N).fn) ⊆ tsupport (χ o):=by
   rw[<-hχ_wα o (uN N).fn];exact xA λ z h0=>by simp[h0]
  have h6:tsupport (χ o) ⊆ (ψ o).target:=(hχ_info o).2.2.1.trans (xG hψ_tgt o);have h1:=wc (hψ o) hb.1 hb.2.1 (h7.trans h6);have h2:=wc (hψ o) (h3 o) (h8 o) ((h9 o).trans h6);rw[kT hemb hvol hψ hψ_tgt hχ_info hζb_one o hb.1.continuous (h3 o).continuous hd h7 (h9 o) h1 h2];have hcs:=qF (hb.1.continuous.sub (h3 o).continuous) hc ha
   (((hb.1.continuous.sub (h3 o).continuous).pow 2).integrable_of_hasCompactSupport ((hb.2.1.sub (h8 o)).comp_left (Xk (by norm_num))))
  have he:Real.sqrt (∫ z,(xx (ψ o) (ρ o) (uN N).fn z-v o z)^2) <= εv o N:=by rw[<-Real.sqrt_sq (hεv_nn o N)];exact QQ (h5 o N)
  exact hcs.trans (j7 he (yi _))
 rw[Metric.tendsto_atTop];intro Q hδ;obtain ⟨N₀,hN₀⟩:=Metric.tendsto_atTop.mp (by simpa using (hεv_lim o).mul_const (Real.sqrt (∫ z,(gv z)^2))) Q hδ
 exact ⟨N₀,λ N hN=>by
  rw[Real.dist_eq];have h2':εv o N*Real.sqrt (∫ z,(gv z)^2) < Q:=(Wt _).trans_lt (by simpa[Real.dist_eq] using hN₀ N hN)
  exact (h4 N).trans_lt h2'⟩
section
open Classical
variable (hρ_md:∀ o,Z5 d M (ρ o)) (hρ_sum:∀ x,∑ o:Fin K,ρ o x=1) (hρ_sub:∀ o,tsupport (ρ o) ⊆ (ψ o).symm '' Metric.ball (wL d) (1/4:O)) (hρ_src:∀ o,tsupport (ρ o) ⊆ (ψ o).source)
 {θ ζb:Q2 d->O}{χ:Fin K->Q2 d->O}(hθ_one:∀ z ∈ Metric.closedBall (wx d) (13/32:O),θ z=1) (hχ_info:∀ o,z0 (χ o) ∧ Q1 (χ o) ∧ tsupport (χ o) ⊆ Metric.ball (wL d) (1/4:O) ∧ ∀ z,0 ≤ χ o z ∧ χ o z ≤ 1) (hζb_cd:ContDiff O Z8 ζb) (hζb_cs:Q1 ζb) (hζb_one:∀ z ∈ Metric.closedBall (wL d) (1/4:O),ζb z=1) (hζb_tgt:∀ o,tsupport ζb ⊆ (ψ o).target)
 {L:Fin K->U2 d (7/16)}(hL_eq:∀ o,∀ z ∈ Metric.closedBall (wL d) (13/32:O),(∀ i k,(L o).a i k z=xJ embed ψ o z*((metricMatrix (embed ∘ (ψ o).symm) z)⁻¹) i k) ∧ (L o).c z=xJ embed ψ o z)
 {wα gα:Fin K->(M->O)->Q2 d->O}(hwα_eq:∀ o u,wα o u=λ z=>if z ∈ (ψ o).target then θ z*u ((ψ o).symm z) else 0) (hgα_eq:∀ o g,gα o g=λ z=>if z ∈ (ψ o).target then θ z*xJ embed ψ o z*g ((ψ o).symm z) else 0) (hwα_s:∀ o (u:M->O),Z5 d M u->z0 (wα o u) ∧ Q1 (wα o u) ∧ tsupport (wα o u) ⊆ x9 d) (hgα_s:∀ o (g:M->O),Z5 d M g->z0 (gα o g) ∧ Q1 (gα o g) ∧ tsupport (gα o g) ⊆ x9 d) (hχ_wα:∀ o (u:M->O),(λ z=>χ o z*wα o u z)=xx (ψ o) (ρ o) u)
 {Cw Cp:Fin K->O}(hCw_nn:∀ o,0 ≤ Cw o) (hCw:∀ o (u:U1 (d:=d) embed μ),xI 1 (xl (λ z=>(wα o u.fn z:X))) ≤ Cw o*U1.h1Inner u u) (hCp:∀ o (φ:Q2 d->O) (hφ_cd:ContDiff O Z8 φ) (hφ_cs:Q1 φ) (hφ_sub:tsupport φ ⊆ Metric.ball (wx d) (3/8:O)),U1.h1Norm (d:=d) (embed:=embed) (μ:=μ) ⟨xp (ψ o) φ,(wc (hψ o) hφ_cd hφ_cs (hφ_sub.trans (xG hψ_tgt o))).1⟩ ≤ Cp o*xj φ)
include hρ_md hρ_sum hρ_sub hρ_src hθ_one hχ_info hζb_cd hζb_cs hζb_one hζb_tgt hL_eq hwα_eq hgα_eq hwα_s hgα_s hχ_wα hCw_nn hCw hCp
open Classical in
lemma w0 (ha:0 < d) (f:U1 (d:=d) embed μ) (uN:ℕ -> U1 (d:=d) embed μ) (ε : ℕ -> O) (hε_nn:∀ N,0 ≤ ε N) (hε_lim:Tendsto ε atTop (𝓝 0)) (hh:∀ N,U1.h1Norm (uN N) ≤ Z9 (∫ x,(f.fn x)^2 ∂μ)+ε N) (h8:∀ N (v:U1 (d:=d) embed μ),|U1.h1Inner (uN N) v - ∫ x,f.fn x*v.fn x ∂μ| ≤ ε N*U1.h1Norm v) (h3:∀ N M,U1.h1Norm (uN N-uN M) ≤ ε N+ε M) (Mε':O) (hMε_nn:0 ≤ Mε') (hε_bd:∀ N,ε N ≤ Mε') (o:Fin K) :
 ∃ (v:Q2 d->O) (εv:ℕ -> O),z0 v ∧ Q1 v ∧ tsupport v ⊆ tsupport (χ o) ∧ (∀ N,0 ≤ εv N) ∧ Tendsto εv atTop (𝓝 0) ∧(∀ N,∫ z,(xx (ψ o) (ρ o) (uN N).fn z-v z)^2 ≤ εv N^2):=by
 let L2f:O:=Z9 (∫ x,(f.fn x)^2 ∂μ);let B:O:=Real.sqrt (Cw o)*(L2f+Mε');have hi:0<=B:=Q5 (yi (Cw o)) (K2 (yi _) hMε_nn)
 have hk:∀ N,xI 1 (xl (λ z=>(wα o (uN N).fn z:X))) ≤ B^2:=λ N=>by
  have h1:=hCw o (uN N)
  have h2:U1.h1Inner (uN N) (uN N)<=(L2f+Mε')^2:=by
   have hn:=(hh N).trans (by linarith [hε_bd N]:L2f+ε N<=L2f+Mε');have hb:0<=(uN N).h1Inner (uN N):=(Qi λ x=>Q4 _).trans (kc hemb hvol (uN N).smooth);have h5:=pow_le_pow_left₀ (yi _) hn 2
   rwa[Qj hb] at h5
  exact h1.trans ((Q3 h2 (hCw_nn o)).trans_eq (by dsimp[B];rw[QG,Qj (hCw_nn o)]))
 have ho:∀ N M,xI 1 (xm (λ z=>wα o (uN N).fn z-wα o (uN M).fn z)) ≤
  (Z9 (Cw o)*ε N+Z9 (Cw o)*ε M)^2:=λ N M=>by
  have h7:(λ z=>((wα o (uN N).fn z-wα o (uN M).fn z:O):X)) =
   λ z=>((wα o (uN N-uN M).fn z:O):X):=by
   funext z;exact congrArg XW (by
    by_cases h9:z ∈ (ψ o).target
    · simp only[hwα_eq,if_pos h9];change _ = θ z*((uN N).fn ((ψ o).symm z)-(uN M).fn ((ψ o).symm z));ring
    · simp only[hwα_eq,if_neg h9,Ws])
  dsimp only[xm];rw[h7]
  have h2:U1.h1Inner (uN N-uN M) (uN N-uN M)<=(ε N+ε M)^2:=by
   have hb:0<=(uN N-uN M).h1Inner (uN N-uN M):=(Qi λ x=>Q4 _).trans (kc hemb hvol (uN N-uN M).smooth);have h5:=pow_le_pow_left₀ (yi _) (h3 N M) 2;change (Z9 ((uN N-uN M).h1Inner (uN N-uN M)))^2<=_ at h5;rw[Qj hb] at h5;exact h5
  exact (hCw o (uN N-uN M)).trans ((Q3 h2 (hCw_nn o)).trans_eq (by rw[show Real.sqrt (Cw o)*ε N+Real.sqrt (Cw o)*ε M=Real.sqrt (Cw o)*(ε N+ε M) by ring,QG,Qj (hCw_nn o)]))
 obtain ⟨Cχ0,hCχ0_nn,hCχ0⟩:=qG 0 (hχ_info o).1 (hχ_info o).2.1 ((hχ_info o).2.2.1.trans (k8 (by norm_num) (by norm_num)))
 obtain ⟨uw,h4⟩:=q8 (f:=λ N z=>χ o z*wα o (uN N).fn z) (ε:=λ N=>Z9 (Cχ0*Cw o)*ε N) (λ N=>(hχ_info o).1.mul (hwα_s o (uN N).fn (uN N).smooth).1) (λ N=>x6 (hχ_info o).2.1) (λ N=>xa ((hχ_info o).2.2.1.trans (k8 (by norm_num) (by norm_num)))) (λ N M=>by
   rw[show (λ z=>χ o z*wα o (uN N).fn z - χ o z*wα o (uN M).fn z) =
    λ z=>χ o z*(wα o (uN N).fn z-wα o (uN M).fn z) by funext z;ring]
   have h6:=hwα_s o (uN N-uN M).fn (uN N-uN M).smooth;have hf:(λ z=>χ o z*(wα o (uN N).fn z-wα o (uN M).fn z)) =
    λ z=>χ o z*wα o (uN N-uN M).fn z:=by
    funext z;exact (by
     by_cases h9:z ∈ (ψ o).target
     · simp only[hwα_eq,if_pos h9];change _=_*(θ z*((uN N).fn ((ψ o).symm z)-(uN M).fn ((ψ o).symm z)));ring
     · simp only[hwα_eq,if_neg h9,Ws,mul_zero])
   rw[hf];have hs0:=(wV (X6 1) (qB 1 h6.1 h6.2.1 h6.2.2)).1;have h1:=(hCχ0 _ h6.1.continuous hs0).2;have hm:=(wV (X6 1) (qB 1 h6.1 h6.2.1 h6.2.2)).2
   have h2:U1.h1Inner (uN N-uN M) (uN N-uN M)<=(ε N+ε M)^2:=by
    have hb:0<=(uN N-uN M).h1Inner (uN N-uN M):=(Qi λ x=>Q4 _).trans (kc hemb hvol (uN N-uN M).smooth);have h5:=pow_le_pow_left₀ (yi _) (h3 N M) 2;change (Z9 ((uN N-uN M).h1Inner (uN N-uN M)))^2<=_ at h5;rw[Qj hb] at h5;exact h5
   have he:Cχ0*(Cw o*(ε N+ε M)^2)=(Real.sqrt (Cχ0*Cw o)*ε N+Real.sqrt (Cχ0*Cw o)*ε M)^2:=by rw[<-Wx,QG,Qj (Q5 hCχ0_nn (hCw_nn o)),QF]
   exact (h1.trans (j6 (hm.trans ((hCw o (uN N-uN M)).trans (j6 h2 (hCw_nn o)))) hCχ0_nn)).trans_eq he)
  (λ N=>Q5 (Qm _) (hε_nn N)) (by simpa using hε_lim.const_mul (Real.sqrt (Cχ0*Cw o)))
 have hj:∀ s:ℕ,Summable (λ n:xL d=>xi n^s*‖uw n‖^2):=λ s=>by
  obtain ⟨C,_,hC⟩:=qx (d:=d) ha s (R_in:=1/4) (R_U:=3/8) (ρ:=1/32) (R_out:=7/16) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (L o) (hχ_info o).1 (hχ_info o).2.1 (hχ_info o).2.2.2 (hχ_info o).2.2.1;let G:O:=Z9 (xI s (xl (λ z=>(gα o f.fn z:X))));let ε':ℕ -> O:=λ N=>max (Real.sqrt (Cw o)) (Cp o)*ε N;have hε'_nn:∀ N,0 ≤ ε' N:=λ N=>Q5 ((yi _).trans (QP _ _)) (hε_nn N);have hε'_lim:Tendsto ε' atTop (𝓝 0):=by simpa using hε_lim.const_mul (max (Real.sqrt (Cw o)) (Cp o))
  have hc:=hC (by norm_num) 0 (by simp) (g:=λ _=>gα o f.fn) (w:=λ N=>wα o (uN N).fn) (ε:=ε') (B:=B) (G:=G) (uw:=uw)
   hi (yi _) hε'_nn hε'_lim (λ _=>hgα_s o f.fn f.smooth) (λ N=>hwα_s o (uN N).fn (uN N).smooth)
   hk (λ _=>ZK (Qj (wu _ _)).symm) (λ N M=>(ho N M).trans (pow_le_pow_left₀ (K2 (Q5 (Qm _) (hε_nn N)) (Q5 (Qm _) (hε_nn M))) (KM (Q8 (QP _ _) (hε_nn N)) (Q8 (QP _ _) (hε_nn M))) 2)) (λ N M=>by simp only[Ws,Ky,zero_add,xI,xl,Kn,YN,Jb,ne_eq,ZT,J3,Xk,mul_zero,tsum_zero];exact Q4 _)
   h4 (λ N φ hφ_cd hφ_cs hφ_sub=>by
    have hl:=qH hemb hvol (hψ o) (hψ_tgt o) (hL_eq o) hθ_one hφ_cd hφ_cs hφ_sub (uN N) f;have hd:wE (U2.shift (L o) 0 (λ z hz=>by simpa using Qs (by norm_num:(3/8:O)<=7/16) hz)) (gα o f.fn) (wα o (uN N).fn) φ =
     wE (L o) (gα o f.fn) (wα o (uN N).fn) φ:=by
     unfold wE U2.shift;simp
    rw[hd,hwα_eq,hgα_eq];dsimp only at hl;rw[hl];let φM:U1 (d:=d) embed μ:=⟨xp (ψ o) φ,(wc (hψ o) hφ_cd hφ_cs (hφ_sub.trans (xG hψ_tgt o))).1⟩
    exact (h8 N φM).trans ((j6 (hCp o φ hφ_cd hφ_cs hφ_sub) (hε_nn N)).trans (by
     dsimp[ε'];have hφ_nn:0<=xj φ:=yi _
     calc ε N*(Cp o*xj φ)=Cp o*ε N*xj φ:=by ring
       _<=max (Z9 (Cw o)) (Cp o)*ε N*xj φ:=j7 (j7 (QN _ _) (hε_nn N)) hφ_nn)))
  exact (wV (s₁:=s) (s₂:=s+2) (by omega) hc.1).1
 obtain ⟨Cχ1,hCχ1_nn,hCχ1⟩:=qG 1 (hχ_info o).1 (hχ_info o).2.1 ((hχ_info o).2.2.1.trans (k8 (by norm_num) (by norm_num)));let εp:ℕ -> O:=λ N=>Z9 (Cχ1*Cw o)*ε N
 obtain ⟨v,hv1,hv2,hv3,_,hv5⟩:=qp (hχ_info o).2.1.isCompact ((hχ_info o).2.2.1.trans (k8 (by norm_num) (by norm_num))) (λ N=>(xK hψ hρ_md hψ_tgt hρ_sub o (uN N).smooth).1) (λ N=>(xK hψ hρ_md hψ_tgt hρ_sub o (uN N).smooth).2.1) (λ N=>by rw[<-hχ_wα o (uN N).fn];exact xA λ z h0=>by simp[h0]) (λ n=>(h4 n).congr λ N=>by
   rw[show (λ z=>χ o z*wα o (uN N).fn z)=xx (ψ o) (ρ o) (uN N).fn by funext z;exact congrFun (hχ_wα o (uN N).fn) z])
  (λ N M=>by
   have hl:(λ z=>xx (ψ o) (ρ o) (uN N).fn z-xx (ψ o) (ρ o) (uN M).fn z) =
    λ z=>χ o z*(wα o (uN N-uN M).fn z):=by
    funext z;rw[<-congrFun (hχ_wα o (uN N).fn) z,<-congrFun (hχ_wα o (uN M).fn) z]
    by_cases h9:z ∈ (ψ o).target
    · simp only[hwα_eq,if_pos h9];change _=_*(_*((uN N).fn _-(uN M).fn _));ring
    · simp only[hwα_eq,if_neg h9,mul_zero,Ws]
   rw[show (λ z=>xx (ψ o) (ρ o) (uN N).fn z-xx (ψ o) (ρ o) (uN M).fn z) =
    λ z=>χ o z*wα o (uN N-uN M).fn z by funext z;exact congrFun hl z]
   have h6:=hwα_s o (uN N-uN M).fn (uN N-uN M).smooth;have h1:=(hCχ1 _ h6.1.continuous (qB 1 h6.1 h6.2.1 h6.2.2)).2
   have h2:U1.h1Inner (uN N-uN M) (uN N-uN M)<=(ε N+ε M)^2:=by
    have hb:0<=(uN N-uN M).h1Inner (uN N-uN M):=(Qi λ x=>Q4 _).trans (kc hemb hvol (uN N-uN M).smooth);have h5:=pow_le_pow_left₀ (yi _) (h3 N M) 2;change (Z9 ((uN N-uN M).h1Inner (uN N-uN M)))^2<=_ at h5
    rwa[Qj hb] at h5
   exact (h1.trans (Q3 ((hCw o (uN N-uN M)).trans (Q3 h2 (hCw_nn o))) hCχ1_nn)).trans_eq (by rw[<-QF,<-Wx,QG,Qj (Q5 hCχ1_nn (hCw_nn o))]))
  (by simpa using hε_lim.const_mul (Real.sqrt (Cχ1*Cw o)))
  hj
 exact ⟨v,εp,hv1,hv2,hv3,λ N=>Q5 (Qm _) (hε_nn N),by simpa using hε_lim.const_mul (Real.sqrt (Cχ1*Cw o)),hv5⟩
open Classical in
lemma xk (hc:0 < d) (f:U1 (d:=d) embed μ) :
 ∃ u:U1 (d:=d) embed μ,wM (d:=d) embed u.fn=f.fn:=by
 classical
 obtain ⟨uN,W,hε_nn,hε_lim,he,h7,h6⟩:=U1.exists_weak_solution (d:=d) (embed:=embed) (μ:=μ) hemb hvol f.fn f.smooth.continuous
 have hε_le:∃ M:O,0 ≤ M ∧ ∀ N,W N ≤ M:=by
  have hl:=Metric.tendsto_atTop.mp hε_lim;obtain ⟨N0,hN0⟩:=hl 1 Yy;refine ⟨max 1 (∑ n ∈ Finset.range N0,W n),by positivity,λ N=>?_⟩
  by_cases hN:N0<=N
  · have:=hN0 N hN;rw[Real.dist_eq,sub_zero,Km (hε_nn N)] at this;exact this.le.trans (QP _ _)
  · exact (Zf (λ n _=>hε_nn n) (Finset.mem_range.mpr (by omega))).trans (QN _ _)
 obtain ⟨Mε',hMε_nn,hε_bd⟩:=hε_le;let L2f:O:=Z9 (∫ x,(f.fn x)^2 ∂μ);have ha:∀ o:Fin K,∃ (v:Q2 d->O) (εv:ℕ -> O),z0 v ∧ Q1 v ∧ tsupport v ⊆ tsupport (χ o) ∧
  (∀ N,0 ≤ εv N) ∧ Tendsto εv atTop (𝓝 0) ∧(∀ N,∫ z,(xx (ψ o) (ρ o) (uN N).fn z-v z)^2 ≤ εv N^2):=λ o =>
  w0 hemb hvol hψ hψ_tgt hρ_md hρ_sum hρ_sub hρ_src hθ_one hχ_info hζb_cd hζb_cs hζb_one hζb_tgt hL_eq hwα_eq hgα_eq hwα_s hgα_s hχ_wα hCw_nn hCw hCp hc f uN W hε_nn hε_lim he h7 h6 Mε' hMε_nn hε_bd o
 choose v εv hv_cd hv_cs hv_ts hεv_nn hεv_lim hv_dist using ha;let h3:M->O:=λ x=>∑ o:Fin K,xp (ψ o) (v o) x;have h4:Z5 d M h3:=ContMDiff.sum λ o _=>(wc (hψ o) (hv_cd o) (hv_cs o) ((hv_ts o).trans ((hχ_info o).2.2.1.trans (xG hψ_tgt o)))).1
 have h8:∀ Q:U1 (d:=d) embed μ,U1.h1Inner ⟨h3,h4⟩ Q=∫ x,f.fn x*Q.fn x ∂μ:=λ Q=>by
  have hf:Tendsto (λ N=>U1.h1Inner (uN N) Q) atTop (𝓝 (U1.h1Inner ⟨h3,h4⟩ Q)):=by
   let h:=wM (d:=d) embed Q.fn;have hd:Continuous h:=(k4 hemb Q.smooth).continuous;have hlim_α:∀ o:Fin K,Tendsto (λ N=>∫ x,xp (ψ o) (xx (ψ o) (ρ o) (uN N).fn) x*h x ∂μ)
    atTop (𝓝 (∫ x,xp (ψ o) (v o) x*h x ∂μ)):=λ o =>
    wy hemb hvol hψ hψ_tgt hρ_md hρ_sub hχ_info hζb_cd hζb_cs hζb_one hζb_tgt hχ_wα uN v εv hv_cd hv_cs hv_ts hεv_nn hεv_lim hv_dist h hd o
   have h5:=QK Finset.univ λ o _=>hlim_α o
   have h9:∑ o:Fin K,∫ x,xp (ψ o) (v o) x*h x ∂μ=U1.h1Inner ⟨h3,h4⟩ Q:=by
    unfold U1.h1Inner;have hi:∀ o:Fin K,Integrable (λ x=>xp (ψ o) (v o) x*h x) μ:=λ o => (zg ((wc (hψ o) (hv_cd o) (hv_cs o) ((hv_ts o).trans ((hχ_info o).2.2.1.trans (xG hψ_tgt o)))).1.continuous.mul hd));rw[<-Ku Finset.univ λ o _=>hi o];exact Qb (Qd _ λ x=>by dsimp[h3];rw[Qr])
   rw[h9] at h5;refine h5.congr' (K5 λ N=>?_);change ∑ o,∫ x,xp (ψ o) (xx (ψ o) (ρ o) (uN N).fn) x*h x ∂μ=∫ x,(uN N).fn x*h x ∂μ
   have hh:∀ o:Fin K,tsupport (xx (ψ o) (ρ o) (uN N).fn) ⊆ (ψ o).target:=λ o=>by
    rw[<-hχ_wα o (uN N).fn];exact ((Qq λ y hy=>by by_contra hn;exact hy (by simp[Za hn])).trans (hχ_info o).2.2.1).trans (xG hψ_tgt o)
   have hk:∀ o:Fin K,Integrable (λ x=>xp (ψ o) (xx (ψ o) (ρ o) (uN N).fn) x*h x) μ:=λ o => (zg ((wc (hψ o) (xK hψ hρ_md hψ_tgt hρ_sub o (uN N).smooth).1 (xK hψ hρ_md hψ_tgt hρ_sub o (uN N).smooth).2.1 (hh o)).1.continuous.mul hd));rw[<-Ku Finset.univ λ o _=>hk o];refine Qb (Qd _ λ x=>?_)
   have ht:∀ o,xp (ψ o) (xx (ψ o) (ρ o) (uN N).fn) x=ρ o x*(uN N).fn x:=λ o=>by
    by_cases hj:x ∈ (ψ o).source
    · simp[xp,xx,hj,(ψ o).map_source hj,(ψ o).left_inv hj]
    · simp[xp,xx,hj,Q0 λ hm=>hj (hρ_src o hm)]
   simp_rw[<-Qr,ht,<-Qr,hρ_sum x,QW]
  have hb:Tendsto (λ N=>U1.h1Inner (uN N) Q) atTop (𝓝 (∫ x,f.fn x*Q.fn x ∂μ)):=by
   rw[Metric.tendsto_atTop];intro Y hδ;obtain ⟨N₀,hN₀⟩:=Metric.tendsto_atTop.mp (by simpa using hε_lim.const_mul (U1.h1Norm Q)) Y hδ;refine ⟨N₀,λ N hN=>?_⟩;rw[Real.dist_eq];have h1:=h7 N Q;have h2:=hN₀ N hN;have h2':Q.h1Norm*W N < Y:=(Wt _).trans_lt (by simpa[Real.dist_eq] using h2);linarith only [h1,h2']
  exact W4 hf hb
 refine ⟨⟨h3,h4⟩,?_⟩;let err:U1 (d:=d) embed μ:=⟨wM (d:=d) embed h3-f.fn,(k4 hemb h4).sub f.smooth⟩
 have h0:∫ x,(err.fn x)^2 ∂μ=0:=by
  have h1:=h8 err;unfold U1.h1Inner at h1;rw[kP hemb hvol h4 err.smooth] at h1
  rw[show (λ x=>(err.fn x)^2)=λ x=>wM (d:=d) embed h3 x*err.fn x-f.fn x*err.fn x by funext x;dsimp[err];ring,integral_sub (f:=λ x=>wM (d:=d) embed h3 x*err.fn x) (g:=λ x=>f.fn x*err.fn x) (((k4 hemb h4).continuous.mul err.smooth.continuous).integrable_of_hasCompactSupport (Z1 _)) ((f.smooth.continuous.mul err.smooth.continuous).integrable_of_hasCompactSupport (Z1 _)),
   h1,Ws]
 have heq:=q6 hemb hvol err.smooth.continuous h0;funext x;have:=congrFun heq x;dsimp[err] at this;linarith
end
end
lemma qE {d e:ℕ}(hI:0 < d) {M:Type} [Zt M][T2Space M][Zs M][Zk M][ConnectedSpace M][ChartedSpace (Q2 d) M][IsManifold (𝓘(O,Q2 d)) Z8 M][Zm M][Zb M] {embed:M->Ambient e}(h4:Z7 d embed) {μ:Measure M} [IsFiniteMeasure μ] (h9:Kc (d:=d) embed μ)
 {K:ℕ}(ψ:Fin K->OpenPartialHomeomorph M (Q2 d)) (ρ:Fin K->M->O) (hψ:∀ o,ψ o ∈ Z6 d M) (hψ_tgt:∀ o,(ψ o).target=Metric.ball (wL d) (1/2:O)) (hρ_md:∀ o,Z5 d M (ρ o)) (hρ_nn:∀ o x,0 ≤ ρ o x) (hρ_sum:∀ x,∑ o:Fin K,ρ o x=1) (hρ_sub:∀ o,tsupport (ρ o) ⊆ (ψ o).symm '' Metric.ball (wL d) (1/4:O)) (hρ_src:∀ o,tsupport (ρ o) ⊆ (ψ o).source):(∃ c₁ c₂:O,0 < c₁ ∧ 0 < c₂ ∧ ∀ u:U1 (d:=d) embed μ,c₁*wN ψ ρ 1 u.fn ≤ U1.h1Inner u u ∧
  U1.h1Inner u u<=c₂*wN ψ ρ 1 u.fn) ∧
 (∀ j:ℕ,∃ D:O,0 ≤ D ∧ ∀ u:U1 (d:=d) embed μ,∫ x,((wM (d:=d) embed)^[j] u.fn x)^2 ∂μ ≤ D*wN ψ ρ (2*j) u.fn) ∧ (∀ f:U1 (d:=d) embed μ,∃ u:U1 (d:=d) embed μ,wM (d:=d) embed u.fn=f.fn) ∧ (∀ j:ℕ,∃ C:O,0 ≤ C ∧ ∀ u:U1 (d:=d) embed μ,wN ψ ρ (2*j) u.fn ≤ C*∫ x,((wM (d:=d) embed)^[j] u.fn x)^2 ∂μ):=by
 classical
 haveI:Nonempty M:=YL
 have uq:0 < K:=by
  by_contra h0;push_neg at h0;have:K=0:=by omega
  subst this;obtain ⟨x₀⟩:=(inferInstance:Nonempty M);have:=hρ_sum x₀;simp at this
 obtain ⟨S,hθ_cd,hθ_cs,hθ_bdd,hθ_one,hθ_sub⟩:=km (d:=d) (R_in:=13/32) (R_out:=7/16) (by norm_num) (by norm_num);have hj:Metric.ball (wL d) (7/16:O) ⊆ x9 d:=k8 (by norm_num) (by norm_num);have h6:∀ o,Metric.closedBall (wL d) (7/16:O) ⊆ (ψ o).target:=λ o=>by rw[hψ_tgt o];exact Kp (by norm_num)
 choose L lam0 hlam0 hL_eq hraw_ell using λ o:Fin K=>qX hI h4 (hψ o) (hψ_tgt o);let Y:Fin K->Q2 d->O:=λ o=>xx (ψ o) (ρ o) (λ _=>1)
 have hχ_info:∀ o,z0 (Y o) ∧ Q1 (Y o) ∧tsupport (Y o) ⊆ Metric.ball (wL d) (1/4:O) ∧ (∀ z,0 ≤ Y o z ∧ Y o z ≤ 1):=λ o=>by
  have hp:=xK hψ hρ_md hψ_tgt hρ_sub o (KA (c:=(1:O)))
  have vq:ψ o '' tsupport (ρ o) ⊆ Metric.ball (wL d) (1/4:O):=by
   rintro _ ⟨x,hx,rfl⟩;obtain ⟨z,hz,rfl⟩:=hρ_sub o hx
   rwa[(ψ o).right_inv (by rw[hψ_tgt o];exact xy hz)]
  have hT:tsupport (Y o) ⊆ ψ o '' tsupport (ρ o):=
   QD (λ z hz=>by
    by_contra hn;apply hz;by_cases h3:z ∈ (ψ o).target
    · simp[Y,xx,h3,Q0 (λ hm=>hn ⟨(ψ o).symm z,hm,(ψ o).right_inv h3⟩)]
    · simp[Y,xx,h3]) ((isClosed_tsupport (ρ o)).isCompact.image_of_continuousOn ((ψ o).continuousOn.mono (hρ_src o))).isClosed
  refine ⟨hp.1,hp.2.1,hT.trans vq,λ z=>?_⟩
  by_cases h3:z ∈ (ψ o).target
  · simp only[Y,xx,if_pos h3,mul_one]
    exact ⟨hρ_nn o _,(Zf (λ U _=>hρ_nn U _) (Qh o)).trans_eq (hρ_sum _)⟩
  · simp[Y,xx,h3]
 let wα:Fin K->(M->O)->Q2 d->O:=λ o f z=>if z ∈ (ψ o).target then S z*f ((ψ o).symm z) else 0;let gα:Fin K->(M->O)->Q2 d->O:=λ o f z=>if z ∈ (ψ o).target then S z*xJ embed ψ o z*f ((ψ o).symm z) else 0
 have hwα_s:∀ o f,Z5 d M f->z0 (wα o f) ∧ Q1 (wα o f) ∧ tsupport (wα o f) ⊆ x9 d:=λ o f hf=>by
  have uN:z0 (wα o f):=by
   rw[z0i];intro z
   by_cases h3:z ∈ (ψ o).target
   · exact (hθ_cd.contDiffAt.mul (Q9 (hψ o) hf h3)).congr_of_eventuallyEq (by
     filter_upwards [(ψ o).open_target.mem_nhds h3] with y hy;simp[wα,hy])
   · have hq:z ∉ tsupport S:=λ hm=>h3 (h6 o (Q6 (hθ_sub hm)))
     exact contDiffAt_const.congr_of_eventuallyEq (by
      filter_upwards [hθ_cs.isCompact.isClosed.isOpen_compl.mem_nhds hq] with y hy
      dsimp only[wα];split_ifs
      · rw[Q0 hy,Kn]
      · rfl)
  have hT:tsupport (wα o f) ⊆ tsupport S:=QD (λ z hz=>by by_contra hn;exact hz (by by_cases h3:z ∈ (ψ o).target <;> simp[wα,h3,Q0 hn])) (isClosed_tsupport S)
  exact ⟨uN,Z2 hθ_cs.isCompact ((QH _).trans hT),hT.trans (hθ_sub.trans hj)⟩
 have hgα_s:∀ o f,Z5 d M f->z0 (gα o f) ∧ Q1 (gα o f) ∧ tsupport (gα o f) ⊆ x9 d:=λ o f hf=>by
  have uN:z0 (gα o f):=by
   rw[z0i];intro z
   by_cases h3:z ∈ (ψ o).target
   · exact ((hθ_cd.contDiffAt.mul (Qu (Q9 (hψ o) h4.contMDiff h3) (Qc h4 (hψ o) h3))).mul (Q9 (hψ o) hf h3)).congr_of_eventuallyEq (by
     filter_upwards [(ψ o).open_target.mem_nhds h3] with y hy;simp[gα,hy])
   · have hq:z ∉ tsupport S:=λ hm=>h3 (h6 o (Q6 (hθ_sub hm)))
     exact contDiffAt_const.congr_of_eventuallyEq (by
      filter_upwards [hθ_cs.isCompact.isClosed.isOpen_compl.mem_nhds hq] with y hy
      dsimp only[gα];split_ifs
      · rw[Q0 hy,Kn,Kn]
      · rfl)
  have hT:tsupport (gα o f) ⊆ tsupport S:=QD (λ z hz=>by by_contra hn;exact hz (by by_cases h3:z ∈ (ψ o).target <;> simp[gα,h3,Q0 hn])) (isClosed_tsupport S)
  exact ⟨uN,Z2 hθ_cs.isCompact ((QH _).trans hT),hT.trans (hθ_sub.trans hj)⟩
 have hχ_wα:∀ o f,(λ z=>Y o z*wα o f z)=xx (ψ o) (ρ o) f:=λ o f=>by
  funext z;by_cases h3:z ∈ (ψ o).target
  · by_cases hz:z ∈ tsupport (Y o)
    · simp[Y,wα,xx,h3,hθ_one z (Q6 (xy ((hχ_info o).2.2.1 hz)))]
    · have h0:ρ o ((ψ o).symm z)=0:=by simpa[Y,xx,h3] using Q0 hz
      simp[Y,wα,xx,h3,h0]
  · simp[Y,wα,xx,h3]
 have u5:∀ o,∃ C:O,0 ≤ C ∧ ∀ Q (hφ_cd:z0 Q) (hφ_cs:Q1 Q)
  (hφ_sub:tsupport Q ⊆ Metric.ball (wL d) (3/8:O)),U1.h1Norm (d:=d) (embed:=embed) (μ:=μ) ⟨xp (ψ o) Q,(wc (hψ o) hφ_cd hφ_cs (hφ_sub.trans (xG hψ_tgt o))).1⟩ ≤
   C*xj Q:=by
  intro o;obtain ⟨M1,hH,vU⟩:∃ M:O,0 ≤ M ∧ ∀ z ∈ Metric.closedBall (wL d) (3/8:O),xJ embed ψ o z ≤ M ∧
   ∀ i k:Fin d,|xJ embed ψ o z*((metricMatrix (embed ∘ (ψ o).symm) z)⁻¹) i k| ≤ M:=by
   have v4:IsCompact (Metric.closedBall (wL d) (3/8:O)):=QY _ _;have hs:Metric.closedBall (wL d) (3/8:O) ⊆ (ψ o).target:=by rw[hψ_tgt o];exact Kp (by norm_num)
   obtain ⟨Mv,hMv⟩:=v4.exists_bound_of_continuousOn λ z hz => (Qu (Q9 (hψ o) h4.contMDiff (hs hz)) (Qc h4 (hψ o) (hs hz))).continuousAt.continuousWithinAt;choose Ma hMa using λ i k:Fin d=>v4.exists_bound_of_continuousOn λ z hz => ((Qu (Q9 (hψ o) h4.contMDiff (hs hz)) (Qc h4 (hψ o) (hs hz))).mul (KG (Q9 (hψ o) h4.contMDiff (hs hz)) (Qc h4 (hψ o) (hs hz)) i k)).continuousAt.continuousWithinAt;let M:=max Mv 0+∑ i:Fin d,∑ k:Fin d,max (Ma i k) 0;refine ⟨M,K2 (QN _ _) (yr λ _ _=>yr λ _ _=>QN _ _),λ z hz=>⟨?_,λ i k=>?_⟩⟩
   · have h1:=(hMv z hz).trans (QP Mv 0);rw[QJ] at h1
     exact (Wt _).trans (h1.trans (W6 (yr λ _ _=>yr λ _ _=>QN _ _)))
   · have h1:=(hMa i k z hz).trans (QP _ 0);rw[QJ] at h1
     have h2:=(Zf (f:=λ k=>max (Ma i k) 0) (λ _ _=>QN _ _) (Qh k)).trans
      (Zf (f:=λ i=>∑ k,max (Ma i k) 0) (λ _ _=>yr λ _ _=>QN _ _) (Qh i))
     linarith only [h1,h2,QN Mv 0]
  refine ⟨Real.sqrt (M1+(d:O)*M1),yi _,λ Q hφ_cd hφ_cs hφ_sub=>?_⟩;let φM:U1 (d:=d) embed μ:=⟨xp (ψ o) Q,(wc (hψ o) hφ_cd hφ_cs (hφ_sub.trans (xG hψ_tgt o))).1⟩;have uQ:=qH h4 h9 (hψ o) (hψ_tgt o) (hL_eq o) hθ_one hφ_cd hφ_cs hφ_sub φM 0;unfold U1.h1Norm xj;rw[<-Real.sqrt_mul (by positivity)];refine QQ ?_
  have vF:U1.h1Inner φM φM=∫ z,((∑ i:Fin d,∑ k:Fin d,(L o).a i k z*fderiv O Q z (xe i)*fderiv O Q z (xe k))+(L o).c z*Q z*Q z):=by
   have h:=uQ;unfold wE at h;simp only[show (0:U1 (d:=d) embed μ).fn=0 from rfl,Pi.zero_apply,Kn,YN,sub_zero,mul_zero,ite_self] at h;rw[<-h];refine Qb (Qd _ λ z=>?_)
   by_cases hz:z ∈ tsupport Q
   · have hF:=hφ_sub hz
     have h3:z ∈ (ψ o).target:=by rw[hψ_tgt o];exact xy hF
     have uM:z ∈ Metric.closedBall (wL d) (13/32:O):=Q6 (xy hF)
     have vy:(λ y=>if y ∈ (ψ o).target then S y*φM.fn ((ψ o).symm y) else 0) =ᶠ[𝓝 z] Q:=by
      filter_upwards [Metric.isOpen_ball.mem_nhds (xy (s:=13/32) hF (by norm_num))] with y hy
      have hl:y ∈ (ψ o).target:=by rw[hψ_tgt o];exact xy hy (by norm_num)
      simp[hl,hθ_one y (Q6 hy),φM,xp,(ψ o).map_target hl,(ψ o).right_inv hl]
     dsimp only;rw[if_pos h3,hθ_one z uM,QW,vy.fderiv_eq];simp[φM,xp,(ψ o).map_target h3,(ψ o).right_inv h3]
   · simp[Q0 hz,wq hz]
  rw[vF]
  have hhi:Integrable (λ z=>(∑ i:Fin d,∑ k:Fin d,(L o).a i k z*fderiv O Q z (xe i)*fderiv O Q z (xe k))+(L o).c z*Q z*Q z):=
   (Qx _ λ i _=>Qx _ λ k _ => qV (((L o).ha_cd i k).continuous.mul (xM i hφ_cd).continuous) (xM k hφ_cd).continuous (qm k hφ_cs)).add (qV ((L o).hc_cd.continuous.mul hφ_cd.continuous) hφ_cd.continuous hφ_cs)
  have uD:Integrable (λ z=>M1*(Q z)^2+(d:O)*M1*∑ i:Fin d,(fderiv O Q z (xe i))^2):=((hφ_cd.continuous.pow 2).integrable_of_hasCompactSupport (Z2 hφ_cs.isCompact λ z hz=>by by_contra hn;exact hz (by simp[Q0 hn])) |>.const_mul M1).add ((Qx _ λ i _=>((xM i hφ_cd).continuous.pow 2).integrable_of_hasCompactSupport (Z2 (qm i hφ_cs).isCompact λ z hz=>by by_contra hn;exact hz (by simp[Q0 hn]))).const_mul _)
  calc _ ≤ ∫ z,(M1*(Q z)^2+(d:O)*M1*∑ i:Fin d,(fderiv O Q z (xe i))^2):=
        XB hhi uD λ z=>by
          by_cases hz:z ∈ tsupport Q
          · have uM:=Q6 (hφ_sub hz)
            have v3:(L o).c z*Q z*Q z<=M1*(Q z)^2:=by
             rw[(hL_eq o z (Q6 (xy (hφ_sub hz)))).2];simpa[sq,QF] using Q8 (vU z uM).1 (Q4 (Q z))
            have uX:∑ i:Fin d,∑ k:Fin d,(L o).a i k z*fderiv O Q z (xe i)*fderiv O Q z (xe k) ≤
             (d:O)*M1*∑ i:Fin d,(fderiv O Q z (xe i))^2:=by
             calc _ ≤ ∑ i:Fin d,∑ k:Fin d,M1*((fderiv O Q z (xe i))^2/2+(fderiv O Q z (xe k))^2/2):=
                   yq λ i _=>yq λ k _=>by
                     have h1:=(vU z uM).2 i k;rw[<- (hL_eq o z (Q6 (xy (hφ_sub hz)))).1 i k] at h1;have h2:=Wt ((L o).a i k z*fderiv O Q z (xe i)*fderiv O Q z (xe k));have vn:(L o).a i k z*fderiv O Q z (xe i)*fderiv O Q z (xe k) ≤
                      |(L o).a i k z| *(|fderiv O Q z (xe i)| *|fderiv O Q z (xe k)|):=by
                      simpa only [Kj,QF] using h2
                     have hy : |fderiv O Q z (xe i)| *|fderiv O Q z (xe k)| <= (fderiv O Q z (xe i))^2/2+(fderiv O Q z (xe k))^2/2:=by nlinarith [Q4 (|fderiv O Q z (xe i)| - |fderiv O Q z (xe k)|),KF (fderiv O Q z (xe i)),KF (fderiv O Q z (xe k))]
                     have uG : |(L o).a i k z| *(|fderiv O Q z (xe i)| *|fderiv O Q z (xe k)|) ≤
                      M1*(|fderiv O Q z (xe i)| *|fderiv O Q z (xe k)|):=
                      j7 h1 (Q5 (QI _) (QI _))
                     have uH:M1*(|fderiv O Q z (xe i)| *|fderiv O Q z (xe k)|) ≤
                      M1*((fderiv O Q z (xe i))^2/2+(fderiv O Q z (xe k))^2/2):=
                      j6 hy hH
                     exact vn.trans (uG.trans uH)
               _=(d:O)*M1*∑ i:Fin d,(fderiv O Q z (xe i))^2:=by
                   have hs1:∑ i:Fin d,∑ k:Fin d,((fderiv O Q z (xe i))^2/2+(fderiv O Q z (xe k))^2/2) =
                       (d:O)*∑ i:Fin d,(fderiv O Q z (xe i))^2:=by
                     simp_rw[Qz,WZ,KE,KD,WQ,<-XU];rw[<-Ql,<-XU];ring
                   calc ∑ i:Fin d,∑ k:Fin d,M1*((fderiv O Q z (xe i))^2/2+(fderiv O Q z (xe k))^2/2)
                       = M1*∑ i:Fin d,∑ k:Fin d,((fderiv O Q z (xe i))^2/2+(fderiv O Q z (xe k))^2/2):=by simp_rw[<-Ql]
                     _=_:=by rw[hs1];ring
            linarith only [v3,uX]
          · simp[Q0 hz,wq hz]
    _=M1*(∫ z,(Q z)^2)+(d:O)*M1*∑ i:Fin d,∫ z,(fderiv O Q z (xe i))^2:=by
        have hi1:Integrable (λ z=>(Q z)^2):=(hφ_cd.continuous.pow 2).integrable_of_hasCompactSupport
          (Z2 hφ_cs.isCompact λ z hz=>by by_contra hn;exact hz (by simp[Q0 hn]))
        have vW:∀ i:Fin d,Integrable (λ z=>(fderiv O Q z (xe i))^2):=λ i => ((xM i hφ_cd).continuous.pow 2).integrable_of_hasCompactSupport (Z2 (qm i hφ_cs).isCompact λ z hz=>by by_contra hn;exact hz (by simp[Q0 hn]))
        rw[Qy (hi1.const_mul M1) ((Qx _ λ i _=>vW i).const_mul _),Qa,Qa,QX _ λ i _=>vW i]
    _ ≤ (M1+(d:O)*M1)*((∫ z,(Q z)^2)+∑ i:Fin d,∫ z,(fderiv O Q z (xe i))^2):=by
     have h0:0 <= ∫ z,(Q z)^2:=Qi (f:=λ z=>(Q z)^2) λ z=>Q4 (Q z);have h1:0 ≤ ∑ i:Fin d,∫ z,(fderiv O Q z (xe i))^2:=yr λ i _=>Qi (f:=λ z=>(fderiv O Q z (xe i))^2) λ z=>Q4 _;have hd0:0<=(d:O):=QE d;have v5:∀ I0 I1:O,0 ≤ I0->0 ≤ I1->M1*I0+(d:O)*M1*I1 ≤ (M1+(d:O)*M1)*(I0+I1):=λ I0 I1 hI0 hI1=>by nlinarith [Q5 (Q5 hd0 hH) hI0,Q5 hH hI1]
     exact v5 _ _ h0 h1
 have u9:∀ o:Fin K,∃ v0 v1:O,0 < v0 ∧ 0 ≤ v1 ∧∀ z ∈ Metric.closedBall (wL d) (7/16:O),
   v0<=xJ embed ψ o z ∧ xJ embed ψ o z<=v1:=λ o=>by
  have v4:IsCompact (Metric.closedBall (wL d) (7/16:O)):=QY _ _;have vY:(Metric.closedBall (wL d) (7/16:O)).Nonempty:=⟨wL d,YI (by norm_num)⟩;have hc:Wk (volumeDensity (embed ∘ (ψ o).symm)) (Metric.closedBall (wL d) (7/16:O)):=λ z hz => (Qu (Q9 (hψ o) h4.contMDiff (h6 o hz)) (Qc h4 (hψ o) (h6 o hz))).continuousAt.continuousWithinAt;obtain ⟨zm,hzm,ve⟩:=v4.exists_isMinOn vY hc;obtain ⟨zM,hzM,vG⟩:=v4.exists_isMaxOn vY hc;have hp:0 < xJ embed ψ o zm:=KY (Qc h4 (hψ o) (h6 o hzm));exact ⟨xJ embed ψ o zm,xJ embed ψ o zM,hp,hp.le.trans (ve hzM),λ z hz=>⟨ve hz,vG hz⟩⟩
 choose v0 v1 hv0 hv1 hvol_bd using u9;obtain ⟨ζ_out,hζo_cd,hζo_cs,hζo_bdd,hζo_one,hζo_sub⟩:=km (d:=d) (R_in:=7/16) (R_out:=15/32) (by norm_num) (by norm_num)
 have hθ_d_bd:∃ Mθ:O,0 ≤ Mθ ∧ ∀ z k,|fderiv O S z (xe k)| ≤ Mθ:=by
  choose Mi hMi using λ k:Fin d=>hθ_cs.isCompact.exists_bound_of_continuousOn (xM k hθ_cd).continuous.continuousOn;refine ⟨∑ k:Fin d,max (Mi k) 0,yr λ _ _=>QN _ _,λ z k=>?_⟩
  by_cases hz:z ∈ tsupport S
  · exact ((hMi k z hz).trans (QP _ _)).trans (Zf (f:=λ j=>max (Mi j) 0) (λ _ _=>QN _ _) (Qh k))
  · rw[wq hz k,Xo];exact QR λ _ _=>QN _ _
 obtain ⟨Mθ,hMθ_nn,hMθ⟩:=hθ_d_bd
 have hwα_h1_le:∀ o:Fin K,∃ C:O,0 ≤ C ∧ ∀ u:U1 (d:=d) embed μ,xI 1 (xl (λ z=>(wα o u.fn z:X))) ≤ C*U1.h1Inner u u:=λ o=>by
  let C:O:=max ((1+2*(d:O)*Mθ^2)/v0 o) (2/lam0 o);have he:0<=C:=(ZX (by positivity) (hv0 o).le).trans (QP _ _);refine ⟨C,he,λ u=>?_⟩;have hk:=hwα_s o u.fn u.smooth;have h1:=k1 (wY 1 hk.1) hk.2.2;rw[h1.2];let eM:M->O:=λ x=>(u.fn x)^2+wZ (d:=d) embed u.fn u.fn x;have ul:Continuous eM:=(u.smooth.continuous.pow 2).add (Wm h4 u.smooth u.smooth);have u3:∀ x,0 ≤ eM x:=λ x=>K2 (Q4 _) (qQ h4 u.fn x);have hζ_sub_tgt:tsupport ζ_out ⊆ (ψ o).target:=hζo_sub.trans (xG hψ_tgt o);let qM:M->O:=λ x=>xp (ψ o) ζ_out x*eM x;have u6:Continuous qM:=(wc (hψ o) hζo_cd hζo_cs hζ_sub_tgt).1.continuous.mul ul;have hK:tsupport qM ⊆ (ψ o).source:=(Qq λ x hx=>by by_contra hn;exact hx (by simp[qM,Za hn])).trans (wc (hψ o) hζo_cd hζo_cs hζ_sub_tgt).2
  have hpt:∀ z:Q2 d,(wα o u.fn z)^2+∑ i:Fin d,(fderiv O (wα o u.fn) z (xe i))^2 ≤
   C*(Set.indicator (ψ o).target (qM ∘ (ψ o).symm) z*xJ embed ψ o z):=λ z=>by
   by_cases hz:z ∈ tsupport S
   · have hF:z ∈ Metric.closedBall (wL d) (7/16:O):=Q6 (hθ_sub hz)
     have h3:z ∈ (ψ o).target:=h6 o hF;have vK:qM ((ψ o).symm z)=eM ((ψ o).symm z):=by simp[qM,xp,(ψ o).map_target h3,(ψ o).right_inv h3,hζo_one z hF]
     have vy:wα o u.fn =ᶠ[𝓝 z] λ y=>S y*u.fn ((ψ o).symm y):=by
      filter_upwards [(ψ o).open_target.mem_nhds h3] with y hy;simp[wα,hy]
     have hdu:∀ i:Fin d,fderiv O (wα o u.fn) z (xe i) =
      S z*fderiv O (u.fn ∘ (ψ o).symm) z (xe i)+fderiv O S z (xe i)*u.fn ((ψ o).symm z):=λ i=>by
      rw[vy.fderiv_eq];have hd:=(hθ_cd.differentiable (by simp) z).hasFDerivAt.mul
       ((Q9 (hψ o) u.smooth h3).differentiableAt (by simp)).hasFDerivAt
      change fderiv O (S*(u.fn ∘ (ψ o).symm)) z (xe i)=_;rw[hd.fderiv];simp[smul_eq_mul];ring
     have hL:∑ i:Fin d,(fderiv O (wα o u.fn) z (xe i))^2 ≤
      2*∑ i:Fin d,(fderiv O (u.fn ∘ (ψ o).symm) z (xe i))^2 +2*(d:O)*Mθ^2*(u.fn ((ψ o).symm z))^2:=by
      calc _ ≤ ∑ i:Fin d,(2*(fderiv O (u.fn ∘ (ψ o).symm) z (xe i))^2+2*Mθ^2*(u.fn ((ψ o).symm z))^2):=
            yq λ i _=>by
              rw[hdu i];have hθ2:(S z)^2<=1:=by nlinarith [(hθ_bdd z).1,(hθ_bdd z).2]
              have hd2:(fderiv O S z (xe i))^2<=Mθ^2:=by have:=hMθ z i;simpa[KF] using Xj (by linarith [QI (fderiv O S z (xe i))]) this
              nlinarith [Q4 (S z*fderiv O (u.fn ∘ (ψ o).symm) z (xe i)-fderiv O S z (xe i)*u.fn ((ψ o).symm z)),Q4 (fderiv O (u.fn ∘ (ψ o).symm) z (xe i)),Q4 (u.fn ((ψ o).symm z))]
        _=_:=by rw[Qz,<-Ql];simp;ring
     have um:=grad_inner_chart_invariant h4 (kM ((ψ o).symm z)) (hψ o) u.smooth u.smooth
      (Qv _ ((ψ o).symm z)) ((ψ o).map_target h3)
     rw[(ψ o).right_inv h3] at um;have v7:=hraw_ell o z hF (λ i=>fderiv O (u.fn ∘ (ψ o).symm) z (xe i))
     rw[show xJ embed ψ o z*∑ i,∑ k,((metricMatrix (embed ∘ (ψ o).symm) z)⁻¹) i k * fderiv O (u.fn ∘ (ψ o).symm) z (xe i)*fderiv O (u.fn ∘ (ψ o).symm) z (xe k) =
      wZ (d:=d) embed u.fn u.fn ((ψ o).symm z)*xJ embed ψ o z by unfold wZ;rw[um];simp only[xe,coordinateVector];ring] at v7
     have v6:2*∑ i:Fin d,(fderiv O (u.fn ∘ (ψ o).symm) z (xe i))^2 ≤
      (2/lam0 o)*(wZ (d:=d) embed u.fn u.fn ((ψ o).symm z)*xJ embed ψ o z):=by
      have:=Q3 v7 (ZX (by norm_num:(0:O)<=2) (hlam0 o).le)
      have u0:(2/lam0 o)*(lam0 o*∑ i,(fderiv O (u.fn ∘ (ψ o).symm) z (xe i))^2) =
       2*∑ i,(fderiv O (u.fn ∘ (ψ o).symm) z (xe i))^2:=by field_simp [(hlam0 o).ne']
      linarith only [this,u0]
     have vl:(wα o u.fn z)^2+2*(d:O)*Mθ^2*(u.fn ((ψ o).symm z))^2 ≤
      ((1+2*(d:O)*Mθ^2)/v0 o)*((u.fn ((ψ o).symm z))^2*xJ embed ψ o z):=by
      have hθ2:(S z)^2<=1:=by nlinarith [(hθ_bdd z).1,(hθ_bdd z).2]
      have h1':(wα o u.fn z)^2<=(u.fn ((ψ o).symm z))^2:=by simp only[wα,if_pos h3,QG];exact Kk (Q4 _) hθ2
      have vn:(1+2*(d:O)*Mθ^2)*(u.fn ((ψ o).symm z))^2 ≤
       ((1+2*(d:O)*Mθ^2)/v0 o)*((u.fn ((ψ o).symm z))^2*xJ embed ψ o z):=by
       have uf:0<=1+2*(d:O)*Mθ^2:=by have:=Q4 Mθ;positivity
       have:=j6 (hvol_bd o z hF).1 (Q5 (ZX uf (hv0 o).le) (Q4 (u.fn ((ψ o).symm z))))
       have u0:((1+2*(d:O)*Mθ^2)/v0 o)*(u.fn ((ψ o).symm z))^2*v0 o =
        (1+2*(d:O)*Mθ^2)*(u.fn ((ψ o).symm z))^2:=by field_simp [(hv0 o).ne']
       linarith only [this,u0]
      linarith only [h1',vn]
     have un:=(hv0 o).le.trans (hvol_bd o z hF).1;simp only[Set.indicator_of_mem h3,Function.comp_apply,vK,eM];have hC1:(1+2*(d:O)*Mθ^2)/v0 o<=C:=QP _ _;have hC2:2/lam0 o<=C:=QN _ _;nlinarith only [hL,v6,vl,hC1,hC2,Q5 (Q4 (u.fn ((ψ o).symm z))) un,Q5 (qQ h4 u.fn ((ψ o).symm z)) un]
   · have hw0:wα o u.fn z=0:=by simp[wα,Q0 hz]
     have vx:∀ i,fderiv O (wα o u.fn) z (xe i)=0:=λ i =>
      wq (λ hm=>hz (by
       have hT:tsupport (wα o u.fn) ⊆ tsupport S:=QD (λ y hy=>by by_contra hn;exact hy (by simp[wα,Q0 hn])) (isClosed_tsupport S)
       exact hT hm)) i
     rw[hw0];simp only[ne_eq,ZT,J3,Xk,vx,WY,add_zero];refine Q5 he ?_
     by_cases h3:z ∈ (ψ o).target
     · simp only[Set.indicator_of_mem h3,Function.comp_apply,qM,xp,(ψ o).map_target h3,(ψ o).right_inv h3]
       exact Q5 (Q5 (hζo_bdd z).1 (u3 _)) (KY (Qc h4 (hψ o) h3)).le
     · simp[h3]
  have uA:Integrable (λ z=>(wα o u.fn z)^2+∑ i:Fin d,(fderiv O (wα o u.fn) z (xe i))^2):=(x2 hk.1.continuous hk.2.1).add (Qx _ λ i _=>((xM i hk.1).continuous.pow 2).integrable_of_hasCompactSupport (xE (qm i hk.2.1) _ λ z h0=>by simp[h0]))
  have hJ:Integrable (λ z=>Set.indicator (ψ o).target (qM ∘ (ψ o).symm) z*xJ embed ψ o z):=by
   have uU:IsCompact (ψ o '' tsupport qM):=(zd qM).isCompact.image_of_continuousOn ((ψ o).continuousOn.mono hK)
   have vJ:Continuous (λ z=>Set.indicator (ψ o).target (qM ∘ (ψ o).symm) z*xJ embed ψ o z):=by
    rw[Ki];intro z
    by_cases h3:z ∈ (ψ o).target
    · exact ((u6.continuousAt.comp ((ψ o).continuousOn_symm.continuousAt ((ψ o).open_target.mem_nhds h3))).mul (Qu (Q9 (hψ o) h4.contMDiff h3) (Qc h4 (hψ o) h3)).continuousAt).congr (by
      filter_upwards [(ψ o).open_target.mem_nhds h3] with y hy;simp[hy])
    · have hnz:z ∉ ψ o '' tsupport qM:=λ ⟨x,hx,hxz⟩=>h3 (hxz ▸ (ψ o).map_source (hK hx))
      exact (W8 (y:=(0:O))).congr (by
       filter_upwards [uU.isClosed.isOpen_compl.mem_nhds hnz] with y hy
       by_cases hl:y ∈ (ψ o).target
       · simp only[Set.indicator_of_mem hl,Function.comp_apply,Q0 λ hm=>hy ⟨(ψ o).symm y,hm,(ψ o).right_inv hl⟩,Kn]
       · simp only[Set.indicator_of_notMem hl,Kn])
   exact vJ.integrable_of_hasCompactSupport (Z2 uU λ z hz=>by
    by_contra hn;apply hz
    by_cases h3:z ∈ (ψ o).target
    · simp[h3,Q0 λ hm=>hn ⟨(ψ o).symm z,hm,(ψ o).right_inv h3⟩]
    · simp[h3])
  have ud:(∫ z,(wα o u.fn z)^2)+∑ i:Fin d,∫ z,(fderiv O (wα o u.fn) z (xe i))^2 =
   ∫ z,((wα o u.fn z)^2+∑ i:Fin d,(fderiv O (wα o u.fn) z (xe i))^2):=by
   have vC:Integrable (λ z=>(wα o u.fn z)^2):=x2 hk.1.continuous hk.2.1;have vb:∀ i:Fin d,Integrable (λ z=>(fderiv O (wα o u.fn) z (xe i))^2):=λ i => ((xM i hk.1).continuous.pow 2).integrable_of_hasCompactSupport (xE (qm i hk.2.1) _ λ z h0=>by simp[h0])
   rw[Qy vC (Qx Finset.univ λ i _=>vb i),Ku Finset.univ λ i _=>vb i]
  rw[ud]
  calc _ <= ∫ z,C*(Set.indicator (ψ o).target (qM ∘ (ψ o).symm) z*xJ embed ψ o z):=
        XB uA (hJ.const_mul C) hpt
    _=C*∫ x,qM x ∂μ:=by rw[Qa,<-q4 h4 h9 (hψ o) u6 hK]
    _<=C*∫ x,eM x ∂μ:=j6 (XB (zg u6) (zg ul) λ x=>by
       dsimp[qM];refine Kk (u3 x) ?_
       by_cases hS:x ∈ (ψ o).source
       · simp[xp,hS,(hζo_bdd _).2]
       · simp[xp,hS]) he
    _=C*U1.h1Inner u u:=by
     congr 1;unfold U1.h1Inner;rw[kF h4 h9 u.smooth u.smooth];have vB:Integrable (λ x=>u.fn x*u.fn x) μ:=zg (u.smooth.continuous.mul u.smooth.continuous);have vA:Integrable (λ x=>wZ (d:=d) embed u.fn u.fn x) μ:=zg (Wm h4 u.smooth u.smooth);rw[<-Qy (f:=λ x=>u.fn x*u.fn x) (g:=λ x=>wZ (d:=d) embed u.fn u.fn x) vB vA];exact Qb (Qd _ λ x=>by dsimp only[eM];ring)
 choose Cw hCw_nn hCw using hwα_h1_le;choose Cp hCp_nn hCp using u5;have uz:∃ c₁ c₂:O,0 < c₁ ∧ 0 < c₂ ∧ ∀ u:U1 (d:=d) embed μ,c₁*wN ψ ρ 1 u.fn ≤ U1.h1Inner u u ∧
  U1.h1Inner u u<=c₂*wN ψ ρ 1 u.fn:=by
  choose Cχ1 hCχ1_nn hCχ1 using λ o:Fin K => qG 1 (hχ_info o).1 (hχ_info o).2.1 ((hχ_info o).2.2.1.trans (k8 (by norm_num) (by norm_num)));let ht:O:=(∑ o:Fin K,Cχ1 o*Cw o)+1;let uP:O:=(K:O)*(∑ o:Fin K,Cp o^2)+1;have uo:0 < ht:=by positivity [QR λ o (_:o ∈ Finset.univ)=>Q5 (hCχ1_nn o) (hCw_nn o)]
  have vo:0 < uP:=by positivity [QR λ o (_:o ∈ Finset.univ)=>Q4 (Cp o)]
  refine ⟨ht⁻¹,uP,inv_pos.mpr uo,vo,λ u=>⟨?_,?_⟩⟩
  · have vN:wN ψ ρ 1 u.fn<=ht*U1.h1Inner u u:=by
     unfold wN
     calc ∑ o:Fin K,xI 1 (xl (λ z=>(xx (ψ o) (ρ o) u.fn z:X)))
         ≤ ∑ o:Fin K,Cχ1 o*Cw o*U1.h1Inner u u:=yq λ o _=>by
           rw[<-hχ_wα o u.fn];have hh:=hwα_s o u.fn u.smooth;have h1:=(hCχ1 o (wα o u.fn) hh.1.continuous (qB 1 hh.1 hh.2.1 hh.2.2)).2;exact h1.trans (by rw[QF];exact Q3 (hCw o u) (hCχ1_nn o))
       _=(∑ o:Fin K,Cχ1 o*Cw o)*U1.h1Inner u u:=(Qr _ _ _).symm
       _<=ht*U1.h1Inner u u:=Q8 (by dsimp[ht];linarith) ((Qi λ x=>Q4 (u.fn x)).trans (kc h4 h9 u.smooth))
    calc ht⁻¹*wN ψ ρ 1 u.fn<=ht⁻¹*(ht*U1.h1Inner u u):=
          j6 vN (inv_nonneg.mpr uo.le)
      _=U1.h1Inner u u:=inv_mul_cancel_left₀ uo.ne' _
  · let core:=U1.h1Core h4 h9
    letI:NormedAddCommGroup (U1 (d:=d) embed μ):=core.toNormedAddCommGroup
    letI:InnerProductSpace O (U1 (d:=d) embed μ):=InnerProductSpace.ofCore core.toCore
    have u7:∀ o:Fin K,tsupport (xx (ψ o) (ρ o) u.fn) ⊆ Metric.ball (wL d) (3/8:O):=λ o =>
     (QD (λ z hz=>by
      by_contra hn;apply hz;rw[<-congrFun (hχ_wα o u.fn) z]
      have h0:Y o z=0:=j5 λ hm=>hn (Q6 ((hχ_info o).2.2.1 hm))
      simp[h0]) Wv).trans (Kp (by norm_num:(1/4:O) < 3/8))
    have ho:∀ o:Fin K,z0 (xx (ψ o) (ρ o) u.fn) ∧ Q1 (xx (ψ o) (ρ o) u.fn) ∧ tsupport (xx (ψ o) (ρ o) u.fn) ⊆ x9 d:=λ o=>xK hψ hρ_md hψ_tgt hρ_sub o u.smooth;let uα:Fin K->U1 (d:=d) embed μ:=λ o => ⟨xp (ψ o) (xx (ψ o) (ρ o) u.fn),(wc (hψ o) (ho o).1 (ho o).2.1 ((u7 o).trans (xG hψ_tgt o))).1⟩
    have vk:u=∑ o:Fin K,uα o:=by
     apply U1.ext;funext x
     have uI:(∑ o:Fin K,uα o).fn x=∑ o:Fin K,(uα o).fn x:=by
      clear*-;induction (Finset.univ:Finset (Fin K)) using Finset.cons_induction with
      | empty=>rfl
      | cons a s ha ih =>
        rw[Finset.sum_cons];change (uα a+∑ x ∈ s,uα x).fn x=_;rw[show ∀ (p q:U1 (d:=d) embed μ),(p+q).fn x=p.fn x+q.fn x from λ _ _=>rfl,ih];rw[Finset.sum_cons]
     rw[uI]
     have v8:∀ o:Fin K,(uα o).fn x=ρ o x*u.fn x:=λ o=>by
      by_cases hS:x ∈ (ψ o).source
      · simp[uα,xp,xx,hS,(ψ o).map_source hS,(ψ o).left_inv hS]
      · simp[uα,xp,hS,Q0 λ hm=>hS (hρ_src o hm)]
     simp_rw[v8,<-Qr,hρ_sum x,QW]
    have hD:∀ v:U1 (d:=d) embed μ,‖v‖=U1.h1Norm v:=λ v=>by
     have hsq:‖v‖^2=U1.h1Inner v v:=by rw[<-real_inner_self_eq_norm_sq];rfl
     rw[U1.h1Norm,<-hsq,Real.sqrt_sq (Q7 v)]
    have vP:U1.h1Norm u ≤ ∑ o:Fin K,Cp o*Z9 (xI 1 (xl (λ z=>(xx (ψ o) (ρ o) u.fn z:X)))):=by
     calc U1.h1Norm u=‖∑ o:Fin K,uα o‖:=by rw[<-hD u,vk]
       _ ≤ ∑ o:Fin K,‖uα o‖:=ZF _ _
       _ ≤ ∑ o:Fin K,Cp o*xj (xx (ψ o) (ρ o) u.fn):=KP λ o _=>by rw[hD];exact hCp o _ (ho o).1 (ho o).2.1 (u7 o)
       _=_:=Qf rfl λ o _=>by rw[xj,(k1 (wY 1 (ho o).1) (ho o).2.2).2]
    have vh:U1.h1Inner u u=(U1.h1Norm u)^2:=by rw[U1.h1Norm];exact (Qj ((Qi λ x=>Q4 (u.fn x)).trans (kc h4 h9 u.smooth))).symm
    rw[vh];have vV:=KU Finset.univ Cp (λ o=>Z9 (xI 1 (xl (λ z=>(xx (ψ o) (ρ o) u.fn z:X)))));have uh:∑ o:Fin K,(Z9 (xI 1 (xl (λ z=>(xx (ψ o) (ρ o) u.fn z:X)))))^2=wN ψ ρ 1 u.fn:=yp rfl λ o _=>Qj (wu _ _);rw[uh] at vV;have vH:0<=U1.h1Norm u:=yi _;have uF:(U1.h1Norm u)^2 ≤ (∑ o:Fin K,Cp o^2)*wN ψ ρ 1 u.fn:=(pow_le_pow_left₀ vH vP 2).trans vV;have hK1:1<=(K:O):=by exact_mod_cast uq
    have uy:0<=wN ψ ρ 1 u.fn:=yr λ _ _=>wu _ _;nlinarith only [uF,hK1,uy,QR λ o (_:o ∈ Finset.univ)=>Q4 (Cp o)]
 obtain ⟨ζb,hζb_cd,hζb_cs,hζb_bdd,hζb_one,hζb_sub⟩:=km (d:=d) (R_in:=1/4) (R_out:=3/8) (by norm_num) (by norm_num);have hζb_tgt:∀ U:Fin K,tsupport ζb ⊆ (ψ U).target:=λ U => hζb_sub.trans (xG hψ_tgt U);have hR:∀ (s:ℕ) (o U:Fin K) {a:Q2 d->O},z0 a->Q1 a->tsupport a ⊆ Metric.ball (wL d) (7/16:O) →
  ∃ C:O,0 ≤ C ∧ ∀ f:M->O,Z5 d M f->xI s (xm (λ z=>if z ∈ (ψ o).target ∧ (ψ o).symm z ∈ (ψ U).source
    then a z*xx (ψ U) (ρ U) f (ψ U ((ψ o).symm z)) else 0)) ≤
    C*xI s (xl (λ y=>(xx (ψ U) (ρ U) f y:X))):=by
  intro s o U a ha_cd ha_cs ha_sub;let W:Set (Q2 d):=(ψ o).target ∩ (ψ o).symm ⁻¹' (ψ U).source;let V:Set (Q2 d):=(ψ U).target ∩ (ψ U).symm ⁻¹' (ψ o).source;let τ:Q2 d->Q2 d:=ψ U ∘ (ψ o).symm;let τinv:Q2 d->Q2 d:=ψ o ∘ (ψ U).symm;have uc:IsOpen W:=(ψ o).continuousOn_symm.isOpen_inter_preimage (ψ o).open_target (ψ U).open_source;have ub:IsOpen V:=(ψ U).continuousOn_symm.isOpen_inter_preimage (ψ U).open_target (ψ o).open_source
  have hτ_im:τ '' W=V:=by
   ext y;constructor
   · rintro ⟨z,⟨hz1,hz2⟩,rfl⟩;exact ⟨(ψ U).map_source hz2,by simpa[τ,(ψ U).left_inv hz2] using (ψ o).map_target hz1⟩
   · rintro ⟨hy1,hy2⟩;exact ⟨ψ o ((ψ U).symm y),⟨(ψ o).map_source hy2,by simpa[(ψ o).left_inv hy2] using (ψ U).map_target hy1⟩,by simp[τ,(ψ o).left_inv hy2,(ψ U).right_inv hy1]⟩
  have hτ_linv:∀ z ∈ W,τinv (τ z)=z:=λ z ⟨hz1,hz2⟩=>by simp[τ,τinv,(ψ U).left_inv hz2,(ψ o).right_inv hz1]
  have hτ_rinv:∀ y ∈ τ '' W,τ (τinv y)=y:=λ y hy=>by rw[hτ_im] at hy;simp[τ,τinv,(ψ o).left_inv hy.2,(ψ U).right_inv hy.1]
  have hτ_cd:∀ z ∈ W,Kf O Z8 τ z:=λ z hz=>QS (hψ o) (hψ U) hz;have hτinv_cd:∀ y ∈ τ '' W,Kf O Z8 τinv y:=λ y hy=>by rw[hτ_im] at hy;exact QS (hψ U) (hψ o) hy
  let pζ:M->O:=xp (ψ U) ζb;have hpζ_s:=wc (hψ U) hζb_cd hζb_cs (hζb_tgt U);let b:Q2 d->O:=λ z=>if z ∈ W then a z*ζb (τ z) else 0
  have uk:b=λ z=>if z ∈ (ψ o).target then a z*pζ ((ψ o).symm z) else 0:=by
   funext z;by_cases h3:z ∈ (ψ o).target
   · by_cases uj:(ψ o).symm z ∈ (ψ U).source <;> simp[b,W,h3,uj,τ,pζ,xp]
   · simp[b,W,h3]
  have hG:tsupport a ∩ (ψ o).symm ⁻¹' tsupport pζ ⊆ W:=λ z ⟨uO,vR⟩ => ⟨h6 o (Q6 (ha_sub uO)),hpζ_s.2 vR⟩;have hB:tsupport a ∩ (ψ o).symm ⁻¹' tsupport pζ ⊆ x9 d:=λ z ⟨uO,_⟩=>hj (ha_sub uO);have ua:IsClosed (tsupport a ∩ (ψ o).symm ⁻¹' tsupport pζ):=((ψ o).continuousOn_symm.mono (ha_sub.trans (Metric.ball_subset_closedBall.trans (h6 o)))).preimage_isClosed_of_isClosed (zd a) (zd pζ)
  have hZ:tsupport b ⊆ tsupport a ∩ (ψ o).symm ⁻¹' tsupport pζ:=by
   rw[uk]
   exact QD (λ z hz=>by
    by_contra hn;apply hz
    by_cases h3:z ∈ (ψ o).target
    · by_cases uO:z ∈ tsupport a
      · have vR:(ψ o).symm z ∉ tsupport pζ:=λ hm=>hn ⟨uO,hm⟩
        simp[h3,Q0 vR]
      · simp[h3,Q0 uO]
    · simp[h3]) ua
  have v2:Q1 b:=Z2 ha_cs.isCompact ((QH _).trans (hZ.trans J4))
  have uZ:z0 b:=by
   rw[uk,z0i];intro z
   by_cases h3:z ∈ (ψ o).target
   · exact (ha_cd.contDiffAt.mul (Q9 (hψ o) hpζ_s.1 h3)).congr_of_eventuallyEq (by
     filter_upwards [(ψ o).open_target.mem_nhds h3] with y hy;simp only[if_pos hy,Pi.mul_apply,Function.comp_apply];rfl)
   · have hq:z ∉ tsupport a:=λ hm=>h3 (h6 o (Q6 (ha_sub hm)))
     exact (QB (c:=(0:O))).congr_of_eventuallyEq (by
      filter_upwards [(zd a).isOpen_compl.mem_nhds hq] with y hy
      by_cases hl:y ∈ (ψ o).target
      · simp only[if_pos hl,Q0 hy,Kn]
      · simp only[if_neg hl])
  obtain ⟨C,he,hC⟩:=qn s uc (by rw[hτ_im];exact ub)
   hτ_cd hτ_linv hτ_rinv hτinv_cd uZ v2 (hZ.trans hG) (hZ.trans hB)
  refine ⟨C,he,λ f hf_md=>?_⟩;have ho:=xK hψ hρ_md hψ_tgt hρ_sub U hf_md
  have ux:(λ z=>if z ∈ (ψ o).target ∧ (ψ o).symm z ∈ (ψ U).source
   then a z*xx (ψ U) (ρ U) f (ψ U ((ψ o).symm z)) else 0) =
   λ z=>b z*xx (ψ U) (ρ U) f (τ z):=by
   funext z;by_cases hz:z ∈ W
   · have h1:z ∈ (ψ o).target ∧ (ψ o).symm z ∈ (ψ U).source:=hz
     simp only[if_pos h1,b,if_pos hz,τ,Function.comp_apply]
     by_cases vd:ψ U ((ψ o).symm z) ∈ tsupport (xx (ψ U) (ρ U) f)
     · have hb1:ζb (ψ U ((ψ o).symm z))=1:=by
        apply hζb_one;apply Q6
        have hsub_β:tsupport (xx (ψ U) (ρ U) f) ⊆ Metric.ball (wL d) (1/4:O):=by
         rw[<-hχ_wα U f];exact (Qq λ y hy=>by by_contra hn;exact hy (by simp[Za hn])).trans (hχ_info U).2.2.1
        exact hsub_β vd
       rw[hb1];ring
     · simp[Q0 vd]
   · have h1:¬(z ∈ (ψ o).target ∧ (ψ o).symm z ∈ (ψ U).source):=hz
     simp[if_neg h1,b,if_neg hz]
  rw[show (λ z=>if z ∈ (ψ o).target ∧ (ψ o).symm z ∈ (ψ U).source
   then a z*xx (ψ U) (ρ U) f (ψ U ((ψ o).symm z)) else 0) =
   λ z=>b z*xx (ψ U) (ρ U) f (τ z) by funext z;exact congrFun ux z]
  exact hC _ ho.1 ho.2.1 ho.2.2
 have h8:∀ (s:ℕ) (o:Fin K) {a:Q2 d->O},z0 a->Q1 a->tsupport a ⊆ Metric.ball (wL d) (7/16:O) →
  ∃ C:O,0 ≤ C ∧ ∀ f:M->O,Z5 d M f->xI s (xm (λ z=>if z ∈ (ψ o).target then a z*f ((ψ o).symm z) else 0)) ≤
    C*wN ψ ρ s f:=by
  intro s o a ha_cd ha_cs ha_sub;choose Cβ hCβ_nn hCβ using λ U:Fin K=>hR s o U ha_cd ha_cs ha_sub;refine ⟨(K:O)*∑ U:Fin K,Cβ U,Q5 (QE K) (yr λ U _=>hCβ_nn U),λ f hf_md=>?_⟩
  let hb:Fin K->Q2 d->O:=λ U z =>
   if z ∈ (ψ o).target ∧ (ψ o).symm z ∈ (ψ U).source then a z*xx (ψ U) (ρ U) f (ψ U ((ψ o).symm z)) else 0
  have ug:(λ z=>if z ∈ (ψ o).target then a z*f ((ψ o).symm z) else 0) =
   λ z=>∑ U:Fin K,hb U z:=by
   funext z;by_cases h3:z ∈ (ψ o).target
   · simp only[if_pos h3]
     have vi:∀ U:Fin K,hb U z=a z*(ρ U ((ψ o).symm z)*f ((ψ o).symm z)):=λ U=>by
      by_cases uj:(ψ o).symm z ∈ (ψ U).source
      · simp[hb,h3,uj,xx,(ψ U).map_source uj,(ψ U).left_inv uj]
      · simp[hb,h3,uj,Q0 λ hm=>uj (hρ_src U hm)]
     simp_rw[vi,<-QF,<-Qr,<-Ql,hρ_sum,mul_one]
   · simp[h3,hb]
  have vj:∀ U:Fin K,Continuous (hb U) ∧ Summable (λ n:xL d=>xi n^s*‖xl (λ z=>(hb U z:X)) n‖^2):=λ U=>by
   have ho:=xK hψ hρ_md hψ_tgt hρ_sub U hf_md;let pf:M->O:=xp (ψ U) (xx (ψ U) (ρ U) f)
   have vg:=wc (hψ U) ho.1 ho.2.1 ((by
    rw[<-hχ_wα U f];exact (Qq λ y hy=>by by_contra hn;exact hy (by simp[Za hn])).trans (hχ_info U).2.2.1 :
     tsupport (xx (ψ U) (ρ U) f) ⊆ Metric.ball (wL d) (1/4:O)).trans (xG hψ_tgt U))
   have vO:hb U=λ z=>if z ∈ (ψ o).target then a z*pf ((ψ o).symm z) else 0:=by
    funext z;by_cases h3:z ∈ (ψ o).target
    · by_cases uj:(ψ o).symm z ∈ (ψ U).source <;> simp[hb,pf,xp,h3,uj]
    · simp[hb,h3]
   rw[vO]
   have uN:z0 (λ z=>if z ∈ (ψ o).target then a z*pf ((ψ o).symm z) else 0):=by
    rw[z0i];intro z
    by_cases h3:z ∈ (ψ o).target
    · exact (ha_cd.contDiffAt.mul (Q9 (hψ o) vg.1 h3)).congr_of_eventuallyEq (by
      filter_upwards [(ψ o).open_target.mem_nhds h3] with y hy;simp only[if_pos hy,Pi.mul_apply,Function.comp_apply];rfl)
    · have hq:z ∉ tsupport a:=λ hm=>h3 (h6 o (Q6 (ha_sub hm)))
      exact (QB (c:=(0:O))).congr_of_eventuallyEq (by
       filter_upwards [(zd a).isOpen_compl.mem_nhds hq] with y hy
       by_cases hl:y ∈ (ψ o).target
       · simp only[if_pos hl,Q0 hy,Kn]
       · simp only[if_neg hl])
   have hT:tsupport (λ z=>if z ∈ (ψ o).target then a z*pf ((ψ o).symm z) else 0) ⊆ tsupport a:=QD (λ z hz=>by by_contra hn;exact hz (by simp[Q0 hn])) (isClosed_tsupport a)
   exact ⟨uN.continuous,qB s uN (Z2 ha_cs.isCompact ((QH _).trans hT)) (hT.trans (ha_sub.trans hj))⟩
  rw[show (λ z=>if z ∈ (ψ o).target then a z*f ((ψ o).symm z) else 0) =
   λ z=>∑ U:Fin K,hb U z by funext z;exact congrFun ug z]
  have hO:=(wt (Finset.univ:Finset (Fin K)) s hb (λ U _=>(vj U).1) (λ U _=>(vj U).2)).2;simp only[KE,KD] at hO;refine hO.trans ?_;rw[QF];refine j6 ?_ (QE K)
  calc ∑ U:Fin K,xI s (xl (λ z=>(hb U z:X)))
      ≤ ∑ U:Fin K,Cβ U*xI s (xl (λ y=>(xx (ψ U) (ρ U) f y:X))):=yq λ U _=>hCβ U f hf_md
    _ ≤ ∑ U:Fin K,Cβ U*wN ψ ρ s f:=yq λ U _=>j6 (Zf (f:=λ γ=>xI s (xl (λ y=>(xx (ψ γ) (ρ γ) f y:X)))) (λ _ _=>wu _ _) (Qh U)) (hCβ_nn U)
    _=(∑ U:Fin K,Cβ U)*wN ψ ρ s f:=(Qr _ _ _).symm
 have hP:∀ s:ℕ,∃ E:O,0 ≤ E ∧ ∀ u:M->O,Z5 d M u →
  wN ψ ρ s (wM (d:=d) embed u)<=E*wN ψ ρ (s+2) u:=λ s=>by
  have hr:∀ o:Fin K,∃ Eα:O,0 ≤ Eα ∧ ∀ u:M->O,Z5 d M u →
   xI s (xl (λ z=>(xx (ψ o) (ρ o) (wM (d:=d) embed u) z:X))) ≤
    Eα*wN ψ ρ (s+2) u:=λ o=>by
   let b0:Q2 d->O:=λ z=>if z ∈ (ψ o).target then Y o z/xJ embed ψ o z else 0;have hY:tsupport b0 ⊆ tsupport (Y o):=QD (λ z hz=>by by_contra hn;exact hz (by simp[b0,Q0 hn])) (isClosed_tsupport (Y o))
   have h7:z0 b0:=by
    rw[z0i];intro z
    by_cases h3:z ∈ (ψ o).target
    · exact ((hχ_info o).1.contDiffAt.div (Qu (Q9 (hψ o) h4.contMDiff h3) (Qc h4 (hψ o) h3)) (KY (Qc h4 (hψ o) h3)).ne').congr_of_eventuallyEq (by
      filter_upwards [(ψ o).open_target.mem_nhds h3] with y hy;simp only[b0,if_pos hy,Pi.div_apply])
    · have hq:z ∉ tsupport (Y o):=λ hm =>
       h3 (h6 o (Q6 (xy ((hχ_info o).2.2.1 hm))))
      exact (QB (c:=(0:O))).congr_of_eventuallyEq (by
       filter_upwards [(zd (Y o)).isOpen_compl.mem_nhds hq] with y hy
       by_cases hl:y ∈ (ψ o).target
       · simp only[b0,if_pos hl,Q0 hy,zero_div]
       · simp only[b0,if_neg hl])
   have ut:Q1 b0:=Z2 (hχ_info o).2.1.isCompact ((QH _).trans hY);have uu:tsupport b0 ⊆ x9 d:=hY.trans ((hχ_info o).2.2.1.trans (k8 (by norm_num) (by norm_num)));have h5:∀ g:Q2 d->O,z0 g->z0 (λ z=>b0 z*g z) ∧ Q1 (λ z=>b0 z*g z) ∧ tsupport (λ z=>b0 z*g z) ⊆ x9 d:=λ g hg=>⟨h7.mul hg,x6 ut,xa uu⟩;choose Cm2 hCm2_nn hCm2 using λ i k:Fin d => qG s (h5 _ ((L o).ha_cd i k).neg).1 (h5 _ ((L o).ha_cd i k).neg).2.1 (h5 _ ((L o).ha_cd i k).neg).2.2
   choose Cm1 hCm1_nn hCm1 using λ k:Fin d =>
    let g:Q2 d->O:=λ z=>-(∑ i:Fin d,fderiv O ((L o).a i k) z (xe i))
    qG s (h5 g (KV λ i _=>xM i ((L o).ha_cd i k)).neg).1 (h5 g (KV λ i _=>xM i ((L o).ha_cd i k)).neg).2.1 (h5 g (KV λ i _=>xM i ((L o).ha_cd i k)).neg).2.2
   obtain ⟨Cm0,hi,vp⟩:=qG s (h5 _ (L o).hc_cd).1 (h5 _ (L o).hc_cd).2.1 (h5 _ (L o).hc_cd).2.2;obtain ⟨Cw_s,hW,uT⟩:=h8 (s+2) o hθ_cd hθ_cs hθ_sub;let hU:O:=4*((d:O)*(d:O)*(∑ i,∑ k,Cm2 i k)+(d:O)*(∑ k,Cm1 k)+Cm0);refine ⟨hU*Cw_s,Q5 (Q5 (by norm_num) (K2 (K2 (Q5 (Q5 (QE d) (QE d)) (QR λ _ _=>QR λ _ _=>hCm2_nn _ _)) (Q5 (QE d) (QR λ _ _=>hCm1_nn _))) hi)) hW,λ u hu=>?_⟩;let w:=wα o u;have hh:=hwα_s o u hu;have vw:xx (ψ o) (ρ o) (wM (d:=d) embed u) =
    λ z=>(∑ i:Fin d,∑ k:Fin d,(b0 z*(-(L o).a i k z))*fderiv O (λ y=>fderiv O w y (xe k)) z (xe i)) +(∑ k:Fin d,(b0 z*(-(∑ i:Fin d,fderiv O ((L o).a i k) z (xe i))))*fderiv O w z (xe k)) + (b0 z*(L o).c z)*w z:=by
    funext z
    by_cases hz:z ∈ tsupport (Y o)
    · have hF:z ∈ Metric.ball (wL d) (1/4:O):=(hχ_info o).2.2.1 hz
      have h3:z ∈ (ψ o).target:=by rw[hψ_tgt o];exact xy hF
      have uM:z ∈ Metric.closedBall (wL d) (13/32:O):=Q6 (xy hF)
      have va:w =ᶠ[𝓝 z] u ∘ (ψ o).symm:=by
       filter_upwards [Metric.isOpen_ball.mem_nhds (xy (s:=13/32) hF (by norm_num))] with y hy
       simp[w,wα,show y ∈ (ψ o).target by rw[hψ_tgt o];exact xy hy (by norm_num),hθ_one y (Q6 hy)]
      have uv:∀ k,(λ y=>fderiv O w y (xe k)) =ᶠ[𝓝 z] λ y=>fderiv O (u ∘ (ψ o).symm) y (xe k):=
       λ k=>by
        have hw2:∀ᶠ y in 𝓝 z,w =ᶠ[𝓝 y] u ∘ (ψ o).symm:=va.eventually_nhds
        filter_upwards [hw2] with y hy;rw[hy.fderiv_eq]
      have vX:=Yk h4 (kM ((ψ o).symm z)) (hψ o) hu
       (Qv _ ((ψ o).symm z)) ((ψ o).map_target h3)
      rw[(ψ o).right_inv h3] at vX;have ur:laplaceBeltrami (embed ∘ (ψ o).symm) (u ∘ (ψ o).symm) z =
       (xJ embed ψ o z)⁻¹*∑ i:Fin d,∑ k:Fin d,((L o).a i k z*fderiv O (λ y=>fderiv O w y (xe k)) z (xe i) +
         fderiv O ((L o).a i k) z (xe i)*fderiv O w z (xe k)):=by
       unfold laplaceBeltrami;congr 1;refine yp rfl λ i _=>?_;have v9:(λ y=>volumeDensity (embed ∘ (ψ o).symm) y*∑ k,((metricMatrix (embed ∘ (ψ o).symm) y)⁻¹) i k * fderiv O (u ∘ (ψ o).symm) y (coordinateVector k)) =ᶠ[𝓝 z]
        λ y=>∑ k,(L o).a i k y*fderiv O w y (xe k):=by
        filter_upwards [Metric.isOpen_ball.mem_nhds (xy (s:=13/32) hF (by norm_num)),eventually_all.mpr uv] with y hy hyd
        simp only[Ql];refine Qf rfl λ k _=>?_;rw[(hL_eq o y (Q6 hy)).1 i k,hyd k];simp[xe,coordinateVector];ring
       rw[v9.fderiv_eq];have hhd:∀ k:Fin d,X0 O (λ y=>(L o).a i k y*fderiv O w y (xe k)) z:=λ k => (((L o).ha_cd i k).differentiable (by simp) z).mul ((xM k hh.1).differentiable (by simp) z);have hL:=W5 λ k (_:k ∈ Finset.univ)=>(hhd k).hasFDerivAt;rw[hL.fderiv];simp only[XG];refine yp rfl λ k _=>?_;have ue:=((((L o).ha_cd i k).differentiable (by simp) z).hasFDerivAt.mul (xc (xM k hh.1) z)).fderiv;change fderiv O ((L o).a i k*λ y=>fderiv O w y (xe k)) z (coordinateVector i)=_;rw[ue,Wy,Wb,Wb];dsimp only[xe,coordinateVector,smul_eq_mul];ring
      have uK:=KY (Qc h4 (hψ o) h3);have hwz:w z=u ((ψ o).symm z):=by simp[w,wα,h3,hθ_one z uM]
      simp only[xx,if_pos h3,wM,vX,ur,b0,(hL_eq o z uM).2,hwz,show Y o z=ρ o ((ψ o).symm z) by simp[Y,xx,h3]];simp only[Qz,Wx,neg_mul,KO,Ql,Qr];have hT1 : -(ρ o ((ψ o).symm z)*((xJ embed ψ o z)⁻¹ * ∑ i:Fin d,∑ k:Fin d,(L o).a i k z*fderiv O (λ y=>fderiv O w y (xe k)) z (xe i))) =
       ∑ i:Fin d,∑ k:Fin d,(ρ o ((ψ o).symm z)/xJ embed ψ o z*-(L o).a i k z) * fderiv O (λ y=>fderiv O w y (xe k)) z (xe i):=by
       simp only[Xm,Ql,<-KO];exact Qf rfl λ i _=>Qf rfl λ k _=>by ring
      have hT2 : -(ρ o ((ψ o).symm z)*((xJ embed ψ o z)⁻¹ * ∑ i:Fin d,∑ k:Fin d,fderiv O ((L o).a i k) z (xe i)*fderiv O w z (xe k))) =
       ∑ k:Fin d,∑ i:Fin d,-(ρ o ((ψ o).symm z)/xJ embed ψ o z * fderiv O ((L o).a i k) z (xe i))*fderiv O w z (xe k):=by
       rw[Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)];simp only[Xm,Ql,<-KO];exact Qf rfl λ k _=>Qf rfl λ i _=>by ring
      have ui:=uK.ne';have vr : -(ρ o ((ψ o).symm z)*((xJ embed ψ o z)⁻¹ * ∑ i:Fin d,∑ k:Fin d,fderiv O ((L o).a i k) z (xe i)*fderiv O w z (xe k))) =
       ∑ k:Fin d,(ρ o ((ψ o).symm z)/xJ embed ψ o z * -(∑ i:Fin d,fderiv O ((L o).a i k) z (xe i)))*fderiv O w z (xe k):=by
       rw[hT2];exact Qf rfl λ k _=>by rw[mul_neg,neg_mul,Ql,Qr,<-KO];exact Qf rfl λ i _=>by ring
      rw[<-hT1,<-vr];have hcv:ρ o ((ψ o).symm z)/xJ embed ψ o z*xJ embed ψ o z=ρ o ((ψ o).symm z):=div_mul_cancel₀ _ ui;rw[hcv];have uV:ρ o ((ψ o).symm z)*∑ i:Fin d,∑ k:Fin d,(xJ embed ψ o z)⁻¹*((L o).a i k z*fderiv O (λ y=>fderiv O w y (xe k)) z (xe i)) =
       ρ o ((ψ o).symm z)*(xJ embed ψ o z)⁻¹*∑ i:Fin d,∑ k:Fin d,(L o).a i k z*fderiv O (λ y=>fderiv O w y (xe k)) z (xe i):=by
       simp only[Ql];exact Qf rfl λ _ _=>Qf rfl λ _ _=>by ring
      have uW:ρ o ((ψ o).symm z)*∑ i:Fin d,∑ k:Fin d,(xJ embed ψ o z)⁻¹*(fderiv O ((L o).a i k) z (xe i)*fderiv O w z (xe k)) =
       ρ o ((ψ o).symm z)*(xJ embed ψ o z)⁻¹*∑ i:Fin d,∑ k:Fin d,fderiv O ((L o).a i k) z (xe i)*fderiv O w z (xe k):=by
       simp only[Ql];exact Qf rfl λ _ _=>Qf rfl λ _ _=>by ring
      rw[Yz,Wx,uV,uW];ring
    · have uY:b0 z=0:=by simp[b0,Q0 hz]
      have vI:xx (ψ o) (ρ o) (wM (d:=d) embed u) z=0:=by
       by_cases h3:z ∈ (ψ o).target
       · have hρ0:ρ o ((ψ o).symm z)=0:=by simpa[Y,xx,h3] using Q0 hz
         simp[xx,h3,hρ0]
       · simp[xx,h3]
      simp[vI,uY]
   rw[show (λ z=>(xx (ψ o) (ρ o) (wM (d:=d) embed u) z:X)) =
    λ z=>(((∑ i:Fin d,∑ k:Fin d,(b0 z*(-(L o).a i k z))*fderiv O (λ y=>fderiv O w y (xe k)) z (xe i)) +(∑ k:Fin d,(b0 z*(-(∑ i:Fin d,fderiv O ((L o).a i k) z (xe i))))*fderiv O w z (xe k)) + (b0 z*(L o).c z)*w z:O):X) by funext z;exact congrArg XW (congrFun vw z)]
   have uL:=qB (s+2) hh.1 hh.2.1 hh.2.2;have vQ:=(wV (s₁:=s) (s₂:=s+2) (by omega) uL).1;have hN:∀ k,Summable (λ n:xL d=>xi n^(s+1)*‖xl (λ z=>(fderiv O w z (xe k):X)) n‖^2) ∧xI (s+1) (xl (λ z=>(fderiv O w z (xe k):X))) ≤ xI (s+2) (xm w):=λ k => qR (s+1) k (wY 1 hh.1) hh.2.2 uL
   have u1:∀ i k,Summable (λ n:xL d=>xi n^s*‖xl (λ z=>(fderiv O (λ y=>fderiv O w y (xe k)) z (xe i):X)) n‖^2) ∧xI s (xl (λ z=>(fderiv O (λ y=>fderiv O w y (xe k)) z (xe i):X))) ≤ xI (s+2) (xm w):=λ i k =>
    let h1:=qR s i (wY 1 (xM k hh.1)) (xu k hh.2.2) (hN k).1
    ⟨h1.1,h1.2.trans (hN k).2⟩
   have u2:∀ k,Summable (λ n:xL d=>xi n^s*‖xl (λ z=>(fderiv O w z (xe k):X)) n‖^2) ∧xI s (xl (λ z=>(fderiv O w z (xe k):X))) ≤ xI (s+2) (xm w):=λ k =>
    let h1:=wV (s₁:=s) (s₂:=s+1) (by omega) (hN k).1
    ⟨h1.1,h1.2.trans (hN k).2⟩
   have g1:=λ i k=>hCm2 i k _ (xM i (xM k hh.1)).continuous (u1 i k).1;have g0:=λ k=>hCm1 k _ (xM k hh.1).continuous (u2 k).1;have vZ:=vp _ hh.1.continuous vQ;have us:=λ i=>wt (Finset.univ:Finset (Fin d)) s (λ k z=>(b0 z*(-(L o).a i k z))*fderiv O (λ y=>fderiv O w y (xe k)) z (xe i))
    (λ k _=>(h7.continuous.mul ((L o).ha_cd i k).continuous.neg).mul (xM i (xM k hh.1)).continuous) (λ k _=>(g1 i k).1)
   have uW:=wt (Finset.univ:Finset (Fin d)) s (λ i z=>∑ k,(b0 z*(-(L o).a i k z))*fderiv O (λ y=>fderiv O w y (xe k)) z (xe i))
    (λ i _=>K0 _ λ k _=>(h7.continuous.mul ((L o).ha_cd i k).continuous.neg).mul (xM i (xM k hh.1)).continuous) (λ i _=>(us i).1)
   have uV:=wt (Finset.univ:Finset (Fin d)) s (λ k z=>(b0 z*(-(∑ i,fderiv O ((L o).a i k) z (xe i))))*fderiv O w z (xe k))
    (λ k _=>(h7.continuous.mul (K0 _ λ i _=>(xM i ((L o).ha_cd i k)).continuous).neg).mul (xM k hh.1).continuous) (λ k _=>(g0 k).1)
   have uS:=wB s (K0 _ λ i _=>K0 _ λ k _=>(h7.continuous.mul ((L o).ha_cd i k).continuous.neg).mul (xM i (xM k hh.1)).continuous)
    (K0 _ λ k _=>(h7.continuous.mul (K0 _ λ i _=>(xM i ((L o).ha_cd i k)).continuous).neg).mul (xM k hh.1).continuous) uW.1 uV.1
   have hA:=wB s ((K0 _ λ i _=>K0 _ λ k _=>(h7.continuous.mul ((L o).ha_cd i k).continuous.neg).mul (xM i (xM k hh.1)).continuous).add
    (K0 _ λ k _=>(h7.continuous.mul (K0 _ λ i _=>(xM i ((L o).ha_cd i k)).continuous).neg).mul (xM k hh.1).continuous)) ((h7.continuous.mul (L o).hc_cd.continuous).mul hh.1.continuous) uS.1 vZ.1
   simp only[KE,KD] at us uW uV;have vv:xI s (xm (λ z=>∑ i,∑ k,(b0 z*(-(L o).a i k z))*fderiv O (λ y=>fderiv O w y (xe k)) z (xe i))) ≤
    (d:O)*(d:O)*(∑ i,∑ k,Cm2 i k)*xI (s+2) (xm w):=by
    refine uW.2.trans ?_;rw[QF,QF];refine j6 ?_ (QE d)
    calc ∑ i:Fin d,_ ≤ ∑ i:Fin d,(d:O)*(∑ k,Cm2 i k)*xI (s+2) (xm w):=
          yq λ i _=>(us i).2.trans (by
            rw[QF];refine Q3 ?_ (QE d)
            rw[Qr];exact KP λ k _=>(g1 i k).2.trans (Q3 (u1 i k).2 (hCm2_nn i k)))
      _=(d:O)*((∑ i,∑ k,Cm2 i k)*xI (s+2) (xm w)):=by rw[<-Qr,<-Ql,QF]
   have vu:xI s (xm (λ z=>∑ k,(b0 z*(-(∑ i,fderiv O ((L o).a i k) z (xe i))))*fderiv O w z (xe k))) ≤
    (d:O)*(∑ k,Cm1 k)*xI (s+2) (xm w):=
    uV.2.trans (by
     rw[QF];refine Q3 ?_ (QE d)
     rw[Qr];exact KP λ k _=>(g0 k).2.trans (Q3 (u2 k).2 (hCm1_nn k)))
   have vt:xI s (xm (λ z=>(b0 z*(L o).c z)*w z)) ≤
    Cm0*xI (s+2) (xm w):=
    vZ.2.trans (j6 (wV (s₁:=s) (s₂:=s+2) (by omega) uL).2 hi)
   have uJ:xI s (xm (λ z=>(∑ i,∑ k,(b0 z*(-(L o).a i k z))*fderiv O (λ y=>fderiv O w y (xe k)) z (xe i)) +(∑ k,(b0 z*(-(∑ i,fderiv O ((L o).a i k) z (xe i))))*fderiv O w z (xe k)) +
    (b0 z*(L o).c z)*w z))<=hU*xI (s+2) (xm w):=by
    have hsum_nn:0 ≤ (∑ i,∑ k,Cm2 i k):=yr λ i _=>yr λ k _=>hCm2_nn i k;have hsum1_nn:0 ≤ ∑ k,Cm1 k:=yr λ k _=>hCm1_nn k;have vm:0<=xI (s+2) (xm w):=wu _ _;have uR:0<=Cm0*xI (s+2) (xm w):=Q5 hi vm
    have hA':xI s (xm (λ z=>(∑ i,∑ k,(b0 z*(-(L o).a i k z))*fderiv O (λ y=>fderiv O w y (xe k)) z (xe i)) +(∑ k,(b0 z*(-(∑ i,fderiv O ((L o).a i k) z (xe i))))*fderiv O w z (xe k)) +
     (b0 z*(L o).c z)*w z)) ≤
     4*((d:O)*(d:O)*(∑ i,∑ k,Cm2 i k)*xI (s+2) (xm w)) +4*((d:O)*(∑ k,Cm1 k)*xI (s+2) (xm w)) +
     2*(Cm0*xI (s+2) (xm w)):=by
     have h1:xI s (xm (λ z=>(∑ i,∑ k,(b0 z*(-(L o).a i k z))*fderiv O (λ y=>fderiv O w y (xe k)) z (xe i)) +(∑ k,(b0 z*(-(∑ i,fderiv O ((L o).a i k) z (xe i))))*fderiv O w z (xe k)) +
      (b0 z*(L o).c z)*w z)) ≤
      2*xI s (xm (λ z=>(∑ i,∑ k,(b0 z*(-(L o).a i k z))*fderiv O (λ y=>fderiv O w y (xe k)) z (xe i)) +(∑ k,(b0 z*(-(∑ i,fderiv O ((L o).a i k) z (xe i))))*fderiv O w z (xe k)))) +
      2*xI s (xm (λ z=>(b0 z*(L o).c z)*w z)):=hA.2
     have h2:xI s (xm (λ z=>(∑ i,∑ k,(b0 z*(-(L o).a i k z))*fderiv O (λ y=>fderiv O w y (xe k)) z (xe i)) +(∑ k,(b0 z*(-(∑ i,fderiv O ((L o).a i k) z (xe i))))*fderiv O w z (xe k)))) ≤
      2*xI s (xm (λ z=>∑ i,∑ k,(b0 z*(-(L o).a i k z))*fderiv O (λ y=>fderiv O w y (xe k)) z (xe i))) +2*xI s (xm (λ z=>∑ k,(b0 z*(-(∑ i,fderiv O ((L o).a i k) z (xe i))))*fderiv O w z (xe k))):=uS.2
     exact h1.trans (KM (Q3 (h2.trans (KM (Q3 vv (by norm_num)) (Q3 vu (by norm_num)))) (by norm_num)) (Q3 vt (by norm_num))) |>.trans_eq (by ring)
    dsimp[hU];nlinarith only [hA',uR]
   have hX:0<=hU:=by
    have h1:0 ≤ ∑ i,∑ k,Cm2 i k:=yr λ i _=>yr λ k _=>hCm2_nn i k;have h2:0 ≤ ∑ k,Cm1 k:=yr λ k _=>hCm1_nn k;dsimp[hU];exact Q5 (by norm_num) (K2 (K2 (Q5 (Q5 (QE d) (QE d)) h1) (Q5 (QE d) h2)) hi)
   exact uJ.trans ((Q3 (uT u hu) hX).trans_eq (by ring))
  choose Eα hEα_nn hEα using hr;refine ⟨∑ o,Eα o,yr λ o _=>hEα_nn o,λ u hu=>?_⟩;unfold wN;rw[Qr];exact KP λ o _=>hEα o u hu
 have vz:∀ j:ℕ,∃ D:O,0 ≤ D ∧ ∀ u:U1 (d:=d) embed μ,∫ x,((wM (d:=d) embed)^[j] u.fn x)^2 ∂μ ≤ D*wN ψ ρ (2*j) u.fn:=by
  have hQ:∃ D0:O,0 ≤ D0 ∧ ∀ v:M->O,Z5 d M v →∫ x,(v x)^2 ∂μ ≤ D0*wN ψ ρ 0 v:=wj h4 h9 hψ hψ_tgt hρ_md hρ_sum hρ_sub hρ_src hv1 (λ o z hz=>(hvol_bd o z hz).2)
  have u4:∀ j s:ℕ,∃ E:O,0 ≤ E ∧ ∀ u:M->O,Z5 d M u->wN ψ ρ s ((wM (d:=d) embed)^[j] u) ≤ E*wN ψ ρ (s+2*j) u:=λ j=>by
   induction j with
   | zero=>intro s;exact ⟨1,X3,λ u _=>by simp⟩
   | succ j ih =>
     intro s;obtain ⟨E1,vT,h1⟩:=hP s;obtain ⟨E2,hE2,h2⟩:=ih (s+2);refine ⟨E1*E2,Q5 vT hE2,λ u hu=>?_⟩;rw[Wo];exact ((h1 _ (qj h4 j hu)).trans (Q3 (h2 u hu) vT)).trans_eq (by rw[show s+2*(j+1)=(s+2)+2*j by omega];ring)
  obtain ⟨D0,vS,h0⟩:=hQ;intro j;obtain ⟨E,hE,hEj⟩:=u4 j 0;refine ⟨D0*E,Q5 vS hE,λ u=>?_⟩;exact ((h0 _ (qj h4 j u.smooth)).trans (Q3 (hEj u.fn u.smooth) vS)).trans_eq (by simp[QF])
 have vL:∀ f:U1 (d:=d) embed μ,∃ u:U1 (d:=d) embed μ,wM (d:=d) embed u.fn=f.fn:=λ f =>
  xk h4 h9 hψ hψ_tgt hρ_md hρ_sum hρ_sub hρ_src hθ_one hχ_info
   hζb_cd hζb_cs hζb_one hζb_tgt hL_eq (λ _ _=>rfl) (λ _ _=>rfl)
   hwα_s hgα_s hχ_wα hCw_nn hCw hCp hI f
 have vs:∀ j:ℕ,∃ C:O,0 ≤ C ∧ ∀ u:U1 (d:=d) embed μ,wN ψ ρ (2*j) u.fn ≤ C*∫ x,((wM (d:=d) embed)^[j] u.fn x)^2 ∂μ:=λ j=>by
  induction j with
  | zero =>
    refine ⟨∑ o,(v0 o)⁻¹,yr λ o _=>inv_nonneg.mpr (hv0 o).le,λ u=>?_⟩;unfold wN;rw[Qr];refine yq λ o _=>?_;have ho:=xK hψ hρ_md hψ_tgt hρ_sub o u.smooth;have u8:tsupport (xx (ψ o) (ρ o) u.fn) ⊆ Metric.ball (wL d) (1/4:O):=by rw[<-hχ_wα o u.fn];exact (Qq λ y hy=>by by_contra hn;exact hy (by simp[Za hn])).trans (hχ_info o).2.2.1
    rw[qO ho.1.continuous ho.2.2];let p:M->O:=xp (ψ o) (xx (ψ o) (ρ o) u.fn);have vf:=wc (hψ o) ho.1 ho.2.1 (u8.trans (xG hψ_tgt o));have uB:=vf.1.continuous
    have vD:∫ z,(xx (ψ o) (ρ o) u.fn z)^2<=(v0 o)⁻¹*∫ x,(p x)^2 ∂μ:=by
     rw[q4 h4 h9 (hψ o) (g:=λ x=>(p x)^2) (uB.pow 2) ((Qq λ x hx=>by by_contra hn;exact (Function.mem_support.mp hx) (by rw[show p x=0 from Za hn];ring)).trans vf.2),<-Qa]
     have hJ:Integrable (λ z=>Set.indicator (ψ o).target ((λ x=>(p x)^2) ∘ (ψ o).symm) z*xJ embed ψ o z):=by
      have hc:Continuous (λ z=>Set.indicator (ψ o).target ((λ x=>(p x)^2) ∘ (ψ o).symm) z*xJ embed ψ o z):=by
       rw[Ki];intro z
       by_cases h3:z ∈ (ψ o).target
       · exact (((uB.pow 2).continuousAt.comp ((ψ o).continuousOn_symm.continuousAt ((ψ o).open_target.mem_nhds h3))).mul (Qu (Q9 (hψ o) h4.contMDiff h3) (Qc h4 (hψ o) h3)).continuousAt).congr (by
         filter_upwards [(ψ o).open_target.mem_nhds h3] with y hy;rw[Set.indicator_of_mem hy];rfl)
       · exact (W8 (y:=(0:O))).congr (by
          filter_upwards [ho.2.1.isCompact.isClosed.isOpen_compl.mem_nhds λ hm => h3 (by rw[hψ_tgt o];exact xy (u8 hm))] with y hy
          by_cases hl:y ∈ (ψ o).target
          · simp[Set.indicator_of_mem hl,p,xp,(ψ o).map_target hl,(ψ o).right_inv hl,Q0 hy]
          · simp[Set.indicator_of_notMem hl])
      exact hc.integrable_of_hasCompactSupport (Z2 ho.2.1.isCompact λ z hz=>by
       by_contra hn;apply hz;by_cases h3:z ∈ (ψ o).target
       · simp[h3,p,xp,(ψ o).map_target h3,(ψ o).right_inv h3,Q0 hn]
       · simp[h3])
     refine QA (Qd _ λ _=>Q4 _) (hJ.const_mul _) (Qd _ λ z=>by
       by_cases hz:z ∈ tsupport (xx (ψ o) (ρ o) u.fn)
       · have hF:=u8 hz
         have h3:z ∈ (ψ o).target:=by rw[hψ_tgt o];exact xy hF
         simp only[Set.indicator_of_mem h3,Function.comp_apply,p,xp,(ψ o).map_target h3,(ψ o).right_inv h3];have hv:=(hvol_bd o z (Q6 (xy hF))).1;have h1:=j6 hv (Q5 (inv_nonneg.mpr (hv0 o).le) (Q4 (xx (ψ o) (ρ o) u.fn z)));have u0:(v0 o)⁻¹*(xx (ψ o) (ρ o) u.fn z)^2*v0 o=(xx (ψ o) (ρ o) u.fn z)^2:=by field_simp [(hv0 o).ne']
         rw[QF] at h1;exact u0.symm.le.trans (by rw[QF];exact Q3 (Q3 hv (Q4 _)) (inv_nonneg.mpr (hv0 o).le))
       · simp[Q0 hz];refine Q5 (inv_nonneg.mpr (hv0 o).le) ?_
         by_cases h3:z ∈ (ψ o).target
         · simp[h3];exact Q5 (Q4 _) (KY (Qc h4 (hψ o) h3)).le
         · simp[h3])
    have vE:∫ x,(p x)^2 ∂μ <= ∫ x,(u.fn x)^2 ∂μ:=
     XB (io_cs2 uB) (io_cs2 u.smooth.continuous) λ x=>by
       by_cases hS:x ∈ (ψ o).source
       · simp only[p,xp,xx,if_pos hS,(ψ o).map_source hS,(ψ o).left_inv hS,if_true,QG]
         have hρ1:ρ o x<=1:=(Zf (λ U _=>hρ_nn U x) (Qh o)).trans_eq (hρ_sum x);have hρ_sq:(ρ o x)^2<=1:=by nlinarith [hρ_nn o x,hρ1,Q4 (ρ o x)]
         change (ρ o x)^2*(u.fn x)^2<=(u.fn x)^2;exact Kk (Q4 _) hρ_sq
       · simp[p,xp,hS,Q4]
    exact vD.trans (j6 vE (inv_nonneg.mpr (hv0 o).le))
  | succ j ih =>
    obtain ⟨Cj,up,hCj⟩:=ih;have hr:∀ o:Fin K,∃ Cα:O,0 ≤ Cα ∧ ∀ u:U1 (d:=d) embed μ,xI (2*(j+1)) (xl (λ z=>(xx (ψ o) (ρ o) u.fn z:X))) ≤
      Cα*∫ x,((wM (d:=d) embed)^[j+1] u.fn x)^2 ∂μ:=λ o=>by
     obtain ⟨C,he,hC⟩:=qx (d:=d) hI (2*j) (R_in:=1/4) (R_U:=3/8) (ρ:=1/32) (R_out:=7/16) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (L o) (hχ_info o).1 (hχ_info o).2.1 (hχ_info o).2.2.2 (hχ_info o).2.2.1
     obtain ⟨Cg,hV,hCg⟩:=h8 (2*j) o (a:=λ z=>S z*xJ embed ψ o z) (by
       rw[z0i];intro z;by_cases h3:z ∈ (ψ o).target
       · exact hθ_cd.contDiffAt.mul (Qu (Q9 (hψ o) h4.contMDiff h3) (Qc h4 (hψ o) h3))
       · exact (QB (c:=(0:O))).congr_of_eventuallyEq (by
         filter_upwards [hθ_cs.isCompact.isClosed.isOpen_compl.mem_nhds λ hm=>h3 (h6 o (Q6 (hθ_sub hm)))] with y hy;simp only[Q0 hy,Kn]))
      (x6 hθ_cs) (xa hθ_sub)
     refine ⟨C*(Cw o+Cg*Cj),Q5 he (K2 (hCw_nn o) (Q5 hV up)),λ u=>?_⟩;let Au:U1 (d:=d) embed μ:=⟨wM (d:=d) embed u.fn,k4 h4 u.smooth⟩;let B:O:=Z9 (xI 1 (xl (λ z=>(wα o u.fn z:X))));let G:O:=Z9 (xI (2*j) (xl (λ z=>(gα o Au.fn z:X))));have vM:∀ h,U2.shift (L o) 0 h=L o:=λ _=>by cases L o;simp[U2.shift]
     have uC:=hC (by norm_num) 0 (by simp) (g:=λ _=>gα o Au.fn) (w:=λ _=>wα o u.fn) (ε:=λ _=>0)
      (B:=B) (G:=G) (uw:=xm (xx (ψ o) (ρ o) u.fn)) (Qm _) (Qm _) (λ _=>Xz) KS (λ _=>hgα_s o Au.fn Au.smooth) (λ _=>hwα_s o u.fn u.smooth) (λ _=>ZK (Qj (wu _ _)).symm) (λ _=>ZK (Qj (wu _ _)).symm) (λ _ _=>by simp only[Ws,Ky,zero_add,xI];simp[xl]) (λ _ _=>by simp only[Ws,Ky,zero_add,xI];simp[xl]) (λ n=>by rw[show (λ z=>Y o z*wα o u.fn z)=xx (ψ o) (ρ o) u.fn by funext z;exact congrFun (hχ_wα o u.fn) z];exact KS) (λ _ Q hφ_cd hφ_cs hφ_sub=>by
       simp only[vM,Kn,abs_nonpos_iff];have vc:=qH h4 h9 (hψ o) (hψ_tgt o) (hL_eq o) hθ_one hφ_cd hφ_cs hφ_sub u Au;have uE:wE (U2.shift (L o) 0 (λ z hz=>by simpa using Qs (by norm_num:(3/8:O)<=7/16) hz)) (gα o Au.fn) (wα o u.fn) Q =
        wE (L o) (gα o Au.fn) (wα o u.fn) Q:=by
        unfold wE U2.shift;simp
       rw[uE];dsimp only at vc
       exact vc.trans (by unfold U1.h1Inner;rw[kP h4 h9 u.smooth (wc (hψ o) hφ_cd hφ_cs (hφ_sub.trans (xG hψ_tgt o))).1,Ws]))
     have hB2:B^2<=Cw o*∫ x,((wM (d:=d) embed)^[j+1] u.fn x)^2 ∂μ:=by
      dsimp[B];rw[Qj (wu _ _)];refine (hCw o u).trans (j6 ?_ (hCw_nn o));exact (kb h4 h9 u).2.trans (qs h4 h9 (show 1<=j+1 by omega) u)
     have hG2:G^2<=Cg*Cj*∫ x,((wM (d:=d) embed)^[j+1] u.fn x)^2 ∂μ:=by
      dsimp[G];rw[Qj (wu _ _)];have h1:=hCg Au.fn Au.smooth;have h2:=hCj Au;have u4:(wM (d:=d) embed)^[j] Au.fn=(wM (d:=d) embed)^[j+1] u.fn:=by rw[Ks]
      rw[u4] at h2;exact h1.trans (by rw[QF];exact Q3 h2 hV)
     exact (uC.2.trans (Q3 (KM hB2 hG2) he)).trans_eq (by ring)
    choose Cα hCα_nn hCα using hr;refine ⟨∑ o,Cα o,yr λ o _=>hCα_nn o,λ u=>?_⟩;unfold wN;rw[Qr];exact KP λ o _=>hCα o u
 exact ⟨uz,vz,vL,vs⟩
end
noncomputable section
section
variable {d e:ℕ}{M:Type}
 [Zt M][T2Space M][Zs M][Zk M]
 [ChartedSpace (Q2 d) M][IsManifold (𝓘(O,Q2 d)) Z8 M]
 {embed:M->Ambient e}(hemb:Z7 d embed)
include hemb
lemma ke (k:ℕ) {u v:M->O}(hu:Z5 d M u) (hv:Z5 d M v):(wM (d:=d) embed)^[k] (u+v)=(wM (d:=d) embed)^[k] u+(wM (d:=d) embed)^[k] v:=by
 induction k generalizing u v with
 | zero=>rfl
 | succ k ih =>
   simp only[Ks];rw[w5 hemb hu hv];exact ih (k4 hemb hu) (k4 hemb hv)
lemma qY (k:ℕ) (a:O) {u:M->O}(hu:Z5 d M u):(wM (d:=d) embed)^[k] (a • u)=a • (wM (d:=d) embed)^[k] u:=by
 induction k generalizing u with
 | zero=>rfl
 | succ k ih =>
   simp only[Ks];rw[kL hemb a hu];exact ih (k4 hemb hu)
end
structure U3 {d e:ℕ}{M:Type}
 [Zt M][T2Space M][Zs M][Zk M]
 [ChartedSpace (Q2 d) M][IsManifold (𝓘(O,Q2 d)) Z8 M]
 [Zm M][Zb M] (embed:M->Ambient e) (μ:Measure M) (k:ℕ) where
 fn:M->O
 smooth:Z5 d M fn
namespace U3
variable {d e:ℕ}{M:Type}
 [Zt M][T2Space M][Zs M][Zk M]
 [ChartedSpace (Q2 d) M][IsManifold (𝓘(O,Q2 d)) Z8 M]
 [Zm M][Zb M]
 {embed:M->Ambient e}{μ:Measure M}{k:ℕ}
lemma ext {u v:U3 (d:=d) embed μ k}(h:u.fn=v.fn):u=v:=by cases u;cases v;congr
instance:Zero (U3 (d:=d) embed μ k):=⟨⟨0,KA⟩⟩
instance:Add (U3 (d:=d) embed μ k):=⟨λ u v=>⟨u.fn+v.fn,u.smooth.add v.smooth⟩⟩
instance:Neg (U3 (d:=d) embed μ k):=⟨λ u=>⟨-u.fn,u.smooth.neg⟩⟩
instance:Sub (U3 (d:=d) embed μ k):=⟨λ u v=>⟨u.fn-v.fn,u.smooth.sub v.smooth⟩⟩
instance:SMul O (U3 (d:=d) embed μ k):=⟨λ a u=>⟨a • u.fn,contMDiff_const.mul u.smooth⟩⟩
instance:SMul ℕ (U3 (d:=d) embed μ k):=⟨λ n u=>⟨n • u.fn,by
 have:n • u.fn=λ x=>(n:O)*u.fn x:=by funext x;simp[WQ]
 rw[this];exact contMDiff_const.mul u.smooth⟩⟩
instance:SMul ℤ (U3 (d:=d) embed μ k):=⟨λ n u=>⟨n • u.fn,by
 have:n • u.fn=λ x=>(n:O)*u.fn x:=by funext x;simp[zsmul_eq_mul]
 rw[this];exact contMDiff_const.mul u.smooth⟩⟩
instance:AddCommGroup (U3 (d:=d) embed μ k) where
 add_assoc u v w:=ext (add_assoc u.fn v.fn w.fn)
 zero_add u:=ext (zero_add u.fn)
 add_zero u:=ext (add_zero u.fn)
 nsmul:=(· • ·)
 nsmul_zero u:=ext (zero_nsmul u.fn)
 nsmul_succ n u:=ext (succ_nsmul u.fn n)
 zsmul:=(· • ·)
 zsmul_zero' u:=ext (zero_zsmul u.fn)
 zsmul_succ' n u:=ext (YP n u.fn)
 zsmul_neg' n u:=ext (YU n u.fn)
 neg_add_cancel u:=ext (neg_add_cancel u.fn)
 add_comm u v:=ext (add_comm u.fn v.fn)
 sub_eq_add_neg u v:=ext (sub_eq_add_neg u.fn v.fn)
instance:Module O (U3 (d:=d) embed μ k) where
 one_smul u:=ext (one_smul O u.fn)
 mul_smul a b u:=ext (mul_smul a b u.fn)
 smul_zero a:=ext (smul_zero a)
 smul_add a u v:=ext (smul_add a u.fn v.fn)
 add_smul a b u:=ext (add_smul a b u.fn)
 zero_smul u:=ext (zero_smul O u.fn)
def hkInner (u v:U3 (d:=d) embed μ k):O:=∫ x,(wM (d:=d) embed)^[k] u.fn x*(wM (d:=d) embed)^[k] v.fn x ∂μ
def hkCore [IsFiniteMeasure μ][ConnectedSpace M] (h1:Z7 d embed) (h2:Kc (d:=d) embed μ) :
 WV O (U3 (d:=d) embed μ k) where
 inner:=hkInner
 conj_inner_symm u v:=by
  change ∫ x,_*_ ∂μ=∫ x,_*_ ∂μ;exact Qb (Qd _ λ x=>Kr _ _)
 re_inner_nonneg u:=by
  change 0 <= ∫ x,(wM (d:=d) embed)^[k] u.fn x*(wM (d:=d) embed)^[k] u.fn x ∂μ;exact Qi λ x=>mul_self_nonneg _
 add_left u v w:=by
  change ∫ x,(wM (d:=d) embed)^[k] (u.fn+v.fn) x*_ ∂μ=_;rw[ke h1 k u.smooth v.smooth];simp_rw[Yi,Xg];have hc:=(qj h1 k w.smooth).continuous;exact Qy (zg ((qj h1 k u.smooth).continuous.mul hc)) (((qj h1 k v.smooth).continuous.mul hc).integrable_of_hasCompactSupport (Z1 _))
 smul_left u v r:=by
  change ∫ x,(wM (d:=d) embed)^[k] (r • u.fn) x*_ ∂μ=_;rw[qY h1 k r u.smooth];simp_rw[Pi.smul_apply,smul_eq_mul,QF];exact Qa r _
 definite u hu:=by
  have h0:∫ x,((wM (d:=d) embed)^[k] u.fn x)^2 ∂μ=0:=by
   have:(λ x=>((wM (d:=d) embed)^[k] u.fn x)^2) =
    λ x=>(wM (d:=d) embed)^[k] u.fn x*(wM (d:=d) embed)^[k] u.fn x:=by funext x;ring
   rwa[this]
  have hlu:∫ x,(u.fn x)^2 ∂μ=0:=Xw ((qs h1 h2 (X6 k) ⟨u.fn,u.smooth⟩).trans_eq h0) (Qi λ x=>Q4 _);exact ext (q6 h1 h2 u.smooth.continuous hlu)
end U3
lemma kA {d s:ℕ}(hds:d+2 ≤ s):∃ C:O,0 ≤ C ∧ ∀ {f:xH d->O},z0 f->Q1 f->tsupport f ⊆ x9 d->(∀ z ∈ x9 d,|f z| ≤ C*Z9 (xI s (xl (λ x=>(f x:X))))) ∧ (∀ j:Fin d,∀ z ∈ x9 d,|fderiv O f z (xe j)| ≤ C*Z9 (xI s (xl (λ x=>(f x:X))))) ∧ (∀ i j:Fin d,∀ z ∈ x9 d,|fderiv O (λ y=>fderiv O f y (xe i)) z (xe j)| ≤ C*Z9 (xI s (xl (λ x=>(f x:X))))):=by
 refine ⟨wp d,ki d,λ {f} hf_cd hf_cs hf_oc=>?_⟩
 have h3:Memℓp (λ n:xL d=>((Z9 (xi n)^s:O):X)*xl (λ x=>(f x:X)) n) 2:=by
  rw[memℓp_gen_iff (by norm_num:(0:O) < (2:ENNReal).toReal)];simp only[QL,Y3];exact (qB s hf_cd hf_cs hf_oc).congr λ n=>by rw[Qp,Qg,Qn (Qt (Qm _) _),QG,<-Kh,Kr s 2,Kh,Qj (wF n).le]
 let c:xB d:=⟨λ n=>((Z9 (xi n)^s:O):X)*xl (λ x=>(f x:X)) n,h3⟩
 have h0:‖c‖=Z9 (xI s (xl (λ x=>(f x:X)))):=by
  have hsq:‖c‖^2=xI s (xl (λ x=>(f x:X))):=by
   have h9:=lp.norm_rpow_eq_tsum (by norm_num:(0:O) < (2:ENNReal).toReal) c;simp only[QL,Y3] at h9
   rw[h9];exact QV λ n=>by
    dsimp only[c];rw[Qp,Qg,Qn (Qt (Qm _) s),QG,<-Kh,Kr s 2,Kh,Qj (wF n).le]
  rw[<-hsq];exact (Real.sqrt_sq (Q7 c)).symm
 have h7:∀ z ∈ x9 d,x1 d s c z=(f z:X):=λ z hz=>by
  have h8:Summable (λ n:xL d=>‖xl (λ x=>(f x:X)) n‖):=(kf (xv hf_cd) (hf_cs.comp_left Ky) ((Qq λ x hx=>by by_contra hn;exact hx (by simp[Za hn])).trans hf_oc) 0).congr λ n=>by rw[X4,QW];rfl
  have h4:x1 d s c z=∑' n:xL d,xl (λ x=>(f x:X)) n*wU n z:=by
   unfold x1;refine QV λ n=>?_;change ((Z9 (xi n))⁻¹^s:X)*(((Z9 (xi n)^s:O):X)*_)*_=_;rw[<-QF,show ((Real.sqrt (xi n))⁻¹^s:X)*((Real.sqrt (xi n)^s:O):X)=1 by push_cast;rw[<-QG,inv_mul_cancel₀ (by exact_mod_cast (kE n).ne'),XY],QW]
  rw[h4];exact q0 (Ze.comp hf_cd.continuous) h8 z hz
 have h1:∀ z ∈ x9 d,x1 d s c z=(f z:X):=h7
 have h2:∀ (j:Fin d) z,z ∈ x9 d->fderiv O (x1 d s c) z (xe j)=(fderiv O f z (xe j):X):=λ j z hz=>by
  have h6:x1 d s c =ᶠ[𝓝 z] λ x=>(f x:X):=by
   filter_upwards [(WD WI λ _ _=>Xl).mem_nhds hz] with x hx
   exact h1 x hx
  rw[h6.fderiv_eq];have h:=(xt (xc hf_cd z)).fderiv;change (fderiv O (Complex.ofRealCLM ∘ f) z) (xe j)=_;rw[h];rfl
 refine ⟨λ z hz=>?_,λ j z hz=>?_,λ i j z hz=>?_⟩
 · have h:=kB d s (by omega) c z
   rw[h1 z hz,Qg,QJ,h0] at h;exact h
 · have h:=qk d s (by omega) c j z
   change ‖fderiv O (x1 d s c) z (xe j)‖<=_ at h;rw[h2 j z hz,Qg,QJ,h0] at h;exact h
 · have h6:(λ y=>fderiv O (x1 d s c) y (xe i)) =ᶠ[𝓝 z] λ y=>(fderiv O f y (xe i):X):=by
    filter_upwards [(WD WI λ _ _=>Xl).mem_nhds hz] with y hy
    exact h2 i y hy
   have h:=qg d s hds c j i z;rw[h0] at h;have h5:fderiv O (λ y=>fderiv O (x1 d s c) y (xe i)) z (xe j) =
    (fderiv O (λ y=>fderiv O f y (xe i)) z (xe j):X):=by
    rw[h6.fderiv_eq];have hd:=(xt (xc (xM i hf_cd) z)).fderiv;change (fderiv O (Complex.ofRealCLM ∘ λ y=>fderiv O f y (xe i)) z) (xe j)=_;rw[hd];rfl
   change ‖fderiv O (λ y=>fderiv O (x1 d s c) y (xe i)) z (xe j)‖<=_ at h
   rwa[h5,Qg,QJ] at h
section
variable {d K:ℕ}{M:Type} [Zt M][T2Space M]
 [Zs M][Zk M][ConnectedSpace M]
 [ChartedSpace (Q2 d) M][IsManifold (𝓘(O,Q2 d)) Z8 M]
 {ψ:Fin K->OpenPartialHomeomorph M (Q2 d)}{ρ:Fin K->M->O}(hψ:∀ o,ψ o ∈ Z6 d M) (hψ_tgt:∀ o,(ψ o).target=Metric.ball (wL d) (1/2:O)) (hρ_md:∀ o,Z5 d M (ρ o)) (hρ_sub:∀ o,tsupport (ρ o) ⊆ (ψ o).symm '' Metric.ball (wL d) (1/4:O))
 {fn_seq:ℕ -> M->O}(hfn_sm:∀ n,Z5 d M (fn_seq n))
 {k:ℕ}{ι_seq:ℕ -> Fin K->xB d}{c_lim:Fin K->xB d}(hc_lim:∀ o,Tendsto (λ n=>ι_seq n o) atTop (𝓝 (c_lim o)))
 {pα:Fin K->Q2 d->O}(hp_inv:∀ o n z,z ∈ x9 d->x1 d (2*k+2) (ι_seq n o) z=(xx (ψ o) (ρ o) (fn_seq n) z:X)) (hp_eq:∀ o z,z ∈ x9 d->pα o z=(x1 d (2*k+2) (c_lim o) z).re) (hOC_open:IsOpen (x9 d))
include hψ hψ_tgt hρ_md hρ_sub hfn_sm hc_lim hp_inv hp_eq hOC_open
lemma ws (hk:d+2<=2*k+1) (o:Fin K) (i:Fin d) (z:Q2 d) (hz:z ∈ x9 d):Tendsto (λ n=>fderiv O (xx (ψ o) (ρ o) (fn_seq n)) z (xe i)) atTop (𝓝 (fderiv O (pα o) z (xe i))):=by
 have h4:∀ (s:ℕ),d ≤ s -> ∀ (c e:xB d) (w:xH d),x1 d s (c-e) w=x1 d s c w-x1 d s e w:=λ s hds c e w=>by rw[sub_eq_add_neg,wb d s hds,show (-e:xB d)=(-1:X) • e by simp,w2,ZJ,<-sub_eq_add_neg]
 have h5:∀ n,fderiv O (xx (ψ o) (ρ o) (fn_seq n)) z (xe i) =
  (fderiv O (x1 d (2*k+2) (ι_seq n o)) z (xe i)).re:=λ n=>by
  have hps:=xK hψ hρ_md hψ_tgt hρ_sub o (hfn_sm n)
  have h6:x1 d (2*k+2) (ι_seq n o) =ᶠ[𝓝 z] λ y=>(xx (ψ o) (ρ o) (fn_seq n) y:X):=by
   filter_upwards [hOC_open.mem_nhds hz] with y hy;exact hp_inv o n y hy
  have h0:=(xt (xc hps.1 z)).fderiv;rw[h6.fderiv_eq];change _=((fderiv O (⇑Complex.ofRealCLM ∘ xx (ψ o) (ρ o) (fn_seq n)) z) (xe i)).re;rw[h0];rfl
 have h1:fderiv O (pα o) z (xe i)=(fderiv O (x1 d (2*k+2) (c_lim o)) z (xe i)).re:=by
  have h6:pα o =ᶠ[𝓝 z] λ y=>(x1 d (2*k+2) (c_lim o) y).re:=by
   filter_upwards [hOC_open.mem_nhds hz] with y hy;exact hp_eq o y hy
  have h0:=(Complex.reCLM.hasFDerivAt.comp z ((qI d (2*k+2) (by omega) (c_lim o)).differentiable (by simp) z).hasFDerivAt).fderiv;rw[h6.fderiv_eq];change ((fderiv O (⇑Complex.reCLM ∘ x1 d (2*k+2) (c_lim o)) z) (xe i))=_;rw[h0];rfl
 simp_rw[h5,h1];refine (Complex.continuous_re.tendsto _).comp ?_;simp_rw[kw d (2*k+2) (by omega) _ i z];rw[Metric.tendsto_atTop];intro Q hε;obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp (hc_lim o) (Q/(wp d+1)) (XM hε (by positivity [ki d]));refine ⟨N,λ n hn=>?_⟩;rw[Kl,<-h4 (2*k+2-1) (by omega),<-map_sub];have hbd:=(kB d (2*k+2-1) (by omega) (wQ i (ι_seq n o - c_lim o)) z).trans
  (j6 (kt i _) (ki d))
 have hd:=hN n hn;rw[Kl] at hd;have h2:=j6 hd.le (ki d);have h3:wp d*(Q/(wp d+1)) < Q:=by rw[mul_div_assoc',div_lt_iff₀ (by positivity [ki d])];nlinarith
 linarith
lemma wD (hk:d+2<=2*k) (o:Fin K) (i j:Fin d) (z:Q2 d) (hz:z ∈ x9 d):Tendsto (λ n=>fderiv O (λ y=>fderiv O (xx (ψ o) (ρ o) (fn_seq n)) y (xe i)) z (xe j)) atTop (𝓝 (fderiv O (λ y=>fderiv O (pα o) y (xe i)) z (xe j))):=by
 have h5:∀ (s:ℕ),d ≤ s -> ∀ (c e:xB d) (w:xH d),x1 d s (c-e) w=x1 d s c w-x1 d s e w:=λ s hds c e w=>by rw[sub_eq_add_neg,wb d s hds,show (-e:xB d)=(-1:X) • e by simp,w2,ZJ,<-sub_eq_add_neg]
 have h7:∀ n,fderiv O (λ y=>fderiv O (xx (ψ o) (ρ o) (fn_seq n)) y (xe i)) z (xe j) =
  (x1 d (2*k+2-2) (wQ j (wQ i (ι_seq n o))) z).re:=λ n=>by
  have hps:=xK hψ hρ_md hψ_tgt hρ_sub o (hfn_sm n);have h6:(λ y=>fderiv O (xx (ψ o) (ρ o) (fn_seq n)) y (xe i)) =ᶠ[𝓝 z]
   λ y=>(x1 d (2*k+2-1) (wQ i (ι_seq n o)) y).re:=by
   filter_upwards [hOC_open.mem_nhds hz] with y hy
   have ha:x1 d (2*k+2) (ι_seq n o) =ᶠ[𝓝 y] λ w=>(xx (ψ o) (ρ o) (fn_seq n) w:X):=by
    filter_upwards [hOC_open.mem_nhds hy] with w hw;exact hp_inv o n w hw
   have h9:=congrArg Complex.re (kw d (2*k+2) (by omega) (ι_seq n o) i y);have h1:=(xt (xc hps.1 y)).fderiv;rw[ha.fderiv_eq] at h9;change ((fderiv O (⇑Complex.ofRealCLM ∘ xx (ψ o) (ρ o) (fn_seq n)) y) (xe i)).re=_ at h9;rw[h1] at h9;exact h9
  have h0:=(Complex.reCLM.hasFDerivAt.comp z (qU d (2*k+2-1) (by omega) (wQ i (ι_seq n o)) z).differentiableAt.hasFDerivAt).fderiv;rw[h6.fderiv_eq];change (fderiv O (⇑Complex.reCLM ∘ x1 d (2*k+2-1) (wQ i (ι_seq n o))) z) (xe j)=_;rw[h0];have h8:=congrArg Complex.re (kw d (2*k+2-1) (by omega) (wQ i (ι_seq n o)) j z);rw[show 2*k+2-1-1=2*k+2-2 by omega] at h8;exact h8
 have h4:fderiv O (λ y=>fderiv O (pα o) y (xe i)) z (xe j) =
  (x1 d (2*k+2-2) (wQ j (wQ i (c_lim o))) z).re:=by
  have h6:(λ y=>fderiv O (pα o) y (xe i)) =ᶠ[𝓝 z]
   λ y=>(x1 d (2*k+2-1) (wQ i (c_lim o)) y).re:=by
   filter_upwards [hOC_open.mem_nhds hz] with y hy
   have ha:pα o =ᶠ[𝓝 y] λ w=>(x1 d (2*k+2) (c_lim o) w).re:=by
    filter_upwards [hOC_open.mem_nhds hy] with w hw;exact hp_eq o w hw
   have h1:=(Complex.reCLM.hasFDerivAt.comp y ((qI d (2*k+2) (by omega) (c_lim o)).differentiable (by simp) y).hasFDerivAt).fderiv;rw[ha.fderiv_eq];change ((fderiv O (⇑Complex.reCLM ∘ x1 d (2*k+2) (c_lim o)) y) (xe i))=_;rw[h1];exact congrArg Complex.re (kw d (2*k+2) (by omega) (c_lim o) i y)
  have h0:=(Complex.reCLM.hasFDerivAt.comp z (qU d (2*k+2-1) (by omega) (wQ i (c_lim o)) z).differentiableAt.hasFDerivAt).fderiv;rw[h6.fderiv_eq];change ((fderiv O (⇑Complex.reCLM ∘ x1 d (2*k+2-1) (wQ i (c_lim o))) z) (xe j))=_;rw[h0];dsimp only[ContinuousLinearMap.comp_apply,Complex.reCLM_apply];have h8:=kw d (2*k+2-1) (by omega) (wQ i (c_lim o)) j z;rw[show 2*k+2-1-1=2*k+2-2 by omega] at h8;exact congrArg Complex.re h8
 simp_rw[h7,h4];refine (Complex.continuous_re.tendsto _).comp ?_;rw[Metric.tendsto_atTop];intro Q hε;obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp (hc_lim o) (Q/(wp d+1)) (XM hε (by positivity [ki d]));refine ⟨N,λ n hn=>?_⟩;rw[Kl,<-h5 (2*k+2-2) (by omega),<-map_sub,<-map_sub];have hbd:=(kB d (2*k+2-2) (by omega) (wQ j (wQ i (ι_seq n o - c_lim o))) z).trans
  (j6 ((kt j _).trans (kt i _)) (ki d))
 have hd:=hN n hn;rw[Kl] at hd;have h2:=j6 hd.le (ki d);have h3:wp d*(Q/(wp d+1)) < Q:=by rw[mul_div_assoc',div_lt_iff₀ (by positivity [ki d])];nlinarith
 linarith
lemma wK {e:ℕ}
 {embed:M->Ambient e}(hs:Z7 d embed) (hρ_sum:∀ x,∑ o:Fin K,ρ o x=1) (hρ_src:∀ o,tsupport (ρ o) ⊆ (ψ o).source) (hk:d+2 ≤ 2*k) (he:∀ o,tsupport (pα o) ⊆ Metric.closedBall (wL d) (1/4:O)) (h9:∀ o,ContDiff O 2 (pα o))
 {u_lim:M->O}(hR:WN (𝓘(O,Q2 d)) (𝓘(O,O)) 2 u_lim) (hh:u_lim=λ y=>∑ o,xp (ψ o) (pα o) y) (ha:∀ (o:Fin K) (i:Fin d) (z:Q2 d),z ∈ x9 d->Tendsto (λ n=>fderiv O (xx (ψ o) (ρ o) (fn_seq n)) z (xe i)) atTop (𝓝 (fderiv O (pα o) z (xe i)))) (x:M) :
 let ch:=chartAt (Q2 d) x
 Tendsto (λ n=>laplaceBeltrami (embed ∘ ch.symm) (fn_seq n ∘ ch.symm) (ch x))
  atTop (𝓝 (laplaceBeltrami (embed ∘ ch.symm) (u_lim ∘ ch.symm) (ch x))):=by
 intro ch;have h0:ch ∈ Z6 d M:=kM x;have h3:ch x ∈ ch.target:=ch.map_source (Qv _ x);have h7:∀ (o:Fin K),x ∉ (ψ o).source -> ∀ (q:Q2 d->O),tsupport q ⊆ Metric.closedBall (wL d) (1/4:O) →
  xp (ψ o) q ∘ ch.symm =ᶠ[𝓝 (ch x)] 0:=λ o hp q hq=>by
  have hK_α:IsCompact ((ψ o).symm '' Metric.closedBall (wL d) (1/4:O)):=(QY _ _).image_of_continuousOn ((ψ o).continuousOn_symm.mono (xC hψ_tgt o));have hnx:x ∉ (ψ o).symm '' Metric.closedBall (wL d) (1/4:O):=λ ⟨z,hz,hzx⟩ => hp (hzx ▸ (ψ o).map_target (by rw[hψ_tgt o];exact xr hz))
  filter_upwards [(ch.continuousOn_symm.continuousAt (ch.open_target.mem_nhds h3)).preimage_mem_nhds (by simpa[ch.left_inv (Qv _ x)] using hK_α.isClosed.isOpen_compl.mem_nhds hnx)] with y hy
  by_cases hx:ch.symm y ∈ (ψ o).source
  · simp only[Function.comp_apply,Pi.zero_apply,xp,if_pos hx,Q0 λ hm=>hy ⟨ψ o (ch.symm y),by simpa using hq hm,(ψ o).left_inv hx⟩]
  · simp only[Function.comp_apply,Pi.zero_apply,xp,if_neg hx]
 have hr:∀ n o,tsupport (xx (ψ o) (ρ o) (fn_seq n)) ⊆ Metric.closedBall (wL d) (1/4:O):=λ n o =>
  QD (λ z hz=>by
   by_contra hn;apply hz;by_cases hS:z ∈ (ψ o).target
   · have:(ψ o).symm z ∉ tsupport (ρ o):=λ hm=>by
      obtain ⟨w,hw,heq⟩:=hρ_sub o hm;have hwz:w=z:=by rw[<- (ψ o).right_inv hS,<-heq,(ψ o).right_inv (by rw[hψ_tgt o];exact xy hw)]
      exact hn (Q6 (hwz ▸ hw))
     simp[xx,hS,Q0 this]
   · simp[xx,hS]) Wv
 have hJ:∀ (o:Fin K) (i j:Fin d) (z:Q2 d),z ∈ x9 d->Tendsto (λ n=>fderiv O (λ y=>fderiv O (xx (ψ o) (ρ o) (fn_seq n)) y (xe i)) z (xe j)) atTop
   (𝓝 (fderiv O (λ y=>fderiv O (pα o) y (xe i)) z (xe j))):=λ o i j z hz =>
  wD hψ hψ_tgt hρ_md hρ_sub (λ n=>hfn_sm n) hc_lim hp_inv hp_eq hOC_open hk o i j z hz
 have h6:∀ (o:Fin K) (i j:Fin d),Tendsto (λ n=>fderiv O (xp (ψ o) (xx (ψ o) (ρ o) (fn_seq n)) ∘ ch.symm) (ch x) (coordinateVector j))
   atTop (𝓝 (fderiv O (xp (ψ o) (pα o) ∘ ch.symm) (ch x) (coordinateVector j))) ∧
  Tendsto (λ n=>fderiv O (λ y=>fderiv O (xp (ψ o) (xx (ψ o) (ρ o) (fn_seq n)) ∘ ch.symm) y (coordinateVector j)) (ch x) (coordinateVector i))
   atTop (𝓝 (fderiv O (λ y=>fderiv O (xp (ψ o) (pα o) ∘ ch.symm) y (coordinateVector j)) (ch x) (coordinateVector i))):=λ o i j=>by
  by_cases hp:x ∈ (ψ o).source
  · let τ:=ψ o ∘ ch.symm
    have hW:ch x ∈ ch.target ∩ ch.symm ⁻¹' (ψ o).source:=⟨h3,by simpa[ch.left_inv (Qv _ x)] using hp⟩;have hτ_cd:Kf O Z8 τ (ch x):=QS h0 (hψ o) hW;have hτ_oc:τ (ch x) ∈ x9 d:=by have h:=(ψ o).map_source hW.2;rw[hψ_tgt o,qe] at h;exact λ k _=>h k
    have hc:IsOpen (ch.target ∩ ch.symm ⁻¹' (ψ o).source):=ch.continuousOn_symm.isOpen_inter_preimage ch.open_target (ψ o).open_source;have hC:∀ (q:Q2 d->O),ContDiff O 2 q →(λ y=>fderiv O (xp (ψ o) q ∘ ch.symm) y (coordinateVector j)) =ᶠ[𝓝 (ch x)]
     λ y=>∑ m:Fin d,fderiv O q (τ y) (xe m)*fderiv O τ y (coordinateVector j) m:=λ q hq=>by
     filter_upwards [hc.mem_nhds hW] with y hy
     have hD:xp (ψ o) q ∘ ch.symm =ᶠ[𝓝 y] q ∘ τ:=by
      filter_upwards [hc.mem_nhds hy] with w hw;exact if_pos hw.2
     rw[hD.fderiv_eq,((hq.differentiable (by simp) (τ y)).hasFDerivAt.comp y ((QS h0 (hψ o) hy).differentiableAt (by simp)).hasFDerivAt).fderiv];simp only[ContinuousLinearMap.comp_apply];have h8:fderiv O τ y (coordinateVector j)=∑ m:Fin d,fderiv O τ y (coordinateVector j) m • xe m:=by ext r;simp[xe,Xb]
     change (fderiv O q (τ y)) (fderiv O τ y (coordinateVector j))=_;rw[h8,Yf];refine Qf rfl λ m _=>?_;rw[YB,smul_eq_mul,Kr];congr 1;simp[xe,Xb]
    refine ⟨?_,?_⟩
    · have h1:=λ n=>(hC _ ((xK hψ hρ_md hψ_tgt hρ_sub o (hfn_sm n)).1.of_le (Z0))).self_of_nhds
      have h2:=(hC _ (h9 o)).self_of_nhds;simp_rw[h1,h2];exact QK _ λ m _=>(ha o m (τ (ch x)) hτ_oc).mul_const _
    · have hI:∀ (q:Q2 d->O),ContDiff O 2 q->fderiv O (λ y=>fderiv O (xp (ψ o) q ∘ ch.symm) y (coordinateVector j)) (ch x) (coordinateVector i) =
       ∑ m:Fin d,((∑ l:Fin d,fderiv O (λ w=>fderiv O q w (xe m)) (τ (ch x)) (xe l)*fderiv O τ (ch x) (coordinateVector i) l) * fderiv O τ (ch x) (coordinateVector j) m +
        fderiv O q (τ (ch x)) (xe m)*fderiv O (λ y=>fderiv O τ y (coordinateVector j) m) (ch x) (coordinateVector i)):=λ q hq=>by
       rw[(hC q hq).fderiv_eq];have hO:∀ m:Fin d,X0 O (λ y=>fderiv O q (τ y) (xe m)*fderiv O τ y (coordinateVector j) m) (ch x):=λ m => ((((hq.fderiv_right (m:=1) (by norm_num)).clm_apply Qo).differentiable (by norm_num) (τ (ch x))).comp (ch x) (hτ_cd.differentiableAt (by simp))).mul ((((hτ_cd.fderiv_right (m:=1) (WithTop.coe_le_coe.mpr (by simp))).clm_apply QB).differentiableAt (by norm_num)) |> λ h=>(ContinuousLinearMap.proj (R:=O) (φ:=λ _=>O) m).differentiableAt.comp (ch x) h);rw[(W5 λ m (_:m ∈ Finset.univ)=>(hO m).hasFDerivAt).fderiv];simp only[XG];refine yp rfl λ m _=>?_;have hP:Kv (λ y=>fderiv O q (τ y) (xe m))
        ((fderiv O (λ w=>fderiv O q w (xe m)) (τ (ch x))).comp (fderiv O τ (ch x))) (ch x):=
        (((hq.fderiv_right (m:=1) (by norm_num)).clm_apply Qo).differentiable (by norm_num) (τ (ch x))).hasFDerivAt.comp (ch x) (hτ_cd.differentiableAt (by simp)).hasFDerivAt
       have hdτ2:Kv (λ y=>fderiv O τ y (coordinateVector j) m)
        (fderiv O (λ y=>fderiv O τ y (coordinateVector j) m) (ch x)) (ch x):=
        ((ContinuousLinearMap.proj (R:=O) (φ:=λ _=>O) m).differentiableAt.comp (ch x) (((hτ_cd.fderiv_right (m:=1) (WithTop.coe_le_coe.mpr (by simp))).clm_apply QB).differentiableAt (by norm_num))).hasFDerivAt
       change fderiv O ((λ y=>fderiv O q (τ y) (xe m))*(λ y=>fderiv O τ y (coordinateVector j) m)) (ch x) (coordinateVector i)=_;rw[(hP.mul hdτ2).fderiv];simp only[Wy,Wb,ContinuousLinearMap.comp_apply,smul_eq_mul];have h8:fderiv O τ (ch x) (coordinateVector i)=∑ l:Fin d,fderiv O τ (ch x) (coordinateVector i) l • xe l:=by ext r;simp[xe,Xb]
       have hH:fderiv O (λ w=>fderiv O q w (xe m)) (τ (ch x)) (fderiv O τ (ch x) (coordinateVector i)) =
        ∑ l:Fin d,fderiv O (λ w=>fderiv O q w (xe m)) (τ (ch x)) (xe l)*fderiv O τ (ch x) (coordinateVector i) l:=by
        rw[h8,Yf];refine Qf rfl λ l _=>?_;rw[YB,smul_eq_mul,Kr];congr 1;simp[xe,Xb]
       rw[hH];ring
      simp_rw[λ n=>hI _ ((xK hψ hρ_md hψ_tgt hρ_sub o (hfn_sm n)).1.of_le (Z0)),hI _ (h9 o)];exact QK _ λ m _ => ((QK _ λ l _=>(hJ o m l (τ (ch x)) hτ_oc).mul_const _).mul_const _).add ((ha o m (τ (ch x)) hτ_oc).mul_const _)
  · have hi:=h7 o hp
    refine ⟨by
     have hl:∀ n,fderiv O (xp (ψ o) (xx (ψ o) (ρ o) (fn_seq n)) ∘ ch.symm) (ch x) (coordinateVector j)=0:=λ n=>by rw[(hi _ (hr n o)).fderiv_eq];simp
     have ho:fderiv O (xp (ψ o) (pα o) ∘ ch.symm) (ch x) (coordinateVector j)=0:=
      by rw[(hi _ (he o)).fderiv_eq];simp
     simp_rw[hl,ho];exact KS,?_⟩
    have hj:∀ q,tsupport q ⊆ Metric.closedBall (wL d) (1/4:O) →(λ y=>fderiv O (xp (ψ o) q ∘ ch.symm) y (coordinateVector j)) =ᶠ[𝓝 (ch x)] 0:=λ q hq=>by
     filter_upwards [(hi q hq).eventually_nhds] with y hy
     have hfd:fderiv O (xp (ψ o) q ∘ ch.symm) y=fderiv O (0:Q2 d->O) y:=Filter.EventuallyEq.fderiv_eq hy;simp[hfd]
    have hl:∀ n,fderiv O (λ y=>fderiv O (xp (ψ o) (xx (ψ o) (ρ o) (fn_seq n)) ∘ ch.symm) y (coordinateVector j)) (ch x) (coordinateVector i)=0:=λ n=>by rw[(hj _ (hr n o)).fderiv_eq];simp
    have ho:fderiv O (λ y=>fderiv O (xp (ψ o) (pα o) ∘ ch.symm) y (coordinateVector j)) (ch x) (coordinateVector i)=0:=
     by rw[(hj _ (he o)).fderiv_eq];simp
    simp_rw[hl,ho];exact KS
 let h5:Fin d->Fin d->Q2 d->O:=λ i k y => volumeDensity (embed ∘ ch.symm) y*((metricMatrix (embed ∘ ch.symm) y)⁻¹) i k;have hN:∀ i k,X0 O (h5 i k) (ch x):=λ i k => ((Qu (Q9 h0 hs.contMDiff h3) (Qc hs h0 h3)).mul (KG (Q9 h0 hs.contMDiff h3) (Qc hs h0 h3) i k)).differentiableAt (by simp);have hb:∀ (u:M->O),WN (𝓘(O,Q2 d)) (𝓘(O,O)) 2 u->laplaceBeltrami (embed ∘ ch.symm) (u ∘ ch.symm) (ch x) =
  (volumeDensity (embed ∘ ch.symm) (ch x))⁻¹*∑ i:Fin d,∑ j:Fin d,(fderiv O (h5 i j) (ch x) (coordinateVector i)*fderiv O (u ∘ ch.symm) (ch x) (coordinateVector j) +
    h5 i j (ch x)*fderiv O (λ y=>fderiv O (u ∘ ch.symm) y (coordinateVector j)) (ch x) (coordinateVector i)):=λ u hu=>by
  unfold laplaceBeltrami;congr 1;refine Qf rfl λ i _=>?_;have hv:(λ y=>volumeDensity (embed ∘ ch.symm) y*∑ j,((metricMatrix (embed ∘ ch.symm) y)⁻¹) i j*fderiv O (u ∘ ch.symm) y (coordinateVector j)) =
   λ y=>∑ j,h5 i j y*fderiv O (u ∘ ch.symm) y (coordinateVector j):=by
   funext y;simp only[h5,Ql];exact Qf rfl λ j _=>by ring
  rw[hv]
  have hM:Kf O 2 (u ∘ ch.symm) (ch x):=by
   have:=(hu (ch.symm (ch x))).comp (ch x) ((contMDiffAt_symm_of_mem_maximalAtlas h0 h3).of_le (Z0))
   exact contMDiffAt_iff_contDiffAt.mp this
  have hK:∀ j,X0 O (λ y=>fderiv O (u ∘ ch.symm) y (coordinateVector j)) (ch x):=λ j => ((hM.fderiv_right (m:=1) (by norm_num)).clm_apply QB).differentiableAt (by norm_num);have hG:=(W5 λ j (_:j ∈ Finset.univ)=>((hN i j).hasFDerivAt.mul (hK j).hasFDerivAt)).fderiv;have hL:=congrArg (· (coordinateVector i)) hG
  exact hL.trans (by
   simp only[XG,Wy,Wb,smul_eq_mul]
   refine Qf rfl λ j _=>by ring)
 have hf:∀ (q:Fin K->Q2 d->O),(∀ o,ContDiff O 2 (q o))->(∀ o,tsupport (q o) ⊆ Metric.closedBall (wL d) (1/4:O)) →∀ j,fderiv O ((λ y=>∑ o,xp (ψ o) (q o) y) ∘ ch.symm) (ch x) (coordinateVector j) =
   ∑ o,fderiv O (xp (ψ o) (q o) ∘ ch.symm) (ch x) (coordinateVector j):=λ q hq hqts j=>by
  have hd:∀ o,X0 O (xp (ψ o) (q o) ∘ ch.symm) (ch x):=λ o=>by
   by_cases hp:x ∈ (ψ o).source
   · have hW:ch x ∈ ch.target ∩ ch.symm ⁻¹' (ψ o).source:=⟨h3,by simpa[ch.left_inv (Qv _ x)] using hp⟩
     have hB:IsOpen (ch.target ∩ ch.symm ⁻¹' (ψ o).source):=ch.continuousOn_symm.isOpen_inter_preimage ch.open_target (ψ o).open_source
     have hD:xp (ψ o) (q o) ∘ ch.symm =ᶠ[𝓝 (ch x)] q o ∘ (ψ o ∘ ch.symm):=by
      filter_upwards [hB.mem_nhds hW] with y hy;exact if_pos hy.2
     exact (((hq o).differentiable (by norm_num) _).comp (ch x) ((QS h0 (hψ o) hW).differentiableAt (by simp))).congr_of_eventuallyEq hD
   · exact (differentiableAt_const (0:O)).congr_of_eventuallyEq (h7 o hp (q o) (hqts o))
  have hQ:=W5 λ o (_:o ∈ Finset.univ)=>(hd o).hasFDerivAt;change fderiv O (λ y=>∑ o,(xp (ψ o) (q o) ∘ ch.symm) y) (ch x) (coordinateVector j)=_;rw[hQ.fderiv];simp only[XG]
 have hg:∀ (q:Fin K->Q2 d->O),(∀ o,ContDiff O 2 (q o))->(∀ o,tsupport (q o) ⊆ Metric.closedBall (wL d) (1/4:O)) →∀ i j,fderiv O (λ y=>fderiv O ((λ z=>∑ o,xp (ψ o) (q o) z) ∘ ch.symm) y (coordinateVector j)) (ch x) (coordinateVector i) =
   ∑ o,fderiv O (λ y=>fderiv O (xp (ψ o) (q o) ∘ ch.symm) y (coordinateVector j)) (ch x) (coordinateVector i):=λ q hq hqts i j=>by
  have hA:∀ o,Kf O 2 (xp (ψ o) (q o) ∘ ch.symm) (ch x):=λ o=>by
   by_cases hp:x ∈ (ψ o).source
   · have hW:ch x ∈ ch.target ∩ ch.symm ⁻¹' (ψ o).source:=⟨h3,by simpa[ch.left_inv (Qv _ x)] using hp⟩
     have hB:IsOpen (ch.target ∩ ch.symm ⁻¹' (ψ o).source):=ch.continuousOn_symm.isOpen_inter_preimage ch.open_target (ψ o).open_source
     have hD:xp (ψ o) (q o) ∘ ch.symm =ᶠ[𝓝 (ch x)] q o ∘ (ψ o ∘ ch.symm):=by
      filter_upwards [hB.mem_nhds hW] with y hy;exact if_pos hy.2
     have htr:Kf O 2 (ψ o ∘ ch.symm) (ch x):=(QS h0 (hψ o) hW).of_le (Z0);exact ((hq o).contDiffAt.comp (ch x) htr).congr_of_eventuallyEq hD
   · exact (QB (c:=(0:O))).congr_of_eventuallyEq (h7 o hp (q o) (hqts o))
  have hD:(λ y=>fderiv O ((λ z=>∑ o,xp (ψ o) (q o) z) ∘ ch.symm) y (coordinateVector j)) =ᶠ[𝓝 (ch x)]
   λ y=>∑ o,fderiv O (xp (ψ o) (q o) ∘ ch.symm) y (coordinateVector j):=by
   filter_upwards [eventually_all.mpr λ o=>(hA o).eventually (by norm_num)] with y hy
   have hQ:=W5 λ o (_:o ∈ Finset.univ)=>((hy o).differentiableAt (by simp)).hasFDerivAt;change fderiv O (λ w=>∑ o,(xp (ψ o) (q o) ∘ ch.symm) w) y (coordinateVector j)=_;rw[hQ.fderiv];simp[XG]
  rw[hD.fderiv_eq,(W5 λ o (_:o ∈ Finset.univ) => (((hA o).fderiv_right (m:=1) (by norm_num)).clm_apply QB).differentiableAt (by norm_num) |>.hasFDerivAt).fderiv];simp[XG]
 have h4:∀ n,fn_seq n=λ y=>∑ o,xp (ψ o) (xx (ψ o) (ρ o) (fn_seq n)) y:=λ n=>by
  funext y
  have ht:∀ o,xp (ψ o) (xx (ψ o) (ρ o) (fn_seq n)) y=ρ o y*fn_seq n y:=λ o=>by
   by_cases hx:y ∈ (ψ o).source
   · simp[xp,xx,hx,(ψ o).map_source hx,(ψ o).left_inv hx]
   · simp[xp,xx,hx,Q0 λ hm=>hx (hρ_src o hm)]
  simp_rw[ht,<-Qr,hρ_sum y,QW]
 have hE:∀ n,WN (𝓘(O,Q2 d)) (𝓘(O,O)) 2 (fn_seq n):=λ n => (hfn_sm n).of_le (Z0);have hF:∀ n,laplaceBeltrami (embed ∘ ch.symm) (fn_seq n ∘ ch.symm) (ch x) =
  (volumeDensity (embed ∘ ch.symm) (ch x))⁻¹*∑ i:Fin d,∑ j:Fin d,(fderiv O (h5 i j) (ch x) (coordinateVector i)*fderiv O ((λ y=>∑ o,xp (ψ o) (xx (ψ o) (ρ o) (fn_seq n)) y) ∘ ch.symm) (ch x) (coordinateVector j) +
    h5 i j (ch x)*fderiv O (λ y=>fderiv O ((λ z=>∑ o,xp (ψ o) (xx (ψ o) (ρ o) (fn_seq n)) z) ∘ ch.symm) y (coordinateVector j)) (ch x) (coordinateVector i)):=λ n=>by
  rw[hb _ (hE n)];congr 1;refine yp rfl λ i _=>yp rfl λ j _=>?_;exact congrArg₂ (λ p q=>fderiv O (h5 i j) (ch x) (coordinateVector i)*p+h5 i j (ch x)*q) (congrArg (λ g=>fderiv O (g ∘ ch.symm) (ch x) (coordinateVector j)) (h4 n)) (congrArg (λ g=>fderiv O (λ y=>fderiv O (g ∘ ch.symm) y (coordinateVector j)) (ch x) (coordinateVector i)) (h4 n))
 simp_rw[hF,hb _ hR,hh];refine (QK _ λ i _=>QK _ λ j _=>?_).const_mul _;rw[funext λ n=>congrArg (λ z=>fderiv O (h5 i j) (ch x) (coordinateVector i)*z+_) (hf _ (λ o=>(xK hψ hρ_md hψ_tgt hρ_sub o (hfn_sm n)).1.of_le (Z0)) (hr n) j)];rw[hf _ h9 he j,hg _ h9 he i j];simp_rw[λ n=>hg _ (λ o=>(xK hψ hρ_md hψ_tgt hρ_sub o (hfn_sm n)).1.of_le (Z0)) (hr n) i j];exact ((QK _ λ o _=>(h6 o i j).1).const_mul _).add ((QK _ λ o _=>(h6 o i j).2).const_mul _)
end
theorem solution_main:OMA.R_wp_quantum_unique_ergodicity_conjecture_R3_H1_R2.H1:=by
 intro d e M _ _ _ _ _ _ _ embed hemb
 by_cases uJ:d=0
 · subst uJ;exact H1_dim_zero e M embed hemb
 have uc:0 < d:=Y6 uJ
 letI:Zm M:=borel M
 haveI:Zb M:=⟨rfl⟩
 obtain ⟨D,hμ_fin,hF⟩:=qP hemb
 letI:IsFiniteMeasure D:=hμ_fin
 obtain ⟨K,Q,W,hψ,hψ_tgt,hρ_md,hρ_nn,hρ_sum,hρ_sub,hρ_src⟩:=qt (d:=d) (M:=M);obtain ⟨hh1_eq,uB,uG,un⟩:=qE uc hemb hF Q W hψ hψ_tgt hρ_md hρ_nn hρ_sum hρ_sub hρ_src;let k:ℕ:=d+2;have hk_pos:0 < k:=by dsimp[k];omega
 let core:WV O (U3 (d:=d) embed D k):=U3.hkCore hemb hF
 letI:NormedAddCommGroup (U3 (d:=d) embed D k):=core.toNormedAddCommGroup
 letI:InnerProductSpace O (U3 (d:=d) embed D k):=InnerProductSpace.ofCore core.toCore
 let H:Type:=UniformSpace.Completion (U3 (d:=d) embed D k)
 letI:NormedAddCommGroup H:=inferInstance
 letI:InnerProductSpace O H:=inferInstance
 letI:CompleteSpace H:=inferInstance
 have u1:∀ f:U3 (d:=d) embed D k,∃ u:U3 (d:=d) embed D k,wM (d:=d) embed u.fn=f.fn:=λ f=>by obtain ⟨u,hu⟩:=uG ⟨f.fn,f.smooth⟩;exact ⟨⟨u.fn,u.smooth⟩,hu⟩
 choose Sfn hSfn using u1
 have hi:∀ u v:U3 (d:=d) embed D k,wM (d:=d) embed u.fn=wM (d:=d) embed v.fn->u=v:=λ u v h=>by
  apply U3.ext
  have h0:wM (d:=d) embed (u.fn-v.fn)=0:=by
   have h1:=kh hemb 1 (-1) u.smooth v.smooth;funext x;have hx:=congrFun h1 x;dsimp at hx ⊢;have uH:(λ y=>u.fn y-v.fn y)=λ y=>1*u.fn y+(-1)*v.fn y:=by funext y;ring
   rw[show u.fn-v.fn=λ y=>u.fn y-v.fn y from rfl,uH,hx,congrFun h x];ring
  have hl:∫ x,(u.fn x-v.fn x)^2 ∂D=0:=Xw ((kb hemb hF ⟨u.fn-v.fn,u.smooth.sub v.smooth⟩).1.trans_eq (by simp[h0])) (Qi λ _=>Q4 _);have uq:=q6 hemb hF (u.smooth.continuous.sub v.smooth.continuous) hl;funext x;have:=congrFun uq x;dsimp at this;linarith
 let hR:U3 (d:=d) embed D k →ₗ[O] U3 (d:=d) embed D k:=
  {
   toFun:=Sfn
   map_add':=λ f g=>hi _ _ (by
    change wM embed (Sfn (f+g)).fn=wM embed ((Sfn f).fn+(Sfn g).fn)
    rw[hSfn (f+g),w5 hemb (Sfn f).smooth (Sfn g).smooth,hSfn f,hSfn g];rfl)
   map_smul':=λ r f=>hi _ _ (by
    change wM embed (Sfn (r • f)).fn=wM embed (r • (Sfn f).fn)
    rw[hSfn (r • f),kL hemb r (Sfn f).smooth,hSfn f];rfl) }
 have hU:∀ f:U3 (d:=d) embed D k,‖hR f‖ ≤ 1*‖f‖:=λ f=>by
  rw[QW]
  have hE:‖hR f‖^2<=‖f‖^2:=by
   rw[<-real_inner_self_eq_norm_sq,<-real_inner_self_eq_norm_sq];change ∫ x,(wM embed)^[k] (Sfn f).fn x*(wM embed)^[k] (Sfn f).fn x ∂D ≤
    ∫ x,(wM embed)^[k] f.fn x*(wM embed)^[k] f.fn x ∂D
   have hP:(wM (d:=d) embed)^[k] (Sfn f).fn=(wM (d:=d) embed)^[k-1] f.fn:=by
    have hk1:k=(k-1).succ:=by omega
    have h:=Ks (wM (d:=d) embed) (k-1) (Sfn f).fn;rw[<-hk1,hSfn f] at h;exact h
   simp_rw[<-sq,hP];exact qs hemb hF (by omega:k-1<=k) ⟨f.fn,f.smooth⟩
  exact YE hE (Q7 f)
 let S:U3 (d:=d) embed D k →L[O] U3 (d:=d) embed D k:=hR.mkContinuous 1 hU;let T:H →L[O] H:=(ContinuousLinearMap.extend ((UniformSpace.Completion.toComplL:U3 (d:=d) embed D k →L[O] H).comp S) (UniformSpace.Completion.toComplL:U3 (d:=d) embed D k →L[O] H));have h5:∀ f:U3 (d:=d) embed D k,T (f:H)=((S f:U3 (d:=d) embed D k):H):=λ f => X8 _ Kd (Wc _) f
 have hW:T.IsSymmetric:=by
  intro u v;refine WA u (isClosed_eq (continuous_inner.comp (T.continuous.prodMk y9)) (continuous_inner.comp (continuous_id.prodMk y9))) λ f=>?_;refine WA v (isClosed_eq (continuous_inner.comp (y9.prodMk continuous_id)) (continuous_inner.comp (y9.prodMk T.continuous))) λ g=>?_
  show inner O (T (f:H)) (g:H)=inner O (f:H) (T (g:H))
  rw[h5 f,h5 g,WO,WO];change ∫ x,(wM (d:=d) embed)^[k] (Sfn f).fn x*(wM (d:=d) embed)^[k] g.fn x ∂D =
   ∫ x,(wM (d:=d) embed)^[k] f.fn x*(wM (d:=d) embed)^[k] (Sfn g).fn x ∂D
  have h1:(wM (d:=d) embed)^[k] (Sfn f).fn=(wM (d:=d) embed)^[k-1] f.fn:=by
   have h:=Ks (wM (d:=d) embed) (k-1) (Sfn f).fn;have ho:(k-1).succ=k:=by omega
   rw[ho,hSfn f] at h;exact h
  have h2:(wM (d:=d) embed)^[k] (Sfn g).fn=(wM (d:=d) embed)^[k-1] g.fn:=by
   have h:=Ks (wM (d:=d) embed) (k-1) (Sfn g).fn;have ho:(k-1).succ=k:=by omega
   rw[ho,hSfn g] at h;exact h
  have h3:(wM (d:=d) embed)^[k] g.fn=wM (d:=d) embed ((wM (d:=d) embed)^[k-1] g.fn):=by
   have h:=Wo (wM (d:=d) embed) (k-1) g.fn;have ho:(k-1).succ=k:=by omega
   rwa[ho] at h
  have h4:(wM (d:=d) embed)^[k] f.fn=wM (d:=d) embed ((wM (d:=d) embed)^[k-1] f.fn):=by
   have h:=Wo (wM (d:=d) embed) (k-1) f.fn;have ho:(k-1).succ=k:=by omega
   rwa[ho] at h
  rw[h1,h2,h3,h4];exact kP hemb hF (qj hemb (k-1) f.smooth) (qj hemb (k-1) g.smooth)
 obtain ⟨Ck,u6,hCk⟩:=un k;obtain ⟨C0,hj,hC0⟩:=kA (d:=d) (s:=2*k) (by dsimp[k];omega)
 let u4:U3 (d:=d) embed D k →ₗ[O] C(M,O):=
  {
   toFun:=λ u=>⟨u.fn,u.smooth.continuous⟩
   map_add':=λ u v=>by ext x;rfl
   map_smul':=λ r u=>by ext x;rfl }
 have u7:∀ u:U3 (d:=d) embed D k,‖u4 u‖ ≤ (K:O)*C0*Real.sqrt Ck*‖u‖:=λ u=>by
  refine (ContinuousMap.norm_le _ (by positivity [hj,Qm Ck,Q7 u])).mpr λ x=>?_;change |u.fn x| <= _
  have ug:u.fn x=∑ o:Fin K,xp (Q o) (xx (Q o) (W o) u.fn) x:=by
   have ht:∀ o,xp (Q o) (xx (Q o) (W o) u.fn) x=W o x*u.fn x:=λ o=>by
    by_cases h7:x ∈ (Q o).source
    · simp[xp,xx,h7,(Q o).map_source h7,(Q o).left_inv h7]
    · simp[xp,xx,h7,Q0 λ hm=>h7 (hρ_src o hm)]
   simp_rw[ht,<-Qr,hρ_sum x,QW]
  rw[ug];refine (K7 _ _).trans ?_
  calc ∑ o:Fin K,|xp (Q o) (xx (Q o) (W o) u.fn) x|
      ≤ ∑ _α:Fin K,C0*Z9 Ck*‖u‖:=yq λ o _=>by
        by_cases h7:x ∈ (Q o).source
        · simp only[xp,if_pos h7]
          have hG:=xK hψ hρ_md hψ_tgt hρ_sub o u.smooth
          have uw:Q o x ∈ x9 d:=by
           have h:=(Q o).map_source h7;rw[hψ_tgt o,qe] at h;exact λ k _=>h k
          have h1:=(hC0 hG.1 hG.2.1 hG.2.2).1 (Q o x) uw
          have h2:xI (2*k) (xl (λ z=>(xx (Q o) (W o) u.fn z:X)))<=Ck*‖u‖^2:=by
           have hs:=Zf (f:=λ γ=>xI (2*k) (xl (λ z=>(xx (Q γ) (W γ) u.fn z:X))))
            (λ _ _=>wu _ _) (Qh o)
           have hE:‖u‖^2=∫ y,((wM (d:=d) embed)^[k] u.fn y)^2 ∂D:=by rw[<-real_inner_self_eq_norm_sq];change ∫ y,_*_ ∂D=_;simp_rw[<-sq]
           exact hs.trans ((hCk ⟨u.fn,u.smooth⟩).trans_eq (by rw[hE]))
          have h3:Real.sqrt (xI (2*k) (xl (λ z=>(xx (Q o) (W o) u.fn z:X))))<=Real.sqrt Ck*‖u‖:=by rw[<-Real.sqrt_sq (Q7 u),<-Real.sqrt_mul u6];exact QQ h2
          exact h1.trans ((Q3 h3 hj).trans_eq (by ring))
        · simp[xp,h7];positivity [hj,Qm Ck,Q7 u]
    _=(K:O)*C0*Real.sqrt Ck*‖u‖:=by simp[QF]
 let J0:U3 (d:=d) embed D k →L[O] C(M,O):=u4.mkContinuous _ u7;let J:H →L[O] C(M,O):=ContinuousLinearMap.extend J0 (UniformSpace.Completion.toComplL:U3 (d:=d) embed D k →L[O] H)
 have h9:∀ u:U3 (d:=d) embed D k,∀ x:M,J (u:H) x=u.fn x:=λ u x=>by
  have h:=X8 J0 (e:=UniformSpace.Completion.toComplL (𝕜:=O) (E:=U3 (d:=d) embed D k))
   Kd (Wc _) u
  exact congrArg (λ f:C(M,O)=>f x) h
 obtain ⟨Dk,hI,hDk⟩:=uB k;obtain ⟨Ck1,hS,uy⟩:=un (k+1)
 have u9:∀ f:U3 (d:=d) embed D k,wN Q W (2*k+2) (Sfn f).fn ≤ Ck1*‖f‖^2:=λ f=>by
  have h1:=uy ⟨(Sfn f).fn,(Sfn f).smooth⟩;have hP:(wM (d:=d) embed)^[k+1] (Sfn f).fn=(wM (d:=d) embed)^[k] f.fn:=by rw[Ks,hSfn f]
  rw[hP] at h1;have hE:‖f‖^2=∫ y,((wM (d:=d) embed)^[k] f.fn y)^2 ∂D:=by rw[<-real_inner_self_eq_norm_sq];change ∫ y,_*_ ∂D=_;simp_rw[<-sq]
  rw[show 2*k+2=2*(k+1) by omega,hE];exact h1
 let ι_fn:U3 (d:=d) embed D k->Fin K->xB d:=λ f o =>
  ⟨λ n=>((Z9 (xi n)^(2*k+2):O):X)*xl (λ z=>(xx (Q o) (W o) (Sfn f).fn z:X)) n,(memℓp_gen_iff (by norm_num:(0:O) < (2:ENNReal).toReal)).mpr <| by
    have hG:=xK hψ hρ_md hψ_tgt hρ_sub o (Sfn f).smooth
    simpa using (qB (2*k+2) hG.1 hG.2.1 hG.2.2).congr λ n=>by rw[Km (Qm _),QG,<-Kh,Kr (2*k+2) 2,Kh,Qj (wF n).le]⟩
 let hb:xB d →L[O] xB d:=((wX d).comp (wX d)).restrictScalars O;let κ:(Fin K->xB d) →L[O] (Fin K->xB d):=ContinuousLinearMap.pi λ o=>hb.comp (ContinuousLinearMap.proj o)
 have hk:W0 hb:=by
  have hc:W0 ((wX d).comp (wX d)):=(qf d).comp_clm (wX d);simpa[W0,hb] using hc
 have hκ_cpt:W0 κ:=by
  have hZ:IsCompact (closure (hb '' Metric.closedBall 0 1)):=(Ko hb.toLinearMap Yy).mp hk;refine (Ko κ.toLinearMap Yy).mpr ?_;let uk:Set (Fin K->xB d):=Set.univ.pi λ _:Fin K=>closure (hb '' Metric.closedBall 0 1);have hg:IsCompact uk:=KZ λ _=>hZ
  exact hg.of_isClosed_subset Yn (QD (by
   rintro _ ⟨x,hx,rfl⟩ o _;exact Qw ⟨x o,by rw[Wp,KR] at hx ⊢;exact (Xa x o).trans hx,rfl⟩) hg.isClosed)
 have hι_norm:∀ f:U3 (d:=d) embed D k,‖ι_fn f‖ ≤ Real.sqrt Ck1*‖f‖:=λ f=>by
  refine (pi_norm_le_iff_of_nonneg (Q5 (yi _) (Q7 f))).mpr λ o=>?_
  have hE:‖ι_fn f o‖^2<=(Z9 Ck1*‖f‖)^2:=by
   rw[QG,Qj hS]
   have uq:‖ι_fn f o‖^2=xI (2*k+2) (xl (λ z=>(xx (Q o) (W o) (Sfn f).fn z:X))):=by
    have ut:=lp.norm_rpow_eq_tsum (by norm_num:(0:O) < (2:ENNReal).toReal) (ι_fn f o);simp only[QL,Y3] at ut
    rw[ut];exact QV λ n=>by
     dsimp only[ι_fn];rw[Qp,Qg,Qn (Qt (Qm _) _),QG,<-Kh,Kr (2*k+2) 2,Kh,Qj (wF n).le]
   rw[uq];exact (Zf (f:=λ γ=>xI (2*k+2) (xl (λ z=>(xx (Q γ) (W γ) (Sfn f).fn z:X)))) (λ _ _=>wu _ _) (Qh o)).trans (u9 f)
  exact YE hE (Q5 (yi _) (Q7 f))
 have hι_sub:∀ f g:U3 (d:=d) embed D k,∀ o n,(κ (ι_fn f) o - κ (ι_fn g) o) n =
  ((Z9 (xi n)^(2*k):O):X)*xl (λ z=>(xx (Q o) (W o) (Sfn f-Sfn g).fn z:X)) n:=λ f g o n=>by
  have hf:IsCompact (closure (x4 d)):=by
   rw[x5];exact KZ λ _=>KH
  have uo:Continuous (wU (-n)):=by unfold wU;fun_prop
  have uz:=xK hψ hρ_md hψ_tgt hρ_sub o (Sfn f).smooth;have uC:=xK hψ hρ_md hψ_tgt hρ_sub o (Sfn g).smooth;have u3:xl (λ z=>(xx (Q o) (W o) (Sfn f).fn z:X)) n-xl (λ z=>(xx (Q o) (W o) (Sfn g).fn z:X)) n =
   xl (λ z=>(xx (Q o) (W o) (Sfn f-Sfn g).fn z:X)) n:=by
   unfold xl;rw[<-integral_sub (f:=λ z=>(xx (Q o) (W o) (Sfn f).fn z:X)*wU (-n) z) (g:=λ z=>(xx (Q o) (W o) (Sfn g).fn z:X)*wU (-n) z) (((Ze.comp uz.1.continuous).mul uo).continuousOn.integrableOn_compact hf |>.mono_set Qw) (((Ze.comp uC.1.continuous).mul uo).continuousOn.integrableOn_compact hf |>.mono_set Qw)];refine Qb (Qd _ λ z=>?_)
   by_cases uj:z ∈ (Q o).target <;> simp[xx,uj,show (Sfn f-Sfn g).fn=λ x=>(Sfn f).fn x-(Sfn g).fn x from rfl] <;> ring
  change ((Z9 (xi n))⁻¹:X)*(((Z9 (xi n))⁻¹:X)*(((Z9 (xi n)^(2*k+2):O):X)*_)) - ((Z9 (xi n))⁻¹:X)*(((Z9 (xi n))⁻¹:X)*(((Z9 (xi n)^(2*k+2):O):X)*_))=_;rw[<-Yz,<-Yz,<-Yz,u3,<-QF,<-QF];congr 1;push_cast;have hne:(Z9 (xi n):X) ≠ 0:=by exact_mod_cast (kE n).ne'
  rw[show (Real.sqrt (xi n):X)^(2*k+2)=(Real.sqrt (xi n):X)^2*(Real.sqrt (xi n):X)^(2*k) by ring];field_simp [hne]
 have hS_lip_κ:∀ f g:U3 (d:=d) embed D k,‖S f-S g‖ ≤ Z9 (Dk*(K:O))*‖κ (ι_fn f) - κ (ι_fn g)‖:=λ f g=>by
  have hE:‖S f-S g‖^2<=(Z9 (Dk*(K:O))*‖κ (ι_fn f) - κ (ι_fn g)‖)^2:=by
   rw[QG,Qj (Q5 hI (QE K))];have hl:‖S f-S g‖^2=∫ y,((wM (d:=d) embed)^[k] (Sfn f-Sfn g).fn y)^2 ∂D:=by rw[<-real_inner_self_eq_norm_sq];change ∫ y,_*_ ∂D=_;simp_rw[<-sq];rfl
   rw[hl];refine (hDk ⟨(Sfn f-Sfn g).fn,(Sfn f-Sfn g).smooth⟩).trans ?_;rw[QF];refine Q3 ?_ hI;unfold wN
   calc ∑ o:Fin K,xI (2*k) (xl (λ z=>(xx (Q o) (W o) (Sfn f-Sfn g).fn z:X)))
       = ∑ o:Fin K,‖κ (ι_fn f) o - κ (ι_fn g) o‖^2:=yp rfl λ o _=>by
         have ut:=lp.norm_rpow_eq_tsum (by norm_num:(0:O) < (2:ENNReal).toReal) (κ (ι_fn f) o - κ (ι_fn g) o);simp only[QL,Y3] at ut;rw[ut];refine QV λ n=>?_;rw[hι_sub f g o n,Qp,Qg,Qn (Qt (Qm _) _),QG];refine congrArg (·*_) ?_;have hE:Z9 (xi n)^2=xi n:=Qj (wF n).le
         calc xi n^(2*k)=(Real.sqrt (xi n)^2)^(2*k):=by rw[hE]
           _=(Real.sqrt (xi n)^(2*k))^2:=by rw[<-Kh,<-Kh,Kr]
     _ ≤ ∑ _α:Fin K,‖κ (ι_fn f) - κ (ι_fn g)‖^2:=yq λ o _ => pow_le_pow_left₀ (Q7 _) (Xa (κ (ι_fn f) - κ (ι_fn g)) o) 2
     _=(K:O)*‖κ (ι_fn f) - κ (ι_fn g)‖^2:=by simp
  exact YE hE (Q5 (yi _) (Q7 _))
 have ua:W0 T:=by
  let r:O:=1;refine (Ko T.toLinearMap Yy).mpr ?_;refine isCompact_iff_totallyBounded_isComplete.mpr ⟨?_,isClosed_closure.isComplete⟩
  · rw[Metric.totallyBounded_iff];intro U hε
    let Lc:O:=Z9 (Dk*(K:O))+1;have hC:0 < Lc:=by positivity
    let V:O:=U/(8*Lc);have hδ_pos:0 < V:=XM hε (by positivity);let R:O:=(Real.sqrt Ck1+1)*(|r|+1);have u8:0 < R:=mul_pos (by linarith [Qm Ck1]) (by linarith [QI r]);have htb:=((Ko κ.toLinearMap u8).mp hκ_cpt).totallyBounded;obtain ⟨Y,hK,ub⟩:=Metric.totallyBounded_iff.mp htb V hδ_pos
    classical
    let hA:(Fin K->xB d)->H:=λ y =>
     if h:∃ f:U3 (d:=d) embed D k,‖f‖ ≤ |r|+1 ∧ dist (κ (ι_fn f)) y < V then
      T (h.choose:H)
     else 0
    refine ⟨hA '' Y,hK.image hA,?_⟩;refine (Qq Set.Subset.rfl).trans ?_
    have u2:T '' Metric.closedBall 0 r ⊆ ⋃ p ∈ hA '' Y,Metric.ball p (U/2):=by
     rintro _ ⟨v,hv,rfl⟩;obtain ⟨_,⟨f,rfl⟩,hf_dist⟩:=Metric.mem_closure_iff.mp (Kd v) (min 1 (U/(8*(‖T‖+1)))) (lt_min Yy (XM hε (by positivity)))
     have hD:‖f‖ <= |r|+1:=by
      have hv_n:‖v‖ <= |r|:=(by simpa[Wp,KR] using hv:‖v‖<=r).trans (Wt r);have hd1:dist v (f:H) < 1:=YC hf_dist (Yr _ _);have uA:‖(f:H)‖<=‖v‖+1:=by rw[Kl] at hd1;linarith [norm_sub_norm_le (f:H) v,norm_sub_rev v (f:H)]
      rw[UniformSpace.Completion.norm_coe] at uA;linarith
     have u0:κ (ι_fn f) ∈ closure (κ '' Metric.closedBall 0 R):=
      Qw ⟨ι_fn f,by
       rw[Wp,KR]
       exact (hι_norm f).trans ((Q3 hD (Qm _)).trans (Q8 (by linarith) (by linarith [QI r]))),rfl⟩
     obtain ⟨y,hyY,uh⟩:=mem_iUnion₂.mp (ub u0);have hY:∃ g:U3 (d:=d) embed D k,‖g‖ ≤ |r|+1 ∧ dist (κ (ι_fn g)) y < V:=⟨f,hD,uh⟩;refine mem_iUnion₂.mpr ⟨hA y,⟨y,hyY,rfl⟩,?_⟩;dsimp[hA];rw[dif_pos hY,Wn]
     have up:‖κ (ι_fn f) - κ (ι_fn hY.choose)‖ < 2*V:=by
      have h1:=dist_triangle_right (κ (ι_fn f)) (κ (ι_fn hY.choose)) y;rw[Wn] at uh;rw[<-Kl];linarith [h1,uh,hY.choose_spec.2]
     have ul:dist (T (f:H)) (T (hY.choose:H)) < U/4:=by
      rw[h5 f,h5 hY.choose,Kl,<-WW,UniformSpace.Completion.norm_coe];have uE:=(hS_lip_κ f hY.choose).trans (Q8 (show Z9 (Dk*(K:O))<=Lc by linarith) (Q7 _));have h2:Lc*‖κ (ι_fn f) - κ (ι_fn hY.choose)‖ < Lc*(2*V):=KI up hC;have h3:Lc*(2*V)=U/4:=by dsimp[V];field_simp [hC.ne'];ring
      exact uE.trans_lt (h2.trans_eq h3)
     have um:dist (T v) (T (f:H)) < U/4:=by
      rw[Kl,<-map_sub];have hd2:‖v-(f:H)‖ < U/(8*(‖T‖+1)):=by rw[<-Kl];exact YC hf_dist (Yd _ _)
      have h1:=T.le_opNorm (v-(f:H));have h2:‖T‖*‖v-(f:H)‖<=(‖T‖+1)*‖v-(f:H)‖:=Q8 (by linarith) (Q7 _);have h3:(‖T‖+1)*‖v-(f:H)‖ < (‖T‖+1)*(U/(8*(‖T‖+1))):=KI hd2 (by positivity);have h4:(‖T‖+1)*(U/(8*(‖T‖+1)))=U/8:=by field_simp [show (‖T‖+1:O) ≠ 0 by positivity]
      linarith
     exact (XD (T v) (T (f:H)) (T (hY.choose:H))).trans_lt (by linarith [um,ul])
    refine λ x hx=>?_;have hX:closure (T '' Metric.closedBall 0 r) ⊆ ⋃ p ∈ hA '' Y,Metric.closedBall p (U/2):=QD (u2.trans (iUnion₂_mono λ p _=>Q6)) ((hK.image hA).isClosed_biUnion λ _ _=>Wv);obtain ⟨p,hp,hxp⟩:=mem_iUnion₂.mp (hX hx);exact mem_iUnion₂.mpr ⟨p,hp,Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hxp).trans_lt (by linarith))⟩
 have ue:∀ a:M->O,Z5 d M a →∃ u:H,∀ x,J (T u) x=a x:=λ a ha=>by
  let f:U3 (d:=d) embed D k:=⟨wM (d:=d) embed a,k4 hemb ha⟩;have hSf:Sfn f=⟨a,ha⟩:=hi (Sfn f) ⟨a,ha⟩ (hSfn f);exact ⟨(f:H),λ x=>by rw[h5 f,h9 (S f) x];exact congrFun (congrArg U3.fn hSf) x⟩
 have uf:∀ v:H,WN (𝓘(O,Q2 d)) (𝓘(O,O)) 2 (J (T v)) ∧∀ x:M,let hH:=chartAt (Q2 d) x
   laplaceBeltrami (embed ∘ hH.symm) (J (T v) ∘ hH.symm) (hH x) =
    J (T v) x-J v x:=λ v=>by
  have hL:∀ n:ℕ,∃ f:U3 (d:=d) embed D k,dist v (f:H) < 1/((n:O)+1):=λ n=>by
   obtain ⟨y,⟨f,rfl⟩,hd⟩:=Metric.mem_closure_iff.mp (Kd v) (1/((n:O)+1)) (by positivity);exact ⟨f,hd⟩
  choose f_seq hf_seq using hL
  have he:Tendsto (λ n=>(f_seq n:H)) atTop (𝓝 v):=by
   rw[Metric.tendsto_atTop];intro U hε;obtain ⟨N,hN⟩:=exists_nat_gt (1/U);refine ⟨N,λ n hn=>?_⟩
   have h1:1/((n:O)+1) < U:=by
    rw[div_lt_iff₀ (by positivity)];have h2:1/U < (n:O)+1:=hN.trans_le (by exact_mod_cast (by omega:N<=n+1));rw[div_lt_iff₀ hε] at h2;linarith
   rw[dist_comm];exact (hf_seq n).trans h1
  have hι_c:∀ o:Fin K,CauchySeq (λ n=>ι_fn (f_seq n) o):=λ o=>by
   rw[Metric.cauchySeq_iff];intro U hε;obtain ⟨N,hN⟩:=Metric.cauchySeq_iff.mp (he.cauchySeq) (U/(Z9 Ck1+1)) (XM hε (by positivity));refine ⟨N,λ n hn m hm=>?_⟩;have hd:‖f_seq n-f_seq m‖ < U/(Real.sqrt Ck1+1):=by have:=hN n hn m hm;rwa[Kl,<-WW,UniformSpace.Completion.norm_coe] at this
   have hO:‖ι_fn (f_seq n) o - ι_fn (f_seq m) o‖=‖ι_fn (f_seq n-f_seq m) o‖:=by
    have hE:∀ a b:xB d,(∀ q,a q=b q)->a=b:=λ a b h=>by ext q;exact h q
    congr 1;refine hE _ _ λ q=>?_
    have hf:IsCompact (closure (x4 d)):=by
     rw[x5];exact KZ λ _=>KH
    have uo:Continuous (wU (-q)):=by unfold wU;fun_prop
    have h1:=xK hψ hρ_md hψ_tgt hρ_sub o (Sfn (f_seq n)).smooth;have h2:=xK hψ hρ_md hψ_tgt hρ_sub o (Sfn (f_seq m)).smooth;have hV:Sfn (f_seq n-f_seq m)=Sfn (f_seq n)-Sfn (f_seq m):=map_sub hR (f_seq n) (f_seq m);change _-_=_*xl (λ z=>(xx (Q o) (W o) (Sfn (f_seq n-f_seq m)).fn z:X)) q;rw[<-Yz,hV];congr 1;unfold xl;rw[<-integral_sub (f:=λ z=>(xx (Q o) (W o) (Sfn (f_seq n)).fn z:X)*wU (-q) z) (g:=λ z=>(xx (Q o) (W o) (Sfn (f_seq m)).fn z:X)*wU (-q) z) (((Ze.comp h1.1.continuous).mul uo).continuousOn.integrableOn_compact hf |>.mono_set Qw) (((Ze.comp h2.1.continuous).mul uo).continuousOn.integrableOn_compact hf |>.mono_set Qw)];refine XP (K1 λ _=>QM) (λ z _=>?_)
    by_cases uj:z ∈ (Q o).target <;> simp[xx,uj,show (Sfn (f_seq n)-Sfn (f_seq m)).fn=λ x=>(Sfn (f_seq n)).fn x-(Sfn (f_seq m)).fn x from rfl] <;> ring
   rw[Kl,hO];have h1:=(Xa (ι_fn (f_seq n-f_seq m)) o).trans (hι_norm (f_seq n-f_seq m));have h2:Z9 Ck1*‖f_seq n-f_seq m‖<=(Z9 Ck1+1)*‖f_seq n-f_seq m‖:=Q8 (by linarith) (Q7 _);have h3:(Z9 Ck1+1)*‖f_seq n-f_seq m‖ < (Z9 Ck1+1)*(U/(Z9 Ck1+1)):=KI hd (by positivity);rw[mul_div_cancel₀ _ (by positivity)] at h3;linarith
  classical
  choose c_lim hc_lim using λ o:Fin K=>Ys (hι_c o)
  let pα:Fin K->Q2 d->O:=λ o z =>
   if z ∈ x9 d then (x1 d (2*k+2) (c_lim o) z).re else 0
  have hr:∀ (o:Fin K) (n:ℕ) (z:Q2 d),z ∈ x9 d->x1 d (2*k+2) (ι_fn (f_seq n) o) z=(xx (Q o) (W o) (Sfn (f_seq n)).fn z:X):=λ o n z hz=>by
   have hG:=xK hψ hρ_md hψ_tgt hρ_sub o (Sfn (f_seq n)).smooth
   have h6:IsOpen (x9 d):=by
    have:x9 d=Set.univ.pi (λ _=>Set.Ioo (0:O) 1):=by ext z;simp[x9]
    rw[this];exact WD WI λ _ _=>Xl
   have uI:Summable (λ m:xL d=>‖xl (λ y=>(xx (Q o) (W o) (Sfn (f_seq n)).fn y:X)) m‖):=(kf (xv hG.1) (hG.2.1.comp_left Ky) ((Qq λ y hy=>by by_contra hn;exact hy (by simp[Za hn])).trans hG.2.2) 0).congr (λ m=>by rw[X4,QW];rfl)
   have us:x1 d (2*k+2) (ι_fn (f_seq n) o) z =
    ∑' m:xL d,xl (λ y=>(xx (Q o) (W o) (Sfn (f_seq n)).fn y:X)) m*wU m z:=by
    unfold x1;refine QV λ m=>?_;change ((Z9 (xi m))⁻¹^(2*k+2):X)*(((Z9 (xi m)^(2*k+2):O):X)*_)*_=_
    have uD:((Z9 (xi m))⁻¹^(2*k+2):X)*((Z9 (xi m)^(2*k+2):O):X)=1:=by
     have hs:(Z9 (xi m):X) ≠ 0:=by exact_mod_cast (kE m).ne'
     push_cast;rw[<-QG,inv_mul_cancel₀ hs,XY]
    rw[<-QF,uD,QW]
   rw[us];exact q0 (Ze.comp hG.1.continuous) uI z hz
  have h8:∀ (s:ℕ),d ≤ s -> ∀ (c e:xB d) (z:xH d),x1 d s (c-e) z=x1 d s c z-x1 d s e z:=λ s hds c e z=>by rw[sub_eq_add_neg,wb d s hds,show (-e:xB d)=(-1:X) • e by simp,w2,ZJ,<-sub_eq_add_neg]
  have u5:∀ (o:Fin K) (z:Q2 d),z ∈ x9 d->Tendsto (λ n=>xx (Q o) (W o) (Sfn (f_seq n)).fn z) atTop (𝓝 (pα o z)):=λ o z hz=>by
   simp only[pα,if_pos hz]
   have h1:Tendsto (λ n=>x1 d (2*k+2) (ι_fn (f_seq n) o) z) atTop (𝓝 (x1 d (2*k+2) (c_lim o) z)):=by
    rw[Metric.tendsto_atTop];intro U hε;obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp (hc_lim o) (U/(wp d+1)) (XM hε (by positivity [ki d]));refine ⟨N,λ n hn=>?_⟩;rw[Kl,<-h8 (2*k+2) (by dsimp[k];omega)];have hbd:=kB d (2*k+2) (by dsimp[k];omega) (ι_fn (f_seq n) o - c_lim o) z;have hd:=hN n hn;rw[Kl] at hd;have h2:wp d*‖ι_fn (f_seq n) o - c_lim o‖<=(wp d+1)*‖ι_fn (f_seq n) o - c_lim o‖:=Q8 (by linarith) (Q7 _)
    have h3:(wp d+1)*‖ι_fn (f_seq n) o - c_lim o‖ < U:=by
     have:=KI hd (by positivity [ki d]:0 < wp d+1)
     rwa[mul_div_cancel₀ _ (by positivity [ki d])] at this
    linarith
   exact (Complex.continuous_re.tendsto _).comp (h1.congr λ n=>hr o n z hz)
  have hh:∀ o:Fin K,tsupport (pα o) ⊆ Metric.closedBall (wL d) (1/4:O):=λ o =>
   QD (λ z hz=>by
    by_contra hn;apply hz
    by_cases ux:z ∈ x9 d
    · have h0:∀ n,xx (Q o) (W o) (Sfn (f_seq n)).fn z=0:=λ n=>by
       by_cases uj:z ∈ (Q o).target
       · simp only[xx,if_pos uj]
         have:(Q o).symm z ∉ tsupport (W o):=λ hm=>by
          obtain ⟨w,hw,uq⟩:=hρ_sub o hm;have hwz:w=z:=by rw[<- (Q o).right_inv uj,<-uq,(Q o).right_inv (by rw[hψ_tgt o];exact xy hw)]
          exact hn (Q6 (hwz ▸ hw))
         simp[Q0 this]
       · simp[xx,uj]
      exact W4 (u5 o z ux) (by simpa[h0] using KS)
    · dsimp only[pα];rw[if_neg ux]) Wv
  have h6:IsOpen (x9 d):=by
   have:x9 d=Set.univ.pi (λ _=>Set.Ioo (0:O) 1):=by ext z;simp[x9]
   rw[this];exact WD WI λ _ _=>Xl
  have hq:∀ o:Fin K,ContDiff O 2 (pα o):=λ o=>by
   rw[contDiff_iff_contDiffAt];intro z
   by_cases ux:z ∈ x9 d
   · exact (Complex.reCLM.contDiff.comp (qI d (2*k+2) (by dsimp[k];omega) (c_lim o))).contDiffAt.congr_of_eventuallyEq (by
     filter_upwards [h6.mem_nhds ux] with y hy;dsimp only[pα,Function.comp_apply];rw[if_pos hy];rfl)
   · have hnz:z ∉ Metric.closedBall (wL d) (1/4:O):=λ hm =>
      ux λ i _=>by
       have hd:dist (z i) (1/2)<=1/4:=(dist_le_pi_dist z (wL d) i).trans (by simpa[Wp] using hm);rw[Real.dist_eq,abs_le] at hd;exact ⟨by linarith,by linarith⟩
     exact (QB (c:=(0:O))).congr_of_eventuallyEq (by
       filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hnz] with y hy
       exact j5 λ hm=>hy (hh o hm))
  have hp_cs:∀ o:Fin K,Q1 (pα o):=λ o => Z2 (QY _ _) ((QH _).trans (hh o))
  have hB:J (T v)=⟨λ x=>∑ o:Fin K,xp (Q o) (pα o) x,K0 _ λ o _=>continuous_iff_continuousAt.mpr λ x=>by
    by_cases h7:x ∈ (Q o).source
    · exact ((hq o).continuous.continuousAt.comp ((Q o).continuousOn.continuousAt ((Q o).open_source.mem_nhds h7))).congr (by
      filter_upwards [(Q o).open_source.mem_nhds h7] with y hy;simp only[xp,if_pos hy,Function.comp_apply])
    · have hK_α:IsCompact ((Q o).symm '' Metric.closedBall (wL d) (1/4:O)):=
       (QY _ _).image_of_continuousOn ((Q o).continuousOn_symm.mono (xC hψ_tgt o))
      have uF:x ∉ (Q o).symm '' Metric.closedBall (wL d) (1/4:O):=λ ⟨z,hz,hzx⟩ => h7 (hzx ▸ (Q o).map_target (by rw[hψ_tgt o];exact xr hz))
      exact (W8 (y:=(0:O))).congr (by
       filter_upwards [hK_α.isClosed.isOpen_compl.mem_nhds uF] with y hy
       by_cases ui:y ∈ (Q o).source
       · simp only[xp,if_pos ui,Q0 λ hm=>hy ⟨Q o y,hh o hm,(Q o).left_inv ui⟩]
       · simp only[xp,if_neg ui])⟩:=by
   ext x;have h1:Tendsto (λ n=>J (T (f_seq n:H)) x) atTop (𝓝 (J (T v) x)):=((XR O x).comp (J.comp T)).continuous.tendsto v |>.comp he
   have h2:Tendsto (λ n=>J (T (f_seq n:H)) x) atTop (𝓝 (∑ o:Fin K,xp (Q o) (pα o) x)):=by
    have uv:∀ n,J (T (f_seq n:H)) x=∑ o:Fin K,xp (Q o) (xx (Q o) (W o) (Sfn (f_seq n)).fn) x:=λ n=>by
     rw[h5,h9];change (Sfn (f_seq n)).fn x=_
     have ht:∀ o,xp (Q o) (xx (Q o) (W o) (Sfn (f_seq n)).fn) x=W o x*(Sfn (f_seq n)).fn x:=λ o=>by
      by_cases h7:x ∈ (Q o).source
      · simp[xp,xx,h7,(Q o).map_source h7,(Q o).left_inv h7]
      · simp[xp,xx,h7,Q0 λ hm=>h7 (hρ_src o hm)]
     simp_rw[ht,<-Qr,hρ_sum x,QW]
    simp_rw[uv];refine QK _ λ o _=>?_
    by_cases h7:x ∈ (Q o).source
    · simp only[xp,if_pos h7]
      exact u5 o (Q o x) (by have h:=(Q o).map_source h7;rw[hψ_tgt o,qe] at h;exact λ k _=>h k)
    · simp[xp,h7]
   exact W4 h1 h2
  have hQ:∀ o:Fin K,WN (𝓘(O,Q2 d)) (𝓘(O,O)) 2 (xp (Q o) (pα o)):=λ o x=>by
   by_cases h7:x ∈ (Q o).source
   · exact ((hq o).contDiffAt.contMDiffAt.comp x ((Yl (hψ o) h7).of_le (Z0))).congr_of_eventuallyEq (by
     filter_upwards [(Q o).open_source.mem_nhds h7] with y hy;simp only[xp,if_pos hy,Function.comp_apply])
   · have hK_α:IsCompact ((Q o).symm '' Metric.closedBall (wL d) (1/4:O)):=
      (QY _ _).image_of_continuousOn ((Q o).continuousOn_symm.mono (xC hψ_tgt o))
     have uF:x ∉ (Q o).symm '' Metric.closedBall (wL d) (1/4:O):=λ ⟨z,hz,hzx⟩ => h7 (hzx ▸ (Q o).map_target (by rw[hψ_tgt o];exact xr hz))
     exact (contMDiffAt_const (c:=(0:O))).congr_of_eventuallyEq (by
      filter_upwards [hK_α.isClosed.isOpen_compl.mem_nhds uF] with y hy
      by_cases ui:y ∈ (Q o).source
      · simp only[xp,if_pos ui,Q0 λ hm=>hy ⟨Q o y,hh o hm,(Q o).left_inv ui⟩]
      · simp only[xp,if_neg ui])
  have uu:WN (𝓘(O,Q2 d)) (𝓘(O,O)) 2 (J (T v)):=by
   have uA:(J (T v):M->O)=λ x=>∑ o:Fin K,xp (Q o) (pα o) x:=funext λ x=>congrArg (λ f:C(M,O)=>f x) hB;rw[uA];exact ContMDiff.sum λ o _=>hQ o
  refine ⟨uu,λ x=>?_⟩;let ch:=chartAt (Q2 d) x;have hch_max:ch ∈ Z6 d M:=kM x;have hcx_t:ch x ∈ ch.target:=ch.map_source (Qv _ x);have hM:∀ (o:Fin K) (i:Fin d) (z:Q2 d),z ∈ x9 d->Tendsto (λ n=>fderiv O (xx (Q o) (W o) (Sfn (f_seq n)).fn) z (xe i)) atTop
    (𝓝 (fderiv O (pα o) z (xe i))):=λ o i z hz =>
   ws hψ hψ_tgt hρ_md hρ_sub (λ n=>(Sfn (f_seq n)).smooth) hc_lim hr (λ o z hz=>by dsimp only[pα];exact if_pos hz) h6 (by dsimp[k];omega) o i z hz
  have hT:Tendsto (λ n=>laplaceBeltrami (embed ∘ ch.symm) (J (T (f_seq n:H)) ∘ ch.symm) (ch x))
   atTop (𝓝 (laplaceBeltrami (embed ∘ ch.symm) (J (T v) ∘ ch.symm) (ch x))):=by
   have ud:∀ n,(J (T (f_seq n:H)):M->O)=(Sfn (f_seq n)).fn:=λ n=>by funext y;rw[h5,h9];rfl
   simp_rw[ud];exact wK hψ hψ_tgt hρ_md hρ_sub (λ n=>(Sfn (f_seq n)).smooth) hc_lim hr (λ o z hz=>by dsimp only[pα];exact if_pos hz) h6
    hemb hρ_sum hρ_src (by dsimp[k];omega)
    hh hq uu (funext λ y=>congrArg (λ f:C(M,O)=>f y) hB) hM x
  have hJ:Tendsto (λ n=>laplaceBeltrami (embed ∘ ch.symm) (J (T (f_seq n:H)) ∘ ch.symm) (ch x))
   atTop (𝓝 (J (T v) x-J v x)):=by
   have ur:∀ n,laplaceBeltrami (embed ∘ ch.symm) (J (T (f_seq n:H)) ∘ ch.symm) (ch x) =
    J (T (f_seq n:H)) x-J (f_seq n:H) x:=λ n=>by
    have h1:(J (T (f_seq n:H)):M->O)=(Sfn (f_seq n)).fn:=by funext y;rw[h5,h9];rfl
    have h2:J (f_seq n:H) x=(f_seq n).fn x:=h9 (f_seq n) x;have hs:=congrFun (hSfn (f_seq n)) x;dsimp[wM] at hs;rw[h1,h2];linarith
   simp_rw[ur];exact (((XR O x).comp (J.comp T)).continuous.tendsto v |>.comp he).sub (((XR O x).comp J).continuous.tendsto v |>.comp he)
  exact W4 hT hJ
 refine ⟨H,inferInstance,inferInstance,inferInstance,J,T,?_,?_,?_,?_⟩
 · exact ua
 · exact hW
 · exact ue
 · exact uf
end
end ManifoldElliptic
end

theorem OMA.solution : OMA.R_wp_quantum_unique_ergodicity_conjecture_R3_H1_R2.H1 := ManifoldElliptic.solution_main
