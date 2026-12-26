import OMAStatements.S_wp_generalized_riemann_hypothesis_for_selberg_class
/-! GRH for Selberg class is false (hexagon:2612.03876; math only, no external Lean code). -/
noncomputable section
namespace S
open Complex hiding exp log ofReal sqrt Gamma
open MeasureTheory Topology BigOperators
open Filter hiding pi
open _root_.Finset hiding pi
open Set hiding Icc Ico range pi
open ENNReal (ofReal ofReal_mul ofReal_add ofReal_le_ofReal ofReal_eq_zero ofReal_pos ofReal_pow ofReal_rpow_of_nonneg ofReal_inv_of_pos toReal_ofReal)
open Real (pi exp log sqrt Gamma)
open LSeries (term)
open Polynomial (derivative)
open ArithmeticFunction (vonMangoldt)
open scoped Real
open OMA.S_wp_generalized_riemann_hypothesis_for_selberg_class
abbrev O:=ℝ
abbrev P:=ℂ
alias wW:=measurableSet_Ioi
alias wX:=continuous_const
alias wY:=Complex.continuous_ofReal
alias wZ:=Real.pi_pos
alias w1:=measurableSet_Ioc
alias w2:=Real.rpow_le_rpow_of_exponent_le
alias w3:=abs_nonneg
alias w4:=mul_nonneg
alias w5:=ae_restrict_mem
alias w6:=Real.rpow_natCast
alias w7:=Real.rpow_nonneg
alias w8:=Complex.norm_cpow_eq_rpow_re_of_pos
alias w9:=Real.norm_eq_abs
alias xa:=mul_le_mul_of_nonneg_right
alias xb:=Nat.pos_of_ne_zero
alias xc:=Eventually.of_forall
alias xd:=Real.rpow_add
alias xe:=mem_filter
alias xf:=Real.exp_pos
alias xg:=Real.rpow_pos_of_pos
alias xh:=ofReal_integral_eq_lintegral_ofReal
alias xi:=Real.rpow_mul
alias xj:=Complex.norm_real
alias xk:=measurable_id
alias xl:=Real.GammaIntegral_convergent
alias xm:=abs_of_nonneg
alias xn:=Real.rpow_le_rpow_of_nonpos
alias xo:=ENNReal.ofReal_lt_top
alias xp:=measurable_const
alias xq:=ENNReal.ofReal_tsum_of_nonneg
alias xr:=lt_of_le_of_lt
alias xs:=Real.norm_of_nonneg
alias xt:=abs_mul
alias xu:=Real.rpow_neg
alias xv:=sum_congr
alias xw:=abs_of_pos
alias xx:=div_le_div_of_nonneg_right
alias xy:=Measurable.tsum
alias xz:=norm_mul
alias xA:=setIntegral_congr_fun
alias xB:=Complex.abs_re_le_norm
alias xC:=Finset.mem_Ico
alias xD:=tsum_congr
alias xE:=Real.rpow_one
alias xF:=Real.Gamma_eq_integral
alias xG:=congr_arg
alias xH:=Nat.cast_pow
alias xI:=Finset.mem_Icc
alias xJ:=Finset.mem_range
alias xK:=le_max_right
alias xL:=add_le_add
alias xM:=norm_nonneg
alias xN:=continuous_pow
alias xO:=setIntegral_mono_on
alias xP:=Complex.ofReal_ne_zero
alias xQ:=ENNReal.summable_toReal
alias xR:=Real.continuous_exp
alias xS:=ENNReal.tsum_mul_left
alias xT:=Complex.cpow_def_of_ne_zero
alias xU:=summable_of_ne_finset_zero
alias xV:=sq_nonneg
alias xW:=mul_assoc
alias xX:=Finset.mem_image
alias xY:=ContinuousOn.intervalIntegrable
alias xZ:=norm_tsum_le_tsum_norm
alias x2:=continuousOn_const
alias x3:=Real.rpow_le_rpow
alias x4:=continuous_id
alias x5:=le_max_left
alias x6:=lt_of_lt_of_le
alias x7:=Nat.pow_lt_pow_right
alias x8:=Nat.mem_primeFactors
alias x9:=Real.exp_le_exp
alias ya:=one_mul
alias yb:=sum_le_sum
alias yc:=pow_le_pow_left₀
alias yd:=hasFiniteIntegral_iff_ofReal
alias ye:=div_eq_mul_inv
alias yf:=ofReal_le_ofReal
alias yg:=summable_of_sum_le
alias yh:=sum_sub_distrib
alias yi:=Real.exp_add
alias yj:=norm_div
alias yk:=Complex.ofReal_log
alias yl:=tsum_nonneg
alias ym:=Finset.abs_sum_le_sum_abs
alias yn:=differentiableAt_id
alias yo:=hasDerivAt_id
alias yp:=Real.mul_rpow
alias yq:=Finset.sum_eq_single
alias yr:=sum_le_sum_of_subset_of_nonneg
alias ys:=lintegral_mono_ae
alias yt:=measurable_fst
alias yu:=Real.log_le_sub_one_of_pos
alias yv:=inv_anti₀
alias yw:=zero_lt_one
alias yx:=Nat.dvd_of_mem_divisors
alias yy:=lintegral_const_mul
alias yz:=mul_zero
alias yA:=div_le_div_of_nonneg_left
alias yB:=sum_add_distrib
alias yC:=measurable_snd
alias yD:=intervalIntegrable_const
alias yE:=Complex.continuous_re
alias yF:=Real.add_one_le_exp
alias yG:=Set.uIcc_of_le
alias yH:=integral_comp_mul_left_Ioi
alias yI:=Nat.prime_dvd_prime_iff_eq
alias yJ:=Complex.integral_boundary_rect_eq_zero_of_differentiableOn
alias yK:=mul_one
alias yL:=toReal_ofReal
alias yM:=Complex.ofReal_re
alias yN:=mul_ne_zero
alias yO:=summable_nat_add_iff
alias yP:=Metric.ball_subset_closedBall
alias yQ:=sum_insert
alias yR:=pow_nonneg
alias yS:=Real.log_pos
alias yT:=tendsto_const_nhds
alias yU:=integrableOn_Ioi_comp_mul_left_iff
alias yV:=ArithmeticFunction.vonMangoldt_apply_prime
alias yW:=ENNReal.ofReal_le_ofReal_iff
alias yX:=mul_sum
alias yY:=Nat.cast_ne_zero
alias yZ:=pow_ne_zero
alias y2:=Finset.mem_insert
alias y3:=Real.Gamma_nat_eq_factorial
alias y4:=norm_add_le
alias y5:=Metric.ball_mem_nhds
alias y6:=Finset.mem_singleton
alias y7:=ENNReal.mul_top
alias y8:=Complex.cpow_neg
alias y9:=Complex.ofReal_natCast
alias za:=differentiable_id
alias zb:=ae_lt_top
alias zc:=inv_le_one_of_one_le₀
alias zd:=sq_pos_of_pos
alias ze:=Function.mem_support
alias zf:=ENNReal.tsum_le_tsum
alias zg:=Complex.ofReal_ofNat
alias zh:=Real.rpow_sub
alias zi:=lt_trans
alias zj:=lintegral_tsum
alias zk:=Complex.ofReal_im
alias zl:=hasSum_geometric_of_lt_one
alias zm:=Metric.mem_closedBall_self
alias zn:=Nat.cast_nonneg
alias zo:=zero_mul
alias zp:=if_false
alias zq:=ArithmeticFunction.vonMangoldt_apply_pow
alias zr:=Nat.le_floor_iff
alias zs:=Complex.cpow_add
alias zt:=Nat.sub_add_cancel
alias zu:=Complex.ofReal_mul
alias zv:=max_eq_right
alias zw:=one_lt_pow₀
alias zx:=div_le_div₀
alias zy:=Complex.mul_re
alias zz:=setIntegral_mono_set
alias zA:=mul_pow
alias zB:=Finset.prod_mul_distrib
alias zC:=div_nonneg
alias zD:=Polynomial.coeff_C_mul_X_pow
alias zE:=ne_of_gt
alias zF:=mul_comm
alias zG:=nsmul_eq_mul
alias zH:=dist_eq_norm
alias zI:=Nat.pow_left_injective
alias zJ:=integrableOn_Ioi_rpow_of_lt
alias zK:=max_eq_left
alias zL:=Real.rpow_le_one
alias zM:=Nat.mem_divisors
alias zN:=prod_congr
alias zO:=add_nonneg
alias zP:=isPrimePow_nat_iff
alias zQ:=Nat.factorial_succ
alias zR:=Nat.add_sub_cancel
alias zS:=riemannZeta_def_of_ne_zero
alias zT:=tendsto_zero_iff_norm_tendsto_zero
alias zU:=integral_nonneg_of_ae
alias zV:=Real.log_le_log
alias zW:=tsum_eq_sum
alias zX:=smul_eq_mul
alias zY:=norm_sub_le
alias zZ:=Complex.normSq_apply
alias z0:=ofReal_pos
alias z1:=Nat.le_of_dvd
alias z2:=Real.summable_pow_div_factorial
alias z3:=intervalIntegrable_iff_integrableOn_Ioc_of_le
alias z4:=tendsto_nhds_unique
alias z5:=eventually_gt_atTop
alias z6:=Set.uIoc_of_le
alias z7:=Complex.norm_exp
alias z8:=Nat.pow_right_injective
alias z9:=one_pos
alias Aa:=abs_neg
alias Ab:=sum_nonneg
alias Ac:=zpow_natCast
alias Ad:=integral_mul_const
alias Ae:=Finset.sum_eq_zero
alias Af:=Complex.continuous_exp
alias Ag:=continuousOn_id
alias Ah:=Real.log_nonneg
alias Ai:=Metric.mem_ball
alias Aj:=Nat.mem_divisorsAntidiagonal
alias Ak:=Complex.arg_ofReal_of_nonneg
alias Al:=Real.log_rpow
alias Am:=Finset.le_sup
alias An:=continuous_const_cpow
alias Ao:=pow_pos
alias Ap:=Real.rpow_neg_one
alias Aq:=tsum_eq_tsum_of_ne_zero_bij
alias Ar:=Nat.dvd_of_mem_primeFactors
alias As:=norm_one
alias At:=sum_subset
alias Au:=abs_add_le
alias Av:=tsum_mul_right
alias Aw:=Real.rpow_zero
alias Ax:=Complex.add_re
alias Ay:=differentiable_const
alias Az:=Real.summable_nat_rpow_inv
alias AA:=Polynomial.finsetSum_coeff
alias AB:=sum_const
alias AC:=Real.log_pow
alias AD:=Nat.cast_pos
alias AE:=Complex.I_re
alias AF:=Complex.I_im
alias AG:=Real.one_le_rpow
alias AH:=Real.exp_nat_mul
alias AI:=Complex.cpow_one
alias AJ:=ArithmeticFunction.vonMangoldt_nonneg
alias AK:=eventually_ge_atTop
alias AL:=norm_neg
alias AM:=add_comm
alias AN:=Real.enorm_eq_ofReal_abs
alias AO:=if_true
alias AP:=pow_eq_zero_iff
alias AQ:=lintegral_congr
alias AR:=Real.arctan_neg
alias AS:=Complex.sq_norm
alias AT:=Nat.not_prime_zero
alias AU:=Finset.mem_biUnion
alias AV:=Nat.prod_factorization_pow_eq_self
alias AW:=isOpen_lt
alias AX:=div_le_iff₀
alias AY:=Nat.le_ceil
alias AZ:=Set.Ioc_subset_Icc_self
alias A0:=ContinuousOn.cpow_const
alias A1:=intervalIntegral_tendsto_integral
alias A2:=Nat.cast_one
alias A3:=tsum_eq_single
alias A4:=hasDerivAt_pow
alias A5:=isOpen_compl_singleton
alias A6:=Finset.sum_fiberwise_of_maps_to
alias A7:=inv_lt_one_of_one_lt₀
alias A8:=div_le_one
alias A9:=Complex.re_ofNat
alias Ba:=inv_pos
alias Bb:=mul_left_comm
alias Bc:=pow_succ
alias Bd:=le_trans
alias Be:=le_of_eq
alias Bf:=mul_div_cancel_left₀
alias Bg:=Polynomial.coeff_mul
alias Bh:=slope_def_field
alias Bi:=inv_mul_cancel₀
alias Bj:=dist_zero_right
alias Bk:=differentiableAt_riemannZeta
alias Bl:=Complex.ofReal_cpow
alias Bm:=Complex.conj_ofReal
alias Bn:=sum_mul
alias Bo:=norm_pos_iff
alias Bp:=le_self_pow₀
alias Bq:=dslope_of_ne
alias Br:=Function.iterate_succ_apply
alias Bs:=zpow_neg
alias Bt:=norm_inv
alias Bu:=tendsto_id
alias Bv:=sub_nonneg
alias Bw:=sub_neg_eq_add
alias Bx:=lt_of_le_of_ne
alias By:=Complex.ofReal_neg
alias Bz:=Complex.ofReal_inv
alias BA:=aestronglyMeasurable_const
alias BB:=Nat.support_factorization
alias BC:=Nat.eq_of_mul_eq_mul_left
alias BD:=pow_one
alias BE:=pow_add
alias BF:=add_mul
alias BG:=Finset.sum_filter
alias BH:=Complex.I_ne_zero
alias BI:=abs_of_nonpos
alias BJ:=Real.inv_rpow
alias BK:=Real.div_rpow
alias BL:=Complex.cpow_ne_zero_iff
alias BM:=Complex.norm_le_of_forall_mem_frontier_norm_le
alias BN:=ArithmeticFunction.LSeriesSummable_vonMangoldt
alias BO:=Nat.succ_ne_zero
alias BP:=Nat.minFac_prime
alias BQ:=Complex.im_ofNat
alias BR:=tendsto_neg_atTop_atBot
alias BS:=summable_prod_of_nonneg
alias BT:=integral_mono_of_nonneg
alias BU:=Finset.mem_image_of_mem
alias BV:=ContinuousOn.rpow_const
alias BW:=mul_sub
alias BX:=div_pow
alias BY:=abs_sub
alias BZ:=abs_div
alias B0:=closure_ball
alias B1:=Nat.cast_add
alias B2:=Finset.prod_range_succ
alias B3:=Complex.abs_im_le_norm
alias B4:=mul_inv_cancel₀
alias B5:=mul_div_cancel₀
alias B6:=div_le_div_iff₀
alias B7:=Finset.sum_comm
alias B8:=Nat.factorization_mul
alias B9:=Metric.mem_closedBall
alias Ca:=Finset.prod_singleton
alias Cb:=neg_zero
alias Cc:=ne_of_lt
alias Cd:=and_self
alias Ce:=sub_ne_zero
alias Cf:=le_div_iff₀
alias Cg:=Complex.ext
alias Ch:=sum_range_succ
alias Ci:=Real.Gamma_one
alias Cj:=Nat.minFac_dvd
alias Ck:=Complex.add_im
alias Cl:=integrable_finsetSum
alias Cm:=Polynomial.coeff_one
alias Cn:=Nat.pow_le_pow_right
alias Co:=Ioc_union_Ioi_eq_Ioi
alias Cp:=Int.lt_floor_add_one
alias Cq:=Finset.disjoint_left
alias Cr:=Complex.norm_natCast
alias Cs:=Complex.div_ofNat_re
alias Ct:=Complex.cpow_neg_one
alias Cu:=one_pow
alias Cv:=one_div
alias Cw:=mem_coe
alias Cx:=sum_image
alias Cy:=Real.exp_le_one_iff
alias Cz:=Real.continuous_cos
alias CA:=Nat.pow_le_pow_left
alias CB:=Finset.card_le_card
alias CC:=Complex.ofReal_zero
alias CD:=Real.rpow_le_one_of_one_le_of_nonpos
alias CE:=filter_subset
alias CF:=Real.one_rpow
alias CG:=Metric.closedBall_subset_closedBall
alias CH:=Complex.hasSum_taylorSeries_neg_log
alias CI:=integral_finsetSum
alias CJ:=div_mul_eq_mul_div
alias CK:=Nat.div_mul_cancel
alias CL:=Complex.re_le_norm
alias CM:=Complex.ofReal_div
alias CN:=enorm_integral_le_lintegral_enorm
alias CO:=ContinuousOn.aestronglyMeasurable
alias CP:=abs_pow
alias CQ:=abs_one
alias CR:=zero_sub
alias CS:=sub_self
alias CT:=card_pos
alias CU:=abs_sub_comm
alias CV:=Nat.succ_pos
alias CW:=setIntegral_union
alias CX:=Nat.factorial_pos
alias CY:=Complex.cpow_conj
alias CZ:=riemannZeta_ne_zero_of_one_le_re
alias C3:=Measurable.aestronglyMeasurable
alias C4:=Complex.Gamma_ne_zero_of_re_pos
alias C5:=norm_sub_norm_le
alias C6:=measurableSet_lt
alias C7:=Nat.le_induction
alias C8:=one_le_pow₀
alias C9:=neg_one_mul
alias Da:=neg_ne_zero
alias Db:=cauchySeq_tendsto_of_complete
alias Dc:=Polynomial.natDegree_C_mul_le
alias Dd:=Polynomial.eval_multiset_prod
alias De:=Nat.prime_of_mem_primeFactors
alias Df:=Metric.closedBall_subset_ball
alias Dg:=Real.pi_lt_four
alias Dh:=Real.one_le_exp
alias Di:=Nat.strongRecOn
alias Dj:=Complex.exp_add
alias Dk:=completedRiemannZeta_one_sub
alias Dl:=sub_pos
alias Dm:=mul_inv
alias Dn:=inv_pow
alias Do:=div_pos
alias Dp:=tendsto_natCast_atTop_atTop
alias Dq:=Polynomial.natDegree_sub_le
alias Dr:=Function.iterate_zero_apply
alias Ds:=sum_nbij
alias Dt:=norm_pow
alias Du:=le_of_lt
alias Dv:=inv_nonneg
alias Dw:=Nat.one_le_pow
alias Dx:=Nat.mul_le_mul
alias Dy:=Measurable.mul
alias Dz:=Complex.norm_I
alias DA:=Complex.mul_im
alias DB:=eq_neg_of_add_eq_zero_left
alias DC:=Nat.mul_lt_mul_of_lt_of_lt
alias DD:=Nat.le_of_mul_le_mul_right
alias DE:=LSeries_one_eq_riemannZeta
alias DF:=Real.summable_nat_pow_inv
alias DG:=Polynomial.derivative_sub
alias DH:=Polynomial.derivative_mul
alias DI:=Nat.add_one_mul_choose_eq
alias DJ:=Complex.Gamma_eq_integral
alias DK:=le_of_tendsto
alias DL:=dvd_mul_right
alias DM:=Nat.cast_zero
alias DN:=lintegral_lintegral_swap
alias DO:=mem_erase
alias DP:=map_ofNat
alias DQ:=integral_Ioi_rpow_of_lt
alias DR:=differentiableOn_dslope
alias DT:=Polynomial.derivative_X
alias DU:=Polynomial.derivative_C
alias DV:=LSeries.term_of_ne_zero
alias DW:=Finset.prod_inv_distrib
alias DX:=Finset.prod_div_distrib
alias DY:=Finset.card_eq_sum_ones
alias DZ:=sub_mul
alias D0:=map_mul
alias D1:=inv_one
alias D2:=summable_sum
alias D3:=dvd_pow_self
alias D4:=dvd_mul_left
alias D5:=Real.exp_neg
alias D6:=Nat.div_self
alias D7:=Nat.cast_mul
alias D8:=Int.floor_le
alias D9:=Complex.I_sq
alias Ea:=tendsto_rpow_neg_atTop
alias Eb:=le_mul_of_one_le_right
alias Ec:=inv_mul_eq_iff_eq_mul₀
alias Ed:=differentiableAt_const
alias Ee:=Polynomial.coeff_X_pow
alias Ef:=Polynomial.coeff_C_mul
alias Eg:=tendsto_add_atTop_nat
alias Eh:=setIntegral_indicator
alias Ei:=mul_div_cancel_right₀
alias Ej:=Real.Gamma_pos_of_pos
alias Ek:=Nat.factorization_pow
alias El:=Nat.factorial_ne_zero
alias Em:=Metric.isBounded_ball
alias En:=Ioc_disjoint_Ioi_same
alias Eo:=Finset.sum_const_zero
alias Ep:=zero_pow
alias Eq:=pow_zero
alias Er:=sub_eq_zero
alias Es:=prod_eq_one
alias Et:=pow_le_one₀
alias Eu:=one_lt_inv₀
alias Ev:=mul_eq_zero
alias Ew:=isCompact_closedBall
alias Ex:=Real.rpow_def_of_pos
alias Ey:=Polynomial.coeff_sub
alias Ez:=Nat.primeFactors_pow
alias EA:=Nat.lt_floor_add_one
alias EB:=Nat.choose_succ_succ
alias EC:=Int.measurable_floor
alias ED:=Finset.sum_singleton
alias EE:=Finset.single_le_sum
def bm (n:ℕ):O:=∑j∈Icc 1 n,(j:O)⁻¹
lemma cl (n:ℕ) (hn:1<=n):
  0<=bm n - log n/\bm n - log n<=1:= by
 have jG:∀m:ℕ,1<=m->log (m+1:O)<=bm m:= by
  intro m hm
  induction m,hm using C7 with
  | base=>
   simp only[bm,Finset.Icc_self,ED,A2,D1];have h:=yu (by norm_num:(0:O)<1+1);norm_num at h ⊢;linarith
  | succ k hk ih=>
   have k8:(0:O)<k+1:=by{positivity};have de:log ((k:O)+2) - log ((k:O)+1)<=((k:O)+1)⁻¹:=by{rw[<-Real.log_div (by positivity) (by positivity)];have h:=yu (show (0:O)<(k+2)/(k+1) by{positivity});have cK:((k:O)+2)/((k:O)+1) - 1=((k:O)+1)⁻¹:=by{field_simp;ring};linarith}
   have kN:bm (k+1)=bm k+((k:O)+1)⁻¹:= by
    unfold bm
    rw[show Icc 1 (k+1)=insert (k+1) (Icc 1 k) by
     ext x;simp;omega]
    rw[yQ (by simp)];push_cast;ring
   rw[kN];push_cast at de ⊢;have mX:(k:O)+1+1=(k:O)+2:=by{ring};rw[mX];linarith [ih,de]
 have sB:∀m:ℕ,1<=m->bm m<=1+log m:= by
  intro m hm
  induction m,hm using C7 with
  | base=>
   simp[bm]
  | succ k hk ih=>
   have k8:(0:O)<k:=by{positivity};have uA:(0:O)<k+1:=by{positivity};have de:((k:O)+1)⁻¹<=log ((k:O)+1) - log (k:O):=by{have h:=yu (show (0:O)<(k:O)/((k:O)+1) by{positivity});rw[Real.log_div (by positivity) (by positivity)] at h;have cK:(k:O)/((k:O)+1) - 1=-((k:O)+1)⁻¹:=by{field_simp;ring};linarith}
   have kN:bm (k+1)=bm k+((k:O)+1)⁻¹:= by
    unfold bm
    rw[show Icc 1 (k+1)=insert (k+1) (Icc 1 k) by
     ext x;simp;omega]
    rw[yQ (by simp)];push_cast;ring
   rw[kN];push_cast at de ⊢;linarith
 constructor;{have h1:log (n:O)<=log ((n:O)+1):=zV (by positivity) (by linarith);linarith [jG n hn]};{linarith [sB n hn]}
lemma cj (n:ℕ):∑j∈Icc 1 n,((j:O) ^ 2)⁻¹<=2:= by
 induction n with
 | zero=>norm_num
 | succ k ih=>
  cases k with
  | zero=>norm_num
  | succ m=>
   have sn:∀r:ℕ,∑j∈Icc 2 (r+1),((j:O) ^ 2)⁻¹<=1 - ((r+1:ℕ):O)⁻¹:= by
    intro r
    induction r with
    | zero=>norm_num
    | succ t iht=>
     rw[show Icc 2 (t+2)=insert (t+2) (Icc 2 (t+1)) by
      ext x;simp;omega]
     rw[yQ (by simp)];have cZ:(((t+2:ℕ):O) ^ 2)⁻¹<=((t+1:ℕ):O)⁻¹ - ((t+2:ℕ):O)⁻¹:=by{push_cast;have h1:(0:O)<(t:O)+1:=by{positivity};have h2:(0:O)<(t:O)+2:=by{positivity};rw[inv_sub_inv (zE h1) (zE h2)];rw[show (t:O)+2 - ((t:O)+1)=1 by{ring},Cv];exact yv (mul_pos h1 h2) (by nlinarith)};linarith
   rw[show Icc 1 (m+2)=insert 1 (Icc 2 (m+2)) by
    ext x;simp;omega]
   rw[yQ (by simp)];have h:=sn (m+1);have c8:(0:O)<=((m+2:ℕ):O)⁻¹:=by{positivity};push_cast at h c8 ⊢;have tL:((1:O) ^ 2)⁻¹=1:=by{norm_num};have r0:(m:O)+1+1=(m:O)+2:=by{ring};rw[tL];rw[r0] at h;linarith
lemma bI {z:P} (hz:‖z‖<=1/2):
  ‖(1+z)*Complex.exp (-z)‖<=exp (3*‖z‖ ^ 2):= by
 have h1:‖Complex.exp (-z) - 1 - (-z)‖<=‖-z‖ ^ 2:=Complex.norm_exp_sub_one_sub_id_le (by simpa using Bd hz (by norm_num));rw[AL,Bw] at h1;set r:=Complex.exp (-z) - 1+z;have gK:Complex.exp (-z)=1 - z+r:=by{simp[r]};have gB:(1+z)*Complex.exp (-z)=1 - z ^ 2+(1+z)*r:=by{rw[gK];ring}
 have hD:‖(1+z)*Complex.exp (-z)‖<=1+3*‖z‖ ^ 2:= by
  rw[gB]
  calc
   ‖1 - z ^ 2+(1+z)*r‖ <=‖1 - z ^ 2‖+‖(1+z)*r‖:=y4 _ _
   _<=(‖(1:P)‖+‖z ^ 2‖)+‖1+z‖*‖r‖:=by{gcongr;{exact zY _ _};{exact (xz _ _).le}}
   _<=(1+‖z‖ ^ 2)+(1+‖z‖)*‖z‖ ^ 2:=by{have qa:‖1+z‖<=1+‖z‖:=by{simpa using y4 (1:P) z};rw[As,Dt];gcongr}
   _<=1+3*‖z‖ ^ 2:=by nlinarith [xM z]
 exact hD.trans (by linarith [yF (3*‖z‖ ^ 2)])
theorem bL (s:P):
  ‖(Complex.Gamma s)⁻¹‖<=exp (12*(‖s‖ ^ 2+1)):= by
 by_cases hG:Complex.Gamma s=0;{rw[hG,inv_zero,norm_zero];positivity};have gP:Tendsto (fun n=>‖(Complex.GammaSeq s n)⁻¹‖) atTop (𝓝 ‖(Complex.Gamma s)⁻¹‖):=((Complex.GammaSeq_tendsto_Gamma s).inv₀ hG).norm
 have jH:∀n:ℕ,1<=n->‖(Complex.GammaSeq s n)⁻¹‖<=exp (12*(‖s‖ ^ 2+1)):= by
  intro n hn;have gg:(0:O)<n:=by positivity
  have nu:(Complex.GammaSeq s n)⁻¹=
    s*Complex.exp (s*((bm n - log n:O):P)) *∏j∈Icc 1 n,((1+s/(j:P))*Complex.exp (-s/(j:P))):= by
   rw[Complex.GammaSeq,inv_div]
   have jg:∏j∈range (n+1),(s+j)=
     s *∏j∈Icc 1 n,(s+j):= by
    rw[Finset.prod_range_succ'];simp only[DM,add_zero,zF];congr 1
    refine Finset.prod_bij (fun k _=>k+1) ?_ ?_ ?_ ?_
    {intro k hk;simp only[xJ] at hk;simp;omega};{intro a _ b _ h;omega};{intro b hb;simp only[xI] at hb;exact ⟨b - 1,by simp;omega,by omega⟩};{intro k _;push_cast;rfl}
   have fp:(n.factorial:P)=∏j∈Icc 1 n,(j:P):= by
    have tQ:∀m:ℕ,∏j∈Icc 1 m,j=m.factorial:= by
     intro m
     induction m with
     | zero=>simp
     | succ k ih=>
      rw[show Icc 1 (k+1)=insert (k+1) (Icc 1 k) by
       ext x;simp;omega,Finset.prod_insert (by simp),ih,zQ]
    rw[<-tQ n,Nat.cast_prod]
   have rR:(∏j∈Icc 1 n,(s+j))/(n.factorial:P)=
     ∏j∈Icc 1 n,(1+s/(j:P)):= by
    rw[fp,<-DX]
    refine zN rfl fun j hj=>?_
    have ww:(j:P)≠0:=yY.mpr (by simp at hj;omega);field_simp;ring
   have kJ:∏j∈Icc 1 n,Complex.exp (-s/(j:P))=
     Complex.exp (-s*((bm n:O):P)):= by
    rw[<-Complex.exp_sum];congr 1;unfold bm;push_cast;rw[yX]
    refine xv rfl fun j _=>by ring
   have ld:((n:P) ^ s)⁻¹=Complex.exp (-s*((log n:O):P)):=by{rw[<-y8,xT (yY.mpr (by omega))];rw[<-y9,<-yk gg.le];ring_nf};rw[jg,zB,kJ]
   have he:Complex.exp (s*((bm n - log n:O):P)) *
     Complex.exp (-s*((bm n:O):P))=((n:P) ^ s)⁻¹:= by
    rw[ld,<-Dj];congr 1;push_cast;ring
   rw[show s*Complex.exp (s*((bm n - log n:O):P)) *
     ((∏j∈Icc 1 n,(1+s/(j:P)))*Complex.exp (-s*((bm n:O):P)))=
    s*(Complex.exp (s*((bm n - log n:O):P))*Complex.exp (-s*((bm n:O):P))) *∏j∈Icc 1 n,(1+s/(j:P)) by ring]
   rw[he,<-rR];ring
  rw[nu,xz,xz,norm_prod];have tk:=cl n hn
  have kS:‖Complex.exp (s*((bm n - log n:O):P))‖<=exp ‖s‖:= by
   rw[z7];apply x9.mpr;have:(s*((bm n - log n:O):P)).re=s.re*(bm n - log n):=by{rw[zy,yM,zk,yz,sub_zero]};rw[this]
   calc
    s.re*(bm n - log n) <=|s.re| * |bm n - log n|:=(le_abs_self _).trans (by rw[xt])
    _<=‖s‖*1:=by{gcongr;{exact xB s};{rw[xm tk.1];exact tk.2}}
    _=‖s‖:=yK _
  have vi:‖s‖<=exp ‖s‖:=by linarith [yF ‖s‖]
  have d8:∀j∈Icc 1 n,
    ‖(1+s/(j:P))*Complex.exp (-s/(j:P))‖<=exp ((if (j:O)<=2*‖s‖ then 2*‖s‖ else 0)+3*‖s‖ ^ 2*((j:O) ^ 2)⁻¹):= by
   intro j hj;have vU:1<=j:=(xI.mp hj).1;have q5:(0:O)<j:=by{positivity};by_cases i5:(j:O)<=2*‖s‖
   ·
    rw[if_pos i5,xz,z7]
    have h1:‖1+s/(j:P)‖<=exp (‖s‖/j):= by
     calc
      ‖1+s/(j:P)‖<=‖(1:P)‖+‖s/(j:P)‖:=y4 _ _
      _=1+‖s‖/j:=by simp
      _<=exp (‖s‖/j):=by linarith [yF (‖s‖/j)]
    have h2:(-s/(j:P)).re<=‖s‖/j:= by
     calc
      (-s/(j:P)).re<=‖-s/(j:P)‖:=CL _
      _=‖s‖/j:=by simp
    calc
     ‖1+s/(j:P)‖*exp (-s/(j:P)).re <=exp (‖s‖/j)*exp (‖s‖/j):=by gcongr
     _=exp (2*(‖s‖/j)):=by rw[<-yi];ring_nf
     _<=exp (2*‖s‖+3*‖s‖ ^ 2*((j:O) ^ 2)⁻¹):=by{apply x9.mpr;have hdiv:‖s‖/j<=‖s‖:=div_le_self (xM s) (by exact_mod_cast vU);have dY:0<=3*‖s‖ ^ 2*((j:O) ^ 2)⁻¹:=by{positivity};linarith}
   ·
    rw[if_neg i5,zero_add];push Not at i5;have vp:‖s/(j:P)‖<=1/2:=by{rw[yj,Cr,AX q5];linarith};have h:=bI vp
    rw[show -(s/(j:P))=-s/(j:P) by ring] at h
    refine h.trans (Be ?_)
    congr 1;rw[yj,Cr];ring
  have lU:∏j∈Icc 1 n,‖(1+s/(j:P))*Complex.exp (-s/(j:P))‖<=
    exp (4*‖s‖ ^ 2+6*‖s‖ ^ 2):= by
   calc
    ∏j∈Icc 1 n,‖(1+s/(j:P))*Complex.exp (-s/(j:P))‖ <=∏j∈Icc 1 n,
      exp ((if (j:O)<=2*‖s‖ then 2*‖s‖ else 0)+3*‖s‖ ^ 2*((j:O) ^ 2)⁻¹):=
     Finset.prod_le_prod (fun _ _=>xM _) d8
    _=exp (∑j∈Icc 1 n,
      ((if (j:O)<=2*‖s‖ then 2*‖s‖ else 0)+3*‖s‖ ^ 2*((j:O) ^ 2)⁻¹)):= by
     rw[Real.exp_sum]
    _<=exp (4*‖s‖ ^ 2+6*‖s‖ ^ 2):= by
     apply x9.mpr;rw[yB]
     have hA:∑j∈Icc 1 n,(if (j:O)<=2*‖s‖ then 2*‖s‖ else 0)<=
       4*‖s‖ ^ 2:= by
      rw[Finset.sum_ite,Eo,add_zero,AB,zG]
      have du:(Icc 1 n).filter (fun j:ℕ=>(j:O)<=2*‖s‖)⊆
        Icc 1 ⌊2*‖s‖⌋₊:= by
       intro j hj;simp only[xe,xI] at hj ⊢;exact ⟨hj.1.1,Nat.le_floor hj.2⟩
      have dZ:(((Icc 1 n).filter (fun j:ℕ=>(j:O)<=2*‖s‖)).card:O)<=
        2*‖s‖:= by
       calc
        (((Icc 1 n).filter (fun j:ℕ=>(j:O)<=2*‖s‖)).card:O) <=((Icc 1 ⌊2*‖s‖⌋₊).card:O):=by exact_mod_cast CB du
        _=(⌊2*‖s‖⌋₊:O):=by simp[Nat.card_Icc]
        _<=2*‖s‖:=Nat.floor_le (by positivity)
      calc
       (((Icc 1 n).filter (fun j:ℕ=>(j:O)<=2*‖s‖)).card:O)*(2*‖s‖) <=(2*‖s‖)*(2*‖s‖):=by gcongr
       _=4*‖s‖ ^ 2:=by ring
     have hB:∑j∈Icc 1 n,3*‖s‖ ^ 2*((j:O) ^ 2)⁻¹<=6*‖s‖ ^ 2:=by{rw[<-yX];nlinarith [cj n,xV ‖s‖]};linarith
  calc
   ‖s‖*‖Complex.exp (s*((bm n - log n:O):P))‖ *
     ∏j∈Icc 1 n,‖(1+s/(j:P))*Complex.exp (-s/(j:P))‖
    <=exp ‖s‖*exp ‖s‖*exp (4*‖s‖ ^ 2+6*‖s‖ ^ 2):=by gcongr
   _=exp (2*‖s‖+10*‖s‖ ^ 2):=by{rw[<-yi,<-yi];ring_nf}
   _<=exp (12*(‖s‖ ^ 2+1)):=by{apply x9.mpr;nlinarith [xV (‖s‖ - 1)]}
 exact DK gP (eventually_atTop.mpr ⟨1,jH⟩)
theorem bT {s:P} (hs:1/4<=s.re):
  ‖Complex.Gamma s‖<=exp (4*(‖s‖ ^ 2+1)):= by
 have gR:0<s.re:=by linarith
 have h1:‖Complex.Gamma s‖<=Gamma s.re:= by
  rw[DJ gR,xF gR]
  calc
   ‖∫ x in Ioi (0:O),(exp (-x):P)*(x:P) ^ (s - 1)‖ <=∫ x in Ioi (0:O),‖(exp (-x):P)*(x:P) ^ (s - 1)‖:=norm_integral_le_integral_norm _
   _=∫ x in Ioi (0:O),exp (-x)*x ^ (s.re - 1):= by
    refine xA wW fun x hx=>?_
    simp only[xz,xj,xs (xf _).le,w8 hx,sub_re,one_re]
 set k:ℕ:=⌈s.re⌉₊;have vR:s.re<=k:=AY s.re;have kq:(k:O)<=‖s‖+1:=by{have cN:(k:O)<s.re+1:=Nat.ceil_lt_add_one gR.le;linarith [CL s]};have e8:IntegrableOn (fun x:O=>exp (-x)*x ^ (s.re - 1)) (Ioi 0):=xl gR
 have di:∫ x in Ioi (0:O),exp (-x)*x ^ (s.re - 1)=
   (∫ x in Ioc (0:O) 1,exp (-x)*x ^ (s.re - 1))+
   (∫ x in Ioi (1:O),exp (-x)*x ^ (s.re - 1)):= by
  rw[<-CW En wW
   (e8.mono_set Set.Ioc_subset_Ioi_self) (e8.mono_set (Ioi_subset_Ioi (zero_le_one:(0:O)<=1))),
   Co (zero_le_one:(0:O)<=1)]
 have wd:∫ x in Ioc (0:O) 1,exp (-x)*x ^ (s.re - 1)<=4:= by
  have hdom:IntegrableOn (fun x:O=>x ^ (-(3:O)/4)) (Ioc 0 1):=by{rw[<-z3 zero_le_one];exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)}
  calc
   ∫ x in Ioc (0:O) 1,exp (-x)*x ^ (s.re - 1) <=∫ x in Ioc (0:O) 1,x ^ (-(3:O)/4):= by
    refine xO (e8.mono_set Set.Ioc_subset_Ioi_self) hdom w1
     fun x hx=>?_
    have he:exp (-x)<=1:=Cy.mpr (by linarith [hx.1]);have hr:x ^ (s.re - 1)<=x ^ (-(3:O)/4):=Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2 (by linarith);have dY:0<=x ^ (s.re - 1):=w7 hx.1.le _
    calc
     exp (-x)*x ^ (s.re - 1)<=1*x ^ (-(3:O)/4):=by gcongr
     _=x ^ (-(3:O)/4):=ya _
   _=∫ x in (0:O)..1,x ^ (-(3:O)/4):=(intervalIntegral.integral_of_le zero_le_one).symm
   _=4:=by{rw[integral_rpow (Or.inl (by norm_num))];norm_num}
 have uG:∫ x in Ioi (1:O),exp (-x)*x ^ (s.re - 1)<=(k.factorial:O):= by
  have lF:IntegrableOn (fun x:O=>exp (-x)*x ^ ((k+1:O) - 1)) (Ioi 0):=xl (by positivity)
  calc
   ∫ x in Ioi (1:O),exp (-x)*x ^ (s.re - 1) <=∫ x in Ioi (1:O),exp (-x)*x ^ ((k+1:O) - 1):= by
    refine xO (e8.mono_set (Ioi_subset_Ioi zero_le_one))
     (lF.mono_set (Ioi_subset_Ioi zero_le_one)) wW fun x hx=>?_
    have gc:(1:O)<=x:=Du hx
    exact mul_le_mul_of_nonneg_left
     (w2 gc (by linarith)) (xf _).le
   _<=∫ x in Ioi (0:O),exp (-x)*x ^ ((k+1:O) - 1):= by
    refine zz lF ?_ (xc (Ioi_subset_Ioi zero_le_one))
    filter_upwards [w5 wW] with x hx;exact w4 (xf _).le (w7 (Du hx) _)
   _=Gamma (k+1:O):=(xF (by positivity)).symm
   _=(k.factorial:O):=y3 k
 have j6:(k.factorial:O)<=exp ((‖s‖+1) ^ 2):= by
  have u4:k.factorial<=k ^ k:=Nat.factorial_le_pow k
  calc
   (k.factorial:O)<=(k:O) ^ k:=by exact_mod_cast u4
   _<=exp ((k:O)*(k:O)):= by
    by_cases q6:k=0;{simp[q6]}
    ·
     have k8:(0:O)<k:=by{positivity};have cZ:(k:O)<=exp k:=by linarith [yF (k:O)]
     calc
      (k:O) ^ k<=(exp k) ^ k:=yc k8.le cZ k
      _=exp ((k:O)*(k:O)):=by rw[<-AH]
   _<=exp ((‖s‖+1) ^ 2):=by{apply x9.mpr;nlinarith [xM s]}
 calc
  ‖Complex.Gamma s‖<=Gamma s.re:=h1
  _=(∫ x in Ioc (0:O) 1,exp (-x)*x ^ (s.re - 1))+
   (∫ x in Ioi (1:O),exp (-x)*x ^ (s.re - 1)):= by
   rw[xF gR,di]
  _<=4+exp ((‖s‖+1) ^ 2):=by linarith
  _<=5*exp ((‖s‖+1) ^ 2):=by{have:1<=exp ((‖s‖+1) ^ 2):=Dh (xV _);linarith}
  _<=exp 2*exp ((‖s‖+1) ^ 2):=by{gcongr;have:=Real.exp_one_gt_d9;rw[show (2:O)=1+1 by{norm_num},yi];nlinarith}
  _=exp (2+(‖s‖+1) ^ 2):=(yi _ _).symm
  _<=exp (4*(‖s‖ ^ 2+1)):=by{apply x9.mpr;nlinarith [xV (‖s‖ - 1)]}
def Z (s:P):P:=if s=1 then 1 else (s - 1)*riemannZeta s
def a3 (s:P):P:=∫ u in Ioi (1:O),(((⌊u⌋:O) - u:O):P)*(u:P) ^ (-s - 1)
lemma a5 {s:P} (hs:0<s.re):
  IntegrableOn (fun u:O=>(((⌊u⌋:O) - u:O):P)*(u:P) ^ (-s - 1)) (Ioi 1):= by
 have hdom:IntegrableOn (fun u:O=>u ^ (-s.re - 1)) (Ioi 1):=zJ (by linarith) yw
 refine hdom.mono' ?_ ?_
 ·
  refine (C3 ?_)
  refine Dy ?_ ?_
  ·
   exact wY.measurable.comp
    (((measurable_from_top.comp EC)).sub xk)
  {exact (wY.measurable.comp xk).pow_const _}
 ·
  filter_upwards [w5 wW] with u hu;have dr:(0:O)<u:=zi yw hu;rw[xz,xj,w9,w8 dr];have ng:|(⌊u⌋:O) - u|<=1:=by{rw[abs_le];constructor <;> linarith [D8 u,Cp u]};have c0:(-s - 1).re=-s.re - 1:=by{simp};rw[c0]
  calc
   |(⌊u⌋:O) - u| * u ^ (-s.re - 1)<=1*u ^ (-s.re - 1):=by gcongr
   _=u ^ (-s.re - 1):=ya _
lemma cq {s:P} (hs:0<s.re):‖a3 s‖<=1/s.re:= by
 unfold a3;have hdom:IntegrableOn (fun u:O=>u ^ (-s.re - 1)) (Ioi 1):=zJ (by linarith) yw
 calc
  ‖∫ u in Ioi (1:O),(((⌊u⌋:O) - u:O):P)*(u:P) ^ (-s - 1)‖ <=∫ u in Ioi (1:O),‖(((⌊u⌋:O) - u:O):P)*(u:P) ^ (-s - 1)‖:=norm_integral_le_integral_norm _
  _<=∫ u in Ioi (1:O),u ^ (-s.re - 1):= by
   refine xO (a5 hs).norm hdom wW fun u hu=>?_
   have dr:(0:O)<u:=zi yw hu;rw[xz,xj,w9,w8 dr];have ng:|(⌊u⌋:O) - u|<=1:=by{rw[abs_le];constructor <;> linarith [D8 u,Cp u]};have c0:(-s - 1).re=-s.re - 1:=by{simp};rw[c0]
   calc
    |(⌊u⌋:O) - u| * u ^ (-s.re - 1)<=1*u ^ (-s.re - 1):=by gcongr
    _=u ^ (-s.re - 1):=ya _
  _=1/s.re:=by{rw[DQ (by linarith) yw];simp[CF]}
lemma aW:DifferentiableOn P a3 {s:P | 0<s.re}:= by
 intro s0 dR;have c8:0<s0.re:=dR;set δ:O:=s0.re/2 with hδ_def;have hδ:0 < δ:=by{positivity};set r:O:=s0.re/4 with hr_def;have hr:0<r:=by positivity
 have hderiv:HasDerivAt a3
   (∫ u in Ioi (1:O),(((⌊u⌋:O) - u:O):P)*(-Complex.log (u:P)*(u:P) ^ (-s0 - 1))) s0:= by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜:=P) (E:=P)
   (μ:=volume.restrict (Ioi (1:O)))
   (bound:=fun u:O=>(2 / δ)*u ^ (-(δ / 2) - 1))
   (F:=fun s u=>(((⌊u⌋:O) - u:O):P)*(u:P) ^ (-s - 1))
   (F':=fun s u=>(((⌊u⌋:O) - u:O):P)*(-Complex.log (u:P)*(u:P) ^ (-s - 1)))
   (y5 s0 hr)
   ?_ ?_ ?_ ?_ ?_ ?_).2
  {filter_upwards [y5 s0 hr] with s hs;have qo:0<s.re:=by{have cN:‖s - s0‖<r:=by{simpa[zH] using Ai.mp hs};have h1:|s.re - s0.re|<=‖s - s0‖:=by{simpa using xB (s - s0)};linarith [(abs_le.mp (h1.trans cN.le)).1]};exact (a5 qo).aestronglyMeasurable};{exact a5 c8}
  ·
   refine C3 ?_
   refine Dy ?_ (Dy ?_ ?_)
   ·
    exact wY.measurable.comp
     ((measurable_from_top.comp EC).sub xk)
   {exact (Complex.measurable_log.comp (wY.measurable.comp xk)).neg};{exact (wY.measurable.comp xk).pow_const _}
  ·
   filter_upwards [w5 wW] with u hu;intro s hs;have dr:(0:O)<u:=zi yw hu;have ml:(1:O)<=u:=Du hu;have qo:δ<=s.re:=by{have cN:‖s - s0‖<r:=by{simpa[zH] using Ai.mp hs};have h1:|s.re - s0.re|<=‖s - s0‖:=by{simpa using xB (s - s0)};linarith [(abs_le.mp (h1.trans cN.le)).1]};rw[xz,xz,AL,xj,w9,w8 dr];have ng:|(⌊u⌋:O) - u|<=1:=by{rw[abs_le];constructor <;> linarith [D8 u,Cp u]};have gv:‖Complex.log (u:P)‖=log u:=by{rw[<-yk dr.le,xj,xs (Ah ml)]};have d3:log u<=(2 / δ)*u ^ (δ / 2):=by{have h1:=yu (xg dr (δ / 2));rw[Al dr] at h1;have:log u<=u ^ (δ / 2)/(δ / 2):=by{rw[Cf (by positivity)];linarith};simpa[ye,zF,Bb] using this};have c0:(-s - 1).re=-s.re - 1:=by{simp};rw[gv,c0]
   calc
    |(⌊u⌋:O) - u| * (log u*u ^ (-s.re - 1)) <=1*((2 / δ)*u ^ (δ / 2)*u ^ (-δ - 1)):= by
     refine mul_le_mul ng (mul_le_mul d3
      (w2 ml (by linarith))
      (w7 dr.le _) (by positivity))
      (w4 (Ah ml) (w7 dr.le _)) zero_le_one
    _=(2 / δ)*u ^ (-(δ / 2) - 1):=by{rw[ya,xW,<-xd dr];congr 2;ring}
  {exact (zJ (by linarith) yw).const_mul (2 / δ)}
  ·
   filter_upwards [w5 wW] with u hu;intro s _;have dr:(0:O)<u:=zi yw hu
   have ld:HasDerivAt (fun w:P=>(u:P) ^ (-w - 1))
     ((u:P) ^ (-s - 1)*Complex.log (u:P)*(-1)) s:= by
    have cP:(u:P)≠0:=xP.mpr dr.ne';have hd:=(yo s).neg.sub_const 1;simpa using hd.const_cpow (Or.inl cP)
   have h2:=ld.const_mul (((⌊u⌋:O) - u:O):P)
   rw[show (((⌊u⌋:O) - u:O):P)*((u:P) ^ (-s - 1)*Complex.log (u:P)*(-1))=(((⌊u⌋:O) - u:O):P)*(-Complex.log (u:P)*(u:P) ^ (-s - 1)) by ring] at h2
   exact h2
 exact hderiv.differentiableAt.differentiableWithinAt
theorem b5 {s:P} (hs:0<s.re):
  Z s=s*(1+(s - 1)*a3 s):= by
 have qZ:∀(z:P) (n:ℕ),1<=n->z≠0->z≠1->
   z*(z - 1)*(∫ u in (n:O)..(n+1),(((⌊u⌋:O) - u:O):P)*(u:P) ^ (-z - 1))=
   (z - 1)*((n+1:ℕ):P) ^ (-z)+(((n+1:ℕ):P) ^ (1 - z) - (n:P) ^ (1 - z)):= by
  intro z n hn eP fT
  have fD:∫ u in (n:O)..(n+1),(((⌊u⌋:O) - u:O):P)*(u:P) ^ (-z - 1)=
    ∫ u in (n:O)..(n+1),((n:P)*(u:P) ^ (-z - 1) - (u:P) ^ (-z)):= by
   refine intervalIntegral.integral_congr_ae ?_
   have r5:∀ᵐ u ∂volume,u≠(n:O)+1:=ae_iff.mpr (by simp);filter_upwards [r5] with u cK hu;rw[z6 (by linarith:(n:O)<=n+1)] at hu;have cN:u<(n:O)+1:=Bx hu.2 cK;have ng:⌊u⌋=(n:ℤ):=Int.floor_eq_iff.mpr ⟨by exact_mod_cast hu.1.le,by exact_mod_cast cN⟩;have dr:(0:O)<u:=xr (by positivity) hu.1;have cP:(u:P)≠0:=xP.mpr dr.ne';rw[ng,Int.cast_natCast,Complex.ofReal_sub,y9,DZ];congr 1
   have ib:(u:P)*(u:P) ^ (-z - 1)=(u:P) ^ (-z):= by
    calc
     (u:P)*(u:P) ^ (-z - 1)=(u:P) ^ (1:P)*(u:P) ^ (-z - 1):=by rw[AI]
     _=(u:P) ^ (1+(-z - 1)):=(zs _ _ cP).symm
     _=(u:P) ^ (-z):=by congr 1;ring
   exact ib
  have wc:∫ u in (n:O)..(n+1),(u:P) ^ (-z - 1)=
    (((n+1:ℕ):P) ^ (-z) - (n:P) ^ (-z))/(-z):= by
   have hd:∀u∈Set.uIcc (n:O) (n+1),
     HasDerivAt (fun x:O=>(x:P) ^ (-z)/(-z)) ((u:P) ^ (-z - 1)) u:= by
    intro u hu;rw[yG (by linarith:(n:O)<=n+1)] at hu;have dr:(0:O)<u:=x6 (by positivity) hu.1;have cP:(u:P)≠0:=xP.mpr dr.ne';have h1:HasDerivAt (fun w:P=>w ^ (-z)) (-z*(u:P) ^ (-z - 1)) (u:P):=by{simpa using (yo (u:P)).cpow_const (c:=-z) (Or.inl (by simp[dr]))};have h2:=(h1.comp_ofReal).div_const (-z);have tR:-z≠0:=Da.mpr eP
    rw[show -z*(u:P) ^ (-z - 1) / -z=(u:P) ^ (-z - 1) by
     exact Bf _ tR] at h2
    exact h2
   have cW:IntervalIntegrable (fun u:O=>(u:P) ^ (-z - 1)) volume (n:O) (n+1):= by
    refine xY ?_
    refine A0 (wY.continuousOn) fun u hu=>?_
    rw[yG (by linarith:(n:O)<=n+1)] at hu
    exact Or.inl (by simp;linarith [show (0:O)<n by positivity,hu.1])
   rw[intervalIntegral.integral_eq_sub_of_hasDerivAt hd cW];push_cast;ring
  have vG:∫ u in (n:O)..(n+1),(u:P) ^ (-z)=
    (((n+1:ℕ):P) ^ (1 - z) - (n:P) ^ (1 - z))/(1 - z):= by
   have hd:∀u∈Set.uIcc (n:O) (n+1),
     HasDerivAt (fun x:O=>(x:P) ^ (1 - z)/(1 - z)) ((u:P) ^ (-z)) u:= by
    intro u hu;rw[yG (by linarith:(n:O)<=n+1)] at hu;have dr:(0:O)<u:=x6 (by positivity) hu.1;have h1:HasDerivAt (fun w:P=>w ^ (1 - z)) ((1 - z)*(u:P) ^ ((1 - z) - 1)) (u:P):=by{simpa using (yo (u:P)).cpow_const (c:=1 - z) (Or.inl (by simp[dr]))};have h2:=(h1.comp_ofReal).div_const (1 - z);have qa:1 - z≠0:=Ce.mpr fT.symm
    simpa[qa,show (1 - z) - 1=-z by ring] using h2
   have cW:IntervalIntegrable (fun u:O=>(u:P) ^ (-z)) volume (n:O) (n+1):= by
    refine xY ?_
    refine A0 (wY.continuousOn) fun u hu=>?_
    rw[yG (by linarith:(n:O)<=n+1)] at hu
    exact Or.inl (by simp;linarith [show (0:O)<n by positivity,hu.1])
   rw[intervalIntegral.integral_eq_sub_of_hasDerivAt hd cW];push_cast;ring
  have ja:IntervalIntegrable (fun u:O=>(n:P)*(u:P) ^ (-z - 1)) volume (n:O) (n+1):= by
   refine (xY ?_).const_mul _
   refine A0 (wY.continuousOn) fun u hu=>?_
   rw[yG (by linarith:(n:O)<=n+1)] at hu
   exact Or.inl (by simp;linarith [show (0:O)<n by positivity,hu.1])
  have iI:IntervalIntegrable (fun u:O=>(u:P) ^ (-z)) volume (n:O) (n+1):= by
   refine xY ?_
   refine A0 (wY.continuousOn) fun u hu=>?_
   rw[yG (by linarith:(n:O)<=n+1)] at hu
   exact Or.inl (by simp;linarith [show (0:O)<n by positivity,hu.1])
  rw[fD,intervalIntegral.integral_sub ja iI,intervalIntegral.integral_const_mul,wc,vG];have qa:1 - z≠0:=Ce.mpr fT.symm;have tR:-z≠0:=Da.mpr eP;have sf:(n:P)≠0:=yY.mpr (by omega);have ph:((n+1:ℕ):P)≠0:=yY.mpr (by omega)
  have eR:(n:P)*(n:P) ^ (-z)=(n:P) ^ (1 - z):= by
   calc
    (n:P)*(n:P) ^ (-z)=(n:P) ^ (1:P)*(n:P) ^ (-z):=by rw[AI]
    _=(n:P) ^ (1+-z):=(zs _ _ sf).symm
    _=(n:P) ^ (1 - z):=by congr 1
  have ea:((n+1:ℕ):P)*((n+1:ℕ):P) ^ (-z)=((n+1:ℕ):P) ^ (1 - z):= by
   calc
    ((n+1:ℕ):P)*((n+1:ℕ):P) ^ (-z)=((n+1:ℕ):P) ^ (1:P)*((n+1:ℕ):P) ^ (-z):=by rw[AI]
    _=((n+1:ℕ):P) ^ (1+-z):=(zs _ _ ph).symm
    _=((n+1:ℕ):P) ^ (1 - z):=by congr 1
  have hp2':(n:P)*((n+1:ℕ):P) ^ (-z)=
    ((n+1:ℕ):P) ^ (1 - z) - ((n+1:ℕ):P) ^ (-z):= by
   have:((n+1:ℕ):P)=(n:P)+1:=by push_cast;rfl
   rw[<-ea,this];ring
  have q4:z*(z - 1)*((n:P)*((((n+1:ℕ):P) ^ (-z) - (n:P) ^ (-z))/(-z)))=
    (z - 1)*((n:P)*((n:P) ^ (-z) - ((n+1:ℕ):P) ^ (-z))):= by
   field_simp [eP];ring
  have qJ:z*(z - 1)*((((n+1:ℕ):P) ^ (1 - z) - (n:P) ^ (1 - z))/(1 - z))=
    -z*(((n+1:ℕ):P) ^ (1 - z) - (n:P) ^ (1 - z)):= by
   field_simp [qa];ring
  rw[BW,q4,qJ,BW,eR,hp2'];ring
 have qt:∀z:P,1<z.re->Z z=z*(1+(z - 1)*a3 z):= by
  intro z hz
  have eP:z≠0:=fun h=>by simp[h] at hz;linarith
  have fT:z≠1:=fun h=>by simp[h] at hz
  have oO:∀N:ℕ,1<=N->
    z*(1+(z - 1) * ∫ u in (1:O)..(N:O),(((⌊u⌋:O) - u:O):P)*(u:P) ^ (-z - 1))=
    (z - 1)*(∑n∈Icc 1 N,(n:P) ^ (-z))+(N:P) ^ (1 - z):= by
   intro N hN
   induction N,hN using C7 with
   | base=>simp
   | succ k hk ih=>
    have ib:∫ u in (1:O)..((k+1:ℕ):O),(((⌊u⌋:O) - u:O):P)*(u:P) ^ (-z - 1)=
      (∫ u in (1:O)..(k:O),(((⌊u⌋:O) - u:O):P)*(u:P) ^ (-z - 1))+
      (∫ u in (k:O)..((k+1:ℕ):O),(((⌊u⌋:O) - u:O):P)*(u:P) ^ (-z - 1)):= by
     refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm
     {rw[z3 (by exact_mod_cast hk)];exact (a5 (by linarith)).mono_set (fun x hx=>hx.1)}
     ·
      rw[z3 (by push_cast;linarith)]
      exact (a5 (by linarith)).mono_set
       (fun x hx=>xr (by exact_mod_cast hk) hx.1)
    have hu:=qZ z k hk eP fT;push_cast at hu ib ⊢;rw[ib]
    have lv:∑n∈Icc 1 (k+1),(n:P) ^ (-z)=
      (∑n∈Icc 1 k,(n:P) ^ (-z))+((k+1:ℕ):P) ^ (-z):= by
     rw[show Icc 1 (k+1)=insert (k+1) (Icc 1 k) by
      ext x;simp;omega,yQ (by simp)]
     ring
    rw[lv];push_cast at lv ih ⊢;linear_combination ih+hu
  have pO:Tendsto (fun N:ℕ=>
    ∫ u in (1:O)..(N:O),(((⌊u⌋:O) - u:O):P)*(u:P) ^ (-z - 1))
    atTop (𝓝 (a3 z)):=
   intervalIntegral_tendsto_integral_Ioi 1 (a5 (by linarith)) Dp
  have sV:Tendsto (fun N:ℕ=>
    z*(1+(z - 1) * ∫ u in (1:O)..(N:O),(((⌊u⌋:O) - u:O):P)*(u:P) ^ (-z - 1)))
    atTop (𝓝 (z*(1+(z - 1)*a3 z))):=
   yT.mul (yT.add (yT.mul pO))
  have l8:Tendsto (fun N:ℕ=>(N:P) ^ (1 - z)) atTop (𝓝 0):= by
   refine zT.mpr ?_
   have h1:Tendsto (fun N:ℕ=>(N:O) ^ (1 - z.re)) atTop (𝓝 0):=
    ((Ea (by linarith:0<z.re - 1)).comp Dp).congr
     (fun N=>by simp only[Function.comp_apply];congr 1;ring)
   refine h1.congr' ?_
   filter_upwards [AK 1] with N hN;rw[<-y9,w8 (by positivity)];simp
  have iY:HasSum (fun n:ℕ=>1/(n:P) ^ z) (riemannZeta z):=by{rw[zeta_eq_tsum_one_div_nat_cpow hz];exact (summable_one_div_nat_cpow.mpr hz).hasSum}
  have nU:Tendsto (fun N:ℕ=>∑n∈Icc 1 N,(n:P) ^ (-z))
    atTop (𝓝 (riemannZeta z)):= by
   have h:=iY.tendsto_sum_nat.comp (Eg 1)
   refine h.congr fun N=>?_
   simp only[Function.comp_apply]
   rw[show range (N+1)=insert 0 (Icc 1 N) by ext x;simp;omega,yQ (by simp)]
   rw[DM,Complex.zero_cpow eP,div_zero,zero_add]
   refine xv rfl fun n _=>by rw[y8,Cv]
  have jK:Tendsto (fun N:ℕ=>
    (z - 1)*(∑n∈Icc 1 N,(n:P) ^ (-z))+(N:P) ^ (1 - z))
    atTop (𝓝 ((z - 1)*riemannZeta z)):= by
   simpa using (yT.mul nU).add l8
  have cK:=z4 sV (jK.congr' (by
   filter_upwards [AK 1] with N hN
   exact (oO N hN).symm))
  simp only[Z,if_neg fT];exact cK.symm
 have rD:AnalyticOnNhd P Z {s:P | 0<s.re}:= by
  have hdiff:DifferentiableOn P Z {s:P | 0<s.re}:= by
   intro w hw;by_cases mn:w=1
   ·
    subst mn;have fS:IsOpen ({s:P | 0<s.re} \ {1}):=(AW wX yE).sdiff isClosed_singleton
    have iR:ContinuousOn (fun z:P=>z*(1+(z - 1)*a3 z)) {s:P | 0<s.re}:=
     x4.continuousOn.mul (x2.add
      ((x4.sub wX).continuousOn.mul aW.continuousOn))
    have jd:∀z:P,0<z.re->z≠1->Z z=z*(1+(z - 1)*a3 z):= by
     have h1:AnalyticOnNhd P Z ({s:P | 0<s.re} \ {1}):=
      ((za.sub_const 1).differentiableOn.mul
       (differentiableOn_riemannZeta.mono (fun _ hz=>hz.2))).congr
       (fun z hz=>by simp[Z,Set.mem_singleton_iff.not.mp hz.2])
      |>.analyticOnNhd fS
     have h2:AnalyticOnNhd P (fun z:P=>z*(1+(z - 1)*a3 z))
       ({s:P | 0<s.re} \ {1}):=
      (za.differentiableOn.mul ((Ay (1:P)).differentiableOn.add
       ((za.sub_const 1).differentiableOn.mul
        (aW.mono (fun _ hz=>hz.1))))).analyticOnNhd fS
     have qO:IsPreconnected ({s:P | 0<s.re} \ {1}):= by
      have vv:IsPathConnected ({s:P | 0<s.re} \ {1}):= by
       refine ⟨(2:P),by simp,fun z hz=>?_⟩
       by_cases hcol:∃t∈Set.Icc (0:O) 1,(1 - t)*(2:P)+t*z=1
       ·
        have m2:JoinedIn ({s:P | 0<s.re} \ {1}) (2:P) (2+I):=
         ⟨⟨⟨fun t=>2+((t:O):P)*I,by fun_prop⟩,by simp,by simp⟩,fun t=>
          ⟨by simp,fun h=>by have:=xG Complex.re h;simp at this⟩⟩
        have vd:JoinedIn ({s:P | 0<s.re} \ {1}) (2+I) z:= by
         have eF:z.im=0:=by{obtain ⟨t,_,ht⟩:=hcol;have:=xG Complex.im ht;simp at this;by_cases cI:t=0;{simp[cI] at ht};{exact this.resolve_left cI}}
         refine ⟨⟨⟨fun t=>((1 - (t:O)):P)*(2+I)+((t:O):P)*z,by fun_prop⟩,by simp,by simp⟩,fun t=>?_⟩
         refine ⟨?_,fun h=>?_⟩
         ·
          change 0<(((1 - (t:O)):P)*(2+I)+((t:O):P)*z).re
          rw[show (((1 - (t:O)):P)*(2+I)+((t:O):P)*z).re=(1 - (t:O))*2+(t:O)*z.re by simp]
          by_cases cI:(t:O)=0;{simp[cI]};{have mL:0<z.re:=hz.1;nlinarith [Bx t.2.1 (Ne.symm cI),t.2.2,mL]}
         {have cK:=xG Complex.im h;simp[eF] at cK;have cV:(t:O)=1:=by{linarith};have m0:((1 - (t:O)):P)*(2+I)+((t:O):P)*z=1:=h;rw[cV] at m0;simp at m0;exact hz.2 m0}
        exact m2.trans vd
       ·
        refine ⟨⟨⟨fun t=>((1 - (t:O)):P)*2+((t:O):P)*z,by fun_prop⟩,by simp,by simp⟩,fun t=>?_⟩
        refine ⟨?_,fun h=>hcol ⟨t,t.2,h⟩⟩
        change 0<(((1 - (t:O)):P)*2+((t:O):P)*z).re
        rw[show (((1 - (t:O)):P)*2+((t:O):P)*z).re=(1 - (t:O))*2+(t:O)*z.re by simp]
        by_cases cI:(t:O)=0;{simp[cI]};{have mL:0<z.re:=hz.1;nlinarith [Bx t.2.1 (Ne.symm cI),t.2.2,mL]}
      exact vv.isConnected.isPreconnected
     have gd:Z=ᶠ[𝓝 (2:P)] (fun z:P=>z*(1+(z - 1)*a3 z)):= by
      filter_upwards [(AW wX yE).mem_nhds
       (by norm_num:(1:O)<(2:P).re)] with z hz
      exact qt z hz
     intro z pI fT;exact h1.eqOn_of_preconnected_of_eventuallyEq h2 qO (by simp) gd ⟨pI,fT⟩
    have fm:Z=ᶠ[𝓝 (1:P)] (fun z:P=>z*(1+(z - 1)*a3 z)):= by
     filter_upwards [(AW wX yE).mem_nhds
      (by norm_num:(0:O)<(1:P).re)] with z hz
     by_cases fT:z=1;{simp[Z,fT]};{exact jd z hz fT}
    have hda:DifferentiableAt P (fun z:P=>z*(1+(z - 1)*a3 z)) 1:=
     yn.mul ((Ed 1).add
      ((yn.sub_const 1).mul
       (aW.differentiableAt
        ((AW wX yE).mem_nhds (by norm_num)))))
    exact (hda.congr_of_eventuallyEq fm).differentiableWithinAt
   {have hda:DifferentiableAt P (fun z:P=>(z - 1)*riemannZeta z) w:=(yn.sub_const 1).mul (Bk mn);have fm:Z=ᶠ[𝓝 w] (fun z:P=>(z - 1)*riemannZeta z):=by{filter_upwards [A5.mem_nhds mn] with z hz;have cP:z≠1:=hz;simp[Z,cP]};exact (hda.congr_of_eventuallyEq fm).differentiableWithinAt}
  exact hdiff.analyticOnNhd (AW wX yE)
 have oJ:AnalyticOnNhd P (fun z:P=>z*(1+(z - 1)*a3 z)) {s:P | 0<s.re}:=
  (za.differentiableOn.mul ((Ay (1:P)).differentiableOn.add
   ((za.sub_const 1).differentiableOn.mul aW))).analyticOnNhd
   (AW wX yE)
 have gd:Z=ᶠ[𝓝 (2:P)] (fun z:P=>z*(1+(z - 1)*a3 z)):= by
  filter_upwards [(AW wX yE).mem_nhds
   (by norm_num:(1:O)<(2:P).re)] with z hz
  exact qt z hz
 exact rD.eqOn_of_preconnected_of_eventuallyEq oJ
  (convex_halfSpace_re_gt 0).isPreconnected (by norm_num) gd hs
theorem a7:Differentiable P Z:= by
 intro s;by_cases hs:s=1
 ·
  subst hs
  have fm:Z=ᶠ[𝓝 (1:P)] (fun z:P=>z*(1+(z - 1)*a3 z)):= by
   filter_upwards [(AW wX yE).mem_nhds
    (by norm_num:(0:O)<(1:P).re)] with z hz
   exact b5 hz
  have hda:DifferentiableAt P (fun z:P=>z*(1+(z - 1)*a3 z)) 1:=
   yn.mul ((Ed 1).add
    ((yn.sub_const 1).mul
     (aW.differentiableAt
      ((AW wX yE).mem_nhds (by norm_num)))))
  exact hda.congr_of_eventuallyEq fm
 {have hda:DifferentiableAt P (fun z:P=>(z - 1)*riemannZeta z) s:=(yn.sub_const 1).mul (Bk hs);have fm:Z=ᶠ[𝓝 s] (fun z:P=>(z - 1)*riemannZeta z):=by{filter_upwards [A5.mem_nhds hs] with z hz;have cP:z≠1:=hz;simp[Z,cP]};exact hda.congr_of_eventuallyEq fm}
theorem bu {s:P} (hs:1/4<=s.re):
  ‖Z s‖<=10*(1+‖s‖) ^ 2:= by
 rw[b5 (by linarith)]
 have hI:‖a3 s‖<=4:=(cq (by linarith)).trans (by
  rw[AX (by linarith)];linarith)
 calc
  ‖s*(1+(s - 1)*a3 s)‖ =‖s‖*‖1+(s - 1)*a3 s‖:=xz _ _
  _<=‖s‖*(1+‖s - 1‖*‖a3 s‖):= by
   gcongr
   calc
    ‖1+(s - 1)*a3 s‖<=‖(1:P)‖+‖(s - 1)*a3 s‖:=y4 _ _
    _=1+‖s - 1‖*‖a3 s‖:=by simp
  _<=(1+‖s‖)*(1+(1+‖s‖)*4):= by
   gcongr
   {linarith}
   ·
    calc ‖s - 1‖<=‖s‖+‖(1:P)‖:=zY _ _
     _=1+‖s‖:=by simp;ring
  _<=10*(1+‖s‖) ^ 2:=by nlinarith [xM s]
theorem cu:∃C:O,∀s:P,‖Z s‖<=C*exp (‖s‖ ^ 3):= by
 have i2:∃M:O,0<=M/\∀s:P,‖s‖<=1->‖Z s‖<=M:= by
  have hc:IsCompact (Metric.closedBall (0:P) 1):=Ew 0 1;obtain ⟨M,hM⟩:=hc.exists_bound_of_continuousOn a7.continuous.continuousOn
  exact ⟨max M 0,xK _ _,fun s hs=>
   (hM s (by simpa using hs)).trans (x5 _ _)⟩
 obtain ⟨M,q8,hM⟩:=i2
 refine ⟨max M (exp 20000),fun s=>?_⟩
 by_cases h1:‖s‖<=1
 ·
  calc ‖Z s‖<=M:=hM s h1
   _<=max M (exp 20000)*1:=by simp
   _<=max M (exp 20000)*exp (‖s‖ ^ 3):=by{gcongr;exact Dh (by positivity)}
 ·
  push Not at h1;by_cases c0:1/4<=s.re
  ·
   calc ‖Z s‖<=10*(1+‖s‖) ^ 2:=bu c0
    _<=exp 20000*exp (‖s‖ ^ 3):= by
     rw[<-yi]
     have rq:10*(1+‖s‖) ^ 2<=exp (10+2*‖s‖):= by
      have vM:(10:O)<=exp 10:=by{linarith [yF (10:O)]};have dj:1+‖s‖<=exp ‖s‖:=by linarith [yF ‖s‖]
      calc
       10*(1+‖s‖) ^ 2<=exp 10*(exp ‖s‖) ^ 2:=by gcongr
       _=exp (10+2*‖s‖):=by{rw[<-AH,<-yi];ring_nf}
     exact rq.trans (x9.mpr (by nlinarith [xV (‖s‖ - 1)]))
    _<=max M (exp 20000)*exp (‖s‖ ^ 3):=by gcongr;exact xK _ _
  ·
   push Not at c0;have dR:s≠0:=by{intro h;simp[h] at h1;linarith};have dj:s≠1:=by{intro h;simp[h] at c0;norm_num at c0};have tN:1 - s≠0:=Ce.mpr dj.symm
   have vf:Z s=-((s - 1)/s)*(Complex.Gammaℝ (1 - s)*(Complex.Gammaℝ s)⁻¹)*Z (1 - s):= by
    simp only[Z,if_neg dj,if_neg (show 1 - s≠1 by simpa using dR)]
    have fT:=zS dR;have vA:=zS tN;have dv:=Dk s;rw[fT,vA,<-dv];have sJ:Complex.Gammaℝ (1 - s)≠0:=Complex.Gammaℝ_ne_zero_of_re_pos (by simp;linarith);field_simp;ring
   rw[vf,xz,xz,AL,xz]
   have uV:‖(s - 1)/s‖<=2:= by
    rw[yj,AX (by linarith:0<‖s‖)]
    calc
     ‖s - 1‖<=‖s‖+1:=by simpa using zY s 1
     _<=2*‖s‖:=by linarith
   have vE:‖Complex.Gammaℝ (1 - s)‖<=exp (10*(‖s‖ ^ 2+1)):= by
    rw[Complex.Gammaℝ_def,xz]
    have rd:‖(pi:P) ^ (-(1 - s)/2)‖<=exp (‖s‖+1):= by
     rw[w8 wZ];have hre':(-(1 - s)/2).re=(s.re - 1)/2:=by{simp};rw[hre']
     calc
      pi ^ ((s.re - 1)/2)<=1:=CD (by linarith [Real.two_le_pi]) (by linarith)
      _<=exp (‖s‖+1):=Dh (by positivity)
    have hG:=bT (s:=(1 - s)/2) (by simp;linarith)
    have tC:‖(1 - s)/2‖<=‖s‖:= by
     rw[yj,Complex.norm_ofNat,AX (by norm_num)]
     calc
      ‖1 - s‖<=1+‖s‖:=by simpa using zY (1:P) s
      _<=‖s‖*2:=by linarith
    calc
     ‖(pi:P) ^ (-(1 - s)/2)‖*‖Complex.Gamma ((1 - s)/2)‖ <=exp (‖s‖+1)*exp (4*(‖(1 - s)/2‖ ^ 2+1)):=by gcongr
     _<=exp (‖s‖+1)*exp (4*(‖s‖ ^ 2+1)):=by gcongr
     _=exp (‖s‖+1+4*(‖s‖ ^ 2+1)):=(yi _ _).symm
     _<=exp (10*(‖s‖ ^ 2+1)):=by{apply x9.mpr;nlinarith [xV (‖s‖ - 1)]}
   have wE:‖(Complex.Gammaℝ s)⁻¹‖<=exp (15*(‖s‖ ^ 2+1)):= by
    rw[Complex.Gammaℝ_def,Dm,xz]
    have rd:‖((pi:P) ^ (-s/2))⁻¹‖<=exp ‖s‖:= by
     rw[<-y8,w8 wZ];have hre':(-(-s/2)).re=s.re/2:=by{simp;ring};rw[hre'];have cZ:s.re/2<=‖s‖/2:=by linarith [CL s]
     calc
      pi ^ (s.re/2)<=pi ^ (‖s‖/2):=w2 (by linarith [Real.two_le_pi]) cZ
      _<=(exp 2) ^ (‖s‖/2):= by
       apply x3 wZ.le
       ·
        have wL:=Real.exp_one_gt_d9;have wq:=Dg
        rw[show (2:O)=1+1 by norm_num,yi];nlinarith
       {positivity}
      _=exp ‖s‖:=by rw[<-Real.exp_mul];ring_nf
    have hG:=bL (s/2);have tC:‖s/2‖<=‖s‖:=by{rw[yj,Complex.norm_ofNat];linarith}
    calc
     ‖((pi:P) ^ (-s/2))⁻¹‖*‖(Complex.Gamma (s/2))⁻¹‖ <=exp ‖s‖*exp (12*(‖s/2‖ ^ 2+1)):=by gcongr
     _<=exp ‖s‖*exp (12*(‖s‖ ^ 2+1)):=by gcongr
     _=exp (‖s‖+12*(‖s‖ ^ 2+1)):=(yi _ _).symm
     _<=exp (15*(‖s‖ ^ 2+1)):=by{apply x9.mpr;nlinarith [xV (‖s‖ - 1)]}
   have wy:‖Z (1 - s)‖<=exp (10+4*‖s‖):= by
    have h:=bu (s:=1 - s) (by simp;linarith);have tC:1+‖1 - s‖<=2+‖s‖:=by{have:=zY (1:P) s;simp at this;linarith};have vM:(10:O)<=exp 10:=by{linarith [yF (10:O)]};have wI:2+‖s‖<=exp (2*‖s‖):=by{have:=yF (2*‖s‖);linarith}
    calc
     ‖Z (1 - s)‖<=10*(1+‖1 - s‖) ^ 2:=h
     _<=10*(2+‖s‖) ^ 2:=by gcongr
     _<=exp 10*(exp (2*‖s‖)) ^ 2:=by gcongr
     _=exp (10+4*‖s‖):=by{rw[<-AH,<-yi];ring_nf}
   calc
    ‖(s - 1)/s‖*(‖Complex.Gammaℝ (1 - s)‖*‖(Complex.Gammaℝ s)⁻¹‖)*‖Z (1 - s)‖ <=2*(exp (10*(‖s‖ ^ 2+1))*exp (15*(‖s‖ ^ 2+1))) *exp (10+4*‖s‖):=by gcongr
    _<=exp 2*(exp (10*(‖s‖ ^ 2+1))*exp (15*(‖s‖ ^ 2+1))) *
      exp (10+4*‖s‖):= by
     gcongr;linarith [yF (2:O)]
    _=exp (37+4*‖s‖+25*‖s‖ ^ 2):=by{simp only[<-yi];ring_nf}
    _<=exp (20000+‖s‖ ^ 3):=by{apply x9.mpr;by_cases hx:‖s‖<=26;{nlinarith [xM s]};{push Not at hx;nlinarith [xV (‖s‖ - 26)]}}
    _<=max M (exp 20000)*exp (‖s‖ ^ 3):=by{rw[yi];gcongr;exact xK _ _}
lemma bP {f:ℕ->P} (hf:Summable f) (d5:∀n,¬ IsPrimePow n->f n=0):
  ∑' n:ℕ,f n=∑' p:Nat.Primes,∑' k:ℕ,f ((p:ℕ) ^ (k+1)):= by
 have eD:∀n:ℕ,IsPrimePow n->∃! pk:Nat.Primes × ℕ,((pk.1:ℕ) ^ (pk.2+1))=n:= by
  intro n hn;obtain ⟨p,k,hp,hk,rfl⟩:=(zP n).mp hn
  refine ⟨⟨⟨p,hp⟩,k - 1⟩,by simp[zt hk],?_⟩
  rintro ⟨⟨q,hq⟩,j⟩ cK
  have j2:q=p:= by
   have:q∣p ^ k:=by rw[<-cK];exact D3 q (by omega)
   exact (yI hq hp).mp (hq.dvd_of_dvd_pow this)
  subst j2;have s3:j+1=k:=z8 hp.two_le cK;ext
  {rfl};{dsimp;omega}
 let e:Nat.Primes × ℕ->ℕ:=fun pk=>(pk.1:ℕ) ^ (pk.2+1)
 have lr:Function.Injective e:= by
  rintro ⟨⟨p,hp⟩,j⟩ ⟨⟨q,hq⟩,k⟩ cK
  have j2:p=q:= by
   have:p∣q ^ (k+1):=by dsimp[e] at cK;rw[<-cK];exact D3 p (by omega)
   exact (yI hp hq).mp (hp.dvd_of_dvd_pow this)
  subst j2;have s3:j+1=k+1:=z8 hp.two_le cK;exact Prod.ext rfl (by omega)
 have kh:Summable (fun pk:Nat.Primes × ℕ=>f (e pk)):=hf.comp_injective lr
 have h1:∑' n:ℕ,f n=∑' pk:Nat.Primes × ℕ,f (e pk):= by
  refine Aq (fun x=>e x.1) ?_ ?_ ?_
  {intro a b h;exact Subtype.ext (lr h)};{intro n hn;have cP:f n≠0:=by{simpa[ze] using hn};have rm:IsPrimePow n:=by{by_contra h;exact cP (d5 n h)};obtain ⟨pk,mh,_⟩:=eD n rm;exact ⟨⟨pk,by simp only[ze,e];rwa [mh]⟩,mh⟩};{intro a;rfl}
 rw[h1,kh.tsum_prod]
lemma bt {s:P} (hs:0<s.re):
  completedRiemannZeta (starRingEnd P s)=starRingEnd P (completedRiemannZeta s):= by
 have dR:s≠0:=fun h=>by simp[h] at hs
 have sH:starRingEnd P s≠0:=by{simpa using dR};have hG:Complex.Gammaℝ s≠0:=Complex.Gammaℝ_ne_zero_of_re_pos hs;have v0:Complex.Gammaℝ (starRingEnd P s)≠0:=Complex.Gammaℝ_ne_zero_of_re_pos (by simpa using hs);have h1:completedRiemannZeta s=Complex.Gammaℝ s*riemannZeta s:=by rw[zS dR,B5 _ hG]
 have h2:completedRiemannZeta (starRingEnd P s)=
   Complex.Gammaℝ (starRingEnd P s)*riemannZeta (starRingEnd P s):= by
  rw[zS sH,B5 _ v0]
 have mv:Complex.Gammaℝ (starRingEnd P s)=starRingEnd P (Complex.Gammaℝ s):= by
  simp only[Complex.Gammaℝ_def,D0];congr 1
  ·
   have gJ:(pi:P).arg≠pi:=by{rw[Ak wZ.le];exact wZ.ne};have hc:=CY (pi:P) (-s/2) gJ;rw[Bm] at hc
   rw[show (-(starRingEnd P s)/2)=starRingEnd P (-s/2) by simp[DP]]
   exact hc
  {rw[<-Complex.Gamma_conj];congr 1;simp[DP]}
 rw[h1,h2,D0,mv,riemannZeta_conj]
lemma co {s:P} (hs:1<s.re):
  let b:ℕ->P:=fun n=>if IsPrimePow n then (((vonMangoldt n/log n:O):P)) else 0
  LSeriesSummable b s/\riemannZeta s=Complex.exp (LSeries b s):= by
 intro b
 have m1:∀n:ℕ,‖b n‖<=1:= by
  intro n;simp only[b];split_ifs with hn
  ·
   rw[xj,xs (by
    have h1:0<=vonMangoldt n:=AJ;have h2:0<log n:=yS (by exact_mod_cast hn.one_lt)
    exact zC h1 h2.le)]
   obtain ⟨p,k,hp,hk,rfl⟩:=(zP n).mp hn;rw[zq hk.ne',xH,AC,yV hp];have fM:0<log p:=yS (by exact_mod_cast hp.one_lt);have d7:(1:O)<=k:=by{exact_mod_cast hk};rw[A8 (by positivity)];nlinarith
  {simp}
 have e5:LSeriesSummable b s:= by
  have h1:LSeriesSummable (1:ℕ->P) s:=LSeriesSummable_one_iff.mpr hs
  refine Summable.of_norm_bounded (g:=fun n=>‖term (1:ℕ->P) s n‖) h1.norm fun n=>?_
  simp only[term];split_ifs with hn
  {simp};{simp only[yj,Pi.one_apply,As];gcongr;exact m1 n}
 refine ⟨e5,?_⟩
 rw[<-riemannZeta_eulerProduct_exp_log hs];congr 1;unfold LSeries
 rw[bP e5 (fun n hn=>by simp[term,b,hn])]
 refine xD fun p=>?_
 have hp:(p:ℕ).Prime:=p.2;set z:P:=((p:ℕ):P) ^ (-s)
 have m4:‖z‖<1:= by
  have fE:(0:O)<(p:ℕ):=by exact_mod_cast hp.pos
  rw[show z=(((p:ℕ):O):P) ^ (-s) by simp[z],w8 fE]
  have:(-s).re=-s.re:=by simp
  rw[this,xu fE.le];exact A7 (Real.one_lt_rpow (by exact_mod_cast hp.one_lt) (by linarith))
 have mz:HasSum (fun k:ℕ=>z ^ (k+1)/(k+1:P)) (-Complex.log (1 - z)):=by simpa using (hasSum_nat_add_iff' 1).mpr (CH m4)
 have fD:∀k:ℕ,term b s ((p:ℕ) ^ (k+1))=z ^ (k+1)/(k+1:P):= by
  intro k;have eD:IsPrimePow ((p:ℕ) ^ (k+1)):=hp.isPrimePow.pow (BO k);have fc:(p:ℕ) ^ (k+1)≠0:=yZ _ hp.ne_zero;simp only[term,if_neg fc,b,if_pos eD];rw[zq (BO k),yV hp,xH,AC];have fM:log ((p:ℕ):O)≠0:=(yS (by exact_mod_cast hp.one_lt)).ne';have st:(((log (p:ℕ)/((k+1:ℕ)*log (p:ℕ)):O):P))=((k+1:P))⁻¹:=by{have:log ((p:ℕ):O)/(((k+1:ℕ):O)*log ((p:ℕ):O))=(((k+1:ℕ):O))⁻¹:=by{field_simp [fM]};rw[this];push_cast;rfl};rw[st]
  have rj:z ^ (k+1)=((((p:ℕ) ^ (k+1):ℕ):P) ^ s)⁻¹:= by
   have fE:(0:O)<(p:ℕ):=by{exact_mod_cast hp.pos};have iD:(0:O)<((p:ℕ) ^ (k+1):ℕ):=by exact_mod_cast Ao hp.pos (k+1)
   rw[show z=((p:ℕ):P) ^ (-s) from rfl,<-y8,
    xT (yY.mpr hp.ne_zero),
    xT (yY.mpr fc),
    <-Complex.exp_nat_mul]
   have sa:Complex.log ((p:ℕ):P)=((log ((p:ℕ):O):O):P):=by{rw[<-y9,yk fE.le]};have se:Complex.log ((((p:ℕ) ^ (k+1):ℕ):P))=(((k+1:ℕ):O)*log ((p:ℕ):O):O):=by{rw[<-y9,<-yk iD.le,xH,AC]};rw[sa,se];congr 1;push_cast;ring
  rw[rj];ring
 exact (mz.congr_fun fD).tsum_eq.symm
theorem bY:
  let a:ℕ->P:=fun n=>if n=0 then 0 else 1
  a 1=1/\
  (∀s:P,1<s.re->LSeriesSummable a s/\riemannZeta s=LSeries a s)/\
  (∃(m:ℕ) (G:P->P),Differentiable P G/\(∀s,s≠1->G s=(s - 1) ^ m*riemannZeta s)/\
   ∃A C:O,∀s,‖G s‖<=C*exp (‖s‖ ^ A))/\
  (∃(k:ℕ) (Q:O) (lam:Fin k->O) (mu:Fin k->P) (ω:P),
   0<Q/\(∀i,0<lam i)/\(∀i,0<=(mu i).re)/\‖ω‖=1/\
   let Φ:P->P:=fun s=>(Q:P) ^ s*(∏i,Complex.Gamma (lam i*s+mu i))*riemannZeta s
   ∀s:P,0<s.re->s.re<1->Φ s=ω * starRingEnd P (Φ (1 - starRingEnd P s)))/\
  (∀ε:O,0 < ε->∃C:O,∀n:ℕ,1<=n->‖a n‖<=C*(n:O) ^ ε)/\
  (∃(b:ℕ->P) (θ:O),θ < 1/2/\(∀n,¬ IsPrimePow n->b n=0)/\
   (∃C:O,∀n:ℕ,1<=n->‖b n‖<=C*(n:O) ^ θ)/\
   ∀s:P,1<s.re->LSeriesSummable b s/\riemannZeta s=Complex.exp (LSeries b s)):= by
 intro a
 refine ⟨by simp[a],?_,?_,?_,?_,?_⟩
 ·
  intro s hs
  have dQ:LSeriesSummable a s:= by
   refine (LSeriesSummable_one_iff.mpr hs).congr fun n=>?_
   unfold term;split_ifs <;> simp[a, *]
  refine ⟨dQ,?_⟩
  rw[<-DE hs]
  refine xD fun n=>?_
  unfold term;split_ifs <;> simp[a, *]
 ·
  obtain ⟨C,hC⟩:=cu
  refine ⟨1,Z,a7,fun s hs=>by simp[Z,hs],3,C,fun s=>?_⟩
  have h3:‖s‖ ^ (3:O)=‖s‖ ^ (3:ℕ):=by{rw[show (3:O)=((3:ℕ):O) by{norm_num},w6]};rw[h3];exact hC s
 ·
  refine ⟨1,pi ^ (-(1:O)/2),fun _=>1/2,fun _=>0,1,xg wZ _,fun _=>by norm_num,fun _=>by simp,As,?_⟩
  intro Φ s dR dj
  have hΦ_eq:∀z:P,0<z.re->Φ z=completedRiemannZeta z:= by
   intro z hz
   have eP:z≠0:=fun h=>by simp[h] at hz
   have hG:Complex.Gammaℝ z≠0:=Complex.Gammaℝ_ne_zero_of_re_pos hz;simp only[Φ,Finset.univ_unique,Fin.default_eq_zero,Fin.isValue,Ca,add_zero];rw[zS eP];have c9:(((pi ^ (-(1:O)/2):O):P) ^ z)=(pi:P) ^ (-z/2):=by{rw[xT (by exact_mod_cast (xg wZ _).ne'),xT (by exact_mod_cast wZ.ne')];congr 1;rw[<-yk (xg wZ _).le,Al wZ,zu,yk wZ.le];push_cast;ring};have sJ:((pi:P) ^ (-z/2)*Complex.Gamma (z/2))=Complex.Gammaℝ z:=by rw[Complex.Gammaℝ_def]
   rw[c9,show ((1/2:O):P)*z=z/2 by push_cast;ring,sJ,B5 _ hG]
  have gH:0<(1 - starRingEnd P s).re:=by{simp;linarith}
  rw[ya,hΦ_eq s dR,hΦ_eq (1 - starRingEnd P s) gH,
   Dk (starRingEnd P s),
   bt dR,Complex.conj_conj]
 ·
  intro ε hε
  refine ⟨1,fun n hn=>?_⟩
  simp only[a,if_neg (by omega:n≠0),As,ya];exact AG (by exact_mod_cast hn) hε.le
 ·
  refine ⟨fun n=>if IsPrimePow n then (((vonMangoldt n/log n:O):P)) else 0,0,by norm_num,fun n hn=>by simp[hn],⟨1,fun n hn=>?_⟩,fun s hs=>co hs⟩
  rw[Aw,yK];dsimp only;split_ifs with eD
  ·
   rw[xj,xs (zC AJ
    (yS (by exact_mod_cast eD.one_lt)).le)]
   obtain ⟨p,k,hp,hk,rfl⟩:=(zP n).mp eD;rw[zq hk.ne',xH,AC,yV hp];have fM:0<log p:=yS (by exact_mod_cast hp.one_lt);have d7:(1:O)<=k:=by{exact_mod_cast hk};rw[A8 (by positivity)];nlinarith
  {simp}
lemma bz {x0 x1 y0 y1:O} {c:P}
  (c4:x0<c.re) (gc:c.re<x1) (jC:y0<c.im) (hy1:c.im<y1):
  (∫ x in x0..x1,((x:P)+(y0:P)*I - c)⁻¹) -
   (∫ x in x0..x1,((x:P)+(y1:P)*I - c)⁻¹)+
   I*(∫ y in y0..y1,((x1:P)+(y:P)*I - c)⁻¹) -
   I*(∫ y in y0..y1,((x0:P)+(y:P)*I - c)⁻¹)=
  2*pi*I:= by
 set a:O:=x1 - c.re;set b:O:=c.re - x0;set d:O:=y1 - c.im;set e:O:=c.im - y0;have ha:0<a:=Dl.mpr gc;have hb:0<b:=Dl.mpr c4;have hd:0<d:=Dl.mpr hy1;have he:0<e:=Dl.mpr jC
 have hh:∀v:O,v≠0->
   ∫ u in (-b)..a,((u:P)+(v:P)*I)⁻¹=
    ((log (a ^ 2+v ^ 2) - log (b ^ 2+v ^ 2))/2:O) -
     I*((Real.arctan (a/v)+Real.arctan (b/v):O):P):= by
  intro v hv
  have hd_fn:∀u∈Set.uIcc (-b) a,
    HasDerivAt (fun t:O=>((log (t ^ 2+v ^ 2)/2:O):P) -
     I*(Real.arctan (t/v):P)) (((u:P)+(v:P)*I)⁻¹) u:= by
   intro u _;have c8:0<u ^ 2+v ^ 2:=by positivity
   have hd1:HasDerivAt (fun t:O=>log (t ^ 2+v ^ 2)/2) (u/(u ^ 2+v ^ 2)) u:= by
    have h:=(((A4 2 u).add_const (v ^ 2)).log c8.ne').div_const 2
    refine h.congr_deriv ?_;field_simp [c8.ne'];ring
   have hd2:HasDerivAt (fun t:O=>Real.arctan (t/v)) (v/(u ^ 2+v ^ 2)) u:= by
    have h:=((yo u).div_const v).arctan
    refine h.congr_deriv ?_;dsimp only[id];field_simp [hv,c8.ne'];ring
   have eH:=hd1.ofReal_comp.sub (hd2.ofReal_comp.const_mul I)
   refine eH.congr_deriv ?_
   have cP:(u:P)+(v:P)*I≠0:=by{intro h;have:=xG Complex.im h;simp at this;exact hv this};have dg:((u:P)+(v:P)*I)*((u:P) - (v:P)*I)=((u ^ 2+v ^ 2:O):P):=by{push_cast;ring_nf;simp[D9]};have gI:((u ^ 2+v ^ 2:O):P)≠0:=by{exact_mod_cast c8.ne'};have ek:((u:P)+(v:P)*I)⁻¹=((u:P) - (v:P)*I)/((u ^ 2+v ^ 2:O):P):=by{rw[eq_div_iff gI,Ec cP];exact dg.symm};rw[ek];push_cast;field_simp [gI]
  have cW:IntervalIntegrable (fun u:O=>((u:P)+(v:P)*I)⁻¹) volume (-b) a:= by
   refine xY ?_
   refine ContinuousOn.inv₀ (wY.continuousOn.add x2) fun u _=>?_
   intro h;have:=xG Complex.im h;simp at this;exact hv this
  rw[intervalIntegral.integral_eq_sub_of_hasDerivAt hd_fn cW]
  rw[show ((-b) ^ 2:O)=b ^ 2 by ring,show (-b)/v=-(b/v) by ring,AR]
  push_cast;ring
 have lj:∀u:O,u≠0->
   I * ∫ y in (-e)..d,((u:P)+(y:P)*I)⁻¹=((log (u ^ 2+d ^ 2) - log (u ^ 2+e ^ 2))/2:O)+I*((Real.arctan (d/u)+Real.arctan (e/u):O):P):= by
  intro u hu
  have hd_fn:∀y∈Set.uIcc (-e) d,
    HasDerivAt (fun t:O=>((log (u ^ 2+t ^ 2)/2:O):P)+I*(Real.arctan (t/u):P)) (I*((u:P)+(y:P)*I)⁻¹) y:= by
   intro y _;have c8:0<u ^ 2+y ^ 2:=by positivity
   have hd1:HasDerivAt (fun t:O=>log (u ^ 2+t ^ 2)/2) (y/(u ^ 2+y ^ 2)) y:= by
    have h:=(((A4 2 y).const_add (u ^ 2)).log c8.ne').div_const 2
    refine h.congr_deriv ?_;field_simp [c8.ne'];ring
   have hd2:HasDerivAt (fun t:O=>Real.arctan (t/u)) (u/(u ^ 2+y ^ 2)) y:= by
    have h:=((yo y).div_const u).arctan
    refine h.congr_deriv ?_;dsimp only[id];field_simp [hu,c8.ne']
   have eH:=hd1.ofReal_comp.add (hd2.ofReal_comp.const_mul I)
   refine eH.congr_deriv ?_
   have cP:(u:P)+(y:P)*I≠0:=by{intro h;have:=xG Complex.re h;simp at this;exact hu this};have dg:((u:P)+(y:P)*I)*((u:P) - (y:P)*I)=((u ^ 2+y ^ 2:O):P):=by{push_cast;ring_nf;simp[D9]};have gI:((u ^ 2+y ^ 2:O):P)≠0:=by{exact_mod_cast c8.ne'};have ek:((u:P)+(y:P)*I)⁻¹=((u:P) - (y:P)*I)/((u ^ 2+y ^ 2:O):P):=by{rw[eq_div_iff gI,Ec cP];exact dg.symm};rw[ek];push_cast;field_simp [gI];ring_nf;simp[D9]
  have cW:IntervalIntegrable (fun y:O=>I*((u:P)+(y:P)*I)⁻¹) volume (-e) d:= by
   refine (xY ?_).const_mul I
   refine ContinuousOn.inv₀ (x2.add (wY.continuousOn.mul x2))
    fun y _=>by intro h;have:=xG Complex.re h;simp at this;exact hu this
  rw[<-intervalIntegral.integral_const_mul,intervalIntegral.integral_eq_sub_of_hasDerivAt hd_fn cW]
  rw[show ((-e) ^ 2:O)=e ^ 2 by ring,show (-e)/u=-(e/u) by ring,AR]
  push_cast;ring
 have dj:∫ x in x0..x1,((x:P)+(y0:P)*I - c)⁻¹=∫ u in (-b)..a,((u:P)+((-e):P)*I)⁻¹:= by
  have:=intervalIntegral.integral_comp_sub_right (fun u:O=>((u:P)+((-e):P)*I)⁻¹) c.re (a:=x0) (b:=x1)
  rw[show x0 - c.re=-b by simp[b],show x1 - c.re=a by simp[a]] at this
  rw[<-this];refine intervalIntegral.integral_congr fun x _=>by{congr 1;apply Cg <;> simp[e]}
 have fl:∫ x in x0..x1,((x:P)+(y1:P)*I - c)⁻¹=∫ u in (-b)..a,((u:P)+(d:P)*I)⁻¹:= by
  have:=intervalIntegral.integral_comp_sub_right (fun u:O=>((u:P)+(d:P)*I)⁻¹) c.re (a:=x0) (b:=x1)
  rw[show x0 - c.re=-b by simp[b],show x1 - c.re=a by simp[a]] at this
  rw[<-this];refine intervalIntegral.integral_congr fun x _=>by{congr 1;apply Cg <;> simp[d]}
 have vx:∫ y in y0..y1,((x1:P)+(y:P)*I - c)⁻¹=∫ v in (-e)..d,((a:P)+(v:P)*I)⁻¹:= by
  have:=intervalIntegral.integral_comp_sub_right (fun v:O=>((a:P)+(v:P)*I)⁻¹) c.im (a:=y0) (b:=y1)
  rw[show y0 - c.im=-e by simp[e],show y1 - c.im=d by simp[d]] at this
  rw[<-this];refine intervalIntegral.integral_congr fun y _=>by{congr 1;apply Cg <;> simp[a]}
 have v6:∫ y in y0..y1,((x0:P)+(y:P)*I - c)⁻¹=∫ v in (-e)..d,(((-b):P)+(v:P)*I)⁻¹:= by
  have:=intervalIntegral.integral_comp_sub_right (fun v:O=>(((-b):P)+(v:P)*I)⁻¹) c.im (a:=y0) (b:=y1)
  rw[show y0 - c.im=-e by simp[e],show y1 - c.im=d by simp[d]] at this
  rw[<-this];refine intervalIntegral.integral_congr fun y _=>by{congr 1;apply Cg <;> simp[b]}
 rw[dj,fl,vx,v6];have h1:=hh (-e) (Da.mpr he.ne')
 rw[div_neg,div_neg,AR,AR,show (-e) ^ 2=e ^ 2 by ring,By] at h1
 have h2:=hh d hd.ne';have h3:=lj a ha.ne';have h4:=lj (-b) (Da.mpr hb.ne')
 rw[div_neg,div_neg,AR,AR,show (-b) ^ 2=b ^ 2 by ring,By] at h4
 rw[h1,h2,h3,h4]
 have fs:∀x:O,0<x->Real.arctan x+Real.arctan x⁻¹=pi/2:= by
  intro x hx
  have hc:∀y∈Set.Ioi (0:O),HasDerivAt (fun t:O=>Real.arctan t+Real.arctan t⁻¹) 0 y:= by
   intro y hy;have jC:y≠0:=hy.ne';have h:=(Real.hasDerivAt_arctan y).add ((hasDerivAt_inv jC).arctan)
   refine h.congr_deriv ?_
   field_simp [jC];ring
  have fz:=(convex_Ioi (0:O)).is_const_of_fderivWithin_eq_zero
   (fun y hy=>(hc y hy).differentiableAt.differentiableWithinAt)
   (fun y hy=>by
    have:=(hc y hy).hasFDerivAt.hasFDerivWithinAt (s:=Set.Ioi (0:O));rw[this.fderivWithin (isOpen_Ioi.uniqueDiffWithinAt hy)]
    ext;simp)
   hx (by norm_num:(1:O)∈Set.Ioi 0)
  rw[fz,D1,Real.arctan_one];ring
 have t1:Real.arctan (a/e)+Real.arctan (e/a)=pi/2:=by{rw[show e/a=(a/e)⁻¹ by{field_simp}];exact fs _ (by positivity)};have um:Real.arctan (b/e)+Real.arctan (e/b)=pi/2:=by{rw[show e/b=(b/e)⁻¹ by{field_simp}];exact fs _ (by positivity)};have th:Real.arctan (a/d)+Real.arctan (d/a)=pi/2:=by{rw[show d/a=(a/d)⁻¹ by{field_simp}];exact fs _ (by positivity)};have tx:Real.arctan (b/d)+Real.arctan (d/b)=pi/2:=by{rw[show d/b=(b/d)⁻¹ by{field_simp}];exact fs _ (by positivity)}
 have dQ:Real.arctan (a/e)+Real.arctan (b/e)+Real.arctan (a/d)+Real.arctan (b/d)+
   (Real.arctan (d/a)+Real.arctan (e/a))+(Real.arctan (d/b)+Real.arctan (e/b))=2*pi:= by
  linarith [t1,um,th,tx]
 rw[show (2:P)*(pi:P)*I=((2*pi:O):P)*I by push_cast;rfl]
 apply Cg
 ·
  simp only[Complex.sub_re,Ax,zy,AE,AF,
   yM,zk,yz,yK,zo,
   sub_zero,add_zero]
  linarith
 ·
  simp only[Complex.sub_im,Ck,DA,AE,AF,
   yM,zk,yz,yK,ya,
   CR,add_zero,zero_add]
  linarith [dQ]
lemma b8 {g:P->P} {r R M:O}
  (hr:0<r) (hR:r<R) (hM:0<M)
  (hdiff:DifferentiableOn P g (Metric.closedBall 0 R))
  (kf:g 0=0)
  (c0:∀z∈Metric.sphere (0:P) R,(g z).re<=M):
  ∀z∈Metric.closedBall (0:P) r,‖g z‖<=2*M*r/(R - r):= by
 have d4:0<R:=zi hr hR
 have j1:∀z∈Metric.closedBall (0:P) R,(g z).re<=M:= by
  have oB:DiffContOnCl P (fun z=>Complex.exp (g z)) (Metric.ball 0 R):=⟨hdiff.cexp.mono yP,by rw[B0 0 d4.ne'];exact hdiff.cexp.continuousOn⟩;intro z hz
  have h:=BM
   (U:=Metric.ball (0:P) R) Em oB
   (fun w hw=>by
    rw[frontier_ball 0 d4.ne'] at hw
    rw[z7];exact x9.mpr (c0 w hw))
   (by rwa [B0 0 d4.ne'])
  rw[z7] at h;exact x9.mp h
 set φ:P->P:=fun z=>g z/((2*M:P) - g z);have hdenom_ne:∀z∈Metric.closedBall (0:P) R,(2*M:P) - g z≠0:=by{intro z hz cK;have:=xG Complex.re cK;simp at this;linarith [j1 z hz]};have hφ_diff:DifferentiableOn P φ (Metric.closedBall 0 R):=hdiff.div (differentiableOn_const _ |>.sub hdiff) hdenom_ne;have hφ_le_one:∀z∈Metric.closedBall (0:P) R,‖φ z‖<=1:=by{intro z hz;simp only[φ,yj];rw[A8 (Bo.mpr (hdenom_ne z hz))];have eZ:‖g z‖ ^ 2<=‖(2*M:P) - g z‖ ^ 2:=by{simp only[AS,zZ,sub_re,sub_im,mul_re,mul_im,ofReal_re,ofReal_im,re_ofNat,im_ofNat,yz,sub_zero,CR,zo,add_zero];nlinarith [j1 z hz]};nlinarith [xM (g z),xM ((2*M:P) - g z)]};have hφ0:φ 0=0:=by simp[φ,kf]
 have hψ_diff:DiffContOnCl P (dslope φ 0) (Metric.ball 0 R):= by
  refine ⟨?_,?_⟩
  {intro z hz;have hz':z∈Metric.ball (0:P) R:=hz;have hd:DifferentiableOn P φ (Metric.ball 0 R):=hφ_diff.mono yP;exact ((DR (y5 0 d4) |>.mpr hd) z hz')}
  ·
   rw[B0 0 d4.ne'];intro z hz;by_cases eP:z=0
   ·
    subst eP
    exact ((DR (y5 0 d4) |>.mpr
     (hφ_diff.mono yP)).differentiableAt
     (y5 0 d4)).continuousAt.continuousWithinAt
   ·
    have hds:ContinuousWithinAt (fun w=>(φ w - φ 0)/w) (Metric.closedBall 0 R) z:=by refine ((hφ_diff.continuousOn z hz).sub continuousWithinAt_const).div continuousWithinAt_id eP
    refine hds.congr_of_eventuallyEq ?_ (by simp[Bq _ eP,Bh,hφ0])
    filter_upwards [nhdsWithin_le_nhds (A5.mem_nhds eP)] with w hw;simp[Bq _ hw,Bh,hφ0]
 have hφ_bound:∀z∈Metric.closedBall (0:P) r,‖φ z‖<=r/R:= by
  intro z hz;have sZ:z∈closure (Metric.ball (0:P) R):=by{rw[B0 0 d4.ne'];exact CG hR.le hz};by_cases eP:z=0
  {simp[eP,hφ0];positivity}
  ·
   have h:=BM
    Em hψ_diff
    (fun w hw=>by
     rw[frontier_ball 0 d4.ne'] at hw;have td:w≠0:=by{intro h;simp[h] at hw;linarith};have kL:‖w‖=R:=by{simpa using hw};rw[Bq _ td,Bh,hφ0,sub_zero,sub_zero,yj,kL]
     exact xx (hφ_le_one w (by simp[kL])) d4.le)
    sZ
   rw[Bq _ eP,Bh,hφ0,sub_zero,sub_zero,yj] at h;have pI:‖z‖<=r:=by{simpa using hz};have c8:0<‖z‖:=Bo.mpr eP
   calc
    ‖φ z‖=(‖φ z‖/‖z‖)*‖z‖:=by field_simp
    _<=(1/R)*r:=by gcongr
    _=r/R:=by ring
 intro z hz;have pI:z∈Metric.closedBall (0:P) R:=CG hR.le hz;have hφz:=hφ_bound z hz
 have m2:(R - r)/R<=‖(1:P)+φ z‖:= by
  have h:=C5 (1:P) (-φ z);simp only[Bw,As,AL] at h
  have:1 - r/R=(R - r)/R:=by field_simp
  linarith
 have t2:g z=(2*M:P) * φ z/(1+φ z):= by
  have hd:=hdenom_ne z pI;have tf:(1:P)+φ z≠0:=Bo.mp (x6 (Do (Dl.mpr hR) d4) m2);simp only[φ] at tf ⊢
  field_simp [hd,show (M:P)≠0 by exact_mod_cast hM.ne']
  ring
 rw[t2,yj,xz,show ‖(2*M:P)‖=2*M by
  rw[show (2*M:P)=((2*M:O):P) by push_cast;rfl,xj,xs (by positivity)]]
 calc
  2*M*‖φ z‖/‖1+φ z‖ <=2*M*(r/R)/((R - r)/R):=by gcongr
  _=2*M*r/(R - r):=by field_simp
def aO (s:P):P:=(s*(s+1))⁻¹
theorem bR {a y:O} (ha:0<a) (hy:0<y):
  ∫ t:O,(y:P) ^ ((a:P)+(t:P)*I)*aO ((a:P)+(t:P)*I)=((2*pi*max (1 - y⁻¹) 0:O):P):= by
 set f:P->P:=fun s=>(y:P) ^ s*aO s
 have g8:∀D t:O,0<=D->D ^ 2+t ^ 2<=‖((D:P)+(t:P)*I)*((D:P)+(t:P)*I+1)‖:= by
  intro D t hσ;rw[xz];have h1:sqrt (D ^ 2+t ^ 2)=‖(D:P)+(t:P)*I‖:=by{have eZ:D ^ 2+t ^ 2=‖(D:P)+(t:P)*I‖ ^ 2:=by{rw[AS,zZ];simp[sq]};rw[eZ,Real.sqrt_sq (xM _)]}
  have h2:sqrt (D ^ 2+t ^ 2)<=‖(D:P)+(t:P)*I+1‖:= by
   calc
    sqrt (D ^ 2+t ^ 2)<=sqrt ((D+1) ^ 2+t ^ 2):=Real.sqrt_le_sqrt (by nlinarith)
    _=‖(D:P)+(t:P)*I+1‖:=by{have eZ:(D+1) ^ 2+t ^ 2=‖(D:P)+(t:P)*I+1‖ ^ 2:=by{rw[AS,zZ];simp[sq]};rw[eZ,Real.sqrt_sq (xM _)]}
  calc
   D ^ 2+t ^ 2=sqrt (D ^ 2+t ^ 2)*sqrt (D ^ 2+t ^ 2):=(Real.mul_self_sqrt (by positivity)).symm
   _<=‖(D:P)+(t:P)*I‖*‖(D:P)+(t:P)*I+1‖:=by{rw[h1];exact mul_le_mul_of_nonneg_left (h1.symm ▸ h2) (xM _)}
 have em:∀(φ:O->P),Continuous φ->Continuous (fun t:O=>(y:P) ^ (φ t)):=
  fun φ hφ=>continuous_iff_continuousAt.mpr fun t=>
   ((yn.const_cpow (Or.inl (xP.mpr hy.ne'))).continuousAt.comp hφ.continuousAt)
 have pz:Integrable (fun t:O=>f ((a:P)+(t:P)*I)) volume:= by
  have hdom:Integrable (fun t:O=>y ^ a*(a ^ 2)⁻¹ * (1+(t/a) ^ 2)⁻¹) volume:=(integrable_inv_one_add_sq.comp_div ha.ne').const_mul _
  refine hdom.mono' ?_ (xc fun t=>?_)
  ·
   refine Continuous.aestronglyMeasurable ?_
   refine (em _ (wX.add (wY.mul wX))).mul ?_
   exact Continuous.inv₀ ((wX.add (wY.mul wX)).mul
    ((wX.add (wY.mul wX)).add wX))
    (fun s=>yN (fun h=>by have:=xG Complex.re h;simp at this;linarith)
     (fun h=>by have:=xG Complex.re h;simp at this;linarith))
  ·
   simp only[f,aO,xz,Bt];have f2:‖(y:P) ^ ((a:P)+(t:P)*I)‖=y ^ a:=by{rw[w8 hy];simp};rw[f2];have fF:‖((a:P)+(t:P)*I)*((a:P)+(t:P)*I+1)‖⁻¹<=(a ^ 2+t ^ 2)⁻¹:=yv (by positivity) (g8 a t ha.le)
   calc
    y ^ a*(‖(a:P)+(t:P)*I‖*‖(a:P)+(t:P)*I+1‖)⁻¹ =y ^ a*‖((a:P)+(t:P)*I)*((a:P)+(t:P)*I+1)‖⁻¹:=by rw[xz]
    _<=y ^ a*(a ^ 2+t ^ 2)⁻¹:=mul_le_mul_of_nonneg_left fF (by positivity)
    _=y ^ a*(a ^ 2)⁻¹ * (1+(t/a) ^ 2)⁻¹:=by field_simp [ha.ne']
 have ln:Tendsto (fun T:O=>I * ∫ t in (-T)..T,f ((a:P)+(t:P)*I))
   atTop (𝓝 (I * ∫ t:O,f ((a:P)+(t:P)*I))):=
  yT.mul (A1 pz BR Bu)
 have lz:∀s:P,DifferentiableAt P (fun z:P=>(y:P) ^ z) s:=fun s=>
  yn.const_cpow (Or.inl (xP.mpr hy.ne'))
 by_cases hy1:y<=1
 ·
  rw[zv (sub_nonpos.mpr (by rwa [le_inv_comm₀ z9 hy,D1]:1<=y⁻¹))];simp only[yz,CC]
  have jL:∀T:O,a+1<T->
    I*(∫ t in (-T)..T,f ((a:P)+(t:P)*I))=
     I*(∫ t in (-T)..T,f ((T:P)+(t:P)*I))+
     (∫ D in a..T,f ((D:P)+((-T:O):P)*I)) -
     (∫ D in a..T,f ((D:P)+(T:P)*I)):= by
   intro T hT
   have hdiff:DifferentiableOn P f (uIcc (a:O) T ×ℂ uIcc (-T) T):= by
    intro s hs;rw[yG (by linarith:a<=T)] at hs;have c0:0<s.re:=x6 ha hs.1.1
    have dR:s≠0:=fun h=>by simp[h] at c0
    have dj:s+1≠0:=fun h=>by have:=xG Complex.re h;simp at this;linarith
    exact ((lz s).mul ((yn.mul (yn.add_const 1)).inv
     (yN dR dj))).differentiableWithinAt
   have h0:=yJ f
    ((a:P)+((-T:O):P)*I) ((T:P)+(T:P)*I) (by
     simpa[Ax,Ck] using hdiff)
   simp only[add_re,ofReal_re,mul_re,I_re,yz,ofReal_im,I_im,yK,CS,add_zero,add_im,mul_im,zero_add] at h0;linear_combination -h0
  have kO:Tendsto (fun T:O=>
    I*(∫ t in (-T)..T,f ((T:P)+(t:P)*I))+
    (∫ D in a..T,f ((D:P)+((-T:O):P)*I)) -
    (∫ D in a..T,f ((D:P)+(T:P)*I))) atTop (𝓝 0):= by
   refine zT.mpr (squeeze_zero'
    (xc fun _=>xM _) ?_
    ((yT (x:=(4:O))).div_atTop Bu))
   filter_upwards [z5 (a+1)] with T hT;have dB:0<T:=by linarith
   have hv:‖I * ∫ t in (-T)..T,f ((T:P)+(t:P)*I)‖<=2/T:= by
    rw[xz,Dz,ya]
    calc
     ‖∫ t in (-T)..T,f ((T:P)+(t:P)*I)‖ <=∫ t in (-T)..T,‖f ((T:P)+(t:P)*I)‖:=intervalIntegral.norm_integral_le_integral_norm (by linarith)
     _<=∫ _ in (-T)..T,(T ^ 2)⁻¹:= by
      refine intervalIntegral.integral_mono_on (by linarith) ?_ yD fun t _=>?_
      ·
       refine (Continuous.norm ((em _ (wX.add (wY.mul wX))).mul
        (Continuous.inv₀ ((wX.add (wY.mul wX)).mul
         ((wX.add (wY.mul wX)).add wX))
         (fun _=>yN (fun h=>by have:=xG Complex.re h;simp at this;linarith)
          (fun h=>by have:=xG Complex.re h;simp at this;linarith))))).intervalIntegrable _ _
      ·
       simp only[f,aO,xz,Bt];have f2:‖(y:P) ^ ((T:P)+(t:P)*I)‖<=1:=by{rw[w8 hy];simp;exact zL hy.le hy1 dB.le};have hden:T ^ 2<=‖((T:P)+(t:P)*I)*((T:P)+(t:P)*I+1)‖:=(le_add_of_nonneg_right (xV t)).trans (g8 T t dB.le)
       calc
        ‖(y:P) ^ ((T:P)+(t:P)*I)‖*(‖(T:P)+(t:P)*I‖*‖(T:P)+(t:P)*I+1‖)⁻¹ =‖(y:P) ^ ((T:P)+(t:P)*I)‖*‖((T:P)+(t:P)*I)*((T:P)+(t:P)*I+1)‖⁻¹:=by rw[xz]
        _<=1*(T ^ 2)⁻¹:=mul_le_mul f2 (yv (zd dB) hden) (by positivity) zero_le_one
        _=(T ^ 2)⁻¹:=ya _
     _=2/T:=by simp;field_simp;ring
   have gn:∀sgn:O,|sgn|=1->
     ‖∫ D in a..T,f ((D:P)+((sgn*T:O):P)*I)‖<=1/T:= by
    intro sgn f7;have eF:sgn*T≠0:=yN (by rintro rfl;simp at f7) dB.ne'
    calc
     ‖∫ D in a..T,f ((D:P)+((sgn*T:O):P)*I)‖ <=∫ D in a..T,‖f ((D:P)+((sgn*T:O):P)*I)‖:=intervalIntegral.norm_integral_le_integral_norm (by linarith)
     _<=∫ _ in a..T,(T ^ 2)⁻¹:= by
      refine intervalIntegral.integral_mono_on (by linarith) ?_ yD fun D hσ=>?_
      ·
       refine (Continuous.norm ((em _ (wY.add wX)).mul
        (Continuous.inv₀ ((wY.add wX).mul
         ((wY.add wX).add wX))
         (fun _=>yN (fun h=>eF (by simpa using xG Complex.im h))
          (fun h=>eF (by simpa using xG Complex.im h)))))).intervalIntegrable _ _
      ·
       simp only[f,aO,xz,Bt];have hσpos:0<D:=x6 ha hσ.1;have f2:‖(y:P) ^ ((D:P)+((sgn*T:O):P)*I)‖<=1:=by{rw[w8 hy];simp;exact zL hy.le hy1 hσpos.le};have hden:T ^ 2<=‖(D:P)+((sgn*T:O):P)*I‖*‖(D:P)+((sgn*T:O):P)*I+1‖:=by{rw[<-xz];have:=g8 D (sgn*T) hσpos.le;have eZ:(sgn*T) ^ 2=T ^ 2:=by{rw[zA,<-sq_abs sgn,f7];norm_num};linarith [xV D]}
       calc
        _<=1*(T ^ 2)⁻¹:=by gcongr
        _=(T ^ 2)⁻¹:=ya _
     _=(T - a)/T ^ 2:=by simp;ring
     _<=1/T:=by rw[B6 (by positivity) dB];nlinarith
   calc
    ‖I*(∫ t in (-T)..T,f ((T:P)+(t:P)*I))+
      (∫ D in a..T,f ((D:P)+((-T:O):P)*I)) -
      (∫ D in a..T,f ((D:P)+(T:P)*I))‖
     <=‖I * ∫ t in (-T)..T,f ((T:P)+(t:P)*I)‖+
       ‖∫ D in a..T,f ((D:P)+((-T:O):P)*I)‖+
       ‖∫ D in a..T,f ((D:P)+(T:P)*I)‖:=
      (zY _ _).trans (xL (y4 _ _) le_rfl)
    _<=2/T+1/T+1/T:=by{have h1:=gn (-1) (by norm_num);have h2:=gn 1 (by norm_num);simp only[C9,ya] at h1 h2;linarith}
    _=4/T:=by ring
  have cK:=z4 ln (kO.congr' (by
   filter_upwards [z5 (a+1)] with T hT
   exact (jL T hT).symm))
  exact Ev.mp cK |>.resolve_left BH
 ·
  push Not at hy1;rw[zK (by have:y⁻¹<=1:=zc hy1.le;linarith)];set g1:P->P:=dslope (fun z:P=>(y:P) ^ z) 0;set g2:P->P:=fun z=>-(dslope (fun w:P=>(y:P) ^ w) (-1) z);have di:∀s:P,s≠0->s≠-1->f s=g1 s+g2 s+s⁻¹ - (y⁻¹:P)*(s+1)⁻¹:=by{intro s dR dj;have hs1':s+1≠0:=by{intro h;exact dj (DB h)};simp only[f,aO,g1,g2,Bq _ dR,Bq _ dj,Bh,Complex.cpow_zero,Ct,sub_zero,Bw];field_simp [dR,hs1'];ring};have er:Differentiable P (fun z:P=>(y:P) ^ z):=fun s=>lz s
  have hdslope_diff:∀a:P,Differentiable P (dslope (fun z:P=>(y:P) ^ z) a):=fun a z=>by
   have vZ:DifferentiableOn P (dslope (fun z:P=>(y:P) ^ z) a) Set.univ:=
    (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (c:=a)
     (s:=Set.univ) Filter.univ_mem).mp
     ⟨fun w hw=>((differentiableAt_dslope_of_ne (f:=fun z:P=>(y:P) ^ z)
      (Set.mem_compl_singleton_iff.mp hw.2)).mpr (er w)).differentiableWithinAt,
      continuousAt_dslope_same.mpr (er a)⟩
   exact vZ.differentiableAt Filter.univ_mem
  have ia:Differentiable P g1:=hdslope_diff 0;have io:Differentiable P g2:=(hdslope_diff (-1)).neg
  have lf:∀T:O,max a 2<T->
    I*(∫ t in (-T)..T,f ((a:P)+(t:P)*I))=
     ((2*pi*(1 - y⁻¹):O):P)*I+
     I*(∫ t in (-T)..T,f (((-T:O):P)+(t:P)*I)) -
     (∫ D in (-T)..a,f ((D:P)+((-T:O):P)*I))+
     (∫ D in (-T)..a,f ((D:P)+(T:P)*I)):= by
   intro T hT;have v1:a<T:=xr (x5 _ _) hT;have vq:2<T:=xr (xK _ _) hT
   have h1:=yJ g1
    (((-T:O):P)+((-T:O):P)*I) ((a:P)+(T:P)*I) ia.differentiableOn
   have h2:=yJ g2
    (((-T:O):P)+((-T:O):P)*I) ((a:P)+(T:P)*I) io.differentiableOn
   have h3:=bz (x0:=-T) (x1:=a) (y0:=-T) (y1:=T) (c:=0)
    (by simp;linarith) (by simp;linarith) (by simp;linarith) (by simp;linarith)
   have h4:=bz (x0:=-T) (x1:=a) (y0:=-T) (y1:=T) (c:=-1)
    (by simp;linarith) (by simp;linarith) (by simp;linarith) (by simp;linarith)
   simp only[add_re,ofReal_re,mul_re,I_re,yz,ofReal_im,I_im,yK,CS,add_zero,add_im,mul_im,zero_add,zX] at h1 h2;simp only[sub_zero,Bw] at h3 h4
   have iQ:∀(φ:O->P) (lo hi:O),Continuous φ->
     (∀t∈Set.uIcc lo hi,φ t≠0/\φ t≠-1)->
     ∫ t in lo..hi,f (φ t)=
      (∫ t in lo..hi,g1 (φ t))+(∫ t in lo..hi,g2 (φ t))+
      (∫ t in lo..hi,(φ t)⁻¹) - (y⁻¹:P)*(∫ t in lo..hi,(φ t+1)⁻¹):= by
    intro φ lo hi hφ cP;have i9:IntervalIntegrable (fun t=>g1 (φ t)) volume lo hi:=(ia.continuous.comp hφ).intervalIntegrable _ _;have iH:IntervalIntegrable (fun t=>g2 (φ t)) volume lo hi:=(io.continuous.comp hφ).intervalIntegrable _ _;have uc:IntervalIntegrable (fun t=>(φ t)⁻¹) volume lo hi:=(hφ.continuousOn.inv₀ fun t ht=>(cP t ht).1).intervalIntegrable
    have uO:IntervalIntegrable (fun t=>(y⁻¹:P)*(φ t+1)⁻¹) volume lo hi:=
     ((hφ.continuousOn.add x2).inv₀ fun t ht=>
      fun h=>(cP t ht).2 (DB h)).intervalIntegrable.const_mul _
    rw[intervalIntegral.integral_congr (fun t ht=>di (φ t) (cP t ht).1 (cP t ht).2)]
    rw[intervalIntegral.integral_sub ((i9.add iH).add uc) uO,
     intervalIntegral.integral_add (i9.add iH) uc,
     intervalIntegral.integral_add i9 iH,
     intervalIntegral.integral_const_mul]
   rw[iQ (fun x=>(x:P)+((-T:O):P)*I) (-T) a (by fun_prop)
     (fun x _=>⟨fun h=>by have:=xG Complex.im h;simp at this;linarith,fun h=>by have:=xG Complex.im h;simp at this;linarith⟩),
    iQ (fun x=>(x:P)+(T:P)*I) (-T) a (by fun_prop)
     (fun x _=>⟨fun h=>by have:=xG Complex.im h;simp at this;linarith,fun h=>by have:=xG Complex.im h;simp at this;linarith⟩),
    iQ (fun t=>(a:P)+(t:P)*I) (-T) T (by fun_prop)
     (fun t _=>⟨fun h=>by have:=xG Complex.re h;simp at this;linarith,fun h=>by have:=xG Complex.re h;simp at this;linarith⟩),
    iQ (fun t=>((-T:O):P)+(t:P)*I) (-T) T (by fun_prop)
     (fun t _=>⟨fun h=>by have:=xG Complex.re h;simp at this;linarith,fun h=>by have:=xG Complex.re h;simp at this;linarith⟩)]
   have h1':(((2*pi*(1 - y⁻¹):O):P)*I)=
     ((2:P)*(pi:P)*I) - (y⁻¹:P)*((2:P)*(pi:P)*I):= by
    push_cast;ring
   rw[h1'];linear_combination h1+h2+h3 - (y⁻¹:P)*h4
  have eQ:Tendsto (fun T:O=>
    I*(∫ t in (-T)..T,f (((-T:O):P)+(t:P)*I)) -
    (∫ D in (-T)..a,f ((D:P)+((-T:O):P)*I))+
    (∫ D in (-T)..a,f ((D:P)+(T:P)*I))) atTop (𝓝 0):= by
   refine zT.mpr (squeeze_zero'
    (xc fun _=>xM _) ?_
    ((yT (x:=(8+4*y ^ a*(1+a):O))).div_atTop Bu))
   filter_upwards [z5 (max a 2)] with T hT;have v1:a<T:=xr (x5 _ _) hT;have vq:2<T:=xr (xK _ _) hT;have dB:0<T:=by linarith
   have hv:‖I * ∫ t in (-T)..T,f (((-T:O):P)+(t:P)*I)‖<=8/T:= by
    rw[xz,Dz,ya]
    calc
     ‖∫ t in (-T)..T,f (((-T:O):P)+(t:P)*I)‖ <=∫ t in (-T)..T,‖f (((-T:O):P)+(t:P)*I)‖:=intervalIntegral.norm_integral_le_integral_norm (by linarith)
     _<=∫ _ in (-T)..T,((T - 1) ^ 2)⁻¹:= by
      refine intervalIntegral.integral_mono_on (by linarith) ?_ yD fun t _=>?_
      ·
       refine (Continuous.norm ((em _ (wX.add (wY.mul wX))).mul
        (Continuous.inv₀ ((wX.add (wY.mul wX)).mul
         ((wX.add (wY.mul wX)).add wX))
         (fun _=>yN (fun h=>by have:=xG Complex.re h;simp at this;linarith)
          (fun h=>by have:=xG Complex.re h;simp at this;linarith))))).intervalIntegrable _ _
      ·
       simp only[f,aO,xz,Bt];have f2:‖(y:P) ^ (((-T:O):P)+(t:P)*I)‖<=1:=by{rw[w8 hy];simp;exact CD hy1.le (by linarith)}
       have h1:T - 1<=‖((-T:O):P)+(t:P)*I‖:= by
        have h:=xB (((-T:O):P)+(t:P)*I)
        simp only[Ax,yM,zy,AE,
         AF,yz,zk,yK,CS,add_zero,
         Aa,xw dB] at h;linarith
       have h2:T - 1<=‖((-T:O):P)+(t:P)*I+1‖:=by{have h:=xB (((-T:O):P)+(t:P)*I+1);have c0:(((-T:O):P)+(t:P)*I+1).re=-T+1:=by{simp};rw[c0,abs_of_neg (by linarith:-T+1<0)] at h;linarith};have hden:(T - 1) ^ 2<=‖((-T:O):P)+(t:P)*I‖*‖((-T:O):P)+(t:P)*I+1‖:=by{rw[sq];exact mul_le_mul h1 h2 (by linarith) (xM _)}
       calc
        _<=1*((T - 1) ^ 2)⁻¹:=mul_le_mul f2 (yv (zd (by linarith)) hden) (by positivity) zero_le_one
        _=((T - 1) ^ 2)⁻¹:=ya _
     _=2*T/(T - 1) ^ 2:=by simp;ring
     _<=8/T:=by rw[B6 (zd (by linarith)) dB];nlinarith
   have gn:∀sgn:O,|sgn|=1->
     ‖∫ D in (-T)..a,f ((D:P)+((sgn*T:O):P)*I)‖<=2*y ^ a*(1+a)/T:= by
    intro sgn f7;have eF:sgn*T≠0:=yN (by rintro rfl;simp at f7) dB.ne'
    calc
     ‖∫ D in (-T)..a,f ((D:P)+((sgn*T:O):P)*I)‖ <=∫ D in (-T)..a,‖f ((D:P)+((sgn*T:O):P)*I)‖:=intervalIntegral.norm_integral_le_integral_norm (by linarith)
     _<=∫ _ in (-T)..a,y ^ a*(T ^ 2)⁻¹:= by
      refine intervalIntegral.integral_mono_on (by linarith) ?_ yD fun D hσ=>?_
      ·
       refine (Continuous.norm ((em _ (wY.add wX)).mul
        (Continuous.inv₀ ((wY.add wX).mul
         ((wY.add wX).add wX))
         (fun _=>yN (fun h=>eF (by simpa using xG Complex.im h))
          (fun h=>eF (by simpa using xG Complex.im h)))))).intervalIntegrable _ _
      {simp only[f,aO,xz,Bt];have f2:‖(y:P) ^ ((D:P)+((sgn*T:O):P)*I)‖<=y ^ a:=by{rw[w8 hy];simp;exact w2 hy1.le hσ.2};have h1:T<=‖(D:P)+((sgn*T:O):P)*I‖:=by{have h:=B3 ((D:P)+((sgn*T:O):P)*I);have lL:((D:P)+((sgn*T:O):P)*I).im=sgn*T:=by{simp};rw[lL,xt,f7,ya,xw dB] at h;exact h};have h2:T<=‖(D:P)+((sgn*T:O):P)*I+1‖:=by{have h:=B3 ((D:P)+((sgn*T:O):P)*I+1);have lL:((D:P)+((sgn*T:O):P)*I+1).im=sgn*T:=by{simp};rw[lL,xt,f7,ya,xw dB] at h;exact h};have hden:T ^ 2<=‖(D:P)+((sgn*T:O):P)*I‖*‖(D:P)+((sgn*T:O):P)*I+1‖:=by{rw[sq];exact mul_le_mul h1 h2 dB.le (xM _)};exact mul_le_mul f2 (yv (zd dB) hden) (by positivity) (by positivity)}
     _=y ^ a*(a+T)/T ^ 2:=by simp;ring
     _<=2*y ^ a*(1+a)/T:=by{rw[B6 (zd dB) dB];have:0<=y ^ a:=w7 hy.le _;nlinarith [w4 this (mul_pos ha dB).le]}
   calc
    _<=‖I * ∫ t in (-T)..T,f (((-T:O):P)+(t:P)*I)‖+
      ‖∫ D in (-T)..a,f ((D:P)+((-T:O):P)*I)‖+
      ‖∫ D in (-T)..a,f ((D:P)+(T:P)*I)‖:=
     (y4 _ _).trans (xL (zY _ _) le_rfl)
    _<=8/T+2*y ^ a*(1+a)/T+2*y ^ a*(1+a)/T:=by{have h1:=gn (-1) (by norm_num);have h2:=gn 1 (by norm_num);simp only[C9,ya] at h1 h2;linarith}
    _=(8+4*y ^ a*(1+a))/T:=by ring
  have jK:Tendsto (fun T:O=>
    ((2*pi*(1 - y⁻¹):O):P)*I+
    I*(∫ t in (-T)..T,f (((-T:O):P)+(t:P)*I)) -
    (∫ D in (-T)..a,f ((D:P)+((-T:O):P)*I))+
    (∫ D in (-T)..a,f ((D:P)+(T:P)*I)))
    atTop (𝓝 (((2*pi*(1 - y⁻¹):O):P)*I)):= by
   have h:=(yT (x:=((2*pi*(1 - y⁻¹):O):P)*I)).add eQ
   have h':Tendsto (fun T:O=>
    ((2*pi*(1 - y⁻¹):O):P)*I+
    (I*(∫ t in (-T)..T,f (((-T:O):P)+(t:P)*I)) -
    (∫ D in (-T)..a,f ((D:P)+((-T:O):P)*I))+
    (∫ D in (-T)..a,f ((D:P)+(T:P)*I))))
    atTop (𝓝 (((2*pi*(1 - y⁻¹):O):P)*I)):=by simpa using h
   exact h'.congr fun T=>by ring
  have cK:=z4 ln (jK.congr' (by
   filter_upwards [z5 (max a 2)] with T hT
   exact (lf T hT).symm))
  exact mul_left_cancel₀ BH (by linear_combination cK)
lemma bd {f:P->P} {R:O} (hdiff:DifferentiableOn P f (Metric.ball 0 R))
  {w:P} (hw:w∈Metric.ball (0:P) R):
  HasDerivAt (fun z:P=>∫ u in (0:O)..1,z*f ((u:P)*z)) (f w) w:= by
 have kL:‖w‖<R:=by{simpa using hw};set δ:O:=(R - ‖w‖)/2;have hδ:0 < δ:=by{simp only[δ];linarith}
 have du:Metric.closedBall w δ⊆Metric.ball 0 R:=fun z hz=>by
  have:‖z - w‖<=δ:=by simpa[zH] using hz
  have:‖z‖<R:= by
   calc
    ‖z‖<=‖z - w‖+‖w‖:=by simpa using y4 (z - w) w
    _<=δ+‖w‖:=by linarith
    _<R:=by simp only[δ];linarith
  simpa using this
 have fS:IsOpen (Metric.ball (0:P) R):=Metric.isOpen_ball;have dK:ContinuousOn f (Metric.ball 0 R):=hdiff.continuousOn;have hdf_cont:ContinuousOn (deriv f) (Metric.ball 0 R):=(hdiff.analyticOnNhd fS).deriv.continuousOn
 have dx:∀z∈Metric.closedBall w δ,∀u∈Set.Icc (0:O) 1,(u:P)*z∈Metric.ball 0 R:= by
  intro z hz u hu;have sZ:‖z‖<R:=by{simpa using du hz};have hD:‖(u:P)*z‖=u*‖z‖:=by{rw[xz,xj,xs hu.1]};simp only[Ai,Bj,hD]
  calc
   u*‖z‖<=1*‖z‖:=by gcongr;exact hu.2
   _<R:=by linarith
 set rB:O:=‖w‖+δ;have o2:rB<R:=by{simp only[rB,δ];linarith};have i2:IsCompact (Metric.closedBall (0:P) rB):=Ew 0 rB
 have oL:Metric.closedBall (0:P) rB⊆Metric.ball 0 R:=fun z hz=>by
  have:‖z‖<=rB:=by simpa using hz
  simpa using xr this o2
 obtain ⟨M1,sS⟩:=i2.exists_bound_of_continuousOn (dK.mono oL);obtain ⟨M2,ue⟩:=i2.exists_bound_of_continuousOn (hdf_cont.mono oL);set B:O:=max M1 0+rB*max M2 0
 have h:=(intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜:=P) (E:=P)
  (μ:=volume) (a:=(0:O)) (b:=(1:O))
  (F:=fun z u=>z*f ((u:P)*z))
  (F':=fun z u=>f ((u:P)*z)+(u:P)*z*deriv f ((u:P)*z))
  (bound:=fun _=>B)
  (y5 w hδ) ?_ ?_ ?_ ?_ ?_ ?_).2
 ·
  have lD:∫ u in (0:O)..1,(f ((u:P)*w)+(u:P)*w*deriv f ((u:P)*w))=f w:= by
   have hd:∀u∈Set.uIcc (0:O) 1,
     HasDerivAt (fun t:O=>(t:P)*f ((t:P)*w))
      (f ((u:P)*w)+(u:P)*w*deriv f ((u:P)*w)) u:= by
    intro u hu;rw[yG zero_le_one] at hu;have cT:=dx w (zm hδ.le) u hu;have hdf:=(hdiff.differentiableAt (fS.mem_nhds cT)).hasDerivAt;have es:HasDerivAt (fun t:O=>(t:P)*w) w u:=by{simpa using (yo u).ofReal_comp.mul_const w};exact ((yo u).ofReal_comp.mul (hdf.comp u es)).congr_deriv (by dsimp;ring)
   have cW:IntervalIntegrable (fun u:O=>f ((u:P)*w)+(u:P)*w*deriv f ((u:P)*w)) volume 0 1:=
    ((dK.comp (wY.continuousOn.mul x2)
     (fun u hu=>dx w (zm hδ.le) u (by simpa[yG zero_le_one] using hu))).add
    ((wY.continuousOn.mul x2).mul
     (hdf_cont.comp (wY.continuousOn.mul x2)
      (fun u hu=>dx w (zm hδ.le) u (by simpa[yG zero_le_one] using hu))))).intervalIntegrable
   simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd cW
  rwa [lD] at h
 ·
  filter_upwards [y5 w hδ] with z hz;have nk:z∈Metric.closedBall w δ:=yP hz
  exact (CO
   (x2.mul (dK.comp (wY.continuousOn.mul x2)
    (fun u hu=>dx z nk u (by rw[z6 zero_le_one] at hu;exact AZ hu))))
   measurableSet_uIoc)
 ·
  exact (xY (x2.mul
   (dK.comp (wY.continuousOn.mul x2)
    (fun u hu=>dx w (zm hδ.le) u
     (by rw[yG zero_le_one] at hu;exact hu)))))
 ·
  exact (CO
   ((dK.comp (wY.continuousOn.mul x2)
    (fun u hu=>dx w (zm hδ.le) u
     (by rw[z6 zero_le_one] at hu;exact AZ hu))).add
   ((wY.continuousOn.mul x2).mul
    (hdf_cont.comp (wY.continuousOn.mul x2)
     (fun u hu=>dx w (zm hδ.le) u
      (by rw[z6 zero_le_one] at hu;exact AZ hu)))))
   measurableSet_uIoc)
 ·
  filter_upwards with u hu z hz;rw[z6 zero_le_one] at hu;have nk:z∈Metric.closedBall w δ:=yP hz
  have iJ:‖z‖<=rB:= by
   have:‖z - w‖<=δ:=by simpa[zH] using nk
   calc
    ‖z‖<=‖z - w‖+‖w‖:=by simpa using y4 (z - w) w
    _<=rB:=by simp only[rB];linarith
  have ra:(u:P)*z∈Metric.closedBall (0:P) rB:= by
   have:‖(u:P)*z‖=u*‖z‖:=by rw[xz,xj,xs hu.1.le]
   simp only[B9,Bj,this]
   calc
    u*‖z‖<=1*rB:=by gcongr;exact hu.2
    _=rB:=ya _
  calc
   ‖f ((u:P)*z)+(u:P)*z*deriv f ((u:P)*z)‖ <=‖f ((u:P)*z)‖+‖(u:P)*z‖*‖deriv f ((u:P)*z)‖:=(y4 _ _).trans (by rw[xz])
   _<=max M1 0+rB*max M2 0:=by{gcongr;{exact (sS _ ra).trans (x5 _ _)};{simpa using ra};{exact (ue _ ra).trans (x5 _ _)}}
 {exact yD};{filter_upwards with u hu z hz;rw[z6 zero_le_one] at hu;have nk:z∈Metric.closedBall w δ:=yP hz;have cT:=dx z nk u (AZ hu);have hdf:=(hdiff.differentiableAt (fS.mem_nhds cT)).hasDerivAt;have hd_mul:HasDerivAt (fun s:P=>(u:P)*s) (u:P) z:=by{simpa using (yo z).const_mul (u:P)};exact ((yo z).mul (hdf.comp z hd_mul)).congr_deriv (by dsimp;ring)}
lemma bj
  (hRH:∀s:P,0<s.re->s.re<1->riemannZeta s=0->s.re=1/2)
  {s:P} (hs:1/2<s.re):Z s≠0:= by
 by_cases h1:s=1;{subst h1;simp[Z]}
 ·
  simp only[Z,if_neg h1]
  refine yN (Ce.mpr h1) ?_
  by_cases hge1:1<=s.re;{exact CZ hge1};{intro h0;have:=hRH s (by linarith) (by linarith) h0;linarith}
lemma b7 (t:O):1<=‖Z ((3:P)+(t:P)*I)‖:= by
 set c:P:=(3:P)+(t:P)*I;have tI:c.re=3:=by simp[c]
 have n8:c≠1:=fun h=>by have:=xG Complex.re h;simp[c] at this
 have du:2<=‖c - 1‖:=by{have:=xB (c - 1);have c0:(c - 1).re=2:=by{simp[c];norm_num};rw[c0] at this;norm_num at this;exact this}
 have vJ:(1/2:O)<=‖riemannZeta c‖:= by
  have h1:riemannZeta c=LSeries (1:ℕ->P) c:=(DE (by linarith)).symm;rw[h1,LSeries];have hs:=LSeriesSummable_one_iff.mpr (by linarith:1<c.re);rw[hs.tsum_eq_zero_add,LSeries.term_zero,zero_add];have dj:=(yO 1).mpr hs;rw[dj.tsum_eq_zero_add,DV (by omega:0+1≠0)];simp only[Nat.zero_add,Pi.one_apply,A2,Complex.one_cpow,div_one]
  have eQ:‖∑' k:ℕ,term (1:ℕ->P) c (k+2)‖<=1/2:= by
   have fl:Summable (fun k:ℕ=>((k+2:O) ^ (3:ℕ))⁻¹):=by simpa only[B1,Nat.cast_ofNat] using (yO 2).mpr (DF.mpr (by norm_num:1<3))
   have mQ:∀k:ℕ,‖term (1:ℕ->P) c (k+2)‖<=((k+2:O) ^ (3:ℕ))⁻¹:= by
    intro k;have c8:(0:O)<(k:O)+2:=by positivity
    rw[DV (by omega:k+2≠0),Pi.one_apply,yj,As,
     show ((k+2:ℕ):P)=(((k:O)+2:O):P) by push_cast;rfl,
     w8 c8,tI,
     show (3:O)=((3:ℕ):O) by norm_num,w6,Cv]
   have qg:Summable (fun k:ℕ=>‖term (1:ℕ->P) c (k+2)‖):=fl.of_nonneg_of_le (fun _=>xM _) mQ
   refine (xZ qg).trans ?_
   refine (qg.tsum_le_tsum mQ fl).trans ?_
   refine fl.tsum_le_of_sum_le fun S=>?_
   have jD:∀M:ℕ,∑k∈range M,((((k+2:O)*(k+1:O))⁻¹))=
     1 - ((M+1:O))⁻¹:= by
    intro M;induction M with
    | zero=>simp
    | succ r ihr=>
     rw[Ch,ihr]
     push_cast;field_simp [show (r:O)+1≠0 by positivity,show (r:O)+2≠0 by positivity];ring
   set M:=S.sup id+1
   calc
    ∑k∈S,((k+2:O) ^ (3:ℕ))⁻¹ <=∑k∈range M,((k+2:O) ^ (3:ℕ))⁻¹:=
     yr (fun k hk=>xJ.mpr (by
      have:=Am (f:=id) hk;dsimp only[id] at this;omega)) (fun _ _ _=>by positivity)
    _<=∑k∈range M,(1/2:O)*(((k+2:O)*(k+1:O))⁻¹):= by
     refine yb fun k _=>?_
     have cZ:2*((k+2:O)*(k+1:O))<=(k+2:O) ^ 3:= by
      have q6:(0:O)<=k:=zn k;have hq:2*((k:O)+1)<=((k:O)+2) ^ 2:=by nlinarith
      calc
       2*(((k:O)+2)*((k:O)+1))=((k:O)+2)*(2*((k:O)+1)):=by ring
       _<=((k:O)+2)*((k:O)+2) ^ 2:=mul_le_mul_of_nonneg_left hq (by linarith)
       _=((k:O)+2) ^ 3:=by ring
     rw[Cv,<-Dm,inv_le_inv₀ (by positivity) (by positivity)];exact cZ
    _=(1/2:O)*(1 - ((M+1:O))⁻¹):=by rw[<-yX,jD M]
    _<=1/2:=by nlinarith [show (0:O)<=((M+1:O))⁻¹ by positivity]
  have fe:=C5 (1:P) (-(∑' k:ℕ,term (1:ℕ->P) c (k+2)));rw[Bw,As,AL] at fe;have sN:(∑' k:ℕ,term (1:ℕ->P) c (k+1+1))=∑' k:ℕ,term (1:ℕ->P) c (k+2):=rfl;rw[sN];linarith [fe,eQ]
 simp only[Z,if_neg n8,xz];nlinarith
theorem b9
  (hRH:∀s:P,0<s.re->s.re<1->riemannZeta s=0->s.re=1/2):
  ∃C_L:O,0<C_L/\∀(D t:O),11/20<=D->D<=3->‖deriv Z ((D:P)+(t:P)*I)/Z ((D:P)+(t:P)*I)‖<=C_L*log (2+|t|):= by
 set R0:O:=62/25;set R:O:=247/100;set r:O:=246/100;set ρ:O:=1/100;set C_L:O:=2*(2*R/(R - r))*20/(ρ)+1
 have gk:∀t:O,log (10*(1+(|t|+6)) ^ 2)<=10*log (2+|t|):= by
  intro t;have ht:0<=|t|:=w3 t
  have h1:10*(1+(|t|+6)) ^ 2<=(2+|t|) ^ 10:= by
   have hu:2<=2+|t|:=by linarith
   set u:O:=2+|t|
   have:1+(|t|+6)=u+5:=by ring
   rw[this];have h2:u+5<=(7/2:O)*u:=by{linarith};have h3:(u+5) ^ 2<=(49/4:O)*u ^ 2:=by nlinarith
   have h4:(256:O)<=u ^ 8:= by
    calc
     (256:O)=(2:O) ^ 8:=by norm_num
     _<=u ^ 8:=yc (by norm_num) hu 8
   calc
    10*(u+5) ^ 2<=10*((49/4:O)*u ^ 2):=by linarith
    _=(245/2:O)*u ^ 2:=by ring
    _<=256*u ^ 2:=by nlinarith [xV u]
    _<=u ^ 8*u ^ 2:=by nlinarith [xV u]
    _=u ^ 10:=by ring
  calc
   log (10*(1+(|t|+6)) ^ 2)<=log ((2+|t|) ^ 10):=zV (by positivity) h1
   _=10*log (2+|t|):=by rw[AC];norm_num
 refine ⟨2*247/1*10*100+1,by positivity,fun D t hσ1 hσ2=>?_⟩
 set c:P:=(3:P)+(t:P)*I;have jJ:1<=‖Z c‖:=b7 t;have eN:DifferentiableOn P (fun s=>deriv Z s/Z s) (Metric.ball c R0):=by{have sg:∀s∈Metric.ball c R0,Z s≠0:=fun s hs=>by{have hd:‖s - c‖<R0:=by{simpa[zH] using hs};have c0:1/2<s.re:=by{have:=xB (s - c);have:|s.re - 3| < R0:=by{simpa[c] using xr this hd};norm_num [R0] at this;linarith [(abs_lt.mp this).1]};exact bj hRH c0};exact (a7.deriv.differentiableOn).div a7.differentiableOn sg};let g:P->P:=fun w=>∫ u in (0:O)..1,w*(deriv Z (c+(u:P)*w)/Z (c+(u:P)*w))
 have d9:DifferentiableOn P g (Metric.ball 0 R0):= by
  intro w hw
  have h:=bd
   (f:=fun z=>deriv Z (c+z)/Z (c+z))
   (eN.comp (Ay c |>.add za).differentiableOn
    (fun z hz=>by simpa[Ai,zH] using hz))
   hw
  exact h.differentiableAt.differentiableWithinAt
 have kf:g 0=0:=by simp[g]
 have pH:∀w∈Metric.ball (0:P) R0,Z (c+w)=Z c*Complex.exp (g w):= by
  let h:P->P:=fun w=>Z (c+w)*Complex.exp (-g w)
  have h7:∀w∈Metric.ball (0:P) R0,HasDerivAt h 0 w:= by
   intro w hw;have vW:Z (c+w)≠0:=by{apply bj hRH;have hd:‖w‖<R0:=by{simpa using hw};have:=xB w;have:|w.re| < R0:=xr this hd;simp[c];norm_num [R0] at this;linarith [(abs_lt.mp this).1]}
   have hdZ:HasDerivAt (fun z=>Z (c+z)) (deriv Z (c+w)) w:= by
    have:=(a7.differentiableAt (x:=c+w)).hasDerivAt.comp w
     ((yo w).const_add c)
    simpa[Function.comp_def] using this
   have hdg:=bd
    (f:=fun z=>deriv Z (c+z)/Z (c+z))
    (eN.comp (Ay c |>.add za).differentiableOn
     (fun z hz=>by simpa[Ai,zH] using hz))
    hw
   have hde:=hdg.neg.cexp;have hm:=hdZ.mul hde
   refine hm.congr_deriv ?_
   change deriv Z (c+w)*Complex.exp (-g w)+Z (c+w)*(Complex.exp (-g w) * -(deriv Z (c+w)/Z (c+w)))=0;field_simp [vW];ring
  have fz:∀w∈Metric.ball (0:P) R0,h w=h 0:= by
   intro w hw;have hdiff_on:DifferentiableOn P h (Metric.ball 0 R0):=fun z hz=>(h7 z hz).differentiableAt.differentiableWithinAt
   exact (convex_ball (0:P) R0).is_const_of_fderivWithin_eq_zero hdiff_on
    (fun z hz=>by
     have:=(h7 z hz).hasFDerivAt.hasFDerivWithinAt (s:=Metric.ball 0 R0);rw[this.fderivWithin (Metric.isOpen_ball.uniqueDiffWithinAt hz)]
     ext;simp)
    hw (Metric.mem_ball_self (by norm_num [R0]))
  intro w hw;have h0:h w=Z c:=by simpa[h,kf] using fz w hw
  calc
   Z (c+w)=h w*Complex.exp (g w):=by simp only[h,xW,<-Dj,neg_add_cancel,Complex.exp_zero,yK]
   _=Z c*Complex.exp (g w):=by rw[h0]
 have qe:∀w∈Metric.closedBall (0:P) R,(g w).re<=10*log (2+|t|):= by
  intro w hw;have kL:‖w‖<=R:=by{simpa using hw};have r2:w∈Metric.ball (0:P) R0:=by{simpa using xr kL (by norm_num [R,R0])};have wm:Z c≠0:=Bo.mp (by linarith);have la:exp (g w).re=‖Z (c+w)‖/‖Z c‖:=by{have:=xG norm (pH w r2);rw[xz,z7] at this;have cP:‖Z c‖≠0:=by{linarith};field_simp [cP];linarith};have pK:1/4<=(c+w).re:=by{have:=xB w;have:|w.re|<=R:=this.trans kL;simp[c];norm_num [R] at this;linarith [(abs_le.mp this).1]}
  have sE:‖c+w‖<=|t|+6:= by
   calc
    ‖c+w‖<=‖c‖+‖w‖:=y4 c w
    _<=(3+|t|)+R:= by
     refine xL ?_ kL
     calc
      ‖(3:P)+(t:P)*I‖<=‖(3:P)‖+‖(t:P)*I‖:=y4 _ _
      _=3+|t|:=by simp
    _<=|t|+6:=by norm_num [R];linarith
  have sk:‖Z (c+w)‖<=10*(1+(|t|+6)) ^ 2:= by
   refine (bu pK).trans ?_
   gcongr
  have m8:exp (g w).re<=10*(1+(|t|+6)) ^ 2:= by
   rw[la]
   calc
    ‖Z (c+w)‖/‖Z c‖<=‖Z (c+w)‖/1:=yA (xM _) z9 jJ
    _=‖Z (c+w)‖:=div_one _
    _<=10*(1+(|t|+6)) ^ 2:=sk
  calc
   (g w).re=log (exp (g w).re):=(Real.log_exp _).symm
   _<=log (10*(1+(|t|+6)) ^ 2):=zV (xf _) m8
   _<=10*log (2+|t|):=gk t
 have q8:0<10*log (2+|t|):=by{have:0<log (2+|t|):=yS (by linarith [w3 t]);linarith}
 have nz:∀w∈Metric.closedBall (0:P) r,
   ‖g w‖<=2*(10*log (2+|t|))*r/(R - r):=fun w hw=>
  b8 (by norm_num [r]) (by norm_num [r,R]) q8
   (d9.mono (Df (by norm_num [R,R0]:R<R0)))
   kf (fun z hz=>qe z (Metric.sphere_subset_closedBall hz)) w hw
 set w0:P:=((D - 3:O):P);have fZ:‖w0‖<=49/20:=by{simp only[w0,xj,w9];rw[abs_le];constructor <;> linarith}
 have kb:Metric.sphere w0 ρ⊆Metric.closedBall (0:P) r:=fun z hz=>by
  have hd:‖z - w0‖=ρ:=by{simpa[zH] using hz};simp only[B9,Bj];have eX:ρ+49/20<=r:=by norm_num [ρ,r]
  calc
   ‖z‖<=‖z - w0‖+‖w0‖:=by simpa using y4 (z - w0) w0
   _<=ρ+49/20:=xL hd.le fZ
   _<=r:=eX
 have hderiv_g_w0:deriv g w0=deriv Z ((D:P)+(t:P)*I)/Z ((D:P)+(t:P)*I):= by
  have pA:w0∈Metric.ball (0:P) R0:=by{simp only[Ai,Bj];exact xr fZ (by norm_num [R0])}
  have h:=bd
   (f:=fun z=>deriv Z (c+z)/Z (c+z))
   (eN.comp (Ay c |>.add za).differentiableOn
    (fun z hz=>by simpa[Ai,zH] using hz))
   pA
  have uW:c+w0=(D:P)+(t:P)*I:=by{simp only[c,w0];push_cast;ring};simpa[g,uW] using h.deriv
 have hO:DiffContOnCl P g (Metric.ball w0 ρ):= by
  have du:Metric.closedBall w0 ρ⊆Metric.ball (0:P) R0:=fun z hz=>by
   have t5:z∈Metric.closedBall (0:P) r:= by
    have hd:‖z - w0‖<=ρ:=by{simpa[zH] using hz};simp only[B9,Bj];have eX:ρ+49/20<=r:=by norm_num [ρ,r]
    calc
     ‖z‖<=‖z - w0‖+‖w0‖:=by simpa using y4 (z - w0) w0
     _<=ρ+49/20:=xL hd fZ
     _<=r:=eX
   exact Df (by norm_num [r,R0]:r<R0) t5
  exact ⟨d9.mono (yP.trans du),by rw[B0 w0 (by norm_num [ρ]:ρ≠0)];exact (d9.mono du).continuousOn⟩
 have jr:=Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
  (by norm_num [ρ]:0 < ρ) hO
  (fun z hz=>nz z (kb hz))
 rw[hderiv_g_w0] at jr
 refine jr.trans ?_
 have vm:0<=log (2+|t|):=Ah (by linarith [w3 t]);norm_num [r,R,ρ] at *;nlinarith
def aE (x:O):O:=∑n∈Icc 1 ⌊x⌋₊,vonMangoldt n*(x - n)
lemma aq:
  Integrable (fun t:O=>(1+|t|) ^ (-(3:O)/2)) volume:= by
 have qh:IntegrableOn (fun t:O=>(1+t) ^ (-(3:O)/2)) (Ioi 0) volume:= by
  have h1:=zJ (by norm_num:-(3:O)/2 < -1) (by norm_num:(0:O)<1);have l1:MeasurePreserving (fun t:O=>1+t) volume volume:=measurePreserving_add_left volume 1;have tO:(fun t:O=>1+t) ⁻¹' Ioi (1:O)=Ioi (0:O):=by{ext t;simp}
  have h2:=l1.integrableOn_comp_preimage (f:=fun u:O=>u ^ (-(3:O)/2)) (s:=Ioi (1:O))
   (Homeomorph.addLeft (1:O)).measurableEmbedding
  rw[tO] at h2;exact h2.mpr h1
 have c8:IntegrableOn (fun t:O=>(1+|t|) ^ (-(3:O)/2)) (Ioi 0) volume:=qh.congr_fun (fun t ht=>by rw[xw ht]) wW
 have oT:IntegrableOn (fun t:O=>(1+|t|) ^ (-(3:O)/2)) (Iic 0) volume:= by
  have h1:=qh.comp_neg;have ot:-Ioi (0:O)=Iio (0:O):=by{ext t;simp}
  have h2:IntegrableOn (fun t:O=>(1+|t|) ^ (-(3:O)/2)) (Iio 0) volume:= by
   rw[ot] at h1
   exact h1.congr_fun (fun t ht=>by dsimp only;rw[abs_of_neg ht]) measurableSet_Iio
  exact h2.congr_set_ae Iio_ae_eq_Iic.symm
 have pR:Iic (0:O)∪Ioi (0:O)=Set.univ:=Iic_union_Ioi;exact MeasureTheory.integrableOn_univ.mp (by rw[<-pR];exact oT.union c8)
theorem cm
  (hRH:∀s:P,0<s.re->s.re<1->riemannZeta s=0->s.re=1/2):
  ∃C_R:O,0<C_R/\∀x:O,2<=x->
   |aE x - (x - 1) ^ 2/2|<=C_R*x ^ ((31:O)/20):= by
 obtain ⟨C_L,jI,fi⟩:=b9 hRH;set L_Z:P->P:=fun s=>-(deriv Z s/Z s);have d6:∀t:O,log (2+|t|)<=2*(1+|t|) ^ ((1:O)/2):=by{intro t;have h1:0<=|t|:=w3 t;have h2:2+|t|<=exp (2*(1+|t|) ^ ((1:O)/2)):=by{set u:O:=(1+|t|) ^ ((1:O)/2);have ml:1<=u:=AG (by linarith) (by norm_num);have wu:u ^ 2=1+|t|:=by{rw[<-w6,<-xi (by linarith)];norm_num};have n7:1+2*u+(2*u) ^ 2/2<=exp (2*u):=by{have:=Real.sum_le_exp_of_nonneg (show 0<=2*u by{linarith}) 3;simpa[Ch,Nat.factorial] using this};nlinarith};exact (Real.log_le_iff_le_exp (by linarith)).mpr h2}
 have hκ_bd:∀(D t:O),11/20<=D->
   ‖aO ((D:P)+(t:P)*I)‖<=8*(1+|t|) ^ (-2:O):= by
  intro D t hσ;have h1:(11/20:O) ^ 2+t ^ 2<=‖(D:P)+(t:P)*I‖ ^ 2:=by{rw[AS,zZ];simp;nlinarith};have h2:(11/20:O) ^ 2+t ^ 2<=‖(D:P)+(t:P)*I+1‖ ^ 2:=by{rw[AS,zZ];simp;nlinarith};have jG:(1+|t|) ^ 2/8<=(11/20:O) ^ 2+t ^ 2:=by{have cI:0<=|t|:=w3 t;have eZ:|t| ^ 2=t ^ 2:=sq_abs t;nlinarith [xV (1 - |t|),xV (2 - |t|),xV (|t| - 1/2)]};have hden:(1+|t|) ^ 2/8<=‖((D:P)+(t:P)*I)*((D:P)+(t:P)*I+1)‖:=by{rw[xz];have h1':(1+|t|) ^ 2/8<=‖(D:P)+(t:P)*I‖ ^ 2:=jG.trans h1;have h2':(1+|t|) ^ 2/8<=‖(D:P)+(t:P)*I+1‖ ^ 2:=jG.trans h2;rw[<-sq_le_sq₀ (by positivity) (by positivity),zA,sq ((1+|t|) ^ 2/8)];exact mul_le_mul h1' h2' (by positivity) (xV _)};unfold aO;rw[Bt]
  rw[show (1+|t|) ^ (-2:O)=((1+|t|) ^ 2)⁻¹ by
   rw[show (-2:O)=-((2:ℕ):O) by norm_num,xu (by positivity),w6]]
  rw[show 8*((1+|t|) ^ 2)⁻¹=((1+|t|) ^ 2/8)⁻¹ by field_simp]
  exact yv (by positivity) hden
 set wS:O:=∫ t:O,(1+|t|) ^ (-(3:O)/2);set C_R:O:=(8*2*C_L*wS)/(2*pi)+1
 have vT:0<=wS:=integral_nonneg fun _=>by positivity
 refine ⟨C_R,by positivity,fun x hx=>?_⟩
 have c4:0<x:=by linarith
 have pW:∀s:P,1<s.re->L_Z s=LSeries (fun n=>(vonMangoldt n:P)) s - (s - 1)⁻¹:= by
  intro s hs
  have dj:s≠1:=fun h=>by simp[h] at hs
  have hζ0:riemannZeta s≠0:=CZ hs.le;have rO:Z=ᶠ[𝓝 s] fun z=>(z - 1)*riemannZeta z:=by{filter_upwards [A5.mem_nhds dj] with z hz;exact if_neg hz};have hdZ:deriv Z s=riemannZeta s+(s - 1)*deriv riemannZeta s:=by{rw[rO.deriv_eq];have hd1:HasDerivAt (fun z:P=>z - 1) 1 s:=(yo s).sub_const 1;have hd2:HasDerivAt riemannZeta (deriv riemannZeta s) s:=(Bk dj).hasDerivAt;simpa[Pi.mul_def] using (hd1.mul hd2).deriv};have t8:=ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs;simp only[L_Z,Z,if_neg dj,hdZ,t8];field_simp [Ce.mpr dj,hζ0];ring
 have pE:((aE x:O):P)=
   (x:P)/((2*pi:O):P) *∫ t:O,(x:P) ^ ((2:P)+(t:P)*I)*aO ((2:P)+(t:P)*I) *LSeries (fun n=>(vonMangoldt n:P)) ((2:P)+(t:P)*I):= by
  have lJ:LSeriesSummable (fun n=>(vonMangoldt n:P)) (2:P):=BN (by norm_num)
  have hκ2_int:Integrable (fun t:O=>(1+|t|) ^ (-2:O)) volume:=
   aq.mono'
    ((wX.add continuous_abs).rpow_const fun t=>Or.inl (by
     change 1+|t|≠0;linarith [w3 t])).aestronglyMeasurable
    (xc fun t=>by
     rw[xs (by positivity)]
     exact w2 (by linarith [w3 t]) (by norm_num))
  have dG:∀n:ℕ,
    ∫ t:O,(x:P) ^ ((2:P)+(t:P)*I)*aO ((2:P)+(t:P)*I) *term (fun k=>(vonMangoldt k:P)) ((2:P)+(t:P)*I) n=
    if n=0 then 0 else ((2*pi:O):P)*(vonMangoldt n:P) *((max (1 - (n:O)/x) 0:O):P):= by
   intro n;by_cases cL:n=0
   {subst cL;simp[term]}
   ·
    rw[if_neg cL];have gg:(0:O)<n:=by{exact_mod_cast xb cL};have kX:0<x/(n:O):=Do c4 gg
    have c5:∀t:O,
      (x:P) ^ ((2:P)+(t:P)*I)*aO ((2:P)+(t:P)*I) *term (fun k=>(vonMangoldt k:P)) ((2:P)+(t:P)*I) n=
      (vonMangoldt n:P) *(((x/(n:O):O):P) ^ ((2:P)+(t:P)*I)*aO ((2:P)+(t:P)*I)):= by
     intro t;rw[term,if_neg cL];set s:P:=(2:P)+(t:P)*I;have hdiv:((x/(n:O):O):P) ^ s=(x:P) ^ s/(n:P) ^ s:=by{rw[CM,Complex.div_cpow_ofReal_nonneg c4.le gg.le,y9]};rw[hdiv];ring
    simp_rw[c5]
    rw[integral_const_mul,show ((2:P))=((2:O):P) by norm_num,bR (a:=2) (by norm_num) kX,inv_div]
    push_cast;ring
  have hdom_swap:HasSum (fun n:ℕ=>∫ t:O,
    (x:P) ^ ((2:P)+(t:P)*I)*aO ((2:P)+(t:P)*I) *term (fun k=>(vonMangoldt k:P)) ((2:P)+(t:P)*I) n)
    (∫ t:O,∑' n:ℕ,(x:P) ^ ((2:P)+(t:P)*I)*aO ((2:P)+(t:P)*I) *term (fun k=>(vonMangoldt k:P)) ((2:P)+(t:P)*I) n):=
   hasSum_integral_of_dominated_convergence
    (μ:=volume)
    (bound:=fun n t=>8*x ^ 2*‖term (fun k=>(vonMangoldt k:P)) (2:P) n‖ *(1+|t|) ^ (-2:O))
    (fun n=>by
     by_cases cL:n=0;{simp[term,cL];exact BA}
     ·
      have:NeZero (x:P):=⟨xP.mpr c4.ne'⟩;have:NeZero (n:P):=⟨yY.mpr cL⟩;have es:Continuous (fun t:O=>(2:P)+(t:P)*I):=wX.add (wY.mul wX);have sO:Continuous (fun t:O=>(x:P) ^ ((2:P)+(t:P)*I)):=(An (x:P)).comp es
      have tw:Continuous (fun t:O=>aO ((2:P)+(t:P)*I)):=
       Continuous.inv₀ (es.mul (es.add wX))
        fun t=>yN (fun h=>by have:=xG Complex.re h;simp at this)
         (fun h=>by have:=xG Complex.re h;simp at this;norm_num at this)
      have mW:Continuous (fun t:O=>term (fun k=>(vonMangoldt k:P))
        ((2:P)+(t:P)*I) n):= by
       have:(fun t:O=>term (fun k=>(vonMangoldt k:P))
         ((2:P)+(t:P)*I) n)=fun t:O=>(vonMangoldt n:P) /
         (n:P) ^ ((2:P)+(t:P)*I):= by
        ext t;exact if_neg cL
       rw[this]
       exact wX.div ((An (n:P)).comp es)
        fun t=>BL.mpr (Or.inl (yY.mpr cL))
      exact ((sO.mul tw).mul mW).aestronglyMeasurable)
    (fun n=>xc fun t=>by
     rw[xz,xz];have s8:‖(x:P) ^ ((2:P)+(t:P)*I)‖=x ^ 2:=by{rw[w8 c4];simp};have hκ:‖aO ((2:P)+(t:P)*I)‖<=8*(1+|t|) ^ (-2:O):=by simpa using hκ_bd 2 t (by norm_num)
     have nh:‖term (fun k=>(vonMangoldt k:P)) ((2:P)+(t:P)*I) n‖=
       ‖term (fun k=>(vonMangoldt k:P)) (2:P) n‖:= by
      unfold term;split_ifs with cL
      {rfl}
      ·
       rw[yj,yj,show (n:P)=((n:O):P) by simp,
        w8 (by positivity),
        w8 (by positivity)]
       simp
     rw[s8,nh]
     calc
      x ^ 2*‖aO ((2:P)+(t:P)*I)‖ *
        ‖term (fun k=>(vonMangoldt k:P)) (2:P) n‖
       <=x ^ 2*(8*(1+|t|) ^ (-2:O)) *‖term (fun k=>(vonMangoldt k:P)) (2:P) n‖:=by gcongr
      _=_:=by ring)
    (xc fun t=>(lJ.norm.mul_left (8*x ^ 2)).mul_right _)
    ((hκ2_int.const_mul (8*x ^ 2 *∑' n,‖term (fun k=>(vonMangoldt k:P)) (2:P) n‖)).congr
     (xc fun t=>by
      dsimp only;rw[xW,<-Av,<-tsum_mul_left]
      exact xD fun n=>by ring))
    (xc fun t=>by
     have p0:LSeriesSummable (fun k=>(vonMangoldt k:P)) ((2:P)+(t:P)*I):=BN (by simp);rw[tsum_mul_left]
     exact p0.hasSum.mul_left _)
  have g7:∑' n:ℕ,(if n=0 then (0:P) else ((2*pi:O):P) *
    (vonMangoldt n:P)*((max (1 - (n:O)/x) 0:O):P))=
    ((2*pi:O):P)*(((aE x/x:O):P)):= by
   rw[zW (s:=Icc 1 ⌊x⌋₊) fun n hn=>by
    by_cases h0:n=0;{simp[h0]}
    ·
     rw[if_neg h0];have eb:x<(n:O):=by{have:⌊x⌋₊ < n:=by{simp only[xI,not_and,not_le] at hn;exact hn (xb h0)};exact x6 (EA x) (by exact_mod_cast this)};have ti:max (1 - (n:O)/x) 0=0:=zv (by linarith [(one_lt_div c4).mpr eb])
     simp[ti]]
   unfold aE;push_cast;rw[sum_div,yX]
   refine xv rfl fun n hn=>?_
   have h0:n≠0:=by{have:=(xI.mp hn).1;omega};have cZ:(n:O)<=x:=(zr c4.le).mp (xI.mp hn).2;rw[if_neg h0,zK (Bv.mpr ((A8 c4).mpr cZ))];push_cast;field_simp [c4.ne']
  have mO:=hdom_swap.congr_fun (fun n=>(dG n).symm);have gO:=mO.tsum_eq.symm.trans g7
  have jZ:∀t:O,(∑' n:ℕ,(x:P) ^ ((2:P)+(t:P)*I)*aO ((2:P)+(t:P)*I) *
     term (fun k=>(vonMangoldt k:P)) ((2:P)+(t:P)*I) n)=
    (x:P) ^ ((2:P)+(t:P)*I)*aO ((2:P)+(t:P)*I) *LSeries (fun k=>(vonMangoldt k:P)) ((2:P)+(t:P)*I):=fun _=>
   tsum_mul_left
  simp_rw[jZ] at gO;rw[gO];push_cast;field_simp [wZ.ne',c4.ne']
 have kQ:(x:P)/((2*pi:O):P) *
   ∫ t:O,(x:P) ^ ((2:P)+(t:P)*I)*aO ((2:P)+(t:P)*I)/((1:P)+(t:P)*I)=
   (((x - 1) ^ 2/2:O):P):= by
  have di:∀t:O,
    (x:P) ^ ((2:P)+(t:P)*I)*aO ((2:P)+(t:P)*I)/((1:P)+(t:P)*I)=
    ((x:P)/2)*((x:P) ^ ((1:P)+(t:P)*I)*aO ((1:P)+(t:P)*I)) -
    ((1:P)/2)*((x:P) ^ ((2:P)+(t:P)*I)*aO ((2:P)+(t:P)*I)):= by
   intro t;set s:P:=(2:P)+(t:P)*I
   have dR:s≠0:=fun h=>by have:=xG Complex.re h;simp[s] at this
   have dj:s - 1≠0:=fun h=>by have:=xG Complex.re h;simp[s] at this;norm_num at this
   have kt:s+1≠0:=fun h=>by have:=xG Complex.re h;simp[s] at this;norm_num at this
   have gS:(x:P) ^ s=(x:P)*(x:P) ^ (s - 1):= by
    conv_lhs=>rw[show s=1+(s - 1) by ring]
    rw[zs _ _ (xP.mpr c4.ne'),AI]
   have tW:(1:P)+(t:P)*I=s - 1:=by{simp[s];ring};rw[tW];unfold aO;rw[gS];field_simp [dR,dj,kt];ring
  have i9:Integrable (fun t:O=>(x:P) ^ ((1:P)+(t:P)*I)*aO ((1:P)+(t:P)*I)) volume:= by
   refine (aq.const_mul (8*x)).mono' ?_ ?_
   ·
    have:NeZero (x:P):=⟨xP.mpr c4.ne'⟩
    exact (((An (x:P)).comp (wX.add (wY.mul wX))).mul
     (Continuous.inv₀ ((wX.add (wY.mul wX)).mul
      ((wX.add (wY.mul wX)).add wX))
      fun t=>yN (fun h=>by have:=xG Complex.re h;simp at this)
       (fun h=>by have:=xG Complex.re h;simp at this))).aestronglyMeasurable
   ·
    refine xc fun t=>?_
    rw[xz,w8 c4];simp;have h1:=hκ_bd 1 t (by norm_num);simp only[Complex.ofReal_one] at h1;have h2:(1+|t|) ^ (-2:O)<=(1+|t|) ^ (-(3:O)/2):=w2 (by linarith [w3 t]) (by norm_num)
    calc
     x*‖aO (1+(t:P)*I)‖<=x*(8*(1+|t|) ^ (-2:O)):=by gcongr
     _<=8*x*(1+|t|) ^ (-(3:O)/2):=by nlinarith
  have iH:Integrable (fun t:O=>(x:P) ^ ((2:P)+(t:P)*I)*aO ((2:P)+(t:P)*I)) volume:= by
   refine (aq.const_mul (8*x ^ 2)).mono' ?_ ?_
   ·
    have:NeZero (x:P):=⟨xP.mpr c4.ne'⟩
    exact (((An (x:P)).comp (wX.add (wY.mul wX))).mul
     (Continuous.inv₀ ((wX.add (wY.mul wX)).mul
      ((wX.add (wY.mul wX)).add wX))
      fun t=>yN (fun h=>by have:=xG Complex.re h;simp at this)
       (fun h=>by have:=xG Complex.re h;simp at this;norm_num at this))).aestronglyMeasurable
   ·
    refine xc fun t=>?_
    rw[xz,w8 c4];simp;have h1:=hκ_bd 2 t (by norm_num);simp only[zg] at h1;have h2:(1+|t|) ^ (-2:O)<=(1+|t|) ^ (-(3:O)/2):=w2 (by linarith [w3 t]) (by norm_num)
    calc
     x ^ 2*‖aO (2+(t:P)*I)‖<=x ^ 2*(8*(1+|t|) ^ (-2:O)):=by gcongr
     _<=8*x ^ 2*(1+|t|) ^ (-(3:O)/2):=by nlinarith [xV x]
  simp_rw[di];rw[integral_sub (i9.const_mul _) (iH.const_mul _),integral_const_mul,integral_const_mul];have eR:=bR (a:=1) z9 (by linarith:0<x);have ea:=bR (a:=2) (by norm_num) (by linarith:0<x);have mK:max (1 - x⁻¹) 0=1 - x⁻¹:=zK (Bv.mpr (zc (by linarith)));rw[mK] at eR ea;simp only[Complex.ofReal_one,zg] at eR ea;rw[eR,ea];push_cast;field_simp [wZ.ne',c4.ne']
 set f:P->P:=fun s=>(x:P) ^ s*aO s*L_Z s
 have gL:DifferentiableOn P f {s:P | 11/20<=s.re}:= by
  intro s hs;have c0:1/2<s.re:=by{change 11/20<=s.re at hs;linarith}
  have dR:s≠0:=fun h=>by simp[h] at c0;norm_num at c0
  have dj:s+1≠0:=fun h=>by have:=xG Complex.re h;simp at this;linarith
  have vt:Z s≠0:=bj hRH c0;have hd1:DifferentiableAt P (fun z:P=>(x:P) ^ z) s:=yn.const_cpow (Or.inl (xP.mpr c4.ne'));have hd2:DifferentiableAt P aO s:=(yn.mul (yn.add_const (1:P))).inv (yN dR dj);have hd3:DifferentiableAt P L_Z s:=((a7.deriv.differentiableAt).div a7.differentiableAt vt).neg;exact ((hd1.mul hd2).mul hd3).differentiableWithinAt
 have dA:∫ t:O,f ((2:P)+(t:P)*I)=∫ t:O,f (((11/20:O):P)+(t:P)*I):= by
  have dK:ContinuousOn f {s:P | 11/20<=s.re}:=gL.continuousOn
  have iH:Integrable (fun t:O=>f ((2:P)+(t:P)*I)) volume:= by
   refine (aq.const_mul (16*C_L*x ^ 2)).mono' ?_ ?_
   ·
    exact (dK.comp_continuous (wX.add (wY.mul wX))
     fun t=>by change (11/20:O)<=((2:P)+(t:P)*I).re;simp;norm_num).aestronglyMeasurable
   ·
    refine xc fun t=>?_
    simp only[f,L_Z,xz,AL,w8 c4];simp;have h1:=hκ_bd 2 t (by norm_num);simp only[zg] at h1;have h2:=(fi 2 t (by norm_num) (by norm_num)).trans (mul_le_mul_of_nonneg_left (d6 t) jI.le);simp only[zg] at h2;rw[<-yj]
    calc
     x ^ 2*‖aO (2+(t:P)*I)‖*‖deriv Z (2+(t:P)*I)/Z (2+(t:P)*I)‖ <=x ^ 2*(8*(1+|t|) ^ (-2:O))*(C_L*(2*(1+|t|) ^ ((1:O)/2))):=by gcongr
     _=16*C_L*x ^ 2*((1+|t|) ^ (-2:O)*(1+|t|) ^ ((1:O)/2)):=by ring
     _=16*C_L*x ^ 2*(1+|t|) ^ (-(3:O)/2):=by{rw[<-xd (by positivity)];congr 2;norm_num}
  have u2:Integrable (fun t:O=>f (((11/20:O):P)+(t:P)*I)) volume:= by
   refine (aq.const_mul (16*C_L*x ^ ((11:O)/20))).mono' ?_ ?_
   ·
    exact (dK.comp_continuous (wX.add (wY.mul wX))
     fun t=>by change (11/20:O)<=(((11/20:O):P)+(t:P)*I).re;simp).aestronglyMeasurable
   ·
    refine xc fun t=>?_
    simp only[f,L_Z,xz,AL,w8 c4];simp;have h1:=hκ_bd (11/20) t le_rfl;have h2:=(fi (11/20) t le_rfl (by norm_num)).trans (mul_le_mul_of_nonneg_left (d6 t) jI.le);rw[<-yj];push_cast at h1 h2 ⊢
    calc
     x ^ ((11:O)/20)*‖aO (11/20+(t:P)*I)‖ *
       ‖deriv Z (11/20+(t:P)*I)/Z (11/20+(t:P)*I)‖
      <=x ^ ((11:O)/20)*(8*(1+|t|) ^ (-2:O))*(C_L*(2*(1+|t|) ^ ((1:O)/2))):=by gcongr
     _=16*C_L*x ^ ((11:O)/20)*((1+|t|) ^ (-2:O)*(1+|t|) ^ ((1:O)/2)):=by ring
     _=16*C_L*x ^ ((11:O)/20)*(1+|t|) ^ (-(3:O)/2):=by{rw[<-xd (by positivity)];congr 2;norm_num}
  have rs:∀T:O,1<T->
    (∫ t in (-T)..T,f ((2:P)+(t:P)*I)) -
    (∫ t in (-T)..T,f (((11/20:O):P)+(t:P)*I))=
    (-I)*((∫ D in (11/20:O)..2,f ((D:P)+(T:P)*I)) -
     (∫ D in (11/20:O)..2,f ((D:P)+((-T:O):P)*I))):= by
   intro T hT
   have h0:=yJ f
    (((11/20:O):P)+((-T:O):P)*I) ((2:P)+(T:P)*I)
    (gL.mono fun s hs=>by
     simp only[Ax,yM,
      zy,AE,AF,yz,
      zk,A9] at hs
     change 11/20<=s.re;have uQ:(11/20:O)<=min (11/20) 2:=by norm_num
     linarith [hs.1.1,uQ])
   simp only[Ax,yM,zy,AE,AF,
    yz,sub_zero,zk,Ck,DA,yK,add_zero,
    zero_add,A9,BQ,zX,zg] at h0
   have h1:I*(∫ t in (-T)..T,f ((2:P)+(t:P)*I)) -
     I*(∫ t in (-T)..T,f (((11/20:O):P)+(t:P)*I))=
     (∫ D in (11/20:O)..2,f ((D:P)+(T:P)*I)) -
     (∫ D in (11/20:O)..2,f ((D:P)+((-T:O):P)*I)):= by
    simp only[By] at h0 ⊢;linear_combination h0
   have:=xG (fun z:P=>-I*z) h1;simpa only[<-xW,neg_mul,Complex.I_mul_I,neg_neg,ya,BW] using this
  have vF:Tendsto (fun T:O=>
    (-I)*((∫ D in (11/20:O)..2,f ((D:P)+(T:P)*I)) -
     (∫ D in (11/20:O)..2,f ((D:P)+((-T:O):P)*I)))) atTop (𝓝 0):= by
   have gP:Tendsto (fun T:O=>64*C_L*x ^ 2*T ^ (-(3:O)/2)) atTop (𝓝 0):= by
    have h1:=(yT (x:=(64*C_L*x ^ 2:O))).mul
     (Ea (by norm_num:(0:O)<3/2))
    simpa only[yz,neg_div] using h1
   refine zT.mpr (squeeze_zero'
    (xc fun _=>xM _) ?_ gP)
   filter_upwards [z5 (1:O)] with T hT
   have m3:∀sgn:O,|sgn|=1->
     ‖∫ D in (11/20:O)..2,f ((D:P)+((sgn*T:O):P)*I)‖<=32*C_L*x ^ 2*T ^ (-(3:O)/2):= by
    intro sgn f7
    calc
     _<=∫ D in (11/20:O)..2,‖f ((D:P)+((sgn*T:O):P)*I)‖:=intervalIntegral.norm_integral_le_integral_norm (by norm_num)
     _<=∫ _ in (11/20:O)..2,16*C_L*x ^ 2*T ^ (-(3:O)/2):= by
      refine intervalIntegral.integral_mono_on (by norm_num) ?_ yD fun D hσ=>?_
      ·
       exact (dK.comp (wY.add wX).continuousOn
        fun D hσ=>by
         change 11/20<=((D:P)+((sgn*T:O):P)*I).re;simp only[Ax,yM,zy,AE,AF,yz,zk];rw[yG (by norm_num:(11/20:O)<=2)] at hσ
         linarith only[hσ.1]).norm.intervalIntegrable
      ·
       simp only[f,L_Z,xz,AL,w8 c4];simp;have tM:x ^ D<=x ^ 2:=by{rw[<-w6 x 2];exact w2 (by linarith) hσ.2};have h1:=hκ_bd D (sgn*T) hσ.1
       have h2:=(fi D (sgn*T) hσ.1 (by linarith [hσ.2])).trans
        (mul_le_mul_of_nonneg_left (d6 (sgn*T)) jI.le)
       have pB:|sgn*T|=T:=by{rw[xt,f7,ya,xw (by linarith)]};rw[pB] at h1 h2;have uB:(1+T) ^ (-(3:O)/2)<=T ^ (-(3:O)/2):=xn (by linarith) (by linarith) (by norm_num);rw[<-yj,<-zu]
       calc
        x ^ D*‖aO ((D:P)+((sgn*T:O):P)*I)‖ *
          ‖deriv Z ((D:P)+((sgn*T:O):P)*I)/Z ((D:P)+((sgn*T:O):P)*I)‖
         <=x ^ 2*(8*(1+T) ^ (-2:O))*(C_L*(2*(1+T) ^ ((1:O)/2))):=by gcongr
        _=16*C_L*x ^ 2*((1+T) ^ (-2:O)*(1+T) ^ ((1:O)/2)):=by ring
        _=16*C_L*x ^ 2*(1+T) ^ (-(3:O)/2):=by{rw[<-xd (by linarith)];congr 2;norm_num}
        _<=16*C_L*x ^ 2*T ^ (-(3:O)/2):=by gcongr
     _=(2 - 11/20:O)*(16*C_L*x ^ 2*T ^ (-(3:O)/2)):=by simp;ring
     _<=32*C_L*x ^ 2*T ^ (-(3:O)/2):= by
      have:0<=C_L*x ^ 2*T ^ (-(3:O)/2):=by positivity
      nlinarith
   rw[xz,AL,Dz,ya]
   calc
    _<=‖∫ D in (11/20:O)..2,f ((D:P)+(T:P)*I)‖+‖∫ D in (11/20:O)..2,f ((D:P)+((-T:O):P)*I)‖:=zY _ _
    _<=32*C_L*x ^ 2*T ^ (-(3:O)/2)+32*C_L*x ^ 2*T ^ (-(3:O)/2):=by{have h1:=m3 1 (by norm_num);have h2:=m3 (-1) (by norm_num);simp only[ya,C9] at h1 h2;linarith}
    _=64*C_L*x ^ 2*T ^ (-(3:O)/2):=by ring
  have cV:Tendsto (fun T:O=>∫ t in (-T)..T,f ((2:P)+(t:P)*I)) atTop
    (𝓝 (∫ t:O,f ((2:P)+(t:P)*I))):=
   A1 iH BR Bu
  have t0:Tendsto (fun T:O=>∫ t in (-T)..T,f (((11/20:O):P)+(t:P)*I)) atTop
    (𝓝 (∫ t:O,f (((11/20:O):P)+(t:P)*I))):=
   A1 u2 BR Bu
  have hdiff0:=z4 (cV.sub t0) (vF.congr' (by
   filter_upwards [z5 (1:O)] with T hT;exact (rs T hT).symm))
  exact Er.mp hdiff0
 have hdiff_eq:((aE x - (x - 1) ^ 2/2:O):P)=
   (x:P)/((2*pi:O):P) * ∫ t:O,f (((11/20:O):P)+(t:P)*I):= by
  have mb:∫ t:O,(x:P) ^ ((2:P)+(t:P)*I)*aO ((2:P)+(t:P)*I) *
     LSeries (fun n=>(vonMangoldt n:P)) ((2:P)+(t:P)*I)=
    (∫ t:O,f ((2:P)+(t:P)*I))+
    (∫ t:O,(x:P) ^ ((2:P)+(t:P)*I)*aO ((2:P)+(t:P)*I)/((1:P)+(t:P)*I)):= by
   have un:Integrable (fun t:O=>f ((2:P)+(t:P)*I)) volume:= by
    refine (aq.const_mul (16*C_L*x ^ 2)).mono' ?_ ?_
    ·
     exact (gL.continuousOn.comp_continuous (wX.add (wY.mul wX))
      fun t=>by change (11/20:O)<=((2:P)+(t:P)*I).re;simp;norm_num).aestronglyMeasurable
    ·
     refine xc fun t=>?_
     simp only[f,L_Z,xz,AL,w8 c4];simp;have h1:=hκ_bd 2 t (by norm_num);simp only[zg] at h1;have h2:=(fi 2 t (by norm_num) (by norm_num)).trans (mul_le_mul_of_nonneg_left (d6 t) jI.le);simp only[zg] at h2;rw[<-yj]
     calc
      x ^ 2*‖aO (2+(t:P)*I)‖*‖deriv Z (2+(t:P)*I)/Z (2+(t:P)*I)‖ <=x ^ 2*(8*(1+|t|) ^ (-2:O))*(C_L*(2*(1+|t|) ^ ((1:O)/2))):=by gcongr
      _=16*C_L*x ^ 2*((1+|t|) ^ (-2:O)*(1+|t|) ^ ((1:O)/2)):=by ring
      _=16*C_L*x ^ 2*(1+|t|) ^ (-(3:O)/2):=by{rw[<-xd (by positivity)];congr 2;norm_num}
   have tz:Integrable (fun t:O=>(x:P) ^ ((2:P)+(t:P)*I)*aO ((2:P)+(t:P)*I) /
     ((1:P)+(t:P)*I)) volume:= by
    refine (aq.const_mul (8*x ^ 2)).mono' ?_ ?_
    ·
     have:NeZero (x:P):=⟨xP.mpr c4.ne'⟩
     exact ((((An (x:P)).comp (wX.add (wY.mul wX))).mul
      (Continuous.inv₀ ((wX.add (wY.mul wX)).mul
       ((wX.add (wY.mul wX)).add wX))
       fun t=>yN (fun h=>by have:=xG Complex.re h;simp at this)
        (fun h=>by have:=xG Complex.re h;simp at this;norm_num at this))).div
      (wX.add (wY.mul wX))
      fun t=>fun h=>by have:=xG Complex.re h;simp at this).aestronglyMeasurable
    ·
     refine xc fun t=>?_
     rw[yj,xz,w8 c4];simp;have h1:=hκ_bd 2 t (by norm_num);simp only[zg] at h1;have hden1:1<=‖(1:P)+(t:P)*I‖:=by{have:=xB ((1:P)+(t:P)*I);simp at this;exact this};have h2:(1+|t|) ^ (-2:O)<=(1+|t|) ^ (-(3:O)/2):=w2 (by linarith [w3 t]) (by norm_num)
     calc
      x ^ 2*‖aO (2+(t:P)*I)‖/‖(1:P)+(t:P)*I‖ <=x ^ 2*(8*(1+|t|) ^ (-2:O))/1:=by gcongr
      _<=8*x ^ 2*(1+|t|) ^ (-(3:O)/2):=by nlinarith [xV x]
   rw[<-integral_add un tz]
   refine integral_congr_ae (xc fun t=>?_)
   have h:=pW ((2:P)+(t:P)*I) (by simp);have rV:(2:P)+(t:P)*I - 1=(1:P)+(t:P)*I:=by{ring};rw[rV] at h;simp only[f];rw[h];ring
  rw[show ((aE x - (x - 1) ^ 2/2:O):P)=
    ((aE x:O):P) - (((x - 1) ^ 2/2:O):P) by push_cast;rfl,
   pE,mb,mul_add,kQ,dA];ring
 calc
  |aE x - (x - 1) ^ 2/2| =‖((aE x - (x - 1) ^ 2/2:O):P)‖:=by rw[xj,w9]
  _=(x/(2*pi))*‖∫ t:O,f (((11/20:O):P)+(t:P)*I)‖:=by rw[hdiff_eq,xz,yj,xj,xj,xs c4.le,xs (by positivity)]
  _<=(x/(2*pi)) * ∫ t:O,‖f (((11/20:O):P)+(t:P)*I)‖:=by{gcongr;exact norm_integral_le_integral_norm _}
  _<=(x/(2*pi)) * ∫ t:O,16*C_L*x ^ ((11:O)/20)*(1+|t|) ^ (-(3:O)/2):= by
   refine mul_le_mul_of_nonneg_left ?_ (by positivity)
   refine BT (xc fun _=>xM _)
    (aq.const_mul _) (xc fun t=>?_)
   simp only[f,L_Z,xz,AL,w8 c4];simp;have h1:=hκ_bd (11/20) t le_rfl;have h2:=(fi (11/20) t le_rfl (by norm_num)).trans (mul_le_mul_of_nonneg_left (d6 t) jI.le);rw[<-yj];push_cast at h1 h2 ⊢
   calc
    x ^ ((11:O)/20)*‖aO (11/20+(t:P)*I)‖ *
      ‖deriv Z (11/20+(t:P)*I)/Z (11/20+(t:P)*I)‖
     <=x ^ ((11:O)/20)*(8*(1+|t|) ^ (-2:O))*(C_L*(2*(1+|t|) ^ ((1:O)/2))):=by gcongr
    _=16*C_L*x ^ ((11:O)/20)*((1+|t|) ^ (-2:O)*(1+|t|) ^ ((1:O)/2)):=by ring
    _=16*C_L*x ^ ((11:O)/20)*(1+|t|) ^ (-(3:O)/2):=by{rw[<-xd (by positivity)];congr 2;norm_num}
  _=((8*2*C_L*wS)/(2*pi))*x ^ ((31:O)/20):= by
   rw[integral_const_mul]
   have gS:x*x ^ ((11:O)/20)=x ^ ((31:O)/20):= by
    conv_lhs=>arg 1;rw[<-xE x]
    rw[<-xd c4];norm_num
   simp only[wS];rw[show x/(2*pi)*(16*C_L*x ^ ((11:O)/20) * ∫ t:O,(1+|t|) ^ (-(3:O)/2))=((8*2*C_L * ∫ t:O,(1+|t|) ^ (-(3:O)/2))/(2*pi))*(x*x ^ ((11:O)/20)) by ring,gS]
  _<=C_R*x ^ ((31:O)/20):=by gcongr;simp[C_R]
set_option maxHeartbeats 800000 in
theorem bW
  (hRH:∀s:P,0<s.re->s.re<1->riemannZeta s=0->s.re=1/2):
  ∃X0:O,16<=X0/\∀x:O,X0<=x->
   x ^ ((4:O)/5)/(32*log x)<=
    (((Icc 1 ⌊x+x ^ ((4:O)/5)⌋₊).filter
     (fun p:ℕ=>p.Prime/\x<(p:O))).card:O):= by
 obtain ⟨C_R,wv,ki⟩:=cm hRH;set X1:O:=(128*C_R+1) ^ (20:ℕ);set X2:O:=(1280:O) ^ (20:ℕ);set X0:O:=max 16 (max X1 X2)
 refine ⟨X0,x5 _ _,fun x hx=>?_⟩
 have nY:16<=x:=(x5 _ _).trans hx;have gc:(128*C_R+1) ^ (20:ℕ)<=x:=((x5 _ _).trans (xK _ _)).trans hx;have mJ:(1280:O) ^ (20:ℕ)<=x:=((xK _ _).trans (xK _ _)).trans hx;have c4:0<x:=by{linarith};have vX:0<log x:=yS (by linarith);set h:O:=x ^ ((4:O)/5)/2;set m:O:=x+h;have nq:0<h:=by positivity
 have uC:2*h<=x:= by
  rw[show 2*h=x ^ ((4:O)/5) by simp only[h];ring]
  conv_rhs=>rw[<-xE x]
  exact w2 (by linarith) (by norm_num)
 have oV:m - h=x:=by{ring};have sv:m+h=x+x ^ ((4:O)/5):=by{simp[m,h];ring}
 have hdiff2:aE (m+h) - 2*aE m+aE (m - h)=
   ∑n∈Icc 1 ⌊m+h⌋₊,vonMangoldt n*max (h - |(n:O) - m|) 0:= by
  have mV:∀y:O,0<=y->y<=m+h->
    aE y=∑n∈Icc 1 ⌊m+h⌋₊,vonMangoldt n*max (y - (n:O)) 0:= by
   intro y jC hy;unfold aE;rw[<-At (Finset.Icc_subset_Icc_right (Nat.floor_mono hy))]
   ·
    refine xv rfl fun n hn=>?_
    have cZ:(n:O)<=y:=(zr jC).mp (xI.mp hn).2;rw[zK (Bv.mpr cZ)]
   {intro n hn dd;have eb:⌊y⌋₊ < n:=by{simp only[xI,not_and,not_le] at hn dd;exact dd hn.1};have:y<(n:O):=x6 (EA y) (by exact_mod_cast eb);simp[zv (by linarith:y - (n:O)<=0)]}
  rw[mV (m+h) (by linarith) le_rfl,mV m (by linarith) (by linarith),mV (m - h) (by linarith) (by linarith),yX,<-yh,<-yB]
  refine xv rfl fun n _=>?_
  have rT:max (m+h - (n:O)) 0 - 2*max (m - (n:O)) 0+max (m - h - (n:O)) 0=
    max (h - |(n:O) - m|) 0:= by
   by_cases h1:(n:O)<=m - h;{rw[BI (by linarith),zK (by linarith),zK (by linarith),zK (by linarith),zv (by linarith)];ring};{by_cases h2:(n:O)<=m;{rw[BI (by linarith),zK (by linarith),zK (by linarith),zv (by linarith),zK (by linarith)];ring};{by_cases h3:(n:O)<=m+h;{rw[xw (by linarith),zK (by linarith),zv (by linarith),zv (by linarith),zK (by linarith)];ring};{rw[xw (by linarith),zv (by linarith),zv (by linarith),zv (by linarith),zv (by linarith)];ring}}}
  have lg:vonMangoldt n*max (m+h - (n:O)) 0 -
   2*(vonMangoldt n*max (m - (n:O)) 0)+
   vonMangoldt n*max (m - h - (n:O)) 0=
   vonMangoldt n*(max (m+h - (n:O)) 0 - 2*max (m - (n:O)) 0+max (m - h - (n:O)) 0):=by ring
  rw[lg,rT]
 have qL:(m+h - 1) ^ 2/2 - 2*((m - 1) ^ 2/2)+(m - h - 1) ^ 2/2=h ^ 2:=by ring
 have s7:|aE (m+h) - 2*aE m+aE (m - h) - h ^ 2|<=h ^ 2/2:= by
  have h1:=ki (m+h) (by simp only[m];linarith only[nY,nq]);have h2:=ki m (by simp only[m];linarith only[nY,nq]);have h3:=ki (m - h) (by rw[oV];linarith only[nY])
  have pt:∀y:O,0<=y->y<=2*x->y ^ ((31:O)/20)<=4*x ^ ((31:O)/20):=fun y jC hy=>by
   calc
    y ^ ((31:O)/20)<=(2*x) ^ ((31:O)/20):=x3 jC hy (by norm_num)
    _=(2:O) ^ ((31:O)/20)*x ^ ((31:O)/20):=yp (by norm_num) c4.le
    _<=4*x ^ ((31:O)/20):= by
     gcongr
     calc
      (2:O) ^ ((31:O)/20)<=(2:O) ^ (2:O):=w2 (by norm_num) (by norm_num)
      _=4:=by norm_num
  have fe:|aE (m+h) - 2*aE m+aE (m - h) - h ^ 2|<=
    16*C_R*x ^ ((31:O)/20):= by
   rw[<-qL]
   have ha:|(aE (m+h) - (m+h - 1) ^ 2/2) - 2*(aE m - (m - 1) ^ 2/2)+
     (aE (m - h) - (m - h - 1) ^ 2/2)|<=
     |aE (m+h) - (m+h - 1) ^ 2/2|+2 * |aE m - (m - 1) ^ 2/2|+
     |aE (m - h) - (m - h - 1) ^ 2/2|:= by
    calc
     _<=|(aE (m+h) - (m+h - 1) ^ 2/2) - 2*(aE m - (m - 1) ^ 2/2)|+_:=Au _ _
     _<=(|_|+|2*(aE m - (m - 1) ^ 2/2)|)+_:=by gcongr;exact BY _ _
     _=_:=by rw[xt,xw (by norm_num:(0:O)<2)]
   have cK:aE (m+h) - 2*aE m+aE (m - h) -
    ((m+h - 1) ^ 2/2 - 2*((m - 1) ^ 2/2)+(m - h - 1) ^ 2/2)=
    (aE (m+h) - (m+h - 1) ^ 2/2) - 2*(aE m - (m - 1) ^ 2/2)+
    (aE (m - h) - (m - h - 1) ^ 2/2):=by ring
   rw[cK];have hx1':=pt (m+h) (by simp only[m];linarith) (by simp only[m];linarith);have hx2':=pt m (by simp only[m];linarith) (by simp only[m];linarith);have hx3':=pt (m - h) (by rw[oV];linarith) (by rw[oV];linarith);have uX:C_R*(m+h) ^ ((31:O)/20)<=4*C_R*x ^ ((31:O)/20):=by{nlinarith};have uT:C_R*m ^ ((31:O)/20)<=4*C_R*x ^ ((31:O)/20):=by{nlinarith};have u9:C_R*(m - h) ^ ((31:O)/20)<=4*C_R*x ^ ((31:O)/20):=by{nlinarith};linarith [ha,h1,h2,h3,uX,uT,u9]
  have fW:16*C_R*x ^ ((31:O)/20)<=h ^ 2/2:= by
   have v7:h ^ 2/2=x ^ ((8:O)/5)/8:=by{simp only[h,BX,<-w6 (x ^ ((4:O)/5)) 2,<-xi c4.le];norm_num;ring};have di:x ^ ((8:O)/5)=x ^ ((1:O)/20)*x ^ ((31:O)/20):=by{rw[<-xd c4];norm_num}
   have uh:128*C_R<=x ^ ((1:O)/20):= by
    have h1':128*C_R+1<=x ^ ((1:O)/20):= by
     calc
      128*C_R+1=((128*C_R+1) ^ (20:ℕ)) ^ ((1:O)/20):=by{rw[<-w6,<-xi (by positivity)];norm_num}
      _<=x ^ ((1:O)/20):=x3 (by positivity) gc (by norm_num)
    linarith
   rw[v7,di];have uu:0<=x ^ ((31:O)/20):=(xg c4 _).le
   calc
    16*C_R*x ^ ((31:O)/20) =((128*C_R)*x ^ ((31:O)/20))/8:=by ring
    _<=(x ^ ((1:O)/20)*x ^ ((31:O)/20))/8:=xx (xa uh uu) (by norm_num)
  exact fe.trans fW
 have iT:x ^ ((4:O)/5)/8<=
   ∑n∈(Icc 1 ⌊m+h⌋₊).filter (fun n:ℕ=>x<(n:O)),vonMangoldt n:= by
  have kp:h ^ 2/2<=∑n∈Icc 1 ⌊m+h⌋₊,
    vonMangoldt n*max (h - |(n:O) - m|) 0:= by
   have:=(abs_le.mp s7).1;rw[hdiff2] at this;linarith
  have nD:∑n∈Icc 1 ⌊m+h⌋₊,
    vonMangoldt n*max (h - |(n:O) - m|) 0<=
    h *∑n∈(Icc 1 ⌊m+h⌋₊).filter (fun n:ℕ=>x<(n:O)),vonMangoldt n:= by
   rw[yX,BG]
   refine yb fun n _=>?_
   split_ifs with eb
   ·
    rw[zF]
    exact xa (max_le (sub_le_self h (w3 ((n:O) - m))) nq.le)
     AJ
   ·
    have d5:max (h - |(n:O) - m|) 0=0:=zv (by
     rw[BI (by simp only[m];linarith only[eb,nq]:(n:O) - m<=0)]
     simp only[m];linarith only[eb])
    rw[d5,yz]
  have h2:h/2<=∑n∈(Icc 1 ⌊m+h⌋₊).filter (fun n:ℕ=>x<(n:O)),vonMangoldt n:=by{nlinarith only[kp,nD,nq]};have qP:h/2=x ^ ((4:O)/5)/4:=by{simp only[h];ring};linarith only[h2,qP,xg c4 ((4:O)/5)]
 have pm:∑n∈(Icc 1 ⌊m+h⌋₊).filter (fun n:ℕ=>x<(n:O)/\¬ n.Prime),
   vonMangoldt n<=x ^ ((4:O)/5)/16:= by
  have du:∑n∈(Icc 1 ⌊m+h⌋₊).filter (fun n:ℕ=>x<(n:O)/\¬ n.Prime),
    vonMangoldt n<=
    ∑_p∈(Icc 1 ⌊sqrt (2*x)⌋₊).filter Nat.Prime,log (2*x):= by
   have up:∑n∈(Icc 1 ⌊m+h⌋₊).filter (fun n:ℕ=>x<(n:O)/\¬ n.Prime/\IsPrimePow n),
     vonMangoldt n<=
     ∑_p∈(Icc 1 ⌊sqrt (2*x)⌋₊).filter Nat.Prime,log (2*x):= by
    rw[<-A6 (g:=Nat.minFac)
     (t:=(Icc 1 ⌊sqrt (2*x)⌋₊).filter Nat.Prime) (fun n hn=>by
      have hn':(1<=n/\n<=⌊m+h⌋₊)/\x<(n:O)/\¬ n.Prime/\IsPrimePow n:=by{simpa[xe,xI] using hn};obtain ⟨⟨cR,ur⟩,_,dP,eD⟩:=hn';obtain ⟨p,k,hp,hk,rfl⟩:=(zP n).mp eD;have pq:2<=k:=by{by_contra hh;have d7:k=1:=by{omega};rw[d7,BD] at dP;exact dP hp};have gG:(p ^ k).minFac=p:=by{have cQ:=BP (zE (zw hp.one_lt (by omega:k≠0)));exact (yI cQ hp).mp (cQ.dvd_of_dvd_pow (Cj _))};rw[gG,xe,xI]
      refine ⟨⟨hp.pos,(zr (Real.sqrt_nonneg _)).mpr ?_⟩,hp⟩
      have oY:(p:O) ^ 2<=2*x:= by
       calc
        (p:O) ^ 2<=((p ^ k:ℕ):O):=by exact_mod_cast (by simpa using Cn hp.pos pq)
        _<=m+h:=(zr (by simp only[m];linarith)).mp ur
        _<=2*x:=by simp only[m];linarith
      exact (Real.le_sqrt (by positivity) (by positivity)).mpr oY)]
    refine yb fun p hp=>?_
    have cQ:p.Prime:=(xe.mp hp).2;have fM:0<log p:=yS (by exact_mod_cast cQ.one_lt);set S_p:Finset ℕ:=((Icc 1 ⌊m+h⌋₊).filter (fun n:ℕ=>x<(n:O)/\¬ n.Prime/\IsPrimePow n)).filter (fun n:ℕ=>n.minFac=p)
    have l5:(S_p.card:O)*log p<=log (2*x):= by
     have eM:∀n∈S_p,2<=n.factorization p/\n=p ^ (n.factorization p)/\(n:O)<=2*x:=by{intro n hn;have ⟨hn',gG⟩:=xe.mp hn;have ⟨hnI,_,dP,eD⟩:=xe.mp hn';obtain ⟨q,k,hq,hk,rfl⟩:=(zP n).mp eD;have qR:(q ^ k).minFac=q:=by{have hpr':=BP (zE (zw hq.one_lt (by omega:k≠0)));exact (yI hpr' hq).mp (hpr'.dvd_of_dvd_pow (Cj _))};have vL:q=p:=by{rw[<-qR,gG]};subst vL;have dO:(q ^ k).factorization q=k:=by{rw[Nat.Prime.factorization_pow hq,Finsupp.single_eq_same]};have pq:2<=k:=by{by_contra hh;have d7:k=1:=by{omega};rw[d7,BD] at dP;exact dP hq};have cZ:((q ^ k:ℕ):O)<=2*x:=((zr (by simp only[m];linarith)).mp (xI.mp hnI).2).trans (by simp only[m];linarith);exact ⟨by rw[dO];exact pq,by rw[dO],cZ⟩};set wR:ℕ:=S_p.sup (fun n=>n.factorization p);have je:S_p.image (fun n=>n.factorization p)⊆Icc 1 wR:=fun k hk=>by{obtain ⟨n,hn,rfl⟩:=xX.mp hk;exact xI.mpr ⟨by have:=(eM n hn).1;omega,Am (f:=fun n=>n.factorization p) hn⟩}
     have ui:S_p.card<=wR:= by
      have:=CB je
      rw[Finset.card_image_of_injOn (fun n1 cR n2 hn2 cK=>by
       rw[(eM n1 cR).2.1,(eM n2 hn2).2.1,cK])] at this
      simpa using this
     by_cases cP:S_p.Nonempty
     ·
      obtain ⟨n0,cL,rI⟩:=Finset.exists_mem_eq_sup S_p cP (fun n=>n.factorization p)
      have oZ:(p:O) ^ wR<=2*x:= by
       rw[show wR=n0.factorization p from rI];have:=(eM n0 cL).2
       calc
        (p:O) ^ (n0.factorization p)=(n0:O):=by exact_mod_cast this.1.symm
        _<=2*x:=this.2
      calc
       (S_p.card:O)*log p<=(wR:O)*log p:=by gcongr
       _=log ((p:O) ^ wR):=(AC _ _).symm
       _<=log (2*x):=zV (Ao (AD.mpr cQ.pos) _) oZ
     {rw[Finset.not_nonempty_iff_eq_empty.mp cP];simp;exact Ah (by linarith)}
    change∑n∈S_p,vonMangoldt n<=log (2*x)
    calc
     ∑n∈S_p,vonMangoldt n =∑_∈S_p,log p:= by
      refine xv rfl fun n hn=>?_
      have ⟨hn',gG⟩:=xe.mp hn;have ⟨_,_,_,eD⟩:=xe.mp hn';obtain ⟨q,k,hq,hk,rfl⟩:=(zP n).mp eD;have qR:(q ^ k).minFac=q:=by{have hpr':=BP (zE (zw hq.one_lt (by omega:k≠0)));exact (yI hpr' hq).mp (hpr'.dvd_of_dvd_pow (Cj _))}
      rw[show p=q by rw[<-gG,qR],zq hk.ne',yV hq]
     _=(S_p.card:O)*log p:=by simp
     _<=log (2*x):=l5
   have nf:∑n∈(Icc 1 ⌊m+h⌋₊).filter (fun n:ℕ=>x<(n:O)/\¬ n.Prime),
      vonMangoldt n=
     ∑n∈(Icc 1 ⌊m+h⌋₊).filter (fun n:ℕ=>x<(n:O)/\¬ n.Prime/\IsPrimePow n),vonMangoldt n:=
    (At (fun n hn=>by
     simp only[xe] at hn ⊢;exact ⟨hn.1,hn.2.1,hn.2.2.1⟩) (fun n hn dd=>by
     have:¬ IsPrimePow n:=fun eD=>dd (by
      simp only[xe] at hn ⊢;exact ⟨hn.1,hn.2.1,hn.2.2,eD⟩)
     exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr this)).symm
   rw[nf];exact up
  have jz:(((Icc 1 ⌊sqrt (2*x)⌋₊).filter Nat.Prime).card:O)<=sqrt (2*x):=by{have:((Icc 1 ⌊sqrt (2*x)⌋₊).filter Nat.Prime).card<=⌊sqrt (2*x)⌋₊:=(card_filter_le _ _).trans (by simp);exact (Nat.cast_le (α:=O).mpr this).trans (Nat.floor_le (Real.sqrt_nonneg _))}
  have gk:log (2*x)<=40*x ^ ((1:O)/20):= by
   have h1:log (2*x)=20*log ((2*x) ^ ((1:O)/20)):=by{rw[Al (by linarith)];ring};have h2:log ((2*x) ^ ((1:O)/20))<=(2*x) ^ ((1:O)/20):=by linarith [yu (xg (by linarith:0<2*x) ((1:O)/20))]
   have h3:(2:O) ^ ((1:O)/20)<=2:= by
    calc
     (2:O) ^ ((1:O)/20)<=(2:O) ^ (1:O):=w2 (by norm_num) (by norm_num)
     _=2:=xE 2
   rw[h1,yp (by norm_num) c4.le] at *
   nlinarith [xg c4 ((1:O)/20)]
  have mk:sqrt (2*x)<=2*x ^ ((1:O)/2):= by
   rw[Real.sqrt_eq_rpow,yp (by norm_num) c4.le];gcongr
   calc
    (2:O) ^ ((1:O)/2)<=(2:O) ^ (1:O):=w2 (by norm_num) (by norm_num)
    _=2:=xE 2
  have kc:sqrt (2*x)*log (2*x)<=x ^ ((4:O)/5)/16:= by
   have fW:1280<=x ^ ((1:O)/4):= by
    have h1':1280<=x ^ ((1:O)/20):= by
     calc
      (1280:O)=((1280:O) ^ (20:ℕ)) ^ ((1:O)/20):=by{rw[<-w6,<-xi (by norm_num)];norm_num}
      _<=x ^ ((1:O)/20):=x3 (by positivity) mJ (by norm_num)
    exact h1'.trans (w2 (by linarith) (by norm_num))
   calc
    sqrt (2*x)*log (2*x) <=(2*x ^ ((1:O)/2))*(40*x ^ ((1:O)/20)):=mul_le_mul mk gk (Ah (by linarith)) (by positivity)
    _=80*(x ^ ((1:O)/2)*x ^ ((1:O)/20)):=by ring
    _=80*x ^ ((11:O)/20):=by{rw[<-xd c4];congr 1;norm_num}
    _=(1/16:O)*(1280*x ^ ((11:O)/20)):=by ring
    _<=(1/16:O)*(x ^ ((1:O)/4)*x ^ ((11:O)/20)):=by{have tM:0<=x ^ ((11:O)/20):=(xg c4 _).le;exact mul_le_mul_of_nonneg_left (xa fW tM) (by norm_num)}
    _=x ^ ((4:O)/5)/16:=by{rw[<-xd c4,show (1:O)/4+11/20=4/5 by{norm_num}];ring}
  refine du.trans ?_
  have fz:∑_p∈(Icc 1 ⌊sqrt (2*x)⌋₊).filter Nat.Prime,log (2*x)=
    (((Icc 1 ⌊sqrt (2*x)⌋₊).filter Nat.Prime).card:O)*log (2*x):= by
   simp
  rw[fz];exact (xa jz (Ah (by linarith))).trans kc
 have jO:x ^ ((4:O)/5)/16<=
   ∑p∈(Icc 1 ⌊m+h⌋₊).filter (fun p:ℕ=>p.Prime/\x<(p:O)),log p:= by
  have di:∑n∈(Icc 1 ⌊m+h⌋₊).filter (fun n:ℕ=>x<(n:O)),
     vonMangoldt n=
    (∑n∈(Icc 1 ⌊m+h⌋₊).filter (fun n:ℕ=>x<(n:O)/\n.Prime),vonMangoldt n)+
    (∑n∈(Icc 1 ⌊m+h⌋₊).filter (fun n:ℕ=>x<(n:O)/\¬ n.Prime),vonMangoldt n):= by
   rw[<-sum_union]
   {congr 1;ext n;simp only[Finset.mem_union,xe];tauto};{rw[Cq];intro n h1 h2;simp only[xe] at h1 h2;exact h2.2.2 h1.2.2}
  have sy:∑n∈(Icc 1 ⌊m+h⌋₊).filter (fun n:ℕ=>x<(n:O)/\n.Prime),
     vonMangoldt n=
    ∑p∈(Icc 1 ⌊m+h⌋₊).filter (fun p:ℕ=>p.Prime/\x<(p:O)),log p:= by
   refine xv (by ext n;simp[and_comm]) fun p hp=>?_
   exact yV (xe.mp hp).2.1
  linarith [iT,pm,di,sy]
 have mr:∑p∈(Icc 1 ⌊m+h⌋₊).filter (fun p:ℕ=>p.Prime/\x<(p:O)),log p<=
   (((Icc 1 ⌊m+h⌋₊).filter (fun p:ℕ=>p.Prime/\x<(p:O))).card:O)*(2*log x):= by
  have lO:log (2*x)<=2*log x:=by{rw[Real.log_mul (by norm_num) c4.ne'];have:log 2<=log x:=zV (by norm_num) (by linarith);linarith}
  calc
   _<=∑_∈(Icc 1 ⌊m+h⌋₊).filter (fun p:ℕ=>p.Prime/\x<(p:O)),(2*log x):= by
    refine yb fun p hp=>?_
    have tU:(p:O)<=2*x:=((zr (by linarith)).mp
     (xI.mp (xe.mp hp).1).2).trans (by linarith)
    exact (zV (by exact_mod_cast (xe.mp hp).2.1.pos) tU).trans lO
   _=_:=by simp
 rw[<-sv,AX (by positivity)];linarith [jO,mr]
def cz:O:=∫ x in Ioi (0:O),x ^ 24*exp (-pi*x ^ 2)
def ct (v:O):O:=∫ u in (-1:O)..1,Real.cos (2*pi*v*u)*(1 - u ^ 2) ^ 11
def bx:O:=∫ u in (-1:O)..1,(1 - u ^ 2) ^ 11
def J (v:O):O:=ct v/bx
def aZ:O:=cz⁻¹
lemma bC:0<bx:= by
 unfold bx
 refine intervalIntegral.integral_pos (by norm_num:(-1:O)<1) ?_ ?_ ?_
 {exact ((wX.sub (xN 2)).pow 11).continuousOn};{intro u hu;apply yR;nlinarith [hu.1,hu.2]};{refine ⟨0,by norm_num,by norm_num⟩}
lemma cw (v:O):|J v|<=1:= by
 unfold J;rw[BZ,xw bC,A8 bC];unfold ct bx
 calc
  |∫ u in (-1:O)..1,Real.cos (2*pi*v*u)*(1 - u ^ 2) ^ 11| <=∫ u in (-1:O)..1,|Real.cos (2*pi*v*u)*(1 - u ^ 2) ^ 11|:=intervalIntegral.abs_integral_le_integral_abs (by norm_num)
  _<=∫ u in (-1:O)..1,(1 - u ^ 2) ^ 11:= by
   refine intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ fun u hu=>?_
   ·
    exact ((Cz.comp (wX.mul x4)).mul
     ((wX.sub (xN 2)).pow 11)).abs.intervalIntegrable _ _
   {exact ((wX.sub (xN 2)).pow 11).intervalIntegrable _ _};{have dY:0<=(1 - u ^ 2) ^ 11:=yR (by nlinarith [hu.1,hu.2]) 11;rw[xt,xm dY];exact mul_le_of_le_one_left dY (Real.abs_cos_le_one _)}
lemma aX {k:ℕ} {t:O} (ht:0<t):
  IntegrableOn (fun x:O=>x ^ k*exp (-pi*t*x ^ 2)) (Ioi 0):= by
 have c8:0<pi*t:=mul_pos wZ ht
 have hb:IntegrableOn (fun x:O=>x ^ (k:O)*exp (-(pi*t)*x ^ 2)) (Ioi 0):=(integrable_rpow_mul_exp_neg_mul_sq c8 (show (-1:O)<(k:O) by linarith [zn (α:=O) k])).integrableOn
 refine hb.congr_fun (fun x _=>?_) wW
 dsimp only;rw[w6];ring_nf
lemma cA:0<cz:= by
 unfold cz;have cW:IntegrableOn (fun x:O=>x ^ 24*exp (-pi*x ^ 2)) (Ioi 0):=by simpa using aX (k:=24) z9
 refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ cW).mpr ?_
 {filter_upwards [w5 wW] with x hx;exact w4 (yR (Du hx) 24) (xf _).le};{have du:Ioi (0:O)⊆Function.support (fun x:O=>x ^ 24*exp (-pi*x ^ 2))∩Ioi 0:=fun x hx=>⟨zE (mul_pos (Ao hx 24) (xf _)),hx⟩;exact x6 (by simp[Real.volume_Ioi]) (measure_mono du)}
lemma bb:0<aZ:=Ba.mpr cA
lemma bi {p:Polynomial O} {a:O} {m:ℕ}
  (hdvd:(Polynomial.X - Polynomial.C a) ^ m∣p):
  ∀j < m,(derivative^[j] p).eval a=0:= by
 induction m generalizing p with
 | zero=>intro j hj;omega
 | succ k ih=>
  intro j hj
  cases j with
  | zero=>
   simp only[Dr];obtain ⟨q,rfl⟩:=hdvd;simp[Bc]
  | succ j'=>
   rw[Br];apply ih _ j' (by omega);obtain ⟨q,rfl⟩:=hdvd;rw[pow_succ',xW,DH];simp only[DG,DT,DU,sub_zero,ya]
   refine dvd_add (DL _ _) ?_
   cases k with
   | zero=>simp
   | succ k'=>
    rw[DH,Polynomial.derivative_pow];simp only[DG,DT,DU,sub_zero,yK,mul_add]
    refine dvd_add ?_ ?_
    ·
     refine ⟨Polynomial.C ((k'+1:ℕ):O)*q,?_⟩
     rw[pow_succ',zR];ring
    ·
     refine ⟨(Polynomial.X - Polynomial.C a)*derivative q,?_⟩
     ring
lemma cy (ω:O) (hω:ω≠0) (k:ℕ) (p:Polynomial O)
  (h6:∀j < k,(derivative^[j] p).eval 1=0/\(derivative^[j] p).eval (-1)=0):
  ∫ u in (-1:O)..1,Complex.exp (I*(ω:P)*(u:P))*((p.eval u:O):P)=((-1:P)/(I*(ω:P))) ^ k *∫ u in (-1:O)..1,Complex.exp (I*(ω:P)*(u:P))*(((derivative^[k] p).eval u:O):P):= by
 induction k generalizing p with
 | zero=>simp
 | succ m ih=>
  have h0:=h6 0 (by omega);simp only[Dr] at h0
  have de:∫ u in (-1:O)..1,Complex.exp (I*(ω:P)*(u:P))*((p.eval u:O):P)=
    ((-1:P)/(I*(ω:P))) *∫ u in (-1:O)..1,Complex.exp (I*(ω:P)*(u:P))*(((derivative p).eval u:O):P):= by
   set c:P:=I*(ω:P);have hc:c≠0:=yN BH (xP.mpr hω)
   have hderiv_u:∀x∈Set.uIcc (-1:O) 1,
     HasDerivAt (fun t:O=>((p.eval t:O):P)) ((((derivative p).eval x:O):P)) x:=
    fun x _=>(p.hasDerivAt x).ofReal_comp
   have hderiv_v:∀x∈Set.uIcc (-1:O) 1,
     HasDerivAt (fun t:O=>Complex.exp (c*(t:P))/c) (Complex.exp (c*(x:P))) x:= by
    intro x _;have h1:HasDerivAt (fun t:O=>c*(t:P)) c x:=by{simpa using (yo x).ofReal_comp.const_mul c};have h2:=h1.cexp.div_const c;rw[show Complex.exp (c*(x:P))*c/c=Complex.exp (c*(x:P)) from Ei _ hc] at h2;exact h2
   have ft:IntervalIntegrable (fun t:O=>(((derivative p).eval t:O):P)) volume (-1) 1:=(wY.comp (derivative p).continuous).intervalIntegrable _ _;have pT:IntervalIntegrable (fun t:O=>Complex.exp (c*(t:P))) volume (-1) 1:=(Af.comp (wX.mul wY)).intervalIntegrable _ _;have eC:=intervalIntegral.integral_mul_deriv_eq_deriv_mul hderiv_u hderiv_v ft pT
   have ey:∫ u in (-1:O)..1,Complex.exp (c*(u:P))*((p.eval u:O):P)=
     ∫ u in (-1:O)..1,((p.eval u:O):P)*Complex.exp (c*(u:P)):=
    intervalIntegral.integral_congr fun u _=>zF _ _
   rw[ey,eC,h0.1,h0.2];simp only[CC,zo,CS,CR]
   rw[show ((-1:P)/c) * ∫ u in (-1:O)..1,Complex.exp (c*(u:P))*(((derivative p).eval u:O):P)=
     -∫ u in (-1:O)..1,(((derivative p).eval u:O):P)*(Complex.exp (c*(u:P))/c) by
    rw[show ((-1:P)/c)=-(c⁻¹) by ring,neg_mul,neg_inj,<-intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _=>by ring]
  rw[de,ih (derivative p) (fun j hj=>by
   have:=h6 (j+1) (by omega)
   rwa [Br] at this)]
  rw[pow_succ',xW,<-Br]
lemma bG (p:Polynomial O) (hdvd:(1 - Polynomial.X ^ 2) ^ 11∣p):
  ∃C:O,0<C/\∀v:O,‖∫ u in (-1:O)..1,Complex.exp (I*((2*pi*v:O):P)*(u:P))*((p.eval u:O):P)‖<=C*(1+|v|) ^ (-12:O):= by
 have hdvd1:(Polynomial.X - Polynomial.C (1:O)) ^ 11∣p:= by
  refine dvd_trans ?_ hdvd
  have:(1 - Polynomial.X ^ 2:Polynomial O)=-(Polynomial.X+1)*(Polynomial.X - Polynomial.C 1):=by{simp;ring};rw[this,zA];exact D4 _ _
 have hdvd_neg:(Polynomial.X - Polynomial.C (-1:O)) ^ 11∣p:= by
  refine dvd_trans ?_ hdvd
  have:(1 - Polynomial.X ^ 2:Polynomial O)=-(Polynomial.X - 1)*(Polynomial.X - Polynomial.C (-1)):=by{simp;ring};rw[this,zA];exact D4 _ _
 have h6:∀j<11,(derivative^[j] p).eval 1=0/\(derivative^[j] p).eval (-1)=0:=fun j hj=>⟨bi hdvd1 j hj,bi hdvd_neg j hj⟩;set q:=derivative^[11] p
 set M0:O:=∫ u in (-1:O)..1,|p.eval u|
 have q8:0<=M0:=intervalIntegral.integral_nonneg (by norm_num) fun _ _=>w3 _
 set M1:O:=|q.eval 1|+|q.eval (-1)|+∫ u in (-1:O)..1,|(derivative q).eval u|
 set C:O:=max (2 ^ 12*(M0+1)) ((2/(2*pi)) ^ 12*(M1+1));have hC:0<C:=x6 (by positivity) (x5 _ _)
 refine ⟨C,hC,fun v=>?_⟩
 by_cases hv:|v|<=1
 ·
  have hD:‖∫ u in (-1:O)..1,Complex.exp (I*((2*pi*v:O):P)*(u:P))*((p.eval u:O):P)‖<=M0:= by
   calc
    ‖∫ u in (-1:O)..1,Complex.exp (I*((2*pi*v:O):P)*(u:P))*((p.eval u:O):P)‖ <=∫ u in (-1:O)..1,‖Complex.exp (I*((2*pi*v:O):P)*(u:P))*((p.eval u:O):P)‖:=intervalIntegral.norm_integral_le_integral_norm (by norm_num)
    _=M0:= by
     refine intervalIntegral.integral_congr fun u _=>?_
     rw[xz,z7];have c0:(I*((2*pi*v:O):P)*(u:P)).re=0:=by{simp[xW]};rw[c0,Real.exp_zero,ya,xj,w9]
  have c9:(2:O) ^ (-12:O)<=(1+|v|) ^ (-12:O):=xn (by positivity) (by linarith) (by norm_num)
  calc
   _<=M0:=hD
   _<=M0+1:=by linarith
   _=(2 ^ 12*(M0+1))*(2:O) ^ (-12:O):=by{rw[show (2:O) ^ (-12:O)=((2:O) ^ 12)⁻¹ by{norm_num}];field_simp}
   _<=C*(1+|v|) ^ (-12:O):=mul_le_mul (x5 _ _) c9 (by positivity) hC.le
 ·
  push Not at hv;set ω:O:=2*pi*v;have hω:ω≠0:=yN (by positivity) (abs_pos.mp (by linarith:0 < |v|));have vI:=cy ω hω 11 p h6;set c:P:=I*(ω:P);have hc:c≠0:=yN BH (xP.mpr hω)
  have hderiv_u:∀x∈Set.uIcc (-1:O) 1,
    HasDerivAt (fun t:O=>((q.eval t:O):P)) ((((derivative q).eval x:O):P)) x:=
   fun x _=>(q.hasDerivAt x).ofReal_comp
  have hderiv_v:∀x∈Set.uIcc (-1:O) 1,
    HasDerivAt (fun t:O=>Complex.exp (c*(t:P))/c) (Complex.exp (c*(x:P))) x:= by
   intro x _;have h1:HasDerivAt (fun t:O=>c*(t:P)) c x:=by{simpa using (yo x).ofReal_comp.const_mul c};have h2:=h1.cexp.div_const c;rw[show Complex.exp (c*(x:P))*c/c=Complex.exp (c*(x:P)) from Ei _ hc] at h2;exact h2
  have eC:=intervalIntegral.integral_mul_deriv_eq_deriv_mul hderiv_u hderiv_v
   ((wY.comp (derivative q).continuous).intervalIntegrable _ _)
   ((Af.comp (wX.mul wY)).intervalIntegrable _ _)
  have ey:∫ u in (-1:O)..1,Complex.exp (c*(u:P))*((q.eval u:O):P)=
    ∫ u in (-1:O)..1,((q.eval u:O):P)*Complex.exp (c*(u:P)):=
   intervalIntegral.integral_congr fun u _=>zF _ _
  have jA:‖c‖=2*pi * |v|:=by{simp[c,ω,xw wZ]};have eO:∀u:O,‖Complex.exp (c*(u:P))‖=1:=fun u=>by{rw[z7];simp[c,xW]}
  have wF:‖∫ u in (-1:O)..1,Complex.exp (c*(u:P))*((q.eval u:O):P)‖<=M1/‖c‖:= by
   rw[ey,eC]
   calc
    ‖((q.eval 1:O):P)*(Complex.exp (c*(1:P))/c) -
      ((q.eval (-1):O):P)*(Complex.exp (c*((-1:O):P))/c) -
      ∫ u in (-1:O)..1,(((derivative q).eval u:O):P)*(Complex.exp (c*(u:P))/c)‖
     <=‖((q.eval 1:O):P)*(Complex.exp (c*(1:P))/c) -
       ((q.eval (-1):O):P)*(Complex.exp (c*((-1:O):P))/c)‖+
       ‖∫ u in (-1:O)..1,(((derivative q).eval u:O):P)*(Complex.exp (c*(u:P))/c)‖:=
      zY _ _
    _<=(‖((q.eval 1:O):P)*(Complex.exp (c*(1:P))/c)‖+
      ‖((q.eval (-1):O):P)*(Complex.exp (c*((-1:O):P))/c)‖)+
      ∫ u in (-1:O)..1,‖(((derivative q).eval u:O):P)*(Complex.exp (c*(u:P))/c)‖:= by
     gcongr
     {exact zY _ _};{exact intervalIntegral.norm_integral_le_integral_norm (by norm_num)}
    _=M1/‖c‖:= by
     have h1':‖((q.eval 1:O):P)*(Complex.exp (c*(1:P))/c)‖=|q.eval 1| / ‖c‖:=by{rw[xz,yj,show (1:P)=((1:O):P) by{simp},eO 1,xj,w9];ring};have h2':‖((q.eval (-1):O):P)*(Complex.exp (c*((-1:O):P))/c)‖=|q.eval (-1)| / ‖c‖:=by{rw[xz,yj,eO (-1),xj,w9];ring}
     have h3':∫ u in (-1:O)..1,‖(((derivative q).eval u:O):P)*(Complex.exp (c*(u:P))/c)‖=
       (∫ u in (-1:O)..1,|(derivative q).eval u|)/‖c‖:= by
      rw[<-intervalIntegral.integral_div]
      refine intervalIntegral.integral_congr fun u _=>?_
      rw[xz,yj,eO u,xj,w9];ring
     rw[h1',h2',h3'];simp only[M1];ring
  rw[vI,xz,Dt,yj,AL,As]
  have jW:(1/‖c‖) ^ 12<=(2/(2*pi)) ^ 12*(1+|v|) ^ (-12:O):= by
   have pN:0<1+|v|:=by{positivity};have jG:2*pi*((1+|v|)/2)<=‖c‖:=by{rw[jA];nlinarith [wZ]};have h1:1/‖c‖<=(2/(2*pi))/(1+|v|):=by{rw[div_div,B6 (by rw[jA];positivity) (by positivity)];linarith [show 0<2*pi by{positivity}]}
   calc
    (1/‖c‖) ^ 12<=((2/(2*pi))/(1+|v|)) ^ 12:=yc (by positivity) h1 12
    _=(2/(2*pi)) ^ 12*(1+|v|) ^ (-12:O):= by
     rw[BX,show (1+|v|) ^ (-12:O)=((1+|v|) ^ 12)⁻¹ by
      rw[show (-12:O)=-((12:ℕ):O) by norm_num,xu pN.le,w6]]
     ring
  have sS:0<=M1:=zO (zO (w3 _) (w3 _))
   (intervalIntegral.integral_nonneg (by norm_num) fun _ _=>w3 _)
  calc
   (1/‖c‖) ^ 11*‖∫ u in (-1:O)..1,Complex.exp (c*(u:P))*((q.eval u:O):P)‖ <=(1/‖c‖) ^ 11*(M1/‖c‖):=by gcongr
   _=M1*(1/‖c‖) ^ 12:=by ring
   _<=(M1+1)*((2/(2*pi)) ^ 12*(1+|v|) ^ (-12:O)):=mul_le_mul (by linarith) jW (by positivity) (by linarith)
   _=((2/(2*pi)) ^ 12*(M1+1))*(1+|v|) ^ (-12:O):=by ring
   _<=C*(1+|v|) ^ (-12:O):=xa (xK _ _) (by positivity)
theorem bv (v:O):
  HasDerivAt J
   ((∫ u in (-1:O)..1,-(2*pi*u)*Real.sin (2*pi*v*u)*(1 - u ^ 2) ^ 11)/bx) v:= by
 unfold J ct
 refine HasDerivAt.div_const ?_ bx
 refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜:=O) (E:=O)
  (μ:=volume) (a:=-1) (b:=1)
  (F:=fun w u=>Real.cos (2*pi*w*u)*(1 - u ^ 2) ^ 11)
  (F':=fun w u=>-(2*pi*u)*Real.sin (2*pi*w*u)*(1 - u ^ 2) ^ 11)
  (bound:=fun _=>2*pi)
  (y5 v z9) ?_ ?_ ?_ ?_ ?_ ?_).2
 ·
  exact xc fun w=>
   ((Cz.comp (wX.mul x4)).mul
    ((wX.sub (xN 2)).pow 11)).aestronglyMeasurable
 ·
  exact ((Cz.comp (wX.mul x4)).mul
   ((wX.sub (xN 2)).pow 11)).intervalIntegrable _ _
 ·
  exact (((wX.mul x4).neg.mul
   (Real.continuous_sin.comp (wX.mul x4))).mul
    ((wX.sub (xN 2)).pow 11)).aestronglyMeasurable
 ·
  filter_upwards with u hu w _;rw[z6 (by norm_num:(-1:O)<=1)] at hu;have ml:|u|<=1:=abs_le.mpr ⟨hu.1.le,hu.2⟩;have c9:|(1 - u ^ 2) ^ 11|<=1:=by{have h0:0<=1 - u ^ 2:=by{nlinarith only[hu.1,hu.2]};rw[xm (yR h0 11)];exact Et h0 (by nlinarith only[xV u])};rw[w9,xt,xt,Aa,xt,xw (by positivity:0<2*pi)]
  calc
   2*pi * |u| * |Real.sin (2*pi*w*u)| * |(1 - u ^ 2) ^ 11| <=2*pi*1*1*1:=by gcongr;exact Real.abs_sin_le_one _
   _=2*pi:=by ring
 {exact yD}
 ·
  filter_upwards with u _ w _;have hd1:HasDerivAt (fun x:O=>2*pi*x*u) (2*pi*u) w:=by{simpa[zF,Bb] using (yo w).const_mul (2*pi*u)};have hd2:=(Real.hasDerivAt_cos (2*pi*w*u)).comp w hd1;have hd3:=hd2.mul_const ((1 - u ^ 2) ^ 11)
  have hd4:HasDerivAt (fun x:O=>Real.cos (2*pi*x*u)*(1 - u ^ 2) ^ 11)
   (-Real.sin (2*pi*w*u)*(2*pi*u)*(1 - u ^ 2) ^ 11) w:=hd3
  exact hd4.congr_deriv (by ring)
theorem cd:
  ∃C_J:O,0<C_J/\∀v:O,
   |J v|<=C_J*(1+|v|) ^ (-12:O)/\|deriv J v|<=C_J*(1+|v|) ^ (-12:O):= by
 set p1:Polynomial O:=(1 - Polynomial.X ^ 2) ^ 11;set p2:Polynomial O:=Polynomial.C (-2*pi)*Polynomial.X*(1 - Polynomial.X ^ 2) ^ 11;obtain ⟨C1,vO,h1⟩:=bG p1 dvd_rfl;obtain ⟨C2,wD,h2⟩:=bG p2 (D4 _ _);have my:0<=bx:=bC.le
 refine ⟨max C1 C2/bx,Do (x6 vO (x5 _ _)) bC,fun v=>?_⟩
 constructor
 ·
  have c0:(∫ u in (-1:O)..1,Complex.exp (I*((2*pi*v:O):P)*(u:P))*((p1.eval u:O):P)).re=ct v:= by
   have kC:=Complex.reCLM.intervalIntegral_comp_comm
    (f:=fun u:O=>Complex.exp (I*((2*pi*v:O):P)*(u:P))*((p1.eval u:O):P))
    ((Af.comp (wX.mul wY)).mul
     (wY.comp p1.continuous) |>.intervalIntegrable (μ:=volume) (-1) 1)
   have ps:(∫ u in (-1:O)..1,Complex.exp (I*((2*pi*v:O):P)*(u:P))*((p1.eval u:O):P)).re=Complex.reCLM (∫ u in (-1:O)..1,Complex.exp (I*((2*pi*v:O):P)*(u:P))*((p1.eval u:O):P)):=rfl;rw[ps,<-kC];unfold ct
   refine intervalIntegral.integral_congr fun u _=>?_
   change ((Complex.exp (I*((2*pi*v:O):P)*(u:P))*((p1.eval u:O):P)).re)=_
   rw[show I*((2*pi*v:O):P)*(u:P)=((2*pi*v*u:O):P)*I by
    push_cast;ring,Complex.exp_mul_I,<-Complex.ofReal_cos,<-Complex.ofReal_sin]
   simp only[zy,Ax,yM,zk,AE,AF,yz,sub_zero,zo,add_zero];simp[p1]
  unfold J;rw[BZ,xw bC,<-c0]
  calc
   |(∫ u in (-1:O)..1,Complex.exp (I*((2*pi*v:O):P)*(u:P))*((p1.eval u:O):P)).re| / bx <=‖∫ u in (-1:O)..1,Complex.exp (I*((2*pi*v:O):P)*(u:P))*((p1.eval u:O):P)‖/bx:=xx (xB _) my
   _<=(C1*(1+|v|) ^ (-12:O))/bx:=xx (h1 v) my
   _<=(max C1 C2/bx)*(1+|v|) ^ (-12:O):=by{rw[CJ];exact xx (xa (x5 _ _) (by positivity)) my}
 ·
  have hdv:=(bv v).deriv;rw[hdv,BZ,xw bC]
  have lL:(∫ u in (-1:O)..1,Complex.exp (I*((2*pi*v:O):P)*(u:P))*((p2.eval u:O):P)).im=
    ∫ u in (-1:O)..1,-(2*pi*u)*Real.sin (2*pi*v*u)*(1 - u ^ 2) ^ 11:= by
   have kC:=Complex.imCLM.intervalIntegral_comp_comm
    (f:=fun u:O=>Complex.exp (I*((2*pi*v:O):P)*(u:P))*((p2.eval u:O):P))
    ((Af.comp (wX.mul wY)).mul
     (wY.comp p2.continuous) |>.intervalIntegrable (μ:=volume) (-1) 1)
   have pw:(∫ u in (-1:O)..1,Complex.exp (I*((2*pi*v:O):P)*(u:P))*((p2.eval u:O):P)).im=Complex.imCLM (∫ u in (-1:O)..1,Complex.exp (I*((2*pi*v:O):P)*(u:P))*((p2.eval u:O):P)):=rfl;rw[pw,<-kC]
   refine intervalIntegral.integral_congr fun u _=>?_
   change ((Complex.exp (I*((2*pi*v:O):P)*(u:P))*((p2.eval u:O):P)).im)=_
   rw[show I*((2*pi*v:O):P)*(u:P)=((2*pi*v*u:O):P)*I by
    push_cast;ring,Complex.exp_mul_I,<-Complex.ofReal_cos,<-Complex.ofReal_sin]
   simp only[DA,Ck,yM,zk,AE,AF,yz,add_zero,yK];have s6:p2.eval u=-2*pi*u*(1 - u ^ 2) ^ 11:=by{simp[p2]};rw[s6];ring
  rw[<-lL]
  calc
   |(∫ u in (-1:O)..1,Complex.exp (I*((2*pi*v:O):P)*(u:P))*((p2.eval u:O):P)).im| / bx <=‖∫ u in (-1:O)..1,Complex.exp (I*((2*pi*v:O):P)*(u:P))*((p2.eval u:O):P)‖/bx:=xx (B3 _) my
   _<=(C2*(1+|v|) ^ (-12:O))/bx:=xx (h2 v) my
   _<=(max C1 C2/bx)*(1+|v|) ^ (-12:O):=by{rw[CJ];exact xx (xa (xK _ _) (by positivity)) my}
lemma cD (m:ℕ):
  ∫ u in (-1:O)..1,u ^ (2*m)*(1 - u ^ 2) ^ 11=(∏j∈range m,((2*j+1:O)/(25+2*j:O)))*bx:= by
 induction m with
 | zero=>simp[bx]
 | succ k ih=>
  have hderiv_u:∀x∈Set.uIcc (-1:O) 1,
    HasDerivAt (fun t:O=>t ^ (2*k+1)) (((2*k+1:ℕ):O)*x ^ (2*k)) x:=
   fun x _=>by simpa using A4 (2*k+1) x
  have hderiv_v:∀x∈Set.uIcc (-1:O) 1,
    HasDerivAt (fun t:O=>-((1 - t ^ 2) ^ 12)/24) (x*(1 - x ^ 2) ^ 11) x:= by
   intro x _
   have hd1:HasDerivAt (fun t:O=>1 - t ^ 2) (-2*x) x:= by
    have h:=(hasDerivAt_const x (1:O)).sub (A4 2 x)
    rw[show (0:O) - ((2:ℕ):O)*x ^ (2 - 1)=-2*x by push_cast;ring] at h
    exact h
   have hd2:HasDerivAt (fun t:O=>(1 - t ^ 2) ^ 12) (12*(1 - x ^ 2) ^ 11*(-2*x)) x:=hd1.pow 12;have hd3:=(hd2.neg).div_const 24
   rw[show -(12*(1 - x ^ 2) ^ 11*(-2*x))/24=x*(1 - x ^ 2) ^ 11 by ring] at hd3
   exact hd3
  have eC:=intervalIntegral.integral_mul_deriv_eq_deriv_mul hderiv_u hderiv_v
   (wX.mul (xN (2*k)) |>.intervalIntegrable _ _)
   (x4.mul ((wX.sub (xN 2)).pow 11) |>.intervalIntegrable _ _)
  have c5:∫ u in (-1:O)..1,u ^ (2*(k+1))*(1 - u ^ 2) ^ 11=
    ∫ u in (-1:O)..1,u ^ (2*k+1)*(u*(1 - u ^ 2) ^ 11):=
   intervalIntegral.integral_congr fun u _=>by ring
  have hparts':∫ u in (-1:O)..1,u ^ (2*(k+1))*(1 - u ^ 2) ^ 11=
    -∫ u in (-1:O)..1,(((2*k+1:ℕ):O)*u ^ (2*k))*(-((1 - u ^ 2) ^ 12)/24):= by
   have hp:=c5.trans eC;simpa only[Cu,CS,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,Ep,Cb,zero_div,yz,even_two,Even.neg_pow,CR] using hp
  have di:-∫ u in (-1:O)..1,(((2*k+1:ℕ):O)*u ^ (2*k))*(-((1 - u ^ 2) ^ 12)/24)=
    ((2*k+1:O)/24)*((∫ u in (-1:O)..1,u ^ (2*k)*(1 - u ^ 2) ^ 11) -
     (∫ u in (-1:O)..1,u ^ (2*(k+1))*(1 - u ^ 2) ^ 11)):= by
   have i9:IntervalIntegrable (fun u:O=>u ^ (2*k)*(1 - u ^ 2) ^ 11) volume (-1) 1:=((xN _).mul ((wX.sub (xN 2)).pow 11)).intervalIntegrable _ _;have iH:IntervalIntegrable (fun u:O=>u ^ (2*(k+1))*(1 - u ^ 2) ^ 11) volume (-1) 1:=((xN _).mul ((wX.sub (xN 2)).pow 11)).intervalIntegrable _ _;rw[<-intervalIntegral.integral_sub i9 iH,<-intervalIntegral.integral_const_mul,<-intervalIntegral.integral_neg]
   refine intervalIntegral.integral_congr fun u _=>?_
   push_cast;ring
  have cK:(25+2*(k:O))*(∫ u in (-1:O)..1,u ^ (2*(k+1))*(1 - u ^ 2) ^ 11)=
    (2*(k:O)+1)*(∫ u in (-1:O)..1,u ^ (2*k)*(1 - u ^ 2) ^ 11):= by
   linarith [di,hparts']
  have cP:(25+2*(k:O))≠0:=by{positivity};rw[B2]
  have hdiv:∫ u in (-1:O)..1,u ^ (2*(k+1))*(1 - u ^ 2) ^ 11=
    ((2*(k:O)+1)/(25+2*(k:O))) *(∫ u in (-1:O)..1,u ^ (2*k)*(1 - u ^ 2) ^ 11):= by
   field_simp [cP];linarith
  rw[hdiv,ih];ring
lemma cE {t:O} (ht:0<t) (m:ℕ):
  ∫ x in Ioi (0:O),x ^ (24+2*m)*exp (-pi*t*x ^ 2)=t ^ (-(25:O)/2)*(t*pi)⁻¹ ^ m *(∏j∈range m,((25+2*j:O)/2))*cz:= by
 induction m with
 | zero=>
  simp only[yz,add_zero,Eq,yK,Finset.range_zero,Finset.prod_empty];unfold cz;have nx:0<sqrt t:=Real.sqrt_pos.mpr ht;have fB:=yH (fun y:O=>y ^ 24*exp (-pi*y ^ 2)) 0 nx;simp only[yz,zX] at fB
  have cK:∫ x in Ioi (0:O),x ^ 24*exp (-pi*t*x ^ 2)=
    (sqrt t)⁻¹ ^ 24 * ∫ x in Ioi (0:O),(sqrt t*x) ^ 24*exp (-pi*(sqrt t*x) ^ 2):= by
   rw[<-integral_const_mul]
   refine xA wW fun x _=>?_
   rw[zA,<-xW,<-xW,Dn,
    show (sqrt t ^ 24)⁻¹ * sqrt t ^ 24=1 by field_simp,ya,
    zA,Real.sq_sqrt ht.le]
   ring_nf
  rw[cK,fB];have c9:(sqrt t)⁻¹ ^ 24*(sqrt t)⁻¹=t ^ (-(25:O)/2):=by{rw[<-Bc,Dn,Real.sqrt_eq_rpow,<-w6,<-xi ht.le,<-xu ht.le];congr 1;norm_num};rw[<-xW,c9]
 | succ k ih=>
  have de:∫ x in Ioi (0:O),x ^ (24+2*(k+1))*exp (-pi*t*x ^ 2)=
    ((25+2*(k:O))/(2*pi*t)) *∫ x in Ioi (0:O),x ^ (24+2*k)*exp (-pi*t*x ^ 2):= by
   set F:O->O:=fun x=>-(x ^ (25+2*k)*exp (-pi*t*x ^ 2))/(2*pi*t)
   have hderiv:∀x∈Ici (0:O),HasDerivAt F
     (x ^ (24+2*(k+1))*exp (-pi*t*x ^ 2) -
      ((25+2*(k:O))/(2*pi*t))*(x ^ (24+2*k)*exp (-pi*t*x ^ 2))) x:= by
    intro x _;have hd1:HasDerivAt (fun y:O=>y ^ (25+2*k)) (((25+2*k:ℕ):O)*x ^ (24+2*k)) x:=by simpa using A4 (25+2*k) x
    have hd2:HasDerivAt (fun y:O=>exp (-pi*t*y ^ 2))
      (exp (-pi*t*x ^ 2)*(-2*pi*t*x)) x:= by
     have h:=((A4 2 x).const_mul (-pi*t)).exp
     convert h using 1;ring
    have hd:=((hd1.mul hd2).neg).div_const (2*pi*t);have cP:2*pi*t≠0:=by positivity
    have qW:-(((25+2*k:ℕ):O)*x ^ (24+2*k)*exp (-pi*t*x ^ 2)+
      x ^ (25+2*k)*(exp (-pi*t*x ^ 2)*(-2*pi*t*x)))/(2*pi*t)=
      x ^ (24+2*(k+1))*exp (-pi*t*x ^ 2) -
      ((25+2*(k:O))/(2*pi*t))*(x ^ (24+2*k)*exp (-pi*t*x ^ 2)):= by
     push_cast;field_simp [cP];ring
    rw[qW] at hd;exact hd
   have qF:Tendsto F atTop (𝓝 0):= by
    have eZ:Tendsto (fun x:O=>x ^ 2) atTop atTop:=tendsto_pow_atTop (by norm_num);have h2:=tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((25+2*k:O)/2) (pi*t) (mul_pos wZ ht);have h3:=(h2.comp eZ).neg.div_const (2*pi*t);simp only[Cb,zero_div] at h3
    refine h3.congr' ?_
    filter_upwards [AK (0:O)] with x hx;simp only[Function.comp_apply,F];rw[<-w6 x 2,<-xi hx];have gK:((2:ℕ):O)*((25+2*(k:O))/2)=((25+2*k:ℕ):O):=by{push_cast;ring};rw[gK,w6];ring_nf
   have ja:=aX (k:=24+2*(k+1)) ht;have iI:=(aX (k:=24+2*k) ht).const_mul ((25+2*(k:O))/(2*pi*t));have lD:=integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (ja.sub iI) qF;simp only[F,Ep (by omega:25+2*k≠0),zo,Cb,zero_div,sub_zero] at lD;rw[integral_sub ja iI,integral_const_mul] at lD;linarith
  rw[de,ih,B2,Bc];ring
lemma bV (m:ℕ):
  (2*m).factorial=2 ^ m*m.factorial *∏j∈range m,(2*j+1):= by
 induction m with
 | zero=>simp
 | succ k ih=>
  rw[show 2*(k+1)=(2*k+1)+1 by omega,zQ,zQ,ih,B2,Bc,zQ]
  ring
theorem b6 {r t:O} (ht:0<t):
  ∫ x in Ioi (0:O),aZ*x ^ 24*J (r*x)*exp (-pi*t*x ^ 2)=t ^ (-(25:O)/2)*exp (-pi*r ^ 2/t):= by
 have iN:∀x u:O,
   HasSum (fun m:ℕ=>(-1:O) ^ m*(2*pi*r*x*u) ^ (2*m)/((2*m).factorial:O))
    (Real.cos (2*pi*r*x*u)):= by
  intro x u;have h:=Real.hasSum_cos (2*pi*r*x*u);exact h
 have kA:∀x:O,
   HasSum (fun m:ℕ=>(-1:O) ^ m*(2*pi*r*x) ^ (2*m)/((2*m).factorial:O) *(∏j∈range m,((2*j+1:O)/(25+2*j:O)))) (J (r*x)):= by
  intro x
  have dC:HasSum (fun m:ℕ=>∫ u in (-1:O)..1,
    (-1:O) ^ m*(2*pi*r*x*u) ^ (2*m)/((2*m).factorial:O)*(1 - u ^ 2) ^ 11) (ct (r*x)):= by
   unfold ct
   refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (bound:=fun m _=>|2*pi*r*x| ^ (2*m)/((2*m).factorial:O)) ?_ ?_ ?_ ?_ ?_
   ·
    intro m
    exact (((wX.mul x4).pow (2*m)).const_mul _ |>.div_const _ |>.mul
     ((wX.sub (xN 2)).pow 11)).aestronglyMeasurable
   ·
    intro m;filter_upwards with u hu;rw[z6 (by norm_num:(-1:O)<=1)] at hu;have ml:|u|<=1:=abs_le.mpr ⟨hu.1.le,hu.2⟩;have c9:|(1 - u ^ 2) ^ 11|<=1:=by{rw[xm (yR (by nlinarith [hu.1,hu.2]) 11)];exact Et (by nlinarith [hu.1,hu.2]) (by nlinarith [xV u])};have fP:|((2*m).factorial:O)|=((2*m).factorial:O):=xw (AD.mpr (CX (2*m)));rw[w9,xt,BZ,xt,CP,Aa,CQ,Cu,ya,CP,xt (2*pi*r*x) u,zA,fP]
    calc
     |2*pi*r*x| ^ (2*m) * |u| ^ (2*m)/((2*m).factorial:O) * |(1 - u ^ 2) ^ 11| <=|2*pi*r*x| ^ (2*m)*1 ^ (2*m)/((2*m).factorial:O)*1:=by gcongr
     _=|2*pi*r*x| ^ (2*m)/((2*m).factorial:O):=by simp
   {filter_upwards with _ _;exact (z2 |2*pi*r*x|).comp_injective (by intro a b h;omega)};{exact yD};{filter_upwards with u _;simpa[xW] using (iN x u).mul_right ((1 - u ^ 2) ^ 11)}
  have hdiv:=dC.div_const bx
  refine hdiv.congr_fun fun m=>?_
  have cK:∫ u in (-1:O)..1,
    (-1:O) ^ m*(2*pi*r*x*u) ^ (2*m)/((2*m).factorial:O)*(1 - u ^ 2) ^ 11=
    ((-1:O) ^ m*(2*pi*r*x) ^ (2*m)/((2*m).factorial:O)) *∫ u in (-1:O)..1,u ^ (2*m)*(1 - u ^ 2) ^ 11:= by
   rw[<-intervalIntegral.integral_const_mul]
   refine intervalIntegral.integral_congr fun u _=>by ring
  rw[cK,cD m];field_simp [zE bC]
 have hdom_int:IntegrableOn (fun x:O=>aZ*x ^ 24*exp (2*pi * |r| * x - pi*t*x ^ 2)) (Ioi 0):= by
  have es:∀x:O,2*pi * |r| * x - pi*t*x ^ 2<=
    -(pi*(t/2))*x ^ 2+(2*pi*r ^ 2/t):= by
   intro x
   have:0<=pi*(t/2)*(x - 2 * |r| / t) ^ 2:=by positivity
   have eZ:|r| ^ 2=r ^ 2:=sq_abs r;field_simp at this ⊢;nlinarith [wZ,ht]
  refine ((aX (k:=24) (t:=t/2) (by linarith)).const_mul
   (aZ*exp (2*pi*r ^ 2/t))).mono' ?_ ?_
  ·
   exact ((wX.mul (xN 24)).mul
    (xR.comp ((wX.mul x4).sub
     (wX.mul (xN 2))))).aestronglyMeasurable
  ·
   filter_upwards [w5 wW] with x hx;rw[w9,xw (mul_pos (mul_pos bb (Ao hx 24)) (xf _))]
   calc
    aZ*x ^ 24*exp (2*pi * |r| * x - pi*t*x ^ 2) <=aZ*x ^ 24*exp (-(pi*(t/2))*x ^ 2+2*pi*r ^ 2/t):=
     mul_le_mul_of_nonneg_left (x9.mpr (es x))
      (w4 bb.le (yR hx.le 24))
    _=aZ*exp (2*pi*r ^ 2/t)*(x ^ 24*exp (-pi*(t/2)*x ^ 2)):=by{rw[yi];ring_nf}
 have fN:HasSum (fun m:ℕ=>
   ∫ x in Ioi (0:O),aZ*x ^ 24*((-1:O) ^ m*(2*pi*r*x) ^ (2*m)/((2*m).factorial:O) *(∏j∈range m,((2*j+1:O)/(25+2*j:O))))*exp (-pi*t*x ^ 2))
   (∫ x in Ioi (0:O),aZ*x ^ 24*J (r*x)*exp (-pi*t*x ^ 2)):= by
  refine hasSum_integral_of_dominated_convergence
   (μ:=volume.restrict (Ioi (0:O)))
   (bound:=fun (m:ℕ) (x:O)=>aZ*x ^ 24*(|2*pi*r*x| ^ (2*m)/((2*m).factorial:O))*exp (-pi*t*x ^ 2))
   ?_ ?_ ?_ ?_ ?_
  ·
   intro m
   exact (((wX.mul (xN 24)).mul
    ((wX.mul ((wX.mul x4).pow _)).div_const _ |>.mul_const _)).mul
     (xR.comp (wX.mul (xN 2)))).aestronglyMeasurable
  ·
   intro m;filter_upwards [w5 wW] with x hx;have c4:0<x:=hx
   have lU:|∏j∈range m,((2*j+1:O)/(25+2*j:O))|<=1:= by
    rw[xm (Finset.prod_nonneg fun j _=>by positivity)]
    exact Finset.prod_le_one (fun j _=>by positivity) (fun j _=>by
     rw[A8 (by positivity)];linarith)
   have fP:|((2*m).factorial:O)|=((2*m).factorial:O):=xw (AD.mpr (CX _));have k7:0<=aZ*x ^ 24:=w4 bb.le (yR c4.le 24)
   have l9:|(-1:O) ^ m*(2*pi*r*x) ^ (2*m)/((2*m).factorial:O) *
     ∏j∈range m,((2*j+1:O)/(25+2*j:O))|=
     (|2*pi*r*x| ^ (2*m)/((2*m).factorial:O)) *
     |∏j∈range m,((2*j+1:O)/(25+2*j:O))|:= by
    rw[xt,BZ,xt,CP,Aa,CQ,Cu,ya,CP,fP]
   rw[w9,xt,xt,xm k7,xw (xf _),l9]
   calc
    aZ*x ^ 24*(|2*pi*r*x| ^ (2*m)/((2*m).factorial:O) *
      |∏j∈range m,((2*j+1:O)/(25+2*j:O))|)*exp (-pi*t*x ^ 2)
     <=aZ*x ^ 24*(|2*pi*r*x| ^ (2*m)/((2*m).factorial:O)*1)*exp (-pi*t*x ^ 2):=by gcongr
    _=aZ*x ^ 24*(|2*pi*r*x| ^ (2*m)/((2*m).factorial:O))*exp (-pi*t*x ^ 2):=by ring
  ·
   filter_upwards [w5 wW] with x _
   have hs:=(z2 |2*pi*r*x|).comp_injective
    (by intro a b h;dsimp at h;omega:Function.Injective (fun m:ℕ=>2*m))
   exact (hs.mul_left (aZ*x ^ 24)).mul_right _
  ·
   refine hdom_int.mono' ?_ ?_
   ·
    refine AEStronglyMeasurable.tsum fun m=>?_
    exact (((wX.mul (xN 24)).mul
     (((wX.mul x4).abs.pow _).div_const _)).mul
      (xR.comp (wX.mul (xN 2)))).aestronglyMeasurable
   ·
    filter_upwards [w5 wW] with x hx;have c4:0<x:=hx;have k7:0<=aZ*x ^ 24:=w4 bb.le (yR c4.le 24);have dY:∀m:ℕ,0<=aZ*x ^ 24*(|2*pi*r*x| ^ (2*m)/((2*m).factorial:O))*exp (-pi*t*x ^ 2):=fun m=>w4 (w4 k7 (zC (yR (w3 _) _) (zn _))) (xf _).le;rw[w9,xm (yl dY)]
    have sp:∑' m:ℕ,|2*pi*r*x| ^ (2*m)/((2*m).factorial:O)<=
      exp (2*pi * |r| * x):= by
     have tH:|2*pi*r*x|=2*pi * |r| * x:=by{rw[xt,xt,xw (by positivity:0<2*pi),xw c4]};rw[tH];have eM:Function.Injective (fun m:ℕ=>2*m):=by{intro a b h;dsimp at h;omega};have dj:=(z2 (2*pi * |r| * x)).comp_injective eM
     calc
      ∑' m:ℕ,(2*pi * |r| * x) ^ (2*m)/((2*m).factorial:O) <=∑' n:ℕ,(2*pi * |r| * x) ^ n/(n.factorial:O):=
       dj.tsum_le_tsum_of_inj (fun m=>2*m) eM
        (fun _ _=>by positivity) (fun _=>le_rfl)
        (z2 _)
      _=exp (2*pi * |r| * x):=by{rw[Real.exp_eq_exp_ℝ];exact (NormedSpace.expSeries_div_hasSum_exp (2*pi * |r| * x)).tsum_eq}
    rw[Av,tsum_mul_left]
    calc
     aZ*x ^ 24*(∑' m:ℕ,|2*pi*r*x| ^ (2*m)/((2*m).factorial:O))*exp (-pi*t*x ^ 2) <=aZ*x ^ 24*exp (2*pi * |r| * x)*exp (-pi*t*x ^ 2):=by gcongr
     _=aZ*x ^ 24*exp (2*pi * |r| * x - pi*t*x ^ 2):=by{rw[xW,<-yi];ring_nf}
  {filter_upwards [w5 wW] with x _;exact ((kA x).mul_left (aZ*x ^ 24)).mul_right _}
 have dG:∀m:ℕ,
   ∫ x in Ioi (0:O),aZ*x ^ 24*((-1:O) ^ m*(2*pi*r*x) ^ (2*m)/((2*m).factorial:O) *(∏j∈range m,((2*j+1:O)/(25+2*j:O))))*exp (-pi*t*x ^ 2)=
   t ^ (-(25:O)/2)*((-pi*r ^ 2/t) ^ m/(m.factorial:O)):= by
  intro m
  have sA:∫ x in Ioi (0:O),aZ*x ^ 24*((-1:O) ^ m*(2*pi*r*x) ^ (2*m)/((2*m).factorial:O) *
    (∏j∈range m,((2*j+1:O)/(25+2*j:O))))*exp (-pi*t*x ^ 2)=
    (aZ*(-1:O) ^ m*(2*pi*r) ^ (2*m)/((2*m).factorial:O) *
     (∏j∈range m,((2*j+1:O)/(25+2*j:O)))) *
     ∫ x in Ioi (0:O),x ^ (24+2*m)*exp (-pi*t*x ^ 2):= by
   rw[<-integral_const_mul]
   refine xA wW fun x _=>?_
   rw[zA,BE];ring
  rw[sA,cE ht m]
  have hS:(∏j∈range m,((2*j+1:O)/(25+2*j:O))) *
    (∏j∈range m,((25+2*j:O)/2))=
    (∏j∈range m,(2*j+1:O))/(2:O) ^ m:= by
   rw[<-zB]
   have fD:∏j∈range m,((2*j+1:O)/(25+2*j:O))*((25+2*j:O)/2)=
     ∏j∈range m,((2*j+1:O)/2):=
    zN rfl fun j _=>by
     have:(25+2*(j:O))≠0:=by positivity
     field_simp
   rw[fD,DX,Finset.prod_const,Finset.card_range]
  have hdf:((2*m).factorial:O)=
    (2:O) ^ m*(m.factorial:O) *∏j∈range m,(2*j+1:O):= by
   exact_mod_cast bV m
  have nt:(∏j∈range m,(2*j+1:O))≠0:=Finset.prod_ne_zero_iff.mpr fun j _=>by positivity
  have v9:aZ*cz=1:=Bi (zE cA);have vB:(2*pi*r) ^ (2*m)=(4:O) ^ m*pi ^ (2*m)*r ^ (2*m):=by{rw[pow_mul];ring};rw[hdf,vB]
  calc
   (aZ*(-1:O) ^ m*(4 ^ m*pi ^ (2*m)*r ^ (2*m)) /
     (2 ^ m*(m.factorial:O) *∏j∈range m,(2*j+1:O)) *
     ∏j∈range m,((2*j+1:O)/(25+2*j:O))) *
     (t ^ (-(25:O)/2)*(t*pi)⁻¹ ^ m *(∏j∈range m,((25+2*j:O)/2))*cz)
    =(aZ*cz)*t ^ (-(25:O)/2) *
     ((-1:O) ^ m*(4 ^ m*pi ^ (2*m)*r ^ (2*m))*(t*pi)⁻¹ ^ m /
      (2 ^ m*(m.factorial:O) *∏j∈range m,(2*j+1:O))) *
     ((∏j∈range m,((2*j+1:O)/(25+2*j:O))) *(∏j∈range m,((25+2*j:O)/2))):=by ring
   _=1*t ^ (-(25:O)/2) *
    ((-1:O) ^ m*(4 ^ m*pi ^ (2*m)*r ^ (2*m))*(t*pi)⁻¹ ^ m /
     (2 ^ m*(m.factorial:O) *∏j∈range m,(2*j+1:O))) *
    ((∏j∈range m,(2*j+1:O))/2 ^ m):=by rw[v9,hS]
   _=t ^ (-(25:O)/2)*((-pi*r ^ 2/t) ^ m/(m.factorial:O)):=by{have h4:(4:O) ^ m=(2:O) ^ m*(2:O) ^ m:=by{rw[<-zA];norm_num};have rd:pi ^ (2*m)=pi ^ m*pi ^ m:=by{rw[two_mul,BE]};have uZ:r ^ (2*m)=(r ^ 2) ^ m:=by{rw[pow_mul]};have vs:(t*pi)⁻¹ ^ m=(t ^ m)⁻¹ * (pi ^ m)⁻¹:=by{rw[Dn,zA,Dm]};have jK:(-pi*r ^ 2/t) ^ m=(-1:O) ^ m*pi ^ m*(r ^ 2) ^ m/t ^ m:=by{rw[BX,show -pi*r ^ 2=(-1)*pi*r ^ 2 by{ring},zA,zA]};rw[h4,rd,uZ,vs,jK];field_simp [nt,zE wZ,zE ht,yY.mpr (El m)]}
 have gK:HasSum (fun m:ℕ=>t ^ (-(25:O)/2)*((-pi*r ^ 2/t) ^ m/(m.factorial:O)))
   (t ^ (-(25:O)/2)*exp (-pi*r ^ 2/t)):= by
  have h1:HasSum (fun m:ℕ=>(-pi*r ^ 2/t) ^ m/(m.factorial:O)) (exp (-pi*r ^ 2/t)):=by{rw[Real.exp_eq_exp_ℝ];exact NormedSpace.expSeries_div_hasSum_exp (-pi*r ^ 2/t)};exact h1.mul_left _
 exact (fN.congr_fun fun m=>(dG m).symm).unique gK
def ce (t:O) (X:P):P:=1 - (t:P)*X+(t:P)*X ^ 24 - X ^ 25
theorem b0 {t:O} (ht:|t|<=1) {X:P} (hX:ce t X=0):‖X‖=1:= by
 have t0:t ^ 2<=1:=by nlinarith [abs_le.mp ht]
 have li:∀z:P,‖z‖<1->ce t z≠0:= by
  intro z hz h0;have cK:1 - (t:P)*z=z ^ 24*(z - (t:P)):=by{unfold ce at h0;linear_combination h0};have ie:‖1 - (t:P)*z‖=‖z‖ ^ 24*‖z - (t:P)‖:=by{rw[cK,xz,Dt]};have hdiff:‖1 - (t:P)*z‖ ^ 2 - ‖z - (t:P)‖ ^ 2=(1 - t ^ 2)*(1 - ‖z‖ ^ 2):=by{simp only[AS,zZ,sub_re,sub_im,mul_re,mul_im,one_re,one_im,ofReal_re,ofReal_im,zo,sub_zero,add_zero,CR];ring};have f0:‖z - (t:P)‖<=‖1 - (t:P)*z‖:=by{have dY:0<=(1 - t ^ 2)*(1 - ‖z‖ ^ 2):=w4 (by linarith) (by nlinarith [xM z]);nlinarith [xM (z - (t:P)),xM (1 - (t:P)*z)]}
  have n9:‖1 - (t:P)*z‖≠0:= by
   intro h
   have fT:‖(t:P)*z‖<1:= by
    rw[xz,xj,w9]
    calc
     |t| * ‖z‖<=1*‖z‖:=by gcongr
     _<1:=by linarith
   have:=C5 (1:P) ((t:P)*z);rw[As] at this;linarith
  have lN:0<‖1 - (t:P)*z‖:=Bx (xM _) n9.symm;have wr:‖z‖ ^ 24<1:=pow_lt_one₀ (xM z) hz (by norm_num)
  have cN:‖z‖ ^ 24*‖z - (t:P)‖<‖1 - (t:P)*z‖:= by
   by_cases hzt:‖z - (t:P)‖=0;{rw[hzt,yz];exact lN}
   ·
    have sK:0<‖z - (t:P)‖:=Bx (xM _) (Ne.symm hzt)
    calc
     ‖z‖ ^ 24*‖z - (t:P)‖<1*‖z - (t:P)‖:=by gcongr
     _=‖z - (t:P)‖:=ya _
     _<=‖1 - (t:P)*z‖:=f0
  linarith
 by_contra cP;rcases lt_or_gt_of_ne cP with cN | eb
 {exact li X cN hX}
 ·
  have jb:X≠0:=Bo.mp (by linarith);have ox:‖X⁻¹‖<1:=by{rw[Bt];exact A7 eb}
  have qU:ce t X⁻¹=0:= by
   unfold ce at hX ⊢;have sR:X ^ 25≠0:=yZ 25 jb
   have:X ^ 25*(1 - (t:P)*X⁻¹+(t:P)*(X⁻¹) ^ 24 - (X⁻¹) ^ 25)=
     -(1 - (t:P)*X+(t:P)*X ^ 24 - X ^ 25):= by
    rw[Dn,Dn];field_simp [jb];ring
   rw[hX,Cb] at this;exact (Ev.mp this).resolve_left sR
  exact li X⁻¹ ox qU
theorem cp {t:O} (ht:|t|<=1):
  ∃α:Fin 25->P,(∀l,‖α l‖=1)/\∀X:P,ce t X=∏l:Fin 25,(1 - α l*X):= by
 set p:Polynomial P:=
  Polynomial.C 1 - Polynomial.C (t:P)*Polynomial.X+
  Polynomial.C (t:P)*Polynomial.X ^ 24 - Polynomial.X ^ 25
 have lp:p.natDegree=25:= by
  refine le_antisymm ?_ ?_
  ·
   refine (Dq _ _).trans (max_le ?_ ?_)
   ·
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    ·
     refine (Dq _ _).trans (max_le (by simp) ?_)
     exact (Dc _ _).trans (by simp)
    {exact (Dc _ _).trans (by simp)}
   {simp}
  {have qf:p.coeff 25=-1:=by{simp[p,Ee,Cm]};exact Polynomial.le_natDegree_of_ne_zero (by rw[qf];norm_num)}
 have ky:p.leadingCoeff=-1:=by{rw[Polynomial.leadingCoeff,lp];simp[p,Ee,Cm]};have dZ:p.roots.card=25:=by rw[IsAlgClosed.card_roots_eq_natDegree,lp]
 have fq:∀r∈p.roots,‖r‖=1:= by
  intro r hr
  have h0:p.eval r=0:=(Polynomial.mem_roots (by
   intro h;have:=xG Polynomial.leadingCoeff h;rw[ky] at this;norm_num at this)).mp hr
  have hP:ce t r=0:=by{simpa[p,ce] using h0};exact b0 ht hP
 have kD:p.roots.toList.length=25:=by{rw[Multiset.length_toList,dZ]};let α:Fin 25->P:=fun l=>(p.roots.toList.get ⟨l.1,by omega⟩)⁻¹
 have gr:∀f:P->P,(p.roots.map f).prod=∏l:Fin 25,f (p.roots.toList.get ⟨l.1,by omega⟩):= by
  intro f
  have hL:∀(L:List P) (qj:L.length=25),
    (L.map f).prod=∏l:Fin 25,f (L.get ⟨l.1,by omega⟩):= by
   have vh:∀L:List P,(L.map f).prod=∏i:Fin L.length,f (L.get i):= by
    intro L
    induction L with
    | nil=>simp
    | cons a t iht=>
     simp only[List.map_cons,List.prod_cons,List.length_cons,Fin.prod_univ_succ,
      List.get_eq_getElem,Fin.val_zero,Fin.val_succ,List.getElem_cons_zero,
      List.getElem_cons_succ]
     rw[iht];simp only[List.get_eq_getElem]
   intro L qj;exact (vh L).trans (Fintype.prod_equiv (finCongr qj) _ _ (fun _=>rfl))
  calc
   (p.roots.map f).prod=((p.roots.toList:Multiset P).map f).prod:=by rw[Multiset.coe_toList]
   _=(p.roots.toList.map f).prod:=by rw[Multiset.map_coe,Multiset.prod_coe]
   _=∏l:Fin 25,f (p.roots.toList.get ⟨l.1,by omega⟩):=hL p.roots.toList kD
 refine ⟨α,fun l=>?_,fun X=>?_⟩
 {have cT:p.roots.toList.get ⟨l.1,by omega⟩∈p.roots:=Multiset.mem_toList.mp (List.get_mem _ _);rw[Bt,fq _ cT,D1]}
 ·
  have dO:p=Polynomial.C p.leadingCoeff*(p.roots.map fun r=>Polynomial.X - Polynomial.C r).prod:=(IsAlgClosed.splits p).eq_prod_roots
  have gd:p.eval X=-(p.roots.map fun r=>X - r).prod:= by
   conv_lhs=>rw[dO,ky]
   simp[Dd,Multiset.map_map]
  have rS:ce t X=p.eval X:=by{simp[p,ce]};rw[rS,gd,gr (fun r=>X - r)]
  have kx:∏l:Fin 25,(1 - α l*X)=
    (-1:P) ^ 25 *∏l:Fin 25,(α l*(X - (α l)⁻¹)):= by
   rw[show (-1:P) ^ 25=∏_:Fin 25,(-1:P) by simp,<-zB]
   refine zN rfl fun l _=>?_
   have cP:α l≠0:=by{have cT:p.roots.toList.get ⟨l.1,by omega⟩∈p.roots:=Multiset.mem_toList.mp (List.get_mem _ _);exact inv_ne_zero (Bo.mp (by rw[fq _ cT];norm_num))};field_simp [cP];ring
  have hprod_α:∏l:Fin 25,α l=1:= by
   have df:p.eval 0=1:=by simp[p]
   have sM:p.eval 0=-(p.roots.map fun r=>(0:P) - r).prod:= by
    conv_lhs=>rw[dO,ky]
    simp[Dd,Multiset.map_map]
   have nJ:∏l:Fin 25,p.roots.toList.get ⟨l.1,by omega⟩=1:= by
    have h1:(p.roots.map fun r=>-r).prod=(-1:P) ^ 25 *∏l:Fin 25,p.roots.toList.get ⟨l.1,by omega⟩:= by
     rw[gr (fun r=>-r),show (-1:P) ^ 25=∏_:Fin 25,(-1:P) by simp,<-zB]
     refine zN rfl fun _ _=>by ring
    have hp0':-((-1:P) ^ 25 *∏l:Fin 25,p.roots.toList.get ⟨l.1,by omega⟩)=1:=by{rw[<-h1];simpa[df] using sM.symm};norm_num at hp0';exact hp0'
   simp only[α,DW,nJ,D1]
  rw[kx,zB,hprod_α];norm_num
  refine zN rfl fun l _=>by simp[α]
def ag (n:ℕ):O:=if n=0 then 0 else (n:O) ^ (-(3:O)/5)
lemma ad (n:ℕ):0<=ag n:=by unfold ag;split_ifs <;> positivity
lemma cG:ag 1=1:=by simp[ag]
lemma cF (m n:ℕ):ag (m*n)=ag m*ag n:=by unfold ag;by_cases hm:m=0;{simp[hm]};{by_cases hn:n=0;{simp[hn]};{simp only[Ev,hm,hn,or_self,zp,D7];exact yp (by positivity) (by positivity)}}
def ab (z:ℕ->O):O:=∑' n:ℕ,|z n| * ag n
def aD (z:ℕ->O):Prop:=z 0=0/\Summable (fun n:ℕ=>|z n| * ag n)
def ay (a b:ℕ->O) (n:ℕ):O:=∑d∈n.divisors,a d*b (n/d)
def aU (n:ℕ):O:=if n=1 then 1 else 0
def cH (m n:ℕ):O:=if n=m then 1 else 0
lemma cB:aD (fun _=>0):=⟨rfl,by simp⟩
lemma aT {a b:ℕ->O} (ha:aD a) (hb:aD b):
  aD (ay a b)/\ab (ay a b)<=ab a*ab b:= by
 have oI:∀n,0<=|a n| * ag n:=fun n=>w4 (w3 _) (ad _);have nL:∀n,0<=|b n| * ag n:=fun n=>w4 (w3 _) (ad _)
 have gT:Summable (fun p:ℕ × ℕ=>(|a p.1| * ag p.1)*(|b p.2| * ag p.2)):=
  (summable_mul_of_summable_norm ha.2.norm hb.2.norm).of_nonneg_of_le
   (fun p=>w4 (oI p.1) (nL p.2))
   (fun p=>le_rfl)
 have eW:∀n:ℕ,|ay a b n| * ag n<=
   ∑d∈n.divisors,(|a d| * ag d)*(|b (n/d)| * ag (n/d)):= by
  intro n
  calc
   |ay a b n| * ag n <=(∑d∈n.divisors,|a d*b (n/d)|)*ag n:=xa (ym _ _) (ad n)
   _=∑d∈n.divisors,|a d| * |b (n/d)| * ag n:= by
    rw[Bn];refine xv rfl fun d _=>by rw[xt]
   _=∑d∈n.divisors,(|a d| * ag d)*(|b (n/d)| * ag (n/d)):= by
    refine xv rfl fun d hd=>?_
    have dg:d*(n/d)=n:=Nat.mul_div_cancel' (yx hd);have hw:ag n=ag d*ag (n/d):=by{have:=cF d (n/d);rwa [dg] at this};rw[hw];ring
 have iv:∀S:Finset ℕ,
   ∑n∈S,∑d∈n.divisors,(|a d| * ag d)*(|b (n/d)| * ag (n/d))<=ab a*ab b:= by
  intro S
  have c3:∑n∈S,∑d∈n.divisors,(|a d| * ag d)*(|b (n/d)| * ag (n/d))=
    ∑p∈S.biUnion (fun n=>n.divisors.image fun d=>(d,n/d)),(|a p.1| * ag p.1)*(|b p.2| * ag p.2):= by
   rw[sum_biUnion]
   ·
    refine xv rfl fun n _=>?_
    rw[Cx];intro d1 _ d2 _ h;exact xG Prod.fst h
   {intro n1 _ n2 _ cP s dj fl x hx;have h1:=dj hx;have h2:=fl hx;simp only[xX] at h1 h2;obtain ⟨d1,hd1,gc⟩:=h1;obtain ⟨d2,hd2,mJ⟩:=h2;have oE:(d1,n1/d1)=(d2,n2/d2):=gc.trans mJ.symm;have gQ:d1=d2:=xG Prod.fst oE;have mX:n1/d1=n2/d2:=xG Prod.snd oE;have fY:d1*(n1/d1)=n1:=Nat.mul_div_cancel' (yx hd1);have r0:d2*(n2/d2)=n2:=Nat.mul_div_cancel' (yx hd2);exact (cP (fY.symm.trans ((congr_arg₂ (· * ·) gQ mX).trans r0))).elim}
  rw[c3];have ma:(∑' p:ℕ × ℕ,(|a p.1| * ag p.1)*(|b p.2| * ag p.2))=ab a*ab b:=by{rw[gT.tsum_prod];unfold ab;simp_rw[tsum_mul_left,Av]};exact (gT.sum_le_tsum _ (fun p _=>w4 (oI p.1) (nL p.2))).trans_eq ma
 have dX:Summable (fun n:ℕ=>|ay a b n| * ag n):=
  yg (fun _=>w4 (w3 _) (ad _)) fun S=>
   (yb fun n _=>eW n).trans (iv S)
 refine ⟨⟨by simp[ay],dX⟩,?_⟩
 exact dX.tsum_le_of_sum_le fun S=>
  (yb fun n _=>eW n).trans (iv S)
lemma bf:
  Summable (fun n:ℕ=>if n.Prime then (n:O) ^ (-(15:O)) else 0)/\
   ∑' n:ℕ,(if n.Prime then (n:O) ^ (-(15:O)) else 0)<=1/25000:= by
 have fo:Summable (fun n:ℕ=>if n<2 then (0:O) else (n:O) ^ (-(15:O))):= by
  refine (Az.mpr (by norm_num:(1:O)<15)).of_nonneg_of_le
   (fun n=>by split_ifs <;> positivity) fun n=>?_
  split_ifs
  {positivity};{rw[xu (by positivity)]}
 have ka:Summable (fun n:ℕ=>if n.Prime then (n:O) ^ (-(15:O)) else 0):=fo.of_nonneg_of_le (fun n=>by split_ifs <;> positivity) fun n=>by{split_ifs with h1 h2;{exfalso;linarith [h1.two_le]};{exact le_rfl};{exact le_rfl};{exact w7 (zn _) _}}
 refine ⟨ka,?_⟩
 have eQ:∑' n:ℕ,(if n<2 then (0:O) else (n:O) ^ (-(15:O)))<=1/25000:= by
  refine fo.tsum_le_of_sum_le fun S=>?_
  calc
   ∑n∈S,(if n<2 then (0:O) else (n:O) ^ (-(15:O))) <=∑n∈Icc 2 (max 2 (S.sup id)),(n:O) ^ (-(15:O)):= by
    have du:S.filter (fun n=>¬ n<2)⊆Icc 2 (max 2 (S.sup id)):=by{intro n hn;simp only[xe,not_lt,xI] at hn ⊢;exact ⟨hn.2,Bd (Am (f:=id) hn.1) (xK _ _)⟩};rw[Finset.sum_ite,Eo,zero_add]
    exact yr du fun _ _ _=>by positivity
   _<=(2:O) ^ (-(15:O))+∫ x in Ioi (2:O),x ^ (-(15:O)):= by
    set M:=max 2 (S.sup id);have hM:2<=M:=x5 _ _
    have di:∑n∈Icc 2 M,(n:O) ^ (-(15:O))=
      (2:O) ^ (-(15:O))+∑n∈Icc 3 M,(n:O) ^ (-(15:O)):= by
     rw[show Icc 2 M=insert 2 (Icc 3 M) by ext x;simp;omega,yQ (by simp)]
     norm_num
    rw[di];gcongr
    have l6:∀k:ℕ,∑n∈Icc 3 (2+k),(n:O) ^ (-(15:O))<=
      ∫ x in (2:O)..((2+k:ℕ):O),x ^ (-(15:O)):= by
     intro k
     induction k with
     | zero=>simp
     | succ r ih=>
      rw[show Icc 3 (2+(r+1))=insert (2+(r+1)) (Icc 3 (2+r)) by
       ext x;simp;omega,yQ (by simp)]
      have de:(((2+(r+1):ℕ):O) ^ (-(15:O)))<=
        ∫ x in ((2+r:ℕ):O)..((2+(r+1):ℕ):O),x ^ (-(15:O)):= by
       have cZ:((2+r:ℕ):O)<=((2+(r+1):ℕ):O):=by exact_mod_cast (by omega)
       have h1:∫ _ in ((2+r:ℕ):O)..((2+(r+1):ℕ):O),
        (((2+(r+1):ℕ):O) ^ (-(15:O)))=
        (((2+(r+1):ℕ):O) ^ (-(15:O))):=by simp
       rw[<-h1]
       refine intervalIntegral.integral_mono_on cZ yD ?_ fun x hx=>?_
       ·
        exact xY (BV Ag
         fun x hx=>Or.inl (by
          rw[yG cZ] at hx;linarith [show (0:O)<(2+r:ℕ) by positivity,hx.1]))
       {exact xn (x6 (by positivity) hx.1) hx.2 (by norm_num)}
      have ws:(∫ x in (2:O)..((2+r:ℕ):O),x ^ (-(15:O)))+
        (∫ x in ((2+r:ℕ):O)..((2+(r+1):ℕ):O),x ^ (-(15:O)))=
        ∫ x in (2:O)..((2+(r+1):ℕ):O),x ^ (-(15:O)):= by
       refine intervalIntegral.integral_add_adjacent_intervals ?_ ?_
       ·
        exact xY (BV Ag
         fun x hx=>Or.inl (by rw[yG (by exact_mod_cast (by omega))] at hx;linarith [hx.1]))
       ·
        exact xY (BV Ag
         fun x hx=>Or.inl (by
          rw[yG (by exact_mod_cast (by omega))] at hx
          linarith [show (0:O)<(2+r:ℕ) by positivity,hx.1]))
      linarith
    have h1:=l6 (M - 2)
    rw[show 2+(M - 2)=M by omega] at h1
    have h2:∫ x in (2:O)..(M:O),x ^ (-(15:O))<=∫ x in Ioi (2:O),x ^ (-(15:O)):= by
     rw[intervalIntegral.integral_of_le (by exact_mod_cast hM)]
     refine zz (zJ (by norm_num) (by norm_num)) ?_
      (xc fun _ hx=>hx.1)
     filter_upwards [w5 wW] with x hx;exact w7 (zi (by norm_num) hx).le _
    exact h1.trans h2
   _<=1/25000:=by{rw[DQ (by norm_num) (by norm_num)];norm_num}
 exact (ka.tsum_le_tsum (fun n=>by
  split_ifs with h1 h2
  {exfalso;linarith [h1.two_le]};{exact le_rfl};{exact le_rfl}
  ·
   exact w7 (zn _) _) fo).trans eQ
def au (t:O):ℕ->O
 | 0=>1
 | k+1=>
  t*au t k
  - (if 24<=k+1 then t*au t (k+1 - 24) else 0)
  +(if 25<=k+1 then au t (k+1 - 25) else 0)
lemma bp (t:O):au t 0=1:=by simp[au]
lemma cc (t:O):au t 1=t:=by simp[au]
def aI (p:ℕ) (t:O) (n:ℕ):O:=
 if n=p then t else if n=p ^ 24 then -t else if n=p ^ 25 then 1 else 0
def ap (p:ℕ) (t:O) (n:ℕ):O:=
 if p.Prime/\n≠0/\n=p ^ (n.factorization p) then au t (n.factorization p) else 0
lemma bD {p:ℕ} (hp:p.Prime) (t:O):aD (aI p t):= by
 have df:p≠0:=hp.ne_zero;have ii:p ^ 24≠0:=yZ 24 df;have iw:p ^ 25≠0:=yZ 25 df
 refine ⟨by simp[aI,df.symm,ii.symm,iw.symm],?_⟩
 refine xU (s:={p,p ^ 24,p ^ 25}) fun n hn=>?_
 simp only[y2,y6,not_or] at hn;simp[aI,hn.1,hn.2.1,hn.2.2]
lemma bZ {p:ℕ} (hp:p.Prime) (t:O):
  ab (aI p t)<=(1+2 ^ (-13:O))*(|t| * ag p)+(p:O) ^ (-(15:O)):= by
 have ea:2<=p:=hp.two_le
 have h1:p≠p ^ 24:= by
  have:p<p ^ 24:=by simpa using x7 hp.one_lt (by norm_num:1<24)
  omega
 have h2:p≠p ^ 25:= by
  have:p<p ^ 25:=by simpa using x7 hp.one_lt (by norm_num:1<25)
  omega
 have h3:p ^ 24≠p ^ 25:=by{intro h;have:=x7 hp.one_lt (by norm_num:24<25);omega}
 have dQ:ab (aI p t)=|t| * ag p+|t| * ag (p ^ 24)+ag (p ^ 25):= by
  unfold ab
  rw[zW (s:={p,p ^ 24,p ^ 25}) fun n hn=>by
   simp only[y2,y6,not_or] at hn
   simp[aI,hn.1,hn.2.1,hn.2.2]]
  simp[yQ,h1,h2,h3,aI,h1.symm,h2.symm,h3.symm];ring
 rw[dQ]
 have ix:ag (p ^ 24)<=(2:O) ^ (-13:O)*ag p:= by
  simp only[ag,AP (by norm_num:24≠0),hp.ne_zero,zp,xH]
  rw[<-w6 (p:O) 24,<-xi (by positivity),
   show ((24:ℕ):O)*(-(3:O)/5)=(-69:O)/5+-(3:O)/5 by norm_num,
   xd (by positivity)]
  have:(p:O) ^ ((-69:O)/5)<=(2:O) ^ (-13:O):= by
   calc
    (p:O) ^ ((-69:O)/5)<=(2:O) ^ ((-69:O)/5):=xn (by norm_num) (by exact_mod_cast ea) (by norm_num)
    _<=(2:O) ^ (-13:O):=w2 (by norm_num) (by norm_num)
  exact xa this (w7 (by positivity) _)
 have jp:ag (p ^ 25)=(p:O) ^ (-(15:O)):=by{simp only[ag,AP (by norm_num:25≠0),hp.ne_zero,zp,xH];rw[<-w6 (p:O) 25,<-xi (by positivity)];congr 1;norm_num};rw[jp];nlinarith [w3 t]
lemma ca {p:ℕ} (hp:p.Prime) (t t':O):
  ab (fun n=>aI p t n - aI p t' n)<=(1+2 ^ (-13:O))*(|t - t'| * ag p):= by
 have ea:2<=p:=hp.two_le
 have h1:p≠p ^ 24:= by
  have:p<p ^ 24:=by simpa using x7 hp.one_lt (by norm_num:1<24)
  omega
 have h2:p≠p ^ 25:= by
  have:p<p ^ 25:=by simpa using x7 hp.one_lt (by norm_num:1<25)
  omega
 have h3:p ^ 24≠p ^ 25:=by{intro h;have:=x7 hp.one_lt (by norm_num:24<25);omega}
 have dQ:ab (fun n=>aI p t n - aI p t' n)=
   |t - t'| * ag p+|t - t'| * ag (p ^ 24):= by
  unfold ab
  rw[zW (s:={p,p ^ 24}) fun n hn=>by
   simp only[y2,y6,not_or] at hn
   simp[aI,hn.1,hn.2]]
  simp[yQ,h1,aI,h1.symm];left
  rw[show -t+t'=-(t - t') by ring,Aa]
 rw[dQ]
 have ix:ag (p ^ 24)<=(2:O) ^ (-13:O)*ag p:= by
  simp only[ag,AP (by norm_num:24≠0),hp.ne_zero,zp,xH]
  rw[<-w6 (p:O) 24,<-xi (by positivity),
   show ((24:ℕ):O)*(-(3:O)/5)=(-69:O)/5+-(3:O)/5 by norm_num,
   xd (by positivity)]
  have:(p:O) ^ ((-69:O)/5)<=(2:O) ^ (-13:O):= by
   calc
    (p:O) ^ ((-69:O)/5)<=(2:O) ^ ((-69:O)/5):=xn (by norm_num) (by exact_mod_cast ea) (by norm_num)
    _<=(2:O) ^ (-13:O):=w2 (by norm_num) (by norm_num)
  exact xa this (w7 (by positivity) _)
 nlinarith [w3 (t - t')]
def aA (f:ℕ->O):ℕ->(ℕ->O)
 | 0=>aU
 | j+1=>ay f (aA f j)
lemma aH:aD aU:= by
 refine ⟨by simp[aU],xU (s:={1}) fun n hn=>by simp[aU,y6.not.mp hn]⟩
lemma bO:ab aU=1:= by
 unfold ab;rw[A3 1 (fun n hn=>by simp[aU,hn])];simp[aU,cG]
lemma al {a b:ℕ->O} (ha:aD a) (hb:aD b):aD (fun n=>a n - b n):= by
 refine ⟨by simp[ha.1,hb.1],(ha.2.add hb.2).of_nonneg_of_le (fun _=>w4 (w3 _) (ad _))
  fun n=>by rw[<-BF];exact xa (BY _ _) (ad n)⟩
lemma av {a b:ℕ->O} (ha:aD a) (hb:aD b):
  ab (fun n=>a n+b n)<=ab a+ab b:= by
 unfold ab;rw[<-ha.2.tsum_add hb.2]
 exact ((ha.2.add hb.2).of_nonneg_of_le (fun _=>w4 (w3 _) (ad _))
  fun n=>by rw[<-BF];exact xa (Au _ _) (ad n)).tsum_le_tsum
  (fun n=>by rw[<-BF];exact xa (Au _ _) (ad n)) (ha.2.add hb.2)
lemma cr {a b:ℕ->O} (ha:aD a) (hb:aD b):
  ab (fun n=>a n - b n)<=ab a+ab b:= by
 unfold ab;rw[<-ha.2.tsum_add hb.2]
 exact (al ha hb).2.tsum_le_tsum
  (fun n=>by rw[<-BF];exact xa (BY _ _) (ad n)) (ha.2.add hb.2)
lemma bF {p:ℕ} (hp:p.Prime) (t:O) (j n:ℕ) (h:aA (aI p t) j n≠0):
  n≠0/\n=p ^ (n.factorization p)/\j<=n.factorization p:= by
 induction j generalizing n with
 | zero=>
  simp only[aA,aU] at h;have cR:n=1:=by{by_contra cP;exact h (if_neg cP)};subst cR;simp
 | succ m ih=>
  simp only[aA,ay] at h;obtain ⟨d,hd,cP⟩:=Finset.exists_ne_zero_of_sum_ne_zero h;have tg:aI p t d≠0:=left_ne_zero_of_mul cP;have kk:aA (aI p t) m (n/d)≠0:=right_ne_zero_of_mul cP;have ⟨iC,hqpow,hqle⟩:=ih (n/d) kk;have hdvd:d∣n:=yx hd;have dg:d*(n/d)=n:=Nat.mul_div_cancel' hdvd;have ⟨e,kS,hdeq⟩:∃e:ℕ,1<=e/\d=p ^ e:=by{unfold aI at tg;by_cases h1:d=p;{exact ⟨1,le_rfl,by simp[h1]⟩};{by_cases h2:d=p ^ 24;{exact ⟨24,by norm_num,h2⟩};{by_cases h3:d=p ^ 25;{exact ⟨25,by norm_num,h3⟩};{simp[h1,h2,h3] at tg}}}}
  have kG:n=p ^ (e+(n/d).factorization p):=calc
   n=d*(n/d):=dg.symm
   _=p ^ e*p ^ (n/d).factorization p:=congr_arg₂ (· * ·) hdeq hqpow
   _=p ^ (e+(n/d).factorization p):=(BE _ _ _).symm
  have dO:n.factorization p=e+(n/d).factorization p:= by
   conv_lhs=>rw[kG]
   rw[Nat.Prime.factorization_pow hp];simp
  refine ⟨by rw[kG];exact yZ _ hp.ne_zero,by rw[dO];exact kG,by omega⟩
lemma aM {p:ℕ} (hp:p.Prime) (t:O) (n:ℕ):
  (∑j∈range (n+1),aA (aI p t) j n)=ap p t n:= by
 have tj:∀m:ℕ,(∑j∈range (m+1),aA (aI p t) j m)=
   aU m+ay (aI p t) (fun k=>∑j∈range (k+1),aA (aI p t) j k) m:= by
  intro m;rw[sum_range_succ'];simp only[aA];rw[AM];congr 1;unfold ay
  have ey:∑j∈range m,∑d∈m.divisors,aI p t d*aA (aI p t) j (m/d)=
    ∑d∈m.divisors,aI p t d *∑j∈range m,aA (aI p t) j (m/d):= by
   rw[B7];refine xv rfl fun d _=>(yX _ _ _).symm
  rw[ey]
  refine xv rfl fun d hd=>?_
  by_cases hd1:d=1
  {subst hd1;have fK:(1:ℕ)≠p ^ 24:=Cc (zw hp.one_lt (by norm_num));have fh:(1:ℕ)≠p ^ 25:=Cc (zw hp.one_lt (by norm_num));simp[aI,hp.ne_one.symm,fK,fh]};congr 1
  have h6:∀j k:ℕ,k<j->aA (aI p t) j k=0:=by{intro j k wJ;by_contra cP;have ⟨q6,c9,cZ⟩:=bF hp t j k cP;have:k.factorization p<k:=by{have:=Nat.lt_pow_self (n:=k.factorization p) hp.one_lt;linarith [show p ^ k.factorization p=k from c9.symm]};omega}
  have fu:m≠0:=fun h0=>by subst h0;simp at hd
  have hd_gt1:1<d:=by{have:=Nat.pos_of_mem_divisors hd;omega};have we:m/d+1<=m:=Nat.succ_le_of_lt (Nat.div_lt_self (xb fu) hd_gt1);rw[<-At (Finset.range_mono we)];intro j hj dd
  have:m/d<j:=by simp only[xJ] at hj dd;omega
  exact h6 j (m/d) this
 by_cases hgood:n≠0/\n=p ^ (n.factorization p)
 ·
  rw[ap,if_pos ⟨hp,hgood.1,hgood.2⟩]
  have nB:∀k:ℕ,(∑j∈range (p ^ k+1),aA (aI p t) j (p ^ k))=au t k:= by
   intro k
   induction k using Di with
   | ind k ih=>
    rw[tj (p ^ k)]
    cases k with
    | zero=>
     have m2:(1:ℕ)≠p:=hp.ne_one.symm;have qT:(1:ℕ)≠p ^ 24:=Cc (zw hp.one_lt (by norm_num));have ru:(1:ℕ)≠p ^ 25:=Cc (zw hp.one_lt (by norm_num));simp[aU,ay,aI,m2,qT,ru,bp]
    | succ r=>
     have lG:p ^ (r+1)≠1:=zE (zw hp.one_lt (by omega))
     have hdiv_eval:∀e:ℕ,1<=e->
       (if p ^ e∈(p ^ (r+1)).divisors then
        aI p t (p ^ e) *∑j∈range (p ^ (r+1)/p ^ e+1),aA (aI p t) j (p ^ (r+1)/p ^ e)
       else 0)=
       if e<=r+1 then aI p t (p ^ e)*au t (r+1 - e) else 0:= by
      intro e he;by_cases her:e<=r+1
      {rw[if_pos her,if_pos (zM.mpr ⟨Nat.pow_dvd_pow p her,yZ _ hp.ne_zero⟩)];have hq:p ^ (r+1)/p ^ e=p ^ (r+1 - e):=Nat.pow_div her hp.pos;rw[hq,ih (r+1 - e) (by omega)]};{rw[if_neg her,if_neg];intro hm;exact her ((Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp (zM.mp hm).1)}
     have ij:p≠p ^ 24:=fun h=>by{have:=x7 hp.one_lt (by norm_num:1<24);rw[BD] at this;exact Cc this h};have ir:p≠p ^ 25:=fun h=>by{have:=x7 hp.one_lt (by norm_num:1<25);rw[BD] at this;exact Cc this h};have il:p ^ 24≠p ^ 25:=fun h=>by{have:=x7 hp.one_lt (by norm_num:24<25);exact Cc this h}
     have du:ay (aI p t) (fun m=>∑j∈range (m+1),aA (aI p t) j m) (p ^ (r+1))=
       ∑d∈({p,p ^ 24,p ^ 25}:Finset ℕ),
        if d∈(p ^ (r+1)).divisors then
         aI p t d *∑j∈range (p ^ (r+1)/d+1),aA (aI p t) j (p ^ (r+1)/d)
        else 0:= by
      unfold ay;rw[<-BG]
      refine (At (fun d hd=>?_) (fun d hd dd=>?_)).symm
      {exact (xe.mp hd).2};{simp only[xe,y2,y6,not_and] at dd;have:aI p t d=0:=by{unfold aI;by_cases h1:d=p;{exact absurd hd (dd (Or.inl h1) |>.elim)};{by_cases h2:d=p ^ 24;{exact absurd hd (dd (Or.inr (Or.inl h2)) |>.elim)};{by_cases h3:d=p ^ 25;{exact absurd hd (dd (Or.inr (Or.inr h3)) |>.elim)};{simp[h1,h2,h3]}}}};simp[this]}
     simp only[aU,if_neg lG,zero_add];rw[du];rw[yQ (by simp[ij,ir]),yQ (by simp[il]),ED];have h1:=hdiv_eval 1 le_rfl;simp only[BD,Nat.le_add_left,AO,zR] at h1;have fK:=hdiv_eval 24 (by norm_num);have fh:=hdiv_eval 25 (by norm_num);rw[h1,fK,fh];simp only[aI,AO,if_neg ij.symm,if_neg ir.symm,if_neg il.symm,au];split_ifs <;> ring
  have cK:=nB (n.factorization p);rw[<-hgood.2] at cK;exact cK
 ·
  have dd:¬ (p.Prime/\n≠0/\n=p ^ n.factorization p):=fun hh=>hgood ⟨hh.2.1,hh.2.2⟩;rw[ap,if_neg dd]
  refine Ae fun j _=>?_
  by_contra cP;have ⟨cL,c9,_⟩:=bF hp t j n cP;exact hgood ⟨cL,c9⟩
lemma bE {p:ℕ} (hp:p.Prime) {t t' β:O}
  (hβ:β < 1)
  (ht:(1+2 ^ (-13:O))*(|t| * ag p)+(p:O) ^ (-(15:O))<=β)
  (ht':(1+2 ^ (-13:O))*(|t'| * ag p)+(p:O) ^ (-(15:O))<=β):
  aD (ap p t)/\
  ab (ap p t)<=(1 - β)⁻¹/\
  ab (fun n=>ap p t n - aU n)<=β / (1 - β)/\
  ab (fun n=>ap p t n - aU n - aI p t n)<=β ^ 2/(1 - β)/\
  ab (fun n=>ap p t n - ap p t' n)<=(1+2 ^ (-13:O))*(|t - t'| * ag p)/(1 - β) ^ 2/\
  ab (fun n=>(ap p t n - aU n - aI p t n) - (ap p t' n - aU n - aI p t' n))<=(1+2 ^ (-13:O))*(|t - t'| * ag p)*((1 - β) ^ (-2:ℤ) - 1):= by
 have nm:0<=ag p:=ad p
 have hβ0:0<=β:=Bd (zO (w4 (by positivity) (w4 (w3 _) nm))
  (w7 (zn _) _)) ht
 have h1β:0<1 - β:=by{linarith};set dp:O:=(1+2 ^ (-13:O))*(|t - t'| * ag p);have hdp0:0<=dp:=w4 (by positivity) (w4 (w3 _) nm);have jh:aD (aI p t)/\ab (aI p t)<=β:=⟨bD hp t,(bZ hp t).trans ht⟩;have hBt':aD (aI p t')/\ab (aI p t')<=β:=⟨bD hp t',(bZ hp t').trans ht'⟩;have o5:ab (fun n=>aI p t n - aI p t' n)<=dp:=ca hp t t'
 have dt:∀j:ℕ,aD (aA (aI p t) j)/\ab (aA (aI p t) j)<=β ^ j:= by
  intro j;induction j with
  | zero=>exact ⟨aH,by simp[aA,bO]⟩
  | succ m ih=>
   have ⟨hw,hF⟩:=aT jh.1 ih.1;exact ⟨hw,hF.trans (by rw[pow_succ'];exact mul_le_mul jh.2 ih.2 (by exact yl fun _=>w4 (w3 _) (ad _)) hβ0)⟩
 have hcp_bd':∀j:ℕ,aD (aA (aI p t') j)/\ab (aA (aI p t') j)<=β ^ j:= by
  intro j;induction j with
  | zero=>exact ⟨aH,by simp[aA,bO]⟩
  | succ m ih=>
   have ⟨hw,hF⟩:=aT hBt'.1 ih.1;exact ⟨hw,hF.trans (by rw[pow_succ'];exact mul_le_mul hBt'.2 ih.2 (by exact yl fun _=>w4 (w3 _) (ad _)) hβ0)⟩
 have er:∀j:ℕ,
   ab (fun n=>aA (aI p t) j n - aA (aI p t') j n)<=(j:O) * β ^ (j - 1)*dp:= by
  intro j;induction j with
  | zero=>simp[aA,ab]
  | succ m ih=>
   have hdecomp:(fun n=>aA (aI p t) (m+1) n - aA (aI p t') (m+1) n)=
     fun n=>ay (fun k=>aI p t k - aI p t' k) (aA (aI p t) m) n+ay (aI p t') (fun k=>aA (aI p t) m k - aA (aI p t') m k) n:= by
    ext n;simp only[aA,ay,<-yh,<-yB]
    refine xv rfl fun d _=>by ring
   rw[hdecomp];have hd1:=aT (al jh.1 hBt'.1) (dt m).1;have hd2:=aT hBt'.1 (al (dt m).1 (hcp_bd' m).1)
   refine (av hd1.1 hd2.1).trans ?_
   have h1:=hd1.2.trans (mul_le_mul o5 (dt m).2
    (yl fun _=>w4 (w3 _) (ad _)) hdp0)
   have h2:=hd2.2.trans (mul_le_mul hBt'.2 ih
    (yl fun _=>w4 (w3 _) (ad _)) hβ0)
   cases m with
   | zero=>simp at h1 h2 ⊢;linarith
   | succ r=>
    simp only[zR,B1,A2] at h2 ⊢
    calc
     _<=dp * β ^ (r+1)+β * (((r:O)+1) * β ^ r*dp):=xL h1 h2
     _=(((r:O)+1)+1) * β ^ (r+1)*dp:=by rw[pow_succ'];ring
 have ep:∀(f:ℕ->O) (g:ℕ->ℕ->O) (j0:ℕ) (B:ℕ->O),
   f 0=0->
   (∀n,f n=∑j∈range (n+1),if j0<=j then g j n else 0)->
   (∀j,aD (g j))->
   (∀j,j0<=j->ab (g j)<=B j)->
   (∀j,0<=B j)->
   Summable B->
   aD f/\ab f<=∑' j,if j0<=j then B j else 0:= by
  intro f g j0 B nQ sQ uR vH rC vY
  have iu:∀S:Finset ℕ,∑n∈S,|f n| * ag n<=∑' j,if j0<=j then B j else 0:= by
   intro S;set M:=S.sup id+1
   calc
    ∑n∈S,|f n| * ag n <=∑n∈S,∑j∈range M,if j0<=j then |g j n| * ag n else 0:= by
     refine yb fun n hn=>?_
     rw[sQ n]
     have h1:|∑j∈range (n+1),if j0<=j then g j n else 0| * ag n<=
       ∑j∈range (n+1),if j0<=j then |g j n| * ag n else 0:= by
      refine (xa (ym _ _) (ad n)).trans ?_
      rw[Bn];refine Be (xv rfl fun j _=>by split_ifs <;> simp)
     refine h1.trans (yr ?_ fun _ _ _=>by
      split_ifs
      {exact w4 (w3 _) (ad _)}
      ·
       exact le_rfl)
     exact Finset.range_mono (Nat.succ_le_succ (Am (f:=id) hn))
    _=∑j∈range M,if j0<=j then∑n∈S,|g j n| * ag n else 0:= by
     rw[B7]
     refine xv rfl fun j _=>by split_ifs <;> simp
    _<=∑j∈range M,if j0<=j then B j else 0:= by
     refine yb fun j _=>?_
     split_ifs with hj
     {exact ((uR j).2.sum_le_tsum S (fun _ _=>w4 (w3 _) (ad _))).trans (vH j hj)};{rfl}
    _<=∑' j,if j0<=j then B j else 0:=
     (vY.of_nonneg_of_le (fun j=>by split_ifs;exact rC j;exact le_rfl)
      (fun j=>by split_ifs;exact le_rfl;exact rC j)).sum_le_tsum _
      (fun j _=>by split_ifs;exact rC j;exact le_rfl)
  have dX:=yg (fun _=>w4 (w3 _) (ad _)) iu;exact ⟨⟨nQ,dX⟩,dX.tsum_le_of_sum_le iu⟩
 have dw:HasSum (fun j:ℕ=>β ^ j) (1 - β)⁻¹:=zl hβ0 hβ
 have gi:HasSum (fun j:ℕ=>(j+1:O) * β ^ j) ((1 - β) ^ 2)⁻¹:= by
  have h:=hasSum_coe_mul_geometric_of_norm_lt_one (by rwa [xs hβ0]:‖β‖<1);have ib:=h.add dw;have gP:β / (1 - β) ^ 2+(1 - β)⁻¹=((1 - β) ^ 2)⁻¹:=by{field_simp [h1β.ne'];ring};rw[<-gP]
  exact ib.congr_fun fun j=>by ring
 have dS:Summable (fun j:ℕ=>(j:O) * β ^ (j - 1)*dp):= by
  refine (yO 1).mp ?_
  exact (gi.mul_right dp).summable.congr fun j=>by push_cast;ring
 have ii:(p ^ 24:ℕ)≠0:=yZ 24 hp.ne_zero;have iw:(p ^ 25:ℕ)≠0:=yZ 25 hp.ne_zero
 have h1:=ep (ap p t) (aA (aI p t)) 0 (fun j=>β ^ j)
  (by simp[ap])
  (fun n=>by simpa using (aM hp t n).symm)
  (fun j=>(dt j).1) (fun j _=>(dt j).2) (fun j=>by positivity) dw.summable
 have h2:=ep (fun n=>ap p t n - aU n) (aA (aI p t)) 1 (fun j=>β ^ j)
  (by simp[ap,aU])
  (fun n=>by
   rw[<-aM hp t n,sum_range_succ',sum_range_succ']
   simp[aA,show∀j,(1<=j+1) by omega])
  (fun j=>(dt j).1) (fun j _=>(dt j).2) (fun j=>by positivity) dw.summable
 have h3:=ep (fun n=>ap p t n - aU n - aI p t n) (aA (aI p t)) 2 (fun j=>β ^ j)
  (by simp[ap,aU,aI,hp.ne_zero.symm,ii.symm,iw.symm])
  (fun n=>by
   rw[<-aM hp t n]
   cases n with
   | zero=>simp[aA,aU,aI,hp.ne_zero.symm,ii.symm,iw.symm]
   | succ m=>
    rw[sum_range_succ',sum_range_succ',sum_range_succ',sum_range_succ']
    have s1:ay (aI p t) aU (m+1)=aI p t (m+1):= by
     unfold ay aU;rw[yq (m+1)]
     {simp[D6 (CV m)]}
     ·
      intro d hd cP
      have hq:(m+1)/d≠1:=fun h=>cP (by
       have:=Nat.mul_div_cancel' (yx hd);rw[h,yK] at this;exact this)
      simp[hq]
     {intro h;exact absurd (zM.mpr ⟨dvd_refl _,BO m⟩) h}
    simp only[aA,s1,Nat.not_le_of_lt (by norm_num:0<2),
     Nat.not_le_of_lt (by norm_num:1<2),zp,add_zero,
     show∀j,2<=j+2 by omega,AO]
    ring)
  (fun j=>(dt j).1) (fun j _=>(dt j).2) (fun j=>by positivity) dw.summable
 have h4:=ep (fun n=>ap p t n - ap p t' n)
  (fun j n=>aA (aI p t) j n - aA (aI p t') j n) 1 (fun j=>(j:O) * β ^ (j - 1)*dp)
  (by simp[ap])
  (fun n=>by
   rw[<-aM hp t n,<-aM hp t' n,<-yh,sum_range_succ',sum_range_succ']
   simp[aA,show∀j,1<=j+1 by omega])
  (fun j=>al (dt j).1 (hcp_bd' j).1) (fun j _=>er j)
  (fun j=>by positivity) dS
 have h5:=ep (fun n=>(ap p t n - aU n - aI p t n) - (ap p t' n - aU n - aI p t' n))
  (fun j n=>aA (aI p t) j n - aA (aI p t') j n) 2 (fun j=>(j:O) * β ^ (j - 1)*dp)
  (by simp[ap,aU,aI,hp.ne_zero.symm,ii.symm,iw.symm])
  (fun n=>by
   rw[<-aM hp t n,<-aM hp t' n]
   cases n with
   | zero=>simp[aA,aU,aI,hp.ne_zero.symm,ii.symm,iw.symm]
   | succ m=>
    have gQ:∀s:O,ay (aI p s) aU (m+1)=aI p s (m+1):=fun s=>by
     unfold ay aU;rw[yq (m+1)]
     {simp[D6 (CV m)]}
     ·
      intro d hd cP
      have hq:(m+1)/d≠1:=fun h=>cP (by
       have:=Nat.mul_div_cancel' (yx hd);rw[h,yK] at this;exact this)
      simp[hq]
     {intro h;exact absurd (zM.mpr ⟨dvd_refl _,BO m⟩) h}
    have de:∀s:O,
      (∑j∈range (m+2),aA (aI p s) j (m+1)) - aU (m+1) - aI p s (m+1)=∑j∈range (m+2),if 2<=j then aA (aI p s) j (m+1) else 0:=fun s=>by
     rw[sum_range_succ',sum_range_succ']
     conv_rhs=>rw[sum_range_succ',sum_range_succ']
     simp only[aA,gQ s,show ¬ (2<=0) by omega,show ¬ (2<=1) by omega,zp,add_zero,show∀j,2<=j+2 by omega,AO]
     ring
    rw[de t,de t',<-yh]
    refine xv rfl fun j _=>by split_ifs <;> ring)
  (fun j=>al (dt j).1 (hcp_bd' j).1) (fun j _=>er j)
  (fun j=>by positivity) dS
 refine ⟨h1.1,?_,?_,?_,?_,?_⟩
 {simpa[dw.tsum_eq] using h1.2}
 ·
  refine h2.2.trans (Be ?_)
  have:=dw.tsum_eq;rw[dw.summable.tsum_eq_zero_add] at this
  have dA:(∑' j:ℕ,if 1<=j then β ^ j else 0)=∑' j:ℕ,β ^ (j+1):= by
   have hs:Summable (fun j:ℕ=>if 1<=j then β ^ j else 0):=dw.summable.of_nonneg_of_le (fun _=>by split_ifs <;> positivity) (fun _=>by split_ifs <;> [rfl;positivity])
   rw[hs.tsum_eq_zero_add];simp
  rw[dA];simp only[Eq] at this;have rr:∑' j:ℕ,β ^ (j+1)=(1 - β)⁻¹ - 1:=by{linarith};rw[rr];field_simp [h1β.ne'];ring
 ·
  refine h3.2.trans (Be ?_)
  have dA:(∑' j:ℕ,if 2<=j then β ^ j else 0)=∑' j:ℕ,β ^ (j+2):= by
   have hs:Summable (fun j:ℕ=>if 2<=j then β ^ j else 0):=dw.summable.of_nonneg_of_le (fun _=>by split_ifs <;> positivity) (fun _=>by split_ifs <;> [rfl;positivity])
   rw[hs.tsum_eq_zero_add];simp only[show ¬ (2<=0) by omega,zp,zero_add]
   have hs':=(yO 1).mpr hs
   rw[hs'.tsum_eq_zero_add];simp only[show ¬ (2<=1) by omega,zp,zero_add]
   refine xD fun j=>by simp[show 2<=j+1+1 by omega,add_assoc]
  rw[dA,show (fun j:ℕ=>β ^ (j+2))=fun j=>β ^ 2 * β ^ j by ext j;rw[BE];ring,tsum_mul_left,dw.tsum_eq]
  field_simp [h1β.ne']
 ·
  refine h4.2.trans (Be ?_)
  have hs:Summable (fun j:ℕ=>if 1<=j then (j:O) * β ^ (j - 1)*dp else 0):=dS.of_nonneg_of_le (fun _=>by split_ifs <;> positivity) (fun _=>by split_ifs <;> [rfl;positivity])
  rw[hs.tsum_eq_zero_add];simp only[show ¬ (1<=0) by omega,zp,zero_add,zR]
  have cK:=(gi.mul_right dp).tsum_eq
  convert cK using 1
  ·
   refine xD fun j=>by simp[show 1<=j+1 by omega]
  {field_simp [h1β.ne']}
 ·
  refine h5.2.trans (Be ?_)
  have hs:Summable (fun j:ℕ=>if 2<=j then (j:O) * β ^ (j - 1)*dp else 0):=dS.of_nonneg_of_le (fun _=>by split_ifs <;> positivity) (fun _=>by split_ifs <;> [rfl;positivity])
  rw[hs.tsum_eq_zero_add];simp only[show ¬ (2<=0) by omega,zp,zero_add]
  have hs':=(yO 1).mpr hs
  rw[hs'.tsum_eq_zero_add];simp only[show ¬ (2<=1) by omega,zp,zero_add]
  have cK:=(gi.mul_right dp).tsum_eq;rw[(gi.mul_right dp).summable.tsum_eq_zero_add] at cK;simp only[DM,zero_add,Eq,yK,ya] at cK
  have dA:(∑' j:ℕ,if 2<=j+1+1 then ((j+1+1:ℕ):O) * β ^ (j+1+1 - 1)*dp else 0)=
    ((1 - β) ^ 2)⁻¹ * dp - dp:= by
   have:(∑' j:ℕ,((j+1+1:ℕ):O) * β ^ (j+1)*dp)=((1 - β) ^ 2)⁻¹ * dp - dp:= by
    linarith [cK,show (∑' j:ℕ,((j+1+1:ℕ):O) * β ^ (j+1)*dp)=∑' j:ℕ,(((j+1:ℕ):O)+1) * β ^ (j+1)*dp by refine xD fun j=>by push_cast;ring]
   simpa[show∀j,2<=j+1+1 by omega] using this
  rw[dA,show (1 - β) ^ (-2:ℤ)=((1 - β) ^ 2)⁻¹ by norm_cast]
  ring
def ak (M:ℕ) (c:ℕ->O):ℕ->O:=
 match M with
 | 0=>aU
 | m+1=>if (m+1).Prime then ay (ak m c) (ap (m+1) (c (m+1))) else ak m c
def aG (c:ℕ->O) (n:ℕ):O:=
 if n=0 then 0 else∏p∈n.primeFactors,au (c p) (n.factorization p)
lemma bq (M:ℕ) (c:ℕ->O) (n:ℕ):
  ak M c n=if n≠0/\∀p∈n.primeFactors,p<=M then aG c n else 0:= by
 induction M generalizing n with
 | zero=>
  by_cases hn:n=1;{subst hn;simp[ak,aU,aG]};{simp only[ak,aU,if_neg hn];split_ifs with h;{exfalso;have iV:n.primeFactors=∅:=Finset.eq_empty_iff_forall_notMem.mpr fun p hp=>by{have:=h.2 p hp;have:=(x8.mp hp).1.two_le;omega};exact hn ((Nat.primeFactors_eq_empty.mp iV).resolve_left h.1)};{rfl}}
 | succ m ih=>
  simp only[ak];by_cases hp:(m+1).Prime
  ·
   rw[if_pos hp];by_cases cL:n=0
   {subst cL;simp[ay]}
   ·
    unfold ay;by_cases dl:∀q∈n.primeFactors,q<=m+1
    ·
     rw[if_pos ⟨cL,dl⟩];set e:ℕ:=n.factorization (m+1);set q0:ℕ:=(m+1) ^ e;set n':ℕ:=n/q0;have nE:q0∣n:=Nat.ordProj_dvd n (m+1);have dg:n' * q0=n:=CK nE;have hn'0:n'≠0:=by{intro h;rw[h,zo] at dg;exact cL dg.symm}
     have i8:∑d∈n.divisors,ak m c d*ap (m+1) (c (m+1)) (n/d)=
       ak m c n' * ap (m+1) (c (m+1)) q0:= by
      rw[yq n']
      {rw[Nat.div_eq_of_eq_mul_left (xb hn'0) (by rw[zF];exact dg.symm)]}
      ·
       intro d hd cP;by_cases h1:ak m c d=0
       {simp[h1]}
       ·
        by_cases h2:ap (m+1) (c (m+1)) (n/d)=0;{simp[h2]}
        ·
         exfalso;apply cP;rw[ih d] at h1;have hd_spec:d≠0/\∀r∈d.primeFactors,r<=m:=by{by_contra hh;rw[if_neg hh] at h1;exact h1 rfl};have fy:(n/d)≠0/\n/d=(m+1) ^ ((n/d).factorization (m+1)):=by{by_contra hh;rw[ap,if_neg (fun h'=>hh h'.2)] at h2;exact h2 rfl};have hdn:d*(n/d)=n:=Nat.mul_div_cancel' (yx hd);have pd:(m+1) ∉ d.primeFactors:=fun hm=>by{have:=hd_spec.2 (m+1) hm;omega}
         have rg:n.factorization (m+1)=(n/d).factorization (m+1):= by
          conv_lhs=>rw[<-hdn]
          rw[B8 hd_spec.1 fy.1,Finsupp.add_apply]
          have:d.factorization (m+1)=0:=
           Nat.factorization_eq_zero_of_not_dvd fun hdvd=>
            pd (x8.mpr ⟨hp,hdvd,hd_spec.1⟩)
          rw[this,zero_add]
         have rA:n/d=q0:=by{rw[fy.2,<-rg]};rw[rA] at hdn;exact Nat.eq_of_mul_eq_mul_right (Ao hp.pos e) (hdn.trans dg.symm)
      {intro h;exact absurd (zM.mpr ⟨⟨q0,dg.symm⟩,cL⟩) h}
     rw[i8];have hall':∀r∈n'.primeFactors,r<=m:=by{intro r hr;have uY:r∣n:=(x8.mp hr).2.1.trans ⟨q0,dg.symm⟩;have cZ:=dl r (x8.mpr ⟨(x8.mp hr).1,uY,cL⟩);have vn:r≠m+1:=fun cK=>by{rw[cK] at hr;exact Nat.not_dvd_ordCompl hp cL (x8.mp hr).2.1};omega};rw[ih n',if_pos ⟨hn'0,hall'⟩]
     have me:ap (m+1) (c (m+1)) q0=au (c (m+1)) e:= by
      rw[ap,if_pos ⟨hp,yZ e hp.ne_zero,by
       rw[Nat.Prime.factorization_pow hp,Finsupp.single_eq_same]⟩]
      rw[Nat.Prime.factorization_pow hp,Finsupp.single_eq_same]
     rw[me];simp only[aG,if_neg hn'0,if_neg cL];by_cases he0:e=0
     {have km:q0=1:=by{simp[q0,he0]};have hn'eq:n'=n:=by{rw[km,yK] at dg;exact dg};rw[he0,bp,yK,hn'eq]}
     ·
      have pQ:n.primeFactors=insert (m+1) n'.primeFactors:=by{rw[<-dg,Nat.primeFactors_mul hn'0 (yZ e hp.ne_zero),Ez (m+1) he0,hp.primeFactors];ext r;simp};have j9:(m+1) ∉ n'.primeFactors:=fun hm=>by{have:=hall' (m+1) hm;omega};rw[pQ,Finset.prod_insert j9,zF];congr 1
      refine zN rfl fun r hr=>?_
      have rb:r≠m+1:=fun h=>j9 (h ▸ hr);congr 1
      conv_rhs=>rw[<-dg]
      rw[B8 hn'0 (yZ e hp.ne_zero),Finsupp.add_apply,Nat.Prime.factorization_pow hp,Finsupp.single_eq_of_ne rb,add_zero]
    ·
     push Not at dl;obtain ⟨r,hr,wt⟩:=dl
     simp only[ne_eq,cL,not_false_eq_true,show ¬∀q∈n.primeFactors,q<=m+1 by
      intro hh;linarith [hh r hr],and_false,zp]
     refine Ae fun d hd=>?_
     by_cases h1:ak m c d=0;{simp[h1]};{by_cases h2:ap (m+1) (c (m+1)) (n/d)=0;{simp[h2]};{exfalso;rw[ih d] at h1;have hd_spec:d≠0/\∀q∈d.primeFactors,q<=m:=by{by_contra hh;rw[if_neg hh] at h1;exact h1 rfl};have fy:(n/d)≠0/\n/d=(m+1) ^ ((n/d).factorization (m+1)):=by{by_contra hh;rw[ap,if_neg (fun h'=>hh h'.2)] at h2;exact h2 rfl};have hdn:d*(n/d)=n:=Nat.mul_div_cancel' (yx hd);have ly:=(x8.mp hr).1;have o7:r∣d*(n/d):=by{rw[hdn];exact (x8.mp hr).2.1};rcases ly.dvd_mul.mp o7 with vK | uv;{have:=hd_spec.2 r (x8.mpr ⟨ly,vK,hd_spec.1⟩);omega};{rw[fy.2] at uv;have wl:r=m+1:=(yI ly hp).mp (ly.dvd_of_dvd_pow uv);omega}}}
  ·
   rw[if_neg hp];rw[ih n];congr 1;apply propext;constructor
   {intro ⟨h1,h2⟩;exact ⟨h1,fun r hr=>Bd (h2 r hr) (Nat.le_succ m)⟩}
   ·
    intro ⟨h1,h2⟩;exact ⟨h1,fun r hr=>by
     have:=h2 r hr;have cP:r≠m+1:=fun h=>hp (h ▸ (x8.mp hr).1)
     omega⟩
def aF (c:ℕ->O) (n:ℕ):O:=aG c n - aU n - c n
def aJ (M:ℕ) (c:ℕ->O) (n:ℕ):O:=∑p∈(Icc 1 M).filter Nat.Prime,aI p (c p) n
lemma aR {a b:ℕ->O} (ha:aD a) (hb:aD b):aD (fun n=>a n+b n):=
 ⟨by simp[ha.1,hb.1],(ha.2.add hb.2).of_nonneg_of_le (fun _=>w4 (w3 _) (ad _))
  fun n=>by rw[<-BF];exact xa (Au _ _) (ad n)⟩
lemma aw (a:ℕ->O):0<=ab a:=yl fun _=>w4 (w3 _) (ad _)
lemma bg (M:ℕ) (c:ℕ->O):aD (aJ M c):= by
 refine ⟨by simp[aJ];refine Ae fun p hp=>(bD (xe.mp hp).2 (c p)).1,?_⟩
 have hs:∀p∈(Icc 1 M).filter Nat.Prime,Summable (fun n=>|aI p (c p) n| * ag n):=fun p hp=>(bD (xe.mp hp).2 (c p)).2
 refine (D2 hs).of_nonneg_of_le (fun _=>w4 (w3 _) (ad _)) fun n=>?_
 calc
  |∑p∈(Icc 1 M).filter Nat.Prime,aI p (c p) n| * ag n <=(∑p∈(Icc 1 M).filter Nat.Prime,|aI p (c p) n|)*ag n:=xa (ym _ _) (ad n)
  _=∑p∈(Icc 1 M).filter Nat.Prime,|aI p (c p) n| * ag n:=Bn _ _ _
lemma bU (M:ℕ) (c:ℕ->O) (hc:aD c):
  ab (fun n=>aJ M c n - (if n.Prime/\n<=M then c n else 0))<=2 ^ (-13:O)*ab c+(1/25000:O):= by
 have d8:∀p∈(Icc 1 M).filter Nat.Prime,
   aD (fun n=>aI p (c p) n - (if n=p then c p else 0))/\
   ab (fun n=>aI p (c p) n - (if n=p then c p else 0))<=2 ^ (-13:O)*(|c p| * ag p)+(p:O) ^ (-(15:O)):= by
  intro p hp;have cQ:p.Prime:=(xe.mp hp).2
  have h1:p≠p ^ 24:= by
   have:p<p ^ 24:=by simpa using x7 cQ.one_lt (by norm_num:1<24)
   omega
  have h2:p≠p ^ 25:= by
   have:p<p ^ 25:=by simpa using x7 cQ.one_lt (by norm_num:1<25)
   omega
  have h3:p ^ 24≠p ^ 25:=by{intro h;have:=x7 cQ.one_lt (by norm_num:24<25);omega}
  have kK:(fun n=>aI p (c p) n - (if n=p then c p else 0))=
    fun n=>if n=p ^ 24 then -c p else if n=p ^ 25 then 1 else 0:= by
   ext n;unfold aI;by_cases dP:n=p
   {simp[dP,h1,h2]};{simp[dP]}
  rw[kK]
  refine ⟨⟨by simp[(yZ 24 cQ.ne_zero).symm,(yZ 25 cQ.ne_zero).symm],
   xU (s:={p ^ 24,p ^ 25}) fun n hn=>by
    simp only[y2,y6,not_or] at hn;simp[hn.1,hn.2]⟩,?_⟩
  unfold ab
  rw[zW (s:={p ^ 24,p ^ 25}) fun n hn=>by
   simp only[y2,y6,not_or] at hn;simp[hn.1,hn.2]]
  simp[yQ,h3,h3.symm]
  have ix:ag (p ^ 24)<=(2:O) ^ (-13:O)*ag p:= by
   simp only[ag,AP (by norm_num:24≠0),cQ.ne_zero,zp,xH]
   rw[<-w6 (p:O) 24,<-xi (by positivity),
    show ((24:ℕ):O)*(-(3:O)/5)=(-69:O)/5+-(3:O)/5 by norm_num,
    xd (AD.mpr cQ.pos)]
   exact xa
    ((xn (by norm_num) (by exact_mod_cast cQ.two_le) (by norm_num)).trans
     (w2 (by norm_num) (by norm_num)))
    (w7 (by positivity) _)
  have jp:ag (p ^ 25)=(p:O) ^ (-(15:O)):=by{simp only[ag,AP (by norm_num:25≠0),cQ.ne_zero,zp,xH];rw[<-w6 (p:O) 25,<-xi (by positivity)];congr 1;norm_num};have hw24':ag (p ^ 24)<=((2:O) ^ 13)⁻¹ * ag p:=by{rw[show ((2:O) ^ 13)⁻¹=(2:O) ^ (-13:O) by{norm_num}];exact ix};have hw25':ag (p ^ 25)=((p:O) ^ 15)⁻¹:=by{rw[jp,xu (zn p),show (15:O)=((15:ℕ):O) by{norm_num},w6]};rw[hw25'];have:=mul_le_mul_of_nonneg_left hw24' (w3 (c p));linarith
 have hdiff_eq:∀n,aJ M c n - (if n.Prime/\n<=M then c n else 0)=
   ∑p∈(Icc 1 M).filter Nat.Prime,(aI p (c p) n - (if n=p then c p else 0)):= by
  intro n;unfold aJ;rw[yh];congr 1;by_cases dP:n.Prime/\n<=M
  {rw[if_pos dP,yq n];{simp};{intro p _ cP;simp[cP.symm]};{intro h;exact absurd (xe.mpr ⟨xI.mpr ⟨dP.1.pos,dP.2⟩,dP.1⟩) h}}
  ·
   rw[if_neg dP];symm
   refine Ae fun p hp=>?_
   have cQ:=(xe.mp hp).2;have cZ:=(xI.mp (xe.mp hp).1).2;simp[show n≠p from fun h=>dP ⟨h ▸ cQ,h ▸ cZ⟩]
 have ej:∀S:Finset ℕ,
   ∑n∈S,|aJ M c n - (if n.Prime/\n<=M then c n else 0)| * ag n<=2 ^ (-13:O)*ab c+(1/25000:O):= by
  intro S
  calc
   ∑n∈S,|aJ M c n - (if n.Prime/\n<=M then c n else 0)| * ag n <=∑n∈S,∑p∈(Icc 1 M).filter Nat.Prime,
     |aI p (c p) n - (if n=p then c p else 0)| * ag n:= by
    refine yb fun n _=>?_
    rw[hdiff_eq n]
    exact (xa (ym _ _) (ad n)).trans_eq
     (Bn _ _ _)
   _=∑p∈(Icc 1 M).filter Nat.Prime,∑n∈S,|aI p (c p) n - (if n=p then c p else 0)| * ag n:=B7
   _<=∑p∈(Icc 1 M).filter Nat.Prime,(2 ^ (-13:O)*(|c p| * ag p)+(p:O) ^ (-(15:O))):=
    yb fun p hp=>
     ((d8 p hp).1.2.sum_le_tsum S (fun _ _=>w4 (w3 _) (ad _))).trans
      (d8 p hp).2
   _=2 ^ (-13:O)*(∑p∈(Icc 1 M).filter Nat.Prime,|c p| * ag p)+
     ∑p∈(Icc 1 M).filter Nat.Prime,(p:O) ^ (-(15:O)):= by
    rw[yB,yX]
   _<=2 ^ (-13:O)*ab c+(1/25000:O):= by
    have ⟨kt,hbp⟩:=bf
    refine xL
     (mul_le_mul_of_nonneg_left (hc.2.sum_le_tsum _ (fun _ _=>w4 (w3 _) (ad _)))
      (by positivity)) ?_
    calc
     ∑p∈(Icc 1 M).filter Nat.Prime,(p:O) ^ (-(15:O)) =∑p∈(Icc 1 M).filter Nat.Prime,(if p.Prime then (p:O) ^ (-(15:O)) else 0):=xv rfl fun p hp=>by rw[if_pos (xe.mp hp).2]
     _<=∑' n:ℕ,(if n.Prime then (n:O) ^ (-(15:O)) else 0):=kt.sum_le_tsum _ (fun _ _=>by split_ifs <;> positivity)
     _<=1/25000:=hbp
 have dX:=yg (fun _=>w4 (w3 _) (ad _)) ej;exact dX.tsum_le_of_sum_le ej
lemma bX (M:ℕ) (c c':ℕ->O) (hd:aD (fun n=>c n - c' n)):
  ab (fun n=>(aJ M c n - aJ M c' n) - (if n.Prime/\n<=M then c n - c' n else 0))<=2 ^ (-13:O)*ab (fun n=>c n - c' n):= by
 have d8:∀p∈(Icc 1 M).filter Nat.Prime,
   aD (fun n=>(aI p (c p) n - aI p (c' p) n) - (if n=p then c p - c' p else 0))/\
   ab (fun n=>(aI p (c p) n - aI p (c' p) n) - (if n=p then c p - c' p else 0))<=2 ^ (-13:O)*(|c p - c' p| * ag p):= by
  intro p hp;have cQ:p.Prime:=(xe.mp hp).2
  have h1:p≠p ^ 24:= by
   have:p<p ^ 24:=by simpa using x7 cQ.one_lt (by norm_num:1<24)
   omega
  have h2:p≠p ^ 25:= by
   have:p<p ^ 25:=by simpa using x7 cQ.one_lt (by norm_num:1<25)
   omega
  have h3:p ^ 24≠p ^ 25:=by{intro h;have:=x7 cQ.one_lt (by norm_num:24<25);omega}
  have kK:(fun n=>(aI p (c p) n - aI p (c' p) n) - (if n=p then c p - c' p else 0))=
    fun n=>if n=p ^ 24 then -(c p - c' p) else 0:= by
   ext n;unfold aI;by_cases dP:n=p
   {simp[dP,h1]};{by_cases fK:n=p ^ 24;{simp[fK,h1.symm];ring};{by_cases fh:n=p ^ 25 <;> simp[dP,fK,fh,h2.symm,h3.symm]}}
  rw[kK]
  refine ⟨⟨by simp[(yZ 24 cQ.ne_zero).symm],xU (s:={p ^ 24}) fun n hn=>by simp[y6.not.mp hn]⟩,?_⟩
  unfold ab
  rw[A3 (p ^ 24) (fun n hn=>by simp[hn])]
  simp only[AO,Aa]
  have ix:ag (p ^ 24)<=(2:O) ^ (-13:O)*ag p:= by
   simp only[ag,AP (by norm_num:24≠0),cQ.ne_zero,zp,xH]
   rw[<-w6 (p:O) 24,<-xi (by positivity),
    show ((24:ℕ):O)*(-(3:O)/5)=(-69:O)/5+-(3:O)/5 by norm_num,
    xd (AD.mpr cQ.pos)]
   exact xa
    ((xn (by norm_num) (by exact_mod_cast cQ.two_le) (by norm_num)).trans
     (w2 (by norm_num) (by norm_num)))
    (w7 (by positivity) _)
  nlinarith [w3 (c p - c' p)]
 have hdiff_eq:∀n,(aJ M c n - aJ M c' n) - (if n.Prime/\n<=M then c n - c' n else 0)=
   ∑p∈(Icc 1 M).filter Nat.Prime,((aI p (c p) n - aI p (c' p) n) - (if n=p then c p - c' p else 0)):= by
  intro n;unfold aJ
  have vl:(if n.Prime/\n<=M then c n - c' n else 0)=
    ∑p∈(Icc 1 M).filter Nat.Prime,(if n=p then c p - c' p else 0):= by
   by_cases dP:n.Prime/\n<=M;{rw[if_pos dP,yq n];{simp};{intro p _ cP;simp[cP.symm]};{intro h;exact absurd (xe.mpr ⟨xI.mpr ⟨dP.1.pos,dP.2⟩,dP.1⟩) h}}
   ·
    rw[if_neg dP];symm
    refine Ae fun p hp=>?_
    have cQ:=(xe.mp hp).2;have cZ:=(xI.mp (xe.mp hp).1).2;simp[show n≠p from fun h=>dP ⟨h ▸ cQ,h ▸ cZ⟩]
  rw[vl,<-yh,<-yh]
 have ej:∀S:Finset ℕ,
   ∑n∈S,|(aJ M c n - aJ M c' n) - (if n.Prime/\n<=M then c n - c' n else 0)| * ag n<=2 ^ (-13:O)*ab (fun n=>c n - c' n):= by
  intro S
  calc
   ∑n∈S,|(aJ M c n - aJ M c' n) - (if n.Prime/\n<=M then c n - c' n else 0)| * ag n <=∑n∈S,∑p∈(Icc 1 M).filter Nat.Prime,
     |(aI p (c p) n - aI p (c' p) n) - (if n=p then c p - c' p else 0)| * ag n:= by
    refine yb fun n _=>?_
    rw[hdiff_eq n]
    exact (xa (ym _ _) (ad n)).trans_eq
     (Bn _ _ _)
   _=∑p∈(Icc 1 M).filter Nat.Prime,∑n∈S,|(aI p (c p) n - aI p (c' p) n) - (if n=p then c p - c' p else 0)| * ag n:=B7
   _<=∑p∈(Icc 1 M).filter Nat.Prime,2 ^ (-13:O)*(|c p - c' p| * ag p):=
    yb fun p hp=>
     ((d8 p hp).1.2.sum_le_tsum S (fun _ _=>w4 (w3 _) (ad _))).trans
      (d8 p hp).2
   _=2 ^ (-13:O) *∑p∈(Icc 1 M).filter Nat.Prime,|c p - c' p| * ag p:=(yX _ _ _).symm
   _<=2 ^ (-13:O)*ab (fun n=>c n - c' n):=
    mul_le_mul_of_nonneg_left (hd.2.sum_le_tsum _ (fun _ _=>w4 (w3 _) (ad _)))
     (by positivity)
 have dX:=yg (fun _=>w4 (w3 _) (ad _)) ej;exact dX.tsum_le_of_sum_le ej
lemma a4 {f:ℕ->O} (nQ:f 0=0) (n:ℕ):ay f aU n=f n:= by
 by_cases hn:n=0;{subst hn;simp[ay,nQ]}
 ·
  unfold ay aU;rw[yq n]
  {simp[D6 (xb hn)]}
  ·
   intro d hd cP
   have hq:n/d≠1:=fun h=>cP (by
    have:=Nat.mul_div_cancel' (yx hd);rw[h,yK] at this;exact this)
   simp[hq]
  {intro h;exact absurd (zM.mpr ⟨dvd_refl n,hn⟩) h}
lemma aN {f:ℕ->O} (nQ:f 0=0) (n:ℕ):ay aU f n=f n:=by by_cases hn:n=0;{subst hn;simp[ay,nQ]};{unfold ay aU;rw[yq 1];{simp};{intro d _ cP;simp[cP]};{intro h;exact absurd (zM.mpr ⟨one_dvd n,hn⟩) h}}
lemma ba (M:ℕ) (c:ℕ->O) (hc:aD c) (ei:ab c<=1/8):
  let δ:O:=2 ^ (-13:O);let s:O:=∑p∈(Icc 1 M).filter Nat.Prime,((1+δ)*(|c p| * ag p)+(p:O) ^ (-(15:O)))
  s<63/500/\aD (ak M c)/\
  ab (ak M c)<=(1 - s)⁻¹/\
  ab (fun n=>ak M c n - aU n)<=s/(1 - s)/\
  ab (fun n=>ak M c n - aU n - aJ M c n)<=s ^ 2/(1 - s):= by
 set δ:O:=2 ^ (-13:O);have hδ_val:δ=1/8192:=by{simp[δ];norm_num}
 have oQ:∀K:ℕ,∑p∈(Icc 1 K).filter Nat.Prime,
   ((1+δ)*(|c p| * ag p)+(p:O) ^ (-(15:O)))<63/500:= by
  intro K;rw[yB,<-yX];have h1:∑p∈(Icc 1 K).filter Nat.Prime,|c p| * ag p<=1/8:=(hc.2.sum_le_tsum _ (fun _ _=>w4 (w3 _) (ad _))).trans ei;have ⟨kt,hbp⟩:=bf
  have h2:∑p∈(Icc 1 K).filter Nat.Prime,(p:O) ^ (-(15:O))<=1/25000:= by
   calc
    ∑p∈(Icc 1 K).filter Nat.Prime,(p:O) ^ (-(15:O)) =∑p∈(Icc 1 K).filter Nat.Prime,(if p.Prime then (p:O) ^ (-(15:O)) else 0):=xv rfl fun p hp=>by rw[if_pos (xe.mp hp).2]
    _<=∑' n:ℕ,(if n.Prime then (n:O) ^ (-(15:O)) else 0):=kt.sum_le_tsum _ (fun _ _=>by split_ifs <;> positivity)
    _<=1/25000:=hbp
  rw[hδ_val];linarith
 induction M with
 | zero=>
  have iW:ab aU<=1:= by
   rw[ab,A3 1 (fun n hn=>by simp[aU,hn])];simp[aU,ag]
  refine ⟨oQ 0,aH,?_,?_,?_⟩
  {simpa[ak] using iW};{simp[ak,ab]};{simp[ak,aJ,ab]}
 | succ m ih=>
  obtain ⟨o0,dM,hF,hdm,n6⟩:=ih;set sm:O:=∑p∈(Icc 1 m).filter Nat.Prime,((1+δ)*(|c p| * ag p)+(p:O) ^ (-(15:O)));have lA:0<=sm:=Ab fun p _=>by{have:=ad p;positivity};have gF:0<1 - sm:=by{linarith};by_cases hp:(m+1).Prime
  ·
   set β:O:=(1+δ)*(|c (m+1)| * ag (m+1))+((m+1:ℕ):O) ^ (-(15:O));have hβ0:0<=β:=by{have:=ad (m+1);positivity}
   have ov:∑p∈(Icc 1 (m+1)).filter Nat.Prime,
     ((1+δ)*(|c p| * ag p)+(p:O) ^ (-(15:O)))=sm+β:= by
    rw[show (Icc 1 (m+1)).filter Nat.Prime=insert (m+1) ((Icc 1 m).filter Nat.Prime) by
     ext x;simp only[xe,xI,y2];constructor
     {rintro ⟨⟨h1,h2⟩,hx⟩;by_cases h:x=m+1 <;> [exact Or.inl h;exact Or.inr ⟨⟨h1,by omega⟩,hx⟩]}
     ·
      rintro (rfl | ⟨⟨h1,h2⟩,hx⟩) <;> [exact ⟨⟨by omega,le_rfl⟩,hp⟩;exact ⟨⟨h1,by omega⟩,hx⟩]]
    rw[yQ (by simp)];ring
   have rL:sm+β < 63/500:=by{rw[<-ov];exact oQ (m+1)};have hβ_lt:β < 1:=by{linarith};have h1β:0<1 - β:=by{linarith};have rf:0<1 - (sm+β):=by{linarith};have cY:=bE hp hβ_lt (t:=c (m+1)) (t':=c (m+1)) le_rfl le_rfl;have dz:1 - (sm+β)<=(1 - sm)*(1 - β):=by{nlinarith only[lA,hβ0]};have dn:ak (m+1) c=ay (ak m c) (ap (m+1) (c (m+1))):=by simp[ak,hp]
   have eU:∀n,aJ (m+1) c n=aJ m c n+aI (m+1) (c (m+1)) n:=fun n=>by
    unfold aJ
    rw[show (Icc 1 (m+1)).filter Nat.Prime=insert (m+1) ((Icc 1 m).filter Nat.Prime) by
     ext x;simp only[xe,xI,y2];constructor
     {rintro ⟨⟨h1,h2⟩,hx⟩;by_cases h:x=m+1 <;> [exact Or.inl h;exact Or.inr ⟨⟨h1,by omega⟩,hx⟩]}
     ·
      rintro (rfl | ⟨⟨h1,h2⟩,hx⟩) <;> [exact ⟨⟨by omega,le_rfl⟩,hp⟩;exact ⟨⟨h1,by omega⟩,hx⟩]]
    rw[yQ (by simp)];ring
   have jw:=aT dM cY.1;dsimp only;rw[ov]
   refine ⟨rL,by rw[dn];exact jw.1,?_,?_,?_⟩
   ·
    rw[dn]
    refine jw.2.trans ((mul_le_mul hF cY.2.1 (aw _) (by positivity)).trans ?_)
    rw[<-Dm];exact yv rf dz
   ·
    have hdec:(fun n=>ak (m+1) c n - aU n)=
      fun n=>(ak m c n - aU n)+(ap (m+1) (c (m+1)) n - aU n)+ay (fun k=>ak m c k - aU k) (fun k=>ap (m+1) (c (m+1)) k - aU k) n:= by
     ext n;rw[dn];unfold ay
     have h1:∑d∈n.divisors,(ak m c d - aU d)*(ap (m+1) (c (m+1)) (n/d) - aU (n/d))=
       (∑d∈n.divisors,ak m c d*ap (m+1) (c (m+1)) (n/d)) -
       ay (ak m c) aU n - ay aU (ap (m+1) (c (m+1))) n+ay aU aU n:= by
      unfold ay;simp only[<-yh,<-yB]
      refine xv rfl fun d _=>by ring
     rw[h1,a4 dM.1,aN cY.1.1,aN aH.1];ring
    rw[hdec];have ev:=al dM aH;have ew:=al cY.1 aH;have eT:=aT ev ew
    refine (av (aR ev ew) eT.1).trans ?_
    refine (xL (av ev ew) eT.2).trans ?_
    have h1:=xL (xL hdm cY.2.2.1)
     (mul_le_mul hdm cY.2.2.1 (aw _) (by positivity))
    refine h1.trans ?_
    have eH:sm/(1 - sm)+β / (1 - β)+(sm/(1 - sm))*(β / (1 - β))=
      (sm+β - sm * β)/((1 - sm)*(1 - β)):= by
     field_simp [gF.ne',h1β.ne'];ring
    rw[eH]
    calc
     (sm+β - sm * β)/((1 - sm)*(1 - β)) <=(sm+β)/((1 - sm)*(1 - β)):=xx (by nlinarith) (mul_pos gF h1β).le
     _<=(sm+β)/(1 - (sm+β)):=yA (by linarith) rf dz
   ·
    have hdec:(fun n=>ak (m+1) c n - aU n - aJ (m+1) c n)=
      fun n=>(ak m c n - aU n - aJ m c n)+
       (ap (m+1) (c (m+1)) n - aU n - aI (m+1) (c (m+1)) n)+
       ay (fun k=>ak m c k - aU k) (fun k=>ap (m+1) (c (m+1)) k - aU k) n:= by
     ext n;rw[dn,eU n]
     have h1:ay (fun k=>ak m c k - aU k) (fun k=>ap (m+1) (c (m+1)) k - aU k) n=
       ay (ak m c) (ap (m+1) (c (m+1))) n -
       ak m c n - ap (m+1) (c (m+1)) n+aU n:= by
      have:ay (fun k=>ak m c k - aU k) (fun k=>ap (m+1) (c (m+1)) k - aU k) n=
        ay (ak m c) (ap (m+1) (c (m+1))) n -
        ay (ak m c) aU n - ay aU (ap (m+1) (c (m+1))) n+ay aU aU n:= by
       unfold ay;simp only[<-yh,<-yB]
       exact xv rfl fun d _=>(by ring:
        (ak m c d - aU d)*(ap (m+1) (c (m+1)) (n/d) - aU (n/d))=
        ak m c d*ap (m+1) (c (m+1)) (n/d) - ak m c d*aU (n/d) -
        aU d*ap (m+1) (c (m+1)) (n/d)+aU d*aU (n/d))
      rw[this,a4 dM.1 n,aN cY.1.1 n,aN aH.1 n]
     rw[h1];ring
    rw[hdec];have oa:=al (al dM aH) (bg m c);have oF:=al (al cY.1 aH) (bD hp (c (m+1)));have ev:=al dM aH;have ew:=al cY.1 aH;have eT:=aT ev ew
    refine (av (aR oa oF) eT.1).trans ?_
    refine (xL (av oa oF) eT.2).trans ?_
    have h1:=xL (xL n6 cY.2.2.2.1)
     (mul_le_mul hdm cY.2.2.1 (aw _) (by positivity))
    refine h1.trans ?_
    calc
     sm ^ 2/(1 - sm)+β ^ 2/(1 - β)+(sm/(1 - sm))*(β / (1 - β)) <=sm ^ 2/((1 - sm)*(1 - β))+β ^ 2/((1 - sm)*(1 - β))+
       sm * β / ((1 - sm)*(1 - β)):= by
      refine xL (xL ?_ ?_) (Be (by field_simp [gF.ne',h1β.ne']))
      {exact yA (xV _) (mul_pos gF h1β) (by nlinarith only[lA,hβ0,gF])};{exact yA (xV _) (mul_pos gF h1β) (by nlinarith only[lA,hβ0,h1β])}
     _=(sm ^ 2+β ^ 2+sm * β)/((1 - sm)*(1 - β)):=by ring
     _<=(sm+β) ^ 2/((1 - sm)*(1 - β)):=xx (by nlinarith only[lA,hβ0]) (mul_pos gF h1β).le
     _<=(sm+β) ^ 2/(1 - (sm+β)):=yA (xV _) rf dz
  {have dm:(Icc 1 (m+1)).filter Nat.Prime=(Icc 1 m).filter Nat.Prime:=by{ext x;simp only[xe,xI];constructor;{rintro ⟨⟨h1,h2⟩,hx⟩;exact ⟨⟨h1,by have:x≠m+1:=fun h=>hp (h ▸ hx);omega⟩,hx⟩};{rintro ⟨⟨h1,h2⟩,hx⟩;exact ⟨⟨h1,by omega⟩,hx⟩}};have eU:aJ (m+1) c=aJ m c:=by{ext n;simp[aJ,dm]};simp only[dm,ak,if_neg hp,eU];exact ⟨o0,dM,hF,hdm,n6⟩}
lemma cg (M:ℕ) (c c':ℕ->O) (hd:aD (fun n=>c n - c' n))
  (hc:aD c) (hc':aD c')
  (eS:∀K:ℕ,∑p∈(Icc 1 K).filter Nat.Prime,((1+2 ^ (-13:O))*(max |c p| |c' p| * ag p)+(p:O) ^ (-(15:O)))<127/1000):
  let δ:O:=2 ^ (-13:O);let g:O:=∑p∈(Icc 1 M).filter Nat.Prime,((1+δ)*(max |c p| |c' p| * ag p)+(p:O) ^ (-(15:O)));let Δ:O:=∑p∈(Icc 1 M).filter Nat.Prime,((1+δ)*(|c p - c' p| * ag p))
  ab (fun n=>ak M c n - ak M c' n)<=Δ / (1 - g) ^ 2/\
  ab (fun n=>(ak M c n - aU n - aJ M c n) - (ak M c' n - aU n - aJ M c' n))<=Δ * ((1 - g) ^ (-2:ℤ) - 1)/\
  aD (ak M c)/\aD (ak M c')/\
  ab (fun n=>ak M c' n - aU n)<=g/(1 - g)/\
  ab (ak M c')<=(1 - g)⁻¹:= by
 set δ:O:=2 ^ (-13:O);have h1δ:0<=1+δ:=by positivity
 induction M with
 | zero=>
  have iW:ab aU<=1:= by
   rw[ab,A3 1 (fun n hn=>by simp[aU,hn])];simp[aU,ag]
  refine ⟨?_,?_,aH,aH,?_,?_⟩
  {simp[ak,ab]};{simp[ak,aJ,ab]};{simp[ak,ab]};{simpa[ak] using iW}
 | succ m ih=>
  obtain ⟨hd_m,ll,dM,hwm',hdm',hnm'⟩:=ih;set gm:O:=∑p∈(Icc 1 m).filter Nat.Prime,((1+δ)*(max |c p| |c' p| * ag p)+(p:O) ^ (-(15:O)));set Δm:O:=∑p∈(Icc 1 m).filter Nat.Prime,((1+δ)*(|c p - c' p| * ag p));have jv:0<=gm:=Ab fun p _=>by{have:=ad p;positivity};have hΔm0:0<=Δm:=Ab fun p _=>by{have:=ad p;positivity};have uE:gm<127/1000:=eS m;have fw:0<1 - gm:=by{linarith};by_cases hp:(m+1).Prime
  ·
   have dm:(Icc 1 (m+1)).filter Nat.Prime=insert (m+1) ((Icc 1 m).filter Nat.Prime):=by{ext x;simp only[xe,xI,y2];constructor;{rintro ⟨⟨h1,h2⟩,hx⟩;by_cases h:x=m+1 <;> [exact Or.inl h;exact Or.inr ⟨⟨h1,by omega⟩,hx⟩]};{rintro (rfl | ⟨⟨h1,h2⟩,hx⟩) <;> [exact ⟨⟨by omega,le_rfl⟩,hp⟩;exact ⟨⟨h1,by omega⟩,hx⟩]}};set β:O:=(1+δ)*(max |c (m+1)| |c' (m+1)| * ag (m+1))+((m+1:ℕ):O) ^ (-(15:O));set dp:O:=(1+δ)*(|c (m+1) - c' (m+1)| * ag (m+1));have hβ0:0<=β:=by{have:=ad (m+1);positivity};have hdp0:0<=dp:=by{have:=ad (m+1);positivity}
   have ou:∑p∈(Icc 1 (m+1)).filter Nat.Prime,
     ((1+δ)*(max |c p| |c' p| * ag p)+(p:O) ^ (-(15:O)))=gm+β:= by
    rw[dm,yQ (by simp)];ring
   have hΔ_eq:∑p∈(Icc 1 (m+1)).filter Nat.Prime,
     ((1+δ)*(|c p - c' p| * ag p))=Δm+dp:= by
    rw[dm,yQ (by simp)];ring
   have wB:gm+β < 127/1000:=by{rw[<-ou];exact eS (m+1)};have hβ_lt:β < 1:=by{linarith};have h1β:0<1 - β:=by{linarith};have j8:0<1 - (gm+β):=by linarith
   have cY:=bE hp hβ_lt (t:=c (m+1)) (t':=c' (m+1))
    (by
     have h1:|c (m+1)| * ag (m+1)<=max |c (m+1)| |c' (m+1)| * ag (m+1):=xa (x5 _ _) (ad _);have h2:(1+δ)*(|c (m+1)| * ag (m+1))<=(1+δ)*(max |c (m+1)| |c' (m+1)| * ag (m+1)):=mul_le_mul_of_nonneg_left h1 h1δ
     exact xL h2 le_rfl)
    (by
     have h1:|c' (m+1)| * ag (m+1)<=max |c (m+1)| |c' (m+1)| * ag (m+1):=xa (xK _ _) (ad _);have h2:(1+δ)*(|c' (m+1)| * ag (m+1))<=(1+δ)*(max |c (m+1)| |c' (m+1)| * ag (m+1)):=mul_le_mul_of_nonneg_left h1 h1δ
     exact xL h2 le_rfl)
   have hloc':=bE hp hβ_lt (t:=c' (m+1)) (t':=c' (m+1))
    (by
     have h1:|c' (m+1)| * ag (m+1)<=max |c (m+1)| |c' (m+1)| * ag (m+1):=xa (xK _ _) (ad _);have h2:(1+δ)*(|c' (m+1)| * ag (m+1))<=(1+δ)*(max |c (m+1)| |c' (m+1)| * ag (m+1)):=mul_le_mul_of_nonneg_left h1 h1δ
     exact xL h2 le_rfl)
    (by
     have h1:|c' (m+1)| * ag (m+1)<=max |c (m+1)| |c' (m+1)| * ag (m+1):=xa (xK _ _) (ad _);have h2:(1+δ)*(|c' (m+1)| * ag (m+1))<=(1+δ)*(max |c (m+1)| |c' (m+1)| * ag (m+1)):=mul_le_mul_of_nonneg_left h1 h1δ
     exact xL h2 le_rfl)
   have dz:1 - (gm+β)<=(1 - gm)*(1 - β):=by{nlinarith only[jv,hβ0]};have dn:ak (m+1) c=ay (ak m c) (ap (m+1) (c (m+1))):=by{simp[ak,hp]};have ha'_eq:ak (m+1) c'=ay (ak m c') (ap (m+1) (c' (m+1))):=by{simp[ak,hp]};have eU:∀f n,aJ (m+1) f n=aJ m f n+aI (m+1) (f (m+1)) n:=fun f n=>by{unfold aJ;rw[dm,yQ (by simp)];ring};have lC:=aT dM cY.1;have hw_a':=aT hwm' hloc'.1;dsimp only;rw[ou,hΔ_eq]
   refine ⟨?_,?_,by rw[dn];exact lC.1,by rw[ha'_eq];exact hw_a'.1,?_,?_⟩
   ·
    have hdec:(fun n=>ak (m+1) c n - ak (m+1) c' n)=
      fun n=>ay (fun k=>ak m c k - ak m c' k) (ap (m+1) (c (m+1))) n+ay (ak m c') (fun k=>ap (m+1) (c (m+1)) k - ap (m+1) (c' (m+1)) k) n:= by
     ext n;rw[dn,ha'_eq];unfold ay;rw[<-yh,<-yB]
     refine xv rfl fun d _=>by ring
    rw[hdec];have hd1:=aT (al dM hwm') cY.1;have hd2:=aT hwm' (al cY.1 hloc'.1)
    refine (av hd1.1 hd2.1).trans ?_
    have h1:=xL
     (hd1.2.trans (mul_le_mul hd_m cY.2.1 (aw _) (by positivity)))
     (hd2.2.trans (mul_le_mul hnm' cY.2.2.2.2.1 (aw _) (by positivity)))
    refine h1.trans ?_
    have mE:(1 - (gm+β)) ^ 2<=(1 - gm) ^ 2*(1 - β):= by
     have h1:(1 - (gm+β)) ^ 2<=((1 - gm)*(1 - β)) ^ 2:=yc j8.le dz 2;have h2:(1 - β) ^ 2<=1 - β:=by nlinarith only[hβ0,h1β]
     calc
      (1 - (gm+β)) ^ 2<=(1 - gm) ^ 2*(1 - β) ^ 2:=by rwa [zA] at h1
      _<=(1 - gm) ^ 2*(1 - β):=mul_le_mul_of_nonneg_left h2 (xV _)
    have sT:(1 - (gm+β)) ^ 2<=(1 - gm)*(1 - β) ^ 2:= by
     have h1:(1 - (gm+β)) ^ 2<=((1 - gm)*(1 - β)) ^ 2:=yc j8.le dz 2;have h2:(1 - gm) ^ 2<=1 - gm:=by nlinarith only[jv,fw]
     calc
      (1 - (gm+β)) ^ 2<=(1 - gm) ^ 2*(1 - β) ^ 2:=by rwa [zA] at h1
      _<=(1 - gm)*(1 - β) ^ 2:=xa h2 (xV _)
    calc
     Δm/(1 - gm) ^ 2*(1 - β)⁻¹+(1 - gm)⁻¹ * (dp/(1 - β) ^ 2) =Δm/((1 - gm) ^ 2*(1 - β))+dp/((1 - gm)*(1 - β) ^ 2):=by field_simp [fw.ne',h1β.ne']
     _<=Δm/(1 - (gm+β)) ^ 2+dp/(1 - (gm+β)) ^ 2:=
      xL (yA hΔm0 (zd j8) mE)
       (yA hdp0 (zd j8) sT)
     _=(Δm+dp)/(1 - (gm+β)) ^ 2:=by ring
   ·
    have hdec:(fun n=>(ak (m+1) c n - aU n - aJ (m+1) c n) -
       (ak (m+1) c' n - aU n - aJ (m+1) c' n))=
      fun n=>((ak m c n - aU n - aJ m c n) - (ak m c' n - aU n - aJ m c' n))+
       ((ap (m+1) (c (m+1)) n - aU n - aI (m+1) (c (m+1)) n) -
        (ap (m+1) (c' (m+1)) n - aU n - aI (m+1) (c' (m+1)) n))+
       (ay (fun k=>ak m c k - ak m c' k) (fun k=>ap (m+1) (c (m+1)) k - aU k) n+ay (fun k=>ak m c' k - aU k) (fun k=>ap (m+1) (c (m+1)) k - ap (m+1) (c' (m+1)) k) n):= by
     ext n;rw[dn,ha'_eq,eU c n,eU c' n]
     have p3:ay (fun k=>ak m c k - ak m c' k) (fun k=>ap (m+1) (c (m+1)) k - aU k) n+
       ay (fun k=>ak m c' k - aU k) (fun k=>ap (m+1) (c (m+1)) k - ap (m+1) (c' (m+1)) k) n=
       (ay (ak m c) (ap (m+1) (c (m+1))) n - ay (ak m c') (ap (m+1) (c' (m+1))) n) -
       (ak m c n - ak m c' n) - (ap (m+1) (c (m+1)) n - ap (m+1) (c' (m+1)) n):= by
      have nN:ay (fun k=>ak m c k - ak m c' k) (fun k=>ap (m+1) (c (m+1)) k - aU k) n+
        ay (fun k=>ak m c' k - aU k) (fun k=>ap (m+1) (c (m+1)) k - ap (m+1) (c' (m+1)) k) n=
        (ay (ak m c) (ap (m+1) (c (m+1))) n - ay (ak m c') (ap (m+1) (c' (m+1))) n) -
        (ay (ak m c) aU n - ay (ak m c') aU n) -
        (ay aU (ap (m+1) (c (m+1))) n - ay aU (ap (m+1) (c' (m+1))) n):= by
       unfold ay;simp only[<-yh,<-yB]
       refine xv rfl fun d _=>by ring
      rw[nN,a4 dM.1,a4 hwm'.1,aN cY.1.1,aN hloc'.1.1]
     rw[p3];ring
    rw[hdec]
    have mn:=al (al (al dM aH) (bg m c))
     (al (al hwm' aH) (bg m c'))
    have sX:=al (al (al cY.1 aH) (bD hp (c (m+1))))
     (al (al hloc'.1 aH) (bD hp (c' (m+1))))
    have qM:=aT (al dM hwm') (al cY.1 aH);have rJ:=aT (al hwm' aH) (al cY.1 hloc'.1)
    refine (av (aR mn sX) (aR qM.1 rJ.1)).trans ?_
    refine (xL (av mn sX) (av qM.1 rJ.1)).trans ?_
    have mA:=xL
     (xL ll cY.2.2.2.2.2)
     (xL (qM.2.trans (mul_le_mul hd_m cY.2.2.1 (aw _) (by positivity)))
      (rJ.2.trans (mul_le_mul hdm' cY.2.2.2.2.1 (aw _) (by positivity))))
    refine mA.trans ?_
    have fF:((1 - gm) ^ 2*(1 - β) ^ 2)⁻¹<=(1 - (gm+β)) ^ (-2:ℤ):= by
     rw[show (1 - (gm+β)) ^ (-2:ℤ)=((1 - (gm+β)) ^ 2)⁻¹ by norm_cast]
     exact yv (zd j8) (by
      have:=yc j8.le dz 2;rwa [zA] at this)
    have hΔ_coeff:((1 - gm) ^ (-2:ℤ) - 1)+(1 - gm) ^ (-2:ℤ)*(β / (1 - β))<=
      (1 - (gm+β)) ^ (-2:ℤ) - 1:= by
     have:(1 - gm) ^ (-2:ℤ)=((1 - gm) ^ 2)⁻¹:=by norm_cast
     rw[this];have de:((1 - gm) ^ 2)⁻¹ - 1+((1 - gm) ^ 2)⁻¹ * (β / (1 - β))=((1 - gm) ^ 2*(1 - β))⁻¹ - 1:=by{field_simp [fw.ne',h1β.ne'];ring};rw[de]
     have:((1 - gm) ^ 2*(1 - β))⁻¹<=((1 - gm) ^ 2*(1 - β) ^ 2)⁻¹:=
      yv (mul_pos (zd fw) (zd h1β))
       (mul_le_mul_of_nonneg_left (by nlinarith only[hβ0,h1β]:(1 - β) ^ 2<=1 - β) (xV _))
     linarith only[de,this,fF]
    have hdp_coeff:((1 - β) ^ (-2:ℤ) - 1)+(gm/(1 - gm))*((1 - β) ^ 2)⁻¹<=
      (1 - (gm+β)) ^ (-2:ℤ) - 1:= by
     have:(1 - β) ^ (-2:ℤ)=((1 - β) ^ 2)⁻¹:=by norm_cast
     rw[this];have de:((1 - β) ^ 2)⁻¹ - 1+gm/(1 - gm)*((1 - β) ^ 2)⁻¹=((1 - gm)*(1 - β) ^ 2)⁻¹ - 1:=by{field_simp [fw.ne',h1β.ne'];ring};rw[de]
     have:((1 - gm)*(1 - β) ^ 2)⁻¹<=((1 - gm) ^ 2*(1 - β) ^ 2)⁻¹:=
      yv (mul_pos (zd fw) (zd h1β))
       (xa (by nlinarith only[jv,fw]:(1 - gm) ^ 2<=1 - gm) (xV _))
     linarith only[de,this,fF]
    calc
     Δm*((1 - gm) ^ (-2:ℤ) - 1)+dp*((1 - β) ^ (-2:ℤ) - 1)+
       (Δm/(1 - gm) ^ 2*(β / (1 - β))+gm/(1 - gm)*(dp/(1 - β) ^ 2))
      =Δm*(((1 - gm) ^ (-2:ℤ) - 1)+(1 - gm) ^ (-2:ℤ)*(β / (1 - β)))+dp*(((1 - β) ^ (-2:ℤ) - 1)+(gm/(1 - gm))*((1 - β) ^ 2)⁻¹):=by{rw[show (1 - gm) ^ (-2:ℤ)=((1 - gm) ^ 2)⁻¹ by{norm_cast}];ring}
     _<=Δm*((1 - (gm+β)) ^ (-2:ℤ) - 1)+dp*((1 - (gm+β)) ^ (-2:ℤ) - 1):=xL (mul_le_mul_of_nonneg_left hΔ_coeff hΔm0) (mul_le_mul_of_nonneg_left hdp_coeff hdp0)
     _=(Δm+dp)*((1 - (gm+β)) ^ (-2:ℤ) - 1):=by ring
   ·
    have hdec:(fun n=>ak (m+1) c' n - aU n)=
      fun n=>(ak m c' n - aU n)+(ap (m+1) (c' (m+1)) n - aU n)+ay (fun k=>ak m c' k - aU k) (fun k=>ap (m+1) (c' (m+1)) k - aU k) n:= by
     ext n;rw[ha'_eq]
     have h1:ay (fun k=>ak m c' k - aU k) (fun k=>ap (m+1) (c' (m+1)) k - aU k) n=
       ay (ak m c') (ap (m+1) (c' (m+1))) n -
       ak m c' n - ap (m+1) (c' (m+1)) n+aU n:= by
      have nN:ay (fun k=>ak m c' k - aU k) (fun k=>ap (m+1) (c' (m+1)) k - aU k) n=
        ay (ak m c') (ap (m+1) (c' (m+1))) n -
        ay (ak m c') aU n - ay aU (ap (m+1) (c' (m+1))) n+ay aU aU n:= by
       unfold ay;simp only[<-yh,<-yB]
       refine xv rfl fun d _=>by ring
      rw[nN,a4 hwm'.1,aN hloc'.1.1,aN aH.1]
     rw[h1];ring
    rw[hdec];have ev:=al hwm' aH;have ew:=al hloc'.1 aH;have eT:=aT ev ew
    refine (av (aR ev ew) eT.1).trans ?_
    refine (xL (av ev ew) eT.2).trans ?_
    refine (xL (xL hdm' hloc'.2.2.1)
     (mul_le_mul hdm' hloc'.2.2.1 (aw _) (by positivity))).trans ?_
    have eH:gm/(1 - gm)+β / (1 - β)+(gm/(1 - gm))*(β / (1 - β))=(gm+β - gm * β)/((1 - gm)*(1 - β)):=by{field_simp [fw.ne',h1β.ne'];ring};rw[eH]
    exact (xx (by nlinarith only[jv,hβ0]) (mul_pos fw h1β).le).trans
     (yA (by linarith only[jv,hβ0]) j8 dz)
   ·
    rw[ha'_eq]
    refine hw_a'.2.trans ((mul_le_mul hnm' hloc'.2.1 (aw _) (by positivity)).trans ?_)
    rw[<-Dm];exact yv j8 dz
  ·
   have dm:(Icc 1 (m+1)).filter Nat.Prime=(Icc 1 m).filter Nat.Prime:=by{ext x;simp only[xe,xI];constructor;{rintro ⟨⟨h1,h2⟩,hx⟩;exact ⟨⟨h1,by have:x≠m+1:=fun h=>hp (h ▸ hx);omega⟩,hx⟩};{rintro ⟨⟨h1,h2⟩,hx⟩;exact ⟨⟨h1,by omega⟩,hx⟩}}
   have eU:∀f,aJ (m+1) f=aJ m f:=fun f=>by ext n;simp[aJ,dm]
   simp only[dm,ak,if_neg hp,eU];exact ⟨hd_m,ll,dM,hwm',hdm',hnm'⟩
theorem bJ {c c':ℕ->O}
  (hsupp:∀n,¬ n.Prime->c n=0) (hsupp':∀n,¬ n.Prime->c' n=0)
  (hc:aD c) (hc':aD c')
  (ei:ab c<=1/8) (hnc':ab c'<=1/8):
  aD (aG c)/\aD (aF c)/\
  ab (aF c)<21/1000/\
  ab (fun n=>aF c n - aF c' n)<=(1/3:O)*ab (fun n=>c n - c' n)/\
  aG c 1=1/\(∀p:ℕ,p.Prime->aG c p=c p)/\
  (∀n:ℕ,¬ (1<n/\¬ n.Prime)->aF c n=0):= by
 set δ:O:=2 ^ (-13:O);have hδ_val:δ=1/8192:=by{simp[δ];norm_num};have mo:aG c 1=1:=by{simp[aG]};have sd:∀p:ℕ,p.Prime->aG c p=c p:=by{intro p hp;simp[aG,hp.ne_zero,hp.primeFactors,Nat.Prime.factorization_self hp,cc]};have pg:∀n:ℕ,¬ (1<n/\¬ n.Prime)->aF c n=0:=by{intro n hn;unfold aF;by_cases cL:n=0;{subst cL;simp[aG,aU,hc.1]};{by_cases cR:n=1;{subst cR;simp[mo,aU,hsupp 1 (by norm_num)]};{have hp:n.Prime:=by{by_contra h;exact hn ⟨by omega,h⟩};simp[sd n hp,aU,hp.ne_one]}}}
 have dh:∀(S:Finset ℕ) (f:ℕ->O) (n:ℕ),n∈S->
   ak (S.sup id) f n=aG f n:= by
  intro S f n hn;rw[bq];by_cases cL:n=0
  {subst cL;simp[aG]}
  ·
   have dl:∀p∈n.primeFactors,p<=S.sup id:=fun p hp=>
    Bd (z1 (xb cL) (x8.mp hp).2.1)
     (Am (f:=id) hn)
   rw[if_pos ⟨cL,dl⟩]
 have r4:∀(S:Finset ℕ) (f:ℕ->O) (n:ℕ),n∈S->
  (if n.Prime/\n<=S.sup id then f n else 0)=f n->
  (∀k,¬ k.Prime->f k=0)->True:=fun _ _ _ _ _ _=>trivial
 have kB:∀(M:ℕ) (f:ℕ->O) (jT:∀k,¬ k.Prime->f k=0) (n:ℕ),
   n<=M->(if n.Prime/\n<=M then f n else 0)=f n:= by
  intro M f jT n vD;by_cases hp:n.Prime <;> [simp[hp,vD];simp[hp,jT n hp]]
 have nS:Summable (fun n=>|aG c n| * ag n):= by
  refine yg (c:=(1 - (63/500:O))⁻¹) (fun _=>w4 (w3 _) (ad _)) fun S=>?_
  set M:=S.sup id;obtain ⟨md,go,fJ,_,_⟩:=ba M c hc ei
  calc
   ∑n∈S,|aG c n| * ag n =∑n∈S,|ak M c n| * ag n:=xv rfl fun n hn=>by rw[dh S c n hn]
   _<=(1 - (63/500:O))⁻¹:=
    ((go.2.sum_le_tsum S (fun _ _=>w4 (w3 _) (ad _))).trans fJ).trans
     (yv (by norm_num) (by linarith))
 have tt:aD (aG c):=⟨by simp[aG],nS⟩;have rP:aD (aF c):=al (al tt aH) hc
 have so:ab (aF c)<=δ / 8+1/25000+(63/500:O) ^ 2/(1 - 63/500):= by
  refine rP.2.tsum_le_of_sum_le fun S=>?_
  set M:=S.sup id;obtain ⟨md,go,_,_,vc⟩:=ba M c hc ei;have iZ:=bU M c hc;have ok:=al (al go aH) (bg M c)
  have oW:aD (fun n=>aJ M c n - (if n.Prime/\n<=M then c n else 0)):=
   al (bg M c) ⟨by simp[AT],hc.2.of_nonneg_of_le (fun _=>w4 (w3 _) (ad _))
    fun n=>by dsimp only;split_ifs;exact le_rfl;rw[abs_zero,zo];exact w4 (w3 _) (ad _)⟩
  calc
   ∑n∈S,|aF c n| * ag n =∑n∈S,|(ak M c n - aU n - aJ M c n)+(aJ M c n - (if n.Prime/\n<=M then c n else 0))| * ag n:= by
    refine xv rfl fun n hn=>?_
    rw[dh S c n hn,kB M c hsupp n (Am (f:=id) hn)];unfold aF;ring_nf
   _<=ab (fun n=>(ak M c n - aU n - aJ M c n)+(aJ M c n - (if n.Prime/\n<=M then c n else 0))):=(aR ok oW).2.sum_le_tsum S (fun _ _=>w4 (w3 _) (ad _))
   _<=ab (fun n=>ak M c n - aU n - aJ M c n)+
     ab (fun n=>aJ M c n - (if n.Prime/\n<=M then c n else 0)):=
    av ok oW
   _<=(63/500:O) ^ 2/(1 - 63/500)+(δ * (1/8)+1/25000):= by
    have dR:0<=∑p∈(Icc 1 M).filter Nat.Prime,
      ((1+δ)*(|c p| * ag p)+(p:O) ^ (-(15:O))):=
     Ab fun p _=>by have:=ad p;positivity
    refine xL (vc.trans ?_) (iZ.trans (by nlinarith [show 0<=δ by positivity]))
    have h1:(∑p∈(Icc 1 M).filter Nat.Prime,
      ((1+δ)*(|c p| * ag p)+(p:O) ^ (-(15:O)))) ^ 2<=(63/500:O) ^ 2:=
     yc dR md.le 2
    exact zx (by positivity) h1 (by positivity) (by linarith)
   _=δ / 8+1/25000+(63/500:O) ^ 2/(1 - 63/500):=by ring
 have qD:ab (aF c)<21/1000:=by{rw[hδ_val] at so;linarith}
 have k0:∀(f f':ℕ->O),
   (∀n,¬ n.Prime->f n=0)->(∀n,¬ n.Prime->f' n=0)->
   aD f->aD f'->ab f<=1/8->ab f'<=1/8->
   ab (fun n=>f n - f' n)<=1/1000->
   ab (fun n=>aF f n - aF f' n)<=(1/3:O)*ab (fun n=>f n - f' n):= by
  intro f f' rF hsf' hJ hWf' nc hnf' hdiff_le;have ob:=al hJ hWf'
  have eS:∀K:ℕ,∑p∈(Icc 1 K).filter Nat.Prime,
    ((1+δ)*(max |f p| |f' p| * ag p)+(p:O) ^ (-(15:O)))<127/1000:= by
   intro K;rw[yB,<-yX]
   have h1:∑p∈(Icc 1 K).filter Nat.Prime,max |f p| |f' p| * ag p<=
     ab f+ab (fun n=>f n - f' n):= by
    calc
     _<=∑p∈(Icc 1 K).filter Nat.Prime,(|f p| * ag p+|f p - f' p| * ag p):= by
      refine yb fun p _=>?_
      rw[<-BF]
      refine xa ?_ (ad p)
      exact max_le (by linarith [w3 (f p - f' p)]) (by
       have:=BY (f p) (f p - f' p);simp at this;linarith [CU (f p) (f' p)])
     _=(∑p∈(Icc 1 K).filter Nat.Prime,|f p| * ag p)+∑p∈(Icc 1 K).filter Nat.Prime,|f p - f' p| * ag p:=yB
     _<=ab f+ab (fun n=>f n - f' n):=
      xL (hJ.2.sum_le_tsum _ (fun _ _=>w4 (w3 _) (ad _)))
       (ob.2.sum_le_tsum _ (fun _ _=>w4 (w3 _) (ad _)))
   have ⟨kt,hbp⟩:=bf
   have h2:∑p∈(Icc 1 K).filter Nat.Prime,(p:O) ^ (-(15:O))<=1/25000:= by
    calc
     _=∑p∈(Icc 1 K).filter Nat.Prime,(if p.Prime then (p:O) ^ (-(15:O)) else 0):=xv rfl fun p hp=>by rw[if_pos (xe.mp hp).2]
     _<=∑' n:ℕ,(if n.Prime then (n:O) ^ (-(15:O)) else 0):=kt.sum_le_tsum _ (fun _ _=>by split_ifs <;> positivity)
     _<=1/25000:=hbp
   rw[hδ_val] at *;linarith
  have oN:aD (aG f):= by
   refine ⟨by simp[aG],yg (c:=(1 - (63/500:O))⁻¹) (fun _=>w4 (w3 _) (ad _)) fun S=>?_⟩
   obtain ⟨md,go,fJ,_,_⟩:=ba (S.sup id) f hJ nc
   exact ((xv rfl fun n hn=>by rw[dh S f n hn]).le.trans
    ((go.2.sum_le_tsum S (fun _ _=>w4 (w3 _) (ad _))).trans fJ)).trans
    (yv (by norm_num) (by linarith))
  have hWaf':aD (aG f'):= by
   refine ⟨by simp[aG],yg (c:=(1 - (63/500:O))⁻¹) (fun _=>w4 (w3 _) (ad _)) fun S=>?_⟩
   obtain ⟨md,go,fJ,_,_⟩:=ba (S.sup id) f' hWf' hnf'
   exact ((xv rfl fun n hn=>by rw[dh S f' n hn]).le.trans
    ((go.2.sum_le_tsum S (fun _ _=>w4 (w3 _) (ad _))).trans fJ)).trans
    (yv (by norm_num) (by linarith))
  have tX:=al (al (al oN aH) hJ) (al (al hWaf' aH) hWf')
  refine tX.2.tsum_le_of_sum_le fun S=>?_
  set M:=S.sup id;obtain ⟨_,ll,dM,hwm',_,_⟩:=cg M f f' ob hJ hWf' eS;have iZ:=bX M f f' ob
  have qw:=al (al (al dM aH) (bg M f))
   (al (al hwm' aH) (bg M f'))
  have qv:aD (fun n=>(aJ M f n - aJ M f' n) - (if n.Prime/\n<=M then f n - f' n else 0)):=
   al (al (bg M f) (bg M f'))
    ⟨by simp[AT],ob.2.of_nonneg_of_le (fun _=>w4 (w3 _) (ad _))
     fun n=>by dsimp only;split_ifs;exact le_rfl;rw[abs_zero,zo];exact w4 (w3 _) (ad _)⟩
  calc
   ∑n∈S,|aF f n - aF f' n| * ag n =∑n∈S,|((ak M f n - aU n - aJ M f n) - (ak M f' n - aU n - aJ M f' n))+
     ((aJ M f n - aJ M f' n) - (if n.Prime/\n<=M then f n - f' n else 0))| * ag n:= by
    refine xv rfl fun n hn=>?_
    rw[dh S f n hn,dh S f' n hn,
     show (if n.Prime/\n<=M then f n - f' n else 0)=f n - f' n by
      have cZ:n<=M:=Am (f:=id) hn;by_cases hp:n.Prime
      {simp only[hp,cZ,Cd,AO]}
      ·
       simp only[hp,false_and,zp,rF n hp,hsf' n hp,CS]]
    unfold aF;ring_nf
   _<=ab (fun n=>((ak M f n - aU n - aJ M f n) - (ak M f' n - aU n - aJ M f' n))+
     ((aJ M f n - aJ M f' n) - (if n.Prime/\n<=M then f n - f' n else 0))):=
    (aR qw qv).2.sum_le_tsum S (fun _ _=>w4 (w3 _) (ad _))
   _<=_:=av qw qv
   _<=((1+δ)*ab (fun n=>f n - f' n))*((1 - 127/1000:O) ^ (-2:ℤ) - 1)+
     δ * ab (fun n=>f n - f' n):= by
    refine xL (ll.trans ?_) iZ
    have nX:=eS M
    have hΔ_le:∑p∈(Icc 1 M).filter Nat.Prime,((1+δ)*(|f p - f' p| * ag p))<=
      (1+δ)*ab (fun n=>f n - f' n):= by
     rw[<-yX]
     exact mul_le_mul_of_nonneg_left
      (ob.2.sum_le_tsum _ (fun _ _=>w4 (w3 _) (ad _))) (by positivity)
    have j6:(1 -∑p∈(Icc 1 M).filter Nat.Prime,
      ((1+δ)*(max |f p| |f' p| * ag p)+(p:O) ^ (-(15:O)))) ^ (-2:ℤ) - 1<=
      (1 - 127/1000:O) ^ (-2:ℤ) - 1:= by
     have kf:0<=∑p∈(Icc 1 M).filter Nat.Prime,
       ((1+δ)*(max |f p| |f' p| * ag p)+(p:O) ^ (-(15:O))):=
      Ab fun p _=>by have:=ad p;positivity
     have cZ:1 - 127/1000<=1 -∑p∈(Icc 1 M).filter Nat.Prime,
       ((1+δ)*(max |f p| |f' p| * ag p)+(p:O) ^ (-(15:O))):=
      sub_le_sub_left (Du nX) 1
     rw[show∀x:O,x ^ (-2:ℤ)=(x ^ 2)⁻¹ from fun x=>by norm_cast]
     have:=yv (by norm_num:(0:O)<(1 - 127/1000) ^ 2)
      (yc (by norm_num) cZ 2)
     linarith only[this]
    have vw:0<=(1 - 127/1000:O) ^ (-2:ℤ) - 1:=by norm_num
    exact mul_le_mul hΔ_le j6 (by
     have kf:0<=∑p∈(Icc 1 M).filter Nat.Prime,
       ((1+δ)*(max |f p| |f' p| * ag p)+(p:O) ^ (-(15:O))):=
      Ab fun p _=>by have:=ad p;positivity
     have c8:0<1 -∑p∈(Icc 1 M).filter Nat.Prime,
       ((1+δ)*(max |f p| |f' p| * ag p)+(p:O) ^ (-(15:O))):=
      Dl.mpr (nX.trans (by norm_num))
     have nv:1 -∑p∈(Icc 1 M).filter Nat.Prime,
       ((1+δ)*(max |f p| |f' p| * ag p)+(p:O) ^ (-(15:O)))<=1:=
      sub_le_self 1 kf
     rw[show∀x:O,x ^ (-2:ℤ)=(x ^ 2)⁻¹ from fun x=>by norm_cast]
     have mE:(1 -∑p∈(Icc 1 M).filter Nat.Prime,
       ((1+δ)*(max |f p| |f' p| * ag p)+(p:O) ^ (-(15:O)))) ^ 2<=1:=
      Et c8.le nv
     have:(1:O)<=((1 -∑p∈(Icc 1 M).filter Nat.Prime,
       ((1+δ)*(max |f p| |f' p| * ag p)+(p:O) ^ (-(15:O)))) ^ 2)⁻¹:=
      (one_le_inv₀ (zd c8)).mpr mE
     linarith only[this]) (w4 (by positivity) (aw _))
   _<=(1/3:O)*ab (fun n=>f n - f' n):=by{have h0:0<=ab (fun n=>f n - f' n):=aw _;have uN:(1+δ)*((1 - 127/1000:O) ^ (-2:ℤ) - 1)+δ<=1/3:=by{rw[hδ_val];norm_num};nlinarith}
 let K:ℕ:=250;let path:ℕ->ℕ->O:=fun j n=>(1 - (j:O)/K)*c' n+((j:O)/K)*c n;have f9:∀j n,¬ n.Prime->path j n=0:=fun j n hn=>by{simp[path,hsupp n hn,hsupp' n hn]}
 have eK:∀j,aD (path j):=fun j=>by
  refine ⟨by simp[path,hc.1,hc'.1],((hc'.2.mul_left |1 - (j:O)/K|).add (hc.2.mul_left |(j:O)/K|)).of_nonneg_of_le
   (fun _=>w4 (w3 _) (ad _)) fun n=>?_⟩
  calc
   |path j n| * ag n <=(|(1 - (j:O)/K)*c' n|+|((j:O)/K)*c n|)*ag n:=xa (Au _ _) (ad n)
   _=|1 - (j:O)/K| * (|c' n| * ag n)+|(j:O)/K| * (|c n| * ag n):=by{rw[xt,xt];ring}
 have eL:∀j ≤ K,ab (path j)<=1/8:=fun j hj=>by
  have cI:0<=(j:O)/K:=by{positivity};have cV:(j:O)/K<=1:=by{rw[A8 (by norm_num [K])];exact_mod_cast hj}
  calc
   ab (path j) <=∑' n,(|1 - (j:O)/K| * (|c' n| * ag n)+|(j:O)/K| * (|c n| * ag n)):=
    (eK j).2.tsum_le_tsum (fun n=>by
     calc
      |path j n| * ag n <=(|(1 - (j:O)/K)*c' n|+|((j:O)/K)*c n|)*ag n:=xa (Au _ _) (ad n)
      _=_:=by rw[xt,xt];ring)
     ((hc'.2.mul_left _).add (hc.2.mul_left _))
   _=(1 - (j:O)/K)*ab c'+((j:O)/K)*ab c:=by{rw[(hc'.2.mul_left _).tsum_add (hc.2.mul_left _),tsum_mul_left,tsum_mul_left,xm (by linarith),xm cI];rfl}
   _<=1/8:=by nlinarith
 have et:∀j,ab (fun n=>path (j+1) n - path j n)=
   (1/(K:O))*ab (fun n=>c n - c' n):=fun j=>by
  unfold ab;rw[<-tsum_mul_left]
  refine xD fun n=>?_
  dsimp only;have cK:path (j+1) n - path j n=(1/(K:O))*(c n - c' n):=by{simp only[path];push_cast;ring};rw[cK,xt,xw (by norm_num [K]:(0:O)<1/K)];ring
 have hdiff_tot:ab (fun n=>c n - c' n)<=1/4:= by
  calc
   ab (fun n=>c n - c' n)<=ab c+ab c':=cr hc hc'
   _<=1/4:=by linarith
 have hWU':aD (aF c'):= by
  have ha'_s:Summable (fun n=>|aG c' n| * ag n):=
   yg (c:=(1 - (63/500:O))⁻¹) (fun _=>w4 (w3 _) (ad _)) fun S=>by
    obtain ⟨md,go,fJ,_,_⟩:=ba (S.sup id) c' hc' hnc'
    calc
     ∑n∈S,|aG c' n| * ag n =∑n∈S,|ak (S.sup id) c' n| * ag n:=xv rfl fun n hn=>by rw[dh S c' n hn]
     _<=(1 - (63/500:O))⁻¹:=
      ((go.2.sum_le_tsum S (fun _ _=>w4 (w3 _) (ad _))).trans fJ).trans
       (yv (by norm_num) (by linarith))
  exact al (al ⟨by simp[aG],ha'_s⟩ aH) hc'
 have e6:∀j ≤ K,aD (aF (path j)):=fun j hj=>by
  have mP:Summable (fun n=>|aG (path j) n| * ag n):=
   yg (c:=(1 - (63/500:O))⁻¹) (fun _=>w4 (w3 _) (ad _)) fun S=>by
    obtain ⟨md,go,fJ,_,_⟩:=ba (S.sup id) (path j) (eK j) (eL j hj)
    calc
     ∑n∈S,|aG (path j) n| * ag n =∑n∈S,|ak (S.sup id) (path j) n| * ag n:=xv rfl fun n hn=>by rw[dh S (path j) n hn]
     _<=(1 - (63/500:O))⁻¹:=
      ((go.2.sum_le_tsum S (fun _ _=>w4 (w3 _) (ad _))).trans fJ).trans
       (yv (by norm_num) (by linarith))
  exact al (al ⟨by simp[aG],mP⟩ aH) (eK j)
 have jD:∀m ≤ K,ab (fun n=>aF (path m) n - aF (path 0) n)<=
   ((m:O)/K)*((1/3:O)*ab (fun n=>c n - c' n)):= by
  intro m hm;induction m with
  | zero=>simp[ab]
  | succ j ih=>
   have hj:j<=K:=by{omega};have hdecomp:(fun n=>aF (path (j+1)) n - aF (path 0) n)=fun n=>(aF (path (j+1)) n - aF (path j) n)+(aF (path j) n - aF (path 0) n):=by{ext n;ring};rw[hdecomp]
   refine (av (al (e6 (j+1) hm) (e6 j hj))
    (al (e6 j hj) (e6 0 (by omega)))).trans ?_
   have nx:=k0 (path (j+1)) (path j) (f9 (j+1)) (f9 j)
    (eK (j+1)) (eK j) (eL (j+1) hm) (eL j hj)
    (by rw[et j];norm_num [K];linarith)
   rw[et j] at nx;have:=ih hj;push_cast;linarith
 have ug:ab (fun n=>aF c n - aF c' n)<=(1/3:O)*ab (fun n=>c n - c' n):=by{have h:=jD K le_rfl;have wa:path K=c:=by{ext n;simp[path,K]};have df:path 0=c':=by{ext n;simp[path,K]};rw[wa,df,div_self (by norm_num [K]:(K:O)≠0),ya] at h;exact h};exact ⟨tt,rP,qD,ug,mo,sd,pg⟩
lemma bS {t:O} (ht:|t|<=1) (k:ℕ):
  |au t k|<=((k+24).choose 24:O):= by
 obtain ⟨α,hα,dO⟩:=cp ht;set X:P:=1/2;have _:=dO
 let coeffC:ℕ->P:=fun m=>∑e∈(Fintype.piFinset fun _:Fin 25=>range (m+1)).filter
  (fun e=>(∑l:Fin 25,e l)=m),∏l:Fin 25,(α l) ^ (e l)
 have dZ:∀(d m:ℕ),1<=d->
   ((Fintype.piFinset fun _:Fin d=>range (m+1)).filter (fun e=>(∑l:Fin d,e l)=m)).card=(m+d - 1).choose (d - 1):= by
  intro d m hd;induction d generalizing m with
  | zero=>omega
  | succ d' ih=>
   cases d' with
   | zero=>
    simp only[zR,Nat.choose_zero_right];rw[Finset.card_eq_one];exact ⟨fun _=>m,by ext e;simp[Fintype.mem_piFinset,funext_iff];omega⟩
   | succ d''=>
    have m9:((Fintype.piFinset fun _:Fin (d''+2)=>range (m+1)).filter
      (fun e=>(∑l:Fin (d''+2),e l)=m)).card=
      ∑j∈range (m+1),
       ((Fintype.piFinset fun _:Fin (d''+1)=>range (m - j+1)).filter
        (fun e=>(∑l:Fin (d''+1),e l)=m - j)).card:= by
     rw[DY,<-A6
      (g:=fun e:Fin (d''+2)->ℕ=>e 0) (t:=range (m+1)) (fun e he=>by
       exact (Fintype.mem_piFinset.mp (xe.mp he).1) 0)]
     refine xv rfl fun j hj=>?_
     rw[<-DY];have wG:j<=m:=by{simp only[xJ] at hj;omega}
     refine Finset.card_bij (fun e _=>fun l:Fin (d''+1)=>e l.succ) ?_ ?_ ?_
     ·
      intro e he;simp only[xe,Fintype.mem_piFinset,xJ] at he ⊢;have dQ:=he.1.2;rw[Fin.sum_univ_succ,he.2] at dQ
      refine ⟨fun l=>?_,by omega⟩
      have:e l.succ<=∑i:Fin (d''+1),e i.succ:=EE (f:=fun i:Fin (d''+1)=>e i.succ) (fun _ _=>Nat.zero_le _) (mem_univ l);omega
     {intro aU kS e2 oq cK;simp only[xe] at kS oq;ext l;refine Fin.cases (by rw[kS.2,oq.2]) (fun i=>congr_fun cK i) l}
     ·
      intro e' he';simp only[xe,Fintype.mem_piFinset,xJ] at he'
      refine ⟨Fin.cons j e',?_,by ext l;simp⟩
      simp only[xe,Fintype.mem_piFinset,xJ,Fin.cons_zero,and_true]
      refine ⟨fun l=>Fin.cases (by simp only[Fin.cons_zero];omega) (fun i=>by simp only[Fin.cons_succ];have:=he'.1 i;omega) l,?_⟩
      rw[Fin.sum_univ_succ,Fin.cons_zero];simp only[Fin.cons_succ,he'.2];omega
    rw[m9];simp_rw[ih _ (by omega:1<=d''+1)];clear m9 ih
    induction m with
    | zero=>simp
    | succ r ihr=>
     rw[sum_range_succ',Nat.sub_zero]
     have dA:∑j∈range (r+1),(r+1 - (j+1)+(d''+1) - 1).choose (d''+1 - 1)=
       ∑j∈range (r+1),(r - j+(d''+1) - 1).choose (d''+1 - 1):=
      xv rfl fun j _=>by congr 2;omega
     rw[dA,ihr]
     rw[show r+1+(d''+2) - 1=(r+(d''+2) - 1)+1 by omega,
      show r+1+(d''+1) - 1=r+(d''+2) - 1 by omega,
      show d''+2 - 1=d''+1 by omega,show d''+1 - 1=d'' by omega,
      EB,AM]
 set q:ℕ->Polynomial P:=fun N=>
  ∑m∈range (N+1),Polynomial.C (coeffC m)*Polynomial.X ^ m
 set wT:Polynomial P:=∏l:Fin 25,(1 - Polynomial.C (α l)*Polynomial.X)
 have kR:wT=1 - Polynomial.C (t:P)*Polynomial.X+
   Polynomial.C (t:P)*Polynomial.X ^ 24 - Polynomial.X ^ 25:= by
  apply Polynomial.funext;intro z
  simp only[wT,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_add,
   Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_one,Polynomial.eval_C,
   Polynomial.eval_X]
  exact (dO z).symm
 have i4:∀N k:ℕ,k<=N->
   (wT*q N).coeff k=if k=0 then 1 else 0:= by
  intro N k jo
  have oR:∀(d:ℕ) (β:Fin d->P),
    ∀m ≤ N,
     ((∏l:Fin d,(1 - Polynomial.C (β l)*Polynomial.X)) *
      ∑r∈range (N+1),
       Polynomial.C (∑e∈(Fintype.piFinset fun _:Fin d=>range (r+1)).filter
        (fun e:Fin d->ℕ=>(∑l:Fin d,e l)=r),∏l:Fin d,(β l) ^ (e l))*Polynomial.X ^ r).coeff m=
      if m=0 then 1 else 0:= by
   intro d;induction d with
   | zero=>
    intro β m tB;simp only[Finset.univ_eq_empty,Finset.prod_empty,ya,AA,zD]
    rw[yq m (fun r _ cP=>if_neg cP.symm)
     (fun h=>absurd (xJ.mpr (by omega)) h),if_pos rfl]
    simp only[Finset.sum_empty];by_cases hm:m=0
    {subst hm;simp};{simp[hm,Ne.symm hm]}
   | succ d' ih=>
    intro β m tB;set g0:Polynomial P:=1 - Polynomial.C (β 0)*Polynomial.X;set wQ:Polynomial P:=∏l:Fin d',(1 - Polynomial.C (β l.succ)*Polynomial.X)
    set wO:Polynomial P:=∑r∈range (N+1),
     Polynomial.C (∑e∈(Fintype.piFinset fun _:Fin d'=>range (r+1)).filter
      (fun e:Fin d'->ℕ=>(∑l:Fin d',e l)=r),∏l:Fin d',(β l.succ) ^ (e l))*Polynomial.X ^ r
    set S_0:Polynomial P:=∑j∈range (N+1),Polynomial.C ((β 0) ^ j)*Polynomial.X ^ j;have hdecomp_prod:(∏l:Fin (d'+1),(1 - Polynomial.C (β l)*Polynomial.X))=g0*wQ:=Fin.prod_univ_succ _
    have hH:∀r ≤ N,
      (∑e∈(Fintype.piFinset fun _:Fin (d'+1)=>range (r+1)).filter
       (fun e=>(∑l:Fin (d'+1),e l)=r),∏l:Fin (d'+1),(β l) ^ (e l))=
      (S_0*wO).coeff r:= by
     intro r tm;rw[Bg];simp only[S_0,wO,AA,zD]
     rw[Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j=>((∑a∈range (N+1),if i=a then (β 0) ^ a else 0) *
       ∑b∈range (N+1),if j=b then
        ∑e∈(Fintype.piFinset fun _:Fin d'=>range (b+1)).filter
         (fun e=>(∑l:Fin d',e l)=b),∏l:Fin d',(β l.succ) ^ (e l) else 0))]
     calc
      _=∑j∈range (r+1),(β 0) ^ j *
       ∑e∈(Fintype.piFinset fun _:Fin d'=>range (r - j+1)).filter
        (fun e=>(∑l:Fin d',e l)=r - j),∏l:Fin d',(β l.succ) ^ (e l):= by
       rw[<-A6
        (g:=fun e:Fin (d'+1)->ℕ=>e 0) (t:=range (r+1)) (fun e he=>
         (Fintype.mem_piFinset.mp (xe.mp he).1) 0)]
       refine xv rfl fun j hj=>?_
       rw[yX];have vg:j<=r:=by{simp only[xJ] at hj;omega}
       refine Finset.sum_bij (fun e _=>fun l:Fin d'=>e l.succ) ?_ ?_ ?_ ?_
       ·
        intro e he;simp only[xe,Fintype.mem_piFinset,xJ] at he ⊢;have dQ:=he.1.2;rw[Fin.sum_univ_succ,he.2] at dQ
        refine ⟨fun l=>?_,by omega⟩
        have:=EE (f:=fun i:Fin d'=>e i.succ) (fun _ _=>Nat.zero_le _) (mem_univ l);omega
       {intro aU kS e2 oq cK;simp only[xe] at kS oq;ext l;refine Fin.cases (by rw[kS.2,oq.2]) (fun i=>congr_fun cK i) l}
       ·
        intro e' he';simp only[xe,Fintype.mem_piFinset,xJ] at he'
        refine ⟨Fin.cons j e',?_,by ext l;simp⟩
        simp only[xe,Fintype.mem_piFinset,xJ,Fin.cons_zero,and_true]
        refine ⟨fun l=>Fin.cases (by simp only[Fin.cons_zero];omega) (fun i=>by simp only[Fin.cons_succ];have:=he'.1 i;omega) l,?_⟩
        rw[Fin.sum_univ_succ,Fin.cons_zero];simp only[Fin.cons_succ,he'.2];omega
       {intro e he;rw[Fin.prod_univ_succ,(xe.mp he).2]}
      _=_:= by
       refine xv rfl fun j hj=>?_
       have vg:j<=r:=by{simp only[xJ] at hj;omega}
       rw[yq j (fun a _ cP=>if_neg cP.symm)
         (fun h=>absurd (xJ.mpr (by omega)) h),if_pos rfl,
        yq (r - j) (fun b _ cP=>if_neg cP.symm)
         (fun h=>absurd (xJ.mpr (by omega)) h),if_pos rfl]
    have dw:∀k ≤ N,(g0*S_0).coeff k=if k=0 then 1 else 0:= by
     intro k hk
     have dg:g0*S_0=1 - Polynomial.C ((β 0) ^ (N+1))*Polynomial.X ^ (N+1):= by
      have:=geom_sum_mul (Polynomial.C (β 0)*Polynomial.X) (N+1)
      have iL:S_0=∑j∈range (N+1),(Polynomial.C (β 0)*Polynomial.X) ^ j:= by
       refine xv rfl fun j _=>by rw[zA,Polynomial.C_pow]
      change (1 - Polynomial.C (β 0)*Polynomial.X)*S_0=_
      rw[iL,show (1 - Polynomial.C (β 0)*Polynomial.X) *
       (∑j∈range (N+1),(Polynomial.C (β 0)*Polynomial.X) ^ j)=
       -((∑j∈range (N+1),(Polynomial.C (β 0)*Polynomial.X) ^ j) *(Polynomial.C (β 0)*Polynomial.X - 1)) by ring,this,zA,Polynomial.C_pow]
      ring
     rw[dg,Ey,Cm,zD,if_neg (by omega:k≠N+1),sub_zero]
    have jd:∀(A B C:Polynomial P),(∀r ≤ N,B.coeff r=C.coeff r)->
      ∀k ≤ N,(A*B).coeff k=(A*C).coeff k:= by
     intro A B C uU k hk
     rw[Bg,Bg,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j=>A.coeff i*B.coeff j),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j=>A.coeff i*C.coeff j)]
     refine xv rfl fun i hi=>?_
     congr 1;exact uU (k - i) (by simp only[xJ] at hi;omega)
    have lX:∀r ≤ N,
      (∑r'∈range (N+1),
       Polynomial.C (∑e∈(Fintype.piFinset fun _:Fin (d'+1)=>range (r'+1)).filter
        (fun e:Fin (d'+1)->ℕ=>(∑l:Fin (d'+1),e l)=r'),∏l:Fin (d'+1),(β l) ^ (e l)) *
       Polynomial.X ^ r').coeff r=(S_0*wO).coeff r:= by
     intro r tm;simp only[AA,zD]
     rw[yq r (fun a _ cP=>if_neg cP.symm)
      (fun hh=>absurd (xJ.mpr (by omega)) hh),if_pos rfl]
     exact hH r tm
    rw[hdecomp_prod,jd (g0*wQ) _ (S_0*wO) lX m tB,
     show (g0*wQ)*(S_0*wO)=(g0*S_0)*(wQ*wO) by ring,
     Bg,
     Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j=>(g0*S_0).coeff i*(wQ*wO).coeff j)]
    calc
     ∑i∈range (m+1),(g0*S_0).coeff i*(wQ*wO).coeff (m - i) =∑i∈range (m+1),(if i=0 then 1 else 0)*(if m - i=0 then 1 else 0):= by
      refine xv rfl fun i hi=>?_
      have lL:i<=m:=by{simp only[xJ] at hi;omega};rw[dw i (by omega),ih (fun l=>β l.succ) (m - i) (by omega)]
     _=if m=0 then 1 else 0:= by
      by_cases fu:m=0;{subst fu;simp}
      ·
       rw[if_neg fu];refine Ae fun i _=>?_
       by_cases h1:i=0 <;> [simp[h1,fu];simp[h1]]
  exact oR 25 α k jo
 have kv:∀m:ℕ,((au t m:O):P)=coeffC m:= by
  intro m;induction m using Di with
  | ind m ih=>
   have h:=i4 m m le_rfl;rw[kR] at h
   have es:(coeffC m) - (t:P)*(if 1<=m then coeffC (m - 1) else 0)+
     (t:P)*(if 24<=m then coeffC (m - 24) else 0) -
     (if 25<=m then coeffC (m - 25) else 0)=if m=0 then 1 else 0:= by
    rw[<-h]
    have gd:∀r ≤ m,(q m).coeff r=coeffC r:=fun r hr=>by
     simp only[q,AA,zD]
     rw[yq r (fun a _ cP=>if_neg cP.symm)
      (fun hh=>absurd (xJ.mpr (by omega)) hh),if_pos rfl]
    have gc:(Polynomial.C (t:P)*Polynomial.X*q m).coeff m=
      (t:P)*(if 1<=m then coeffC (m - 1) else 0):= by
     rw[xW,Ef,show Polynomial.X*q m=Polynomial.X ^ 1*q m by rw[BD],Polynomial.coeff_X_pow_mul']
     congr 1;split_ifs with h1 <;> [exact gd (m - 1) (by omega);rfl]
    have tD:(Polynomial.C (t:P)*Polynomial.X ^ 24*q m).coeff m=
      (t:P)*(if 24<=m then coeffC (m - 24) else 0):= by
     rw[xW,Ef,Polynomial.coeff_X_pow_mul'];congr 1;split_ifs with fK <;> [exact gd (m - 24) (by omega);rfl]
    have s5:(Polynomial.X ^ 25*q m).coeff m=
      (if 25<=m then coeffC (m - 25) else 0):= by
     rw[Polynomial.coeff_X_pow_mul'];split_ifs with fh <;> [exact gd (m - 25) (by omega);rfl]
    simp only[DZ,BF,ya,Ey,Polynomial.coeff_add,gd m le_rfl,gc,tD,s5]
   cases m with
   | zero=>simp[bp] at es ⊢;exact es.symm
   | succ r=>
    simp only[show r+1≠0 by omega,zp,show 1<=r+1 by omega,AO,zR] at es
    have h1:=ih r (by omega)
    have fK:(if 24<=r+1 then ((au t (r+1 - 24):O):P) else 0)=
      if 24<=r+1 then coeffC (r+1 - 24) else 0:= by
     split_ifs with hh;exact ih (r+1 - 24) (by omega);rfl
    have fh:(if 25<=r+1 then ((au t (r+1 - 25):O):P) else 0)=
      if 25<=r+1 then coeffC (r+1 - 25) else 0:= by
     split_ifs with hh;exact ih (r+1 - 25) (by omega);rfl
    show ((au t (r+1):O):P)=coeffC (r+1)
    rw[au]
    have h24':(if 23<=r then (t:P)*((au t (r - 23):O):P) else 0)=
      (t:P)*(if 24<=r+1 then coeffC (r+1 - 24) else 0):= by
     by_cases hh:23<=r
     ·
      rw[if_pos hh,if_pos (by omega:24<=r+1),show r+1 - 24=r - 23 by omega,ih (r - 23) (by omega)]
     {rw[if_neg hh,if_neg (by omega:¬ 24<=r+1),yz]}
    have h25':(if 24<=r then ((au t (r - 24):O):P) else 0)=
      if 25<=r+1 then coeffC (r+1 - 25) else 0:= by
     by_cases hh:24<=r
     ·
      rw[if_pos hh,if_pos (by omega:25<=r+1),show r+1 - 25=r - 24 by omega,ih (r - 24) (by omega)]
     {rw[if_neg hh,if_neg (by omega:¬ 25<=r+1)]}
    push_cast
    have rn:(↑(if 23<=r then t*au t (r - 23) else 0):P)=
     if 23<=r then (t:P)*((au t (r - 23):O):P) else 0:=by split_ifs <;> simp
    have q7:(↑(if 24<=r then au t (r - 24) else 0):P)=
     if 24<=r then ((au t (r - 24):O):P) else 0:=by split_ifs <;> simp
    rw[h1,rn,q7,h24',h25'];linear_combination -es
 calc
  |au t k|=‖((au t k:O):P)‖:=by rw[xj,w9]
  _=‖coeffC k‖:=by rw[kv k]
  _<=∑e∈(Fintype.piFinset fun _:Fin 25=>range (k+1)).filter
   (fun e=>(∑l:Fin 25,e l)=k),‖∏l:Fin 25,(α l) ^ (e l)‖:=norm_sum_le _ _
  _=∑_∈(Fintype.piFinset fun _:Fin 25=>range (k+1)).filter
    (fun e=>(∑l:Fin 25,e l)=k),(1:O):= by
   refine xv rfl fun e _=>by
    rw[norm_prod];refine Es fun l _=>by rw[Dt,hα l,Cu]
  _=(((Fintype.piFinset fun _:Fin 25=>range (k+1)).filter
   (fun e=>(∑l:Fin 25,e l)=k)).card:O):=by simp
  _=((k+24).choose 24:O):=by rw[dZ 25 k (by norm_num)];congr 1
lemma ci (k d:ℕ):(k+d).choose d<=(k+1) ^ d:= by
 suffices h:(k+d).choose d*d.factorial<=(k+1) ^ d*d.factorial from
  DD h (CX d)
 induction d with
 | zero=>simp
 | succ r ih=>
  have dg:(k+(r+1)).choose (r+1)*(r+1)=(k+r).choose r*(k+r+1):=by{have h1:=Nat.choose_succ_right_eq (k+r) r;have h2:=DI (k+r) r;have:=EB (k+r) r;rw[show k+(r+1)=k+r+1 by{omega}];linarith}
  calc
   (k+(r+1)).choose (r+1)*(r+1).factorial =((k+(r+1)).choose (r+1)*(r+1))*r.factorial:=by{rw[zQ];ring}
   _=((k+r).choose r*r.factorial)*(k+r+1):=by rw[dg];ring
   _<=((k+1) ^ r*r.factorial)*((k+1)*(r+1)):= by
    refine Dx ih ?_;nlinarith
   _=(k+1) ^ (r+1)*(r+1).factorial:=by{rw[Bc,zQ];ring}
lemma b3 (k:ℕ):(k+24).choose 24<=25 ^ k:= by
 induction k with
 | zero=>simp
 | succ m ih=>
  have dg:(m+25).choose 24*(m+1)=(m+24).choose 24*(m+25):= by
   have h1:(m+25).choose 24=(m+25).choose (m+1):=by{have:=Nat.choose_symm (by omega:m+1<=m+25);rwa [show m+25 - (m+1)=24 by{omega}] at this};have h2:(m+24).choose 24=(m+24).choose m:=by{have:=Nat.choose_symm (by omega:m<=m+24);rwa [show m+24 - m=24 by{omega}] at this};have h3:(m+24+1)*(m+24).choose m=(m+24+1).choose (m+1)*(m+1):=DI (m+24) m
   rw[show m+24+1=m+25 by omega] at h3
   rw[h1,h2]
   calc
    (m+25).choose (m+1)*(m+1)=(m+25)*(m+24).choose m:=h3.symm
    _=(m+24).choose m*(m+25):=zF _ _
  have pj:(m+25).choose 24*(m+1)<=(25 ^ (m+1))*(m+1):= by
   calc
    (m+25).choose 24*(m+1)=(m+24).choose 24*(m+25):=dg
    _<=25 ^ m*(25*(m+1)):=Dx ih (by omega)
    _=25 ^ (m+1)*(m+1):=by rw[Bc];ring
  exact DD pj (CV m)
theorem bN {c:ℕ->O} (hc:∀p:ℕ,p.Prime->|c p|<=1):
  ∀ε:O,0 < ε->∃C:O,∀n:ℕ,1<=n->|aG c n|<=C*(n:O) ^ ε:= by
 intro ε hε;set P0:ℕ:=⌈(25:O) ^ (ε⁻¹)⌉₊;set a0:O:=ε * log 2;have tp:0<a0:=mul_pos hε (yS (by norm_num));set wN:O:=((24:ℕ).factorial:O)*(a0⁻¹) ^ 24*exp a0
 have lE:∀k:ℕ,((k+24).choose 24:O)<=wN*((2:O) ^ ε) ^ k:= by
  intro k;have u8:((k+24).choose 24:O)<=(k+1:O) ^ 24:=by exact_mod_cast ci k 24
  have jV:(a0*(k+1)) ^ 24/((24:ℕ).factorial:O)<=exp (a0*(k+1)):= by
   rw[Real.exp_eq_exp_ℝ];have hs:=NormedSpace.expSeries_div_hasSum_exp (a0*(k+1))
   exact (hs.summable.le_tsum 24 (fun _ _=>by positivity)).trans_eq hs.tsum_eq
  have qK:exp (a0*k)=((2:O) ^ ε) ^ k:=by{rw[show a0*(k:O)=(k:O)*(log 2 * ε) by{ring},AH,<-Ex (by norm_num:(0:O)<2)]}
  calc
   ((k+24).choose 24:O)<=(k+1:O) ^ 24:=u8
   _=((24:ℕ).factorial:O)*(a0⁻¹) ^ 24*((a0*(k+1)) ^ 24/((24:ℕ).factorial:O)):=by{rw[zA,Dn];field_simp [tp.ne',yY.mpr (El 24)]}
   _<=((24:ℕ).factorial:O)*(a0⁻¹) ^ 24*exp (a0*(k+1)):=by gcongr
   _=wN*((2:O) ^ ε) ^ k:=by{rw[show a0*(k+1)=a0+a0*k by{ring},yi,qK];ring}
 have pn:1<=wN:=by{simpa using lE 0};set C:O:=wN ^ P0
 refine ⟨C,fun n hn=>?_⟩
 have cL:n≠0:=by{omega};simp only[aG,if_neg cL];rw[Finset.abs_prod]
 have fp:(n:O) ^ ε=∏p∈n.primeFactors,((p:O) ^ ε) ^ (n.factorization p):= by
  have nc:n=∏p∈n.primeFactors,p ^ (n.factorization p):=(AV cL).symm
  conv_lhs=>rw[nc]
  rw[Nat.cast_prod,<-Real.finsetProd_rpow _ _ (fun p _=>by positivity)]
  refine zN rfl fun p _=>?_
  rw[xH,<-w6 (p:O),<-xi (by positivity),zF,xi (by positivity),w6]
 rw[fp]
 have pP:∏p∈n.primeFactors,(if p<P0 then wN else 1)<=C:= by
  calc
   ∏p∈n.primeFactors,(if p<P0 then wN else 1) =∏_∈n.primeFactors.filter (· < P0),wN:=by rw[<-Finset.prod_filter]
   _=wN ^ (n.primeFactors.filter (· < P0)).card:=Finset.prod_const _
   _<=wN ^ P0:=pow_le_pow_right₀ pn (by
    have du:n.primeFactors.filter (· < P0)⊆range P0:=fun p hp=>
     xJ.mpr (xe.mp hp).2
    exact (CB du).trans (by simp))
 calc
  ∏p∈n.primeFactors,|au (c p) (n.factorization p)| <=∏p∈n.primeFactors,((if p<P0 then wN else 1)*((p:O) ^ ε) ^ (n.factorization p)):= by
   refine Finset.prod_le_prod (fun _ _=>w3 _) fun p hp=>?_
   have cQ:p.Prime:=(x8.mp hp).1;have cY:=bS (hc p cQ) (n.factorization p);by_cases cN:p<P0
   ·
    rw[if_pos cN]
    exact cY.trans ((lE (n.factorization p)).trans (mul_le_mul_of_nonneg_left
     (yc (by positivity)
      (x3 (by norm_num) (by exact_mod_cast cQ.two_le) hε.le) _)
     (by linarith)))
   ·
    rw[if_neg cN,ya]
    have r8:(25:O)<=(p:O) ^ ε:= by
     have h1:(25:O) ^ (ε⁻¹)<=(p:O):=(AY _).trans (by exact_mod_cast (not_lt.mp cN))
     calc
      (25:O)=((25:O) ^ (ε⁻¹)) ^ ε:=by rw[<-xi (by norm_num),Bi hε.ne',xE]
      _<=(p:O) ^ ε:=x3 (by positivity) h1 hε.le
    exact cY.trans ((by exact_mod_cast b3 (n.factorization p):
     ((n.factorization p+24).choose 24:O)<=(25:O) ^ (n.factorization p)).trans
     (yc (by norm_num) r8 _))
  _=(∏p∈n.primeFactors,(if p<P0 then wN else 1)) *∏p∈n.primeFactors,((p:O) ^ ε) ^ (n.factorization p):=zB
  _<=C *∏p∈n.primeFactors,((p:O) ^ ε) ^ (n.factorization p):=xa pP (Finset.prod_nonneg fun _ _=>by positivity)
theorem bB {c:ℕ->O} (hc:∀p:ℕ,p.Prime->|c p|<=1):
  ∃b:ℕ->P,(∀n,¬ IsPrimePow n->b n=0)/\(∀n,‖b n‖<=25)/\
   ∀s:P,1<s.re->
    LSeriesSummable (fun n=>((aG c n:O):P)) s/\
    LSeriesSummable b s/\
    LSeries (fun n=>((aG c n:O):P)) s=Complex.exp (LSeries b s):= by
 classical
 have hα_ex:∀p:ℕ,∃α:Fin 25->P,(∀l,‖α l‖=1)/\
   (p.Prime->∀X:P,ce (c p) X=∏l:Fin 25,(1 - α l*X)):= by
  intro p;by_cases hp:p.Prime
  {obtain ⟨α,hα,dO⟩:=cp (hc p hp);exact ⟨α,hα,fun _=>dO⟩};{exact ⟨fun _=>1,fun _=>As,fun h=>absurd h hp⟩}
 let αOf:ℕ->Fin 25->P:=fun p=>(hα_ex p).choose;have hα_norm:∀p l,‖αOf p l‖=1:=fun p=>(hα_ex p).choose_spec.1;have hα_fac:∀{p:ℕ},p.Prime->∀X:P,ce (c p) X=∏l:Fin 25,(1 - αOf p l*X):=fun hp=>(hα_ex _).choose_spec.2 hp
 let b:ℕ->P:=fun n=>
  if IsPrimePow n then
   let p:=n.minFac;let k:=n.factorization p
   ((k:P)⁻¹) *∑l:Fin 25,(αOf p l) ^ k
  else 0
 have j7:∀n,¬ IsPrimePow n->b n=0:=fun n hn=>by simp[b,hn]
 have lk:∀{p k:ℕ},p.Prime->1<=k->
   b (p ^ k)=((k:P)⁻¹) *∑l:Fin 25,(αOf p l) ^ k:= by
  intro p k hp hk;have eD:IsPrimePow (p ^ k):=hp.isPrimePow.pow (by omega)
  have gG:(p ^ k).minFac=p:= by
   have hdvd:(p ^ k).minFac∣p ^ k:=Cj _
   have cQ:(p ^ k).minFac.Prime:=BP (by
    have:=zw hp.one_lt (by omega:k≠0);omega)
   exact (yI cQ hp).mp (cQ.dvd_of_dvd_pow hdvd)
  have dO:(p ^ k).factorization p=k:=by{rw[Nat.Prime.factorization_pow hp,Finsupp.single_eq_same]};simp only[b,if_pos eD,gG,dO]
 have oh:∀n,‖b n‖<=25:= by
  intro n;by_cases eD:IsPrimePow n
  ·
   obtain ⟨p,k,hp,hk,rfl⟩:=(zP n).mp eD;rw[lk hp hk,xz,Bt,Cr]
   have dQ:‖∑l:Fin 25,(αOf p l) ^ k‖<=25:= by
    calc
     ‖∑l:Fin 25,(αOf p l) ^ k‖<=∑l:Fin 25,‖(αOf p l) ^ k‖:=norm_sum_le _ _
     _=∑_:Fin 25,(1:O):=xv rfl fun l _=>by rw[Dt,hα_norm p l,Cu]
     _=25:=by simp
   have d7:(1:O)<=k:=by exact_mod_cast hk
   calc
    (k:O)⁻¹ * ‖∑l:Fin 25,(αOf p l) ^ k‖<=1*25:=by{gcongr;exact zc d7}
    _=25:=ya _
  {simp[b,eD]}
 refine ⟨b,j7,oh,fun s hs=>?_⟩
 have gf:LSeriesSummable (fun n=>((aG c n:O):P)) s:= by
  set ε:O:=(s.re - 1)/2;have hε:0 < ε:=by{simp only[ε];linarith};obtain ⟨C,hC⟩:=bN hc ε hε;have hσ:1<s.re - ε:=by{simp only[ε];linarith};have dj:Summable (fun n:ℕ=>max C 0*((n:O) ^ (s.re - ε))⁻¹):=(Az.mpr hσ).mul_left _
  refine Summable.of_norm_bounded dj fun n=>?_
  unfold term;split_ifs with hn
  {simp;exact w4 (xK _ _) (Dv.mpr (w7 (zn _) _))}
  ·
   have cR:1<=n:=xb hn
   rw[yj,xj,w9,show (n:P)=((n:O):P) by simp,w8 (by positivity)]
   calc
    |aG c n| / (n:O) ^ s.re <=(C*(n:O) ^ ε)/(n:O) ^ s.re:=by gcongr;exact hC n cR
    _<=(max C 0*(n:O) ^ ε)/(n:O) ^ s.re:=by gcongr;exact x5 _ _
    _=max C 0*((n:O) ^ (s.re - ε))⁻¹:=by{rw[ye,xW];congr 1;rw[<-xu (by positivity),<-xd (by positivity),<-xu (by positivity)];congr 1;ring}
 have e5:LSeriesSummable b s:= by
  refine Summable.of_norm_bounded ((LSeriesSummable_one_iff.mpr hs).norm.mul_left 25) fun n=>?_
  unfold term;split_ifs with hn
  {simp}
  ·
   simp only[yj,Pi.one_apply,As]
   rw[show 25*(1/‖(n:P) ^ s‖)=25/‖(n:P) ^ s‖ by ring]
   gcongr;exact oh n
 refine ⟨gf,e5,?_⟩
 have ex:∀{p:ℕ} (hp:p.Prime) (k:ℕ),
   (((p:ℕ) ^ k:ℕ):P) ^ (-s)=((p:P) ^ (-s)) ^ k:= by
  intro p hp k
  rw[xT (yY.mpr (yZ k hp.ne_zero)),
   xT (yY.mpr hp.ne_zero),
   <-Complex.exp_nat_mul,xH,
   <-y9 p,<-Complex.ofReal_pow,<-yk (by positivity),
   AC,zu]
  congr 1;push_cast;ring
 have g5:∀(p:ℕ) (hp:p.Prime),
   LSeriesSummable (fun n=>((ap p (c p) n:O):P)) s:= by
  intro p hp
  refine Summable.of_norm_bounded gf.norm fun n=>?_
  unfold term;split_ifs with hn
  {simp}
  ·
   by_cases c9:n=p ^ (n.factorization p)
   ·
    have gO:ap p (c p) n=aG c n:= by
     rw[ap,if_pos ⟨hp,hn,c9⟩];by_cases he:n.factorization p=0
     {have cR:n=1:=by{simpa[he] using c9};subst cR;simp[bp,aG]}
     ·
      simp only[aG,if_neg hn]
      have iV:n.primeFactors={p}:= by
       conv_lhs=>rw[c9]
       rw[Ez p he,hp.primeFactors]
      rw[iV,Ca]
    dsimp only;rw[gO]
   {simp[ap,hp,hn,c9];positivity}
 have k4:∀(p:ℕ) (hp:p.Prime),
   LSeries (fun n=>((ap p (c p) n:O):P)) s=Complex.exp (∑' k:ℕ,term b s (p ^ (k+1))):= by
  intro p hp;set z:P:=(p:P) ^ (-s);have sc:‖z‖<1:=by{dsimp only[z];rw[show (p:P)=((p:ℕ):O) by{simp},w8 (AD.mpr hp.pos)];simp only[neg_re,xu (by positivity:(0:O)<=p)];exact A7 (Real.one_lt_rpow (by exact_mod_cast hp.one_lt) (by linarith))}
  have lu:∀l:Fin 25,
    HasSum (fun k:ℕ=>(αOf p l*z) ^ (k+1)/(k+1:P))
     (-Complex.log (1 - αOf p l*z)):=fun l=>by
   have hw:‖αOf p l*z‖<1:=by{rw[xz,hα_norm p l,ya];exact sc};simpa using (hasSum_nat_add_iff' 1).mpr (CH hw)
  have pU:∑' k:ℕ,term b s (p ^ (k+1))=
    ∑l:Fin 25,(-Complex.log (1 - αOf p l*z)):= by
   have d8:∀k:ℕ,term b s (p ^ (k+1))=
     ∑l:Fin 25,(αOf p l*z) ^ (k+1)/(k+1:P):= by
    intro k;have fc:p ^ (k+1)≠0:=yZ _ hp.ne_zero;rw[term,if_neg fc,lk hp (CV k),ye,<-y8,ex hp (k+1),xW,Bn,yX]
    refine xv rfl fun l _=>by rw[zA,pow_succ'];push_cast;ring
   simp_rw[d8];rw[Summable.tsum_finsetSum (fun l _=>(lu l).summable)];exact xv rfl fun l _=>(lu l).tsum_eq
  have mt:Complex.exp (∑' k:ℕ,term b s (p ^ (k+1)))=(ce (c p) z)⁻¹:= by
   rw[pU,Complex.exp_sum,hα_fac hp z,<-DW]
   refine zN rfl fun l _=>?_
   rw[Complex.exp_neg,Complex.exp_log];intro h0;have cK:αOf p l*z=1:=(Er.mp h0).symm;have:=xG norm cK;rw[xz,hα_norm p l,ya,As] at this;linarith
  rw[mt]
  have lb:LSeries (fun n=>((ap p (c p) n:O):P)) s=
    ∑' k:ℕ,((au (c p) k:O):P)*z ^ k:= by
   unfold LSeries;have eM:Function.Injective (fun k:ℕ=>p ^ k):=z8 hp.two_le
   refine Aq (fun x=>p ^ x.1) ?_ ?_ ?_
   {intro x y h;exact Subtype.ext (eM h)}
   ·
    intro n hn;have cP:term (fun n=>((ap p (c p) n:O):P)) s n≠0:=ze.mp hn;unfold term at cP;split_ifs at cP with h0
    {exact absurd rfl cP}
    ·
     have jj:ap p (c p) n≠0:=by{intro hh;simp[hh] at cP};have c9:n=p ^ (n.factorization p):=by{by_contra hh;rw[ap,if_neg (fun h'=>hh h'.2.2)] at jj;exact jj rfl}
     refine ⟨⟨n.factorization p,?_⟩,c9.symm⟩
     refine ze.mpr ?_
     have dG:((au (c p) (n.factorization p):O):P)*z ^ (n.factorization p)=
       term (fun n=>((ap p (c p) n:O):P)) s n:= by
      rw[term,if_neg h0,ap,if_pos ⟨hp,h0,c9⟩,ye,<-y8]
      congr 1;conv_rhs=>rw[c9]
      exact (ex hp _).symm
     rw[dG,term,if_neg h0];exact cP
   {intro x;have fc:p ^ x.1≠0:=yZ _ hp.ne_zero;rw[term,if_neg fc,ap,if_pos ⟨hp,fc,by rw[Nat.Prime.factorization_pow hp,Finsupp.single_eq_same]⟩,Nat.Prime.factorization_pow hp,Finsupp.single_eq_same,ye,<-y8,ex hp]}
  rw[lb];set g:ℕ->P:=fun k=>((au (c p) k:O):P)*z ^ k
  have nw:Summable g:= by
   have h1:=(g5 p hp).comp_injective (z8 hp.two_le)
   refine h1.congr fun k=>?_
   have fc:p ^ k≠0:=yZ _ hp.ne_zero;change term (fun n=>((ap p (c p) n:O):P)) s (p ^ k)=g k;rw[term,if_neg fc,ap,if_pos ⟨hp,fc,by rw[Nat.Prime.factorization_pow hp,Finsupp.single_eq_same]⟩,Nat.Prime.factorization_pow hp,Finsupp.single_eq_same,ye,<-y8,ex hp]
  have dA:∀d:ℕ,z ^ d*(∑' k:ℕ,g k)=∑' k:ℕ,if d<=k then g (k - d)*z ^ d else 0:= by
   intro d;rw[<-tsum_mul_left];symm
   refine Aq (fun x=>x.1+d) ?_ ?_ ?_
   {intro x y h;exact Subtype.ext (by dsimp at h;omega)}
   ·
    intro k hk;have cP:(if d<=k then g (k - d)*z ^ d else 0)≠0:=by{simpa[ze] using hk};have cZ:d<=k:=by{by_contra hh;simp[hh] at cP}
    refine ⟨⟨k - d,?_⟩,zt cZ⟩
    simp only[ze];intro h0;exact cP (by rw[if_pos cZ,zF,h0])
   {intro x;simp[zF]}
  have mi:ce (c p) z*(∑' k:ℕ,g k)=1:= by
   unfold ce;have h0:Summable g:=nw
   have h1:Summable (fun k=>if 1<=k then (-(c p:P))*(g (k - 1)*z) else 0):=
    ((h0.mul_right z).mul_left (-(c p:P))).comp_injective
     (by intro a b h;dsimp at h;omega:Function.Injective (fun k:ℕ=>k)) |> fun _=>
     (yO 1).mp (((h0.mul_right z).mul_left (-(c p:P))).congr fun k=>by simp)
   have fK:Summable (fun k=>if 24<=k then (c p:P)*(g (k - 24)*z ^ 24) else 0):=(yO 24).mp (((h0.mul_right (z ^ 24)).mul_left (c p:P)).congr fun k=>by simp)
   have fh:Summable (fun k=>if 25<=k then -(g (k - 25)*z ^ 25) else 0):=(yO 25).mp (((h0.mul_right (z ^ 25)).neg).congr fun k=>by simp)
   calc
    (1 - (c p:P)*z+(c p:P)*z ^ 24 - z ^ 25)*(∑' k,g k) =(∑' k,g k)+(-(c p:P))*(z ^ 1 *∑' k,g k)+(c p:P)*(z ^ 24 *∑' k,g k)+(-(z ^ 25 *∑' k,g k)):=by ring
    _=(∑' k,g k)+(∑' k,if 1<=k then (-(c p:P))*(g (k - 1)*z) else 0)+
      (∑' k,if 24<=k then (c p:P)*(g (k - 24)*z ^ 24) else 0)+
      (∑' k,if 25<=k then -(g (k - 25)*z ^ 25) else 0):= by
     rw[dA 1,dA 24,dA 25,<-tsum_mul_left,<-tsum_mul_left,<-tsum_neg];simp only[BD,mul_ite,yz,neg_ite,Cb]
    _=∑' k:ℕ,(g k+(if 1<=k then (-(c p:P))*(g (k - 1)*z) else 0)+
      (if 24<=k then (c p:P)*(g (k - 24)*z ^ 24) else 0)+
      (if 25<=k then -(g (k - 25)*z ^ 25) else 0)):= by
     rw[<-h0.tsum_add h1,<-(h0.add h1).tsum_add fK,<-((h0.add h1).add fK).tsum_add fh]
    _=1:= by
     rw[A3 0]
     {simp[g,bp]}
     ·
      intro k hk
      cases k with
      | zero=>exact absurd rfl hk
      | succ r=>
       simp only[show 1<=r+1 by omega,AO,zR,g,au]
       have oo:z ^ r*z=z ^ (r+1):=(Bc z r).symm
       have rZ:(if 24<=r+1 then (c p:P)*(((au (c p) (r+1 - 24):O):P)*z ^ (r+1 - 24)*z ^ 24) else 0)=
         (if 24<=r+1 then (c p:P)*((au (c p) (r+1 - 24):O):P) else 0)*z ^ (r+1):= by
        split_ifs with hh
        {rw[xW,xW,<-BE,zt hh]};{ring}
       have rc:(if 25<=r+1 then -(((au (c p) (r+1 - 25):O):P)*z ^ (r+1 - 25)*z ^ 25) else 0)=
         -(if 25<=r+1 then ((au (c p) (r+1 - 25):O):P) else 0)*z ^ (r+1):= by
        split_ifs with hh
        {rw[xW,<-BE,zt hh];ring};{ring}
       rw[rZ,rc];push_cast
       have t7:(↑(if 23<=r then c p*au (c p) (r - 23) else 0):P)=
        if 23<=r then (c p:P)*((au (c p) (r - 23):O):P) else 0:=by split_ifs <;> simp
       have uq:(↑(if 24<=r then au (c p) (r - 24) else 0):P)=
        if 24<=r then ((au (c p) (r - 24):O):P) else 0:=by split_ifs <;> simp
       rw[t7,uq,show ((au (c p) r:O):P)*z ^ r*z=((au (c p) r:O):P)*z ^ (r+1) by
        rw[xW,oo]]
       ring
  exact eq_inv_of_mul_eq_one_right mi
 have ke:∀M:ℕ,
   LSeriesSummable (fun n=>((ak M c n:O):P)) s/\
   LSeries (fun n=>((ak M c n:O):P)) s=Complex.exp (∑p∈(Icc 1 M).filter Nat.Prime,∑' k:ℕ,term b s (p ^ (k+1))):= by
  intro M;induction M with
  | zero=>
   refine ⟨xU (s:={1}) fun n hn=>by
    simp[term,ak,aU,y6.not.mp hn],?_⟩
   simp[LSeries,ak,aU]
   rw[A3 1 (fun n hn=>by simp[term,hn])]
   simp[term]
  | succ m ih=>
   by_cases hp:(m+1).Prime
   ·
    have dm:(Icc 1 (m+1)).filter Nat.Prime=insert (m+1) ((Icc 1 m).filter Nat.Prime):=by{ext x;simp only[xe,xI,y2];constructor;{rintro ⟨⟨h1,h2⟩,hx⟩;by_cases h:x=m+1 <;> [exact Or.inl h;exact Or.inr ⟨⟨h1,by omega⟩,hx⟩]};{rintro (rfl | ⟨⟨h1,h2⟩,hx⟩) <;> [exact ⟨⟨by omega,le_rfl⟩,hp⟩;exact ⟨⟨h1,by omega⟩,hx⟩]}}
    have js:LSeriesSummable (fun n=>((ak (m+1) c n:O):P)) s/\
      LSeries (fun n=>((ak (m+1) c n:O):P)) s=LSeries (fun n=>((ak m c n:O):P)) s *LSeries (fun n=>((ap (m+1) (c (m+1)) n:O):P)) s:= by
     have mP:LSeriesSummable (fun n=>((ak (m+1) c n:O):P)) s:= by
      refine Summable.of_norm_bounded gf.norm fun n=>?_
      unfold term;split_ifs
      {simp};{dsimp only;rw[bq];split_ifs <;> simp <;> positivity}
     refine ⟨mP,?_⟩
     have nR:LSeries (fun n=>((ak m c n:O):P)) s *
       LSeries (fun n=>((ap (m+1) (c (m+1)) n:O):P)) s=
       LSeries (fun n=>((ak (m+1) c n:O):P)) s:= by
      have:=LSeries_convolution' ih.1 (g5 (m+1) hp)
      rw[<-this]
      refine xD fun n=>?_
      unfold term;split_ifs with cL
      {rfl}
      ·
       congr 1
       simp only[ak,if_pos hp,ay,LSeries.convolution,ArithmeticFunction.mul_apply]
       push_cast
       refine Ds Prod.fst
        (fun x hx=>by
         rw[Aj] at hx
         exact zM.mpr ⟨⟨x.2,hx.1.symm⟩,cL⟩)
        (fun x hx y hy cK=>by
         rw[Cw,Aj] at hx hy
         have c8:0<x.1:= by
          by_contra h0;have:x.1=0:=by omega
          rw[this,zo] at hx;exact cL hx.1.symm
         exact Prod.ext cK (BC c8 (hx.1.trans (by rw[cK];exact hy.1.symm))))
        (fun d hd=>⟨(d,n/d),by
         have hdvd:=yx hd;rw[Cw,Aj]
         exact ⟨Nat.mul_div_cancel' hdvd,cL⟩,rfl⟩)
        (fun x hx=>by
         rw[Aj] at hx
         have c8:0<x.1:= by
          by_contra h0;have:x.1=0:=by omega
          rw[this,zo] at hx;exact cL hx.1.symm
         have hq:x.2=n/x.1:=by{rw[<-hx.1,Nat.mul_div_cancel_left _ c8]};have iC:n/x.1≠0:=by{intro h0;rw[<-hq] at h0;rw[h0,yz] at hx;exact cL hx.1.symm};rw[hq]
         change ((if x.1=0 then (0:P) else (ak m c x.1:P)) *
          (if n/x.1=0 then (0:P) else (ap (m+1) (c (m+1)) (n/x.1):P)))=
          (ak m c x.1:P)*(ap (m+1) (c (m+1)) (n/x.1):P)
         rw[if_neg c8.ne',if_neg iC])
     exact nR.symm
    refine ⟨js.1,?_⟩
    rw[js.2,ih.2,k4 (m+1) hp,<-Dj,dm,yQ (by simp),AM]
   {have dm:(Icc 1 (m+1)).filter Nat.Prime=(Icc 1 m).filter Nat.Prime:=by{ext x;simp only[xe,xI];constructor;{rintro ⟨⟨h1,h2⟩,hx⟩;exact ⟨⟨h1,by have:x≠m+1:=fun h=>hp (h ▸ hx);omega⟩,hx⟩};{rintro ⟨⟨h1,h2⟩,hx⟩;exact ⟨⟨h1,by omega⟩,hx⟩}};simpa[ak,hp,dm] using ih}
 have mG:Tendsto (fun M:ℕ=>LSeries (fun n=>((ak M c n:O):P)) s) atTop
   (𝓝 (LSeries (fun n=>((aG c n:O):P)) s)):= by
  refine tendsto_tsum_of_dominated_convergence gf.norm (fun n=>?_) (xc fun M n=>?_)
  ·
   refine yT.congr' ?_
   filter_upwards [AK n] with M hM;unfold term;split_ifs with h0
   {rfl}
   ·
    congr 1;dsimp only;rw[bq,if_pos ⟨h0,fun p hp=>
     Bd (z1 (xb h0) (x8.mp hp).2.1) hM⟩]
  {unfold term;split_ifs;{simp};{dsimp only;rw[bq];split_ifs <;> simp <;> positivity}}
 have nO:Tendsto (fun M:ℕ=>Complex.exp (∑p∈(Icc 1 M).filter Nat.Prime,
   ∑' k:ℕ,term b s (p ^ (k+1)))) atTop (𝓝 (Complex.exp (LSeries b s))):= by
  refine Af.continuousAt.tendsto.comp ?_
  have jy:Summable (fun p:ℕ=>if p.Prime then∑' k:ℕ,term b s (p ^ (k+1)) else 0):= by
   have h1:Summable (fun pk:Nat.Primes × ℕ=>‖term b s ((pk.1:ℕ) ^ (pk.2+1))‖):=
    e5.norm.comp_injective (by
     rintro ⟨⟨p,hp⟩,j⟩ ⟨⟨q,hq⟩,k⟩ cK;dsimp at cK
     have j2:p=q:=(yI hp hq).mp
      (hp.dvd_of_dvd_pow (by rw[<-cK];exact D3 p (by omega)))
     subst j2
     exact Prod.ext rfl (by have:=z8 hp.two_le cK;omega))
   have h2:Summable (fun p:Nat.Primes=>∑' k:ℕ,‖term b s ((p:ℕ) ^ (k+1))‖):=((BS fun _=>xM _).mp h1).2
   have h2':Summable (fun n:ℕ=>if n.Prime then∑' k:ℕ,‖term b s (n ^ (k+1))‖ else 0):= by
    refine yg (c:=∑' p:Nat.Primes,∑' k:ℕ,‖term b s ((p:ℕ) ^ (k+1))‖)
     (fun n=>by split_ifs;exact yl fun _=>xM _;exact le_rfl) fun S=>?_
    rw[<-BG]
    refine (yb (fun _ _=>le_rfl)).trans ?_
    let Pfin:Finset Nat.Primes:=(S.filter Nat.Prime).attach.image
     (fun x=>(⟨x.1,(xe.mp x.2).2⟩:Nat.Primes))
    have fx:∑n∈S.filter Nat.Prime,∑' k:ℕ,‖term b s (n ^ (k+1))‖=
      ∑p∈Pfin,∑' k:ℕ,‖term b s ((p:ℕ) ^ (k+1))‖:= by
     have oi:∑p∈Pfin,∑' k:ℕ,‖term b s ((p:ℕ) ^ (k+1))‖=
       ∑x∈(S.filter Nat.Prime).attach,∑' k:ℕ,‖term b s (x.1 ^ (k+1))‖:=
      Cx fun _ _ _ _ h=>Subtype.ext (xG (fun p:Nat.Primes=>(p:ℕ)) h)
     rw[oi]
     exact (Finset.sum_attach (S.filter Nat.Prime)
      (fun n=>∑' k:ℕ,‖term b s (n ^ (k+1))‖)).symm
    rw[fx];exact h2.sum_le_tsum Pfin fun _ _=>yl fun _=>xM _
   exact h2'.of_norm_bounded fun n=>by{split_ifs with hp;{exact xZ (h1.prod_factor ⟨n,hp⟩)};{simp}}
  have fN:∑' p:ℕ,(if p.Prime then∑' k:ℕ,term b s (p ^ (k+1)) else 0)=LSeries b s:= by
   rw[LSeries,bP e5 (fun n hn=>by simp[term,j7 n hn])]
   refine Aq (fun x=>(x.1:ℕ)) (fun _ _ h=>Subtype.ext (Subtype.ext h)) ?_ ?_
   {intro n hn;have cP:(if n.Prime then∑' k:ℕ,term b s (n ^ (k+1)) else 0)≠0:=ze.mp hn;have hp:n.Prime:=by{by_contra hh;simp[hh] at cP};exact ⟨⟨⟨n,hp⟩,ze.mpr (by simpa[hp] using cP)⟩,rfl⟩};{intro x;simp[x.1.2]}
  rw[<-fN];have kj:=jy.hasSum.tendsto_sum_nat
  refine (kj.comp (Eg 1)).congr fun M=>?_
  rw[BG];symm
  refine At (fun x hx=>xJ.mpr (by
   have:=xI.mp hx;dsimp;omega)) (fun x hx dd=>?_)
  have c4:x=0:=by{simp only[xJ,xI,not_and,not_le] at hx dd;omega};subst c4;simp[AT]
 exact z4 mG (nO.congr fun M=>(ke M).2.symm)
lemma cn
  (P_sup:ℕ->Prop) (hP_pos:∀n,P_sup n->1<=n)
  (M:(ℕ->O)->(ℕ->O))
  (B q:O) (hB:0<=B) (iC:0<=q) (km:q<1)
  (i7:∀u,aD u->ab u<=B->(∀n,¬ P_sup n->u n=0)->aD (M u)/\ab (M u)<=B/\(∀n,¬ P_sup n->M u n=0))
  (ls:∀u u',aD u->aD u'->ab u<=B->ab u'<=B->
   (∀n,¬ P_sup n->u n=0)->(∀n,¬ P_sup n->u' n=0)->
   ab (fun n=>M u n - M u' n)<=q*ab (fun n=>u n - u' n)):
  ∃u:ℕ->O,aD u/\ab u<=B/\(∀n,¬ P_sup n->u n=0)/\
   (∀n,M u n=u n):= by
 have lm:∀n,1<=n->0<ag n:=fun n hn=>by{unfold ag;rw[if_neg (by omega)];exact xg (by exact_mod_cast hn) _};let seq:ℕ->ℕ->O:=Nat.rec (fun _=>0) (fun _ prev=>M prev)
 have cT:∀k,aD (seq k)/\ab (seq k)<=B/\(∀n,¬ P_sup n->seq k n=0):= by
  intro k;induction k with
  | zero=>exact ⟨cB,by simpa[seq,ab] using hB,fun _ _=>rfl⟩
  | succ m ih=>exact i7 (seq m) ih.1 ih.2.1 ih.2.2
 have de:∀k,ab (fun n=>seq (k+1) n - seq k n)<=q ^ k*B:= by
  intro k;induction k with
  | zero=>
   have rp:(fun n=>seq (0+1) n - seq 0 n)=seq 1:=by{ext n;simp[seq]};rw[Eq,ya,rp];exact (cT 1).2.1
  | succ m ih=>
   have h:=ls (seq (m+1)) (seq m) (cT (m+1)).1 (cT m).1
    (cT (m+1)).2.1 (cT m).2.1 (cT (m+1)).2.2 (cT m).2.2
   exact h.trans (by rw[pow_succ',xW];exact mul_le_mul_of_nonneg_left ih iC)
 have gw:∀n,1<=n->CauchySeq (fun k=>seq k n):= by
  intro n hn;have t4:0<ag n:=lm n hn
  refine cauchySeq_of_le_geometric q (B/ag n) km fun k=>?_
  rw[Real.dist_eq,CU];have h1:|seq (k+1) n - seq k n| * ag n<=ab (fun m=>seq (k+1) m - seq k m):=(al (cT (k+1)).1 (cT k).1).2.le_tsum n (fun _ _=>w4 (w3 _) (ad _));rw[CJ,Cf t4];exact h1.trans ((de k).trans_eq (zF _ _))
 classical
 let uLim:ℕ->O:=fun n=>
  if h:1<=n then (Db (gw n h)).choose else 0
 have g9:∀n,1<=n->Tendsto (fun k=>seq k n) atTop (𝓝 (uLim n)):=fun n h=>by{simp only[uLim,dif_pos h];exact (Db (gw n h)).choose_spec}
 have g3:∀n,¬ P_sup n->uLim n=0:=fun n hn=>by
  by_cases h1:1<=n
  ·
   exact z4 (g9 n h1)
    (by
     simp[show∀k,seq k n=0 from fun k=>(cT k).2.2 n hn]:
     Tendsto (fun k=>seq k n) atTop (𝓝 0))
  {simp[uLim,dif_neg h1]}
 have dC:aD uLim/\ab uLim<=B:= by
  have c3:∀S:Finset ℕ,∑n∈S,|uLim n| * ag n<=B:=fun S=>by
   have ht:Tendsto (fun k=>∑n∈S,|seq k n| * ag n) atTop (𝓝 (∑n∈S,|uLim n| * ag n)):= by
    refine tendsto_finsetSum S fun n _=>?_
    by_cases h1:1<=n;{exact ((g9 n h1).abs).mul_const _};{have cL:n=0:=by{omega};subst cL;simp[ag]}
   exact DK ht (xc fun k=>
    ((cT k).1.2.sum_le_tsum S (fun _ _=>w4 (w3 _) (ad _))).trans (cT k).2.1)
  have hs:=yg (fun _=>w4 (w3 _) (ad _)) c3;exact ⟨⟨by simp[uLim],hs⟩,hs.tsum_le_of_sum_le c3⟩
 have eQ:∀j:ℕ,ab (fun n=>uLim n - seq j n)<=q ^ j*B/(1 - q):= by
  intro j
  have ns:∀k:ℕ,j<=k->
    ab (fun n=>seq k n - seq j n)<=q ^ j*B/(1 - q):= by
   intro k vj
   have fe:∀d:ℕ,ab (fun n=>seq (j+d) n - seq j n)<=
     (∑r∈range d,q ^ (j+r))*B:= by
    intro d;induction d with
    | zero=>simp[ab]
    | succ e ih=>
     have hdec:(fun n=>seq (j+(e+1)) n - seq j n)=
       fun n=>(seq (j+e+1) n - seq (j+e) n)+(seq (j+e) n - seq j n):= by
      ext n;rw[show j+(e+1)=j+e+1 by omega];ring
     rw[hdec]
     refine (av (al (cT (j+e+1)).1 (cT (j+e)).1)
      (al (cT (j+e)).1 (cT j).1)).trans ?_
     rw[Ch,BF];linarith [de (j+e),ih]
   have dw:∑r∈range (k - j),q ^ (j+r)<=q ^ j/(1 - q):= by
    rw[show∑r∈range (k - j),q ^ (j+r)=q ^ j *∑r∈range (k - j),q ^ r by
     rw[yX];refine xv rfl fun r _=>BE q j r]
    rw[ye]
    exact mul_le_mul_of_nonneg_left
     (((zl iC km).summable.sum_le_tsum _ (fun _ _=>by positivity)).trans_eq
      (zl iC km).tsum_eq) (by positivity)
   have h:=(fe (k - j)).trans (xa dw hB);rw[Nat.add_sub_cancel' vj] at h;exact h.trans_eq (by ring)
  refine (al dC.1 (cT j).1).2.tsum_le_of_sum_le fun S=>?_
  have ht:Tendsto (fun k=>∑n∈S,|seq k n - seq j n| * ag n) atTop
    (𝓝 (∑n∈S,|uLim n - seq j n| * ag n)):= by
   refine tendsto_finsetSum S fun n _=>?_
   by_cases h1:1<=n;{exact (((g9 n h1).sub yT).abs).mul_const _};{have cL:n=0:=by{omega};subst cL;simp[ag]}
  exact DK ht (by
   filter_upwards [AK j] with k hk
   exact ((al (cT k).1 (cT j).1).2.sum_le_tsum S
    (fun _ _=>w4 (w3 _) (ad _))).trans (ns k hk))
 have gq:=i7 uLim dC.1 dC.2 g3
 have kZ:ab (fun n=>M uLim n - uLim n)=0:= by
  refine le_antisymm ?_ (aw _)
  have ht:Tendsto (fun j:ℕ=>(q+1)*(q ^ j*B/(1 - q))) atTop (𝓝 0):=by{have h1:=((tendsto_pow_atTop_nhds_zero_of_lt_one iC km).mul_const B).div_const (1 - q);simpa using h1.const_mul (q+1)}
  refine ge_of_tendsto ht (xc fun j=>?_)
  have hdec:(fun n=>M uLim n - uLim n)=
    fun n=>(M uLim n - M (seq j) n)+(seq (j+1) n - uLim n):= by
   ext n;simp only[seq];ring
  rw[hdec]
  refine (av (al gq.1 (cT (j+1)).1)
   (al (cT (j+1)).1 dC.1)).trans ?_
  have h1:ab (fun n=>M uLim n - seq (j+1) n)<=q*ab (fun n=>uLim n - seq j n):=ls uLim (seq j) dC.1 (cT j).1 dC.2 (cT j).2.1 g3 (cT j).2.2
  have h2:ab (fun n=>seq (j+1) n - uLim n)=ab (fun n=>uLim n - seq (j+1) n):=xD fun n=>by rw[CU]
  rw[h2]
  have h3:q ^ (j+1)*B/(1 - q)<=q ^ j*B/(1 - q):=
   xx (xa (pow_le_pow_of_le_one iC km.le (Nat.le_succ j)) hB)
    (by linarith)
  have cV:=mul_le_mul_of_nonneg_left (eQ j) iC;linarith only[h1,h2,cV,eQ (j+1),h3]
 refine ⟨uLim,dC.1,dC.2,g3,fun n=>?_⟩
 by_cases h1:1<=n;{have cZ:|M uLim n - uLim n| * ag n<=0:=((al gq.1 dC.1).2.le_tsum n (fun _ _=>w4 (w3 _) (ad _))).trans_eq kZ;have h0:|M uLim n - uLim n|=0:=by{have t4:=lm n h1;nlinarith [w3 (M uLim n - uLim n)]};exact Er.mp (abs_eq_zero.mp h0)};{have cL:n=0:=by{omega};subst cL;rw[gq.1.1,dC.1.1]}
def aa (N n:ℕ):O:=
 if n=0 then 0 else (n:O) ^ ((1:O)/25)/(N:O) ^ 2
lemma ar {N n:ℕ} (hN:1<=N) (hn:1<=n):0<aa N n:=by unfold aa;rw[if_neg (by omega)];positivity
lemma am {N n:ℕ} (hN:1<=N) (hn:1<=n):
  (aa N n) ^ (-(15:O))=(N:O) ^ (30:ℕ)*ag n:= by
 unfold aa ag;rw[if_neg (by omega),if_neg (by omega),BK (by positivity) (by positivity),<-xi (by positivity),<-w6 (N:O) 2,<-xi (by positivity)]
 rw[show ((1:O)/25) * -15=-(3:O)/5 by norm_num,
  show ((2:ℕ):O) * -15=-((30:ℕ):O) by norm_num,
  xu (by positivity),w6,div_inv_eq_mul,zF]
lemma bo {N n:ℕ} (hN:1<=N) (hn:1<=n):
  aa N n<(N:O)⁻¹<->n<N ^ 25:= by
 unfold aa;rw[if_neg (by omega)];have cS:(0:O)<N:=by exact_mod_cast hN
 rw[div_lt_iff₀ (by positivity),show (N:O)⁻¹ * (N:O) ^ 2=(N:O) by field_simp]
 constructor
 ·
  intro h;have h1:=Real.rpow_lt_rpow (by positivity) h (by norm_num:(0:O)<25)
  rw[<-xi (by positivity),show ((1:O)/25)*25=1 by norm_num,xE,
   show (N:O) ^ (25:O)=((N ^ 25:ℕ):O) by
    rw[show (25:O)=((25:ℕ):O) by norm_num,w6,xH]] at h1
  exact_mod_cast h1
 ·
  intro h;have h1:(n:O)<(N:O) ^ (25:O):=by{rw[show (25:O)=((25:ℕ):O) by{norm_num},w6];exact_mod_cast h};have h2:=Real.rpow_lt_rpow (by positivity) h1 (by norm_num:(0:O)<1/25)
  rwa [<-xi (by positivity),show (25:O)*(1/25)=1 by norm_num,xE] at h2
def bh (N:ℕ) (r:O) (p:ℕ):Prop:=
 let x:O:=((N:O) ^ 2*r) ^ 25
 p.Prime/\x<(p:O)/\(p:O)<=x+x ^ ((4:O)/5)
def aC (N:ℕ) (r:O):Finset ℕ:=
 let x:O:=((N:O) ^ 2*r) ^ 25
 (Icc 1 ⌊x+x ^ ((4:O)/5)⌋₊).filter (fun p=>p.Prime/\x<(p:O))
lemma aP {N:ℕ} {r:O} (hr:0<=r) {p:ℕ}:p∈aC N r<->bh N r p:=by simp only[aC,bh,xe,xI];set x:O:=((N:O) ^ 2*r) ^ 25;have c4:0<=x:=by{positivity};constructor;{rintro ⟨⟨_,h2⟩,hp,eb⟩;exact ⟨hp,eb,(zr (by positivity)).mp h2⟩};{rintro ⟨hp,eb,cZ⟩;exact ⟨⟨hp.pos,(zr (by positivity)).mpr cZ⟩,hp,eb⟩}
def aj (N:ℕ) (r:O) (p:ℕ):O:=
 if r<(N:O)⁻¹ then 0
 else if p∈aC N r then ((aC N r).card:O)⁻¹ else 0
lemma ao (N:ℕ) (r:O) (p:ℕ):0<=aj N r p:=by unfold aj;split_ifs <;> positivity
lemma a6 {N p:ℕ} (hN:1<=N) (r:O) (hp:p<=N ^ 25):aj N r p=0:= by
 unfold aj;split_ifs with hr cT
 {rfl}
 ·
  exfalso;have tK:(N:O)⁻¹<=r:=not_lt.mp hr;have cS:(0:O)<N:=by{exact_mod_cast hN};have eI:0<=r:=Bd (Dv.mpr cS.le) tK;have dT:bh N r p:=(aP eI).mp cT
  have na:((N ^ 25:ℕ):O)<=((N:O) ^ 2*r) ^ 25:= by
   have h1:(N:O)<=(N:O) ^ 2*r:= by
    calc
     (N:O)=(N:O) ^ 2*(N:O)⁻¹:=by field_simp
     _<=(N:O) ^ 2*r:=by gcongr
   calc
    ((N ^ 25:ℕ):O)=(N:O) ^ 25:=xH _ _
    _<=((N:O) ^ 2*r) ^ 25:=yc (by positivity) h1 25
  linarith [dT.2.1,show (p:O)<=((N ^ 25:ℕ):O) by exact_mod_cast hp]
 {rfl}
lemma bK (N p:ℕ):MeasurableSet {r:O | 0<r/\bh N r p}:= by
 by_cases hp:p.Prime
 ·
  have iR:Continuous (fun r:O=>((N:O) ^ 2*r) ^ 25):=(wX.mul x4).pow 25;have p4:Continuous (fun r:O=>((N:O) ^ 2*r) ^ 25+(((N:O) ^ 2*r) ^ 25) ^ ((4:O)/5)):=iR.add (iR.rpow_const fun _=>Or.inr (by norm_num))
  have ot:{r:O | 0<r/\bh N r p}=
    Ioi (0:O)∩{r | ((N:O) ^ 2*r) ^ 25<(p:O)}∩
     {r | (p:O)<=((N:O) ^ 2*r) ^ 25+(((N:O) ^ 2*r) ^ 25) ^ ((4:O)/5)}:= by
   ext r;simp[bh,hp,and_assoc]
  rw[ot]
  exact (wW.inter (AW iR wX).measurableSet).inter
   (isClosed_le wX p4).measurableSet
 ·
  convert MeasurableSet.empty
  ext r;simp[bh,hp]
lemma b4 (N:ℕ):Measurable (fun r:O=>if 0<r then ((aC N r).card:O) else 0):= by
 have cK:(fun r:O=>if 0<r then ((aC N r).card:O) else 0)=
   fun r=>∑' p:ℕ,{s:O | 0<s/\bh N s p}.indicator (fun _=>(1:O)) r:= by
  ext r;by_cases hr:0<r
  ·
   rw[if_pos hr]
   rw[zW (s:=aC N r) fun p hp=>by
    rw[Set.indicator_of_notMem]
    intro h;exact hp ((aP hr.le).mpr h.2)]
   calc
    ((aC N r).card:O)=∑_∈aC N r,(1:O):=by simp
    _=∑p∈aC N r,{s:O | 0<s/\bh N s p}.indicator (fun _=>(1:O)) r:=
     xv rfl fun p hp=>
      (Set.indicator_of_mem (s:={s:O | 0<s/\bh N s p})
       ⟨hr,(aP hr.le).mp hp⟩ (fun _=>(1:O))).symm
  ·
   rw[if_neg hr];symm
   rw[show (fun p:ℕ=>{s:O | 0<s/\bh N s p}.indicator (fun _=>(1:O)) r)=fun _=>0 from
    funext fun p=>Set.indicator_of_notMem (fun h=>hr h.1) _,tsum_zero]
 rw[cK];exact xy fun p=>xp.indicator (bK N p)
lemma a8 (N p:ℕ):Measurable (fun r:O=>if 0<r then aj N r p else 0):= by
 have cK:(fun r:O=>if 0<r then aj N r p else 0)=
   fun r=>if r<(N:O)⁻¹ then 0
    else {s:O | 0<s/\bh N s p}.indicator
     (fun s=>(if 0<s then ((aC N s).card:O) else 0)⁻¹) r:= by
  ext r;unfold aj;by_cases hr:0<r
  ·
   rw[if_pos hr];by_cases cN:r<(N:O)⁻¹
   {simp[cN]}
   ·
    rw[if_neg cN,if_neg cN];by_cases cT:p∈aC N r
    ·
     rw[if_pos cT,Set.indicator_of_mem (s:={s:O | 0<s/\bh N s p})
      ⟨hr,(aP hr.le).mp cT⟩,if_pos hr]
    {rw[if_neg cT,Set.indicator_of_notMem (fun h=>cT ((aP hr.le).mpr h.2))]}
  {rw[if_neg hr];by_cases cN:r<(N:O)⁻¹;{simp[cN]};{rw[if_neg cN,Set.indicator_of_notMem (fun h=>hr h.1)]}}
 rw[cK]
 exact Measurable.ite (C6 xk xp) xp
  ((b4 N).inv.indicator (bK N p))
def ch (N:ℕ) (r t:O):O:=∑' p:ℕ,aj N r p*J (aa N p*t)
lemma br {N:ℕ} {r:O} (hr:0<=r) (t:O):
  ch N r t=if r<(N:O)⁻¹ then 0
   else ((aC N r).card:O)⁻¹ *∑p∈aC N r,J (aa N p*t):= by
 unfold ch;by_cases cN:r<(N:O)⁻¹
 ·
  rw[if_pos cN]
  rw[show (fun p:ℕ=>aj N r p*J (aa N p*t))=fun _=>0 from
   funext fun p=>by simp[aj,cN],tsum_zero]
 ·
  rw[if_neg cN,zW (s:=aC N r) fun p hp=>by
   simp[aj,cN,hp]]
  rw[yX];refine xv rfl fun p hp=>by{simp[aj,cN,hp]}
def ac (N:ℕ) (r t:O):O:=
 if 0<r/\0<t then aZ*t ^ 24*(J (r*t) - ch N r t) else 0
lemma ax (N:ℕ):Measurable (fun rt:O × O=>ac N rt.1 rt.2):= by
 have gM:Continuous J:=by{have:Differentiable O J:=fun v=>(bv v).differentiableAt;exact this.continuous}
 have kW:Measurable (fun rt:O × O=>if 0<rt.1 then ch N rt.1 rt.2 else 0):= by
  have cK:(fun rt:O × O=>if 0<rt.1 then ch N rt.1 rt.2 else 0)=
    fun rt=>∑' p:ℕ,(if 0<rt.1 then aj N rt.1 p else 0)*J (aa N p*rt.2):= by
   ext rt;by_cases hr:0<rt.1 <;> simp[ch,hr]
  rw[cK]
  exact xy fun p=>
   ((a8 N p).comp yt).mul
    (gM.measurable.comp (xp.mul yC))
 have cK:(fun rt:O × O=>ac N rt.1 rt.2)=
   fun rt=>if 0<rt.1/\0<rt.2 then
    aZ*rt.2 ^ 24*(J (rt.1*rt.2) - (if 0<rt.1 then ch N rt.1 rt.2 else 0)) else 0:= by
  ext rt;unfold ac;by_cases h:0<rt.1/\0<rt.2 <;> simp[h]
 rw[cK]
 refine Measurable.ite ((C6 xp yt).inter
  (C6 xp yC)) ?_ xp
 exact (xp.mul (yC.pow_const 24)).mul
  ((gM.measurable.comp (yt.mul yC)).sub kW)
lemma bk {N p:ℕ} {r:O} (hN:1<=N) (hr:(N:O)⁻¹<=r) (hp:bh N r p):
  r<=aa N p/\aa N p - r<=r*((N:O) ^ 2*r) ^ (-5:O):= by
 have cS:(0:O)<N:=by{exact_mod_cast hN};have eI:0<r:=x6 (Ba.mpr cS) hr;set x:O:=((N:O) ^ 2*r) ^ 25
 have gc:1<=x:= by
  have:(1:O)<=(N:O) ^ 2*r:= by
   calc
    (1:O)=(N:O)*(N:O)⁻¹:=(B4 cS.ne').symm
    _<=(N:O)*r:=by gcongr
    _<=(N:O) ^ 2*r:=by{have qs:(1:O)<=(N:O):=by{exact_mod_cast hN};exact xa (by nlinarith only[qs]:(N:O)<=(N:O) ^ 2) eI.le}
  exact C8 this
 have c4:0<x:=by{linarith};have nM:aa N p=(p:O) ^ ((1:O)/25)/(N:O) ^ 2:=by{simp[aa,hp.1.ne_zero]};have nA:r=x ^ ((1:O)/25)/(N:O) ^ 2:=by{have rY:x ^ ((1:O)/25)=(N:O) ^ 2*r:=by{dsimp only[x];rw[<-w6 ((N:O) ^ 2*r) 25,<-xi (by positivity)];norm_num};rw[rY];field_simp};have cZ:r<=aa N p:=by{rw[nM,nA];gcongr;exact hp.2.1.le}
 refine ⟨cZ,?_⟩
 have rW:1+x ^ (-(1:O)/5)<=(1+x ^ (-(1:O)/5)) ^ (25:ℕ):=by{have tp:0<=x ^ (-(1:O)/5):=w7 c4.le _;have h1:=one_add_mul_le_pow (by linarith:(-2:O)<=x ^ (-(1:O)/5)) 25;linarith}
 have tP:(p:O)/x<=1+x ^ (-(1:O)/5):= by
  rw[AX c4]
  have gS:x ^ (-(1:O)/5)*x=x ^ ((4:O)/5):= by
   conv_lhs=>arg 2;rw[<-xE x]
   rw[<-xd c4];norm_num
  linarith [hp.2.2,gS]
 have vP:((p:O)/x) ^ ((1:O)/25)<=1+x ^ (-(1:O)/5):=by{have h1:=tP.trans rW;have h2:=x3 (by positivity) h1 (by norm_num:(0:O)<=1/25);rwa [<-w6 _ 25,<-xi (by positivity),show ((25:ℕ):O)*(1/25)=1 by{norm_num},xE] at h2};have vb:x ^ (-(1:O)/5)=((N:O) ^ 2*r) ^ (-5:O):=by{dsimp only[x];rw[<-w6 ((N:O) ^ 2*r) 25,<-xi (by positivity)];congr 1;norm_num};have pY:aa N p/r=((p:O)/x) ^ ((1:O)/25):=by rw[nM,nA,div_div_div_cancel_right₀ (by positivity),BK (by positivity) c4.le]
 have:aa N p/r<=1+((N:O) ^ 2*r) ^ (-5:O):=by rwa [pY,<-vb]
 have:=(AX eI).mp this;linarith
lemma bn {k:ℕ} (hk:k<=10):
  IntegrableOn (fun v:O=>v ^ k*(1+v) ^ (-12:O)) (Ioi 0) volume/\
   ∫ v in Ioi (0:O),v ^ k*(1+v) ^ (-12:O)<=1:= by
 have h9:∀v∈Ici (0:O),HasDerivAt (fun u:O=>-(1+u)⁻¹) ((1+v) ^ (-2:O)) v:= by
  intro v hv;have hp:0<1+v:=by{linarith [show (0:O)<=v from hv]};have h1:HasDerivAt (fun u:O=>1+u) 1 v:=(yo v).const_add 1;have h2:=(h1.inv hp.ne').neg
  refine h2.congr_deriv ?_
  rw[show (-2:O)=-((2:ℕ):O) by norm_num,xu hp.le,w6]
  ring
 have lx:Tendsto (fun u:O=>-(1+u)⁻¹) atTop (𝓝 0):=by{have:=(tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop (1:O) Bu)).neg;simpa using this}
 have hdom:IntegrableOn (fun v:O=>(1+v) ^ (-2:O)) (Ioi 0) volume:=
  integrableOn_Ioi_deriv_of_nonneg' h9
   (fun v hv=>w7 (by linarith [show (0:O)<v from hv]) _)
   lx
 have fb:∀v∈Ioi (0:O),v ^ k*(1+v) ^ (-12:O)<=(1+v) ^ (-2:O):= by
  intro v hv;have rv:0<v:=hv;have rX:0<1+v:=by linarith
  calc
   v ^ k*(1+v) ^ (-12:O) <=(1+v) ^ k*(1+v) ^ (-12:O):=xa (yc rv.le (by linarith) k) (w7 rX.le _)
   _<=(1+v) ^ (10:ℕ)*(1+v) ^ (-12:O):=xa (pow_le_pow_right₀ (by linarith) hk) (w7 rX.le _)
   _=(1+v) ^ (-2:O):=by{rw[<-w6 (1+v) 10,<-xd rX];norm_num}
 have cW:IntegrableOn (fun v:O=>v ^ k*(1+v) ^ (-12:O)) (Ioi 0) volume:=
  hdom.mono'
   (((xN k).continuousOn.mul
    ((wX.add x4).continuousOn.rpow_const fun v hv=>
     Or.inl (by change (1:O)+v≠0;linarith [show (0:O)<v from hv]))).aestronglyMeasurable wW)
   (by
    filter_upwards [w5 wW] with v hv;have rv:0<v:=hv;rw[xs (w4 (yR rv.le k) (w7 (by linarith) _))]
    exact fb v hv)
 refine ⟨cW,?_⟩
 calc
  ∫ v in Ioi (0:O),v ^ k*(1+v) ^ (-12:O) <=∫ v in Ioi (0:O),(1+v) ^ (-2:O):=xO cW hdom wW fb
  _=0 - (-(1+(0:O))⁻¹):=integral_Ioi_of_hasDerivAt_of_tendsto' h9 hdom lx
  _=1:=by norm_num
theorem bQ {X0:O} (jb:16<=X0)
  (dU:∀x:O,X0<=x->
   x ^ ((4:O)/5)/(32*log x)<=
    (((Icc 1 ⌊x+x ^ ((4:O)/5)⌋₊).filter
     (fun p:ℕ=>p.Prime/\x<(p:O))).card:O)):
  ∃C_K:O,0<C_K/\∀(N:ℕ),max ⌈X0⌉₊ 16<=N->
   (∀r:O,(N:O)⁻¹<=r->(aC N r).Nonempty)/\
   (∀r:O,(N:O)⁻¹<=r->(((N:O) ^ 2*r) ^ 25) ^ ((4:O)/5)/(32*log (((N:O) ^ 2*r) ^ 25))<=((aC N r).card:O))/\
   (∀r:O,0<r->
    IntegrableOn (fun t:O=>t ^ (-(15:O)) * |ac N r t|) (Ioi 0) volume/\
    r ^ (15:O) * ∫ t in Ioi (0:O),t ^ (-(15:O)) * |ac N r t|<=C_K*(N:O) ^ (-5:O)):= by
 obtain ⟨C_J,ic,og⟩:=cd;have tY:=bn (k:=9) (by norm_num);have qr:=bn (k:=10) (by norm_num)
 refine ⟨aZ*C_J,mul_pos bb ic,fun N hN=>?_⟩
 have cJ:1<=N:=by{omega};have cS:(0:O)<N:=by exact_mod_cast cJ
 have ol:∀r:O,(N:O)⁻¹<=r->X0<=((N:O) ^ 2*r) ^ 25:=fun r hr=>by
  have h1:(N:O)<=(N:O) ^ 2*r:= by
   calc
    (N:O)=(N:O) ^ 2*(N:O)⁻¹:=by field_simp
    _<=(N:O) ^ 2*r:=by gcongr
  have h2:X0<=(N:O):=(AY X0).trans (by exact_mod_cast (x5 ⌈X0⌉₊ 16).trans hN);exact h2.trans (h1.trans (Bp (by linarith) (by norm_num:25≠0)))
 have eu:∀r:O,(N:O)⁻¹<=r->(((N:O) ^ 2*r) ^ 25) ^ ((4:O)/5)/(32*log (((N:O) ^ 2*r) ^ 25))<=((aC N r).card:O):=fun r hr=>dU _ (ol r hr);have dc:∀r:O,(N:O)⁻¹<=r->(aC N r).Nonempty:=fun r hr=>by{have hx:=ol r hr;have c8:0<(((N:O) ^ 2*r) ^ 25) ^ ((4:O)/5)/(32*log (((N:O) ^ 2*r) ^ 25)):=Do (xg (by linarith) _) (mul_pos (by norm_num) (yS (by linarith)));have cX:(0:O)<((aC N r).card:O):=x6 c8 (eu r hr);exact CT.mp (by exact_mod_cast cX)}
 refine ⟨dc,eu,fun r hr=>?_⟩
 have gM:Continuous J:=(show Differentiable O J from fun v=>(bv v).differentiableAt).continuous
 have j4:AEStronglyMeasurable (fun t:O=>t ^ (-(15:O)) * |ac N r t|) (volume.restrict (Ioi 0)):= by
  have hm:Measurable (fun t:O=>t ^ (-(15:O)) * |ac N r t|):=
   (xk.pow_const _).mul
    ((ax N).comp (xp.prodMk xk)).abs
  exact hm.aestronglyMeasurable
 by_cases cN:r<(N:O)⁻¹
 ·
  have hdom_int:IntegrableOn (fun t:O=>aZ*C_J*r ^ (-(9:O)) *
    ((r*t) ^ (9:ℕ)*(1+r*t) ^ (-12:O))) (Ioi 0) volume:= by
   have en:=(yU (f:=fun v:O=>v ^ (9:ℕ)*(1+v) ^ (-12:O))
    0 hr).mpr (by simpa using tY.1)
   exact en.const_mul _
  have fb:∀t∈Ioi (0:O),
    t ^ (-(15:O)) * |ac N r t|<=aZ*C_J*r ^ (-(9:O))*((r*t) ^ (9:ℕ)*(1+r*t) ^ (-12:O)):= by
   intro t ht;have cI:0<t:=ht;have kF:ac N r t=aZ*t ^ 24*J (r*t):=by{simp[ac,hr,cI,br hr.le,cN]};rw[kF,xt,xw (mul_pos bb (Ao cI 24))];have qq:=(og (r*t)).1;rw[xw (mul_pos hr cI)] at qq
   have hpow':t ^ (-(15:O))*t ^ (24:ℕ)=r ^ (-(9:O))*(r*t) ^ (9:ℕ):= by
    rw[<-w6 t 24,<-xd cI,
     show (-(15:O)+((24:ℕ):O))=((9:ℕ):O) by norm_num,
     w6,zA,show r ^ (-(9:O))=(r ^ (9:ℕ))⁻¹ by
      rw[show (-(9:O))=-((9:ℕ):O) by norm_num,xu hr.le,w6]]
    field_simp [hr.ne']
   calc
    t ^ (-(15:O))*(aZ*t ^ 24 * |J (r*t)|) <=t ^ (-(15:O))*(aZ*t ^ 24*(C_J*(1+r*t) ^ (-12:O))):=
     mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left qq (w4 bb.le (yR cI.le 24)))
      (w7 cI.le _)
    _=aZ*C_J*(t ^ (-(15:O))*t ^ 24)*(1+r*t) ^ (-12:O):=by ring
    _=aZ*C_J*r ^ (-(9:O))*((r*t) ^ (9:ℕ)*(1+r*t) ^ (-12:O)):=by rw[hpow'];ring
  have cW:=hdom_int.mono' j4 (by
   filter_upwards [w5 wW] with t ht;rw[xs (w4 (w7 ht.le _) (w3 _))]
   exact fb t ht)
  refine ⟨cW,?_⟩
  calc
   r ^ (15:O) * ∫ t in Ioi (0:O),t ^ (-(15:O)) * |ac N r t| <=r ^ (15:O) * ∫ t in Ioi (0:O),aZ*C_J*r ^ (-(9:O)) *
     ((r*t) ^ (9:ℕ)*(1+r*t) ^ (-12:O)):=
    mul_le_mul_of_nonneg_left (xO cW hdom_int wW fb) (w7 hr.le _)
   _=aZ*C_J*(r ^ (15:O)*r ^ (-(9:O))*r⁻¹) *
     ∫ v in Ioi (0:O),v ^ (9:ℕ)*(1+v) ^ (-12:O):= by
    rw[integral_const_mul]
    have en:=yH
     (fun v:O=>v ^ (9:ℕ)*(1+v) ^ (-12:O)) 0 hr
    simp only[yz,zX] at en;rw[en];ring
   _=aZ*C_J*r ^ (5:O) * ∫ v in Ioi (0:O),v ^ (9:ℕ)*(1+v) ^ (-12:O):=by{rw[<-Ap r,<-xd hr,<-xd hr];norm_num}
   _<=aZ*C_J*r ^ (5:O)*1:=mul_le_mul_of_nonneg_left tY.2 (w4 (mul_pos bb ic).le (w7 hr.le _))
   _<=aZ*C_J*(N:O) ^ (-5:O):= by
    rw[yK]
    refine mul_le_mul_of_nonneg_left ?_ (mul_pos bb ic).le
    calc
     r ^ (5:O)<=((N:O)⁻¹) ^ (5:O):=x3 hr.le cN.le (by norm_num)
     _=(N:O) ^ (-5:O):=by rw[BJ cS.le,xu cS.le]
 ·
  push Not at cN;have cP:=dc r cN;have cX:(0:O)<((aC N r).card:O):=by exact_mod_cast CT.mpr cP
  have fb:∀t∈Ioi (0:O),
    t ^ (-(15:O)) * |ac N r t|<=aZ*C_J*((N:O) ^ 2*r) ^ (-5:O)*r ^ (-(9:O)) *((r*t) ^ (10:ℕ)*(1+r*t) ^ (-12:O)):= by
   intro t ht;have cI:0<t:=ht
   have kF:ac N r t=aZ*t ^ 24 *
     (((aC N r).card:O)⁻¹ *∑p∈aC N r,(J (r*t) - J (aa N p*t))):= by
    simp only[ac,hr,cI,Cd,AO,br hr.le,not_lt.mpr cN,zp];congr 1;rw[yh,AB,zG,BW];field_simp [cX.ne']
   have p9:∀p∈aC N r,
     |J (r*t) - J (aa N p*t)|<=C_J*r*t*((N:O) ^ 2*r) ^ (-5:O)*(1+r*t) ^ (-12:O):= by
    intro p hp;have ⟨cZ,hgap⟩:=bk cJ cN ((aP hr.le).mp hp)
    have hderiv_le:∀ξ∈Set.Icc (r*t) (aa N p*t),
      ‖deriv J ξ‖<=C_J*(1+r*t) ^ (-12:O):=fun ξ hξ=>by
     rw[w9]
     refine (og ξ).2.trans ?_
     rw[xm (by linarith [mul_pos hr cI,hξ.1])]
     exact mul_le_mul_of_nonneg_left
      (xn (by positivity) (by linarith [hξ.1]) (by norm_num)) ic.le
    have qp:=Convex.norm_image_sub_le_of_norm_deriv_le
     (fun ξ _=>(bv ξ).differentiableAt) hderiv_le
     (convex_Icc _ _) (Set.left_mem_Icc.mpr (xa cZ cI.le))
     (Set.right_mem_Icc.mpr (xa cZ cI.le))
    rw[w9,CU,w9,xm (by nlinarith:0<=aa N p*t - r*t)] at qp
    calc
     |J (r*t) - J (aa N p*t)| <=C_J*(1+r*t) ^ (-12:O)*((aa N p - r)*t):= by
      have:aa N p*t - r*t=(aa N p - r)*t:=by ring
      rwa [this] at qp
     _<=C_J*(1+r*t) ^ (-12:O)*(r*((N:O) ^ 2*r) ^ (-5:O)*t):=by gcongr
     _=C_J*r*t*((N:O) ^ 2*r) ^ (-5:O)*(1+r*t) ^ (-12:O):=by ring
   have oz:|((aC N r).card:O)⁻¹ *∑p∈aC N r,(J (r*t) - J (aa N p*t))|<=
     C_J*r*t*((N:O) ^ 2*r) ^ (-5:O)*(1+r*t) ^ (-12:O):= by
    rw[xt,xw (Ba.mpr cX)]
    calc
     ((aC N r).card:O)⁻¹ * |∑p∈aC N r,(J (r*t) - J (aa N p*t))| <=((aC N r).card:O)⁻¹ *∑p∈aC N r,|J (r*t) - J (aa N p*t)|:=by{gcongr;exact ym _ _}
     _<=((aC N r).card:O)⁻¹ *∑_∈aC N r,
       (C_J*r*t*((N:O) ^ 2*r) ^ (-5:O)*(1+r*t) ^ (-12:O)):= by
      gcongr;exact p9 _ ‹_›
     _=_:=by rw[AB,zG];field_simp [cX.ne']
   have hpow':t ^ (-(15:O))*t ^ (24:ℕ)*(r*t)=r ^ (-(9:O))*(r*t) ^ (10:ℕ):= by
    rw[<-w6 t 24,<-xd cI,
     show (-(15:O)+((24:ℕ):O))=((9:ℕ):O) by norm_num,
     w6,show t ^ (9:ℕ)*(r*t)=r*t ^ (10:ℕ) by ring,
     zA,show r ^ (-(9:O))=(r ^ (9:ℕ))⁻¹ by
      rw[show (-(9:O))=-((9:ℕ):O) by norm_num,xu hr.le,w6]]
    field_simp [hr.ne']
   rw[kF,xt,xw (mul_pos bb (Ao cI 24))]
   calc
    t ^ (-(15:O))*(aZ*t ^ 24 * |((aC N r).card:O)⁻¹ *∑p∈aC N r,(J (r*t) - J (aa N p*t))|) <=t ^ (-(15:O))*(aZ*t ^ 24*(C_J*r*t*((N:O) ^ 2*r) ^ (-5:O)*(1+r*t) ^ (-12:O))):=
     mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left oz (w4 bb.le (yR cI.le 24)))
      (w7 cI.le _)
    _=aZ*C_J*((N:O) ^ 2*r) ^ (-5:O)*(t ^ (-(15:O))*t ^ 24*(r*t))*(1+r*t) ^ (-12:O):=by ring
    _=aZ*C_J*((N:O) ^ 2*r) ^ (-5:O)*r ^ (-(9:O)) *((r*t) ^ (10:ℕ)*(1+r*t) ^ (-12:O)):=by rw[hpow'];ring
  have hdom_int':IntegrableOn (fun t:O=>aZ*C_J*((N:O) ^ 2*r) ^ (-5:O) *
    r ^ (-(9:O))*((r*t) ^ (10:ℕ)*(1+r*t) ^ (-12:O))) (Ioi 0) volume:= by
   have en:=(yU (f:=fun v:O=>v ^ (10:ℕ)*(1+v) ^ (-12:O))
    0 hr).mpr (by simpa using qr.1)
   exact en.const_mul _
  have cW:=hdom_int'.mono' j4 (by
   filter_upwards [w5 wW] with t ht;rw[xs (w4 (w7 ht.le _) (w3 _))]
   exact fb t ht)
  refine ⟨cW,?_⟩
  calc
   r ^ (15:O) * ∫ t in Ioi (0:O),t ^ (-(15:O)) * |ac N r t| <=r ^ (15:O) * ∫ t in Ioi (0:O),aZ*C_J*((N:O) ^ 2*r) ^ (-5:O) *
     r ^ (-(9:O))*((r*t) ^ (10:ℕ)*(1+r*t) ^ (-12:O)):=
    mul_le_mul_of_nonneg_left (xO cW hdom_int' wW fb) (w7 hr.le _)
   _=r ^ (15:O)*(aZ*C_J*((N:O) ^ 2*r) ^ (-5:O)*r ^ (-(9:O)) *
     (r⁻¹ * ∫ v in Ioi (0:O),v ^ (10:ℕ)*(1+v) ^ (-12:O))):= by
    rw[integral_const_mul];congr 2;simpa[zX,yz] using yH (fun v:O=>v ^ (10:ℕ)*(1+v) ^ (-12:O)) 0 hr
   _=aZ*C_J*(N:O) ^ (-(10:O)) * ∫ v in Ioi (0:O),v ^ (10:ℕ)*(1+v) ^ (-12:O):= by
    rw[yp (by positivity) hr.le,<-w6 (N:O) 2,<-xi (by positivity),show ((2:ℕ):O) * -5=-10 by norm_num]
    have mw:r ^ (15:O)*(r ^ (-5:O)*r ^ (-(9:O))*r⁻¹)=1:=by{rw[<-Ap r,<-xd hr,<-xd hr,<-xd hr];norm_num}
    calc
     _=aZ*C_J*(N:O) ^ (-(10:O))*(r ^ (15:O)*(r ^ (-5:O)*r ^ (-(9:O))*r⁻¹)) *∫ v in Ioi (0:O),v ^ (10:ℕ)*(1+v) ^ (-12:O):=by ring
     _=_:=by rw[mw,yK]
   _<=aZ*C_J*(N:O) ^ (-(10:O))*1:=mul_le_mul_of_nonneg_left qr.2 (w4 (mul_pos bb ic).le (w7 cS.le _))
   _<=aZ*C_J*(N:O) ^ (-5:O):= by
    rw[yK]
    exact mul_le_mul_of_nonneg_left
     (w2 (by exact_mod_cast cJ:(1:O)<=(N:O)) (by norm_num))
     (mul_pos bb ic).le
lemma aV {t:O} (ht:0<t):
  ∃C_t:O,0<C_t/\∀r:O,0<r->exp (-pi*t*r ^ 2)<=C_t*r ^ (-(15:O)):= by
 set C_t:O:=max 1 (((8:ℕ).factorial:O)/(pi*t) ^ 8)
 refine ⟨C_t,x6 z9 (x5 _ _),fun r hr=>?_⟩
 have h1:exp (-pi*t*r ^ 2)<=1:=Cy.mpr (by nlinarith only[wZ,xV r,mul_pos wZ ht]);by_cases hr1:r<=1
 ·
  calc exp (-pi*t*r ^ 2)<=1:=h1
   _<=1*r ^ (-(15:O)):=by{rw[ya,xu hr.le];exact one_le_inv₀ (xg hr _) |>.mpr (zL hr.le hr1 (by norm_num))}
   _<=C_t*r ^ (-(15:O)):=by gcongr;exact x5 _ _
 ·
  push Not at hr1
  have jV:(pi*t*r ^ 2) ^ 8/((8:ℕ).factorial:O)<=exp (pi*t*r ^ 2):= by
   rw[Real.exp_eq_exp_ℝ];have hs:=NormedSpace.expSeries_div_hasSum_exp (pi*t*r ^ 2)
   exact (hs.summable.le_tsum 8 (fun _ _=>by positivity)).trans_eq hs.tsum_eq
  have wp:r ^ (15:O)<=r ^ (16:ℕ):=by{rw[<-w6 r 16];exact w2 hr1.le (by norm_num)}
  calc
   exp (-pi*t*r ^ 2)=(exp (pi*t*r ^ 2))⁻¹:=by{rw[show -pi*t*r ^ 2=-(pi*t*r ^ 2) by{ring},D5]}
   _<=((pi*t*r ^ 2) ^ 8/((8:ℕ).factorial:O))⁻¹:=yv (by positivity) jV
   _=(((8:ℕ).factorial:O)/(pi*t) ^ 8)*(r ^ (16:ℕ))⁻¹:=by{rw[zA,show (r ^ 2) ^ 8=r ^ 16 by{ring}];field_simp [wZ.ne',ht.ne',hr.ne']}
   _<=C_t*(r ^ (15:O))⁻¹:=by{gcongr;exact xK _ _}
   _=C_t*r ^ (-(15:O)):=by rw[xu hr.le]
def bw (N:ℕ) (g:O->O) (t:O):O:=∫ r in Ioi (0:O),g r*ac N r t
def bl (N:ℕ) (z:ℕ->O) (t:O):O:=∑' n:ℕ,z n*ac N (aa N n) t
def ai (N:ℕ) (z:ℕ->O):ℕ->(O->O)
 | 0=>bl N z
 | k+1=>bw N (ai N z k)
def af (N:ℕ) (z:ℕ->O) (t:O):O:=∑' k:ℕ,(-1:O) ^ (k+1)*ai N z k t
def aQ (N:ℕ) (z:ℕ->O) (p:ℕ):O:=
 if p.Prime/\N ^ 25<p then
  -(∑' n:ℕ,z n*aj N (aa N n) p) - ∫ r in Ioi (0:O),af N z r*aj N r p
 else 0
lemma be (N:ℕ) (r:O):Measurable (fun t:O=>ac N r t):=(ax N).comp (xp.prodMk xk)
lemma aK (N:ℕ) (t:O):Measurable (fun r:O=>ac N r t):=(ax N).comp (xk.prodMk xp)
lemma aY (N:ℕ) (r:O):
  Measurable (fun t:O=>ofReal (t ^ (-(15:O)) * |ac N r t|)):=
 ((xk.pow_const _).mul (be N r).abs).ennreal_ofReal
lemma an (N:ℕ) (c r:O):
  Measurable (fun t:O=>ofReal (t ^ (-(15:O)) * |c*ac N r t|)):=
 ((xk.pow_const _).mul ((xp.mul (be N r)).abs)).ennreal_ofReal
lemma cf {N:ℕ} {C_K:O} (cJ:1<=N)
  (fd:∀r:O,0<r->
   IntegrableOn (fun t:O=>t ^ (-(15:O)) * |ac N r t|) (Ioi 0) volume/\
   r ^ (15:O) * ∫ t in Ioi (0:O),t ^ (-(15:O)) * |ac N r t|<=C_K*(N:O) ^ (-5:O))
  (fU:C_K*(N:O) ^ (-5:O)<=1/64)
  (dy:∀(p:ℕ),p.Prime->N ^ 25<p->∀(r:O),0<r->aj N r p<=(1/4:O)*(N:O) ^ (-(30:ℕ):ℤ)*r ^ (-(15:O)))
  {z z':ℕ->O} (hz:aD z) (hz':aD z') (n:ℕ):
  aQ N z n - aQ N z' n=aQ N (fun k=>z k - z' k) n:= by
 have nG:∀r:O,0<r->
   (∫ t in Ioi (0:O),t ^ (-(15:O)) * |ac N r t|)<=(1/64:O)*r ^ (-(15:O)):= by
  intro r hr
  calc
   ∫ t in Ioi (0:O),t ^ (-(15:O)) * |ac N r t| =r ^ (-(15:O))*(r ^ (15:O) * ∫ t in Ioi (0:O),t ^ (-(15:O)) * |ac N r t|):=by{rw[<-xW,<-xd hr];norm_num}
   _<=r ^ (-(15:O))*(1/64):=mul_le_mul_of_nonneg_left ((fd r hr).2.trans fU) (w7 hr.le _)
   _=(1/64:O)*r ^ (-(15:O)):=by ring
 have qS:∀r:O,Measurable (fun t:O=>ac N r t):=fun r=>(ax N).comp (xp.prodMk xk);have j3:∀(c r:O),Measurable (fun t:O=>ofReal (t ^ (-(15:O)) * |c*ac N r t|)):=fun c r=>((xk.pow_const _).mul ((xp.mul (qS r)).abs)).ennreal_ofReal;have lw:∀r:O,Measurable (fun t:O=>ofReal (t ^ (-(15:O)) * |ac N r t|)):=fun r=>((xk.pow_const _).mul (qS r).abs).ennreal_ofReal
 have hdata:∀w:ℕ->O,aD w->
   (∫⁻ t in Ioi (0:O),∑' m:ℕ,ofReal (t ^ (-(15:O)) * |w m*ac N (aa N m) t|))<=ofReal ((1/64:O)*(N:O) ^ (30:ℕ)*ab w)/\
   (∀k:ℕ,Measurable (ai N w k)/\
    IntegrableOn (fun r:O=>r ^ (-(15:O)) * |ai N w k r|) (Ioi 0) volume/\
    (∫ r in Ioi (0:O),r ^ (-(15:O)) * |ai N w k r|)<=((1/64:O) ^ (k+1))*(N:O) ^ (30:ℕ)*ab w/\
    (∀ᵐ t ∂(volume.restrict (Ioi (0:O))),IntegrableOn (fun r:O=>ai N w k r*ac N r t) (Ioi 0) volume))/\
   (∫⁻ t in Ioi (0:O),∑' k:ℕ,ofReal (t ^ (-(15:O)) * |ai N w k t|))<=ofReal ((1/63:O)*(N:O) ^ (30:ℕ)*ab w)/\
   IntegrableOn (fun r:O=>r ^ (-(15:O)) * |af N w r|) (Ioi 0) volume/\
   Measurable (af N w):= by
  intro w hw
  have fj:(∫⁻ t in Ioi (0:O),∑' m:ℕ,ofReal (t ^ (-(15:O)) * |w m*ac N (aa N m) t|))<=
    ofReal ((1/64:O)*(N:O) ^ (30:ℕ)*ab w):= by
   rw[zj fun m=>(j3 (w m) (aa N m)).aemeasurable]
   calc
    ∑' m:ℕ,∫⁻ t in Ioi (0:O),ofReal (t ^ (-(15:O)) * |w m*ac N (aa N m) t|) <=∑' m:ℕ,ofReal ((1/64:O)*(N:O) ^ (30:ℕ)*(|w m| * ag m)):= by
     refine zf fun m=>?_
     by_cases fu:m=0;{subst fu;simp[hw.1]}
     ·
      have fY:1<=m:=xb fu;have n6:=ar cJ fY
      have c5:(fun t:O=>ofReal (t ^ (-(15:O)) * |w m*ac N (aa N m) t|))=
        fun t=>ofReal |w m| * ofReal (t ^ (-(15:O)) * |ac N (aa N m) t|):= by
       ext t;rw[xt,<-ofReal_mul (w3 _)];congr 1;ring
      rw[c5,yy _ (lw _),
       <-xh (fd _ n6).1
        (by
         filter_upwards [w5 wW] with t ht
         exact w4 (w7 ht.le _) (w3 _)),
       <-ofReal_mul (w3 _)]
      refine yf ?_
      have h:=mul_le_mul_of_nonneg_left (nG _ n6) (w3 (w m));rw[am cJ fY] at h;linarith
    _=ofReal ((1/64:O)*(N:O) ^ (30:ℕ)*ab w):= by
     rw[<-xq
      (fun m=>w4 (by positivity) (w4 (w3 _) (ad _)))
      (hw.2.mul_left _),tsum_mul_left];rfl
  have gx:∀g:O->O,Measurable g->
    IntegrableOn (fun r:O=>r ^ (-(15:O)) * |g r|) (Ioi 0) volume->
    Measurable (bw N g)/\
    IntegrableOn (fun t:O=>t ^ (-(15:O)) * |bw N g t|) (Ioi 0) volume/\
    (∫ t in Ioi (0:O),t ^ (-(15:O)) * |bw N g t|)<=(1/64:O) * ∫ r in Ioi (0:O),r ^ (-(15:O)) * |g r|/\
    (∀ᵐ t ∂(volume.restrict (Ioi (0:O))),IntegrableOn (fun r:O=>g r*ac N r t) (Ioi 0) volume):= by
   intro g jc sz;have el:Measurable (bw N g):=((jc.comp yt).mul (ax N)).stronglyMeasurable.integral_prod_left.measurable
   have e7:Measurable (fun tr:O × O=>
     ofReal (tr.1 ^ (-(15:O)) * |g tr.2*ac N tr.2 tr.1|)):=
    (((yt.pow_const _).mul
     ((jc.comp yC).mul ((ax N).comp (yC.prodMk yt))).abs).ennreal_ofReal)
   have qm:(∫⁻ t in Ioi (0:O),∫⁻ r in Ioi (0:O),
     ofReal (t ^ (-(15:O)) * |g r*ac N r t|))<=
     ofReal ((1/64:O) * ∫ r in Ioi (0:O),r ^ (-(15:O)) * |g r|):= by
    rw[DN e7.aemeasurable]
    calc
     ∫⁻ r in Ioi (0:O),∫⁻ t in Ioi (0:O),ofReal (t ^ (-(15:O)) * |g r*ac N r t|) <=∫⁻ r in Ioi (0:O),ofReal ((1/64:O)*(r ^ (-(15:O)) * |g r|)):= by
      refine ys ?_
      filter_upwards [w5 wW] with r hr
      have c5:(fun t:O=>ofReal (t ^ (-(15:O)) * |g r*ac N r t|))=
        fun t=>ofReal |g r| * ofReal (t ^ (-(15:O)) * |ac N r t|):= by
       ext t;rw[xt,<-ofReal_mul (w3 _)];congr 1;ring
      rw[c5,yy _ (lw r),
       <-xh (fd r hr).1
        (by
         filter_upwards [w5 wW] with t ht
         exact w4 (w7 ht.le _) (w3 _)),
       <-ofReal_mul (w3 _)]
      refine yf ?_
      have:=mul_le_mul_of_nonneg_left (nG r hr) (w3 (g r));linarith
     _=ofReal ((1/64:O) * ∫ r in Ioi (0:O),r ^ (-(15:O)) * |g r|):= by
      rw[<-xh (sz.const_mul _)
       (by
        filter_upwards [w5 wW] with r hr
        exact w4 (by norm_num) (w4 (w7 hr.le _) (w3 _))),
       integral_const_mul]
   have eo:∫⁻ t in Ioi (0:O),ofReal (t ^ (-(15:O)) * |bw N g t|)<=
     ofReal ((1/64:O) * ∫ r in Ioi (0:O),r ^ (-(15:O)) * |g r|):= by
    refine (ys ?_).trans qm
    filter_upwards [w5 wW] with t ht;rw[ofReal_mul (w7 ht.le _)]
    calc
     ofReal (t ^ (-(15:O)))*ofReal |bw N g t| <=ofReal (t ^ (-(15:O))) * ∫⁻ r in Ioi (0:O),ofReal |g r*ac N r t|:=
      mul_le_mul_of_nonneg_left (by simpa[bw,AN] using CN (μ:=volume.restrict (Ioi 0)) (fun r=>g r*ac N r t))
       (by simp)
     _=∫⁻ r in Ioi (0:O),ofReal (t ^ (-(15:O)) * |g r*ac N r t|):= by
      have kk:=yy (μ:=volume.restrict (Ioi 0))
       (ofReal (t ^ (-(15:O)))) ((jc.mul (aK N t)).abs.ennreal_ofReal)
      exact kk.symm.trans (AQ fun r=>(ofReal_mul (w7 ht.le _)).symm)
   have e0:IntegrableOn (fun t:O=>t ^ (-(15:O)) * |bw N g t|) (Ioi 0) volume:= by
    refine ⟨((xk.pow_const _).mul el.abs).aestronglyMeasurable,?_⟩
    rw[yd (by
     filter_upwards [w5 wW] with t ht
     exact w4 (w7 ht.le _) (w3 _))]
    exact xr eo xo
   have g6:∫ t in Ioi (0:O),t ^ (-(15:O)) * |bw N g t|<=
     (1/64:O) * ∫ r in Ioi (0:O),r ^ (-(15:O)) * |g r|:= by
    rw[<-yW (w4 (by norm_num) (zU (by
     filter_upwards [w5 wW] with r hr
     exact w4 (w7 hr.le _) (w3 _))))]
    rw[xh e0 (by
     filter_upwards [w5 wW] with t ht
     exact w4 (w7 ht.le _) (w3 _))]
    exact eo
   have nC:∀ᵐ t ∂(volume.restrict (Ioi (0:O))),
     IntegrableOn (fun r:O=>g r*ac N r t) (Ioi 0) volume:= by
    have hf:=zb (e7.lintegral_prod_right') (xr qm xo).ne;filter_upwards [w5 wW,hf] with t ht c3
    refine ⟨(jc.mul (aK N t)).aestronglyMeasurable,?_⟩
    have cO:0<t ^ (-(15:O)):=xg ht _
    have c5:ofReal (t ^ (-(15:O))) * ∫⁻ r in Ioi (0:O),ofReal |g r*ac N r t|=
      ∫⁻ r in Ioi (0:O),ofReal (t ^ (-(15:O)) * |g r*ac N r t|):= by
     have kk:=yy (μ:=volume.restrict (Ioi 0))
      (ofReal (t ^ (-(15:O)))) ((jc.mul (aK N t)).abs.ennreal_ofReal)
     exact kk.symm.trans (AQ fun r=>(ofReal_mul cO.le).symm)
    change ∫⁻ r in Ioi (0:O),‖g r*ac N r t‖ₑ < ⊤;simp_rw[AN];by_contra f0;rw[not_lt,top_le_iff] at f0;rw[f0,y7 (z0.mpr cO).ne'] at c5;exact c3.ne c5.symm
   exact ⟨el,e0,g6,nC⟩
  have jk:Measurable (ai N w 0):=xy fun m=>xp.mul (qS (aa N m))
  have f4:∫⁻ t in Ioi (0:O),ofReal (t ^ (-(15:O)) * |ai N w 0 t|)<=
    ofReal ((1/64:O)*(N:O) ^ (30:ℕ)*ab w):= by
   have hf:=zb (xy fun m=>j3 (w m) (aa N m))
    (xr fj xo).ne
   refine (ys ?_).trans fj
   filter_upwards [w5 wW,hf] with t ht c3;have cO:0<t ^ (-(15:O)):=xg ht _
   have pD:(∑' m:ℕ,ofReal |w m*ac N (aa N m) t|)≠⊤:= by
    have cK:ofReal (t ^ (-(15:O))) *∑' m,ofReal |w m*ac N (aa N m) t|=
      ∑' m,ofReal (t ^ (-(15:O)) * |w m*ac N (aa N m) t|):= by
     rw[<-xS];exact xD fun m=>(ofReal_mul cO.le).symm
    intro dJ;rw[dJ,y7 (z0.mpr cO).ne'] at cK;exact c3.ne cK.symm
   have hs:Summable (fun m=>|w m*ac N (aa N m) t|):=(xQ pD).congr fun m=>yL (w3 _);have fa:Summable (fun m=>‖w m*ac N (aa N m) t‖):=hs.congr fun m=>(w9 _).symm;have gY:|ai N w 0 t|<=∑' m,|w m*ac N (aa N m) t|:=by{change |∑' m,w m*ac N (aa N m) t|<=_;have h:=xZ fa;simpa only[w9] using h};rw[ofReal_mul cO.le]
   calc
    ofReal (t ^ (-(15:O)))*ofReal |ai N w 0 t| <=ofReal (t ^ (-(15:O))) *∑' m,ofReal |w m*ac N (aa N m) t|:=
     mul_le_mul_of_nonneg_left ((yf gY).trans_eq
      (xq (fun _=>w3 _) hs)) (by simp)
    _=∑' m,ofReal (t ^ (-(15:O)) * |w m*ac N (aa N m) t|):=by{rw[<-xS];exact xD fun m=>(ofReal_mul cO.le).symm}
  have jS:IntegrableOn (fun t:O=>t ^ (-(15:O)) * |ai N w 0 t|) (Ioi 0) volume:= by
   refine ⟨((xk.pow_const _).mul jk.abs).aestronglyMeasurable,?_⟩
   rw[yd (by
    filter_upwards [w5 wW] with t ht
    exact w4 (w7 ht.le _) (w3 _))]
   exact xr f4 xo
  have mR:∫ t in Ioi (0:O),t ^ (-(15:O)) * |ai N w 0 t|<=
    (1/64:O)*(N:O) ^ (30:ℕ)*ab w:= by
   rw[<-yW (w4 (by positivity) (aw w)),
    xh jS (by
     filter_upwards [w5 wW] with t ht
     exact w4 (w7 ht.le _) (w3 _))]
   exact f4
  have db:∀k:ℕ,
    Measurable (ai N w k)/\
    IntegrableOn (fun r:O=>r ^ (-(15:O)) * |ai N w k r|) (Ioi 0) volume/\
    (∫ r in Ioi (0:O),r ^ (-(15:O)) * |ai N w k r|)<=((1/64:O) ^ (k+1))*(N:O) ^ (30:ℕ)*ab w:= by
   intro k;induction k with
   | zero=>exact ⟨jk,jS,by simpa using mR⟩
   | succ j ih=>
    obtain ⟨hm,hi,jH,_⟩:=gx (ai N w j) ih.1 ih.2.1
    refine ⟨hm,hi,jH.trans ?_⟩
    calc
     (1/64:O) * ∫ r in Ioi (0:O),r ^ (-(15:O)) * |ai N w j r| <=(1/64:O)*(((1/64:O) ^ (j+1))*(N:O) ^ (30:ℕ)*ab w):=mul_le_mul_of_nonneg_left ih.2.2 (by norm_num)
     _=((1/64:O) ^ (j+1+1))*(N:O) ^ (30:ℕ)*ab w:=by rw[pow_succ'];ring
  have k3:∀k:ℕ,Measurable (ai N w k)/\
    IntegrableOn (fun r:O=>r ^ (-(15:O)) * |ai N w k r|) (Ioi 0) volume/\
    (∫ r in Ioi (0:O),r ^ (-(15:O)) * |ai N w k r|)<=((1/64:O) ^ (k+1))*(N:O) ^ (30:ℕ)*ab w/\
    (∀ᵐ t ∂(volume.restrict (Ioi (0:O))),IntegrableOn (fun r:O=>ai N w k r*ac N r t) (Ioi 0) volume):=fun k=>
   ⟨(db k).1,(db k).2.1,(db k).2.2,(gx (ai N w k) (db k).1 (db k).2.1).2.2.2⟩
  have dw:HasSum (fun k:ℕ=>((1/64:O) ^ (k+1))*(N:O) ^ (30:ℕ)*ab w)
    ((1/63:O)*(N:O) ^ (30:ℕ)*ab w):= by
   have hg:=(zl (by norm_num) (by norm_num:(1/64:O)<1)).mul_left (1/64:O);have oM:(1/64:O)*(1 - 1/64)⁻¹=1/63:=by{norm_num};rw[oM] at hg;have hg':HasSum (fun k:ℕ=>(1/64:O) ^ (k+1)) (1/63:O):=hg.congr_fun fun k=>pow_succ' (1/64:O) k;exact (hg'.mul_right ((N:O) ^ (30:ℕ))).mul_right (ab w)
  have gp:∫⁻ t in Ioi (0:O),∑' k:ℕ,ofReal (t ^ (-(15:O)) * |ai N w k t|)<=
    ofReal ((1/63:O)*(N:O) ^ (30:ℕ)*ab w):= by
   have gN:∀k:ℕ,Measurable (fun t:O=>ofReal (t ^ (-(15:O)) * |ai N w k t|)):=fun k=>((xk.pow_const _).mul (db k).1.abs).ennreal_ofReal;rw[zj fun k=>(gN k).aemeasurable]
   calc
    ∑' k:ℕ,∫⁻ t in Ioi (0:O),ofReal (t ^ (-(15:O)) * |ai N w k t|) <=∑' k:ℕ,ofReal (((1/64:O) ^ (k+1))*(N:O) ^ (30:ℕ)*ab w):=
     zf fun k=>by
      rw[<-xh (db k).2.1 (by
       filter_upwards [w5 wW] with t ht
       exact w4 (w7 ht.le _) (w3 _))]
      exact yf (db k).2.2
    _=ofReal ((1/63:O)*(N:O) ^ (30:ℕ)*ab w):=by rw[<-xq (fun k=>w4 (by positivity) (aw w)) dw.summable,dw.tsum_eq]
  have mH:Measurable (af N w):=xy fun k=>xp.mul (db k).1
  have rk:IntegrableOn (fun t:O=>t ^ (-(15:O)) * |af N w t|) (Ioi 0) volume:= by
   refine ⟨((xk.pow_const _).mul mH.abs).aestronglyMeasurable,?_⟩
   rw[yd (by
    filter_upwards [w5 wW] with t ht
    exact w4 (w7 ht.le _) (w3 _))]
   have hf:=zb (xy fun k=>((xk.pow_const _).mul (db k).1.abs).ennreal_ofReal)
    (xr gp xo).ne
   refine xr (ys ?_) (xr gp xo)
   filter_upwards [w5 wW,hf] with t ht c3;have cO:0<t ^ (-(15:O)):=xg ht _
   have eB:(∑' k:ℕ,ofReal |ai N w k t|)≠⊤:= by
    have cK:ofReal (t ^ (-(15:O))) *∑' k,ofReal |ai N w k t|=
      ∑' k,ofReal (t ^ (-(15:O)) * |ai N w k t|):= by
     rw[<-xS];exact xD fun k=>(ofReal_mul cO.le).symm
    intro dJ;rw[dJ,y7 (z0.mpr cO).ne'] at cK;exact c3.ne cK.symm
   have hs:Summable (fun k=>|ai N w k t|):=(xQ eB).congr fun k=>yL (w3 _)
   have hs':Summable (fun k=>‖(-1:O) ^ (k+1)*ai N w k t‖):=hs.congr fun k=>by simp[w9]
   have cZ:=xZ hs';simp only[w9,xt,CP,Aa,CQ,Cu,ya] at cZ;rw[ofReal_mul cO.le]
   calc
    ofReal (t ^ (-(15:O)))*ofReal |af N w t| <=ofReal (t ^ (-(15:O))) *∑' k,ofReal |ai N w k t|:=
     mul_le_mul_of_nonneg_left ((yf cZ).trans_eq
      (xq (fun _=>w3 _) hs)) (by simp)
    _=∑' k,ofReal (t ^ (-(15:O)) * |ai N w k t|):=by{rw[<-xS];exact xD fun k=>(ofReal_mul cO.le).symm}
  exact ⟨fj,k3,gp,rk,mH⟩
 by_cases hn:n.Prime/\N ^ 25<n
 ·
  simp only[aQ,hn,Cd,AO];obtain ⟨nr,jx,mD,kV,kl⟩:=hdata z hz;obtain ⟨hs_z',hi_z',hm_z',hmi_z',hmm_z'⟩:=hdata z' hz';have lR:Summable (fun m:ℕ=>z m*aj N (aa N m) n):=(hz.2.mul_left ((1/4:O)*(N:O) ^ (-(30:ℕ):ℤ)*(N:O) ^ (30:ℕ))).of_norm_bounded fun m=>by{by_cases fu:m=0;{subst fu;simp[hz.1]};{have fY:1<=m:=xb fu;rw[w9,xt,xm (ao _ _ _)];have:=mul_le_mul_of_nonneg_left (dy n hn.1 hn.2 (aa N m) (ar cJ fY)) (w3 (z m));rw[am cJ fY] at this;linarith}};have hsum_z'_n:Summable (fun m:ℕ=>z' m*aj N (aa N m) n):=(hz'.2.mul_left ((1/4:O)*(N:O) ^ (-(30:ℕ):ℤ)*(N:O) ^ (30:ℕ))).of_norm_bounded fun m=>by{by_cases fu:m=0;{subst fu;simp[hz'.1]};{have fY:1<=m:=xb fu;rw[w9,xt,xm (ao _ _ _)];have:=mul_le_mul_of_nonneg_left (dy n hn.1 hn.2 (aa N m) (ar cJ fY)) (w3 (z' m));rw[am cJ fY] at this;linarith}}
  have gy:∀w:ℕ->O,Measurable (af N w)->
    IntegrableOn (fun r:O=>r ^ (-(15:O)) * |af N w r|) (Ioi 0) volume->
    IntegrableOn (fun r:O=>af N w r*aj N r n) (Ioi 0) volume:=fun w hm hi=>
   (hi.const_mul ((1/4:O)*(N:O) ^ (-(30:ℕ):ℤ))).mono'
    (hm.aestronglyMeasurable.mul (by
     have cK:(fun r=>if 0<r then aj N r n else 0)=ᵐ[volume.restrict (Ioi 0)] fun r=>aj N r n:=by{filter_upwards [w5 wW] with r hr;exact if_pos hr}
     exact (a8 N n).aestronglyMeasurable.congr cK))
    (by
     filter_upwards [w5 wW] with r hr;rw[w9,xt,xm (ao _ _ _)]
     have:=mul_le_mul_of_nonneg_left (dy n hn.1 hn.2 r hr) (w3 (af N w r));linarith)
  have k9:∀k:ℕ,∀ᵐ t ∂(volume.restrict (Ioi (0:O))),
    ai N (fun m=>z m - z' m) k t=ai N z k t - ai N z' k t:= by
   intro k;induction k with
   | zero=>
    have rG:=zb (xy fun m=>an N (z m) (aa N m))
     (xr nr xo).ne
    have qA:=zb (xy fun m=>an N (z' m) (aa N m))
     (xr hs_z' xo).ne
    filter_upwards [w5 wW,rG,qA] with t ht h1 h2;have cO:0<t ^ (-(15:O)):=xg ht _
    have i5:∀w:ℕ->O,
      (∑' m:ℕ,ofReal (t ^ (-(15:O)) * |w m*ac N (aa N m) t|)) < ⊤->
      Summable (fun m=>w m*ac N (aa N m) t):=fun w c3=>by
     have kK:(∑' m:ℕ,ofReal |w m*ac N (aa N m) t|)≠⊤:= by
      have cK:ofReal (t ^ (-(15:O))) *∑' m,ofReal |w m*ac N (aa N m) t|=
        ∑' m,ofReal (t ^ (-(15:O)) * |w m*ac N (aa N m) t|):= by
       rw[<-xS];exact xD fun m=>(ofReal_mul cO.le).symm
      intro dJ;rw[dJ,y7 (z0.mpr cO).ne'] at cK;exact c3.ne cK.symm
     exact Summable.of_norm (((xQ kK).congr fun m=>
      yL (w3 _)).congr fun m=>(w9 _).symm)
    simp only[ai,bl];rw[<-(i5 z h1).tsum_sub (i5 z' h2)]
    exact xD fun m=>by ring
   | succ j ih=>
    filter_upwards [(jx j).2.2.2,(hi_z' j).2.2.2] with t h1 h2
    change ∫ r in Ioi (0:O),ai N (fun m=>z m - z' m) j r*ac N r t=
     (∫ r in Ioi (0:O),ai N z j r*ac N r t) -
     (∫ r in Ioi (0:O),ai N z' j r*ac N r t)
    rw[<-integral_sub h1 h2]
    refine integral_congr_ae ?_
    filter_upwards [ih] with r hr;rw[hr];ring
  have os:af N (fun m=>z m - z' m)=ᵐ[volume.restrict (Ioi 0)]
    fun r=>af N z r - af N z' r:= by
   have rG:=zb (xy fun k=>((xk.pow_const _).mul (jx k).1.abs).ennreal_ofReal)
    (xr mD xo).ne
   have qA:=zb (xy fun k=>((xk.pow_const _).mul (hi_z' k).1.abs).ennreal_ofReal)
    (xr hm_z' xo).ne
   filter_upwards [w5 wW,rG,qA,ae_all_iff.mpr k9] with t ht h1 h2 hEq;have cO:0<t ^ (-(15:O)):=xg ht _
   have i5:∀w:ℕ->O,
     (∑' k:ℕ,ofReal (t ^ (-(15:O)) * |ai N w k t|)) < ⊤->
     Summable (fun k=>(-1:O) ^ (k+1)*ai N w k t):=fun w c3=>by
    have kK:(∑' k:ℕ,ofReal |ai N w k t|)≠⊤:= by
     have cK:ofReal (t ^ (-(15:O))) *∑' k,ofReal |ai N w k t|=
       ∑' k,ofReal (t ^ (-(15:O)) * |ai N w k t|):= by
      rw[<-xS];exact xD fun k=>(ofReal_mul cO.le).symm
     intro dJ;rw[dJ,y7 (z0.mpr cO).ne'] at cK;exact c3.ne cK.symm
    exact ((xQ kK).congr fun k=>yL (w3 _)).of_norm_bounded
     (g:=fun k=>|ai N w k t|) fun k=>by simp[w9]
   simp only[af];rw[<-(i5 z h1).tsum_sub (i5 z' h2)]
   exact xD fun k=>by rw[hEq k];ring
  have g7:(∑' m:ℕ,(z m - z' m)*aj N (aa N m) n)=
    (∑' m:ℕ,z m*aj N (aa N m) n) - (∑' m:ℕ,z' m*aj N (aa N m) n):= by
   rw[<-lR.tsum_sub hsum_z'_n];exact xD fun m=>by ring
  have mC:∫ r in Ioi (0:O),af N (fun m=>z m - z' m) r*aj N r n=
    (∫ r in Ioi (0:O),af N z r*aj N r n) -
    (∫ r in Ioi (0:O),af N z' r*aj N r n):= by
   rw[<-integral_sub (gy z kl kV) (gy z' hmm_z' hmi_z')]
   refine integral_congr_ae ?_
   filter_upwards [os] with r hr;rw[hr];ring
  rw[g7,mC];ring
 {simp[aQ,hn]}
set_option maxHeartbeats 800000 in
theorem ck {X0:O} (jb:16<=X0)
  (dU:∀x:O,X0<=x->
   x ^ ((4:O)/5)/(32*log x)<=
    (((Icc 1 ⌊x+x ^ ((4:O)/5)⌋₊).filter
     (fun p:ℕ=>p.Prime/\x<(p:O))).card:O)):
  ∃(C_mu:O) (N0:ℕ),0<C_mu/\32<=N0/\∀(N:ℕ),N0<=N->
   (∀r:O,(N:O)⁻¹<=r->(aC N r).Nonempty)/\
   (∀z z':ℕ->O,aD z->aD z'->∀n:ℕ,aQ N z n - aQ N z' n=aQ N (fun k=>z k - z' k) n)/\
   (∀z:ℕ->O,aD z->
    Measurable (af N z)/\
    IntegrableOn (fun r:O=>r ^ (-(15:O)) * |af N z r|) (Ioi 0) volume/\
    (∫ r in Ioi (0:O),r ^ (-(15:O)) * |af N z r|)<=C_mu*(N:O) ^ (25:ℕ)*ab z/\
    (∫ r in Ioi (0:O),r ^ (-(15:O)) * |af N z r|)<=(1/63:O)*(N:O) ^ (30:ℕ)*ab z/\
    aD (aQ N z)/\
    ab (aQ N z)<=(∑' n:ℕ,if (N:O)⁻¹<=aa N n then |z n| * ag n else 0)+(1/63:O)*ab z/\
    ab (aQ N z)<=(64/63:O)*ab z/\
    (∀p:ℕ,p.Prime->|aQ N z p|<=(1/2:O)*ab z)/\
    (∀n:ℕ,¬ (n.Prime/\N ^ 25<n)->aQ N z n=0)/\
    (∀t:O,0<t->(∑' n:ℕ,(z n+aQ N z n)*exp (-pi*t*(aa N n) ^ 2))=t ^ (-(25:O)/2) *(∑' n:ℕ,(z n+aQ N z n)*exp (-pi*t⁻¹ * (aa N n) ^ 2)))):= by
 obtain ⟨C_K,wf,pZ⟩:=bQ jb dU;set N0:ℕ:=max ⌈X0⌉₊ (max 32 (⌈64*C_K⌉₊+1))
 refine ⟨(64/63:O)*C_K,N0,by positivity,(x5 32 _).trans (xK _ _),fun N hN=>?_⟩
 have jf:max ⌈X0⌉₊ 16<=N:=max_le ((x5 _ _).trans hN)
  (by have:=((x5 32 _).trans (xK _ _)).trans hN;omega)
 have iq:32<=N:=((x5 32 _).trans (xK _ _)).trans hN;have cJ:1<=N:=by{omega};have cS:(0:O)<N:=by exact_mod_cast cJ
 have fU:C_K*(N:O) ^ (-5:O)<=1/64:= by
  have h1:64*C_K<=(N:O):=(AY _).trans (by
   exact_mod_cast (by have:=((xK 32 _).trans (xK _ _)).trans hN;omega:⌈64*C_K⌉₊<=N))
  have h2:(N:O)<=(N:O) ^ (5:O):= by
   conv_lhs=>rw[<-xE (N:O)]
   exact w2 (by exact_mod_cast cJ) (by norm_num)
  rw[xu cS.le,<-ye,AX (xg cS _)];linarith
 obtain ⟨dc,eu,fd⟩:=pZ N jf
 refine ⟨dc,fun z z' hz hz' n=>?_,?_⟩
 ·
  exact cf cJ fd fU (by
   intro p hp dF r hr;by_cases cN:r<(N:O)⁻¹
   {simp[aj,cN];positivity}
   ·
    by_cases dT:p∈aC N r
    ·
     rw[aj,if_neg cN,if_pos dT];have hin':bh N r p:=(aP hr.le).mp dT;set x:O:=((N:O) ^ 2*r) ^ 25
     have kw:((N ^ 25:ℕ):O)<=x:= by
      have h1:(N:O)<=(N:O) ^ 2*r:= by
       calc
        (N:O)=(N:O) ^ 2*(N:O)⁻¹:=by field_simp
        _<=(N:O) ^ 2*r:=mul_le_mul_of_nonneg_left (not_lt.mp cN) (xV _)
      calc
       ((N ^ 25:ℕ):O)=(N:O) ^ 25:=xH _ _
       _<=((N:O) ^ 2*r) ^ 25:=yc (by positivity) h1 25
     have i3:0<x:=x6 (by exact_mod_cast Ao cJ 25) kw
     have gW:(p:O)/2<=x:= by
      have c9:x ^ ((4:O)/5)<=x:= by
       conv_rhs=>rw[<-xE x]
       exact w2 (by
        have:(1:O)<=(N ^ 25:ℕ):=by exact_mod_cast Dw _ _ cJ
        linarith) (by norm_num)
      linarith [hin'.2.2]
     have dZ:=eu r (not_lt.mp cN);have fM:log x<=log (p:O):=zV i3 hin'.2.1.le
     have gj:(p:O) ^ ((4:O)/5)/2<=x ^ ((4:O)/5):= by
      calc
       (p:O) ^ ((4:O)/5)/2<=(p:O) ^ ((4:O)/5)/(2:O) ^ ((4:O)/5):= by
        gcongr;calc (2:O) ^ ((4:O)/5)<=(2:O) ^ (1:O):=w2 (by norm_num) (by norm_num)
         _=2:=xE 2
       _=((p:O)/2) ^ ((4:O)/5):=(BK (zn p) (by norm_num:(0:O)<=2) _).symm
       _<=x ^ ((4:O)/5):=x3 (by positivity) gW (by norm_num)
     have fg:((aC N r).card:O)⁻¹<=64*log (p:O)*(p:O) ^ (-(4:O)/5):= by
      have kp:(p:O) ^ ((4:O)/5)/(64*log (p:O))<=((aC N r).card:O):= by
       refine Bd ?_ dZ
       have mc:0<log (p:O):=yS (by exact_mod_cast hp.one_lt)
       have gC:0<log x:=yS (by
        have:(1:O)<(N ^ 25:ℕ):=by exact_mod_cast zw (by omega:1<N) (by norm_num)
        linarith)
       calc
        (p:O) ^ ((4:O)/5)/(64*log (p:O)) =((p:O) ^ ((4:O)/5)/2)/(32*log (p:O)):=by ring
        _<=x ^ ((4:O)/5)/(32*log x):=zx (by positivity) gj (by positivity) (by linarith)
      have ek:=yv (Do (xg (AD.mpr hp.pos) _)
       (mul_pos (by norm_num) (yS (by exact_mod_cast hp.one_lt)))) kp
      rwa [inv_div,ye,show ((p:O) ^ ((4:O)/5))⁻¹=(p:O) ^ (-(4:O)/5) by
       rw[show (-(4:O)/5)=-((4:O)/5) by ring,xu (by positivity)]] at ek
     have fX:64*log (p:O)*(p:O) ^ (-(1:O)/5)<=1/4:= by
      have da:(0:O)<p:=by{exact_mod_cast hp.pos};have d3:log (p:O)<=10*(p:O) ^ ((1:O)/10):=by{have h1:log (p:O)=10*log ((p:O) ^ ((1:O)/10)):=by{rw[Al da];ring};linarith [yu (xg da ((1:O)/10))]}
      have nK:2560<=(p:O) ^ ((1:O)/10):= by
       have hN32':(32:O)<=(N:O):=by{exact_mod_cast iq};have pf:(N:O) ^ (25:ℕ)<=(p:O):=by exact_mod_cast dF.le
       calc
        (2560:O)<=(32:O) ^ ((5:O)/2):=by{have:(2560:O) ^ 2<=((32:O) ^ ((5:O)/2)) ^ 2:=by{rw[<-w6 ((32:O) ^ ((5:O)/2)) 2,<-xi (by norm_num)];norm_num};nlinarith [xg (by norm_num:(0:O)<32) ((5:O)/2)]}
        _<=(N:O) ^ ((5:O)/2):=x3 (by norm_num) hN32' (by norm_num)
        _=((N:O) ^ (25:ℕ)) ^ ((1:O)/10):=by{rw[<-w6 (N:O) 25,<-xi cS.le];norm_num}
        _<=(p:O) ^ ((1:O)/10):=x3 (by positivity) pf (by norm_num)
      have gB:log (p:O)*(p:O) ^ (-(1:O)/5)<=10*(p:O) ^ (-(1:O)/10):= by
       calc
        log (p:O)*(p:O) ^ (-(1:O)/5) <=(10*(p:O) ^ ((1:O)/10))*(p:O) ^ (-(1:O)/5):=by gcongr
        _=10*((p:O) ^ ((1:O)/10)*(p:O) ^ (-(1:O)/5)):=by ring
        _=10*(p:O) ^ (-(1:O)/10):=by rw[<-xd da];norm_num
      have px:(p:O) ^ (-(1:O)/10)<=(2560:O)⁻¹:=by{rw[show (-(1:O)/10)=-((1:O)/10) by{ring},xu da.le];exact yv (by norm_num) nK};linarith
     have ⟨fG,_⟩:=bk cJ (not_lt.mp cN) hin'
     have iE:1<=(p:O) ^ ((3:O)/5)*(N:O) ^ (-(30:ℕ):ℤ)*r ^ (-(15:O)):= by
      have h1:=xn hr fG (by norm_num:-(15:O)<=0);rw[am cJ hp.pos,ag,if_neg hp.ne_zero] at h1;have da:(0:O)<p:=by{exact_mod_cast hp.pos};have dg:=mul_le_mul_of_nonneg_left h1 (w7 da.le ((3:O)/5));have n8:(p:O) ^ ((3:O)/5)*(p:O) ^ (-(3:O)/5)=1:=by{rw[<-xd da];norm_num}
      have:(p:O) ^ ((3:O)/5)*((N:O) ^ (30:ℕ)*(p:O) ^ (-(3:O)/5))=(N:O) ^ (30:ℕ):= by
       calc
        _=(N:O) ^ (30:ℕ)*((p:O) ^ ((3:O)/5)*(p:O) ^ (-(3:O)/5)):=by ring
        _=_:=by rw[n8,yK]
      rw[this] at dg
      rw[show (N:O) ^ (-(30:ℕ):ℤ)=((N:O) ^ (30:ℕ))⁻¹ by rw[Bs,Ac]]
      have j5:0<(N:O) ^ (30:ℕ):=by positivity
      calc
       (1:O)=((N:O) ^ (30:ℕ))⁻¹ * (N:O) ^ (30:ℕ):=(Bi j5.ne').symm
       _<=((N:O) ^ (30:ℕ))⁻¹ * ((p:O) ^ ((3:O)/5)*r ^ (-(15:O))):=by gcongr
       _=_:=by ring
     calc
      ((aC N r).card:O)⁻¹ <=64*log (p:O)*(p:O) ^ (-(4:O)/5):=fg
      _<=64*log (p:O)*(p:O) ^ (-(4:O)/5) *
        ((p:O) ^ ((3:O)/5)*(N:O) ^ (-(30:ℕ):ℤ)*r ^ (-(15:O))):=
       Eb (by positivity) iE
      _=(64*log (p:O)*(p:O) ^ (-(1:O)/5)) *
        ((N:O) ^ (-(30:ℕ):ℤ)*r ^ (-(15:O))):= by
       have da:(0:O)<p:=by{exact_mod_cast hp.pos};have:(p:O) ^ (-(4:O)/5)*(p:O) ^ ((3:O)/5)=(p:O) ^ (-(1:O)/5):=by{rw[<-xd da];norm_num}
       calc
        _=(64*log (p:O)*((p:O) ^ (-(4:O)/5)*(p:O) ^ ((3:O)/5))) *((N:O) ^ (-(30:ℕ):ℤ)*r ^ (-(15:O))):=by ring
        _=_:=by rw[this]
      _<=(1/4:O)*(N:O) ^ (-(30:ℕ):ℤ)*r ^ (-(15:O)):=by{have:=xa fX (show 0<=(N:O) ^ (-(30:ℕ):ℤ)*r ^ (-(15:O)) by{positivity});linarith}
    ·
     simp[aj,cN,dT];positivity) hz hz' n
 ·
  intro z hz
  have hY:∀r:O,0<r->
    (∫ t in Ioi (0:O),t ^ (-(15:O)) * |ac N r t|)<=(1/64:O)*r ^ (-(15:O)):= by
   intro r hr;have h:=(fd r hr).2;have fG:0<r ^ (15:O):=xg hr _
   calc
    ∫ t in Ioi (0:O),t ^ (-(15:O)) * |ac N r t| =r ^ (-(15:O))*(r ^ (15:O) * ∫ t in Ioi (0:O),t ^ (-(15:O)) * |ac N r t|):=by{rw[<-xW,<-xd hr];norm_num}
    _<=r ^ (-(15:O))*(C_K*(N:O) ^ (-5:O)):=by gcongr
    _<=r ^ (-(15:O))*(1/64):=by gcongr
    _=(1/64:O)*r ^ (-(15:O)):=by ring
  have dV:∀g:O->O,Measurable g->
    IntegrableOn (fun r:O=>r ^ (-(15:O)) * |g r|) (Ioi 0) volume->
    Measurable (bw N g)/\
    IntegrableOn (fun t:O=>t ^ (-(15:O)) * |bw N g t|) (Ioi 0) volume/\
    (∫ t in Ioi (0:O),t ^ (-(15:O)) * |bw N g t|)<=(1/64:O) * ∫ r in Ioi (0:O),r ^ (-(15:O)) * |g r|/\
    (∫⁻ t in Ioi (0:O),∫⁻ r in Ioi (0:O),
     ofReal (t ^ (-(15:O)) * |g r*ac N r t|))<=
     ofReal ((1/64:O) * ∫ r in Ioi (0:O),r ^ (-(15:O)) * |g r|):= by
   intro g jc sz;have el:Measurable (bw N g):=((jc.comp yt).mul (ax N)).stronglyMeasurable.integral_prod_left.measurable
   have e7:Measurable (fun tr:O × O=>
     ofReal (tr.1 ^ (-(15:O)) * |g tr.2*ac N tr.2 tr.1|)):=
    (((yt.pow_const _).mul
     ((jc.comp yC).mul ((ax N).comp (yC.prodMk yt))).abs).ennreal_ofReal)
   have h8:(∫⁻ t in Ioi (0:O),∫⁻ r in Ioi (0:O),
     ofReal (t ^ (-(15:O)) * |g r*ac N r t|))<=
     ofReal ((1/64:O) * ∫ r in Ioi (0:O),r ^ (-(15:O)) * |g r|):= by
    rw[DN e7.aemeasurable]
    calc
     ∫⁻ r in Ioi (0:O),∫⁻ t in Ioi (0:O),
       ofReal (t ^ (-(15:O)) * |g r*ac N r t|)
      <=∫⁻ r in Ioi (0:O),ofReal ((1/64:O)*(r ^ (-(15:O)) * |g r|)):= by
       refine ys ?_
       filter_upwards [w5 wW] with r hr
       have c5:(fun t:O=>ofReal (t ^ (-(15:O)) * |g r*ac N r t|))=
         fun t=>ofReal |g r| * ofReal (t ^ (-(15:O)) * |ac N r t|):= by
        ext t;rw[xt,<-ofReal_mul (w3 _)];congr 1;ring
       rw[c5,yy _ (aY N r)]
       rw[<-xh (fd r hr).1
        (by
         filter_upwards [w5 wW] with t ht
         exact w4 (w7 ht.le _) (w3 _))]
       rw[<-ofReal_mul (w3 _)]
       refine yf ?_
       have:=mul_le_mul_of_nonneg_left (hY r hr) (w3 (g r));linarith
     _=ofReal ((1/64:O) * ∫ r in Ioi (0:O),r ^ (-(15:O)) * |g r|):= by
      rw[<-xh (sz.const_mul _)
       (by
        filter_upwards [w5 wW] with r hr
        exact w4 (by norm_num) (w4 (w7 hr.le _) (w3 _))),
       integral_const_mul]
   have eo:∫⁻ t in Ioi (0:O),ofReal (t ^ (-(15:O)) * |bw N g t|)<=
     ofReal ((1/64:O) * ∫ r in Ioi (0:O),r ^ (-(15:O)) * |g r|):= by
    refine (ys ?_).trans h8
    filter_upwards [w5 wW] with t ht
    have h1:‖bw N g t‖<=∫ r in Ioi (0:O),|g r*ac N r t|:= by
     simpa[bw,w9] using norm_integral_le_integral_norm (μ:=volume.restrict (Ioi 0))
      (fun r=>g r*ac N r t)
    calc
     ofReal (t ^ (-(15:O)) * |bw N g t|) <=ofReal (t ^ (-(15:O))) * ∫⁻ r in Ioi (0:O),ofReal |g r*ac N r t|:= by
      rw[w9] at h1;have dY:0<=t ^ (-(15:O)):=w7 ht.le _;rw[ofReal_mul dY]
      refine mul_le_mul_of_nonneg_left ?_ (by simp)
      simpa[bw,AN] using CN (μ:=volume.restrict (Ioi 0)) (fun r=>g r*ac N r t)
     _=∫⁻ r in Ioi (0:O),ofReal (t ^ (-(15:O)) * |g r*ac N r t|):= by
      have kk:=yy (μ:=volume.restrict (Ioi 0))
       (ofReal (t ^ (-(15:O)))) ((jc.mul (aK N t)).abs.ennreal_ofReal)
      exact kk.symm.trans (AQ fun r=>(ofReal_mul (w7 ht.le _)).symm)
   have e0:IntegrableOn (fun t:O=>t ^ (-(15:O)) * |bw N g t|) (Ioi 0) volume:= by
    refine ⟨((xk.pow_const _).mul el.abs).aestronglyMeasurable,?_⟩
    rw[yd (by
     filter_upwards [w5 wW] with t ht
     exact w4 (w7 ht.le _) (w3 _))]
    exact xr eo xo
   have g6:∫ t in Ioi (0:O),t ^ (-(15:O)) * |bw N g t|<=
     (1/64:O) * ∫ r in Ioi (0:O),r ^ (-(15:O)) * |g r|:= by
    rw[<-yW (w4 (by norm_num) (zU (by
     filter_upwards [w5 wW] with r hr
     exact w4 (w7 hr.le _) (w3 _))))]
    rw[xh e0 (by
     filter_upwards [w5 wW] with t ht
     exact w4 (w7 ht.le _) (w3 _))]
    exact eo
   exact ⟨el,e0,g6,h8⟩
  have dq:(∫⁻ t in Ioi (0:O),∑' n:ℕ,
    ofReal (t ^ (-(15:O)) * |z n*ac N (aa N n) t|))<=
    ofReal ((1/64:O)*(N:O) ^ (30:ℕ)*ab z):= by
   rw[zj fun n=>(an N (z n) (aa N n)).aemeasurable]
   calc
    ∑' n:ℕ,∫⁻ t in Ioi (0:O),ofReal (t ^ (-(15:O)) * |z n*ac N (aa N n) t|) <=∑' n:ℕ,ofReal ((1/64:O)*(N:O) ^ (30:ℕ)*(|z n| * ag n)):= by
     refine zf fun n=>?_
     by_cases cL:n=0;{subst cL;simp[hz.1]}
     ·
      have cR:1<=n:=xb cL;have dE:=ar cJ cR
      have c5:(fun t:O=>ofReal (t ^ (-(15:O)) * |z n*ac N (aa N n) t|))=
        fun t=>ofReal |z n| * ofReal (t ^ (-(15:O)) * |ac N (aa N n) t|):= by
       ext t;rw[xt,<-ofReal_mul (w3 _)];congr 1;ring
      rw[c5,yy _ (aY N _),
       <-xh (fd _ dE).1
        (by
         filter_upwards [w5 wW] with t ht
         exact w4 (w7 ht.le _) (w3 _)),
       <-ofReal_mul (w3 _)]
      refine yf ?_
      have h:=mul_le_mul_of_nonneg_left (hY _ dE) (w3 (z n));rw[am cJ cR] at h;linarith
    _=ofReal ((1/64:O)*(N:O) ^ (30:ℕ)*ab z):= by
     rw[<-xq
      (fun n=>w4 (by positivity) (w4 (w3 _) (ad _)))
      (hz.2.mul_left _),tsum_mul_left];rfl
  have eY:Measurable (bl N z):=xy fun n=>xp.mul ((ax N).comp (xp.prodMk xk))
  have ga:∫⁻ t in Ioi (0:O),ofReal (t ^ (-(15:O)) * |bl N z t|)<=
    ofReal ((1/64:O)*(N:O) ^ (30:ℕ)*ab z):= by
   have eV:∀ᵐ t ∂(volume.restrict (Ioi (0:O))),
     (∑' n:ℕ,ofReal (t ^ (-(15:O)) * |z n*ac N (aa N n) t|)) < ⊤:=
    zb (xy fun n=>an N (z n) (aa N n)) (xr dq xo).ne
   refine (ys ?_).trans dq
   filter_upwards [w5 wW,eV] with t ht c3
   have fC:(∑' n:ℕ,ofReal |z n*ac N (aa N n) t|)≠⊤:= by
    have cO:0<t ^ (-(15:O)):=xg ht _
    have cK:ofReal (t ^ (-(15:O))) *∑' n:ℕ,ofReal |z n*ac N (aa N n) t|=
      ∑' n:ℕ,ofReal (t ^ (-(15:O)) * |z n*ac N (aa N n) t|):= by
     rw[<-xS];refine xD fun n=>(ofReal_mul cO.le).symm
    intro dJ;rw[dJ,y7 (z0.mpr cO).ne'] at cK;exact c3.ne cK.symm
   have hs:Summable (fun n:ℕ=>|z n*ac N (aa N n) t|):=(xQ fC).congr fun n=>yL (w3 _);have fa:Summable (fun n:ℕ=>‖z n*ac N (aa N n) t‖):=hs.congr fun n=>(w9 _).symm;have gY:|bl N z t|<=∑' n:ℕ,|z n*ac N (aa N n) t|:=by{change |∑' n:ℕ,z n*ac N (aa N n) t|<=_;have h:=xZ fa;simpa only[w9] using h}
   have h1:ofReal |bl N z t|<=∑' n:ℕ,ofReal |z n*ac N (aa N n) t|:=
    (yf gY).trans_eq
     (xq (fun _=>w3 _) hs)
   calc
    ofReal (t ^ (-(15:O)) * |bl N z t|) =ofReal (t ^ (-(15:O)))*ofReal |bl N z t|:=ofReal_mul (w7 ht.le _)
    _<=ofReal (t ^ (-(15:O))) *∑' n:ℕ,ofReal |z n*ac N (aa N n) t|:=mul_le_mul_of_nonneg_left h1 (by simp)
    _=∑' n:ℕ,ofReal (t ^ (-(15:O)) * |z n*ac N (aa N n) t|):=by{rw[<-xS];refine xD fun n=>(ofReal_mul (w7 ht.le _)).symm}
  have c7:∀k:ℕ,
    Measurable (ai N z k)/\
    IntegrableOn (fun r:O=>r ^ (-(15:O)) * |ai N z k r|) (Ioi 0) volume/\
    (∫ r in Ioi (0:O),r ^ (-(15:O)) * |ai N z k r|)<=((1/64:O) ^ (k+1))*(N:O) ^ (30:ℕ)*ab z:= by
   intro k;induction k with
   | zero=>
    have fn:IntegrableOn (fun t:O=>t ^ (-(15:O)) * |bl N z t|) (Ioi 0) volume:= by
     refine ⟨((xk.pow_const _).mul eY.abs).aestronglyMeasurable,?_⟩
     rw[yd (by
      filter_upwards [w5 wW] with t ht
      exact w4 (w7 ht.le _) (w3 _))]
     exact xr ga xo
    refine ⟨eY,fn,?_⟩
    change IntegrableOn (fun r:O=>r ^ (-(15:O)) * |ai N z 0 r|) (Ioi 0) volume at fn;simp only[zero_add,BD]
    rw[<-yW (w4 (by positivity) (aw z)),
     xh fn (by
      filter_upwards [w5 wW] with t ht
      exact w4 (w7 ht.le _) (w3 _))]
    exact ga
   | succ m ih=>
    obtain ⟨hm,hi,jH,_⟩:=dV (ai N z m) ih.1 ih.2.1
    refine ⟨hm,hi,jH.trans ?_⟩
    calc
     (1/64:O) * ∫ r in Ioi (0:O),r ^ (-(15:O)) * |ai N z m r| <=(1/64:O)*(((1/64:O) ^ (m+1))*(N:O) ^ (30:ℕ)*ab z):=mul_le_mul_of_nonneg_left ih.2.2 (by norm_num)
     _=((1/64:O) ^ (m+1+1))*(N:O) ^ (30:ℕ)*ab z:=by rw[pow_succ'];ring
  have cU:Measurable (af N z):=xy fun k=>xp.mul (c7 k).1
  have eG:HasSum (fun k:ℕ=>((1/64:O) ^ (k+1))*(N:O) ^ (30:ℕ)*ab z)
    ((1/63:O)*(N:O) ^ (30:ℕ)*ab z):= by
   have hg:=(zl (by norm_num) (by norm_num:(1/64:O)<1)).mul_left (1/64:O);have oM:(1/64:O)*(1 - 1/64)⁻¹=1/63:=by{norm_num};rw[oM] at hg;have hg':HasSum (fun k:ℕ=>(1/64:O) ^ (k+1)) (1/63:O):=hg.congr_fun fun k=>pow_succ' (1/64:O) k;exact (hg'.mul_right ((N:O) ^ (30:ℕ))).mul_right (ab z)
  have eA:∫⁻ t in Ioi (0:O),∑' k:ℕ,
    ofReal (t ^ (-(15:O)) * |ai N z k t|)<=
    ofReal ((1/63:O)*(N:O) ^ (30:ℕ)*ab z):= by
   have gN:∀k:ℕ,Measurable (fun t:O=>ofReal (t ^ (-(15:O)) * |ai N z k t|)):=fun k=>((xk.pow_const _).mul (c7 k).1.abs).ennreal_ofReal;rw[zj fun k=>(gN k).aemeasurable]
   calc
    ∑' k:ℕ,∫⁻ t in Ioi (0:O),ofReal (t ^ (-(15:O)) * |ai N z k t|) <=∑' k:ℕ,ofReal (((1/64:O) ^ (k+1))*(N:O) ^ (30:ℕ)*ab z):= by
     refine zf fun k=>?_
     rw[<-xh (c7 k).2.1 (by
      filter_upwards [w5 wW] with t ht
      exact w4 (w7 ht.le _) (w3 _))]
     exact yf (c7 k).2.2
    _=ofReal ((1/63:O)*(N:O) ^ (30:ℕ)*ab z):= by
     rw[<-xq (fun k=>w4 (by positivity) (aw z))
      eG.summable,eG.tsum_eq]
  have it:∫⁻ t in Ioi (0:O),ofReal (t ^ (-(15:O)) * |af N z t|)<=
    ofReal ((1/63:O)*(N:O) ^ (30:ℕ)*ab z):= by
   have eV:∀ᵐ t ∂(volume.restrict (Ioi (0:O))),
     (∑' k:ℕ,ofReal (t ^ (-(15:O)) * |ai N z k t|)) < ⊤:=
    zb (xy fun k=>((xk.pow_const _).mul (c7 k).1.abs).ennreal_ofReal)
     (xr eA xo).ne
   refine (ys ?_).trans eA
   filter_upwards [w5 wW,eV] with t ht c3
   have eB:(∑' k:ℕ,ofReal |ai N z k t|)≠⊤:= by
    have cO:0<t ^ (-(15:O)):=xg ht _
    have cK:ofReal (t ^ (-(15:O))) *∑' k:ℕ,ofReal |ai N z k t|=
      ∑' k:ℕ,ofReal (t ^ (-(15:O)) * |ai N z k t|):= by
     rw[<-xS];refine xD fun k=>(ofReal_mul cO.le).symm
    intro dJ;rw[dJ,y7 (z0.mpr cO).ne'] at cK;exact c3.ne cK.symm
   have hs:Summable (fun k:ℕ=>|ai N z k t|):=(xQ eB).congr fun k=>yL (w3 _)
   have h1:ofReal |af N z t|<=∑' k:ℕ,ofReal |ai N z k t|:= by
    unfold af
    have hs':Summable (fun k:ℕ=>‖(-1:O) ^ (k+1)*ai N z k t‖):=hs.congr fun k=>by simp[w9]
    have cZ:=xZ hs';simp only[w9,xt,CP,Aa,CQ,Cu,ya] at cZ;exact (yf cZ).trans_eq (xq (fun _=>w3 _) hs)
   calc
    ofReal (t ^ (-(15:O)) * |af N z t|) =ofReal (t ^ (-(15:O)))*ofReal |af N z t|:=ofReal_mul (w7 ht.le _)
    _<=ofReal (t ^ (-(15:O))) *∑' k:ℕ,ofReal |ai N z k t|:=mul_le_mul_of_nonneg_left h1 (by simp)
    _=∑' k:ℕ,ofReal (t ^ (-(15:O)) * |ai N z k t|):=by{rw[<-xS];refine xD fun k=>(ofReal_mul (w7 ht.le _)).symm}
  have c1:IntegrableOn (fun t:O=>t ^ (-(15:O)) * |af N z t|) (Ioi 0) volume:= by
   refine ⟨((xk.pow_const _).mul cU.abs).aestronglyMeasurable,?_⟩
   rw[yd (by
    filter_upwards [w5 wW] with t ht
    exact w4 (w7 ht.le _) (w3 _))]
   exact xr it xo
  have eE:∫ r in Ioi (0:O),r ^ (-(15:O)) * |af N z r|<=
    (1/63:O)*(N:O) ^ (30:ℕ)*ab z:= by
   rw[<-yW (w4 (by positivity) (aw z)),
    xh c1 (by
     filter_upwards [w5 wW] with t ht
     exact w4 (w7 ht.le _) (w3 _))]
   exact it
  have oU:∀ᵐ t ∂(volume.restrict (Ioi (0:O))),
    bl N z t+af N z t+bw N (af N z) t=0:= by
   have gZ:∀ᵐ t ∂(volume.restrict (Ioi (0:O))),
     Summable (fun k:ℕ=>|ai N z k t|):= by
    have hf:=zb (xy fun k=>((xk.pow_const _).mul (c7 k).1.abs).ennreal_ofReal)
     (xr eA xo).ne
    filter_upwards [w5 wW,hf] with t ht c3;have cO:0<t ^ (-(15:O)):=xg ht _
    have eB:(∑' k:ℕ,ofReal |ai N z k t|)≠⊤:= by
     have cK:ofReal (t ^ (-(15:O))) *∑' k:ℕ,ofReal |ai N z k t|=
       ∑' k:ℕ,ofReal (t ^ (-(15:O)) * |ai N z k t|):= by
      rw[<-xS];refine xD fun k=>(ofReal_mul cO.le).symm
     intro dJ;rw[dJ,y7 (z0.mpr cO).ne'] at cK;exact c3.ne cK.symm
    exact (xQ eB).congr fun k=>yL (w3 _)
   have oD:∀ᵐ t ∂(volume.restrict (Ioi (0:O))),
     bw N (af N z) t=∑' k:ℕ,(-1:O) ^ (k+1)*ai N z (k+1) t:= by
    have pc:∫⁻ t in Ioi (0:O),∑' k:ℕ,
      ∫⁻ r in Ioi (0:O),ofReal (t ^ (-(15:O)) * |ai N z k r*ac N r t|) < ⊤:= by
     rw[zj fun k=>by
      have hm:Measurable (fun rt:O × O=>
        ofReal (rt.2 ^ (-(15:O)) * |ai N z k rt.1*ac N rt.1 rt.2|)):=
       (((yC.pow_const _).mul (((c7 k).1.comp yt).mul (ax N)).abs).ennreal_ofReal)
      exact hm.lintegral_prod_left'.aemeasurable]
     calc
      _<=∑' k:ℕ,ofReal ((1/64:O)*(((1/64:O) ^ (k+1))*(N:O) ^ (30:ℕ)*ab z)):= by
       refine zf fun k=>(dV (ai N z k) (c7 k).1 (c7 k).2.1).2.2.2.trans
        (yf (mul_le_mul_of_nonneg_left (c7 k).2.2 (by norm_num)))
      _=ofReal ((1/64:O)*((1/63:O)*(N:O) ^ (30:ℕ)*ab z)):= by
       have u1:Summable (fun k:ℕ=>(1/64:O)*((1/64:O) ^ (k+1)*(N:O) ^ (30:ℕ)*ab z)):=eG.summable.mul_left (1/64:O);have dY:∀k:ℕ,0<=(1/64:O)*((1/64:O) ^ (k+1)*(N:O) ^ (30:ℕ)*ab z):=fun k=>w4 (by norm_num) (w4 (w4 (yR (by norm_num) _) (yR cS.le _)) (aw z))
       refine (xq dY u1).symm.trans ?_
       congr 1;rw[tsum_mul_left,eG.tsum_eq]
      _ < ⊤:=xo
    have om:=zb (xy fun k=>
     ((((yC.pow_const _).mul (((c7 k).1.comp yt).mul (ax N)).abs).ennreal_ofReal).lintegral_prod_left'))
     pc.ne
    have l0:∀ᵐ r ∂(volume.restrict (Ioi (0:O))),Summable (fun k:ℕ=>|ai N z k r|):=gZ;filter_upwards [w5 wW,om] with t ht hfin_t;have cO:0<t ^ (-(15:O)):=xg ht _
    have lq:∑' k:ℕ,∫⁻ r in Ioi (0:O),ofReal |ai N z k r*ac N r t| < ⊤:= by
     have cK:ofReal (t ^ (-(15:O))) *∑' k:ℕ,∫⁻ r in Ioi (0:O),ofReal |ai N z k r*ac N r t|=
       ∑' k:ℕ,∫⁻ r in Ioi (0:O),ofReal (t ^ (-(15:O)) * |ai N z k r*ac N r t|):= by
      rw[<-xS];refine xD fun k=>?_
      rw[<-yy _ (by
       exact (((c7 k).1.mul ((ax N).comp (xk.prodMk xp))).abs).ennreal_ofReal)]
      refine AQ fun r=>(ofReal_mul cO.le).symm
     by_contra hh;rw[not_lt,top_le_iff] at hh;rw[hh,y7 (z0.mpr cO).ne'] at cK;exact hfin_t.ne cK.symm
    have hdom_swap:HasSum (fun k:ℕ=>∫ r in Ioi (0:O),
      ((-1:O) ^ (k+1)*ai N z k r)*ac N r t)
      (∫ r in Ioi (0:O),(∑' k:ℕ,(-1:O) ^ (k+1)*ai N z k r)*ac N r t):= by
     refine hasSum_integral_of_dominated_convergence
      (μ:=volume.restrict (Ioi (0:O)))
      (bound:=fun k r=>|ai N z k r*ac N r t|) ?_ ?_ ?_ ?_ ?_
     ·
      intro k
      exact ((xp.mul (c7 k).1).mul
       ((ax N).comp (xk.prodMk xp))).aestronglyMeasurable
     {intro k;exact xc fun r=>by{simp[w9,xt]}}
     ·
      have gb:∫⁻ r in Ioi (0:O),∑' k:ℕ,ofReal |ai N z k r*ac N r t| < ⊤:=
       (zj (f:=fun k r=>ofReal |ai N z k r*ac N r t|) fun k=>
        ((c7 k).1.mul (aK N t)).abs.ennreal_ofReal.aemeasurable).trans_lt lq
      filter_upwards [zb (xy fun k=>
       ((c7 k).1.mul (aK N t)).abs.ennreal_ofReal) gb.ne] with r hr
      exact (xQ hr.ne).congr fun k=>yL (w3 _)
     ·
      refine ⟨(xy fun k=>
       ((c7 k).1.mul (aK N t)).abs).aestronglyMeasurable,?_⟩
      rw[yd (xc fun r=>yl fun _=>w3 _)]
      have gb:∫⁻ r in Ioi (0:O),∑' k:ℕ,ofReal |ai N z k r*ac N r t| < ⊤:=
       (zj (f:=fun k r=>ofReal |ai N z k r*ac N r t|) fun k=>
        ((c7 k).1.mul (aK N t)).abs.ennreal_ofReal.aemeasurable).trans_lt lq
      refine xr (ys ?_) gb
      filter_upwards [zb (xy fun k=>
       ((c7 k).1.mul (aK N t)).abs.ennreal_ofReal) gb.ne] with r hr
      have hs:Summable (fun k=>|ai N z k r*ac N r t|):=(xQ hr.ne).congr fun k=>yL (w3 _);exact Be (xq (fun _=>w3 _) hs)
     ·
      filter_upwards [l0] with r tS
      have hs':Summable (fun k=>(-1:O) ^ (k+1)*ai N z k r):=tS.of_norm_bounded (g:=fun k=>|ai N z k r|) fun k=>by simp[w9]
      exact hs'.hasSum.mul_right (ac N r t)
    have lg:∀k:ℕ,∫ r in Ioi (0:O),((-1:O) ^ (k+1)*ai N z k r)*ac N r t=
      (-1:O) ^ (k+1)*ai N z (k+1) t:=fun k=>by
     change ∫ r in Ioi (0:O),((-1:O) ^ (k+1)*ai N z k r)*ac N r t=(-1:O) ^ (k+1) * ∫ r in Ioi (0:O),ai N z k r*ac N r t;rw[<-integral_const_mul];congr 1;ext r;ring
    exact (hdom_swap.congr_fun fun k=>(lg k).symm).tsum_eq.symm
   filter_upwards [gZ,oD] with t nx gb
   have dj:Summable (fun k:ℕ=>(-1:O) ^ (k+1)*ai N z k t):=nx.of_norm_bounded (g:=fun k=>|ai N z k t|) fun k=>by simp[w9]
   rw[gb,af,dj.tsum_eq_zero_add];have h0:(-1:O) ^ (0+1)*ai N z 0 t=-bl N z t:=by{simp[ai]};rw[h0]
   have fl:∑' k:ℕ,(-1:O) ^ (k+1+1)*ai N z (k+1) t=
     -(∑' k:ℕ,(-1:O) ^ (k+1)*ai N z (k+1) t):= by
    rw[<-tsum_neg];refine xD fun k=>by rw[Bc];ring
   rw[fl];ring
  have oK:∀n:ℕ,¬ (n.Prime/\N ^ 25<n)->aQ N z n=0:=fun n hn=>by simp[aQ,hn]
  have ec:∀r:O,0<r->∀S:Finset ℕ,
    ∑p∈S.filter (fun p=>p.Prime/\N ^ 25<p),aj N r p*ag p<=(N:O) ^ (-(30:ℕ):ℤ)*r ^ (-(15:O)):= by
   intro r hr S;by_cases cN:r<(N:O)⁻¹
   {simp[aj,cN];positivity}
   ·
    push Not at cN;have cP:=dc r cN;have cX:(0:O)<((aC N r).card:O):=by exact_mod_cast CT.mpr cP
    have ry:∀p∈aC N r,ag p<=(N:O) ^ (-(30:ℕ):ℤ)*r ^ (-(15:O)):=fun p hp=>by
     have ⟨fG,_⟩:=bk cJ cN ((aP hr.le).mp hp);have h1:(aa N p) ^ (-(15:O))<=r ^ (-(15:O)):=xn hr fG (by norm_num);rw[am cJ (aP hr.le |>.mp hp).1.pos] at h1
     rw[show (N:O) ^ (-(30:ℕ):ℤ)=((N:O) ^ (30:ℕ))⁻¹ by rw[Bs,Ac]]
     rw[inv_mul_eq_div,Cf (by positivity)];linarith
    calc
     ∑p∈S.filter (fun p=>p.Prime/\N ^ 25<p),aj N r p*ag p =∑p∈(S.filter (fun p=>p.Prime/\N ^ 25<p))∩aC N r,((aC N r).card:O)⁻¹ * ag p:= by
      rw[<-At Finset.inter_subset_left]
      ·
       refine xv rfl fun p hp=>?_
       have cT:=(Finset.mem_inter.mp hp).2;simp[aj,not_lt.mpr cN,cT]
      {intro p hp dd;have fL:p ∉ aC N r:=fun h=>dd (Finset.mem_inter.mpr ⟨hp,h⟩);simp[aj,not_lt.mpr cN,fL]}
     _<=∑p∈aC N r,((aC N r).card:O)⁻¹ * ag p:=
      yr Finset.inter_subset_right
       (fun p _ _=>w4 (Dv.mpr cX.le) (ad p))
     _<=∑_∈aC N r,((aC N r).card:O)⁻¹ * ((N:O) ^ (-(30:ℕ):ℤ)*r ^ (-(15:O))):=by{gcongr;exact ry _ ‹_›}
     _=(N:O) ^ (-(30:ℕ):ℤ)*r ^ (-(15:O)):=by{rw[AB,zG];field_simp [cX.ne']}
  have dy:∀(p:ℕ),p.Prime->N ^ 25<p->∀(r:O),0<r->
    aj N r p<=(1/4:O)*(N:O) ^ (-(30:ℕ):ℤ)*r ^ (-(15:O)):= by
   intro p hp dF r hr;by_cases cN:r<(N:O)⁻¹
   {simp[aj,cN];positivity}
   ·
    by_cases dT:p∈aC N r
    ·
     rw[aj,if_neg cN,if_pos dT];have hin':bh N r p:=(aP hr.le).mp dT;set x:O:=((N:O) ^ 2*r) ^ 25
     have kw:((N ^ 25:ℕ):O)<=x:= by
      have h1:(N:O)<=(N:O) ^ 2*r:= by
       calc
        (N:O)=(N:O) ^ 2*(N:O)⁻¹:=by field_simp
        _<=(N:O) ^ 2*r:=mul_le_mul_of_nonneg_left (not_lt.mp cN) (xV _)
      calc
       ((N ^ 25:ℕ):O)=(N:O) ^ 25:=xH _ _
       _<=((N:O) ^ 2*r) ^ 25:=yc (by positivity) h1 25
     have i3:0<x:=x6 (by exact_mod_cast Ao cJ 25) kw
     have gW:(p:O)/2<=x:= by
      have c9:x ^ ((4:O)/5)<=x:= by
       conv_rhs=>rw[<-xE x]
       exact w2 (by
        have:(1:O)<=(N ^ 25:ℕ):=by exact_mod_cast Dw _ _ cJ
        linarith) (by norm_num)
      linarith [hin'.2.2]
     have dZ:=eu r (not_lt.mp cN);have fM:log x<=log (p:O):=zV i3 hin'.2.1.le
     have gj:(p:O) ^ ((4:O)/5)/2<=x ^ ((4:O)/5):= by
      calc
       (p:O) ^ ((4:O)/5)/2<=(p:O) ^ ((4:O)/5)/(2:O) ^ ((4:O)/5):= by
        gcongr;calc (2:O) ^ ((4:O)/5)<=(2:O) ^ (1:O):=w2 (by norm_num) (by norm_num)
         _=2:=xE 2
       _=((p:O)/2) ^ ((4:O)/5):=(BK (zn p) (by norm_num:(0:O)<=2) _).symm
       _<=x ^ ((4:O)/5):=x3 (by positivity) gW (by norm_num)
     have fg:((aC N r).card:O)⁻¹<=64*log (p:O)*(p:O) ^ (-(4:O)/5):= by
      have kp:(p:O) ^ ((4:O)/5)/(64*log (p:O))<=((aC N r).card:O):= by
       refine Bd ?_ dZ
       have mc:0<log (p:O):=yS (by exact_mod_cast hp.one_lt)
       have gC:0<log x:=yS (by
        have:(1:O)<(N ^ 25:ℕ):=by exact_mod_cast zw (by omega:1<N) (by norm_num)
        linarith)
       calc
        (p:O) ^ ((4:O)/5)/(64*log (p:O)) =((p:O) ^ ((4:O)/5)/2)/(32*log (p:O)):=by ring
        _<=x ^ ((4:O)/5)/(32*log x):=zx (by positivity) gj (by positivity) (by linarith)
      have ek:=yv (Do (xg (AD.mpr hp.pos) _)
       (mul_pos (by norm_num) (yS (by exact_mod_cast hp.one_lt)))) kp
      rwa [inv_div,ye,show ((p:O) ^ ((4:O)/5))⁻¹=(p:O) ^ (-(4:O)/5) by
       rw[show (-(4:O)/5)=-((4:O)/5) by ring,xu (by positivity)]] at ek
     have fX:64*log (p:O)*(p:O) ^ (-(1:O)/5)<=1/4:= by
      have da:(0:O)<p:=by{exact_mod_cast hp.pos};have d3:log (p:O)<=10*(p:O) ^ ((1:O)/10):=by{have h1:log (p:O)=10*log ((p:O) ^ ((1:O)/10)):=by{rw[Al da];ring};linarith [yu (xg da ((1:O)/10))]}
      have nK:2560<=(p:O) ^ ((1:O)/10):= by
       have hN32':(32:O)<=(N:O):=by{exact_mod_cast iq};have pf:(N:O) ^ (25:ℕ)<=(p:O):=by exact_mod_cast dF.le
       calc
        (2560:O)<=(32:O) ^ ((5:O)/2):=by{have:(2560:O) ^ 2<=((32:O) ^ ((5:O)/2)) ^ 2:=by{rw[<-w6 ((32:O) ^ ((5:O)/2)) 2,<-xi (by norm_num)];norm_num};nlinarith [xg (by norm_num:(0:O)<32) ((5:O)/2)]}
        _<=(N:O) ^ ((5:O)/2):=x3 (by norm_num) hN32' (by norm_num)
        _=((N:O) ^ (25:ℕ)) ^ ((1:O)/10):=by{rw[<-w6 (N:O) 25,<-xi cS.le];norm_num}
        _<=(p:O) ^ ((1:O)/10):=x3 (by positivity) pf (by norm_num)
      have gB:log (p:O)*(p:O) ^ (-(1:O)/5)<=10*(p:O) ^ (-(1:O)/10):= by
       calc
        log (p:O)*(p:O) ^ (-(1:O)/5) <=(10*(p:O) ^ ((1:O)/10))*(p:O) ^ (-(1:O)/5):=by gcongr
        _=10*((p:O) ^ ((1:O)/10)*(p:O) ^ (-(1:O)/5)):=by ring
        _=10*(p:O) ^ (-(1:O)/10):=by rw[<-xd da];norm_num
      have px:(p:O) ^ (-(1:O)/10)<=(2560:O)⁻¹:=by{rw[show (-(1:O)/10)=-((1:O)/10) by{ring},xu da.le];exact yv (by norm_num) nK};linarith
     have ⟨fG,_⟩:=bk cJ (not_lt.mp cN) hin'
     have iE:1<=(p:O) ^ ((3:O)/5)*(N:O) ^ (-(30:ℕ):ℤ)*r ^ (-(15:O)):= by
      have h1:=xn hr fG (by norm_num:-(15:O)<=0);rw[am cJ hp.pos,ag,if_neg hp.ne_zero] at h1;have da:(0:O)<p:=by{exact_mod_cast hp.pos};have dg:=mul_le_mul_of_nonneg_left h1 (w7 da.le ((3:O)/5));have n8:(p:O) ^ ((3:O)/5)*(p:O) ^ (-(3:O)/5)=1:=by{rw[<-xd da];norm_num}
      have:(p:O) ^ ((3:O)/5)*((N:O) ^ (30:ℕ)*(p:O) ^ (-(3:O)/5))=(N:O) ^ (30:ℕ):= by
       calc
        _=(N:O) ^ (30:ℕ)*((p:O) ^ ((3:O)/5)*(p:O) ^ (-(3:O)/5)):=by ring
        _=_:=by rw[n8,yK]
      rw[this] at dg
      rw[show (N:O) ^ (-(30:ℕ):ℤ)=((N:O) ^ (30:ℕ))⁻¹ by rw[Bs,Ac]]
      have j5:0<(N:O) ^ (30:ℕ):=by positivity
      calc
       (1:O)=((N:O) ^ (30:ℕ))⁻¹ * (N:O) ^ (30:ℕ):=(Bi j5.ne').symm
       _<=((N:O) ^ (30:ℕ))⁻¹ * ((p:O) ^ ((3:O)/5)*r ^ (-(15:O))):=by gcongr
       _=_:=by ring
     calc
      ((aC N r).card:O)⁻¹ <=64*log (p:O)*(p:O) ^ (-(4:O)/5):=fg
      _<=64*log (p:O)*(p:O) ^ (-(4:O)/5) *
        ((p:O) ^ ((3:O)/5)*(N:O) ^ (-(30:ℕ):ℤ)*r ^ (-(15:O))):=
       Eb (by positivity) iE
      _=(64*log (p:O)*(p:O) ^ (-(1:O)/5)) *
        ((N:O) ^ (-(30:ℕ):ℤ)*r ^ (-(15:O))):= by
       have da:(0:O)<p:=by{exact_mod_cast hp.pos};have:(p:O) ^ (-(4:O)/5)*(p:O) ^ ((3:O)/5)=(p:O) ^ (-(1:O)/5):=by{rw[<-xd da];norm_num}
       calc
        _=(64*log (p:O)*((p:O) ^ (-(4:O)/5)*(p:O) ^ ((3:O)/5))) *((N:O) ^ (-(30:ℕ):ℤ)*r ^ (-(15:O))):=by ring
        _=_:=by rw[this]
      _<=(1/4:O)*(N:O) ^ (-(30:ℕ):ℤ)*r ^ (-(15:O)):=by{have:=xa fX (show 0<=(N:O) ^ (-(30:ℕ):ℤ)*r ^ (-(15:O)) by{positivity});linarith}
    {simp[aj,cN,dT];positivity}
  have dD:∀p:ℕ,p.Prime->N ^ 25<p->
    Summable (fun n:ℕ=>|z n*aj N (aa N n) p|):=fun p hp dF=>by
   refine (hz.2.mul_left ((1/4:O)*(N:O) ^ (-(30:ℕ):ℤ)*(N:O) ^ (30:ℕ))).of_nonneg_of_le
    (fun _=>w3 _) fun n=>?_
   by_cases cL:n=0;{subst cL;simp[hz.1]};{have cR:1<=n:=xb cL;rw[xt,xm (ao _ _ _)];have h1:=dy p hp dF (aa N n) (ar cJ cR);rw[am cJ cR] at h1;have:=mul_le_mul_of_nonneg_left h1 (w3 (z n));linarith}
  have ez:∀p:ℕ,p.Prime->N ^ 25<p->
    IntegrableOn (fun r:O=>|af N z r*aj N r p|) (Ioi 0) volume:=fun p hp dF=>by
   refine (c1.const_mul ((1/4:O)*(N:O) ^ (-(30:ℕ):ℤ))).mono'
    (continuous_abs.comp_aestronglyMeasurable (cU.aestronglyMeasurable.mul (by
     have cK:(fun r=>if 0<r then aj N r p else 0)=ᵐ[volume.restrict (Ioi 0)] fun r=>aj N r p:=by{filter_upwards [w5 wW] with r hr;exact if_pos hr}
     exact (a8 N p).aestronglyMeasurable.congr cK))) ?_
   filter_upwards [w5 wW] with r hr;rw[xs (w3 _),xt,xm (ao _ _ _)];have h1:=dy p hp dF r hr;have:=mul_le_mul_of_nonneg_left h1 (w3 (af N z r));linarith
  have ri:∀p:ℕ,p.Prime->|aQ N z p|<=(1/2:O)*ab z:= by
   intro p hp;by_cases dF:N ^ 25<p
   ·
    simp only[aQ,hp,dF,Cd,AO]
    have h1:|∑' n:ℕ,z n*aj N (aa N n) p|<=(1/4:O)*ab z:= by
     have hs:=dD p hp dF;have fa:Summable (fun n:ℕ=>‖z n*aj N (aa N n) p‖):=hs.congr fun n=>(w9 _).symm;have gY:|∑' n:ℕ,z n*aj N (aa N n) p|<=∑' n:ℕ,|z n*aj N (aa N n) p|:=by{have h:=xZ fa;simpa only[w9] using h}
     refine gY.trans ?_
     calc
      ∑' n:ℕ,|z n*aj N (aa N n) p| <=∑' n:ℕ,(1/4:O)*(|z n| * ag n):=
       hs.tsum_le_tsum (fun n=>by
        by_cases cL:n=0;{subst cL;simp[hz.1]}
        ·
         have cR:1<=n:=xb cL;rw[xt,xm (ao _ _ _)];have hw:=dy p hp dF (aa N n) (ar cJ cR)
         rw[am cJ cR,show (N:O) ^ (-(30:ℕ):ℤ)=((N:O) ^ (30:ℕ))⁻¹ by rw[Bs,Ac]] at hw
         have j5:(N:O) ^ (30:ℕ)≠0:=by positivity
         have hw':aj N (aa N n) p<=(1/4:O)*ag n:= by
          refine hw.trans_eq ?_;field_simp [j5]
         have:=mul_le_mul_of_nonneg_left hw' (w3 (z n));linarith) (hz.2.mul_left _)
      _=(1/4:O)*ab z:=tsum_mul_left
    have h2:|∫ r in Ioi (0:O),af N z r*aj N r p|<=(1/252:O)*ab z:= by
     calc
      |∫ r in Ioi (0:O),af N z r*aj N r p| <=∫ r in Ioi (0:O),|af N z r*aj N r p|:= by
       simpa[w9] using norm_integral_le_integral_norm
        (μ:=volume.restrict (Ioi 0)) (fun r=>af N z r*aj N r p)
      _<=∫ r in Ioi (0:O),((1/4:O)*(N:O) ^ (-(30:ℕ):ℤ)) *
        (r ^ (-(15:O)) * |af N z r|):= by
       refine xO (ez p hp dF) (c1.const_mul _) wW fun r hr=>?_
       rw[xt,xm (ao _ _ _)];have:=mul_le_mul_of_nonneg_left (dy p hp dF r hr) (w3 (af N z r));linarith
      _=((1/4:O)*(N:O) ^ (-(30:ℕ):ℤ)) * ∫ r in Ioi (0:O),r ^ (-(15:O)) * |af N z r|:=integral_const_mul _ _
      _<=((1/4:O)*(N:O) ^ (-(30:ℕ):ℤ))*((1/63:O)*(N:O) ^ (30:ℕ)*ab z):=by gcongr
      _=(1/252:O)*ab z:= by
       rw[show (N:O) ^ (-(30:ℕ):ℤ)=((N:O) ^ (30:ℕ))⁻¹ by rw[Bs,Ac]]
       field_simp [show (N:O) ^ (30:ℕ)≠0 by positivity];ring
    have fe:|-(∑' n,z n*aj N (aa N n) p) - ∫ r in Ioi (0:O),af N z r*aj N r p|<=
      |∑' n,z n*aj N (aa N n) p|+|∫ r in Ioi (0:O),af N z r*aj N r p|:= by
     calc
      _<=|-(∑' n,z n*aj N (aa N n) p)|+_:=BY _ _
      _=_:=by rw[Aa]
    linarith [fe,h1,h2,aw z]
   {simp only[aQ,dF,and_false,zp,abs_zero];exact w4 (by norm_num) (aw z)}
  have dL:aD (aQ N z)/\
    ab (aQ N z)<=(∑' n:ℕ,if (N:O)⁻¹<=aa N n then |z n| * ag n else 0)+(1/63:O)*ab z:= by
   have pa:Summable (fun n:ℕ=>if (N:O)⁻¹<=aa N n then |z n| * ag n else 0):=
    hz.2.of_nonneg_of_le (fun _=>by split_ifs;exact w4 (w3 _) (ad _);exact le_rfl)
     (fun _=>by split_ifs;exact le_rfl;exact w4 (w3 _) (ad _))
   have c3:∀S:Finset ℕ,∑p∈S,|aQ N z p| * ag p<=
     (∑' n:ℕ,if (N:O)⁻¹<=aa N n then |z n| * ag n else 0)+(1/63:O)*ab z:= by
    intro S;set Sf:=S.filter (fun p=>p.Prime/\N ^ 25<p);have c5:∑p∈S,|aQ N z p| * ag p=∑p∈Sf,|aQ N z p| * ag p:=by{rw[<-At (CE (fun p:ℕ=>p.Prime/\N ^ 25<p) S)];intro p hp dd;simp[aQ,show ¬ (p.Prime/\N ^ 25<p) from fun h=>dd (xe.mpr ⟨hp,h⟩)]};rw[c5]
    have di:∑p∈Sf,|aQ N z p| * ag p<=
      (∑p∈Sf,(∑' n:ℕ,|z n| * aj N (aa N n) p)*ag p)+
      (∑p∈Sf,(∫ r in Ioi (0:O),|af N z r| * aj N r p)*ag p):= by
     rw[<-yB]
     refine yb fun p hp=>?_
     have ⟨cQ,dF⟩:=(xe.mp hp).2
     rw[<-BF];refine xa ?_ (ad p)
     simp only[aQ,cQ,dF,Cd,AO]
     have h1:|∑' n:ℕ,z n*aj N (aa N n) p|<=∑' n:ℕ,|z n| * aj N (aa N n) p:= by
      have fa:Summable (fun n:ℕ=>‖z n*aj N (aa N n) p‖):=(dD p cQ dF).congr fun n=>(w9 _).symm;have h:=xZ fa;simp only[w9] at h
      refine h.trans_eq (xD fun n=>by rw[xt,xm (ao _ _ _)])
     have h2:|∫ r in Ioi (0:O),af N z r*aj N r p|<=
       ∫ r in Ioi (0:O),|af N z r| * aj N r p:= by
      have:=norm_integral_le_integral_norm (μ:=volume.restrict (Ioi 0))
       (fun r=>af N z r*aj N r p)
      simp only[w9] at this
      refine this.trans_eq (integral_congr_ae (xc fun r=>by
       dsimp only;rw[xt,xm (ao _ _ _)]))
     calc
      _<=|-(∑' n,z n*aj N (aa N n) p)|+_:=BY _ _
      _=_:=by rw[Aa]
      _<=_:=xL h1 h2
    have fv:∑p∈Sf,(∑' n:ℕ,|z n| * aj N (aa N n) p)*ag p<=
      ∑' n:ℕ,if (N:O)⁻¹<=aa N n then |z n| * ag n else 0:= by
     simp_rw[<-Av]
     rw[<-Summable.tsum_finsetSum (fun p hp=>by
      have ⟨cQ,dF⟩:=(xe.mp hp).2
      exact ((dD p cQ dF).congr fun n=>by rw[xt,xm (ao _ _ _)]).mul_right _)]
     refine (D2 fun p hp=>by
      have ⟨cQ,dF⟩:=(xe.mp hp).2
      exact ((dD p cQ dF).congr fun n=>by rw[xt,xm (ao _ _ _)]).mul_right _).tsum_le_tsum
      (fun n=>?_) pa
     by_cases cL:n=0;{subst cL;simp[hz.1]}
     ·
      have cR:1<=n:=xb cL;have dE:=ar cJ cR;by_cases cN:aa N n<(N:O)⁻¹
      {simp[aj,cN,not_le.mpr cN]}
      ·
       rw[if_pos (not_lt.mp cN)]
       calc
        ∑p∈Sf,|z n| * aj N (aa N n) p*ag p =|z n| *∑p∈Sf,aj N (aa N n) p*ag p:= by
         rw[yX];refine xv rfl fun _ _=>by ring
        _<=|z n| * ((N:O) ^ (-(30:ℕ):ℤ)*(aa N n) ^ (-(15:O))):=mul_le_mul_of_nonneg_left (ec (aa N n) dE S) (w3 _)
        _=|z n| * ag n:= by
         rw[am cJ cR,show (N:O) ^ (-(30:ℕ):ℤ)=((N:O) ^ (30:ℕ))⁻¹ by rw[Bs,Ac]]
         congr 1;field_simp [show (N:O) ^ (30:ℕ)≠0 by positivity]
    have p8:∑p∈Sf,(∫ r in Ioi (0:O),|af N z r| * aj N r p)*ag p<=
      (1/63:O)*ab z:= by
     have f6:∀p∈Sf,
       IntegrableOn (fun r:O=>|af N z r| * aj N r p*ag p) (Ioi 0) volume:=fun p hp=>by
      have ⟨cQ,dF⟩:=(xe.mp hp).2
      exact ((ez p cQ dF).congr_fun (fun r _=>by rw[xt,xm (ao _ _ _)])
       wW).mul_const _
     simp_rw[<-Ad];rw[<-CI Sf f6]
     have pF:∫ r in Ioi (0:O),∑p∈Sf,|af N z r| * aj N r p*ag p<=
       ∫ r in Ioi (0:O),(N:O) ^ (-(30:ℕ):ℤ)*(r ^ (-(15:O)) * |af N z r|):= by
      refine xO (Cl Sf f6)
       (c1.const_mul ((N:O) ^ (-(30:ℕ):ℤ))) wW fun r hr=>?_
      calc
       ∑p∈Sf,|af N z r| * aj N r p*ag p =|af N z r| *∑p∈Sf,aj N r p*ag p:=by{rw[yX];refine xv rfl fun _ _=>xW _ _ _}
       _<=|af N z r| * ((N:O) ^ (-(30:ℕ):ℤ)*r ^ (-(15:O))):=mul_le_mul_of_nonneg_left (ec r hr S) (w3 _)
       _=(N:O) ^ (-(30:ℕ):ℤ)*(r ^ (-(15:O)) * |af N z r|):=by rw[zF |af N z r|,xW]
     calc
      ∫ r in Ioi (0:O),∑p∈Sf,|af N z r| * aj N r p*ag p <=∫ r in Ioi (0:O),(N:O) ^ (-(30:ℕ):ℤ)*(r ^ (-(15:O)) * |af N z r|):=pF
      _=(N:O) ^ (-(30:ℕ):ℤ) * ∫ r in Ioi (0:O),r ^ (-(15:O)) * |af N z r|:=integral_const_mul _ _
      _<=(N:O) ^ (-(30:ℕ):ℤ)*((1/63:O)*(N:O) ^ (30:ℕ)*ab z):=mul_le_mul_of_nonneg_left eE (zpow_nonneg cS.le _)
      _=(1/63:O)*ab z:= by
       rw[show (N:O) ^ (-(30:ℕ):ℤ)=((N:O) ^ (30:ℕ))⁻¹ by rw[Bs,Ac]]
       field_simp [show (N:O) ^ (30:ℕ)≠0 by positivity]
    exact di.trans (xL fv p8)
   have hs:=yg (fun _=>w4 (w3 _) (ad _)) c3;exact ⟨⟨by simp[aQ],hs⟩,hs.tsum_le_of_sum_le c3⟩
  have jX:ab (aQ N z)<=(64/63:O)*ab z:= by
   have oA:(∑' n:ℕ,if (N:O)⁻¹<=aa N n then |z n| * ag n else 0)<=ab z:=
    (hz.2.of_nonneg_of_le (fun _=>by split_ifs;exact w4 (w3 _) (ad _);exact le_rfl)
     (fun _=>by split_ifs;exact le_rfl;exact w4 (w3 _) (ad _))).tsum_le_tsum
     (fun _=>by split_ifs;exact le_rfl;exact w4 (w3 _) (ad _)) hz.2
   linarith [dL.2,oA]
  have kE:∀t:O,0<t->
    (∑' n:ℕ,(z n+aQ N z n)*exp (-pi*t*(aa N n) ^ 2))=t ^ (-(25:O)/2) *(∑' n:ℕ,(z n+aQ N z n)*exp (-pi*t⁻¹ * (aa N n) ^ 2)):= by
   let G:O->O->O:=fun t r=>exp (-pi*t*r ^ 2);let H:O->O->O:=fun t r=>G t r -∑' p:ℕ,aj N r p*G t (aa N p)
   have f3:∀t:O,0<t->∀r:O,0<r->
     ∫ s in Ioi (0:O),ac N r s*G t s=t ^ (-(25:O)/2)*H t⁻¹ r:= by
    intro t ht r hr
    have kP:∀u:O,∫ s in Ioi (0:O),aZ*s ^ 24*J (u*s)*G t s=
      t ^ (-(25:O)/2)*G t⁻¹ u:=fun u=>by
     have hg:=b6 (r:=u) ht;simp only[G];exact hg.trans (by congr 2;ring)
    have ft:∀u:O,IntegrableOn (fun s:O=>aZ*s ^ 24*J (u*s)*G t s) (Ioi 0) volume:=fun u=>by
     refine ((aX (k:=24) ht).const_mul aZ).mono'
      (((((wX.mul (xN 24)).mul
       ((show Differentiable O J from fun v=>(bv v).differentiableAt).continuous.comp
        (wX.mul x4))).mul
       (xR.comp (wX.mul (xN 2)))).aestronglyMeasurable)) ?_
     filter_upwards [w5 wW] with s hs;rw[w9,xt,xt,xw (mul_pos bb (Ao hs 24)),xw (xf _)]
     calc
      aZ*s ^ 24 * |J (u*s)| * G t s<=aZ*s ^ 24*1*G t s:=
       xa
        (mul_le_mul_of_nonneg_left (cw _) (w4 bb.le (yR hs.le 24)))
        (xf _).le
      _=aZ*(s ^ 24*G t s):=by ring
    by_cases cN:r<(N:O)⁻¹
    ·
     have gQ:∀s∈Ioi (0:O),ac N r s*G t s=aZ*s ^ 24*J (r*s)*G t s:=fun s hs=>by simp[ac,hr,show 0<s from hs,br hr.le,cN]
     rw[xA wW gQ,kP r];simp[H,aj,cN]
    ·
     push Not at cN
     have gQ:∀s∈Ioi (0:O),ac N r s*G t s=
       aZ*s ^ 24*J (r*s)*G t s -
       ((aC N r).card:O)⁻¹ *∑p∈aC N r,aZ*s ^ 24*J (aa N p*s)*G t s:= by
      intro s hs;simp only[ac,hr,show 0<s from hs,Cd,AO,br hr.le,not_lt.mpr cN,zp];rw[BW,DZ,yX,yX,Bn]
      congr 1;rw[yX];exact xv rfl fun _ _=>by ring
     rw[xA wW gQ,
      integral_sub (ft r) ((Cl _ fun p _=>ft (aa N p)).const_mul _),
      integral_const_mul,CI _ (fun p _=>ft (aa N p)),
      kP r]
     simp_rw[kP,<-yX]
     have oj:∑' p:ℕ,aj N r p*G t⁻¹ (aa N p)=
       ((aC N r).card:O)⁻¹ *∑p∈aC N r,G t⁻¹ (aa N p):= by
      rw[zW (s:=aC N r) fun p hp=>by
       simp[aj,not_lt.mpr cN,hp]]
      rw[yX]
      exact xv rfl fun p hp=>by simp[aj,not_lt.mpr cN,hp]
     simp only[H,oj];ring
   let B:O->O:=fun t=>(∑' n:ℕ,z n*H t (aa N n))+∫ r in Ioi (0:O),af N z r*H t r
   have jR:∀t:O,0<t->
     (∑' n:ℕ,(z n+aQ N z n)*G t (aa N n))=B t+t ^ (-(25:O)/2)*B t⁻¹:= by
    intro t ht;obtain ⟨C_t,g4,dW⟩:=aV ht
    have gX:IntegrableOn (fun s:O=>af N z s*G t s) (Ioi 0) volume:= by
     refine (c1.const_mul C_t).mono'
      (cU.mul (xR.comp (wX.mul (xN 2))).measurable).aestronglyMeasurable ?_
     filter_upwards [w5 wW] with s hs;rw[w9,xt,xw (xf _)]
     calc
      |af N z s| * G t s<=|af N z s| * (C_t*s ^ (-(15:O))):=mul_le_mul_of_nonneg_left (dW s hs) (w3 _)
      _=C_t*(s ^ (-(15:O)) * |af N z s|):=by ring
    have q3:∫ s in Ioi (0:O),af N z s*G t s=-t ^ (-(25:O)/2)*B t⁻¹:= by
     have h1:∫ s in Ioi (0:O),af N z s*G t s=
       -(∫ s in Ioi (0:O),bl N z s*G t s) -
       (∫ s in Ioi (0:O),bw N (af N z) s*G t s):= by
      have iy:IntegrableOn (fun s:O=>bl N z s*G t s) (Ioi 0) volume:= by
       have u6:IntegrableOn (fun s:O=>s ^ (-(15:O)) * |bl N z s|) (Ioi 0) volume:=(c7 0).2.1
       refine (u6.const_mul C_t).mono'
        (eY.mul (xR.comp (wX.mul (xN 2))).measurable).aestronglyMeasurable ?_
       filter_upwards [w5 wW] with s hs;rw[w9,xt,xw (xf _)];have:=mul_le_mul_of_nonneg_left (dW s hs) (w3 (bl N z s));linarith
      have kY:IntegrableOn (fun s:O=>bw N (af N z) s*G t s) (Ioi 0) volume:= by
       have ho:=dV (af N z) cU c1
       refine (ho.2.1.const_mul C_t).mono'
        (ho.1.mul (xR.comp (wX.mul (xN 2))).measurable).aestronglyMeasurable ?_
       filter_upwards [w5 wW] with s hs;rw[w9,xt,xw (xf _)];have:=mul_le_mul_of_nonneg_left (dW s hs) (w3 (bw N (af N z) s));linarith
      have pb:(fun s:O=>af N z s*G t s)=ᵐ[volume.restrict (Ioi 0)]
        fun s=>(-(bl N z s*G t s)) - bw N (af N z) s*G t s:= by
       filter_upwards [oU] with s hs;have hμ:af N z s=-bl N z s - bw N (af N z) s:=by{linarith};rw[hμ];ring
      rw[integral_congr_ae pb,
       integral_sub (f:=fun s=>-(bl N z s*G t s)) (g:=fun s=>bw N (af N z) s*G t s)
        iy.neg kY,
       integral_neg]
     have lS:∫ s in Ioi (0:O),bl N z s*G t s=
       t ^ (-(25:O)/2) *∑' n:ℕ,z n*H t⁻¹ (aa N n):= by
      have gb:HasSum (fun n:ℕ=>∫ s in Ioi (0:O),z n*ac N (aa N n) s*G t s)
        (∫ s in Ioi (0:O),bl N z s*G t s):= by
       refine hasSum_integral_of_dominated_convergence
        (μ:=volume.restrict (Ioi (0:O)))
        (bound:=fun n s=>C_t*(s ^ (-(15:O)) * |z n*ac N (aa N n) s|)) ?_ ?_ ?_ ?_ ?_
       ·
        intro n;exact ((xp.mul ((ax N).comp (xp.prodMk xk))).mul
         (xR.comp (wX.mul (xN 2))).measurable).aestronglyMeasurable
       {intro n;filter_upwards [w5 wW] with s hs;rw[w9,xt,xw (xf _)];have:=mul_le_mul_of_nonneg_left (dW s hs) (w3 (z n*ac N (aa N n) s));linarith}
       ·
        have hf:=zb (xy fun n=>an N (z n) (aa N n))
         (xr dq xo).ne
        filter_upwards [w5 wW,hf] with s hs c3
        exact ((xQ c3.ne).congr fun n=>
         yL (w4 (w7 hs.le _) (w3 _))).mul_left C_t
       ·
        refine ⟨(xy fun n=>xp.mul ((xk.pow_const _).mul
         (xp.mul (be N _)).abs)).aestronglyMeasurable,?_⟩
        rw[yd (by
         filter_upwards [w5 wW] with s hs
         exact yl fun n=>w4 g4.le (w4 (w7 hs.le _) (w3 _)))]
        have hf:=zb (xy fun n=>an N (z n) (aa N n))
         (xr dq xo).ne
        calc
         ∫⁻ s in Ioi (0:O),ofReal (∑' n,C_t*(s ^ (-(15:O)) * |z n*ac N (aa N n) s|)) =∫⁻ s in Ioi (0:O),ofReal C_t *
           ∑' n,ofReal (s ^ (-(15:O)) * |z n*ac N (aa N n) s|):= by
          refine lintegral_congr_ae ?_
          filter_upwards [w5 wW,hf] with s hs c3
          have fa:=(xQ c3.ne).congr fun n=>
           yL (w4 (w7 hs.le _) (w3 _))
          rw[tsum_mul_left,ofReal_mul g4.le,xq (fun _=>w4 (w7 hs.le _) (w3 _)) fa]
         _=ofReal C_t * ∫⁻ s in Ioi (0:O),
           ∑' n,ofReal (s ^ (-(15:O)) * |z n*ac N (aa N n) s|):=
          yy _ (xy fun n=>an N (z n) (aa N n))
         _ < ⊤:=ENNReal.mul_lt_top xo (xr dq xo)
       ·
        have hf:=zb (xy fun n=>an N (z n) (aa N n))
         (xr dq xo).ne
        filter_upwards [w5 wW,hf] with s hs c3;have lB:0<s ^ (-(15:O)):=xg hs _
        have fC:(∑' n:ℕ,ofReal |z n*ac N (aa N n) s|)≠⊤:= by
         have cK:ofReal (s ^ (-(15:O))) *∑' n,ofReal |z n*ac N (aa N n) s|=
           ∑' n,ofReal (s ^ (-(15:O)) * |z n*ac N (aa N n) s|):= by
          rw[<-xS];refine xD fun n=>(ofReal_mul lB.le).symm
         intro dJ;rw[dJ,y7 (z0.mpr lB).ne'] at cK;exact c3.ne cK.symm
        have hs':Summable (fun n=>z n*ac N (aa N n) s):=((xQ fC).congr fun n=>yL (w3 _)).of_norm;exact hs'.hasSum.mul_right (G t s)
      have rH:∀n:ℕ,∫ s in Ioi (0:O),z n*ac N (aa N n) s*G t s=
        t ^ (-(25:O)/2)*(z n*H t⁻¹ (aa N n)):=fun n=>by
       by_cases cL:n=0;{subst cL;simp[hz.1]}
       ·
        rw[show (fun s=>z n*ac N (aa N n) s*G t s)=
          fun s=>z n*(ac N (aa N n) s*G t s) by ext s;ring,
         integral_const_mul,f3 t ht (aa N n) (ar cJ (xb cL))];ring
      rw[<-gb.tsum_eq,xD rH,tsum_mul_left]
     have po:∫ s in Ioi (0:O),bw N (af N z) s*G t s=
       t ^ (-(25:O)/2) * ∫ r in Ioi (0:O),af N z r*H t⁻¹ r:= by
      have kn:Integrable (fun sr:O × O=>af N z sr.2*ac N sr.2 sr.1*G t sr.1)
        ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))):= by
       refine ⟨((((cU.comp yC).mul ((ax N).comp (yC.prodMk yt))).mul
        (((xR.comp (wX.mul (xN 2))).measurable).comp yt))).aestronglyMeasurable,?_⟩
       have qH:Measurable (fun sr:O × O=>
         ofReal (C_t*(sr.1 ^ (-(15:O)) * |af N z sr.2*ac N sr.2 sr.1|))):=
        (xp.mul ((yt.pow_const _).mul
         ((cU.comp yC).mul ((ax N).comp (yC.prodMk yt))).abs)).ennreal_ofReal
       have ni:∫⁻ sr:O × O,‖af N z sr.2*ac N sr.2 sr.1*G t sr.1‖ₑ
         ∂((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0)))<=
         ofReal (C_t*((1/64:O) * ∫ r in Ioi (0:O),r ^ (-(15:O)) * |af N z r|)):= by
        calc
         _<=∫⁻ sr:O × O,
          ofReal (C_t*(sr.1 ^ (-(15:O)) * |af N z sr.2*ac N sr.2 sr.1|))
          ∂((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))):= by
          refine ys ?_
          filter_upwards [Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst (w5 wW)] with sr hs;rw[AN,xt,xw (xf _)]
          refine yf ?_
          have:=mul_le_mul_of_nonneg_left (dW sr.1 hs) (w3 (af N z sr.2*ac N sr.2 sr.1));linarith
         _=∫⁻ s in Ioi (0:O),∫⁻ r in Ioi (0:O),
           ofReal (C_t*(s ^ (-(15:O)) * |af N z r*ac N r s|)):=
          lintegral_prod _ qH.aemeasurable
         _=ofReal C_t * ∫⁻ s in Ioi (0:O),∫⁻ r in Ioi (0:O),
           ofReal (s ^ (-(15:O)) * |af N z r*ac N r s|):= by
          have ss:Measurable (fun sr:O × O=>
            ofReal (sr.1 ^ (-(15:O)) * |af N z sr.2*ac N sr.2 sr.1|)):=
           ((yt.pow_const _).mul
            ((cU.comp yC).mul
             ((ax N).comp (yC.prodMk yt))).abs).ennreal_ofReal
          have de:(∫⁻ s in Ioi (0:O),∫⁻ r in Ioi (0:O),
            ofReal (C_t*(s ^ (-(15:O)) * |af N z r*ac N r s|)))=
            ∫⁻ s in Ioi (0:O),ofReal C_t * ∫⁻ r in Ioi (0:O),
            ofReal (s ^ (-(15:O)) * |af N z r*ac N r s|):= by
           refine AQ fun s=>?_
           have sL:Measurable (fun r:O=>
             ofReal (s ^ (-(15:O)) * |af N z r*ac N r s|)):=
            (xp.mul (cU.mul
             ((ax N).comp (xk.prodMk xp))).abs).ennreal_ofReal
           exact (AQ fun r=>ofReal_mul g4.le).trans
            (yy (μ:=volume.restrict (Ioi 0)) (ofReal C_t) sL)
          have pu:=yy (μ:=volume.restrict (Ioi 0)) (ofReal C_t)
           (f:=fun s:O=>∫⁻ r in Ioi (0:O),ofReal (s ^ (-(15:O)) * |af N z r*ac N r s|))
           (ss.lintegral_prod_right')
          exact de.trans pu
         _<=ofReal C_t*ofReal ((1/64:O) * ∫ r in Ioi (0:O),r ^ (-(15:O)) * |af N z r|):=mul_le_mul_of_nonneg_left (dV (af N z) cU c1).2.2.2 (by simp)
         _=_:=(ofReal_mul g4.le).symm
       exact xr ni xo
      have gb:=MeasureTheory.integral_integral_swap
       (f:=fun s r=>af N z r*ac N r s*G t s) kn
      have h1:∫ s in Ioi (0:O),bw N (af N z) s*G t s=
        ∫ s in Ioi (0:O),∫ r in Ioi (0:O),af N z r*ac N r s*G t s:= by
       refine integral_congr_ae (xc fun s=>by
        change (∫ r in Ioi (0:O),af N z r*ac N r s)*G t s=_
        exact (Ad _ _).symm)
      rw[h1,gb];rw[<-integral_const_mul]
      refine xA wW fun r hr=>?_
      rw[show (fun s=>af N z r*ac N r s*G t s)=
        fun s=>af N z r*(ac N r s*G t s) by ext s;ring,
       integral_const_mul,f3 t ht r hr];ring
     rw[h1,lS,po];simp only[B];ring
    have hΘ_eq:(∑' n:ℕ,(z n+aQ N z n)*G t (aa N n))=
      B t - ∫ r in Ioi (0:O),af N z r*G t r:= by
     have e4:∀r:O,0<r->
       (∑' p:ℕ,aj N r p*G t (aa N p))<=C_t*r ^ (-(15:O)):= by
      intro r hr;by_cases cN:r<(N:O)⁻¹
      {simp[aj,cN];positivity}
      ·
       push Not at cN;have cP:=dc r cN;have cX:(0:O)<((aC N r).card:O):=by exact_mod_cast CT.mpr cP
       rw[zW (s:=aC N r) fun p hp=>by
        simp[aj,not_lt.mpr cN,hp]]
       calc
        ∑p∈aC N r,aj N r p*G t (aa N p) <=∑_∈aC N r,((aC N r).card:O)⁻¹ * (C_t*r ^ (-(15:O))):= by
         refine yb fun p hp=>?_
         have dT:=(aP hr.le).mp hp;have ⟨fG,_⟩:=bk cJ cN dT;rw[aj,if_neg (not_lt.mpr cN),if_pos hp];gcongr
         exact (dW _ (x6 hr fG)).trans
          (mul_le_mul_of_nonneg_left (xn hr fG (by norm_num)) g4.le)
        _=C_t*r ^ (-(15:O)):=by rw[AB,zG];field_simp [cX.ne']
     have qi:Summable (fun n:ℕ=>z n*G t (aa N n)):=(hz.2.mul_left (C_t*(N:O) ^ (30:ℕ))).of_norm_bounded fun n=>by{by_cases cL:n=0;{subst cL;simp[hz.1]};{have cR:1<=n:=xb cL;rw[w9,xt,xw (xf _)];have:=mul_le_mul_of_nonneg_left (dW _ (ar cJ cR)) (w3 (z n));rw[am cJ cR] at this;linarith}};have tb:Summable (fun n:ℕ=>aQ N z n*G t (aa N n)):=(dL.1.2.mul_left (C_t*(N:O) ^ (30:ℕ))).of_norm_bounded fun n=>by{by_cases cL:n=0;{subst cL;simp[dL.1.1]};{have cR:1<=n:=xb cL;rw[w9,xt,xw (xf _)];have:=mul_le_mul_of_nonneg_left (dW _ (ar cJ cR)) (w3 (aQ N z n));rw[am cJ cR] at this;linarith}}
     have mS:∑' p:ℕ,(∑' n:ℕ,z n*aj N (aa N n) p)*G t (aa N p)=
       ∑' n:ℕ,z n *∑' p:ℕ,aj N (aa N n) p*G t (aa N p):= by
      have gB:Summable (fun np:ℕ × ℕ=>z np.1*(aj N (aa N np.1) np.2*G t (aa N np.2))):= by
       have nl:Summable (fun np:ℕ × ℕ=>|z np.1| * (aj N (aa N np.1) np.2*G t (aa N np.2))):= by
        refine yg (c:=C_t*(N:O) ^ (30:ℕ)*ab z)
         (fun np=>w4 (w3 _)
          (w4 (ao _ _ _) (xf _).le)) fun S=>?_
        set S1:=S.image Prod.fst;set S2:=S.image Prod.snd
        calc
         ∑np∈S,|z np.1| * (aj N (aa N np.1) np.2*G t (aa N np.2)) <=∑np∈S1 ×ˢ S2,|z np.1| * (aj N (aa N np.1) np.2*G t (aa N np.2)):=
          yr (fun np h=>Finset.mem_product.mpr
           ⟨BU _ h,BU _ h⟩)
           (fun _ _ _=>w4 (w3 _) (w4 (ao _ _ _) (xf _).le))
         _=∑n∈S1,|z n| *∑p∈S2,aj N (aa N n) p*G t (aa N p):=by{rw[Finset.sum_product];dsimp only;refine xv rfl fun n _=>(yX _ _ _).symm}
         _<=∑n∈S1,C_t*(N:O) ^ (30:ℕ)*(|z n| * ag n):= by
          refine yb fun n _=>?_
          by_cases cL:n=0;{subst cL;simp[hz.1]}
          ·
           have cR:1<=n:=xb cL;have dE:=ar cJ cR;have k6:Summable (fun p:ℕ=>aj N (aa N n) p*G t (aa N p)):=by{by_cases cN:aa N n<(N:O)⁻¹;{simp[aj,cN]};{exact xU (s:=aC N (aa N n)) fun p hp=>by{simp[aj,cN,hp]}}}
           have cZ:=(k6.sum_le_tsum S2 (fun _ _=>w4 (ao _ _ _) (xf _).le)).trans
            (e4 (aa N n) dE)
           rw[am cJ cR] at cZ;have:=mul_le_mul_of_nonneg_left cZ (w3 (z n));linarith
         _<=C_t*(N:O) ^ (30:ℕ)*ab z:=
          ((hz.2.mul_left _).sum_le_tsum S1 (fun _ _=>w4 (by positivity)
           (w4 (w3 _) (ad _)))).trans_eq tsum_mul_left
       exact nl.of_norm_bounded fun np=>by{rw[w9,xt,xt,xm (ao _ _ _),xw (xf _)]}
      have h1:(∑' p:ℕ,∑' n:ℕ,z n*(aj N (aa N n) p*G t (aa N p)))=
        ∑' n:ℕ,∑' p:ℕ,z n*(aj N (aa N n) p*G t (aa N p)):=
       Summable.tsum_comm (f:=fun n p=>z n*(aj N (aa N n) p*G t (aa N p))) gB
      simp_rw[<-Av,<-tsum_mul_left,xW] at h1 ⊢;exact h1
     have lM:∑' p:ℕ,(∫ r in Ioi (0:O),af N z r*aj N r p)*G t (aa N p)=
       ∫ r in Ioi (0:O),af N z r *∑' p:ℕ,aj N r p*G t (aa N p):= by
      have k6:HasSum (fun p:ℕ=>∫ r in Ioi (0:O),af N z r*aj N r p*G t (aa N p))
        (∫ r in Ioi (0:O),af N z r *∑' p:ℕ,aj N r p*G t (aa N p)):= by
       refine hasSum_integral_of_dominated_convergence
        (μ:=volume.restrict (Ioi (0:O)))
        (bound:=fun (p:ℕ) (r:O)=>|af N z r| * (aj N r p*G t (aa N p))) ?_ ?_ ?_ ?_ ?_
       {intro p;have cK:(fun r=>if 0<r then aj N r p else 0)=ᵐ[volume.restrict (Ioi 0)] fun r=>aj N r p:=by{filter_upwards [w5 wW] with r hr;exact if_pos hr};exact (cU.aestronglyMeasurable.mul ((a8 N p).aestronglyMeasurable.congr cK)).mul_const _};{intro p;exact xc fun r=>by{rw[w9,xt,xt,xm (ao _ _ _),xw (xf _),xW]}}
       ·
        filter_upwards [w5 wW] with r hr;by_cases cN:r<(N:O)⁻¹
        {simp[aj,cN]}
        ·
         exact (xU (s:=aC N r) fun p hp=>by
          simp[aj,cN,hp])
       ·
        refine (c1.const_mul C_t).mono' ?_ ?_
        ·
         refine (AEStronglyMeasurable.tsum fun p=>?_)
         have cK:(fun r=>if 0<r then aj N r p else 0)=ᵐ[volume.restrict (Ioi 0)] fun r=>aj N r p:=by{filter_upwards [w5 wW] with r hr;exact if_pos hr};exact (cU.abs.aestronglyMeasurable.mul (((a8 N p).aestronglyMeasurable.congr cK).mul_const _))
        ·
         filter_upwards [w5 wW] with r hr
         rw[xs (yl fun _=>w4 (w3 _)
          (w4 (ao _ _ _) (xf _).le)),tsum_mul_left]
         have:=mul_le_mul_of_nonneg_left (e4 r hr) (w3 (af N z r));linarith
       ·
        filter_upwards [w5 wW] with r hr;have hs:Summable (fun p:ℕ=>aj N r p*G t (aa N p)):=by{by_cases cN:r<(N:O)⁻¹;{simp[aj,cN]};{exact xU (s:=aC N r) fun p hp=>by{simp[aj,cN,hp]}}}
        exact (hs.hasSum.mul_left (af N z r)).congr_fun fun p=>by ring
      simpa only[Ad] using k6.tsum_eq
     have lh:Summable (fun p:ℕ=>(∑' n:ℕ,z n*aj N (aa N n) p)*G t (aa N p)):= by
      have kg:Summable (fun p:ℕ=>(∑' n:ℕ,|z n| * aj N (aa N n) p)*G t (aa N p)):= by
       refine yg (c:=C_t*(N:O) ^ (30:ℕ)*ab z)
        (fun _=>w4 (yl fun _=>
         w4 (w3 _) (ao _ _ _)) (xf _).le) fun S=>?_
       set Sf:=S.filter (fun p=>p.Prime/\N ^ 25<p)
       calc
        ∑p∈S,(∑' n:ℕ,|z n| * aj N (aa N n) p)*G t (aa N p) =∑p∈Sf,(∑' n:ℕ,|z n| * aj N (aa N n) p)*G t (aa N p):= by
         rw[<-At (CE (fun p:ℕ=>p.Prime/\N ^ 25<p) S)];intro p hp dd
         have d5:∀n,aj N (aa N n) p=0:=fun n=>by
          by_cases cQ:p.Prime
          ·
           exact a6 cJ _ (by
            have:¬ (N ^ 25<p):=fun h=>dd (xe.mpr ⟨hp,cQ,h⟩);omega)
          {have fL:p ∉ aC N (aa N n):=fun hm=>cQ (xe.mp hm).2.1;simp[aj,fL]}
         simp[d5]
        _<=C_t*(N:O) ^ (30:ℕ) *∑p∈Sf,(∑' n:ℕ,|z n| * aj N (aa N n) p)*ag p:= by
         rw[yX];refine yb fun p hp=>?_
         have cQ:=(xe.mp hp).2.1;have hG:=dW _ (ar cJ cQ.pos);rw[am cJ cQ.pos] at hG
         calc
          (∑' n:ℕ,|z n| * aj N (aa N n) p)*G t (aa N p) <=(∑' n:ℕ,|z n| * aj N (aa N n) p)*(C_t*((N:O) ^ (30:ℕ)*ag p)):=
           mul_le_mul_of_nonneg_left hG
            (yl fun n=>w4 (w3 _) (ao _ _ _))
          _=C_t*(N:O) ^ (30:ℕ)*((∑' n:ℕ,|z n| * aj N (aa N n) p)*ag p):=by ring
        _<=C_t*(N:O) ^ (30:ℕ)*ab z:= by
         gcongr;simp_rw[<-Av]
         rw[<-Summable.tsum_finsetSum (fun p hp=>by
          have ⟨cQ,dF⟩:=(xe.mp hp).2
          exact ((dD p cQ dF).congr fun n=>by rw[xt,xm (ao _ _ _)]).mul_right _)]
         refine (D2 fun p hp=>by
          have ⟨cQ,dF⟩:=(xe.mp hp).2
          exact ((dD p cQ dF).congr fun n=>by rw[xt,xm (ao _ _ _)]).mul_right _).tsum_le_tsum
          (fun n=>by
           by_cases cL:n=0;{subst cL;simp[hz.1]}
           ·
            have cR:1<=n:=xb cL
            calc
             ∑p∈Sf,|z n| * aj N (aa N n) p*ag p =|z n| *∑p∈Sf,aj N (aa N n) p*ag p:= by
              rw[yX];refine xv rfl fun _ _=>by ring
             _<=|z n| * ((N:O) ^ (-(30:ℕ):ℤ)*(aa N n) ^ (-(15:O))):=mul_le_mul_of_nonneg_left (ec (aa N n) (ar cJ cR) S) (w3 _)
             _=|z n| * ag n:= by
              rw[am cJ cR,show (N:O) ^ (-(30:ℕ):ℤ)=((N:O) ^ (30:ℕ))⁻¹ by rw[Bs,Ac]]
              congr 1;field_simp [show (N:O) ^ (30:ℕ)≠0 by positivity]) hz.2
      exact kg.of_norm_bounded fun p=>by
       by_cases hp:p.Prime/\N ^ 25<p
       ·
        rw[w9,xt,xw (xf _)]
        refine xa ?_ (xf _).le
        exact (by simpa only[w9] using xZ ((dD p hp.1 hp.2).congr fun n=>(w9 _).symm):
          |∑' n,z n*aj N (aa N n) p|<=∑' n,|z n*aj N (aa N n) p|).trans_eq
         (xD fun n=>by rw[xt,xm (ao _ _ _)])
       ·
        have d5:∀n,aj N (aa N n) p=0:=fun n=>by
         by_cases cQ:p.Prime
         ·
          exact a6 cJ _ (by
           have:¬ (N ^ 25<p):=fun h=>hp ⟨cQ,h⟩;omega)
         {have fL:p ∉ aC N (aa N n):=fun hm=>cQ (xe.mp hm).2.1;simp[aj,fL]}
        simp[d5]
     have jm:Summable (fun p:ℕ=>(∫ r in Ioi (0:O),af N z r*aj N r p)*G t (aa N p)):= by
      have kg:Summable (fun p:ℕ=>(∫ r in Ioi (0:O),|af N z r| * aj N r p)*G t (aa N p)):= by
       refine yg (c:=C_t*(N:O) ^ (30:ℕ)*((1/63:O)*ab z))
        (fun _=>w4
         (integral_nonneg fun _=>w4 (w3 _) (ao _ _ _)) (xf _).le) fun S=>?_
       set Sf:=S.filter (fun p=>p.Prime/\N ^ 25<p)
       calc
        ∑p∈S,(∫ r in Ioi (0:O),|af N z r| * aj N r p)*G t (aa N p) =∑p∈Sf,(∫ r in Ioi (0:O),|af N z r| * aj N r p)*G t (aa N p):= by
         rw[<-At (CE (fun p:ℕ=>p.Prime/\N ^ 25<p) S)];intro p hp dd
         have d5:∀r,aj N r p=0:=fun r=>by
          by_cases cQ:p.Prime
          ·
           exact a6 cJ _ (by
            have:¬ (N ^ 25<p):=fun h=>dd (xe.mpr ⟨hp,cQ,h⟩);omega)
          {have fL:p ∉ aC N r:=fun hm=>cQ (xe.mp hm).2.1;simp[aj,fL]}
         simp[d5]
        _<=C_t*(N:O) ^ (30:ℕ) *∑p∈Sf,(∫ r in Ioi (0:O),|af N z r| * aj N r p)*ag p:= by
         rw[yX];refine yb fun p hp=>?_
         have cQ:=(xe.mp hp).2.1;have hG:=dW _ (ar cJ cQ.pos);rw[am cJ cQ.pos] at hG
         calc
          (∫ r in Ioi (0:O),|af N z r| * aj N r p)*G t (aa N p) <=(∫ r in Ioi (0:O),|af N z r| * aj N r p)*(C_t*((N:O) ^ (30:ℕ)*ag p)):=
           mul_le_mul_of_nonneg_left hG
            (integral_nonneg fun r=>w4 (w3 _) (ao _ _ _))
          _=C_t*(N:O) ^ (30:ℕ)*((∫ r in Ioi (0:O),|af N z r| * aj N r p)*ag p):=by ring
        _<=C_t*(N:O) ^ (30:ℕ)*((1/63:O)*ab z):= by
         gcongr;simp_rw[<-Ad]
         rw[<-CI _ (fun p hp=>by
          have ⟨cQ,dF⟩:=(xe.mp hp).2
          exact ((ez p cQ dF).congr_fun (fun r _=>by rw[xt,xm (ao _ _ _)])
           wW).mul_const _)]
         calc
          ∫ r in Ioi (0:O),∑p∈Sf,|af N z r| * aj N r p*ag p <=∫ r in Ioi (0:O),(N:O) ^ (-(30:ℕ):ℤ)*(r ^ (-(15:O)) * |af N z r|):= by
           refine xO
            (Cl _ fun p hp=>by
             have ⟨cQ,dF⟩:=(xe.mp hp).2
             exact ((ez p cQ dF).congr_fun (fun r _=>by rw[xt,xm (ao _ _ _)])
              wW).mul_const _)
            (c1.const_mul _) wW fun r hr=>?_
           calc
            ∑p∈Sf,|af N z r| * aj N r p*ag p =|af N z r| *∑p∈Sf,aj N r p*ag p:= by
             rw[yX];refine xv rfl fun _ _=>by ring
            _<=|af N z r| * ((N:O) ^ (-(30:ℕ):ℤ)*r ^ (-(15:O))):=mul_le_mul_of_nonneg_left (ec r hr S) (w3 _)
            _=_:=by ring
          _=(N:O) ^ (-(30:ℕ):ℤ) * ∫ r in Ioi (0:O),r ^ (-(15:O)) * |af N z r|:=integral_const_mul _ _
          _<=(N:O) ^ (-(30:ℕ):ℤ)*((1/63:O)*(N:O) ^ (30:ℕ)*ab z):=mul_le_mul_of_nonneg_left eE (zpow_nonneg cS.le _)
          _=(1/63:O)*ab z:= by
           rw[show (N:O) ^ (-(30:ℕ):ℤ)=((N:O) ^ (30:ℕ))⁻¹ by rw[Bs,Ac]]
           field_simp [show (N:O) ^ (30:ℕ)≠0 by positivity]
      exact kg.of_norm_bounded fun p=>by
       by_cases hp:p.Prime/\N ^ 25<p
       ·
        rw[w9,xt,xw (xf _)]
        refine xa ?_ (xf _).le
        have:=norm_integral_le_integral_norm (μ:=volume.restrict (Ioi 0))
         (fun r=>af N z r*aj N r p)
        simp only[w9] at this
        exact this.trans_eq (integral_congr_ae (xc fun r=>by
         dsimp only;rw[xt,xm (ao _ _ _)]))
       ·
        have d5:∀r,aj N r p=0:=fun r=>by
         by_cases cQ:p.Prime
         ·
          exact a6 cJ _ (by
           have:¬ (N ^ 25<p):=fun h=>hp ⟨cQ,h⟩;omega)
         {have fL:p ∉ aC N r:=fun hm=>cQ (xe.mp hm).2.1;simp[aj,fL]}
        simp[d5]
     have lQ:∑' p:ℕ,aQ N z p*G t (aa N p)=
       -(∑' p:ℕ,(∑' n:ℕ,z n*aj N (aa N n) p)*G t (aa N p)) -
       (∑' p:ℕ,(∫ r in Ioi (0:O),af N z r*aj N r p)*G t (aa N p)):= by
      rw[<-tsum_neg,<-lh.neg.tsum_sub jm]
      refine xD fun p=>?_
      by_cases hp:p.Prime/\N ^ 25<p;{simp only[aQ,hp,Cd,AO];ring}
      ·
       have pv:∀n,aj N (aa N n) p=0:=fun n=>by
        by_cases cQ:p.Prime
        ·
         exact a6 cJ _ (by
          have:¬ (N ^ 25<p):=fun h=>hp ⟨cQ,h⟩;omega)
        {have fL:p ∉ aC N (aa N n):=fun hm=>cQ (xe.mp hm).2.1;simp[aj,fL]}
       have o8:∀r,aj N r p=0:=fun r=>by
        by_cases cQ:p.Prime
        ·
         exact a6 cJ _ (by
          have:¬ (N ^ 25<p):=fun h=>hp ⟨cQ,h⟩;omega)
        {have fL:p ∉ aC N r:=fun hm=>cQ (xe.mp hm).2.1;simp[aj,fL]}
       simp[aQ,hp,pv,o8]
     have kz:IntegrableOn (fun r:O=>af N z r*H t r) (Ioi 0) volume:= by
      refine (c1.const_mul (2*C_t)).mono' ?_ ?_
      ·
       have vz:Measurable (fun r:O=>if 0<r then∑' p:ℕ,aj N r p*G t (aa N p) else 0):= by
        have cK:(fun r=>if 0<r then∑' p,aj N r p*G t (aa N p) else 0)=
          fun r=>∑' p,(if 0<r then aj N r p else 0)*G t (aa N p):= by
         ext r;by_cases hr:0<r <;> simp[hr]
        rw[cK];exact xy fun p=>(a8 N p).mul xp
       have r5:(fun r=>af N z r*(G t r - if 0<r then∑' p,aj N r p*G t (aa N p) else 0))=ᵐ[volume.restrict (Ioi 0)]
         fun r=>af N z r*H t r:= by
        filter_upwards [w5 wW] with r hr;simp only[H,if_pos (show 0<r from hr)]
       exact (cU.mul ((xR.comp (wX.mul (xN 2))).measurable.sub vz)).aestronglyMeasurable.congr r5
      ·
       filter_upwards [w5 wW] with r hr;rw[w9,xt]
       have uS:|H t r|<=2*C_t*r ^ (-(15:O)):= by
        calc
         |H t r|<=|G t r|+|∑' p,aj N r p*G t (aa N p)|:=BY _ _
         _=G t r+∑' p,aj N r p*G t (aa N p):=by rw[xw (xf _),xm (yl fun _=>w4 (ao _ _ _) (xf _).le)]
         _<=C_t*r ^ (-(15:O))+C_t*r ^ (-(15:O)):=xL (dW r hr) (e4 r hr)
         _=_:=by ring
       have:=mul_le_mul_of_nonneg_left uS (w3 (af N z r));linarith
     have i0:Summable (fun n:ℕ=>z n *∑' p:ℕ,aj N (aa N n) p*G t (aa N p)):=(hz.2.mul_left (C_t*(N:O) ^ (30:ℕ))).of_norm_bounded fun n=>by{by_cases cL:n=0;{subst cL;simp[hz.1]};{have cR:1<=n:=xb cL;rw[w9,xt,xm (yl fun _=>w4 (ao _ _ _) (xf _).le)];have:=mul_le_mul_of_nonneg_left (e4 _ (ar cJ cR)) (w3 (z n));rw[am cJ cR] at this;linarith}}
     rw[show (fun n=>(z n+aQ N z n)*G t (aa N n))=
       fun n=>z n*G t (aa N n)+aQ N z n*G t (aa N n) by ext n;ring,
      qi.tsum_add tb,lQ,mS,lM]
     simp only[B,H]
     rw[show (fun n=>z n*(G t (aa N n) -∑' p,aj N (aa N n) p*G t (aa N p)))=
       fun n=>z n*G t (aa N n) - z n *∑' p,aj N (aa N n) p*G t (aa N p) by ext n;ring,
      qi.tsum_sub i0,
      show (fun r=>af N z r*(G t r -∑' p,aj N r p*G t (aa N p)))=fun r=>af N z r*G t r - af N z r *∑' p,aj N r p*G t (aa N p) by ext r;ring,
      integral_sub gX (by
       refine (gX.sub kz).congr (xc fun r=>by simp[H];ring))]
     ring
    rw[hΘ_eq,q3];ring
   intro t ht;have h1:=jR t ht;have h2:=jR t⁻¹ (Ba.mpr ht);rw[inv_inv] at h2;have ms:t ^ (-(25:O)/2)*(t⁻¹) ^ (-(25:O)/2)=1:=by rw[<-yp ht.le (Ba.mpr ht).le,B4 ht.ne',CF]
   have c5:B t+t ^ (-(25:O)/2)*B t⁻¹=
     t ^ (-(25:O)/2)*(B t⁻¹+(t⁻¹) ^ (-(25:O)/2)*B t):= by
    linear_combination -B t*ms
   exact h1.trans (c5.trans (xG (t ^ (-(25:O)/2) * ·) h2.symm))
  have hE:∫ r in Ioi (0:O),r ^ (-(15:O)) * |af N z r|<=
    (64/63:O)*C_K*(N:O) ^ (25:ℕ)*ab z:= by
   have o9:∀r:O,0<r->
     (∫ t in Ioi (0:O),t ^ (-(15:O)) * |ac N r t|)<=C_K*(N:O) ^ (-5:O)*r ^ (-(15:O)):= by
    intro r hr;have h:=(fd r hr).2
    calc
     ∫ t in Ioi (0:O),t ^ (-(15:O)) * |ac N r t| =r ^ (-(15:O))*(r ^ (15:O) * ∫ t in Ioi (0:O),t ^ (-(15:O)) * |ac N r t|):=by{rw[<-xW,<-xd hr];norm_num}
     _<=r ^ (-(15:O))*(C_K*(N:O) ^ (-5:O)):=by gcongr
     _=C_K*(N:O) ^ (-5:O)*r ^ (-(15:O)):=by ring
   have hW:(∫⁻ t in Ioi (0:O),∑' n:ℕ,
     ofReal (t ^ (-(15:O)) * |z n*ac N (aa N n) t|))<=
     ofReal (C_K*(N:O) ^ (25:ℕ)*ab z):= by
    rw[zj fun n=>(an N (z n) (aa N n)).aemeasurable]
    calc
     ∑' n:ℕ,∫⁻ t in Ioi (0:O),ofReal (t ^ (-(15:O)) * |z n*ac N (aa N n) t|) <=∑' n:ℕ,ofReal (C_K*(N:O) ^ (25:ℕ)*(|z n| * ag n)):= by
      refine zf fun n=>?_
      by_cases cL:n=0;{subst cL;simp[hz.1]}
      ·
       have cR:1<=n:=xb cL;have dE:=ar cJ cR
       have c5:(fun t:O=>ofReal (t ^ (-(15:O)) * |z n*ac N (aa N n) t|))=
         fun t=>ofReal |z n| * ofReal (t ^ (-(15:O)) * |ac N (aa N n) t|):= by
        ext t;rw[xt,<-ofReal_mul (w3 _)];congr 1;ring
       rw[c5,yy _ (aY N _),
        <-xh (fd _ dE).1
         (by
          filter_upwards [w5 wW] with t ht
          exact w4 (w7 ht.le _) (w3 _)),
        <-ofReal_mul (w3 _)]
       refine yf ?_
       have h:=mul_le_mul_of_nonneg_left (o9 _ dE) (w3 (z n));rw[am cJ cR] at h;have nT:(N:O) ^ (-5:O)*(N:O) ^ (30:ℕ)=(N:O) ^ (25:ℕ):=by{rw[<-w6 (N:O) 30,<-xd cS,<-w6 (N:O) 25];norm_num}
       calc
        |z n| * ∫ t in Ioi (0:O),t ^ (-(15:O)) * |ac N (aa N n) t| <=|z n| * (C_K*(N:O) ^ (-5:O)*((N:O) ^ (30:ℕ)*ag n)):=h
        _=C_K*((N:O) ^ (-5:O)*(N:O) ^ (30:ℕ))*(|z n| * ag n):=by ring
        _=C_K*(N:O) ^ (25:ℕ)*(|z n| * ag n):=by rw[nT]
     _=ofReal (C_K*(N:O) ^ (25:ℕ)*ab z):= by
      rw[<-xq
       (fun n=>w4 (by positivity) (w4 (w3 _) (ad _)))
       (hz.2.mul_left _),tsum_mul_left];rfl
   have sl:∫ t in Ioi (0:O),t ^ (-(15:O)) * |ai N z 0 t|<=
     C_K*(N:O) ^ (25:ℕ)*ab z:= by
    rw[<-yW (w4 (by positivity) (aw z)),
     xh (c7 0).2.1 (by
      filter_upwards [w5 wW] with t ht
      exact w4 (w7 ht.le _) (w3 _))]
    refine (ys ?_).trans hW
    have hf:=zb (xy fun n=>an N (z n) (aa N n))
     (xr hW xo).ne
    filter_upwards [w5 wW,hf] with t ht c3;have cO:0<t ^ (-(15:O)):=xg ht _
    have fC:(∑' n:ℕ,ofReal |z n*ac N (aa N n) t|)≠⊤:= by
     have cK:ofReal (t ^ (-(15:O))) *∑' n,ofReal |z n*ac N (aa N n) t|=
       ∑' n,ofReal (t ^ (-(15:O)) * |z n*ac N (aa N n) t|):= by
      rw[<-xS];exact xD fun n=>(ofReal_mul cO.le).symm
     intro dJ;rw[dJ,y7 (z0.mpr cO).ne'] at cK;exact c3.ne cK.symm
    have hs:Summable (fun n=>|z n*ac N (aa N n) t|):=(xQ fC).congr fun n=>yL (w3 _);have fa:Summable (fun n=>‖z n*ac N (aa N n) t‖):=hs.congr fun n=>(w9 _).symm;have gY:|ai N z 0 t|<=∑' n,|z n*ac N (aa N n) t|:=by{change |∑' n,z n*ac N (aa N n) t|<=_;have h:=xZ fa;simpa only[w9] using h};rw[ofReal_mul cO.le]
    calc
     ofReal (t ^ (-(15:O)))*ofReal |ai N z 0 t| <=ofReal (t ^ (-(15:O))) *∑' n,ofReal |z n*ac N (aa N n) t|:=
      mul_le_mul_of_nonneg_left ((yf gY).trans_eq
       (xq (fun _=>w3 _) hs)) (by simp)
     _=∑' n,ofReal (t ^ (-(15:O)) * |z n*ac N (aa N n) t|):=by{rw[<-xS];exact xD fun n=>(ofReal_mul cO.le).symm}
   have q1:∀k:ℕ,∫ r in Ioi (0:O),r ^ (-(15:O)) * |ai N z k r|<=
     (1/64:O) ^ k*(C_K*(N:O) ^ (25:ℕ)*ab z):= by
    intro k;induction k with
    | zero=>simpa using sl
    | succ m ih=>
     calc
      _<=(1/64:O) * ∫ r in Ioi (0:O),r ^ (-(15:O)) * |ai N z m r|:=(dV (ai N z m) (c7 m).1 (c7 m).2.1).2.2.1
      _<=(1/64:O)*((1/64:O) ^ m*(C_K*(N:O) ^ (25:ℕ)*ab z)):=by gcongr
      _=_:=by rw[pow_succ'];ring
   have m7:HasSum (fun k:ℕ=>(1/64:O) ^ k*(C_K*(N:O) ^ (25:ℕ)*ab z))
     ((64/63:O)*C_K*(N:O) ^ (25:ℕ)*ab z):= by
    have hg:=(zl (by norm_num) (by norm_num:(1/64:O)<1)).mul_right
     (C_K*(N:O) ^ (25:ℕ)*ab z)
    have oM:(1 - (64:O)⁻¹)⁻¹=64/63:=by{norm_num};simpa only[Cv,oM,xW] using hg
   have jE:∫⁻ t in Ioi (0:O),∑' k:ℕ,ofReal (t ^ (-(15:O)) * |ai N z k t|)<=
     ofReal ((64/63:O)*C_K*(N:O) ^ (25:ℕ)*ab z):= by
    have gN:∀k:ℕ,Measurable (fun t:O=>ofReal (t ^ (-(15:O)) * |ai N z k t|)):=fun k=>((xk.pow_const _).mul (c7 k).1.abs).ennreal_ofReal;rw[zj fun k=>(gN k).aemeasurable]
    calc
     ∑' k:ℕ,∫⁻ t in Ioi (0:O),ofReal (t ^ (-(15:O)) * |ai N z k t|) <=∑' k:ℕ,ofReal ((1/64:O) ^ k*(C_K*(N:O) ^ (25:ℕ)*ab z)):=
      zf fun k=>by
       rw[<-xh (c7 k).2.1 (by
        filter_upwards [w5 wW] with t ht
        exact w4 (w7 ht.le _) (w3 _))]
       exact yf (q1 k)
     _=_:= by
      rw[<-xq (fun k=>w4 (by positivity)
       (w4 (by positivity) (aw z))) m7.summable,m7.tsum_eq]
   rw[<-yW (w4 (by positivity) (aw z)),
    xh c1 (by
     filter_upwards [w5 wW] with t ht
     exact w4 (w7 ht.le _) (w3 _))]
   have eV:∀ᵐ t ∂(volume.restrict (Ioi (0:O))),
     (∑' k:ℕ,ofReal (t ^ (-(15:O)) * |ai N z k t|)) < ⊤:=
    zb (xy fun k=>((xk.pow_const _).mul (c7 k).1.abs).ennreal_ofReal)
     (xr jE xo).ne
   refine (ys ?_).trans jE
   filter_upwards [w5 wW,eV] with t ht c3;have cO:0<t ^ (-(15:O)):=xg ht _
   have eB:(∑' k:ℕ,ofReal |ai N z k t|)≠⊤:= by
    have cK:ofReal (t ^ (-(15:O))) *∑' k,ofReal |ai N z k t|=
      ∑' k,ofReal (t ^ (-(15:O)) * |ai N z k t|):= by
     rw[<-xS];exact xD fun k=>(ofReal_mul cO.le).symm
    intro dJ;rw[dJ,y7 (z0.mpr cO).ne'] at cK;exact c3.ne cK.symm
   have hs:Summable (fun k=>|ai N z k t|):=(xQ eB).congr fun k=>yL (w3 _)
   have hs':Summable (fun k=>‖(-1:O) ^ (k+1)*ai N z k t‖):=hs.congr fun k=>by simp[w9]
   have cZ:=xZ hs';simp only[w9,xt,CP,Aa,CQ,Cu,ya] at cZ;rw[ofReal_mul cO.le]
   calc
    ofReal (t ^ (-(15:O)))*ofReal |af N z t| <=ofReal (t ^ (-(15:O))) *∑' k,ofReal |ai N z k t|:=
     mul_le_mul_of_nonneg_left ((yf cZ).trans_eq
      (xq (fun _=>w3 _) hs)) (by simp)
    _=∑' k,ofReal (t ^ (-(15:O)) * |ai N z k t|):=by{rw[<-xS];exact xD fun k=>(ofReal_mul cO.le).symm}
  exact ⟨cU,c1,hE,eE,dL.1,dL.2,jX,ri,oK,kE⟩
theorem bA {X0:O} (jb:16<=X0)
  (dU:∀x:O,X0<=x->
   x ^ ((4:O)/5)/(32*log x)<=
    (((Icc 1 ⌊x+x ^ ((4:O)/5)⌋₊).filter
     (fun p:ℕ=>p.Prime/\x<(p:O))).card:O)):
  ∃(C_mu:O) (N0:ℕ),0<C_mu/\40<=N0/\∀(N:ℕ),N0<=N->
   ∃(spc:Finset ℕ) (v u:ℕ->O),
    let c:ℕ->O:=fun n=>v n+u n;let a:ℕ->O:=aG c;let z:ℕ->O:=fun n=>aU n+v n+aF c n
    spc.card=N ^ 9/\
    (∀p∈spc,p.Prime/\((N ^ 16:ℕ):O)<(p:O)/\
     (p:O)<=((N ^ 16:ℕ):O)+((N ^ 16:ℕ):O) ^ ((4:O)/5))/\
    (∀n,v n=if n∈spc then -1 else 0)/\
    aD v/\ab v<=1/40/\
    aD u/\ab u<=1/10/\(∀n,¬ (n.Prime/\N ^ 25<n)->u n=0)/\
    aD c/\ab c<=1/8/\(∀n,¬ n.Prime->c n=0)/\(∀p:ℕ,p.Prime->|c p|<=1)/\
    aD a/\aD z/\ab z<=2/\
    (∀n,a n=z n+aQ N z n)/\
    a 1=1/\(∀p:ℕ,p.Prime->a p=c p)/\
    (∀t:O,0<t->(∑' n:ℕ,a n*exp (-pi*t*(aa N n) ^ 2))=t ^ (-(25:O)/2) *(∑' n:ℕ,a n*exp (-pi*t⁻¹ * (aa N n) ^ 2)))/\
    (∀r:O,(N:O)⁻¹<=r->(aC N r).Nonempty)/\
    Measurable (af N z)/\
    IntegrableOn (fun r:O=>r ^ (-(15:O)) * |af N z r|) (Ioi 0) volume/\
    (∫ r in Ioi (0:O),r ^ (-(15:O)) * |af N z r|)<=C_mu*(N:O) ^ (25:ℕ)*ab z:= by
 obtain ⟨C_mu,N1,iz,uz,u0⟩:=ck jb dU;set N0:ℕ:=max N1 (max (⌈X0⌉₊+1) 512)
 refine ⟨C_mu,N0,iz,(by omega:40<=512).trans ((xK _ _).trans (xK _ _)),fun N hN=>?_⟩
 have pJ:N1<=N:=(x5 _ _).trans hN
 have jf:X0<=((N ^ 16:ℕ):O):= by
  have h1:X0<=(N:O):=(AY X0).trans (by
   exact_mod_cast (by have:=((x5 _ _).trans (xK _ _)).trans hN;omega:⌈X0⌉₊<=N))
  have cJ:(1:O)<=(N:O):=by{have:=((xK _ _).trans (xK _ _)).trans hN;exact_mod_cast (by omega:1<=N)};exact h1.trans (by rw[xH];exact Bp cJ (by norm_num))
 have r3:512<=N:=((xK _ _).trans (xK _ _)).trans hN;have t6:40<=N:=by{omega};have cJ:1<=N:=by{omega};have cS:(0:O)<N:=by{exact_mod_cast cJ};have oH:(40:O)<=(N:O):=by{exact_mod_cast t6};have oX:(512:O)<=(N:O):=by{exact_mod_cast r3};set x0:O:=((N ^ 16:ℕ):O);set wV:Finset ℕ:=(Icc 1 ⌊x0+x0 ^ ((4:O)/5)⌋₊).filter (fun p=>p.Prime/\x0<(p:O))
 have kr:N ^ 9<=wV.card:= by
  have kp:=dU x0 jf;have tl:0<x0:=by{positivity};have gv:log x0=16*log (N:O):=by{simp only[x0,xH,AC];norm_num};have d3:log (N:O)<=10*(N:O) ^ ((1:O)/10):=by{have h1:log (N:O)=10*log ((N:O) ^ ((1:O)/10)):=by{rw[Al cS];ring};linarith [yu (xg cS ((1:O)/10))]}
  have nT:5120<=(N:O) ^ ((37:O)/10):= by
   calc
    (5120:O)<=(40:O) ^ (3:ℕ):=by norm_num
    _<=(N:O) ^ (3:ℕ):=yc (by norm_num) oH 3
    _=(N:O) ^ (3:O):=(w6 _ 3).symm
    _<=(N:O) ^ ((37:O)/10):=w2 (by linarith) (by norm_num)
  have p7:x0 ^ ((4:O)/5)=(N:O) ^ ((64:O)/5):=by{simp only[x0,xH,<-w6 (N:O) 16,<-xi cS.le];norm_num}
  have ty:((N ^ 9:ℕ):O)<=x0 ^ ((4:O)/5)/(32*log x0):= by
   have gC:0<log x0:=yS (by
    simp only[x0,xH];exact zw (by linarith:(1:O)<N) (by norm_num))
   rw[Cf (by positivity),gv,p7,xH,<-w6 (N:O) 9];have di:(N:O) ^ ((64:O)/5)=(N:O) ^ ((9:ℕ):O)*(N:O) ^ ((37:O)/10)*(N:O) ^ ((1:O)/10):=by{rw[<-xd cS,<-xd cS];norm_num};rw[di];have ro:0<=(N:O) ^ ((9:ℕ):O):=by{positivity};have wg:0<=(N:O) ^ ((1:O)/10):=by positivity
   calc
    (N:O) ^ ((9:ℕ):O)*(32*(16*log (N:O))) =(N:O) ^ ((9:ℕ):O)*(512*log (N:O)):=by ring
    _<=(N:O) ^ ((9:ℕ):O)*(5120*(N:O) ^ ((1:O)/10)):=mul_le_mul_of_nonneg_left (by linarith [d3]) ro
    _<=(N:O) ^ ((9:ℕ):O)*((N:O) ^ ((37:O)/10)*(N:O) ^ ((1:O)/10)):=by gcongr
    _=(N:O) ^ ((9:ℕ):O)*(N:O) ^ ((37:O)/10)*(N:O) ^ ((1:O)/10):=by ring
  exact_mod_cast (ty.trans kp)
 obtain ⟨spc,lV,dk⟩:=Finset.exists_subset_card_eq kr;have cM:∀p∈spc,p.Prime/\x0<(p:O)/\(p:O)<=x0+x0 ^ ((4:O)/5):=by{intro p hp;have:=xe.mp (lV hp);exact ⟨this.2.1,this.2.2,(zr (by positivity)).mp (xI.mp this.1).2⟩};let v:ℕ->O:=fun n=>if n∈spc then -1 else 0
 have dH:aD v:=⟨by simp[v];intro h;have:=(cM 0 h).1;exact AT this,xU (s:=spc) fun n hn=>by simp[v,hn]⟩
 have gE:ab v<=1/40:= by
  unfold ab
  rw[zW (s:=spc) fun n hn=>by simp[v,hn]]
  calc
   ∑p∈spc,|v p| * ag p <=∑_∈spc,((N:O) ^ ((48:O)/5))⁻¹:= by
    refine yb fun p hp=>?_
    have ⟨cQ,eb,_⟩:=cM p hp;simp only[v,if_pos hp,Aa,CQ,ya,ag,if_neg cQ.ne_zero];have h1:(p:O) ^ (-(3:O)/5)<=x0 ^ (-(3:O)/5):=xn (by positivity) eb.le (by norm_num)
    refine h1.trans_eq ?_
    simp only[x0,xH,<-w6 (N:O) 16,<-xi cS.le];push_cast
    rw[show (16:O)*(-(3:O)/5)=-((48:O)/5) by norm_num,xu cS.le]
   _=(spc.card:O)*((N:O) ^ ((48:O)/5))⁻¹:=by simp
   _=(N:O) ^ (-(3:O)/5):=by{rw[dk,xH,<-w6 (N:O) 9,<-xu cS.le,<-xd cS];norm_num}
   _<=(512:O) ^ (-(3:O)/5):=xn (by norm_num) oX (by norm_num)
   _<=1/40:=by{have c9:(40:O) ^ (5:ℕ)<=(512:O) ^ (3:ℕ):=by{norm_num};have h1:(40:O)<=(512:O) ^ ((3:O)/5):=by{have:=x3 (by positivity) c9 (by norm_num:(0:O)<=1/5);rw[<-w6 (40:O) 5,<-xi (by norm_num),<-w6 (512:O) 3,<-xi (by norm_num)] at this;norm_num at this;exact this};rw[show (-(3:O)/5)=-((3:O)/5) by{ring},xu (by norm_num),Cv];exact yv (by norm_num) h1}
 have fH:∀n,¬ n.Prime->v n=0:=fun n hn=>by{simp only[v];rw[if_neg fun h=>hn (cM n h).1]};obtain ⟨dc,pp,kH⟩:=u0 N pJ;let P_sup:ℕ->Prop:=fun n=>n.Prime/\N ^ 25<n;let M:(ℕ->O)->(ℕ->O):=fun u=>aQ N (fun n=>aU n+v n+aF (fun k=>v k+u k) n)
 have i7:∀u,aD u->ab u<=1/10->(∀n,¬ P_sup n->u n=0)->
   aD (M u)/\ab (M u)<=1/10/\(∀n,¬ P_sup n->M u n=0):= by
  intro u f1 oP fQ;have fV:aD (fun k=>v k+u k):=aR dH f1;have ei:ab (fun k=>v k+u k)<=1/8:=by{have:=av dH f1;linarith};have en:∀n,¬ n.Prime->v n+u n=0:=fun n hn=>by{simp[fH n hn,fQ n (fun h=>hn h.1)]};have hU:=bJ en en fV fV ei ei;have eg:aD (fun n=>aU n+v n+aF (fun k=>v k+u k) n):=aR (aR aH dH) hU.2.1;have iA:=kH _ eg
  refine ⟨iA.2.2.2.2.1,?_,iA.2.2.2.2.2.2.2.2.1⟩
  have oy:(∑' n:ℕ,if (N:O)⁻¹<=aa N n then
    |aU n+v n+aF (fun k=>v k+u k) n| * ag n else 0)<=
    ab v+ab (aF (fun k=>v k+u k)):= by
   have dj:Summable (fun n=>if (N:O)⁻¹<=aa N n then
     |aU n+v n+aF (fun k=>v k+u k) n| * ag n else 0):=
    eg.2.of_nonneg_of_le (fun _=>by split_ifs;exact w4 (w3 _) (ad _);exact le_rfl)
     (fun _=>by split_ifs;exact le_rfl;exact w4 (w3 _) (ad _))
   have sY:=aR dH hU.2.1
   refine (dj.tsum_le_tsum (fun n=>?_) sY.2).trans (av dH hU.2.1)
   split_ifs with f0
   {have lG:n≠1:=by{intro h;subst h;have:aa N 1<(N:O)⁻¹:=(bo cJ le_rfl).mpr (zw (by omega:1<N) (by norm_num));linarith};simp[aU,lG]};{exact w4 (w3 _) (ad _)}
  have iJ:ab (fun n=>aU n+v n+aF (fun k=>v k+u k) n)<=
    1+ab v+ab (aF (fun k=>v k+u k)):= by
   have:=av (aR aH dH) hU.2.1;have:=av aH dH;rw[bO] at this;linarith
  have hM:=iA.2.2.2.2.2.1;linarith [oy,iJ,gE,hU.2.2.1]
 have ls:∀u u',aD u->aD u'->ab u<=1/10->ab u'<=1/10->
   (∀n,¬ P_sup n->u n=0)->(∀n,¬ P_sup n->u' n=0)->
   ab (fun n=>M u n - M u' n)<=(64/189:O)*ab (fun n=>u n - u' n):= by
  intro u u' f1 hWu' oP hnu' fQ hsu';have fV:=aR dH f1;have hWc':=aR dH hWu';have ei:ab (fun k=>v k+u k)<=1/8:=by{linarith [av dH f1]};have hnc':ab (fun k=>v k+u' k)<=1/8:=by linarith [av dH hWu']
  have en:∀n,¬ n.Prime->v n+u n=0:=fun n hn=>by simp[fH n hn,fQ n (fun h=>hn h.1)]
  have hsc':∀n,¬ n.Prime->v n+u' n=0:=fun n hn=>by simp[fH n hn,hsu' n (fun h=>hn h.1)]
  have hU:=bJ en hsc' fV hWc' ei hnc';have hU':=bJ hsc' hsc' hWc' hWc' hnc' hnc';have eg:=aR (aR aH dH) hU.2.1;have hWz':=aR (aR aH dH) hU'.2.1
  have hdz_eq:(fun k=>(aU k+v k+aF (fun j=>v j+u j) k) -
   (aU k+v k+aF (fun j=>v j+u' j) k))=
   fun k=>aF (fun j=>v j+u j) k - aF (fun j=>v j+u' j) k:=by ext k;ring
  have hdiff_eq:(fun n=>M u n - M u' n)=
    aQ N (fun k=>aF (fun j=>v j+u j) k - aF (fun j=>v j+u' j) k):= by
   ext n;rw[pp _ _ eg hWz',hdz_eq]
  rw[hdiff_eq];have jH:=(kH _ (al hU.2.1 hU'.2.1)).2.2.2.2.2.2.1;have hdc_eq:(fun n=>(v n+u n) - (v n+u' n))=fun n=>u n - u' n:=by{ext n;ring};have rE:=hU.2.2.2.1;rw[hdc_eq] at rE;linarith
 obtain ⟨u,f1,oP,fQ,ql⟩:=cn P_sup (fun n hn=>hn.1.pos) M
  (1/10) (64/189) (by norm_num) (by norm_num) (by norm_num) i7 ls
 let c:ℕ->O:=fun n=>v n+u n;have fV:aD c:=aR dH f1;have ei:ab c<=1/8:=by linarith [av dH f1]
 have en:∀n,¬ n.Prime->c n=0:=fun n hn=>by simp[c,fH n hn,fQ n (fun h=>hn h.1)]
 have hU:=bJ en en fV fV ei ei;let z:ℕ->O:=fun n=>aU n+v n+aF c n;have eg:aD z:=aR (aR aH dH) hU.2.1;have iJ:ab z<=2:=by{have:=av (aR aH dH) hU.2.1;have:=av aH dH;rw[bO] at this;linarith [hU.2.2.1]};have iA:=kH z eg
 have i6:∀p:ℕ,p.Prime->|c p|<=1:= by
  intro p hp;by_cases eb:N ^ 25<p
  ·
   have lI:p ∉ spc:=fun hs=>by
    have ⟨_,_,cZ⟩:=cM p hs
    have c9:x0 ^ ((4:O)/5)<=x0:= by
     conv_rhs=>rw[<-xE x0]
     exact w2 (by
      simp only[x0,xH];exact C8 (by linarith:(1:O)<=N)) (by norm_num)
    have pt:x0+x0 ^ ((4:O)/5)<=2*x0:=by linarith
    have uP:2*x0<((N ^ 25:ℕ):O):= by
     simp only[x0,xH]
     have:(2:O)<(N:O) ^ (9:ℕ):= by
      calc
       (2:O)<40:=by norm_num
       _<=(N:O):=oH
       _<=(N:O) ^ (9:ℕ):=Bp (by linarith) (by norm_num)
     nlinarith [show 0<(N:O) ^ (16:ℕ) by positivity]
    have:((N ^ 25:ℕ):O)<(p:O):=by exact_mod_cast eb
    linarith
   simp only[c,v,if_neg lI,zero_add];rw[<-ql p];exact (iA.2.2.2.2.2.2.2.1 p hp).trans (by linarith)
  {have uo:u p=0:=fQ p (fun h=>eb h.2);simp only[c,v,uo,add_zero];split_ifs <;> norm_num}
 have dn:∀n,aG c n=z n+aQ N z n:=fun n=>by{have:aQ N z n=u n:=ql n;rw[this];simp only[z,c,aF];ring}
 refine ⟨spc,v,u,dk,cM,fun _=>rfl,dH,gE,f1,oP,fQ,
  fV,ei,en,i6,hU.1,eg,iJ,dn,hU.2.2.2.2.1,hU.2.2.2.2.2.1,?_,
  dc,iA.1,iA.2.1,iA.2.2.1⟩
 intro t ht;have:=iA.2.2.2.2.2.2.2.2.2 t ht;simpa[<-dn] using this
def aL (N:ℕ) (a:ℕ->O) (t:O):O:=∑' n:ℕ,a n*exp (-pi*t*(aa N n) ^ 2)
def aS (N:ℕ) (a:ℕ->O) (s:P):P:=∫ t in Ioi (1:O),((aL N a t:O):P) *((t:P) ^ ((25:P)*s/2)+(t:P) ^ ((25:P)*(1 - s)/2))/(t:P)
def bH (N:ℕ) (s:P):P:=(((N:O) ^ 4/pi:O):P) ^ ((25:P)*s/2)*Complex.Gamma ((25:P)*s/2)
def a9 (N:ℕ) (a:ℕ->O) (s:P):P:=aS N a s/bH N s
def ah (D r:O):O:=∫ t in Ioi (1:O),exp (-pi*t*r ^ 2) *(t ^ ((25:O)*D/2)+t ^ ((25:O)*(1 - D)/2))/t
lemma cv {N:ℕ} {a:ℕ->O} (cJ:1<=N) (ha:aD a):
  ∃C_N:O,0<C_N/\
   (∀t:O,0<t->Summable (fun n:ℕ=>a n*exp (-pi*t*(aa N n) ^ 2)))/\
   (∀t:O,1<=t->|aL N a t|<=C_N*exp (-(pi/(2*(N:O) ^ 4))*t)):= by
 have cS:(0:O)<N:=by{exact_mod_cast cJ};obtain ⟨C0,ve,sU⟩:=aV (t:=1/2) (by norm_num);set C_N:O:=C0*(N:O) ^ (30:ℕ)*ab a+1;have dX:∀t:O,0<t->Summable (fun n:ℕ=>a n*exp (-pi*t*(aa N n) ^ 2)):=by{intro t ht;obtain ⟨C_t,g4,rh⟩:=aV ht;exact (ha.2.mul_left (C_t*(N:O) ^ (30:ℕ))).of_norm_bounded fun n=>by{by_cases cL:n=0;{subst cL;simp[ha.1]};{have cR:1<=n:=xb cL;rw[w9,xt,xw (xf _)];have:=mul_le_mul_of_nonneg_left (rh _ (ar cJ cR)) (w3 (a n));rw[am cJ cR] at this;linarith}}}
 refine ⟨C_N,by have:=aw a;positivity,dX,fun t ht=>?_⟩
 have eW:∀n:ℕ,|a n*exp (-pi*t*(aa N n) ^ 2)|<=
   exp (-(pi/(2*(N:O) ^ 4))*t)*(C0*(N:O) ^ (30:ℕ)*(|a n| * ag n)):= by
  intro n;by_cases cL:n=0
  {subst cL;simp[ha.1]}
  ·
   have cR:1<=n:=xb cL;have dE:=ar cJ cR;have qy:((N:O) ^ 4)⁻¹<=(aa N n) ^ 2:=by{simp only[aa,if_neg cL,BX];have h1:(1:O)<=((n:O) ^ ((1:O)/25)) ^ 2:=by{have:(1:O)<=(n:O) ^ ((1:O)/25):=AG (by exact_mod_cast cR) (by norm_num);nlinarith};have r9:0<((N:O) ^ 2) ^ 2:=by{positivity};rw[show ((N:O) ^ 4)⁻¹=1/((N:O) ^ 2) ^ 2 by{ring}];exact xx h1 r9.le}
   have jP:exp (-pi*t*(aa N n) ^ 2)<=
     exp (-(pi/(2*(N:O) ^ 4))*t)*exp (-pi*(1/2)*(aa N n) ^ 2):= by
    rw[<-yi];apply x9.mpr;have h1:pi*(t/2)*((N:O) ^ 4)⁻¹<=pi*(t/2)*(aa N n) ^ 2:=mul_le_mul_of_nonneg_left qy (by positivity);have h2:pi*(1/2)*(aa N n) ^ 2<=pi*(t/2)*(aa N n) ^ 2:=xa (mul_le_mul_of_nonneg_left (by linarith) wZ.le) (xV _)
    rw[show -(pi/(2*(N:O) ^ 4))*t=-(pi*(t/2)*((N:O) ^ 4)⁻¹) by ring]
    linarith
   rw[xt,xw (xf _)]
   calc
    |a n| * exp (-pi*t*(aa N n) ^ 2) <=|a n| * (exp (-(pi/(2*(N:O) ^ 4))*t)*exp (-pi*(1/2)*(aa N n) ^ 2)):=mul_le_mul_of_nonneg_left jP (w3 _)
    _<=|a n| * (exp (-(pi/(2*(N:O) ^ 4))*t)*(C0*(aa N n) ^ (-(15:O)))):=by{gcongr;exact sU _ dE}
    _=exp (-(pi/(2*(N:O) ^ 4))*t)*(C0*(N:O) ^ (30:ℕ)*(|a n| * ag n)):=by{rw[am cJ cR];ring}
 have hs:=dX t (by linarith)
 calc
  |aL N a t|=‖aL N a t‖:=(w9 _).symm
  _<=∑' n:ℕ,|a n*exp (-pi*t*(aa N n) ^ 2)|:=(xZ hs.norm).trans_eq (xD fun _=>w9 _)
  _<=∑' n:ℕ,exp (-(pi/(2*(N:O) ^ 4))*t)*(C0*(N:O) ^ (30:ℕ)*(|a n| * ag n)):=(hs.norm.congr fun _=>w9 _).tsum_le_tsum eW ((ha.2.mul_left _).mul_left _)
  _=exp (-(pi/(2*(N:O) ^ 4))*t)*(C0*(N:O) ^ (30:ℕ)*ab a):=by{rw[tsum_mul_left,tsum_mul_left];rfl}
  _<=C_N*exp (-(pi/(2*(N:O) ^ 4))*t):= by
   have:=xf (-(pi/(2*(N:O) ^ 4))*t)
   nlinarith [show 0<=C0*(N:O) ^ (30:ℕ)*ab a by have:=aw a;positivity]
lemma aB {c α:O} (hc:0<c) (hα:0<=α):
  IntegrableOn (fun t:O=>exp (-c*t)*t ^ α) (Ioi 1) volume/\
   ∫ t in Ioi (1:O),exp (-c*t)*t ^ α<=exp (α ^ 2+(|log c|+2)*(α+2)):= by
 set k:ℕ:=⌈α⌉₊;have hα_le:α<=(k:O):=AY α;have kq:(k:O)<=α+1:=(Nat.ceil_lt_add_one hα).le
 have mq:∫ t in Ioi (0:O),exp (-c*t)*t ^ k=
   ((k.factorial:O)/c ^ (k+1)):= by
  have dv:∫ t in Ioi (0:O),exp (-c*t)*t ^ k=
    c⁻¹ * ∫ u in Ioi (0:O),exp (-u)*(u/c) ^ k:= by
   have:=yH (fun u:O=>exp (-u)*(u/c) ^ k) 0 hc;simp only[yz,zX] at this;rw[<-this];refine xA wW fun t _=>by{rw[show -c*t=-(c*t) by{ring},Bf _ hc.ne']}
  rw[dv]
  have c5:(fun u:O=>exp (-u)*(u/c) ^ k)=
    fun u=>(c ^ k)⁻¹ * (exp (-u)*u ^ ((((k+1:ℕ):O)) - 1)):= by
   ext u;rw[BX,show (((k+1:ℕ):O) - 1)=(k:O) by push_cast;ring,w6];ring
  rw[c5,integral_const_mul];have hg:=xF (by positivity:(0:O)<((k+1:ℕ):O));rw[B1,A2,y3] at hg;rw[B1,A2,<-hg,Bc];field_simp [hc.ne']
 have hdom:IntegrableOn (fun t:O=>exp (-c*t)*t ^ k) (Ioi 0) volume:= by
  have hg:=xl (by positivity:(0:O)<((k+1:ℕ):O))
  have c5:IntegrableOn (fun u:O=>exp (-u)*(u/c) ^ k) (Ioi 0) volume:= by
   refine (hg.const_mul ((c ^ k)⁻¹)).congr (xc fun u=>?_)
   dsimp only
   rw[BX,show (((k+1:ℕ):O) - 1)=(k:O) by push_cast;ring,w6];ring
  have l1:=(yU
   (fun u:O=>exp (-u)*(u/c) ^ k) 0 hc).mpr (by simpa using c5)
  exact l1.congr (xc fun t=>by
   dsimp only;rw[show -c*t=-(c*t) by ring,Bf _ hc.ne'])
 have hdom1:IntegrableOn (fun t:O=>exp (-c*t)*t ^ k) (Ioi 1) volume:=hdom.mono_set (Ioi_subset_Ioi zero_le_one);have fb:∀t∈Ioi (1:O),exp (-c*t)*t ^ α<=exp (-c*t)*t ^ k:=fun t ht=>by{have cV:(1:O)<=t:=(show (1:O)<t from ht).le;rw[<-w6 t k];exact mul_le_mul_of_nonneg_left (w2 cV hα_le) (xf _).le}
 have cW:IntegrableOn (fun t:O=>exp (-c*t)*t ^ α) (Ioi 1) volume:=
  hdom1.mono' (((xR.comp (wX.mul x4)).continuousOn.mul
   (Ag.rpow_const fun t ht=>Or.inl (zE (zi yw ht)))).aestronglyMeasurable
   wW)
   (by
    filter_upwards [w5 wW] with t ht;rw[xs (w4 (xf _).le (w7 (by linarith [show (1:O)<t from ht]) _))]
    exact fb t ht)
 refine ⟨cW,?_⟩
 have sP:(k.factorial:O)<=exp ((k:O) ^ 2):= by
  have h1:(k.factorial:O)<=((k:O)+1) ^ k:= by
   exact_mod_cast (show k.factorial<=(k+1) ^ k by
    induction k with
    | zero=>simp
    | succ m ih=>
     rw[zQ,Bc]
     calc
      (m+1)*m.factorial<=(m+1)*(m+1) ^ m:=Nat.mul_le_mul_left _ ih
      _<=(m+2) ^ m*(m+2):= by
       rw[zF];exact Dx (CA (by omega) m) (by omega))
  have h2:(k:O)+1<=exp (k:O):=yF _
  calc
   (k.factorial:O)<=((k:O)+1) ^ k:=h1
   _<=(exp (k:O)) ^ k:=yc (by positivity) h2 k
   _=exp ((k:O) ^ 2):=by rw[<-AH];congr 1;ring
 have iB:(c ^ (k+1))⁻¹<=exp (|log c| * ((k:O)+1)):= by
  have cK:(c ^ (k+1))⁻¹=exp (-(((k:O)+1)*log c)):= by
   rw[D5,show ((k:O)+1)=((k+1:ℕ):O) by push_cast;rfl,AH,Real.exp_log hc]
  rw[cK]
  exact x9.mpr (by
   have:=neg_le_abs (log c);nlinarith [show (0:O)<=(k:O)+1 by positivity])
 have n7:(k:O) ^ 2+|log c| * ((k:O)+1)<=α ^ 2+(|log c|+2)*(α+2):=by nlinarith [xV α,w3 (log c),hα,hα_le,kq]
 calc
  ∫ t in Ioi (1:O),exp (-c*t)*t ^ α <=∫ t in Ioi (1:O),exp (-c*t)*t ^ k:=xO cW hdom1 wW fb
  _<=∫ t in Ioi (0:O),exp (-c*t)*t ^ k:=
   zz hdom
    (by
     filter_upwards [w5 wW] with t ht
     exact w4 (xf _).le (yR (show (0:O)<=t from ht.le) k))
    (xc fun t ht=>zi yw ht)
  _=(k.factorial:O)*(c ^ (k+1))⁻¹:=by rw[mq,ye]
  _<=exp ((k:O) ^ 2)*exp (|log c| * ((k:O)+1)):=by gcongr
  _=exp ((k:O) ^ 2+|log c| * ((k:O)+1)):=(yi _ _).symm
  _<=exp (α ^ 2+(|log c|+2)*(α+2)):=x9.mpr n7
set_option maxHeartbeats 800000 in
theorem bM {N:ℕ} {c a:ℕ->O} (cJ:1<=N)
  (dn:a=aG c) (iB:∀p:ℕ,p.Prime->|c p|<=1)
  (ha_W:aD a) (mo:a 1=1)
  (htheta_sym:∀t:O,0<t->aL N a t=t ^ (-(25:O)/2)*aL N a t⁻¹):
  ((fun n=>((a n:O):P)) 1=1)/\
  (∀s:P,1<s.re->LSeriesSummable (fun n=>((a n:O):P)) s/\
   a9 N a s=LSeries (fun n=>((a n:O):P)) s)/\
  (Differentiable P (a9 N a)/\∃C:O,∀s:P,‖a9 N a s‖<=C*exp (‖s‖ ^ (3:O)))/\
  (∀s:P,0<s.re->s.re<1->
   (((((N:O) ^ 4/pi) ^ ((25:O)/2):O):P) ^ s*Complex.Gamma (((25/2:O):P)*s)*a9 N a s)=
   starRingEnd P (((((N:O) ^ 4/pi) ^ ((25:O)/2):O):P) ^ (1 - starRingEnd P s) *Complex.Gamma (((25/2:O):P)*(1 - starRingEnd P s))*a9 N a (1 - starRingEnd P s)))/\
  (∀ε:O,0 < ε->∃C:O,∀n:ℕ,1<=n->‖((a n:O):P)‖<=C*(n:O) ^ ε)/\
  (∃b:ℕ->P,(∀n,¬ IsPrimePow n->b n=0)/\
   (∃C:O,∀n:ℕ,1<=n->‖b n‖<=C*(n:O) ^ (0:O))/\
   ∀s:P,1<s.re->LSeriesSummable b s/\a9 N a s=Complex.exp (LSeries b s)):= by
 have cS:(0:O)<N:=by{exact_mod_cast cJ};set γ:O:=pi/(2*(N:O) ^ 4);have hγ:0 < γ:=by{positivity};obtain ⟨C_N,wh,hV,e9⟩:=cv cJ ha_W
 have d0:ContinuousOn (aL N a) (Ioi 0):= by
  intro t ht;have cI:0<t:=ht;have hδ:0<t/2:=by{linarith};obtain ⟨C_h,wi,wb⟩:=aV hδ
  refine (continuousOn_tsum (u:=fun n=>C_h*(N:O) ^ (30:ℕ)*(|a n| * ag n))
   (fun n=>(wX.mul (xR.comp
    ((wX.mul x4).mul wX))).continuousOn)
   (ha_W.2.mul_left _) (fun n s hs=>?_)).continuousAt (Ioi_mem_nhds (by linarith:t/2<t))
   |>.continuousWithinAt
  have tS:t/2<s:=hs;dsimp only[Pi.mul_apply,Function.comp_apply,id_eq];rw[w9,xt,xw (xf _)];by_cases cL:n=0
  {subst cL;simp[ha_W.1]}
  ·
   have cR:1<=n:=xb cL
   have gK:exp (-pi*s*(aa N n) ^ 2)<=exp (-pi*(t/2)*(aa N n) ^ 2):=
    x9.mpr (by
     have:0<=pi*(aa N n) ^ 2:=w4 wZ.le (xV _)
     nlinarith)
   calc
    |a n| * exp (-pi*s*(aa N n) ^ 2) <=|a n| * (C_h*(aa N n) ^ (-(15:O))):=mul_le_mul_of_nonneg_left (gK.trans (wb _ (ar cJ cR))) (w3 _)
    _=C_h*(N:O) ^ (30:ℕ)*(|a n| * ag n):=by rw[am cJ cR];ring
 have eN:Differentiable P (aS N a):= by
  intro s0;set R:O:=‖s0‖+1;set α:O:=25*(R+1)/2;have hα:0<=α:=by{positivity};have jt:IntegrableOn (fun t:O=>(2*C_N*(25:O))*(exp (-γ * t)*t ^ α)) (Ioi 1) volume:=(aB hγ hα).1.const_mul _
  have jM:∀s:P,AEStronglyMeasurable (fun t:O=>((aL N a t:O):P) *
    ((t:P) ^ ((25:P)*s/2)+(t:P) ^ ((25:P)*(1 - s)/2))/(t:P)) (volume.restrict (Ioi 1)):=fun s=>
   (((wY.comp_continuousOn (d0.mono (Ioi_subset_Ioi zero_le_one))).mul
    (((wY.continuousOn).cpow_const (fun t ht=>Or.inl (by simp[show 0<t by linarith [show (1:O)<t from ht]]))).add
     ((wY.continuousOn).cpow_const (fun t ht=>Or.inl (by simp[show 0<t by linarith [show (1:O)<t from ht]]))))).div
    (wY.continuousOn) (fun t ht=>by exact_mod_cast (by linarith [show (1:O)<t from ht]:t≠0)))
    |>.aestronglyMeasurable wW
  have tZ:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=volume.restrict (Ioi (1:O)))
   (F:=fun s t=>((aL N a t:O):P) *((t:P) ^ ((25:P)*s/2)+(t:P) ^ ((25:P)*(1 - s)/2))/(t:P))
   (F':=fun s t=>((aL N a t:O):P) *
    (((25:P)/2)*(t:P) ^ ((25:P)*s/2)*Complex.log (t:P) -
     ((25:P)/2)*(t:P) ^ ((25:P)*(1 - s)/2)*Complex.log (t:P))/(t:P))
   (s:=Metric.ball s0 1) (y5 s0 z9)
   (xc jM)
   (by
    refine ((aB hγ hα).1.const_mul (2*C_N)).mono' (jM s0) ?_
    filter_upwards [w5 wW] with t ht;have cV:(1:O)<t:=ht;have cI:0<t:=by{linarith};rw[yj,xz,xj,w9,xj,xs cI.le]
    have eR:‖(t:P) ^ ((25:P)*s0/2)‖<=t ^ α:= by
     rw[w8 cI]
     refine w2 cV.le ?_
     have c0:((25:P)*s0/2).re=25*s0.re/2:=by{simp};rw[c0];have:=xB s0;simp only[α,R];linarith [(abs_le.mp this).2]
    have ea:‖(t:P) ^ ((25:P)*(1 - s0)/2)‖<=t ^ α:= by
     rw[w8 cI]
     refine w2 cV.le ?_
     have c0:((25:P)*(1 - s0)/2).re=25*(1 - s0.re)/2:=by{simp};rw[c0];have:=xB s0;simp only[α,R];linarith [(abs_le.mp this).1]
    have eX:‖(t:P) ^ ((25:P)*s0/2)+(t:P) ^ ((25:P)*(1 - s0)/2)‖<=2*t ^ α:=(y4 _ _).trans (by linarith)
    calc
     |aL N a t| * ‖(t:P) ^ ((25:P)*s0/2)+(t:P) ^ ((25:P)*(1 - s0)/2)‖/t <=(C_N*exp (-γ * t))*(2*t ^ α)/1:=
      zx (by positivity) (mul_le_mul (e9 t cV.le) eX (xM _) (by positivity))
       z9 cV.le
     _=2*C_N*(exp (-γ * t)*t ^ α):=by ring)
   (by
    have sG:ContinuousOn (fun t:O=>((aL N a t:O):P)) (Ioi 1):=wY.comp_continuousOn (d0.mono (Ioi_subset_Ioi zero_le_one))
    have f2:∀w:P,ContinuousOn (fun t:O=>(t:P) ^ w) (Ioi 1):=fun w=>
     wY.continuousOn.cpow_const fun t ht=>
      Or.inl (by simp[show 0<t by linarith [show (1:O)<t from ht]])
    have mF:ContinuousOn (fun t:O=>Complex.log (t:P)) (Ioi 1):= by
     refine (wY.continuousOn.comp
      (Real.continuousOn_log.mono fun t ht=>zE (zi yw ht))
      (fun _ _=>Set.mem_univ _)).congr fun t ht=>?_
     exact (yk (zi yw ht).le).symm
    exact ((sG.mul (((x2.mul (f2 _)).mul mF).sub
     ((x2.mul (f2 _)).mul mF))).div
     wY.continuousOn
     (fun t ht=>by exact_mod_cast (zE (zi yw ht)))).aestronglyMeasurable wW)
   (by
    filter_upwards [w5 wW] with t ht s hs;have cV:(1:O)<t:=ht;have cI:0<t:=by linarith
    have fa:‖s‖<=R:= by
     have:‖s - s0‖<1:=by simpa[zH] using hs
     calc
      ‖s‖<=‖s - s0‖+‖s0‖:=by simpa using y4 (s - s0) s0
      _<=R:=by simp only[R];linarith
    have d3:‖Complex.log (t:P)‖<=t:=by{rw[<-yk cI.le,xj,xs (Ah cV.le)];linarith [yu cI]}
    have eR:‖(t:P) ^ ((25:P)*s/2)‖<=t ^ α:= by
     rw[w8 cI]
     refine w2 cV.le ?_
     have c0:((25:P)*s/2).re=25*s.re/2:=by{simp};rw[c0];have:=xB s;simp only[α];linarith [(abs_le.mp this).2]
    have ea:‖(t:P) ^ ((25:P)*(1 - s)/2)‖<=t ^ α:= by
     rw[w8 cI]
     refine w2 cV.le ?_
     have c0:((25:P)*(1 - s)/2).re=25*(1 - s.re)/2:=by{simp};rw[c0];have:=xB s;simp only[α];linarith [(abs_le.mp this).1]
    rw[yj,xz,xj,w9,xj,xs cI.le]
    have ta:‖((25:P)/2)*(t:P) ^ ((25:P)*s/2)*Complex.log (t:P) -
      ((25:P)/2)*(t:P) ^ ((25:P)*(1 - s)/2)*Complex.log (t:P)‖<=
      25*t ^ α * t:= by
     calc
      _<=‖((25:P)/2)*(t:P) ^ ((25:P)*s/2)*Complex.log (t:P)‖+‖((25:P)/2)*(t:P) ^ ((25:P)*(1 - s)/2)*Complex.log (t:P)‖:=zY _ _
      _<=(25/2)*t ^ α * t+(25/2)*t ^ α * t:= by
       refine xL ?_ ?_ <;> (
        rw[xz,xz,show ‖(25:P)/2‖=25/2 by norm_num]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (by assumption) (by norm_num)) d3 (xM _) (by positivity))
      _=_:=by ring
    calc
     |aL N a t| * ‖_‖/t <=(C_N*exp (-γ * t))*(25*t ^ α * t)/t:=by{gcongr;exact e9 t cV.le}
     _=(25*C_N)*(exp (-γ * t)*t ^ α):=by field_simp [cI.ne']
     _<=(2*C_N*25)*(exp (-γ * t)*t ^ α):= by
      have:0<=C_N*(exp (-γ * t)*t ^ α):=by positivity
      linarith)
   jt
   (by
    filter_upwards [w5 wW] with t ht s _;have cI:0<t:=by{linarith [show (1:O)<t from ht]};have ko:(t:P)≠0:=by exact_mod_cast cI.ne'
    have hd1:HasDerivAt (fun z:P=>(t:P) ^ ((25:P)*z/2))
      ((25:P)/2*(t:P) ^ ((25:P)*s/2)*Complex.log (t:P)) s:= by
     have h:=((yo s).const_mul (25:P) |>.div_const 2).const_cpow (Or.inl ko);exact h.congr_deriv (by simp only[id_eq];ring)
    have hd2:HasDerivAt (fun z:P=>(t:P) ^ ((25:P)*(1 - z)/2))
      (-((25:P)/2*(t:P) ^ ((25:P)*(1 - s)/2)*Complex.log (t:P))) s:= by
     have h:=(((hasDerivAt_const s (1:P)).sub (yo s)).const_mul (25:P) |>.div_const 2).const_cpow (Or.inl ko);exact h.congr_deriv (by simp only[Pi.sub_apply,id_eq];ring)
    exact ((hd1.add hd2).const_mul ((aL N a t:O):P) |>.div_const (t:P)).congr_deriv (by ring))
  exact tZ.2.differentiableAt
 have qd:∀s:P,aS N a (1 - s)=aS N a s:=fun s=>by{unfold aS;congr 1;ext t;rw[show 1 - (1 - s)=s by{ring},AM]}
 have ny:∀s:P,aS N a (starRingEnd P s)=starRingEnd P (aS N a s):=fun s=>by
  unfold aS
  have pC:IntegrableOn (fun t:O=>((aL N a t:O):P) *
    ((t:P) ^ ((25:P)*s/2)+(t:P) ^ ((25:P)*(1 - s)/2))/(t:P)) (Ioi 1) volume:= by
   set α:O:=25*(‖s‖+1)/2;have hα:0<=α:=by positivity
   refine ((aB hγ hα).1.const_mul (2*C_N)).mono'
    ((((wY.comp_continuousOn (d0.mono (Ioi_subset_Ioi zero_le_one))).mul
     ((wY.continuousOn.cpow_const fun t ht=>Or.inl (by simp[show 0<t by linarith [show (1:O)<t from ht]])).add
      (wY.continuousOn.cpow_const fun t ht=>Or.inl (by simp[show 0<t by linarith [show (1:O)<t from ht]])))).div
     wY.continuousOn (fun t ht=>by exact_mod_cast (zE (zi yw ht)))).aestronglyMeasurable wW) ?_
   filter_upwards [w5 wW] with t ht;have cV:(1:O)<t:=ht;have cI:0<t:=by{linarith};rw[yj,xz,xj,w9,xj,xs cI.le]
   have eR:‖(t:P) ^ ((25:P)*s/2)‖<=t ^ α:= by
    rw[w8 cI]
    refine w2 cV.le ?_
    have c0:((25:P)*s/2).re=25*s.re/2:=by{simp};rw[c0];have:=xB s;simp only[α];linarith [(abs_le.mp this).2]
   have ea:‖(t:P) ^ ((25:P)*(1 - s)/2)‖<=t ^ α:= by
    rw[w8 cI]
    refine w2 cV.le ?_
    have c0:((25:P)*(1 - s)/2).re=25*(1 - s.re)/2:=by{simp};rw[c0];have:=xB s;simp only[α];linarith [(abs_le.mp this).1]
   calc
    |aL N a t| * ‖(t:P) ^ ((25:P)*s/2)+(t:P) ^ ((25:P)*(1 - s)/2)‖/t <=(C_N*exp (-γ * t))*(2*t ^ α)/1:=
     zx (by positivity) (mul_le_mul (e9 t cV.le) ((y4 _ _).trans (by linarith))
      (xM _) (by positivity)) z9 cV.le
    _=2*C_N*(exp (-γ * t)*t ^ α):=by ring
  have h1:=(Complex.conjCLE.toContinuousLinearMap.integral_comp_comm pC).symm
  exact (xA wW fun t ht=>by
   have cI:0<t:=by{linarith [show (1:O)<t from ht]};change _=Complex.conjCLE _;simp only[Complex.conjCLE_apply,map_div₀,D0,map_add,Bm];congr 2;congr 1
   {have gJ:(t:P).arg≠pi:=by{rw[Ak cI.le];exact Real.pi_ne_zero.symm};have hc:=(CY (t:P) ((25:P)*s/2) gJ).symm;simpa only[Bm,map_div₀,D0,DP] using hc.symm}
   ·
    have gJ:(t:P).arg≠pi:=by{rw[Ak cI.le];exact Real.pi_ne_zero.symm};have hc:=(CY (t:P) ((25:P)*(1 - s)/2) gJ).symm
    simpa only[Bm,map_div₀,D0,map_sub,map_one,DP] using hc.symm).trans h1.symm
 have fi:∀s:P,‖aS N a s‖<=2*C_N *
   exp ((25*(‖s‖+1)/2) ^ 2+(|log γ|+2)*(25*(‖s‖+1)/2+2)):=fun s=>by
  set α:O:=25*(‖s‖+1)/2;have hα:0<=α:=by{positivity};obtain ⟨cW,gO⟩:=aB hγ hα
  calc
   ‖aS N a s‖ <=∫ t in Ioi (1:O),‖((aL N a t:O):P) *
     ((t:P) ^ ((25:P)*s/2)+(t:P) ^ ((25:P)*(1 - s)/2))/(t:P)‖:=
    norm_integral_le_integral_norm _
   _<=∫ t in Ioi (1:O),2*C_N*(exp (-γ * t)*t ^ α):= by
    refine BT (xc fun _=>xM _) (cW.const_mul _) ?_
    filter_upwards [w5 wW] with t ht;have cV:(1:O)<t:=ht;have cI:0<t:=by{linarith};rw[yj,xz,xj,w9,xj,xs cI.le]
    have eR:‖(t:P) ^ ((25:P)*s/2)‖<=t ^ α:= by
     rw[w8 cI]
     refine w2 cV.le ?_
     have c0:((25:P)*s/2).re=25*s.re/2:=by{simp};rw[c0];have:=xB s;simp only[α];linarith [(abs_le.mp this).2]
    have ea:‖(t:P) ^ ((25:P)*(1 - s)/2)‖<=t ^ α:= by
     rw[w8 cI]
     refine w2 cV.le ?_
     have c0:((25:P)*(1 - s)/2).re=25*(1 - s.re)/2:=by{simp};rw[c0];have:=xB s;simp only[α];linarith [(abs_le.mp this).1]
    calc
     |aL N a t| * ‖(t:P) ^ ((25:P)*s/2)+(t:P) ^ ((25:P)*(1 - s)/2)‖/t <=(C_N*exp (-γ * t))*(2*t ^ α)/1:=
      zx (by positivity) (mul_le_mul (e9 t cV.le) ((y4 _ _).trans (by linarith))
       (xM _) (by positivity)) z9 cV.le
     _=_:=by ring
   _=2*C_N * ∫ t in Ioi (1:O),exp (-γ * t)*t ^ α:=integral_const_mul _ _
   _<=_:=by gcongr
 set Q0:O:=(N:O) ^ 4/pi;have e3:0<Q0:=by positivity
 have gu:∀s:P,a9 N a s=
   aS N a s*((Q0:P) ^ (-((25:P)*s/2))*(Complex.Gamma ((25:P)*s/2))⁻¹):=fun s=>by
  unfold a9 bH;rw[ye,Dm,y8]
 have jU:Differentiable P (fun s:P=>(Complex.Gamma ((25:P)*s/2))⁻¹):=Complex.differentiable_one_div_Gamma.comp ((za.const_mul (25:P)).div_const 2)
 have nW:Differentiable P (a9 N a):= by
  have:NeZero (Q0:P):=⟨by exact_mod_cast e3.ne'⟩
  have hd:Differentiable P (fun s:P=>
    aS N a s*(Complex.exp (-((25:P)*s/2)*Complex.log (Q0:P)) *(Complex.Gamma ((25:P)*s/2))⁻¹)):=
   eN.mul ((Complex.differentiable_exp.comp
    ((za.const_mul (25:P) |>.div_const 2).neg.mul_const (Complex.log (Q0:P)))).mul
    jU)
  have cK:a9 N a=fun s:P=>
    aS N a s*(Complex.exp (-((25:P)*s/2)*Complex.log (Q0:P)) *(Complex.Gamma ((25:P)*s/2))⁻¹):= by
   funext s;rw[gu s,xT (by exact_mod_cast e3.ne')];ring
  rw[cK];exact hd
 have lP:∃C:O,∀s:P,‖a9 N a s‖<=C*exp (‖s‖ ^ (3:O)):= by
  set K2:O:=(25/2:O) ^ 2+(|log γ|+2)*(25/2+2)+12*(25/2) ^ 2+(25/2) * |log Q0|+12+4;set M:O:=max (4*K2) 2
  refine ⟨2*C_N*exp (K2*(M+1) ^ 2),fun s=>?_⟩
  rw[gu s,xz,xz];have vQ:‖(Q0:P) ^ (-((25:P)*s/2))‖<=exp ((25/2) * |log Q0| * (‖s‖+1)):=by{rw[w8 e3,Ex e3];apply x9.mpr;have c0:(-((25:P)*s/2)).re=-(25*s.re/2):=by{simp};rw[c0];have h1:|log Q0*(-(25*s.re/2))|<=(25/2) * |log Q0| * ‖s‖:=by{rw[xt,Aa,BZ,xt,xw (by norm_num:(0:O)<25),xw (by norm_num:(0:O)<2)];have:=xB s;nlinarith [w3 (log Q0)]};exact (le_abs_self _).trans (by linarith [w3 (log Q0)])}
  have dW:‖(Complex.Gamma ((25:P)*s/2))⁻¹‖<=exp (12*((25/2) ^ 2*‖s‖ ^ 2+1)):= by
   refine (bL ((25:P)*s/2)).trans (x9.mpr ?_)
   have hn:‖(25:P)*s/2‖=(25/2)*‖s‖:=by{rw[yj,xz,show ‖(25:P)‖=25 by{norm_num},show ‖(2:P)‖=2 by{norm_num}];ring};rw[hn];nlinarith [xV ‖s‖]
  have eH:‖aS N a s‖*(‖(Q0:P) ^ (-((25:P)*s/2))‖*‖(Complex.Gamma ((25:P)*s/2))⁻¹‖)<=
    2*C_N*exp (K2*(‖s‖+1) ^ 2):= by
   calc
    _<=(2*C_N*exp ((25*(‖s‖+1)/2) ^ 2+(|log γ|+2)*(25*(‖s‖+1)/2+2))) *(exp ((25/2) * |log Q0| * (‖s‖+1)) *exp (12*((25/2) ^ 2*‖s‖ ^ 2+1))):=by gcongr;exact fi s
    _=2*C_N*exp ((25*(‖s‖+1)/2) ^ 2+(|log γ|+2)*(25*(‖s‖+1)/2+2)+
      (25/2) * |log Q0| * (‖s‖+1)+12*((25/2) ^ 2*‖s‖ ^ 2+1)):= by
     rw[xW,<-yi,<-yi];congr 2;ring
    _<=2*C_N*exp (K2*(‖s‖+1) ^ 2):=by{gcongr;simp only[K2];nlinarith [xM s,xV ‖s‖,w3 (log γ),w3 (log Q0)]}
  refine eH.trans ?_
  have sF:K2*(‖s‖+1) ^ 2<=K2*(M+1) ^ 2+‖s‖ ^ (3:O):= by
   have h3:‖s‖ ^ (3:O)=‖s‖ ^ (3:ℕ):=by{rw[show (3:O)=((3:ℕ):O) by{norm_num},w6]};rw[h3];by_cases cZ:‖s‖<=M
   {have eZ:(‖s‖+1) ^ 2<=(M+1) ^ 2:=yc (by positivity) (by linarith) 2;have v8:0<=K2:=by{simp only[K2];positivity};nlinarith [yR (xM s) 3]}
   ·
    push Not at cZ;have v8:0<=K2:=by{simp only[K2];positivity};have ue:2<=M:=xK _ _;have wn:4*K2<=M:=x5 _ _;have h1:‖s‖+1<=2*‖s‖:=by{linarith};have eZ:(‖s‖+1) ^ 2<=4*‖s‖ ^ 2:=by{nlinarith};have h2:K2*(‖s‖+1) ^ 2<=4*K2*‖s‖ ^ 2:=by nlinarith
    have h3':4*K2*‖s‖ ^ 2<=‖s‖ ^ 3:= by
     have:4*K2<=‖s‖:=by linarith
     nlinarith [xV ‖s‖]
    have wj:0<=K2*(M+1) ^ 2:=by{positivity};linarith
  calc
   2*C_N*exp (K2*(‖s‖+1) ^ 2) <=2*C_N*exp (K2*(M+1) ^ 2+‖s‖ ^ (3:O)):=by gcongr
   _=2*C_N*exp (K2*(M+1) ^ 2)*exp (‖s‖ ^ (3:O)):=by{rw[yi];ring}
 have vS:∀s:P,0<s.re->s.re<1->
   ((Q0 ^ ((25:O)/2):O):P) ^ s*Complex.Gamma (((25/2:O):P)*s)*a9 N a s=
   starRingEnd P (((Q0 ^ ((25:O)/2):O):P) ^ (1 - starRingEnd P s) *Complex.Gamma (((25/2:O):P)*(1 - starRingEnd P s))*a9 N a (1 - starRingEnd P s)):= by
  intro s dR dj
  have hΦ_eq:∀z:P,0<z.re->
    ((Q0 ^ ((25:O)/2):O):P) ^ z*Complex.Gamma (((25/2:O):P)*z)*a9 N a z=aS N a z:= by
   intro z hz;have s4:Complex.Gamma ((25:P)*z/2)≠0:=C4 (by simp;linarith);have c9:((Q0 ^ ((25:O)/2):O):P) ^ z=(Q0:P) ^ ((25:P)*z/2):=by{rw[xT (by exact_mod_cast (xg e3 _).ne'),xT (by exact_mod_cast e3.ne')];congr 1;rw[<-yk (xg e3 _).le,Al e3,zu,yk e3.le];push_cast;ring};have oS:bH N z≠0:=yN (BL.mpr (Or.inl (xP.mpr e3.ne'))) s4
   rw[show ((25/2:O):P)*z=(25:P)*z/2 by push_cast;ring,c9]
   change bH N z*(aS N a z/bH N z)=aS N a z;exact B5 _ oS
  have gH:0<(1 - starRingEnd P s).re:=by{simp;linarith};rw[hΦ_eq s dR,hΦ_eq (1 - starRingEnd P s) gH,qd (starRingEnd P s),ny s,Complex.conj_conj]
 have tA:∀ε:O,0 < ε->∃C:O,∀n:ℕ,1<=n->‖((a n:O):P)‖<=C*(n:O) ^ ε:= by
  intro ε hε;subst dn;obtain ⟨C,hC⟩:=bN iB ε hε
  exact ⟨C,fun n hn=>by rw[xj,w9];exact hC n hn⟩
 have gD:∀{n:ℕ} {s:P},1<=n->0<s.re->
   IntegrableOn (fun t:O=>(exp (-pi*t*(aa N n) ^ 2):P) *(t:P) ^ ((25:P)*s/2)/(t:P)) (Ioi 0) volume/\
   ∫ t in Ioi (0:O),(exp (-pi*t*(aa N n) ^ 2):P) *(t:P) ^ ((25:P)*s/2)/(t:P)=bH N s/(n:P) ^ s:= by
  intro n s hn hs;have dE:=ar cJ hn;set wM:O:=pi*(aa N n) ^ 2;have ds:0<wM:=by{positivity};set w:P:=(25:P)*s/2;have nH:0<w.re:=by{simp[w];linarith}
  have c5:∀t∈Ioi (0:O),(exp (-pi*t*(aa N n) ^ 2):P) *
    (t:P) ^ w/(t:P)=
    ((wM:P) ^ (-w))*((exp (-(wM*t)):P)*((wM*t:O):P) ^ (w - 1))*(wM:P):= by
   intro t ht;have cI:0<t:=ht;have du:(t:P) ^ w/(t:P)=(t:P) ^ (w - 1):=by{rw[Complex.cpow_sub _ _ (by exact_mod_cast cI.ne'),AI]};have dg:((wM*t:O):P) ^ (w - 1)=(wM:P) ^ (w - 1)*(t:P) ^ (w - 1):=by{rw[zu,Complex.mul_cpow_ofReal_nonneg ds.le cI.le]};have qI:(wM:P) ^ (-w)*(wM:P) ^ (w - 1)*(wM:P)=1:=by{rw[<-zs _ _ (by exact_mod_cast ds.ne'),show -w+(w - 1)=-1 by{ring},Ct,Bi (by exact_mod_cast ds.ne')]}
   rw[mul_div_assoc,du,dg,show -pi*t*(aa N n) ^ 2=-(wM*t) by simp only[wM];ring]
   calc
    (exp (-(wM*t)):P)*(t:P) ^ (w - 1) =((wM:P) ^ (-w)*(wM:P) ^ (w - 1)*(wM:P)) *((exp (-(wM*t)):P)*(t:P) ^ (w - 1)):=by rw[qI,ya]
    _=_:=by ring
  have pM:IntegrableOn (fun u:O=>(exp (-u):P)*(u:P) ^ (w - 1)) (Ioi 0) volume:=Complex.GammaIntegral_convergent nH
  have rN:IntegrableOn (fun t:O=>(exp (-(wM*t)):P)*((wM*t:O):P) ^ (w - 1)) (Ioi 0) volume:=
   (yU
    (fun u:O=>(exp (-u):P)*(u:P) ^ (w - 1)) 0 ds).mpr (by simpa using pM)
  have cW:IntegrableOn (fun t:O=>(exp (-pi*t*(aa N n) ^ 2):P) *
    (t:P) ^ w/(t:P)) (Ioi 0) volume:=
   ((rN.const_mul ((wM:P) ^ (-w))).mul_const (wM:P)).congr (by
    filter_upwards [w5 wW] with t ht;exact (c5 t ht).symm)
  refine ⟨cW,?_⟩
  rw[xA wW c5,Ad,integral_const_mul]
  have dv:=yH
   (fun u:O=>(exp (-u):P)*(u:P) ^ (w - 1)) 0 ds
  simp only[yz,Complex.real_smul] at dv;rw[dv];have si:∫ u in Ioi (0:O),(exp (-u):P)*(u:P) ^ (w - 1)=Complex.Gamma w:=by{rw[DJ nH];refine xA wW fun u _=>by{rw[Complex.ofReal_exp,By]}};rw[si];have qx:(wM:P)≠0:=xP.mpr ds.ne'
  have qQ:(wM:P) ^ (-w)*((wM⁻¹:O)*Complex.Gamma w)*(wM:P)=
    (wM:P) ^ (-w)*Complex.Gamma w:= by
   rw[Bz];field_simp [qx]
  rw[qQ]
  have p6:(wM:P) ^ (-w)=(Q0:P) ^ w/(n:P) ^ s:= by
   have i1:wM=Q0⁻¹ * (n:O) ^ ((2:O)/25):=by{simp only[wM,Q0,aa,if_neg (by omega:n≠0),BX];have eZ:((n:O) ^ ((1:O)/25)) ^ 2=(n:O) ^ ((2:O)/25):=by{rw[<-w6,<-xi (by positivity)];norm_num};rw[eZ];field_simp [wZ.ne',cS.ne']}
   rw[show (wM:P)=((wM:O):P) from rfl,
    xT (by exact_mod_cast ds.ne'),
    xT (by exact_mod_cast e3.ne'),
    xT (by exact_mod_cast (by omega:n≠0)),
    <-Complex.exp_sub]
   congr 1
   rw[<-yk ds.le,i1,
    Real.log_mul (Ba.mpr e3).ne' (xg (by positivity) _).ne',
    Real.log_inv,Al (by positivity),
    <-yk e3.le,<-y9 n,<-yk (by positivity)]
   simp only[w];push_cast;ring
  rw[p6];unfold bH;ring
 have jq:∀s:P,1<s.re->LSeriesSummable (fun n=>((a n:O):P)) s/\
   a9 N a s=LSeries (fun n=>((a n:O):P)) s:= by
  intro s hs;have t3:LSeriesSummable (fun n=>((a n:O):P)) s:=by{rw[dn];obtain ⟨b,_,_,hl⟩:=bB iB;exact (hl s hs).1}
  refine ⟨t3,?_⟩
  have oC:aS N a s=∫ t in Ioi (0:O),((aL N a t:O):P) *
    (t:P) ^ ((25:P)*s/2)/(t:P):= by
   set g:O->P:=fun t=>((aL N a t:O):P)*(t:P) ^ ((25:P)*s/2)/(t:P);set h:O->P:=fun t=>((aL N a t:O):P)*(t:P) ^ ((25:P)*(1 - s)/2)/(t:P)
   have du:∫ t in Ioc (0:O) 1,g t=∫ u in Ioi (1:O),h u:= by
    have dv:=integral_comp_rpow_Ioi
     (fun y:O=>(Ioi (1:O)).indicator h y) (by norm_num:(-1:O)≠0)
    simp only[Aa,CQ,ya] at dv;have hR:∫ y in Ioi (0:O),(Ioi (1:O)).indicator h y=∫ u in Ioi (1:O),h u:=by rw[Eh wW,show Set.Ioi (0:O)∩Set.Ioi 1=Set.Ioi 1 from Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi zero_le_one)]
    have hL:∫ x in Ioi (0:O),(x ^ ((-1:O) - 1)) • (Ioi (1:O)).indicator h (x ^ (-1:O))=
      ∫ t in Ioc (0:O) 1,g t:= by
     have tq:∫ t in Ioc (0:O) 1,g t=∫ t in Ioo (0:O) 1,g t:=setIntegral_congr_set Ioo_ae_eq_Ioc.symm
     rw[tq,<-show ∫ t in Ioi (0:O),(Set.Ioo (0:O) 1).indicator g t=∫ t in Set.Ioo (0:O) 1,g t by
      rw[Eh measurableSet_Ioo,show Set.Ioi (0:O)∩Set.Ioo 0 1=Set.Ioo 0 1 from Set.inter_eq_right.mpr Set.Ioo_subset_Ioi_self]]
     refine xA wW fun t ht=>?_
     have cI:0<t:=ht;rw[Ap];by_cases cN:t<1
     ·
      have cT:t⁻¹∈Ioi (1:O):=Eu cI |>.mpr cN;have rK:t∈Ioo (0:O) 1:=⟨cI,cN⟩;rw[Set.indicator_of_mem cT,Set.indicator_of_mem rK];simp only[g,h,Complex.real_smul];have eR:((t⁻¹:O):P) ^ ((25:P)*(1 - s)/2)=(t:P) ^ (-((25:P)*(1 - s)/2)):=by{have gJ:(t:P).arg≠pi:=by{rw[Ak cI.le];exact Real.pi_ne_zero.symm};rw[Bz,Complex.inv_cpow_eq_ite,if_neg gJ,y8]};have pe:((t⁻¹:O):P)⁻¹=(t:P):=by rw[Bz,inv_inv]
      rw[show (t ^ ((-1:O) - 1):O)=(t ^ 2)⁻¹ by
       rw[show (-1:O) - 1=-((2:ℕ):O) by norm_num,xu cI.le,w6]]
      have pr:((aL N a t:O):P)*(t:P) ^ ((25:P)*s/2)/(t:P)=((aL N a t:O):P)*(t:P) ^ ((25:P)*s/2)*(t:P)⁻¹:=ye _ _;have pS:((aL N a t⁻¹:O):P)*((t⁻¹:O):P) ^ ((25:P)*(1 - s)/2)/((t⁻¹:O):P)=((aL N a t⁻¹:O):P)*((t⁻¹:O):P) ^ ((25:P)*(1 - s)/2)*((t⁻¹:O):P)⁻¹:=ye _ _;rw[pS,pr,pe,eR,htheta_sym t cI,zu];have ko:(t:P)≠0:=xP.mpr cI.ne'
      have hc:(((t ^ 2)⁻¹:O):P)*(t:P) ^ (-((25:P)*(1 - s)/2))*(t:P)=
        ((t ^ (-(25:O)/2):O):P)*(t:P) ^ ((25:P)*s/2)*(t:P)⁻¹:= by
       calc
        (((t ^ 2)⁻¹:O):P)*(t:P) ^ (-((25:P)*(1 - s)/2))*(t:P) =(t:P) ^ (-2:P)*(t:P) ^ (-((25:P)*(1 - s)/2))*(t:P) ^ (1:P):= by
         rw[show (((t ^ 2)⁻¹:O):P)=(t:P) ^ (-2:P) by
           rw[Bz,Complex.ofReal_pow,show (-2:P)=-((2:ℕ):P) by norm_num,y8,Complex.cpow_natCast],
          AI]
        _=(t:P) ^ ((-2:P)+(-((25:P)*(1 - s)/2))+1):=by rw[<-zs _ _ ko,<-zs _ _ ko]
        _=(t:P) ^ ((-(25:P)/2)+((25:P)*s/2)+(-1:P)):=by congr 1;ring
        _=(t:P) ^ (-(25:P)/2)*(t:P) ^ ((25:P)*s/2)*(t:P) ^ (-1:P):=by rw[zs _ _ ko,zs _ _ ko]
        _=((t ^ (-(25:O)/2):O):P)*(t:P) ^ ((25:P)*s/2)*(t:P)⁻¹:=by{rw[Bl cI.le,Ct];push_cast;rfl}
      calc
       (((t ^ 2)⁻¹:O):P)*(((aL N a t⁻¹:O):P) *
         (t:P) ^ (-((25:P)*(1 - s)/2))*(t:P))
        =((aL N a t⁻¹:O):P)*((((t ^ 2)⁻¹:O):P) *(t:P) ^ (-((25:P)*(1 - s)/2))*(t:P)):=by ring
       _=((aL N a t⁻¹:O):P)*(((t ^ (-(25:O)/2):O):P) *(t:P) ^ ((25:P)*s/2)*(t:P)⁻¹):=by rw[hc]
       _=_:=by ring
     {have dd:t⁻¹ ∉ Ioi (1:O):=fun hm=>cN ((Eu cI).mp hm);have r7:t ∉ Ioo (0:O) 1:=fun hm=>cN hm.2;rw[Set.indicator_of_notMem dd,Set.indicator_of_notMem r7,smul_zero]}
    rw[<-hL,<-hR,dv]
   have n5:IntegrableOn g (Ioi 1) volume:= by
    set α:O:=max (25*s.re/2) 0
    refine ((aB hγ (xK (25*s.re/2) 0)).1.const_mul C_N).mono'
     (((wY.comp_continuousOn (d0.mono (Ioi_subset_Ioi zero_le_one))).mul
      ((wY.continuousOn).cpow_const fun t ht=>Or.inl (by simp[show 0<t by linarith [show (1:O)<t from ht]]))).div
      wY.continuousOn (fun t ht=>by exact_mod_cast (by linarith [show (1:O)<t from ht]:t≠0))
      |>.aestronglyMeasurable wW) ?_
    filter_upwards [w5 wW] with t ht;have cV:(1:O)<t:=ht;have cI:0<t:=by{linarith};rw[yj,xz,xj,w9,xj,xs cI.le,w8 cI];have c0:((25:P)*s/2).re=25*s.re/2:=by{simp};rw[c0]
    calc
     |aL N a t| * t ^ (25*s.re/2)/t <=(C_N*exp (-γ * t))*t ^ α / 1:=zx (by positivity)
      (mul_le_mul (e9 t cV.le) (w2 cV.le (x5 _ _))
       (by positivity) (by positivity)) z9 cV.le
     _=_:=by ring
   have od:IntegrableOn h (Ioi 1) volume:= by
    set α:O:=max (25*(1 - s.re)/2) 0
    refine ((aB hγ (xK (25*(1 - s.re)/2) 0)).1.const_mul C_N).mono'
     (((wY.comp_continuousOn (d0.mono (Ioi_subset_Ioi zero_le_one))).mul
      ((wY.continuousOn).cpow_const fun t ht=>Or.inl (by simp[show 0<t by linarith [show (1:O)<t from ht]]))).div
      wY.continuousOn (fun t ht=>by exact_mod_cast (by linarith [show (1:O)<t from ht]:t≠0))
      |>.aestronglyMeasurable wW) ?_
    filter_upwards [w5 wW] with t ht;have cV:(1:O)<t:=ht;have cI:0<t:=by{linarith};rw[yj,xz,xj,w9,xj,xs cI.le,w8 cI];have c0:((25:P)*(1 - s)/2).re=25*(1 - s.re)/2:=by{simp};rw[c0]
    calc
     |aL N a t| * t ^ (25*(1 - s.re)/2)/t <=(C_N*exp (-γ * t))*t ^ α / 1:=zx (by positivity)
      (mul_le_mul (e9 t cV.le) (w2 cV.le (x5 _ _))
       (by positivity) (by positivity)) z9 cV.le
     _=_:=by ring
   have qz:IntegrableOn g (Ioc 0 1) volume:= by
    have ie:∫⁻ t in Ioc (0:O) 1,‖g t‖ₑ=∫⁻ u in Ioi (1:O),‖h u‖ₑ:= by
     have oi:(fun t:O=>t⁻¹) '' Ioo (0:O) 1=Ioi (1:O):=by{ext u;constructor;{rintro ⟨t,⟨cI,cV⟩,rfl⟩;exact (Eu cI).mpr cV};{intro hu;exact ⟨u⁻¹,⟨Ba.mpr (zi yw hu),A7 hu⟩,inv_inv u⟩}};have hderiv:∀t∈Ioo (0:O) 1,HasDerivWithinAt (fun x:O=>x⁻¹) (-(t ^ 2)⁻¹) (Ioo 0 1) t:=fun t ht=>(hasDerivAt_inv ht.1.ne').hasDerivWithinAt;have eM:Set.InjOn (fun t:O=>t⁻¹) (Ioo (0:O) 1):=inv_injective.injOn;rw[<-oi,lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv eM,setLIntegral_congr Ioo_ae_eq_Ioc.symm]
     refine setLIntegral_congr_fun measurableSet_Ioo fun t ht=>?_
     have cI:0<t:=ht.1
     have cK:‖g t‖=(t ^ 2)⁻¹ * ‖h t⁻¹‖:= by
      simp only[g,h,yj,xz,xj,w9,
       w8 cI,w8 (Ba.mpr cI),
       xs cI.le,xs (Ba.mpr cI).le]
      rw[htheta_sym t cI,xt,xw (xg cI _),BJ cI.le,<-xu cI.le];have s2:((25:P)*s/2).re=25*s.re/2:=by{simp only[Cs,zy,A9,BQ,zo,sub_zero]};have tE:((25:P)*(1 - s)/2).re=25*(1 - s.re)/2:=by{simp only[Cs,zy,Complex.sub_re,Complex.one_re,A9,BQ,zo,sub_zero]};rw[s2,tE,ye,ye]
      have hp:t ^ (-(25:O)/2)*t ^ (25*s.re/2)*t⁻¹=
        (t ^ 2)⁻¹ * (t ^ (-(25*(1 - s.re)/2))*t):= by
       rw[show (t ^ 2)⁻¹=t ^ (-2:O) by
        rw[show (-2:O)=-((2:ℕ):O) by norm_num,xu cI.le,w6],
        show t⁻¹=t ^ (-1:O) from (Ap t).symm,
        show t ^ (-(25*(1 - s.re)/2))*t=t ^ (-(25*(1 - s.re)/2))*t ^ (1:O) by rw[xE]]
       rw[<-xd cI,<-xd cI,<-xd cI,<-xd cI];congr 1;ring
      calc
       t ^ (-(25:O)*2⁻¹) * |aL N a t⁻¹| * t ^ (25*s.re/2)*t⁻¹ =|aL N a t⁻¹| * (t ^ (-(25:O)/2)*t ^ (25*s.re/2)*t⁻¹):=by{rw[show -(25:O)/2=-(25:O)*2⁻¹ by{ring}];ring}
       _=|aL N a t⁻¹| * ((t ^ 2)⁻¹ * (t ^ (-(25*(1 - s.re)/2))*t)):=by rw[hp]
       _=_:=by rw[div_inv_eq_mul];ring
     rw[Aa,xw (by positivity:0<(t ^ 2)⁻¹),
      <-ofReal_norm,<-ofReal_norm,cK,
      ofReal_mul (by positivity:0<=(t ^ 2)⁻¹)]
    refine ⟨(((wY.comp_continuousOn (d0.mono Set.Ioc_subset_Ioi_self)).mul
     ((wY.continuousOn).cpow_const fun t ht=>Or.inl (by simp[show 0<t from ht.1]))).div
     wY.continuousOn (fun t ht=>by exact_mod_cast (show t≠0 from ht.1.ne'))
     |>.aestronglyMeasurable w1),?_⟩
    change ∫⁻ t in Ioc (0:O) 1,‖g t‖ₑ < ⊤;rw[ie];exact od.2
   have hdisj:Disjoint (Ioc (0:O) 1) (Ioi (1:O)):=Set.disjoint_left.mpr fun t h1 h2=>not_lt.mpr h1.2 h2;rw[<-Co zero_le_one,CW hdisj wW qz n5,du];unfold aS;rw[<-integral_add od n5]
   exact xA wW fun t _=>by simp only[g,h];ring
  have ey:HasSum (fun n:ℕ=>∫ t in Ioi (0:O),
    ((a n*exp (-pi*t*(aa N n) ^ 2):O):P)*(t:P) ^ ((25:P)*s/2)/(t:P))
    (∫ t in Ioi (0:O),((aL N a t:O):P)*(t:P) ^ ((25:P)*s/2)/(t:P)):= by
   set D:O:=s.re;set wU:O:=Q0 ^ (25*D/2)*Gamma (25*D/2)
   refine hasSum_integral_of_dominated_convergence (μ:=volume.restrict (Ioi (0:O)))
    (bound:=fun n t=>|a n| * exp (-pi*t*(aa N n) ^ 2)*t ^ (25*D/2)/t)
    ?_ ?_ ?_ ?_ ?_
   ·
    intro n;by_cases cL:n=0
    {subst cL;simp[ha_W.1];exact BA}
    ·
     have hm:=(gD (xb cL) (by linarith)).1.aestronglyMeasurable
     exact (hm.const_mul (a n:P)).congr (xc fun t=>by push_cast;ring)
   {intro n;filter_upwards [w5 wW] with t ht;have cI:0<t:=ht;rw[yj,xz,xj,w9,xt,xw (xf _),w8 cI,xj,xs cI.le];have c0:((25:P)*s/2).re=25*D/2:=by{simp[D]};rw[c0]};{filter_upwards [w5 wW] with t ht;have cI:0<t:=ht;exact ((hV t cI).norm.mul_right (t ^ (25*D/2)/t)).congr fun n=>by{rw[w9,xt,xw (xf _)];ring}}
   ·
    have eW:∀n:ℕ,∫⁻ t in Ioi (0:O),
      ofReal (|a n| * exp (-pi*t*(aa N n) ^ 2)*t ^ (25*D/2)/t)=
      ofReal (wU*‖term (fun k=>((a k:O):P)) s n‖):= by
     intro n;by_cases cL:n=0
     {subst cL;simp[ha_W.1,term]}
     ·
      have cR:1<=n:=xb cL;have dE:=ar cJ cR;set wM:O:=pi*(aa N n) ^ 2;have ds:0<wM:=by{positivity};have ud:=xl (by linarith:0<25*D/2)
      have tu:IntegrableOn (fun t:O=>|a n| * exp (-pi*t*(aa N n) ^ 2) *
        t ^ (25*D/2)/t) (Ioi 0) volume:= by
       have hc:=(yU
        (fun u:O=>exp (-u)*u ^ (25*D/2 - 1)) 0 ds).mpr (by simpa using ud)
       refine (hc.const_mul (|a n| * wM ^ (-(25*D/2))*wM)).congr (by
        filter_upwards [w5 wW] with t ht;have cI:0<t:=ht
        rw[yp ds.le cI.le,zh cI,xE,zh ds,xE,show -pi*t*(aa N n) ^ 2=-(wM*t) by simp[wM];ring]
        have ek:wM ^ (-(25*D/2))*wM ^ (25*D/2)=1:=by{rw[<-xd ds];norm_num}
        calc
         (|a n| * wM ^ (-(25*D/2))*wM) *
           (exp (-(wM*t))*(wM ^ (25*D/2)/wM*(t ^ (25*D/2)/t)))
          =|a n| * exp (-(wM*t))*t ^ (25*D/2)/t*(wM ^ (-(25*D/2))*wM ^ (25*D/2)):=by field_simp [ds.ne',cI.ne']
         _=_:=by rw[ek,yK])
      rw[<-xh tu
       (by
        filter_upwards [w5 wW] with t ht
        exact zC (w4 (w4 (w3 _) (xf _).le)
         (w7 ht.le _)) ht.le)]
      congr 1
      have gO:∫ t in Ioi (0:O),|a n| * exp (-pi*t*(aa N n) ^ 2)*t ^ (25*D/2)/t=
        |a n| * wM ^ (-(25*D/2))*Gamma (25*D/2):= by
       have c5:∀t∈Ioi (0:O),|a n| * exp (-pi*t*(aa N n) ^ 2)*t ^ (25*D/2)/t=
         (|a n| * wM ^ (-(25*D/2))*wM)*(exp (-(wM*t))*(wM*t) ^ (25*D/2 - 1)):= by
        intro t ht;have cI:0<t:=ht
        rw[yp ds.le cI.le,zh cI,xE,zh ds,xE,show -pi*t*(aa N n) ^ 2=-(wM*t) by simp[wM];ring]
        have ek:wM ^ (-(25*D/2))*wM ^ (25*D/2)=1:=by{rw[<-xd ds];norm_num}
        calc
         |a n| * exp (-(wM*t))*t ^ (25*D/2)/t =|a n| * exp (-(wM*t))*t ^ (25*D/2)/t*(wM ^ (-(25*D/2))*wM ^ (25*D/2)):=by rw[ek,yK]
         _=_:=by field_simp [ds.ne',cI.ne']
       rw[xA wW c5,integral_const_mul]
       have dv:=yH
        (fun u:O=>exp (-u)*u ^ (25*D/2 - 1)) 0 ds
       simp only[yz,zX] at dv;rw[dv,<-xF (by linarith:0<25*D/2)];field_simp [ds.ne']
      rw[gO,term,if_neg cL,yj,xj,w9,show (n:P)=((n:O):P) by simp,w8 (by positivity)]
      have n3:wM ^ (-(25*D/2))=Q0 ^ (25*D/2)/(n:O) ^ D:= by
       have i1:wM=Q0⁻¹ * (n:O) ^ ((2:O)/25):=by{simp only[wM,Q0,aa,if_neg cL,BX];have eZ:((n:O) ^ ((1:O)/25)) ^ 2=(n:O) ^ ((2:O)/25):=by{rw[<-w6,<-xi (by positivity)];norm_num};rw[eZ,inv_div];field_simp [wZ.ne',cS.ne']}
       rw[i1,yp (Ba.mpr e3).le (by positivity),
        BJ e3.le,xu e3.le,inv_inv,
        <-xi (by positivity),
        show ((2:O)/25)*(-(25*D/2))=-D by ring,xu (by positivity),
        <-ye]
      rw[n3];simp only[wU,D];ring
    have jQ:∫⁻ t in Ioi (0:O),∑' n:ℕ,
      ofReal (|a n| * exp (-pi*t*(aa N n) ^ 2)*t ^ (25*D/2)/t) < ⊤:= by
     have tv:∀n:ℕ,Measurable (fun t:O=>
       ofReal (|a n| * exp (-pi*t*(aa N n) ^ 2)*t ^ (25*D/2)/t)):=
      fun n=>(((xp.mul (xR.comp
       ((wX.mul x4).mul wX)).measurable).mul
       (xk.pow_const _)).div xk).ennreal_ofReal
     rw[zj fun n=>(tv n).aemeasurable];simp_rw[eW]
     rw[<-xq (fun n=>w4 (by
      have:0<Gamma (25*D/2):=Ej (by linarith);positivity) (xM _))
      (t3.norm.mul_left wU)]
     exact xo
    refine ⟨(xy fun n=>
     ((xp.mul (xR.comp
      ((wX.mul x4).mul wX)).measurable).mul
      (xk.pow_const _)).div xk).aestronglyMeasurable,?_⟩
    rw[yd (by
     filter_upwards [w5 wW] with t ht
     exact yl fun n=>zC (w4 (w4 (w3 _) (xf _).le)
      (w7 ht.le _)) ht.le)]
    refine xr (ys ?_) jQ
    filter_upwards [w5 wW,
     zb (xy fun n=>((xp.mul (xR.comp
      ((wX.mul x4).mul wX)).measurable).mul
      (xk.pow_const _)).div xk |>.ennreal_ofReal) jQ.ne] with t ht c3
    have hs':Summable (fun n=>|a n| * exp (-pi*t*(aa N n) ^ 2)*t ^ (25*D/2)/t):=
     (xQ c3.ne).congr fun n=>yL
      (zC (w4 (w4 (w3 _) (xf _).le) (w7 ht.le _)) ht.le)
    exact Be (xq (fun n=>
     zC (w4 (w4 (w3 _) (xf _).le) (w7 ht.le _)) ht.le) hs')
   ·
    filter_upwards [w5 wW] with t ht;have cI:0<t:=ht
    have v3:HasSum (fun n=>((a n*exp (-pi*t*(aa N n) ^ 2):O):P))
     ((aL N a t:O):P):=Complex.ofRealCLM.hasSum (hV t cI).hasSum
    exact (v3.mul_right ((t:P) ^ ((25:P)*s/2))).div_const (t:P)
  have oS:bH N s≠0:=yN
   (BL.mpr (Or.inl (xP.mpr e3.ne')))
   (C4 (by
    simp only[Cs,zy,A9,BQ,zo,sub_zero]
    linarith))
  have kT:∀n:ℕ,∫ t in Ioi (0:O),
    ((a n*exp (-pi*t*(aa N n) ^ 2):O):P)*(t:P) ^ ((25:P)*s/2)/(t:P)=
    bH N s*term (fun k=>((a k:O):P)) s n:= by
   intro n;by_cases cL:n=0
   {subst cL;simp[ha_W.1,term]}
   ·
    rw[term,if_neg cL]
    have c5:(fun t:O=>((a n*exp (-pi*t*(aa N n) ^ 2):O):P) *
     (t:P) ^ ((25:P)*s/2)/(t:P))=
     fun t=>((a n:O):P)*((exp (-pi*t*(aa N n) ^ 2):P) *(t:P) ^ ((25:P)*s/2)/(t:P)):=by ext t;push_cast;ring
    rw[c5,integral_const_mul,(gD (xb cL) (by linarith)).2];ring
  have nI:aS N a s=bH N s*LSeries (fun k=>((a k:O):P)) s:=by{rw[oC,<-(ey.congr_fun fun n=>(kT n).symm).tsum_eq,tsum_mul_left];rfl};unfold a9;rw[nI,Bf _ oS]
 have o6:∃b:ℕ->P,(∀n,¬ IsPrimePow n->b n=0)/\
   (∃C:O,∀n:ℕ,1<=n->‖b n‖<=C*(n:O) ^ (0:O))/\
   ∀s:P,1<s.re->LSeriesSummable b s/\a9 N a s=Complex.exp (LSeries b s):= by
  subst dn;obtain ⟨b,iK,nb,hl⟩:=bB iB
  refine ⟨b,iK,⟨25,fun n _=>by rw[Aw,yK];exact nb n⟩,fun s hs=>?_⟩
  obtain ⟨_,rL,cK⟩:=hl s hs;exact ⟨rL,(jq s hs).2.trans cK⟩
 exact ⟨by simp[mo],jq,⟨nW,lP⟩,vS,tA,o6⟩
def az (N:ℕ) (D:O):O:=((N:O) ^ 4/pi) ^ ((25:O)*D/2)*Gamma ((25:O)*D/2)
lemma bc {x:O} (gc:2<=x) (mJ:x<=9):
  (1/2:O)<=Gamma x/\Gamma x<=(362880:O):= by
 have hg:=xF (by linarith:0<x);rw[hg];have cW:=xl (by linarith:0<x);constructor
 ·
  have du:∫ t in Ioi (1:O),exp (-t)*t<=∫ t in Ioi (0:O),exp (-t)*t ^ (x - 1):= by
   have i9:IntegrableOn (fun t:O=>exp (-t)*t) (Ioi 1) volume:=
    ((xl (by norm_num:(0:O)<2)).mono_set
     (Ioi_subset_Ioi zero_le_one)).congr_fun
      (fun t _=>by dsimp only;rw[show (2:O) - 1=1 by norm_num,xE]) wW
   have h1:∫ t in Ioi (1:O),exp (-t)*t<=∫ t in Ioi (1:O),exp (-t)*t ^ (x - 1):= by
    refine xO i9 (cW.mono_set (Ioi_subset_Ioi zero_le_one)) wW fun t ht=>?_
    have cV:(1:O)<=t:=(show (1:O)<t from ht).le
    exact mul_le_mul_of_nonneg_left (by
     conv_lhs=>rw[<-xE t]
     exact w2 cV (by linarith)) (xf _).le
   have h2:∫ t in Ioi (1:O),exp (-t)*t ^ (x - 1)<=∫ t in Ioi (0:O),exp (-t)*t ^ (x - 1):=
    zz cW (by
     filter_upwards [w5 wW] with t ht
     exact w4 (xf _).le (w7 ht.le _))
     (xc fun t ht=>zi yw ht)
   exact h1.trans h2
  have gd:∫ t in Ioi (1:O),exp (-t)*t=2*exp (-1):= by
   have hd:∀t∈Ici (1:O),HasDerivAt (fun u:O=>-(u+1)*exp (-u)) (exp (-t)*t) t:=by{intro t _;have h:=((yo t).add_const 1).neg.mul ((yo t).neg.exp);exact h.congr_deriv (by change (-1*exp (-t)+-(t+1)*(exp (-t) * -1))=exp (-t)*t;ring)}
   have gP:Tendsto (fun u:O=>-(u+1)*exp (-u)) atTop (𝓝 0):= by
    have h1:Tendsto (fun u:O=>(u+1)*exp (-u)) atTop (𝓝 0):=by{have hs:=Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1;have qE:=hs.comp (tendsto_atTop_add_const_right atTop (1:O) Bu);have hsh':Tendsto (fun u:O=>(u+1)*exp (-(u+1))) atTop (𝓝 0):=by{simpa only[BD,Function.comp_def,id_eq] using qE};have hm:=hsh'.const_mul (exp 1);rw[yz] at hm;exact hm.congr fun u=>by{rw[<-xW,zF (exp 1),xW,<-yi];congr 2;ring}};rw[<-Cb]
    exact h1.neg.congr fun u=>by ring
   have:=integral_Ioi_of_hasDerivAt_of_tendsto' hd
    ((xl (by norm_num:(0:O)<2)).mono_set (Ioi_subset_Ioi zero_le_one)
     |>.congr_fun (fun t _=>by dsimp only;rw[show (2:O) - 1=1 by norm_num,xE]) wW) gP
   simpa[show (1:O)+1=2 by norm_num] using this
  have vk:exp 1<4:=by{have:=Real.exp_one_lt_d9;linarith};have:(1/2:O)<=2*exp (-1):=by{rw[D5,<-ye,Cf (xf 1)];linarith};linarith [du,gd]
 ·
  have vC:∀t∈Ioi (0:O),exp (-t)*t ^ (x - 1)<=exp (-t)*(1+t ^ (8:ℕ)):= by
   intro t ht;have cI:0<t:=ht
   refine mul_le_mul_of_nonneg_left ?_ (xf _).le
   by_cases cV:t<=1;{have:t ^ (x - 1)<=1:=zL cI.le cV (by linarith);linarith [yR cI.le 8]};{push Not at cV;have:t ^ (x - 1)<=t ^ (8:ℕ):=by{rw[<-w6 t 8];exact w2 cV.le (by push_cast;linarith)};linarith}
  have fn:=xl (by norm_num:(0:O)<1);have ua:=xl (by norm_num:(0:O)<9)
  have qb:IntegrableOn (fun t:O=>exp (-t)*(1+t ^ (8:ℕ))) (Ioi 0) volume:=
   (fn.add ua).congr_fun (fun t _=>by
    simp[show (1:O) - 1=0 by norm_num,show (9:O) - 1=((8:ℕ):O) by norm_num,w6];ring) wW
  calc
   ∫ t in Ioi (0:O),exp (-t)*t ^ (x - 1) <=∫ t in Ioi (0:O),exp (-t)*(1+t ^ (8:ℕ)):=xO cW qb wW vC
   _=(∫ t in Ioi (0:O),exp (-t)*t ^ ((1:O) - 1))+
     ∫ t in Ioi (0:O),exp (-t)*t ^ ((9:O) - 1):= by
    rw[<-integral_add fn ua];exact xA wW fun t _=>by{simp[show (1:O) - 1=0 by{norm_num},show (9:O) - 1=((8:ℕ):O) by{norm_num},w6];ring}
   _=Gamma 1+Gamma 9:=by rw[xF z9,xF (by norm_num)]
   _<=362880:=by{rw[show (9:O)=((8:ℕ):O)+1 by{norm_num},y3,Ci];norm_num [Nat.factorial]}
lemma cs {N:ℕ} {D:O} (cJ:1<=N) (hσ1:11/20<=D) (hσ2:D<=23/40):
  (2:O) ^ (-17:ℤ)*(N:O) ^ ((50:O)*D)<=az N D/\
   az N D<=(5041:O)*(N:O) ^ ((50:O)*D)/\
   az N (1 - D)<=(5041:O)*(N:O) ^ ((50:O)*(1 - D)):= by
 have cS:(0:O)<N:=by exact_mod_cast cJ
 have lc:∀s:O,((N:O) ^ 4/pi) ^ ((25:O)*s/2)=
   pi ^ (-((25:O)*s/2))*(N:O) ^ ((50:O)*s):=fun s=>by
  rw[BK (by positivity) wZ.le,
   <-w6 (N:O) 4,<-xi cS.le,ye,
   xu wZ.le,zF];congr 2;ring
 have uy:(2:O) ^ (-16:ℤ)<=pi ^ (-((25:O)*D/2)):= by
  have h1:pi ^ ((25:O)*D/2)<=(2:O) ^ (16:ℕ):= by
   calc
    pi ^ ((25:O)*D/2)<=(4:O) ^ ((25:O)*D/2):=x3 wZ.le Dg.le (by linarith)
    _<=(4:O) ^ (8:O):=w2 (by norm_num) (by linarith)
    _=(2:O) ^ (16:ℕ):=by norm_num
  rw[xu wZ.le,show (2:O) ^ (-16:ℤ)=((2:O) ^ (16:ℕ))⁻¹ by norm_num]
  exact yv (by positivity) h1
 have lH:∀s:O,0<=s->pi ^ (-((25:O)*s/2))<=1:=fun s hs=>by{rw[xu wZ.le];exact zc (AG (by linarith [Real.pi_gt_three]) (by linarith))};have vN:=(bc (by linarith:2<=25*D/2) (by linarith)).1
 have uK:Gamma (25*D/2)<=5041:= by
  have hg:=xF (by linarith:0<25*D/2);rw[hg];have cW:=xl (by linarith:0<25*D/2);have fn:=xl (by norm_num:(0:O)<1);have jY:=xl (by norm_num:(0:O)<8)
  have dQ:IntegrableOn (fun t:O=>exp (-t)*(1+t ^ (7:ℕ))) (Ioi 0) volume:=
   (fn.add jY).congr_fun (fun t _=>by
    simp[show (1:O) - 1=0 by norm_num,show (8:O) - 1=((7:ℕ):O) by norm_num,w6];ring) wW
  calc
   ∫ t in Ioi (0:O),exp (-t)*t ^ (25*D/2 - 1) <=∫ t in Ioi (0:O),exp (-t)*(1+t ^ (7:ℕ)):=
    xO cW dQ wW fun t ht=>by
     refine mul_le_mul_of_nonneg_left ?_ (xf _).le
     by_cases cV:t<=1;{linarith [zL (show (0:O)<t from ht).le cV (by linarith:0<=25*D/2 - 1),yR (show (0:O)<t from ht).le 7]};{push Not at cV;have:t ^ (25*D/2 - 1)<=t ^ (7:ℕ):=by{rw[<-w6 t 7];exact w2 cV.le (by linarith)};linarith}
   _=Gamma 1+Gamma 8:=by{rw[xF z9,xF (by norm_num),<-integral_add fn jY];exact xA wW fun t _=>by{simp[show (1:O) - 1=0 by{norm_num},show (8:O) - 1=((7:ℕ):O) by{norm_num},w6];ring}}
   _=5041:=by{rw[show (8:O)=((7:ℕ):O)+1 by{norm_num},y3,Ci];norm_num [Nat.factorial]}
 have p5:Gamma (25*(1 - D)/2)<=5041:= by
  have hg:=xF (by linarith:0<25*(1 - D)/2);rw[hg];have cW:=xl (by linarith:0<25*(1 - D)/2);have fn:=xl (by norm_num:(0:O)<1);have jY:=xl (by norm_num:(0:O)<8)
  have dQ:IntegrableOn (fun t:O=>exp (-t)*(1+t ^ (7:ℕ))) (Ioi 0) volume:=
   (fn.add jY).congr_fun (fun t _=>by
    simp[show (1:O) - 1=0 by norm_num,show (8:O) - 1=((7:ℕ):O) by norm_num,w6];ring) wW
  calc
   ∫ t in Ioi (0:O),exp (-t)*t ^ (25*(1 - D)/2 - 1) <=∫ t in Ioi (0:O),exp (-t)*(1+t ^ (7:ℕ)):=
    xO cW dQ wW fun t ht=>by
     refine mul_le_mul_of_nonneg_left ?_ (xf _).le
     by_cases cV:t<=1;{linarith [zL (show (0:O)<t from ht).le cV (by linarith:0<=25*(1 - D)/2 - 1),yR (show (0:O)<t from ht).le 7]};{push Not at cV;have:t ^ (25*(1 - D)/2 - 1)<=t ^ (7:ℕ):=by{rw[<-w6 t 7];exact w2 cV.le (by linarith)};linarith}
   _=Gamma 1+Gamma 8:=by{rw[xF z9,xF (by norm_num),<-integral_add fn jY];exact xA wW fun t _=>by{simp[show (1:O) - 1=0 by{norm_num},show (8:O) - 1=((7:ℕ):O) by{norm_num},w6];ring}}
   _=5041:=by{rw[show (8:O)=((7:ℕ):O)+1 by{norm_num},y3,Ci];norm_num [Nat.factorial]}
 refine ⟨?_,?_,?_⟩
 ·
  unfold az;rw[lc D]
  calc
   (2:O) ^ (-17:ℤ)*(N:O) ^ ((50:O)*D) =(2:O) ^ (-16:ℤ)*(N:O) ^ ((50:O)*D)*(1/2):=by norm_num;ring
   _<=pi ^ (-((25:O)*D/2))*(N:O) ^ ((50:O)*D)*Gamma (25*D/2):=by gcongr
 ·
  unfold az;rw[lc D]
  calc
   pi ^ (-((25:O)*D/2))*(N:O) ^ ((50:O)*D)*Gamma (25*D/2) <=1*(N:O) ^ ((50:O)*D)*5041:=by gcongr;exact lH D (by linarith)
   _=5041*(N:O) ^ ((50:O)*D):=by ring
 ·
  unfold az;rw[lc (1 - D)]
  calc
   pi ^ (-((25:O)*(1 - D)/2))*(N:O) ^ ((50:O)*(1 - D))*Gamma (25*(1 - D)/2) <=1*(N:O) ^ ((50:O)*(1 - D))*5041:=
    mul_le_mul (xa (lH (1 - D) (by linarith)) (by positivity))
     p5 (Ej (by linarith)).le (by positivity)
   _=5041*(N:O) ^ ((50:O)*(1 - D)):=by ring
lemma cb {D:O} (hσ1:11/20<=D) (hσ2:D<=23/40):
  (∀r:O,0<r->
   IntegrableOn (fun t:O=>exp (-pi*t*r ^ 2) *(t ^ ((25:O)*D/2)+t ^ ((25:O)*(1 - D)/2))/t) (Ioi 1) volume/\
   0<=ah D r/\
   ah D r<=10082*r ^ (-(25:O)*D)/\
   r ^ (15:O)*ah D r<=10082)/\
  (∀r u:O,0<r->r<=u->u<=2*r->
   0<=ah D r - ah D u/\
   ah D r - ah D u<=(2200000:O)*(u - r)*r ^ (-(25:O)*D - 1)):= by
 have ef:∀(c α:O),0<c->0 < α->
   IntegrableOn (fun t:O=>exp (-c*t)*t ^ (α - 1)) (Ioi 0) volume/\
   ∫ t in Ioi (0:O),exp (-c*t)*t ^ (α - 1)=c ^ (-α)*Gamma α:= by
  intro c α hc hα;have hg:=xl hα
  have hi:=(yU
   (fun u:O=>exp (-u)*u ^ (α - 1)) 0 hc).mpr (by simpa using hg)
  have c5:∀t∈Ioi (0:O),exp (-c*t)*t ^ (α - 1)=
    (c ^ (-α)*c)*(exp (-(c*t))*(c*t) ^ (α - 1)):= by
   intro t ht;have cI:0<t:=ht
   rw[show -c*t=-(c*t) by ring]
   have ek:c ^ (-α)*c ^ α=1:=by{rw[<-xd hc];norm_num};have pl:c ^ (α - 1)=c ^ α / c:=by rw[zh hc,xE]
   have m5:(c ^ (-α)*c)*(exp (-(c*t))*(c*t) ^ (α - 1))=
     exp (-(c*t))*t ^ (α - 1)*(c ^ (-α)*c ^ α):= by
    rw[yp hc.le cI.le,pl];field_simp [hc.ne']
   exact (m5.trans (by rw[ek,yK])).symm
  refine ⟨(hi.const_mul (c ^ (-α)*c)).congr (by
   filter_upwards [w5 wW] with t ht;exact (c5 t ht).symm),?_⟩
  rw[xA wW c5,integral_const_mul]
  have dv:=yH
   (fun u:O=>exp (-u)*u ^ (α - 1)) 0 hc
  simp only[yz,zX] at dv;rw[dv,<-xF hα];field_simp [hc.ne']
 have gU:∀α:O,0<=α->pi ^ (-α)<=1:=fun α hα=>by{rw[xu wZ.le];exact zc (AG (by linarith [Real.pi_gt_three]) hα)};have vE:=(bc (by linarith:2<=25*D/2) (by linarith)).2
 have wH:Gamma (25*D/2)<=5041:= by
  have hg:=xF (by linarith:0<25*D/2);rw[hg];have cW:=xl (by linarith:0<25*D/2);have fn:=xl (by norm_num:(0:O)<1);have jY:=xl (by norm_num:(0:O)<8)
  have dQ:IntegrableOn (fun t:O=>exp (-t)*(1+t ^ (7:ℕ))) (Ioi 0) volume:=
   (fn.add jY).congr_fun (fun t _=>by
    simp[show (1:O) - 1=0 by norm_num,show (8:O) - 1=((7:ℕ):O) by norm_num,w6];ring) wW
  calc
   _<=∫ t in Ioi (0:O),exp (-t)*(1+t ^ (7:ℕ)):=
    xO cW dQ wW fun t ht=>by
     refine mul_le_mul_of_nonneg_left ?_ (xf _).le
     by_cases cV:t<=1;{linarith [zL (show (0:O)<t from ht).le cV (by linarith:0<=25*D/2 - 1),yR (show (0:O)<t from ht).le 7]};{push Not at cV;rw[<-w6 t 7];linarith [w2 cV.le (by linarith:25*D/2 - 1<=7)]}
   _=Gamma 1+Gamma 8:=by{rw[xF z9,xF (by norm_num),<-integral_add fn jY];exact xA wW fun t _=>by{simp[show (1:O) - 1=0 by{norm_num},show (8:O) - 1=((7:ℕ):O) by{norm_num},w6];ring}}
   _=5041:=by{rw[show (8:O)=((7:ℕ):O)+1 by{norm_num},y3,Ci];norm_num [Nat.factorial]}
 have fv:∀r:O,0<r->
   IntegrableOn (fun t:O=>exp (-pi*t*r ^ 2) *(t ^ ((25:O)*D/2)+t ^ ((25:O)*(1 - D)/2))/t) (Ioi 1) volume/\
   0<=ah D r/\ah D r<=10082*r ^ (-(25:O)*D)/\r ^ (15:O)*ah D r<=10082:= by
  intro r hr;have hc:0<pi*r ^ 2:=by{positivity};have ⟨hd_int,hd_val⟩:=ef (pi*r ^ 2) (25*D/2) hc (by linarith)
  have fb:∀t∈Ioi (1:O),exp (-pi*t*r ^ 2) *
    (t ^ ((25:O)*D/2)+t ^ ((25:O)*(1 - D)/2))/t<=
    2*(exp (-(pi*r ^ 2)*t)*t ^ (25*D/2 - 1)):=fun t ht=>by
   have cV:(1:O)<t:=ht;have cI:0<t:=by{linarith};have cZ:t ^ ((25:O)*(1 - D)/2)<=t ^ ((25:O)*D/2):=w2 cV.le (by linarith)
   rw[zh cI,xE,show -(pi*r ^ 2)*t=-pi*t*r ^ 2 by ring]
   have:0<=exp (-pi*t*r ^ 2)/t:=by positivity
   calc
    exp (-pi*t*r ^ 2)*(t ^ ((25:O)*D/2)+t ^ ((25:O)*(1 - D)/2))/t <=exp (-pi*t*r ^ 2)*(2*t ^ ((25:O)*D/2))/t:=by gcongr;linarith
    _=_:=by ring
  have cW:IntegrableOn (fun t:O=>exp (-pi*t*r ^ 2) *
    (t ^ ((25:O)*D/2)+t ^ ((25:O)*(1 - D)/2))/t) (Ioi 1) volume:=
   ((hd_int.mono_set (Ioi_subset_Ioi zero_le_one)).const_mul 2).mono'
    (((xR.comp ((wX.mul x4).mul wX)).continuousOn.mul
     ((Ag.rpow_const fun t ht=>Or.inl (zE (zi yw ht))).add
      (Ag.rpow_const fun t ht=>Or.inl (zE (zi yw ht))))).div
     Ag (fun t ht=>zE (zi yw ht))
     |>.aestronglyMeasurable wW)
    (by
     filter_upwards [w5 wW] with t ht;have cI:0<t:=by linarith [show (1:O)<t from ht]
     rw[xs (zC (w4 (xf _).le (zO
      (w7 cI.le _) (w7 cI.le _))) cI.le)]
     exact fb t ht)
  have dY:0<=ah D r:=setIntegral_nonneg wW fun t ht=>
   zC (w4 (xf _).le (zO
    (w7 (by linarith [show (1:O)<t from ht]) _)
    (w7 (by linarith [show (1:O)<t from ht]) _))) (by linarith [show (1:O)<t from ht])
  have nD:ah D r<=10082*r ^ (-(25:O)*D):= by
   calc
    ah D r<=∫ t in Ioi (1:O),2*(exp (-(pi*r ^ 2)*t)*t ^ (25*D/2 - 1)):=xO cW ((hd_int.mono_set (Ioi_subset_Ioi zero_le_one)).const_mul 2) wW fb
    _=2 * ∫ t in Ioi (1:O),exp (-(pi*r ^ 2)*t)*t ^ (25*D/2 - 1):=integral_const_mul _ _
    _<=2 * ∫ t in Ioi (0:O),exp (-(pi*r ^ 2)*t)*t ^ (25*D/2 - 1):=
     mul_le_mul_of_nonneg_left (zz hd_int (by
      filter_upwards [w5 wW] with t ht
      exact w4 (xf _).le (w7 ht.le _))
      (xc fun t ht=>zi yw ht)) (by norm_num)
    _=2*((pi*r ^ 2) ^ (-(25*D/2))*Gamma (25*D/2)):=by rw[hd_val]
    _=2*pi ^ (-(25*D/2))*Gamma (25*D/2)*r ^ (-(25:O)*D):= by
     rw[yp wZ.le (xV r),
      show (r ^ 2) ^ (-(25*D/2))=r ^ (-(25:O)*D) by
       rw[<-w6 r 2,<-xi hr.le];congr 1;push_cast;ring]
     ring
    _<=2*1*5041*r ^ (-(25:O)*D):=by gcongr;exact gU _ (by linarith)
    _=10082*r ^ (-(25:O)*D):=by ring
  have tc:r ^ (15:O)*ah D r<=10082:= by
   by_cases hr1:r<=1
   ·
    calc r ^ (15:O)*ah D r<=r ^ (15:O)*(10082*r ^ (-(25:O)*D)):=by gcongr
     _=10082*r ^ (15 - 25*D):=by rw[Bb,<-xd hr];congr 2;ring
     _<=10082*1:=mul_le_mul_of_nonneg_left (zL hr.le hr1 (by linarith)) (by norm_num)
     _=10082:=yK _
   ·
    push Not at hr1;have ⟨h8_int,h8_val⟩:=ef (pi*r ^ 2) 8 hc (by norm_num)
    have ub:∀t∈Ioi (1:O),exp (-pi*t*r ^ 2) *
      (t ^ ((25:O)*D/2)+t ^ ((25:O)*(1 - D)/2))/t<=
      2*(exp (-(pi*r ^ 2)*t)*t ^ ((8:O) - 1)):=fun t ht=>by
     have cV:(1:O)<t:=ht;have cI:0<t:=by{linarith};have h1:t ^ ((25:O)*D/2)<=t ^ (8:O):=w2 cV.le (by linarith);have h2:t ^ ((25:O)*(1 - D)/2)<=t ^ (8:O):=w2 cV.le (by linarith)
     rw[zh cI,xE,show -(pi*r ^ 2)*t=-pi*t*r ^ 2 by ring]
     have:0<=exp (-pi*t*r ^ 2)/t:=by positivity
     calc
      _<=exp (-pi*t*r ^ 2)*(2*t ^ (8:O))/t:=by gcongr;linarith
      _=_:=by ring
    have fO:ah D r<=10080*r ^ (-(16:O)):= by
     calc
      ah D r<=2 * ∫ t in Ioi (0:O),exp (-(pi*r ^ 2)*t)*t ^ ((8:O) - 1):= by
       rw[<-integral_const_mul]
       exact (xO cW ((h8_int.mono_set (Ioi_subset_Ioi zero_le_one)).const_mul 2)
        wW ub).trans (zz (h8_int.const_mul 2) (by
         filter_upwards [w5 wW] with t ht
         exact w4 (by norm_num) (w4 (xf _).le (w7 ht.le _)))
         (xc fun t ht=>zi yw ht))
      _=2*((pi*r ^ 2) ^ (-8:O)*Gamma 8):=by rw[h8_val]
      _=2*pi ^ (-8:O)*5040*r ^ (-16:O):= by
       rw[yp wZ.le (xV r),
        show r ^ 2=r ^ ((2:ℕ):O) from (w6 r 2).symm,
        <-xi hr.le,show (8:O)=((7:ℕ):O)+1 by norm_num,
        y3]
       norm_num [Nat.factorial];ring
      _<=2*1*5040*r ^ (-16:O):=by gcongr;exact gU 8 (by norm_num)
      _=10080*r ^ (-16:O):=by ring
    calc
     r ^ (15:O)*ah D r<=r ^ (15:O)*(10080*r ^ (-16:O)):=by gcongr
     _=10080*r ^ (-1:O):=by rw[Bb,<-xd hr];norm_num
     _<=10080*1:=mul_le_mul_of_nonneg_left (by
      rw[Ap];exact zc hr1.le) (by norm_num)
     _<=10082:=by norm_num
  exact ⟨cW,dY,nD,tc⟩
 refine ⟨fv,fun r u hr hru hu2r=>?_⟩
 have hu:0<u:=x6 hr hru;have oe:=(fv r hr).1;have mB:=(fv u hu).1;constructor
 ·
  unfold ah;rw[Bv]
  refine xO mB oe wW fun t ht=>?_
  have cI:0<t:=by linarith [show (1:O)<t from ht]
  refine xx (xa (x9.mpr ?_)
   (zO (w7 cI.le _) (w7 cI.le _))) cI.le
  nlinarith [wZ,w4 (Bv.mpr hru) (zO hr.le hu.le),mul_pos wZ (by linarith [show (1:O)<t from ht]:0<t)]
 ·
  have hc:0<pi*r ^ 2:=by{positivity};have ⟨hd_int,hd_val⟩:=ef (pi*r ^ 2) (25*D/2+1) hc (by linarith);have uF:=(bc (by linarith:2<=25*D/2+1) (by linarith)).2;unfold ah;rw[<-integral_sub oe mB]
  have fb:∀t∈Ioi (1:O),
    exp (-pi*t*r ^ 2)*(t ^ ((25:O)*D/2)+t ^ ((25:O)*(1 - D)/2))/t -
    exp (-pi*t*u ^ 2)*(t ^ ((25:O)*D/2)+t ^ ((25:O)*(1 - D)/2))/t<=
    (6*pi*r*(u - r))*(exp (-(pi*r ^ 2)*t)*t ^ (25*D/2+1 - 1)):= by
   intro t ht;have cV:(1:O)<t:=ht;have cI:0<t:=by linarith
   have ks:exp (-pi*t*r ^ 2) - exp (-pi*t*u ^ 2)<=
     3*pi*t*r*(u - r)*exp (-pi*t*r ^ 2):= by
    have hy:0<=pi*t*(u ^ 2 - r ^ 2):=w4 (w4 wZ.le cI.le) (by nlinarith);have h1:1 - exp (-(pi*t*(u ^ 2 - r ^ 2)))<=pi*t*(u ^ 2 - r ^ 2):=by{linarith [yF (-(pi*t*(u ^ 2 - r ^ 2)))]};have h2:u ^ 2 - r ^ 2<=3*r*(u - r):=by nlinarith
    calc
     exp (-pi*t*r ^ 2) - exp (-pi*t*u ^ 2) =exp (-pi*t*r ^ 2)*(1 - exp (-(pi*t*(u ^ 2 - r ^ 2)))):=by{rw[BW,yK,<-yi];congr 2;ring}
     _<=exp (-pi*t*r ^ 2)*(pi*t*(u ^ 2 - r ^ 2)):=mul_le_mul_of_nonneg_left h1 (xf _).le
     _<=exp (-pi*t*r ^ 2)*(pi*t*(3*r*(u - r))):=by gcongr
     _=_:=by ring
   have rz:t ^ ((25:O)*D/2)+t ^ ((25:O)*(1 - D)/2)<=2*t ^ ((25:O)*D/2):=by linarith [w2 cV.le (by linarith:(25:O)*(1 - D)/2<=25*D/2)]
   rw[show 25*D/2+1 - 1=25*D/2 by ring,show -(pi*r ^ 2)*t=-pi*t*r ^ 2 by ring]
   calc
    _=(exp (-pi*t*r ^ 2) - exp (-pi*t*u ^ 2)) *(t ^ ((25:O)*D/2)+t ^ ((25:O)*(1 - D)/2))/t:=by ring
    _<=(3*pi*t*r*(u - r)*exp (-pi*t*r ^ 2)) *
      (2*t ^ ((25:O)*D/2))/t:=
     xx (mul_le_mul ks rz
      (zO (w7 cI.le _) (w7 cI.le _)) (by positivity)) cI.le
    _=_:=by field_simp [cI.ne'];ring
  calc
   _<=(6*pi*r*(u - r)) *
     ∫ t in Ioi (0:O),exp (-(pi*r ^ 2)*t)*t ^ (25*D/2+1 - 1):= by
    rw[<-integral_const_mul]
    exact (xO (oe.sub mB) ((hd_int.mono_set (Ioi_subset_Ioi zero_le_one)).const_mul _)
     wW fb).trans (zz (hd_int.const_mul _) (by
      filter_upwards [w5 wW] with t ht
      exact w4 (by nlinarith [wZ]) (w4 (xf _).le (w7 ht.le _)))
      (xc fun t ht=>zi yw ht))
   _=6*pi*r*(u - r)*((pi*r ^ 2) ^ (-(25*D/2+1))*Gamma (25*D/2+1)):=by rw[hd_val]
   _=6*pi ^ (-(25*D/2))*Gamma (25*D/2+1)*(u - r)*r ^ (-(25:O)*D - 1):= by
    rw[yp wZ.le (xV r),
     show r ^ 2=r ^ ((2:ℕ):O) from (w6 r 2).symm,
     <-xi hr.le]
    have sj:pi*pi ^ (-(25*D/2+1))=pi ^ (-(25*D/2)):=by{have:=(xd wZ 1 (-(25*D/2+1))).symm;rw[xE] at this;rw[this];congr 1;ring};have nj:r*r ^ ((2:O)*(-(25*D/2+1)))=r ^ (-(25:O)*D - 1):=by{have:=(xd hr 1 ((2:O)*(-(25*D/2+1)))).symm;rw[xE] at this;rw[this];congr 1;ring};linear_combination 6*(u - r)*Gamma (25*D/2+1) *(r*r ^ ((2:O)*(-(25*D/2+1)))*sj+pi ^ (-(25*D/2))*nj)
   _<=6*1*362880*(u - r)*r ^ (-(25:O)*D - 1):=by{have:0<=u - r:=Bv.mpr hru;gcongr;exact gU _ (by linarith)}
   _<=2200000*(u - r)*r ^ (-(25:O)*D - 1):=by{have:0<=(u - r)*r ^ (-(25:O)*D - 1):=w4 (Bv.mpr hru) (w7 hr.le _);nlinarith}
lemma bs {N:ℕ} {a:ℕ->O} {D:O}
  (cJ:1<=N) (ha:aD a) (hσ1:11/20<=D) (hσ2:D<=23/40):
  a9 N a (D:P)=(((∑' n:ℕ,a n*ah D (aa N n))/az N D:O):P)/\
  Summable (fun n:ℕ=>|a n| * ah D (aa N n)):= by
 have ⟨hg_all,_⟩:=cb hσ1 hσ2
 have l7:Summable (fun n:ℕ=>|a n| * ah D (aa N n)):=
  (ha.2.mul_left (10082*(N:O) ^ (30:ℕ))).of_nonneg_of_le
   (fun n=>by
    by_cases cL:n=0;{subst cL;simp[ha.1]}
    ·
     exact w4 (w3 _) (hg_all _ (ar cJ (xb cL))).2.1)
   (fun n=>by
    by_cases cL:n=0;{subst cL;simp[ha.1]}
    ·
     have cR:1<=n:=xb cL;have dE:=ar cJ cR;have h:=(hg_all _ dE).2.2.2;have fO:ah D (aa N n)<=10082*(aa N n) ^ (-(15:O)):=by{have:=mul_le_mul_of_nonneg_left h (w7 dE.le (-(15:O)));rw[<-xW,<-xd dE,show -(15:O)+15=0 by{norm_num},Aw,ya] at this;linarith};rw[am cJ cR] at fO
     have:=mul_le_mul_of_nonneg_left fO (w3 (a n));linarith)
 refine ⟨?_,l7⟩
 have kd:bH N (D:P)=((az N D:O):P):= by
  unfold bH az;have hQ:0<(N:O) ^ 4/pi:=by positivity
  rw[zu,Bl hQ.le,show (25:P)*(D:P)/2=((25*D/2:O):P) by push_cast;rfl,Complex.Gamma_ofReal]
 have ey:HasSum (fun n:ℕ=>∫ t in Ioi (1:O),
   a n*(exp (-pi*t*(aa N n) ^ 2) *(t ^ ((25:O)*D/2)+t ^ ((25:O)*(1 - D)/2))/t))
   (∫ t in Ioi (1:O),aL N a t *(t ^ ((25:O)*D/2)+t ^ ((25:O)*(1 - D)/2))/t):= by
  obtain ⟨C0,ve,sU⟩:=aV (t:=1/2) (by norm_num);have cS:(0:O)<N:=by{exact_mod_cast cJ};set γ:O:=pi/(2*(N:O) ^ 4);have hγ:0 < γ:=by{positivity};have hdom_all:=(aB hγ (by linarith:(0:O)<=25*D/2)).1
  have l3:IntegrableOn (fun t:O=>∑' n:ℕ,|a n| *
    (exp (-pi*t*(aa N n) ^ 2) *(t ^ ((25:O)*D/2)+t ^ ((25:O)*(1 - D)/2))/t)) (Ioi 1) volume:= by
   have jQ:∫⁻ t in Ioi (1:O),∑' n:ℕ,ofReal (|a n| *
     (exp (-pi*t*(aa N n) ^ 2) *(t ^ ((25:O)*D/2)+t ^ ((25:O)*(1 - D)/2))/t)) < ⊤:= by
    rw[zj fun n=>(by
     by_cases cL:n=0;{subst cL;simp[ha.1]}
     ·
      exact (xp.mul ((xR.comp
       ((wX.mul x4).mul wX)).measurable.mul
       ((xk.pow_const _).add (xk.pow_const _)) |>.div xk)).ennreal_ofReal.aemeasurable)]
    have eW:∀n:ℕ,∫⁻ t in Ioi (1:O),ofReal (|a n| *
      (exp (-pi*t*(aa N n) ^ 2) *(t ^ ((25:O)*D/2)+t ^ ((25:O)*(1 - D)/2))/t))<=
      ofReal (10082*(N:O) ^ (30:ℕ)*(|a n| * ag n)):= by
     intro n;by_cases cL:n=0
     {subst cL;simp[ha.1]}
     ·
      have cR:1<=n:=xb cL;have dE:=ar cJ cR
      rw[<-xh ((hg_all _ dE).1.const_mul |a n|) (by
       filter_upwards [w5 wW] with t ht;have cI:0<t:=by linarith [show (1:O)<t from ht]
       exact w4 (w3 _) (zC (w4 (xf _).le
        (zO (w7 cI.le _) (w7 cI.le _))) cI.le))]
      rw[integral_const_mul]
      refine yf ?_
      have h:=(hg_all _ dE).2.2.2;have fO:ah D (aa N n)<=10082*(aa N n) ^ (-(15:O)):=by{have:=mul_le_mul_of_nonneg_left h (w7 dE.le (-(15:O)));rw[<-xW,<-xd dE,show -(15:O)+15=0 by{norm_num},Aw,ya] at this;linarith};rw[am cJ cR] at fO;have:=mul_le_mul_of_nonneg_left fO (w3 (a n))
      calc
       |a n| * ah D (aa N n)<=|a n| * (10082*((N:O) ^ (30:ℕ)*ag n)):=this
       _=_:=by ring
    calc
     _<=∑' n:ℕ,ofReal (10082*(N:O) ^ (30:ℕ)*(|a n| * ag n)):=zf eW
     _=ofReal (10082*(N:O) ^ (30:ℕ)*ab a):= by
      rw[<-xq (fun n=>w4 (by positivity)
       (w4 (w3 _) (ad _))) (ha.2.mul_left _),tsum_mul_left];rfl
     _ < ⊤:=xo
   refine ⟨(xy fun n=>xp.mul ((xR.comp
    ((wX.mul x4).mul wX)).measurable.mul
    ((xk.pow_const _).add (xk.pow_const _)) |>.div xk)).aestronglyMeasurable,?_⟩
   rw[yd (by
    filter_upwards [w5 wW] with t ht;have cI:0<t:=by linarith [show (1:O)<t from ht]
    exact yl fun n=>w4 (w3 _) (zC (w4 (xf _).le
     (zO (w7 cI.le _) (w7 cI.le _))) cI.le))]
   have hf:=zb (xy fun n=>(xp.mul ((xR.comp
    ((wX.mul x4).mul wX)).measurable.mul
    ((xk.pow_const _).add (xk.pow_const _)) |>.div xk)).ennreal_ofReal) jQ.ne
   refine xr (ys ?_) jQ
   filter_upwards [w5 wW,hf] with t ht c3;have cI:0<t:=by linarith [show (1:O)<t from ht]
   have dY:∀n,0<=|a n| * (exp (-pi*t*(aa N n) ^ 2) *
     (t ^ ((25:O)*D/2)+t ^ ((25:O)*(1 - D)/2))/t):=fun n=>
    w4 (w3 _) (zC (w4 (xf _).le
     (zO (w7 cI.le _) (w7 cI.le _))) cI.le)
   have hs':=(xQ c3.ne).congr fun n=>yL (dY n);exact Be (xq dY hs')
  have f8:∀t:O,0<t->Summable (fun n:ℕ=>a n*exp (-pi*t*(aa N n) ^ 2)):=by{intro t ht;obtain ⟨C_t,g4,rh⟩:=aV ht;exact (ha.2.mul_left (C_t*(N:O) ^ (30:ℕ))).of_norm_bounded fun n=>by{by_cases cL:n=0;{subst cL;simp[ha.1]};{have cR:1<=n:=xb cL;rw[w9,xt,xw (xf _)];have:=mul_le_mul_of_nonneg_left (rh _ (ar cJ cR)) (w3 (a n));rw[am cJ cR] at this;linarith}}}
  refine hasSum_integral_of_dominated_convergence (μ:=volume.restrict (Ioi (1:O)))
   (bound:=fun n t=>|a n| * (exp (-pi*t*(aa N n) ^ 2) *(t ^ ((25:O)*D/2)+t ^ ((25:O)*(1 - D)/2))/t))
   (fun n=>by
    by_cases cL:n=0;{subst cL;simp[ha.1];exact BA}
    ·
     exact ((hg_all _ (ar cJ (xb cL))).1.const_mul (a n)).aestronglyMeasurable)
   (fun n=>by
    filter_upwards [w5 wW] with t ht;have cI:0<t:=by linarith [show (1:O)<t from ht]
    rw[w9,xt,xm (zC (w4 (xf _).le
     (zO (w7 cI.le _) (w7 cI.le _))) cI.le)])
   (by
    filter_upwards [w5 wW] with t ht;have cI:0<t:=by linarith [show (1:O)<t from ht]
    exact ((f8 t cI).norm.mul_right ((t ^ ((25:O)*D/2)+t ^ ((25:O)*(1 - D)/2))/t)).congr
     fun n=>by rw[w9,xt,xw (xf _)];ring)
   l3
   (by
    filter_upwards [w5 wW] with t ht;have cI:0<t:=by{linarith [show (1:O)<t from ht]};have k6:=(f8 t cI).hasSum.mul_right ((t ^ ((25:O)*D/2)+t ^ ((25:O)*(1 - D)/2))/t)
    have hhs':HasSum (fun n=>a n*(exp (-pi*t*(aa N n) ^ 2) *
      (t ^ ((25:O)*D/2)+t ^ ((25:O)*(1 - D)/2))/t))
      (aL N a t*(t ^ ((25:O)*D/2)+t ^ ((25:O)*(1 - D)/2))/t):= by
     have nn:(∑' b:ℕ,a b*exp (-pi*t*(aa N b) ^ 2)) *
       ((t ^ ((25:O)*D/2)+t ^ ((25:O)*(1 - D)/2))/t)=
       aL N a t*(t ^ ((25:O)*D/2)+t ^ ((25:O)*(1 - D)/2))/t:= by
      unfold aL;ring
     rw[<-nn]
     exact k6.congr_fun fun n=>by ring
    exact hhs')
 have lb:aS N a (D:P)=((∑' n:ℕ,a n*ah D (aa N n):O):P):= by
  unfold aS
  rw[xA wW (fun t ht=>by
   have cI:0<=t:=by{linarith [show (1:O)<t from ht]};have eR:(t:P) ^ ((25:P)*(D:P)/2)=((t ^ ((25:O)*D/2):O):P):=by{rw[Bl cI];push_cast;rfl};have ea:(t:P) ^ ((25:P)*(1 - (D:P))/2)=((t ^ ((25:O)*(1 - D)/2):O):P):=by{rw[Bl cI];push_cast;rfl}
   rw[eR,ea,<-Complex.ofReal_add,<-zu,<-CM])]
  rw[integral_complex_ofReal];congr 1;rw[<-ey.tsum_eq];exact xD fun n=>integral_const_mul _ _
 unfold a9;rw[lb,kd,<-CM]
set_option maxHeartbeats 800000 in
lemma cC {N:ℕ} {C_mu D:O} {a z:ℕ->O}
  (cJ:1<=N) (iz:0<C_mu) (hσ1:11/20<=D) (hσ2:D<=23/40)
  (ha_W:aD a) (eg:aD z) (iJ:ab z<=2)
  (dn:∀n:ℕ,a n=z n+aQ N z n)
  (dc:∀r:O,(N:O)⁻¹<=r->(aC N r).Nonempty)
  (cU:Measurable (af N z))
  (c1:IntegrableOn (fun r=>r ^ (-(15:O)) * |af N z r|) (Ioi 0) volume)
  (eE:∫ r in Ioi (0:O),r ^ (-(15:O)) * |af N z r|<=C_mu*(N:O) ^ (25:ℕ)*ab z)
  (hg_all:∀r:O,0<r->
   IntegrableOn (fun t:O=>exp (-pi*t*r ^ 2) *(t ^ ((25:O)*D/2)+t ^ ((25:O)*(1 - D)/2))/t) (Ioi 1) volume/\
   0<=ah D r/\ah D r<=10082*r ^ (-(25:O)*D)/\r ^ (15:O)*ah D r<=10082)
  (d9:∀r u:O,0<r->r<=u->u<=2*r->
   0<=ah D r - ah D u/\
   ah D r - ah D u<=(2200000:O)*(u - r)*r ^ (-(25:O)*D - 1))
  (hAlb:(2:O) ^ (-(17:ℤ))*(N:O) ^ ((50:O)*D)<=az N D)
  (dI:0<az N D):
  |(∑' n:ℕ,a n*ah D (aa N n))/az N D -
   (∑n∈Ico 1 (N ^ 25),a n*ah D (aa N n))/az N D|<=
   (2 ^ (17:ℕ)*(10082*C_mu*2+2*2200000))*(N:O) ^ (-(5:O)/2):= by
 have cS:(0:O)<N:=by{exact_mod_cast cJ};set Y:ℕ:=N ^ 25;have gz:∀r:O,0<r->ah D r<=10082*r ^ (-(15:O)):=fun r hr=>by{have:=mul_le_mul_of_nonneg_left (hg_all r hr).2.2.2 (w7 hr.le (-(15:O)));rw[<-xW,<-xd hr,show -(15:O)+15=0 by{norm_num},Aw,ya] at this;linarith}
 have eh:∀r:O,0<r->(∑' p:ℕ,aj N r p*ah D (aa N p))<=10082*r ^ (-(15:O)):= by
  intro r hr;by_cases cN:r<(N:O)⁻¹
  {simp[aj,cN];positivity}
  ·
   push Not at cN;have cP:=dc r cN;have cX:(0:O)<((aC N r).card:O):=by exact_mod_cast CT.mpr cP
   rw[zW (s:=aC N r) fun p hp=>by
    simp[aj,not_lt.mpr cN,hp]]
   calc
    ∑p∈aC N r,aj N r p*ah D (aa N p) <=∑_∈aC N r,((aC N r).card:O)⁻¹ * (10082*r ^ (-(15:O))):= by
     refine yb fun p hp=>?_
     have dT:=(aP hr.le).mp hp;have ⟨fG,_⟩:=bk cJ cN dT;rw[aj,if_neg (not_lt.mpr cN),if_pos hp];gcongr
     exact (gz _ (x6 hr fG)).trans
      (mul_le_mul_of_nonneg_left (xn hr fG (by norm_num)) (by norm_num))
    _=10082*r ^ (-(15:O)):=by rw[AB,zG];field_simp [cX.ne']
 have iF:∀r:O,(N:O)⁻¹<=r->
   |ah D r -∑' p:ℕ,aj N r p*ah D (aa N p)|<=2200000*(N:O) ^ ((25:O)*D - 20)*r ^ (-(15:O)):= by
  intro r hr;have eI:0<r:=x6 (Ba.mpr cS) hr;have cP:=dc r hr;have cX:(0:O)<((aC N r).card:O):=by exact_mod_cast CT.mpr cP
  rw[zW (s:=aC N r) fun p hp=>by
   simp[aj,not_lt.mpr hr,hp]]
  have jF:∑p∈aC N r,aj N r p=1:= by
   trans∑_∈aC N r,((aC N r).card:O)⁻¹
   ·
    exact xv rfl fun p hp=>by simp[aj,not_lt.mpr hr,hp]
   {rw[AB,zG,B4 cX.ne']}
  have l2:ah D r -∑p∈aC N r,aj N r p*ah D (aa N p)=
    ∑p∈aC N r,aj N r p*(ah D r - ah D (aa N p)):= by
   simp_rw[BW];rw[yh,<-Bn,jF,ya]
  rw[l2]
  have nZ:∀p∈aC N r,
    0<=ah D r - ah D (aa N p)/\
    ah D r - ah D (aa N p)<=2200000*(N:O) ^ ((25:O)*D - 20)*r ^ (-(15:O)):= by
   intro p hp;have dT:=(aP eI.le).mp hp;have ⟨fG,hgap⟩:=bk cJ hr dT
   have mf:(1:O)<=(N:O) ^ 2*r:= by
    calc
     (1:O)=(N:O)*(N:O)⁻¹:=(B4 cS.ne').symm
     _<=(N:O)*r:=by gcongr
     _<=(N:O) ^ 2*r:=by{have qs:(1:O)<=N:=by{exact_mod_cast cJ};have tT:(N:O)<=(N:O) ^ 2:=by{nlinarith};exact xa tT eI.le}
   have rU:aa N p - r<=r:=hgap.trans (by
    calc
     r*((N:O) ^ 2*r) ^ (-5:O)<=r*1:=by{gcongr;rw[xu (by positivity)];exact zc (AG mf (by norm_num))}
     _=r:=yK r)
   have ⟨dY,nD⟩:=d9 r (aa N p) eI fG (by linarith)
   refine ⟨dY,nD.trans ?_⟩
   have uJ:r ^ (10 - 25*D)<=(N:O) ^ (25*D - 10):= by
    calc
     r ^ (10 - 25*D)<=((N:O)⁻¹) ^ (10 - 25*D):=xn (Ba.mpr cS) hr (by linarith)
     _=(N:O) ^ (25*D - 10):=by{rw[BJ cS.le,<-xu cS.le];congr 1;ring}
   calc
    2200000*(aa N p - r)*r ^ (-(25:O)*D - 1) <=2200000*(r*((N:O) ^ 2*r) ^ (-5:O))*r ^ (-(25:O)*D - 1):=by gcongr
    _=2200000*(N:O) ^ (-10:O)*r ^ (10 - 25*D)*r ^ (-(15:O)):= by
     rw[yp (xV _) eI.le,
      show (N:O) ^ 2=(N:O) ^ ((2:ℕ):O) from (w6 _ 2).symm,
      <-xi cS.le]
     have nj:r*r ^ (-5:O)*r ^ (-(25:O)*D - 1)=r ^ (10 - 25*D)*r ^ (-(15:O)):=by{have h1:=(xd eI 1 (-5:O)).symm;rw[xE] at h1;rw[h1,<-xd eI,<-xd eI];congr 1;ring}
     rw[show ((2:ℕ):O)*(-5:O)=(-10:O) by norm_num]
     linear_combination 2200000*(N:O) ^ (-10:O)*nj
    _<=2200000*(N:O) ^ (-10:O)*(N:O) ^ (25*D - 10)*r ^ (-(15:O)):=by gcongr
    _=2200000*(N:O) ^ ((25:O)*D - 20)*r ^ (-(15:O)):=by{rw[xW (2200000:O),<-xd cS];congr 2;ring}
  rw[xm (Ab fun p hp=>w4 (ao _ _ _) (nZ p hp).1)]
  calc
   ∑p∈aC N r,aj N r p*(ah D r - ah D (aa N p)) <=∑p∈aC N r,aj N r p*(2200000*(N:O) ^ ((25:O)*D - 20)*r ^ (-(15:O))):=yb fun p hp=>mul_le_mul_of_nonneg_left (nZ p hp).2 (ao _ _ _)
   _=_:=by rw[<-Bn,jF,ya]
 have nP:∀r:O,0<r->0<=ah D r:=fun r hr=>
  zU (by
   filter_upwards [w5 wW] with t ht;have cI:0<t:=by linarith [show (1:O)<t from ht]
   exact zC (w4 (xf _).le (zO (w7 cI.le _) (w7 cI.le _))) cI.le)
 have jN:∀(r:O) (p:ℕ),
   (if p.Prime/\Y<p then aj N r p else 0)=aj N r p:= by
  intro r p;by_cases hcond:p.Prime/\Y<p
  {simp[hcond]}
  ·
   rw[if_neg hcond];by_cases cN:r<(N:O)⁻¹
   {simp[aj,cN]}
   ·
    have kI:¬ bh N r p:=fun dT=>by
     have uj:(N:O)<=(N:O) ^ 2*r:= by
      calc
       (N:O)=(N:O) ^ 2*(N:O)⁻¹:=by field_simp [cS.ne']
       _<=(N:O) ^ 2*r:=mul_le_mul_of_nonneg_left (not_lt.mp cN) (xV _)
     have na:(Y:O)<=((N:O) ^ 2*r) ^ 25:=by{simp only[Y,xH];exact yc cS.le uj 25};have gV:(Y:O)<(p:O):=xr na dT.2.1;exact hcond ⟨dT.1,by exact_mod_cast gV⟩
    have lY:p ∉ aC N r:=fun h=>
     kI ((aP (Bd (Dv.mpr cS.le) (not_lt.mp cN))).mp h)
    simp[aj,cN,lY]
 have c6:∀r:O,aj N r 0=0:=fun r=>by{unfold aj;split_ifs with h1 h2;{rfl};{exact absurd h2 (fun hm=>AT (xe.mp hm).2.1)};{rfl}};have eJ:Summable (fun n:ℕ=>z n*ah D (aa N n)):=(eg.2.mul_left (10082*(N:O) ^ (30:ℕ))).of_norm_bounded fun n=>by{by_cases cL:n=0;{subst cL;simp[eg.1]};{have cR:1<=n:=xb cL;have dE:=ar cJ cR;rw[w9,xt,xm (nP _ dE)];have:=mul_le_mul_of_nonneg_left (gz _ dE) (w3 (z n));rw[am cJ cR] at this;linarith}};have ul:Summable (fun n:ℕ=>a n*ah D (aa N n)):=(ha_W.2.mul_left (10082*(N:O) ^ (30:ℕ))).of_norm_bounded fun n=>by{by_cases cL:n=0;{subst cL;simp[ha_W.1]};{have cR:1<=n:=xb cL;have dE:=ar cJ cR;rw[w9,xt,xm (nP _ dE)];have:=mul_le_mul_of_nonneg_left (gz _ dE) (w3 (a n));rw[am cJ cR] at this;linarith}};have fk:Summable (fun n:ℕ=>z n *∑' p:ℕ,aj N (aa N n) p*ah D (aa N p)):=(eg.2.mul_left (10082*(N:O) ^ (30:ℕ))).of_norm_bounded fun n=>by{by_cases cL:n=0;{subst cL;simp[eg.1]};{have cR:1<=n:=xb cL;have dE:=ar cJ cR;have gA:0<=∑' p:ℕ,aj N (aa N n) p*ah D (aa N p):=yl fun p=>by{by_cases df:p=0;{rw[df,c6,zo]};{exact w4 (ao _ _ _) (hg_all _ (ar cJ (xb df))).2.1}};rw[w9,xt,xm gA];have:=mul_le_mul_of_nonneg_left (eh _ dE) (w3 (z n));rw[am cJ cR] at this;linarith}}
 have fI:Summable (Function.uncurry fun n p:ℕ=>z n*(aj N (aa N n) p*ah D (aa N p))):= by
  have dY:Summable (Function.uncurry fun n p:ℕ=>|z n| * (aj N (aa N n) p*ah D (aa N p))):= by
   refine (BS fun np=>by
    by_cases df:np.2=0;{simp[Function.uncurry,df,c6]}
    ·
     exact w4 (w3 _) (w4 (ao _ _ _) (hg_all _ (ar cJ (xb df))).2.1)).mpr ?_
   refine ⟨fun n=>?_,?_⟩
   ·
    by_cases cN:aa N n<(N:O)⁻¹
    ·
     exact xU (s:=∅) fun p _=>by simp[aj,cN]
    {exact xU (s:=aC N (aa N n)) fun p hp=>by{simp[aj,hp]}}
   ·
    refine (eg.2.mul_left (10082*(N:O) ^ (30:ℕ))).of_nonneg_of_le (fun n=>yl fun p=>by
     by_cases df:p=0;{simp[Function.uncurry,df,c6]}
     ·
      exact w4 (w3 _) (w4 (ao _ _ _) (hg_all _ (ar cJ (xb df))).2.1)) fun n=>?_
    by_cases cL:n=0;{subst cL;simp[eg.1]};{have cR:1<=n:=xb cL;dsimp only[Function.uncurry];rw[tsum_mul_left (a:=|z n|)];have:=mul_le_mul_of_nonneg_left (eh _ (ar cJ cR)) (w3 (z n));rw[am cJ cR] at this;linarith}
  exact dY.of_norm_bounded fun np=>by{by_cases df:np.2=0;{simp[Function.uncurry,df,c6]};{simp only[Function.uncurry,w9,xt,xm (w4 (ao _ _ _) (hg_all _ (ar cJ (xb df))).2.1),le_rfl]}}
 have f5:IntegrableOn (fun r:O=>af N z r *∑' p:ℕ,aj N r p*ah D (aa N p)) (Ioi 0) volume/\
   HasSum (fun p:ℕ=>∫ r in Ioi (0:O),af N z r*(aj N r p*ah D (aa N p)))
    (∫ r in Ioi (0:O),af N z r *∑' p:ℕ,aj N r p*ah D (aa N p)):= by
  have op:Measurable (fun r:O=>∑' p:ℕ,(if 0<r then aj N r p else 0)*ah D (aa N p)):=xy fun p=>(a8 N p).mul_const _
  have mZ:IntegrableOn (fun r:O=>af N z r *∑' p:ℕ,aj N r p*ah D (aa N p)) (Ioi 0) volume:= by
   refine (c1.const_mul 10082).mono' ?_ ?_
   ·
    exact (cU.mul op).aestronglyMeasurable.congr (by
     filter_upwards [w5 wW] with r hr;dsimp only[Pi.mul_apply]
     congr 1;exact xD fun p=>by rw[if_pos (show 0<r from hr)])
   ·
    filter_upwards [w5 wW] with r hr;have eI:0<r:=hr;have gA:0<=∑' p:ℕ,aj N r p*ah D (aa N p):=yl fun p=>by{by_cases df:p=0;{rw[df,c6,zo]};{exact w4 (ao _ _ _) (hg_all _ (ar cJ (xb df))).2.1}};rw[w9,xt,xm gA]
    calc
     |af N z r| *∑' p:ℕ,aj N r p*ah D (aa N p) <=|af N z r| * (10082*r ^ (-(15:O))):=mul_le_mul_of_nonneg_left (eh r eI) (w3 _)
     _=10082*(r ^ (-(15:O)) * |af N z r|):=by ring
  refine ⟨mZ,?_⟩
  have fr:∀r:O,0<r->∀f:ℕ->O,(∀p,aj N r p=0->f p=0)->
    Summable f:=fun r hr f hf=>by
   by_cases cN:r<(N:O)⁻¹;{exact xU (s:=∅) fun p _=>hf p (by simp[aj,cN])}
   ·
    exact xU (s:=aC N r) fun p hp=>
     hf p (by simp[aj,hp])
  have lT:=hasSum_integral_of_dominated_convergence (μ:=volume.restrict (Ioi (0:O)))
   (F:=fun p r=>af N z r*(aj N r p*ah D (aa N p)))
   (bound:=fun p r=>|af N z r| * (aj N r p*ah D (aa N p)))
   (fun p=>(cU.aestronglyMeasurable.mul ((a8 N p).mul_const _).aestronglyMeasurable).congr (by
    filter_upwards [w5 wW] with r hr;change _*((if 0<r then aj N r p else 0)*_)=_*(aj N r p*_)
    rw[if_pos (show 0<r from hr)]))
   (fun p=>by
    filter_upwards [w5 wW] with r hr;rw[w9,xt];by_cases df:p=0
    {simp[df,c6]}
    ·
     rw[xm (w4 (ao _ _ _) (hg_all _ (ar cJ (xb df))).2.1)])
   (by
    filter_upwards [w5 wW] with r hr
    exact fr r hr _ fun p hp=>by simp[hp])
   (by
    refine (c1.const_mul 10082).mono'
     ((cU.abs.mul op).aestronglyMeasurable.congr (by
      filter_upwards [w5 wW] with r hr;change |af N z r| * (∑' p:ℕ,(if 0<r then aj N r p else 0)*_)=_
      rw[<-tsum_mul_left];exact xD fun p=>by
       rw[if_pos (show 0<r from hr)])) ?_
    filter_upwards [w5 wW] with r hr;have eI:0<r:=hr
    rw[xs (yl fun p=>by
     by_cases df:p=0;{simp[df,c6]}
     ·
      exact w4 (w3 _) (w4 (ao _ _ _) (hg_all _ (ar cJ (xb df))).2.1))]
    rw[tsum_mul_left]
    calc
     |af N z r| *∑' p:ℕ,aj N r p*ah D (aa N p) <=|af N z r| * (10082*r ^ (-(15:O))):=mul_le_mul_of_nonneg_left (eh r eI) (w3 _)
     _=10082*(r ^ (-(15:O)) * |af N z r|):=by ring)
   (by
    filter_upwards [w5 wW] with r hr
    have hs:=fr r hr (fun p=>aj N r p*ah D (aa N p)) fun p hp=>by rw[hp,zo]
    exact hs.hasSum.mul_left (af N z r))
  exact lT
 have hdecomp:∑' n:ℕ,a n*ah D (aa N n)=
   (∑' n:ℕ,z n*(ah D (aa N n) -∑' p:ℕ,aj N (aa N n) p*ah D (aa N p))) -
   ∫ r in Ioi (0:O),af N z r *∑' p:ℕ,aj N r p*ah D (aa N p):= by
  have d8:∀n:ℕ,a n*ah D (aa N n)=
    z n*ah D (aa N n) -
    (∑' k:ℕ,z k*(aj N (aa N k) n*ah D (aa N n))) -
    (∫ r in Ioi (0:O),af N z r*(aj N r n*ah D (aa N n))):= by
   intro n;rw[dn n,BF,sub_eq_add_neg,sub_eq_add_neg,add_assoc];congr 1;by_cases hcond:n.Prime/\Y<n
   ·
    have rl:aQ N z n=
      -(∑' k:ℕ,z k*aj N (aa N k) n) -
      ∫ r in Ioi (0:O),af N z r*aj N r n:= by
     unfold aQ;rw[if_pos (by simpa[Y] using hcond)]
    rw[rl,DZ,neg_mul]
    have h1:(∑' k:ℕ,z k*aj N (aa N k) n)*ah D (aa N n)=
      ∑' k:ℕ,z k*(aj N (aa N k) n*ah D (aa N n)):= by
     rw[<-Av];exact xD fun k=>by ring
    have h2:(∫ r in Ioi (0:O),af N z r*aj N r n)*ah D (aa N n)=
      ∫ r in Ioi (0:O),af N z r*(aj N r n*ah D (aa N n)):= by
     rw[<-Ad];exact xA wW fun r _=>by ring
    rw[h1,h2];ring
   {have uf:∀r:O,aj N r n=0:=fun r=>by{have:=jN r n;simp[hcond] at this;exact this.symm};have qV:aQ N z n=0:=by{unfold aQ;rw[if_neg (by simpa[Y] using hcond)]};simp[qV,uf]}
  have nF:Summable (fun n:ℕ=>∑' k:ℕ,z k*(aj N (aa N k) n*ah D (aa N n))):= by
   have gb:Summable (fun np:ℕ × ℕ=>z np.2*(aj N (aa N np.2) np.1*ah D (aa N np.1))):=(Equiv.prodComm ℕ ℕ).summable_iff.mpr fI;have qB:Summable (fun np:ℕ × ℕ=>|z np.2| * (aj N (aa N np.2) np.1*ah D (aa N np.1))):=gb.norm.congr fun np=>by{by_cases df:np.1=0;{simp[df,c6]};{rw[w9,xt,xm (w4 (ao _ _ _) (hg_all _ (ar cJ (xb df))).2.1)]}}
   have dO:=(BS (f:=fun np:ℕ × ℕ=>|z np.2| * (aj N (aa N np.2) np.1*ah D (aa N np.1)))
    fun np=>by
     by_cases df:np.1=0;{simp[df,c6]}
     ·
      exact w4 (w3 _) (w4 (ao _ _ _) (hg_all _ (ar cJ (xb df))).2.1)).mp qB
   refine dO.2.of_norm_bounded fun n=>?_
   have fa:Summable (fun k:ℕ=>|z k| * (aj N (aa N k) n*ah D (aa N n))):=dO.1 n;have hsn':Summable (fun k:ℕ=>‖z k*(aj N (aa N k) n*ah D (aa N n))‖):=fa.congr fun k=>by{by_cases df:n=0;{simp[df,c6]};{rw[w9,xt,xm (w4 (ao _ _ _) (hg_all _ (ar cJ (xb df))).2.1)]}}
   exact (xZ hsn').trans_eq (xD fun k=>by
    by_cases df:n=0;{simp[df,c6]}
    ·
     rw[w9,xt,xm (w4 (ao _ _ _) (hg_all _ (ar cJ (xb df))).2.1)])
  have r1:Summable (fun n:ℕ=>∫ r in Ioi (0:O),af N z r*(aj N r n*ah D (aa N n))):=f5.2.summable
  have tF:∑' n:ℕ,∑' k:ℕ,z k*(aj N (aa N k) n*ah D (aa N n))=
    ∑' k:ℕ,z k *∑' n:ℕ,aj N (aa N k) n*ah D (aa N n):= by
   rw[fI.tsum_comm];exact xD fun k=>tsum_mul_left
  simp_rw[d8];rw[Summable.tsum_sub (eJ.sub nF) r1,Summable.tsum_sub eJ nF,tF,f5.2.tsum_eq,<-Summable.tsum_sub eJ fk]
  congr 1;exact xD fun n=>by ring
 have lW:(∑' n:ℕ,z n*(ah D (aa N n) -∑' p:ℕ,aj N (aa N n) p*ah D (aa N p))) -
   (∑n∈Ico 1 Y,a n*ah D (aa N n))=
   ∑' m:ℕ,z (Y+m)*(ah D (aa N (Y+m)) -∑' p:ℕ,aj N (aa N (Y+m)) p*ah D (aa N p)):= by
  have iS:=eJ.sub fk
  have hs_all':Summable (fun n:ℕ=>z n*(ah D (aa N n) -∑' p:ℕ,aj N (aa N n) p*ah D (aa N p))):=iS.congr fun n=>by ring
  rw[<-hs_all'.sum_add_tsum_nat_add Y]
  have ow:∑n∈range Y,z n*(ah D (aa N n) -∑' p:ℕ,aj N (aa N n) p*ah D (aa N p))=
    ∑n∈Ico 1 Y,a n*ah D (aa N n):= by
   have ux:1<=Y:=Dw 25 N cJ
   rw[show range Y=insert 0 (Ico 1 Y) by ext n;simp only[xJ,y2,xC];omega]
   rw[yQ (by simp),eg.1,zo,zero_add]
   refine xv rfl fun n hn=>?_
   have ⟨cR,hnY⟩:=xC.mp hn;have cN:aa N n<(N:O)⁻¹:=(bo cJ cR).mpr hnY
   have qV:aQ N z n=0:=by{unfold aQ;rw[if_neg (fun h=>by omega)]}
   have v2:a n=z n:=by{rw[dn n,qV,add_zero]};simp[aj,cN,v2]
  rw[ow,add_sub_cancel_left]
  exact xD fun m=>by rw[AM]
 have hdisc_bd:|∑' m:ℕ,z (Y+m)*(ah D (aa N (Y+m)) -∑' p:ℕ,aj N (aa N (Y+m)) p*ah D (aa N p))|<=
   2200000*2*(N:O) ^ ((25:O)*D+10):= by
  have qu:Summable (fun m:ℕ=>z (Y+m)*(ah D (aa N (Y+m)) -∑' p:ℕ,aj N (aa N (Y+m)) p*ah D (aa N p))):=by{have dl:Summable (fun n:ℕ=>z n*(ah D (aa N n) -∑' p:ℕ,aj N (aa N n) p*ah D (aa N p))):=(eJ.sub fk).congr fun n=>(BW _ _ _).symm;exact dl.comp_injective (add_right_injective Y)}
  have iO:∀m:ℕ,|z (Y+m)*(ah D (aa N (Y+m)) -∑' p:ℕ,aj N (aa N (Y+m)) p*ah D (aa N p))|<=
    2200000*(N:O) ^ ((25:O)*D+10)*(|z (Y+m)| * ag (Y+m)):= by
   intro m;have fY:1<=Y+m:=by{have:=Ao (by omega:0<N) 25;omega};have f0:(N:O)⁻¹<=aa N (Y+m):=not_lt.mp fun cN=>by{have:=(bo cJ fY).mp cN;omega};rw[xt]
   calc
    |z (Y+m)| * |ah D (aa N (Y+m)) -∑' p:ℕ,aj N (aa N (Y+m)) p*ah D (aa N p)| <=|z (Y+m)| * (2200000*(N:O) ^ ((25:O)*D - 20)*(aa N (Y+m)) ^ (-(15:O))):=mul_le_mul_of_nonneg_left (iF _ f0) (w3 _)
    _=2200000*(N:O) ^ ((25:O)*D+10)*(|z (Y+m)| * ag (Y+m)):=by{rw[am cJ fY,show (N:O) ^ (30:ℕ)=(N:O) ^ ((30:ℕ):O) from (w6 _ 30).symm];have ut:(N:O) ^ ((25:O)*D - 20)*(N:O) ^ ((30:ℕ):O)=(N:O) ^ ((25:O)*D+10):=by{rw[<-xd cS];congr 1;norm_num;ring};linear_combination 2200000 * |z (Y+m)| * ag (Y+m)*ut}
  have rQ:Summable (fun m:ℕ=>|z (Y+m)| * ag (Y+m)):=by simpa only[AM] using (yO Y).mpr eg.2
  have kM:∑' m:ℕ,|z (Y+m)| * ag (Y+m)<=ab z:= by
   unfold ab;rw[<-eg.2.sum_add_tsum_nat_add Y];have dY:0<=∑n∈range Y,|z n| * ag n:=Ab fun n _=>w4 (w3 _) (ad _)
   have cK:(∑' m:ℕ,|z (Y+m)| * ag (Y+m))=∑' m:ℕ,|z (m+Y)| * ag (m+Y):=xD fun m=>by rw[AM]
   linarith
  calc
   _<=∑' m:ℕ,|z (Y+m)*(ah D (aa N (Y+m)) -∑' p:ℕ,aj N (aa N (Y+m)) p*ah D (aa N p))|:=by simpa only[w9] using xZ qu.norm
   _<=∑' m:ℕ,2200000*(N:O) ^ ((25:O)*D+10)*(|z (Y+m)| * ag (Y+m)):=(qu.norm.congr fun _=>w9 _).tsum_le_tsum iO (rQ.mul_left _)
   _=2200000*(N:O) ^ ((25:O)*D+10) *∑' m:ℕ,|z (Y+m)| * ag (Y+m):=tsum_mul_left
   _<=2200000*(N:O) ^ ((25:O)*D+10)*2:=by{gcongr;exact kM.trans iJ}
   _=_:=by ring
 have iG:|∫ r in Ioi (0:O),af N z r *∑' p:ℕ,aj N r p*ah D (aa N p)|<=
   10082*C_mu*2*(N:O) ^ (25:ℕ):= by
  calc
   _<=∫ r in Ioi (0:O),‖af N z r *∑' p:ℕ,aj N r p*ah D (aa N p)‖:=norm_integral_le_integral_norm _
   _<=∫ r in Ioi (0:O),10082*(r ^ (-(15:O)) * |af N z r|):= by
    refine BT (xc fun _=>xM _)
     (c1.const_mul 10082) ?_
    filter_upwards [w5 wW] with r hr;have eI:0<r:=hr;have gA:0<=∑' p:ℕ,aj N r p*ah D (aa N p):=yl fun p=>by{by_cases df:p=0;{simp[df,c6]};{exact w4 (ao _ _ _) (hg_all _ (ar cJ (xb df))).2.1}};rw[w9,xt,xm gA];have:=mul_le_mul_of_nonneg_left (eh r eI) (w3 (af N z r));linarith
   _=10082 * ∫ r in Ioi (0:O),r ^ (-(15:O)) * |af N z r|:=integral_const_mul _ _
   _<=10082*(C_mu*(N:O) ^ (25:ℕ)*2):=by{gcongr;exact eE.trans (mul_le_mul_of_nonneg_left iJ (by positivity))}
   _=_:=by ring
 rw[<-sub_div,BZ,xw dI,hdecomp,
  show (∑' n:ℕ,z n*(ah D (aa N n) -∑' p:ℕ,aj N (aa N n) p*ah D (aa N p))) -
   (∫ r in Ioi (0:O),af N z r *∑' p:ℕ,aj N r p*ah D (aa N p)) -
   ∑n∈Ico 1 Y,a n*ah D (aa N n)=
   ((∑' n:ℕ,z n*(ah D (aa N n) -∑' p:ℕ,aj N (aa N n) p*ah D (aa N p))) -
    ∑n∈Ico 1 Y,a n*ah D (aa N n)) -
   ∫ r in Ioi (0:O),af N z r *∑' p:ℕ,aj N r p*ah D (aa N p) by ring,
  lW]
 have m6:|(∑' m:ℕ,z (Y+m)*(ah D (aa N (Y+m)) -∑' p:ℕ,aj N (aa N (Y+m)) p*ah D (aa N p))) -
   ∫ r in Ioi (0:O),af N z r *∑' p:ℕ,aj N r p*ah D (aa N p)|<=
   (10082*C_mu*2+2*2200000)*(N:O) ^ (50*D - 5/2):= by
  have oo:(N:O) ^ ((25:O)*D+10)<=(N:O) ^ (50*D - 5/2):=w2 (by exact_mod_cast cJ) (by linarith);have vV:(N:O) ^ (25:ℕ)<=(N:O) ^ (50*D - 5/2):=by{rw[<-w6 (N:O) 25];exact w2 (by exact_mod_cast cJ) (by linarith)}
  calc
   _<=_+_:=BY _ _
   _<=2200000*2*(N:O) ^ ((25:O)*D+10)+10082*C_mu*2*(N:O) ^ (25:ℕ):=xL hdisc_bd iG
   _<=2200000*2*(N:O) ^ (50*D - 5/2)+10082*C_mu*2*(N:O) ^ (50*D - 5/2):=by gcongr
   _=_:=by ring
 calc
  _<=((10082*C_mu*2+2*2200000)*(N:O) ^ (50*D - 5/2)) /
    ((2:O) ^ (-(17:ℤ))*(N:O) ^ ((50:O)*D)):=
   zx (by positivity) m6 (by positivity) hAlb
  _=(2 ^ (17:ℕ)*(10082*C_mu*2+2*2200000)) *
    ((N:O) ^ (50*D - 5/2)/(N:O) ^ ((50:O)*D)):= by
   rw[show ((2:O) ^ (-(17:ℤ)))=((2:O) ^ (17:ℕ))⁻¹ by norm_num];field_simp
  _=(2 ^ (17:ℕ)*(10082*C_mu*2+2*2200000))*(N:O) ^ (-(5:O)/2):=by{rw[<-zh cS];congr 2;ring}
set_option maxHeartbeats 800000 in
lemma cx {N:ℕ} {D:O} (spc:Finset ℕ) (v u:ℕ->O)
  (iM:1024<=N) (hσ1:11/20<=D) (hσ2:D<=23/40)
  (dk:spc.card=N ^ 9)
  (cM:∀p∈spc,Nat.Prime p/\((N ^ 16:ℕ):O)<(p:O)/\
   (p:O)<=((N ^ 16:ℕ):O)+((N ^ 16:ℕ):O) ^ ((4:O)/5))
  (ku:∀n:ℕ,v n=if n∈spc then -1 else 0)
  (fQ:∀n:ℕ,¬ (Nat.Prime n/\N ^ 25<n)->u n=0)
  (hAlb:(2:O) ^ (-(17:ℤ))*(N:O) ^ ((50:O)*D)<=az N D)
  (hAub_ref:az N (1 - D)<=5041*(N:O) ^ ((50:O)*(1 - D)))
  (dI:0<az N D):
  |(∑n∈Ico 1 (N ^ 25),aG (fun k=>v k+u k) n*ah D (aa N n))/az N D -
   (∑' k:ℕ,((k+1:ℕ):O) ^ (-(25:O)*D))*(1 - (N:O) ^ (9 - 16*D))|<=
   (2 ^ (17:ℕ)*(2*10082+5041*4+2)+20000)*(N:O) ^ (-(5:O)/2):= by
 have cJ:1<=N:=by{omega};have cS:(0:O)<N:=by{exact_mod_cast cJ};set c:ℕ->O:=fun n=>v n+u n;set a:ℕ->O:=aG c;set Y:ℕ:=N ^ 25
 have ed:∀(K:ℕ) (α:O),1<=K->10<=α->
   Summable (fun m:ℕ=>((K+m:ℕ):O) ^ (-α))/\
   ∑' m:ℕ,((K+m:ℕ):O) ^ (-α)<=2*(K:O) ^ (-(α - 1)):= by
  intro K α hK hα;have r6:(0:O)<K:=by{exact_mod_cast hK};have fl:Summable (fun m:ℕ=>(((K+m:ℕ):O) ^ (2:ℕ))⁻¹):=by simpa only[B1,AM] using (yO K).mpr (DF.mpr (by norm_num:1<2))
  have iO:∀m:ℕ,((K+m:ℕ):O) ^ (-α)<=
    (K:O) ^ (-(α - 2))*(((K+m:ℕ):O) ^ (2:ℕ))⁻¹:= by
   intro m;have l1:(0:O)<((K+m:ℕ):O):=by{exact_mod_cast (by omega:0<K+m)};have uk:(K:O)<=((K+m:ℕ):O):=by exact_mod_cast (by omega:K<=K+m)
   calc
    ((K+m:ℕ):O) ^ (-α) =((K+m:ℕ):O) ^ (-(α - 2))*((K+m:ℕ):O) ^ (-2:O):=by{rw[<-xd l1];congr 1;ring}
    _<=(K:O) ^ (-(α - 2))*((K+m:ℕ):O) ^ (-2:O):=xa (xn r6 uk (by linarith)) (by positivity)
    _=(K:O) ^ (-(α - 2))*(((K+m:ℕ):O) ^ (2:ℕ))⁻¹:=by{rw[show (-2:O)=-((2:ℕ):O) by{norm_num},xu l1.le,w6]}
  have hs_α:Summable (fun m:ℕ=>((K+m:ℕ):O) ^ (-α)):=(fl.mul_left _).of_nonneg_of_le (fun _=>by positivity) iO
  refine ⟨hs_α,?_⟩
  have sw:∑' m:ℕ,(((K+m:ℕ):O) ^ (2:ℕ))⁻¹<=2*(K:O)⁻¹:= by
   refine fl.tsum_le_of_sum_le fun S=>?_
   have jD:∀M:ℕ,∑m∈range M,(((K+m:O)*(K+m+1:O))⁻¹)=
     (K:O)⁻¹ - ((K+M:O))⁻¹:= by
    intro M;induction M with
    | zero=>simp
    | succ r ihr=>
     rw[Ch,ihr];push_cast
     field_simp [show (K:O)+r≠0 by positivity,show (K:O)+r+1≠0 by positivity];ring
   set M:=S.sup id+1
   have qC:∑m∈S,(((K+m:ℕ):O) ^ (2:ℕ))⁻¹<=
     ∑m∈range M,(((K+m:ℕ):O) ^ (2:ℕ))⁻¹:=
    yr (fun m hm=>xJ.mpr (by
     have cZ:m<=S.sup id:=Am (f:=id) hm;omega)) (fun _ _ _=>by positivity)
   refine qC.trans ?_
   cases M with
   | zero=>simp
   | succ M'=>
    rw[sum_range_succ']
    have uD:(((K+0:ℕ):O) ^ (2:ℕ))⁻¹<=(K:O)⁻¹:= by
     simp only[Nat.add_zero];exact yv r6 (by nlinarith [show (1:O)<=K by exact_mod_cast hK])
    have uI:∑m∈range M',(((K+(m+1):ℕ):O) ^ (2:ℕ))⁻¹<=(K:O)⁻¹:= by
     calc
      _<=∑m∈range M',(((K+m:O)*(K+m+1:O))⁻¹):= by
       refine yb fun m _=>yv (by positivity) ?_
       push_cast;nlinarith [show (0:O)<=m by positivity]
      _=(K:O)⁻¹ - ((K+M':O))⁻¹:=jD M'
      _<=(K:O)⁻¹:=by linarith [show (0:O)<=((K+M':O))⁻¹ by positivity]
    linarith
  calc
   ∑' m:ℕ,((K+m:ℕ):O) ^ (-α) <=∑' m:ℕ,(K:O) ^ (-(α - 2))*(((K+m:ℕ):O) ^ (2:ℕ))⁻¹:=hs_α.tsum_le_tsum iO (fl.mul_left _)
   _=(K:O) ^ (-(α - 2)) *∑' m:ℕ,(((K+m:ℕ):O) ^ (2:ℕ))⁻¹:=tsum_mul_left
   _<=(K:O) ^ (-(α - 2))*(2*(K:O)⁻¹):=mul_le_mul_of_nonneg_left sw (by positivity)
   _=2*(K:O) ^ (-(α - 1)):=by{have h1:(K:O) ^ (-(α - 2))*(K:O)⁻¹=(K:O) ^ (-(α - 1)):=by{rw[<-Ap (K:O),<-xd r6];congr 1;ring};linarith}
 have mI:∀e:ℕ,au 0 e=if 25∣e then 1 else 0:= by
  intro e
  induction e using Di with
  | ind e ih=>
   cases e with
   | zero=>simp[au]
   | succ k=>
    rw[au,zo,CR];simp only[zo,ite_self,Cb,zero_add];by_cases fh:25<=k+1
    {rw[if_pos fh,ih (k+1 - 25) (by omega)];have:25∣k+1<->25∣k+1 - 25:=by{constructor;{intro ⟨q,hq⟩;exact ⟨q - 1,by omega⟩};{intro ⟨q,hq⟩;exact ⟨q+1,by omega⟩}};simp[this]};{rw[if_neg fh,if_neg (fun hd=>fh (z1 (by omega) hd))]}
 set S1:Finset ℕ:=(Ico 1 N).image (fun k=>k ^ 25)
 set S2:Finset ℕ:=spc.biUnion fun p=>
  ((Ico 1 N).filter (fun k=>p*k ^ 25<Y)).image (fun k=>p*k ^ 25)
 have jl:Disjoint S1 S2:= by
  rw[Cq];intro n h1 h2;obtain ⟨k,_,rfl⟩:=xX.mp h1;obtain ⟨p,hp,cT⟩:=AU.mp h2;obtain ⟨j,_,cK⟩:=xX.mp cT;have cQ:p.Prime:=(cM p hp).1;have mh:p∣k:=cQ.dvd_of_dvd_pow ⟨j ^ 25,cK.symm⟩;have uH:1<=k:=by{obtain ⟨k',hk',hk'eq⟩:=xX.mp h1;have:=zI (by norm_num:25≠0) hk'eq;subst this;exact (xC.mp hk').1};have gV:((N ^ 16:ℕ):O)<(p:O):=(cM p hp).2.1
  have tG:N<p:= by
   have:N<=N ^ 16:=Bp (by omega) (by norm_num)
   have:N ^ 16<p:=by exact_mod_cast gV
   omega
  have s9:k<N:=by{have d7:=(xX.mp h1).choose_spec;have sx:(xX.mp h1).choose ^ 25=k ^ 25:=d7.2;have te:(xX.mp h1).choose=k:=zI (by norm_num:25≠0) sx;rw[<-te];exact (xC.mp d7.1).2};have:p<=k:=z1 (by omega) mh;omega
 have iP:∀n∈Ico 1 Y,
   a n=if n∈S1 then 1 else if n∈S2 then -1 else 0:= by
  intro n hn;have ⟨cR,hnY⟩:=xC.mp hn;have f2:∀q∈n.primeFactors,c q=if q∈spc then -1 else 0:=fun q hq=>by{have vr:q<Y:=xr (z1 (by omega) (Ar hq)) hnY;simp[c,ku,fQ q (fun h=>not_lt.mpr vr.le h.2)]}
  have ip:a n=∏q∈n.primeFactors,au (if q∈spc then -1 else 0) (n.factorization q):= by
   simp only[a,aG,if_neg (by omega:n≠0)]
   exact zN rfl fun q hq=>by rw[f2 q hq]
  have jB:(∀q∈n.primeFactors,25∣n.factorization q)<->n∈S1:= by
   constructor
   ·
    intro hdiv;set k:ℕ:=∏q∈n.primeFactors,q ^ (n.factorization q/25)
    have mU:k ^ 25=n:= by
     simp only[k];have:=AV (by omega:n≠0);rw[Finsupp.prod,BB] at this
     conv_rhs=>rw[<-this]
     rw[<-Finset.prod_pow]
     refine zN rfl fun q hq=>?_
     rw[<-pow_mul,CK (hdiv q hq)]
    have d7:1<=k:=xb fun h0=>by rw[h0,Ep (by norm_num)] at mU;omega
    have jo:k<N:= by
     by_contra f0;push Not at f0
     have:Y<=n:=by rw[<-mU];exact CA f0 25
     omega
    exact xX.mpr ⟨k,xC.mpr ⟨d7,jo⟩,mU⟩
   {intro cT q hq;obtain ⟨k,_,rfl⟩:=xX.mp cT;have us:=De hq;rw[Ek,Finsupp.smul_apply,zX];exact DL 25 _}
  have sC:(n.primeFactors.filter (·∈spc)).card<=1:= by
   by_contra eb;push Not at eb;obtain ⟨p1,eR,p2,ea,cP⟩:=Finset.one_lt_card.mp (by omega:1<(n.primeFactors.filter (·∈spc)).card);have ⟨hp1f,hp1s⟩:=xe.mp eR;have ⟨hp2f,hp2s⟩:=xe.mp ea
   have hdvd:p1*p2∣n:=(Nat.Coprime.mul_dvd_of_dvd_of_dvd
    ((Nat.coprime_primes (cM p1 hp1s).1 (cM p2 hp2s).1).mpr cP)
    (Ar hp1f) (Ar hp2f))
   have mT:p1*p2<=n:=z1 (by omega) hdvd;have h1:N ^ 16<p1:=by{exact_mod_cast (cM p1 hp1s).2.1};have h2:N ^ 16<p2:=by{exact_mod_cast (cM p2 hp2s).2.1};have h3:Y<=N ^ 16*N ^ 16:=by{simp only[Y,<-BE];exact Cn cJ (by norm_num)};have:N ^ 16*N ^ 16<p1*p2:=DC h1 h2;omega
  by_cases hhas_p:∃p∈n.primeFactors,p∈spc
  ·
   obtain ⟨p,iV,iX⟩:=hhas_p;have cQ:=(cM p iX).1
   have qc:n ∉ S1:=fun dj=>by
    obtain ⟨k,hk,rfl⟩:=xX.mp dj;have mh:p∣k:=cQ.dvd_of_dvd_pow (Ar iV);have d7:=(xC.mp hk).1;have jo:=(xC.mp hk).2
    have pf:N<p:= by
     have:N<=N ^ 16:=Bp (by omega) (by norm_num)
     have:N ^ 16<p:=by exact_mod_cast (cM p iX).2.1
     omega
    have:=z1 (by omega) mh;omega
   have gh:n.factorization p=1:=by{have c8:1<=n.factorization p:=xb (Finsupp.mem_support_iff.mp (BB n ▸ iV));by_contra lG;have ts:2<=n.factorization p:=by{omega};have eZ:p ^ 2∣n:=(Nat.pow_dvd_pow p ts).trans (Nat.ordProj_dvd n p);have mT:p ^ 2<=n:=z1 (by omega) eZ;have h1:N ^ 16<p:=by{exact_mod_cast (cM p iX).2.1};have h3:Y<=N ^ 16*N ^ 16:=by{simp only[Y,<-BE];exact Cn cJ (by norm_num)};have:N ^ 16*N ^ 16<p*p:=DC h1 h1;rw[sq] at mT;omega}
   have oG:∀q∈n.primeFactors,q∈spc->q=p:=fun q hqf hqs=>by
    by_contra cP
    have:2<=(n.primeFactors.filter (·∈spc)).card:=Finset.one_lt_card.mpr
     ⟨q,xe.mpr ⟨hqf,hqs⟩,p,xe.mpr ⟨iV,iX⟩,cP⟩
    omega
   rw[if_neg qc,ip,<-mul_prod_erase n.primeFactors _ iV,if_pos iX,gh,cc]
   have ji:∏q∈n.primeFactors.erase p,au (if q∈spc then -1 else 0) (n.factorization q)=
     if∀q∈n.primeFactors.erase p,25∣n.factorization q then 1 else 0:= by
    have q2:∀q∈n.primeFactors.erase p,
      au (if q∈spc then -1 else 0) (n.factorization q)=if 25∣n.factorization q then 1 else 0:= by
     intro q hq;have dd:q ∉ spc:=fun hs=>(DO.mp hq).1 (oG q (DO.mp hq).2 hs);rw[if_neg dd,mI]
    rw[zN rfl q2];by_cases dl:∀q∈n.primeFactors.erase p,25∣n.factorization q
    {rw[if_pos dl];exact Es fun q hq=>if_pos (dl q hq)};{rw[if_neg dl];push Not at dl;obtain ⟨q,hq,su⟩:=dl;exact prod_eq_zero hq (if_neg su)}
   rw[ji]
   have ju:(∀q∈n.primeFactors.erase p,25∣n.factorization q)<->n∈S2:= by
    constructor
    ·
     intro hdiv;set k:ℕ:=∏q∈n.primeFactors.erase p,q ^ (n.factorization q/25)
     have iU:p*k ^ 25=n:= by
      have:=AV (by omega:n≠0);rw[Finsupp.prod,BB] at this;rw[<-this,<-mul_prod_erase n.primeFactors _ iV,gh,BD];congr 1;simp only[k];rw[<-Finset.prod_pow]
      refine zN rfl fun q hq=>?_
      rw[<-pow_mul,CK (hdiv q hq)]
     have d7:1<=k:=xb fun h0=>by rw[h0,Ep (by norm_num),yz] at iU;omega
     have jo:k<N:= by
      by_contra f0;push Not at f0
      have:Y<=n:=by rw[<-iU];exact (CA f0 25).trans (Nat.le_mul_of_pos_left _ cQ.pos)
      omega
     exact AU.mpr ⟨p,iX,xX.mpr
      ⟨k,xe.mpr ⟨xC.mpr ⟨d7,jo⟩,by rw[iU];exact hnY⟩,iU⟩⟩
    ·
     intro cT q hq;obtain ⟨p',hp',hmem'⟩:=AU.mp cT;obtain ⟨k,_,cK⟩:=xX.mp hmem'
     have hp'eq:p'=p:=oG p' (x8.mpr
      ⟨(cM p' hp').1,⟨k ^ 25,cK.symm⟩,by omega⟩) hp'
     subst hp'eq;have t9:q≠p':=(DO.mp hq).1;have us:=De (DO.mp hq).2
     rw[<-cK,B8 cQ.ne_zero (by
      intro h0;rw[h0,yz] at cK;omega),Finsupp.add_apply,
      cQ.factorization,Ek,Finsupp.smul_apply,zX]
     rw[show (Finsupp.single p' 1) q=0 from Finsupp.single_eq_of_ne t9,zero_add];exact DL 25 _
   by_cases dl:∀q∈n.primeFactors.erase p,25∣n.factorization q;{rw[if_pos dl,if_pos (ju.mp dl),yK]};{rw[if_neg dl,if_neg (fun hm=>dl (ju.mpr hm)),yz]}
  ·
   push Not at hhas_p;have o1:n ∉ S2:=fun fl=>by{obtain ⟨p,iX,hm⟩:=AU.mp fl;obtain ⟨k,_,cK⟩:=xX.mp hm;exact hhas_p p (x8.mpr ⟨(cM p iX).1,⟨k ^ 25,cK.symm⟩,by omega⟩) iX};rw[ip]
   have q2:∀q∈n.primeFactors,au (if q∈spc then -1 else 0) (n.factorization q)=
     if 25∣n.factorization q then 1 else 0:=fun q hq=>by
    rw[if_neg (hhas_p q hq),mI]
   rw[zN rfl q2];by_cases dl:∀q∈n.primeFactors,25∣n.factorization q
   {rw[if_pos (jB.mp dl)];exact Es fun q hq=>if_pos (dl q hq)};{rw[if_neg (fun dj=>dl (jB.mpr dj)),if_neg o1];push Not at dl;obtain ⟨q,hq,su⟩:=dl;exact prod_eq_zero hq (if_neg su)}
 have gs:S1⊆Ico 1 Y:=fun n hn=>by{obtain ⟨k,hk,rfl⟩:=xX.mp hn;have ⟨d7,jo⟩:=xC.mp hk;exact xC.mpr ⟨C8 d7,Nat.pow_lt_pow_left jo (by norm_num)⟩};have gl:S2⊆Ico 1 Y:=fun n hn=>by{obtain ⟨p,hp,hm⟩:=AU.mp hn;obtain ⟨k,hk,rfl⟩:=xX.mp hm;have ⟨hkI,cN⟩:=xe.mp hk;exact xC.mpr ⟨Nat.mul_pos (cM p hp).1.pos (Ao (xC.mp hkI).1 _),cN⟩}
 have mx:∑n∈Ico 1 Y,a n*ah D (aa N n)=
   (∑n∈S1,ah D (aa N n)) - (∑n∈S2,ah D (aa N n)):= by
  rw[<-At (union_subset gs gl) (fun n hn dd=>by
   rw[iP n hn];simp only[Finset.mem_union,not_or] at dd
   simp[dd.1,dd.2])]
  rw[sum_union jl]
  have h1:∑n∈S1,a n*ah D (aa N n)=∑n∈S1,ah D (aa N n):=xv rfl fun n hn=>by rw[iP n (gs hn),if_pos hn,ya]
  have h2:∑n∈S2,a n*ah D (aa N n)=-(∑n∈S2,ah D (aa N n)):= by
   rw[<-sum_neg_distrib]
   refine xv rfl fun n hn=>?_
   have cR:n ∉ S1:=Finset.disjoint_right.mp jl hn;rw[iP n (gl hn),if_neg cR,if_pos hn,C9]
  rw[h1,h2];ring
 have fA:∀n∈Ico 1 Y,
   |ah D (aa N n) - az N D*(n:O) ^ (-D)|<=1+az N (1 - D)*(n:O) ^ (-(1 - D)):= by
  intro n hn;have ⟨cR,hnY⟩:=xC.mp hn;have dP:(0:O)<n:=by{exact_mod_cast cR};have dE:=ar cJ cR;set b:O:=pi*(aa N n) ^ 2;have dN:0<b:=by positivity
  have uw:b<=1:= by
   have cN:aa N n<(N:O)⁻¹:=(bo cJ cR).mpr hnY
   have r9:(4:O)<=(N:O) ^ 2:= by
    have:(1024:O)<=N:=by exact_mod_cast iM
    nlinarith
   calc
    b=pi*(aa N n) ^ 2:=rfl
    _<=4*((N:O)⁻¹) ^ 2:=by gcongr;exact Dg.le
    _=4/(N:O) ^ 2:=by ring
    _<=1:=(A8 (by positivity)).mpr r9
  have fB:∀τ:O,0 < τ->
    b ^ (-(25:O) * τ / 2)=((N:O) ^ 4/pi) ^ ((25:O) * τ / 2)*(n:O) ^ (-τ):= by
   intro τ _;have qN:b=((N:O) ^ 4/pi)⁻¹ * (n:O) ^ ((2:O)/25):=by{simp only[b,aa,if_neg (by omega:n≠0),BX,<-w6 ((n:O) ^ ((1:O)/25)) 2,<-xi dP.le];rw[show (1:O)/25*((2:ℕ):O)=2/25 by{norm_num}];field_simp [wZ.ne']}
   rw[qN,yp (by positivity) (by positivity),BJ (by positivity),
    <-xu (by positivity),show -(-(25:O) * τ / 2)=25 * τ / 2 by ring,
    <-xi dP.le]
   rw[show (2:O)/25*(-(25:O) * τ / 2)=-τ by ring]
  have dG:∀τ:O,0 < τ->
    ∫ t in Ioi (1:O),exp (-pi*t*(aa N n) ^ 2)*t ^ ((25:O) * τ / 2)/t=b ^ (-(25:O) * τ / 2) * ∫ u in Ioi b,exp (-u)*u ^ ((25:O) * τ / 2 - 1):= by
   intro τ hτ
   have dv:=yH
    (fun u:O=>exp (-u)*u ^ ((25:O) * τ / 2 - 1)) 1 dN
   simp only[yK,zX] at dv
   rw[show ∫ u in Ioi b,exp (-u)*u ^ ((25:O) * τ / 2 - 1)=
     b * ∫ t in Ioi (1:O),exp (-(b*t))*(b*t) ^ ((25:O) * τ / 2 - 1) by
      rw[dv];field_simp [dN.ne'],
    <-xW,<-Real.rpow_add_one dN.ne',<-integral_const_mul]
   refine xA wW fun t ht=>?_
   have cI:0<t:=by linarith [show (1:O)<t from ht]
   rw[yp dN.le cI.le,
    show exp (-(b*t))*(b ^ ((25:O) * τ / 2 - 1)*t ^ ((25:O) * τ / 2 - 1))=b ^ ((25:O) * τ / 2 - 1)*(exp (-(b*t))*t ^ ((25:O) * τ / 2 - 1)) by ring,
    <-xW (b ^ (-(25:O) * τ / 2+1)),<-xd dN,
    show -(25:O) * τ / 2+1+((25:O) * τ / 2 - 1)=0 by ring,Aw,ya,
    show -(b*t)=-pi*t*(aa N n) ^ 2 by simp only[b];ring,
    Real.rpow_sub_one cI.ne',mul_div_assoc]
  have mm:ah D (aa N n)=
    (∫ t in Ioi (1:O),exp (-pi*t*(aa N n) ^ 2)*t ^ ((25:O)*D/2)/t)+
    (∫ t in Ioi (1:O),exp (-pi*t*(aa N n) ^ 2)*t ^ ((25:O)*(1 - D)/2)/t):= by
   have hi_τ:∀τ:O,1/10<=τ->
     IntegrableOn (fun t:O=>exp (-pi*t*(aa N n) ^ 2)*t ^ ((25:O) * τ / 2)/t) (Ioi 1) volume:= by
    intro τ hτ;have:=(aB dN (by linarith:0<=25 * τ / 2 - 1)).1
    exact this.congr_fun (fun t ht=>by
     dsimp only;have cI:0<t:=by linarith [show (1:O)<t from ht]
     rw[Real.rpow_sub_one cI.ne',show -b*t=-pi*t*(aa N n) ^ 2 by simp only[b];ring]
     ring) wW
   rw[<-integral_add (hi_τ D (by linarith)) (hi_τ (1 - D) (by linarith))]
   exact xA wW fun t _=>by ring
  rw[mm,dG D (by linarith),dG (1 - D) (by linarith)]
  have ik:∀τ:O,0 < τ->
    Gamma ((25:O) * τ / 2)=
     (∫ u in Ioc (0:O) b,exp (-u)*u ^ ((25:O) * τ / 2 - 1))+
     (∫ u in Ioi b,exp (-u)*u ^ ((25:O) * τ / 2 - 1)):= by
   intro τ hτ;have iL:=xl (by linarith:0<(25:O) * τ / 2)
   rw[xF (by linarith:0<(25:O) * τ / 2),
    show Ioi (0:O)=Ioc 0 b∪Ioi b by rw[Co dN.le],
    CW En wW
     (iL.mono_set Set.Ioc_subset_Ioi_self) (iL.mono_set (Ioi_subset_Ioi dN.le))]
  have pX:|b ^ (-(25:O)*D/2)*(∫ u in Ioi b,exp (-u)*u ^ ((25:O)*D/2 - 1)) -
    az N D*(n:O) ^ (-D)|<=1:= by
   have kd:az N D*(n:O) ^ (-D)=b ^ (-(25:O)*D/2)*Gamma ((25:O)*D/2):=by{unfold az;rw[fB D (by linarith)];ring}
   rw[kd,ik D (by linarith),mul_add,sub_add_cancel_right,Aa,
    xm (w4 (by positivity) (zU (by
     filter_upwards [w5 w1] with u hu
     exact w4 (xf _).le (w7 hu.1.le _))))]
   have k5:∫ u in Ioc (0:O) b,exp (-u)*u ^ ((25:O)*D/2 - 1)<=
     ∫ u in Ioc (0:O) b,u ^ ((25:O)*D/2 - 1):= by
    refine xO
     ((xl (by linarith:0<(25:O)*D/2)).mono_set Set.Ioc_subset_Ioi_self)
     ((intervalIntegral.intervalIntegrable_rpow' (by linarith:-1<(25:O)*D/2 - 1)).1)
     w1 fun u hu=>?_
    have:exp (-u)<=1:=Cy.mpr (by linarith [hu.1]);nlinarith [w7 hu.1.le ((25:O)*D/2 - 1)]
   have kU:∫ u in Ioc (0:O) b,u ^ ((25:O)*D/2 - 1)=
     b ^ ((25:O)*D/2)/((25:O)*D/2):= by
    rw[<-intervalIntegral.integral_of_le dN.le,integral_rpow (Or.inl (by linarith:-1<(25:O)*D/2 - 1))]
    rw[show (25:O)*D/2 - 1+1=(25:O)*D/2 by ring,Real.zero_rpow (by linarith),sub_zero]
   calc
    b ^ (-(25:O)*D/2) * ∫ u in Ioc (0:O) b,exp (-u)*u ^ ((25:O)*D/2 - 1) <=b ^ (-(25:O)*D/2)*(b ^ ((25:O)*D/2)/((25:O)*D/2)):=by{gcongr;exact k5.trans_eq kU}
    _=((25:O)*D/2)⁻¹:=by{rw[mul_div_assoc',<-xd dN,show -(25:O)*D/2+25*D/2=0 by{ring},Aw,Cv]}
    _<=1:=zc (by linarith)
  have py:|b ^ (-(25:O)*(1 - D)/2) *
    (∫ u in Ioi b,exp (-u)*u ^ ((25:O)*(1 - D)/2 - 1))|<=
    az N (1 - D)*(n:O) ^ (-(1 - D)):= by
   have dY:0<=b ^ (-(25:O)*(1 - D)/2) *
     ∫ u in Ioi b,exp (-u)*u ^ ((25:O)*(1 - D)/2 - 1):=
    w4 (by positivity) (zU (by
     filter_upwards [w5 wW] with u hu
     exact w4 (xf _).le (w7 (zi dN hu).le _)))
   rw[xm dY]
   have va:∫ u in Ioi b,exp (-u)*u ^ ((25:O)*(1 - D)/2 - 1)<=
     Gamma ((25:O)*(1 - D)/2):= by
    rw[ik (1 - D) (by linarith)]
    have:0<=∫ u in Ioc (0:O) b,exp (-u)*u ^ ((25:O)*(1 - D)/2 - 1):=
     zU (by
      filter_upwards [w5 w1] with u hu
      exact w4 (xf _).le (w7 hu.1.le _))
    linarith
   unfold az
   calc
    b ^ (-(25:O)*(1 - D)/2) * ∫ u in Ioi b,exp (-u)*u ^ ((25:O)*(1 - D)/2 - 1) <=b ^ (-(25:O)*(1 - D)/2)*Gamma ((25:O)*(1 - D)/2):=by gcongr
    _=_:=by rw[fB (1 - D) (by linarith)];ring
  calc
   |(b ^ (-(25:O)*D/2)*(∫ u in Ioi b,exp (-u)*u ^ ((25:O)*D/2 - 1))+
     b ^ (-(25:O)*(1 - D)/2)*(∫ u in Ioi b,exp (-u)*u ^ ((25:O)*(1 - D)/2 - 1))) -
     az N D*(n:O) ^ (-D)|
    =|(b ^ (-(25:O)*D/2)*(∫ u in Ioi b,exp (-u)*u ^ ((25:O)*D/2 - 1)) -
      az N D*(n:O) ^ (-D))+
      b ^ (-(25:O)*(1 - D)/2)*(∫ u in Ioi b,exp (-u)*u ^ ((25:O)*(1 - D)/2 - 1))|:= by
     congr 1;ring
   _<=_+_:=Au _ _
   _<=1+az N (1 - D)*(n:O) ^ (-(1 - D)):=xL pX py
 have hζ_σ:=ed 1 (25*D) le_rfl (by linarith);have hζ_r:=ed 1 (25*(1 - D)) le_rfl (by linarith);have hζ_σ_le:∑' k:ℕ,((k+1:ℕ):O) ^ (-(25:O)*D)<=2:=by{have:=hζ_σ.2;simp only[A2,CF,yK] at this;simpa only[AM,show -(25*D)=-(25:O)*D by{ring}] using this};have hζ_r_le:∑' k:ℕ,((k+1:ℕ):O) ^ (-(25:O)*(1 - D))<=2:=by{have:=hζ_r.2;simp only[A2,CF,yK] at this;simpa only[AM,show -(25*(1 - D))=-(25:O)*(1 - D) by{ring}] using this};have hζ_σ_s:Summable (fun k:ℕ=>((k+1:ℕ):O) ^ (-(25:O)*D)):=by{simpa only[AM,show -(25*D)=-(25:O)*D by{ring}] using hζ_σ.1};have hζ_r_s:Summable (fun k:ℕ=>((k+1:ℕ):O) ^ (-(25:O)*(1 - D))):=by{simpa only[AM,show -(25*(1 - D))=-(25:O)*(1 - D) by{ring}] using hζ_r.1}
 have mN:|(∑n∈S1,ah D (aa N n))/az N D -∑n∈S1,(n:O) ^ (-D)|<=
   (2 ^ (17:ℕ)*(10082+5041*2))*(N:O) ^ (-(5:O)/2):= by
  rw[sum_div,<-yh]
  calc
   _<=∑n∈S1,|ah D (aa N n)/az N D - (n:O) ^ (-D)|:=ym _ _
   _<=∑n∈S1,(1+az N (1 - D)*(n:O) ^ (-(1 - D)))/az N D:=
    yb fun n hn=>by
     rw[show ah D (aa N n)/az N D - (n:O) ^ (-D)=
      (ah D (aa N n) - az N D*(n:O) ^ (-D))/az N D by field_simp [dI.ne'],
      BZ,xw dI]
     exact xx (fA n (gs hn)) dI.le
   _=(S1.card:O)/az N D+(az N (1 - D)/az N D) *∑n∈S1,(n:O) ^ (-(1 - D)):= by
    simp_rw[add_div];rw[yB,AB,zG,mul_one_div,yX];congr 1
    exact xv rfl fun n _=>by ring
   _<=(N:O)/((2:O) ^ (-(17:ℤ))*(N:O) ^ ((50:O)*D))+
    ((5041*(N:O) ^ (50*(1 - D)))/((2:O) ^ (-(17:ℤ))*(N:O) ^ ((50:O)*D)))*2:= by
    refine xL ?_ ?_
    {have dZ:(S1.card:O)<=(N:O):=by{exact_mod_cast (card_image_le.trans (by simp:(Ico 1 N).card<=N))};exact zx cS.le dZ (by positivity) hAlb}
    ·
     refine mul_le_mul (zx (by positivity) hAub_ref (by positivity) hAlb) ?_
      (Ab fun _ _=>by positivity) (by positivity)
     rw[Cx (fun a _ b _ h=>zI (by norm_num:25≠0) h)]
     have qY:∑k∈Ico 1 N,((k ^ 25:ℕ):O) ^ (-(1 - D))=
       ∑k∈Ico 1 N,(k:O) ^ (-(25:O)*(1 - D)):=
      xv rfl fun k hk=>by{rw[xH,<-w6 (k:O) 25,<-xi (by positivity)];congr 1;ring}
     rw[qY]
     refine (?_:∑k∈Ico 1 N,(k:O) ^ (-(25:O)*(1 - D))<=∑' k:ℕ,((k+1:ℕ):O) ^ (-(25:O)*(1 - D))).trans hζ_r_le
     have du:=hζ_r_s.sum_le_tsum (range (N - 1)) fun _ _=>by positivity
     have fx:∑k∈Ico 1 N,(k:O) ^ (-(25:O)*(1 - D))=
       ∑k∈range (N - 1),((k+1:ℕ):O) ^ (-(25:O)*(1 - D)):= by
      refine Ds (· - 1) (fun k hk=>by
       have:=xC.mp hk;simp;omega)
       (fun a ha b hb h=>by
        dsimp only at h;have:=xC.mp (Cw.mp ha)
        have:=xC.mp (Cw.mp hb);omega)
       (fun k hk=>⟨k+1,by simp at hk ⊢;omega,by dsimp only;omega⟩)
       (fun k hk=>by have:=(xC.mp hk).1;rw[zt this])
     rw[fx];exact du
   _<=(2 ^ (17:ℕ)*(10082+5041*2))*(N:O) ^ (-(5:O)/2):= by
    have h1:(N:O)/((2:O) ^ (-(17:ℤ))*(N:O) ^ ((50:O)*D))<=
      2 ^ (17:ℕ)*10082*(N:O) ^ (-(5:O)/2):= by
     rw[show ((2:O) ^ (-(17:ℤ)))=((2:O) ^ (17:ℕ))⁻¹ by norm_num]
     have cK:(N:O)/(((2:O) ^ (17:ℕ))⁻¹ * (N:O) ^ ((50:O)*D))=
       2 ^ (17:ℕ)*(N:O) ^ (1 - 50*D):= by
      have:(N:O)/(N:O) ^ ((50:O)*D)=(N:O) ^ (1 - 50*D):= by
       rw[show (N:O)/(N:O) ^ ((50:O)*D)=(N:O) ^ (1:O)/(N:O) ^ ((50:O)*D) by rw[xE],<-zh cS]
      rw[show (N:O)/(((2:O) ^ (17:ℕ))⁻¹ * (N:O) ^ ((50:O)*D))=2 ^ (17:ℕ)*((N:O)/(N:O) ^ ((50:O)*D)) by field_simp,this]
     rw[cK];have hp:(N:O) ^ (1 - 50*D)<=(N:O) ^ (-(5:O)/2):=w2 (by exact_mod_cast cJ) (by linarith)
     nlinarith [show 0<=(N:O) ^ (-(5:O)/2) by positivity]
    have h2:((5041*(N:O) ^ (50*(1 - D)))/((2:O) ^ (-(17:ℤ))*(N:O) ^ ((50:O)*D)))*2<=
      2 ^ (17:ℕ)*(5041*2)*(N:O) ^ (-(5:O)/2):= by
     rw[show ((2:O) ^ (-(17:ℤ)))=((2:O) ^ (17:ℕ))⁻¹ by norm_num]
     have cK:((5041*(N:O) ^ (50*(1 - D)))/(((2:O) ^ (17:ℕ))⁻¹ * (N:O) ^ ((50:O)*D)))*2=
       2 ^ (17:ℕ)*(5041*2)*(N:O) ^ (50 - 100*D):= by
      have:(N:O) ^ (50*(1 - D))/(N:O) ^ ((50:O)*D)=(N:O) ^ (50 - 100*D):=by{rw[<-zh cS];congr 1;ring}
      rw[show ((5041*(N:O) ^ (50*(1 - D)))/(((2:O) ^ (17:ℕ))⁻¹ * (N:O) ^ ((50:O)*D)))*2=2 ^ (17:ℕ)*(5041*2)*((N:O) ^ (50*(1 - D))/(N:O) ^ ((50:O)*D)) by field_simp,this]
     rw[cK];have hp:(N:O) ^ (50 - 100*D)<=(N:O) ^ (-(5:O)/2):=w2 (by exact_mod_cast cJ) (by linarith);gcongr
    linarith
 have mM:|(∑n∈S2,ah D (aa N n))/az N D -∑n∈S2,(n:O) ^ (-D)|<=
   (2 ^ (17:ℕ)*(10082+5041*2))*(N:O) ^ (-(5:O)/2):= by
  rw[sum_div,<-yh]
  calc
   _<=∑n∈S2,|ah D (aa N n)/az N D - (n:O) ^ (-D)|:=ym _ _
   _<=∑n∈S2,(1+az N (1 - D)*(n:O) ^ (-(1 - D)))/az N D:=
    yb fun n hn=>by
     rw[show ah D (aa N n)/az N D - (n:O) ^ (-D)=
      (ah D (aa N n) - az N D*(n:O) ^ (-D))/az N D by field_simp [dI.ne'],
      BZ,xw dI]
     exact xx (fA n (gl hn)) dI.le
   _=(S2.card:O)/az N D+(az N (1 - D)/az N D) *∑n∈S2,(n:O) ^ (-(1 - D)):= by
    simp_rw[add_div];rw[yB,AB,zG,mul_one_div,yX];congr 1
    exact xv rfl fun n _=>by ring
   _<=((N:O) ^ (10:ℕ))/((2:O) ^ (-(17:ℤ))*(N:O) ^ ((50:O)*D))+
    ((5041*(N:O) ^ (50*(1 - D)))/((2:O) ^ (-(17:ℤ))*(N:O) ^ ((50:O)*D))) *
    (2*(N:O) ^ (9 - 16*(1 - D))):= by
    refine xL ?_ ?_
    ·
     have dZ:S2.card<=N ^ 10:= by
      calc
       S2.card<=∑p∈spc,(((Ico 1 N).filter (fun k=>p*k ^ 25<Y)).image (fun k=>p*k ^ 25)).card:=card_biUnion_le
       _<=∑_∈spc,N:=yb fun p _=>card_image_le.trans
        ((card_filter_le _ _).trans (by simp))
       _=spc.card*N:=by simp
       _=N ^ 10:=by rw[dk];ring
     exact zx (by positivity) (by exact_mod_cast dZ) (by positivity) hAlb
    ·
     refine mul_le_mul (zx (by positivity) hAub_ref (by positivity) hAlb) ?_
      (Ab fun _ _=>by positivity) (by positivity)
     have nd:∑n∈S2,(n:O) ^ (-(1 - D))<=
       ∑p∈spc,∑k∈Ico 1 N,((p*k ^ 25:ℕ):O) ^ (-(1 - D)):= by
      have pV:∀(T:Finset ℕ) (g:ℕ->Finset ℕ),
        ∑n∈T.biUnion g,(n:O) ^ (-(1 - D))<=∑p∈T,∑n∈g p,(n:O) ^ (-(1 - D)):= by
       intro T g;classical
       induction T using Finset.induction_on with
       | empty=>simp
       | @insert a s ha ih=>
        rw[Finset.biUnion_insert,yQ ha]
        have hu:=Finset.sum_union_inter (s₁:=g a) (s₂:=s.biUnion g)
         (f:=fun n:ℕ=>(n:O) ^ (-(1 - D)))
        have dY:0<=∑n∈g a∩s.biUnion g,(n:O) ^ (-(1 - D)):=Ab fun _ _=>by positivity
        linarith only[hu,dY,ih]
      calc
       ∑n∈S2,(n:O) ^ (-(1 - D)) <=∑p∈spc,∑n∈((Ico 1 N).filter (fun k=>p*k ^ 25<Y)).image (fun k:ℕ=>p*k ^ 25),(n:O) ^ (-(1 - D)):=pV spc (fun p=>((Ico 1 N).filter (fun k=>p*k ^ 25<Y)).image (fun k:ℕ=>p*k ^ 25))
       _<=∑p∈spc,∑k∈Ico 1 N,((p*k ^ 25:ℕ):O) ^ (-(1 - D)):= by
        refine yb fun p hp=>?_
        rw[Cx (fun a _ b _ h=>zI (by norm_num:25≠0)
         (BC (cM p hp).1.pos h))]
        exact yr (CE _ _) fun _ _ _=>by positivity
     refine nd.trans ?_
     have dO:∀p∈spc,∑k∈Ico 1 N,((p*k ^ 25:ℕ):O) ^ (-(1 - D))<=
       2*(N:O) ^ (-(16:O)*(1 - D)):= by
      intro p hp;have gV:(N:O) ^ (16:ℕ)<=(p:O):=by{have:=(cM p hp).2.1;exact_mod_cast this.le}
      have cK:∑k∈Ico 1 N,((p*k ^ 25:ℕ):O) ^ (-(1 - D))=
        (p:O) ^ (-(1 - D)) *∑k∈Ico 1 N,(k:O) ^ (-(25:O)*(1 - D)):= by
       rw[yX];refine xv rfl fun k _=>?_
       rw[D7,yp (by positivity) (by positivity),xH,<-w6 (k:O) 25,<-xi (by positivity)];congr 2;ring
      rw[cK]
      have vo:(p:O) ^ (-(1 - D))<=(N:O) ^ (-(16:O)*(1 - D)):= by
       calc
        (p:O) ^ (-(1 - D))<=((N:O) ^ (16:ℕ)) ^ (-(1 - D)):=xn (by positivity) gV (by linarith)
        _=_:=by rw[<-w6 (N:O) 16,<-xi cS.le];congr 1;push_cast;ring
      have kq:∑k∈Ico 1 N,(k:O) ^ (-(25:O)*(1 - D))<=2:= by
       have fx:∑k∈Ico 1 N,(k:O) ^ (-(25:O)*(1 - D))=
         ∑k∈range (N - 1),((k+1:ℕ):O) ^ (-(25:O)*(1 - D)):= by
        refine Ds (· - 1) (fun k hk=>by have:=xC.mp hk;simp;omega)
         (fun a ha b hb h=>by dsimp only at h;have:=xC.mp (Cw.mp ha);have:=xC.mp (Cw.mp hb);omega)
         (fun k hk=>⟨k+1,by simp at hk ⊢;omega,by dsimp only;omega⟩)
         (fun k hk=>by have:=(xC.mp hk).1;rw[zt this])
       rw[fx];exact (hζ_r_s.sum_le_tsum _ fun _ _=>by positivity).trans hζ_r_le
      nlinarith [show 0<=(p:O) ^ (-(1 - D)) by positivity,show 0<=(N:O) ^ (-(16:O)*(1 - D)) by positivity]
     calc
      _<=∑_∈spc,(2*(N:O) ^ (-(16:O)*(1 - D))):=yb dO
      _=(N:O) ^ (9:ℕ)*(2*(N:O) ^ (-(16:O)*(1 - D))):=by simp[dk]
      _=2*(N:O) ^ (9 - 16*(1 - D)):=by{rw[Bb,<-w6 (N:O) 9,<-xd cS];congr 2;norm_num;ring}
   _<=(2 ^ (17:ℕ)*(10082+5041*2))*(N:O) ^ (-(5:O)/2):= by
    have h1:(N:O) ^ (10:ℕ)/((2:O) ^ (-(17:ℤ))*(N:O) ^ ((50:O)*D))<=
      2 ^ (17:ℕ)*10082*(N:O) ^ (-(5:O)/2):= by
     rw[show ((2:O) ^ (-(17:ℤ)))=((2:O) ^ (17:ℕ))⁻¹ by norm_num]
     have cK:(N:O) ^ (10:ℕ)/(((2:O) ^ (17:ℕ))⁻¹ * (N:O) ^ ((50:O)*D))=
       2 ^ (17:ℕ)*(N:O) ^ (10 - 50*D):= by
      have:(N:O) ^ (10:ℕ)/(N:O) ^ ((50:O)*D)=(N:O) ^ (10 - 50*D):=by{rw[<-w6 (N:O) 10,<-zh cS];congr 1}
      rw[show (N:O) ^ (10:ℕ)/(((2:O) ^ (17:ℕ))⁻¹ * (N:O) ^ ((50:O)*D))=2 ^ (17:ℕ)*((N:O) ^ (10:ℕ)/(N:O) ^ ((50:O)*D)) by field_simp,this]
     rw[cK];have hp:(N:O) ^ (10 - 50*D)<=(N:O) ^ (-(5:O)/2):=w2 (by exact_mod_cast cJ) (by linarith)
     nlinarith [show 0<=(N:O) ^ (-(5:O)/2) by positivity]
    have h2:((5041*(N:O) ^ (50*(1 - D)))/((2:O) ^ (-(17:ℤ))*(N:O) ^ ((50:O)*D))) *
      (2*(N:O) ^ (9 - 16*(1 - D)))<=
      2 ^ (17:ℕ)*(5041*2)*(N:O) ^ (-(5:O)/2):= by
     rw[show ((2:O) ^ (-(17:ℤ)))=((2:O) ^ (17:ℕ))⁻¹ by norm_num]
     have cK:((5041*(N:O) ^ (50*(1 - D)))/(((2:O) ^ (17:ℕ))⁻¹ * (N:O) ^ ((50:O)*D))) *
       (2*(N:O) ^ (9 - 16*(1 - D)))=
       2 ^ (17:ℕ)*(5041*2)*(N:O) ^ (43 - 84*D):= by
      have:(N:O) ^ (50*(1 - D))*(N:O) ^ (9 - 16*(1 - D))/(N:O) ^ ((50:O)*D)=
        (N:O) ^ (43 - 84*D):= by
       rw[<-xd cS,<-zh cS];congr 1;ring
      rw[show ((5041*(N:O) ^ (50*(1 - D)))/(((2:O) ^ (17:ℕ))⁻¹ * (N:O) ^ ((50:O)*D))) *
       (2*(N:O) ^ (9 - 16*(1 - D)))=
       2 ^ (17:ℕ)*(5041*2)*((N:O) ^ (50*(1 - D))*(N:O) ^ (9 - 16*(1 - D))/(N:O) ^ ((50:O)*D)) by field_simp,this]
     rw[cK];have hp:(N:O) ^ (43 - 84*D)<=(N:O) ^ (-(5:O)/2):=w2 (by exact_mod_cast cJ) (by linarith);gcongr
    linarith
 set Zσ:O:=∑' k:ℕ,((k+1:ℕ):O) ^ (-(25:O)*D)
 have hZσ_nn:0<=Zσ:=yl fun _=>by positivity
 have lK:|∑n∈S1,(n:O) ^ (-D) - Zσ|<=2*(N:O) ^ (-(5:O)/2):= by
  rw[Cx (fun a _ b _ h=>zI (by norm_num:25≠0) h)]
  have fx:∑k∈Ico 1 N,((k ^ 25:ℕ):O) ^ (-D)=
    ∑k∈range (N - 1),((k+1:ℕ):O) ^ (-(25:O)*D):= by
   refine Ds (· - 1) (fun k hk=>by have:=xC.mp hk;simp;omega)
    (fun a ha b hb h=>by dsimp only at h;have:=xC.mp (Cw.mp ha);have:=xC.mp (Cw.mp hb);omega)
    (fun k hk=>⟨k+1,by simp at hk ⊢;omega,by dsimp only;omega⟩)
    (fun k hk=>by
     have d7:=(xC.mp hk).1;rw[zt d7,xH,<-w6 (k:O) 25,<-xi (by positivity)]
     congr 1;ring)
  rw[fx,show Zσ=(∑k∈range (N - 1),((k+1:ℕ):O) ^ (-(25:O)*D))+
    ∑' m:ℕ,((N+m:ℕ):O) ^ (-(25:O)*D) by
   have h:=hζ_σ_s.sum_add_tsum_nat_add (N - 1)
   dsimp only[Zσ];rw[<-h];congr 1;exact xD fun m=>by rw[show m+(N - 1)+1=N+m by omega]]
  rw[sub_add_cancel_left,Aa,xm (yl fun _=>by positivity)]
  have ht:=(ed N (25*D) cJ (by linarith)).2
  calc
   ∑' m:ℕ,((N+m:ℕ):O) ^ (-(25:O)*D) =∑' m:ℕ,((N+m:ℕ):O) ^ (-(25*D)):=xD fun _=>by congr 1;ring
   _<=2*(N:O) ^ (-(25*D - 1)):=ht
   _<=2*(N:O) ^ (-(5:O)/2):=mul_le_mul_of_nonneg_left (w2 (by exact_mod_cast cJ) (by linarith)) (by norm_num)
 have mg:∀p1∈spc,∀p2∈spc,p1≠p2->
   Disjoint (((Ico 1 N).filter (fun k=>p1*k ^ 25<Y)).image (fun k=>p1*k ^ 25))
    (((Ico 1 N).filter (fun k=>p2*k ^ 25<Y)).image (fun k=>p2*k ^ 25)):= by
  intro p1 eR p2 ea cP;rw[Cq];intro n h1 h2;obtain ⟨k1,d7,rfl⟩:=xX.mp h1;obtain ⟨k2,pq,cK⟩:=xX.mp h2;have wk:=(xe.mp d7).2;have sW:=(cM p1 eR).1;have qn:=(cM p2 ea).1
  have mY:p2∣k1:=qn.dvd_of_dvd_pow
   (((Nat.coprime_primes qn sW).mpr cP.symm).dvd_of_dvd_mul_left ⟨k2 ^ 25,cK.symm⟩)
  have tJ:1<=k1:=(xC.mp (xe.mp d7).1).1;have vu:k1<N:=(xC.mp (xe.mp d7).1).2
  have vy:N<p2:= by
   have:N<=N ^ 16:=Bp (by omega) (by norm_num)
   have:N ^ 16<p2:=by exact_mod_cast (cM p2 ea).2.1
   omega
  have:=z1 (by omega) mY;omega
 have l4:|∑n∈S2,(n:O) ^ (-D) - (∑p∈spc,(p:O) ^ (-D))*Zσ|<=2*(N:O) ^ (-(5:O)/2):= by
  rw[sum_biUnion mg,Bn,<-yh]
  calc
   _<=∑p∈spc,|∑n∈((Ico 1 N).filter (fun k=>p*k ^ 25<Y)).image (fun k:ℕ=>p*k ^ 25),(n:O) ^ (-D) - (p:O) ^ (-D)*Zσ|:=ym _ _
   _<=∑p∈spc,(p:O) ^ (-D)*(2*(N:O) ^ (-(96:O)/25)):= by
    refine yb fun p hp=>?_
    have cQ:=(cM p hp).1
    have qX:(p:O)<=(N:O) ^ (17:ℕ):= by
     have ⟨_,_,cZ⟩:=cM p hp
     have rx:(((N ^ 16:ℕ):O)) ^ ((4:O)/5)<=((N ^ 16:ℕ):O):= by
      conv_rhs=>rw[<-xE ((N ^ 16:ℕ):O)]
      exact w2 (by exact_mod_cast C8 cJ) (by norm_num)
     have uP:2*(N:O) ^ (16:ℕ)<=(N:O) ^ (17:ℕ):= by
      have:(2:O)<=N:=by exact_mod_cast (by omega:2<=N)
      rw[show (N:O) ^ (17:ℕ)=(N:O)*(N:O) ^ (16:ℕ) by ring]
      nlinarith [Ao cS 16]
     simp only[xH] at cZ rx;linarith
    set Kp:ℕ:=⌈(N:O) ^ ((8:O)/25)⌉₊;have qk:1<=Kp:=Nat.ceil_pos.mpr (by positivity);have o3:(N:O) ^ ((8:O)/25)<=(Kp:O):=AY _
    have sD:Kp<=N:=Nat.ceil_le.mpr (by
     conv_rhs=>rw[<-xE (N:O)]
     exact w2 (by exact_mod_cast cJ) (by norm_num))
    have je:range (Kp - 1)⊆((Ico 1 N).filter (fun k=>p*k ^ 25<Y)).image (· - 1):= by
     intro m hm;simp only[xJ] at hm
     refine xX.mpr ⟨m+1,xe.mpr ⟨xC.mpr ⟨by omega,by omega⟩,?_⟩,by omega⟩
     have tn:((m+1:ℕ):O)<(N:O) ^ ((8:O)/25):=by{have rM:m+1<Kp:=by{omega};have:=(Nat.lt_ceil.mp rM);exact this}
     have tV:(((m+1:ℕ) ^ 25:ℕ):O)<(N:O) ^ (8:ℕ):= by
      rw[xH]
      calc
       ((m+1:ℕ):O) ^ (25:ℕ)<((N:O) ^ ((8:O)/25)) ^ (25:ℕ):=pow_lt_pow_left₀ tn (by positivity) (by norm_num)
       _=(N:O) ^ (8:ℕ):=by{rw[<-w6 _ 25,<-xi cS.le,show (8:O)/25*((25:ℕ):O)=((8:ℕ):O) by{norm_num},w6]}
     have:(p:O)*(((m+1:ℕ) ^ 25:ℕ):O)<(N:O) ^ (17:ℕ)*(N:O) ^ (8:ℕ):= by
      calc
       (p:O)*_<=(N:O) ^ (17:ℕ)*_:=xa qX (by positivity)
       _<_:=mul_lt_mul_of_pos_left tV (Ao cS 17)
     rw[<-BE] at this;exact_mod_cast this
    rw[Cx (fun a _ b _ h=>zI (by norm_num:25≠0)
     (BC cQ.pos h))]
    set Fp:Finset ℕ:=(Ico 1 N).filter (fun k=>p*k ^ 25<Y)
    have gh:∑k∈Fp,((p*k ^ 25:ℕ):O) ^ (-D)=
      (p:O) ^ (-D) *∑k∈Fp,(k:O) ^ (-(25:O)*D):= by
     rw[yX];refine xv rfl fun k _=>?_
     rw[D7,yp (by positivity) (by positivity),xH,<-w6 (k:O) 25,<-xi (by positivity)];congr 2;ring
    rw[gh,<-BW,xt,xm (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have fx:∑k∈Fp,(k:O) ^ (-(25:O)*D)=
      ∑m∈Fp.image (· - 1),((m+1:ℕ):O) ^ (-(25:O)*D):= by
     refine Ds (· - 1) (fun k hk=>BU _ hk)
      (fun a ha b hb h=>by dsimp only at h;have:=(xC.mp (xe.mp ha).1).1;have:=(xC.mp (xe.mp hb).1).1;omega)
      (fun m hm=>by obtain ⟨k,hk,rfl⟩:=xX.mp hm;exact ⟨k,hk,rfl⟩)
      (fun k hk=>by have:=(xC.mp (xe.mp hk).1).1;rw[zt this])
    rw[fx]
    have sb:∑m∈Fp.image (· - 1),((m+1:ℕ):O) ^ (-(25:O)*D)<=Zσ:=hζ_σ_s.sum_le_tsum _ fun _ _=>by positivity
    have u7:∑m∈range (Kp - 1),((m+1:ℕ):O) ^ (-(25:O)*D)<=
      ∑m∈Fp.image (· - 1),((m+1:ℕ):O) ^ (-(25:O)*D):=
     yr je fun _ _ _=>by positivity
    rw[BI (sub_nonpos.mpr sb),neg_sub]
    have mj:Zσ -∑m∈Fp.image (· - 1),((m+1:ℕ):O) ^ (-(25:O)*D)<=
      ∑' m:ℕ,((Kp+m:ℕ):O) ^ (-(25*D)):= by
     have h:=hζ_σ_s.sum_add_tsum_nat_add (Kp - 1)
     have cK:(∑' m:ℕ,((m+(Kp - 1)+1:ℕ):O) ^ (-(25:O)*D))=
       ∑' m:ℕ,((Kp+m:ℕ):O) ^ (-(25*D)):=
      xD fun m=>by rw[show m+(Kp - 1)+1=Kp+m by omega];congr 1;ring
     linarith
    refine mj.trans ((ed Kp (25*D) qk (by linarith)).2.trans ?_)
    have uL:(Kp:O) ^ (-(25*D - 1))<=(Kp:O) ^ (-(12:O)):=w2 (by exact_mod_cast qk) (by linarith);have wo:(Kp:O) ^ (-(12:O))<=((N:O) ^ ((8:O)/25)) ^ (-(12:O)):=xn (by positivity) o3 (by norm_num);have sh:((N:O) ^ ((8:O)/25)) ^ (-(12:O))=(N:O) ^ (-(96:O)/25):=by{rw[<-xi cS.le];congr 1;norm_num}
    calc
     2*(Kp:O) ^ (-(25*D - 1))<=2*(Kp:O) ^ (-(12:O)):=by gcongr
     _<=2*(N:O) ^ (-(96:O)/25):=by rw[<-sh];gcongr
   _=(∑p∈spc,(p:O) ^ (-D))*(2*(N:O) ^ (-(96:O)/25)):=(Bn _ _ _).symm
   _<=((N:O) ^ (9 - 16*D))*(2*(N:O) ^ (-(96:O)/25)):= by
    refine xa ?_ (by positivity)
    calc
     ∑p∈spc,(p:O) ^ (-D)<=∑_∈spc,(N:O) ^ (-(16:O)*D):=
      yb fun p hp=>by
       have gV:(N:O) ^ (16:ℕ)<=(p:O):=by exact_mod_cast (cM p hp).2.1.le
       calc
        (p:O) ^ (-D)<=((N:O) ^ (16:ℕ)) ^ (-D):=xn (by positivity) gV (by linarith)
        _=(N:O) ^ (-(16:O)*D):=by{rw[<-w6 (N:O) 16,<-xi cS.le];congr 1;push_cast;ring}
     _=(N:O) ^ (9:ℕ)*(N:O) ^ (-(16:O)*D):=by simp[dk]
     _=(N:O) ^ (9 - 16*D):=by rw[<-w6 (N:O) 9,<-xd cS];congr 1;push_cast;ring
   _=2*(N:O) ^ (9 - 16*D - 96/25):=by{rw[Bb,<-xd cS];congr 2;ring}
   _<=2*(N:O) ^ (-(5:O)/2):=mul_le_mul_of_nonneg_left (w2 (by exact_mod_cast cJ) (by linarith)) (by norm_num)
 have o4:|(∑p∈spc,(p:O) ^ (-D))*Zσ - (N:O) ^ (9 - 16*D)*Zσ|<=
   2*(N:O) ^ (-(5:O)/2):= by
  rw[<-DZ,xt,xm hZσ_nn]
  have n4:|∑p∈spc,(p:O) ^ (-D) - (N:O) ^ (9 - 16*D)|<=(N:O) ^ (-(5:O)/2):= by
   have ro:(N:O) ^ (9 - 16*D)=∑_∈spc,((N:O) ^ (16:ℕ)) ^ (-D):= by
    rw[AB,zG,dk,xH,
     <-w6 (N:O) 9,<-w6 (N:O) 16,
     <-xi cS.le,<-xd cS];congr 1;push_cast;ring
   rw[ro,<-yh]
   calc
    _<=∑p∈spc,|(p:O) ^ (-D) - ((N:O) ^ (16:ℕ)) ^ (-D)|:=ym _ _
    _<=∑_∈spc,((N:O) ^ (16:ℕ)) ^ (-D)*(N:O) ^ (-(16:O)/5):= by
     refine yb fun p hp=>?_
     have ⟨_,eb,cZ⟩:=cM p hp;simp only[xH] at eb cZ;have oc:0<(N:O) ^ (16:ℕ):=Ao cS 16;have nv:(p:O) ^ (-D)<=((N:O) ^ (16:ℕ)) ^ (-D):=xn oc eb.le (by linarith);rw[BI (sub_nonpos.mpr nv),neg_sub];set u:O:=(N:O) ^ (-(16:O)/5);have wK:0<u:=by{positivity};have qG:(p:O)<=(N:O) ^ (16:ℕ)*(1+u):=by{have wC:((N:O) ^ (16:ℕ)) ^ ((4:O)/5)=(N:O) ^ (16:ℕ)*u:=by{rw[<-w6 (N:O) 16,<-xi cS.le,<-xd cS];congr 1;push_cast;norm_num};linarith};have v5:((N:O) ^ (16:ℕ)) ^ (-D)*(1+u) ^ (-D)<=(p:O) ^ (-D):=by{rw[<-yp oc.le (by linarith)];exact xn (by exact_mod_cast (cM p hp).1.pos) qG (by linarith)}
     have wx:1 - u<=(1+u) ^ (-D):= by
      have c9:(1+u) ^ D<=1+u:= by
       conv_rhs=>rw[<-xE (1+u)]
       exact w2 (by linarith) (by linarith)
      rw[xu (by linarith)]
      calc
       1 - u=(1 - u ^ 2)/(1+u):=by field_simp [show 1+u≠0 by linarith];ring
       _<=1/(1+u):=xx (by nlinarith [xV u]) (by linarith)
       _<=1/(1+u) ^ D:=yA z9.le (by positivity) c9
       _=((1+u) ^ D)⁻¹:=Cv _
     nlinarith [show 0<=((N:O) ^ (16:ℕ)) ^ (-D) by positivity]
    _=(N:O) ^ (9 - 16*D - 16/5):= by
     rw[AB,zG,dk,xH,
      <-w6 (N:O) 9,<-w6 (N:O) 16,
      <-xi cS.le,<-xW,<-xd cS,<-xd cS]
     congr 1;push_cast;ring
    _<=(N:O) ^ (-(5:O)/2):=w2 (by exact_mod_cast cJ:(1:O)<=N) (by linarith)
  nlinarith [n4,hζ_σ_le,hZσ_nn,show 0<=(N:O) ^ (-(5:O)/2) by positivity]
 rw[mx,sub_div,show Zσ * (1 - (N:O) ^ (9 - 16*D))=Zσ - (N:O) ^ (9 - 16*D)*Zσ by ring]
 set a1:=(∑n∈S1,ah D (aa N n))/az N D;set b1:=∑n∈S1,(n:O) ^ (-D);set a2:=(∑n∈S2,ah D (aa N n))/az N D;set b2:=∑n∈S2,(n:O) ^ (-D);set c2:=(∑p∈spc,(p:O) ^ (-D))*Zσ;set d2:=(N:O) ^ (9 - 16*D)*Zσ
 have fe:|(a1 - a2) - (Zσ - d2)|<=|a1 - b1|+|b1 - Zσ|+|a2 - b2|+|b2 - c2|+|c2 - d2|:= by
  rw[show (a1 - a2) - (Zσ - d2)=((a1 - b1)+(b1 - Zσ)) - ((a2 - b2)+(b2 - c2)+(c2 - d2)) by ring]
  calc
   _<=|(a1 - b1)+(b1 - Zσ)|+|(a2 - b2)+(b2 - c2)+(c2 - d2)|:=BY _ _
   _<=(|a1 - b1|+|b1 - Zσ|)+(|(a2 - b2)+(b2 - c2)|+|c2 - d2|):=xL (Au _ _) (Au _ _)
   _<=(|a1 - b1|+|b1 - Zσ|)+((|a2 - b2|+|b2 - c2|)+|c2 - d2|):=by gcongr;exact Au _ _
   _=_:=by ring
 have h1:|a1 - b1|<=(2 ^ (17:ℕ)*(10082+5041*2))*(N:O) ^ (-(5:O)/2):=mN;have h2:|a2 - b2|<=(2 ^ (17:ℕ)*(10082+5041*2))*(N:O) ^ (-(5:O)/2):=mM
 linarith [fe,h1,h2,lK,l4,o4,show 0<=(N:O) ^ (-(5:O)/2) by positivity]
set_option maxHeartbeats 800000 in
theorem selberg_disproof:
  ¬ (∀(a:ℕ->P) (F:P->P),
   (a 1=1/\
   (∀s:P,1<s.re->LSeriesSummable a s/\F s=LSeries a s)/\
   (∃(m:ℕ) (G:P->P),Differentiable P G/\(∀s,s≠1->G s=(s - 1) ^ m*F s)/\
    ∃A C:O,∀s,‖G s‖<=C*exp (‖s‖ ^ A))/\
   (∃(k:ℕ) (Q:O) (lam:Fin k->O) (mu:Fin k->P) (ω:P),
    0<Q/\(∀i,0<lam i)/\(∀i,0<=(mu i).re)/\‖ω‖=1/\
    let Φ:P->P:=fun s=>(Q:P) ^ s*(∏i,Complex.Gamma (lam i*s+mu i))*F s
    ∀s:P,0<s.re->s.re<1->Φ s=ω * starRingEnd P (Φ (1 - starRingEnd P s)))/\
   (∀ε:O,0 < ε->∃C:O,∀n:ℕ,1<=n->‖a n‖<=C*(n:O) ^ ε)/\
   (∃(b:ℕ->P) (θ:O),θ < 1/2/\(∀n,¬ IsPrimePow n->b n=0)/\
    (∃C:O,∀n:ℕ,1<=n->‖b n‖<=C*(n:O) ^ θ)/\
    ∀s:P,1<s.re->LSeriesSummable b s/\F s=Complex.exp (LSeries b s)))->
   ∀s:P,0<s.re->s.re<1->F s=0->s.re=1/2):= by
 intro ig;by_cases hRH:∀s:P,0<s.re->s.re<1->riemannZeta s=0->s.re=1/2
 ·
  obtain ⟨X0,jb,dU⟩:=bW hRH;obtain ⟨C_mu,N0,iz,wz,sI⟩:=bA jb dU;set wP:O:=2 ^ (17:ℕ)*(10082*C_mu*2+2*2200000+2*10082+5041*4+2)+20000;set N:ℕ:=max N0 (max (⌈4*wP⌉₊+1) 1024);have pL:N0<=N:=x5 _ _;have iM:1024<=N:=(xK _ _).trans (xK _ _);have cJ:1<=N:=by{omega};have cS:(0:O)<N:=by exact_mod_cast cJ
  obtain ⟨spc,v,u,dk,cM,ku,dH,gE,f1,oP,fQ,
   fV,ei,en,i6,ha_W,eg,iJ,dn,mo,sd,htheta_sym,dc,
   cU,c1,eE⟩:=sI N pL
  set c:ℕ->O:=fun n=>v n+u n;set a:ℕ->O:=aG c;set z:ℕ->O:=fun n=>aU n+v n+aF c n;have ee:=bM cJ (rfl:a=aG c) i6 ha_W mo htheta_sym
  have jn:
    (fun n=>((a n:O):P)) 1=1/\
    (∀s:P,1<s.re->LSeriesSummable (fun n=>((a n:O):P)) s/\
     a9 N a s=LSeries (fun n=>((a n:O):P)) s)/\
    (∃(m:ℕ) (G:P->P),Differentiable P G/\(∀s,s≠1->G s=(s - 1) ^ m*a9 N a s)/\
     ∃A C:O,∀s,‖G s‖<=C*exp (‖s‖ ^ A))/\
    (∃(k:ℕ) (Q:O) (lam:Fin k->O) (mu:Fin k->P) (ω:P),
     0<Q/\(∀i,0<lam i)/\(∀i,0<=(mu i).re)/\‖ω‖=1/\
     let Φ:P->P:=fun s=>(Q:P) ^ s*(∏i,Complex.Gamma (lam i*s+mu i))*a9 N a s
     ∀s:P,0<s.re->s.re<1->Φ s=ω * starRingEnd P (Φ (1 - starRingEnd P s)))/\
    (∀ε:O,0 < ε->∃C:O,∀n:ℕ,1<=n->‖((a n:O):P)‖<=C*(n:O) ^ ε)/\
    (∃(b:ℕ->P) (θ:O),θ < 1/2/\(∀n,¬ IsPrimePow n->b n=0)/\
     (∃C:O,∀n:ℕ,1<=n->‖b n‖<=C*(n:O) ^ θ)/\
     ∀s:P,1<s.re->LSeriesSummable b s/\a9 N a s=Complex.exp (LSeries b s)):= by
   refine ⟨ee.1,ee.2.1,⟨0,a9 N a,ee.2.2.1.1,fun s _=>by simp,3,ee.2.2.1.2⟩,
    ⟨1,((N:O) ^ 4/pi) ^ ((25:O)/2),fun _=>25/2,fun _=>0,1,
     by positivity,fun _=>by norm_num,fun _=>by simp,As,fun s dR dj=>by
      simpa[Finset.univ_unique,Fin.default_eq_zero,Ca] using ee.2.2.2.1 s dR dj⟩,
    ee.2.2.2.2.1,?_⟩
   obtain ⟨b,iK,nb,hl⟩:=ee.2.2.2.2.2;exact ⟨b,0,by norm_num,iK,nb,hl⟩
  set fR:O->O:=fun D=>(a9 N a (D:P)).re;have lZ:ContinuousOn fR (Set.Icc (11/20:O) (23/40)):=(yE.comp (ee.2.2.1.1.continuous.comp wY)).continuousOn
  have ff:∀D:O,D∈Set.Icc (11/20:O) (23/40)->
    |(∑' n:ℕ,a n*ah D (aa N n))/az N D -
     (∑' k:ℕ,((k+1:ℕ):O) ^ (-(25:O)*D))*(1 - (N:O) ^ (9 - 16*D))| < 1/4:= by
   intro D hσ;have ⟨hσ1,hσ2⟩:=hσ;have ⟨hg_all,d9⟩:=cb hσ1 hσ2;have ⟨hAlb,hAub,hAub_ref⟩:=cs cJ hσ1 hσ2;have dI:0<az N D:=x6 (by positivity) hAlb
   have pG:wP*(N:O) ^ (-(5:O)/2)<1/4:= by
    have v4:4*wP<(N:O):=by{have h1:⌈4*wP⌉₊ < N:=by{have:=(x5 (⌈4*wP⌉₊+1) 1024).trans (xK N0 _);exact x6 (Nat.lt_succ_self _) this};exact xr (AY _) (by exact_mod_cast h1)}
    have jW:(N:O) ^ (-(5:O)/2)<=(N:O)⁻¹:= by
     rw[show (-(5:O)/2)=-((5:O)/2) by ring,xu cS.le]
     refine yv cS ?_
     conv_lhs=>rw[<-xE (N:O)]
     exact w2 (by exact_mod_cast cJ) (by norm_num)
    calc
     wP*(N:O) ^ (-(5:O)/2)<=wP*(N:O)⁻¹:=by gcongr
     _=wP/(N:O):=ye _ _
     _<1/4:=by rw[div_lt_iff₀ cS];linarith
   set Y:ℕ:=N ^ 25;have uM:(0:O)<(Y:O):=by{exact_mod_cast Ao cJ 25};have oA:=cC cJ iz hσ1 hσ2 ha_W eg iJ dn dc cU c1 eE hg_all d9 hAlb dI;have nV:=cx spc v u iM hσ1 hσ2 dk cM ku fQ hAlb hAub_ref dI
   calc
    _<=|(∑' n:ℕ,a n*ah D (aa N n))/az N D -
      (∑n∈Ico 1 Y,a n*ah D (aa N n))/az N D|+
     |(∑n∈Ico 1 Y,a n*ah D (aa N n))/az N D -
      (∑' k:ℕ,((k+1:ℕ):O) ^ (-(25:O)*D))*(1 - (N:O) ^ (9 - 16*D))|:=
     abs_sub_le _ _ _
    _<=(2 ^ (17:ℕ)*(10082*C_mu*2+2*2200000))*(N:O) ^ (-(5:O)/2)+
     (2 ^ (17:ℕ)*(2*10082+5041*4+2)+20000)*(N:O) ^ (-(5:O)/2):=
     xL oA nV
    _=wP*(N:O) ^ (-(5:O)/2):=by simp only[wP];ring
    _<1/4:=pG
  have oT:fR (11/20)<0:= by
   have hf:=(bs cJ ha_W (by norm_num:(11/20:O)<=11/20) (by norm_num)).1
   rw[show fR (11/20)=(∑' n,a n*ah (11/20) (aa N n))/az N (11/20) by
    dsimp only[fR];rw[hf,yM]]
   have hζ1:(1:O)<=∑' k:ℕ,((k+1:ℕ):O) ^ (-(25:O)*(11/20)):= by
    have hs:Summable (fun k:ℕ=>((k+1:ℕ):O) ^ (-(25:O)*(11/20))):=
     ((Az.mpr (by norm_num:(1:O)<55/4)).comp_injective
      (fun x y h=>by dsimp at h;omega:Function.Injective (fun k:ℕ=>k+1))).congr fun k=>by
       dsimp only[Function.comp]
       rw[show -(25:O)*(11/20)=-(55/4) by norm_num,xu (by positivity)]
    simpa using hs.le_tsum 0 (fun _ _=>by positivity)
   have u3:(2:O)<=(N:O) ^ (9 - 16*(11/20:O)):= by
    rw[show (9 - 16*(11/20:O))=1/5 by norm_num]
    calc
     (2:O)=((32:O)) ^ ((1:O)/5):=by{rw[show (32:O)=(2:O) ^ (5:ℕ) by{norm_num},<-w6,<-xi (by norm_num)];norm_num}
     _<=(N:O) ^ ((1:O)/5):=x3 (by norm_num) (by exact_mod_cast (by omega:32<=N)) (by norm_num)
   have jH:=(abs_lt.mp (ff (11/20) ⟨le_rfl,by norm_num⟩)).2;nlinarith
  have c8:0<fR (23/40):= by
   have hf:=(bs cJ ha_W (by norm_num:(11/20:O)<=23/40) le_rfl).1
   rw[show fR (23/40)=(∑' n,a n*ah (23/40) (aa N n))/az N (23/40) by
    dsimp only[fR];rw[hf,yM]]
   have hζ1:(1:O)<=∑' k:ℕ,((k+1:ℕ):O) ^ (-(25:O)*(23/40)):= by
    have hs:Summable (fun k:ℕ=>((k+1:ℕ):O) ^ (-(25:O)*(23/40))):=
     ((Az.mpr (by norm_num:(1:O)<115/8)).comp_injective
      (fun x y h=>by dsimp at h;omega:Function.Injective (fun k:ℕ=>k+1))).congr fun k=>by
       dsimp only[Function.comp]
       rw[show -(25:O)*(23/40)=-(115/8) by norm_num,xu (by positivity)]
    simpa using hs.le_tsum 0 (fun _ _=>by positivity)
   have u3:(N:O) ^ (9 - 16*(23/40:O))<=1/2:= by
    rw[show (9 - 16*(23/40:O))=-((1:O)/5) by norm_num,xu cS.le,show (1:O)/2=(2:O)⁻¹ by norm_num]
    refine yv (by norm_num:(0:O)<2) ?_
    calc
     (2:O)=((32:O)) ^ ((1:O)/5):=by{rw[show (32:O)=(2:O) ^ (5:ℕ) by{norm_num},<-w6,<-xi (by norm_num)];norm_num}
     _<=(N:O) ^ ((1:O)/5):=x3 (by norm_num) (by exact_mod_cast (by omega:32<=N)) (by norm_num)
   have jH:=(abs_lt.mp (ff (23/40) ⟨by norm_num,le_rfl⟩)).1;nlinarith
  obtain ⟨σ0,hσ0_mem,hσ0_eq⟩:=intermediate_value_Icc (by norm_num:(11/20:O)<=23/40)
   lZ ⟨oT.le,c8.le⟩
  have u5:a9 N a (σ0:P)=0:=by{have hf:=(bs cJ ha_W hσ0_mem.1 hσ0_mem.2).1;dsimp only[fR] at hσ0_eq;rw[hf,yM] at hσ0_eq;rw[hf,hσ0_eq,CC]}
  have q9:=ig (fun n=>((a n:O):P)) (a9 N a) jn (σ0:P) (by simp;linarith [hσ0_mem.1])
   (by simp;linarith [hσ0_mem.2]) u5
  simp at q9;linarith [hσ0_mem.1]
 {push Not at hRH;obtain ⟨s,dR,dj,hζ0,cP⟩:=hRH;exact cP (ig (fun n=>if n=0 then 0 else 1) riemannZeta bY s dR dj hζ0)}
end S
theorem OMA.disproof:¬(type_of% @OMA.S_wp_generalized_riemann_hypothesis_for_selberg_class.main):=S.selberg_disproof
