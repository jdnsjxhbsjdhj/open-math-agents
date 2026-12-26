import OMAStatements.S_arxiv_2508_04938
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
namespace Q9
open OMA.S_arxiv_2508_04938 Topology
open Real
open Complex (I)
open _root_.Complex renaming ofReal_im → dM, norm_real → dN, ofReal_re → dT, ofReal_mul → d2, exp → d4, abs_re_le_norm → ea, abs_im_le_norm → eb, log → ed, ext → en, exp_add → ep, normSq_apply → eu, norm_I → eF, norm_ofNat → eI, im → eP, add_im → eR, exp_ne_zero → eU, continuous_im → eW, mul_im → eY, re → e3, mul_re → e6, I_re → e7, ofReal_div → e9, I_im → ff, re_add_im → fg, sq_norm → fo, ofReal_zero → fq, exp_nat_mul → fr, integral_boundary_rect_eq_zero_of_differentiable_on_off_countable → fW, norm_intCast → fY, sub_re → f2, log_im → f3, add_re → f4, ofReal_prod → f6, conj_ofReal → f7, exp_log → gb, slitPlane → gr, real_smul → gs, I_ne_zero → gu, exp_conj → gI, exp_pi_mul_I → gL, I_sq → gX, sub_im → gZ, mul_conj → hF, continuous_re → ic, re_sum → iy, log_re → iz, im_sum → iA, exp_re → iB, conj_I → iC, ofReal_sin → iK, ofReal_exp → iM, ofReal_cos → iN, exp_mul_I → iU, arg_le_pi → iV, norm_exp → i4, zero_re → ja, exp_ofReal_mul_I_im → jc, exp_neg → jd, cpow_def_of_ne_zero → je, neg_re → jg
open _root_.ContinuousLinearMap renaming smulRight_apply → eo, proj_apply → er, coe_restrictScalars' → fH, intervalIntegral_comp_comm → gx, proj → gA, smul_apply → hE, sum_apply → hW
open _root_.Fin renaming last → eA, ext → eK, castSucc_lt_succ → eQ, prod_univ_castSucc → eT, snoc_castSucc → eX, cases → e5, cons → fe, lastCases → fl, sum_univ_succ → fw, le_last → gG, ext_iff → gH, val_castSucc → gP, card_Ioi → hB, zero_le → h9, val → ia, cons_succ → ib, sum_univ_castSucc → iG, snoc_last → i1, prod_univ_succ → i2, cons_zero → i3, snoc → jl
open _root_.Finset renaming mem_univ → dx, sum_congr → dE, univ → dO, mul_sum → dP, single_le_sum → dS, sum_nonneg → dW, prod_congr → d8, prod_pos → ee, sum_le_sum → eh, sum_mul → ez, sum_sub_distrib → eG, prod_mul_distrib → eN, sum_eq_zero → e0, prod_le_prod → e4, prod_nonneg → fd, prod_const → fj, mem_filter → fk, sum_neg_distrib → fu, sum_add_distrib → fv, mul_prod_erase → fC, sum_div → fF, sum_eq_single → fI, prod_insert → fU, card_fin → fV, card_univ → f5, sum_ite_eq' → gd, lt_inf'_iff → gg, le_sup' → gy, inf'_le → gz, sum_const_zero → gC, card_image_of_injective → gD, sum_const → gK, add_sum_erase → gM, mem_Ioi → g2, abs_sum_le_sum_abs → g3, sum_ite_eq → g9, sum_apply → hP, mem_erase → hV, sum_comm → ij, range → ik, prod_pow → il, prod_ite → io, Ioi → it, induction_on → iI, card_le_card → iJ, subset_univ → iQ, filter_true_of_mem → jk
open _root_.Function renaming update → dK, comp_apply → gN, Injective → gT, update_eq_self → g8, comp_def → iP, uncurry → iX
open _root_.Int renaming cast_neg → iF, cast_zero → i0
open _root_.Matrix renaming of_apply → dY, isUnit_iff_isUnit_det → eJ, mulVec → eS, mulVec_mulVec → f1, nonsing_inv_mul → gn, mul_nonsing_inv → go, mul_assoc → gJ, of → gS, mulVec_zero → gY, one_mulVec → g7, one_apply → hK, mul_apply → hO, transpose_apply → h7, one_mul → iE
open _root_.MeasureTheory renaming integral_indicator → fy, continuousOn_of_dominated → g5, setIntegral_congr_fun → hJ, setIntegral_union → ir, integral_undef → iH
open _root_.Metric renaming ball → dA, mem_ball_self → dG, ball_mem_nhds → dH, ball_subset_ball → dI, mem_ball → d7, isOpen_ball → el, closedBall → gw, mem_closedBall → ii, isCompact_of_isClosed_isBounded → ip, isBounded_iff_subset_closedBall → iq
open _root_.Nat renaming mul_lt_mul_of_pos_left → dC, two_pos → ek, lt_succ_of_le → eC, succ_le_of_lt → eO, lt_succ_self → eV, pos_of_ne_zero → gk, eq_zero_or_pos → gl, zero_le → gF, le_of_succ_le → hH, le_add_left → iD, lt_of_lt_of_le → iY, lt_of_le_of_ne → iZ, le_succ_of_le → i9, even_or_odd' → jf
open _root_.Polynomial renaming finsetSum_coeff → ft, eval_sub → fK, coeff_X_pow → fO, coeff_C_mul → fP, C → gh, X → gO, eval_finsetSum → gR, eval_C → gW, card_roots' → g6, mem_roots → h5, eval_mul → ig, eval_eq_sum_range' → iO, natDegree_X_sub_C → iT, natDegree_sub_le → iW, natDegree_zero → i6, natDegree_mul → i7, induction_on' → i8, coeff_zero → jj
open _root_.Real renaming norm_eq_abs → dF, tan → dJ, norm_of_nonneg → dL, sin → dQ, sin_pos_of_pos_of_lt_pi → dV, cos → dX, rpow_le_rpow_of_nonpos → dZ, sqrt_le_sqrt → d5, sqrt_eq_rpow → d9, pi_pos → ec, cos_lt_cos_of_nonneg_of_le_pi → ei, arctan → ej, sqrt_nonneg → es, sqrt_sq → ex, exp_nonneg → eB, sq_sqrt → eD, dist_eq → eH, rpow_add → fh, cos_pos_of_mem_Ioo → fi, log → fz, cos_le_cos_of_nonneg_of_le_pi → fB, cos_mem_Icc → fD, rpow_def_of_pos → fL, rpow_natCast → fN, sqrt_mul → fQ, cos_zero → fR, arccos → fS, rpow_nonneg → fT, arctan_neg → fX, rpow_neg → f0, tan_pos_of_pos_of_lt_pi_div_two → f8, arctan_lt_pi_div_two → f9, cos_pi → ga, rpow_le_rpow_of_exponent_le → gv, rpow_neg_one → gB, exp → gE, hasDerivAt_cos → gV, sin_nonneg_of_mem_Icc → g1, exp_add → g4, rpow_one → hX, one_le_rpow_of_pos_of_le_one_of_nonpos → hZ, sin_sq_add_cos_sq → ie, lt_sqrt_of_sq_lt → iu, exp_pos → iv, cos_arccos → iw, continuousAt_log → ix, sqrt_lt_sqrt → i5, exp_le_exp → jh, cos_pi_sub → ji
open _root_.Set renaming Icc → d3, uIoc_of_le → ev, uIcc_of_le → ew, Ioo → ey, uIcc → eE, Ioi → fc, indicator → fG, Ioc_union_Ioi_eq_Ioi → gc, Ioc_subset_Icc_self → gi, Icc_subset_Icc → gj, Ioc → h8, Ico → iS
open _root_.intervalIntegral renaming integral_add_adjacent_intervals → dy, norm_integral_le_of_norm_le_const → dz, integral_const_mul → dB, integral_congr → dD, integral_of_le → dR, integral_ofReal → dU, tendsto_integral_filter_of_dominated_convergence → d6, integral_eq_sub_of_hasDerivAt → eg, integral_sub → et, integral_pos → eL, integral_neg → eM, integral_comp_sub_right → eZ, integral_symm → e1, integral_add → e2, integral_finsetSum → e8, integral_const → fx, integral_zero → fA, integral_hasDerivAt_right → fE, integral_comp_add_right → fJ, integral_comp_sub_left → fM, integral_nonneg → fZ, integral_comp_mul_deriv' → gQ, integral_mono_interval → gU, integral_mono_on → hD
open OMA.S_arxiv_2508_04938 renaming ovalPoint → dd, riemannTheta → de, thetaLogGrad → df, realVec → dg, ovalWeight → dh, imagPeriodMatrix → di, rawAPeriodMatrix → dj, normPoly → dk, periodMatrix → dl, abelHalfPeriod → dm, boundaryPoint → dn, gapPoint → dr, gapWeight → ds, abelAngleShift → dt, omegaThetaHolCoeff → du, cuspLocation → dv, omegaZHolCoeff → dw
def ad {g:ℕ} (x:Fin (2*g)→ℝ):Prop :=StrictMono x∧∀ k:Fin (2*g),x k<0
def ai {g:ℕ} (S:Matrix (Fin g) (Fin g) ℝ):Prop :=S.IsSymm∧∀ v:Fin g→ℝ,(∃ j:Fin g,v j≠0) →0<∑ j:Fin g,∑ k:Fin g,v j*S j k*v k
def ab {g:ℕ} (S:Matrix (Fin g) (Fin g) ℝ):Matrix (Fin g) (Fin g) ℂ :=gS fun m i:Fin g=>I*(S m i:ℂ)
noncomputable def ac {g:ℕ} (x:Fin (2*g)→ℝ) (z0:ℝ) (i:Fin g):ℝ :=∫ u in (0:ℝ)..Real.arctan (√z0),dk x i (dJ u^2)*(2*(1+dJ u^2)) /√(∏ k:Fin (2*g),(dJ u^2 - x k))
noncomputable def aM {g:ℕ} (B:Matrix (Fin g) (Fin g) ℂ) (delta z:Fin g→ℂ)
 (k:Fin g):ℂ :=
 df B (fun j=>z j+delta j) k - df B z k
def c6 {g:ℕ} (t1 t2:Fin g→ℝ):Prop :=∀ k:Fin g,∃ n:ℤ,t1 k - t2 k=(n:ℝ)
noncomputable def a6 {g:ℕ} (x:Fin (2*g)→ℝ) (m:Fin g) (φ:ℝ):ℝ :=
 let a:=x ⟨2*m.1,dC m.2 ek⟩
 let b:=x ⟨2*m.1+1,iY (eV (2*m.1+1))
  (Nat.mul_le_mul_left 2 (eO m.2))⟩
 (-1:ℝ)^(g - m.1)*((b - a)/2*dQ φ)*dh x m φ
noncomputable def af {g:ℕ} (x:Fin (2*g)→ℝ) (m:Fin g) (φ:ℝ) (i:Fin g):ℂ :=((((if m.1 < i.1 then (1/2 : ℝ) else 0) +(-1:ℝ)^(g - m.1+1) *∫ ψ in (0:ℝ)..φ,dk x i (dd x m ψ)/dh x m ψ):ℝ):ℂ) +I*(((1/2:ℝ)*di x m i:ℝ):ℂ)
section Stage1
open Complex Real Filter Topology
lemma cK (a₁ a₂:ℝ) :
 ((∀ j:Fin 4,dn a₁ j=dn a₂ j)↔a₁=a₂) ∧
 ((dn a₁ 0).1=(dn a₂ 0).1↔a₁=a₂) ∧
 (0≤a₁ →a₁=√(-((dn a₁ 1).2.re) - 1) ∧
  a₁=√((√(1+((dn a₁ 0).1.re)^2) - 1)/2)):=by
 have h0eq:∀ a:ℝ,(dn a 0).1.re=2*a * √(a^2+1):=by
  intro a
  simp only[dn,Fin.val_zero,↓reduceIte]
  norm_cast
 have hmono:StrictMono (fun a:ℝ=>2*a * √(a^2+1)):=by
  intro u v huv
  have hsu:0<√(u^2+1):=Real.sqrt_pos.2 (by positivity)
  have hsv:0<√(v^2+1):=Real.sqrt_pos.2 (by positivity)
  rcases lt_or_ge v 0 with hv | hv
  · have hu:u<0:=lt_trans huv hv
    have hsq:√(v^2+1)<√(u^2+1):=i5 (by positivity) (by nlinarith)
    nlinarith
  · rcases le_or_gt 0 u with hu | hu
    · have hsq:√(u^2+1)≤√(v^2+1):=d5 (by nlinarith)
      nlinarith
    · have h1:2*u * √(u^2+1)<0:=by nlinarith
      have h2:0≤2*v * √(v^2+1):=by nlinarith
      linarith
 have hp0:(dn a₁ 0).1=(dn a₂ 0).1↔a₁=a₂:=by
  constructor
  · intro h
    have hr:(dn a₁ 0).1.re=(dn a₂ 0).1.re:=congrArg e3 h
    rw[h0eq,h0eq] at hr
    exact hmono.injective hr
  · intro h;rw[h]
 refine⟨⟨fun h=>hp0.1 (congrArg Prod.fst (h 0)),fun h j=>by rw[h]⟩,hp0,?_⟩
 intro ha₁
 have h1re:(dn a₁ 1).2.re = -(a₁^2+1):=by
  simp only[dn,Fin.val_one,one_ne_zero,↓reduceIte]
  norm_cast
 constructor
 · rw[h1re,show - -(a₁^2+1) - 1=a₁^2 by ring,ex ha₁]
 · rw[h0eq]
   have hsq1:√(a₁^2+1)^2=a₁^2+1:=eD (by positivity)
   have kB:1+(2*a₁ * √(a₁^2+1))^2=(2*a₁^2+1)^2:=by
    calc 1+(2*a₁ * √(a₁^2+1))^2
     = 1+4*a₁^2 * √(a₁^2+1)^2:=by ring
     _ = 1 + 4 * a₁ ^ 2 * (a₁ ^ 2 + 1):=by rw[hsq1]
     _ = (2 * a₁ ^ 2 + 1) ^ 2:=by ring
   rw[kB,ex (by positivity),
    show (2*a₁^2+1 - 1)/2=a₁^2 by ring,ex ha₁]
noncomputable def ak {g:ℕ} (B:Matrix (Fin g) (Fin g) ℂ) (z:Fin g→ℂ)
 (n:Fin g→ℤ):ℂ :=
 cexp (I*(π:ℂ)*((∑ j,∑ k,(n j:ℂ)*B j k*(n k:ℂ))+2*∑ j,(n j:ℂ)*z j))
lemma aR {g:ℕ} (B:Matrix (Fin g) (Fin g) ℂ) (z:Fin g→ℂ) :
 de B z=∑' n:Fin g→ℤ,ak B z n:=rfl
lemma aU {g:ℕ} {S:Matrix (Fin g) (Fin g) ℝ}
 (hS:ai S) :
 ∃ c:ℝ,0<c∧∀ v:Fin g→ℝ,c*(∑ j,v j^2)≤∑ j,∑ k,v j*S j k*v k:=by
 by_cases hg : g=0
 · subst hg;exact⟨1,one_pos,fun _=>by simp⟩
 · let q:(Fin g→ℝ)→ℝ:=fun v=>∑ j,∑ k,v j*S j k*v k
   let nr:(Fin g→ℝ)→ℝ:=fun v=>∑ j,v j^2
   have hcp:IsCompact {v | nr v=1}:=ip
    (isClosed_eq (by fun_prop) continuous_const)
    ((iq 0).2 ⟨1,fun v (hv:nr v=1)=>by
     rw[ii,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
     intro j
     have hle:v j^2≤nr v:=dS (fun i _=>sq_nonneg (v i)) (dx j)
     exact abs_le.2 ⟨by nlinarith,by nlinarith⟩⟩)
   obtain⟨v0,hv0:nr v0=1,hmin⟩:=hcp.exists_isMinOn
    ⟨fun j=>if j=⟨0,gk hg⟩ then 1 else 0,by simp[nr]⟩
    (by fun_prop:Continuous q).continuousOn
   refine⟨q v0,hS.2 v0 (by
    by_contra h;simp[nr,show ∀ j,v0 j=0 from fun j=>not_ne_iff.1 fun e=>h ⟨j,e⟩] at hv0),
    fun v => ?_⟩
   by_cases hvn : nr v=0
   · have hv0':∀ j,v j=0:=fun j=>by
      have hle:v j^2≤nr v:=dS (fun i _=>sq_nonneg (v i)) (dx j)
      nlinarith [sq_nonneg (v j)]
     simp[hv0']
   · have hvp:0<nr v:=(dW fun j _=>sq_nonneg (v j)).lt_of_ne' hvn
     have hr2:=eD hvp.le
     have hq:q v0≤q v/√(nr v)^2:=(hmin (show nr (fun j=>v j/√(nr v))=1 by
      simp only[nr,div_pow,← fF,hr2,div_self hvn])).trans_eq (by
      simp only[q,fF];exact dE rfl fun j _ =>dE rfl fun k _=>by ring)
     rwa[le_div_iff₀ (by positivity),hr2] at hq
lemma ce {g:ℕ} {S:Matrix (Fin g) (Fin g) ℝ}
 (hS:ai S):IsUnit S∧0<S.det:=by
 let P:ℝ→Matrix (Fin g) (Fin g) ℝ:=fun t=>(1 - t) • 1+t • S
 have hne:∀ t∈d3 (0:ℝ) 1,(P t).det≠0:=fun t ⟨ht0,ht1⟩ h0=>by
  obtain⟨v,hvn,hmv⟩:=Matrix.exists_mulVec_eq_zero_iff.2 h0
  obtain⟨j0,hj0⟩:=Function.ne_iff.1 hvn
  have h1:0<∑ j,v j^2:=(sq_pos_of_ne_zero hj0).trans_le
   (dS (fun i _=>sq_nonneg (v i)) (dx j0))
  have h2:=hS.2 v ⟨j0,hj0⟩
  have hz:(∑ j,∑ k,v j*P t j k*v k)=0:=by
   simp[show ∀ j,(∑ k,v j*P t j k*v k)=v j*(P t).mulVec v j from fun j=>by
    simp only[eS,dotProduct,dP,mul_assoc],hmv]
  have he:(∑ j,∑ k,v j*P t j k*v k) =(1 - t)*(∑ j,v j^2)+t*∑ j,∑ k,v j*S j k*v k:=by
   simp only[P,Matrix.add_apply,Matrix.smul_apply,hK,smul_eq_mul,
    show ∀ j k,v j*((1 - t)*(if j=k then 1 else 0)+t*S j k)*v k =(1 - t)*(if j=k then v j^2 else 0)+t*(v j*S j k*v k) from fun j k=>by
     split_ifs with h <;> [subst h;skip] <;> ring,
    fv,← dP,g9,dx,↓reduceIte]
  rcases eq_or_lt_of_le ht0 with rfl | htp
  · linarith
  · nlinarith [mul_nonneg (sub_nonneg.2 ht1) h1.le,mul_pos htp h2]
 have hd:0<S.det:=by
  by_contra h
  have hlt:(P 1).det<0:=by
   simpa[P] using lt_of_le_of_ne (not_lt.1 h) (by simpa[P] using hne 1 ⟨zero_le_one,le_rfl⟩)
  obtain⟨t0,ht0,hz⟩:=intermediate_value_Icc' zero_le_one
   (by fun_prop:Continuous fun t=>(P t).det).continuousOn ⟨hlt.le,by simp[P]⟩
  exact hne t0 ht0 hz
 exact⟨(eJ S).2 (isUnit_iff_ne_zero.2 hd.ne'),hd⟩
lemma c7 {g:ℕ} {S:Matrix (Fin g) (Fin g) ℝ}
 (hS:ai S):ai S⁻¹:=by
 have hm:=go S ((eJ _).1 (ce hS).1)
 refine⟨by
  have ht:S⁻¹.transpose*S=1:=by
   simpa[Matrix.transpose_mul,hS.1.eq] using congrArg Matrix.transpose hm
  calc S⁻¹.transpose=S⁻¹.transpose*(S*S⁻¹):=by rw[hm,Matrix.mul_one]
   _ = S⁻¹:=by rw[← gJ,ht,iE],
  fun y ⟨j0,hj0⟩=> ?_⟩
 have hSz:S.mulVec (S⁻¹.mulVec y)=y:=by rw[f1,hm,g7]
 refine(hS.2 (S⁻¹.mulVec y) (by
  by_contra h
  rw[show S⁻¹.mulVec y=0 from funext fun j=>not_ne_iff.1 fun e=>h ⟨j,e⟩,gY] at hSz
  exact hj0 (congrFun hSz.symm j0))).trans_eq ?_
 calc ∑ j,∑ k,S⁻¹.mulVec y j*S j k*S⁻¹.mulVec y k
  = ∑ j,S⁻¹.mulVec y j*S.mulVec (S⁻¹.mulVec y) j :=dE rfl fun j _=>by simp[eS,dotProduct,dP,mul_assoc]
  _ = ∑ j,∑ k,y j * S⁻¹ j k * y k:=dE rfl fun j _=>by
   rw[hSz,mul_comm];simp[eS,dotProduct,dP,mul_assoc]
lemma cf {c R:ℝ} (hc:0<c) (hR:0≤R) (p:ℕ) :
 Summable fun m:ℤ => |(m:ℝ)| ^ p*rexp (-c*(m:ℝ)^2+R * |(m:ℝ)|):=by
 have hn:Summable fun k:ℕ=>rexp (-(c/2)*(k:ℝ)):=(summable_geometric_of_lt_one (eB _)
  (Real.exp_lt_one_iff.2 (by linarith : -(c/2)<0))).congr fun k=>by
   rw[← Real.exp_nat_mul];congr 1;ring
 have hsub:Summable fun m:ℤ=>rexp (-(c/2) * |(m:ℝ)|):=Summable.of_nat_of_neg (by simpa using hn) (by simpa using hn)
 obtain⟨M1,hM₁⟩:=Metric.tendsto_atTop.1
  ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p:ℝ) (c/4) (by linarith)).congr'
   (by filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx;rw[fN,neg_mul]))
  1 one_pos
 let M:ℝ:=max (max M1 1) ((4*R+4*c)/c)
 let K:ℕ:=Nat.ceil (max M 0)
 refine Summable.of_norm_bounded_eventually hsub (Filter.eventually_cofinite.2
  ((Set.finite_Icc (-(K:ℤ)) K).subset fun m hm => ?_))
 by_contra h
 have hle : |(m:ℝ)| ≤ M:=by
  by_contra hgt;refine hm ?_
  set x := |(m:ℝ)|
  have h1:=hM₁ x (((le_max_left _ _).trans (le_max_left _ _)).trans (not_le.1 hgt).le)
  rw[eH,sub_zero,abs_of_nonneg (by positivity)] at h1
  have hR':=(div_le_iff₀ hc).1 ((le_max_right _ _).trans (not_le.1 hgt).le)
  rw[dL (by positivity)]
  exact(mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by
   rw[← sq_abs (m:ℝ)];nlinarith : -c*(m:ℝ)^2+R*x ≤ -(c/4*x) + -(c/2)*x))
   (by positivity)).trans (by rw[g4,← mul_assoc];exact
    (mul_le_mul_of_nonneg_right h1.le (eB _)).trans_eq (one_mul _))
 have hab:=abs_le.1 (hle.trans ((le_max_left M 0).trans (Nat.le_ceil (max M 0))))
 exact h ⟨by exact_mod_cast hab.1,by exact_mod_cast hab.2⟩
noncomputable def aK {g:ℕ} (c R:ℝ) (p:ℕ) (n:Fin g→ℤ):ℝ :=(1+∑ j,|(n j:ℝ)|)^p*∏ j,rexp (-c*(n j:ℝ)^2+R * |(n j:ℝ)|)
lemma aE {g:ℕ} {c R:ℝ} (hc:0<c) (hR:0≤R) (p:ℕ) :
 Summable (aK (g:=g) c R p):=by
 have h0:∀ (R':ℝ),0≤R'→∀ m:ℕ,Summable fun n:Fin m→ℤ =>∏ j,rexp (-c*(n j:ℝ)^2+R' * |(n j:ℝ)|):=fun R' hR' m=>by
  have h1:Summable fun a:ℤ=>rexp (-c*(a:ℝ)^2+R' * |(a:ℝ)|):=by
   simpa using cf hc hR' 0
  induction m with
  | zero=>exact Summable.of_finite
  | succ m ih =>
   let e:ℤ × (Fin m→ℤ) ≃ (Fin (m+1)→ℤ):=⟨fun q=>fe q.1 q.2,fun f=>(f 0,Fin.tail f),fun _=>by simp,fun _=>by simp⟩
   refine e.summable_iff.1 ((summable_prod_of_nonneg fun _ =>fd fun _ _=>eB _).2 ?_)
   simp_rw [i2,e,Equiv.coe_fn_mk,i3,ib]
   exact⟨fun a=>ih.mul_left _,by simp_rw [tsum_mul_left];exact h1.mul_right _⟩
 refine Summable.of_nonneg_of_le
  (fun n=>mul_nonneg (by positivity) (fd fun _ _=>eB _))
  (fun n => ?_) (h0 (R+p) (by positivity) g)
 have h1:(1+∑ j,|(n j:ℝ)|)^p≤rexp ((p:ℝ)*∑ j,|(n j:ℝ)|):=(pow_le_pow_left₀ (by positivity)
  (by linarith [Real.add_one_le_exp (∑ j,|(n j:ℝ)|)]) p).trans_eq (Real.exp_nat_mul _ p).symm
 exact(mul_le_mul_of_nonneg_right h1 (fd fun _ _=>eB _)).trans_eq
  (by
   rw[dP,Real.exp_sum,← eN]
   exact d8 rfl fun j _=>by rw[← g4];congr 1;ring)
lemma bc {g:ℕ} {S:Matrix (Fin g) (Fin g) ℝ} {c M:ℝ}
 (hc:∀ v:Fin g→ℝ,c*(∑ j,v j^2)≤∑ j,∑ k,v j*S j k*v k)
 {z:Fin g→ℂ} (hz:∀ j,|(z j).im| ≤ M) (n:Fin g→ℤ) :
 ‖ak (ab S) z n‖≤aK (π*c) (2*π*M) 0 n:=by
 have hre:(I*(π:ℂ)*((∑ j,∑ k,(n j:ℂ)*ab S j k*(n k:ℂ)) +2*∑ j,(n j:ℂ)*z j)).re = -π*(∑ j,∑ k,(n j:ℝ)*S j k*(n k:ℝ)) - 2*π*∑ j,(n j:ℝ)*(z j).im:=by
  have hq:(∑ j,∑ k,(n j:ℂ)*ab S j k*(n k:ℂ)) =I*((∑ j,∑ k,(n j:ℝ)*S j k*(n k:ℝ):ℝ):ℂ):=by
   simp only[ab,dY,ofReal_sum,ofReal_mul,ofReal_intCast,dP]
   exact dE rfl fun _ _=>dE rfl fun _ _=>by ring
  rw[hq];simp only[mul_add,add_re,mul_re,mul_im,I_re,I_im,ofReal_re,ofReal_im,re_ofNat,im_ofNat,re_sum,im_sum,intCast_re,intCast_im,zero_mul,mul_zero,one_mul,zero_add,add_zero,sub_zero,zero_sub];ring
 simp only[ak,i4,hre,aK,pow_zero,one_mul,← Real.exp_sum,jh,fv,← dP]
 have h2 : -(∑ j,(n j:ℝ)*(z j).im)≤∑ j,M * |(n j:ℝ)| := by
  rw[← fu];exact eh fun j _=>by
   linarith [neg_abs_le ((n j:ℝ)*(z j).im),abs_mul (n j:ℝ) (z j).im,mul_le_mul_of_nonneg_left (hz j) (abs_nonneg (n j:ℝ))]
 nlinarith [pi_pos,mul_le_mul_of_nonneg_left (hc fun j=>(n j:ℝ)) pi_pos.le,mul_le_mul_of_nonneg_left h2 pi_pos.le,
  show (∑ j,M * |(n j:ℝ)|)=M*∑ j,|(n j:ℝ)| by rw[dP]]
lemma ci {g:ℕ} {S:Matrix (Fin g) (Fin g) ℝ}
 (hS:ai S) (z:Fin g→ℂ):Summable (ak (ab S) z):=by
 obtain⟨c,hc0,hc⟩:=aU hS
 exact Summable.of_norm_bounded
  (aE (mul_pos pi_pos hc0)
   (mul_nonneg (by positivity) (dW fun j _=>abs_nonneg (z j).im)) 0)
  (bc hc fun j=>dS (fun i _=>abs_nonneg (z i).im) (dx j))
lemma cr {g:ℕ} {S:Matrix (Fin g) (Fin g) ℝ}
 (hS:ai S) {f f':ℂ→Fin g→ℂ} {w₀:ℂ}
 (hf:∀ᶠ w in 𝓝 w₀,∀ j,HasDerivAt (fun u=>f u j) (f' w j) w)
 (hf':∃ K:ℝ,0≤K∧∀ᶠ w in 𝓝 w₀,∀ j,‖f' w j‖≤K) :
 HasDerivAt (fun w=>de (ab S) (f w))
  (∑' n:Fin g→ℤ,(2*(π:ℂ)*I*∑ j,(n j:ℂ)*f' w₀ j) *
   ak (ab S) (f w₀) n) w₀:=by
 obtain⟨c,hc0,hc⟩:=aU hS
 obtain⟨K,hK0,hKb⟩:=hf'
 let M:ℝ:=1+∑ j,|(f w₀ j).im|
 have hMb:∀ᶠ w in 𝓝 w₀,∀ j,|(f w j).im| ≤ M:=Filter.eventually_all.2 fun j =>(((continuous_abs.comp eW).continuousAt.comp
  (hf.self_of_nhds j).continuousAt).eventually (gt_mem_nhds (by
   have : |(f w₀ j).im| ≤ ∑ i,|(f w₀ i).im| :=dS (fun i _=>abs_nonneg (f w₀ i).im) (dx j)
   exact show |(f w₀ j).im| < 1+∑ i,|(f w₀ i).im| by linarith))).mono
  fun _=>le_of_lt
 obtain⟨δ,hδ,hb⟩:=Metric.eventually_nhds_iff_ball.1 (hf.and (hKb.and hMb))
 have hgd:∀ (n:Fin g→ℤ),∀ w∈dA w₀ δ,HasDerivAt
  (fun u=>ak (ab S) (f u) n)
  ((2*(π:ℂ)*I*∑ j,(n j:ℂ)*f' w j)*ak (ab S) (f w) n) w :=
  fun n w hw=>by
   have hs:HasDerivAt (fun u=>∑ j,(n j:ℂ)*f u j) (∑ j,(n j:ℂ)*f' w j) w :=HasDerivAt.fun_sum fun j _=>((hb w hw).1 j).const_mul (n j:ℂ)
   simpa only[ak,mul_comm (cexp _)] using
    ((((hs.const_mul 2).const_add _).const_mul (I*(π:ℂ))).congr_deriv (by ring)).cexp
 have hgb:∀ (n:Fin g→ℤ),∀ w∈dA w₀ δ,‖(2*(π:ℂ)*I*∑ j,(n j:ℂ)*f' w j)*ak (ab S) (f w) n‖ ≤2*π*K*aK (π*c) (2*π*M) 1 n:=fun n w hw=>by
  have hs:‖∑ j,(n j:ℂ)*f' w j‖≤K*(1+∑ j,|(n j:ℝ)|):=by
   have h1:‖∑ j,(n j:ℂ)*f' w j‖≤(∑ j,|(n j:ℝ)|)*K:=by
    rw[ez];refine(norm_sum_le _ _).trans (eh fun j _ => ?_)
    rw[norm_mul,fY]
    exact mul_le_mul_of_nonneg_left ((hb w hw).2.1 j) (abs_nonneg _)
   have h2:0≤∑ j,|(n j:ℝ)| := dW fun _ _=>abs_nonneg _
   nlinarith
  have ht:=bc hc (hb w hw).2.2 n
  rw[norm_mul,norm_mul,norm_mul,norm_I,mul_one,norm_mul,eI,norm_real,dL pi_pos.le]
  simp only[aK,pow_zero,one_mul,pow_one] at ht ⊢
  exact(mul_le_mul (mul_le_mul_of_nonneg_left hs (by positivity)) ht
   (norm_nonneg _) (by positivity)).trans_eq (by ring)
 exact hasDerivAt_tsum_of_isPreconnected
  ((aE (mul_pos pi_pos hc0) (by positivity) 1).mul_left _)
  el (convex_ball _ _).isPreconnected hgd hgb (dG hδ)
  (ci hS (f w₀)) (dG hδ)
lemma aA {g:ℕ} {S:Matrix (Fin g) (Fin g) ℝ}
 (hS:ai S) (z:Fin g→ℂ) (k:Fin g) :
 HasDerivAt (fun w=>de (ab S) (dK z k w))
  (∑' n:Fin g→ℤ,2*(π:ℂ)*I*(n k:ℂ)*ak (ab S) z n) (z k):=by
 have hd:=cr hS (w₀:=z k)
  (f:=fun w=>dK z k w) (f':=fun _ j=>if j=k then 1 else 0)
  (Eventually.of_forall fun w j=>by
   by_cases h : j=k
   · subst h;rw[if_pos rfl]
     exact(hasDerivAt_id w).congr_of_eventuallyEq (Eventually.of_forall fun u=>Function.update_self j u z)
   · rw[if_neg h]
     exact(hasDerivAt_const w (z j)).congr_of_eventuallyEq (Eventually.of_forall fun u=>Function.update_of_ne h u z))
  ⟨1,zero_le_one,Eventually.of_forall fun _ j=>by split_ifs <;> norm_num⟩
 simpa only[g8,mul_ite,mul_one,mul_zero,gd,dx,↓reduceIte,mul_assoc] using hd
lemma bY {g:ℕ} (B:Matrix (Fin g) (Fin g) ℂ) (z:Fin g→ℂ) :
 de B (-z)=de B z:=by
 rw[aR,aR,← (Equiv.neg (Fin g→ℤ)).tsum_eq]
 exact tsum_congr fun n=>by simp[ak]
lemma aO {g:ℕ} (B:Matrix (Fin g) (Fin g) ℂ) (z:Fin g→ℂ)
 (m:Fin g→ℤ):de B (fun j=>z j+(m j:ℂ))=de B z :=
 tsum_congr fun n=>by
  dsimp only[ak];rw[show I*(π:ℂ)*((∑ j,∑ k,(n j:ℂ)*B j k*(n k:ℂ)) +2*∑ j,(n j:ℂ)*(z j+(m j:ℂ))) =I*(π:ℂ)*((∑ j,∑ k,(n j:ℂ)*B j k*(n k:ℂ))+2*∑ j,(n j:ℂ)*z j) +((∑ j,n j*m j:ℤ):ℂ)*(2*(π:ℂ)*I) by
   simp only[Int.cast_sum,Int.cast_mul,mul_add,fv];ring,
   ep,Complex.exp_int_mul_two_pi_mul_I,mul_one]
lemma a5 {g:ℕ} {S:Matrix (Fin g) (Fin g) ℝ}
 (hS:S.IsSymm) (z:Fin g→ℂ) (m:Fin g→ℤ) :
 let B:=ab S
 de B (fun j=>z j+∑ k,B j k*(m k:ℂ)) =cexp (-I*(π:ℂ)*((∑ j,∑ k,(m j:ℂ)*B j k*(m k:ℂ)) +
  2*∑ j,(m j:ℂ)*z j))*de B z:=by
 intro B
 rw[aR,aR,← (Equiv.subRight m).tsum_eq,← tsum_mul_left]
 refine tsum_congr fun n => ?_
 have ha:∀ j,Equiv.subRight m n j=n j - m j:=fun _=>rfl
 simp only[ak,ha,Int.cast_sub,← ep];congr 1
 have hc:(∑ j,∑ k,(m j:ℂ)*B j k*(n k:ℂ))=∑ j,∑ k,(n j:ℂ)*B j k*(m k:ℂ):=by
  rw[ij];exact dE rfl fun j _=>dE rfl fun k _=>by
   simp only[B,ab,dY,hS.apply k j];ring
 have h1:(∑ j,∑ k,((n j:ℂ) - (m j:ℂ))*B j k*((n k:ℂ) - (m k:ℂ))) =(∑ j,∑ k,(n j:ℂ)*B j k*(n k:ℂ)) - 2*(∑ j,∑ k,(n j:ℂ)*B j k*(m k:ℂ)) +∑ j,∑ k,(m j:ℂ)*B j k*(m k:ℂ):=by
  simp_rw [sub_mul,mul_sub,eG];rw[hc];ring
 have h2:(∑ j,((n j:ℂ) - (m j:ℂ))*(z j+∑ k,B j k*(m k:ℂ))) =(∑ j,(n j:ℂ)*z j) - (∑ j,(m j:ℂ)*z j) +(∑ j,∑ k,(n j:ℂ)*B j k*(m k:ℂ)) - ∑ j,∑ k,(m j:ℂ)*B j k*(m k:ℂ):=by
  simp_rw [mul_add,sub_mul,dP,← mul_assoc,fv,eG];ring
 rw[h1,h2];ring
lemma ba {g:ℕ} (B:Matrix (Fin g) (Fin g) ℂ) (z:Fin g→ℂ)
 (k:Fin g):df B (-z) k = -df B z k:=by
 simp only[df,bY,show (fun w=>de B (dK (-z) k w)) =fun w=>de B (dK z k (-w)) from funext fun w=>by
  rw[← bY B (dK z k (-w))]
  exact congrArg (de B) (funext fun j=>by by_cases h : j=k <;> simp[h])]
 rw[show deriv (fun w=>de B (dK z k (-w))) ((-z) k) = -deriv (fun w=>de B (dK z k w)) (z k) by
  simpa using deriv_comp_neg (fun w=>de B (dK z k w)) (-z k),neg_div]
lemma bb {g:ℕ} (B:Matrix (Fin g) (Fin g) ℂ) (z:Fin g→ℂ)
 (m:Fin g→ℤ) (k:Fin g) :
 df B (fun j=>z j+(m j:ℂ)) k=df B z k:=by
 simp only[df,aO,
  show (fun w=>de B (dK (fun j=>z j+(m j:ℂ)) k w)) =fun w=>de B (dK z k (w + -(m k:ℂ))) from funext fun w=>by
   rw[← aO B (dK z k (w + -(m k:ℂ))) m]
   exact congrArg (de B) (funext fun j=>by by_cases h : j=k <;> simp[h])]
 rw[deriv_comp_add_const (fun w=>de B (dK z k w)),add_neg_cancel_right]
lemma bJ {g:ℕ} {S:Matrix (Fin g) (Fin g) ℝ}
 (hS:ai S) (z:Fin g→ℂ) (hz:de (ab S) z≠0)
 (m:Fin g→ℤ) (k:Fin g) :
 let B:=ab S
 df B (fun j=>z j+∑ l,B j l*(m l:ℂ)) k =
  df B z k - 2*(π:ℂ)*I*(m k:ℂ):=by
 intro B
 let sh:=∑ l,B k l*(m l:ℂ)
 let z':Fin g→ℂ:=fun j=>z j+∑ l,B j l*(m l:ℂ)
 let A:ℂ→ℂ:=fun w=>cexp (-I*(π:ℂ) *((∑ j,∑ l,(m j:ℂ)*B j l*(m l:ℂ))+2*∑ j,(m j:ℂ)*dK z k w j))
 let F:ℂ→ℂ:=fun w=>de B (dK z k w)
 have hfg:∀ w,de B (dK z' k (w+sh))=A w*F w:=fun w=>by
  rw[show dK z' k (w+sh)=fun j=>dK z k w j+∑ l,B j l*(m l:ℂ)
   from funext fun j=>by by_cases h : j=k <;> simp[z',sh,h]]
  exact a5 hS.1 _ m
 have hsum:HasDerivAt (fun w=>∑ j,(m j:ℂ)*dK z k w j) (m k:ℂ) (z k):=by
  simpa using HasDerivAt.fun_sum (u:=dO) fun j _ =>(show HasDerivAt (fun w=>(m j:ℂ)*dK z k w j)
   (if j=k then (m k : ℂ) else 0) (z k) by
    by_cases h : j=k
    · subst h;simpa[Function.update_self] using (hasDerivAt_id (z j)).const_mul (m j:ℂ)
    · simpa[Function.update_of_ne h,h] using hasDerivAt_const (z k) ((m j:ℂ)*z j))
 have hA:HasDerivAt A (-2*(π:ℂ)*I*(m k:ℂ)*A (z k)) (z k):=by
  simpa only[A,mul_comm (cexp _)] using
   ((((hsum.const_mul 2).const_add _).const_mul (-I*(π:ℂ))).congr_deriv (by ring)).cexp
 have hp:=(hA.mul (aA hS z k).differentiableAt.hasDerivAt).congr_of_eventuallyEq
  (Eventually.of_forall hfg)
 have hsh:HasDerivAt (fun w=>de B (dK z' k w))
  (-2*(π:ℂ)*I*(m k:ℂ)*A (z k)*F (z k)+A (z k)*deriv F (z k)) (z' k):=by
  have hp':HasDerivAt (fun w=>de B (dK z' k (w+sh)))
   (-2*(π:ℂ)*I*(m k:ℂ)*A (z k)*F (z k)+A (z k)*deriv F (z k))
   (z' k - sh):=by rwa[show z' k - sh=z k by simp[z',sh]]
  have hc:=(HasDerivAt.comp (z' k) hp' ((hasDerivAt_id (z' k)).sub_const sh)).congr_deriv (mul_one _)
  simpa only[iP,id_eq,sub_add_cancel] using hc
 have hFz:F (z k)=de B z:=by simp[F,g8]
 change deriv (fun w=>de B (dK z' k w)) (z' k)/de B z' =deriv F (z k)/de B z - _
 rw[hsh.deriv,show de B z'=A (z k)*de B z by
  simpa[z',sh,F,g8] using hfg (z k),hFz]
 have hAnz:A (z k)≠0:=eU _
 rw[add_div,mul_div_mul_left _ _ hAnz,show -2*(π:ℂ)*I*(m k:ℂ)*A (z k)*de B z =
  (A (z k)*de B z)*(-2*(π:ℂ)*I*(m k:ℂ)) by ring,
  mul_div_cancel_left₀ _ (mul_ne_zero hAnz hz),add_comm,sub_eq_add_neg];ring
lemma cR {s:ℝ} (hs:0<s) (x α:ℝ) :
 (∑' n:ℤ,cexp (-(π:ℂ)*(s:ℂ)*(n:ℂ)^2 +2*(π:ℂ)*I*(n:ℂ)*((x:ℂ)+I*(s:ℂ)*(α:ℂ)))) =((√s)⁻¹:ℝ)*∑' m:ℤ,cexp (-(π:ℂ)/(s:ℂ)*((x:ℂ) - (m:ℂ))^2 +
  (π:ℂ)*(s:ℂ)*(α:ℂ)^2 - 2*(π:ℂ)*I*((x:ℂ) - (m:ℂ))*(α:ℂ)):=by
 let z:ℂ:=(x:ℂ)+I*(s:ℂ)*(α:ℂ)
 have hsn:(s:ℂ)≠0:=ofReal_ne_zero.2 hs.ne'
 have hτn:I*(s:ℂ)≠0:=mul_ne_zero I_ne_zero hsn
 rw[show (∑' n:ℤ,cexp (-(π:ℂ)*(s:ℂ)*(n:ℂ)^2+2*(π:ℂ)*I*(n:ℂ)*z)) =jacobiTheta₂ z (I*(s:ℂ)) from tsum_congr fun n=>congrArg cexp
  (by linear_combination -(π:ℂ)*(s:ℂ)*(n:ℂ)^2*I_sq),
  jacobiTheta₂_functional_equation,show -I*(I*(s:ℂ))=(s:ℂ) by
   linear_combination -(s:ℂ)*I_sq,show (1/2:ℂ)=((1/2:ℝ):ℂ) by norm_num,
  ← ofReal_cpow hs.le,← d9,one_div,← ofReal_inv,mul_assoc,jacobiTheta₂,
  ← tsum_mul_left]
 refine congrArg _ (tsum_congr fun m => ?_)
 simp only[jacobiTheta₂_term,← ep];congr 1
 rw[show -1/(I*(s:ℂ))=I/(s:ℂ) by
  rw[div_eq_iff hτn];field_simp [hsn];linear_combination -I_sq,
  show z/(I*(s:ℂ))=(α:ℂ) - I*(x:ℂ)/(s:ℂ) by
   rw[div_eq_iff hτn];dsimp only[z];field_simp [hsn];linear_combination (x:ℂ)*I_sq,
  show -(π:ℂ)*I*z^2/(I*(s:ℂ)) = -(π:ℂ)*z^2/(s:ℂ) by
   field_simp [hsn,I_ne_zero]]
 dsimp only[z];field_simp [hsn]
 linear_combination (-(s:ℂ)^2*(α:ℂ)^2+(m:ℂ)^2 - 2*(x:ℂ)*(m:ℂ))*I_sq
lemma cL {g:ℕ} {S:Matrix (Fin (g+1)) (Fin (g+1)) ℝ}
 (hS:ai S) (hs:0<S 0 0)
 (hT:ai (gS fun j k:Fin g =>S j.succ k.succ - (S 0 0)⁻¹*S 0 j.succ*S 0 k.succ)) :
 let s:=S 0 0;let u:Fin g→ℝ:=fun j=>S 0 j.succ
 let T:Matrix (Fin g) (Fin g) ℝ:=gS fun j k=>S j.succ k.succ - s⁻¹*u j*u k
 S.det=s*T.det∧∀ (y0:ℝ) (y:Fin g→ℝ),(∑ j,∑ k,(fe y0 y:Fin (g+1)→ℝ) j*S⁻¹ j k *(fe y0 y:Fin (g+1)→ℝ) k)=s⁻¹*y0^2 +
  ∑ j,∑ k,(y j - s⁻¹*y0*u j)*T⁻¹ j k*(y k - s⁻¹*y0*u k):=by
 intro s u T
 let L:Matrix (Fin (g+1)) (Fin (g+1)) ℝ:=gS fun j k =>e5 (e5 1 (fun _=>0) k)
  (fun j'=>e5 (-(s⁻¹*u j')) (fun k'=>if j'=k' then 1 else 0) k) j
 let B:Matrix (Fin (g+1)) (Fin (g+1)) ℝ:=gS fun j k =>e5 (e5 s (fun _=>0) k) (fun j'=>e5 0 (fun k'=>T j' k') k) j
 let D:Matrix (Fin (g+1)) (Fin (g+1)) ℝ:=gS fun j k =>e5 (e5 s⁻¹ (fun _=>0) k) (fun j'=>e5 0 (fun k'=>T⁻¹ j' k') k) j
 have hLd:L.det=1:=by
  rw[Matrix.det_of_isLowerTriangular L fun j k (h:j<k)=>by
   cases j using e5 <;> cases k using e5
   · exact(lt_irrefl 0 h).elim
   · rfl
   · exact(Nat.not_lt_zero _ h).elim
   · exact if_neg (Fin.succ_lt_succ_iff.1 h).ne]
  exact Finset.prod_eq_one fun j _=>by cases j using e5 <;> simp[L]
 have hLSL:L*S*L.transpose=B:=by
  ext j k;simp only[hO,h7,fw,L,B,dY]
  cases j using e5 <;> cases k using e5 <;>
   simp only[Fin.cases_zero,Fin.cases_succ,ite_mul,mul_ite,one_mul,mul_one,zero_mul,mul_zero,g9,gC,dx,↓reduceIte,add_zero,s,u,T,dY,show ∀ i:Fin g,S i.succ 0=S 0 i.succ
    from fun i=>hS.1.apply 0 i.succ] <;> field_simp [hs.ne'] <;> ring
 refine⟨by
  have hd:=congrArg Matrix.det hLSL
  rw[Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,hLd,one_mul,mul_one] at hd
  rw[hd,Matrix.det_succ_row_zero,fw]
  simp[B,show B.submatrix Fin.succ Fin.succ=T from Matrix.ext fun _ _=>rfl],fun y0 y => ?_⟩
 have hTu:=(eJ _).1 (ce hT).1
 have hSu:=(eJ _).1 (ce hS).1
 have hLu:IsUnit L.det:=hLd ▸ isUnit_one
 have hBD:B*D=1:=by
  ext j k;simp only[hO,fw,B,D,dY,hK]
  cases j using e5 <;> cases k using e5 <;>
   simp[s,mul_inv_cancel₀ hs.ne',Fin.succ_ne_zero,(Fin.succ_ne_zero _).symm,Fin.succ_inj,← hO,go T hTu,hK]
 have hSi:S⁻¹=L.transpose*D*L:=by
  have hm:S*(L.transpose*D*L)=1:=by
   rw[← iE (S*_),← gn L hLu,gJ L⁻¹,
    show L*(S*(L.transpose*D*L))=L*S*L.transpose*D*L by
     simp only[gJ],hLSL,hBD,iE,gn L hLu]
  rw[← Matrix.mul_one S⁻¹,← hm,← gJ,gn S hSu,iE]
 let yv:Fin (g+1)→ℝ:=fe y0 y
 let Ly:=L.mulVec yv
 have hq:(∑ j,∑ k,yv j*(L.transpose*D*L) j k*yv k)=∑ a,∑ b,Ly a*D a b*Ly b:=by
  calc ∑ j,∑ k,yv j*(L.transpose*D*L) j k*yv k
   = ∑ j,yv j*(L.transpose*D*L).mulVec yv j :=dE rfl fun j _=>by simp[eS,dotProduct,dP,mul_assoc]
   _ = yv ⬝ᵥ L.transpose.mulVec (D.mulVec Ly):=by simp[dotProduct,Ly,f1,gJ]
   _ = Ly ⬝ᵥ D.mulVec Ly:=by rw[Matrix.dotProduct_mulVec,Matrix.vecMul_transpose]
   _ = ∑ a,∑ b,Ly a * D a b * Ly b :=dE rfl fun a _=>by simp[eS,dotProduct,dP,mul_assoc]
 rw[hSi];change (∑ j,∑ k,yv j*(L.transpose*D*L) j k*yv k)=_;rw[hq]
 have h0:Ly 0=y0:=by simp[Ly,eS,dotProduct,fw,L,yv]
 have hs':∀ j:Fin g,Ly j.succ=y j - s⁻¹*y0*u j:=fun j=>by
  simp[Ly,eS,dotProduct,fw,L,yv];ring
 simp[fw,h0,hs',D];ring
lemma cD {g:ℕ} {S:Matrix (Fin (g+1)) (Fin (g+1)) ℝ}
 (hS:ai S) (hs:0<S 0 0) (w0:ℝ) (w:Fin g→ℝ) :
 (∑ j,∑ k,(fe w0 w:Fin (g+1)→ℝ) j*S j k*(fe w0 w:Fin (g+1)→ℝ) k) =S 0 0*(w0+(S 0 0)⁻¹*∑ j,S 0 j.succ*w j)^2 +
  ∑ j,∑ k,w j*(S j.succ k.succ - (S 0 0)⁻¹*S 0 j.succ*S 0 k.succ)*w k:=by
 simp only[fw,i3,ib,
  show ∀ j:Fin g,S j.succ 0=S 0 j.succ from fun j=>hS.1.apply 0 j.succ,
  fv,show ∀ j:Fin g,w0*S 0 j.succ*w j=w0*(S 0 j.succ*w j) from
   fun _=>by ring,show ∀ j:Fin g,w j*S 0 j.succ*w0=w0*(S 0 j.succ*w j) from
   fun _=>by ring,← dP,show ∀ j k:Fin g,
   w j*(S j.succ k.succ - (S 0 0)⁻¹*S 0 j.succ*S 0 k.succ)*w k =w j*S j.succ k.succ*w k - (S 0 0)⁻¹*((S 0 j.succ*w j)*(S 0 k.succ*w k)) from
   fun _ _=>by ring,eG]
 rw[← ez];field_simp [hs.ne'];ring
lemma cg {g:ℕ} {S:Matrix (Fin g) (Fin g) ℝ}
 (hS:ai S) (v:Fin g→ℝ) :
 Summable fun m:Fin g→ℤ =>
  rexp (-π*∑ j,∑ k,(v j - (m j:ℝ))*S j k*(v k - (m k:ℝ))):=by
 obtain⟨c,hc0,hc⟩:=aU hS
 refine Summable.of_nonneg_of_le (fun _=>eB _) (fun m => ?_)
  ((aE (g:=g) (mul_pos (half_pos pi_pos) hc0) le_rfl 0).mul_left
   (rexp (π*c*∑ j,v j^2)))
 simp only[aK,pow_zero,one_mul,← Real.exp_sum,← g4,jh,zero_mul,add_zero,← dP]
 have h2:(1/2:ℝ)*(∑ j,(m j:ℝ)^2) - (∑ j,v j^2)≤∑ j,(v j - (m j:ℝ))^2:=by
  rw[dP,← eG]
  exact eh fun j _=>by nlinarith [sq_nonneg (v j - (m j:ℝ)/2)]
 nlinarith [pi_pos,mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h2 hc0.le).trans
  (hc fun j=>v j - (m j:ℝ))) pi_pos.le]
lemma c8 {g:ℕ} {S:Matrix (Fin (g+1)) (Fin (g+1)) ℝ}
 (hS:ai S) (hs:0<S 0 0) (v:Fin (g+1)→ℝ) (n':Fin g→ℤ) :
 let s:=S 0 0;let u:Fin g→ℝ:=fun j=>S 0 j.succ
 let T:Matrix (Fin g) (Fin g) ℝ:=gS fun j k=>S j.succ k.succ - s⁻¹*u j*u k
 (∑' n0:ℤ,ak (ab S) (dg v) (fe n0 n')) =(((√s)⁻¹:ℝ):ℂ)*∑' m0:ℤ,((rexp (-π/s*(v 0 - (m0:ℝ))^2):ℝ):ℂ) *ak (ab T)
  (dg fun j=>v j.succ - s⁻¹*(v 0 - (m0:ℝ))*u j) n':=by
 intro s u T
 let α:ℝ:=s⁻¹*∑ j,u j*(n' j:ℝ)
 have ht:∀ n0:ℤ,ak (ab S) (dg v) (fe n0 n') =cexp (-(π:ℂ)*(s:ℂ)*(n0:ℂ)^2 +2*(π:ℂ)*I*(n0:ℂ)*((v 0:ℂ)+I*(s:ℂ)*(α:ℂ))) *cexp (-(π:ℂ)*(s:ℂ)*(α:ℂ)^2 -
  (π:ℂ)*(∑ j,∑ k,(n' j:ℂ)*(T j k:ℂ)*(n' k:ℂ)) +
  2*(π:ℂ)*I*∑ j,(n' j:ℂ)*(v j.succ:ℂ)):=fun n0=>by
  simp only[ak,← ep,dg,ab,dY];congr 1
  have hq:=congrArg (fun r:ℝ=>(r:ℂ)) (cD hS hs (n0:ℝ) fun j=>(n' j:ℝ))
  rw[show (∑ j,∑ k,((fe n0 n':Fin (g+1)→ℤ) j:ℂ)*(I*(S j k:ℂ)) *((fe n0 n':Fin (g+1)→ℤ) k:ℂ))=I*((∑ j,∑ k,(fe (n0:ℝ) (fun i=>(n' i:ℝ)):Fin (g+1)→ℝ) j*S j k *(fe (n0:ℝ) (fun i=>(n' i:ℝ)):Fin (g+1)→ℝ) k:ℝ):ℂ) by
   simp only[ofReal_sum,ofReal_mul,dP]
   exact dE rfl fun j _=>dE rfl fun k _=>by
    cases j using e5 <;> cases k using e5 <;> simp <;> ring,
   hq,fw]
  simp only[i3,ib,T,dY,α,s,u];push_cast
  linear_combination ((π:ℂ)*((S 0 0:ℂ)*((n0:ℂ)+(S 0 0:ℂ)⁻¹ *∑ j,(S 0 j.succ:ℂ)*(n' j:ℂ))^2 +∑ j,∑ k,(n' j:ℂ)*((S j.succ k.succ:ℂ) -
   (S 0 0:ℂ)⁻¹*(S 0 j.succ:ℂ)*(S 0 k.succ:ℂ))*(n' k:ℂ)) -
   2*(π:ℂ)*(n0:ℂ)*(S 0 0:ℂ) *((S 0 0:ℂ)⁻¹*∑ j,(S 0 j.succ:ℂ)*(n' j:ℂ)))*I_sq
 simp_rw [ht];rw[tsum_mul_right,cR hs (v 0) α,mul_assoc,← tsum_mul_right]
 refine congrArg _ (tsum_congr fun m0 => ?_)
 simp only[ak,dg,ab,dY,ofReal_exp,← ep]
 congr 1;simp only[α];push_cast
 rw[show (∑ j,∑ k,(n' j:ℂ)*(I*(T j k:ℂ))*(n' k:ℂ)) =I*∑ j,∑ k,(n' j:ℂ)*(T j k:ℂ)*(n' k:ℂ) by
  simp_rw [dP];exact dE rfl fun _ _ =>dE rfl fun _ _=>by ring,
  show (∑ j,(n' j:ℂ)*((v j.succ:ℂ) - (s:ℂ)⁻¹*((v 0:ℂ) - (m0:ℂ))*(u j:ℂ))) =(∑ j,(n' j:ℂ)*(v j.succ:ℂ)) - ((v 0:ℂ) - (m0:ℂ)) *((s:ℂ)⁻¹*∑ j,(u j:ℂ)*(n' j:ℂ)) by
   simp_rw [mul_sub,eG,dP]
   exact congrArg (_ - ·) (dE rfl fun _ _=>by ring)]
 linear_combination -(π:ℂ)*(∑ j,∑ k,(n' j:ℂ)*(T j k:ℂ)*(n' k:ℂ))*I_sq
lemma cM {g:ℕ} {T:Matrix (Fin g) (Fin g) ℝ}
 (hT:ai T) {s:ℝ} (hs:0<s) (v:Fin (g+1)→ℝ) (u:Fin g→ℝ) :
 Summable fun p:(Fin g→ℤ) × ℤ =>((rexp (-π/s*(v 0 - (p.2:ℝ))^2):ℝ):ℂ) *ak (ab T)
  (dg fun j=>v j.succ - s⁻¹*(v 0 - (p.2:ℝ))*u j) p.1:=by
 have hm0:Summable fun m0:ℤ=>rexp (-π/s*(v 0 - (m0:ℝ))^2):=Summable.of_nonneg_of_le (fun _=>eB _)
  (fun m0=>by
   simp only[pow_zero,one_mul,← g4,jh]
   have :v 0*(m0:ℝ) ≤ |v 0| * |(m0:ℝ)| := abs_mul (v 0) (m0:ℝ) ▸ le_abs_self _
   have := div_pos pi_pos hs;nlinarith [show -π/s*(v 0 - (m0:ℝ))^2 =
    -(π/s)*v 0^2 - (π/s)*(m0:ℝ)^2+2*(π/s)*(v 0*(m0:ℝ)) by ring])
  ((cf (div_pos pi_pos hs)
   (by positivity:0≤2*(π/s) * |v 0|) 0).mul_left (rexp (-(π/s)*v 0^2)))
 obtain⟨cT,hcT0,hcT⟩:=aU hT
 have hmj:=aE (g:=g) (mul_pos pi_pos hcT0) le_rfl 0
 let fa:(Fin g→ℤ)→ℝ:=aK (π*cT) 0 0
 let fb:ℤ→ℝ:=fun m0=>rexp (-π/s*(v 0 - (m0:ℝ))^2)
 have hpr:Summable fun p:(Fin g→ℤ) × ℤ=>fb p.2*fa p.1 :=(summable_prod_of_nonneg fun p=>mul_nonneg (eB _)
  (by
   simp only[fa,aK,pow_zero,one_mul]
   exact fd fun _ _=>eB _)).2
  ⟨fun n=>hm0.mul_right (fa n),(hmj.mul_left (∑' m0,fb m0)).congr fun n=>tsum_mul_right.symm⟩
 refine Summable.of_norm_bounded hpr fun p => ?_
 rw[norm_mul,norm_real,dL (eB _)]
 have h0:=bc (M:=0) hcT
  (z:=dg fun j=>v j.succ - s⁻¹*(v 0 - (p.2:ℝ))*u j)
  (fun j=>by simp[dg]) p.1
 rw[mul_zero] at h0;exact mul_le_mul_of_nonneg_left h0 (eB _)
lemma db {g:ℕ} {S:Matrix (Fin (g+1)) (Fin (g+1)) ℝ}
 (hS:ai S) (hs:0<S 0 0) :
 ai (gS fun j k:Fin g =>S j.succ k.succ - (S 0 0)⁻¹*S 0 j.succ*S 0 k.succ):=
 ⟨Matrix.ext fun j k=>by
  simp only[h7,dY,hS.1.apply];ring,
  fun w ⟨j0,hj0⟩=>by
   have hp:=hS.2 (fe (-((S 0 0)⁻¹*∑ j,S 0 j.succ*w j)) w)
    ⟨j0.succ,by simpa only[ib] using hj0⟩
   rw[cD hS hs] at hp
   simp only[dY] at hp ⊢
   have h0:(S 0 0)*(-((S 0 0)⁻¹*∑ j,S 0 j.succ*w j) +(S 0 0)⁻¹*∑ j,S 0 j.succ*w j)^2=0:=by ring
   linarith⟩
lemma c4 {g:ℕ} (s:ℝ) (u:Fin g→ℝ)
 (T:Matrix (Fin g) (Fin g) ℝ) (M:Matrix (Fin (g+1)) (Fin (g+1)) ℝ)
 (hIH:∀ w:Fin g→ℝ,de (ab T) (dg w) =(((√T.det)⁻¹:ℝ):ℂ)*∑' m:Fin g→ℤ,((rexp (-π*∑ j,∑ k,(w j - (m j:ℝ))*T⁻¹ j k*(w k - (m k:ℝ))):ℝ):ℂ))
 (hinv:∀ (a:ℝ) (b:Fin g→ℝ),(∑ j:Fin (g+1),∑ k:Fin (g+1),(fe a b:Fin (g+1)→ℝ) j*M j k*(fe a b:Fin (g+1)→ℝ) k) =s⁻¹*a^2+∑ j,∑ k,(b j - s⁻¹*a*u j)*T⁻¹ j k*(b k - s⁻¹*a*u k))
 (v:Fin (g+1)→ℝ) (m0:ℤ) :
 (∑' n':Fin g→ℤ,((rexp (-π/s*(v 0 - (m0:ℝ))^2):ℝ):ℂ) *ak (ab T)
  (dg fun j=>v j.succ - s⁻¹*(v 0 - (m0:ℝ))*u j) n') =
  (((√T.det)⁻¹:ℝ):ℂ)*∑' m':Fin g→ℤ,((rexp (-π*∑ j,∑ k,(v j - ((fe m0 m':Fin (g+1)→ℤ) j:ℝ))*M j k *
   (v k - ((fe m0 m':Fin (g+1)→ℤ) k:ℝ))):ℝ):ℂ):=by
 rw[tsum_mul_left,← aR,hIH,← mul_assoc,mul_comm _ (((√T.det)⁻¹:ℝ):ℂ),mul_assoc,← tsum_mul_left]
 refine congrArg _ (tsum_congr fun m' => ?_)
 generalize T⁻¹=N at hinv ⊢
 rw[← ofReal_mul,← g4];congr 2
 have hl:(∑ j,∑ k,(v j - ((fe m0 m':Fin (g+1)→ℤ) j:ℝ))*M j k *(v k - ((fe m0 m':Fin (g+1)→ℤ) k:ℝ))) =∑ j:Fin (g+1),∑ k:Fin (g+1),(fe (v 0 - (m0:ℝ)) (fun i=>v i.succ - (m' i:ℝ)):Fin (g+1)→ℝ) j*M j k *
  (fe (v 0 - (m0:ℝ)) (fun i=>v i.succ - (m' i:ℝ)):Fin (g+1)→ℝ) k :=
  dE rfl fun j _=>dE rfl fun k _=>by
   cases j using e5 <;> cases k using e5 <;> simp only[i3,ib]
 have hr:(∑ j,∑ k,(v j.succ - s⁻¹*(v 0 - (m0:ℝ))*u j - (m' j:ℝ))*N j k *(v k.succ - s⁻¹*(v 0 - (m0:ℝ))*u k - (m' k:ℝ))) =∑ j,∑ k,(v j.succ - (m' j:ℝ) - s⁻¹*(v 0 - (m0:ℝ))*u j)*N j k *(v k.succ - (m' k:ℝ) - s⁻¹*(v 0 - (m0:ℝ))*u k):=
  dE rfl fun j _=>dE rfl fun k _=>by ring
 rw[hl,hinv,hr];ring
lemma da {α β:Type*} {f:α × β→ℂ}
 (h:Summable f):(∑' a,∑' b,f (a,b))=∑' b,∑' a,f (a,b):=
 by
 have hg:Summable fun p:β × α=>f (p.2,p.1):=(Equiv.prodComm β α).summable_iff.2 h
 exact Summable.tsum_comm' (f:=fun b a=>f (a,b)) hg
  (fun b=>hg.prod_factor b) (fun a=>h.prod_factor a)
lemma cB (g:ℕ):∀ (S:Matrix (Fin g) (Fin g) ℝ),ai S→∀ v:Fin g→ℝ,de (ab S) (dg v) =(((√S.det)⁻¹:ℝ):ℂ)*∑' m:Fin g→ℤ,((rexp (-π*∑ j,∑ k,(v j - (m j:ℝ))*S⁻¹ j k*(v k - (m k:ℝ))):ℝ):ℂ):=by
 induction g with
 | zero=>intro S _ v;simp[aR,tsum_fintype,ak]
 | succ g ih =>
  intro S hS v
  let s:=S 0 0;let u:Fin g→ℝ:=fun j=>S 0 j.succ
  have hs : 0 < s:=by simpa[s] using hS.2 (fun j=>if j=0 then 1 else 0) ⟨0,by simp⟩
  let T:Matrix (Fin g) (Fin g) ℝ:=gS fun j k=>S j.succ k.succ - s⁻¹*u j*u k
  have hT:ai T:=db hS hs
  obtain⟨hdet,hinv⟩:=cL hS hs hT
  let e:ℤ × (Fin g→ℤ) ≃ (Fin (g+1)→ℤ):=⟨fun p=>fe p.1 p.2,fun f=>(f 0,Fin.tail f),fun _=>by simp,fun _=>by simp⟩
  have hsa:Summable fun p:ℤ × (Fin g→ℤ)=>ak (ab S) (dg v) (e p):=e.summable_iff.2 (ci hS (dg v))
  rw[aR,← e.tsum_eq,hsa.tsum_prod' fun a=>hsa.prod_factor a,da hsa]
  generalize hSM:S⁻¹=M at hinv ⊢
  have hsl:∀ n':Fin g→ℤ,(∑' n0:ℤ,ak (ab S) (dg v) (e (n0,n')))=_ :=c8 hS hs v
  have hps:=cM hT hs v u
  rw[tsum_congr hsl,tsum_mul_left,da hps]
  have hih:∀ m0:ℤ,(∑' n':Fin g→ℤ,((rexp (-π/s*(v 0 - (m0:ℝ))^2):ℝ):ℂ) *ak (ab T)
   (dg fun j=>v j.succ - s⁻¹*(v 0 - (m0:ℝ))*u j) n') =
   (((√T.det)⁻¹:ℝ):ℂ)*∑' m':Fin g→ℤ,((rexp (-π*∑ j,∑ k,(v j - (e (m0,m') j:ℝ))*M j k*(v k - (e (m0,m') k:ℝ))):ℝ):ℂ):=
   c4 s u T M (ih T hT) (fun a b=>by simpa only[mul_comm a s⁻¹] using hinv a b) v
  have hM:ai M:=hSM ▸ c7 hS
  have hdg:Summable fun p:ℤ × (Fin g→ℤ)=>((rexp (-π*∑ j,∑ k,(v j - (e p j:ℝ))*M j k*(v k - (e p k:ℝ))):ℝ):ℂ):=e.summable_iff.2 (ofRealCLM.summable (cg hM v))
  have hsc:(((√s)⁻¹:ℝ):ℂ)*(((√T.det)⁻¹:ℝ):ℂ)=(((√S.det)⁻¹:ℝ):ℂ):=by
   rw[hdet,fQ hs.le,mul_inv,ofReal_mul]
  rw[tsum_congr hih,tsum_mul_left,← mul_assoc,hsc]
  exact congrArg _ ((hdg.tsum_prod' fun a=>hdg.prod_factor a).symm.trans
   (e.tsum_eq fun m=>((rexp (-π*∑ j,∑ k,(v j - (m j:ℝ))*M j k*(v k - (m k:ℝ))):ℝ):ℂ)))
lemma b9 {g:ℕ} (S:Matrix (Fin g) (Fin g) ℝ)
 (hS:ai S) :
 let B:=ab S
 0<S.det ∧
 (∀ z:Fin g→ℂ,de B (-z)=de B z) ∧
 (∀ (z:Fin g→ℂ) (m:Fin g→ℤ),de B (fun j=>z j+(m j:ℂ))=de B z) ∧
 (∀ (z:Fin g→ℂ) (m:Fin g→ℤ),de B (fun j=>z j+∑ k:Fin g,B j k*(m k:ℂ)) =d4 (-I*(π:ℂ) *((∑ j:Fin g,∑ k:Fin g,(m j:ℂ)*B j k*(m k:ℂ)) +2*∑ j:Fin g,(m j:ℂ)*z j))*de B z) ∧
 (∀ v:Fin g→ℝ,de B (dg v) =(((√S.det)⁻¹:ℝ):ℂ) *∑' m:Fin g→ℤ,((gE (-π*∑ j:Fin g,∑ k:Fin g,(v j - (m j:ℝ))*S⁻¹ j k*(v k - (m k:ℝ))):ℝ):ℂ)) ∧
 (∀ v:Fin g→ℝ,0<(de B (dg v)).re∧(de B (dg v)).im=0 ∧de B (dg v)≠0) ∧
 (∀ (v:Fin g→ℝ) (k:Fin g),(df B (dg v) k).im=0 ∧df B (dg (-v)) k = -df B (dg v) k ∧(∀ m:Fin g→ℤ,df B (dg (fun j=>v j+(m j:ℝ))) k =df B (dg v) k) ∧((∀ j:Fin g,∃ n:ℤ,2*v j=(n:ℝ)) →
  df B (dg v) k=0)):=by
 intro B
 have hdet:=(ce hS).2
 have hp:=cB g S hS
 have hrp:∀ v:Fin g→ℝ,0<(de B (dg v)).re ∧(de B (dg v)).im=0∧de B (dg v)≠0:=fun v=>by
  have hpos:0<(√S.det)⁻¹*∑' m:Fin g→ℤ,rexp (-π*∑ j,∑ k,(v j - (m j:ℝ))*S⁻¹ j k*(v k - (m k:ℝ))):=mul_pos (inv_pos.2 (Real.sqrt_pos.2 hdet))
   ((cg (c7 hS) v).tsum_pos (fun _=>eB _) 0
    (iv _))
  have he:de B (dg v)=_:=(hp v).trans (by rw[← ofReal_tsum,← ofReal_mul])
  rw[he,ofReal_re,ofReal_im];exact⟨hpos,rfl,ofReal_ne_zero.2 hpos.ne'⟩
 refine⟨hdet,bY B,aO B,a5 hS.1,hp,hrp,fun v k => ?_⟩
 have ho:df B (dg (-v)) k = -df B (dg v) k:=by
  simpa[show dg (-v) = -dg v from funext fun _=>by simp[dg]] using
   ba B (dg v) k
 have hpr:∀ m:Fin g→ℤ,df B (dg fun j=>v j+(m j:ℝ)) k=df B (dg v) k :=fun m=>by
  simpa[show (dg fun j=>v j+(m j:ℝ))=fun j=>dg v j+(m j:ℂ) from
   funext fun _=>by simp[dg]] using bb B (dg v) m k
 refine⟨?_,ho,hpr,fun hh => ?_⟩
 · let tm:(Fin g→ℤ)→ℂ:=fun n=>2*(π:ℂ)*I*(n k:ℂ)*ak B (dg v) n
   have hdi:(∑' n,tm n).im=0:=Complex.conj_eq_iff_im.1 (by
    rw[Complex.conj_tsum,show (fun n=>starRingEnd ℂ (tm n))=fun n=>tm (-n) from
     funext fun n=>by
      simp only[tm,ak,B,ab,dY,dg,Pi.neg_apply,iF,map_mul,conj_ofNat,conj_ofReal,conj_I,map_intCast,← gI,map_add,map_sum,mul_neg,neg_mul,neg_neg,fu];ring]
    exact(Equiv.neg _).tsum_eq tm)
   dsimp only[df];rw[(aA hS (dg v) k).deriv]
   change ((∑' n,tm n)/de B (dg v)).im=0
   rw[show de B (dg v)=((de B (dg v)).re:ℂ) from
    en rfl (hrp v).2.1,div_ofReal_im,hdi,zero_div]
 · choose m hm using hh
   have h2:df B (dg (-v)) k=df B (dg v) k:=by
    simpa[show (fun j=>dg (-v) j+(m j:ℂ))=dg v from funext fun j=>by
     simp only[dg,Pi.neg_apply];exact_mod_cast (by linarith [hm j] : -v j+(m j:ℝ)=v j)]
     using (bb B (dg (-v)) m k).symm
   exact(mul_eq_zero.1 (show (2:ℂ)*df B (dg v) k=0 by
    rw[ho] at h2;linear_combination -h2)).resolve_left two_ne_zero
end Stage1
section Stage2
open Complex Real Filter Topology MeasureTheory
lemma bG {u:ℝ} (h:dX u≠0) :
 ContinuousAt dJ u:=(Real.hasDerivAt_tan h).continuousAt
def O {g:ℕ} (x:Fin (2*g)→ℝ) (s:Fin (2*g+1)):ℝ :=if h : s.1 < 2*g then x ⟨s.1,h⟩ else 0
lemma an {g:ℕ} (x:Fin (2*g)→ℝ) {s:Fin (2*g+1)}
 (hs:s.1<2*g):O x s=x ⟨s.1,hs⟩:=dif_pos hs
lemma az {g:ℕ} (x:Fin (2*g)→ℝ) :
 O x (eA (2*g))=0:=dif_neg (Nat.lt_irrefl _)
lemma ax {g:ℕ} {x:Fin (2*g)→ℝ}
 (hx:ad x):StrictMono (O x):=by
 intro a b hab
 by_cases hb : b.1 < 2*g
 · have ha:a.1<2*g:=Nat.lt_trans hab hb
   simp only[O,ha,hb,↓reduceDIte]
   exact hx.1 hab
 · have ha:a.1<2*g:=iY hab (Nat.lt_succ_iff.1 b.2)
   simp only[O,ha,hb,↓reduceDIte]
   exact hx.2 ⟨a.1,ha⟩
def ae {g:ℕ} (m:Fin g):Fin (2*g):=⟨2*m.1,dC m.2 ek⟩
def aa {g:ℕ} (m:Fin g):Fin (2*g):=⟨2*m.1+1,iY (eV (2*m.1+1))
 (Nat.mul_le_mul_left 2 (eO m.2))⟩
lemma cW {g:ℕ} (x:Fin (2*g)→ℝ) (m:Fin g) (φ:ℝ) :
 dd x m φ =(x (ae m)+x (aa m))/2 +(x (aa m) - x (ae m))/2*dX φ:=rfl
lemma bh {g:ℕ} {x:Fin (2*g)→ℝ}
 (hx:ad x) (m:Fin g) (φ:ℝ) :
 dd x m φ∈d3 (x (ae m)) (x (aa m)):=by
 have hlt:x (ae m)<x (aa m):=
  hx.1 (show 2*m.1 < 2*m.1+1 by omega)
 have hc:=fD φ
 rw[cW]
 exact⟨by nlinarith [hc.1],by nlinarith [hc.2]⟩
lemma aH {g:ℕ} {x:Fin (2*g)→ℝ}
 (hx:ad x) (m:Fin g) :
 Continuous (dh x m)∧∀ φ:ℝ,0<dh x m φ:=by
 have jq:Continuous (dd x m):=by
  unfold dd;fun_prop
 have kj:Continuous (dh x m):=by
  unfold dh
  refine Continuous.sqrt (Continuous.mul jq.abs
   (continuous_finsetProd dO fun k _ => ?_))
  by_cases hk : k.1=2*m.1∨k.1=2*m.1+1
  · simp only[hk,↓reduceIte];exact continuous_const
  · simp only[hk,↓reduceIte];exact(jq.sub continuous_const).abs
 refine⟨kj,fun φ => ?_⟩
 unfold dh
 refine Real.sqrt_pos.2 ?_
 have hmem:=bh hx m φ
 have kG:dd x m φ<0:=lt_of_le_of_lt hmem.2 (hx.2 (aa m))
 refine mul_pos (abs_pos.2 kG.ne) (ee fun k _ => ?_)
 by_cases hk : k.1=2*m.1∨k.1=2*m.1+1
 · simp[hk]
 · simp only[hk,↓reduceIte,abs_pos]
   rcases lt_or_gt_of_ne (fun h=>hk (Or.inl h)) with hlt | hgt
   · have hxk:x k<x (ae m):=hx.1 hlt
     linarith [hmem.1]
   · have hgt2:2*m.1+1<k.1:=by omega
     have hxk:x (aa m)<x k:=hx.1 hgt2
     linarith [hmem.2]
lemma ck {g:ℕ} {x:Fin (2*g)→ℝ}
 (hx:ad x) (r:Fin g) :
 Continuous (ds x r)∧∀ φ:ℝ,0<ds x r φ:=by
 have jq:Continuous (dr x r):=by
  unfold dr;fun_prop
 have kj:Continuous (ds x r):=by
  unfold ds
  refine Continuous.sqrt
   (Continuous.mul ?_ (continuous_finsetProd dO fun k _ => ?_))
  · by_cases hr : r.1+1 < g
    · simp only[hr,↓reduceIte];exact jq.abs
    · simp only[hr,↓reduceIte];exact continuous_const
  · by_cases hk : k.1=2*r.1+1∨(r.1+1 < g∧k.1=2*(r.1+1))
    · simp only[hk,↓reduceIte];exact continuous_const
    · simp only[hk,↓reduceIte];exact(jq.sub continuous_const).abs
 refine⟨kj,fun φ => ?_⟩
 unfold ds
 refine Real.sqrt_pos.2 ?_
 let a:=x (aa r)
 let b:ℝ :=if h : r.1+1 < g then
  x ⟨2*(r.1+1),dC h ek⟩ else 0
 have hab:a < b:=by
  by_cases hr : r.1+1 < g
  · simp only[a,b,hr,↓reduceDIte]
    exact hx.1 (show 2*r.1+1 < 2*(r.1+1) by omega)
  · simp only[a,b,hr,↓reduceDIte];exact hx.2 (aa r)
 have hmem:dr x r φ∈d3 a b:=by
  have hc:=fD φ
  have hgp:dr x r φ=(a+b)/2+(b - a)/2*dX φ:=rfl
  rw[hgp];exact⟨by nlinarith [hc.1],by nlinarith [hc.2]⟩
 refine mul_pos ?_ (ee fun k _ => ?_)
 · by_cases hr : r.1+1 < g
   · simp only[hr,↓reduceIte,abs_pos]
     have hbneg:b<0:=by simp only[b,hr,↓reduceDIte];exact hx.2 _
     linarith [hmem.2]
   · simp[hr]
 · by_cases hk : k.1=2*r.1+1∨(r.1+1 < g∧k.1=2*(r.1+1))
   · simp[hk]
   · simp only[hk,↓reduceIte,abs_pos]
     rcases lt_or_gt_of_ne (fun h=>hk (Or.inl h)) with hlt | hgt
     · have hxk:x k < a:=hx.1 hlt
       linarith [hmem.1]
     · have hr:r.1+1 < g:=by omega
       have hgt2:2*(r.1+1)<k.1:=by
        have hne2:k.1≠2*(r.1+1):=fun h=>hk (Or.inr ⟨hr,h⟩)
        omega
       have hxk:b<x k:=by simp only[b,hr,↓reduceDIte];exact hx.1 hgt2
       linarith [hmem.2]
lemma bD {g:ℕ} {x:Fin (2*g)→ℝ}
 (hx:ad x) (m:Fin g) {f:ℝ→ℝ} (hf:Continuous f)
 (hint:(∫ φ in (0:ℝ)..Real.pi,f (dd x m φ)/dh x m φ)=0) :
 ∃ ξ∈d3 (x (ae m)) (x (aa m)),f ξ=0:=by
 obtain⟨hwc,hwp⟩:=aH hx m
 have hcp:Continuous (dd x m):=by unfold dd;fun_prop
 have hci:Continuous (fun φ=>f (dd x m φ)/dh x m φ):=(hf.comp hcp).div hwc fun φ=>(hwp φ).ne'
 by_contra hno
 have hnz:∀ φ:ℝ,f (dd x m φ)≠0 :=fun φ h=>hno ⟨dd x m φ,bh hx m φ,h⟩
 rcases lt_or_gt_of_ne (hnz 0) with hneg | hpos
 · have hall:∀ φ∈d3 (0:ℝ) π,f (dd x m φ)<0:=by
    intro φ hφ
    by_contra hge
    have hgt:0<f (dd x m φ):=lt_of_le_of_ne (not_lt.1 hge) (hnz φ).symm
    obtain⟨ψ,_,hψ⟩:=intermediate_value_Icc hφ.1 (hf.comp hcp).continuousOn
     ⟨hneg.le,hgt.le⟩
    exact hnz ψ hψ
   have jF :
    0<∫ φ in (0:ℝ)..Real.pi,-(f (dd x m φ)/dh x m φ):=
    eL ec hci.neg.continuousOn
     (fun φ hφ=>neg_nonneg.2 (div_nonpos_of_nonpos_of_nonneg
      (hall φ ⟨hφ.1.le,hφ.2⟩).le (hwp φ).le))
     ⟨0,⟨le_rfl,Real.pi_pos.le⟩,neg_pos.2 (div_neg_of_neg_of_pos (hall 0 ⟨le_rfl,Real.pi_pos.le⟩) (hwp 0))⟩
   rw[eM,hint,neg_zero] at jF
   exact lt_irrefl 0 jF
 · have hall:∀ φ∈d3 (0:ℝ) π,0<f (dd x m φ):=by
    intro φ hφ
    by_contra hle
    have hlt:f (dd x m φ)<0:=lt_of_le_of_ne (not_lt.1 hle) (hnz φ)
    obtain⟨ψ,_,hψ⟩:=intermediate_value_Icc' hφ.1 (hf.comp hcp).continuousOn
     ⟨hlt.le,hpos.le⟩
    exact hnz ψ hψ
   have jK:0<∫ φ in (0:ℝ)..Real.pi,f (dd x m φ)/dh x m φ :=eL ec hci.continuousOn
    (fun φ hφ=>div_nonneg (hall φ ⟨hφ.1.le,hφ.2⟩).le (hwp φ).le)
    ⟨0,⟨le_rfl,Real.pi_pos.le⟩,div_pos (hall 0 ⟨le_rfl,Real.pi_pos.le⟩) (hwp 0)⟩
   rw[hint] at jK
   exact lt_irrefl 0 jK
lemma bA {g:ℕ} {x:Fin (2*g)→ℝ}
 (hx:ad x):IsUnit (dj x):=by
 rw[eJ,isUnit_iff_ne_zero]
 intro hdet
 obtain⟨v,hv_ne,hmv⟩:=Matrix.exists_mulVec_eq_zero_iff.2 hdet
 obtain⟨k0,hk0⟩:=Function.ne_iff.1 hv_ne
 let P:Polynomial ℝ:=∑ k:Fin g,gh (v k)*gO^k.1
 have hP_eval:∀ z:ℝ,P.eval z=∑ k:Fin g,v k*z^k.1:=by
  intro z;simp[P,gR]
 have hP_ne:P≠0:=by
  intro h0
  have hc:P.coeff k0.1=v k0:=by
   simp only[P,ft,fP,fO,mul_ite,mul_one,mul_zero,← gH,g9,dx,↓reduceIte]
  rw[h0,jj] at hc
  exact hk0 hc.symm
 have hP_deg:P.natDegree < g:=by
  have hgpos:0 < g:=Nat.lt_of_le_of_lt (gF _) k0.2
  by_contra hge
  have hle:g≤P.natDegree:=not_lt.1 hge
  have hc0:P.coeff P.natDegree=0:=by
   simp only[P,ft,fP,fO,mul_ite,mul_one,mul_zero]
   exact e0 fun k _=>if_neg fun(hk:P.natDegree=k.1)=>not_lt.2 hle (hk ▸ k.2)
  exact Polynomial.leadingCoeff_ne_zero.2 hP_ne hc0
 have kc:∀ j:Fin g,∃ ξ∈d3 (x (ae j)) (x (aa j)),P.eval ξ=0:=by
  intro j
  refine bD hx j P.continuous ?_
  have hj:=congrFun hmv j
  simp only[eS,dotProduct,dj,dY,Pi.zero_apply] at hj
  have hpull:(∑ k:Fin g,((-1:ℝ)^(g - j.1+1)*2 *∫ φ in (0:ℝ)..Real.pi,dd x j φ^k.1/dh x j φ)*v k) =(-1:ℝ)^(g - j.1+1)*2 *∫ φ in (0:ℝ)..Real.pi,P.eval (dd x j φ)/dh x j φ:=by
   have hwc:=aH hx j
   have hcp:Continuous (dd x j):=by unfold dd;fun_prop
   have jZ:∀ k∈(dO:Finset (Fin g)),IntervalIntegrable
    (fun φ=>v k*dd x j φ^k.1/dh x j φ) volume 0 π :=
    fun k _=>((continuous_const.mul (hcp.pow k.1)).div hwc.1
     fun φ=>(hwc.2 φ).ne').intervalIntegrable 0 π
   simp_rw [hP_eval,fF]
   rw[e8 jZ,dP]
   refine dE rfl fun k _ => ?_
   simp_rw [mul_div_assoc,dB]
   ring
  rw[hpull] at hj
  have hfac:(-1:ℝ)^(g - j.1+1)*2≠0 :=mul_ne_zero (pow_ne_zero _ (by norm_num)) two_ne_zero
  exact(mul_eq_zero.1 hj).resolve_left hfac
 let ξ:Fin g→ℝ:=fun j=>Classical.choose (kc j)
 have hξ:∀ j:Fin g,ξ j∈d3 (x (ae j)) (x (aa j))∧P.eval (ξ j)=0 :=fun j=>Classical.choose_spec (kc j)
 have hξ_mono:StrictMono ξ:=by
  intro j₁ j2 hj
  have h12:x (aa j₁)<x (ae j2):=
   hx.1 (show 2*j₁.1+1 < 2*j2.1 by omega)
  linarith [(hξ j₁).1.2,(hξ j2).1.1]
 have hsub:Finset.univ.image ξ⊆P.roots.toFinset:=by
  intro r hr
  obtain⟨j,_,rfl⟩:=Finset.mem_image.1 hr
  rw[Multiset.mem_toFinset,h5 hP_ne]
  exact(hξ j).2
 have hcard1:(Finset.univ.image ξ).card=g:=by
  rw[gD _ hξ_mono.injective,fV]
 have hcard2:P.roots.toFinset.card≤P.natDegree :=le_trans (Multiset.toFinset_card_le _) (g6 P)
 exact Nat.not_le_of_lt hP_deg (hcard1 ▸ le_trans (iJ hsub) hcard2)
lemma bs {g:ℕ} {x:Fin (2*g)→ℝ}
 (hx:ad x) (i j:Fin g) :
 (-1:ℝ)^(g - j.1+1)*2 *(∫ φ in (0:ℝ)..Real.pi,dk x i (dd x j φ)/dh x j φ) =
  if j=i then 1 else 0:=by
 have hu:=(eJ _).1 (bA hx)
 have hji:=congrFun (congrFun (go (dj x) hu) j) i
 simp only[hO,hK,dj,dY] at hji
 rw[← hji]
 have hwc:=aH hx j
 have hcp:Continuous (dd x j):=by unfold dd;fun_prop
 have jZ:∀ k∈(dO:Finset (Fin g)),IntervalIntegrable
  (fun φ=>(dj x)⁻¹ k i*dd x j φ^k.1/dh x j φ)
  volume 0 π :=
  fun k _=>((continuous_const.mul (hcp.pow k.1)).div hwc.1
   fun φ=>(hwc.2 φ).ne').intervalIntegrable 0 π
 simp_rw [dk,fF]
 rw[e8 jZ,dP]
 refine dE rfl fun k _ => ?_
 have h1:(∫ φ in (0:ℝ)..Real.pi,(dj x)⁻¹ k i*dd x j φ^k.1/dh x j φ) =(dj x)⁻¹ k i *∫ φ in (0:ℝ)..Real.pi,dd x j φ^k.1/dh x j φ:=by
  simp_rw [mul_div_assoc];exact dB _ _
 rw[h1];simp only[dj];ring
lemma bd {g:ℕ} {x:Fin (2*g)→ℝ}
 (hx:ad x) (i:Fin g) :
 (∀ r:ℝ,0≤r→0<dk x i r) ∧
 (∀ z∈d3 (x (ae i)) (x (aa i)),
  0<(-1:ℝ)^(g - i.1+1)*dk x i z):=by
 let Q:Polynomial ℝ :=∑ k:Fin g,gh ((dj x)⁻¹ k i)*gO^k.1
 have jz:∀ z:ℝ,Q.eval z=dk x i z:=by
  intro z;simp[Q,dk,gR]
 have hQ_ii:=bs hx i i
 rw[if_pos rfl] at hQ_ii
 have hQ_ne:Q≠0:=by
  intro h0
  have hze:∀ z,dk x i z=0:=fun z=>by
   rw[← jz,h0,Polynomial.eval_zero]
  simp[hze] at hQ_ii
 have hQ_deg:Q.natDegree≤g - 1:=by
  exact Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun N hN=>by
   simp only[Q,ft,fP,fO,mul_ite,mul_one,mul_zero]
   exact e0 fun k _=>if_neg (by have := k.2;omega)
 let S:Finset (Fin g):=Finset.univ.erase i
 have kc:∀ j:Fin g,j≠i →∃ ξ∈d3 (x (ae j)) (x (aa j)),Q.eval ξ=0:=by
  intro j hji
  refine bD hx j Q.continuous ?_
  have h:=bs hx i j
  rw[if_neg hji] at h
  simp_rw [jz]
  have hfac:(-1:ℝ)^(g - j.1+1)*2≠0 :=mul_ne_zero (pow_ne_zero _ (by norm_num)) two_ne_zero
  exact(mul_eq_zero.1 h).resolve_left hfac
 let ξ : Fin g→ℝ:=fun j=>if h : j≠i then Classical.choose (kc j h) else 0
 have hξ:∀ j∈S,ξ j∈d3 (x (ae j)) (x (aa j))∧Q.eval (ξ j)=0:=by
  intro j hj
  have hji:j≠i:=(Finset.mem_erase.1 hj).1
  have hxe:ξ j=Classical.choose (kc j hji):=dif_pos hji
  rw[hxe];exact Classical.choose_spec (kc j hji)
 have hξ_inj:Set.InjOn ξ (S:Set (Fin g)):=by
  intro j₁ hj₁ j2 hj2 heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have :x (aa j₁)<x (ae j2):=
     hx.1 (show 2*j₁.1+1 < 2*j2.1 by omega)
    linarith [(hξ j₁ hj₁).1.2,(hξ j2 hj2).1.1]
  · have :x (aa j2)<x (ae j₁):=
     hx.1 (show 2*j2.1+1 < 2*j₁.1 by omega)
    linarith [(hξ j2 hj2).1.2,(hξ j₁ hj₁).1.1]
 let F:Polynomial ℝ:=∏ j∈S,(gO - gh (ξ j))
 have hdvd:F ∣ Q:=by
  have jP:(∏ r∈S.image ξ,(gO - gh r)) ∣ Q :=Finset.prod_dvd_of_coprime
   (fun r1 _ r2 _ hne=>Polynomial.pairwise_coprime_X_sub_C (fun _ _ h=>h) hne)
   (fun r hr=>by
    obtain⟨j,hj,rfl⟩:=Finset.mem_image.1 hr
    exact Polynomial.dvd_iff_isRoot.2 (hξ j hj).2)
  rwa[Finset.prod_image hξ_inj] at jP
 obtain⟨R,hQR⟩:=hdvd
 have hR_ne:R≠0:=right_ne_zero_of_mul (hQR ▸ hQ_ne)
 have hF_ne:F≠0:=left_ne_zero_of_mul (hQR ▸ hQ_ne)
 have hF_deg:F.natDegree=g - 1:=by
  rw[Polynomial.natDegree_prod_of_monic _ _ fun j _=>Polynomial.monic_X_sub_C (ξ j)]
  simp only[iT,gK,smul_eq_mul,mul_one,S,Finset.card_erase_of_mem (dx i),fV]
 have hR_deg:R.natDegree=0:=by
  have hd:=i7 hF_ne hR_ne
  rw[← hQR,hF_deg] at hd;omega
 let c:ℝ:=R.coeff 0
 have hR_eq:R=gh c:=Polynomial.eq_C_of_natDegree_eq_zero hR_deg
 have hc_ne:c≠0:=fun hc0=>hR_ne (by rw[hR_eq,hc0,map_zero])
 have hval:∀ z:ℝ,dk x i z=c*∏ j∈S,(z - ξ j):=by
  intro z
  rw[← jz,hQR,hR_eq,mul_comm F,ig,gW]
  congr 1;simp[F,Polynomial.eval_prod]
 have jt:∀ z∈d3 (x (ae i)) (x (aa i)),0<(-1:ℝ)^(g - i.1+1)*∏ j∈S,(z - ξ j):=by
  intro z hz
  let Shi:Finset (Fin g):=S.filter fun j=>i<j
  let Slo:Finset (Fin g):=S.filter fun j=>¬i<j
  have j8:(∏ j∈S,(z - ξ j)) =(∏ j∈Shi,(z - ξ j))*(∏ j∈Slo,(z - ξ j)):=(Finset.prod_filter_mul_prod_filter_not S (fun j=>i<j) _).symm
  have hlo_pos:0<∏ j∈Slo,(z - ξ j):=by
   refine ee fun j hj => ?_
   have hjS:=(Finset.mem_filter.1 hj).1
   have hjlt:j < i:=lt_of_le_of_ne (not_lt.1 (Finset.mem_filter.1 hj).2)
    (Finset.mem_erase.1 hjS).1
   have :x (aa j)<x (ae i):=
    hx.1 (show 2*j.1+1 < 2*i.1 by omega)
   linarith [(hξ j hjS).1.2,hz.1]
  have hhi_pos:0<(-1:ℝ)^Shi.card*∏ j∈Shi,(z - ξ j):=by
   have heq:(-1:ℝ)^Shi.card*∏ j∈Shi,(z - ξ j)=∏ j∈Shi,(ξ j - z):=by
    have h1:(∏ j∈Shi,((-1:ℝ)*(z - ξ j))) =(-1:ℝ)^Shi.card*∏ j∈Shi,(z - ξ j):=by
     rw[eN,fj]
    rw[← h1]
    exact d8 rfl fun j _=>by ring
   rw[heq]
   refine ee fun j hj => ?_
   have hjS:=(Finset.mem_filter.1 hj).1
   have hjgt:i < j:=(Finset.mem_filter.1 hj).2
   have :x (aa i)<x (ae j):=
    hx.1 (show 2*i.1+1 < 2*j.1 by omega)
   linarith [(hξ j hjS).1.1,hz.2]
  have j6:Shi.card=g - 1 - i.1:=by
   have hShi:Shi=it i:=by
    ext j
    simp only[Shi,S,fk,hV,dx,and_true,g2]
    exact⟨fun h=>h.2,fun h=>⟨h.ne',h⟩⟩
   rw[hShi,hB]
  have hpow_eq:(-1:ℝ)^(g - i.1+1)=(-1:ℝ)^Shi.card:=by
   rw[j6]
   have h2:g - i.1+1=(g - 1 - i.1)+2:=by have := i.2;omega
   rw[h2,pow_add];norm_num
  rw[hpow_eq,j8,← mul_assoc]
  exact mul_pos hhi_pos hlo_pos
 have hc_pos:0 < c:=by
  by_contra hle
  have hc_neg:c<0:=lt_of_le_of_ne (not_lt.1 hle) hc_ne
  obtain⟨_,hwp⟩:=aH hx i
  have j5:∀ φ:ℝ,(-1:ℝ)^(g - i.1+1) *(dk x i (dd x i φ)/dh x i φ)<0:=by
   intro φ
   rw[hval,mul_div_assoc,← mul_assoc,mul_comm ((-1:ℝ)^_) c,mul_assoc,← mul_div_assoc]
   exact mul_neg_of_neg_of_pos hc_neg
    (div_pos (jt _ (bh hx i φ)) (hwp φ))
  have hint_le:(∫ φ in (0:ℝ)..Real.pi,(-1:ℝ)^(g - i.1+1) *(dk x i (dd x i φ)/dh x i φ))≤0:=by
   rw[← neg_nonneg,← eM]
   exact fZ Real.pi_pos.le
    fun φ _=>neg_nonneg.2 (j5 φ).le
  have hcm:(∫ φ in (0:ℝ)..Real.pi,(-1:ℝ)^(g - i.1+1)*(dk x i (dd x i φ)/dh x i φ)) =(-1:ℝ)^(g - i.1+1) *∫ φ in (0:ℝ)..Real.pi,dk x i (dd x i φ)/dh x i φ :=dB _ _
  rw[hcm] at hint_le
  linarith [hQ_ii]
 refine⟨fun r hr => ?_,fun z hz => ?_⟩
 · rw[hval]
   refine mul_pos hc_pos (ee fun j hj => ?_)
   have hneg:ξ j<0:=lt_of_le_of_lt (hξ j hj).1.2 (hx.2 (aa j))
   linarith
 · rw[hval,← mul_assoc,mul_comm ((-1:ℝ)^_) c,mul_assoc]
   exact mul_pos hc_pos (jt z hz)
noncomputable def am {g:ℕ} (x:Fin (2*g)→ℝ) (i:Fin g) (z:ℂ):ℂ :=∑ k:Fin g,((dj x)⁻¹ k i:ℂ)*z^k.1
lemma aW {g:ℕ} (x:Fin (2*g)→ℝ) (i:Fin g) (r:ℝ) :
 am x i (r:ℂ)=(dk x i r:ℂ):=by
 simp[am,dk]
lemma ap {g:ℕ} (x:Fin (2*g)→ℝ) (i:Fin g)
 (z:ℂ):DifferentiableAt ℂ (am x i) z:=by
 unfold am
 exact DifferentiableAt.fun_sum fun k _=>(differentiableAt_id.pow k.1).const_mul _
noncomputable def aP (a:ℝ) (z:ℂ):ℂ :=d4 ((1/2:ℂ)*ed (z - (a:ℂ)))
noncomputable def aQ {g:ℕ} (x:Fin (2*g)→ℝ) (z:ℂ):ℂ :=∏ s:Fin (2*g+1),aP (O x s) z
lemma al {z:ℂ} (hz:0<z.im) (a:ℝ) :
 z - (a:ℂ)∈gr :=
 Complex.mem_slitPlane_iff.2 (Or.inr (by simp[hz.ne']))
lemma cy (a:ℝ) (z:ℂ):aP a z≠0 :=eU _
lemma aF {g:ℕ} (x:Fin (2*g)→ℝ) (z:ℂ):aQ x z≠0 :=Finset.prod_ne_zero_iff.2 fun _ _=>cy _ _
lemma cu {a:ℝ} {z:ℂ} (hz:z≠(a:ℂ)) :
 (aP a z)^2=z - (a:ℂ):=by
 unfold aP
 rw[← fr]
 have hex:((2:ℕ):ℂ)*((1/2:ℂ)*ed (z - (a:ℂ))) =ed (z - (a:ℂ)):=by ring
 rw[hex]
 exact gb (sub_ne_zero.2 hz)
lemma dc {g:ℕ} (x:Fin (2*g)→ℝ) {z:ℂ}
 (hz:∀ s:Fin (2*g+1),z≠(O x s:ℂ)) :
 (aQ x z)^2=z*∏ k:Fin (2*g),(z - (x k:ℂ)):=by
 unfold aQ
 rw[← il]
 have h1:(∏ s:Fin (2*g+1),aP (O x s) z^2) =∏ s:Fin (2*g+1),(z - (O x s:ℂ)):=d8 rfl fun s _=>cu (hz s)
 have hlast:O x (eA (2*g))=0:=az x
 rw[h1,eT,hlast,fq,sub_zero,mul_comm]
 congr 1
 exact d8 rfl fun k _=>by
  simp only[O,gP,k.2,↓reduceDIte]
lemma b7 {a:ℝ} {z:ℂ} (hz:z≠(a:ℂ)) :
 ‖aP a z‖=√‖z - (a:ℂ)‖:=by
 have hne:z - (a:ℂ)≠0:=sub_ne_zero.2 hz
 unfold aP
 rw[i4]
 have hre:((1/2:ℂ)*ed (z - (a:ℂ))).re =(1/2:ℝ)*fz ‖z - (a:ℂ)‖:=by
  rw[show (1/2:ℂ)=((1/2:ℝ):ℂ) by norm_num,e6,dT,dM,zero_mul,sub_zero,iz]
 rw[hre,d9,fL (norm_pos_iff.2 hne),mul_comm]
lemma bo {a:ℝ} {z:ℂ}
 (hz:z - (a:ℂ)∈gr):DifferentiableAt ℂ (aP a) z:=by
 have hd:DifferentiableAt ℂ (fun w:ℂ=>w - (a:ℂ)) z :=differentiableAt_id.sub (differentiableAt_const (a:ℂ))
 have hcp:DifferentiableAt ℂ (fun w:ℂ=>(w - (a:ℂ))^(1/2:ℂ)) z :=hd.cpow_const hz
 have hne:∀ᶠ w:ℂ in 𝓝 z,w - (a:ℂ)≠0 :=(hd.continuousAt.eventually_ne (Complex.slitPlane_ne_zero hz))
 refine hcp.congr_of_eventuallyEq (hne.mono fun w hw => ?_)
 simp only[aP,je hw,mul_comm]
lemma ar {g:ℕ} (x:Fin (2*g)→ℝ) {z:ℂ}
 (hz:∀ s:Fin (2*g+1),z - (O x s:ℂ)∈gr) :
 DifferentiableAt ℂ (aQ x) z:=by
 exact DifferentiableAt.fun_finsetProd fun s _=>bo (hz s)
lemma bP (a r:ℝ) (hr:r≠a) :
 Tendsto (fun ε:ℝ=>aP a ((r:ℂ)+I*(ε:ℂ)))
  (𝓝[>] 0)
  (𝓝 ((if r < a then I else 1)*(√|r - a| : ℂ))):=by
 have hc_emb:Continuous (fun ε:ℝ=>(r:ℂ)+I*(ε:ℂ)):=by fun_prop
 rcases lt_or_gt_of_ne hr with hlt | hgt
 · rw[if_pos hlt]
   have hpos:0<a - r:=sub_pos.2 hlt
   have habs : |r - a| = a - r:=by rw[abs_of_neg (sub_neg.2 hlt),neg_sub]
   rw[habs]
   have kt:Tendsto (fun ε:ℝ=>‖((r:ℂ)+I*(ε:ℂ)) - (a:ℂ)‖)
    (𝓝[>] 0) (𝓝 (a - r)):=by
    have h1:Continuous (fun ε:ℝ=>‖((r:ℂ)+I*(ε:ℂ)) - (a:ℂ)‖):=(hc_emb.sub continuous_const).norm
    have h0:‖((r:ℂ)+I*((0:ℝ):ℂ)) - (a:ℂ)‖=a - r:=by
     rw[fq,mul_zero,add_zero,← Complex.ofReal_sub,dN,dF,habs]
    have ht:Tendsto _ (nhdsWithin (0:ℝ) (fc 0)) _ :=h1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rwa[h0] at ht
   have harg:Tendsto
    (fun ε:ℝ=>Complex.arg (((r:ℂ)+I*(ε:ℂ)) - (a:ℂ)))
    (𝓝[>] 0) (𝓝 π):=by
    have heq:∀ᶠ ε:ℝ in 𝓝[>] 0,Complex.arg (((r:ℂ)+I*(ε:ℂ)) - (a:ℂ)) =fS ((r - a)/‖((r:ℂ)+I*(ε:ℂ)) - (a:ℂ)‖):=by
     filter_upwards [self_mem_nhdsWithin] with ε (hε:0<ε)
     have him:0≤(((r:ℂ)+I*(ε:ℂ)) - (a:ℂ)).im:=by simpa using hε.le
     have hre:(((r:ℂ)+I*(ε:ℂ)) - (a:ℂ)).re=r - a:=by simp
     rw[Complex.arg_of_im_nonneg_of_ne_zero him,hre]
     intro hz
     have := congrArg eP hz;simp at this;linarith
    refine Tendsto.congr' (EventuallyEq.symm heq) ?_
    have hdiv:Tendsto
     (fun ε:ℝ=>(r - a)/‖((r:ℂ)+I*(ε:ℂ)) - (a:ℂ)‖)
     (𝓝[>] 0) (𝓝 (-1)):=by
     have h:=(tendsto_const_nhds (x:=r - a)).div kt hpos.ne'
     have hval:(r - a)/(a - r) = -1:=by field_simp [hpos.ne'];ring
     rwa[hval] at h
    have hca:ContinuousAt fS (-1):=Real.continuous_arccos.continuousAt
    have ht:=hca.tendsto.comp hdiv
    rwa[Real.arccos_neg_one] at ht
   have hlog:Tendsto
    (fun ε:ℝ=>ed (((r:ℂ)+I*(ε:ℂ)) - (a:ℂ)))
    (𝓝[>] 0)
    (𝓝 ((fz (a - r):ℂ)+(π:ℂ)*I)):=by
    have h1:Tendsto
     (fun ε:ℝ=>(fz ‖((r:ℂ)+I*(ε:ℂ)) - (a:ℂ)‖:ℂ))
     (𝓝[>] 0) (𝓝 (fz (a - r):ℂ)):=
     Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((ix hpos.ne').tendsto.comp kt)
    have h2:Tendsto
     (fun ε:ℝ =>(Complex.arg (((r:ℂ)+I*(ε:ℂ)) - (a:ℂ)):ℂ)*I)
     (𝓝[>] 0) (𝓝 ((π:ℂ)*I)):=
     (Complex.continuous_ofReal.continuousAt.tendsto.comp harg).mul tendsto_const_nhds
    refine(h1.add h2).congr fun ε => ?_
    rw[← iz,← f3,fg]
   have hexp:=Complex.continuous_exp.continuousAt.tendsto.comp
    (tendsto_const_nhds (x:=(1/2:ℂ)).mul hlog)
   have kC :
    d4 ((1/2:ℂ)*((fz (a - r):ℂ)+(π:ℂ)*I)) =
     I*(√(a - r):ℂ):=by
    rw[mul_add,ep]
    have he1 :
     d4 ((1/2:ℂ)*(fz (a - r):ℂ))=(√(a - r):ℂ):=by
     rw[show (1/2:ℂ)*(fz (a - r):ℂ) =
      (((1/2:ℝ)*fz (a - r):ℝ):ℂ) by push_cast;ring,
      ← iM,d9,fL hpos,mul_comm]
    have he2:d4 ((1/2:ℂ)*((π:ℂ)*I))=I:=by
     rw[show (1/2:ℂ)*((π:ℂ)*I) =
      ((π/2:ℝ):ℂ)*I by push_cast;ring,
      iU,← iN,← iK,
      Real.cos_pi_div_two,Real.sin_pi_div_two]
     simp
    rw[he1,he2,mul_comm]
   rwa[kC] at hexp
 · rw[if_neg (not_lt.2 hgt.le),one_mul]
   have hpos:0<r - a:=sub_pos.2 hgt
   have ku:(r:ℂ) - (a:ℂ)∈gr :=Complex.mem_slitPlane_iff.2 (Or.inl (by simpa using hpos))
   have hca :
    ContinuousAt (fun ε:ℝ=>aP a ((r:ℂ)+I*(ε:ℂ))) 0:=by
    refine ContinuousAt.comp (g:=aP a) ?_ hc_emb.continuousAt
    rw[fq,mul_zero,add_zero]
    exact(bo ku).continuousAt
   have h0 :
    aP a ((r:ℂ)+I*((0:ℝ):ℂ))=(√|r - a| : ℂ):=by
    rw[fq,mul_zero,add_zero,abs_of_pos hpos]
    unfold aP
    rw[← Complex.ofReal_sub,← Complex.ofReal_log hpos.le,
     show (1/2:ℂ)*(fz (r - a):ℂ) =
      (((1/2:ℝ)*fz (r - a):ℝ):ℂ) by push_cast;ring,
     ← iM,d9,fL hpos,mul_comm]
   simpa only[h0] using hca.tendsto.mono_left nhdsWithin_le_nhds
lemma be {g:ℕ} (x:Fin (2*g)→ℝ) (r:ℝ)
 (hr:∀ s:Fin (2*g+1),r≠O x s) :
 Tendsto (fun ε:ℝ=>aQ x ((r:ℂ)+I*(ε:ℂ)))
  (𝓝[>] 0)
  (𝓝 (I ^
   (Finset.univ.filter fun s:Fin (2*g+1)=>r<O x s).card *
   (√(∏ s:Fin (2*g+1),|r - O x s|):ℂ))):=by
 have hp:=tendsto_finsetProd (dO:Finset (Fin (2*g+1)))
  fun s _=>bP (O x s) r (hr s)
 have hval:(∏ s:Fin (2*g+1),(if r < O x s then I else (1 : ℂ)) *(√|r - O x s| : ℂ)) =I^(Finset.univ.filter fun s:Fin (2*g+1)=>r<O x s).card *(√(∏ s:Fin (2*g+1),|r - O x s|):ℂ):=by
  rw[eN]
  congr 1
  · rw[← Finset.prod_filter,fj]
  · rw[← f6]
    congr 1
    have hsq:∀ S:Finset (Fin (2*g+1)),(∏ s∈S,√|r - O x s|) =√(∏ s∈S,|r - O x s|):=fun S =>iI S (by simp) fun a T ha ih=>by
     rw[fU ha,fU ha,ih,fQ (abs_nonneg _)]
    exact hsq dO
 rwa[hval] at hp
lemma bq {g:ℕ} (x:Fin (2*g)→ℝ) {r ε:ℝ}
 (hr:∀ s:Fin (2*g+1),r≠O x s) :
 √(∏ s:Fin (2*g+1),|r - O x s|) ≤
  ‖aQ x ((r:ℂ)+I*(ε:ℂ))‖:=by
 have hne:∀ s:Fin (2*g+1),(r:ℂ)+I*(ε:ℂ)≠(O x s:ℂ):=fun s h =>hr s (by have := congrArg e3 h;simpa using this)
 have hps:∀ S:Finset (Fin (2*g+1)),√(∏ s∈S,|r - O x s|) ≤∏ s∈S,√‖((r:ℂ)+I*(ε:ℂ)) - (O x s:ℂ)‖ :=fun S=>iI S (by simp) fun a T ha ih=>by
  rw[fU ha,fU ha,fQ (abs_nonneg _)]
  refine mul_le_mul (d5 ?_) ih (es _) (es _)
  have hre:(((r:ℂ)+I*(ε:ℂ)) - (O x a:ℂ)).re =r - O x a:=by simp
  rw[← hre];exact ea _
 unfold aQ
 rw[norm_prod,show (∏ s:Fin (2*g+1),‖aP (O x s) ((r:ℂ)+I*(ε:ℂ))‖) =∏ s:Fin (2*g+1),√‖((r:ℂ)+I*(ε:ℂ)) - (O x s:ℂ)‖ from
  d8 rfl fun s _=>b7 (hne s)]
 exact hps dO
noncomputable def aw {g:ℕ} (x:Fin (2*g)→ℝ) (s:Fin (2*g))
 (φ:ℝ):ℝ :=
 let a:=O x s.castSucc
 let b:=O x s.succ
 (a+b)/2+(b - a)/2*dX φ
noncomputable def aI {g:ℕ} (x:Fin (2*g)→ℝ) (s:Fin (2*g))
 (φ:ℝ):ℝ :=
 let r:=aw x s φ
 √(∏ t:Fin (2*g+1),if t=s.castSucc∨t=s.succ then 1 else |r - O x t|)
lemma cN {g:ℕ} {x:Fin (2*g)→ℝ}
 (hx:ad x) (s:Fin (2*g)) :
 Continuous (aI x s)∧∀ φ:ℝ,0<aI x s φ:=by
 have hbm:=ax hx
 have hcp:Continuous (aw x s):=by unfold aw;fun_prop
 have hc:Continuous (aI x s):=by
  unfold aI
  refine Continuous.sqrt (continuous_finsetProd dO fun t _ => ?_)
  by_cases ht : t=s.castSucc∨t=s.succ
  · simp only[ht,↓reduceIte];exact continuous_const
  · simp only[ht,↓reduceIte];exact(hcp.sub continuous_const).abs
 refine⟨hc,fun φ => ?_⟩
 unfold aI
 refine Real.sqrt_pos.2 (ee fun t _ => ?_)
 by_cases ht : t=s.castSucc∨t=s.succ
 · simp[ht]
 · simp only[ht,↓reduceIte,abs_pos]
   have hab:O x s.castSucc<O x s.succ:=hbm (eQ)
   have hcos:=fD φ
   have hmem:aw x s φ∈d3 (O x s.castSucc) (O x s.succ):=by
    unfold aw;exact⟨by nlinarith [hcos.1],by nlinarith [hcos.2]⟩
   rcases lt_or_gt_of_ne (fun h=>ht (Or.inl h)) with hlt | hgt
   · linarith [hbm hlt,hmem.1]
   · have hgt2:s.succ < t :=lt_of_le_of_ne (eO hgt) (fun h=>ht (Or.inr h.symm))
     linarith [hbm hgt2,hmem.2]
lemma cl (a b:ℝ) :
 IsCompact {z:ℂ | z.re∈d3 a b∧z.im∈d3 (0:ℝ) 1}:=by
 refine ip
  ((isClosed_Icc.preimage ic).inter
   (isClosed_Icc.preimage eW)) ?_
 rw[iq 0]
 refine⟨|a| + |b| + 2,fun z hz => ?_⟩
 rw[ii,dist_zero_right]
 have hre : |z.re| ≤ |a| + |b| := by
  rcases abs_cases z.re with ⟨_,_⟩ | ⟨_,_⟩ <;>
   linarith [hz.1.1,hz.1.2,le_abs_self a,neg_le_abs a,le_abs_self b,neg_le_abs b]
 have him : |z.im| ≤ 1:=abs_le.2 ⟨by linarith [hz.2.1],hz.2.2⟩
 linarith [Complex.norm_le_abs_re_add_abs_im z]
lemma a7 {F:ℂ→ℂ} (hFc:ContinuousOn F {z:ℂ | 0≤z.im})
 (r:ℝ) :
 Tendsto (fun ε:ℝ=>F ((r:ℂ)+I*(ε:ℂ)))
  (𝓝[>] 0) (𝓝 (F (r:ℂ))):=by
 have hemb:Continuous (fun ε:ℝ=>(r:ℂ)+I*(ε:ℂ)):=by fun_prop
 have ht0:Tendsto (fun ε:ℝ=>(r:ℂ)+I*(ε:ℂ))
  (𝓝[>] 0) (nhdsWithin (r:ℂ) {z:ℂ | 0≤z.im}):=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
   (by
    have ht:Tendsto (fun ε:ℝ=>(r:ℂ)+I*(ε:ℂ))
     (𝓝[>] 0) (𝓝 ((r:ℂ)+I*((0:ℝ):ℂ))):=
     hemb.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa using ht)
   (Filter.Eventually.mono self_mem_nhdsWithin fun ε (hε:0<ε)=>by simp[hε.le])
 exact(hFc (r:ℂ) (by simp)).tendsto.comp ht0
lemma bx (k:ℕ) :
 (I^(2*k))⁻¹=(((-1:ℝ)^k:ℝ):ℂ):=by
 have hi:((-1:ℂ)^k)⁻¹=(-1:ℂ)^k:=inv_eq_of_mul_eq_one_right
  (by rw[← pow_add];exact Even.neg_one_pow ⟨k,rfl⟩)
 rw[pow_mul,gX,hi];push_cast;rfl
lemma bu (k:ℕ) :
 (I^(2*k+1))⁻¹ = -I*(((-1:ℝ)^k:ℝ):ℂ):=by
 rw[pow_add,pow_one,mul_inv,bx k,Complex.inv_I];ring
lemma a0 (k:ℕ) (r:ℝ) :
 (-I*(((-1:ℝ)^k:ℝ):ℂ)*(r:ℂ)).re=0:=by
 rw[mul_assoc,← d2,neg_mul,jg,Complex.I_mul_re,dM];ring
lemma co (k:ℕ) (r:ℝ) :
 (-I*(((-1:ℝ)^k:ℝ):ℂ)*(r:ℂ)).im = -((-1:ℝ)^k*r):=by
 rw[mul_assoc,← d2,neg_mul,Complex.neg_im,Complex.I_mul_im,dT]
lemma bN {a b:ℝ} {f f':ℝ→ℝ} {G:ℝ→ℂ}
 (hder:∀ t∈eE a b,HasDerivAt f (f' t) t)
 (hf':ContinuousOn f' (eE a b)) (hG:Continuous G) :
 (∫ t in a..b,f' t • G (f t))=∫ r in f a..f b,G r:=by
 let H:ℝ→ℂ:=fun r=>∫ s in (0:ℝ)..r,G s
 have hHd:∀ r:ℝ,HasDerivAt H (G r) r:=fun r =>fE (hG.intervalIntegrable _ _)
  (hG.stronglyMeasurableAtFilter volume (𝓝 r)) hG.continuousAt
 have hcomp:∀ t∈eE a b,HasDerivAt (fun t=>H (f t)) (f' t • G (f t)) t :=fun t ht=>(hHd (f t)).scomp t (hder t ht)
 have hfc:ContinuousOn f (eE a b):=fun t ht=>(hder t ht).continuousAt.continuousWithinAt
 have hint:IntervalIntegrable (fun t=>f' t • G (f t)) volume a b :=(hf'.smul (hG.comp_continuousOn hfc)).intervalIntegrable
 rw[eg hcomp hint]
 exact(dy
  (hG.intervalIntegrable 0 (f a)) (hG.intervalIntegrable (f a) (f b)) |> fun h => by
   change H (f b) - H (f a)=_;linear_combination -h)
lemma bi {g:ℕ} {x:Fin (2*g)→ℝ}
 (hx:ad x) (s:Fin (2*g)) {F:ℂ→ℂ}
 (hFc:ContinuousOn F {z:ℂ | 0≤z.im}) :
 Tendsto
  (fun ε:ℝ =>∫ r in O x s.castSucc..O x s.succ,F ((r:ℂ)+I*(ε:ℂ))/aQ x ((r:ℂ)+I*(ε:ℂ)))
  (𝓝[>] 0)
  (𝓝 ((I^(2*g - s.1))⁻¹ *
   ∫ φ in (0:ℝ)..Real.pi,F (aw x s φ:ℂ)/(aI x s φ:ℂ))):=by
 let a:=O x s.castSucc
 let b:=O x s.succ
 have hbm:=ax hx
 have hab:a < b:=hbm (eQ)
 obtain⟨hwc,hwp⟩:=cN hx s
 obtain⟨φ0,_,hmin_w⟩:=isCompact_Icc.exists_isMinOn
  (Set.nonempty_Icc.2 Real.pi_pos.le) hwc.continuousOn
 let c₀:=aI x s φ0
 have hc₀:0<c₀:=hwp φ0
 obtain⟨MF,hMF⟩:=(cl a b).exists_bound_of_continuousOn
  (hFc.mono fun z hz=>hz.2.1)
 let M:ℝ:=max MF 0
 have jp:∀ ε:ℝ,0<ε →(∫ r in a..b,F ((r:ℂ)+I*(ε:ℂ))/aQ x ((r:ℂ)+I*(ε:ℂ))) =∫ φ in (0:ℝ)..Real.pi,F ((aw x s φ:ℂ)+I*(ε:ℂ)) /aQ x ((aw x s φ:ℂ)+I*(ε:ℂ)) *(((b - a)/2*dQ φ:ℝ):ℂ):=by
  intro ε hε
  let G:ℝ→ℂ:=fun r =>F ((r:ℂ)+I*(ε:ℂ))/aQ x ((r:ℂ)+I*(ε:ℂ))
  have hemb:Continuous (fun r:ℝ=>(r:ℂ)+I*(ε:ℂ)):=by fun_prop
  have hGc:Continuous G:=(hFc.comp_continuous hemb fun _=>by simp[hε.le]).div
   (continuous_iff_continuousAt.2 fun r =>(ar x fun _ =>al (by simp[hε]) _).continuousAt.comp hemb.continuousAt)
   fun _=>aF x _
  have hder:∀ φ∈eE (0:ℝ) π,HasDerivAt (aw x s) (-((b - a)/2*dQ φ)) φ:=fun φ _=>by
   unfold aw
   exact(((gV φ).const_mul ((b - a)/2)).const_add
    ((a+b)/2)).congr_deriv (by ring)
  have hcv:=bN hder (by fun_prop) hGc
  have hp0:aw x s 0=b:=by
   change (a+b)/2+(b - a)/2*dX 0=b;simp;ring
  have hppi:aw x s π=a:=by
   change (a+b)/2+(b - a)/2*dX π=a;simp;ring
  rw[hp0,hppi,e1 a b] at hcv
  replace hcv:=neg_eq_iff_eq_neg.1 hcv.symm
  replace hcv:=hcv.symm
  rw[hcv.symm,← eM]
  exact dD fun φ _=>by
   rw[gs,Complex.ofReal_neg];ring
 have hrad:∀ φ∈ey (0:ℝ) π,√(∏ t:Fin (2*g+1),|aw x s φ - O x t|) =((b - a)/2*dQ φ)*aI x s φ ∧(∀ t:Fin (2*g+1),aw x s φ≠O x t) ∧(Finset.univ.filter fun t:Fin (2*g+1)=>aw x s φ<O x t).card =2*g - s.1:=by
  intro φ hφ
  have hsin:0<dQ φ:=dV hφ.1 hφ.2
  have hsc:=ie φ
  have hcos:dX φ∈ey (-1:ℝ) 1 :=⟨lt_of_le_of_ne (Real.neg_one_le_cos φ) fun h=>by rw[← h] at hsc;nlinarith,lt_of_le_of_ne (Real.cos_le_one φ) fun h=>by rw[h] at hsc;nlinarith⟩
  have hmem:aw x s φ∈ey a b:=by
   have heq:aw x s φ=(a+b)/2+(b - a)/2*dX φ:=rfl
   rw[heq];exact⟨by nlinarith [hcos.1],by nlinarith [hcos.2]⟩
  have hne:∀ t:Fin (2*g+1),aw x s φ≠O x t:=fun t=>by
   rcases le_or_gt t s.castSucc with hle | hgt
   · linarith [hbm.monotone hle,hmem.1]
   · have := hbm.monotone (show s.succ≤t from eO hgt);linarith [hmem.2]
  have hfilt:(Finset.univ.filter fun t:Fin (2*g+1)=>aw x s φ<O x t)=it s.castSucc:=by
   ext t;simp only[fk,dx,true_and,g2]
   exact⟨fun h=>not_le.1 fun hle=>by linarith [hbm.monotone hle,hmem.1],fun h=>lt_of_lt_of_le hmem.2 (hbm.monotone (show s.succ≤t from eO h))⟩
  have hne_ss:s.castSucc≠s.succ:=(eQ).ne
  have hps:(∏ t:Fin (2*g+1),|aw x s φ - O x t|) =((b - a)/2*dQ φ)^2 *∏ t:Fin (2*g+1),if t=s.castSucc∨t=s.succ then 1 else |aw x s φ - O x t| := by
   have hb_mem:s.succ∈(dO:Finset (Fin (2*g+1))).erase s.castSucc :=Finset.mem_erase.2 ⟨hne_ss.symm,dx _⟩
   rw[← fC _ _ (dx s.castSucc),← fC _ _ hb_mem,← mul_assoc]
   congr 1
   · rw[abs_of_pos (sub_pos.2 hmem.1),abs_of_neg (sub_neg.2 hmem.2)]
     have heq:aw x s φ=(a+b)/2+(b - a)/2*dX φ:=rfl
     rw[heq]
     have h1:1 - dX φ^2=dQ φ^2:=by linarith
     calc ((a+b)/2+(b - a)/2*dX φ - a) * -((a+b)/2+(b - a)/2*dX φ - b)
      = ((b - a)/2)^2*(1 - dX φ^2):=by ring
      _ = ((b - a)/2 * dQ φ) ^ 2:=by rw[h1];ring
   · symm
     have heq_p:(∏ t∈(Finset.univ.erase s.castSucc).erase s.succ, |aw x s φ - O x t|) =∏ t∈(Finset.univ.erase s.castSucc).erase s.succ,(if t=s.castSucc∨t=s.succ then 1 else |aw x s φ - O x t|):=d8 rfl fun t ht=>by
      have h1:=Finset.mem_erase.1 ht
      have h2:=Finset.mem_erase.1 h1.2
      rw[if_neg fun h=>h.elim (fun h0=>h2.1 h0) (fun h0=>h1.1 h0)]
     rw[heq_p]
     refine(Finset.prod_subset (iQ _) fun t _ hnot => ?_).symm
     simp only[hV,dx,and_true,not_and_or,Classical.not_not] at hnot
     rcases hnot with rfl | rfl <;> simp
  refine⟨?_,hne,by rw[hfilt,hB];simp⟩
  rw[hps,fQ (sq_nonneg _),ex (mul_pos (by linarith) hsin).le];rfl
 refine Tendsto.congr'
  (Filter.Eventually.mono self_mem_nhdsWithin fun ε (hε:0<ε)=>(jp ε hε).symm) ?_
 rw[← dB]
 refine d6
  (bound:=fun _:ℝ=>M/c₀) ?_ ?_ intervalIntegrable_const ?_
 · filter_upwards [self_mem_nhdsWithin] with ε (hε:0<ε)
   have hcp:Continuous (aw x s):=by unfold aw;fun_prop
   have hemb:Continuous (fun φ:ℝ=>(aw x s φ:ℂ)+I*(ε:ℂ)):=by
    fun_prop
   exact(((hFc.comp_continuous hemb fun _=>by simp[hε.le]).div
    (continuous_iff_continuousAt.2 fun φ =>(ar x fun _ =>al (by simp[hε]) _).continuousAt.comp hemb.continuousAt)
    fun _=>aF x _).mul (by fun_prop)).aestronglyMeasurable
 · have hae:∀ᵐ φ:ℝ ∂volume,φ≠π:=by rw[ae_iff];simp
   filter_upwards [Ioo_mem_nhdsGT (zero_lt_one:(0:ℝ)<1)] with ε hε
   filter_upwards [hae] with φ hφne hφ
   rw[ev Real.pi_pos.le] at hφ
   have hφo:φ∈ey (0:ℝ) π:=⟨hφ.1,lt_of_le_of_ne hφ.2 hφne⟩
   obtain⟨hsq,hne,_⟩:=hrad φ hφo
   have hsp:0<(b - a)/2*dQ φ :=mul_pos (by linarith) (dV hφo.1 hφo.2)
   have hYge:((b - a)/2*dQ φ)*c₀ ≤‖aQ x ((aw x s φ:ℂ)+I*(ε:ℂ))‖ :=le_trans (mul_le_mul_of_nonneg_left (hmin_w ⟨hφo.1.le,hφo.2.le⟩) hsp.le)
    (hsq ▸ bq x hne)
   have hFle:‖F ((aw x s φ:ℂ)+I*(ε:ℂ))‖≤M:=by
    refine le_trans (hMF _ ⟨?_,⟨by simpa using hε.1.le,by simpa using hε.2.le⟩⟩)
     (le_max_left _ _)
    have hc:=fD φ
    have heq:aw x s φ=(a+b)/2+(b - a)/2*dX φ:=rfl
    simp only[add_re,ofReal_re,mul_re,I_re,zero_mul,I_im,ofReal_im,mul_zero,sub_self,add_zero,heq]
    exact⟨by nlinarith [hc.1],by nlinarith [hc.2]⟩
   rw[norm_mul,norm_div,dN,dL hsp.le,div_mul_eq_mul_div,div_le_div_iff₀ (lt_of_lt_of_le (mul_pos hsp hc₀) hYge) hc₀]
   calc ‖F ((aw x s φ:ℂ)+I*(ε:ℂ))‖ *((b - a)/2*dQ φ)*c₀
    ≤ M*(((b - a)/2*dQ φ)*c₀):=by nlinarith [mul_pos hsp hc₀]
    _ ≤ M * ‖aQ x ((aw x s φ:ℂ) + I * (ε:ℂ))‖ :=mul_le_mul_of_nonneg_left hYge (le_max_right _ _)
 · have hae:∀ᵐ φ:ℝ ∂volume,φ≠π:=by rw[ae_iff];simp
   filter_upwards [hae] with φ hφne hφ
   rw[ev Real.pi_pos.le] at hφ
   have hφo:φ∈ey (0:ℝ) π:=⟨hφ.1,lt_of_le_of_ne hφ.2 hφne⟩
   obtain⟨hsq,hne,j9⟩:=hrad φ hφo
   have hsp:0<(b - a)/2*dQ φ :=mul_pos (by linarith) (dV hφo.1 hφo.2)
   have htY:=be x (aw x s φ) hne
   rw[j9,hsq] at htY
   have hIne:I^(2*g - s.1)≠0:=pow_ne_zero _ gu
   have ht:=((a7 hFc (aw x s φ)).div htY
    (mul_ne_zero hIne (Complex.ofReal_ne_zero.2 (mul_pos hsp (hwp φ)).ne'))).mul
    (tendsto_const_nhds (x:=(((b - a)/2*dQ φ:ℝ):ℂ)))
   have hsne:(((b - a)/2*dQ φ:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.2 hsp.ne'
   have hwne:(aI x s φ:ℂ)≠0:=Complex.ofReal_ne_zero.2 (hwp φ).ne'
   have kh:F (aw x s φ:ℂ) /(I^(2*g - s.1) *((((b - a)/2*dQ φ)*aI x s φ:ℝ):ℂ)) *(((b - a)/2*dQ φ:ℝ):ℂ) =(I^(2*g - s.1))⁻¹ *(F (aw x s φ:ℂ)/(aI x s φ:ℂ)):=by
    rw[d2,mul_comm (((b - a)/2*dQ φ:ℝ):ℂ),← mul_assoc,div_mul_eq_mul_div,mul_div_mul_right _ _ hsne,inv_mul_eq_div,div_div];ring
   rwa[kh] at ht
lemma cC {g:ℕ} (x:Fin (2*g)→ℝ) (m:Fin g) :
 let s:Fin (2*g):=⟨2*m.1,dC m.2 ek⟩
 aw x s=dd x m∧aI x s=dh x m:=by
 intro s
 have ha:O x s.castSucc=x (ae m):=dif_pos s.2
 have hb:O x s.succ=x (aa m):=
  dif_pos (show 2*m.1+1 < 2*g by have := m.2;omega)
 have hpt:aw x s=dd x m:=by ext φ;simp[aw,ha,hb,cW]
 refine⟨hpt,funext fun φ => ?_⟩
 simp only[aI,dh,hpt]
 congr 1
 rw[eT]
 have hln:¬(eA (2*g)=s.castSucc∨eA (2*g)=s.succ):=by
  simp only[gH,Fin.val_last,gP,Fin.val_succ,s]
  have := m.2;omega
 rw[if_neg hln,show O x (eA (2*g))=0 from az x,sub_zero,mul_comm]
 congr 1
 refine d8 rfl fun k _ => ?_
 have hiff:(k.castSucc=s.castSucc∨k.castSucc=s.succ) ↔(k.1=2*m.1∨k.1=2*m.1+1):=by simp[gH,s]
 by_cases hk : k.1=2*m.1∨k.1=2*m.1+1
 · rw[if_pos (hiff.2 hk),if_pos hk]
 · rw[if_neg (mt hiff.1 hk),if_neg hk,an x (show k.castSucc.1 < 2*g from k.2)];rfl
lemma cO {g:ℕ} (x:Fin (2*g)→ℝ) (r:Fin g) :
 aw x (aa r)=dr x r∧aI x (aa r)=ds x r:=by
 let s:Fin (2*g):=aa r
 have ha:O x s.castSucc=x (aa r):=dif_pos s.2
 have hb:O x s.succ =(if h : r.1+1 < g then
  x ⟨2*(r.1+1),dC h ek⟩ else 0):=by
  by_cases hr : r.1+1 < g
  · rw[dif_pos hr,
     an x (show s.succ.1 < 2*g by simp[s,aa];omega)]
    congr 1
  · rw[dif_neg hr]
    exact dif_neg (show ¬(2*r.1+1+1 < 2*g) by have := r.2;omega)
 have hpt:aw x (aa r)=dr x r:=funext fun φ=>by
  change (O x s.castSucc+O x s.succ)/2 +(O x s.succ - O x s.castSucc)/2*dX φ=_
  rw[ha,hb];rfl
 refine⟨hpt,funext fun φ => ?_⟩
 simp only[aI,ds]
 rw[hpt]
 congr 1
 rw[eT,mul_comm]
 congr 1
 · by_cases hr : r.1+1 < g
   · have hne:¬(eA (2*g)=s.castSucc∨eA (2*g)=s.succ):=by
      simp only[gH,Fin.val_last,gP,Fin.val_succ,s,aa]
      omega
     rw[if_neg hne,az,sub_zero];simp only[hr,↓reduceIte]
   · have heq:eA (2*g)=s.succ:=by
      ext;have := r.2;simp[s,aa];omega
     rw[if_pos (Or.inr heq)];simp only[hr,↓reduceIte]
 · refine d8 rfl fun k _ => ?_
   have hiff:(k.castSucc=s.castSucc∨k.castSucc=s.succ) ↔(k.1=2*r.1+1∨(r.1+1<g∧k.1=2*(r.1+1))):=by
    simp only[gH,gP,Fin.val_succ,s,aa]
    have := k.2;have := r.2;omega
   by_cases hk : k.1=2*r.1+1∨(r.1+1 < g∧k.1=2*(r.1+1))
   · rw[if_pos (hiff.2 hk),if_pos hk]
   · rw[if_neg (mt hiff.1 hk),if_neg hk,an x (show k.castSucc.1 < 2*g from k.2)];rfl
lemma bj {g:ℕ} {x:Fin (2*g)→ℝ}
 (hx:ad x) {R:ℝ} (hR:0≤R) {F:ℂ→ℂ}
 (hFc:ContinuousOn F {z:ℂ | 0≤z.im}) :
 Tendsto
  (fun ε:ℝ =>∫ r in (0:ℝ)..R,F ((r:ℂ)+I*(ε:ℂ))/aQ x ((r:ℂ)+I*(ε:ℂ)))
  (𝓝[>] 0)
  (𝓝 (∫ u in (0:ℝ)..Real.arctan (√R),F ((dJ u^2:ℝ):ℂ) *(((2*(1+dJ u^2)) /
   √(∏ k:Fin (2*g),(dJ u^2 - x k)):ℝ):ℂ))):=by
 let b:=ej (√R)
 have hb0:0≤b:=Real.arctan_nonneg.2 (es R)
 have hblt:b<π/2:=f9 _
 have jv:∀ u∈d3 (0:ℝ) b,0<dX u:=fun u hu =>fi ⟨by linarith [ec,hu.1],lt_of_le_of_lt hu.2 hblt⟩
 obtain⟨MF,hMF⟩:=(cl 0 R).exists_bound_of_continuousOn
  (hFc.mono fun z hz=>hz.2.1)
 let M:ℝ:=max MF 0
 let c₀:ℝ := √(∏ k:Fin (2*g),(-x k))
 have hc0:0<c₀:=Real.sqrt_pos.2 (ee fun k _=>neg_pos.2 (hx.2 k))
 have jp:∀ ε:ℝ,0<ε →(∫ r in (0:ℝ)..R,F ((r:ℂ)+I*(ε:ℂ))/aQ x ((r:ℂ)+I*(ε:ℂ))) =∫ u in (0:ℝ)..b,F (((dJ u^2:ℝ):ℂ)+I*(ε:ℂ)) /aQ x (((dJ u^2:ℝ):ℂ)+I*(ε:ℂ)) *((2*dJ u*(1+dJ u^2):ℝ):ℂ):=by
  intro ε hε
  have hemb:Continuous (fun r:ℝ=>(r:ℂ)+I*(ε:ℂ)):=by fun_prop
  have hGc:Continuous (fun r:ℝ =>F ((r:ℂ)+I*(ε:ℂ))/aQ x ((r:ℂ)+I*(ε:ℂ))):=(hFc.comp_continuous hemb fun _=>by simp[hε.le]).div
   (continuous_iff_continuousAt.2 fun r =>(ar x fun _ =>al (by simp[hε]) _).continuousAt.comp hemb.continuousAt)
   fun _=>aF x _
  have hder:∀ u∈eE (0:ℝ) b,HasDerivAt (fun u=>dJ u^2) (2*dJ u*(1+dJ u^2)) u:=by
   intro u hu
   rw[ew hb0] at hu
   have hcne:dX u≠0:=(jv u hu).ne'
   have h1:=(Real.hasDerivAt_tan hcne).pow 2
   have hid:1/dX u^2=1+dJ u^2:=by
    rw[Real.tan_eq_sin_div_cos,div_pow];field_simp [hcne]
    exact(Real.cos_sq_add_sin_sq u).symm
   rw[hid] at h1;exact h1.congr_deriv (by ring)
  have htc:ContinuousOn dJ (eE (0:ℝ) b):=by
   rw[ew hb0]
   exact fun u hu=>(bG (jv u hu).ne').continuousWithinAt
  have hcv:=bN hder
   ((continuousOn_const.mul htc).mul (continuousOn_const.add (htc.pow 2))) hGc
  have ht0:dJ (0:ℝ)^2=0:=by simp
  have htb:dJ b^2=R:=by simp[b,eD hR]
  rw[ht0,htb] at hcv
  rw[← hcv]
  exact dD fun u _=>by
   simp only[gs];ring
 refine Tendsto.congr'
  (Filter.Eventually.mono self_mem_nhdsWithin fun ε (hε:0<ε)=>(jp ε hε).symm) ?_
 refine d6
  (bound:=fun _:ℝ=>M*(2*(1+R))/c₀) ?_ ?_ intervalIntegrable_const ?_
 · filter_upwards [self_mem_nhdsWithin] with ε (hε:0<ε)
   have htc:ContinuousOn dJ (d3 (0:ℝ) b):=fun u hu=>(bG (jv u hu).ne').continuousWithinAt
   have hemb:ContinuousOn
    (fun u:ℝ=>((dJ u^2:ℝ):ℂ)+I*(ε:ℂ)) (d3 0 b):=
    (Complex.continuous_ofReal.comp_continuousOn (htc.pow 2)).add continuousOn_const
   have him_p:∀ u:ℝ,0<((((dJ u^2:ℝ):ℂ)+I*(ε:ℂ))).im :=fun u=>by
    simp only[add_im,ofReal_im,mul_im,I_re,zero_mul,I_im,ofReal_re,one_mul,zero_add]
    exact hε
   have hcY:ContinuousOn
    (fun u:ℝ=>aQ x (((dJ u^2:ℝ):ℂ)+I*(ε:ℂ)))
    (d3 0 b):=fun u hu =>
    ContinuousAt.comp_continuousWithinAt (g:=aQ x)
     (ar x fun _=>al (him_p u) _).continuousAt
     (hemb u hu)
   have hcall:=((hFc.comp hemb fun u _=>(him_p u).le).div hcY
    fun _ _=>aF x _).mul
    (Complex.continuous_ofReal.comp_continuousOn
     (((continuousOn_const (c:=(2:ℝ))).mul htc).mul
      ((continuousOn_const (c:=(1:ℝ))).add (htc.pow 2))))
   rw[ev hb0]
   exact(hcall.mono gi).aestronglyMeasurable measurableSet_Ioc
 · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one:(0:ℝ)<1)] with ε hε
   filter_upwards [] with u hu
   rw[ev hb0] at hu
   have htp:0<dJ u :=f8 hu.1 (lt_of_le_of_lt hu.2 hblt)
   have htle:dJ u≤√R:=by
    have h1:dJ u≤dJ b :=Real.strictMonoOn_tan.monotoneOn
     ⟨by linarith [ec,hu.1],lt_of_le_of_lt hu.2 hblt⟩
     ⟨by linarith [ec,hb0],hblt⟩ hu.2
    simpa[b] using h1
   have ht2:dJ u^2≤R :=(pow_le_pow_left₀ htp.le htle 2).trans_eq (eD hR)
   have hne:∀ t:Fin (2*g+1),dJ u^2≠O x t:=fun t=>by
    by_cases ht : t.1 < 2*g
    · rw[an x ht];linarith [hx.2 ⟨t.1,ht⟩,sq_pos_of_pos htp]
    · rw[show O x t=0 from dif_neg ht];exact(sq_pos_of_pos htp).ne'
   have hYge:dJ u*c₀ ≤‖aQ x (((dJ u^2:ℝ):ℂ)+I*(ε:ℂ))‖:=by
    refine le_trans ?_ (bq x hne)
    have hps:(∏ t:Fin (2*g+1),|dJ u^2 - O x t|) =dJ u^2*∏ k:Fin (2*g),(dJ u^2 - x k):=by
     rw[eT,
      show O x (eA (2*g))=0 from az x,
      sub_zero,abs_of_pos (sq_pos_of_pos htp),mul_comm]
     congr 1;exact d8 rfl fun k _=>by
      have hxk:x k<0:=hx.2 k
      have htp2:0<dJ u^2:=sq_pos_of_pos htp
      have hbp:O x k.castSucc=x k:=an x k.2
      rw[hbp,abs_of_pos (by linarith)]
    rw[hps,fQ (sq_nonneg _),ex htp.le]
    exact mul_le_mul_of_nonneg_left (d5
     (e4 (fun k _=>(neg_pos.2 (hx.2 k)).le)
      fun k _=>by linarith [sq_nonneg (dJ u)])) htp.le
   have hFle:‖F (((dJ u^2:ℝ):ℂ)+I*(ε:ℂ))‖≤M :=le_trans (hMF _ (by
    refine⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
     simp only[add_re,add_im,ofReal_re,ofReal_im,mul_re,mul_im,I_re,I_im,mul_zero,zero_mul,one_mul,sub_zero,add_zero,zero_add]
    · exact sq_nonneg _
    · exact ht2
    · exact hε.1.le
    · exact hε.2.le)) (le_max_left _ _)
   rw[norm_mul,norm_div,dN,dL (by positivity:0≤2*dJ u*(1+dJ u^2)),div_mul_eq_mul_div,div_le_div_iff₀ (lt_of_lt_of_le (mul_pos htp hc0) hYge) hc0]
   calc ‖F (((dJ u^2:ℝ):ℂ)+I*(ε:ℂ))‖ *(2*dJ u*(1+dJ u^2))*c₀
    ≤ M*(2*(1+R))*(dJ u*c₀):=by have h:=mul_le_mul hFle (show 1+dJ u^2≤1+R by linarith) (by positivity) (le_max_right _ _);nlinarith [mul_pos htp hc0]
    _ ≤ M * (2 * (1 + R)) *‖aQ x (((dJ u^2:ℝ):ℂ)+I*(ε:ℂ))‖ :=mul_le_mul_of_nonneg_left hYge (by positivity)
 · filter_upwards [] with u hu
   rw[ev hb0] at hu
   have htp:0<dJ u :=f8 hu.1 (lt_of_le_of_lt hu.2 hblt)
   have hne:∀ t:Fin (2*g+1),dJ u^2≠O x t:=fun t=>by
    by_cases ht : t.1 < 2*g
    · rw[an x ht];linarith [hx.2 ⟨t.1,ht⟩,sq_pos_of_pos htp]
    · rw[show O x t=0 from dif_neg ht];exact(sq_pos_of_pos htp).ne'
   have j9:(Finset.univ.filter fun t:Fin (2*g+1)=>dJ u^2<O x t).card=0:=by
    rw[Finset.card_eq_zero,Finset.filter_eq_empty_iff]
    intro t _
    by_cases ht : t.1 < 2*g
    · rw[an x ht]
      exact not_lt.2 (by linarith [hx.2 ⟨t.1,ht⟩,sq_nonneg (dJ u)])
    · rw[show O x t=0 from dif_neg ht];exact not_lt.2 (sq_nonneg _)
   have hsq:√(∏ t:Fin (2*g+1),|dJ u^2 - O x t|) =dJ u * √(∏ k:Fin (2*g),(dJ u^2 - x k)):=by
    rw[eT,show O x (eA (2*g))=0 from az x,sub_zero,abs_of_pos (sq_pos_of_pos htp),mul_comm,fQ (sq_nonneg _),ex htp.le]
    congr 2;exact d8 rfl fun k _=>by
     have hxk:x k<0:=hx.2 k
     have htp2:0≤dJ u^2:=sq_nonneg (dJ u)
     have hbp:O x k.castSucc=x k:=an x k.2
     rw[hbp,abs_of_pos (by linarith)]
   have htY:=be x (dJ u^2) hne
   rw[j9,pow_zero,one_mul,hsq] at htY
   have hwp:0<√(∏ k:Fin (2*g),(dJ u^2 - x k)):=Real.sqrt_pos.2 (ee fun k _=>by linarith [hx.2 k,sq_nonneg (dJ u)])
   have ht:=((a7 hFc (dJ u^2)).div htY
    (Complex.ofReal_ne_zero.2 (mul_pos htp hwp).ne')).mul
    (tendsto_const_nhds (x:=((2*dJ u*(1+dJ u^2):ℝ):ℂ)))
   have htne:(dJ u:ℂ)≠0:=Complex.ofReal_ne_zero.2 htp.ne'
   have hwne:(√(∏ k:Fin (2*g),(dJ u^2 - x k)):ℂ)≠0 :=Complex.ofReal_ne_zero.2 hwp.ne'
   have kh:F ((dJ u^2:ℝ):ℂ) /((dJ u * √(∏ k:Fin (2*g),(dJ u^2 - x k)):ℝ):ℂ) *((2*dJ u*(1+dJ u^2):ℝ):ℂ) =F ((dJ u^2:ℝ):ℂ) *((2*(1+dJ u^2) /√(∏ k:Fin (2*g),(dJ u^2 - x k)):ℝ):ℂ):=by
    rw[d2 (dJ u),d2 (2*dJ u),d2 2 (dJ u),e9,d2 2]
    field_simp [htne,hwne]
   rwa[kh] at ht
lemma bk {g:ℕ} {x:Fin (2*g)→ℝ}
 (hx:ad x) {R:ℝ} (hR : -O x 0<R) {F:ℂ→ℂ}
 (hFc:ContinuousOn F {z:ℂ | 0≤z.im}) :
 Tendsto
  (fun ε:ℝ =>∫ r in (-R)..O x 0,F ((r:ℂ)+I*(ε:ℂ))/aQ x ((r:ℂ)+I*(ε:ℂ)))
  (𝓝[>] 0)
  (𝓝 ((I^(2*g+1))⁻¹ *∫ t in (0:ℝ)..Real.sqrt (O x 0+R),F ((O x 0 - t^2:ℝ):ℂ) *((2/√(∏ s:Fin (2*g),
   |O x 0 - t^2 - O x s.succ|):ℝ):ℂ))):=by
 let x0:=O x 0
 have hx0R:0<x0+R:=by linarith
 let L := √(x0+R)
 have hL:0 < L:=Real.sqrt_pos.2 hx0R
 have hbm:=ax hx
 obtain⟨MF,hMF⟩:=(cl (-R) x0).exists_bound_of_continuousOn
  (hFc.mono fun z hz=>hz.2.1)
 let M:ℝ:=max MF 0
 let c₀:ℝ := √(∏ s:Fin (2*g),(O x s.succ - x0))
 have hc0:0<c₀ :=Real.sqrt_pos.2 (ee fun s _=>sub_pos.2 (hbm (Fin.succ_pos s)))
 have jp:∀ ε:ℝ,0<ε →(∫ r in (-R)..x0,F ((r:ℂ)+I*(ε:ℂ))/aQ x ((r:ℂ)+I*(ε:ℂ))) =∫ t in (0:ℝ)..L,F (((x0 - t^2:ℝ):ℂ)+I*(ε:ℂ)) /aQ x (((x0 - t^2:ℝ):ℂ)+I*(ε:ℂ))*((2*t:ℝ):ℂ):=by
  intro ε hε
  have hemb:Continuous (fun r:ℝ=>(r:ℂ)+I*(ε:ℂ)):=by fun_prop
  have hGc:Continuous (fun r:ℝ =>F ((r:ℂ)+I*(ε:ℂ))/aQ x ((r:ℂ)+I*(ε:ℂ))):=(hFc.comp_continuous hemb fun _=>by simp[hε.le]).div
   (continuous_iff_continuousAt.2 fun r =>(ar x fun _ =>al (by simp[hε]) _).continuousAt.comp hemb.continuousAt)
   fun _=>aF x _
  have hder:∀ t∈eE (0:ℝ) L,HasDerivAt (fun t=>x0 - t^2) (-(2*t)) t:=fun t _ =>((hasDerivAt_pow 2 t).const_sub x0).congr_deriv (by ring)
  have hcv:=bN hder (by fun_prop) hGc
  have hp0:x0 - (0:ℝ)^2=x0:=by ring
  have hpL:x0 - L^2 = -R:=by simp only[L,eD hx0R.le];ring
  rw[hp0,hpL,e1 (-R) x0] at hcv
  replace hcv:=(neg_eq_iff_eq_neg.1 hcv.symm).symm
  rw[hcv.symm,← eM]
  exact dD fun t _=>by
   rw[gs,Complex.ofReal_neg];ring
 refine Tendsto.congr'
  (Filter.Eventually.mono self_mem_nhdsWithin fun ε (hε:0<ε)=>(jp ε hε).symm) ?_
 rw[← dB]
 refine d6
  (bound:=fun _:ℝ=>2*M/c₀) ?_ ?_ intervalIntegrable_const ?_
 · filter_upwards [self_mem_nhdsWithin] with ε (hε:0<ε)
   have hemb:Continuous (fun t:ℝ=>((x0 - t^2:ℝ):ℂ)+I*(ε:ℂ)):=by
    fun_prop
   have himp:∀ t:ℝ,0<((((x0 - t^2:ℝ):ℂ)+I*(ε:ℂ))).im:=fun _=>by
    simp only[add_im,ofReal_im,mul_im,I_re,zero_mul,I_im,ofReal_re,one_mul,zero_add]
    exact hε
   exact(((hFc.comp_continuous hemb fun t=>(himp t).le).div
    (continuous_iff_continuousAt.2 fun t=>ContinuousAt.comp (g:=aQ x)
     (ar x fun _=>al (himp t) _).continuousAt
     hemb.continuousAt)
    fun _=>aF x _).mul (by fun_prop)).aestronglyMeasurable
 · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one:(0:ℝ)<1)] with ε hε
   filter_upwards [] with t ht
   rw[ev hL.le] at ht
   have ht2:t^2≤x0+R :=(pow_le_pow_left₀ ht.1.le ht.2 2).trans_eq (eD hx0R.le)
   have hne:∀ s:Fin (2*g+1),x0 - t^2≠O x s:=fun s =>(lt_of_lt_of_le (by linarith [sq_pos_of_pos ht.1]:x0 - t^2<x0)
    (hbm.monotone (h9 s))).ne
   have hYge:t*c₀≤‖aQ x (((x0 - t^2:ℝ):ℂ)+I*(ε:ℂ))‖:=by
    refine le_trans ?_ (bq x hne)
    rw[i2,show |x0 - t^2 - x0| = t^2 from by
     rw[show x0 - t^2 - x0 = -(t^2) by ring,abs_neg,abs_of_nonneg (sq_nonneg t)],
     fQ (sq_nonneg t),ex ht.1.le]
    refine mul_le_mul_of_nonneg_left (d5
     (e4 (fun s _=>(sub_pos.2 (hbm (Fin.succ_pos s))).le) fun s _ => ?_))
     ht.1.le
    have hbs:x0<O x s.succ:=hbm (Fin.succ_pos s)
    have ht20:0≤t^2:=sq_nonneg t
    rw[abs_of_neg (by linarith)];linarith
   have hFle:‖F (((x0 - t^2:ℝ):ℂ)+I*(ε:ℂ))‖≤M :=le_trans (hMF _ (by
    have ht20:0≤t^2:=sq_nonneg t
    refine⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
     simp only[add_re,add_im,ofReal_re,ofReal_im,mul_re,mul_im,I_re,I_im,mul_zero,zero_mul,one_mul,sub_zero,add_zero,zero_add]
    · linarith
    · linarith
    · exact hε.1.le
    · exact hε.2.le)) (le_max_left _ _)
   rw[norm_mul,norm_div,dN,dL (mul_nonneg zero_le_two ht.1.le),div_mul_eq_mul_div,div_le_div_iff₀ (lt_of_lt_of_le (mul_pos ht.1 hc0) hYge) hc0]
   calc ‖F (((x0 - t^2:ℝ):ℂ)+I*(ε:ℂ))‖*(2*t)*c₀
    ≤ 2*M*(t*c₀):=by nlinarith [mul_pos ht.1 hc0]
    _ ≤ 2 * M * ‖aQ x (((x0 - t ^ 2:ℝ):ℂ) + I * (ε:ℂ))‖ :=mul_le_mul_of_nonneg_left hYge (by positivity)
 · filter_upwards [] with t ht
   rw[ev hL.le] at ht
   have hne:∀ s:Fin (2*g+1),x0 - t^2≠O x s:=fun s =>(lt_of_lt_of_le (by linarith [sq_pos_of_pos ht.1]:x0 - t^2<x0)
    (hbm.monotone (h9 s))).ne
   have j9:(Finset.univ.filter fun s:Fin (2*g+1)=>x0 - t^2<O x s).card=2*g+1:=by
    have hf:(Finset.univ.filter fun s:Fin (2*g+1)=>x0 - t^2<O x s)=dO :=jk fun s _ =>lt_of_lt_of_le (by linarith [sq_pos_of_pos ht.1]) (hbm.monotone (h9 s))
    rw[hf,fV]
   have hsq:√(∏ s:Fin (2*g+1),|x0 - t^2 - O x s|) =t * √(∏ s:Fin (2*g),|x0 - t^2 - O x s.succ|):=by
    rw[i2,show |x0 - t^2 - x0| = t^2 from by
     rw[show x0 - t^2 - x0 = -(t^2) by ring,abs_neg,abs_of_nonneg (sq_nonneg t)],
     fQ (sq_nonneg t),ex ht.1.le]
   have htY:=be x (x0 - t^2) hne
   rw[j9,hsq] at htY
   have hwp:0<√(∏ s:Fin (2*g),|x0 - t^2 - O x s.succ|):=Real.sqrt_pos.2 (ee fun s _=>abs_pos.2 (sub_ne_zero.2 (hne s.succ)))
   have hIne:I^(2*g+1)≠0:=pow_ne_zero _ gu
   have htlim:=((a7 hFc (x0 - t^2)).div htY
    (mul_ne_zero hIne (Complex.ofReal_ne_zero.2 (mul_pos ht.1 hwp).ne'))).mul
    (tendsto_const_nhds (x:=((2*t:ℝ):ℂ)))
   have htne:(t:ℂ)≠0:=Complex.ofReal_ne_zero.2 ht.1.ne'
   have hwne:(√(∏ s:Fin (2*g),|x0 - t^2 - O x s.succ|):ℂ)≠0 :=Complex.ofReal_ne_zero.2 hwp.ne'
   have kh:F ((x0 - t^2:ℝ):ℂ) /(I^(2*g+1) *((t * √(∏ s:Fin (2*g),|x0 - t^2 - O x s.succ|):ℝ):ℂ)) *((2*t:ℝ):ℂ) =(I^(2*g+1))⁻¹*(F ((x0 - t^2:ℝ):ℂ) *((2/√(∏ s:Fin (2*g), |x0 - t^2 - O x s.succ|):ℝ):ℂ)):=by
    push_cast;field_simp [htne,hwne,hIne]
   rwa[kh] at htlim
lemma bI {g:ℕ} (x:Fin (2*g)→ℝ) (i:Fin g) :
 ∃ (R0 C:ℝ),1≤R0∧0<C∧∀ z:ℂ,R0≤‖z‖ →
  ‖am x i z/aQ x z‖≤C*‖z‖^(-(3/2:ℝ)):=by
 let B0:ℝ:=∑ s:Fin (2*g+1),|O x s|
 let R0:ℝ:=2*B0+2
 have hB0:0≤B0:=dW fun _ _=>abs_nonneg _
 have hR0:1≤R0:=by linarith
 let Cnum:ℝ:=1+∑ k:Fin g,|(dj x)⁻¹ k i|
 let C:ℝ:=Cnum*(2:ℝ)^((2*g+1:ℝ)/2)
 refine⟨R0,C,hR0,by positivity,fun z hz => ?_⟩
 have hR1:1≤‖z‖:=le_trans hR0 hz
 have hzs:∀ s:Fin (2*g+1),‖z‖/2≤‖z - (O x s:ℂ)‖:=fun s=>by
  have hsb : |O x s| ≤ B0 :=dS (fun t _=>abs_nonneg (O x t)) (dx s)
  have htri:=norm_sub_norm_le z (O x s:ℂ)
  rw[dN,dF] at htri;linarith
 have hzne:∀ s:Fin (2*g+1),z≠(O x s:ℂ):=fun s h=>by
  have h0:1/2≤‖z - (O x s:ℂ)‖:=by linarith [hzs s,hR1]
  rw[h,sub_self,norm_zero] at h0;linarith
 have hnum:‖am x i z‖≤Cnum*‖z‖^(g - 1):=by
  unfold am
  have hsk:(∑ k:Fin g,‖((dj x)⁻¹ k i:ℂ)*z^k.1‖) ≤∑ k:Fin g,|(dj x)⁻¹ k i| * ‖z‖^(g - 1):=eh fun k _=>by
   rw[norm_mul,dN,dF,norm_pow]
   exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hR1 (by have := k.2;omega)) (abs_nonneg _)
  refine le_trans (norm_sum_le _ _) (le_trans hsk ?_)
  · rw[← ez]
    exact mul_le_mul_of_nonneg_right (by simp only[Cnum];linarith) (by positivity)
 have hden:(‖z‖/2)^((2*g+1:ℝ)/2)≤‖aQ x z‖:=by
  unfold aQ;rw[norm_prod]
  have h1:(‖z‖/2)^((2*g+1:ℝ)/2) =∏ _s:Fin (2*g+1),√(‖z‖/2):=by
   rw[fj,fV,d9,← fN ((‖z‖/2)^(1/2:ℝ)) (2*g+1),← Real.rpow_mul (by linarith)]
   congr 1;push_cast;ring
  rw[h1]
  exact e4 (fun _ _=>es _) fun s _=>by
   rw[b7 (hzne s)];exact d5 (hzs s)
 have hzp:0<‖z‖:=by linarith
 rw[norm_div]
 calc ‖am x i z‖/‖aQ x z‖
  ≤ (Cnum*‖z‖^(g - 1))/(‖z‖/2)^((2*g+1:ℝ)/2):=div_le_div₀ (by positivity) hnum (Real.rpow_pos_of_pos (by linarith) _) hden
  _ = C * (‖z‖ ^ ((g - 1:ℕ):ℝ) * ‖z‖ ^ (-((2 * g + 1:ℝ)/2))):=by
   rw[div_eq_mul_inv ‖z‖ 2,Real.mul_rpow hzp.le (by norm_num),Real.inv_rpow (by norm_num),div_eq_mul_inv,mul_inv,inv_inv,← f0 hzp.le,fN]
   simp only[C];ring
  _ = C * ‖z‖ ^ (((g - 1:ℕ):ℝ) + -((2 * g + 1:ℝ)/2)):=by
   rw[← fh hzp]
  _ ≤ C * ‖z‖ ^ (-(3/2:ℝ)):=by
   refine mul_le_mul_of_nonneg_left (gv hR1 ?_) (by positivity)
   have hge:1≤g:=by have := i.2;omega
   have hge:1≤g:=by have := i.2;omega
   rw[Nat.cast_sub hge,Nat.cast_one]
   exact(show (g:ℝ) - 1 + -((2*(g:ℝ)+1)/2) = -(3/2:ℝ) by ring).le
lemma bZ {f:ℂ→ℂ} {x₁ x₂ y1 y2:ℝ}
 (hy1:0<y1) (hy:y1≤y2)
 (hf:∀ z:ℂ,0<z.im→DifferentiableAt ℂ f z) :
 (∫ r in x₁..x₂,f ((r:ℂ)+I*(y1:ℂ))) -
  (∫ r in x₁..x₂,f ((r:ℂ)+I*(y2:ℂ))) +
  I*(∫ t in y1..y2,f ((x₂:ℂ)+I*(t:ℂ))) -
  I*(∫ t in y1..y2,f ((x₁:ℂ)+I*(t:ℂ)))=0:=by
 let z:ℂ:=(x₁:ℂ)+I*(y1:ℂ)
 let w:ℂ:=(x₂:ℂ)+I*(y2:ℂ)
 have h:=Complex.integral_boundary_rect_eq_zero_of_differentiableOn f z w fun u hu=>by
  have hm:=hu.2
  simp only[z,w,add_im,ofReal_im,mul_im,I_re,zero_mul,I_im,ofReal_re,one_mul,zero_add,ew hy] at hm
  exact(hf u (lt_of_lt_of_le hy1 hm.1)).differentiableWithinAt
 have hmul:∀ c t:ℝ,(c:ℂ)+(t:ℂ)*I=(c:ℂ)+I*(t:ℂ):=fun _ _=>by ring
 have hzr:z.re=x₁:=by simp[z]
 have hzi:z.im=y1:=by simp[z]
 have hwr:w.re=x₂:=by simp[w]
 have hwi:w.im=y2:=by simp[w]
 simp only[hzr,hzi,hwr,hwi,hmul] at h
 linear_combination h
lemma bO {g:ℕ} (x:Fin (2*g)→ℝ) (R:ℝ)
 {h:ℝ→ℂ} (hh:Continuous h) :
 (∫ r in (-R)..R,h r) =(∫ r in (-R)..O x 0,h r) +(∑ s:Fin (2*g),∫ r in O x s.castSucc..O x s.succ,h r) +
  (∫ r in (0:ℝ)..R,h r):=by
 have hint:∀ u v:ℝ,IntervalIntegrable h volume u v:=fun u v=>hh.intervalIntegrable u v
 have hchain:∀ k:ℕ,(hk:k≤2*g) →(∫ r in O x 0..O x ⟨k,eC hk⟩,h r) =∑ s:Fin k,∫ r in O x ⟨s.1,eC (le_trans s.2.le hk)⟩..
  O x ⟨s.1+1,eC (le_trans s.2 hk)⟩,h r:=by
  intro k;induction k with
  | zero=>intro _;simp
  | succ m ih =>
   intro hm
   have hih:=ih (hH hm)
   have hsum:(∑ s:Fin (m+1),∫ r in O x ⟨s.1,eC (le_trans s.2.le hm)⟩..
    O x ⟨s.1+1,eC (le_trans s.2 hm)⟩,h r) =
    (∑ s:Fin m,∫ r in O x ⟨s.1,eC (le_trans s.2.le (hH hm))⟩..
     O x ⟨s.1+1,eC (le_trans s.2 (hH hm))⟩,h r) +
    ∫ r in O x ⟨m,eC (hH hm)⟩..
     O x ⟨m+1,eC hm⟩,h r:=iG _
   rw[hsum,← hih,dy (hint _ _) (hint _ _)]
 have hc2g:=hchain (2*g) le_rfl
 have hbl:O x ⟨2*g,eV _⟩=0:=az x
 rw[hbl] at hc2g
 have h1:=(dy (hint (-R) 0) (hint 0 R)).symm
 have h2:=(dy
  (hint (-R) (O x 0)) (hint (O x 0) 0)).symm
 rw[h1,h2];congr 2
lemma bH {g:ℕ} {x:Fin (2*g)→ℝ}
 (hx:ad x) (i:Fin g) :
 dm x i=1/2:=by
 let ω:ℂ→ℂ:=fun z=>am x i z/aQ x z
 have hω_diff:∀ z:ℂ,0<z.im→DifferentiableAt ℂ ω z:=fun z hz =>(ap x i z).div
  (ar x fun _=>al hz _) (aF x z)
 have hFc:ContinuousOn (am x i) {z:ℂ | 0≤z.im}:=(continuous_iff_continuousAt.2
  fun z=>(ap x i z).continuousAt).continuousOn
 obtain⟨R0,C,hR0,hC,hdec⟩:=bI x i
 let R1:ℝ:=max R0 (-O x 0+1)
 have jV:∀ R:ℝ,R1≤R → |(-1/2:ℝ)+ac x R i| ≤ 6*C*R^(-(1/2:ℝ)):=by
  intro R hR
  have hRR0:R0≤R:=le_trans (le_max_left _ _) hR
  have hRp:0 < R:=lt_of_lt_of_le zero_lt_one (le_trans hR0 hRR0)
  have hRx0 : -O x 0 < R:=by linarith [le_max_right R0 (-O x 0+1)]
  have hbot:∀ ε∈ey (0:ℝ) 1,‖∫ r in (-R)..R,ω ((r:ℂ)+I*(ε:ℂ))‖≤6*C*R^(-(1/2:ℝ)):=by
   intro ε hε
   have hεR:ε≤R:=le_trans hε.2.le (le_trans hR0 hRR0)
   have hrc:=bZ hε.1 hεR hω_diff (x₁ := -R) (x₂:=R)
   have heq:(∫ r in (-R)..R,ω ((r:ℂ)+I*(ε:ℂ))) =(∫ r in (-R)..R,ω ((r:ℂ)+I*(R:ℂ))) -
    I*(∫ t in ε..R,ω ((R:ℂ)+I*(t:ℂ))) +
    I*(∫ t in ε..R,ω (((-R:ℝ):ℂ)+I*(t:ℂ))):=by
    linear_combination hrc
   have hpt:∀ z:ℂ,R≤‖z‖→‖ω z‖≤C*R^(-(3/2:ℝ)):=fun z hz =>le_trans (hdec z (le_trans hRR0 hz)) (mul_le_mul_of_nonneg_left
    (dZ hRp hz (by norm_num)) hC.le)
   have htop:‖∫ r in (-R)..R,ω ((r:ℂ)+I*(R:ℂ))‖ ≤C*R^(-(3/2:ℝ))*(2*R):=by
    have hn:=dz (a := -R) (b:=R)
     (C:=C*R^(-(3/2:ℝ))) (f:=fun r=>ω ((r:ℂ)+I*(R:ℂ)))
     fun r _=>hpt ((r:ℂ)+I*(R:ℂ)) (by
      have h1:=eb ((r:ℂ)+I*(R:ℂ))
      simp only[eR,dM,eY,e7,ff,dT,zero_mul,one_mul,zero_add] at h1
      exact(le_abs_self R).trans h1)
    have hlen : |R - -R| = 2*R:=by
     rw[sub_neg_eq_add,abs_of_pos (by linarith),two_mul]
    rwa[hlen] at hn
   have kf:∀ sgn:ℝ,|sgn| = R →‖∫ t in ε..R,ω ((sgn:ℂ)+I*(t:ℂ))‖ ≤C*R^(-(3/2:ℝ))*(2*R):=fun sgn hsgn=>by
    refine le_trans (dz fun t _ =>hpt ((sgn:ℂ)+I*(t:ℂ)) (by
     have hre : |(((sgn:ℂ)+I*(t:ℂ))).re| = R:=by simp[hsgn]
     rw[← hre];exact ea _))
     (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hsub:0≤R - ε:=sub_nonneg.2 hεR
    have heps:0<ε:=hε.1
    rw[abs_of_nonneg hsub];linarith
   have h2R:C*R^(-(3/2:ℝ))*(2*R)=2*C*R^(-(1/2:ℝ)):=by
    have hrp:R^(-(3/2:ℝ))*R=R^(-(1/2:ℝ)):=by
     conv_lhs=>arg 2;rw[← hX R]
     rw[← fh hRp];norm_num
    calc C*R^(-(3/2:ℝ))*(2*R)=2*C*(R^(-(3/2:ℝ))*R):=by ring
     _ = _:=by rw[hrp]
   rw[heq]
   have hn:‖(∫ r in (-R)..R,ω ((r:ℂ)+I*(R:ℂ))) -
    I*(∫ t in ε..R,ω ((R:ℂ)+I*(t:ℂ))) +
    I*(∫ t in ε..R,ω (((-R:ℝ):ℂ)+I*(t:ℂ)))‖ ≤
    ‖∫ r in (-R)..R,ω ((r:ℂ)+I*(R:ℂ))‖ +‖∫ t in ε..R,ω ((R:ℂ)+I*(t:ℂ))‖ +
     ‖∫ t in ε..R,ω (((-R:ℝ):ℂ)+I*(t:ℂ))‖:=by
    refine le_trans (norm_add_le _ _) ?_
    rw[norm_mul,eF,one_mul]
    refine add_le_add (le_trans (norm_sub_le _ _) ?_) le_rfl
    rw[norm_mul,eF,one_mul]
   have hsR1:=kf R (abs_of_pos hRp)
   have hsR2:=kf (-R) (by rw[abs_neg,abs_of_pos hRp])
   linarith
  have ht_c:=(((bk hx hRx0 hFc).add
   (tendsto_finsetSum dO fun s _ =>bi hx s hFc)).add
   (bj hx hRp.le hFc)).congr'
   (Filter.Eventually.mono self_mem_nhdsWithin fun ε (hε:0<ε)=>(bO x R (continuous_iff_continuousAt.2 fun r =>(hω_diff _ (by simp[hε])).continuousAt.comp
    (Continuous.continuousAt (by fun_prop)))).symm)
  have hre_neg:((I^(2*g+1))⁻¹ *∫ t in (0:ℝ)..Real.sqrt (O x 0+R),am x i ((O x 0 - t^2:ℝ):ℂ) *((2/√(∏ s:Fin (2*g), |O x 0 - t^2 - O x s.succ|):ℝ):ℂ)).re=0:=by
   rw[bu g]
   simp_rw [aW,← d2,dU]
   exact a0 g _
  have hre_pos:(∫ u in (0:ℝ)..Real.arctan (√R),am x i ((dJ u^2:ℝ):ℂ) *(((2*(1+dJ u^2)) /√(∏ k:Fin (2*g),(dJ u^2 - x k)):ℝ):ℂ)).re =ac x R i:=by
   simp_rw [aW,← d2,← mul_div_assoc,dU,dT];rfl
  have j7:(∑ s:Fin (2*g),(I^(2*g - s.1))⁻¹ *∫ φ in (0:ℝ)..Real.pi,am x i (aw x s φ:ℂ)/(aI x s φ:ℂ)).re = -1/2:=by
   rw[iy]
   let si:Fin (2*g):=⟨2*i.1,dC i.2 ek⟩
   have kg:∀ s:Fin (2*g),((I^(2*g - s.1))⁻¹ *∫ φ in (0:ℝ)..Real.pi,am x i (aw x s φ:ℂ)/(aI x s φ:ℂ)).re =if s=si then (-1/2 : ℝ) else 0:=by
    intro s
    simp_rw [aW,← e9,dU]
    rcases jf s.1 with ⟨m,hm | hm⟩
    · let mf:Fin g:=⟨m,by have := s.2;omega⟩
      have hse:s=⟨2*mf.1,dC mf.2 ek⟩:=eK hm
      obtain⟨hpt,hwt⟩:=cC x mf
      rw[show 2*g - s.1=2*(g - m) by omega,bx,← d2,dT,hse,hpt,hwt]
      have hap:=bs hx i mf
      have hpow:(-1:ℝ)^(g - m) = -((-1:ℝ)^(g - mf.1+1)):=by
       simp only[mf,pow_succ];ring
      rw[hpow]
      by_cases hmi : mf=i
      · rw[if_pos hmi] at hap
        have hssi:(⟨2*mf.1,dC mf.2 ek⟩ :
         Fin (2*g))=si:=by ext;simp[si,hmi]
        rw[if_pos hssi];linarith
      · rw[if_neg hmi] at hap
        rw[if_neg (fun h=>hmi (eK (by
         have := congrArg ia h;simp[mf,si] at this;omega)))];linarith
    · rw[show 2*g - s.1=2*(g - 1 - m)+1 by have := s.2;omega,bu,if_neg (fun h=>by have := congrArg ia h;simp[si] at this;omega)]
      exact a0 _ _
   simp_rw [kg];simp only[gd,dx,↓reduceIte]
  have hlim:=continuous_abs.continuousAt.tendsto.comp
   (Complex.continuous_re.continuousAt.tendsto.comp ht_c)
  have hlim':Tendsto
   (fun ε:ℝ => |(∫ r in (-R)..R,ω ((r:ℂ)+I*(ε:ℂ))).re|)
   (𝓝[>] 0) (𝓝 |-1/2+ac x R i|):=by
   refine hlim.trans (le_of_eq ?_)
   congr 1;congr 1
   rw[f4,f4,hre_neg,j7,hre_pos];ring
  refine le_of_tendsto hlim' ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one:(0:ℝ)<1)] with ε hε
  exact le_trans (ea _) (hbot ε hε)
 have jA:Tendsto (fun R:ℝ=>ac x R i) atTop (𝓝 (1/2)):=by
  rw[tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) ?_
   (by
    have h0:=(tendsto_rpow_neg_atTop (by norm_num:(0:ℝ)<1/2)).const_mul (6*C)
    rwa[mul_zero] at h0)
  filter_upwards [eventually_ge_atTop R1] with R hR
  rw[dF,show ac x R i - 1/2 =
   -1/2+ac x R i by ring]
  exact jV R hR
 let f:ℝ→ℝ:=fun u =>dk x i (dJ u^2)*(2*(1+dJ u^2)) /√(∏ k:Fin (2*g),(dJ u^2 - x k))
 have jn:ContinuousOn f (iS (0:ℝ) (π/2)):=fun u hu=>by
  have kI:0<dX u :=fi ⟨by linarith [ec,hu.1],hu.2⟩
  have htc:ContinuousAt dJ u:=bG kI.ne'
  have hpc:Continuous (dk x i):=by unfold dk;fun_prop
  have kD:0<√(∏ k:Fin (2*g),(dJ u^2 - x k)):=Real.sqrt_pos.2 (ee fun k _=>by linarith [hx.2 k,sq_nonneg (dJ u)])
  exact(((hpc.continuousAt.comp (htc.pow 2)).mul
   (continuousAt_const.mul (continuousAt_const.add (htc.pow 2)))).div
   (ContinuousAt.comp Real.continuous_sqrt.continuousAt
    ((continuous_finsetProd dO fun k _ =>continuous_id.sub (continuous_const (y:=x k))).continuousAt.comp (htc.pow 2)))
   kD.ne').continuousWithinAt
 have hf_nn:∀ u∈iS (0:ℝ) (π/2),0≤f u:=fun u _ =>div_nonneg (mul_nonneg ((bd hx i).1 _ (sq_nonneg _)).le
  (by positivity)) (es _)
 have hf_bdd:∃ Bf:ℝ,0<Bf∧∀ u∈iS (0:ℝ) (π/2),‖f u‖≤Bf:=by
  let cmin:ℝ := √(∏ k:Fin (2*g),(-x k))
  have hcmin:0 < cmin:=Real.sqrt_pos.2 (ee fun k _=>neg_pos.2 (hx.2 k))
  let Cq:ℝ:=1+∑ k:Fin g,|(dj x)⁻¹ k i|
  refine⟨4*Cq/cmin+4*Cq,by positivity,fun u hu => ?_⟩
  rw[dL (hf_nn u hu)]
  let w:=dJ u^2
  have hw0:0≤w:=sq_nonneg _
  have hqp:0<dk x i w:=(bd hx i).1 w hw0
  rcases le_or_gt w 1 with hw1 | hw1
  · have hq:dk x i w≤Cq:=by
     refine(le_abs_self _).trans ((g3 _ _).trans ?_)
     have hs:(∑ k:Fin g,|(dj x)⁻¹ k i*w^k.1|) ≤∑ k:Fin g,|(dj x)⁻¹ k i| := eh fun k _=>by
      rw[abs_mul,abs_of_nonneg (pow_nonneg hw0 _)]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hw0 hw1)
     linarith
    have hden:cmin≤√(∏ k:Fin (2*g),(w - x k)):=d5 (e4 (fun k _=>(neg_pos.2 (hx.2 k)).le)
     fun k _=>by have := hx.2 k;linarith)
    have jy:dk x i w*(2*(1+w))≤4*Cq:=by
     have hw2:2*(1+w)≤4:=by linarith
     have hq0:0≤Cq:=by positivity
     nlinarith
    have h4:0≤4*Cq:=by positivity
    exact(div_le_div₀ h4 jy hcmin hden).trans (le_add_of_nonneg_right h4)
  · have hge:1≤g:=by have := i.2;omega
    have hq:dk x i w≤Cq*w^(g - 1):=by
     refine(le_abs_self _).trans ((g3 _ _).trans ?_)
     have hs:(∑ k:Fin g,|(dj x)⁻¹ k i*w^k.1|) ≤(∑ k:Fin g,|(dj x)⁻¹ k i|)*w^(g - 1):=by
      rw[ez];refine eh fun k _ => ?_
      rw[abs_mul,abs_of_nonneg (pow_nonneg hw0 _)]
      exact mul_le_mul_of_nonneg_left
       (pow_le_pow_right₀ hw1.le (by have := k.2;omega)) (abs_nonneg _)
     nlinarith [pow_nonneg hw0 (g - 1)]
    have hnum:dk x i w*(2*(1+w))≤4*Cq*w^g:=by
     have hwg:w^(g - 1)*w=w^g:=by
      rw[← pow_succ,show g - 1+1=g by omega]
     calc dk x i w*(2*(1+w))
      ≤ (Cq*w^(g - 1))*(4*w):=mul_le_mul hq (by linarith) (by positivity) (by positivity)
      _ = 4 * Cq * (w ^ (g - 1) * w):=by ring
      _ = 4 * Cq * w ^ g:=by rw[hwg]
    have hden:w^g≤√(∏ k:Fin (2*g),(w - x k)):=by
     rw[← ex (pow_nonneg hw0 g),← pow_mul,mul_comm g 2]
     refine d5 ?_
     rw[show w^(2*g)=∏ _k:Fin (2*g),w by rw[fj,fV]]
     exact e4 (fun _ _=>hw0) fun k _=>by have := hx.2 k;linarith
    have hwgp:0<w^g:=pow_pos (by linarith) g
    have h4c:0≤4*Cq/cmin:=by positivity
    calc dk x i w*(2*(1+w))/√(∏ k:Fin (2*g),(w - x k))
     ≤ 4*Cq*w^g/w^g:=div_le_div₀ (by positivity) hnum hwgp hden
     _ = 4 * Cq:=mul_div_cancel_right₀ _ hwgp.ne'
     _ ≤ 4 * Cq/cmin + 4 * Cq:=by linarith
 obtain⟨Bf,_,hfB⟩:=hf_bdd
 have hf_ioc:IntegrableOn f (h8 (0:ℝ) (π/2)):=(integrableOn_Ioc_iff_integrableOn_Ioo (f:=f)).2
  ((integrableOn_const (C:=Bf) (hs:=measure_Ioo_lt_top.ne)).mono'
   ((jn.mono Set.Ioo_subset_Ico_self).aestronglyMeasurable measurableSet_Ioo)
   (by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact hfB u ⟨hu.1.le,hu.2⟩))
 have ht_int:Tendsto (fun b:ℝ=>∫ u in (0:ℝ)..b,f u)
  (nhdsWithin (π/2) (Set.Iio (π/2))) (𝓝 (dm x i)):=by
  rw[tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_
   (by
    have hc:Continuous (fun b:ℝ=>Bf * |π/2 - b|):=by fun_prop
    have ht:Tendsto (fun b:ℝ=>Bf * |π/2 - b|)
     (nhdsWithin (π/2) (Set.Iio (π/2)))
     (𝓝 (Bf * |π/2 - π/2|)):=
     hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa using ht)
  filter_upwards [Ioo_mem_nhdsLT (half_pos ec)] with b hb
  have hi1:IntervalIntegrable f volume 0 b :=(intervalIntegrable_iff_integrableOn_Ioc_of_le hb.1.le).2
   (hf_ioc.mono_set (Set.Ioc_subset_Ioc_right hb.2.le))
  have hi2:IntervalIntegrable f volume b (π/2):=(intervalIntegrable_iff_integrableOn_Ioc_of_le hb.2.le).2
   (hf_ioc.mono_set (Set.Ioc_subset_Ioc_left hb.1.le))
  have hadd:(∫ u in (0:ℝ)..b,f u)+(∫ u in b..(π/2),f u) =dm x i:=dy hi1 hi2
  rw[show (∫ u in (0:ℝ)..b,f u) - dm x i =
   -(∫ u in b..(π/2),f u) by linarith,norm_neg]
  have hne:∀ᵐ u:ℝ ∂volume,u≠π/2:=by rw[ae_iff];simp
  rw[norm_norm];refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
  filter_upwards [hne] with u hune hu
  rw[ev hb.2.le] at hu
  exact hfB u ⟨(lt_trans hb.1 hu.1).le,lt_of_le_of_ne hu.2 hune⟩
 have ht_Rb:Tendsto (fun R:ℝ=>ej (√R)) atTop
  (nhdsWithin (π/2) (Set.Iio (π/2))):=
  Real.tendsto_arctan_atTop.comp (Filter.tendsto_atTop_atTop.2 fun y =>⟨max y 0^2,fun R hR=>le_trans (le_max_left y 0)
   (by rw[← ex (le_max_right y 0)];exact d5 hR)⟩)
 exact tendsto_nhds_unique (ht_int.comp ht_Rb) jA
lemma cc {g:ℕ} {x:Fin (2*g)→ℝ}
 (hx:ad x) {z0:ℝ} (hz0:0<z0) (i:Fin g) :
 0<ac x z0 i∧ac x z0 i<1/2:=by
 let f:ℝ→ℝ:=fun u =>dk x i (dJ u^2)*(2*(1+dJ u^2)) /√(∏ k:Fin (2*g),(dJ u^2 - x k))
 have jD:∀ u∈iS (0:ℝ) (π/2),0<f u:=fun u _ =>div_pos (mul_pos ((bd hx i).1 _ (sq_nonneg _)) (by positivity))
  (Real.sqrt_pos.2 (ee fun k _=>by linarith [hx.2 k,sq_nonneg (dJ u)]))
 have jn:∀ b:ℝ,b<π/2→ContinuousOn f (d3 0 b):=fun b hb u hu=>by
  have kI:0<dX u :=fi ⟨by linarith [ec,hu.1],lt_of_le_of_lt hu.2 hb⟩
  have htc:ContinuousAt dJ u:=bG kI.ne'
  have hpc:Continuous (dk x i):=by unfold dk;fun_prop
  have kD:0<√(∏ k:Fin (2*g),(dJ u^2 - x k)):=Real.sqrt_pos.2 (ee fun k _=>by linarith [hx.2 k,sq_nonneg (dJ u)])
  exact(((hpc.continuousAt.comp (htc.pow 2)).mul
   (continuousAt_const.mul (continuousAt_const.add (htc.pow 2)))).div
   (ContinuousAt.comp Real.continuous_sqrt.continuousAt
    ((continuous_finsetProd dO fun k _ =>continuous_id.sub (continuous_const (y:=x k))).continuousAt.comp (htc.pow 2)))
   kD.ne').continuousWithinAt
 let b₀:=ej (√z0)
 have hb0:0<b₀:=Real.arctan_pos.2 (Real.sqrt_pos.2 hz0)
 have jG:b₀<π/2:=f9 _
 have hpos:0<ac x z0 i :=eL hb0 (jn b₀ jG)
  (fun u hu=>(jD u ⟨hu.1.le,lt_of_le_of_lt hu.2 jG⟩).le)
  ⟨0,⟨le_rfl,hb0.le⟩,jD 0 ⟨le_rfl,half_pos ec⟩⟩
 let b₁:=ej (√(z0+1))
 have hb01:b₀<b₁:=Real.arctan_strictMono (i5 hz0.le (by linarith))
 have jL:b₁<π/2:=f9 _
 have kF:0<∫ u in b₀..b₁,f u :=eL hb01
  ((jn b₁ jL).mono (Set.Icc_subset_Icc_left hb0.le))
  (fun u hu=>(jD u ⟨(lt_trans hb0 hu.1).le,lt_of_le_of_lt hu.2 jL⟩).le)
  ⟨b₀,⟨le_rfl,hb01.le⟩,jD b₀ ⟨hb0.le,jG⟩⟩
 have hadd:ac x z0 i+(∫ u in b₀..b₁,f u) =ac x (z0+1) i :=dy
  ((jn b₀ jG).intervalIntegrable_of_Icc hb0.le)
  (((jn b₁ jL).mono (Set.Icc_subset_Icc_left hb0.le)).intervalIntegrable_of_Icc
   hb01.le)
 have hle:ac x (z0+1) i≤1/2:=by
  rw[← bH hx i]
  unfold ac dm
  rw[dR (lt_trans hb0 hb01).le,dR (half_pos ec).le]
  refine MeasureTheory.setIntegral_mono_set ?_ ?_
   (Eventually.of_forall fun u (hu:u∈h8 0 b₁)=>⟨hu.1,hu.2.trans jL.le⟩)
  · by_contra hni
    have hz:=iH (f:=f) (μ:=volume.restrict
     (h8 0 (π/2))) hni
    have kl:=bH hx i
    unfold dm at kl
    rw[dR (half_pos ec).le] at kl
    linarith
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact div_nonneg (mul_nonneg
     ((bd hx i).1 _ (sq_nonneg _)).le (by positivity))
     (es _)
 exact⟨hpos,by linarith⟩
noncomputable def Z {g:ℕ} (x:Fin (2*g)→ℝ) (z:ℂ) (i:Fin g):ℂ :=(1/2:ℂ) - I *∫ t:ℝ in fc (0:ℝ),am x i (z+I*(t:ℂ))/aQ x (z+I*(t:ℂ))
lemma bt {g:ℕ} {x:Fin (2*g)→ℝ}
 (hx:ad x) (i:Fin g) :
 ∃ bound:ℝ→ℝ,IntegrableOn bound (fc (0:ℝ)) ∧∀ z:ℂ,0≤z.im→∀ t:ℝ,0<t →‖am x i (z+I*(t:ℂ)) /
  aQ x (z+I*(t:ℂ))‖≤bound t:=by
 obtain⟨R0,C,hR0,hC,hdec⟩:=bI x i
 have hbm:=ax hx
 let δ:ℝ :=if hg : 0 < g then
  (dO:Finset (Fin (2*g))).inf' ⟨⟨0,by omega⟩,dx _⟩
   fun s=>(O x s.succ - O x s.castSucc)/2
  else 1
 have hδ:0<δ:=by
  by_cases hg : 0 < g
  · have hde:δ=(dO:Finset (Fin (2*g))).inf'
     ⟨⟨0,by omega⟩,dx _⟩
     fun s=>(O x s.succ - O x s.castSucc)/2:=dif_pos hg
    rw[hde]
    exact(gg _).2 fun s _=>half_pos (sub_pos.2 (hbm eQ))
  · simp[δ,hg]
 have hsep:∀ s₁ s₂:Fin (2*g+1),s₁≠s₂ →2*δ ≤ |O x s₁ - O x s₂| := by
  intro s₁ s₂ hne
  have hlt_or:s₁<s₂∨s₂<s₁:=lt_or_gt_of_ne hne
  have haux:∀ a b:Fin (2*g+1),a<b→2*δ ≤ |O x a - O x b| := by
   intro a b hab
   have hg:0 < g:=by omega
   let sf:Fin (2*g):=⟨a.1,by omega⟩
   have hdle:δ≤(O x sf.succ - O x sf.castSucc)/2:=by
    have hde:δ=(dO:Finset (Fin (2*g))).inf'
     ⟨⟨0,by omega⟩,dx _⟩
     fun s=>(O x s.succ - O x s.castSucc)/2:=dif_pos hg
    rw[hde];exact gz _ (dx sf)
   have hs2:O x sf.succ≤O x b:=hbm.monotone (eO hab)
   have hs1:O x a=O x sf.castSucc:=rfl
   rw[abs_of_neg (sub_neg.2 (hbm hab)),neg_sub,hs1];linarith
  rcases hlt_or with h | h
  · exact haux s₁ s₂ h
  · rw[abs_sub_comm];exact haux s₂ s₁ h
 let Mnum:ℝ:=(1+∑ k:Fin g,|(dj x)⁻¹ k i|)*(R0+1)^g
 let cden:ℝ:=δ^g
 have hcden:0 < cden:=pow_pos hδ g
 let C1:ℝ:=max (Mnum/cden) C
 let bound:ℝ→ℝ:=fun t =>if t ≤ R0 then C1*t^(-(1/2 : ℝ)) else C*t^(-(3/2 : ℝ))
 have jr:IntegrableOn bound (fc (0:ℝ)):=by
  rw[← gc (by linarith:(0:ℝ)≤R0)]
  refine IntegrableOn.union ?_ ?_
  · have h1:IntegrableOn (fun t:ℝ=>C1*t^(-(1/2:ℝ))) (h8 0 R0):=((intervalIntegral.intervalIntegrable_rpow'
     (by norm_num:(-1:ℝ) < -(1/2))).1).const_mul C1
    exact IntegrableOn.congr_fun h1 (fun t ht=>by simp[bound,ht.2]) measurableSet_Ioc
  · have h2:IntegrableOn (fun t:ℝ=>C*t^(-(3/2:ℝ))) (fc R0):=(integrableOn_Ioi_rpow_of_lt (by norm_num : -(3/2:ℝ) < -1)
     (by linarith:(0:ℝ)<R0)).const_mul C
    exact IntegrableOn.congr_fun h2
     (fun t (ht:R0<t)=>by simp[bound,not_le.2 ht]) measurableSet_Ioi
 refine⟨bound,jr,fun z hzim t ht => ?_⟩
 let w:ℂ:=z+I*(t:ℂ)
 have hnw:t≤‖w‖:=by
  calc t≤z.im+t:=by linarith
   _ = |w.im| := by simp[w,abs_of_pos (by linarith:0<z.im + t)]
   _ ≤ ‖w‖:=eb w
 by_cases htR : t ≤ R0
 · simp only[bound,htR,↓reduceIte]
   by_cases hwn : R0 ≤ ‖w‖
   · calc ‖am x i w/aQ x w‖
      ≤ C*‖w‖^(-(3/2:ℝ)):=hdec w hwn
      _ ≤ C * R0 ^ (-(3/2:ℝ)):=mul_le_mul_of_nonneg_left
       (dZ (by linarith) hwn (by norm_num)) hC.le
      _ ≤ C * R0 ^ (-(1/2:ℝ)):=mul_le_mul_of_nonneg_left
       (gv hR0 (by norm_num)) hC.le
      _ ≤ C * t ^ (-(1/2:ℝ)):=mul_le_mul_of_nonneg_left
       (dZ ht htR (by norm_num)) hC.le
      _ ≤ C1 * t ^ (-(1/2:ℝ)):=mul_le_mul_of_nonneg_right (le_max_right _ _) (fT ht.le _)
   · have hwlt:‖w‖ < R0:=not_le.1 hwn
     have hne:∀ s:Fin (2*g+1),w≠(O x s:ℂ):=fun s hs=>by
      have := congrArg eP hs;simp[w] at this;linarith
     have hs0_ex:∃ s0:Fin (2*g+1),∀ s:Fin (2*g+1),s≠s0 →δ≤‖w - (O x s:ℂ)‖:=by
      by_cases hex : ∃ s0 : Fin (2*g+1),|z.re - O x s0| < δ
      · obtain⟨s0,hs₀⟩:=hex
        refine⟨s0,fun s hne0=>le_trans
         (not_lt.1 fun(hlt : |z.re - O x s| < δ)=>hne0 ?_) ?_⟩
        · by_contra h12
          have htri:=abs_sub (z.re - O x s0) (z.re - O x s)
          rw[show (z.re - O x s0) - (z.re - O x s) =
           O x s - O x s0 by ring] at htri
          linarith [hsep s s0 h12]
        · simpa[w] using ea (w - (O x s:ℂ))
      · exact⟨0,fun s _=>le_trans (not_lt.1 fun hlt=>hex ⟨s,hlt⟩)
         (by simpa[w] using ea (w - (O x s:ℂ)))⟩
     obtain⟨s0,hs₀⟩:=hs0_ex
     have hY_lb:t^(1/2:ℝ)*cden≤‖aQ x w‖:=by
      unfold aQ
      rw[norm_prod,← fC _ _ (dx s0)]
      refine mul_le_mul ?_ ?_ (by positivity) (norm_nonneg _)
      · rw[b7 (hne s0),← d9]
        refine d5 (le_trans (show t≤z.im+t by linarith) ?_)
        have him : |(w - (O x s0:ℂ)).im| = z.im+t:=by
         simp[w,abs_of_pos (by linarith:0<z.im+t)]
        rw[← him];exact eb _
      · have hce:cden=∏ _s∈Finset.univ.erase s0,√δ:=by
         rw[fj,Finset.card_erase_of_mem (dx s0),
          fV,show 2*g+1 - 1=2*g by omega,
          pow_mul,eD hδ.le]
        rw[hce]
        exact e4 (fun _ _=>es _) fun s hs=>by
         rw[b7 (hne s)]
         exact d5 (hs₀ s (Finset.mem_erase.1 hs).1)
     have jy:‖am x i w‖≤Mnum:=by
      unfold am
      refine le_trans (norm_sum_le _ _) (le_trans (b:=∑ k:Fin g, |(dj x)⁻¹ k i| * (R0+1)^g) (eh fun k _ => ?_) ?_)
      · rw[norm_mul,dN,dF,norm_pow]
        exact mul_le_mul_of_nonneg_left
         (le_trans (pow_le_pow_left₀ (norm_nonneg w) (by linarith:‖w‖≤R0+1) k.1)
          (pow_le_pow_right₀ (by linarith) k.2.le)) (abs_nonneg _)
      · rw[← ez]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
     rw[norm_div]
     calc ‖am x i w‖/‖aQ x w‖
      ≤ Mnum/(t^(1/2:ℝ)*cden):=div_le_div₀ (by positivity) jy (by positivity) hY_lb
      _ = (Mnum/cden) * t ^ (-(1/2:ℝ)):=by
       rw[f0 ht.le];field_simp [hcden.ne']
      _ ≤ C1 * t ^ (-(1/2:ℝ)):=mul_le_mul_of_nonneg_right (le_max_left _ _) (fT ht.le _)
 · simp only[bound,htR,↓reduceIte]
   have hgt:R0 < t:=not_le.1 htR
   exact le_trans (hdec w (le_trans hgt.le hnw))
    (mul_le_mul_of_nonneg_left
     (dZ (by linarith) hnw (by norm_num)) hC.le)
lemma aL {g:ℕ} {x:Fin (2*g)→ℝ}
 (hx:ad x) (i:Fin g) :
 ContinuousOn (fun z:ℂ=>Z x z i) {z:ℂ | 0≤z.im}:=by
 obtain⟨bound,jr,hbd⟩:=bt hx i
 unfold Z
 refine continuousOn_const.sub (continuousOn_const.mul
  (g5 (bound:=bound) ?_ ?_ jr ?_))
 · intro z (hz:0≤z.im)
   refine(ContinuousOn.aestronglyMeasurable (fun t (ht:0<t)=> ?_) measurableSet_Ioi)
   have him:0<(z+I*(t:ℂ)).im:=by simp;linarith
   have he:Continuous (fun u:ℝ=>z+I*(u:ℂ)):=by fun_prop
   have hg_ca:ContinuousAt (fun w=>am x i w/aQ x w)
    (z+I*(t:ℂ)):=((ap x i _).div
    (ar x fun _=>al him _)
    (aF x _)).continuousAt
   exact(ContinuousAt.comp (f:=fun u:ℝ=>z+I*(u:ℂ))
    hg_ca he.continuousAt).continuousWithinAt
 · intro z hz
   filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
   exact hbd z hz t ht
 · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht:0<t) z (hz:0≤z.im)
   have him:0<(z+I*(t:ℂ)).im:=by simp;linarith
   have he:Continuous (fun w:ℂ=>w+I*(t:ℂ)):=by fun_prop
   have hg_ca:ContinuousAt (fun w=>am x i w/aQ x w)
    (z+I*(t:ℂ)):=((ap x i _).div
    (ar x fun _=>al him _)
    (aF x _)).continuousAt
   exact(ContinuousAt.comp (f:=fun w:ℂ=>w+I*(t:ℂ))
    hg_ca he.continuousAt).continuousWithinAt
lemma bU {g:ℕ} (x:Fin (2*g)→ℝ) (i:Fin g) :
 ∃ (R0 C_u:ℝ),1≤R0∧0<C_u∧∀ z:ℂ,0≤z.im→R0≤‖z‖ →
  ‖Z x z i - (1/2:ℂ)‖≤C_u*‖z‖^(-(1/2:ℝ)):=by
 obtain⟨R0,C,hR0,hC,hdec⟩:=bI x i
 refine⟨R0,3*C,hR0,by positivity,fun z hzim hz => ?_⟩
 have hzp:0<‖z‖:=lt_of_lt_of_le zero_lt_one (le_trans hR0 hz)
 let gbd:ℝ→ℝ:=fun t =>if t ≤ ‖z‖ then C*‖z‖^(-(3/2 : ℝ)) else C*t^(-(3/2 : ℝ))
 have hpt:∀ t:ℝ,0<t →‖am x i (z+I*(t:ℂ))/aQ x (z+I*(t:ℂ))‖≤gbd t:=by
  intro t ht
  have hge1:‖z‖≤‖z+I*(t:ℂ)‖:=by
   rw[← ex (norm_nonneg z),← ex (norm_nonneg (z+I*(t:ℂ)))]
   refine d5 ?_
   rw[fo,fo,eu,eu]
   simp;nlinarith
  have hge2:t≤‖z+I*(t:ℂ)‖ :=
   le_trans (show t≤z.im+t by linarith)
    (by
     simpa[abs_of_pos (by linarith:0<z.im+t)] using
     eb (z+I*(t:ℂ)))
  by_cases htz : t ≤ ‖z‖
  · simp only[gbd,htz,↓reduceIte]
    exact le_trans (hdec _ (le_trans hz hge1)) (mul_le_mul_of_nonneg_left
     (dZ hzp hge1 (by norm_num)) hC.le)
  · simp only[gbd,htz,↓reduceIte]
    exact le_trans (hdec _ (le_trans hz hge1)) (mul_le_mul_of_nonneg_left
     (dZ ht hge2 (by norm_num)) hC.le)
 have j8:fc (0:ℝ)=h8 0 ‖z‖∪fc ‖z‖ :=(gc hzp.le).symm
 have jM:IntegrableOn gbd (fc 0):=by
  rw[j8]
  have h1:IntegrableOn (fun _:ℝ=>C*‖z‖^(-(3/2:ℝ))) (h8 0 ‖z‖):=integrableOn_const (hs:=measure_Ioc_lt_top.ne)
  have h2:IntegrableOn (fun t:ℝ=>C*t^(-(3/2:ℝ))) (fc ‖z‖):=(integrableOn_Ioi_rpow_of_lt (by norm_num : -(3/2:ℝ) < -1) hzp).const_mul C
  exact IntegrableOn.union
   (IntegrableOn.congr_fun h1 (fun t ht=>by simp[gbd,ht.2]) measurableSet_Ioc)
   (IntegrableOn.congr_fun h2
    (fun t (ht:‖z‖<t)=>by simp[gbd,not_le.2 ht]) measurableSet_Ioi)
 have hg_val:(∫ t in fc (0:ℝ),gbd t)=3*C*‖z‖^(-(1/2:ℝ)):=by
  rw[j8,ir Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
   (jM.mono_set (by rw[j8];exact Set.subset_union_left))
   (jM.mono_set (by rw[j8];exact Set.subset_union_right))]
  have hi1:(∫ t in h8 0 ‖z‖,gbd t)=C*‖z‖^(-(1/2:ℝ)):=by
   rw[hJ measurableSet_Ioc
    (fun t ht=>show gbd t=C*‖z‖^(-(3/2:ℝ)) by simp[gbd,ht.2] :
     Set.EqOn gbd _ _),
    ← dR hzp.le,fx,sub_zero,
    smul_eq_mul,mul_comm ‖z‖,mul_assoc]
   congr 1
   rw[show -(1/2:ℝ) = -(3/2:ℝ)+1 by norm_num,fh hzp,hX]
  have hi2:(∫ t in fc ‖z‖,gbd t)=2*C*‖z‖^(-(1/2:ℝ)):=by
   rw[hJ measurableSet_Ioi
    (fun t (ht:t∈fc ‖z‖)=>
     show gbd t=C*t^(-(3/2:ℝ)) by
      have hlt:‖z‖ < t:=ht;simp[gbd,not_le.2 hlt]:Set.EqOn gbd _ _),
    MeasureTheory.integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num : -(3/2:ℝ) < -1) hzp,
    show -(3/2:ℝ)+1 = -(1/2:ℝ) by norm_num]
   ring
  rw[hi1,hi2];ring
 rw[show Z x z i - (1/2:ℂ) = -I*∫ t in fc (0:ℝ),am x i (z+I*(t:ℂ))/aQ x (z+I*(t:ℂ)) from by
  unfold Z;ring,
  norm_mul,norm_neg,eF,one_mul,← hg_val]
 refine le_trans (MeasureTheory.norm_integral_le_integral_norm _)
  (MeasureTheory.setIntegral_mono_on ?_ jM measurableSet_Ioi fun t ht=>hpt t ht)
 refine(jM.mono' (ContinuousOn.aestronglyMeasurable (fun t (ht:0<t)=> ?_)
  measurableSet_Ioi) ?_).norm
 · have him:0<(z+I*(t:ℂ)).im:=by simp;linarith
   have he:Continuous (fun u:ℝ=>z+I*(u:ℂ)):=by fun_prop
   have hg_ca:ContinuousAt (fun w=>am x i w/aQ x w)
    (z+I*(t:ℂ)):=((ap x i _).div
    (ar x fun _=>al him _)
    (aF x _)).continuousAt
   exact(ContinuousAt.comp (f:=fun u:ℝ=>z+I*(u:ℂ))
    hg_ca he.continuousAt).continuousWithinAt
 · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht;exact hpt t ht
lemma cd {g:ℕ} {x:Fin (2*g)→ℝ}
 (hx:ad x) (i:Fin g) (x₁ x₂:ℝ) {y:ℝ} (hy:0<y) :
 Z x ((x₂:ℂ)+I*(y:ℂ)) i -
  Z x ((x₁:ℂ)+I*(y:ℂ)) i =
  ∫ r in x₁..x₂,am x i ((r:ℂ)+I*(y:ℂ)) /
   aQ x ((r:ℂ)+I*(y:ℂ)):=by
 let ω:ℂ→ℂ:=fun z=>am x i z/aQ x z
 have hω:∀ z:ℂ,0<z.im→DifferentiableAt ℂ ω z:=fun z hz =>(ap x i z).div
  (ar x fun _=>al hz _) (aF x z)
 obtain⟨bound,jr,hbd⟩:=bt hx i
 obtain⟨R0,C,hR0,hC,hdec⟩:=bI x i
 have jS:∀ u:ℝ,Tendsto
  (fun T:ℝ=>∫ t in (0:ℝ)..T,ω (((u:ℂ)+I*(y:ℂ))+I*(t:ℂ)))
  atTop (𝓝 (∫ t in fc (0:ℝ),ω (((u:ℂ)+I*(y:ℂ))+I*(t:ℂ)))):=fun u =>
  MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0
   (jr.mono' (ContinuousOn.aestronglyMeasurable (fun t (ht:0<t)=>by
    have he:Continuous (fun s:ℝ =>((u:ℂ)+I*(y:ℂ))+I*(s:ℂ)):=by fun_prop
    exact(ContinuousAt.comp (g:=ω) (hω _ (by simp;linarith)).continuousAt
     he.continuousAt).continuousWithinAt) measurableSet_Ioi)
    (by
     filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
     exact hbd _ (by simp[hy.le]) t ht)) tendsto_id
 have ht_top:Tendsto
  (fun T:ℝ=>∫ r in x₁..x₂,ω ((r:ℂ)+I*((y+T:ℝ):ℂ)))
  atTop (𝓝 0):=by
  refine squeeze_zero_norm' ?_
   (by
    have h0:=((tendsto_rpow_neg_atTop (by norm_num:(0:ℝ)<3/2)).const_mul
     C).mul_const |x₂ - x₁|
    simp only[mul_zero,zero_mul] at h0;exact h0)
  filter_upwards [eventually_ge_atTop R0] with T hT
  have hTp:0 < T:=lt_of_lt_of_le zero_lt_one (le_trans hR0 hT)
  refine dz fun r _ => ?_
  have hwn:T≤‖(r:ℂ)+I*((y+T:ℝ):ℂ)‖ :=le_trans (by linarith:T≤y+T)
   (by
    simpa[abs_of_pos (by linarith:0<y+T)] using
    eb ((r:ℂ)+I*((y+T:ℝ):ℂ)))
  exact le_trans (hdec _ (le_trans hT hwn))
   (mul_le_mul_of_nonneg_left (dZ hTp hwn (by norm_num))
    hC.le)
 have hrc_T:∀ᶠ T:ℝ in atTop,(∫ r in x₁..x₂,ω ((r:ℂ)+I*(y:ℂ))) =(∫ r in x₁..x₂,ω ((r:ℂ)+I*((y+T:ℝ):ℂ))) -
  I*(∫ t in (0:ℝ)..T,ω (((x₂:ℂ)+I*(y:ℂ))+I*(t:ℂ))) +
  I*(∫ t in (0:ℝ)..T,
   ω (((x₁:ℂ)+I*(y:ℂ))+I*(t:ℂ))):=by
  filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
  have hrc:=bZ hy (by linarith:y≤y+T) hω (x₁:=x₁) (x₂:=x₂)
  have hsh:∀ u:ℝ,(∫ t in (0:ℝ)..T,ω (((u:ℂ)+I*(y:ℂ))+I*(t:ℂ))) =∫ s in y..(y+T),ω ((u:ℂ)+I*(s:ℂ)):=fun u=>by
   have h1:(fun t:ℝ=>ω (((u:ℂ)+I*(y:ℂ))+I*(t:ℂ))) =fun t:ℝ=>ω ((u:ℂ)+I*((t+y:ℝ):ℂ)):=funext fun t=>by congr 1;push_cast;ring
   rw[h1,fJ
    (fun s:ℝ=>ω ((u:ℂ)+I*(s:ℂ))) y,zero_add,add_comm T y]
  rw[hsh x₁,hsh x₂];linear_combination hrc
 have heq:=tendsto_nhds_unique tendsto_const_nhds
  (((ht_top.sub ((jS x₂).const_mul I)).add
   ((jS x₁).const_mul I)).congr' (EventuallyEq.symm hrc_T))
 rw[heq];unfold Z ω;ring
lemma aY {g:ℕ} {x:Fin (2*g)→ℝ}
 (hx:ad x) (i:Fin g) {z:ℂ} (hz:0<z.im) :
 HasDerivAt (fun w:ℂ=>Z x w i) (am x i z/aQ x z) z:=by
 let ω:ℂ→ℂ:=fun w=>am x i w/aQ x w
 have hω:∀ w:ℂ,0<w.im→DifferentiableAt ℂ ω w:=fun w hw =>(ap x i w).div
  (ar x fun _=>al hw _) (aF x w)
 obtain⟨bound,jr,hbd⟩:=bt hx i
 have hvert:∀ x0:ℝ,∀ {y1 y2:ℝ},0<y1→y1≤y2 →Z x ((x0:ℂ)+I*(y2:ℂ)) i -
  Z x ((x0:ℂ)+I*(y1:ℂ)) i =
  I*∫ t in y1..y2,ω ((x0:ℂ)+I*(t:ℂ)):=by
  intro x0 y1 y2 hy1 hy12
  have hi1:IntegrableOn
   (fun t:ℝ=>ω (((x0:ℂ)+I*(y1:ℂ))+I*(t:ℂ)))
   (fc 0):=
   jr.mono' (ContinuousOn.aestronglyMeasurable (fun t (ht:0<t)=>by
    have he:Continuous (fun s:ℝ =>((x0:ℂ)+I*(y1:ℂ))+I*(s:ℂ)):=by fun_prop
    exact(ContinuousAt.comp (g:=ω) (hω _ (by simp;linarith)).continuousAt
     he.continuousAt).continuousWithinAt) measurableSet_Ioi)
    (by
     filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
     exact hbd _ (by simp[hy1.le]) t ht)
  have hd:0≤y2 - y1:=sub_nonneg.2 hy12
  have hsp:(∫ t in fc (0:ℝ),ω (((x0:ℂ)+I*(y1:ℂ))+I*(t:ℂ))) =(∫ s in y1..y2,ω ((x0:ℂ)+I*(s:ℂ))) +(∫ t in fc (0:ℝ),ω (((x0:ℂ)+I*(y2:ℂ))+I*(t:ℂ))):=by
   rw[← gc hd,ir Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hi1.mono_set fun _ h=>h.1)
    (hi1.mono_set fun u (hu:u∈fc (y2 - y1))=>Set.mem_Ioi.2 (lt_of_le_of_lt hd hu)),
    ← dR hd]
   congr 1
   · have heq:(fun t:ℝ =>ω (((x0:ℂ)+I*(y1:ℂ))+I*(t:ℂ))) =fun t:ℝ=>ω ((x0:ℂ)+I*((t+y1:ℝ):ℂ)):=funext fun t=>by congr 1;push_cast;ring
     rw[heq,fJ
      (fun s:ℝ=>ω ((x0:ℂ)+I*(s:ℂ))) y1,zero_add,sub_add_cancel]
   · have hsh:=MeasureTheory.integral_add_right_eq_self
      (μ:=(volume:MeasureTheory.Measure ℝ))
      (fun t:ℝ=>fG (fc (0:ℝ))
       (fun u=>ω (((x0:ℂ)+I*(y2:ℂ))+I*(u:ℂ))) t)
      (-(y2 - y1))
     change _ = ∫ t:ℝ,fG (fc (0:ℝ))
      (fun u=>ω (((x0:ℂ)+I*(y2:ℂ))+I*(u:ℂ))) t at hsh
     rw[fy measurableSet_Ioi] at hsh
     have hlhs:(∫ t in fc (y2 - y1),ω (((x0:ℂ)+I*(y1:ℂ))+I*(t:ℂ))) =∫ t:ℝ,fG (fc (y2 - y1))
      (fun u=>ω (((x0:ℂ)+I*(y1:ℂ))+I*(u:ℂ))) t :=
      (fy measurableSet_Ioi).symm
     rw[gc hd,hlhs,← hsh]
     congr 1;ext t
     by_cases ht : y2 - y1 < t
     · have htp:0<t + -(y2 - y1):=by linarith
       rw[Set.indicator_of_mem (Set.mem_Ioi.2 ht),Set.indicator_of_mem (Set.mem_Ioi.2 htp)]
       congr 1;push_cast;ring
     · have hlt_le:t≤y2 - y1:=not_lt.1 ht
       have htp:t + -(y2 - y1)∉fc (0:ℝ):=fun h=>by
        have hp:0<t + -(y2 - y1):=h;linarith
       rw[Set.indicator_of_notMem (show t∉fc (y2 - y1) from ht),Set.indicator_of_notMem htp]
  change ((1/2:ℂ) - I*∫ t in fc (0:ℝ),ω (((x0:ℂ)+I*(y2:ℂ))+I*(t:ℂ))) -
   ((1/2:ℂ) - I*∫ t in fc (0:ℝ),ω (((x0:ℂ)+I*(y1:ℂ))+I*(t:ℂ)))=_
  rw[hsp];ring
 rw[hasDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
 intro ε hε
 obtain⟨δ1,hδ1,hball⟩:=Metric.continuousAt_iff.1 (hω z hz).continuousAt
  (ε/2) (half_pos hε)
 let δ:ℝ:=min δ1 (z.im/2)
 filter_upwards [dH (0:ℂ) (lt_min hδ1 (half_pos hz))] with h hh
 rw[d7,dist_zero_right] at hh
 have hre_lt : |h.re| < δ:=lt_of_le_of_lt (ea h) hh
 have him_lt : |h.im| < δ:=lt_of_le_of_lt (eb h) hh
 have hzim_h:0<z.im+h.im:=by
  linarith [(abs_lt.1 him_lt).1,min_le_right δ1 (z.im/2)]
 have h2:Z x (((z.re+h.re:ℝ):ℂ)+I*((z.im+h.im:ℝ):ℂ)) i -
  Z x (((z.re+h.re:ℝ):ℂ)+I*(z.im:ℂ)) i =
  I*∫ t in z.im..(z.im+h.im),
   ω (((z.re+h.re:ℝ):ℂ)+I*(t:ℂ)):=by
  rcases le_total z.im (z.im+h.im) with hle | hle
  · exact hvert _ hz hle
  · rw[e1,mul_neg,← hvert _ hzim_h hle];ring
 have h1:=cd hx i z.re (z.re+h.re) hz
 have kE:Z x (z+h) i - Z x z i - h*ω z =(∫ r in z.re..(z.re+h.re),(ω ((r:ℂ)+I*(z.im:ℂ)) - ω z)) +I*∫ t in z.im..(z.im+h.im),(ω (((z.re+h.re:ℝ):ℂ)+I*(t:ℂ)) - ω z):=by
  have hc1:Continuous (fun r:ℝ=>ω ((r:ℂ)+I*(z.im:ℂ))):=continuous_iff_continuousAt.2 fun r =>(hω _ (by simp[hz])).continuousAt.comp (Continuous.continuousAt (by fun_prop))
  have hc2:ContinuousOn
   (fun t:ℝ=>ω (((z.re+h.re:ℝ):ℂ)+I*(t:ℂ)))
   (eE z.im (z.im+h.im)):=fun t ht=>by
   have htp:0 < t:=by rcases Set.mem_uIcc.1 ht with ⟨ha,_⟩ | ⟨ha,_⟩ <;> linarith
   exact((hω _ (by simp[htp])).continuousAt.comp
    (Continuous.continuousAt (by fun_prop))).continuousWithinAt
  rw[et (hc1.intervalIntegrable _ _) intervalIntegrable_const,et (hc2.intervalIntegrable) intervalIntegrable_const,fx,fx,add_sub_cancel_left,add_sub_cancel_left,gs,gs]
  have hz_eq:z=(z.re:ℂ)+I*(z.im:ℂ):=by
   rw[mul_comm I,fg]
  have hh_eq:h=(h.re:ℂ)+I*(h.im:ℂ):=by
   rw[mul_comm I,fg]
  have hzh:z+h=((z.re+h.re:ℝ):ℂ)+I*((z.im+h.im:ℝ):ℂ):=by
   calc z+h=((z.re:ℂ)+I*(z.im:ℂ)) +((h.re:ℂ)+I*(h.im:ℂ)):=by rw[← hz_eq,← hh_eq]
    _ = _:=by push_cast;ring
  have hza:Z x z i=Z x ((z.re:ℂ)+I*(z.im:ℂ)) i :=
   congrArg (fun w=>Z x w i) hz_eq
  have hha:h*ω z=((h.re:ℂ)+I*(h.im:ℂ))*ω z:=by rw[← hh_eq]
  rw[hzh,hza,hha]
  linear_combination h1+h2
 rw[smul_eq_mul,kE]
 have hb1:‖∫ r in z.re..(z.re+h.re),(ω ((r:ℂ)+I*(z.im:ℂ)) - ω z)‖≤(ε/2)*‖h‖:=by
  refine le_trans (dz ?_) (by
   rw[add_sub_cancel_left]
   exact mul_le_mul_of_nonneg_left (ea h) (by positivity))
  intro r hr
  rw[← dist_eq_norm];refine(hball ?_).le
  have hsub:(r:ℂ)+I*(z.im:ℂ) - z=((r - z.re:ℝ):ℂ):=by
   conv_lhs=>arg 2;rw[← fg z]
   push_cast;ring
  rw[dist_eq_norm,hsub,dN,dF]
  have hr_le : |r - z.re| ≤ |h.re| := by
   rcases Set.mem_uIoc.1 hr with ⟨_,_⟩ | ⟨_,_⟩
   · rw[abs_of_pos (by linarith),abs_of_pos (by linarith)];linarith
   · rw[abs_of_nonpos (by linarith),abs_of_neg (by linarith)];linarith
  exact lt_of_le_of_lt hr_le (lt_of_lt_of_le hre_lt (min_le_left _ _))
 have hb2:‖∫ t in z.im..(z.im+h.im),(ω (((z.re+h.re:ℝ):ℂ)+I*(t:ℂ)) - ω z)‖≤(ε/2)*‖h‖:=by
  refine le_trans (dz ?_) (by
   rw[add_sub_cancel_left]
   exact mul_le_mul_of_nonneg_left (eb h) (by positivity))
  intro t ht
  rw[← dist_eq_norm];refine(hball ?_).le
  have hsub:((z.re+h.re:ℝ):ℂ)+I*(t:ℂ) - z =(h.re:ℂ)+I*((t - z.im:ℝ):ℂ):=by
   conv_lhs=>arg 2;rw[← fg z]
   push_cast;ring
  have ht_le : |t - z.im| ≤ |h.im| := by
   rcases Set.mem_uIoc.1 ht with ⟨_,_⟩ | ⟨_,_⟩
   · rw[abs_of_pos (by linarith),abs_of_pos (by linarith)];linarith
   · rw[abs_of_nonpos (by linarith),abs_of_neg (by linarith)];linarith
  rw[dist_eq_norm,hsub]
  have hn_le:‖(h.re:ℂ)+I*((t - z.im:ℝ):ℂ)‖≤‖h‖:=by
   rw[← ex (norm_nonneg ((h.re:ℂ)+I*((t - z.im:ℝ):ℂ))),← ex (norm_nonneg h)]
   refine d5 ?_
   rw[fo,fo,eu,eu]
   simp
   have :(t - z.im)^2≤h.im^2:=by
    rw[← sq_abs (t - z.im),← sq_abs h.im]
    exact pow_le_pow_left₀ (abs_nonneg _) ht_le 2
   linarith
  exact lt_of_le_of_lt hn_le (lt_of_lt_of_le hh (min_le_left _ _))
 refine le_trans (norm_add_le _ _) ?_
 rw[norm_mul,eF,one_mul];linarith
lemma b8 {g:ℕ} {x:Fin (2*g)→ℝ}
 (hx:ad x) (i:Fin g) (s:Fin (2*g)) {r1 r2:ℝ}
 (hr₁:r1∈ey (O x s.castSucc) (O x s.succ))
 (hr₂:r2∈ey (O x s.castSucc) (O x s.succ)) (hle:r1≤r2) :
 Z x (r2:ℂ) i - Z x (r1:ℂ) i =(I^(2*g - s.1))⁻¹ *((∫ u in r1..r2,dk x i u /
  √(∏ t:Fin (2*g+1),|u - O x t|):ℝ):ℂ):=by
 have hbm:=ax hx
 have hcu:=aL hx i
 have h1:Tendsto (fun ε:ℝ =>∫ u in r1..r2,am x i ((u:ℂ)+I*(ε:ℂ)) /aQ x ((u:ℂ)+I*(ε:ℂ)))
  (𝓝[>] 0)
  (𝓝 (Z x (r2:ℂ) i - Z x (r1:ℂ) i)):=
  ((a7 hcu r2).sub (a7 hcu r1)).congr'
   (Filter.Eventually.mono self_mem_nhdsWithin fun ε (hε:0<ε)=>cd hx i r1 r2 hε)
 have hne:∀ u∈d3 r1 r2,∀ t:Fin (2*g+1),u≠O x t:=fun u hu t=>by
  rcases le_or_gt t s.castSucc with h | h
  · have := hbm.monotone h;linarith [hr₁.1,hu.1]
  · have := hbm.monotone (show s.succ≤t from eO h);linarith [hr₂.2,hu.2]
 obtain⟨u₀,hu₀,hmin⟩:=isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 hle)
  (Continuous.sqrt (continuous_finsetProd dO fun t _ =>(continuous_id.sub (continuous_const (y:=O x t))).abs)).continuousOn
 let c₀ := √(∏ t:Fin (2*g+1),|u₀ - O x t|)
 have hc0:0<c₀ :=Real.sqrt_pos.2 (ee fun t _=>abs_pos.2 (sub_ne_zero.2 (hne u₀ hu₀ t)))
 let M':ℝ:=1+(∑ k:Fin g,|(dj x)⁻¹ k i|)*(max |r1| |r2| + 2)^g
 have hFc:ContinuousOn (am x i) {z:ℂ | 0≤z.im}:=(continuous_iff_continuousAt.2
  fun z=>(ap x i z).continuousAt).continuousOn
 have h2:Tendsto (fun ε:ℝ =>∫ u in r1..r2,am x i ((u:ℂ)+I*(ε:ℂ)) /aQ x ((u:ℂ)+I*(ε:ℂ)))
  (𝓝[>] 0)
  (𝓝 (∫ u in r1..r2,(I^(2*g - s.1))⁻¹ *((dk x i u /
   √(∏ t:Fin (2*g+1),|u - O x t|):ℝ):ℂ))):=by
  refine d6
   (bound:=fun _=>M'/c₀) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [self_mem_nhdsWithin] with ε (hε:0<ε)
    have he:Continuous (fun u:ℝ=>(u:ℂ)+I*(ε:ℂ)):=by fun_prop
    exact((hFc.comp_continuous he fun _=>by simp[hε.le]).div
     (continuous_iff_continuousAt.2 fun u =>(ar x fun _ =>al (by simp[hε]) _).continuousAt.comp he.continuousAt)
     fun _=>aF x _).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one:(0:ℝ)<1)] with ε hε
    filter_upwards [] with u hu
    rw[ev hle] at hu
    have huI:u∈d3 r1 r2:=⟨hu.1.le,hu.2⟩
    have hzn:‖(u:ℂ)+I*(ε:ℂ)‖≤max |r1| |r2| + 2:=by
     have hua : |u| ≤ max |r1| |r2| := by
      rcases abs_cases u with ⟨_,_⟩ | ⟨_,_⟩ <;>
       linarith [huI.1,huI.2,le_abs_self r1,neg_le_abs r1,le_abs_self r2,neg_le_abs r2,le_max_left |r1| |r2|,le_max_right |r1| |r2|]
     refine le_trans (norm_add_le _ _) ?_
     rw[dN,dF,norm_mul,eF,one_mul,dN,dL hε.1.le];linarith [hε.2]
    have hNle:‖am x i ((u:ℂ)+I*(ε:ℂ))‖≤M':=by
     unfold am
     refine le_trans (norm_sum_le _ _) ?_
     have hs1:(∑ k:Fin g,‖((dj x)⁻¹ k i:ℂ)*((u:ℂ)+I*(ε:ℂ))^k.1‖) ≤(∑ k:Fin g,|(dj x)⁻¹ k i|)*(max |r1| |r2| + 2)^g:=by
      rw[ez]
      refine eh fun k _ => ?_
      rw[norm_mul,dN,dF,norm_pow]
      exact mul_le_mul_of_nonneg_left
       (le_trans (pow_le_pow_left₀ (norm_nonneg _) hzn k.1)
        (pow_le_pow_right₀ (by linarith [abs_nonneg r1,le_max_left |r1| |r2|]) k.2.le))
       (abs_nonneg _)
     linarith
    rw[norm_div]
    exact div_le_div₀ (by positivity) hNle hc0
     (le_trans (hmin huI) (bq x (hne u huI)))
  · filter_upwards [] with u hu
    rw[ev hle] at hu
    have huI:u∈d3 r1 r2:=⟨hu.1.le,hu.2⟩
    have j9:(Finset.univ.filter fun t:Fin (2*g+1)=>u<O x t).card =2*g - s.1:=by
     have hf:(Finset.univ.filter fun t:Fin (2*g+1)=>u<O x t) =it s.castSucc:=by
      ext t;simp only[fk,dx,true_and,g2]
      exact⟨fun h=>not_le.1 fun ha=>by linarith [hbm.monotone ha,hr₁.1,huI.1],fun h=>lt_of_lt_of_le (lt_of_le_of_lt huI.2 hr₂.2)
       (hbm.monotone (eO h))⟩
     rw[hf,hB];simp
    have htY:=be x u (hne u huI)
    rw[j9] at htY
    have hpp:0<√(∏ t:Fin (2*g+1),|u - O x t|):=Real.sqrt_pos.2 (ee fun t _=>abs_pos.2 (sub_ne_zero.2 (hne u huI t)))
    have htd:=(a7 hFc u).div htY
     (mul_ne_zero (pow_ne_zero _ gu) (Complex.ofReal_ne_zero.2 hpp.ne'))
    rw[aW] at htd
    have kh:(dk x i u:ℂ) /(I^(2*g - s.1) *(√(∏ t:Fin (2*g+1),|u - O x t|):ℂ)) =(I^(2*g - s.1))⁻¹ *((dk x i u /√(∏ t:Fin (2*g+1),|u - O x t|):ℝ):ℂ):=by
     rw[e9];ring
    rwa[kh] at htd
 rw[tendsto_nhds_unique h1 h2,dB,dU]
lemma bl {f:ℝ→ℝ} {a b:ℝ} (hab:a<b)
 (hfc:ContinuousOn f (d3 a b))
 (kp:∀ u∈ey a b,∀ v∈ey a b,u≤v→f v=f u) :
 ∀ r∈d3 a b,f r=f b:=by
 let mid:=(a+b)/2
 have hmid:mid∈ey a b:=⟨by change a<(a+b)/2;linarith,by change (a+b)/2<b;linarith⟩
 have heq:∀ u∈d3 a b,f u=f mid:=fun u hu=>by
  have hmem:∀ n:ℕ,u+(mid - u)/((n:ℝ)+2)∈ey a b:=fun n=>by
   have hd:(0:ℝ)<(n:ℝ)+2:=by positivity
   have ht1:(1:ℝ)/((n:ℝ)+2)<1:=by rw[div_lt_one hd];linarith
   rw[show u+(mid - u)/((n:ℝ)+2) =
    (1 - 1/((n:ℝ)+2))*u+(1/((n:ℝ)+2))*mid by ring]
   have ht0:0<(1:ℝ)/((n:ℝ)+2):=div_pos one_pos hd
   have h1t:0<1 - (1:ℝ)/((n:ℝ)+2):=sub_pos.2 ht1
   exact⟨by nlinarith [mul_le_mul_of_nonneg_left hu.1 h1t.le,mul_lt_mul_of_pos_left hmid.1 ht0],by nlinarith [mul_le_mul_of_nonneg_left hu.2 h1t.le,mul_lt_mul_of_pos_left hmid.2 ht0]⟩
  have hv:∀ n:ℕ,f (u+(mid - u)/((n:ℝ)+2))=f mid:=fun n=>by
   rcases le_total (u+(mid - u)/((n:ℝ)+2)) mid with h | h
   · exact(kp _ (hmem n) mid hmid h).symm
   · exact kp mid hmid _ (hmem n) h
  have htn:Tendsto (fun n:ℕ=>u+(mid - u)/((n:ℝ)+2))
   atTop (nhdsWithin u (d3 a b)):=
   tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by
     have h0:Tendsto (fun n:ℕ=>u+(mid - u)/((n:ℝ)+2))
      atTop (𝓝 (u+0)):=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
       (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x:=(2:ℝ)))))
     rwa[add_zero] at h0)
    (Eventually.of_forall fun n=>⟨(hmem n).1.le,(hmem n).2.le⟩)
  have htf:=(hfc u hu).tendsto.comp htn
  simp_rw [iP,hv] at htf
  exact tendsto_nhds_unique htf tendsto_const_nhds
 exact fun r hr=>(heq r hr).trans (heq b ⟨hab.le,le_rfl⟩).symm
lemma ah {g:ℕ} {x:Fin (2*g)→ℝ}
 (hx:ad x) (i:Fin g) :
 Z x 0 i=0 ∧
 (∀ r:ℝ,0≤r→Z x (r:ℂ) i=(ac x r i:ℂ)) ∧
 (∀ (m:Fin g) (r:ℝ),r∈d3 (x (ae m)) (x (aa m)) →(Z x (r:ℂ) i).im=(1/2:ℝ)*di x m i) ∧
 (∀ (k:Fin g) (r:ℝ),r∈d3 (x (aa k))
  (if h : k.1+1 < g then
   x ⟨2*(k.1+1),dC h ek⟩ else 0) →
  (Z x (r : ℂ) i).re=if k.1 < i.1 then (1/2 : ℝ) else 0) ∧
 (∀ r:ℝ,r≤O x 0→(Z x (r:ℂ) i).re=1/2):=by
 have hcu:=aL hx i
 have hcur:Continuous (fun r:ℝ=>Z x (r:ℂ) i):=hcu.comp_continuous Complex.continuous_ofReal fun _=>by simp
 have hFc:ContinuousOn (am x i) {z:ℂ | 0≤z.im}:=(continuous_iff_continuousAt.2
  fun z=>(ap x i z).continuousAt).continuousOn
 have js:∀ a b:ℝ,Tendsto (fun ε:ℝ =>∫ r in a..b,am x i ((r:ℂ)+I*(ε:ℂ)) /aQ x ((r:ℂ)+I*(ε:ℂ)))
  (𝓝[>] 0)
  (𝓝 (Z x (b:ℂ) i - Z x (a:ℂ) i)):=fun a b =>
  ((a7 hcu b).sub (a7 hcu a)).congr'
   (Filter.Eventually.mono self_mem_nhdsWithin fun ε (hε:0<ε)=>cd hx i a b hε)
 have jw:∀ r:ℝ,0≤r →Z x (r:ℂ) i - Z x 0 i=(ac x r i:ℂ):=fun r hr=>by
  have h:=tendsto_nhds_unique (js 0 r) (bj hx hr hFc)
  simp only[fq] at h
  rw[h];simp_rw [aW,← d2,← mul_div_assoc]
  exact dU
 have hu0:Z x 0 i=0:=by
  obtain⟨R0,C_u,hR0,_,hdec⟩:=bU x i
  have ht1:Tendsto (fun r:ℝ=>Z x (r:ℂ) i) atTop (𝓝 (1/2:ℂ)):=by
   rw[tendsto_iff_norm_sub_tendsto_zero]
   refine squeeze_zero_norm' ?_
    (by
    have h0:=(tendsto_rpow_neg_atTop (by norm_num:(0:ℝ)<1/2)).const_mul C_u
    rwa[mul_zero] at h0)
   filter_upwards [eventually_ge_atTop R0] with r hr
   have hn:‖(r:ℂ)‖=r:=by
    rw[dN,dL (by linarith:0≤r)]
   rw[dL (norm_nonneg _)]
   have hd:=hdec (r:ℂ) (by simp) (by rw[hn];exact hr)
   rwa[hn] at hd
  have ht_real:Tendsto (fun r:ℝ=>ac x r i) atTop (𝓝 (1/2)):=by
   let f:ℝ→ℝ:=fun u =>dk x i (dJ u^2)*(2*(1+dJ u^2)) /√(∏ k:Fin (2*g),(dJ u^2 - x k))
   have kl:=bH hx i
   have hfi:IntegrableOn f (h8 0 (π/2)):=by
    by_contra hni
    have hz:=iH (f:=f)
     (μ:=volume.restrict (h8 0 (π/2))) hni
    unfold dm at kl
    rw[dR (half_pos ec).le] at kl;linarith
   have h0:=d6
    (μ:=volume) (a:=(0:ℝ)) (b:=π/2) (bound:=f)
    (F:=fun r u=>fG (Set.Iic (ej (√r))) f u) (l:=atTop)
    (Eventually.of_forall fun r=>by
     rw[ev (half_pos ec).le]
     exact hfi.aestronglyMeasurable.indicator measurableSet_Iic)
    (Eventually.of_forall fun r=>ae_of_all _ fun u _=>by
     have hnn:0≤f u:=div_nonneg
      (mul_nonneg ((bd hx i).1 _ (sq_nonneg _)).le (by positivity))
      (es _)
     by_cases h : u ≤ ej (√r)
     · simp[fG,h,abs_of_nonneg hnn]
     · simp[fG,h,hnn])
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le
     (half_pos ec).le).2 hfi)
    (by
     have hne:∀ᵐ u:ℝ ∂volume,u≠π/2:=by rw[ae_iff];simp
     filter_upwards [hne] with u hune hu
     rw[ev (half_pos ec).le] at hu
     have hult:u<π/2:=lt_of_le_of_ne hu.2 hune
     have htu:0<dJ u:=f8 hu.1 hult
     refine(tendsto_const_nhds (x:=f u)).congr' ?_
     filter_upwards [eventually_ge_atTop (dJ u^2)] with r hr
     have hle:u≤ej (√r):=by
      have h1:=Real.arctan_strictMono.monotone
       (show dJ u≤√r by
        rw[← ex htu.le];exact d5 hr)
      rwa[Real.arctan_tan (by linarith [ec,hu.1]) hult] at h1
     simp[fG,hle])
   rw[show (∫ u in (0:ℝ)..(π/2),f u)=1/2 from kl] at h0
   refine h0.congr' ?_
   filter_upwards [eventually_ge_atTop (0:ℝ)] with r _
   have hb0:0≤ej (√r):=Real.arctan_nonneg.2 (es r)
   have hblt:ej (√r)≤π/2:=(f9 _).le
   rw[dR (half_pos ec).le,← fy measurableSet_Ioc]
   change _ = ∫ u in (0:ℝ)..Real.arctan (√r),f u
   rw[dR hb0,← fy measurableSet_Ioc]
   congr 1;ext u
   by_cases hu1 : 0 < u
   · by_cases hu2 : u ≤ ej (√r)
     · simp[fG,hu1,hu2,hu2.trans hblt]
     · simp[fG,hu1,hu2]
   · simp[fG,hu1]
  have ht2:Tendsto (fun r:ℝ=>Z x (r:ℂ) i - Z x 0 i)
   atTop (𝓝 (1/2:ℂ)):=
   (by
    have hca:ContinuousAt (fun t:ℝ=>(t:ℂ)) (1/2):=Complex.continuous_ofReal.continuousAt
    have hc:Tendsto (fun r:ℝ=>(ac x r i:ℂ)) atTop
     (𝓝 (((1/2:ℝ):ℂ))):=hca.tendsto.comp ht_real
    push_cast at hc;exact hc :
    Tendsto (fun r:ℝ=>(ac x r i:ℂ)) atTop (𝓝 (1/2:ℂ))).congr'
    ((eventually_ge_atTop (0:ℝ)).mono fun r hr=>(jw r hr).symm)
  have heq:=tendsto_nhds_unique (ht1.sub tendsto_const_nhds) ht2
  linear_combination -heq
 have hseg:∀ s:Fin (2*g),Z x (O x s.succ:ℂ) i - Z x (O x s.castSucc:ℂ) i =(I^(2*g - s.1))⁻¹ *((∫ φ in (0:ℝ)..Real.pi,dk x i (aw x s φ)/aI x s φ:ℝ):ℂ):=fun s=>by
  rw[tendsto_nhds_unique (js _ _) (bi hx s hFc)]
  congr 1;simp_rw [aW,← e9]
  exact dU
 have hbm:=ax hx
 have hbp:∀ k:ℕ,(hk:k≤2*g) →Z x (O x ⟨k,eC hk⟩:ℂ) i = -∑ s:Fin (2*g),if k ≤ s.1 then (I^(2*g - s.1))⁻¹ *((∫ φ in (0:ℝ)..Real.pi,dk x i (aw x s φ)/aI x s φ:ℝ):ℂ) else 0:=by
  intro k hk
  obtain⟨d,hd_eq⟩:∃ d,k=2*g - d:=⟨2*g - k,by omega⟩
  subst hd_eq
  induction d with
  | zero =>
   have hbl:O x ⟨2*g - 0,eC (Nat.sub_le _ _)⟩=0:=az x
   rw[hbl,fq,hu0]
   symm;rw[neg_eq_zero];exact e0 fun s _=>if_neg (not_le.2 s.2)
  | succ d ih =>
   by_cases hd : d < 2*g
   · let sf:Fin (2*g):=⟨2*g - (d+1),by omega⟩
     have hsd:=hseg sf
     have hsu:sf.succ=⟨2*g - d,by omega⟩:=by ext;simp[sf];omega
     have hca:sf.castSucc=⟨2*g - (d+1),by omega⟩:=rfl
     rw[hsu,hca] at hsd
     have hstep:Z x (O x ⟨2*g - (d+1),by omega⟩:ℂ) i =Z x (O x ⟨2*g - d,by omega⟩:ℂ) i -
      (I^(2*g - sf.1))⁻¹*((∫ φ in (0:ℝ)..Real.pi,
       dk x i (aw x sf φ)/aI x sf φ:ℝ):ℂ):=by
      linear_combination -hsd
     rw[hstep,ih (Nat.sub_le _ _),sub_eq_add_neg,← neg_add]
     congr 1
     rw[← Finset.sum_erase_add _ _ (dx sf)]
     conv_rhs=>rw[← Finset.sum_erase_add _ _ (dx sf)]
     have hn1:¬(2*g - d≤sf.1):=by change ¬(2*g - d≤2*g - (d+1));omega
     have hp2:2*g - (d+1)≤sf.1:=le_rfl
     rw[if_neg hn1,if_pos hp2,add_zero]
     congr 1;refine dE rfl fun s hs => ?_
     have hne:s.1≠2*g - (d+1):=fun h=>(Finset.mem_erase.1 hs).1 (eK h)
     have hiff:2*g - d≤s.1↔2*g - (d+1)≤s.1:=by omega
     by_cases hc : 2*g - d ≤ s.1
     · rw[if_pos hc,if_pos (hiff.1 hc)]
     · rw[if_neg hc,if_neg (mt hiff.2 hc)]
   · have hih:=ih (Nat.sub_le _ _)
     have h1:2*g - (d+1)=0:=by omega
     have h2:2*g - d=0:=by omega
     simp only[h1,h2] at hih ⊢;exact hih
 have jU:∀ n:ℕ,(hn:n≤2*g) →(Z x (O x ⟨n,eC hn⟩:ℂ) i).re =if n ≤ 2*i.1 then (1/2 : ℝ) else 0:=fun n hn=>by
  rw[hbp n hn,jg,iy,← fu]
  let si:Fin (2*g):=⟨2*i.1,dC i.2 ek⟩
  have kg:∀ s:Fin (2*g), -((if n ≤ s.1 then (I^(2*g - s.1))⁻¹ *((∫ φ in (0:ℝ)..Real.pi,dk x i (aw x s φ)/aI x s φ:ℝ):ℂ) else 0).re) =if s=si∧n ≤ 2*i.1 then (1/2 : ℝ) else 0:=fun s=>by
   by_cases hns : n ≤ s.1
   · rw[if_pos hns]
     rcases jf s.1 with ⟨m,hm | hm⟩
     · let mf:Fin g:=⟨m,by have := s.2;omega⟩
       obtain⟨hpt,hwt⟩:=cC x mf
       have hse:s=⟨2*mf.1,dC mf.2 ek⟩:=eK hm
       rw[show 2*g - s.1=2*(g - m) by omega,bx,← d2,dT,hse,hpt,hwt,
        show (-1:ℝ)^(g - m) = -((-1:ℝ)^(g - mf.1+1)) by
         simp only[mf,pow_succ];ring]
       have hap:=bs hx i mf
       by_cases hmi : mf=i
       · rw[if_pos hmi] at hap
         have hmi':m=i.1:=congrArg ia hmi
         have hssi:(⟨2*mf.1,dC mf.2 ek⟩ :
          Fin (2*g))=si:=by ext;simp[mf,si,hmi']
         rw[if_pos ⟨hssi,by omega⟩];linarith
       · rw[if_neg hmi] at hap
         rw[if_neg fun h=>hmi (eK (by
          have := congrArg ia h.1;simp[mf,si] at this;omega))];linarith
     · rw[show 2*g - s.1=2*(g - 1 - m)+1 by have := s.2;omega,bu,if_neg fun h=>by have := congrArg ia h.1;simp[si] at this;omega]
       rw[a0,neg_zero]
   · rw[if_neg hns,if_neg fun h=>hns (by rw[h.1];exact h.2),ja,neg_zero]
  simp_rw [kg]
  by_cases hni : n ≤ 2*i.1
  · simp[hni]
  · simp[hni]
 refine⟨hu0,fun r hr=>by simpa[hu0] using jw r hr,?_,?_,?_⟩
 · intro m r hr
   let sm:Fin (2*g):=⟨2*m.1,dC m.2 ek⟩
   have ha:O x sm.castSucc=x (ae m):=dif_pos sm.2
   have hb:O x sm.succ=x (aa m):=
    dif_pos (show 2*m.1+1 < 2*g by have := m.2;omega)
   have km:=bl (hbm (eQ))
    (f:=fun r=>(Z x (r:ℂ) i).im)
    (Complex.continuous_im.comp hcur).continuousOn fun u hu v hv hle=>by
     have hs:=congrArg eP (b8 hx i sm hu hv hle)
     rw[show 2*g - sm.1=2*(g - m.1) by simp[sm];omega,bx,← d2,dM,gZ] at hs;linarith
   rw[km r (by rwa[ha,hb]),
    show sm.succ=⟨2*m.1+1,by have := m.2;omega⟩ from rfl,
    hbp (2*m.1+1) (by have := m.2;omega),Complex.neg_im,iA,
    ← fu]
   have hinj:gT (aa (g:=g)):=fun a b h =>eK (by have := congrArg ia h;simp[aa] at this;omega)
   have hred:(∑ k:Fin g, -((if 2*m.1+1 ≤ (aa k).1 then (I^(2*g - (aa k).1))⁻¹ *((∫ φ in (0:ℝ)..Real.pi,dk x i (aw x (aa k) φ) /aI x (aa k) φ:ℝ):ℂ) else 0).im)) =∑ s:Fin (2*g), -((if 2*m.1+1 ≤ s.1 then (I^(2*g - s.1))⁻¹ *((∫ φ in (0:ℝ)..Real.pi,
    dk x i (aw x s φ)/aI x s φ:ℝ):ℂ) else 0).im):=by
    rw[← Finset.sum_image (f:=fun s:Fin (2*g)=> -((if 2*m.1+1 ≤ s.1 then (I^(2*g - s.1))⁻¹ *((∫ φ in (0:ℝ)..Real.pi,dk x i (aw x s φ)/aI x s φ:ℝ):ℂ) else 0).im))
     (fun a _ b _ h=>hinj h)]
    refine Finset.sum_subset (iQ _) fun s _ hnot => ?_
    rcases jf s.1 with ⟨k,hk | hk⟩
    · by_cases hle : 2*m.1+1 ≤ s.1
      · rw[if_pos hle,show 2*g - s.1=2*(g - k) by omega,bx,← d2,dM,neg_zero]
      · simp[hle]
    · exact False.elim (hnot (Finset.mem_image.2
       ⟨⟨k,by have := s.2;omega⟩,dx _,eK hk.symm⟩))
   rw[← hred]
   simp only[di,dY,dP]
   refine dE rfl fun k _ => ?_
   have hiff:2*m.1+1≤(aa k).1↔m.1≤k.1:=by simp[aa]
   by_cases hmk : m.1 ≤ k.1
   · obtain⟨hpt,hwt⟩:=cO x k
     rw[if_pos (hiff.2 hmk),if_pos hmk,
      show 2*g - (aa k).1=2*(g - 1 - k.1)+1 by
       have := k.2;simp[aa];omega,bu,hpt,hwt]
     rw[co];ring
   · rw[if_neg (mt hiff.1 hmk),if_neg hmk];simp
 · intro k r hr
   let sk:Fin (2*g):=aa k
   have ha:O x sk.castSucc=x (aa k):=dif_pos sk.2
   have hb:O x sk.succ =(if h : k.1+1 < g then
    x ⟨2*(k.1+1),dC h ek⟩ else 0):=by
    by_cases hk : k.1+1 < g
    · rw[dif_pos hk,
       an x (show sk.succ.1 < 2*g by simp[sk,aa];omega)]
      congr 1
    · rw[dif_neg hk]
      exact dif_neg (show ¬(2*k.1+1+1 < 2*g) by have := k.2;omega)
   have km:=bl (hbm (eQ))
    (f:=fun r=>(Z x (r:ℂ) i).re)
    (Complex.continuous_re.comp hcur).continuousOn fun u hu v hv hle=>by
     have hs:=congrArg e3 (b8 hx i sk hu hv hle)
     rw[show 2*g - sk.1=2*(g - 1 - k.1)+1 by
      have := k.2;simp[sk,aa];omega,bu,
      a0,f2] at hs
     linarith
   rw[km r (by rwa[ha,hb]),
    show sk.succ=⟨2*k.1+2,by have := k.2;omega⟩ from rfl,
    jU (2*k.1+2) (by have := k.2;omega)]
   by_cases hki : k.1 < i.1
   · rw[if_pos (by omega),if_pos hki]
   · rw[if_neg (by omega),if_neg hki]
 · intro r hr
   rcases eq_or_lt_of_le hr with rfl | hlt
   · simpa using jU 0 (gF _)
   · have h2:=bk hx (R := -r) (by linarith) hFc
     simp only[neg_neg] at h2
     have heq:=tendsto_nhds_unique (js r (O x 0)) h2
     rw[bu g] at heq
     simp_rw [aW,← d2,dU] at heq
     have hre:=congrArg e3 heq
     rw[f2,a0] at hre
     have hx0:(Z x (O x 0:ℂ) i).re=1/2:=by
      simpa using jU 0 (gF _)
     linarith
lemma ca {g:ℕ} {x:Fin (2*g)→ℝ}
 (hx:ad x) (k:Fin g) (φ:ℝ) :
 dr x k φ∈d3 (x (aa k))
  (if h : k.1+1 < g then
   x ⟨2*(k.1+1),dC h ek⟩ else 0):=by
 let a:=x (aa k)
 let b : ℝ:=if h : k.1+1 < g then
  x ⟨2*(k.1+1),dC h ek⟩ else 0
 have hab:a < b:=by
  by_cases hk : k.1+1 < g
  · simp only[a,b,hk,↓reduceDIte]
    exact hx.1 (show 2*k.1+1 < 2*(k.1+1) by omega)
  · simp only[a,b,hk,↓reduceDIte];exact hx.2 _
 have hc:=fD φ
 have hgp:dr x k φ=(a+b)/2+(b - a)/2*dX φ:=rfl
 rw[hgp];exact⟨by nlinarith [hc.1],by nlinarith [hc.2]⟩
lemma ch {g:ℕ} (G:Fin (2*g)→ℝ) :
 (∑ s:Fin (2*g),G s) =(∑ m:Fin g,G ⟨2*m.1,dC m.2 ek⟩) +
  (∑ k:Fin g,G (aa k)):=by
 rw[← Finset.sum_filter_add_sum_filter_not dO (fun s:Fin (2*g)=>Even s.1) G]
 congr 1
 · symm
   exact Finset.sum_bij
    (fun(m:Fin g) _=>(⟨2*m.1,dC m.2 ek⟩:Fin (2*g)))
    (fun m _=>Finset.mem_filter.2 ⟨dx _,⟨m.1,by ring⟩⟩)
    (fun a _ b _ h=>eK (by have := congrArg ia h;dsimp at this;omega))
    (fun s hs=>by
     obtain⟨m,hm⟩:=(Finset.mem_filter.1 hs).2
     exact⟨⟨m,by have := s.2;omega⟩,dx _,eK (by dsimp;omega)⟩)
    (fun _ _=>rfl)
 · symm
   exact Finset.sum_bij (fun(k:Fin g) _=>aa k)
    (fun k _=>Finset.mem_filter.2 ⟨dx _,Nat.not_even_iff_odd.2 ⟨k.1,rfl⟩⟩)
    (fun a _ b _ h=>eK (by have := congrArg ia h;simp[aa] at this;omega))
    (fun s hs=>by
     obtain⟨k,hk⟩:=Nat.not_even_iff_odd.1 (Finset.mem_filter.1 hs).2
     exact⟨⟨k,by have := s.2;omega⟩,dx _,eK hk.symm⟩)
    (fun _ _=>rfl)
lemma cE {g:ℕ} {x:Fin (2*g)→ℝ}
 (hx:ad x):(di x).IsSymm:=by
 ext i j;rw[h7]
 let F:ℂ→ℂ:=fun z=>(Z x z i - (1/2:ℂ))*am x j z
 let Ψ:ℂ→ℂ:=fun z=>F z/aQ x z
 have hFc:ContinuousOn F {z:ℂ | 0≤z.im}:=((aL hx i).sub continuousOn_const).mul
  (continuous_iff_continuousAt.2
   fun z=>(ap x j z).continuousAt).continuousOn
 have hΨ:∀ z:ℂ,0<z.im→DifferentiableAt ℂ Ψ z:=fun z hz =>(((aY hx i hz).differentiableAt.sub (differentiableAt_const _)).mul
  (ap x j z)).div
  (ar x fun _=>al hz _) (aF x z)
 obtain⟨R1,C1,hR1,_,hdec1⟩:=bU x i
 obtain⟨R2,C2,_,_,hdec2⟩:=bI x j
 obtain⟨_,hb_pos,hb_oval,hb_gap,hb_neg⟩:=ah hx i
 have hbound:∀ R:ℝ,max (max R1 R2) (-O x 0+1)≤R → |(1/4:ℝ)*di x i j - (1/4:ℝ)*di x j i| ≤6*(C1*C2)*R⁻¹:=by
  intro R hR
  have hRR1:R1≤R:=le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR
  have hRR2:R2≤R:=le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR
  have hRx0 : -O x 0 < R:=by linarith [le_max_right (max R1 R2) (-O x 0+1)]
  have hRp:0 < R:=lt_of_lt_of_le zero_lt_one (le_trans hR1 hRR1)
  have hpt:∀ z:ℂ,0<z.im→R≤‖z‖→‖Ψ z‖≤C1*C2*R^(-(2:ℝ)):=by
   intro z hzim hz
   have hzp:0<‖z‖:=lt_of_lt_of_le hRp hz
   rw[show Ψ z=(Z x z i - (1/2:ℂ))*(am x j z/aQ x z) from
    mul_div_assoc _ _ _,norm_mul]
   calc ‖Z x z i - (1/2:ℂ)‖*‖am x j z/aQ x z‖
    ≤ (C1*‖z‖^(-(1/2:ℝ)))*(C2*‖z‖^(-(3/2:ℝ))):=mul_le_mul (hdec1 z hzim.le (le_trans hRR1 hz)) (hdec2 z (le_trans hRR2 hz)) (norm_nonneg _) (by positivity)
    _ = C1 * C2 * ‖z‖ ^ (-(2:ℝ)):=by
     have hr:‖z‖^(-(1/2:ℝ))*‖z‖^(-(3/2:ℝ))=‖z‖^(-(2:ℝ)):=by
      rw[← fh hzp];norm_num
     calc _ = C1*C2*(‖z‖^(-(1/2:ℝ))*‖z‖^(-(3/2:ℝ))):=by ring
      _ = _:=by rw[hr]
    _ ≤ C1 * C2 * R ^ (-(2:ℝ)):=mul_le_mul_of_nonneg_left
     (dZ hRp hz (by norm_num)) (by positivity)
  have hbot:∀ ε∈ey (0:ℝ) 1,‖∫ r in (-R)..R,Ψ ((r:ℂ)+I*(ε:ℂ))‖≤6*(C1*C2)*R⁻¹:=by
   intro ε hε
   have hεR:ε≤R:=le_trans hε.2.le (le_trans hR1 hRR1)
   have heq:(∫ r in (-R)..R,Ψ ((r:ℂ)+I*(ε:ℂ))) =(∫ r in (-R)..R,Ψ ((r:ℂ)+I*(R:ℂ))) -
    I*(∫ t in ε..R,Ψ ((R:ℂ)+I*(t:ℂ))) +
    I*(∫ t in ε..R,Ψ (((-R:ℝ):ℂ)+I*(t:ℂ))):=by
    linear_combination bZ hε.1 hεR hΨ (x₁ := -R) (x₂:=R)
   have htop:‖∫ r in (-R)..R,Ψ ((r:ℂ)+I*(R:ℂ))‖ ≤C1*C2*R^(-(2:ℝ))*(2*R):=by
    have hn:=dz (a := -R) (b:=R)
     (C:=C1*C2*R^(-(2:ℝ))) (f:=fun r=>Ψ ((r:ℂ)+I*(R:ℂ)))
     fun r _=>hpt ((r:ℂ)+I*(R:ℂ)) (by
      simp[hRp]) (by
      have h1:=eb ((r:ℂ)+I*(R:ℂ))
      simp only[eR,dM,eY,e7,ff,dT,zero_mul,one_mul,zero_add] at h1
      exact(le_abs_self R).trans h1)
    have hlen : |R - -R| = 2*R:=by
     rw[sub_neg_eq_add,abs_of_pos (by linarith),two_mul]
    rwa[hlen] at hn
   have kf:∀ sgn:ℝ,|sgn| = R →‖∫ t in ε..R,Ψ ((sgn:ℂ)+I*(t:ℂ))‖ ≤C1*C2*R^(-(2:ℝ))*(2*R):=fun sgn hsgn=>by
    refine le_trans (dz
     (C:=C1*C2*R^(-(2:ℝ))) fun t ht => ?_) ?_
    · rw[ev hεR] at ht
      exact hpt ((sgn:ℂ)+I*(t:ℂ)) (by
       simp;linarith [hε.1,ht.1]) (by
       have h1:=ea ((sgn:ℂ)+I*(t:ℂ))
       simp only[f4,dT,e6,e7,ff,dM,zero_mul,one_mul,sub_zero,add_zero,hsgn] at h1
       exact h1)
    · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hlen : |R - ε| ≤ 2*R:=by
       rw[abs_of_nonneg (sub_nonneg.2 hεR)];linarith [hε.1,hRp]
      exact hlen
   have h6:C1*C2*R^(-(2:ℝ))*(6*R)=6*(C1*C2)*R⁻¹:=by
    have hr:R^(-(2:ℝ))*R=R⁻¹:=by
     rw[← gB]
     conv_lhs=>arg 2;rw[← hX R]
     rw[← fh hRp];norm_num
    calc _ = 6*(C1*C2)*(R^(-(2:ℝ))*R):=by ring
     _ = _:=by rw[hr]
   rw[heq]
   have hn:‖(∫ r in (-R)..R,Ψ ((r:ℂ)+I*(R:ℂ))) -
    I*(∫ t in ε..R,Ψ ((R:ℂ)+I*(t:ℂ))) +
    I*(∫ t in ε..R,Ψ (((-R:ℝ):ℂ)+I*(t:ℂ)))‖ ≤
    ‖∫ r in (-R)..R,Ψ ((r:ℂ)+I*(R:ℂ))‖ +‖∫ t in ε..R,Ψ ((R:ℂ)+I*(t:ℂ))‖ +
     ‖∫ t in ε..R,Ψ (((-R:ℝ):ℂ)+I*(t:ℂ))‖:=by
    refine le_trans (norm_add_le _ _) ?_
    rw[norm_mul,eF,one_mul]
    refine add_le_add (le_trans (norm_sub_le _ _) ?_) le_rfl
    rw[norm_mul,eF,one_mul]
   have hs1:=kf R (abs_of_pos hRp)
   have hs2:=kf (-R) (by rw[abs_neg,abs_of_pos hRp])
   have h26:C1*C2*R^(-(2:ℝ))*(2*R)+C1*C2*R^(-(2:ℝ))*(2*R) +C1*C2*R^(-(2:ℝ))*(2*R)=C1*C2*R^(-(2:ℝ))*(6*R):=by ring
   linarith
  have ht_c:=(((bk hx hRx0 hFc).add
   (tendsto_finsetSum dO fun s _ =>bi hx s hFc)).add
   (bj hx hRp.le hFc)).congr'
   (Filter.Eventually.mono self_mem_nhdsWithin fun ε (hε:0<ε)=>(bO x R (continuous_iff_continuousAt.2 fun r =>(hΨ _ (by simp[hε])).continuousAt.comp
    (Continuous.continuousAt (by fun_prop)))).symm)
  have jC:((I^(2*g+1))⁻¹ *∫ t in (0:ℝ)..Real.sqrt (O x 0+R),F ((O x 0 - t^2:ℝ):ℂ) *((2/√(∏ s:Fin (2*g), |O x 0 - t^2 - O x s.succ|):ℝ):ℂ)).im=0:=by
   have hpure:∀ t:ℝ,F ((O x 0 - t^2:ℝ):ℂ) *((2/√(∏ s:Fin (2*g), |O x 0 - t^2 - O x s.succ|):ℝ):ℂ) =I*(((Z x ((O x 0 - t^2:ℝ):ℂ) i).im *dk x j (O x 0 - t^2) *(2/√(∏ s:Fin (2*g), |O x 0 - t^2 - O x s.succ|)):ℝ):ℂ):=fun t=>by
    have hre0:(Z x ((O x 0 - t^2:ℝ):ℂ) i - (1/2:ℂ)).re=0:=by
     rw[f2,hb_neg _ (by linarith [sq_nonneg t])];norm_num
    have hue:Z x ((O x 0 - t^2:ℝ):ℂ) i - (1/2:ℂ) =I*(((Z x ((O x 0 - t^2:ℝ):ℂ) i).im:ℝ):ℂ):=by
     apply en
     · simp only[e6,e7,ff,dT,dM,zero_mul,one_mul,sub_zero];exact hre0
     · simp
    simp only[F,hue,aW];push_cast;ring
   simp_rw [hpure,dB,dU,bu]
   have hmul:∀ a b:ℝ,(-I*(a:ℂ)*(I*(b:ℂ))).im=0 :=fun a b=>by
    rw[show -I*(a:ℂ)*(I*(b:ℂ))=((a*b:ℝ):ℂ) from by
     push_cast;linear_combination -(a:ℂ)*(b:ℂ)*gX,dM]
   exact hmul _ _
  have jB:(∫ u in (0:ℝ)..Real.arctan (√R),F ((dJ u^2:ℝ):ℂ) *(((2*(1+dJ u^2)) /√(∏ k:Fin (2*g),(dJ u^2 - x k)):ℝ):ℂ)).im=0:=by
   have hr:∀ u:ℝ,F ((dJ u^2:ℝ):ℂ) *(((2*(1+dJ u^2)) /√(∏ k:Fin (2*g),(dJ u^2 - x k)):ℝ):ℂ) =(((ac x (dJ u^2) i - 1/2)*dk x j (dJ u^2) *((2*(1+dJ u^2)) /√(∏ k:Fin (2*g),(dJ u^2 - x k))):ℝ):ℂ):=fun u=>by
    simp only[F,hb_pos _ (sq_nonneg _),aW];push_cast;ring
   simp_rw [hr,dU,dM]
  have ju:(∑ s:Fin (2*g),(I^(2*g - s.1))⁻¹ *∫ φ in (0:ℝ)..Real.pi,F (aw x s φ:ℂ)/(aI x s φ:ℂ)).im =(1/4:ℝ)*di x i j - (1/4:ℝ)*di x j i:=by
   rw[iA,ch]
   have hev:(∑ m:Fin g,((I^(2*g - 2*m.1))⁻¹ *∫ φ in (0:ℝ)..Real.pi,F (aw x ⟨2*m.1,dC m.2 ek⟩ φ:ℂ) /(aI x ⟨2*m.1,dC m.2 ek⟩ φ:ℂ)).im) = -(1/4:ℝ)*di x j i:=by
    have htm:∀ m:Fin g,((I^(2*g - 2*m.1))⁻¹ *∫ φ in (0:ℝ)..Real.pi,F (aw x ⟨2*m.1,dC m.2 ek⟩ φ:ℂ) /(aI x ⟨2*m.1,dC m.2 ek⟩ φ:ℂ)).im =if m=j then -(1/4 : ℝ)*di x j i else 0:=fun m=>by
     obtain⟨hpt',hwt'⟩:=cC x m
     have hwc:=aH hx m
     have hcp:Continuous (dd x m):=by unfold dd;fun_prop
     have hci:IntervalIntegrable
      (fun φ=>F (dd x m φ:ℂ)/(dh x m φ:ℂ)) volume 0 π :=
      ((hFc.comp_continuous (Complex.continuous_ofReal.comp hcp) fun _=>by simp).div
       (Complex.continuous_ofReal.comp hwc.1)
       fun φ=>Complex.ofReal_ne_zero.2 (hwc.2 φ).ne').intervalIntegrable _ _
     rw[show 2*g - 2*m.1=2*(g - m.1) by omega,bx,hpt',hwt',eY,dT,dM,zero_mul,add_zero,
      show (∫ φ in (0:ℝ)..Real.pi,F (dd x m φ:ℂ)/(dh x m φ:ℂ)).im =∫ φ in (0:ℝ)..Real.pi,(F (dd x m φ:ℂ)/(dh x m φ:ℂ)).im from
       (Complex.imCLM.intervalIntegral_comp_comm hci).symm]
     have hcon:(∫ φ in (0:ℝ)..Real.pi,(F (dd x m φ:ℂ)/(dh x m φ:ℂ)).im) =(1/2:ℝ)*di x m i *∫ φ in (0:ℝ)..Real.pi,dk x j (dd x m φ)/dh x m φ:=by
      rw[← dB]
      refine dD fun φ _ => ?_
      simp only[F,aW,mul_div_assoc,← e9,eY,dT,dM,mul_zero,zero_add,gZ,
       hb_oval m _ (bh hx m φ),show ((1/2:ℂ)).im=0 by norm_num,
       sub_zero]
     rw[hcon,show (-1:ℝ)^(g - m.1) = -((-1:ℝ)^(g - m.1+1)) by rw[pow_succ];ring]
     have hap:=bs hx j m
     by_cases hmj : m=j
     · subst hmj;rw[if_pos rfl] at hap ⊢
       rw[pow_succ] at hap
       linear_combination (-(1/4:ℝ)*di x m i)*hap
     · rw[if_neg hmj] at hap ⊢
       rw[(mul_eq_zero.1 hap).resolve_left
        (mul_ne_zero (pow_ne_zero _ (by norm_num)) two_ne_zero)];ring
    simp_rw [htm];simp only[gd,dx,↓reduceIte]
   have hod:(∑ k:Fin g,((I^(2*g - (aa k).1))⁻¹ *∫ φ in (0:ℝ)..Real.pi,F (aw x (aa k) φ:ℂ)/(aI x (aa k) φ:ℂ)).im) =(1/4:ℝ)*di x i j:=by
    simp only[di,dY,dP]
    refine dE rfl fun k _ => ?_
    obtain⟨hpt',hwt'⟩:=cO x k
    have hwc:=ck hx k
    have hcp:Continuous (dr x k):=by unfold dr;fun_prop
    have hci:IntervalIntegrable
     (fun φ=>F (dr x k φ:ℂ)/(ds x k φ:ℂ)) volume 0 π :=
     ((hFc.comp_continuous (Complex.continuous_ofReal.comp hcp) fun _=>by simp).div
      (Complex.continuous_ofReal.comp hwc.1)
      fun φ=>Complex.ofReal_ne_zero.2 (hwc.2 φ).ne').intervalIntegrable _ _
    rw[show 2*g - (aa k).1=2*(g - 1 - k.1)+1 by
     have := k.2;simp[aa];omega,bu,hpt',hwt',
     show ∀ (c:ℝ) (w:ℂ),(-I*(c:ℂ)*w).im = -c*w.re from
      fun _ _=>by simp[mul_assoc],
     show (∫ φ in (0:ℝ)..Real.pi,F (dr x k φ:ℂ)/(ds x k φ:ℂ)).re =∫ φ in (0:ℝ)..Real.pi,(F (dr x k φ:ℂ)/(ds x k φ:ℂ)).re from
      (Complex.reCLM.intervalIntegral_comp_comm hci).symm]
    have hcon:(∫ φ in (0:ℝ)..Real.pi,(F (dr x k φ:ℂ)/(ds x k φ:ℂ)).re) =(if i.1 ≤ k.1 then -(1/2 : ℝ) else 0) *∫ φ in (0:ℝ)..Real.pi,dk x j (dr x k φ)/ds x k φ:=by
     rw[← dB]
     refine dD fun φ _ => ?_
     simp only[F,aW,mul_div_assoc,← e9,e6,dT,dM,mul_zero,sub_zero,f2,hb_gap k _ (ca hx k φ),
      show ((1/2:ℂ)).re=(1/2:ℝ) by norm_num]
     by_cases hik : i.1 ≤ k.1
     · rw[if_pos hik,if_neg (not_lt.2 hik)];ring
     · rw[if_neg hik,if_pos (not_le.1 hik)];ring
    rw[hcon]
    by_cases hik : i.1 ≤ k.1
    · simp only[hik,↓reduceIte];ring
    · simp[hik]
   rw[hev,hod];ring
  have htim:=continuous_abs.continuousAt.tendsto.comp
   (Complex.continuous_im.continuousAt.tendsto.comp ht_c)
  have htim':Tendsto
   (fun ε:ℝ => |(∫ r in (-R)..R,Ψ ((r:ℂ)+I*(ε:ℂ))).im|)
   (𝓝[>] 0)
   (𝓝 |(1/4:ℝ)*di x i j - (1/4:ℝ)*di x j i|):=by
   refine htim.trans (le_of_eq ?_)
   congr 1;congr 1
   rw[eR,eR,jC,ju,jB];ring
  refine le_of_tendsto htim' ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one:(0:ℝ)<1)] with ε hε
  exact le_trans (eb _) (hbot ε hε)
 have ht0:Tendsto (fun R:ℝ=>6*(C1*C2)*R⁻¹) atTop (𝓝 0):=by
  simpa only[mul_zero] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul (6*(C1*C2))
 have ke:=ge_of_tendsto ht0
  ((eventually_ge_atTop (max (max R1 R2) (-O x 0+1))).mono hbound)
 linarith [abs_nonpos_iff.1 ke]
lemma a8 {a b c d:ℝ} {fn:ℝ × ℝ→ℝ}
 (hfn:ContinuousOn fn (eE a b ×ˢ eE c d)) :
 ContinuousOn (fun t:ℝ=>∫ s in c..d,fn (t,s)) (eE a b):=by
 obtain⟨M,hM⟩:=(isCompact_uIcc.prod isCompact_uIcc).exists_bound_of_continuousOn hfn
 have hdom:ContinuousOn (fun t:ℝ=>∫ s in Set.uIoc c d,fn (t,s)) (eE a b):=g5 (bound:=fun _=>max M 0)
  (fun t ht=>((hfn.comp (Continuous.prodMk_right t).continuousOn fun s hs =>⟨ht,gi hs⟩).aestronglyMeasurable measurableSet_uIoc))
  (fun t ht=>by
   filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
   exact(hM (t,s) ⟨ht,gi hs⟩).trans (le_max_left _ _))
  (integrableOn_const (hs:=measure_Ioc_lt_top.ne))
  (by
   filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs t ht
   exact hfn.comp (Continuous.prodMk_left s).continuousOn
    (fun u hu=>⟨hu,gi hs⟩) t ht)
 rcases le_total c d with hcd | hcd
 · refine hdom.congr fun t _ => ?_
   rw[dR hcd,ev hcd]
 · refine hdom.neg.congr fun t _ => ?_
   rw[intervalIntegral.integral_of_ge hcd,Set.uIoc_of_ge hcd];rfl
lemma cX {U U':ℂ→ℂ}
 (hU:∀ z:ℂ,0<z.im→HasDerivAt U (U' z) z)
 (hU':∀ z:ℂ,0<z.im→DifferentiableAt ℂ U' z)
 {R ε:ℝ} (hε:0<ε) (hεR:ε≤R) (hR:0<R) :
 (∫ t in ε..R,∫ s in (-R)..R,‖U' ((s:ℂ)+I*(t:ℂ))‖^2) =(∫ t in ε..R,((U ((R:ℂ)+I*(t:ℂ))).re*(U' ((R:ℂ)+I*(t:ℂ))).re -
  (U (((-R:ℝ):ℂ)+I*(t:ℂ))).re *(U' (((-R:ℝ):ℂ)+I*(t:ℂ))).re)) -
  (∫ s in (-R)..R,(U ((s:ℂ)+I*(R:ℂ))).re*(U' ((s:ℂ)+I*(R:ℂ))).im) +
  (∫ s in (-R)..R,
   (U ((s:ℂ)+I*(ε:ℂ))).re*(U' ((s:ℂ)+I*(ε:ℂ))).im):=by
 let U'':ℂ→ℂ:=deriv U'
 have hU'':∀ z:ℂ,0<z.im→HasDerivAt U' (U'' z) z:=fun z hz=>(hU' z hz).hasDerivAt
 have hU''_c:ContinuousOn U'' {z:ℂ | 0<z.im}:=by
  have hdo:DifferentiableOn ℂ U' {z:ℂ | 0<z.im}:=fun z hz=>(hU' z hz).differentiableWithinAt
  exact(hdo.deriv (isOpen_lt continuous_const eW)).continuousOn
 let p:ℝ→ℝ→ℝ:=fun s t =>(U ((s:ℂ)+I*(t:ℂ))).re*(U' ((s:ℂ)+I*(t:ℂ))).re
 let q:ℝ→ℝ→ℝ:=fun s t => -(U ((s:ℂ)+I*(t:ℂ))).re*(U' ((s:ℂ)+I*(t:ℂ))).im
 let dp:ℝ→ℝ→ℝ:=fun s t =>(U' ((s:ℂ)+I*(t:ℂ))).re^2 +(U ((s:ℂ)+I*(t:ℂ))).re*(U'' ((s:ℂ)+I*(t:ℂ))).re
 let dq:ℝ→ℝ→ℝ:=fun s t =>(U' ((s:ℂ)+I*(t:ℂ))).im^2 -
  (U ((s:ℂ)+I*(t:ℂ))).re*(U'' ((s:ℂ)+I*(t:ℂ))).re
 have hder_s:∀ t:ℝ,0<t→∀ s:ℝ,HasDerivAt (fun s=>p s t) (dp s t) s:=by
  intro t ht s
  have he:HasDerivAt (fun s:ℝ=>(s:ℂ)+I*(t:ℂ)) 1 s:=by
   simpa using (Complex.ofRealCLM.hasDerivAt (x:=s)).add_const (I*(t:ℂ))
  have h1:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
   (((hU _ (by simp[ht])).comp s he).congr_deriv (mul_one _))
  have h2:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
   (((hU'' _ (by simp[ht])).comp s he).congr_deriv (mul_one _))
  have hm:HasDerivAt (fun s=>p s t)
   ((U' ((s:ℂ)+I*(t:ℂ))).re*(U' ((s:ℂ)+I*(t:ℂ))).re +(U ((s:ℂ)+I*(t:ℂ))).re*(U'' ((s:ℂ)+I*(t:ℂ))).re) s :=
   HasDerivAt.mul h1 h2
  exact hm.congr_deriv (by simp only[dp,sq])
 have hder_t:∀ s t:ℝ,0<t→HasDerivAt (fun t=>q s t) (dq s t) t:=by
  intro s t ht
  have heC:HasDerivAt (fun w:ℂ=>(s:ℂ)+I*w) I (t:ℂ):=by
   have h0:=((hasDerivAt_id (t:ℂ)).const_mul I).const_add (s:ℂ)
   simpa only[id_eq,mul_one,zero_add] using h0
  have htim:0<((s:ℂ)+I*(t:ℂ)).im:=by simp[ht]
  have h1:HasDerivAt (fun t:ℝ => -(U ((s:ℂ)+I*(t:ℂ))).re)
   (U' ((s:ℂ)+I*(t:ℂ))).im t:=by
   have hc:HasDerivAt (fun t:ℝ=>U ((s:ℂ)+I*(t:ℂ)))
    (U' ((s:ℂ)+I*(t:ℂ))*I) t :=
    ((hU _ htim).comp (t:ℂ) heC).comp_ofReal
   exact(Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hc).neg.congr_deriv (by
    simp[e6])
  have h2:HasDerivAt (fun t:ℝ=>(U' ((s:ℂ)+I*(t:ℂ))).im)
   (U'' ((s:ℂ)+I*(t:ℂ))).re t:=by
   have hc:HasDerivAt (fun t:ℝ=>U' ((s:ℂ)+I*(t:ℂ)))
    (U'' ((s:ℂ)+I*(t:ℂ))*I) t :=
    ((hU'' _ htim).comp (t:ℂ) heC).comp_ofReal
   exact(Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hc).congr_deriv (by
    simp[eY])
  exact(h1.mul h2).congr_deriv (by simp only[dq,sq];ring)
 have hcU:ContinuousOn U {z:ℂ | 0<z.im}:=fun z hz=>(hU z hz).continuousAt.continuousWithinAt
 have hcU':ContinuousOn U' {z:ℂ | 0<z.im}:=fun z hz=>(hU' z hz).continuousAt.continuousWithinAt
 have he2:Continuous (fun st:ℝ × ℝ=>(st.1:ℂ)+I*(st.2:ℂ)):=by fun_prop
 have hmp:Set.MapsTo (fun st:ℝ × ℝ=>(st.1:ℂ)+I*(st.2:ℂ))
  (eE (-R) R ×ˢ eE ε R) {z:ℂ | 0<z.im}:=fun st hst=>by
  have ht:=hst.2;rw[ew hεR] at ht;simp;linarith [ht.1]
 have hdpc:ContinuousOn (iX dp) (eE (-R) R ×ˢ eE ε R):=((Complex.continuous_re.comp_continuousOn (hcU'.comp he2.continuousOn hmp)).pow 2).add
  ((Complex.continuous_re.comp_continuousOn (hcU.comp he2.continuousOn hmp)).mul
   (Complex.continuous_re.comp_continuousOn (hU''_c.comp he2.continuousOn hmp)))
 have hdqc:ContinuousOn (iX dq) (eE (-R) R ×ˢ eE ε R):=((Complex.continuous_im.comp_continuousOn (hcU'.comp he2.continuousOn hmp)).pow 2).sub
  ((Complex.continuous_re.comp_continuousOn (hcU.comp he2.continuousOn hmp)).mul
   (Complex.continuous_re.comp_continuousOn (hU''_c.comp he2.continuousOn hmp)))
 have hsw:∀ (fn:ℝ→ℝ→ℝ),ContinuousOn (iX fn) (eE (-R) R ×ˢ eE ε R) →ContinuousOn (fun ts:ℝ × ℝ=>fn ts.2 ts.1) (eE ε R ×ˢ eE (-R) R):=fun _ hfn=>hfn.comp continuous_swap.continuousOn fun ts hts=>⟨hts.2,hts.1⟩
 have hsp:(∫ t in ε..R,∫ s in (-R)..R,‖U' ((s:ℂ)+I*(t:ℂ))‖^2) =(∫ t in ε..R,∫ s in (-R)..R,dp s t)+(∫ t in ε..R,∫ s in (-R)..R,dq s t):=by
  rw[dD fun t ht=>by
   have hadd:∀ s:ℝ,‖U' ((s:ℂ)+I*(t:ℂ))‖^2=dp s t+dq s t :=fun s=>by simp only[dp,dq,fo,eu];ring
   simp_rw [hadd]
   exact e2
    ((hdpc.comp (Continuous.prodMk_left t).continuousOn fun s hs =>⟨hs,ht⟩).intervalIntegrable)
    ((hdqc.comp (Continuous.prodMk_left t).continuousOn fun s hs =>⟨hs,ht⟩).intervalIntegrable)]
  exact e2
   ((a8
    (hsw dp hdpc)).intervalIntegrable)
   ((a8
    (hsw dq hdqc)).intervalIntegrable)
 have hip:(∫ t in ε..R,∫ s in (-R)..R,dp s t)=∫ t in ε..R,(p R t - p (-R) t):=dD fun t ht=>by
  have ht':=ht;rw[ew hεR] at ht'
  exact eg
   (fun s _=>hder_s t (lt_of_lt_of_le hε ht'.1) s)
   ((hdpc.comp (Continuous.prodMk_left t).continuousOn fun s hs =>⟨hs,ht⟩).intervalIntegrable)
 have hiq:(∫ t in ε..R,∫ s in (-R)..R,dq s t)=∫ s in (-R)..R,(q s R - q s ε):=by
  have hRR : -R≤R:=by linarith
  have jN:Integrable (fun ts:ℝ × ℝ=>dq ts.2 ts.1)
   ((volume.restrict (h8 ε R)).prod (volume.restrict (h8 (-R) R))):=by
   rw[MeasureTheory.Measure.prod_restrict]
   exact((hsw dq hdqc).integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    (Set.prod_mono (Set.Ioc_subset_Icc_self.trans (by rw[ew hεR]))
     (Set.Ioc_subset_Icc_self.trans (by rw[ew hRR])))
  simp only[dR hεR,dR hRR]
  rw[MeasureTheory.integral_integral_swap jN]
  simp only[← dR hεR,← dR hRR]
  exact dD fun s hs =>eg
   (fun t ht=>by
    rw[ew hεR] at ht;exact hder_t s t (lt_of_lt_of_le hε ht.1))
   ((hdqc.comp (Continuous.prodMk_right s).continuousOn fun t ht =>⟨hs,ht⟩).intervalIntegrable)
 have hc_row:∀ y:ℝ,0<y→Continuous (fun s:ℝ =>(U ((s:ℂ)+I*(y:ℂ))).re*(U' ((s:ℂ)+I*(y:ℂ))).im):=fun y hy=>by
  have he:Continuous (fun s:ℝ=>(s:ℂ)+I*(y:ℂ)):=by fun_prop
  exact(Complex.continuous_re.comp (hcU.comp_continuous he fun _=>by simp[hy])).mul
   (Complex.continuous_im.comp (hcU'.comp_continuous he fun _=>by simp[hy]))
 have hqeq:(∫ s in (-R)..R,(q s R - q s ε)) =(∫ s in (-R)..R,(U ((s:ℂ)+I*(ε:ℂ))).re*(U' ((s:ℂ)+I*(ε:ℂ))).im) -
  ∫ s in (-R)..R,
   (U ((s:ℂ)+I*(R:ℂ))).re*(U' ((s:ℂ)+I*(R:ℂ))).im:=by
  rw[← et ((hc_row ε hε).intervalIntegrable _ _)
   ((hc_row R hR).intervalIntegrable _ _)]
  exact dD fun s _=>by simp only[q];ring
 rw[hsp,hip,hiq,hqeq]
 simp only[p];ring
lemma aB {g:ℕ} {x:Fin (2*g)→ℝ}
 (hx:ad x):ai (di x):=by
 refine⟨cE hx,fun v hv => ?_⟩
 obtain⟨i₀,hi0⟩:=hv
 let U:ℂ→ℂ:=fun z=>∑ i:Fin g,(v i:ℂ)*(Z x z i - (1/2:ℂ))
 let Qv:ℂ→ℂ:=fun z=>∑ i:Fin g,(v i:ℂ)*am x i z
 let U':ℂ→ℂ:=fun z=>Qv z/aQ x z
 have hUd:∀ z:ℂ,0<z.im→HasDerivAt U (U' z) z:=fun z hz =>(HasDerivAt.fun_sum fun i (_:i∈dO)=>((aY hx i hz).sub_const (1/2:ℂ)).const_mul (v i:ℂ)).congr_deriv
  (by simp only[U',Qv,fF,mul_div_assoc])
 have hU'd:∀ z:ℂ,0<z.im→DifferentiableAt ℂ U' z:=fun z hz =>(DifferentiableAt.fun_sum fun i _ =>(ap x i z).const_mul (v i:ℂ)).div
  (ar x fun _=>al hz _) (aF x z)
 let F:ℂ→ℂ:=fun z=>((U z).re:ℂ)*Qv z
 have hFc:ContinuousOn F {z:ℂ | 0≤z.im}:=(Complex.continuous_ofReal.comp_continuousOn (Complex.continuous_re.comp_continuousOn
  (continuousOn_finsetSum dO fun i _ =>continuousOn_const.mul ((aL hx i).sub continuousOn_const)))).mul
  (continuousOn_finsetSum dO fun i _=>continuousOn_const.mul
   (continuous_iff_continuousAt.2
    fun z=>(ap x i z).continuousAt).continuousOn)
 have hnz:∃ s0∈d3 (-1:ℝ) 1,U' ((s0:ℂ)+I)≠0:=by
  by_contra hall
  let c:Fin g→ℝ:=(dj x)⁻¹.mulVec v
  have hc_ne:c≠0:=fun hc0=>hi0 <| congrFun (by
   have hu:=(eJ _).1 (bA hx)
   calc v=(dj x*(dj x)⁻¹).mulVec v:=by rw[go _ hu,g7]
    _ = (dj x).mulVec c:=(f1 _ _ _).symm
    _ = 0:=by rw[hc0,gY]) i₀
  obtain⟨k₀,hk₀⟩:=Function.ne_iff.1 hc_ne
  let P:Polynomial ℂ:=∑ k:Fin g,gh (c k:ℂ)*gO^k.1
  have hPne:P≠0:=fun h0=>hk₀ <| Complex.ofReal_eq_zero.1 <| by
   have hck:P.coeff k₀.1=(c k₀:ℂ):=by
    simp only[P,ft,fP,fO,mul_ite,mul_one,mul_zero,← gH,g9,dx,↓reduceIte]
   rw[h0,jj] at hck;exact hck.symm
  have hPe:∀ z:ℂ,P.eval z=Qv z:=fun z=>by
   simp only[P,gR,ig,gW,Polynomial.eval_pow,Polynomial.eval_X,c,eS,dotProduct,Qv,am,Complex.ofReal_sum,d2]
   simp_rw [ez,dP];rw[ij]
   exact dE rfl fun _ _=>dE rfl fun _ _=>by ring
  let pts:Fin (g+1)→ℂ:=fun m=>(((m.1:ℝ)/((g:ℝ)+1):ℝ):ℂ)+I
  have hinj:gT pts:=by
   intro a b h
   have hre:(a.1:ℝ)/((g:ℝ)+1)=(b.1:ℝ)/((g:ℝ)+1):=by
    have hr:=congrArg e3 h
    simp only[pts,add_re,ofReal_re,I_re,add_zero] at hr
    exact hr
   have hpos:((g:ℝ)+1)≠0:=by positivity
   exact eK (Nat.cast_injective (R:=ℝ) ((div_left_inj' hpos).1 hre))
  have hsub:Finset.univ.image pts⊆P.roots.toFinset:=fun z hz=>by
   obtain⟨m,_,rfl⟩:=Finset.mem_image.1 hz
   rw[Multiset.mem_toFinset,h5 hPne,Polynomial.IsRoot.def,hPe]
   have h0:U' (pts m)=0:=Classical.not_not.1 fun h =>
    have hgp:(0:ℝ)<(g:ℝ)+1:=Nat.cast_add_one_pos g
    have hnn:(0:ℝ)≤(m.1:ℝ)/((g:ℝ)+1):=div_nonneg (Nat.cast_nonneg m.1) hgp.le
    hall ⟨(m.1:ℝ)/((g:ℝ)+1),⟨by linarith,(div_le_one hgp).2 (by exact_mod_cast m.2.le)⟩,h⟩
   exact(div_eq_zero_iff.1 h0).resolve_right (aF x _)
  have h1:=iJ hsub
  rw[gD _ hinj,fV] at h1
  have h2:P.roots.toFinset.card≤g :=(Multiset.toFinset_card_le _).trans <| (g6 P).trans <|
   Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun N hN=>by
    simp only[P,ft,fP,fO,mul_ite,mul_one,mul_zero]
    exact e0 fun k _=>if_neg (by have := k.2;omega)
  omega
 obtain⟨s0,hs₀,hnz0⟩:=hnz
 have jx:∀ {a b:ℝ},0<a→a≤b→∀ c d:ℝ,ContinuousOn (fun ts:ℝ × ℝ=>‖U' ((ts.2:ℂ)+I*(ts.1:ℂ))‖^2)
  (eE a b ×ˢ eE c d):=fun {a b} ha hab c d=>by
  have he:Continuous (fun ts:ℝ × ℝ=>(ts.2:ℂ)+I*(ts.1:ℂ)):=by fun_prop
  have hcU':ContinuousOn U' {z:ℂ | 0<z.im}:=fun z hz=>(hU'd z hz).continuousAt.continuousWithinAt
  have hmp:Set.MapsTo (fun ts:ℝ × ℝ=>(ts.2:ℂ)+I*(ts.1:ℂ))
   (eE a b ×ˢ eE c d) {z:ℂ | 0<z.im}:=fun ts hts=>by
   have ht:=hts.1;rw[ew hab] at ht
   change 0<((ts.2:ℂ)+I*(ts.1:ℂ)).im;simp;linarith [ht.1]
  exact((hcU'.comp he.continuousOn hmp).norm).pow 2
 let E0:ℝ:=∫ t in (1/2:ℝ)..(3/2:ℝ),∫ s in (-1:ℝ)..(1:ℝ),‖U' ((s:ℂ)+I*(t:ℂ))‖^2
 have hE0:0 < E0:=by
  have hct:=a8
   (jx (by norm_num:(0:ℝ)<1/2) (by norm_num:(1/2:ℝ)≤3/2) (-1) 1)
  rw[ew (by norm_num)] at hct
  refine eL (by norm_num) hct
   (fun _ _=>fZ (by norm_num) fun _ _=>sq_nonneg _)
   ⟨1,⟨by norm_num,by norm_num⟩,?_⟩
  have hcs:Continuous (fun s:ℝ=>‖U' ((s:ℂ)+I*((1:ℝ):ℂ))‖^2):=((continuous_iff_continuousAt.2 fun s=>(hU'd _ (by simp)).continuousAt.comp
   (Continuous.continuousAt (by fun_prop))).norm).pow 2
  exact eL (by norm_num) hcs.continuousOn (fun _ _=>sq_nonneg _)
   ⟨s0,hs₀,sq_pos_of_pos (norm_pos_iff.2 (by simpa using hnz0))⟩
 choose Ru Cu hRu1 hCu hdecu using fun i:Fin g=>bU x i
 choose Rw Cw hRw1 hCw hdecw using fun i:Fin g=>bI x i
 let R0:ℝ:=2+(∑ i:Fin g,Ru i)+(∑ i:Fin g,Rw i)
 let C₀:ℝ:=1+(∑ i:Fin g,|v i| * Cu i)+(∑ i:Fin g,|v i| * Cw i)
 have hR0:2≤R0:=by
  have h1:0≤∑ i:Fin g,Ru i:=dW fun i _=>by linarith [hRu1 i]
  have h2:0≤∑ i:Fin g,Rw i:=dW fun i _=>by linarith [hRw1 i]
  linarith
 have hdec:∀ z:ℂ,0<z.im→R0≤‖z‖ →‖U z‖*‖U' z‖≤C₀^2*‖z‖^(-(2:ℝ)):=fun z hzim hz=>by
  have hzp:0<‖z‖:=by linarith
  have hu_le:‖U z‖≤C₀*‖z‖^(-(1/2:ℝ)):=by
   have hs1:(∑ i:Fin g,‖(v i:ℂ)*(Z x z i - (1/2:ℂ))‖) ≤∑ i:Fin g,|v i| * Cu i*‖z‖^(-(1/2:ℝ)):=eh fun i _=>by
    rw[norm_mul,dN,dF,mul_assoc]
    refine mul_le_mul_of_nonneg_left (hdecu i z hzim.le ?_) (abs_nonneg _)
    have h1:Ru i≤∑ j:Fin g,Ru j :=dS (fun j _=>(zero_le_one.trans (hRu1 j))) (dx i)
    have h2:0≤∑ j:Fin g,Rw j :=dW fun j _=>zero_le_one.trans (hRw1 j)
    linarith
   have hcw:0≤∑ j:Fin g,|v j| * Cw j :=dW fun j _=>mul_nonneg (abs_nonneg _) (hCw j).le
   refine(norm_sum_le _ _).trans (hs1.trans ?_)
   rw[← ez]
   exact mul_le_mul_of_nonneg_right (by change _ ≤ 1+_+_;linarith)
    (fT hzp.le _)
  have hw_le:‖U' z‖≤C₀*‖z‖^(-(3/2:ℝ)):=by
   simp only[U',Qv,fF,mul_div_assoc]
   have hs1:(∑ i:Fin g,‖(v i:ℂ)*(am x i z/aQ x z)‖) ≤∑ i:Fin g,|v i| * Cw i*‖z‖^(-(3/2:ℝ)):=eh fun i _=>by
    rw[norm_mul,dN,dF,mul_assoc]
    refine mul_le_mul_of_nonneg_left (hdecw i z ?_) (abs_nonneg _)
    have h1:Rw i≤∑ j:Fin g,Rw j :=dS (fun j _=>zero_le_one.trans (hRw1 j)) (dx i)
    have h2:0≤∑ j:Fin g,Ru j :=dW fun j _=>zero_le_one.trans (hRu1 j)
    linarith
   have hcu:0≤∑ j:Fin g,|v j| * Cu j :=dW fun j _=>mul_nonneg (abs_nonneg _) (hCu j).le
   refine(norm_sum_le _ _).trans (hs1.trans ?_)
   rw[← ez]
   exact mul_le_mul_of_nonneg_right (by change _ ≤ 1+_+_;linarith)
    (fT hzp.le _)
  have hC0:0≤C₀:=by
   have h1:0≤∑ j:Fin g,|v j| * Cu j :=dW fun j _=>mul_nonneg (abs_nonneg _) (hCu j).le
   have h2:0≤∑ j:Fin g,|v j| * Cw j :=dW fun j _=>mul_nonneg (abs_nonneg _) (hCw j).le
   linarith
  have hr:‖z‖^(-(1/2:ℝ))*‖z‖^(-(3/2:ℝ))=‖z‖^(-(2:ℝ)):=by
   rw[← fh hzp];norm_num
  calc ‖U z‖*‖U' z‖
   ≤ (C₀*‖z‖^(-(1/2:ℝ)))*(C₀*‖z‖^(-(3/2:ℝ))):=mul_le_mul hu_le hw_le (norm_nonneg _) (mul_nonneg hC0 (fT hzp.le _))
   _ = C₀ ^ 2 * (‖z‖ ^ (-(1/2:ℝ)) * ‖z‖ ^ (-(3/2:ℝ))):=by ring
   _ = _:=by rw[hr]
 have kJ:∀ R:ℝ,max R0 (-O x 0+2)≤R →E0≤(1/4:ℝ)*(∑ j:Fin g,∑ k:Fin g,v j*di x j k*v k) +6*C₀^2*R⁻¹:=by
  intro R hR
  have hRR0:R0≤R:=le_trans (le_max_left _ _) hR
  have hRx0 : -O x 0 < R:=by linarith [le_max_right R0 (-O x 0+2)]
  have hR2:2≤R:=le_trans hR0 hRR0
  have hRp:0 < R:=by linarith
  have hptR:∀ z:ℂ,0<z.im→R≤‖z‖→‖U z‖*‖U' z‖≤C₀^2*R^(-(2:ℝ)):=fun z hzi hz=>(hdec z hzi (hRR0.trans hz)).trans (mul_le_mul_of_nonneg_left
   (dZ hRp hz (by norm_num)) (sq_nonneg C₀))
  have j3:∀ ε∈ey (0:ℝ) (1/2),E0≤(∫ s in (-R)..R,(U ((s:ℂ)+I*(ε:ℂ))).re *(U' ((s:ℂ)+I*(ε:ℂ))).im)+6*C₀^2*R⁻¹:=by
   intro ε hε
   have hεR:ε≤R:=by linarith [hε.2]
   have hco:=a8
    (jx hε.1 hεR (-R) R)
   rw[ew hεR] at hco
   have hmono:E0≤∫ t in ε..R,∫ s in (-R)..R,‖U' ((s:ℂ)+I*(t:ℂ))‖^2 :=(hD (by norm_num)
    ((a8
     (jx (by norm_num) (by norm_num) (-1) 1)).intervalIntegrable)
    ((hco.mono (gj hε.2.le (by linarith))).intervalIntegrable_of_Icc
     (by norm_num))
    fun t ht=>by
     have hcs:Continuous (fun s:ℝ =>‖U' ((s:ℂ)+I*(t:ℂ))‖^2):=by
      have he:Continuous (fun s:ℝ=>(s:ℂ)+I*(t:ℂ)):=by fun_prop
      exact((continuous_iff_continuousAt.2 fun s =>(hU'd _ (by simp;linarith [ht.1])).continuousAt.comp
       he.continuousAt).norm).pow 2
     exact gU (by linarith) (by norm_num)
      (by linarith) (Filter.Eventually.of_forall fun _=>sq_nonneg _)
      (hcs.intervalIntegrable _ _)).trans
    (gU hε.2.le (by norm_num) (by linarith)
     (Filter.Eventually.of_forall fun _ =>fZ (by linarith) fun _ _=>sq_nonneg _)
     (hco.intervalIntegrable_of_Icc hεR))
   have hge:=cX hUd hU'd hε.1 hεR hRp
   have hsbd : |∫ t in ε..R,((U ((R:ℂ)+I*(t:ℂ))).re*(U' ((R:ℂ)+I*(t:ℂ))).re -
    (U (((-R:ℝ):ℂ)+I*(t:ℂ))).re *(U' (((-R:ℝ):ℂ)+I*(t:ℂ))).re)| ≤
    2*(C₀^2*R^(-(2:ℝ)))*(2*R):=by
    have hn:=dz (a:=ε) (b:=R)
     (C:=2*(C₀^2*R^(-(2:ℝ)))) fun t ht=>by
      rw[ev hεR] at ht
      have htp:0 < t:=lt_of_lt_of_le hε.1 ht.1.le
      have h1:∀ sgn:ℝ,|sgn| = R → |(U ((sgn:ℂ)+I*(t:ℂ))).re *(U' ((sgn:ℂ)+I*(t:ℂ))).re| ≤ C₀^2*R^(-(2:ℝ)):=fun sgn hsgn=>by
       rw[abs_mul]
       exact(mul_le_mul (ea _) (ea _)
        (abs_nonneg _) (norm_nonneg _)).trans (hptR _ (by simp[htp])
        (by
         rw[← hsgn];simpa using
         ea ((sgn:ℂ)+I*(t:ℂ))))
      rw[dF]
      linarith [abs_sub
       ((U ((R:ℂ)+I*(t:ℂ))).re *(U' ((R:ℂ)+I*(t:ℂ))).re)
       ((U (((-R:ℝ):ℂ)+I*(t:ℂ))).re *(U' (((-R:ℝ):ℂ)+I*(t:ℂ))).re),
       h1 R (abs_of_pos hRp),h1 (-R) (by rw[abs_neg,abs_of_pos hRp])]
    rw[dF] at hn
    refine hn.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hsub:0≤R - ε:=sub_nonneg.2 hεR
    have heps:0<ε:=hε.1
    rw[abs_of_nonneg hsub];linarith
   have htbd : |∫ s in (-R)..R,(U ((s:ℂ)+I*(R:ℂ))).re*(U' ((s:ℂ)+I*(R:ℂ))).im| ≤C₀^2*R^(-(2:ℝ))*(2*R):=by
    have hn:=dz (a := -R) (b:=R)
     (C:=C₀^2*R^(-(2:ℝ))) fun s _=>by
      rw[dF,abs_mul]
      exact(mul_le_mul (ea _) (eb _)
       (abs_nonneg _) (norm_nonneg _)).trans (hptR ((s:ℂ)+I*(R:ℂ)) (by
        simp only[eR,dM,eY,e7,ff,dT,zero_mul,one_mul,zero_add]
        exact hRp)
       (by
        have h1:=eb ((s:ℂ)+I*(R:ℂ))
        simp only[eR,dM,eY,e7,ff,dT,zero_mul,one_mul,zero_add] at h1
        exact(le_abs_self R).trans h1))
    simpa only[dF,sub_neg_eq_add,abs_of_pos (by linarith:0<R+R),two_mul] using hn
   have h6:C₀^2*R^(-(2:ℝ))*(6*R)=6*C₀^2*R⁻¹:=by
    have hr:R^(-(2:ℝ))*R=R⁻¹:=by
     rw[← gB]
     conv_lhs=>arg 2;rw[← hX R]
     rw[← fh hRp];norm_num
    calc _ = 6*C₀^2*(R^(-(2:ℝ))*R):=by ring
     _ = _:=by rw[hr]
   linarith [le_abs_self (∫ t in ε..R,((U ((R:ℂ)+I*(t:ℂ))).re*(U' ((R:ℂ)+I*(t:ℂ))).re -
    (U (((-R:ℝ):ℂ)+I*(t:ℂ))).re *(U' (((-R:ℝ):ℂ)+I*(t:ℂ))).re)),
    neg_le_abs (∫ s in (-R)..R,(U ((s:ℂ)+I*(R:ℂ))).re*(U' ((s:ℂ)+I*(R:ℂ))).im)]
  have hbot_eq:∀ ε:ℝ,0<ε →(∫ s in (-R)..R,(U ((s:ℂ)+I*(ε:ℂ))).re *(U' ((s:ℂ)+I*(ε:ℂ))).im) =(∫ s in (-R)..R,F ((s:ℂ)+I*(ε:ℂ))/aQ x ((s:ℂ)+I*(ε:ℂ))).im:=by
   intro ε hε
   have he:Continuous (fun s:ℝ=>(s:ℂ)+I*(ε:ℂ)):=by fun_prop
   have hci:IntervalIntegrable
    (fun s:ℝ=>F ((s:ℂ)+I*(ε:ℂ)) /aQ x ((s:ℂ)+I*(ε:ℂ))) volume (-R) R :=
    ((hFc.comp_continuous he fun _=>by simp[hε.le]).div
     (continuous_iff_continuousAt.2 fun s =>(ar x fun _ =>al (by simp[hε]) _).continuousAt.comp he.continuousAt)
     fun _=>aF x _).intervalIntegrable _ _
   have kx:(∫ s in (-R)..R,F ((s:ℂ)+I*(ε:ℂ))/aQ x ((s:ℂ)+I*(ε:ℂ))).im =∫ s in (-R)..R,(F ((s:ℂ)+I*(ε:ℂ))/aQ x ((s:ℂ)+I*(ε:ℂ))).im :=(Complex.imCLM.intervalIntegral_comp_comm hci).symm
   rw[kx]
   exact dD fun s _=>by
    simp[F,U',mul_div_assoc]
  have ht_c:=(((bk hx hRx0 hFc).add
   (tendsto_finsetSum dO fun s _ =>bi hx s hFc)).add
   (bj hx hRp.le hFc)).congr'
   (Filter.Eventually.mono self_mem_nhdsWithin fun ε (hε:0<ε)=>(bO x R (by
    have he:Continuous (fun s:ℝ=>(s:ℂ)+I*(ε:ℂ)):=by fun_prop
    exact(hFc.comp_continuous he fun _=>by simp[hε.le]).div
     (continuous_iff_continuousAt.2 fun s =>(ar x fun _ =>al (by simp[hε]) _).continuousAt.comp he.continuousAt)
     fun _=>aF x _)).symm)
  have hFr:∀ r:ℝ,F (r:ℂ)=(((U (r:ℂ)).re*∑ i:Fin g,v i*dk x i r:ℝ):ℂ):=fun r=>by simp[F,Qv,aW]
  have jC:((I^(2*g+1))⁻¹ *∫ t in (0:ℝ)..Real.sqrt (O x 0+R),F ((O x 0 - t^2:ℝ):ℂ) *((2/√(∏ s:Fin (2*g), |O x 0 - t^2 - O x s.succ|):ℝ):ℂ)).im=0:=by
   have hzF:∀ t:ℝ,F ((O x 0 - t^2:ℝ):ℂ)=0:=fun t=>by
    have hur:(U ((O x 0 - t^2:ℝ):ℂ)).re=0:=by
     simp only[U,iy]
     refine e0 fun i _ => ?_
     rw[e6,dT,dM,zero_mul,sub_zero,f2,(ah hx i).2.2.2.2 _
      (by linarith [sq_nonneg t])]
     norm_num
    simp only[F,hur,fq,zero_mul]
   simp_rw [hzF,zero_mul,fA,mul_zero,Complex.zero_im]
  have jB:(∫ u in (0:ℝ)..Real.arctan (√R),F ((dJ u^2:ℝ):ℂ) *(((2*(1+dJ u^2)) /√(∏ k:Fin (2*g),(dJ u^2 - x k)):ℝ):ℂ)).im=0:=by
   simp_rw [hFr,← d2,dU,dM]
  have ju:(∑ s:Fin (2*g),(I^(2*g - s.1))⁻¹ *∫ φ in (0:ℝ)..Real.pi,F (aw x s φ:ℂ)/(aI x s φ:ℂ)).im =(1/4:ℝ)*∑ j:Fin g,∑ k:Fin g,v j*di x j k*v k:=by
   rw[iA,ch]
   have hev0:(∑ m:Fin g,((I^(2*g - 2*m.1))⁻¹ *∫ φ in (0:ℝ)..Real.pi,F (aw x ⟨2*m.1,dC m.2 ek⟩ φ:ℂ) /(aI x ⟨2*m.1,dC m.2 ek⟩ φ:ℂ)).im) =0:=e0 fun m _=>by
    simp_rw [show 2*g - 2*m.1=2*(g - m.1) by omega,bx,hFr,← e9,dU,← d2,dM]
   rw[hev0,zero_add]
   have htr:∀ r:Fin g,((I^(2*g - (aa r).1))⁻¹ *∫ φ in (0:ℝ)..Real.pi,F (aw x (aa r) φ:ℂ)/(aI x (aa r) φ:ℂ)).im =(1/4:ℝ)*∑ j:Fin g,∑ k:Fin g,if j.1 ≤ r.1 then v j*((-1 : ℝ)^(g - 1 - r.1)*2 *∫ φ in (0:ℝ)..Real.pi,dk x k (dr x r φ)/ds x r φ)*v k
    else 0:=fun r=>by
    obtain⟨hpt',hwt'⟩:=cO x r
    have hur:∀ φ:ℝ,(U (dr x r φ:ℂ)).re = -(1/2 : ℝ)*∑ j : Fin g,if j.1 ≤ r.1 then v j else 0:=fun φ=>by
     simp only[U,iy,dP]
     refine dE rfl fun j _ => ?_
     rw[e6,dT,dM,zero_mul,sub_zero,f2,(ah hx j).2.2.2.1 r _
      (ca hx r φ),show ((1/2:ℂ)).re=(1/2:ℝ) by norm_num]
     by_cases hjr : j.1 ≤ r.1
     · rw[if_pos hjr,if_neg (not_lt.2 hjr)];ring
     · rw[if_neg hjr,if_pos (not_le.1 hjr)];ring
    rw[show 2*g - (aa r).1=2*(g - 1 - r.1)+1 by
     have := r.2;simp[aa];omega,bu,hpt',hwt']
    simp_rw [hFr,hur,← e9,dU,
     show ∀ a b:ℝ,(-I*(a:ℂ)*(b:ℂ)).im = -a*b from
      fun _ _=>by simp[mul_assoc]]
    have hwc:=ck hx r
    have hcp:Continuous (dr x r):=by unfold dr;fun_prop
    have hik:∀ k∈(dO:Finset (Fin g)),IntervalIntegrable
     (fun φ=>v k*(dk x k (dr x r φ)/ds x r φ))
     volume 0 π:=fun k _=>by
     have hnp:Continuous (dk x k):=by unfold dk;fun_prop
     exact(continuous_const.mul ((hnp.comp hcp).div
      hwc.1 fun φ=>(hwc.2 φ).ne')).intervalIntegrable _ _
    have hp1:(∫ φ in (0:ℝ)..Real.pi, -(1/2 : ℝ)*(∑ j : Fin g,if j.1 ≤ r.1 then v j else 0) *(∑ k:Fin g,v k*dk x k (dr x r φ))/ds x r φ) = -(1/2 : ℝ)*(∑ j : Fin g,if j.1 ≤ r.1 then v j else 0) *∑ k:Fin g,v k *∫ φ in (0:ℝ)..Real.pi,dk x k (dr x r φ)/ds x r φ:=by
     simp_rw [mul_div_assoc]
     rw[dB]
     congr 1
     simp_rw [fF,mul_div_assoc]
     rw[e8 hik]
     exact dE rfl fun k _=>dB (v k) _
    rw[hp1]
    calc -(-1:ℝ)^(g - 1 - r.1) *(-(1/2 : ℝ)*(∑ j : Fin g,if j.1 ≤ r.1 then v j else 0) *∑ k:Fin g,v k *∫ φ in (0:ℝ)..Real.pi,dk x k (dr x r φ)/ds x r φ)
     = (1/4 : ℝ)*∑ j : Fin g,((if j.1 ≤ r.1 then v j else 0) *((-1:ℝ)^(g - 1 - r.1)*2) *∑ k:Fin g,v k *∫ φ in (0:ℝ)..Real.pi,dk x k (dr x r φ)/ds x r φ):=by rw[← ez,← ez];ring
     _ = _:=by
      congr 1;refine dE rfl fun j _ => ?_
      by_cases hjr : j.1 ≤ r.1
      · simp only[hjr,↓reduceIte,dP]
        exact dE rfl fun _ _=>by ring
      · simp[hjr]
   simp_rw [htr,← dP];congr 1
   rw[ij];refine dE rfl fun j _ => ?_
   rw[ij];refine dE rfl fun k _ => ?_
   simp only[di,dY,dP,ez]
   exact dE rfl fun _ _=>by split_ifs <;> ring
  have h1:=(Complex.continuous_im.continuousAt.tendsto.comp ht_c).congr'
   (Filter.Eventually.mono self_mem_nhdsWithin fun ε (hε:0<ε)=>(hbot_eq ε hε).symm)
  have h2:Tendsto
   (fun ε:ℝ=>(∫ s in (-R)..R,(U ((s:ℂ)+I*(ε:ℂ))).re *(U' ((s:ℂ)+I*(ε:ℂ))).im)+6*C₀^2*R⁻¹)
   (𝓝[>] 0)
   (𝓝 ((1/4:ℝ)*(∑ j:Fin g,∑ k:Fin g,v j*di x j k*v k) +
    6*C₀^2*R⁻¹)):=by
   have h1':Tendsto
    (fun ε:ℝ=>∫ s in (-R)..R,(U ((s:ℂ)+I*(ε:ℂ))).re *(U' ((s:ℂ)+I*(ε:ℂ))).im)
    (𝓝[>] 0)
    (𝓝 ((1/4:ℝ) *
     (∑ j:Fin g,∑ k:Fin g,v j*di x j k*v k))):=by
    refine h1.trans (le_of_eq ?_)
    congr 1
    rw[eR,eR,jC,ju,jB];ring
   exact h1'.add tendsto_const_nhds
  exact ge_of_tendsto h2
   (Filter.Eventually.mono (Ioo_mem_nhdsGT (by norm_num:(0:ℝ)<1/2)) j3)
 have htR:Tendsto
  (fun R:ℝ=>(1/4:ℝ) *(∑ j:Fin g,∑ k:Fin g,v j*di x j k*v k)+6*C₀^2*R⁻¹)
  atTop
  (𝓝 ((1/4:ℝ)*∑ j:Fin g,∑ k:Fin g,v j*di x j k*v k)):=by
  have h0:Tendsto (fun R:ℝ=>6*C₀^2*R⁻¹) atTop (𝓝 0):=by
   simpa only[mul_zero] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul (6*C₀^2)
  simpa only[add_zero] using h0.const_add _
 have hlim:E0≤(1/4:ℝ)*∑ j:Fin g,∑ k:Fin g,v j*di x j k*v k :=ge_of_tendsto htR ((eventually_ge_atTop (max R0 (-O x 0+2))).mono kJ)
 linarith
lemma aC {g:ℕ} (x:Fin (2*g)→ℝ)
 (hx:ad x) :
 IsUnit (dj x) ∧
 (∀ i j:Fin g,(-1:ℝ)^(g - j.1+1)*2 *(∫ φ in (0:ℝ)..Real.pi,dk x i (dd x j φ)/dh x j φ) =if j=i then 1 else 0) ∧
 ai (di x) ∧
 0<(di x).det ∧
 dl x=ab (di x) ∧
 (∀ i:Fin g,dm x i=1/2) ∧
 (∀ (z0:ℝ),0<z0→∀ i:Fin g,0<ac x z0 i∧ac x z0 i<1/2) ∧
 (∀ i:Fin g,dt x i=ac x 1 i ∧0<dt x i∧dt x i<1/2 ∧
  ∀ n:ℤ,2*dt x i≠(n:ℝ)):=by
 have hpd:=aB hx
 refine⟨bA hx,bs hx,hpd,(ce hpd).2,rfl,bH hx,fun z0 hz0 i=>cc hx hz0 i,fun i => ?_⟩
 have heq:dt x i=ac x 1 i:=by
  unfold dt ac;rw[Real.sqrt_one,Real.arctan_one]
 obtain⟨h0,h1⟩:=cc hx zero_lt_one i
 rw[← heq] at h0 h1
 refine⟨heq,h0,h1,fun n hn => ?_⟩
 have hiz0:(0:ℤ) < n:=by exact_mod_cast (show (0:ℝ) < (n:ℝ) by linarith)
 have hiz1:n < (1:ℤ):=by exact_mod_cast (show (n:ℝ) < (1:ℝ) by linarith)
 omega
end Stage2
section Stage3
open Complex Real Filter Topology MeasureTheory
lemma bL {g:ℕ} (S:Matrix (Fin g) (Fin g) ℝ)
 (z:Fin g→ℂ) :
 starRingEnd ℂ (de (ab S) z) =
  de (ab S) (fun j=>starRingEnd ℂ (z j)):=by
 have kg:∀ n:Fin g→ℤ,starRingEnd ℂ (ak (ab S) z n) =ak (ab S) (fun j=>starRingEnd ℂ (z j)) (-n):=by
  intro n
  simp only[ak,ab,dY,← gI,map_mul,map_add,map_sum,iC,f7,map_intCast,map_ofNat,Pi.neg_apply,iF]
  congr 1;ring
  simp only[neg_mul,mul_neg,neg_neg,fu];ring
 rw[aR,aR,
  show (starRingEnd ℂ) (∑' n:Fin g→ℤ,ak (ab S) z n) =∑' n:Fin g→ℤ,(starRingEnd ℂ) (ak (ab S) z n) from
   Complex.conjCLE.map_tsum,
  tsum_congr kg]
 exact(Equiv.neg (Fin g→ℤ)).tsum_eq
  (ak (ab S) fun j=>starRingEnd ℂ (z j))
lemma aT {g:ℕ} {S:Matrix (Fin g) (Fin g) ℝ}
 (hS:ai S) (v:Fin g→ℝ) :
 (de (ab S) (dg v)).im=0 ∧0<(de (ab S) (dg v)).re ∧
  de (ab S) (dg v)≠0:=by
 obtain⟨_,_,_,_,_,hpos,_⟩:=b9 S hS
 exact⟨(hpos v).2.1,(hpos v).1,(hpos v).2.2⟩
lemma cF {g:ℕ} {S:Matrix (Fin g) (Fin g) ℝ}
 (hS:ai S) (z:Fin g→ℂ) (k:Fin g) :
 starRingEnd ℂ (deriv (fun w:ℂ =>de (ab S) (dK z k w)) (z k)) =deriv (fun w:ℂ=>de (ab S)
  (dK (fun j=>starRingEnd ℂ (z j)) k w)) (starRingEnd ℂ (z k)):=by
 have hd1:=(aA hS z k).deriv
 have hd2:=(aA hS (fun j=>starRingEnd ℂ (z j)) k).deriv
 rw[hd1,hd2,
  show (starRingEnd ℂ) (∑' n:Fin g→ℤ,2*(π:ℂ)*I*(n k:ℂ)*ak (ab S) z n) =∑' n:Fin g→ℤ,(starRingEnd ℂ)
   (2*(π:ℂ)*I*(n k:ℂ)*ak (ab S) z n) from
   Complex.conjCLE.map_tsum]
 have kg:∀ n:Fin g→ℤ,starRingEnd ℂ (2*(π:ℂ)*I*(n k:ℂ) *ak (ab S) z n) =2*(π:ℂ)*I*(((-n) k:ℤ):ℂ) *ak (ab S) (fun j=>starRingEnd ℂ (z j)) (-n):=by
  intro n
  simp only[ak,ab,dY,← gI,map_mul,map_add,map_sum,iC,f7,map_intCast,map_ofNat,Pi.neg_apply,iF]
  congr 1
  · ring
  · congr 1
    simp only[neg_mul,mul_neg,neg_neg,fu];ring
 rw[tsum_congr kg]
 exact(Equiv.neg (Fin g→ℤ)).tsum_eq (fun n:Fin g→ℤ =>2*(π:ℂ)*I*(n k:ℂ) *ak (ab S) (fun j=>starRingEnd ℂ (z j)) n)
lemma b5 {g:ℕ} {S:Matrix (Fin g) (Fin g) ℝ}
 (hS:ai S) (z:Fin g→ℂ) (k:Fin g) :
 starRingEnd ℂ (df (ab S) z k) =
  df (ab S) (fun j=>starRingEnd ℂ (z j)) k:=by
 simp only[df,map_div₀,cF hS,bL S]
lemma bz {g:ℕ} {S:Matrix (Fin g) (Fin g) ℝ}
 (hS:ai S) (v:Fin g→ℝ) (k:Fin g) :
 (df (ab S) (dg v) k).im=0:=by
 have hc:=b5 hS (dg v) k
 have hv:(fun j:Fin g=>starRingEnd ℂ (dg v j))=dg v :=funext fun j=>f7 (v j)
 rw[hv] at hc
 exact Complex.conj_eq_iff_im.1 hc
noncomputable def av {g:ℕ} (S:Matrix (Fin g) (Fin g) ℝ) (m:Fin g)
 (vm:ℝ):ℂ :=
 d4 (-((π:ℂ)/4)*(S m m:ℂ)+I*(π:ℂ)*(vm:ℂ))
noncomputable def aN {g:ℕ} (S:Matrix (Fin g) (Fin g) ℝ) (m:Fin g)
 (v:Fin g→ℝ):ℂ :=
 av S m (v m)*de (ab S)
  (fun j=>(v j:ℂ)+(1/2:ℂ)*ab S m j)
lemma cq {g:ℕ} {S:Matrix (Fin g) (Fin g) ℝ}
 (hS:ai S) (m:Fin g) (v:Fin g→ℝ) :
 let B:=ab S
 let w:Fin g→ℂ:=fun j=>(v j:ℂ)+(1/2:ℂ)*B m j
 (aN S m v).im=0 ∧
 ((aN S m v).re:ℂ)=aN S m v ∧
 ((aN S m v).re=0↔de B w=0) ∧
 aN S m (fun j=>v j+if j=m then 1 else 0) = -aN S m v ∧
 (de B w≠0 →
  ∀ k : Fin g,(df B w k).im=if k=m then -π else 0):=by
 intro B w
 let em : Fin g→ℤ:=fun j=>if j=m then -1 else 0
 have hcw:(fun j:Fin g=>starRingEnd ℂ (w j)) =fun j=>w j+∑ k:Fin g,B j k*(em k:ℂ):=by
  ext j
  simp only[w,B,em,ab,dY,map_add,map_mul,f7,iC,map_div₀,map_one,map_ofNat,Int.cast_ite,iF,Int.cast_one,i0,mul_ite,mul_neg,mul_one,mul_zero,gd,dx,↓reduceIte,hS.1.apply m j]
  ring
 have him0:(aN S m v).im=0:=by
  refine Complex.conj_eq_iff_im.1 ?_
  simp only[aN,av,map_mul,← gI,bL S]
  change d4 _*de B (fun j=>starRingEnd ℂ (w j)) =d4 _*de B w
  rw[hcw,a5 hS.1 w em,← mul_assoc,← ep]
  congr 1;congr 1
  simp only[em,w,B,ab,dY,map_add,map_neg,map_mul,map_div₀,map_ofNat,f7,iC,Int.cast_ite,iF,Int.cast_one,i0,ite_mul,neg_mul,one_mul,zero_mul,mul_ite,mul_neg,mul_one,mul_zero,neg_ite,neg_neg,neg_zero,gd,dx,↓reduceIte]
  ring
 have hcoe:((aN S m v).re:ℂ)=aN S m v:=by
  apply en <;> simp[him0]
 have ke:(aN S m v).re=0↔de B w=0:=by
  rw[← Complex.ofReal_eq_zero,hcoe,aN,av,mul_eq_zero_iff_left (eU _)]
 have ko : aN S m (fun j=>v j+if j=m then 1 else 0) = -aN S m v:=by
  simp only[aN,av,↓reduceIte]
  have hsh : (fun j : Fin g=>(((v j+if j=m then (1 : ℝ) else 0) : ℝ) : ℂ) +(1/2:ℂ)*B m j) =fun j=>w j+((if j=m then (1 : ℤ) else 0 : ℤ) : ℂ):=by
   ext j;by_cases hj : j=m
   · simp[w,hj];ring
   · simp[w,hj]
  rw[hsh,aO]
  have hexp:d4 (-((π:ℂ)/4)*(S m m:ℂ) +I*(π:ℂ)*(((v m+1:ℝ):ℂ))) = -d4 (-((π:ℂ)/4)*(S m m:ℂ) +I*(π:ℂ)*(v m:ℂ)):=by
   rw[show -((π:ℂ)/4)*(S m m:ℂ) +I*(π:ℂ)*(((v m+1:ℝ):ℂ)) =(-((π:ℂ)/4)*(S m m:ℂ)+I*(π:ℂ)*(v m:ℂ)) +
    (π:ℂ)*I by push_cast;ring,
    ep,gL,mul_neg_one]
  rw[hexp,neg_mul]
 refine⟨him0,hcoe,ke,ko,fun hne k => ?_⟩
 have hcg:=b5 hS w k
 change starRingEnd ℂ (df B w k) =df B (fun j=>starRingEnd ℂ (w j)) k at hcg
 rw[hcw,bJ hS w hne em k] at hcg
 have him:=congrArg eP hcg
 by_cases hkm : k=m
 · subst hkm;simp[em] at him ⊢;linarith
 · simp[em,hkm] at him ⊢;linarith
lemma ao {g:ℕ} {x:Fin (2*g)→ℝ} (hx:ad x)
 (m:Fin g) :
 (∀ φ:ℝ,dd x m (φ+2*π)=dd x m φ ∧dh x m (φ+2*π)=dh x m φ ∧a6 x m (φ+2*π)=a6 x m φ) ∧
 (∀ φ:ℝ,dd x m (2*π - φ)=dd x m φ ∧dh x m (2*π - φ)=dh x m φ ∧a6 x m (2*π - φ) = -a6 x m φ) ∧
 (∀ φ:ℝ,(a6 x m φ)^2 =dd x m φ*∏ k:Fin (2*g),(dd x m φ - x k)) ∧
 (∀ φ1 φ2:ℝ,(dd x m φ1=dd x m φ2∧a6 x m φ1=a6 x m φ2) ↔∃ n:ℤ,φ1 - φ2=2*π*(n:ℝ)) ∧
 (∀ φ:ℝ,dd x m φ<0) ∧
 (∀ (m':Fin g) (φ φ':ℝ),m≠m'→dd x m φ≠dd x m' φ'):=by
 let iL:=ae m
 let iR:=aa m
 have hab:x iL < x iR:=hx.1 (show iL < iR by change 2*m.1 < 2*m.1+1;omega)
 have hper:∀ φ:ℝ,dd x m (φ+2*π)=dd x m φ ∧dh x m (φ+2*π)=dh x m φ ∧a6 x m (φ+2*π)=a6 x m φ:=fun φ=>by
  have hp:dd x m (φ+2*π)=dd x m φ:=by
   simp only[dd,Real.cos_add_two_pi]
  have hw:dh x m (φ+2*π)=dh x m φ:=by
   simp only[dh,hp]
  exact⟨hp,hw,by simp only[a6,hw,Real.sin_add_two_pi]⟩
 have ks:∀ φ:ℝ,dd x m (2*π - φ)=dd x m φ ∧dh x m (2*π - φ)=dh x m φ ∧a6 x m (2*π - φ) = -a6 x m φ:=fun φ=>by
  have hp:dd x m (2*π - φ)=dd x m φ:=by
   simp only[dd,Real.cos_two_pi_sub]
  have hw:dh x m (2*π - φ)=dh x m φ:=by
   simp only[dh,hp]
  exact⟨hp,hw,by simp only[a6,hw,Real.sin_two_pi_sub];ring⟩
 have hsq:∀ φ:ℝ,(a6 x m φ)^2 =dd x m φ*∏ k:Fin (2*g),(dd x m φ - x k):=fun φ=>by
  let z:=dd x m φ
  have hmem:=bh hx m φ
  have kG:z<0:=lt_of_le_of_lt hmem.2 (hx.2 iR)
  have hnn:0 ≤ |z| * ∏ k:Fin (2*g),if k.1=2*m.1∨k.1=2*m.1+1 then (1 : ℝ) else |z - x k| :=mul_nonneg (abs_nonneg z) (fd fun k _=>by
   by_cases hk : k.1=2*m.1∨k.1=2*m.1+1
   · rw[if_pos hk];exact zero_le_one
   · rw[if_neg hk];exact abs_nonneg _)
  have hsin2:((x iR - x iL)/2*dQ φ)^2 = -(z - x iL)*(z - x iR):=by
   have hc2:dQ φ^2=1 - dX φ^2:=Real.sin_sq φ
   have hzd:z=(x iL+x iR)/2+(x iR - x iL)/2*dX φ:=rfl
   rw[hzd,mul_pow,hc2];ring
  have h1:((-1:ℝ)^(g - m.1))^2=1:=by
   rw[← pow_mul,mul_comm];exact Even.neg_one_pow ⟨g - m.1,two_mul _⟩
  have hy2:(a6 x m φ)^2=((x iR - x iL)/2*dQ φ)^2 *(dh x m φ)^2:=by
   change ((-1:ℝ)^(g - m.1)*((x iR - x iL)/2*dQ φ) *dh x m φ)^2=_
   calc ((-1:ℝ)^(g - m.1)*((x iR - x iL)/2*dQ φ)*dh x m φ)^2
    = ((-1:ℝ)^(g - m.1))^2*((x iR - x iL)/2*dQ φ)^2 *(dh x m φ)^2:=by ring
    _ = _:=by rw[h1,one_mul]
  rw[hy2,hsin2,show (dh x m φ)^2=_ from eD hnn,abs_of_neg kG]
  have hpr:(∏ k:Fin (2*g),if k.1=2*m.1∨k.1=2*m.1+1 then (1 : ℝ) else |z - x k|) =∏ k:Fin (2*g),if k.1=2*m.1∨k.1=2*m.1+1 then (1 : ℝ) else (z - x k):=by
   have hsign:∀ k:Fin (2*g),(if k.1=2*m.1∨k.1=2*m.1+1 then (1 : ℝ) else |z - x k|) =(if 2*m.1+1 < k.1 then (-1 : ℝ) else 1) *(if k.1=2*m.1∨k.1=2*m.1+1 then (1 : ℝ) else (z - x k)):=by
    intro k
    by_cases hk : k.1=2*m.1∨k.1=2*m.1+1
    · rw[if_pos hk,if_pos hk,if_neg (by omega),one_mul]
    · rw[if_neg hk,if_neg hk]
      by_cases hgt : 2*m.1+1 < k.1
      · have hlt:z < x k:=lt_of_le_of_lt hmem.2 (hx.1 (show iR < k from hgt))
        rw[if_pos hgt,abs_of_neg (sub_neg.2 hlt)];ring
      · have hlt:x k < z:=lt_of_lt_of_le (hx.1 (show k < iL by
         change k.1<2*m.1;omega)) hmem.1
        rw[if_neg hgt,abs_of_pos (sub_pos.2 hlt),one_mul]
   simp_rw [hsign,eN]
   have hsp : (∏ k : Fin (2*g),if 2*m.1+1 < k.1 then (-1 : ℝ) else 1)=1:=by
    rw[← Finset.prod_filter,fj]
    have hce:(Finset.univ.filter fun k:Fin (2*g)=>2*m.1+1<k.1).card =2*(g - 1 - m.1):=by
     have :(Finset.univ.filter fun k:Fin (2*g)=>2*m.1+1<k.1) =it iR:=by ext k;simp[iR,aa,Fin.lt_def]
     rw[this,hB];change 2*g - 1 - (2*m.1+1)=_;omega
    rw[hce];exact Even.neg_one_pow ⟨g - 1 - m.1,two_mul _⟩
   rw[hsp,one_mul]
  rw[hpr]
  have hneLR:iL≠iR:=fun h=>by
   have := congrArg ia h;change 2*m.1=2*m.1+1 at this;omega
  have j8:(∏ k:Fin (2*g),(z - x k))=(z - x iL)*(z - x iR) *∏ k:Fin (2*g),if k.1=2*m.1∨k.1=2*m.1+1 then (1 : ℝ) else (z - x k):=by
   rw[← fC dO (fun k=>z - x k) (dx iL),← fC (Finset.univ.erase iL) (fun k=>z - x k)
    (Finset.mem_erase.2 ⟨hneLR.symm,dx iR⟩),← mul_assoc]
   congr 1
   refine(d8 rfl fun k hk => ?_).trans
    (Finset.prod_subset (iQ _) fun k _ hk => ?_)
   · have h1:=Finset.mem_erase.1 hk
     have h2:=Finset.mem_erase.1 h1.2
     exact(if_neg fun h=>h.elim (fun h0=>h2.1 (eK h0))
      (fun h0=>h1.1 (eK h0))).symm
   · simp only[hV,dx,and_true,not_and_or,Classical.not_not] at hk
     rcases hk with rfl | rfl
     · exact if_pos (Or.inr rfl)
     · exact if_pos (Or.inl rfl)
  change -(z - x iL)*(z - x iR)*(-z*_)=z*∏ k:Fin (2*g),(z - x k)
  rw[j8];ring
 have hinj:∀ φ1 φ2:ℝ,(dd x m φ1=dd x m φ2∧a6 x m φ1=a6 x m φ2) ↔∃ n:ℤ,φ1 - φ2=2*π*(n:ℝ):=fun φ1 φ2=>by
  constructor
  · rintro ⟨hp,hy⟩
    have hd:(x iR - x iL)/2≠0:=by linarith
    have hcos:dX φ1=dX φ2:=by
     change (x iL+x iR)/2+(x iR - x iL)/2*dX φ1 =(x iL+x iR)/2+(x iR - x iL)/2*dX φ2 at hp
     exact mul_left_cancel₀ hd (by linarith)
    have hweq:dh x m φ1=dh x m φ2:=by simp only[dh,hp]
    have hw0:dh x m φ2≠0:=((aH hx m).2 φ2).ne'
    have hp0:(-1:ℝ)^(g - m.1)≠0:=pow_ne_zero _ (by norm_num)
    have hsin:dQ φ1=dQ φ2:=by
     change (-1:ℝ)^(g - m.1)*((x iR - x iL)/2*dQ φ1)*dh x m φ1 =(-1:ℝ)^(g - m.1)*((x iR - x iL)/2*dQ φ2)*dh x m φ2 at hy
     rw[hweq] at hy
     exact mul_left_cancel₀ hd (mul_left_cancel₀ hp0 (mul_right_cancel₀ hw0 hy))
    have hexp:d4 ((φ1:ℂ)*I)=d4 ((φ2:ℂ)*I):=by
     rw[iU,iU,← iN,← iK,← iN,← iK,hcos,hsin]
    obtain⟨n,hn⟩:=Complex.exp_eq_exp_iff_exists_int.1 hexp
    refine⟨n,?_⟩
    have hni:(φ1:ℂ) - (φ2:ℂ)=2*(π:ℂ)*(n:ℂ):=mul_right_cancel₀ gu (by linear_combination hn)
    exact_mod_cast hni
  · rintro ⟨n,hn⟩
    have hexp:d4 ((φ1:ℂ)*I)=d4 ((φ2:ℂ)*I):=Complex.exp_eq_exp_iff_exists_int.2 ⟨n,by
     rw[show (φ1:ℂ)=(φ2:ℂ)+2*(π:ℂ)*(n:ℂ) from by
      have :φ1=φ2+2*π*(n:ℝ):=by linarith
      rw[this];push_cast;ring]
     ring⟩
    have hcos:dX φ1=dX φ2:=by
     have hr:=congrArg e3 hexp
     simp only[Complex.exp_ofReal_mul_I_re] at hr;exact hr
    have hsin:dQ φ1=dQ φ2:=by
     have hi:=congrArg eP hexp
     simp only[jc] at hi;exact hi
    have hp:dd x m φ1=dd x m φ2:=by simp only[dd,hcos]
    have hw:dh x m φ1=dh x m φ2:=by simp only[dh,hp]
    exact⟨hp,by simp only[a6,hw,hsin]⟩
 refine⟨hper,ks,hsq,hinj,fun φ=>lt_of_le_of_lt (bh hx m φ).2 (hx.2 iR),fun m' φ φ' hne heq => ?_⟩
 have h1:=bh hx m φ
 have h2:=bh hx m' φ'
 rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
 · have :x iR < x (ae m'):=hx.1 (show iR < ae m' by
    change 2*m.1+1<2*m'.1;omega)
   linarith [h1.2,h2.1]
 · have :x (aa m') < x iL:=hx.1 (show aa m' < iL by
    change 2*m'.1+1<2*m.1;omega)
   linarith [h2.2,h1.1]
lemma cm {g:ℕ} {x:Fin (2*g)→ℝ} (hx:ad x)
 (m:Fin g) {φ:ℝ} (hφ:φ∈ey (0:ℝ) π) :
 Tendsto (fun ε:ℝ=>aQ x ((dd x m φ:ℂ)+I*(ε:ℂ)))
  (𝓝[>] 0) (𝓝 (a6 x m φ:ℂ)):=by
 let r:=dd x m φ
 have hab:x (ae m)<x (aa m):=
  hx.1 (show ae m < aa m by change 2*m.1 < 2*m.1+1;omega)
 have hcos:dX φ∈ey (-1:ℝ) 1 :=⟨by rw[← ga];exact ei hφ.1.le le_rfl hφ.2,by rw[← fR];exact ei le_rfl hφ.2.le hφ.1⟩
 have hr:r∈ey (x (ae m)) (x (aa m)):=by
  have hrd:r=(x (ae m)+x (aa m))/2 +(x (aa m) - x (ae m))/2*dX φ:=rfl
  exact⟨by nlinarith [hcos.1],by nlinarith [hcos.2]⟩
 have hbm:=ax hx
 let sm:Fin (2*g):=⟨2*m.1,dC m.2 ek⟩
 have hbL:O x sm.castSucc=x (ae m):=an x sm.2
 have hbR:O x sm.succ=x (aa m):=
  an x (show 2*m.1+1 < 2*g by omega)
 have hne:∀ s:Fin (2*g+1),r≠O x s:=fun s h=>by
  rcases lt_or_ge s.1 (2*m.1+1) with hlt | hge
  · have :O x s≤x (ae m):=
     hbL ▸ hbm.monotone (show s≤sm.castSucc by change s.1≤2*m.1;omega)
    linarith [hr.1]
  · have :x (aa m)≤O x s :=hbR ▸ hbm.monotone (show sm.succ≤s from hge)
    linarith [hr.2]
 have j9:(Finset.univ.filter fun s:Fin (2*g+1)=>r<O x s).card =2*(g - m.1):=by
  have hfe:(Finset.univ.filter fun s:Fin (2*g+1)=>r<O x s) =it sm.castSucc:=by
   ext s;simp only[fk,dx,true_and,g2]
   constructor
   · intro hs;by_contra hle
     have := hbL ▸ hbm.monotone (not_lt.1 hle);linarith [hr.1]
   · intro hs
     have :x (aa m)≤O x s :=hbR ▸ hbm.monotone (show sm.succ≤s by
      change 2*m.1+1≤s.1;exact eO hs)
     linarith [hr.2]
  rw[hfe,hB];change 2*g - 2*m.1=_;omega
 have ht:=be x r hne
 rw[j9,pow_mul,gX] at ht
 have kA:∏ s:Fin (2*g+1),|r - O x s| = (a6 x m φ)^2:=by
  rw[(ao hx m).2.2.1 φ]
  have hsp:∏ s:Fin (2*g+1),|r - O x s| = |r| * ∏ k:Fin (2*g),|r - x k| := by
   rw[eT,az,sub_zero,mul_comm]
   congr 1;exact d8 rfl fun k _=>by
    have hk:O x k.castSucc=x k:=an x k.2;rw[hk]
  rw[hsp,← Finset.abs_prod,← abs_mul]
  exact abs_of_nonneg (by rw[← (ao hx m).2.2.1 φ];exact sq_nonneg _)
 have hsp:0<(x (aa m) - x (ae m))/2*dQ φ :=mul_pos (by linarith) (dV hφ.1 hφ.2)
 have hwp:0<dh x m φ:=(aH hx m).2 φ
 have hval:(-1:ℂ)^(g - m.1) *((√(∏ s:Fin (2*g+1),|r - O x s|):ℝ):ℂ) =(a6 x m φ:ℂ):=by
  rw[kA,Real.sqrt_sq_eq_abs]
  have habs : |a6 x m φ| =(x (aa m) - x (ae m))/2*dQ φ*dh x m φ:=by
   rw[show a6 x m φ=(-1:ℝ)^(g - m.1) *((x (aa m) - x (ae m))/2*dQ φ)*dh x m φ from rfl,abs_mul,abs_mul,abs_neg_one_pow,one_mul,abs_of_pos hsp,abs_of_pos hwp]
  rw[habs];simp only[a6,ae,aa];push_cast;ring
 rwa[hval] at ht
lemma aq {g:ℕ} {x:Fin (2*g)→ℝ} (hx:ad x)
 (m i:Fin g) :
 (∀ φ:ℝ,HasDerivAt (fun ψ=>af x m ψ i)
  (((((-1:ℝ)^(g - m.1+1)*dk x i (dd x m φ) /dh x m φ):ℝ):ℂ)) φ) ∧
 (∀ φ:ℝ,(af x m φ i).im=(1/2:ℝ)*di x m i) ∧
 (∀ φ:ℝ,af x m (φ+2*π) i =af x m φ i+if i=m then 1 else 0) ∧
 (∀ φ:ℝ,af x m (2*π - φ) i+af x m φ i =((if m.1 ≤ i.1 then (1 : ℤ) else 0 : ℤ) : ℂ)+dl x m i) ∧
 (∀ φ∈d3 (0:ℝ) π,af x m φ i=Z x (dd x m φ:ℂ) i) ∧
 (∀ φ∈d3 π (2*π),af x m φ i = -Z x (dd x m φ:ℂ) i +
  ((if m.1 ≤ i.1 then (1 : ℤ) else 0 : ℤ) : ℂ)+dl x m i):=by
 let fn:ℝ→ℝ:=fun ψ=>dk x i (dd x m ψ)/dh x m ψ
 have hwc:=aH hx m
 have hfnc:Continuous fn:=by
  have hpc:Continuous (dd x m):=by unfold dd;fun_prop
  have hqc:Continuous (fun ψ=>dk x i (dd x m ψ)):=by
   unfold dk;fun_prop
  exact hqc.div hwc.1 fun ψ=>(hwc.2 ψ).ne'
 have hfn_per:Function.Periodic fn (2*π):=fun ψ=>by
  obtain⟨hp,hw,_⟩:=(ao hx m).1 ψ
  simp only[fn,hp,hw]
 have hder_re:∀ φ:ℝ,HasDerivAt (fun ψ=>(af x m ψ i).re)
  ((-1:ℝ)^(g - m.1+1)*fn φ) φ:=fun φ=>by
  have hre:(fun ψ:ℝ=>(af x m ψ i).re)=fun ψ =>(if m.1 < i.1 then (1/2 : ℝ) else 0) +(-1:ℝ)^(g - m.1+1)*∫ t in (0:ℝ)..ψ,fn t:=by
   ext ψ;unfold af;simp only[f4,dT,e6,e7,ff,dM,zero_mul,one_mul,sub_zero,add_zero];rfl
  rw[hre]
  have hi:=fE (hfnc.intervalIntegrable 0 φ)
   (hfnc.stronglyMeasurableAtFilter volume (𝓝 φ)) hfnc.continuousAt
  simpa only[zero_add] using
   (hi.const_mul ((-1:ℝ)^(g - m.1+1))).const_add
    (if m.1 < i.1 then (1/2 : ℝ) else 0)
 have him:∀ φ:ℝ,(af x m φ i).im=(1/2:ℝ)*di x m i:=fun φ=>by
  unfold af;simp only[eR,dM,eY,e7,ff,dT,zero_mul,one_mul,zero_add]
 have hder:∀ φ:ℝ,HasDerivAt (fun ψ=>af x m ψ i)
  (((((-1:ℝ)^(g - m.1+1)*fn φ):ℝ):ℂ)) φ:=fun φ=>by
  have heq:(fun ψ=>af x m ψ i)=fun ψ =>(((af x m ψ i).re:ℝ):ℂ) +I*(((1/2:ℝ)*di x m i:ℝ):ℂ):=by
   ext ψ;apply en <;> simp[him ψ]
  rw[heq]
  have hc:HasDerivAt (fun ψ:ℝ=>(((af x m ψ i).re:ℝ):ℂ))
   (((((-1:ℝ)^(g - m.1+1)*fn φ):ℝ):ℂ)) φ :=
   (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt φ (hder_re φ)).congr_deriv rfl
  simpa only[add_zero] using
   hc.add_const (I*(((1/2:ℝ)*di x m i:ℝ):ℂ))
 have jI:(-1:ℝ)^(g - m.1+1)*(∫ ψ in (0:ℝ)..(2*π),fn ψ) =if i=m then 1 else 0:=by
  have j8:=dy
   (hfnc.intervalIntegrable (μ:=volume) 0 π)
   (hfnc.intervalIntegrable (μ:=volume) π (2*π))
  have h2:(∫ ψ in π..(2*π),fn ψ)=∫ ψ in (0:ℝ)..Real.pi,fn ψ:=by
   have hcv:=fM fn (2*π)
    (a:=(0:ℝ)) (b:=π)
   rw[sub_zero,show 2*π - π=π by ring] at hcv
   rw[← hcv];refine dD fun ψ _ => ?_
   obtain⟨hp,hw,_⟩:=(ao hx m).2.1 ψ
   simp only[fn,hp,hw]
  rw[← j8,h2,← two_mul,← mul_assoc,mul_comm _ (2:ℝ),mul_assoc]
  have hap:=bs hx i m
  rw[show (-1:ℝ)^(g - m.1+1)*2=2*(-1:ℝ)^(g - m.1+1) by ring] at hap
  rw[← mul_assoc,hap];by_cases hmi : m=i
  · rw[if_pos hmi,if_pos hmi.symm]
  · rw[if_neg hmi,if_neg (Ne.symm hmi)]
 have ky:∀ φ:ℝ,af x m (φ+2*π) i =af x m φ i+if i=m then 1 else 0:=fun φ=>by
  have hint:(∫ ψ in (0:ℝ)..(φ+2*π),fn ψ) =(∫ ψ in (0:ℝ)..(2*π),fn ψ)+∫ ψ in (0:ℝ)..φ,fn ψ:=by
   rw[← dy
    (hfnc.intervalIntegrable 0 (2*π))
    (hfnc.intervalIntegrable (2*π) (φ+2*π))]
   congr 1
   have hc:=fJ fn (2*π)
    (a:=(0:ℝ)) (b:=φ)
   rw[zero_add] at hc;rw[← hc]
   exact dD fun ψ _=>hfn_per ψ
  simp only[af,show ∀ ψ,dk x i (dd x m ψ)/dh x m ψ=fn ψ
   from fun _=>rfl,hint,mul_add,jI]
  by_cases him' : i=m
  · simp[him'];ring
  · simp[him']
 have ks:∀ φ:ℝ,af x m (2*π - φ) i+af x m φ i =((if m.1 ≤ i.1 then (1 : ℤ) else 0 : ℤ) : ℂ)+dl x m i:=fun φ=>by
  have hint:(∫ ψ in (0:ℝ)..(2*π - φ),fn ψ)+(∫ ψ in (0:ℝ)..φ,fn ψ) =∫ ψ in (0:ℝ)..(2*π),fn ψ:=by
   have hcv:=fM fn (2*π)
    (a:=(0:ℝ)) (b:=φ)
   rw[sub_zero] at hcv
   have href:(∫ ψ in (0:ℝ)..φ,fn ψ)=∫ ψ in (2*π - φ)..(2*π),fn ψ:=by
    have heq:(∫ ψ in (0:ℝ)..φ,fn ψ)=∫ ψ in (0:ℝ)..φ,fn (2*π - ψ):=dD fun ψ _=>by
     obtain⟨hp,hw,_⟩:=(ao hx m).2.1 ψ;simp only[fn,hp,hw]
    rw[heq,hcv]
   rw[href]
   exact dy
    (hfnc.intervalIntegrable 0 (2*π - φ))
    (hfnc.intervalIntegrable (2*π - φ) (2*π))
  have hsum_re : 2*(if m.1 < i.1 then (1/2 : ℝ) else 0)+(if i=m then (1 : ℝ) else 0) =if m.1 ≤ i.1 then 1 else 0:=by
   by_cases hlt : m.1 < i.1
   · rw[if_pos hlt,if_neg (fun h:i=m=>by subst h;omega),if_pos hlt.le];ring
   · by_cases heq : i=m
     · subst heq;simp
     · have hne':m.1≠i.1:=fun h=>heq (eK h.symm)
       rw[if_neg hlt,if_neg heq,if_neg (by omega)];ring
  apply en
  · simp only[af,dl,dY,f4,dT,e6,e7,ff,dM,Complex.intCast_re,
     show ∀ ψ,dk x i (dd x m ψ)/dh x m ψ=fn ψ from fun _=>rfl]
    have hmul:(-1:ℝ)^(g - m.1+1)*(∫ ψ in (0:ℝ)..(2*π - φ),fn ψ) +(-1 : ℝ)^(g - m.1+1)*(∫ ψ in (0 : ℝ)..φ,fn ψ)=if i=m then 1 else 0:=by
     rw[← mul_add,hint,jI]
    have hcast : (((if m.1 ≤ i.1 then (1 : ℤ) else 0) : ℤ) : ℝ) =if m.1 ≤ i.1 then 1 else 0:=by split_ifs <;> norm_num
    rw[hcast,← hsum_re];linarith
  · simp only[af,dl,dY,eR,dM,eY,e7,ff,dT,Complex.intCast_im]
    ring
 have kv:∀ φ∈d3 (0:ℝ) π,af x m φ i=Z x (dd x m φ:ℂ) i:=by
  obtain⟨_,_,hb_ov,hb_gap,_⟩:=ah hx i
  let sm:Fin (2*g):=⟨2*m.1,dC m.2 ek⟩
  have hbL:O x sm.castSucc=x (ae m):=an x sm.2
  have hbR:O x sm.succ=x (aa m):=
   an x (show 2*m.1+1 < 2*g by omega)
  have hab:x (ae m)<x (aa m):=
   hx.1 (show ae m < aa m by change 2*m.1 < 2*m.1+1;omega)
  have h0_eq:af x m 0 i=Z x (x (aa m):ℂ) i:=by
   have hreR:(Z x (x (aa m):ℂ) i).re =if m.1 < i.1 then 1/2 else 0 :=hb_gap m (x (aa m)) (by
    have := ca hx m 0
    have h0 : dr x m 0=if h : m.1+1 < g then
     x ⟨2*(m.1+1),dC h ek⟩ else 0:=by
     simp[dr];ring
    have hpi:dr x m π=x (aa m):=by
     simp[dr,aa];ring
    have hgp:=ca hx m π;rwa[hpi] at hgp)
   have himR:(Z x (x (aa m):ℂ) i).im =(1/2:ℝ)*di x m i :=hb_ov m (x (aa m)) ⟨hab.le,le_rfl⟩
   apply en
   · simp[af,hreR]
   · simp[af,himR]
  have hoo:∀ φ1∈ey (0:ℝ) π,∀ φ2∈ey (0:ℝ) π,φ1≤φ2 →Z x (dd x m φ1:ℂ) i - Z x (dd x m φ2:ℂ) i =af x m φ1 i - af x m φ2 i:=by
   intro φ1 hφ1 φ2 hφ2 h12
   have hmem:∀ ψ∈ey (0:ℝ) π,dd x m ψ∈ey (O x sm.castSucc) (O x sm.succ):=by
    intro ψ hψ;rw[hbL,hbR]
    have hc1 : -1<dX ψ:=by
     rw[← ga];exact ei hψ.1.le le_rfl hψ.2
    have hc2:dX ψ<1:=by
     rw[← fR];exact ei le_rfl hψ.2.le hψ.1
    have hop:dd x m ψ=(x (ae m)+x (aa m))/2 +(x (aa m) - x (ae m))/2*dX ψ:=rfl
    rw[hop];exact⟨by nlinarith,by nlinarith⟩
   have hle:dd x m φ2≤dd x m φ1:=by
    have hc:=fB hφ1.1.le hφ2.2.le h12
    change (x (ae m)+x (aa m))/2 +(x (aa m) - x (ae m))/2*dX φ2 ≤(x (ae m)+x (aa m))/2 +(x (aa m) - x (ae m))/2*dX φ1
    nlinarith
   have hsub:=b8 hx i sm (hmem φ2 hφ2) (hmem φ1 hφ1) hle
   rw[show 2*g - sm.1=2*(g - m.1) by change 2*g - 2*m.1=_;omega,bx] at hsub
   let G:ℝ→ℝ:=fun u =>dk x i u/√(∏ t:Fin (2*g+1),|u - O x t|)
   have hfix:(∫ u in dd x m φ2..dd x m φ1,G u)=∫ ψ in φ1..φ2,fn ψ:=by
    have hop_d:∀ ψ∈eE φ2 φ1,HasDerivAt (dd x m)
     (-((x (aa m) - x (ae m))/2*dQ ψ)) ψ:=fun ψ _=>by
     have hd:=((gV ψ).const_mul
      ((x (aa m) - x (ae m))/2)).const_add
      ((x (ae m)+x (aa m))/2)
     exact hd.congr_deriv (by ring)
    have hsq:∀ ψ∈ey (0:ℝ) π,√(∏ t:Fin (2*g+1),|dd x m ψ - O x t|) =((x (aa m) - x (ae m))/2*dQ ψ)*dh x m ψ:=by
     intro ψ hψ
     have hsp:0<(x (aa m) - x (ae m))/2*dQ ψ :=mul_pos (by linarith) (dV hψ.1 hψ.2)
     have hp:∏ t:Fin (2*g+1),|dd x m ψ - O x t| =(a6 x m ψ)^2:=by
      rw[(ao hx m).2.2.1 ψ,eT,az,sub_zero,mul_comm]
      have hpr:(∏ k:Fin (2*g),|dd x m ψ - O x k.castSucc|) =∏ k:Fin (2*g),|dd x m ψ - x k| :=d8 rfl fun k _=>by
       rw[show O x k.castSucc=x k from an x k.2]
      rw[hpr,← Finset.abs_prod,← abs_mul]
      exact abs_of_nonneg (by rw[← (ao hx m).2.2.1 ψ];exact sq_nonneg _)
     rw[hp,Real.sqrt_sq_eq_abs,show a6 x m ψ=(-1:ℝ)^(g - m.1) *((x (aa m) - x (ae m))/2*dQ ψ)*dh x m ψ from rfl,abs_mul,abs_mul,abs_neg_one_pow,one_mul,abs_of_pos hsp,abs_of_pos (hwc.2 ψ)]
    have hψmem:∀ ψ∈eE φ2 φ1,ψ∈ey (0:ℝ) π:=fun ψ hψ=>by
     rw[Set.uIcc_comm,ew h12] at hψ
     exact⟨lt_of_lt_of_le hφ1.1 hψ.1,lt_of_le_of_lt hψ.2 hφ2.2⟩
    have hGc:ContinuousOn G (dd x m '' eE φ2 φ1):=by
     rintro _ ⟨ψ,hψ,rfl⟩
     have hψo:=hψmem ψ hψ
     have hne:√(∏ t:Fin (2*g+1),|dd x m ψ - O x t|)≠0:=by
      rw[hsq ψ hψo]
      exact mul_ne_zero (mul_pos (by linarith)
       (dV hψo.1 hψo.2)).ne' (hwc.2 ψ).ne'
     have hqc:Continuous (dk x i):=by unfold dk;fun_prop
     have hdc:Continuous (fun u:ℝ =>√(∏ t:Fin (2*g+1),|u - O x t|)):=Continuous.sqrt (continuous_finsetProd dO fun t _ =>(continuous_id.sub continuous_const).abs)
     exact(hqc.continuousAt.div hdc.continuousAt hne).continuousWithinAt
    rw[← gQ hop_d (by fun_prop) hGc,dD fun ψ hψ=>show (G ∘ dd x m) ψ *(-((x (aa m) - x (ae m))/2*dQ ψ)) = -fn ψ by
     have hψo:=hψmem ψ hψ
     have hd0:(x (aa m) - x (ae m))/2*dQ ψ≠0 :=(mul_pos (by linarith) (dV hψo.1 hψo.2)).ne'
     simp only[gN,G,fn,hsq ψ hψo]
     have hsub0:x (aa m) - x (ae m)≠0:=sub_ne_zero.2 hab.ne'
     have hsin0:dQ ψ≠0:=(dV hψo.1 hψo.2).ne'
     field_simp [hsub0,hsin0,(hwc.2 ψ).ne'],
     eM,e1 φ1 φ2,neg_neg]
   rw[hsub,show (∫ u in dd x m φ2..dd x m φ1,dk x i u/√(∏ t:Fin (2*g+1),|u - O x t|)) =∫ ψ in φ1..φ2,fn ψ from hfix]
   have hadj:=dy
    (hfnc.intervalIntegrable (μ:=volume) 0 φ1)
    (hfnc.intervalIntegrable (μ:=volume) φ1 φ2)
   have hi12:(∫ ψ in φ1..φ2,fn ψ) =(∫ ψ in (0:ℝ)..φ2,fn ψ) - ∫ ψ in (0:ℝ)..φ1,fn ψ:=by linarith
   simp only[af,show ∀ ψ,dk x i (dd x m ψ)/dh x m ψ=fn ψ
    from fun _=>rfl,hi12,pow_succ]
   push_cast;ring
  have jQ:ContinuousOn (fun φ:ℝ =>Z x (dd x m φ:ℂ) i - af x m φ i) (d3 0 π):=by
   have hpc:Continuous (fun φ:ℝ=>(dd x m φ:ℂ)):=by
    unfold dd;fun_prop
   have h1:ContinuousOn (fun φ:ℝ=>Z x (dd x m φ:ℂ) i)
    (d3 0 π):=
    (aL hx i).comp hpc.continuousOn fun φ _=>by simp
   have h2:ContinuousOn (fun φ:ℝ=>af x m φ i) (d3 0 π):=(continuous_iff_continuousAt.2 fun φ=>(hder φ).continuousAt).continuousOn
   exact h1.sub h2
  have kp:∀ u∈ey (0:ℝ) π,∀ v∈ey (0:ℝ) π,u≤v →Z x (dd x m v:ℂ) i - af x m v i =Z x (dd x m u:ℂ) i - af x m u i :=fun u hu v hv huv=>by linear_combination -(hoo u hu v hv huv)
  have hcr:=bl ec
   (Complex.continuous_re.comp_continuousOn jQ)
   fun u hu v hv huv=>congrArg e3 (kp u hu v hv huv)
  have hci:=bl ec
   (Complex.continuous_im.comp_continuousOn jQ)
   fun u hu v hv huv=>congrArg eP (kp u hu v hv huv)
  have h0:Z x (dd x m 0:ℂ) i - af x m 0 i=0:=by
   have hp0:dd x m 0=x (aa m):=by simp[dd,aa];ring
   rw[hp0,h0_eq,sub_self]
  have h0_mem:(0:ℝ)∈d3 (0:ℝ) π:=⟨le_rfl,Real.pi_pos.le⟩
  intro φ hφ
  have hdeq:Z x (dd x m φ:ℂ) i - af x m φ i=0:=by
   apply en
   · change (Z x (dd x m φ:ℂ) i - af x m φ i).re=0
     have h:=(hcr φ hφ).trans (hcr 0 h0_mem).symm
     simp only[gN,h0,ja] at h;exact h
   · have h:=(hci φ hφ).trans (hci 0 h0_mem).symm
     simp only[gN,h0,Complex.zero_im] at h;exact h
  exact(sub_eq_zero.1 hdeq).symm
 refine⟨fun φ=>by simpa only[fn,mul_div_assoc] using hder φ,him,ky,ks,kv,fun φ hφ => ?_⟩
 have h2:2*π - φ∈d3 (0:ℝ) π:=⟨by linarith [hφ.2],by linarith [hφ.1]⟩
 have hr:=ks φ
 rw[kv (2*π - φ) h2,(ao hx m).2.1 φ |>.1] at hr
 linear_combination hr
lemma aZ {g:ℕ} {S:Matrix (Fin g) (Fin g) ℝ}
 (hS:ai S) (z0:Fin g→ℂ) :
 let B:=ab S
 HasFDerivAt (de B)
  (∑ k:Fin g,(gA (R:=ℂ) k).smulRight
   (deriv (fun w:ℂ=>de B (dK z0 k w)) (z0 k))) z0:=by
 intro B
 obtain⟨c,hc0,hc⟩:=aU hS
 let M:ℝ:=‖z0‖+1
 let f':(Fin g→ℤ)→(Fin g→ℂ)→(Fin g→ℂ) →L[ℂ] ℂ:=fun n z =>(∑ k:Fin g,(n k:ℂ) • gA (R:=ℂ) k).smulRight
  (2*(π:ℂ)*I*ak B z n)
 have hfd:∀ n z,HasFDerivAt (fun w=>ak B w n) (f' n z) z:=fun n z=>by
  let L:(Fin g→ℂ) →L[ℂ] ℂ:=(2*(π:ℂ)*I) •
   ∑ k:Fin g,(n k:ℂ) • gA (R:=ℂ) k
  let C0:ℂ:=I*(π:ℂ)*∑ j,∑ k,(n j:ℂ)*B j k*(n k:ℂ)
  have hL:HasFDerivAt (fun w:Fin g→ℂ=>C0+L w) L z :=((hasFDerivAt_const C0 z).add L.hasFDerivAt).congr_fderiv (zero_add L)
  have hte:(fun w=>ak B w n)=fun w=>d4 (C0+L w):=funext fun w=>by
   simp only[ak,C0,L,smul_apply,sum_apply,er,smul_eq_mul,mul_add,dP]
   congr 2;exact dE rfl fun k _=>by ring
  rw[hte];refine hL.cexp.congr_fderiv ?_;rw[← congrFun hte z]
  ext v;simp only[f',L,eo,smul_apply,sum_apply,er,smul_eq_mul];ring
 have hfb:∀ n,∀ z∈dA z0 1,‖f' n z‖≤2*π*aK (π*c) (2*π*M) 1 n:=fun n z hz=>by
  have hzm:∀ k,|(z k).im| ≤ M:=fun k=>(eb _).trans
   ((norm_le_pi_norm z k).trans (by
    have := norm_sub_norm_le z z0
    rw[d7,dist_eq_norm] at hz;dsimp[M];linarith))
  refine ContinuousLinearMap.opNorm_le_bound _
   (mul_nonneg (by
    positivity) (by
    simp only[aK];exact mul_nonneg (by positivity)
     (fd fun _ _=>eB _))) fun v => ?_
  simp only[f',eo,_root_.sum_apply,_root_.smul_apply,er,smul_eq_mul]
  have hs:‖∑ k:Fin g,(n k:ℂ)*v k‖≤(1+∑ k,|(n k:ℝ)|)*‖v‖:=by
   have h1:‖∑ k:Fin g,(n k:ℂ)*v k‖≤(∑ k,|(n k:ℝ)|)*‖v‖:=by
    rw[ez];refine(norm_sum_le _ _).trans (eh fun k _ => ?_)
    rw[norm_mul,fY]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v k) (abs_nonneg _)
   have h2:0≤∑ k:Fin g,|(n k:ℝ)| := dW fun _ _=>abs_nonneg _
   exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg v))
  have ht:=bc hc hzm n
  rw[norm_mul,norm_mul,norm_mul,eF,mul_one,norm_mul,eI,dN,dL Real.pi_pos.le]
  simp only[aK,pow_zero,one_mul,pow_one] at ht ⊢
  calc ‖∑ k,(n k:ℂ)*v k‖*(2*π*‖ak B z n‖)
   ≤ ((1+∑ k,|(n k:ℝ)|)*‖v‖) *(2*π*∏ j,gE (-(π*c)*(n j:ℝ)^2 +2*π*M * |(n j:ℝ)|)):=mul_le_mul hs (mul_le_mul_of_nonneg_left ht (by positivity)) (by positivity) (by positivity)
   _ = _:=by ring
 have hts:HasFDerivAt (fun z=>∑' n,ak B z n) (∑' n,f' n z0) z0 :=hasFDerivAt_tsum_of_isPreconnected
  ((aE (mul_pos ec hc0) (by positivity) 1).mul_left (2*π))
  el (convex_ball z0 1).isPreconnected (fun n z _=>hfd n z) hfb
  (dG zero_lt_one) (ci hS z0)
  (dG zero_lt_one)
 have hfc:(fun z=>∑' n,ak B z n)=de B :=funext fun z=>(aR B z).symm
 rw[hfc] at hts;refine hts.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
 have hs1:Summable fun n:Fin g→ℤ=>f' n z0 :=Summable.of_norm_bounded
  ((aE (mul_pos ec hc0) (by positivity) 1).mul_left (2*π))
  fun n=>hfb n z0 (dG zero_lt_one)
 rw[show (∑' n,f' n z0) v=∑' n,f' n z0 v from
  ((ContinuousLinearMap.apply ℂ ℂ v).map_tsum hs1)]
 simp only[f',eo,hW,hE,er,smul_eq_mul,ez,
  show ∀ (n:Fin g→ℤ) (k:Fin g),((n k:ℂ)*v k) *(2*(π:ℂ)*I*ak B z0 n) =v k*(2*(π:ℂ)*I*(n k:ℂ)*ak B z0 n) from
   fun _ _=>by ring]
 rw[Summable.tsum_finsetSum fun k _=>(Summable.of_norm_bounded
  ((aE (mul_pos ec hc0) (by positivity:0≤2*π*M) 1).mul_left (2*π*‖v k‖))
  fun n=>by
   have ht:=bc hc (fun j=>(eb _).trans
    ((norm_le_pi_norm z0 j).trans (lt_add_one ‖z0‖).le)) n
   have hnk : |(n k:ℝ)| ≤ 1+∑ j,|(n j:ℝ)| := by
    linarith [dS (f:=fun j:Fin g => |(n j:ℝ)|)
     (fun _ _=>abs_nonneg _) (dx k)]
   simp only[aK,pow_zero,one_mul,pow_one] at ht ⊢
   rw[norm_mul,norm_mul,norm_mul,norm_mul,norm_mul,eI,dN,dL Real.pi_pos.le,eF,mul_one,fY]
   have hm:=mul_le_mul hnk ht (norm_nonneg _)
    (by linarith [dW fun j (_:j∈dO)=>abs_nonneg (n j:ℝ)])
   have hm':2*π * |(n k:ℝ)| * ‖ak B z0 n‖ ≤2*π*((1+∑ j,|(n j:ℝ)|)*∏ j,gE (-(π*c)*(n j:ℝ)^2 +2*π*M * |(n j:ℝ)|)):=by
    rw[mul_assoc];exact mul_le_mul_of_nonneg_left hm (by positivity)
   exact(mul_le_mul_of_nonneg_left hm' (norm_nonneg (v k))).trans_eq (by
    rw[← mul_assoc (‖v k‖) (2*π),mul_comm (‖v k‖) (2*π),mul_assoc (2*π)]))]
 refine dE rfl fun k _ => ?_
 rw[tsum_mul_left,(aA hS z0 k).deriv]
lemma ay {g:ℕ} {S:Matrix (Fin g) (Fin g) ℝ}
 (hS:ai S) {f:ℂ→Fin g→ℂ} {f':Fin g→ℂ} {z:ℂ}
 (hf:∀ i:Fin g,HasDerivAt (fun w=>f w i) (f' i) z) :
 HasDerivAt (fun w=>de (ab S) (f w))
  (∑ k:Fin g,deriv (fun w=>de (ab S)
   (dK (f z) k w)) (f z k)*f' k) z:=by
 refine((aZ hS (f z)).comp_hasDerivAt z
  (hasDerivAt_pi.2 hf)).congr_deriv ?_
 simp only[FunLike.coe_sum,hP,eo,er,smul_eq_mul]
 exact dE rfl fun _ _=>mul_comm _ _
lemma cj {g:ℕ} {S:Matrix (Fin g) (Fin g) ℝ}
 (hS:ai S) {f:ℝ→Fin g→ℂ} {f':Fin g→ℂ} {t:ℝ}
 (hf:∀ i:Fin g,HasDerivAt (fun s=>f s i) (f' i) t) :
 HasDerivAt (fun s=>de (ab S) (f s))
  (∑ k:Fin g,deriv (fun w=>de (ab S)
   (dK (f t) k w)) (f t k)*f' k) t:=by
 refine(((aZ hS (f t)).restrictScalars ℝ).comp_hasDerivAt t
  (hasDerivAt_pi.2 hf)).congr_deriv ?_
 simp only[fH,FunLike.coe_sum,hP,eo,er,smul_eq_mul]
 exact dE rfl fun _ _=>mul_comm _ _
noncomputable def ag {g:ℕ} (x:Fin (2*g)→ℝ) (s:Fin g→ℝ)
 (m:Fin g) (φ:ℝ):ℝ :=
 (aN (di x) m (fun j=>(af x m φ j).re - s j)).re
lemma au {g:ℕ} {x:Fin (2*g)→ℝ} (hx:ad x)
 (s:Fin g→ℝ) (m:Fin g) :
 let S:=di x
 let B:=dl x
 (∀ φ:ℝ,(ag x s m φ:ℂ) =av S m ((af x m φ m).re - s m) *de B (fun j=>af x m φ j - (s j:ℂ))) ∧
 (∀ φ:ℝ,ag x s m φ=0 ↔de B (fun j=>af x m φ j - (s j:ℂ))=0) ∧
 (∀ φ:ℝ,ag x s m (φ+2*π) = -ag x s m φ) ∧
 Continuous (ag x s m) ∧
 (∃ φ∈iS (0:ℝ) (2*π),ag x s m φ=0) ∧
 (∀ φ:ℝ,DifferentiableAt ℝ (ag x s m) φ) ∧
 (∀ φ:ℝ,ag x s m φ=0 →((deriv (ag x s m) φ:ℝ):ℂ) =av S m ((af x m φ m).re - s m) *∑ k:Fin g,deriv (fun w:ℂ=>de B
  (dK (fun j=>af x m φ j - (s j:ℂ)) k w))
  (af x m φ k - (s k:ℂ)) *
  (((((-1:ℝ)^(g - m.1+1)*dk x k (dd x m φ) /
   dh x m φ):ℝ):ℂ))):=by
 intro S B
 have hS:=aB hx
 have hw_eq:∀ φ:ℝ,(fun j:Fin g =>(((af x m φ j).re - s j:ℝ):ℂ)+(1/2:ℂ)*ab S m j) =fun j=>af x m φ j - (s j:ℂ):=fun φ=>by
  ext j;apply en
  · simp[ab]
  · have him:=(aq hx m j).2.1 φ
    simp only[ab,dY,eR,gZ,dM,eY,e7,ff,dT,S]
    rw[him];norm_num
 have hcoe:∀ φ:ℝ,(ag x s m φ:ℂ) =av S m ((af x m φ m).re - s m) *de B (fun j=>af x m φ j - (s j:ℂ)):=fun φ=>by
  have hp:=(cq hS m (fun j=>(af x m φ j).re - s j)).2.1
  unfold ag;rw[hp];unfold aN;rw[hw_eq φ];rfl
 have ke:∀ φ:ℝ,ag x s m φ=0 ↔de B (fun j=>af x m φ j - (s j:ℂ))=0:=fun φ=>by
  rw[← Complex.ofReal_eq_zero,hcoe φ,av,mul_eq_zero_iff_left (eU _)]
 have ko:∀ φ:ℝ,ag x s m (φ+2*π) = -ag x s m φ:=fun φ=>by
  have hv:(fun j:Fin g=>(af x m (φ+2*π) j).re - s j) =fun j=>((af x m φ j).re - s j)+if j=m then 1 else 0:=by
   ext j
   have ha:=congrArg e3 ((aq hx m j).2.2.1 φ)
   by_cases hj : j=m <;> simp[hj] at ha ⊢ <;> linarith
  simp only[ag,hv,(cq hS m _).2.2.2.1,jg]
 have jo:∀ φ:ℝ,HasDerivAt (ag x s m)
  (av S m ((af x m φ m).re - s m) *(I*(π:ℂ) *(((((-1:ℝ)^(g - m.1+1)*dk x m (dd x m φ) /dh x m φ):ℝ):ℂ)) *de B (fun j=>af x m φ j - (s j:ℂ)) +∑ k:Fin g,deriv (fun w:ℂ=>de B
   (dK (fun j=>af x m φ j - (s j:ℂ)) k w))
   (af x m φ k - (s k:ℂ)) *
   (((((-1:ℝ)^(g - m.1+1)*dk x k (dd x m φ) /
    dh x m φ):ℝ):ℂ)))).re φ:=by
  intro φ
  let u':Fin g→ℂ:=fun k =>(((-1:ℝ)^(g - m.1+1)*dk x k (dd x m φ) /dh x m φ:ℝ):ℂ)
  have j4:HasDerivAt
   (fun ψ:ℝ=>de B (fun j=>af x m ψ j - (s j:ℂ)))
   (∑ k:Fin g,deriv (fun w:ℂ=>de B
    (dK (fun j=>af x m φ j - (s j:ℂ)) k w))
    (af x m φ k - (s k:ℂ))*u' k) φ:=by
   have jR:=aZ hS (fun j=>af x m φ j - (s j:ℂ))
   have hu_d:HasDerivAt (fun ψ:ℝ=>fun j:Fin g=>af x m ψ j - (s j:ℂ))
    u' φ:=hasDerivAt_pi.2 fun j =>
    ((aq hx m j).1 φ).sub_const (s j:ℂ)
   refine((jR.restrictScalars ℝ).comp_hasDerivAt φ hu_d).congr_deriv ?_
   simp only[fH,FunLike.coe_sum,hP,eo,er,smul_eq_mul]
   exact dE rfl fun _ _=>mul_comm _ _
  have hph_d:HasDerivAt (fun ψ:ℝ=>av S m ((af x m ψ m).re - s m))
   (av S m ((af x m φ m).re - s m) *
    (I*(π:ℂ)*u' m)) φ:=by
   have hrm:HasDerivAt (fun ψ:ℝ=>(((af x m ψ m).re - s m:ℝ):ℂ)) (u' m) φ:=by
    have h1:HasDerivAt (fun ψ:ℝ=>(af x m ψ m).re - s m)
     ((-1:ℝ)^(g - m.1+1)*dk x m (dd x m φ) /dh x m φ) φ :=
     (Complex.reCLM.hasFDerivAt.comp_hasDerivAt φ
      ((aq hx m m).1 φ)).sub_const (s m)
    exact(Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt φ h1).congr_deriv rfl
   have hlin:HasDerivAt (fun ψ:ℝ => -((π:ℂ)/4)*(S m m:ℂ) +I*(π:ℂ)*(((af x m ψ m).re - s m:ℝ):ℂ))
    (I*(π:ℂ)*u' m) φ:=by
    simpa only[zero_add] using
     (hrm.const_mul (I*(π:ℂ))).const_add
      (-((π:ℂ)/4)*(S m m:ℂ))
   exact hlin.cexp
  have kA:=hph_d.mul j4
  have hre:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt φ kA
  exact(hre.congr_of_eventuallyEq (Eventually.of_forall fun ψ=>by
   change ag x s m ψ=(av S m _*de B _).re
   rw[← hcoe ψ,dT])).congr_deriv
    (by rw[Complex.reCLM_apply];congr 1;dsimp only[u'];ring)
 have kj:Continuous (ag x s m):=continuous_iff_continuousAt.2 fun φ=>(jo φ).continuousAt
 have hex:∃ φ∈iS (0:ℝ) (2*π),ag x s m φ=0:=by
  have h2pi:0<2*π:=by positivity
  rcases lt_trichotomy (ag x s m 0) 0 with hlt | heq | hgt
  · have h2:0<ag x s m (2*π):=by
     have := ko 0;rw[zero_add] at this;linarith
    obtain⟨φ,hφ,hz⟩:=intermediate_value_Icc h2pi.le kj.continuousOn ⟨hlt.le,h2.le⟩
    exact⟨φ,⟨hφ.1,lt_of_le_of_ne hφ.2 fun h=>by rw[← h,hz] at h2;exact lt_irrefl 0 h2⟩,hz⟩
  · exact⟨0,⟨le_rfl,h2pi⟩,heq⟩
  · have h2:ag x s m (2*π)<0:=by
     have := ko 0;rw[zero_add] at this;linarith
    obtain⟨φ,hφ,hz⟩:=intermediate_value_Icc' h2pi.le kj.continuousOn ⟨h2.le,hgt.le⟩
    exact⟨φ,⟨hφ.1,lt_of_le_of_ne hφ.2 fun h=>by rw[← h,hz] at h2;exact lt_irrefl 0 h2⟩,hz⟩
 refine⟨hcoe,ke,ko,kj,hex,fun φ=>(jo φ).differentiableAt,fun φ hz => ?_⟩
 have hth0:de B (fun j=>af x m φ j - (s j:ℂ))=0:=(ke φ).1 hz
 have hd_re:=(jo φ).deriv
 rw[hth0,mul_zero,zero_add] at hd_re
 have hdC:HasDerivAt (fun ψ:ℝ=>(ag x s m ψ:ℂ))
  (av S m ((af x m φ m).re - s m) *∑ k:Fin g,deriv (fun w:ℂ=>de B
   (dK (fun j=>af x m φ j - (s j:ℂ)) k w))
   (af x m φ k - (s k:ℂ)) *
   (((((-1:ℝ)^(g - m.1+1)*dk x k (dd x m φ) /
    dh x m φ):ℝ):ℂ))) φ:=by
  have hd1:HasDerivAt (fun ψ:ℝ=>(ag x s m ψ:ℂ))
   ((deriv (ag x s m) φ:ℝ):ℂ) φ :=
   (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt φ (jo φ)).congr_deriv
    (by rw[(jo φ).deriv];rfl)
  have him0:(av S m ((af x m φ m).re - s m) *∑ k:Fin g,deriv (fun w:ℂ=>de B
   (dK (fun j=>af x m φ j - (s j:ℂ)) k w))
   (af x m φ k - (s k:ℂ)) *
   (((((-1:ℝ)^(g - m.1+1)*dk x k (dd x m φ) /
    dh x m φ):ℝ):ℂ))).im=0:=by
   have jR:=aZ hS (fun j=>af x m φ j - (s j:ℂ))
   have hu_d:HasDerivAt (fun ψ:ℝ=>fun j:Fin g=>af x m ψ j - (s j:ℂ))
    (fun k=>(((((-1:ℝ)^(g - m.1+1)*dk x k (dd x m φ) /dh x m φ):ℝ):ℂ))) φ :=
    hasDerivAt_pi.2 fun j=>((aq hx m j).1 φ).sub_const (s j:ℂ)
   have hth_r:=((jR.restrictScalars ℝ).comp_hasDerivAt φ hu_d).congr_deriv (by
    simp only[fH,FunLike.coe_sum,hP,eo,er,smul_eq_mul]
    exact dE rfl fun _ _=>mul_comm _ _)
   have hrm:HasDerivAt (fun ψ:ℝ=>(((af x m ψ m).re - s m:ℝ):ℂ))
    (((((-1:ℝ)^(g - m.1+1)*dk x m (dd x m φ) /
     dh x m φ):ℝ):ℂ)) φ:=by
    have h1:HasDerivAt (fun ψ:ℝ=>(af x m ψ m).re - s m)
     ((-1:ℝ)^(g - m.1+1)*dk x m (dd x m φ) /dh x m φ) φ :=
     (Complex.reCLM.hasFDerivAt.comp_hasDerivAt φ
      ((aq hx m m).1 φ)).sub_const (s m)
    exact(Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt φ h1).congr_deriv rfl
   have hph_r:HasDerivAt (fun ψ:ℝ=>av S m ((af x m ψ m).re - s m))
    (av S m ((af x m φ m).re - s m) *(I*(π:ℂ) *(((((-1:ℝ)^(g - m.1+1)*dk x m (dd x m φ) /
     dh x m φ):ℝ):ℂ)))) φ:=by
    have hl:HasDerivAt (fun ψ:ℝ => -((π:ℂ)/4)*(S m m:ℂ) +I*(π:ℂ)*(((af x m ψ m).re - s m:ℝ):ℂ))
     (I*(π:ℂ) *(((((-1:ℝ)^(g - m.1+1)*dk x m (dd x m φ) /
      dh x m φ):ℝ):ℂ))) φ:=by
     simpa only[zero_add] using
      (hrm.const_mul (I*(π:ℂ))).const_add
       (-((π:ℂ)/4)*(S m m:ℂ))
    exact hl.cexp
   have hp2:=((hph_r.mul hth_r).congr_of_eventuallyEq
    (Eventually.of_forall fun ψ=>hcoe ψ)).congr_deriv
    (by
     change av S m _*_*de B _+_ = _
     rw[hth0,mul_zero,zero_add])
   have hi:=(Complex.imCLM.hasFDerivAt.comp_hasDerivAt φ hp2).unique
    (hasDerivAt_const φ (0:ℝ))
   exact hi
  exact hd1.congr_deriv (by
   apply en
   · exact(dT _).trans hd_re
   · exact(dM _).trans him0.symm)
 have hof:HasDerivAt (fun ψ:ℝ=>(ag x s m ψ:ℂ))
  ((deriv (ag x s m) φ:ℝ):ℂ) φ :=
  (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt φ
   (jo φ).differentiableAt.hasDerivAt).congr_deriv rfl
 exact hof.unique hdC
lemma cb {f:ℂ→ℂ} {U:Set ℂ} {z0:ℂ}
 (hUo:IsOpen U) (hUc:IsPreconnected U) (hz0:z0∈U)
 (hf:DifferentiableOn ℂ f U) (hnz:∃ w∈U,f w≠0) :
 ∃ (n:ℕ) (G:ℂ→ℂ),DifferentiableOn ℂ G U∧G z0≠0 ∧
  ∀ z:ℂ,f z=(z - z0)^n*G z:=by
 have han:AnalyticOnNhd ℂ f U:=fun z hz=>hf.analyticAt (hUo.mem_nhds hz)
 obtain⟨p,hp⟩:=han z0 hz0
 have hp0:p≠0:=fun h=>by
  obtain⟨w,hw,hfw⟩:=hnz
  exact hfw (han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc hz0
   (hp.locally_zero_iff.2 h) hw)
 let G:ℂ→ℂ:=(Function.swap dslope z0)^[p.order] f
 have hfac:∀ z:ℂ,f z=(z - z0)^p.order*G z :=fun z=>hp.eq_pow_order_mul_iterate_dslope z
 refine⟨p.order,G,fun z hz => ?_,hp.iterate_dslope_fslope_ne_zero hp0,hfac⟩
 by_cases hze : z=z0
 · subst hze
   exact(hp.has_fpower_series_iterate_dslope_fslope p.order).hasFDerivAt.differentiableAt
    |>.differentiableWithinAt
 · have hda:=(hf.differentiableAt (hUo.mem_nhds hz)).div
    (((differentiableAt_id (x:=z)).sub_const z0).pow p.order)
    (pow_ne_zero p.order (sub_ne_zero.2 hze))
   exact(hda.congr_of_eventuallyEq ((eventually_ne_nhds hze).mono fun w hw =>(eq_div_iff (pow_ne_zero p.order (sub_ne_zero.2 hw))).2
    (by rw[mul_comm,← hfac w]))).differentiableWithinAt
lemma cp {f:ℂ→ℂ} {z0:ℂ} {δ:ℝ} (hδ:0<δ)
 (hf:DifferentiableOn ℂ f (dA z0 δ))
 (hnz:∃ w∈dA z0 δ,f w≠0) :
 ∃ (n:ℕ) (G:ℂ→ℂ),DifferentiableOn ℂ G (dA z0 δ)∧G z0≠0 ∧∀ z:ℂ,f z=(z - z0)^n*G z :=
 cb el (convex_ball z0 δ).isPreconnected
  (dG hδ) hf hnz
lemma cP {f:ℂ→ℂ} {z0 c₀:ℂ} {δ:ℝ} (hδ:0<δ)
 (hf:DifferentiableOn ℂ f (dA z0 δ)) (hc:c₀^2=f z0) (hne:f z0≠0) :
 ∃ (δ1:ℝ) (g:ℂ→ℂ),0<δ1∧δ1≤δ∧DifferentiableOn ℂ g (dA z0 δ1) ∧
  g z0=c₀∧∀ z∈dA z0 δ1,g z≠0∧(g z)^2=f z:=by
 have hc0:c₀≠0:=fun h=>hne (by rw[← hc,h,zero_pow two_ne_zero])
 have hca:ContinuousAt (fun z=>f z/f z0) z0 :=(hf.continuousOn.continuousAt (dH z0 hδ)).div_const _
 rw[Metric.continuousAt_iff] at hca
 obtain⟨r,hr,hball⟩:=hca (1/2) (by norm_num)
 let δ1:=min r δ
 have hδ1:0<δ1:=lt_min hr hδ
 let g:ℂ→ℂ:=fun z=>c₀*(f z/f z0)^(1/2:ℂ)
 have ku:∀ z∈dA z0 δ1,f z/f z0∈gr∧f z/f z0≠0:=by
  intro z hz
  have hd:‖f z/f z0 - 1‖<1/2:=by
   simpa[div_self hne,dist_eq_norm] using
    hball (lt_of_lt_of_le (Metric.mem_ball.1 hz) (min_le_left _ _))
  have hre:0<(f z/f z0).re:=by
   have := (ea (f z/f z0 - 1)).trans_lt hd
   rw[f2,Complex.one_re,abs_lt] at this;linarith
  exact⟨Complex.mem_slitPlane_iff.2 (Or.inl hre),fun h=>by simp[h] at hre⟩
 refine⟨δ1,g,hδ1,min_le_right _ _,fun z hz => ?_,by simp[g,div_self hne],fun z hz => ?_⟩
 · have hfd:DifferentiableAt ℂ (fun w=>f w/f z0) z := (hf.differentiableAt (dH z0 hδ |> fun _ =>Metric.isOpen_ball.mem_nhds (dI (min_le_right r δ) hz))).div_const _
   exact((hfd.cpow_const (ku z hz).1).const_mul c₀).differentiableWithinAt
 · obtain⟨_,hnz⟩:=ku z hz
   have hsq:((f z/f z0)^(1/2:ℂ))^2=f z/f z0:=by
    rw[je hnz,sq,← ep,
     show ed (f z/f z0)*(1/2:ℂ)+ed (f z/f z0)*(1/2:ℂ) =
      ed (f z/f z0) by ring,gb hnz]
   have hgsq:(g z)^2=f z:=by simp only[g,mul_pow,hsq,hc,mul_div_cancel₀ _ hne]
   exact⟨fun h=>hnz (by rw[← hgsq,h,zero_pow two_ne_zero,zero_div]),hgsq⟩
section
open Complex Filter Topology MeasureTheory Metric Set Finset
lemma ct {h:ℂ→ℂ} {z0:ℂ} {δ:ℝ} (hδ:0<δ)
 (hh:DifferentiableOn ℂ h (ball z0 δ)) (c₀:ℂ) :
 let r:=δ/2
 ∃ F:ℂ→ℂ,F z0=c₀∧∀ z∈ball z0 r,HasDerivAt F (h z) z:=by
 have hr:0<δ/2:=half_pos hδ
 have hxy:∀ p:ℂ,|p.re - z0.re| < δ/2 → |p.im - z0.im| < δ/2→p∈ball z0 δ :=fun p h1 h2=>mem_ball.2 (by
  rw[dist_eq_norm]
  have hsq:‖p - z0‖^2=(p.re - z0.re)^2+(p.im - z0.im)^2:=by
   rw[fo];simpa[sub_re,sub_im,sq] using eu (p - z0)
  nlinarith [sq_abs (p.re - z0.re),sq_abs (p.im - z0.im),norm_nonneg (p - z0),abs_nonneg (p.re - z0.re),abs_nonneg (p.im - z0.im)])
 have hbox:∀ {a b c d:ℂ},a∈ball z0 (δ/2)→b∈ball z0 (δ/2) →c∈ball z0 (δ/2)→d∈ball z0 (δ/2) →∀ p:ℂ,p.re∈uIcc a.re b.re→p.im∈uIcc c.im d.im→p∈ball z0 δ :=fun {a b c d} ha hb hc hd p hpr hpi=>hxy p (by
  have ha':=abs_lt.1 ((abs_re_le_norm (a - z0)).trans_lt (by rwa[mem_ball,dist_eq_norm] at ha))
  have hb':=abs_lt.1 ((abs_re_le_norm (b - z0)).trans_lt (by rwa[mem_ball,dist_eq_norm] at hb))
  simp only[sub_re] at ha' hb'
  rcases min_le_iff.1 hpr.1 with l | l <;> rcases le_max_iff.1 hpr.2 with r | r <;>
   exact abs_lt.2 ⟨by linarith,by linarith⟩) (by
  have hc':=abs_lt.1 ((abs_im_le_norm (c - z0)).trans_lt (by rwa[mem_ball,dist_eq_norm] at hc))
  have hd':=abs_lt.1 ((abs_im_le_norm (d - z0)).trans_lt (by rwa[mem_ball,dist_eq_norm] at hd))
  simp only[sub_im] at hc' hd'
  rcases min_le_iff.1 hpi.1 with l | l <;> rcases le_max_iff.1 hpi.2 with r | r <;>
   exact abs_lt.2 ⟨by linarith,by linarith⟩)
 have hhc:ContinuousOn h (ball z0 δ):=hh.continuousOn
 let F:ℂ→ℂ:=fun z=>c₀+((∫ u in z0.re..z.re,h (↑u + ↑z0.im*I)) +I*∫ v in z0.im..z.im,h (↑z.re + ↑v*I))
 refine⟨F,by simp[F],fun z hz=>hasDerivAt_iff_isLittleO.2
  (Asymptotics.isLittleO_iff.2 fun ε hε => ?_)⟩
 have hzd:z∈ball z0 δ:=ball_subset_ball (by linarith) hz
 obtain⟨η0,hη₀,hηc⟩:=Metric.continuousAt_iff.1
  ((hhc z hzd).continuousAt (Metric.isOpen_ball.mem_nhds hzd)) (ε/2) (half_pos hε)
 obtain⟨η1,hη₁,hηb⟩:=Metric.mem_nhds_iff.1 (Metric.isOpen_ball.mem_nhds hz)
 filter_upwards [ball_mem_nhds z (lt_min hη₁ (half_pos hη₀))] with w hw
 have hwb:w∈ball z0 (δ/2):=hηb (ball_subset_ball (min_le_left _ _) hw)
 have hwn:‖w - z‖<η0/2:=(by rwa[mem_ball,dist_eq_norm] at hw:‖w - z‖<_).trans_le (min_le_right _ _)
 have hi1:∀ a b y:ℝ,(∀ u∈uIcc a b,(↑u + ↑y*I:ℂ)∈ball z0 δ) →IntervalIntegrable (fun u:ℝ=>h (↑u + ↑y*I)) volume a b:=fun a b y hy =>(hhc.comp (continuous_ofReal.add continuous_const).continuousOn hy).intervalIntegrable
 have hi2:∀ a b r:ℝ,(∀ v∈uIcc a b,(↑r + ↑v*I:ℂ)∈ball z0 δ) →IntervalIntegrable (fun v:ℝ=>h (↑r + ↑v*I)) volume a b:=fun a b r hr' =>(hhc.comp (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousOn
  hr').intervalIntegrable
 have hz0b:z0∈ball z0 (δ/2):=mem_ball_self hr
 have hFsub:F w - F z=(∫ u in z.re..w.re,h (↑u + ↑z.im*I)) +I*∫ v in z.im..w.im,h (↑w.re + ↑v*I):=by
  have hsub_u:∀ a b:ℝ,a∈ball z0.re (δ/2)→b∈ball z0.re (δ/2) →∀ u∈uIcc a b,(↑u + ↑z0.im*I:ℂ)∈ball z0 δ:=fun a b ha hb u hu=>by
   have ha':=abs_lt.1 (by simpa[eH] using mem_ball.1 ha)
   have hb':=abs_lt.1 (by simpa[eH] using mem_ball.1 hb)
   rw[mem_ball,dist_eq_norm,show (↑u + ↑z0.im*I:ℂ) - z0=↑(u - z0.re) by
    apply en <;> simp,norm_real,dF]
   rcases min_le_iff.1 hu.1 with l | l <;> rcases le_max_iff.1 hu.2 with r | r <;>
    exact abs_lt.2 ⟨by linarith,by linarith⟩
  have hre_b:∀ p:ℂ,p∈ball z0 (δ/2)→p.re∈ball z0.re (δ/2):=fun p hp=>by
   rw[mem_ball,eH]
   exact(abs_re_le_norm (p - z0)).trans_lt (by rwa[mem_ball,dist_eq_norm] at hp)
  have h1:=dy
   (hi1 z0.re z.re z0.im (hsub_u _ _ (mem_ball_self hr) (hre_b z hz)))
   (hi1 z.re w.re z0.im (hsub_u _ _ (hre_b z hz) (hre_b w hwb)))
  have h2':=dy
   (hi2 z0.im z.im w.re fun v hv=>hbox hwb hwb hz0b hz _ (by simp) (by simpa using hv))
   (hi2 z.im w.im w.re fun v hv=>hbox hwb hwb hz hwb _ (by simp) (by simpa using hv))
  have h3:=fW
   h (↑z.re + ↑z0.im*I) (↑w.re + ↑z.im*I) ∅ countable_empty
   (hhc.mono fun p hp=>hbox hz hwb hz0b hz p (by simpa using hp.1) (by simpa using hp.2))
   fun p hp=>hh.differentiableAt (Metric.isOpen_ball.mem_nhds (hbox hz hwb hz0b hz p
    (Ioo_subset_Icc_self (by simpa using hp.1.1)) (Ioo_subset_Icc_self (by simpa using hp.1.2))))
  simp only[add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,mul_zero,sub_self,add_zero,add_im,mul_im,mul_one,zero_add,smul_eq_mul] at h3
  dsimp only[F];linear_combination -h1 - I*h2'+h3
 have hlin:(w - z) • h z=(∫ _ in z.re..w.re,h z)+I*∫ _ in z.im..w.im,h z:=by
  simp only[fx,real_smul,smul_eq_mul]
  rw[show w - z=↑(w.re - z.re)+I * ↑(w.im - z.im) by apply en <;> simp];ring
 have jp:F w - F z - (w - z) • h z =(∫ u in z.re..w.re,(h (↑u + ↑z.im*I) - h z)) +I*∫ v in z.im..w.im,(h (↑w.re + ↑v*I) - h z):=by
  rw[hFsub,hlin,et (hi1 _ _ _ fun u hu =>hbox hz hwb hz hz _ (by simpa using hu) (by simp)) intervalIntegrable_const,et (hi2 _ _ _ fun v hv =>hbox hwb hwb hz hwb _ (by simp) (by simpa using hv)) intervalIntegrable_const];ring
 have huabs:∀ {a b u:ℝ},u∈Set.uIoc a b → |u - a| ≤ |b - a| := fun {a b u} hu=>by
  rcases uIoc_subset_uIcc hu with ⟨l,r⟩
  rcases le_total a b with h | h
  · rw[min_eq_left h] at l;rw[max_eq_right h] at r;rw[abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)];linarith
  · rw[min_eq_right h] at l;rw[max_eq_left h] at r;rw[abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)];linarith
 have jY : |w.re - z.re| ≤ ‖w - z‖:=by simpa using abs_re_le_norm (w - z)
 have him_le : |w.im - z.im| ≤ ‖w - z‖:=by simpa using abs_im_le_norm (w - z)
 have hb1:‖∫ u in z.re..w.re,(h (↑u + ↑z.im*I) - h z)‖≤ε/2 * |w.re - z.re| :=dz fun u hu=>le_of_lt (by
  rw[← dist_eq_norm];refine hηc ?_
  rw[dist_eq_norm,show (↑u + ↑z.im*I:ℂ) - z=↑(u - z.re) by apply en <;> simp,norm_real,dF]
  exact(huabs hu).trans_lt (by linarith [jY]))
 have hb2:‖∫ v in z.im..w.im,(h (↑w.re + ↑v*I) - h z)‖≤ε/2 * |w.im - z.im| :=dz fun v hv=>le_of_lt (by
  rw[← dist_eq_norm];refine hηc ?_
  rw[dist_eq_norm,show (↑w.re + ↑v*I:ℂ) - z=↑(w.re - z.re) + ↑(v - z.im)*I by
   apply en <;> simp]
  exact((norm_add_le _ _).trans (by
   simp only[norm_real,norm_mul,norm_I,mul_one,dF]
   exact add_le_add_right (huabs hv) _)).trans_lt (by linarith [jY,him_le]))
 rw[jp];refine(norm_add_le _ _).trans ?_
 rw[norm_mul,norm_I,one_mul]
 linarith [mul_le_mul_of_nonneg_left jY (half_pos hε).le,mul_le_mul_of_nonneg_left him_le (half_pos hε).le]
end
lemma bE {g:ℕ} {x:Fin (2*g)→ℝ} (hx:ad x)
 {r₀:ℝ} (hne:∀ s:Fin (2*g+1),r₀≠O x s) :
 ∃ (δ:ℝ) (YLoc:ℂ→ℂ) (uLoc:ℂ→Fin g→ℂ),0<δ ∧DifferentiableOn ℂ YLoc (dA (r₀:ℂ) δ) ∧(∀ i:Fin g,∀ z∈dA (r₀:ℂ) δ,HasDerivAt (fun w=>uLoc w i) (am x i z/YLoc z) z) ∧(∀ z∈dA (r₀:ℂ) δ,YLoc z≠0 ∧(YLoc z)^2=∏ s:Fin (2*g+1),(z - (O x s:ℂ))) ∧
  (∀ z∈dA (r₀:ℂ) δ,0<z.im→YLoc z=aQ x z) ∧
  (∀ z∈dA (r₀:ℂ) δ,0≤z.im→uLoc z=Z x z):=by
 let P:ℂ→ℂ:=fun z=>∏ s:Fin (2*g+1),(z - (O x s:ℂ))
 let cnt:ℕ:=(Finset.univ.filter fun s:Fin (2*g+1)=>r₀<O x s).card
 let c₀:ℂ:=I^cnt*(√(∏ s:Fin (2*g+1),|r₀ - O x s|):ℂ)
 have hP0:P (r₀:ℂ)≠0:=Finset.prod_ne_zero_iff.2 fun s _ =>sub_ne_zero.2 fun h=>hne s (Complex.ofReal_inj.1 h)
 have hc0:c₀^2=P (r₀:ℂ):=by
  dsimp only[c₀,P];rw[mul_pow,← Complex.ofReal_pow,eD (fd fun _ _=>abs_nonneg _),← pow_mul,mul_comm cnt 2,pow_mul,gX,f6]
  rw[show ((-1 : ℂ)^cnt)=∏ s : Fin (2*g+1),if r₀ < O x s then (-1 : ℂ) else 1 by
   simp[cnt,io],← eN]
  refine d8 rfl fun s _ => ?_
  by_cases hs : r₀ < O x s
  · rw[if_pos hs,abs_of_neg (sub_neg.2 hs)];push_cast;ring
  · rw[if_neg hs,abs_of_pos (sub_pos.2 (lt_of_le_of_ne (not_lt.1 hs) (hne s).symm))];push_cast;ring
 have hts:Tendsto (fun ε:ℝ=>aQ x ((r₀:ℂ)+I*(ε:ℂ)))
  (𝓝[>] 0) (𝓝 c₀):=by
  have hp:=tendsto_finsetProd (s:=dO) fun s (_:s∈dO)=>bP (O x s) r₀ (hne s)
  have he : (∏ s : Fin (2*g+1),(if r₀ < O x s then I else (1 : ℂ)) *(√|r₀ - O x s| : ℂ))=c₀:=by
   dsimp only[c₀];rw[eN,← f6,(iI dO (by simp) fun a S ha ih=>by
    rw[fU ha,fU ha,fQ (abs_nonneg _),ih] :
    √(∏ s:Fin (2*g+1),|r₀ - O x s|) =∏ s:Fin (2*g+1),√|r₀ - O x s|)]
   congr 1;simp[cnt,io]
  rw[← he];exact hp
 obtain⟨δ1,Y,hδ1,_,hYd,hY0,hYnz⟩:=cP (f:=P) zero_lt_one
  (fun z _=>(DifferentiableAt.fun_finsetProd fun s _ =>differentiableAt_id.sub (differentiableAt_const _)).differentiableWithinAt) hc0 hP0
 have hYe:∀ z∈dA (r₀:ℂ) δ1,0<z.im→Y z=aQ x z:=by
  let U:=dA (r₀:ℂ) δ1∩{z:ℂ | 0<z.im}
  have hUc:IsPreconnected U :=((convex_ball (r₀:ℂ) δ1).inter (convex_halfSpace_im_gt 0)).isPreconnected
  let ε0:=δ1/2
  have hε0:0<ε0:=half_pos hδ1
  have hz0U:(r₀:ℂ)+I*(ε0:ℂ)∈U :=⟨by rw[d7,dist_eq_norm,add_sub_cancel_left,norm_mul,eF,one_mul,dN,dL hε0.le];exact half_lt_self hδ1,by simp[hε0]⟩
  have hq2:∀ z∈U,(Y z/aQ x z)^2=1:=fun z hz=>by
   have hsq:(aQ x z)^2=P z:=by
    unfold aQ;rw[← il]
    exact d8 rfl fun s _=>cu fun h =>(show 0 < z.im from hz.2).ne' (by rw[h,dM])
   rw[div_pow,(hYnz z hz.1).2,hsq,div_self (by rw[← hsq];exact pow_ne_zero 2 (aF x z))]
  have hcst:∀ z∈U,Y z/aQ x z=Y ((r₀:ℂ)+I*(ε0:ℂ)) /aQ x ((r₀:ℂ)+I*(ε0:ℂ)):=fun z hz=>by
   have hUo:IsOpen U:=Metric.isOpen_ball.inter (isOpen_lt continuous_const eW)
   have hd:∀ w∈U,HasDerivAt (fun ζ=>Y ζ/aQ x ζ) 0 w:=fun w hw=>by
    have h1:=((hYd.differentiableAt (Metric.isOpen_ball.mem_nhds hw.1)).div
     (ar x fun s=>al hw.2 _) (aF x w)).hasDerivAt
    have h2:=(h1.pow 2).unique (((hasDerivAt_const w (1:ℂ)).congr_of_eventuallyEq
     (Eventually.mono (hUo.mem_nhds hw) fun ζ hζ=>hq2 ζ hζ)))
    simp only[Nat.add_one_sub_one,pow_one,Nat.cast_ofNat] at h2
    exact h1.congr_deriv ((mul_eq_zero.1 h2).resolve_left
     (mul_ne_zero two_ne_zero (div_ne_zero (hYnz w hw.1).1 (aF x w))))
   exact hUo.is_const_of_deriv_eq_zero hUc
    (fun w hw=>(hd w hw).differentiableAt.differentiableWithinAt)
    (fun w hw=>(hd w hw).deriv) hz hz0U
  have h1:Y ((r₀:ℂ)+I*(ε0:ℂ)) /aQ x ((r₀:ℂ)+I*(ε0:ℂ))=1:=by
   have hlim:Tendsto (fun ε:ℝ=>Y ((r₀:ℂ)+I*(ε:ℂ)) /aQ x ((r₀:ℂ)+I*(ε:ℂ))) (𝓝[>] 0) (𝓝 1):=by
    rw[← div_self (hY0 ▸ (hYnz _ (dG hδ1)).1)]
    have hray:Continuous fun ε:ℝ=>(r₀:ℂ)+I*(ε:ℂ):=by fun_prop
    have hyc:Tendsto (fun ε:ℝ=>Y ((r₀:ℂ)+I*(ε:ℂ)))
     (𝓝[>] 0) (𝓝 c₀):=by
     rw[← hY0]
     have hrt:Tendsto (fun ε:ℝ=>(r₀:ℂ)+I*(ε:ℂ)) (𝓝 0) (𝓝 (r₀:ℂ)):=by
      simpa using (hray.continuousAt (x:=0)).tendsto
     exact((hYd.continuousOn.continuousAt
      (dH (r₀:ℂ) hδ1)).tendsto.comp hrt).mono_left nhdsWithin_le_nhds
    exact Tendsto.div hyc hts (hY0 ▸ (hYnz _ (dG hδ1)).1)
   exact(tendsto_nhds_unique hlim (tendsto_const_nhds.congr'
    (eventually_nhdsWithin_iff.2 (Eventually.mono (Iio_mem_nhds hδ1) fun ε hε (hεp:0<ε)=>(hcst ((r₀:ℂ)+I*(ε:ℂ))
     ⟨by rw[d7,dist_eq_norm,add_sub_cancel_left,norm_mul,eF,one_mul,dN,dL hεp.le];exact hε,by simp[hεp]⟩).symm)))).symm
  exact fun z hz him=>(div_eq_one_iff_eq (aF x z)).1 ((hcst z ⟨hz,him⟩).trans h1)
 have hpr:∀ i:Fin g,∃ F:ℂ→ℂ,F (r₀:ℂ)=Z x (r₀:ℂ) i ∧∀ z∈dA (r₀:ℂ) (δ1/2),HasDerivAt F (am x i z/Y z) z:=fun i =>ct hδ1 ((DifferentiableOn.div
  (fun z _=>(ap x i z).differentiableWithinAt) hYd
  fun z hz=>(hYnz z hz).1)) (Z x (r₀:ℂ) i)
 choose F hF0 hFd using hpr
 let δ:=δ1/2
 have hδ:0<δ:=half_pos hδ1
 have hsub:dA (r₀:ℂ) δ⊆dA (r₀:ℂ) δ1 :=dI (half_le_self hδ1.le)
 refine⟨δ,Y,fun z i=>F i z,hδ,hYd.mono hsub,fun i z hz=>hFd i z hz,fun z hz=>hYnz z (hsub hz),fun z hz=>hYe z (hsub hz),fun z hz him=>funext fun i => ?_⟩
 let V:=dA (r₀:ℂ) δ∩{w:ℂ | 0<w.im}
 have kw:∀ w∈V,HasDerivAt (fun ζ=>F i ζ - Z x ζ i) 0 w:=fun w hw =>((hFd i w hw.1).sub (aY hx i hw.2)).congr_deriv
  (by rw[hYe w (hsub hw.1) hw.2,sub_self])
 have hcst:∀ w∈V,F i w - Z x w i =F i ((r₀:ℂ)+I*((δ/2:ℝ):ℂ)) -
  Z x ((r₀:ℂ)+I*((δ/2:ℝ):ℂ)) i:=fun w hw =>
  IsOpen.is_const_of_deriv_eq_zero
   (Metric.isOpen_ball.inter (isOpen_lt continuous_const eW))
   ((convex_ball (r₀:ℂ) δ).inter (convex_halfSpace_im_gt 0)).isPreconnected
   (fun ζ hζ=>(kw ζ hζ).differentiableAt.differentiableWithinAt)
   (fun ζ hζ=>(kw ζ hζ).deriv) hw
   ⟨by rw[d7,dist_eq_norm,add_sub_cancel_left,norm_mul,eF,one_mul,dN,dL (half_pos hδ).le];exact half_lt_self hδ,by simp[half_pos hδ]⟩
 have hcD:ContinuousOn (fun ζ=>F i ζ - Z x ζ i)
  (dA (r₀:ℂ) δ∩{w:ℂ | 0≤w.im}):=
  ContinuousOn.sub (fun ζ hζ=>(hFd i ζ hζ.1).continuousAt.continuousWithinAt)
   ((aL hx i).mono Set.inter_subset_right)
 have kr:∀ w:ℂ,w∈dA (r₀:ℂ) δ→∀ ε:ℝ,0<ε →ε<δ - dist w (r₀:ℂ)→w+I*(ε:ℂ)∈dA (r₀:ℂ) δ :=fun w _ ε hεp hε=>by
  rw[d7,dist_eq_norm,show w+I*(ε:ℂ) - (r₀:ℂ) =
   (w - (r₀:ℂ))+I*(ε:ℂ) by ring]
  refine(norm_add_le _ _).trans_lt ?_
  rw[norm_mul,eF,one_mul,dN,dL hεp.le,← dist_eq_norm];linarith
 have hc0':F i ((r₀:ℂ)+I*((δ/2:ℝ):ℂ)) -
  Z x ((r₀:ℂ)+I*((δ/2:ℝ):ℂ)) i=0:=by
  have ht:Tendsto (fun ε:ℝ=>F i ((r₀:ℂ)+I*(ε:ℂ)) -
   Z x ((r₀:ℂ)+I*(ε:ℂ)) i)
   (𝓝[>] 0) (𝓝 0):=by
   have h0m:(r₀:ℂ)∈dA (r₀:ℂ) δ∩{w:ℂ | 0≤w.im}:=⟨dG hδ,by simp⟩
   have h0v:F i (r₀:ℂ) - Z x (r₀:ℂ) i=0:=sub_eq_zero.2 (hF0 i)
   have hray:Continuous fun ε:ℝ=>(r₀:ℂ)+I*(ε:ℂ):=by fun_prop
   rw[← h0v];exact(hcD _ h0m).tendsto.comp (tendsto_nhdsWithin_iff.2
    ⟨by simpa using (hray.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds,eventually_nhdsWithin_iff.2 (Eventually.mono (Iio_mem_nhds hδ) fun ε hε (hεp:0<ε)=>⟨kr (r₀:ℂ) (dG hδ) ε hεp (by simpa using hε),by simp[hεp.le]⟩)⟩)
  exact(tendsto_nhds_unique ht (tendsto_const_nhds.congr'
   (eventually_nhdsWithin_iff.2 (Eventually.mono (Iio_mem_nhds hδ) fun ε hε (hεp:0<ε)=>(hcst ((r₀:ℂ)+I*(ε:ℂ))
    ⟨kr (r₀:ℂ) (dG hδ) ε hεp (by simpa using hε),by simp[hεp]⟩).symm)))).symm
 have hcl:∀ w∈dA (r₀:ℂ) δ,0≤w.im→F i w - Z x w i=0 :=fun w hw hw0=>by
  have hray:Continuous fun ε:ℝ=>w+I*(ε:ℂ):=by fun_prop
  have hlim:Tendsto (fun ε:ℝ=>F i (w+I*(ε:ℂ)) -
   Z x (w+I*(ε:ℂ)) i)
   (𝓝[>] 0) (𝓝 (F i w - Z x w i)):=
   (hcD w ⟨hw,hw0⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
    ⟨by
     simpa using (hray.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds,eventually_nhdsWithin_iff.2 (Eventually.mono
     (Iio_mem_nhds (sub_pos.2 (Metric.mem_ball.1 hw))) fun ε hε (hεp:0<ε)=>
     ⟨kr w hw ε hεp hε,by simp;linarith⟩)⟩)
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr'
   (eventually_nhdsWithin_iff.2 (Eventually.mono
    (Iio_mem_nhds (sub_pos.2 (Metric.mem_ball.1 hw))) fun ε hε (hεp:0<ε)=>
    ((hcst _ ⟨kr w hw ε hεp hε,by simp;linarith⟩).trans hc0').symm)))
 exact sub_eq_zero.1 (hcl z hz him)
lemma bR {g:ℕ} {x:Fin (2*g)→ℝ} (hx:ad x)
 (s0:Fin (2*g+1)) :
 let r₀:=O x s0
 ∃ (δ:ℝ) (SLoc:ℂ→ℂ) (uLoc:ℂ→Fin g→ℂ),0<δ ∧DifferentiableOn ℂ SLoc (dA 0 δ) ∧(∀ i:Fin g,∀ w∈dA (0:ℂ) δ,HasDerivAt (fun ζ=>uLoc ζ i) (2*am x i ((r₀:ℂ)+w^2)/SLoc w) w) ∧(∀ w∈dA (0:ℂ) δ,SLoc w≠0∧SLoc (-w)=SLoc w ∧
  (SLoc w)^2=∏ s∈Finset.univ.erase s0,((r₀:ℂ)+w^2 - (O x s:ℂ))) ∧
  (∀ w∈dA (0:ℂ) δ,0<w.re→0<w.im →w*SLoc w=aQ x ((r₀:ℂ)+w^2)) ∧
  (∀ w∈dA (0:ℂ) δ,0≤w.re→0≤w.im →uLoc w=Z x ((r₀:ℂ)+w^2)) ∧
  (∀ (i:Fin g),∀ w∈dA (0:ℂ) δ,
   uLoc (-w) i - Z x (r₀:ℂ) i = -(uLoc w i - Z x (r₀:ℂ) i)):=by
 intro r₀
 let E:=Finset.univ.erase s0
 let Q:ℂ→ℂ:=fun z=>∏ s∈E,(z - (O x s:ℂ))
 have hbm:StrictMono (O x):=ax hx
 have hne:∀ s∈E,r₀≠O x s:=fun s hs h =>(Finset.mem_erase.1 hs).1 (hbm.injective h).symm
 let cnt:ℕ:=(E.filter fun s=>r₀<O x s).card
 let c₀:ℂ:=I^cnt*(√(∏ s∈E,|r₀ - O x s|):ℂ)
 have hQ0:Q (r₀:ℂ)≠0:=Finset.prod_ne_zero_iff.2 fun s hs =>sub_ne_zero.2 fun h=>hne s hs (Complex.ofReal_inj.1 h)
 have hc0:c₀^2=Q (r₀:ℂ):=by
  dsimp only[c₀,Q];rw[mul_pow,← Complex.ofReal_pow,eD (fd fun _ _=>abs_nonneg _),← pow_mul,mul_comm cnt 2,pow_mul,gX,f6,
   show ((-1 : ℂ)^cnt)=∏ s∈E,if r₀ < O x s then (-1 : ℂ) else 1 by
    simp[cnt,io],← eN]
  refine d8 rfl fun s hs => ?_
  by_cases h : r₀ < O x s
  · rw[if_pos h,abs_of_neg (sub_neg.2 h)];push_cast;ring
  · rw[if_neg h,abs_of_pos (sub_pos.2 (lt_of_le_of_ne (not_lt.1 h) (hne s hs).symm))]
    push_cast;ring
 obtain⟨ρ,G,hρ,_,hGd,hG0,hGnz⟩:=cP (f:=Q) zero_lt_one
  (fun z _=>(DifferentiableAt.fun_finsetProd fun s _ =>differentiableAt_id.sub (differentiableAt_const _)).differentiableWithinAt) hc0 hQ0
 let δ1 := √ρ
 have hδ1:0<δ1:=Real.sqrt_pos.2 hρ
 have hwb:∀ {w:ℂ},w∈dA (0:ℂ) δ1→(r₀:ℂ)+w^2∈dA (r₀:ℂ) ρ :=fun {w} hw=>by
  rw[d7,dist_eq_norm,add_sub_cancel_left,norm_pow]
  rw[d7,dist_zero_right] at hw
  exact(pow_lt_pow_left₀ hw (norm_nonneg w) two_ne_zero).trans_eq (eD hρ.le)
 let S:ℂ→ℂ:=fun w=>G ((r₀:ℂ)+w^2)
 have hSd:DifferentiableOn ℂ S (dA 0 δ1):=fun w hw =>((hGd.differentiableAt (Metric.isOpen_ball.mem_nhds (hwb hw))).comp w
  (by fun_prop)).differentiableWithinAt
 have hSnz:∀ w∈dA (0:ℂ) δ1,S w≠0∧S (-w)=S w ∧(S w)^2=Q ((r₀:ℂ)+w^2):=fun w hw =>⟨(hGnz _ (hwb hw)).1,by simp[S],(hGnz _ (hwb hw)).2⟩
 have hSe:∀ w∈dA (0:ℂ) δ1,0<w.re→0<w.im →w*S w=aQ x ((r₀:ℂ)+w^2):=by
  let U:Set ℂ:=dA (0:ℂ) δ1∩{w:ℂ | 0<w.re∧0<w.im}
  have hwim:∀ w:ℂ,0<w.re→0<w.im→0<((r₀:ℂ)+w^2).im:=fun w hr hi=>by
   simp[sq,mul_im];nlinarith
  have hhf:∀ w:ℂ,0<w.re→0<w.im→aP r₀ ((r₀:ℂ)+w^2)=w:=fun w hr hi=>by
   have hsq:(aP r₀ ((r₀:ℂ)+w^2))^2=w^2 :=(cu (a:=r₀) (z:=(r₀:ℂ)+w^2) fun h =>(hwim w hr hi).ne' (by rw[h,dM])).trans (add_sub_cancel_left _ _)
   rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
   · exact h
   · exfalso
     have h1:0<(aP r₀ ((r₀:ℂ)+w^2)).re:=by
      dsimp[aP];rw[add_sub_cancel_left,iB,e6,eY]
      simp only[one_div,inv_re,inv_im,re_ofNat,im_ofNat,normSq_ofNat,zero_div,neg_zero,log_re,log_im,sub_zero,
       zero_mul,add_zero]
      have hwi:0<(w^2).im:=by simp[sq,mul_im];nlinarith
      have ha : -π<(w^2).arg∧(w^2).arg<π :=⟨Complex.neg_pi_lt_arg _,(iV _).lt_of_ne fun he=>hwi.ne' (Complex.arg_eq_pi_iff.1 he).2⟩
      exact mul_pos (iv _) (fi
       ⟨by linarith [ha.1],by linarith [ha.2]⟩)
     rw[h,neg_re] at h1;linarith
  have hGe:∀ w∈U,S w=∏ s∈E,aP (O x s) ((r₀:ℂ)+w^2):=by
   let P2:ℂ→ℂ:=fun w=>∏ s∈E,aP (O x s) ((r₀:ℂ)+w^2)
   have hUc:IsPreconnected U:=((convex_ball (0:ℂ) δ1).inter
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0))).isPreconnected
   have hUo:IsOpen U:=Metric.isOpen_ball.inter
    ((isOpen_lt continuous_const ic).inter
     (isOpen_lt continuous_const eW))
   have hPn:∀ w∈U,P2 w≠0:=fun w _=>Finset.prod_ne_zero_iff.2 fun s _ =>cy _ _
   have hq:∀ w∈U,(S w/P2 w)^2=1:=fun w hw=>by
    rw[div_pow,(hSnz w hw.1).2.2,show (P2 w)^2=Q ((r₀:ℂ)+w^2) by
     dsimp[P2,Q];rw[← il];exact d8 rfl fun s _ =>cu fun h=>(hwim w hw.2.1 hw.2.2).ne' (by rw[h,dM]),
     div_self (by rw[← (hSnz w hw.1).2.2];exact pow_ne_zero 2 (hSnz w hw.1).1)]
   let ξ:ℂ:=(1+I)/2
   have hξn:‖ξ‖<1:=by
    rw[show ‖ξ‖=√2/2 by
     dsimp[ξ];rw[norm_div,eI,Complex.norm_def,eu]
     simp;ring]
    nlinarith [eD (show (0:ℝ)≤2 by norm_num),es 2]
   have htU:∀ t∈ey (0:ℝ) δ1,(t:ℂ)*ξ∈U:=fun t ht =>⟨by
    rw[d7,dist_zero_right,norm_mul,dN,dL ht.1.le]
    exact((mul_lt_mul_of_pos_left hξn ht.1).trans_eq (mul_one t)).trans ht.2,
    by simp[ξ,mul_re,ht.1],by simp[ξ,mul_im,ht.1]⟩
   have hqC:ContinuousOn (fun w=>S w/P2 w) U :=ContinuousOn.div (hSd.continuousOn.mono Set.inter_subset_left)
    (fun w hw=>(DifferentiableAt.fun_finsetProd
     (f:=fun s u=>aP (O x s) ((r₀:ℂ)+u^2)) fun s _ =>
     DifferentiableAt.comp (g:=aP (O x s)) (f:=fun u:ℂ=>(r₀:ℂ)+u^2) w (bo (al (hwim w hw.2.1 hw.2.2) (O x s))) ((differentiableAt_pow 2).const_add (r₀:ℂ))).continuousAt.continuousWithinAt) hPn
   have hcst:∀ w∈U,S w/P2 w=S (((δ1/2:ℝ):ℂ)*ξ)/P2 (((δ1/2:ℝ):ℂ)*ξ):=fun w hw=>by
    have hd:∀ ζ∈U,HasDerivAt (fun u=>S u/P2 u) 0 ζ:=fun ζ hζ=>by
     have hd1:=((hSd.differentiableAt (Metric.isOpen_ball.mem_nhds hζ.1)).div
      (DifferentiableAt.fun_finsetProd
       (f:=fun s u=>aP (O x s) ((r₀:ℂ)+u^2)) fun s _ =>
       DifferentiableAt.comp (g:=aP (O x s)) (f:=fun u:ℂ=>(r₀:ℂ)+u^2) ζ (bo (al (hwim ζ hζ.2.1 hζ.2.2) (O x s))) ((differentiableAt_pow 2).const_add (r₀:ℂ)))
      (hPn ζ hζ)).hasDerivAt
     have hd2:=(hd1.pow 2).unique ((hasDerivAt_const ζ (1:ℂ)).congr_of_eventuallyEq
      (Eventually.mono (hUo.mem_nhds hζ) fun u hu=>hq u hu))
     have hnz:S ζ/P2 ζ≠0:=div_ne_zero (hSnz ζ hζ.1).1 (hPn ζ hζ)
     exact hd1.congr_deriv (by
      simp only[Nat.add_one_sub_one,pow_one,Nat.cast_ofNat] at hd2
      exact(mul_eq_zero.1 hd2).resolve_left (mul_ne_zero two_ne_zero hnz))
    exact hUo.is_const_of_deriv_eq_zero hUc
     (fun ζ hζ=>(hd ζ hζ).differentiableAt.differentiableWithinAt)
     (fun ζ hζ=>(hd ζ hζ).deriv) hw
     (htU (δ1/2) ⟨half_pos hδ1,half_lt_self hδ1⟩)
   have hξ2:∀ t:ℝ,(r₀:ℂ)+((t:ℂ)*ξ)^2 =(r₀:ℂ)+I*((t^2/2:ℝ):ℂ):=fun t=>by
    dsimp[ξ];push_cast;linear_combination (t:ℂ)^2/4*gX
   have hP2t:Tendsto (fun t:ℝ=>P2 ((t:ℂ)*ξ)) (𝓝[>] (0:ℝ)) (𝓝 c₀):=by
    have hf:∀ s∈E,Tendsto (fun t:ℝ=>aP (O x s) ((r₀:ℂ)+((t:ℂ)*ξ)^2)) (𝓝[>] (0:ℝ)) (𝓝 ((if r₀ < O x s then I else 1)*(√|r₀ - O x s| : ℂ))):=fun s hs=>by
     simpa only[iP,hξ2] using (bP (O x s) r₀ (hne s hs)).comp (tendsto_nhdsWithin_iff.2 ⟨by simpa using (((continuous_pow 2).div_const (2:ℝ)).continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds,eventually_nhdsWithin_iff.2 (Eventually.of_forall fun t (ht:t∈fc (0:ℝ))=>Set.mem_Ioi.2 (half_pos (sq_pos_of_pos ht)))⟩)
    have p:=tendsto_finsetProd E hf;have e:(∏ s∈E,√|r₀ - O x s|)=√(∏ s∈E,|r₀ - O x s|):=((Real.sqrt_eq_iff_eq_sq (fd fun _ _=>abs_nonneg _) (fd fun _ _=>es _)).2 (by rw[← il];exact d8 rfl fun _ _=>(eD (abs_nonneg _)).symm)).symm
    rwa[eN,← f6,e,show (∏ s∈E,if r₀ < O x s then I else (1:ℂ))=I^cnt by simp[cnt,io]] at p
   have hSt:Tendsto (fun t:ℝ=>S ((t:ℂ)*ξ)) (𝓝[>] (0:ℝ)) (𝓝 c₀):=by
    have hs0:S 0=c₀:=by simpa[S] using hG0
    have hc:ContinuousAt (fun t:ℝ=>S ((t:ℂ)*ξ)) 0:=ContinuousAt.comp (g:=S) (by simpa using hSd.continuousOn.continuousAt (dH (0:ℂ) hδ1)) (continuous_ofReal.mul continuous_const).continuousAt;simpa[hs0] using hc.tendsto.mono_left nhdsWithin_le_nhds
   have hc0n:c₀≠0:=fun h=>hQ0 (by rw[← hc0,h,zero_pow two_ne_zero])
   have h1:S (((δ1/2:ℝ):ℂ)*ξ)/P2 (((δ1/2:ℝ):ℂ)*ξ)=1:=(tendsto_nhds_unique (div_self hc0n ▸ hSt.div hP2t hc0n) (tendsto_const_nhds.congr' (eventually_nhdsWithin_iff.2 (Eventually.mono (Iio_mem_nhds hδ1) fun t ht (ht0:0<t)=>(hcst _ (htU t ⟨ht0,ht⟩)).symm)))).symm
   exact fun w hw=>(div_eq_one_iff_eq (hPn w hw)).1 ((hcst w hw).trans h1)
  intro w hw hr hi
  unfold aQ;rw[← fC dO _ (dx s0),hhf w hr hi,hGe w ⟨hw,hr,hi⟩]
 have hpr:∀ i:Fin g,∃ F:ℂ→ℂ,F 0=Z x (r₀:ℂ) i ∧∀ w∈dA (0:ℂ) (δ1/2),HasDerivAt F (2*am x i ((r₀:ℂ)+w^2)/S w) w:=fun i =>ct hδ1
  (((differentiableOn_const 2).mul (fun w _ =>(DifferentiableAt.comp w (ap x i ((r₀:ℂ)+w^2))
   ((differentiableAt_pow 2).const_add (r₀:ℂ))).differentiableWithinAt)).div hSd
   fun w hw=>(hSnz w hw).1)
  (Z x (r₀:ℂ) i)
 choose F hF0 hFd using hpr
 let δ:=δ1/2
 have hδ:0<δ:=half_pos hδ1
 have hsub:dA (0:ℂ) δ⊆dA (0:ℂ) δ1 :=dI (half_le_self hδ1.le)
 refine⟨δ,S,fun w i=>F i w,hδ,hSd.mono hsub,fun i w hw=>hFd i w hw,fun w hw=>hSnz w (hsub hw),fun w hw=>hSe w (hsub hw),fun w hw hr hi=>funext fun i => ?_,fun i w hw => ?_⟩
 · let V:Set ℂ:=dA (0:ℂ) δ∩{ζ:ℂ | 0<ζ.re∧0<ζ.im}
   have hVo:IsOpen V:=Metric.isOpen_ball.inter
    ((isOpen_lt continuous_const ic).inter
     (isOpen_lt continuous_const eW))
   have hVc:IsPreconnected V:=((convex_ball (0:ℂ) δ).inter
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0))).isPreconnected
   have hd0:∀ ζ∈V,HasDerivAt (fun u=>F i u - Z x ((r₀:ℂ)+u^2) i) 0 ζ :=fun ζ hζ=>by
    have him:0<((r₀:ℂ)+ζ^2).im:=by simp[sq,mul_im];nlinarith [hζ.2.1,hζ.2.2]
    have ha:=((aY hx i him).comp ζ
     ((hasDerivAt_pow 2 ζ).const_add (r₀:ℂ))).congr_deriv
     (show am x i ((r₀:ℂ)+ζ^2)/aQ x ((r₀:ℂ)+ζ^2) *(((2:ℕ):ℂ)*ζ^(2 - 1)) =2*am x i ((r₀:ℂ)+ζ^2)/S ζ by
      rw[← hSe ζ (hsub hζ.1) hζ.2.1 hζ.2.2,show (2 - 1:ℕ)=1 from rfl,pow_one,Nat.cast_ofNat]
      have hzn:ζ≠0:=fun h=>(show 0 < ζ.re from hζ.2.1).ne' (by rw[h,ja])
      have hsn:S ζ≠0:=(hSnz ζ (hsub hζ.1)).1
      field_simp [hzn,hsn])
    exact((hFd i ζ hζ.1).sub ha).congr_deriv (sub_self _)
   let ξ:ℂ:=(1+I)/2
   have hξn:‖ξ‖<1:=by
    rw[show ‖ξ‖=√2/2 by
     dsimp[ξ];rw[norm_div,eI,Complex.norm_def,eu]
     simp;ring]
    nlinarith [eD (show (0:ℝ)≤2 by norm_num),es 2]
   have htV:∀ t∈ey (0:ℝ) δ,(t:ℂ)*ξ∈V:=fun t ht =>⟨by
    rw[d7,dist_zero_right,norm_mul,dN,dL ht.1.le]
    exact((mul_lt_mul_of_pos_left hξn ht.1).trans_eq (mul_one t)).trans ht.2,
    by simp[ξ,mul_re,ht.1],by simp[ξ,mul_im,ht.1]⟩
   let w₀:ℂ:=((δ/2:ℝ):ℂ)*ξ
   have hcst:∀ ζ∈V,F i ζ - Z x ((r₀:ℂ)+ζ^2) i =F i w₀ - Z x ((r₀:ℂ)+w₀^2) i:=fun ζ hζ =>hVo.is_const_of_deriv_eq_zero hVc
    (fun u hu=>(hd0 u hu).differentiableAt.differentiableWithinAt)
    (fun u hu=>(hd0 u hu).deriv) hζ
    (htV (δ/2) ⟨half_pos hδ,half_lt_self hδ⟩)
   let D:Set ℂ:=dA (0:ℂ) δ∩{ζ:ℂ | 0≤ζ.re∧0≤ζ.im}
   have hcD:ContinuousOn (fun ζ=>F i ζ - Z x ((r₀:ℂ)+ζ^2) i) D :=ContinuousOn.sub (fun ζ hζ=>(hFd i ζ hζ.1).continuousAt.continuousWithinAt)
    ((aL hx i).comp
     (Continuous.continuousOn (by fun_prop)) fun ζ hζ=>by
      simp[sq,mul_im];nlinarith [hζ.2.1,hζ.2.2])
   have hc0':F i w₀ - Z x ((r₀:ℂ)+w₀^2) i=0:=by
    have h0v:F i 0 - Z x ((r₀:ℂ)+0^2) i=0:=by simp[hF0 i]
    have hlt:Tendsto (fun t:ℝ=>F i ((t:ℂ)*ξ) - Z x ((r₀:ℂ)+((t:ℂ)*ξ)^2) i)
     (𝓝[>] 0) (𝓝 0):=by
     rw[← h0v];exact(hcD 0 ⟨dG hδ,le_rfl,le_rfl⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨by
       have hray:Continuous fun t:ℝ=>(t:ℂ)*ξ:=by fun_prop
       have hrt:Tendsto (fun t:ℝ=>(t:ℂ)*ξ) (𝓝 0) (𝓝 0):=by
        simpa using (hray.continuousAt (x:=0)).tendsto
       exact hrt.mono_left nhdsWithin_le_nhds,
       eventually_nhdsWithin_iff.2 (Eventually.mono (Iio_mem_nhds hδ) fun t ht (ht0:0<t)=>
        let h:=htV t ⟨ht0,ht⟩;⟨h.1,h.2.1.le,h.2.2.le⟩)⟩)
    exact(tendsto_nhds_unique hlt (tendsto_const_nhds.congr' (eventually_nhdsWithin_iff.2
     (Eventually.mono (Iio_mem_nhds hδ) fun t ht (ht0:0<t)=>(hcst ((t:ℂ)*ξ) (htV t ⟨ht0,ht⟩)).symm)))).symm
   have hev:∀ᶠ t:ℝ in 𝓝[>] 0,w+(t:ℂ)*ξ∈V :=eventually_nhdsWithin_iff.2 (Eventually.mono
    (Iio_mem_nhds (sub_pos.2 (Metric.mem_ball.1 hw))) fun t (ht:t<δ - dist w 0) (ht0:0<t)=>
    ⟨by
     rw[d7,dist_zero_right] at hw ⊢;rw[dist_zero_right] at ht
     refine(norm_add_le _ _).trans_lt ?_
     rw[norm_mul,dN,dL ht0.le]
     have htx:t*‖ξ‖ < t:=(mul_lt_mul_of_pos_left hξn ht0).trans_eq (mul_one t)
     linarith,
     by simp[ξ,mul_re];linarith,by simp[ξ,mul_im];linarith⟩)
   exact sub_eq_zero.1 (tendsto_nhds_unique
    ((hcD w ⟨hw,hr,hi⟩).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨by
     have hray:Continuous fun t:ℝ=>w+(t:ℂ)*ξ:=by fun_prop
     have hrt:Tendsto (fun t:ℝ=>w+(t:ℂ)*ξ) (𝓝 0) (𝓝 w):=by
      simpa using (hray.continuousAt (x:=0)).tendsto
     exact hrt.mono_left nhdsWithin_le_nhds,
     hev.mono fun _ h=>⟨h.1,h.2.1.le,h.2.2.le⟩⟩))
    (tendsto_const_nhds.congr' (hev.mono fun _ h=>((hcst _ h).trans hc0').symm)))
 · let G0:ℂ→ℂ:=fun ζ=>F i (-ζ)+F i ζ - 2*Z x (r₀:ℂ) i
   have hd:∀ ζ∈dA (0:ℂ) δ,HasDerivAt G0 0 ζ:=fun ζ hζ=>by
    have hn : -ζ∈dA (0:ℂ) δ:=by simpa using hζ
    have h1:HasDerivAt (fun u=>F i (-u)) (-(2*am x i ((r₀:ℂ)+ζ^2)/S ζ)) ζ :=((hFd i (-ζ) hn).comp ζ (hasDerivAt_neg ζ)).congr_deriv
     (by rw[neg_sq,(hSnz ζ (hsub hζ)).2.1];ring)
    exact((h1.add (hFd i ζ hζ)).sub_const (2*Z x (r₀:ℂ) i)).congr_deriv
     (neg_add_cancel _)
   have h0:=Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0:ℂ) δ).isPreconnected
    (fun ζ hζ=>(hd ζ hζ).differentiableAt.differentiableWithinAt)
    (fun ζ hζ=>(hd ζ hζ).deriv) hw (dG hδ)
   simp only[G0,neg_zero,hF0 i] at h0;linear_combination h0
noncomputable def aj {g:ℕ} (x:Fin (2*g)→ℝ) (s:Fin g→ℝ)
 (z:ℂ):ℂ :=
 de (dl x) (fun i=>Z x z i - (s i:ℂ)) *de (dl x) (fun i => -Z x z i - (s i:ℂ))
lemma bv {g:ℕ} {x:Fin (2*g)→ℝ}
 (hx:ad x) (s:Fin g→ℝ) {z:ℂ} (hz:0<z.im) :
 let B:=dl x
 HasDerivAt (aj x s)
  ((∑ k:Fin g,deriv (fun w=>de B
   (dK (fun i=>Z x z i - (s i:ℂ)) k w))
   (Z x z k - (s k:ℂ))*(am x k z/aQ x z)) *
   de B (fun i => -Z x z i - (s i:ℂ)) +
  de B (fun i=>Z x z i - (s i:ℂ)) *(∑ k:Fin g,deriv (fun w=>de B
   (dK (fun i => -Z x z i - (s i:ℂ)) k w))
   (-Z x z k - (s k:ℂ))*(-(am x k z/aQ x z)))) z:=by
 have hS:=aB hx
 exact(ay hS fun i =>(aY hx i hz).sub_const (s i:ℂ)).mul
  (ay hS fun i =>(aY hx i hz).neg.sub_const (s i:ℂ))
lemma b6 {g:ℕ} {x:Fin (2*g)→ℝ}
 (hx:ad x) (s:Fin g→ℝ) :
 let B:=dl x
 let cInf:ℝ:=(de B (dg fun i=>1/2 - s i)).re *(de B (dg fun i => -(1/2) - s i)).re
 0<cInf∧∃ (R0 C:ℝ),1≤R0∧0<C∧∀ z:ℂ,0<z.im→R0≤‖z‖ →cInf/2≤‖aj x s z‖ ∧
  ‖deriv (aj x s) z/aj x s z‖≤C*‖z‖^(-(3/2:ℝ)):=by
 intro B cInf
 have hBS:B=ab (di x):=rfl
 have hS:ai (di x):=aB hx
 let wP:Fin g→ℂ:=dg fun i=>1/2 - s i
 let wM:Fin g→ℂ:=dg fun i => -(1/2) - s i
 have hpos:=fun v=>aT hS v
 have hcI:0 < cInf:=by
  dsimp only[cInf];rw[hBS];exact mul_pos (hpos _).2.1 (hpos _).2.1
 have hce:(cInf:ℂ)=de B wP*de B wM:=by
  have h1:=(hpos fun i=>1/2 - s i).1
  have h2:=(hpos fun i => -(1/2) - s i).1
  dsimp only[cInf,wP,wM];rw[hBS]
  rw[← fg (de _ (dg fun i=>1/2 - s i)),h1,← fg (de _ (dg fun i => -(1/2) - s i)),h2];simp
 choose Ru Cu hRu hCu hub using fun i:Fin g=>bU x i
 let R1:ℝ:=1+∑ i:Fin g,Ru i
 have hR₁:∀ i,Ru i≤R1:=fun i =>(dS (fun j _=>(zero_le_one.trans (hRu j))) (dx i)).trans
  (by dsimp[R1];linarith)
 let K:Set (Fin g→ℂ):=gw wP 1∪gw wM 1
 have hKc:IsCompact K:=(isCompact_closedBall wP 1).union (isCompact_closedBall wM 1)
 have hθc:Continuous (de B):=by
  rw[hBS];exact continuous_iff_continuousAt.2 fun z=>(aZ hS z).continuousAt
 have hdc:∀ k:Fin g,Continuous fun z:Fin g→ℂ =>deriv (fun w=>de B (dK z k w)) (z k):=fun k=>by
  rw[hBS];refine continuous_iff_continuousAt.2 fun z0 => ?_
  obtain⟨c,hc0,hc⟩:=aU hS
  let M:ℝ:=‖z0‖+1
  have hhe:(fun z=>deriv (fun w=>de (ab (di x))
   (dK z k w)) (z k)) =
   fun z=>∑' n:Fin g→ℤ,2*(π:ℂ)*I*(n k:ℂ) *ak (ab (di x)) z n :=
   funext fun z=>(aA hS z k).deriv
  rw[hhe];refine(continuousOn_tsum (fun n=>by unfold ak;fun_prop)
   ((aE (mul_pos ec hc0) (by positivity:0≤2*π*M) 1).mul_left (2*π))
   fun n z hz => ?_).continuousAt (dH z0 zero_lt_one)
  have hzm:∀ j,|(z j).im| ≤ M:=fun j=>(eb _).trans
   ((norm_le_pi_norm z j).trans (by
    have := norm_sub_norm_le z z0;rw[d7,dist_eq_norm] at hz;dsimp[M];linarith))
  have ht:=bc hc hzm n
  rw[norm_mul,norm_mul,norm_mul,norm_mul,eI,dN,dL Real.pi_pos.le,eF,mul_one,fY]
  simp only[aK,pow_zero,one_mul,pow_one] at ht ⊢
  have hnk : |(n k:ℝ)| ≤ 1+∑ j,|(n j:ℝ)| := by
   linarith [dS (f:=fun j:Fin g => |(n j:ℝ)|)
    (fun _ _=>abs_nonneg _) (dx k)]
  have hm:=mul_le_mul hnk ht (norm_nonneg _) (by linarith [dW fun j (_:j∈dO)=>abs_nonneg (n j:ℝ)])
  calc 2*π * |(n k:ℝ)| * ‖ak (ab (di x)) z n‖
   = 2*π*(|(n k:ℝ)| * ‖ak (ab (di x)) z n‖):=by ring
   _ ≤ 2 * π * ((1 + ∑ j,|(n j:ℝ)|) * ∏ j,gE (-(π * c) * (n j:ℝ) ^ 2 +2*π*M * |(n j:ℝ)|)):=mul_le_mul_of_nonneg_left hm (by positivity)
 obtain⟨M0,hM₀⟩:=hKc.exists_bound_of_continuousOn hθc.continuousOn
 obtain⟨M1,hM₁⟩:=hKc.exists_bound_of_continuousOn
  (continuous_finsetSum dO fun k _=>(hdc k).norm).continuousOn
 have htc:ContinuousAt (fun p:(Fin g→ℂ) × (Fin g→ℂ)=>de B p.1*de B p.2) (wP,wM):=(hθc.continuousAt.comp continuousAt_fst).mul (hθc.continuousAt.comp continuousAt_snd)
 obtain⟨η0,hη₀,hηb⟩:=Metric.continuousAt_iff.1 htc (cInf/2) (half_pos hcI)
 let η:=min η0 1
 have hη:0<η:=lt_min hη₀ zero_lt_one
 let CuM:ℝ:=1+∑ i:Fin g,Cu i
 let Rb:ℝ:=1+2*(1+∑ s:Fin (2*g+1),|O x s|)
 let Cn:Fin g→ℝ:=fun k=>∑ l:Fin g,|(dj x)⁻¹ l k|
 let R0:ℝ:=max (max R1 Rb) ((CuM/η)^2+1)
 have hR1p:1≤R1:=by have hs:(0:ℝ)≤∑ i:Fin g,Ru i:=dW fun i _=>zero_le_one.trans (hRu i);dsimp[R1];linarith
 have hR01:1≤R0:=hR1p.trans ((le_max_left _ _).trans (le_max_left _ _))
 let Ctot:ℝ:=2*((max M0 0+1)*(max M1 0+1) *(1+∑ k:Fin g,Cn k)*(2:ℝ)^((2*g+1:ℝ)/2))/(cInf/2)+1
 refine⟨hcI,R0,Ctot,hR01,by positivity,fun z hzim hzR => ?_⟩
 have hz1:1≤‖z‖:=hR01.trans hzR
 have hzp:0<‖z‖:=zero_lt_one.trans_le hz1
 let uP:Fin g→ℂ:=fun i=>Z x z i - (s i:ℂ)
 let uM:Fin g→ℂ:=fun i => -Z x z i - (s i:ℂ)
 have hdlt:max (dist uP wP) (dist uM wM)<η:=by
  have hsm:CuM*‖z‖^(-(1/2:ℝ))<η:=by
   have hgt:CuM/η<√‖z‖:=iu (by
    have :(CuM/η)^2+1≤‖z‖:=(le_max_right _ _).trans hzR
    linarith)
   rw[f0 hzp.le,← d9,← div_eq_mul_inv]
   exact(div_lt_iff₀ (Real.sqrt_pos.2 hzp)).2
    (by have := (div_lt_iff₀ hη).1 hgt;nlinarith)
  have hbd:∀ i,‖Z x z i - (1/2:ℂ)‖≤CuM*‖z‖^(-(1/2:ℝ)):=fun i =>(hub i z hzim.le (((hR₁ i).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hzR))).trans
   (mul_le_mul_of_nonneg_right
    ((dS (fun j _=>(hCu j).le) (dx i)).trans
     (by dsimp[CuM];linarith)) (fT hzp.le _))
  refine max_lt ((dist_pi_lt_iff hη).2 fun i => ?_) ((dist_pi_lt_iff hη).2 fun i => ?_)
  · refine(le_of_eq ?_).trans_lt ((hbd i).trans_lt hsm)
    simp only[uP,wP,dg,dist_eq_norm];push_cast;congr 1;ring
  · refine(le_of_eq ?_).trans_lt ((hbd i).trans_lt hsm)
    rw[← norm_neg];simp only[uM,wM,dg,dist_eq_norm];push_cast;congr 1;ring
 have hlow:cInf/2≤‖aj x s z‖:=by
  have hd:=hηb (x:=(uP,uM)) (lt_of_lt_of_le hdlt (min_le_left _ _))
  rw[dist_eq_norm,← hce] at hd
  have := norm_sub_norm_le (cInf:ℂ) (aj x s z)
  rw[dN,dL hcI.le] at this
  rw[norm_sub_rev] at hd;change ‖(cInf:ℂ) - aj x s z‖<cInf/2 at hd;linarith
 refine⟨hlow,?_⟩
 have hyl:(‖z‖/2)^((2*g+1:ℝ)/2)≤‖aQ x z‖:=by
  have hny:‖aQ x z‖=√(∏ s:Fin (2*g+1),‖z - (O x s:ℂ)‖):=by
   refine(ex (norm_nonneg _)).symm.trans (congrArg Real.sqrt ?_)
   rw[← norm_pow];unfold aQ aP;rw[← il,← norm_prod];congr 1
   refine d8 rfl fun s _ => ?_
   rw[← fr,show (2:ℕ)*((1/2:ℂ)*ed (z - (O x s:ℂ))) =
    ed (z - (O x s:ℂ)) by push_cast;ring]
   refine gb fun h0 => ?_
   have :Rb≤‖z‖:=((le_max_right _ _).trans (le_max_left _ _)).trans hzR
   have hs1:=dS (f:=fun t:Fin (2*g+1)=> |O x t|)
    (fun _ _=>abs_nonneg _) (dx s)
   rw[sub_eq_zero.1 h0,dN,dF] at this
   have hrb:1+2*(1+∑ t:Fin (2*g+1),|O x t|) ≤ |O x s| := this
   have hsn:0≤∑ t:Fin (2*g+1),|O x t| := dW fun _ _=>abs_nonneg _
   linarith
  rw[hny,show (‖z‖/2)^((2*(g:ℝ)+1)/2)=√((‖z‖/2)^(2*g+1)) by
   rw[d9,← fN (‖z‖/2),← Real.rpow_mul (by positivity)];push_cast;ring]
  have hpc:(∏ _s:Fin (2*g+1),(‖z‖/2))=(‖z‖/2)^(2*g+1):=by
   rw[fj,f5,Fintype.card_fin]
  refine d5 (hpc.symm.trans_le
   (e4 (fun _ _=>by positivity) fun s _ => ?_))
  have hsb : |O x s| ≤ ‖z‖/2:=by
   have :Rb≤‖z‖:=((le_max_right _ _).trans (le_max_left _ _)).trans hzR
   have hs1:=dS (f:=fun t:Fin (2*g+1)=> |O x t|)
    (fun _ _=>abs_nonneg _) (dx s)
   dsimp[Rb] at this;linarith
  have := norm_sub_norm_le z (O x s:ℂ)
  rw[dN,dF] at this;linarith
 have hnb:∀ k:Fin g,‖am x k z‖≤Cn k*‖z‖^(g - 1):=fun k=>by
  rcases gl g with hg | hgp
  · exact Fin.elim0 (hg ▸ k)
  · unfold am
    refine((norm_sum_le _ _).trans (eh fun l _ => ?_)).trans_eq
     (ez _ _ _).symm
    rw[norm_mul,norm_pow,dN,dF]
    exact mul_le_mul_of_nonneg_left
     (pow_le_pow_right₀ hz1 (show l.1≤g - 1 by have := l.2;omega)) (abs_nonneg _)
 have hratio:∀ k:Fin g,‖am x k z/aQ x z‖ ≤Cn k*(2:ℝ)^((2*g+1:ℝ)/2)*‖z‖^(-(3/2:ℝ)):=fun k=>by
  rcases gl g with hg | hgp
  · exact Fin.elim0 (hg ▸ k)
  · rw[norm_div]
    have h1:‖am x k z‖/‖aQ x z‖ ≤(Cn k*‖z‖^(g - 1))/(‖z‖/2)^((2*g+1:ℝ)/2):=div_le_div₀ (mul_nonneg (dW fun _ _=>abs_nonneg _) (by positivity))
     (hnb k) (Real.rpow_pos_of_pos (half_pos hzp) _) hyl
    refine h1.trans_eq ?_
    rw[Real.div_rpow hzp.le zero_le_two,div_div_eq_mul_div,show Cn k*‖z‖^(g - 1)*2^((2*(g:ℝ)+1)/2) /‖z‖^((2*(g:ℝ)+1)/2) =
     Cn k*2^((2*(g:ℝ)+1)/2)*(‖z‖^(g - 1)/‖z‖^((2*(g:ℝ)+1)/2)) by ring,
     ← fN ‖z‖ (g - 1),← Real.rpow_sub hzp]
    congr 2;rw[Nat.cast_sub hgp];push_cast;ring
 have hdub:‖deriv (aj x s) z‖≤2*((max M0 0+1)*(max M1 0+1) *(1+∑ k:Fin g,Cn k)*(2:ℝ)^((2*g+1:ℝ)/2))*‖z‖^(-(3/2:ℝ)):=by
  have huPK:uP∈K:=Or.inl (Metric.mem_closedBall.2 ((le_max_left _ _).trans hdlt.le |>.trans (min_le_right _ _)))
  have huMK:uM∈K:=Or.inr (Metric.mem_closedBall.2 ((le_max_right _ _).trans hdlt.le |>.trans (min_le_right _ _)))
  have hsb:∀ w∈K,(∑ k:Fin g,‖deriv (fun ζ=>de B (dK w k ζ)) (w k)‖ *‖am x k z/aQ x z‖)≤(max M1 0+1)*(1+∑ k,Cn k) *(2:ℝ)^((2*g+1:ℝ)/2)*‖z‖^(-(3/2:ℝ)):=fun w hw=>by
   have hC:∀ k,Cn k≤1+∑ j,Cn j:=fun k=>by
    linarith [dS (f:=Cn) (fun _ _=>dW fun _ _=>abs_nonneg _)
     (dx k)]
   refine(eh fun k _=>mul_le_mul_of_nonneg_left
    ((hratio k).trans (mul_le_mul_of_nonneg_right
     (mul_le_mul_of_nonneg_right (hC k) (by positivity)) (by positivity)))
    (norm_nonneg _)).trans ?_
   rw[← ez,mul_assoc ((max M1 0+1):ℝ),mul_assoc ((max M1 0+1):ℝ)]
   have hbw:(∑ k:Fin g,‖deriv (fun ζ=>de B (dK w k ζ)) (w k)‖) ≤max M1 0+1:=(Real.le_norm_self _).trans
    ((hM₁ w hw).trans ((le_max_left M1 0).trans (lt_add_one _).le))
   have hcn0:0≤1+∑ j:Fin g,Cn j:=by
    linarith [dW fun k (_:k∈dO)=>(show 0≤Cn k from dW fun _ _=>abs_nonneg _)]
   exact mul_le_mul_of_nonneg_right hbw (by positivity)
  rw[(bv hx s hzim).deriv]
  refine(norm_add_le _ _).trans ?_
  rw[norm_mul,norm_mul]
  have ht1:‖∑ k,deriv (fun w=>de B (dK uP k w)) (uP k) *(am x k z/aQ x z)‖*‖de B uM‖ ≤((max M0 0+1)*(max M1 0+1)*(1+∑ k,Cn k)*(2:ℝ)^((2*g+1:ℝ)/2)) *‖z‖^(-(3/2:ℝ)):=by
   have h1:=(norm_sum_le _ _).trans ((dE rfl fun _ _=>norm_mul _ _).le.trans (hsb uP huPK))
   have h2:‖de B uM‖≤max M0 0+1:=(hM₀ uM huMK).trans (by linarith [le_max_left M0 0])
   exact(mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have ht2:‖de B uP‖*‖∑ k,deriv (fun w=>de B (dK uM k w))
   (uM k) * -(am x k z/aQ x z)‖ ≤
   ((max M0 0+1)*(max M1 0+1)*(1+∑ k,Cn k)*(2:ℝ)^((2*g+1:ℝ)/2)) *
    ‖z‖^(-(3/2:ℝ)):=by
   have h1:‖de B uP‖≤max M0 0+1:=(hM₀ uP huPK).trans (by linarith [le_max_left M0 0])
   have h2:=(norm_sum_le _ _).trans ((eh fun k _=>le_of_eq
    ((norm_mul _ _).trans (congrArg _ (norm_neg _)))).trans (hsb uM huMK))
   exact(mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans_eq (by ring)
  linarith
 rw[norm_div]
 refine(div_le_div₀ (by positivity) hdub (half_pos hcI) hlow).trans ?_
 rw[mul_div_right_comm];exact mul_le_mul_of_nonneg_right (by dsimp[Ctot];linarith)
  (fT hzp.le _)
lemma bF {g:ℕ} {x:Fin (2*g)→ℝ}
 (hx:ad x) (s:Fin g→ℝ) {U:Set ℂ} (hUo:IsOpen U)
 (hUne:U.Nonempty) (hUsub:U⊆{z:ℂ | 0<z.im}) :
 ∃ w∈U,aj x s w≠0:=by
 by_contra hall;push Not at hall
 obtain⟨w₀,hw₀⟩:=hUne
 have han:AnalyticOnNhd ℂ (aj x s) {z:ℂ | 0<z.im}:=DifferentiableOn.analyticOnNhd (fun z (hz:0<z.im)=>(bv hx s hz).differentiableAt.differentiableWithinAt)
  (isOpen_lt continuous_const eW)
 obtain⟨hc,R0,_,hR₀,_,hbd⟩:=b6 hx s
 let z1:ℂ:=(R0:ℂ)+I
 have hz₁:0<z1.im:=by simp[z1]
 have kt:R0≤‖z1‖:=by
  have := ea z1
  simp only[z1,f4,dT,e7,add_zero] at this
  exact(le_abs_self R0).trans this
 have h0:=han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
  (convex_halfSpace_im_gt 0).isPreconnected (hUsub hw₀)
  (Filter.eventually_of_mem (hUo.mem_nhds hw₀) hall) hz₁
 have hge:=(hbd z1 hz₁ kt).1
 rw[show aj x s z1=0 from h0,norm_zero] at hge;linarith
lemma a9 {g:ℕ} {x:Fin (2*g)→ℝ}
 (hx:ad x) (s:Fin g→ℝ) :
 let S:=di x
 let B:=dl x
 ContinuousOn (aj x s) {z:ℂ | 0≤z.im} ∧
 (∀ m:Fin g,∀ φ∈d3 (0:ℝ) π,aj x s (dd x m φ:ℂ) = -(((gE (π/2*S m m):ℝ):ℂ)) *d4 (-2*(π:ℂ)*I*(((af x m φ m).re:ℝ):ℂ)) *((ag x s m φ*ag x s m (2*π - φ):ℝ):ℂ)) ∧
 (∀ r:ℝ,(∀ m:Fin g,r∉ey (x (ae m)) (x (aa m))) →(aj x s (r:ℂ)).im=0∧0≤(aj x s (r:ℂ)).re ∧(aj x s (r:ℂ)=0 ↔de B (fun i=>Z x (r:ℂ) i - (s i:ℂ))=0 ∧de B (fun i => -Z x (r:ℂ) i - (s i:ℂ))=0)) ∧
 (∀ r:ℝ,0≤r→0<(aj x s (r:ℂ)).re):=by
 intro S B
 have hBS:B=ab S:=rfl
 have hS:ai S:=aB hx
 have hθc:Continuous (de B):=by
  rw[hBS];exact continuous_iff_continuousAt.2 fun z=>(aZ hS z).continuousAt
 have huc:=fun i=>aL hx i
 have hco:ContinuousOn (aj x s) {z:ℂ | 0≤z.im}:=(hθc.comp_continuousOn (continuousOn_pi.2 fun i=>(huc i).sub continuousOn_const)).mul
  (hθc.comp_continuousOn (continuousOn_pi.2 fun i=>(huc i).neg.sub continuousOn_const))
 have hov:∀ m:Fin g,∀ φ∈d3 (0:ℝ) π,aj x s (dd x m φ:ℂ) = -(((gE (π/2*S m m):ℝ):ℂ)) *d4 (-2*(π:ℂ)*I*(((af x m φ m).re:ℝ):ℂ)) *((ag x s m φ*ag x s m (2*π - φ):ℝ):ℂ):=fun m φ hφ=>by
  let u1:Fin g→ℂ:=fun j=>af x m φ j - (s j:ℂ)
  let u2:Fin g→ℂ:=fun j=>af x m (2*π - φ) j - (s j:ℂ)
  let em : Fin g→ℤ:=fun l=>if l=m then 1 else 0
  have hu1:(fun i=>Z x (dd x m φ:ℂ) i - (s i:ℂ))=u1 :=funext fun i=>by simp[u1,(aq hx m i).2.2.2.2.1 φ hφ]
  have hu2e:u2=fun j=>(-af x m φ j - (s j:ℂ) +((if m.1 ≤ j.1 then (1 : ℤ) else 0 : ℤ) : ℂ))+∑ l,B j l*(em l : ℂ):=funext fun j=>by
   have hs:=(aq hx m j).2.2.2.1 φ
   have hBm:(∑ l,B j l*(em l:ℂ))=B m j:=by
    simp[em,hBS,ab,hS.1.apply]
   rw[hBm];dsimp only[u2];linear_combination hs
  have hθ2:de B u2=d4 (-I*(π:ℂ) *(B m m+2*(-af x m φ m - (s m:ℂ)+1))) *de B (fun j => -af x m φ j - (s j:ℂ)):=by
   rw[hu2e,hBS,a5 hS.1 _ em,aO];congr 2
   simp[em,ab]
  have hrm:(af x m (2*π - φ) m).re=1 - (af x m φ m).re:=by
   have := congrArg e3 ((aq hx m m).2.2.2.1 φ)
   have hpm:(dl x m m).re=0:=by simp[dl]
   simp[hpm] at this;linarith
  have hc1:=(au hx s m).1 φ
  have hc2:=(au hx s m).1 (2*π - φ)
  have hBm:B m m=I*(S m m:ℂ):=by simp[hBS,ab]
  have hoa:af x m φ m=(((af x m φ m).re:ℝ):ℂ) +I*(((1/2:ℝ)*S m m:ℝ):ℂ):=en (by simp) (by simp[(aq hx m m).2.1 φ,S])
  rw[d2,hc1,hc2,hrm]
  change _ = _*((av S m ((af x m φ m).re - s m)*de B u1) *(av S m (1 - (af x m φ m).re - s m)*de B u2))
  rw[hθ2];unfold aj av
  rw[hu1,show (fun i => -Z x (dd x m φ:ℂ) i - (s i:ℂ)) =fun j => -af x m φ j - (s j:ℂ) from
   funext fun i=>by simp[(aq hx m i).2.2.2.2.1 φ hφ]]
  rw[show -(((gE (π/2*S m m):ℝ):ℂ)) =
   -d4 (((π:ℂ)/2)*(S m m:ℂ)) by rw[iM];push_cast;ring]
  have hexp : -d4 (((π:ℂ)/2)*(S m m:ℂ)) *d4 (-2*(π:ℂ)*I*(((af x m φ m).re:ℝ):ℂ)) *d4 (-((π:ℂ)/4)*(S m m:ℂ) +I*(π:ℂ)*((((af x m φ m).re - s m:ℝ):ℂ))) *d4 (-((π:ℂ)/4)*(S m m:ℂ) +I*(π:ℂ)*(((1 - (af x m φ m).re - s m:ℝ):ℂ))) *
   d4 (-I*(π:ℂ)*(B m m+2*(-af x m φ m - (s m:ℂ)+1))) =
   1:=by
   rw[neg_mul,neg_mul,neg_mul,neg_mul,← ep,← ep,← ep,← ep]
   have hexp':((π:ℂ)/2)*(S m m:ℂ) +(-2*(π:ℂ)*I*(((af x m φ m).re:ℝ):ℂ)) +(-((π:ℂ)/4)*(S m m:ℂ) +I*(π:ℂ)*((((af x m φ m).re - s m:ℝ):ℂ))) +(-((π:ℂ)/4)*(S m m:ℂ) +I*(π:ℂ)*(((1 - (af x m φ m).re - s m:ℝ):ℂ))) +(-I*(π:ℂ)*(B m m+2*(-af x m φ m - (s m:ℂ)+1))) =
    -(I*(π:ℂ)):=by
    rw[hBm,show -af x m φ m = -((((af x m φ m).re:ℝ):ℂ) +I*(((1/2:ℝ)*S m m:ℝ):ℂ)) from congrArg Neg.neg hoa];push_cast;ring
   rw[hexp',jd,mul_comm I,gL,inv_neg,inv_one,neg_neg]
  symm;refine(by
   ring:_ = (-d4 (((π:ℂ)/2)*(S m m:ℂ)) *d4 (-2*(π:ℂ)*I*(((af x m φ m).re:ℝ):ℂ)) *d4 (-((π:ℂ)/4)*(S m m:ℂ) +I*(π:ℂ)*((((af x m φ m).re - s m:ℝ):ℂ))) *d4 (-((π:ℂ)/4)*(S m m:ℂ) +I*(π:ℂ)*(((1 - (af x m φ m).re - s m:ℝ):ℂ))) *
   d4 (-I*(π:ℂ)*(B m m+2*(-af x m φ m - (s m:ℂ)+1)))) *
   (de B u1*de B (fun j => -af x m φ j - (s j:ℂ)))).trans ?_
  rw[hexp,one_mul]
 have hgap:∀ r:ℝ,(∀ m:Fin g,r∉ey (x (ae m)) (x (aa m))) →(aj x s (r:ℂ)).im=0∧0≤(aj x s (r:ℂ)).re ∧(aj x s (r:ℂ)=0 ↔de B (fun i=>Z x (r:ℂ) i - (s i:ℂ))=0 ∧de B (fun i => -Z x (r:ℂ) i - (s i:ℂ))=0):=fun r hno=>by
  have hcase:(0≤r)∨(r≤O x 0)∨∃ k:Fin g,r∈d3 (x (aa k))
   (if h : k.1+1 < g then
    x ⟨2*(k.1+1),dC h ek⟩ else 0):=by
   rcases le_or_gt 0 r with hr0 | hr0
   · exact Or.inl hr0
   · rcases gl g with hg | hgp
     · exact Or.inr (Or.inl (by subst hg;simpa[O] using hr0.le))
     · rcases le_or_gt r (O x 0) with hl | hl
       · exact Or.inr (Or.inl hl)
       · rw[an x (s:=0) (by change 0<2*g;omega)] at hl
         let S0:Finset (Fin g):=Finset.univ.filter fun k=>x (ae k)<r
         have hne:S0.Nonempty:=⟨⟨0,hgp⟩,Finset.mem_filter.2 ⟨dx _,hl⟩⟩
         let k:=S0.max' hne
         have hkl:x (ae k) < r:=(Finset.mem_filter.1 (Finset.max'_mem S0 hne)).2
         have hkr:x (aa k)≤r:=le_of_not_gt fun hlt=>hno k ⟨hkl,hlt⟩
         refine Or.inr (Or.inr ⟨k,hkr,?_⟩)
         split_ifs with hk
         · exact le_of_not_gt fun hgt=>not_lt.2
            (Finset.le_max' S0 ⟨k.1+1,hk⟩ (Finset.mem_filter.2 ⟨dx _,hgt⟩))
            (Fin.lt_def.2 (eV k.1))
         · exact hr0.le
  rcases hcase with hr0 | hl | ⟨k,hk⟩
  · have h1:(fun i=>Z x (r:ℂ) i - (s i:ℂ)) =dg fun i=>ac x r i - s i :=funext fun i=>by simp[dg,(ah hx i).2.1 r hr0]
    have h2:(fun i => -Z x (r:ℂ) i - (s i:ℂ)) =dg fun i => -ac x r i - s i :=funext fun i=>by simp[dg,(ah hx i).2.1 r hr0]
    have p1:=aT hS
     (fun i=>ac x r i - s i)
    have p2:=aT hS
     (fun i => -ac x r i - s i)
    have hpm:dl x=ab S:=(aC x hx).2.2.2.2.1
    unfold aj;dsimp only[B];rw[hpm,h1,h2]
    exact⟨by rw[mul_im,p1.1,p2.1];ring,by rw[mul_re,p1.1,p2.1];nlinarith [p1.2.1,p2.2.1],⟨fun h=>(mul_ne_zero p1.2.2 p2.2.2 h).elim,fun h=>(p1.2.2 h.1).elim⟩⟩
  · have kK:∀ i,-Z x (r:ℂ) i - (s i:ℂ) =starRingEnd ℂ (Z x (r:ℂ) i - (s i:ℂ))+((-1:ℤ):ℂ):=fun i=>by
     apply en <;> simp[(ah hx i).2.2.2.2 r hl];ring
    have he:de B (fun i => -Z x (r:ℂ) i - (s i:ℂ)) =starRingEnd ℂ (de B (fun i=>Z x (r:ℂ) i - (s i:ℂ))):=by
     rw[show (fun i => -Z x (r:ℂ) i - (s i:ℂ))=_ from funext kK,hBS,aO,← bL S]
    unfold aj
    refine⟨by rw[he,hF];simp,by rw[he,hF];simp[Complex.normSq_nonneg],⟨fun h => ?_,fun h=>by rw[h.1,zero_mul]⟩⟩
    rcases mul_eq_zero.1 h with h1 | h2
    · exact⟨h1,by rw[he,h1,map_zero]⟩
    · exact⟨by simpa using congrArg (starRingEnd ℂ) (he.symm.trans h2),h2⟩
  · have kK:∀ i,-Z x (r:ℂ) i - (s i:ℂ) =starRingEnd ℂ (Z x (r:ℂ) i - (s i:ℂ)) +((if k.1 < i.1 then (-1 : ℤ) else 0 : ℤ) : ℂ):=fun i=>by
     have hre:=(ah hx i).2.2.2.1 k r hk
     apply en
     · simp only[sub_re,neg_re,add_re,Complex.conj_re,ofReal_re,intCast_re,hre]
       split_ifs <;> push_cast <;> ring
     · simp only[sub_im,neg_im,add_im,Complex.conj_im,ofReal_im,intCast_im];ring
    have he:de B (fun i => -Z x (r:ℂ) i - (s i:ℂ)) =starRingEnd ℂ (de B (fun i=>Z x (r:ℂ) i - (s i:ℂ))):=by
     rw[show (fun i => -Z x (r:ℂ) i - (s i:ℂ))=_ from funext kK,hBS,aO,← bL S]
    unfold aj
    refine⟨by rw[he,hF];simp,by rw[he,hF];simp[Complex.normSq_nonneg],⟨fun h => ?_,fun h=>by rw[h.1,zero_mul]⟩⟩
    rcases mul_eq_zero.1 h with h1 | h2
    · exact⟨h1,by rw[he,h1,map_zero]⟩
    · exact⟨by simpa using congrArg (starRingEnd ℂ) (he.symm.trans h2),h2⟩
 refine⟨hco,hov,hgap,fun r hr0 => ?_⟩
 have h1:(fun i=>Z x (r:ℂ) i - (s i:ℂ)) =dg fun i=>ac x r i - s i :=funext fun i=>by simp[dg,(ah hx i).2.1 r hr0]
 have h2:(fun i => -Z x (r:ℂ) i - (s i:ℂ)) =dg fun i => -ac x r i - s i :=funext fun i=>by simp[dg,(ah hx i).2.1 r hr0]
 have p1:=aT hS
  (fun i=>ac x r i - s i)
 have p2:=aT hS
  (fun i => -ac x r i - s i)
 change 0<(de (ab S) _*de (ab S) _).re
 rw[h1,h2];simp[mul_re,p1.1,p2.1];exact mul_pos p1.2.1 p2.2.1
noncomputable def bp {g:ℕ} (x:Fin (2*g)→ℝ) (s:Fin g→ℝ)
 (m:Fin g) (φ:ℝ):ℕ :=
 if ag x s m φ=0 then (if deriv (ag x s m) φ=0 then 2 else 1) else 0
lemma bM {a b c:ℝ} (hc:c≠0) :
 (∫ u in a..b,(((u:ℂ)+I*(c:ℂ))⁻¹)).im =
  -(ej (b/c) - ej (a/c)):=by
 have hci:IntervalIntegrable (fun u:ℝ=>((u:ℂ)+I*(c:ℂ))⁻¹) volume a b :=((by fun_prop:Continuous fun u:ℝ=>(u:ℂ)+I*(c:ℂ)).inv₀ fun u h =>hc (by simpa using congrArg eP h)).intervalIntegrable a b
 have kx:(∫ u in a..b,((u:ℂ)+I*(c:ℂ))⁻¹).im =∫ u in a..b,(((u:ℂ)+I*(c:ℂ))⁻¹).im :=(Complex.imCLM.intervalIntegral_comp_comm hci).symm
 have hpt:∀ u:ℝ,(((u:ℂ)+I*(c:ℂ))⁻¹).im = -(c⁻¹/(1+(u/c)^2)):=fun u=>by
  rw[Complex.inv_im];simp only[eR,dM,eY,e7,ff,dT,zero_mul,one_mul,zero_add,eu,f4,e6,sub_zero,add_zero]
  field_simp [hc];ring
 have hd:∀ u∈eE a b,HasDerivAt (fun t:ℝ => -ej (t/c))
  (-(c⁻¹/(1+(u/c)^2))) u:=fun u _=>by
  have h1:=((Real.hasDerivAt_arctan (u/c)).comp u
   ((hasDerivAt_id u).div_const c)).neg
  exact h1.congr_deriv (by simp only[one_div];ring)
 rw[kx,dD fun u _=>hpt u,eg hd
  (((continuous_const.div (continuous_const.add ((continuous_id.div_const c).pow 2)) fun u=>ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _))).neg).intervalIntegrable a b)]
 ring
lemma cU {x₁ x₂ y1 y2:ℝ} {w:ℂ}
 (hx:x₁<w.re∧w.re<x₂) (hy:y1<w.im∧w.im<y2) :
 ((∫ r in x₁..x₂,((r:ℂ)+I*(y1:ℂ) - w)⁻¹) +I*(∫ t in y1..y2,((x₂:ℂ)+I*(t:ℂ) - w)⁻¹) -
  (∫ r in x₁..x₂,((r:ℂ)+I*(y2:ℂ) - w)⁻¹) -
  I*(∫ t in y1..y2,((x₁:ℂ)+I*(t:ℂ) - w)⁻¹)).im =
  2*π:=by
 have hhor:∀ y:ℝ,y≠w.im →(∫ r in x₁..x₂,((r:ℂ)+I*(y:ℂ) - w)⁻¹).im = -(ej ((x₂ - w.re)/(y - w.im)) - ej ((x₁ - w.re)/(y - w.im))):=by
  intro y hne
  have heq:∀ r:ℝ,(r:ℂ)+I*(y:ℂ) - w =(((r - w.re:ℝ):ℂ))+I*(((y - w.im:ℝ):ℂ)):=fun r=>by
   apply en <;> simp
  simp_rw [heq]
  rw[eZ
   (fun u:ℝ => (u:ℂ)+I*(((y - w.im:ℝ):ℂ)) |> Inv.inv) w.re]
  exact bM (sub_ne_zero.2 hne)
 have hver:∀ x0:ℝ,x0≠w.re →(I*∫ t in y1..y2,((x0:ℂ)+I*(t:ℂ) - w)⁻¹).im =ej ((y2 - w.im)/(x0 - w.re)) - ej ((y1 - w.im)/(x0 - w.re)):=by
  intro x0 hne
  have heq:∀ t:ℝ,I*((x0:ℂ)+I*(t:ℂ) - w)⁻¹ =(((t - w.im:ℝ):ℂ)+I*(((w.re - x0:ℝ):ℂ)))⁻¹:=fun t=>by
   have h1:(x0:ℂ)+I*(t:ℂ) - w =I*(((t - w.im:ℝ):ℂ)+I*(((w.re - x0:ℝ):ℂ))):=by
    apply en <;> simp
   rw[h1,mul_inv,← mul_assoc,mul_comm I I⁻¹,inv_mul_cancel₀ gu,one_mul]
  rw[← dB]
  simp_rw [heq]
  rw[eZ
   (fun u:ℝ=>((u:ℂ)+I*(((w.re - x0:ℝ):ℂ)))⁻¹) w.im,
   bM (sub_ne_zero.2 (ne_comm.1 hne))]
  simp only[show ∀ a:ℝ,a/(w.re - x0) = -(a/(x0 - w.re)) from fun a=>by
   rw[← div_neg,neg_sub],fX];ring
 simp only[gZ,eR,hhor y1 hy.1.ne,hhor y2 hy.2.ne',hver x₂ hx.2.ne',hver x₁ hx.1.ne]
 have hp1:0<x₂ - w.re:=sub_pos.2 hx.2
 have hp2:0<w.re - x₁:=sub_pos.2 hx.1
 have hq1:0<w.im - y1:=sub_pos.2 hy.1
 have hq2:0<y2 - w.im:=sub_pos.2 hy.2
 have hinv:∀ {a b:ℝ},0<a→0<b →ej (a/b)+ej (b/a)=π/2:=fun ha hb=>by
  have := Real.arctan_inv_of_pos (div_pos ha hb)
  rw[inv_div] at this;linarith
 have hn1:(x₂ - w.re)/(y1 - w.im) = -((x₂ - w.re)/(w.im - y1)):=by
  rw[← div_neg,neg_sub]
 have hn2:(x₁ - w.re)/(y1 - w.im)=(w.re - x₁)/(w.im - y1):=by
  rw[← neg_div_neg_eq,neg_sub,neg_sub]
 have hn3:(x₁ - w.re)/(y2 - w.im) = -((w.re - x₁)/(y2 - w.im)):=by
  rw[← neg_div,neg_sub]
 have hn4:(y2 - w.im)/(x₁ - w.re) = -((y2 - w.im)/(w.re - x₁)):=by
  rw[← div_neg,neg_sub]
 have hn5:(y1 - w.im)/(x₂ - w.re) = -((w.im - y1)/(x₂ - w.re)):=by
  rw[← neg_div,neg_sub]
 have hn6:(y1 - w.im)/(x₁ - w.re)=(w.im - y1)/(w.re - x₁):=by
  rw[← neg_div_neg_eq,neg_sub,neg_sub]
 rw[hn1,hn2,hn3,hn4,hn5,hn6,fX,fX,fX,fX]
 linarith [hinv hp1 hq1,hinv hp2 hq1,hinv hp1 hq2,hinv hp2 hq2]
noncomputable def bf (f:ℂ→ℂ) (x₁ x₂ y1 y2:ℝ):ℝ :=((∫ r in x₁..x₂,f ((r:ℂ)+I*(y1:ℂ))) +I*(∫ t in y1..y2,f ((x₂:ℂ)+I*(t:ℂ))) -
 (∫ r in x₁..x₂,f ((r:ℂ)+I*(y2:ℂ))) -
 I*(∫ t in y1..y2,f ((x₁:ℂ)+I*(t:ℂ)))).im
noncomputable def bw {g:ℕ} (x:Fin (2*g)→ℝ) (r:ℝ):ℝ :=∑ m:Fin g,
 let a:=x (ae m)
 let b:=x (aa m)
 if r ≤ a then 0
 else if b ≤ r then π
 else π - 2*π *(af x m (fS ((2*r - (a+b))/(b - a))) m).re
lemma cV {g:ℕ} {x:Fin (2*g)→ℝ} (hx:ad x)
 (s:Fin g→ℝ) :
 Continuous (bw x) ∧
 (∀ r:ℝ,r≤O x 0→bw x r=0) ∧
 (∀ r:ℝ,0≤r→bw x r=(g:ℝ)*π) ∧
 (∀ r:ℝ,(d4 (-I*(bw x r:ℂ)) *
  aj x s (r:ℂ)).im=0):=by
 let term:Fin g→ℝ→ℝ:=fun m r =>
  let a:=x (ae m);let b:=x (aa m)
  if r ≤ a then 0 else if b ≤ r then π
  else π - 2*π*(af x m (fS ((2*r - (a+b))/(b - a))) m).re
 have hab:∀ m:Fin g,x (ae m)<x (aa m):=fun m =>hx.1 (Fin.lt_def.2 (by dsimp[ae,aa];omega))
 have hre0:∀ m:Fin g,(af x m 0 m).re=0:=fun m=>by simp[af]
 have hrep:∀ m:Fin g,(af x m π m).re=1/2:=fun m=>by
  have := congrArg e3 ((aq hx m m).2.2.2.1 π)
  rw[show 2*π - π=π by ring] at this
  have hpm:(dl x m m).re=0:=by simp[dl]
  simp[hpm] at this;linarith
 have htc:∀ m:Fin g,Continuous (term m):=fun m=>by
  let a:=x (ae m);let b:=x (aa m)
  let mid:ℝ→ℝ:=fun r =>π - 2*π*(af x m (fS ((2*r - (a+b))/(b - a))) m).re
  have hmc:Continuous mid:=continuous_const.sub (continuous_const.mul
   (Complex.continuous_re.comp ((continuous_iff_continuousAt.2 fun φ =>((aq hx m m).1 φ).continuousAt).comp
    (Real.continuous_arccos.comp (by fun_prop)))))
  have hma:mid a=0:=by
   dsimp only[mid];rw[show (2*a - (a+b))/(b - a) = -1 by
    have hd:b - a≠0:=(sub_pos.2 (hab m)).ne';field_simp [hd];ring,Real.arccos_neg_one,hrep m];ring
  have hmb:mid b=π:=by
   dsimp only[mid];rw[show (2*b - (a+b))/(b - a)=1 by
    have hd:b - a≠0:=(sub_pos.2 (hab m)).ne';field_simp [hd];ring,Real.arccos_one,hre0 m];ring
  have h1 : Continuous fun r : ℝ=>if b ≤ r then π else mid r :=Continuous.if_le continuous_const hmc continuous_const continuous_id fun r hr=>by
   subst hr;exact hmb.symm
  exact Continuous.if_le continuous_const h1 continuous_id continuous_const fun r hr=>by
   subst hr;exact hma.symm.trans (if_neg (not_le.2 (hab m))).symm
 refine⟨continuous_finsetSum dO fun m _=>htc m,fun r hr => ?_,fun r hr => ?_,fun r => ?_⟩
 · refine e0 fun m _=>if_pos (hr.trans ?_)
   rw[an x (s:=0) (by change 0<2*g;have := m.2;omega)]
   exact hx.1.monotone (Fin.le_def.2 (by dsimp[ae];omega))
 · simp only[bw]
   rw[dE rfl fun m _ =>(if_neg (not_le.2 ((hx.2 (ae m)).trans_le hr))).trans
    (if_pos ((hx.2 (aa m)).le.trans hr)),gK,f5,
    Fintype.card_fin,nsmul_eq_mul]
 · obtain⟨_,hov,hgap,_⟩:=a9 hx s
   by_cases hex : ∃ m : Fin g,r∈ey (x (ae m)) (x (aa m))
   · obtain⟨m,hm⟩:=hex
     let a:=x (ae m);let b:=x (aa m)
     set φ:=fS ((2*r - (a+b))/(b - a))
     have ha:(2*r - (a+b))/(b - a)∈ey (-1:ℝ) 1 :=⟨(lt_div_iff₀ (sub_pos.2 (hab m))).2 (by linarith [hm.1]),(div_lt_iff₀ (sub_pos.2 (hab m))).2 (by linarith [hm.2])⟩
     have hφ:φ∈d3 (0:ℝ) π :=⟨(Real.arccos_pos.2 ha.2).le,(Real.arccos_lt_pi.2 ha.1).le⟩
     have hpr:dd x m φ=r:=by
      have hca:=iw ha.1.le ha.2.le
      have hd:b - a≠0:=(sub_pos.2 (hab m)).ne'
      change (a+b)/2+(b - a)/2*dX φ=r
      rw[hca];field_simp [hd];ring
     have hcs:bw x r=(((Finset.univ.filter fun k:Fin g=>k.1<m.1).card:ℕ):ℝ) *π+(π - 2*π*(af x m φ m).re):=by
      change (∑ k:Fin g,term k r)=_
      rw[← gM dO _ (dx m),add_comm]
      congr 1
      · rw[show (∑ k∈Finset.univ.erase m,term k r) =∑ k∈Finset.univ.erase m,if k.1 < m.1 then π else 0 from
         dE rfl fun k hk=>by
          have hne:k.1≠m.1:=fun e=>(Finset.mem_erase.1 hk).1 (eK e)
          rcases lt_or_gt_of_ne hne with hl | hg'
          · have hbr:x (aa k)≤r :=(hx.1.monotone (Fin.le_def.2 (by dsimp[aa,ae];omega))).trans hm.1.le
            rw[if_pos hl];dsimp only[term]
            rw[if_neg (not_le.2 ((hab k).trans_le hbr)),if_pos hbr]
          · have har:r≤x (ae k):=hm.2.le.trans (hx.1.monotone (Fin.le_def.2 (by dsimp[aa,ae];omega)))
            rw[if_neg (not_lt.2 hg'.le)];dsimp only[term];rw[if_pos har]]
        rw[Finset.sum_ite,gC,add_zero,gK,nsmul_eq_mul,
         show ((Finset.univ.erase m).filter fun k:Fin g=>k.1 < m.1) =Finset.univ.filter fun k:Fin g=>k.1<m.1 by
          ext k;simp only[fk,hV,dx,true_and,and_true]
          exact⟨fun h=>h.2,fun h=>⟨fun e=>by subst e;exact lt_irrefl _ h,h⟩⟩]
      · dsimp only[term];rw[if_neg (not_le.2 hm.1),if_neg (not_le.2 hm.2)]
     set N:ℕ:=(Finset.univ.filter fun k:Fin g=>k.1<m.1).card+1
     have hexp:d4 (-I*(bw x r:ℂ)) *(-(((gE (π/2*di x m m):ℝ):ℂ)) *d4 (-2*(π:ℂ)*I*(((af x m φ m).re:ℝ):ℂ))) = -((-1:ℂ)^N)*((gE (π/2*di x m m):ℝ):ℂ):=by
      rw[hcs,show d4 (-I*(((((Finset.univ.filter fun k:Fin g=>k.1 < m.1).card:ℕ):ℝ) *π+(π - 2*π*(af x m φ m).re):ℝ):ℂ)) *(-(((gE (π/2*di x m m):ℝ):ℂ)) *d4 (-2*(π:ℂ)*I*(((af x m φ m).re:ℝ):ℂ))) = -(((gE (π/2*di x m m):ℝ):ℂ)) *
       (d4 (-I*(((((Finset.univ.filter fun k:Fin g=>k.1<m.1).card:ℕ):ℝ) *π+(π - 2*π*(af x m φ m).re):ℝ):ℂ)) *
       d4 (-2*(π:ℂ)*I*(((af x m φ m).re:ℝ):ℂ))) by ring,
       ← ep,
       show -I*(((((Finset.univ.filter fun k:Fin g=>k.1 < m.1).card:ℕ):ℝ) *π+(π - 2*π*(af x m φ m).re):ℝ):ℂ) + -2*(π:ℂ)*I*(((af x m φ m).re:ℝ):ℂ) =
        (N:ℂ)*(-(π:ℂ)*I) by dsimp[N];push_cast;ring,
       fr,show -(π:ℂ)*I = -((π:ℂ)*I) by ring,
       jd,gL,inv_neg,inv_one];ring
     rw[← hpr,hov m φ hφ,hpr,← mul_assoc,hexp]
     rcases neg_one_pow_eq_or ℂ N with h | h <;>(rw[h];simp[-d2])
   · have hno:∀ m,r∉ey (x (ae m)) (x (aa m)):=fun m h=>hex ⟨m,h⟩
     have hcn:∃ N:ℕ,bw x r=(N:ℝ)*π:=by
      refine⟨(Finset.univ.filter fun m:Fin g=>x (aa m)≤r).card,?_⟩
      simp only[bw,show ∀ m:Fin g,(if r ≤ x (ae m) then (0 : ℝ) else if x (aa m) ≤ r then π
       else π - 2*π *(af x m (fS ((2*r - (x (ae m)+x (aa m))) /(x (aa m) - x (ae m)))) m).re) =
       if x (aa m) ≤ r then π else 0 from fun m=>by
        by_cases h1 : r ≤ x (ae m)
        · rw[if_pos h1,if_neg (not_le.2 (h1.trans_lt (hab m)))]
        · rw[if_neg h1];by_cases h2 : x (aa m) ≤ r
          · rw[if_pos h2,if_pos h2]
          · exact(hno m ⟨lt_of_not_ge h1,lt_of_not_ge h2⟩).elim,
       Finset.sum_ite,gC,add_zero,gK,nsmul_eq_mul]
     obtain⟨N,hN⟩:=hcn
     rw[hN,show -I*(((N:ℝ)*π:ℝ):ℂ) =
      (N:ℂ)*(-((π:ℂ)*I)) by push_cast;ring,
      fr,jd,gL,inv_neg,inv_one]
     rcases neg_one_pow_eq_or ℂ N with h | h <;> simp[h,(hgap r hno).1]
open Complex Filter Topology MeasureTheory Metric Set Finset
lemma aV {g:ℕ} {x:Fin (2*g)→ℝ}
 (hx:ad x) (s:Fin g→ℝ) (r₀:ℝ) :
 ∃ (μ:ℕ) (η:ℝ) (M:ℂ→ℂ),0<η ∧ContinuousOn M (closedBall (r₀:ℂ) η∩{z:ℂ | 0≤z.im}) ∧(∀ z∈ball (r₀:ℂ) η,0<z.im→DifferentiableAt ℂ M z) ∧M (r₀:ℂ)≠0 ∧(∀ z∈closedBall (r₀:ℂ) η,0≤z.im →aj x s z=(z - (r₀:ℂ))^μ*M z) ∧(aj x s (r₀:ℂ)=0→1≤μ) ∧
  (∀ m:Fin g,∀ φ0∈Ioo (0:ℝ) π,r₀=dd x m φ0 →bp x s m φ0+bp x s m (2*π - φ0)≤μ) ∧
  (∀ m:Fin g,r₀=x (ae m)→bp x s m π≤μ) ∧
  (∀ m:Fin g,r₀=x (aa m)→bp x s m 0≤μ):=by
 have hS:=aB hx
 have hBS:dl x=ab (di x):=rfl
 let S:=di x;let B:=dl x
 have hord:∀ {m:Fin g} {ψ:ℝ} {a:ℕ} {P:ℝ→ℂ} {w:ℝ→ℂ} {w':ℂ} {G:ℂ→ℂ},P ψ≠0→w'≠0→G 0≠0→ContinuousAt P ψ→ContinuousAt G 0 →HasDerivAt w w' 0→w 0=0 →(∀ᶠ t:ℝ in 𝓝[>] 0,(ag x s m (ψ+t):ℂ)=P (ψ+t)*(w t^a*G (w t))) →bp x s m ψ≤a:=by
  intro m ψ a P w w' G hP0 hw' hG0 hPc hGc hwd hw0 hev
  have hwt:Tendsto w (𝓝[>] 0) (𝓝 0):=hw0 ▸ hwd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hPt:Tendsto (fun t:ℝ=>P (ψ+t)) (𝓝[>] 0) (𝓝 (P ψ)):=(hPc.tendsto.comp (by simpa using (tendsto_const_nhds (x:=ψ)).add (tendsto_id (x:=𝓝 (0:ℝ))))).mono_left nhdsWithin_le_nhds
  have h0t:ag x s m ψ=0 →Tendsto (fun t:ℝ=>(ag x s m (ψ+t):ℂ)) (𝓝[>] 0) (𝓝 0):=fun h0=>by
   have hc:Continuous fun t:ℝ=>(ag x s m (ψ+t):ℂ):=continuous_ofReal.comp ((au hx s m).2.2.2.1.comp
    (continuous_const.add continuous_id))
   simpa[h0] using (hc.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
  dsimp only[bp];split_ifs with h0 hd
  · by_contra hlt;interval_cases a
    · exact mul_ne_zero hP0 hG0 (tendsto_nhds_unique ((hPt.mul (hGc.tendsto.comp hwt)).congr'
       (hev.mono fun t ht=>by simpa using ht.symm)) (h0t h0))
    · have h1:=(hasDerivAt_iff_tendsto_slope.1
       (((by
        simpa using ((au hx s m).2.2.2.2.2.1 ψ).hasDerivAt :
        HasDerivAt (ag x s m) (deriv (ag x s m) ψ) (ψ+0))).comp (0:ℝ)
        ((hasDerivAt_id (0:ℝ)).const_add ψ))).mono_left
       (nhdsWithin_mono 0 fun t (ht:0<t)=>ht.ne')
      have h1c:Tendsto (fun t:ℝ=>(slope (fun u=>ag x s m (ψ+u)) 0 t:ℂ))
       (𝓝[>] 0) (𝓝 0):=by
       rw[hd,zero_mul] at h1
       exact(continuous_ofReal.continuousAt (x:=0)).tendsto.comp h1
      have hsl1:Tendsto (fun t:ℝ=>(ag x s m (ψ+t):ℂ)/(t:ℂ))
       (𝓝[>] 0) (𝓝 0):=h1c.congr fun t=>by simp[slope_def_field,h0,div_eq_inv_mul]
      have hws:Tendsto (fun t:ℝ=>w t/(t:ℂ)) (𝓝[>] 0) (𝓝 w'):=((hasDerivAt_iff_tendsto_slope.1 hwd).mono_left
       (nhdsWithin_mono 0 fun t (ht:0<t)=>ht.ne')).congr fun t=>by
       simp[slope,hw0,real_smul,div_eq_inv_mul]
      exact mul_ne_zero hP0 (mul_ne_zero hw' hG0) (tendsto_nhds_unique
       ((hPt.mul (hws.mul (hGc.tendsto.comp hwt))).congr' (hev.mono fun t ht=>by
        change P (ψ+t)*(w t/↑t*G (w t))=_;rw[ht,pow_one];ring)) hsl1)
  · by_contra ha;replace ha:a=0:=by omega
    subst ha;exact mul_ne_zero hP0 hG0 (tendsto_nhds_unique
     ((hPt.mul (hGc.tendsto.comp hwt)).congr' (hev.mono fun t ht=>by simpa using ht.symm))
     (h0t h0))
  · exact gF _
 have hPnz:∀ m ψ,av S m ((af x m ψ m).re - s m)≠0 :=fun _ _=>eU _
 have hPct:∀ m,Continuous fun ψ=>av S m ((af x m ψ m).re - s m):=fun m=>Complex.continuous_exp.comp (continuous_const.add (continuous_const.mul
  (continuous_ofReal.comp ((continuous_re.comp (continuous_iff_continuousAt.2 fun ψ =>((aq hx m m).1 ψ).continuousAt)).sub continuous_const))))
 have jT:∀ (m:Fin g) (u:Fin g→ℂ) (nm:Fin g→ℤ),de B (fun i=>((u i - (s i:ℂ))+B m i)+(nm i:ℂ)) =cexp (-I * ↑π*(B m m+2*(u m - (s m:ℂ)))) *de B (fun i=>u i - (s i:ℂ)):=fun m u nm=>by
  let em : Fin g→ℤ:=fun l=>if l=m then 1 else 0
  have heq:(fun i=>((u i - (s i:ℂ))+B m i)+(nm i:ℂ)) =fun i=>((u i - (s i:ℂ))+∑ l,ab S i l*(em l:ℂ))+(nm i:ℂ):=funext fun i=>by
   have hsym:S m i=S i m:=Matrix.IsSymm.apply hS.1 i m
   simp[em,B,hBS,S,ab,hsym]
  change de (dl x) _ = _;rw[heq,hBS,aO,a5 hS.1]
  congr 1;congr 1;congr 1
  have hq1:(∑ j,∑ k,(em j:ℂ)*ab S j k*(em k:ℂ))=B m m:=by
   rw[sum_eq_single m (fun j _ hj=>by simp[em,hj]) (by simp),sum_eq_single m (fun k _ hk=>by simp[em,hk]) (by simp)];simp[em,B,hBS,S]
  have hq2:(∑ j,(em j:ℂ)*(u j - ↑(s j)))=u m - ↑(s m):=by
   rw[sum_eq_single m (fun j _ hj=>by simp[em,hj]) (by simp)];simp[em]
  rw[hq1,hq2]
 by_cases hbr : ∃ t₀ : Fin (2*g+1),r₀=O x t₀
 · obtain⟨t₀,rfl⟩:=hbr
   by_cases ht2g : t₀.1=2*g
   · have hr0:O x t₀=0:=az x ▸ congrArg (O x) (eK ht2g)
     have hnz0:aj x s (O x t₀:ℂ)≠0:=fun h=>by
      have h1:=(a9 hx s).2.2.2 0 le_rfl;rw[hr0] at h;rw[h,zero_re] at h1;linarith
     exact⟨0,1,aj x s,zero_lt_one,(a9 hx s).1.mono inter_subset_right,fun z _ hz=>(bv hx s hz).differentiableAt,hnz0,fun _ _ _=>by simp,fun h=>(hnz0 h).elim,fun m φ0 _ h=>absurd (hr0 ▸ h) ((ao hx m).2.2.2.2.1 φ0).ne',fun m h=>absurd (hr0 ▸ h) (hx.2 (ae m)).ne',
      fun m h=>absurd (hr0 ▸ h) (hx.2 (aa m)).ne'⟩
   · have hlt:t₀.1<2*g:=iZ (Nat.le_of_lt_succ t₀.2) ht2g
     set r₀:=O x t₀
     have hr0x:r₀=x ⟨t₀.1,hlt⟩:=an x hlt
     let m:Fin g:=⟨t₀.1/2,by omega⟩
     obtain⟨δ,_,uLoc,hδ,_,hud,_,_,hueq,huodd⟩:=bR hx t₀
     let fp:ℂ→ℂ:=fun w=>de B (fun i=>uLoc w i - (s i:ℂ))
     let fm:ℂ→ℂ:=fun w=>de B (fun i => -uLoc w i - (s i:ℂ))
     have hfpd:DifferentiableOn ℂ fp (ball 0 δ):=fun w hw =>(ay hS fun i =>(hud i w hw).sub_const _).differentiableAt.differentiableWithinAt
     let E:ℂ→ℂ:=fun w=>cexp (-I * ↑π*(B m m+2*(-uLoc w m - (s m:ℂ))))
     have hEd:DifferentiableOn ℂ E (ball 0 δ):=fun w hw =>(((((hud m w hw).differentiableAt.neg.sub_const _).const_mul _).const_add _).const_mul
      _).cexp.differentiableWithinAt
     let φ0 : ℝ:=if t₀.1 % 2=0 then π else 0
     have hpt0:dd x m φ0=r₀:=by
      rw[hr0x];dsimp only[φ0,dd,ae,aa,m];split_ifs with he
      · rw[ga]
        have hx':x ⟨2*(t₀.1/2),by omega⟩=x ⟨t₀.1,hlt⟩:=congrArg x (eK (by dsimp;omega))
        linarith
      · rw[fR]
        have hx':x ⟨2*(t₀.1/2)+1,by omega⟩=x ⟨t₀.1,hlt⟩:=congrArg x (eK (by dsimp;omega))
        linarith
     have hfm_eq:∀ w∈ball (0:ℂ) δ,fp (-w)=E w*fm w:=fun w hw=>by
      let nm:Fin g→ℤ:=fun l =>(if m.1 ≤ l.1 then 1 else 0) - if t₀.1 % 2≠0∧l=m then 1 else 0
      have hrel:(fun i=>uLoc (-w) i - (s i:ℂ)) =fun i=>((-uLoc w i - (s i:ℂ))+B m i)+(nm i:ℂ):=funext fun i=>by
       have ho:=huodd i w hw
       have hu1:=(aq hx m i).2.2.2.2.1 φ0 (by
        dsimp[φ0];split_ifs <;> exact⟨by positivity,by linarith [ec]⟩)
       rw[hpt0] at hu1
       have h1:=(aq hx m i).2.2.2.1 φ0
       have h2:=(aq hx m i).2.2.1 0;rw[zero_add] at h2
       have h2i:2*Z x (r₀:ℂ) i=(nm i:ℂ)+B m i:=by
        dsimp only[nm,φ0] at h1 hu1 ⊢;push_cast
        by_cases he : t₀.1 % 2=0
        · simp only[he,↓reduceIte,ne_eq,not_true_eq_false,false_and,sub_zero] at h1 hu1 ⊢
          rw[show 2*π - π=π by ring,hu1] at h1
          by_cases hmi : m.1 ≤ i.1 <;> simp only[hmi,↓reduceIte] at h1 ⊢ <;>
           push_cast at h1 ⊢ <;> (dsimp only[B];linear_combination h1)
        · simp only[he,↓reduceIte,ne_eq,not_false_eq_true,true_and,sub_zero] at h1 hu1 ⊢
          rw[h2,hu1] at h1
          by_cases him : i=m <;> by_cases hmi : m.1 ≤ i.1 <;>
           simp only[him,hmi,↓reduceIte] at h1 ⊢ <;> push_cast at h1 ⊢ <;>
           (dsimp only[B];linear_combination h1)
       linear_combination ho+h2i
      dsimp only[fp,fm,E];rw[hrel,jT]
     let sq : ℂ→ℂ:=fun z=>if z=r₀ then 0 else cexp ((1/2 : ℂ)*ed (z - r₀))
     let η:ℝ:=(δ/2)^2;have hη:0<η:=by positivity
     have hsq_p:∀ z∈closedBall (r₀:ℂ) η,0≤z.im →sq z∈ball (0:ℂ) δ∧(sq z)^2=z - r₀∧0≤(sq z).re∧0≤(sq z).im:=by
      intro z hzb hzi;by_cases hz : z=r₀
      · subst hz;simp[sq,hδ]
      · have hsub:z - r₀≠0:=sub_ne_zero.2 hz
        have hsn:‖sq z‖=√‖z - r₀‖:=by
         simp only[sq,if_neg hz,norm_exp,mul_re,iz]
         rw[d9,fL (norm_pos_iff.2 hsub)];congr 1;simp;ring
        have hsb:sq z∈ball (0:ℂ) δ:=by
         rw[mem_ball_zero_iff,hsn]
         have :√‖z - r₀‖≤δ/2:=ex (half_pos hδ).le ▸ d5 (by rwa[mem_closedBall,dist_eq_norm] at hzb);linarith
        have hsq2:(sq z)^2=z - r₀:=by
         simp only[sq,if_neg hz,← fr]
         rw[show (2:ℕ)*((1/2:ℂ)*ed (z - r₀))=ed (z - r₀) by push_cast;ring,gb hsub]
        have h1:0≤arg (z - r₀):=arg_nonneg_iff.2 (by simpa using hzi)
        have h2:arg (z - r₀)≤π:=arg_le_pi _
        have him2:((1/2:ℂ)*ed (z - r₀)).im=arg (z - r₀)/2:=by
         simp[mul_im,f3];ring
        refine⟨hsb,hsq2,?_,?_⟩ <;> simp only[sq,if_neg hz,iB,Complex.exp_im,him2]
        · exact mul_nonneg (eB _) (Real.cos_nonneg_of_mem_Icc ⟨by linarith,by linarith⟩)
        · exact mul_nonneg (eB _) (g1 ⟨by linarith,by linarith⟩)
     have hfp_nz:∃ w∈ball (0:ℂ) δ,fp w≠0:=by
      obtain⟨u,hu,hunz⟩:=bF hx s
       (Metric.isOpen_ball.inter (isOpen_lt continuous_const continuous_im))
       ⟨r₀+I * ↑(η/2),by rw[mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul,norm_I,one_mul,norm_real,dF,abs_of_pos (half_pos hη)];exact half_lt_self hη,by simp[hη]⟩ fun _ h=>h.2
      obtain⟨hsb,hsq2,hre,him⟩:=hsq_p u (ball_subset_closedBall hu.1) hu.2.le
      refine⟨sq u,hsb,fun h0=>hunz ?_⟩
      have heq:=hueq (sq u) hsb hre him;rw[hsq2,add_sub_cancel] at heq
      dsimp only[aj];rw[← heq];exact mul_eq_zero_of_left h0 _
     obtain⟨a,Gp,hGpd,hGp0,hfac⟩:=cp hδ hfpd hfp_nz
     have hsq_c:ContinuousOn sq (closedBall (r₀:ℂ) η∩{z:ℂ | 0≤z.im}):=fun z hz=>by
      by_cases hzr : z=r₀
      · subst hzr;refine Metric.continuousWithinAt_iff.2 fun ε hε =>⟨min η (ε^2),lt_min hη (sq_pos_of_pos hε),fun w _ hwd => ?_⟩
        simp only[sq,if_pos rfl,dist_zero_right]
        by_cases hwr : w=r₀
        · simp[hwr,hε]
        · simp only[if_neg hwr,norm_exp,mul_re,iz]
          rw[show ((1/2:ℂ).re*fz ‖w - r₀‖ - (1/2:ℂ).im*(ed (w - r₀)).im) =
           fz ‖w - r₀‖*(1/2) by norm_num;ring,
           ← fL (norm_pos_iff.2 (sub_ne_zero.2 hwr)),← d9,← ex hε.le]
          exact i5 (norm_nonneg _) (lt_of_lt_of_le (by simpa[dist_eq_norm] using hwd) (min_le_right _ _))
      · have jX:z - r₀∈slitPlane→ContinuousWithinAt sq
         (closedBall (r₀:ℂ) η∩{z | 0≤z.im}) z:=fun hsl =>
         (by
          have hf:ContinuousAt (fun w:ℂ=>cexp ((1/2:ℂ)*ed (w - r₀))) z:=ContinuousAt.comp (g:=fun u=>cexp ((1/2:ℂ)*ed u)) (Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul (Complex.hasDerivAt_log hsl).continuousAt)) (continuousAt_id.sub continuousAt_const)
          exact(hf.congr (Eventually.mono (isOpen_compl_singleton.mem_nhds
           (show z∈({(r₀:ℂ)}ᶜ:Set ℂ) from hzr)) fun w (hw:w≠r₀)=>
           (if_neg hw).symm)).continuousWithinAt)
        rcases lt_or_eq_of_le (show 0≤z.im from hz.2) with hzi | hzi
        · exact jX (mem_slitPlane_iff.2 (Or.inr (by simp[hzi.ne'])))
        · rcases lt_or_gt_of_ne (show z.re≠r₀ from fun h =>hzr (en h (by simp[← hzi]))) with hlt' | hgt'
          · have hsl:(r₀:ℂ) - z∈slitPlane :=mem_slitPlane_iff.2 (Or.inl (by simp;linarith))
            have hc:ContinuousAt (fun w:ℂ=>I*cexp ((1/2:ℂ)*ed (r₀ - w))) z :=continuousAt_const.mul (ContinuousAt.comp (g:=fun u=>cexp ((1/2:ℂ)*ed u))
             (Complex.continuous_exp.continuousAt.comp
              (continuousAt_const.mul (Complex.hasDerivAt_log hsl).continuousAt))
             (continuousAt_const.sub continuousAt_id))
            have heq_f:∀ w∈closedBall (r₀:ℂ) η,0≤w.im→w.re<r₀ →I*cexp ((1/2:ℂ)*ed (r₀ - w))=sq w:=fun w hwb hwi hwr=>by
             have hwn:(r₀:ℂ) - w≠0:=fun h=>by
              have := congrArg e3 h;simp at this;linarith
             have h1:(I*cexp ((1/2:ℂ)*ed (r₀ - w)))^2=w - r₀:=by
              rw[mul_pow,I_sq,neg_one_mul,← fr,
               show (2:ℕ)*((1/2:ℂ)*ed (r₀ - w))=ed (r₀ - w) by push_cast;ring,
               gb hwn];ring
             have h2:=(hsq_p w hwb hwi).2
             rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h1.trans h2.1.symm) with he | he
             · exact he
             · have ha1 : -π<arg (r₀ - w):=neg_pi_lt_arg _
               have ha2:arg (r₀ - w)≤0:=by
                by_contra hp;push Not at hp
                have hpi:arg (r₀ - w)<π:=lt_of_le_of_ne (iV _) fun e=>by
                 have := (Complex.arg_eq_pi_iff.1 e).1;simp at this;linarith [hwr]
                have h0:0<(r₀ - w).im:=by
                 have hs:0<((r₀:ℂ) - w).im/‖(r₀:ℂ) - w‖:=Complex.sin_arg ((r₀:ℂ) - w) ▸ dV hp hpi
                 exact(div_pos_iff_of_pos_right (norm_pos_iff.2 hwn)).1 hs
                simp at h0;linarith [hwi]
               have him_p:0<(I*cexp ((1/2:ℂ)*ed (r₀ - w))).im:=by
                simp only[mul_im,I_re,I_im,zero_mul,one_mul,zero_add,iB,mul_re,f3,one_div,inv_re,inv_im,re_ofNat,im_ofNat,normSq_ofNat,neg_zero,zero_div,sub_zero,add_zero]
                rw[show (2:ℝ)/(2*2)*((r₀:ℂ) - w).arg=arg (r₀ - w)/2 by ring]
                exact mul_pos (iv _) (fi ⟨by linarith,by linarith⟩)
               rw[he,neg_im] at him_p;linarith [h2.2.2]
            exact hc.continuousWithinAt.congr_of_eventuallyEq
             (Eventually.mono (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds
              ((isOpen_lt continuous_re continuous_const).mem_nhds hlt')))
              fun w hw=>(heq_f w hw.1.1 hw.1.2 hw.2).symm) (heq_f z hz.1 hz.2 hlt').symm
          · exact jX (mem_slitPlane_iff.2 (Or.inl (by simp;linarith)))
     let Q:ℂ→ℂ:=fun w=>(-1:ℂ)^a*(E w)⁻¹*Gp w*Gp (-w)
     have hQd:DifferentiableOn ℂ Q (ball 0 δ):=fun w hw =>((((hEd w hw).inv (eU _)).const_mul _).mul (hGpd w hw)).mul
      (hGpd.comp differentiable_neg.differentiableOn (fun _ hu=>by simpa using hu) w hw)
     let M:ℂ→ℂ:=fun z=>Q (sq z)
     have hM0:M r₀≠0:=by
      dsimp only[M,Q,sq];rw[if_pos rfl,neg_zero]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
       (inv_ne_zero (by dsimp[E];exact eU _))) hGp0) hGp0
     have hHM:∀ z∈closedBall (r₀:ℂ) η,0≤z.im →aj x s z=(z - r₀)^a*M z:=fun z hzb hzi=>by
      obtain⟨hsb,hsq2,hre,him⟩:=hsq_p z hzb hzi
      have hu:=hueq (sq z) hsb hre him;rw[hsq2,add_sub_cancel] at hu
      have hfm:fm (sq z)=(E (sq z))⁻¹*fp (-sq z):=by
       rw[hfm_eq _ hsb,inv_mul_cancel_left₀ (eU _)]
      dsimp only[aj,M,Q];rw[← hu]
      change fp (sq z)*fm (sq z)=_
      rw[hfm,hfac (sq z),hfac (-sq z),sub_zero,
       show (-sq z - 0:ℂ) = -1*sq z by ring,mul_pow,← hsq2,← pow_mul,
       mul_comm 2 a,pow_mul];ring
     have hwt_br:bp x s m φ0≤a:=by
      let R:ℝ:=(x (aa m) - x (ae m))/2
      have hRp:0 < R:=half_pos (sub_pos.2 (hx.1 (Fin.lt_def.2
       (by dsimp[ae,aa];omega))))
      let ξ : ℂ:=if t₀.1 % 2=0 then 1 else I
      let w:ℝ→ℂ:=fun t=>ξ * ↑(√(2*R)) * ↑(dQ (t/2))
      have hξn:ξ≠0:=by dsimp[ξ];split_ifs <;> simp[I_ne_zero]
      have hwd:HasDerivAt w (ξ * ↑(√(2*R))*(1/2:ℂ)) 0:=by
       have h1:HasDerivAt (fun t:ℝ=>dQ (t/2)) (1/2) 0 :=(((hasDerivAt_id (0:ℝ)).div_const (2:ℝ)).sin).congr_deriv (by simp)
       have h2:HasDerivAt w (ξ * ↑(√(2*R))*ofRealCLM (1/2)) 0 :=(ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 h1).const_mul (ξ * ↑(√(2*R)))
       exact h2.congr_deriv (by simp[ofRealCLM_apply])
      have hwp:∀ t:ℝ,(dd x m (φ0+t):ℂ)=r₀+(w t)^2:=fun t=>by
       have h2s:2*R*dQ (t/2)^2=R*(1 - dX t):=by
        have := Real.cos_two_mul (t/2);rw[show 2*(t/2)=t by ring] at this
        nlinarith [ie (t/2)]
       have hsqR:√(2*R)^2=2*R:=eD (by positivity)
       dsimp only[w,ξ,φ0];by_cases he : t₀.1 % 2=0
       · simp only[if_pos he,one_mul,mul_pow,← ofReal_pow,hsqR,← ofReal_mul,← ofReal_add]
         congr 1;rw[h2s,← hpt0];simp only[φ0,if_pos he,dd,ae,aa,R]
         rw[show dX (π+t) = -dX t by rw[add_comm,Real.cos_add_pi],ga];ring
       · simp only[if_neg he,mul_pow,I_sq,← ofReal_pow,hsqR]
         rw[mul_assoc,← ofReal_mul,neg_one_mul,← ofReal_neg,← ofReal_add];congr 1
         rw[h2s,← hpt0];simp only[φ0,if_neg he,zero_add,dd,ae,aa,fR,R];ring
      have hwb_ev:∀ᶠ t:ℝ in 𝓝[>] 0,t<π∧w t∈ball (0:ℂ) δ ∧0≤(w t).re∧0≤(w t).im:=by
       filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (lt_min ec
        (div_pos hδ (Real.sqrt_pos.2 (by positivity:0<2*R)))))] with t (ht1:0<t) (ht2:t<min π (δ/√(2*R)))
       have htp:t<π:=lt_of_lt_of_le ht2 (min_le_left _ _)
       have hst:0≤dQ (t/2)∧dQ (t/2)<t/2 :=⟨g1 ⟨by positivity,by linarith⟩,Real.sin_lt (half_pos ht1)⟩
       have hnξ:‖ξ‖=1:=by dsimp[ξ];split_ifs <;> simp
       have h2Rp:0<√(2*R):=Real.sqrt_pos.2 (by positivity)
       refine⟨htp,?_,?_⟩
       · rw[mem_ball_zero_iff];dsimp only[w]
         rw[norm_mul,norm_mul,hnξ,one_mul,norm_real,norm_real,dF,dF,abs_of_pos h2Rp,abs_of_nonneg hst.1]
         have := (lt_div_iff₀ h2Rp).1 (lt_of_lt_of_le ht2 (min_le_right _ _))
         nlinarith
       · have hpr:0≤√(2*R)*dQ (t/2):=mul_nonneg h2Rp.le hst.1
         dsimp only[w,ξ];split_ifs <;>
          simp only[one_mul,mul_assoc,← ofReal_mul,ofReal_re,ofReal_im,I_mul_re,I_mul_im,neg_zero,le_rfl,hpr,and_self]
      have hGc0:=(hGpd.continuousOn 0 (mem_ball_self hδ)).continuousAt (ball_mem_nhds 0 hδ)
      have hwnz:ξ * ↑(√(2*R))*(1/2:ℂ)≠0:=mul_ne_zero (mul_ne_zero hξn
       (ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne')) (by norm_num)
      by_cases he : t₀.1 % 2=0
      · refine hord (w:=fun t => -w t) (hPnz m φ0) (neg_ne_zero.2 hwnz) hGp0
         (hPct m).continuousAt hGc0
         (hwd.neg.congr_of_eventuallyEq (Eventually.of_forall fun _=>rfl)) (by simp[w])
         (Eventually.mono (inter_mem self_mem_nhdsWithin hwb_ev)
          fun t ⟨ht0,htp,hwb,hre,him⟩=> ?_)
        have hu:=hueq (w t) hwb hre him;rw[← hwp t] at hu
        have hlo:(fun i=>af x m (φ0+t) i - (s i:ℂ)) =fun i=>((-uLoc (w t) i - (s i:ℂ))+B m i) +((if m.1 ≤ i.1 then (1 : ℤ) else 0 : ℤ) : ℂ):=funext fun i=>by
         have ht0':0 < t:=ht0
         have := (aq hx m i).2.2.2.2.2 (φ0+t)
          ⟨by simp[φ0,if_pos he,ht0'.le],by simp[φ0,if_pos he];linarith⟩
         rw[this,← congrFun hu i];ring
        rw[(au hx s m).1,hlo,jT]
        change av S m ((af x m (φ0+t) m).re - s m)*(E (w t)*fm (w t))=_
        rw[← hfm_eq (w t) hwb,hfac (-w t),sub_zero]
      · refine hord (hPnz m φ0) hwnz hGp0 (hPct m).continuousAt hGc0 hwd (by simp[w])
         (Eventually.mono (inter_mem self_mem_nhdsWithin hwb_ev) fun t ⟨ht0,htp,hwb,hre,him⟩=> ?_)
        have ht0':0 < t:=ht0
        have hu:=hueq (w t) hwb hre him;rw[← hwp t] at hu
        have hup:∀ i,af x m (φ0+t) i=Z x (dd x m (φ0+t):ℂ) i :=fun i=>(aq hx m i).2.2.2.2.1 _
         ⟨by simp[φ0,if_neg he,ht0'.le],by simp[φ0,if_neg he,htp.le]⟩
        rw[(au hx s m).1,show de B (fun i =>af x m (φ0+t) i - (s i:ℂ))=fp (w t) from
         congrArg (de B) (funext fun i=>by rw[hup i,congrFun hu i]),
         hfac (w t),sub_zero]
     refine⟨a,η,M,hη,hQd.continuousOn.comp hsq_c fun z hz=>(hsq_p z hz.1 hz.2).1,fun z hzb hzi=>(hQd.differentiableAt (Metric.isOpen_ball.mem_nhds
      (hsq_p z (ball_subset_closedBall hzb) hzi.le).1)).comp z
      (((((hasDerivAt_id z).sub_const (r₀:ℂ)).clog
       (mem_slitPlane_iff.2 (Or.inr (by simp[hzi.ne'])))).const_mul
       (1/2:ℂ)).cexp.differentiableAt.congr_of_eventuallyEq (Eventually.mono
        ((isOpen_lt continuous_const continuous_im).mem_nhds hzi) fun u (hu:0<u.im)=>
        if_neg fun h=>by rw[h,ofReal_im] at hu;exact lt_irrefl 0 hu)),
      hM0,hHM,fun h0=>by
       by_contra ha;replace ha:a=0:=by omega
       have h1:=hHM r₀ (mem_closedBall_self (x:=(r₀:ℂ)) hη.le) (by simp)
       rw[ha,pow_zero,one_mul,h0] at h1;exact hM0 h1.symm,
      fun m' φ' hφ' heq=>by
       have hd:x (ae m')<x (aa m'):=hx.1 (Fin.lt_def.2 (eV _))
       have hc1:=ei le_rfl hφ'.2.le hφ'.1
       have hc2:=ei hφ'.1.le le_rfl hφ'.2
       rw[fR] at hc1;rw[ga] at hc2
       have hlo:x (ae m')<dd x m' φ':=by
        dsimp only[dd,ae,aa] at hd ⊢;nlinarith
       have hhi:dd x m' φ'<x (aa m'):=by
        dsimp only[dd,ae,aa] at hd ⊢;nlinarith
       rw[← heq,hr0x] at hlo hhi
       have hl:2*m'.1<t₀.1:=Fin.lt_def.1 (hx.1.lt_iff_lt.1 hlo)
       have hr:t₀.1<2*m'.1+1:=Fin.lt_def.1 (hx.1.lt_iff_lt.1 hhi)
       omega,
      fun m' heq=>by
       have h1:t₀.1=2*m'.1:=congrArg ia (hx.1.injective (hr0x.symm.trans heq))
       rwa[show m'=m from eK (by dsimp[m];omega),← (if_pos (by omega):φ0=π)],
      fun m' heq=>by
       have h1:t₀.1=2*m'.1+1:=congrArg ia (hx.1.injective (hr0x.symm.trans heq))
       rwa[show m'=m from eK (by dsimp[m];omega),← (if_neg (by omega):φ0=0)]⟩
 · push Not at hbr
   obtain⟨δ,_,uLoc,hδ,_,hud,_,_,hueq⟩:=bE hx hbr
   let fp:ℂ→ℂ:=fun z=>de B (fun i=>uLoc z i - (s i:ℂ))
   let fm:ℂ→ℂ:=fun z=>de B (fun i => -uLoc z i - (s i:ℂ))
   have hfd:∀ sg:ℂ,DifferentiableOn ℂ
    (fun z=>de B (fun i=>sg*uLoc z i - (s i:ℂ))) (ball r₀ δ):=
    fun sg z hz=>(ay hS fun i =>((hud i z hz).const_mul sg).sub_const _).differentiableAt.differentiableWithinAt
   obtain⟨w₀,hw₀,hwn⟩:=bF hx s
    (Metric.isOpen_ball.inter (isOpen_lt continuous_const continuous_im))
    ⟨r₀+I * ↑(δ/2),by rw[mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul,norm_I,one_mul,norm_real,dF,abs_of_pos (half_pos hδ)];exact half_lt_self hδ,by simpa using hδ⟩ fun _ h=>h.2
   dsimp only[aj] at hwn;rw[← hueq w₀ hw₀.1 hw₀.2.le] at hwn
   obtain⟨a,Gp,hGpd,hGp0,hfp⟩:=cp hδ
    (by simpa[fp] using hfd 1) ⟨w₀,hw₀.1,left_ne_zero_of_mul hwn⟩
   obtain⟨b,Gm,hGmd,hGm0,hfm⟩:=cp hδ
    (by simpa[fm] using hfd (-1)) ⟨w₀,hw₀.1,right_ne_zero_of_mul hwn⟩
   let η:=δ/2;have hη:0<η:=half_pos hδ
   have hsub:closedBall (r₀:ℂ) η⊆ball (r₀:ℂ) δ :=closedBall_subset_ball (half_lt_self hδ)
   have hMd:DifferentiableOn ℂ (fun z=>Gp z*Gm z) (ball r₀ δ):=hGpd.mul hGmd
   have hHM:∀ z∈closedBall (r₀:ℂ) η,0≤z.im →aj x s z=(z - r₀)^(a+b)*(Gp z*Gm z):=fun z hzb hzi=>by
    dsimp only[aj];rw[← hueq z (hsub hzb) hzi]
    exact(congrArg₂ (·*·) (hfp z) (hfm z)).trans (by rw[pow_add];ring)
   refine⟨a+b,η,fun z=>Gp z*Gm z,hη,hMd.continuousOn.mono (inter_subset_left.trans hsub),fun z hzb _=>hMd.differentiableAt (Metric.isOpen_ball.mem_nhds (hsub (ball_subset_closedBall hzb))),mul_ne_zero hGp0 hGm0,hHM,fun h0=>by
    by_contra h;replace h:a+b=0:=by omega
    have h1:=hHM r₀ (mem_closedBall_self (x:=(r₀:ℂ)) hη.le) (by simp)
    rw[h,pow_zero,one_mul,h0] at h1;exact mul_ne_zero hGp0 hGm0 h1.symm,
    fun m φ0 hφ0 hr₀ => ?_,
    fun m h=>(hbr (ae m).castSucc (h.trans (an x (s:=(ae m).castSucc) (ae m).2).symm)).elim,
    fun m h=>(hbr (aa m).castSucc (h.trans (an x (s:=(aa m).castSucc) (aa m).2).symm)).elim⟩
   have hwd:∀ ψ:ℝ,dQ ψ≠0 →HasDerivAt (fun t:ℝ=>(dd x m (ψ+t):ℂ) - r₀)
    ↑(-(x (aa m) - x (ae m))/2*dQ ψ) 0 ∧
    (↑(-(x (aa m) - x (ae m))/2*dQ ψ):ℂ)≠0:=fun ψ hsn=>by
    have hd:0<x (aa m) - x (ae m):=sub_pos.2 (hx.1 (Fin.lt_def.2 (by dsimp[ae,aa];omega)))
    have h1:HasDerivAt (fun t:ℝ=>dd x m (ψ+t))
     (-(x (aa m) - x (ae m))/2*dQ ψ) 0:=by
     dsimp only[dd]
     exact(((((hasDerivAt_id (0:ℝ)).const_add ψ).cos).const_mul
      ((x (aa m) - x (ae m))/2)).const_add
      ((x (ae m)+x (aa m))/2)).congr_deriv (by simp only[id_eq,add_zero,mul_one];ring)
    exact⟨((ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 h1)).sub_const (r₀:ℂ),ofReal_ne_zero.2 (mul_ne_zero (by linarith) hsn)⟩
   have hpc:Continuous fun ψ:ℝ=>(dd x m ψ:ℂ):=by unfold dd;fun_prop
   have hsh_c:∀ {G:ℂ→ℂ},DifferentiableOn ℂ G (ball r₀ δ) →ContinuousAt (fun u:ℂ=>G (u+r₀)) 0:=fun {G} hGd =>ContinuousAt.comp (g:=G) (f:=fun u:ℂ=>u+r₀)
    (by rw[zero_add];exact(hGd.continuousOn r₀ (mem_ball_self hδ)).continuousAt (ball_mem_nhds (r₀:ℂ) hδ))
    (continuousAt_id.add continuousAt_const)
   have h1:bp x s m φ0≤a:=by
    have hsn:=(dV hφ0.1 hφ0.2).ne'
    refine hord (hPnz m φ0) (hwd φ0 hsn).2 (by rwa[zero_add]) (hPct m).continuousAt
     (hsh_c hGpd) (hwd φ0 hsn).1 (by simp[hr₀]) ?_
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.2 hφ0.2)),nhdsWithin_le_nhds (ContinuousAt.preimage_mem_nhds (f:=fun u:ℝ=>(dd x m (φ0+u):ℂ))
     (hpc.comp (continuous_const.add continuous_id)).continuousAt
     (by rw[add_zero,← hr₀];exact ball_mem_nhds (r₀:ℂ) hδ))]
     with t (ht1:0<t) (ht2:t<π - φ0) (htb:(dd x m (φ0+t):ℂ)∈ball (r₀:ℂ) δ)
    rw[(au hx s m).1,show de B (fun i =>af x m (φ0+t) i - (s i:ℂ))=fp (dd x m (φ0+t):ℂ) from
     congrArg (de B) (funext fun i=>by
      rw[(aq hx m i).2.2.2.2.1 _ ⟨by linarith [hφ0.1],by linarith⟩,
       congrFun (hueq _ htb (by simp)) i]),show fp (dd x m (φ0+t):ℂ)=_ from hfp _,sub_add_cancel]
   have h2:bp x s m (2*π - φ0)≤b:=by
    set ψ:=2*π - φ0
    have hsn:dQ ψ≠0:=by
     rw[show ψ = -(φ0 - 2*π) by dsimp[ψ];ring,Real.sin_neg,Real.sin_sub_two_pi]
     exact neg_ne_zero.2 (dV hφ0.1 hφ0.2).ne'
    have hpr:dd x m ψ=r₀:=((ao hx m).2.1 φ0).1.trans hr₀.symm
    let E:ℂ→ℂ:=fun z=>cexp (-I * ↑π*(B m m+2*(-uLoc z m - (s m:ℂ))))
    have hEr:ContinuousAt E (r₀:ℂ):=Complex.continuous_exp.continuousAt.comp
     (continuousAt_const.mul (continuousAt_const.add (continuousAt_const.mul
      ((hud m r₀ (mem_ball_self hδ)).continuousAt.neg.sub continuousAt_const))))
    have hEc:ContinuousAt (fun τ:ℝ=>E (dd x m τ:ℂ)) ψ :=ContinuousAt.comp (g:=E) (f:=fun τ:ℝ=>(dd x m τ:ℂ))
     (by rw[hpr];exact hEr) hpc.continuousAt
    refine hord (mul_ne_zero (hPnz m ψ) (eU _)) (hwd ψ hsn).2
     (by rwa[zero_add]) (P:=fun τ=>av S m ((af x m τ m).re - s m)*E (dd x m τ:ℂ)) ((hPct m).continuousAt.mul hEc) (hsh_c hGmd)
     (hwd ψ hsn).1 (by simp[hpr]) ?_
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds hφ0.1),nhdsWithin_le_nhds (ContinuousAt.preimage_mem_nhds (f:=fun u:ℝ=>(dd x m (ψ+u):ℂ))
     (hpc.comp (continuous_const.add continuous_id)).continuousAt
     (by rw[add_zero,hpr];exact ball_mem_nhds (r₀:ℂ) hδ))]
     with t (ht1:0<t) (ht2:t<φ0) (htb:(dd x m (ψ+t):ℂ)∈ball (r₀:ℂ) δ)
    have hlo:(fun i=>af x m (ψ+t) i - (s i:ℂ)) =fun i=>((-uLoc (dd x m (ψ+t):ℂ) i - (s i:ℂ))+B m i) +((if m.1 ≤ i.1 then (1 : ℤ) else 0 : ℤ) : ℂ):=funext fun i=>by
     rw[(aq hx m i).2.2.2.2.2 _ ⟨by dsimp[ψ];linarith [hφ0.2],by dsimp[ψ];linarith⟩,← congrFun (hueq _ htb (by simp)) i];ring
    rw[(au hx s m).1,hlo,jT]
    change _*(E _*fm (dd x m (ψ+t):ℂ))=_
    rw[show fm (dd x m (ψ+t):ℂ)=_ from hfm _,sub_add_cancel,← mul_assoc]
   exact add_le_add h1 h2
lemma cz {M:ℂ→ℂ} {z0:ℂ} {η a b:ℝ}
 (hMc:ContinuousOn M (closedBall z0 η∩{z:ℂ | 0≤z.im}))
 (hMd:∀ z∈ball z0 η,0<z.im→DifferentiableAt ℂ M z) (hM0:M z0≠0)
 (hclose:∀ z∈closedBall z0 η,0≤z.im→‖M z/M z0 - 1‖<1/2)
 (hseg:∀ᶠ ε:ℝ in 𝓝[>] 0,∀ r∈uIcc a b,(↑r+I * ↑ε:ℂ)∈ball z0 η)
 (ha:(a:ℂ)∈closedBall z0 η) (hb:(b:ℂ)∈closedBall z0 η) :
 Tendsto (fun ε:ℝ=>(∫ r in a..b,deriv M (↑r+I * ↑ε)/M (↑r+I * ↑ε)).im)
  (𝓝[>] 0) (𝓝 (arg (M b/M z0) - arg (M a/M z0))):=by
 have hsl:∀ z∈closedBall z0 η,0≤z.im→M z/M z0∈slitPlane∧M z≠0:=fun z hzb hzi=>by
  have h:=(abs_re_le_norm (M z/M z0 - 1)).trans_lt (hclose z hzb hzi)
  simp only[sub_re,one_re] at h
  have hrp:0<(M z/M z0).re:=by linarith [(abs_lt.1 h).1]
  exact⟨mem_slitPlane_iff.2 (Or.inl hrp),fun hz=>by simp[hz] at hrp⟩
 have harg:∀ c:ℝ,c=a∨c=b→(c:ℂ)∈closedBall z0 η →Tendsto (fun ε:ℝ=>arg (M (↑c+I * ↑ε)/M z0)) (𝓝[>] 0) (𝓝 (arg (M c/M z0))):=fun c hcab hc=>(continuousAt_arg (hsl c hc (by simp)).1).tendsto.comp
  (((hMc c ⟨hc,by simp⟩).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
   (show Tendsto (fun ε:ℝ=>(↑c+I * ↑ε:ℂ)) (𝓝[>] 0) (𝓝 (c:ℂ)) by
    have hc0:Continuous fun ε:ℝ=>(↑c+I * ↑ε:ℂ):=continuous_const.add (continuous_const.mul continuous_ofReal)
    have ht0:=(hc0.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
    rwa[ofReal_zero,mul_zero,add_zero] at ht0) (by
    filter_upwards [self_mem_nhdsWithin,hseg] with ε (hε:0<ε) hs
    exact⟨ball_subset_closedBall (hs c (hcab.elim (fun h=>h ▸ Set.left_mem_uIcc)
     fun h=>h ▸ Set.right_mem_uIcc)),by simp[hε.le]⟩))).div_const _)
 refine((harg b (Or.inr rfl) hb).sub (harg a (Or.inl rfl) ha)).congr' ?_
 filter_upwards [self_mem_nhdsWithin,hseg] with ε (hε:0<ε) hs
 have ho:IsOpen (ball z0 η∩{z | 0<z.im}):=Metric.isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
 have hdo:DifferentiableOn ℂ M (ball z0 η∩{z | 0<z.im}):=fun w hw=>(hMd w hw.1 hw.2).differentiableWithinAt
 have hd:∀ r∈uIcc a b,HasDerivAt (fun u:ℝ=>ed (M (↑u+I * ↑ε)/M z0))
  (deriv M (↑r+I * ↑ε)/M (↑r+I * ↑ε)) r:=fun r hr=>by
  have hzb:=hs r hr
  have h1:=((hMd _ hzb (by simp[hε])).hasDerivAt.div_const (M z0)).clog
   (hsl _ (ball_subset_closedBall hzb) (by simp[hε.le])).1
  have h2:HasDerivAt (fun u:ℝ=>(↑u+I * ↑ε:ℂ)) 1 r :=((ofRealCLM.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_id r)).add_const (I * ↑ε)).congr_deriv (by simp)
  refine((h1.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt r h2).congr_deriv ?_
  have hmnz:=(hsl _ (ball_subset_closedBall hzb) (by simp[hε.le])).2
  change (1:ℝ) • ((deriv M (↑r+I * ↑ε)/M z0)/(M (↑r+I * ↑ε)/M z0))=_
  rw[one_smul];field_simp [hM0,hmnz]
 have hint:IntervalIntegrable (fun r:ℝ=>deriv M (↑r+I * ↑ε)/M (↑r+I * ↑ε))
  volume a b:=ContinuousOn.intervalIntegrable fun r hr=>by
  have hm:(↑r+I * ↑ε:ℂ)∈ball z0 η∩{z | 0<z.im}:=⟨hs r hr,by simp[hε]⟩
  exact(ContinuousAt.comp (g:=fun z=>deriv M z/M z) (f:=fun u:ℝ=>(↑u+I * ↑ε:ℂ))
   (((hdo.analyticOnNhd ho _ hm).deriv.continuousAt).div (hMd _ hm.1 hm.2).continuousAt
    (hsl _ (ball_subset_closedBall hm.1) hm.2.le).2) (by fun_prop)).continuousWithinAt
 rw[eg (f:=fun u:ℝ=>ed (M (↑u+I * ↑ε)/M z0))
  (f':=fun r:ℝ=>deriv M (↑r+I * ↑ε)/M (↑r+I * ↑ε)) hd hint,sub_im,f3,f3]
lemma cA {M:ℂ→ℂ} {z0:ℂ} {α:ℝ→ℝ} {η a b:ℝ} {μ:ℕ}
 (hM0:M z0≠0) (ha:(a:ℂ)∈closedBall z0 η) (hb:(b:ℂ)∈closedBall z0 η)
 (hclose:∀ z∈closedBall z0 η,0≤z.im→‖M z/M z0 - 1‖<1/2)
 (hαd : |α b - α a| ≤ π/2)
 (ki:∀ c:ℝ,c=a∨c=b →(cexp (-I * ↑(α c))*((if c=a then (-1 : ℂ)^μ else 1)*M c)).im=0) :
 arg (M b/M z0) - arg (M a/M z0)=α b - α a:=by
 have hq:∀ c:ℝ,(c:ℂ)∈closedBall z0 η → |arg (M c/M z0)| < π/4∧M c≠0 :=fun c hc=>by
  set w:=M c/M z0;have hn:=hclose c hc (by simp)
  have hre:1/2<w.re:=by
   have := (abs_re_le_norm (w - 1)).trans_lt hn;simp at this;linarith [(abs_lt.1 this).1]
  have him : |w.im| < 1/2:=by simpa using (abs_im_le_norm (w - 1)).trans_lt hn
  have hwn:w≠0:=fun h=>by rw[h,zero_re] at hre;linarith
  refine⟨?_,fun h=>hwn (by simp[w,h])⟩
  have hcos:dX (π/4)<dX |arg w| := by
   rw[Real.cos_abs,Real.cos_pi_div_four,cos_arg hwn,lt_div_iff₀ (norm_pos_iff.2 hwn)]
   have h1:‖w‖^2=w.re^2+w.im^2:=by rw[fo];simpa[sq] using eu w
   have h2:‖w‖^2<(√2*w.re)^2:=by
    rw[mul_pow,eD (by norm_num)];nlinarith [sq_abs w.im,abs_nonneg w.im]
   have h3:‖w‖<√2*w.re:=lt_of_pow_lt_pow_left₀ 2 (by positivity) h2
   have h4:√2/2*(√2*w.re)=w.re:=by
    have hs2:√2 * √2=2:=Real.mul_self_sqrt (by norm_num)
    linear_combination (w.re/2)*hs2
   linarith [mul_lt_mul_of_pos_left h3 (show (0:ℝ) < √2/2 by positivity)]
  by_contra hge;push Not at hge
  exact not_le.2 hcos (fB (by positivity) (abs_arg_le_pi w) hge)
 have hsin:∀ c:ℝ,c=a∨c=b→(c:ℂ)∈closedBall z0 η →dQ (arg (M c/M z0)+arg (M z0) - α c)=0:=fun c hcab hc=>by
  have hr:=ki c hcab
  have hsgn : ∃ σ : ℝ,σ≠0∧(if c=a then (-1 : ℂ)^μ else 1)=↑σ:=by
   split_ifs
   · rcases Nat.even_or_odd μ with ⟨k,hk⟩ | ⟨k,hk⟩
     · exact⟨1,one_ne_zero,by simp[Even.neg_one_pow ⟨k,hk⟩]⟩
     · exact⟨-1,by norm_num,by simp[Odd.neg_one_pow ⟨k,hk⟩]⟩
   · exact⟨1,one_ne_zero,by simp⟩
  obtain⟨σ,hσ,hσe⟩:=hsgn
  have hmc:M c=↑(‖M c/M z0‖*‖M z0‖)*cexp (I * ↑(arg (M c/M z0)+arg (M z0))):=by
   set q:=M c/M z0
   calc M c=q*M z0:=(div_mul_cancel₀ _ hM0).symm
    _ = (↑‖q‖ * cexp (↑(arg q) * I)) * (↑‖M z0‖ * cexp (↑(arg (M z0)) * I)):=
     congrArg₂ (·*·) (norm_mul_exp_arg_mul_I q).symm (norm_mul_exp_arg_mul_I (M z0)).symm
    _ = ↑(‖q‖ * ‖M z0‖) * (cexp (↑(arg q) * I) * cexp (↑(arg (M z0)) * I)):=by push_cast;ring
    _ = _:=by rw[← ep];congr 2;push_cast;ring
  have halg:cexp (-I * ↑(α c))*(↑σ*(↑(‖M c/M z0‖*‖M z0‖) *cexp (I * ↑(arg (M c/M z0)+arg (M z0))))) =↑(σ*(‖M c/M z0‖*‖M z0‖))*cexp (↑(arg (M c/M z0)+arg (M z0) - α c)*I):=by
   push_cast
   rw[show cexp (-I * ↑(α c))*(↑σ*(↑‖M c/M z0‖ * ↑‖M z0‖ *cexp (I*(↑(arg (M c/M z0)) + ↑(arg (M z0)))))) =↑σ*(↑‖M c/M z0‖ * ↑‖M z0‖)*(cexp (-I * ↑(α c)) *
    cexp (I*(↑(arg (M c/M z0)) + ↑(arg (M z0))))) by ring,← ep]
   congr 2;ring
  rw[hσe,hmc,halg,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero,exp_mul_I] at hr
  rw[add_im,mul_im,I_re,I_im,mul_zero,mul_one,add_zero,← ofReal_cos,← ofReal_sin,ofReal_im,ofReal_re,zero_add] at hr
  exact(mul_eq_zero.1 hr).resolve_left (mul_ne_zero hσ
   (mul_ne_zero (norm_ne_zero_iff.2 (div_ne_zero (hq c hc).2 hM0)) (norm_ne_zero_iff.2 hM0)))
 obtain⟨ka,hka⟩:=Real.sin_eq_zero_iff.1 (hsin a (Or.inl rfl) ha)
 obtain⟨kb,hkb⟩:=Real.sin_eq_zero_iff.1 (hsin b (Or.inr rfl) hb)
 have kF:arg (M b/M z0) - arg (M a/M z0) - (α b - α a)=((kb - ka:ℤ):ℝ)*π:=by
  push_cast;linarith
 have hlt1' : |((kb - ka:ℤ):ℝ)| < 1:=by
  have h1:=abs_lt.1 (hq a ha).1;have h2:=abs_lt.1 (hq b hb).1;have h3:=abs_le.1 hαd
  have h4 : |((kb - ka:ℤ):ℝ)*π| < π:=by
   rw[← kF];exact abs_lt.2 ⟨by linarith,by linarith⟩
  rw[abs_mul,abs_of_pos ec] at h4;nlinarith [ec]
 have hk0:kb - ka=0:=by
  have h1 : |kb - ka| < (1:ℤ):=by exact_mod_cast hlt1'
  exact abs_eq_zero.1 (le_antisymm (Int.le_of_lt_add_one h1) (abs_nonneg _))
 simp[hk0] at kF;linarith
lemma cv {H M:ℂ→ℂ} {α:ℝ→ℝ} {r₀ η d:ℝ} {μ:ℕ}
 (hd:0<d) (hdη:d<η)
 (hMc:ContinuousOn M (closedBall (r₀:ℂ) η∩{z:ℂ | 0≤z.im}))
 (hMd:∀ z∈ball (r₀:ℂ) η,0<z.im→DifferentiableAt ℂ M z)
 (hM0:M (r₀:ℂ)≠0)
 (hHM:∀ z∈closedBall (r₀:ℂ) η,0≤z.im→H z=(z - (r₀:ℂ))^μ*M z)
 (hclose:∀ z∈closedBall (r₀:ℂ) η,0≤z.im→‖M z/M (r₀:ℂ) - 1‖<1/2)
 (hαd : |α (r₀+d) - α (r₀ - d)| ≤ π/2)
 (ki:∀ r:ℝ,(cexp (-I * ↑(α r))*H r).im=0) :
 Tendsto (fun ε:ℝ =>(∫ r in (r₀ - d)..(r₀+d),deriv H (↑r+I * ↑ε)/H (↑r+I * ↑ε)).im)
  (𝓝[>] 0) (𝓝 ((α (r₀+d) - α (r₀ - d)) - (μ:ℝ)*π)):=by
 have hseg:∀ᶠ ε:ℝ in 𝓝[>] 0,∀ r∈uIcc (r₀ - d) (r₀+d),(↑r+I * ↑ε:ℂ)∈ball (r₀:ℂ) η:=by
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (Real.sqrt_pos.2 (show 0 < η^2 - d^2 by nlinarith)))]
   with ε (hε:0<ε) hεu r hr
  rw[uIcc_of_le (by linarith:r₀ - d≤r₀+d)] at hr
  rw[mem_ball,dist_eq_norm,show (↑r+I * ↑ε:ℂ) - r₀=↑(r - r₀)+I * ↑ε by push_cast;ring]
  have h1:‖(↑(r - r₀)+I * ↑ε:ℂ)‖^2=(r - r₀)^2+ε^2:=by
   rw[fo];simpa[sq] using eu (↑(r - r₀)+I * ↑ε:ℂ)
  have h2:ε^2<η^2 - d^2:=((sq_lt_sq₀ hε.le (es _)).2 hεu).trans_eq (eD (by nlinarith))
  have h3:(r - r₀)^2≤d^2:=sq_le_sq.2 (by rw[abs_of_pos hd];exact abs_le.2 ⟨by linarith [hr.1],by linarith [hr.2]⟩)
  exact lt_of_pow_lt_pow_left₀ 2 (by linarith:0≤η) (by linarith)
 have hdb:∀ c:ℝ,c=r₀ - d∨c=r₀+d→(c:ℂ)∈closedBall (r₀:ℂ) η:=fun c hc=>by
  rw[mem_closedBall,dist_eq_norm,← ofReal_sub,norm_real,dF]
  rcases hc with rfl | rfl <;> simp[abs_of_pos hd,hdη.le]
 have hm_lim:=cz hMc hMd hM0 hclose hseg (hdb _ (Or.inl rfl)) (hdb _ (Or.inr rfl))
 rw[cA (μ:=μ) hM0 (hdb _ (Or.inl rfl)) (hdb _ (Or.inr rfl)) hclose hαd
  fun c hc=>by
   have hr:=ki c;rw[hHM c (hdb c hc) (by simp)] at hr
   rcases hc with rfl | rfl
   · simp only[if_true,show (↑(r₀ - d):ℂ) - r₀=↑d*(-1) by push_cast;ring,mul_pow,← ofReal_pow] at hr ⊢
     rw[show cexp (-I * ↑(α (r₀ - d)))*(↑(d^μ)*(-1)^μ*M ↑(r₀ - d)) =
      ↑(d^μ)*(cexp (-I * ↑(α (r₀ - d)))*((-1)^μ*M ↑(r₀ - d))) by ring,
      mul_im,ofReal_re,ofReal_im,zero_mul,add_zero] at hr
     exact(mul_eq_zero.1 hr).resolve_left (pow_ne_zero μ hd.ne')
   · simp only[if_neg (by linarith:r₀+d≠r₀ - d),one_mul,
      show (↑(r₀+d):ℂ) - r₀=↑d by push_cast;ring,← ofReal_pow] at hr ⊢
     rw[show cexp (-I * ↑(α (r₀+d)))*(↑(d^μ)*M ↑(r₀+d)) =
      ↑(d^μ)*(cexp (-I * ↑(α (r₀+d)))*M ↑(r₀+d)) by ring,
      mul_im,ofReal_re,ofReal_im,zero_mul,add_zero] at hr
     exact(mul_eq_zero.1 hr).resolve_left (pow_ne_zero μ hd.ne')] at hm_lim
 have hat:Tendsto (fun ε:ℝ => -((μ:ℝ)*(2*ej (d/ε))))
  (𝓝[>] 0) (𝓝 (-((μ:ℝ)*π))):=by
  have h1:Tendsto (fun ε:ℝ=>ej (d/ε)) (𝓝[>] 0) (𝓝 (π/2)):=((tendsto_nhdsWithin_iff.1 Real.tendsto_arctan_atTop).1.comp
   (Tendsto.const_mul_atTop hd tendsto_inv_nhdsGT_zero)).congr fun _=>rfl
  simpa[show (μ:ℝ)*(2*(π/2))=(μ:ℝ)*π by ring] using
   ((h1.const_mul 2).const_mul (μ:ℝ)).neg
 refine(by simpa[sub_eq_add_neg] using hm_lim.add hat:Tendsto _ _ _).congr' ?_
 filter_upwards [self_mem_nhdsWithin,hseg] with ε (hε:0<ε) hs
 have hmn:∀ r∈uIcc (r₀ - d) (r₀+d),M (↑r+I * ↑ε)≠0:=fun r hr h0=>by
  have := hclose _ (ball_subset_closedBall (hs r hr)) (by simp[hε.le]);simp[h0] at this;norm_num at this
 have hsp:∀ r∈uIcc (r₀ - d) (r₀+d),deriv H (↑r+I * ↑ε)/H (↑r+I * ↑ε) =(μ:ℂ)*(↑(r - r₀)+I * ↑ε:ℂ)⁻¹+deriv M (↑r+I * ↑ε)/M (↑r+I * ↑ε):=by
  intro r hr;set z:ℂ := ↑r+I * ↑ε
  have hzn:z - r₀≠0:=fun h=>by have := congrArg eP (sub_eq_zero.1 h);simp[z,hε.ne'] at this
  have hp:HasDerivAt (fun w:ℂ=>(w - r₀)^μ) ((μ:ℂ)*(z - r₀)^(μ - 1)) z:=by
   exact(((hasDerivAt_id z).sub_const (r₀:ℂ)).pow μ).congr_deriv (by simp)
  have hhd:=(hp.mul (hMd z (hs r hr) (by simp[z,hε])).hasDerivAt).congr_of_eventuallyEq
   (Eventually.mono (inter_mem (Metric.isOpen_ball.mem_nhds (hs r hr))
    ((isOpen_lt continuous_const continuous_im).mem_nhds (by simp[z,hε])))
    fun w hw=>hHM w (ball_subset_closedBall hw.1) hw.2.le)
  rw[hhd.deriv,hHM z (ball_subset_closedBall (hs r hr)) (by simp[z,hε.le]),
   show (↑(r - r₀)+I * ↑ε:ℂ)=z - r₀ by simp[z];ring]
  rcases μ with _ | k
  · simp
  · simp only[Nat.add_sub_cancel,pow_succ]
    have hmnz:=hmn r hr;have hpn:(z - ↑r₀)^k≠0:=pow_ne_zero k hzn
    calc (↑(k+1)*(z - ↑r₀)^k*M z+(z - ↑r₀)^k*(z - ↑r₀)*deriv M z) /((z - ↑r₀)^k*(z - ↑r₀)*M z)
     = ((z - ↑r₀)^k*(↑(k+1)*M z+(z - ↑r₀)*deriv M z)) /((z - ↑r₀)^k*((z - ↑r₀)*M z)):=by ring
     _ = (↑(k + 1) * M z + (z - ↑r₀) * deriv M z)/((z - ↑r₀) * M z):=mul_div_mul_left _ _ hpn
     _ = _:=by rw[add_div,mul_div_mul_right _ _ hmnz,div_eq_mul_inv,mul_div_mul_left _ _ hzn]
 have hi1:IntervalIntegrable (fun r:ℝ=>(μ:ℂ)*(↑(r - r₀)+I * ↑ε:ℂ)⁻¹)
  volume (r₀ - d) (r₀+d):=ContinuousOn.intervalIntegrable fun r _ =>
  (continuousAt_const.mul (((show Continuous fun u:ℝ=>(↑(u - r₀)+I * ↑ε:ℂ) by
   fun_prop).continuousAt).inv₀ (by intro h;have := congrArg eP h;simp[hε.ne'] at this))).continuousWithinAt
 have ho:IsOpen (ball (r₀:ℂ) η∩{z | 0<z.im}):=Metric.isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
 have hdo:DifferentiableOn ℂ M (ball (r₀:ℂ) η∩{z | 0<z.im}):=fun w hw=>(hMd w hw.1 hw.2).differentiableWithinAt
 have hi2:IntervalIntegrable (fun r:ℝ=>deriv M (↑r+I * ↑ε)/M (↑r+I * ↑ε))
  volume (r₀ - d) (r₀+d):=ContinuousOn.intervalIntegrable fun r hr =>
  (ContinuousAt.comp (g:=fun z=>deriv M z/M z) (f:=fun u:ℝ=>(↑u+I * ↑ε:ℂ))
   (((hdo.analyticOnNhd ho _ ⟨hs r hr,by simp[hε]⟩).deriv.continuousAt).div
    (hMd _ (hs r hr) (by simp[hε])).continuousAt (hmn r hr))
   (by fun_prop)).continuousWithinAt
 rw[dD hsp,e2 hi1 hi2,add_im,dB,mul_im,natCast_re,natCast_im,zero_mul,add_zero,eZ (fun u:ℝ=>(↑u+I * ↑ε:ℂ)⁻¹) r₀,
  show r₀ - d - r₀ = -d by ring,show r₀+d - r₀=d by ring,bM hε.ne',
  neg_div,fX]
 change (∫ r in (r₀ - d)..(r₀+d),deriv M (↑r+I * ↑ε)/M (↑r+I * ↑ε)).im+_ = _;ring
lemma bV {H:ℂ→ℂ} {α:ℝ→ℝ} {a b:ℝ} (hab:a≤b)
 (hHc:ContinuousOn H {z:ℂ | 0≤z.im})
 (hHd:∀ z:ℂ,0<z.im→DifferentiableAt ℂ H z)
 (hαc:Continuous α) (ki:∀ r:ℝ,(cexp (-I * ↑(α r))*H r).im=0)
 (hnz:∀ r∈Icc a b,H r≠0) :
 Tendsto (fun ε:ℝ=>(∫ r in a..b,deriv H (↑r+I * ↑ε)/H (↑r+I * ↑ε)).im)
  (𝓝[>] 0) (𝓝 (α b - α a)):=by
 rcases eq_or_lt_of_le hab with rfl | hlt
 · simp
 have hη_ex:∀ r:Icc a b,∃ η>0,(∀ z∈closedBall (r.1:ℂ) η,0≤z.im →‖H z/H r.1 - 1‖<1/2)∧(∀ u∈Icc (r.1 - η) (r.1+η),|α u - α r.1| ≤ π/4):=by
  intro r
  have hc1:ContinuousWithinAt (fun z:ℂ=>H z/H r.1) {z | 0≤z.im} r.1 :=(hHc r.1 (by simp)).div_const _
  obtain⟨η1,hη₁,h1⟩:=Metric.continuousWithinAt_iff.1 hc1 (1/2) (by norm_num)
  obtain⟨η2,hη₂,h2⟩:=Metric.continuousAt_iff.1 hαc.continuousAt (π/4) (by positivity)
  exact⟨min (η1/2) (η2/2),by positivity,fun z hzb hzi=>by
   simpa only[dist_eq_norm,div_self (hnz r.1 r.2)] using h1 hzi
    (lt_of_le_of_lt (mem_closedBall.1 hzb) (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη₁))),
   fun u hu=>(h2 (by
    rw[eH,abs_lt];constructor <;>
    linarith [hu.1,hu.2,min_le_right (η1/2) (η2/2)])).le⟩
 choose ηf hηp hηf using hη_ex
 obtain⟨δ,hδ,hleb⟩:=lebesgue_number_lemma_of_metric (s:=Icc a b) isCompact_Icc
  (c:=fun r:Icc a b=>Ioo (r.1 - ηf r/2) (r.1+ηf r/2)) (fun _=>isOpen_Ioo)
  (fun r hr=>Set.mem_iUnion.2 ⟨⟨r,hr⟩,⟨by linarith [hηp ⟨r,hr⟩],by linarith [hηp ⟨r,hr⟩]⟩⟩)
 obtain⟨N,hN⟩:=exists_nat_gt ((b - a)/δ)
 have hNp:0 < N:=gk fun h=>by
  subst h;simp at hN;linarith [div_pos (sub_pos.2 hlt) hδ]
 have hNr:(0:ℝ) < N:=by exact_mod_cast hNp
 let pt:ℕ→ℝ:=fun k=>a+(k:ℝ)*((b - a)/N)
 have hstep:(b - a)/N<δ:=(div_lt_iff₀ hNr).2 (by rw[mul_comm];exact(div_lt_iff₀ hδ).1 hN)
 have hpart:∀ k<N,Tendsto (fun ε:ℝ =>(∫ r in pt k..pt (k+1),deriv H (↑r+I * ↑ε)/H (↑r+I * ↑ε)).im)
  (𝓝[>] 0) (𝓝 (α (pt (k+1)) - α (pt k))):=fun k hk=>by
  set d0:=(b - a)/(2*N);have hd:0 < d0:=div_pos (sub_pos.2 hlt) (by positivity)
  let mid:=(pt k+pt (k+1))/2
  have hpk:pt k=mid - d0∧pt (k+1)=mid+d0:=by
   dsimp[mid,d0,pt];push_cast;constructor <;> field_simp [hNr.ne'] <;> ring
  have hpb:a≤pt k∧pt (k+1)≤b:=⟨by
   dsimp[pt];linarith [mul_nonneg (Nat.cast_nonneg k) (div_nonneg (sub_pos.2 hlt).le hNr.le)],by
   dsimp[pt];have h1:((k+1:ℕ):ℝ)≤N:=by exact_mod_cast hk
   have h2:=mul_le_mul_of_nonneg_right h1 (div_nonneg (sub_pos.2 hlt).le hNr.le)
   rw[mul_div_cancel₀ _ hNr.ne'] at h2;linarith⟩
  obtain⟨c,hcb⟩:=hleb mid ⟨by linarith,by linarith⟩
  have hcm:dist (mid:ℂ) (c.1:ℂ)<ηf c/2:=by
   have := hcb (mem_ball_self hδ);rw[dist_eq_norm,← ofReal_sub,norm_real,dF]
   exact abs_lt.2 ⟨by linarith [this.1],by linarith [this.2]⟩
  have hd_lt:d0<ηf c/2:=by
   have hdδ:d0 < δ:=by rw[show d0=((b - a)/N)/2 by dsimp[d0];ring];linarith
   have h1:=(hcb (show mid+d0∈ball mid δ by rw[mem_ball,eH,add_sub_cancel_left,abs_of_pos hd];exact hdδ)).2
   have h2:=(hcb (show mid - d0∈ball mid δ by rw[mem_ball,eH,sub_sub_cancel_left,abs_neg,abs_of_pos hd];exact hdδ)).1
   linarith
  have hseg:∀ᶠ ε:ℝ in 𝓝[>] 0,∀ r∈uIcc (pt k) (pt (k+1)),(↑r+I * ↑ε:ℂ)∈ball (c.1:ℂ) (ηf c):=by
   filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (Real.sqrt_pos.2 (show 0 < (ηf c/2)^2 - d0^2 by nlinarith)))] with ε (hε:0 < ε) hεu r hr
   rw[hpk.1,hpk.2,uIcc_of_le (by linarith:mid - d0≤mid+d0)] at hr
   have hzm:dist (↑r+I * ↑ε:ℂ) (mid:ℂ)<ηf c/2:=by
    rw[dist_eq_norm,show (↑r+I * ↑ε:ℂ) - mid=↑(r - mid)+I * ↑ε by push_cast;ring]
    have hsq1:‖(↑(r - mid)+I * ↑ε:ℂ)‖^2=(r - mid)^2+ε^2:=by
     rw[fo];simpa[sq] using eu (↑(r - mid)+I * ↑ε:ℂ)
    have hsq2:ε^2<(ηf c/2)^2 - d0^2 :=((sq_lt_sq₀ hε.le (es _)).2 hεu).trans_eq (eD (by nlinarith))
    have hsq3:(r - mid)^2≤d0^2 :=sq_le_sq.2 (by rw[abs_of_pos hd];exact abs_le.2 ⟨by linarith [hr.1],by linarith [hr.2]⟩)
    exact lt_of_pow_lt_pow_left₀ 2 (half_pos (hηp c)).le (by linarith)
   exact mem_ball.2 (by linarith [dist_triangle (↑r+I * ↑ε:ℂ) (mid:ℂ) (c.1:ℂ)])
  have hcb':∀ u:ℝ,u=pt k∨u=pt (k+1)→(u:ℂ)∈closedBall (c.1:ℂ) (ηf c):=fun u hu=>mem_closedBall.2 (le_trans (dist_triangle _ (mid:ℂ) _) (by
   have :dist (u:ℂ) (mid:ℂ)=d0:=by
    rw[dist_eq_norm,← ofReal_sub,norm_real,dF]
    rcases hu with rfl | rfl <;> [rw[hpk.1];rw[hpk.2]] <;> simp[abs_of_pos hd]
   linarith))
  have hlim:=cz (hHc.mono inter_subset_right) (fun z _ hz=>hHd z hz)
   (hnz c.1 c.2) (hηf c).1 hseg (hcb' _ (Or.inl rfl)) (hcb' _ (Or.inr rfl))
  have hI:∀ u:ℝ,(u:ℂ)∈closedBall (c.1:ℂ) (ηf c) → |α u - α c.1| ≤ π/4:=fun u hu=>by
   have : |u - c.1| ≤ ηf c:=by
    simpa[dist_eq_norm,← ofReal_sub,dF] using mem_closedBall.1 hu
   exact(hηf c).2 u ⟨by linarith [(abs_le.1 this).1],by linarith [(abs_le.1 this).2]⟩
  have hIa:=hI (pt k) (hcb' _ (Or.inl rfl));have hIb:=hI (pt (k+1)) (hcb' _ (Or.inr rfl))
  have hIab : |α (pt (k+1)) - α (pt k)| ≤ π/2:=by
   rw[show α (pt (k+1)) - α (pt k)=(α (pt (k+1)) - α c.1) - (α (pt k) - α c.1) by ring]
   exact(abs_sub _ _).trans (by linarith)
  rwa[cA (μ:=0) (hnz c.1 c.2) (hcb' _ (Or.inl rfl)) (hcb' _ (Or.inr rfl)) (hηf c).1 hIab
   fun u _=>by simpa using ki u] at hlim
 have hsum:=tendsto_finsetSum (range N) fun k hk=>hpart k (mem_range.1 hk)
 have hpt0:pt 0=a:=by simp[pt]
 have hptN:pt N=b:=by dsimp[pt];rw[mul_div_cancel₀ _ hNr.ne',add_sub_cancel]
 rw[sum_range_sub (fun k=>α (pt k)) N,hptN,hpt0] at hsum
 have jJ:∀ᶠ ε:ℝ in 𝓝[>] 0,∀ r∈Icc a b,H (↑r+I * ↑ε)≠0:=by
  by_contra hne;simp only[Filter.not_eventually,not_forall] at hne
  have hseq:∀ n:ℕ,∃ ε∈Ioo (0:ℝ) (1/((n:ℝ)+1)),∃ r∈Icc a b,H (↑r+I * ↑ε)=0:=fun n=>by
   obtain⟨ε,⟨r,hr,h0⟩,h1,h2⟩:=(hne.and_eventually (inter_mem self_mem_nhdsWithin
    (nhdsWithin_le_nhds (Iio_mem_nhds (by positivity:(0:ℝ)<1/((n:ℝ)+1)))))).exists
   exact⟨ε,⟨h1,h2⟩,r,hr,Classical.not_not.1 h0⟩
  choose εs hεs rs hrs h0s using hseq
  obtain⟨r₀,hr₀,φ,hφ,hrlim⟩:=isCompact_Icc.tendsto_subseq hrs
  have hε0:Tendsto (εs ∘ φ) atTop (𝓝 0):=squeeze_zero (fun n=>(hεs (φ n)).1.le)
   (fun n=>(hεs (φ n)).2.le) (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
  exact hnz r₀ hr₀ (tendsto_nhds_unique ((hHc r₀ (by simp)).tendsto.comp
   (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by
     have ha:Tendsto (fun n=>((rs (φ n):ℝ):ℂ)) atTop (𝓝 (r₀:ℂ)):=(continuous_ofReal.continuousAt (x:=r₀)).tendsto.comp hrlim
     have hb:Tendsto (fun n=>I*((εs (φ n):ℝ):ℂ)) atTop (𝓝 (I*(0:ℂ))):=((continuous_const.mul continuous_ofReal:Continuous fun u:ℝ=>I*(u:ℂ)).continuousAt (x:=0)).tendsto.comp hε0
     simpa using ha.add hb)
    (Eventually.of_forall fun n:ℕ=>show 0≤(↑(rs (φ n))+I * ↑(εs (φ n)):ℂ).im by simp[(hεs (φ n)).1.le])))
   (tendsto_const_nhds.congr fun n=>(h0s (φ n)).symm))
 refine hsum.congr' ?_
 filter_upwards [self_mem_nhdsWithin,jJ] with ε (hε:0<ε) hnze
 rw[← iA,← hpt0,← hptN];congr 1
 have ho:IsOpen {z:ℂ | 0<z.im}:=isOpen_lt continuous_const continuous_im
 have hdo:DifferentiableOn ℂ H {z | 0<z.im}:=fun w hw=>(hHd w hw).differentiableWithinAt
 refine intervalIntegral.sum_integral_adjacent_intervals fun k hk=>ContinuousOn.intervalIntegrable fun r hr => ?_
 have h2:pt k≤pt (k+1):=by dsimp[pt];push_cast;linarith [div_pos (sub_pos.2 hlt) hNr]
 have hpb:pt (k+1)≤b:=by
  dsimp[pt];have h1:((k+1:ℕ):ℝ)≤N:=by exact_mod_cast hk
  have := mul_le_mul_of_nonneg_right h1 (div_nonneg (sub_pos.2 hlt).le hNr.le)
  rw[mul_div_cancel₀ _ hNr.ne'] at this;linarith
 rw[uIcc_of_le h2] at hr
 exact(ContinuousAt.comp (g:=fun z=>deriv H z/H z) (f:=fun u:ℝ=>(↑u+I * ↑ε:ℂ))
  (((hdo.analyticOnNhd ho _ (by simp[hε])).deriv.continuousAt).div (hHd _ (by simp[hε])).continuousAt
   (hnze r ⟨le_trans (by dsimp[pt];linarith [mul_nonneg (Nat.cast_nonneg k) (div_nonneg (sub_pos.2 hlt).le hNr.le)]) hr.1,hr.2.trans hpb⟩))
  (by fun_prop)).continuousWithinAt
lemma cG {H:ℂ→ℂ} {R ε:ℝ} (hε:0<ε) (hεR:ε<R)
 (hHd:∀ z:ℂ,0<z.im→DifferentiableAt ℂ H z)
 (hnz_open:∃ w:ℂ,0<w.im∧H w≠0)
 (hbdr:∀ z:ℂ,(z.re∈Icc (-R) R∧(z.im=ε∨z.im=R)) ∨(z.im∈Icc ε R∧(z.re = -R∨z.re=R))→H z≠0) :
 0≤bf (fun z=>deriv H z/H z) (-R) R ε R ∧
 ((∃ w:ℂ,w.re∈Ioo (-R) R∧w.im∈Ioo ε R∧H w=0) →
  2*π≤bf (fun z=>deriv H z/H z) (-R) R ε R):=by
 have hUo:IsOpen {z:ℂ | 0<z.im}:=isOpen_lt continuous_const continuous_im
 have hUc:IsPreconnected {z:ℂ | 0<z.im}:=(convex_halfSpace_im_gt 0).isPreconnected
 let K:Set ℂ:=Icc (-R) R ×ℂ Icc ε R
 have hKc:IsCompact K:=isCompact_Icc.reProdIm isCompact_Icc
 have hKU:K⊆{z | 0<z.im}:=fun _ hz=>lt_of_lt_of_le hε hz.2.1
 have hfin:∀ F:ℂ→ℂ,(∀ z:ℂ,0<z.im→DifferentiableAt ℂ F z) →(∃ w:ℂ,0<w.im∧F w≠0)→{w∈K | F w=0}.Finite:=fun F hFd hFn=>by
  have hZc:IsCompact {w∈K | F w=0}:=hKc.of_isClosed_subset
   (isClosed_iff_clusterPt.2 fun z hz=>by
    have hzK:=hKc.isClosed.closure_subset (hz.mono (principal_mono.2 fun _ h=>h.1)).mem_closure
    refine⟨hzK,?_⟩;by_contra hnz
    obtain⟨δ,hδ,hb⟩:=Metric.continuousAt_iff.1 (hFd z (hKU hzK)).continuousAt
     ‖F z‖ (norm_pos_iff.2 hnz)
    obtain⟨w,hw,hwZ⟩:=(clusterPt_principal_iff.1 hz) (ball z δ) (ball_mem_nhds z hδ)
    have := hb hw;simp[hwZ.2] at this) fun _ h=>h.1
  have hiso:∀ w:{w∈K | F w=0},∃ δ>0,∀ u∈ball w.1 δ,F u=0→u=w.1 :=fun⟨w,hwK,_⟩=>by
   obtain⟨_,G,hGd,hGw,hfac⟩:=cb hUo hUc (hKU hwK)
    (fun z hz=>(hFd z hz).differentiableWithinAt) hFn
   obtain⟨δ,hδ,hb⟩:=Metric.continuousAt_iff.1
    ((hGd.continuousOn w (hKU hwK)).continuousAt (hUo.mem_nhds (hKU hwK)))
    ‖G w‖ (norm_pos_iff.2 hGw)
   exact⟨δ,hδ,fun u hu h0=>by
    rw[hfac u] at h0;rcases mul_eq_zero.1 h0 with hp | hg
    · exact sub_eq_zero.1 (eq_zero_of_pow_eq_zero hp)
    · have := hb hu;simp[hg] at this⟩
  choose δf hδp hδf using hiso
  obtain⟨S,hcov⟩:=hZc.elim_finite_subcover (fun w=>ball w.1 (δf w)) (fun _=>el)
   fun w hw=>mem_iUnion.2 ⟨⟨w,hw⟩,mem_ball_self (hδp _)⟩
  exact(S.finite_toSet.image Subtype.val).subset fun w hw=>by
   obtain⟨i,hiS,hiV⟩:=mem_iUnion₂.1 (hcov hw);exact⟨i,hiS,(hδf i w hiV hw.2).symm⟩
 suffices ∀ (k:ℕ) (F:ℂ→ℂ) (hFd:∀ z:ℂ,0<z.im→DifferentiableAt ℂ F z)
  (hFn:∃ w:ℂ,0<w.im∧F w≠0),
  (∀ z:ℂ,(z.re∈Icc (-R) R∧(z.im=ε∨z.im=R)) ∨(z.im∈Icc ε R∧(z.re = -R∨z.re=R))→F z≠0) →
  (hfin F hFd hFn).toFinset.card=k →
  0≤bf (fun z=>deriv F z/F z) (-R) R ε R ∧
  (0<k→2*π≤bf (fun z=>deriv F z/F z) (-R) R ε R) by
  obtain⟨h1,h2⟩:=this _ H hHd hnz_open hbdr rfl
  exact⟨h1,fun⟨w,hwr,hwi,hw0⟩=>h2 (card_pos.2 ⟨w,(hfin H hHd hnz_open).mem_toFinset.2
   ⟨⟨Ioo_subset_Icc_self hwr,Ioo_subset_Icc_self hwi⟩,hw0⟩⟩)⟩
 intro k;induction k with
 | zero =>
  intro F hFd hFn _ hk
  have hnz:∀ z∈K,F z≠0:=fun z hz h0=>by
   have := (hfin F hFd hFn).mem_toFinset.2 ⟨hz,h0⟩;rw[card_eq_zero.1 hk] at this;simp at this
  have hdo:DifferentiableOn ℂ F {z | 0<z.im}:=fun z hz=>(hFd z hz).differentiableWithinAt
  have hRR : -R≤R:=by linarith
  have hr:=fW
   (fun z=>deriv F z/F z) ⟨-R,ε⟩ ⟨R,R⟩ ∅ countable_empty
   (fun z hz=>by
    have hzK:z∈K:=by simpa[K,uIcc_of_le hRR,uIcc_of_le hεR.le] using hz
    exact((hdo.analyticOnNhd hUo z (hKU hzK)).deriv.continuousAt.div
     (hFd z (hKU hzK)).continuousAt (hnz z hzK)).continuousWithinAt)
   (fun z hz=>by
    have hzI:z.re∈Ioo (-R) R∧z.im∈Ioo ε R :=⟨by simpa[min_eq_left hRR,max_eq_right hRR] using hz.1.1,by simpa[min_eq_left hεR.le,max_eq_right hεR.le] using hz.1.2⟩
    have hzK:z∈K:=⟨Ioo_subset_Icc_self hzI.1,Ioo_subset_Icc_self hzI.2⟩
    exact(hdo.analyticOnNhd hUo z (hKU hzK)).deriv.differentiableAt.div
     (hFd z (hKU hzK)) (hnz z hzK))
  have him:=congrArg eP hr
  simp only[zero_im,smul_eq_mul,mul_comm _ I] at him
  have h0:bf (fun z=>deriv F z/F z) (-R) R ε R=0:=by
   dsimp only[bf];rw[← him];congr 1;ring
  exact⟨h0.ge,fun h=>(lt_irrefl 0 h).elim⟩
 | succ k ih =>
  intro F hFd hFn hFb hk
  obtain⟨w₀,hw0m⟩:=card_pos.1 (by omega:0<(hfin F hFd hFn).toFinset.card)
  obtain⟨hw0K,hw00⟩:=(hfin F hFd hFn).mem_toFinset.1 hw0m
  have hw0I:w₀.re∈Ioo (-R) R∧w₀.im∈Ioo ε R :=⟨⟨lt_of_le_of_ne hw0K.1.1 fun h=>hFb w₀ (Or.inr ⟨hw0K.2,Or.inl h.symm⟩) hw00,lt_of_le_of_ne hw0K.1.2 fun h=>hFb w₀ (Or.inr ⟨hw0K.2,Or.inr h⟩) hw00⟩,
   ⟨lt_of_le_of_ne hw0K.2.1 fun h=>hFb w₀ (Or.inl ⟨hw0K.1,Or.inl h.symm⟩) hw00,lt_of_le_of_ne hw0K.2.2 fun h=>hFb w₀ (Or.inl ⟨hw0K.1,Or.inr h⟩) hw00⟩⟩
  obtain⟨n,G,hGdo,hGw,hfac⟩:=cb hUo hUc (hKU hw0K)
   (fun z hz=>(hFd z hz).differentiableWithinAt) hFn
  have hnp:1≤n:=by
   by_contra h0;replace h0:n=0:=by omega
   have := hfac w₀;simp[h0,hw00] at this;exact hGw this.symm
  have hGd:∀ z:ℂ,0<z.im→DifferentiableAt ℂ G z :=fun z hz=>hGdo.differentiableAt (hUo.mem_nhds hz)
  have hGb:∀ z:ℂ,(z.re∈Icc (-R) R∧(z.im=ε∨z.im=R)) ∨(z.im∈Icc ε R∧(z.re = -R∨z.re=R))→G z≠0 :=fun z hz h0=>hFb z hz (by rw[hfac z,h0,mul_zero])
  have hGk:(hfin G hGd ⟨w₀,hKU hw0K,hGw⟩).toFinset.card=k:=by
   have he:(hfin G hGd ⟨w₀,hKU hw0K,hGw⟩).toFinset=(hfin F hFd hFn).toFinset.erase w₀:=by
    ext u;simp only[Set.Finite.mem_toFinset,mem_ofPred_eq,mem_erase,hfac u,mul_eq_zero,pow_eq_zero_iff (by omega:n≠0),sub_eq_zero]
    exact⟨fun⟨hu,hg⟩=>⟨fun h=>hGw (h ▸ hg),hu,Or.inr hg⟩,fun⟨hne,hu,h⟩=>⟨hu,h.resolve_left hne⟩⟩
   rw[he,card_erase_of_mem hw0m,hk];omega
  have hG0:=(ih G hGd ⟨w₀,hKU hw0K,hGw⟩ hGb hGk).1
  have hld:∀ z∈K,z≠w₀→G z≠0 →deriv F z/F z=(n:ℂ)*(z - w₀)⁻¹+deriv G z/G z:=fun z hz hne hgn=>by
   have hp:HasDerivAt (fun u:ℂ=>(u - w₀)^n) ((n:ℂ)*(z - w₀)^(n - 1)) z:=by
    exact(((hasDerivAt_id z).sub_const w₀).pow n).congr_deriv (by simp)
   rw[((hp.mul (hGd z (hKU hz)).hasDerivAt).congr_of_eventuallyEq
    (Eventually.of_forall hfac)).deriv,hfac z]
   obtain⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:n≠0)
   simp only[Nat.succ_sub_one,pow_succ];field_simp [sub_ne_zero.2 hne,hgn]
  have hnw:∀ z:ℂ,(z.re∈Icc (-R) R∧(z.im=ε∨z.im=R)) ∨(z.im∈Icc ε R∧(z.re = -R∨z.re=R))→z≠w₀:=by
   rintro z (⟨_,rfl | rfl⟩ | ⟨_,h | h⟩) rfl <;>
    linarith [hw0I.1.1,hw0I.1.2,hw0I.2.1,hw0I.2.2]
  have hci:∀ y:ℝ,y=ε∨y=R →(∫ r in (-R)..R,deriv F (↑r+I * ↑y)/F (↑r+I * ↑y)) =(n:ℂ)*(∫ r in (-R)..R,(↑r+I * ↑y - w₀)⁻¹) +∫ r in (-R)..R,deriv G (↑r+I * ↑y)/G (↑r+I * ↑y):=fun y hy=>by
   have hb':∀ r∈uIcc (-R) R,(↑r+I * ↑y:ℂ).re∈Icc (-R) R ∧((↑r+I * ↑y:ℂ).im=ε∨(↑r+I * ↑y:ℂ).im=R):=fun r hr=>by
    rw[uIcc_of_le (by linarith : -R≤R)] at hr;exact⟨by simpa using hr,by simpa using hy⟩
   have h1:IntervalIntegrable (fun r:ℝ=>(n:ℂ)*(↑r+I * ↑y - w₀)⁻¹) volume (-R) R :=ContinuousOn.intervalIntegrable fun r hr=>(continuousAt_const.mul
    ((show Continuous fun u:ℝ=>(↑u+I * ↑y - w₀:ℂ) by fun_prop).continuousAt.inv₀
     (sub_ne_zero.2 (hnw _ (Or.inl (hb' r hr)))))).continuousWithinAt
   have h2:IntervalIntegrable (fun r:ℝ=>deriv G (↑r+I * ↑y)/G (↑r+I * ↑y))
    volume (-R) R:=ContinuousOn.intervalIntegrable fun r hr=>by
    have hp:0<(↑r+I * ↑y:ℂ).im:=by
     have hi:(↑r+I * ↑y:ℂ).im=y:=by simp
     rw[hi];rcases hy with rfl | rfl <;> linarith [hε,hεR]
    exact(((hGdo.analyticOnNhd hUo _ hp).deriv.continuousAt.div (hGd _ hp).continuousAt
     (hGb _ (Or.inl (hb' r hr)))).comp (f:=fun u:ℝ=>(↑u+I * ↑y:ℂ))
     (by fun_prop)).continuousWithinAt
   rw[dD fun r hr=>hld _ ⟨(hb' r hr).1,by
    change (↑r+I * ↑y:ℂ).im∈Icc ε R;rw[show (↑r+I * ↑y:ℂ).im=y by simp];rcases hy with rfl | rfl <;> exact⟨by linarith,by linarith⟩⟩
    (hnw _ (Or.inl (hb' r hr))) (hGb _ (Or.inl (hb' r hr))),
    e2 h1 h2,dB]
  have hvi:∀ u:ℝ,u = -R∨u=R →(∫ t in ε..R,deriv F (↑u+I * ↑t)/F (↑u+I * ↑t)) =(n:ℂ)*(∫ t in ε..R,(↑u+I * ↑t - w₀)⁻¹) +∫ t in ε..R,deriv G (↑u+I * ↑t)/G (↑u+I * ↑t):=fun u hu=>by
   have hb':∀ t∈uIcc ε R,(↑u+I * ↑t:ℂ).im∈Icc ε R ∧((↑u+I * ↑t:ℂ).re = -R∨(↑u+I * ↑t:ℂ).re=R):=fun t ht=>by
    rw[uIcc_of_le hεR.le] at ht;simpa using ⟨ht,hu⟩
   have h1:IntervalIntegrable (fun t:ℝ=>(n:ℂ)*(↑u+I * ↑t - w₀)⁻¹) volume ε R :=ContinuousOn.intervalIntegrable fun t ht=>(continuousAt_const.mul
    ((show Continuous fun v:ℝ=>(↑u+I * ↑v - w₀:ℂ) by fun_prop).continuousAt.inv₀
     (sub_ne_zero.2 (hnw _ (Or.inr (hb' t ht)))))).continuousWithinAt
   have h2:IntervalIntegrable (fun t:ℝ=>deriv G (↑u+I * ↑t)/G (↑u+I * ↑t))
    volume ε R:=ContinuousOn.intervalIntegrable fun t ht=>by
    have hp:0<(↑u+I * ↑t:ℂ).im:=by linarith [(hb' t ht).1.1]
    exact(((hGdo.analyticOnNhd hUo _ hp).deriv.continuousAt.div (hGd _ hp).continuousAt
     (hGb _ (Or.inr (hb' t ht)))).comp (f:=fun v:ℝ=>(↑u+I * ↑v:ℂ))
     (by fun_prop)).continuousWithinAt
   rw[dD fun t ht=>hld _ ⟨by
    change (↑u+I * ↑t:ℂ).re∈Icc (-R) R;rw[show (↑u+I * ↑t:ℂ).re=u by simp];rcases hu with rfl | rfl <;> exact⟨by linarith,by linarith⟩,(hb' t ht).1⟩
    (hnw _ (Or.inr (hb' t ht))) (hGb _ (Or.inr (hb' t ht))),
    e2 h1 h2,dB]
  have hsp:bf (fun z=>deriv F z/F z) (-R) R ε R =(n:ℝ)*(2*π)+bf (fun z=>deriv G z/G z) (-R) R ε R:=by
   dsimp only[bf]
   rw[hci ε (Or.inl rfl),hci R (Or.inr rfl),hvi R (Or.inr rfl),hvi (-R) (Or.inl rfl),← cU hw0I.1 hw0I.2]
   set a1:=∫ r in (-R)..R,(↑r+I * ↑ε - w₀)⁻¹
   set a2:=∫ t in ε..R,(↑R+I * ↑t - w₀)⁻¹
   set a3:=∫ r in (-R)..R,(↑r+I * ↑R - w₀)⁻¹
   set a4:=∫ t in ε..R,(↑(-R)+I * ↑t - w₀)⁻¹
   set b1:=∫ r in (-R)..R,deriv G (↑r+I * ↑ε)/G (↑r+I * ↑ε)
   set b2:=∫ t in ε..R,deriv G (↑R+I * ↑t)/G (↑R+I * ↑t)
   set b3:=∫ r in (-R)..R,deriv G (↑r+I * ↑R)/G (↑r+I * ↑R)
   set b4:=∫ t in ε..R,deriv G (↑(-R)+I * ↑t)/G (↑(-R)+I * ↑t)
   rw[show (n:ℂ)*a1+b1+I*((n:ℂ)*a2+b2) - ((n:ℂ)*a3+b3) -
    I*((n:ℂ)*a4+b4)=(n:ℂ)*(a1+I*a2 - a3 - I*a4) +
    (b1+I*b2 - b3 - I*b4) by ring,
    add_im,mul_im,natCast_re,natCast_im,zero_mul,add_zero]
  have hn1:(1:ℝ)≤n:=by exact_mod_cast hnp
  exact⟨by rw[hsp];positivity,fun _=>by rw[hsp];nlinarith [ec]⟩
lemma br {g:ℕ} {x:Fin (2*g)→ℝ}
 (hx:ad x) (s:Fin g→ℝ) (T:Finset ℝ) :
 (@ite _ (∃ w:ℂ,0<w.im∧aj x s w=0) (Classical.propDecidable _) 1 0) +
  (∑ r∈T,(aV hx s r).choose)≤g:=by
 let H:=aj x s;let α:=bw x
 obtain⟨hαc,hαL,hαR,hαr⟩:=cV hx s
 have hHc:=(a9 hx s).1
 have hHd:∀ z:ℂ,0<z.im→DifferentiableAt ℂ H z :=fun z hz=>(bv hx s hz).differentiableAt
 obtain⟨hcInf,R0,Cinf,hR₀,hCinf,hinf⟩:=b6 hx s
 let cInf:=(de (dl x) (dg fun i=>1/2 - s i)).re *(de (dl x) (dg fun i => -(1/2) - s i)).re
 let μf:ℝ→ℕ:=fun r=>(aV hx s r).choose
 let ηf:ℝ→ℝ:=fun r=>(aV hx s r).choose_spec.choose
 let Mf:ℝ→ℂ→ℂ:=fun r=>(aV hx s r).choose_spec.choose_spec.choose
 have hMf:=fun r=>(aV hx s r).choose_spec.choose_spec.choose_spec
 let Tf:=@Finset.filter ℝ (fun r=>H r=0) (Classical.decPred _) T
 have hT_eq:(∑ r∈T,μf r)=∑ r∈Tf,μf r:=(sum_subset (@Finset.filter_subset ℝ _ (Classical.decPred _) T) fun r hr hnf=>by
  obtain⟨hη,_,_,_,hHM,_⟩:=hMf r
  by_contra hm;have h0:=hHM r (mem_closedBall_self (x:=(r:ℂ)) hη.le) (by simp)
  rw[sub_self,zero_pow hm,zero_mul] at h0
  exact hnf ((@fk _ _ (Classical.decPred _) _ _).2 ⟨hr,h0⟩)).symm
 rw[hT_eq]
 set k:=@ite _ (∃ w:ℂ,0<w.im∧H w=0) (Classical.propDecidable _) 1 0
 have hw_ex:∃ Rw≥(1:ℝ),k=1 →∃ w:ℂ,|w.re| < Rw∧1/Rw<w.im∧w.im<Rw∧H w=0:=by
  by_cases he : ∃ w : ℂ,0 < w.im∧H w=0
  · obtain⟨w,hwi,hw0⟩:=he
    let Rw:=max 1 (max (|w.re| + 1) (max (w.im+1) (1/w.im+1)))
    have h1:1/w.im < Rw:=lt_of_lt_of_le (by linarith)
     ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    exact⟨Rw,le_max_left _ _,fun _=>⟨w,lt_of_lt_of_le (by linarith) ((le_max_left _ _).trans (le_max_right _ _)),(div_lt_iff₀ (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).2
     (by rw[mul_comm];exact(div_lt_iff₀ hwi).1 h1),
     lt_of_lt_of_le (by linarith)
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),hw0⟩⟩
  · exact⟨1,le_rfl,fun h=>absurd h (by
     have hk0:k=0:=@if_neg _ (Classical.propDecidable _) he ℕ 1 0
     omega)⟩
 obtain⟨Rw,hRw1,hRw⟩:=hw_ex
 let Rb:ℝ:=max (max R0 Rw) (max (|O x 0| + 2)
  (max ((8*Cinf/π)^2+1) (if h : Tf.Nonempty then Tf.sup' h (fun r => |r|)+2 else 2)))
 have kk:R0≤Rb:=(le_max_left _ _).trans (le_max_left _ _)
 have hRwRb:Rw≤Rb:=(le_max_right _ _).trans (le_max_left _ _)
 have hRb1:1≤Rb:=hR₀.trans kk
 have htail:4*Cinf*Rb^(-(1/2:ℝ))<π/2:=by
  have h2:8*Cinf/π<√Rb:=iu (lt_of_lt_of_le (by linarith)
   ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  rw[f0 (by linarith),← d9,← div_eq_mul_inv,div_lt_iff₀ (Real.sqrt_pos.2 (by linarith))]
  linarith [(div_lt_iff₀ ec).1 h2]
 have jJ:∀ a b:ℝ,a≤b→∀ᶠ ε:ℝ in 𝓝[>] 0,∀ u∈Icc a b,H (↑u+I * ↑ε)≠0:=by
  intro a b _
  have hpt:∀ u:Icc a b,∃ ρ>0,∀ w∈ball (u.1:ℂ) ρ,0<w.im→H w≠0:=fun u=>by
   obtain⟨hηu,hMcu,_,hM0u,hHMu,_⟩:=hMf u.1
   obtain⟨ρ,hρ,hb'⟩:=Metric.continuousWithinAt_iff.1
    (hMcu u.1 ⟨mem_closedBall_self (x:=(u.1:ℂ)) hηu.le,by simp⟩) ‖Mf u.1 u.1‖ (norm_pos_iff.2 hM0u)
   exact⟨min (ηf u.1) ρ,lt_min hηu hρ,fun w hwb hwi h0=>by
    have hwc:=ball_subset_closedBall (ball_subset_ball (min_le_left _ _) hwb)
    dsimp only[H] at h0;rw[hHMu w hwc hwi.le] at h0;rcases mul_eq_zero.1 h0 with hp | hm
    · have := congrArg eP (sub_eq_zero.1 (eq_zero_of_pow_eq_zero hp));simp[hwi.ne'] at this
    · have h1:=hb' ⟨hwc,hwi.le⟩ (lt_of_lt_of_le (mem_ball.1 hwb) (min_le_right _ _))
      rw[dist_eq_norm,hm,zero_sub,norm_neg] at h1;exact lt_irrefl _ h1⟩
  choose ρf hρp hρf using hpt
  obtain⟨δ,hδ,hleb⟩:=lebesgue_number_lemma_of_metric (s:=Icc a b) isCompact_Icc
   (c:=fun u:Icc a b=>ball u.1 (ρf u/3)) (fun _=>el)
   (fun u hu=>Set.mem_iUnion.2 ⟨⟨u,hu⟩,mem_ball_self (div_pos (hρp ⟨u,hu⟩) (by norm_num))⟩)
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with ε (hε:0<ε) hεδ u hu
  obtain⟨c,hcb⟩:=hleb u hu
  have huc : |u - c.1| < ρf c/3:=by simpa[eH] using hcb (mem_ball_self hδ)
  have hεc:ε<2*(ρf c/3):=by
   have h1 : |u+ε - c.1| < ρf c/3:=by
    simpa[eH] using hcb (show u+ε∈ball u δ by rw[mem_ball,eH,add_sub_cancel_left,abs_of_pos hε];exact hεδ)
   have := abs_lt.1 h1
   linarith [(abs_lt.1 huc).1]
  exact hρf c _ (mem_ball.2 (by
   rw[dist_eq_norm,show (↑u+I * ↑ε:ℂ) - c.1=↑(u - c.1)+I * ↑ε by push_cast;ring]
   exact(norm_add_le _ _).trans_lt (by rw[norm_real,norm_mul,norm_I,one_mul,norm_real,dF,dF,abs_of_pos hε];linarith))) (by simp[hε])
 have kn:{r∈Icc (-Rb) Rb | H r=0}.Finite:=by
  have hZc:IsCompact {r∈Icc (-Rb) Rb | H r=0}:=isCompact_Icc.of_isClosed_subset
   (isClosed_iff_clusterPt.2 fun r hr=>by
    refine⟨isClosed_Icc.closure_subset (hr.mono (principal_mono.2 fun _ h=>h.1)).mem_closure,?_⟩
    by_contra hnz
    obtain⟨δ,hδ,hb⟩:=Metric.continuousWithinAt_iff.1 (hHc r (by simp))
     ‖H r‖ (norm_pos_iff.2 hnz)
    obtain⟨u,hu,huZ⟩:=(clusterPt_principal_iff.1 hr) (ball r δ) (ball_mem_nhds r hδ)
    have hd1:dist (H u) (H r)<‖H r‖:=hb (x:=(u:ℂ)) (by simp)
     (by rw[dist_eq_norm,← ofReal_sub,norm_real];exact mem_ball.1 hu)
    rw[dist_eq_norm,show H u=0 from huZ.2,zero_sub,norm_neg] at hd1
    exact lt_irrefl _ hd1) fun _ h=>h.1
  have hiso:∀ r:ℝ,∃ δ>0,∀ u∈ball r δ,H u=0→u=r:=fun r=>by
   obtain⟨hη,hMc,_,hM0,hHM,_⟩:=hMf r
   obtain⟨δ,hδ,hb⟩:=Metric.continuousWithinAt_iff.1
    (hMc r ⟨mem_closedBall_self (x:=(r:ℂ)) hη.le,by simp⟩) ‖Mf r r‖ (norm_pos_iff.2 hM0)
   exact⟨min (ηf r) δ,lt_min hη hδ,fun u hu h0=>by
    have hub:(u:ℂ)∈closedBall (r:ℂ) (ηf r):=mem_closedBall.2 (by
     rw[dist_eq_norm,← ofReal_sub,norm_real]
     exact(mem_ball.1 hu).le.trans (min_le_left _ _))
    dsimp only[H] at h0;rw[hHM u hub (by simp)] at h0;rcases mul_eq_zero.1 h0 with hp | hm
    · exact ofReal_inj.1 (sub_eq_zero.1 (eq_zero_of_pow_eq_zero hp))
    · have := hb ⟨hub,by simp⟩ (by
       rw[dist_eq_norm,← ofReal_sub,norm_real]
       exact lt_of_lt_of_le (mem_ball.1 hu) (min_le_right _ _))
      rw[dist_eq_norm,hm,zero_sub,norm_neg] at this;exact(lt_irrefl _ this).elim⟩
  choose δi hδi hiso' using hiso
  obtain⟨F,hcov⟩:=hZc.elim_finite_subcover (fun r=>ball r (δi r)) (fun _=>el)
   fun r _=>mem_iUnion.2 ⟨r,mem_ball_self (hδi r)⟩
  exact F.finite_toSet.subset fun r hr=>by
   obtain⟨c,hcF,hcb⟩:=mem_iUnion₂.1 (hcov hr);exact hiso' c r hcb hr.2 ▸ hcF
 let Zf:=kn.toFinset
 have hTf_sub:Tf⊆Zf:=fun r hr=>by
  have hne:Tf.Nonempty:=⟨r,hr⟩
  have hsr : |r| ≤ Tf.sup' hne (fun u:ℝ => |u|):=le_sup' (fun u:ℝ => |u|) hr
  have hrb:Tf.sup' hne (fun u:ℝ => |u|)+2≤Rb:=by
   dsimp only[Rb];rw[dif_pos hne];exact(le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hab : |r| < Rb:=by linarith
  exact kn.mem_toFinset.2 ⟨⟨by linarith [(abs_lt.1 hab).1],(abs_lt.1 hab).2.le⟩,((@fk _ _ (Classical.decPred _) _ _).1 hr).2⟩
 suffices k+∑ r∈Zf,μf r≤g from
  le_trans (Nat.add_le_add_left (sum_le_sum_of_subset hTf_sub) k) this
 have hbot:Tendsto (fun ε:ℝ =>(∫ r in (-Rb)..Rb,deriv H (↑r+I * ↑ε)/H (↑r+I * ↑ε)).im)
  (𝓝[>] 0) (𝓝 ((g:ℝ)*π - (∑ r∈Zf,(μf r:ℝ))*π)):=by
  have hαRb:α Rb - α (-Rb)=(g:ℝ)*π:=by
   have hb0 : |O x 0| + 2≤Rb:=(le_max_left _ _).trans (le_max_right _ _)
   have hRpos:0 < Rb:=by linarith
   dsimp only[α];rw[hαR Rb hRpos.le,hαL (-Rb) (by linarith [neg_abs_le (O x 0)]),sub_zero]
  rw[← hαRb]
  have hrec:∀ (n:ℕ) (a b:ℝ),a<b→(S:Finset ℝ)→S.card=n →(∀ r∈Icc a b,H r=0↔r∈S)→(∀ r∈S,a<r∧r<b) →Tendsto (fun ε:ℝ=>(∫ r in a..b,deriv H (↑r+I * ↑ε)/H (↑r+I * ↑ε)).im)
   (𝓝[>] 0) (𝓝 ((α b - α a) - (∑ r∈S,(μf r:ℝ))*π)):=by
   intro n;induction n with
   | zero =>
    intro a b hab S hS hiff _
    rw[card_eq_zero.1 hS];simp only[sum_empty,zero_mul,sub_zero]
    exact bV hab.le hHc hHd hαc hαr fun r hr h0=>by
     have := (hiff r hr).1 h0;rw[card_eq_zero.1 hS] at this;simp at this
   | succ n ih =>
    intro a b hab S hS hiff hin
    let r:=S.min' (card_pos.1 (hS ▸ Nat.succ_pos n))
    have hrS:r∈S:=min'_mem S _;obtain⟨hra,hrb⟩:=hin r hrS
    obtain⟨hη,hMc,hMd,hM0,hHM,_⟩:=hMf r
    have hc:ContinuousWithinAt (fun z=>Mf r z/Mf r r)
     (closedBall (r:ℂ) (ηf r)∩{z | 0≤z.im}) r :=
     (hMc r ⟨mem_closedBall_self (x:=(r:ℂ)) hη.le,by simp⟩).div_const _
    obtain⟨δ1,hδ1,h1'⟩:=Metric.continuousWithinAt_iff.1 hc (1/2) (by norm_num)
    obtain⟨δ2,hδ2,h2'⟩:=Metric.continuousAt_iff.1 (hαc.continuousAt (x:=r))
     (π/4) (by positivity)
    let d₀:=min (ηf r/2) (min (δ1/2) (δ2/2))
    have hd₀:0<d₀:=lt_min (half_pos hη) (lt_min (half_pos hδ1) (half_pos hδ2))
    have hd0η:d₀≤ηf r:=(min_le_left _ _).trans (by linarith)
    let d1 : ℝ:=if h : (S.erase r).Nonempty then ((S.erase r).min' h - r)/3 else b - r
    have hd1:0 < d1:=by
     dsimp[d1];split_ifs with h
     · have hm:=min'_mem (S.erase r) h
       linarith [lt_of_le_of_ne (min'_le S _ (mem_erase.1 hm).2) (mem_erase.1 hm).1.symm]
     · linarith
    let d:=min (min (d₀/2) d1) (min ((r - a)/2) ((b - r)/2))
    have hdp:0 < d:=lt_min (lt_min (half_pos hd₀) hd1) (lt_min (by linarith) (by linarith))
    have hdd0:d<d₀:=lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hd₀)
    have hda:a < r - d:=by linarith [show d≤(r - a)/2 from (min_le_right _ _).trans (min_le_left _ _)]
    have hdb:r+d < b:=by linarith [show d≤(b - r)/2 from (min_le_right _ _).trans (min_le_right _ _)]
    have hsep:∀ u∈S.erase r,r+d < u:=fun u hu=>by
     have hne:(S.erase r).Nonempty:=⟨u,hu⟩
     have hdle:d≤d1:=(min_le_left _ _).trans (min_le_right _ _)
     simp only[d1,dif_pos hne] at hdle
     have hm:=min'_mem (S.erase r) hne
     linarith [min'_le (S.erase r) u hu,lt_of_le_of_ne (min'_le S _ (mem_erase.1 hm).2) (mem_erase.1 hm).1.symm]
    have ht1:=bV hda.le hHc hHd hαc hαr fun u hu h0=>by
     linarith [min'_le S u ((hiff u ⟨hu.1,by linarith [hu.2]⟩).1 h0),hu.2]
    have ht2:=cv (η:=d₀) hdp hdd0
     (hMc.mono fun z hz=>⟨closedBall_subset_closedBall hd0η hz.1,hz.2⟩)
     (fun z hz=>hMd z (ball_subset_ball hd0η hz)) hM0
     (fun z hz=>hHM z (closedBall_subset_closedBall hd0η hz))
     (fun z hzb hzi=>by
      have h1z:=h1' (x:=z) ⟨closedBall_subset_closedBall hd0η hzb,hzi⟩
       (lt_of_le_of_lt (mem_closedBall.1 hzb) (lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hδ1)))
      rwa[dist_eq_norm,div_self hM0] at h1z)
     (by
      have hdd2:d < δ2:=by linarith [show d₀≤δ2/2 from (min_le_right _ _).trans (min_le_right _ _)]
      have ha':=abs_lt.1 (h2' (show dist (r+d) r < δ2 by rw[eH,add_sub_cancel_left,abs_of_pos hdp];exact hdd2))
      have hb':=abs_lt.1 (h2' (show dist (r - d) r < δ2 by rw[eH,sub_sub_cancel_left,abs_neg,abs_of_pos hdp];exact hdd2))
      exact abs_le.2 ⟨by linarith,by linarith⟩) hαr
    have ht3:=ih (r+d) b hdb (S.erase r) (by rw[card_erase_of_mem hrS,hS];omega)
     (fun u hu=>⟨fun h0=>mem_erase.2 ⟨by linarith [hu.1],(hiff u ⟨by linarith [hu.1],hu.2⟩).1 h0⟩,fun hu'=>(hiff u ⟨by linarith [hu.1],hu.2⟩).2 (mem_of_mem_erase hu')⟩)
     (fun u hu=>⟨hsep u hu,(hin u (mem_of_mem_erase hu)).2⟩)
    refine(by
     have hs:=(ht1.add ht2).add ht3
     rwa[show α (r - d) - α a+(α (r+d) - α (r - d) - (μf r:ℝ)*π) +(α b - α (r+d) - (∑ u∈S.erase r,(μf u:ℝ))*π) =α b - α a - (∑ u∈S,(μf u:ℝ))*π by
      rw[← sum_erase_add S (fun u=>(μf u:ℝ)) hrS];ring] at hs:Tendsto _ _ _).congr' ?_
    filter_upwards [self_mem_nhdsWithin,jJ a b hab.le] with ε (hε:0<ε) hnz
    have ho:IsOpen {z:ℂ | 0<z.im}:=isOpen_lt continuous_const continuous_im
    have hdo:DifferentiableOn ℂ H {z | 0<z.im}:=fun w hw=>(hHd w hw).differentiableWithinAt
    have hint:∀ p q:ℝ,a≤p→p≤q→q≤b →IntervalIntegrable (fun u:ℝ=>deriv H (↑u+I * ↑ε)/H (↑u+I * ↑ε)) volume p q :=fun p q hp hpq hq=>ContinuousOn.intervalIntegrable fun u hu=>by
     rw[uIcc_of_le hpq] at hu
     exact(ContinuousAt.comp (g:=fun z=>deriv H z/H z) (f:=fun v:ℝ=>(↑v+I * ↑ε:ℂ))
      (((hdo.analyticOnNhd ho _ (by simp[hε])).deriv.continuousAt).div
       (hHd _ (by simp[hε])).continuousAt (hnz u ⟨hp.trans hu.1,hu.2.trans hq⟩))
      (by fun_prop)).continuousWithinAt
    have ha1:=dy
     (hint a (r - d) le_rfl hda.le (by linarith))
     (hint (r - d) (r+d) hda.le (by linarith) hdb.le)
    have ha2:=dy
     (hint a (r+d) le_rfl (by linarith) hdb.le)
     (hint (r+d) b (by linarith) hdb.le le_rfl)
    have htot:(∫ u in a..(r - d),deriv H (↑u+I * ↑ε)/H (↑u+I * ↑ε)) +(∫ u in (r - d)..(r+d),deriv H (↑u+I * ↑ε)/H (↑u+I * ↑ε)) +(∫ u in (r+d)..b,deriv H (↑u+I * ↑ε)/H (↑u+I * ↑ε)) =∫ u in a..b,deriv H (↑u+I * ↑ε)/H (↑u+I * ↑ε):=(congrArg (·+_) ha1).trans ha2
    simpa only[← add_im] using congrArg eP htot
  have hRbnz:H Rb≠0∧H (-Rb)≠0:=⟨fun h=>by
   have h1:=(a9 hx s).2.2.2 Rb (by linarith:0≤Rb)
   change aj x s Rb=0 at h;rw[h,zero_re] at h1;linarith,
   fun h0=>by
    let zn:ℕ→ℂ:=fun n=>↑(-Rb)+I * ↑(1/((n:ℝ)+1))
    have hzim:∀ n:ℕ,0<(zn n).im:=fun n=>by
     dsimp only[zn];simp only[add_im,ofReal_im,mul_im,I_re,I_im,zero_mul,one_mul,zero_add]
     exact one_div_pos.2 (Nat.cast_add_one_pos n)
    have hzlim:Tendsto zn atTop (𝓝 ((-Rb:ℝ):ℂ)):=by
     have hb:Tendsto (fun n:ℕ=>I*((1/((n:ℝ)+1):ℝ):ℂ)) atTop (𝓝 (I*(0:ℂ))):=((continuous_const.mul continuous_ofReal:Continuous fun u:ℝ=>I*(u:ℂ)).continuousAt (x:=0)).tendsto.comp
      tendsto_one_div_add_atTop_nhds_zero_nat
     simpa[zn] using (tendsto_const_nhds (x:=((-Rb:ℝ):ℂ))).add hb
    have ht:Tendsto (fun n:ℕ=>‖H (zn n)‖) atTop (𝓝 0):=by
     have h1:=((hHc ((-Rb:ℝ):ℂ) (by simp)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hzlim
       (Eventually.of_forall fun n=>(hzim n).le))).norm
     have h0':aj x s (-↑Rb)=0:=by simpa only[ofReal_neg] using h0
     rwa[ofReal_neg,h0',norm_zero] at h1
    have hRb_pos:0 < Rb:=lt_of_lt_of_le zero_lt_one hRb1
    have hge:cInf/2≤0:=ge_of_tendsto' ht fun n=>(hinf (zn n) (hzim n) (kk.trans
     (by
      have hr : |(zn n).re| = Rb:=by simp[zn,abs_of_pos hRb_pos]
      exact hr ▸ abs_re_le_norm (zn n)))).1
    linarith [hcInf]⟩
  exact hrec Zf.card (-Rb) Rb (by linarith) Zf rfl
   (fun r hr=>⟨fun h=>kn.mem_toFinset.2 ⟨hr,h⟩,fun h=>(kn.mem_toFinset.1 h).2⟩)
   fun r hr=>by
    obtain⟨⟨h1,h2⟩,h0⟩:=kn.mem_toFinset.1 hr
    exact⟨lt_of_le_of_ne h1 fun h=>hRbnz.2 (by rw[← h] at h0;simpa using h0),lt_of_le_of_ne h2 fun h=>hRbnz.1 (by rw[h] at h0;simpa using h0)⟩
 obtain⟨ε,⟨hε,hεRw⟩,hnb,hcb⟩:=Filter.Eventually.exists (inter_mem (inter_mem self_mem_nhdsWithin
  (nhdsWithin_le_nhds (Iio_mem_nhds (one_div_pos.2 (lt_of_lt_of_le zero_lt_one hRw1)))))
  (inter_mem (jJ (-Rb) Rb (by linarith))
   (Metric.tendsto_nhds.1 hbot (π/2) (by positivity))))
 have hεRb:ε < Rb:=lt_trans hεRw (lt_of_le_of_lt (div_le_one_of_le₀ hRw1 (by positivity))
  (lt_of_lt_of_le (by norm_num:(1:ℝ)<2)
   (le_trans (le_add_of_nonneg_left (abs_nonneg (O x 0))) ((le_max_left _ _).trans (le_max_right _ _)))))
 have hap:=cG hε hεRb hHd
  ⟨Rb+I,by simp,fun h0=>by
   have := (hinf (Rb+I) (by
    simp) (kk.trans (by
    simpa[abs_of_pos (by linarith:0<Rb)] using abs_re_le_norm (Rb+I:ℂ)))).1
   have h1:cInf/2≤‖H (Rb+I)‖:=this;rw[h0,norm_zero] at h1;linarith [hcInf]⟩
  (by
   rintro z (⟨hr,him | him⟩ | ⟨hi,hre⟩)
   · rw[show z=↑z.re+I * ↑ε by apply en <;> simp[him]];exact hnb z.re hr
   · intro h0;have hRp:0 < Rb:=by linarith
     have h1:cInf/2≤‖H z‖:=(hinf z (by
      linarith [him]) (kk.trans
      (by simpa only[him,abs_of_pos hRp] using abs_im_le_norm z))).1
     rw[h0,norm_zero] at h1;linarith [hcInf]
   · intro h0;have hRp:0 < Rb:=by linarith
     have h1 : |z.re| = Rb:=by rcases hre with h | h <;> simp[h,abs_of_pos hRp]
     have h2:cInf/2≤‖H z‖:=(hinf z (lt_of_lt_of_le hε hi.1)
      (kk.trans (h1 ▸ abs_re_le_norm z))).1
     rw[h0,norm_zero] at h2;linarith [hcInf])
 have hkr:(k:ℝ)*(2*π)≤bf (fun z=>deriv H z/H z) (-Rb) Rb ε Rb:=by
  by_cases hk1 : k=1
  · rw[hk1,Nat.cast_one,one_mul];obtain⟨w,hwr,hwi1,hwi2,hw0⟩:=hRw hk1
    exact hap.2 ⟨w,⟨by linarith [(abs_lt.1 hwr).1],by linarith [(abs_lt.1 hwr).2]⟩,⟨hεRw.trans hwi1,hwi2.trans_le hRwRb⟩,hw0⟩
  · rw[show k=0 by dsimp[k] at hk1 ⊢;split_ifs at hk1 ⊢ <;> omega];simpa using hap.1
 have hbd:∀ z:ℂ,0<z.im→Rb≤‖z‖→‖deriv H z/H z‖≤Cinf*Rb^(-(3/2:ℝ)):=fun z hzi hzn=>(hinf z hzi (kk.trans hzn)).2.trans (mul_le_mul_of_nonneg_left
  (dZ (by linarith) hzn (by norm_num)) hCinf.le)
 have htop:‖∫ r in (-Rb)..Rb,deriv H (↑r+I * ↑Rb)/H (↑r+I * ↑Rb)‖ ≤Cinf*Rb^(-(3/2:ℝ))*(2*Rb):=(dz fun r _=>hbd _ (by simp;linarith)
  (by simpa[abs_of_pos (by linarith:0<Rb)] using abs_im_le_norm (↑r+I * ↑Rb:ℂ))).trans_eq
  (by rw[show Rb - -Rb=2*Rb by ring,abs_of_pos (by linarith)])
 have kf:∀ u:ℝ,|u| = Rb →‖∫ t in ε..Rb,deriv H (↑u+I * ↑t)/H (↑u+I * ↑t)‖≤Cinf*Rb^(-(3/2:ℝ))*Rb :=fun u hu=>(dz fun t ht=>by
  rw[uIoc_of_le hεRb.le] at ht
  exact hbd _ (show 0 < (↑u+I * ↑t:ℂ).im by simp[lt_trans hε ht.1]) (by simpa[hu] using abs_re_le_norm (↑u+I * ↑t:ℂ))).trans
  (by have hε0:0<ε:=hε;rw[abs_of_pos (sub_pos.2 hεRb)];exact mul_le_mul_of_nonneg_left (by linarith:Rb - ε≤Rb) (by positivity))
 have hrp:Cinf*Rb^(-(3/2:ℝ))*(4*Rb)=4*Cinf*Rb^(-(1/2:ℝ)):=by
  rw[show Cinf*Rb^(-(3/2:ℝ))*(4*Rb)=4*Cinf*(Rb^(-(3/2:ℝ))*Rb^(1:ℝ)) by
   rw[hX];ring,← fh (by linarith)];norm_num
 have h3s:bf (fun z=>deriv H z/H z) (-Rb) Rb ε Rb ≤(∫ r in (-Rb)..Rb,deriv H (↑r+I * ↑ε)/H (↑r+I * ↑ε)).im+4*Cinf*Rb^(-(1/2:ℝ)):=by
  dsimp only[bf]
  set b0:=∫ r in (-Rb)..Rb,deriv H (↑r+I * ↑ε)/H (↑r+I * ↑ε)
  set s1:=∫ t in ε..Rb,deriv H (↑Rb+I * ↑t)/H (↑Rb+I * ↑t)
  set s2:=∫ r in (-Rb)..Rb,deriv H (↑r+I * ↑Rb)/H (↑r+I * ↑Rb)
  set s3:=∫ t in ε..Rb,deriv H (↑(-Rb)+I * ↑t)/H (↑(-Rb)+I * ↑t)
  have hn:(I*s1 - s2 - I*s3).im≤‖s1‖+‖s2‖+‖s3‖ :=(le_abs_self _).trans ((abs_im_le_norm _).trans ((norm_sub_le _ _).trans
   (add_le_add ((norm_sub_le _ _).trans (by rw[norm_mul,norm_I,one_mul]))
    (by rw[norm_mul,norm_I,one_mul]))))
  rw[show b0+I*s1 - s2 - I*s3=b0+(I*s1 - s2 - I*s3) by ring,add_im]
  linarith [hn,htop,kf Rb (abs_of_pos (by linarith)),kf (-Rb) (by rw[abs_neg,abs_of_pos (by linarith)]),hrp]
 have hcb':(∫ r in (-Rb)..Rb,deriv H (↑r+I * ↑ε)/H (↑r+I * ↑ε)).im -
  ((g:ℝ)*π - (∑ r∈Zf,(μf r:ℝ))*π)<π/2 :=
  (abs_lt.1 (eH _ _ ▸ hcb)).2
 have hfin:((k+∑ r∈Zf,μf r:ℕ):ℝ)*π<((g+1:ℕ):ℝ)*π:=by
  push_cast;nlinarith [ec]
 have :k+∑ r∈Zf,μf r<g+1:=by exact_mod_cast (mul_lt_mul_iff_left₀ ec).1 hfin
 omega
lemma bS {g:ℕ} {x:Fin (2*g)→ℝ} (hx:ad x)
 (s:Fin g→ℝ) :
 let B:=dl x
 (∀ m:Fin g,∃! φ:ℝ,φ∈Ico (0:ℝ) (2*π)∧ag x s m φ=0) ∧
 (∀ (m:Fin g) (φ:ℝ),ag x s m φ=0→deriv (ag x s m) φ≠0) ∧
 (∀ z:ℂ,0<z.im →de B (fun i=>Z x z i - (s i:ℂ))≠0 ∧de B (fun i => -Z x z i - (s i:ℂ))≠0) ∧
 (∀ r:ℝ,(∀ m:Fin g,r∉Icc (x (ae m)) (x (aa m))) →de B (fun i=>Z x (r:ℂ) i - (s i:ℂ))≠0 ∧
  de B (fun i => -Z x (r:ℂ) i - (s i:ℂ))≠0):=by
 let μf:ℝ→ℕ:=fun r=>(aV hx s r).choose
 have hμ:=fun r=>(aV hx s r).choose_spec.choose_spec.choose_spec
 choose φf hφf using fun m:Fin g=>(au hx s m).2.2.2.2.1
 let rf:Fin g→ℝ:=fun m=>dd x m (φf m)
 have jW:gT rf:=fun m1 m2 h=>by
  by_contra hne;exact(ao hx m1).2.2.2.2.2 m2 (φf m1) (φf m2) hne h
 have jm:∀ {m φ},ag x s m φ=0→1≤bp x s m φ :=fun h=>by dsimp[bp];rw[if_pos h];split_ifs <;> omega
 have jO:∀ m:Fin g,∀ φ∈Ico (0:ℝ) (2*π),bp x s m φ≤μf (dd x m φ):=fun m φ hφ=>by
  obtain⟨_,_,_,_,_,_,hint,hL,hR⟩:=hμ (dd x m φ)
  rcases eq_or_lt_of_le hφ.1 with rfl | hp0
  · exact hR m (by dsimp[dd,ae,aa];rw[fR];ring)
  · rcases lt_trichotomy φ π with hlt | rfl | hgt
    · exact(Nat.le_add_right _ _).trans (hint m φ ⟨hp0,hlt⟩ rfl)
    · exact hL m (by dsimp[dd,ae,aa];rw[ga];ring)
    · have h1:=hint m (2*π - φ) ⟨by linarith [hφ.2],by linarith⟩
       ((ao hx m).2.1 φ).1.symm
      rw[show 2*π - (2*π - φ)=φ by ring] at h1
      exact(iD _ _).trans h1
 have hrf1:∀ m,1≤μf (rf m):=fun m=>(jm (hφf m).2).trans (jO m _ (hφf m).1)
 let _:DecidableEq ℝ:=Classical.decEq ℝ
 let T0:Finset ℝ:=univ.image rf
 have kH:g≤∑ r∈T0,μf r:=by
  rw[sum_image fun _ _ _ _ h=>jW h];exact le_trans (by simp) (sum_le_sum fun m _=>hrf1 m)
 have hnot2:∀ m:Fin g,¬(2≤μf (rf m)):=fun m h2=>by
  have hb:=br hx s T0
  rw[sum_image fun _ _ _ _ h=>jW h,← sum_erase_add univ _ (mem_univ m)] at hb
  have hge:g - 1≤∑ k∈univ.erase m,μf (rf k):=le_trans (by simp[card_erase_of_mem]) (sum_le_sum fun k _=>hrf1 k)
  have hgp:1≤g:=eO (gk fun h=>by subst h;exact Fin.elim0 m)
  have hadd:(∑ k∈univ.erase m,μf (rf k))+μf (rf m)≤g:=le_trans (iD _ _) hb
  omega
 have hcos_eq:∀ {φ1 φ2:ℝ},φ1∈Ico (0:ℝ) (2*π)→φ2∈Ico (0:ℝ) (2*π) →dX φ1=dX φ2→φ1=φ2∨φ1+φ2=2*π:=fun {φ1 φ2} h1 h2 hc=>by
  have hinj:InjOn dX (Icc 0 π):=Real.strictAntiOn_cos.injOn
  have hr:∀ ψ,dX (2*π - ψ)=dX ψ:=fun ψ=>by
   rw[show 2*π - ψ = -(ψ - 2*π) by ring,Real.cos_neg,Real.cos_sub_two_pi]
  rcases le_or_gt φ1 π with a1 | a1 <;> rcases le_or_gt φ2 π with a2 | a2
  · exact Or.inl (hinj ⟨h1.1,a1⟩ ⟨h2.1,a2⟩ hc)
  · exact Or.inr (by linarith [hinj ⟨h1.1,a1⟩ ⟨by linarith [h2.2],by linarith⟩ (hc.trans (hr φ2).symm)])
  · exact Or.inr (by linarith [hinj ⟨by linarith [h1.2],by linarith⟩ ⟨h2.1,a2⟩ ((hr φ1).trans hc)])
  · have := hinj ⟨by linarith [h1.2],by linarith⟩ ⟨by linarith [h2.2],by linarith⟩
     ((hr φ1).trans (hc.trans (hr φ2).symm))
    exact Or.inl (by linarith)
 have kq:∀ m,∀ φ∈Ico (0:ℝ) (2*π),ag x s m φ=0→φ=φf m:=by
  intro m φ hφ h0;by_contra hne
  by_cases hrr : dd x m φ=rf m
  · have hd:0<x (aa m) - x (ae m):=sub_pos.2 (hx.1 (Fin.lt_def.2 (by dsimp[ae,aa];omega)))
    have hsum2:=(hcos_eq hφ (hφf m).1 (by
     dsimp[rf,dd] at hrr
     dsimp[ae,aa] at hd;nlinarith)).resolve_left hne
    apply hnot2 m
    have hne0:φ≠0∧φf m≠0:=⟨fun h=>by linarith [(hφf m).1.2],fun h=>by linarith [hφ.2]⟩
    rcases lt_or_gt_of_ne (show φ≠π from fun h=>hne (by linarith)) with hp | hp
    · have hi:=(hμ (rf m)).2.2.2.2.2.2.1 m φ ⟨lt_of_le_of_ne hφ.1 hne0.1.symm,hp⟩ hrr.symm
      rw[show 2*π - φ=φf m by linarith] at hi
      exact(Nat.add_le_add (jm h0) (jm (hφf m).2)).trans hi
    · have hi:=(hμ (rf m)).2.2.2.2.2.2.1 m (φf m)
       ⟨lt_of_le_of_ne (hφf m).1.1 hne0.2.symm,by linarith⟩ rfl
      rw[show 2*π - φf m=φ by linarith] at hi
      exact(Nat.add_le_add (jm (hφf m).2) (jm h0)).trans hi
  · have hni:dd x m φ∉T0:=fun hm=>by
     obtain⟨m',_,hm'⟩:=mem_image.1 hm
     exact if h : m'=m then hrr (h ▸ hm'.symm)
      else (ao hx m').2.2.2.2.2 m (φf m') φ h hm'
    have hb:=br hx s (insert (dd x m φ) T0)
    have hadd:μf (dd x m φ)+∑ r∈T0,μf r≤g:=by rw[← sum_insert hni];exact(iD _ _).trans hb
    have hw1:=(jm h0).trans (jO m φ hφ);omega
 refine⟨fun m=>⟨φf m,hφf m,fun φ h=>kq m φ h.1 h.2⟩,fun m φ h0 hd0 => ?_,fun z hz => ?_,fun r hr => ?_⟩
 · let n:ℤ:=⌊φ/(2*π)⌋;let ψ:=φ - n*(2*π);have h2p:0<2*π:=by positivity
   have hψ:ψ∈Ico (0:ℝ) (2*π):=⟨sub_nonneg.2 (by
    have := mul_le_mul_of_nonneg_right (Int.floor_le (φ/(2*π))) h2p.le
    rwa[div_mul_cancel₀ _ h2p.ne'] at this),
    sub_lt_iff_lt_add'.2 (by
     have := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (φ/(2*π))) h2p
     rw[div_mul_cancel₀ _ h2p.ne'] at this;linarith)⟩
   have hper:∀ k:ℤ,∀ τ,ag x s m (τ+k*(2*π)) =(-1:ℝ)^k*ag x s m τ:=fun k=>by
    induction k using Int.induction_on with
    | zero=>simp
    | succ k ih =>
     intro τ;rw[show τ + ↑((k:ℤ)+1)*(2*π)=τ + ↑(k:ℤ)*(2*π)+2*π by
      push_cast;ring,(au hx s m).2.2.1,ih,zpow_add_one₀ (by norm_num)];ring
    | pred k ih =>
     intro τ;have h1:=(au hx s m).2.2.1 (τ + ↑(-(k:ℤ) - 1)*(2*π))
     rw[show τ + ↑(-(k:ℤ) - 1)*(2*π)+2*π=τ + ↑(-(k:ℤ))*(2*π) by
      push_cast;ring,ih] at h1
     rw[zpow_sub_one₀ (by norm_num)];linarith
   have hsgn:(-1:ℝ)^n≠0:=zpow_ne_zero _ (by norm_num)
   have h0ψ:ag x s m ψ=0:=by
    have hp:=hper n ψ;dsimp only[ψ] at hp;rw[sub_add_cancel,h0] at hp
    exact(mul_eq_zero.1 hp.symm).resolve_left hsgn
   have h1:HasDerivAt (fun τ=>ag x s m (τ+n*(2*π)))
    (deriv (ag x s m) φ) ψ:=by
    have hdφ:HasDerivAt (ag x s m) (deriv (ag x s m) φ) (ψ+n*(2*π)):=by
     simpa[ψ] using ((au hx s m).2.2.2.2.2.1 φ).hasDerivAt
    exact(HasDerivAt.comp (h:=fun τ=>τ+(n:ℝ)*(2*π)) (h₂:=ag x s m) ψ hdφ
     ((hasDerivAt_id ψ).add_const ((n:ℝ)*(2*π)))).congr_deriv (mul_one _)
   have h2:HasDerivAt (fun τ=>ag x s m (τ+n*(2*π)))
    ((-1:ℝ)^n*deriv (ag x s m) ψ) ψ :=
    HasDerivAt.congr_of_eventuallyEq
     (((au hx s m).2.2.2.2.2.1 ψ).hasDerivAt.const_mul ((-1:ℝ)^n))
     (Eventually.of_forall (hper n))
   have heq':(-1:ℝ)^n*deriv (ag x s m) ψ=0:=hd0 ▸ h2.unique h1
   have hdψ:deriv (ag x s m) ψ=0:=(mul_eq_zero.1 heq').resolve_left hsgn
   exact hnot2 m (by
    have h2w:2≤μf (dd x m ψ):=
     (show 2≤bp x s m ψ by simp[bp,h0ψ,hdψ]).trans (jO m ψ hψ)
    rwa[show dd x m ψ=rf m from congrArg (dd x m) (kq m ψ hψ h0ψ)] at h2w)
 · have hne:aj x s z≠0:=fun h=>by
    have hb:=br hx s T0
    have h1:@ite ℕ (∃ w:ℂ,0<w.im∧aj x s w=0) (Classical.propDecidable _) 1 0=1 :=@if_pos _ (Classical.propDecidable _) ⟨z,hz,h⟩ ℕ 1 0
    have hadd:1+∑ r∈T0,μf r≤g:=h1 ▸ hb
    have h1g:g≤∑ r∈T0,μf r:=kH;omega
   exact⟨fun h=>hne (mul_eq_zero_of_left h _),fun h=>hne (mul_eq_zero_of_right _ h)⟩
 · have hni:r∉T0:=fun hm=>by
    obtain⟨m,_,rfl⟩:=mem_image.1 hm;refine hr m ?_;dsimp only[rf,dd,ae,aa]
    have hd:x (ae m)<x (aa m):=hx.1 (Fin.lt_def.2 (eV _))
    dsimp only[ae,aa] at hd
    exact⟨by nlinarith [Real.neg_one_le_cos (φf m)],by nlinarith [Real.cos_le_one (φf m)]⟩
   have hne:aj x s r≠0:=fun h=>by
    have hb:=br hx s (insert r T0)
    have hadd:μf r+∑ u∈T0,μf u≤g:=by rw[← sum_insert hni];exact(iD _ _).trans hb
    have hw1:1≤μf r:=(hμ r).2.2.2.2.2.1 h;omega
   exact⟨fun h=>hne (mul_eq_zero_of_left h _),fun h=>hne (mul_eq_zero_of_right _ h)⟩
noncomputable def aG {g:ℕ} (x:Fin (2*g)→ℝ) (s:Fin g→ℝ)
 (m:Fin g):ℝ :=
 @dite _ (ad x) (Classical.propDecidable _)
  (fun h=>((bS h s).1 m).choose) (fun _=>0)
lemma aD {g:ℕ} {x:Fin (2*g)→ℝ} (hx:ad x)
 (s:Fin g→ℝ) (m:Fin g) :
 aG x s m∈iS (0:ℝ) (2*π) ∧
 ag x s m (aG x s m)=0 ∧
 de (dl x) (fun i=>af x m (aG x s m) i - (s i:ℂ))=0 ∧
 deriv (ag x s m) (aG x s m)≠0 ∧
 ∀ φ∈iS (0:ℝ) (2*π),de (dl x) (fun i=>af x m φ i - (s i:ℂ))=0 →
  φ=aG x s m:=by
 have heq:aG x s m=((bS hx s).1 m).choose:=by
  unfold aG;exact dif_pos hx
 obtain⟨⟨hmem,hz⟩,huni⟩:=((bS hx s).1 m).choose_spec
 rw[← heq] at hmem hz huni
 exact⟨hmem,hz,((au hx s m).2.1 _).1 hz,(bS hx s).2.1 m _ hz,fun φ hφ hth=>huni φ ⟨hφ,((au hx s m).2.1 φ).2 hth⟩⟩
lemma bn {g:ℕ} {S:Matrix (Fin g) (Fin g) ℝ}
 (hS:ai S):Continuous (de (ab S)):=
 continuous_iff_continuousAt.2 fun w=>(aZ hS w).continuousAt
lemma bg {g:ℕ} {S:Matrix (Fin g) (Fin g) ℝ}
 (hS:ai S) (k:Fin g) {z0:Fin g→ℂ}
 (hnz:de (ab S) z0≠0) :
 ContinuousAt (fun w=>df (ab S) w k) z0:=by
 let B:=ab S
 refine ContinuousAt.div ?_
  ((bn hS).continuousAt) hnz
 obtain⟨c,hc,hcq⟩:=aU hS
 let M:ℝ:=(Finset.univ.sup' ⟨k,dx k⟩ fun j => |(z0 j).im|)+1
 have hzU:∀ j:Fin g,|(z0 j).im| < M:=fun j =>lt_add_of_le_of_pos (gy (f:=fun i => |(z0 i).im|) (dx j))
  zero_lt_one
 have hMp:0 < M:=lt_of_le_of_lt (abs_nonneg _) (hzU k)
 let U:Set (Fin g→ℂ):=⋂ j:Fin g,{w | |(w j).im| < M}
 have hUo:IsOpen U:=isOpen_iInter_of_finite fun j =>isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp (continuous_apply j)))
  continuous_const
 have hzUm:z0∈U:=Set.mem_iInter.2 hzU
 have hsc:ContinuousOn (fun w:Fin g→ℂ =>∑' n:Fin g→ℤ,2*(π:ℂ)*I*(n k:ℂ)*ak B w n) U:=by
  refine continuousOn_tsum (fun n=>by unfold ak;fun_prop)
   ((aE (g:=g) (mul_pos ec hc)
    (by positivity:0≤2*π*M) 1).mul_left
    (2*π)) fun n w hw => ?_
  rw[norm_mul,norm_mul,norm_mul,norm_mul,eI,dN,dL Real.pi_pos.le,eF,mul_one,fY,mul_assoc (2*π),aK]
  have hth:=bc hcq (fun j=>(Set.mem_iInter.1 hw j).le) n
  simp only[aK,pow_zero,one_mul] at hth
  have hn1 : |(n k:ℝ)| ≤ (1+∑ j:Fin g,|(n j:ℝ)|)^1:=by
   rw[pow_one];linarith [dS (f:=fun j:Fin g => |(n j:ℝ)|)
    (fun _ _=>abs_nonneg _) (dx k)]
  exact mul_le_mul_of_nonneg_left
   (mul_le_mul hn1 hth (norm_nonneg _) (by positivity))
   (by positivity)
 exact((hsc z0 hzUm).continuousAt (hUo.mem_nhds hzUm)).congr
  (Eventually.of_forall fun w=>((aA hS w k).deriv).symm)
lemma cs (P:Polynomial ℝ) (r:ℝ) :
 (P.map (algebraMap ℝ ℂ)).eval (r:ℂ)=(((P.eval r:ℝ):ℂ)):=by
 induction P using i8 with
 | add p q hp hq=>simp[Polynomial.map_add,hp,hq]
 | monomial k b=>simp[Polynomial.map_monomial]
lemma cx {g:ℕ} {x:Fin (2*g)→ℝ}
 (hx:ad x) (hgp:0<g) {P:Polynomial ℝ}
 (hPd:P=0∨P.natDegree≤g - 1)
 (hPer:∀ m:Fin g,(-1:ℝ)^(g - m.1+1) *(∫ φ in (0:ℝ)..Real.pi,P.eval (dd x m φ)/dh x m φ)=0) :
 P=0:=by
 let v:Fin g→ℝ:=fun j=>P.coeff j.1
 have hPv:∀ r:ℝ,P.eval r=∑ j:Fin g,v j*r^j.1:=fun r=>by
  rcases hPd with rfl | hle
  · simp[v]
  · rw[iO (lt_of_le_of_lt hle (Nat.sub_lt hgp zero_lt_one)),← Fin.sum_univ_eq_sum_range]
 have hmv:eS (dj x) v=0:=by
  ext m
  have h0:=hPer m
  have hop:Continuous (dd x m):=by unfold dd;fun_prop
  have how:=(aH hx m).1
  have howp:=(aH hx m).2
  have hsum:(∫ φ in (0:ℝ)..Real.pi,P.eval (dd x m φ)/dh x m φ) =∑ j:Fin g,v j *(∫ φ in (0:ℝ)..Real.pi,(dd x m φ)^j.1/dh x m φ):=by
   simp_rw [hPv,fF]
   rw[e8 fun j _ =>((continuous_const.mul (hop.pow j.1)).div how
    fun φ=>(howp φ).ne').intervalIntegrable (μ:=volume) 0 π]
   refine dE rfl fun j _ => ?_
   simp_rw [mul_div_assoc];exact dB _ _
  rw[hsum,dP] at h0
  change ∑ j:Fin g,dj x m j*v j=0
  have h2:(∑ j:Fin g,dj x m j*v j) =2*((-1:ℝ)^(g - m.1+1)*∑ j:Fin g,v j *(∫ φ in (0:ℝ)..Real.pi,(dd x m φ)^j.1/dh x m φ)):=by
   rw[dP,dP];refine dE rfl fun j _ => ?_
   simp only[dj,dY];ring
  rw[← dP] at h0;rw[h2,h0,mul_zero]
 have hv0:v=0:=by
  rcases (bA hx).exists_left_inv with ⟨M,hM⟩
  calc v=eS (1:Matrix (Fin g) (Fin g) ℝ) v:=(g7 v).symm
   _ = eS M (eS (dj x) v):=by
    rw[← hM,f1]
   _ = 0:=by rw[hmv,gY]
 rcases hPd with rfl | hle
 · rfl
 · ext k
   by_cases hkg : k < g
   · simpa[v] using congrFun hv0 ⟨k,hkg⟩
   · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
end Stage3
section Stage4
open Complex Real Filter Topology MeasureTheory intervalIntegral Polynomial
lemma cH {Φ:ℂ→ℂ} {g:ℝ→ℝ} {a b:ℝ} (hab:a≤b)
 (hloc:∀ r∈d3 a b,∃ (δ:ℝ) (G:ℂ→ℂ),0<δ ∧ContinuousOn G (dA (r:ℂ) δ) ∧(∀ z∈dA (r:ℂ) δ,0<z.im→Φ z=G z) ∧(∀ u:ℝ,(u:ℂ)∈dA (r:ℂ) δ→(G (u:ℂ)).im=g u)) :
 ContinuousOn g (d3 a b) ∧Tendsto (fun n:ℕ =>∫ r in a..b,(Φ ((r:ℂ)+I*(((1/((n:ℝ)+1)):ℝ):ℂ))).im)
  atTop (𝓝 (∫ r in a..b,g r)):=by
 choose δ0 Gf hδ0 hGc₀ hGΦ0 hGg0 using fun r:d3 a b=>hloc r.1 r.2
 let δf:d3 a b→ℝ:=fun i=>δ0 i/3
 have hδp:∀ i,0<δf i:=fun i=>by dsimp[δf];linarith [hδ0 i]
 have hsub:∀ i,gw (i.1:ℂ) (2*δf i)⊆dA (i.1:ℂ) (δ0 i):=fun i=>Metric.closedBall_subset_ball (by dsimp[δf];linarith [hδ0 i])
 have h2cb:∀ (i:d3 a b) {r ε:ℝ},|r - i.1| < δf i→0≤ε→ε≤δf i →(r:ℂ)+I*(ε:ℂ)∈gw (i.1:ℂ) (2*δf i):=fun i {r ε} hr h0 h1=>by
  rw[ii,dist_eq_norm,
   show (r:ℂ)+I*(ε:ℂ) - i.1=((r - i.1:ℝ):ℂ)+I*(ε:ℂ) by push_cast;ring]
  refine(norm_add_le _ _).trans ?_
  simp only[norm_real,dF,norm_mul,norm_I,one_mul,abs_of_nonneg h0];linarith
 have hcg:ContinuousOn g (d3 a b):=fun r hr=>by
  let i:d3 a b:=⟨r,hr⟩
  refine((continuous_im.continuousAt.comp (((hGc₀ i).continuousAt
   (dH _ (hδ0 i))).comp continuous_ofReal.continuousAt)).congr
   (Eventually.mono (dH r (hδ0 i)) fun u hu=>hGg0 i u ?_)).continuousWithinAt
  have hu' : |u - r| < δ0 i:=by simpa[d7,eH] using hu
  rwa[d7,dist_eq_norm,← ofReal_sub,norm_real,dF]
 obtain⟨F,hFcov⟩:=isCompact_Icc.elim_finite_subcover
  (fun i:d3 a b=>dA i.1 (δf i)) (fun _=>el)
  fun r hr=>Set.mem_iUnion.2 ⟨⟨r,hr⟩,dG (hδp ⟨r,hr⟩)⟩
 have hpk:∀ r∈d3 a b,∃ i∈F,|r - i.1| < δf i:=fun r hr=>by
  simpa only[Set.mem_iUnion,d7,eH,exists_prop] using hFcov hr
 have hFn:F.Nonempty:=let ⟨i,hi,_⟩:=hpk a ⟨le_rfl,hab⟩;⟨i,hi⟩
 let d₀:=F.inf' hFn δf
 have hd₀:0<d₀:=(gg hFn).2 fun i _=>hδp i
 have hcε:∀ {ε:ℝ},0<ε→ε<d₀ →ContinuousOn (fun r:ℝ=>(Φ ((r:ℂ)+I*(ε:ℂ))).im) (d3 a b):=fun {ε} hε hεd r hr=>by
  obtain⟨i,hi,hri⟩:=hpk r hr
  have hed:ε<δf i:=hεd.trans_le (gz δf hi)
  have hca:ContinuousAt (fun u:ℝ=>(Gf i ((u:ℂ)+I*(ε:ℂ))).im) r :=continuous_im.continuousAt.comp (ContinuousAt.comp (g:=Gf i) ((hGc₀ i).continuousAt
   (Metric.isOpen_ball.mem_nhds (hsub i (h2cb i hri hε.le hed.le)))) (by fun_prop))
  exact(hca.congr (Eventually.mono (dH r (sub_pos.2 hri))
   fun u (hu:dist u r<δf i - |r - i.1|)=>(congrArg eP (hGΦ0 i _ (hsub i
    (h2cb i (by rw[eH] at hu;linarith [abs_sub_le u r i.1]) hε.le hed.le))
    (by simp[hε]))).symm)).continuousWithinAt
 refine⟨hcg,Metric.tendsto_atTop.2 fun ρ hρ => ?_⟩
 let ρ':=ρ/(b - a+1)
 have hρ':0<ρ':=div_pos hρ (by linarith)
 choose ηf hηp hηb using fun i:d3 a b=>Metric.uniformContinuousOn_iff.1
  ((isCompact_closedBall (i.1:ℂ) (2*δf i)).uniformContinuousOn_of_continuous
   ((hGc₀ i).mono (hsub i))) ρ' hρ'
 let η:=min d₀ (F.inf' hFn ηf)
 have hη:0<η:=lt_min hd₀ ((gg hFn).2 fun i _=>hηp i)
 obtain⟨N,hN⟩:=exists_nat_gt (1/η)
 refine⟨N,fun n hn => ?_⟩
 set ε:ℝ:=1/((n:ℝ)+1)
 have hε:0<ε:=by positivity
 have hεη:ε<η:=(one_div_lt (by positivity) hη).2
  (hN.trans_le (by exact_mod_cast i9 hn))
 rw[eH,← et
  ((hcε hε (hεη.trans_le (min_le_left _ _))).intervalIntegrable_of_Icc hab)
  (hcg.intervalIntegrable_of_Icc hab)]
 have hb:=dz (a:=a) (b:=b) (C:=ρ')
  fun r hr=>by
   rw[ev hab] at hr;obtain⟨i,hi,hri⟩:=hpk r ⟨hr.1.le,hr.2⟩
   have hz:=h2cb i hri hε.le ((hεη.le.trans (min_le_left _ _)).trans (gz δf hi))
   have hw:(r:ℂ)∈gw (i.1:ℂ) (2*δf i):=by
    simpa using h2cb i hri le_rfl (hδp i).le
   change ‖(Φ ((r:ℂ)+I*(ε:ℂ))).im - g r‖≤ρ'
   rw[dF,show (Φ ((r:ℂ)+I*(ε:ℂ))).im - g r =(Gf i ((r:ℂ)+I*(ε:ℂ)) - Gf i (r:ℂ)).im by
    rw[hGΦ0 i _ (hsub i hz) (by simp[hε]),← hGg0 i r (hsub i hw),← gZ]]
   refine(abs_im_le_norm _).trans ?_;rw[← dist_eq_norm];refine le_of_lt (hηb i _ hz _ hw ?_)
   rw[dist_eq_norm,add_sub_cancel_left,norm_mul,norm_I,one_mul,norm_real,dF,abs_of_pos hε]
   exact hεη.trans_le ((min_le_right _ _).trans (gz ηf hi))
 rw[dF,abs_of_nonneg (sub_nonneg.2 hab)] at hb
 have hba:0≤b - a:=sub_nonneg.2 hab
 have hbp:0<b - a+1:=by linarith
 exact hb.trans_lt (by dsimp only[ρ'];rw[div_mul_eq_mul_div,div_lt_iff₀ hbp];nlinarith)
lemma cn:∀ (N:ℕ) (p:Fin (N+1)→ℝ) (L R η:ℝ)
 (f:ℝ→ℝ),StrictMono p→0<η→L≤p 0 - η→p (eA N)+η≤R →
 (∀ j:Fin N,p j.castSucc+η≤p j.succ - η)→ContinuousOn f (d3 L R) →
 (∫ r in L..R,f r)=(∫ r in L..(p 0 - η),f r) +(∑ j:Fin (N+1),∫ r in (p j - η)..(p j+η),f r) +(∑ j:Fin N,∫ r in (p j.castSucc+η)..(p j.succ - η),f r) +(∫ r in (p (eA N)+η)..R,f r)
 | 0,p,L,R,η,f,_,hη,hL,hR,_,hf=>by
  have hi:∀ u v,L≤u→u≤v→v≤R→IntervalIntegrable f volume u v :=fun u v hu huv hv=>(hf.mono (gj hu hv)).intervalIntegrable_of_Icc huv
  have h0:(eA 0:Fin 1)=0:=rfl
  have hR0:p 0+η≤R:=by simpa[h0] using hR
  rw[Fin.sum_univ_one,Fin.sum_univ_zero,add_zero,h0,dy (hi L (p 0 - η) le_rfl hL (by linarith))
   (hi (p 0 - η) (p 0+η) hL (by linarith) hR0),
   dy (hi L (p 0+η) le_rfl (by linarith) hR0)
    (hi (p 0+η) R (by linarith) hR0 le_rfl)]
 | N+1,p,L,R,η,f,hp,hη,hL,hR,hgap,hf=>by
  have hi:∀ {u v},L≤u→u≤v→v≤R→IntervalIntegrable f volume u v :=fun hu huv hv=>(hf.mono (gj hu hv)).intervalIntegrable_of_Icc huv
  have hM1:=hgap (eA N)
  have hsl:(eA N).succ=eA (N+1):=rfl
  rw[hsl] at hM1
  have hLM:L≤p (eA (N+1)) - η:=by
   linarith [hp.monotone (h9 (eA N).castSucc)]
  have hMR:p (eA (N+1)) - η≤R:=by linarith
  rw[← dy (hi le_rfl hLM hMR) (hi hLM hMR le_rfl),cn N (fun j=>p j.castSucc) L _ η f
   (fun _ _ h=>hp (Fin.castSucc_lt_castSucc_iff.2 h)) hη hL hM1 (fun j=>hgap j.castSucc)
   (hf.mono (gj le_rfl hMR)),
   ← dy (hi hLM (by linarith) hR)
    (hi (by linarith) hR le_rfl),
   iG (f:=fun j:Fin (N+2)=>∫ r in (p j - η)..(p j+η),f r),
   iG (f:=fun j:Fin (N+1)=>∫ r in (p j.castSucc+η)..(p j.succ - η),f r)]
  simp only[Fin.castSucc_zero,Fin.castSucc_succ,hsl];ring
lemma cI {N:ℕ} {Φ:ℂ→ℂ} {p res:Fin (N+1)→ℝ}
 {g:ℝ→ℝ} {J:Fin N→ℝ} (hp:StrictMono p)
 (hd:∀ z:ℂ,0<z.im→DifferentiableAt ℂ Φ z)
 (hinf:∃ Rinf Cinf:ℝ,1≤Rinf∧0<Cinf∧∀ z:ℂ,0<z.im→Rinf≤‖z‖ →‖Φ z‖≤Cinf*‖z‖^(-(3/2:ℝ)))
 (hres:∃ η0 C₀:ℝ,0<η0∧0<C₀∧∀ (j:Fin (N+1)) (z:ℂ),0<z.im →‖z - (p j:ℂ)‖≤η0 →‖Φ z - (res j:ℂ)/(z - (p j:ℂ))‖≤C₀*‖z - (p j:ℂ)‖^(-(1/2:ℝ)))
 (hseg:∀ a b:ℝ,a≤b→(∀ j:Fin (N+1),p j∉d3 a b) →Tendsto (fun n:ℕ =>∫ r in a..b,(Φ ((r:ℂ)+I*(((1/((n:ℝ)+1)):ℝ):ℂ))).im)
  atTop (𝓝 (∫ r in a..b,g r)))
 (hout:∀ r:ℝ,r<p 0∨p (eA N)<r→g r=0)
 (hmid:∀ j:Fin N,Tendsto (fun η:ℝ=>∫ r in (p j.castSucc+η)..(p j.succ - η),g r)
  (𝓝[>] 0) (𝓝 (J j))) :
 (∑ j:Fin (N+1),-π*res j)+(∑ j:Fin N,J j)=0:=by
 obtain⟨Rinf,Cinf,hRinf,hCinf,hΦinf⟩:=hinf
 obtain⟨η0,C₀,hη₀,hC₀,hΦres⟩:=hres
 have hrect:∀ {R ε:ℝ},Rinf≤R→0<ε→ε<R → |∫ r in (-R)..R,(Φ ((r:ℂ)+I*(ε:ℂ))).im| ≤ 6*Cinf*R^(-(1/2:ℝ)):=fun {R ε} hR hε hεR=>by
  have hRp:0 < R:=lt_of_lt_of_le zero_lt_one (hRinf.trans hR)
  let M:=Cinf*R^(-(3/2:ℝ))
  have hpt:∀ z:ℂ,0<z.im→R≤‖z‖→‖Φ z‖≤M:=fun z hz hzn =>(hΦinf z hz (hR.trans hzn)).trans (mul_le_mul_of_nonneg_left
   (dZ hRp hzn (by norm_num)) hCinf.le)
  have hc:=bZ (f:=Φ) (x₁ := -R) (x₂:=R) hε hεR.le hd
  have hi:IntervalIntegrable (fun r:ℝ=>Φ ((r:ℂ)+I*(ε:ℂ))) volume (-R) R :=(Continuous.intervalIntegrable (continuous_iff_continuousAt.2 fun r =>(hd _ (by simp[hε])).continuousAt.comp (by fun_prop)) _ _)
  have htop:‖∫ r in (-R)..R,Φ ((r:ℂ)+I*(R:ℂ))‖≤M*(2*R):=by
   simpa[sub_neg_eq_add,← two_mul,abs_of_pos (mul_pos two_pos hRp)] using
    dz (a := -R) (b:=R) (C:=M)
     fun r _=>hpt _ (by simp[hRp]) (by simpa[abs_of_pos hRp] using abs_im_le_norm ((r:ℂ)+I*(R:ℂ)))
  have hsd:∀ s:ℝ,|s| = R→‖∫ t in ε..R,Φ ((s:ℂ)+I*(t:ℂ))‖≤M*(2*R):=fun s hs=>(dz (C:=M) fun t ht=>by
   rw[ev hεR.le] at ht
   exact hpt _ (by simp[lt_trans hε ht.1])
    (by simpa[hs] using abs_re_le_norm ((s:ℂ)+I*(t:ℂ)))).trans
   (by rw[abs_of_pos (sub_pos.2 hεR)];exact mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  rw[show (∫ r in (-R)..R,(Φ ((r:ℂ)+I*(ε:ℂ))).im) =(∫ r in (-R)..R,Φ ((r:ℂ)+I*(ε:ℂ))).im by
   simpa using gx Complex.imCLM hi]
  refine(abs_im_le_norm _).trans ?_
  rw[show (∫ r in (-R)..R,Φ ((r:ℂ)+I*(ε:ℂ))) =(∫ r in (-R)..R,Φ ((r:ℂ)+I*(R:ℂ))) -
   I*(∫ t in ε..R,Φ ((R:ℂ)+I*(t:ℂ))) +
   I*(∫ t in ε..R,Φ (((-R:ℝ):ℂ)+I*(t:ℂ))) by linear_combination hc]
  have hn1:=norm_add_le ((∫ r in (-R)..R,Φ ((r:ℂ)+I*(R:ℂ))) -
   I*∫ t in ε..R,Φ ((R:ℂ)+I*(t:ℂ)))
   (I*∫ t in ε..R,Φ (((-R:ℝ):ℂ)+I*(t:ℂ)))
  have hn2:=norm_sub_le (∫ r in (-R)..R,Φ ((r:ℂ)+I*(R:ℂ)))
   (I*∫ t in ε..R,Φ ((R:ℂ)+I*(t:ℂ)))
  simp only[norm_mul,norm_I,one_mul] at hn1 hn2
  have hsr:=hsd R (abs_of_pos hRp);have hsl:=hsd (-R) (by simp[abs_of_pos hRp])
  have hrp:R^(-(3/2:ℝ))*R=R^(-(1/2:ℝ)):=by
   rw[← Real.rpow_add_one hRp.ne'];norm_num
  exact(show _ ≤ 3*(M*(2*R)) by linarith).trans_eq (by dsimp[M];rw[← hrp];ring)
 have hwing:∀ {f:ℝ→ℝ} {ε η:ℝ},0<ε→ε<η→Continuous f →(∀ u∈d3 ε η,|f u| ≤ C₀*u^(-(1/2:ℝ))) → |∫ u in ε..η,f u| ≤ 2*C₀ * √η:=fun {f ε η} hε hεη hfc hfb=>by
  have hgi:IntervalIntegrable (fun u:ℝ=>C₀*u^(-(1/2:ℝ))) volume ε η :=(continuousOn_const.mul (continuousOn_id.rpow_const fun u hu =>Or.inl (lt_of_lt_of_le hε (by rw[ew hεη.le] at hu;exact hu.1)).ne')).intervalIntegrable
  have h1:=(intervalIntegral.norm_integral_le_integral_norm hεη.le).trans
   (hD hεη.le (hfc.norm.intervalIntegrable _ _) hgi
    fun u hu=>by simpa only[dF] using hfb u hu)
  have h2:(∫ u in ε..η,C₀*u^(-(1/2:ℝ)))=2*C₀ * √η - 2*C₀ * √ε :=eg (f:=fun u=>2*C₀ * √u) (fun u hu=>by
   rw[ew hεη.le] at hu;have hup:0 < u:=lt_of_lt_of_le hε (show ε≤u from hu.1)
   refine(((hasDerivAt_sqrt hup.ne').const_mul (2*C₀))).congr_deriv ?_
   rw[f0 hup.le,← d9]
   field_simp [(Real.sqrt_pos.2 hup).ne']) hgi
  rw[dF,h2] at h1
  exact h1.trans (sub_le_self _ (by positivity))
 have hcol:∀ (j:Fin (N+1)) {η ε:ℝ},0<ε→ε<η→2*η≤η0 → |(∫ r in (p j - η)..(p j+η),(Φ ((r:ℂ)+I*(ε:ℂ))).im) -
  (-2*res j*ej (η/ε))| ≤ 6*C₀ * √η:=fun j {η ε} hε hεη hη0=>by
  have hcm:(∫ r in (p j - η)..(p j+η),((res j:ℂ)/((r:ℂ)+I*(ε:ℂ) - (p j:ℂ))).im) = -2*res j*ej (η/ε):=by
   have heq:∀ r:ℝ,((res j:ℂ)/((r:ℂ)+I*(ε:ℂ) - (p j:ℂ))).im =res j*(((r - p j:ℝ):ℂ)+I*(ε:ℂ))⁻¹.im:=fun r=>by
    rw[div_eq_mul_inv,show (r:ℂ)+I*(ε:ℂ) - p j =
     ((r - p j:ℝ):ℂ)+I*(ε:ℂ) by push_cast;ring,mul_im,ofReal_re,ofReal_im,
     zero_mul,add_zero]
   have hi:IntervalIntegrable (fun u:ℝ=>((u:ℂ)+I*(ε:ℂ))⁻¹) volume (-η) η :=(Continuous.inv₀ (by fun_prop) fun u h=>by
    simpa[hε.ne'] using congrArg eP h).intervalIntegrable _ _
   have him:(∫ u in (-η)..η,((u:ℂ)+I*(ε:ℂ))⁻¹.im) =(∫ u in (-η)..η,((u:ℂ)+I*(ε:ℂ))⁻¹).im:=by
    simpa using gx Complex.imCLM hi
   simp_rw [heq,dB,eZ (fun u:ℝ=>((u:ℂ)+I*(ε:ℂ))⁻¹.im) (p j),
    add_sub_cancel_left,show p j - η - p j = -η by ring]
   rw[him,bM hε.ne',neg_div,fX];ring
  let e:ℝ→ℝ:=fun r =>(Φ ((r:ℂ)+I*(ε:ℂ)) - (res j:ℂ)/((r:ℂ)+I*(ε:ℂ) - (p j:ℂ))).im
  have hc1:Continuous fun r:ℝ=>(Φ ((r:ℂ)+I*(ε:ℂ))).im :=continuous_im.comp (continuous_iff_continuousAt.2 fun r =>(hd _ (by simp[hε])).continuousAt.comp (by fun_prop))
  have hc2:Continuous fun r:ℝ=>((res j:ℂ)/((r:ℂ)+I*(ε:ℂ) - (p j:ℂ))).im :=continuous_im.comp (continuous_const.div (by fun_prop) fun r h=>by
   simpa[hε.ne'] using congrArg eP h)
  have hce:Continuous e:=hc1.sub hc2
  have hpt:∀ {r:ℝ},|r - p j| ≤ η → |e r| ≤ C₀*(max |r - p j| ε)^(-(1/2:ℝ)):=fun {r} hr=>by
   have hzw:(r:ℂ)+I*(ε:ℂ) - p j=((r - p j:ℝ):ℂ)+I*(ε:ℂ):=by
    push_cast;ring
   refine(abs_im_le_norm _).trans ((hΦres j _ (by simp[hε]) ?_).trans
    (mul_le_mul_of_nonneg_left (dZ
     (lt_of_lt_of_le hε (le_max_right _ _)) (max_le
      (by simpa[hzw] using abs_re_le_norm ((r:ℂ)+I*(ε:ℂ) - p j))
      (by simpa[hzw,abs_of_pos hε] using abs_im_le_norm ((r:ℂ)+I*(ε:ℂ) - p j)))
     (by norm_num)) hC₀.le))
   rw[hzw];refine(norm_add_le _ _).trans ?_
   simp only[norm_real,dF,norm_mul,norm_I,one_mul,abs_of_pos hε];linarith
  rw[← hcm,← et (hc1.intervalIntegrable _ _)
   (hc2.intervalIntegrable _ _)];change |∫ r in (p j - η)..(p j+η),e r| ≤ _
  rw[← dy
   (hce.intervalIntegrable (p j - η) (p j+ε)) (hce.intervalIntegrable (p j+ε) (p j+η)),
   ← dy
    (hce.intervalIntegrable (p j - η) (p j - ε)) (hce.intervalIntegrable (p j - ε) (p j+ε))]
  have hm : |∫ r in (p j - ε)..(p j+ε),e r| ≤ 2*C₀ * √η:=by
   have hb:=dz (a:=p j - ε) (b:=p j+ε)
    (f:=e) (C:=C₀*ε^(-(1/2:ℝ))) fun r hr=>by
     rw[ev (by linarith)] at hr;rw[dF]
     exact(hpt (abs_le.2 ⟨by linarith [hr.1],by linarith [hr.2]⟩)).trans
      (mul_le_mul_of_nonneg_left
       (dZ hε (le_max_right _ _) (by norm_num)) hC₀.le)
   rw[dF,show |p j+ε - (p j - ε)| = 2*ε by
    rw[show p j+ε - (p j - ε)=2*ε by ring,abs_of_pos (by linarith)]] at hb
   have he1:C₀*ε^(-(1/2:ℝ))*(2*ε)=2*C₀ * √ε:=by
    rw[show C₀*ε^(-(1/2:ℝ))*(2*ε)=2*C₀*(ε^(-(1/2:ℝ))*ε) by ring,← Real.rpow_add_one hε.ne',d9];norm_num
   exact(hb.trans_eq he1).trans (mul_le_mul_of_nonneg_left (d5 hεη.le) (by positivity))
  have hr : |∫ r in (p j+ε)..(p j+η),e r| ≤ 2*C₀ * √η:=by
   simpa[intervalIntegral.integral_comp_add_left e (p j)] using
    hwing hε hεη (hce.comp (continuous_const.add continuous_id)) fun u hu=>by
     have ha : |p j+u - p j| = u:=by simp[abs_of_pos (lt_of_lt_of_le hε hu.1)]
     have h:=hpt (r:=p j+u) (by rw[ha];exact hu.2);rwa[ha,max_eq_left hu.1] at h
  have hl : |∫ r in (p j - η)..(p j - ε),e r| ≤ 2*C₀ * √η:=by
   simpa[fM e (p j)] using
    hwing hε hεη (hce.comp (continuous_const.sub continuous_id)) fun u hu=>by
     have ha : |p j - u - p j| = u:=by simp[abs_of_pos (lt_of_lt_of_le hε hu.1)]
     have h:=hpt (r:=p j - u) (by rw[ha];exact hu.2);rwa[ha,max_eq_left hu.1] at h
  linarith [abs_add_le (∫ r in (p j - η)..(p j - ε),e r) (∫ r in (p j - ε)..(p j+ε),e r),abs_add_le ((∫ r in (p j - η)..(p j - ε),e r)+∫ r in (p j - ε)..(p j+ε),e r)
   (∫ r in (p j+ε)..(p j+η),e r)]
 obtain⟨η1,hη₁,hη10,hgap⟩:∃ η1>0,η1≤η0/2 ∧∀ j:Fin N,2*η1<p j.succ - p j.castSucc:=by
  rcases gl N with rfl | hNp
  · exact⟨η0/2,half_pos hη₀,le_rfl,fun j=>Fin.elim0 j⟩
  · have hne:(dO:Finset (Fin N)).Nonempty:=⟨⟨0,hNp⟩,dx _⟩
    let gf:Fin N→ℝ:=fun j=>(p j.succ - p j.castSucc)/3
    refine⟨min (η0/2) (Finset.univ.inf' hne gf),lt_min (half_pos hη₀)
     ((gg hne).2 fun j _=>div_pos (sub_pos.2 (hp eQ))
      (by norm_num)),min_le_left _ _,fun j => ?_⟩
    have h1:gf j=(p j.succ - p j.castSucc)/3:=rfl
    have h2:=(min_le_right (η0/2) (Finset.univ.inf' hne gf)).trans (gz gf (dx j))
    rw[h1] at h2;linarith [hp (eQ (i:=j))]
 refine abs_eq_zero.1 (le_antisymm ?_ (abs_nonneg _))
 refine le_of_tendsto_of_tendsto tendsto_const_nhds
  (by simpa using (tendsto_rpow_neg_atTop (by norm_num:(0:ℝ)<1/2)).const_mul (6*Cinf))
  (eventually_atTop.2 ⟨max Rinf (max (-p 0+η1+1) (p (eA N)+η1+1)),fun R hR => ?_⟩)
 have hR1:Rinf≤R:=(le_max_left _ _).trans hR
 have hR2:=(le_max_right _ _).trans hR
 have hs0:Tendsto Real.sqrt (𝓝[>] (0:ℝ)) (𝓝 0):=by
  simpa using (Real.continuous_sqrt.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
 refine le_of_tendsto_of_tendsto
  ((tendsto_const_nhds.add (tendsto_finsetSum dO fun j _=>hmid j)).abs)
  (by simpa[mul_assoc] using tendsto_const_nhds.add (hs0.const_mul (((N:ℝ)+1)*(6*C₀))))
  (Eventually.mono (Ioo_mem_nhdsGT hη₁) fun η ⟨hηp,hηlt⟩=> ?_)
 have hL : -R≤p 0 - η:=by linarith [(le_max_left _ _).trans hR2]
 have hRr:p (eA N)+η≤R:=by linarith [(le_max_right _ _).trans hR2]
 let εn:ℕ→ℝ:=fun n=>1/((n:ℝ)+1)
 let fn:ℕ→ℝ→ℝ:=fun n r=>(Φ ((r:ℂ)+I*(εn n:ℂ))).im
 have h1:Tendsto (fun n=>∫ r in (-R)..(p 0 - η),fn n r) atTop (𝓝 0):=((dD fun r hr=>hout r (Or.inl
  (by rw[ew hL] at hr;linarith [hr.2]))).trans fA) ▸
  hseg (-R) (p 0 - η) hL fun j hj=>by linarith [hj.2,hp.monotone (h9 j)]
 have h4:Tendsto (fun n=>∫ r in (p (eA N)+η)..R,fn n r) atTop (𝓝 0):=((dD fun r hr=>hout r (Or.inr
  (by rw[ew hRr] at hr;linarith [hr.1]))).trans fA) ▸
  hseg (p (eA N)+η) R hRr fun j hj=>by linarith [hj.1,hp.monotone (gG j)]
 have h2:Tendsto (fun n=>∑ j:Fin (N+1),-2*res j*ej (η/εn n)) atTop
  (𝓝 (∑ j:Fin (N+1),-π*res j)):=tendsto_finsetSum _ fun j _=>by
  have hl:Tendsto (fun n:ℕ=>η/εn n) atTop atTop:=by
   simpa[εn] using (tendsto_atTop_add_const_right _ (1:ℝ)
    tendsto_natCast_atTop_atTop).const_mul_atTop hηp
  exact(show -2*res j*(π/2) = -π*res j by ring) ▸
   (((tendsto_nhdsWithin_iff.1 Real.tendsto_arctan_atTop).1.comp hl).const_mul (-2*res j))
 have h3:=tendsto_finsetSum (dO:Finset (Fin N)) fun i _ =>hseg (p i.castSucc+η) (p i.succ - η) (by linarith [hgap i]) fun j hj=>by
  rcases le_or_gt j i.castSucc with h | h
  · linarith [hj.1,hp.monotone h]
  · linarith [hj.2,hp.monotone (show i.succ≤j from Fin.le_def.2 (eO h))]
 let Kn:ℕ→ℝ:=fun n=>(∫ r in (-R)..(p 0 - η),fn n r) +(∑ j,-2*res j*ej (η/εn n)) +(∑ j:Fin N,∫ r in (p j.castSucc+η)..(p j.succ - η),fn n r) +(∫ r in (p (eA N)+η)..R,fn n r)
 have hKt:=(((h1.add h2).add h3).add h4).abs;rw[zero_add,add_zero] at hKt
 refine le_of_tendsto hKt (eventually_atTop.2 ?_)
 obtain⟨M,hM⟩:=exists_nat_gt (max (1/η) (1/R))
 refine⟨M,fun n hn => ?_⟩
 have hRp:0 < R:=lt_of_lt_of_le zero_lt_one (hRinf.trans hR1)
 have hεp:0<εn n:=by dsimp[εn];positivity
 have hεη:εn n<η:=(one_div_lt (by positivity) hηp).2
  (((le_max_left _ _).trans_lt hM).trans_le (by exact_mod_cast i9 hn))
 have hεR:εn n < R:=(one_div_lt (by positivity) hRp).2
  (((le_max_right _ _).trans_lt hM).trans_le (by exact_mod_cast i9 hn))
 have hsp:=cn N p (-R) R η (fn n) hp hηp hL hRr
  (fun j=>by linarith [hgap j]) fun r _=>(continuous_im.continuousAt.comp
   ((hd _ (by simp[hεp])).continuousAt.comp (by fun_prop))).continuousWithinAt
 have hsb : |∑ j:Fin (N+1),((∫ r in (p j - η)..(p j+η),fn n r) -
  (-2*res j*ej (η/εn n)))| ≤ ((N:ℝ)+1)*(6*C₀ * √η):=
  (g3 _ _).trans ((eh fun j _ =>hcol j hεp hεη (by linarith)).trans (by simp[gK,Nat.cast_add]))
 change |Kn n| ≤ _;rw[show Kn n=(∫ r in (-R)..R,fn n r) -
  ∑ j,((∫ r in (p j - η)..(p j+η),fn n r) - (-2*res j*ej (η/εn n))) by
   dsimp only[Kn];rw[hsp,eG];ring]
 linarith [abs_sub (∫ r in (-R)..R,fn n r) (∑ j,((∫ r in (p j - η)..(p j+η),fn n r) -
  (-2*res j*ej (η/εn n)))),hrect hR1 hεp hεR,hsb]
lemma bm {g:ℕ} {S:Matrix (Fin g) (Fin g) ℝ}
 (hS:ai S) (k:Fin g) {f:ℂ→Fin g→ℂ} {z0:ℂ} {U:Set ℂ}
 (hUo:IsOpen U) (hz0:z0∈U)
 (hf:∀ i:Fin g,DifferentiableOn ℂ (fun z=>f z i) U) :
 DifferentiableAt ℂ (fun z=>deriv (fun w:ℂ =>
  de (ab S) (dK (f z) k w)) (f z k)) z0:=by
 let B:=ab S
 obtain⟨c,hc0,hc⟩:=aU hS
 have hfd:∀ i:Fin g,∀ z∈U,HasDerivAt (fun u=>f u i)
  (deriv (fun u=>f u i) z) z :=
  fun i z hz=>((hf i z hz).differentiableAt (hUo.mem_nhds hz)).hasDerivAt
 have hfdc:∀ i:Fin g,ContinuousAt (deriv (fun u=>f u i)) z0 :=fun i=>((hf i).deriv hUo).continuousOn.continuousAt (hUo.mem_nhds hz0)
 let K:ℝ:=1+∑ i:Fin g,‖deriv (fun u=>f u i) z0‖
 let M:ℝ:=1+∑ i:Fin g,|(f z0 i).im|
 have hev:∀ᶠ z in 𝓝 z0,z∈U∧(∀ i:Fin g,‖deriv (fun u=>f u i) z‖≤K) ∧(∀ i:Fin g,|(f z i).im| ≤ M):=by
  refine Filter.inter_mem (hUo.mem_nhds hz0) (Filter.inter_mem (eventually_all.2 fun i => ?_) (eventually_all.2 fun i => ?_))
  · refine((hfdc i).norm.eventually (gt_mem_nhds ?_)).mono fun _ h=>h.le
    linarith [dS (f:=fun j:Fin g=>‖deriv (fun u=>f u j) z0‖)
     (fun _ _=>norm_nonneg _) (dx i)]
  · have hca:ContinuousAt (fun u => |(f u i).im|) z0 :=continuous_abs.continuousAt.comp
     (continuous_im.continuousAt.comp (hfd i z0 hz0).continuousAt)
    refine(hca.eventually (gt_mem_nhds ?_)).mono fun _ h=>h.le
    linarith [dS (f:=fun j:Fin g => |(f z0 j).im|)
     (fun _ _=>abs_nonneg _) (dx i)]
 obtain⟨δ,hδ,hb⟩:=Metric.eventually_nhds_iff_ball.1 hev
 let a:(Fin g→ℤ)→ℂ:=fun n=>2*(π:ℂ)*I*(n k:ℂ)
 have kH:Summable fun n:Fin g→ℤ=>a n*ak B (f z0) n:=by
  refine Summable.of_norm_bounded ((aE (mul_pos pi_pos hc0)
   (by positivity:0≤2*π*M) 1).mul_left (2*π)) fun n => ?_
  have htn:=bc hc (fun j=>(hev.self_of_nhds.2.2 j)) n
  simp only[aK,pow_zero,one_mul,pow_one] at htn ⊢
  have han:‖a n‖=2*π * |(n k:ℝ)| := by
   dsimp[a];rw[norm_mul,norm_mul,norm_mul,eI,norm_real,dL pi_pos.le,norm_I,mul_one,← ofReal_intCast,norm_real,dF]
  have hnk : |(n k:ℝ)| ≤ 1+∑ j:Fin g,|(n j:ℝ)| := by
   linarith [dS (f:=fun j:Fin g => |(n j:ℝ)|)
    (fun _ _=>abs_nonneg _) (dx k)]
  rw[norm_mul,han,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hnk htn (norm_nonneg _) (by positivity))
   (by positivity)
 have kJ:HasDerivAt (fun z=>∑' n:Fin g→ℤ,a n*ak B (f z) n)
  (∑' n:Fin g→ℤ,a n*((2*(π:ℂ)*I *
   ∑ j:Fin g,(n j:ℂ)*deriv (fun u=>f u j) z0)*ak B (f z0) n)) z0:=by
  refine hasDerivAt_tsum_of_isPreconnected
   (g:=fun(n:Fin g→ℤ) z=>a n*ak B (f z) n)
   (g':=fun(n:Fin g→ℤ) z=>a n*((2*(π:ℂ)*I *∑ j:Fin g,(n j:ℂ)*deriv (fun u=>f u j) z)*ak B (f z) n))
   (t:=dA z0 δ)
   ((aE (mul_pos pi_pos hc0) (by positivity:0≤2*π*M) 2).mul_left
    (4*π^2*K))
   el (convex_ball z0 δ).isPreconnected
   (fun n z hz => ?_) (fun n z hz => ?_) (dG hδ) kH
   (dG hδ)
  · have hs:HasDerivAt (fun u=>∑ j:Fin g,(n j:ℂ)*f u j)
     (∑ j:Fin g,(n j:ℂ)*deriv (fun u=>f u j) z) z :=
     HasDerivAt.fun_sum fun j _=>(hfd j z (hb z hz).1).const_mul (n j:ℂ)
    have hl:HasDerivAt (fun u=>I*(π:ℂ) *((∑ j:Fin g,∑ l:Fin g,(n j:ℂ)*B j l*(n l:ℂ)) +2*∑ j:Fin g,(n j:ℂ)*f u j))
     (2*(π:ℂ)*I*∑ j:Fin g,(n j:ℂ)*deriv (fun u=>f u j) z) z :=
     (((hs.const_mul (2:ℂ)).const_add _).const_mul (I*(π:ℂ))).congr_deriv (by ring)
    exact(hl.cexp.const_mul (a n)).congr_deriv (by simp[ak,mul_comm])
  · obtain⟨_,hKz,hMz⟩:=hb z hz
    have han:‖a n‖=2*π * |(n k:ℝ)| := by
     dsimp[a];rw[norm_mul,norm_mul,norm_mul,eI,norm_real,dL pi_pos.le,norm_I,mul_one,← ofReal_intCast,norm_real,dF]
    have hsn:‖∑ j:Fin g,(n j:ℂ)*deriv (fun u=>f u j) z‖ ≤K*∑ j:Fin g,|(n j:ℝ)| := by
     refine(norm_sum_le _ _).trans ?_
     rw[dP]
     refine eh fun j _ => ?_
     rw[norm_mul,← ofReal_intCast,norm_real,dF,mul_comm K]
     exact mul_le_mul_of_nonneg_left (hKz j) (abs_nonneg _)
    have htn:=bc hc hMz n
    simp only[aK,pow_zero,one_mul] at htn
    have hnk : |(n k:ℝ)| ≤ 1+∑ j:Fin g,|(n j:ℝ)| := by
     linarith [dS (f:=fun j:Fin g => |(n j:ℝ)|)
      (fun _ _=>abs_nonneg _) (dx k)]
    have hns:∑ j:Fin g,|(n j:ℝ)| ≤ 1+∑ j:Fin g,|(n j:ℝ)| := by linarith
    have h2pi:‖(2:ℂ)*(π:ℂ)*I‖=2*π:=by
     rw[norm_mul,norm_mul,eI,norm_real,dL pi_pos.le,norm_I,mul_one]
    have hnm:‖a n*((2*(π:ℂ)*I *∑ j:Fin g,(n j:ℂ)*deriv (fun u=>f u j) z)*ak B (f z) n)‖ =2*π * |(n k:ℝ)| * (2*π*‖∑ j:Fin g,(n j:ℂ)*deriv (fun u=>f u j) z‖ *‖ak B (f z) n‖):=by
     rw[norm_mul,han,norm_mul,norm_mul (2*(π:ℂ)*I),h2pi]
    rw[hnm]
    have h1:2*π * |(n k:ℝ)| * (2*π*‖∑ j:Fin g,(n j:ℂ) *deriv (fun u=>f u j) z‖) ≤4*π^2*K*(1+∑ j:Fin g,|(n j:ℝ)|)^2:=by
     have hK0:0≤K:=by positivity
     have hp1 : |(n k:ℝ)| * (K*∑ j:Fin g,|(n j:ℝ)|) ≤K*(1+∑ j:Fin g,|(n j:ℝ)|)^2:=by
      have : |(n k:ℝ)| * (∑ j:Fin g,|(n j:ℝ)|) ≤(1+∑ j:Fin g,|(n j:ℝ)|)^2:=by
       rw[sq];exact mul_le_mul hnk hns (dW fun _ _=>abs_nonneg _)
        (by positivity)
      calc |(n k:ℝ)| * (K*∑ j:Fin g,|(n j:ℝ)|)
       = K*(|(n k:ℝ)| * ∑ j:Fin g,|(n j:ℝ)|):=by ring
       _ ≤ K * (1 + ∑ j:Fin g,|(n j:ℝ)|) ^ 2:=mul_le_mul_of_nonneg_left this hK0
     have hp2 : |(n k:ℝ)| * ‖∑ j:Fin g,(n j:ℂ)*deriv (fun u=>f u j) z‖ ≤ |(n k:ℝ)| * (K*∑ j:Fin g,|(n j:ℝ)|):=mul_le_mul_of_nonneg_left hsn (abs_nonneg _)
     have h4:0≤4*π^2:=by positivity
     calc 2*π * |(n k:ℝ)| *(2*π*‖∑ j:Fin g,(n j:ℂ)*deriv (fun u=>f u j) z‖)
      = 4*π^2*(|(n k:ℝ)| *‖∑ j:Fin g,(n j:ℂ)*deriv (fun u=>f u j) z‖):=by ring
      _ ≤ 4 * π ^ 2 * (K * (1 + ∑ j:Fin g,|(n j:ℝ)|) ^ 2):=mul_le_mul_of_nonneg_left (hp2.trans hp1) h4
      _ = 4 * π ^ 2 * K * (1 + ∑ j:Fin g,|(n j:ℝ)|) ^ 2:=by ring
    calc 2*π * |(n k:ℝ)| *(2*π*‖∑ j:Fin g,(n j:ℂ)*deriv (fun u=>f u j) z‖ *‖ak B (f z) n‖)
     = (2*π * |(n k:ℝ)| *(2*π*‖∑ j:Fin g,(n j:ℂ)*deriv (fun u=>f u j) z‖)) *‖ak B (f z) n‖:=by ring
     _ ≤ (4 * π ^ 2 * K * (1 + ∑ j:Fin g,|(n j:ℝ)|) ^ 2) *∏ j:Fin g,rexp (-(π*c)*(n j:ℝ)^2+2*π*M * |(n j:ℝ)|):=mul_le_mul h1 htn (norm_nonneg _) (by positivity)
     _ = 4 * π ^ 2 * K * aK (π * c) (2 * π * M) 2 n:=by
      simp only[aK,mul_assoc]
 exact(kJ.congr_of_eventuallyEq (Eventually.of_forall fun z =>(aA hS (f z) k).deriv)).differentiableAt
lemma aJ {g:ℕ} {S:Matrix (Fin g) (Fin g) ℝ}
 (hS:ai S) (k:Fin g) {f:ℂ→Fin g→ℂ} {z0:ℂ} {U:Set ℂ}
 (hUo:IsOpen U) (hz0:z0∈U)
 (hf:∀ i:Fin g,DifferentiableOn ℂ (fun z=>f z i) U)
 (hnz:de (ab S) (f z0)≠0) :
 DifferentiableAt ℂ (fun z=>df (ab S) (f z) k) z0 :=
 (bm hS k hUo hz0 hf).div
  (ay hS fun i =>((hf i z0 hz0).differentiableAt (hUo.mem_nhds hz0)).hasDerivAt).differentiableAt hnz
lemma c0 {z:ℂ} (hz:0<z.im) (r₀:ℝ) :
 ∃ w:ℂ,(r₀:ℂ)+w^2=z∧‖w‖=√‖z - (r₀:ℂ)‖∧0<w.re∧0<w.im:=by
 set u:ℂ:=z - (r₀:ℂ)
 have hui:0<u.im:=by simp[u,hz]
 have hun:u≠0:=fun h=>by simp[h] at hui
 let w:ℂ:=cexp ((1/2:ℂ)*ed u)
 have hw2:w^2=u:=by
  dsimp[w];rw[← fr,
   show (2:ℕ)*((1/2:ℂ)*ed u)=ed u by push_cast;ring,
   gb hun]
 have hwn:‖w‖=√‖u‖:=by
  dsimp[w];rw[i4]
  simp only[mul_re,one_div,inv_re,re_ofNat,normSq_ofNat,log_re,inv_im,im_ofNat,neg_zero,zero_div,zero_mul,sub_zero,d9,fL (norm_pos_iff.2 hun)]
  congr 1;ring
 have harg0:0<u.arg:=by
  have hnn:0≤u.arg:=Complex.arg_nonneg_iff.2 hui.le
  exact lt_of_le_of_ne hnn fun h=>by
   have := Complex.arg_eq_zero_iff.1 h.symm;linarith [this.2]
 have hargpi:u.arg<π:=lt_of_le_of_ne (iV u) fun h=>by
  rw[Complex.arg_eq_pi_iff] at h;linarith [h.2]
 have hre:0<w.re:=by
  dsimp[w];rw[iB]
  refine mul_pos (iv _) (fi ?_)
  have :((1/2:ℂ)*ed u).im=u.arg/2:=by
   simp[f3];ring
  rw[this];constructor <;> linarith [pi_pos]
 have him:0<w.im:=by
  dsimp[w];rw[Complex.exp_im]
  refine mul_pos (iv _) (dV ?_ ?_)
  all_goals
   have :((1/2:ℂ)*ed u).im=u.arg/2:=by simp[f3];ring
   rw[this];linarith [pi_pos]
 exact⟨w,by rw[hw2];dsimp[u];exact add_sub_cancel _ _,hwn,hre,him⟩
lemma cS (P:Polynomial ℂ) (d:ℕ) (hd:P=0∨P.natDegree≤d) :
 ∃ C:ℝ,0<C∧∀ z:ℂ,1≤‖z‖→‖P.eval z‖≤C*‖z‖^d:=by
 refine⟨1+∑ j∈ik (d+1),‖P.coeff j‖,by positivity,fun z hz => ?_⟩
 rcases hd with rfl | hd
 · simp
 · rw[iO (eC hd)]
   refine(norm_sum_le _ _).trans ?_
   calc ∑ j∈ik (d+1),‖P.coeff j*z^j‖
    ≤ ∑ j∈ik (d+1),‖P.coeff j‖*‖z‖^d:=eh fun j hj=>by rw[norm_mul,norm_pow];exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))) (norm_nonneg _)
    _ = (∑ j ∈ ik (d + 1),‖P.coeff j‖) * ‖z‖ ^ d:=(ez _ _ _).symm
    _ ≤ (1 + ∑ j ∈ ik (d + 1),‖P.coeff j‖) * ‖z‖ ^ d :=mul_le_mul_of_nonneg_right (by linarith) (by positivity)
lemma cQ {g:ℕ} (x:Fin (2*g)→ℝ) :
 ∃ R0 c:ℝ,1≤R0∧0<c∧∀ z:ℂ,R0≤‖z‖ →
  c*‖z‖^((g:ℝ)+1/2)≤‖aQ x z‖:=by
 let M:ℝ:=1+∑ s:Fin (2*g+1),|O x s|
 refine⟨2*M,((1/2:ℝ))^((g:ℝ)+1/2),by
  have :1≤M:=le_add_of_nonneg_right (dW fun _ _=>abs_nonneg _)
  linarith,by positivity,fun z hz => ?_⟩
 have hM1:1≤M:=le_add_of_nonneg_right (dW fun _ _=>abs_nonneg _)
 have hzp:0<‖z‖:=by linarith
 have hfac:∀ s:Fin (2*g+1),√(‖z‖/2)≤‖aP (O x s) z‖:=by
  intro s
  have hsb : |O x s| < M:=by
   linarith [dS (f:=fun i:Fin (2*g+1)=> |O x i|)
    (fun _ _=>abs_nonneg _) (dx s)]
  have hlo:‖z‖/2≤‖z - (O x s:ℂ)‖:=by
   have := norm_sub_norm_le z (O x s:ℂ)
   rw[norm_real,dF] at this;linarith
  rw[b7 fun h=>by
   have :‖z - (O x s:ℂ)‖=0:=by simp[h]
   linarith]
  exact d5 hlo
 unfold aQ
 rw[norm_prod]
 refine(le_trans ?_ (e4 (fun _ _=>es _)
  fun s _=>hfac s))
 rw[fj,f5,Fintype.card_fin,d9,← fN,← Real.rpow_mul (by positivity),
  show (1/2:ℝ)*((2*g+1:ℕ):ℝ)=(g:ℝ)+1/2 by push_cast;ring,
  show ‖z‖/2=(1/2:ℝ)*‖z‖ by ring,
  Real.mul_rpow (by positivity) hzp.le]
lemma bK (P:Polynomial ℂ) (z:ℂ) :
 DifferentiableAt ℂ (fun w=>P.eval w) z:=by
 refine i8 P (fun p q hp hq => ?_) fun n a => ?_
 · exact(hp.add hq).congr_of_eventuallyEq (Eventually.of_forall fun _=>Polynomial.eval_add)
 · have h:DifferentiableAt ℂ (fun w:ℂ=>a*w^n) z:=by fun_prop
   exact h.congr_of_eventuallyEq (Eventually.of_forall fun _=>Polynomial.eval_monomial)
lemma bQ {f:ℂ→ℂ} {c:ℂ} {δ:ℝ} (hδ:0<δ)
 (hf:DifferentiableOn ℂ f (dA c δ)) (hf0:f c=0) :
 ∃ q:ℂ→ℂ,DifferentiableOn ℂ q (dA c δ)∧q c=deriv f c ∧
  ∀ z:ℂ,f z=(z - c)*q z:=by
 refine⟨dslope f c,fun z hz => ?_,dslope_same f c,fun z=>by simpa[hf0,smul_eq_mul] using (sub_smul_dslope f c z).symm⟩
 by_cases hzc : z=c
 · subst hzc
   obtain⟨p,hp⟩:=hf.analyticAt (dH z hδ)
   exact hp.has_fpower_series_dslope_fslope.hasFDerivAt.differentiableAt.differentiableWithinAt
 · have hda:=(hf.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).div
    ((differentiableAt_id (x:=z)).sub_const c) (sub_ne_zero.2 hzc)
   exact(hda.congr_of_eventuallyEq ((eventually_ne_nhds hzc).mono fun w hw=>by
    simp[dslope_of_ne f hw,slope_def_field,hf0,div_eq_inv_mul])).differentiableWithinAt
lemma c3 {f:ℂ→ℂ} {c:ℂ} {δ:ℝ} (hδ:0<δ)
 (hf:DifferentiableOn ℂ f (dA c δ)) :
 ∃ η C:ℝ,0<η∧η≤δ∧0<C∧∀ z∈dA c η,
  ‖f z - f c‖≤C*‖z - c‖:=by
 obtain⟨q,hqd,_,hqf⟩:=bQ hδ (hf.sub (differentiableOn_const _))
  (sub_self _)
 have hqc:ContinuousAt (fun z=>‖q z‖) c :=(hqd.continuousOn.continuousAt (dH c hδ)).norm
 obtain⟨η,hη,hηb⟩:=Metric.eventually_nhds_iff_ball.1
  (hqc.eventually (gt_mem_nhds (lt_add_one ‖q c‖)))
 refine⟨min η δ,‖q c‖+1,lt_min hη hδ,min_le_right _ _,by positivity,fun z hz => ?_⟩
 have hqfz:f z - f c=(z - c)*q z:=hqf z
 rw[hqfz,norm_mul,mul_comm]
 exact mul_le_mul_of_nonneg_right
  (le_of_lt (hηb z (dI (min_le_left _ _) hz))) (norm_nonneg _)
lemma c1 {g:ℕ} {x:Fin (2*g)→ℝ} (hx:ad x)
 (m:Fin g) {F:ℝ→ℝ} (hFc:ContinuousOn F (d3 (x (ae m)) (x (aa m))))
 {f:ℝ→ℝ}
 (hfeq:∀ φ∈ey (0:ℝ) π,f (dd x m φ)=F (dd x m φ)/a6 x m φ) :
 Tendsto (fun η:ℝ=>∫ r in (x (ae m)+η)..(x (aa m) - η),f r)
  (𝓝[>] 0)
  (𝓝 ((-1:ℝ)^(g - m.1) *
   ∫ φ in (0:ℝ)..π,F (dd x m φ)/dh x m φ)):=by
 set a:=x (ae m)
 set b:=x (aa m)
 have hab:a < b:=hx.1 (show (ae m).1 < (aa m).1 from eV _)
 have jm:∀ φ:ℝ,0<dh x m φ:=by
  intro φ
  have hz:dd x m φ∈d3 a b:=by
   have hc:=fD φ
   dsimp[dd];change (a+b)/2+(b - a)/2*dX φ∈d3 a b
   constructor <;> nlinarith [hc.1,hc.2]
  unfold dh
  refine Real.sqrt_pos.2 (mul_pos (abs_pos.2 ((ao hx m).2.2.2.2.1 φ).ne)
   (ee fun k _ => ?_))
  split_ifs with hk
  · exact zero_lt_one
  · refine abs_pos.2 (sub_ne_zero.2 fun he=>hk ?_)
    rcases lt_or_gt_of_ne (fun h:k.1=2*m.1=>hk (Or.inl h)) with hlt | hgt
    · linarith [hz.1,hx.1 (show k < ae m from hlt)]
    · have hgt':2*m.1+1<k.1 :=iZ hgt fun h=>hk (Or.inr h.symm)
      linarith [hz.2,hx.1 (show aa m < k from hgt')]
 have hpc_ov:Continuous (dd x m):=by unfold dd;fun_prop
 have jE:Continuous (dh x m):=by
  unfold dh
  refine Real.continuous_sqrt.comp ((continuous_abs.comp hpc_ov).mul
   (continuous_finsetProd _ fun k _ => ?_))
  split_ifs
  · exact continuous_const
  · exact continuous_abs.comp (hpc_ov.sub continuous_const)
 have hpt_mem:∀ φ:ℝ,dd x m φ∈d3 a b:=fun φ=>by
  have hc:=fD φ
  dsimp[dd];change (a+b)/2+(b - a)/2*dX φ∈d3 a b
  constructor <;> nlinarith [hc.1,hc.2]
 let h:ℝ→ℝ:=fun φ=>F (dd x m φ)/dh x m φ
 have hhc:Continuous h :=(hFc.comp_continuous (by unfold dd;fun_prop) hpt_mem).div jE
  fun φ=>(jm φ).ne'
 let α:ℝ→ℝ:=fun η=>fS (1 - 2*η/(b - a))
 have heq:∀ η∈ey (0:ℝ) ((b - a)/2),(∫ r in (a+η)..(b - η),f r) =(-1:ℝ)^(g - m.1)*∫ φ in (α η)..(π - α η),h φ:=by
  intro η ⟨hη0,hη1⟩
  set u:=1 - 2*η/(b - a)
  have hu0:0 < u:=by dsimp[u];rw[sub_pos,div_lt_one (sub_pos.2 hab)];linarith
  have hu1:u<1:=by dsimp[u];linarith [div_pos (mul_pos two_pos hη0) (sub_pos.2 hab)]
  have hα0:0<α η:=Real.arccos_pos.2 hu1
  have hαpi2:α η<π/2:=(Real.arccos_lt_pi_div_two).2 hu0
  have hcosα:dX (α η)=u:=iw (by linarith) hu1.le
  have hpL:dd x m (π - α η)=a+η:=by
   dsimp[dd];change (a+b)/2+(b - a)/2*dX (π - α η)=a+η
   rw[ji,hcosα];dsimp[u];field_simp [(sub_pos.2 hab).ne'];ring
  have hpR:dd x m (α η)=b - η:=by
   dsimp[dd];change (a+b)/2+(b - a)/2*dX (α η)=b - η
   rw[hcosα];dsimp[u];field_simp [(sub_pos.2 hab).ne'];ring
  have hdp:∀ φ:ℝ,HasDerivAt (dd x m) (-((b - a)/2*dQ φ)) φ:=fun φ=>by
   unfold dd
   exact(((gV φ).const_mul ((b - a)/2)).const_add
    ((a+b)/2)).congr_deriv (by ring)
  have jn:ContinuousOn f (dd x m '' eE (π - α η) (α η)):=by
   have himg:dd x m '' eE (π - α η) (α η)⊆d3 (a+η) (b - η):=by
    rintro _ ⟨φ,hφ,rfl⟩
    rw[Set.uIcc_of_ge (by linarith)] at hφ
    have hc1:dX φ≤dX (α η):=fB hα0.le (by linarith [hφ.2]) hφ.1
    have hc2:dX (π - α η)≤dX φ :=fB (by linarith [hφ.1]) (by linarith) hφ.2
    rw[ji] at hc2
    rw[hcosα] at hc1 hc2;dsimp[dd]
    change (a+b)/2+(b - a)/2*dX φ∈_
    dsimp[u] at hc1 hc2
    have hba:(b - a)≠0:=(sub_pos.2 hab).ne'
    have h1:(b - a)/2*u=(b - a)/2 - η:=by dsimp[u];field_simp [hba]
    have h2:(b - a)/2*(-u) = -((b - a)/2)+η:=by dsimp[u];field_simp [hba];ring
    constructor <;> nlinarith [sub_pos.2 hab]
   refine ContinuousOn.mono ?_ himg
   let ψ:ℝ→ℝ:=fun r=>fS ((2*r - (a+b))/(b - a))
   have hψc:Continuous ψ:=Real.continuous_arccos.comp (by fun_prop)
   have hψ_mem:∀ r∈d3 (a+η) (b - η),ψ r∈ey (0:ℝ) π:=by
    intro r hr
    have hba:0<b - a:=sub_pos.2 hab
    have hlt1:(2*r - (a+b))/(b - a)<1:=by rw[div_lt_one hba];linarith [hr.2]
    have hgt1 : -1<(2*r - (a+b))/(b - a):=by rw[lt_div_iff₀ hba];linarith [hr.1]
    exact⟨Real.arccos_pos.2 hlt1,Real.arccos_lt_pi.2 hgt1⟩
   have hψ_inv:∀ r∈d3 (a+η) (b - η),dd x m (ψ r)=r:=by
    intro r hr
    have hba:0<b - a:=sub_pos.2 hab
    dsimp[dd,ψ]
    change (a+b)/2+(b - a)/2*dX (fS ((2*r - (a+b))/(b - a)))=r
    rw[iw (by rw[le_div_iff₀ hba];linarith [hr.1])
     (by rw[div_le_one hba];linarith [hr.2])]
    field_simp [hba.ne'];ring
   have hYc:ContinuousOn (fun r=>F r/a6 x m (ψ r)) (d3 (a+η) (b - η)):=by
    refine(hFc.mono (gj (by linarith) (by linarith))).div
     ((show Continuous (a6 x m) by
      unfold a6;exact(continuous_const.mul (by fun_prop)).mul jE).comp
      hψc).continuousOn fun r hr => ?_
    unfold a6
    have hsn:0<dQ (ψ r):=dV (hψ_mem r hr).1 (hψ_mem r hr).2
    have hba:0<(b - a)/2:=half_pos (sub_pos.2 hab)
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
     (mul_pos hba hsn).ne') (jm _).ne'
   exact hYc.congr fun r hr=>by
    have := hfeq (ψ r) (hψ_mem r hr);rwa[hψ_inv r hr] at this
  have hsub:=gQ (a:=π - α η) (b:=α η)
   (f:=dd x m) (f':=fun φ => -((b - a)/2*dQ φ)) (g:=f)
   (fun φ _=>hdp φ) (by fun_prop) jn
  rw[hpL,hpR] at hsub
  rw[← hsub,e1 (α η) (π - α η)]
  have hcongr:(∫ φ in (α η)..(π - α η),f (dd x m φ) * -((b - a)/2*dQ φ)) = -(∫ φ in (α η)..(π - α η),(-1:ℝ)^(g - m.1)*h φ):=by
   rw[← eM]
   refine dD fun φ hφ => ?_
   rw[ew (by linarith)] at hφ
   have hφi:φ∈ey (0:ℝ) π:=⟨by linarith [hφ.1],by linarith [hφ.2]⟩
   rw[hfeq φ hφi]
   have hs0:(b - a)/2*dQ φ≠0 :=(mul_pos (half_pos (sub_pos.2 hab)) (dV hφi.1 hφi.2)).ne'
   have hw0:=(jm φ).ne'
   have hsgn:((-1:ℝ)^(g - m.1))^2=1:=by rw[← pow_mul,mul_comm];simp
   dsimp[h,a6]
   change F (dd x m φ) /((-1:ℝ)^(g - m.1)*((b - a)/2*dQ φ)*dh x m φ) * -((b - a)/2*dQ φ) = -((-1:ℝ)^(g - m.1)*(F (dd x m φ)/dh x m φ))
   have hp0:(-1:ℝ)^(g - m.1)≠0:=pow_ne_zero _ (by norm_num)
   have hsd:F (dd x m φ) /((-1:ℝ)^(g - m.1)*((b - a)/2*dQ φ)*dh x m φ) * -((b - a)/2*dQ φ) = -((-1:ℝ)^(g - m.1)*(F (dd x m φ)/dh x m φ)):=by
    rw[div_mul_eq_mul_div,mul_neg,neg_div,neg_inj,div_eq_iff (mul_ne_zero
     (mul_ne_zero hp0 hs0) hw0)]
    calc F (dd x m φ)*((b - a)/2*dQ φ)
     = ((-1:ℝ)^(g - m.1))^2*(F (dd x m φ)/dh x m φ *dh x m φ)*((b - a)/2*dQ φ):=by rw[hsgn,one_mul,div_mul_cancel₀ _ hw0]
     _ = (-1:ℝ) ^ (g - m.1) * (F (dd x m φ)/dh x m φ) *((-1:ℝ)^(g - m.1)*((b - a)/2*dQ φ)*dh x m φ):=by ring
   exact hsd
  simp only[gN];rw[hcongr,neg_neg,dB]
 have hαt:Tendsto α (𝓝[>] 0) (𝓝 0):=by
  have hc:Continuous α:=Real.continuous_arccos.comp (by fun_prop)
  simpa[α] using (hc.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
 have hprim:∀ x:ℝ,HasDerivAt (fun t=>∫ φ in (0:ℝ)..t,h φ) (h x) x :=fun x=>fE (hhc.intervalIntegrable _ _)
  (hhc.stronglyMeasurableAtFilter volume (𝓝 x)) hhc.continuousAt
 have hpc:Continuous (fun t=>∫ φ in (0:ℝ)..t,h φ):=continuous_iff_continuousAt.2 fun x=>(hprim x).continuousAt
 have hint_t:Tendsto (fun η=>(-1:ℝ)^(g - m.1)*∫ φ in (α η)..(π - α η),h φ)
  (𝓝[>] 0)
  (𝓝 ((-1:ℝ)^(g - m.1)*∫ φ in (0:ℝ)..π,h φ)):=by
  have j8:∀ η:ℝ,(∫ φ in (α η)..(π - α η),h φ) =(∫ φ in (0:ℝ)..(π - α η),h φ) - (∫ φ in (0:ℝ)..(α η),h φ):=fun η=>by
   exact eq_sub_of_add_eq' (dy
    (hhc.intervalIntegrable 0 (α η)) (hhc.intervalIntegrable (α η) (π - α η)))
  simp_rw [j8]
  have ht1:Tendsto (fun η=>∫ φ in (0:ℝ)..(π - α η),h φ)
   (𝓝[>] 0) (𝓝 (∫ φ in (0:ℝ)..π,h φ)):=
   (hpc.continuousAt (x:=π)).tendsto.comp (by simpa using tendsto_const_nhds.sub hαt)
  have ht2:Tendsto (fun η=>∫ φ in (0:ℝ)..(α η),h φ)
   (𝓝[>] 0) (𝓝 0):=by
   have h0':=(hpc.continuousAt (x:=0)).tendsto.comp hαt
   rwa[intervalIntegral.integral_same] at h0'
  simpa using (ht1.sub ht2).const_mul ((-1:ℝ)^(g - m.1))
 exact hint_t.congr' (Eventually.mono
  (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds (half_pos (sub_pos.2 hab)))))
  fun η hη=>(heq η hη).symm)
noncomputable def aX {g:ℕ} (x:Fin (2*g)→ℝ) (zq sgn:ℝ)
 (t:Fin g→ℝ):Polynomial ℝ :=
 let Yq := √(zq*∏ s:Fin (2*g),(zq - x s))
 let nodes:Fin (g+1)→ℝ:=jl (fun m=>dd x m (aG x t m)) zq
 let vals:Fin (g+1)→ℝ :=jl (fun m => -a6 x m (aG x t m)/dd x m (aG x t m))
  (sgn*Yq/zq)
 Lagrange.interpolate dO nodes vals
lemma bW {g:ℕ} {x:Fin (2*g)→ℝ} (hx:ad x)
 {zq:ℝ} (hzq:0<zq) (sgn:ℝ) (t:Fin g→ℝ) :
 let L:=aX x zq sgn t
 let Yq := √(zq*∏ s:Fin (2*g),(zq - x s))
 (L=0∨L.natDegree≤g) ∧
 L.eval zq=sgn*Yq/zq ∧
 (∀ m:Fin g,a6 x m (aG x t m) +
  dd x m (aG x t m)*L.eval (dd x m (aG x t m))=0):=by
 let Yq := √(zq*∏ s:Fin (2*g),(zq - x s))
 let nodes:Fin (g+1)→ℝ:=jl (fun m=>dd x m (aG x t m)) zq
 let vals:Fin (g+1)→ℝ :=jl (fun m => -a6 x m (aG x t m)/dd x m (aG x t m))
  (sgn*Yq/zq)
 have hinj:Set.InjOn nodes (dO:Finset (Fin (g+1))):=by
  intro i _ j _ hij
  revert hij;refine fl ?_ (fun i' => ?_) i
  · refine fl (fun _=>rfl) (fun j' hij => ?_) j
    simp only[nodes,i1,eX] at hij
    linarith [(ao hx j').2.2.2.2.1 (aG x t j')]
  · refine fl (fun hij=>by
     simp only[nodes,i1,eX] at hij
     linarith [(ao hx i').2.2.2.2.1 (aG x t i')]) (fun j' hij => ?_) j
    simp only[nodes,eX] at hij
    exact congrArg Fin.castSucc (Classical.not_not.1 fun hne =>(ao hx i').2.2.2.2.2 j' _ _ hne hij)
 have hdeg:aX x zq sgn t=0∨(aX x zq sgn t).natDegree≤g:=by
  by_cases h0 : aX x zq sgn t=0
  · exact Or.inl h0
  · right
    have hlt:=Lagrange.degree_interpolate_lt (s:=(dO:Finset (Fin (g+1))))
     vals hinj
    change (aX x zq sgn t).degree<_ at hlt
    rw[f5,Fintype.card_fin,Polynomial.degree_eq_natDegree h0] at hlt
    exact Nat.lt_succ_iff.1 (WithBot.coe_lt_coe.1 hlt)
 have hev_zq:(aX x zq sgn t).eval zq=sgn*Yq/zq:=by
  have h:=Lagrange.eval_interpolate_at_node (s:=(dO:Finset (Fin (g+1))))
   vals hinj (dx (eA g))
  simpa[aX,Yq,nodes,vals] using h
 refine⟨hdeg,hev_zq,fun m => ?_⟩
 have h:=Lagrange.eval_interpolate_at_node (s:=(dO:Finset (Fin (g+1))))
  vals hinj (dx m.castSucc)
 change (aX x zq sgn t).eval (nodes m.castSucc)=vals m.castSucc at h
 simp only[nodes,vals,eX] at h
 have hpn:dd x m (aG x t m)≠0 :=((ao hx m).2.2.2.2.1 (aG x t m)).ne
 rw[h];field_simp [hpn];ring
noncomputable def bB {g:ℕ} (x:Fin (2*g)→ℝ) (m:Fin g) (u:ℝ):ℝ :=fS ((2*u - (x (ae m)+x (aa m)))/(x (aa m) - x (ae m)))
lemma cw {g:ℕ} {x:Fin (2*g)→ℝ} {m:Fin g} {u:ℝ}
 (hu:u∈ey (x (ae m)) (x (aa m))) :
 bB x m u∈ey (0:ℝ) π∧dd x m (bB x m u)=u:=by
 have hba:0<x (aa m) - x (ae m):=sub_pos.2 (hu.1.trans hu.2)
 refine⟨⟨Real.arccos_pos.2 (by rw[div_lt_one hba];linarith [hu.2]),Real.arccos_lt_pi.2 (by rw[lt_div_iff₀ hba];linarith [hu.1])⟩,?_⟩
 dsimp[dd,bB,ae,aa] at *
 rw[iw (by rw[le_div_iff₀ hba];linarith [hu.1])
  (by rw[div_le_one hba];linarith [hu.2])];field_simp [hba.ne'];ring
lemma c2 {g:ℕ} {x:Fin (2*g)→ℝ} (hx:ad x)
 (hgp:0<g) {u:ℝ} (hun:u<0) (hunb:∀ s:Fin (2*g+1),u≠O x s)
 (hno:¬∃ m:Fin g,u∈ey (x (ae m)) (x (aa m))) :
 Odd (Finset.univ.filter fun s:Fin (2*g+1)=>u<O x s).card ∧
  ∀ i:Fin g,∃ n:ℤ,2*(Z x (u:ℂ) i).re=n:=by
 have hgap:u<O x 0∨∃ m:Fin g,u∈ey (x (aa m))
  (if h : m.1+1 < g then x ⟨2*(m.1+1),by omega⟩ else 0):=by
  by_cases hu0 : u < O x 0
  · exact Or.inl hu0
  · right
    have hb0:O x 0=x ⟨0,by omega⟩:=(an x (s:=0) (by simp;omega)).trans (congrArg x (eK (by simp)))
    let S':Finset (Fin (2*g)):=Finset.univ.filter fun s=>x s<u
    have hne:S'.Nonempty:=⟨⟨0,by omega⟩,Finset.mem_filter.2 ⟨dx _,lt_of_le_of_ne (hb0 ▸ not_lt.1 hu0) fun h=>hunb 0 (h.symm.trans hb0.symm)⟩⟩
    let sm:=S'.max' hne
    have hsl:x sm < u:=(Finset.mem_filter.1 (Finset.max'_mem S' hne)).2
    have hup:∀ s:Fin (2*g),sm.1<s.1→u<x s:=fun s hs =>lt_of_le_of_ne (not_lt.1 fun h=>not_le.2 hs
     (Finset.le_max' S' s (Finset.mem_filter.2 ⟨dx _,h⟩)))
     fun h=>hunb s.castSucc (h.trans (an x (s:=s.castSucc) s.2).symm)
    let m:Fin g:=⟨sm.1/2,by omega⟩
    by_cases he : sm.1 % 2=0
    · exact(hno ⟨m,(show ae m=sm from eK (by dsimp[ae,m];omega)) ▸ hsl,hup (aa m) (by dsimp[aa,m];omega)⟩).elim
    · refine⟨m,(show aa m=sm from eK (by dsimp[aa,m];omega)) ▸ hsl,?_⟩
      split_ifs with hm1
      · exact hup ⟨2*(m.1+1),by omega⟩ (by dsimp[m];omega)
      · exact hun
 rcases hgap with hu0 | ⟨m,hmu⟩
 · refine⟨?_,fun i=>⟨1,by rw[(ah hx i).2.2.2.2 u hu0.le];norm_num⟩⟩
   rw[Finset.filter_eq_self.2 fun s _=>hu0.trans_le ((ax hx).monotone
    (h9 s)),f5,Fintype.card_fin];exact⟨g,rfl⟩
 · refine⟨?_,fun i=>by
    rw[(ah hx i).2.2.2.1 m u ⟨hmu.1.le,hmu.2.le⟩]
    split_ifs <;> [exact⟨1,by norm_num⟩;exact⟨0,by norm_num⟩]⟩
   have hfe:(Finset.univ.filter fun s:Fin (2*g+1)=>u<O x s) =it (aa m).castSucc:=Finset.ext fun s=>by
    simp only[fk,dx,true_and,g2,Fin.lt_def,gP,aa]
    refine⟨fun hs=>not_le.1 fun hle=>not_lt.2 (((ax hx).monotone
     (show s≤(aa m).castSucc from Fin.le_def.2 hle)).trans_eq
     (an x (s:=(aa m).castSucc) (aa m).2)) (hmu.1.trans hs),
     fl (fun _=>by rwa[az]) (fun s' (hs:2*m.1+1<s'.1)=> ?_) s⟩
    have hm1:m.1+1 < g:=by omega
    rw[dif_pos hm1] at hmu;rw[an x (s:=s'.castSucc) s'.2]
    exact hmu.2.trans_le (hx.1.monotone (Fin.le_def.2 (by dsimp;omega)))
   rw[hfe,hB];exact⟨g - 1 - m.1,by dsimp[aa];omega⟩
lemma c9 {g:ℕ} {x:Fin (2*g)→ℝ} (hx:ad x)
 {zq:ℝ} (hzq:0<zq) {sgn:ℝ} (hsgn:sgn=1∨sgn = -1) (t:Fin g→ℝ) (k:Fin g)
 {L:Polynomial ℝ} (hLzq:L.eval zq=sgn * √(zq*∏ s:Fin (2*g),(zq - x s))/zq) :
 let B:=dl x
 let LC:=L.map (algebraMap ℝ ℂ)
 let lgp:=fun z=>df B (fun i=>Z x z i - (t i:ℂ)) k
 let lgm:=fun z=>df B (fun i => -Z x z i - (t i:ℂ)) k
 let Φ:=fun z:ℂ=>(zq:ℂ)/(2*z*(z - (zq:ℂ))) *((lgp z+lgm z)+z*LC.eval z/aQ x z*(lgp z - lgm z))
 let gq:ℝ := -(df B (dg fun i=>t i - sgn*ac x zq i) k).re
 ∃ ηj Cj:ℝ,0<ηj∧0<Cj∧∀ z:ℂ,0<z.im→‖z - (zq:ℂ)‖≤ηj →
  ‖Φ z - (gq:ℂ)/(z - (zq:ℂ))‖≤Cj*‖z - (zq:ℂ)‖^(-(1/2:ℝ)):=by
 have hS:=aB hx
 have hBS:dl x=ab (di x):=(aC x hx).2.2.2.2.1
 let B:=ab (di x)
 let r:=ac x zq
 let Yq := √(zq*∏ s:Fin (2*g),(zq - x s))
 have hYqp:0 < Yq:=Real.sqrt_pos.2 (mul_pos hzq (ee fun s _=>by linarith [hx.2 s]))
 let LC:=L.map (algebraMap ℝ ℂ)
 let gq:ℝ := -(df B (dg fun i=>t i - sgn*r i) k).re
 have hnb:∀ s,zq≠O x s:=fun s=>(lt_of_le_of_lt (((ax hx).monotone (gG s)).trans_eq (az x)) hzq).ne'
 obtain⟨δ,YL,uL,hδ,hYd,hud,hYnz,hYeq,hueq⟩:=bE hx hnb
 have hYzq:YL (zq:ℂ)=(Yq:ℂ):=by
  have ht1:Tendsto (fun ε:ℝ=>YL ((zq:ℂ)+I*(ε:ℂ)))
   (𝓝[>] 0) (𝓝 (YL (zq:ℂ))):=
   by
    have h0:(zq:ℂ)+I*((0:ℝ):ℂ)=zq:=by simp
    have hc:ContinuousAt (fun ε:ℝ=>YL ((zq:ℂ)+I*(ε:ℂ))) 0 :=ContinuousAt.comp (g:=YL) (f:=fun ε:ℝ=>(zq:ℂ)+I*(ε:ℂ))
     (by rw[h0];exact hYd.continuousOn.continuousAt (dH _ hδ)) (by fun_prop)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have ht2:=be x zq hnb
  rw[Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun s _ =>not_lt.2 ((((ax hx).monotone (gG s)).trans_eq (az x)).trans hzq.le)),pow_zero,one_mul,eT,az,sub_zero,abs_of_pos hzq,mul_comm,
   show (∏ s:Fin (2*g),|zq - O x s.castSucc|)=∏ s,(zq - x s) from
    d8 rfl fun s _=>by
     rw[show O x s.castSucc=x s from an x s.2,abs_of_pos (by linarith [hx.2 s])]] at ht2
  exact tendsto_nhds_unique ht1 (ht2.congr' (Eventually.mono (Ioo_mem_nhdsGT hδ)
   fun ε hε=>(hYeq _ (by simpa[d7,dist_eq_norm,abs_of_pos hε.1] using hε.2)
    (by simp[hε.1])).symm))
 have huzq:∀ i,uL (zq:ℂ) i=(r i:ℂ):=fun i =>(congrFun (hueq _ (dG hδ) (by simp)) i).trans
  ((ah hx i).2.1 zq hzq.le)
 have hnz:∀ sg:ℝ,∀ᶠ z in 𝓝 (zq:ℂ),de B (fun i=>(sg:ℂ)*uL z i - (t i:ℂ))≠0:=fun sg =>((bn hS).continuousAt.comp (continuousAt_pi.2 fun i =>((hud i _ (dG hδ)).continuousAt.const_mul _).sub
  continuousAt_const)).eventually_ne (by
  change de B (fun i=>(sg:ℂ)*uL (zq:ℂ) i - (t i:ℂ))≠0
  rw[show (fun i=>(sg:ℂ)*uL (zq:ℂ) i - (t i:ℂ)) =dg fun i=>sg*r i - t i from funext fun i=>by simp[huzq,dg]]
  exact(aT hS _).2.2)
 obtain⟨δ1,hδ1,hb1⟩:=Metric.eventually_nhds_iff_ball.1
  (inter_mem (dH (zq:ℂ) (lt_min hδ (half_pos hzq)))
   (inter_mem ((hnz 1).mono fun z h=>by simpa using h)
    ((hnz (-1)).mono fun z h=>by simpa using h)))
 let gp:ℂ→ℂ:=fun z=>df B (fun i=>uL z i - (t i:ℂ)) k
 let gm:ℂ→ℂ:=fun z=>df B (fun i => -uL z i - (t i:ℂ)) k
 let ψ:ℂ→ℂ:=fun z=>(zq:ℂ)/(2*z)*((gp z+gm z)+z*LC.eval z/YL z*(gp z - gm z))
 have hψd:DifferentiableOn ℂ ψ (dA (zq:ℂ) δ1):=fun z hz=>by
  obtain⟨hzm,h1n,h2n⟩:=hb1 z hz
  have hzd:=dI (min_le_left _ _) hzm
  have hzn:z≠0:=fun h0=>by
   have := (Metric.mem_ball.1 hzm).trans_le (min_le_right _ _)
   rw[h0,dist_zero_left,norm_real,dL hzq.le] at this;linarith
  have h1:=aJ hS k el hzd
   (fun i w hw=>((hud i w hw).sub_const _).differentiableAt.differentiableWithinAt) h1n
  have h2:=aJ hS k el hzd
   (fun i w hw=>((hud i w hw).neg.sub_const _).differentiableAt.differentiableWithinAt) h2n
  exact(((differentiableAt_const (zq:ℂ)).div (by fun_prop:DifferentiableAt ℂ (fun ζ:ℂ=>2*ζ) z) (mul_ne_zero two_ne_zero hzn)).mul
   ((h1.add h2).add (((differentiableAt_id.mul (bK LC _)).div
    (hYd.differentiableAt (Metric.isOpen_ball.mem_nhds hzd))
    (hYnz z hzd).1).mul (h1.sub h2)))).differentiableWithinAt
 have hψ0:ψ (zq:ℂ)=(gq:ℂ):=by
  have hzqc:(zq:ℂ)≠0:=ofReal_ne_zero.2 hzq.ne'
  have hre:∀ v:Fin g→ℝ,((df B (dg v) k).re:ℂ) =df B (dg v) k:=fun v =>en rfl (bz hS v k).symm
  have h1:gp (zq:ℂ) = -df B (dg fun i=>t i - r i) k:=by
   dsimp only[gp];rw[show (fun i=>uL (zq:ℂ) i - (t i:ℂ)) = -(dg fun i=>t i - r i)
    from funext fun i=>by simp[huzq,dg]];exact ba _ _ _
  have h2:gm (zq:ℂ) = -df B (dg fun i=>t i+r i) k:=by
   dsimp only[gm];rw[show (fun i => -uL (zq:ℂ) i - (t i:ℂ)) = -(dg fun i=>t i+r i)
    from funext fun i=>by simp[huzq,dg];ring];exact ba _ _ _
  dsimp only[ψ];rw[show (zq:ℂ)/(2*(zq:ℂ))=1/2 by field_simp [hzqc],
   show (zq:ℂ)*LC.eval (zq:ℂ)/YL (zq:ℂ)=(sgn:ℂ) by
    rw[cs,hLzq,hYzq];push_cast
    change (zq:ℂ)*((sgn:ℂ)*(Yq:ℂ)/(zq:ℂ))/(Yq:ℂ)=_
    field_simp [hzqc,(ofReal_ne_zero.2 hYqp.ne':(Yq:ℂ)≠0)],h1,h2]
  rcases hsgn with rfl | rfl <;> simp[gq,hre] <;> ring
 obtain⟨η2,C2,hη₂,_,hC2,hlip⟩:=c3 hδ1 hψd
 refine⟨min (min (η2/2) (δ1/2)) 1,C2,by positivity,hC2,fun z hz hzn => ?_⟩
 have hzd:z∈dA (zq:ℂ) δ:=dI (min_le_left _ _)
  (hb1 z (Metric.mem_ball.2 (by
   rw[dist_eq_norm];linarith [hzn.trans ((min_le_left _ _).trans (min_le_right _ _))]))).1
 have hne:z - (zq:ℂ)≠0:=fun h=>by simp[sub_eq_zero.1 h] at hz
 have hnp:0<‖z - (zq:ℂ)‖:=norm_pos_iff.2 hne
 simp only[hBS];rw[show (zq:ℂ)/(2*z*(z - (zq:ℂ))) *((df B (fun i=>Z x z i - (t i:ℂ)) k +df B (fun i => -Z x z i - (t i:ℂ)) k) +z*LC.eval z/aQ x z *(df B (fun i=>Z x z i - (t i:ℂ)) k -
  df B (fun i => -Z x z i - (t i:ℂ)) k)) - (gq:ℂ)/(z - (zq:ℂ)) =
  (ψ z - ψ (zq:ℂ))/(z - (zq:ℂ)) by
  rw[← hψ0];dsimp only[ψ,gp,gm];rw[hYeq z hzd hz,hueq z hzd hz.le];field_simp [hne],
  norm_div]
 refine(div_le_div_of_nonneg_right (hlip z (Metric.mem_ball.2 (by
  rw[dist_eq_norm];linarith [hzn.trans ((min_le_left _ _).trans (min_le_left _ _))])))
  hnp.le).trans ?_
 rw[mul_div_cancel_right₀ _ hnp.ne']
 simpa using mul_le_mul_of_nonneg_left (hZ hnp
  (hzn.trans (min_le_right _ _)) (by norm_num)) hC2.le
lemma c5 {g:ℕ} {x:Fin (2*g)→ℝ} (hx:ad x)
 {zq:ℝ} (hzq:0<zq) (t:Fin g→ℝ) (k:Fin g) (L:Polynomial ℝ) :
 let B:=dl x
 let LC:=L.map (algebraMap ℝ ℂ)
 let lgp:=fun z=>df B (fun i=>Z x z i - (t i:ℂ)) k
 let lgm:=fun z=>df B (fun i => -Z x z i - (t i:ℂ)) k
 let Φ:=fun z:ℂ=>(zq:ℂ)/(2*z*(z - (zq:ℂ))) *((lgp z+lgm z)+z*LC.eval z/aQ x z*(lgp z - lgm z))
 let g0:ℝ:=(df B (dg t) k).re
 ∃ ηj Cj:ℝ,0<ηj∧0<Cj∧∀ z:ℂ,0<z.im→‖z‖≤ηj →
  ‖Φ z - (g0:ℂ)/z‖≤Cj*‖z‖^(-(1/2:ℝ)):=by
 have hS:=aB hx
 have hBS:dl x=ab (di x):=(aC x hx).2.2.2.2.1
 let B:=ab (di x)
 let LC:=L.map (algebraMap ℝ ℂ)
 let g0:ℝ:=(df B (dg t) k).re
 obtain⟨δ,SL,uL,hδ,hSd,hud,hSnz,hSeq,hueq,_⟩:=bR hx (eA (2*g))
 have hbr0:O x (eA (2*g))=0:=az x
 have hu0:∀ i,uL 0 i=0:=fun i =>(congrFun (hueq 0 (dG hδ) le_rfl le_rfl) i).trans
  (by simpa[hbr0] using (ah hx i).1)
 have hnz0:de B (fun i => -(t i:ℂ))≠0:=by
  have he:(fun i => -(t i:ℂ))=dg (-t):=funext fun i=>by simp[dg]
  exact he ▸ (aT hS (-t)).2.2
 have hne_ev:∀ sg:ℝ,∀ᶠ w in 𝓝 (0:ℂ),de B (fun i=>(sg:ℂ)*uL w i - (t i:ℂ))≠0:=fun sg =>((bn hS).continuousAt.comp (continuousAt_pi.2 fun i =>((hud i 0 (dG hδ)).continuousAt.const_mul _).sub
  continuousAt_const)).eventually_ne (by simpa[hu0] using hnz0)
 have hqne:∀ {w:ℂ},‖w‖<√(zq/2)→w^2 - (zq:ℂ)≠0:=fun {w} hw h0=>by
  have h1:‖w‖^2=zq:=by
   rw[← norm_pow,sub_eq_zero.1 h0,norm_real,dL hzq.le]
  nlinarith [(sq_lt_sq₀ (norm_nonneg w) (es _)).2 hw,eD (half_pos hzq).le]
 obtain⟨δ1,hδ1,hb1⟩:=Metric.eventually_nhds_iff_ball.1
  (inter_mem (dH (0:ℂ) (lt_min hδ (Real.sqrt_pos.2 (half_pos hzq))))
   (inter_mem ((hne_ev 1).mono fun w h=>by simpa using h)
    ((hne_ev (-1)).mono fun w h=>by simpa using h)))
 let gp:ℂ→ℂ:=fun w=>df B (fun i=>uL w i - (t i:ℂ)) k
 let gm:ℂ→ℂ:=fun w=>df B (fun i => -uL w i - (t i:ℂ)) k
 let hp1:ℂ→ℂ:=fun w=>(zq:ℂ)/(2*(w^2 - (zq:ℂ)))*(gp w+gm w)
 let hp2:ℂ→ℂ:=fun w =>(zq:ℂ)/(2*(w^2 - (zq:ℂ)))*(LC.eval (w^2)/SL w)*(gp w - gm w)
 have h1d:DifferentiableOn ℂ hp1 (dA 0 δ1):=fun w hw=>by
  obtain⟨hwm,h1n,h2n⟩:=hb1 w hw
  have hwd:=dI (min_le_left _ _) hwm
  have hg1:=aJ hS k el hwd
   (fun i ζ hζ=>((hud i ζ hζ).sub_const _).differentiableAt.differentiableWithinAt) h1n
  have hg2:=aJ hS k el hwd
   (fun i ζ hζ=>((hud i ζ hζ).neg.sub_const _).differentiableAt.differentiableWithinAt) h2n
  exact(((differentiableAt_const (zq:ℂ)).div (by
   fun_prop:DifferentiableAt ℂ (fun ζ:ℂ=>2*(ζ^2 - (zq:ℂ))) w) (mul_ne_zero two_ne_zero
   (hqne (by simpa using (Metric.mem_ball.1 hwm).trans_le (min_le_right _ _))))).mul
   (hg1.add hg2)).differentiableWithinAt
 have h10:hp1 0=(g0:ℂ):=by
  have hzqc:(zq:ℂ)≠0:=ofReal_ne_zero.2 hzq.ne'
  have h0g:df B (fun i => -(t i:ℂ)) k = -(g0:ℂ):=(ba B (dg t) k).trans
   (congrArg Neg.neg (en rfl (bz hS t k)))
  dsimp only[hp1,gp,gm]
  simp only[hu0,zero_sub,neg_zero,h0g,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow];field_simp [hzqc];ring
 obtain⟨η3,C3,hη3,hη3d,_,hlip⟩:=c3 hδ1 h1d
 have h2c:ContinuousAt hp2 0:=by
  obtain⟨_,h1n,h2n⟩:=hb1 0 (dG hδ1)
  have h1c:ContinuousAt (fun w=>(zq:ℂ)/(2*(w^2 - (zq:ℂ)))) 0 :=continuousAt_const.div (by
   fun_prop) (mul_ne_zero two_ne_zero
   (hqne (w:=0) (by simpa using Real.sqrt_pos.2 (half_pos hzq))))
  have h2c':ContinuousAt (fun w=>LC.eval (w^2)/SL w) 0 :=((LC.continuous.comp (continuous_pow 2)).continuousAt (x:=0)).div
   (hSd.continuousOn.continuousAt (dH 0 hδ))
   (hSnz 0 (dG hδ)).1
  have h3c:ContinuousAt (fun w=>df B (fun i=>uL w i - (t i:ℂ)) k) 0 :=ContinuousAt.comp (g:=fun v=>df B v k) (bg hS k h1n)
   (continuousAt_pi.2 fun i =>(hud i 0 (dG hδ)).continuousAt.sub continuousAt_const)
  have h4c:ContinuousAt (fun w=>df B (fun i => -uL w i - (t i:ℂ)) k) 0 :=ContinuousAt.comp (g:=fun v=>df B v k) (bg hS k h2n)
   (continuousAt_pi.2 fun i =>(hud i 0 (dG hδ)).continuousAt.neg.sub continuousAt_const)
  exact(h1c.mul h2c').mul (h3c.sub h4c)
 obtain⟨η4,hη4,hb4⟩:=Metric.eventually_nhds_iff_ball.1
  (h2c.norm.eventually (gt_mem_nhds (lt_add_one ‖hp2 0‖)))
 let ηw:=min (min (η3/2) (η4/2)) 1
 have hηw:0<ηw:=by positivity
 refine⟨ηw^2,C3+‖hp2 0‖+1,sq_pos_of_pos hηw,by positivity,fun z hz hzn => ?_⟩
 obtain⟨w,hwz,hwn,hwre,hwim⟩:=c0 hz 0
 simp only[ofReal_zero,zero_add,sub_zero] at hwz hwn
 have hzn0:z≠0:=fun h=>by simp[h] at hz
 have hwn0:w≠0:=fun h=>hzn0 (by simp[← hwz,h])
 have hwle:‖w‖≤ηw:=by rw[hwn,← ex hηw.le];exact d5 hzn
 have hwb3:w∈dA 0 η3:=Metric.mem_ball.2 (by
  rw[dist_zero_right];linarith [hwle.trans ((min_le_left _ _).trans (min_le_left _ _))])
 have hwm:=(hb1 w (dI hη3d hwb3)).1
 have hwd:=dI (min_le_left _ _) hwm
 have hzq0:=hqne (by simpa using (Metric.mem_ball.1 hwm).trans_le (min_le_right _ _))
 simp only[hBS];rw[show (zq:ℂ)/(2*z*(z - (zq:ℂ))) *((df B (fun i=>Z x z i - (t i:ℂ)) k +df B (fun i => -Z x z i - (t i:ℂ)) k) +z*LC.eval z/aQ x z *(df B (fun i=>Z x z i - (t i:ℂ)) k -
  df B (fun i => -Z x z i - (t i:ℂ)) k)) - (g0:ℂ)/z =
  (hp1 w - hp1 0)/z+hp2 w/w by
  rw[← h10,show aQ x z=w*SL w by simpa[hbr0,hwz] using (hSeq w hwd hwre hwim).symm,
   show Z x z=uL w by simpa[hbr0,hwz] using (hueq w hwd hwre.le hwim.le).symm]
  dsimp only[hp1,hp2,gp,gm];rw[← hwz]
  have hSn0:=(hSnz w hwd).1;field_simp [hwn0,hSn0,hzq0];ring]
 have hzp:0<‖z‖:=norm_pos_iff.2 hzn0
 have h1:‖(hp1 w - hp1 0)/z‖≤C3*‖z‖^(-(1/2:ℝ)):=by
  rw[norm_div,show ‖z‖^(-(1/2:ℝ))=‖w‖/‖z‖ by
   calc ‖z‖^(-(1/2:ℝ))=‖z‖^((1/2:ℝ) + -1):=by norm_num
    _ = ‖w‖/‖z‖:=by rw[fh hzp,gB,← d9,← hwn,div_eq_mul_inv],
   ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by simpa using hlip w hwb3) hzp.le
 have h2:‖hp2 w/w‖≤(‖hp2 0‖+1)*‖z‖^(-(1/2:ℝ)):=by
  rw[norm_div,div_eq_mul_inv,hwn,d9,← f0 hzp.le]
  exact mul_le_mul_of_nonneg_right (le_of_lt (hb4 w (Metric.mem_ball.2 (by
   rw[dist_zero_right];linarith [hwle.trans ((min_le_left _ _).trans (min_le_right _ _))]))))
   (by positivity)
 exact(norm_add_le _ _).trans (by linarith)
lemma cZ {g:ℕ} {x:Fin (2*g)→ℝ} (hx:ad x)
 {zq:ℝ} (hzq:0<zq) (t:Fin g→ℝ) (k:Fin g) {L:Polynomial ℝ}
 (hLov:∀ m:Fin g,a6 x m (aG x t m) +dd x m (aG x t m)*L.eval (dd x m (aG x t m))=0)
 (jb:Fin (2*g)) :
 let B:=dl x
 let LC:=L.map (algebraMap ℝ ℂ)
 let lgp:=fun z=>df B (fun i=>Z x z i - (t i:ℂ)) k
 let lgm:=fun z=>df B (fun i => -Z x z i - (t i:ℂ)) k
 let Φ:=fun z:ℂ=>(zq:ℂ)/(2*z*(z - (zq:ℂ))) *((lgp z+lgm z)+z*LC.eval z/aQ x z*(lgp z - lgm z))
 ∃ ηj Cj:ℝ,0<ηj∧0<Cj∧∀ z:ℂ,0<z.im→‖z - (x jb:ℂ)‖≤ηj →
  ‖Φ z‖≤Cj*‖z - (x jb:ℂ)‖^(-(1/2:ℝ)):=by
 let S:=di x
 have hS:=aB hx
 have hBS:dl x=ab (di x):=(aC x hx).2.2.2.2.1
 let B:=ab S
 let LC:=L.map (algebraMap ℝ ℂ)
 let r₀:=O x jb.castSucc
 have hr0e:r₀=x jb:=an x jb.2
 have hr0n:r₀<0:=hr0e ▸ hx.2 jb
 let m:Fin g:=⟨jb.1/2,by omega⟩
 let φ0 : ℝ:=if jb.1 % 2=0 then π else 0
 have hpt₀:dd x m φ0=r₀:=by
  rw[hr0e];dsimp[dd,φ0];split_ifs
  · rw[ga];change (x (ae m)+_)/2+(_ - x (ae m))/2 * -1=_
    rw[show x (ae m)=x jb from congrArg x (eK (by dsimp[ae,m];omega))];ring
  · rw[fR];change (_+x (aa m))/2+(x (aa m) - _)/2*1=_
    rw[show x (aa m)=x jb from congrArg x (eK (by dsimp[aa,m];omega))];ring
 have hu₀:∀ i,af x m φ0 i=Z x (r₀:ℂ) i:=fun i =>hpt₀ ▸ (aq hx m i).2.2.2.2.1 φ0
  (by dsimp[φ0];split_ifs <;> constructor <;> linarith [pi_pos])
 obtain⟨δ,SL,uL,hδ,hSd,hud,hSnz,hSeq,hueq,husym⟩:=bR hx jb.castSucc
 have huL0:∀ i,uL 0 i=Z x (r₀:ℂ) i:=fun i=>by
  simpa[r₀] using congrFun (hueq 0 (dG hδ) le_rfl le_rfl) i
 let cst : ℂ:=if k=m then 2*(π : ℂ)*I else 0
 let gp:ℂ→ℂ:=fun w=>df B (fun i=>uL w i - (t i:ℂ)) k
 let fp:ℂ→ℂ:=fun w=>de B (fun i=>uL w i - (t i:ℂ))
 have hum:∀ w∈dA (0:ℂ) δ,fp (-w)≠0 →df B (fun i => -uL w i - (t i:ℂ)) k=gp (-w)+cst:=fun w hw hnz=>by
  have hrel:∀ i:Fin g,-uL w i - (t i:ℂ) =((uL (-w) i - (t i : ℂ))+∑ l,B i l*((if l=m then (-1 : ℤ) else 0 : ℤ) : ℂ)) +(((if jb.1 % 2≠0∧i=m then 0 else if m.1 ≤ i.1 then (-1 : ℤ) else 0) : ℤ) : ℂ):=fun i=>by
   have hs1:uL (-w) i - Z x (r₀:ℂ) i = -(uL w i - Z x (r₀:ℂ) i):=husym i w hw
   have hsm : (∑ l,B i l*((if l=m then (-1 : ℤ) else 0 : ℤ) : ℂ)) = -B m i:=by
    have hsi:S m i=S i m:=Matrix.IsSymm.apply hS.1 i m
    rw[fI m (fun l _ hl=>by simp[hl]) (by simp)]
    simp[B,ab,hsi]
   rw[hsm];by_cases hsp : jb.1 % 2≠0∧i=m
   · rcases hsp with ⟨hm,him⟩;subst him;rw[if_pos ⟨hm,rfl⟩,i0,add_zero]
     have :Z x (r₀:ℂ) m=(1/2:ℂ)*B m m:=by
      rw[← hu₀ m];simp only[φ0,if_neg hm]
      rw[← fg (af x m 0 m),
       show (af x m 0 m).re=0 by simp[af],(aq hx m m).2.1 0]
      simp[B,ab];ring
     dsimp only[r₀] at this;rw[this] at hs1;linear_combination -hs1
   · rw[if_neg hsp];have hsy:=(aq hx m i).2.2.2.1 φ0;rw[hBS] at hsy
     have h2u : 2*Z x (r₀ : ℂ) i=(if m.1 ≤ i.1 then (1 : ℂ) else 0)+B m i:=by
      change 2*Z x (r₀:ℂ) i =(if m.1 ≤ i.1 then (1 : ℂ) else 0)+ab (di x) m i
      by_cases hm : jb.1 % 2=0
      · have hu':af x m π i=Z x (r₀:ℂ) i:=by simpa[φ0,hm] using hu₀ i
        simp only[φ0,if_pos hm,show 2*π - π=π by ring,hu'] at hsy
        by_cases hmi : m.1 ≤ i.1 <;> simp only[hmi,↓reduceIte] at hsy ⊢ <;>
         push_cast at hsy ⊢ <;> linear_combination hsy
      · have hp:=(aq hx m i).2.2.1 0
        rw[zero_add,if_neg fun h=>hsp ⟨hm,h⟩,add_zero] at hp
        have hu':af x m 0 i=Z x (r₀:ℂ) i:=by simpa[φ0,hm] using hu₀ i
        simp only[φ0,if_neg hm,sub_zero,hp,hu'] at hsy
        by_cases hmi : m.1 ≤ i.1 <;> simp only[hmi,↓reduceIte] at hsy ⊢ <;>
         push_cast at hsy ⊢ <;> linear_combination hsy
     dsimp only[r₀] at h2u
     by_cases hmi : m.1 ≤ i.1 <;> simp only[hmi,↓reduceIte] at h2u ⊢ <;>
      push_cast <;> linear_combination -hs1 - h2u
  rw[show (fun i => -uL w i - (t i:ℂ))=_ from funext hrel,bb,bJ hS _ hnz];dsimp only[gp,cst];split_ifs <;> simp <;> ring
 have hfpd:DifferentiableOn ℂ fp (dA 0 δ):=fun w hw =>(ay hS fun i =>(hud i w hw).sub_const _).differentiableAt.differentiableWithinAt
 let pre:ℂ→ℂ:=fun w=>(zq:ℂ)/(2*((r₀:ℂ)+w^2)*((r₀:ℂ)+w^2 - (zq:ℂ)))
 have kz:ContinuousAt pre 0:=continuousAt_const.div (by
  fun_prop) (by
  simp[hr0n.ne,sub_eq_zero.not.2 (show (r₀:ℂ)≠zq by exact_mod_cast (show r₀≠zq by linarith))])
 have hrc:∀ P:Polynomial ℂ,ContinuousAt (fun w:ℂ=>((r₀:ℂ)+w^2)*P.eval ((r₀:ℂ)+w^2)/SL w) 0 :=fun P=>(((by fun_prop:ContinuousAt (fun w:ℂ=>(r₀:ℂ)+w^2) 0)).mul
  (P.continuous.comp (continuous_const.add (continuous_pow 2))).continuousAt).div
  (hSd.continuousOn.continuousAt (dH 0 hδ))
  (hSnz 0 (dG hδ)).1
 rw[← hr0e];simp only[hBS]
 by_cases hfp0 : fp 0≠0
 · have hgpc:ContinuousAt gp 0:=ContinuousAt.comp (g:=fun v=>df B v k) (bg hS k hfp0)
    (continuousAt_pi.2 fun i=>(hud i 0 (dG hδ)).continuousAt.sub continuousAt_const)
   have hng:ContinuousAt (fun w=>gp (-w)) 0 :=ContinuousAt.comp (g:=gp) (by simpa using hgpc) continuous_neg.continuousAt
   let q1:ℂ→ℂ:=fun w=>pre w*(gp w+gp (-w)+cst)
   let q2:ℂ→ℂ:=fun w=>pre w*(((r₀:ℂ)+w^2)*LC.eval ((r₀:ℂ)+w^2)/SL w) *(gp w - gp (-w) - cst)
   have hq1c:ContinuousAt q1 0:=kz.mul ((hgpc.add hng).add continuousAt_const)
   have hq2c:ContinuousAt q2 0:=(kz.mul (hrc LC)).mul ((hgpc.sub hng).sub continuousAt_const)
   have hfn:ContinuousAt (fun w=>fp (-w)) 0:=ContinuousAt.comp (g:=fp)
    (by simpa using hfpd.continuousOn.continuousAt (dH 0 hδ))
    continuous_neg.continuousAt
   obtain⟨η,hη,hb⟩:=Metric.eventually_nhds_iff_ball.1
    (inter_mem (dH (0:ℂ) (lt_min hδ zero_lt_one))
     (inter_mem (hfn.eventually_ne (by simpa using hfp0))
      (inter_mem (hq1c.norm.eventually (gt_mem_nhds (lt_add_one ‖q1 0‖)))
       (hq2c.norm.eventually (gt_mem_nhds (lt_add_one ‖q2 0‖))))))
   refine⟨(η/2)^2,‖q1 0‖+‖q2 0‖+2,by positivity,by positivity,fun z hz hzn => ?_⟩
   obtain⟨w,hwz,hwn,hwre,hwim⟩:=c0 hz r₀
   have hwn0:w≠0:=fun h=>by simp[← hwz,h] at hz
   obtain⟨hwd1,hfnw,h1b,h2b⟩:=hb w (Metric.mem_ball.2 (by
    rw[dist_zero_right,hwn]
    exact(d5 hzn).trans_lt (by rw[ex (half_pos hη).le];linarith)))
   have hwd:=dI (min_le_left _ _) hwd1
   have h1i:1≤‖w‖⁻¹:=(one_le_inv₀ (norm_pos_iff.2 hwn0)).2
    (le_of_lt (by simpa using (Metric.mem_ball.1 hwd1).trans_le (min_le_right _ _)))
   change ‖(zq:ℂ)/(2*z*(z - (zq:ℂ)))*_‖≤_
   rw[show (zq:ℂ)/(2*z*(z - (zq:ℂ)))*_ = q1 w+q2 w/w by
    dsimp only[q1,q2,pre,gp,cst];rw[← hwz,← hueq w hwd hwre.le hwim.le,← hSeq w hwd hwre hwim,hum w hwd hfnw];field_simp [hwn0];ring]
   refine(norm_add_le _ _).trans ?_
   rw[norm_div,div_eq_mul_inv,show ‖z - (r₀:ℂ)‖^(-(1/2:ℝ))=‖w‖⁻¹ by
    rw[hwn,d9,f0 (norm_nonneg _)]]
   have :‖q1 w‖<‖q1 0‖+1:=h1b;have :‖q2 w‖<‖q2 0‖+1:=h2b
   nlinarith [norm_nonneg (q1 w),norm_nonneg (q2 w)]
 · push Not at hfp0
   have hφz:φ0=aG x t m:=(aD hx t m).2.2.2.2 φ0
    (by dsimp[φ0];split_ifs <;> constructor <;> linarith [pi_pos])
    (by rw[hBS];simpa[fp,huL0,hu₀] using hfp0)
   have hY₀:a6 x m φ0=0:=by dsimp[a6,φ0];split_ifs <;> simp
   obtain⟨Q,hLQ⟩:=Polynomial.dvd_iff_isRoot.2 ((mul_eq_zero.1
    (by simpa[← hφz,hpt₀,hY₀] using hLov m)).resolve_left hr0n.ne)
   let QC:=Q.map (algebraMap ℝ ℂ)
   have hLCw:∀ w:ℂ,LC.eval ((r₀:ℂ)+w^2)=w^2*QC.eval ((r₀:ℂ)+w^2):=fun w=>by simp[LC,QC,hLQ,Polynomial.map_mul,Polynomial.map_sub]
   have hdfp:deriv fp 0≠0:=fun hd0=>by
    set a:=x (ae m);set b:=x (aa m)
    have hba:0<b - a:=sub_pos.2 (hx.1 (eV (2*m.1)))
    let sg : ℝ:=if jb.1 % 2=0 then -1 else 1
    let ξ : ℂ:=if jb.1 % 2=0 then 1 else I
    let ang:ℝ→ℝ:=fun ψ=>φ0+sg*ψ
    let wt:ℝ→ℂ:=fun ψ=>ξ*((√(b - a)*dQ (ψ/2):ℝ):ℂ)
    have hsd:HasDerivAt (fun ψ:ℝ=>√(b - a)*dQ (ψ/2)) (√(b - a)/2) 0 :=(((hasDerivAt_id (0:ℝ)).div_const 2).sin.const_mul (√(b - a))).congr_deriv (by simp;ring)
    have hwd:HasDerivAt wt (ξ*((√(b - a)/2:ℝ):ℂ)) 0 :=(ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hsd).const_mul ξ
    have hf0:HasFDerivAt fp (0:ℂ →L[ℂ] ℂ) (wt 0):=by
     simpa[wt,hd0] using (hfpd.differentiableAt (dH 0 hδ)).hasDerivAt.hasFDerivAt
    have hfpc:HasDerivAt (fun ψ:ℝ=>fp (wt ψ)) 0 0 :=((hf0.restrictScalars ℝ).comp_hasDerivAt 0 hwd).congr_deriv rfl
    have had:HasDerivAt ang sg 0 :=(((hasDerivAt_id (0:ℝ)).const_mul sg).const_add φ0).congr_deriv (by ring)
    have hphd:DifferentiableAt ℝ (fun ψ=>av S m ((af x m (ang ψ) m).re - t m)) 0:=by
     unfold av
     have h1:=(reCLM.hasFDerivAt.comp_hasDerivAt 0
      (((aq hx m m).1 (ang 0)).scomp 0 had)).sub_const (t m)
     exact(((ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 h1).differentiableAt.const_mul _).const_add _).cexp
    have hpr:HasDerivAt (fun ψ=>av S m ((af x m (ang ψ) m).re - t m)*fp (wt ψ)) 0 0 :=(hphd.hasDerivAt.mul hfpc).congr_deriv (by simp[wt,hfp0])
    have hwc:Continuous wt:=by unfold wt;fun_prop
    have hev:∀ᶠ ψ in nhdsWithin (0:ℝ) (fc 0),(ag x t m (ang ψ):ℂ) =av S m ((af x m (ang ψ) m).re - t m)*fp (wt ψ):=by
     filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (inter_mem (Iio_mem_nhds pi_pos)
      ((hwc.continuousAt (x:=0)).preimage_mem_nhds
       (by simpa[wt] using dH (0:ℂ) hδ)))] with ψ (h1:0<ψ) ⟨h2,hwb⟩
     have h2':ψ<π:=h2
     have hang:ang ψ∈d3 0 π:=by
      dsimp[ang,φ0,sg];split_ifs <;> constructor <;> linarith
     have hs0:0≤√(b - a)*dQ (ψ/2):=mul_nonneg (es _)
      (g1 ⟨by linarith,by linarith⟩)
     have hri:0≤(wt ψ).re∧0≤(wt ψ).im:=by
      by_cases hm : jb.1 % 2=0
      · have :wt ψ=((√(b - a)*dQ (ψ/2):ℝ):ℂ):=by
         dsimp only[wt,ξ];rw[if_pos hm,one_mul]
        rw[this];exact⟨hs0,ofReal_im _ ▸ le_rfl⟩
      · have :wt ψ=I*((√(b - a)*dQ (ψ/2):ℝ):ℂ):=by
         dsimp only[wt,ξ];rw[if_neg hm]
        rw[this,I_mul_re,I_mul_im,ofReal_im,ofReal_re,neg_zero];exact⟨le_rfl,hs0⟩
     have h2c:dX ψ=1 - 2*dQ (ψ/2)^2:=by
      have := Real.cos_two_mul' (ψ/2);rw[show 2*(ψ/2)=ψ by ring] at this
      linarith [ie (ψ/2)]
     have hsq:(r₀:ℂ)+wt ψ^2=(dd x m (ang ψ):ℂ):=by
      have hsp:(√(b - a)*dQ (ψ/2))^2=(b - a)*dQ (ψ/2)^2:=by
       rw[mul_pow,eD hba.le]
      rw[← hpt₀];dsimp only[wt,ξ,ang,φ0,sg];split_ifs
      · rw[one_mul,← ofReal_pow,hsp,← ofReal_add];congr 1
        dsimp only[dd];change (a+b)/2+(b - a)/2*dX π+_ =(a+b)/2+(b - a)/2*dX (π + -1*ψ)
        rw[ga,show π + -1*ψ=π - ψ by ring,ji,h2c];ring
      · rw[mul_pow,I_sq,← ofReal_pow,hsp,neg_one_mul,← ofReal_neg,← ofReal_add];congr 1
        dsimp only[dd];change (a+b)/2+(b - a)/2*dX 0+_ =(a+b)/2+(b - a)/2*dX (0+1*ψ)
        rw[fR,show 0+1*ψ=ψ by ring,h2c];ring
     have hu1:=hueq (wt ψ) hwb hri.1 hri.2;rw[hsq] at hu1
     rw[(au hx t m).1,hBS];congr 2;ext i
     rw[(aq hx m i).2.2.2.2.1 _ hang,congrFun hu1 i]
    have hdl:HasDerivAt (fun ψ:ℝ=>(ag x t m (ang ψ):ℂ))
     ((deriv (ag x t m) φ0*sg:ℝ):ℂ) 0 :=
     ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
      ((show HasDerivAt (ag x t m) _ (ang 0) by
       simpa[ang] using ((au hx t m).2.2.2.2.2.1 φ0).hasDerivAt).comp 0 had)
    have h0e:deriv (ag x t m) φ0*sg=0:=ofReal_eq_zero.1
     ((hdl.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 0)).symm.trans
      (((hpr.hasDerivWithinAt).congr_of_eventuallyEq hev (by
       have hoa:af x m φ0=Z x (r₀:ℂ):=funext hu₀
       simp[ang,wt,(au hx t m).1 φ0,hBS,fp,huL0,hoa,B,S])).derivWithin
       (uniqueDiffWithinAt_Ioi 0)))
    exact(hφz ▸ (aD hx t m).2.2.2.1)
     ((mul_eq_zero.1 h0e).resolve_right (by dsimp[sg];split_ifs <;> norm_num))
   obtain⟨qf,hqfd,hqfd0,hqfe⟩:=bQ hδ hfpd hfp0
   simp only[sub_zero] at hqfe
   obtain⟨δ1,hδ1,hb1⟩:=Metric.eventually_nhds_iff_ball.1
    (inter_mem (dH (0:ℂ) hδ)
     ((hqfd.continuousOn.continuousAt (dH 0 hδ)).eventually_ne
      (hqfd0.symm ▸ hdfp)))
   let H:ℂ→ℂ:=fun w=>deriv (fun ζ=>de B
    (dK (fun i=>uL w i - (t i:ℂ)) k ζ)) (uL w k - (t k:ℂ))/qf w
   have hHd:DifferentiableOn ℂ H (dA 0 δ1):=fun w hw =>((bm hS k el (hb1 w hw).1
    fun i ζ hζ=>((hud i ζ hζ).sub_const _).differentiableAt.differentiableWithinAt).div
    (hqfd.differentiableAt (Metric.isOpen_ball.mem_nhds (hb1 w hw).1))
    (hb1 w hw).2).differentiableWithinAt
   obtain⟨K,hKd,_,hKe⟩:=bQ hδ1
    (hHd.sub (hHd.comp differentiable_neg.differentiableOn fun w hw=>by simpa using hw))
    (by simp)
   simp only[sub_zero] at hKe
   let Ψ:ℂ→ℂ:=fun w=>pre w*((K w+cst) +((r₀:ℂ)+w^2)*QC.eval ((r₀:ℂ)+w^2)/SL w*(H w+H (-w) - w*cst))
   have hHc:ContinuousAt H 0:=hHd.continuousOn.continuousAt (dH 0 hδ1)
   have hΨc:ContinuousAt Ψ 0:=kz.mul
    (((hKd.continuousOn.continuousAt (dH 0 hδ1)).add continuousAt_const).add
     ((hrc QC).mul ((hHc.add (ContinuousAt.comp (g:=H) (by simpa using hHc)
      continuous_neg.continuousAt)).sub (continuousAt_id.mul continuousAt_const))))
   obtain⟨η,hη,hb⟩:=Metric.eventually_nhds_iff_ball.1
    (inter_mem (dH (0:ℂ) (lt_min hδ1 zero_lt_one))
     (hΨc.norm.eventually (gt_mem_nhds (lt_add_one ‖Ψ 0‖))))
   refine⟨(η/2)^2,‖Ψ 0‖+1,by positivity,by positivity,fun z hz hzn => ?_⟩
   obtain⟨w,hwz,hwn,hwre,hwim⟩:=c0 hz r₀
   have hzr:z - (r₀:ℂ)≠0:=fun h=>by simp[sub_eq_zero.1 h] at hz
   have hwn0:w≠0:=fun h=>hzr (by simp[← hwz,h])
   obtain⟨hwm,hΨb⟩:=hb w (Metric.mem_ball.2 (by
    rw[dist_zero_right,hwn]
    exact(d5 hzn).trans_lt (by rw[ex (half_pos hη).le];linarith)))
   have hw1:=dI (min_le_left _ _) hwm
   have hnw1 : -w∈dA 0 δ1:=by simpa using hw1
   have hwd:=(hb1 w hw1).1
   have hgpe:∀ ζ:ℂ,ζ∈dA (0:ℂ) δ1→ζ≠0→gp ζ=H ζ/ζ:=fun ζ hζ hn=>by
    dsimp only[gp,H,df];change _/fp ζ=_
    rw[hqfe ζ];field_simp [hn,(hb1 ζ hζ).2]
   change ‖(zq:ℂ)/(2*z*(z - (zq:ℂ)))*_‖≤_
   rw[show (zq:ℂ)/(2*z*(z - (zq:ℂ)))*_ = Ψ w by
    dsimp only[Ψ,pre];rw[← hwz,← hueq w hwd hwre.le hwim.le,← hSeq w hwd hwre hwim,hum w hwd (by
     have hf':fp (-w)≠0:=by rw[hqfe (-w)];exact mul_ne_zero (neg_ne_zero.2 hwn0) (hb1 (-w) hnw1).2
     exact hf'),hLCw w]
    change pre w*((gp w+(gp (-w)+cst)) +((r₀:ℂ)+w^2)*(w^2*QC.eval ((r₀:ℂ)+w^2))/(w*SL w) *(gp w - (gp (-w)+cst)))=_
    rw[hgpe w hw1 hwn0,hgpe (-w) hnw1 (neg_ne_zero.2 hwn0),
     show H w/w+(H (-w) / -w+cst)=K w+cst by
      rw[div_neg,show H w/w+(-(H (-w)/w)+cst)=(H w - H (-w))/w+cst by ring,
       show H w - H (-w)=w*K w from hKe w,mul_div_cancel_left₀ _ hwn0]]
    rw[show H w/w - (H (-w) / -w+cst)=(H w+H (-w) - w*cst)/w by
     rw[div_neg];field_simp [hwn0];ring,
     show ((r₀:ℂ)+w^2)*(w^2*QC.eval ((r₀:ℂ)+w^2))/(w*SL w) *((H w+H (-w) - w*cst)/w) =((r₀:ℂ)+w^2)*QC.eval ((r₀:ℂ)+w^2)/SL w *(H w+H (-w) - w*cst) by
      have hSn0:=(hSnz w hwd).1;field_simp [hwn0,hSn0]]]
   have hwle1:‖w‖≤1:=le_of_lt (by simpa using (Metric.mem_ball.1 hwm).trans_le (min_le_right _ _))
   have h1r:1≤‖z - (r₀:ℂ)‖^(-(1/2:ℝ)):=hZ
    (norm_pos_iff.2 hzr) (by rw[← hwz,add_sub_cancel_left,norm_pow];nlinarith [norm_nonneg w])
    (by norm_num)
   exact(le_of_lt hΨb).trans (by simpa using mul_le_mul_of_nonneg_left h1r (by positivity:0≤‖Ψ 0‖+1))
lemma bT {g:ℕ} {x:Fin (2*g)→ℝ} (hx:ad x)
 {zq:ℝ} (hzq:0<zq) {sgn:ℝ} (hsgn:sgn=1∨sgn = -1) (t:Fin g→ℝ) (k:Fin g) :
 (-1:ℝ)^(g - k.1+1) *(∫ φ in (0:ℝ)..π,zq*(aX x zq sgn t).eval (dd x k φ) /((dd x k φ - zq)*dh x k φ)) = -(aM (dl x)
  (dg fun j => -sgn*ac x zq j) (dg t) k).re:=by
 have hgp:0 < g:=gk fun h=>by subst h;exact Fin.elim0 k
 let S:=di x
 have hS:=aB hx
 have hBS:dl x=ab (di x):=(aC x hx).2.2.2.2.1
 let B:=ab S
 set L:=aX x zq sgn t
 obtain⟨hLdeg,hLzq,hLov⟩:=bW hx hzq sgn t
 let LC:=L.map (algebraMap ℝ ℂ)
 let lgp:ℂ→ℂ:=fun z=>df B (fun i=>Z x z i - (t i:ℂ)) k
 let lgm:ℂ→ℂ:=fun z=>df B (fun i => -Z x z i - (t i:ℂ)) k
 let Φ:ℂ→ℂ:=fun z=>(zq:ℂ)/(2*z*(z - (zq:ℂ))) *((lgp z+lgm z)+z*LC.eval z/aQ x z*(lgp z - lgm z))
 let p:Fin (2*g+2)→ℝ:=jl (O x) zq
 have hp:StrictMono p:=fun i j hij=>by
  revert hij;refine fl (fun h=>(not_lt_of_ge (gG j) h).elim)
   (fun i'=>fl (fun _=>by
    simpa[p] using lt_of_le_of_lt (((ax hx).monotone (gG i')).trans_eq (az x)) hzq)
    (fun j' hij=>by simpa only[p,eX] using ax hx (Fin.castSucc_lt_castSucc_iff.1 hij)) j) i
 let g0:ℝ:=(df B (dg t) k).re
 let gq:ℝ := -(df B (dg fun i=>t i - sgn*ac x zq i) k).re
 let res:Fin (2*g+2)→ℝ:=fun j =>if j.1=2*g then g0 else if j.1=2*g+1 then gq else 0
 let gbd : ℝ→ℝ:=fun u=>if u∈ey (x (ae k)) (x (aa k)) then
  -π*(zq*L.eval u/(u - zq))/a6 x k (bB x k u) else 0
 let Ik:ℝ:=(-1:ℝ)^(g - k.1+1) *∫ φ in (0:ℝ)..π,zq*L.eval (dd x k φ)/((dd x k φ - zq)*dh x k φ)
 let J : Fin (2*g+1)→ℝ:=fun j=>if j.1=2*k.1 then π*Ik else 0
 have hUo:IsOpen {z:ℂ | 0<z.im}:=isOpen_lt continuous_const continuous_im
 have hΦd:∀ z:ℂ,0<z.im→DifferentiableAt ℂ Φ z:=fun z hz=>by
  obtain⟨h1n,h2n⟩:=(bS hx t).2.2.1 z hz;rw[hBS] at h1n h2n
  have h1:=aJ hS k hUo hz
   (fun i _ hw=>((aY hx i hw).sub_const _).differentiableAt.differentiableWithinAt) h1n
  have h2:=aJ hS k hUo hz
   (fun i _ hw=>((aY hx i hw).neg.sub_const _).differentiableAt.differentiableWithinAt) h2n
  exact((differentiableAt_const (zq:ℂ)).div (by
   fun_prop:DifferentiableAt ℂ (fun w:ℂ=>2*w*(w - (zq:ℂ))) z) (mul_ne_zero
   (mul_ne_zero two_ne_zero fun h=>by simp[h] at hz)
   (sub_ne_zero.2 fun h=>by simp[h] at hz))).mul ((h1.add h2).add
    (((differentiableAt_id.mul (bK LC _)).div
     (ar x fun _=>Complex.mem_slitPlane_iff.2 (Or.inr (by simp[hz.ne'])))
     (aF x z)).mul (h1.sub h2)))
 have hΦi:∃ Ri Ci:ℝ,1≤Ri∧0<Ci∧∀ z:ℂ,0<z.im→Ri≤‖z‖ →‖Φ z‖≤Ci*‖z‖^(-(3/2:ℝ)):=by
  have hlb:∀ s0:ℝ,∃ R1 M1:ℝ,1≤R1∧0<M1∧∀ z:ℂ,0<z.im→R1≤‖z‖ →‖df B (fun i=>(s0:ℂ)*Z x z i - (t i:ℂ)) k‖≤M1:=fun s0=>by
   let v₀:Fin g→ℝ:=fun i=>s0/2 - t i
   obtain⟨δ,hδ,hb⟩:=Metric.eventually_nhds_iff_ball.1
    ((bg hS k (aT hS v₀).2.2).norm.eventually
     (gt_mem_nhds (lt_add_one ‖df B (dg v₀) k‖)))
   choose Rf Cf _ hCf hdec using fun i:Fin g=>bU x i
   have hne:(dO:Finset (Fin g)).Nonempty:=⟨k,dx k⟩
   let Cm:=Finset.univ.sup' hne Cf
   refine⟨max 1 (max (Finset.univ.sup' hne Rf) (((1 + |s0|)*(1+Cm)/δ)^2+1)),‖df B (dg v₀) k‖+1,le_max_left _ _,by positivity,fun z hz hzn=>le_of_lt (hb _ (Metric.mem_ball.2 ((dist_pi_lt_iff hδ).2 fun i => ?_)))⟩
   have hzp:0<‖z‖:=lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hzn)
   have hd1:=hdec i z hz.le ((gy Rf (dx i)).trans
    ((le_max_left _ _).trans ((le_max_right _ _).trans hzn)))
   rw[f0 hzp.le,← d9] at hd1
   have hCm:0 < Cm:=lt_of_lt_of_le (hCf k) (gy Cf (dx k))
   have hci:Cf i≤Cm:=gy Cf (dx i)
   rw[dist_eq_norm,show (s0:ℂ)*Z x z i - (t i:ℂ) - dg v₀ i =
    (s0:ℂ)*(Z x z i - 1/2) by simp[dg,v₀];ring,
    norm_mul,norm_real,dF]
   have hCp:0≤1+Cm:=by linarith
   have h1c:Cf i≤1+Cm:=by linarith
   have hs0p:0≤1 + |s0| := by positivity
   refine(mul_le_mul (by
    linarith) (hd1.trans (mul_le_mul_of_nonneg_right
    h1c (by positivity))) (norm_nonneg _) hs0p).trans_lt ?_
   have hsq:(1 + |s0|)*(1+Cm)/δ<√‖z‖:=iu
    (by linarith [(le_max_right _ _).trans ((le_max_right _ _).trans hzn)])
   rw[← mul_assoc,← div_eq_mul_inv,div_lt_iff₀ (Real.sqrt_pos.2 hzp)]
   rw[div_lt_iff₀ hδ] at hsq;linarith
  obtain⟨R1,M1,hR₁,hM₁,hb1⟩:=hlb 1;obtain⟨R2,M2,_,hM2,hb2⟩:=hlb (-1)
  obtain⟨CL,hCL,hLb⟩:=cS LC g
   (hLdeg.imp (fun h=>by dsimp only[LC,L];rw[h,Polynomial.map_zero])
    fun h=>Polynomial.natDegree_map_le.trans h)
  obtain⟨RY,cY,_,hcY,hYb⟩:=cQ x
  refine⟨max (max R1 R2) (max RY (2*zq+1)),zq*(M1+M2)*(1+CL/cY),hR₁.trans ((le_max_left _ _).trans (le_max_left _ _)),by positivity,fun z hz hzn => ?_⟩
  have hz1:1≤‖z‖:=hR₁.trans ((le_max_left _ _).trans ((le_max_left _ _).trans hzn))
  have hzn0:z≠0:=norm_pos_iff.1 (by linarith)
  have hq2:‖z‖/2≤‖z - (zq:ℂ)‖:=by
   have := norm_sub_norm_le z (zq:ℂ);rw[norm_real,dL hzq.le] at this
   linarith [(le_max_right _ _).trans ((le_max_right _ _).trans hzn)]
  have hpre:‖(zq:ℂ)/(2*(z - (zq:ℂ)))‖≤zq*‖z‖⁻¹:=by
   rw[norm_div,norm_mul,norm_real,dL hzq.le,eI,div_le_iff₀ (by linarith)]
   simpa[inv_mul_cancel_right₀ (norm_ne_zero_iff.2 hzn0)] using
    mul_le_mul_of_nonneg_left (by linarith:‖z‖≤2*‖z - (zq:ℂ)‖)
     (by positivity:0≤zq*‖z‖⁻¹)
  have h1m:‖lgp z‖≤M1:=by
   simpa[lgp] using hb1 z hz ((le_max_left _ _).trans ((le_max_left _ _).trans hzn))
  have h2m:‖lgm z‖≤M2:=by
   simpa[lgm] using hb2 z hz ((le_max_right _ _).trans ((le_max_left _ _).trans hzn))
  have hYlo:=hYb z ((le_max_left _ _).trans ((le_max_right _ _).trans hzn))
  have hrat:‖LC.eval z‖/‖aQ x z‖≤CL/cY*‖z‖^(-(1/2:ℝ)):=by
   rw[div_le_iff₀ (lt_of_lt_of_le (by positivity) hYlo)]
   refine(hLb z hz1).trans ?_
   rw[show CL*‖z‖^g=CL/cY*‖z‖^(-(1/2:ℝ))*(cY*‖z‖^((g:ℝ)+1/2)) by
    rw[show CL/cY*‖z‖^(-(1/2:ℝ))*(cY*‖z‖^((g:ℝ)+1/2)) =
     CL/cY*cY*(‖z‖^(-(1/2:ℝ))*‖z‖^((g:ℝ)+1/2)) by ring,
     div_mul_cancel₀ _ hcY.ne',← fh (by linarith),
     show -(1/2:ℝ)+((g:ℝ)+1/2)=(g:ℝ) by ring,fN]]
   exact mul_le_mul_of_nonneg_left hYlo (by positivity)
  have hr1:‖z‖⁻¹≤‖z‖^(-(1/2:ℝ)):=by
   rw[← gB];exact gv hz1 (by norm_num)
  have hrm:‖z‖⁻¹*‖z‖^(-(1/2:ℝ))=‖z‖^(-(3/2:ℝ)):=by
   rw[← gB,← fh (by linarith)];norm_num
  rw[show Φ z=(zq:ℂ)/(2*(z - (zq:ℂ)))*(z⁻¹*(lgp z+lgm z) +
   LC.eval z/aQ x z*(lgp z - lgm z)) by dsimp[Φ];field_simp [hzn0],norm_mul]
  have hs1:‖z⁻¹*(lgp z+lgm z)‖≤‖z‖^(-(1/2:ℝ))*(M1+M2):=by
   rw[norm_mul,norm_inv];exact mul_le_mul hr1 ((norm_add_le _ _).trans (by linarith))
    (norm_nonneg _) (by positivity)
  have hs2:‖LC.eval z/aQ x z*(lgp z - lgm z)‖ ≤CL/cY*‖z‖^(-(1/2:ℝ))*(M1+M2):=by
   rw[norm_mul,norm_div];exact mul_le_mul hrat ((norm_sub_le _ _).trans (by linarith))
    (norm_nonneg _) (by positivity)
  refine(mul_le_mul hpre ((norm_add_le _ _).trans (add_le_add hs1 hs2))
   (norm_nonneg _) (by positivity)).trans_eq ?_
  rw[show zq*‖z‖⁻¹*(‖z‖^(-(1/2:ℝ))*(M1+M2) +CL/cY*‖z‖^(-(1/2:ℝ))*(M1+M2)) =
   zq*(M1+M2)*(1+CL/cY)*(‖z‖⁻¹*‖z‖^(-(1/2:ℝ))) by ring,hrm]
 have hΦr:∃ η0 C₀:ℝ,0<η0∧0<C₀∧∀ (j:Fin (2*g+2)) (z:ℂ),0<z.im →‖z - (p j:ℂ)‖≤η0 →‖Φ z - (res j:ℂ)/(z - (p j:ℂ))‖≤C₀*‖z - (p j:ℂ)‖^(-(1/2:ℝ)):=by
  have he:∀ j:Fin (2*g+2),∃ ηj>0,∃ Cj>0,∀ z:ℂ,0<z.im →‖z - (p j:ℂ)‖≤ηj →‖Φ z - (res j:ℂ)/(z - (p j:ℂ))‖≤Cj*‖z - (p j:ℂ)‖^(-(1/2:ℝ)):=fun j=>by
   by_cases h1 : j.1=2*g+1
   · rw[show p j=zq by rw[show j=eA _ from eK h1];simp[p],
      show res j=gq by simp[res,h1]]
     obtain⟨η,C,hη,hC,hb⟩:=c9 hx hzq hsgn t k hLzq
     exact⟨η,hη,C,hC,by simpa only[hBS] using hb⟩
   · by_cases h0 : j.1=2*g
     · rw[show p j=0 by rw[show j=(eA (2*g)).castSucc from eK h0];simp[p,az],
        show res j=g0 by simp[res,h0]]
       obtain⟨η,C,hη,hC,hb⟩:=c5 hx hzq t k L
       exact⟨η,hη,C,hC,by simpa only[hBS,ofReal_zero,sub_zero] using hb⟩
     · have hlt:j.1<2*g:=by omega
       let sj:Fin (2*g+1):=⟨j.1,by omega⟩
       have hpj:p j=x ⟨j.1,hlt⟩:=(congrArg p (show j=sj.castSucc from eK rfl)).trans
        ((eX _ _ _).trans (an x (s:=sj) hlt))
       rw[hpj,
        show res j=0 by simp[res,h0,h1]]
       obtain⟨η,C,hη,hC,hb⟩:=cZ hx hzq t k hLov ⟨j.1,hlt⟩
       exact⟨η,hη,C,hC,by simpa only[hBS,ofReal_zero,zero_div,sub_zero] using hb⟩
  choose ηf hηf Cf hCf hbf using he
  have hne:(dO:Finset (Fin (2*g+2))).Nonempty:=Finset.univ_nonempty
  exact⟨Finset.univ.inf' hne ηf,Finset.univ.sup' hne Cf,(gg hne).2 fun j _=>hηf j,lt_of_lt_of_le (hCf 0) (gy Cf (dx 0)),fun j z hz hzn =>(hbf j z hz (hzn.trans (gz ηf (dx j)))).trans
   (mul_le_mul_of_nonneg_right (gy Cf (dx j)) (by positivity))⟩
 have hrim:∀ u:ℝ,(∀ j,u≠p j) →de B (fun i=>Z x (u:ℂ) i - (t i:ℂ))≠0 →de B (fun i => -Z x (u:ℂ) i - (t i:ℂ))≠0 →∀ Yv:ℂ,Tendsto (fun ε:ℝ=>aQ x ((u:ℂ)+I*(ε:ℂ)))
  (𝓝[>] 0) (𝓝 Yv)→Yv≠0 →
  ((zq:ℂ)/(2*(u:ℂ)*((u:ℂ) - (zq:ℂ)))*((lgp (u:ℂ)+lgm (u:ℂ)) +(u:ℂ)*LC.eval (u:ℂ)/Yv*(lgp (u:ℂ) - lgm (u:ℂ)))).im=gbd u :=
  fun u hup h1n h2n Yv hYt hYvn=>by
   have hunb:∀ s,u≠O x s:=fun s h=>hup s.castSucc (by simp[p,h])
   have hun0:u≠0:=by simpa[az] using hunb (eA (2*g))
   have hunq:u≠zq:=fun h=>hup (eA (2*g+1)) (by simp[p,h])
   rw[show (zq:ℂ)/(2*(u:ℂ)*((u:ℂ) - (zq:ℂ))) =
    ((zq/(2*u*(u - zq)):ℝ):ℂ) by push_cast;rfl,show LC.eval (u:ℂ)=((L.eval u:ℝ):ℂ) from cs L u]
   by_cases hov : ∃ m : Fin g,u∈ey (x (ae m)) (x (aa m))
   · obtain⟨m,hmu⟩:=hov
     obtain⟨hφ,hpt⟩:=cw hmu
     have hYv:Yv=(a6 x m (bB x m u):ℂ):=tendsto_nhds_unique hYt (by simpa[hpt] using cm hx m hφ)
     have hlg_im:∀ (s0:ℤ),(s0=1∨s0 = -1) →de B (fun i=>(s0:ℂ)*Z x (u:ℂ) i - (t i:ℂ))≠0 →(df B (fun i=>(s0:ℂ)*Z x (u:ℂ) i - (t i:ℂ)) k).im =if k=m then -(s0 : ℝ)*π else 0:=fun s0 hs0 hnz=>by
      have hc:starRingEnd ℂ (df B
       (fun i=>(s0:ℂ)*Z x (u:ℂ) i - (t i:ℂ)) k) =
       df B (fun i=>(s0:ℂ)*Z x (u:ℂ) i - (t i:ℂ)) k +
        if k=m then 2*(π : ℂ)*I*(s0 : ℂ) else 0:=by
       rw[b5 hS,show (fun i=>starRingEnd ℂ
        ((s0:ℂ)*Z x (u:ℂ) i - (t i:ℂ))) =
        fun i=>((s0:ℂ)*Z x (u:ℂ) i - (t i:ℂ)) +
         ∑ l,B i l*((if l=m then -s0 else 0 : ℤ) : ℂ) from funext fun i=>by
        have hBs:S m i=S i m:=Matrix.IsSymm.apply hS.1 i m
        have him:=(ah hx i).2.2.1 m u ⟨hmu.1.le,hmu.2.le⟩
        simp[B,ab,Complex.ext_iff,him,← hBs];ring,
        bJ hS _ hnz]
       split_ifs <;> simp <;> ring
      have := congrArg eP hc;split_ifs at this ⊢ <;> simp at this <;> linarith
     have hp_im : (lgp (u : ℂ)).im=if k=m then -π else 0:=by
      simpa[lgp] using hlg_im 1 (Or.inl rfl) (by simpa using h1n)
     have hm_im : (lgm (u : ℂ)).im=if k=m then π else 0:=by
      simpa[lgm] using hlg_im (-1) (Or.inr rfl) (by simpa using h2n)
     rw[hYv,show (u:ℂ)*((L.eval u:ℝ):ℂ)/(a6 x m (bB x m u):ℂ) =
      ((u*L.eval u/a6 x m (bB x m u):ℝ):ℂ) by push_cast;rfl]
     simp only[mul_im,ofReal_re,ofReal_im,zero_mul,add_zero,add_im,sub_im,hp_im,hm_im]
     by_cases hkm : k=m
     · subst hkm;simp only[↓reduceIte,gbd,if_pos hmu]
       have hY0:a6 x k (bB x k u)≠0:=fun h=>hYvn (by simp[hYv,h])
       field_simp [hun0,sub_ne_zero.2 hunq,hY0];ring
     · have hnu:u∉ey (x (ae k)) (x (aa k)):=fun hk=>by
        rcases lt_or_gt_of_ne hkm with h | h
        · linarith [hk.2,hmu.1,hx.1 (show aa k < ae m from Fin.lt_def.2
           (by dsimp[ae,aa];change k.1<m.1 at h;omega))]
        · linarith [hmu.2,hk.1,hx.1 (show aa m < ae k from Fin.lt_def.2
           (by dsimp[ae,aa];change m.1<k.1 at h;omega))]
       simp only[if_neg hkm,gbd,if_neg hnu];ring
   · rw[show gbd u=0 from if_neg fun h=>hov ⟨k,h⟩]
     rcases lt_or_gt_of_ne hun0 with hun | hup'
     · obtain⟨⟨m',hm'⟩,h2re⟩:=c2 hx hgp hun hunb hov
       choose nv hnv using h2re
       have hc:starRingEnd ℂ (lgp (u:ℂ))=lgm (u:ℂ):=by
        dsimp[lgp,lgm];rw[b5 hS,show (fun i=>starRingEnd ℂ
         (Z x (u:ℂ) i - (t i:ℂ))) =
         fun i=>(-Z x (u:ℂ) i - (t i:ℂ))+(nv i:ℂ) from funext fun i=>by
          apply en <;> simp[← hnv i];ring,bb]
       have hYr:Yv.re=0:=by
        rw[tendsto_nhds_unique hYt (be x u hunb),hm',pow_add,pow_mul,I_sq,pow_one,mul_comm _ I,mul_assoc]
        rcases neg_one_pow_eq_or ℂ m' with h | h <;> simp[h]
       have h1:(lgp (u:ℂ)+lgm (u:ℂ)).im=0:=by rw[← hc];simp
       have h2:(lgp (u:ℂ) - lgm (u:ℂ)).re=0:=by rw[← hc];simp
       rw[mul_im,ofReal_im,zero_mul,add_zero,add_im,h1,zero_add,← ofReal_mul,
        show ((u*L.eval u:ℝ):ℂ)/Yv*(lgp (u:ℂ) - lgm (u:ℂ)) =
         ((u*L.eval u:ℝ):ℂ)*((lgp (u:ℂ) - lgm (u:ℂ))/Yv) by ring,
        mul_im,ofReal_im,zero_mul,add_zero,Complex.div_im,h2,hYr];ring
     · have hur:∀ i,Z x (u:ℂ) i=(ac x u i:ℂ):=fun i=>(ah hx i).2.1 u hup'.le
       have h1:(lgp (u:ℂ)).im=0:=by
        convert bz hS (fun i=>ac x u i - t i) k using 3
        ext i;simp[hur i,dg]
       have h2:(lgm (u:ℂ)).im=0:=by
        convert bz hS (fun i => -ac x u i - t i) k using 3
        ext i;simp[hur i,dg]
       have hYi:Yv.im=0:=by
        rw[tendsto_nhds_unique hYt (be x u hunb),Finset.card_eq_zero.2
         (Finset.filter_eq_empty_iff.2 fun s _=>not_lt.2 ((((ax hx).monotone (gG s)).trans_eq (az x)).trans hup'.le)),
         pow_zero,one_mul,ofReal_im]
       simp[← ofReal_mul,Complex.div_im,hYi,h1,h2]
 have hΦl:∀ r₀:ℝ,(∀ j,r₀≠p j)→∃ (δ:ℝ) (G:ℂ→ℂ),0<δ ∧ContinuousOn G (dA (r₀:ℂ) δ) ∧(∀ z∈dA (r₀:ℂ) δ,0<z.im→Φ z=G z) ∧(∀ u:ℝ,(u:ℂ)∈dA (r₀:ℂ) δ→(G (u:ℂ)).im=gbd u):=fun r₀ hrp=>by
  have hnb:∀ s,r₀≠O x s:=fun s h=>hrp s.castSucc (by simp[p,h])
  have hr0:r₀≠0:=by simpa[az] using hnb (eA (2*g))
  have hrq:r₀≠zq:=fun h=>hrp (eA (2*g+1)) (by simp[p,h])
  obtain⟨δ,YL,uL,hδ,hYd,hud,hYnz,hYeq,hueq⟩:=bE hx hnb
  have j2:∀ u:ℝ,(u:ℂ)∈dA (r₀:ℂ) δ →Tendsto (fun ε:ℝ=>aQ x ((u:ℂ)+I*(ε:ℂ)))
   (𝓝[>] 0) (𝓝 (YL (u:ℂ))):=fun u hzd =>
   (by
    have h0:(u:ℂ)+I*((0:ℝ):ℂ)=u:=by simp
    have hc:ContinuousAt (fun ε:ℝ=>YL ((u:ℂ)+I*(ε:ℂ))) 0 :=ContinuousAt.comp (g:=YL) (f:=fun ε:ℝ=>(u:ℂ)+I*(ε:ℂ))
     (by rw[h0];exact hYd.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hzd)) (by fun_prop)
    have ht:Tendsto (fun ε:ℝ=>YL ((u:ℂ)+I*(ε:ℂ))) (𝓝[>] 0)
     (𝓝 (YL (u:ℂ))):=by simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    exact ht.congr' (Eventually.mono
    (Ioo_mem_nhdsGT (sub_pos.2 (Metric.mem_ball.1 hzd))) fun ε hε =>
    hYeq _ (Metric.mem_ball.2 ((dist_triangle _ (u:ℂ) _).trans_lt
     (by simpa[dist_eq_norm,abs_of_pos hε.1] using lt_sub_iff_add_lt.1 hε.2)))
     (by simp[hε.1])))
  have htm:∀ s0:ℝ,s0=1∨s0 = -1→∃ (η:ℝ) (T:ℂ→ℂ),0<η∧η≤δ ∧ContinuousOn T (dA (r₀:ℂ) η) ∧(∀ z∈dA (r₀:ℂ) η,de B (fun i=>(s0:ℂ)*uL z i - (t i:ℂ))≠0 →T z=(1+(s0:ℂ)*(z*LC.eval z/YL z)) *df B (fun i=>(s0:ℂ)*uL z i - (t i:ℂ)) k) ∧(∀ z∈dA (r₀:ℂ) η,z≠(r₀:ℂ) →
   de B (fun i=>(s0:ℂ)*uL z i - (t i:ℂ))≠0):=fun s0 hs0=>by
   let fs:ℂ→ℂ:=fun z=>de B (fun i=>(s0:ℂ)*uL z i - (t i:ℂ))
   let A:ℂ→ℂ:=fun z=>1+(s0:ℂ)*(z*LC.eval z/YL z)
   have hfsd:DifferentiableOn ℂ fs (dA (r₀:ℂ) δ):=fun z hz =>(ay hS fun i =>((hud i z hz).const_mul _).sub_const _).differentiableAt.differentiableWithinAt
   have hAd:DifferentiableOn ℂ A (dA (r₀:ℂ) δ):=fun z hz =>((differentiableAt_const _).add ((differentiableAt_const _).mul
    ((differentiableAt_id.mul (bK LC _)).div
     (hYd.differentiableAt (Metric.isOpen_ball.mem_nhds hz))
     (hYnz z hz).1))).differentiableWithinAt
   by_cases hnz : fs (r₀ : ℂ)≠0
   · obtain⟨η,hη,hb⟩:=Metric.eventually_nhds_iff_ball.1
      (inter_mem (dH (r₀:ℂ) hδ)
       ((hfsd.continuousOn.continuousAt (dH _ hδ)).eventually_ne hnz))
     refine⟨min η δ,fun z=>A z*df B (fun i=>(s0:ℂ)*uL z i - (t i:ℂ)) k,lt_min hη hδ,min_le_right _ _,fun z hz => ?_,fun _ _ _=>rfl,fun z hz _=>(hb z (dI (min_le_left _ _) hz)).2⟩
     have hzd:=dI (min_le_right _ _) hz
     exact((hAd.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hzd)).mul
      ((bg hS k
       (hb z (dI (min_le_left _ _) hz)).2).comp (continuousAt_pi.2 fun i =>
       ((hud i z hzd).continuousAt.const_mul _).sub continuousAt_const))).continuousWithinAt
   · push Not at hnz
     have hur0:=hueq (r₀:ℂ) (dG hδ) (by simp)
     obtain⟨m,hmr⟩:∃ m:Fin g,r₀∈d3 (x (ae m)) (x (aa m)):=by
      by_contra hno;push Not at hno
      have ha:=(bS hx t).2.2.2 r₀ hno;rw[hBS] at ha
      rcases hs0 with rfl | rfl <;> [exact ha.1 (by simpa[fs,hur0] using hnz);
       exact ha.2 (by simpa[fs,hur0] using hnz)]
     have hmo:r₀∈ey (x (ae m)) (x (aa m)):=⟨lt_of_le_of_ne hmr.1 fun h=>hnb (ae m).castSucc
      (h.symm.trans (an x (s:=(ae m).castSucc) (ae m).2).symm),
      lt_of_le_of_ne hmr.2 fun h=>hnb (aa m).castSucc
       (h.trans (an x (s:=(aa m).castSucc) (aa m).2).symm)⟩
     let φ1:=bB x m r₀
     obtain⟨hφ1,hpt1⟩:=cw hmo
     have hYr0:YL (r₀:ℂ)=(a6 x m φ1:ℂ):=tendsto_nhds_unique
      (j2 r₀ (dG hδ)) (by simpa[hpt1] using cm hx m hφ1)
     have hY1c:(a6 x m φ1:ℂ)≠0:=fun h =>(hYnz _ (dG hδ)).1 (hYr0.trans h)
     let φz : ℝ:=if s0=1 then φ1 else 2*π - φ1
     have hpz:dd x m φz=r₀:=by
      dsimp[φz];split_ifs;· exact hpt1
      · exact((ao hx m).2.1 φ1).1.trans hpt1
     have hpc:Continuous fun ψ:ℝ=>(dd x m ψ:ℂ):=by unfold dd;fun_prop
     have hrel_l:∀ ψ∈d3 π (2*π),∀ i:Fin g,af x m ψ i - (t i:ℂ) =((-Z x (dd x m ψ:ℂ) i - (t i:ℂ)) +∑ l,B i l*((if l=m then (1 : ℤ) else 0 : ℤ) : ℂ)) +((if m.1 ≤ i.1 then (1 : ℤ) else 0 : ℤ) : ℂ):=fun ψ hψ i=>by
      have hBs:S m i=S i m:=Matrix.IsSymm.apply hS.1 i m
      rw[(aq hx m i).2.2.2.2.2 ψ hψ,hBS,fI m (fun l _ hl=>by simp[hl]) (by simp)]
      simp only[↓reduceIte,Int.cast_one,mul_one,B,S,ab,dY,hBs]
      ring
     let ef:ℝ→ℂ:=fun ψ=>av S m ((af x m ψ m).re - t m) *if s0=1 then 1 else
      cexp (-I*(π:ℂ)*(B m m+2*(-uL (dd x m ψ:ℂ) m - (t m:ℂ))))
     have hev:∀ᶠ ψ in 𝓝 φz,(ag x t m ψ:ℂ)=ef ψ*fs (dd x m ψ:ℂ):=by
      have hpb_ev:=(hpc.continuousAt (x:=φz)).preimage_mem_nhds
       (by rw[hpz];exact dH _ hδ)
      rcases hs0 with rfl | rfl
      · filter_upwards [Ioo_mem_nhds (by simpa[φz] using hφ1.1) (by simpa[φz] using hφ1.2),hpb_ev] with ψ hψ hpb
        rw[(au hx t m).1,hBS]
        simp only[ef,↓reduceIte,mul_one,fs,ofReal_one,one_mul,B,S]
        congr 1;exact congrArg (de _) (funext fun i=>by
         rw[(aq hx m i).2.2.2.2.1 ψ ⟨hψ.1.le,hψ.2.le⟩,hueq _ hpb (by simp)])
      · have hs1:(-1:ℝ)≠1:=by norm_num
        filter_upwards [Ioo_mem_nhds (show π < φz by simp[φz,hs1];linarith [hφ1.2])
         (show φz < 2*π by simp[φz,hs1];linarith [hφ1.1]),hpb_ev] with ψ hψ hpb
        rw[(au hx t m).1,hBS,show (fun i=>af x m ψ i - (t i:ℂ))=_
         from funext (hrel_l ψ ⟨hψ.1.le,hψ.2.le⟩),aO,
         a5 hS.1]
        have hu:=hueq _ hpb (by simp)
        simp only[ef,if_neg hs1,fs,ofReal_neg,ofReal_one,neg_one_mul,hu,mul_assoc]
        congr 2;congr 1
        rw[fI m (fun j _ hj=>by simp[hj]) (by simp),fI m (fun j _ hj=>by simp[hj]) (by simp),fI m (fun j _ hj=>by simp[hj]) (by simp)];simp[B,S]
     have hφze:φz=aG x t m:=(aD hx t m).2.2.2.2 φz
      (by
       rcases hs0 with rfl | rfl
       · simp only[φz,↓reduceIte];exact⟨hφ1.1.le,by linarith [hφ1.2,pi_pos]⟩
       · have h2:φz=2*π - φ1:=if_neg (by norm_num)
         have h1p:=hφ1.1;have h2p:=hφ1.2
         exact⟨by linarith,by linarith⟩)
      (((au hx t m).2.1 φz).1 (ofReal_eq_zero.1 (by
       simpa[hpz,hnz] using hev.self_of_nhds)))
     have hA0:A (r₀:ℂ)=0:=by
      have hL:=hLov m;rw[← hφze] at hL
      dsimp only[A];rw[cs,hYr0]
      rcases hs0 with rfl | rfl
      · dsimp only[φz] at hL;rw[if_pos rfl,hpt1] at hL
        rw[ofReal_one,one_mul,add_comm,add_eq_zero_iff_eq_neg,div_eq_iff hY1c,neg_one_mul]
        exact_mod_cast (by linarith:r₀*L.eval r₀ = -a6 x m φ1)
      · dsimp only[φz] at hL;rw[if_neg (by norm_num:(-1:ℝ)≠1),((ao hx m).2.1 φ1).1,((ao hx m).2.1 φ1).2.2,hpt1] at hL
        rw[ofReal_neg,ofReal_one,neg_one_mul,add_comm,neg_add_eq_zero,div_eq_iff hY1c,one_mul]
        exact_mod_cast (by linarith:r₀*L.eval r₀=a6 x m φ1)
     have hdf:deriv fs (r₀:ℂ)≠0:=fun hd0=>by
      have hptd:HasDerivAt (fun ψ:ℝ=>(dd x m ψ:ℂ))
       (((-((x (aa m) - x (ae m))/2*dQ φz):ℝ):ℂ)) φz :=
       (ofRealCLM.hasFDerivAt.comp_hasDerivAt φz
        (((gV φz).const_mul ((x (aa m) - x (ae m))/2)).const_add
         ((x (ae m)+x (aa m))/2))).congr_deriv (by simp[ofRealCLM_apply])
      have hf0:HasFDerivAt fs (0:ℂ →L[ℂ] ℂ) (dd x m φz:ℂ):=by
       simpa[hpz,hd0] using
        (hfsd.differentiableAt (dH _ hδ)).hasDerivAt.hasFDerivAt
      have hefd:DifferentiableAt ℝ ef φz:=by
       have ha:=(reCLM.hasFDerivAt.comp_hasDerivAt φz
        ((aq hx m m).1 φz)).sub_const (t m)
       have h1:DifferentiableAt ℝ
        (fun ψ=>av S m ((af x m ψ m).re - t m)) φz :=
        ((((ofRealCLM.hasFDerivAt.comp_hasDerivAt φz ha).differentiableAt.const_mul
         _).const_add _).cexp)
       refine h1.mul ?_;split_ifs
       · exact differentiableAt_const 1
       · have hu':=((hpz ▸ (hud m _ (dG hδ)).hasFDerivAt).restrictScalars
          ℝ).comp_hasDerivAt φz hptd
         exact((((hu'.differentiableAt.neg.sub_const _).const_mul _).const_add _).const_mul _).cexp
      have hfs0:HasDerivAt (fun ψ=>fs (dd x m ψ:ℂ)) 0 φz:=by
       have h0:=HasFDerivAt.comp_hasDerivAt (f:=fun ψ:ℝ=>(dd x m ψ:ℂ))
        φz (hf0.restrictScalars ℝ) hptd
       exact h0.congr_deriv (zero_apply _)
      have hpr:HasDerivAt (fun ψ=>ef ψ*fs (dd x m ψ:ℂ)) 0 φz :=(hefd.hasDerivAt.mul hfs0).congr_deriv (by simp[hpz,hnz])
      exact(hφze ▸ (aD hx t m).2.2.2.1) (ofReal_eq_zero.1
       ((ofRealCLM.hasFDerivAt.comp_hasDerivAt φz
        ((au hx t m).2.2.2.2.2.1 φz).hasDerivAt).unique
        (hpr.congr_of_eventuallyEq hev)))
     obtain⟨qA,hqAd,_,hqAf⟩:=bQ hδ hAd hA0
     obtain⟨qF,hqFd,hqFd0,hqFf⟩:=bQ hδ hfsd hnz
     obtain⟨η,hη,hb⟩:=Metric.eventually_nhds_iff_ball.1
      (inter_mem (dH (r₀:ℂ) hδ)
       ((hqFd.continuousOn.continuousAt (dH _ hδ)).eventually_ne
        (hqFd0.symm ▸ hdf)))
     refine⟨min η δ,fun z=>qA z*deriv (fun w=>de B
      (dK (fun i=>(s0:ℂ)*uL z i - (t i:ℂ)) k w))
      ((s0:ℂ)*uL z k - (t k:ℂ))/qF z,lt_min hη hδ,min_le_right _ _,
      fun z hz => ?_,fun z hz hfn => ?_,fun z hz hne => ?_⟩
     · have hzd:=dI (min_le_right _ _) hz
       exact(((hqAd.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hzd)).mul
        (bm hS k el hzd fun i ζ hζ =>(((hud i ζ hζ).const_mul _).sub_const _).differentiableAt.differentiableWithinAt).continuousAt).div
        (hqFd.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hzd))
        (hb z (dI (min_le_left _ _) hz)).2).continuousWithinAt
     · dsimp only[df];change _ = A z*(_/fs z);rw[hqAf z,hqFf z]
       have hzr:z - (r₀:ℂ)≠0:=sub_ne_zero.2 fun h=>hfn (h ▸ hnz)
       field_simp [hzr,(hb z (dI (min_le_left _ _) hz)).2]
     · change fs z≠0;rw[hqFf z]
       exact mul_ne_zero (sub_ne_zero.2 hne) (hb z (dI (min_le_left _ _) hz)).2
  obtain⟨η1,Tp,hη₁,hη1d,hTpc,hTpe,hTpn⟩:=htm 1 (Or.inl rfl)
  obtain⟨η2,Tm,hη₂,_,hTmc,hTme,hTmn⟩:=htm (-1) (Or.inr rfl)
  let η:=min (min η1 η2) (min (|r₀| / 2) (|r₀ - zq| / 2))
  have hη:0<η:=lt_min (lt_min hη₁ hη₂)
   (lt_min (half_pos (abs_pos.2 hr0)) (half_pos (abs_pos.2 (sub_ne_zero.2 hrq))))
  have hη1:η≤η1:=(min_le_left _ _).trans (min_le_left _ _)
  have hη2:η≤η2:=(min_le_left _ _).trans (min_le_right _ _)
  have hηd:η≤δ:=hη1.trans hη1d
  have hden:∀ z∈dA (r₀:ℂ) η,z≠0∧z≠(zq:ℂ):=fun z hz=>by
   have h:=(Metric.mem_ball.1 hz).trans_le (min_le_right _ _)
   refine⟨fun h0 => ?_,fun hq => ?_⟩
   · have := h.trans_le (min_le_left _ _);simp[h0] at this;linarith [abs_pos.2 hr0]
   · have := h.trans_le (min_le_right _ _)
     rw[hq,dist_eq_norm,← ofReal_sub,norm_real,dF,abs_sub_comm] at this
     linarith [abs_pos.2 (sub_ne_zero.2 hrq)]
  let G:ℂ→ℂ:=fun z=>(zq:ℂ)/(2*z*(z - (zq:ℂ)))*(Tp z+Tm z)
  have hGc:ContinuousOn G (dA (r₀:ℂ) η):=(continuousOn_const.div (by fun_prop) fun z hz =>mul_ne_zero (mul_ne_zero two_ne_zero (hden z hz).1) (sub_ne_zero.2 (hden z hz).2)).mul
   ((hTpc.mono (dI hη1)).add (hTmc.mono (dI hη2)))
  have hGreg:∀ u:ℝ,(u:ℂ)∈dA (r₀:ℂ) η→u≠r₀→(G (u:ℂ)).im=gbd u :=fun u hu hne=>by
   have hnc:(u:ℂ)≠r₀:=ofReal_inj.not.2 hne
   have hzd:=dI hηd hu
   have hu1:=dI hη1 hu;have hu2:=dI hη2 hu
   have hn1:=hTpn _ hu1 hnc;have hn2:=hTmn _ hu2 hnc
   have huu:=hueq (u:ℂ) hzd (by simp)
   have hup:∀ j,u≠p j:=fl
    (fun h=>(hden _ hu).2 (by simp[p] at h;simp[h])) fun s h=>(hYnz _ hzd).1
     (sq_eq_zero_iff.1 ((hYnz _ hzd).2.trans (Finset.prod_eq_zero (dx s)
      (by simp[p] at h;simp[h]))))
   dsimp only[G];rw[hTpe _ hu1 hn1,hTme _ hu2 hn2]
   simp only[ofReal_one,ofReal_neg,one_mul,neg_one_mul,huu] at hn1 hn2 ⊢
   rw[show (1+(u:ℂ)*LC.eval (u:ℂ)/YL (u:ℂ))*lgp (u:ℂ) +(1 + -((u:ℂ)*LC.eval (u:ℂ)/YL (u:ℂ)))*lgm (u:ℂ) =(lgp (u:ℂ)+lgm (u:ℂ)) +
    (u:ℂ)*LC.eval (u:ℂ)/YL (u:ℂ)*(lgp (u:ℂ) - lgm (u:ℂ)) by ring]
   exact hrim u hup hn1 hn2 _ (j2 u hzd) (hYnz _ hzd).1
  have hgbdc:ContinuousAt gbd r₀:=by
   by_cases hkr : r₀∈ey (x (ae k)) (x (aa k))
   · have hpc:Continuous (dd x k):=by unfold dd;fun_prop
     have hYc:Continuous fun u=>a6 x k (bB x k u):=Continuous.comp (g:=a6 x k) (f:=bB x k)
      (by
       unfold a6 dh
       refine(continuous_const.mul (continuous_const.mul Real.continuous_sin)).mul
        (Real.continuous_sqrt.comp ((continuous_abs.comp hpc).mul
         (continuous_finsetProd _ fun s _ => ?_)))
       split_ifs <;> [exact continuous_const;exact continuous_abs.comp (hpc.sub continuous_const)])
      (by unfold bB;fun_prop)
     obtain⟨hφ,hpt⟩:=cw hkr
     have hYn:a6 x k (bB x k r₀)≠0:=fun h =>(hYnz _ (dG hδ)).1 ((tendsto_nhds_unique
      (j2 r₀ (dG hδ))
      (by simpa[hpt] using cm hx k hφ)).trans (by simp[h]))
     exact(((continuousAt_const.mul ((continuousAt_const.mul L.continuous.continuousAt).div
      (continuousAt_id.sub continuousAt_const) (sub_ne_zero.2 hrq))).div hYc.continuousAt
      hYn).congr (Eventually.mono (Ioo_mem_nhds hkr.1 hkr.2) fun u hu=>(if_pos hu).symm))
   · have hnc:r₀∉d3 (x (ae k)) (x (aa k)):=fun h=>hkr
      ⟨lt_of_le_of_ne h.1 fun e=>hnb (ae k).castSucc
       (e.symm.trans (an x (s:=(ae k).castSucc) (ae k).2).symm),
       lt_of_le_of_ne h.2 fun e=>hnb (aa k).castSucc
        (e.trans (an x (s:=(aa k).castSucc) (aa k).2).symm)⟩
     exact continuousAt_const.congr (Eventually.mono (isClosed_Icc.isOpen_compl.mem_nhds hnc)
      fun u hu=>(if_neg fun h=>hu ⟨h.1.le,h.2.le⟩).symm)
  refine⟨η,G,hη,hGc,fun z hz hzi=>by
   have hne:z≠r₀:=fun h=>by simp[h] at hzi
   have hzd:=dI hηd hz
   dsimp only[G,Φ,lgp,lgm]
   rw[hTpe z (dI hη1 hz) (hTpn z (dI hη1 hz) hne),hTme z (dI hη2 hz) (hTmn z (dI hη2 hz) hne),hYeq z hzd hzi,hueq z hzd hzi.le]
   simp only[ofReal_one,one_mul,ofReal_neg,neg_one_mul];ring,fun u hu => ?_⟩
  by_cases hur : u=r₀
  · subst hur
    exact tendsto_nhds_unique (((continuous_im.continuousAt.comp
     ((hGc.continuousAt (Metric.isOpen_ball.mem_nhds hu)).comp
      continuous_ofReal.continuousAt)).tendsto).mono_left (nhdsWithin_le_nhds (s:={u}ᶜ)))
     ((hgbdc.tendsto.mono_left nhdsWithin_le_nhds).congr' (Eventually.mono
      (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (dH u hη)))
      fun v hv=>(hGreg v (by
       have hv' : |v - u| < η:=by simpa[d7,eH] using hv.2
       rwa[d7,dist_eq_norm,← ofReal_sub,norm_real,dF]) hv.1).symm))
  · exact hGreg u hu hur
 have hout:∀ u:ℝ,u<p 0∨p (eA (2*g+1))<u→gbd u=0:=fun u hu =>if_neg fun hk=>hu.elim
  (fun hl=>by
   have h0:p 0=x ⟨0,by omega⟩:=(an x (s:=0) (by simp;omega)).trans
    (congrArg x (eK (by simp)))
   linarith [hk.1,h0,hx.1.monotone (show (⟨0,by omega⟩:Fin (2*g))≤ae k from
    Fin.le_def.2 (gF _))])
  (fun hr=>by simp[p] at hr;linarith [hk.2,hx.2 (aa k),hzq])
 have hmid:∀ j:Fin (2*g+1),Tendsto (fun η:ℝ=>∫ u in (p j.castSucc+η)..(p j.succ - η),gbd u)
  (𝓝[>] 0) (𝓝 (J j)):=fun j=>by
  have hpx:∀ (s:Fin (2*g+1)) (h:s.1<2*g),p s.castSucc=x ⟨s.1,h⟩:=fun s h=>(eX _ _ _).trans (an x (s:=s) h)
  by_cases hjk : j.1=2*k.1
  · rw[show p j.castSucc=x (ae k) from (hpx j (by omega)).trans
     (congrArg x (eK (by dsimp[ae];omega))),
     show p j.succ=x (aa k) from by
      have hj1:j.1+1<2*g:=by have := k.2;omega
      exact(hpx ⟨j.1+1,by omega⟩ hj1).trans
       (congrArg x (eK (by dsimp[aa];omega))),
     show J j=π*Ik from if_pos hjk]
    let F:ℝ→ℝ:=fun u => -π*(zq*L.eval u/(u - zq))
    have hFc:ContinuousOn F (d3 (x (ae k)) (x (aa k))):=continuousOn_const.mul ((continuousOn_const.mul L.continuous.continuousOn).div
     (by fun_prop) fun u hu=>sub_ne_zero.2 (by linarith [hu.2,hx.2 (aa k),hzq]))
    have hpv:=c1 hx k hFc (f:=gbd) fun φ hφ=>by
     have hba:0<x (aa k) - x (ae k):=sub_pos.2 (hx.1 (eV (2*k.1)))
     have hc1:=ga ▸ ei hφ.1.le le_rfl hφ.2
     have hc2:=fR ▸ ei le_rfl hφ.2.le hφ.1
     have hm:dd x k φ∈ey (x (ae k)) (x (aa k)):=by
      dsimp[dd,ae,aa] at *;constructor <;> nlinarith
     dsimp only[gbd];rw[if_pos hm];congr 2
     dsimp[bB,dd,ae,aa] at *
     rw[show (2*((x ⟨2*k.1,_⟩+x ⟨2*k.1+1,_⟩)/2 +(x ⟨2*k.1+1,_⟩ - x ⟨2*k.1,_⟩)/2*dX φ) -
      (x ⟨2*k.1,_⟩+x ⟨2*k.1+1,_⟩)) /
      (x ⟨2*k.1+1,_⟩ - x ⟨2*k.1,_⟩)=dX φ by field_simp [hba.ne'];ring,
      Real.arccos_cos hφ.1.le hφ.2.le]
    convert hpv using 1
    simp only[F,Ik,mul_div_assoc,div_div,dB,pow_succ (-1:ℝ) (g - k.1)];ring
  · rw[show J j=0 from if_neg hjk]
    refine tendsto_const_nhds.congr' (Eventually.mono
     (Ioo_mem_nhdsGT (half_pos (sub_pos.2 (hp (eQ (i:=j)))))) fun η hη =>
     ((dD fun u hu=>if_neg fun hk => ?_).trans
      fA).symm)
    rw[ew (by linarith [hη.2])] at hu
    rcases lt_or_gt_of_ne hjk with h | h
    · have h1:j.1+1<2*g:=by omega
      linarith [hu.2,hk.1,show p j.succ=x ⟨j.1+1,h1⟩ from hpx ⟨j.1+1,by omega⟩ h1,hx.1.monotone (show (⟨j.1+1,h1⟩:Fin (2*g))≤ae k from
       Fin.le_def.2 (by dsimp[ae];omega))]
    · by_cases h2 : j.1 < 2*g
      · linarith [hu.1,hk.2,hpx j h2,hx.1.monotone (show aa k≤⟨j.1,h2⟩ from
         Fin.le_def.2 (by dsimp[aa];omega))]
      · have :p j.castSucc=0:=by
         rw[show j=eA (2*g) from eK (by simp;omega)];simp[p,az]
        linarith [hu.1,hk.2,this,hx.2 (aa k)]
 have hsum:=cI hp hΦd hΦi hΦr
  (fun a b hab hno=>(cH hab fun u hu =>hΦl u fun j hj=>hno j (hj ▸ hu)).2) hout hmid
 let j0:Fin (2*g+2):=⟨2*g,by omega⟩
 let j1:Fin (2*g+2):=⟨2*g+1,by omega⟩
 rw[← gM _ _ (dx j0),← gM _ _ (Finset.mem_erase.2 ⟨by intro h;simp[j0,j1,gH] at h,dx j1⟩),e0 fun j hj=>by
  simp[res,show j.1≠2*g by intro h;exact(Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).1 (eK h),
   show j.1≠2*g+1 by intro h;exact(Finset.mem_erase.1 hj).1 (eK h)],
  fI (⟨2*k.1,by omega⟩:Fin (2*g+1))
   (fun j _ hj=>if_neg fun h=>hj (eK h)) (by simp)] at hsum
 simp only[res,j0,j1,↓reduceIte,show ¬2*g+1=2*g by omega,add_zero] at hsum
 have hIk:Ik=g0+gq:=mul_left_cancel₀ pi_pos.ne' (by linarith)
 change Ik=_;rw[hIk,hBS];dsimp[g0,gq,aM,B]
 rw[show (fun j=>dg t j+dg (fun i => -sgn*ac x zq i) j) =dg fun i=>t i - sgn*ac x zq i from
  funext fun i=>by simp[dg];ring];ring
lemma cJ {g:ℕ} {x:Fin (2*g)→ℝ}
 (hx:ad x) {s₁ s₂:Fin g→ℝ}
 (hz:∀ m:Fin g,aG x s₁ m=aG x s₂ m) :
 c6 s₁ s₂:=by
 let S:=di x
 have hS:=aB hx
 have hBS:dl x=ab (di x):=(aC x hx).2.2.2.2.1
 let B:=ab S
 let c:Fin g→ℝ:=fun k =>(df B (dg s₁) k).re - (df B (dg s₂) k).re
 have hθp:=aT hS
 have hθc:∀ v,((de B (dg v)).re:ℂ)=de B (dg v):=fun v=>en rfl (hθp v).1.symm
 let lam:ℝ:=(de B (dg s₁)).re/(de B (dg s₂)).re
 have hlam:0 < lam:=div_pos (hθp s₁).2.1 (hθp s₂).2.1
 have ki:∀ {sg:ℝ},sg=1∨sg = -1→∀ r:ℝ,0<r →de B (fun j=>(sg:ℂ)*Z x (r:ℂ) j - (s₁ j:ℂ)) =(lam:ℂ)*cexp (-(sg:ℂ)*∑ k,(c k:ℂ)*Z x (r:ℂ) k) *de B (fun j=>(sg:ℂ)*Z x (r:ℂ) j - (s₂ j:ℂ)):=fun {sg} hsg=>by
  let θr:(Fin g→ℝ)→ℝ→ℝ:=fun s r =>(de B (dg fun j=>sg*ac x r j - s j)).re
  let Q:ℝ→ℝ:=fun r =>fz (θr s₁ r) - fz (θr s₂ r)+sg*∑ k,c k*ac x r k
  have hQd:∀ r:ℝ,0<r→HasDerivAt Q 0 r:=fun r hr=>by
   obtain⟨δ,YL,uL,hδ,_,hud,_,_,hueq⟩:=bE hx (r₀:=r)
    fun s=>(lt_of_le_of_lt (((ax hx).monotone (gG s)).trans_eq (az x)) hr).ne'
   have hd:∀ i,HasDerivAt (fun w=>ac x w i)
    (am x i (r:ℂ)/YL (r:ℂ)).re r:=fun i =>
    (reCLM.hasFDerivAt.comp_hasDerivAt r
     (hud i _ (dG hδ)).comp_ofReal).congr_of_eventuallyEq (Eventually.mono
      (inter_mem (Ioi_mem_nhds hr) (dH r hδ)) fun w hw=>by
      have hwb:(w:ℂ)∈dA (r:ℂ) δ:=by
       rw[d7,dist_eq_norm,← ofReal_sub,norm_real];exact hw.2
      exact((congrArg e3 (congrFun (hueq (w:ℂ) hwb (by simp)) i)).trans
       (by rw[(ah hx i).2.1 w hw.1.le,ofReal_re])).symm)
   let d:Fin g→ℝ:=fun i=>(am x i (r:ℂ)/YL (r:ℂ)).re
   have hld:∀ s:Fin g→ℝ,HasDerivAt (fun w=>fz (θr s w))
    (∑ k,(df B (dg fun j=>sg*ac x r j - s j) k).re *
     (sg*d k)) r:=fun s=>by
    have hfj:∀ j,HasDerivAt (fun w=>((sg*ac x w j - s j:ℝ):ℂ))
     ((sg*d j:ℝ):ℂ) r:=fun j =>
     (ofRealCLM.hasFDerivAt.comp_hasDerivAt r (((hd j).const_mul sg).sub_const (s j))).congr_deriv
      (by simp[ofRealCLM_apply,d])
    have hc1:=cj hS hfj
    have hc2:HasDerivAt (θr s) (∑ k,(deriv (fun w=>de B
     (dK (dg fun j=>sg*ac x r j - s j) k w))
     (dg (fun j=>sg*ac x r j - s j) k)*((sg*d k:ℝ):ℂ)).re) r :=
     (reCLM.hasFDerivAt.comp_hasDerivAt r hc1).congr_deriv
      (by simp only[reCLM_apply,map_sum];rfl)
    refine(hc2.log (hθp _).2.1.ne').congr_deriv ?_
    rw[fF];refine dE rfl fun k _ => ?_
    have hdv:(df B (dg fun j=>sg*ac x r j - s j) k).re =(deriv (fun w=>de B (dK
     (dg fun j=>sg*ac x r j - s j) k w))
     (dg (fun j=>sg*ac x r j - s j) k)).re/θr s r:=by
     dsimp only[df,θr]
     conv_lhs=>rw[← hθc (fun j=>sg*ac x r j - s j),div_ofReal_re]
    rw[hdv,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero];dsimp only[dg];ring
   refine(((hld s₁).sub (hld s₂)).add
    ((HasDerivAt.fun_sum fun k _=>(hd k).const_mul (c k)).const_mul sg)).congr_deriv ?_
   rw[← eG,dP,← fv]
   refine e0 fun k _ => ?_
   have hf:=(bT hx hr hsg s₁ k).symm.trans
    (by simpa only[aX,hz] using bT hx hr hsg s₂ k)
   have ho:∀ s:Fin g→ℝ,df B (dg fun j=>sg*ac x r j - s j) k = -df B (dg fun j=>s j + -sg*ac x r j) k:=fun s=>by
    rw[show (dg fun j=>sg*ac x r j - s j) = -(dg fun j=>s j + -sg*ac x r j) from
     funext fun j=>by simp[dg];ring,ba]
   simp only[aM,hBS,sub_re] at hf
   have h1e:(df B (dg fun j=>s₁ j + -sg*ac x r j) k).re =(df (ab (di x))
    (fun j=>dg s₁ j+dg (fun i => -sg*ac x r i) j) k).re :=
    congrArg e3 (congrArg (df _ · k) (funext fun j=>by simp[dg]))
   have h2e:(df B (dg fun j=>s₂ j + -sg*ac x r j) k).re =(df (ab (di x))
    (fun j=>dg s₂ j+dg (fun i => -sg*ac x r i) j) k).re :=
    congrArg e3 (congrArg (df _ · k) (funext fun j=>by simp[dg]))
   have hc0:(df B (dg fun j=>sg*ac x r j - s₁ j) k).re -
    (df B (dg fun j=>sg*ac x r j - s₂ j) k).re+c k=0:=by
    rw[ho s₁,ho s₂,neg_re,neg_re,h1e,h2e];dsimp only[c,B,S];linarith
   linear_combination (sg*d k)*hc0
  have hQe:∀ r:ℝ,0<r→Q r=Q 1:=fun r hr =>Convex.is_const_of_fderivWithin_eq_zero (convex_Ioi (0:ℝ))
   (fun w hw=>(hQd w hw).differentiableAt.differentiableWithinAt)
   (fun w hw=>by rw[fderivWithin_eq_fderiv (isOpen_Ioi.uniqueDiffWithinAt hw)
    (hQd w hw).differentiableAt,(hQd w hw).hasFDerivAt.fderiv];ext;simp)
   hr (show (1:ℝ)∈fc 0 by norm_num)
  have hu0:∀ i,Tendsto (fun r:ℝ=>ac x r i)
   (𝓝[>] 0) (𝓝 0):=fun i=>by
   have hc:Tendsto (fun r:ℝ=>Z x (r:ℂ) i) (𝓝 0) (𝓝 0):=by
    have ht:Tendsto ((fun z:ℂ=>Z x z i) ∘ fun r:ℝ=>(r:ℂ))
     (𝓝 0) (𝓝 (Z x 0 i)):=
     ((aL hx i 0 (by simp)).tendsto).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
       (continuous_ofReal.tendsto (0:ℝ))
       (Eventually.of_forall fun r:ℝ=>show (0:ℝ)≤((r:ℂ)).im by simp))
    rwa[(ah hx i).1] at ht
   exact((continuous_re.tendsto 0).comp (hc.mono_left nhdsWithin_le_nhds)).congr'
    (Eventually.mono self_mem_nhdsWithin fun r (hr:0<r)=>by
     simpa using congrArg e3 ((ah hx i).2.1 r hr.le))
  have hθ0:∀ s,Tendsto (θr s) (𝓝[>] 0)
   (𝓝 (de B (dg s)).re):=fun s=>by
   have hv:Tendsto (fun r:ℝ=>dg fun j=>sg*ac x r j - s j)
    (𝓝[>] 0) (𝓝 (-dg s)):=
    tendsto_pi_nhds.2 fun j=>by
     have h1:Tendsto (fun r=>sg*ac x r j - s j)
      (𝓝[>] 0) (𝓝 (-s j)):=by
      simpa using ((hu0 j).const_mul sg).sub (tendsto_const_nhds (x:=s j))
     change Tendsto (fun r=>((sg*ac x r j - s j:ℝ):ℂ)) _ (𝓝 (-(s j:ℂ)))
     rw[← ofReal_neg];exact(continuous_ofReal.tendsto (-s j)).comp h1
   have ht:Tendsto (θr s) (𝓝[>] 0) (𝓝 (de B (-dg s)).re):=(continuous_re.tendsto _).comp (((bn hS).tendsto (-dg s)).comp hv)
   rwa[bY] at ht
  have hQ1:Q 1=fz lam:=tendsto_nhds_unique (f:=Q) (l:=𝓝[>] 0)
   (tendsto_const_nhds.congr' (Eventually.mono self_mem_nhdsWithin fun r (hr:0<r)=>(hQe r hr).symm))
   (by
    have h0s:Tendsto (fun r=>sg*∑ k,c k*ac x r k)
     (𝓝[>] 0) (𝓝 0):=by
     simpa using (tendsto_finsetSum dO fun k _=>(hu0 k).const_mul (c k)).const_mul sg
    have hq:Tendsto Q (𝓝[>] 0)
     (𝓝 (fz (de B (dg s₁)).re -
      fz (de B (dg s₂)).re+0)):=
     (((ix (hθp s₁).2.1.ne').tendsto.comp (hθ0 s₁)).sub
      ((ix (hθp s₂).2.1.ne').tendsto.comp (hθ0 s₂))).add h0s
    rwa[add_zero,← Real.log_div (hθp s₁).2.1.ne' (hθp s₂).2.1.ne'] at hq)
  intro r hr
  have hex:=congrArg gE (show fz (θr s₁ r/θr s₂ r) =fz lam+(-sg*∑ k,c k*ac x r k) by
   rw[Real.log_div (hθp _).2.1.ne' (hθp _).2.1.ne']
   have hq:=(hQe r hr).trans hQ1;dsimp only[Q] at hq;linarith)
  rw[Real.exp_log (div_pos (hθp _).2.1 (hθp _).2.1),g4,Real.exp_log hlam,div_eq_iff (hθp _).2.1.ne'] at hex
  have hub:∀ j,Z x (r:ℂ) j=(ac x r j:ℂ):=fun j=>(ah hx j).2.1 r hr.le
  have hve:∀ s:Fin g→ℝ,de B (fun j=>(sg:ℂ)*Z x (r:ℂ) j - (s j:ℂ)) =(θr s r:ℂ):=fun s=>by
   rw[show (fun j=>(sg:ℂ)*Z x (r:ℂ) j - (s j:ℂ)) =dg fun j=>sg*ac x r j - s j from
    funext fun j=>by simp[dg,hub],← hθc]
  rw[hve s₁,hve s₂];simpa[hub,neg_mul] using congrArg (fun w:ℝ=>(w:ℂ)) hex
 have hcl:∀ {sg:ℝ},sg=1∨sg = -1→∀ z:ℂ,0≤z.im →de B (fun j=>(sg:ℂ)*Z x z j - (s₁ j:ℂ)) =(lam:ℂ)*cexp (-(sg:ℂ)*∑ k,(c k:ℂ)*Z x z k) *de B (fun j=>(sg:ℂ)*Z x z j - (s₂ j:ℂ)):=fun {sg} hsg=>by
  let G:(Fin g→ℂ)→ℂ:=fun u=>de B (fun j=>(sg:ℂ)*u j - (s₁ j:ℂ)) -
   (lam:ℂ)*cexp (-(sg:ℂ)*∑ k,(c k:ℂ)*u k) *de B (fun j=>(sg:ℂ)*u j - (s₂ j:ℂ))
  have hGd:∀ (f:ℂ→Fin g→ℂ) w,(∀ i,DifferentiableAt ℂ (fun ζ=>f ζ i) w) →DifferentiableAt ℂ (fun ζ=>G (f ζ)) w:=fun f w hf =>(ay hS fun j =>((hf j).hasDerivAt.const_mul _).sub_const _).differentiableAt.sub
   ((((DifferentiableAt.fun_sum fun k _=>(hf k).const_mul (c k)).const_mul _).cexp.const_mul _).mul
    (ay hS fun j =>((hf j).hasDerivAt.const_mul _).sub_const _).differentiableAt)
  have hid:∀ {U:Set ℂ} {f:ℂ→Fin g→ℂ} {z0:ℂ},IsOpen U→IsPreconnected U →z0∈U→(∀ w∈U,∀ i,DifferentiableAt ℂ (fun ζ=>f ζ i) w) →(∀ᶠ t:ℝ in 𝓝[>] 0,G (f (z0+(t:ℂ)))=0) →∀ z∈U,G (f z)=0:=fun {U f z0} hUo hUp hz0 hfd h0 z hz=>by
   by_contra hnz
   obtain⟨n,H,hHd,hHz,hfac⟩:=cb hUo hUp hz0
    (fun w hw=>(hGd f w (hfd w hw)).differentiableWithinAt) ⟨z,hz,hnz⟩
   exact hHz (tendsto_nhds_unique
    (((hHd.continuousOn z0 hz0).continuousAt (hUo.mem_nhds hz0)).tendsto.comp
     (tendsto_nhdsWithin_of_tendsto_nhds
      (show Tendsto (fun t:ℝ=>z0+(t:ℂ)) (𝓝 0) (𝓝 z0) by
       simpa using (continuous_ofReal.tendsto (0:ℝ)).const_add z0)))
    (tendsto_const_nhds.congr' (Eventually.mono (inter_mem self_mem_nhdsWithin h0) fun t ⟨(ht:0<t),hg⟩=>((mul_eq_zero.1 ((hfac _).symm.trans hg)).resolve_left
     (pow_ne_zero n (by simp[ht.ne']))).symm)))
  obtain⟨δ,_,uL,hδ,_,hud,_,_,hueq⟩:=bE hx (r₀:=1)
   fun s=>(lt_of_le_of_lt (((ax hx).monotone (gG s)).trans_eq (az x)) zero_lt_one).ne'
  have hb0:∀ z∈dA (1:ℂ) δ,G (uL z)=0 :=hid el (convex_ball _ _).isPreconnected (dG hδ)
   (fun w hw i=>(hud i w hw).differentiableAt)
   (Eventually.mono (Ioo_mem_nhdsGT hδ) fun t ht=>by
    rw[show (1:ℂ)+(t:ℂ)=((1+t:ℝ):ℂ) by push_cast;ring,hueq _ (by simpa[d7,dist_eq_norm,abs_of_pos ht.1] using ht.2) (by simp)]
    exact sub_eq_zero.2 (ki hsg (1+t) (by linarith [ht.1])))
  let z1:ℂ:=1+I*((δ/2:ℝ):ℂ)
  have hz1b:z1∈dA (1:ℂ) δ:=by
   simp[z1,d7,dist_eq_norm,abs_of_pos hδ];linarith
  obtain⟨ρ,hρ,hρb⟩:=Metric.mem_nhds_iff.1 (Metric.isOpen_ball.mem_nhds hz1b)
  have hu0:∀ z:ℂ,0<z.im→G (Z x z)=0 :=hid (isOpen_lt continuous_const continuous_im) (convex_halfSpace_im_gt 0).isPreconnected
   (show 0 < z1.im by simp[z1,hδ]) (fun w hw i=>(aY hx i hw).differentiableAt)
   (Eventually.mono (Ioo_mem_nhdsGT hρ) fun t ht=>by
    have htb:z1+(t:ℂ)∈dA (1:ℂ) δ :=hρb (by simpa[d7,dist_eq_norm,abs_of_pos ht.1] using ht.2)
    rw[← hueq _ htb (by simpa[z1] using (half_pos hδ).le)];exact hb0 _ htb)
  have hGc:Continuous G:=by
   have ht:∀ s:Fin g→ℝ,Continuous fun u:Fin g→ℂ =>de B (fun j=>(sg:ℂ)*u j - (s j:ℂ)):=fun s =>(bn hS).comp (continuous_pi fun j =>(continuous_const.mul (continuous_apply j)).sub continuous_const)
   exact(ht s₁).sub ((continuous_const.mul (Complex.continuous_exp.comp
    (continuous_const.mul (continuous_finsetSum _ fun k _ =>continuous_const.mul (continuous_apply k))))).mul (ht s₂))
  intro z hz
  have hsq:Tendsto (fun n:ℕ=>z+I*((1/((n:ℝ)+1):ℝ):ℂ)) atTop (𝓝 z):=by
   simpa using tendsto_const_nhds.add ((continuous_ofReal.continuousAt.tendsto.comp
    tendsto_one_div_add_atTop_nhds_zero_nat).const_mul I)
  exact sub_eq_zero.1 (tendsto_nhds_unique (hGc.continuousAt.tendsto.comp
   (tendsto_pi_nhds.2 fun i=>(aL hx i z hz).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsq
     (Eventually.of_forall fun n=>show 0≤(z+I*((1/((n:ℝ)+1):ℝ):ℂ)).im by
      simp only[add_im,mul_im,I_re,I_im,ofReal_re,ofReal_im,one_mul,zero_mul,zero_add]
      exact add_nonneg hz (by positivity)))))
   (tendsto_const_nhds.congr fun n=>(hu0 _ (by
    simp only[add_im,mul_im,I_re,I_im,ofReal_re,ofReal_im,one_mul,zero_mul,zero_add]
    exact add_pos_of_nonneg_of_pos hz (by positivity))).symm))
 have hcsum:∀ (r:ℝ) (P:Fin g→Prop)[DecidablePred P],(∀ m:Fin g,r∉d3 (x (ae m)) (x (aa m))) →(∀ i : Fin g,(Z x (r : ℂ) i).re=if P i then 1/2 else 0) →(∑ i with P i,c i)=0:=fun r P _ hno hre=>by
  have hst:∀ i:Fin g,starRingEnd ℂ (Z x (r:ℂ) i) =((if P i then (1 : ℤ) else 0 : ℤ) : ℂ) - Z x (r : ℂ) i:=fun i=>by
   apply en <;> simp[hre i] <;> split_ifs <;> norm_num
  have hth:∀ s:Fin g→ℝ,starRingEnd ℂ (de B (fun j=>Z x (r:ℂ) j - (s j:ℂ))) =de B (fun j => -Z x (r:ℂ) j - (s j:ℂ)):=fun s=>by
   rw[bL S,show (fun j=>starRingEnd ℂ (Z x (r:ℂ) j - (s j:ℂ))) =fun j=>(-Z x (r : ℂ) j - (s j : ℂ))+((if P j then (1 : ℤ) else 0 : ℤ) : ℂ) from
    funext fun j=>by simp[hst j];ring,aO]
  have h1:=congrArg (starRingEnd ℂ) (hcl (Or.inl rfl) (r:ℂ) (by simp))
  have h2:=hcl (Or.inr rfl) (r:ℂ) (by simp)
  simp only[ofReal_one,ofReal_neg,one_mul,neg_one_mul,neg_neg,map_mul,conj_ofReal,← gI,map_neg,map_sum,hth,hst] at h1 h2
  rw[show -(∑ k,(c k : ℂ)*(((if P k then (1 : ℤ) else 0 : ℤ) : ℂ) - Z x (r : ℂ) k)) = -(∑ k with P k,(c k:ℂ))+∑ k,(c k:ℂ)*Z x (r:ℂ) k by
   rw[Finset.sum_filter];simp only[mul_sub,eG]
   rw[show (∑ k,(c k : ℂ)*((if P k then (1 : ℤ) else 0 : ℤ) : ℂ)) =∑ k,if P k then (c k : ℂ) else 0 from dE rfl fun k _=>by
    split_ifs <;> simp];ring,
   ep,show (lam:ℂ)*(cexp (-(∑ k with P k,(c k:ℂ))) *cexp (∑ k,(c k:ℂ)*Z x (r:ℂ) k)) *de B (fun j => -Z x (r:ℂ) j - (s₂ j:ℂ)) =cexp (-(∑ k with P k,(c k:ℂ)))*((lam:ℂ) *cexp (∑ k,(c k:ℂ)*Z x (r:ℂ) k) *
    de B (fun j => -Z x (r:ℂ) j - (s₂ j:ℂ))) by ring,← h2] at h1
  have hnz:de B (fun j => -Z x (r:ℂ) j - (s₁ j:ℂ))≠0:=by
   simpa[hBS,B,S] using ((bS hx s₁).2.2.2 r hno).2
  have he:cexp (((-(∑ k with P k,c k):ℝ):ℂ))=1:=by
   simpa using (mul_right_cancel₀ hnz (by simpa using h1)).symm
  rw[← ofReal_exp] at he
  linarith [(Real.exp_eq_one_iff _).1 (ofReal_inj.1 he)]
 have hgt:∀ m:Fin g,(∑ i with m.1 < i.1,c i)=0:=fun m=>by
  let rb : ℝ:=if h : m.1+1 < g then x ⟨2*(m.1+1),by omega⟩ else 0
  have hlt:x (aa m) < rb:=by
   dsimp[rb];split_ifs with h
   · exact hx.1 (Fin.lt_def.2 (by dsimp[aa];omega))
   · exact hx.2 (aa m)
  refine hcsum ((x (aa m)+rb)/2) (fun i=>m.1 < i.1) (fun l hl => ?_)
   (fun i=>(ah hx i).2.2.2.1 m _ ⟨by linarith,by linarith⟩)
  rcases le_or_gt l.1 m.1 with h | h
  · linarith [hl.2,hx.1.monotone (show aa l ≤ aa m from
     Fin.le_def.2 (by dsimp[aa];omega))]
  · have hm1:m.1+1 < g:=by omega
    have :rb≤x (ae l):=by
     simp only[rb,dif_pos hm1]
     exact hx.1.monotone (Fin.le_def.2 (by dsimp[ae];omega))
    linarith [hl.1]
 have hall:(∑ i:Fin g,c i)=0:=by
  by_cases hg0 : g=0
  · subst hg0;simp
  · have hx0:O x 0=x ⟨0,by omega⟩:=(an x (s:=0) (by simp;omega)).trans (congrArg x (eK (by simp)))
    have ht:=hcsum (x ⟨0,by omega⟩ - 1) (fun _=>True)
     (fun l hl=>by
      linarith [hl.1,hx.1.monotone (show (⟨0,by omega⟩:Fin (2*g))≤ae l from
       Fin.le_def.2 (gF _))])
     (fun i=>by
      rw[if_pos trivial];exact(ah hx i).2.2.2.2 _ (by linarith))
    rwa[jk fun _ _=>trivial] at ht
 have hc0:∀ m:Fin g,c m=0:=fun m=>by
  have hge:(∑ i with m.1 ≤ i.1,c i)=0:=by
   rcases gl m.1 with h0 | hp
   · simpa[h0] using hall
   · simpa[show ∀ i:Fin g,(m.1 - 1 < i.1↔m.1 ≤ i.1) from fun _=>by omega] using
      hgt ⟨m.1 - 1,by omega⟩
  have h:(∑ i with m.1 ≤ i.1,c i)=c m+(∑ i with m.1 < i.1,c i):=by
   rw[← gM (s:=Finset.univ.filter fun i:Fin g=>m.1 ≤ i.1)
    (a:=m) _ (Finset.mem_filter.2 ⟨dx m,le_rfl⟩)]
   congr 1;refine dE (Finset.ext fun i => ?_) fun _ _=>rfl
   simp[gH];omega
  linarith [hgt m]
 intro m
 let φ : ℝ:=if aG x s₂ m=π/3 then π/4 else π/3
 have hφ:φ∈d3 0 π∧φ≠aG x s₂ m:=by
  by_cases h : aG x s₂ m=π/3
  · simp only[φ,if_pos h,h];exact⟨⟨by positivity,by linarith [pi_pos]⟩,by linarith [pi_pos]⟩
  · simp only[φ,if_neg h];exact⟨⟨by positivity,by linarith [pi_pos]⟩,Ne.symm h⟩
 have hq2:ag x s₂ m φ≠0:=fun h0=>hφ.2 ((aD hx s₂ m).2.2.2.2 φ
  ⟨hφ.1.1,by linarith [hφ.1.2,pi_pos]⟩ (((au hx s₂ m).2.1 φ).1 h0))
 have hid:=hcl (Or.inl rfl) (dd x m φ:ℂ) (by simp)
 simp only[ofReal_one,one_mul,hc0,ofReal_zero,zero_mul,gC,mul_zero,Complex.exp_zero,← (aq hx m _).2.2.2.2.1 φ hφ.1] at hid
 have hph:∀ v:ℝ,av S m (v - s₁ m) =cexp (I*(π:ℂ)*((s₂ m - s₁ m:ℝ):ℂ))*av S m (v - s₂ m):=fun v=>by
  dsimp[av];rw[← ep];congr 1;push_cast;ring
 have heq:(ag x s₁ m φ:ℂ) =cexp ((((s₂ m - s₁ m)*π:ℝ):ℂ)*I)*((lam*ag x s₂ m φ:ℝ):ℂ):=by
  have h1:=(au hx s₁ m).1 φ
  have h2:=(au hx s₂ m).1 φ
  rw[hBS] at h1 h2;rw[h1];change _*de B _ = _;rw[hid,hph]
  rw[show cexp (I*(π:ℂ)*((s₂ m - s₁ m:ℝ):ℂ)) *av S m ((af x m φ m).re - s₂ m) *((lam:ℂ)*1*de B (fun j=>af x m φ j - (s₂ j:ℂ))) =cexp ((((s₂ m - s₁ m)*π:ℝ):ℂ)*I)*((lam:ℂ) *(av S m ((af x m φ m).re - s₂ m) *de B (fun j=>af x m φ j - (s₂ j:ℂ)))) by
   rw[show I*(π:ℂ)*((s₂ m - s₁ m:ℝ):ℂ) =
    (((s₂ m - s₁ m)*π:ℝ):ℂ)*I by push_cast;ring];ring,← h2]
  push_cast;ring
 have him:=congrArg eP heq
 simp only[ofReal_im,mul_im,jc,ofReal_re,mul_zero,zero_add] at him
 obtain⟨n,hn⟩:=Real.sin_eq_zero_iff.1
  ((mul_eq_zero.1 him.symm).resolve_right (mul_ne_zero hlam.ne' hq2))
 exact⟨-n,mul_right_cancel₀ pi_pos.ne' (by push_cast;linarith)⟩
lemma aS {g:ℕ} {x:Fin (2*g)→ℝ}
 (hx:ad x) {zq:ℝ} (hzq:0<zq) {sgn:ℝ}
 (hsgn:sgn=1∨sgn = -1) (t:Fin g→ℝ) :
 let Yq := √(zq*∏ s:Fin (2*g),(zq - x s))
 let r:=ac x zq
 ∃ L:Polynomial ℝ,(L=0∨L.natDegree≤g) ∧L.eval zq=sgn*Yq/zq ∧(∀ k:Fin g,(-1:ℝ)^(g - k.1+1) *(∫ φ in (0:ℝ)..Real.pi,zq*L.eval (dd x k φ)/((dd x k φ - zq)*dh x k φ)) = -(aM (dl x) (dg fun j => -sgn*r j) (dg t) k).re) ∧(∀ L':Polynomial ℝ,(L'=0∨L'.natDegree≤g) →
  L'.eval zq=sgn*Yq/zq →
  (∀ k:Fin g,(-1:ℝ)^(g - k.1+1) *(∫ φ in (0:ℝ)..Real.pi,zq*L'.eval (dd x k φ)/((dd x k φ - zq)*dh x k φ)) = -(aM (dl x) (dg fun j => -sgn*r j) (dg t) k).re) →
  L'=L) ∧
  (∀ (m:Fin g) (φ:ℝ),φ∈iS (0:ℝ) (2*π) →(de (dl x) (fun i=>af x m φ i - (t i:ℂ))=0 ∨de (dl x)
   (fun i=>af x m φ i - (((sgn*r i - t i:ℝ):ℂ)))=0) →
   a6 x m φ+dd x m φ*L.eval (dd x m φ)=0):=by
 let Yq := √(zq*∏ s:Fin (2*g),(zq - x s))
 let r:=ac x zq
 let L:=aX x zq sgn t
 obtain⟨hdeg,hevq,hdiv1⟩:=bW hx hzq sgn t
 have hper:=bT hx hzq hsgn t
 have kq:∀ L':Polynomial ℝ,(L'=0∨L'.natDegree≤g)→L'.eval zq=sgn*Yq/zq →(∀ k:Fin g,(-1:ℝ)^(g - k.1+1) *(∫ φ in (0:ℝ)..π,zq*L'.eval (dd x k φ)/((dd x k φ - zq)*dh x k φ)) = -(aM (dl x) (dg fun j => -sgn*r j) (dg t) k).re) →L'=L:=by
  intro L' hdeg' hevq' hper'
  have kc:(L' - L).eval zq=0:=by rw[fK,hevq',hevq,sub_self]
  obtain⟨Q,hQ⟩:=Polynomial.dvd_iff_isRoot.2 kc
  have hXnz:(gO - gh zq:Polynomial ℝ)≠0:=Polynomial.X_sub_C_ne_zero zq
  have jH:L' - L=0∨(L' - L).natDegree≤g:=by
   by_cases h0 : L' - L=0
   · exact Or.inl h0
   · right;refine(iW L' L).trans (max_le ?_ ?_)
     · rcases hdeg' with h | h <;> [rw[h,i6];exact h]
       exact gF g
     · rcases hdeg with h | h
       · change L=0 at h;rw[h,i6];exact gF g
       · exact h
  by_cases hg0 : g=0
  · rcases jH with h0 | h0
    · exact sub_eq_zero.1 h0
    · have h0':(L' - L).natDegree≤0:=hg0 ▸ h0
      have hc0:=Polynomial.eq_C_of_natDegree_le_zero h0'
      rw[hc0,gW] at kc
      exact sub_eq_zero.1 (hc0.trans (by simp[kc]))
  · have hgp:0 < g:=gk hg0
    have hQdeg:Q=0∨Q.natDegree≤g - 1:=by
     by_cases hQ0 : Q=0
     · exact Or.inl hQ0
     · right
       rcases jH with h0 | hle
       · exact(hQ0 ((mul_eq_zero.1 (hQ.symm.trans h0)).resolve_left hXnz)).elim
       · have h1:=i7 hXnz hQ0
         rw[← hQ,iT] at h1;omega
    have hQper:∀ k:Fin g,(-1:ℝ)^(g - k.1+1) *(∫ φ in (0:ℝ)..π,Q.eval (dd x k φ)/dh x k φ)=0:=fun k=>by
     have hd:=sub_eq_zero.2 ((hper' k).trans (hper k).symm)
     have hpc:Continuous (dd x k):=by unfold dd;fun_prop
     have hwc:Continuous (dh x k):=by
      unfold dh
      refine Real.continuous_sqrt.comp ((continuous_abs.comp hpc).mul
       (continuous_finsetProd _ fun s _ => ?_))
      split_ifs <;> [exact continuous_const;exact continuous_abs.comp (hpc.sub continuous_const)]
     have hwn:∀ φ:ℝ,dh x k φ≠0:=fun φ=>by
      unfold dh
      refine(Real.sqrt_pos.2 (mul_pos (abs_pos.2 ((ao hx k).2.2.2.2.1 φ).ne)
       (ee fun s _ => ?_))).ne'
      split_ifs with hs
      · exact zero_lt_one
      · have hc:=fD φ
        have h1:x (ae k)≤dd x k φ:=by
         have hab:x (ae k)<x (aa k):=hx.1 (show (ae k).1 < (aa k).1 from eV _)
         dsimp[dd,ae,aa] at hab ⊢;nlinarith [hc.1]
        have h2:dd x k φ≤x (aa k):=by
         have hab:x (ae k)<x (aa k):=hx.1 (show (ae k).1 < (aa k).1 from eV _)
         dsimp[dd,ae,aa] at hab ⊢;nlinarith [hc.2]
        refine abs_pos.2 (sub_ne_zero.2 fun he => ?_)
        rcases lt_or_gt_of_ne (fun h:s.1=2*k.1=>hs (Or.inl h)) with hlt | hgt
        · linarith [h1,hx.1 (show s < ae k from hlt)]
        · linarith [h2,hx.1 (show aa k < s from
           iZ hgt fun h=>hs (Or.inr h.symm))]
     have hqn:∀ φ:ℝ,dd x k φ - zq≠0:=fun φ =>by linarith [(ao hx k).2.2.2.2.1 φ]
     have hi:∀ P:Polynomial ℝ,IntervalIntegrable
      (fun φ=>zq*P.eval (dd x k φ)/((dd x k φ - zq)*dh x k φ))
      volume 0 π:=fun P =>
      ((continuous_const.mul (P.continuous.comp hpc)).div
       ((hpc.sub continuous_const).mul hwc)
       fun φ=>mul_ne_zero (hqn φ) (hwn φ)).intervalIntegrable 0 π
     rw[← mul_sub,← et (hi L') (hi L)] at hd
     have hfn:(fun φ=>zq*L'.eval (dd x k φ) /((dd x k φ - zq)*dh x k φ) -
      zq*L.eval (dd x k φ)/((dd x k φ - zq)*dh x k φ)) =
      fun φ=>zq*(Q.eval (dd x k φ)/dh x k φ):=funext fun φ=>by
      have hev:L'.eval (dd x k φ) - L.eval (dd x k φ) =(dd x k φ - zq)*Q.eval (dd x k φ):=by
       rw[← fK,hQ,ig,fK,Polynomial.eval_X,gW]
      have h1:=hqn φ;have h2:=hwn φ
      rw[← sub_div,← mul_sub,hev];field_simp [h1,h2]
     rw[hfn,dB,← mul_assoc,mul_comm _ zq,mul_assoc] at hd
     exact(mul_eq_zero.1 hd).resolve_left hzq.ne'
    exact sub_eq_zero.1 (by rw[hQ,cx hx hgp hQdeg hQper,mul_zero])
 refine⟨L,hdeg,hevq,hper,kq,fun m φ hφ ke => ?_⟩
 rcases ke with hz1 | hz2
 · rw[(aD hx t m).2.2.2.2 φ hφ hz1];exact hdiv1 m
 · let t':Fin g→ℝ:=fun j=>sgn*r j - t j
   let L':=aX x zq sgn t'
   obtain⟨hdeg',hevq',hdiv'⟩:=bW hx hzq sgn t'
   have hLL':L'=L:=kq L' hdeg' hevq' fun k =>(bT hx hzq hsgn t' k).trans <| by
    congr 2;dsimp only[aM]
    rw[show (fun j=>dg t' j+dg (fun i => -sgn*r i) j) = -(dg t) from
     funext fun i=>by simp[dg,t'];ring,
     show dg t' = -(dg fun i=>t i - sgn*r i) from
      funext fun i=>by simp[dg,t'],
     show (fun j=>dg t j+dg (fun i => -sgn*r i) j) =dg fun i=>t i - sgn*r i from
      funext fun i=>by simp[dg];ring,
     ba,ba];ring
   rw[(aD hx t' m).2.2.2.2 φ hφ hz2,← hLL'];exact hdiv' m
lemma bC :
 (∀ (g:ℕ) (x:Fin (2*g)→ℝ),ad x →∀ (zq:ℝ),0<zq →∀ (t1 t2:Fin g→ℝ),
  let B:=dl x
  let r:=ac x zq
  ((∀ k:Fin g,aM B (dg r) (dg t1) k =aM B (dg r) (dg t2) k ∧aM B (dg (-r)) (dg t1) k =aM B (dg (-r)) (dg t2) k) ↔c6 t1 t2)) ∧
 True:=by
 refine⟨fun g x hx zq hzq t1 t2 => ?_,trivial⟩
 · let B:=dl x
   let r:=ac x zq
   refine⟨fun heq => ?_,fun htor k => ?_⟩
   · obtain⟨Lp1,hdp1,hqp1,_,hup1,hvp1⟩:=aS hx hzq (sgn:=1) (Or.inl rfl) t1
     obtain⟨Lp2,hdp2,hqp2,hpp2,_,hvp2⟩:=aS hx hzq (sgn:=1) (Or.inl rfl) t2
     obtain⟨Lm1,hdm1,hqm1,_,hum1,hvm1⟩:=aS hx hzq (sgn := -1) (Or.inr rfl) t1
     obtain⟨Lm2,hdm2,hqm2,hpm2,_,hvm2⟩:=aS hx hzq (sgn := -1) (Or.inr rfl) t2
     have hLp:Lp2=Lp1:=hup1 Lp2 hdp2 hqp2 fun k=>(hpp2 k).trans <| by
      rw[show (dg fun j => -(1:ℝ)*r j)=dg (-r) from
       funext fun j=>by simp[dg],← (heq k).2]
     have hLm:Lm2=Lm1:=hum1 Lm2 hdm2 hqm2 fun k=>(hpm2 k).trans <| by
      rw[show (dg fun j => -(-1:ℝ)*r j)=dg r from
       funext fun j=>by simp[dg],← (heq k).1]
     let D:Polynomial ℝ:=Lp1 - Lm1
     have hr1:∀ m:Fin g,D.eval (dd x m (aG x t1 m))=0:=fun m=>by
      have h1:=hvp1 m _ (aD hx t1 m).1 (Or.inl (aD hx t1 m).2.2.1)
      have h2:=hvm1 m _ (aD hx t1 m).1 (Or.inl (aD hx t1 m).2.2.1)
      rw[fK]
      exact mul_left_cancel₀ ((ao hx m).2.2.2.2.1 _).ne (by linarith)
     have hr2:∀ m:Fin g,D.eval (dd x m (aG x t2 m))=0:=fun m=>by
      have h1:=hLp ▸ hvp2 m _ (aD hx t2 m).1 (Or.inl (aD hx t2 m).2.2.1)
      have h2:=hLm ▸ hvm2 m _ (aD hx t2 m).1 (Or.inl (aD hx t2 m).2.2.1)
      rw[fK]
      exact mul_left_cancel₀ ((ao hx m).2.2.2.2.1 _).ne (by linarith)
     have hDnz:D≠0:=fun h0=>by
      have hev:=congrArg (Polynomial.eval zq) h0
      rw[Polynomial.eval_zero,fK,hqp1,hqm1] at hev
      have hYq:0<√(zq*∏ s:Fin (2*g),(zq - x s)):=Real.sqrt_pos.2 (mul_pos hzq (ee fun s _=>by linarith [hx.2 s]))
      have :2 * √(zq*∏ s:Fin (2*g),(zq - x s))/zq=0:=by
       field_simp [hzq.ne'] at hev ⊢;linarith
      linarith [div_pos (mul_pos two_pos hYq) hzq]
     have hDdeg:D.natDegree≤g:=(iW Lp1 Lm1).trans (max_le
      (by rcases hdp1 with h | h <;> [simp[h];exact h])
      (by rcases hdm1 with h | h <;> [simp[h];exact h]))
     refine cJ hx fun m => ?_
     have hpt_eq:dd x m (aG x t1 m)=dd x m (aG x t2 m):=by
      by_contra hne
      let pts:Fin (g+1)→ℝ:=jl (fun i=>dd x i (aG x t1 i))
       (dd x m (aG x t2 m))
      have hinj:gT pts:=fun i j hij=>by
       revert hij;refine fl ?_ (fun i' => ?_) i
       · refine fl (fun _=>rfl) (fun j' hij => ?_) j
         simp only[pts,i1,eX] at hij
         by_cases hjm : j'=m
         · subst hjm;exact(hne hij.symm).elim
         · exact((ao hx m).2.2.2.2.2 j' _ _ (Ne.symm hjm) hij).elim
       · refine fl (fun hij => ?_) (fun j' hij => ?_) j
         · simp only[pts,i1,eX] at hij
           by_cases him : i'=m
           · subst him;exact(hne hij).elim
           · exact((ao hx i').2.2.2.2.2 m _ _ him hij).elim
         · simp only[pts,eX] at hij
           exact congrArg Fin.castSucc (Classical.not_not.1 fun h' =>(ao hx i').2.2.2.2.2 j' _ _ h' hij)
      have hsub:Finset.univ.image pts⊆D.roots.toFinset:=fun u hu=>by
       obtain⟨i,_,rfl⟩:=Finset.mem_image.1 hu
       rw[Multiset.mem_toFinset,h5 hDnz,Polynomial.IsRoot]
       exact fl (by simpa[pts] using hr2 m)
        (fun i'=>by simpa[pts] using hr1 i') i
      have j9:=(iJ hsub).trans
       ((Multiset.toFinset_card_le D.roots).trans (g6 D))
      rw[gD _ hinj,f5,Fintype.card_fin] at j9
      omega
     have hY_eq:a6 x m (aG x t1 m)=a6 x m (aG x t2 m):=by
      have h1:=hvp1 m _ (aD hx t1 m).1 (Or.inl (aD hx t1 m).2.2.1)
      have h2:=hLp ▸ hvp2 m _ (aD hx t2 m).1 (Or.inl (aD hx t2 m).2.2.1)
      rw[hpt_eq] at h1;linarith
     obtain⟨n,hn⟩:=((ao hx m).2.2.2.1 _ _).1 ⟨hpt_eq,hY_eq⟩
     have hI1:=(aD hx t1 m).1;have hI2:=(aD hx t2 m).1
     have hn0:n=0:=by
      by_contra hnn
      rcases lt_or_gt_of_ne hnn with hlt | hgt
      · nlinarith [pi_pos,hI1.1,hI2.2,(by exact_mod_cast Int.le_sub_one_of_lt hlt:(n:ℝ) ≤ -1)]
      · nlinarith [pi_pos,hI1.2,hI2.1,(by exact_mod_cast Int.add_one_le_iff.2 hgt:(1:ℝ)≤(n:ℝ))]
     rw[hn0,i0,mul_zero] at hn;exact sub_eq_zero.1 hn
   · choose n hn using htor
     have hper:∀ d:Fin g→ℝ,aM B (dg d) (dg t1) k =aM B (dg d) (dg t2) k:=fun d=>by
      dsimp only[aM]
      rw[show (fun j=>dg t1 j+dg d j) =fun j=>(dg t2 j+dg d j)+(n j:ℂ) from
       funext fun j=>by
        simp only[dg,← ofReal_intCast,← ofReal_add];congr 1;linarith [hn j],
       show dg t1=fun j=>dg t2 j+(n j:ℂ) from
        funext fun j=>by
         simp only[dg,← ofReal_intCast,← ofReal_add];congr 1;linarith [hn j],
       bb,bb]
     exact⟨hper r,hper (-r)⟩
lemma bX {g:ℕ} {x:Fin (2*g)→ℝ}
 (hx:ad x) {a:ℝ} (ha:a≠0) (t1 t2:Fin g→ℝ) :
 (∀ m:Fin g,dv x a t1 m=dv x a t2 m)↔c6 t1 t2:=by
 obtain⟨_,_,hS,hSdet,hBS,_,_,hang⟩:=aC x hx
 let S:=di x
 let B:=dl x
 let r:=dt x
 have hBinv:∀ v w:Fin g→ℂ,(∀ m:Fin g,∑ k:Fin g,B m k*v k=∑ k:Fin g,B m k*w k) →∀ k:Fin g,v k=w k:=fun v w hvw k=>by
  let SC:Matrix (Fin g) (Fin g) ℂ:=S.map (algebraMap ℝ ℂ)
  have hSCu:IsUnit SC.det:=by
   rw[show SC.det=(S.det:ℂ) from (RingHom.map_det (algebraMap ℝ ℂ) S).symm]
   exact isUnit_iff_ne_zero.2 (ofReal_ne_zero.2 hSdet.ne')
  have hmul:SC.mulVec (v - w)=0:=by
   ext m;simp only[eS,dotProduct,Pi.sub_apply,Pi.zero_apply,mul_sub,eG,sub_eq_zero]
   have hm:=hvw m
   simp only[B,hBS,ab,dY,mul_assoc,← dP] at hm
   exact mul_left_cancel₀ I_ne_zero hm
  have h0:=congrArg SC⁻¹.mulVec hmul
  rw[f1,gn _ hSCu,g7,gY] at h0
  exact sub_eq_zero.1 (congrFun h0 k)
 refine⟨fun hcusp => ?_,fun htor m => ?_⟩
 · have homZ:∀ k:Fin g,dw x a t1 k=dw x a t2 k :=hBinv _ _ fun m=>by
    have h1:=congrArg Prod.fst (hcusp m);dsimp only[dv] at h1
    linear_combination -h1
   have homT:∀ k:Fin g,du x a t1 k=du x a t2 k :=hBinv _ _ fun m=>by
    have h2:=congrArg Prod.snd (hcusp m);dsimp only[dv] at h2
    linear_combination -h2
   have hr_eq:r=ac x 1:=funext fun i=>(hang i).1
   refine(bC.1 g x hx 1
    zero_lt_one t1 t2).1 fun k => ?_
   rw[← hr_eq]
   let gfn:(Fin g→ℝ)→ℂ:=fun v=>df B (dg v) k
   have hg_im:∀ v:Fin g→ℝ,(gfn v).im=0:=fun v=>by
    dsimp[gfn,B];rw[hBS];exact bz hS v k
   have h2piI:(2:ℂ)*(π:ℂ)*I≠0 :=mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 pi_pos.ne')) I_ne_zero
   have hsn:(√(a^2+1):ℂ)≠0 :=ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
   have hai:(a:ℂ)+I≠0:=fun h=>by simpa using congrArg eP h
   have hz1:=mul_left_cancel₀ (div_ne_zero hsn h2piI) (homZ k)
   have ht1:=mul_left_cancel₀ (div_ne_zero hai h2piI) (homT k)
   have hz_re:=congrArg e3 hz1;have hz_im:=congrArg eP hz1
   have ht_re:=congrArg e3 ht1;have ht_im:=congrArg eP ht1
   change ((a:ℂ)*gfn _ - (a:ℂ)*gfn _+I*gfn _ - I*gfn _).re=_ at hz_re
   change ((a:ℂ)*gfn _ - (a:ℂ)*gfn _+I*gfn _ - I*gfn _).im=_ at hz_im
   change ((a:ℂ)*gfn _+(a:ℂ)*gfn _ - 2*(a:ℂ)*gfn _ -
    I*gfn _ - I*gfn _+2*I*gfn _).re=_ at ht_re
   change ((a:ℂ)*gfn _+(a:ℂ)*gfn _ - 2*(a:ℂ)*gfn _ -
    I*gfn _ - I*gfn _+2*I*gfn _).im=_ at ht_im
   have hrc:∀ v:Fin g→ℝ,gfn v=((gfn v).re:ℂ):=fun v =>en rfl (hg_im v)
   set u1:=(gfn fun j=>t1 j+dm x j+r j).re
   set u2:=(gfn fun j=>t1 j - r j).re
   set u3:=(gfn fun j=>t1 j+r j).re
   set u4:=(gfn fun j=>t1 j+dm x j - r j).re
   set u0:=(gfn t1).re
   set v1:=(gfn fun j=>t2 j+dm x j+r j).re
   set v2:=(gfn fun j=>t2 j - r j).re
   set v3:=(gfn fun j=>t2 j+r j).re
   set v4:=(gfn fun j=>t2 j+dm x j - r j).re
   set v0:=(gfn t2).re
   have hg1a:gfn (fun j=>t1 j+dm x j+r j)=(u1:ℂ):=hrc _
   have hg2a:gfn (fun j=>t1 j - r j)=(u2:ℂ):=hrc _
   have hg3a:gfn (fun j=>t1 j+r j)=(u3:ℂ):=hrc _
   have hg4a:gfn (fun j=>t1 j+dm x j - r j)=(u4:ℂ):=hrc _
   have hg0a:gfn t1=(u0:ℂ):=hrc _
   have hg1b:gfn (fun j=>t2 j+dm x j+r j)=(v1:ℂ):=hrc _
   have hg2b:gfn (fun j=>t2 j - r j)=(v2:ℂ):=hrc _
   have hg3b:gfn (fun j=>t2 j+r j)=(v3:ℂ):=hrc _
   have hg4b:gfn (fun j=>t2 j+dm x j - r j)=(v4:ℂ):=hrc _
   have hg0b:gfn t2=(v0:ℂ):=hrc _
   simp only[gfn,B,r] at hg1a hg2a hg3a hg4a hg0a hg1b hg2b hg3b hg4b hg0b hz_re hz_im ht_re ht_im
   rw[hg1a,hg2a,hg3a,hg4a,hg1b,hg2b,hg3b,hg4b] at hz_re hz_im
   rw[hg2a,hg1a,hg0a,hg3a,hg4a,hg2b,hg1b,hg0b,hg3b,hg4b] at ht_re ht_im
   simp only[add_re,add_im,sub_re,sub_im,mul_re,mul_im,ofReal_re,ofReal_im,I_re,I_im,re_ofNat,im_ofNat] at hz_re hz_im ht_re ht_im
   have h12:u1 - u2=v1 - v2:=mul_left_cancel₀ ha (by linarith)
   have h120:u2+u1 - 2*u0=v2+v1 - 2*v0:=mul_left_cancel₀ ha (by linarith)
   have hmr_re:u2 - u0=v2 - v0:=by linarith
   have hpr_re:u3 - u0=v3 - v0:=by linarith
   have hext_r:∀ d:Fin g→ℝ,(gfn (fun j=>t1 j+d j)).re - (gfn t1).re =(gfn (fun j=>t2 j+d j)).re - (gfn t2).re →aM B (dg d) (dg t1) k =aM B (dg d) (dg t2) k:=fun d hd=>by
    dsimp only[aM]
    have hrv:∀ s:Fin g→ℝ,(fun j=>dg s j+dg d j) =dg fun j=>s j+d j:=fun s=>funext fun j=>by simp[dg]
    rw[hrv t1,hrv t2];apply en
    · simpa only[sub_re,gfn] using hd
    · rw[sub_im,sub_im,hg_im (fun j=>t1 j+d j),hg_im t1,hg_im (fun j=>t2 j+d j),hg_im t2]
   exact⟨hext_r r hpr_re,hext_r (fun j => -r j)
    (by simpa only[← sub_eq_add_neg] using hmr_re)⟩
 · choose n hn using htor
   have kd:∀ (d:Fin g→ℝ) (k:Fin g),df B (dg fun j=>t1 j+d j) k =df B (dg fun j=>t2 j+d j) k:=fun d k=>by
    rw[show dg (fun j=>t1 j+d j) =fun j=>dg (fun i=>t2 i+d i) j+(n j:ℂ) from funext fun j=>by
     simp only[dg,← ofReal_intCast,← ofReal_add];congr 1;linarith [hn j],
     bb]
   have hz:∀ k:Fin g,dw x a t1 k=dw x a t2 k:=fun k=>by
    dsimp only[dw]
    rw[show df B (dg fun j=>t1 j+dm x j+r j) k =df B (dg fun j=>t2 j+dm x j+r j) k by
     simpa[add_assoc] using kd (fun j=>dm x j+r j) k,
     show df B (dg fun j=>t1 j - r j) k =df B (dg fun j=>t2 j - r j) k by
      simpa[sub_eq_add_neg] using kd (-r) k,
     kd r k,
     show df B (dg fun j=>t1 j+dm x j - r j) k =df B (dg fun j=>t2 j+dm x j - r j) k by
      simpa[add_sub_assoc] using kd (fun j=>dm x j - r j) k]
   have ht:∀ k:Fin g,du x a t1 k=du x a t2 k:=fun k=>by
    dsimp only[du]
    rw[show df B (dg fun j=>t1 j - r j) k =df B (dg fun j=>t2 j - r j) k by
     simpa[sub_eq_add_neg] using kd (-r) k,
     show df B (dg fun j=>t1 j+dm x j+r j) k =df B (dg fun j=>t2 j+dm x j+r j) k by
      simpa[add_assoc] using kd (fun j=>dm x j+r j) k,
     show df B (dg t1) k=df B (dg t2) k by
      simpa using kd 0 k,
     kd r k,
     show df B (dg fun j=>t1 j+dm x j - r j) k =df B (dg fun j=>t2 j+dm x j - r j) k by
      simpa[add_sub_assoc] using kd (fun j=>dm x j - r j) k]
   simp only[dv,hz,ht]
end Stage4
section Stage5
open Complex Real Filter Topology MeasureTheory intervalIntegral Polynomial
lemma zM (ell:ℕ)
 (alpha beta:Fin ell→ℝ) (x:Fin (2*(ell - 1))→ℝ)
 (hx:IsMaximalGenusBranchConfig ell alpha beta x) {a₁ a₂:ℝ} (ha₁:0<a₁)
 (t1 t2:Fin (ell - 1)→ℝ) :
 ((∀ j:Fin 4,dn a₁ j=dn a₂ j) ∧(∀ m:Fin (ell - 1),dv x a₁ t1 m=dv x a₂ t2 m)) →
  (a₁=a₂∧c6 t1 t2):=fun⟨hb,hc⟩=>by
 have ha:a₁=a₂:=(cK a₁ a₂).1.1 hb;subst ha
 exact⟨rfl,(bX ⟨hx.2.1,hx.2.2.1⟩ ha₁.ne' t1 t2).1 hc⟩
end Stage5
end Q9
theorem OMA.solution : type_of% @OMA.S_arxiv_2508_04938.main :=
  fun ell alpha beta x hx _ _ ha₁ _ t₁ t₂ hb hc =>
    Q9.zM
      ell alpha beta x hx ha₁ t₁ t₂ ⟨hb, hc⟩
