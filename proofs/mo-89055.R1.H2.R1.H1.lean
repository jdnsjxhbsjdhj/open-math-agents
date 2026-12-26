import OMAReductions.R_mo_89055_R1_H2_R1
/-! Proof of `OMA.R_mo_89055_R1_H2_R1.H1`: exponential upper bound on triangulations of closed 1- and 2-manifolds. -/
namespace OMA.P_mo_89055_R1_H2_R1_H1
open Set Metric Topology Filter unitInterval OMA.S_mo_89055
noncomputable section
open Relation (ReflTransGen EqvGen)
open Finset (mem_filter mem_erase card_pair card_erase_of_mem card_univ card_pos card_eq_two card_eq_one card_eq_zero card_bij card_insert_of_notMem card_sdiff_add_card_eq_card sum_congr sum_le_sum sum_add_distrib sum_const mul_sum insert_erase sum_range_succ range_zero sum_empty)
open Nat (mod_eq_of_lt mod_self add_mod_right add_mod mod_mod pow_le_pow_right mul_le_mul mul_le_mul_left mod_lt card_congr card_prod card_eq_fintype_card card_le_card_of_injective cast_pos cast_sub cast_ne_zero succ_mul le_of_succ_le)
open List (mem_cons_self mem_append mem_finRange length_map getElem_map getElem_append_right get_mem pairwise_cons ext_getElem map_nil map_cons append_assoc)
open Fintype (card_fin card_fun card_coe equivFinOfCardEq)
open Path (trans_apply)
open ContinuousMap (coe_mk)
private abbrev RK {v:ℕ}:=@Realization v
private abbrev SC {v:ℕ}:=@IsSimplicialComplex v
private abbrev LE:=IsLocallyEuclidean
private abbrev FSJ {α β:Sort*}:=@Function.Surjective α β
private abbrev FR:=List.finRange
private abbrev FU {α:Type*} [Fintype α]:=@Finset.univ α _
private abbrev FV (v:ℕ):=Finset (Fin v)
private lemma cSV {α:Type*} [TopologicalSpace α] {p:α->Prop}:Continuous (Subtype.val:Subtype p->α):=continuous_subtype_val
private lemma cCT {α β:Type*} [TopologicalSpace α] [TopologicalSpace β] {b:β}:Continuous (fun _:α=>b):=continuous_const
private structure p3 (X:Type*) [TopologicalSpace X] (x0:X) where
 toFun:Path x0 x0->ZMod 2
 map_trans:∀ p q:Path x0 x0,toFun (p.trans q)=toFun p+toFun q
 map_homotopic:∀ {p q:Path x0 x0},p.Homotopic q->toFun p=toFun q
local instance {X:Type*} [TopologicalSpace X] {x0:X} :
 CoeFun (p3 X x0) (fun _=>Path x0 x0->ZMod 2):=⟨p3.toFun⟩
private lemma p3.ext {X:Type*} [TopologicalSpace X] {x0:X} {f g:p3 X x0}
 (h:∀ p,f p=g p):f=g:=by
 cases f;cases g;simp only [mk.injEq];exact funext h
private lemma p3.m0 {X:Type*} [TopologicalSpace X] {x0:X} (f:p3 X x0) :
 f (Path.refl x0)=0:=by
 have h1:f ((Path.refl x0).trans (Path.refl x0))=f (Path.refl x0)+f (Path.refl x0):=f.map_trans _ _;have h2:f ((Path.refl x0).trans (Path.refl x0))=f (Path.refl x0):=f.map_homotopic (Path.Homotopic.refl_trans _);have h3:f (Path.refl x0)+f (Path.refl x0)=f (Path.refl x0):=h1.symm.trans h2;have h4:f (Path.refl x0)+f (Path.refl x0)=0:=CharTwo.add_self_eq_zero _;exact h3.symm.trans h4
private def p3.m3 {X Y:Type*} [TopologicalSpace X] [TopologicalSpace Y]
 {x0:X} {y0:Y} (g:C(X,Y)) (hg:g x0=y0) (χ:p3 Y y0):p3 X x0 where
 toFun p:=χ ((p.map g.continuous).cast hg.symm hg.symm)
 map_trans p q:=by
  have h:((p.trans q).map g.continuous).cast hg.symm hg.symm =((p.map g.continuous).cast hg.symm hg.symm).trans
   ((q.map g.continuous).cast hg.symm hg.symm):=by
   ext t
   change g ((p.trans q) t)=(((p.map g.continuous).cast hg.symm hg.symm).trans
    ((q.map g.continuous).cast hg.symm hg.symm)) t
   rw [trans_apply,trans_apply];split_ifs <;> rfl
  rw [h,χ.map_trans]
 map_homotopic {p q} hpq:=by
  apply χ.map_homotopic;obtain ⟨H⟩:=hpq
  exact ⟨{
   toFun:=fun st=>g (H st)
   continuous_toFun:=g.continuous.comp H.continuous
   map_zero_left:=fun t=>by simp
   map_one_left:=fun t=>by simp
   prop':=fun s t ht=>by
    rcases ht with rfl | rfl
    · simp [hg]
    · simp [hg]
  }⟩
private lemma p4 {X:Type*} [TopologicalSpace X] {x0 x₁:X}
 (α:Path x0 x₁) (q₁ q₂:Path x₁ x₁) :
 ((α.trans (q₁.trans q₂)).trans α.symm).Homotopic
  (((α.trans q₁).trans α.symm).trans ((α.trans q₂).trans α.symm)):=by
 have h1:(((α.trans q₁).trans α.symm).trans ((α.trans q₂).trans α.symm)).Homotopic
  ((α.trans q₁).trans (α.symm.trans ((α.trans q₂).trans α.symm))):=
  Path.Homotopic.trans_assoc _ _ _
 have h2:(α.symm.trans ((α.trans q₂).trans α.symm)).Homotopic
  ((α.symm.trans (α.trans q₂)).trans α.symm):=
  (Path.Homotopic.trans_assoc _ _ _).symm
 have h3:(α.symm.trans (α.trans q₂)).Homotopic ((α.symm.trans α).trans q₂):=(Path.Homotopic.trans_assoc _ _ _).symm
 have h4:((α.symm.trans α).trans q₂).Homotopic q₂:=
  (Path.Homotopic.hcomp (Path.Homotopic.symm_trans α) (Path.Homotopic.refl q₂)).trans
   (Path.Homotopic.refl_trans q₂)
 have h5:(α.symm.trans ((α.trans q₂).trans α.symm)).Homotopic (q₂.trans α.symm):=h2.trans (Path.Homotopic.hcomp (h3.trans h4) (Path.Homotopic.refl α.symm))
 have h6:(((α.trans q₁).trans α.symm).trans ((α.trans q₂).trans α.symm)).Homotopic
  ((α.trans q₁).trans (q₂.trans α.symm)):=
  h1.trans (Path.Homotopic.hcomp (Path.Homotopic.refl _) h5)
 have h7:((α.trans (q₁.trans q₂)).trans α.symm).Homotopic
  ((α.trans q₁).trans (q₂.trans α.symm)):=
  (Path.Homotopic.hcomp (Path.Homotopic.trans_assoc α q₁ q₂).symm (Path.Homotopic.refl _)).trans
   (Path.Homotopic.trans_assoc _ _ _)
 exact h7.trans h6.symm
private lemma p5 {X:Type*} [TopologicalSpace X] {x0 x₁:X}
 (α:Path x0 x₁) (p:Path x0 x0) :
 ((α.trans ((α.symm.trans p).trans α)).trans α.symm).Homotopic p:=by
 have a1:(α.trans ((α.symm.trans p).trans α)).Homotopic (((α.trans α.symm).trans p).trans α):=
  (Path.Homotopic.trans_assoc α (α.symm.trans p) α).symm.trans
   (Path.Homotopic.hcomp (Path.Homotopic.trans_assoc α α.symm p).symm (Path.Homotopic.refl α))
 have h1:((α.trans ((α.symm.trans p).trans α)).trans α.symm).Homotopic
  (((α.trans α.symm).trans p).trans (α.trans α.symm)):=
  (Path.Homotopic.hcomp a1 (Path.Homotopic.refl α.symm)).trans
   (Path.Homotopic.trans_assoc _ α α.symm)
 have b1:=(Path.Homotopic.hcomp (Path.Homotopic.trans_symm α) (Path.Homotopic.refl p)).trans
  (Path.Homotopic.refl_trans p)
 have h2:(((α.trans α.symm).trans p).trans (α.trans α.symm)).Homotopic p:=(Path.Homotopic.hcomp b1 (Path.Homotopic.trans_symm α)).trans (Path.Homotopic.trans_refl p);exact h1.trans h2
private def p3.m4 {X:Type*} [TopologicalSpace X] {x0 x₁:X}
 (α:Path x0 x₁):p3 X x0 ≃ p3 X x₁ where
 toFun χ:={
  toFun:=fun q=>χ ((α.trans q).trans α.symm)
  map_trans:=fun q₁ q₂=>by rw [χ.map_homotopic (p4 α q₁ q₂),χ.map_trans]
  map_homotopic:=fun {q₁ q₂} hq=>
   χ.map_homotopic (Path.Homotopic.hcomp
    (Path.Homotopic.hcomp (Path.Homotopic.refl α) hq) (Path.Homotopic.refl α.symm))
 }
 invFun χ:={
  toFun:=fun q=>χ ((α.symm.trans q).trans α)
  map_trans:=fun q₁ q₂=>by
   have h:=p4 α.symm q₁ q₂;rw [Path.symm_symm] at h;rw [χ.map_homotopic h,χ.map_trans]
  map_homotopic:=fun {q₁ q₂} hq=>
   χ.map_homotopic (Path.Homotopic.hcomp
    (Path.Homotopic.hcomp (Path.Homotopic.refl α.symm) hq) (Path.Homotopic.refl α))
 }
 left_inv χ:=by apply p3.ext;intro p;exact χ.map_homotopic (p5 α p)
 right_inv χ:=by apply p3.ext;intro p;have h:=p5 α.symm p;rw [Path.symm_symm] at h;exact χ.map_homotopic h
private lemma p3.m5 {X:Type*} [TopologicalSpace X] {x0:X}
 (f:C(X,X)) (H:C(I×X,X))
 (h0:∀ x,H (0,x)=f x) (h1:∀ x,H (1,x)=x) :
 Function.Bijective (p3.m3 f rfl:p3 X (f x0)->p3 X x0):=by
 let α:Path (f x0) x0:={
  toFun:=fun s=>H (s,x0)
  continuous_toFun:=H.continuous.comp (continuous_id.prodMk cCT)
  source':=h0 x0
  target':=h1 x0
 }
 have hcomp:∀ χ:p3 X x0,p3.m3 f rfl (p3.m4 α.symm χ)=χ:=by
  intro χ;apply p3.ext;intro p
  have hcast : ((p.map f.continuous).cast rfl rfl)=p.map f.continuous:=by ext t;rfl
  show χ ((α.symm.trans ((p.map f.continuous).cast rfl rfl)).trans α.symm.symm)=χ p
  rw [hcast,Path.symm_symm];apply χ.map_homotopic
  let u:I×I->I:=fun ⟨s,t⟩=>
   ⟨(s:ℝ)+(1 - (s:ℝ))*max (1 - 4*(t:ℝ)) (max 0 (2*(t:ℝ) - 1)),by
    have hs0:(0:ℝ) ≤ s:=s.2.1;have hs1:(s:ℝ) ≤ 1:=s.2.2;have ht0:(0:ℝ) ≤ t:=t.2.1;have ht1:(t:ℝ) ≤ 1:=t.2.2;constructor
    · have hm:0 ≤ max (1 - 4*(t:ℝ)) (max 0 (2*(t:ℝ) - 1)):=le_trans (le_max_left _ _) (le_max_right _ _)
      nlinarith
    · have hm:max (1 - 4*(t:ℝ)) (max 0 (2*(t:ℝ) - 1)) ≤ 1:=by
       apply max_le;linarith;apply max_le <;> linarith
      nlinarith⟩
  let v:I×I->I:=fun ⟨_,t⟩=>
   ⟨min 1 (max 0 (4*(t:ℝ) - 1)),by
    constructor
    · exact le_min zero_le_one (le_max_left _ _)
    · exact min_le_left _ _⟩
  have hu_cont:Continuous u:=by
   refine Continuous.subtype_mk ?_ _;have hs:Continuous (fun st:I×I=>(st.1:ℝ)):=cSV.comp continuous_fst;have ht:Continuous (fun st:I×I=>(st.2:ℝ)):=cSV.comp continuous_snd
   fun_prop
  have hv_cont:Continuous v:=by
   refine Continuous.subtype_mk ?_ _;have ht:Continuous (fun st:I×I=>(st.2:ℝ)):=cSV.comp continuous_snd
   fun_prop
  have hH1:((α.symm.trans (p.map f.continuous)).trans α).Homotopic
   (((Path.refl x0).trans p).trans (Path.refl x0)):=⟨{
   toFun:=fun st=>H (u st,p (v st))
   continuous_toFun:=H.continuous.comp (hu_cont.prodMk (p.continuous.comp hv_cont))
   map_zero_left:=fun t=>by
    change H (u (0,t),p (v (0,t)))=((α.symm.trans (p.map f.continuous)).trans α) t;rw [trans_apply]
    by_cases h12:(t:ℝ) ≤ 1 / 2
    · rw [dif_pos h12,trans_apply]
      by_cases h14:(t:ℝ) ≤ 1 / 4
      · have h2t : 2*(t : ℝ) ≤ 1 / 2:=by linarith
        rw [dif_pos h2t,Path.symm_apply]
        have huv : u (0,t)=σ ⟨2*(2*(t : ℝ)),by constructor <;> linarith [t.2.1]⟩:=by
         ext;simp only [u,unitInterval.coe_symm_eq,Set.Icc.coe_zero]
         have:max (1 - 4*(t:ℝ)) (max 0 (2*(t:ℝ) - 1))=1 - 4*(t:ℝ):=by rw [max_eq_left];apply max_le <;> linarith
         rw [this];ring
        have hvv:v (0,t)=0:=by ext;simp only [v,Set.Icc.coe_zero];have : max 0 (4*(t : ℝ) - 1)=0:=max_eq_left (by linarith);rw [this];norm_num
        rw [huv,hvv,p.source];rfl
      · have h2t : ¬ 2*(t : ℝ) ≤ 1 / 2:=by linarith
        rw [dif_neg h2t]
        have huv:u (0,t)=0:=by
         ext;simp only [u,Set.Icc.coe_zero]
         have:max (1 - 4*(t:ℝ)) (max 0 (2*(t:ℝ) - 1))=0:=by rw [max_eq_right];exact max_eq_left (by linarith);exact le_trans (by linarith) (le_max_left _ _)
         rw [this];ring
        have hvv : v (0,t)=⟨2*(2*(t : ℝ)) - 1,by constructor <;> linarith⟩:=by ext;simp only [v];have : max 0 (4*(t : ℝ) - 1)=4*(t : ℝ) - 1:=max_eq_right (by linarith);rw [this,min_eq_right (by linarith)];ring
        rw [huv,hvv,h0];rfl
    · rw [dif_neg h12]
      have huv : u (0,t)=⟨2*(t : ℝ) - 1,by constructor <;> linarith [t.2.2]⟩:=by
       ext;simp only [u,Set.Icc.coe_zero]
       have:max (1 - 4*(t:ℝ)) (max 0 (2*(t:ℝ) - 1))=2*(t:ℝ) - 1:=by rw [max_eq_right (le_trans (by linarith) (le_max_left _ _)),max_eq_right (by linarith)]
       rw [this];ring
      have hvv:v (0,t)=1:=by ext;simp only [v,Set.Icc.coe_one];rw [max_eq_right (by linarith),min_eq_left (by linarith)]
      rw [huv,hvv,p.target];rfl
   map_one_left:=fun t=>by
    change H (u (1,t),p (v (1,t)))=(((Path.refl x0).trans p).trans (Path.refl x0)) t
    have hu1:u (1,t)=1:=by ext;simp only [u,Set.Icc.coe_one];ring
    rw [hu1,h1,trans_apply]
    by_cases h12:(t:ℝ) ≤ 1 / 2
    · rw [dif_pos h12,trans_apply]
      by_cases h14:(t:ℝ) ≤ 1 / 4
      · have h2t : 2*(t : ℝ) ≤ 1 / 2:=by linarith
        rw [dif_pos h2t,Path.refl_apply]
        have hvv:v (1,t)=0:=by ext;simp only [v,Set.Icc.coe_zero];rw [max_eq_left (by linarith)];norm_num
        rw [hvv,p.source]
      · have h2t : ¬ 2*(t : ℝ) ≤ 1 / 2:=by linarith
        rw [dif_neg h2t]
        have hvv : v (1,t)=⟨2*(2*(t : ℝ)) - 1,by constructor <;> linarith⟩:=by ext;simp only [v];rw [max_eq_right (by linarith),min_eq_right (by linarith)];ring
        rw [hvv]
    · rw [dif_neg h12,Path.refl_apply]
      have hvv:v (1,t)=1:=by ext;simp only [v,Set.Icc.coe_one];rw [max_eq_right (by linarith),min_eq_left (by linarith)]
      rw [hvv,p.target]
   prop':=fun s t ht=>by
    rcases ht with rfl | rfl
    · have hu0:u (s,0)=1:=by
       ext;simp only [u,Set.Icc.coe_zero,Set.Icc.coe_one]
       have : max (1 - 4*(0 : ℝ)) (max 0 (2*(0 : ℝ) - 1))=1:=by norm_num
       rw [this];ring
      have hv0:v (s,0)=0:=by ext;simp only [v,Set.Icc.coe_zero];norm_num
      simp [hu0,hv0,h1,p.source]
    · have hu1:u (s,1)=1:=by
       ext;simp only [u,Set.Icc.coe_one]
       have : max (1 - 4*(1 : ℝ)) (max 0 (2*(1 : ℝ) - 1))=1:=by norm_num
       rw [this];ring
      have hv1:v (s,1)=1:=by ext;simp only [v,Set.Icc.coe_one];norm_num
      simp [hu1,hv1,h1,p.target]
  }⟩
  exact hH1.trans ((Path.Homotopic.hcomp (Path.Homotopic.refl_trans p) (Path.Homotopic.refl _)).trans
   (Path.Homotopic.trans_refl p))
 have heq:(p3.m3 f rfl:p3 X (f x0)->p3 X x0) =(p3.m4 α.symm).symm:=by
  funext χ
  have:=hcomp ((p3.m4 α.symm).symm χ);simpa using this
 rw [heq];exact (p3.m4 α.symm).symm.bijective
private lemma p3.m6 {X Y:Type*} [TopologicalSpace X] [TopologicalSpace Y]
 {x0:X} {y0:Y} (i:C(X,Y)) (r:C(Y,X))
 (hi:i x0=y0) (hr:r y0=x0)
 (H:C(I×X,X)) (h0:∀ x,H (0,x)=r (i x)) (h1:∀ x,H (1,x)=x)
 [Finite (p3 Y y0)] :
 Finite (p3 X x0)/\Nat.card (p3 X x0) ≤ Nat.card (p3 Y y0):=by
 have hcomp:(p3.m3 i hi) ∘ (p3.m3 r hr) =p3.m3 (r.comp i) (by simp [hi,hr]):=by
  funext χ;apply p3.ext;intro p
  show χ ((((p.map i.continuous).cast hi.symm hi.symm).map r.continuous).cast hr.symm hr.symm) =χ ((p.map (r.continuous.comp i.continuous)).cast _ _)
  rfl
 have hbij:Function.Bijective
  (p3.m3 (r.comp i) rfl:p3 X ((r.comp i) x0)->p3 X x0):=
  p3.m5 (r.comp i) H h0 h1
 have hri : (r.comp i) x0=x0:=by simp [hi,hr]
 have hbij':Function.Bijective (p3.m3 (r.comp i) hri):=by
  have hcast_eq:∀ (y:X) (hy:(r.comp i) x0=y),Function.Bijective (p3.m3 (r.comp i) hy):=by intro y hy;subst hy;exact hbij
  exact hcast_eq x0 hri
 have hinj:Function.Injective (p3.m3 r hr):=by intro a b hab;apply hbij'.1;rw [←hcomp];exact congrArg (p3.m3 i hi) hab
 exact ⟨Finite.of_injective _ hinj,card_le_card_of_injective _ hinj⟩
private def p3.m7 {X Y:Type*} [TopologicalSpace X] [TopologicalSpace Y]
 (e:X ≃ₜ Y) (x0:X):p3 X x0 ≃ p3 Y (e x0) where
 toFun:=p3.m3 ⟨e.symm,e.symm.continuous⟩ (e.symm_apply_apply x0)
 invFun:=p3.m3 ⟨e,e.continuous⟩ rfl
 left_inv χ:=by
  apply p3.ext;intro p
  show χ _=χ p;congr 1;ext t;simp
 right_inv χ:=by
  apply p3.ext;intro p
  show χ _=χ p;congr 1;ext t;simp
private abbrev S1:Type:={z:ℂ // ‖z‖=1}
private def p6 : S1:=⟨1,by simp⟩
private def ang (w:ℂ):ℝ:=Real.arctan (w.im / w.re)
private lemma p7 {w:ℂ} (hw:‖w‖=1):‖w - 1‖ ^ 2=2 - 2*w.re:=by
 have h1:‖w‖ ^ 2=w.re ^ 2+w.im ^ 2:=by rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply];ring
 have h2:‖w - 1‖ ^ 2=(w.re - 1) ^ 2+w.im ^ 2:=by rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply];simp [pow_two]
 rw [hw] at h1
 nlinarith
private lemma p8 {w:ℂ} (hw:‖w‖=1) (h:‖w - 1‖ < 1) :
 (1 / 2:ℝ) < w.re:=by
 have hsq : ‖w - 1‖ ^ 2 < 1:=by nlinarith [norm_nonneg (w - 1)]
 rw [p7 hw] at hsq;linarith
private lemma p9 {w:ℂ} (hw:‖w‖=1) (hre:0 < w.re) :
 Complex.exp (ang w*Complex.I)=w:=by
 rw [Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]
 unfold ang
 rw [Real.cos_arctan,Real.sin_arctan]
 have hsq:1+(w.im / w.re) ^ 2=(1 / w.re) ^ 2:=by
  have hnorm:w.re ^ 2+w.im ^ 2=1:=by have:=Complex.normSq_eq_norm_sq w;rw [hw,Complex.normSq_apply] at this;nlinarith
  field_simp [hre.ne']
  exact hnorm
 have hsqrt:Real.sqrt (1+(w.im / w.re) ^ 2)=1 / w.re:=by rw [hsq,Real.sqrt_sq (by positivity)]
 rw [hsqrt];apply Complex.ext
 · simp
 · simp;field_simp [hre.ne']
private lemma p10 {w:ℂ} (hw:‖w‖=1) (h:‖w - 1‖ < 1 / 2) :
 |ang w| < Real.pi / 4:=by
 have hsq : ‖w - 1‖ ^ 2 < 1 / 4:=by nlinarith [norm_nonneg (w - 1)]
 rw [p7 hw] at hsq
 have hre : 7 / 8 < w.re:=by linarith
 have him:|w.im| < 1 / 2:=by
  have h1:|w.im| ≤ ‖w - 1‖:=by have:=Complex.abs_im_le_norm (w - 1);simpa using this
  linarith
 have hdiv:|w.im / w.re| < 1:=by rw [abs_div,abs_of_pos (by linarith : 0 < w.re),div_lt_one (by linarith)];linarith
 unfold ang
 rw [abs_lt];constructor
 · have hneg : -(Real.pi / 4)=Real.arctan (-1):=by rw [Real.arctan_neg,Real.arctan_one]
   rw [hneg];exact Real.arctan_strictMono (by linarith [(abs_lt.mp hdiv).1])
 · rw [←Real.arctan_one];exact Real.arctan_strictMono (by linarith [(abs_lt.mp hdiv).2])
private lemma p11 {w₁ w₂:ℂ} (h1:‖w₁‖=1) (h2:‖w₂‖=1)
 (d1:‖w₁ - 1‖ < 1 / 2) (d2:‖w₂ - 1‖ < 1 / 2) :
 ang (w₁*w₂)=ang w₁+ang w₂:=by
 have h12 : ‖w₁*w₂‖=1:=by rw [norm_mul,h1,h2,one_mul]
 have d12:‖w₁*w₂ - 1‖ < 1:=by
  calc ‖w₁*w₂ - 1‖=‖w₁*(w₂ - 1)+(w₁ - 1)‖:=by ring_nf
   _ ≤ ‖w₁*(w₂ - 1)‖+‖w₁ - 1‖:=norm_add_le _ _
   _=‖w₁‖*‖w₂ - 1‖+‖w₁ - 1‖:=by rw [norm_mul]
   _=‖w₂ - 1‖+‖w₁ - 1‖:=by rw [h1,one_mul]
   _ < 1:=by linarith
 have r1 : 0 < w₁.re:=by linarith [p8 h1 (by linarith)]
 have r2 : 0 < w₂.re:=by linarith [p8 h2 (by linarith)]
 have r12 : 0 < (w₁*w₂).re:=by linarith [p8 h12 d12]
 have hexp:Complex.exp (ang (w₁*w₂)*Complex.I)=Complex.exp ((ang w₁+ang w₂)*Complex.I):=by rw [p9 h12 r12,add_mul,Complex.exp_add,p9 h1 r1,p9 h2 r2]
 have hsin:Real.sin (ang (w₁*w₂))=Real.sin (ang w₁+ang w₂):=by
  have hexp':Complex.exp (↑(ang (w₁*w₂))*Complex.I) =Complex.exp (↑(ang w₁+ang w₂)*Complex.I):=by simpa [Complex.ofReal_add] using hexp
  have:=congrArg Complex.im hexp';rw [Complex.exp_ofReal_mul_I_im,Complex.exp_ofReal_mul_I_im] at this;exact this
 have hbd1:ang (w₁*w₂)∈Set.Icc (-(Real.pi / 2)) (Real.pi / 2):=by unfold ang;exact ⟨(Real.neg_pi_div_two_lt_arctan _).le,(Real.arctan_lt_pi_div_two _).le⟩
 have hbd2:ang w₁+ang w₂∈Set.Icc (-(Real.pi / 2)) (Real.pi / 2):=by have a1:=abs_lt.mp (p10 h1 d1);have a2:=abs_lt.mp (p10 h2 d2);constructor <;> linarith
 exact Real.injOn_sin hbd1 hbd2 hsin
private lemma p12 : ang 1=0:=by simp [ang]
private lemma p13 {w:ℂ} (hw:‖w‖=1):ang (w / w)=0:=by
 have hne : w≠0:=by intro h;simp [h] at hw
 rw [div_self hne,p12]
private def p14 (M k:ℕ):I:=⟨min 1 ((k : ℝ) / (M : ℝ)),⟨le_min zero_le_one (by positivity),min_le_left _ _⟩⟩
private lemma p15 {M k:ℕ} (hM:0 < M) (hk:k ≤ M) :
 (p14 M k:ℝ)=(k:ℝ) / (M:ℝ):=by
 simp only [p14];exact min_eq_right (div_le_one_of_le₀ (Nat.cast_le.mpr hk) (by positivity))
private lemma p16 (M:ℕ):p14 M 0=0:=by ext;simp [p14]
private lemma p17 {M:ℕ} (hM:0 < M):p14 M M=1:=by ext;rw [p15 hM le_rfl,div_self (cast_ne_zero.mpr hM.ne')];rfl
private def p18 (γ:C(I,S1)) (M:ℕ):ℝ:=∑ i∈Finset.range M,ang ((γ (p14 M (i+1))).val / (γ (p14 M i)).val)
private def p19 (γ:C(I,S1)) (M:ℕ):Prop:=0 < M/\∀ s t:I,|(s:ℝ) - (t:ℝ)| ≤ 1 / (M:ℝ)->‖(γ s).val - (γ t).val‖ < 1 / 2
private lemma p20 (γ:C(I,S1)) {ε:ℝ} (hε:0 < ε) :
 ∃ M:ℕ,0 < M/\∀ s t:I,|(s:ℝ) - (t:ℝ)| ≤ 1 / (M:ℝ)->‖(γ s).val - (γ t).val‖ < ε:=by
 have huc:UniformContinuous (fun t:I=>(γ t).val):=CompactSpace.uniformContinuous_of_continuous (cSV.comp γ.continuous);rw [Metric.uniformContinuous_iff] at huc;obtain ⟨δ,hδ,hdist⟩:=huc ε hε;obtain ⟨M,hM⟩:=exists_nat_gt (1 / δ);refine ⟨M+1,Nat.succ_pos M,fun s t hst=>?_⟩
 have hMpos : (0 : ℝ) < ((M+1 : ℕ) : ℝ):=by positivity
 have hlt:|(s:ℝ) - (t:ℝ)| < δ:=by
  have h1:1 / ((M+1:ℕ):ℝ) < δ:=by
   rw [div_lt_iff₀ hMpos]
   have : 1 / δ < (M : ℝ)+1:=by linarith
   have:=(div_lt_iff₀ hδ).mp this
   push_cast;linarith
  exact lt_of_le_of_lt hst h1
 simpa [dist_eq_norm] using hdist (show dist s t < δ by rw [Subtype.dist_eq,Real.dist_eq];exact hlt)
private lemma p21 (γ:C(I,S1)):∃ M,p19 γ M:=p20 γ (by norm_num)
private lemma p22 {a b:ℂ} (hb:‖b‖=1):‖a / b - 1‖=‖a - b‖:=by
 have hb0 : b≠0:=by intro h;simp [h] at hb
 calc ‖a / b - 1‖=‖(a - b) / b‖:=by rw [sub_div,div_self hb0]
  _=‖a - b‖ / ‖b‖:=norm_div _ _
  _=‖a - b‖:=by rw [hb,div_one]
private lemma p23 (γ:C(I,S1)) {M k:ℕ} (hM:p19 γ M) (hk:0 < k) :
 p18 γ (M*k)=p18 γ M:=by
 unfold p18
 have hMk:0 < M*k:=Nat.mul_pos hM.1 hk;have hMpos:(0:ℝ) < M:=cast_pos.mpr hM.1;have hkpos:(0:ℝ) < k:=cast_pos.mpr hk
 have hblock:∀ i < M,
  ∑ j∈Finset.range k,
   ang ((γ (p14 (M*k) (i*k+j+1))).val /
    (γ (p14 (M*k) (i*k+j))).val) =
  ang ((γ (p14 M (i+1))).val / (γ (p14 M i)).val):=by
  intro i hi
  have hinner:∀ (m:ℕ),m ≤ k ->
   ∑ j∈Finset.range m,
    ang ((γ (p14 (M*k) (i*k+j+1))).val /
     (γ (p14 (M*k) (i*k+j))).val) =
   ang ((γ (p14 (M*k) (i*k+m))).val /
    (γ (p14 (M*k) (i*k))).val):=by
   intro m hm
   induction m with
   | zero=>simp [p13 (γ _).2]
   | succ m ih=>
    rw [sum_range_succ,ih (le_of_succ_le hm)];have hle0:i*k ≤ M*k:=Nat.mul_le_mul_right k hi.le
    have hlem:i*k+m ≤ M*k:=by
     have : i*k+k ≤ M*k:=by rw [←succ_mul];exact Nat.mul_le_mul_right k hi
     omega
    have hlem1:i*k+m+1 ≤ M*k:=by
     have : i*k+k ≤ M*k:=by rw [←succ_mul];exact Nat.mul_le_mul_right k hi
     omega
    set p0:=p14 (M*k) (i*k);set pm:=p14 (M*k) (i*k+m);set pm1:=p14 (M*k) (i*k+m+1)
    have hdist1:|(pm:ℝ) - (p0:ℝ)| ≤ 1 / (M:ℝ):=by
     rw [p15 hMk hlem,p15 hMk hle0];push_cast
     have hsub:((i:ℝ)*k+m) / ((M:ℝ)*k) - (i:ℝ)*k / ((M:ℝ)*k) =(m : ℝ) / ((M : ℝ)*k):=by ring
     rw [hsub,abs_of_nonneg (by positivity),div_le_div_iff₀ (by positivity) hMpos];have:(m:ℝ) ≤ k:=Nat.cast_le.mpr (le_of_succ_le hm)
     nlinarith
    have hdist2:|(pm1:ℝ) - (pm:ℝ)| ≤ 1 / (M:ℝ):=by
     rw [p15 hMk hlem1,p15 hMk hlem];push_cast
     have hsub:((i:ℝ)*k+m+1) / ((M:ℝ)*k) - ((i:ℝ)*k+m) / ((M:ℝ)*k) =1 / ((M : ℝ)*k):=by ring
     rw [hsub,abs_of_nonneg (by positivity),div_le_div_iff₀ (by positivity) hMpos]
     have : (1 : ℝ) ≤ k:=by exact_mod_cast hk
     nlinarith
    have hn1 : ‖(γ pm).val / (γ p0).val‖=1:=by rw [norm_div,(γ pm).2,(γ p0).2,div_one]
    have hn2 : ‖(γ pm1).val / (γ pm).val‖=1:=by rw [norm_div,(γ pm1).2,(γ pm).2,div_one]
    have hd1:‖(γ pm).val / (γ p0).val - 1‖ < 1 / 2:=by rw [p22 (γ p0).2];exact hM.2 pm p0 hdist1
    have hd2:‖(γ pm1).val / (γ pm).val - 1‖ < 1 / 2:=by rw [p22 (γ pm).2];exact hM.2 pm1 pm hdist2
    rw [←p11 hn1 hn2 hd1 hd2]
    have hne : (γ pm).val≠0:=by intro h;have:=(γ pm).2;simp [h] at this
    have heq:(γ pm).val / (γ p0).val*((γ pm1).val / (γ pm).val)=(γ pm1).val / (γ p0).val:=by field_simp [hne]
    rw [heq]
    have : i*k+m+1=i*k+(m+1):=by omega
    simp only [pm1,this]
  rw [hinner k le_rfl]
  have hpt1:p14 (M*k) (i*k+k)=p14 M (i+1):=by
   ext
   have hle1 : i*k+k ≤ M*k:=by rw [←succ_mul];exact Nat.mul_le_mul_right k hi
   rw [p15 hMk hle1,p15 hM.1 hi];push_cast;have hk0:(k:ℝ)≠0:=cast_ne_zero.mpr hk.ne'
   field_simp [hk0]
  have hpt0:p14 (M*k) (i*k)=p14 M i:=by
   ext;rw [p15 hMk (Nat.mul_le_mul_right k hi.le),p15 hM.1 hi.le];push_cast;have hk0:(k:ℝ)≠0:=cast_ne_zero.mpr hk.ne'
   field_simp [hk0]
  rw [hpt1,hpt0]
 suffices ∀ n ≤ M,∑ r∈Finset.range (n*k),ang ((γ (p14 (M*k) (r+1))).val / (γ (p14 (M*k) r)).val) =∑ i∈Finset.range n,ang ((γ (p14 M (i+1))).val / (γ (p14 M i)).val) from
  this M le_rfl
 intro n hn
 induction n with
 | zero=>simp
 | succ n ih=>rw [succ_mul,Finset.sum_range_add,sum_range_succ,ih (le_of_succ_le hn),hblock n hn]
private lemma p24 (γ:C(I,S1)) {M1 M2:ℕ}
 (h1:p19 γ M1) (h2:p19 γ M2) :
 p18 γ M1=p18 γ M2:=by
 calc p18 γ M1=p18 γ (M1*M2):=(p23 γ h1 h2.1).symm
  _=p18 γ (M2*M1):=by rw [Nat.mul_comm]
  _=p18 γ M2:=p23 γ h2 h1.1
private lemma p25 (γ:C(I,S1)) {M:ℕ} (hM:p19 γ M) :
 Complex.exp (p18 γ M*Complex.I)=(γ 1).val / (γ 0).val:=by
 unfold p18
 rw [Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]
 have hstep:∀ i∈Finset.range M,Complex.exp (↑(ang ((γ (p14 M (i+1))).val / (γ (p14 M i)).val))*Complex.I) =(γ (p14 M (i+1))).val / (γ (p14 M i)).val:=by
  intro i hi;have hi':i < M:=Finset.mem_range.mp hi;set p1:=p14 M (i+1);set p0:=p14 M i
  have hnorm : ‖(γ p1).val / (γ p0).val‖=1:=by rw [norm_div,(γ p1).2,(γ p0).2,div_one]
  have hdist:|(p1:ℝ) - (p0:ℝ)| ≤ 1 / (M:ℝ):=by rw [p15 hM.1 hi',p15 hM.1 hi'.le];push_cast;rw [←sub_div,add_sub_cancel_left,abs_of_nonneg (by positivity)]
  have hlt:‖(γ p1).val / (γ p0).val - 1‖ < 1:=by rw [p22 (γ p0).2];linarith [hM.2 p1 p0 hdist]
  exact p9 hnorm (by linarith [p8 hnorm hlt])
 rw [Finset.prod_congr rfl hstep]
 suffices ∀ (m:ℕ),m ≤ M ->∏ i∈Finset.range m,((γ (p14 M (i+1))).val / (γ (p14 M i)).val) =(γ (p14 M m)).val / (γ 0).val by
  rw [this M le_rfl,p17 hM.1]
 intro m hm
 induction m with
 | zero=>rw [Finset.prod_range_zero,p16,div_self];intro h;have:=(γ 0).2;simp [h] at this
 | succ m ih=>
  rw [Finset.prod_range_succ,ih (le_of_succ_le hm)]
  have hne:(γ (p14 M m)).val≠0:=by intro h;have:=(γ (p14 M m)).2;simp [h] at this
  field_simp [hne]
private def p26 (γ:Path p6 p6):ℝ:=p18 γ.toContinuousMap (p21 γ.toContinuousMap).choose
private lemma p27 {γ:Path p6 p6} {M:ℕ} (hM:p19 γ.toContinuousMap M) :
 p26 γ=p18 γ.toContinuousMap M:=
 p24 γ.toContinuousMap (p21 γ.toContinuousMap).choose_spec hM
private lemma p28 (γ:Path p6 p6) :
 ∃ k:ℤ,p26 γ=(k:ℝ)*(2*Real.pi):=by
 have hM:=(p21 γ.toContinuousMap).choose_spec;have hexp:=p25 γ.toContinuousMap hM
 have h01:(γ.toContinuousMap 1).val / (γ.toContinuousMap 0).val=1:=by change (γ 1).val / (γ 0).val=1;rw [γ.source,γ.target];simp [p6]
 rw [h01] at hexp;obtain ⟨k,hk⟩:=Complex.exp_eq_one_iff.mp hexp;refine ⟨k,?_⟩
 have hk':(p26 γ:ℂ)*Complex.I=((k:ℝ)*(2*Real.pi):ℂ)*Complex.I:=by simpa [p26,mul_assoc,mul_left_comm,mul_comm] using hk
 have hre:=mul_right_cancel₀ Complex.I_ne_zero hk'
 exact_mod_cast hre
private def p29 (γ:Path p6 p6):ℤ:=(p28 γ).choose
private lemma p30 (γ:Path p6 p6) :
 p26 γ=(p29 γ:ℝ)*(2*Real.pi):=
 (p28 γ).choose_spec
private lemma p31 {γ:Path p6 p6} {k:ℤ}
 (h:p26 γ=(k:ℝ)*(2*Real.pi)):p29 γ=k:=by
 have h2:=(p30 γ).symm.trans h
 have hpi : (2*Real.pi : ℝ)≠0:=by positivity
 have:(p29 γ:ℝ)=(k:ℝ):=mul_right_cancel₀ hpi h2
 exact_mod_cast this
private lemma p32 (p q:Path p6 p6):p29 (p.trans q)=p29 p+p29 q:=by
 obtain ⟨Mp,hMp_pos,hMp⟩:=p20 p.toContinuousMap (by norm_num : (0 : ℝ) < 1 / 4);obtain ⟨Mq,hMq_pos,hMq⟩:=p20 q.toContinuousMap (by norm_num : (0 : ℝ) < 1 / 4);let M:=max Mp Mq;have hMpos:0 < M:=lt_of_lt_of_le hMp_pos (le_max_left _ _)
 have hMp':∀ s t:I,|(s:ℝ) - (t:ℝ)| ≤ 1 / (M:ℝ)->‖(p s).val - (p t).val‖ < 1 / 4:=
  fun s t h=>hMp s t (le_trans h (one_div_le_one_div_of_le (cast_pos.mpr hMp_pos)
   (Nat.cast_le.mpr (le_max_left _ _))))
 have hMq':∀ s t:I,|(s:ℝ) - (t:ℝ)| ≤ 1 / (M:ℝ)->‖(q s).val - (q t).val‖ < 1 / 4:=
  fun s t h=>hMq s t (le_trans h (one_div_le_one_div_of_le (cast_pos.mpr hMq_pos)
   (Nat.cast_le.mpr (le_max_right _ _))))
 have hMp_good:p19 p.toContinuousMap M:=⟨hMpos,fun s t h=>lt_trans (hMp' s t h) (by norm_num)⟩;have hMq_good:p19 q.toContinuousMap M:=⟨hMpos,fun s t h=>lt_trans (hMq' s t h) (by norm_num)⟩
 have hMpq:p19 (p.trans q).toContinuousMap (2*M):=by
  refine ⟨by omega,fun s t hst=>?_⟩;have hMposR:(0:ℝ) < M:=cast_pos.mpr hMpos
  have h2 : |(s : ℝ) - (t : ℝ)| ≤ 1 / (2*(M : ℝ)):=by simpa [Nat.cast_mul] using hst
  have h2eq : 2*(1 / (2*(M : ℝ)))=1 / (M : ℝ):=by field_simp [hMposR.ne']
  have hcross:∀ a b:I,(a:ℝ) ≤ 1 / 2->¬ (b:ℝ) ≤ 1 / 2 ->
   |(a:ℝ) - (b:ℝ)| ≤ 1 / (2*(M:ℝ)) ->
   ‖((p.trans q) a).val - ((p.trans q) b).val‖ < 1 / 2:=by
   intro a b ha hb hab;rw [trans_apply,dif_pos ha,trans_apply,dif_neg hb]
   have hba:(b:ℝ) - (a:ℝ) ≤ 1 / (2*(M:ℝ)):=by have:=(abs_le.mp hab).1;linarith
   have da:|2*(a:ℝ) - (1:ℝ)| ≤ 1 / (M:ℝ):=by rw [abs_of_nonpos (by linarith)];linarith
   have db:|(0:ℝ) - (2*(b:ℝ) - 1)| ≤ 1 / (M:ℝ):=by rw [abs_of_nonpos (by linarith)];linarith
   set pa : I:=⟨2*(a : ℝ),by constructor <;> linarith [a.2.1]⟩;set pb : I:=⟨2*(b : ℝ) - 1,by constructor <;> linarith [b.2.2]⟩;have hp1:‖(p pa).val - (p 1).val‖ < 1 / 4:=hMp' pa 1 da;have hq0:‖(q 0).val - (q pb).val‖ < 1 / 4:=hMq' 0 pb db
   have hmid : (p 1).val=(q 0).val:=by rw [p.target,q.source]
   calc ‖(p pa).val - (q pb).val‖
         =‖((p pa).val - (p 1).val)+((q 0).val - (q pb).val)‖:=by rw [hmid];ring_nf
    _ ≤ ‖(p pa).val - (p 1).val‖+‖(q 0).val - (q pb).val‖:=norm_add_le _ _
    _ < 1 / 2:=by linarith
  by_cases hs:(s:ℝ) ≤ 1 / 2
  · by_cases ht:(t:ℝ) ≤ 1 / 2
    · change ‖((p.trans q) s).val - ((p.trans q) t).val‖ < 1 / 2;rw [trans_apply,dif_pos hs,trans_apply,dif_pos ht]
      have hst':|2*(s:ℝ) - 2*(t:ℝ)| ≤ 1 / (M:ℝ):=by rw [←mul_sub,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)];linarith
      have hlt:=hMp' ⟨2*(s : ℝ),by constructor <;> linarith [s.2.1]⟩
       ⟨2*(t : ℝ),by constructor <;> linarith [t.2.1]⟩ hst'
      linarith
    · exact hcross s t hs ht h2
  · by_cases ht:(t:ℝ) ≤ 1 / 2
    · change ‖((p.trans q) s).val - ((p.trans q) t).val‖ < 1 / 2;rw [norm_sub_rev];exact hcross t s ht hs (by rwa [abs_sub_comm])
    · change ‖((p.trans q) s).val - ((p.trans q) t).val‖ < 1 / 2;rw [trans_apply,dif_neg hs,trans_apply,dif_neg ht]
      have hst':|(2*(s:ℝ) - 1) - (2*(t:ℝ) - 1)| ≤ 1 / (M:ℝ):=by
       have : (2*(s : ℝ) - 1) - (2*(t : ℝ) - 1)=2*((s : ℝ) - (t : ℝ)):=by ring
       rw [this,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)];linarith
      have hlt:=hMq' ⟨2*(s : ℝ) - 1,by constructor <;> linarith [s.2.2]⟩
       ⟨2*(t : ℝ) - 1,by constructor <;> linarith [t.2.2]⟩ hst'
      linarith
 apply p31;rw [p27 hMpq,Int.cast_add,add_mul,←p30 p,←p30 q,p27 hMp_good,p27 hMq_good]
 unfold p18
 have hsplit:∀ f:ℕ->ℝ,∑ i∈Finset.range (2*M),f i =(∑ i∈Finset.range M,f i)+∑ i∈Finset.range M,f (M+i):=by intro f;rw [two_mul,Finset.sum_range_add]
 rw [hsplit];congr 1
 · apply sum_congr rfl;intro i hi;have hi':i < M:=Finset.mem_range.mp hi
   have hpt:∀ k ≤ M,(p.trans q) (p14 (2*M) k)=p (p14 M k):=by
    intro k hk
    have hkle:(p14 (2*M) k:ℝ) ≤ 1 / 2:=by
     rw [p15 (by omega : 0 < 2*M) (by omega)]
     push_cast
     have hMposR:(0:ℝ) < M:=cast_pos.mpr hMpos;rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)];have:(k:ℝ) ≤ M:=Nat.cast_le.mpr hk;linarith
    rw [trans_apply,dif_pos hkle]
    have hsub : (⟨2*(p14 (2*M) k : ℝ),by constructor <;> linarith [(p14 (2*M) k).2.1]⟩ : I) =p14 M k:=by
     ext;change 2*(p14 (2*M) k:ℝ)=(p14 M k:ℝ);rw [p15 (by omega : 0 < 2*M) (by omega),p15 hMpos hk]
     push_cast;ring
    exact congrArg p hsub
   change ang (((p.trans q) (p14 (2*M) (i+1))).val / ((p.trans q) (p14 (2*M) i)).val) =ang ((p (p14 M (i+1))).val / (p (p14 M i)).val);rw [hpt (i+1) hi',hpt i hi'.le]
 · apply sum_congr rfl;intro i hi;have hi':i < M:=Finset.mem_range.mp hi
   have hpt:∀ k ≤ M,(p.trans q) (p14 (2*M) (M+k))=q (p14 M k):=by
    intro k hk
    by_cases hk0:k=0
    · subst hk0
      have hval:(p14 (2*M) M:ℝ)=1 / 2:=by
       rw [p15 (by omega : 0 < 2*M) (by omega)];push_cast;have hMposR:(M:ℝ)≠0:=cast_ne_zero.mpr hMpos.ne'
       field_simp [hMposR]
      rw [Nat.add_zero,trans_apply,dif_pos hval.le]
      have h1:(⟨2*(p14 (2*M) M:ℝ),by
       constructor <;> linarith [(p14 (2*M) M).2.1]⟩:I)=1:=by
       ext;change 2*(p14 (2*M) M:ℝ)=1;rw [hval];ring
      rw [congrArg p h1,p.target,p16,q.source]
    · have hgt:¬ (p14 (2*M) (M+k):ℝ) ≤ 1 / 2:=by
       rw [p15 (by omega : 0 < 2*M) (by omega)];push_cast;push Not;have hMposR:(0:ℝ) < M:=cast_pos.mpr hMpos;have hkpos:(0:ℝ) < k:=cast_pos.mpr (Nat.pos_of_ne_zero hk0);rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by positivity)];linarith
      rw [trans_apply,dif_neg hgt]
      have hsub:(⟨2*(p14 (2*M) (M+k):ℝ) - 1,by
       constructor <;> linarith [(p14 (2*M) (M+k)).2.2]⟩:I)=p14 M k:=by
       ext;change 2*(p14 (2*M) (M+k):ℝ) - 1=(p14 M k:ℝ);rw [p15 (by omega : 0 < 2*M) (by omega),p15 hMpos hk]
       push_cast
       have hMposR:(M:ℝ)≠0:=cast_ne_zero.mpr hMpos.ne'
       field_simp [hMposR];ring
      exact congrArg q hsub
   change ang (((p.trans q) (p14 (2*M) (M+i+1))).val /
    ((p.trans q) (p14 (2*M) (M+i))).val) =
    ang ((q (p14 M (i+1))).val / (q (p14 M i)).val)
   rw [show M+i+1=M+(i+1) by omega,hpt (i+1) hi',hpt i hi'.le]
private lemma p33 {p q:Path p6 p6} (h:p.Homotopic q):p29 p=p29 q:=by
 obtain ⟨H⟩:=h;have huc:UniformContinuous (fun st:I×I=>(H st).val):=CompactSpace.uniformContinuous_of_continuous (cSV.comp H.continuous);rw [Metric.uniformContinuous_iff] at huc;obtain ⟨δ,hδ,hdist⟩:=huc (1 / 2) (by norm_num);obtain ⟨M0,hM0⟩:=exists_nat_gt (1 / δ);let M:=M0+1;have hMpos:0 < M:=Nat.succ_pos M0
 have hMsmall:1 / (M:ℝ) < δ:=by
  have hMposR:(0:ℝ) < M:=cast_pos.mpr hMpos;rw [div_lt_iff₀ hMposR]
  have : 1 / δ < (M : ℝ):=by simp only [M];push_cast;linarith
  have hmul:=(div_lt_iff₀ hδ).mp this;linarith
 let slice:I->Path p6 p6:=fun s=>{
  toFun:=fun t=>H (s,t)
  continuous_toFun:=H.continuous.comp (cCT.prodMk continuous_id)
  source':=(H.prop' s 0 (Or.inl rfl)).trans p.source
  target':=(H.prop' s 1 (Or.inr rfl)).trans p.target
 }
 have hGood:∀ s:I,p19 (slice s).toContinuousMap M:=by
  intro s;refine ⟨hMpos,fun t1 t2 ht=>?_⟩
  have hd:dist (s,t1) (s,t2) < δ:=by rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg,Subtype.dist_eq,Real.dist_eq];exact lt_of_le_of_lt ht hMsmall
  rw [←dist_eq_norm];exact hdist hd
 have hcont_ang:Continuous (fun s:I=>p26 (slice s)):=by
  have heq:(fun s:I=>p26 (slice s)) =fun s:I=>∑ i∈Finset.range M,ang ((H (s,p14 M (i+1))).val / (H (s,p14 M i)).val):=by funext s;rw [p27 (hGood s)];rfl
  rw [heq];apply continuous_finsetSum;intro i hi;have hi':i < M:=Finset.mem_range.mp hi
  have hre_pos:∀ s:I,0 < ((H (s,p14 M (i+1))).val / (H (s,p14 M i)).val).re:=by
   intro s;set p1:=p14 M (i+1);set p0:=p14 M i
   have hn:‖(H (s,p1)).val / (H (s,p0)).val‖=1:=by rw [norm_div,(H _).2,(H _).2,div_one]
   have hd:|(p1:ℝ) - (p0:ℝ)| ≤ 1 / (M:ℝ):=by rw [p15 hMpos hi',p15 hMpos hi'.le];push_cast;rw [←sub_div,add_sub_cancel_left,abs_of_nonneg (by positivity)]
   have hlt:‖(H (s,p1)).val / (H (s,p0)).val - 1‖ < 1:=by rw [p22 (H (s,p0)).2];have hlt2:‖(H (s,p1)).val - (H (s,p0)).val‖ < 1 / 2:=(hGood s).2 p1 p0 hd;linarith
   linarith [p8 hn hlt]
  have hc1:Continuous (fun s:I=>(H (s,p14 M (i+1))).val):=cSV.comp (H.continuous.comp (continuous_id.prodMk cCT));have hc0:Continuous (fun s:I=>(H (s,p14 M i)).val):=cSV.comp (H.continuous.comp (continuous_id.prodMk cCT))
  have hne0:∀ s:I,(H (s,p14 M i)).val≠0:=by intro s h0;have:=(H (s,p14 M i)).2;simp [h0] at this
  have hdiv:Continuous (fun s:I=>(H (s,p14 M (i+1))).val / (H (s,p14 M i)).val):=hc1.div hc0 hne0
  unfold ang
  exact Real.continuous_arctan.comp
   ((Complex.continuous_im.comp hdiv).div (Complex.continuous_re.comp hdiv)
    (fun s=>(hre_pos s).ne'))
 have hcont_w:Continuous (fun s:I=>(p29 (slice s):ℝ)):=by
  have:(fun s:I=>(p29 (slice s):ℝ)) =fun s:I=>p26 (slice s) / (2*Real.pi):=by
   funext s;rw [p30]
   have hpi : (2*Real.pi : ℝ)≠0:=by positivity
   field_simp [hpi]
  rw [this];exact hcont_ang.div_const _
 have hconst:∀ s:I,p29 (slice s)=p29 (slice 0):=by
  intro s
  have hpre:IsClopen {t:I | p29 (slice t)=p29 (slice 0)}:=by
   have heq:{t:I | p29 (slice t)=p29 (slice 0)} =(fun t:I=>(p29 (slice t):ℝ)) ⁻¹' {(p29 (slice 0):ℝ)}:=by ext t;simp
   have heq_open:{t:I | p29 (slice t)=p29 (slice 0)} =
    (fun t:I=>(p29 (slice t):ℝ)) ⁻¹'
     Set.Ioo ((p29 (slice 0):ℝ) - 1 / 2) ((p29 (slice 0):ℝ)+1 / 2):=by
    ext t;simp only [Set.mem_ofPred_eq,Set.mem_preimage,Set.mem_Ioo];constructor
    · intro h;rw [h];constructor <;> linarith
    · rintro ⟨h1,h2⟩
      have h1':p29 (slice 0) - 1 < p29 (slice t):=by
       have : ((p29 (slice 0) - 1 : ℤ) : ℝ) < (p29 (slice t) : ℝ):=by push_cast;linarith
       exact_mod_cast this
      have h2':p29 (slice t) < p29 (slice 0)+1:=by
       have : (p29 (slice t) : ℝ) < ((p29 (slice 0)+1 : ℤ) : ℝ):=by push_cast;linarith
       exact_mod_cast this
      omega
   exact ⟨by rw [heq];exact isClosed_singleton.preimage hcont_w,
    by rw [heq_open];exact isOpen_Ioo.preimage hcont_w⟩
  have hne:({t:I | p29 (slice t)=p29 (slice 0)}:Set I).Nonempty:=⟨0,rfl⟩;have huniv:{t:I | p29 (slice t)=p29 (slice 0)}=Set.univ:=hpre.eq_univ hne
  have : s∈({t : I | p29 (slice t)=p29 (slice 0)} : Set I):=by rw [huniv];trivial
  exact this
 have hs0:slice 0=p:=Path.ext (funext fun t=>H.map_zero_left t);have hs1:slice 1=q:=Path.ext (funext fun t=>H.map_one_left t);have h10:=hconst 1;rw [hs0,hs1] at h10;exact h10.symm
private def p34:p3 S1 p6 where
 toFun γ:=(p29 γ:ZMod 2)
 map_trans p q:=by rw [p32,Int.cast_add]
 map_homotopic h:=by rw [p33 h]
private def p35 (k:ℤ):Path p6 p6 where
 toFun t:=⟨Complex.exp (((k:ℝ)*(2*Real.pi)*(t:ℝ):ℝ)*Complex.I),Complex.norm_exp_ofReal_mul_I _⟩
 continuous_toFun:=by
  refine Continuous.subtype_mk ?_ _;have ht:Continuous (fun t:I=>(t:ℝ)):=cSV
  fun_prop
 source':=by ext;simp [p6]
 target':=by ext;simp only [Set.Icc.coe_one,mul_one,p6];rw [Complex.exp_eq_one_iff];exact ⟨k,by push_cast;ring⟩
private lemma p36:p29 (p35 1)=1:=by
 have hM:p19 (p35 1).toContinuousMap 16:=by
  refine ⟨by norm_num,fun s t hst=>?_⟩
  change ‖Complex.exp ((((1:ℤ):ℝ)*(2*Real.pi)*(s:ℝ):ℝ)*Complex.I) -
   Complex.exp ((((1:ℤ):ℝ)*(2*Real.pi)*(t:ℝ):ℝ)*Complex.I)‖ < 1 / 2
  have hnorm:‖Complex.exp (((2*Real.pi*(s:ℝ):ℝ):ℂ)*Complex.I) -
   Complex.exp (((2*Real.pi*(t:ℝ):ℝ):ℂ)*Complex.I)‖ ≤
   2*Real.pi*|(s:ℝ) - (t:ℝ)|:=by
   have h1:Complex.exp (((2*Real.pi*(s:ℝ):ℝ):ℂ)*Complex.I) -
    Complex.exp (((2*Real.pi*(t:ℝ):ℝ):ℂ)*Complex.I) =
    Complex.exp (((2*Real.pi*(t:ℝ):ℝ):ℂ)*Complex.I) *(Complex.exp (((2*Real.pi*((s:ℝ) - (t:ℝ)):ℝ):ℂ)*Complex.I) - 1):=by
    rw [mul_sub,mul_one,←Complex.exp_add];congr 1;push_cast;ring
   rw [h1,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
   have h2:∀ x:ℝ,‖Complex.exp ((x:ℂ)*Complex.I) - 1‖ ≤ |x|:=by
    intro x
    have hsq:‖Complex.exp ((x:ℂ)*Complex.I) - 1‖ ^ 2=4*Real.sin (x / 2) ^ 2:=by
     rw [p7 (Complex.norm_exp_ofReal_mul_I x),Complex.exp_ofReal_mul_I_re];have hcos:=Real.cos_two_mul (x / 2);have hsc:=Real.sin_sq_add_cos_sq (x / 2)
     have h2x : 2*(x / 2)=x:=by ring
     rw [h2x] at hcos
     nlinarith
    have hsin:|Real.sin (x / 2)| ≤ |x / 2|:=Real.abs_sin_le_abs
    have hsq_le:Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2:=by
     rw [←sq_abs (Real.sin (x / 2)),←sq_abs (x / 2)]
     nlinarith [abs_nonneg (Real.sin (x / 2)),abs_nonneg (x / 2)]
    have hle_sq:‖Complex.exp ((x:ℂ)*Complex.I) - 1‖ ^ 2 ≤ |x| ^ 2:=by rw [hsq,sq_abs];nlinarith
    nlinarith [norm_nonneg (Complex.exp ((x:ℂ)*Complex.I) - 1),abs_nonneg x]
   have h3:|2*Real.pi*((s:ℝ) - (t:ℝ))|=2*Real.pi*|(s:ℝ) - (t:ℝ)|:=by rw [abs_mul,abs_of_pos (by positivity)]
   linarith [h2 (2*Real.pi*((s:ℝ) - (t:ℝ)))]
  have hpi : Real.pi < 3.2:=lt_trans Real.pi_lt_d2 (by norm_num);simp only [Int.cast_one,one_mul]
  have h16 : |(s : ℝ) - (t : ℝ)| ≤ 1 / 16:=by simpa using hst
  have hle:2*Real.pi*|(s:ℝ) - (t:ℝ)| < 1 / 2:=by nlinarith [abs_nonneg ((s:ℝ) - (t:ℝ)),Real.pi_pos]
  exact lt_of_le_of_lt hnorm hle
 apply p31;rw [p27 hM]
 unfold p18
 have hterm:∀ i∈Finset.range 16,
  ang (((p35 1).toContinuousMap (p14 16 (i+1))).val /
   ((p35 1).toContinuousMap (p14 16 i)).val)=Real.pi / 8:=by
  intro i hi;have hi':i < 16:=Finset.mem_range.mp hi
  change ang (Complex.exp ((((1:ℤ):ℝ)*(2*Real.pi)*(p14 16 (i+1):ℝ):ℝ)*Complex.I) /
   Complex.exp ((((1:ℤ):ℝ)*(2*Real.pi)*(p14 16 i:ℝ):ℝ)*Complex.I))=Real.pi / 8
  rw [←Complex.exp_sub,p15 (by norm_num) hi',p15 (by norm_num) hi'.le]
  have harg':((((1:ℤ):ℝ)*(2*Real.pi)*(((i+1:ℕ):ℝ) / (16:ℕ)):ℝ):ℂ)*Complex.I -
   ((((1:ℤ):ℝ)*(2*Real.pi)*(((i:ℕ):ℝ) / (16:ℕ)):ℝ):ℂ)*Complex.I =
   ((Real.pi / 8:ℝ):ℂ)*Complex.I:=by
   push_cast;ring
  rw [harg'];have hcos:0 < Real.cos (Real.pi / 8):=Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  unfold ang
  rw [Complex.exp_mul_I];simp only [Complex.add_re,Complex.mul_re,Complex.I_re,mul_zero,Complex.I_im,mul_one,sub_zero,Complex.add_im,Complex.mul_im,zero_add,add_zero,Complex.cos_ofReal_re,Complex.cos_ofReal_im,Complex.sin_ofReal_re,Complex.sin_ofReal_im];rw [←Real.tan_eq_sin_div_cos,Real.arctan_tan]
  · linarith [Real.pi_pos]
  · linarith [Real.pi_pos]
 rw [sum_congr rfl hterm,sum_const,Finset.card_range,nsmul_eq_mul]
 push_cast;ring
private lemma p37 (k m:ℤ) :
 ((p35 k).trans (p35 m)).Homotopic (p35 (k+m)):=by
 let θ0:I->ℝ:=fun t=>
  if (t:ℝ) ≤ 1 / 2 then (k:ℝ)*(2*Real.pi)*(2*(t:ℝ))
  else (k:ℝ)*(2*Real.pi)+(m:ℝ)*(2*Real.pi)*(2*(t:ℝ) - 1)
 have hθ0_cont:Continuous θ0:=by
  have hpiece:θ0=fun t:I=>
   (k:ℝ)*(2*Real.pi)*min 1 (2*(t:ℝ)) +
   (m:ℝ)*(2*Real.pi)*max 0 (2*(t:ℝ) - 1):=by
   funext t;dsimp [θ0]
   split_ifs with h
   · rw [min_eq_right (by linarith),max_eq_left (by linarith)];ring
   · rw [min_eq_left (by linarith),max_eq_right (by linarith)];ring
  rw [hpiece];have ht:Continuous (fun t:I=>(t:ℝ)):=cSV
  fun_prop
 refine ⟨{
  toFun:=fun st=>⟨Complex.exp ((((1 - (st.1:ℝ))*θ0 st.2 +(st.1:ℝ)*(((k+m:ℤ):ℝ)*(2*Real.pi)*(st.2:ℝ))):ℝ)*Complex.I),Complex.norm_exp_ofReal_mul_I _⟩
  continuous_toFun:=by
   refine Continuous.subtype_mk ?_ _;have hs:Continuous (fun st:I×I=>(st.1:ℝ)):=cSV.comp continuous_fst;have ht:Continuous (fun st:I×I=>(st.2:ℝ)):=cSV.comp continuous_snd;have hθ:Continuous (fun st:I×I=>θ0 st.2):=hθ0_cont.comp continuous_snd
   fun_prop
  map_zero_left:=fun t=>by
   ext;change Complex.exp _=(((p35 k).trans (p35 m)) t).val;rw [trans_apply];dsimp [p35,θ0];split_ifs with h
   · simp
   · simp only [sub_zero,one_mul,zero_mul,add_zero];rw [Complex.ofReal_add,add_mul,Complex.exp_add]
     have hk1:Complex.exp ((((k:ℝ)*(2*Real.pi):ℝ):ℂ)*Complex.I)=1:=by rw [Complex.exp_eq_one_iff];exact ⟨k,by push_cast;ring⟩
     rw [hk1,one_mul]
  map_one_left:=fun t=>by
   ext;simp [p35]
  prop':=fun s t ht=>by
   rcases ht with rfl | rfl
   · ext;change Complex.exp _=(((p35 k).trans (p35 m)) 0).val;rw [Path.source];simp [θ0,p6]
   · ext;change Complex.exp _=(((p35 k).trans (p35 m)) 1).val;rw [Path.target]
     have hθ1:θ0 1=((k+m:ℤ):ℝ)*(2*Real.pi):=by dsimp [θ0];rw [if_neg (by norm_num)];push_cast;ring
     simp only [hθ1,Set.Icc.coe_one,mul_one,p6]
     have harg:((1 - (s:ℝ))*(((k+m:ℤ):ℝ)*(2*Real.pi)) +(s:ℝ)*(((k+m:ℤ):ℝ)*(2*Real.pi))) =((k+m : ℤ) : ℝ)*(2*Real.pi):=by ring
     rw [harg,Complex.exp_eq_one_iff];exact ⟨k+m,by push_cast;ring⟩
 }⟩
private lemma p38 (γ:Path p6 p6) :
 γ.Homotopic (p35 (p29 γ)):=by
 obtain ⟨M,hM⟩:=p21 γ.toContinuousMap;let cumAng:ℕ->ℝ:=fun m=>∑ j∈Finset.range m,ang ((γ (p14 M (j+1))).val / (γ (p14 M j)).val);have hMposR:(0:ℝ) < M:=cast_pos.mpr hM.1;let seg (t:I):ℕ:=min (M - 1) (Nat.floor ((t:ℝ)*M))
 have hseg_lt:∀ t:I,seg t < M:=fun t=>by
  have:seg t ≤ M - 1:=min_le_left _ _;have hM1:=hM.1;omega
 have hseg_dist:∀ t:I,|(t:ℝ) - (p14 M (seg t):ℝ)| ≤ 1 / (M:ℝ):=by
  intro t;rw [p15 hM.1 (hseg_lt t).le];have ht0:0 ≤ (t:ℝ)*M:=mul_nonneg t.2.1 hMposR.le
  by_cases h1:(t:ℝ)*M < M
  · have hfl:Nat.floor ((t:ℝ)*M) ≤ M - 1:=by
     have:Nat.floor ((t:ℝ)*M) < M:=(Nat.floor_lt ht0).mpr h1;omega
    have hseg_eq:seg t=Nat.floor ((t:ℝ)*M):=min_eq_right hfl;rw [hseg_eq];have hlo:(Nat.floor ((t:ℝ)*M):ℝ) ≤ (t:ℝ)*M:=Nat.floor_le ht0;have hhi:(t:ℝ)*M < (Nat.floor ((t:ℝ)*M):ℝ)+1:=Nat.lt_floor_add_one _
    have hge:0 ≤ (t:ℝ) - (Nat.floor ((t:ℝ)*M):ℝ) / M:=by rw [sub_nonneg,div_le_iff₀ hMposR];exact hlo
    rw [abs_of_nonneg hge];rw [sub_le_iff_le_add,←add_div,le_div_iff₀ hMposR];linarith
  · have ht1 : (t : ℝ)=1:=le_antisymm t.2.2 (by nlinarith)
    have hfl:M ≤ Nat.floor ((t:ℝ)*M):=by rw [ht1,one_mul,Nat.floor_natCast]
    have hseg_eq : seg t=M - 1:=min_eq_left (by omega);rw [hseg_eq,ht1]
    have hM1:((M - 1:ℕ):ℝ)=(M:ℝ) - 1:=by rw [cast_sub (Nat.one_le_iff_ne_zero.mpr hM.1.ne')];simp
    rw [hM1]
    have : 1 - ((M : ℝ) - 1) / M=1 / M:=by field_simp [hMposR.ne'];ring
    rw [this,abs_of_nonneg (by positivity)]
 let θ:I->ℝ:=fun t=>cumAng (seg t)+ang ((γ t).val / (γ (p14 M (seg t))).val)
 have hθ_agree:∀ (t:I) (k:ℕ),k ≤ M->|(t:ℝ) - (p14 M k:ℝ)| ≤ 1 / (M:ℝ) ->θ t=cumAng k+ang ((γ t).val / (γ (p14 M k)).val):=by
  intro t k hk hdist
  have hstep_adj:∀ m < M,|(t:ℝ) - (p14 M m:ℝ)| ≤ 1 / (M:ℝ) ->
   |(t:ℝ) - (p14 M (m+1):ℝ)| ≤ 1 / (M:ℝ) ->
   cumAng m+ang ((γ t).val / (γ (p14 M m)).val) =
   cumAng (m+1)+ang ((γ t).val / (γ (p14 M (m+1))).val):=by
   intro m hm hd0 hd1;simp only [cumAng,sum_range_succ,add_assoc];congr 1;set p0:=p14 M m;set p1:=p14 M (m+1)
   have hdp:|(p1:ℝ) - (p0:ℝ)| ≤ 1 / (M:ℝ):=by rw [p15 hM.1 hm,p15 hM.1 hm.le];push_cast;rw [←sub_div,add_sub_cancel_left,abs_of_nonneg (by positivity)]
   have hn1 : ‖(γ p1).val / (γ p0).val‖=1:=by rw [norm_div,(γ p1).2,(γ p0).2,div_one]
   have hn2 : ‖(γ t).val / (γ p1).val‖=1:=by rw [norm_div,(γ t).2,(γ p1).2,div_one]
   have ha1:‖(γ p1).val / (γ p0).val - 1‖ < 1 / 2:=by rw [p22 (γ p0).2];exact hM.2 p1 p0 hdp
   have ha2:‖(γ t).val / (γ p1).val - 1‖ < 1 / 2:=by rw [p22 (γ p1).2];exact hM.2 t p1 hd1
   rw [←p11 hn1 hn2 ha1 ha2]
   have hne : (γ p1).val≠0:=by intro h;have:=(γ p1).2;simp [h] at this
   congr 1;field_simp [hne]
  have hdk:|(p14 M (seg t):ℝ) - (p14 M k:ℝ)| ≤ 2 / (M:ℝ):=by
   calc |(p14 M (seg t):ℝ) - (p14 M k:ℝ)|
         =|((p14 M (seg t) : ℝ) - (t : ℝ))+((t : ℝ) - (p14 M k : ℝ))|:=by ring_nf
    _ ≤ |(p14 M (seg t):ℝ) - (t:ℝ)|+|(t:ℝ) - (p14 M k:ℝ)|:=abs_add_le _ _
    _ ≤ 1 / (M : ℝ)+1 / (M : ℝ):=by rw [abs_sub_comm];linarith [hseg_dist t]
    _=2 / (M : ℝ):=by ring
  have ht0:0 ≤ (t:ℝ)*M:=mul_nonneg t.2.1 hMposR.le;have hseg_le:((seg t:ℕ):ℝ) ≤ (t:ℝ)*M:=le_trans (Nat.cast_le.mpr (min_le_right _ _)) (Nat.floor_le ht0)
  have hle_seg1:(t:ℝ)*M ≤ ((seg t:ℕ):ℝ)+1:=by
   by_cases h1:(t:ℝ)*M < M
   · have hfl:Nat.floor ((t:ℝ)*M) ≤ M - 1:=by
      have:Nat.floor ((t:ℝ)*M) < M:=(Nat.floor_lt ht0).mpr h1;omega
     rw [show seg t=Nat.floor ((t:ℝ)*M) from min_eq_right hfl];exact (Nat.lt_floor_add_one _).le
   · have ht1 : (t : ℝ)=1:=le_antisymm t.2.2 (by nlinarith)
     have hseg_eq:seg t=M - 1:=min_eq_left (by
      rw [ht1,one_mul,Nat.floor_natCast];omega)
     have hM1:((M - 1:ℕ):ℝ)=(M:ℝ) - 1:=by rw [cast_sub (Nat.one_le_iff_ne_zero.mpr hM.1.ne')];simp
     rw [hseg_eq,ht1,one_mul,hM1];linarith
  have hk_bound:|(t:ℝ)*M - (k:ℝ)| ≤ 1:=by
   rw [p15 hM.1 hk] at hdist
   have hmul:|(t:ℝ)*M - (k:ℝ)|=M*|(t:ℝ) - (k:ℝ) / M|:=by
    calc |(t:ℝ)*M - (k:ℝ)|=|M*((t:ℝ) - (k:ℝ) / M)|:=by congr 1;field_simp [hMposR.ne']
     _=M*|(t : ℝ) - (k : ℝ) / M|:=by rw [abs_mul,abs_of_pos hMposR]
   rw [hmul]
   calc (M:ℝ)*|(t:ℝ) - (k:ℝ) / M| ≤ M*(1 / M):=
         mul_le_mul_of_nonneg_left hdist hMposR.le
    _=1:=mul_one_div_cancel hMposR.ne'
  have hdiff:seg t=k\/k=seg t+1\/seg t=k+1:=by
   have hb:=abs_le.mp hk_bound
   have h1 : (k : ℝ) ≤ (seg t : ℝ)+2:=by linarith
   have h2 : (seg t : ℝ) ≤ (k : ℝ)+1:=by linarith
   have hk1 : k ≤ seg t+2:=by exact_mod_cast h1
   have hk2 : seg t ≤ k+1:=by exact_mod_cast h2
   by_cases heq2:k=seg t+2
   · exfalso
     have ht_eq:(t:ℝ)*M=(seg t:ℝ)+1:=by
      have : (k : ℝ)=(seg t : ℝ)+2:=by exact_mod_cast heq2
      linarith
     have hlt : seg t+1 < M:=by omega
     have hfl:Nat.floor ((t:ℝ)*M)=seg t+1:=by rw [ht_eq,show (seg t : ℝ)+1=((seg t+1 : ℕ) : ℝ) by push_cast;ring,Nat.floor_natCast]
     have hbad:seg t=seg t+1:=by change min (M - 1) (Nat.floor ((t:ℝ)*M))=seg t+1;rw [hfl];exact min_eq_right (by omega)
     omega
   · omega
  rcases hdiff with rfl | rfl | heq
  · rfl
  · exact hstep_adj (seg t) (hseg_lt t) (hseg_dist t) hdist
  · have hk_lt : k < M:=by have:=hseg_lt t;omega
    have hdist_k1:|(t:ℝ) - (p14 M (k+1):ℝ)| ≤ 1 / (M:ℝ):=by rw [←heq];exact hseg_dist t
    have hsymm:=(hstep_adj k hk_lt hdist hdist_k1).symm;rw [←heq] at hsymm;exact hsymm
 have hθ_cont:Continuous θ:=by
  rw [continuous_iff_continuousAt];intro t;let k:=if (t:ℝ) - (p14 M (seg t):ℝ) ≤ 1 / (2*(M:ℝ)) then seg t else seg t+1
  have hk_le:k ≤ M:=by
   dsimp [k];split_ifs
   · exact (hseg_lt t).le
   · exact hseg_lt t
  have htk:|(t:ℝ) - (p14 M k:ℝ)| ≤ 1 / (2*(M:ℝ)):=by
   have hge0:0 ≤ (t:ℝ) - (p14 M (seg t):ℝ):=by rw [p15 hM.1 (hseg_lt t).le,sub_nonneg,div_le_iff₀ hMposR];exact le_trans (Nat.cast_le.mpr (min_le_right _ _)) (Nat.floor_le (mul_nonneg t.2.1 hMposR.le))
   dsimp [k];split_ifs with h
   · rw [abs_of_nonneg hge0];exact h
   · push Not at h;rw [p15 hM.1 (hseg_lt t)];rw [p15 hM.1 (hseg_lt t).le] at h hge0;have hd:=hseg_dist t;rw [p15 hM.1 (hseg_lt t).le,abs_of_nonneg hge0] at hd
     push_cast
     have hle0:(t:ℝ) - ((seg t:ℝ)+1) / M ≤ 0:=by rw [add_div];linarith
     rw [abs_of_nonpos hle0,add_div]
     have : 1 / (M : ℝ) - 1 / (2*(M : ℝ))=1 / (2*(M : ℝ)):=by field_simp [hMposR.ne'];ring
     linarith
  have hopen:Metric.ball t (1 / (2*(M:ℝ)))∈𝓝 t:=Metric.ball_mem_nhds t (by positivity)
  have heq_ev:θ =ᶠ[𝓝 t] fun s:I=>cumAng k+ang ((γ s).val / (γ (p14 M k)).val):=by
   filter_upwards [hopen] with s hs
   have hst:|(s:ℝ) - (t:ℝ)| < 1 / (2*(M:ℝ)):=by simpa [Metric.mem_ball,Subtype.dist_eq,Real.dist_eq] using hs
   have hsk:|(s:ℝ) - (p14 M k:ℝ)| ≤ 1 / (M:ℝ):=by
    calc |(s:ℝ) - (p14 M k:ℝ)|
          =|((s : ℝ) - (t : ℝ))+((t : ℝ) - (p14 M k : ℝ))|:=by ring_nf
     _ ≤ |(s:ℝ) - (t:ℝ)|+|(t:ℝ) - (p14 M k:ℝ)|:=abs_add_le _ _
     _ ≤ 1 / (2*(M : ℝ))+1 / (2*(M : ℝ)):=by linarith
     _=1 / (M : ℝ):=by field_simp [hMposR.ne'];ring
   exact hθ_agree s k hk_le hsk
  rw [continuousAt_congr heq_ev]
  have hre_pos:0 < ((γ t).val / (γ (p14 M k)).val).re:=by
   have hn : ‖(γ t).val / (γ (p14 M k)).val‖=1:=by rw [norm_div,(γ t).2,(γ _).2,div_one]
   have hlt:‖(γ t).val / (γ (p14 M k)).val - 1‖ < 1:=by
    rw [p22 (γ _).2]
    have htk1:|(t:ℝ) - (p14 M k:ℝ)| ≤ 1 / (M:ℝ):=by
     have:1 / (2*(M:ℝ)) ≤ 1 / (M:ℝ):=by apply one_div_le_one_div_of_le hMposR;linarith
     exact le_trans htk this
    have hlt2:‖(γ t).val - (γ (p14 M k)).val‖ < 1 / 2:=hM.2 t (p14 M k) htk1;linarith
   linarith [p8 hn hlt]
  have hdiv_cont:Continuous (fun s:I=>(γ s).val / (γ (p14 M k)).val):=(cSV.comp γ.continuous).div_const _;refine continuousAt_const.add ?_
  unfold ang
  exact (Real.continuous_arctan.continuousAt).comp
   ((Complex.continuous_im.comp hdiv_cont).continuousAt.div
    (Complex.continuous_re.comp hdiv_cont).continuousAt hre_pos.ne')
 have hexp_θ:∀ t:I,Complex.exp ((θ t:ℂ)*Complex.I)=(γ t).val:=by
  intro t
  have hcum:Complex.exp ((cumAng (seg t):ℂ)*Complex.I)=(γ (p14 M (seg t))).val:=by
   suffices ∀ m ≤ M,Complex.exp ((cumAng m:ℂ)*Complex.I)=(γ (p14 M m)).val by
    exact this (seg t) (hseg_lt t).le
   intro m hm
   induction m with
   | zero=>simp only [cumAng,range_zero,sum_empty,Complex.ofReal_zero,zero_mul,Complex.exp_zero,p16];rw [γ.source];rfl
   | succ m ih=>
    simp only [cumAng,sum_range_succ,Complex.ofReal_add,add_mul,Complex.exp_add];rw [ih (le_of_succ_le hm)];set p0:=p14 M m;set p1:=p14 M (m+1)
    have hn : ‖(γ p1).val / (γ p0).val‖=1:=by rw [norm_div,(γ p1).2,(γ p0).2,div_one]
    have hd:|(p1:ℝ) - (p0:ℝ)| ≤ 1 / (M:ℝ):=by rw [p15 hM.1 hm,p15 hM.1 (le_of_succ_le hm)];push_cast;rw [←sub_div,add_sub_cancel_left,abs_of_nonneg (by positivity)]
    have hlt:‖(γ p1).val / (γ p0).val - 1‖ < 1:=by rw [p22 (γ p0).2];have hlt2:‖(γ p1).val - (γ p0).val‖ < 1 / 2:=hM.2 p1 p0 hd;linarith
    rw [p9 hn (by linarith [p8 hn hlt])]
    have hne : (γ p0).val≠0:=by intro h;have:=(γ p0).2;simp [h] at this
    field_simp [hne]
  dsimp [θ];rw [Complex.ofReal_add,add_mul,Complex.exp_add,hcum];set p0:=p14 M (seg t)
  have hn : ‖(γ t).val / (γ p0).val‖=1:=by rw [norm_div,(γ t).2,(γ p0).2,div_one]
  have hlt:‖(γ t).val / (γ p0).val - 1‖ < 1:=by rw [p22 (γ p0).2];have hlt2:‖(γ t).val - (γ p0).val‖ < 1 / 2:=hM.2 t p0 (hseg_dist t);linarith
  rw [p9 hn (by linarith [p8 hn hlt])]
  have hne : (γ p0).val≠0:=by intro h;have:=(γ p0).2;simp [h] at this
  field_simp [hne]
 have hθ0:θ 0=0:=by have h0:=hθ_agree 0 0 (Nat.zero_le M) (by simp [p16]);rw [h0,p16,p13 (γ 0).2];simp [cumAng]
 have hθ1:θ 1=(p29 γ:ℝ)*(2*Real.pi):=by have h1:=hθ_agree 1 M le_rfl (by simp [p17 hM.1]);rw [h1,p17 hM.1,p13 (γ 1).2,add_zero];exact (p27 hM).symm.trans (p30 γ)
 refine ⟨{
  toFun:=fun st=>⟨Complex.exp ((((1 - (st.1:ℝ))*θ st.2 +(st.1:ℝ)*((p29 γ:ℝ)*(2*Real.pi)*(st.2:ℝ))):ℝ)*Complex.I),Complex.norm_exp_ofReal_mul_I _⟩
  continuous_toFun:=by
   refine Continuous.subtype_mk ?_ _;have hs:Continuous (fun st:I×I=>(st.1:ℝ)):=cSV.comp continuous_fst;have ht:Continuous (fun st:I×I=>(st.2:ℝ)):=cSV.comp continuous_snd;have hθc:Continuous (fun st:I×I=>θ st.2):=hθ_cont.comp continuous_snd
   fun_prop
  map_zero_left:=fun t=>by ext;simp [hexp_θ t]
  map_one_left:=fun t=>by ext;simp [p35]
  prop':=fun s t ht=>by
   rcases ht with rfl | rfl
   · ext;change Complex.exp _=(γ 0).val;rw [γ.source];simp [hθ0,p6]
   · ext;change Complex.exp _=(γ 1).val;rw [γ.target];simp only [hθ1,Set.Icc.coe_one,mul_one,p6]
     have harg:(1 - (s:ℝ))*((p29 γ:ℝ)*(2*Real.pi)) +(s : ℝ)*((p29 γ : ℝ)*(2*Real.pi))=(p29 γ : ℝ)*(2*Real.pi):=by ring
     rw [harg,Complex.exp_eq_one_iff];exact ⟨p29 γ,by push_cast;ring⟩
 }⟩
private lemma p39 (χ:p3 S1 p6) (k:ℤ) :
 χ (p35 k)=(k:ZMod 2)*χ (p35 1):=by
 have h0:χ (p35 0)=0:=by have heq:p35 0=Path.refl p6:=Path.ext (funext fun t=>by ext;change Complex.exp _=1;simp);rw [heq,χ.m0]
 have hadd:∀ a b:ℤ,χ (p35 (a+b))=χ (p35 a)+χ (p35 b):=by intro a b;rw [←χ.map_homotopic (p37 a b),χ.map_trans]
 have hneg:∀ a:ℤ,χ (p35 (-a))=χ (p35 a):=by
  intro a;have:=hadd a (-a);rw [add_neg_cancel,h0] at this
  calc χ (p35 (-a))=0+χ (p35 (-a)):=(zero_add _).symm
   _=(χ (p35 a)+χ (p35 a))+χ (p35 (-a)):=by rw [CharTwo.add_self_eq_zero]
   _=χ (p35 a)+(χ (p35 a)+χ (p35 (-a))):=add_assoc _ _ _
   _=χ (p35 a)+0:=by rw [←this]
   _=χ (p35 a):=add_zero _
 have hnat:∀ n:ℕ,χ (p35 n)=(n:ZMod 2)*χ (p35 1):=by
  intro n
  induction n with
  | zero=>simp [h0]
  | succ n ih=>rw [Nat.cast_succ,hadd n 1,ih,Nat.cast_succ];ring
 cases k with
 | ofNat n=>simpa using hnat n
 | negSucc n=>have heq:Int.negSucc n=-((n+1:ℕ):ℤ):=rfl;rw [heq,hneg,hnat (n+1)];have hneg2:(-(((n+1:ℕ):ℤ):ZMod 2))=(((n+1:ℕ):ℤ):ZMod 2):=CharTwo.neg_eq _;rw [Int.cast_neg,hneg2];simp
private def p40:p3 S1 p6 ≃ ZMod 2 where
 toFun χ:=χ (p35 1)
 invFun b:=if b=0 then {
  toFun:=fun _=>0
  map_trans:=fun _ _=>by simp
  map_homotopic:=fun _=>rfl
  } else p34
 left_inv χ:=by
  apply p3.ext;intro γ;rw [χ.map_homotopic (p38 γ),p39]
  have hb:χ (p35 1)=0\/χ (p35 1)=1:=by
   have : ∀ x : ZMod 2,x=0\/x=1:=by decide
   exact this _
  rcases hb with h0 | h1
  · dsimp only;rw [if_pos h0,h0,mul_zero]
  · dsimp only;rw [if_neg (by rw [h1];decide),h1,mul_one];rfl
 right_inv b:=by
  have hb:b=0\/b=1:=by
   have : ∀ x : ZMod 2,x=0\/x=1:=by decide
   exact this b
  rcases hb with rfl | rfl
  · simp
  · simp [p34,p36]
private lemma p41:Finite (p3 S1 p6)/\Nat.card (p3 S1 p6)=2:=by have hfin:Finite (p3 S1 p6):=Finite.of_equiv (ZMod 2) p40.symm;refine ⟨hfin,?_⟩;rw [card_congr p40,Nat.card_zmod]
private abbrev p42 (ε:ℝ):Type:=
 {x:EuclideanSpace ℝ (Fin 2) // x∈ball 0 ε/\x≠0}
private lemma p43 {ε:ℝ} (hε:0 < ε) (x0:p42 ε) :
 Finite (p3 (p42 ε) x0)/\Nat.card (p3 (p42 ε) x0)=2:=by
 let toS1:C(p42 ε,S1):={
  toFun:=fun x=>
   ⟨((x.1 0:ℂ)+(x.1 1:ℂ)*Complex.I) / (‖x.1‖:ℂ),by
    have hnx:‖x.1‖≠0:=norm_ne_zero_iff.mpr x.2.2
    have hnorm:‖(x.1 0:ℂ)+(x.1 1:ℂ)*Complex.I‖=‖x.1‖:=by
     have h1:‖(x.1 0:ℂ)+(x.1 1:ℂ)*Complex.I‖ ^ 2=(x.1 0) ^ 2+(x.1 1) ^ 2:=by rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply];simp [pow_two]
     have h2:‖x.1‖ ^ 2=(x.1 0) ^ 2+(x.1 1) ^ 2:=by rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two];simp [Real.norm_eq_abs]
     have hnn1:0 ≤ ‖(x.1 0:ℂ)+(x.1 1:ℂ)*Complex.I‖:=norm_nonneg _;have hnn2:0 ≤ ‖x.1‖:=norm_nonneg _
     nlinarith
    rw [norm_div,hnorm,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),div_self hnx]⟩
  continuous_toFun:=by
   refine Continuous.subtype_mk ?_ _;have h0:Continuous (fun x:p42 ε=>x.1 0):=(EuclideanSpace.proj 0).continuous.comp cSV;have h1:Continuous (fun x:p42 ε=>x.1 1):=(EuclideanSpace.proj 1).continuous.comp cSV;have hn:Continuous (fun x:p42 ε=>(‖x.1‖:ℂ)):=Complex.continuous_ofReal.comp (continuous_norm.comp cSV);have hne:∀ x:p42 ε,(‖x.1‖:ℂ)≠0:=fun x=>Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr x.2.2)
   exact ((Complex.continuous_ofReal.comp h0).add
    ((Complex.continuous_ofReal.comp h1).mul cCT)).div hn hne
 }
 let fromS1:C(S1,p42 ε):={
  toFun:=fun z=>
   ⟨(ε / 2) • WithLp.toLp 2 ![z.1.re,z.1.im],by
    have hnorm_v:‖WithLp.toLp 2 ![z.1.re,z.1.im]‖=1:=by
     have hsq:‖WithLp.toLp 2 ![z.1.re,z.1.im]‖ ^ 2=1:=by rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two];simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Real.norm_eq_abs,sq_abs];have:=Complex.normSq_eq_norm_sq z.1;rw [z.2,Complex.normSq_apply] at this;nlinarith
     nlinarith [norm_nonneg (WithLp.toLp 2 ![z.1.re,z.1.im])]
    have hnorm_smul:‖(ε / 2) • WithLp.toLp 2 ![z.1.re,z.1.im]‖=ε / 2:=by rw [norm_smul,Real.norm_of_nonneg (by linarith),hnorm_v,mul_one]
    refine ⟨?_,?_⟩
    · rw [mem_ball_zero_iff,hnorm_smul];linarith
    · intro h0;rw [h0,norm_zero] at hnorm_smul;linarith⟩
  continuous_toFun:=by
   refine Continuous.subtype_mk ?_ _;have hre:Continuous (fun z:S1=>z.1.re):=Complex.continuous_re.comp cSV;have him:Continuous (fun z:S1=>z.1.im):=Complex.continuous_im.comp cSV
   have hv:Continuous (fun z:S1=>WithLp.toLp 2 ![z.1.re,z.1.im]):=
    (PiLp.continuous_toLp 2 (fun _:Fin 2=>ℝ)).comp
     (continuous_pi fun i=>by fin_cases i <;> simpa)
   exact (cCT:Continuous fun _:S1=>(ε / 2:ℝ)).smul hv
 }
 have hright:∀ z:S1,toS1 (fromS1 z)=z:=by
  intro z;ext
  have hnorm_v:‖WithLp.toLp 2 ![z.1.re,z.1.im]‖=1:=by
   have hsq:‖WithLp.toLp 2 ![z.1.re,z.1.im]‖ ^ 2=1:=by rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two];simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Real.norm_eq_abs,sq_abs];have:=Complex.normSq_eq_norm_sq z.1;rw [z.2,Complex.normSq_apply] at this;nlinarith
   nlinarith [norm_nonneg (WithLp.toLp 2 ![z.1.re,z.1.im])]
  have hnorm_smul:‖(ε / 2) • WithLp.toLp 2 ![z.1.re,z.1.im]‖=ε / 2:=by rw [norm_smul,Real.norm_of_nonneg (by linarith),hnorm_v,mul_one]
  change (((ε / 2*z.1.re:ℝ):ℂ)+((ε / 2*z.1.im:ℝ):ℂ)*Complex.I) /
   ((‖(ε / 2) • WithLp.toLp 2 ![z.1.re,z.1.im]‖:ℝ):ℂ)=z.1
  rw [hnorm_smul]
  have hε2 : (ε / 2 : ℝ)≠0:=by linarith
  apply Complex.ext
  · rw [Complex.div_ofReal_re];simp [mul_div_cancel_left₀ _ hε2]
  · rw [Complex.div_ofReal_im];simp [mul_div_cancel_left₀ _ hε2]
 have hleft_eq:∀ x:p42 ε,(fromS1 (toS1 x)).1=(ε / (2*‖x.1‖)) • x.1:=by
  intro x;ext i;have hnx:(‖x.1‖:ℝ)≠0:=norm_ne_zero_iff.mpr x.2.2;fin_cases i
  · change (ε / 2)*(((x.1 0:ℂ)+(x.1 1:ℂ)*Complex.I) / (‖x.1‖:ℂ)).re=(ε / (2*‖x.1‖))*x.1 0;rw [Complex.div_ofReal_re];simp;ring
  · change (ε / 2)*(((x.1 0:ℂ)+(x.1 1:ℂ)*Complex.I) / (‖x.1‖:ℂ)).im=(ε / (2*‖x.1‖))*x.1 1;rw [Complex.div_ofReal_im];simp;ring
 let H:C(I×p42 ε,p42 ε):={
  toFun:=fun ⟨s,x⟩=>
   ⟨((1 - (s:ℝ))*(ε / (2*‖x.1‖))+(s:ℝ)) • x.1,by
    have hnx_pos:0 < ‖x.1‖:=norm_pos_iff.mpr x.2.2;have hnx_lt:‖x.1‖ < ε:=mem_ball_zero_iff.mp x.2.1
    have hc_pos:0 < (1 - (s:ℝ))*(ε / (2*‖x.1‖))+(s:ℝ):=by
     have hs0:(0:ℝ) ≤ s:=s.2.1;have hs1:(s:ℝ) ≤ 1:=s.2.2
     have h1 : 0 < ε / (2*‖x.1‖):=by positivity
     by_cases hsz:(s:ℝ)=0
     · rw [hsz];linarith
     · have:0 < (s:ℝ):=lt_of_le_of_ne hs0 (Ne.symm hsz)
       nlinarith
    have hnorm:‖((1 - (s:ℝ))*(ε / (2*‖x.1‖))+(s:ℝ)) • x.1‖ =(1 - (s:ℝ))*(ε / 2)+(s:ℝ)*‖x.1‖:=by
     rw [norm_smul,Real.norm_of_nonneg hc_pos.le,add_mul,mul_assoc]
     have : ε / (2*‖x.1‖)*‖x.1‖=ε / 2:=by field_simp [hnx_pos.ne']
     rw [this]
    refine ⟨?_,?_⟩
    · rw [mem_ball_zero_iff,hnorm];have hs0:(0:ℝ) ≤ s:=s.2.1;have hs1:(s:ℝ) ≤ 1:=s.2.2
      nlinarith
    · intro h0;rw [h0,norm_zero] at hnorm;have hs0:(0:ℝ) ≤ s:=s.2.1;have hs1:(s:ℝ) ≤ 1:=s.2.2
      nlinarith⟩
  continuous_toFun:=by
   refine Continuous.subtype_mk ?_ _;have hs:Continuous (fun sx:I×p42 ε=>(sx.1:ℝ)):=cSV.comp continuous_fst;have hx:Continuous (fun sx:I×p42 ε=>sx.2.1):=cSV.comp continuous_snd;have hn:Continuous (fun sx:I×p42 ε=>‖sx.2.1‖):=continuous_norm.comp hx;have hne:∀ sx:I×p42 ε,2*‖sx.2.1‖≠0:=fun sx=>mul_ne_zero two_ne_zero (norm_ne_zero_iff.mpr sx.2.2.2)
   have hcoeff:Continuous (fun sx:I×p42 ε=>
    (1 - (sx.1:ℝ))*(ε / (2*‖sx.2.1‖))+(sx.1:ℝ)):=
    ((cCT.sub hs).mul (cCT.div (cCT.mul hn) hne)).add hs
   exact hcoeff.smul hx
 }
 have hS1_card_any:∀ z:S1,Finite (p3 S1 z)/\Nat.card (p3 S1 z)=2:=by
  intro z
  let α:Path p6 z:={
   toFun:=fun t=>⟨Complex.exp (((Complex.arg z.1:ℝ)*(t:ℝ):ℝ)*Complex.I),Complex.norm_exp_ofReal_mul_I _⟩
   continuous_toFun:=by
    refine Continuous.subtype_mk ?_ _;have ht:Continuous (fun t:I=>(t:ℝ)):=cSV
    fun_prop
   source':=by ext;simp [p6]
   target':=by ext;simp only [Set.Icc.coe_one,mul_one];have:=Complex.norm_mul_exp_arg_mul_I z.1;simpa [z.2] using this
  }
  have heq:=p3.m4 α;have:Finite (p3 S1 p6):=p41.1;exact ⟨Finite.of_equiv _ heq,by rw [←card_congr heq];exact p41.2⟩
 have:Finite (p3 S1 (toS1 x0)):=(hS1_card_any (toS1 x0)).1;let y0:p42 ε:=fromS1 (toS1 x0)
 let β:Path y0 x0:={
  toFun:=fun s=>H (s,x0)
  continuous_toFun:=H.continuous.comp (continuous_id.prodMk cCT)
  source':=by ext;simp [H,y0,hleft_eq x0]
  target':=by ext;simp [H]
 }
 have hle_to:Finite (p3 (p42 ε) y0) /\Nat.card (p3 (p42 ε) y0) ≤ Nat.card (p3 S1 (toS1 x0)):=by
  refine p3.m6 toS1 fromS1 (hright (toS1 x0)) rfl H ?_ ?_
  · intro x;ext;simp [H,hleft_eq x]
  · intro x;ext;simp [H]
 have:Finite (p3 (p42 ε) y0):=hle_to.1;let Hid:C(I×S1,S1):=⟨fun p=>p.2,continuous_snd⟩
 have hle_from:Finite (p3 S1 (toS1 x0)) /\Nat.card (p3 S1 (toS1 x0)) ≤ Nat.card (p3 (p42 ε) y0):=by
  refine p3.m6 fromS1 toS1 rfl (hright (toS1 x0)) Hid ?_ ?_
  · intro z;exact (hright z).symm
  · intro z;rfl
 have hcard_y0:Nat.card (p3 (p42 ε) y0)=2:=by have h2:=(hS1_card_any (toS1 x0)).2;omega
 have heq_base:=p3.m4 β;exact ⟨Finite.of_equiv _ heq_base,by rw [←card_congr heq_base,hcard_y0]⟩
section SimplicialZ2Char
private def p44 {v:ℕ} {K:Faces v} (hK:SC K) (i:Fin v):RK K:=
 ⟨Pi.single i 1,by
  refine ⟨fun j=>?_,by simp,{i},hK.2.2 i,fun j hj=>?_⟩
  · by_cases h:j=i
    · subst h;simp
    · simp [Pi.single_eq_of_ne h]
  · exact Pi.single_eq_of_ne (by simpa using hj) 1⟩
private lemma p45 {v:ℕ} {K:Faces v} (hK:SC K) (i j:Fin v) :
 (p44 hK i).1 j=if j=i then 1 else 0:=by
 change Pi.single (M:=fun _:Fin v=>ℝ) i 1 j=_
 by_cases h:j=i
 · subst h;simp
 · simp [h]
private def p46 {v:ℕ} {K:Faces v} (x:RK K):FV v:=FU.filter (fun i=>0 < x.1 i)
private lemma p47 {v:ℕ} {K:Faces v} (x:RK K) (i:Fin v) :
 i∈p46 x↔0 < x.1 i:=by
 simp [p46]
private lemma p48 {v:ℕ} {K:Faces v} (x:RK K) {i:Fin v}
 (hi:i∉p46 x):x.1 i=0:=by
 have h1 : ¬ 0 < x.1 i:=by simpa [p46] using hi
 linarith [x.2.1 i]
private lemma p49 {v:ℕ} {K:Faces v} (hK:SC K) (x:RK K) :
 p46 x∈K:=by
 obtain ⟨s,hs,hxs⟩:=x.2.2.2;refine hK.2.1 s hs (p46 x) (fun i hi=>?_);by_contra hns;have hpos:0 < x.1 i:=(p47 x i).mp hi;linarith [hxs i hns]
private lemma p50 {v:ℕ} {K:Faces v} (x:RK K):(p46 x).Nonempty:=by
 by_contra h;rw [Finset.not_nonempty_iff_eq_empty] at h
 have hsum:∑ i:Fin v,x.1 i=0:=by apply Finset.sum_eq_zero;intro i _;exact p48 x (by simp [h])
 linarith [x.2.2.1]
private lemma p51 {v:ℕ} {K:Faces v} (hK:SC K) (i:Fin v) :
 p46 (p44 hK i)={i}:=by
 ext j;rw [p47,p45,Finset.mem_singleton];split_ifs with h
 · simp [h]
 · simp [h]
private def p52 {v:ℕ} (K:Faces v) (i:Fin v):Set (RK K):=
 {x | 0 < x.1 i}
private lemma p53 {v:ℕ} (K:Faces v) (i:Fin v):IsOpen (p52 K i):=isOpen_Ioi.preimage ((continuous_apply i).comp cSV)
private lemma p54 {v:ℕ} {K:Faces v} (x:RK K) (i:Fin v) :
 x∈p52 K i↔i∈p46 x:=(p47 x i).symm
private lemma p55 {v:ℕ} {K:Faces v} (hK:SC K) (i j:Fin v) :
 p44 hK i∈p52 K j↔j=i:=by
 rw [p54,p51,Finset.mem_singleton]
private def p56 {v:ℕ} {K:Faces v} (x y:RK K) (hxy:p46 x∪p46 y∈K) (t:I) :
 RK K:=
 ⟨fun i=>(1 - (t:ℝ))*x.1 i+(t:ℝ)*y.1 i,by
  refine ⟨fun i=>add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) (x.2.1 i))
   (mul_nonneg t.2.1 (y.2.1 i)),?_,p46 x∪p46 y,hxy,fun i hi=>?_⟩
  · rw [sum_add_distrib,←mul_sum,←mul_sum,x.2.2.1,y.2.2.1];ring
  · simp only [Finset.mem_union,not_or] at hi;dsimp only
    rw [p48 x hi.1,p48 y hi.2];ring⟩
private def p57 {v:ℕ} {K:Faces v} {x y:RK K} (hxy:p46 x∪p46 y∈K):Path x y where
 toFun:=p56 x y hxy
 continuous_toFun:=by
  refine Continuous.subtype_mk (continuous_pi fun i=>?_) _;have ht:Continuous (fun t:I=>(t:ℝ)):=cSV
  fun_prop
 source':=by ext i;simp [p56]
 target':=by ext i;simp [p56]
private lemma p58 {v:ℕ} {K:Faces v} (x y:RK K) (hxy:p46 x∪p46 y∈K)
 (t:I):p46 (p56 x y hxy t)⊆p46 x∪p46 y:=by
 intro i hi;by_contra hni;have hpos:0 < (p56 x y hxy t).1 i:=(p47 _ i).mp hi;simp only [Finset.mem_union,not_or] at hni
 have hz:(p56 x y hxy t).1 i=0:=by change (1 - (t:ℝ))*x.1 i+(t:ℝ)*y.1 i=0;rw [p48 x hni.1,p48 y hni.2];ring
 linarith
private lemma p59 {v:ℕ} {K:Faces v} {x y:RK K}
 (s:FV v) (hs:s∈K) (p q:Path x y)
 (hp:∀ t:I,p46 (p t)⊆s) (hq:∀ t:I,p46 (q t)⊆s) :
 p.Homotopic q:=by
 refine ⟨{
  toFun:=fun st=>⟨fun i=>(1 - (st.1:ℝ))*(p st.2).1 i+(st.1:ℝ)*(q st.2).1 i,by
   refine ⟨fun i=>add_nonneg (mul_nonneg (sub_nonneg.mpr st.1.2.2) ((p st.2).2.1 i))
    (mul_nonneg st.1.2.1 ((q st.2).2.1 i)),?_,s,hs,fun i hi=>?_⟩
   · rw [sum_add_distrib,←mul_sum,←mul_sum,(p st.2).2.2.1,(q st.2).2.2.1];ring
   · dsimp only
     rw [p48 (p st.2) (fun h=>hi (hp st.2 h)),p48 (q st.2) (fun h=>hi (hq st.2 h))];ring⟩
  continuous_toFun:=by refine Continuous.subtype_mk (continuous_pi fun i=>?_) _;have hs':Continuous (fun st:I×I=>(st.1:ℝ)):=cSV.comp continuous_fst;have hp':Continuous (fun st:I×I=>(p st.2).1 i):=(continuous_apply i).comp (cSV.comp (p.continuous.comp continuous_snd));have hq':Continuous (fun st:I×I=>(q st.2).1 i):=(continuous_apply i).comp (cSV.comp (q.continuous.comp continuous_snd));exact ((cCT.sub hs').mul hp').add (hs'.mul hq')
  map_zero_left:=fun t=>by ext i;simp
  map_one_left:=fun t=>by ext i;simp
  prop':=fun s t ht=>by
   rcases ht with rfl | rfl
   · ext i;change (1 - (s:ℝ))*(p 0).1 i+(s:ℝ)*(q 0).1 i=(p 0).1 i;rw [p.source,q.source];ring
   · ext i;change (1 - (s:ℝ))*(p 1).1 i+(s:ℝ)*(q 1).1 i=(p 1).1 i;rw [p.target,q.target];ring
 }⟩
private lemma p60 {v:ℕ} {K:Faces v} {x y z:RK K}
 (hxyz:p46 x∪p46 y∪p46 z∈K)
 (hxy:p46 x∪p46 y∈K) (hyz:p46 y∪p46 z∈K) (hxz:p46 x∪p46 z∈K) :
 ((p57 hxy).trans (p57 hyz)).Homotopic (p57 hxz):=by
 refine p59 (p46 x∪p46 y∪p46 z) hxyz _ _ ?_ ?_
 · intro t;rw [trans_apply];split_ifs
   · exact (p58 x y hxy _).trans Finset.subset_union_left
   · exact (p58 y z hyz _).trans
      (Finset.union_subset (Finset.subset_union_right.trans Finset.subset_union_left) Finset.subset_union_right)
 · intro t
   exact (p58 x z hxz _).trans
    (Finset.union_subset (Finset.subset_union_left.trans Finset.subset_union_left) Finset.subset_union_right)
private lemma p61 {v:ℕ} {K:Faces v} (hK:SC K)
 (u:Fin v) (hstar:∀ x:RK K,p46 x∪{u}∈K) :
 Finite (p3 (RK K) (p44 hK u)) /\
 Nat.card (p3 (RK K) (p44 hK u))=1:=by
 have hsub:Subsingleton (p3 (RK K) (p44 hK u)):=by
  refine ⟨fun χ₁ χ₂=>p3.ext fun γ=>?_⟩
  have hnull:γ.Homotopic (Path.refl (p44 hK u)):=⟨{
   toFun:=fun st=>
    ⟨fun i=>(1 - (st.1:ℝ))*(γ st.2).1 i+(st.1:ℝ)*(p44 hK u).1 i,by
     refine ⟨fun i=>add_nonneg (mul_nonneg (sub_nonneg.mpr st.1.2.2) ((γ st.2).2.1 i))
      (mul_nonneg st.1.2.1 ((p44 hK u).2.1 i)),?_,p46 (γ st.2)∪{u},hstar (γ st.2),
      fun i hi=>?_⟩
     · rw [sum_add_distrib,←mul_sum,←mul_sum,(γ st.2).2.2.1,(p44 hK u).2.2.1];ring
     · simp only [Finset.mem_union,Finset.mem_singleton,not_or] at hi;dsimp only
       rw [p48 (γ st.2) hi.1,p45,if_neg hi.2];ring⟩
   continuous_toFun:=by refine Continuous.subtype_mk (continuous_pi fun i=>?_) _;have hs:Continuous (fun st:I×I=>(st.1:ℝ)):=cSV.comp continuous_fst;have hγ:Continuous (fun st:I×I=>(γ st.2).1 i):=(continuous_apply i).comp (cSV.comp (γ.continuous.comp continuous_snd));exact ((cCT.sub hs).mul hγ).add (hs.mul cCT)
   map_zero_left:=fun t=>by ext i;simp
   map_one_left:=fun t=>by ext i;simp
   prop':=fun s t ht=>by
    rcases ht with rfl | rfl
    · ext i;change (1 - (s:ℝ))*(γ 0).1 i+(s:ℝ)*(p44 hK u).1 i=(γ 0).1 i;rw [γ.source];ring
    · ext i;change (1 - (s:ℝ))*(γ 1).1 i+(s:ℝ)*(p44 hK u).1 i=(γ 1).1 i;rw [γ.target];ring
  }⟩
  rw [χ₁.map_homotopic hnull,χ₂.map_homotopic hnull,χ₁.m0,χ₂.m0]
 have:Unique (p3 (RK K) (p44 hK u)):=
  {
   default:=⟨fun _=>0,fun _ _=>by simp,fun _=>rfl⟩
   uniq:=fun x=>Subsingleton.elim x _ }
 exact ⟨Finite.of_subsingleton,Nat.card_unique⟩
private lemma p62 {v:ℕ} {K:Faces v} (hK:SC K)
 {u:Fin v} {x y:RK K} (γ:Path x y) (hγ:∀ t:I,γ t∈p52 K u) :
 γ.Homotopic ((p57 (show p46 x∪p46 (p44 hK u)∈K by
  rw [p51,Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr
   ((p54 x u).mp (γ.source▸hγ 0)))];exact p49 hK x)).trans
  (p57 (show p46 (p44 hK u)∪p46 y∈K by
   rw [p51,Finset.union_eq_right.mpr (Finset.singleton_subset_iff.mpr
    ((p54 y u).mp (γ.target▸hγ 1)))];exact p49 hK y))):=by
 have hx_u:p46 x∪p46 (p44 hK u)∈K:=by
  rw [p51,Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr
   ((p54 x u).mp (γ.source▸hγ 0)))];exact p49 hK x
 have hu_y:p46 (p44 hK u)∪p46 y∈K:=by
  rw [p51,Finset.union_eq_right.mpr (Finset.singleton_subset_iff.mpr
   ((p54 y u).mp (γ.target▸hγ 1)))];exact p49 hK y
 let w:I×I->ℝ:=fun ⟨s,t⟩=>(s:ℝ)*min 1 (min (4*(t:ℝ)) (2 - 2*(t:ℝ)));let τ:I->I:=fun t=>⟨min 1 (max 0 (4*(t:ℝ) - 1)),⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩⟩
 have hw_mem:∀ st:I×I,0 ≤ w st/\w st ≤ 1:=by
  rintro ⟨s,t⟩;dsimp [w]
  have hs0:(0:ℝ) ≤ s:=s.2.1;have hs1:(s:ℝ) ≤ 1:=s.2.2;have ht0:(0:ℝ) ≤ t:=t.2.1;have ht1:(t:ℝ) ≤ 1:=t.2.2;have hm0:0 ≤ min 1 (min (4*(t:ℝ)) (2 - 2*(t:ℝ))):=le_min zero_le_one (le_min (by linarith) (by linarith));have hm1:min 1 (min (4*(t:ℝ)) (2 - 2*(t:ℝ))) ≤ 1:=min_le_left _ _;exact ⟨mul_nonneg hs0 hm0,by nlinarith⟩
 have hw_cont:Continuous w:=by
  have hs:Continuous (fun st:I×I=>(st.1:ℝ)):=cSV.comp continuous_fst;have ht:Continuous (fun st:I×I=>(st.2:ℝ)):=cSV.comp continuous_snd
  fun_prop
 have hτ_cont:Continuous τ:=by
  refine Continuous.subtype_mk ?_ _;have ht:Continuous (fun t:I=>(t:ℝ)):=cSV
  fun_prop
 have hH:(((Path.refl x).trans γ).trans (Path.refl y)).Homotopic
  (((p57 hx_u).trans (Path.refl (p44 hK u))).trans (p57 hu_y)):=⟨{
  toFun:=fun st=>
   ⟨fun i=>(1 - w st)*(γ (τ st.2)).1 i+w st*(p44 hK u).1 i,by
    refine ⟨fun i=>add_nonneg (mul_nonneg (sub_nonneg.mpr (hw_mem st).2) ((γ (τ st.2)).2.1 i))
     (mul_nonneg (hw_mem st).1 ((p44 hK u).2.1 i)),?_,p46 (γ (τ st.2)),
     p49 hK (γ (τ st.2)),fun i hi=>?_⟩
    · rw [sum_add_distrib,←mul_sum,←mul_sum,(γ (τ st.2)).2.2.1,(p44 hK u).2.2.1];ring
    · have hu_mem:u∈p46 (γ (τ st.2)):=(p54 _ u).mp (hγ (τ st.2));have hiu:i≠u:=fun h=>hi (h▸hu_mem);dsimp only
      rw [p48 _ hi,p45,if_neg hiu];ring⟩
  continuous_toFun:=by refine Continuous.subtype_mk (continuous_pi fun i=>?_) _;have hγτ:Continuous (fun st:I×I=>(γ (τ st.2)).1 i):=(continuous_apply i).comp (cSV.comp (γ.continuous.comp (hτ_cont.comp continuous_snd)));exact ((cCT.sub hw_cont).mul hγτ).add (hw_cont.mul cCT)
  map_zero_left:=fun t=>by
   ext i;change (1 - w (0,t))*(γ (τ t)).1 i+w (0,t)*(p44 hK u).1 i =((((Path.refl x).trans γ).trans (Path.refl y)) t).1 i
   have hw0 : w (0,t)=0:=by simp [w]
   rw [hw0,sub_zero,one_mul,zero_mul,add_zero,trans_apply]
   by_cases h12:(t:ℝ) ≤ 1 / 2
   · rw [dif_pos h12,trans_apply]
     by_cases h14:(t:ℝ) ≤ 1 / 4
     · rw [dif_pos (by linarith : 2*(t : ℝ) ≤ 1 / 2),Path.refl_apply]
       have hτ0 : τ t=0:=by ext;simp only [τ,Set.Icc.coe_zero];rw [max_eq_left (by linarith)];norm_num
       rw [hτ0,γ.source]
     · rw [dif_neg (by linarith : ¬ 2*(t : ℝ) ≤ 1 / 2)]
       have hτeq : τ t=⟨2*(2*(t : ℝ)) - 1,by constructor <;> linarith⟩:=by ext;simp only [τ];rw [max_eq_right (by linarith),min_eq_right (by linarith)];ring
       rw [hτeq]
   · rw [dif_neg h12,Path.refl_apply]
     have hτ1:τ t=1:=by ext;simp only [τ,Set.Icc.coe_one];rw [max_eq_right (by linarith),min_eq_left (by linarith)]
     rw [hτ1,γ.target]
  map_one_left:=fun t=>by
   ext i;change (1 - w (1,t))*(γ (τ t)).1 i+w (1,t)*(p44 hK u).1 i =((((p57 hx_u).trans (Path.refl (p44 hK u))).trans (p57 hu_y)) t).1 i;rw [trans_apply]
   by_cases h12:(t:ℝ) ≤ 1 / 2
   · rw [dif_pos h12,trans_apply]
     by_cases h14:(t:ℝ) ≤ 1 / 4
     · rw [dif_pos (by linarith : 2*(t : ℝ) ≤ 1 / 2)]
       have hw1:w (1,t)=4*(t:ℝ):=by simp only [w,Set.Icc.coe_one,one_mul];rw [min_eq_right (le_trans (min_le_left _ _) (by linarith)),min_eq_left (by linarith)]
       have hτ0 : τ t=0:=by ext;simp only [τ,Set.Icc.coe_zero];rw [max_eq_left (by linarith)];norm_num
       rw [hw1,hτ0,γ.source];change _=(1 - 2*(2*(t:ℝ)))*x.1 i+(2*(2*(t:ℝ)))*(p44 hK u).1 i;ring
     · rw [dif_neg (by linarith : ¬ 2*(t : ℝ) ≤ 1 / 2),Path.refl_apply]
       have hw1:w (1,t)=1:=by simp only [w,Set.Icc.coe_one,one_mul];exact min_eq_left (le_min (by linarith) (by linarith))
       rw [hw1];ring
   · rw [dif_neg h12]
     have hw1:w (1,t)=2 - 2*(t:ℝ):=by simp only [w,Set.Icc.coe_one,one_mul];rw [min_eq_right (le_trans (min_le_right _ _) (by linarith)),min_eq_right (by linarith)]
     have hτ1:τ t=1:=by ext;simp only [τ,Set.Icc.coe_one];rw [max_eq_right (by linarith),min_eq_left (by linarith)]
     rw [hw1,hτ1,γ.target];change _=(1 - (2*(t:ℝ) - 1))*(p44 hK u).1 i+(2*(t:ℝ) - 1)*y.1 i;ring
  prop':=fun s t ht=>by
   rcases ht with rfl | rfl
   · ext i;change (1 - w (s,0))*(γ (τ 0)).1 i+w (s,0)*(p44 hK u).1 i =((((Path.refl x).trans γ).trans (Path.refl y)) 0).1 i;rw [Path.source]
     have hw0 : w (s,0)=0:=by simp [w]
     have hτ0 : τ 0=0:=by ext;simp [τ]
     rw [hw0,hτ0,γ.source];ring
   · ext i;change (1 - w (s,1))*(γ (τ 1)).1 i+w (s,1)*(p44 hK u).1 i =((((Path.refl x).trans γ).trans (Path.refl y)) 1).1 i;rw [Path.target]
     have hw0 : w (s,1)=0:=by simp [w]
     have hτ1 : τ 1=1:=by ext;simp [τ];norm_num
     rw [hw0,hτ1,γ.target];ring
 }⟩
 have hL:γ.Homotopic (((Path.refl x).trans γ).trans (Path.refl y)):=((Path.Homotopic.refl_trans γ).symm.trans (Path.Homotopic.trans_refl _).symm)
 have hR:(((p57 hx_u).trans (Path.refl (p44 hK u))).trans (p57 hu_y)).Homotopic
  ((p57 hx_u).trans (p57 hu_y)):=
  Path.Homotopic.hcomp (Path.Homotopic.trans_refl _) (Path.Homotopic.refl _)
 exact (hL.trans hH).trans hR
private lemma p63 {X:Type*} [TopologicalSpace X] {x y:X}
 (γ:Path x y) (φ:C(I,I)) (h0:φ 0=0) (h1:φ 1=1) :
 Path.Homotopic
  {
   toFun:=fun t=>γ (φ t)
   continuous_toFun:=γ.continuous.comp φ.continuous
   source':=by simp [h0]
   target':=by simp [h1] } γ:=by
 let ψ:I×I->I:=fun ⟨s,t⟩=>
  ⟨(1 - (s:ℝ))*(φ t:ℝ)+(s:ℝ)*(t:ℝ),by
   have hs0:(0:ℝ) ≤ s:=s.2.1;have hs1:(s:ℝ) ≤ 1:=s.2.2;constructor
   · nlinarith [(φ t).2.1,t.2.1]
   · nlinarith [(φ t).2.2,t.2.2]⟩
 have hψ_cont:Continuous ψ:=by refine Continuous.subtype_mk ?_ _;have hs:Continuous (fun st:I×I=>(st.1:ℝ)):=cSV.comp continuous_fst;have ht:Continuous (fun st:I×I=>(st.2:ℝ)):=cSV.comp continuous_snd;have hφ:Continuous (fun st:I×I=>(φ st.2:ℝ)):=cSV.comp (φ.continuous.comp continuous_snd);exact ((cCT.sub hs).mul hφ).add (hs.mul ht)
 exact ⟨{
  toFun:=fun st=>γ (ψ st)
  continuous_toFun:=γ.continuous.comp hψ_cont
  map_zero_left:=fun t=>congrArg γ (Subtype.ext (by simp [ψ]))
  map_one_left:=fun t=>congrArg γ (Subtype.ext (by simp [ψ]))
  prop':=fun s t ht=>by
   rcases ht with rfl | rfl
   · have : ψ (s,0)=0:=by ext;simp [ψ,h0]
     simp [this,h0]
   · have : ψ (s,1)=1:=by ext;simp [ψ,h1]
     simp [this,h1]
 }⟩
private def p64 {X:Type*} [TopologicalSpace X] {x y:X} (γ:Path x y) (a b:I) :
 Path (γ a) (γ b) where
 toFun t:=γ ⟨(1 - (t:ℝ))*(a:ℝ)+(t:ℝ)*(b:ℝ),by
  constructor <;> nlinarith [t.2.1,t.2.2,a.2.1,a.2.2,b.2.1,b.2.2]⟩
 continuous_toFun:=by
  refine γ.continuous.comp (Continuous.subtype_mk ?_ _);have ht:Continuous (fun t:I=>(t:ℝ)):=cSV
  fun_prop
 source':=by congr 1;ext;simp
 target':=by congr 1;ext;simp
private lemma p65 {X:Type*} [TopologicalSpace X] {x y:X} (γ:Path x y)
 (a b c:I) (hab:(a:ℝ) ≤ b) (hbc:(b:ℝ) ≤ c) :
 ((p64 γ a b).trans (p64 γ b c)).Homotopic (p64 γ a c):=by
 by_cases hac:(a:ℝ)=c
 · have hab_eq : a=b:=Subtype.ext (le_antisymm hab (by linarith));have hbc_eq : b=c:=Subtype.ext (le_antisymm hbc (by linarith));subst hab_eq;subst hbc_eq
   have hrefl:p64 γ a a=Path.refl (γ a):=Path.ext (funext fun t=>by
    change γ _=γ a;congr 1;ext;change (1 - (t:ℝ))*(a:ℝ)+(t:ℝ)*(a:ℝ)=(a:ℝ);ring)
   rw [hrefl];exact Path.Homotopic.refl_trans _
 · have hlt:(a:ℝ) < c:=lt_of_le_of_ne (le_trans hab hbc) hac
   let φ:C(I,I):={
    toFun:=fun t=>
     ⟨((if (t:ℝ) ≤ 1 / 2 then (1 - 2*(t:ℝ))*(a:ℝ)+(2*(t:ℝ))*(b:ℝ)
      else (2 - 2*(t:ℝ))*(b:ℝ)+(2*(t:ℝ) - 1)*(c:ℝ)) - (a:ℝ)) / ((c:ℝ) - (a:ℝ)),by
      have hd:0 < (c:ℝ) - (a:ℝ):=sub_pos.mpr hlt;split_ifs with h
      · constructor
        · exact div_nonneg (by nlinarith [t.2.1]) hd.le
        · rw [div_le_one hd];nlinarith [t.2.1]
      · constructor
        · exact div_nonneg (by nlinarith [t.2.2]) hd.le
        · rw [div_le_one hd];nlinarith [t.2.2]⟩
    continuous_toFun:=by
     refine Continuous.subtype_mk ?_ _
     have heq:(fun t:I=>
      ((if (t:ℝ) ≤ 1 / 2 then (1 - 2*(t:ℝ))*(a:ℝ)+(2*(t:ℝ))*(b:ℝ)
       else (2 - 2*(t:ℝ))*(b:ℝ)+(2*(t:ℝ) - 1)*(c:ℝ)) - (a:ℝ)) / ((c:ℝ) - (a:ℝ))) =
      fun t:I=>((min 1 (2*(t:ℝ)))*((b:ℝ) - (a:ℝ)) +(max 0 (2*(t:ℝ) - 1))*((c:ℝ) - (b:ℝ))) / ((c:ℝ) - (a:ℝ)):=by
      funext t;split_ifs with h
      · rw [min_eq_right (by linarith),max_eq_left (by linarith)];ring
      · rw [min_eq_left (by linarith),max_eq_right (by linarith)];ring
     rw [heq];have ht:Continuous (fun t:I=>(t:ℝ)):=cSV
     fun_prop
   }
   have hφ0 : φ 0=0:=by ext;simp [φ]
   have hφ1:φ 1=1:=by ext;simp only [φ,Set.Icc.coe_one,coe_mk];rw [if_neg (by norm_num)];field_simp [(sub_pos.mpr hlt).ne'];ring
   have hmain:=p63 (p64 γ a c) φ hφ0 hφ1
   have heq:{
    toFun:=fun t=>p64 γ a c (φ t)
    continuous_toFun:=(p64 γ a c).continuous.comp φ.continuous
    source':=by simp [hφ0]
    target':=by simp [hφ1] : Path (γ a) (γ c) } =
    (p64 γ a b).trans (p64 γ b c):=by
    ext t;change γ _=((p64 γ a b).trans (p64 γ b c)) t;rw [trans_apply];split_ifs with h
    · refine congrArg γ (Subtype.ext ?_);change (1 - (φ t:ℝ))*(a:ℝ)+(φ t:ℝ)*(c:ℝ) =(1 - 2*(t:ℝ))*(a:ℝ)+2*(t:ℝ)*(b:ℝ);simp only [φ,coe_mk,if_pos h];have hd:(c:ℝ) - (a:ℝ)≠0:=(sub_pos.mpr hlt).ne'
      field_simp [hd];ring
    · refine congrArg γ (Subtype.ext ?_);change (1 - (φ t:ℝ))*(a:ℝ)+(φ t:ℝ)*(c:ℝ) =(1 - (2*(t:ℝ) - 1))*(b:ℝ)+(2*(t:ℝ) - 1)*(c:ℝ);simp only [φ,coe_mk,if_neg h];have hd:(c:ℝ) - (a:ℝ)≠0:=(sub_pos.mpr hlt).ne'
      field_simp [hd];ring
   rwa [heq] at hmain
private def p66 {v:ℕ} {K:Faces v} (hK:SC K) {u w:Fin v}
 (he:({u,w}:FV v)∈K):Path (p44 hK u) (p44 hK w):=
 p57 (by
  rw [p51,p51]
  have : ({u} : FV v)∪{w}={u,w}:=by ext j;simp
  rw [this];exact he)
private def p67 {v:ℕ} {K:Faces v} (hK:SC K) (vs:ℕ->Fin v) :
 (n:ℕ)->(∀ i < n,({vs i,vs (i+1)}:FV v)∈K) ->
 Path (p44 hK (vs 0)) (p44 hK (vs n))
 | 0,_=>Path.refl (p44 hK (vs 0))
 | n+1,he=>
  (p67 hK vs n (fun i hi=>he i (Nat.lt_succ_of_lt hi))).trans
   (p66 hK (he n (Nat.lt_succ_self n)))
private lemma p68 {v:ℕ} {K:Faces v} (γ:C(I,RK K)) :
 ∃ (M:ℕ) (vs:ℕ->Fin v),0 < M /\∀ i < M,∀ t:I,(p14 M i:ℝ) ≤ t->(t:ℝ) ≤ p14 M (i+1) ->γ t∈p52 K (vs i):=by
 have hcov:(Set.univ:Set I)⊆⋃ u:Fin v,γ ⁻¹' p52 K u:=by intro t _;obtain ⟨u,hu⟩:=p50 (γ t);exact Set.mem_iUnion.mpr ⟨u,(p54 (γ t) u).mpr hu⟩
 obtain ⟨δ,hδ,hleb⟩:=lebesgue_number_lemma_of_metric isCompact_univ
  (fun u:Fin v=>(p53 K u).preimage γ.continuous) hcov
 obtain ⟨M0,hM0⟩:=exists_nat_gt (1 / δ);let M:=M0+1;have hMpos:0 < M:=Nat.succ_pos M0
 have hMsmall:1 / (M:ℝ) < δ:=by
  have hMposR:(0:ℝ) < M:=cast_pos.mpr hMpos;rw [div_lt_iff₀ hMposR]
  have : 1 / δ < (M : ℝ):=by simp only [M];push_cast;linarith
  linarith [(div_lt_iff₀ hδ).mp this]
 have hstep:∀ i < M,∃ u:Fin v,∀ t:I,(p14 M i:ℝ) ≤ t->(t:ℝ) ≤ p14 M (i+1)->γ t∈p52 K u:=by
  intro i hi;obtain ⟨u,hu⟩:=hleb (p14 M i) (Set.mem_univ _);refine ⟨u,fun t ht1 ht2=>hu ?_⟩;rw [Metric.mem_ball,Subtype.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht1)]
  have hdiff:(p14 M (i+1):ℝ) - (p14 M i:ℝ)=1 / (M:ℝ):=by rw [p15 hMpos hi,p15 hMpos hi.le];push_cast;ring
  linarith
 have hv_ne:Nonempty (Fin v):=by obtain ⟨u,_⟩:=p50 (γ 0);exact ⟨u⟩
 let vs:ℕ->Fin v:=fun i=>if h:i < M then (hstep i h).choose else Classical.arbitrary (Fin v);refine ⟨M,vs,hMpos,fun i hi t ht1 ht2=>?_⟩;simp only [vs,dif_pos hi];exact (hstep i hi).choose_spec t ht1 ht2
private lemma p69 {v:ℕ} {K:Faces v} (hK:SC K) (v₀:Fin v)
 (γ:Path (p44 hK v₀) (p44 hK v₀)) :
 ∃ (n:ℕ) (vs:ℕ->Fin v) (he:∀ i < n,({vs i,vs (i+1)}:FV v)∈K)
  (h0:vs 0=v₀) (hn:vs n=v₀),
  γ.Homotopic ((p67 hK vs n he).cast (by rw [h0]) (by rw [hn])):=by
 obtain ⟨M,vs,hMpos,hcov⟩:=p68 γ.toContinuousMap
 have hvs0:vs 0=v₀:=by
  have hmem : γ 0∈p52 K (vs 0):=hcov 0 hMpos 0 (by simp [p16])
   (by rw [p15 hMpos hMpos];positivity)
  rw [γ.source,p55] at hmem;exact hmem
 have hvsLast:vs (M - 1)=v₀:=by
  have hlt : M - 1 < M:=by omega
  have h1 : p14 M (M - 1+1)=1:=by rw [Nat.sub_add_cancel hMpos,p17 hMpos]
  have hmem : γ 1∈p52 K (vs (M - 1)):=hcov (M - 1) hlt 1 (p14 M (M - 1)).2.2 (by rw [h1]);rw [γ.target,p55] at hmem;exact hmem
 have hedge:∀ i < M - 1,({vs i,vs (i+1)}:FV v)∈K:=by
  intro i hi
  have h1:γ (p14 M (i+1))∈p52 K (vs i):=
   hcov i (by omega) (p14 M (i+1))
    (by rw [p15 hMpos (by omega),p15 hMpos (by omega)];gcongr;exact Nat.le_succ i)
    le_rfl
  have h2:γ (p14 M (i+1))∈p52 K (vs (i+1)):=
   hcov (i+1) (by omega) (p14 M (i+1)) le_rfl
    (by rw [p15 hMpos (by omega),p15 hMpos (by omega)];gcongr;exact Nat.le_succ _)
  refine hK.2.1 (p46 (γ (p14 M (i+1)))) (p49 hK _) _ ?_;intro w hw;simp only [Finset.mem_insert,Finset.mem_singleton] at hw;rcases hw with rfl | rfl
  · exact (p54 _ _).mp h1
  · exact (p54 _ _).mp h2
 have hpt_star:∀ m,1 ≤ m->m ≤ M->γ (p14 M m)∈p52 K (vs (m - 1)):=by
  intro m hm1 hmM
  have hlt : m - 1 < M:=by omega
  have heq : m - 1+1=m:=by omega
  exact hcov (m - 1) hlt (p14 M m)
   (by rw [p15 hMpos hlt.le,p15 hMpos hmM];gcongr;omega)
   (by rw [heq])
 have hsrc0 : γ 0=p44 hK (vs 0):=by rw [γ.source,hvs0]
 have hind:∀ m (hm1:1 ≤ m) (hmM:m ≤ M),
  let hw:=p67 hK vs (m - 1) (fun i hi=>hedge i (by omega))
  let hs:=p57 (show p46 (p44 hK (vs (m - 1)))∪p46 (γ (p14 M m))∈K by
   rw [p51,Finset.union_eq_right.mpr (Finset.singleton_subset_iff.mpr
    ((p54 _ _).mp (hpt_star m hm1 hmM)))];exact p49 hK _)
  (p64 γ 0 (p14 M m)).Homotopic ((hw.cast hsrc0 rfl).trans hs):=by
  intro m hm1 hmM
  induction m with
  | zero=>omega
  | succ m ih=>
   by_cases hm0:m=0
   · subst hm0
     have hsub_star:∀ t:I,p64 γ 0 (p14 M 1) t∈p52 K (vs 0):=by
      intro t;refine hcov 0 hMpos _ ?_ ?_
      · rw [p16];change (0:ℝ) ≤ (1 - (t:ℝ))*(0:ℝ)+(t:ℝ)*(p14 M 1:ℝ)
        nlinarith [t.2.1,(p14 M 1).2.1]
      · change (1 - (t:ℝ))*(0:ℝ)+(t:ℝ)*(p14 M 1:ℝ) ≤ (p14 M 1:ℝ)
        nlinarith [t.2.2,(p14 M 1).2.1]
     have hc:=p62 hK (p64 γ 0 (p14 M 1)) hsub_star
     have hseg0:p57 (show p46 (γ 0)∪p46 (p44 hK (vs 0))∈K by
      rw [p51,Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr
       ((p54 _ _).mp ((p64 γ 0 (p14 M 1)).source▸hsub_star 0)))];exact p49 hK _) =
      (Path.refl (p44 hK (vs 0))).cast hsrc0 rfl:=by
      ext t i;change (1 - (t:ℝ))*(γ 0).1 i+(t:ℝ)*(p44 hK (vs 0)).1 i=(p44 hK (vs 0)).1 i;rw [γ.source,hvs0];ring
     simpa [p67,hseg0] using hc
   · cases m with
     | zero=>exact (hm0 rfl).elim
     | succ k=>
      have hm1':1 ≤ k+1:=Nat.succ_pos k
      have hmM' : k+1 ≤ M:=by omega
      have hprev:=ih hm1' hmM';have hle1:(0:ℝ) ≤ p14 M (k+1):=(p14 M (k+1)).2.1
      have hle2:(p14 M (k+1):ℝ) ≤ p14 M (k+2):=by rw [p15 hMpos hmM',p15 hMpos hmM];gcongr;exact Nat.le_succ _
      have hsplit:=(p65 γ 0 (p14 M (k+1)) (p14 M (k+2)) hle1 hle2).symm
      have hsub_star:∀ t:I,p64 γ (p14 M (k+1)) (p14 M (k+2)) t∈p52 K (vs (k+1)):=by
       intro t;refine hcov (k+1) (by omega) _ ?_ ?_
       · change (p14 M (k+1):ℝ) ≤(1 - (t:ℝ))*(p14 M (k+1):ℝ)+(t:ℝ)*(p14 M (k+2):ℝ)
         nlinarith [t.2.1]
       · change (1 - (t:ℝ))*(p14 M (k+1):ℝ)+(t:ℝ)*(p14 M (k+2):ℝ) ≤(p14 M (k+2):ℝ)
         nlinarith [t.2.2]
      have hsub0:γ (p14 M (k+1))∈p52 K (vs (k+1)):=(p64 γ (p14 M (k+1)) (p14 M (k+2))).source▸hsub_star 0;have hc:=p62 hK (p64 γ (p14 M (k+1)) (p14 M (k+2))) hsub_star;have hcomb:=hsplit.trans (Path.Homotopic.hcomp hprev hc)
      have hptk:γ (p14 M (k+1))∈p52 K (vs k):=by simpa [Nat.add_sub_cancel] using hpt_star (k+1) hm1' hmM'
      have hptk1:γ (p14 M (k+2))∈p52 K (vs (k+1)):=by simpa [Nat.add_sub_cancel] using hpt_star (k+2) (by omega) hmM
      have htri_mem:p46 (p44 hK (vs k))∪p46 (γ (p14 M (k+1))) ∪
       p46 (p44 hK (vs (k+1)))∈K:=by
       have h1:vs k∈p46 (γ (p14 M (k+1))):=(p54 _ _).mp hptk;have h2:vs (k+1)∈p46 (γ (p14 M (k+1))):=(p54 _ _).mp hsub0
       have heq_u:p46 (p44 hK (vs k))∪p46 (γ (p14 M (k+1))) ∪
        p46 (p44 hK (vs (k+1)))=p46 (γ (p14 M (k+1))):=by
        rw [p51,p51];ext j;simp only [Finset.mem_union,Finset.mem_singleton];constructor
        · rintro ((rfl | hj) | rfl)
          · exact h1
          · exact hj
          · exact h2
        · intro hj;exact Or.inl (Or.inr hj)
       rw [heq_u];exact p49 hK _
      have hs1_mem:p46 (p44 hK (vs k))∪p46 (γ (p14 M (k+1)))∈K:=by
       rw [p51,Finset.union_eq_right.mpr (Finset.singleton_subset_iff.mpr
        ((p54 _ _).mp hptk))];exact p49 hK _
      have hs2_mem:p46 (γ (p14 M (k+1)))∪p46 (p44 hK (vs (k+1)))∈K:=by
       rw [p51,Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr
        ((p54 _ _).mp hsub0))];exact p49 hK _
      have hs3_mem:p46 (p44 hK (vs (k+1)))∪p46 (γ (p14 M (k+2)))∈K:=by
       rw [p51,Finset.union_eq_right.mpr (Finset.singleton_subset_iff.mpr
        ((p54 _ _).mp hptk1))];exact p49 hK _
      have he_mem:p46 (p44 hK (vs k))∪p46 (p44 hK (vs (k+1)))∈K:=by
       rw [p51,p51]
       have : ({vs k} : FV v)∪{vs (k+1)}={vs k,vs (k+1)}:=by ext j;simp
       rw [this];exact hedge k (by omega)
      have htri:=p60 htri_mem hs1_mem hs2_mem he_mem;set hw:=(p67 hK vs k (fun i hi=>hedge i (by omega))).cast hsrc0 rfl;set s1:=p57 hs1_mem;set s2:=p57 hs2_mem;set s3:=p57 hs3_mem
      have hassoc1:((hw.trans s1).trans (s2.trans s3)).Homotopic
       ((hw.trans (s1.trans s2)).trans s3):=
       (Path.Homotopic.trans_assoc _ _ _).symm.trans
        (Path.Homotopic.hcomp (Path.Homotopic.trans_assoc _ _ _) (Path.Homotopic.refl _))
      have hstep_eq:hw.trans (p57 he_mem) =(p67 hK vs (k+1) (fun i hi=>hedge i (by omega))).cast hsrc0 rfl:=by ext t i;simp [hw,p67,p66,trans_apply]
      have hfinal:=hcomb.trans (hassoc1.trans
       (Path.Homotopic.hcomp (Path.Homotopic.hcomp (Path.Homotopic.refl hw) htri) (Path.Homotopic.refl s3)))
      simpa [Nat.add_sub_cancel,hstep_eq] using hfinal
 have hM:=hind M hMpos le_rfl;refine ⟨M - 1,vs,hedge,hvs0,hvsLast,?_⟩;obtain ⟨H⟩:=hM
 have hM' : γ.Homotopic (((p67 hK vs (M - 1) hedge).cast (by rw [hvs0]) (by rw [hvsLast])).trans
  (Path.refl (p44 hK v₀))):=⟨{
  toFun:=fun st=>H st
  continuous_toFun:=H.continuous
  map_zero_left:=fun t=>by
   have h0:H (0,t)=p64 γ 0 (p14 M M) t:=H.map_zero_left t;change H (0,t)=γ t;rw [h0];change γ _=γ t;refine congrArg γ (Subtype.ext ?_);change (1 - (t:ℝ))*(0:ℝ)+(t:ℝ)*(p14 M M:ℝ)=(t:ℝ);rw [p17 hMpos];simp
  map_one_left:=fun t=>by
   have h1:H (1,t)=(((p67 hK vs (M - 1) hedge).cast hsrc0 rfl).trans
    (p57 (show p46 (p44 hK (vs (M - 1)))∪p46 (γ (p14 M M))∈K by
     rw [p51,Finset.union_eq_right.mpr (Finset.singleton_subset_iff.mpr
      ((p54 _ _).mp (hpt_star M hMpos le_rfl)))];exact p49 hK _))) t:=
    H.map_one_left t
   change H (1,t)=(((p67 hK vs (M - 1) hedge).cast (by rw [hvs0]) (by rw [hvsLast])).trans
    (Path.refl (p44 hK v₀))) t
   rw [h1,trans_apply,trans_apply];split_ifs with ht
   · rfl
   · ext i;change (1 - (2*(t:ℝ) - 1))*(p44 hK (vs (M - 1))).1 i +(2*(t:ℝ) - 1)*(γ (p14 M M)).1 i=(p44 hK v₀).1 i;rw [hvsLast,p17 hMpos,γ.target];ring
  prop':=fun s t ht=>by
   rcases ht with rfl | rfl
   · exact (H.prop' s 0 (Or.inl rfl)).trans (by change γ _=γ 0;exact congrArg γ (Subtype.ext (by simp)))
   · exact (H.prop' s 1 (Or.inr rfl)).trans (by
      change γ _=γ 1;refine congrArg γ (Subtype.ext ?_);change (1 - (1:ℝ))*(0:ℝ)+(1:ℝ)*(p14 M M:ℝ)=1
      rw [p17 hMpos];simp)
 }⟩
 exact hM'.trans (Path.Homotopic.trans_refl _)
private def p70 {v:ℕ} (K:Faces v) (u w:Fin v):Prop:=∃ (n:ℕ) (ws:ℕ->Fin v),(∀ i < n,({ws i,ws (i+1)}:FV v)∈K)/\ws 0=u/\ws n=w
private lemma p71 {v:ℕ} (K:Faces v) (u:Fin v):p70 K u u:=⟨0,fun _=>u,fun _ hi=>(Nat.not_lt_zero _ hi).elim,rfl,rfl⟩
private lemma p72 {v:ℕ} {K:Faces v} {u w z:Fin v}
 (h:p70 K u w) (he:({w,z}:FV v)∈K):p70 K u z:=by
 obtain ⟨n,ws,hws,h0,hn⟩:=h;refine ⟨n+1,fun i=>if i ≤ n then ws i else z,?_,by simp [h0],by simp⟩;intro i hi
 by_cases hin:i < n
 · simp only [hin.le,Nat.succ_le_of_lt hin,ite_true];exact hws i hin
 · have hieq : i=n:=by omega
   subst hieq;simp only [le_refl,ite_true,show ¬ (i+1 ≤ i) by omega,ite_false,hn];exact he
private lemma p73 {v:ℕ} {K:Faces v} (hK:SC K)
 (v₀:Fin v) :
 Finite (p3 (RK K) (p44 hK v₀)) /\
 Nat.card (p3 (RK K) (p44 hK v₀)) ≤ 2 ^ (v*v):=by
 classical
 let P (u:Fin v) (hu:p70 K v₀ u):Path (p44 hK v₀) (p44 hK u):=if h : u=v₀ then (Path.refl (p44 hK v₀)).cast rfl (by rw [h])
  else (p67 hK hu.choose_spec.choose hu.choose hu.choose_spec.choose_spec.1).cast
   (by rw [hu.choose_spec.choose_spec.2.1])
   (by rw [hu.choose_spec.choose_spec.2.2])
 have hP0:P v₀ (p71 K v₀)=Path.refl (p44 hK v₀):=by simp only [P,↓reduceDIte];rfl
 let encode (χ:p3 (RK K) (p44 hK v₀)):Fin v×Fin v->ZMod 2:=
  fun ⟨u,w⟩=>
   if h:p70 K v₀ u/\p70 K v₀ w/\({u,w}:FV v)∈K then
    χ (((P u h.1).trans (p66 hK h.2.2)).trans (P w h.2.1).symm)
   else 0
 have heval_walk:∀ (χ:p3 (RK K) (p44 hK v₀)) (n:ℕ) (vs:ℕ->Fin v)
  (he:∀ i < n,({vs i,vs (i+1)}:FV v)∈K) (h0:vs 0=v₀)
  (hn:p70 K v₀ (vs n)),
  χ (((p67 hK vs n he).cast (by rw [h0]) rfl).trans (P (vs n) hn).symm) =
  ∑ i∈Finset.range n,encode χ (vs i,vs (i+1)):=by
  intro χ n vs he h0
  induction n with
  | zero=>
   intro hn;rw [range_zero,sum_empty]
   have hcast:∀ (u:Fin v) (hu:u=v₀) (hr:p70 K v₀ u),χ (((Path.refl (p44 hK u)).cast (by rw [hu]) rfl).trans (P u hr).symm)=0:=by
    intro u hu hr;subst hu;rw [hP0]
    have:((Path.refl (p44 hK u)).cast rfl rfl).trans (Path.refl (p44 hK u)).symm =(Path.refl (p44 hK u)).trans (Path.refl (p44 hK u)):=by ext t;simp
    rw [this,χ.map_trans,χ.m0,add_zero]
   exact hcast (vs 0) h0 hn
  | succ n ih=>
   intro hn1;have hn:p70 K v₀ (vs n):=⟨n,vs,fun i hi=>he i (Nat.lt_succ_of_lt hi),h0,rfl⟩;have hen:({vs n,vs (n+1)}:FV v)∈K:=he n (Nat.lt_succ_self n);rw [sum_range_succ,←ih (fun i hi=>he i (Nat.lt_succ_of_lt hi)) hn]
   have henc:encode χ (vs n,vs (n+1)) =χ (((P (vs n) hn).trans (p66 hK hen)).trans (P (vs (n+1)) hn1).symm):=by dsimp [encode];rw [dif_pos ⟨hn,hn1,hen⟩]
   rw [henc,←χ.map_trans];apply χ.map_homotopic;set w:=(p67 hK vs n (fun i hi=>he i (Nat.lt_succ_of_lt hi))).cast (by rw [h0]) rfl;set e:=p66 hK hen;set p1:=P (vs n) hn;set p2:=P (vs (n+1)) hn1
   have hlhs : ((p67 hK vs (n+1) he).cast (by rw [h0]) rfl).trans p2.symm =(w.trans e).trans p2.symm:=by ext t;simp [w,e,p67,trans_apply]
   rw [hlhs]
   have h1:((w.trans p1.symm).trans ((p1.trans e).trans p2.symm)).Homotopic
    (w.trans (p1.symm.trans ((p1.trans e).trans p2.symm))):=
    Path.Homotopic.trans_assoc _ _ _
   have h2:(p1.symm.trans ((p1.trans e).trans p2.symm)).Homotopic
    (((p1.symm.trans p1).trans e).trans p2.symm):=
    (Path.Homotopic.trans_assoc _ _ _).symm.trans
     (Path.Homotopic.hcomp (Path.Homotopic.trans_assoc _ _ _).symm (Path.Homotopic.refl _))
   have h3:(((p1.symm.trans p1).trans e).trans p2.symm).Homotopic (e.trans p2.symm):=
    Path.Homotopic.hcomp
     ((Path.Homotopic.hcomp (Path.Homotopic.symm_trans p1) (Path.Homotopic.refl e)).trans
      (Path.Homotopic.refl_trans e)) (Path.Homotopic.refl _)
   have h4:((w.trans p1.symm).trans ((p1.trans e).trans p2.symm)).Homotopic
    (w.trans (e.trans p2.symm)):=
    h1.trans (Path.Homotopic.hcomp (Path.Homotopic.refl w) (h2.trans h3))
   exact (Path.Homotopic.trans_assoc w e p2.symm).trans h4.symm
 have hinj:Function.Injective encode:=by
  intro χ₁ χ₂ heq;apply p3.ext;intro γ;obtain ⟨n,vs,he,h0,hn,hhom⟩:=p69 hK v₀ γ;rw [χ₁.map_homotopic hhom,χ₂.map_homotopic hhom]
  have hreach : p70 K v₀ (vs n):=by rw [hn];exact p71 K v₀
  have h1:=heval_walk χ₁ n vs he h0 hreach;have h2:=heval_walk χ₂ n vs he h0 hreach
  have hstrip:∀ (χ:p3 (RK K) (p44 hK v₀)),χ (((p67 hK vs n he).cast (by rw [h0]) rfl).trans (P (vs n) hreach).symm) =χ ((p67 hK vs n he).cast (by rw [h0]) (by rw [hn])):=by
   intro χ;apply χ.map_homotopic
   have hPe : (P (vs n) hreach).symm=(Path.refl (p44 hK v₀)).cast (by rw [hn]) rfl:=by
    have:∀ (u:Fin v) (hu:u=v₀) (hr:p70 K v₀ u),(P u hr).symm=(Path.refl (p44 hK v₀)).cast (by rw [hu]) rfl:=by intro u hu hr;subst hu;rw [hP0];ext t;rfl
    exact this (vs n) hn hreach
   have hrew:∀ (u:Fin v) (hu:u=v₀) (q:Path (p44 hK v₀) (p44 hK u)),(q.trans ((Path.refl (p44 hK v₀)).cast (by rw [hu]) rfl)).Homotopic
    (q.cast rfl (by rw [hu])):=by
    intro u hu q;subst hu;exact Path.Homotopic.trans_refl q
   rw [hPe];exact hrew (vs n) hn ((p67 hK vs n he).cast (by rw [h0]) rfl)
  rw [←hstrip χ₁,←hstrip χ₂,h1,h2,heq]
 have hfin:Finite (p3 (RK K) (p44 hK v₀)):=Finite.of_injective encode hinj;refine ⟨hfin,?_⟩
 calc Nat.card (p3 (RK K) (p44 hK v₀))
       ≤ Nat.card (Fin v×Fin v->ZMod 2):=card_le_card_of_injective encode hinj
  _=2 ^ (v*v):=by simp [card_eq_fintype_card,Fintype.card_prod]
private lemma p74 {v:ℕ} {K:Faces v} (hK:SC K)
 (hv:4 ≤ v) (hbd:∀ s:FV v,s∈K↔s.card < v) (v₀:Fin v) :
 Finite (p3 (RK K) (p44 hK v₀)) /\
 Nat.card (p3 (RK K) (p44 hK v₀))=1:=by
 have hpair:∀ a b:Fin v,({a,b}:FV v)∈K:=fun a b=>(hbd _).mpr (lt_of_le_of_lt (Finset.card_le_two) (by omega))
 have htri:∀ a b c:Fin v,({a,b,c}:FV v)∈K:=fun a b c=>
  (hbd _).mpr (by
   have:({a,b,c}:FV v).card ≤ 3:=le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ Finset.card_le_two)
   omega)
 have hsub:Subsingleton (p3 (RK K) (p44 hK v₀)):=by
  refine ⟨fun χ₁ χ₂=>p3.ext fun γ=>?_⟩;obtain ⟨n,vs,he,h0,hn,hhom⟩:=p69 hK v₀ γ;rw [χ₁.map_homotopic hhom,χ₂.map_homotopic hhom]
  have hnull_walk:∀ (m:ℕ) (ws:ℕ->Fin v)
   (hwe:∀ i < m,({ws i,ws (i+1)}:FV v)∈K) (hw0:ws 0=v₀),
   ((p67 hK ws m hwe).cast (by rw [hw0]) rfl).Homotopic (p66 hK (hpair v₀ (ws m))):=by
   intro m ws hwe hw0
   induction m with
   | zero=>
    have:∀ (u:Fin v) (hu:u=v₀),
     ((Path.refl (p44 hK u)).cast (by rw [hu]) rfl).Homotopic
      (p66 hK (hpair v₀ u)):=by
     intro u hu;subst hu
     have heq:p66 hK (hpair u u)=Path.refl (p44 hK u):=
      Path.ext (funext fun t=>Subtype.ext (funext fun i=>by
       change (1 - (t:ℝ))*(p44 hK u).1 i+(t:ℝ)*(p44 hK u).1 i=(p44 hK u).1 i
       ring))
     rw [heq];exact Path.Homotopic.refl _
    exact this (ws 0) hw0
   | succ m ih=>
    have hprev:=ih (fun i hi=>hwe i (Nat.lt_succ_of_lt hi))
    have hstep : ((p67 hK ws (m+1) hwe).cast (by rw [hw0]) rfl) =
     ((p67 hK ws m (fun i hi=>hwe i (Nat.lt_succ_of_lt hi))).cast (by rw [hw0]) rfl).trans
      (p66 hK (hwe m (Nat.lt_succ_self m))):=by
     ext t;simp [p67,trans_apply]
    rw [hstep];refine (Path.Homotopic.hcomp hprev (Path.Homotopic.refl _)).trans ?_
    have htri_u:p46 (p44 hK v₀)∪p46 (p44 hK (ws m)) ∪
     p46 (p44 hK (ws (m+1)))∈K:=by
     rw [p51,p51,p51]
     have:({v₀}:FV v)∪{ws m}∪{ws (m+1)}={v₀,ws m,ws (m+1)}:=by ext j;simp
     rw [this];exact htri v₀ (ws m) (ws (m+1))
    exact p60 htri_u _ _ _
  have hwalk_null:=hnull_walk n vs he h0
  have hloop_null : ((p67 hK vs n he).cast (by rw [h0]) (by rw [hn])).Homotopic
   (Path.refl (p44 hK v₀)):=by
   have:∀ (u:Fin v) (hu:u=v₀) (q:Path (p44 hK v₀) (p44 hK u)),q.Homotopic (p66 hK (hpair v₀ u)) ->(q.cast rfl (by rw [hu])).Homotopic (Path.refl (p44 hK v₀)):=by
    intro u hu q hq;subst hu
    have heq:p66 hK (hpair u u)=Path.refl (p44 hK u):=
     Path.ext (funext fun t=>Subtype.ext (funext fun i=>by
      change (1 - (t:ℝ))*(p44 hK u).1 i+(t:ℝ)*(p44 hK u).1 i=(p44 hK u).1 i
      ring))
    rw [heq] at hq;exact hq
   exact this (vs n) hn ((p67 hK vs n he).cast (by rw [h0]) rfl) hwalk_null
  rw [χ₁.map_homotopic hloop_null,χ₂.map_homotopic hloop_null,χ₁.m0,χ₂.m0]
 have:Unique (p3 (RK K) (p44 hK v₀)):=
  {
   default:=⟨fun _=>0,fun _ _=>by simp,fun _=>rfl⟩
   uniq:=fun x=>Subsingleton.elim x _ }
 exact ⟨Finite.of_subsingleton,Nat.card_unique⟩
private abbrev p75 {v:ℕ} (K:Faces v):={e:FV v // e∈K/\e.card=2}
private abbrev p76 {v:ℕ} (K:Faces v):={t:FV v // t∈K/\t.card=3}
private def p77 {v:ℕ} {K:Faces v} (ω:p75 K->ZMod 2) (a b:Fin v):ZMod 2:=
 @dite _ (a≠b/\({a,b}:FV v)∈K) (Classical.propDecidable _)
  (fun h=>ω ⟨{a,b},h.2,card_pair h.1⟩) (fun _=>0)
private lemma p78 {v:ℕ} {K:Faces v} (ω:p75 K->ZMod 2) (a:Fin v) :
 p77 ω a a=0:=by
 unfold p77
 rw [dif_neg (fun h=>h.1 rfl)]
private lemma p79 {v:ℕ} {K:Faces v} (ω:p75 K->ZMod 2) (a b:Fin v) :
 p77 ω a b=p77 ω b a:=by
 unfold p77
 by_cases h:a≠b/\({a,b}:FV v)∈K
 · have h' : b≠a/\({b,a} : FV v)∈K:=⟨h.1.symm,by rw [Finset.pair_comm];exact h.2⟩;rw [dif_pos h,dif_pos h'];congr 1;apply Subtype.ext;exact Finset.pair_comm a b
 · have h':¬ (b≠a/\({b,a}:FV v)∈K):=fun ⟨h1,h2⟩=>
    h ⟨h1.symm,by rw [Finset.pair_comm];exact h2⟩
   rw [dif_neg h,dif_neg h']
local instance instFintypeSimpEdge {v:ℕ} (K:Faces v):Fintype (p75 K):=Fintype.ofFinite _
local instance instFintypeSimpTri {v:ℕ} (K:Faces v):Fintype (p76 K):=Fintype.ofFinite _
private def p80 {v:ℕ} {K:Faces v} (ω:p75 K->ZMod 2):Prop:=∀ t:p76 K,∑ e:p75 K,(if e.1⊆t.1 then ω e else 0)=0
private lemma p81 {v:ℕ} {K:Faces v} (hK:SC K)
 {ω:p75 K->ZMod 2} (hω:p80 ω)
 {a b c:Fin v} (htri:({a,b,c}:FV v)∈K) :
 p77 ω a b+p77 ω b c+p77 ω c a=0:=by
 by_cases hab:a=b
 · subst hab;rw [p78,zero_add,p79 ω c a,CharTwo.add_self_eq_zero]
 by_cases hbc:b=c
 · subst hbc;rw [p78,add_zero,p79 ω b a,CharTwo.add_self_eq_zero]
 by_cases hca:c=a
 · subst hca;rw [p78,add_zero,p79 ω b c,CharTwo.add_self_eq_zero]
 have hcard:({a,b,c}:FV v).card=3:=by rw [card_insert_of_notMem,card_pair hbc];simp [hab,Ne.symm hca]
 let t:p76 K:=⟨{a,b,c},htri,hcard⟩;have hsum:=hω t;have he_ab:({a,b}:FV v)∈K:=hK.2.1 _ htri _ (fun x hx=>by simp only [Finset.mem_insert,Finset.mem_singleton] at hx ⊢;tauto);have he_bc:({b,c}:FV v)∈K:=hK.2.1 _ htri _ (fun x hx=>by simp only [Finset.mem_insert,Finset.mem_singleton] at hx ⊢;tauto);have he_ca:({c,a}:FV v)∈K:=hK.2.1 _ htri _ (fun x hx=>by simp only [Finset.mem_insert,Finset.mem_singleton] at hx ⊢;tauto);let e1:p75 K:=⟨{a,b},he_ab,card_pair hab⟩;let e2:p75 K:=⟨{b,c},he_bc,card_pair hbc⟩;let e3:p75 K:=⟨{c,a},he_ca,card_pair hca⟩
 have hne12:e1≠e2:=fun h=>by
  have hv:({a,b}:FV v)={b,c}:=congrArg Subtype.val h
  have : a∈({b,c} : FV v):=by rw [←hv];simp
  simp [hab,Ne.symm hca] at this
 have hne13:e1≠e3:=fun h=>by
  have hv:({a,b}:FV v)={c,a}:=congrArg Subtype.val h
  have : b∈({c,a} : FV v):=by rw [←hv];simp
  simp [hbc,Ne.symm hab] at this
 have hne23:e2≠e3:=fun h=>by
  have hv:({b,c}:FV v)={c,a}:=congrArg Subtype.val h
  have : b∈({c,a} : FV v):=by rw [←hv];simp
  simp [hbc,Ne.symm hab] at this
 have hsub_iff:∀ e:p75 K,e.1⊆t.1↔e∈({e1,e2,e3}:Finset (p75 K)):=by
  intro e;simp only [Finset.mem_insert,Finset.mem_singleton];constructor
  · intro hsub;obtain ⟨x,y,hxy,heq⟩:=card_eq_two.mp e.2.2;have hx : x∈({a,b,c} : FV v):=hsub (by rw [heq];simp);have hy : y∈({a,b,c} : FV v):=hsub (by rw [heq];simp);simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy;rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (hxy rfl).elim
    · left;exact Subtype.ext heq
    · right;right;exact Subtype.ext (heq.trans (Finset.pair_comm _ _))
    · left;exact Subtype.ext (heq.trans (Finset.pair_comm _ _))
    · exact (hxy rfl).elim
    · right;left;exact Subtype.ext heq
    · right;right;exact Subtype.ext heq
    · right;left;exact Subtype.ext (heq.trans (Finset.pair_comm _ _))
    · exact (hxy rfl).elim
  · rintro (rfl | rfl | rfl) <;>
     (intro x hx;simp only [e1,e2,e3,t,Finset.mem_insert,Finset.mem_singleton] at hx ⊢;tauto)
 have hsum_eq:(∑ e:p75 K,if e.1⊆t.1 then ω e else 0)=ω e1+ω e2+ω e3:=by
  rw [←Finset.sum_filter]
  have hfilt:FU.filter (fun e:p75 K=>e.1⊆t.1)={e1,e2,e3}:=by ext e;simp [hsub_iff]
  rw [hfilt,Finset.sum_insert,Finset.sum_insert,Finset.sum_singleton,add_assoc]
  · simp [hne23]
  · simp [hne12,hne13]
 rw [hsum_eq] at hsum;have hc1:p77 ω a b=ω e1:=dif_pos ⟨hab,he_ab⟩;have hc2:p77 ω b c=ω e2:=dif_pos ⟨hbc,he_bc⟩;have hc3:p77 ω c a=ω e3:=dif_pos ⟨hca,he_ca⟩;rw [hc1,hc2,hc3];exact hsum
private lemma p82 {v:ℕ} {K:Faces v} (hK:SC K)
 {ω:p75 K->ZMod 2} (hω:p80 ω)
 {a b c d:Fin v} (hq:({a,b,c,d}:FV v)∈K) :
 p77 ω a b+p77 ω c d=p77 ω a c+p77 ω b d:=by
 have h1:=p81 hK hω (a:=a) (b:=b) (c:=c)
  (hK.2.1 _ hq _ (fun x hx=>by simp only [Finset.mem_insert,Finset.mem_singleton] at hx ⊢;tauto))
 have h2:=p81 hK hω (a:=b) (b:=c) (c:=d)
  (hK.2.1 _ hq _ (fun x hx=>by simp only [Finset.mem_insert,Finset.mem_singleton] at hx ⊢;tauto))
 have hsum:(p77 ω a b+p77 ω b c+p77 ω c a) +(p77 ω b c+p77 ω c d+p77 ω d b)=0:=by rw [h1,h2,add_zero]
 rw [p79 ω c a,p79 ω d b] at hsum
 have hcancel:p77 ω a b+p77 ω c d+(p77 ω a c+p77 ω b d)=0:=by
  calc p77 ω a b+p77 ω c d+(p77 ω a c+p77 ω b d)
        =(p77 ω a b+p77 ω c d+(p77 ω a c+p77 ω b d)) +(p77 ω b c+p77 ω b c):=by rw [CharTwo.add_self_eq_zero,add_zero]
   _=(p77 ω a b+p77 ω b c+p77 ω a c) +
        (p77 ω b c+p77 ω c d+p77 ω b d):=by ring
   _=0:=hsum
 calc p77 ω a b+p77 ω c d
       =p77 ω a b+p77 ω c d+0:=(add_zero _).symm
  _=p77 ω a b+p77 ω c d +((p77 ω a c+p77 ω b d)+(p77 ω a c+p77 ω b d)):=by rw [CharTwo.add_self_eq_zero]
  _=(p77 ω a b+p77 ω c d+(p77 ω a c+p77 ω b d)) +
       (p77 ω a c+p77 ω b d):=by ring
  _=p77 ω a c+p77 ω b d:=by rw [hcancel,zero_add]
private def p83 {v:ℕ} {K:Faces v} (γ:C(I,RK K)) (M:ℕ) (vs:ℕ->Fin v):Prop:=0 < M/\∀ i < M,∀ t:I,(p14 M i:ℝ) ≤ t->(t:ℝ) ≤ p14 M (i+1) ->γ t∈p52 K (vs i)
private def p84 {v:ℕ} {K:Faces v} (ω:p75 K->ZMod 2) (M:ℕ) (vs:ℕ->Fin v):ZMod 2:=∑ i∈Finset.range (M - 1),p77 ω (vs i) (vs (i+1))
private lemma p85 {v:ℕ} {K:Faces v} (hK:SC K)
 {ω:p75 K->ZMod 2} (hω:p80 ω)
 {a b:Fin v} (γ:Path (p44 hK a) (p44 hK b))
 {M:ℕ} {vs ws:ℕ->Fin v}
 (hv:p83 γ.toContinuousMap M vs) (hw:p83 γ.toContinuousMap M ws) :
 p84 ω M vs=p84 ω M ws:=by
 have hvs0:vs 0=a:=by have:=hv.2 0 hv.1 0 (by simp [p16]) (by rw [p15 hv.1 hv.1];positivity);exact (p55 hK a (vs 0)).mp (by simpa [γ.source] using this)
 have hws0:ws 0=a:=by have:=hw.2 0 hw.1 0 (by simp [p16]) (by rw [p15 hw.1 hw.1];positivity);exact (p55 hK a (ws 0)).mp (by simpa [γ.source] using this)
 have hvsL:vs (M - 1)=b:=by
  have hlt : M - 1 < M:=by have:=hv.1;omega
  have h1 : p14 M (M - 1+1)=1:=by rw [Nat.sub_add_cancel hv.1,p17 hv.1]
  have:=hv.2 (M - 1) hlt 1 (p14 M (M - 1)).2.2 (by rw [h1]);exact (p55 hK b (vs (M - 1))).mp (by simpa [γ.target] using this)
 have hwsL:ws (M - 1)=b:=by
  have hlt : M - 1 < M:=by have:=hw.1;omega
  have h1 : p14 M (M - 1+1)=1:=by rw [Nat.sub_add_cancel hw.1,p17 hw.1]
  have:=hw.2 (M - 1) hlt 1 (p14 M (M - 1)).2.2 (by rw [h1]);exact (p55 hK b (ws (M - 1))).mp (by simpa [γ.target] using this)
 have hstep:∀ i < M - 1,p77 ω (vs i) (vs (i+1))+p77 ω (ws i) (ws (i+1)) =p77 ω (vs i) (ws i)+p77 ω (vs (i+1)) (ws (i+1)):=by
  intro i hi;have hM:=hv.1;set x:=γ (p14 M (i+1))
  have hle1:(p14 M i:ℝ) ≤ p14 M (i+1):=by rw [p15 hM (by omega),p15 hM (by omega)];gcongr;exact Nat.le_succ i
  have hle2:(p14 M (i+1):ℝ) ≤ p14 M (i+1+1):=by rw [p15 hM (by omega),p15 hM (by omega)];gcongr;exact Nat.le_succ _
  have h1 : vs i∈p46 x:=(p54 x _).mp (hv.2 i (by omega) _ hle1 le_rfl);have h2 : vs (i+1)∈p46 x:=(p54 x _).mp (hv.2 (i+1) (by omega) _ le_rfl hle2);have h3 : ws i∈p46 x:=(p54 x _).mp (hw.2 i (by omega) _ hle1 le_rfl);have h4 : ws (i+1)∈p46 x:=(p54 x _).mp (hw.2 (i+1) (by omega) _ le_rfl hle2)
  have hq:({vs i,vs (i+1),ws i,ws (i+1)}:FV v)∈K:=
   hK.2.1 (p46 x) (p49 hK x) _ (fun u hu=>by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> assumption)
  exact p82 hK hω hq
 have htel:∀ (n:ℕ) (f:ℕ->ZMod 2),∑ i∈Finset.range n,(f i+f (i+1))=f 0+f n:=by
  intro n f
  induction n with
  | zero=>simp [CharTwo.add_self_eq_zero]
  | succ n ih=>
   rw [sum_range_succ,ih]
   calc (f 0+f n)+(f n+f (n+1))=f 0+(f n+f n)+f (n+1):=by ring
    _=f 0+f (n+1):=by rw [CharTwo.add_self_eq_zero,add_zero]
 have hsum_zero:p84 ω M vs+p84 ω M ws=0:=by
  unfold p84
  rw [←sum_add_distrib];rw [sum_congr rfl (fun i hi=>hstep i (Finset.mem_range.mp hi))];rw [htel (M - 1) (fun i=>p77 ω (vs i) (ws i)),hvs0,hws0,hvsL,hwsL,p78,p78,add_zero]
 calc p84 ω M vs=p84 ω M vs+0:=(add_zero _).symm
  _=p84 ω M vs+(p84 ω M ws+p84 ω M ws):=by rw [CharTwo.add_self_eq_zero]
  _=(p84 ω M vs+p84 ω M ws)+p84 ω M ws:=by ring
  _=p84 ω M ws:=by rw [hsum_zero,zero_add]
private lemma p86 {v:ℕ} {K:Faces v}
 (ω:p75 K->ZMod 2) (γ:C(I,RK K))
 {M k:ℕ} {vs:ℕ->Fin v} (hv:p83 γ M vs) (hk:0 < k) :
 p83 γ (M*k) (fun j=>vs (j / k)) /\
 p84 ω (M*k) (fun j=>vs (j / k))=p84 ω M vs:=by
 have hMk:0 < M*k:=Nat.mul_pos hv.1 hk
 have hgrid:p83 γ (M*k) (fun j=>vs (j / k)):=by
  refine ⟨hMk,fun j hj t ht1 ht2=>?_⟩;have hq_lt : j / k < M:=Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]);refine hv.2 (j / k) hq_lt t ?_ ?_
  · have hle:(p14 M (j / k):ℝ) ≤ p14 (M*k) j:=by
     rw [p15 hv.1 hq_lt.le,p15 hMk hj.le];push_cast;have hMpos:(0:ℝ) < M:=cast_pos.mpr hv.1;have hkpos:(0:ℝ) < k:=cast_pos.mpr hk;rw [div_le_div_iff₀ hMpos (by positivity)];have hmul:(j / k)*k ≤ j:=Nat.div_mul_le_self j k
     have : ((j / k : ℕ) : ℝ)*k ≤ j:=by exact_mod_cast hmul
     nlinarith
    exact le_trans hle ht1
  · have hle:(p14 (M*k) (j+1):ℝ) ≤ p14 M (j / k+1):=by
     rw [p15 hMk hj,p15 hv.1 hq_lt];push_cast;have hMpos:(0:ℝ) < M:=cast_pos.mpr hv.1;have hkpos:(0:ℝ) < k:=cast_pos.mpr hk;rw [div_le_div_iff₀ (by positivity) hMpos]
     have hlt:j < (j / k+1)*k:=by have:=Nat.lt_div_mul_add hk (a:=j);linarith [Nat.add_mul (j / k) 1 k]
     have : (j : ℝ)+1 ≤ ((j / k : ℕ)+1)*k:=by exact_mod_cast hlt
     nlinarith
    exact le_trans ht2 hle
 refine ⟨hgrid,?_⟩
 unfold p84
 have hsum:∀ n,n ≤ M ->∑ j∈Finset.range (n*k - 1),p77 ω (vs (j / k)) (vs ((j+1) / k)) =∑ i∈Finset.range (n - 1),p77 ω (vs i) (vs (i+1)):=by
  intro n hn
  induction n with
  | zero=>simp
  | succ n ih=>
   by_cases hn0:n=0
   · subst hn0;simp only [Nat.zero_add,one_mul,Nat.sub_self,range_zero,sum_empty];apply Finset.sum_eq_zero;intro j hj;have hj':j < k - 1:=Finset.mem_range.mp hj;have h1 : j / k=0:=Nat.div_eq_of_lt (by omega);have h2 : (j+1) / k=0:=Nat.div_eq_of_lt (by omega);rw [h1,h2,p78]
   · have hn_pos:0 < n:=Nat.pos_of_ne_zero hn0;have hnk_pos:0 < n*k:=Nat.mul_pos hn_pos hk
     have hsplit:(n+1)*k - 1=(n*k - 1)+k:=by rw [succ_mul];omega
     rw [hsplit,Finset.sum_range_add,ih (le_of_succ_le hn)]
     have hsub : n+1 - 1=(n - 1)+1:=by omega
     rw [hsub,sum_range_succ];congr 1;rw [show n - 1+1=n by omega]
     have hsum_k:∑ j∈Finset.range k,p77 ω (vs ((n*k - 1+j) / k)) (vs ((n*k - 1+j+1) / k)) =p77 ω (vs (n - 1)) (vs n):=by
      rw [Finset.sum_eq_single 0]
      · have h1:(n*k - 1) / k=n - 1:=by
         have hrew:n*k - 1=(k - 1)+(n - 1)*k:=by
          have : n=(n - 1)+1:=by omega
          conv_lhs=>rw [this,succ_mul]
          omega
         rw [hrew,Nat.add_mul_div_right _ _ hk,Nat.div_eq_of_lt (by omega),zero_add]
        have h2:(n*k - 1+0+1) / k=n:=by rw [Nat.add_zero,Nat.sub_add_cancel hnk_pos,Nat.mul_div_cancel _ hk]
        rw [Nat.add_zero,h1,h2]
      · intro j hj hj0;have hj':j < k:=Finset.mem_range.mp hj
        have h1:(n*k - 1+j) / k=n:=by
         have hrew : n*k - 1+j=(j - 1)+n*k:=by omega
         rw [hrew,Nat.add_mul_div_right _ _ hk,Nat.div_eq_of_lt (by omega),zero_add]
        have h2:(n*k - 1+j+1) / k=n:=by
         have hrew : n*k - 1+j+1=j+n*k:=by omega
         rw [hrew,Nat.add_mul_div_right _ _ hk,Nat.div_eq_of_lt hj',zero_add]
        rw [h1,h2,p78]
      · intro h0;exact (h0 (Finset.mem_range.mpr hk)).elim
     exact hsum_k
 exact hsum M le_rfl
private lemma p87 {v:ℕ} {K:Faces v} (hK:SC K)
 {ω:p75 K->ZMod 2} (hω:p80 ω)
 {a b:Fin v} (γ:Path (p44 hK a) (p44 hK b))
 {M1 M2:ℕ} {vs1 vs2:ℕ->Fin v}
 (h1:p83 γ.toContinuousMap M1 vs1) (h2:p83 γ.toContinuousMap M2 vs2) :
 p84 ω M1 vs1=p84 ω M2 vs2:=by
 have hm1:=p86 ω γ.toContinuousMap h1 h2.1;have hm2:=p86 ω γ.toContinuousMap h2 h1.1;rw [Nat.mul_comm] at hm2;rw [←hm1.2,←hm2.2];exact p85 hK hω γ hm1.1 hm2.1
private def p88 {v:ℕ} {K:Faces v} (hK:SC K)
 (ω:p75 K->ZMod 2) {a b:Fin v} (γ:Path (p44 hK a) (p44 hK b)):ZMod 2:=
 let h:=p68 γ.toContinuousMap
 p84 ω h.choose h.choose_spec.choose
private lemma p89 {v:ℕ} {K:Faces v} (hK:SC K)
 {ω:p75 K->ZMod 2} (hω:p80 ω)
 {a b:Fin v} (γ:Path (p44 hK a) (p44 hK b))
 {M:ℕ} {vs:ℕ->Fin v} (h:p83 γ.toContinuousMap M vs) :
 p88 hK ω γ=p84 ω M vs:=by
 unfold p88
 have hch:=(p68 γ.toContinuousMap).choose_spec.choose_spec;exact p87 hK hω γ ⟨hch.1,hch.2⟩ h
private lemma p90 {v:ℕ} {K:Faces v} (hK:SC K)
 {ω:p75 K->ZMod 2} (hω:p80 ω)
 {a b c:Fin v} (p:Path (p44 hK a) (p44 hK b))
 (q:Path (p44 hK b) (p44 hK c)) :
 p88 hK ω (p.trans q)=p88 hK ω p+p88 hK ω q:=by
 obtain ⟨Mp,vsp,hMp,hcovp⟩:=p68 p.toContinuousMap;obtain ⟨Mq,vsq,hMq,hcovq⟩:=p68 q.toContinuousMap;let M:=Mp*Mq;have hpM:=(p86 ω p.toContinuousMap ⟨hMp,hcovp⟩ hMq).1;have hqM:=(p86 ω q.toContinuousMap ⟨hMq,hcovq⟩ hMp).1;rw [Nat.mul_comm] at hqM;set vp:=fun j=>vsp (j / Mq);set vq:=fun j=>vsq (j / Mp);have hMpos:0 < M:=Nat.mul_pos hMp hMq;let vs:ℕ->Fin v:=fun i=>if i < M then vp i else vq (i - M)
 have hgrid_pq:p83 (p.trans q).toContinuousMap (2*M) vs:=by
  refine ⟨by omega,fun i hi t ht1 ht2=>?_⟩
  by_cases hiM:i < M
  · have ht_le:(t:ℝ) ≤ 1 / 2:=by
     have hle:(p14 (2*M) (i+1):ℝ) ≤ 1 / 2:=by
      rw [p15 (by omega) hi];push_cast;have hMposR:(0:ℝ) < M:=cast_pos.mpr hMpos;rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)];have:((i+1:ℕ):ℝ) ≤ M:=Nat.cast_le.mpr hiM
      push_cast at this;linarith
     exact le_trans ht2 hle
    change (p.trans q) t∈p52 K (vs i);rw [trans_apply,dif_pos ht_le,show vs i=vp i from if_pos hiM];refine hpM.2 i hiM _ ?_ ?_
    · rw [p15 (by omega) hi.le] at ht1;rw [p15 hMpos hiM.le]
      push_cast at ht1 ⊢
      change (i:ℝ) / M ≤ 2*(t:ℝ)
      have : (i : ℝ) / M=2*((i : ℝ) / (2*M)):=by ring
      linarith
    · rw [p15 (by omega) hi] at ht2;rw [p15 hMpos hiM]
      push_cast at ht2 ⊢
      change 2*(t:ℝ) ≤ ((i:ℝ)+1) / M
      have : ((i : ℝ)+1) / M=2*(((i : ℝ)+1) / (2*M)):=by ring
      linarith
  · have hiM' : M ≤ i:=by omega
    have ht_ge:1 / 2 ≤ (t:ℝ):=by
     have hle:1 / 2 ≤ (p14 (2*M) i:ℝ):=by rw [p15 (by omega) hi.le];push_cast;have hMposR:(0:ℝ) < M:=cast_pos.mpr hMpos;rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by positivity)];have:(M:ℝ) ≤ i:=Nat.cast_le.mpr hiM';linarith
     exact le_trans hle ht1
    change (p.trans q) t∈p52 K (vs i);rw [show vs i=vq (i - M) from if_neg hiM]
    by_cases hteq:(t:ℝ)=1 / 2
    · rw [trans_apply,dif_pos hteq.le]
      have h1 : (⟨2*(t : ℝ),by constructor <;> linarith [t.2.1]⟩ : I)=1:=by ext;change 2*(t:ℝ)=1;rw [hteq];ring
      rw [congrArg p h1,p.target,←q.source];refine hqM.2 (i - M) (by omega) 0 ?_ ?_
      · have hi_eq:i=M:=by
         rw [p15 (by omega) hi.le,hteq] at ht1;push_cast at ht1;have hMposR:(0:ℝ) < M:=cast_pos.mpr hMpos
         have:(i:ℝ) ≤ M:=by have:=(div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)).mp ht1;linarith
         have : i ≤ M:=by exact_mod_cast this
         omega
        subst hi_eq;simp [p16]
      · exact (p14 M (i - M+1)).2.1
    · have hgt : ¬ (t : ℝ) ≤ 1 / 2:=by push Not;exact lt_of_le_of_ne ht_ge (Ne.symm hteq)
      rw [trans_apply,dif_neg hgt];refine hqM.2 (i - M) (by omega) _ ?_ ?_
      · rw [p15 (by omega) hi.le] at ht1;rw [p15 hMpos (by omega)];have hsub:((i - M:ℕ):ℝ)=(i:ℝ) - M:=cast_sub hiM'
        push_cast at ht1 ⊢;rw [hsub]
        have hMposR:(0:ℝ) < M:=cast_pos.mpr hMpos;rw [div_le_iff₀ hMposR];have:=(div_le_iff₀ (by positivity : (0 : ℝ) < 2*M)).mp ht1;linarith
      · rw [p15 (by omega) hi] at ht2;rw [p15 hMpos (by omega)]
        push_cast at ht2 ⊢
        rw [cast_sub hiM'];have hMposR:(0:ℝ) < M:=cast_pos.mpr hMpos;rw [le_div_iff₀ hMposR];have:=(le_div_iff₀ (by positivity : (0 : ℝ) < 2*M)).mp ht2;linarith
 rw [p89 hK hω (p.trans q) hgrid_pq,p89 hK hω p hpM,p89 hK hω q hqM]
 unfold p84
 have hvp_end:vp (M - 1)=b:=by
  have hlt : M - 1 < M:=by omega
  have h1 : p14 M (M - 1+1)=1:=by rw [Nat.sub_add_cancel hMpos,p17 hMpos]
  have:=hpM.2 (M - 1) hlt 1 (p14 M (M - 1)).2.2 (by rw [h1]);exact (p55 hK b _).mp (by simpa [p.target] using this)
 have hvq_start:vq 0=b:=by have:=hqM.2 0 hMpos 0 (by simp [p16]) (by rw [p15 hMpos hMpos];positivity);exact (p55 hK b _).mp (by simpa [q.source] using this)
 have hsplit : 2*M - 1=(M - 1)+1+(M - 1):=by omega
 rw [hsplit,Finset.sum_range_add,sum_range_succ]
 have hseam:p77 ω (vs (M - 1)) (vs (M - 1+1))=0:=by
  have h1 : vs (M - 1)=vp (M - 1):=if_pos (by omega)
  have h2:vs (M - 1+1)=vq 0:=by dsimp [vs];rw [if_neg (by omega),show M - 1+1 - M=0 by omega]
  rw [h1,h2,hvp_end,hvq_start,p78]
 rw [hseam,add_zero];congr 1
 · apply sum_congr rfl;intro i hi;have hi':i < M - 1:=Finset.mem_range.mp hi;simp only [vs,if_pos (by omega : i < M),if_pos (by omega : i+1 < M)]
 · apply sum_congr rfl;intro i hi;have hi':i < M - 1:=Finset.mem_range.mp hi
   have h1:vs (M - 1+1+i)=vq i:=by dsimp [vs];rw [if_neg (by omega),show M - 1+1+i - M=i by omega]
   have h2:vs (M - 1+1+i+1)=vq (i+1):=by dsimp [vs];rw [if_neg (by omega),show M - 1+1+i+1 - M=i+1 by omega]
   rw [h1,h2]
private lemma p91 {v:ℕ} {K:Faces v} (hK:SC K)
 {ω:p75 K->ZMod 2} (hω:p80 ω)
 {a b:Fin v} {p q:Path (p44 hK a) (p44 hK b)} (h:p.Homotopic q) :
 p88 hK ω p=p88 hK ω q:=by
 obtain ⟨H⟩:=h
 have hcov:(Set.univ:Set (I×I))⊆⋃ u:Fin v,H ⁻¹' p52 K u:=by intro st _;obtain ⟨u,hu⟩:=p50 (H st);exact Set.mem_iUnion.mpr ⟨u,(p54 (H st) u).mpr hu⟩
 obtain ⟨δ,hδ,hleb⟩:=lebesgue_number_lemma_of_metric isCompact_univ
  (fun u:Fin v=>(p53 K u).preimage H.continuous) hcov
 obtain ⟨M0,hM0⟩:=exists_nat_gt (1 / δ);let M:=M0+1;have hMpos:0 < M:=Nat.succ_pos M0
 have hMsmall:1 / (M:ℝ) < δ:=by
  have hMposR:(0:ℝ) < M:=cast_pos.mpr hMpos;rw [div_lt_iff₀ hMposR]
  have : 1 / δ < (M : ℝ):=by simp only [M];push_cast;linarith
  linarith [(div_lt_iff₀ hδ).mp this]
 have hsq:∀ j < M,∀ i < M,∃ u:Fin v,∀ s t:I,(p14 M j:ℝ) ≤ s->(s:ℝ) ≤ p14 M (j+1) ->(p14 M i:ℝ) ≤ t->(t:ℝ) ≤ p14 M (i+1) ->H (s,t)∈p52 K u:=by
  intro j hj i hi;obtain ⟨u,hu⟩:=hleb (p14 M j,p14 M i) (Set.mem_univ _);refine ⟨u,fun s t hs1 hs2 ht1 ht2=>hu ?_⟩;rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff];constructor
  · rw [Subtype.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hs1)]
    have:(p14 M (j+1):ℝ) - (p14 M j:ℝ)=1 / (M:ℝ):=by rw [p15 hMpos hj,p15 hMpos hj.le];push_cast;ring
    linarith
  · rw [Subtype.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht1)]
    have:(p14 M (i+1):ℝ) - (p14 M i:ℝ)=1 / (M:ℝ):=by rw [p15 hMpos hi,p15 hMpos hi.le];push_cast;ring
    linarith
 have hv_ne:Nonempty (Fin v):=⟨a⟩;let vgrid:ℕ->ℕ->Fin v:=fun j i=>if h:j < M/\i < M then (hsq j h.1 i h.2).choose else a
 have hvgrid_mem:∀ j < M,∀ i < M,∀ s t:I,(p14 M j:ℝ) ≤ s->(s:ℝ) ≤ p14 M (j+1) ->(p14 M i:ℝ) ≤ t->(t:ℝ) ≤ p14 M (i+1) ->H (s,t)∈p52 K (vgrid j i):=by intro j hj i hi s t hs1 hs2 ht1 ht2;have hji:j < M/\i < M:=⟨hj,hi⟩;simp only [vgrid,dif_pos hji];exact (hsq j hj i hi).choose_spec s t hs1 hs2 ht1 ht2
 have hrow0:p83 p.toContinuousMap M (vgrid 0):=by refine ⟨hMpos,fun i hi t ht1 ht2=>?_⟩;have:=hvgrid_mem 0 hMpos i hi 0 t (by simp [p16]) (p14 M 1).2.1 ht1 ht2;simpa [H.map_zero_left t] using this
 have hrowL:p83 q.toContinuousMap M (vgrid (M - 1)):=by
  refine ⟨hMpos,fun i hi t ht1 ht2=>?_⟩
  have h1 : p14 M (M - 1+1)=1:=by rw [Nat.sub_add_cancel hMpos,p17 hMpos]
  have:=hvgrid_mem (M - 1) (by omega) i hi 1 t (p14 M (M - 1)).2.2 (by rw [h1]) ht1 ht2;simpa [H.map_one_left t] using this
 have hrow_eq:∀ j < M - 1,p84 ω M (vgrid j)=p84 ω M (vgrid (j+1)):=by
  intro j hj
  let slice:Path (p44 hK a) (p44 hK b):={
   toFun:=fun t=>H (p14 M (j+1),t)
   continuous_toFun:=H.continuous.comp (cCT.prodMk continuous_id)
   source':=(H.prop' (p14 M (j+1)) 0 (Or.inl rfl)).trans p.source
   target':=(H.prop' (p14 M (j+1)) 1 (Or.inr rfl)).trans p.target
  }
  have hgj:p83 slice.toContinuousMap M (vgrid j):=by
   refine ⟨hMpos,fun i hi t ht1 ht2=>?_⟩
   have hle:(p14 M j:ℝ) ≤ p14 M (j+1):=by rw [p15 hMpos (by omega),p15 hMpos (by omega)];gcongr;exact Nat.le_succ j
   exact hvgrid_mem j (by omega) i hi (p14 M (j+1)) t hle le_rfl ht1 ht2
  have hgj1:p83 slice.toContinuousMap M (vgrid (j+1)):=by
   refine ⟨hMpos,fun i hi t ht1 ht2=>?_⟩
   have hle:(p14 M (j+1):ℝ) ≤ p14 M (j+1+1):=by rw [p15 hMpos (by omega),p15 hMpos (by omega)];gcongr;exact Nat.le_succ _
   exact hvgrid_mem (j+1) (by omega) i hi (p14 M (j+1)) t le_rfl hle ht1 ht2
  exact p85 hK hω slice hgj hgj1
 have hchain:∀ m ≤ M - 1,p84 ω M (vgrid 0)=p84 ω M (vgrid m):=by
  intro m hm
  induction m with
  | zero=>rfl
  | succ m ih=>exact (ih (le_of_succ_le hm)).trans (hrow_eq m (by omega))
 rw [p89 hK hω p hrow0,p89 hK hω q hrowL];exact hchain (M - 1) le_rfl
private lemma p92 {v:ℕ} {K:Faces v} (hK:SC K)
 {ω:p75 K->ZMod 2} (hω:p80 ω)
 {a b:Fin v} (he:({a,b}:FV v)∈K) :
 p88 hK ω (p66 hK he)=p77 ω a b:=by
 let vs:ℕ->Fin v:=fun i=>if i=0 then a else b
 have hgrid:p83 (p66 hK he).toContinuousMap 2 vs:=by
  refine ⟨by norm_num,fun i hi t ht1 ht2=>?_⟩
  by_cases hi0:i=0
  · subst hi0
    have ht_le:(t:ℝ) ≤ 1 / 2:=by rw [p15 (by norm_num : 0 < 2) (by norm_num)] at ht2;norm_num at ht2;exact ht2
    change 0 < (1 - (t:ℝ))*(p44 hK a).1 a+(t:ℝ)*(p44 hK b).1 a;rw [p45,if_pos rfl];have hnn:0 ≤ (t:ℝ)*(p44 hK b).1 a:=mul_nonneg t.2.1 ((p44 hK b).2.1 a);linarith
  · have hi1 : i=1:=by omega
    subst hi1
    have ht_ge:1 / 2 ≤ (t:ℝ):=by rw [p15 (by norm_num : 0 < 2) (by norm_num)] at ht1;norm_num at ht1;exact ht1
    change 0 < (1 - (t:ℝ))*(p44 hK a).1 b+(t:ℝ)*(p44 hK b).1 b;rw [p45 hK b b,if_pos rfl];have hnn:0 ≤ (1 - (t:ℝ))*(p44 hK a).1 b:=mul_nonneg (sub_nonneg.mpr t.2.2) ((p44 hK a).2.1 b);linarith
 rw [p89 hK hω (p66 hK he) hgrid];simp [p84,vs]
private def p93 {v:ℕ} {K:Faces v} (hK:SC K) (v₀:Fin v)
 (ω:p75 K->ZMod 2) (hω:p80 ω):p3 (RK K) (p44 hK v₀) where
 toFun γ:=p88 hK ω γ
 map_trans p q:=p90 hK hω p q
 map_homotopic h:=p91 hK hω h
private lemma p94 {v:ℕ} {K:Faces v} (hK:SC K)
 (v₀:Fin v) (hconn:∀ u:Fin v,p70 K v₀ u) :
 2 ^ Nat.card (p75 K) ≤ 2 ^ (Nat.card (p76 K)+(v - 1))*Nat.card (p3 (RK K) (p44 hK v₀)):=by
 classical
 have hfinZ2:=(p73 hK v₀).1;let d1:(p75 K->ZMod 2)->(p76 K->ZMod 2):=fun ω t=>∑ e:p75 K,if e.1⊆t.1 then ω e else 0
 have hd1_add:∀ ω₁ ω₂,d1 (ω₁+ω₂)=d1 ω₁+d1 ω₂:=by intro ω₁ ω₂;funext t;simp only [d1,Pi.add_apply,←sum_add_distrib];apply sum_congr rfl;intro e _;split_ifs <;> simp
 let Z1:={ω:p75 K->ZMod 2 // p80 ω};let rep1:(p76 K->ZMod 2)->(p75 K->ZMod 2):=fun y=>if h:∃ ω,d1 ω=y then h.choose else 0
 let φ1:(p75 K->ZMod 2)->Z1×(p76 K->ZMod 2):=fun ω=>
  (⟨ω+rep1 (d1 ω),fun t=>by
   have hex1:∃ ω',d1 ω'=d1 ω:=⟨ω,rfl⟩
   have hrep:d1 (rep1 (d1 ω))=d1 ω:=by dsimp [rep1];rw [dif_pos hex1];exact hex1.choose_spec
   have hsum:=congrFun (hd1_add ω (rep1 (d1 ω))) t;rw [hrep] at hsum
   exact hsum.trans (CharTwo.add_self_eq_zero _)⟩,d1 ω)
 have hφ1_inj:Function.Injective φ1:=by
  intro ω₁ ω₂ heq;have h2:d1 ω₁=d1 ω₂:=congrArg Prod.snd heq;have h1:ω₁+rep1 (d1 ω₁)=ω₂+rep1 (d1 ω₂):=congrArg (fun p=>p.1.1) heq;rw [h2] at h1
  funext e
  have he:ω₁ e+rep1 (d1 ω₂) e=ω₂ e+rep1 (d1 ω₂) e:=congrFun h1 e
  calc ω₁ e=(ω₁ e+rep1 (d1 ω₂) e)+rep1 (d1 ω₂) e:=by rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
   _=(ω₂ e+rep1 (d1 ω₂) e)+rep1 (d1 ω₂) e:=by rw [he]
   _=ω₂ e:=by rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have hcard1:2 ^ Nat.card (p75 K) ≤ Nat.card Z1*2 ^ Nat.card (p76 K):=by
  calc 2 ^ Nat.card (p75 K)=Nat.card (p75 K->ZMod 2):=by simp [card_eq_fintype_card]
   _ ≤ Nat.card (Z1×(p76 K->ZMod 2)):=card_le_card_of_injective φ1 hφ1_inj
   _=Nat.card Z1*Nat.card (p76 K->ZMod 2):=card_prod _ _
   _=Nat.card Z1*2 ^ Nat.card (p76 K):=by simp [card_eq_fintype_card]
 let Φ:Z1->p3 (RK K) (p44 hK v₀):=fun ω=>p93 hK v₀ ω.1 ω.2
 have hΦ_add:∀ (ω₁ ω₂:Z1) (hadd:p80 (ω₁.1+ω₂.1)) (γ:Path (p44 hK v₀) (p44 hK v₀)),Φ ⟨ω₁.1+ω₂.1,hadd⟩ γ=Φ ω₁ γ+Φ ω₂ γ:=by
  intro ω₁ ω₂ hadd γ;obtain ⟨M,vs,hM,hcov⟩:=p68 γ.toContinuousMap;change p88 hK (ω₁.1+ω₂.1) γ=p88 hK ω₁.1 γ+p88 hK ω₂.1 γ;rw [p89 hK hadd γ ⟨hM,hcov⟩,p89 hK ω₁.2 γ ⟨hM,hcov⟩,p89 hK ω₂.2 γ ⟨hM,hcov⟩]
  unfold p84
  rw [←sum_add_distrib];apply sum_congr rfl;intro i _
  unfold p77;split_ifs <;> simp
 let Pot:={f:Fin v->ZMod 2 // f v₀=0}
 have hker_coboundary:∀ ω:Z1,(∀ γ,Φ ω γ=0) ->∃ f:Pot,∀ e:p75 K,∀ a b:Fin v,e.1={a,b}->ω.1 e=f.1 a+f.1 b:=by
  intro ω hzero
  let P (u:Fin v):Path (p44 hK v₀) (p44 hK u):=if h : u=v₀ then (Path.refl (p44 hK v₀)).cast rfl (by rw [h])
   else (p67 hK (hconn u).choose_spec.choose (hconn u).choose (hconn u).choose_spec.choose_spec.1).cast
    (by rw [(hconn u).choose_spec.choose_spec.2.1])
    (by rw [(hconn u).choose_spec.choose_spec.2.2])
  let f:Fin v->ZMod 2:=fun u=>p88 hK ω.1 (P u)
  have hf0:f v₀=0:=by
   change p88 hK ω.1 (P v₀)=0
   have hP0 : P v₀=Path.refl (p44 hK v₀):=by simp only [P,↓reduceDIte];rfl
   rw [hP0];exact hzero (Path.refl (p44 hK v₀))
  refine ⟨⟨f,hf0⟩,fun e a b hab=>?_⟩
  have hne:a≠b:=by intro h;subst h;have:=e.2.2;rw [hab] at this;simp at this
  have he_mem:({a,b}:FV v)∈K:=hab▸e.2.1;have hloop:=hzero (((P a).trans (p66 hK he_mem)).trans (P b).symm);change p88 hK ω.1 (((P a).trans (p66 hK he_mem)).trans (P b).symm)=0 at hloop;rw [p90 hK ω.2,p90 hK ω.2,p92 hK ω.2 he_mem] at hloop
  have hsymm:p88 hK ω.1 (P b).symm=f b:=by
   have ht:p88 hK ω.1 ((P b).trans (P b).symm)=0:=by rw [p91 hK ω.2 (Path.Homotopic.trans_symm (P b))];exact hzero (Path.refl (p44 hK v₀))
   rw [p90 hK ω.2] at ht
   calc p88 hK ω.1 (P b).symm=0+p88 hK ω.1 (P b).symm:=(zero_add _).symm
    _=(f b+f b)+p88 hK ω.1 (P b).symm:=by rw [CharTwo.add_self_eq_zero]
    _=f b+(f b+p88 hK ω.1 (P b).symm):=add_assoc _ _ _
    _=f b:=by rw [ht,add_zero]
  rw [hsymm] at hloop
  have hc_eq:p77 ω.1 a b=ω.1 e:=by
   unfold p77
   have hp:a≠b/\({a,b}:FV v)∈K:=⟨hne,he_mem⟩;rw [dif_pos hp];exact congrArg ω.1 (Subtype.ext hab.symm)
  rw [hc_eq] at hloop
  calc ω.1 e=0+ω.1 e:=(zero_add _).symm
   _=((f a+f b)+(f a+f b))+ω.1 e:=by rw [CharTwo.add_self_eq_zero]
   _=(f a+ω.1 e+f b)+(f a+f b):=by ring
   _=f a+f b:=by rw [hloop,zero_add]
 let rep2:p3 (RK K) (p44 hK v₀)->Z1:=fun χ=>if h : ∃ ω : Z1,Φ ω=χ then h.choose else ⟨0,fun t=>by simp⟩
 have hdiff_zero:∀ ω:Z1,∃ hadd:p80 (ω.1+(rep2 (Φ ω)).1),∀ γ,Φ ⟨ω.1+(rep2 (Φ ω)).1,hadd⟩ γ=0:=by
  intro ω
  have hadd:p80 (ω.1+(rep2 (Φ ω)).1):=fun t=>by
   have h1:=congrFun (hd1_add ω.1 (rep2 (Φ ω)).1) t;have hz1:d1 ω.1 t=0:=ω.2 t;have hz2:d1 (rep2 (Φ ω)).1 t=0:=(rep2 (Φ ω)).2 t;change d1 (ω.1+(rep2 (Φ ω)).1) t=0;rw [h1];simp [hz1,hz2]
  refine ⟨hadd,fun γ=>?_⟩;rw [hΦ_add ω (rep2 (Φ ω)) hadd γ];have hex2:∃ ω':Z1,Φ ω'=Φ ω:=⟨ω,rfl⟩
  have hrep:Φ (rep2 (Φ ω))=Φ ω:=by dsimp [rep2];rw [dif_pos hex2];exact hex2.choose_spec
  rw [hrep,CharTwo.add_self_eq_zero]
 let φ2:Z1->Pot×p3 (RK K) (p44 hK v₀):=fun ω=>((hker_coboundary ⟨ω.1+(rep2 (Φ ω)).1,(hdiff_zero ω).choose⟩ (hdiff_zero ω).choose_spec).choose,Φ ω)
 have hφ2_inj:Function.Injective φ2:=by
  intro ω₁ ω₂ heq;have h2:Φ ω₁=Φ ω₂:=congrArg Prod.snd heq;have h1:(φ2 ω₁).1=(φ2 ω₂).1:=congrArg Prod.fst heq;apply Subtype.ext;funext e;obtain ⟨a,b,_,hab⟩:=card_eq_two.mp e.2.2;have he1:=(hker_coboundary _ (hdiff_zero ω₁).choose_spec).choose_spec e a b hab;have he2:=(hker_coboundary _ (hdiff_zero ω₂).choose_spec).choose_spec e a b hab
  have hf_eq : (φ2 ω₁).1.1 a+(φ2 ω₁).1.1 b=(φ2 ω₂).1.1 a+(φ2 ω₂).1.1 b:=by rw [h1]
  have hsum_eq:ω₁.1 e+(rep2 (Φ ω₁)).1 e=ω₂.1 e+(rep2 (Φ ω₂)).1 e:=he1.trans (hf_eq.trans he2.symm);rw [h2] at hsum_eq
  calc ω₁.1 e=(ω₁.1 e+(rep2 (Φ ω₂)).1 e)+(rep2 (Φ ω₂)).1 e:=by rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
   _=(ω₂.1 e+(rep2 (Φ ω₂)).1 e)+(rep2 (Φ ω₂)).1 e:=by rw [hsum_eq]
   _=ω₂.1 e:=by rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have hcard_Pot:Nat.card Pot=2 ^ (v - 1):=by
  let ePot:Pot ≃ ({u:Fin v // u≠v₀}->ZMod 2):={
   toFun:=fun f u=>f.1 u.1
   invFun:=fun g=>⟨fun u=>if h : u=v₀ then 0 else g ⟨u,h⟩,by simp⟩
   left_inv:=fun f=>by
    apply Subtype.ext;funext u
    by_cases h:u=v₀
    · subst h;simp [f.2]
    · simp [h]
   right_inv:=fun g=>by funext u;simp [u.2]
  }
  rw [card_congr ePot,card_eq_fintype_card,card_fun,ZMod.card];congr 1;rw [Fintype.card_subtype_compl,card_fin,Fintype.card_unique]
 have hcard2:Nat.card Z1 ≤ 2 ^ (v - 1)*Nat.card (p3 (RK K) (p44 hK v₀)):=by
  calc Nat.card Z1 ≤ Nat.card (Pot×p3 (RK K) (p44 hK v₀)):=
        card_le_card_of_injective φ2 hφ2_inj
   _=Nat.card Pot*Nat.card (p3 (RK K) (p44 hK v₀)):=card_prod _ _
   _=2 ^ (v - 1)*Nat.card (p3 (RK K) (p44 hK v₀)):=by rw [hcard_Pot]
 calc 2 ^ Nat.card (p75 K)
       ≤ Nat.card Z1*2 ^ Nat.card (p76 K):=hcard1
  _ ≤ (2 ^ (v - 1)*Nat.card (p3 (RK K) (p44 hK v₀)))*2 ^ Nat.card (p76 K):=
       Nat.mul_le_mul_right _ hcard2
  _=2 ^ (Nat.card (p76 K)+(v - 1))*Nat.card (p3 (RK K) (p44 hK v₀)):=by rw [pow_add];ring
end SimplicialZ2Char
section LocalManifold
private lemma p95 {ε:ℝ} (hε:0 < ε) (x y:p42 ε) :
 Nonempty (Path x y):=by
 let rad (z:p42 ε):p42 ε:=
  ⟨(ε / (2*‖z.1‖)) • z.1,by
   have hnz:0 < ‖z.1‖:=norm_pos_iff.mpr z.2.2
   have hnorm:‖(ε / (2*‖z.1‖)) • z.1‖=ε / 2:=by
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    field_simp [hnz.ne']
   refine ⟨by rw [mem_ball_zero_iff,hnorm];linarith,fun h0=>by rw [h0,norm_zero] at hnorm;linarith⟩⟩
 have hseg:∀ z:p42 ε,Nonempty (Path z (rad z)):=fun z=>by
  have hnz:0 < ‖z.1‖:=norm_pos_iff.mpr z.2.2;have hzlt:‖z.1‖ < ε:=mem_ball_zero_iff.mp z.2.1
  refine ⟨{
   toFun:=fun t=>⟨((1 - (t:ℝ))+(t:ℝ)*(ε / (2*‖z.1‖))) • z.1,by
    have hc:0 < (1 - (t:ℝ))+(t:ℝ)*(ε / (2*‖z.1‖)):=by
     have h1 : 0 < ε / (2*‖z.1‖):=by positivity
     by_cases ht0:(t:ℝ)=0
     · rw [ht0];linarith
     · have:0 < (t:ℝ):=lt_of_le_of_ne t.2.1 (Ne.symm ht0)
       nlinarith [t.2.2]
    have hnorm:‖((1 - (t:ℝ))+(t:ℝ)*(ε / (2*‖z.1‖))) • z.1‖ =(1 - (t:ℝ))*‖z.1‖+(t:ℝ)*(ε / 2):=by
     rw [norm_smul,Real.norm_of_nonneg hc.le,add_mul,mul_assoc]
     have : ε / (2*‖z.1‖)*‖z.1‖=ε / 2:=by field_simp [hnz.ne']
     rw [this]
    refine ⟨by rw [mem_ball_zero_iff,hnorm];nlinarith [t.2.1,t.2.2],fun h0=>by rw [h0,norm_zero] at hnorm;nlinarith [t.2.1,t.2.2]⟩⟩
   continuous_toFun:=by refine Continuous.subtype_mk ?_ _;have ht:Continuous (fun t:I=>(t:ℝ)):=cSV;exact ((cCT.sub ht).add (ht.mul cCT)).smul cCT
   source':=by ext i;simp
   target':=by ext i;simp [rad]
  }⟩
 let toC (z:p42 ε):ℂ:=((z.1 0:ℂ)+(z.1 1:ℂ)*Complex.I) / (‖z.1‖:ℂ)
 have hnorm_toC:∀ z:p42 ε,‖toC z‖=1:=fun z=>by
  have hnz:‖z.1‖≠0:=norm_ne_zero_iff.mpr z.2.2
  have hn:‖(z.1 0:ℂ)+(z.1 1:ℂ)*Complex.I‖=‖z.1‖:=by
   have h1:‖(z.1 0:ℂ)+(z.1 1:ℂ)*Complex.I‖ ^ 2=(z.1 0) ^ 2+(z.1 1) ^ 2:=by rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply];simp [pow_two]
   have h2:‖z.1‖ ^ 2=(z.1 0) ^ 2+(z.1 1) ^ 2:=by rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two];simp [Real.norm_eq_abs]
   nlinarith [norm_nonneg ((z.1 0:ℂ)+(z.1 1:ℂ)*Complex.I),norm_nonneg z.1]
  rw [norm_div,hn,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),div_self hnz]
 let fromS1:S1->p42 ε:=fun w=>
  ⟨(ε / 2) • WithLp.toLp 2 ![w.1.re,w.1.im],by
   have hnorm_v:‖WithLp.toLp 2 ![w.1.re,w.1.im]‖=1:=by
    have hsq:‖WithLp.toLp 2 ![w.1.re,w.1.im]‖ ^ 2=1:=by rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two];simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Real.norm_eq_abs,sq_abs];have:=Complex.normSq_eq_norm_sq w.1;rw [w.2,Complex.normSq_apply] at this;nlinarith
    nlinarith [norm_nonneg (WithLp.toLp 2 ![w.1.re,w.1.im])]
   have hns:‖(ε / 2) • WithLp.toLp 2 ![w.1.re,w.1.im]‖=ε / 2:=by rw [norm_smul,Real.norm_of_nonneg (by linarith),hnorm_v,mul_one]
   exact ⟨by rw [mem_ball_zero_iff,hns];linarith,fun h0=>by rw [h0,norm_zero] at hns;linarith⟩⟩
 have hfrom_cont:Continuous fromS1:=by
  refine Continuous.subtype_mk ?_ _;have hre:Continuous (fun z:S1=>z.1.re):=Complex.continuous_re.comp cSV;have him:Continuous (fun z:S1=>z.1.im):=Complex.continuous_im.comp cSV
  have hv:Continuous (fun z:S1=>WithLp.toLp 2 ![z.1.re,z.1.im]):=
   (PiLp.continuous_toLp 2 (fun _:Fin 2=>ℝ)).comp
    (continuous_pi fun i=>by fin_cases i <;> simpa)
  exact (cCT:Continuous fun _:S1=>(ε / 2:ℝ)).smul hv
 have hfrom_eq:∀ z:p42 ε,fromS1 ⟨toC z,hnorm_toC z⟩=rad z:=fun z=>by
  ext i;have hnz:‖z.1‖≠0:=norm_ne_zero_iff.mpr z.2.2;fin_cases i
  · change (ε / 2)*(toC z).re=(ε / (2*‖z.1‖))*z.1 0;dsimp [toC];rw [Complex.div_ofReal_re];simp;ring
  · change (ε / 2)*(toC z).im=(ε / (2*‖z.1‖))*z.1 1;dsimp [toC];rw [Complex.div_ofReal_im];simp;ring
 have harc:∀ w:S1,Nonempty (Path (fromS1 p6) (fromS1 w)):=fun w=>by
  let α:Path p6 w:={
   toFun:=fun t=>⟨Complex.exp (((Complex.arg w.1:ℝ)*(t:ℝ):ℝ)*Complex.I),Complex.norm_exp_ofReal_mul_I _⟩
   continuous_toFun:=by
    refine Continuous.subtype_mk ?_ _;have ht:Continuous (fun t:I=>(t:ℝ)):=cSV
    fun_prop
   source':=by ext;simp [p6]
   target':=by ext;simp only [Set.Icc.coe_one,mul_one];have:=Complex.norm_mul_exp_arg_mul_I w.1;simpa [w.2] using this
  }
  exact ⟨α.map hfrom_cont⟩
 obtain ⟨px⟩:=hseg x;obtain ⟨py⟩:=hseg y;obtain ⟨ax⟩:=harc ⟨toC x,hnorm_toC x⟩;obtain ⟨ay⟩:=harc ⟨toC y,hnorm_toC y⟩;exact ⟨(px.trans ((ax.cast rfl (hfrom_eq x).symm).symm.trans (ay.cast rfl (hfrom_eq y).symm))).trans py.symm⟩
private lemma p96 {ε ε':ℝ} (hε:0 < ε) (hε'_pos:0 < ε') (hε'_lt:ε' < ε)
 (midMap:C(I×p42 ε',p42 ε))
 (hmid1:∀ z:p42 ε',(midMap (1,z)).1=z.1)
 (scaleMap:C(p42 ε,p42 ε'))
 (hscale:∀ w:p42 ε,(scaleMap w).1=(ε' / ε) • w.1) :
 ∃ H:C(I×p42 ε',p42 ε'),(∀ z:p42 ε',H (0,z)=scaleMap (midMap (0,z))) /\(∀ z:p42 ε',H (1,z)=z):=by
 let H:C(I×p42 ε',p42 ε'):={
  toFun:=fun ⟨s,z⟩=>
   if h:(s:ℝ) ≤ 1 / 2 then
    scaleMap (midMap (⟨2*(s : ℝ),by constructor <;> linarith [s.2.1]⟩,z))
   else
    ⟨((2 - 2*(s:ℝ))*(ε' / ε)+(2*(s:ℝ) - 1)) • z.1,by
     have hc_pos:0 < (2 - 2*(s:ℝ))*(ε' / ε)+(2*(s:ℝ) - 1):=by
      have hsc:0 < ε' / ε:=div_pos hε'_pos hε
      nlinarith [s.2.2]
     have hc_le1:(2 - 2*(s:ℝ))*(ε' / ε)+(2*(s:ℝ) - 1) ≤ 1:=by
      have hsc1:ε' / ε < 1:=(div_lt_one hε).mpr hε'_lt
      nlinarith [s.2.2]
     have hnorm:‖((2 - 2*(s:ℝ))*(ε' / ε)+(2*(s:ℝ) - 1)) • z.1‖ =((2 - 2*(s:ℝ))*(ε' / ε)+(2*(s:ℝ) - 1))*‖z.1‖:=by rw [norm_smul,Real.norm_of_nonneg hc_pos.le]
     have hzlt:‖z.1‖ < ε':=mem_ball_zero_iff.mp z.2.1
     refine ⟨by rw [mem_ball_zero_iff,hnorm];nlinarith [norm_nonneg z.1],fun h0=>z.2.2 (norm_eq_zero.mp (by rw [h0,norm_zero] at hnorm;nlinarith [norm_nonneg z.1]))⟩⟩
  continuous_toFun:=by
   let A:Set (I×p42 ε'):={p | (p.1:ℝ) ≤ 1 / 2};let B:Set (I×p42 ε'):={p | 1 / 2 ≤ (p.1:ℝ)};have hA:IsClosed A:=isClosed_Iic.preimage (cSV.comp continuous_fst);have hB:IsClosed B:=isClosed_Ici.preimage (cSV.comp continuous_fst)
   have hcov : A∪B=Set.univ:=by ext ⟨s,z⟩;simp [A,B,le_total]
   let fA:I×p42 ε'->p42 ε':=fun ⟨s,z⟩=>scaleMap (midMap (⟨min 1 (2*(s : ℝ)),⟨le_min zero_le_one (by linarith [s.2.1]),min_le_left _ _⟩⟩,z))
   let fB:I×p42 ε'->p42 ε':=fun ⟨s,z⟩=>
    ⟨((1 - max 0 (2*(s:ℝ) - 1))*(ε' / ε)+max 0 (2*(s:ℝ) - 1)) • z.1,by
     set u:=max (0:ℝ) (2*(s:ℝ) - 1);have hu0:0 ≤ u:=le_max_left _ _;have hu1 : u ≤ 1:=max_le zero_le_one (by linarith [s.2.2]);have hsc:0 < ε' / ε:=div_pos hε'_pos hε;have hsc1:ε' / ε < 1:=(div_lt_one hε).mpr hε'_lt
     have hc_pos:0 < (1 - u)*(ε' / ε)+u:=by
      by_cases h0:u=0
      · rw [h0];linarith
      · have:0 < u:=lt_of_le_of_ne hu0 (Ne.symm h0);nlinarith
     have hc_le1 : (1 - u)*(ε' / ε)+u ≤ 1:=by nlinarith
     have hnorm:‖((1 - u)*(ε' / ε)+u) • z.1‖=((1 - u)*(ε' / ε)+u)*‖z.1‖:=by rw [norm_smul,Real.norm_of_nonneg hc_pos.le]
     have hzlt:‖z.1‖ < ε':=mem_ball_zero_iff.mp z.2.1
     refine ⟨by rw [mem_ball_zero_iff,hnorm];nlinarith [norm_nonneg z.1],fun h0=>z.2.2 (norm_eq_zero.mp (by rw [h0,norm_zero] at hnorm;nlinarith [norm_nonneg z.1]))⟩⟩
   have hfA_cont:Continuous fA:=by
    refine scaleMap.continuous.comp (midMap.continuous.comp ((Continuous.subtype_mk ?_ _).prodMk continuous_snd));have hs:Continuous (fun p:I×p42 ε'=>(p.1:ℝ)):=cSV.comp continuous_fst
    fun_prop
   have hfB_cont:Continuous fB:=by
    refine Continuous.subtype_mk ?_ _;have hs:Continuous (fun p:I×p42 ε'=>(p.1:ℝ)):=cSV.comp continuous_fst
    have hu : Continuous (fun p : I×p42 ε'=>max (0 : ℝ) (2*(p.1 : ℝ) - 1)):=by fun_prop
    exact (((cCT.sub hu).mul cCT).add hu).smul
     (cSV.comp continuous_snd)
   rw [←continuousOn_univ,←hcov];refine ContinuousOn.union_of_isClosed ?_ ?_ hA hB
   · refine hfA_cont.continuousOn.congr fun ⟨s,z⟩ hs=>?_;have hs':(s:ℝ) ≤ 1 / 2:=hs;dsimp only [fA];rw [dif_pos hs'];exact congrArg (fun t : I=>scaleMap (midMap (t,z))) (Subtype.ext (min_eq_right (by linarith)).symm)
   · refine hfB_cont.continuousOn.congr fun ⟨s,z⟩ hs=>?_;have hs':1 / 2 ≤ (s:ℝ):=hs
     by_cases heq:(s:ℝ)=1 / 2
     · dsimp only [fB];rw [dif_pos heq.le];apply Subtype.ext;rw [hscale];have h1 : (⟨2*(s : ℝ),by constructor <;> linarith [s.2.1]⟩ : I)=1:=Subtype.ext (by change 2*(s : ℝ)=1;rw [heq];ring);rw [h1,hmid1 z];dsimp only;rw [heq];norm_num
     · have hgt : ¬ (s : ℝ) ≤ 1 / 2:=by push Not;exact lt_of_le_of_ne hs' (Ne.symm heq)
       dsimp only [fB];rw [dif_neg hgt];apply Subtype.ext;change ((2 - 2*(s:ℝ))*(ε' / ε)+(2*(s:ℝ) - 1)) • z.1 =((1 - max 0 (2*(s:ℝ) - 1))*(ε' / ε)+max 0 (2*(s:ℝ) - 1)) • z.1;rw [max_eq_right (by linarith)];congr 1;ring
 }
 refine ⟨H,fun z=>?_,fun z=>?_⟩
 · dsimp only [H,coe_mk];rw [dif_pos (by norm_num)];have h0 : (⟨2*((0 : I) : ℝ),by constructor <;> norm_num⟩ : I)=0:=Subtype.ext (by norm_num);exact congrArg (fun t:I=>scaleMap (midMap (t,z))) h0
 · apply Subtype.ext;dsimp only [H,coe_mk];rw [dif_neg (by norm_num)];change ((2 - 2*(1:ℝ))*(ε' / ε)+(2*(1:ℝ) - 1)) • z.1=z.1;norm_num
private lemma p97
 {X:Type} [MetricSpace X] (hloc:LE 2 X)
 {p:X} {S:Set X} (hS_open:IsOpen S) (hpS:p∈S)
 {L:Type} [TopologicalSpace L]
 (cone:{x:X // x∈S/\x≠p} ≃ₜ L×Set.Ioo (0:ℝ) 1)
 (tFn:S->ℝ) (ht0:tFn ⟨p,hpS⟩=0)
 (ht_eq:∀ x:{x:X // x∈S/\x≠p},tFn ⟨x.1,x.2.1⟩=(cone x).2.1)
 (tCont:Continuous tFn)
 (hdist:∀ x:{x:X // x∈S/\x≠p},dist x.1 p ≤ (cone x).2.1) :
 Nonempty L/\ConnectedSpace L /\
 ∀ y0:L,Finite (p3 L y0)/\Nat.card (p3 L y0)=2:=by
 obtain ⟨U,hU_open,hpU,⟨e0⟩⟩:=hloc p;let e:U ≃ₜ EuclideanSpace ℝ (Fin 2):=e0.trans (Homeomorph.subRight (e0 ⟨p,hpU⟩));have hep:e ⟨p,hpU⟩=0:=sub_self _;have hUS_open:IsOpen (e '' {u:U | u.1∈S}):=e.isOpenMap _ (hS_open.preimage cSV);have h0_US:(0:EuclideanSpace ℝ (Fin 2))∈e '' {u:U | u.1∈S}:=⟨⟨p,hpU⟩,hpS,hep⟩;obtain ⟨ε,hε,hball_US⟩:=Metric.isOpen_iff.mp hUS_open 0 h0_US;let W:Set X:=Subtype.val '' (e ⁻¹' ball 0 ε);have hW_open:IsOpen W:=hU_open.isOpenMap_subtype_val _ (isOpen_ball.preimage e.continuous);have hpW : p∈W:=⟨⟨p,hpU⟩,by simp [hep,hε],rfl⟩
 have hW_sub_S:W⊆S:=by
  rintro x ⟨u,hu,rfl⟩
  obtain ⟨u',hu',heq⟩:=hball_US hu;have:u'=u:=e.injective heq;exact this▸hu'
 obtain ⟨r,hr,hball_W⟩:=Metric.isOpen_iff.mp hW_open p hpW;let δ:ℝ:=min (1 / 2) r;have hδ_pos : 0 < δ:=lt_min (by norm_num) hr;have hδ_lt1 : δ < 1:=lt_of_le_of_lt (min_le_left _ _) (by norm_num);have hδ_le_r:δ ≤ r:=min_le_right _ _;let Vδ:Set X:=Subtype.val '' (tFn ⁻¹' Set.Iio δ);have hVδ_open:IsOpen Vδ:=hS_open.isOpenMap_subtype_val _ (isOpen_Iio.preimage tCont);have hpVδ : p∈Vδ:=⟨⟨p,hpS⟩,by show tFn ⟨p,hpS⟩ < δ;rw [ht0];exact hδ_pos,rfl⟩
 have hVδ_sub_W:Vδ⊆W:=by
  rintro x ⟨⟨x',hxS⟩,hlt,rfl⟩
  by_cases hxp:x'=p
  · subst hxp;exact hpW
  · have hlt':(cone ⟨x',hxS,hxp⟩).2.1 < δ:=by
     rw [←ht_eq ⟨x',hxS,hxp⟩];exact hlt
    exact hball_W (lt_of_le_of_lt (hdist ⟨x',hxS,hxp⟩) (lt_of_lt_of_le hlt' hδ_le_r))
 have hUVδ_open:IsOpen (e '' {u:U | u.1∈Vδ}):=e.isOpenMap _ (hVδ_open.preimage cSV);have h0_UVδ:(0:EuclideanSpace ℝ (Fin 2))∈e '' {u:U | u.1∈Vδ}:=⟨⟨p,hpU⟩,hpVδ,hep⟩;obtain ⟨ε0,hε0,hball_UVδ0⟩:=Metric.isOpen_iff.mp hUVδ_open 0 h0_UVδ;let ε':ℝ:=min (ε / 2) ε0;have hε'_pos : 0 < ε':=lt_min (by linarith) hε0;have hε'_lt : ε' < ε:=lt_of_le_of_lt (min_le_left _ _) (by linarith);have hball_UVδ:ball (0:EuclideanSpace ℝ (Fin 2)) ε'⊆e '' {u:U | u.1∈Vδ}:=(Metric.ball_subset_ball (min_le_right _ _)).trans hball_UVδ0
 have he_symm_mem_S:∀ z:p42 ε,(e.symm z.1).1∈S/\(e.symm z.1).1≠p:=by intro z;have hzW : (e.symm z.1).1∈W:=⟨e.symm z.1,by simp [z.2.1],rfl⟩;refine ⟨hW_sub_S hzW,fun h=>z.2.2 ?_⟩;have:e.symm z.1=⟨p,hpU⟩:=Subtype.ext h;have:=congrArg e this;simpa [hep] using this
 let rMap:C(p42 ε,L):={
  toFun:=fun z=>(cone ⟨(e.symm z.1).1,he_symm_mem_S z⟩).1
  continuous_toFun:=continuous_fst.comp (cone.continuous.comp
   (Continuous.subtype_mk (cSV.comp (e.symm.continuous.comp cSV)) _))
 }
 have hδ2_mem : δ / 2∈Set.Ioo (0 : ℝ) 1:=⟨by linarith,by linarith⟩
 have hcone_in_W:∀ (y:L) (t:Set.Ioo (0:ℝ) 1),t.1 < δ ->(cone.symm (y,t)).1∈W:=by
  intro y t ht;apply hVδ_sub_W;refine ⟨⟨(cone.symm (y,t)).1,(cone.symm (y,t)).2.1⟩,?_,rfl⟩
  show tFn ⟨(cone.symm (y,t)).1,(cone.symm (y,t)).2.1⟩ < δ
  rw [ht_eq (cone.symm (y,t)),cone.apply_symm_apply];exact ht
 have hW_sub_U : ∀ x∈W,x∈U:=by rintro x ⟨u,_,rfl⟩;exact u.2
 have he_W_ball:∀ x (hx:x∈W),e ⟨x,hW_sub_U x hx⟩∈ball 0 ε:=by rintro x ⟨u,hu,rfl⟩;exact hu
 let iMap:C(L,p42 ε):={
  toFun:=fun y=>
   let pt:=cone.symm (y,⟨δ / 2,hδ2_mem⟩);have hptW : pt.1∈W:=hcone_in_W y ⟨δ / 2,hδ2_mem⟩ (by linarith)
   ⟨e ⟨pt.1,hW_sub_U pt.1 hptW⟩,he_W_ball pt.1 hptW,fun h0=>pt.2.2 (by
    have:=e.injective (h0.trans hep.symm)
    exact congrArg Subtype.val this)⟩
  continuous_toFun:=by refine Continuous.subtype_mk ?_ _;refine e.continuous.comp (Continuous.subtype_mk ?_ _);exact cSV.comp (cone.symm.continuous.comp (continuous_id.prodMk cCT))
 }
 have hri:∀ y:L,rMap (iMap y)=y:=by
  intro y;change (cone ⟨(e.symm (e ⟨(cone.symm (y,⟨δ / 2,hδ2_mem⟩)).1,_⟩)).1,_⟩).1=y
  have h1:(e.symm (e ⟨(cone.symm (y,⟨δ / 2,hδ2_mem⟩)).1,hW_sub_U _ (hcone_in_W y ⟨δ / 2,hδ2_mem⟩ (by linarith))⟩)).1 =(cone.symm (y,⟨δ / 2,hδ2_mem⟩)).1:=by simp
  have h2:(⟨(e.symm (e ⟨(cone.symm (y,⟨δ / 2,hδ2_mem⟩)).1,_⟩)).1,he_symm_mem_S (iMap y)⟩:{x:X // x∈S/\x≠p})=cone.symm (y,⟨δ / 2,hδ2_mem⟩):=Subtype.ext h1;rw [h2,cone.apply_symm_apply]
 let z0_pt:EuclideanSpace ℝ (Fin 2):=WithLp.toLp 2 ![ε' / 2,0]
 have hz0_norm:‖z0_pt‖=ε' / 2:=by
  have hsq:‖z0_pt‖ ^ 2=(ε' / 2) ^ 2:=by rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two];simp [z0_pt,Matrix.cons_val_zero,Matrix.cons_val_one,Real.norm_eq_abs,abs_of_pos hε'_pos]
  nlinarith [norm_nonneg z0_pt]
 let z₀' : p42 ε':=⟨z0_pt,by rw [mem_ball_zero_iff,hz0_norm];linarith,fun h=>by rw [h,norm_zero] at hz0_norm;linarith⟩;let z₀ : p42 ε:=⟨z0_pt,by rw [mem_ball_zero_iff,hz0_norm];linarith,z₀'.2.2⟩;have hL_ne:Nonempty L:=⟨rMap z₀⟩
 have hL_pathConn:∀ y₁ y₂:L,Nonempty (Path y₁ y₂):=by intro y₁ y₂;obtain ⟨γ⟩:=p95 hε (iMap y₁) (iMap y₂);exact ⟨(γ.map rMap.continuous).cast (hri y₁).symm (hri y₂).symm⟩
 have hL_conn:ConnectedSpace L:=by
  have:Nonempty L:=hL_ne
  have hpc:IsPathConnected (Set.univ:Set L):=
   ⟨rMap z₀,Set.mem_univ _,fun y _=>by
    obtain ⟨γ⟩:=hL_pathConn (rMap z₀) y
    exact ⟨γ,fun _=>Set.mem_univ _⟩⟩
  exact { isPreconnected_univ:=hpc.isConnected.isPreconnected,toNonempty:=hL_ne }
 refine ⟨hL_ne,hL_conn,fun y0=>?_⟩;have hcard_ball:=p43 hε (iMap y0);have:Finite (p3 (p42 ε) (iMap y0)):=hcard_ball.1;let HidL:C(I×L,L):=⟨fun p=>p.2,continuous_snd⟩
 have hle2:Finite (p3 L y0)/\Nat.card (p3 L y0) ≤ 2:=by have h:=p3.m6 iMap rMap rfl (hri y0) HidL (fun y=>(hri y).symm) (fun _=>rfl);exact ⟨h.1,h.2.trans hcard_ball.2.le⟩
 have he_symm_Vδ:∀ z:p42 ε',(cone ⟨(e.symm z.1).1,he_symm_mem_S ⟨z.1,Metric.ball_subset_ball hε'_lt.le z.2.1,z.2.2⟩⟩).2.1 < δ:=by
  intro z;obtain ⟨u,huVδ,hueq⟩:=hball_UVδ z.2.1
  have hu_eq : e.symm z.1=u:=by rw [←hueq,e.symm_apply_apply]
  have hmem:(e.symm z.1).1∈Vδ:=hu_eq▸huVδ;obtain ⟨⟨x',hxS⟩,hlt,hxeq⟩:=hmem;have hne:(e.symm z.1).1≠p:=(he_symm_mem_S ⟨z.1,Metric.ball_subset_ball hε'_lt.le z.2.1,z.2.2⟩).2;have hne':x'≠p:=fun h=>hne (hxeq.symm.trans h)
  have hlt' : (cone ⟨x',hxS,hne'⟩).2.1 < δ:=by rw [←ht_eq ⟨x',hxS,hne'⟩];exact hlt
  have hsub:(⟨(e.symm z.1).1,he_symm_mem_S ⟨z.1,Metric.ball_subset_ball hε'_lt.le z.2.1,z.2.2⟩⟩ :
   {x:X // x∈S/\x≠p})=⟨x',hxS,hne'⟩:=Subtype.ext hxeq.symm
  rwa [hsub]
 let jMap:C(p42 ε',L):={
  toFun:=fun z=>rMap ⟨z.1,Metric.ball_subset_ball hε'_lt.le z.2.1,z.2.2⟩
  continuous_toFun:=rMap.continuous.comp (Continuous.subtype_mk cSV _)
 }
 let scaleMap:C(p42 ε,p42 ε'):={
  toFun:=fun w=>⟨(ε' / ε) • w.1,by
   have hsc:0 < ε' / ε:=div_pos hε'_pos hε
   have hnorm:‖(ε' / ε) • w.1‖=(ε' / ε)*‖w.1‖:=by rw [norm_smul,Real.norm_of_nonneg hsc.le]
   have hwlt:‖w.1‖ < ε:=mem_ball_zero_iff.mp w.2.1
   refine ⟨by rw [mem_ball_zero_iff,hnorm];rw [div_mul_eq_mul_div,div_lt_iff₀ hε];nlinarith,fun h0=>w.2.2 (norm_eq_zero.mp (by rw [h0,norm_zero] at hnorm;nlinarith [norm_nonneg w.1]))⟩⟩
  continuous_toFun:=continuous_induced_rng.mpr
   ((continuous_const_smul (ε' / ε)).comp cSV)
 }
 let kMap:C(L,p42 ε'):=scaleMap.comp iMap
 let midMap:I×p42 ε'->p42 ε:=fun ⟨s,z⟩=>
  let ct:=cone ⟨(e.symm z.1).1,he_symm_mem_S ⟨z.1,Metric.ball_subset_ball hε'_lt.le z.2.1,z.2.2⟩⟩
  let t_s:Set.Ioo (0:ℝ) 1:=⟨(1 - (s:ℝ))*(δ / 2)+(s:ℝ)*ct.2.1,by
   constructor
   · have hs0:(0:ℝ) ≤ s:=s.2.1;have hs1:(s:ℝ) ≤ 1:=s.2.2
     by_cases hsz:(s:ℝ)=0
     · rw [hsz];linarith
     · have:0 < (s:ℝ):=lt_of_le_of_ne hs0 (Ne.symm hsz)
       nlinarith [ct.2.2.1,hδ_pos]
   · by_cases hsz:(s:ℝ)=0
     · rw [hsz];linarith
     · have hs_pos:0 < (s:ℝ):=lt_of_le_of_ne s.2.1 (Ne.symm hsz);have:(s:ℝ)*ct.2.1 < (s:ℝ)*1:=mul_lt_mul_of_pos_left ct.2.2.2 hs_pos
       nlinarith [s.2.2,hδ_lt1,hδ_pos]⟩
  have ht_lt:t_s.1 < δ:=by
   have hct_lt:ct.2.1 < δ:=he_symm_Vδ z;have hs0:(0:ℝ) ≤ s:=s.2.1;have hs1:(s:ℝ) ≤ 1:=s.2.2;change (1 - (s:ℝ))*(δ / 2)+(s:ℝ)*ct.2.1 < δ
   by_cases hsz:(s:ℝ)=0
   · rw [hsz];linarith
   · have hs_pos:0 < (s:ℝ):=lt_of_le_of_ne hs0 (Ne.symm hsz);have:(s:ℝ)*ct.2.1 < (s:ℝ)*δ:=mul_lt_mul_of_pos_left hct_lt hs_pos
     nlinarith [hδ_pos]
  let pt:=cone.symm (ct.1,t_s);have hptW:pt.1∈W:=hcone_in_W ct.1 t_s ht_lt
  ⟨e ⟨pt.1,hW_sub_U pt.1 hptW⟩,he_W_ball pt.1 hptW,fun h0=>pt.2.2 (by
   have:=e.injective (h0.trans hep.symm)
   exact congrArg Subtype.val this)⟩
 have hmid_cont:Continuous midMap:=by
  refine Continuous.subtype_mk ?_ _;refine e.continuous.comp (Continuous.subtype_mk ?_ _);refine cSV.comp (cone.symm.continuous.comp ?_)
  have hct_cont:Continuous (fun sz:I×p42 ε'=>
   cone ⟨(e.symm sz.2.1).1,he_symm_mem_S ⟨sz.2.1,Metric.ball_subset_ball hε'_lt.le sz.2.2.1,sz.2.2.2⟩⟩):=
   cone.continuous.comp (Continuous.subtype_mk
    (cSV.comp (e.symm.continuous.comp (cSV.comp continuous_snd))) _)
  refine (continuous_fst.comp hct_cont).prodMk (Continuous.subtype_mk ?_ _);have hs:Continuous (fun sz:I×p42 ε'=>(sz.1:ℝ)):=cSV.comp continuous_fst
  have ht:Continuous (fun sz:I×p42 ε'=>
   (cone ⟨(e.symm sz.2.1).1,he_symm_mem_S ⟨sz.2.1,Metric.ball_subset_ball hε'_lt.le sz.2.2.1,sz.2.2.2⟩⟩).2.1):=
   cSV.comp (continuous_snd.comp hct_cont)
  exact ((cCT.sub hs).mul cCT).add (hs.mul ht)
 have hmid0:∀ z:p42 ε',midMap (0,z)=iMap (jMap z):=by intro z;ext;simp [midMap,iMap,jMap,rMap]
 have hmid1:∀ z:p42 ε',(midMap (1,z)).1=z.1:=by
  intro z;set ct:=cone ⟨(e.symm z.1).1,he_symm_mem_S ⟨z.1,Metric.ball_subset_ball hε'_lt.le z.2.1,z.2.2⟩⟩
  have ht1_eq : (⟨(1 - (1 : ℝ))*(δ / 2)+(1 : ℝ)*ct.2.1,by simp⟩ : Set.Ioo (0 : ℝ) 1)=ct.2:=by ext;simp
  have hpt_eq : (cone.symm (ct.1,⟨(1 - (1 : ℝ))*(δ / 2)+(1 : ℝ)*ct.2.1,by simp⟩)).1 =(e.symm z.1).1:=by rw [ht1_eq];exact congrArg Subtype.val (cone.symm_apply_apply _)
  dsimp only [midMap];exact (congrArg e (Subtype.ext hpt_eq)).trans (e.apply_symm_apply z.1)
 let midC:C(I×p42 ε',p42 ε):=⟨midMap,hmid_cont⟩;obtain ⟨H,hH0,hH1⟩:=p96 hε hε'_pos hε'_lt midC hmid1 scaleMap (fun _=>rfl)
 have hL_fin_j:Finite (p3 L (jMap z₀')):=by obtain ⟨α⟩:=hL_pathConn y0 (jMap z₀');have:Finite (p3 L y0):=hle2.1;exact Finite.of_equiv _ (p3.m4 α)
 have hbij:Function.Bijective (p3.m3 (kMap.comp jMap) rfl :
  p3 (p42 ε') (kMap (jMap z₀'))->p3 (p42 ε') z₀'):=by
  refine p3.m5 (kMap.comp jMap) H ?_ hH1;intro z;exact (hH0 z).trans (congrArg scaleMap (hmid0 z))
 have hinj_k:Function.Injective (p3.m3 kMap rfl :
  p3 (p42 ε') (kMap (jMap z₀'))->p3 L (jMap z₀')):=by
  intro a b hab;apply hbij.1;apply p3.ext;intro p;have h:=congrArg (fun χ:p3 L (jMap z₀')=>χ (p.map jMap.continuous)) hab
  have hpm:(p.map jMap.continuous).map kMap.continuous=p.map (kMap.comp jMap).continuous:=by ext t;rfl
  simpa [p3.m3,hpm] using h
 have hge2:2 ≤ Nat.card (p3 L (jMap z₀')):=by have hcard_w0:Nat.card (p3 (p42 ε') (kMap (jMap z₀')))=2:=(p43 hε'_pos (kMap (jMap z₀'))).2;have hle:=card_le_card_of_injective _ hinj_k;omega
 obtain ⟨α⟩:=hL_pathConn y0 (jMap z₀');have heq_card:Nat.card (p3 L y0)=Nat.card (p3 L (jMap z₀')):=card_congr (p3.m4 α);exact ⟨hle2.1,by omega⟩
private lemma p98 {v:ℕ} {K:Faces v} (hK:SC K)
 [ConnectedSpace (RK K)] (u w:Fin v):p70 K u w:=by
 classical
 let A:Set (RK K):=⋃ z∈{z:Fin v | p70 K u z},p52 K z;let B:Set (RK K):=⋃ z∈{z:Fin v | ¬ p70 K u z},p52 K z;have hA_open:IsOpen A:=isOpen_biUnion fun z _=>p53 K z;have hB_open:IsOpen B:=isOpen_biUnion fun z _=>p53 K z
 have hAB_disj:Disjoint A B:=by
  rw [Set.disjoint_left]
  rintro x hxA hxB
  simp only [A,B,Set.mem_iUnion,Set.mem_ofPred_eq] at hxA hxB;obtain ⟨z1,hz₁,hx1⟩:=hxA;obtain ⟨z2,hz₂,hx2⟩:=hxB
  have hpair:({z1,z2}:FV v)∈K:=
   hK.2.1 (p46 x) (p49 hK x) _ (fun a ha=>by
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha;rcases ha with rfl | rfl
    · exact (p54 x _).mp hx1
    · exact (p54 x _).mp hx2)
  exact hz₂ (p72 hz₁ hpair)
 have hAB_cover:A∪B=Set.univ:=by
  ext x;simp only [Set.mem_union,Set.mem_univ,iff_true];obtain ⟨z,hz⟩:=p50 x
  by_cases hr:p70 K u z
  · left;exact Set.mem_biUnion hr ((p54 x z).mpr hz)
  · right;exact Set.mem_biUnion hr ((p54 x z).mpr hz)
 have hA_clopen:IsClopen A:=by
  refine ⟨?_,hA_open⟩
  have hcompl:Aᶜ=B:=by
   ext x;constructor
   · intro hx;rcases (Set.mem_union _ _ _).mp (by rw [hAB_cover];trivial) with h | h
     · exact (hx h).elim
     · exact h
   · intro hxB hxA;exact Set.disjoint_left.mp hAB_disj hxA hxB
  exact isOpen_compl_iff.mp (hcompl▸hB_open)
 have hA_ne:A.Nonempty:=⟨p44 hK u,Set.mem_biUnion (p71 K u)
  ((p55 hK u u).mpr rfl)⟩
 have hA_univ:A=Set.univ:=hA_clopen.eq_univ hA_ne
 have hwA : p44 hK w∈A:=by rw [hA_univ];trivial
 simp only [A,Set.mem_iUnion,Set.mem_ofPred_eq] at hwA;obtain ⟨z,hz,hzw⟩:=hwA;have heq:z=w:=(p55 hK w z).mp hzw;exact heq▸hz
private lemma p99 {v:ℕ} {K:Faces v} {x y:RK K} {t:ℝ} (ht:0 ≤ t)
 (h:∀ i:Fin v,|x.1 i - y.1 i| ≤ t):dist x y ≤ t:=by
 change dist x.1 y.1 ≤ t;rw [dist_pi_le_iff ht];intro i;rw [Real.dist_eq];exact h i
private lemma p100 {v:ℕ} {K:Faces v} (hK:SC K)
 (hloc:LE 2 (RK K)) :
 ∀ s∈K,s.card ≤ 3:=by
 classical
 by_contra h;push Not at h;let Kfin:Finset (FV v):=FU.filter (fun s=>s∈K)
 have hKfin_ne:Kfin.Nonempty:=by obtain ⟨s,hs,_⟩:=h;exact ⟨s,mem_filter.mpr ⟨Finset.mem_univ _,hs⟩⟩
 obtain ⟨s,hs_mem,hs_max⟩:=Finset.exists_max_image Kfin Finset.card hKfin_ne;have hsK:s∈K:=(mem_filter.mp hs_mem).2
 have hs_ge4:4 ≤ s.card:=by obtain ⟨s0,hs0K,hs0_gt⟩:=h;have hle:=hs_max s0 (mem_filter.mpr ⟨Finset.mem_univ _,hs0K⟩);omega
 set m:=s.card
 have hm_pos : 0 < m:=by omega
 have hmR_pos:(0:ℝ) < m:=cast_pos.mpr hm_pos;have hs_ne:s.Nonempty:=card_pos.mp hm_pos
 let p:RK K:=⟨fun i=>if i∈s then 1 / (m:ℝ) else 0,by
  refine ⟨fun i=>by dsimp only;split_ifs <;> positivity,?_,s,hsK,fun i hi=>by dsimp only;exact if_neg hi⟩;rw [Finset.sum_ite,Finset.sum_const_zero,add_zero,sum_const,nsmul_eq_mul]
  have hfilt : FU.filter (fun i : Fin v=>i∈s)=s:=by ext i;simp
  rw [hfilt];change (m:ℝ)*(1 / (m:ℝ))=1;field_simp [hmR_pos.ne']⟩
 let S:Set (RK K):=⋂ i∈s,p52 K i;have hS_open:IsOpen S:=isOpen_biInter_finset fun i _=>p53 K i
 have hpS:p∈S:=by simp only [S,Set.mem_iInter,p52,Set.mem_ofPred_eq];intro i hi;change 0 < if i∈s then 1 / (m:ℝ) else 0;rw [if_pos hi];positivity
 have hsupp_eq:∀ x∈S,p46 x=s:=by
  intro x hx
  have hsub:s⊆p46 x:=fun i hi=>by
   have hx':x∈p52 K i:=by simp only [S,Set.mem_iInter] at hx;exact hx i hi
   exact (p54 x i).mp hx'
  have hle:=hs_max (p46 x) (mem_filter.mpr ⟨Finset.mem_univ _,p49 hK x⟩);exact (Finset.eq_of_subset_of_card_le hsub hle).symm
 let eS:Fin m ≃ s:=(equivFinOfCardEq (card_coe s)).symm;let Kbd:Faces m:={t:FV m | t.card < m}
 have hKbd:SC Kbd:=by refine ⟨by simpa [Kbd] using hm_pos,fun t ht t' hsub=>lt_of_le_of_lt (Finset.card_le_card hsub) ht,fun j=>by show ({j} : FV m).card < m;simp;omega⟩
 let μ (x:RK K):ℝ:=s.inf' hs_ne (fun i=>x.1 i);have hμ_le:∀ x (i:Fin v),i∈s->μ x ≤ x.1 i:=fun x i hi=>Finset.inf'_le _ hi
 have hμ_att:∀ x,∃ i∈s,x.1 i=μ x:=fun x=>by
  obtain ⟨i,hi,heq⟩:=Finset.exists_mem_eq_inf' hs_ne (fun i=>x.1 i);exact ⟨i,hi,heq.symm⟩
 have hμ_pos:∀ x∈S,0 < μ x:=fun x hx=>by
  obtain ⟨i,hi,heq⟩:=hμ_att x;rw [←heq];simp only [S,Set.mem_iInter,p52,Set.mem_ofPred_eq] at hx;exact hx i hi
 have hsum_s:∀ x∈S,∑ i∈s,x.1 i=1:=fun x hx=>by
  calc ∑ i∈s,x.1 i=∑ i:Fin v,x.1 i:=Finset.sum_subset (Finset.subset_univ s) fun i _ his=>p48 x (by rw [hsupp_eq x hx];exact his)
   _=1:=x.2.2.1
 have hmμ_le:∀ x∈S,(m:ℝ)*μ x ≤ 1:=fun x hx=>by
  calc (m : ℝ)*μ x=∑ _i∈s,μ x:=by rw [sum_const,nsmul_eq_mul]
   _ ≤ ∑ i∈s,x.1 i:=sum_le_sum fun i hi=>hμ_le x i hi
   _=1:=hsum_s x hx
 have hmμ_lt:∀ x∈S,x≠p->(m:ℝ)*μ x < 1:=by
  intro x hx hne;apply lt_of_le_of_ne (hmμ_le x hx);intro heq;apply hne;ext i
  by_cases his:i∈s
  · have hsum_diff:∑ j∈s,(x.1 j - μ x)=0:=by
     rw [Finset.sum_sub_distrib,hsum_s x hx,sum_const,nsmul_eq_mul,heq,sub_self]
    have hterm0:x.1 i - μ x=0:=(Finset.sum_eq_zero_iff_of_nonneg fun j hj=>sub_nonneg.mpr (hμ_le x j hj)).mp hsum_diff i his;change x.1 i=if i∈s then 1 / (m:ℝ) else 0;rw [if_pos his]
    have hμ_val : μ x=1 / (m : ℝ):=by field_simp [hmR_pos.ne'];linarith
    linarith
  · change x.1 i=if i∈s then 1 / (m:ℝ) else 0;rw [if_neg his];exact p48 x (by rw [hsupp_eq x hx];exact his)
 have hμ_cont:Continuous μ:=by
  have hinf_cont:∀ (A:FV v) (hA:A.Nonempty),Continuous (fun x:RK K=>A.inf' hA (fun i=>x.1 i)):=by
   intro A
   induction A using Finset.cons_induction with
   | empty=>intro hA;exact (Finset.not_nonempty_empty hA).elim
   | cons a B ha ih=>
    intro hA
    by_cases hB:B.Nonempty
    · have heq:(fun x:RK K=>(Finset.cons a B ha).inf' hA (fun i=>x.1 i)) =fun x=>min (x.1 a) (B.inf' hB (fun i=>x.1 i)):=by
       funext x;rw [Finset.inf'_cons hB]
      rw [heq];exact ((continuous_apply a).comp cSV).min (ih hB)
    · have hB0:B=∅:=Finset.not_nonempty_iff_eq_empty.mp hB;subst hB0
      have heq:(fun x:RK K=>(Finset.cons a ∅ ha).inf' hA (fun i=>x.1 i)) =fun x=>x.1 a:=by funext x;simp
      rw [heq];exact (continuous_apply a).comp cSV
  exact hinf_cont s hs_ne
 let toCone:{x:RK K // x∈S/\x≠p}->RK Kbd×Set.Ioo (0:ℝ) 1:=fun x=>
  let t:=1 - (m:ℝ)*μ x.1;have ht0:0 < t:=sub_pos.mpr (hmμ_lt x.1 x.2.1 x.2.2)
  have ht1 : t < 1:=by linarith [mul_pos hmR_pos (hμ_pos x.1 x.2.1)]
  let y:RK Kbd:=⟨fun j=>(x.1.1 (eS j).1 - μ x.1) / t,by
   refine ⟨fun j=>div_nonneg (sub_nonneg.mpr (hμ_le x.1 _ (eS j).2)) ht0.le,?_,?_⟩
   · rw [←Finset.sum_div,Finset.sum_sub_distrib,sum_const,card_univ,card_fin,nsmul_eq_mul]
     have hsum_e:∑ j:Fin m,x.1.1 (eS j).1=1:=by
      calc ∑ j:Fin m,x.1.1 (eS j).1=∑ a:s,x.1.1 a.1:=Equiv.sum_comp eS (fun a:s=>x.1.1 a.1)
       _=∑ i∈s,x.1.1 i:=Finset.sum_coe_sort s (fun i=>x.1.1 i)
       _=1:=hsum_s x.1 x.2.1
     rw [hsum_e];exact div_self ht0.ne'
   · obtain ⟨i₀,hi₀,hμi₀⟩:=hμ_att x.1;let j₀:Fin m:=eS.symm ⟨i₀,hi₀⟩;refine ⟨FU.erase j₀,?_,fun j hj=>?_⟩
     · show (FU.erase j₀).card < m
       rw [card_erase_of_mem (Finset.mem_univ _),card_univ,card_fin];omega
     · have hj_eq:j=j₀:=by
        by_contra hne;exact hj (mem_erase.mpr ⟨hne,Finset.mem_univ _⟩)
       subst hj_eq
       have hej : (eS j₀).1=i₀:=by simp [j₀]
       dsimp only;rw [hej,hμi₀,sub_self,zero_div]⟩
  (y,⟨t,ht0,ht1⟩)
 let fromCone:RK Kbd×Set.Ioo (0:ℝ) 1->{x:RK K // x∈S/\x≠p}:=fun ⟨y,t⟩=>
  let x:RK K:=⟨fun i=>
   if hi:i∈s then (1 - t.1) / (m:ℝ)+t.1*y.1 (eS.symm ⟨i,hi⟩) else 0,by
   refine ⟨fun i=>?_,?_,s,hsK,fun i hi=>by dsimp only;exact dif_neg hi⟩
   · dsimp only;split_ifs
     · exact add_nonneg (div_nonneg (sub_nonneg.mpr t.2.2.le) hmR_pos.le) (mul_nonneg t.2.1.le (y.2.1 _))
     · exact le_rfl
   · have hsum_s_only:(∑ i:Fin v,if hi:i∈s then (1 - t.1) / (m:ℝ)+t.1*y.1 (eS.symm ⟨i,hi⟩) else 0) =∑ i∈s,(if hi:i∈s then (1 - t.1) / (m:ℝ)+t.1*y.1 (eS.symm ⟨i,hi⟩) else 0):=(Finset.sum_subset (Finset.subset_univ s) fun i _ hi=>dif_neg hi).symm;rw [hsum_s_only,←Finset.sum_coe_sort s]
     have hsum_e:(∑ a:s,if hi:a.1∈s then (1 - t.1) / (m:ℝ)+t.1*y.1 (eS.symm ⟨a.1,hi⟩) else 0) =∑ j:Fin m,((1 - t.1) / (m:ℝ)+t.1*y.1 j):=by refine (Equiv.sum_comp eS _).symm.trans ?_;apply sum_congr rfl;intro j _;rw [dif_pos (eS j).2,eS.symm_apply_apply j]
     rw [hsum_e,sum_add_distrib,sum_const,card_univ,card_fin,nsmul_eq_mul,←mul_sum,y.2.2.1,mul_one]
     field_simp [hmR_pos.ne'];ring⟩
  have hxS:x∈S:=by simp only [S,Set.mem_iInter,p52,Set.mem_ofPred_eq];intro i hi;change 0 < if hi':i∈s then (1 - t.1) / (m:ℝ)+t.1*y.1 (eS.symm ⟨i,hi'⟩) else 0;rw [dif_pos hi];have h1:0 < (1 - t.1) / (m:ℝ):=div_pos (sub_pos.mpr t.2.2) hmR_pos;have h2:0 ≤ t.1*y.1 (eS.symm ⟨i,hi⟩):=mul_nonneg t.2.1.le (y.2.1 _);linarith
  have hx_ne:x≠p:=by
   intro heq
   have hex0:∃ j₀:Fin m,y.1 j₀=0:=by
    by_contra hall;push Not at hall
    have huniv:p46 y=FU:=by ext j;simp only [p47,Finset.mem_univ,iff_true];exact lt_of_le_of_ne (y.2.1 j) (Ne.symm (hall j))
    have hlt:(p46 y).card < m:=p49 hKbd y;rw [huniv,card_univ,card_fin] at hlt;omega
   obtain ⟨j₀,hj₀⟩:=hex0;have hval:=congrArg (fun z:RK K=>z.1 (eS j₀).1) heq;change (if hi:(eS j₀).1∈s then (1 - t.1) / (m:ℝ)+t.1*y.1 (eS.symm ⟨(eS j₀).1,hi⟩) else 0) =(if (eS j₀).1∈s then 1 / (m:ℝ) else 0) at hval;rw [dif_pos (eS j₀).2,if_pos (eS j₀).2] at hval;have heq_j:eS.symm ⟨(eS j₀).1,(eS j₀).2⟩=j₀:=eS.symm_apply_apply j₀;rw [heq_j,hj₀,mul_zero,add_zero] at hval
   have:1 - t.1=1:=by
    have:=congrArg (·*(m:ℝ)) hval
    field_simp [hmR_pos.ne'] at this;linarith
   linarith [t.2.1]
  ⟨x,hxS,hx_ne⟩
 have hμ_fromCone:∀ (y:RK Kbd) (t:Set.Ioo (0:ℝ) 1),μ (fromCone (y,t)).1=(1 - t.1) / (m:ℝ):=by
  intro y t
  have hex0:∃ j₀:Fin m,y.1 j₀=0:=by
   by_contra hall;push Not at hall
   have huniv:p46 y=FU:=by ext j;simp only [p47,Finset.mem_univ,iff_true];exact lt_of_le_of_ne (y.2.1 j) (Ne.symm (hall j))
   have hlt:(p46 y).card < m:=p49 hKbd y;rw [huniv,card_univ,card_fin] at hlt;omega
  obtain ⟨j₀,hj₀⟩:=hex0;apply le_antisymm
  · calc μ (fromCone (y,t)).1 ≤ (fromCone (y,t)).1.1 (eS j₀).1:=hμ_le _ _ (eS j₀).2
     _=(1 - t.1) / (m:ℝ):=by change (if hi:(eS j₀).1∈s then (1 - t.1) / (m:ℝ)+t.1*y.1 (eS.symm ⟨(eS j₀).1,hi⟩) else 0)=_;rw [dif_pos (eS j₀).2,eS.symm_apply_apply j₀,hj₀,mul_zero,add_zero]
  · apply Finset.le_inf';intro i hi;change (1 - t.1) / (m:ℝ) ≤ (if hi':i∈s then (1 - t.1) / (m:ℝ)+t.1*y.1 (eS.symm ⟨i,hi'⟩) else 0);rw [dif_pos hi];linarith [mul_nonneg t.2.1.le (y.2.1 (eS.symm ⟨i,hi⟩))]
 let cone:{x:RK K // x∈S/\x≠p} ≃ₜ RK Kbd×Set.Ioo (0:ℝ) 1:={
  toFun:=toCone
  invFun:=fromCone
  left_inv:=fun x=>by
   apply Subtype.ext;ext i;change (if hi:i∈s then (1 - (1 - (m:ℝ)*μ x.1)) / (m:ℝ) +(1 - (m:ℝ)*μ x.1)*((x.1.1 (eS (eS.symm ⟨i,hi⟩)).1 - μ x.1) / (1 - (m:ℝ)*μ x.1)) else 0)=x.1.1 i
   by_cases hi:i∈s
   · rw [dif_pos hi];have hei:(eS (eS.symm ⟨i,hi⟩)).1=i:=congrArg Subtype.val (eS.apply_symm_apply ⟨i,hi⟩);rw [hei];have ht0:1 - (m:ℝ)*μ x.1≠0:=(sub_pos.mpr (hmμ_lt x.1 x.2.1 x.2.2)).ne'
     field_simp [hmR_pos.ne',ht0];ring
   · rw [dif_neg hi];exact (p48 x.1 (by rw [hsupp_eq x.1 x.2.1];exact hi)).symm
  right_inv:=fun ⟨y,t⟩=>by
   have hμ:=hμ_fromCone y t
   have ht_eq:1 - (m:ℝ)*μ (fromCone (y,t)).1=t.1:=by rw [hμ];field_simp [hmR_pos.ne'];ring
   apply Prod.ext
   · ext j
     change ((fromCone (y,t)).1.1 (eS j).1 - μ (fromCone (y,t)).1) /
      (1 - (m:ℝ)*μ (fromCone (y,t)).1)=y.1 j
     rw [ht_eq,hμ]
     have hval:(fromCone (y,t)).1.1 (eS j).1=(1 - t.1) / (m:ℝ)+t.1*y.1 j:=by change (if hi:(eS j).1∈s then (1 - t.1) / (m:ℝ)+t.1*y.1 (eS.symm ⟨(eS j).1,hi⟩) else 0)=_;rw [dif_pos (eS j).2,eS.symm_apply_apply j]
     rw [hval,add_sub_cancel_left,mul_div_cancel_left₀ _ t.2.1.ne']
   · exact Subtype.ext ht_eq
  continuous_toFun:=by
   refine Continuous.prodMk ?_ ?_
   · refine Continuous.subtype_mk (continuous_pi fun j=>?_) _
     have hnum:Continuous (fun x:{x:RK K // x∈S/\x≠p}=>
      x.1.1 (eS j).1 - μ x.1):=
      ((continuous_apply (eS j).1).comp (cSV.comp cSV)).sub
       (hμ_cont.comp cSV)
     have hden:Continuous (fun x:{x:RK K // x∈S/\x≠p}=>
      1 - (m:ℝ)*μ x.1):=
      cCT.sub (cCT.mul (hμ_cont.comp cSV))
     exact hnum.div hden (fun x=>(sub_pos.mpr (hmμ_lt x.1 x.2.1 x.2.2)).ne')
   · refine Continuous.subtype_mk ?_ _;exact cCT.sub (cCT.mul (hμ_cont.comp cSV))
  continuous_invFun:=by
   refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun i=>?_) _) _
   by_cases hi:i∈s
   · have heq:(fun yt:RK Kbd×Set.Ioo (0:ℝ) 1=>(fromCone yt).1.1 i) =fun yt=>(1 - yt.2.1) / (m:ℝ)+yt.2.1*yt.1.1 (eS.symm ⟨i,hi⟩):=by
      funext ⟨y,t⟩;change (if hi':i∈s then _ else 0)=_;rw [dif_pos hi]
     rw [heq];have ht:Continuous (fun yt:RK Kbd×Set.Ioo (0:ℝ) 1=>yt.2.1):=cSV.comp continuous_snd;have hy:Continuous (fun yt:RK Kbd×Set.Ioo (0:ℝ) 1=>yt.1.1 (eS.symm ⟨i,hi⟩)):=(continuous_apply _).comp (cSV.comp continuous_fst);exact ((cCT.sub ht).div_const _).add (ht.mul hy)
   · have heq:(fun yt:RK Kbd×Set.Ioo (0:ℝ) 1=>(fromCone yt).1.1 i)=fun _=>0:=by
      funext ⟨y,t⟩;change (if hi':i∈s then _ else 0)=0;rw [dif_neg hi]
     rw [heq];exact cCT
 }
 let tFn:S->ℝ:=fun x=>1 - (m:ℝ)*μ x.1
 have ht0:tFn ⟨p,hpS⟩=0:=by
  have hμp:μ p=1 / (m:ℝ):=by
   apply le_antisymm
   · obtain ⟨i₀,hi₀⟩:=hs_ne
     calc μ p ≤ p.1 i₀:=hμ_le p i₀ hi₀
      _=1 / (m : ℝ):=by change (if i₀∈s then _ else 0)=_;rw [if_pos hi₀]
   · apply Finset.le_inf';intro i hi;change 1 / (m:ℝ) ≤ if i∈s then _ else 0;rw [if_pos hi]
  change 1 - (m:ℝ)*μ p=0;rw [hμp];field_simp [hmR_pos.ne'];ring
 have htCont:Continuous tFn:=cCT.sub (cCT.mul (hμ_cont.comp cSV))
 have hdist:∀ x:{x:RK K // x∈S/\x≠p},dist x.1 p ≤ (cone x).2.1:=by
  intro x;set yt:=cone x;have hx_eq:x=cone.symm yt:=(cone.symm_apply_apply x).symm;refine p99 yt.2.2.1.le (fun i=>?_);have hval:=congrArg (fun z:{z:RK K // z∈S/\z≠p}=>z.1.1 i) hx_eq;rw [hval]
  by_cases hi:i∈s
  · change |(if hi':i∈s then (1 - yt.2.1) / (m:ℝ)+yt.2.1*yt.1.1 (eS.symm ⟨i,hi'⟩) else 0) -
     (if i∈s then 1 / (m:ℝ) else 0)| ≤ yt.2.1
    rw [dif_pos hi,if_pos hi]
    have hdiff:(1 - yt.2.1) / (m:ℝ)+yt.2.1*yt.1.1 (eS.symm ⟨i,hi⟩) - 1 / (m:ℝ) =yt.2.1*(yt.1.1 (eS.symm ⟨i,hi⟩) - 1 / (m : ℝ)):=by ring
    rw [hdiff,abs_mul,abs_of_pos yt.2.2.1];have hy0:0 ≤ yt.1.1 (eS.symm ⟨i,hi⟩):=yt.1.2.1 _
    have hy1:yt.1.1 (eS.symm ⟨i,hi⟩) ≤ 1:=by
     calc yt.1.1 (eS.symm ⟨i,hi⟩) ≤ ∑ j:Fin m,yt.1.1 j:=
           Finset.single_le_sum (fun j _=>yt.1.2.1 j) (Finset.mem_univ _)
      _=1:=yt.1.2.2.1
    have hinv1 : 1 / (m : ℝ) ≤ 1:=div_le_one_of_le₀ (by exact_mod_cast hm_pos) hmR_pos.le
    have habs:|yt.1.1 (eS.symm ⟨i,hi⟩) - 1 / (m:ℝ)| ≤ 1:=by rw [abs_le];constructor <;> linarith [div_pos one_pos hmR_pos]
    nlinarith [yt.2.2.1]
  · change |(if hi':i∈s then _ else 0) - (if i∈s then _ else 0)| ≤ yt.2.1;rw [dif_neg hi,if_neg hi,sub_self,abs_zero];exact yt.2.2.1.le
 have hlink:=p97 hloc hS_open hpS cone tFn ht0 (fun _=>rfl) htCont hdist;let j0:Fin m:=⟨0,hm_pos⟩;have hcard2:=(hlink.2.2 (p44 hKbd j0)).2;have hcard1:=(p74 hKbd hs_ge4 (fun _=>Iff.rfl) j0).2;omega
private def p101 (m:ℕ):Faces (m+2):=fun s=>
 s=∅\/(∃ i:Fin (m+2),s={i}) \/
 (∃ j : Fin m,s={(⟨0,by omega⟩ : Fin (m+2)),⟨j.1+2,by omega⟩} \/s={(⟨1,by omega⟩ : Fin (m+2)),⟨j.1+2,by omega⟩})
private lemma p102 (m:ℕ):SC (p101 m):=by
 let v0 : Fin (m+2):=⟨0,by omega⟩;let v1 : Fin (m+2):=⟨1,by omega⟩;let vj (j : Fin m) : Fin (m+2):=⟨j.1+2,by omega⟩;refine ⟨Or.inl rfl,fun s hs t hts=>?_,fun i=>Or.inr (Or.inl ⟨i,rfl⟩)⟩;rcases hs with rfl | ⟨i,rfl⟩ | ⟨j,rfl | rfl⟩
 · left;exact Finset.subset_empty.mp hts
 · rcases Finset.subset_singleton_iff.mp hts with rfl | rfl
   · exact Or.inl rfl
   · exact Or.inr (Or.inl ⟨i,rfl⟩)
 · by_cases ht0:t=∅
   · exact Or.inl ht0
   · have hle2:t.card ≤ 2:=le_trans (Finset.card_le_card hts) Finset.card_le_two;have hpos:0 < t.card:=card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr ht0)
     by_cases h1:t.card=1
     · obtain ⟨x,rfl⟩:=card_eq_one.mp h1;exact Or.inr (Or.inl ⟨x,rfl⟩)
     · have h2 : t.card=2:=by omega
       have hpair2:({v0,vj j}:Finset (Fin (m+2))).card=2:=card_pair (by intro h;have:=congrArg Fin.val h;simp [v0,vj] at this);rw [Finset.eq_of_subset_of_card_le hts (by rw [h2,hpair2])];exact Or.inr (Or.inr ⟨j,Or.inl rfl⟩)
 · by_cases ht0:t=∅
   · exact Or.inl ht0
   · have hle2:t.card ≤ 2:=le_trans (Finset.card_le_card hts) Finset.card_le_two;have hpos:0 < t.card:=card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr ht0)
     by_cases h1:t.card=1
     · obtain ⟨x,rfl⟩:=card_eq_one.mp h1;exact Or.inr (Or.inl ⟨x,rfl⟩)
     · have h2 : t.card=2:=by omega
       have hpair2:({v1,vj j}:Finset (Fin (m+2))).card=2:=card_pair (by intro h;have:=congrArg Fin.val h;simp [v1,vj] at this);rw [Finset.eq_of_subset_of_card_le hts (by rw [h2,hpair2])];exact Or.inr (Or.inr ⟨j,Or.inr rfl⟩)
private lemma p103 {m:ℕ} [ConnectedSpace (RK (p101 m))]
 (hcard:∀ y0:RK (p101 m),Finite (p3 (RK (p101 m)) y0) /\Nat.card (p3 (RK (p101 m)) y0)=2) :
 m=2:=by
 classical
 let Θ:=p101 m;have hΘ:SC Θ:=p102 m;let v0 : Fin (m+2):=⟨0,by omega⟩;let v1 : Fin (m+2):=⟨1,by omega⟩;let vj (j : Fin m) : Fin (m+2):=⟨j.1+2,by omega⟩
 have hm_ne0:m≠0:=by
  intro hm0
  have hclopen:IsClopen (p52 Θ v0):=by
   refine ⟨?_,p53 Θ v0⟩
   have hcompl:(p52 Θ v0)ᶜ=p52 Θ v1:=by
    ext y;simp only [Set.mem_compl_iff,p54];obtain ⟨s,hs,hys⟩:=y.2.2.2;have hsum:=y.2.2.1
    have hfin2:∑ k:Fin (m+2),y.1 k=y.1 v0+y.1 v1:=by rw [Fin.sum_univ_succ,Fin.sum_univ_succ];have h0:∑ j:Fin m,y.1 (vj j)=0:=Finset.sum_eq_zero fun j _=>(Nat.not_lt_zero j.1 (hm0▸j.2)).elim;change y.1 v0+(y.1 v1+∑ j:Fin m,y.1 (vj j))=y.1 v0+y.1 v1;rw [h0,add_zero]
    rw [hfin2] at hsum;rcases hs with rfl | ⟨k,rfl⟩ | ⟨j,_⟩
    · have:=hys v0 (by simp);have:=hys v1 (by simp);linarith
    · by_cases hk0:k=v0
      · subst hk0;have h10 : y.1 v1=0:=hys v1 (by simp [v0,v1]);simp [p47,h10,show y.1 v0=1 by linarith]
      · have hk1:k=v1:=by
         have hlt:=k.2;have hne0:k.1≠0:=fun h=>hk0 (Fin.ext h);exact Fin.ext (by change k.1=1;omega)
        subst hk1;have h00 : y.1 v0=0:=hys v0 (by simp [v0,v1]);simp [p47,h00,show y.1 v1=1 by linarith]
    · exact (Nat.not_lt_zero j.1 (hm0▸j.2)).elim
   exact isOpen_compl_iff.mp (hcompl▸p53 Θ v1)
  have huniv:=hclopen.eq_univ ⟨p44 hΘ v0,(p55 hΘ v0 v0).mpr rfl⟩
  have hv1 : p44 hΘ v1∈p52 Θ v0:=by rw [huniv];trivial
  have:=(p55 hΘ v1 v0).mp hv1;have:=congrArg Fin.val this;simp [v0,v1] at this
 have hm_ne1:m≠1:=by
  intro hm1;let j0 : Fin m:=⟨0,by omega⟩
  have hstar:∀ y:RK Θ,p46 y∪{vj j0}∈Θ:=by
   intro y;have hs:=p49 hΘ y;rcases hs with h | ⟨k,h⟩ | ⟨j,h | h⟩ <;> rw [h]
   · exact Or.inr (Or.inl ⟨vj j0,Finset.empty_union _⟩)
   · by_cases hk0:k=v0
     · rw [hk0];exact Or.inr (Or.inr ⟨j0,Or.inl (by ext r;simp [v0,vj])⟩)
     · by_cases hk1:k=v1
       · rw [hk1];exact Or.inr (Or.inr ⟨j0,Or.inr (by ext r;simp [v1,vj])⟩)
       · have hkj:k=vj j0:=Fin.ext (by
          have hk0':k.1≠0:=fun h=>hk0 (Fin.ext h);have hk1':k.1≠1:=fun h=>hk1 (Fin.ext h)
          have hklt:=k.2;change k.1=0+2;omega)
         rw [hkj];exact Or.inr (Or.inl ⟨vj j0,Finset.union_idempotent _⟩)
   · have hj : j=j0:=Fin.ext (by have:=j.2;change j.1=0;omega);rw [hj];exact Or.inr (Or.inr ⟨j0,Or.inl (Finset.union_eq_left.mpr (by simp [vj]))⟩)
   · have hj : j=j0:=Fin.ext (by have:=j.2;change j.1=0;omega);rw [hj];exact Or.inr (Or.inr ⟨j0,Or.inr (Finset.union_eq_left.mpr (by simp [vj]))⟩)
  have h1:=(p61 hΘ (vj j0) hstar).2;have h2:=(hcard (p44 hΘ (vj j0))).2;change Nat.card (p3 (RK (p101 m)) (p44 hΘ (vj j0)))=1 at h1;omega
 have hm_le2:m ≤ 2:=by
  have hconn:∀ u:Fin (m+2),p70 Θ v0 u:=fun u=>p98 hΘ v0 u;have hge:=p94 hΘ v0 hconn;have hcard2:=(hcard (p44 hΘ v0)).2
  have htri0:Nat.card (p76 Θ)=0:=by
   rw [Nat.card_eq_zero];left;refine ⟨fun ⟨s,hs,hsc⟩=>?_⟩;rcases hs with rfl | ⟨_,rfl⟩ | ⟨j,rfl | rfl⟩
   · simp at hsc
   · simp at hsc
   · change ({v0,vj j}:Finset (Fin (m+2))).card=3 at hsc;have:=Finset.card_le_two (a:=v0) (b:=vj j);omega
   · change ({v1,vj j}:Finset (Fin (m+2))).card=3 at hsc;have:=Finset.card_le_two (a:=v1) (b:=vj j);omega
  have hedge2m:2*m ≤ Nat.card (p75 Θ):=by
   let f:Fin m ⊕ Fin m->p75 Θ:=fun x=>
    match x with
    | Sum.inl j=>
     ⟨{v0,vj j},Or.inr (Or.inr ⟨j,Or.inl rfl⟩),
     card_pair (by intro h;have:=congrArg Fin.val h;simp [v0,vj] at this)⟩
    | Sum.inr j=>
     ⟨{v1,vj j},Or.inr (Or.inr ⟨j,Or.inr rfl⟩),
     card_pair (by intro h;have:=congrArg Fin.val h;simp [v1,vj] at this)⟩
   have hfinj:Function.Injective f:=by
    rintro (j₁ | j₁) (j2 | j2) heq
    · have hv:({v0,vj j₁}:Finset (Fin (m+2)))={v0,vj j2}:=congrArg Subtype.val heq
      have hm : vj j₁∈({v0,vj j2} : Finset (Fin (m+2))):=by rw [←hv];simp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hm;rcases hm with h | h
      · have:=congrArg Fin.val h;simp [v0,vj] at this
      · exact congrArg Sum.inl (Fin.ext (by have:=congrArg Fin.val h;simp [vj] at this;exact this))
    · exfalso;have hv:({v0,vj j₁}:Finset (Fin (m+2)))={v1,vj j2}:=congrArg Subtype.val heq
      have hm : v0∈({v1,vj j2} : Finset (Fin (m+2))):=by rw [←hv];simp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hm;rcases hm with h | h <;> (have:=congrArg Fin.val h;simp [v0,v1,vj] at this)
    · exfalso;have hv:({v1,vj j₁}:Finset (Fin (m+2)))={v0,vj j2}:=congrArg Subtype.val heq
      have hm : v1∈({v0,vj j2} : Finset (Fin (m+2))):=by rw [←hv];simp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hm;rcases hm with h | h <;> (have:=congrArg Fin.val h;simp [v0,v1,vj] at this)
    · have hv:({v1,vj j₁}:Finset (Fin (m+2)))={v1,vj j2}:=congrArg Subtype.val heq
      have hm : vj j₁∈({v1,vj j2} : Finset (Fin (m+2))):=by rw [←hv];simp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hm;rcases hm with h | h
      · have:=congrArg Fin.val h;simp [v1,vj] at this
      · exact congrArg Sum.inr (Fin.ext (by have:=congrArg Fin.val h;simp [vj] at this;exact this))
   have hcard_sum:Nat.card (Fin m ⊕ Fin m)=2*m:=by simp [card_eq_fintype_card];omega
   rw [←hcard_sum];exact card_le_card_of_injective f hfinj
  rw [htri0,hcard2,zero_add] at hge
  have hpow_le:2 ^ (2*m) ≤ 2 ^ (m+2):=by
   calc 2 ^ (2*m) ≤ 2 ^ Nat.card (p75 Θ):=pow_le_pow_right (by norm_num) hedge2m
    _ ≤ 2 ^ (m+2 - 1)*2:=hge
    _=2 ^ (m+2):=by rw [←pow_succ,show m+2 - 1+1=m+2 by omega]
  have hle : 2*m ≤ m+2:=(Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow_le;omega
 omega
private lemma p104 {v:ℕ} {K:Faces v} (hK:SC K)
 (hloc:LE 2 (RK K))
 {a b:Fin v} (hab:a≠b) (he:({a,b}:FV v)∈K)
 (T:FV v) (hT:∀ c:Fin v,c∈T↔c≠a/\c≠b/\({a,b,c}:FV v)∈K) :
 T.card=2:=by
 classical
 have hdim2:∀ s∈K,s.card ≤ 3:=p100 hK hloc;set m:=T.card;let eT:Fin m ≃ T:=(equivFinOfCardEq (card_coe T)).symm
 let p:RK K:=⟨fun i=>if i=a\/i=b then 1 / 2 else 0,by
  refine ⟨fun i=>by dsimp only;split_ifs <;> positivity,?_,{a,b},he,fun i hi=>?_⟩
  · have hfilt:FU.filter (fun i:Fin v=>i=a\/i=b)={a,b}:=by
     ext i;simp
    rw [Finset.sum_ite,Finset.sum_const_zero,add_zero,hfilt,sum_const,card_pair hab,nsmul_eq_mul];norm_num
  · dsimp only;rw [if_neg];simpa using hi⟩
 let S:Set (RK K):=p52 K a∩p52 K b;have hS_open:IsOpen S:=(p53 K a).inter (p53 K b)
 have hpS:p∈S:=by
  refine ⟨?_,?_⟩
  · change 0 < if a=a\/a=b then (1 / 2:ℝ) else 0;simp
  · change 0 < if b=a\/b=b then (1 / 2:ℝ) else 0;simp
 have hsupp_S:∀ x∈S,p46 x={a,b}\/∃ c∈T,p46 x={a,b,c}:=by
  intro x hx;have ha_s:a∈p46 x:=(p54 x a).mp hx.1;have hb_s:b∈p46 x:=(p54 x b).mp hx.2;have hcard_le:(p46 x).card ≤ 3:=hdim2 (p46 x) (p49 hK x)
  have hsub_ab:({a,b}:FV v)⊆p46 x:=fun i hi=>by
   simp only [Finset.mem_insert,Finset.mem_singleton] at hi;rcases hi with rfl | rfl <;> assumption
  by_cases h2:(p46 x).card=2
  · left;exact (Finset.eq_of_subset_of_card_le hsub_ab (by rw [card_pair hab,h2])).symm
  · have hge2:2 ≤ (p46 x).card:=by
     rw [←card_pair hab];exact Finset.card_le_card hsub_ab
    have h3 : (p46 x).card=3:=by omega
    have hdiff_card:(p46 x \ {a,b}).card=1:=by have hadd:=card_sdiff_add_card_eq_card hsub_ab;rw [h3,card_pair hab] at hadd;omega
    obtain ⟨c,hc_eq⟩:=card_eq_one.mp hdiff_card
    have hc_mem : c∈p46 x \ {a,b}:=by rw [hc_eq];simp
    have hc_supp:c∈p46 x:=(Finset.mem_sdiff.mp hc_mem).1
    have hc_nab:c≠a/\c≠b:=by have:=(Finset.mem_sdiff.mp hc_mem).2;simpa [not_or] using this
    have hsupp_eq:p46 x={a,b,c}:=by
     ext i;constructor
     · intro hi
       by_cases hiab:i∈({a,b}:FV v)
       · simp only [Finset.mem_insert,Finset.mem_singleton] at hiab ⊢;tauto
       · have:i∈({c}:FV v):=by
          rw [←hc_eq];exact Finset.mem_sdiff.mpr ⟨hi,hiab⟩
         simp only [Finset.mem_singleton] at this;subst this;simp
     · intro hi;simp only [Finset.mem_insert,Finset.mem_singleton] at hi;rcases hi with rfl | rfl | rfl <;> assumption
    have hcT:c∈T:=(hT c).mpr ⟨hc_nab.1,hc_nab.2,hsupp_eq▸p49 hK x⟩;exact Or.inr ⟨c,hcT,hsupp_eq⟩
 let v0 : Fin (m+2):=⟨0,by omega⟩;let v1 : Fin (m+2):=⟨1,by omega⟩;let vj (j : Fin m) : Fin (m+2):=⟨j.1+2,by omega⟩;let Θ:Faces (m+2):=p101 m;let μ (x:RK K):ℝ:=min (x.1 a) (x.1 b)
 have hsum_abT:∀ x∈S,x.1 a+x.1 b+∑ j:Fin m,x.1 (eT j).1=1:=by
  intro x hx
  have hsub_all:p46 x⊆insert a (insert b T):=by
   rcases hsupp_S x hx with h | ⟨c,hcT,h⟩ <;> rw [h]
   · intro i hi;simp only [Finset.mem_insert,Finset.mem_singleton] at hi ⊢;tauto
   · intro i hi;simp only [Finset.mem_insert,Finset.mem_singleton] at hi ⊢;rcases hi with rfl | rfl | rfl
     · exact Or.inl rfl
     · exact Or.inr (Or.inl rfl)
     · exact Or.inr (Or.inr hcT)
  have hsum1:∑ i∈insert a (insert b T),x.1 i=1:=by
   calc ∑ i∈insert a (insert b T),x.1 i=∑ i:Fin v,x.1 i:=
         Finset.sum_subset (Finset.subset_univ _) fun i _ hi=>p48 x (fun hs=>hi (hsub_all hs))
    _=1:=x.2.2.1
  have ha_not:a∉insert b T:=by simp only [Finset.mem_insert,not_or];exact ⟨hab,fun h=>((hT a).mp h).1 rfl⟩
  have hb_not:b∉T:=fun h=>((hT b).mp h).2.1 rfl;rw [Finset.sum_insert ha_not,Finset.sum_insert hb_not] at hsum1
  have hsumT:∑ j:Fin m,x.1 (eT j).1=∑ i∈T,x.1 i:=by rw [←Finset.sum_coe_sort T];exact Equiv.sum_comp eT (fun c:T=>x.1 c.1)
  rw [hsumT];linarith
 have h2μ_lt:∀ x∈S,x≠p->2*μ x < 1:=by
  intro x hx hne;have hsum:=hsum_abT x hx;have hTnn:0 ≤ ∑ j:Fin m,x.1 (eT j).1:=Finset.sum_nonneg fun j _=>x.2.1 _
  have hle1:2*μ x ≤ 1:=by have ha:μ x ≤ x.1 a:=min_le_left _ _;have hb:μ x ≤ x.1 b:=min_le_right _ _;linarith
  apply lt_of_le_of_ne hle1;intro heq;apply hne;ext i
  have ha_eq:x.1 a=1 / 2:=by have ha:μ x ≤ x.1 a:=min_le_left _ _;have hb:μ x ≤ x.1 b:=min_le_right _ _;linarith
  have hb_eq:x.1 b=1 / 2:=by have ha:μ x ≤ x.1 a:=min_le_left _ _;have hb:μ x ≤ x.1 b:=min_le_right _ _;linarith
  have hsumT0 : ∑ j : Fin m,x.1 (eT j).1=0:=by linarith
  by_cases hiab:i=a\/i=b
  · change x.1 i=if i=a\/i=b then 1 / 2 else 0;rw [if_pos hiab];rcases hiab with rfl | rfl <;> assumption
  · change x.1 i=if i=a\/i=b then 1 / 2 else 0;rw [if_neg hiab]
    by_cases hiT:i∈T
    · have hj:=(Finset.sum_eq_zero_iff_of_nonneg (fun j _=>x.2.1 (eT j).1)).mp hsumT0
       (eT.symm ⟨i,hiT⟩) (Finset.mem_univ _)
      simpa [eT.apply_symm_apply] using hj
    · apply p48 x;rcases hsupp_S x hx with h | ⟨c,hcT,h⟩ <;> rw [h]
      · simpa [not_or] using hiab
      · simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hiab ⊢;exact ⟨hiab.1,hiab.2,fun hic=>hiT (hic▸hcT)⟩
 let toCone:{x:RK K // x∈S/\x≠p}->RK Θ×Set.Ioo (0:ℝ) 1:=fun x=>
  let t:=1 - 2*μ x.1;have ht0:0 < t:=sub_pos.mpr (h2μ_lt x.1 x.2.1 x.2.2)
  have ht1:t < 1:=by have hμp:0 < μ x.1:=lt_min x.2.1.1 x.2.1.2;linarith
  let yfun:Fin (m+2)->ℝ:=fun k=>
   if h0:k.1=0 then (x.1.1 a - μ x.1) / t
   else if h1:k.1=1 then (x.1.1 b - μ x.1) / t
   else x.1.1 (eT ⟨k.1 - 2,by omega⟩).1 / t
  let y:RK Θ:=⟨yfun,by
   refine ⟨fun k=>?_,?_,?_⟩
   · dsimp [yfun];split_ifs
     · exact div_nonneg (sub_nonneg.mpr (min_le_left _ _)) ht0.le
     · exact div_nonneg (sub_nonneg.mpr (min_le_right _ _)) ht0.le
     · exact div_nonneg (x.1.2.1 _) ht0.le
   ·
    have hsum_split:∑ k:Fin (m+2),yfun k =yfun v0+yfun v1+∑ j:Fin m,yfun (vj j):=by rw [Fin.sum_univ_succ,Fin.sum_univ_succ,←add_assoc];congr 2
    rw [hsum_split]
    have hy0 : yfun v0=(x.1.1 a - μ x.1) / t:=by simp [yfun,v0]
    have hy1 : yfun v1=(x.1.1 b - μ x.1) / t:=by simp [yfun,v1]
    have hyj:∀ j:Fin m,yfun (vj j)=x.1.1 (eT j).1 / t:=fun j=>by
     simp [yfun,vj]
    rw [hy0,hy1,sum_congr rfl (fun j _=>hyj j),←Finset.sum_div];have hsum:=hsum_abT x.1 x.2.1
    field_simp [ht0.ne'];linarith
   ·
    rcases hsupp_S x.1 x.2.1 with h2 | ⟨c,hcT,h3⟩
    ·
     rcases le_total (x.1.1 a) (x.1.1 b) with hle | hle
     · refine ⟨{v1},Or.inr (Or.inl ⟨v1,rfl⟩),fun k hk=>?_⟩;dsimp [yfun];split_ifs with h0 h1
       · rw [show μ x.1=x.1.1 a from min_eq_left hle,sub_self,zero_div]
       · exact (hk (Finset.mem_singleton.mpr (Fin.ext h1))).elim
       · have hnot : (eT ⟨k.1 - 2,by omega⟩).1∉p46 x.1:=by
          rw [h2];have hmemT:=(hT (eT ⟨k.1 - 2,by omega⟩).1).mp (eT ⟨k.1 - 2,by omega⟩).2;simp [hmemT.1,hmemT.2.1]
         rw [p48 x.1 hnot,zero_div]
     · refine ⟨{v0},Or.inr (Or.inl ⟨v0,rfl⟩),fun k hk=>?_⟩;dsimp [yfun];split_ifs with h0 h1
       · exact (hk (Finset.mem_singleton.mpr (Fin.ext h0))).elim
       · rw [show μ x.1=x.1.1 b from min_eq_right hle,sub_self,zero_div]
       · have hnot : (eT ⟨k.1 - 2,by omega⟩).1∉p46 x.1:=by
          rw [h2];have hmemT:=(hT (eT ⟨k.1 - 2,by omega⟩).1).mp (eT ⟨k.1 - 2,by omega⟩).2;simp [hmemT.1,hmemT.2.1]
         rw [p48 x.1 hnot,zero_div]
    ·
     let j:Fin m:=eT.symm ⟨c,hcT⟩;rcases le_total (x.1.1 a) (x.1.1 b) with hle | hle
     · refine ⟨{v1,vj j},Or.inr (Or.inr ⟨j,Or.inr rfl⟩),fun k hk=>?_⟩;dsimp [yfun];split_ifs with h0 h1
       · rw [show μ x.1=x.1.1 a from min_eq_left hle,sub_self,zero_div]
       · have hk1:k=v1:=Fin.ext h1;subst hk1;exact (hk (Finset.mem_insert_self v1 _)).elim
       · have hne_j : (⟨k.1 - 2,by omega⟩ : Fin m)≠j:=fun heqj=>
          hk (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Fin.ext (by
           have hval:=congrArg Fin.val heqj;dsimp at hval;dsimp [vj];omega))))
         have hne_c : (eT ⟨k.1 - 2,by omega⟩).1≠c:=fun heqc=>hne_j (eT.injective (Subtype.ext (heqc.trans (by simp [j]))))
         have hnot : (eT ⟨k.1 - 2,by omega⟩).1∉p46 x.1:=by rw [h3];have hmemT:=(hT (eT ⟨k.1 - 2,by omega⟩).1).mp (eT ⟨k.1 - 2,by omega⟩).2;simp [hmemT.1,hmemT.2.1,hne_c]
         rw [p48 x.1 hnot,zero_div]
     · refine ⟨{v0,vj j},Or.inr (Or.inr ⟨j,Or.inl rfl⟩),fun k hk=>?_⟩;dsimp [yfun];split_ifs with h0 h1
       · have hk0:k=v0:=Fin.ext h0;subst hk0;exact (hk (Finset.mem_insert_self v0 _)).elim
       · rw [show μ x.1=x.1.1 b from min_eq_right hle,sub_self,zero_div]
       · have hne_j : (⟨k.1 - 2,by omega⟩ : Fin m)≠j:=fun heqj=>
          hk (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Fin.ext (by
           have hval:=congrArg Fin.val heqj;dsimp at hval;dsimp [vj];omega))))
         have hne_c : (eT ⟨k.1 - 2,by omega⟩).1≠c:=fun heqc=>hne_j (eT.injective (Subtype.ext (heqc.trans (by simp [j]))))
         have hnot : (eT ⟨k.1 - 2,by omega⟩).1∉p46 x.1:=by rw [h3];have hmemT:=(hT (eT ⟨k.1 - 2,by omega⟩).1).mp (eT ⟨k.1 - 2,by omega⟩).2;simp [hmemT.1,hmemT.2.1,hne_c]
         rw [p48 x.1 hnot,zero_div]⟩
  (y,⟨t,ht0,ht1⟩)
 have hy_disj01:∀ y:RK Θ,y.1 v0=0\/y.1 v1=0:=by
  intro y;obtain ⟨s,hs,hys⟩:=y.2.2.2;rcases hs with rfl | ⟨i,rfl⟩ | ⟨j,rfl | rfl⟩
  · left;exact hys v0 (by simp)
  · by_cases hi0:i=v0
    · right;exact hys v1 (by simp [hi0,v0,v1])
    · left;exact hys v0 (by simp [Ne.symm hi0])
  · right;exact hys v1 (by simp [v1,Fin.ext_iff])
  · left;exact hys v0 (by simp [v0,Fin.ext_iff])
 let fromCone:RK Θ×Set.Ioo (0:ℝ) 1->{x:RK K // x∈S/\x≠p}:=fun ⟨y,t⟩=>
  let xfun:Fin v->ℝ:=fun i=>
   if i=a then (1 - t.1) / 2+t.1*y.1 v0
   else if i=b then (1 - t.1) / 2+t.1*y.1 v1
   else if hiT:i∈T then t.1*y.1 (vj (eT.symm ⟨i,hiT⟩))
   else 0
  have hxfun_a : xfun a=(1 - t.1) / 2+t.1*y.1 v0:=by simp [xfun]
  have hxfun_b : xfun b=(1 - t.1) / 2+t.1*y.1 v1:=by simp [xfun,hab.symm]
  have hxfun_T:∀ j:Fin m,xfun (eT j).1=t.1*y.1 (vj j):=fun j=>by
   have hmem:=(hT (eT j).1).mp (eT j).2;simp [xfun,hmem.1,hmem.2.1,(eT j).2]
  let x:RK K:=⟨xfun,by
   refine ⟨fun i=>?_,?_,?_⟩
   · dsimp [xfun];split_ifs
     · linarith [t.2.2,mul_nonneg t.2.1.le (y.2.1 v0)]
     · linarith [t.2.2,mul_nonneg t.2.1.le (y.2.1 v1)]
     · exact mul_nonneg t.2.1.le (y.2.1 _)
     · exact le_rfl
   · have hsum_sub:∑ i:Fin v,xfun i=∑ i∈insert a (insert b T),xfun i:=by
      symm;refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi=>?_
      simp only [Finset.mem_insert,not_or] at hi;simp [xfun,hi.1,hi.2.1,hi.2.2]
     have ha_not:a∉insert b T:=by simp only [Finset.mem_insert,not_or];exact ⟨hab,fun h=>((hT a).mp h).1 rfl⟩
     have hb_not:b∉T:=fun h=>((hT b).mp h).2.1 rfl;rw [hsum_sub,Finset.sum_insert ha_not,Finset.sum_insert hb_not,hxfun_a,hxfun_b]
     have hsumT:∑ i∈T,xfun i=∑ j:Fin m,t.1*y.1 (vj j):=by rw [←Finset.sum_coe_sort T];refine (Equiv.sum_comp eT (fun c:T=>xfun c.1)).symm.trans ?_;exact sum_congr rfl fun j _=>hxfun_T j
     rw [hsumT,←mul_sum]
     have hy_sum:y.1 v0+y.1 v1+∑ j:Fin m,y.1 (vj j)=1:=by
      calc y.1 v0+y.1 v1+∑ j:Fin m,y.1 (vj j)=∑ k:Fin (m+2),y.1 k:=by rw [Fin.sum_univ_succ,Fin.sum_univ_succ,←add_assoc];rfl
       _=1:=y.2.2.1
     linear_combination t.1*hy_sum
   · obtain ⟨s,hs,hys⟩:=y.2.2.2;rcases hs with rfl | ⟨k,rfl⟩ | ⟨j,rfl | rfl⟩
     · refine ⟨{a,b},he,fun i hi=>?_⟩;simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hi;dsimp [xfun];rw [if_neg hi.1,if_neg hi.2];split_ifs with hiT
       · rw [hys _ (by simp),mul_zero]
       · rfl
     · by_cases hk:k.1 < 2
       · refine ⟨{a,b},he,fun i hi=>?_⟩;simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hi;dsimp [xfun];rw [if_neg hi.1,if_neg hi.2];split_ifs with hiT
         · rw [hys _ (by simp [vj,Fin.ext_iff];omega),mul_zero]
         · rfl
       · let j : Fin m:=⟨k.1 - 2,by omega⟩;have hkj : k=vj j:=Fin.ext (by dsimp [vj,j];omega);refine ⟨{a,b,(eT j).1},((hT (eT j).1).mp (eT j).2).2.2,fun i hi=>?_⟩;simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hi;dsimp [xfun];rw [if_neg hi.1,if_neg hi.2.1];split_ifs with hiT
         · have hne:vj (eT.symm ⟨i,hiT⟩)≠k:=by
            rw [hkj];intro heq;have hj_eq : eT.symm ⟨i,hiT⟩=j:=Fin.ext (by have:=congrArg Fin.val heq;dsimp [vj] at this;omega)
            have:i=(eT j).1:=by have:=congrArg (fun u=>(eT u).1) hj_eq;simpa using this
            exact hi.2.2 this
           rw [hys _ (by simp [hne]),mul_zero]
         · rfl
     · refine ⟨{a,b,(eT j).1},((hT (eT j).1).mp (eT j).2).2.2,fun i hi=>?_⟩;simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hi;dsimp [xfun];rw [if_neg hi.1,if_neg hi.2.1];split_ifs with hiT
       · have hne:vj (eT.symm ⟨i,hiT⟩)∉({v0,vj j}:Finset (Fin (m+2))):=by
          simp only [Finset.mem_insert,Finset.mem_singleton,not_or];refine ⟨by simp [vj,v0,Fin.ext_iff],fun heq=>hi.2.2 ?_⟩;have hj_eq : eT.symm ⟨i,hiT⟩=j:=Fin.ext (by have:=congrArg Fin.val heq;dsimp [vj] at this;omega);have:=congrArg (fun u=>(eT u).1) hj_eq;simpa using this
         rw [hys _ hne,mul_zero]
       · rfl
     · refine ⟨{a,b,(eT j).1},((hT (eT j).1).mp (eT j).2).2.2,fun i hi=>?_⟩;simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hi;dsimp [xfun];rw [if_neg hi.1,if_neg hi.2.1];split_ifs with hiT
       · have hne:vj (eT.symm ⟨i,hiT⟩)∉({v1,vj j}:Finset (Fin (m+2))):=by
          simp only [Finset.mem_insert,Finset.mem_singleton,not_or];refine ⟨by simp [vj,v1,Fin.ext_iff],fun heq=>hi.2.2 ?_⟩;have hj_eq : eT.symm ⟨i,hiT⟩=j:=Fin.ext (by have:=congrArg Fin.val heq;dsimp [vj] at this;omega);have:=congrArg (fun u=>(eT u).1) hj_eq;simpa using this
         rw [hys _ hne,mul_zero]
       · rfl⟩
  have hxS : x∈S:=⟨by change 0 < xfun a;rw [hxfun_a];linarith [t.2.2,mul_nonneg t.2.1.le (y.2.1 v0)],
   by change 0 < xfun b;rw [hxfun_b];linarith [t.2.2,mul_nonneg t.2.1.le (y.2.1 v1)]⟩
  have hx_ne:x≠p:=by
   intro heq;rcases hy_disj01 y with h0 | h1
   · have:=congrArg (fun z:RK K=>z.1 a) heq;change xfun a=if a=a\/a=b then 1 / 2 else 0 at this;rw [hxfun_a,h0,mul_zero,add_zero,if_pos (Or.inl rfl)] at this;linarith [t.2.1]
   · have:=congrArg (fun z:RK K=>z.1 b) heq;change xfun b=if b=a\/b=b then 1 / 2 else 0 at this;rw [hxfun_b,h1,mul_zero,add_zero,if_pos (Or.inr rfl)] at this;linarith [t.2.1]
  ⟨x,hxS,hx_ne⟩
 have hμ_fromCone:∀ (y:RK Θ) (t:Set.Ioo (0:ℝ) 1),μ (fromCone (y,t)).1=(1 - t.1) / 2:=by
  intro y t
  have ha : (fromCone (y,t)).1.1 a=(1 - t.1) / 2+t.1*y.1 v0:=by simp [fromCone]
  have hb : (fromCone (y,t)).1.1 b=(1 - t.1) / 2+t.1*y.1 v1:=by simp [fromCone,hab.symm]
  change min ((fromCone (y,t)).1.1 a) ((fromCone (y,t)).1.1 b)=(1 - t.1) / 2;rw [ha,hb];rcases hy_disj01 y with h0 | h1
  · have hnn:0 ≤ t.1*y.1 v1:=mul_nonneg t.2.1.le (y.2.1 v1);rw [h0,mul_zero,add_zero];exact min_eq_left (by linarith)
  · have hnn:0 ≤ t.1*y.1 v0:=mul_nonneg t.2.1.le (y.2.1 v0);rw [h1,mul_zero,add_zero];exact min_eq_right (by linarith)
 let cone:{x:RK K // x∈S/\x≠p} ≃ₜ RK Θ×Set.Ioo (0:ℝ) 1:={
  toFun:=toCone
  invFun:=fromCone
  left_inv:=fun x=>by
   apply Subtype.ext;ext i;have ht0:1 - 2*μ x.1≠0:=(sub_pos.mpr (h2μ_lt x.1 x.2.1 x.2.2)).ne'
   by_cases hia:i=a
   · subst hia
     have h1:(fromCone (toCone x)).1.1 i=(1 - (toCone x).2.1) / 2+(toCone x).2.1*(toCone x).1.1 v0:=by simp [fromCone]
     have h2:(toCone x).1.1 v0=(x.1.1 i - μ x.1) / (1 - 2*μ x.1):=by simp [toCone,v0]
     rw [h1,h2];change (1 - (1 - 2*μ x.1)) / 2+(1 - 2*μ x.1)*((x.1.1 i - μ x.1) / (1 - 2*μ x.1))=x.1.1 i
     field_simp [ht0];ring
   · by_cases hib:i=b
     · subst hib
       have h1:(fromCone (toCone x)).1.1 i=(1 - (toCone x).2.1) / 2+(toCone x).2.1*(toCone x).1.1 v1:=by simp [fromCone,hab.symm]
       have h2:(toCone x).1.1 v1=(x.1.1 i - μ x.1) / (1 - 2*μ x.1):=by simp [toCone,v1]
       rw [h1,h2];change (1 - (1 - 2*μ x.1)) / 2+(1 - 2*μ x.1)*((x.1.1 i - μ x.1) / (1 - 2*μ x.1))=x.1.1 i
       field_simp [ht0];ring
     · by_cases hiT:i∈T
       · have h1:(fromCone (toCone x)).1.1 i=(toCone x).2.1*(toCone x).1.1 (vj (eT.symm ⟨i,hiT⟩)):=by
          simp [fromCone,hia,hib,hiT]
         have h2:(toCone x).1.1 (vj (eT.symm ⟨i,hiT⟩))=x.1.1 i / (1 - 2*μ x.1):=by
          have hne0 : (vj (eT.symm ⟨i,hiT⟩)).1≠0:=by simp [vj]
          have hne1 : (vj (eT.symm ⟨i,hiT⟩)).1≠1:=by simp [vj]
          dsimp [toCone];rw [dif_neg hne0,dif_neg hne1]
          have hidx : (⟨(vj (eT.symm ⟨i,hiT⟩)).1 - 2,by omega⟩ : Fin m)=eT.symm ⟨i,hiT⟩:=by ext;simp [vj]
          rw [hidx,eT.apply_symm_apply]
         rw [h1,h2];change (1 - 2*μ x.1)*(x.1.1 i / (1 - 2*μ x.1))=x.1.1 i
         field_simp [ht0]
       · have h1 : (fromCone (toCone x)).1.1 i=0:=by simp [fromCone,hia,hib,hiT]
         rw [h1];symm;apply p48 x.1;rcases hsupp_S x.1 x.2.1 with h | ⟨c,hcT,h⟩ <;> rw [h]
         · simp [hia,hib]
         · have hic:i≠c:=fun h=>hiT (h▸hcT);simp [hia,hib,hic]
  right_inv:=fun ⟨y,t⟩=>by
   have hμ:=hμ_fromCone y t
   have ht_eq : 1 - 2*μ (fromCone (y,t)).1=t.1:=by rw [hμ];ring
   apply Prod.ext
   · ext k
     change (if h0:k.1=0 then ((fromCone (y,t)).1.1 a - μ (fromCone (y,t)).1) / _
      else if h1:k.1=1 then ((fromCone (y,t)).1.1 b - μ (fromCone (y,t)).1) / _
      else (fromCone (y,t)).1.1 (eT ⟨k.1 - 2,by omega⟩).1 / _)=y.1 k
     rw [ht_eq,hμ];split_ifs with h0 h1
     · have hk:k=v0:=Fin.ext h0;subst hk
       have ha_val : (fromCone (y,t)).1.1 a=(1 - t.1) / 2+t.1*y.1 v0:=by simp [fromCone]
       rw [ha_val,add_sub_cancel_left,mul_div_cancel_left₀ _ t.2.1.ne']
     · have hk:k=v1:=Fin.ext h1;subst hk
       have hb_val : (fromCone (y,t)).1.1 b=(1 - t.1) / 2+t.1*y.1 v1:=by simp [fromCone,hab.symm]
       rw [hb_val,add_sub_cancel_left,mul_div_cancel_left₀ _ t.2.1.ne']
     · let j : Fin m:=⟨k.1 - 2,by omega⟩;have hk : k=vj j:=Fin.ext (by dsimp [vj,j];omega);have hmem:=(hT (eT j).1).mp (eT j).2
       have hj_val:(fromCone (y,t)).1.1 (eT j).1=t.1*y.1 (vj j):=by simp [fromCone,hmem.1,hmem.2.1,(eT j).2]
       rw [hj_val,mul_div_cancel_left₀ _ t.2.1.ne',hk]
   · exact Subtype.ext ht_eq
  continuous_toFun:=by
   have hμc:Continuous (fun x:{x:RK K // x∈S/\x≠p}=>μ x.1):=
    ((continuous_apply a).comp (cSV.comp cSV)).min
     ((continuous_apply b).comp (cSV.comp cSV))
   have htc:Continuous (fun x:{x:RK K // x∈S/\x≠p}=>1 - 2*μ x.1):=cCT.sub (cCT.mul hμc);have htne:∀ x:{x:RK K // x∈S/\x≠p},1 - 2*μ x.1≠0:=fun x=>(sub_pos.mpr (h2μ_lt x.1 x.2.1 x.2.2)).ne';refine Continuous.prodMk ?_ (Continuous.subtype_mk htc _);refine Continuous.subtype_mk (continuous_pi fun k=>?_) _
   by_cases h0:k.1=0
   · have heq:(fun x:{x:RK K // x∈S/\x≠p}=>(toCone x).1.1 k) =fun x=>(x.1.1 a - μ x.1) / (1 - 2*μ x.1):=by
      funext x;dsimp [toCone];rw [dif_pos h0]
     rw [heq];exact (((continuous_apply a).comp (cSV.comp cSV)).sub hμc).div htc htne
   · by_cases h1:k.1=1
     · have heq:(fun x:{x:RK K // x∈S/\x≠p}=>(toCone x).1.1 k) =fun x=>(x.1.1 b - μ x.1) / (1 - 2*μ x.1):=by
        funext x;dsimp [toCone];rw [dif_neg h0,dif_pos h1]
       rw [heq];exact (((continuous_apply b).comp (cSV.comp cSV)).sub hμc).div htc htne
     · have heq:(fun x:{x:RK K // x∈S/\x≠p}=>(toCone x).1.1 k) =fun x=>x.1.1 (eT ⟨k.1 - 2,by omega⟩).1 / (1 - 2*μ x.1):=by
        funext x;dsimp [toCone];rw [dif_neg h0,dif_neg h1]
       rw [heq];exact ((continuous_apply _).comp (cSV.comp cSV)).div htc htne
  continuous_invFun:=by
   refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun i=>?_) _) _;have ht:Continuous (fun yt:RK Θ×Set.Ioo (0:ℝ) 1=>yt.2.1):=cSV.comp continuous_snd
   by_cases hia:i=a
   · have heq:(fun yt:RK Θ×Set.Ioo (0:ℝ) 1=>(fromCone yt).1.1 i) =fun yt=>(1 - yt.2.1) / 2+yt.2.1*yt.1.1 v0:=by
      funext ⟨y,t⟩;dsimp [fromCone];rw [if_pos hia]
     rw [heq]
     exact ((cCT.sub ht).div_const 2).add
      (ht.mul ((continuous_apply v0).comp (cSV.comp continuous_fst)))
   · by_cases hib:i=b
     · have heq:(fun yt:RK Θ×Set.Ioo (0:ℝ) 1=>(fromCone yt).1.1 i) =fun yt=>(1 - yt.2.1) / 2+yt.2.1*yt.1.1 v1:=by
        funext ⟨y,t⟩;dsimp [fromCone];rw [if_neg hia,if_pos hib]
       rw [heq]
       exact ((cCT.sub ht).div_const 2).add
        (ht.mul ((continuous_apply v1).comp (cSV.comp continuous_fst)))
     · by_cases hiT:i∈T
       · have heq:(fun yt:RK Θ×Set.Ioo (0:ℝ) 1=>(fromCone yt).1.1 i) =fun yt=>yt.2.1*yt.1.1 (vj (eT.symm ⟨i,hiT⟩)):=by
          funext ⟨y,t⟩;dsimp [fromCone];rw [if_neg hia,if_neg hib,dif_pos hiT]
         rw [heq];exact ht.mul ((continuous_apply _).comp (cSV.comp continuous_fst))
       · have heq:(fun yt:RK Θ×Set.Ioo (0:ℝ) 1=>(fromCone yt).1.1 i)=fun _=>0:=by
          funext ⟨y,t⟩;dsimp [fromCone];rw [if_neg hia,if_neg hib,dif_neg hiT]
         rw [heq];exact cCT
 }
 let tFn:S->ℝ:=fun x=>1 - 2*μ x.1
 have ht0:tFn ⟨p,hpS⟩=0:=by change 1 - 2*min (p.1 a) (p.1 b)=0;simp [p]
 have htCont:Continuous tFn:=
  cCT.sub (cCT.mul
   (((continuous_apply a).comp (cSV.comp cSV)).min
    ((continuous_apply b).comp (cSV.comp cSV))))
 have hdist:∀ x:{x:RK K // x∈S/\x≠p},dist x.1 p ≤ (cone x).2.1:=by
  intro x;set yt:=cone x;have hx_eq:x=cone.symm yt:=(cone.symm_apply_apply x).symm;refine p99 yt.2.2.1.le (fun i=>?_);rw [congrArg (fun z:{z:RK K // z∈S/\z≠p}=>z.1.1 i) hx_eq];have hy_le1:∀ k:Fin (m+2),yt.1.1 k ≤ 1:=fun k=>(Finset.single_le_sum (fun r _=>yt.1.2.1 r) (Finset.mem_univ k)).trans yt.1.2.2.1.le
  by_cases hia:i=a
  · subst hia
    have hpv : p.1 i=1 / 2:=by simp [p]
    have hfv : (cone.symm yt).1.1 i=(1 - yt.2.1) / 2+yt.2.1*yt.1.1 v0:=by simp [cone,fromCone]
    rw [hpv,hfv]
    have : (1 - yt.2.1) / 2+yt.2.1*yt.1.1 v0 - 1 / 2=yt.2.1*(yt.1.1 v0 - 1 / 2):=by ring
    rw [this,abs_mul,abs_of_pos yt.2.2.1];have : |yt.1.1 v0 - 1 / 2| ≤ 1:=abs_le.mpr ⟨by linarith [yt.1.2.1 v0],by linarith [hy_le1 v0]⟩
    nlinarith [yt.2.2.1]
  · by_cases hib:i=b
    · subst hib
      have hpv : p.1 i=1 / 2:=by simp [p]
      have hfv : (cone.symm yt).1.1 i=(1 - yt.2.1) / 2+yt.2.1*yt.1.1 v1:=by simp [cone,fromCone,hab.symm]
      rw [hpv,hfv]
      have : (1 - yt.2.1) / 2+yt.2.1*yt.1.1 v1 - 1 / 2=yt.2.1*(yt.1.1 v1 - 1 / 2):=by ring
      rw [this,abs_mul,abs_of_pos yt.2.2.1];have : |yt.1.1 v1 - 1 / 2| ≤ 1:=abs_le.mpr ⟨by linarith [yt.1.2.1 v1],by linarith [hy_le1 v1]⟩
      nlinarith [yt.2.2.1]
    · by_cases hiT:i∈T
      · have hpv : p.1 i=0:=by simp [p,hia,hib]
        have hfv:(cone.symm yt).1.1 i=yt.2.1*yt.1.1 (vj (eT.symm ⟨i,hiT⟩)):=by simp [cone,fromCone,hia,hib,hiT]
        rw [hpv,hfv,sub_zero,abs_of_nonneg (mul_nonneg yt.2.2.1.le (yt.1.2.1 _))]
        nlinarith [yt.2.2.1,hy_le1 (vj (eT.symm ⟨i,hiT⟩))]
      · have hpv : p.1 i=0:=by simp [p,hia,hib]
        have hfv : (cone.symm yt).1.1 i=0:=by simp [cone,fromCone,hia,hib,hiT]
        rw [hpv,hfv,sub_self,abs_zero];exact yt.2.2.1.le
 have hlink:=p97 hloc hS_open hpS cone tFn ht0 (fun _=>rfl) htCont hdist;have:ConnectedSpace (RK (p101 m)):=hlink.2.1;exact p103 hlink.2.2
private def p105 {v:ℕ} (K:Faces v) (u:Fin v) (Nbr:FV v)
 (eN:Fin Nbr.card ≃ Nbr):Faces Nbr.card:=
 {s | insert u (s.image (fun j=>(eN j).1))∈K}
private lemma p106 {v:ℕ} {K:Faces v} (hK:SC K)
 (hloc:LE 2 (RK K)) (u:Fin v)
 (Nbr:FV v) (hNbr:∀ w:Fin v,w∈Nbr↔w≠u/\({u,w}:FV v)∈K) :
 Nbr.Nonempty /\
 ∀ (eN:Fin Nbr.card ≃ Nbr) (a b:Fin Nbr.card),p70 (p105 K u Nbr eN) a b:=by
 classical
 set m:=Nbr.card;let eN0:Fin m ≃ Nbr:=(equivFinOfCardEq (card_coe Nbr)).symm;let L:=p105 K u Nbr eN0
 have hL:SC L:=by
  refine ⟨?_,fun s hs t hts=>?_,fun j=>?_⟩
  · change insert u ((∅:FV m).image (fun r=>(eN0 r).1))∈K;simpa using hK.2.2 u
  · refine hK.2.1 _ hs _ (Finset.insert_subset_insert u (Finset.image_subset_image hts))
  · change insert u (({j}:FV m).image (fun r=>(eN0 r).1))∈K;rw [Finset.image_singleton];exact ((hNbr _).mp (eN0 j).2).2
 let p:RK K:=p44 hK u;let S:Set (RK K):=p52 K u;have hS_open:IsOpen S:=p53 K u;have hpS:p∈S:=(p55 hK u u).mpr rfl
 have hsupp_sub:∀ x∈S,p46 x⊆insert u Nbr:=by
  intro x hx w hw
  by_cases hwu:w=u
  · subst hwu;exact Finset.mem_insert_self _ _
  · refine Finset.mem_insert_of_mem ((hNbr w).mpr ⟨hwu,?_⟩);refine hK.2.1 (p46 x) (p49 hK x) _ (fun z hz=>?_);simp only [Finset.mem_insert,Finset.mem_singleton] at hz;rcases hz with rfl | rfl
    · exact (p54 x z).mp hx
    · exact hw
 have hsum_Nbr:∀ x∈S,x.1 u+∑ j:Fin m,x.1 (eN0 j).1=1:=by
  intro x hx;have hu_not:u∉Nbr:=fun h=>((hNbr u).mp h).1 rfl
  have hsum1:∑ i∈insert u Nbr,x.1 i=1:=by
   calc ∑ i∈insert u Nbr,x.1 i=∑ i:Fin v,x.1 i:=
         Finset.sum_subset (Finset.subset_univ _) fun i _ hi=>p48 x (fun hs=>hi (hsupp_sub x hx hs))
    _=1:=x.2.2.1
  rw [Finset.sum_insert hu_not] at hsum1
  have hsumN:∑ j:Fin m,x.1 (eN0 j).1=∑ i∈Nbr,x.1 i:=by rw [←Finset.sum_coe_sort Nbr];exact Equiv.sum_comp eN0 (fun w:Nbr=>x.1 w.1)
  rw [hsumN];exact hsum1
 have hxu_lt1:∀ x∈S,x≠p->x.1 u < 1:=by
  intro x hx hne;have hle1:x.1 u ≤ 1:=(Finset.single_le_sum (fun i _=>x.2.1 i) (Finset.mem_univ u)).trans x.2.2.1.le;apply lt_of_le_of_ne hle1;intro heq;apply hne;ext i
  by_cases hiu:i=u
  · subst hiu;rw [p45,if_pos rfl];exact heq
  · rw [p45,if_neg hiu]
    have hrest:∑ j∈FU.erase u,x.1 j=0:=by have:=Finset.add_sum_erase FU (fun j=>x.1 j) (Finset.mem_univ u);linarith [x.2.2.1]
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _=>x.2.1 j)).mp hrest i
     (mem_erase.mpr ⟨hiu,Finset.mem_univ _⟩)
 let toCone:{x:RK K // x∈S/\x≠p}->RK L×Set.Ioo (0:ℝ) 1:=fun x=>
  let t:=1 - x.1.1 u;have ht0:0 < t:=sub_pos.mpr (hxu_lt1 x.1 x.2.1 x.2.2)
  have ht1 : t < 1:=by have : 0 < x.1.1 u:=x.2.1;linarith
  let y:RK L:=⟨fun j=>x.1.1 (eN0 j).1 / t,by
   refine ⟨fun j=>div_nonneg (x.1.2.1 _) ht0.le,?_,?_⟩
   · rw [←Finset.sum_div];have:=hsum_Nbr x.1 x.2.1;rw [show ∑ j : Fin m,x.1.1 (eN0 j).1=t by linarith,div_self ht0.ne']
   · let sL:FV m:=FU.filter (fun j=>(eN0 j).1∈p46 x.1);refine ⟨sL,?_,fun j hj=>?_⟩
     · change insert u (sL.image (fun j=>(eN0 j).1))∈K;refine hK.2.1 (p46 x.1) (p49 hK x.1) _ (fun w hw=>?_);simp only [Finset.mem_insert,Finset.mem_image,sL,mem_filter] at hw;rcases hw with rfl | ⟨j,⟨_,hj⟩,rfl⟩
       · exact (p54 x.1 w).mp x.2.1
       · exact hj
     · have hnot : (eN0 j).1∉p46 x.1:=by simpa [sL] using hj
       dsimp only;rw [p48 x.1 hnot,zero_div]⟩
  (y,⟨t,ht0,ht1⟩)
 let fromCone:RK L×Set.Ioo (0:ℝ) 1->{x:RK K // x∈S/\x≠p}:=fun ⟨y,t⟩=>
  let xfun:Fin v->ℝ:=fun i=>
   if i=u then 1 - t.1
   else if hi:i∈Nbr then t.1*y.1 (eN0.symm ⟨i,hi⟩)
   else 0
  let x:RK K:=⟨xfun,by
   refine ⟨fun i=>?_,?_,?_⟩
   · dsimp [xfun];split_ifs
     · linarith [t.2.2]
     · exact mul_nonneg t.2.1.le (y.2.1 _)
     · exact le_rfl
   · have hu_not:u∉Nbr:=fun h=>((hNbr u).mp h).1 rfl
     have hsum_sub:∑ i:Fin v,xfun i=∑ i∈insert u Nbr,xfun i:=by
      symm;refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi=>?_
      simp only [Finset.mem_insert,not_or] at hi;simp [xfun,hi.1,hi.2]
     rw [hsum_sub,Finset.sum_insert hu_not]
     have hxu : xfun u=1 - t.1:=by simp [xfun]
     have hsumN:∑ i∈Nbr,xfun i=∑ j:Fin m,t.1*y.1 j:=by rw [←Finset.sum_coe_sort Nbr];refine (Equiv.sum_comp eN0 (fun w:Nbr=>xfun w.1)).symm.trans ?_;refine sum_congr rfl fun j _=>?_;have hne:(eN0 j).1≠u:=((hNbr _).mp (eN0 j).2).1;simp [xfun,hne,(eN0 j).2]
     rw [hxu,hsumN,←mul_sum,y.2.2.1];ring
   · obtain ⟨sL,hsL,hys⟩:=y.2.2.2;refine ⟨insert u (sL.image (fun j=>(eN0 j).1)),hsL,fun i hi=>?_⟩;simp only [Finset.mem_insert,Finset.mem_image,not_or,not_exists,not_and] at hi;dsimp [xfun];rw [if_neg hi.1];split_ifs with hiN
     · have hjnot:eN0.symm ⟨i,hiN⟩∉sL:=fun hmem=>
        hi.2 (eN0.symm ⟨i,hiN⟩) hmem (by simp)
       rw [hys _ hjnot,mul_zero]
     · rfl⟩
  have hxS : x∈S:=by change 0 < xfun u;simp [xfun];linarith [t.2.2]
  have hx_ne:x≠p:=fun heq=>by
   have:=congrArg (fun z:RK K=>z.1 u) heq;change xfun u=(p44 hK u).1 u at this;simp [xfun,p45] at this;linarith [t.2.1]
  ⟨x,hxS,hx_ne⟩
 let cone:{x:RK K // x∈S/\x≠p} ≃ₜ RK L×Set.Ioo (0:ℝ) 1:={
  toFun:=toCone
  invFun:=fromCone
  left_inv:=fun x=>by
   apply Subtype.ext;ext i;have ht0:1 - x.1.1 u≠0:=(sub_pos.mpr (hxu_lt1 x.1 x.2.1 x.2.2)).ne';dsimp [fromCone,toCone];split_ifs with hiu hiN
   · subst hiu;ring
   · simp [eN0.apply_symm_apply];field_simp [ht0]
   · symm;exact p48 x.1 fun hs=>by
      have:=hsupp_sub x.1 x.2.1 hs;simp only [Finset.mem_insert] at this;rcases this with rfl | hN
      · exact hiu rfl
      · exact hiN hN
  right_inv:=fun ⟨y,t⟩=>by
   have hxu : (fromCone (y,t)).1.1 u=1 - t.1:=by simp [fromCone]
   have ht_eq : 1 - (fromCone (y,t)).1.1 u=t.1:=by rw [hxu];ring
   apply Prod.ext
   · ext j;change (fromCone (y,t)).1.1 (eN0 j).1 / (1 - (fromCone (y,t)).1.1 u)=y.1 j;have hne:(eN0 j).1≠u:=((hNbr _).mp (eN0 j).2).1
     have hval:(fromCone (y,t)).1.1 (eN0 j).1=t.1*y.1 j:=by simp [fromCone,hne,(eN0 j).2]
     rw [ht_eq,hval,mul_div_cancel_left₀ _ t.2.1.ne']
   · exact Subtype.ext ht_eq
  continuous_toFun:=by
   have htc:Continuous (fun x:{x:RK K // x∈S/\x≠p}=>1 - x.1.1 u):=cCT.sub ((continuous_apply u).comp (cSV.comp cSV));refine Continuous.prodMk ?_ (Continuous.subtype_mk htc _);refine Continuous.subtype_mk (continuous_pi fun j=>?_) _
   exact ((continuous_apply (eN0 j).1).comp (cSV.comp cSV)).div
    htc (fun x=>(sub_pos.mpr (hxu_lt1 x.1 x.2.1 x.2.2)).ne')
  continuous_invFun:=by
   refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun i=>?_) _) _;have ht:Continuous (fun yt:RK L×Set.Ioo (0:ℝ) 1=>yt.2.1):=cSV.comp continuous_snd
   by_cases hiu:i=u
   · have heq:(fun yt:RK L×Set.Ioo (0:ℝ) 1=>(fromCone yt).1.1 i) =fun yt=>1 - yt.2.1:=by funext ⟨y,t⟩;dsimp [fromCone];rw [if_pos hiu]
     rw [heq];exact cCT.sub ht
   · by_cases hiN:i∈Nbr
     · have heq:(fun yt:RK L×Set.Ioo (0:ℝ) 1=>(fromCone yt).1.1 i) =fun yt=>yt.2.1*yt.1.1 (eN0.symm ⟨i,hiN⟩):=by
        funext ⟨y,t⟩;dsimp [fromCone];rw [if_neg hiu,dif_pos hiN]
       rw [heq];exact ht.mul ((continuous_apply _).comp (cSV.comp continuous_fst))
     · have heq:(fun yt:RK L×Set.Ioo (0:ℝ) 1=>(fromCone yt).1.1 i)=fun _=>0:=by
        funext ⟨y,t⟩;dsimp [fromCone];rw [if_neg hiu,dif_neg hiN]
       rw [heq];exact cCT
 }
 let tFn:S->ℝ:=fun x=>1 - x.1.1 u
 have ht0:tFn ⟨p,hpS⟩=0:=by change 1 - (p44 hK u).1 u=0;simp [p45]
 have htCont:Continuous tFn:=cCT.sub ((continuous_apply u).comp (cSV.comp cSV))
 have hdist:∀ x:{x:RK K // x∈S/\x≠p},dist x.1 p ≤ (cone x).2.1:=by
  intro x;set yt:=cone x;have hx_eq:x=cone.symm yt:=(cone.symm_apply_apply x).symm;refine p99 yt.2.2.1.le (fun i=>?_);rw [congrArg (fun z:{z:RK K // z∈S/\z≠p}=>z.1.1 i) hx_eq];have hy_le1:∀ j:Fin m,yt.1.1 j ≤ 1:=fun j=>(Finset.single_le_sum (fun r _=>yt.1.2.1 r) (Finset.mem_univ j)).trans yt.1.2.2.1.le
  by_cases hiu:i=u
  · subst hiu
    have hpv : p.1 i=1:=by simp [p,p45]
    have hfv : (cone.symm yt).1.1 i=1 - yt.2.1:=by simp [cone,fromCone]
    rw [hpv,hfv,show 1 - yt.2.1 - 1=-yt.2.1 by ring,abs_neg,abs_of_pos yt.2.2.1]
  · by_cases hiN:i∈Nbr
    · have hpv : p.1 i=0:=by simp [p,p45,hiu]
      have hfv:(cone.symm yt).1.1 i=yt.2.1*yt.1.1 (eN0.symm ⟨i,hiN⟩):=by simp [cone,fromCone,hiu,hiN]
      rw [hpv,hfv,sub_zero,abs_of_nonneg (mul_nonneg yt.2.2.1.le (yt.1.2.1 _))]
      nlinarith [yt.2.2.1,hy_le1 (eN0.symm ⟨i,hiN⟩)]
    · have hpv : p.1 i=0:=by simp [p,p45,hiu]
      have hfv : (cone.symm yt).1.1 i=0:=by simp [cone,fromCone,hiu,hiN]
      rw [hpv,hfv,sub_self,abs_zero];exact yt.2.2.1.le
 have hlink:=p97 hloc hS_open hpS cone tFn ht0 (fun _=>rfl) htCont hdist;have:ConnectedSpace (RK L):=hlink.2.1
 have hNbr_ne:Nbr.Nonempty:=by obtain ⟨y⟩:=hlink.1;obtain ⟨j,_⟩:=p50 y;exact ⟨(eN0 j).1,(eN0 j).2⟩
 refine ⟨hNbr_ne,fun eN a b=>?_⟩;let τ:Fin m ≃ Fin m:=eN.trans eN0.symm;obtain ⟨n,ws,hws,hw0,hwn⟩:=p98 hL (τ a) (τ b);refine ⟨n,fun i=>τ.symm (ws i),fun i hi=>?_,by simp [hw0],by simp [hwn]⟩;have hmem:=hws i hi;change insert u (({ws i,ws (i+1)}:FV m).image (fun j=>(eN0 j).1))∈K at hmem;change insert u (({τ.symm (ws i),τ.symm (ws (i+1))}:FV m).image (fun j=>(eN j).1))∈K
 have heq_img:({τ.symm (ws i),τ.symm (ws (i+1))}:FV m).image (fun j=>(eN j).1) =({ws i,ws (i+1)}:FV m).image (fun j=>(eN0 j).1):=by
  ext z;simp only [Finset.mem_image,Finset.mem_insert,Finset.mem_singleton]
  have hτ:∀ j:Fin m,(eN (τ.symm j)).1=(eN0 j).1:=fun j=>by
   dsimp [τ];simp
  constructor
  · rintro ⟨j,rfl | rfl,rfl⟩
    · exact ⟨ws i,Or.inl rfl,(hτ _).symm⟩
    · exact ⟨ws (i+1),Or.inr rfl,(hτ _).symm⟩
  · rintro ⟨j,rfl | rfl,rfl⟩
    · exact ⟨τ.symm (ws i),Or.inl rfl,hτ _⟩
    · exact ⟨τ.symm (ws (i+1)),Or.inr rfl,hτ _⟩
 rwa [heq_img]
private lemma p107 {v:ℕ} {K:Faces v} (hK:SC K)
 (hloc:LE 1 (RK K)) :
 ∀ s∈K,s.card ≤ 2:=by
 classical
 by_contra h;push Not at h;obtain ⟨s,hsK,hs3⟩:=h;obtain ⟨a,ha⟩:=card_pos.mp (by omega : 0 < s.card);let s1:=s.erase a
 have hs1_card : 2 ≤ s1.card:=by rw [card_erase_of_mem ha];omega
 obtain ⟨b,hb⟩:=card_pos.mp (by omega : 0 < s1.card);have hba:b≠a:=(mem_erase.mp hb).1;let s2:=s1.erase b
 have hs2_card : 1 ≤ s2.card:=by rw [card_erase_of_mem hb];omega
 obtain ⟨c,hc⟩:=card_pos.mp (by omega : 0 < s2.card);have hcb:c≠b:=(mem_erase.mp hc).1;have hca:c≠a:=(mem_erase.mp (mem_erase.mp hc).2).1
 have habc:({a,b,c}:FV v)∈K:=
  hK.2.1 s hsK _ (fun x hx=>by
   simp only [Finset.mem_insert,Finset.mem_singleton] at hx;rcases hx with rfl | rfl | rfl
   · exact ha
   · exact (mem_erase.mp hb).2
   · exact (mem_erase.mp (mem_erase.mp hc).2).2)
 let mkTri (α β γ:ℝ) (hα:0 ≤ α) (hβ:0 ≤ β) (hγ:0 ≤ γ) (hsum:α+β+γ=1):RK K:=
  ⟨fun i=>if i=a then α else if i=b then β else if i=c then γ else 0,by
   refine ⟨fun i=>by dsimp only;split_ifs <;> first | assumption | exact le_rfl,?_,{a,b,c},habc,fun i hi=>?_⟩
   · have hsub:∑ i:Fin v,(if i=a then α else if i=b then β else if i=c then γ else 0) =∑ i∈({a,b,c}:FV v),(if i=a then α else if i=b then β else if i=c then γ else 0):=by
      symm;refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi=>?_
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hi;simp [hi.1,hi.2.1,hi.2.2]
     rw [hsub,Finset.sum_insert (by simp [Ne.symm hba,Ne.symm hca]),Finset.sum_insert (by simp [Ne.symm hcb]),Finset.sum_singleton];simp [hba,hca,hcb];linarith
   · simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hi
     simp [hi.1,hi.2.1,hi.2.2]⟩
 let p:=mkTri (1 / 3) (1 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num);obtain ⟨U,hU_open,hpU,⟨e⟩⟩:=hloc p;obtain ⟨r0,hr0,hball⟩:=Metric.isOpen_iff.mp hU_open p hpU;let r:ℝ:=min (1 / 6) (r0 / 2);have hr_pos : 0 < r:=lt_min (by norm_num) (by linarith);have hr_le:r ≤ 1 / 6:=min_le_left _ _;have hr_lt : r < r0:=lt_of_le_of_lt (min_le_right _ _) (by linarith);let q1:=mkTri (1 / 3+r) (1 / 3 - r) (1 / 3) (by linarith) (by linarith) (by norm_num) (by ring);let q2:=mkTri (1 / 3) (1 / 3+r) (1 / 3 - r) (by norm_num) (by linarith) (by linarith) (by ring);let q3:=mkTri (1 / 3 - r) (1 / 3) (1 / 3+r) (by linarith) (by norm_num) (by linarith) (by ring);have hmemU:∀ q:RK K,(∀ i,|q.1 i - p.1 i| ≤ r)->q∈U:=fun q hq=>hball (lt_of_le_of_lt (p99 hr_pos.le hq) hr_lt)
 have hr_plus:|(1 / 3+r) - 1 / 3| ≤ r:=by rw [show (1 / 3+r) - 1 / 3=r by ring,abs_of_pos hr_pos]
 have hr_minus:|(1 / 3 - r) - 1 / 3| ≤ r:=by rw [show (1 / 3 - r) - 1 / 3=-r by ring,abs_neg,abs_of_pos hr_pos]
 have hr_same : |(1 / 3 : ℝ) - 1 / 3| ≤ r:=by rw [sub_self,abs_zero];exact hr_pos.le
 have hd1:∀ i,|q1.1 i - p.1 i| ≤ r:=fun i=>by
  dsimp [q1,mkTri,p];split_ifs <;> first | exact hr_plus | exact hr_minus | exact hr_same | (rw [sub_self,abs_zero];exact hr_pos.le)
 have hd2:∀ i,|q2.1 i - p.1 i| ≤ r:=fun i=>by
  dsimp [q2,mkTri,p];split_ifs <;> first | exact hr_plus | exact hr_minus | exact hr_same | (rw [sub_self,abs_zero];exact hr_pos.le)
 have hd3:∀ i,|q3.1 i - p.1 i| ≤ r:=fun i=>by
  dsimp [q3,mkTri,p];split_ifs <;> first | exact hr_plus | exact hr_minus | exact hr_same | (rw [sub_self,abs_zero];exact hr_pos.le)
 have hq1U:q1∈U:=hmemU q1 hd1;have hq2U:q2∈U:=hmemU q2 hd2;have hq3U:q3∈U:=hmemU q3 hd3;let f:U->ℝ:=fun x=>e x 0;have hf_cont:Continuous f:=(EuclideanSpace.proj 0).continuous.comp e.continuous
 have hf_inj:Function.Injective f:=fun x y hxy=>e.injective (by
  ext i;fin_cases i;exact hxy)
 have hivt:∀ (x y z:RK K) (hx:x∈U) (hy:y∈U) (hz:z∈U)
  (hxy:p46 x∪p46 y∈K) (hseg:∀ t:I,p56 x y hxy t∈U),
  f ⟨x,hx⟩ < f ⟨z,hz⟩->f ⟨z,hz⟩ < f ⟨y,hy⟩ ->
  ∃ t:I,p56 x y hxy t=z:=by
  intro x y z hx hy hz hxy hseg h1 h2;let g:ℝ->ℝ:=fun t=>f ⟨p56 x y hxy ⟨max 0 (min 1 t),⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩⟩,hseg _⟩
  have hg_cont:Continuous g:=by
   refine hf_cont.comp (Continuous.subtype_mk ?_ _);refine Continuous.subtype_mk (continuous_pi fun i=>?_) _
   have hcl : Continuous (fun t : ℝ=>max (0 : ℝ) (min 1 t)):=by fun_prop
   exact ((cCT.sub hcl).mul cCT).add (hcl.mul cCT)
  have hg0:g 0=f ⟨x,hx⟩:=by dsimp only [g];congr 1;apply Subtype.ext;ext i;change (1 - max 0 (min 1 (0:ℝ)))*x.1 i+max 0 (min 1 (0:ℝ))*y.1 i=x.1 i;norm_num
  have hg1:g 1=f ⟨y,hy⟩:=by dsimp only [g];congr 1;apply Subtype.ext;ext i;change (1 - max 0 (min 1 (1:ℝ)))*x.1 i+max 0 (min 1 (1:ℝ))*y.1 i=y.1 i;norm_num
  have hmem_ivt : f ⟨z,hz⟩∈Set.Icc (g 0) (g 1):=⟨by linarith [hg0],by linarith [hg1]⟩;obtain ⟨t,htI,hgt⟩:=intermediate_value_Icc (zero_le_one:(0:ℝ) ≤ 1) hg_cont.continuousOn hmem_ivt;dsimp only [g] at hgt;have heq_val:=congrArg Subtype.val (hf_inj hgt);refine ⟨⟨t,htI⟩,?_⟩
  have hcl_eq:(⟨max 0 (min 1 t),⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩⟩:I)=⟨t,htI⟩:=by ext;simp [min_eq_right htI.2,max_eq_right htI.1]
  exact (congrArg (p56 x y hxy) hcl_eq).symm.trans heq_val
 have hseg_ok:∀ (x y:RK K),(∀ i,|x.1 i - p.1 i| ≤ r)->(∀ i,|y.1 i - p.1 i| ≤ r) ->p46 x⊆{a,b,c}->p46 y⊆{a,b,c} ->∃ hxy:p46 x∪p46 y∈K,∀ t:I,p56 x y hxy t∈U:=by
  intro x y hx hy hsx hsy;have hxy:p46 x∪p46 y∈K:=hK.2.1 _ habc _ (Finset.union_subset hsx hsy);refine ⟨hxy,fun t=>hmemU _ fun i=>?_⟩;change |(1 - (t:ℝ))*x.1 i+(t:ℝ)*y.1 i - p.1 i| ≤ r
  have hrew:(1 - (t:ℝ))*x.1 i+(t:ℝ)*y.1 i - p.1 i =(1 - (t : ℝ))*(x.1 i - p.1 i)+(t : ℝ)*(y.1 i - p.1 i):=by ring
  rw [hrew]
  calc |(1 - (t:ℝ))*(x.1 i - p.1 i)+(t:ℝ)*(y.1 i - p.1 i)|
        ≤ |(1 - (t:ℝ))*(x.1 i - p.1 i)|+|(t:ℝ)*(y.1 i - p.1 i)|:=abs_add_le _ _
   _=(1 - (t:ℝ))*|x.1 i - p.1 i|+(t:ℝ)*|y.1 i - p.1 i|:=by rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr t.2.2),abs_of_nonneg t.2.1]
   _ ≤ (1 - (t:ℝ))*r+(t:ℝ)*r:=by nlinarith [hx i,hy i,t.2.1,t.2.2]
   _=r:=by ring
 have hsupp_mk:∀ (α β γ:ℝ) (hα:0 ≤ α) (hβ:0 ≤ β) (hγ:0 ≤ γ) (hs:α+β+γ=1),p46 (mkTri α β γ hα hβ hγ hs)⊆{a,b,c}:=fun α β γ hα hβ hγ hs i hi=>by
  by_contra hni;simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hni;have hpos:0 < (mkTri α β γ hα hβ hγ hs).1 i:=(p47 _ i).mp hi;simp [mkTri,hni.1,hni.2.1,hni.2.2] at hpos
 have hsq1 : p46 q1⊆{a,b,c}:=hsupp_mk (1 / 3+r) (1 / 3 - r) (1 / 3) (by linarith) (by linarith) (by norm_num) (by ring);have hsq2 : p46 q2⊆{a,b,c}:=hsupp_mk (1 / 3) (1 / 3+r) (1 / 3 - r) (by norm_num) (by linarith) (by linarith) (by ring);have hsq3 : p46 q3⊆{a,b,c}:=hsupp_mk (1 / 3 - r) (1 / 3) (1 / 3+r) (by linarith) (by norm_num) (by linarith) (by ring)
 have hne12:f ⟨q1,hq1U⟩≠f ⟨q2,hq2U⟩:=fun h=>by
  have:=congrArg (fun z:RK K=>z.1 a) (congrArg Subtype.val (hf_inj h));simp [q1,q2,mkTri] at this;linarith
 have hne13:f ⟨q1,hq1U⟩≠f ⟨q3,hq3U⟩:=fun h=>by
  have:=congrArg (fun z:RK K=>z.1 a) (congrArg Subtype.val (hf_inj h));simp [q1,q3,mkTri] at this;linarith
 have hne23:f ⟨q2,hq2U⟩≠f ⟨q3,hq3U⟩:=fun h=>by
  have:=congrArg (fun z:RK K=>z.1 b) (congrArg Subtype.val (hf_inj h));simp [q2,q3,mkTri,hba] at this;linarith
 have hno_between:∀ (x y z:RK K) (hx:x∈U) (hy:y∈U) (hz:z∈U),(∀ i,|x.1 i - p.1 i| ≤ r)->(∀ i,|y.1 i - p.1 i| ≤ r) ->p46 x⊆{a,b,c}->p46 y⊆{a,b,c} ->(∃ k:Fin v,x.1 k ≤ 1 / 3/\y.1 k ≤ 1 / 3/\1 / 3 < z.1 k) ->¬ (f ⟨x,hx⟩ < f ⟨z,hz⟩/\f ⟨z,hz⟩ < f ⟨y,hy⟩):=by
  rintro x y z hx hy hz hdx hdy hsx hsy ⟨k,hxk,hyk,hzk⟩ ⟨h1,h2⟩
  obtain ⟨hxy,hseg⟩:=hseg_ok x y hdx hdy hsx hsy;obtain ⟨t,ht⟩:=hivt x y z hx hy hz hxy hseg h1 h2;have hk:=congrArg (fun w:RK K=>w.1 k) ht;change (1 - (t:ℝ))*x.1 k+(t:ℝ)*y.1 k=z.1 k at hk
  nlinarith [t.2.1,t.2.2]
 have hpeak1:∃ k:Fin v,q2.1 k ≤ 1 / 3/\q3.1 k ≤ 1 / 3/\1 / 3 < q1.1 k:=⟨a,by simp [q2,mkTri],by simp [q3,mkTri];linarith,by simp [q1,mkTri];linarith⟩;have hpeak2:∃ k:Fin v,q1.1 k ≤ 1 / 3/\q3.1 k ≤ 1 / 3/\1 / 3 < q2.1 k:=⟨b,by simp [q1,mkTri,hba];linarith,by simp [q3,mkTri,hba],by simp [q2,mkTri,hba];linarith⟩;have hpeak3:∃ k:Fin v,q1.1 k ≤ 1 / 3/\q2.1 k ≤ 1 / 3/\1 / 3 < q3.1 k:=⟨c,by simp [q1,mkTri,hca,hcb],by simp [q2,mkTri,hca,hcb];linarith,by simp [q3,mkTri,hca,hcb];linarith⟩
 have hpeak1':∃ k:Fin v,q3.1 k ≤ 1 / 3/\q2.1 k ≤ 1 / 3/\1 / 3 < q1.1 k:=
  let ⟨k,h1,h2,h3⟩:=hpeak1;⟨k,h2,h1,h3⟩
 have hpeak2':∃ k:Fin v,q3.1 k ≤ 1 / 3/\q1.1 k ≤ 1 / 3/\1 / 3 < q2.1 k:=
  let ⟨k,h1,h2,h3⟩:=hpeak2;⟨k,h2,h1,h3⟩
 have hpeak3':∃ k:Fin v,q2.1 k ≤ 1 / 3/\q1.1 k ≤ 1 / 3/\1 / 3 < q3.1 k:=
  let ⟨k,h1,h2,h3⟩:=hpeak3;⟨k,h2,h1,h3⟩
 rcases lt_or_gt_of_ne hne12 with h12 | h21
 · rcases lt_or_gt_of_ne hne23 with h23 | h32
   · exact hno_between q1 q3 q2 hq1U hq3U hq2U hd1 hd3 hsq1 hsq3 hpeak2 ⟨h12,h23⟩
   · rcases lt_or_gt_of_ne hne13 with h13 | h31
     · exact hno_between q1 q2 q3 hq1U hq2U hq3U hd1 hd2 hsq1 hsq2 hpeak3 ⟨h13,h32⟩
     · exact hno_between q3 q2 q1 hq3U hq2U hq1U hd3 hd2 hsq3 hsq2 hpeak1' ⟨h31,h12⟩
 · rcases lt_or_gt_of_ne hne13 with h13 | h31
   · exact hno_between q2 q3 q1 hq2U hq3U hq1U hd2 hd3 hsq2 hsq3 hpeak1 ⟨h21,h13⟩
   · rcases lt_or_gt_of_ne hne23 with h23 | h32
     · exact hno_between q2 q1 q3 hq2U hq1U hq3U hd2 hd1 hsq2 hsq1 hpeak3' ⟨h23,h31⟩
     · exact hno_between q3 q1 q2 hq3U hq1U hq2U hd3 hd1 hsq3 hsq1 hpeak2' ⟨h32,h21⟩
private lemma p108 {v:ℕ} {K:Faces v} (hK:SC K)
 (hloc:LE 1 (RK K)) (u:Fin v)
 (Nbr:FV v) (hNbr:∀ w:Fin v,w∈Nbr↔w≠u/\({u,w}:FV v)∈K) :
 Nbr.card=2:=by
 classical
 let pu:=p44 hK u;obtain ⟨U,hU_open,hpU,⟨e⟩⟩:=hloc pu;let f:U->ℝ:=fun x=>e x 0;have hf_cont:Continuous f:=(EuclideanSpace.proj 0).continuous.comp e.continuous;have hf_inj : Function.Injective f:=fun x y hxy=>e.injective (by ext i;fin_cases i;exact hxy)
 have hivt:∀ (x y z:RK K) (hx:x∈U) (hy:y∈U) (hz:z∈U)
  (hxy:p46 x∪p46 y∈K) (hseg:∀ t:I,p56 x y hxy t∈U),
  f ⟨x,hx⟩ < f ⟨z,hz⟩->f ⟨z,hz⟩ < f ⟨y,hy⟩ ->
  ∃ t:I,p56 x y hxy t=z:=by
  intro x y z hx hy hz hxy hseg h1 h2;let g:ℝ->ℝ:=fun t=>f ⟨p56 x y hxy ⟨max 0 (min 1 t),⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩⟩,hseg _⟩
  have hg_cont:Continuous g:=by
   refine hf_cont.comp (Continuous.subtype_mk ?_ _);refine Continuous.subtype_mk (continuous_pi fun i=>?_) _
   have hcl : Continuous (fun t : ℝ=>max (0 : ℝ) (min 1 t)):=by fun_prop
   exact ((cCT.sub hcl).mul cCT).add (hcl.mul cCT)
  have hg0:g 0=f ⟨x,hx⟩:=by dsimp only [g];congr 1;apply Subtype.ext;ext i;change (1 - max 0 (min 1 (0:ℝ)))*x.1 i+max 0 (min 1 (0:ℝ))*y.1 i=x.1 i;norm_num
  have hg1:g 1=f ⟨y,hy⟩:=by dsimp only [g];congr 1;apply Subtype.ext;ext i;change (1 - max 0 (min 1 (1:ℝ)))*x.1 i+max 0 (min 1 (1:ℝ))*y.1 i=y.1 i;norm_num
  have hmem_ivt : f ⟨z,hz⟩∈Set.Icc (g 0) (g 1):=⟨by linarith [hg0],by linarith [hg1]⟩;obtain ⟨t,htI,hgt⟩:=intermediate_value_Icc (zero_le_one:(0:ℝ) ≤ 1) hg_cont.continuousOn hmem_ivt;dsimp only [g] at hgt;have heq_val:=congrArg Subtype.val (hf_inj hgt);refine ⟨⟨t,htI⟩,?_⟩
  have hcl_eq:(⟨max 0 (min 1 t),⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩⟩:I)=⟨t,htI⟩:=by ext;simp [min_eq_right htI.2,max_eq_right htI.1]
  exact (congrArg (p56 x y hxy) hcl_eq).symm.trans heq_val
 have hne0:Nbr.card≠0:=by
  intro h0
  have hstar_sing:p52 K u={pu}:=by
   ext x;constructor
   · intro hx;have hu_mem:u∈p46 x:=(p54 x u).mp hx
     have hsupp_eq:p46 x={u}:=by
      ext w;constructor
      · intro hw;by_contra hwu;simp only [Finset.mem_singleton] at hwu
        have he:({u,w}:FV v)∈K:=hK.2.1 (p46 x) (p49 hK x) _ (fun z hz=>by
         simp only [Finset.mem_insert,Finset.mem_singleton] at hz;rcases hz with rfl | rfl <;> assumption)
        have hwN:w∈Nbr:=(hNbr w).mpr ⟨hwu,he⟩;have:=card_pos.mpr ⟨w,hwN⟩;omega
      · intro hw;simp only [Finset.mem_singleton] at hw;subst hw;exact hu_mem
     ext i;by_cases hiu:i=u
     · subst hiu;have hsum:=x.2.2.1;have hzero:∀ j∈(FU:FV v),j≠i->x.1 j=0:=fun j _ hji=>p48 x (by rw [hsupp_eq];simp [hji]);rw [Finset.sum_eq_single i hzero (by simp)] at hsum;simp [pu,p45,hsum]
     · have hxi0 : x.1 i=0:=p48 x (by rw [hsupp_eq];simp [hiu]);simp [pu,p45,hiu,hxi0]
   · intro hx;rw [Set.mem_singleton_iff.mp hx];exact (p55 hK u u).mpr rfl
  have hopen_sing:IsOpen ({e ⟨pu,hpU⟩}:Set (EuclideanSpace ℝ (Fin 1))):=by
   have:({e ⟨pu,hpU⟩}:Set (EuclideanSpace ℝ (Fin 1)))=e '' {x:U | x.1∈p52 K u}:=by
    ext y;simp only [Set.mem_singleton_iff,Set.mem_image,Set.mem_ofPred_eq,hstar_sing];constructor
    · rintro rfl;exact ⟨⟨pu,hpU⟩,rfl,rfl⟩
    · rintro ⟨x,hx,rfl⟩;congr 1;exact Subtype.ext hx
   rw [this];exact e.isOpenMap _ ((p53 K u).preimage cSV)
  obtain ⟨ε,hε,hball⟩:=Metric.isOpen_iff.mp hopen_sing (e ⟨pu,hpU⟩) rfl;let vε:EuclideanSpace ℝ (Fin 1):=WithLp.toLp 2 ![ε / 2]
  have hvε_norm:‖vε‖=ε / 2:=by
   have hsq:‖vε‖ ^ 2=(ε / 2) ^ 2:=by rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_one];simp [vε,Real.norm_eq_abs,abs_of_pos hε]
   nlinarith [norm_nonneg vε]
  let y:EuclideanSpace ℝ (Fin 1):=e ⟨pu,hpU⟩+vε
  have hy_mem:y∈Metric.ball (e ⟨pu,hpU⟩) ε:=by rw [Metric.mem_ball,dist_eq_norm,show y - e ⟨pu,hpU⟩=vε by simp [y],hvε_norm];linarith
  have hy_eq:y=e ⟨pu,hpU⟩:=Set.mem_singleton_iff.mp (hball hy_mem);have:=congrArg (fun z:EuclideanSpace ℝ (Fin 1)=>z 0) hy_eq;have hv0:vε 0=ε / 2:=rfl;change e ⟨pu,hpU⟩ 0+vε 0=e ⟨pu,hpU⟩ 0 at this;rw [hv0] at this;linarith
 have hne1:Nbr.card≠1:=by
  intro h1;obtain ⟨w,hNw⟩:=card_eq_one.mp h1
  have hwN : w∈Nbr:=by rw [hNw];simp
  have hwu:w≠u:=((hNbr w).mp hwN).1;have huw:({u,w}:FV v)∈K:=((hNbr w).mp hwN).2
  have hsupp_uw:∀ x∈p52 K u,p46 x⊆{u,w}:=fun x hx i hi=>by
   by_cases hiu:i=u
   · simp [hiu]
   · have he:({u,i}:FV v)∈K:=hK.2.1 (p46 x) (p49 hK x) _ (fun z hz=>by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl | rfl;exact (p54 x z).mp hx;exact hi)
     have hiN:i∈({w}:FV v):=by rw [←hNw];exact (hNbr i).mpr ⟨hiu,he⟩
     simp [Finset.mem_singleton.mp hiN]
  have hopenW:IsOpen (U∩p52 K u):=hU_open.inter (p53 K u);obtain ⟨r0,hr0,hballW⟩:=Metric.isOpen_iff.mp hopenW pu ⟨hpU,(p55 hK u u).mpr rfl⟩;let r:ℝ:=min (1 / 2) r0;have hr_pos : 0 < r:=lt_min (by norm_num) hr0;let V:Set (RK K):={x | x∈p52 K u/\x.1 w < r}
  have hV_open:IsOpen V:=(p53 K u).inter
   (isOpen_Iio.preimage ((continuous_apply w).comp cSV))
  have hV_sub_U:V⊆U:=fun x ⟨hxS,hxw⟩=>by
   have hdist:dist x pu < r0:=by
    refine lt_of_le_of_lt (p99 (x.2.1 w) fun i=>?_) (lt_of_lt_of_le hxw (min_le_right _ _))
    have hsum_uw:x.1 u+x.1 w=1:=by
     calc x.1 u+x.1 w=∑ j∈({u,w}:FV v),x.1 j:=(Finset.sum_pair hwu.symm).symm
      _=∑ j:Fin v,x.1 j:=Finset.sum_subset (Finset.subset_univ _) fun j _ hj=>p48 x fun hs=>hj (hsupp_uw x hxS hs)
      _=1:=x.2.2.1
    by_cases hiu:i=u
    · subst hiu;rw [p45,if_pos rfl,show x.1 i - 1=-x.1 w by linarith,abs_neg,abs_of_nonneg (x.2.1 w)]
    · by_cases hiw:i=w
      · subst hiw;rw [p45,if_neg hiu,sub_zero,abs_of_nonneg (x.2.1 i)]
      · rw [p45,if_neg hiu,p48 x (fun hs=>by
         have:=hsupp_uw x hxS hs;simp [hiu,hiw] at this),sub_self,abs_zero]
        exact x.2.1 w
   exact (hballW hdist).1
  have hV_img_open:IsOpen (e '' {x:U | x.1∈V}):=e.isOpenMap _ (hV_open.preimage cSV)
  have hpuV:pu∈V:=⟨(p55 hK u u).mpr rfl,by
   change (p44 hK u).1 w < r;rw [p45,if_neg hwu];exact hr_pos⟩
  obtain ⟨ε,hε,hball_V⟩:=Metric.isOpen_iff.mp hV_img_open (e ⟨pu,hpU⟩) ⟨⟨pu,hpU⟩,hpuV,rfl⟩;let vε:EuclideanSpace ℝ (Fin 1):=WithLp.toLp 2 ![ε / 2]
  have hvε_norm:‖vε‖=ε / 2:=by
   have hsq:‖vε‖ ^ 2=(ε / 2) ^ 2:=by rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_one];simp [vε,Real.norm_eq_abs,abs_of_pos hε]
   nlinarith [norm_nonneg vε]
  have hv0:vε 0=ε / 2:=rfl;let y1:EuclideanSpace ℝ (Fin 1):=e ⟨pu,hpU⟩ - vε;let y2:EuclideanSpace ℝ (Fin 1):=e ⟨pu,hpU⟩+vε
  have hy1_mem:y1∈Metric.ball (e ⟨pu,hpU⟩) ε:=by rw [Metric.mem_ball,dist_eq_norm,show y1 - e ⟨pu,hpU⟩=-vε by simp [y1],norm_neg,hvε_norm];linarith
  have hy2_mem:y2∈Metric.ball (e ⟨pu,hpU⟩) ε:=by rw [Metric.mem_ball,dist_eq_norm,show y2 - e ⟨pu,hpU⟩=vε by simp [y2],hvε_norm];linarith
  obtain ⟨x1,hx1V,hx1e⟩:=hball_V hy1_mem;obtain ⟨x2,hx2V,hx2e⟩:=hball_V hy2_mem
  have hf1:f x1 < f ⟨pu,hpU⟩:=by dsimp [f];rw [hx1e];change e ⟨pu,hpU⟩ 0 - vε 0 < e ⟨pu,hpU⟩ 0;rw [hv0];linarith
  have hf2:f ⟨pu,hpU⟩ < f x2:=by dsimp [f];rw [hx2e];change e ⟨pu,hpU⟩ 0 < e ⟨pu,hpU⟩ 0+vε 0;rw [hv0];linarith
  have hx1_wpos:0 < x1.1.1 w:=by
   by_contra h0;push Not at h0;have hxw0:x1.1.1 w=0:=le_antisymm h0 (x1.1.2.1 w)
   have hx1_eq:x1.1=pu:=by
    ext i;by_cases hiu:i=u
    · subst hiu
      have hsum_uw:x1.1.1 i+x1.1.1 w=1:=by
       calc x1.1.1 i+x1.1.1 w=∑ j∈({i,w}:FV v),x1.1.1 j:=(Finset.sum_pair hwu.symm).symm
        _=∑ j:Fin v,x1.1.1 j:=Finset.sum_subset (Finset.subset_univ _) fun j _ hj=>p48 x1.1 fun hs=>hj (hsupp_uw x1.1 hx1V.1 hs)
        _=1:=x1.1.2.2.1
      simp [pu,p45];linarith
    · by_cases hiw:i=w
      · subst hiw;simp [pu,p45,hwu,hxw0]
      · have hxi0:x1.1.1 i=0:=p48 x1.1 (fun hs=>by
         have:=hsupp_uw x1.1 hx1V.1 hs;simp [hiu,hiw] at this)
        simp [pu,p45,hiu,hxi0]
   have:x1=⟨pu,hpU⟩:=Subtype.ext hx1_eq;rw [this] at hf1;exact lt_irrefl _ hf1
  have hx2_wpos:0 < x2.1.1 w:=by
   by_contra h0;push Not at h0;have hxw0:x2.1.1 w=0:=le_antisymm h0 (x2.1.2.1 w)
   have hx2_eq:x2.1=pu:=by
    ext i;by_cases hiu:i=u
    · subst hiu
      have hsum_uw:x2.1.1 i+x2.1.1 w=1:=by
       calc x2.1.1 i+x2.1.1 w=∑ j∈({i,w}:FV v),x2.1.1 j:=(Finset.sum_pair hwu.symm).symm
        _=∑ j:Fin v,x2.1.1 j:=Finset.sum_subset (Finset.subset_univ _) fun j _ hj=>p48 x2.1 fun hs=>hj (hsupp_uw x2.1 hx2V.1 hs)
        _=1:=x2.1.2.2.1
      simp [pu,p45];linarith
    · by_cases hiw:i=w
      · subst hiw;simp [pu,p45,hwu,hxw0]
      · have hxi0:x2.1.1 i=0:=p48 x2.1 (fun hs=>by
         have:=hsupp_uw x2.1 hx2V.1 hs;simp [hiu,hiw] at this)
        simp [pu,p45,hiu,hxi0]
   have:x2=⟨pu,hpU⟩:=Subtype.ext hx2_eq;rw [this] at hf2;exact lt_irrefl _ hf2
  have hxy:p46 x1.1∪p46 x2.1∈K:=hK.2.1 _ huw _ (Finset.union_subset (hsupp_uw x1.1 hx1V.1) (hsupp_uw x2.1 hx2V.1))
  have hseg_U:∀ t:I,p56 x1.1 x2.1 hxy t∈U:=fun t=>hV_sub_U ⟨by
   change 0 < (1 - (t:ℝ))*x1.1.1 u+(t:ℝ)*x2.1.1 u;have hu1:0 < x1.1.1 u:=hx1V.1;have hu2:0 < x2.1.1 u:=hx2V.1
   by_cases ht0:(t:ℝ)=0
   · rw [ht0];linarith
   · have:0 < (t:ℝ):=lt_of_le_of_ne t.2.1 (Ne.symm ht0);nlinarith [t.2.2],
   by
    change (1 - (t:ℝ))*x1.1.1 w+(t:ℝ)*x2.1.1 w < r
    by_cases ht0:(t:ℝ)=0
    · rw [ht0];linarith [hx1V.2]
    · have htpos:0 < (t:ℝ):=lt_of_le_of_ne t.2.1 (Ne.symm ht0);have:(t:ℝ)*x2.1.1 w < (t:ℝ)*r:=mul_lt_mul_of_pos_left hx2V.2 htpos
      nlinarith [hx1V.2,t.2.2]⟩
  obtain ⟨t,ht⟩:=hivt x1.1 x2.1 pu x1.2 x2.2 hpU hxy hseg_U hf1 hf2;have hw_val:=congrArg (fun z:RK K=>z.1 w) ht;change (1 - (t:ℝ))*x1.1.1 w+(t:ℝ)*x2.1.1 w=(p44 hK u).1 w at hw_val;rw [p45,if_neg hwu] at hw_val
  by_cases ht0:(t:ℝ)=0
  · rw [ht0] at hw_val;linarith
  · have:0 < (t:ℝ):=lt_of_le_of_ne t.2.1 (Ne.symm ht0);nlinarith [t.2.2]
 have hle2:Nbr.card ≤ 2:=by
  by_contra hgt;push Not at hgt;obtain ⟨w1,hw1⟩:=card_pos.mp (by omega : 0 < Nbr.card)
  have hc1 : 2 ≤ (Nbr.erase w1).card:=by rw [card_erase_of_mem hw1];omega
  obtain ⟨w2,hw2⟩:=card_pos.mp (by omega : 0 < (Nbr.erase w1).card);have h21:w2≠w1:=(mem_erase.mp hw2).1;have hw2N:w2∈Nbr:=(mem_erase.mp hw2).2
  have hc2 : 1 ≤ ((Nbr.erase w1).erase w2).card:=by rw [card_erase_of_mem hw2];omega
  obtain ⟨w3,hw3⟩:=card_pos.mp (by omega : 0 < ((Nbr.erase w1).erase w2).card);have h32:w3≠w2:=(mem_erase.mp hw3).1;have h31:w3≠w1:=(mem_erase.mp (mem_erase.mp hw3).2).1;have hw3N:w3∈Nbr:=(mem_erase.mp (mem_erase.mp hw3).2).2;obtain ⟨r0,hr0,hballU⟩:=Metric.isOpen_iff.mp hU_open pu hpU;let r:ℝ:=min (1 / 2) (r0 / 2);have hr_pos : 0 < r:=lt_min (by norm_num) (by linarith);have hr_le1 : r ≤ 1:=le_trans (min_le_left _ _) (by norm_num);have hr_lt : r < r0:=lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let rayPt (w:Fin v) (hw:w∈Nbr):RK K:=
   p56 pu (p44 hK w) (by
    rw [p51,p51]
    have : ({u} : FV v)∪{w}={u,w}:=by ext j;simp
    rw [this];exact ((hNbr w).mp hw).2) ⟨r,hr_pos.le,hr_le1⟩
  have hsupp_ray:∀ (w:Fin v) (hw:w∈Nbr),p46 pu∪p46 (rayPt w hw)∈K:=fun w hw=>by
   refine hK.2.1 {u,w} ((hNbr w).mp hw).2 _ (Finset.union_subset ?_ ?_)
   · rw [p51];simp
   · refine (p58 _ _ _ _).trans ?_;rw [p51,p51];intro j hj;simp at hj ⊢;exact hj
  have hrayU:∀ (w:Fin v) (hw:w∈Nbr) (t:I),p56 pu (rayPt w hw) (hsupp_ray w hw) t∈U:=by
   intro w hw t;apply hballU;refine lt_of_le_of_lt (p99 hr_pos.le fun i=>?_) hr_lt;change |(1 - (t:ℝ))*pu.1 i+(t:ℝ)*((1 - r)*pu.1 i+r*(p44 hK w).1 i) - pu.1 i| ≤ r
   have hrew:(1 - (t:ℝ))*pu.1 i+(t:ℝ)*((1 - r)*pu.1 i+r*(p44 hK w).1 i) - pu.1 i =(t : ℝ)*r*((p44 hK w).1 i - pu.1 i):=by ring
   rw [hrew,abs_mul,abs_mul,abs_of_nonneg t.2.1,abs_of_pos hr_pos]
   have habs:|(p44 hK w).1 i - pu.1 i| ≤ 1:=by dsimp [pu];rw [p45,p45];split_ifs <;> norm_num
   calc (t:ℝ)*r*|(p44 hK w).1 i - pu.1 i|
         ≤ (t:ℝ)*r*1:=mul_le_mul_of_nonneg_left habs (mul_nonneg t.2.1 hr_pos.le)
    _ ≤ 1*r:=by nlinarith [t.2.2,hr_pos]
    _=r:=one_mul r
  have hray_end:∀ (w:Fin v) (hw:w∈Nbr),rayPt w hw∈U:=fun w hw=>by
   have heq:p56 pu (rayPt w hw) (hsupp_ray w hw) 1=rayPt w hw:=by ext i;change (1 - (1:ℝ))*pu.1 i+(1:ℝ)*(rayPt w hw).1 i=(rayPt w hw).1 i;ring
   exact heq▸hrayU w hw 1
  have hq1U:rayPt w1 hw1∈U:=hray_end w1 hw1;have hq2U:rayPt w2 hw2N∈U:=hray_end w2 hw2N;have hq3U:rayPt w3 hw3N∈U:=hray_end w3 hw3N
  have hne_pu:∀ (w:Fin v) (hw:w∈Nbr) (hU:rayPt w hw∈U),f ⟨rayPt w hw,hU⟩≠f ⟨pu,hpU⟩:=by intro w hw hU heq;have hval:=congrArg (fun z:RK K=>z.1 w) (congrArg Subtype.val (hf_inj heq));have hwu:w≠u:=((hNbr w).mp hw).1;change (1 - r)*(p44 hK u).1 w+r*(p44 hK w).1 w=(p44 hK u).1 w at hval;simp [p45,hwu] at hval;linarith
  have hno_same_side:∀ (wa wb:Fin v) (hwa:wa∈Nbr) (hwb:wb∈Nbr)
   (hUa:rayPt wa hwa∈U) (hUb:rayPt wb hwb∈U),wa≠wb ->
   ¬ ((f ⟨pu,hpU⟩ < f ⟨rayPt wa hwa,hUa⟩/\f ⟨pu,hpU⟩ < f ⟨rayPt wb hwb,hUb⟩) \/(f ⟨rayPt wa hwa,hUa⟩ < f ⟨pu,hpU⟩/\f ⟨rayPt wb hwb,hUb⟩ < f ⟨pu,hpU⟩)):=by
   intro wa wb hwa hwb hUa hUb hne hside
   have hne_f:f ⟨rayPt wa hwa,hUa⟩≠f ⟨rayPt wb hwb,hUb⟩:=fun h=>by
    have hval:=congrArg (fun z:RK K=>z.1 wa) (congrArg Subtype.val (hf_inj h));have hwau:wa≠u:=((hNbr wa).mp hwa).1;change (1 - r)*pu.1 wa+r*(p44 hK wa).1 wa=(1 - r)*pu.1 wa+r*(p44 hK wb).1 wa at hval;simp [pu,p45,hwau,hne] at hval;linarith
   have hcontra:∀ (wc wd:Fin v) (hwc:wc∈Nbr) (hwd:wd∈Nbr)
    (hUc:rayPt wc hwc∈U) (hUd:rayPt wd hwd∈U),wc≠wd ->
    (f ⟨pu,hpU⟩ < f ⟨rayPt wc hwc,hUc⟩/\f ⟨rayPt wc hwc,hUc⟩ < f ⟨rayPt wd hwd,hUd⟩) \/
    (f ⟨rayPt wd hwd,hUd⟩ < f ⟨rayPt wc hwc,hUc⟩/\f ⟨rayPt wc hwc,hUc⟩ < f ⟨pu,hpU⟩)->False:=by
    intro wc wd hwc hwd hUc hUd hcd hord
    have hmem_k:p46 pu∪p46 (rayPt wd hwd)∈K:=by
     refine hK.2.1 {u,wd} ((hNbr wd).mp hwd).2 _ (Finset.union_subset ?_ ?_)
     · rw [p51];simp
     · refine (p58 _ _ _ _).trans ?_;rw [p51,p51];intro j hj;simp at hj ⊢;exact hj
    have hwt:∃ t:I,p56 pu (rayPt wd hwd) hmem_k t=rayPt wc hwc:=by
     rcases hord with ⟨h1,h2⟩ | ⟨h1,h2⟩
     · exact hivt pu (rayPt wd hwd) (rayPt wc hwc) hpU hUd hUc hmem_k (hrayU wd hwd) h1 h2
     · have hmem_k' : p46 (rayPt wd hwd)∪p46 pu∈K:=by rwa [Finset.union_comm]
       have hseg':∀ t:I,p56 (rayPt wd hwd) pu hmem_k' t∈U:=fun t=>by
        have heq:p56 (rayPt wd hwd) pu hmem_k' t=p56 pu (rayPt wd hwd) hmem_k (σ t):=by ext i;simp only [p56,unitInterval.coe_symm_eq];ring
        rw [heq];exact hrayU wd hwd (σ t)
       obtain ⟨t,ht⟩:=hivt (rayPt wd hwd) pu (rayPt wc hwc) hUd hpU hUc hmem_k' hseg' h1 h2;refine ⟨σ t,?_⟩
       have heq:p56 pu (rayPt wd hwd) hmem_k (σ t)=p56 (rayPt wd hwd) pu hmem_k' t:=by ext i;simp only [p56,unitInterval.coe_symm_eq];ring
       rw [heq,ht]
    obtain ⟨t,ht⟩:=hwt;have hval:=congrArg (fun z:RK K=>z.1 wc) ht;have hwcu:wc≠u:=((hNbr wc).mp hwc).1;change (1 - (t:ℝ))*pu.1 wc+(t:ℝ)*((1 - r)*pu.1 wc+r*(p44 hK wd).1 wc) =(1 - r)*pu.1 wc+r*(p44 hK wc).1 wc at hval;simp [pu,p45,hwcu,hcd] at hval;linarith
   rcases hside with ⟨ha,hb⟩ | ⟨ha,hb⟩
   · rcases lt_or_gt_of_ne hne_f with hab | hba
     · exact hcontra wa wb hwa hwb hUa hUb hne (Or.inl ⟨ha,hab⟩)
     · exact hcontra wb wa hwb hwa hUb hUa hne.symm (Or.inl ⟨hb,hba⟩)
   · rcases lt_or_gt_of_ne hne_f with hab | hba
     · exact hcontra wb wa hwb hwa hUb hUa hne.symm (Or.inr ⟨hab,hb⟩)
     · exact hcontra wa wb hwa hwb hUa hUb hne (Or.inr ⟨hba,ha⟩)
  rcases lt_or_gt_of_ne (hne_pu w1 hw1 hq1U) with h1 | h1
  · rcases lt_or_gt_of_ne (hne_pu w2 hw2N hq2U) with h2 | h2
    · exact hno_same_side w1 w2 hw1 hw2N hq1U hq2U h21.symm (Or.inr ⟨h1,h2⟩)
    · rcases lt_or_gt_of_ne (hne_pu w3 hw3N hq3U) with h3 | h3
      · exact hno_same_side w1 w3 hw1 hw3N hq1U hq3U h31.symm (Or.inr ⟨h1,h3⟩)
      · exact hno_same_side w2 w3 hw2N hw3N hq2U hq3U h32.symm (Or.inl ⟨h2,h3⟩)
  · rcases lt_or_gt_of_ne (hne_pu w2 hw2N hq2U) with h2 | h2
    · rcases lt_or_gt_of_ne (hne_pu w3 hw3N hq3U) with h3 | h3
      · exact hno_same_side w2 w3 hw2N hw3N hq2U hq3U h32.symm (Or.inr ⟨h2,h3⟩)
      · exact hno_same_side w1 w3 hw1 hw3N hq1U hq3U h31.symm (Or.inl ⟨h1,h3⟩)
    · exact hno_same_side w1 w2 hw1 hw2N hq1U hq2U h21.symm (Or.inl ⟨h1,h2⟩)
 omega
end LocalManifold
section ComponentsAndD1AndEuler
local instance instFintypeSimpEdge3 {v:ℕ} (K:Faces v):Fintype (p75 K):=Fintype.ofFinite _
local instance instFintypeSimpTri3 {v:ℕ} (K:Faces v):Fintype (p76 K):=Fintype.ofFinite _
private lemma p109 {v:ℕ} {K:Faces v} {u w:Fin v} (h:p70 K u w) :
 p70 K w u:=by
 obtain ⟨n,ws,hws,hw0,hwn⟩:=h;refine ⟨n,fun i=>ws (n - i),fun i hi=>?_,by simpa using hwn,by simpa using hw0⟩
 have h1 : n - (i+1) < n:=by omega
 have h2 : n - (i+1)+1=n - i:=by omega
 have hmem:=hws (n - (i+1)) h1;rw [h2,Finset.pair_comm] at hmem;exact hmem
private lemma p110 {v:ℕ} {K:Faces v} {u w z:Fin v}
 (h1:p70 K u w) (h2:p70 K w z):p70 K u z:=by
 obtain ⟨n1,ws1,hws1,h10,h1n⟩:=h1;obtain ⟨n2,ws2,hws2,h20,h2n⟩:=h2;refine ⟨n1+n2,fun i=>if i ≤ n1 then ws1 i else ws2 (i - n1),fun i hi=>?_,?_,?_⟩
 · by_cases hi1:i+1 ≤ n1
   · have hi0 : i ≤ n1:=by omega
     simp only [if_pos hi0,if_pos hi1];exact hws1 i (by omega)
   · by_cases hi0:i ≤ n1
     · have heq : i=n1:=by omega
       rw [heq];simp only [le_refl,↓reduceIte,if_neg (by omega : ¬ (n1+1 ≤ n1)),show n1+1 - n1=1 by omega,h1n,←h20];exact hws2 0 (by omega)
     · simp only [if_neg hi0,if_neg hi1,show i+1 - n1=(i - n1)+1 by omega];exact hws2 (i - n1) (by omega)
 · simp [h10]
 · by_cases hn2:n2=0
   · subst hn2;simp [h1n,←h20,h2n]
   · simp [show ¬ (n1+n2 ≤ n1) by omega,h2n]
private def p111 {v:ℕ} (K:Faces v) (u:Fin v):FV v:=by classical exact FU.filter (p70 K u)
private lemma p112 {v:ℕ} {K:Faces v} {u w:Fin v} :
 w∈p111 K u↔p70 K u w:=by
 classical simp [p111]
private lemma p113 {v:ℕ} (K:Faces v) (u:Fin v):u∈p111 K u:=p112.mpr (p71 K u)
private lemma p114 {v:ℕ} {K:Faces v} {u w:Fin v} (h:w∈p111 K u) :
 p111 K w=p111 K u:=by
 ext z;simp only [p112];exact ⟨fun h1=>p110 (p112.mp h) h1,fun h1=>p110 (p109 (p112.mp h)) h1⟩
private def p115 {v:ℕ} (K:Faces v):Finset (FV v):=by classical exact FU.image (p111 K)
private lemma p116 {v:ℕ} (K:Faces v) (u:Fin v):p111 K u∈p115 K:=by classical exact Finset.mem_image.mpr ⟨u,Finset.mem_univ _,rfl⟩
private lemma p117 {v:ℕ} {K:Faces v} {C:FV v} (hC:C∈p115 K) :
 C.Nonempty:=by
 classical
 obtain ⟨u,_,rfl⟩:=Finset.mem_image.mp hC;exact ⟨u,p113 K u⟩
private lemma p118 {v:ℕ} {K:Faces v} {C:FV v} (hC:C∈p115 K)
 {u:Fin v} (hu:u∈C):C=p111 K u:=by
 classical
 obtain ⟨w,_,rfl⟩:=Finset.mem_image.mp hC;exact (p114 hu).symm
private lemma p119 {v:ℕ} {K:Faces v} {C1 C2:FV v}
 (h1:C1∈p115 K) (h2:C2∈p115 K) (hne:C1≠C2):Disjoint C1 C2:=by
 rw [Finset.disjoint_left];intro u hu1 hu2;exact hne ((p118 h1 hu1).trans (p118 h2 hu2).symm)
private def p120 {v:ℕ} (K:Faces v) (C:FV v) (eC:Fin C.card ≃ C) :
 Faces C.card:=
 {s | s.image (fun i=>(eC i).1)∈K}
private lemma p121 {v:ℕ} {K:Faces v} (hK:SC K)
 (C:FV v) (eC:Fin C.card ≃ C) :
 SC (p120 K C eC):=by
 refine ⟨?_,fun s hs t hts=>?_,fun i=>?_⟩
 · change (∅:Finset (Fin C.card)).image (fun i=>(eC i).1)∈K;simpa using hK.1
 · exact hK.2.1 _ hs _ (Finset.image_subset_image hts)
 · change ({i}:Finset (Fin C.card)).image (fun j=>(eC j).1)∈K;rw [Finset.image_singleton];exact hK.2.2 (eC i).1
private lemma p122 {v:ℕ} {K:Faces v} {C:FV v} (hC:C∈p115 K)
 (eC:Fin C.card ≃ C) (a b:Fin C.card) :
 p70 (p120 K C eC) a b:=by
 have hCeq:C=p111 K (eC a).1:=p118 hC (eC a).2;have hreach:p70 K (eC a).1 (eC b).1:=p112.mp (hCeq▸(eC b).2);obtain ⟨n,ws,hws,hw0,hwn⟩:=hreach
 have hmemC:∀ k,k ≤ n->ws k∈C:=by intro k hk;rw [hCeq,p112];refine ⟨k,ws,fun i hi=>hws i (by omega),hw0,rfl⟩
 let wsC:ℕ->Fin C.card:=fun k=>if hk:k ≤ n then eC.symm ⟨ws k,hmemC k hk⟩ else b;refine ⟨n,wsC,fun i hi=>?_,?_,?_⟩
 · have hi0 : i ≤ n:=by omega
   have hi1 : i+1 ≤ n:=by omega
   change ({wsC i,wsC (i+1)}:Finset (Fin C.card)).image (fun j=>(eC j).1)∈K
   have himg:({wsC i,wsC (i+1)}:Finset (Fin C.card)).image (fun j=>(eC j).1) =
    {ws i,ws (i+1)}:=by
    ext z;simp [wsC,hi0,hi1]
   rw [himg];exact hws i hi
 · dsimp [wsC];apply eC.injective;apply Subtype.ext;simpa using hw0
 · dsimp [wsC];rw [dif_pos le_rfl];apply eC.injective;apply Subtype.ext;simpa using hwn
private lemma p123 {v:ℕ} {K:Faces v} (hK:SC K)
 (hv:0 < v) (hconn:∀ u w:Fin v,p70 K u w) :
 ConnectedSpace (RK K):=by
 let v0:Fin v:=⟨0,hv⟩
 have hpath_vert:∀ u:Fin v,Nonempty (Path (p44 hK v0) (p44 hK u)):=fun u=>by
  obtain ⟨n,ws,hws,hw0,hwn⟩:=hconn v0 u;exact ⟨(p67 hK ws n hws).cast (by rw [hw0]) (by rw [hwn])⟩
 have hpc:IsPathConnected (Set.univ:Set (RK K)):=by
  refine ⟨p44 hK v0,Set.mem_univ _,fun x _=>?_⟩;obtain ⟨u,hu⟩:=p50 x;obtain ⟨p1⟩:=hpath_vert u
  have hsu:p46 (p44 hK u)∪p46 x∈K:=by rw [p51];have : ({u} : FV v)∪p46 x=p46 x:=Finset.union_eq_right.mpr (by simpa using hu);rw [this];exact p49 hK x
  exact ⟨p1.trans (p57 hsu),fun _=>Set.mem_univ _⟩
 exact { isPreconnected_univ:=hpc.isConnected.isPreconnected,toNonempty:=⟨p44 hK v0⟩ }
private def p124 {v:ℕ} (K:Faces v) (C:FV v):Set (RK K):=⋃ u∈C,p52 K u
private lemma p125 {v:ℕ} {K:Faces v} (hK:SC K)
 {C:FV v} (hC:C∈p115 K) (x:RK K) :
 x∈p124 K C↔p46 x⊆C:=by
 constructor
 · intro hx w hw;simp only [p124,Set.mem_iUnion] at hx;obtain ⟨u,huC,hxu⟩:=hx;have hu_supp:u∈p46 x:=(p54 x u).mp hxu
   have hpair:({u,w}:FV v)∈K:=hK.2.1 (p46 x) (p49 hK x) _ (fun z hz=>by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption)
   rw [p118 hC huC,p112];exact p72 (p71 K u) hpair
 · intro hsub;obtain ⟨u,hu⟩:=p50 x;exact Set.mem_biUnion (hsub hu) ((p54 x u).mpr hu)
private lemma p126 {v:ℕ} {K:Faces v} (hK:SC K)
 {C:FV v} (hC:C∈p115 K):IsClopen (p124 K C):=by
 have hopen:IsOpen (p124 K C):=isOpen_biUnion fun u _=>p53 K u;refine ⟨?_,hopen⟩
 have hcompl:(p124 K C)ᶜ=⋃ u∈Cᶜ,p52 K u:=by
  ext x;simp only [Set.mem_compl_iff,Set.mem_iUnion,p125 hK hC];constructor
  · intro hnsub;rw [Finset.not_subset] at hnsub;obtain ⟨u,hu_s,hu_nC⟩:=hnsub;exact ⟨u,Finset.mem_compl.mpr hu_nC,(p54 x u).mpr hu_s⟩
  · rintro ⟨u,hu_nC,hxu⟩ hsub
    exact (Finset.mem_compl.mp hu_nC) (hsub ((p54 x u).mp hxu))
 exact isOpen_compl_iff.mp (hcompl▸isOpen_biUnion fun u _=>p53 K u)
private def p127 {v:ℕ} {K:Faces v} (hK:SC K)
 {C:FV v} (hC:C∈p115 K) (eC:Fin C.card ≃ C) :
 p124 K C ≃ₜ RK (p120 K C eC):=by
 classical
 let toFun:p124 K C->RK (p120 K C eC):=fun x=>
  ⟨fun i=>x.1.1 (eC i).1,by
   have hsub:p46 x.1⊆C:=(p125 hK hC x.1).mp x.2;refine ⟨fun i=>x.1.2.1 _,?_,?_⟩
   · calc ∑ i:Fin C.card,x.1.1 (eC i).1=∑ u∈C,x.1.1 u:=by rw [←Finset.sum_coe_sort C];exact Equiv.sum_comp eC (fun u:C=>x.1.1 u.1)
      _=∑ u:Fin v,x.1.1 u:=Finset.sum_subset (Finset.subset_univ C) fun u _ hu=>p48 x.1 fun hs=>hu (hsub hs)
      _=1:=x.1.2.2.1
   · let sC:Finset (Fin C.card):=FU.filter (fun i=>(eC i).1∈p46 x.1);refine ⟨sC,?_,fun i hi=>?_⟩
     · change sC.image (fun j=>(eC j).1)∈K;refine hK.2.1 (p46 x.1) (p49 hK x.1) _ (fun u hu=>?_);simp only [Finset.mem_image,sC,mem_filter] at hu;obtain ⟨j,⟨_,hj⟩,rfl⟩:=hu;exact hj
     · have hnot : (eC i).1∉p46 x.1:=by simpa [sC] using hi
       exact p48 x.1 hnot⟩
 let invFun:RK (p120 K C eC)->p124 K C:=fun y=>
  let xfun:Fin v->ℝ:=fun u=>if hu:u∈C then y.1 (eC.symm ⟨u,hu⟩) else 0
  let x:RK K:=⟨xfun,by
   refine ⟨fun u=>by dsimp [xfun];split_ifs;exact y.2.1 _;exact le_rfl,?_,?_⟩
   · calc ∑ u:Fin v,xfun u=∑ u∈C,xfun u:=by symm;exact Finset.sum_subset (Finset.subset_univ C) fun u _ hu=>by simp [xfun,hu]
      _=∑ i:Fin C.card,y.1 i:=by
           rw [←Finset.sum_coe_sort C];refine (Equiv.sum_comp eC (fun u:C=>xfun u.1)).symm.trans ?_
           exact sum_congr rfl fun i _=>by simp [xfun,(eC i).2]
      _=1:=y.2.2.1
   · obtain ⟨sC,hsC,hys⟩:=y.2.2.2;refine ⟨sC.image (fun i=>(eC i).1),hsC,fun u hu=>?_⟩;dsimp [xfun];split_ifs with huC
     · apply hys;intro hmem;exact hu (Finset.mem_image.mpr ⟨eC.symm ⟨u,huC⟩,hmem,by simp⟩)
     · rfl⟩
  have hxC:x∈p124 K C:=by rw [p125 hK hC];intro u hu;by_contra huC;have hpos:0 < x.1 u:=(p47 x u).mp hu;simp [x,xfun,huC] at hpos
  ⟨x,hxC⟩
 exact {
  toFun:=toFun
  invFun:=invFun
  left_inv:=fun x=>by
   apply Subtype.ext;ext u;dsimp [invFun,toFun];split_ifs with huC
   · simp
   · symm;exact p48 x.1 fun hs=>huC ((p125 hK hC x.1).mp x.2 hs)
  right_inv:=fun y=>by
   ext i;dsimp [toFun,invFun];simp [(eC i).2]
  continuous_toFun:=continuous_induced_rng.mpr (continuous_pi fun i=>
   (continuous_apply (eC i).1).comp (cSV.comp cSV))
  continuous_invFun:=continuous_induced_rng.mpr (continuous_induced_rng.mpr (continuous_pi fun u=>by
   dsimp only [Function.comp_apply]
   by_cases huC:u∈C
   · have heq:(fun y:RK (p120 K C eC)=>(invFun y).1.1 u) =fun y=>y.1 (eC.symm ⟨u,huC⟩):=by funext y;simp [invFun,huC]
     rw [heq];exact (continuous_apply _).comp cSV
   · have heq:(fun y:RK (p120 K C eC)=>(invFun y).1.1 u)=fun _=>0:=by
      funext y;simp [invFun,huC]
     rw [heq];exact cCT))
 }
private def p128 (d:ℕ) (c:EuclideanSpace ℝ (Fin d)) {ε:ℝ} (hε:0 < ε) :
 Metric.ball c ε ≃ₜ EuclideanSpace ℝ (Fin d):=by
 let toF:Metric.ball c ε->EuclideanSpace ℝ (Fin d):=fun y=>(1 / (ε - ‖y.1 - c‖)) • (y.1 - c)
 let invF:EuclideanSpace ℝ (Fin d)->Metric.ball c ε:=fun z=>
  ⟨c+(ε / (1+‖z‖)) • z,by
   rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (by positivity)]
   have h1 : 0 < 1+‖z‖:=by linarith [norm_nonneg z]
   rw [div_mul_eq_mul_div,div_lt_iff₀ h1]
   nlinarith [norm_nonneg z]⟩
 exact {
  toFun:=toF
  invFun:=invF
  left_inv:=fun y=>by
   apply Subtype.ext
   have hlt : ‖y.1 - c‖ < ε:=by rw [←dist_eq_norm];exact Metric.mem_ball.mp y.2
   have hpos:0 < ε - ‖y.1 - c‖:=sub_pos.mpr hlt
   have hnorm:‖toF y‖=‖y.1 - c‖ / (ε - ‖y.1 - c‖):=by dsimp [toF];rw [norm_smul,Real.norm_of_nonneg (by positivity),one_div,div_eq_inv_mul]
   have h1:1+‖toF y‖=ε / (ε - ‖y.1 - c‖):=by rw [hnorm];field_simp [hpos.ne'];ring
   change c+(ε / (1+‖toF y‖)) • ((1 / (ε - ‖y.1 - c‖)) • (y.1 - c))=y.1;rw [h1,smul_smul]
   have hcoef:(ε / (ε / (ε - ‖y.1 - c‖)))*(1 / (ε - ‖y.1 - c‖))=1:=by field_simp [hε.ne',hpos.ne']
   rw [hcoef,one_smul,add_sub_cancel]
  right_inv:=fun z=>by
   have h1 : 0 < 1+‖z‖:=by linarith [norm_nonneg z]
   have hnorm:‖(invF z).1 - c‖=ε*‖z‖ / (1+‖z‖):=by dsimp [invF];rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (by positivity),div_mul_eq_mul_div]
   have hsub:ε - ‖(invF z).1 - c‖=ε / (1+‖z‖):=by rw [hnorm];field_simp [h1.ne'];ring
   change (1 / (ε - ‖(invF z).1 - c‖)) • ((c+(ε / (1+‖z‖)) • z) - c)=z;rw [hsub,add_sub_cancel_left,smul_smul]
   have hcoef:(1 / (ε / (1+‖z‖)))*(ε / (1+‖z‖))=1:=by field_simp [hε.ne',h1.ne']
   rw [hcoef,one_smul]
  continuous_toFun:=by have hd:Continuous (fun y:Metric.ball c ε=>y.1 - c):=cSV.sub cCT;have hden:Continuous (fun y:Metric.ball c ε=>ε - ‖y.1 - c‖):=cCT.sub hd.norm;have hne:∀ y:Metric.ball c ε,ε - ‖y.1 - c‖≠0:=fun y=>(sub_pos.mpr (by rw [←dist_eq_norm];exact Metric.mem_ball.mp y.2)).ne';exact (cCT.div hden hne).smul hd
  continuous_invFun:=continuous_induced_rng.mpr (cCT.add
   ((cCT.div (cCT.add continuous_norm)
    (fun z=>(by linarith [norm_nonneg z] : 0 < 1+‖z‖).ne')).smul continuous_id))
 }
private lemma p129 {d:ℕ} {X:Type} [TopologicalSpace X]
 (hloc:LE d X) {A:Set X} (hA:IsOpen A) :
 LE d A:=by
 intro x;obtain ⟨U,hU_open,hxU,⟨e⟩⟩:=hloc x.1;have himg_open:IsOpen (e '' {u:U | u.1∈A}):=e.isOpenMap _ (hA.preimage cSV);obtain ⟨ε,hε,hball⟩:=Metric.isOpen_iff.mp himg_open (e ⟨x.1,hxU⟩) ⟨⟨x.1,hxU⟩,x.2,rfl⟩;let V:Set A:={a:A | ∃ hU:a.1∈U,e ⟨a.1,hU⟩∈Metric.ball (e ⟨x.1,hxU⟩) ε}
 have hV_open:IsOpen V:=by
  have hV_eq:V=Subtype.val ⁻¹' (Subtype.val '' (e ⁻¹' Metric.ball (e ⟨x.1,hxU⟩) ε)):=by
   ext a;simp only [V,Set.mem_ofPred_eq,Set.mem_preimage,Set.mem_image];constructor
   · rintro ⟨hU,hb⟩;exact ⟨⟨a.1,hU⟩,hb,rfl⟩
   · rintro ⟨⟨y,hU⟩,hb,hy⟩
     have hy':y=a.1:=hy;have hsub:(⟨a.1,hy'▸hU⟩:U)=⟨y,hU⟩:=Subtype.ext hy'.symm;exact ⟨hy'▸hU,hsub.symm▸hb⟩
  rw [hV_eq];have hopen_sub:IsOpen (Subtype.val '' (e ⁻¹' Metric.ball (e ⟨x.1,hxU⟩) ε):Set X):=hU_open.isOpenMap_subtype_val _ (Metric.isOpen_ball.preimage e.continuous);exact hopen_sub.preimage cSV
 have hxV:x∈V:=⟨hxU,Metric.mem_ball_self hε⟩
 let eV:V ≃ₜ Metric.ball (e ⟨x.1,hxU⟩) ε:={
  toFun:=fun a=>⟨e ⟨a.1.1,a.2.1⟩,a.2.2⟩
  invFun:=fun z=>
   have hzA:(e.symm z.1).1∈A:=by
    obtain ⟨u,huA,hue⟩:=hball z.2
    have : e.symm z.1=u:=by rw [←hue,e.symm_apply_apply]
    exact this▸huA
   ⟨⟨(e.symm z.1).1,hzA⟩,(e.symm z.1).2,by simp [z.2]⟩
  left_inv:=fun a=>by apply Subtype.ext;apply Subtype.ext;simp
  right_inv:=fun z=>by apply Subtype.ext;simp
  continuous_toFun:=by have h0:Continuous (fun a:V=>a.1.1):=cSV.comp cSV;have h1:Continuous (fun a:V=>(⟨a.1.1,a.2.1⟩:U)):=continuous_induced_rng.mpr h0;exact continuous_induced_rng.mpr (e.continuous.comp h1)
  continuous_invFun:=by
   have h1:Continuous (fun z:Metric.ball (e ⟨x.1,hxU⟩) ε=>(e.symm z.1).1):=cSV.comp (e.symm.continuous.comp cSV)
   have h2:Continuous (fun z:Metric.ball (e ⟨x.1,hxU⟩) ε=>
    (⟨(e.symm z.1).1,by
     obtain ⟨u,huA,hue⟩:=hball z.2
     have : e.symm z.1=u:=by rw [←hue,e.symm_apply_apply]
     exact this▸huA⟩:A)):=continuous_induced_rng.mpr h1
   exact continuous_induced_rng.mpr h2
 }
 exact ⟨V,hV_open,hxV,⟨eV.trans (p128 d (e ⟨x.1,hxU⟩) hε)⟩⟩
private lemma p130 {d:ℕ} {X Y:Type} [TopologicalSpace X] [TopologicalSpace Y]
 (hloc:LE d X) (e:X ≃ₜ Y):LE d Y:=by
 intro y;obtain ⟨U,hU_open,hyU,⟨φ⟩⟩:=hloc (e.symm y);refine ⟨e '' U,e.isOpenMap U hU_open,⟨e.symm y,hyU,e.apply_symm_apply y⟩,⟨?_⟩⟩
 let ψ:(e '' U:Set Y) ≃ₜ U:={
  toFun:=fun z=>⟨e.symm z.1,by
   obtain ⟨u,hu,hue⟩:=z.2;rw [←hue,e.symm_apply_apply];exact hu⟩
  invFun:=fun u=>⟨e u.1,⟨u.1,u.2,rfl⟩⟩
  left_inv:=fun z=>by apply Subtype.ext;simp
  right_inv:=fun u=>by apply Subtype.ext;simp
  continuous_toFun:=continuous_induced_rng.mpr (e.symm.continuous.comp cSV)
  continuous_invFun:=continuous_induced_rng.mpr (e.continuous.comp cSV)
 }
 exact ψ.trans φ
private lemma p131 {d v:ℕ} {K:Faces v} (hK:SC K)
 (hloc:LE d (RK K)) {C:FV v} (hC:C∈p115 K)
 (eC:Fin C.card ≃ C):LE d (RK (p120 K C eC)):=
 p130
  (p129 hloc (p126 hK hC).2)
  (p127 hK hC eC)
private lemma p132 {v v₀:ℕ} {K:Faces v} {K0:Faces v₀}
 (hK:SC K) (hK0:SC K0)
 (e:RK K ≃ₜ RK K0) :
 ∃ τ:{C // C∈p115 K} ≃ {C0 // C0∈p115 K0},∀ C:{C // C∈p115 K},e '' p124 K C.1=p124 K0 (τ C).1:=by
 classical
 have hcomp_conn:∀ {w:ℕ} {M:Faces w} (hM:SC M)
  {C:FV w} (hC:C∈p115 M),IsConnected (p124 M C):=by
  intro w M hM C hC;let eC:Fin C.card ≃ C:=(equivFinOfCardEq (card_coe C)).symm;have hpos:0 < C.card:=card_pos.mpr (p117 hC)
  have hconnM:ConnectedSpace (RK (p120 M C eC)):=
   p123 (p121 hM C eC) hpos
    (p122 hC eC)
  have hconnS:ConnectedSpace (p124 M C):=
   (p127 hM hC eC).symm.surjective.connectedSpace
    (p127 hM hC eC).symm.continuous
  exact isConnected_iff_connectedSpace.mpr hconnS
 have hcover:∀ {w:ℕ} {M:Faces w} (hM:SC M) (x:RK M),∃ C∈p115 M,x∈p124 M C:=by intro w M hM x;obtain ⟨u,hu⟩:=p50 x;exact ⟨p111 M u,p116 M u,Set.mem_biUnion (p113 M u) ((p54 x u).mpr hu)⟩
 have hmap_comp:∀ {w₁ w₂:ℕ} {M1:Faces w₁} {M2:Faces w₂}
  (hM₁:SC M1) (hM2:SC M2)
  (φ:RK M1 ≃ₜ RK M2)
  {C₁:Finset (Fin w₁)} (hC1:C₁∈p115 M1),
  ∃ C₂∈p115 M2,φ '' p124 M1 C₁=p124 M2 C₂:=by
  intro w₁ w₂ M1 M2 hM₁ hM2 φ C₁ hC1;have hconn1:IsConnected (φ '' p124 M1 C₁):=(hcomp_conn hM₁ hC1).image φ φ.continuous.continuousOn;obtain ⟨y,hy⟩:=hconn1.nonempty;obtain ⟨C₂,hC2,hy2⟩:=hcover hM2 y;refine ⟨C₂,hC2,Set.Subset.antisymm ?_ ?_⟩
  ·
   have hcl2:=p126 hM2 hC2;by_contra hnsub;rw [Set.not_subset] at hnsub;obtain ⟨z,hz1,hz2⟩:=hnsub
   have hsplit : φ '' p124 M1 C₁⊆p124 M2 C₂∪(p124 M2 C₂)ᶜ:=fun _ _=>by simp
   have:=hconn1.isPreconnected (p124 M2 C₂) (p124 M2 C₂)ᶜ hcl2.2 hcl2.1.isOpen_compl
    hsplit ⟨y,hy,hy2⟩ ⟨z,hz1,hz2⟩
   obtain ⟨w,_,hw1,hw2⟩:=this;exact hw2 hw1
  ·
   have hcl1:IsClopen (φ '' p124 M1 C₁):=⟨(φ.isClosedMap _ (p126 hM₁ hC1).1),(φ.isOpenMap _ (p126 hM₁ hC1).2)⟩;have hconn2:=hcomp_conn hM2 hC2;by_contra hnsub;rw [Set.not_subset] at hnsub;obtain ⟨z,hz2,hz1⟩:=hnsub
   have:=hconn2.isPreconnected (φ '' p124 M1 C₁) (φ '' p124 M1 C₁)ᶜ
    hcl1.2 hcl1.1.isOpen_compl (fun _ _=>by simp) ⟨y,hy2,hy⟩ ⟨z,hz2,hz1⟩
   obtain ⟨w,_,hw1,hw2⟩:=this;exact hw2 hw1
 have huniq:∀ {w:ℕ} {M:Faces w} (hM:SC M)
  {C₁ C₂:FV w} (h1:C₁∈p115 M) (h2:C₂∈p115 M),
  p124 M C₁=p124 M C₂->C₁=C₂:=by
  intro w M hM C₁ C₂ h1 h2 heq;by_contra hne;obtain ⟨u,hu⟩:=p117 h1;have hv1:p44 hM u∈p124 M C₁:=Set.mem_biUnion hu ((p55 hM u u).mpr rfl);have hv2:p44 hM u∈p124 M C₂:=heq▸hv1;have hsub2:p46 (p44 hM u)⊆C₂:=(p125 hM h2 _).mp hv2;have hu2 : u∈C₂:=hsub2 (by rw [p51];simp);exact Finset.disjoint_left.mp (p119 h1 h2 hne) hu hu2
 let fwd:{C // C∈p115 K}->{C0 // C0∈p115 K0}:=fun C=>⟨(hmap_comp hK hK0 e C.2).choose,(hmap_comp hK hK0 e C.2).choose_spec.1⟩;have hfwd_eq:∀ C:{C // C∈p115 K},e '' p124 K C.1=p124 K0 (fwd C).1:=fun C=>(hmap_comp hK hK0 e C.2).choose_spec.2;let bwd:{C0 // C0∈p115 K0}->{C // C∈p115 K}:=fun C0=>⟨(hmap_comp hK0 hK e.symm C0.2).choose,(hmap_comp hK0 hK e.symm C0.2).choose_spec.1⟩;have hbwd_eq:∀ C0:{C0 // C0∈p115 K0},e.symm '' p124 K0 C0.1=p124 K (bwd C0).1:=fun C0=>(hmap_comp hK0 hK e.symm C0.2).choose_spec.2
 refine ⟨{
  toFun:=fwd
  invFun:=bwd
  left_inv:=fun C=>Subtype.ext (huniq hK (bwd (fwd C)).2 C.2 (by
   rw [←hbwd_eq (fwd C),←hfwd_eq C,←Set.image_comp]
   ext x;simp))
  right_inv:=fun C0=>Subtype.ext (huniq hK0 (fwd (bwd C0)).2 C0.2 (by
   rw [←hfwd_eq (bwd C0),←hbwd_eq C0,←Set.image_comp]
   ext x;simp))
 },hfwd_eq⟩
private lemma p133 {v d:ℕ} {K:Faces v} (hK:SC K) (hd:0 < d)
 (eC:∀ C:FV v,Fin C.card ≃ C) :
 topSimplexCount K d =∑ C∈p115 K,topSimplexCount (p120 K C (eC C)) d:=by
 classical
 have hfin_K:Fintype {s:FV v // s∈K/\s.card=d+1}:=Subtype.fintype _;have hfin_C:∀ C∈p115 K,Fintype {s:Finset (Fin C.card) // s∈p120 K C (eC C)/\s.card=d+1}:=fun C _=>Subtype.fintype _;rw [topSimplexCount,card_eq_fintype_card]
 have hsum:∑ C∈p115 K,topSimplexCount (p120 K C (eC C)) d =
  Fintype.card (Σ C:{C // C∈p115 K},
   {s:Finset (Fin C.1.card) // s∈p120 K C.1 (eC C.1)/\s.card=d+1}):=by
  rw [Fintype.card_sigma,←Finset.sum_coe_sort (p115 K)];refine sum_congr rfl fun C _=>?_;rw [topSimplexCount,card_eq_fintype_card]
 rw [hsum]
 have hsub_comp:∀ (s:FV v),s∈K->s.card=d+1 ->∃ C∈p115 K,s⊆C:=by
  intro s hs hsc;obtain ⟨u,hu⟩:=card_pos.mp (by omega : 0 < s.card);refine ⟨p111 K u,p116 K u,fun w hw=>?_⟩;rw [p112]
  have hpair:({u,w}:FV v)∈K:=hK.2.1 s hs _ (fun z hz=>by
   simp only [Finset.mem_insert,Finset.mem_singleton] at hz;rcases hz with rfl | rfl <;> assumption)
  exact p72 (p71 K u) hpair
 have hcomp_uniq:∀ (s:FV v) (hs:s.card=d+1)
  {C₁ C₂:FV v} (h1:C₁∈p115 K) (h2:C₂∈p115 K),
  s⊆C₁->s⊆C₂->C₁=C₂:=by
  intro s hs C₁ C₂ h1 h2 hsub1 hsub2;obtain ⟨u,hu⟩:=card_pos.mp (by omega : 0 < s.card);exact (p118 h1 (hsub1 hu)).trans (p118 h2 (hsub2 hu)).symm
 let equiv:{s:FV v // s∈K/\s.card=d+1} ≃
  (Σ C:{C // C∈p115 K},
   {s:Finset (Fin C.1.card) // s∈p120 K C.1 (eC C.1)/\s.card=d+1}):={
  toFun:=fun ⟨s,hs,hsc⟩=>
   let C:=(hsub_comp s hs hsc).choose;have hC:C∈p115 K:=(hsub_comp s hs hsc).choose_spec.1;have hsub:s⊆C:=(hsub_comp s hs hsc).choose_spec.2;let sC:Finset (Fin C.card):=FU.filter (fun i=>(eC C i).1∈s)
   have himg:sC.image (fun i=>(eC C i).1)=s:=by
    ext u;simp only [Finset.mem_image,sC,mem_filter,Finset.mem_univ,true_and];constructor
    · rintro ⟨i,hi,rfl⟩;exact hi
    · intro hu;exact ⟨(eC C).symm ⟨u,hsub hu⟩,by simpa using hu,by simp⟩
   have hcard:sC.card=d+1:=by have hinj:Function.Injective (fun i:Fin C.card=>(eC C i).1):=Subtype.val_injective.comp (eC C).injective;rw [←Finset.card_image_of_injective sC hinj,himg,hsc]
   ⟨⟨C,hC⟩,⟨sC,by change sC.image (fun i=>(eC C i).1)∈K;rw [himg];exact hs,hcard⟩⟩
  invFun:=fun ⟨⟨C,_⟩,⟨sC,hsC,hsc⟩⟩=>
   ⟨sC.image (fun i=>(eC C i).1),hsC,by
    have hinj:Function.Injective (fun i:Fin C.card=>(eC C i).1):=Subtype.val_injective.comp (eC C).injective
    rw [Finset.card_image_of_injective sC hinj,hsc]⟩
  left_inv:=fun ⟨s,hs,hsc⟩=>by
   apply Subtype.ext;dsimp only;set C:=(hsub_comp s hs hsc).choose;have hsub:s⊆C:=(hsub_comp s hs hsc).choose_spec.2;ext u;simp only [Finset.mem_image,mem_filter,Finset.mem_univ,true_and];constructor
   · rintro ⟨i,hi,rfl⟩;exact hi
   · intro hu;refine ⟨(eC C).symm ⟨u,hsub hu⟩,?_,?_⟩
     · rw [(eC C).apply_symm_apply];exact hu
     · rw [(eC C).apply_symm_apply]
  right_inv:=fun ⟨⟨C,hC⟩,⟨sC,hsC,hsc⟩⟩=>by
   have hinj:Function.Injective (fun i:Fin C.card=>(eC C i).1):=Subtype.val_injective.comp (eC C).injective
   have hcard_img:(sC.image (fun i=>(eC C i).1)).card=d+1:=by rw [Finset.card_image_of_injective sC hinj,hsc]
   have hsubC:sC.image (fun i=>(eC C i).1)⊆C:=by intro u hu;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hu;exact (eC C i).2
   have hC_eq:(hsub_comp (sC.image (fun i=>(eC C i).1)) hsC hcard_img).choose=C:=
    hcomp_uniq _ hcard_img (hsub_comp _ hsC hcard_img).choose_spec.1 hC
     (hsub_comp _ hsC hcard_img).choose_spec.2 hsubC
   refine Sigma.ext (Subtype.ext hC_eq) ?_
   have hheq:∀ (C':{C // C∈p115 K}) (hC':C'=⟨C,hC⟩)
    (s':{s:Finset (Fin C'.1.card) // s∈p120 K C'.1 (eC C'.1)/\s.card=d+1}),
    (∀ i:Fin C'.1.card,i∈s'.1↔(eC C'.1 i).1∈sC.image (fun j=>(eC C j).1)) ->
    HEq s' (⟨sC,hsC,hsc⟩:{s:Finset (Fin C.card) // s∈p120 K C (eC C)/\s.card=d+1}):=by
    rintro _ rfl s' hs'
    apply heq_of_eq;apply Subtype.ext;ext i;rw [hs' i,Finset.mem_image];exact ⟨fun ⟨j,hj,hji⟩=>hinj hji▸hj,fun hi=>⟨i,hi,rfl⟩⟩
   exact hheq _ (Subtype.ext hC_eq) _ (fun i=>by simp)
 }
 exact Fintype.card_congr equiv
private lemma p134 {v:ℕ} {K1 K2:Faces v}
 (hK1:SC K1) (hK2:SC K2)
 (τ:{C // C∈p115 K1} ≃ {C // C∈p115 K2})
 (e₁:∀ C:FV v,Fin C.card ≃ C)
 (e₂:∀ C:FV v,Fin C.card ≃ C)
 (hiso:∀ C:{C // C∈p115 K1},∃ φ:Fin C.1.card ≃ Fin (τ C).1.card,∀ s:Finset (Fin C.1.card),s∈p120 K1 C.1 (e₁ C.1) ↔s.map φ.toEmbedding∈p120 K2 (τ C).1 (e₂ (τ C).1)) :
 IsCombinatoriallyIsomorphic K1 K2:=by
 classical
 let φC:∀ C:{C // C∈p115 K1},C.1 ≃ (τ C).1:=fun C=>(e₁ C.1).symm.trans ((hiso C).choose.trans (e₂ (τ C).1))
 have hφC_iff:∀ (C:{C // C∈p115 K1}) (s:FV v) (hs:s⊆C.1),s∈K1↔(s.attach.image (fun u=>(φC C ⟨u.1,hs u.2⟩).1))∈K2:=by
  intro C s hs;let sIdx:Finset (Fin C.1.card):=FU.filter (fun i=>(e₁ C.1 i).1∈s)
  have hsIdx_img:sIdx.image (fun i=>(e₁ C.1 i).1)=s:=by ext u;simp only [Finset.mem_image,sIdx,mem_filter,Finset.mem_univ,true_and];exact ⟨fun ⟨i,hi,h⟩=>h▸hi,fun hu=>⟨(e₁ C.1).symm ⟨u,hs hu⟩,by simpa using hu,by simp⟩⟩
  have h1:s∈K1↔sIdx∈p120 K1 C.1 (e₁ C.1):=by change s∈K1↔sIdx.image (fun i=>(e₁ C.1 i).1)∈K1;rw [hsIdx_img]
  have h2:=(hiso C).choose_spec sIdx
  have h3:(sIdx.map (hiso C).choose.toEmbedding).image (fun j=>(e₂ (τ C).1 j).1) =s.attach.image (fun u=>(φC C ⟨u.1,hs u.2⟩).1):=by
   ext w;simp only [Finset.mem_image,Finset.mem_map,Equiv.coe_toEmbedding,Finset.mem_attach,true_and,Subtype.exists,sIdx,mem_filter,Finset.mem_univ];constructor
   · rintro ⟨j,⟨i,hi,rfl⟩,rfl⟩
     refine ⟨(e₁ C.1 i).1,hi,?_⟩;simp [φC]
   · rintro ⟨u,hu,rfl⟩
     refine ⟨(hiso C).choose ((e₁ C.1).symm ⟨u,hs hu⟩),⟨(e₁ C.1).symm ⟨u,hs hu⟩,by simpa using hu,rfl⟩,?_⟩;simp [φC]
  rw [h1,h2];change (sIdx.map (hiso C).choose.toEmbedding).image (fun j=>(e₂ (τ C).1 j).1)∈K2↔_;rw [h3]
 let fwd:Fin v->Fin v:=fun u=>
  let C:{C // C∈p115 K1}:=⟨p111 K1 u,p116 K1 u⟩
  (φC C ⟨u,p113 K1 u⟩).1
 let bwd:Fin v->Fin v:=fun w=>
  let C₂:{C // C∈p115 K2}:=⟨p111 K2 w,p116 K2 w⟩;let C₁:=τ.symm C₂
  ((φC C₁).symm ⟨w,by
   have:(τ C₁).1=p111 K2 w:=congrArg Subtype.val (τ.apply_symm_apply C₂)
   rw [this];exact p113 K2 w⟩).1
 have hfwd_comp:∀ (C:{C // C∈p115 K1}) (u:Fin v) (hu:u∈C.1),fwd u=(φC C ⟨u,hu⟩).1:=by
  intro C u hu;have hCeq:(⟨p111 K1 u,p116 K1 u⟩:{C // C∈p115 K1})=C:=Subtype.ext (p118 C.2 hu).symm;dsimp [fwd]
  cases hCeq
  rfl
 have hleft:Function.LeftInverse bwd fwd:=by
  intro u;let C₁:{C // C∈p115 K1}:=⟨p111 K1 u,p116 K1 u⟩;have hw_mem:fwd u∈(τ C₁).1:=(φC C₁ ⟨u,p113 K1 u⟩).2;have hC2eq:(⟨p111 K2 (fwd u),p116 K2 (fwd u)⟩:{C // C∈p115 K2})=τ C₁:=Subtype.ext (p118 (τ C₁).2 hw_mem).symm;dsimp [bwd]
  have hC1eq:τ.symm ⟨p111 K2 (fwd u),p116 K2 (fwd u)⟩=C₁:=by rw [hC2eq,τ.symm_apply_apply]
  have:∀ (C':{C // C∈p115 K1}) (h':C'=C₁) (hw':fwd u∈(τ C').1),((φC C').symm ⟨fwd u,hw'⟩).1=u:=by
   rintro _ rfl hw'
   have harg:(⟨fwd u,hw'⟩:(τ C₁).1)=φC C₁ ⟨u,p113 K1 u⟩:=Subtype.ext rfl;rw [harg,(φC C₁).symm_apply_apply]
  exact this _ hC1eq _
 have hright:Function.RightInverse bwd fwd:=by
  intro w;let C₂:{C // C∈p115 K2}:=⟨p111 K2 w,p116 K2 w⟩;let C₁:=τ.symm C₂
  have hu_mem:bwd w∈C₁.1:=((φC C₁).symm ⟨w,by
   have:(τ C₁).1=p111 K2 w:=congrArg Subtype.val (τ.apply_symm_apply C₂)
   rw [this];exact p113 K2 w⟩).2
  rw [hfwd_comp C₁ (bwd w) hu_mem]
  have harg:(⟨bwd w,hu_mem⟩:C₁.1)=(φC C₁).symm ⟨w,by
   have:(τ C₁).1=p111 K2 w:=congrArg Subtype.val (τ.apply_symm_apply C₂)
   rw [this];exact p113 K2 w⟩:=Subtype.ext rfl
  rw [harg,(φC C₁).apply_symm_apply]
 let π:Equiv.Perm (Fin v):=⟨fwd,bwd,hleft,hright⟩;refine ⟨π,fun s=>?_⟩
 by_cases hs0:s=∅
 · subst hs0;simp [hK1.1,hK2.1]
 · obtain ⟨u,hu⟩:=Finset.nonempty_iff_ne_empty.mpr hs0;let C₁:{C // C∈p115 K1}:=⟨p111 K1 u,p116 K1 u⟩
   by_cases hsub:s⊆C₁.1
   · rw [hφC_iff C₁ s hsub]
     have hmap_eq:s.map π.toEmbedding=s.attach.image (fun x=>(φC C₁ ⟨x.1,hsub x.2⟩).1):=by
      ext w;simp only [Finset.mem_map,Equiv.coe_toEmbedding,Finset.mem_image,Finset.mem_attach,true_and,Subtype.exists];constructor
      · rintro ⟨x,hx,rfl⟩;exact ⟨x,hx,(hfwd_comp C₁ x (hsub hx)).symm⟩
      · rintro ⟨x,hx,rfl⟩;exact ⟨x,hx,hfwd_comp C₁ x (hsub hx)⟩
     rw [hmap_eq]
   ·
    have hnot1:s∉K1:=fun hsK=>hsub fun x hx=>by
     rw [p112]
     have hpair:({u,x}:FV v)∈K1:=hK1.2.1 s hsK _ (fun z hz=>by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz;rcases hz with rfl | rfl <;> assumption)
     exact p72 (p71 K1 u) hpair
    have hnot2:s.map π.toEmbedding∉K2:=fun hsK=>by
     rw [Finset.not_subset] at hsub;obtain ⟨x,hx_s,hx_notC⟩:=hsub
     have hpair2:({π u,π x}:FV v)∈K2:=hK2.2.1 _ hsK _ (fun z hz=>by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz;rcases hz with rfl | rfl
      · exact Finset.mem_map.mpr ⟨u,hu,rfl⟩
      · exact Finset.mem_map.mpr ⟨x,hx_s,rfl⟩)
     have hreach2:p70 K2 (π u) (π x):=p72 (p71 K2 _) hpair2;have hpu:π u∈(τ C₁).1:=(φC C₁ ⟨u,p113 K1 u⟩).2;have hC2_u:(τ C₁).1=p111 K2 (π u):=p118 (τ C₁).2 hpu
     have hpx_in_τC1 : π x∈(τ C₁).1:=by rw [hC2_u,p112];exact hreach2
     let Cx:{C // C∈p115 K1}:=⟨p111 K1 x,p116 K1 x⟩;have hpx_in_τCx:π x∈(τ Cx).1:=(φC Cx ⟨x,p113 K1 x⟩).2
     have hτeq:τ Cx=τ C₁:=Subtype.ext ((p118 (τ Cx).2 hpx_in_τCx).trans
      (p118 (τ C₁).2 hpx_in_τC1).symm)
     have hCx_eq:Cx=C₁:=τ.injective hτeq
     have hx_in_C1 : x∈C₁.1:=by rw [←congrArg Subtype.val hCx_eq];exact p113 K1 x
     exact hx_notC hx_in_C1
    exact iff_of_false hnot1 hnot2
private lemma p135 {v:ℕ} {K:Faces v} (hK:SC K)
 (x0:RK K) :
 Finite (p3 (RK K) x0)/\Nat.card (p3 (RK K) x0) ≤ 2 ^ (v*v):=by
 obtain ⟨w,hw⟩:=p50 x0
 have hsu:p46 x0∪p46 (p44 hK w)∈K:=by rw [p51];have : p46 x0∪{w}=p46 x0:=Finset.union_eq_left.mpr (by simpa using hw);rw [this];exact p49 hK x0
 let α:Path x0 (p44 hK w):=p57 hsu;have h:=p73 hK w;have:Finite (p3 (RK K) (p44 hK w)):=h.1
 exact ⟨Finite.of_equiv _ (p3.m4 α).symm,
  by rw [card_congr (p3.m4 α)];exact h.2⟩
private structure p136 (d v₀ n:ℕ) where
 v:ℕ
 K:Faces v
 hK:SC K
 hv:0 < v
 hconn:∀ a b:Fin v,p70 K a b
 hloc:LE d (RK K)
 htop:topSimplexCount K d=n
 hZ2:∀ u:Fin v,Nat.card (p3 (RK K) (p44 hK u)) ≤ 2 ^ (v₀*v₀)
private lemma p137 {d v₀:ℕ} {K0:Faces v₀}
 (hd:0 < d) (hd2:d ≤ 2) (hK0:SC K0)
 (hloc0:LE d (RK K0))
 (B:ℕ) (hB:1 ≤ B) (Code:ℕ->Type)
 (hCode_fin:∀ n,Finite (Code n))
 (hCode_card:∀ n,1 ≤ n->Nat.card (Code n) ≤ B ^ n)
 (hNonempty_top:p136 d v₀ 0->False)
 (enc:∀ n,p136 d v₀ n->Code n)
 (hEnc_iso:∀ {n:ℕ} (M1 M2:p136 d v₀ n),enc n M1=enc n M2 ->∃ φ:Fin M1.v ≃ Fin M2.v,∀ s:Finset (Fin M1.v),s∈M1.K↔s.map φ.toEmbedding∈M2.K) :
 ∃ C:ℝ,0 < C/\∀ N:ℕ,(count K0 d N:ℝ) ≤ C ^ N:=by
 classical
 by_cases hv₀:v₀=0
 ·
  refine ⟨1,zero_lt_one,fun N=>?_⟩
  have hR0_empty:IsEmpty (RK K0):=⟨fun x=>by
   have hsum:=x.2.2.1
   have h0 : ∑ i : Fin v₀,x.1 i=0:=Finset.sum_eq_zero fun i _=>by have:=i.2;omega
   linarith⟩
  have hv_zero:∀ v (K:Triangulations K0 d N v),v=0:=fun v K=>by
   by_contra hv_ne;obtain ⟨e⟩:=K.2.2.2;exact hR0_empty.false (e (p44 K.2.1 ⟨0,Nat.pos_of_ne_zero hv_ne⟩))
  by_cases hN0:N=0
  · subst hN0
    have hcnt:count K0 d 0 ≤ 1:=by
     rw [count,mul_zero,zero_add,Finset.range_one,Finset.sum_singleton]
     have hsub:Subsingleton (Triangulations K0 d 0 0):=⟨fun A B=>by
      apply Subtype.ext;ext s;have hs0:s=∅:=Finset.eq_empty_of_isEmpty s
      subst hs0;exact iff_of_true A.2.1.1 B.2.1.1⟩
     have hqsub:Subsingleton (Quot (fun K L:Triangulations K0 d 0 0=>
      IsCombinatoriallyIsomorphic K.val L.val)):=⟨fun a b=>by
      induction a using Quot.ind;induction b using Quot.ind
      congr 1;exact Subsingleton.elim _ _⟩
     by_cases hne:Nonempty (Quot (fun K L:Triangulations K0 d 0 0=>
      IsCombinatoriallyIsomorphic K.val L.val))
     · have:Unique (Quot (fun K L:Triangulations K0 d 0 0=>
        IsCombinatoriallyIsomorphic K.val L.val)):=
        { default:=hne.some,uniq:=fun x=>Subsingleton.elim x _ }
       rw [Nat.card_unique]
     · have:IsEmpty (Quot (fun K L:Triangulations K0 d 0 0=>
        IsCombinatoriallyIsomorphic K.val L.val)):=⟨fun x=>hne ⟨x⟩⟩
       rw [Nat.card_eq_zero.mpr (Or.inl ‹_›)];norm_num
    have : (count K0 d 0 : ℝ) ≤ 1:=by exact_mod_cast hcnt
    simpa using this
  · have hcnt0:count K0 d N=0:=by
     rw [count];refine Finset.sum_eq_zero fun v _=>?_;rw [Nat.card_eq_zero];left
     refine ⟨fun q=>by
      induction q using Quot.ind with
      | _ K=>
       have hv0:=hv_zero v K
       have htop0:topSimplexCount K.1 d=0:=by
        rw [topSimplexCount,Nat.card_eq_zero];left;refine ⟨fun ⟨s,_,hsc⟩=>?_⟩
        have : s=∅:=by subst hv0;exact Finset.eq_empty_of_isEmpty s
        rw [this] at hsc;simp at hsc
       exact hN0 (K.2.2.1.symm.trans htop0)⟩
    rw [hcnt0];simp
 ·
  have hv0_pos:0 < v₀:=Nat.pos_of_ne_zero hv₀;set c:=(p115 K0).card;have hc_pos:0 < c:=card_pos.mpr ⟨p111 K0 ⟨0,hv0_pos⟩,p116 K0 _⟩;let Cval:ℕ:=4*2 ^ c*B
  have hCval_pos : 0 < Cval:=by positivity
  refine ⟨(Cval : ℝ),by exact_mod_cast hCval_pos,fun N=>?_⟩
  by_cases hN0:N=0
  ·
   subst hN0
   have hcnt0:count K0 d 0=0:=by
    rw [count];refine Finset.sum_eq_zero fun v _=>?_;rw [Nat.card_eq_zero];left
    refine ⟨fun q=>by
     induction q using Quot.ind with
     | _ K=>
      obtain ⟨e⟩:=K.2.2.2;obtain ⟨τ,hτ⟩:=p132 K.2.1 hK0 e
      have hcardK:(p115 K.1).card=c:=by have:=Fintype.card_congr τ;simpa [card_coe] using this
      obtain ⟨CK,hCK⟩:=card_pos.mp (hcardK.symm▸hc_pos);let eC:∀ C:FV v,Fin C.card ≃ C:=fun C=>(equivFinOfCardEq (card_coe C)).symm;have hsum:=p133 K.2.1 hd eC;rw [K.2.2.1] at hsum
      have htop0:topSimplexCount (p120 K.1 CK (eC CK)) d=0:=by have hle:=Finset.single_le_sum (fun C _=>Nat.zero_le (topSimplexCount (p120 K.1 C (eC C)) d)) hCK;omega
      let C0:=τ ⟨CK,hCK⟩;let eC0:Fin C0.1.card ≃ C0.1:=(equivFinOfCardEq (card_coe C0.1)).symm
      have hhomeo:RK (p120 K.1 CK (eC CK)) ≃ₜ
       RK (p120 K0 C0.1 eC0):=
       (p127 K.2.1 hCK (eC CK)).symm.trans
        (((e.image (p124 K.1 CK)).trans (Homeomorph.setCongr (hτ ⟨CK,hCK⟩))).trans
         (p127 hK0 C0.2 eC0))
      have hZ2:∀ u:Fin CK.card,
       Nat.card (p3 (RK (p120 K.1 CK (eC CK)))
        (p44 (p121 K.2.1 CK (eC CK)) u)) ≤ 2 ^ (v₀*v₀):=fun u=>by
       have hcard_eq:=card_congr (p3.m7 hhomeo
        (p44 (p121 K.2.1 CK (eC CK)) u))
       rw [hcard_eq]
       have hle:=(p135 (p121 hK0 C0.1 eC0)
        (hhomeo (p44 (p121 K.2.1 CK (eC CK)) u))).2
       have hC0le : C0.1.card ≤ v₀:=(Finset.card_le_univ C0.1).trans (by simp);exact hle.trans (pow_le_pow_right (by norm_num) (mul_le_mul hC0le hC0le))
      exact hNonempty_top {
       v:=CK.card
       K:=p120 K.1 CK (eC CK)
       hK:=p121 K.2.1 CK (eC CK)
       hv:=card_pos.mpr (p117 hCK)
       hconn:=p122 hCK (eC CK)
       hloc:=p131 K.2.1
        (p130 hloc0 e.symm) hCK (eC CK)
       htop:=htop0
       hZ2:=hZ2
      }⟩
   rw [hcnt0];simp
  ·
   have hN_pos:1 ≤ N:=Nat.pos_of_ne_zero hN0;let CompTuple:=Σ ns:{ns:Fin c->Fin (N+1) // (∑ j:Fin c,(ns j).1)=N/\∀ j,1 ≤ (ns j).1},∀ j:Fin c,Code (ns.1 j).1
   have hfin_tuple:Finite CompTuple:=by have:∀ ns:{ns:Fin c->Fin (N+1) // (∑ j:Fin c,(ns j).1)=N/\∀ j,1 ≤ (ns j).1},Finite (∀ j:Fin c,Code (ns.1 j).1):=fun ns=>@Pi.finite _ _ _ (fun j=>hCode_fin (ns.1 j).1);exact Finite.instSigma
   have hcard_tuple:Nat.card CompTuple ≤ (N+1) ^ c*B ^ N:=by
    have:∀ ns:{ns:Fin c->Fin (N+1) // (∑ j:Fin c,(ns j).1)=N/\∀ j,1 ≤ (ns j).1},Fintype (∀ j:Fin c,Code (ns.1 j).1):=fun ns=>@Fintype.ofFinite _ (@Pi.finite _ _ _ (fun j=>hCode_fin (ns.1 j).1));dsimp only [CompTuple];rw [card_eq_fintype_card,Fintype.card_sigma]
    have hterm:∀ ns:{ns:Fin c->Fin (N+1) // (∑ j:Fin c,(ns j).1)=N/\∀ j,1 ≤ (ns j).1},Fintype.card (∀ j:Fin c,Code (ns.1 j).1) ≤ B ^ N:=fun ns=>by
     rw [←card_eq_fintype_card,Nat.card_pi]
     calc ∏ j:Fin c,Nat.card (Code (ns.1 j).1)
           ≤ ∏ j:Fin c,B ^ (ns.1 j).1:=Finset.prod_le_prod' fun j _=>hCode_card _ (ns.2.2 j)
      _=B ^ (∑ j:Fin c,(ns.1 j).1):=Finset.prod_pow_eq_pow_sum _ _ _
      _=B ^ N:=by rw [ns.2.1]
    calc ∑ ns:{ns:Fin c->Fin (N+1) // (∑ j:Fin c,(ns j).1)=N/\∀ j,1 ≤ (ns j).1},
          Fintype.card (∀ j:Fin c,Code (ns.1 j).1)
          ≤ ∑ _ns:{ns:Fin c->Fin (N+1) // (∑ j:Fin c,(ns j).1)=N/\∀ j,1 ≤ (ns j).1},B ^ N:=sum_le_sum fun ns _=>hterm ns
     _=Fintype.card {ns:Fin c->Fin (N+1) // (∑ j:Fin c,(ns j).1)=N/\∀ j,1 ≤ (ns j).1}*B ^ N:=by rw [sum_const,card_univ,smul_eq_mul]
     _ ≤ Fintype.card (Fin c->Fin (N+1))*B ^ N:=
          Nat.mul_le_mul_right _ (Fintype.card_subtype_le _)
     _=(N+1) ^ c*B ^ N:=by simp
   have hv_bound:∀ v:ℕ,Nat.card (Quot (fun K L:Triangulations K0 d N v=>IsCombinatoriallyIsomorphic K.val L.val)) ≤ Nat.card CompTuple:=fun v=>by
    let eC:∀ C:FV v,Fin C.card ≃ C:=fun C=>(equivFinOfCardEq (card_coe C)).symm
    let buildCode:Triangulations K0 d N v->CompTuple:=fun K=>
     let e:=K.2.2.2.some;have hτ:=p132 K.2.1 hK0 e;let τ:=hτ.choose;have hτ_eq:=hτ.choose_spec
     have hcardK:(p115 K.1).card=c:=by have:=Fintype.card_congr τ;simpa [card_coe] using this
     let enumK:Fin c ≃ {C // C∈p115 K.1}:=(equivFinOfCardEq (by simpa [card_coe] using hcardK)).symm
     have hsum_all:∑ j:Fin c,topSimplexCount (p120 K.1 (enumK j).1 (eC (enumK j).1)) d=N:=by
      calc ∑ j:Fin c,topSimplexCount (p120 K.1 (enumK j).1 (eC (enumK j).1)) d
            =∑ C:{C // C∈p115 K.1},topSimplexCount (p120 K.1 C.1 (eC C.1)) d:=Equiv.sum_comp enumK (fun C:{C // C∈p115 K.1}=>topSimplexCount (p120 K.1 C.1 (eC C.1)) d)
       _=∑ C∈p115 K.1,topSimplexCount (p120 K.1 C (eC C)) d:=
            Finset.sum_coe_sort (p115 K.1) (fun C=>topSimplexCount (p120 K.1 C (eC C)) d)
       _=topSimplexCount K.1 d:=(p133 K.2.1 hd eC).symm
       _=N:=K.2.2.1
     let mkM (j:Fin c):p136 d v₀ (topSimplexCount (p120 K.1 (enumK j).1 (eC (enumK j).1)) d):={
      v:=(enumK j).1.card
      K:=p120 K.1 (enumK j).1 (eC (enumK j).1)
      hK:=p121 K.2.1 (enumK j).1 (eC (enumK j).1)
      hv:=card_pos.mpr (p117 (enumK j).2)
      hconn:=p122 (enumK j).2 (eC (enumK j).1)
      hloc:=p131 K.2.1
       (p130 hloc0 e.symm) (enumK j).2 (eC (enumK j).1)
      htop:=rfl
      hZ2:=fun u=>by
       let C0:=τ (enumK j);let eC0:Fin C0.1.card ≃ C0.1:=(equivFinOfCardEq (card_coe C0.1)).symm
       have hhomeo:RK (p120 K.1 (enumK j).1 (eC (enumK j).1)) ≃ₜ
        RK (p120 K0 C0.1 eC0):=
        (p127 K.2.1 (enumK j).2 (eC (enumK j).1)).symm.trans
         (((e.image (p124 K.1 (enumK j).1)).trans (Homeomorph.setCongr (hτ_eq (enumK j)))).trans
          (p127 hK0 C0.2 eC0))
       have hcard_eq:=card_congr (p3.m7 hhomeo
        (p44 (p121 K.2.1 (enumK j).1 (eC (enumK j).1)) u))
       rw [hcard_eq]
       have hle:=(p135 (p121 hK0 C0.1 eC0)
        (hhomeo (p44 (p121 K.2.1 (enumK j).1 (eC (enumK j).1)) u))).2
       have hC0le : C0.1.card ≤ v₀:=(Finset.card_le_univ C0.1).trans (by simp);exact hle.trans (pow_le_pow_right (by norm_num) (mul_le_mul hC0le hC0le))
     }
     have hnj_pos:∀ j:Fin c,1 ≤ topSimplexCount (p120 K.1 (enumK j).1 (eC (enumK j).1)) d:=fun j=>by
      by_contra h0
      have hz : topSimplexCount (p120 K.1 (enumK j).1 (eC (enumK j).1)) d=0:=by omega
      exact hNonempty_top { mkM j with htop:=hz }
     have hnj_le:∀ j:Fin c,topSimplexCount (p120 K.1 (enumK j).1 (eC (enumK j).1)) d < N+1:=fun j=>by
      have hle:=Finset.single_le_sum (fun r _=>Nat.zero_le (topSimplexCount (p120 K.1 (enumK r).1 (eC (enumK r).1)) d)) (Finset.mem_univ j);omega
     ⟨⟨fun j=>⟨topSimplexCount (p120 K.1 (enumK j).1 (eC (enumK j).1)) d,hnj_le j⟩,hsum_all,hnj_pos⟩,fun j=>enc _ (mkM j)⟩
    let f:Quot (fun K L:Triangulations K0 d N v=>IsCombinatoriallyIsomorphic K.val L.val)->CompTuple:=fun q=>buildCode q.out
    have hfinj:Function.Injective f:=by
     intro q₁ q₂ hq;set K1:=q₁.out;set K2:=q₂.out;have hcodes:buildCode K1=buildCode K2:=hq;have hns_eq:(buildCode K1).1=(buildCode K2).1:=congrArg Sigma.fst hcodes;have he₁:=p132 K1.2.1 hK0 K1.2.2.2.some;have he₂:=p132 K2.2.1 hK0 K2.2.2.2.some
     have hcard₁:(p115 K1.1).card=c:=by have:=Fintype.card_congr he₁.choose;simpa [card_coe] using this
     have hcard₂:(p115 K2.1).card=c:=by have:=Fintype.card_congr he₂.choose;simpa [card_coe] using this
     let enum1:Fin c ≃ {C // C∈p115 K1.1}:=(equivFinOfCardEq (by simpa [card_coe] using hcard₁)).symm;let enum2:Fin c ≃ {C // C∈p115 K2.1}:=(equivFinOfCardEq (by simpa [card_coe] using hcard₂)).symm
     have hisoK:IsCombinatoriallyIsomorphic K1.1 K2.1:=by
      refine p134 K1.2.1 K2.2.1 (enum1.symm.trans enum2) eC eC fun C=>?_;let j:=enum1.symm C;have hC_eq:enum1 j=C:=enum1.apply_symm_apply C;have hτ_eq:(enum1.symm.trans enum2) C=enum2 j:=rfl;have hn_eq:((buildCode K1).1.1 j).1=((buildCode K2).1.1 j).1:=congrArg (fun x:{ns:Fin c->Fin (N+1) // _}=>(x.1 j).1) hns_eq
      have hcode_j:HEq ((buildCode K1).2 j) ((buildCode K2).2 j):=by
       have h : ∀ (x y : CompTuple),x=y->HEq (x.2 j) (y.2 j):=by rintro x _ rfl;rfl
       exact h _ _ hcodes
      let e₁_h:=K1.2.2.2.some;let e₂_h:=K2.2.2.2.some;let n₁:=topSimplexCount (p120 K1.1 (enum1 j).1 (eC (enum1 j).1)) d;let n₂:=topSimplexCount (p120 K2.1 (enum2 j).1 (eC (enum2 j).1)) d;have hn12:n₁=n₂:=hn_eq
      have hcode_eq:enc n₁ ({
       v:=(enum1 j).1.card
       K:=p120 K1.1 (enum1 j).1 (eC (enum1 j).1)
       hK:=p121 K1.2.1 (enum1 j).1 (eC (enum1 j).1)
       hv:=card_pos.mpr (p117 (enum1 j).2)
       hconn:=p122 (enum1 j).2 (eC (enum1 j).1)
       hloc:=p131 K1.2.1
        (p130 hloc0 e₁_h.symm) (enum1 j).2 (eC (enum1 j).1)
       htop:=rfl
       hZ2:=fun u=>by
        let C0:=he₁.choose (enum1 j);let eC0:Fin C0.1.card ≃ C0.1:=(equivFinOfCardEq (card_coe C0.1)).symm
        have hhomeo:RK (p120 K1.1 (enum1 j).1 (eC (enum1 j).1)) ≃ₜ
         RK (p120 K0 C0.1 eC0):=
         (p127 K1.2.1 (enum1 j).2 (eC (enum1 j).1)).symm.trans
          (((e₁_h.image (p124 K1.1 (enum1 j).1)).trans (Homeomorph.setCongr (he₁.choose_spec (enum1 j)))).trans
           (p127 hK0 C0.2 eC0))
        have hcard_eq:=card_congr (p3.m7 hhomeo
         (p44 (p121 K1.2.1 (enum1 j).1 (eC (enum1 j).1)) u))
        rw [hcard_eq]
        have hle:=(p135 (p121 hK0 C0.1 eC0)
         (hhomeo (p44 (p121 K1.2.1 (enum1 j).1 (eC (enum1 j).1)) u))).2
        have hC0le : C0.1.card ≤ v₀:=(Finset.card_le_univ C0.1).trans (by simp);exact hle.trans (pow_le_pow_right (by norm_num) (mul_le_mul hC0le hC0le))
      })=enc n₁ ({
       v:=(enum2 j).1.card
       K:=p120 K2.1 (enum2 j).1 (eC (enum2 j).1)
       hK:=p121 K2.2.1 (enum2 j).1 (eC (enum2 j).1)
       hv:=card_pos.mpr (p117 (enum2 j).2)
       hconn:=p122 (enum2 j).2 (eC (enum2 j).1)
       hloc:=p131 K2.2.1
        (p130 hloc0 e₂_h.symm) (enum2 j).2 (eC (enum2 j).1)
       htop:=hn12.symm
       hZ2:=fun u=>by
        let C0:=he₂.choose (enum2 j);let eC0:Fin C0.1.card ≃ C0.1:=(equivFinOfCardEq (card_coe C0.1)).symm
        have hhomeo:RK (p120 K2.1 (enum2 j).1 (eC (enum2 j).1)) ≃ₜ
         RK (p120 K0 C0.1 eC0):=
         (p127 K2.2.1 (enum2 j).2 (eC (enum2 j).1)).symm.trans
          (((e₂_h.image (p124 K2.1 (enum2 j).1)).trans (Homeomorph.setCongr (he₂.choose_spec (enum2 j)))).trans
           (p127 hK0 C0.2 eC0))
        have hcard_eq:=card_congr (p3.m7 hhomeo
         (p44 (p121 K2.2.1 (enum2 j).1 (eC (enum2 j).1)) u))
        rw [hcard_eq]
        have hle:=(p135 (p121 hK0 C0.1 eC0)
         (hhomeo (p44 (p121 K2.2.1 (enum2 j).1 (eC (enum2 j).1)) u))).2
        have hC0le : C0.1.card ≤ v₀:=(Finset.card_le_univ C0.1).trans (by simp);exact hle.trans (pow_le_pow_right (by norm_num) (mul_le_mul hC0le hC0le))
      }):=by
       have:∀ (m:ℕ) (hm:m=n₁) (M:p136 d v₀ m),HEq (enc m M) (enc n₁ { M with htop:=M.htop.trans hm }):=by rintro _ rfl M;rfl
       exact eq_of_heq (hcode_j.trans (this n₂ hn12.symm _))
      obtain ⟨φ,hφ⟩:=hEnc_iso _ _ hcode_eq;rw [hτ_eq]
      have hcast:∀ (C':{C // C∈p115 K1.1}),enum1 j=C' ->(∃ φ:Fin (enum1 j).1.card ≃ Fin (enum2 j).1.card,∀ s,s∈p120 K1.1 (enum1 j).1 (eC (enum1 j).1) ↔s.map φ.toEmbedding∈p120 K2.1 (enum2 j).1 (eC (enum2 j).1)) ->(∃ φ:Fin C'.1.card ≃ Fin (enum2 j).1.card,∀ s,s∈p120 K1.1 C'.1 (eC C'.1) ↔s.map φ.toEmbedding∈p120 K2.1 (enum2 j).1 (eC (enum2 j).1)):=by rintro _ rfl h;exact h
      exact hcast C hC_eq ⟨φ,hφ⟩
     rw [←Quot.out_eq q₁,←Quot.out_eq q₂];exact Quot.sound hisoK
    exact card_le_card_of_injective f hfinj
   have hcnt_le:count K0 d N ≤ ((d+1)*N+1)*((N+1) ^ c*B ^ N):=by
    rw [count]
    calc ∑ v∈Finset.range ((d+1)*N+1),
          Nat.card (Quot (fun K L:Triangulations K0 d N v=>IsCombinatoriallyIsomorphic K.val L.val))
          ≤ ∑ _v∈Finset.range ((d+1)*N+1),Nat.card CompTuple:=sum_le_sum fun v _=>hv_bound v
     _=((d+1)*N+1)*Nat.card CompTuple:=by rw [sum_const,Finset.card_range,smul_eq_mul]
     _ ≤ ((d+1)*N+1)*((N+1) ^ c*B ^ N):=mul_le_mul_left _ hcard_tuple
   have h1:(d+1)*N+1 ≤ 4 ^ N:=by
    have h3 : (d+1)*N+1 ≤ 3*N+1:=by nlinarith
    have hpow:∀ k:ℕ,1 ≤ k->3*k+1 ≤ 4 ^ k:=by
     intro k hk
     induction k with
     | zero=>omega
     | succ k ih=>
      by_cases hk0:k=0
      · subst hk0;norm_num
      · have:=ih (by omega);rw [pow_succ];omega
    exact h3.trans (hpow N hN_pos)
   have h2:(N+1) ^ c ≤ (2 ^ c) ^ N:=by
    have hN2:∀ m:ℕ,m+1 ≤ 2 ^ m:=fun m=>by
     induction m with
     | zero=>norm_num
     | succ k ih=>rw [pow_succ];omega
    calc (N+1) ^ c ≤ (2 ^ N) ^ c:=Nat.pow_le_pow_left (hN2 N) c
     _=2 ^ (N*c):=(pow_mul 2 N c).symm
     _=2 ^ (c*N):=by rw [mul_comm]
     _=(2 ^ c) ^ N:=pow_mul 2 c N
   have hfinal:count K0 d N ≤ Cval ^ N:=by
    calc count K0 d N ≤ ((d+1)*N+1)*((N+1) ^ c*B ^ N):=hcnt_le
     _ ≤ 4 ^ N*((2 ^ c) ^ N*B ^ N):=
          mul_le_mul h1 (Nat.mul_le_mul_right _ h2)
     _=(4*2 ^ c*B) ^ N:=by rw [mul_pow,mul_pow,mul_assoc]
   have hcast:((count K0 d N:ℕ):ℝ) ≤ ((Cval ^ N:ℕ):ℝ):=Nat.cast_le.mpr hfinal;simpa [Nat.cast_pow] using hcast
private def p138 (n:ℕ):Faces n:=fun s=>
 s=∅\/(∃ i:Fin n,s={i}) \/
 (∃ i : Fin n,s={i,⟨(i.1+1) % n,mod_lt _ (Nat.pos_of_ne_zero (by intro h;exact Fin.elim0 (h▸i)))⟩})
private lemma p139 {v:ℕ} {K:Faces v} (hK:SC K)
 (hv:0 < v) (hconn:∀ a b:Fin v,p70 K a b)
 (hloc:LE 1 (RK K)) :
 3 ≤ v/\topSimplexCount K 1=v /\
 ∃ φ:Fin v ≃ Fin v,∀ s:FV v,s∈K↔s.map φ.toEmbedding∈p138 v:=by
 classical
 have hdim1:∀ s∈K,s.card ≤ 2:=p107 hK hloc;let Nbr (u:Fin v):FV v:=FU.filter (fun w:Fin v=>w≠u/\({u,w}:FV v)∈K);have hdeg:∀ u:Fin v,(Nbr u).card=2:=fun u=>p108 hK hloc u (Nbr u) (fun w=>by simp [Nbr])
 have hv_ge3:3 ≤ v:=by
  let u0:Fin v:=⟨0,hv⟩
  have hu0 : u0∉Nbr u0:=by simp [Nbr]
  have hcard:(insert u0 (Nbr u0)).card=3:=by rw [card_insert_of_notMem hu0,hdeg u0]
  exact hcard▸(Finset.card_le_univ _).trans (by simp)
 have hother_exists:∀ (u w:Fin v),w∈Nbr u->∃ z∈Nbr u,z≠w:=fun u w hw=>by
  have h1 : ((Nbr u).erase w).card=1:=by rw [card_erase_of_mem hw,hdeg u]
  obtain ⟨z,hz⟩:=card_pos.mp (by omega : 0 < ((Nbr u).erase w).card);exact ⟨z,(mem_erase.mp hz).2,(mem_erase.mp hz).1⟩
 have hother_uniq:∀ (u w z1 z2:Fin v),w∈Nbr u->z1∈Nbr u->z2∈Nbr u ->z1≠w->z2≠w->z1=z2:=fun u w z1 z2 hw h1 h2 hn1 hn2=>by
  have hcard1 : ((Nbr u).erase w).card=1:=by rw [card_erase_of_mem hw,hdeg u]
  obtain ⟨z0,hz0⟩:=card_eq_one.mp hcard1;have m1:z1∈({z0}:FV v):=hz0▸mem_erase.mpr ⟨hn1,h1⟩;have m2:z2∈({z0}:FV v):=hz0▸mem_erase.mpr ⟨hn2,h2⟩;exact (Finset.mem_singleton.mp m1).trans (Finset.mem_singleton.mp m2).symm
 let u0:Fin v:=⟨0,hv⟩;obtain ⟨u1,hu1⟩:=card_pos.mp (by rw [hdeg u0];norm_num : 0 < (Nbr u0).card);let step:Fin v×Fin v->Fin v×Fin v:=fun ⟨prev,cur⟩=>if h:prev∈Nbr cur then (cur,(hother_exists cur prev h).choose) else (cur,prev);let pairSeq:ℕ->Fin v×Fin v:=fun k=>step^[k] (u0,u1);let seq (k:ℕ):Fin v:=(pairSeq k).1
 have hpair_inv:∀ k,(pairSeq k).1∈Nbr (pairSeq k).2/\(pairSeq k).2=seq (k+1):=by
  intro k
  induction k with
  | zero=>
   have h0:u0∈Nbr u1:=by have h1:=(mem_filter.mp hu1).2;exact mem_filter.mpr ⟨Finset.mem_univ _,h1.1.symm,by rw [Finset.pair_comm];exact h1.2⟩
   refine ⟨h0,?_⟩;simp [seq,pairSeq,step,h0]
  | succ k ih=>
   have hstep:pairSeq (k+1)=step (pairSeq k):=Function.iterate_succ_apply' step k (u0,u1);have hstep2:pairSeq (k+2)=step (pairSeq (k+1)):=Function.iterate_succ_apply' step (k+1) (u0,u1)
   have hcur_mem:(pairSeq (k+1)).1∈Nbr (pairSeq (k+1)).2:=by rw [hstep];dsimp [step];rw [dif_pos ih.1];have hch:=(hother_exists (pairSeq k).2 (pairSeq k).1 ih.1).choose_spec.1;have hch':=(mem_filter.mp hch).2;exact mem_filter.mpr ⟨Finset.mem_univ _,hch'.1.symm,by rw [Finset.pair_comm];exact hch'.2⟩
   refine ⟨hcur_mem,?_⟩;change (pairSeq (k+1)).2=(pairSeq (k+2)).1;rw [hstep2];dsimp [step];rw [dif_pos hcur_mem]
 have hseq_adj:∀ k,seq (k+1)∈Nbr (seq k):=fun k=>by
  have h1:=(hpair_inv k).1;have h2:=(hpair_inv k).2;have h1':=(mem_filter.mp h1).2;rw [←h2];exact mem_filter.mpr ⟨Finset.mem_univ _,h1'.1.symm,by rw [Finset.pair_comm];exact h1'.2⟩
 have hseq_nb:∀ k,seq (k+2)≠seq k:=fun k=>by
  have hstep:pairSeq (k+1)=step (pairSeq k):=Function.iterate_succ_apply' step k (u0,u1);have h2:seq (k+2)=(pairSeq (k+1)).2:=(hpair_inv (k+1)).2.symm;rw [h2,hstep];dsimp [step];rw [dif_pos (hpair_inv k).1];exact (hother_exists _ _ (hpair_inv k).1).choose_spec.2
 have hex_rep:∃ L:ℕ,1 ≤ L/\∃ j < L,seq j=seq L:=by
  have hnotinj:¬ Function.Injective (fun i:Fin (v+1)=>seq i.1):=fun hinj=>by
   have:=Fintype.card_le_of_injective _ hinj;simp at this
  rw [Function.Injective] at hnotinj;push Not at hnotinj;obtain ⟨a,b,hab,hne⟩:=hnotinj;rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · exact ⟨b.1,by omega,a.1,hlt,hab⟩
  · exact ⟨a.1,by omega,b.1,hlt,hab.symm⟩
 set L:=Nat.find hex_rep;have hL_spec:1 ≤ L/\∃ j < L,seq j=seq L:=Nat.find_spec hex_rep;have hL_min:∀ m < L,∀ i < m,seq i≠seq m:=fun m hm i him heq=>Nat.find_min hex_rep hm ⟨by omega,i,him,heq⟩
 have hseq_inj_L:∀ i < L,∀ j < L,seq i=seq j->i=j:=fun i hi j hj heq=>by
  rcases lt_trichotomy i j with h | rfl | h
  · exact (hL_min j hj i h heq).elim
  · rfl
  · exact (hL_min i hi j h heq.symm).elim
 obtain ⟨j0,hj0_lt,hseq_j0L⟩:=hL_spec.2
 have hL_ge3:3 ≤ L:=by
  have hne1:seq 0≠seq 1:=((mem_filter.mp (hseq_adj 0)).2.1).symm;have hne2:seq 0≠seq 2:=(hseq_nb 0).symm;have hne12:seq 1≠seq 2:=((mem_filter.mp (hseq_adj 1)).2.1).symm;by_contra hlt;have hL_ge1:1 ≤ L:=hL_spec.1
  by_cases hL1:L=1
  · have hj00 : j0=0:=by omega
    rw [hj00,hL1] at hseq_j0L;exact hne1 hseq_j0L
  · have hL2 : L=2:=by omega
    by_cases hj00:j0=0
    · rw [hj00,hL2] at hseq_j0L;exact hne2 hseq_j0L
    · have hj01 : j0=1:=by omega
      rw [hj01,hL2] at hseq_j0L;exact hne12 hseq_j0L
 have hj0_zero:j0=0:=by
  by_contra hj0_pos;have hj_ge1:1 ≤ j0:=Nat.pos_of_ne_zero hj0_pos
  have hmem_prev:seq (j0 - 1)∈Nbr (seq j0):=by have h:=hseq_adj (j0 - 1);rw [show j0 - 1+1=j0 by omega] at h;have h':=(mem_filter.mp h).2;exact mem_filter.mpr ⟨Finset.mem_univ _,h'.1.symm,by rw [Finset.pair_comm];exact h'.2⟩
  have hmem_next:seq (j0+1)∈Nbr (seq j0):=hseq_adj j0
  have hmem_Lprev:seq (L - 1)∈Nbr (seq j0):=by have h:=hseq_adj (L - 1);rw [show L - 1+1=L by omega,←hseq_j0L] at h;have h':=(mem_filter.mp h).2;exact mem_filter.mpr ⟨Finset.mem_univ _,h'.1.symm,by rw [Finset.pair_comm];exact h'.2⟩
  have hne1:seq (j0+1)≠seq (j0 - 1):=by have:=hseq_nb (j0 - 1);rwa [show j0 - 1+2=j0+1 by omega] at this
  have hne2:seq (L - 1)≠seq (j0 - 1):=fun heq=>by
   have:=hseq_inj_L (L - 1) (by omega) (j0 - 1) (by omega) heq;omega
  have hne3:seq (L - 1)≠seq (j0+1):=by
   by_cases hlast:j0+1=L
   · intro heq;rw [hlast] at heq;exact (mem_filter.mp (hseq_adj (L - 1))).2.1 (by rw [show L - 1+1=L by omega];exact heq.symm)
   · intro heq;have:=hseq_inj_L (L - 1) (by omega) (j0+1) (by omega) heq
     have hL2 : L=j0+2:=by omega
     exact hseq_nb j0 (hL2▸hseq_j0L.symm)
  exact hne3 (hother_uniq (seq j0) (seq (j0 - 1)) (seq (L - 1)) (seq (j0+1))
   hmem_prev hmem_Lprev hmem_next hne2 hne1)
 subst hj0_zero;let S:FV v:=(Finset.range L).image seq
 have hS_closed:∀ u∈S,Nbr u⊆S:=by
  intro u hu w hw;obtain ⟨k,hkL,rfl⟩:=Finset.mem_image.mp hu;rw [Finset.mem_range] at hkL
  by_cases hk0:k=0
  · subst hk0;have h1:seq 1∈Nbr (seq 0):=hseq_adj 0
    have h2:seq (L - 1)∈Nbr (seq 0):=by have h:=hseq_adj (L - 1);rw [show L - 1+1=L by omega,←hseq_j0L] at h;have h':=(mem_filter.mp h).2;exact mem_filter.mpr ⟨Finset.mem_univ _,h'.1.symm,by rw [Finset.pair_comm];exact h'.2⟩
    have hne12:seq (L - 1)≠seq 1:=fun heq=>by
     have:=hseq_inj_L (L - 1) (by omega) 1 (by omega) heq;omega
    by_cases hw1:w=seq 1
    · rw [hw1];exact Finset.mem_image.mpr ⟨1,Finset.mem_range.mpr (by omega),rfl⟩
    · have hw2:w=seq (L - 1):=hother_uniq (seq 0) (seq 1) w (seq (L - 1)) h1 hw h2 hw1 hne12;rw [hw2];exact Finset.mem_image.mpr ⟨L - 1,Finset.mem_range.mpr (by omega),rfl⟩
  · have h1:seq (k - 1)∈Nbr (seq k):=by
     have h:=hseq_adj (k - 1);rw [show k - 1+1=k by omega] at h;have h':=(mem_filter.mp h).2;exact mem_filter.mpr ⟨Finset.mem_univ _,h'.1.symm,by rw [Finset.pair_comm];exact h'.2⟩
    have h2:seq (k+1)∈Nbr (seq k):=hseq_adj k
    have hne12:seq (k+1)≠seq (k - 1):=by have:=hseq_nb (k - 1);rwa [show k - 1+2=k+1 by omega] at this
    by_cases hw1:w=seq (k - 1)
    · rw [hw1];exact Finset.mem_image.mpr ⟨k - 1,Finset.mem_range.mpr (by omega),rfl⟩
    · have hw2:w=seq (k+1):=hother_uniq (seq k) (seq (k - 1)) w (seq (k+1)) h1 hw h2 hw1 hne12;rw [hw2]
      by_cases hkL1:k+1=L
      · rw [hkL1,←hseq_j0L];exact Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (by omega),rfl⟩
      · exact Finset.mem_image.mpr ⟨k+1,Finset.mem_range.mpr (by omega),rfl⟩
 have hS_univ:S=FU:=by
  ext w;simp only [Finset.mem_univ,iff_true];obtain ⟨n,ws,hws,hw0,hwn⟩:=hconn (seq 0) w
  have hws_S:∀ m ≤ n,ws m∈S:=by
   intro m
   induction m with
   | zero=>intro _;rw [hw0];exact Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (by omega),rfl⟩
   | succ m ih=>
    intro hm;have hmS:=ih (by omega)
    by_cases heq:ws (m+1)=ws m
    · exact heq▸hmS
    · exact hS_closed (ws m) hmS (mem_filter.mpr ⟨Finset.mem_univ _,heq,hws m (by omega)⟩)
  rw [←hwn];exact hws_S n le_rfl
 have hLv:L=v:=by
  have hcardS:S.card=L:=by rw [Finset.card_image_of_injOn (fun a ha b hb hab=>hseq_inj_L a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb) hab),Finset.card_range]
  have : S.card=v:=by rw [hS_univ];simp
  omega
 let ψ:Fin v ≃ Fin v:=Equiv.ofBijective (fun i:Fin v=>seq i.1)
  ((Finite.injective_iff_bijective).mp fun i j hij=>Fin.ext (hseq_inj_L i.1 (by omega) j.1 (by omega) hij))
 have hseq_v:seq v=seq 0:=(congrArg seq hLv.symm).trans hseq_j0L.symm
 have hseq_mod:∀ i:Fin v,seq ((i.1+1) % v)=seq (i.1+1):=fun i=>by
  by_cases hlast:i.1+1=v
  · rw [hlast,mod_self,hseq_v]
  · rw [mod_eq_of_lt (by omega)]
 have hnbr_ψ:∀ i:Fin v,Nbr (ψ i)={ψ ⟨(i.1+1) % v,mod_lt _ hv⟩,ψ ⟨(i.1+v - 1) % v,mod_lt _ hv⟩}:=by
  intro i
  have h1:ψ ⟨(i.1+1) % v,mod_lt _ hv⟩∈Nbr (ψ i):=by change seq ((i.1+1) % v)∈Nbr (seq i.1);rw [hseq_mod i];exact hseq_adj i.1
  have h2:ψ ⟨(i.1+v - 1) % v,mod_lt _ hv⟩∈Nbr (ψ i):=by
   change seq ((i.1+v - 1) % v)∈Nbr (seq i.1)
   by_cases hi0:i.1=0
   · have hmod : (i.1+v - 1) % v=v - 1:=by rw [hi0,zero_add];exact mod_eq_of_lt (by omega)
     rw [hmod,hi0];have h:=hseq_adj (v - 1);rw [show v - 1+1=v by omega,hseq_v] at h;have h':=(mem_filter.mp h).2;exact mem_filter.mpr ⟨Finset.mem_univ _,h'.1.symm,by rw [Finset.pair_comm];exact h'.2⟩
   · have hmod:(i.1+v - 1) % v=i.1 - 1:=by
      have : i.1+v - 1=(i.1 - 1)+v:=by omega
      rw [this,add_mod_right,mod_eq_of_lt (by omega)]
     rw [hmod];have h:=hseq_adj (i.1 - 1);rw [show i.1 - 1+1=i.1 by omega] at h;have h':=(mem_filter.mp h).2;exact mem_filter.mpr ⟨Finset.mem_univ _,h'.1.symm,by rw [Finset.pair_comm];exact h'.2⟩
  have hne:ψ ⟨(i.1+1) % v,mod_lt _ hv⟩≠ψ ⟨(i.1+v - 1) % v,mod_lt _ hv⟩:=by
   intro heq;have hval:=congrArg Fin.val (ψ.injective heq);dsimp at hval
   have:(i.1+1) % v≠(i.1+v - 1) % v:=by
    by_cases h1:i.1+1 < v
    · by_cases h0:i.1=0
      · rw [h0,zero_add,mod_eq_of_lt (by omega),mod_eq_of_lt (by omega)];omega
      · have h2:(i.1+v - 1) % v=i.1 - 1:=by
         rw [show i.1+v - 1=(i.1 - 1)+v by omega,add_mod_right,mod_eq_of_lt (by omega)]
        rw [mod_eq_of_lt h1,h2];omega
    · have hi : i.1=v - 1:=by omega
      rw [hi,show v - 1+1=v by omega,mod_self,show v - 1+v - 1=(v - 2)+v by omega,add_mod_right,mod_eq_of_lt (by omega)];omega
   exact this hval
  have hsub:({ψ ⟨(i.1+1) % v,mod_lt _ hv⟩,ψ ⟨(i.1+v - 1) % v,mod_lt _ hv⟩}:FV v)⊆Nbr (ψ i):=by intro z hz;simp only [Finset.mem_insert,Finset.mem_singleton] at hz;rcases hz with rfl | rfl <;> assumption
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [card_pair hne,hdeg])).symm
 have hiff:∀ s:FV v,s∈K↔s.map ψ.symm.toEmbedding∈p138 v:=by
  intro s;constructor
  · intro hsK;have hcard:=hdim1 s hsK
    by_cases h0:s.card=0
    · rw [card_eq_zero.mp h0];exact Or.inl (by simp)
    · by_cases h1:s.card=1
      · obtain ⟨x,rfl⟩:=card_eq_one.mp h1;exact Or.inr (Or.inl ⟨ψ.symm x,by simp⟩)
      · have h2 : s.card=2:=by omega
        obtain ⟨a,b,hab,rfl⟩:=card_eq_two.mp h2;let i:=ψ.symm a;let j:=ψ.symm b
        have hb_nbr:b∈Nbr (ψ i):=by rw [ψ.apply_symm_apply];exact mem_filter.mpr ⟨Finset.mem_univ _,hab.symm,hsK⟩
        rw [hnbr_ψ i,Finset.mem_insert,Finset.mem_singleton] at hb_nbr;rcases hb_nbr with hb1 | hb2
        · refine Or.inr (Or.inr ⟨i,?_⟩)
          have hj:j=⟨(i.1+1) % v,mod_lt _ hv⟩:=by apply ψ.injective;simpa [j] using hb1
          ext z;simp only [Finset.mem_map,Equiv.coe_toEmbedding,Finset.mem_insert,Finset.mem_singleton];constructor
          · rintro ⟨w,rfl | rfl,rfl⟩
            · exact Or.inl rfl
            · exact Or.inr hj
          · rintro (hz | hz)
            · exact ⟨a,Or.inl rfl,hz.symm⟩
            · exact ⟨b,Or.inr rfl,hj.trans hz.symm⟩
        · refine Or.inr (Or.inr ⟨j,?_⟩)
          have hj:j=⟨(i.1+v - 1) % v,mod_lt _ hv⟩:=by apply ψ.injective;simpa [j] using hb2
          have hi:i=⟨(j.1+1) % v,mod_lt _ hv⟩:=by
           apply Fin.ext;have hi_lt:i.1 < v:=i.2;have hjv:j.1=(i.1+v - 1) % v:=congrArg Fin.val hj;change i.1=(j.1+1) % v;rw [hjv]
           by_cases hi0:i.1=0
           · have hm1 : v - 1 < v:=by omega
             have hadd : v - 1+1=v:=by omega
             rw [hi0,zero_add,mod_eq_of_lt hm1,hadd,mod_self]
           · have hm2 : i.1 - 1 < v:=by omega
             have hadd1 : i.1+v - 1=(i.1 - 1)+v:=by omega
             have hadd2 : i.1 - 1+1=i.1:=by omega
             rw [hadd1,add_mod_right,mod_eq_of_lt hm2,hadd2,mod_eq_of_lt hi_lt]
          ext z;simp only [Finset.mem_map,Equiv.coe_toEmbedding,Finset.mem_insert,Finset.mem_singleton];constructor
          · rintro ⟨w,rfl | rfl,rfl⟩
            · exact Or.inr hi
            · exact Or.inl rfl
          · rintro (hz | hz)
            · exact ⟨b,Or.inr rfl,hz.symm⟩
            · exact ⟨a,Or.inl rfl,hi.trans hz.symm⟩
  · intro hcyc;rcases hcyc with h0 | ⟨i,h1⟩ | ⟨i,h2⟩
    · have:s=∅:=by
       ext x;constructor
       · intro hx;have:ψ.symm x∈(∅:FV v):=h0▸Finset.mem_map.mpr ⟨x,hx,rfl⟩;simp at this
       · intro hx;simp at hx
      rw [this];exact hK.1
    · have:s={ψ i}:=by
       ext x;constructor
       · intro hx;have:ψ.symm x∈({i}:FV v):=h1▸Finset.mem_map.mpr ⟨x,hx,rfl⟩;have hxi:=Finset.mem_singleton.mp this;rw [Finset.mem_singleton,←hxi,ψ.apply_symm_apply]
       · intro hx;rw [Finset.mem_singleton.mp hx]
         have : i∈s.map ψ.symm.toEmbedding:=by rw [h1];simp
         obtain ⟨y,hy,hyi⟩:=Finset.mem_map.mp this
         have : y=ψ i:=by rw [←hyi];exact (ψ.apply_symm_apply y).symm
         exact this▸hy
      rw [this];exact hK.2.2 _
    · have hs_eq:s={ψ i,ψ ⟨(i.1+1) % v,mod_lt _ hv⟩}:=by
       ext x;constructor
       · intro hx;have:ψ.symm x∈({i,⟨(i.1+1) % v,mod_lt _ hv⟩}:FV v):=h2▸Finset.mem_map.mpr ⟨x,hx,rfl⟩;simp only [Finset.mem_insert,Finset.mem_singleton] at this ⊢;rcases this with h | h
         · left;rw [←h,ψ.apply_symm_apply]
         · right;rw [←h,ψ.apply_symm_apply]
       · intro hx
         have hmem:ψ.symm x∈({i,⟨(i.1+1) % v,mod_lt _ hv⟩}:FV v):=by simp only [Finset.mem_insert,Finset.mem_singleton] at hx ⊢;rcases hx with rfl | rfl <;> simp
         rw [←h2] at hmem;obtain ⟨y,hy,hyx⟩:=Finset.mem_map.mp hmem;exact (ψ.symm.injective hyx)▸hy
      rw [hs_eq];have hadj:=hseq_adj i.1;rw [←hseq_mod i] at hadj;exact (mem_filter.mp hadj).2.2
 have htop:topSimplexCount K 1=v:=by
  rw [topSimplexCount,card_eq_fintype_card];let nxt (i:Fin v):Fin v:=⟨(i.1+1) % v,mod_lt _ hv⟩
  have hmap_pair:∀ i:Fin v,({ψ i,ψ (nxt i)}:FV v).map ψ.symm.toEmbedding={i,nxt i}:=by
   intro i;ext z;simp only [Finset.mem_map,Equiv.coe_toEmbedding,Finset.mem_insert,Finset.mem_singleton];constructor
   · rintro ⟨w,hw,h⟩;rcases hw with rfl | rfl <;> simp [←h]
   · intro hz;rcases hz with hz | hz
     · exact ⟨ψ i,Or.inl rfl,by simp [hz]⟩
     · exact ⟨ψ (nxt i),Or.inr rfl,by simp [hz]⟩
  have hne_nxt:∀ i:Fin v,i≠nxt i:=fun i h=>by
   have hv1:=congrArg Fin.val h;dsimp [nxt] at hv1
   by_cases hlt:i.1+1 < v
   · rw [mod_eq_of_lt hlt] at hv1;omega
   · have : i.1=v - 1:=by omega
     rw [this,show v - 1+1=v by omega,mod_self] at hv1;omega
  let fEdge:Fin v->{s:FV v // s∈K/\s.card=2}:=fun i=>⟨{ψ i,ψ (nxt i)},(hiff _).mpr (Or.inr (Or.inr ⟨i,hmap_pair i⟩)),card_pair (fun h=>hne_nxt i (ψ.injective h))⟩
  have hf_inj:Function.Injective fEdge:=by
   intro i k hik;have hval:({ψ i,ψ (nxt i)}:FV v)={ψ k,ψ (nxt k)}:=congrArg Subtype.val hik
   have heq_set:({i,nxt i}:FV v)={k,nxt k}:=by rw [←hmap_pair i,←hmap_pair k,hval]
   have hk_mem : k∈({i,nxt i} : FV v):=by rw [heq_set];simp
   simp only [Finset.mem_insert,Finset.mem_singleton] at hk_mem;rcases hk_mem with rfl | hki1
   · rfl
   · exfalso
     have hk1_mem : nxt k∈({i,nxt i} : FV v):=by rw [heq_set];simp
     simp only [Finset.mem_insert,Finset.mem_singleton] at hk1_mem;rcases hk1_mem with h1 | h2
     · have hv1:=congrArg Fin.val h1;rw [hki1] at hv1;dsimp [nxt] at hv1
       have hmod:((i.1+1) % v+1) % v=(i.1+2) % v:=by rw [add_mod,mod_mod,←add_mod]
       rw [hmod] at hv1
       by_cases hlt:i.1+2 < v
       · rw [mod_eq_of_lt hlt] at hv1;omega
       · have hi_lt:i.1 < v:=i.2
         have hm2 : i.1+2 - v < v:=by omega
         have hadd : i.1+2=(i.1+2 - v)+v:=by omega
         have:(i.1+2) % v=i.1+2 - v:=by
          calc (i.1+2) % v=((i.1+2 - v)+v) % v:=congrArg (· % v) hadd
           _=(i.1+2 - v) % v:=add_mod_right _ _
           _=i.1+2 - v:=mod_eq_of_lt hm2
         rw [this] at hv1;omega
     · exact hne_nxt k (hki1.trans h2.symm)
  have hf_surj:FSJ fEdge:=by
   rintro ⟨s,hs,hsc⟩
   have hcard_map : (s.map ψ.symm.toEmbedding).card=2:=by rw [Finset.card_map,hsc]
   rcases (hiff s).mp hs with h0 | ⟨i,h1⟩ | ⟨i,h2⟩
   · rw [h0] at hcard_map;simp at hcard_map
   · rw [h1] at hcard_map;simp at hcard_map
   · refine ⟨i,Subtype.ext ?_⟩;ext x;constructor
     · intro hx;simp only [fEdge,Finset.mem_insert,Finset.mem_singleton] at hx
       have hm : ψ.symm x∈({i,nxt i} : FV v):=by rcases hx with rfl | rfl <;> simp
       rw [←h2] at hm;obtain ⟨y,hy,hyx⟩:=Finset.mem_map.mp hm;exact (ψ.symm.injective hyx)▸hy
     · intro hx;have hm:ψ.symm x∈({i,nxt i}:FV v):=h2▸Finset.mem_map.mpr ⟨x,hx,rfl⟩;simp only [fEdge,Finset.mem_insert,Finset.mem_singleton] at hm ⊢;rcases hm with h | h
       · left;rw [←h,ψ.apply_symm_apply]
       · right;rw [←h,ψ.apply_symm_apply]
  exact (Fintype.card_congr (Equiv.ofBijective fEdge ⟨hf_inj,hf_surj⟩).symm).trans (card_fin v)
 exact ⟨hv_ge3,htop,ψ.symm,hiff⟩
private theorem p140 {v₀:ℕ} {K0:Faces v₀} (hK0:SC K0)
 (hloc0:LE 1 (RK K0)) :
 ∃ C:ℝ,0 < C/\∀ N:ℕ,(count K0 1 N:ℝ) ≤ C ^ N:=by
 refine p137 (d:=1) (v₀:=v₀) (K0:=K0)
  (by norm_num) (by norm_num) hK0 hloc0 1 le_rfl (fun _=>Unit)
  (fun _=>inferInstance) (fun n _=>by simp) ?_ (fun _ _=>()) ?_
 · intro M;have ⟨hge3,htop,_⟩:=p139 M.hK M.hv M.hconn M.hloc;have:=M.htop;omega
 · intro n M1 M2 _;have ⟨_,htop1,φ₁,hφ₁⟩:=p139 M1.hK M1.hv M1.hconn M1.hloc;have ⟨_,htop2,φ₂,hφ₂⟩:=p139 M2.hK M2.hv M2.hconn M2.hloc;have hv_eq:M1.v=M2.v:=htop1.symm.trans (M1.htop.trans (M2.htop.symm.trans htop2));let eCast:Fin M1.v ≃ Fin M2.v:=finCongr hv_eq;refine ⟨φ₁.trans (eCast.trans φ₂.symm),fun s=>?_⟩;rw [hφ₁ s]
   have hmap:s.map (φ₁.trans (eCast.trans φ₂.symm)).toEmbedding =((s.map φ₁.toEmbedding).map eCast.toEmbedding).map φ₂.symm.toEmbedding:=by rw [Finset.map_map,Finset.map_map];congr 1
   rw [hmap,hφ₂]
   have hinv:(((s.map φ₁.toEmbedding).map eCast.toEmbedding).map φ₂.symm.toEmbedding).map φ₂.toEmbedding =(s.map φ₁.toEmbedding).map eCast.toEmbedding:=by ext z;simp
   rw [hinv]
   have hcyc_cast:∀ (v₁ v2:ℕ) (hv:v₁=v2) (t:Finset (Fin v₁)),t∈p138 v₁↔t.map (finCongr hv).toEmbedding∈p138 v2:=by rintro v₁ _ rfl t;simp
   exact hcyc_cast M1.v M2.v hv_eq (s.map φ₁.toEmbedding)
private lemma p141 {v:ℕ} {K:Faces v} (hK:SC K)
 (hv:0 < v) (hloc:LE 2 (RK K)) :
 (∀ s∈K,s.card ≤ 3) /\
 (∀ e:p75 K,(FU.filter (fun t:p76 K=>e.1⊆t.1)).card=2) /\
 (∀ s:FV v,s∈K↔s=∅\/∃ t:p76 K,s⊆t.1) /\
 3*Nat.card (p76 K)=2*Nat.card (p75 K) /\
 4 ≤ Nat.card (p76 K):=by
 classical
 have hdim2:∀ s∈K,s.card ≤ 3:=p100 hK hloc
 have hedge2:∀ e:p75 K,(FU.filter (fun t:p76 K=>e.1⊆t.1)).card=2:=by
  intro e;obtain ⟨a,b,hab,heq⟩:=card_eq_two.mp e.2.2;let T:FV v:=FU.filter (fun c=>c≠a/\c≠b/\({a,b,c}:FV v)∈K);have hTcard : T.card=2:=p104 hK hloc hab (heq▸e.2.1) T (fun c=>by simp [T])
  have heq_card:(FU.filter (fun t:p76 K=>e.1⊆t.1)).card=T.card:=by
   refine card_bij (fun (t:p76 K) ht=>by
    have hsub:({a,b}:FV v)⊆t.1:=heq▸(mem_filter.mp ht).2
    have hd1:(t.1 \ {a,b}).card=1:=by have:=card_sdiff_add_card_eq_card hsub;rw [t.2.2,card_pair hab] at this;omega
    exact (card_eq_one.mp hd1).choose) ?_ ?_ ?_
   · intro t ht;have hsub:({a,b}:FV v)⊆t.1:=heq▸(mem_filter.mp ht).2
     have hd1:(t.1 \ {a,b}).card=1:=by have:=card_sdiff_add_card_eq_card hsub;rw [t.2.2,card_pair hab] at this;omega
     set c:=(card_eq_one.mp hd1).choose;have hc_eq:t.1 \ {a,b}={c}:=(card_eq_one.mp hd1).choose_spec
     have hc_mem : c∈t.1 \ {a,b}:=by rw [hc_eq];simp
     have hcnab:c≠a/\c≠b:=by have:=(Finset.mem_sdiff.mp hc_mem).2;simpa [not_or] using this
     have ht_eq:t.1={a,b,c}:=by
      ext x;constructor
      · intro hx
        by_cases hxab:x∈({a,b}:FV v)
        · simp only [Finset.mem_insert,Finset.mem_singleton] at hxab ⊢;tauto
        · have:x∈({c}:FV v):=hc_eq▸Finset.mem_sdiff.mpr ⟨hx,hxab⟩;simp [Finset.mem_singleton.mp this]
      · intro hx;simp only [Finset.mem_insert,Finset.mem_singleton] at hx;rcases hx with rfl | rfl | rfl
        · exact hsub (by simp)
        · exact hsub (by simp)
        · exact (Finset.mem_sdiff.mp hc_mem).1
     exact mem_filter.mpr ⟨Finset.mem_univ _,hcnab.1,hcnab.2,ht_eq▸t.2.1⟩
   · intro t1 ht₁ t2 ht₂ heqc;have hsub₁:({a,b}:FV v)⊆t1.1:=heq▸(mem_filter.mp ht₁).2;have hsub₂:({a,b}:FV v)⊆t2.1:=heq▸(mem_filter.mp ht₂).2
     have hd₁:(t1.1 \ {a,b}).card=1:=by have:=card_sdiff_add_card_eq_card hsub₁;rw [t1.2.2,card_pair hab] at this;omega
     have hd₂:(t2.1 \ {a,b}).card=1:=by have:=card_sdiff_add_card_eq_card hsub₂;rw [t2.2.2,card_pair hab] at this;omega
     have hdiff_eq:t1.1 \ {a,b}=t2.1 \ {a,b}:=by rw [(card_eq_one.mp hd₁).choose_spec,(card_eq_one.mp hd₂).choose_spec,heqc]
     apply Subtype.ext;rw [←Finset.sdiff_union_of_subset hsub₁,←Finset.sdiff_union_of_subset hsub₂,hdiff_eq]
   · intro c hc;have hcf:=(mem_filter.mp hc).2
     have hcard3:({a,b,c}:FV v).card=3:=by rw [card_insert_of_notMem (by simp [hab,hcf.1.symm]),card_pair hcf.2.1.symm]
     let t:p76 K:=⟨{a,b,c},hcf.2.2,hcard3⟩;refine ⟨t,mem_filter.mpr ⟨Finset.mem_univ _,by rw [heq];intro x hx;simp [t] at hx ⊢;tauto⟩,?_⟩
     have hsub : ({a,b} : FV v)⊆t.1:=by intro x hx;simp [t] at hx ⊢;tauto
     have hd1:(t.1 \ {a,b}).card=1:=by have:=card_sdiff_add_card_eq_card hsub;rw [t.2.2,card_pair hab] at this;omega
     have hspec:=(card_eq_one.mp hd1).choose_spec;have hcm : c∈t.1 \ {a,b}:=Finset.mem_sdiff.mpr ⟨by simp [t],by simp [hcf.1,hcf.2.1]⟩;rw [hspec,Finset.mem_singleton] at hcm;exact hcm.symm
  rw [heq_card,hTcard]
 have hpure:∀ s:FV v,s∈K↔s=∅\/∃ t:p76 K,s⊆t.1:=by
  intro s;constructor
  · intro hs;have hcard:=hdim2 s hs
    by_cases h0:s.card=0
    · exact Or.inl (card_eq_zero.mp h0)
    · right
      by_cases h3:s.card=3
      · exact ⟨⟨s,hs,h3⟩,Finset.Subset.refl _⟩
      · by_cases h2:s.card=2
        · let e:p75 K:=⟨s,hs,h2⟩;obtain ⟨t,ht⟩:=card_pos.mp (by rw [hedge2 e];norm_num : 0 < (FU.filter (fun t : p76 K=>e.1⊆t.1)).card);exact ⟨t,(mem_filter.mp ht).2⟩
        · have h1 : s.card=1:=by omega
          obtain ⟨u,rfl⟩:=card_eq_one.mp h1;let Nbr:=FU.filter (fun w:Fin v=>w≠u/\({u,w}:FV v)∈K);obtain ⟨hNbr_ne,_⟩:=p106 hK hloc u Nbr (fun w=>by simp [Nbr]);obtain ⟨w,hw⟩:=hNbr_ne;have hwf:=(mem_filter.mp hw).2;let e:p75 K:=⟨{u,w},hwf.2,card_pair hwf.1.symm⟩;obtain ⟨t,ht⟩:=card_pos.mp (by rw [hedge2 e];norm_num : 0 < (FU.filter (fun t : p76 K=>e.1⊆t.1)).card);exact ⟨t,(by simp : ({u} : FV v)⊆{u,w}).trans (mem_filter.mp ht).2⟩
  · rintro (rfl | ⟨t,hsub⟩)
    · exact hK.1
    · exact hK.2.1 t.1 t.2.1 s hsub
 have h3n2E:3*Nat.card (p76 K)=2*Nat.card (p75 K):=by
  rw [card_eq_fintype_card,card_eq_fintype_card]
  have htri3:∀ t:p76 K,(FU.filter (fun e:p75 K=>e.1⊆t.1)).card=3:=by
   intro t
   have heq:(FU.filter (fun e:p75 K=>e.1⊆t.1)).card=t.1.card:=by
    refine card_bij (fun (e:p75 K) he=>by
     have hsub:e.1⊆t.1:=(mem_filter.mp he).2
     have hd1:(t.1 \ e.1).card=1:=by have:=card_sdiff_add_card_eq_card hsub;rw [t.2.2,e.2.2] at this;omega
     exact (card_eq_one.mp hd1).choose) ?_ ?_ ?_
    · intro e he;have hsub:e.1⊆t.1:=(mem_filter.mp he).2
      have hd1:(t.1 \ e.1).card=1:=by have:=card_sdiff_add_card_eq_card hsub;rw [t.2.2,e.2.2] at this;omega
      set c:=(card_eq_one.mp hd1).choose;have hspec:t.1 \ e.1={c}:=(card_eq_one.mp hd1).choose_spec
      have hm : c∈t.1 \ e.1:=by rw [hspec];simp
      exact (Finset.mem_sdiff.mp hm).1
    · intro e₁ he₁ e₂ he₂ heq;have hsub₁:e₁.1⊆t.1:=(mem_filter.mp he₁).2;have hsub₂:e₂.1⊆t.1:=(mem_filter.mp he₂).2
      have hd₁:(t.1 \ e₁.1).card=1:=by have:=card_sdiff_add_card_eq_card hsub₁;rw [t.2.2,e₁.2.2] at this;omega
      have hd₂:(t.1 \ e₂.1).card=1:=by have:=card_sdiff_add_card_eq_card hsub₂;rw [t.2.2,e₂.2.2] at this;omega
      have hsdiff:t.1 \ e₁.1=t.1 \ e₂.1:=by rw [(card_eq_one.mp hd₁).choose_spec,(card_eq_one.mp hd₂).choose_spec,heq]
      apply Subtype.ext;ext x
      by_cases hxt:x∈t.1
      · have h1 : x∈t.1 \ e₁.1↔x∉e₁.1:=by simp [hxt]
        have h2 : x∈t.1 \ e₂.1↔x∉e₂.1:=by simp [hxt]
        rw [hsdiff] at h1;tauto
      · exact iff_of_false (fun h=>hxt (hsub₁ h)) (fun h=>hxt (hsub₂ h))
    · intro x hx
      let e:p75 K:=⟨t.1.erase x,hK.2.1 t.1 t.2.1 _ (Finset.erase_subset x t.1),
       by rw [card_erase_of_mem hx,t.2.2]⟩
      refine ⟨e,mem_filter.mpr ⟨Finset.mem_univ _,Finset.erase_subset x t.1⟩,?_⟩;have hsub:e.1⊆t.1:=Finset.erase_subset x t.1
      have hd1:(t.1 \ e.1).card=1:=by have:=card_sdiff_add_card_eq_card hsub;rw [t.2.2,e.2.2] at this;omega
      have hspec:=(card_eq_one.mp hd1).choose_spec;have hxm:x∈t.1 \ e.1:=Finset.mem_sdiff.mpr ⟨hx,Finset.notMem_erase x t.1⟩;rw [hspec,Finset.mem_singleton] at hxm;exact hxm.symm
   rw [heq,t.2.2]
  have hL:∑ t:p76 K,(FU.filter (fun e:p75 K=>e.1⊆t.1)).card =3*Fintype.card (p76 K):=by simp [htri3,mul_comm]
  have hR:∑ e:p75 K,(FU.filter (fun t:p76 K=>e.1⊆t.1)).card =2*Fintype.card (p75 K):=by simp [hedge2,mul_comm]
  rw [←hL,←hR];simp only [Finset.card_filter];exact Finset.sum_comm
 have hn_ge4:4 ≤ Nat.card (p76 K):=by
  obtain ⟨t0,_⟩:∃ t:p76 K,True:=by
   rcases (hpure {⟨0,hv⟩}).mp (hK.2.2 ⟨0,hv⟩) with h | ⟨t,_⟩
   · simp at h
   · exact ⟨t,trivial⟩
  have hcard_pos:0 < Nat.card (p76 K):=by rw [Nat.card_pos_iff];exact ⟨⟨t0⟩,inferInstance⟩
  have h3edges:(FU.filter (fun e:p75 K=>e.1⊆t0.1)).card=3:=by
   have hsub:∀ x∈t0.1,(t0.1.erase x).card=2:=fun x hx=>by
    rw [card_erase_of_mem hx,t0.2.2]
   have hcard_eq:(FU.filter (fun e:p75 K=>e.1⊆t0.1)).card=t0.1.card:=by
    refine card_bij (fun e he=>by
     have hsub:e.1⊆t0.1:=(mem_filter.mp he).2
     have hd1:(t0.1 \ e.1).card=1:=by have:=card_sdiff_add_card_eq_card hsub;rw [t0.2.2,e.2.2] at this;omega
     exact (card_eq_one.mp hd1).choose) ?_ ?_ ?_
    · intro e he;have hsub:e.1⊆t0.1:=(mem_filter.mp he).2
      have hd1:(t0.1 \ e.1).card=1:=by have:=card_sdiff_add_card_eq_card hsub;rw [t0.2.2,e.2.2] at this;omega
      set c:=(card_eq_one.mp hd1).choose;have hspec:t0.1 \ e.1={c}:=(card_eq_one.mp hd1).choose_spec
      have hm : c∈t0.1 \ e.1:=by rw [hspec];simp
      exact (Finset.mem_sdiff.mp hm).1
    · intro e₁ he₁ e₂ he₂ heq;have hsub₁:=(mem_filter.mp he₁).2;have hsub₂:=(mem_filter.mp he₂).2
      have hd₁:(t0.1 \ e₁.1).card=1:=by have:=card_sdiff_add_card_eq_card hsub₁;rw [t0.2.2,e₁.2.2] at this;omega
      have hd₂:(t0.1 \ e₂.1).card=1:=by have:=card_sdiff_add_card_eq_card hsub₂;rw [t0.2.2,e₂.2.2] at this;omega
      have hsdiff:t0.1 \ e₁.1=t0.1 \ e₂.1:=by rw [(card_eq_one.mp hd₁).choose_spec,(card_eq_one.mp hd₂).choose_spec,heq]
      apply Subtype.ext;ext x
      by_cases hxt:x∈t0.1
      · have h1 : x∈t0.1 \ e₁.1↔x∉e₁.1:=by simp [hxt]
        have h2 : x∈t0.1 \ e₂.1↔x∉e₂.1:=by simp [hxt]
        rw [hsdiff] at h1;tauto
      · exact iff_of_false (fun h=>hxt (hsub₁ h)) (fun h=>hxt (hsub₂ h))
    · intro x hx;let e:p75 K:=⟨t0.1.erase x,hK.2.1 t0.1 t0.2.1 _ (Finset.erase_subset x t0.1),hsub x hx⟩;refine ⟨e,mem_filter.mpr ⟨Finset.mem_univ _,Finset.erase_subset x t0.1⟩,?_⟩
      have hd1:(t0.1 \ e.1).card=1:=by have:=card_sdiff_add_card_eq_card (Finset.erase_subset x t0.1);change (t0.1 \ e.1).card+e.1.card=t0.1.card at this;rw [t0.2.2,e.2.2] at this;omega
      have hm:x∈t0.1 \ e.1:=Finset.mem_sdiff.mpr ⟨hx,Finset.notMem_erase x t0.1⟩;rw [(card_eq_one.mp hd1).choose_spec,Finset.mem_singleton] at hm;exact hm.symm
   rw [hcard_eq,t0.2.2]
  have hopp:∀ e:p75 K,e.1⊆t0.1->∃ t:p76 K,e.1⊆t.1/\t≠t0:=fun e he=>by
   have h2:=hedge2 e;have ht0_mem:t0∈FU.filter (fun t:p76 K=>e.1⊆t.1):=mem_filter.mpr ⟨Finset.mem_univ _,he⟩
   have h1:((FU.filter (fun t:p76 K=>e.1⊆t.1)).erase t0).card=1:=by rw [card_erase_of_mem ht0_mem,h2]
   obtain ⟨t,ht⟩:=card_pos.mp (by omega : 0 < ((FU.filter (fun t : p76 K=>e.1⊆t.1)).erase t0).card);exact ⟨t,(mem_filter.mp (mem_erase.mp ht).2).2,(mem_erase.mp ht).1⟩
  let S3:=FU.filter (fun e:p75 K=>e.1⊆t0.1);let f:{e:p75 K // e∈S3}->p76 K:=fun e=>(hopp e.1 (mem_filter.mp e.2).2).choose
  have hf_inj:Function.Injective f:=by
   intro e₁ e₂ heq;have hsub₁:=(hopp e₁.1 (mem_filter.mp e₁.2).2).choose_spec.1;have hne₁:=(hopp e₁.1 (mem_filter.mp e₁.2).2).choose_spec.2;have hsub₂:=(hopp e₂.1 (mem_filter.mp e₂.2).2).choose_spec.1;by_contra hne_e;have hu:e₁.1.1∪e₂.1.1⊆t0.1:=Finset.union_subset (mem_filter.mp e₁.2).2 (mem_filter.mp e₂.2).2;have hu2:e₁.1.1∪e₂.1.1⊆(f e₁).1:=Finset.union_subset hsub₁ (heq▸hsub₂)
   have hcard_ge3:3 ≤ (e₁.1.1∪e₂.1.1).card:=by
    have hlt:e₁.1.1 ⊂ e₁.1.1∪e₂.1.1:=by refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left,fun h=>hne_e (Subtype.ext (Subtype.ext ?_))⟩;have hsub12:e₂.1.1⊆e₁.1.1:=Finset.subset_union_right.trans h.symm.subset;exact (Finset.eq_of_subset_of_card_le hsub12 (by rw [e₁.1.2.2,e₂.1.2.2])).symm
    have:=Finset.card_lt_card hlt;rw [e₁.1.2.2] at this;omega
   have h1 : e₁.1.1∪e₂.1.1=t0.1:=Finset.eq_of_subset_of_card_le hu (by rw [t0.2.2];exact hcard_ge3);have h2 : e₁.1.1∪e₂.1.1=(f e₁).1:=Finset.eq_of_subset_of_card_le hu2 (by rw [(f e₁).2.2];exact hcard_ge3);exact hne₁ (Subtype.ext (h2.symm.trans h1))
  have ht0_not_img:t0∉FU.image f:=by simp only [Finset.mem_image,Finset.mem_univ,true_and,not_exists];intro e;exact (hopp e.1 (mem_filter.mp e.2).2).choose_spec.2
  have h4:(insert t0 (FU.image f)).card=4:=by rw [card_insert_of_notMem ht0_not_img,Finset.card_image_of_injective _ hf_inj,card_univ,card_coe,h3edges]
  rw [card_eq_fintype_card];exact h4▸Finset.card_le_univ _
 exact ⟨hdim2,hedge2,hpure,h3n2E,hn_ge4⟩
private lemma p142 {v:ℕ} {K:Faces v} (hK:SC K)
 (hv:0 < v) (hconn:∀ a b:Fin v,p70 K a b)
 (hloc:LE 2 (RK K)) :
 ∃ (Tstar:Finset (p75 K)),Tstar.card+1=Nat.card (p76 K) /\(∀ (A:Finset (p76 K)),A.Nonempty->A≠FU ->∃ e∈Tstar,∃ t1∈A,∃ t2∉A,e.1⊆t1.1/\e.1⊆t2.1) /\(∀ (B:Finset (p75 K)),B.Nonempty->B⊆Tstar ->∃ t:p76 K,(B.filter (fun e=>e.1⊆t.1)).card=1) /\(Nat.card (p76 K)+v ≤ Nat.card (p75 K)+2):=by
 classical
 obtain ⟨hdim2,hedge2,hpure,h3n2E,hn_ge4⟩:=p141 hK hv hloc
 have hprimal:∃ (T:Finset (p75 K)) (ord:Fin v->ℕ),T.card+1=v /\∀ (B:Finset (p75 K)),B.Nonempty->B⊆T ->∃ u:Fin v,(B.filter (fun e=>u∈e.1)).card=1:=by
  have hgrow:∀ k:ℕ,1 ≤ k->k ≤ v ->∃ (S:FV v) (T:Finset (p75 K)),S.card=k/\T.card+1=k /\(∀ e∈T,e.1⊆S) /\(∀ B:Finset (p75 K),B.Nonempty->B⊆T ->∃ u:Fin v,(B.filter (fun e=>u∈e.1)).card=1):=by
   intro k hk hkv
   induction k with
   | zero=>omega
   | succ k ih=>
    by_cases hk0:k=0
    · subst hk0
      exact ⟨{⟨0,hv⟩},∅,by simp,by simp,fun _ h=>by simp at h,fun B hB hsub=>by
       have:=Finset.subset_empty.mp hsub;subst this;exact (Finset.not_nonempty_empty hB).elim⟩
    · obtain ⟨S,T,hScard,hTcard,hTS,hleaf⟩:=ih (by omega) (by omega);obtain ⟨u0,hu0⟩:=card_pos.mp (by omega : 0 < S.card)
      have hnotuniv:S≠FU:=fun h=>by
       have:=congrArg Finset.card h;simp [hScard] at this;omega
      obtain ⟨w0,hw0⟩:∃ w:Fin v,w∉S:=by by_contra hall;push Not at hall;exact hnotuniv (Finset.eq_univ_iff_forall.mpr hall)
      obtain ⟨len,ws,hws,hws0,hwsl⟩:=hconn u0 w0
      have hex_cross:∃ i < len,ws i∈S/\ws (i+1)∉S:=by
       by_contra hno;push Not at hno
       have hallS:∀ m ≤ len,ws m∈S:=fun m=>by
        induction m with
        | zero=>intro _;rw [hws0];exact hu0
        | succ m ihm=>intro hm;have h1:=ihm (by omega);by_contra h2;exact h2 (hno m (by omega) h1)
       exact hw0 (hwsl▸hallS len le_rfl)
      obtain ⟨i,hi,huS,hwNS⟩:=hex_cross;have hne_uw:ws i≠ws (i+1):=fun h=>hwNS (h▸huS);let eNew:p75 K:=⟨{ws i,ws (i+1)},hws i hi,card_pair hne_uw⟩;have heNew_notT : eNew∉T:=fun h=>hwNS (hTS eNew h (by simp [eNew]))
      refine ⟨insert (ws (i+1)) S,insert eNew T,
       by rw [card_insert_of_notMem hwNS,hScard],
       by rw [card_insert_of_notMem heNew_notT];omega,
       fun e he=>?_,fun B hB hBsub=>?_⟩
      · rcases Finset.mem_insert.mp he with rfl | heT
        · intro z hz;simp only [eNew,Finset.mem_insert,Finset.mem_singleton] at hz;rcases hz with rfl | rfl
          · exact Finset.mem_insert_of_mem huS
          · exact Finset.mem_insert_self _ _
        · exact (hTS e heT).trans (Finset.subset_insert _ _)
      · by_cases heB:eNew∈B
        · refine ⟨ws (i+1),?_⟩
          have hfilt:B.filter (fun e=>ws (i+1)∈e.1)={eNew}:=by
           ext e;simp only [mem_filter,Finset.mem_singleton];constructor
           · rintro ⟨heBm,hwin⟩
             rcases Finset.mem_insert.mp (hBsub heBm) with rfl | heT
             · rfl
             · exact (hwNS (hTS e heT hwin)).elim
           · rintro rfl;exact ⟨heB,by simp [eNew]⟩
          rw [hfilt,Finset.card_singleton]
        · exact hleaf B hB fun e he=>by
           rcases Finset.mem_insert.mp (hBsub he) with rfl | heT
           · exact (heB he).elim
           · exact heT
  obtain ⟨S,T,hScard,hTcard,_,hleaf⟩:=hgrow v hv le_rfl;exact ⟨T,fun _=>0,hTcard,hleaf⟩
 obtain ⟨T,_,hTcard,hTleaf⟩:=hprimal;let dualAdj (t1 t2:p76 K):Prop:=∃ e:p75 K,e.1⊆t1.1/\e.1⊆t2.1;let dualReach (t1 t2:p76 K):Prop:=ReflTransGen dualAdj t1 t2
 have hdual_same_vert:∀ (u:Fin v) (t1 t2:p76 K),u∈t1.1->u∈t2.1->dualReach t1 t2:=by
  intro u t1 t2 hu1 hu2;let Nbr:=FU.filter (fun w:Fin v=>w≠u/\({u,w}:FV v)∈K);obtain ⟨_,hlink_conn⟩:=p106 hK hloc u Nbr (fun w=>by simp [Nbr]);let eN:Fin Nbr.card ≃ Nbr:=(equivFinOfCardEq (card_coe Nbr)).symm
  have h1 : (t1.1.erase u).card=2:=by rw [card_erase_of_mem hu1,t1.2.2]
  have h2 : (t2.1.erase u).card=2:=by rw [card_erase_of_mem hu2,t2.2.2]
  obtain ⟨a,ha⟩:=card_pos.mp (by omega : 0 < (t1.1.erase u).card);obtain ⟨b,hb⟩:=card_pos.mp (by omega : 0 < (t2.1.erase u).card)
  have haN:a∈Nbr:=mem_filter.mpr ⟨Finset.mem_univ _,(mem_erase.mp ha).1,
   hK.2.1 t1.1 t1.2.1 _ (fun z hz=>by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl;exact hu1;exact (mem_erase.mp ha).2)⟩
  have hbN:b∈Nbr:=mem_filter.mpr ⟨Finset.mem_univ _,(mem_erase.mp hb).1,
   hK.2.1 t2.1 t2.2.1 _ (fun z hz=>by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl;exact hu2;exact (mem_erase.mp hb).2)⟩
  have hadj_uw:∀ (w:Fin v) (hw:w≠u) (s₁ s₂:p76 K),u∈s₁.1->w∈s₁.1->u∈s₂.1->w∈s₂.1->dualAdj s₁ s₂:=fun w hw s₁ s₂ h1u h1w h2u h2w=>by
   have heK:({u,w}:FV v)∈K:=hK.2.1 s₁.1 s₁.2.1 _ (fun z hz=>by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz;rcases hz with rfl | rfl <;> assumption)
   exact ⟨⟨{u,w},heK,card_pair hw.symm⟩,fun z hz=>by simp only [Finset.mem_insert,Finset.mem_singleton] at hz;rcases hz with rfl | rfl <;> assumption,fun z hz=>by simp only [Finset.mem_insert,Finset.mem_singleton] at hz;rcases hz with rfl | rfl <;> assumption⟩
  obtain ⟨len,ws,hws,hw0,hwn⟩:=hlink_conn eN (eN.symm ⟨a,haN⟩) (eN.symm ⟨b,hbN⟩)
  have hstep:∀ k ≤ len,∀ t:p76 K,u∈t.1->(eN (ws k)).1∈t.1->dualReach t1 t:=by
   intro k
   induction k with
   | zero=>
    intro _ t htu hta
    have haeq : (eN (ws 0)).1=a:=by rw [hw0];simp
    rw [haeq] at hta;exact ReflTransGen.single (hadj_uw a (mem_erase.mp ha).1 t1 t hu1 (mem_erase.mp ha).2 htu hta)
   | succ k ih=>
    intro hk t htu htw
    by_cases heq:ws (k+1)=ws k
    · exact ih (by omega) t htu (heq▸htw)
    · have hmemL:=hws k (by omega);change insert u (({ws k,ws (k+1)}:Finset (Fin Nbr.card)).image (fun j=>(eN j).1))∈K at hmemL;set w1:=(eN (ws k)).1;set w2:=(eN (ws (k+1))).1;have hw1u:w1≠u:=(mem_filter.mp (eN (ws k)).2).2.1;have hw2u:w2≠u:=(mem_filter.mp (eN (ws (k+1))).2).2.1;have hw12:w1≠w2:=fun h=>heq (eN.injective (Subtype.ext h)).symm
      have htri_mem:({u,w1,w2}:FV v)∈K:=by convert hmemL using 1;ext z;simp [w1,w2]
      have hcard3:({u,w1,w2}:FV v).card=3:=by rw [card_insert_of_notMem (by simp [hw1u.symm,hw2u.symm]),card_pair hw12]
      let tmid:p76 K:=⟨{u,w1,w2},htri_mem,hcard3⟩;have hr1 : dualReach t1 tmid:=ih (by omega) tmid (by simp [tmid]) (by simp [tmid]);have hr2 : dualAdj tmid t:=hadj_uw w2 hw2u tmid t (by simp [tmid]) (by simp [tmid]) htu htw;exact hr1.tail hr2
  have hbeq : (eN (ws len)).1=b:=by rw [hwn];simp
  exact hstep len le_rfl t2 hu2 (hbeq.symm▸(mem_erase.mp hb).2)
 have hdual_conn:∀ t1 t2:p76 K,dualReach t1 t2:=by
  intro t1 t2;obtain ⟨u₁,hu₁⟩:=card_pos.mp (by rw [t1.2.2];norm_num : 0 < t1.1.card);obtain ⟨u2,hu₂⟩:=card_pos.mp (by rw [t2.2.2];norm_num : 0 < t2.1.card);obtain ⟨len,ws,hws,hw0,hwn⟩:=hconn u₁ u2
  have hwalk:∀ k ≤ len,∀ t:p76 K,ws k∈t.1->dualReach t1 t:=by
   intro k
   induction k with
   | zero=>intro _ t ht;exact hdual_same_vert u₁ t1 t hu₁ (hw0▸ht)
   | succ k ih=>
    intro hk t ht;rcases (hpure {ws k,ws (k+1)}).mp (hws k (by omega)) with h0 | ⟨tmid,hsub⟩
    · simp at h0
    · have hr1 : dualReach t1 tmid:=ih (by omega) tmid (hsub (by simp));have hr2 : dualReach tmid t:=hdual_same_vert (ws (k+1)) tmid t (hsub (by simp)) ht;exact hr1.trans hr2
  exact hwalk len le_rfl t2 (hwn.symm▸hu₂)
 have hcut_outside_T:∀ A:Finset (p76 K),A.Nonempty->A≠FU ->∃ e:p75 K,e∉T/\∃ t1∈A,∃ t2∉A,e.1⊆t1.1/\e.1⊆t2.1:=by
  intro A hAne hAnu;let B:Finset (p75 K):=FU.filter (fun e:p75 K=>∃ t1∈A,∃ t2∉A,e.1⊆t1.1/\e.1⊆t2.1)
  have hB_ne:B.Nonempty:=by
   obtain ⟨t1,ht₁⟩:=hAne
   obtain ⟨t2,ht₂⟩:∃ t:p76 K,t∉A:=by by_contra hall;push Not at hall;exact hAnu (Finset.eq_univ_iff_forall.mpr hall)
   have hfind:∀ t:p76 K,dualReach t1 t->t∉A->B.Nonempty:=by
    intro t hr
    induction hr with
    | refl=>intro h;exact (h ht₁).elim
    | @tail s₁ s₂ _ hadj ih=>
     intro hs2
     by_cases hs1:s₁∈A
     · obtain ⟨e,he1,he2⟩:=hadj;exact ⟨e,mem_filter.mpr ⟨Finset.mem_univ _,s₁,hs1,s₂,hs2,he1,he2⟩⟩
     · exact ih hs1
   exact hfind t2 (hdual_conn t1 t2) ht₂
  by_contra hallT;push Not at hallT
  have hBsubT:B⊆T:=fun e he=>by
   by_contra heT;obtain ⟨t1,ht₁,t2,ht₂,h1,h2⟩:=(mem_filter.mp he).2;exact hallT e heT t1 ht₁ t2 ht₂ h1 h2
  obtain ⟨u,hu1⟩:=hTleaf B hB_ne hBsubT
  have hsum_odd:(∑ e∈FU.filter (fun e:p75 K=>u∈e.1),(if e∈B then (1:ZMod 2) else 0))=1:=by
   rw [←Finset.sum_filter]
   have hfilt:(FU.filter (fun e:p75 K=>u∈e.1)).filter (fun e=>e∈B) =B.filter (fun e=>u∈e.1):=by ext e;simp [and_comm]
   rw [hfilt,sum_const,hu1,one_smul]
  have hedge_mod2:∀ e:p75 K,(if e∈B then (1:ZMod 2) else 0) =∑ t∈FU.filter (fun t:p76 K=>e.1⊆t.1),(if t∈A then (1:ZMod 2) else 0):=by
   intro e;obtain ⟨t1,t2,hne,hpair⟩:=card_eq_two.mp (hedge2 e);rw [hpair,Finset.sum_pair hne]
   have ht1_m : t1∈FU.filter (fun t : p76 K=>e.1⊆t.1):=by rw [hpair];simp
   have ht2_m : t2∈FU.filter (fun t : p76 K=>e.1⊆t.1):=by rw [hpair];simp
   have hsub1:e.1⊆t1.1:=(mem_filter.mp ht1_m).2;have hsub2:e.1⊆t2.1:=(mem_filter.mp ht2_m).2
   have hall_t:∀ t:p76 K,e.1⊆t.1->t=t1\/t=t2:=fun t ht=>by
    have hm:t∈({t1,t2}:Finset (p76 K)):=hpair▸mem_filter.mpr ⟨Finset.mem_univ _,ht⟩;simpa using hm
   by_cases h1A:t1∈A <;> by_cases h2A:t2∈A
   · have heB:e∉B:=by
      simp only [B,mem_filter,Finset.mem_univ,true_and,not_exists,not_and];intro s₁ hs₁ s₂ hs₂ h1s h2s;rcases hall_t s₂ h2s with rfl | rfl <;> contradiction
     rw [if_neg heB,if_pos h1A,if_pos h2A];decide
   · have heB:e∈B:=mem_filter.mpr ⟨Finset.mem_univ _,t1,h1A,t2,h2A,hsub1,hsub2⟩;rw [if_pos heB,if_pos h1A,if_neg h2A,add_zero]
   · have heB:e∈B:=mem_filter.mpr ⟨Finset.mem_univ _,t2,h2A,t1,h1A,hsub2,hsub1⟩;rw [if_pos heB,if_neg h1A,if_pos h2A,zero_add]
   · have heB:e∉B:=by
      simp only [B,mem_filter,Finset.mem_univ,true_and,not_exists,not_and];intro s₁ hs₁ s₂ _ h1s _;rcases hall_t s₁ h1s with rfl | rfl <;> contradiction
     rw [if_neg heB,if_neg h1A,if_neg h2A,add_zero]
  have hsum_even:(∑ e∈FU.filter (fun e:p75 K=>u∈e.1),(if e∈B then (1:ZMod 2) else 0))=0:=by
   have hstep1:(∑ e∈FU.filter (fun e:p75 K=>u∈e.1),(if e∈B then (1:ZMod 2) else 0)) =∑ t:p76 K,(if t∈A then (1:ZMod 2) else 0) *((FU.filter (fun e:p75 K=>u∈e.1/\e.1⊆t.1)).card:ZMod 2):=by
    calc ∑ e∈FU.filter (fun e:p75 K=>u∈e.1),(if e∈B then (1:ZMod 2) else 0)
          =∑ e∈FU.filter (fun e:p75 K=>u∈e.1),∑ t∈FU.filter (fun t:p76 K=>e.1⊆t.1),(if t∈A then (1:ZMod 2) else 0):=sum_congr rfl fun e _=>hedge_mod2 e
     _=∑ e:p75 K,∑ t:p76 K,(if u∈e.1/\e.1⊆t.1 then (if t∈A then (1:ZMod 2) else 0) else 0):=by
          rw [Finset.sum_filter];refine sum_congr rfl fun e _=>?_;split_ifs with hue
          · rw [Finset.sum_filter];exact sum_congr rfl fun t _=>by simp [hue]
          · simp [hue]
     _=∑ t:p76 K,∑ e:p75 K,
          (if u∈e.1/\e.1⊆t.1 then (if t∈A then (1:ZMod 2) else 0) else 0):=Finset.sum_comm
     _=∑ t:p76 K,(if t∈A then (1:ZMod 2) else 0) *((FU.filter (fun e:p75 K=>u∈e.1/\e.1⊆t.1)).card:ZMod 2):=by refine sum_congr rfl fun t _=>?_;rw [←Finset.sum_filter,sum_const,nsmul_eq_mul,mul_comm]
   rw [hstep1];refine Finset.sum_eq_zero fun t _=>?_
   by_cases hut:u∈t.1
   · have hcard2:(FU.filter (fun e:p75 K=>u∈e.1/\e.1⊆t.1)).card=2:=by
      have htu : (t.1.erase u).card=2:=by rw [card_erase_of_mem hut,t.2.2]
      calc (FU.filter (fun e:p75 K=>u∈e.1/\e.1⊆t.1)).card
            =(t.1.erase u).card:=by
             refine card_bij (fun e he=>by
              have h1:=(mem_filter.mp he).2
              have hd1 : (e.1.erase u).card=1:=by rw [card_erase_of_mem h1.1,e.2.2]
              exact (card_eq_one.mp hd1).choose) ?_ ?_ ?_
             · intro e he;have h1:=(mem_filter.mp he).2
               have hd1 : (e.1.erase u).card=1:=by rw [card_erase_of_mem h1.1,e.2.2]
               set c:=(card_eq_one.mp hd1).choose;have hspec:e.1.erase u={c}:=(card_eq_one.mp hd1).choose_spec
               have hm : c∈e.1.erase u:=by rw [hspec];simp
               exact mem_erase.mpr ⟨(mem_erase.mp hm).1,h1.2 (mem_erase.mp hm).2⟩
             · intro e₁ he₁ e₂ he₂ heq;have h1:=(mem_filter.mp he₁).2;have h2:=(mem_filter.mp he₂).2
               have hd₁ : (e₁.1.erase u).card=1:=by rw [card_erase_of_mem h1.1,e₁.2.2]
               have hd₂ : (e₂.1.erase u).card=1:=by rw [card_erase_of_mem h2.1,e₂.2.2]
               have her:e₁.1.erase u=e₂.1.erase u:=by rw [(card_eq_one.mp hd₁).choose_spec,(card_eq_one.mp hd₂).choose_spec,heq]
               apply Subtype.ext;rw [←insert_erase h1.1,←insert_erase h2.1,her]
             · intro w hw;have hwu:=(mem_erase.mp hw).1;have hwt:=(mem_erase.mp hw).2
               let e:p75 K:=⟨{u,w},hK.2.1 t.1 t.2.1 _ (fun z hz=>by
                simp only [Finset.mem_insert,Finset.mem_singleton] at hz;rcases hz with rfl | rfl <;> assumption),
                card_pair hwu.symm⟩
               refine ⟨e,mem_filter.mpr ⟨Finset.mem_univ _,by simp [e],fun z hz=>by
                simp only [e,Finset.mem_insert,Finset.mem_singleton] at hz;rcases hz with rfl | rfl <;> assumption⟩,?_⟩
               have hd1 : (e.1.erase u).card=1:=by rw [card_erase_of_mem (by simp [e]),e.2.2]
               have hwm : w∈e.1.erase u:=mem_erase.mpr ⟨hwu,by simp [e]⟩;rw [(card_eq_one.mp hd1).choose_spec,Finset.mem_singleton] at hwm;exact hwm.symm
       _=2:=htu
     rw [hcard2,show ((2 : ℕ) : ZMod 2)=0 by decide,mul_zero]
   · have hcard0:(FU.filter (fun e:p75 K=>u∈e.1/\e.1⊆t.1)).card=0:=by
      rw [card_eq_zero,Finset.filter_eq_empty_iff];intro e _ ⟨hu,hsub⟩;exact hut (hsub hu)
     rw [hcard0];simp
  rw [hsum_even] at hsum_odd;exact zero_ne_one hsum_odd
 set n:=Nat.card (p76 K)
 have hn_pos : 1 ≤ n:=by omega
 have hgrow_dual:∀ k:ℕ,1 ≤ k->k ≤ n ->∃ (A:Finset (p76 K)) (Tstar:Finset (p75 K)),A.card=k/\Tstar.card+1=k/\Disjoint Tstar T /\(∀ e∈Tstar,∀ t:p76 K,e.1⊆t.1->t∈A) /\(∀ S:Finset (p76 K),S.Nonempty->S ⊂ A ->∃ e∈Tstar,∃ t1∈S,∃ t2∈A \ S,e.1⊆t1.1/\e.1⊆t2.1) /\(∀ B:Finset (p75 K),B.Nonempty->B⊆Tstar ->∃ t:p76 K,(B.filter (fun e=>e.1⊆t.1)).card=1):=by
  intro k hk hkn
  induction k with
  | zero=>omega
  | succ k ih=>
   by_cases hk0:k=0
   · subst hk0
     obtain ⟨t0,_⟩:∃ t:p76 K,True:=by have : Nonempty (p76 K):=(Nat.card_pos_iff.mp (by omega : 0 < Nat.card (p76 K))).1;exact ⟨this.some,trivial⟩
     refine ⟨{t0},∅,by simp,by simp,Finset.disjoint_empty_left T,fun _ h=>by simp at h,
      fun S hSne hSsub=>by
       have hlt:=Finset.card_lt_card hSsub;have hpos:=card_pos.mpr hSne
       rw [Finset.card_singleton] at hlt;omega,
      fun B hB hsub=>by
       have:=Finset.subset_empty.mp hsub;subst this;exact (Finset.not_nonempty_empty hB).elim⟩
   · obtain ⟨A,Tstar,hAcard,hTscard,hdisj,hint,hconnA,hleafA⟩:=ih (by omega) (by omega);have hAne : A.Nonempty:=card_pos.mp (by omega)
     have hAnu:A≠FU:=fun h=>by
      have:=congrArg Finset.card h;rw [hAcard,card_univ,←card_eq_fintype_card] at this;omega
     obtain ⟨eNew,heNewT,t1,ht1A,t2,ht2NA,hsub1,hsub2⟩:=hcut_outside_T A hAne hAnu;have heNew_notTs:eNew∉Tstar:=fun h=>ht2NA (hint eNew h t2 hsub2);have ht12_ne:t1≠t2:=fun h=>ht2NA (h▸ht1A)
     have heNew_tris:∀ t:p76 K,eNew.1⊆t.1->t=t1\/t=t2:=fun t ht=>by
      have hpair:({t1,t2}:Finset (p76 K))⊆FU.filter (fun s:p76 K=>eNew.1⊆s.1):=by intro s hs;simp only [Finset.mem_insert,Finset.mem_singleton] at hs;rcases hs with rfl | rfl <;> exact mem_filter.mpr ⟨Finset.mem_univ _,by assumption⟩
      have heq:=Finset.eq_of_subset_of_card_le hpair (by rw [hedge2 eNew,card_pair ht12_ne]);have hm:t∈({t1,t2}:Finset (p76 K)):=heq▸mem_filter.mpr ⟨Finset.mem_univ _,ht⟩;simpa using hm
     refine ⟨insert t2 A,insert eNew Tstar,
      by rw [card_insert_of_notMem ht2NA,hAcard],
      by rw [card_insert_of_notMem heNew_notTs];omega,
      Finset.disjoint_insert_left.mpr ⟨heNewT,hdisj⟩,
      fun e he t ht=>?_,fun S hSne hSsub=>?_,fun B hB hBsub=>?_⟩
     · rcases Finset.mem_insert.mp he with rfl | heTs
       · rcases heNew_tris t ht with rfl | rfl
         · exact Finset.mem_insert_of_mem ht1A
         · exact Finset.mem_insert_self _ _
       · exact Finset.mem_insert_of_mem (hint e heTs t ht)
     · by_cases ht2S:t2∈S
       · by_cases hSsing:S={t2}
         · refine ⟨eNew,Finset.mem_insert_self _ _,t2,ht2S,t1,Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem ht1A,by rw [hSsing];simp [ht12_ne]⟩,hsub2,hsub1⟩
         · let S':=S.erase t2
           have hS'ne:S'.Nonempty:=by by_contra h0;have h0':S.erase t2=∅:=Finset.not_nonempty_iff_eq_empty.mp h0;exact hSsing (by rw [←insert_erase ht2S,h0'];simp)
           have hS'sub:S' ⊂ A:=by
            refine Finset.ssubset_iff_subset_ne.mpr ⟨fun s hs=>?_,fun heq=>?_⟩
            · have hs1:=hSsub.1 (mem_erase.mp hs).2;rcases Finset.mem_insert.mp hs1 with rfl | hA
              · exact ((mem_erase.mp hs).1 rfl).elim
              · exact hA
            · dsimp [S'] at heq;exact hSsub.2 (by rw [←insert_erase ht2S,heq])
           obtain ⟨e,heTs,s₁,hs₁,s₂,hs₂,h1,h2⟩:=hconnA S' hS'ne hS'sub;refine ⟨e,Finset.mem_insert_of_mem heTs,s₁,(mem_erase.mp hs₁).2,s₂,?_,h1,h2⟩;have hs2A:=(Finset.mem_sdiff.mp hs₂).1;have hs2NS':=(Finset.mem_sdiff.mp hs₂).2;refine Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem hs2A,fun hs2S=>hs2NS' ?_⟩;exact mem_erase.mpr ⟨fun h=>ht2NA (h▸hs2A),hs2S⟩
       · have hSA:S⊆A:=fun s hs=>by
          rcases Finset.mem_insert.mp (hSsub.1 hs) with rfl | hA
          · exact (ht2S hs).elim
          · exact hA
         by_cases hSeqA:S=A
         · refine ⟨eNew,Finset.mem_insert_self _ _,t1,hSeqA▸ht1A,t2,Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _,ht2S⟩,hsub1,hsub2⟩
         · obtain ⟨e,heTs,s₁,hs₁,s₂,hs₂,h1,h2⟩:=hconnA S hSne (Finset.ssubset_iff_subset_ne.mpr ⟨hSA,hSeqA⟩);exact ⟨e,Finset.mem_insert_of_mem heTs,s₁,hs₁,s₂,Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_sdiff.mp hs₂).1,(Finset.mem_sdiff.mp hs₂).2⟩,h1,h2⟩
     · by_cases heB:eNew∈B
       · refine ⟨t2,?_⟩
         have hfilt:B.filter (fun e=>e.1⊆t2.1)={eNew}:=by
          ext e;simp only [mem_filter,Finset.mem_singleton];constructor
          · rintro ⟨heBm,hsub⟩
            rcases Finset.mem_insert.mp (hBsub heBm) with rfl | heTs
            · rfl
            · exact (ht2NA (hint e heTs t2 hsub)).elim
          · rintro rfl;exact ⟨heB,hsub2⟩
         rw [hfilt,Finset.card_singleton]
       · exact hleafA B hB fun e he=>by
          rcases Finset.mem_insert.mp (hBsub he) with rfl | heTs
          · exact (heB he).elim
          · exact heTs
 obtain ⟨A,Tstar,hAcard,hTscard,hdisj,_,hconnA,hleafA⟩:=hgrow_dual n hn_pos le_rfl;have hAuniv : A=FU:=Finset.eq_univ_of_card A (by rw [hAcard,←card_eq_fintype_card])
 have hsum_card:Tstar.card+T.card ≤ Nat.card (p75 K):=by rw [←Finset.card_union_of_disjoint hdisj,card_eq_fintype_card];exact Finset.card_le_univ _
 refine ⟨Tstar,hTscard,fun S hSne hSnu=>?_,hleafA,by omega⟩
 obtain ⟨e,heTs,t1,ht₁,t2,ht₂,h1,h2⟩:=hconnA S hSne
  (Finset.ssubset_iff_subset_ne.mpr ⟨by rw [hAuniv];exact Finset.subset_univ _,by rw [hAuniv];exact hSnu⟩)
 exact ⟨e,heTs,t1,ht₁,t2,(Finset.mem_sdiff.mp ht₂).2,h1,h2⟩
private lemma p143 {v v₀:ℕ} {K:Faces v} (hK:SC K)
 (hv:0 < v) (hconn:∀ a b:Fin v,p70 K a b)
 (hZ2:∀ u:Fin v,Nat.card (p3 (RK K) (p44 hK u)) ≤ 2 ^ (v₀*v₀)) :
 Nat.card (p75 K)+2 ≤ Nat.card (p76 K)+v+(v₀*v₀+1):=by
 let u0:Fin v:=⟨0,hv⟩;have hge:=p94 hK u0 (hconn u0)
 have hpow:2 ^ Nat.card (p75 K) ≤ 2 ^ (Nat.card (p76 K)+(v - 1)+v₀*v₀):=by
  calc 2 ^ Nat.card (p75 K)
        ≤ 2 ^ (Nat.card (p76 K)+(v - 1))*Nat.card (p3 (RK K) (p44 hK u0)):=hge
   _ ≤ 2 ^ (Nat.card (p76 K)+(v - 1))*2 ^ (v₀*v₀):=mul_le_mul_left _ (hZ2 u0)
   _=2 ^ (Nat.card (p76 K)+(v - 1)+v₀*v₀):=(pow_add 2 _ _).symm
 have hle:Nat.card (p75 K) ≤ Nat.card (p76 K)+(v - 1)+v₀*v₀:=(Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow;omega
end ComponentsAndD1AndEuler
section DualTreeAndReconstruction
local instance instFintypeSimpEdge4 {v:ℕ} (K:Faces v):Fintype (p75 K):=Fintype.ofFinite _
local instance instFintypeSimpTri4 {v:ℕ} (K:Faces v):Fintype (p76 K):=Fintype.ofFinite _
private inductive p144:Type
 | leaf:p144
 | node:p144->p144->p144
deriving DecidableEq
private def p144.size:p144->ℕ
 | .leaf=>0
 | .node l r=>1+l.size+r.size
private def p144.encode:p144->List Bool
 | .leaf=>[false]
 | .node l r=>true :: (l.encode ++ r.encode)
private lemma p144.m8 (tr:p144):tr.encode.length=2*tr.size+1:=by
 induction tr with
 | leaf=>rfl
 | node l r ihl ihr=>simp [encode,size,ihl,ihr];omega
private lemma p144.m9:∀ (tr1 tr2:p144) (s₁ s₂:List Bool),tr1.encode ++ s₁=tr2.encode ++ s₂->tr1=tr2/\s₁=s₂
 | .leaf,.leaf,s₁,s₂,h=>by simpa [encode] using h
 | .leaf,.node _ _,_,_,h=>by simp [encode] at h
 | .node _ _,.leaf,_,_,h=>by simp [encode] at h
 | .node l1 r₁,.node l2 r₂,s₁,s₂,h=>
  by
  simp only [encode,List.cons_append,List.cons.injEq,true_and,append_assoc] at h;have ⟨hl,hrest⟩:=m9 l1 l2 (r₁.encode ++ s₁) (r₂.encode ++ s₂) h;have ⟨hr,hs⟩:=m9 r₁ r₂ s₁ s₂ hrest;exact ⟨by rw [hl,hr],hs⟩
private lemma p144.m10:Function.Injective p144.encode:=fun t1 t2 h=>(p144.m9 t1 t2 [] [] (by simpa using h)).1
private lemma p144.m11 (n:ℕ) :
 Finite {tr:p144 // tr.size=n}/\Nat.card {tr:p144 // tr.size=n} ≤ 2 ^ (2*n+1):=by
 let f:{tr:p144 // tr.size=n}->(Fin (2*n+1)->Bool):=fun ⟨tr,htr⟩ i=>tr.encode.get ⟨i.1,by rw [tr.m8,htr];exact i.2⟩
 have hfinj:Function.Injective f:=by
  rintro ⟨t1,ht₁⟩ ⟨t2,ht₂⟩ h
  apply Subtype.ext;apply p144.m10;apply ext_getElem (by rw [t1.m8,t2.m8,ht₁,ht₂]);intro i hi₁ hi₂
  have hi : i < 2*n+1:=by rw [t1.m8,ht₁] at hi₁;exact hi₁
  have hfun:=congrFun h ⟨i,hi⟩;simpa [f] using hfun
 have hfin:Finite {tr:p144 // tr.size=n}:=Finite.of_injective f hfinj;refine ⟨hfin,?_⟩
 calc Nat.card {tr:p144 // tr.size=n}
       ≤ Nat.card (Fin (2*n+1)->Bool):=card_le_card_of_injective f hfinj
  _=2 ^ (2*n+1):=by simp [card_eq_fintype_card]
private def p145 (c : Fin 3) : Fin 3:=⟨(c.1+1) % 3,mod_lt _ (by norm_num)⟩
private lemma p146 (h2:2 < 3) (h0:0 < 3):p145 ⟨2,h2⟩=⟨0,h0⟩:=Fin.ext (by dsimp [p145])
private def p144.m12:p144->ℕ->ℕ->Fin 3->List (ℕ×Fin 3)
 | .leaf,_,parentIdx,parentSide=>[(parentIdx,parentSide)]
 | .node l r,off,_,_=>
  l.m12 (off+1) off ⟨1,by omega⟩ ++
  r.m12 (off+1+l.size) off ⟨2,by omega⟩
private lemma p144.m13 (tr:p144) (off p:ℕ) (s:Fin 3) :
 (tr.m12 off p s).length=tr.size+1:=by
 induction tr generalizing off p s with
 | leaf=>rfl
 | node l r ihl ihr=>simp [m12,size,ihl,ihr];omega
private lemma p144.m14 (tr:p144) (off p n:ℕ) (s:Fin 3)
 (hp:p < n) (hoff:off+tr.size ≤ n) :
 ∀ x∈tr.m12 off p s,x.1 < n:=by
 induction tr generalizing off p s with
 | leaf=>intro x hx;simp [m12] at hx;rw [hx];exact hp
 | node l r ihl ihr=>
  intro x hx;simp only [m12,mem_append] at hx;have hsz:(p144.node l r).size=1+l.size+r.size:=rfl;rcases hx with hl | hr
  · exact ihl (off+1) off ⟨1,by omega⟩ (by simp [size] at hoff;omega)
     (by simp [size] at hoff;omega) x hl
  · exact ihr (off+1+l.size) off ⟨2,by omega⟩ (by simp [size] at hoff;omega)
     (by simp [size] at hoff;omega) x hr
private lemma p144.m15 (tr:p144) (off p δ:ℕ) (s:Fin 3) :
 tr.m12 (off+δ) (p+δ) s=(tr.m12 off p s).map (fun x=>(x.1+δ,x.2)):=by
 induction tr generalizing off p s with
 | leaf=>rfl
 | node l r ihl ihr=>simp only [m12,List.map_append];rw [show off+δ+1=(off+1)+δ by omega,ihl (off+1) off ⟨1,by omega⟩,show off+1+δ+l.size=(off+1+l.size)+δ by omega,ihr (off+1+l.size) off ⟨2,by omega⟩]
private def p144.leftBd (l:p144):List (ℕ×Fin 3):=l.m12 1 0 ⟨1,by omega⟩
private def p144.m16 (l r:p144):List (ℕ×Fin 3):=r.m12 (1+l.size) 0 ⟨2,by omega⟩
private def p144.bdSides (l r:p144):List (ℕ×Fin 3):=l.leftBd ++ l.m16 r
private lemma p144.m17 (l:p144):l.leftBd.length=l.size+1:=l.m13 1 0 ⟨1,by omega⟩
private lemma p144.m18 (l r:p144):(l.m16 r).length=r.size+1:=r.m13 (1+l.size) 0 ⟨2,by omega⟩
private lemma p144.m19 (l r:p144) :
 (p144.bdSides l r).length=2+l.size+r.size:=by
 simp [bdSides,m17,m18];omega
private lemma p144.m20 (l r:p144) (off p:ℕ) (s:Fin 3) :
 (p144.node l r).m12 off p s =(p144.bdSides l r).map (fun x=>(x.1+off,x.2)):=by
 simp only [bdSides,leftBd,m16,m12,List.map_append];have h1:=l.m15 1 0 off ⟨1,by omega⟩;have h2:=r.m15 (1+l.size) 0 off ⟨2,by omega⟩;rw [zero_add] at h1 h2;rw [show off+1=1+off by omega,show 1+off+l.size=1+l.size+off by omega,h1,h2]
private def p144.m21:p144->List (ℕ×Fin 3)
 | .leaf=>[]
 | .node l r=>(0,⟨0,by omega⟩) :: p144.bdSides l r
private lemma p144.m22 {tr:p144} (hpos:1 ≤ tr.size) :
 tr.m21.length=tr.size+2:=by
 cases tr with
 | leaf=>simp [size] at hpos
 | node l r=>simp [m21,size,m19];omega
private lemma p144.m23 {tr:p144} :
 ∀ x∈tr.m21,x.1 < tr.size:=by
 cases tr with
 | leaf=>intro x hx;simp [m21] at hx
 | node l r=>
  intro x hx;simp only [m21,bdSides,leftBd,m16,List.mem_cons,mem_append] at hx;rcases hx with rfl | hl | hr
  · simp [size]
  · exact l.m14 1 0 (1+l.size+r.size) ⟨1,by omega⟩ (by omega) (by omega) x hl
  · exact r.m14 (1+l.size) 0 (1+l.size+r.size) ⟨2,by omega⟩ (by omega) (by omega) x hr
private def p144.m24:p144->ℕ->ℕ->Fin 3->List ((ℕ×Fin 3)×(ℕ×Fin 3))
 | .leaf,_,_,_=>[]
 | .node l r,off,parentIdx,parentSide=>
  ((parentIdx,parentSide),(off,⟨1,by omega⟩)) ::
  ((parentIdx,p145 parentSide),(off,⟨0,by omega⟩)) ::
  (l.m24 (off+1) off ⟨1,by omega⟩ ++r.m24 (off+1+l.size) off ⟨2,by omega⟩)
private def p144.m25:p144->List ((ℕ×Fin 3)×(ℕ×Fin 3))
 | .leaf=>[]
 | .node l r=>l.m24 1 0 ⟨1,by omega⟩ ++ r.m24 (1+l.size) 0 ⟨2,by omega⟩
private lemma p144.m26 (tr:p144) (off p δ:ℕ) (s:Fin 3) :
 tr.m24 (off+δ) (p+δ) s =(tr.m24 off p s).map (fun x=>((x.1.1+δ,x.1.2),(x.2.1+δ,x.2.2))):=by
 induction tr generalizing off p s with
 | leaf=>rfl
 | node l r ihl ihr=>simp only [m24,map_cons,List.map_append];rw [show off+δ+1=(off+1)+δ by omega,ihl (off+1) off ⟨1,by omega⟩,show off+1+δ+l.size=(off+1+l.size)+δ by omega,ihr (off+1+l.size) off ⟨2,by omega⟩]
private lemma p144.m27 (l r:p144) (off p:ℕ) (s:Fin 3) :
 (p144.node l r).m24 off p s =((p,s),(off,⟨1,by omega⟩)) ::
  ((p,p145 s),(off,⟨0,by omega⟩)) ::
  (p144.node l r).m25.map (fun x=>((x.1.1+off,x.1.2),(x.2.1+off,x.2.2))):=by
 simp only [m24,m25,List.map_append];have h1:=l.m26 1 0 off ⟨1,by omega⟩;have h2:=r.m26 (1+l.size) 0 off ⟨2,by omega⟩;rw [zero_add] at h1 h2;rw [show off+1=1+off by omega,show 1+off+l.size=1+l.size+off by omega,h1,h2]
private lemma p144.m28 (tr:p144) (off p n:ℕ) (s:Fin 3)
 (hp:p < n) (hoff:off+tr.size ≤ n) :
 ∀ x∈tr.m24 off p s,x.1.1 < n/\x.2.1 < n:=by
 induction tr generalizing off p s with
 | leaf=>intro x hx;simp [m24] at hx
 | node l r ihl ihr=>
  intro x hx;simp only [m24,List.mem_cons,mem_append] at hx;have hsz:(p144.node l r).size=1+l.size+r.size:=rfl;rcases hx with rfl | rfl | hl | hr
  · exact ⟨hp,by dsimp only;omega⟩
  · exact ⟨hp,by dsimp only;omega⟩
  · exact ihl (off+1) off ⟨1,by omega⟩ (by omega) (by omega) x hl
  · exact ihr (off+1+l.size) off ⟨2,by omega⟩ (by omega) (by omega) x hr
private lemma p144.m29 (tr:p144) :
 ∀ x∈tr.m25,x.1.1 < tr.size/\x.2.1 < tr.size:=by
 cases tr with
 | leaf=>intro x hx;simp [m25] at hx
 | node l r=>
  intro x hx;simp only [m25,mem_append] at hx;rcases hx with hl | hr
  · exact l.m28 1 0 (1+l.size+r.size) ⟨1,by omega⟩ (by omega) (by omega) x hl
  · exact r.m28 (1+l.size) 0 (1+l.size+r.size) ⟨2,by omega⟩ (by omega) (by omega) x hr
private structure p147 (m v:ℕ) where
 vert:Fin (2*m)->Fin v
 π:Equiv.Perm (Fin (2*m))
 ori:Fin (2*m)->Bool
 π_inv:∀ i,π (π i)=i
 π_ne:∀ i,π i≠i
 ori_symm:∀ i,ori (π i)=ori i
 m31 : ∀ i : Fin (2*m),vert i≠vert ⟨(i.1+1) % (2*m),mod_lt _ (by have:=i.2;omega)⟩
 compat:∀ i:Fin (2*m),
  let i1 : Fin (2*m):=⟨(i.1+1) % (2*m),mod_lt _ (by have:=i.2;omega)⟩;let pi1 : Fin (2*m):=⟨((π i).1+1) % (2*m),mod_lt _ (by have:=i.2;omega)⟩
  if ori i=false then vert i=vert pi1/\vert i1=vert (π i)
  else vert i=vert (π i)/\vert i1=vert pi1
 simple:∀ i j:Fin (2*m),
  let i1 : Fin (2*m):=⟨(i.1+1) % (2*m),mod_lt _ (by have:=i.2;omega)⟩;let j1 : Fin (2*m):=⟨(j.1+1) % (2*m),mod_lt _ (by have:=j.2;omega)⟩
  ({vert i,vert i1}:FV v)={vert j,vert j1}->j=i\/j=π i
 surj:FSJ vert
private def p144.m30 {n m:ℕ} (tr:p144) (htr:tr.size=n) (h2m:2*m=n+2)
 (hpos:1 ≤ n) (j:Fin (2*m)):Fin n×Fin 3:=
 let pr:=tr.m21.get ⟨j.1,by rw [tr.m22 (htr▸hpos),htr,←h2m];exact j.2⟩
 ⟨⟨pr.1,htr▸tr.m23 pr (get_mem _ _)⟩,pr.2⟩
private def p148 {n m:ℕ} (tr:p144) (htr:tr.size=n) (h2m:2*m=n+2)
 (hpos:1 ≤ n) (π:Equiv.Perm (Fin (2*m))) (ori:Fin (2*m)->Bool)
 (p q:Fin n×Fin 3):Prop:=
 (((p.1.1,p.2),(q.1.1,q.2))∈tr.m25) \/
 ∃ j:Fin (2*m),
  let b1:=tr.m30 htr h2m hpos j;let b2:=tr.m30 htr h2m hpos (π j)
  if ori j=false then
   (p=b1/\q=(b2.1,p145 b2.2))\/(p=(b1.1,p145 b1.2)/\q=b2)
  else
   (p=b1/\q=b2)\/(p=(b1.1,p145 b1.2)/\q=(b2.1,p145 b2.2))
private def p149 {n m:ℕ} (tr:p144) (htr:tr.size=n) (h2m:2*m=n+2)
 (hpos:1 ≤ n) (π:Equiv.Perm (Fin (2*m))) (ori:Fin (2*m)->Bool) :
 (Fin n×Fin 3)->(Fin n×Fin 3)->Prop:=
 EqvGen (p148 tr htr h2m hpos π ori)
private lemma p150 {v₁ v2 n m:ℕ}
 {K1:Faces v₁} {K2:Faces v2}
 (hpure1:∀ s:Finset (Fin v₁),s∈K1↔s=∅\/∃ t:p76 K1,s⊆t.1)
 (hpure2:∀ s:Finset (Fin v2),s∈K2↔s=∅\/∃ t:p76 K2,s⊆t.1)
 (tr:p144) (htr:tr.size=n) (h2m:2*m=n+2) (hpos:1 ≤ n)
 (π:Equiv.Perm (Fin (2*m))) (ori:Fin (2*m)->Bool)
 (φ₁:Fin n×Fin 3->Fin v₁) (φ₂:Fin n×Fin 3->Fin v2)
 (hsurj1:FSJ φ₁) (hsurj2:FSJ φ₂)
 (hrel1:∀ p q,p149 tr htr h2m hpos π ori p q↔φ₁ p=φ₁ q)
 (hrel2:∀ p q,p149 tr htr h2m hpos π ori p q↔φ₂ p=φ₂ q)
 (htris1:∀ t:p76 K1,∃ i:Fin n,t.1={φ₁ (i,⟨0,by omega⟩),φ₁ (i,⟨1,by omega⟩),φ₁ (i,⟨2,by omega⟩)})
 (htris2:∀ t:p76 K2,∃ i:Fin n,t.1={φ₂ (i,⟨0,by omega⟩),φ₂ (i,⟨1,by omega⟩),φ₂ (i,⟨2,by omega⟩)})
 (htri_mem1 : ∀ i : Fin n,({φ₁ (i,⟨0,by omega⟩),φ₁ (i,⟨1,by omega⟩),φ₁ (i,⟨2,by omega⟩)} : Finset (Fin v₁))∈K1 /\({φ₁ (i,⟨0,by omega⟩),φ₁ (i,⟨1,by omega⟩),φ₁ (i,⟨2,by omega⟩)} : Finset (Fin v₁)).card=3)
 (htri_mem2 : ∀ i : Fin n,({φ₂ (i,⟨0,by omega⟩),φ₂ (i,⟨1,by omega⟩),φ₂ (i,⟨2,by omega⟩)} : Finset (Fin v2))∈K2 /\({φ₂ (i,⟨0,by omega⟩),φ₂ (i,⟨1,by omega⟩),φ₂ (i,⟨2,by omega⟩)} : Finset (Fin v2)).card=3) :
 ∃ e:Fin v₁ ≃ Fin v2,∀ s:Finset (Fin v₁),s∈K1↔s.map e.toEmbedding∈K2:=by
 classical
 have hiff_eq:∀ p q,φ₁ p=φ₁ q↔φ₂ p=φ₂ q:=fun p q=>(hrel1 p q).symm.trans (hrel2 p q);let fwd:Fin v₁->Fin v2:=fun u=>φ₂ (hsurj1 u).choose;let bwd:Fin v2->Fin v₁:=fun w=>φ₁ (hsurj2 w).choose
 have hfwd_φ:∀ p,fwd (φ₁ p)=φ₂ p:=fun p=>by
  dsimp [fwd];exact (hiff_eq _ p).mp (hsurj1 (φ₁ p)).choose_spec
 have hbwd_φ:∀ p,bwd (φ₂ p)=φ₁ p:=fun p=>by
  dsimp [bwd];exact (hiff_eq _ p).mpr (hsurj2 (φ₂ p)).choose_spec
 let e:Fin v₁ ≃ Fin v2:={
  toFun:=fwd
  invFun:=bwd
  left_inv:=fun u=>by
   obtain ⟨p,rfl⟩:=hsurj1 u;rw [hfwd_φ,hbwd_φ]
  right_inv:=fun w=>by
   obtain ⟨p,rfl⟩:=hsurj2 w;rw [hbwd_φ,hfwd_φ]
 }
 have he_tri:∀ i:Fin n,({φ₁ (i,⟨0,by omega⟩),φ₁ (i,⟨1,by omega⟩),φ₁ (i,⟨2,by omega⟩)} : Finset (Fin v₁)).map e.toEmbedding =
  {φ₂ (i,⟨0,by omega⟩),φ₂ (i,⟨1,by omega⟩),φ₂ (i,⟨2,by omega⟩)}:=by
  intro i;ext w;simp only [Finset.mem_map,Equiv.coe_toEmbedding,Finset.mem_insert,Finset.mem_singleton];constructor
  · rintro ⟨u,rfl | rfl | rfl,rfl⟩
    · exact Or.inl (hfwd_φ _)
    · exact Or.inr (Or.inl (hfwd_φ _))
    · exact Or.inr (Or.inr (hfwd_φ _))
  · rintro (rfl | rfl | rfl)
    · exact ⟨φ₁ (i,⟨0,by omega⟩),Or.inl rfl,hfwd_φ _⟩
    · exact ⟨φ₁ (i,⟨1,by omega⟩),Or.inr (Or.inl rfl),hfwd_φ _⟩
    · exact ⟨φ₁ (i,⟨2,by omega⟩),Or.inr (Or.inr rfl),hfwd_φ _⟩
 refine ⟨e,fun s=>?_⟩;rw [hpure1 s,hpure2 (s.map e.toEmbedding)];constructor
 · rintro (rfl | ⟨t,hsub⟩)
   · left;simp
   · right;obtain ⟨i,hi⟩:=htris1 t;let t2:p76 K2:=⟨_,(htri_mem2 i).1,(htri_mem2 i).2⟩;refine ⟨t2,?_⟩;dsimp only [t2];rw [←he_tri i,←hi];exact Finset.map_subset_map.mpr hsub
 · rintro (h0 | ⟨t2,hsub⟩)
   · left;ext u;constructor
     · intro hu;have:e u∈(∅:Finset (Fin v2)):=h0▸Finset.mem_map.mpr ⟨u,hu,rfl⟩;simp at this
     · intro hu;simp at hu
   · right;obtain ⟨i,hi⟩:=htris2 t2;let t1:p76 K1:=⟨_,(htri_mem1 i).1,(htri_mem1 i).2⟩;refine ⟨t1,fun u hu=>?_⟩
     have hmem : e u∈({φ₁ (i,⟨0,by omega⟩),φ₁ (i,⟨1,by omega⟩),φ₁ (i,⟨2,by omega⟩)} : Finset (Fin v₁)).map e.toEmbedding:=by rw [he_tri i,←hi];exact hsub (Finset.mem_map.mpr ⟨u,hu,rfl⟩)
     obtain ⟨z,hz,hzu⟩:=Finset.mem_map.mp hmem;exact (e.injective hzu)▸hz
private lemma p151 {v:ℕ} {K:Faces v}
 (hedge2:∀ e:p75 K,(FU.filter (fun t:p76 K=>e.1⊆t.1)).card=2)
 (t:p76 K) (e:p75 K) (he:e.1⊆t.1) :
 ∃ t':p76 K,e.1⊆t'.1/\t'≠t/\∀ s:p76 K,e.1⊆s.1->s=t\/s=t':=by
 classical
 obtain ⟨t1,t2,hne,hpair⟩:=card_eq_two.mp (hedge2 e)
 have ht1_m : t1∈FU.filter (fun s : p76 K=>e.1⊆s.1):=by rw [hpair];simp
 have ht2_m : t2∈FU.filter (fun s : p76 K=>e.1⊆s.1):=by rw [hpair];simp
 have h1:=(mem_filter.mp ht1_m).2;have h2:=(mem_filter.mp ht2_m).2
 have hall:∀ s:p76 K,e.1⊆s.1->s=t1\/s=t2:=fun s hs=>by
  have:s∈({t1,t2}:Finset (p76 K)):=hpair▸mem_filter.mpr ⟨Finset.mem_univ _,hs⟩;simpa using this
 rcases hall t he with rfl | rfl
 · exact ⟨t2,h2,hne.symm,hall⟩
 · exact ⟨t1,h1,hne,fun s hs=>(hall s hs).symm⟩
private lemma p152 {v:ℕ} {K:Faces v} (t:p76 K) {a b:Fin v}
 (hab:a≠b) (ha:a∈t.1) (hb:b∈t.1) :
 ∃ c:Fin v,c≠a/\c≠b/\t.1={a,b,c}:=by
 classical
 have hsub:({a,b}:FV v)⊆t.1:=fun z hz=>by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz;rcases hz with rfl | rfl <;> assumption
 have hd1:(t.1 \ {a,b}).card=1:=by have:=card_sdiff_add_card_eq_card hsub;rw [t.2.2,card_pair hab] at this;omega
 obtain ⟨c,hc⟩:=card_eq_one.mp hd1
 have hcm : c∈t.1 \ {a,b}:=by rw [hc];simp
 have hcn : c≠a/\c≠b:=by have:=(Finset.mem_sdiff.mp hcm).2;simpa [not_or] using this
 refine ⟨c,hcn.1,hcn.2,?_⟩;ext z;constructor
 · intro hz
   by_cases hzab:z∈({a,b}:FV v)
   · simp only [Finset.mem_insert,Finset.mem_singleton] at hzab ⊢;tauto
   · have:z∈({c}:FV v):=hc▸Finset.mem_sdiff.mpr ⟨hz,hzab⟩;simp [Finset.mem_singleton.mp this]
 · intro hz;simp only [Finset.mem_insert,Finset.mem_singleton] at hz;rcases hz with rfl | rfl | rfl
   · exact ha
   · exact hb
   · exact (Finset.mem_sdiff.mp hcm).1
private def p153 {v:ℕ} {K:Faces v} (Tstar:Finset (p75 K)) (Rem:Finset (p76 K))
 (t1 t2:p76 K):Prop:=
 t1∈Rem/\t2∈Rem/\∃ e∈Tstar,e.1⊆t1.1/\e.1⊆t2.1
private def p154 {v:ℕ} {K:Faces v} (Tstar:Finset (p75 K)) (Rem:Finset (p76 K))
 (t:p76 K):Finset (p76 K):=by
 classical exact FU.filter (fun s=>ReflTransGen (p153 Tstar Rem) t s)
private lemma p155 {v:ℕ} {K:Faces v} {Tstar:Finset (p75 K)} {Rem:Finset (p76 K)}
 {t1 t2:p76 K} (h:p153 Tstar Rem t1 t2):p153 Tstar Rem t2 t1:=
 ⟨h.2.1,h.1,let ⟨e,he,s1,s2⟩:=h.2.2;⟨e,he,s2,s1⟩⟩
private lemma p156 {v:ℕ} {K:Faces v} {Tstar:Finset (p75 K)} {Rem:Finset (p76 K)}
 {t1 t2:p76 K} (h:ReflTransGen (p153 Tstar Rem) t1 t2) :
 ReflTransGen (p153 Tstar Rem) t2 t1:=by
 induction h with
 | refl=>exact ReflTransGen.refl
 | tail _ hadj ih=>exact (ReflTransGen.single (p155 hadj)).trans ih
private lemma p157 {v:ℕ} {K:Faces v} {Tstar:Finset (p75 K)}
 (hedge2:∀ e:p75 K,(FU.filter (fun t:p76 K=>e.1⊆t.1)).card=2)
 (hTs_leaf:∀ B:Finset (p75 K),B.Nonempty->B⊆Tstar ->∃ t:p76 K,(B.filter (fun e=>e.1⊆t.1)).card=1)
 (Rem:Finset (p76 K)) (t:p76 K)
 (e₁ e₂:p75 K) (h1:e₁∈Tstar) (h2:e₂∈Tstar) (hne12:e₁≠e₂)
 (hs1:e₁.1⊆t.1) (hs2:e₂.1⊆t.1) :
 let t1:=(p151 hedge2 t e₁ hs1).choose;let t2:=(p151 hedge2 t e₂ hs2).choose
 Disjoint (p154 Tstar (Rem.erase t) t1) (p154 Tstar (Rem.erase t) t2):=by
 classical
 set t1:=(p151 hedge2 t e₁ hs1).choose;set t2:=(p151 hedge2 t e₂ hs2).choose;have hopp_sub1:e₁.1⊆t1.1:=(p151 hedge2 t e₁ hs1).choose_spec.1;have hopp_ne1:t1≠t:=(p151 hedge2 t e₁ hs1).choose_spec.2.1;have hopp_all1:=(p151 hedge2 t e₁ hs1).choose_spec.2.2;have hopp_sub2:e₂.1⊆t2.1:=(p151 hedge2 t e₂ hs2).choose_spec.1;have hopp_all2:=(p151 hedge2 t e₂ hs2).choose_spec.2.2;rw [Finset.disjoint_left];intro s hs_in1 hs_in2
 have hr1:ReflTransGen (p153 Tstar (Rem.erase t)) t1 s:=by simpa [p154] using hs_in1
 have hr2:ReflTransGen (p153 Tstar (Rem.erase t)) t2 s:=by simpa [p154] using hs_in2
 have hreach12:ReflTransGen (p153 Tstar (Rem.erase t)) t1 t2:=hr1.trans (p156 hr2)
 have hex_walk:∃ r:ℕ,∃ ps:ℕ->p76 K,ps 0=t1/\ps r=t2/\∀ i < r,p153 Tstar (Rem.erase t) (ps i) (ps (i+1)):=by
  have hgen:∀ x:p76 K,ReflTransGen (p153 Tstar (Rem.erase t)) t1 x ->∃ r:ℕ,∃ ps:ℕ->p76 K,ps 0=t1/\ps r=x/\∀ i < r,p153 Tstar (Rem.erase t) (ps i) (ps (i+1)):=by
   intro x hx
   induction hx with
   | refl=>exact ⟨0,fun _=>t1,rfl,rfl,fun i hi=>by omega⟩
   | @tail y z _ hadj ih=>
    obtain ⟨r,ps,hp0,hpr,hps⟩:=ih;refine ⟨r+1,fun i=>if i ≤ r then ps i else z,by simp [hp0],by simp,fun i hi=>?_⟩
    by_cases hir:i+1 ≤ r
    · have hi0 : i ≤ r:=by omega
      simp only [if_pos hi0,if_pos hir];exact hps i (by omega)
    · have heq : i=r:=by omega
      rw [heq];simp [hpr,hadj]
  exact hgen t2 hreach12
 set r:=Nat.find hex_walk;obtain ⟨ps,hp0,hpr,hps⟩:=Nat.find_spec hex_walk
 have hps_inj:∀ i ≤ r,∀ j ≤ r,ps i=ps j->i=j:=by
  intro i hi j hj heq;by_contra hne
  have hcut:∀ a b:ℕ,a < b->b ≤ r->ps a=ps b->False:=by
   intro a b hab hbr heqab
   have hshorter:∃ ps':ℕ->p76 K,ps' 0=t1/\ps' (r - (b - a))=t2 /\∀ k < r - (b - a),p153 Tstar (Rem.erase t) (ps' k) (ps' (k+1)):=by
    refine ⟨fun k=>if k ≤ a then ps k else ps (k+(b - a)),by simp [hp0],?_,fun k hk=>?_⟩
    · dsimp only
      by_cases hra:r - (b - a) ≤ a
      · have hb : b=r:=by omega
        have h1 : r - (b - a)=a:=by omega
        rw [if_pos hra,h1,heqab,hb,hpr]
      · have h1 : r - (b - a)+(b - a)=r:=by omega
        rw [if_neg hra,h1,hpr]
    · dsimp only
      by_cases hk1:k+1 ≤ a
      · have hk0 : k ≤ a:=by omega
        simp only [if_pos hk0,if_pos hk1];exact hps k (by omega)
      · by_cases hk0:k ≤ a
        · have hka : k=a:=by omega
          have h1 : a+1+(b - a)=b+1:=by omega
          rw [hka,if_pos le_rfl,if_neg (by omega),heqab,h1];exact hps b (by omega)
        · have h1 : k+1+(b - a)=(k+(b - a))+1:=by omega
          rw [if_neg hk0,if_neg hk1,h1];exact hps (k+(b - a)) (by omega)
   exact Nat.find_min hex_walk (by omega : r - (b - a) < r) hshorter
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact hcut i j hlt hj heq
  · exact hcut j i hlt hi heq.symm
 have ht12_ne:t1≠t2:=by
  intro heq;have hsub_u:e₁.1∪e₂.1⊆t.1:=Finset.union_subset hs1 hs2;have hsub_t1:e₁.1∪e₂.1⊆t1.1:=Finset.union_subset hopp_sub1 (heq▸hopp_sub2)
  have hcard_ge3:3 ≤ (e₁.1∪e₂.1).card:=by
   have hlt:e₁.1 ⊂ e₁.1∪e₂.1:=Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left,fun h=>
    hne12 (Subtype.ext (Finset.eq_of_subset_of_card_le (Finset.subset_union_right.trans h.symm.subset)
     (by rw [e₁.2.2,e₂.2.2])).symm)⟩
   have:=Finset.card_lt_card hlt;rw [e₁.2.2] at this;omega
  have h1u : e₁.1∪e₂.1=t.1:=Finset.eq_of_subset_of_card_le hsub_u (by rw [t.2.2];exact hcard_ge3);have h2u : e₁.1∪e₂.1=t1.1:=Finset.eq_of_subset_of_card_le hsub_t1 (by rw [t1.2.2];exact hcard_ge3);exact hopp_ne1 (Subtype.ext (h2u.symm.trans h1u))
 have hr_pos:1 ≤ r:=by
  by_contra h0;have hr0 : r=0:=by omega
  exact ht12_ne (hp0.symm.trans (hr0▸hpr))
 let fEdge (i:Fin r):p75 K:=(hps i.1 i.2).2.2.choose;have hf_Ts:∀ i:Fin r,fEdge i∈Tstar:=fun i=>(hps i.1 i.2).2.2.choose_spec.1;have hf_sub1:∀ i:Fin r,(fEdge i).1⊆(ps i.1).1:=fun i=>(hps i.1 i.2).2.2.choose_spec.2.1;have hf_sub2:∀ i:Fin r,(fEdge i).1⊆(ps (i.1+1)).1:=fun i=>(hps i.1 i.2).2.2.choose_spec.2.2
 have hps_ne_t:∀ k ≤ r,ps k≠t:=fun k hk=>by
  by_cases hkr:k < r
  · exact (mem_erase.mp (hps k hkr).1).1
  · have hkeq : k=r:=by omega
    rw [hkeq];have h:=(mem_erase.mp (hps (r - 1) (by omega)).2.1).1;rwa [show r - 1+1=r by omega] at h
 have hf_all:∀ (i:Fin r) (u:p76 K),(fEdge i).1⊆u.1->u=ps i.1\/u=ps (i.1+1):=by
  intro i u hu
  have hne_adj : ps i.1≠ps (i.1+1):=fun h=>by have:=hps_inj i.1 (by omega) (i.1+1) (by omega) h;omega
  have hall:=(p151 hedge2 (ps i.1) (fEdge i) (hf_sub1 i)).choose_spec.2.2;rcases hall (ps (i.1+1)) (hf_sub2 i) with h | h
  · exact (hne_adj h.symm).elim
  · rcases hall u hu with h' | h'
    · exact Or.inl h'
    · exact Or.inr (h'.trans h.symm)
 have hf_ne_e1:∀ i:Fin r,fEdge i≠e₁:=fun i heq=>by
  rcases hf_all i t (heq▸hs1) with h | h
  · exact hps_ne_t i.1 (by omega) h.symm
  · exact hps_ne_t (i.1+1) (by omega) h.symm
 have hf_ne_e2:∀ i:Fin r,fEdge i≠e₂:=fun i heq=>by
  rcases hf_all i t (heq▸hs2) with h | h
  · exact hps_ne_t i.1 (by omega) h.symm
  · exact hps_ne_t (i.1+1) (by omega) h.symm
 have hf_ne_next:∀ (i:Fin r) (hi:i.1+1 < r),fEdge i≠fEdge ⟨i.1+1,hi⟩:=fun i hi heq=>by
  rcases hf_all i (ps (i.1+2)) (heq▸hf_sub2 ⟨i.1+1,hi⟩) with h | h
  · have:=hps_inj i.1 (by omega) (i.1+2) (by omega) h.symm;omega
  · have:=hps_inj (i.1+1) (by omega) (i.1+2) (by omega) h.symm;omega
 let B:Finset (p75 K):=insert e₁ (insert e₂ (FU.image fEdge));have hB_ne:B.Nonempty:=⟨e₁,Finset.mem_insert_self _ _⟩
 have hB_sub:B⊆Tstar:=fun e he=>by
  simp only [B,Finset.mem_insert,Finset.mem_image,Finset.mem_univ,true_and] at he;rcases he with rfl | rfl | ⟨i,rfl⟩
  · exact h1
  · exact h2
  · exact hf_Ts i
 obtain ⟨u_tri,hu1⟩:=hTs_leaf B hB_ne hB_sub;obtain ⟨e_only,he_only⟩:=card_pos.mp (by omega : 0 < (B.filter (fun e=>e.1⊆u_tri.1)).card);have heB:=(mem_filter.mp he_only).1;have he_sub:=(mem_filter.mp he_only).2
 have hge2:∀ (x y:p75 K),x∈B->y∈B->x≠y->x.1⊆u_tri.1->y.1⊆u_tri.1->False:=
  fun x y hx hy hxy hsx hsy=>by
   have hsub:({x,y}:Finset (p75 K))⊆B.filter (fun e=>e.1⊆u_tri.1):=fun e he=>by
    simp only [Finset.mem_insert,Finset.mem_singleton] at he;rcases he with rfl | rfl <;> exact mem_filter.mpr ⟨by assumption,by assumption⟩
   have hle:=Finset.card_le_card hsub;rw [card_pair hxy,hu1] at hle;omega
 have he1B:e₁∈B:=Finset.mem_insert_self _ _;have he2B:e₂∈B:=Finset.mem_insert_of_mem (Finset.mem_insert_self _ _);have hfB:∀ i:Fin r,fEdge i∈B:=fun i=>Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩));simp only [B,Finset.mem_insert,Finset.mem_image,Finset.mem_univ,true_and] at heB;rcases heB with he1 | he2 | ⟨i,hfi⟩
 · rw [he1] at he_sub;rcases hopp_all1 u_tri he_sub with rfl | rfl
   · exact hge2 e₁ e₂ he1B he2B hne12 hs1 hs2
   · let i0:Fin r:=⟨0,hr_pos⟩
     have hsub_0:(fEdge i0).1⊆t1.1:=by have:=hf_sub1 i0;rwa [show i0.1=0 from rfl,hp0] at this
     exact hge2 e₁ (fEdge i0) he1B (hfB i0) (hf_ne_e1 i0).symm hopp_sub1 hsub_0
 · rw [he2] at he_sub;rcases hopp_all2 u_tri he_sub with rfl | rfl
   · exact hge2 e₁ e₂ he1B he2B hne12 hs1 hs2
   · let il : Fin r:=⟨r - 1,by omega⟩
     have hsub_last:(fEdge il).1⊆t2.1:=by have:=hf_sub2 il;rwa [show il.1+1=r by dsimp [il];omega,hpr] at this
     exact hge2 e₂ (fEdge il) he2B (hfB il) (hf_ne_e2 il).symm hopp_sub2 hsub_last
 · rw [←hfi] at he_sub;rcases hf_all i u_tri he_sub with rfl | rfl
   · by_cases hi0:i.1=0
     · exact hge2 e₁ (fEdge i) he1B (hfB i) (hf_ne_e1 i).symm (by rw [hi0,hp0];exact hopp_sub1) (hf_sub1 i)
     · let ip : Fin r:=⟨i.1 - 1,by omega⟩
       have hsub_p:(fEdge ip).1⊆(ps i.1).1:=by have:=hf_sub2 ip;rwa [show ip.1+1=i.1 by dsimp [ip];omega] at this
       have hne_ip:fEdge ip≠fEdge i:=by have:=hf_ne_next ip (by dsimp [ip];omega);have heqi : (⟨ip.1+1,by dsimp [ip];omega⟩ : Fin r)=i:=Fin.ext (by dsimp [ip];omega);rwa [heqi] at this
       exact hge2 (fEdge ip) (fEdge i) (hfB ip) (hfB i) hne_ip hsub_p (hf_sub1 i)
   · by_cases hil:i.1+1=r
     · exact hge2 e₂ (fEdge i) he2B (hfB i) (hf_ne_e2 i).symm (by rw [hil,hpr];exact hopp_sub2) (hf_sub2 i)
     · let inxt : Fin r:=⟨i.1+1,by omega⟩;exact hge2 (fEdge i) (fEdge inxt) (hfB i) (hfB inxt) (hf_ne_next i (by omega)) (hf_sub2 i) (hf_sub1 inxt)
private structure p158 {v:ℕ} {K:Faces v} (Tstar:Finset (p75 K))
 (k:ℕ) (Rem:Finset (p76 K)) (t:p76 K) (a b:Fin v) where
 l:p144
 r:p144
 hsz:1+l.size+r.size=k
 nodeTri:ℕ->p76 K
 cv:ℕ->Fin 3->Fin v
 hnt0:nodeTri 0=t
 ha0 : cv 0 ⟨0,by omega⟩=a
 hb0 : cv 0 ⟨1,by omega⟩=b
 hmem:∀ i < k,nodeTri i∈Rem
 hsurj:∀ s∈Rem,∃ i < k,nodeTri i=s
 hinj:∀ i < k,∀ j < k,nodeTri i=nodeTri j->i=j
 htris : ∀ i < k,(nodeTri i).1={cv i ⟨0,by omega⟩,cv i ⟨1,by omega⟩,cv i ⟨2,by omega⟩} /\cv i ⟨0,by omega⟩≠cv i ⟨1,by omega⟩ /\cv i ⟨1,by omega⟩≠cv i ⟨2,by omega⟩ /\cv i ⟨2,by omega⟩≠cv i ⟨0,by omega⟩
 hglue_ok:∀ p q,(p,q)∈(p144.node l r).m25->cv p.1 p.2=cv q.1 q.2
 hglue_comp:∀ e∈Tstar,∀ i < k,∀ j < k,i≠j->e.1⊆(nodeTri i).1->e.1⊆(nodeTri j).1 ->∀ c₁ c₂:Fin 3,cv i c₁∈e.1->cv i c₁=cv j c₂ ->((i,c₁),(j,c₂))∈(p144.node l r).m25 \/((j,c₂),(i,c₁))∈(p144.node l r).m25
 hbd:∀ hne:0 < (p144.bdSides l r).length,
  let bd:=p144.bdSides l r
  cv (bd.get ⟨0,hne⟩).1 (bd.get ⟨0,hne⟩).2=b /\
  cv (bd.get ⟨bd.length - 1,by dsimp only [bd];omega⟩).1 (p145 (bd.get ⟨bd.length - 1,by dsimp only [bd];omega⟩).2)=a /\
  (∀ idx (hidx:idx+1 < bd.length),cv (bd.get ⟨idx,by omega⟩).1 (p145 (bd.get ⟨idx,by omega⟩).2) =cv (bd.get ⟨idx+1,hidx⟩).1 (bd.get ⟨idx+1,hidx⟩).2) /\
  (∀ idx (hidx:idx < bd.length),
   let p:=bd.get ⟨idx,hidx⟩
   p.1 < k/\p≠(0,⟨0,by omega⟩) /\
   ({cv p.1 p.2,cv p.1 (p145 p.2)}:FV v)∉Finset.image Subtype.val Tstar) /\
  (∀ i < k,∀ s : Fin 3,(i,s)≠(0,⟨0,by omega⟩) ->({cv i s,cv i (p145 s)}:FV v)∉Finset.image Subtype.val Tstar ->∃! idx:Fin bd.length,bd.get idx=(i,s))
private structure p159 {v:ℕ} {K:Faces v} (Tstar:Finset (p75 K))
 (e_edge:p75 K) (RemC:Finset (p76 K)) (tc:p76 K) (uc vc:Fin v) where
 T:p144
 nC:ℕ->p76 K
 cvC:ℕ->Fin 3->Fin v
 hsz:T.size=RemC.card
 hmem:∀ i < T.size,nC i∈RemC
 hsurj:∀ s∈RemC,∃ i < T.size,nC i=s
 hinj:∀ i < T.size,∀ j < T.size,nC i=nC j->i=j
 htris : ∀ i < T.size,(nC i).1={cvC i ⟨0,by omega⟩,cvC i ⟨1,by omega⟩,cvC i ⟨2,by omega⟩} /\cvC i ⟨0,by omega⟩≠cvC i ⟨1,by omega⟩ /\cvC i ⟨1,by omega⟩≠cvC i ⟨2,by omega⟩ /\cvC i ⟨2,by omega⟩≠cvC i ⟨0,by omega⟩
 hleaf:T=.leaf->e_edge∉Tstar
 hnode:∀ l1 r₁,T=.node l1 r₁->e_edge∈Tstar /\∃ D:p158 Tstar RemC.card RemC tc uc vc,D.l=l1/\D.r=r₁/\D.nodeTri=nC/\D.cv=cvC
private lemma p160 {v:ℕ} {K:Faces v} {Tstar:Finset (p75 K)}
 (hedge2:∀ e:p75 K,(FU.filter (fun t:p76 K=>e.1⊆t.1)).card=2)
 (hTs_leaf:∀ B:Finset (p75 K),B.Nonempty->B⊆Tstar ->∃ t:p76 K,(B.filter (fun e=>e.1⊆t.1)).card=1)
 {k:ℕ} {Rem:Finset (p76 K)} {t:p76 K} {a b:Fin v}
 (ha:a∈t.1) (hb:b∈t.1) (hcard:Rem.card=k) (htRem:t∈Rem)
 (hRem_closed:∀ e∈Tstar,∀ s∈Rem,∀ hs:e.1⊆s.1,e.1≠{a,b} ->(p151 hedge2 s e hs).choose∈Rem)
 (hBase_out:∀ e∈Tstar,∀ ht:e.1⊆t.1,e.1={a,b} ->(p151 hedge2 t e ht).choose∉Rem)
 (e:p75 K) (heTs:e∈Tstar) (he_sub:e.1⊆t.1) (he_nab:e.1≠{a,b})
 (u_ch v_ch:Fin v) (he_eq:e.1={u_ch,v_ch}) :
 let tc:=(p151 hedge2 t e he_sub).choose;let RC:=p154 Tstar (Rem.erase t) tc
 (RC.card < k)/\(tc∈RC) /\
 (u_ch∈tc.1)/\(v_ch∈tc.1) /\
 (∀ s∈RC,ReflTransGen (p153 Tstar RC) tc s) /\
 (∀ f∈Tstar,∀ s∈RC,∀ hs:f.1⊆s.1,f.1≠{u_ch,v_ch} ->(p151 hedge2 s f hs).choose∈RC) /\
 (∀ f∈Tstar,∀ htc:f.1⊆tc.1,f.1={u_ch,v_ch} ->(p151 hedge2 tc f htc).choose∉RC):=by
 classical
 intro tc RC;have htc_sub:e.1⊆tc.1:=(p151 hedge2 t e he_sub).choose_spec.1;have htc_ne:tc≠t:=(p151 hedge2 t e he_sub).choose_spec.2.1;have htc_Rem:tc∈Rem.erase t:=mem_erase.mpr ⟨htc_ne,hRem_closed e heTs t htRem he_sub he_nab⟩
 have htsComp_sub:∀ s0∈Rem.erase t,p154 Tstar (Rem.erase t) s0⊆Rem.erase t:=by
  intro s0 hs0 x hx
  have hreach : ReflTransGen (p153 Tstar (Rem.erase t)) s0 x:=by simpa [p154] using hx
  induction hreach with
  | refl=>exact hs0
  | tail _ hadj _=>exact hadj.2.1
 have hRC_sub:RC⊆Rem.erase t:=htsComp_sub tc htc_Rem
 have hRC_lt:RC.card < k:=by
  have hle:=Finset.card_le_card hRC_sub;rw [card_erase_of_mem htRem,hcard] at hle
  have hpos : 0 < k:=by rw [←hcard];exact card_pos.mpr ⟨t,htRem⟩
  omega
 have htc_RC:tc∈RC:=mem_filter.mpr ⟨Finset.mem_univ _,ReflTransGen.refl⟩;have hu_tc : u_ch∈tc.1:=htc_sub (by rw [he_eq];simp);have hv_tc : v_ch∈tc.1:=htc_sub (by rw [he_eq];simp)
 have hRC_conn:∀ s∈RC,ReflTransGen (p153 Tstar RC) tc s:=by
  intro s hs
  have hreach : ReflTransGen (p153 Tstar (Rem.erase t)) tc s:=by simpa [RC,p154] using hs
  induction hreach with
  | refl=>exact ReflTransGen.refl
  | @tail y z hty hadj ihy=>
   have hyRC : y∈RC:=by simpa [RC,p154] using hty
   have hzRC : z∈RC:=by simpa [RC,p154] using hty.tail hadj
   exact (ihy hyRC).tail ⟨hyRC,hzRC,hadj.2.2⟩
 have hRC_closed:∀ f∈Tstar,∀ s∈RC,∀ hs:f.1⊆s.1,f.1≠{u_ch,v_ch} ->(p151 hedge2 s f hs).choose∈RC:=by
  intro f hfTs s hsRC hs hfn;have hsRem:s∈Rem.erase t:=hRC_sub hsRC;set s':=(p151 hedge2 s f hs).choose;have hs'_sub:f.1⊆s'.1:=(p151 hedge2 s f hs).choose_spec.1
  have hfn_ab:f.1≠{a,b}:=by
   intro hab_f
   have hf_t : f.1⊆t.1:=by rw [hab_f];intro z hz;simp at hz;rcases hz with rfl | rfl <;> assumption
   rcases (p151 hedge2 t f hf_t).choose_spec.2.2 s hs with hst | hso
   · exact (mem_erase.mp hsRem).1 hst
   · exact hBase_out f hfTs hf_t hab_f (hso▸(mem_erase.mp hsRem).2)
  have hs'_Rem:s'∈Rem:=hRem_closed f hfTs s (mem_erase.mp hsRem).2 hs hfn_ab
  have hs'_net:s'≠t:=by
   intro hst;have hf_t:f.1⊆t.1:=hst▸hs'_sub;have hfe_ne : f≠e:=fun hfe=>hfn (by rw [hfe,he_eq]);have hdisj:=p157 hedge2 hTs_leaf Rem t e f heTs hfTs hfe_ne.symm he_sub hf_t
   have hs_in_f:s∈p154 Tstar (Rem.erase t) (p151 hedge2 t f hf_t).choose:=by
    rcases (p151 hedge2 t f hf_t).choose_spec.2.2 s hs with h | h
    · exact ((mem_erase.mp hsRem).1 h).elim
    · rw [h];exact mem_filter.mpr ⟨Finset.mem_univ _,ReflTransGen.refl⟩
   exact Finset.disjoint_left.mp hdisj hsRC hs_in_f
  have hs'_er:s'∈Rem.erase t:=mem_erase.mpr ⟨hs'_net,hs'_Rem⟩
  have hreach_s : ReflTransGen (p153 Tstar (Rem.erase t)) tc s:=by simpa [RC,p154] using hsRC
  exact mem_filter.mpr ⟨Finset.mem_univ _,hreach_s.tail ⟨hsRem,hs'_er,f,hfTs,hs,hs'_sub⟩⟩
 have hRC_out:∀ f∈Tstar,∀ htc:f.1⊆tc.1,f.1={u_ch,v_ch} ->(p151 hedge2 tc f htc).choose∉RC:=by
  intro f hfTs htc hf_eq;have hfe:f=e:=Subtype.ext (hf_eq.trans he_eq.symm)
  have hchoose_t:(p151 hedge2 tc f htc).choose=t:=by
   have hf_t:f.1⊆t.1:=hfe▸he_sub;rcases (p151 hedge2 tc f htc).choose_spec.2.2 t hf_t with h | h
   · exact (htc_ne h.symm).elim
   · exact h.symm
  rw [hchoose_t];intro htRC;exact (mem_erase.mp (hRC_sub htRC)).1 rfl
 exact ⟨hRC_lt,htc_RC,hu_tc,hv_tc,hRC_conn,hRC_closed,hRC_out⟩
private lemma p161 {v:ℕ} {K:Faces v} {Tstar:Finset (p75 K)}
 {e₁ e₂:p75 K} {Rem1 Rem2:Finset (p76 K)} {t1 t2:p76 K} {a b c:Fin v}
 (DL:p159 Tstar e₁ Rem1 t1 c b) (DR:p159 Tstar e₂ Rem2 t2 a c) :
 let cv:ℕ->Fin 3->Fin v:=fun i s=>
  if i=0 then (if s.1=0 then a else if s.1=1 then b else c)
  else if i ≤ DL.T.size then DL.cvC (i - 1) s
  else DR.cvC (i - 1 - DL.T.size) s
 ∀ p q,(p,q)∈(p144.node DL.T DR.T).m25->cv p.1 p.2=cv q.1 q.2:=by
 intro cv p q hpq;simp only [p144.m25,mem_append] at hpq;rcases hpq with hLp | hRp
 · cases hL:DL.T with
   | leaf=>rw [hL] at hLp;simp [p144.m24] at hLp
   | node l1 r₁=>
    obtain ⟨_,D,hDl,hDr,_,hDcv⟩:=DL.hnode l1 r₁ hL;rw [hL,p144.m27] at hLp;simp only [List.mem_cons,List.mem_map] at hLp
    have h1sz : 1 ≤ DL.T.size:=by rw [hL];change 1 ≤ 1+l1.size+r₁.size;omega
    rcases hLp with h1 | h2 | ⟨⟨p',q'⟩,hmem',heq'⟩
    · obtain ⟨rfl,rfl⟩:=Prod.mk.inj h1
      have hcvb : DL.cvC 0 ⟨1,by omega⟩=b:=by rw [←hDcv];exact D.hb0
      simpa [cv,h1sz] using hcvb.symm
    · obtain ⟨rfl,rfl⟩:=Prod.mk.inj h2
      have hcvc : DL.cvC 0 ⟨0,by omega⟩=c:=by rw [←hDcv];exact D.ha0
      simpa [cv,p145,h1sz] using hcvc.symm
    · have hlt:=(p144.node l1 r₁).m29 _ hmem';rw [←hL] at hlt;have hlt1:p'.1 < DL.T.size:=hlt.1;have hlt2:q'.1 < DL.T.size:=hlt.2;obtain ⟨rfl,rfl⟩:=Prod.mk.inj heq'
      have heq_cv:DL.cvC p'.1 p'.2=DL.cvC q'.1 q'.2:=by rw [←hDcv];exact D.hglue_ok p' q' (by rw [hDl,hDr];exact hmem')
      simp [cv,show p'.1+1 ≤ DL.T.size by omega,show q'.1+1 ≤ DL.T.size by omega,heq_cv]
 · cases hR:DR.T with
   | leaf=>rw [hR] at hRp;simp [p144.m24] at hRp
   | node l2 r₂=>
    obtain ⟨_,D,hDl,hDr,_,hDcv⟩:=DR.hnode l2 r₂ hR;rw [hR,p144.m27] at hRp;simp only [List.mem_cons,List.mem_map] at hRp;rcases hRp with h1 | h2 | ⟨⟨p',q'⟩,hmem',heq'⟩
    · obtain ⟨rfl,rfl⟩:=Prod.mk.inj h1
      have hcvc : DR.cvC 0 ⟨1,by omega⟩=c:=by rw [←hDcv];exact D.hb0
      have hne0 : 1+DL.T.size≠0:=by omega
      have hnotL : ¬ (1+DL.T.size ≤ DL.T.size):=by omega
      have hsub0 : 1+DL.T.size - 1 - DL.T.size=0:=by omega
      dsimp only [cv];rw [if_pos rfl,if_neg (by decide : (2 : ℕ)≠0),if_neg (by decide : (2 : ℕ)≠1),if_neg hne0,if_neg hnotL,hsub0];exact hcvc.symm
    · obtain ⟨rfl,rfl⟩:=Prod.mk.inj h2
      have hcva : DR.cvC 0 ⟨0,by omega⟩=a:=by rw [←hDcv];exact D.ha0
      have hne0 : 1+DL.T.size≠0:=by omega
      have hnotL : ¬ (1+DL.T.size ≤ DL.T.size):=by omega
      have hsub0 : 1+DL.T.size - 1 - DL.T.size=0:=by omega
      dsimp only [cv,p145];rw [if_pos rfl,if_pos (by decide : (2+1) % 3=0),if_neg hne0,if_neg hnotL,hsub0];exact hcva.symm
    · obtain ⟨rfl,rfl⟩:=Prod.mk.inj heq'
      have heq_cv:DR.cvC p'.1 p'.2=DR.cvC q'.1 q'.2:=by rw [←hDcv];exact D.hglue_ok p' q' (by rw [hDl,hDr];exact hmem')
      dsimp only [cv];rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),show p'.1+(1+DL.T.size) - 1 - DL.T.size=p'.1 by omega,show q'.1+(1+DL.T.size) - 1 - DL.T.size=q'.1 by omega];exact heq_cv
private lemma p162 {v:ℕ} {K:Faces v} {Tstar:Finset (p75 K)}
 (hedge2:∀ e:p75 K,(FU.filter (fun t:p76 K=>e.1⊆t.1)).card=2)
 {k:ℕ} {Rem Rem1 Rem2:Finset (p76 K)} {t t1 t2:p76 K} {a b c:Fin v}
 (hab:a≠b) (hca:c≠a) (hcb:c≠b) (ht_eq:t.1={a,b,c})
 {e₁ e₂:p75 K} (he1_eq:e₁.1={b,c}) (he2_eq:e₂.1={c,a})
 (ht1_all:∀ s:p76 K,e₁.1⊆s.1->s=t\/s=t1)
 (ht2_all:∀ s:p76 K,e₂.1⊆s.1->s=t\/s=t2)
 (hRem1_sub:Rem1⊆Rem.erase t) (hRem2_sub:Rem2⊆Rem.erase t)
 (hdisj12:Disjoint Rem1 Rem2)
 (hRem1_def:e₁∈Tstar->Rem1=p154 Tstar (Rem.erase t) t1)
 (hBase_out:∀ e∈Tstar,∀ ht:e.1⊆t.1,e.1={a,b} ->(p151 hedge2 t e ht).choose∉Rem)
 (DL:p159 Tstar e₁ Rem1 t1 c b) (DR:p159 Tstar e₂ Rem2 t2 a c)
 (hk_eq:1+DL.T.size+DR.T.size=k) :
 let nodeTri:ℕ->p76 K:=fun i=>if i=0 then t else if i ≤ DL.T.size then DL.nC (i - 1) else DR.nC (i - 1 - DL.T.size)
 let cv:ℕ->Fin 3->Fin v:=fun i s=>
  if i=0 then (if s.1=0 then a else if s.1=1 then b else c)
  else if i ≤ DL.T.size then DL.cvC (i - 1) s
  else DR.cvC (i - 1 - DL.T.size) s
 ∀ e∈Tstar,∀ i < k,∀ j < k,i≠j->e.1⊆(nodeTri i).1->e.1⊆(nodeTri j).1 ->∀ c₁ c₂:Fin 3,cv i c₁∈e.1->cv i c₁=cv j c₂ ->((i,c₁),(j,c₂))∈(p144.node DL.T DR.T).m25 \/((j,c₂),(i,c₁))∈(p144.node DL.T DR.T).m25:=by
 classical
 intro nodeTri cv
 have hcomp_lt:∀ e∈Tstar,∀ i < k,∀ j < k,i < j->e.1⊆(nodeTri i).1->e.1⊆(nodeTri j).1 ->∀ c₁ c₂:Fin 3,cv i c₁∈e.1->cv i c₁=cv j c₂ ->((i,c₁),(j,c₂))∈(p144.node DL.T DR.T).m25 \/((j,c₂),(i,c₁))∈(p144.node DL.T DR.T).m25:=by
  intro e heTs i hi j hj hij hsubi hsubj c₁ c₂ hc1e hceq
  by_cases hi0:i=0
  · subst hi0
    have he_sub_t : e.1⊆t.1:=by simpa [nodeTri] using hsubi
    have hj_ne_t:nodeTri j≠t:=by
     dsimp [nodeTri];split_ifs with h0 hL
     · omega
     · exact (mem_erase.mp (hRem1_sub (DL.hmem (j - 1) (by omega)))).1
     · exact (mem_erase.mp (hRem2_sub (DR.hmem (j - 1 - DL.T.size) (by omega)))).1
    have he_cases:e=e₁\/e=e₂:=by
     by_cases h1:e=e₁
     · exact Or.inl h1
     · by_cases h2:e=e₂
       · exact Or.inr h2
       · exfalso
         have he_ab:e.1={a,b}:=by
          have hsub_t:e.1⊆({a,b,c}:FV v):=ht_eq▸he_sub_t
          by_cases hae:a∈e.1
          · by_cases hbe:b∈e.1
            · exact (Finset.eq_of_subset_of_card_le (fun z hz=>by simp at hz;rcases hz with rfl | rfl <;> assumption)
               (by rw [card_pair hab,e.2.2])).symm
            · exfalso;apply h2;apply Subtype.ext;rw [he2_eq]
              exact Finset.eq_of_subset_of_card_le (fun z hz=>by
               have:=hsub_t hz;simp at this ⊢;rcases this with rfl | rfl | rfl
               · exact Or.inr rfl
               · exact (hbe hz).elim
               · exact Or.inl rfl)
               (by rw [card_pair hca,e.2.2])
          · exfalso;apply h1;apply Subtype.ext;rw [he1_eq]
            exact Finset.eq_of_subset_of_card_le (fun z hz=>by
             have:=hsub_t hz;simp at this ⊢;rcases this with rfl | rfl | rfl
             · exact (hae hz).elim
             · exact Or.inl rfl
             · exact Or.inr rfl)
             (by rw [card_pair hcb.symm,e.2.2])
         rcases (p151 hedge2 t e he_sub_t).choose_spec.2.2 (nodeTri j) hsubj with h | h
         · exact hj_ne_t h
         · exact hBase_out e heTs he_sub_t he_ab (h▸(by
            dsimp [nodeTri];split_ifs with h0 hL
            · omega
            · exact (mem_erase.mp (hRem1_sub (DL.hmem (j - 1) (by omega)))).2
            · exact (mem_erase.mp (hRem2_sub (DR.hmem (j - 1 - DL.T.size) (by omega)))).2))
    rcases he_cases with rfl | rfl
    · cases hL:DL.T with
      | leaf=>exact (DL.hleaf hL heTs).elim
      | node l1 r₁=>
       obtain ⟨_,D,_,_,hDnt,hDcv⟩:=DL.hnode l1 r₁ hL
       have h1sz : 1 ≤ DL.T.size:=by rw [hL];change 1 ≤ 1+l1.size+r₁.size;omega
       have hnt0 : DL.nC 0=t1:=by rw [←hDnt];exact D.hnt0
       have hcv0 : DL.cvC 0 ⟨0,by omega⟩=c:=by rw [←hDcv];exact D.ha0
       have hcv1 : DL.cvC 0 ⟨1,by omega⟩=b:=by rw [←hDcv];exact D.hb0
       have hj_eq_t1:nodeTri j=t1:=(ht1_all (nodeTri j) hsubj).resolve_left hj_ne_t
       have hj1:j=1:=by
        by_cases hjL:j ≤ DL.T.size
        · have:DL.nC (j - 1)=DL.nC 0:=by
           have hnj : nodeTri j=DL.nC (j - 1):=by simp [nodeTri,show j≠0 by omega,hjL]
           rw [←hnj,hj_eq_t1,hnt0]
          have:=DL.hinj (j - 1) (by omega) 0 (by omega) this;omega
        · exfalso;have hm1 : t1∈Rem1:=hnt0▸DL.hmem 0 (by omega)
          have hm2:t1∈Rem2:=hj_eq_t1▸(by
           have : nodeTri j=DR.nC (j - 1 - DL.T.size):=by simp [nodeTri,show j≠0 by omega,hjL]
           rw [this];exact DR.hmem (j - 1 - DL.T.size) (by omega))
          exact Finset.disjoint_left.mp hdisj12 hm1 hm2
       subst hj1;left;simp only [p144.m25,mem_append];left;rw [p144.m27];have htr1:=DL.htris 0 (by omega);have hcv0':DL.cvC 0 0=c:=hcv0;have hcv1':DL.cvC 0 1=b:=hcv1;have htr12:DL.cvC 0 1≠DL.cvC 0 2:=htr1.2.2.1;have htr20:DL.cvC 0 2≠DL.cvC 0 0:=htr1.2.2.2;fin_cases c₁ <;> fin_cases c₂ <;> simp [cv,he1_eq,p145,h1sz,hcv0',hcv1',hab,hcb,hca.symm,hcb.symm] at hc1e hceq ⊢
       all_goals first | exact (htr12 (hcv1'.trans hceq)).elim | exact (htr12 (hcv1'.trans hceq.symm)).elim | exact (htr20 (hceq.symm.trans hcv0'.symm)).elim
    · cases hR:DR.T with
      | leaf=>exact (DR.hleaf hR heTs).elim
      | node l2 r₂=>
       obtain ⟨_,D,_,_,hDnt,hDcv⟩:=DR.hnode l2 r₂ hR
       have hRpos : 1 ≤ DR.T.size:=by rw [hR];change 1 ≤ 1+l2.size+r₂.size;omega
       have hnt0 : DR.nC 0=t2:=by rw [←hDnt];exact D.hnt0
       have hcv0 : DR.cvC 0 ⟨0,by omega⟩=a:=by rw [←hDcv];exact D.ha0
       have hcv1 : DR.cvC 0 ⟨1,by omega⟩=c:=by rw [←hDcv];exact D.hb0
       have hj_eq_t2:nodeTri j=t2:=(ht2_all (nodeTri j) hsubj).resolve_left hj_ne_t
       have hjR:j=1+DL.T.size:=by
        by_cases hjL:j ≤ DL.T.size
        · exfalso;have hm2 : t2∈Rem2:=hnt0▸DR.hmem 0 (by omega)
          have hm1:t2∈Rem1:=hj_eq_t2▸(by
           have : nodeTri j=DL.nC (j - 1):=by simp [nodeTri,show j≠0 by omega,hjL]
           rw [this];exact DL.hmem (j - 1) (by omega))
          exact Finset.disjoint_left.mp hdisj12 hm1 hm2
        · have:DR.nC (j - 1 - DL.T.size)=DR.nC 0:=by
           have hnj : nodeTri j=DR.nC (j - 1 - DL.T.size):=by simp [nodeTri,show j≠0 by omega,hjL]
           rw [←hnj,hj_eq_t2,hnt0]
          have:=DR.hinj (j - 1 - DL.T.size) (by omega) 0 (by omega) this;omega
       subst hjR;left;simp only [p144.m25,mem_append];right;rw [p144.m27];have htr2:=DR.htris 0 (by omega);have hcv0':DR.cvC 0 0=a:=hcv0;have hcv1':DR.cvC 0 1=c:=hcv1;have htr12:DR.cvC 0 1≠DR.cvC 0 2:=htr2.2.2.1;have htr20:DR.cvC 0 2≠DR.cvC 0 0:=htr2.2.2.2
       have hnotL : ¬ (1+DL.T.size ≤ DL.T.size):=by omega
       fin_cases c₁ <;> fin_cases c₂ <;> simp [cv,he2_eq,p145,hnotL,hcv0',hcv1',hab.symm,hca,hca.symm,hcb.symm] at hc1e hceq ⊢
       all_goals first | exact (htr12 (hcv1'.trans hceq)).elim | exact (htr12 (hcv1'.trans hceq.symm)).elim | exact (htr20 (hceq.symm.trans hcv0'.symm)).elim
  · by_cases hiL:i ≤ DL.T.size
    · have hjL:j ≤ DL.T.size:=by
       by_contra hnotL
       have hm1:nodeTri i∈Rem1:=by
        have : nodeTri i=DL.nC (i - 1):=by simp [nodeTri,hi0,hiL]
        rw [this];exact DL.hmem (i - 1) (by omega)
       have hm2:nodeTri j∈Rem2:=by
        have : nodeTri j=DR.nC (j - 1 - DL.T.size):=by simp [nodeTri,show j≠0 by omega,hnotL]
        rw [this];exact DR.hmem (j - 1 - DL.T.size) (by omega)
       have h1Ts:e₁∈Tstar:=by
        cases hL:DL.T with
        | leaf=>rw [hL] at hiL;simp [p144.size] at hiL;omega
        | node l1 r₁=>exact (DL.hnode l1 r₁ hL).1
       have hm1':nodeTri i∈p154 Tstar (Rem.erase t) t1:=(hRem1_def h1Ts)▸hm1;have hreach:ReflTransGen (p153 Tstar (Rem.erase t)) t1 (nodeTri j):=(mem_filter.mp hm1').2.tail ⟨hRem1_sub hm1,hRem2_sub hm2,e,heTs,hsubi,hsubj⟩;have hj_in1:nodeTri j∈Rem1:=(hRem1_def h1Ts).symm▸mem_filter.mpr ⟨Finset.mem_univ _,hreach⟩;exact Finset.disjoint_left.mp hdisj12 hj_in1 hm2
      cases hL:DL.T with
      | leaf=>rw [hL] at hiL;simp [p144.size] at hiL;omega
      | node l1 r₁=>
       obtain ⟨_,D,hDl,hDr,hDnt,hDcv⟩:=DL.hnode l1 r₁ hL
       have hsubi' : e.1⊆(D.nodeTri (i - 1)).1:=by rw [hDnt];simpa [nodeTri,hi0,hiL] using hsubi
       have hsubj' : e.1⊆(D.nodeTri (j - 1)).1:=by rw [hDnt];simpa [nodeTri,show j≠0 by omega,hjL] using hsubj
       have hc1' : D.cv (i - 1) c₁∈e.1:=by rw [hDcv];simpa [cv,hi0,hiL] using hc1e
       have hceq' : D.cv (i - 1) c₁=D.cv (j - 1) c₂:=by rw [hDcv];simpa [cv,hi0,hiL,show j≠0 by omega,hjL] using hceq
       have hLsz:=DL.hsz;have hres:=D.hglue_comp e heTs (i - 1) (by omega) (j - 1) (by omega) (by omega) hsubi' hsubj' c₁ c₂ hc1' hceq';rw [hDl,hDr] at hres;simp only [p144.m25,mem_append];rw [p144.m27];rcases hres with h | h
       · left;left;right;right;refine List.mem_map.mpr ⟨((i - 1,c₁),(j - 1,c₂)),h,?_⟩;simp [show i - 1+1=i by omega,show j - 1+1=j by omega]
       · right;left;right;right;refine List.mem_map.mpr ⟨((j - 1,c₂),(i - 1,c₁)),h,?_⟩;simp [show i - 1+1=i by omega,show j - 1+1=j by omega]
    · have hjL : ¬ (j ≤ DL.T.size):=by omega
      cases hR:DR.T with
      | leaf=>rw [hR] at hk_eq;simp [p144.size] at hk_eq;omega
      | node l2 r₂=>
       obtain ⟨_,D,hDl,hDr,hDnt,hDcv⟩:=DR.hnode l2 r₂ hR
       have hsubi' : e.1⊆(D.nodeTri (i - 1 - DL.T.size)).1:=by rw [hDnt];simpa [nodeTri,hi0,hiL] using hsubi
       have hsubj' : e.1⊆(D.nodeTri (j - 1 - DL.T.size)).1:=by rw [hDnt];simpa [nodeTri,show j≠0 by omega,hjL] using hsubj
       have hc1' : D.cv (i - 1 - DL.T.size) c₁∈e.1:=by rw [hDcv];simpa [cv,hi0,hiL] using hc1e
       have hceq':D.cv (i - 1 - DL.T.size) c₁=D.cv (j - 1 - DL.T.size) c₂:=by rw [hDcv];simpa [cv,hi0,hiL,show j≠0 by omega,hjL] using hceq
       have hRsz:=DR.hsz
       have hres:=D.hglue_comp e heTs (i - 1 - DL.T.size) (by omega) (j - 1 - DL.T.size) (by omega) (by omega)
        hsubi' hsubj' c₁ c₂ hc1' hceq'
       rw [hDl,hDr] at hres;simp only [p144.m25,mem_append];rw [p144.m27];rcases hres with h | h
       · left;right;right;right;refine List.mem_map.mpr ⟨((i - 1 - DL.T.size,c₁),(j - 1 - DL.T.size,c₂)),h,?_⟩;simp [show i - 1 - DL.T.size+(1+DL.T.size)=i by omega,show j - 1 - DL.T.size+(1+DL.T.size)=j by omega]
       · right;right;right;right;refine List.mem_map.mpr ⟨((j - 1 - DL.T.size,c₂),(i - 1 - DL.T.size,c₁)),h,?_⟩;simp [show i - 1 - DL.T.size+(1+DL.T.size)=i by omega,show j - 1 - DL.T.size+(1+DL.T.size)=j by omega]
 intro e heTs i hi j hj hij hsubi hsubj c₁ c₂ hc1e hceq;rcases lt_or_gt_of_ne hij with hlt | hlt
 · exact hcomp_lt e heTs i hi j hj hlt hsubi hsubj c₁ c₂ hc1e hceq
 · exact (hcomp_lt e heTs j hj i hi hlt hsubj hsubi c₂ c₁ (hceq▸hc1e) hceq.symm).symm
private lemma p163 {v:ℕ} {K:Faces v} {Tstar:Finset (p75 K)}
 {e₁ e₂:p75 K} {Rem1 Rem2:Finset (p76 K)} {t1 t2:p76 K} {a b c:Fin v}
 (he1_eq:e₁.1={b,c})
 (DL:p159 Tstar e₁ Rem1 t1 c b) (DR:p159 Tstar e₂ Rem2 t2 a c) :
 let cv:ℕ->Fin 3->Fin v:=fun i s=>
  if i=0 then (if s.1=0 then a else if s.1=1 then b else c)
  else if i ≤ DL.T.size then DL.cvC (i - 1) s
  else DR.cvC (i - 1 - DL.T.size) s
 let bdL:=DL.T.leftBd
 have hL_pos : 0 < bdL.length:=by rw [DL.T.m17];omega
 cv (bdL.get ⟨0,hL_pos⟩).1 (bdL.get ⟨0,hL_pos⟩).2=b /\
 cv (bdL.get ⟨bdL.length - 1,by omega⟩).1 (p145 (bdL.get ⟨bdL.length - 1,by omega⟩).2)=c /\
 (∀ idx (hidx:idx+1 < bdL.length),cv (bdL.get ⟨idx,by omega⟩).1 (p145 (bdL.get ⟨idx,by omega⟩).2) =cv (bdL.get ⟨idx+1,hidx⟩).1 (bdL.get ⟨idx+1,hidx⟩).2) /\
 (∀ idx (hidx:idx < bdL.length),
  let p:=bdL.get ⟨idx,hidx⟩
  p.1 ≤ DL.T.size/\p≠(0,⟨0,by omega⟩)/\p≠(0,⟨2,by omega⟩) /\
  ({cv p.1 p.2,cv p.1 (p145 p.2)}:FV v)∉Finset.image Subtype.val Tstar) /\
 (∀ i ≤ DL.T.size,∀ s : Fin 3,(i=0->s=⟨1,by omega⟩) ->({cv i s,cv i (p145 s)}:FV v)∉Finset.image Subtype.val Tstar ->∃! idx:Fin bdL.length,bdL.get idx=(i,s)):=by
 classical
 intro cv bdL hL_pos;have hlenL:bdL.length=DL.T.size+1:=DL.T.m17
 cases hL:DL.T with
 | leaf=>
  have h1not:e₁∉Tstar:=DL.hleaf hL
  have hbdL_eq : bdL=[(0,⟨1,by omega⟩)]:=by simp [bdL,p144.leftBd,hL,p144.m12]
  have hbc_not:({b,c}:FV v)∉Finset.image Subtype.val Tstar:=by intro hm;obtain ⟨e,heTs,heeq⟩:=Finset.mem_image.mp hm;have he1e:e=e₁:=Subtype.ext (heeq.trans he1_eq.symm);exact h1not (he1e▸heTs)
  refine ⟨by simp [hbdL_eq,cv],by simp [hbdL_eq,cv,p145],fun idx hidx=>by simp [hbdL_eq] at hidx,fun idx hidx=>?_,fun i hi s hs0 hnot=>?_⟩
  · have hidx0 : idx=0:=by simp [hbdL_eq] at hidx;omega
    subst hidx0
    have hp : bdL.get ⟨0,hidx⟩=(0,⟨1,by omega⟩):=by simp [hbdL_eq]
    rw [hp];simp [cv,p145,hbc_not]
  · have hi0 : i=0:=by simp [p144.size] at hi;omega
    have hs1 : s=⟨1,by omega⟩:=hs0 hi0;subst hi0;subst hs1;refine ⟨⟨0,hL_pos⟩,by simp [hbdL_eq],fun j _=>Fin.ext (by have:=j.2;simp [hbdL_eq] at this;omega)⟩
 | node l1 r₁=>
  obtain ⟨h1Ts,D,hDl,hDr,_,hDcv⟩:=DL.hnode l1 r₁ hL
  have h0pos : 0 < (p144.bdSides D.l D.r).length:=by rw [p144.m19];omega
  have hP0:=D.hbd h0pos;dsimp only at hP0
  have hbdL_map:bdL=(p144.bdSides D.l D.r).map (fun x=>(x.1+1,x.2)):=by simpa [bdL,p144.leftBd,hL,hDl,hDr] using p144.m20 l1 r₁ 1 0 ⟨1,by omega⟩
  have hlen0 : (p144.bdSides D.l D.r).length=bdL.length:=by rw [hbdL_map,length_map]
  have hget:∀ (idx:ℕ) (hidx:idx < bdL.length),bdL.get ⟨idx,hidx⟩=(((p144.bdSides D.l D.r).get ⟨idx,by omega⟩).1+1,((p144.bdSides D.l D.r).get ⟨idx,by omega⟩).2):=fun idx hidx=>by
   have : bdL[idx]'hidx=((p144.bdSides D.l D.r).map (fun x=>(x.1+1,x.2)))[idx]'(by rw [←hbdL_map];exact hidx):=by congr 1
   simpa [getElem_map] using this
  have hLsz:(p144.node l1 r₁).size=Rem1.card:=hL▸DL.hsz;have hLsz':DL.T.size=Rem1.card:=DL.hsz
  have hcv_shift:∀ (q:ℕ) (s:Fin 3),q < DL.T.size->cv (q+1) s=D.cv q s:=fun q s hq=>by
   dsimp only [cv];rw [if_neg (by omega),if_pos (by omega),show q+1 - 1=q by omega,hDcv]
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [hget 0 hL_pos,hcv_shift _ _ (by have:=(hP0.2.2.2.1 0 h0pos).1;omega)];exact hP0.1
  · rw [hget (bdL.length - 1) (by omega),hcv_shift _ _ (by have:=(hP0.2.2.2.1 (bdL.length - 1) (by omega)).1;omega)];have hlast : (⟨bdL.length - 1,by omega⟩ : Fin (p144.bdSides D.l D.r).length)=⟨(p144.bdSides D.l D.r).length - 1,by omega⟩:=Fin.ext (by dsimp only;omega);rw [hlast];exact hP0.2.1
  · intro idx hidx;rw [hget idx (by omega),hget (idx+1) hidx,hcv_shift _ _ (by have:=(hP0.2.2.2.1 idx (by omega)).1;omega),hcv_shift _ _ (by have:=(hP0.2.2.2.1 (idx+1) (by omega)).1;omega)];exact hP0.2.2.1 idx (by omega)
  · intro idx hidx;rw [hget idx hidx];have hq:=hP0.2.2.2.1 idx (by omega)
    have hq1 : ((p144.bdSides D.l D.r).get ⟨idx,by omega⟩).1 < DL.T.size:=by have:=hq.1;omega
    have hq1' : ((p144.bdSides D.l D.r).get ⟨idx,by omega⟩).1 < (p144.node l1 r₁).size:=by rw [←hL];exact hq1
    refine ⟨by omega,by simp,by simp,?_⟩;rw [hcv_shift _ _ hq1,hcv_shift _ _ hq1];exact hq.2.2
  · intro i hi s hs0 hnot
    have hiL : i ≤ DL.T.size:=by rw [hL];exact hi
    have hi_ne0:i≠0:=by intro hi0;subst hi0;have hs1:=hs0 rfl;subst hs1;apply hnot;simp only [cv,p145,↓reduceIte,Finset.mem_image];exact ⟨e₁,h1Ts,he1_eq⟩
    have hnotL:({D.cv (i - 1) s,D.cv (i - 1) (p145 s)}:FV v)∉Finset.image Subtype.val Tstar:=by
     have hc1 : cv i s=D.cv (i - 1) s:=by dsimp only [cv];rw [if_neg hi_ne0,if_pos hiL,hDcv]
     have hc2 : cv i (p145 s)=D.cv (i - 1) (p145 s):=by dsimp only [cv];rw [if_neg hi_ne0,if_pos hiL,hDcv]
     rwa [←hc1,←hc2]
    have hne00 : (i - 1,s)≠(0,⟨0,by omega⟩):=by intro heq;obtain ⟨h1,h2⟩:=Prod.mk.inj heq;apply hnotL;rw [h1,h2];simp only [p145,D.ha0,D.hb0,Finset.mem_image];exact ⟨e₁,h1Ts,he1_eq.trans (Finset.pair_comm b c)⟩
    obtain ⟨idx0,hidx0,huniq0⟩:=hP0.2.2.2.2 (i - 1) (by omega) s hne00 hnotL;have hidx0_lt:=idx0.2;refine ⟨⟨idx0.1,by omega⟩,?_,fun j hj=>Fin.ext ?_⟩
    · dsimp only;rw [hget idx0.1 (by omega)];simpa [show i - 1+1=i by omega] using congrArg (fun x : ℕ×Fin 3=>(x.1+1,x.2)) hidx0
    · have hjlt:=j.2;have hj':bdL.get ⟨j.1,hjlt⟩=(i,s):=hj;rw [hget j.1 hjlt] at hj'
      have hbdj : (p144.bdSides D.l D.r).get ⟨j.1,by omega⟩=(i - 1,s):=by obtain ⟨h1,h2⟩:=Prod.mk.inj hj';exact Prod.ext (by omega) h2
      have hres:=congrArg Fin.val (huniq0 ⟨j.1,by omega⟩ hbdj);exact hres
private lemma p164 {v:ℕ} {K:Faces v} {Tstar:Finset (p75 K)}
 {k:ℕ} {e₁ e₂:p75 K} {Rem1 Rem2:Finset (p76 K)} {t1 t2:p76 K} {a b c:Fin v}
 (he2_eq:e₂.1={c,a})
 (DL:p159 Tstar e₁ Rem1 t1 c b) (DR:p159 Tstar e₂ Rem2 t2 a c)
 (hk_eq:1+DL.T.size+DR.T.size=k) :
 let cv:ℕ->Fin 3->Fin v:=fun i s=>
  if i=0 then (if s.1=0 then a else if s.1=1 then b else c)
  else if i ≤ DL.T.size then DL.cvC (i - 1) s
  else DR.cvC (i - 1 - DL.T.size) s
 let bdR:=DL.T.m16 DR.T
 have hR_pos : 0 < bdR.length:=by rw [DL.T.m18 DR.T];omega
 cv (bdR.get ⟨0,hR_pos⟩).1 (bdR.get ⟨0,hR_pos⟩).2=c /\
 cv (bdR.get ⟨bdR.length - 1,by omega⟩).1 (p145 (bdR.get ⟨bdR.length - 1,by omega⟩).2)=a /\
 (∀ idx (hidx:idx+1 < bdR.length),cv (bdR.get ⟨idx,by omega⟩).1 (p145 (bdR.get ⟨idx,by omega⟩).2) =cv (bdR.get ⟨idx+1,hidx⟩).1 (bdR.get ⟨idx+1,hidx⟩).2) /\
 (∀ idx (hidx:idx < bdR.length),
  let p:=bdR.get ⟨idx,hidx⟩
  (p=(0,⟨2,by omega⟩)\/DL.T.size < p.1)/\p.1 < k/\p≠(0,⟨0,by omega⟩)/\p≠(0,⟨1,by omega⟩) /\
  ({cv p.1 p.2,cv p.1 (p145 p.2)}:FV v)∉Finset.image Subtype.val Tstar) /\
 (∀ i < k,∀ s : Fin 3,(i=0->s=⟨2,by omega⟩)->(i=0\/DL.T.size < i) ->({cv i s,cv i (p145 s)}:FV v)∉Finset.image Subtype.val Tstar ->∃! idx:Fin bdR.length,bdR.get idx=(i,s)):=by
 classical
 intro cv bdR hR_pos;have hlenR:bdR.length=DR.T.size+1:=DL.T.m18 DR.T
 cases hR:DR.T with
 | leaf=>
  have h2not:e₂∉Tstar:=DR.hleaf hR
  have hbdR_eq : bdR=[(0,⟨2,by omega⟩)]:=by simp [bdR,p144.m16,hR,p144.m12]
  have hca_not:({c,a}:FV v)∉Finset.image Subtype.val Tstar:=by intro hm;obtain ⟨e,heTs,heeq⟩:=Finset.mem_image.mp hm;have he2e:e=e₂:=Subtype.ext (heeq.trans he2_eq.symm);exact h2not (he2e▸heTs)
  refine ⟨by simp [hbdR_eq,cv],by simp [hbdR_eq,cv,p145],fun idx hidx=>by simp [hbdR_eq] at hidx,fun idx hidx=>?_,fun i hi s hs0 hcase hnot=>?_⟩
  · have hidx0 : idx=0:=by simp [hbdR_eq] at hidx;omega
    subst hidx0
    have hp : bdR.get ⟨0,hidx⟩=(0,⟨2,by omega⟩):=by simp [hbdR_eq]
    rw [hp];simp [cv,p145,hca_not];omega
  · have hi0 : i=0:=by rw [hR] at hk_eq;simp [p144.size] at hk_eq;omega
    have hs2 : s=⟨2,by omega⟩:=hs0 hi0;subst hi0;subst hs2;refine ⟨⟨0,hR_pos⟩,by simp [hbdR_eq],fun j _=>Fin.ext (by have:=j.2;simp [hbdR_eq] at this;omega)⟩
 | node l2 r₂=>
  obtain ⟨h2Ts,D,hDl,hDr,_,hDcv⟩:=DR.hnode l2 r₂ hR
  have h0pos : 0 < (p144.bdSides D.l D.r).length:=by rw [p144.m19];omega
  have hP0:=D.hbd h0pos;dsimp only at hP0
  have hbdR_map:bdR=(p144.bdSides D.l D.r).map (fun x=>(x.1+(1+DL.T.size),x.2)):=by simpa [bdR,p144.m16,hR,hDl,hDr] using p144.m20 l2 r₂ (1+DL.T.size) 0 ⟨2,by omega⟩
  have hlen0 : (p144.bdSides D.l D.r).length=bdR.length:=by rw [hbdR_map,length_map]
  have hget:∀ (idx:ℕ) (hidx:idx < bdR.length),bdR.get ⟨idx,hidx⟩=(((p144.bdSides D.l D.r).get ⟨idx,by omega⟩).1+(1+DL.T.size),((p144.bdSides D.l D.r).get ⟨idx,by omega⟩).2):=fun idx hidx=>by
   have : bdR[idx]'hidx=((p144.bdSides D.l D.r).map (fun x=>(x.1+(1+DL.T.size),x.2)))[idx]'(by rw [←hbdR_map];exact hidx):=by congr 1
   simpa [getElem_map] using this
  have hRsz:(p144.node l2 r₂).size=Rem2.card:=hR▸DR.hsz;have hRsz':DR.T.size=Rem2.card:=DR.hsz
  have hcv_shift:∀ (q:ℕ) (s:Fin 3),cv (q+(1+DL.T.size)) s=D.cv q s:=fun q s=>by
   dsimp only [cv];rw [if_neg (by omega),if_neg (by omega),show q+(1+DL.T.size) - 1 - DL.T.size=q by omega,hDcv]
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [hget 0 hR_pos,hcv_shift];exact hP0.1
  · rw [hget (bdR.length - 1) (by omega),hcv_shift];have hlast : (⟨bdR.length - 1,by omega⟩ : Fin (p144.bdSides D.l D.r).length)=⟨(p144.bdSides D.l D.r).length - 1,by omega⟩:=Fin.ext (by dsimp only;omega);rw [hlast];exact hP0.2.1
  · intro idx hidx;rw [hget idx (by omega),hget (idx+1) hidx,hcv_shift,hcv_shift];exact hP0.2.2.1 idx (by omega)
  · intro idx hidx;rw [hget idx hidx];have hq:=hP0.2.2.2.1 idx (by omega);have hq1:=hq.1
    have hne0 : ((p144.bdSides D.l D.r).get ⟨idx,by omega⟩).1+(1+DL.T.size)≠0:=by omega
    refine ⟨Or.inr (by omega),by omega,fun h=>hne0 (congrArg Prod.fst h),fun h=>hne0 (congrArg Prod.fst h),?_⟩;rw [hcv_shift,hcv_shift];exact hq.2.2
  · intro i hi s hs0 hcase hnot
    have hi_ne0:i≠0:=by intro hi0;subst hi0;have hs2:=hs0 rfl;subst hs2;apply hnot;simp only [cv,p145,↓reduceIte,Finset.mem_image];exact ⟨e₂,h2Ts,he2_eq⟩
    have hi_gtL:DL.T.size < i:=hcase.resolve_left hi_ne0
    have hnotR:({D.cv (i - 1 - DL.T.size) s,D.cv (i - 1 - DL.T.size) (p145 s)}:FV v)∉Finset.image Subtype.val Tstar:=by
     have hc1 : cv i s=D.cv (i - 1 - DL.T.size) s:=by dsimp only [cv];rw [if_neg hi_ne0,if_neg (by omega),hDcv]
     have hc2 : cv i (p145 s)=D.cv (i - 1 - DL.T.size) (p145 s):=by dsimp only [cv];rw [if_neg hi_ne0,if_neg (by omega),hDcv]
     rwa [←hc1,←hc2]
    have hne00 : (i - 1 - DL.T.size,s)≠(0,⟨0,by omega⟩):=by intro heq;obtain ⟨h1,h2⟩:=Prod.mk.inj heq;apply hnotR;rw [h1,h2];simp only [p145,D.ha0,D.hb0,Finset.mem_image];exact ⟨e₂,h2Ts,he2_eq.trans (Finset.pair_comm c a)⟩
    obtain ⟨idx0,hidx0,huniq0⟩:=hP0.2.2.2.2 (i - 1 - DL.T.size) (by omega) s hne00 hnotR;have hidx0_lt:=idx0.2;refine ⟨⟨idx0.1,by omega⟩,?_,fun j hj=>Fin.ext ?_⟩
    · dsimp only;rw [hget idx0.1 (by omega)]
      simpa [show i - 1 - DL.T.size+(1+DL.T.size)=i by omega] using
       congrArg (fun x:ℕ×Fin 3=>(x.1+(1+DL.T.size),x.2)) hidx0
    · have hjlt:=j.2;have hj':bdR.get ⟨j.1,hjlt⟩=(i,s):=hj;rw [hget j.1 hjlt] at hj'
      have hbdj : (p144.bdSides D.l D.r).get ⟨j.1,by omega⟩=(i - 1 - DL.T.size,s):=by obtain ⟨h1,h2⟩:=Prod.mk.inj hj';exact Prod.ext (by omega) h2
      have hres:=congrArg Fin.val (huniq0 ⟨j.1,by omega⟩ hbdj);exact hres
private lemma p165 {v:ℕ} {K:Faces v} {Tstar:Finset (p75 K)}
 {k:ℕ} {e₁ e₂:p75 K} {Rem1 Rem2:Finset (p76 K)} {t1 t2:p76 K} {a b c:Fin v}
 (he1_eq:e₁.1={b,c}) (he2_eq:e₂.1={c,a})
 (DL:p159 Tstar e₁ Rem1 t1 c b) (DR:p159 Tstar e₂ Rem2 t2 a c)
 (hk_eq:1+DL.T.size+DR.T.size=k) :
 let cv:ℕ->Fin 3->Fin v:=fun i s=>
  if i=0 then (if s.1=0 then a else if s.1=1 then b else c)
  else if i ≤ DL.T.size then DL.cvC (i - 1) s
  else DR.cvC (i - 1 - DL.T.size) s
 ∀ hne:0 < (DL.T.leftBd ++ DL.T.m16 DR.T).length,cv ((DL.T.leftBd ++ DL.T.m16 DR.T).get ⟨0,hne⟩).1 ((DL.T.leftBd ++ DL.T.m16 DR.T).get ⟨0,hne⟩).2=b /\cv ((DL.T.leftBd ++ DL.T.m16 DR.T).get ⟨(DL.T.leftBd ++ DL.T.m16 DR.T).length - 1,by omega⟩).1 (p145 ((DL.T.leftBd ++ DL.T.m16 DR.T).get ⟨(DL.T.leftBd ++ DL.T.m16 DR.T).length - 1,by omega⟩).2)=a /\(∀ idx (hidx:idx+1 < (DL.T.leftBd ++ DL.T.m16 DR.T).length),cv ((DL.T.leftBd ++ DL.T.m16 DR.T).get ⟨idx,by omega⟩).1 (p145 ((DL.T.leftBd ++ DL.T.m16 DR.T).get ⟨idx,by omega⟩).2) =cv ((DL.T.leftBd ++ DL.T.m16 DR.T).get ⟨idx+1,hidx⟩).1 ((DL.T.leftBd ++ DL.T.m16 DR.T).get ⟨idx+1,hidx⟩).2) /\
  (∀ idx (hidx:idx < (DL.T.leftBd ++ DL.T.m16 DR.T).length),
   let p:=(DL.T.leftBd ++ DL.T.m16 DR.T).get ⟨idx,hidx⟩
   p.1 < k/\p≠(0,⟨0,by omega⟩) /\
   ({cv p.1 p.2,cv p.1 (p145 p.2)}:FV v)∉Finset.image Subtype.val Tstar) /\
  (∀ i < k,∀ s : Fin 3,(i,s)≠(0,⟨0,by omega⟩) ->({cv i s,cv i (p145 s)}:FV v)∉Finset.image Subtype.val Tstar ->∃! idx:Fin (DL.T.leftBd ++ DL.T.m16 DR.T).length,(DL.T.leftBd ++ DL.T.m16 DR.T).get idx=(i,s)):=by
 classical
 intro cv hne;have hlenL:DL.T.leftBd.length=DL.T.size+1:=DL.T.m17;have hlenR:(DL.T.m16 DR.T).length=DR.T.size+1:=DL.T.m18 DR.T
 have hL_pos : 0 < DL.T.leftBd.length:=by omega
 have hR_pos : 0 < (DL.T.m16 DR.T).length:=by omega
 have hbdL_prop:=p163 he1_eq DL DR;have hbdR_prop:=p164 he2_eq DL DR hk_eq;dsimp only at hbdL_prop hbdR_prop;have hlen_app:(DL.T.leftBd ++ DL.T.m16 DR.T).length=DL.T.leftBd.length+(DL.T.m16 DR.T).length:=List.length_append
 have hgetL:∀ (idx:ℕ) (hidx:idx < DL.T.leftBd.length),(DL.T.leftBd ++ DL.T.m16 DR.T).get ⟨idx,by omega⟩=DL.T.leftBd.get ⟨idx,hidx⟩:=fun idx hidx=>by
  simp [List.getElem_append_left hidx]
 have hgetR:∀ (idx:ℕ) (hge:DL.T.leftBd.length ≤ idx) (hlt:idx < (DL.T.leftBd ++ DL.T.m16 DR.T).length),(DL.T.leftBd ++ DL.T.m16 DR.T).get ⟨idx,hlt⟩=(DL.T.m16 DR.T).get ⟨idx - DL.T.leftBd.length,by omega⟩:=fun idx hge hlt=>by
  simp [getElem_append_right hge]
 refine ⟨?_,?_,?_,?_,?_⟩
 · rw [hgetL 0 hL_pos];exact hbdL_prop.1
 · rw [hgetR ((DL.T.leftBd ++ DL.T.m16 DR.T).length - 1) (by omega) (by omega)];have heq_idx : (⟨(DL.T.leftBd ++ DL.T.m16 DR.T).length - 1 - DL.T.leftBd.length,by omega⟩ : Fin (DL.T.m16 DR.T).length) =⟨(DL.T.m16 DR.T).length - 1,by omega⟩:=Fin.ext (by dsimp only;omega);rw [heq_idx];exact hbdR_prop.2.1
 · intro idx hidx
   by_cases hltL:idx+1 < DL.T.leftBd.length
   · rw [hgetL idx (by omega),hgetL (idx+1) hltL];exact hbdL_prop.2.2.1 idx hltL
   · by_cases hmid:idx+1=DL.T.leftBd.length
     · rw [hgetL idx (by omega),hgetR (idx+1) (by omega) hidx];have h1 : (⟨idx,by omega⟩ : Fin DL.T.leftBd.length)=⟨DL.T.leftBd.length - 1,by omega⟩:=Fin.ext (by dsimp only;omega);have h2 : (⟨idx+1 - DL.T.leftBd.length,by omega⟩ : Fin (DL.T.m16 DR.T).length)=⟨0,hR_pos⟩:=Fin.ext (by dsimp only;omega);rw [h1,h2];exact hbdL_prop.2.1.trans hbdR_prop.1.symm
     · rw [hgetR idx (by omega) (by omega),hgetR (idx+1) (by omega) hidx];have hstep:=hbdR_prop.2.2.1 (idx - DL.T.leftBd.length) (by omega);have h2 : (⟨idx+1 - DL.T.leftBd.length,by omega⟩ : Fin (DL.T.m16 DR.T).length) =⟨idx - DL.T.leftBd.length+1,by omega⟩:=Fin.ext (by dsimp only;omega);rw [h2];exact hstep
 · intro idx hidx
   by_cases hltL:idx < DL.T.leftBd.length
   · dsimp only;rw [hgetL idx hltL];have h:=hbdL_prop.2.2.2.1 idx hltL;have h1:=h.1;exact ⟨by omega,h.2.1,h.2.2.2⟩
   · dsimp only;rw [hgetR idx (by omega) hidx];have h:=hbdR_prop.2.2.2.1 (idx - DL.T.leftBd.length) (by omega);exact ⟨h.2.1,h.2.2.1,h.2.2.2.2⟩
 · intro i hi s hne00 hnot
   by_cases hLeft : (i=0/\s=⟨1,by omega⟩)\/(0 < i/\i ≤ DL.T.size)
   · obtain ⟨idxL,hidxL,huniqL⟩:=hbdL_prop.2.2.2.2 i (by rcases hLeft with ⟨rfl,_⟩ | ⟨_,h⟩ <;> omega) s
      (fun hi0=>by rcases hLeft with ⟨_,hs1⟩ | ⟨hp,_⟩;exact hs1;omega) hnot
     have hidxL_lt:=idxL.2;refine ⟨⟨idxL.1,by omega⟩,?_,fun j hj=>Fin.ext ?_⟩
     · dsimp only;rw [hgetL idxL.1 hidxL_lt];exact hidxL
     · have hjlt:=j.2;have hj':(DL.T.leftBd ++ DL.T.m16 DR.T).get ⟨j.1,hjlt⟩=(i,s):=hj
       by_cases hjL:j.1 < DL.T.leftBd.length
       · rw [hgetL j.1 hjL] at hj';have hres:=congrArg Fin.val (huniqL ⟨j.1,hjL⟩ hj');exact hres
       · exfalso;rw [hgetR j.1 (by omega) hjlt] at hj';have hR_info:=hbdR_prop.2.2.2.1 (j.1 - DL.T.leftBd.length) (by omega);rw [hj'] at hR_info;rcases hLeft with ⟨rfl,rfl⟩ | ⟨hp,hle⟩
         · exact hR_info.2.2.2.1 rfl
         · rcases hR_info.1 with h02 | hgt
           · have:=congrArg Prod.fst h02;dsimp at this;omega
           · omega
   · have hRcase : (i=0->s=⟨2,by omega⟩)/\(i=0\/DL.T.size < i):=by
      constructor
      · intro hi0;subst hi0;have hs0 : s≠⟨0,by omega⟩:=fun h=>hne00 (by rw [h]);have hs1 : s≠⟨1,by omega⟩:=fun h=>hLeft (Or.inl ⟨rfl,h⟩);fin_cases s
        · exact (hs0 rfl).elim
        · exact (hs1 rfl).elim
        · rfl
      · by_cases hi0:i=0
        · exact Or.inl hi0
        · right;by_contra hle;exact hLeft (Or.inr ⟨by omega,by omega⟩)
     obtain ⟨idxR,hidxR,huniqR⟩:=hbdR_prop.2.2.2.2 i hi s hRcase.1 hRcase.2 hnot;have hidxR_lt:=idxR.2;refine ⟨⟨DL.T.leftBd.length+idxR.1,by omega⟩,?_,fun j hj=>Fin.ext ?_⟩
     · dsimp only;rw [hgetR (DL.T.leftBd.length+idxR.1) (by omega) (by omega)];have : (⟨DL.T.leftBd.length+idxR.1 - DL.T.leftBd.length,by omega⟩ : Fin (DL.T.m16 DR.T).length)=idxR:=Fin.ext (by dsimp only;omega);rw [this];exact hidxR
     · have hjlt:=j.2;have hj':(DL.T.leftBd ++ DL.T.m16 DR.T).get ⟨j.1,hjlt⟩=(i,s):=hj
       by_cases hjL:j.1 < DL.T.leftBd.length
       · exfalso;rw [hgetL j.1 hjL] at hj';have hL_info:=hbdL_prop.2.2.2.1 j.1 hjL;rw [hj'] at hL_info;rcases hRcase.2 with rfl | hgt
         · exact hL_info.2.2.1 (by rw [hRcase.1 rfl])
         · have h1:=hL_info.1;omega
       · rw [hgetR j.1 (by omega) hjlt] at hj';have:=congrArg Fin.val (huniqR ⟨j.1 - DL.T.leftBd.length,by omega⟩ hj');dsimp only at this ⊢;omega
private lemma p166 {v:ℕ} {K:Faces v} (hK:SC K) {Tstar:Finset (p75 K)}
 (hedge2:∀ e:p75 K,(FU.filter (fun t:p76 K=>e.1⊆t.1)).card=2)
 (hTs_leaf:∀ B:Finset (p75 K),B.Nonempty->B⊆Tstar ->∃ t:p76 K,(B.filter (fun e=>e.1⊆t.1)).card=1) :
 ∀ (k:ℕ) (Rem:Finset (p76 K)) (t:p76 K) (a b:Fin v),a≠b->a∈t.1->b∈t.1 ->Rem.card=k->t∈Rem ->(∀ s∈Rem,ReflTransGen (p153 Tstar Rem) t s) ->(∀ e∈Tstar,∀ s∈Rem,∀ hs:e.1⊆s.1,e.1≠{a,b} ->(p151 hedge2 s e hs).choose∈Rem) ->(∀ e∈Tstar,∀ ht:e.1⊆t.1,e.1={a,b} ->(p151 hedge2 t e ht).choose∉Rem) ->Nonempty (p158 Tstar k Rem t a b):=by
 classical
 intro k
 induction k using Nat.strong_induction_on with
 | h k ih=>
  intro Rem t a b hab ha hb hcard htRem hRem_conn hRem_closed hBase_out;obtain ⟨c,hca,hcb,ht_eq⟩:=p152 t hab ha hb
  have hbc_K:({b,c}:FV v)∈K:=hK.2.1 t.1 t.2.1 _ (fun z hz=>by
   simp only [Finset.mem_insert,Finset.mem_singleton] at hz;rw [ht_eq];rcases hz with rfl | rfl <;> simp)
  have hca_K:({c,a}:FV v)∈K:=hK.2.1 t.1 t.2.1 _ (fun z hz=>by
   simp only [Finset.mem_insert,Finset.mem_singleton] at hz;rw [ht_eq];rcases hz with rfl | rfl <;> simp)
  let e₁:p75 K:=⟨{b,c},hbc_K,card_pair hcb.symm⟩;let e₂:p75 K:=⟨{c,a},hca_K,card_pair hca⟩
  have he1_sub : e₁.1⊆t.1:=fun z hz=>by rw [ht_eq];simp [e₁] at hz ⊢;tauto
  have he2_sub : e₂.1⊆t.1:=fun z hz=>by rw [ht_eq];simp [e₂] at hz ⊢;tauto
  have he1_ne_ab:e₁.1≠{a,b}:=fun h=>by
   have : c∈({a,b} : FV v):=h▸(by simp [e₁]);simp [hca,hcb] at this
  have he2_ne_ab:e₂.1≠{a,b}:=fun h=>by
   have : c∈({a,b} : FV v):=h▸(by simp [e₂]);simp [hca,hcb] at this
  have he12_ne:e₁≠e₂:=fun h=>by
   have hv:({b,c}:FV v)={c,a}:=congrArg Subtype.val h
   have : b∈({c,a} : FV v):=by rw [←hv];simp
   simp [hab.symm,hcb.symm] at this
  let t1:=(p151 hedge2 t e₁ he1_sub).choose;let t2:=(p151 hedge2 t e₂ he2_sub).choose;have ht1_ne:t1≠t:=(p151 hedge2 t e₁ he1_sub).choose_spec.2.1;have ht1_all:=(p151 hedge2 t e₁ he1_sub).choose_spec.2.2;have ht2_ne:t2≠t:=(p151 hedge2 t e₂ he2_sub).choose_spec.2.1;have ht2_all:=(p151 hedge2 t e₂ he2_sub).choose_spec.2.2;let Rem1:Finset (p76 K):=if e₁∈Tstar then p154 Tstar (Rem.erase t) t1 else ∅;let Rem2:Finset (p76 K):=if e₂∈Tstar then p154 Tstar (Rem.erase t) t2 else ∅
  have htsComp_sub:∀ s0∈Rem.erase t,p154 Tstar (Rem.erase t) s0⊆Rem.erase t:=by
   intro s0 hs0 x hx
   have hreach : ReflTransGen (p153 Tstar (Rem.erase t)) s0 x:=by simpa [p154] using hx
   induction hreach with
   | refl=>exact hs0
   | tail _ hadj _=>exact hadj.2.1
  have hRem1_sub:Rem1⊆Rem.erase t:=by
   dsimp [Rem1];split_ifs with h1
   · exact htsComp_sub t1 (mem_erase.mpr ⟨ht1_ne,hRem_closed e₁ h1 t htRem he1_sub he1_ne_ab⟩)
   · exact Finset.empty_subset _
  have hRem2_sub:Rem2⊆Rem.erase t:=by
   dsimp [Rem2];split_ifs with h2
   · exact htsComp_sub t2 (mem_erase.mpr ⟨ht2_ne,hRem_closed e₂ h2 t htRem he2_sub he2_ne_ab⟩)
   · exact Finset.empty_subset _
  have hdisj12:Disjoint Rem1 Rem2:=by
   dsimp [Rem1,Rem2];split_ifs with h1 h2
   · exact p157 hedge2 hTs_leaf Rem t e₁ e₂ h1 h2 he12_ne he1_sub he2_sub
   · exact Finset.disjoint_empty_right _
   · exact Finset.disjoint_empty_left _
   · exact Finset.disjoint_empty_left _
  have hcover:Rem=insert t (Rem1∪Rem2):=by
   apply Finset.Subset.antisymm
   · intro s hs
     by_cases hst:s=t
     · subst hst;exact Finset.mem_insert_self _ _
     · refine Finset.mem_insert_of_mem ?_
       have hstep:∀ x:p76 K,ReflTransGen (p153 Tstar Rem) t x ->x≠t->x∈Rem1∪Rem2:=by
        intro x hx
        induction hx with
        | refl=>intro h;exact (h rfl).elim
        | @tail y z hty hadj ihy=>
         intro hzt
         by_cases hyt:y=t
         · subst y;obtain ⟨e,heTs,het,hez⟩:=hadj.2.2
           have hcases:e=e₁\/e=e₂\/e.1={a,b}:=by
            have hsub_t:e.1⊆({a,b,c}:FV v):=ht_eq▸het;have he2:=e.2.2
            by_cases hae:a∈e.1
            · by_cases hbe:b∈e.1
              · right;right
                have hsub : ({a,b} : FV v)⊆e.1:=fun u hu=>by simp at hu;rcases hu with rfl | rfl <;> assumption
                exact (Finset.eq_of_subset_of_card_le hsub (by rw [card_pair hab,he2])).symm
              · right;left;apply Subtype.ext
                have hsub:e.1⊆({c,a}:FV v):=fun u hu=>by
                 have:=hsub_t hu;simp at this ⊢;rcases this with rfl | rfl | rfl
                 · exact Or.inr rfl
                 · exact (hbe hu).elim
                 · exact Or.inl rfl
                exact Finset.eq_of_subset_of_card_le hsub (by rw [card_pair hca,he2])
            · left;apply Subtype.ext
              have hsub:e.1⊆({b,c}:FV v):=fun u hu=>by
               have:=hsub_t hu;simp at this ⊢;rcases this with rfl | rfl | rfl
               · exact (hae hu).elim
               · exact Or.inl rfl
               · exact Or.inr rfl
              exact Finset.eq_of_subset_of_card_le hsub (by rw [card_pair hcb.symm,he2])
           rcases hcases with rfl | rfl | hab_eq
           · rcases ht1_all z hez with rfl | rfl
             · exact (hzt rfl).elim
             · rw [Finset.mem_union];left;dsimp [Rem1];rw [if_pos heTs];exact mem_filter.mpr ⟨Finset.mem_univ _,ReflTransGen.refl⟩
           · rcases ht2_all z hez with rfl | rfl
             · exact (hzt rfl).elim
             · rw [Finset.mem_union];right;dsimp [Rem2];rw [if_pos heTs];exact mem_filter.mpr ⟨Finset.mem_univ _,ReflTransGen.refl⟩
           · exfalso;have hopp_ab:=p151 hedge2 t e het;rcases hopp_ab.choose_spec.2.2 z hez with rfl | rfl
             · exact hzt rfl
             · exact hBase_out e heTs het hab_eq hadj.2.1
         · have hyin:=ihy hyt;have hadj':p153 Tstar (Rem.erase t) y z:=⟨mem_erase.mpr ⟨hyt,hadj.1⟩,mem_erase.mpr ⟨hzt,hadj.2.1⟩,hadj.2.2⟩;rw [Finset.mem_union];rcases Finset.mem_union.mp hyin with hy1 | hy2
           · left;dsimp [Rem1] at hy1 ⊢;split_ifs at hy1 ⊢ with h1
             · rw [p154,mem_filter] at hy1 ⊢;exact ⟨Finset.mem_univ _,hy1.2.tail hadj'⟩
             · simp at hy1
           · right;dsimp [Rem2] at hy2 ⊢;split_ifs at hy2 ⊢ with h2
             · rw [p154,mem_filter] at hy2 ⊢;exact ⟨Finset.mem_univ _,hy2.2.tail hadj'⟩
             · simp at hy2
       exact hstep s (hRem_conn s hs) hst
   · intro s hs;rcases Finset.mem_insert.mp hs with rfl | hu
     · exact htRem
     · rcases Finset.mem_union.mp hu with h1 | h2
       · exact (mem_erase.mp (hRem1_sub h1)).2
       · exact (mem_erase.mp (hRem2_sub h2)).2
  have ht_not12:t∉Rem1∪Rem2:=fun h=>by
   rcases Finset.mem_union.mp h with h1 | h2
   · exact (mem_erase.mp (hRem1_sub h1)).1 rfl
   · exact (mem_erase.mp (hRem2_sub h2)).1 rfl
  have hcard_sum:1+Rem1.card+Rem2.card=k:=by have:=congrArg Finset.card hcover;rw [hcard,card_insert_of_notMem ht_not12,Finset.card_union_of_disjoint hdisj12] at this;omega
  have hDL:Nonempty (p159 Tstar e₁ Rem1 t1 c b):=by
   by_cases h1:e₁∈Tstar
   · have hR1:Rem1=p154 Tstar (Rem.erase t) t1:=if_pos h1
     have hp1:=p160 hedge2 hTs_leaf ha hb hcard htRem hRem_closed hBase_out
      e₁ h1 he1_sub he1_ne_ab c b (by simp [e₁,Finset.pair_comm])
     obtain ⟨D⟩:=ih Rem1.card (hR1▸hp1.1) Rem1 t1 c b hcb hp1.2.2.1 hp1.2.2.2.1 rfl (hR1▸hp1.2.1)
      (hR1▸hp1.2.2.2.2.1) (hR1▸hp1.2.2.2.2.2.1) (hR1▸hp1.2.2.2.2.2.2)
     refine ⟨{
      T:=.node D.l D.r
      nC:=D.nodeTri
      cvC:=D.cv
      hsz:=D.hsz
      hmem:=fun i hi=>D.hmem i (D.hsz▸hi)
      hsurj:=fun s hs=>let ⟨i,hi,heq⟩:=D.hsurj s hs;⟨i,by change i < 1+D.l.size+D.r.size;rw [D.hsz];exact hi,heq⟩
      hinj:=fun i hi j hj heq=>D.hinj i (D.hsz▸hi) j (D.hsz▸hj) heq
      htris:=fun i hi=>D.htris i (D.hsz▸hi)
      hleaf:=fun h=>by cases h
      hnode:=fun l' r' heq=>by cases heq;exact ⟨h1,D,rfl,rfl,rfl,rfl⟩
     }⟩
   · have hR1:Rem1=∅:=if_neg h1
     exact ⟨{
      T:=.leaf
      nC:=fun _=>t
      cvC:=fun _ _=>a
      hsz:=by simp [p144.size,hR1]
      hmem:=fun i hi=>by simp [p144.size] at hi
      hsurj:=fun s hs=>by simp [hR1] at hs
      hinj:=fun i hi=>by simp [p144.size] at hi
      htris:=fun i hi=>by simp [p144.size] at hi
      hleaf:=fun _=>h1
      hnode:=fun _ _ h=>by cases h
     }⟩
  have hDR:Nonempty (p159 Tstar e₂ Rem2 t2 a c):=by
   by_cases h2:e₂∈Tstar
   · have hR2:Rem2=p154 Tstar (Rem.erase t) t2:=if_pos h2
     have hp2:=p160 hedge2 hTs_leaf ha hb hcard htRem hRem_closed hBase_out
      e₂ h2 he2_sub he2_ne_ab a c (by simp [e₂,Finset.pair_comm])
     obtain ⟨D⟩:=ih Rem2.card (hR2▸hp2.1) Rem2 t2 a c hca.symm hp2.2.2.1 hp2.2.2.2.1 rfl (hR2▸hp2.2.1)
      (hR2▸hp2.2.2.2.2.1) (hR2▸hp2.2.2.2.2.2.1) (hR2▸hp2.2.2.2.2.2.2)
     refine ⟨{
      T:=.node D.l D.r
      nC:=D.nodeTri
      cvC:=D.cv
      hsz:=D.hsz
      hmem:=fun i hi=>D.hmem i (D.hsz▸hi)
      hsurj:=fun s hs=>let ⟨i,hi,heq⟩:=D.hsurj s hs;⟨i,by change i < 1+D.l.size+D.r.size;rw [D.hsz];exact hi,heq⟩
      hinj:=fun i hi j hj heq=>D.hinj i (D.hsz▸hi) j (D.hsz▸hj) heq
      htris:=fun i hi=>D.htris i (D.hsz▸hi)
      hleaf:=fun h=>by cases h
      hnode:=fun l' r' heq=>by cases heq;exact ⟨h2,D,rfl,rfl,rfl,rfl⟩
     }⟩
   · have hR2:Rem2=∅:=if_neg h2
     exact ⟨{
      T:=.leaf
      nC:=fun _=>t
      cvC:=fun _ _=>a
      hsz:=by simp [p144.size,hR2]
      hmem:=fun i hi=>by simp [p144.size] at hi
      hsurj:=fun s hs=>by simp [hR2] at hs
      hinj:=fun i hi=>by simp [p144.size] at hi
      htris:=fun i hi=>by simp [p144.size] at hi
      hleaf:=fun _=>h2
      hnode:=fun _ _ h=>by cases h
     }⟩
  obtain ⟨DL⟩:=hDL;obtain ⟨DR⟩:=hDR
  have hk_eq : 1+DL.T.size+DR.T.size=k:=by rw [DL.hsz,DR.hsz];exact hcard_sum
  let nodeTri:ℕ->p76 K:=fun i=>if i=0 then t else if i ≤ DL.T.size then DL.nC (i - 1) else DR.nC (i - 1 - DL.T.size)
  let cv:ℕ->Fin 3->Fin v:=fun i s=>
   if i=0 then (if s.1=0 then a else if s.1=1 then b else c)
   else if i ≤ DL.T.size then DL.cvC (i - 1) s
   else DR.cvC (i - 1 - DL.T.size) s
  refine ⟨{
   l:=DL.T
   r:=DR.T
   hsz:=hk_eq
   nodeTri:=nodeTri
   cv:=cv
   hnt0:=by simp [nodeTri]
   ha0:=by simp [cv]
   hb0:=by simp [cv]
   hmem:=fun i hi=>by
    dsimp [nodeTri];split_ifs with h0 hL
    · exact htRem
    · exact (mem_erase.mp (hRem1_sub (DL.hmem (i - 1) (by omega)))).2
    · exact (mem_erase.mp (hRem2_sub (DR.hmem (i - 1 - DL.T.size) (by omega)))).2
   hsurj:=fun s hs=>by
    rw [hcover] at hs;rcases Finset.mem_insert.mp hs with rfl | hu
    · exact ⟨0,by omega,by simp [nodeTri]⟩
    · rcases Finset.mem_union.mp hu with h1 | h2
      · obtain ⟨i,hi,rfl⟩:=DL.hsurj s h1;exact ⟨i+1,by omega,by simp [nodeTri,show i+1 ≤ DL.T.size by omega]⟩
      · obtain ⟨i,hi,rfl⟩:=DR.hsurj s h2
        exact ⟨i+1+DL.T.size,by omega,by
         dsimp only [nodeTri]
         rw [if_neg (by omega),if_neg (by omega),show i+1+DL.T.size - 1 - DL.T.size=i by omega]⟩
   hinj:=fun i hi j hj heq=>by
    dsimp [nodeTri] at heq;split_ifs at heq with hi0 hiL hj0 hjL hj0' hjL' hj0'' hjL''
    · omega
    · exact ((mem_erase.mp (hRem1_sub (DL.hmem (j - 1) (by omega)))).1 heq.symm).elim
    · exact ((mem_erase.mp (hRem2_sub (DR.hmem (j - 1 - DL.T.size) (by omega)))).1 heq.symm).elim
    · exact ((mem_erase.mp (hRem1_sub (DL.hmem (i - 1) (by omega)))).1 heq).elim
    · have:=DL.hinj (i - 1) (by omega) (j - 1) (by omega) heq;omega
    · exact (Finset.disjoint_left.mp hdisj12 (DL.hmem (i - 1) (by omega)) (heq▸DR.hmem (j - 1 - DL.T.size) (by omega))).elim
    · exact ((mem_erase.mp (hRem2_sub (DR.hmem (i - 1 - DL.T.size) (by omega)))).1 heq).elim
    · exact (Finset.disjoint_left.mp hdisj12 (heq.symm▸DL.hmem (j - 1) (by omega)) (DR.hmem (i - 1 - DL.T.size) (by omega))).elim
    · have:=DR.hinj (i - 1 - DL.T.size) (by omega) (j - 1 - DL.T.size) (by omega) heq;omega
   htris:=fun i hi=>by
    by_cases hi0:i=0
    · subst hi0;simp [nodeTri,cv,ht_eq,hab,hcb.symm,hca]
    · by_cases hiL:i ≤ DL.T.size
      · simpa [nodeTri,cv,hi0,hiL] using DL.htris (i - 1) (by omega)
      · simpa [nodeTri,cv,hi0,hiL] using DR.htris (i - 1 - DL.T.size) (by omega)
   hglue_ok:=p161 DL DR
   hglue_comp:=p162 hedge2 hab hca hcb ht_eq rfl rfl ht1_all ht2_all
    hRem1_sub hRem2_sub hdisj12 (fun h1=>if_pos h1) hBase_out DL DR hk_eq
   hbd:=p165 rfl rfl DL DR hk_eq
  }⟩
private lemma p167 {v:ℕ} {K:Faces v} (hK:SC K)
 (hloc:LE 2 (RK K))
 (Tstar:Finset (p75 K))
 {n m:ℕ} (h2m:2*m=n+2) (hn_pos:1 ≤ n)
 (tr:p144) (htr:tr.size=n)
 (nodeTri:ℕ->p76 K) (cv:ℕ->Fin 3->Fin v)
 (htris : ∀ i < n,(nodeTri i).1={cv i ⟨0,by omega⟩,cv i ⟨1,by omega⟩,cv i ⟨2,by omega⟩} /\cv i ⟨0,by omega⟩≠cv i ⟨1,by omega⟩ /\cv i ⟨1,by omega⟩≠cv i ⟨2,by omega⟩ /\cv i ⟨2,by omega⟩≠cv i ⟨0,by omega⟩)
 (hsurj_tri:∀ s∈(FU:Finset (p76 K)),∃ i < n,nodeTri i=s)
 (hglue_ok:∀ p q,(p,q)∈tr.m25->cv p.1 p.2=cv q.1 q.2)
 (hglue_comp:∀ e∈Tstar,∀ i < n,∀ j < n,i≠j->e.1⊆(nodeTri i).1->e.1⊆(nodeTri j).1 ->∀ c₁ c₂:Fin 3,cv i c₁∈e.1->cv i c₁=cv j c₂ ->((i,c₁),(j,c₂))∈tr.m25\/((j,c₂),(i,c₁))∈tr.m25)
 (W:p147 m v)
 (hvert_eq:∀ j:Fin (2*m),W.vert j=cv (tr.m30 htr h2m hn_pos j).1.1 (tr.m30 htr h2m hn_pos j).2)
 (hnext_vert:∀ j:Fin (2*m),cv (tr.m30 htr h2m hn_pos j).1.1 (p145 (tr.m30 htr h2m hn_pos j).2) =W.vert ⟨(j.1+1) % (2*m),mod_lt _ (by omega)⟩)
 (hbdSide_uniq:∀ (i:Fin n) (s:Fin 3),({cv i.1 s,cv i.1 (p145 s)}:FV v)∉Finset.image Subtype.val Tstar ->∃! j:Fin (2*m),tr.m30 htr h2m hn_pos j=(i,s))
 (htri_side:∀ (i:Fin n) (e:p75 K),e.1⊆(nodeTri i.1).1 ->∃! s:Fin 3,({cv i.1 s,cv i.1 (p145 s)}:FV v)=e.1) :
 ∀ p q:Fin n×Fin 3,p149 tr htr h2m hn_pos W.π W.ori p q↔cv p.1.1 p.2=cv q.1.1 q.2:=by
 classical
 intro p q;constructor
 · intro hrel
   induction hrel with
   | rel x y hstep=>
    rcases hstep with htree | ⟨j,hbd_step⟩
    · exact hglue_ok (x.1.1,x.2) (y.1.1,y.2) htree
    · have hc:=W.compat j;dsimp only at hbd_step hc;split_ifs at hbd_step hc with hori
      · rcases hbd_step with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact (hvert_eq j).symm.trans (hc.1.trans (hnext_vert (W.π j)).symm)
        · exact (hnext_vert j).trans (hc.2.trans (hvert_eq (W.π j)))
      · rcases hbd_step with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact (hvert_eq j).symm.trans (hc.1.trans (hvert_eq (W.π j)))
        · exact (hnext_vert j).trans (hc.2.trans (hnext_vert (W.π j)).symm)
   | refl _=>rfl
   | symm _ _ _ ih=>exact ih.symm
   | trans _ _ _ _ _ ih1 ih2=>exact ih1.trans ih2
 · intro hpeq;set u:=cv p.1.1 p.2
   have hu_p:u∈(nodeTri p.1.1).1:=by rw [(htris p.1.1 p.1.2).1];change cv p.1.1 p.2∈_;generalize p.2=c;fin_cases c <;> simp
   have hu_q:u∈(nodeTri q.1.1).1:=by rw [(htris q.1.1 q.1.2).1,hpeq];generalize q.2=c;fin_cases c <;> simp
   have hsame_tri:∀ (i:Fin n) (c₁ c₂:Fin 3),cv i.1 c₁=cv i.1 c₂->c₁=c₂:=by
    intro i c₁ c₂ h;have ht:=htris i.1 i.2;fin_cases c₁ <;> fin_cases c₂
    · rfl
    · exact (ht.2.1 h).elim
    · exact (ht.2.2.2 h.symm).elim
    · exact (ht.2.1 h.symm).elim
    · rfl
    · exact (ht.2.2.1 h).elim
    · exact (ht.2.2.2 h).elim
    · exact (ht.2.2.1 h.symm).elim
    · rfl
   have hadj_rel:∀ (w:Fin v) (hw:w≠u) (i₁ i2:Fin n) (c₁ c₂:Fin 3),cv i₁.1 c₁=u->cv i2.1 c₂=u->w∈(nodeTri i₁.1).1->w∈(nodeTri i2.1).1 ->p149 tr htr h2m hn_pos W.π W.ori (i₁,c₁) (i2,c₂):=by
    intro w hw i₁ i2 c₁ c₂ h1u h2u h1w h2w
    by_cases hi12:i₁=i2
    · subst hi12;rw [hsame_tri i₁ c₁ c₂ (h1u.trans h2u.symm)];exact EqvGen.refl _
    · have hu1:u∈(nodeTri i₁.1).1:=by
       rw [(htris i₁.1 i₁.2).1,←h1u];fin_cases c₁ <;> simp
      have hu2:u∈(nodeTri i2.1).1:=by rw [(htris i2.1 i2.2).1,←h2u];fin_cases c₂ <;> simp
      have heK:({u,w}:FV v)∈K:=hK.2.1 _ (nodeTri i₁.1).2.1 _ (fun z hz=>by
       simp only [Finset.mem_insert,Finset.mem_singleton] at hz;rcases hz with rfl | rfl <;> assumption)
      let e:p75 K:=⟨{u,w},heK,card_pair hw.symm⟩
      have he1 : e.1⊆(nodeTri i₁.1).1:=fun z hz=>by simp [e] at hz;rcases hz with rfl | rfl <;> assumption
      have he2 : e.1⊆(nodeTri i2.1).1:=fun z hz=>by simp [e] at hz;rcases hz with rfl | rfl <;> assumption
      by_cases heTs:e∈Tstar
      · rcases hglue_comp e heTs i₁.1 i₁.2 i2.1 i2.2 (Fin.val_ne_of_ne hi12) he1 he2 c₁ c₂ (by rw [h1u];simp [e]) (h1u.trans h2u.symm) with h | h
        · exact EqvGen.rel _ _ (Or.inl h)
        · exact EqvGen.symm _ _ (EqvGen.rel _ _ (Or.inl h))
      · have hnot_img:e.1∉Finset.image Subtype.val Tstar:=fun hm=>by
         obtain ⟨e',he'Ts,he'eq⟩:=Finset.mem_image.mp hm;exact heTs (Subtype.ext he'eq▸he'Ts)
        obtain ⟨s₁,hs1eq,_⟩:=htri_side i₁ e he1;obtain ⟨s₂,hs2eq,_⟩:=htri_side i2 e he2;obtain ⟨j₁,hj1eq,_⟩:=hbdSide_uniq i₁ s₁ (by rw [hs1eq];exact hnot_img);obtain ⟨j2,hj2eq,_⟩:=hbdSide_uniq i2 s₂ (by rw [hs2eq];exact hnot_img)
        have hj12_ne:j₁≠j2:=fun h=>hi12 (by
         have:=congrArg (fun x=>(tr.m30 htr h2m hn_pos x).1) h
         rw [hj1eq,hj2eq] at this;exact this)
        have h1e : ({W.vert j₁,W.vert ⟨(j₁.1+1) % (2*m),mod_lt _ (by omega)⟩} : FV v)=e.1:=by rw [hvert_eq j₁,←hnext_vert j₁,hj1eq];exact hs1eq
        have h2e : ({W.vert j2,W.vert ⟨(j2.1+1) % (2*m),mod_lt _ (by omega)⟩} : FV v)=e.1:=by rw [hvert_eq j2,←hnext_vert j2,hj2eq];exact hs2eq
        have hπj1:W.π j₁=j2:=((W.simple j₁ j2 (h1e.trans h2e.symm)).resolve_left hj12_ne.symm).symm
        have hc1_cases:c₁=s₁\/c₁=p145 s₁:=by
         have hu_in:cv i₁.1 c₁∈({cv i₁.1 s₁,cv i₁.1 (p145 s₁)}:FV v):=by rw [h1u,hs1eq];simp [e]
         simp only [Finset.mem_insert,Finset.mem_singleton] at hu_in;rcases hu_in with h | h
         · exact Or.inl (hsame_tri i₁ c₁ s₁ h)
         · exact Or.inr (hsame_tri i₁ c₁ (p145 s₁) h)
        have hc2_cases:c₂=s₂\/c₂=p145 s₂:=by
         have hu_in:cv i2.1 c₂∈({cv i2.1 s₂,cv i2.1 (p145 s₂)}:FV v):=by rw [h2u,hs2eq];simp [e]
         simp only [Finset.mem_insert,Finset.mem_singleton] at hu_in;rcases hu_in with h | h
         · exact Or.inl (hsame_tri i2 c₂ s₂ h)
         · exact Or.inr (hsame_tri i2 c₂ (p145 s₂) h)
        have hcomp_j:=W.compat j₁
        have hne_s1:cv i₁.1 s₁≠cv i₁.1 (p145 s₁):=by have:=W.m31 j₁;rw [hvert_eq j₁,←hnext_vert j₁,hj1eq] at this;exact this
        refine EqvGen.rel _ _ (Or.inr ⟨j₁,?_⟩);dsimp only at hcomp_j ⊢;rw [hj1eq,hπj1,hj2eq];split_ifs at hcomp_j ⊢ with hori
        · have h1v:cv i₁.1 s₁=cv i2.1 (p145 s₂):=by
           have:=hcomp_j.1;rw [hvert_eq j₁,←hnext_vert (W.π j₁),hπj1,hj1eq,hj2eq] at this;exact this
          have h2v:cv i₁.1 (p145 s₁)=cv i2.1 s₂:=by have:=hcomp_j.2;rw [←hnext_vert j₁,hvert_eq (W.π j₁),hπj1,hj1eq,hj2eq] at this;exact this
          rcases hc1_cases with rfl | rfl <;> rcases hc2_cases with rfl | rfl
          · exact (hne_s1 (h1u.trans (h2u.symm.trans h2v.symm))).elim
          · exact Or.inl ⟨rfl,rfl⟩
          · exact Or.inr ⟨rfl,rfl⟩
          · exact (hne_s1 (h1v.trans (h2u.trans h1u.symm))).elim
        · have h1v:cv i₁.1 s₁=cv i2.1 s₂:=by
           have:=hcomp_j.1;rw [hvert_eq j₁,hvert_eq (W.π j₁),hπj1,hj1eq,hj2eq] at this;exact this
          have h2v:cv i₁.1 (p145 s₁)=cv i2.1 (p145 s₂):=by have:=hcomp_j.2;rw [←hnext_vert j₁,←hnext_vert (W.π j₁),hπj1,hj1eq,hj2eq] at this;exact this
          rcases hc1_cases with rfl | rfl <;> rcases hc2_cases with rfl | rfl
          · exact Or.inl ⟨rfl,rfl⟩
          · exact (hne_s1 (h1u.trans (h2u.symm.trans h2v.symm))).elim
          · exact (hne_s1 (h1v.trans (h2u.trans h1u.symm))).elim
          · exact Or.inr ⟨rfl,rfl⟩
   let Nbr:=FU.filter (fun w:Fin v=>w≠u/\({u,w}:FV v)∈K);obtain ⟨_,hlink_conn⟩:=p106 hK hloc u Nbr (fun w=>by simp [Nbr]);let eN:Fin Nbr.card ≃ Nbr:=(equivFinOfCardEq (card_coe Nbr)).symm
   have hp_er : ((nodeTri p.1.1).1.erase u).card=2:=by rw [card_erase_of_mem hu_p,(nodeTri p.1.1).2.2]
   have hq_er : ((nodeTri q.1.1).1.erase u).card=2:=by rw [card_erase_of_mem hu_q,(nodeTri q.1.1).2.2]
   obtain ⟨a,ha⟩:=card_pos.mp (by omega : 0 < ((nodeTri p.1.1).1.erase u).card);obtain ⟨b,hb⟩:=card_pos.mp (by omega : 0 < ((nodeTri q.1.1).1.erase u).card)
   have haN:a∈Nbr:=mem_filter.mpr ⟨Finset.mem_univ _,(mem_erase.mp ha).1,
    hK.2.1 _ (nodeTri p.1.1).2.1 _ (fun z hz=>by
     simp at hz;rcases hz with rfl | rfl
     · exact hu_p
     · exact (mem_erase.mp ha).2)⟩
   have hbN:b∈Nbr:=mem_filter.mpr ⟨Finset.mem_univ _,(mem_erase.mp hb).1,
    hK.2.1 _ (nodeTri q.1.1).2.1 _ (fun z hz=>by
     simp at hz;rcases hz with rfl | rfl
     · exact hu_q
     · exact (mem_erase.mp hb).2)⟩
   obtain ⟨len,ws,hws,hw0,hwn⟩:=hlink_conn eN (eN.symm ⟨a,haN⟩) (eN.symm ⟨b,hbN⟩)
   have hwalk:∀ r ≤ len,∀ (q':Fin n×Fin 3),cv q'.1.1 q'.2=u->(eN (ws r)).1∈(nodeTri q'.1.1).1 ->p149 tr htr h2m hn_pos W.π W.ori p q':=by
    intro r
    induction r with
    | zero=>
     intro _ q' hq'u hq'w
     have haeq : (eN (ws 0)).1=a:=by rw [hw0];simp
     rw [haeq] at hq'w;exact hadj_rel a (mem_erase.mp ha).1 p.1 q'.1 p.2 q'.2 rfl hq'u (mem_erase.mp ha).2 hq'w
    | succ r ihr=>
     intro hr q' hq'u hq'w
     by_cases heq:ws (r+1)=ws r
     · exact ihr (by omega) q' hq'u (heq▸hq'w)
     · have hmemL:=hws r (by omega);change insert u (({ws r,ws (r+1)}:Finset (Fin Nbr.card)).image (fun j=>(eN j).1))∈K at hmemL;set w1:=(eN (ws r)).1;set w2:=(eN (ws (r+1))).1;have hw1u:w1≠u:=(mem_filter.mp (eN (ws r)).2).2.1;have hw2u:w2≠u:=(mem_filter.mp (eN (ws (r+1))).2).2.1;have hw12:w1≠w2:=fun h=>heq (eN.injective (Subtype.ext h)).symm
       have htri_mem : ({u,w1,w2} : FV v)∈K:=by convert hmemL using 1;ext z;simp [w1,w2]
       have hcard3:({u,w1,w2}:FV v).card=3:=by rw [card_insert_of_notMem (by simp [hw1u.symm,hw2u.symm]),card_pair hw12]
       let tmid:p76 K:=⟨{u,w1,w2},htri_mem,hcard3⟩;obtain ⟨imid,himid,hmid_eq⟩:=hsurj_tri tmid (Finset.mem_univ _)
       have hu_mid : u∈(nodeTri imid).1:=by rw [hmid_eq];simp [tmid]
       rw [(htris imid himid).1] at hu_mid
       have hcmid:∃ c_mid:Fin 3,cv imid c_mid=u:=by
        simp only [Finset.mem_insert,Finset.mem_singleton] at hu_mid;rcases hu_mid with h | h | h
        · exact ⟨⟨0,by omega⟩,h.symm⟩
        · exact ⟨⟨1,by omega⟩,h.symm⟩
        · exact ⟨⟨2,by omega⟩,h.symm⟩
       obtain ⟨c_mid,hc_mid⟩:=hcmid;have h1:=ihr (by omega) (⟨imid,himid⟩,c_mid) hc_mid (by rw [hmid_eq];simp [tmid]);have h2:=hadj_rel w2 hw2u ⟨imid,himid⟩ q'.1 c_mid q'.2 hc_mid hq'u (by rw [hmid_eq];simp [tmid]) hq'w;exact EqvGen.trans _ _ _ h1 h2
   have hbeq : (eN (ws len)).1=b:=by rw [hwn];simp
   exact hwalk len le_rfl q hpeq.symm (hbeq.symm▸(mem_erase.mp hb).2)
private lemma p168 {v:ℕ} {K:Faces v} (hK:SC K)
 (hv:0 < v) (hconn:∀ a b:Fin v,p70 K a b)
 (hloc:LE 2 (RK K)) :
 let n:=Nat.card (p76 K);let m:=n / 2+1
 1 ≤ n/\2*m=n+2/\m ≤ v+(Nat.card (p75 K)+2 - n - v) /\
 ∃ (tr:p144) (htr:tr.size=n) (W:p147 m v) (φ:Fin n×Fin 3->Fin v),FSJ φ /\
  (∀ p q,p149 tr htr (by
   have h3n:=(p141 hK hv hloc).2.2.2.1;omega) (by
   have h4:=(p141 hK hv hloc).2.2.2.2;omega) W.π W.ori p q↔φ p=φ q) /\
  (∀ t:p76 K,∃ i:Fin n,t.1={φ (i,⟨0,by omega⟩),φ (i,⟨1,by omega⟩),φ (i,⟨2,by omega⟩)}) /\
  (∀ i : Fin n,({φ (i,⟨0,by omega⟩),φ (i,⟨1,by omega⟩),φ (i,⟨2,by omega⟩)} : FV v)∈K /\({φ (i,⟨0,by omega⟩),φ (i,⟨1,by omega⟩),φ (i,⟨2,by omega⟩)} : FV v).card=3):=by
 classical
 intro n m;obtain ⟨hdim2,hedge2,hpure,h3n2E,hn_ge4⟩:=p141 hK hv hloc;obtain ⟨Tstar,hTs_card,hTs_conn,hTs_leaf,hEuler_lo⟩:=p142 hK hv hconn hloc
 have hn_pos : 1 ≤ n:=by omega
 have h2m : 2*m=n+2:=by omega
 have hm_pos : 1 ≤ m:=by omega
 have hm_le : m ≤ v+(Nat.card (p75 K)+2 - n - v):=by omega
 have hex_e0:∃ e₀:p75 K,e₀∉Tstar:=by by_contra hall;push Not at hall;have huniv:Tstar=FU:=Finset.eq_univ_iff_forall.mpr hall;have:=congrArg Finset.card huniv;rw [card_univ,←card_eq_fintype_card] at this;omega
 obtain ⟨e₀,he0_notTs⟩:=hex_e0;obtain ⟨a0,b0,hab0,he0_eq⟩:=card_eq_two.mp e₀.2.2;obtain ⟨t₀,ht0_f⟩:=card_pos.mp (by rw [hedge2 e₀];norm_num : 0 < (FU.filter (fun t : p76 K=>e₀.1⊆t.1)).card);have ht0_sub:e₀.1⊆t₀.1:=(mem_filter.mp ht0_f).2;have ha0 : a0∈t₀.1:=ht0_sub (by rw [he0_eq];simp);have hb0 : b0∈t₀.1:=ht0_sub (by rw [he0_eq];simp)
 have huniv_conn:∀ s∈(FU:Finset (p76 K)),ReflTransGen (p153 Tstar FU) t₀ s:=by
  intro s _;by_contra hnot;let A:=p154 Tstar FU t₀;have hAne:A.Nonempty:=⟨t₀,mem_filter.mpr ⟨Finset.mem_univ _,ReflTransGen.refl⟩⟩
  have hAnu:A≠FU:=fun h=>hnot (by
   have hs:s∈A:=h.symm▸Finset.mem_univ s
   exact (mem_filter.mp hs).2)
  obtain ⟨e,heTs,t1,ht1A,t2,ht2NA,h1,h2⟩:=hTs_conn A hAne hAnu
  have hr1 : ReflTransGen (p153 Tstar FU) t₀ t1:=by simpa [A,p154] using ht1A
  have hr2:ReflTransGen (p153 Tstar FU) t₀ t2:=hr1.tail ⟨Finset.mem_univ _,Finset.mem_univ _,e,heTs,h1,h2⟩;exact ht2NA (by simpa [A,p154] using hr2)
 obtain ⟨D⟩:=
  p166 hK hedge2 hTs_leaf n FU t₀ a0 b0 hab0 ha0 hb0
   (by rw [card_univ,←card_eq_fintype_card]) (Finset.mem_univ _) huniv_conn
   (fun _ _ _ _ _ _=>Finset.mem_univ _)
   (fun e heTs _ hab_eq=>(he0_notTs (Subtype.ext (he0_eq.trans hab_eq.symm)▸heTs)).elim)
 let tr:p144:=.node D.l D.r;have htr:tr.size=n:=D.hsz;let φ:Fin n×Fin 3->Fin v:=fun p=>D.cv p.1.1 p.2
 have hbd_len:(p144.bdSides D.l D.r).length=n+1:=by rw [p144.m19];have:=D.hsz;omega
 have hbd_pos : 0 < (p144.bdSides D.l D.r).length:=by omega
 have hbdP:=D.hbd hbd_pos;dsimp only at hbdP;have hrootBd_eq : tr.m21=(0,⟨0,by omega⟩) :: p144.bdSides D.l D.r:=rfl;let bdSide (j:Fin (2*m)):Fin n×Fin 3:=tr.m30 htr h2m hn_pos j
 have hbdSide_0 : bdSide ⟨0,by omega⟩=(⟨0,hn_pos⟩,⟨0,by omega⟩):=by apply Prod.ext <;> simp [bdSide,p144.m30,hrootBd_eq]
 have hbdSide_succ:∀ (idx:ℕ) (hidx:idx < (p144.bdSides D.l D.r).length),
  let p:=(p144.bdSides D.l D.r).get ⟨idx,hidx⟩
  (bdSide ⟨idx+1,by omega⟩).1.1=p.1/\(bdSide ⟨idx+1,by omega⟩).2=p.2:=fun idx hidx=>by
  simp [bdSide,p144.m30,hrootBd_eq]
 let vert (j:Fin (2*m)):Fin v:=φ (bdSide j)
 have hnext_vert:∀ j:Fin (2*m),D.cv (bdSide j).1.1 (p145 (bdSide j).2) =vert ⟨(j.1+1) % (2*m),mod_lt _ (by omega)⟩:=by
  intro j;have hjlt:=j.2
  by_cases hj0:j.1=0
  · have hj_eq : j=⟨0,by omega⟩:=Fin.ext hj0
    have hmod : (j.1+1) % (2*m)=1:=by rw [hj0,zero_add];exact mod_eq_of_lt (by omega)
    have hs1:=hbdSide_succ 0 hbd_pos
    calc D.cv (bdSide j).1.1 (p145 (bdSide j).2)
          =D.cv (bdSide ⟨0,by omega⟩).1.1 (p145 (bdSide ⟨0,by omega⟩).2):=by rw [hj_eq]
     _=D.cv 0 ⟨1,by omega⟩:=by rw [hbdSide_0];rfl
     _=b0:=D.hb0
     _=D.cv ((p144.bdSides D.l D.r).get ⟨0,hbd_pos⟩).1 ((p144.bdSides D.l D.r).get ⟨0,hbd_pos⟩).2:=hbdP.1.symm
     _=D.cv (bdSide ⟨1,by omega⟩).1.1 (bdSide ⟨1,by omega⟩).2:=by rw [←hs1.1,←hs1.2]
     _=vert ⟨(j.1+1) % (2*m),mod_lt _ (by omega)⟩:=congrArg vert (Fin.ext hmod.symm)
  · by_cases hlast:j.1+1=2*m
    · have hmod : (j.1+1) % (2*m)=0:=by rw [hlast,mod_self]
      have hj_eq : j=⟨((p144.bdSides D.l D.r).length - 1)+1,by omega⟩:=Fin.ext (by dsimp only;omega);have hs:=hbdSide_succ ((p144.bdSides D.l D.r).length - 1) (by omega)
      calc D.cv (bdSide j).1.1 (p145 (bdSide j).2)
            =D.cv (bdSide ⟨((p144.bdSides D.l D.r).length - 1)+1,by omega⟩).1.1
             (p145 (bdSide ⟨((p144.bdSides D.l D.r).length - 1)+1,by omega⟩).2):=
             congrArg (fun x=>D.cv (bdSide x).1.1 (p145 (bdSide x).2)) hj_eq
       _=D.cv ((p144.bdSides D.l D.r).get ⟨(p144.bdSides D.l D.r).length - 1,by omega⟩).1
            (p145 ((p144.bdSides D.l D.r).get ⟨(p144.bdSides D.l D.r).length - 1,by omega⟩).2):=by
            rw [hs.1,hs.2]
       _=a0:=hbdP.2.1
       _=D.cv 0 ⟨0,by omega⟩:=D.ha0.symm
       _=vert ⟨0,by omega⟩:=by change D.cv 0 ⟨0,by omega⟩=D.cv (bdSide ⟨0,by omega⟩).1.1 (bdSide ⟨0,by omega⟩).2;rw [hbdSide_0]
       _=vert ⟨(j.1+1) % (2*m),mod_lt _ (by omega)⟩:=congrArg vert (Fin.ext hmod.symm)
    · obtain ⟨k,hk⟩ : ∃ k : ℕ,j.1=k+1:=⟨j.1 - 1,by omega⟩
      have hmod : (j.1+1) % (2*m)=(k+1)+1:=by rw [mod_eq_of_lt (by omega),hk]
      have hj_eq : j=⟨k+1,by omega⟩:=Fin.ext hk;have hs1:=hbdSide_succ k (by omega);have hs2:=hbdSide_succ (k+1) (by omega)
      calc D.cv (bdSide j).1.1 (p145 (bdSide j).2)
            =D.cv (bdSide ⟨k+1,by omega⟩).1.1 (p145 (bdSide ⟨k+1,by omega⟩).2):=congrArg (fun x=>D.cv (bdSide x).1.1 (p145 (bdSide x).2)) hj_eq
       _=D.cv ((p144.bdSides D.l D.r).get ⟨k,by omega⟩).1
            (p145 ((p144.bdSides D.l D.r).get ⟨k,by omega⟩).2):=by rw [hs1.1,hs1.2]
       _=D.cv ((p144.bdSides D.l D.r).get ⟨k+1,by omega⟩).1
            ((p144.bdSides D.l D.r).get ⟨k+1,by omega⟩).2:=hbdP.2.2.1 k (by omega)
       _=D.cv (bdSide ⟨(k+1)+1,by omega⟩).1.1 (bdSide ⟨(k+1)+1,by omega⟩).2:=by rw [←hs2.1,←hs2.2]
       _=vert ⟨(j.1+1) % (2*m),mod_lt _ (by omega)⟩:=congrArg vert (Fin.ext hmod.symm)
 have hside_edge:∀ j:Fin (2*m),
  let j1 : Fin (2*m):=⟨(j.1+1) % (2*m),mod_lt _ (by omega)⟩
  vert j≠vert j1 /\
  ({vert j,vert j1}:FV v)⊆(D.nodeTri (bdSide j).1.1).1 /\
  ({vert j,vert j1}:FV v)∈K /\
  ({vert j,vert j1}:FV v)∉Finset.image Subtype.val Tstar:=by
  intro j;have hjlt:=j.2;set j1 : Fin (2*m):=⟨(j.1+1) % (2*m),mod_lt _ (by omega)⟩;have hv1:vert j1=D.cv (bdSide j).1.1 (p145 (bdSide j).2):=(hnext_vert j).symm;have htr_j:=D.htris (bdSide j).1.1 (bdSide j).1.2
  have hne:vert j≠vert j1:=by
   rw [hv1];change D.cv (bdSide j).1.1 (bdSide j).2≠D.cv (bdSide j).1.1 (p145 (bdSide j).2);generalize (bdSide j).2=s;fin_cases s
   · exact htr_j.2.1
   · exact htr_j.2.2.1
   · exact htr_j.2.2.2
  have hsub:({vert j,vert j1}:FV v)⊆(D.nodeTri (bdSide j).1.1).1:=by
   rw [hv1,htr_j.1];intro z hz;simp only [Finset.mem_insert,Finset.mem_singleton] at hz;change z=D.cv (bdSide j).1.1 (bdSide j).2\/z=D.cv (bdSide j).1.1 (p145 (bdSide j).2) at hz;generalize (bdSide j).2=s at hz;rcases s with ⟨sv,hsv⟩;interval_cases sv <;> rcases hz with rfl | rfl
   · exact Finset.mem_insert_self _ _
   · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
   · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
   · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
   · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
   · rw [p146 (by omega) (by omega)];exact Finset.mem_insert_self _ _
  have hmemK:({vert j,vert j1}:FV v)∈K:=hK.2.1 _ (D.nodeTri (bdSide j).1.1).2.1 _ hsub
  have hnotTs:({vert j,vert j1}:FV v)∉Finset.image Subtype.val Tstar:=by
   rw [hv1]
   by_cases hj0:j.1=0
   · have hj_eq : j=⟨0,by omega⟩:=Fin.ext hj0;rw [hj_eq];change ({D.cv (bdSide ⟨0,by omega⟩).1.1 (bdSide ⟨0,by omega⟩).2,D.cv (bdSide ⟨0,by omega⟩).1.1 (p145 (bdSide ⟨0,by omega⟩).2)} : FV v)∉_;rw [hbdSide_0];change ({D.cv 0 ⟨0,by omega⟩,D.cv 0 ⟨1,by omega⟩} : FV v)∉Finset.image Subtype.val Tstar;rw [D.ha0,D.hb0,←he0_eq];intro hm;obtain ⟨e,heTs,heq⟩:=Finset.mem_image.mp hm;exact he0_notTs (Subtype.ext heq▸heTs)
   · obtain ⟨k,hk⟩ : ∃ k : ℕ,j.1=k+1:=⟨j.1 - 1,by omega⟩;have hj_eq : j=⟨k+1,by omega⟩:=Fin.ext hk;rw [hj_eq];have hs:=hbdSide_succ k (by omega);change ({D.cv (bdSide ⟨k+1,by omega⟩).1.1 (bdSide ⟨k+1,by omega⟩).2,D.cv (bdSide ⟨k+1,by omega⟩).1.1 (p145 (bdSide ⟨k+1,by omega⟩).2)} : FV v)∉_;rw [hs.1,hs.2];exact (hbdP.2.2.2.1 k (by omega)).2.2
  exact ⟨hne,hsub,hmemK,hnotTs⟩
 have hbdSide_uniq:∀ (i:Fin n) (s:Fin 3),({D.cv i.1 s,D.cv i.1 (p145 s)}:FV v)∉Finset.image Subtype.val Tstar ->∃! j:Fin (2*m),bdSide j=(i,s):=by
  intro i s hnot
  by_cases his0 : (i.1,s)=(0,⟨0,by omega⟩)
  · obtain ⟨hi0,hs0⟩:=Prod.mk.inj his0;have hi_eq:i=⟨0,hn_pos⟩:=Fin.ext hi0;subst hi_eq;subst hs0;refine ⟨⟨0,by omega⟩,hbdSide_0,fun j hj=>Fin.ext ?_⟩;have hjlt:=j.2;by_contra hj0;obtain ⟨k,hk⟩ : ∃ k : ℕ,j.1=k+1:=⟨j.1 - 1,by omega⟩;have hj_eq : j=⟨k+1,by omega⟩:=Fin.ext hk;rw [hj_eq] at hj;have hs:=hbdSide_succ k (by omega);have h00 : (p144.bdSides D.l D.r).get ⟨k,by omega⟩=(0,⟨0,by omega⟩):=Prod.ext (by rw [←hs.1,hj]) (by rw [←hs.2,hj]);exact (hbdP.2.2.2.1 k (by omega)).2.1 h00
  · obtain ⟨idx,hidx,huniq⟩:=hbdP.2.2.2.2 i.1 i.2 s his0 hnot;have hidx_lt:=idx.2;refine ⟨⟨idx.1+1,by omega⟩,?_,fun j hj=>Fin.ext ?_⟩
    · have hs:=hbdSide_succ idx.1 hidx_lt;exact Prod.ext (Fin.ext (hs.1.trans (congrArg Prod.fst hidx))) (hs.2.trans (congrArg Prod.snd hidx))
    · have hjlt:=j.2
      have hj0:j.1≠0:=fun h0=>by
       have : j=⟨0,by omega⟩:=Fin.ext h0;rw [this,hbdSide_0] at hj;have hp:=Prod.mk.inj hj.symm;exact his0 (Prod.ext (congrArg Fin.val hp.1) hp.2)
      obtain ⟨k,hk⟩ : ∃ k : ℕ,j.1=k+1:=⟨j.1 - 1,by omega⟩;have hj_eq : j=⟨k+1,by omega⟩:=Fin.ext hk;rw [hj_eq] at hj;have hs:=hbdSide_succ k (by omega);have hbdj : (p144.bdSides D.l D.r).get ⟨k,by omega⟩=(i.1,s):=Prod.ext (hs.1.symm.trans (congrArg (fun p:Fin n×Fin 3=>p.1.1) hj)) (hs.2.symm.trans (congrArg Prod.snd hj));have:=congrArg Fin.val (huniq ⟨k,by omega⟩ hbdj);dsimp only at this ⊢;omega
 have htri_side:∀ (i:Fin n) (e:p75 K),e.1⊆(D.nodeTri i.1).1 ->∃! s:Fin 3,({D.cv i.1 s,D.cv i.1 (p145 s)}:FV v)=e.1:=by
  intro i e he;have ht:=D.htris i.1 i.2;have he_sub : e.1⊆{D.cv i.1 ⟨0,by omega⟩,D.cv i.1 ⟨1,by omega⟩,D.cv i.1 ⟨2,by omega⟩}:=ht.1▸he;have hcard_e:=e.2.2;have h01 : ({D.cv i.1 ⟨0,by omega⟩,D.cv i.1 ⟨1,by omega⟩} : FV v).card=2:=card_pair ht.2.1;have h12 : ({D.cv i.1 ⟨1,by omega⟩,D.cv i.1 ⟨2,by omega⟩} : FV v).card=2:=card_pair ht.2.2.1;have h20 : ({D.cv i.1 ⟨2,by omega⟩,D.cv i.1 ⟨0,by omega⟩} : FV v).card=2:=card_pair ht.2.2.2
  have huniq_side:∀ s₁ s₂:Fin 3,({D.cv i.1 s₁,D.cv i.1 (p145 s₁)}:FV v)=({D.cv i.1 s₂,D.cv i.1 (p145 s₂)}:FV v) ->s₁=s₂:=by
   have h01':D.cv i.1 0≠D.cv i.1 1:=ht.2.1;have h12':D.cv i.1 1≠D.cv i.1 2:=ht.2.2.1;have h20':D.cv i.1 2≠D.cv i.1 0:=ht.2.2.2;intro s₁ s₂ hEq;fin_cases s₁ <;> fin_cases s₂
   · rfl
   · exfalso;have hm:D.cv i.1 0∈({D.cv i.1 1,D.cv i.1 2}:FV v):=by
      change ({D.cv i.1 0,D.cv i.1 1}:FV v)={D.cv i.1 1,D.cv i.1 2} at hEq;rw [←hEq];simp
     simp [h01',h20'.symm] at hm
   · exfalso;have hm:D.cv i.1 1∈({D.cv i.1 2,D.cv i.1 0}:FV v):=by
      change ({D.cv i.1 0,D.cv i.1 1}:FV v)={D.cv i.1 2,D.cv i.1 0} at hEq;rw [←hEq];simp
     simp [h01'.symm,h12'] at hm
   · exfalso;have hm:D.cv i.1 2∈({D.cv i.1 0,D.cv i.1 1}:FV v):=by
      change ({D.cv i.1 1,D.cv i.1 2}:FV v)={D.cv i.1 0,D.cv i.1 1} at hEq;rw [←hEq];simp
     simp [h12'.symm,h20'] at hm
   · rfl
   · exfalso;have hm:D.cv i.1 1∈({D.cv i.1 2,D.cv i.1 0}:FV v):=by
      change ({D.cv i.1 1,D.cv i.1 2}:FV v)={D.cv i.1 2,D.cv i.1 0} at hEq;rw [←hEq];simp
     simp [h01'.symm,h12'] at hm
   · exfalso;have hm:D.cv i.1 2∈({D.cv i.1 0,D.cv i.1 1}:FV v):=by
      change ({D.cv i.1 2,D.cv i.1 0}:FV v)={D.cv i.1 0,D.cv i.1 1} at hEq;rw [←hEq];simp
     simp [h12'.symm,h20'] at hm
   · exfalso;have hm:D.cv i.1 0∈({D.cv i.1 1,D.cv i.1 2}:FV v):=by
      change ({D.cv i.1 2,D.cv i.1 0}:FV v)={D.cv i.1 1,D.cv i.1 2} at hEq;rw [←hEq];simp
     simp [h01',h20'.symm] at hm
   · rfl
  by_cases h0 : D.cv i.1 ⟨0,by omega⟩∈e.1
  · by_cases h1 : D.cv i.1 ⟨1,by omega⟩∈e.1
    · have heq01 : ({D.cv i.1 ⟨0,by omega⟩,D.cv i.1 ⟨1,by omega⟩} : FV v)=e.1:=Finset.eq_of_subset_of_card_le (fun z hz=>by simp at hz;rcases hz with rfl | rfl <;> assumption) (by rw [hcard_e,h01]);refine ⟨⟨0,by omega⟩,?_,fun s hs=>huniq_side s _ (hs.trans ?_)⟩
      · change ({D.cv i.1 ⟨0,by omega⟩,D.cv i.1 ⟨1,by omega⟩} : FV v)=e.1;exact heq01
      · change e.1=({D.cv i.1 ⟨0,by omega⟩,D.cv i.1 ⟨1,by omega⟩} : FV v);exact heq01.symm
    · have hsub : e.1⊆{D.cv i.1 ⟨2,by omega⟩,D.cv i.1 ⟨0,by omega⟩}:=fun z hz=>by
       have:=he_sub hz;simp at this ⊢;rcases this with rfl | rfl | rfl
       · exact Or.inr rfl
       · exact (h1 hz).elim
       · exact Or.inl rfl
      have heq20 : ({D.cv i.1 ⟨2,by omega⟩,D.cv i.1 ⟨0,by omega⟩} : FV v)=e.1:=(Finset.eq_of_subset_of_card_le hsub (by rw [hcard_e,h20])).symm;refine ⟨⟨2,by omega⟩,?_,fun s hs=>huniq_side s _ (hs.trans ?_)⟩
      · dsimp only;rw [p146 (by omega) (by omega)];exact heq20
      · rw [p146 (by omega) (by omega)];exact heq20.symm
  · have hsub : e.1⊆{D.cv i.1 ⟨1,by omega⟩,D.cv i.1 ⟨2,by omega⟩}:=fun z hz=>by
     have:=he_sub hz;simp at this ⊢;rcases this with rfl | rfl | rfl
     · exact (h0 hz).elim
     · exact Or.inl rfl
     · exact Or.inr rfl
    have heq12 : ({D.cv i.1 ⟨1,by omega⟩,D.cv i.1 ⟨2,by omega⟩} : FV v)=e.1:=(Finset.eq_of_subset_of_card_le hsub (by rw [hcard_e,h12])).symm;refine ⟨⟨1,by omega⟩,?_,fun s hs=>huniq_side s _ (hs.trans ?_)⟩
    · change ({D.cv i.1 ⟨1,by omega⟩,D.cv i.1 ⟨2,by omega⟩} : FV v)=e.1;exact heq12
    · change e.1=({D.cv i.1 ⟨1,by omega⟩,D.cv i.1 ⟨2,by omega⟩} : FV v);exact heq12.symm
 let edgeAt (j:Fin (2*m)):p75 K:=
  let j1 : Fin (2*m):=⟨(j.1+1) % (2*m),mod_lt _ (by omega)⟩
  ⟨{vert j,vert j1},(hside_edge j).2.2.1,card_pair (hside_edge j).1⟩
 have hpartner:∀ j:Fin (2*m),∃! j':Fin (2*m),j'≠j/\(edgeAt j').1=(edgeAt j).1:=by
  intro j;let e:=edgeAt j;have he_notTs:e.1∉Finset.image Subtype.val Tstar:=(hside_edge j).2.2.2;have hsub_j:e.1⊆(D.nodeTri (bdSide j).1.1).1:=(hside_edge j).2.1;let t':=(p151 hedge2 (D.nodeTri (bdSide j).1.1) e hsub_j).choose;have ht'_sub:e.1⊆t'.1:=(p151 hedge2 _ e hsub_j).choose_spec.1;have ht'_ne:t'≠D.nodeTri (bdSide j).1.1:=(p151 hedge2 _ e hsub_j).choose_spec.2.1;have ht'_all:=(p151 hedge2 _ e hsub_j).choose_spec.2.2;obtain ⟨i',hi'n,hi'eq⟩:=D.hsurj t' (Finset.mem_univ _);obtain ⟨s',hs'eq,hs'uniq⟩:=htri_side ⟨i',hi'n⟩ e (by rw [hi'eq];exact ht'_sub);obtain ⟨j',hj'eq,hj'uniq⟩:=hbdSide_uniq ⟨i',hi'n⟩ s' (by rw [hs'eq];exact he_notTs)
  have hj'_ne:j'≠j:=fun h=>ht'_ne (by
   have:=congrArg (fun x=>D.nodeTri (bdSide x).1.1) h
   rw [hj'eq] at this;exact hi'eq.symm.trans this)
  have hj'_edge:(edgeAt j').1=e.1:=by change ({D.cv (bdSide j').1.1 (bdSide j').2,vert ⟨(j'.1+1) % (2*m),_⟩}:FV v)=e.1;rw [←hnext_vert j',hj'eq];exact hs'eq
  refine ⟨j',⟨hj'_ne,hj'_edge⟩,fun k ⟨hk_ne,hk_edge⟩=>?_⟩;have hk_sub:e.1⊆(D.nodeTri (bdSide k).1.1).1:=hk_edge▸(hside_edge k).2.1;rcases ht'_all (D.nodeTri (bdSide k).1.1) hk_sub with hsame | hopp_k
  · exfalso;have hik:(bdSide k).1=(bdSide j).1:=Fin.ext (D.hinj _ (bdSide k).1.2 _ (bdSide j).1.2 hsame)
    have hsk:(bdSide k).2=(bdSide j).2:=by
     obtain ⟨s0,_,hs0u⟩:=htri_side (bdSide j).1 e hsub_j
     have h1:({D.cv (bdSide j).1.1 (bdSide j).2,D.cv (bdSide j).1.1 (p145 (bdSide j).2)}:FV v)=e.1:=by rw [hnext_vert j]
     have h2:({D.cv (bdSide j).1.1 (bdSide k).2,D.cv (bdSide j).1.1 (p145 (bdSide k).2)}:FV v)=e.1:=by rw [←hik,hnext_vert k];exact hk_edge
     exact (hs0u _ h2).trans (hs0u _ h1).symm
    obtain ⟨j0,_,hj0u⟩:=hbdSide_uniq (bdSide j).1 (bdSide j).2 (by
     have h1:({D.cv (bdSide j).1.1 (bdSide j).2,D.cv (bdSide j).1.1 (p145 (bdSide j).2)}:FV v)=e.1:=by rw [hnext_vert j]
     rwa [h1])
    exact hk_ne ((hj0u k (Prod.ext hik hsk)).trans (hj0u j rfl).symm)
  · have hik:(bdSide k).1=⟨i',hi'n⟩:=Fin.ext (D.hinj _ (bdSide k).1.2 i' hi'n (hopp_k.trans hi'eq.symm));have hik_val:(bdSide k).1.1=i':=congrArg Fin.val hik
    have hsk:(bdSide k).2=s':=hs'uniq (bdSide k).2 (by
     dsimp only;rw [←hik_val,hnext_vert k];exact hk_edge)
    exact hj'uniq k (Prod.ext hik hsk)
 let πFun:Fin (2*m)->Fin (2*m):=fun j=>(hpartner j).choose;have hπ_ne:∀ j,πFun j≠j:=fun j=>(hpartner j).choose_spec.1.1;have hπ_edge:∀ j,(edgeAt (πFun j)).1=(edgeAt j).1:=fun j=>(hpartner j).choose_spec.1.2;have hπ_inv:∀ j,πFun (πFun j)=j:=fun j=>((hpartner (πFun j)).choose_spec.2 j ⟨(hπ_ne j).symm,(hπ_edge j).symm⟩).symm;let π:Equiv.Perm (Fin (2*m)):=⟨πFun,πFun,hπ_inv,hπ_inv⟩;let ori:Fin (2*m)->Bool:=fun j=>decide (vert j=vert (π j))
 have hori_symm:∀ j,ori (π j)=ori j:=fun j=>by
  dsimp [ori];rw [show π (π j)=j from hπ_inv j];exact decide_eq_decide.mpr eq_comm
 have hcompat:∀ j:Fin (2*m),
  let j1 : Fin (2*m):=⟨(j.1+1) % (2*m),mod_lt _ (by omega)⟩;let pj1 : Fin (2*m):=⟨((π j).1+1) % (2*m),mod_lt _ (by omega)⟩
  if ori j=false then vert j=vert pj1/\vert j1=vert (π j)
  else vert j=vert (π j)/\vert j1=vert pj1:=by
  intro j;set j1 : Fin (2*m):=⟨(j.1+1) % (2*m),mod_lt _ (by omega)⟩;set pj1 : Fin (2*m):=⟨((π j).1+1) % (2*m),mod_lt _ (by omega)⟩;have heq:({vert (π j),vert pj1}:FV v)={vert j,vert j1}:=hπ_edge j;have hne_j:vert j≠vert j1:=(hside_edge j).1;have hne_pj:vert (π j)≠vert pj1:=(hside_edge (π j)).1
  have h1 : vert j∈({vert (π j),vert pj1} : FV v):=by rw [heq];simp
  have h2 : vert j1∈({vert (π j),vert pj1} : FV v):=by rw [heq];simp
  simp only [Finset.mem_insert,Finset.mem_singleton] at h1 h2
  by_cases hsame:vert j=vert (π j)
  · have horit : ori j=true:=by simp [ori,hsame]
    rw [if_neg (by simp [horit])];refine ⟨hsame,h2.resolve_left (fun h=>hne_j (hsame.trans h.symm))⟩
  · have horif : ori j=false:=by simp [ori,hsame]
    rw [if_pos horif];have hpj1:vert j=vert pj1:=h1.resolve_left hsame;exact ⟨hpj1,h2.resolve_right (fun h=>hne_j (hpj1.trans h.symm))⟩
 have hsimple:∀ i j:Fin (2*m),
  let i1 : Fin (2*m):=⟨(i.1+1) % (2*m),mod_lt _ (by omega)⟩;let j1 : Fin (2*m):=⟨(j.1+1) % (2*m),mod_lt _ (by omega)⟩
  ({vert i,vert i1}:FV v)={vert j,vert j1}->j=i\/j=π i:=by
  intro i j;dsimp only;intro heq
  by_cases hji:j=i
  · exact Or.inl hji
  · right;exact (hpartner i).choose_spec.2 j ⟨hji,heq.symm⟩
 have hsurj_vert:FSJ vert:=by
  intro u;let Nbr:=FU.filter (fun w:Fin v=>w≠u/\({u,w}:FV v)∈K);obtain ⟨⟨w,hw⟩,_⟩:=p106 hK hloc u Nbr (fun w=>by simp [Nbr]);let Bu:Finset (p75 K):=FU.filter (fun e:p75 K=>u∈e.1)
  have hBu_ne:Bu.Nonempty:=by have hwf:=(mem_filter.mp hw).2;exact ⟨⟨{u,w},hwf.2,card_pair hwf.1.symm⟩,mem_filter.mpr ⟨Finset.mem_univ _,by simp⟩⟩
  have hex_notTs:∃ e∈Bu,e∉Tstar:=by
   by_contra hall;push Not at hall;obtain ⟨t,ht1⟩:=hTs_leaf Bu hBu_ne hall
   have heven:(Bu.filter (fun e=>e.1⊆t.1)).card=0\/(Bu.filter (fun e=>e.1⊆t.1)).card=2:=by
    by_cases hut:u∈t.1
    · right
      have htu : (t.1.erase u).card=2:=by rw [card_erase_of_mem hut,t.2.2]
      calc (Bu.filter (fun e=>e.1⊆t.1)).card
            =(t.1.erase u).card:=by
             refine card_bij (fun e he=>by
              have h1:u∈e.1:=(mem_filter.mp (mem_filter.mp he).1).2
              have hd1 : (e.1.erase u).card=1:=by rw [card_erase_of_mem h1,e.2.2]
              exact (card_eq_one.mp hd1).choose) ?_ ?_ ?_
             · intro e he;have h1:u∈e.1:=(mem_filter.mp (mem_filter.mp he).1).2;have h2:e.1⊆t.1:=(mem_filter.mp he).2
               have hd1 : (e.1.erase u).card=1:=by rw [card_erase_of_mem h1,e.2.2]
               set c:=(card_eq_one.mp hd1).choose;have hspec:e.1.erase u={c}:=(card_eq_one.mp hd1).choose_spec
               have hm : c∈e.1.erase u:=by rw [hspec];simp
               exact mem_erase.mpr ⟨(mem_erase.mp hm).1,h2 (mem_erase.mp hm).2⟩
             · intro e₁ he₁ e₂ he₂ heq;have h1:u∈e₁.1:=(mem_filter.mp (mem_filter.mp he₁).1).2;have h2:u∈e₂.1:=(mem_filter.mp (mem_filter.mp he₂).1).2
               have hd₁ : (e₁.1.erase u).card=1:=by rw [card_erase_of_mem h1,e₁.2.2]
               have hd₂ : (e₂.1.erase u).card=1:=by rw [card_erase_of_mem h2,e₂.2.2]
               have her:e₁.1.erase u=e₂.1.erase u:=by rw [(card_eq_one.mp hd₁).choose_spec,(card_eq_one.mp hd₂).choose_spec,heq]
               apply Subtype.ext;rw [←insert_erase h1,←insert_erase h2,her]
             · intro w' hw';have hwu':=(mem_erase.mp hw').1;have hwt':=(mem_erase.mp hw').2
               let e:p75 K:=⟨{u,w'},hK.2.1 t.1 t.2.1 _ (fun z hz=>by
                simp only [Finset.mem_insert,Finset.mem_singleton] at hz;rcases hz with rfl | rfl <;> assumption),
                card_pair hwu'.symm⟩
               refine ⟨e,mem_filter.mpr ⟨mem_filter.mpr ⟨Finset.mem_univ _,by simp [e]⟩,fun z hz=>by
                simp only [e,Finset.mem_insert,Finset.mem_singleton] at hz;rcases hz with rfl | rfl <;> assumption⟩,?_⟩
               have hd1 : (e.1.erase u).card=1:=by rw [card_erase_of_mem (by simp [e]),e.2.2]
               have hwm : w'∈e.1.erase u:=mem_erase.mpr ⟨hwu',by simp [e]⟩;rw [(card_eq_one.mp hd1).choose_spec,Finset.mem_singleton] at hwm;exact hwm.symm
       _=2:=htu
    · left;rw [card_eq_zero,Finset.filter_eq_empty_iff];intro e heB hsub;exact hut (hsub (mem_filter.mp heB).2)
   omega
  obtain ⟨e,heBu,he_notTs⟩:=hex_notTs;have hu_e:u∈e.1:=(mem_filter.mp heBu).2;obtain ⟨t,ht_f⟩:=card_pos.mp (by rw [hedge2 e];norm_num : 0 < (FU.filter (fun t : p76 K=>e.1⊆t.1)).card);obtain ⟨i,hin,hieq⟩:=D.hsurj t (Finset.mem_univ _);obtain ⟨s,hseq,_⟩:=htri_side ⟨i,hin⟩ e (by rw [hieq];exact (mem_filter.mp ht_f).2)
  have hnot_img:({D.cv i s,D.cv i (p145 s)}:FV v)∉Finset.image Subtype.val Tstar:=by rw [hseq];intro hm;obtain ⟨e',he'Ts,he'eq⟩:=Finset.mem_image.mp hm;exact he_notTs (Subtype.ext he'eq▸he'Ts)
  obtain ⟨j,hjeq,_⟩:=hbdSide_uniq ⟨i,hin⟩ s hnot_img;rw [←hseq] at hu_e;simp only [Finset.mem_insert,Finset.mem_singleton] at hu_e;rcases hu_e with rfl | rfl
  · exact ⟨j,by change D.cv (bdSide j).1.1 (bdSide j).2=_;rw [hjeq]⟩
  · refine ⟨⟨(j.1+1) % (2*m),mod_lt _ (by omega)⟩,?_⟩;rw [←hnext_vert j,hjeq]
 let W:p147 m v:={
  vert:=vert
  π:=π
  ori:=ori
  π_inv:=hπ_inv
  π_ne:=hπ_ne
  ori_symm:=hori_symm
  m31:=fun j=>(hside_edge j).1
  compat:=hcompat
  simple:=hsimple
  surj:=hsurj_vert
 }
 have hCornerRel_iff:∀ p q:Fin n×Fin 3,p149 tr htr h2m hn_pos W.π W.ori p q↔φ p=φ q:=
  p167 hK hloc Tstar h2m hn_pos tr htr D.nodeTri D.cv D.htris D.hsurj
   D.hglue_ok D.hglue_comp W (fun _=>rfl) hnext_vert hbdSide_uniq htri_side
 refine ⟨hn_pos,h2m,hm_le,tr,htr,W,φ,?_,hCornerRel_iff,?_,?_⟩
 · intro u;obtain ⟨j,hj⟩:=hsurj_vert u;exact ⟨bdSide j,hj⟩
 · intro t;obtain ⟨i,hin,hieq⟩:=D.hsurj t (Finset.mem_univ _);exact ⟨⟨i,hin⟩,(congrArg Subtype.val hieq).symm.trans (D.htris i hin).1⟩
 · intro i;have ht:=D.htris i.1 i.2;rw [←ht.1];exact ⟨(D.nodeTri i.1).2.1,(D.nodeTri i.1).2.2⟩
end DualTreeAndReconstruction
section DoubleEdgeWalkCounting
local instance instFintypeSimpEdge4C {v:ℕ} (K:Faces v):Fintype (p75 K):=Fintype.ofFinite _
local instance instFintypeSimpTri4C {v:ℕ} (K:Faces v):Fintype (p76 K):=Fintype.ofFinite _
private def p169 {M:ℕ} (i:Fin M):Fin M:=⟨(i.1+1) % M,mod_lt _ (by have:=i.2;omega)⟩
private lemma p147.m31' {m v:ℕ} (W:p147 m v) (j:Fin (2*m)) :
 W.vert j≠W.vert (p169 j):=W.m31 j
private lemma p147.compat' {m v:ℕ} (W:p147 m v) (j:Fin (2*m)) :
 if W.ori j=false then W.vert j=W.vert (p169 (W.π j))/\W.vert (p169 j)=W.vert (W.π j)
 else W.vert j=W.vert (W.π j)/\W.vert (p169 j)=W.vert (p169 (W.π j)):=W.compat j
private lemma p147.simple' {m v:ℕ} (W:p147 m v) (i j:Fin (2*m))
 (h:({W.vert i,W.vert (p169 i)}:FV v)={W.vert j,W.vert (p169 j)}) :
 j=i\/j=W.π i:=W.simple i j h
private def p170 {M:ℕ} (i:Fin M):Fin M:=⟨(i.1+M - 1) % M,mod_lt _ (by have:=i.2;omega)⟩
private def p171 {M:ℕ} (i:Fin M) (r:ℕ):Fin M:=⟨(i.1+r) % M,mod_lt _ (by have:=i.2;omega)⟩
private lemma p172 {M:ℕ} (i:Fin M):p169 (p170 i)=i:=by
 apply Fin.ext;dsimp [p169,p170];have hi:=i.2;rw [add_mod,mod_mod,←add_mod]
 have h1 : i.1+M - 1+1=i.1+M:=by omega
 rw [h1,add_mod_right,mod_eq_of_lt hi]
private lemma p173 {M:ℕ} (i:Fin M):p170 (p169 i)=i:=by
 apply Fin.ext;dsimp [p169,p170];have hi:=i.2
 by_cases h:i.1+1 < M
 · rw [mod_eq_of_lt h,show i.1+1+M - 1=i.1+M by omega,add_mod_right,mod_eq_of_lt hi]
 · have heq : i.1+1=M:=by omega
   rw [heq,mod_self,zero_add,mod_eq_of_lt (by omega)];omega
private lemma p174 {M:ℕ}:Function.Injective (@p169 M):=fun a b h=>by
 have:=congrArg p170 h;rwa [p173,p173] at this
private lemma p175 {M:ℕ} (i:Fin M):p171 i 0=i:=by apply Fin.ext;simp [p171,mod_eq_of_lt i.2]
private lemma p176 {M:ℕ} (i:Fin M) (r:ℕ):p171 i (r+1)=p169 (p171 i r):=by apply Fin.ext;dsimp [p171,p169];rw [add_mod ((i.1+r) % M) 1,mod_mod,←add_mod,add_assoc]
private def p177 {α:Type}:List α->List (α×α)->List (α×Fin 3)->List α×List (α×α)
 | st,acc,[]=>(st,acc)
 | st,acc,(a,c) :: rest=>
  if c=⟨0,by omega⟩ then p177 (a :: st) acc rest
  else if c=⟨1,by omega⟩ then
   match st with
   | []=>p177 [] acc rest
   | top :: st'=>p177 st' ((top,a) :: acc) rest
  else p177 st acc rest
private def p178 {α:Type}:ℕ->List (α×Fin 3)->Prop
 | _,[]=>True
 | d,(_,c) :: rest=>
  if c=⟨0,by omega⟩ then p178 (d+1) rest
  else if c=⟨1,by omega⟩ then 0 < d/\p178 (d - 1) rest
  else p178 d rest
private lemma p179 {α:Type} (st:List α) (acc:List (α×α))
 (L1 L2:List (α×Fin 3)) :
 p177 st acc (L1 ++ L2) =
  let r:=p177 st acc L1
  p177 r.1 r.2 L2:=by
 induction L1 generalizing st acc with
 | nil=>rfl
 | cons hd tl ih=>
  rcases hd with ⟨a,c⟩;dsimp [p177];split_ifs with h0 h1
  · exact ih (a :: st) acc
  · cases st with
    | nil=>exact ih [] acc
    | cons top st'=>exact ih st' ((top,a) :: acc)
  · exact ih st acc
private lemma p180 {α:Type} (st:List α) (acc:List (α×α))
 (L:List (α×Fin 3)) :
 (p177 st acc L).1=(p177 st [] L).1 /\
 (p177 st acc L).2=(p177 st [] L).2 ++ acc:=by
 induction L generalizing st acc with
 | nil=>simp [p177]
 | cons hd tl ih=>
  rcases hd with ⟨a,c⟩;dsimp [p177];split_ifs with h0 h1
  · exact ih (a :: st) acc
  · cases st with
    | nil=>exact ih [] acc
    | cons top st'=>have h1:=ih st' ((top,a) :: acc);have h2:=ih st' [(top,a)];refine ⟨h1.1.trans h2.1.symm,?_⟩;rw [h1.2,h2.2];simp
  · exact ih st acc
private lemma p181 {α β:Type} (f:α->β) (st:List α) (acc:List (α×α))
 (L:List (α×Fin 3)) :
 p177 (st.map f) (acc.map (Prod.map f f)) (L.map (fun x=>(f x.1,x.2))) =
  let r:=p177 st acc L
  (r.1.map f,r.2.map (Prod.map f f)):=by
 induction L generalizing st acc with
 | nil=>rfl
 | cons hd tl ih=>
  rcases hd with ⟨a,c⟩;simp only [map_cons,p177];split_ifs with h0 h1
  · simpa only [map_cons] using ih (a :: st) acc
  · cases st with
    | nil=>simpa only [map_nil] using ih [] acc
    | cons top st'=>simpa only [map_cons,Prod.map_apply] using ih st' ((top,a) :: acc)
  · exact ih st acc
private lemma p182 {α:Type} (L:List (α×Fin 3)) :
 ∀ (st1 st2:List α) (acc:List (α×α)),p178 st1.length L ->
  p177 (st1 ++ st2) acc L =
   let r:=p177 st1 acc L
   (r.1 ++ st2,r.2):=by
 induction L with
 | nil=>intro _ _ _ _;rfl
 | cons hd tl ih=>
  intro st1 st2 acc hnn;rcases hd with ⟨a,c⟩;dsimp [p177];dsimp [p178] at hnn;split_ifs at hnn ⊢ with h0 h1
  · exact ih (a :: st1) st2 acc hnn
  · cases st1 with
    | nil=>simp at hnn
    | cons top st1'=>exact ih st1' st2 ((top,a) :: acc) (by simpa using hnn.2)
  · exact ih st1 st2 acc hnn
private lemma p183 {α β:Type} (f:α->β) (L:List (α×Fin 3)) :
 ∀ d:ℕ,p178 d (L.map (fun x=>(f x.1,x.2)))↔p178 d L:=by
 induction L with
 | nil=>intro _;rfl
 | cons hd tl ih=>intro d;rcases hd with ⟨a,c⟩;simp only [map_cons,p178];split_ifs <;> simp [ih]
private lemma p184 {α:Type} (L:List (α×Fin 3)) :
 ∀ d₁ d₂:ℕ,d₁ ≤ d₂->p178 d₁ L->p178 d₂ L:=by
 induction L with
 | nil=>intro _ _ _ _;trivial
 | cons hd tl ih=>
  intro d₁ d₂ hle hnn;rcases hd with ⟨a,c⟩;dsimp [p178] at hnn ⊢;split_ifs at hnn ⊢ with h0 h1
  · exact ih (d₁+1) (d₂+1) (by omega) hnn
  · exact ⟨by omega,ih (d₁ - 1) (d₂ - 1) (by omega) hnn.2⟩
  · exact ih d₁ d₂ hle hnn
private lemma p185 {α:Type} (A B:List (α×Fin 3)) (x y:α) :
 ∀ d:ℕ,p178 d (A ++ B) ->p178 d (A ++ [(x,⟨0,by omega⟩),(y,⟨1,by omega⟩)] ++ B):=by
 induction A with
 | nil=>intro d hB;change p178 d ((x,⟨0,by omega⟩) :: (y,⟨1,by omega⟩) :: B);dsimp [p178];refine ⟨by omega,?_⟩;simpa using hB
 | cons hd tl ih=>
  intro d hAB;rcases hd with ⟨a,c⟩;change p178 d ((a,c) :: (tl ++ [(x,⟨0,by omega⟩),(y,⟨1,by omega⟩)] ++ B));dsimp [p178] at hAB ⊢;split_ifs at hAB ⊢ with h0 h1
  · exact ih (d+1) hAB
  · exact ⟨hAB.1,ih (d - 1) hAB.2⟩
  · exact ih d hAB
private lemma p186 {α:Type} (M:List (α×Fin 3)) (x:α) :
 ∀ (st:List α),p178 st.length M->0 < (p177 st [] M).1.length ->p178 st.length (M ++ [(x,⟨1,by omega⟩)]):=by
 induction M with
 | nil=>intro st _ hpos;change p178 st.length [(x,⟨1,by omega⟩)];dsimp [p178];exact ⟨by simpa [p177] using hpos,trivial⟩
 | cons hd tl ih=>
  intro st hnn hpos;rcases hd with ⟨a,c⟩;change p178 st.length ((a,c) :: (tl ++ [(x,⟨1,by omega⟩)]));dsimp [p178] at hnn ⊢;dsimp [p177] at hpos;split_ifs at hnn hpos ⊢ with h0 h1
  · exact ih (a :: st) hnn hpos
  · cases st with
    | nil=>simp at hnn
    | cons top st'=>
     have hpos':0 < (p177 st' [] tl).1.length:=by have:=(p180 st' [(top,a)] tl).1;rwa [this] at hpos
     exact ⟨hnn.1,ih st' (by simpa using hnn.2) hpos'⟩
  · exact ih st hnn hpos
private lemma p187 {α:Type} (L:List (α×Fin 3))
 (h2 : ∀ x∈L,x.2=⟨2,by omega⟩) (st : List α) (acc : List (α×α)) :
 (p177 st acc L).1=st/\(p177 st acc L).2=acc/\p178 st.length L:=by
 induction L generalizing st acc with
 | nil=>exact ⟨rfl,rfl,trivial⟩
 | cons hd tl ih=>
  rcases hd with ⟨a,c⟩;have hc : c=⟨2,by omega⟩:=h2 (a,c) (mem_cons_self ..)
  have hstep : p177 st acc ((a,c) :: tl)=p177 st acc tl:=by rw [hc];simp [p177]
  have hnn : p178 st.length ((a,c) :: tl)↔p178 st.length tl:=by rw [hc];simp [p178]
  rw [hstep,hnn];exact ih (fun x hx=>h2 x (List.mem_cons_of_mem _ hx)) st acc
private lemma p188 {α β:Type} (f:α->β) (L:List (α×Fin 3))
 (hnn:p178 0 L) (hbal:(p177 [] [] L).1=[]) :
 p178 0 (L.map (fun x=>(f x.1,x.2))) /\
 ∀ st acc,(p177 st acc (L.map (fun x=>(f x.1,x.2)))).1=st /\(p177 st acc (L.map (fun x=>(f x.1,x.2)))).2 =(p177 [] [] L).2.map (Prod.map f f) ++ acc:=by
 have hnn':p178 0 (L.map (fun x=>(f x.1,x.2))):=(p183 f L 0).mpr hnn;refine ⟨hnn',fun st acc=>?_⟩;have hst:=p182 (L.map (fun x=>(f x.1,x.2))) [] st acc hnn';simp only [List.nil_append] at hst;have hsh:=p180 ([]:List β) acc (L.map (fun x=>(f x.1,x.2)));have hmp:=p181 f [] [] L;simp only [map_nil] at hmp;rw [hst];refine ⟨?_,?_⟩
 · dsimp only;rw [hsh.1,hmp,hbal];rfl
 · dsimp only;rw [hsh.2,hmp]
private lemma p189 {α:Type} (A B:List (α×Fin 3)) (x y:α)
 (P:List (α×α))
 (hnn:p178 0 (A ++ B))
 (hAB:∀ st acc,(p177 st acc (A ++ B)).1=st /\∀ p,p∈(p177 st acc (A ++ B)).2↔p∈P\/p∈acc) :
 p178 0 (A ++ [(x,⟨0,by omega⟩),(y,⟨1,by omega⟩)] ++ B) /\
 ∀ st acc,(p177 st acc (A ++ [(x,⟨0,by omega⟩),(y,⟨1,by omega⟩)] ++ B)).1=st /\∀ p,p∈(p177 st acc (A ++ [(x,⟨0,by omega⟩),(y,⟨1,by omega⟩)] ++ B)).2 ↔p=(x,y)\/p∈P\/p∈acc:=by
 refine ⟨p185 A B x y 0 hnn,fun st acc=>?_⟩;rw [append_assoc,p179];set r:=p177 st acc A
 have hpair : p177 r.1 r.2 ([(x,⟨0,by omega⟩),(y,⟨1,by omega⟩)] ++ B) =p177 r.1 ((x,y) :: r.2) B:=by simp [p177]
 rw [hpair];have hsh1:=p180 r.1 ((x,y) :: r.2) B;have hsh2:=p180 r.1 r.2 B;have horig:=hAB st acc;rw [p179] at horig;refine ⟨hsh1.1.trans (hsh2.1.symm.trans horig.1),fun p=>?_⟩;rw [hsh1.2]
 have hmem_orig:p∈(p177 r.1 [] B).2 ++ r.2↔p∈P\/p∈acc:=by rw [←hsh2.2];exact horig.2 p
 simp only [mem_append,List.mem_cons] at hmem_orig ⊢;tauto
private lemma p190 {α:Type} (M:List (α×Fin 3)) (x y:α)
 (P:List (α×α))
 (hnn:p178 0 M)
 (hM:∀ st acc,(p177 st acc M).1=st /\∀ p,p∈(p177 st acc M).2↔p∈P\/p∈acc) :
 p178 0 ((y,⟨0,by omega⟩) :: M ++ [(x,⟨1,by omega⟩)]) /\
 ∀ st acc,(p177 st acc ((y,⟨0,by omega⟩) :: M ++ [(x,⟨1,by omega⟩)])).1=st /\∀ p,p∈(p177 st acc ((y,⟨0,by omega⟩) :: M ++ [(x,⟨1,by omega⟩)])).2 ↔p=(y,x)\/p∈P\/p∈acc:=by
 constructor
 · change p178 0 ((y,⟨0,by omega⟩) :: (M ++ [(x,⟨1,by omega⟩)]));dsimp [p178]
   exact p186 M x [y] (p184 M 0 1 (by omega) hnn)
    (by rw [(hM [y] []).1];simp)
 · intro st acc
   have h1 : p177 st acc ((y,⟨0,by omega⟩) :: M ++ [(x,⟨1,by omega⟩)]) =p177 (y :: st) acc (M ++ [(x,⟨1,by omega⟩)]):=by simp [p177]
   rw [h1,p179];have hMm:=hM (y :: st) acc;have hr1:(p177 (y :: st) acc M).1=y :: st:=hMm.1
   have hend : p177 (p177 (y :: st) acc M).1 (p177 (y :: st) acc M).2 [(x,⟨1,by omega⟩)] =(st,(y,x) :: (p177 (y :: st) acc M).2):=by rw [hr1];simp [p177]
   rw [hend];refine ⟨rfl,fun p=>?_⟩;rw [List.mem_cons,hMm.2 p]
private lemma p191 {m v K:ℕ} (hm:1 ≤ m) (hle:m+1 ≤ v+K)
 (W:p147 (m+1) v) (i₀:Fin (2*(m+1))) (hpair:W.π i₀=p169 i₀) :
 W.ori i₀=false /\
 ∃ (v':ℕ) (W':p147 m v') (emb:Fin (2*m)->Fin (2*(m+1))),m ≤ v'+K /\(∀ r₁ r₂:Fin (2*m),r₁ < r₂->(emb r₁).1 < (emb r₂).1) /\(∀ r:Fin (2*m),emb r≠i₀/\emb r≠p169 i₀) /\(∀ i:Fin (2*(m+1)),i≠i₀->i≠p169 i₀->∃ r:Fin (2*m),emb r=i) /\(∀ r:Fin (2*m),emb (W'.π r)=W.π (emb r)/\W'.ori r=W.ori (emb r)) /\
  ((i₀.1+1 < 2*(m+1) /\∀ (w':Fin (2*m)->Fin 3) (w:Fin (2*(m+1))->Fin 3),w i₀=⟨0,by omega⟩->w (p169 i₀)=⟨1,by omega⟩->(∀ r,w (emb r)=w' r) ->∃ A B:List (Fin (2*(m+1))×Fin 3),(FR (2*(m+1))).map (fun i=>(i,w i)) =A ++ [(i₀,⟨0,by omega⟩),(p169 i₀,⟨1,by omega⟩)] ++ B /\A ++ B=((FR (2*m)).map (fun r=>(r,w' r))).map (fun x=>(emb x.1,x.2))) \/
   (i₀.1+1=2*(m+1) /\
    ∀ (w':Fin (2*m)->Fin 3) (w:Fin (2*(m+1))->Fin 3),w (p169 i₀)=⟨0,by omega⟩->w i₀=⟨1,by omega⟩->(∀ r,w (emb r)=w' r) ->
     (FR (2*(m+1))).map (fun i=>(i,w i)) =
      (p169 i₀,⟨0,by omega⟩) ::
       (((FR (2*m)).map (fun r=>(r,w' r))).map (fun x=>(emb x.1,x.2))) ++
       [(i₀,⟨1,by omega⟩)])):=by
 classical
 have hi0_lt:=i₀.2
 have hori_f:W.ori i₀=false:=by by_contra h;have ht:W.ori i₀=true:=Bool.eq_true_of_not_eq_false h;have hc:=W.compat i₀;rw [if_neg (by simp [ht]),hpair] at hc;exact W.m31 i₀ hc.1
 have hvert_skip:W.vert i₀=W.vert (p169 (p169 i₀)):=by have hc:=W.compat i₀;rw [if_pos hori_f,hpair] at hc;exact hc.1
 let emb:Fin (2*m)->Fin (2*(m+1)):=fun r=>
  if i₀.1+1 < 2*(m+1) then
   if r.1 < i₀.1 then ⟨r.1,by have:=r.2;omega⟩ else ⟨r.1+2,by have:=r.2;omega⟩
  else ⟨r.1+1,by have:=r.2;omega⟩
 have hemb_val:∀ r:Fin (2*m),(emb r).1 =if i₀.1+1 < 2*(m+1) then (if r.1 < i₀.1 then r.1 else r.1+2) else r.1+1:=fun r=>by
  dsimp [emb];split_ifs <;> rfl
 have hemb_mono:∀ r₁ r₂:Fin (2*m),r₁ < r₂->(emb r₁).1 < (emb r₂).1:=by intro r₁ r₂ hlt;rw [hemb_val,hemb_val];split_ifs <;> omega
 have hemb_inj:Function.Injective emb:=fun r₁ r₂ h=>by
  by_contra hne;rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact absurd (congrArg Fin.val h) (ne_of_lt (hemb_mono r₁ r₂ hlt))
  · exact absurd (congrArg Fin.val h) (ne_of_gt (hemb_mono r₂ r₁ hlt))
 have hemb_ne:∀ r:Fin (2*m),emb r≠i₀/\emb r≠p169 i₀:=by
  intro r;have hr:=r.2
  by_cases hwrap:i₀.1+1 < 2*(m+1)
  · have hnxt:(p169 i₀).1=i₀.1+1:=mod_eq_of_lt hwrap;constructor <;> intro h <;> have hv:=congrArg Fin.val h <;> rw [hemb_val,if_pos hwrap] at hv
    · split_ifs at hv <;> omega
    · rw [hnxt] at hv;split_ifs at hv <;> omega
  · have hi_last : i₀.1=2*m+1:=by omega
    have hnxt : (p169 i₀).1=0:=by dsimp [p169];rw [show i₀.1+1=2*(m+1) by omega,mod_self]
    constructor <;> intro h <;> have hv:=congrArg Fin.val h <;> rw [hemb_val,if_neg hwrap] at hv
    · omega
    · omega
 have hemb_surj:∀ i:Fin (2*(m+1)),i≠i₀->i≠p169 i₀->∃ r:Fin (2*m),emb r=i:=by
  intro i h1 h2;have hi:=i.2;have h1v:i.1≠i₀.1:=fun h=>h1 (Fin.ext h);have h2v:i.1≠(p169 i₀).1:=fun h=>h2 (Fin.ext h)
  by_cases hwrap:i₀.1+1 < 2*(m+1)
  · have hnxt:(p169 i₀).1=i₀.1+1:=mod_eq_of_lt hwrap
    by_cases hlt:i.1 < i₀.1
    · refine ⟨⟨i.1,by omega⟩,Fin.ext ?_⟩;rw [hemb_val,if_pos hwrap,if_pos hlt]
    · refine ⟨⟨i.1 - 2,by omega⟩,Fin.ext ?_⟩;rw [hemb_val,if_pos hwrap,if_neg (by dsimp only;omega)];dsimp only;omega
  · have hi_last : i₀.1=2*m+1:=by omega
    have hnxt : (p169 i₀).1=0:=by dsimp [p169];rw [show i₀.1+1=2*(m+1) by omega,mod_self]
    refine ⟨⟨i.1 - 1,by omega⟩,Fin.ext ?_⟩;rw [hemb_val,if_neg hwrap];dsimp only;omega
 have hnext_vert:∀ r:Fin (2*m),W.vert (emb (p169 r))=W.vert (p169 (emb r)):=by
  intro r;have hr:=r.2
  by_cases hwrap:i₀.1+1 < 2*(m+1)
  · by_cases hpre:(emb r).1+1=i₀.1
    · have hc1 : p169 (emb r)=i₀:=Fin.ext (by dsimp [p169];rw [hpre,mod_eq_of_lt hi0_lt])
      have hr_eq:r.1+1=i₀.1:=by rw [hemb_val,if_pos hwrap] at hpre;split_ifs at hpre <;> omega
      have hc2:emb (p169 r)=p169 (p169 i₀):=by
       apply Fin.ext
       have h2:(p169 (p169 i₀)).1=(i₀.1+2) % (2*(m+1)):=by dsimp [p169];rw [mod_eq_of_lt hwrap]
       by_cases hlt2:i₀.1+2 < 2*(m+1)
       · have hr1 : (p169 r).1=r.1+1:=by dsimp [p169];exact mod_eq_of_lt (by omega)
         rw [hemb_val,if_pos hwrap,hr1,if_neg (by omega),h2,mod_eq_of_lt hlt2];omega
       · have hr1:(p169 r).1=0:=by
          dsimp [p169];rw [show r.1+1=2*m by omega,mod_self]
         rw [hemb_val,if_pos hwrap,hr1,if_pos (by omega),h2,show i₀.1+2=2*(m+1) by omega,mod_self]
      rw [hc1,hc2,hvert_skip]
    · by_cases hzero:i₀.1=0/\(emb r).1+1=2*(m+1)
      · have hc1 : p169 (emb r)=i₀:=Fin.ext (by dsimp [p169];rw [hzero.2,mod_self,hzero.1])
        have hr_last:r.1+1=2*m:=by have h2:=hzero.2;rw [hemb_val,if_pos hwrap] at h2;split_ifs at h2 <;> omega
        have hc2:emb (p169 r)=p169 (p169 i₀):=by
         apply Fin.ext
         have hr1 : (p169 r).1=0:=by dsimp [p169];rw [hr_last,mod_self]
         have h2:(p169 (p169 i₀)).1=2:=by dsimp [p169];rw [hzero.1];rw [show (0+1) % (2*(m+1))=1 from mod_eq_of_lt (by omega)];exact mod_eq_of_lt (by omega)
         rw [hemb_val,if_pos hwrap,hr1,if_neg (by omega),h2]
        rw [hc1,hc2,hvert_skip]
      · congr 1;apply Fin.ext;have hpre':=hpre;rw [hemb_val,if_pos hwrap] at hpre';have hzero':=hzero;rw [hemb_val,if_pos hwrap] at hzero';change (emb (p169 r)).1=((emb r).1+1) % (2*(m+1));rw [hemb_val (p169 r),hemb_val r,if_pos hwrap,if_pos hwrap]
        by_cases hrlast:r.1+1=2*m
        · have hr1 : (p169 r).1=0:=by dsimp [p169];rw [hrlast,mod_self]
          rw [hr1];split_ifs at hpre' hzero' ⊢ <;> try omega
          · rw [show r.1+2+1=2*(m+1) by omega,mod_self]
        · have hr1 : (p169 r).1=r.1+1:=by dsimp [p169];exact mod_eq_of_lt (by omega)
          rw [hr1];split_ifs at hpre' hzero' ⊢ <;> try omega
          · rw [mod_eq_of_lt (by omega)]
          · rw [mod_eq_of_lt (by omega)]
  · have hi_last : i₀.1=2*m+1:=by omega
    by_cases hrlast:r.1+1=2*m
    · have hc1:p169 (emb r)=i₀:=Fin.ext (by
       change ((emb r).1+1) % (2*(m+1))=i₀.1
       rw [hemb_val,if_neg hwrap,show r.1+1+1=2*m+1 by omega,mod_eq_of_lt (by omega),hi_last])
      have hc2:emb (p169 r)=p169 (p169 i₀):=Fin.ext (by
       change (emb (p169 r)).1=((i₀.1+1) % (2*(m+1))+1) % (2*(m+1))
       have hr1 : (p169 r).1=0:=by dsimp [p169];rw [hrlast,mod_self]
       rw [hemb_val,if_neg hwrap,hr1,hi_last,show 2*m+1+1=2*(m+1) by omega,mod_self,mod_eq_of_lt (by omega)])
      rw [hc1,hc2,hvert_skip]
    · congr 1;apply Fin.ext;change (emb (p169 r)).1=((emb r).1+1) % (2*(m+1))
      have hr1 : (p169 r).1=r.1+1:=by dsimp [p169];exact mod_eq_of_lt (by omega)
      rw [hemb_val,hemb_val,if_neg hwrap,if_neg hwrap,hr1,mod_eq_of_lt (by omega)]
 let S':FV v:=FU.image (fun r:Fin (2*m)=>W.vert (emb r));let v':=S'.card
 have hv_le:v ≤ v'+1:=by
  have hsub:(FU:FV v)⊆insert (W.vert (p169 i₀)) S':=by
   intro u _;obtain ⟨j,rfl⟩:=W.surj u
   by_cases hj2:j=p169 i₀
   · subst hj2;exact Finset.mem_insert_self _ _
   · apply Finset.mem_insert_of_mem
     by_cases hj1:j=i₀
     · subst j
       have hne1:p169 (p169 i₀)≠i₀:=fun h=>by
        have hv:=congrArg Fin.val h;dsimp [p169] at hv;rw [add_mod,mod_mod,←add_mod] at hv
        by_cases h2:i₀.1+2 < 2*(m+1)
        · rw [mod_eq_of_lt h2] at hv;omega
        · have hsub2 : i₀.1+2 - 2*(m+1) < 2*(m+1):=by omega
          have hmod:(i₀.1+2) % (2*(m+1))=i₀.1+2 - 2*(m+1):=by
           have hadd : i₀.1+2=(i₀.1+2 - 2*(m+1))+2*(m+1):=by omega
           calc (i₀.1+2) % (2*(m+1))=((i₀.1+2 - 2*(m+1))+2*(m+1)) % (2*(m+1)):=congrArg (· % _) hadd
            _=(i₀.1+2 - 2*(m+1)) % (2*(m+1)):=add_mod_right _ _
            _=i₀.1+2 - 2*(m+1):=mod_eq_of_lt hsub2
          rw [hmod] at hv;omega
       have hne2:p169 (p169 i₀)≠p169 i₀:=fun h=>W.m31 i₀ (by have:=p174 h;exact congrArg W.vert this.symm);obtain ⟨r,hr⟩:=hemb_surj (p169 (p169 i₀)) hne1 hne2;exact Finset.mem_image.mpr ⟨r,Finset.mem_univ _,by rw [hr,hvert_skip]⟩
     · obtain ⟨r,hr⟩:=hemb_surj j hj1 hj2;exact Finset.mem_image.mpr ⟨r,Finset.mem_univ _,by rw [hr]⟩
  have hc:=Finset.card_le_card hsub;rw [card_univ,card_fin] at hc;exact hc.trans (Finset.card_insert_le _ _)
 let eS:S' ≃ Fin v':=equivFinOfCardEq (card_coe S');let vert':Fin (2*m)->Fin v':=fun r=>eS ⟨W.vert (emb r),Finset.mem_image.mpr ⟨r,Finset.mem_univ _,rfl⟩⟩
 have hπ_closed:∀ r:Fin (2*m),W.π (emb r)≠i₀/\W.π (emb r)≠p169 i₀:=fun r=>by
  constructor <;> intro h
  · have:=congrArg W.π h;rw [W.π_inv,hpair] at this;exact (hemb_ne r).2 this
  · have:=congrArg W.π h;rw [W.π_inv,←hpair,W.π_inv] at this;exact (hemb_ne r).1 this
 let πFun:Fin (2*m)->Fin (2*m):=fun r=>(hemb_surj (W.π (emb r)) (hπ_closed r).1 (hπ_closed r).2).choose;have hπ_emb:∀ r:Fin (2*m),emb (πFun r)=W.π (emb r):=fun r=>(hemb_surj (W.π (emb r)) (hπ_closed r).1 (hπ_closed r).2).choose_spec;have hπ_inv:∀ r:Fin (2*m),πFun (πFun r)=r:=fun r=>hemb_inj (by rw [hπ_emb,hπ_emb,W.π_inv]);let π':Equiv.Perm (Fin (2*m)):=⟨πFun,πFun,hπ_inv,hπ_inv⟩;let ori':Fin (2*m)->Bool:=fun r=>W.ori (emb r)
 let W':p147 m v':={
  vert:=vert'
  π:=π'
  ori:=ori'
  π_inv:=hπ_inv
  π_ne:=fun r h=>W.π_ne (emb r) (by change πFun r=r at h;rw [←hπ_emb,h])
  ori_symm:=fun r=>by dsimp [ori',π'];rw [hπ_emb,W.ori_symm]
  m31:=fun r h=>by
   have hv:=congrArg Subtype.val (eS.injective h);change W.vert (emb r)=W.vert (emb (p169 r)) at hv;rw [hnext_vert r] at hv;exact W.m31 (emb r) hv
  compat:=fun r=>by
   have hc:=W.compat (emb r);dsimp [ori',π',vert'];split_ifs at hc ⊢ with h
   · exact ⟨congrArg eS (Subtype.ext (by change W.vert (emb r)=W.vert (emb (p169 (πFun r)));rw [hnext_vert,hπ_emb];exact hc.1)),congrArg eS (Subtype.ext (by change W.vert (emb (p169 r))=W.vert (emb (πFun r));rw [hnext_vert,hπ_emb];exact hc.2))⟩
   · exact ⟨congrArg eS (Subtype.ext (by change W.vert (emb r)=W.vert (emb (πFun r));rw [hπ_emb];exact hc.1)),congrArg eS (Subtype.ext (by change W.vert (emb (p169 r))=W.vert (emb (p169 (πFun r)));rw [hnext_vert,hnext_vert,hπ_emb];exact hc.2))⟩
  simple:=fun r₁ r₂ heq=>by
   change ({vert' r₁,vert' (p169 r₁)}:FV v')={vert' r₂,vert' (p169 r₂)} at heq
   have hset:({W.vert (emb r₁),W.vert (p169 (emb r₁))}:FV v) =
    {W.vert (emb r₂),W.vert (p169 (emb r₂))}:=by
    rw [←hnext_vert r₁,←hnext_vert r₂];ext u;simp only [Finset.mem_insert,Finset.mem_singleton];constructor
    · rintro (rfl | rfl)
      · have hm : vert' r₁∈({vert' r₂,vert' (p169 r₂)} : FV v'):=by rw [←heq];simp
        simp only [Finset.mem_insert,Finset.mem_singleton] at hm;rcases hm with h | h
        · left;exact congrArg Subtype.val (eS.injective h)
        · right;exact congrArg Subtype.val (eS.injective h)
      · have hm : vert' (p169 r₁)∈({vert' r₂,vert' (p169 r₂)} : FV v'):=by rw [←heq];simp
        simp only [Finset.mem_insert,Finset.mem_singleton] at hm;rcases hm with h | h
        · left;exact congrArg Subtype.val (eS.injective h)
        · right;exact congrArg Subtype.val (eS.injective h)
    · rintro (rfl | rfl)
      · have hm : vert' r₂∈({vert' r₁,vert' (p169 r₁)} : FV v'):=by rw [heq];simp
        simp only [Finset.mem_insert,Finset.mem_singleton] at hm;rcases hm with h | h
        · left;exact congrArg Subtype.val (eS.injective h)
        · right;exact congrArg Subtype.val (eS.injective h)
      · have hm : vert' (p169 r₂)∈({vert' r₁,vert' (p169 r₁)} : FV v'):=by rw [heq];simp
        simp only [Finset.mem_insert,Finset.mem_singleton] at hm;rcases hm with h | h
        · left;exact congrArg Subtype.val (eS.injective h)
        · right;exact congrArg Subtype.val (eS.injective h)
   rcases W.simple (emb r₁) (emb r₂) hset with h | h
   · exact Or.inl (hemb_inj h)
   · exact Or.inr (hemb_inj (h.trans (hπ_emb r₁).symm))
  surj:=fun y=>by
   obtain ⟨r,_,hr⟩:=Finset.mem_image.mp (eS.symm y).2;refine ⟨r,?_⟩;change eS ⟨W.vert (emb r),_⟩=y;have:(⟨W.vert (emb r),Finset.mem_image.mpr ⟨r,Finset.mem_univ _,rfl⟩⟩:S')=eS.symm y:=Subtype.ext hr;rw [this,eS.apply_symm_apply]
 }
 refine ⟨hori_f,v',W',emb,by omega,hemb_mono,hemb_ne,hemb_surj,fun r=>⟨hπ_emb r,rfl⟩,?_⟩
 by_cases hwrap:i₀.1+1 < 2*(m+1)
 · left;refine ⟨hwrap,fun w' w hw0 hw1 hwemb=>?_⟩;set Lfull:=(FR (2*(m+1))).map (fun i=>(i,w i));set A:=Lfull.take i₀.1;set B:=Lfull.drop (i₀.1+2);refine ⟨A,B,?_,?_⟩
   · rw [append_assoc];apply ext_getElem
     · simp [A,B,Lfull];omega
     · intro idx h1 h2
       have hidx_lt : idx < 2*(m+1):=by simpa [Lfull] using h1
       have hlenA : A.length=i₀.1:=by simp [A,Lfull]
       by_cases hltA:idx < i₀.1
       · rw [List.getElem_append_left (by omega)];simp [A,Lfull]
       · rw [getElem_append_right (by omega)]
         by_cases h0:idx=i₀.1
         · subst h0;simp [Lfull,hlenA,hw0]
         · by_cases h1':idx=i₀.1+1
           · subst h1';have hnxt_eq : (⟨i₀.1+1,by omega⟩ : Fin (2*(m+1)))=p169 i₀:=Fin.ext (mod_eq_of_lt hwrap).symm;simp [Lfull,hlenA,hnxt_eq,hw1]
           · rw [getElem_append_right (by simp;omega)];simp [B,Lfull,hlenA,show i₀.1+2+(idx - i₀.1 - 2)=idx by omega]
   · apply ext_getElem
     · simp [A,B,Lfull];omega
     · intro idx h1 h2
       have hlenA : A.length=i₀.1:=by simp [A,Lfull]
       have hidx_lt : idx < 2*m:=by simpa using h2
       by_cases hltA:idx < i₀.1
       · rw [List.getElem_append_left (by omega)]
         have hemb_eq : emb ⟨idx,hidx_lt⟩=⟨idx,by omega⟩:=by apply Fin.ext;dsimp [emb];rw [if_pos hwrap,if_pos hltA]
         simp [A,Lfull,hemb_eq,←hwemb ⟨idx,hidx_lt⟩]
       · rw [getElem_append_right (by omega)]
         have hemb_eq : emb ⟨idx,hidx_lt⟩=⟨idx+2,by omega⟩:=by apply Fin.ext;dsimp [emb];rw [if_pos hwrap,if_neg hltA]
         simp [B,Lfull,hlenA,show i₀.1+2+(idx - i₀.1)=idx+2 by omega,hemb_eq,←hwemb ⟨idx,hidx_lt⟩]
 · right;refine ⟨by omega,fun w' w hw0 hw1 hwemb=>?_⟩
   have hi_last : i₀.1=2*m+1:=by omega
   have hnxt0 : p169 i₀=⟨0,by omega⟩:=Fin.ext (by dsimp [p169];rw [show i₀.1+1=2*(m+1) by omega,mod_self]);apply ext_getElem
   · simp;omega
   · intro idx h1 h2
     have hidx_lt : idx < 2*(m+1):=by simpa using h1
     by_cases h0:idx=0
     · subst h0
       have hL0:((FR (2*(m+1))).map (fun i=>(i,w i)))[0]'h1 =(p169 i₀,w (p169 i₀)):=by
        have hfr0 : (FR (2*(m+1)))[0]'(by simp)=p169 i₀:=by apply Fin.ext;simp [hnxt0]
        rw [getElem_map,hfr0]
       rw [hL0,hw0];rfl
     · by_cases hlast:idx=2*m+1
       · subst hlast;have hi0_eq:(⟨2*m+1,hidx_lt⟩:Fin (2*(m+1)))=i₀:=Fin.ext hi_last.symm
         have hcons : ((p169 i₀,⟨0,by omega⟩) ::
          (((FR (2*m)).map (fun r=>(r,w' r))).map (fun x=>(emb x.1,x.2))) ++
          [(i₀,⟨1,by omega⟩)])[2*m+1]'(by simp) =
          ((((FR (2*m)).map (fun r=>(r,w' r))).map (fun x=>(emb x.1,x.2))) ++
          [(i₀,⟨1,by omega⟩)])[2*m]'(by simp):=rfl
         rw [hcons,getElem_append_right (by simp)];simp [hi0_eq,hw1]
       · have hcons : ((p169 i₀,⟨0,by omega⟩) ::
          (((FR (2*m)).map (fun r=>(r,w' r))).map (fun x=>(emb x.1,x.2))) ++
          [(i₀,⟨1,by omega⟩)])[idx]'h2 =
          ((((FR (2*m)).map (fun r=>(r,w' r))).map (fun x=>(emb x.1,x.2))) ++
          [(i₀,⟨1,by omega⟩)])[idx - 1]'(by simp;omega):=by
          cases idx with
          | zero=>exact (h0 rfl).elim
          | succ j=>rfl
         rw [hcons,List.getElem_append_left (by simp;omega)]
         have hemb_eq : emb ⟨idx - 1,by omega⟩=⟨idx,hidx_lt⟩:=by apply Fin.ext;dsimp [emb];rw [if_neg hwrap];dsimp only;omega
         simp [hemb_eq,←hwemb ⟨idx - 1,by omega⟩]
private lemma p192 (K:ℕ) :
 ∀ (m v:ℕ),1 ≤ m->m ≤ v+K->∀ W:p147 m v,
  ∃ w:Fin (2*m)->Fin 3,
   let Lw:=(FR (2*m)).map (fun i=>(i,w i));let pairs:=(p177 [] [] Lw).2;let coreList:=(FR (2*m)).filter (fun i=>(w i).1 == 2)
   p178 0 Lw/\(p177 [] [] Lw).1=[] /\
   (∀ a b,(a,b)∈pairs->W.π a=b/\W.π b=a/\W.ori a=false/\W.ori b=false) /\
   (∀ i : Fin (2*m),w i≠⟨2,by omega⟩->∃ j,(i,j)∈pairs\/(j,i)∈pairs) /\
   (coreList.length=0 \/
    ∃ (m₀ v₀':ℕ) (_hm₀:1 ≤ m₀) (hlen:coreList.length=2*m₀)
     (W0:p147 m₀ v₀'),
     m₀ ≤ v₀'+K /\
     (∀ k:Fin (2*m₀),W0.π k≠p169 k) /\
     (∀ k:Fin (2*m₀),
      let emb : Fin (2*m₀)->Fin (2*m):=fun r=>coreList.get ⟨r.1,by rw [hlen];exact r.2⟩
      W.π (emb k)=emb (W0.π k)/\W.ori (emb k)=W0.ori k)):=by
 classical
 intro m
 induction m with
 | zero=>intro _ h;omega
 | succ m ih=>
  intro v _ hle W
  by_cases hm0:m=0
  · subst hm0;let w : Fin 2->Fin 3:=fun i=>if i.1=0 then ⟨0,by omega⟩ else ⟨1,by omega⟩
    have hπ0 : W.π ⟨0,by omega⟩=⟨1,by omega⟩:=by have hne:=W.π_ne ⟨0,by omega⟩;have hlt:=(W.π ⟨0,by omega⟩).2;apply Fin.ext;by_contra h;dsimp only at h;exact hne (Fin.ext (by dsimp only;omega))
    have hπ1 : W.π ⟨1,by omega⟩=⟨0,by omega⟩:=by rw [←hπ0,W.π_inv]
    have hori0 : W.ori ⟨0,by omega⟩=false:=by by_contra h;have ht:=Bool.eq_true_of_not_eq_false h;have hc:=W.compat' ⟨0,by omega⟩;rw [if_neg (by rw [ht];decide),hπ0] at hc;exact W.m31' ⟨0,by omega⟩ hc.1
    have hori1 : W.ori ⟨1,by omega⟩=false:=by rw [←hπ0,W.ori_symm,hori0]
    have hfr2 : FR 2=[⟨0,by omega⟩,⟨1,by omega⟩]:=by
     apply ext_getElem
     · simp
     · intro i h1 _;simp only [List.length_finRange] at h1;interval_cases i <;> rfl
    have hLw:(FR 2).map (fun i=>(i,w i)) =[(⟨0,by omega⟩,⟨0,by omega⟩),(⟨1,by omega⟩,⟨1,by omega⟩)]:=by rw [hfr2];simp [w]
    have hcore:(FR 2).filter (fun i=>(w i).1 == 2)=[]:=by rw [hfr2];simp [w]
    have hdyck2:p177 [] []
     [((⟨0,by omega⟩ : Fin 2),(⟨0,by omega⟩ : Fin 3)),((⟨1,by omega⟩ : Fin 2),(⟨1,by omega⟩ : Fin 3))] =
     ([],[((⟨0,by omega⟩ : Fin 2),(⟨1,by omega⟩ : Fin 2))]):=by
     simp [p177]
    have hnn2:p178 0
     [((⟨0,by omega⟩ : Fin 2),(⟨0,by omega⟩ : Fin 3)),((⟨1,by omega⟩ : Fin 2),(⟨1,by omega⟩ : Fin 3))]:=by
     simp [p178]
    refine ⟨w,by rw [hLw];exact hnn2,by rw [hLw,hdyck2],?_,?_,Or.inl (by simp [hcore])⟩
    · intro a b hab;rw [hLw,hdyck2] at hab;simp at hab;rcases hab with ⟨rfl,rfl⟩;exact ⟨hπ0,hπ1,hori0,hori1⟩
    · intro i _;refine ⟨W.π i,?_⟩;rcases i with ⟨iv,hiv⟩;interval_cases iv
      · left;rw [hLw,hdyck2];simp;exact hπ0
      · right;rw [hLw,hdyck2];simp;exact hπ1
  · have hm1 : 1 ≤ m:=by omega
    by_cases hex:∃ i₀:Fin (2*(m+1)),W.π i₀=p169 i₀
    · obtain ⟨i₀,hpair⟩:=hex;obtain ⟨hori0,v',W',emb,hle',hemb_mono,hemb_ne,hemb_surj,hW',hcases⟩:=p191 hm1 hle W i₀ hpair;obtain ⟨w',hnn',hbal',hpairs',hcov',hcore'⟩:=ih v' hm1 hle' W'
      have hπ_back : W.π (p169 i₀)=i₀:=by rw [←hpair,W.π_inv]
      have hori1 : W.ori (p169 i₀)=false:=by rw [←hpair,W.ori_symm,hori0]
      have hemb_inj:Function.Injective emb:=fun r₁ r₂ h=>by
       by_contra hne;rcases lt_or_gt_of_ne hne with hlt | hlt
       · exact absurd (congrArg Fin.val h) (ne_of_lt (hemb_mono r₁ r₂ hlt))
       · exact absurd (congrArg Fin.val h) (ne_of_gt (hemb_mono r₂ r₁ hlt))
      let w:Fin (2*(m+1))->Fin 3:=fun i=>
       if h1 : i=i₀ then (if i₀.1+1 < 2*(m+1) then ⟨0,by omega⟩ else ⟨1,by omega⟩)
       else if h2 : i=p169 i₀ then (if i₀.1+1 < 2*(m+1) then ⟨1,by omega⟩ else ⟨0,by omega⟩)
       else w' (hemb_surj i h1 h2).choose
      have hw_emb:∀ r:Fin (2*m),w (emb r)=w' r:=fun r=>by
       dsimp [w];rw [dif_neg (hemb_ne r).1,dif_neg (hemb_ne r).2];congr 1;exact hemb_inj (hemb_surj (emb r) (hemb_ne r).1 (hemb_ne r).2).choose_spec
      have hne_i0_nxt:i₀≠p169 i₀:=fun h=>W.π_ne i₀ (hpair.trans h.symm)
      have hcore_map:(FR (2*(m+1))).filter (fun i=>(w i).1 == 2) =((FR (2*m)).filter (fun r=>(w' r).1 == 2)).map emb:=by
       have hsort_eq:∀ (L1 L2:List (Fin (2*(m+1)))),L1.Pairwise (fun a b=>a.1 < b.1)->L2.Pairwise (fun a b=>a.1 < b.1) ->(∀ x,x∈L1↔x∈L2)->L1=L2:=by
        intro L1
        induction L1 with
        | nil=>
         intro L2 _ _ hiff;cases L2 with
         | nil=>rfl
         | cons b bs=>exact absurd ((hiff b).mpr (mem_cons_self ..)) (List.not_mem_nil)
        | cons a as ihl=>
         intro L2 h1 h2 hiff;cases L2 with
         | nil=>exact absurd ((hiff a).mp (mem_cons_self ..)) (List.not_mem_nil)
         | cons b bs=>
          have ha_in:a∈b :: bs:=(hiff a).mp (mem_cons_self ..);have hb_in:b∈a :: as:=(hiff b).mpr (mem_cons_self ..)
          have hab:a=b:=by
           rcases List.mem_cons.mp ha_in with rfl | hmem
           · rfl
           · rcases List.mem_cons.mp hb_in with hba | hmem2
             · exact hba.symm
             · have hlt1:=(pairwise_cons.mp h2).1 a hmem;have hlt2:=(pairwise_cons.mp h1).1 b hmem2;omega
          subst hab;congr 1;apply ihl bs (pairwise_cons.mp h1).2 (pairwise_cons.mp h2).2;intro x;constructor
          · intro hx
            have hne : x≠a:=fun h=>by subst h;have:=(pairwise_cons.mp h1).1 x hx;omega
            exact (List.mem_cons.mp ((hiff x).mp (List.mem_cons_of_mem _ hx))).resolve_left hne
          · intro hx
            have hne : x≠a:=fun h=>by subst h;have:=(pairwise_cons.mp h2).1 x hx;omega
            exact (List.mem_cons.mp ((hiff x).mpr (List.mem_cons_of_mem _ hx))).resolve_left hne
       have hfr_pw:∀ N,(FR N).Pairwise (fun a b:Fin N=>a.1 < b.1):=fun N=>by
        rw [List.pairwise_iff_getElem];intro i j hi hj hij;simp [hij]
       refine hsort_eq _ _ ((hfr_pw _).filter _)
        (((hfr_pw _).filter _).map emb fun a b h=>hemb_mono a b h) (fun i=>⟨fun hi=>?_,fun hi=>?_⟩)
       · have hwi:(w i).1=2:=beq_iff_eq.mp (List.mem_filter.mp hi).2
         have hi1:i≠i₀:=fun h=>by
          subst h;dsimp [w] at hwi;rw [dif_pos rfl] at hwi;split_ifs at hwi <;> simp at hwi
         have hi2:i≠p169 i₀:=fun h=>by
          subst h;dsimp [w] at hwi;rw [dif_neg hne_i0_nxt.symm,dif_pos rfl] at hwi;split_ifs at hwi <;> simp at hwi
         obtain ⟨r,rfl⟩:=hemb_surj i hi1 hi2;rw [hw_emb r] at hwi;exact List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨mem_finRange r,beq_iff_eq.mpr hwi⟩,rfl⟩
       · obtain ⟨r,hr,rfl⟩:=List.mem_map.mp hi;have hwr:(w' r).1=2:=beq_iff_eq.mp (List.mem_filter.mp hr).2;exact List.mem_filter.mpr ⟨mem_finRange _,beq_iff_eq.mpr (by rw [hw_emb r];exact hwr)⟩
      set Lw':=(FR (2*m)).map (fun r=>(r,w' r));set pairs':=(p177 [] [] Lw').2;have hlift:=p188 emb Lw' hnn' hbal';have hlift_iff:∀ st acc,(p177 st acc (Lw'.map (fun x=>(emb x.1,x.2)))).1=st /\∀ p,p∈(p177 st acc (Lw'.map (fun x=>(emb x.1,x.2)))).2 ↔p∈pairs'.map (Prod.map emb emb)\/p∈acc:=fun st acc=>⟨(hlift.2 st acc).1,fun p=>by rw [(hlift.2 st acc).2,mem_append]⟩
      have hdyck_all :
       let Lw:=(FR (2*(m+1))).map (fun i=>(i,w i))
       p178 0 Lw/\(p177 [] [] Lw).1=[] /\
       ∀ a b,(a,b)∈(p177 [] [] Lw).2 ↔((a,b)=(i₀,p169 i₀)/\i₀.1+1 < 2*(m+1)) \/((a,b)=(p169 i₀,i₀)/\i₀.1+1=2*(m+1)) \/(a,b)∈pairs'.map (Prod.map emb emb):=by
       rcases hcases with ⟨hlt,hint⟩ | ⟨heq,hwrap⟩
       · have hw0 : w i₀=⟨0,by omega⟩:=by dsimp [w];rw [dif_pos rfl,if_pos hlt]
         have hw1 : w (p169 i₀)=⟨1,by omega⟩:=by dsimp [w];rw [dif_neg hne_i0_nxt.symm,dif_pos rfl,if_pos hlt]
         obtain ⟨A,B,hLw_eq,hAB_eq⟩:=hint w' w hw0 hw1 hw_emb
         have hins:=p189 A B i₀ (p169 i₀) (pairs'.map (Prod.map emb emb))
          (hAB_eq▸hlift.1) (hAB_eq▸hlift_iff)
         refine ⟨hLw_eq▸hins.1,hLw_eq▸(hins.2 [] []).1,fun a b=>?_⟩;rw [hLw_eq,(hins.2 [] []).2 (a,b)];simp [hlt,show i₀.1+1≠2*(m+1) by omega]
       · have hnotlt : ¬ (i₀.1+1 < 2*(m+1)):=by omega
         have hw0 : w (p169 i₀)=⟨0,by omega⟩:=by dsimp [w];rw [dif_neg hne_i0_nxt.symm,dif_pos rfl,if_neg hnotlt]
         have hw1 : w i₀=⟨1,by omega⟩:=by dsimp [w];rw [dif_pos rfl,if_neg hnotlt]
         have hLw_eq:=hwrap w' w hw0 hw1 hw_emb
         have hins:=p190 (Lw'.map (fun x=>(emb x.1,x.2))) i₀ (p169 i₀)
          (pairs'.map (Prod.map emb emb)) hlift.1 hlift_iff
         refine ⟨hLw_eq▸hins.1,hLw_eq▸(hins.2 [] []).1,fun a b=>?_⟩;rw [hLw_eq,(hins.2 [] []).2 (a,b)];simp [heq]
      refine ⟨w,hdyck_all.1,hdyck_all.2.1,?_,?_,?_⟩
      · intro a b hab;rcases (hdyck_all.2.2 a b).mp hab with ⟨h1,_⟩ | ⟨h2,_⟩ | hmap
        · obtain ⟨rfl,rfl⟩:=Prod.mk.inj h1;exact ⟨hpair,hπ_back,hori0,hori1⟩
        · obtain ⟨rfl,rfl⟩:=Prod.mk.inj h2;exact ⟨hπ_back,hpair,hori1,hori0⟩
        · obtain ⟨⟨r₁,r₂⟩,hr12,heq⟩:=List.mem_map.mp hmap;obtain ⟨rfl,rfl⟩:=Prod.mk.inj heq;have h:=hpairs' r₁ r₂ hr12;exact ⟨(hW' r₁).1.symm.trans (congrArg emb h.1),(hW' r₂).1.symm.trans (congrArg emb h.2.1),(hW' r₁).2.symm.trans h.2.2.1,(hW' r₂).2.symm.trans h.2.2.2⟩
      · intro i hwi
        by_cases hi1:i=i₀
        · subst i;refine ⟨p169 i₀,?_⟩
          by_cases hlt:i₀.1+1 < 2*(m+1)
          · left;exact (hdyck_all.2.2 i₀ (p169 i₀)).mpr (Or.inl ⟨rfl,hlt⟩)
          · right
            have hi0_eq : i₀.1+1=2*(m+1):=by have:=i₀.2;omega
            exact (hdyck_all.2.2 (p169 i₀) i₀).mpr (Or.inr (Or.inl ⟨rfl,hi0_eq⟩))
        · by_cases hi2:i=p169 i₀
          · subst hi2;refine ⟨i₀,?_⟩
            by_cases hlt:i₀.1+1 < 2*(m+1)
            · right;exact (hdyck_all.2.2 i₀ (p169 i₀)).mpr (Or.inl ⟨rfl,hlt⟩)
            · left
              have hi0_eq : i₀.1+1=2*(m+1):=by have:=i₀.2;omega
              exact (hdyck_all.2.2 (p169 i₀) i₀).mpr (Or.inr (Or.inl ⟨rfl,hi0_eq⟩))
          · obtain ⟨r,rfl⟩:=hemb_surj i hi1 hi2;rw [hw_emb r] at hwi;obtain ⟨r',hrr'⟩:=hcov' r hwi;refine ⟨emb r',?_⟩;rcases hrr' with h | h
            · left;exact (hdyck_all.2.2 (emb r) (emb r')).mpr (Or.inr (Or.inr (List.mem_map.mpr ⟨(r,r'),h,rfl⟩)))
            · right;exact (hdyck_all.2.2 (emb r') (emb r)).mpr (Or.inr (Or.inr (List.mem_map.mpr ⟨(r',r),h,rfl⟩)))
      · rcases hcore' with h0 | ⟨m₀,v₀',hm₀,hlen',W0,hle₀,hnb0,hemb0⟩
        · left;rw [hcore_map,length_map,h0]
        · right
          have hlen:((FR (2*(m+1))).filter (fun i=>(w i).1 == 2)).length=2*m₀:=by rw [hcore_map,length_map,hlen']
          refine ⟨m₀,v₀',hm₀,hlen,W0,hle₀,hnb0,fun k=>?_⟩
          have hget_eq:∀ r:Fin (2*m₀),((FR (2*(m+1))).filter (fun i=>(w i).1 == 2)).get ⟨r.1,by rw [hlen];exact r.2⟩ =emb (((FR (2*m)).filter (fun r=>(w' r).1 == 2)).get ⟨r.1,by rw [hlen'];exact r.2⟩):=fun r=>by
           have h1 : (((FR (2*(m+1))).filter (fun i=>(w i).1 == 2))[r.1]'(by rw [hlen];exact r.2)) =((((FR (2*m)).filter (fun r=>(w' r).1 == 2)).map emb)[r.1]'(by rw [←hcore_map,hlen];exact r.2)):=by congr 1
           simpa [getElem_map] using h1
          dsimp only;rw [hget_eq k,hget_eq (W0.π k)];have hk':=hemb0 k;exact ⟨(hW' _).1.symm.trans (congrArg emb hk'.1),(hW' _).2.symm.trans hk'.2⟩
    · push Not at hex;let w : Fin (2*(m+1))->Fin 3:=fun _=>⟨2,by omega⟩
      have hLw2 : ∀ x∈(FR (2*(m+1))).map (fun i=>(i,w i)),x.2=⟨2,by omega⟩:=by intro x hx;obtain ⟨i,_,rfl⟩:=List.mem_map.mp hx;rfl
      have hcore_eq:(FR (2*(m+1))).filter (fun i=>(w i).1 == 2) =FR (2*(m+1)):=by simp [w]
      have hall2:=p187 _ hLw2 [] [];refine ⟨w,hall2.2.2,hall2.1,fun a b hab=>by rw [hall2.2.1] at hab;simp at hab,fun i hi=>(hi rfl).elim,Or.inr ?_⟩;refine ⟨m+1,v,by omega,by simp [hcore_eq],W,hle,hex,fun k=>?_⟩
      have hemb_id:∀ r:Fin (2*(m+1)),
       ((FR (2*(m+1))).filter (fun i=>(w i).1 == 2)).get
        ⟨r.1,by simp [hcore_eq]⟩=r:=fun r=>by
       apply Fin.ext;simp [hcore_eq]
      dsimp only;rw [hemb_id k,hemb_id (W.π k)];exact ⟨rfl,rfl⟩
private lemma doubleEdgeWalk_edgeOf_π {m v:ℕ} (W:p147 m v) (i:Fin (2*m)) :
 ({W.vert (W.π i),W.vert (p169 (W.π i))}:FV v)={W.vert i,W.vert (p169 i)}:=by
 have hc:=W.compat i;dsimp [p169];split_ifs at hc with h
 · rw [←hc.1,←hc.2,Finset.pair_comm]
 · rw [←hc.1,←hc.2]
private lemma p193 {m v K:ℕ} (_hm:1 ≤ m) (hle:m ≤ v+K)
 (W:p147 m v) (hnb:∀ i:Fin (2*m),W.π i≠p169 i) :
 let deg:Fin v->ℕ:=fun u=>(FU.filter (fun i:Fin (2*m)=>W.vert i=u)).card;let Branch:FV v:=FU.filter (fun u:Fin v=>3 ≤ deg u);let Cuts:Finset (Fin (2*m)):=FU.filter (fun i:Fin (2*m)=>W.vert i∈Branch)
 (∀ u:Fin v,2 ≤ deg u) /\
 (∀ u:Fin v,deg u=2->∀ i:Fin (2*m),W.vert (p169 i)=u ->∀ k:Fin (2*m),u∈({W.vert k,W.vert (p169 k)}:FV v) ->({W.vert k,W.vert (p169 k)}:FV v)={W.vert i,W.vert (p169 i)} \/({W.vert k,W.vert (p169 k)}:FV v)={W.vert (p169 i),W.vert (p169 (p169 i))}) /\
 Cuts.card ≤ 6*K:=by
 classical
 intro deg Branch Cuts;let Inc (u:Fin v):Finset (Fin (2*m)):=FU.filter (fun k:Fin (2*m)=>u∈({W.vert k,W.vert (p169 k)}:FV v))
 have hInc_card:∀ u:Fin v,(Inc u).card=2*deg u:=by
  intro u;let A:=FU.filter (fun k:Fin (2*m)=>W.vert k=u);let B:=FU.filter (fun k:Fin (2*m)=>W.vert (p169 k)=u)
  have hunion:Inc u=A∪B:=by ext k;simp [Inc,A,B,eq_comm]
  have hdisj:Disjoint A B:=Finset.disjoint_left.mpr fun k hA hB=>W.m31 k ((mem_filter.mp hA).2.trans (mem_filter.mp hB).2.symm)
  have hBA:B.card=A.card:=by
   refine card_bij (fun k _=>p169 k)
    (fun k hk=>mem_filter.mpr ⟨Finset.mem_univ _,(mem_filter.mp hk).2⟩)
    (fun _ _ _ _ h=>p174 h)
    (fun k hk=>⟨p170 k,mem_filter.mpr ⟨Finset.mem_univ _,by
     rw [p172];exact (mem_filter.mp hk).2⟩,p172 k⟩)
  rw [hunion,Finset.card_union_of_disjoint hdisj,hBA];change A.card+A.card=2*A.card;omega
 have hdeg_ge2:∀ u:Fin v,2 ≤ deg u:=by
  intro u;obtain ⟨j,hj⟩:=W.surj u;have hge1:1 ≤ deg u:=card_pos.mpr ⟨j,mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩;by_contra hlt
  have hdeg1 : deg u=1:=by omega
  have hInc2 : (Inc u).card=2:=by rw [hInc_card u,hdeg1]
  have hne:p170 j≠j:=fun h=>W.m31' (p170 j) (by rw [p172,h])
  have hsub:({p170 j,j}:Finset (Fin (2*m)))⊆Inc u:=fun k hk=>by
   simp only [Finset.mem_insert,Finset.mem_singleton] at hk;rcases hk with rfl | rfl
   · exact mem_filter.mpr ⟨Finset.mem_univ _,by rw [p172,hj];simp⟩
   · exact mem_filter.mpr ⟨Finset.mem_univ _,by rw [hj];simp⟩
  have hEq:({p170 j,j}:Finset (Fin (2*m)))=Inc u:=Finset.eq_of_subset_of_card_le hsub (by rw [card_pair hne,hInc2])
  have hπ_in:W.π (p170 j)∈Inc u:=by refine mem_filter.mpr ⟨Finset.mem_univ _,?_⟩;rw [doubleEdgeWalk_edgeOf_π W (p170 j),p172,hj];simp
  rw [←hEq] at hπ_in;simp only [Finset.mem_insert,Finset.mem_singleton] at hπ_in;rcases hπ_in with h | h
  · exact W.π_ne (p170 j) h
  · exact hnb (p170 j) (by rw [h,p172])
 have hdeg2_edges:∀ u:Fin v,deg u=2->∀ i:Fin (2*m),W.vert (p169 i)=u ->∀ k:Fin (2*m),u∈({W.vert k,W.vert (p169 k)}:FV v) ->({W.vert k,W.vert (p169 k)}:FV v)={W.vert i,W.vert (p169 i)} \/({W.vert k,W.vert (p169 k)}:FV v)={W.vert (p169 i),W.vert (p169 (p169 i))}:=by
  intro u hdeg2 i hi k hk
  have hInc4 : (Inc u).card=4:=by rw [hInc_card u,hdeg2]
  let Q:Finset (Fin (2*m)):={i,W.π i,p169 i,W.π (p169 i)};have hne1:i≠W.π i:=(W.π_ne i).symm;have hne2:i≠p169 i:=fun h=>W.m31 i (congrArg W.vert h);have hne3 : i≠W.π (p169 i):=fun h=>hnb i (by have:=congrArg W.π h;rw [W.π_inv] at this;exact this);have hne4:W.π i≠p169 i:=hnb i;have hne5:W.π i≠W.π (p169 i):=fun h=>hne2 (W.π.injective h);have hne6:p169 i≠W.π (p169 i):=(W.π_ne (p169 i)).symm
  have hQ4:Q.card=4:=by dsimp [Q];rw [card_insert_of_notMem (by simp [hne1,hne2,hne3]),card_insert_of_notMem (by simp [hne4,hne5]),card_pair hne6]
  have hQsub:Q⊆Inc u:=fun x hx=>by
   simp only [Q,Finset.mem_insert,Finset.mem_singleton] at hx;refine mem_filter.mpr ⟨Finset.mem_univ _,?_⟩;rcases hx with rfl | rfl | rfl | rfl
   · rw [hi];simp
   · rw [doubleEdgeWalk_edgeOf_π,hi];simp
   · rw [hi];simp
   · rw [doubleEdgeWalk_edgeOf_π,hi];simp
  have hQeq : Q=Inc u:=Finset.eq_of_subset_of_card_le hQsub (by rw [hQ4,hInc4]);have hkQ:k∈Q:=hQeq▸mem_filter.mpr ⟨Finset.mem_univ _,hk⟩;simp only [Q,Finset.mem_insert,Finset.mem_singleton] at hkQ;rcases hkQ with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inl (doubleEdgeWalk_edgeOf_π W i)
  · exact Or.inr rfl
  · exact Or.inr (doubleEdgeWalk_edgeOf_π W (p169 i))
 have hsum_deg:∑ u:Fin v,deg u=2*m:=by
  have h:=Finset.card_eq_sum_card_fiberwise (f:=W.vert) (s:=(FU:Finset (Fin (2*m))))
   (t:=(FU:FV v)) (fun _ _=>Finset.mem_univ _)
  simpa [deg] using h.symm
 have hsum_exc:∑ u:Fin v,(deg u - 2) ≤ 2*K:=by
  have hadd:∑ u:Fin v,((deg u - 2)+2)=∑ u:Fin v,deg u:=sum_congr rfl fun u _=>by have:=hdeg_ge2 u;omega
  rw [sum_add_distrib,sum_const,card_univ,card_fin,smul_eq_mul,hsum_deg] at hadd;omega
 have hCuts_eq:Cuts.card=∑ u∈Branch,deg u:=by
  have h:=Finset.card_eq_sum_card_fiberwise (f:=W.vert) (s:=Cuts) (t:=Branch)
   (fun i hi=>(mem_filter.mp hi).2)
  rw [h];refine sum_congr rfl fun u hu=>?_;congr 1;ext i;simp only [Cuts,mem_filter,Finset.mem_univ,true_and];exact ⟨fun ⟨_,hEq⟩=>hEq,fun hEq=>⟨hEq▸hu,hEq⟩⟩
 have hCuts_le:Cuts.card ≤ 6*K:=by
  calc Cuts.card=∑ u∈Branch,deg u:=hCuts_eq
   _ ≤ ∑ u∈Branch,3*(deg u - 2):=sum_le_sum fun u hu=>by
        have:=(mem_filter.mp hu).2;omega
   _=3*∑ u∈Branch,(deg u - 2):=(mul_sum ..).symm
   _ ≤ 3*∑ u:Fin v,(deg u - 2):=mul_le_mul_left 3
        (Finset.sum_le_univ_sum_of_nonneg fun _=>Nat.zero_le _)
   _ ≤ 3*(2*K):=mul_le_mul_left 3 hsum_exc
   _=6*K:=by omega
 exact ⟨hdeg_ge2,hdeg2_edges,hCuts_le⟩
private lemma p194 {m v:ℕ} (hm:1 ≤ m)
 (W:p147 m v) (hnb:∀ i:Fin (2*m),W.π i≠p169 i)
 (hdeg2:∀ u:Fin v,(FU.filter (fun i:Fin (2*m)=>W.vert i=u)).card=2)
 (h2edge:∀ u:Fin v,∀ i:Fin (2*m),W.vert (p169 i)=u ->∀ k:Fin (2*m),u∈({W.vert k,W.vert (p169 k)}:FV v) ->({W.vert k,W.vert (p169 k)}:FV v)={W.vert i,W.vert (p169 i)} \/({W.vert k,W.vert (p169 k)}:FV v)={W.vert (p169 i),W.vert (p169 (p169 i))}) :
 ∀ i:Fin (2*m),W.π i=p171 i m/\W.ori i=true:=by
 classical
 let i0 : Fin (2*m):=⟨0,by omega⟩;set u0:=W.vert i0;have hfib:(FU.filter (fun k:Fin (2*m)=>W.vert k=u0)).card=2:=hdeg2 u0;obtain ⟨r1,r2,hr12,hpair⟩:=card_eq_two.mp hfib;have hi0_mem:i0∈({r1,r2}:Finset (Fin (2*m))):=hpair▸mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
 have hex_r:∃ r:Fin (2*m),r≠i0/\W.vert r=u0:=by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi0_mem;rcases hi0_mem with rfl | rfl
  · have hr2 : r2∈FU.filter (fun k : Fin (2*m)=>W.vert k=u0):=by rw [hpair];simp
    exact ⟨r2,hr12.symm,(mem_filter.mp hr2).2⟩
  · have hr1 : r1∈FU.filter (fun k : Fin (2*m)=>W.vert k=u0):=by rw [hpair];simp
    exact ⟨r1,hr12,(mem_filter.mp hr1).2⟩
 obtain ⟨r,hr_ne,hr_vert⟩:=hex_r;have hr_cases:=h2edge u0 (p170 i0) (by rw [p172]) r (by rw [hr_vert];simp);rw [p172] at hr_cases;rcases hr_cases with hrev | hsame
 ·
  exfalso
  have hr_ne_prev:r≠p170 i0:=fun h=>by
   have:=W.m31' (p170 i0);rw [p172,←h] at this;exact this hr_vert
  have hπr0:W.π r=p170 i0:=by
   rcases W.simple' (p170 i0) r (by rw [p172];exact hrev.symm) with h | h
   · exact (hr_ne_prev h).elim
   · rw [h,W.π_inv]
  have horir0:W.ori r=false:=by by_contra hf;have ht:=Bool.eq_true_of_not_eq_false hf;have hc:=W.compat' r;rw [if_neg (by rw [ht];decide),hπr0] at hc;exact W.m31' (p170 i0) (hc.1.symm.trans (by rw [p172];exact hr_vert))
  have hind:∀ k < 2*m,W.π (p171 r k)=⟨2*m - 1 - k,by omega⟩/\W.ori (p171 r k)=false:=by
   intro k
   induction k with
   | zero=>
    intro _;rw [p175]
    have hprev0 : p170 i0=⟨2*m - 1 - 0,by omega⟩:=by apply Fin.ext;dsimp [p170,i0];rw [zero_add,mod_eq_of_lt (by omega)]
    rw [←hprev0];exact ⟨hπr0,horir0⟩
   | succ k ihk=>
    intro hk;obtain ⟨hπk,horik⟩:=ihk (by omega);set q:=p171 r k;set p : Fin (2*m):=⟨2*m - 1 - k,by omega⟩;set p_prev : Fin (2*m):=⟨2*m - 1 - (k+1),by omega⟩
    have hnxt_p:p169 p_prev=p:=by apply Fin.ext;dsimp [p169,p_prev,p];rw [mod_eq_of_lt (by omega)];omega
    have hc:=W.compat' q;rw [if_pos horik,hπk] at hc;have hq1_vert:W.vert (p169 q)=W.vert p:=hc.2;have he_cases:=h2edge (W.vert p) p_prev (by rw [hnxt_p]) (p169 q) (by rw [hq1_vert];simp);rw [hnxt_p] at he_cases
    have he_eq:({W.vert (p169 q),W.vert (p169 (p169 q))}:FV v) =
     {W.vert p_prev,W.vert p}:=by
     rcases he_cases with h1 | h2
     · exact h1
     · exfalso
       have h2':({W.vert q,W.vert (p169 q)}:FV v) =
        {W.vert (p169 q),W.vert (p169 (p169 q))}:=by
        rw [←doubleEdgeWalk_edgeOf_π W q,hπk,←h2]
       rcases W.simple' q (p169 q) h2' with h | h
       · exact W.m31' q (congrArg W.vert h.symm)
       · exact hnb q h.symm
    have hq1_ne:p169 q≠p_prev:=fun h=>by
     have hv1:W.vert (p169 q)=W.vert p:=hq1_vert
     have hv2 : W.vert (p169 (p169 q))=W.vert p:=by rw [h,hnxt_p]
     exact W.m31' (p169 q) (hv1.trans hv2.symm)
    have hπ_q1:W.π (p169 q)=p_prev:=by
     rcases W.simple' p_prev (p169 q) (by rw [hnxt_p];exact he_eq.symm) with h | h
     · exact (hq1_ne h).elim
     · rw [h,W.π_inv]
    have hori_q1:W.ori (p169 q)=false:=by by_contra hf;have ht:=Bool.eq_true_of_not_eq_false hf;have hc1:=W.compat' (p169 q);rw [if_neg (by rw [ht];decide),hπ_q1] at hc1;exact W.m31' p_prev (hc1.1.symm.trans (by rw [hnxt_p];exact hq1_vert))
    rw [p176];exact ⟨hπ_q1,hori_q1⟩
  have hr_pos:0 < r.1:=Nat.pos_of_ne_zero fun h=>hr_ne (Fin.ext h);have hr_lt:=r.2
  by_cases hodd:r.1 % 2=1
  · set k:=(2*m - 1 - r.1) / 2
    have hk_lt : k < 2*m:=by omega
    have hfix : p171 r k=⟨2*m - 1 - k,by omega⟩:=by apply Fin.ext;dsimp [p171];rw [mod_eq_of_lt (by omega)];omega
    exact W.π_ne (p171 r k) ((hind k hk_lt).1.trans hfix.symm)
  · set k:=(2*m - r.1) / 2
    have hk_lt : k < 2*m:=by omega
    have hadj : p169 ⟨2*m - 1 - k,by omega⟩=p171 r k:=by apply Fin.ext;dsimp [p169,p171];rw [mod_eq_of_lt (by omega),mod_eq_of_lt (by omega)];omega
    have h1:=(hind k hk_lt).1
    have h2 : W.π ⟨2*m - 1 - k,by omega⟩=p171 r k:=by rw [←h1,W.π_inv]
    exact hnb ⟨2*m - 1 - k,by omega⟩ (h2.trans hadj.symm)
 ·
  have hπ0:W.π i0=r:=((W.simple' i0 r hsame.symm).resolve_left hr_ne).symm
  have hori0:W.ori i0=true:=by by_contra h;have hf:W.ori i0=false:=Bool.eq_false_iff.mpr h;have hc:=W.compat' i0;rw [if_pos hf,hπ0] at hc;exact W.m31' r (hr_vert.trans hc.1)
  have hind:∀ k:ℕ,W.π (p171 i0 k)=p171 r k/\W.ori (p171 i0 k)=true:=by
   intro k;induction k with
   | zero=>rw [p175,p175];exact ⟨hπ0,hori0⟩
   | succ k ihk=>
    obtain ⟨hπk,horik⟩:=ihk;set p:=p171 i0 k;set q:=p171 r k;have hc:=W.compat' p;rw [if_neg (by rw [horik];decide),hπk] at hc;have he_cases:=h2edge (W.vert (p169 p)) p rfl (p169 q) (by rw [←hc.2];simp)
    have he_eq:({W.vert (p169 q),W.vert (p169 (p169 q))}:FV v) =
     {W.vert (p169 p),W.vert (p169 (p169 p))}:=by
     rcases he_cases with h1 | h2
     · exfalso
       have h1':({W.vert q,W.vert (p169 q)}:FV v) =
        {W.vert (p169 q),W.vert (p169 (p169 q))}:=by
        rw [←doubleEdgeWalk_edgeOf_π W p,hπk] at h1;exact h1.symm
       rcases W.simple' q (p169 q) h1' with h | h
       · exact W.m31' q (congrArg W.vert h.symm)
       · exact hnb q h.symm
     · exact h2
    have hq1_ne:p169 q≠p169 p:=fun h=>W.π_ne p (hπk.trans (p174 h));have hπ1:W.π (p169 p)=p169 q:=((W.simple' (p169 p) (p169 q) he_eq.symm).resolve_left hq1_ne).symm
    have hori1:W.ori (p169 p)=true:=by by_contra h;have hf:=Bool.eq_false_iff.mpr h;have hc1:=W.compat' (p169 p);rw [if_pos hf,hπ1] at hc1;exact W.m31' (p169 q) (hc.2.symm.trans hc1.1)
    rw [p176,p176];exact ⟨hπ1,hori1⟩
  have hr_val:r.1=m:=by
   have h1:=(hind r.1).1;have hsr : p171 i0 r.1=r:=Fin.ext (by dsimp [p171,i0];rw [zero_add,mod_eq_of_lt r.2])
   have hπr : W.π r=i0:=by rw [←hπ0,W.π_inv]
   rw [hsr,hπr] at h1;have hv:=congrArg Fin.val h1.symm;dsimp [p171,i0] at hv;have hr_pos:0 < r.1:=Nat.pos_of_ne_zero fun h=>hr_ne (Fin.ext h);have hr_lt:=r.2
   by_cases hlt:r.1+r.1 < 2*m
   · rw [mod_eq_of_lt hlt] at hv;omega
   · have hsub : r.1+r.1 - 2*m < 2*m:=by omega
     have hmod:(r.1+r.1) % (2*m)=r.1+r.1 - 2*m:=by
      have hadd : r.1+r.1=(r.1+r.1 - 2*m)+2*m:=by omega
      calc (r.1+r.1) % (2*m)=((r.1+r.1 - 2*m)+2*m) % (2*m):=congrArg (· % _) hadd
       _=(r.1+r.1 - 2*m) % (2*m):=add_mod_right _ _
       _=r.1+r.1 - 2*m:=mod_eq_of_lt hsub
     rw [hmod] at hv;omega
  intro j;have hj_eq : p171 i0 j.1=j:=Fin.ext (by dsimp [p171,i0];rw [zero_add,mod_eq_of_lt j.2]);have hj_shift : p171 r j.1=p171 j m:=Fin.ext (by dsimp [p171];rw [hr_val,add_comm]);simpa [hj_eq,hj_shift] using hind j.1
private lemma p195 {M q:ℕ} (hq:1 ≤ q) (cuts:Fin q->Fin M)
 (hmono:∀ a b:Fin q,a < b->(cuts a).1 < (cuts b).1) :
 let bLen:Fin q->ℕ:=fun a=>
  if h:a.1+1 < q then (cuts ⟨a.1+1,h⟩).1 - (cuts a).1
  else M - (cuts a).1+(cuts ⟨0,hq⟩).1
 (∀ a:Fin q,1 ≤ bLen a/\bLen a ≤ M) /\
 (∀ a:Fin q,p171 (cuts a) (bLen a)=cuts ⟨(a.1+1) % q,mod_lt _ hq⟩) /\
 (∀ a:Fin q,∀ r,0 < r->r < bLen a->∀ b:Fin q,p171 (cuts a) r≠cuts b) /\
 (∀ i:Fin M,∃ a:Fin q,∃ r < bLen a,p171 (cuts a) r=i):=by
 classical
 intro bLen;have hM_pos:0 < M:=lt_of_le_of_lt (Nat.zero_le _) (cuts ⟨0,hq⟩).2
 have hmono_le:∀ a b:Fin q,a ≤ b->(cuts a).1 ≤ (cuts b).1:=fun a b h=>by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (hmono a b hlt)
 have hlen_bounds:∀ a:Fin q,1 ≤ bLen a/\bLen a ≤ M:=by
  intro a;have ha:=a.2;have hca:=(cuts a).2;dsimp [bLen];split_ifs with h
  · have hlt:=hmono a ⟨a.1+1,h⟩ (by simp [Fin.lt_def]);have hcb:=(cuts ⟨a.1+1,h⟩).2;omega
  · have h0le:=hmono_le ⟨0,hq⟩ a (by simp [Fin.le_def]);have hc0:=(cuts ⟨0,hq⟩).2;omega
 have hend:∀ a:Fin q,p171 (cuts a) (bLen a)=cuts ⟨(a.1+1) % q,mod_lt _ hq⟩:=by
  intro a;have ha:=a.2;have hca:=(cuts a).2;apply Fin.ext;dsimp [p171,bLen];split_ifs with h
  · have hlt:=hmono a ⟨a.1+1,h⟩ (by simp [Fin.lt_def]);have hcb:=(cuts ⟨a.1+1,h⟩).2;rw [show (cuts a).1+((cuts ⟨a.1+1,h⟩).1 - (cuts a).1)=(cuts ⟨a.1+1,h⟩).1 by omega,mod_eq_of_lt hcb];congr 2;exact Fin.ext (mod_eq_of_lt h).symm
  · have haq : a.1+1=q:=by omega
    have h0le:=hmono_le ⟨0,hq⟩ a (by simp [Fin.le_def]);have hc0:=(cuts ⟨0,hq⟩).2;rw [show (cuts a).1+(M - (cuts a).1+(cuts ⟨0,hq⟩).1)=(cuts ⟨0,hq⟩).1+M by omega,add_mod_right,mod_eq_of_lt hc0];congr 2;exact Fin.ext (by dsimp only;rw [haq,mod_self])
 have hint:∀ a:Fin q,∀ r,0 < r->r < bLen a->∀ b:Fin q,p171 (cuts a) r≠cuts b:=by
  intro a r hr0 hrl b heq;have hv:=congrArg Fin.val heq;dsimp [p171] at hv;have ha:=a.2;have hb:=b.2;have hca:=(cuts a).2;have hcb:=(cuts b).2;dsimp [bLen] at hrl;split_ifs at hrl with h
  · have hlt:=hmono a ⟨a.1+1,h⟩ (by simp [Fin.lt_def]);have hca1:=(cuts ⟨a.1+1,h⟩).2;rw [mod_eq_of_lt (by omega)] at hv
    by_cases hba:b ≤ a
    · have:=hmono_le b a hba;omega
    · have hab1 : (⟨a.1+1,h⟩ : Fin q) ≤ b:=by show a.1+1 ≤ b.1;have : ¬ b.1 ≤ a.1:=hba;omega
      have:=hmono_le ⟨a.1+1,h⟩ b hab1;omega
  · have haq : a.1+1=q:=by omega
    have hb_le : (cuts b).1 ≤ (cuts a).1:=hmono_le b a (show b.1 ≤ a.1 by omega);have h0_le : (cuts ⟨0,hq⟩).1 ≤ (cuts b).1:=hmono_le ⟨0,hq⟩ b (show 0 ≤ b.1 by omega)
    by_cases hltM:(cuts a).1+r < M
    · rw [mod_eq_of_lt hltM] at hv;omega
    · have hsub : (cuts a).1+r - M < M:=by omega
      have hmod:((cuts a).1+r) % M=(cuts a).1+r - M:=by
       have hadd : (cuts a).1+r=((cuts a).1+r - M)+M:=by omega
       calc ((cuts a).1+r) % M=(((cuts a).1+r - M)+M) % M:=congrArg (· % M) hadd
        _=((cuts a).1+r - M) % M:=add_mod_right _ _
        _=(cuts a).1+r - M:=mod_eq_of_lt hsub
      rw [hmod] at hv;omega
 have hcov:∀ i:Fin M,∃ a:Fin q,∃ r < bLen a,p171 (cuts a) r=i:=by
  intro i;have hi:=i.2
  by_cases hlt0:i.1 < (cuts ⟨0,hq⟩).1
  · let a : Fin q:=⟨q - 1,by omega⟩;have hca:=(cuts a).2
    have hnot : ¬ (a.1+1 < q):=by dsimp [a];omega
    have hbL : bLen a=M - (cuts a).1+(cuts ⟨0,hq⟩).1:=by dsimp [bLen];rw [dif_neg hnot]
    refine ⟨a,M - (cuts a).1+i.1,by rw [hbL];omega,Fin.ext ?_⟩;dsimp [p171];rw [show (cuts a).1+(M - (cuts a).1+i.1)=i.1+M by omega,add_mod_right,mod_eq_of_lt hi]
  · let S:FV q:=FU.filter (fun a:Fin q=>(cuts a).1 ≤ i.1);have hSne : S.Nonempty:=⟨⟨0,hq⟩,mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩⟩;let a:Fin q:=S.max' hSne;have haS:(cuts a).1 ≤ i.1:=(mem_filter.mp (Finset.max'_mem S hSne)).2;refine ⟨a,i.1 - (cuts a).1,?_,Fin.ext ?_⟩
    · dsimp [bLen];split_ifs with h
      · have hnot:(⟨a.1+1,h⟩:Fin q)∉S:=fun hm=>by
         have:=Finset.le_max' S ⟨a.1+1,h⟩ hm;change a.1+1 ≤ a.1 at this;omega
        have hgt:i.1 < (cuts ⟨a.1+1,h⟩).1:=by simp only [S,mem_filter,Finset.mem_univ,true_and,not_le] at hnot;exact hnot
        omega
      · omega
    · dsimp [p171];rw [show (cuts a).1+(i.1 - (cuts a).1)=i.1 by omega,mod_eq_of_lt hi]
 exact ⟨hlen_bounds,hend,hint,hcov⟩
private lemma p196 {m v:ℕ} (_hm:1 ≤ m)
 (W:p147 m v) (hnb:∀ i:Fin (2*m),W.π i≠p169 i)
 (hdeg_ge2:∀ u:Fin v,2 ≤ (FU.filter (fun i:Fin (2*m)=>W.vert i=u)).card)
 (h2edge:∀ u:Fin v,(FU.filter (fun i:Fin (2*m)=>W.vert i=u)).card=2 ->∀ i:Fin (2*m),W.vert (p169 i)=u ->∀ k:Fin (2*m),u∈({W.vert k,W.vert (p169 k)}:FV v) ->({W.vert k,W.vert (p169 k)}:FV v)={W.vert i,W.vert (p169 i)} \/({W.vert k,W.vert (p169 k)}:FV v)={W.vert (p169 i),W.vert (p169 (p169 i))})
 {q:ℕ} (hq:1 ≤ q) (cuts:Fin q->Fin (2*m))
 (hmono:∀ a b:Fin q,a < b->(cuts a).1 < (cuts b).1)
 (hcuts_iff:∀ i:Fin (2*m),(∃ a:Fin q,cuts a=i)↔3 ≤ (FU.filter (fun k:Fin (2*m)=>W.vert k=W.vert i)).card) :
 let bLen:Fin q->ℕ:=fun a=>
  if h:a.1+1 < q then (cuts ⟨a.1+1,h⟩).1 - (cuts a).1
  else 2*m - (cuts a).1+(cuts ⟨0,hq⟩).1
 ∃ (partner:Fin q->Fin q) (dir:Fin q->Bool),
  ∀ a:Fin q,bLen (partner a)=bLen a /\
   ∀ r < bLen a,
    if dir a=true then
     W.π (p171 (cuts a) r)=p171 (cuts (partner a)) r /\
     W.ori (p171 (cuts a) r)=true
    else
     W.π (p171 (cuts a) r)=p171 (cuts (partner a)) (bLen a - 1 - r) /\
     W.ori (p171 (cuts a) r)=false:=by
 classical
 intro bLen;obtain ⟨hlen_bounds_raw,hend_raw,hint_raw,_⟩:=p195 hq cuts hmono;have hlen_bounds:∀ a:Fin q,1 ≤ bLen a/\bLen a ≤ 2*m:=hlen_bounds_raw;have hend:∀ a:Fin q,p171 (cuts a) (bLen a)=cuts ⟨(a.1+1) % q,mod_lt _ hq⟩:=hend_raw;have hint:∀ a:Fin q,∀ r,0 < r->r < bLen a->∀ b:Fin q,p171 (cuts a) r≠cuts b:=hint_raw
 have hdeg_int:∀ a:Fin q,∀ r,0 < r->r < bLen a ->(FU.filter (fun k:Fin (2*m)=>W.vert k=W.vert (p171 (cuts a) r))).card=2:=by
  intro a r hr0 hrl;have hge:=hdeg_ge2 (W.vert (p171 (cuts a) r))
  have hnot3:¬ (3 ≤ (FU.filter (fun k:Fin (2*m)=>W.vert k=W.vert (p171 (cuts a) r))).card):=by intro h3;obtain ⟨b,hb⟩:=(hcuts_iff _).mpr h3;exact hint a r hr0 hrl b hb.symm
  omega
 have hblock:∀ a:Fin q,∃ (b:Fin q) (d:Bool),bLen b=bLen a /\
  ∀ r < bLen a,
   if d=true then
    W.π (p171 (cuts a) r)=p171 (cuts b) r/\W.ori (p171 (cuts a) r)=true
   else
    W.π (p171 (cuts a) r)=p171 (cuts b) (bLen a - 1 - r)/\W.ori (p171 (cuts a) r)=false:=by
  intro a
  by_cases hori:W.ori (cuts a)=true
  ·
   have hc0:=W.compat' (cuts a);rw [if_neg (by rw [hori];decide)] at hc0;have h3a:3 ≤ (FU.filter (fun k:Fin (2*m)=>W.vert k=W.vert (cuts a))).card:=(hcuts_iff (cuts a)).mp ⟨a,rfl⟩
   have h3b:3 ≤ (FU.filter (fun k:Fin (2*m)=>W.vert k=W.vert (W.π (cuts a)))).card:=by rw [←hc0.1];exact h3a
   obtain ⟨b,hb⟩:=(hcuts_iff (W.π (cuts a))).mpr h3b
   have hstep:∀ r,r < bLen a->r < bLen b ->W.π (p171 (cuts a) r)=p171 (cuts b) r/\W.ori (p171 (cuts a) r)=true:=by
    intro r;induction r with
    | zero=>intro _ _;rw [p175,p175];exact ⟨hb.symm,hori⟩
    | succ r ihr=>
     intro hra hrb;obtain ⟨hπr,horir⟩:=ihr (by omega) (by omega);set p:=p171 (cuts a) r;set q':=p171 (cuts b) r;have hc:=W.compat' p;rw [if_neg (by rw [horir];decide),hπr] at hc
     have hdegp:(FU.filter (fun k:Fin (2*m)=>W.vert k=W.vert (p169 p))).card=2:=by rw [←p176];exact hdeg_int a (r+1) (by omega) hra
     have he_cases:=h2edge (W.vert (p169 p)) hdegp p rfl (p169 q') (by rw [←hc.2];simp)
     have he_eq:({W.vert (p169 q'),W.vert (p169 (p169 q'))}:FV v) =
      {W.vert (p169 p),W.vert (p169 (p169 p))}:=by
      rcases he_cases with h1 | h2
      · exfalso
        have h1':({W.vert q',W.vert (p169 q')}:FV v) =
         {W.vert (p169 q'),W.vert (p169 (p169 q'))}:=by
         rw [←doubleEdgeWalk_edgeOf_π W p,hπr] at h1;exact h1.symm
        rcases W.simple' q' (p169 q') h1' with h | h
        · exact W.m31' q' (congrArg W.vert h.symm)
        · exact hnb q' h.symm
      · exact h2
     have hq1_ne:p169 q'≠p169 p:=fun h=>W.π_ne p (hπr.trans (p174 h));have hπ1:W.π (p169 p)=p169 q':=((W.simple' (p169 p) (p169 q') he_eq.symm).resolve_left hq1_ne).symm
     have hori1:W.ori (p169 p)=true:=by by_contra h;have hf:=Bool.eq_false_iff.mpr h;have hc1:=W.compat' (p169 p);rw [if_pos hf,hπ1] at hc1;exact W.m31' (p169 q') (hc.2.symm.trans hc1.1)
     rw [p176,p176];exact ⟨hπ1,hori1⟩
   have hlen_eq:bLen b=bLen a:=by
    by_contra hne;rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hbpos:=(hlen_bounds b).1;obtain ⟨hπl,horil⟩:=hstep (bLen b - 1) (by omega) (by omega);have hc:=W.compat' (p171 (cuts a) (bLen b - 1));rw [if_neg (by rw [horil];decide),hπl,←p176,←p176,show bLen b - 1+1=bLen b by omega,hend b] at hc
      have h3:3 ≤ (FU.filter (fun k:Fin (2*m)=>W.vert k=W.vert (p171 (cuts a) (bLen b)))).card:=by rw [hc.2];exact (hcuts_iff _).mp ⟨_,rfl⟩
      have h2:=hdeg_int a (bLen b) (by omega) hlt;omega
    · have hapos:=(hlen_bounds a).1;obtain ⟨hπl,horil⟩:=hstep (bLen a - 1) (by omega) (by omega);have hc:=W.compat' (p171 (cuts a) (bLen a - 1));rw [if_neg (by rw [horil];decide),hπl,←p176,←p176,show bLen a - 1+1=bLen a by omega,hend a] at hc
      have h3:3 ≤ (FU.filter (fun k:Fin (2*m)=>W.vert k=W.vert (p171 (cuts b) (bLen a)))).card:=by rw [←hc.2];exact (hcuts_iff _).mp ⟨_,rfl⟩
      have h2:=hdeg_int b (bLen a) (by omega) hlt;omega
   refine ⟨b,true,hlen_eq,fun r hr=>?_⟩;rw [if_pos rfl];exact hstep r hr (hlen_eq.symm▸hr)
  ·
   have horif:W.ori (cuts a)=false:=Bool.eq_false_iff.mpr hori;have hc0:=W.compat' (cuts a);rw [if_pos horif] at hc0;have h3a:3 ≤ (FU.filter (fun k:Fin (2*m)=>W.vert k=W.vert (cuts a))).card:=(hcuts_iff (cuts a)).mp ⟨a,rfl⟩
   have h3b:3 ≤ (FU.filter (fun k:Fin (2*m)=>W.vert k=W.vert (p169 (W.π (cuts a))))).card:=by rw [←hc0.1];exact h3a
   obtain ⟨b_nxt,hbnxt⟩:=(hcuts_iff (p169 (W.π (cuts a)))).mpr h3b;let b:Fin q:=⟨(b_nxt.1+q - 1) % q,mod_lt _ hq⟩
   have hb_next:(⟨(b.1+1) % q,mod_lt _ hq⟩:Fin q)=b_nxt:=by have h:=p172 b_nxt;exact h
   have hπ0:W.π (cuts a)=p171 (cuts b) (bLen b - 1):=by have hbpos:=(hlen_bounds b).1;apply p174;rw [←p176,show bLen b - 1+1=bLen b by omega,hend b,hb_next,hbnxt]
   have hstep:∀ r,r < bLen a->r < bLen b ->W.π (p171 (cuts a) r)=p171 (cuts b) (bLen b - 1 - r)/\W.ori (p171 (cuts a) r)=false:=by
    intro r;induction r with
    | zero=>intro _ _;rw [p175,Nat.sub_zero];exact ⟨hπ0,horif⟩
    | succ r ihr=>
     intro hra hrb;obtain ⟨hπr,horir⟩:=ihr (by omega) (by omega);set p:=p171 (cuts a) r;set q':=p171 (cuts b) (bLen b - 1 - r);set q_prev:=p171 (cuts b) (bLen b - 1 - (r+1))
     have hnxt_q:p169 q_prev=q':=by rw [←p176];congr 1;omega
     have hc:=W.compat' p;rw [if_pos horir,hπr] at hc
     have hdegp:(FU.filter (fun k:Fin (2*m)=>W.vert k=W.vert (p169 p))).card=2:=by rw [←p176];exact hdeg_int a (r+1) (by omega) hra
     have he_cases:=h2edge (W.vert (p169 p)) hdegp p rfl q_prev (by rw [hnxt_q,←hc.2];simp)
     have he_eq:({W.vert q_prev,W.vert q'}:FV v) =
      {W.vert (p169 p),W.vert (p169 (p169 p))}:=by
      rw [hnxt_q] at he_cases;rcases he_cases with h1 | h2
      · exfalso
        have h1':({W.vert q_prev,W.vert q'}:FV v)={W.vert q',W.vert (p169 q')}:=by rw [h1,←doubleEdgeWalk_edgeOf_π W p,hπr]
        rcases W.simple' q_prev q' (by rw [hnxt_q];exact h1') with h | h
        · exact W.m31' q_prev (by rw [hnxt_q];exact congrArg W.vert h.symm)
        · exact hnb q_prev (by rw [hnxt_q];exact h.symm)
      · exact h2
     have hqp_ne:q_prev≠p169 p:=fun h=>by
      have hv1:W.vert (p169 p)=W.vert q':=hc.2
      have hv2 : W.vert (p169 (p169 p))=W.vert q':=by rw [←h,hnxt_q]
      exact W.m31' (p169 p) (hv1.trans hv2.symm)
     have hπ1:W.π (p169 p)=q_prev:=((W.simple' (p169 p) q_prev (by rw [hnxt_q];exact he_eq.symm)).resolve_left hqp_ne).symm
     have hori1:W.ori (p169 p)=false:=by by_contra h;have ht:=Bool.eq_true_of_not_eq_false h;have hc1:=W.compat' (p169 p);rw [if_neg (by rw [ht];decide),hπ1] at hc1;exact W.m31' q_prev (by rw [hnxt_q];exact hc1.1.symm.trans hc.2)
     rw [p176];exact ⟨hπ1,hori1⟩
   have hlen_eq:bLen b=bLen a:=by
    by_contra hne;rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hbpos:=(hlen_bounds b).1;obtain ⟨hπl,horil⟩:=hstep (bLen b - 1) (by omega) (by omega);have hc:=W.compat' (p171 (cuts a) (bLen b - 1));rw [if_pos horil] at hc;have hc2:=hc.2;rw [hπl,←p176,show bLen b - 1+1=bLen b by omega,show bLen b - 1 - (bLen b - 1)=0 by omega,p175] at hc2
      have h3:3 ≤ (FU.filter (fun k:Fin (2*m)=>W.vert k=W.vert (p171 (cuts a) (bLen b)))).card:=by rw [hc2];exact (hcuts_iff _).mp ⟨b,rfl⟩
      have h2:=hdeg_int a (bLen b) (by omega) hlt;omega
    · have hapos:=(hlen_bounds a).1;obtain ⟨hπl,horil⟩:=hstep (bLen a - 1) (by omega) (by omega);have hc:=W.compat' (p171 (cuts a) (bLen a - 1));rw [if_pos horil] at hc;have hc2:=hc.2;rw [hπl,←p176,show bLen a - 1+1=bLen a by omega,hend a] at hc2
      have h3:3 ≤ (FU.filter (fun k:Fin (2*m)=>W.vert k=W.vert (p171 (cuts b) (bLen b - 1 - (bLen a - 1))))).card:=by rw [←hc2];exact (hcuts_iff _).mp ⟨_,rfl⟩
      have h2:=hdeg_int b (bLen b - 1 - (bLen a - 1)) (by omega) (by omega);omega
   refine ⟨b,false,hlen_eq,fun r hr=>?_⟩;rw [if_neg (by decide),←hlen_eq];exact hstep r hr (hlen_eq.symm▸hr)
 exact ⟨fun a=>(hblock a).choose,fun a=>(hblock a).choose_spec.choose,fun a=>(hblock a).choose_spec.choose_spec⟩
private structure p197 (K m:ℕ) where
 w:Fin (2*m)->Fin 3
 q:Fin (6*K+1)
 cuts:Fin (6*K)->Fin (2*m+1)
 partner:Fin (6*K)->Fin (6*K+1)
 dir:Fin (6*K)->Bool
private lemma p197.m32 (K m:ℕ) (hm:1 ≤ m) :
 Finite (p197 K m) /\
 Nat.card (p197 K m) ≤ (9*(6*K+1)*(6*(6*K+1)) ^ (6*K)) ^ m:=by
 let equiv:p197 K m ≃
  ((Fin (2*m)->Fin 3)×Fin (6*K+1)×(Fin (6*K)->Fin (2*m+1)) ×
   (Fin (6*K)->Fin (6*K+1))×(Fin (6*K)->Bool)):={
  toFun:=fun c=>(c.w,c.q,c.cuts,c.partner,c.dir)
  invFun:=fun x=>⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2⟩
  left_inv:=fun ⟨_,_,_,_,_⟩=>rfl
  right_inv:=fun ⟨_,_,_,_,_⟩=>rfl
 }
 have hfin:Finite (p197 K m):=Finite.of_equiv _ equiv.symm;refine ⟨hfin,?_⟩
 have h2m1:2*m+1 ≤ 3 ^ m:=by
  clear equiv hfin
  induction m with
  | zero=>omega
  | succ m ih=>
   by_cases hm0:m=0
   · subst hm0;norm_num
   · have:=ih (by omega)
     calc 2*(m+1)+1 ≤ 3*(2*m+1):=by omega
      _ ≤ 3*3 ^ m:=mul_le_mul_left 3 this
      _=3 ^ (m+1):=by ring
 have hcard:Nat.card (p197 K m) =3 ^ (2*m)*(6*K+1)*(2*m+1) ^ (6*K)*(6*K+1) ^ (6*K)*2 ^ (6*K):=by rw [card_congr equiv];simp only [card_eq_fintype_card,Fintype.card_prod,card_fun,card_fin,Fintype.card_bool];ring
 rw [hcard]
 have h1 : 3 ^ (2*m)=9 ^ m:=by rw [pow_mul];norm_num
 have h2:6*K+1 ≤ (6*K+1) ^ m:=by
  calc 6*K+1=(6*K+1) ^ 1:=(pow_one _).symm
   _ ≤ (6*K+1) ^ m:=pow_le_pow_right (by omega) hm
 have h3:(2*m+1) ^ (6*K) ≤ (3 ^ (6*K)) ^ m:=by
  calc (2*m+1) ^ (6*K) ≤ (3 ^ m) ^ (6*K):=Nat.pow_le_pow_left h2m1 _
   _=(3 ^ (6*K)) ^ m:=by rw [←pow_mul,mul_comm,pow_mul]
 have h4:(6*K+1) ^ (6*K) ≤ ((6*K+1) ^ (6*K)) ^ m:=by
  calc (6*K+1) ^ (6*K)=((6*K+1) ^ (6*K)) ^ 1:=(pow_one _).symm
   _ ≤ ((6*K+1) ^ (6*K)) ^ m:=pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) hm
 have h5:2 ^ (6*K) ≤ (2 ^ (6*K)) ^ m:=by
  calc 2 ^ (6*K)=(2 ^ (6*K)) ^ 1:=(pow_one _).symm
   _ ≤ (2 ^ (6*K)) ^ m:=pow_le_pow_right (Nat.one_le_pow _ _ (by norm_num)) hm
 calc 3 ^ (2*m)*(6*K+1)*(2*m+1) ^ (6*K)*(6*K+1) ^ (6*K)*2 ^ (6*K)
       ≤ 9 ^ m*(6*K+1) ^ m*(3 ^ (6*K)) ^ m*((6*K+1) ^ (6*K)) ^ m*(2 ^ (6*K)) ^ m:=by rw [h1];gcongr
  _=(9*(6*K+1)*(3 ^ (6*K)*(6*K+1) ^ (6*K)*2 ^ (6*K))) ^ m:=by rw [←mul_pow,←mul_pow,←mul_pow,←mul_pow];congr 1;ring
  _=(9*(6*K+1)*(6*(6*K+1)) ^ (6*K)) ^ m:=by
       congr 2
       calc 3 ^ (6*K)*(6*K+1) ^ (6*K)*2 ^ (6*K)
             =(3*(6*K+1)*2) ^ (6*K):=by rw [←mul_pow,←mul_pow]
        _=(6*(6*K+1)) ^ (6*K):=by congr 1;ring
private def p198 (K m:ℕ) {v:ℕ} (W:p147 m v) (code:p197 K m):Prop:=
 let Lw:=(FR (2*m)).map (fun i=>(i,code.w i));let pairs:=(p177 [] [] Lw).2;let coreList:=(FR (2*m)).filter (fun i=>(code.w i).1 == 2)
 (∀ a b,(a,b)∈pairs->W.π a=b/\W.π b=a/\W.ori a=false/\W.ori b=false) /\
 (∀ i : Fin (2*m),code.w i≠⟨2,by omega⟩->∃ j,(i,j)∈pairs\/(j,i)∈pairs) /\
 (coreList.length=0 \/
  ∃ (m₀:ℕ) (_hm₀:1 ≤ m₀) (hlen:coreList.length=2*m₀),
   let emb : Fin (2*m₀)->Fin (2*m):=fun k=>coreList.get ⟨k.1,by rw [hlen];exact k.2⟩
   if hq0:code.q.1=0 then
    ∀ k:Fin (2*m₀),W.π (emb k)=emb (p171 k m₀)/\W.ori (emb k)=true
   else
    ∃ (hcuts_lt : ∀ a : Fin code.q.1,(code.cuts ⟨a.1,by have:=a.2;have:=code.q.2;omega⟩).1 < 2*m₀)
     (_hcuts_mono:∀ a b:Fin code.q.1,a < b ->(code.cuts ⟨a.1,by have:=a.2;have:=code.q.2;omega⟩).1 <
      (code.cuts ⟨b.1,by have:=b.2;have:=code.q.2;omega⟩).1),
     let cutAt:Fin code.q.1->Fin (2*m₀):=fun a=>⟨(code.cuts ⟨a.1,by have:=a.2;have:=code.q.2;omega⟩).1,hcuts_lt a⟩
     let bLen:Fin code.q.1->ℕ:=fun a=>
      if h:a.1+1 < code.q.1 then (cutAt ⟨a.1+1,h⟩).1 - (cutAt a).1
      else 2*m₀ - (cutAt a).1+(cutAt ⟨0,by omega⟩).1
     ∀ a:Fin code.q.1,
      ∃ (hb_lt : (code.partner ⟨a.1,by have:=a.2;have:=code.q.2;omega⟩).1 < code.q.1),
       let b : Fin code.q.1:=⟨(code.partner ⟨a.1,by have:=a.2;have:=code.q.2;omega⟩).1,hb_lt⟩
       bLen b=bLen a /\
       ∀ r < bLen a,
        if code.dir ⟨a.1,by have:=a.2;have:=code.q.2;omega⟩=true then
         W.π (emb (p171 (cutAt a) r))=emb (p171 (cutAt b) r) /\
         W.ori (emb (p171 (cutAt a) r))=true
        else
         W.π (emb (p171 (cutAt a) r))=emb (p171 (cutAt b) (bLen a - 1 - r)) /\
         W.ori (emb (p171 (cutAt a) r))=false)
private lemma p199 (K m v:ℕ) (hm:1 ≤ m) (hle:m ≤ v+K)
 (W:p147 m v) :
 ∃ code:p197 K m,p198 K m W code:=by
 classical
 obtain ⟨w,_,_,hpairs,hcov,hcore⟩:=p192 K m v hm hle W;rcases hcore with hlen0 | ⟨m₀,v₀',hm₀,hlen,W0,hle₀,hnb0,hemb0⟩
 · refine ⟨⟨w,⟨0,by omega⟩,fun _=>⟨0,by omega⟩,fun _=>⟨0,by omega⟩,fun _=>false⟩,hpairs,hcov,Or.inl hlen0⟩
 · obtain ⟨hdeg_ge2_raw,h2edge,hCuts_le_raw⟩:=p193 hm₀ hle₀ W0 hnb0;let deg:Fin v₀'->ℕ:=fun u=>(FU.filter (fun i:Fin (2*m₀)=>W0.vert i=u)).card;let Branch:Finset (Fin v₀'):=FU.filter (fun u:Fin v₀'=>3 ≤ deg u);let Cuts:Finset (Fin (2*m₀)):=FU.filter (fun i:Fin (2*m₀)=>W0.vert i∈Branch);have hdeg_ge2:∀ u:Fin v₀',2 ≤ deg u:=hdeg_ge2_raw;have hCuts_le:Cuts.card ≤ 6*K:=hCuts_le_raw
   have h2m0_le:2*m₀ ≤ 2*m:=by rw [←hlen];exact (List.length_filter_le ..).trans (by simp)
   by_cases hC0:Cuts.card=0
   · have hdeg2:∀ u:Fin v₀',deg u=2:=by
      intro u;have hge:=hdeg_ge2 u;by_contra hne
      have h3 : 3 ≤ deg u:=by omega
      obtain ⟨i,hi⟩:=W0.surj u;have hiC:i∈Cuts:=mem_filter.mpr ⟨Finset.mem_univ _,mem_filter.mpr ⟨Finset.mem_univ _,hi▸h3⟩⟩;have:=card_pos.mpr ⟨i,hiC⟩;omega
     have hcase0:=p194 hm₀ W0 hnb0 hdeg2 (fun u=>h2edge u (hdeg2 u));refine ⟨⟨w,⟨0,by omega⟩,fun _=>⟨0,by omega⟩,fun _=>⟨0,by omega⟩,fun _=>false⟩,hpairs,hcov,Or.inr ⟨m₀,hm₀,hlen,?_⟩⟩;rw [dif_pos rfl];intro k;have hk:=hemb0 k;have h0:=hcase0 k;exact ⟨by rw [hk.1,h0.1],hk.2.trans h0.2⟩
   · have hq_pos : 1 ≤ Cuts.card:=by omega
     set q:=Cuts.card;let cutsL:=Cuts.sort (· ≤ ·);have hcutsL_len:cutsL.length=q:=Cuts.length_sort (· ≤ ·);let cutsFun : Fin q->Fin (2*m₀):=fun a=>cutsL.get ⟨a.1,by rw [hcutsL_len];exact a.2⟩
     have hcuts_mono:∀ a b:Fin q,a < b->(cutsFun a).1 < (cutsFun b).1:=by
      intro a b hab;have hpw:cutsL.Pairwise (· ≤ ·):=Cuts.pairwise_sort (· ≤ ·);have hnd:cutsL.Nodup:=Cuts.sort_nodup (· ≤ ·);have hle':cutsFun a ≤ cutsFun b:=(List.pairwise_iff_get.mp hpw) ⟨a.1,by rw [hcutsL_len];exact a.2⟩ ⟨b.1,by rw [hcutsL_len];exact b.2⟩ hab
      have hne':cutsFun a≠cutsFun b:=fun h=>by
       have hget:=(List.Nodup.get_inj_iff hnd).mp h;have hv:a.1=b.1:=congrArg (fun x:Fin cutsL.length=>x.1) hget;exact ne_of_lt hab (Fin.ext hv)
      exact (lt_of_le_of_ne hle' hne':cutsFun a < cutsFun b)
     have hcuts_iff:∀ i:Fin (2*m₀),(∃ a:Fin q,cutsFun a=i)↔3 ≤ deg (W0.vert i):=by
      intro i;constructor
      · rintro ⟨a,rfl⟩
        have hmC:cutsFun a∈Cuts:=(Finset.mem_sort (· ≤ ·)).mp (get_mem _ _);exact (mem_filter.mp (mem_filter.mp hmC).2).2
      · intro h3;have hiC:i∈Cuts:=mem_filter.mpr ⟨Finset.mem_univ _,mem_filter.mpr ⟨Finset.mem_univ _,h3⟩⟩;have hiL:i∈cutsL:=(Finset.mem_sort (· ≤ ·)).mpr hiC;obtain ⟨idx,hidx⟩:=List.mem_iff_get.mp hiL;exact ⟨⟨idx.1,by rw [←hcutsL_len];exact idx.2⟩,hidx⟩
     obtain ⟨partnerFun,dirFun,hblocks⟩:=p196 hm₀ W0 hnb0 hdeg_ge2 h2edge hq_pos cutsFun hcuts_mono hcuts_iff
     let code:p197 K m:={
      w:=w
      q:=⟨q,by omega⟩
      cuts:=fun j=>if h : j.1 < q then ⟨(cutsFun ⟨j.1,h⟩).1,by have:=(cutsFun ⟨j.1,h⟩).2;omega⟩ else ⟨0,by omega⟩
      partner:=fun j=>if h : j.1 < q then ⟨(partnerFun ⟨j.1,h⟩).1,by have:=(partnerFun ⟨j.1,h⟩).2;omega⟩ else ⟨0,by omega⟩
      dir:=fun j=>if h:j.1 < q then dirFun ⟨j.1,h⟩ else false
     }
     refine ⟨code,hpairs,hcov,Or.inr ⟨m₀,hm₀,hlen,?_⟩⟩;rw [dif_neg (by dsimp [code];omega)]
     have hcut_eq:∀ a:Fin code.q.1,(code.cuts ⟨a.1,by have:=a.2;have:=code.q.2;omega⟩).1=(cutsFun a).1:=fun a=>by
      dsimp [code];rw [dif_pos a.2]
     refine ⟨fun a=>by rw [hcut_eq a];exact (cutsFun a).2,fun a b hab=>by rw [hcut_eq a,hcut_eq b];exact hcuts_mono a b hab,fun a=>?_⟩
     have hpart_eq : (code.partner ⟨a.1,by have:=a.2;have:=code.q.2;omega⟩).1=(partnerFun a).1:=by dsimp [code];rw [dif_pos a.2]
     have hdir_eq : code.dir ⟨a.1,by have:=a.2;have:=code.q.2;omega⟩=dirFun a:=by have haq:a.1 < q:=a.2;change (if h:a.1 < q then dirFun ⟨a.1,h⟩ else false)=dirFun a;rw [dif_pos haq]
     refine ⟨by rw [hpart_eq];exact (partnerFun a).2,?_⟩
     have hcutAt_eq : ∀ x : Fin q,(⟨(code.cuts ⟨x.1,by have:=x.2;have:=code.q.2;omega⟩).1,
      by rw [hcut_eq x];exact (cutsFun x).2⟩ : Fin (2*m₀))=cutsFun x:=fun x=>
      Fin.ext (hcut_eq x)
     let b_idx : Fin q:=⟨(code.partner ⟨a.1,by have:=a.2;have:=code.q.2;omega⟩).1,
      by rw [hpart_eq];exact (partnerFun a).2⟩
     have hb_eq:b_idx=partnerFun a:=Fin.ext hpart_eq;have hba:=hblocks a;dsimp only
     have hbLen_eq:∀ x:Fin q,
      (if h:x.1+1 < code.q.1 then
       (code.cuts ⟨x.1+1,by have:=code.q.2;omega⟩).1 - (code.cuts ⟨x.1,by have:=x.2;have:=code.q.2;omega⟩).1
       else 2*m₀ - (code.cuts ⟨x.1,by have:=x.2;have:=code.q.2;omega⟩).1 +(code.cuts ⟨0,by have:=code.q.2;omega⟩).1) =
      (if h:x.1+1 < q then (cutsFun ⟨x.1+1,h⟩).1 - (cutsFun x).1
       else 2*m₀ - (cutsFun x).1+(cutsFun ⟨0,hq_pos⟩).1):=fun x=>by
      split_ifs with h
      · rw [hcut_eq ⟨x.1+1,h⟩,hcut_eq x]
      · rw [hcut_eq x,hcut_eq ⟨0,hq_pos⟩]
     refine ⟨by rw [hbLen_eq b_idx,hbLen_eq a,hb_eq];exact hba.1,fun r hr=>?_⟩;rw [hbLen_eq a] at hr;have hstep:=hba.2 r hr;dsimp only at hstep;rw [hdir_eq,hcutAt_eq a,hcutAt_eq b_idx,hb_eq,hbLen_eq a]
     by_cases hd:dirFun a=true
     · rw [if_pos hd] at hstep ⊢;have hk:=hemb0 (p171 (cutsFun a) r);exact ⟨by rw [hk.1,hstep.1],hk.2.trans hstep.2⟩
     · rw [if_neg hd] at hstep ⊢;have hk:=hemb0 (p171 (cutsFun a) r);exact ⟨by rw [hk.1,hstep.1],hk.2.trans hstep.2⟩
private lemma p200 {K m v₁ v2:ℕ}
 (W1:p147 m v₁) (W2:p147 m v2) (code:p197 K m)
 (h₁:p198 K m W1 code) (h₂:p198 K m W2 code) :
 W1.π=W2.π/\W1.ori=W2.ori:=by
 have hpoint:∀ i:Fin (2*m),W1.π i=W2.π i/\W1.ori i=W2.ori i:=by
  intro i
  by_cases hw2 : code.w i=⟨2,by omega⟩
  · have hi_mem:i∈(FR (2*m)).filter (fun j=>(code.w j).1 == 2):=List.mem_filter.mpr ⟨mem_finRange i,beq_iff_eq.mpr (by rw [hw2])⟩;obtain ⟨idx,hidx⟩:=List.mem_iff_get.mp hi_mem
    have hlen_ne:((FR (2*m)).filter (fun j=>(code.w j).1 == 2)).length≠0:=by have:=idx.2;omega
    rcases h₁.2.2 with h0 | ⟨m₀₁,hm₀₁,hlen1,hcore1⟩
    · exact (hlen_ne h0).elim
    rcases h₂.2.2 with h0 | ⟨m₀₂,hm₀₂,hlen2,hcore2⟩
    · exact (hlen_ne h0).elim
    have hm_eq : m₀₁=m₀₂:=by omega
    subst hm_eq;let k : Fin (2*m₀₁):=⟨idx.1,by rw [←hlen1];exact idx.2⟩;have hemb_k : ((FR (2*m)).filter (fun j=>(code.w j).1 == 2)).get ⟨k.1,by rw [hlen1];exact k.2⟩=i:=hidx
    by_cases hq0:code.q.1=0
    · rw [dif_pos hq0] at hcore1 hcore2;have c1:=hcore1 k;have c2:=hcore2 k;dsimp only at c1 c2;rw [hemb_k] at c1 c2;exact ⟨c1.1.trans c2.1.symm,c1.2.trans c2.2.symm⟩
    · rw [dif_neg hq0] at hcore1 hcore2;obtain ⟨hcuts_lt1,hcuts_mono1,hbl1⟩:=hcore1;obtain ⟨hcuts_lt2,_,hbl2⟩:=hcore2
      have hq_pos : 1 ≤ code.q.1:=by omega
      let cutAt:Fin code.q.1->Fin (2*m₀₁):=fun a=>⟨(code.cuts ⟨a.1,by have:=a.2;have:=code.q.2;omega⟩).1,hcuts_lt1 a⟩;have hgeom:=p195 hq_pos cutAt hcuts_mono1;obtain ⟨a,r,hr,hshift_k⟩:=hgeom.2.2.2 k;obtain ⟨hb₁,_,hblk1⟩:=hbl1 a;obtain ⟨hb₂,_,hblk2⟩:=hbl2 a;have hr1:=hblk1 r hr;have hr2:=hblk2 r hr
      have hkey:((FR (2*m)).filter (fun j=>(code.w j).1 == 2)).get
       ⟨(p171 (cutAt a) r).1,by rw [hlen1];exact (p171 (cutAt a) r).2⟩=i:=by
       rw [hshift_k];exact hemb_k
      dsimp only at hr1 hr2;rw [hkey] at hr1 hr2
      by_cases hdir : code.dir ⟨a.1,by have:=a.2;have:=code.q.2;omega⟩=true
      · rw [if_pos hdir] at hr1 hr2;exact ⟨hr1.1.trans hr2.1.symm,hr1.2.trans hr2.2.symm⟩
      · rw [if_neg hdir] at hr1 hr2;exact ⟨hr1.1.trans hr2.1.symm,hr1.2.trans hr2.2.symm⟩
  · obtain ⟨j,hj⟩:=h₁.2.1 i hw2;rcases hj with h | h
    · have p1:=h₁.1 i j h;have p2:=h₂.1 i j h;exact ⟨p1.1.trans p2.1.symm,p1.2.2.1.trans p2.2.2.1.symm⟩
    · have p1:=h₁.1 j i h;have p2:=h₂.1 j i h;exact ⟨p1.2.1.trans p2.2.1.symm,p1.2.2.2.trans p2.2.2.2.symm⟩
 exact ⟨Equiv.ext fun i=>(hpoint i).1,funext fun i=>(hpoint i).2⟩
private theorem p201 {v₀:ℕ} {K0:Faces v₀} (hK0:SC K0)
 (hloc0:LE 2 (RK K0)) :
 ∃ C:ℝ,0 < C/\∀ N:ℕ,(count K0 2 N:ℝ) ≤ C ^ N:=by
 classical
 let K:ℕ:=v₀*v₀+1;let Bwalk:ℕ:=9*(6*K+1)*(6*(6*K+1)) ^ (6*K);let B:ℕ:=8*Bwalk
 have hBwalk_pos:1 ≤ Bwalk:=by
  dsimp [Bwalk]
  have h1 : 1 ≤ 9*(6*K+1):=by omega
  have h2 : 1 ≤ (6*(6*K+1)) ^ (6*K):=Nat.one_le_pow _ _ (by omega);exact Nat.mul_pos h1 h2
 have hB_pos : 1 ≤ B:=by dsimp [B];omega
 let Code (n:ℕ):Type:={tr:p144 // tr.size=n}×p197 K (n / 2+1)
 have hCode_fin:∀ n,Finite (Code n):=fun n=>by
  have:Finite {tr:p144 // tr.size=n}:=(p144.m11 n).1;have : Finite (p197 K (n / 2+1)):=(p197.m32 K (n / 2+1) (by omega)).1;exact inferInstance
 have hCode_card:∀ n,1 ≤ n->Nat.card (Code n) ≤ B ^ n:=fun n hn=>by
  have h1:=(p144.m11 n).2;have h2:=(p197.m32 K (n / 2+1) (by omega)).2
  have hpow2:2 ^ (2*n+1) ≤ 8 ^ n:=by
   calc 2 ^ (2*n+1) ≤ 2 ^ (3*n):=pow_le_pow_right (by norm_num) (by omega)
    _=(2 ^ 3) ^ n:=pow_mul 2 3 n
    _=8 ^ n:=by norm_num
  have hmle : n / 2+1 ≤ n:=by omega
  have hpowW:Bwalk ^ (n / 2+1) ≤ Bwalk ^ n:=pow_le_pow_right hBwalk_pos hmle;dsimp only [Code];rw [card_prod]
  calc Nat.card {tr:p144 // tr.size=n}*Nat.card (p197 K (n / 2+1))
        ≤ 8 ^ n*Bwalk ^ n:=mul_le_mul (h1.trans hpow2) (h2.trans hpowW)
   _=B ^ n:=by dsimp only [B];rw [←mul_pow]
 have hex_for_n:∀ {v:ℕ} {K':Faces v} (hK':SC K') (hv':0 < v)
  (hconn':∀ a b:Fin v,p70 K' a b) (hloc':LE 2 (RK K'))
  (_hE:Nat.card (p75 K')+2 - Nat.card (p76 K') - v ≤ K)
  {n:ℕ} (htop:Nat.card (p76 K')=n),
  ∃ (c:Code n) (W:p147 (n / 2+1) v) (φ:Fin n×Fin 3->Fin v)
   (h2m:2*(n / 2+1)=n+2) (hn_pos:1 ≤ n),
   p198 K (n / 2+1) W c.2 /\
   FSJ φ /\
   (∀ p q,p149 c.1.1 c.1.2 h2m hn_pos W.π W.ori p q↔φ p=φ q) /\
   (∀ t:p76 K',∃ i:Fin n,t.1={φ (i,⟨0,by omega⟩),φ (i,⟨1,by omega⟩),φ (i,⟨2,by omega⟩)}) /\
   (∀ i : Fin n,({φ (i,⟨0,by omega⟩),φ (i,⟨1,by omega⟩),φ (i,⟨2,by omega⟩)} : FV v)∈K' /\({φ (i,⟨0,by omega⟩),φ (i,⟨1,by omega⟩),φ (i,⟨2,by omega⟩)} : FV v).card=3):=by
  intro v K' hK' hv' hconn' hloc' hE n htop;subst htop;obtain ⟨hn_pos,h2m,hm_le_raw,tr,htr,W,φ,hsurj,hrel,htris,htri_mem⟩:=p168 hK' hv' hconn' hloc'
  have hm_le : Nat.card (p76 K') / 2+1 ≤ v+K:=by omega
  obtain ⟨wcode,hwvalid⟩:=p199 K (Nat.card (p76 K') / 2+1) v (by omega) hm_le W;exact ⟨(⟨tr,htr⟩,wcode),W,φ,h2m,hn_pos,hwvalid,hsurj,hrel,htris,htri_mem⟩
 have hex_data:∀ {n:ℕ} (M:p136 2 v₀ n),
  ∃ (c:Code n) (W:p147 (n / 2+1) M.v) (φ:Fin n×Fin 3->Fin M.v)
   (h2m:2*(n / 2+1)=n+2) (hn_pos:1 ≤ n),
   p198 K (n / 2+1) W c.2 /\
   FSJ φ /\
   (∀ p q,p149 c.1.1 c.1.2 h2m hn_pos W.π W.ori p q↔φ p=φ q) /\
   (∀ t:p76 M.K,∃ i:Fin n,t.1={φ (i,⟨0,by omega⟩),φ (i,⟨1,by omega⟩),φ (i,⟨2,by omega⟩)}) /\
   (∀ i : Fin n,({φ (i,⟨0,by omega⟩),φ (i,⟨1,by omega⟩),φ (i,⟨2,by omega⟩)} : Finset (Fin M.v))∈M.K /\({φ (i,⟨0,by omega⟩),φ (i,⟨1,by omega⟩),φ (i,⟨2,by omega⟩)} : Finset (Fin M.v)).card=3):=fun M=>
  hex_for_n M.hK M.hv M.hconn M.hloc
   (by have:=p143 M.hK M.hv M.hconn M.hZ2;dsimp [K];omega) M.htop
 refine p137 (d:=2) (v₀:=v₀) (K0:=K0)
  (by norm_num) (by norm_num) hK0 hloc0 B hB_pos Code hCode_fin hCode_card ?_
  (fun _ M=>(hex_data M).choose) ?_
 · intro M;have h4:=(p141 M.hK M.hv M.hloc).2.2.2.2;have h0:Nat.card (p76 M.K)=0:=M.htop;omega
 · intro n M1 M2 hcode_eq;have h1:=(hex_data M1).choose_spec;have h2:=(hex_data M2).choose_spec;set c:=(hex_data M1).choose;rw [←hcode_eq] at h2;obtain ⟨W1,φ₁,h2m,hn_pos,hv₁,hsurj1,hrel1,htris1,htri_mem1⟩:=h1;obtain ⟨W2,φ₂,_,_,hv₂,hsurj2,hrel2,htris2,htri_mem2⟩:=h2;obtain ⟨hπ_eq,hori_eq⟩:=p200 W1 W2 c.2 hv₁ hv₂;have hpure1:=(p141 M1.hK M1.hv M1.hloc).2.2.1;have hpure2:=(p141 M2.hK M2.hv M2.hloc).2.2.1;rw [←hπ_eq,←hori_eq] at hrel2
   exact p150 hpure1 hpure2 c.1.1 c.1.2 h2m hn_pos W1.π W1.ori
    φ₁ φ₂ hsurj1 hsurj2 hrel1 hrel2 htris1 htris2 htri_mem1 htri_mem2
private theorem H1_all:OMA.R_mo_89055_R1_H2_R1.H1:=by
 intro d v₀ K0 hd hd2 hK0 hloc0
 have hd_cases : d=1\/d=2:=by omega
 rcases hd_cases with rfl | rfl
 · exact p140 hK0 hloc0
 · exact p201 hK0 hloc0
end DoubleEdgeWalkCounting
end
end OMA.P_mo_89055_R1_H2_R1_H1
theorem OMA.solution : OMA.R_mo_89055_R1_H2_R1.H1 := OMA.P_mo_89055_R1_H2_R1_H1.H1_all
