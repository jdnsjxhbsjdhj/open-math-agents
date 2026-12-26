-- Proof adapted from scduko/Big-Line-or-Big-Clique (Apache-2.0, Scott Duke Kominers, Hexagon 2612.01532v1, PALOMAR-2026-12-25-000076).
import OMAStatements.S_wp_big_line_big_clique_conjecture
import Mathlib
abbrev Z:=ℝ
abbrev PM:=MeasureTheory.ProbabilityMeasure
abbrev Z1:=Finset
theorem Z2 {α:Type*} {s t:Finset α} (h:s⊆t):s.card<=t.card:=Finset.card_le_card h
theorem Z3 {α:Type*} {p:α->Prop} [DecidablePred p] {s:Finset α} {a:α}:a∈s.filter p->a∈s/\p a:=Finset.mem_filter.mp
theorem Z4 {α:Type*} {p:α->Prop} [DecidablePred p] {s:Finset α} {a:α}:a∈s/\p a->a∈s.filter p:=Finset.mem_filter.mpr
theorem Z5 {α β:Type*} [DecidableEq β] {s:Finset α} {f:α->β} {b:β}:b∈s.image f->∃ a∈s,f a=b:=Finset.mem_image.mp
theorem Z6 {α:Type*} [Semiring α] [PartialOrder α] [IsOrderedRing α] (n:ℕ):(0:α)<=n:=Nat.cast_nonneg n
theorem Z7 {α:Type*} [MeasurableSpace α] (μ:MeasureTheory.Measure α) [MeasureTheory.IsFiniteMeasure μ] (s:Set α):μ s≠⊤:=MeasureTheory.measure_ne_top μ s
theorem Z8 {α:Type*} [Mul α] [Zero α] [Preorder α] [PosMulMono α] {a b c:α} (h:a<=b) (hc:0<=c):c*a<=c*b:=mul_le_mul_of_nonneg_left h hc
theorem Z9 {α:Type*} [Mul α] [Zero α] [Preorder α] [MulPosMono α] {a b c:α} (h:a<=b) (hc:0<=c):a*c<=b*c:=mul_le_mul_of_nonneg_right h hc
theorem Za {α:Type*} [MeasurableSpace α] {μ:MeasureTheory.Measure α} {s t:Set α} (h:s⊆t) (ht:μ t=0):μ s=0:=MeasureTheory.measure_mono_null h ht
theorem Zb {α:Type*} [MeasurableSpace α] {μ:MeasureTheory.Measure α} {s t:Set α} (h:s⊆t):μ s<=μ t:=MeasureTheory.measure_mono h
theorem Zc {α:Type*} {p:α->Prop} {a:α}:(a∈{x | p x})=p a:=Set.mem_ofPred_eq
theorem Zd {α:Type*} [MeasurableSpace α] [MeasurableSingletonClass α] (x:α):MeasurableSet ({x}:Set α):=measurableSet_singleton x
theorem Ze {α β:Type*} [TopologicalSpace α] [TopologicalSpace β] {b:β}:Continuous (fun _:α=>b):=continuous_const
open Finset (card_biUnion card_biUnion_le card_filter card_filter_add_card_filter_not card_filter_le card_image_le card_insert_of_notMem card_le_card_of_injOn card_le_mul_card_image card_pair card_product card_range card_sdiff_of_subset card_union_of_disjoint coe_filter coe_image coe_insert coe_range coe_subset disjoint_filter empty_subset filter_congr filter_eq_empty_iff filter_image filter_subset filter_true_of_mem image_subset_image insert_subset mem_filter mem_image_of_mem mem_insert_of_mem mem_product mem_union_left mem_union_right mul_sum single_le_sum sum_add_distrib sum_congr sum_const sum_div sum_image sum_le_sum sum_le_sum_of_subset sum_le_sum_of_subset_of_nonneg sum_mul sum_mul_sum sum_neg_distrib sum_nonneg sum_product sum_sub_distrib)
open Metric (ball closedBall cthickening cthickening_singleton infDist isBounded_closedBall isClosed_closedBall isCompact_of_isClosed_isBounded isOpen_ball mem_ball mem_ball_self mem_closedBall mem_thickening_iff thickening)
open ENNReal (ofReal_lt_ofReal_iff ofReal_lt_ofReal_iff_of_nonneg ofReal_ne_top ofReal_pos ofReal_toReal toReal_add toReal_eq_zero_iff toReal_lt_toReal toReal_mono toReal_nonneg toReal_ofReal toReal_pos toReal_zero)
open Real (sq_sqrt sqrt_le_sqrt sqrt_nonneg sqrt_sq)
open Function (Injective)
open LinearEquiv (coe_toAffineEquiv refl_apply refl_symm smulOfNeZero)
open AffineEquiv (constVAdd constVAdd_apply)
open AffineMap (continuous_of_finiteDimensional lineMap lineMap_apply lineMap_apply_module lineMap_mem_affineSpan_pair)
open EReal (coe_eq_coe_iff coe_injective coe_le_coe_iff coe_lt_coe_iff measurableEmbedding_coe)
section
open Set
namespace BLBC
abbrev Pt:=Z×Z
theorem d4 (p q:Pt):dist p q=max |p.1-q.1| |p.2-q.2|:=by simp[Prod.dist_eq,Real.dist_eq]
def Sees (P:Z1 Pt) (p q:Pt):Prop:=
 p≠q/\∀ r∈P,¬ Sbtw Z p r q
theorem Sees.symm {P:Z1 Pt} {p q:Pt} (h:Sees P p q):Sees P q p:=
 ⟨h.1.symm,fun r hr hb=>h.2 r hr (sbtw_comm.mp hb)⟩
theorem ar {P:Z1 Pt} {p q:Pt} (hpq:p≠q)
  (h:¬ Sees P p q):∃ r∈P,Sbtw Z p r q:= by
 by_contra h'
 push Not at h';exact h ⟨hpq,h'⟩
def IsVisibleClique (P S:Z1 Pt):Prop:=
 S⊆P/\(S:Set Pt).Pairwise (Sees P)
def HasKCollinear (k:ℕ) (P:Z1 Pt):Prop:=
 ∃ S⊆P,S.card=k/\Collinear Z (S:Set Pt)
def NoKCollinear (k:ℕ) (P:Z1 Pt):Prop:=
 ∀ S⊆P,S.card=k->¬ Collinear Z (S:Set Pt)
theorem eA (k:ℕ) (P:Z1 Pt):NoKCollinear k P↔¬ HasKCollinear k P:=by
 unfold NoKCollinear HasKCollinear;constructor
 · rintro h ⟨S,hS,hc,wx⟩;exact h S hS hc wx
 · intro h S hS hc wx;exact h ⟨S,hS,hc,wx⟩
theorem HasKCollinear.mono {k:ℕ} {P Q:Z1 Pt} (h:HasKCollinear k P) (hPQ:P⊆Q) :
  HasKCollinear k Q:= by
 obtain ⟨S,hS,hc,wx⟩:=h;exact ⟨S,hS.trans hPQ,hc,wx⟩
theorem NoKCollinear.mono {k:ℕ} {P Q:Z1 Pt} (h:NoKCollinear k Q) (hPQ:P⊆Q) :
  NoKCollinear k P:=
 fun S hS=>h S (hS.trans hPQ)
theorem HasKCollinear.of_le {j k:ℕ} {P:Z1 Pt} (h:HasKCollinear k P) (hjk:j<=k) :
  HasKCollinear j P:= by
 obtain ⟨S,hS,hc,wx⟩:=h;obtain ⟨T,hTS,hT⟩:=Finset.exists_subset_card_eq (hc ▸ hjk:j<=S.card)
 exact ⟨T,hTS.trans hS,hT,wx.subset (by exact_mod_cast hTS)⟩
theorem aA {s:Set Pt} {p q:Pt} (h:s⊆line[Z,p,q]) :
  Collinear Z s:= by
 have:Collinear Z (line[Z,p,q]:Set Pt):= by
  rw[Collinear,<-direction_affineSpan,AffineSubspace.affineSpan_coe,direction_affineSpan];exact collinear_pair Z p q
 exact this.subset h
def IsIsland (P W:Z1 Pt):Prop:=
 W⊆P/\∃ C:Set Pt,Convex Z C/\(W:Set Pt)=(P:Set Pt)∩C
theorem aF (P:Z1 Pt):IsIsland P P:=
 ⟨subset_rfl,univ,convex_univ,by simp⟩
theorem il (P:Z1 Pt):IsIsland P ∅:=
 ⟨empty_subset _,∅,convex_empty,by simp⟩
theorem IsIsland.inter_convex {P W:Z1 Pt} (hW:IsIsland P W) {D:Set Pt}
  (hD:Convex Z D) [DecidablePred (·∈D)]:IsIsland P (W.filter (·∈D)):= by
 obtain ⟨hWP,C,hC,hWC⟩:=hW;refine ⟨(filter_subset _ _).trans hWP,C∩D,hC.inter hD,?_⟩;ext x;simp only[coe_filter,Zc,mem_inter_iff,Finset.mem_coe];have:=Set.ext_iff.mp hWC x;simp only[Finset.mem_coe,mem_inter_iff] at this
 tauto
theorem IsIsland.trans {P W V:Z1 Pt} (hW:IsIsland P W) (hV:IsIsland W V) :
  IsIsland P V:= by
 obtain ⟨hWP,C,hC,hWC⟩:=hW;obtain ⟨hVW,D,hD,hVD⟩:=hV;refine ⟨hVW.trans hWP,C∩D,hC.inter hD,?_⟩;rw[hVD,hWC,inter_assoc]
theorem IsIsland.mem_of_sbtw {P W:Z1 Pt} (hW:IsIsland P W) {p q r:Pt}
  (hp:p∈W) (hq:q∈W) (hr:r∈P) (h:Wbtw Z p r q):r∈W:= by
 obtain ⟨-,C,hC,hWC⟩:=hW;have gt:p∈C:=(Set.ext_iff.mp hWC p).mp hp |>.2;have k3:q∈C:=(Set.ext_iff.mp hWC q).mp hq |>.2;have k4:r∈C:=hC.segment_subset gt k3 (mem_segment_iff_wbtw.mpr h)
 have:r∈(W:Set Pt):=by rw[hWC];exact ⟨hr,k4⟩
 exact this
theorem IsIsland.sees_iff {P W:Z1 Pt} (hW:IsIsland P W) {p q:Pt}
  (hp:p∈W) (hq:q∈W):Sees W p q↔Sees P p q:= by
 constructor
 · rintro ⟨hpq,h⟩
   exact ⟨hpq,fun r hr hb=>h r (hW.mem_of_sbtw hp hq hr hb.wbtw) hb⟩
 · rintro ⟨hpq,h⟩
   exact ⟨hpq,fun r hr=>h r (hW.1 hr)⟩
theorem IsIsland.isVisibleClique_iff {P W S:Z1 Pt} (hW:IsIsland P W) (hSW:S⊆W) :
  IsVisibleClique W S↔IsVisibleClique P S:= by
 constructor
 · rintro ⟨-,h⟩
   exact ⟨hSW.trans hW.1,fun a ha b hb vz=>(hW.sees_iff (hSW ha) (hSW hb)).mp (h ha hb vz)⟩
 · rintro ⟨-,h⟩
   exact ⟨hSW,fun a ha b hb vz=>(hW.sees_iff (hSW ha) (hSW hb)).mpr (h ha hb vz)⟩
def InF (k M:ℕ) (P:Z1 Pt):Prop:=
 NoKCollinear k P/\
  ∀ W:Z1 Pt,IsIsland P W->W.card=M->∀ p∈P,p∉W->∃ q∈W,¬ Sees P p q
theorem InF.island {k M:ℕ} {P W:Z1 Pt} (hP:InF k M P) (hW:IsIsland P W) :
  InF k M W:= by
 refine ⟨hP.1.mono hW.1,fun V hV hVc p hp hpV=>?_⟩;obtain ⟨q,hqV,hq⟩:=hP.2 V (hW.trans hV) hVc p (hW.1 hp) hpV;refine ⟨q,hqV,fun h=>hq ((hW.sees_iff hp (hV.1 hqV)).mp h)⟩
end BLBC
end
section
open Set
namespace BLBC
open scoped Classical
def lin (t:Z):Pt →ₗ[Z] Z:=LinearMap.fst Z Z Z+t • LinearMap.snd Z Z Z
@[simp] theorem lin_apply (t:Z) (p:Pt):lin t p=p.1 + t * p.2:=by simp[lin]
noncomputable abbrev cT:Pt →ᵃ[Z] Z:=AffineMap.fst
@[simp] theorem fstA_apply (p:Pt):cT p=p.1:=rfl
theorem bl (P:Z1 Pt):∃ t:Z,Set.InjOn (lin t) P:=by
 let bad:Z1 Z:=(P×ˢ P).image (fun x=>-(x.1.1-x.2.1)/(x.1.2-x.2.2))
 obtain ⟨t,ht⟩:=Infinite.exists_notMem_finset bad;refine ⟨t,fun p hp q hq hpq=>?_⟩;simp only[lin_apply] at hpq
 by_cases h2:p.2=q.2
 · have h1:p.1=q.1:=by rw[h2] at hpq;linarith
   exact Prod.ext h1 h2
 · exfalso
   apply ht
   refine Finset.mem_image.mpr ⟨(p,q),mem_product.mpr ⟨hp,hq⟩,?_⟩;have:p.2-q.2≠0:=sub_ne_zero.mpr h2;field_simp;linarith
theorem aK {W:Z1 Pt} {f:Pt->Z} (hf:Set.InjOn f W) {m:ℕ}
  (hm:m<=W.card):∃ S⊆W,S.card=m/\∀ a∈S,∀ b∈W \ S,f a < f b:= by
 induction m with
 | zero=>exact ⟨∅,empty_subset _,rfl,by simp⟩
 | succ m ih=>
  obtain ⟨S,hSW,hSc,hS⟩:=ih (by omega)
  have k5:(W \ S).Nonempty:=by rw[<-Finset.card_pos,card_sdiff_of_subset hSW];omega
  obtain ⟨b₀,hb0,hmin⟩:=(W \ S).exists_min_image f k5;have hb0S:b₀∉S:=(Finset.mem_sdiff.mp hb0).2;refine ⟨insert b₀ S,insert_subset (Finset.mem_sdiff.mp hb0).1 hSW,?_,?_⟩
  · rw[card_insert_of_notMem hb0S,hSc]
  · intro a ha b hb
    have k6:=(Finset.mem_sdiff.mp hb).1;have k7:b∉insert b₀ S:=(Finset.mem_sdiff.mp hb).2;rcases Finset.mem_insert.mp ha with rfl | ha
    · have k8:b∈W \ S:=
       Finset.mem_sdiff.mpr ⟨k6,fun h=>k7 (mem_insert_of_mem h)⟩
      refine lt_of_le_of_ne (hmin b k8) (fun h=>?_);have:=hf (Finset.mem_sdiff.mp hb0).1 k6 h;exact k7 (this ▸ Finset.mem_insert_self _ _)
    · exact hS a ha b (Finset.mem_sdiff.mpr ⟨k6,fun h=>k7 (mem_insert_of_mem h)⟩)
theorem f5 {P W:Z1 Pt} (hW:IsIsland P W) {f:Pt →ₗ[Z] Z}
  (hf:Set.InjOn f W) {m:ℕ} (hm:m<=W.card) :
  ∃ S⊆W,S.card=m/\IsIsland P S/\IsIsland P (W \ S):= by
 obtain ⟨S,hSW,hSc,hS⟩:=aK hf hm;refine ⟨S,hSW,hSc,?_⟩;rcases S.eq_empty_or_nonempty with rfl | k5
 · simpa using ⟨il P,hW⟩
 obtain ⟨a₀,ha₀,hmax⟩:=S.exists_max_image f k5
 have key:∀ q∈W,q∈S↔f q<=f a₀:=by
  intro q hq;refine ⟨fun h=>hmax q h,fun h=>?_⟩
  by_contra yy
  have:=hS a₀ ha₀ q (Finset.mem_sdiff.mpr ⟨hq,yy⟩);linarith
 have k9:S=W.filter (·∈{w | f w<=f a₀}):=by
  ext q;simp only[mem_filter,Zc];exact ⟨fun h=>⟨hSW h,(key q (hSW h)).mp h⟩,fun h=>(key q h.1).mpr h.2⟩
 have kg:W \ S=W.filter (·∈{w | f a₀ < f w}):=by
  ext q;simp only[Finset.mem_sdiff,mem_filter,Zc];constructor
  · rintro ⟨hq,yy⟩;exact ⟨hq,lt_of_not_ge (fun h=>yy ((key q hq).mpr h))⟩
  · rintro ⟨hq,mu⟩;exact ⟨hq,fun h=>absurd ((key q hq).mp h) (not_le.mpr mu)⟩
 refine ⟨?_,?_⟩
 · rw[k9];exact hW.inter_convex (convex_halfSpace_le f.isLinear _)
 · rw[kg];exact hW.inter_convex (convex_halfSpace_gt f.isLinear _)
noncomputable def bD (P:Z1 Pt) (x:Pt →ᵃ[Z] Z) (α β:Z):Z1 Pt:=
 P.filter (fun p=>α<=x p/\x p<=β)
theorem dX {k M:ℕ} {P:Z1 Pt} (hP:InF k M P) {W:Z1 Pt}
  (hW:IsIsland P W) {p:Pt} (hp:p∈P) (mj:p∉W) :
  W.card/M<=(W.filter (fun q=>¬ Sees P p q)).card:= by
 obtain ⟨t,ht⟩:=bl P
 suffices H:∀ n,∀ W:Z1 Pt,W.card=n->IsIsland P W->p∉W->
   W.card/M<=(W.filter (fun q=>¬ Sees P p q)).card from H _ W rfl hW mj
 intro n
 induction n using Nat.strong_induction_on with
 | _ n ih=>
 intro W hWn hW mj;rcases Nat.lt_or_ge W.card M with mu | hge
 · simp[Nat.div_eq_of_lt mu]
 rcases Nat.eq_zero_or_pos M with qz | hMpos
 · simp[qz]
 obtain ⟨S,hSW,hSc,hS,hWS⟩:=
  f5 hW (ht.mono (by exact_mod_cast hW.1)) hge
 obtain ⟨q,yy,hq⟩:=hP.2 S hS hSc p hp (fun h=>mj (hSW h))
 have kh:(W \ S).card=W.card-M:=by rw[card_sdiff_of_subset hSW,hSc]
 have ki:=ih (W.card-M) (by omega) (W \ S) kh hWS
  (fun h=>mj (Finset.sdiff_subset h))
 rw[kh] at ki
 have kj:q∉(W \ S).filter (fun q=>¬ Sees P p q):=by simp[yy]
 have kk:insert q ((W \ S).filter (fun q=>¬ Sees P p q))⊆
   W.filter (fun q=>¬ Sees P p q):= by
  intro x hx;rcases Finset.mem_insert.mp hx with rfl | hx
  · exact Z4 ⟨hSW yy,hq⟩
  · exact Z4 ⟨(Finset.mem_sdiff.mp (Z3 hx).1).1,
     (Z3 hx).2⟩
 have:=Z2 kk;rw[card_insert_of_notMem kj] at this;rw[Nat.div_eq_sub_div hMpos hge];omega
theorem dV {k:ℕ} {P:Z1 Pt} (hP:NoKCollinear k P) {p q:Pt} (hp:p∈P)
  (hq:q∈P) (hpq:p≠q) :
  (P.filter (fun r=>r≠p/\r≠q/\r∈line[Z,p,q])).card<=k-3:= by
 by_contra mu
 push Not at mu
 set T:=P.filter (fun r=>r≠p/\r≠q/\r∈line[Z,p,q])
 obtain ⟨T',hT'T,hT'c⟩:=Finset.exists_subset_card_eq (show k-2<=T.card by omega)
 have kl:p∉T':=fun h=>((Z3 (hT'T h)).2.1) rfl;have km:q∉T':=fun h=>((Z3 (hT'T h)).2.2.1) rfl
 have hk:2<=k:=by
  by_contra hk
  have kn:k<=({p,q}:Z1 Pt).card:=by rw[card_pair hpq];omega
  obtain ⟨S,hS,hSc⟩:=Finset.exists_subset_card_eq kn
  have kk:S⊆P:=hS.trans (by simp[Finset.insert_subset_iff,hp,hq])
  exact hP S kk hSc (aA (p:=p) (q:=q) (by
   intro x hx;have:=hS hx;simp only[Finset.mem_insert,Finset.mem_singleton] at this;rcases this with rfl | rfl
   · exact left_mem_affineSpan_pair Z _ _
   · exact right_mem_affineSpan_pair Z _ _))
 apply hP (insert p (insert q T'))
 · refine insert_subset hp (insert_subset hq ?_)
   exact hT'T.trans (filter_subset _ _)
 · rw[card_insert_of_notMem (by simp[hpq,kl]),card_insert_of_notMem km,
    hT'c]
   omega
 · apply aA (p:=p) (q:=q)
   intro x hx;simp only[coe_insert,mem_insert_iff,Finset.mem_coe] at hx;rcases hx with rfl | rfl | hx
   · exact left_mem_affineSpan_pair Z _ _
   · exact right_mem_affineSpan_pair Z _ _
   · exact(Z3 (hT'T hx)).2.2.2
theorem cD {k:ℕ} {Q S:Z1 Pt} (hQ:NoKCollinear k Q) (hSQ:S⊆Q)
  (wx:Collinear Z (S:Set Pt)):S.card < k:= by
 by_contra h
 push Not at h;obtain ⟨T,hTS,yb⟩:=Finset.exists_subset_card_eq h
 exact hQ T (hTS.trans hSQ) yb (wx.subset (by exact_mod_cast hTS))
theorem dm {p q z:Pt} (hpq:p≠q)
  (h:(z.2-q.2)*(p.1-q.1)-(p.2-q.2)*(z.1-q.1)=0):z∈line[Z,q,p]:= by
 by_cases h1:p.1=q.1
 · have h2:p.2-q.2≠0:=sub_ne_zero.mpr (fun e=>hpq (Prod.ext h1 e))
   rw[h1,sub_self,mul_zero,zero_sub,neg_eq_zero,mul_eq_zero] at h
   have ko:z.1=q.1:=by
    rcases h with h | h
    · exact absurd h h2
    · linarith
   have:=lineMap_mem_affineSpan_pair ((z.2-q.2)/(p.2-q.2)) q p
   convert this using 1
   rw[lineMap_apply_module];ext
   · simp only[Prod.fst_add,Prod.smul_fst,smul_eq_mul,h1,ko];ring
   · simp only[Prod.snd_add,Prod.smul_snd,smul_eq_mul];field_simp;ring
 · have kp:p.1-q.1≠0:=sub_ne_zero.mpr h1
   have:=lineMap_mem_affineSpan_pair ((z.1-q.1)/(p.1-q.1)) q p
   convert this using 1
   rw[lineMap_apply_module];ext
   · simp only[Prod.fst_add,Prod.smul_fst,smul_eq_mul];field_simp;ring
   · simp only[Prod.snd_add,Prod.smul_snd,smul_eq_mul];field_simp
     linear_combination h
noncomputable def bn (P:Z1 Pt):Z1 (Z1 Pt):=
 (P.powersetCard 3).filter (fun S=>Collinear Z (S:Set Pt))
noncomputable def ae (A1 A2 A3:Z1 Pt):Z1 (Pt×Pt×Pt):=
 (A1×ˢ A2×ˢ A3).filter (fun t=>t.1≠t.2.1/\t.1≠t.2.2/\t.2.1≠t.2.2/\
  Collinear Z ({t.1,t.2.1,t.2.2}:Set Pt))
theorem fu {a r b x y z:Pt} (h:Sbtw Z a r b) (h':Sbtw Z y x z)
  (hy:y=a\/y=r\/y=b) (hx:x=a\/x=r\/x=b) (hz:z=a\/z=r\/z=b) :
  x=r:= by
 have kq:x≠y:=h'.ne_left;have kr:x≠z:=h'.ne_right;have ks:y≠z:=h'.left_ne_right;rcases hx with rfl | rfl | rfl
 ·
  exfalso
  have hw:Wbtw Z r x b:=by
   rcases hy with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl
   all_goals
    first
    | exact absurd rfl kq
    | exact absurd rfl kr
    | exact absurd rfl ks
    | exact h'.wbtw
    | exact wbtw_comm.mp h'.wbtw
  exact h.left_ne ((h.wbtw.swap_left_iff).mp hw)
 · rfl
 · exfalso
   have hw:Wbtw Z a x r:=by
    rcases hy with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl
    all_goals
     first
     | exact absurd rfl kq
     | exact absurd rfl kr
     | exact absurd rfl ks
     | exact h'.wbtw
     | exact wbtw_comm.mp h'.wbtw
   exact h.ne_right ((h.wbtw.swap_right_iff).mp hw)
theorem cr {P A B:Z1 Pt} (hA:A⊆P) (hB:B⊆P)
  (hAB:Disjoint A B) :
  ((A×ˢ B).filter (fun x=>¬ Sees P x.1 x.2)).card<=(bn P).card:= by
 have k5:∀ x∈(A×ˢ B).filter (fun x=>¬ Sees P x.1 x.2),x.1≠x.2:=by
  intro x hx h;have hx:=mem_product.mp (Z3 hx).1;exact Finset.disjoint_left.mp hAB hx.1 (h ▸ hx.2)
 have kt:∀ x∈(A×ˢ B).filter (fun x=>¬ Sees P x.1 x.2),∃ r∈P,Sbtw Z x.1 r x.2:=
  fun x hx=>ar (k5 x hx) (Z3 hx).2
 let ku:Pt×Pt->Pt:=fun x=>
  if h:∃ r∈P,Sbtw Z x.1 r x.2 then h.choose else x.1
 have kv:∀ x∈(A×ˢ B).filter (fun x=>¬ Sees P x.1 x.2),
   ku x∈P/\Sbtw Z x.1 (ku x) x.2:= by
  intro x hx;simp only[ku,kt x hx,↓reduceDIte];exact(kt x hx).choose_spec
 let F:Pt×Pt->Z1 Pt:=fun x=>{x.1,ku x,x.2}
 apply card_le_card_of_injOn F
 · intro x hx
   obtain ⟨hrP,hs⟩:=kv x hx;have kw:=mem_product.mp (Z3 hx).1;simp only[bn,coe_filter,Zc,Finset.mem_powersetCard,F];refine ⟨⟨?_,?_⟩,?_⟩
   · simp[Finset.insert_subset_iff,hA kw.1,hB kw.2,hrP]
   · rw[card_insert_of_notMem,card_pair hs.ne_right]
     simp[hs.left_ne,hs.left_ne_right]
   · simpa using hs.wbtw.collinear
 · intro x hx x' kw hF
   obtain ⟨-,hs⟩:=kv x hx;obtain ⟨-,hs'⟩:=kv x' kw;have kx:=mem_product.mp (Z3 hx).1;have ky:=mem_product.mp (Z3 kw).1;simp only[F] at hF
   have kz:∀ u,u∈({x'.1,ku x',x'.2}:Z1 Pt)->u=x.1\/u=ku x\/u=x.2:=by intro u hu;rw[<-hF] at hu;simpa using hu
   have m0:ku x'=ku x:=
    fu hs hs' (kz _ (by simp)) (kz _ (by simp)) (kz _ (by simp))
   have h1:x'.1=x.1:=by
    rcases kz x'.1 (by simp) with h | h | h
    · exact h
    · exact absurd (h.trans m0.symm) hs'.left_ne
    · exact absurd (h ▸ kx.2) (Finset.disjoint_left.mp hAB ky.1)
   have h2:x'.2=x.2:=by
    rcases kz x'.2 (by simp) with h | h | h
    · exact absurd (h ▸ kx.1) (Finset.disjoint_right.mp hAB ky.2)
    · exact absurd (h.trans m0.symm) hs'.ne_right.symm
    · exact h
   exact Prod.ext h1.symm h2.symm
theorem fW {k M:ℕ} {P:Z1 Pt} (hP:InF k M P) :
  (P.card/2)*((P.card-P.card/2)/M)<=(bn P).card:= by
 obtain ⟨t,ht⟩:=bl P
 obtain ⟨A,hAP,hAc,-,hB⟩:=
  f5 (aF P) ht (show P.card/2<=P.card by omega)
 have m5:(P \ A).card=P.card-P.card/2:=by rw[card_sdiff_of_subset hAP,hAc]
 have m6:Disjoint A (P \ A):=Finset.disjoint_sdiff;refine le_trans ?_ (cr hAP Finset.sdiff_subset m6);rw[card_filter,sum_product,<-m5,<-hAc]
 rw[show A.card*((P \ A).card/M)=∑ _a∈A,(P \ A).card/M by simp]
 refine sum_le_sum (fun a ha=>?_);rw[<-card_filter];exact dX hP hB (hAP ha) (fun h=>(Finset.mem_sdiff.mp h).2 ha)
end BLBC
end
section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace BLBC
noncomputable def bm {α:Type*} [MeasurableSpace α] (f:Pt->α) (P:Z1 Pt) :
  Measure α:=
 ((P.card:ℝ≥0∞)⁻¹) • ∑ p∈P,Measure.dirac (f p)
theorem ir {α:Type*} [MeasurableSpace α] (f:Pt->α) {P:Z1 Pt}
  (hP:P.Nonempty):bm f P univ=1:= by
 have hc:(P.card:ℝ≥0∞)≠0:=by exact_mod_cast hP.card_pos.ne'
 simp only[bm,Measure.smul_apply,Measure.finsetSum_apply,measure_univ,
  sum_const,nsmul_eq_mul,mul_one,smul_eq_mul]
 exact ENNReal.inv_mul_cancel hc (by simp)
noncomputable def ac {α:Type*} [MeasurableSpace α] (f:Pt->α) (P:Z1 Pt)
  (hP:P.Nonempty):PM α:=
 ⟨bm f P,⟨ir f hP⟩⟩
def a8 (p:Pt):Z×EReal:=(p.1,(p.2:EReal))
theorem jf (p:Pt):(a8 p).1=p.1:=rfl
theorem bY:Continuous a8:=
 continuous_fst.prodMk (continuous_coe_real_ereal.comp continuous_snd)
noncomputable def o {α:Type*} [MeasurableSpace α] (μ:Measure α):Measure α:=
 μ.restrict {z | μ {z}=0}
def av {α:Type*} [MeasurableSpace α] (μ:Measure α):Prop:=
 o μ=0
def bG {α:Type*} [MeasurableSpace α] (μ:Measure α):Prop:=
 ∀ z,μ {z}=0
def aj {α:Type*} [PseudoMetricSpace α] [MeasurableSpace α] (μ:Measure α) (z:α) :
  Prop:=
 ∀ ε>0,0 < μ (ball z ε)
theorem aZ {α:Type*} [MeasurableSpace α] (μ:Measure α):o μ<=μ:=
 Measure.restrict_le_self
theorem cd {α:Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
  (μ:Measure α) (z:α):o μ {z}=0:= by
 rw[o,Measure.restrict_apply (Zd z)]
 by_cases hz:μ {z}=0
 · exact Za inter_subset_left hz
 · have:{z}∩{w | μ {w}=0}=∅:= by
    ext w
    simp only[mem_inter_iff,mem_singleton_iff,Zc,mem_empty_iff_false,
     iff_false,not_and]
    rintro rfl
    exact hz
   rw[this,measure_empty]
theorem ak {α:Type*} [MeasurableSpace α]
  [MeasurableSingletonClass α] (μ:Measure α) [IsFiniteMeasure μ] :
  MeasurableSet {z | μ {z}=0}:= by
 have:{z | μ {z}=0}={z | 0 < μ {z}}ᶜ:= by ext z;simp[pos_iff_ne_zero]
 rw[this]
 exact(Measure.countable_meas_pos_of_disjoint_iUnion (fun z=>Zd z)
  (fun x y kq=>Set.disjoint_singleton.mpr kq)).measurableSet.compl
theorem bz {α β:Type*} [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSingletonClass α] [MeasurableSingletonClass β] (μ:Measure α) [IsFiniteMeasure μ]
  {g:α->β} (hg:Measurable g) (ms:Injective g) {G:Set β}
  (hG:MeasurableSet G):o (μ.map g) G=o μ (g ⁻¹' G):= by
 unfold o
 rw[Measure.restrict_apply hG,
  Measure.map_apply hg (hG.inter (ak _)),
  Measure.restrict_apply (hg hG)]
 congr 1;ext z;simp only[mem_inter_iff,mem_preimage,Zc];rw[Measure.map_apply hg (Zd _)]
 have:g ⁻¹' {g z}={z}:= by ext w;simp[ms.eq_iff]
 rw[this]
def IsLine (L:Set Pt):Prop:=
 ∃ a b c:Z,(a,b)≠(0,0)/\L={p | a*p.1+b*p.2=c}
theorem IsLine.isClosed {L:Set Pt} (hL:IsLine L):IsClosed L:=by
 obtain ⟨a,b,c,-,rfl⟩:=hL
 exact isClosed_eq (by fun_prop) Ze
def bp (R:Z):Set Pt:=Icc (-R) R×ˢ Icc (-R) R
theorem gs (R:Z):IsCompact (bp R):=isCompact_Icc.prod isCompact_Icc
structure FSeq (k M:ℕ) where
 P:ℕ->Z1 Pt
 inF:∀ n,InF k M (P n)
 nonempty:∀ n,(P n).Nonempty
 card_tendsto:Tendsto (fun n=>(P n).card) atTop atTop
def ag (A:Pt ≃ₗ[Z] Pt) (c:Pt) (ρ:Z):Set Pt:=
 {p | ∃ v:Pt,v.1 ^ 2+v.2 ^ 2<=ρ ^ 2/\p=c+A v}
structure CountingMeasure where
 mult:Pt->ℕ
 locFin:∀ s:Set Pt,Bornology.IsBounded s->(s∩Function.support mult).Finite
namespace CountingMeasure
noncomputable def mass (ξ:CountingMeasure) (s:Set Pt):ℕ:=
 ∑ᶠ p∈s,ξ.mult p
def IsInfinite (ξ:CountingMeasure):Prop:=
 (Function.support ξ.mult).Infinite
def Doubling (ξ:CountingMeasure) (D:ℕ):Prop:=
 ∀ (A:Pt ≃ₗ[Z] Pt) (c:Pt),ξ.mass (ag A c 2)<=D*(1+ξ.mass (ag A c 1))
end CountingMeasure
end BLBC
end
section
open Set
namespace BLBC
open scoped Classical
structure ao (g h:Pt->Pt) (H H':Set Pt):Prop where
 convex_dom:Convex Z H
 convex_cod:Convex Z H'
 mapsTo:MapsTo g H H'
 mapsTo_inv:MapsTo h H' H
 left_inv:∀ p∈H,h (g p)=p
 right_inv:∀ p∈H',g (h p)=p
 wbtw_iff:∀ p∈H,∀ r∈H,∀ q∈H,Wbtw Z (g p) (g r) (g q)↔Wbtw Z p r q
namespace ao
variable {g h:Pt -> Pt} {H H':Set Pt}
theorem injOn (e:ao g h H H'):InjOn g H:=fun p hp q hq hpq=>by rw[<-e.left_inv p hp,<-e.left_inv q hq,hpq]
theorem symm (e:ao g h H H'):ao h g H' H where
 convex_dom:=e.convex_cod
 convex_cod:=e.convex_dom
 mapsTo:=e.mapsTo_inv
 mapsTo_inv:=e.mapsTo
 left_inv:=e.right_inv
 right_inv:=e.left_inv
 wbtw_iff p hp r hr q hq:= by
  rw[<-e.wbtw_iff _ (e.mapsTo_inv hp) _ (e.mapsTo_inv hr) _ (e.mapsTo_inv hq),
   e.right_inv p hp,e.right_inv r hr,e.right_inv q hq]
theorem comp {g₂ h₂:Pt->Pt} {H'':Set Pt} (e:ao g h H H')
  (e₂:ao g₂ h₂ H' H''):ao (g₂ ∘ g) (h ∘ h₂) H H'' where
 convex_dom:=e.convex_dom
 convex_cod:=e₂.convex_cod
 mapsTo:=e₂.mapsTo.comp e.mapsTo
 mapsTo_inv:=e.mapsTo_inv.comp e₂.mapsTo_inv
 left_inv p hp:= by simp only[Function.comp_apply,e₂.left_inv _ (e.mapsTo hp),e.left_inv p hp]
 right_inv p hp:= by simp only[Function.comp_apply,e.right_inv _ (e₂.mapsTo_inv hp),e₂.right_inv p hp]
 wbtw_iff p hp r hr q hq:= by
  simp only[Function.comp_apply];rw[e₂.wbtw_iff _ (e.mapsTo hp) _ (e.mapsTo hr) _ (e.mapsTo hq),e.wbtw_iff p hp r hr q hq]
theorem sbtw_iff (e:ao g h H H') {p r q:Pt} (hp:p∈H) (hr:r∈H)
  (hq:q∈H):Sbtw Z (g p) (g r) (g q)↔Sbtw Z p r q:= by
 unfold Sbtw;rw[e.wbtw_iff p hp r hr q hq,e.injOn.ne_iff hr hp,e.injOn.ne_iff hr hq]
theorem sees_image_iff (e:ao g h H H') {P:Z1 Pt} (hP:(P:Set Pt)⊆H)
  {p q:Pt} (hp:p∈H) (hq:q∈H):Sees (P.image g) (g p) (g q)↔Sees P p q:= by
 unfold Sees;rw[e.injOn.ne_iff hp hq];refine and_congr_right fun _=>?_;constructor
 · intro h' r hr hb
   exact h' (g r) (mem_image_of_mem g hr) ((e.sbtw_iff hp (hP hr) hq).mpr hb)
 · intro h' r' q1 hb
   obtain ⟨r,hr,rfl⟩:=Z5 q1;exact h' r hr ((e.sbtw_iff hp (hP hr) hq).mp hb)
theorem convex_image (e:ao g h H H') {C:Set Pt} (hC:Convex Z C) :
  Convex Z (g '' (C∩H)):= by
 intro u hu v hv a b ha hb vz;obtain ⟨x,⟨hxC,hxH⟩,rfl⟩:=hu;obtain ⟨y,⟨hyC,hyH⟩,rfl⟩:=hv
 set w:=a • g x+b • g y
 have m7:w∈segment Z (g x) (g y):=⟨a,b,ha,hb,vz,rfl⟩;have m8:w∈H':=e.convex_cod.segment_subset (e.mapsTo hxH) (e.mapsTo hyH) m7;have m9:h w∈H:=e.mapsTo_inv m8
 have ma:Wbtw Z (g x) (g (h w)) (g y):=by rw[e.right_inv w m8];exact mem_segment_iff_wbtw.mp m7
 rw[e.wbtw_iff x hxH _ m9 y hyH] at ma;refine ⟨h w,⟨hC.segment_subset hxC hyC (mem_segment_iff_wbtw.mpr ma),m9⟩,?_⟩;exact e.right_inv w m8
theorem isIsland_image (e:ao g h H H') {P W:Z1 Pt} (hP:(P:Set Pt)⊆H)
  (hW:IsIsland P W):IsIsland (P.image g) (W.image g):= by
 obtain ⟨hWP,C,hC,hWC⟩:=hW;refine ⟨image_subset_image hWP,g '' (C∩H),e.convex_image hC,?_⟩;ext z;simp only[coe_image,mem_image,Finset.mem_coe,mem_inter_iff];constructor
 · rintro ⟨w,hw,rfl⟩
   have:=(Set.ext_iff.mp hWC w).mp hw;exact ⟨⟨w,this.1,rfl⟩,⟨w,⟨this.2,hP this.1⟩,rfl⟩⟩
 · rintro ⟨⟨p,hp,rfl⟩,⟨c,⟨hcC,hcH⟩,hcp⟩⟩
   have mb:c=p:=e.injOn hcH (hP hp) hcp;subst mb;exact ⟨c,(Set.ext_iff.mp hWC c).mpr ⟨hp,hcC⟩,rfl⟩
theorem collinear_image (e:ao g h H H') {S:Set Pt} (hS:S⊆H)
  (wx:Collinear Z S):Collinear Z (g '' S):= by
 by_cases kk:∃ a∈S,∃ b∈S,a≠b
 · obtain ⟨a,ha,b,hb,vz⟩:=kk
   apply aA (p:=g a) (q:=g b)
   rintro _ ⟨c,hc,rfl⟩
   have mc:Collinear Z ({a,b,c}:Set Pt):=
    wx.subset (by simp[Set.insert_subset_iff,ha,hb,hc])
   have md:Collinear Z ({g a,g b,g c}:Set Pt):=by
    rcases mc.wbtw_or_wbtw_or_wbtw with hw | hw | hw
    · exact((e.wbtw_iff _ (hS ha) _ (hS hb) _ (hS hc)).mpr hw).collinear
    · have:=((e.wbtw_iff _ (hS hb) _ (hS hc) _ (hS ha)).mpr hw).collinear
      refine this.subset ?_;intro x hx;simp only[mem_insert_iff,mem_singleton_iff] at hx ⊢;tauto
    · have:=((e.wbtw_iff _ (hS hc) _ (hS ha) _ (hS hb)).mpr hw).collinear
      refine this.subset ?_;intro x hx;simp only[mem_insert_iff,mem_singleton_iff] at hx ⊢;tauto
   exact md.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp)
    ((e.injOn.ne_iff (hS ha) (hS hb)).mpr vz)
 · push Not at kk
   have:(g '' S).Subsingleton:= by
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    rw[kk a ha b hb]
   rcases this.eq_empty_or_singleton with h | ⟨x,h⟩
   · rw[h];exact collinear_empty Z Pt
   · rw[h];exact collinear_singleton Z x
theorem noKCollinear_image (e:ao g h H H') {k:ℕ} {P:Z1 Pt}
  (hP:(P:Set Pt)⊆H) (hno:NoKCollinear k P):NoKCollinear k (P.image g):= by
 intro S' hS' kh wx
 have me:(S':Set Pt)⊆H':=by
  intro z hz;obtain ⟨p,hp,rfl⟩:=Z5 (hS' hz);exact e.mapsTo (hP hp)
 apply hno (S'.image h)
 · intro p hp
   obtain ⟨z,hz,rfl⟩:=Z5 hp;obtain ⟨q,hq,rfl⟩:=Z5 (hS' hz);rw[e.left_inv q (hP hq)];exact hq
 · rw[Finset.card_image_of_injOn (e.symm.injOn.mono me),kh]
 · rw[coe_image];exact e.symm.collinear_image me wx
theorem inF_image (e:ao g h H H') {k M:ℕ} {P:Z1 Pt}
  (hP:(P:Set Pt)⊆H) (hF:InF k M P):InF k M (P.image g):= by
 refine ⟨e.noKCollinear_image hP hF.1,fun W' hW' hW'c p' hp' hp'W'=>?_⟩
 have mf:((P.image g:Z1 Pt):Set Pt)⊆H':=by
  intro z hz;obtain ⟨p,hp,rfl⟩:=Z5 hz;exact e.mapsTo (hP hp)
 have mg:(P.image g).image h=P:=by
  ext x;simp only[Finset.mem_image];constructor
  · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩;rw[e.left_inv p (hP hp)];exact hp
  · intro hx;exact ⟨g x,⟨x,hx,rfl⟩,e.left_inv x (hP hx)⟩
 have hW:=e.symm.isIsland_image mf hW';rw[mg] at hW;obtain ⟨p,hp,rfl⟩:=Z5 hp';have mh:=hP hp;have mi:(W':Set Pt)⊆H':=fun z hz=>mf (hW'.1 hz)
 have kh:(W'.image h).card=M:=by rw[Finset.card_image_of_injOn (e.symm.injOn.mono mi),hW'c]
 have mj:p∉W'.image h:=by
  intro mj;obtain ⟨z,hz,hzp⟩:=Z5 mj
  apply hp'W'
  rw[<-hzp,e.right_inv z (mi hz)];exact hz
 obtain ⟨q,hq,hnot⟩:=hF.2 _ hW kh p hp mj;obtain ⟨z,hz,rfl⟩:=Z5 hq;refine ⟨z,hz,fun hsee=>hnot ?_⟩;have ml:=e.mapsTo_inv (mi hz);rw[<-e.sees_image_iff hP mh ml,e.right_inv z (mi hz)];exact hsee
theorem congr {g':Pt->Pt} (e:ao g h H H') (hgg':∀ p∈H,g p=g' p) :
  ao g' h H H' where
 convex_dom:=e.convex_dom
 convex_cod:=e.convex_cod
 mapsTo p hp:=hgg' p hp ▸ e.mapsTo hp
 mapsTo_inv:=e.mapsTo_inv
 left_inv p hp:=by rw[<-hgg' p hp,e.left_inv p hp]
 right_inv p hp:=by rw[<-hgg' _ (e.mapsTo_inv hp),e.right_inv p hp]
 wbtw_iff p hp r hr q hq:= by rw[<-hgg' p hp,<-hgg' r hr,<-hgg' q hq,e.wbtw_iff p hp r hr q hq]
end ao
theorem bg (A:Pt ≃ᵃ[Z] Pt) {H H':Set Pt} (hH:Convex Z H)
  (hH':Convex Z H') (vi:MapsTo A H H') (hmaps':MapsTo A.symm H' H) :
  ao A A.symm H H' where
 convex_dom:=hH
 convex_cod:=hH'
 mapsTo:=vi
 mapsTo_inv:=hmaps'
 left_inv p _:=A.symm_apply_apply p
 right_inv p _:=A.apply_symm_apply p
 wbtw_iff _ _ _ _ _ _:=A.wbtw_map_iff
theorem bu (A:Pt ≃ᵃ[Z] Pt):ao A A.symm univ univ where
 convex_dom:=convex_univ
 convex_cod:=convex_univ
 mapsTo:=mapsTo_univ _ _
 mapsTo_inv:=mapsTo_univ _ _
 left_inv p _:=A.symm_apply_apply p
 right_inv p _:=A.apply_symm_apply p
 wbtw_iff _ _ _ _ _ _:=A.wbtw_map_iff
theorem aB {k M:ℕ} (A:Pt ≃ᵃ[Z] Pt) {P:Z1 Pt} (hP:InF k M P) :
  InF k M (P.image A):=
 (bu A).inF_image (subset_univ _) hP
noncomputable def J (p:Pt):Pt:=(1/p.1,p.2/p.1)
def aO:Set Pt:={p | 0 < p.1}
theorem bJ:Convex Z aO:=
 convex_halfSpace_gt (f:=fun p:Pt=>p.1) (LinearMap.fst Z Z Z).isLinear 0
theorem jJ {p:Pt} (hp:p∈aO):J p∈aO:=by simp only[aO,Zc,J] at hp ⊢;positivity
theorem J_J {p:Pt} (hp:p∈aO):J (J p)=p:=by
 simp only[aO,Zc] at hp;simp only[J];ext <;> field_simp
theorem jS {p q:Pt} (hp:0 < p.1) (hq:0 < q.1) {t:Z} (ht0:0<=t) (ht1:t<=1) :
  J (lineMap p q t) =
   lineMap (J p) (J q) (t*q.1/((1-t)*p.1+t*q.1)):= by
 have hD:0 < (1-t)*p.1+t*q.1:=by
  rcases eq_or_lt_of_le ht0 with rfl | ht0
  · simpa using hp
  · nlinarith
 have mm:((1-t) • p+t • q).1=(1-t)*p.1+t*q.1:=by simp
 have hN:((1-t) • p+t • q).2=(1-t)*p.2+t*q.2:=by simp
 rw[lineMap_apply_module,lineMap_apply_module];ext
 · simp only[J,mm,Prod.fst_add,Prod.smul_fst,smul_eq_mul]
   field_simp;ring
 · simp only[J,mm,hN,Prod.snd_add,Prod.smul_snd,smul_eq_mul]
   field_simp;ring
theorem j5 {p r q:Pt} (hp:0 < p.1) (hq:0 < q.1) (h:Wbtw Z p r q) :
  Wbtw Z (J p) (J r) (J q):= by
 obtain ⟨t,⟨ht0,ht1⟩,rfl⟩:=h
 have hD:0 < (1-t)*p.1+t*q.1:=by
  rcases eq_or_lt_of_le ht0 with rfl | ht0
  · simpa using hp
  · nlinarith
 refine ⟨t*q.1/((1-t)*p.1+t*q.1),⟨by positivity,?_⟩,
  (jS hp hq ht0 ht1).symm⟩
 rw[div_le_one hD];nlinarith
theorem jd:ao J J aO aO where
 convex_dom:=bJ
 convex_cod:=bJ
 mapsTo _ hp:=jJ hp
 mapsTo_inv _ hp:=jJ hp
 left_inv _ hp:=J_J hp
 right_inv _ hp:=J_J hp
 wbtw_iff p hp r hr q hq:= by
  refine ⟨fun h=>?_,j5 hp hq⟩;have:=j5 (jJ hp) (jJ hq) h
  rwa[J_J hp,J_J hr,J_J hq] at this
noncomputable def Psi (d:Z) (p:Pt):Pt:=(p.1/(p.1+d),p.2/(p.1+d))
def cw (d:Z):Set Pt:={p | -d < p.1}
def cW:Set Pt:={p | p.1 < 1}
theorem kd (d:Z) (p:Pt) (hp:p∈cw d) :
  Psi d p=(fun z:Pt=>(1-d*z.1,z.2)) (J (p.1+d,p.2)):= by
 simp only[cw,Zc] at hp
 have:p.1+d≠0:=by linarith
 simp only[Psi,J];ext
 · simp only;field_simp;ring
 · simp only
theorem df {d:Z} (hd:0 < d) :
  ∃ h:Pt->Pt,ao (Psi d) h (cw d) cW:= by
 let T:Pt ≃ᵃ[Z] Pt:=constVAdd Z Pt ((d,0):Pt)
 let Al:Pt ≃ₗ[Z] Pt:=LinearEquiv.prodCongr
  (smulOfNeZero Z Z (-d) (by linarith)) (LinearEquiv.refl Z Z)
 let A:Pt ≃ᵃ[Z] Pt:=Al.toAffineEquiv.trans (constVAdd Z Pt ((1,0):Pt))
 have hT:∀ p:Pt,T p=(p.1+d,p.2):=fun p=>by simp[T,Prod.ext_iff,add_comm]
 have mn:∀ p:Pt,T.symm p=(p.1-d,p.2):=fun p=>by apply T.injective;rw[T.apply_symm_apply,hT];simp
 have hA:∀ z:Pt,A z=(1-d*z.1,z.2):=fun z=>by simp[A,Al,Prod.ext_iff];ring
 have mo:∀ z:Pt,A.symm z=((1-z.1)/d,z.2):=fun z=>by apply A.injective;rw[A.apply_symm_apply,hA];ext <;> simp;field_simp;ring
 have e1:ao T T.symm (cw d) aO:=
  bg T
   (convex_halfSpace_gt (f:=fun p:Pt=>p.1) (LinearMap.fst Z Z Z).isLinear _)
   bJ
   (fun p hp=>by simp only[cw,aO,Zc,hT] at hp ⊢;linarith)
   (fun p hp=>by simp only[cw,aO,Zc,mn] at hp ⊢;linarith)
 have e3:ao A A.symm aO cW:=
  bg A bJ
   (convex_halfSpace_lt (f:=fun p:Pt=>p.1) (LinearMap.fst Z Z Z).isLinear _)
   (fun p hp=>by simp only[aO,cW,Zc,hA] at hp ⊢;nlinarith)
   (fun p hp=>by
    simp only[aO,cW,Zc,mo] at hp ⊢
    exact div_pos (by linarith) hd)
 refine ⟨_,(e1.comp (jd.comp e3)).congr (fun p hp=>?_)⟩;simp only[Function.comp_apply,hT,hA];exact(kd d p hp).symm
def kb (a b c d:Z):Pt →ₗ[Z] Pt:=
 (a • LinearMap.fst Z Z Z+b • LinearMap.snd Z Z Z).prod
  (c • LinearMap.fst Z Z Z+d • LinearMap.snd Z Z Z)
@[simp] theorem mat2_apply (a b c d:Z) (p:Pt) :
  kb a b c d p=(a*p.1+b*p.2,c*p.1+d*p.2):= by
 simp[kb]
noncomputable def a5 (a b c d:Z) (h:a*d-b*c≠0):Pt ≃ₗ[Z] Pt:=
 LinearEquiv.ofLinearMap (kb a b c d)
  (kb (d/(a*d-b*c)) (-b/(a*d-b*c)) (-c/(a*d-b*c))
   (a/(a*d-b*c)))
  (LinearMap.ext fun p=>by
   have mq:=mul_inv_cancel₀ h;simp only[LinearMap.coe_comp,Function.comp_apply,mat2_apply,LinearMap.id_coe,id_eq];refine Prod.ext ?_ ?_
   · dsimp only;linear_combination p.1*mq
   · dsimp only;linear_combination p.2*mq)
  (LinearMap.ext fun p=>by
   have mq:=mul_inv_cancel₀ h;simp only[LinearMap.coe_comp,Function.comp_apply,mat2_apply,LinearMap.id_coe,id_eq];refine Prod.ext ?_ ?_
   · dsimp only;linear_combination p.1*mq
   · dsimp only;linear_combination p.2*mq)
@[simp] theorem mat2Equiv_apply (a b c d:Z) (h:a * d - b * c≠0) (p:Pt) :
  a5 a b c d h p=(a*p.1+b*p.2,c*p.1+d*p.2):= by
 simp[a5,LinearEquiv.coe_ofLinearMap]
theorem eC (a b c d:Z) (h:a*d-b*c≠0) (p:Pt) :
  (a5 a b c d h).symm p =
   ((d*p.1-b*p.2)/(a*d-b*c),(-c*p.1+a*p.2)/(a*d-b*c)):= by
 simp only[a5,LinearEquiv.symm_ofLinearMap,LinearEquiv.coe_ofLinearMap,mat2_apply];ext <;> ring
noncomputable def a7 (a d:Z) (ha:a≠0) (hd:d≠0):Pt ≃ₗ[Z] Pt:=
 a5 a 0 0 d (by simpa using mul_ne_zero ha hd)
@[simp] theorem diagEquiv_symm_apply (a d:Z) (ha:a≠0) (hd:d≠0) (p:Pt) :
  (a7 a d ha hd).symm p=(p.1/a,p.2/d):= by
 simp only[a7,eC];ext <;> simp <;> field_simp
theorem bq (s:Pt →ᵃ[Z] Z) {p q:Pt} (hpq:s p≠s q) :
  ∃ T:Pt ≃ᵃ[Z] Pt,∀ z,(T z).1=s z:= by
 set α:=s.linear (1,0) with hα
 set β:=s.linear (0,1) with hβ
 have mr:∀ z:Pt,s.linear z=α*z.1+β*z.2:=by
  intro z
  have:z=z.1 • ((1:Z),(0:Z))+z.2 • ((0:Z),(1:Z)):=by ext <;> simp
  conv_lhs=>rw[this]
  rw[map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,<-hα,<-hβ];ring
 have hs:∀ z,s z=s.linear z+s 0:=fun z=>by
  have:=congrFun s.decomp z
  simpa using this
 have hαβ:α ^ 2+β ^ 2≠0:=by
  intro h0
  have hα0:α=0:=by nlinarith [sq_nonneg α,sq_nonneg β]
  have hβ0:β=0:=by nlinarith [sq_nonneg α,sq_nonneg β]
  apply hpq
  rw[hs p,hs q,mr p,mr q,hα0,hβ0];ring
 let L:Pt →ₗ[Z] Pt:=
  s.linear.prod ((-β) • LinearMap.fst Z Z Z+α • LinearMap.snd Z Z Z)
 have hL:∀ z,L z=(α*z.1+β*z.2,-β*z.1+α*z.2):=by
  intro z;simp[L,mr]
 have ms:Injective L:=by
  intro z w hzw;rw[hL,hL,Prod.mk.injEq] at hzw;obtain ⟨h1,h2⟩:=hzw
  have e1:(α ^ 2+β ^ 2)*(z.1-w.1)=0:=by linear_combination α*h1-β*h2
  have e2:(α ^ 2+β ^ 2)*(z.2-w.2)=0:=by linear_combination β*h1+α*h2
  ext
  · have:=(mul_eq_zero.mp e1).resolve_left hαβ;linarith
  · have:=(mul_eq_zero.mp e2).resolve_left hαβ;linarith
 refine ⟨(LinearEquiv.ofInjectiveEndo L ms).toAffineEquiv.trans
  (constVAdd Z Pt ((s 0,0):Pt)),fun z=>?_⟩
 have h1:(LinearEquiv.ofInjectiveEndo L ms) z=L z:=rfl
 simp only[AffineEquiv.trans_apply,coe_toAffineEquiv,h1,
  constVAdd_apply,vadd_eq_add,Prod.fst_add,hL,hs z,mr]
 ring
end BLBC
end
section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace BLBC
open scoped Classical
noncomputable def aa {α:Type*} (f:Pt->α) (P:Z1 Pt) (s:Set α):ℕ:=
 (P.filter (fun p=>f p∈s)).card
theorem ed {α:Type*} (f:Pt->α) (P:Z1 Pt) (s:Set α) :
  aa f P s<=P.card:=
 card_filter_le _ _
theorem bI {α:Type*} (f:Pt->α) (P:Z1 Pt) {s t:Set α} (h:s⊆t) :
  aa f P s<=aa f P t:=
 Z2 (Finset.monotone_filter_right _ (fun _ _ hp=>h hp))
theorem gz {α:Type*} (f:Pt->α) {P Q:Z1 Pt} (h:P⊆Q) (s:Set α) :
  aa f P s<=aa f Q s:=
 Z2 (Finset.filter_subset_filter _ h)
theorem iK {α:Type*} (f:Pt->α) (P:Z1 Pt) {s t:Set α}
  (hst:Disjoint s t):aa f P (s∪t)=aa f P s+aa f P t:= by
 unfold aa;rw[<-card_union_of_disjoint]
 · congr 1;ext p;simp only[mem_filter,Finset.mem_union,mem_union];tauto
 · rw[disjoint_filter]
   intro p _ h1 h2;exact Set.disjoint_left.mp hst h1 h2
theorem aX {α:Type*} (f:Pt->α) (P:Z1 Pt) (s:Set α)
  [DecidablePred (fun p=>f p∈s)] :
  aa f P s=(P.filter (fun p=>f p∈s)).card:= by
 unfold aa;congr 1;exact Finset.filter_congr_decidable _ _ _
theorem aI {α:Type*} (f:Pt->α) (P:Z1 Pt) (s:Set α)
  (Q:Pt->Prop) [DecidablePred Q] (hQ:∀ p∈P,(f p∈s↔Q p)) :
  aa f P s=(P.filter Q).card:= by
 unfold aa;congr 1;exact filter_congr hQ
theorem fm {α:Type*} {f g:Pt->α} {P:Z1 Pt} (h:∀ p∈P,f p=g p)
  (s:Set α):aa f P s=aa g P s:= by
 unfold aa;congr 1
 exact filter_congr (fun p hp=>by rw[h p hp])
theorem bM {α β:Type*} {f:Pt->α} {g:Pt->β} {P Q:Z1 Pt}
  {s:Set α} {t:Set β} (h:∀ p∈P,f p∈s->p∈Q/\g p∈t) :
  aa f P s<=aa g Q t:= by
 unfold aa;refine Z2 (fun p hp=>?_);simp only[mem_filter] at hp ⊢;exact h p hp.1 hp.2
theorem bT {α:Type*} (f:Pt->α) {A:Pt->Pt} {P:Z1 Pt}
  (hA:InjOn A P) (s:Set α):aa f (P.image A) s=aa (f ∘ A) P s:= by
 unfold aa
 rw[filter_image,Finset.card_image_of_injOn
  (InjOn.mono (fun x hx=>(Z3 hx).1) hA)]
 rfl
theorem bS {α β:Type*} {f:Pt->α} {g:Pt->β} {A:Pt->Pt}
  {P Q:Z1 Pt} (hA:InjOn A P) {s:Set α} {t:Set β}
  (h:∀ p∈Q,f p∈s->p∈P/\g (A p)∈t):aa f Q s<=aa g (P.image A) t:= by
 rw[bT g hA];unfold aa;refine Z2 (fun p hp=>?_);obtain ⟨hpQ,hps⟩:=Z3 hp;obtain ⟨h1,h2⟩:=h p hpQ hps;exact Z4 ⟨h1,h2⟩
theorem aT {α:Type*} [MeasurableSpace α] (f:Pt->α) (P:Z1 Pt)
  {s:Set α} (hs:MeasurableSet s) :
  bm f P s=(aa f P s:ℝ≥0∞)/P.card:= by
 rw[bm,Measure.smul_apply,smul_eq_mul,ENNReal.div_eq_inv_mul];congr 1;rw[Measure.finsetSum_apply];simp only[Measure.dirac_apply' _ hs,aa,Set.indicator_apply,Pi.one_apply];rw[Finset.sum_ite,Finset.sum_const_zero,add_zero,sum_const,nsmul_eq_mul,mul_one]
theorem dr {α:Type*} [MeasurableSpace α] (f:Pt->α) (P:Z1 Pt)
  (hP:P.Nonempty) {s:Set α} (hs:MeasurableSet s) :
  (ac f P hP:Measure α) s=(aa f P s:ℝ≥0∞)/P.card:=
 aT f P hs
theorem bR {α:Type*} [MeasurableSpace α] (f:Pt->α) (P:Z1 Pt)
  (hP:P.Nonempty) {s:Set α} (hs:MeasurableSet s) :
  ((ac f P hP:Measure α) s).toReal=(aa f P s:Z)/P.card:= by
 rw[dr f P hP hs,ENNReal.toReal_div];simp
theorem aH {α:Type*} [MeasurableSpace α] (f:Pt->α) {A:Pt->Pt}
  {P:Z1 Pt} (hA:InjOn A P) (hP:P.Nonempty) (hP':(P.image A).Nonempty) :
  ac f (P.image A) hP'=ac (f ∘ A) P hP:= by
 apply Subtype.ext
 refine Measure.ext (fun s hs=>?_)
 show bm f (P.image A) s=bm (f ∘ A) P s
 rw[aT _ _ hs,aT _ _ hs,bT f hA,
  Finset.card_image_of_injOn hA]
theorem gd {α:Type*} [MeasurableSpace α] {f g:Pt->α} {P:Z1 Pt}
  (h:∀ p∈P,f p=g p) (hP:P.Nonempty):ac f P hP=ac g P hP:= by
 apply Subtype.ext
 refine Measure.ext (fun s hs=>?_)
 show bm f P s=bm g P s
 rw[aT _ _ hs,aT _ _ hs,fm h]
section Portmanteau
variable {α ι:Type*} [MeasurableSpace α] [TopologicalSpace α] [OpensMeasurableSpace α]
 [HasOuterApproxClosed α] {L:Filter ι} {f:ι->Pt->α} {P:ι->Z1 Pt}
 {hP:∀ i,(P i).Nonempty} {μ:PM α}
theorem ad
  (w6:Tendsto (fun i=>ac (f i) (P i) (hP i)) L (𝓝 μ)) {G:Set α}
  (hG:IsOpen G) {r:Z} (hr:r < ((μ:Measure α) G).toReal) :
  ∀ᶠ i in L,r*(P i).card < aa (f i) (P i) G:= by
 rcases lt_or_ge r 0 with mt | mt
 · refine Eventually.of_forall (fun i=>?_)
   have:0 < ((P i).card:Z):=by exact_mod_cast (hP i).card_pos
   have:r*(P i).card < 0:=mul_neg_of_neg_of_pos mt this;exact this.trans_le (Z6 _)
 have h1:ENNReal.ofReal r < (μ:Measure α) G:=by
  rwa[<-ofReal_toReal (Z7 (μ:Measure α) G),ofReal_lt_ofReal_iff
   (lt_of_le_of_lt mt hr)]
 have h2:=ProbabilityMeasure.le_liminf_measure_open_of_tendsto w6 hG
 filter_upwards [eventually_lt_of_lt_liminf (lt_of_lt_of_le h1 h2)] with i hi
 have hc:0 < ((P i).card:Z):=by exact_mod_cast (hP i).card_pos
 have:=(ENNReal.ofReal_lt_iff_lt_toReal mt (Z7 _ _)).mp hi;rw[bR _ _ _ hG.measurableSet,lt_div_iff₀ hc] at this;exact this
theorem af
  (w6:Tendsto (fun i=>ac (f i) (P i) (hP i)) L (𝓝 μ)) {F:Set α}
  (hF:IsClosed F) {r:Z} (hr:((μ:Measure α) F).toReal < r) :
  ∀ᶠ i in L,(aa (f i) (P i) F:Z) < r*(P i).card:= by
 have mt:0 < r:=lt_of_le_of_lt toReal_nonneg hr
 have h1:(μ:Measure α) F < ENNReal.ofReal r:=by
  rwa[<-ofReal_toReal (Z7 (μ:Measure α) F),ofReal_lt_ofReal_iff
   mt]
 have h2:=ProbabilityMeasure.limsup_measure_closed_le_of_tendsto w6 hF
 filter_upwards [eventually_lt_of_limsup_lt (lt_of_le_of_lt h2 h1)] with i hi
 have hc:0 < ((P i).card:Z):=by exact_mod_cast (hP i).card_pos
 have:=(toReal_lt_toReal (Z7 _ _) ofReal_ne_top).mpr hi
 rw[bR _ _ _ hF.measurableSet,toReal_ofReal mt.le,
  div_lt_iff₀ hc] at this
 exact this
theorem bw
  (w6:Tendsto (fun i=>ac (f i) (P i) (hP i)) L (𝓝 μ)) [L.NeBot] {F:Set α}
  (hF:IsClosed F) (hmem:∀ᶠ i in L,∀ p∈P i,f i p∈F) :
  (μ:Measure α) F=1:= by
 refine le_antisymm prob_le_one ?_
 by_contra h
 push Not at h
 have mu:((μ:Measure α) F).toReal < 1:=by
  rw[<-ENNReal.toReal_one];exact(toReal_lt_toReal (Z7 _ _) ENNReal.one_ne_top).mpr h
 obtain ⟨i,hi,hi'⟩:=(hmem.and (af w6 hF mu)).exists
 have:aa (f i) (P i) F=(P i).card:= by
  unfold aa;rw[filter_true_of_mem hi]
 rw[this,one_mul] at hi';exact lt_irrefl _ hi'
theorem bQ
  (w6:Tendsto (fun i=>ac (f i) (P i) (hP i)) L (𝓝 μ)) [L.NeBot] {F:Set α}
  (hF:IsClosed F) (hmem:∀ᶠ i in L,∀ p∈P i,f i p∈F) :
  (μ:Measure α) Fᶜ=0:= by
 rw[measure_compl hF.measurableSet (Z7 _ _),
  bw w6 hF hmem,measure_univ,tsub_self]
end Portmanteau
section Support
variable {α:Type*} [PseudoMetricSpace α] [MeasurableSpace α]
theorem cm (μ:Measure α) (z:α) :
  ¬ aj μ z↔∃ ε>0,μ (ball z ε)=0:= by
 unfold aj;push Not;simp only[nonpos_iff_eq_zero]
theorem dx (μ:Measure α):IsClosed {z | aj μ z}:=by
 rw[<-isOpen_compl_iff,Metric.isOpen_iff];intro z hz;obtain ⟨ε,hε,h0⟩:=(cm μ z).mp hz;refine ⟨ε/2,half_pos hε,fun w hw hwS=>?_⟩;have mv:=hwS (ε/2) (half_pos hε)
 have kk:ball w (ε/2)⊆ball z ε:=by
  intro u hu;rw[mem_ball] at hu hw ⊢;linarith [dist_triangle u w z]
 exact mv.ne' (Za kk h0)
theorem aC [SecondCountableTopology α]
  (μ:Measure α) {s:Set α} (h:∀ z∈s,¬ aj μ z):μ s=0:= by
 refine measure_null_of_locally_null s (fun z hz=>?_);obtain ⟨ε,hε,h0⟩:=(cm μ z).mp (h z hz);exact ⟨ball z ε,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z hε),h0⟩
theorem aJ [SecondCountableTopology α] (μ:Measure α)
  {s:Set α} (h:0 < μ s):∃ z∈s,aj μ z:= by
 by_contra hc
 push Not at hc;exact h.ne' (aC μ hc)
end Support
theorem aq {α ι:Type*} [MeasurableSpace α]
  [TopologicalSpace α] [OpensMeasurableSpace α] [HasOuterApproxClosed α] {L:Filter ι}
  [L.NeBot] {f:ι->Pt->α} {P:ι->Z1 Pt} {hP:∀ i,(P i).Nonempty}
  {μ:PM α}
  (w6:Tendsto (fun i=>ac (f i) (P i) (hP i)) L (𝓝 μ)) {F:Set α}
  (hF:IsClosed F) {r:Z} (h:∀ᶠ i in L,r*(P i).card<=aa (f i) (P i) F) :
  r<=((μ:Measure α) F).toReal:= by
 by_contra hr
 push Not at hr;obtain ⟨i,h1,h2⟩:=((af w6 hF hr).and h).exists;linarith
section Limits
variable {f:ℕ -> Pt -> Z} {P:ℕ -> Z1 Pt} {hP:∀ i,(P i).Nonempty}
 {μ:PM Z}
theorem bL
  (w6:Tendsto (fun i=>ac (f i) (P i) (hP i)) atTop (𝓝 μ)) {G:Set Z}
  (hG:IsOpen G)
  (h:∀ r>0,∀ᶠ i in atTop,(aa (f i) (P i) G:Z)<=r*(P i).card) :
  (μ:Measure Z) G=0:= by
 by_contra k5
 have mv:0 < ((μ:Measure Z) G).toReal:=toReal_pos k5 (Z7 _ _)
 obtain ⟨i,h1,h2⟩:=((h _ (half_pos mv)).and
  (ad w6 hG (half_lt_self mv))).exists
 linarith
theorem ct
  (w6:Tendsto (fun i=>ac (f i) (P i) (hP i)) atTop (𝓝 μ)) {z c:Z}
  (hc:0 < c)
  (h:∀ δ>0,∀ᶠ i in atTop,c*(P i).card<=aa (f i) (P i) (closedBall z δ)) :
  0 < (μ:Measure Z) {z}:= by
 have hδ:∀ δ>0,ENNReal.ofReal c<=(μ:Measure Z) (closedBall z δ):=by
  intro δ hδ;have:=aq w6 isClosed_closedBall (h δ hδ);rw[<-ofReal_toReal (Z7 (μ:Measure Z) (closedBall z δ))];exact ENNReal.ofReal_le_ofReal this
 have ht:=tendsto_measure_cthickening_of_isClosed (μ:=(μ:Measure Z)) (s:={z})
  ⟨1,one_pos,Z7 _ _⟩ isClosed_singleton
 have mw:=ht.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
 have mx:ENNReal.ofReal c<=(μ:Measure Z) {z}:=by
  refine ge_of_tendsto mw ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ'
  rw[cthickening_singleton _ (le_of_lt hδ')];exact hδ δ hδ'
 exact lt_of_lt_of_le (ofReal_pos.mpr hc) mx
end Limits
section Domination
variable {α ι:Type*} [MeasurableSpace α] [TopologicalSpace α] [BorelSpace α]
 [HasOuterApproxClosed α] {L:Filter ι} [L.NeBot] {f:ι->Pt->α} {W P:ι->Z1 Pt}
 {hW:∀ i,(W i).Nonempty} {hP:∀ i,(P i).Nonempty} {μ' ν:PM α} {β:Z}
theorem dt (hWP:∀ i,W i⊆P i)
  (hW':Tendsto (fun i=>ac (f i) (W i) (hW i)) L (𝓝 μ'))
  (hP':Tendsto (fun i=>ac (f i) (P i) (hP i)) L (𝓝 a))
  (hβ:Tendsto (fun i=>((W i).card:Z)/(P i).card) L (𝓝 β))
  {G F:Set α} (hG:IsOpen G) (hF:IsClosed F) (hGF:G⊆F) :
  β*((μ':Measure α) G).toReal<=((a:Measure α) F).toReal:= by
 have hβ0:0<=β:=ge_of_tendsto hβ (Eventually.of_forall fun i=>by positivity)
 have key:∀ r < ((μ':Measure α) G).toReal,∀ r'>((a:Measure α) F).toReal,
   r*β<=r':= by
  intro r hr r' q1;have h1:=ad hW' hG hr;have h2:=af hP' hF q1
  have h3:∀ᶠ i in L,r*(((W i).card:Z)/(P i).card)<=r':=by
   filter_upwards [h1,h2] with i xs xu
   have my:aa (f i) (W i) G<=aa (f i) (P i) F:=
    (gz (f i) (hWP i) G).trans (bI (f i) (P i) hGF)
   have mz:(aa (f i) (W i) G:Z)<=aa (f i) (P i) F:=by exact_mod_cast my
   have q0:(0:Z) < (P i).card:=by exact_mod_cast (hP i).card_pos
   rw[<-mul_div_assoc,div_le_iff₀ q0];linarith
  exact le_of_tendsto (hβ.const_mul r) h3
 rcases eq_or_lt_of_le hβ0 with h0 | mv
 · rw[<-h0,zero_mul];exact toReal_nonneg
 refine le_of_forall_gt_imp_ge_of_dense (fun r' q1=>?_)
 have:((μ':Measure α) G).toReal<=r'/β:= by
  refine le_of_forall_lt_imp_le_of_dense (fun r hr=>?_);rw[le_div_iff₀ mv];exact key r hr r' q1
 rw[mul_comm,<-le_div_iff₀ mv];exact this
variable [TopologicalSpace.PseudoMetrizableSpace α] [NormalSpace α]
theorem cX (hWP:∀ i,W i⊆P i)
  (hW':Tendsto (fun i=>ac (f i) (W i) (hW i)) L (𝓝 μ'))
  (hP':Tendsto (fun i=>ac (f i) (P i) (hP i)) L (𝓝 a))
  (hβ:Tendsto (fun i=>((W i).card:Z)/(P i).card) L (𝓝 β))
  {F:Set α} (hF:IsClosed F) :
  β*((μ':Measure α) F).toReal<=((a:Measure α) F).toReal:= by
 have hβ0:0<=β:=ge_of_tendsto hβ (Eventually.of_forall fun i=>by positivity)
 refine le_of_forall_gt_imp_ge_of_dense (fun r hr=>?_)
 have q1:(a:Measure α) F < ENNReal.ofReal r:=by
  rwa[<-ofReal_toReal (Z7 (a:Measure α) F),
   ofReal_lt_ofReal_iff (lt_of_le_of_lt toReal_nonneg hr)]
 obtain ⟨U,hFU,hUo,hU⟩:=Set.exists_isOpen_lt_of_lt F _ q1;obtain ⟨G,hGo,hFG,hGU⟩:=normal_exists_closure_subset hF hUo hFU;have h1:=dt hWP hW' hP' hβ hGo isClosed_closure subset_closure
 have h2:((μ':Measure α) F).toReal<=((μ':Measure α) G).toReal:=
  toReal_mono (Z7 _ _) (Zb hFG)
 have h3:((a:Measure α) (closure G)).toReal<=((a:Measure α) U).toReal:=
  toReal_mono (Z7 _ _) (Zb hGU)
 have h4:((a:Measure α) U).toReal < r:=by
  rw[<-ofReal_lt_ofReal_iff_of_nonneg toReal_nonneg,
   ofReal_toReal (Z7 _ _)]
  exact hU
 nlinarith [Z8 h2 hβ0]
theorem bN (hWP:∀ i,W i⊆P i)
  (hW':Tendsto (fun i=>ac (f i) (W i) (hW i)) L (𝓝 μ'))
  (hP':Tendsto (fun i=>ac (f i) (P i) (hP i)) L (𝓝 a))
  (hβ:Tendsto (fun i=>((W i).card:Z)/(P i).card) L (𝓝 β))
  {E:Set α} (hE:MeasurableSet E) :
  β*((μ':Measure α) E).toReal<=((a:Measure α) E).toReal:= by
 have hβ0:0<=β:=ge_of_tendsto hβ (Eventually.of_forall fun i=>by positivity)
 by_contra mu
 push Not at mu;rcases eq_or_lt_of_le hβ0 with h0 | mv
 · rw[<-h0,zero_mul] at mu
   exact absurd mu (not_lt.mpr toReal_nonneg)
 have q2:ENNReal.ofReal (((a:Measure α) E).toReal/β) < (μ':Measure α) E:=by
  rw[<-ofReal_toReal (Z7 (μ':Measure α) E),
   ofReal_lt_ofReal_iff_of_nonneg (by positivity),div_lt_iff₀ mv,mul_comm]
  exact mu
 obtain ⟨K,hKE,hKc,hK⟩:=hE.exists_lt_isClosed_of_ne_top (Z7 _ _) q2;have h1:=cX hWP hW' hP' hβ hKc
 have h2:((a:Measure α) E).toReal/β < ((μ':Measure α) K).toReal:=by
  rw[<-ofReal_lt_ofReal_iff_of_nonneg (by positivity),
   ofReal_toReal (Z7 _ _)]
  exact hK
 have h3:((a:Measure α) K).toReal<=((a:Measure α) E).toReal:=
  toReal_mono (Z7 _ _) (Zb hKE)
 rw[div_lt_iff₀ mv] at h2;linarith
end Domination
theorem cp {e δ:Z} (hδ:0 < δ) :
  ∀ᶠ j:ℕ in atTop,e/((j:Z)+1)<=δ:= by
 obtain ⟨N,hN⟩:=exists_nat_gt (e/δ)
 filter_upwards [eventually_ge_atTop N] with j hj
 rw[div_le_iff₀ (by positivity)]
 have:(N:Z)<=j:=by exact_mod_cast hj
 rw[div_lt_iff₀ hδ] at hN;nlinarith
noncomputable def b7 (m:ℕ):Z:=1/((m:Z)+2)
theorem cq (m:ℕ):0 < b7 m:=by unfold b7;positivity
theorem cV (m:ℕ):b7 m<=1/2:=by
 unfold b7
 apply one_div_le_one_div_of_le (by norm_num)
 have:(0:Z)<=m:=Z6 m;linarith
theorem gw:Antitone b7:=by
 intro m m' hmm';unfold b7
 apply one_div_le_one_div_of_le (by positivity)
 have:(m:Z)<=m':=by exact_mod_cast hmm'
 linarith
theorem b6 {ε:Z} (hε:0 < ε):∀ᶠ m in atTop,b7 m < ε:=by
 obtain ⟨n,hn⟩:=exists_nat_one_div_lt hε;refine eventually_atTop.mpr ⟨n,fun m hm=>lt_of_le_of_lt ?_ hn⟩;unfold b7
 apply one_div_le_one_div_of_le (by positivity)
 have:(n:Z)<=m:=by exact_mod_cast hm
 linarith
theorem db {ε:Z} (hε:0 < ε):∃ m,b7 m < ε:=
 (b6 hε).exists
theorem iJ {α β:Type*} [MeasurableSpace α] [MeasurableSpace β] (f:Pt->α)
  (P:Z1 Pt) {g:α->β} (hg:Measurable g) :
  (bm f P).map g=bm (g ∘ f) P:= by
 refine Measure.ext (fun s hs=>?_);rw[Measure.map_apply hg hs,aT _ _ (hg hs),aT _ _ hs];rfl
theorem gS {α β:Type*} [MeasurableSpace α] [MeasurableSpace β] (f:Pt->α)
  (P:Z1 Pt) (hP:P.Nonempty) {g:α->β} (hg:Measurable g) :
  (ac f P hP).map hg.aemeasurable=ac (g ∘ f) P hP:= by
 apply Subtype.ext
 exact iJ f P hg
theorem ax {α β ι:Type*} [MeasurableSpace α] [TopologicalSpace α]
  [OpensMeasurableSpace α] [MeasurableSpace β] [TopologicalSpace β] [BorelSpace β]
  {L:Filter ι} {f:ι->Pt->α} {P:ι->Z1 Pt} {hP:∀ i,(P i).Nonempty}
  {μ:PM α}
  (w6:Tendsto (fun i=>ac (f i) (P i) (hP i)) L (𝓝 μ)) {g:α->β}
  (hg:Continuous g) :
  Tendsto (fun i=>ac (g ∘ f i) (P i) (hP i)) L
   (𝓝 (μ.map hg.measurable.aemeasurable)):= by
 have:=((ProbabilityMeasure.continuous_map hg).tendsto μ).comp w6;refine this.congr (fun i=>?_);exact gS _ _ _ hg.measurable
theorem ah {α:Type*} [MeasurableSpace α] [TopologicalSpace α]
  [T2Space α] [BorelSpace α] [TopologicalSpace.PseudoMetrizableSpace α]
  [TopologicalSpace.SeparableSpace α]
  (f:ℕ->Pt->α) (P:ℕ->Z1 Pt) (hP:∀ n,(P n).Nonempty) {K:Set α}
  (hK:IsCompact K) (hmem:∀ n,∀ p∈P n,f n p∈K) :
  ∃ (φ:ℕ->ℕ) (μ:PM α),StrictMono φ/\
   Tendsto (fun n=>ac (f (φ n)) (P (φ n)) (hP (φ n))) atTop (𝓝 μ):= by
 set S:=range (fun n=>ac (f n) (P n) (hP n))
 have q3:IsTightMeasureSet {((μ:PM α):Measure α) | μ∈S}:=by
  rw[isTightMeasureSet_iff_exists_isCompact_measure_compl_le];intro ε _;refine ⟨K,hK,?_⟩
  rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
  have:(ac (f n) (P n) (hP n):Measure α) Kᶜ=0:= by
   rw[dr _ _ _ hK.isClosed.measurableSet.compl]
   have:aa (f n) (P n) Kᶜ=0:= by
    simp only[aa,Finset.card_eq_zero];refine Finset.eq_empty_of_forall_notMem (fun p hp=>?_);simp only[mem_filter,mem_compl_iff] at hp;exact hp.2 (hmem n p hp.1)
   simp[this]
  rw[this];exact zero_le
 have q4:=isCompact_closure_of_isTightMeasureSet q3
 obtain ⟨μ,-,φ,hφ,w6⟩:=
  q4.tendsto_subseq (fun n=>subset_closure (mem_range_self n))
 exact ⟨φ,μ,hφ,w6⟩
theorem aL {c:Z} (hc:0 < c) {f g:ℕ->ℕ}
  (hg:Tendsto g atTop atTop) (h:∀ n,c*g n<=f n):Tendsto f atTop atTop:= by
 refine tendsto_atTop.2 (fun b=>?_)
 filter_upwards [tendsto_atTop.1 hg ⌈(b:Z)/c⌉₊] with n hn
 have h1:(b:Z)/c<=g n:=(Nat.le_ceil _).trans (by exact_mod_cast hn)
 rw[div_le_iff₀ hc] at h1;have:=h n
 have:(b:Z)<=f n:=by nlinarith
 exact_mod_cast this
def FSeq.comp {k M:ℕ} (S:FSeq k M) (φ:ℕ->ℕ) (hφ:StrictMono φ):FSeq k M where
 P n:=S.P (φ n)
 inF n:=S.inF (φ n)
 nonempty n:=S.nonempty (φ n)
 card_tendsto:=S.card_tendsto.comp hφ.tendsto_atTop
noncomputable def FSeq.image {k M:ℕ} (S:FSeq k M) (A:Pt ≃ᵃ[Z] Pt):FSeq k M where
 P n:=(S.P n).image A
 inF n:=aB A (S.inF n)
 nonempty n:=(S.nonempty n).image _
 card_tendsto:= by
  simp_rw [Finset.card_image_of_injective _ A.injective]
  exact S.card_tendsto
noncomputable def FSeq.mapSeq {k M:ℕ} (S:FSeq k M) (φ:ℕ->ℕ) (hφ:StrictMono φ)
  (A:ℕ->Pt ≃ᵃ[Z] Pt):FSeq k M where
 P n:=(S.P (φ n)).image (A n)
 inF n:=aB (A n) (S.inF (φ n))
 nonempty n:=(S.nonempty (φ n)).image _
 card_tendsto:= by
  simp_rw [Finset.card_image_of_injective _ (A _).injective]
  exact S.card_tendsto.comp hφ.tendsto_atTop
noncomputable def FSeq.ofDominating {k M:ℕ} (S:FSeq k M) {φ:ℕ->ℕ} (hφ:StrictMono φ)
  (Q:ℕ->Z1 Pt) (hQ:∀ n,InF k M (Q n)) {c:Z} (hc:0 < c)
  (kh:∀ n,c*(S.P (φ n)).card<=(Q n).card):FSeq k M where
 P:=Q
 inF:=hQ
 nonempty n:= by
  have h1:(1:Z)<=(S.P (φ n)).card:=by exact_mod_cast (S.nonempty (φ n)).card_pos
  have h2:(0:Z) < (Q n).card:=by nlinarith [kh n]
  exact Finset.card_pos.mp (by exact_mod_cast h2)
 card_tendsto:=aL (g:=fun n=>(S.P (φ n)).card) hc
  (S.card_tendsto.comp hφ.tendsto_atTop) kh
end BLBC
end
section
open Set
namespace BLBC
open scoped Classical
namespace AtomlessBlock
noncomputable def val (V:Z1 Z) (i:ℕ):Z:=
 if h:0 < V.card then V.orderEmbOfFin rfl ⟨min i (V.card-1),by omega⟩ else 0
theorem eR {V:Z1 Z} {i:ℕ} (hi:i < V.card) :
  val V i=V.orderEmbOfFin rfl ⟨i,hi⟩:= by
 have h:0 < V.card:=by omega
 simp only[val,h,dite_true];congr 2;omega
theorem j6 {V:Z1 Z} (hV:0 < V.card) (i:ℕ):val V i∈V:=by
 simp only[val,hV,dite_true];exact Finset.orderEmbOfFin_mem _ _ _
theorem dG (V:Z1 Z):Monotone (val V):=by
 intro i j hij
 by_cases h:0 < V.card
 · simp only[val,h,dite_true]
   exact(V.orderEmbOfFin rfl).monotone (Fin.mk_le_mk.mpr (by omega))
 · simp[val,h]
theorem dR {V:Z1 Z} {i j:ℕ} (hij:i < j) (hj:j < V.card):val V i < val V j:=by
 rw[eR (hij.trans hj),eR hj];exact(V.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr hij)
theorem fr {V:Z1 Z} {i j:ℕ} (_hi:i < V.card) (hj:j < V.card) :
  val V i < val V j↔i < j:= by
 constructor
 · intro h
   by_contra h'
   exact absurd (dG V (not_lt.mp h')) (not_le.mpr h)
 · exact fun h=>dR h hj
theorem be {V:Z1 Z} {i j:ℕ} (hi:i < V.card) (hj:j < V.card) :
  val V i<=val V j↔i<=j:= by
 rw[<-not_lt,fr hj hi,not_lt]
theorem iO (V:Z1 Z):(Finset.range V.card).image (val V)=V:=by
 conv_rhs=>rw[<-Finset.image_orderEmbOfFin_univ V rfl]
 ext y;simp only[Finset.mem_image,Finset.mem_range,Finset.mem_univ,true_and];constructor
 · rintro ⟨i,hi,rfl⟩
   exact ⟨⟨i,hi⟩,(eR hi).symm⟩
 · rintro ⟨i,rfl⟩
   exact ⟨i,i.2,eR i.2⟩
theorem jQ (V:Z1 Z):InjOn (val V) (Finset.range V.card:Set ℕ):=by
 intro i hi j hj h;simp only[coe_range,mem_Iio] at hi hj;rcases lt_trichotomy i j with hij | hij | hij
 · exact absurd h (dR hij hj).ne
 · exact hij
 · exact absurd h (dR hij hi).ne'
theorem aN (V:Z1 Z) (q:Z->Prop) [DecidablePred q] :
  (V.filter q).card=((Finset.range V.card).filter (fun i=>q (val V i))).card:= by
 conv_lhs=>rw[<-iO V]
 rw[filter_image,Finset.card_image_of_injOn];exact(jQ V).mono (coe_subset.mpr (filter_subset _ _))
theorem bK {P:Z1 Pt} {x:Pt->Z} (hx:InjOn x P) (q:Z->Prop)
  [DecidablePred q]:(P.filter (fun p=>q (x p))).card=((P.image x).filter q).card:= by
 rw[filter_image,Finset.card_image_of_injOn
  (hx.mono (coe_subset.mpr (filter_subset _ _)))]
theorem fN {V:Z1 Z} {i:ℕ} (hi:i < V.card) :
  (V.filter (· < val V i)).card=i:= by
 rw[aN]
 have:(Finset.range V.card).filter (fun j=>val V j < val V i)=Finset.range i:= by
  ext j;simp only[mem_filter,Finset.mem_range];constructor
  · rintro ⟨hj,h⟩;exact(fr hj hi).mp h
  · intro hj;exact ⟨hj.trans hi,dR hj hi⟩
 rw[this,card_range]
theorem ff {V:Z1 Z} {i j:ℕ} (hij:i<=j) (hj:j < V.card) :
  (V.filter (fun y=>val V i<=y/\y<=val V j)).card=j+1-i:= by
 rw[aN]
 have:(Finset.range V.card).filter (fun l=>val V i<=val V l/\val V l<=val V j) =
   Finset.Ico i (j+1):= by
  ext l;simp only[mem_filter,Finset.mem_range,Finset.mem_Ico];constructor
  · rintro ⟨hl,h1,h2⟩
    exact ⟨(be (by omega) hl).mp h1,by have:=(be hl hj).mp h2;omega⟩
  · rintro ⟨h1,h2⟩
    exact ⟨by omega,(be (by omega) (by omega)).mpr h1,
     (be (by omega) hj).mpr (by omega)⟩
 rw[this,Nat.card_Ico]
theorem fe {V:Z1 Z} {i j:ℕ} (hij:i<=j) (hj:j < V.card) :
  (V.filter (fun y=>val V i<=y/\y < val V j)).card=j-i:= by
 rw[aN]
 have:(Finset.range V.card).filter (fun l=>val V i<=val V l/\val V l < val V j) =
   Finset.Ico i j:= by
  ext l;simp only[mem_filter,Finset.mem_range,Finset.mem_Ico];constructor
  · rintro ⟨hl,h1,h2⟩
    exact ⟨(be (by omega) hl).mp h1,(fr hl hj).mp h2⟩
  · rintro ⟨h1,h2⟩
    exact ⟨by omega,(be (by omega) (by omega)).mpr h1,dR h2 hj⟩
 rw[this,Nat.card_Ico]
noncomputable def jv (V:Z1 Z) (y:Z):ℕ:=(V.filter (· < y)).card
theorem ho {V:Z1 Z} {i:ℕ} (hi:i < V.card):jv V (val V i)=i:=
 fN hi
theorem dA {V:Z1 Z} {y:Z} (hy:y∈V):∃ i < V.card,val V i=y:=by
 rw[<-iO V] at hy;obtain ⟨i,hi,rfl⟩:=Z5 hy;exact ⟨i,Finset.mem_range.mp hi,rfl⟩
theorem iX {V:Z1 Z} {y:Z} (hy:y∈V):jv V y < V.card:=by
 obtain ⟨i,hi,rfl⟩:=dA hy;rw[ho hi];exact hi
theorem jU {V:Z1 Z} {y:Z} (hy:y∈V):val V (jv V y)=y:=by
 obtain ⟨i,hi,rfl⟩:=dA hy;rw[ho hi]
noncomputable def Qf (V:Z1 Z) (s:Z):Z:=val V ⌈s*V.card⌉₊
theorem kc (V:Z1 Z):Monotone (Qf V):=by
 intro s t hst;exact dG V (Nat.ceil_mono (Z9 hst (Z6 _)))
theorem ke {V:Z1 Z} (hV:0 < V.card) (s:Z):Qf V s∈V:=j6 hV _
theorem bV {N m b:ℕ} (hm:0 < m) (hb:b<=m) :
  ((Finset.range N).filter (fun i=>i*m < b*N)).card=⌈(b:Z)*N/m⌉₊:= by
 have q5:(0:Z) < m:=by exact_mod_cast hm
 have:(Finset.range N).filter (fun i=>i*m < b*N)=Finset.range ⌈(b:Z)*N/m⌉₊:= by
  ext i;simp only[mem_filter,Finset.mem_range];rw[Nat.lt_ceil,lt_div_iff₀ q5];constructor
  · rintro ⟨-,h⟩;exact_mod_cast h
  · intro h
    have h':i*m < b*N:=by exact_mod_cast h
    refine ⟨?_,h'⟩
    by_contra hN
    push Not at hN;have:N*m<=i*m:=Nat.mul_le_mul_right m hN;have:b*N<=m*N:=Nat.mul_le_mul_right N hb;nlinarith
 rw[this,card_range]
theorem jR {N m a:ℕ} (hm:0 < m) (ha:a < m) :
  (((Finset.range N).filter (fun i=>i*m/N=a)).card:Z)<=N/m+1/\
   (N:Z)/m-1<=((Finset.range N).filter (fun i=>i*m/N=a)).card:= by
 rcases Nat.eq_zero_or_pos N with hN | hN
 · subst hN
   simp only[Finset.range_zero,Finset.filter_empty,Finset.card_empty,Nat.cast_zero,
    zero_div,zero_add,zero_le_one,zero_sub,Left.neg_nonpos_iff,true_and]
 have q5:(0:Z) < m:=by exact_mod_cast hm
 have q6:(Finset.range N).filter (fun i=>i*m < (a+1)*N) =
   (Finset.range N).filter (fun i=>i*m/N=a)∪
    (Finset.range N).filter (fun i=>i*m < a*N):= by
  ext i;simp only[mem_filter,Finset.mem_union,Finset.mem_range];constructor
  · rintro ⟨hi,h⟩
    by_cases h':i*m < a*N
    · exact Or.inr ⟨hi,h'⟩
    · left
      refine ⟨hi,?_⟩;push Not at h'
      have h1:a<=i*m/N:=(Nat.le_div_iff_mul_le hN).mpr (by linarith)
      have h2:i*m/N < a+1:=(Nat.div_lt_iff_lt_mul hN).mpr (by linarith)
      omega
  · rintro (⟨hi,h⟩ | ⟨hi,h⟩)
    · refine ⟨hi,?_⟩
      have:=Nat.lt_mul_div_succ (i*m) hN;rw[h] at this;nlinarith
    · exact ⟨hi,by nlinarith⟩
 have m6:Disjoint ((Finset.range N).filter (fun i=>i*m/N=a))
   ((Finset.range N).filter (fun i=>i*m < a*N)):= by
  rw[disjoint_filter];intro i _ h1 h2;have:=Nat.div_mul_le_self (i*m) N;rw[h1] at this;nlinarith
 have hc:=card_union_of_disjoint m6
 rw[<-q6,bV hm (by omega),
  bV hm ha.le] at hc
 have e1:=Nat.le_ceil ((((a+1:ℕ):Z))*N/m)
 have e2:=Nat.ceil_lt_add_one (by positivity:(0:Z)<=((a+1:ℕ):Z)*N/m)
 have e3:=Nat.le_ceil (((a:ℕ):Z)*N/m)
 have e4:=Nat.ceil_lt_add_one (by positivity:(0:Z)<=((a:ℕ):Z)*N/m)
 have q7:(⌈((a+1:ℕ):Z)*N/m⌉₊:Z) =
   ((Finset.range N).filter (fun i=>i*m/N=a)).card + ⌈((a:ℕ):Z)*N/m⌉₊:= by
  exact_mod_cast hc
 have q8:((a+1:ℕ):Z)*N/m=(a:Z)*N/m+N/m:=by push_cast;ring
 rw[q8] at e1 e2 q7;constructor <;> linarith
noncomputable def b8 (V:Z1 Z) (m:ℕ) (y:Z):ℕ:=jv V y*m/V.card
noncomputable def bs (P:Z1 Pt) (x:Pt->Z) (m a:ℕ):Z1 Pt:=
 P.filter (fun p=>b8 (P.image x) m (x p)=a)
theorem iP {V:Z1 Z} {y:Z} (hy:y∈V) {m:ℕ} (hm:0 < m):b8 V m y < m:=by
 unfold b8;have h:=iX hy
 rw[Nat.div_lt_iff_lt_mul (by omega)]
 exact Nat.mul_lt_mul_of_pos_right h hm |>.trans_eq (Nat.mul_comm _ _)
theorem jN (V:Z1 Z) {y z:Z} (h:y<=z):jv V y<=jv V z:=
 Z2 (Finset.monotone_filter_right _ (fun _ _ hw=>lt_of_lt_of_le hw h))
theorem jr (V:Z1 Z) (m:ℕ) {y z:Z} (h:y<=z):b8 V m y<=b8 V m z:=
 Nat.div_le_div_right (Nat.mul_le_mul_right m (jN V h))
theorem jG (V:Z1 Z) {m₀ r:ℕ} (hr:0 < r) (y:Z) :
  b8 V (m₀*r) y/r=b8 V m₀ y:= by
 unfold b8;rw[Nat.div_div_eq_div_mul,<-Nat.mul_assoc,Nat.mul_div_mul_right _ _ hr]
theorem d8 {P:Z1 Pt} {x:Pt->Z} (hx:InjOn x P) {m a:ℕ} (hm:0 < m)
  (ha:a < m) :
  ((bs P x m a).card:Z)<=P.card/m+1/\
   (P.card:Z)/m-1<=(bs P x m a).card:= by
 have q9:(P.image x).card=P.card:=Finset.card_image_of_injOn hx
 have:(bs P x m a).card =
   ((Finset.range P.card).filter (fun i=>i*m/P.card=a)).card:= by
  unfold bs;rw[bK hx (fun y=>b8 (P.image x) m y=a),aN,q9];congr 1;refine filter_congr (fun i hi=>?_)
  rw[b8,ho (by rw[q9];exact Finset.mem_range.mp hi),q9]
 rw[this];exact jR hm ha
theorem fA {P:Z1 Pt} {x:Pt->Z} {m a:ℕ} (hm:0 < m) {p:Pt}
  (hp:p∈bs P x m a) :
  Qf (P.image x) (a/m)<=x p/\x p<=Qf (P.image x) ((a+1)/m):= by
 have qc:p∈P:=(Z3 hp).1;have hc:b8 (P.image x) m (x p)=a:=(Z3 hp).2
 set V:=P.image x with hV
 have hy:x p∈V:=mem_image_of_mem x qc
 set b:=jv V (x p) with hρ
 have hN:0 < V.card:=Finset.card_pos.mpr ⟨_,hy⟩
 have q5:(0:Z) < m:=by exact_mod_cast hm
 unfold b8 at hc;rw[<-hρ] at hc
 have h1:a*V.card<=b*m:=by
  have:=Nat.div_mul_le_self (b*m) V.card;rw[hc] at this;exact this
 have h2:b*m < (a+1)*V.card:=by
  have:=Nat.lt_mul_div_succ (b*m) hN;rw[hc] at this;linarith
 rw[<-jU hy];constructor
 · apply dG
   rw[Nat.ceil_le,div_mul_eq_mul_div,div_le_iff₀ q5];exact_mod_cast h1
 · apply dG
   refine le_of_lt (Nat.lt_ceil.mpr ?_);rw[div_mul_eq_mul_div,lt_div_iff₀ q5];exact_mod_cast h2
noncomputable def aE (P:Z1 Pt) (x:Pt->Z):Z1 (Pt×Pt×Pt):=
 (P×ˢ P×ˢ P).filter (fun t=>x t.1 < x t.2.1/\x t.2.1 < x t.2.2/\
  Collinear Z ({t.1,t.2.1,t.2.2}:Set Pt))
theorem az {P:Z1 Pt} {x:Pt->Z} {t:Pt×Pt×Pt} :
  t∈aE P x↔(t.1∈P/\t.2.1∈P/\t.2.2∈P)/\x t.1 < x t.2.1/\
   x t.2.1 < x t.2.2/\Collinear Z ({t.1,t.2.1,t.2.2}:Set Pt):= by
 simp only[aE,mem_filter,mem_product]
theorem bt {k:ℕ} {P:Z1 Pt} (hP:NoKCollinear k P)
  {T:Z1 (Pt×Pt×Pt)} (f:Pt×Pt×Pt->Pt×Pt) (g:Pt×Pt×Pt->Pt)
  (hdet:∀ t∈T,∀ t'∈T,f t=f t'->g t=g t'->t=t')
  (hline:∀ t∈T,(f t).1∈P/\(f t).2∈P/\(f t).1≠(f t).2/\g t∈P/\
   g t≠(f t).1/\g t≠(f t).2/\g t∈line[Z,(f t).1,(f t).2])
  (X:Z1 (Pt×Pt)) :
  (T.filter (fun t=>f t∈X)).card<=(k-3)*X.card:= by
 calc (T.filter (fun t=>f t∈X)).card
     <=(k-3)*((T.filter (fun t=>f t∈X)).image f).card:= by
       apply card_le_mul_card_image
       intro b hb;obtain ⟨t₀,ht₀,rfl⟩:=Z5 hb;have ht0T:=(Z3 ht₀).1;obtain ⟨h1,h2,h12,-⟩:=hline t₀ ht0T
       calc _<=(P.filter (fun r=>r≠(f t₀).1/\r≠(f t₀).2/\
               r∈line[Z,(f t₀).1,(f t₀).2])).card:= by
             apply card_le_card_of_injOn g
             · intro t ht
               simp only[coe_filter,Zc,mem_filter] at ht ⊢;obtain ⟨⟨vk,-⟩,hft⟩:=ht;obtain ⟨-,-,-,hg,hg1,hg2,hgl⟩:=hline t vk;rw[hft] at hg1 hg2 hgl;exact ⟨hg,hg1,hg2,hgl⟩
             · intro t ht t' mw hgg
               simp only[coe_filter,Zc,mem_filter] at ht mw;exact hdet t ht.1.1 t' mw.1.1 (ht.2.trans mw.2.symm) hgg
         _<=k-3:=dV hP h1 h2 h12
   _<=(k-3)*X.card:= by
       refine Nat.mul_le_mul_left _ (Z2 ?_);intro b hb;obtain ⟨t,ht,rfl⟩:=Z5 hb;exact(Z3 ht).2
theorem bh {P:Z1 Pt} {x:Pt->Z} {t:Pt×Pt×Pt}
  (ht:t∈aE P x) :
  t.2.2∈line[Z,t.1,t.2.1]/\t.2.1∈line[Z,t.1,t.2.2]/\t.1∈line[Z,t.2.1,t.2.2]/\
   t.1≠t.2.1/\t.1≠t.2.2/\t.2.1≠t.2.2:= by
 obtain ⟨-,h1,h2,wx⟩:=az.mp ht
 have qd:t.1≠t.2.1:=fun h=>by rw[h] at h1;exact lt_irrefl _ h1
 have qe:t.1≠t.2.2:=fun h=>by rw[h] at h1;exact lt_irrefl _ (h1.trans h2)
 have qg:t.2.1≠t.2.2:=fun h=>by rw[h] at h2;exact lt_irrefl _ h2
 refine ⟨wx.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) qd,
  wx.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) qe,
  wx.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) qg,qd,qe,qg⟩
theorem aM {k:ℕ} {P:Z1 Pt} (hP:NoKCollinear k P)
  (x:Pt->Z) (X:Z1 (Pt×Pt)) :
  ((aE P x).filter (fun t=>(t.1,t.2.1)∈X)).card<=(k-3)*X.card:=
 bt hP (fun t=>(t.1,t.2.1)) (fun t=>t.2.2)
  (fun t _ t' _ h1 h2=>by
   simp only[Prod.mk.injEq] at h1;exact Prod.ext h1.1 (Prod.ext h1.2 h2))
  (fun t ht=>by
   obtain ⟨⟨hp1,hp2,hp3⟩,-⟩:=az.mp ht;obtain ⟨hl,-,-,qd,qe,qg⟩:=bh ht;exact ⟨hp1,hp2,qd,hp3,qe.symm,qg.symm,hl⟩) X
theorem cC {k:ℕ} {P:Z1 Pt} (hP:NoKCollinear k P)
  (x:Pt->Z) (X:Z1 (Pt×Pt)) :
  ((aE P x).filter (fun t=>(t.1,t.2.2)∈X)).card<=(k-3)*X.card:=
 bt hP (fun t=>(t.1,t.2.2)) (fun t=>t.2.1)
  (fun t _ t' _ h1 h2=>by
   simp only[Prod.mk.injEq] at h1;exact Prod.ext h1.1 (Prod.ext h2 h1.2))
  (fun t ht=>by
   obtain ⟨⟨hp1,hp2,hp3⟩,-⟩:=az.mp ht;obtain ⟨-,hl,-,qd,qe,qg⟩:=bh ht;exact ⟨hp1,hp3,qe,hp2,qd.symm,qg,hl⟩) X
theorem cB {k:ℕ} {P:Z1 Pt} (hP:NoKCollinear k P)
  (x:Pt->Z) (X:Z1 (Pt×Pt)) :
  ((aE P x).filter (fun t=>(t.2.1,t.2.2)∈X)).card<=(k-3)*X.card:=
 bt hP (fun t=>(t.2.1,t.2.2)) (fun t=>t.1)
  (fun t _ t' _ h1 h2=>by
   simp only[Prod.mk.injEq] at h1;exact Prod.ext h2 (Prod.ext h1.1 h1.2))
  (fun t ht=>by
   obtain ⟨⟨hp1,hp2,hp3⟩,-⟩:=az.mp ht;obtain ⟨-,-,hl,qd,qe,qg⟩:=bh ht;exact ⟨hp2,hp3,qg,hp1,qd,qe,hl⟩) X
theorem dB {P:Z1 Pt} {x:Pt->Z} (hx:InjOn x P) :
  (bn P).card<=(aE P x).card:= by
 refine Finset.card_le_card_of_surjOn (fun t=>({t.1,t.2.1,t.2.2}:Z1 Pt)) ?_;intro S hS;simp only[bn,coe_filter,Zc,Finset.mem_powersetCard] at hS;obtain ⟨⟨hSP,hS3⟩,wx⟩:=hS
 have key:∀ p q r,p∈S->q∈S->r∈S->x p < x q->x q < x r->
   S∈(fun t:Pt×Pt×Pt=>({t.1,t.2.1,t.2.2}:Z1 Pt)) ''
    (aE P x:Set (Pt×Pt×Pt)):= by
  intro p q r hp hq hr h1 h2
  have qd:p≠q:=fun h=>by rw[h] at h1;exact lt_irrefl _ h1
  have qe:p≠r:=fun h=>by rw[h] at h1;exact lt_irrefl _ (h1.trans h2)
  have qg:q≠r:=fun h=>by rw[h] at h2;exact lt_irrefl _ h2
  have kk:({p,q,r}:Z1 Pt)⊆S:=by simp[Finset.insert_subset_iff,hp,hq,hr]
  have hc:({p,q,r}:Z1 Pt).card=3:=by rw[card_insert_of_notMem (by simp[qd,qe]),card_pair qg]
  have qh:({p,q,r}:Z1 Pt)=S:=
   Finset.eq_of_subset_of_card_le kk (by rw[hc,hS3])
  refine ⟨(p,q,r),?_,qh⟩;rw[Finset.mem_coe,az];refine ⟨⟨hSP hp,hSP hq,hSP hr⟩,h1,h2,?_⟩
  have:(({p,q,r}:Z1 Pt):Set Pt)=({p,q,r}:Set Pt):=by simp
  rw[<-this,qh];exact wx
 obtain ⟨a,b,c,vz,hac,hbc,rfl⟩:=Finset.card_eq_three.mp hS3
 have ha:a∈({a,b,c}:Z1 Pt):=by simp
 have hb:b∈({a,b,c}:Z1 Pt):=by simp
 have hc:c∈({a,b,c}:Z1 Pt):=by simp
 have qi:x a≠x b:=fun h=>vz (hx (hSP ha) (hSP hb) h);have qj:x a≠x c:=fun h=>hac (hx (hSP ha) (hSP hc) h);have qk:x b≠x c:=fun h=>hbc (hx (hSP hb) (hSP hc) h)
 rcases lt_or_gt_of_ne qi with h1 | h1 <;> rcases lt_or_gt_of_ne qj with h2 | h2 <;>
  rcases lt_or_gt_of_ne qk with h3 | h3
 · exact key a b c ha hb hc h1 h3
 · exact key a c b ha hc hb h2 h3
 · exact absurd (h1.trans h3) (not_lt.mpr h2.le)
 · exact key c a b hc ha hb h2 h1
 · exact key b a c hb ha hc h1 h2
 · exact absurd (h3.trans h1) (not_lt.mpr h2.le)
 · exact key b c a hb hc ha h3 h2
 · exact key c b a hc hb ha h3 h1
theorem d7 {k M:ℕ} (hM:1<=M) {P:Z1 Pt} (hP:InF k M P)
  {x:Pt->Z} (hx:InjOn x P) (hN:8*M<=P.card) :
  (P.card:Z) ^ 2/(16*M)<=(aE P x).card:= by
 have h:=(fW hP).trans (dB hx)
 set N:=P.card with hNdef
 set h2:=N/2 with hh2
 set q:=(N-h2)/M with hq
 have e1:N<=2*h2+1:=by omega
 have e2:N-h2 < (q+1)*M:=by
  have:=Nat.lt_mul_div_succ (N-h2) (show 0 < M by omega)
  rw[<-hq] at this;linarith
 have e3:h2<=N:=by omega
 have e4:2*h2<=N:=by omega
 have r4:2*(h2:Z)<=N:=by exact_mod_cast e4
 have r1:(N:Z)<=2*h2+1:=by exact_mod_cast e1
 have r2:(N:Z)-h2 < (q+1)*M:=by
  have:((N-h2:ℕ):Z) < ((q+1)*M:ℕ):=by exact_mod_cast e2
  push_cast [e3] at this;linarith
 have r3:((h2*q:ℕ):Z)<=(aE P x).card:=by exact_mod_cast h
 have ql:(1:Z)<=M:=by exact_mod_cast hM
 have qm:8*(M:Z)<=N:=by exact_mod_cast hN
 push_cast at r3
 rw[div_le_iff₀ (by positivity)]
 have qn:(N:Z)/2-M<=q*M:=by nlinarith
 have qo:(0:Z)<=q:=Z6 _;have qp:(0:Z)<=h2:=Z6 _;nlinarith [Z8 qn qp]
theorem cv {α:Type*} {s:Z1 α} {B:Z} (h:(s.card:Z)<=B+1)
  (_hB:0<=B) :
  s.card<=⌊B⌋₊ + 1:= by
 have:(s.card:Z) < ⌊B⌋₊ + 1+1:=by linarith [Nat.lt_floor_add_one B]
 have:s.card < ⌊B⌋₊ + 1+1:=by exact_mod_cast this
 omega
set_option maxHeartbeats 1000000 in
theorem fI {k M:ℕ} (hk:4<=k) (hM:1<=M) {P:Z1 Pt}
  (hP:InF k M P) {x:Pt->Z} (hx:InjOn x P) {m₀ r:ℕ} (hr:0 < r)
  (hm₀:256*(k-3)*M<=m₀) (good:ℕ->Prop) [DecidablePred good] {δ:Z}
  (hδ:δ*(384*((k-3:ℕ):Z)*M)<=1)
  (ya:(((Finset.range (m₀*r)).filter (fun a=>¬ good a)).card:Z)<=
   δ*((m₀*r:ℕ):Z))
  (hN:8*M<=P.card) (hNm:m₀*r<=P.card) :
  ∃ a b c,a < m₀*r/\b < m₀*r/\c < m₀*r/\good a/\good b/\good c/\
   a/r < b/r/\b/r < c/r/\
   (P.card:Z) ^ 2/(32*M*((m₀*r:ℕ):Z) ^ 3)<=
    (ae (bs P x (m₀*r) a) (bs P x (m₀*r) b)
     (bs P x (m₀*r) c)).card:= by
 obtain ⟨m,hm⟩:∃ m,m=m₀*r:=⟨_,rfl⟩;obtain ⟨N,hNd⟩:∃ N,N=P.card:=⟨_,rfl⟩;obtain ⟨K,hK⟩:∃ K,K=k-3:=⟨_,rfl⟩;rw[<-hm,<-hNd];rw[<-hm] at ya;rw[<-hK] at hm₀ hδ;rw[<-hNd] at hN;rw[<-hm,<-hNd] at hNm
 have qq:1<=K:=by omega
 have hm₀pos:0 < m₀:=by
  have:0 < 256*K*M:=Nat.mul_pos (Nat.mul_pos (by norm_num) qq) hM
  omega
 have qr:0 < m:=by rw[hm];exact Nat.mul_pos hm₀pos hr
 have qs:0 < N:=by omega
 set V:=P.image x with hV
 have q9:V.card=N:=by rw[hNd];exact Finset.card_image_of_injOn hx
 obtain ⟨cell,wa⟩:∃ f:Pt->ℕ,f=fun p=>b8 V m (x p):=⟨_,rfl⟩
 have qu:∀ p∈P,cell p < m:=fun p hp=>by rw[wa];exact iP (mem_image_of_mem x hp) qr
 have qv:∀ p,cell p/r=b8 V m₀ (x p):=fun p=>by rw[wa,hm];exact jG V hr _
 have qw:∀ p q,x p < x q->cell p/r<=cell q/r:=fun p q h=>by rw[qv,qv];exact jr V m₀ h.le
 have qx:∀ a,bs P x m a=P.filter (fun p=>cell p=a):=fun a=>by rw[wa];rfl
 have qy:(1:Z)<=M:=by exact_mod_cast hM
 have qz:(0:Z) < M:=by linarith
 have v0:(1:Z)<=K:=by exact_mod_cast qq
 have v1:(0:Z) < N:=by exact_mod_cast qs
 have v2:(0:Z) < m:=by exact_mod_cast qr
 have hm0r:(0:Z) < m₀:=by exact_mod_cast hm₀pos
 have hm₀big:256*(K:Z)*M<=m₀:=by exact_mod_cast hm₀
 have v3:(m:Z)<=N:=by exact_mod_cast hNm
 have hm0m:(m₀:Z)<=m:=by
  have:m₀<=m:=by rw[hm];exact Nat.le_mul_of_pos_right m₀ hr
  exact_mod_cast this
 have hδ0:0<=δ:=by
  have:(0:Z)<=δ*m:=le_trans (Z6 _) ya;exact nonneg_of_mul_nonneg_left this v2
 set T:=aE P x with hT
 have v4:(N:Z) ^ 2/(16*M)<=T.card:=by rw[hNd];exact d7 hM hP hx (by rw[<-hNd];exact hN)
 obtain ⟨BadPts,hBadPts⟩:∃ B,B=P.filter (fun p=>¬ good (cell p)):=⟨_,rfl⟩
 have v5:(BadPts.card:Z)<=2*δ*N:=by
  have h1:BadPts.card<=(⌊(N:Z)/m⌋₊ + 1)*
    ((Finset.range m).filter (fun a=>¬ good a)).card:= by
   refine le_trans (card_le_mul_card_image BadPts _ (f:=cell) ?_)
    (Nat.mul_le_mul_left _ ?_)
   · intro a ha
     obtain ⟨p,hp,rfl⟩:=Z5 ha;rw[hBadPts] at hp;have qc:p∈P:=(Z3 hp).1
     refine cv ?_ (by positivity)
     refine le_trans ?_ (hNd ▸ (d8 hx qr (qu p qc)).1);refine Nat.cast_le.mpr (Z2 ?_);intro q hq;rw[qx];rw[hBadPts] at hq;simp only[mem_filter] at hq ⊢;exact ⟨hq.1.1,hq.2⟩
   · refine Z2 (fun a ha=>?_)
     obtain ⟨p,hp,rfl⟩:=Z5 ha;simp only[hBadPts,mem_filter,Finset.mem_range] at hp ⊢;exact ⟨qu p hp.1,hp.2⟩
  have h2:(BadPts.card:Z)<=((N:Z)/m+1)*(δ*m):=by
   have kp:(BadPts.card:Z)<=((⌊(N:Z)/m⌋₊:Z)+1)*
     (((Finset.range m).filter (fun a=>¬ good a)).card:Z):=by exact_mod_cast h1
   refine kp.trans (mul_le_mul (by linarith [Nat.floor_le (by positivity:(0:Z)<=N/m)])
    ya (Z6 _)
    (by positivity))
  have:((N:Z)/m+1)*(δ*m)=δ*(N+m):=by field_simp
  nlinarith
 obtain ⟨SameC,hSameC⟩:∃ C,C=(P×ˢ P).filter (fun pq=>cell pq.1/r=cell pq.2/r):=
  ⟨_,rfl⟩
 have v6:(SameC.card:Z)<=((N:Z)/m₀+1)*N:=by
  have h1:SameC.card<=(⌊(N:Z)/m₀⌋₊ + 1)*N:=by
   refine le_trans (card_le_mul_card_image SameC _ (f:=(Prod.fst:Pt×Pt->Pt)) ?_)
    (Nat.mul_le_mul_left _ ?_)
   · intro p hp
     obtain ⟨pq,hpq,rfl⟩:=Z5 hp;rw[hSameC] at hpq;have qc:pq.1∈P:=(mem_product.mp (Z3 hpq).1).1
     refine cv ?_ (by positivity)
     have v7:b8 V m₀ (x pq.1) < m₀:=iP (mem_image_of_mem x qc) hm₀pos;refine le_trans ?_ (hNd ▸ (d8 hx hm₀pos v7).1);refine Nat.cast_le.mpr ?_;refine card_le_card_of_injOn Prod.snd ?_ ?_
     · intro w hw
       simp only[coe_filter,Zc,hSameC,mem_filter,
        mem_product] at hw
       simp only[bs,coe_filter,Zc];refine ⟨hw.1.1.2,?_⟩;rw[<-qv,<-qv,<-hw.1.2,hw.2]
     · intro w hw w' hw' h
       simp only[coe_filter,Zc,hSameC,mem_filter] at hw hw';exact Prod.ext (hw.2.trans hw'.2.symm) h
   · rw[hNd]
     refine Z2 (fun p hp=>?_);obtain ⟨pq,hpq,rfl⟩:=Z5 hp;rw[hSameC] at hpq;exact(mem_product.mp (Z3 hpq).1).1
  have kp:(SameC.card:Z)<=((⌊(N:Z)/m₀⌋₊:Z)+1)*N:=by exact_mod_cast h1
  exact kp.trans (Z9
   (by linarith [Nat.floor_le (by positivity:(0:Z)<=N/m₀)]) v1.le)
 obtain ⟨GoodT,hGoodT⟩:∃ G,G=T.filter (fun t=>good (cell t.1)/\good (cell t.2.1)/\
   good (cell t.2.2)/\cell t.1/r < cell t.2.1/r/\cell t.2.1/r < cell t.2.2/r):=
  ⟨_,rfl⟩
 obtain ⟨B1,hB1⟩:∃ B,B=T.filter (fun t=>(t.1,t.2.1)∈BadPts×ˢ P):=⟨_,rfl⟩;obtain ⟨B2,hB2⟩:∃ B,B=T.filter (fun t=>(t.1,t.2.1)∈P×ˢ BadPts):=⟨_,rfl⟩;obtain ⟨B3,hB3⟩:∃ B,B=T.filter (fun t=>(t.1,t.2.2)∈P×ˢ BadPts):=⟨_,rfl⟩;obtain ⟨B4,hB4⟩:∃ B,B=T.filter (fun t=>(t.1,t.2.1)∈SameC):=⟨_,rfl⟩;obtain ⟨B5,hB5⟩:∃ B,B=T.filter (fun t=>(t.2.1,t.2.2)∈SameC):=⟨_,rfl⟩
 have v8:T⊆GoodT∪(B1∪(B2∪(B3∪(B4∪B5)))):=by
  intro t ht;have mw:=az.mp ht;obtain ⟨⟨hp1,hp2,hp3⟩,h12,h23,-⟩:=mw;rw[hGoodT,hB1,hB2,hB3,hB4,hB5];simp only[Finset.mem_union,mem_filter,mem_product,hBadPts,hSameC]
  by_cases g1:good (cell t.1)
  · by_cases g2:good (cell t.2.1)
    · by_cases g3:good (cell t.2.2)
      · by_cases c12:cell t.1/r < cell t.2.1/r
        · by_cases c23:cell t.2.1/r < cell t.2.2/r
          · exact Or.inl ⟨ht,g1,g2,g3,c12,c23⟩
          · have:=qw _ _ h23
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ht,⟨hp2,hp3⟩,by omega⟩))))
        · have:=qw _ _ h12
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ht,⟨hp1,hp2⟩,by omega⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ht,hp1,hp3,g3⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨ht,hp1,hp2,g2⟩))
  · exact Or.inr (Or.inl ⟨ht,⟨hp1,g1⟩,hp2⟩)
 have v9:T.card<=GoodT.card+(B1.card+(B2.card+(B3.card+(B4.card+B5.card)))):=by
  refine(Z2 v8).trans ?_;refine(Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _);refine(Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _);refine(Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _);exact(Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
 have va:=hP.1
 have e1:B1.card<=K*(BadPts.card*N):=by rw[hB1,hK,hNd,<-card_product];exact aM va x _
 have e2:B2.card<=K*(N*BadPts.card):=by rw[hB2,hK,hNd,<-card_product];exact aM va x _
 have e3:B3.card<=K*(N*BadPts.card):=by rw[hB3,hK,hNd,<-card_product];exact cC va x _
 have e4:B4.card<=K*SameC.card:=by rw[hB4,hK];exact aM va x _
 have e5:B5.card<=K*SameC.card:=by rw[hB5,hK];exact cB va x _
 have vb:(N:Z) ^ 2/(32*M)<=GoodT.card:=by
  have vc:(T.card:Z)<=GoodT.card+(B1.card+(B2.card+(B3.card+(B4.card +
    B5.card)))):=by exact_mod_cast v9
  have vd:(B1.card:Z)<=K*(BadPts.card*N):=by exact_mod_cast e1
  have ve:(B2.card:Z)<=K*(N*BadPts.card):=by exact_mod_cast e2
  have vf:(B3.card:Z)<=K*(N*BadPts.card):=by exact_mod_cast e3
  have vg:(B4.card:Z)<=K*SameC.card:=by exact_mod_cast e4
  have vh:(B5.card:Z)<=K*SameC.card:=by exact_mod_cast e5
  have hN₀:(m₀:Z)<=N:=hm0m.trans v3
  have f1:(K:Z)*(BadPts.card*N)<=N ^ 2/(192*M):=by
   have:(K:Z)*(BadPts.card*N)<=K*(2*δ*N*N):=
    Z8 (Z9 v5 v1.le) (by positivity)
   have hδ':δ*(384*K*M)<=1:=by exact_mod_cast hδ
   rw[le_div_iff₀ (by linarith)]
   nlinarith [Z9 hδ' (sq_nonneg (N:Z))]
  have f2:(K:Z)*SameC.card<=N ^ 2/(128*M):=by
   have h1:(SameC.card:Z)<=2*N ^ 2/m₀:=by
    refine v6.trans ?_;rw[le_div_iff₀ hm0r]
    have:((N:Z)/m₀+1)*N*m₀=N*N+N*m₀:=by field_simp
    rw[this];nlinarith
   have h2:(K:Z)*(2*N ^ 2/m₀)<=N ^ 2/(128*M):=by
    rw[mul_div_assoc',div_le_div_iff₀ hm0r (by linarith)]
    nlinarith [Z8 hm₀big (sq_nonneg (N:Z))]
   exact(Z8 h1 (by positivity)).trans h2
  have:(N:Z) ^ 2/(16*M)=N ^ 2/(32*M)+3*(N ^ 2/(192*M))+
    2*(N ^ 2/(128*M))+N ^ 2/(64*M)-N ^ 2/(64*M)-N ^ 2/(64*M)+
    N ^ 2/(64*M):=by field_simp;ring
  have mv:0<=(N:Z) ^ 2/(64*M):=div_nonneg (sq_nonneg _) (by linarith)
  nlinarith
 have vi:∀ t∈GoodT,(cell t.1,cell t.2.1,cell t.2.2)∈
   Finset.range m×ˢ Finset.range m×ˢ Finset.range m:= by
  intro t ht;rw[hGoodT] at ht;obtain ⟨⟨hp1,hp2,hp3⟩,-⟩:=az.mp (Z3 ht).1;simp only[mem_product,Finset.mem_range];exact ⟨qu _ hp1,qu _ hp2,qu _ hp3⟩
 have vj:((Finset.range m×ˢ Finset.range m×ˢ Finset.range m).card:Z)=(m:Z) ^ 3:=by simp only[card_product,card_range];push_cast;ring
 obtain ⟨y,-,hy⟩:=Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to vi
  ⟨(0,0,0),by simp[qr]⟩ (b:=(N:Z) ^ 2/(32*M*(m:Z) ^ 3)) (by
   rw[nsmul_eq_mul,vj];refine le_trans (le_of_eq ?_) vb;field_simp)
 have mv:0 < (N:Z) ^ 2/(32*M*(m:Z) ^ 3):=
  div_pos (by positivity) (mul_pos (by linarith) (by positivity))
 obtain ⟨t₀,ht₀⟩:(GoodT.filter (fun t=>(cell t.1,cell t.2.1,cell t.2.2)=y)).Nonempty:= by
  rw[<-Finset.card_pos];exact_mod_cast mv.trans_le hy
 obtain ⟨ht0G,hy₀⟩:=Z3 ht₀;rw[hGoodT] at ht0G;obtain ⟨ht0T,g1,g2,g3,c12,c23⟩:=Z3 ht0G;obtain ⟨⟨hq1,hq2,hq3⟩,-⟩:=az.mp ht0T;rw[<-hy₀] at hy
 refine ⟨cell t₀.1,cell t₀.2.1,cell t₀.2.2,qu _ hq1,qu _ hq2,qu _ hq3,
  g1,g2,g3,c12,c23,hy.trans (Nat.cast_le.mpr (Z2 ?_))⟩
 intro t ht;obtain ⟨htG,hty⟩:=Z3 ht;rw[hGoodT] at htG;have vk:=(Z3 htG).1;simp only[Prod.mk.injEq] at hty;obtain ⟨ha,hb,hc⟩:=hty;obtain ⟨⟨hp1,hp2,hp3⟩,-,-,wx⟩:=az.mp vk;obtain ⟨-,-,-,qd,qe,qg⟩:=bh vk;simp only[ae,mem_filter,mem_product,qx];exact ⟨⟨⟨hp1,ha⟩,⟨hp2,hb⟩,⟨hp3,hc⟩⟩,qd,qe,qg,wx⟩
end AtomlessBlock
end BLBC
end
section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace BLBC
open scoped Classical
namespace AtomlessBlock
theorem eT {ι:Type*} {L:Filter ι} {f:ι->Pt->Z} {B:ι->Z1 Pt}
  {hB:∀ i,(B i).Nonempty} {e:PM Z}
  (w6:Tendsto (fun i=>ac (f i) (B i) (hB i)) L (𝓝 e))
  {y lo hi:ι->Z} {σ:Z} (hlo:Tendsto lo L (𝓝 σ)) (hhi:Tendsto hi L (𝓝 σ))
  (h1:∀ᶠ i in L,lo i*(B i).card<=aa (f i) (B i) (Iic (y i)))
  (h2:∀ᶠ i in L,(aa (f i) (B i) (Iio (y i)):Z)<=hi i*(B i).card)
  {z:Z} (ko:((e:Measure Z) (Iio z)).toReal < σ)
  (wk:σ < ((e:Measure Z) (Iic z)).toReal) :
  Tendsto y L (𝓝 z):= by
 rw[tendsto_order];constructor
 · intro a ha
   have mx:((e:Measure Z) (Iic a)).toReal<=((e:Measure Z) (Iio z)).toReal:=
    toReal_mono (Z7 _ _) (Zb (Iic_subset_Iio.mpr ha))
   obtain ⟨c,hρ1,hρ2⟩:=exists_between (mx.trans_lt ko);have e1:=af w6 isClosed_Iic hρ1;have e2:=hlo.eventually (lt_mem_nhds hρ2)
   filter_upwards [e1,e2,h1] with i xs xu xv
   by_contra hya
   push Not at hya
   have vl:(aa (f i) (B i) (Iic (y i)):Z)<=aa (f i) (B i) (Iic a):=by exact_mod_cast bI _ _ (Iic_subset_Iic.mpr hya)
   have hc:(0:Z) < (B i).card:=by exact_mod_cast (hB i).card_pos
   nlinarith
 · intro b hb
   have mx:((e:Measure Z) (Iic z)).toReal<=((e:Measure Z) (Iio b)).toReal:=
    toReal_mono (Z7 _ _) (Zb (Iic_subset_Iio.mpr hb))
   obtain ⟨c,hρ1,hρ2⟩:=exists_between (wk.trans_le mx);have e1:=ad w6 isOpen_Iio hρ2;have e2:=hhi.eventually (gt_mem_nhds hρ1)
   filter_upwards [e1,e2,h2] with i xs xu xv
   by_contra hyb
   push Not at hyb
   have vl:(aa (f i) (B i) (Iio b):Z)<=aa (f i) (B i) (Iio (y i)):=by exact_mod_cast bI _ _ (Iio_subset_Iio hyb)
   have hc:(0:Z) < (B i).card:=by exact_mod_cast (hB i).card_pos
   nlinarith
theorem eB {a:PM Z} (hpa:av (a:Measure Z)) :
  (a:Measure Z) {z | 0 < (a:Measure Z) {z}}=1:= by
 have hA:{z:Z | 0 < (a:Measure Z) {z}}.Countable:=by
  have:=Measure.countable_meas_level_set_pos (μ:=(a:Measure Z)) (g:=id) measurable_id
  simpa using this
 have hc:{z:Z | 0 < (a:Measure Z) {z}}ᶜ={z | (a:Measure Z) {z}=0}:=by
  ext z;simp only[mem_compl_iff,Zc,not_lt,nonpos_iff_eq_zero]
 have h0:(a:Measure Z) {z:Z | 0 < (a:Measure Z) {z}}ᶜ=0:=by
  rw[hc];unfold av o at hpa;exact Measure.restrict_eq_zero.mp hpa
 have:=measure_add_measure_compl (μ:=(a:Measure Z)) hA.measurableSet;rw[h0,add_zero,measure_univ] at this;exact this
theorem eh {a:PM Z} (hpa:av (a:Measure Z))
  {u v:Z} (huv:u<=v) :
  volume (Ioo u v \ ⋃ z∈{z:Z | 0 < (a:Measure Z) {z}},
   Ioo (u+(v-u)*((a:Measure Z) (Iio z)).toReal)
    (u+(v-u)*((a:Measure Z) (Iic z)).toReal))=0:= by
 obtain ⟨μ,hμ⟩:∃ μ,μ=(a:Measure Z):=⟨_,rfl⟩
 have vn:IsProbabilityMeasure μ:=by rw[hμ];infer_instance
 rw[<-hμ];obtain ⟨A,hAd⟩:∃ A,A={z:Z | 0 < μ {z}}:=⟨_,rfl⟩;rw[<-hAd]
 have hA:A.Countable:=by
  have:=Measure.countable_meas_level_set_pos (μ:=μ) (g:=id) measurable_id;rw[hAd];simpa using this
 obtain ⟨J,hJ⟩:∃ J:Z->Set Z,J=fun z=>Ioo (u+(v-u)*(μ (Iio z)).toReal)
   (u+(v-u)*(μ (Iic z)).toReal):=⟨_,rfl⟩
 have vo:∀ z,Ioo (u+(v-u)*(μ (Iio z)).toReal) (u+(v-u)*(μ (Iic z)).toReal) =
   J z:=fun z=>by rw[hJ]
 simp_rw [vo]
 have m6:A.PairwiseDisjoint J:=by
  have key:∀ z z',z < z'->Disjoint (J z) (J z'):=by
   intro z z' h
   have:(μ (Iic z)).toReal<=(μ (Iio z')).toReal:=
    toReal_mono (Z7 _ _) (Zb (Iic_subset_Iio.mpr h))
   have hm:(v-u)*(μ (Iic z)).toReal<=(v-u)*(μ (Iio z')).toReal:=
    Z8 this (by linarith)
   rw[hJ]
   exact Set.disjoint_left.mpr (fun s hs hs'=>by
    simp only[mem_Ioo] at hs hs';linarith [hs.2,hs'.1])
  intro z _ z' _ hzz';rcases lt_or_gt_of_ne hzz' with h | h
  · exact key z z' h
  · exact(key z' z h).symm
 have vp:∀ z,volume (J z)=ENNReal.ofReal (v-u)*μ {z}:=by
  intro z;rw[hJ];simp only[Real.volume_Ioo]
  have vq:μ (Iic z)=μ (Iio z)+μ {z}:=by
   rw[<-Iio_union_right,measure_union (Set.disjoint_left.mpr (fun s hs hs'=>by
    simp only[mem_Iio] at hs;simp only[mem_singleton_iff] at hs';rw[hs'] at hs;
    exact lt_irrefl _ hs)) (Zd z)]
  have h':(μ (Iic z)).toReal=(μ (Iio z)).toReal+(μ {z}).toReal:=by rw[vq,toReal_add (Z7 _ _) (Z7 _ _)]
  rw[show u+(v-u)*(μ (Iic z)).toReal-(u+(v-u)*(μ (Iio z)).toReal) =
   (v-u)*(μ {z}).toReal by rw[h'];ring]
  rw[ENNReal.ofReal_mul (by linarith),ofReal_toReal (Z7 _ _)]
 have vr:volume (⋃ z∈A,J z)=ENNReal.ofReal (v-u):=by
  rw[measure_biUnion hA m6 (fun z _=>by rw[hJ];exact measurableSet_Ioo)]
  simp_rw [vp]
  rw[ENNReal.tsum_mul_left]
  have vs:∑' z:A,μ {(z:Z)}=1:=by
   rw[<-measure_biUnion hA (fun z _ z' _ h=>Set.disjoint_singleton.mpr h)
    (fun _ _=>Zd _)]
   rw[Set.biUnion_of_singleton,hAd,hμ];exact eB hpa
  rw[vs,mul_one]
 have kk:(⋃ z∈A,J z)⊆Ioo u v:=by
  intro s hs;simp only[mem_iUnion] at hs;obtain ⟨z,-,hs⟩:=hs;rw[hJ] at hs;simp only[mem_Ioo] at hs ⊢;have h1:0<=(μ (Iio z)).toReal:=toReal_nonneg
  have h2:(μ (Iic z)).toReal<=1:=by
   have:μ (Iic z)<=1:=prob_le_one
   exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rwa[ENNReal.ofReal_one])
  constructor <;> nlinarith
 have vt:MeasurableSet (⋃ z∈A,J z):=
  MeasurableSet.biUnion hA (fun z _=>by rw[hJ];exact measurableSet_Ioo)
 rw[measure_sdiff kk vt.nullMeasurableSet (by rw[vr];exact ofReal_ne_top),
  Real.volume_Ioo,vr,tsub_self]
theorem ex {E:Set Z} {a₀ b₀ c:Z} (hc:0 < c) (my:c<=1)
  (h:∀ a b:ℚ,a₀ < a->a < b->(b:Z) < b₀->∃ u v:ℚ,a<=u/\u < v/\v<=b/\
   c*(b-a)<=v-u/\volume (E∩Ioo (u:Z) v)=0) :
  volume (E∩Ioo a₀ b₀)=0:= by
 have key:∀ k:ℕ,∀ a b:ℚ,a₀ < a->a<=b->(b:Z) < b₀->
   volume (E∩Icc (a:Z) b)<=ENNReal.ofReal ((1-c) ^ k*(b-a)):= by
  intro k
  induction k with
  | zero=>
   intro a b _ _ _;simp only[pow_zero,one_mul];exact(Zb inter_subset_right).trans (Real.volume_Icc).le
  | succ k ih=>
   intro a b ha vz hb;rcases eq_or_lt_of_le vz with qh | mu
   · subst qh
     refine le_of_eq_of_le ?_ (zero_le)
     exact Za (fun s hs=>by obtain ⟨-,h1,h2⟩:=hs;exact le_antisymm h2 h1) (measure_singleton (a:Z))
   obtain ⟨u,v,hau,huv,hvb,wl,vx⟩:=h a b ha mu hb
   have vu:(a:Z)<=u:=by exact_mod_cast hau
   have vv:(v:Z)<=b:=by exact_mod_cast hvb
   have vw:(u:Z) < v:=by exact_mod_cast huv
   have kk:E∩Icc (a:Z) b⊆(E∩Icc (a:Z) u∪E∩Ioo (u:Z) v)∪
     E∩Icc (v:Z) b:= by
    rintro s ⟨hs,h1,h2⟩
    by_cases hsu:s<=u
    · exact Or.inl (Or.inl ⟨hs,h1,hsu⟩)
    · by_cases hsv:s < v
      · exact Or.inl (Or.inr ⟨hs,lt_of_not_ge hsu,hsv⟩)
      · exact Or.inr ⟨hs,le_of_not_gt hsv,h2⟩
   have i1:=ih a u ha hau (lt_of_le_of_lt vv hb |>.trans_le' vw.le);have i2:=ih v b (lt_of_lt_of_le ha (vu.trans vw.le)) hvb hb
   have hk:(0:Z)<=(1-c) ^ k:=pow_nonneg (by linarith) k
   calc volume (E∩Icc (a:Z) b)
       <=volume (E∩Icc (a:Z) u)+volume (E∩Ioo (u:Z) v)+
           volume (E∩Icc (v:Z) b):=
         (Zb kk).trans ((measure_union_le _ _).trans
           (add_le_add (measure_union_le _ _) le_rfl))
     _<=ENNReal.ofReal ((1-c) ^ k*(u-a))+0 +
           ENNReal.ofReal ((1-c) ^ k*(b-v)):= by
         rw[vx];gcongr
     _=ENNReal.ofReal ((1-c) ^ k*(u-a)+(1-c) ^ k*(b-v)):= by
         rw[add_zero,ENNReal.ofReal_add (mul_nonneg hk (by linarith))
           (mul_nonneg hk (by linarith))]
     _<=ENNReal.ofReal ((1-c) ^ (k+1)*(b-a)):= by
         refine ENNReal.ofReal_le_ofReal ?_;rw[pow_succ];nlinarith
 have vx:∀ a b:ℚ,a₀ < a->a<=b->(b:Z) < b₀->volume (E∩Icc (a:Z) b)=0:=by
  intro a b ha vz hb
  have ht:Tendsto (fun k:ℕ=>ENNReal.ofReal ((1-c) ^ k*(b-a))) atTop
    (𝓝 (ENNReal.ofReal (0*(b-a)))):=
   ENNReal.tendsto_ofReal ((tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith)
    (by linarith)).mul_const _)
  rw[zero_mul,ENNReal.ofReal_zero] at ht;exact le_antisymm (ge_of_tendsto' ht (fun k=>key k a b ha vz hb)) (zero_le)
 have vy:E∩Ioo a₀ b₀⊆⋃ a:ℚ,⋃ b:ℚ,
   (if a₀ < a/\a<=b/\(b:Z) < b₀ then E∩Icc (a:Z) b else ∅):= by
  rintro s ⟨hs,h1,h2⟩
  obtain ⟨a,ha1,ha2⟩:=exists_rat_btwn h1;obtain ⟨b,wn,zr⟩:=exists_rat_btwn h2;simp only[mem_iUnion];refine ⟨a,b,?_⟩
  have vz:a<=b:=by exact_mod_cast (ha2.trans wn).le
  simp only[ha1,vz,zr,and_self,ite_true];exact ⟨hs,ha2.le,wn.le⟩
 refine Za vy (measure_iUnion_null (fun a=>measure_iUnion_null (fun b=>?_)))
 split_ifs with vz
 · exact vx a b vz.1 vz.2.1 vz.2.2
 · exact measure_empty
def bX (m₀ r:ℕ) (Lft Rgt:Z->Z->Z->Prop) (a:ℕ):Prop:=
 ∀ i∈Finset.Ico 1 m₀,
  (a/r < i->Lft ((i:Z)/m₀) ((a:Z)/((m₀*r:ℕ):Z))
   (((a:Z)+1)/((m₀*r:ℕ):Z)))/\
  (i<=a/r->Rgt ((i:Z)/m₀) ((a:Z)/((m₀*r:ℕ):Z))
   (((a:Z)+1)/((m₀*r:ℕ):Z)))
noncomputable def eP (m₀ r:ℕ) (Lft Rgt:Z->Z->Z->Prop):Set Z:=
 ⋃ a∈(Finset.range (m₀*r)).filter (fun a=>¬ bX m₀ r Lft Rgt a),
  Ico ((a:Z)/((m₀*r:ℕ):Z)) (((a:Z)+1)/((m₀*r:ℕ):Z))
theorem dJ {p m:Z} (hm:0 < m) {a:ℕ} (hp:0<=p) :
  p∈Ico ((a:Z)/m) (((a:Z)+1)/m)↔a=⌊p*m⌋₊:= by
 rw[mem_Ico,div_le_iff₀ hm,lt_div_iff₀ hm,eq_comm,Nat.floor_eq_iff (by positivity)]
theorem iz (m₀ r:ℕ) (hm:0 < m₀*r) (Lft Rgt:Z->Z->Z->Prop) :
  volume (eP m₀ r Lft Rgt)=ENNReal.ofReal
   ((((Finset.range (m₀*r)).filter (fun a=>¬ bX m₀ r Lft Rgt a)).card:Z) /
    ((m₀*r:ℕ):Z)):= by
 have q5:(0:Z) < ((m₀*r:ℕ):Z):=by exact_mod_cast hm
 unfold eP;rw[measure_biUnion_finset]
 · simp only[Real.volume_Ico]
   have:∀ a:ℕ,((a:Z)+1)/((m₀*r:ℕ):Z)-(a:Z)/((m₀*r:ℕ):Z) =
     1/((m₀*r:ℕ):Z):=fun a=>by ring
   simp_rw [this]
   rw[sum_const,nsmul_eq_mul,<-ENNReal.ofReal_natCast,<-ENNReal.ofReal_mul
    (Z6 _),mul_one_div]
 · intro a _ b _ vz
   refine Set.disjoint_left.mpr (fun p hpa hpb=>vz ?_)
   have hp:0<=p:=le_trans (by positivity) hpa.1
   rw[dJ q5 hp] at hpa hpb;rw[hpa,hpb]
 · intro a _
   exact measurableSet_Ico
theorem dC (m₀ r:ℕ) (Lft Rgt:Z->Z->Z->Prop) :
  eP m₀ r Lft Rgt⊆Icc 0 1:= by
 intro p hp;unfold eP at hp;simp only[mem_iUnion,mem_filter,Finset.mem_range] at hp;obtain ⟨a,⟨ha,-⟩,h1,h2⟩:=hp
 have hm:0 < m₀*r:=by omega
 have q5:(0:Z) < ((m₀*r:ℕ):Z):=by exact_mod_cast hm
 have w3:(a:Z)+1<=((m₀*r:ℕ):Z):=by exact_mod_cast ha
 constructor
 · exact le_trans (by positivity) h1
 · refine(h2.trans_le ?_).le
   rw[div_le_one q5];exact w3
theorem eI {m₀:ℕ} (hm₀:0 < m₀) {Lft Rgt:Z->Z->Z->Prop}
  (hLmono:∀ t lo hi lo' hi',Lft t lo hi->lo<=lo'->hi'<=hi->Lft t lo' hi')
  (hRmono:∀ t lo hi lo' hi',Rgt t lo hi->lo<=lo'->hi'<=hi->Rgt t lo' hi')
  (hL:∀ i∈Finset.Ico 1 m₀,volume (Ioo 0 ((i:Z)/m₀) \
    {p | ∃ lo hi,lo < p/\p < hi/\Lft ((i:Z)/m₀) lo hi})=0)
  (hR:∀ i∈Finset.Ico 1 m₀,volume (Ioo ((i:Z)/m₀) 1 \
    {p | ∃ lo hi,lo < p/\p < hi/\Rgt ((i:Z)/m₀) lo hi})=0)
  {δ:Z} (hδ:0 < δ) :
  ∃ r:ℕ,0 < r/\(((Finset.range (m₀*r)).filter
   (fun a=>¬ bX m₀ r Lft Rgt a)).card:Z)<=δ*((m₀*r:ℕ):Z):= by
 have hm0':(0:Z) < m₀:=by exact_mod_cast hm₀
 obtain ⟨Z0_,hZ⟩:∃ Z0_:Set Z,Z0_={0}∪⋃ i∈Finset.Ico 1 m₀,
   ({(i:Z)/m₀}∪(Ioo 0 ((i:Z)/m₀) \
    {p | ∃ lo hi,lo < p/\p < hi/\Lft ((i:Z)/m₀) lo hi})∪
   (Ioo ((i:Z)/m₀) 1 \ {p | ∃ lo hi,lo < p/\p < hi/\Rgt ((i:Z)/m₀) lo hi})):=
  ⟨_,rfl⟩
 have w4:volume Z0_=0:=by
  rw[hZ];refine measure_union_null (measure_singleton 0) ?_;refine(measure_biUnion_null_iff (Finset.countable_toSet _)).mpr (fun i hi=>?_);refine measure_union_null (measure_union_null (measure_singleton _) (hL i hi)) (hR i hi)
 have w5:∀ᵐ p ∂volume,p∉Z0_:=measure_eq_zero_iff_ae_notMem.mp w4
 have w6:Tendsto (fun r=>volume (eP m₀ r Lft Rgt)) atTop (𝓝 (volume (∅:Set Z))):=by
  refine tendsto_measure_of_ae_tendsto_indicator atTop MeasurableSet.empty
   (fun r=>?_) measurableSet_Icc (by rw[Real.volume_Icc];exact ofReal_ne_top)
   (Eventually.of_forall (fun r=>dC m₀ r Lft Rgt)) ?_
  · unfold eP
    exact Finset.measurableSet_biUnion _ (fun _ _=>measurableSet_Ico)
  filter_upwards [w5] with p hp
  simp only[mem_empty_iff_false,iff_false]
  by_cases hp01:p∈Ico (0:Z) 1
  swap
  · exact Eventually.of_forall (fun r h=>hp01 ⟨(dC m₀ r Lft Rgt h).1,
     lt_of_le_of_ne (dC m₀ r Lft Rgt h).2 (fun h1=>by
      unfold eP at h;simp only[mem_iUnion,mem_filter,Finset.mem_range] at h;obtain ⟨a,⟨ha,-⟩,-,h2⟩:=h
      have hm:0 < m₀*r:=by omega
      have q5:(0:Z) < ((m₀*r:ℕ):Z):=by exact_mod_cast hm
      have w3:(a:Z)+1<=((m₀*r:ℕ):Z):=by exact_mod_cast ha
      rw[h1,lt_div_iff₀ q5] at h2;linarith)⟩)
  have w7:p≠0:=fun h=>hp (by rw[hZ];exact Or.inl h)
  have w8:∀ i∈Finset.Ico 1 m₀,p≠(i:Z)/m₀/\
    (p∈Ioo 0 ((i:Z)/m₀)->∃ lo hi,lo < p/\p < hi/\Lft ((i:Z)/m₀) lo hi)/\
    (p∈Ioo ((i:Z)/m₀) 1->∃ lo hi,lo < p/\p < hi/\Rgt ((i:Z)/m₀) lo hi):= by
   intro i hi
   have hn:p∉({(i:Z)/m₀}∪(Ioo 0 ((i:Z)/m₀) \
    {p | ∃ lo hi,lo < p/\p < hi/\Lft ((i:Z)/m₀) lo hi})∪
     (Ioo ((i:Z)/m₀) 1 \ {p | ∃ lo hi,lo < p/\p < hi/\
      Rgt ((i:Z)/m₀) lo hi})):=fun h=>hp (by
    rw[hZ];exact Or.inr (mem_biUnion (x:=i) hi h))
   refine ⟨fun h=>hn (Or.inl (Or.inl (mem_singleton_iff.mpr h))),fun h=>?_,fun h=>?_⟩
   · by_contra hc;exact hn (Or.inl (Or.inr ⟨h,hc⟩))
   · by_contra hc;exact hn (Or.inr ⟨h,hc⟩)
  have mv:0 < p:=lt_of_le_of_ne hp01.1 (Ne.symm w7)
  have w9:∀ i∈Finset.Ico 1 m₀,∀ᶠ r:ℕ in atTop,
    (p < (i:Z)/m₀->Lft ((i:Z)/m₀) ((⌊p*((m₀*r:ℕ):Z)⌋₊:Z) /
     ((m₀*r:ℕ):Z)) (((⌊p*((m₀*r:ℕ):Z)⌋₊:Z)+1)/((m₀*r:ℕ):Z)))/\
    ((i:Z)/m₀ < p->Rgt ((i:Z)/m₀) ((⌊p*((m₀*r:ℕ):Z)⌋₊:Z) /
     ((m₀*r:ℕ):Z)) (((⌊p*((m₀*r:ℕ):Z)⌋₊:Z)+1)/((m₀*r:ℕ):Z))):= by
   intro i hi;obtain ⟨-,hLi,hRi⟩:=w8 i hi
   have wa:∀ b>0,∀ᶠ r:ℕ in atTop,p-b < (⌊p*((m₀*r:ℕ):Z)⌋₊:Z) /
     ((m₀*r:ℕ):Z)/\(((⌊p*((m₀*r:ℕ):Z)⌋₊:Z)+1)/((m₀*r:ℕ):Z)) <
      p+b:= by
    intro b hρ;obtain ⟨R,hR⟩:=exists_nat_gt (1/(b*m₀))
    filter_upwards [eventually_gt_atTop R] with r hr
    have q1:(R:Z) < r:=by exact_mod_cast hr
    have q5:(0:Z) < ((m₀*r:ℕ):Z):=by
     have:0 < m₀*r:=Nat.mul_pos hm₀ (by omega)
     exact_mod_cast this
    have mq:1/((m₀*r:ℕ):Z) < b:=by
     rw[div_lt_iff₀ q5];push_cast
     rw[div_lt_iff₀ (by positivity)] at hR
     nlinarith
    have f1:=Nat.floor_le (by positivity:0<=p*((m₀*r:ℕ):Z))
    have f2:=Nat.lt_floor_add_one (p*((m₀*r:ℕ):Z));constructor
    · rw[lt_div_iff₀ q5]
      have:1 < b*((m₀*r:ℕ):Z):=by rw[div_lt_iff₀ q5] at mq;linarith
      nlinarith
    · rw[div_lt_iff₀ q5]
      have:1 < b*((m₀*r:ℕ):Z):=by rw[div_lt_iff₀ q5] at mq;linarith
      nlinarith
   rcases lt_or_gt_of_ne (w8 i hi).1 with mu | hgt
   · obtain ⟨lo,hi',hlo,hhi,hL'⟩:=hLi ⟨mv,mu⟩
     filter_upwards [wa (min (p-lo) (hi'-p)) (lt_min (by linarith) (by linarith))]
      with r hr
     refine ⟨fun _=>hLmono _ _ _ _ _ hL' ?_ ?_,fun h=>absurd h (not_lt.mpr mu.le)⟩
     · linarith [hr.1,min_le_left (p-lo) (hi'-p)]
     · linarith [hr.2,min_le_right (p-lo) (hi'-p)]
   · obtain ⟨lo,hi',hlo,hhi,hR'⟩:=hRi ⟨hgt,hp01.2⟩
     filter_upwards [wa (min (p-lo) (hi'-p)) (lt_min (by linarith) (by linarith))]
      with r hr
     refine ⟨fun h=>absurd h (not_lt.mpr hgt.le),fun _=>hRmono _ _ _ _ _ hR' ?_ ?_⟩
     · linarith [hr.1,min_le_left (p-lo) (hi'-p)]
     · linarith [hr.2,min_le_right (p-lo) (hi'-p)]
  filter_upwards [(Filter.eventually_all_finset _).mpr w9,eventually_gt_atTop 0]
   with r hr mt hpbad
  unfold eP at hpbad;simp only[mem_iUnion,mem_filter,Finset.mem_range] at hpbad;obtain ⟨a,⟨-,ya⟩,hpa⟩:=hpbad;have hm:0 < m₀*r:=Nat.mul_pos hm₀ mt
  have q5:(0:Z) < ((m₀*r:ℕ):Z):=by exact_mod_cast hm
  have ha:a=⌊p*((m₀*r:ℕ):Z)⌋₊:=(dJ q5 mv.le).mp hpa
  have wb:a/r=⌊p*m₀⌋₊:=by
   rw[ha,<-Nat.floor_div_natCast];congr 1;push_cast;field_simp
  apply ya
  intro i hi;obtain ⟨h1,h2⟩:=hr i hi;rw[<-ha] at h1 h2;constructor
  · intro hai
    rw[wb,Nat.floor_lt (by positivity)] at hai
    exact h1 (by rwa[lt_div_iff₀ hm0'])
  · intro hai
    rw[wb,Nat.le_floor_iff (by positivity)] at hai
    have k5:=(w8 i hi).1;refine h2 (lt_of_le_of_ne ?_ (Ne.symm k5))
    rwa[div_le_iff₀ hm0']
 rw[measure_empty] at w6;have wc:=(ENNReal.tendsto_nhds_zero.mp w6) (ENNReal.ofReal δ) (ofReal_pos.mpr hδ);obtain ⟨r,hr,mt⟩:=(wc.and (eventually_gt_atTop 0)).exists;have hm:0 < m₀*r:=Nat.mul_pos hm₀ mt
 have q5:(0:Z) < ((m₀*r:ℕ):Z):=by exact_mod_cast hm
 refine ⟨r,mt,?_⟩;rw[iz m₀ r hm,ENNReal.ofReal_le_ofReal_iff hδ.le,div_le_iff₀ q5] at hr;exact hr
theorem jo {ι:Type*} [Countable ι] (F:ℕ->ι->Z) (hF:∀ n w,F n w∈Icc (0:Z) 1) :
  ∃ c:ℕ->ℕ,StrictMono c/\∃ L:ι->Z,
   ∀ w,Tendsto (fun n=>F (c n) w) atTop (𝓝 (L w)):= by
 obtain ⟨L,-,c,hψ,w6⟩:=(isCompact_univ_pi (fun _:ι=>
  isCompact_Icc (a:=(0:Z)) (b:=1))).tendsto_subseq (x:=F)
  (fun n=>by simp only[Set.mem_pi,mem_univ,forall_const];exact hF n)
 exact ⟨c,hψ,L,fun w=>(tendsto_pi_nhds.mp w6) w⟩
theorem a9 {N:ℕ->ℕ} (hN:Tendsto N atTop atTop) :
  Tendsto (fun n=>1/(N n:Z)) atTop (𝓝 0):=
 tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hN)
theorem e7 {N j₀ j₁:ℕ->ℕ} (hN:Tendsto N atTop atTop) {a b c:Z}
  (ha:0<=a) (vz:a < b) (hc:0 < c)
  (hw:∀ᶠ n in atTop,⌈a*N n⌉₊<=j₀ n/\j₀ n<=j₁ n/\j₁ n<=⌈b*N n⌉₊/\
   c*((⌈b*N n⌉₊:Z)+1 - ⌈a*N n⌉₊)<=(j₁ n:Z)+1-j₀ n) :
  ∃ u v:ℚ,a<=u/\u < v/\(v:Z)<=b/\c/2*(b-a)<=v-u/\
   ∃ e:ℕ->ℕ,StrictMono e/\∀ᶠ n in atTop,
    j₀ (e n)<=⌈(u:Z)*N (e n)⌉₊/\⌈(v:Z)*N (e n)⌉₊<=j₁ (e n):= by
 have wd:∀ᶠ n in atTop,(⌈a*N n⌉₊<=j₀ n/\j₀ n<=j₁ n/\j₁ n<=⌈b*N n⌉₊/\
   c*((⌈b*N n⌉₊:Z)+1 - ⌈a*N n⌉₊)<=(j₁ n:Z)+1-j₀ n)/\1<=N n:=
  hw.and (hN.eventually_ge_atTop 1)
 obtain ⟨z,-,e,hθ,w6⟩:=(isCompact_Icc (a:=(0:Z)) (b:=b+1)).prod
  (isCompact_Icc (a:=(0:Z)) (b:=b+1)) |>.tendsto_subseq'
  (x:=fun n=>((j₀ n:Z)/N n,(j₁ n:Z)/N n)) (by
   refine Eventually.frequently ?_
   filter_upwards [wd] with n ⟨⟨_,kn,h1b,_⟩,hN1⟩
   have v1:(1:Z)<=N n:=by exact_mod_cast hN1
   have hj:(j₁ n:Z)<=⌈b*N n⌉₊:=by exact_mod_cast h1b
   have we:(j₀ n:Z)<=j₁ n:=by exact_mod_cast kn
   have wf:0<=b:=by linarith
   have wg:=Nat.ceil_lt_add_one (by positivity:(0:Z)<=b*N n)
   have h1:(j₁ n:Z)/N n<=b+1:=by rw[div_le_iff₀ (by linarith)];nlinarith
   have h0:(j₀ n:Z)/N n<=b+1:=
    (div_le_div_of_nonneg_right we (by linarith)).trans h1
   exact ⟨⟨by positivity,h0⟩,⟨by positivity,h1⟩⟩)
 obtain ⟨r₁,r₂⟩:=z
 have ko:Tendsto (fun n=>(j₀ (e n):Z)/N (e n)) atTop (𝓝 r₁):=
  ((continuous_fst.tendsto _).comp w6)
 have wk:Tendsto (fun n=>(j₁ (e n):Z)/N (e n)) atTop (𝓝 r₂):=
  ((continuous_snd.tendsto _).comp w6)
 have hNθ:Tendsto (fun n=>N (e n)) atTop atTop:=hN.comp hθ.tendsto_atTop;have mq:=a9 hNθ;have hwθ:=hθ.tendsto_atTop.eventually wd
 have hr1:a<=r₁:=by
  refine ge_of_tendsto ko ?_
  filter_upwards [hwθ] with n ⟨⟨h0,_⟩,hN1⟩
  have v1:(0:Z) < N (e n):=by exact_mod_cast hN1
  rw[le_div_iff₀ v1]
  exact(Nat.le_ceil _).trans (by exact_mod_cast h0)
 have hr2:r₂<=b:=by
  have ht:Tendsto (fun n=>(j₁ (e n):Z)/N (e n)-1/N (e n)) atTop (𝓝 (r₂-0)):=
   wk.sub mq
  rw[sub_zero] at ht;refine le_of_tendsto ht ?_
  filter_upwards [hwθ] with n ⟨⟨_,_,h1b,_⟩,hN1⟩
  have v1:(0:Z) < N (e n):=by exact_mod_cast hN1
  have hj:(j₁ (e n):Z)<=⌈b*N (e n)⌉₊:=by exact_mod_cast h1b
  have wf:0<=b:=by linarith
  have wg:=Nat.ceil_lt_add_one (by positivity:(0:Z)<=b*N (e n))
  rw[<-sub_div,div_le_iff₀ v1];linarith
 have wl:c*(b-a)<=r₂-r₁:=by
  have ht:Tendsto (fun n=>(j₁ (e n):Z)/N (e n)-(j₀ (e n):Z)/N (e n)+
    1/N (e n)) atTop (𝓝 (r₂-r₁+0)):=(wk.sub ko).add mq
  rw[add_zero] at ht;refine ge_of_tendsto ht ?_
  filter_upwards [hwθ] with n ⟨⟨_,_,_,q7⟩,hN1⟩
  have v1:(0:Z) < N (e n):=by exact_mod_cast hN1
  have e1:=Nat.le_ceil (b*N (e n))
  have e2:=Nat.ceil_lt_add_one (by positivity:(0:Z)<=a*N (e n))
  rw[<-sub_div,<-add_div,le_div_iff₀ v1];nlinarith
 have mv:0 < r₂-r₁:=lt_of_lt_of_le (mul_pos hc (by linarith)) wl
 obtain ⟨u,hu1,hu2⟩:=exists_rat_btwn (show r₁ < r₁+(r₂-r₁)/4 by linarith)
 obtain ⟨v,hv1,hv2⟩:=exists_rat_btwn (show r₂-(r₂-r₁)/4 < r₂ by linarith)
 refine ⟨u,v,by linarith,by exact_mod_cast (show (u:Z) < v by linarith),by linarith,
  by linarith,e,hθ,?_⟩
 have wm:Tendsto (fun n=>(j₁ (e n):Z)/N (e n)-1/N (e n)) atTop (𝓝 (r₂-0)):=
  wk.sub mq
 rw[sub_zero] at wm
 filter_upwards [hwθ,ko.eventually (gt_mem_nhds hu1),wm.eventually (lt_mem_nhds hv2)]
  with n ⟨_,hN1⟩ h1 h2
 have v1:(0:Z) < N (e n):=by exact_mod_cast hN1
 constructor
 · rw[div_lt_iff₀ v1] at h1
   have:(j₀ (e n):Z)<=⌈(u:Z)*N (e n)⌉₊:=h1.le.trans (Nat.le_ceil _);exact_mod_cast this
 · rw[<-sub_div,lt_div_iff₀ v1] at h2
   have wg:=Nat.ceil_lt_add_one
    (mul_nonneg (by linarith:(0:Z)<=v) v1.le:(0:Z)<=(v:Z)*N (e n))
   have:(⌈(v:Z)*N (e n)⌉₊:Z)<=j₁ (e n):=by linarith
   exact_mod_cast this
end AtomlessBlock
end BLBC
end
section
open Set
namespace BLBC
open scoped Classical Pointwise
namespace DyadicDistances
def gG (f:Pt->Z):Prop:=
 ∀ (z w:Pt) (a b:Z),a+b=1->f (a • z+b • w)=a*f z+b*f w
theorem eb (x:Pt →ᵃ[Z] Z):gG (fun z=>x z):=by
 intro z w a b vz;have:=Convex.combo_affine_apply (f:=x) (x:=z) (y:=w) vz
 simpa[smul_eq_mul] using this
theorem gC (c:Z):gG (fun _=>c):=by
 intro z w a b vz;simp only;rw[<-add_mul,vz,one_mul]
structure bP (Q:Z1 Pt) (X Y:Pt->Z):Prop where
 pos:∀ p∈Q,0 < X p
 inj:Set.InjOn X Q
 interp:∀ a∈Q,∀ r∈Q,∀ b∈Q,Sbtw Z a r b->∃ t:Z,0<=t/\t<=1/\
  X r=(1-t)*X a+t*X b/\Y r=(1-t)*Y a+t*Y b
 island:∀ I1 I2:Set Z,Convex Z I1->Convex Z I2->
  ∃ D:Set Pt,Convex Z D/\∀ p∈Q,(X p∈I1/\Y p∈I2↔p∈D)
theorem dU {α l:Pt->Z} (hα:gG α) (hl:gG l) {z w:Pt} (hz:0 < l z)
  (hw:0 < l w) {a b:Z} (ha:0<=a) (hb:0<=b) (vz:a+b=1) :
  0 < l (a • z+b • w)/\
  α (a • z+b • w)/l (a • z+b • w) =
   (a*l z/(a*l z+b*l w))*(α z/l z)+
    (b*l w/(a*l z+b*l w))*(α w/l w):= by
 have hD:0 < a*l z+b*l w:=by
  rcases ha.lt_or_eq with w3 | w3
  · have:=mul_pos w3 hz
    have:=mul_nonneg hb hw.le;linarith
  · subst w3
    have wn:b=1:=by linarith
    subst wn
    simpa using hw
 rw[hα z w a b vz,hl z w a b vz];refine ⟨hD,?_⟩;field_simp
theorem gD {Q:Z1 Pt} {α β l:Pt->Z} (hα:gG α) (hβ:gG β)
  (hl:gG l) (hlQ:∀ p∈Q,0 < l p) {X Y:Pt->Z} (hX:∀ p∈Q,X p=α p/l p)
  (hY:∀ p∈Q,Y p=β p/l p) (mv:∀ p∈Q,0 < X p) (ms:Set.InjOn X Q) :
  bP Q X Y where
 pos:=mv
 inj:=ms
 interp a ha r hr b hb h:= by
  obtain ⟨t,⟨ht0,ht1⟩,hrt⟩:=h.wbtw;rw[lineMap_apply_module] at hrt;have wo:=hlQ a ha;have wp:=hlQ b hb
  obtain ⟨hlr,hXr⟩:=dU hα hl wo wp (by linarith:(0:Z)<=1-t) ht0
   (by ring)
  obtain ⟨-,hYr⟩:=dU hβ hl wo wp (by linarith:(0:Z)<=1-t) ht0
   (by ring)
  set D:=(1-t)*l a+t*l b with hD
  have wq:0 < D:=by rw[hD,<-hl a b (1-t) t (by ring)];exact hlr
  refine ⟨t*l b/D,by positivity,?_,?_,?_⟩
  · rw[div_le_one wq];nlinarith
  · rw[hX r hr,hX a ha,hX b hb,<-hrt,hXr]
    have:(1-t)*l a/D=1-t*l b/D:= by field_simp;ring
    rw[this]
  · rw[hY r hr,hY a ha,hY b hb,<-hrt,hYr]
    have:(1-t)*l a/D=1-t*l b/D:= by field_simp;ring
    rw[this]
 island I1 I2 h₁ h₂:= by
  refine ⟨{p | 0 < l p/\α p/l p∈I1/\β p/l p∈I2},?_,?_⟩
  · intro z hz w hw a b ha hb vz
    obtain ⟨hlz,hz1,hz2⟩:=hz;obtain ⟨hlw,hw1,hw₂⟩:=hw;obtain ⟨hpos',hαc⟩:=dU hα hl hlz hlw ha hb vz;obtain ⟨-,hβc⟩:=dU hβ hl hlz hlw ha hb vz
    have hD:0 < a*l z+b*l w:=by rw[<-hl z w a b vz];exact hpos'
    have my:0<=a*l z/(a*l z+b*l w):=by positivity
    have wr:0<=b*l w/(a*l z+b*l w):=by positivity
    have ws:a*l z/(a*l z+b*l w)+b*l w/(a*l z+b*l w)=1:=by field_simp
    refine ⟨hpos',?_,?_⟩
    · rw[hαc];exact h₁ hz1 hw1 my wr ws
    · rw[hβc];exact h₂ hz2 hw₂ my wr ws
  · intro p hp
    simp only[Zc,hX p hp,hY p hp,hlQ p hp,true_and]
namespace bP
variable {Q:Z1 Pt} {X Y:Pt -> Z}
theorem island_filter (hc:bP Q X Y) {A:Z1 Pt} (hA:IsIsland Q A) {I1 I2:Set Z}
  (h₁:Convex Z I1) (h₂:Convex Z I2) (P:Pt->Prop) [DecidablePred P]
  (hP:∀ p∈Q,P p↔X p∈I1/\Y p∈I2):IsIsland Q (A.filter P):= by
 obtain ⟨D,hD,hDQ⟩:=hc.island I1 I2 h₁ h₂;have h:=hA.inter_convex hD
 have:A.filter P=A.filter (·∈D):= by
  apply filter_congr
  intro p hp;rw[hP p (hA.1 hp),hDQ p (hA.1 hp)]
 rw[this];exact h
theorem neg (hc:bP Q X Y):bP Q X (fun p=>-Y p) where
 pos:=hc.pos
 inj:=hc.inj
 interp a ha r hr b hb h:= by
  obtain ⟨t,h0,h1,hx,hy⟩:=hc.interp a ha r hr b hb h
  exact ⟨t,h0,h1,hx,by rw[hy];ring⟩
 island I1 I2 h₁ h₂:= by
  obtain ⟨D,hD,hDQ⟩:=hc.island I1 (-I2) h₁ h₂.neg;refine ⟨D,hD,fun p hp=>?_⟩;rw[<-hDQ p hp,Set.mem_neg]
theorem btw (hc:bP Q X Y) {a r b:Pt} (ha:a∈Q) (hr:r∈Q) (hb:b∈Q)
  (h:Sbtw Z a r b) (vz:X b < X a):X b < X r/\X r < X a:= by
 obtain ⟨t,h0,h1,hx,-⟩:=hc.interp a ha r hr b hb h;have wu:X r≠X a:=fun e=>h.ne_left (hc.inj hr ha e);have wv:X r≠X b:=fun e=>h.ne_right (hc.inj hr hb e)
 have e1:X r-X b=(1-t)*(X a-X b):=by rw[hx];ring
 have e2:X a-X r=t*(X a-X b):=by rw[hx];ring
 have i1:0<=(1-t)*(X a-X b):=mul_nonneg (by linarith) (by linarith)
 have i2:0<=t*(X a-X b):=mul_nonneg h0 (by linarith)
 constructor
 · exact lt_of_le_of_ne (by linarith) (fun e=>wv e.symm)
 · exact lt_of_le_of_ne (by linarith) wu
theorem interp_le (hc:bP Q X Y) {a r b:Pt} (ha:a∈Q) (hr:r∈Q) (hb:b∈Q)
  (h:Sbtw Z a r b):|Y r-Y b| * X a<=X r * |Y a-Y b|:= by
 obtain ⟨t,h0,h1,hx,hy⟩:=hc.interp a ha r hr b hb h
 have e:Y r-Y b=(1-t)*(Y a-Y b):=by rw[hy];ring
 rw[e,abs_mul,abs_of_nonneg (by linarith:(0:Z)<=1-t)]
 have ww:=hc.pos b hb
 have:(1-t)*X a<=X r:=by rw[hx];nlinarith
 calc (1-t)*|Y a-Y b| * X a=((1-t)*X a)*|Y a-Y b|:=by ring
   _<=X r * |Y a-Y b|:=Z9 this (abs_nonneg _)
end bP
noncomputable def bB (Q:Z1 Pt) (a b:Pt):Z1 Pt:=
 Q.filter (fun r=>r≠a/\r≠b/\r∈line[Z,a,b])
theorem aW {k:ℕ} {Q:Z1 Pt} (hQ:NoKCollinear k Q) {a b:Pt} (ha:a∈Q)
  (hb:b∈Q):(bB Q a b).card<=k-3:= by
 by_cases vz:a=b
 · subst vz
   have:bB Q a a=∅:= by
    rw[bB,filter_eq_empty_iff];intro r _ hr;have h3:=hr.2.2;rw[Set.pair_eq_singleton] at h3;simp at h3;exact hr.1 h3
   rw[this];simp
 · exact dV hQ ha hb vz
theorem fk {a r b:Pt} (h:Sbtw Z a r b) :
  a∈line[Z,r,b]/\b∈line[Z,a,r]/\r∈line[Z,a,b]:= by
 have wx:Collinear Z ({a,r,b}:Set Pt):=h.wbtw.collinear
 refine ⟨wx.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) h.ne_right,
  wx.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) h.left_ne,
  h.wbtw.mem_affineSpan⟩
theorem bj {Q:Z1 Pt} {a r b:Pt} (ha:a∈Q) (h:Sbtw Z a r b) :
  a∈bB Q r b:=
 Z4 ⟨ha,h.left_ne,h.left_ne_right,(fk h).1⟩
theorem bA {Q:Z1 Pt} {a r b:Pt} (hb:b∈Q) (h:Sbtw Z a r b) :
  b∈bB Q a r:=
 Z4 ⟨hb,h.left_ne_right.symm,h.ne_right.symm,(fk h).2.1⟩
theorem bk {k M:ℕ} {P:Z1 Pt} (hP:InF k M P) (hM:1<=M) {W:Z1 Pt}
  (hW:IsIsland P W) {p:Pt} (hp:p∈P) (mj:p∉W) :
  W.card<=M*((W.filter (fun q=>¬ Sees P p q)).card+1):= by
 have h1:=dX hP hW hp mj
 have h2:=Nat.lt_mul_div_succ W.card (show 0 < M by omega)
 calc W.card<=M*(W.card/M+1):=h2.le
   _<=_:=Nat.mul_le_mul_left _ (by omega)
theorem ap {α β:Type*} (A:Z1 α) (B:Z1 β) (R:α×β->Prop)
  [DecidablePred R] :
  ((A×ˢ B).filter R).card=∑ b∈B,(A.filter (fun a=>R (a,b))).card:= by
 rw[card_filter,Finset.sum_product_right];refine sum_congr rfl (fun b _=>?_);rw[card_filter]
theorem gk {A B:Z1 Pt} {S:Z1 (Pt×Pt)}
  (hS:S⊆A×ˢ B):S.card=∑ b∈B,(A.filter (fun a=>(a,b)∈S)).card:= by
 have:S=(A×ˢ B).filter (·∈S):= by ext z;simp only[mem_filter];exact ⟨fun h=>⟨hS h,h⟩,fun h=>h.2⟩
 conv_lhs=>rw[this]
 rw[ap]
theorem am {α β:Type*} [DecidableEq β] {S:Z1 β} {T:Z1 α}
  {F:α->Z1 β} {K:ℕ} (hS:S⊆T.biUnion F) (hF:∀ t∈T,(F t).card<=K) :
  S.card<=T.card*K:=
 (Z2 hS).trans (Finset.card_biUnion_le_card_mul T F K hF)
theorem dM {S:Z1 Pt} {X:Pt->Z} (hX:Set.InjOn X S) {m:ℕ}
  (hm:m<=S.card):∃ t:Z,(S.filter (fun p=>X p<=t)).card=m:= by
 obtain ⟨S',hS'S,hS'c,hS'⟩:=aK hX hm;rcases S'.eq_empty_or_nonempty with h | k5
 · subst h
   rcases S.eq_empty_or_nonempty with hS | hS
   · exact ⟨0,by simp[hS,<-hS'c]⟩
   · obtain ⟨p₀,hp0,hmin⟩:=S.exists_min_image X hS
     refine ⟨X p₀-1,?_⟩;rw[<-hS'c,Finset.card_empty,Finset.card_eq_zero,filter_eq_empty_iff];intro p hp mx;have:=hmin p hp;linarith
 · obtain ⟨a₀,ha₀,hmax⟩:=S'.exists_max_image X k5
   refine ⟨X a₀,?_⟩;rw[<-hS'c];congr 1;ext p;simp only[mem_filter];constructor
   · rintro ⟨hp,mx⟩
     by_contra hpS
     have:=hS' a₀ ha₀ p (Finset.mem_sdiff.mpr ⟨hp,hpS⟩);linarith
   · intro hp
     exact ⟨hS'S hp,hmax p hp⟩
theorem jc {A:Z1 Pt} {X:Pt->Z} (hX:Set.InjOn X A) (t:Z) (r:ℕ) :
  (A.filter (fun a=>t < X a/\
   (A.filter (fun a'=>t < X a'/\X a' < X a)).card < r)).card<=r:= by
 set T:=A.filter (fun a=>t < X a/\
   (A.filter (fun a'=>t < X a'/\X a' < X a)).card < r) with hT
 by_contra mu
 push Not at mu
 have k5:T.Nonempty:=by rw[<-Finset.card_pos];omega
 obtain ⟨a₀,ha₀,hmax⟩:=T.exists_max_image X k5;have ha₀':=Z3 ha₀
 have kk:T.erase a₀⊆A.filter (fun a'=>t < X a'/\X a' < X a₀):=by
  intro a ha;obtain ⟨k5,haT⟩:=Finset.mem_erase.mp ha;have wy:=Z3 haT
  exact Z4 ⟨wy.1,wy.2.1,
   lt_of_le_of_ne (hmax a haT) (fun e=>k5 (hX wy.1 ha₀'.1 e))⟩
 have:=Z2 kk;rw[Finset.card_erase_of_mem ha₀] at this;have:=ha₀'.2.2;omega
def gn (X:Pt->Z) (u v:Pt):Prop:=X u < 16*X v/\X v < 16*X u
noncomputable def au (Q:Z1 Pt) (X:Pt->Z):Z1 (Pt×Pt):=
 (Q×ˢ Q).filter (fun z=>∃ r∈Q,Sbtw Z z.1 r z.2/\gn X z.1 r)
theorem gW (Q:Z1 Pt) (X:Pt->Z):au Q X⊆Q×ˢ Q:=
 filter_subset _ _
theorem fp {P Q:Z1 Pt} {X X':Pt->Z} (hQP:Q⊆P)
  (v7:∀ u∈Q,∀ v∈Q,gn X u v->gn X' u v):au Q X⊆au P X':= by
 intro z hz;simp only[au,mem_filter,mem_product] at hz ⊢;obtain ⟨⟨h1,h2⟩,r,hr,hb,hcl'⟩:=hz;exact ⟨⟨hQP h1,hQP h2⟩,r,hQP hr,hb,v7 _ h1 _ hr hcl'⟩
theorem fq {k:ℕ} {Q:Z1 Pt} (hQ:NoKCollinear k Q) {X:Pt->Z}
  (mv:∀ p∈Q,0 < X p) {W:ℕ}
  (hW:∀ d:Z,0 < d->(Q.filter (fun p=>d<=X p/\X p<=16*d)).card<=W) :
  (au Q X).card<=Q.card*(2*W)*(k-3):= by
 set CP:=(Q×ˢ Q).filter (fun z=>gn X z.1 z.2) with hCP
 have wz:CP.card<=Q.card*(2*W):=by
  rw[hCP,ap,<-smul_eq_mul,<-sum_const];refine sum_le_sum (fun b hb=>?_);have ww:=mv b hb
  have kk:Q.filter (fun a=>gn X (a,b).1 (a,b).2)⊆
    Q.filter (fun p=>X b/16<=X p/\X p<=16*(X b/16))∪
     Q.filter (fun p=>X b<=X p/\X p<=16*X b):= by
   intro a ha;obtain ⟨haQ,h1,h2⟩:=Z3 ha;simp only[Finset.mem_union,mem_filter];rcases le_total (X a) (X b) with h | h
   · left;exact ⟨haQ,by linarith,by linarith⟩
   · right;exact ⟨haQ,h,by linarith⟩
  calc _<=_:=Z2 kk
    _<=_:=Finset.card_union_le _ _
    _<=W+W:=add_le_add (hW _ (by positivity)) (hW _ ww)
    _=2*W:=by ring
 have kk:au Q X⊆
   CP.biUnion (fun z=>(bB Q z.1 z.2).image (fun h=>(z.1,h))):= by
  intro z hz;simp only[au,mem_filter,mem_product] at hz;obtain ⟨⟨h1,h2⟩,r,hr,hb,v7⟩:=hz;simp only[Finset.mem_biUnion,Finset.mem_image];refine ⟨(z.1,r),?_,z.2,bA h2 hb,rfl⟩;simp only[hCP,mem_filter,mem_product];exact ⟨⟨h1,hr⟩,v7⟩
 calc (au Q X).card<=CP.card*(k-3):=
       am kk (fun z hz=>by
         have x1:=mem_product.mp (Z3 hz).1;exact(card_image_le).trans (aW hQ x1.1 x1.2))
   _<=Q.card*(2*W)*(k-3):=Nat.mul_le_mul_right _ wz
theorem cZ (Q:Z1 Pt) (X:Pt->Z) :
  ∑ h∈Q,(Q.filter (fun i=>(i,h)∈au Q X)).card=(au Q X).card:=
 (gk (gW Q X)).symm
end DyadicDistances
end BLBC
end
section
open Set
namespace BLBC
open scoped Classical
namespace DyadicDistances
theorem j1 {xj xm xa' xa g u v w t:Z} (hxj:0 < xj) (hja:xj < xa') (haa:xa' < xa)
  (ht0:0<=t) (ht1:t<=1) (hxm:xm=(1-t)*xa'+t*xj) (h12:12*xj<=xm)
  (hg:0 < g) (hu1:g<=|u|) (hu2:|u|<=3*g) (hv:|v| * xa<=xj*(3*g))
  (hw:w=(1-t)*u+t*v) :
  g*xm<=2 * |w| * xa'/\|w| * xa'<=4*g*xm:= by
 have x2:(0:Z)<=1-t:=by linarith
 have x3:(1-t)*|u| - t * |v|<=|w|:=by
  have:=abs_sub_abs_le_abs_sub ((1-t)*u) (-(t*v));rw[abs_neg,abs_mul,abs_mul,abs_of_nonneg x2,abs_of_nonneg ht0] at this
  have e:(1-t)*u - -(t*v)=w:=by rw[hw];ring
  rw[e] at this;exact this
 have x4:|w|<=(1-t)*|u| + t * |v|:=by
  rw[hw]
  calc |(1-t)*u+t*v|<=|(1-t)*u| + |t*v|:=abs_add_le _ _
    _=_:=by rw[abs_mul,abs_mul,abs_of_nonneg x2,abs_of_nonneg ht0]
 have x5:0 < xa':=by linarith
 have x6:0 < xm:=by linarith
 have x7:=abs_nonneg v;have x8:|v| * xa'<=|v| * xa:=Z8 haa.le x7
 have x9:(1-t)*xa'<=xm:=by rw[hxm];nlinarith
 have xb:xm-xj<=(1-t)*xa':=by rw[hxm];nlinarith
 have xc:t * |v| * xa'<=|v| * xa':=by nlinarith [mul_nonneg x7 x5.le]
 have h4:12*xj*g<=xm*g:=Z9 h12 hg.le
 have h5:xj*(3*g)*4<=g*xm:=by nlinarith
 constructor
 · have h1:((1-t)*|u| - t * |v|)*xa'<=|w| * xa':=
    Z9 x3 x5.le
   have h2:(1-t)*xa'*g<=(1-t)*xa' * |u|:=
    Z8 hu1 (mul_nonneg x2 x5.le)
   have h3:(xm-xj)*g<=(1-t)*xa'*g:=Z9 xb hg.le;have:0 < xm*g:=mul_pos x6 hg;nlinarith
 · have h1:|w| * xa'<=((1-t)*|u| + t * |v|)*xa':=
    Z9 x4 x5.le
   have h2:(1-t)*xa' * |u|<=xm*(3*g):=
    mul_le_mul x9 hu2 (abs_nonneg u) x6.le
   nlinarith
theorem gK {K M:ℕ} (hK:1<=K) (hM:1<=M) {α:Z} (hα:0 < α) :
  ∃ δ>0,∃ N₀:Z,∀ n s W:ℕ,N₀<=n->α*n<=s->(W:Z)<=δ*n->
   (∀ r:ℕ,∃ J:ℕ,s*s<=M*(s*(K*J)+n*r*K+s)/\
    J*r<=M*(J*W*K+n*W*K+J))->False:= by
 have xd:(1:Z)<=K:=by exact_mod_cast hK
 have ql:(1:Z)<=M:=by exact_mod_cast hM
 set c:Z:=(K:Z)*M with hc
 have my:1<=c:=by nlinarith
 have xe:0 < c:=by linarith
 refine ⟨min (α ^ 2/(8*c ^ 2)) (α ^ 3/(32*c ^ 3)),by positivity,
  max (4*M/α) (8*c*(M+1)/α ^ 2),?_⟩
 intro n s W hn hs hW H
 have xf:4*M<=α*n:=by
  have:=(le_max_left _ _).trans hn;rw[div_le_iff₀ hα] at this;linarith
 have xg:8*c*(M+1)<=α ^ 2*n:=by
  have:=(le_max_right _ _).trans hn
  rw[div_le_iff₀ (by positivity)] at this;linarith
 have xh:(0:Z) < n:=by
  have:(0:Z) < α*n:=by linarith
  exact pos_of_mul_pos_right this hα.le
 have hδ1:(W:Z)<=α ^ 2/(8*c ^ 2)*n:=
  hW.trans (Z9 (min_le_left _ _) xh.le)
 have hδ2:(W:Z)<=α ^ 3/(32*c ^ 3)*n:=
  hW.trans (Z9 (min_le_right _ _) xh.le)
 have xi:8*c*(c*W)<=α ^ 2*n:=by
  have:=Z8 hδ1 (by positivity:(0:Z)<=8*c ^ 2)
  rw[show 8*c ^ 2*(α ^ 2/(8*c ^ 2)*n)=α ^ 2*n by field_simp] at this
  nlinarith
 have xk:32*c ^ 3*W<=α ^ 3*n:=by
  have:=Z8 hδ2 (by positivity:(0:Z)<=32*c ^ 3)
  rw[show 32*c ^ 3*(α ^ 3/(32*c ^ 3)*n)=α ^ 3*n by field_simp] at this
  linarith
 set r:=⌊α ^ 2*n/(2*c)⌋₊ with hr
 have xl:(r:Z)*(2*c)<=α ^ 2*n:=by
  have:=Nat.floor_le (by positivity:(0:Z)<=α ^ 2*n/(2*c))
  rw[<-hr,le_div_iff₀ (by positivity)] at this;exact this
 have xn:α ^ 2*n < ((r:Z)+1)*(2*c):=by
  have:=Nat.lt_floor_add_one (α ^ 2*n/(2*c))
  rw[<-hr,div_lt_iff₀ (by positivity)] at this;exact this
 obtain ⟨J,h1,h2⟩:=H r
 have kp:(s:Z)*s<=M*(s*(K*J)+n*r*K+s):=by exact_mod_cast h1
 have xo:(J:Z)*r<=M*(J*W*K+n*W*K+J):=by exact_mod_cast h2
 have xp:(0:Z) < s:=by nlinarith
 have xq:(0:Z)<=J:=Z6 J;have xr:(0:Z)<=W:=Z6 W
 have xs:2*(c*r*n)<=(s:Z)*s:=by
  have:=Z9 xl xh.le
  have xt:(α*n)*(α*n)<=(s:Z)*s:=mul_self_le_mul_self (by positivity) hs
  nlinarith
 have xu:(s:Z)*s<=c*s*J+c*r*n+M*s:=by
  have:(M:Z)*(s*(K*J)+n*r*K+s)=c*s*J+c*r*n+M*s:= by rw[hc];ring
  linarith
 have xv:(s:Z)<=2*(c*J+M):=by
  have:(s:Z)*s<=s*(2*(c*J+M)):=by linarith
  exact le_of_mul_le_mul_left this xp
 have hJ:α*n<=4*c*J:=by linarith
 have xw:(J:Z)*r<=c*J*W+c*n*W+M*J:=by
  have:(M:Z)*(J*W*K+n*W*K+J)=c*J*W+c*n*W+M*J:= by rw[hc];ring
  linarith
 have xx:2*(J*α ^ 2*n)<=8*c ^ 2*n*W:=by
  have a1:=Z8 xn.le xq;have a2:=Z8 xi xq;have a3:=Z8 xg xq
  have a4:=Z8 xw (by positivity:(0:Z)<=8*c)
  linarith
 have xy:8*c*J*(α ^ 2*n)<=α ^ 3*n*n:=by
  have a1:=Z8 xx (by positivity:(0:Z)<=4*c)
  have a2:=Z9 xk xh.le;linarith
 have xz:8*c*J<=α*n:=by
  have mv:0 < α ^ 2*n:=by positivity
  have:8*c*J*(α ^ 2*n)<=(α*n)*(α ^ 2*n):=by linarith
  exact le_of_mul_le_mul_right this mv
 have:0<=c*J:=mul_nonneg xe.le xq
 have:0 < α*n:=by positivity
 linarith
theorem el {a b s M X Y:ℕ} (hsa:s<=a) (hsb:s<=b)
  (h:b*a<=M*(b*X+Y+b)):s*s<=M*(s*X+Y+s):= by
 have h':(b:Z)*a<=M*(b*X+Y+b):=by exact_mod_cast h
 have y3:(s:Z)<=a:=by exact_mod_cast hsa
 have y4:(s:Z)<=b:=by exact_mod_cast hsb
 suffices (s:Z)*s<=M*(s*X+Y+s) by exact_mod_cast this
 have qz:(0:Z)<=M:=Z6 M;have y5:(0:Z)<=X:=Z6 X
 have y6:(0:Z)<=M*Y:=by positivity
 have xp:(0:Z)<=s:=Z6 s
 set c:Z:=M*X+M with hc
 have e1:(M:Z)*(b*X+Y+b)=b*c+M*Y:=by rw[hc];ring
 have e2:(M:Z)*(s*X+Y+s)=s*c+M*Y:=by rw[hc];ring
 rw[e1] at h';rw[e2]
 by_cases hsc:(s:Z)<=c
 · nlinarith
 · push Not at hsc
   have h3:(s:Z)*(s-c)<=b*(s-c):=Z9 y4 (by linarith)
   have h4:(b:Z)*(s-c)<=b*(a-c):=
    Z8 (by linarith) (by linarith)
   nlinarith
theorem i4 {Q:Z1 Pt} {X Y:Pt->Z} (hc:bP Q X Y)
  {S₁ S₂:Z1 Pt} (h₁:IsIsland Q S₁) (h₂:IsIsland Q S₂) :
  ∃ A B:Z1 Pt,IsIsland Q A/\IsIsland Q B/\
   ((A⊆S₁/\B⊆S₂)\/(A⊆S₂/\B⊆S₁))/\(∀ a∈A,∀ b∈B,X b < X a)/\
   min (S₁.card/2) (S₂.card/2)<=A.card/\
   min (S₁.card/2) (S₂.card/2)<=B.card:= by
 obtain ⟨t,ht⟩:=dM (hc.inj.mono (coe_subset.mpr h₁.1))
  (Nat.div_le_self S₁.card 2)
 have hL:∀ S:Z1 Pt,IsIsland Q S->IsIsland Q (S.filter (fun p=>X p<=t)):=
  fun S hS=>hc.island_filter hS (convex_Iic t) convex_univ _ (fun p _=>by simp)
 have hU:∀ S:Z1 Pt,IsIsland Q S->IsIsland Q (S.filter (fun p=>¬ X p<=t)):=
  fun S hS=>hc.island_filter hS (convex_Ioi t) convex_univ _ (fun p _=>by simp)
 have y7:∀ S S':Z1 Pt,∀ a∈S.filter (fun p=>¬ X p<=t),
   ∀ b∈S'.filter (fun p=>X p<=t),X b < X a:= by
  intro S S' a ha b hb;have h1:=(Z3 ha).2;have h2:=(Z3 hb).2;push Not at h1;linarith
 have c₁:(S₁.filter (fun p=>X p<=t)).card+(S₁.filter (fun p=>¬ X p<=t)).card =
   S₁.card:=card_filter_add_card_filter_not _
 have c₂:(S₂.filter (fun p=>X p<=t)).card+(S₂.filter (fun p=>¬ X p<=t)).card =
   S₂.card:=card_filter_add_card_filter_not _
 by_cases hcase:(S₂.filter (fun p=>X p<=t)).card<=(S₂.filter (fun p=>¬ X p<=t)).card
 · refine ⟨S₂.filter (fun p=>¬ X p<=t),S₁.filter (fun p=>X p<=t),hU S₂ h₂,hL S₁ h₁,
    Or.inr ⟨filter_subset _ _,filter_subset _ _⟩,y7 _ _,?_,?_⟩ <;> omega
 · refine ⟨S₁.filter (fun p=>¬ X p<=t),S₂.filter (fun p=>X p<=t),hU S₁ h₁,hL S₂ h₂,
    Or.inl ⟨filter_subset _ _,filter_subset _ _⟩,y7 _ _,?_,?_⟩ <;> omega
theorem gJ {k M:ℕ} (hM:1<=M) {Q:Z1 Pt} (hQ:InF k M Q) {X Y:Pt->Z}
  (hc:bP Q X Y) {W:ℕ}
  (hW:∀ d:Z,0 < d->(Q.filter (fun p=>d<=X p/\X p<=16*d)).card<=W)
  {A B:Z1 Pt} (hA:IsIsland Q A) (hB:IsIsland Q B) {g:Z} (hg:0 < g)
  (hAB:∀ a∈A,∀ b∈B,X b < X a/\g<=|Y a-Y b|/\|Y a-Y b|<=3*g)
  (r:ℕ) :
  ∃ J:ℕ,B.card*A.card<=M*(B.card*((k-3)*J)+Q.card*r*(k-3)+B.card)/\
   J*r<=M*(J*W*(k-3)+Q.card*W*(k-3)+J):= by
 set K:=k-3 with hK
 have y8:A⊆Q:=hA.1;have y9:B⊆Q:=hB.1
 set I:Pt->Pt->Z1 Pt:=fun j a=>A.filter (fun a'=>X j < X a'/\X a' < X a)
  with hI
 rcases B.eq_empty_or_nonempty with hBe | hBne
 · exact ⟨0,by simp[hBe],by simp⟩
 set gc:Pt->ℕ:=fun b=>
  (A.filter (fun a=>¬ Sees Q b a/\∃ j∈Q,Sbtw Z a j b/\r<=(I j a).card)).card
  with hgc
 obtain ⟨b₀,hb0,hmax⟩:=B.exists_max_image gc hBne;have hb0Q:b₀∈Q:=y9 hb0
 set Jb:=Q.filter (fun j=>∃ a∈A,Sbtw Z a j b₀/\r<=(I j a).card) with hJb
 refine ⟨Jb.card,?_,?_⟩
 ·
  have ya:((A×ˢ B).filter (fun z=>¬ Sees Q z.2 z.1/\
    ¬ ∃ j∈Q,Sbtw Z z.1 j z.2/\r<=(I j z.1).card)).card<=Q.card*r*K:= by
   set T:=(A×ˢ Q).filter (fun z=>X z.2 < X z.1/\(I z.2 z.1).card < r) with hT
   have yb:T.card<=Q.card*r:=by
    rw[hT,ap,<-smul_eq_mul,<-sum_const];refine sum_le_sum (fun j _=>?_);exact jc (hc.inj.mono (coe_subset.mpr y8)) (X j) r
   have kk:(A×ˢ B).filter (fun z=>¬ Sees Q z.2 z.1/\
     ¬ ∃ j∈Q,Sbtw Z z.1 j z.2/\r<=(I j z.1).card)⊆
     T.biUnion (fun z=>(bB Q z.1 z.2).image (fun b=>(z.1,b))):= by
    intro z hz;obtain ⟨hzAB,hns,hng⟩:=Z3 hz;obtain ⟨ha,hb⟩:=mem_product.mp hzAB;have mu:=(hAB _ ha _ hb).1
    have k5:z.2≠z.1:=fun e=>by rw[e] at mu;exact lt_irrefl _ mu
    obtain ⟨j,hj,hbj⟩:=ar k5 hns;have yc:Sbtw Z z.1 j z.2:=sbtw_comm.mp hbj
    have yd:(I j z.1).card < r:=by
     by_contra h
     push Not at h;exact hng ⟨j,hj,yc,h⟩
    have ye:=(hc.btw (y8 ha) hj (y9 hb) yc mu).1;simp only[Finset.mem_biUnion,Finset.mem_image];refine ⟨(z.1,j),?_,z.2,bA (y9 hb) yc,rfl⟩;rw[hT,mem_filter,mem_product];exact ⟨⟨ha,hj⟩,(hc.btw (y8 ha) hj (y9 hb) yc mu).2,yd⟩
   calc _<=T.card*K:=am kk (fun z hz=>by
         have x1:=mem_product.mp (Z3 hz).1;exact card_image_le.trans (aW hQ.1 (y8 x1.1) x1.2))
     _<=Q.card*r*K:=Nat.mul_le_mul_right _ yb
  have hg₀:gc b₀<=Jb.card*K:=by
   have kk:A.filter (fun a=>¬ Sees Q b₀ a/\∃ j∈Q,Sbtw Z a j b₀/\r<=(I j a).card)
     ⊆Jb.biUnion (fun j=>bB Q j b₀):= by
    intro a ha;obtain ⟨haA,-,j,hj,hsb,hr⟩:=Z3 ha;simp only[Finset.mem_biUnion];exact ⟨j,Z4 ⟨hj,a,haA,hsb,hr⟩,bj (y8 haA) hsb⟩
   exact am kk (fun j hj=>aW hQ.1
    (Z3 hj).1 hb0Q)
  have yf:∀ b∈B,A.card<=M*(gc b+(A.filter (fun a=>¬ Sees Q b a/\
    ¬ ∃ j∈Q,Sbtw Z a j b/\r<=(I j a).card)).card+1):= by
   intro b hb;have yg:b∉A:=fun h=>lt_irrefl _ (hAB b h b hb).1;have h1:=bk hQ hM hA (y9 hb) yg;refine h1.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right ?_ _))
   calc (A.filter (fun q=>¬ Sees Q b q)).card
       <=((A.filter (fun a=>¬ Sees Q b a/\∃ j∈Q,Sbtw Z a j b/\r<=(I j a).card))∪
         (A.filter (fun a=>¬ Sees Q b a/\
           ¬ ∃ j∈Q,Sbtw Z a j b/\r<=(I j a).card))).card:= by
         apply Z2
         intro a ha;obtain ⟨haA,hns⟩:=Z3 ha
         by_cases hgood:∃ j∈Q,Sbtw Z a j b/\r<=(I j a).card
         · exact mem_union_left _ (Z4 ⟨haA,hns,hgood⟩)
         · exact mem_union_right _ (Z4 ⟨haA,hns,hgood⟩)
     _<=_:=Finset.card_union_le _ _
  have vr:=sum_le_sum yf
  rw[sum_const,smul_eq_mul,<-mul_sum,sum_add_distrib,
   sum_add_distrib,sum_const,smul_eq_mul,mul_one] at vr
  have yh:=ya;rw[ap] at yh
  have yi:∑ b∈B,gc b<=B.card*(K*Jb.card):=by
   calc ∑ b∈B,gc b<=∑ _b∈B,gc b₀:=sum_le_sum (fun b hb=>hmax b hb)
     _=B.card*gc b₀:=by rw[sum_const,smul_eq_mul]
     _<=B.card*(K*Jb.card):=Nat.mul_le_mul_left _ (by rw[mul_comm];exact hg₀)
  calc B.card*A.card<=M*(∑ b∈B,gc b+∑ b∈B,(A.filter (fun a=>¬ Sees Q b a/\
        ¬ ∃ j∈Q,Sbtw Z a j b/\r<=(I j a).card)).card+B.card):=vr
    _<=M*(B.card*(K*Jb.card)+Q.card*r*K+B.card):= by gcongr
 ·
  set Tr:=(A×ˢ Jb).filter (fun z=>¬ Sees Q z.2 z.1/\
   ∃ a∈A,Sbtw Z a z.2 b₀/\X z.2 < X z.1/\X z.1 < X a) with hTr
  have x3:∀ j∈Jb,r<=M*((A.filter (fun a'=>¬ Sees Q j a'/\
    ∃ a∈A,Sbtw Z a j b₀/\X j < X a'/\X a' < X a)).card+1):= by
   intro j hj;obtain ⟨yn,a,haA,hsb,hr⟩:=Z3 hj
   have yj:IsIsland Q (I j a):=
    hc.island_filter hA (convex_Ioo (X j) (X a)) convex_univ _
     (fun p _=>by simp[Set.mem_Ioo])
   have yk:j∉I j a:=fun h=>lt_irrefl _ (Z3 h).2.1;have h1:=bk hQ hM yj yn yk
   refine hr.trans (h1.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Z2 ?_) _)))
   intro a' w3;obtain ⟨ha'I,hns⟩:=Z3 w3;obtain ⟨ha'A,kp,xo⟩:=Z3 ha'I;exact Z4 ⟨ha'A,hns,a,haA,hsb,kp,xo⟩
  have yl:Tr.card=∑ j∈Jb,(A.filter (fun a'=>¬ Sees Q j a'/\
    ∃ a∈A,Sbtw Z a j b₀/\X j < X a'/\X a' < X a)).card:= by
   rw[hTr,ap]
  have ym:Jb.card*r<=M*(Tr.card+Jb.card):=by
   have:=sum_le_sum x3
   rw[sum_const,smul_eq_mul,<-mul_sum,sum_add_distrib,
    sum_const,smul_eq_mul,mul_one,<-yl] at this
   exact this
  set T₁:=(Q×ˢ Jb).filter (fun z=>X z.2 < X z.1/\X z.1 < 12*X z.2) with hT₁
  set D:Pt->Z:=fun m=>g*X m/(2 * |Y m-Y b₀|) with hD
  set T₂:=(A×ˢ Q).filter (fun z=>Y z.2≠Y b₀/\D z.2<=X z.1/\X z.1<=16*D z.2)
   with hT2
  have hT1c:T₁.card<=Jb.card*W:=by
   rw[hT₁,ap,<-smul_eq_mul,<-sum_const];refine sum_le_sum (fun j hj=>?_);have yn:=(Z3 hj).1;refine le_trans (Z2 ?_) (hW (X j) (hc.pos j yn));intro m hm;obtain ⟨hmQ,h1,h2⟩:=Z3 hm
   exact Z4 ⟨hmQ,h1.le,by linarith [hc.pos j yn]⟩
  have hT2c:T₂.card<=Q.card*W:=by
   rw[hT2,ap,<-smul_eq_mul,<-sum_const];refine sum_le_sum (fun m hm=>?_)
   by_cases hym:Y m=Y b₀
   · have:A.filter (fun a'=>Y (a',m).2≠Y b₀/\D (a',m).2<=X (a',m).1/\
       X (a',m).1<=16*D (a',m).2)=∅:= by
      rw[filter_eq_empty_iff];intro a' _ h;exact h.1 hym
     rw[this,Finset.card_empty];exact Nat.zero_le _
   · have wq:0 < D m:= by
      have:0 < |Y m-Y b₀|:=abs_pos.mpr (sub_ne_zero.mpr hym);have:=hc.pos m hm;simp only[hD];positivity
     refine le_trans (Z2 ?_) (hW (D m) wq);intro a' w3;obtain ⟨ha'A,-,h1,h2⟩:=Z3 w3;exact Z4 ⟨y8 ha'A,h1,h2⟩
  have v8:Tr⊆T₁.biUnion (fun z=>(bB Q z.1 z.2).image (fun a'=>(a',z.2)))∪
    T₂.biUnion (fun z=>(bB Q z.1 z.2).image (fun j=>(z.1,j))):= by
   intro z hz;obtain ⟨hzAJ,hns,a,haA,hsb,hja',ha'a⟩:=Z3 hz;obtain ⟨ha'A,hjJ⟩:=mem_product.mp hzAJ;have yn:z.2∈Q:=(Z3 hjJ).1;have yo:z.1∈Q:=y8 ha'A
   have k5:z.2≠z.1:=fun e=>by rw[e] at hja';exact lt_irrefl _ hja'
   obtain ⟨m,hmQ,hm⟩:=ar k5 hns;have q5:Sbtw Z z.1 m z.2:=sbtw_comm.mp hm;have yp:=hc.btw yo hmQ yn q5 hja'
   by_cases h12:X m < 12*X z.2
   · refine mem_union_left _ ?_
     simp only[Finset.mem_biUnion,Finset.mem_image];refine ⟨(m,z.2),?_,z.1,bj yo q5,rfl⟩;rw[hT₁,mem_filter,mem_product];exact ⟨⟨hmQ,hjJ⟩,yp.1,h12⟩
   · push Not at h12
     refine mem_union_right _ ?_;simp only[Finset.mem_biUnion,Finset.mem_image];refine ⟨(z.1,m),?_,z.2,bA yn q5,rfl⟩;have vz:=hAB a haA b₀ hb0;have yq:=hAB z.1 ha'A b₀ hb0;have yr:=hc.interp_le (y8 haA) yn hb0Q hsb;obtain ⟨t,ht0,ht1,hxt,hyt⟩:=hc.interp z.1 yo m hmQ z.2 yn q5
     have hv:|Y z.2-Y b₀| * X a<=X z.2*(3*g):=
      yr.trans (Z8 vz.2.2 (hc.pos _ yn).le)
     obtain ⟨k1,k2⟩:=j1 (hc.pos _ yn) hja' ha'a ht0 ht1 hxt h12 hg yq.2.1
      yq.2.2 hv (w:=Y m-Y b₀) (by rw[hyt];ring)
     have ys:=hc.pos m hmQ;have yu:=hc.pos _ yo
     have yv:0 < |Y m-Y b₀|:=by
      by_contra h
      push Not at h;have:|Y m-Y b₀|=0:=le_antisymm h (abs_nonneg _);rw[this] at k1;have:0 < g*X m:=mul_pos hg ys;linarith
     rw[hT2,mem_filter,mem_product]
     refine ⟨⟨ha'A,hmQ⟩,fun e=>by rw[e,sub_self,abs_zero] at yv;exact lt_irrefl _ yv,
      ?_,?_⟩
     · show g*X m/(2 * |Y m-Y b₀|)<=X z.1
       rw[div_le_iff₀ (by positivity)]
       linarith
     · show X z.1<=16*(g*X m/(2 * |Y m-Y b₀|))
       rw[<-mul_div_assoc,le_div_iff₀ (by positivity)]
       nlinarith
  have yw:Tr.card<=Jb.card*W*K+Q.card*W*K:=by
   calc Tr.card<=_:=Z2 v8
     _<=_:=Finset.card_union_le _ _
     _<=T₁.card*K+T₂.card*K:= by
         gcongr
         · exact am subset_rfl (fun z hz=>by
             have x1:=mem_product.mp (Z3 hz).1
             exact card_image_le.trans (aW hQ.1 x1.1
               (Z3 x1.2).1))
         · exact am subset_rfl (fun z hz=>by
             have x1:=mem_product.mp (Z3 hz).1;exact card_image_le.trans (aW hQ.1 (y8 x1.1) x1.2))
     _<=Jb.card*W*K+Q.card*W*K:=by gcongr
  calc Jb.card*r<=M*(Tr.card+Jb.card):=ym
    _<=M*(Jb.card*W*K+Q.card*W*K+Jb.card):=by gcongr
end DyadicDistances
end BLBC
end
section
open Set
namespace BLBC
open scoped Classical
namespace DyadicDistances
theorem gL {k M:ℕ} (hM:1<=M) {Q:Z1 Pt} (hQ:InF k M Q) {X Y:Pt->Z}
  (hc:bP Q X Y) {q:Pt} (hq:q∈Q) (hYq:Y q=0) (hXq:∀ i∈Q,X q<=X i)
  {d:Z} (hd:0 < d) :
  (Q.filter (fun i=>d<=Y i/\Y i<=2*d)).card<=
   M*((Q.filter (fun i=>|Y i|<=d/8)).card*(k-3)+
    (Q.filter (fun i=>(i,q)∈au Q X)).card+1):= by
 set S:=Q.filter (fun i=>d<=Y i/\Y i<=2*d) with hS
 set T:=Q.filter (fun i=>|Y i|<=d/8) with hT
 set E:=Q.filter (fun i=>(i,q)∈au Q X) with hE
 have yx:IsIsland Q S:=
  hc.island_filter (aF Q) convex_univ (convex_Icc d (2*d)) _
   (fun p _=>by simp[Set.mem_Icc])
 have yy:q∉S:=by
  intro h;have:=(Z3 h).2.1;rw[hYq] at this;linarith
 have h1:=bk hQ hM yx hq yy
 have vy:S.filter (fun i=>¬ Sees Q q i/\(i,q)∉au Q X)⊆
   T.biUnion (fun j=>bB Q j q):= by
  intro i hi;obtain ⟨hiS,hns,hnb⟩:=Z3 hi;obtain ⟨hiQ,hdi,xu⟩:=Z3 hiS
  have k5:q≠i:=by intro e;rw[<-e,hYq] at hdi;linarith
  obtain ⟨j,yn,hsb⟩:=ar k5 hns;have y4:Sbtw Z i j q:=sbtw_comm.mp hsb;have yz:X q < X i:=lt_of_le_of_ne (hXq i hiQ) (fun e=>k5 (hc.inj hq hiQ e))
  have z1:¬ gn X i j:=by
   intro v7
   apply hnb
   simp only[au,mem_filter,mem_product];exact ⟨⟨hiQ,hq⟩,j,yn,y4,v7⟩
  have ye:=hc.btw hiQ yn hq y4 yz;have z2:=hc.pos i hiQ;have z3:=hc.pos j yn
  have z4:16*X j<=X i:=by
   by_contra h
   push Not at h
   exact z1 ⟨h,by linarith⟩
  have yr:=hc.interp_le hiQ yn hq y4;rw[hYq,sub_zero,sub_zero] at yr
  have z5:|Y i|<=2*d:=by rw[abs_of_nonneg (by linarith)];exact xu
  have z6:|Y j|<=d/8:=by
   have a1:|Y j| * X i<=X j*(2*d):=
    yr.trans (Z8 z5 z3.le)
   have a2:X j*(2*d)*16<=X i*(2*d):=by nlinarith
   have a3:|Y j| * X i<=d/8*X i:=by linarith
   exact le_of_mul_le_mul_right a3 z2
  simp only[Finset.mem_biUnion];exact ⟨j,Z4 ⟨yn,z6⟩,bj hiQ y4⟩
 have q6:S.filter (fun i=>¬ Sees Q q i)⊆
   S.filter (fun i=>¬ Sees Q q i/\(i,q)∉au Q X)∪E:= by
  intro i hi;obtain ⟨hiS,hns⟩:=Z3 hi
  by_cases hb:(i,q)∈au Q X
  · exact mem_union_right _ (Z4 ⟨(Z3 hiS).1,hb⟩)
  · exact mem_union_left _ (Z4 ⟨hiS,hns,hb⟩)
 have h2:(S.filter (fun i=>¬ Sees Q q i)).card<=T.card*(k-3)+E.card:=by
  calc _<=_:=Z2 q6
    _<=_:=Finset.card_union_le _ _
    _<=T.card*(k-3)+E.card:= by
      gcongr
      exact am vy
        (fun j hj=>aW hQ.1 (Z3 hj).1 hq)
 calc S.card<=M*((S.filter (fun i=>¬ Sees Q q i)).card+1):=h1
   _<=_:=by gcongr
theorem gM {k M:ℕ} (hk:4<=k) (hM:1<=M) {β:Z} (hβ:0 < β) :
  ∃ δ>0,∃ N₀:Z,∀ (Q:Z1 Pt) (X Y:Pt->Z) (q:Pt) (W e:ℕ),
   InF k M Q->bP Q X Y->
   (∀ d:Z,0 < d->(Q.filter (fun p=>d<=X p/\X p<=16*d)).card<=W)->
   q∈Q->Y q=0->(∀ i∈Q,X q<=X i)->
   (Q.filter (fun i=>(i,q)∈au Q X)).card<=e->
   N₀<=Q.card->(W:Z)<=δ*Q.card->(e:Z)<=δ*Q.card->
   ∀ d:Z,0 < d->((Q.filter (fun i=>d<=Y i/\Y i<=2*d)).card:Z) < β*Q.card:= by
 set K:=k-3 with hKdef
 have hK:1<=K:=by omega
 have xd:(1:Z)<=K:=by exact_mod_cast hK
 have ql:(1:Z)<=M:=by exact_mod_cast hM
 set α:Z:=β/(8*M*K) with hα
 have hα0:0 < α:=by positivity
 have hβα:β=α*(8*M*K):=by rw[hα];field_simp
 obtain ⟨δs,hδs,Ns,hNs⟩:=gK hK hM hα0
 refine ⟨min (β/(4*M)) δs,by positivity,max Ns (4*M*K/β),?_⟩
 intro Q X Y q W e hQ hc hW hq hYq hXq he hn hWn hen d hd
 by_contra hcon
 push Not at hcon
 set n:=Q.card with hndef
 set S:=Q.filter (fun i=>d<=Y i/\Y i<=2*d) with hS
 set T:=Q.filter (fun i=>|Y i|<=d/8) with hT
 have z7:=gL hM hQ hc hq hYq hXq hd
 have z8:(S.card:Z)<=M*(T.card*K+e+1):=by
  have:S.card<=M*(T.card*K+e+1):=z7.trans (by gcongr)
  exact_mod_cast this
 have xh:(0:Z)<=n:=Z6 n
 have z9:4*M*K<=β*n:=by
  have:=(le_max_right _ _).trans hn;rw[div_le_iff₀ hβ] at this;linarith
 have za:(M:Z)<=M*K:=by nlinarith
 have zb:M*(e:Z)<=β*n/4:=by
  have:=hen.trans (Z9 (min_le_left _ _) xh)
  calc M*(e:Z)<=M*(β/(4*M)*n):=Z8 this (by positivity)
    _=β*n/4:=by field_simp
 have v4:4*α*n<=T.card:=by
  have h1:β*n<=2*(M*K*T.card):=by nlinarith
  have zc:(0:Z) < 2*(M*K):=by positivity
  have:4*α*n*(2*(M*K))<=T.card*(2*(M*K)):= by rw[hβα] at h1;nlinarith
  exact le_of_mul_le_mul_right this zc
 have zd:4*α*n<=S.card:=by
  have:4*α<=β:=by rw[hβα];nlinarith
  nlinarith
 have ze:1<=2*α*n:=by
  have:1*(4*M*K)<=2*α*n*(4*M*K):= by rw[hβα] at z9;nlinarith
  exact le_of_mul_le_mul_right this (by positivity)
 have yx:IsIsland Q S:=
  hc.island_filter (aF Q) convex_univ (convex_Icc d (2*d)) _
   (fun p _=>by simp[Set.mem_Icc])
 have zf:IsIsland Q T:=
  hc.island_filter (aF Q) convex_univ (convex_Icc (-(d/8)) (d/8)) _
   (fun p _=>by simp[Set.mem_Icc,abs_le])
 obtain ⟨A,B,hAi,hBi,kk,hAB,hAc,m5⟩:=i4 hc zf yx
 set s:=min (T.card/2) (S.card/2) with hsdef
 have hs:α*n<=s:=by
  have zg:T.card<=2*(T.card/2)+1:=by omega
  have zh:S.card<=2*(S.card/2)+1:=by omega
  have zi:(T.card:Z)<=2*((T.card/2:ℕ):Z)+1:=by exact_mod_cast zg
  have zj:(S.card:Z)<=2*((S.card/2:ℕ):Z)+1:=by exact_mod_cast zh
  rw[hsdef,Nat.cast_min]
  exact le_min (by linarith) (by linarith)
 have zk:∀ a∈A,∀ b∈B,
   X b < X a/\7*d/8<=|Y a-Y b|/\|Y a-Y b|<=3*(7*d/8):= by
  intro a ha b hb;refine ⟨hAB a ha b hb,?_⟩
  have key:∀ u v:Z,|u|<=d/8->d<=v->v<=2*d->
    7*d/8<=|u-v|/\|u-v|<=3*(7*d/8):= by
   intro u v hu hv1 hv2;obtain ⟨hu1,hu2⟩:=abs_le.mp hu;constructor
   · rw[abs_sub_comm];exact le_abs.mpr (Or.inl (by linarith))
   · exact abs_le.mpr ⟨by linarith,by linarith⟩
  rcases kk with ⟨hAT,hBS⟩ | ⟨hAS,hBT⟩
  · have w3:=(Z3 (hAT ha)).2
    have k8:=(Z3 (hBS hb)).2;exact key _ _ w3 k8.1 k8.2
  · have w3:=(Z3 (hAS ha)).2
    have k8:=(Z3 (hBT hb)).2;rw[abs_sub_comm];exact key _ _ k8 w3.1 w3.2
 apply hNs n s W ((le_max_left _ _).trans hn) hs
  (hWn.trans (Z9 (min_le_right _ _) xh))
 intro r
 obtain ⟨J,h1,h2⟩:=
  gJ hM hQ hc hW hAi hBi (by positivity:(0:Z) < 7*d/8) zk r
 exact ⟨J,el hAc m5 h1,h2⟩
theorem iD {k M:ℕ} (hM:1<=M) {Q:Z1 Pt} (hQ:InF k M Q) {X Y:Pt->Z}
  (hc:bP Q X Y) {V:ℕ}
  (hV:∀ d:Z,0 < d->(Q.filter (fun i=>d<=|Y i|/\|Y i|<=2*d)).card<=V)
  (hZ:(Q.filter (fun i=>Y i=0)).card<=V) :
  ((Q×ˢ Q).filter (fun z=>X z.2 < X z.1/\|Y z.1|<=4 * |Y z.2|)).card<=
   M*((au Q X).card+Q.card*(V*(k-3)+1)):= by
 rw[ap,<-cZ]
 have yf:∀ h∈Q,(Q.filter (fun i=>X (i,h).2 < X (i,h).1/\
   |Y (i,h).1|<=4 * |Y (i,h).2|)).card<=
   M*((Q.filter (fun i=>(i,h)∈au Q X)).card+(V*(k-3)+1)):= by
  intro h hh
  set Wh:=Q.filter (fun i=>X (i,h).2 < X (i,h).1/\|Y (i,h).1|<=4 * |Y (i,h).2|)
   with hWh
  set E:=Q.filter (fun i=>(i,h)∈au Q X) with hE
  have zl:IsIsland Q Wh:=
   hc.island_filter (aF Q) (convex_Ioi (X h))
    (convex_Icc (-(4 * |Y h|)) (4 * |Y h|)) _ (fun p _=>by simp[Set.mem_Icc,abs_le])
  have zm:h∉Wh:=fun hw=>lt_irrefl _ (Z3 hw).2.1;have h1:=bk hQ hM zl hh zm
  set Vh:=Q.filter (fun j=>11 * |Y h|<=16 * |Y j|/\16 * |Y j|<=22 * |Y h|) with hVh
  have zn:Vh.card<=V:=by
   by_cases hy:Y h=0
   · refine le_trans (Z2 ?_) hZ
     intro j hj;obtain ⟨yn,-,h2⟩:=Z3 hj;rw[hy,abs_zero] at h2
     exact Z4
      ⟨yn,abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg _))⟩
   · have mv:0 < 11 * |Y h| / 16:=by have:=abs_pos.mpr hy;positivity
     refine le_trans (Z2 ?_) (hV _ mv);intro j hj;obtain ⟨yn,h1,h2⟩:=Z3 hj
     exact Z4 ⟨yn,by linarith,by linarith⟩
  have vy:Wh.filter (fun i=>¬ Sees Q h i/\(i,h)∉au Q X)⊆
    Vh.biUnion (fun j=>bB Q j h):= by
   intro i hi;obtain ⟨hiW,hns,hnb⟩:=Z3 hi;obtain ⟨hiQ,hXhi,z5⟩:=Z3 hiW;simp only at hXhi z5
   have k5:h≠i:=fun e=>by rw[e] at hXhi;exact lt_irrefl _ hXhi
   obtain ⟨j,yn,hsb⟩:=ar k5 hns;have y4:Sbtw Z i j h:=sbtw_comm.mp hsb;have ye:=hc.btw hiQ yn hh y4 hXhi
   have z1:¬ gn X i j:=by
    intro v7
    apply hnb
    simp only[au,mem_filter,mem_product];exact ⟨⟨hiQ,hh⟩,j,yn,y4,v7⟩
   have z2:=hc.pos i hiQ;have z3:=hc.pos j yn
   have z4:16*X j<=X i:=by
    by_contra hh'
    push Not at hh'
    exact z1 ⟨hh',by linarith⟩
   have yr:=hc.interp_le hiQ yn hh y4
   have zo:|Y i-Y h|<=5 * |Y h|:=by
    calc |Y i-Y h|<=|Y i| + |Y h|:=abs_sub _ _
      _<=5 * |Y h|:=by linarith
   have zp:=abs_nonneg (Y h)
   have zq:16 * |Y j-Y h|<=5 * |Y h|:=by
    have a1:|Y j-Y h| * X i<=X j*(5 * |Y h|):=
     yr.trans (Z8 zo z3.le)
    have a2:16*(X j*(5 * |Y h|))<=X i*(5 * |Y h|):=by nlinarith
    have a3:(16 * |Y j-Y h|)*X i<=(5 * |Y h|)*X i:=by nlinarith
    exact le_of_mul_le_mul_right a3 z2
   have wn:=abs_sub_abs_le_abs_sub (Y h) (Y j);have zr:=abs_sub_abs_le_abs_sub (Y j) (Y h);rw[abs_sub_comm (Y h) (Y j)] at wn;simp only[Finset.mem_biUnion]
   exact ⟨j,Z4 ⟨yn,by linarith,by linarith⟩,
    bj hiQ y4⟩
  have q6:Wh.filter (fun i=>¬ Sees Q h i)⊆
    Wh.filter (fun i=>¬ Sees Q h i/\(i,h)∉au Q X)∪E:= by
   intro i hi;obtain ⟨hiW,hns⟩:=Z3 hi
   by_cases hb:(i,h)∈au Q X
   · exact mem_union_right _
      (Z4 ⟨(Z3 hiW).1,hb⟩)
   · exact mem_union_left _ (Z4 ⟨hiW,hns,hb⟩)
  have h2:(Wh.filter (fun i=>¬ Sees Q h i)).card<=E.card+V*(k-3):=by
   calc _<=_:=Z2 q6
     _<=_:=Finset.card_union_le _ _
     _<=Vh.card*(k-3)+E.card:= by
       gcongr
       exact am vy
         (fun j hj=>aW hQ.1 (Z3 hj).1 hh)
     _<=V*(k-3)+E.card:=by gcongr
     _=E.card+V*(k-3):=by ring
  calc Wh.card<=M*((Wh.filter (fun q=>¬ Sees Q h q)).card+1):=h1
    _<=M*((E.card+V*(k-3))+1):=Nat.mul_le_mul_left _ (Nat.add_le_add_right h2 1)
    _=M*(E.card+(V*(k-3)+1)):=by ring
 calc ∑ h∈Q,_<=∑ h∈Q,M*((Q.filter (fun i=>(i,h)∈au Q X)).card +
         (V*(k-3)+1)):=sum_le_sum yf
   _=M*(∑ h∈Q,(Q.filter (fun i=>(i,h)∈au Q X)).card +
         Q.card*(V*(k-3)+1)):= by
     rw[<-mul_sum,sum_add_distrib,sum_const,smul_eq_mul]
theorem iE {k M:ℕ} (hk:4<=k) (hM:1<=M) {β:Z} (hβ:0 < β) :
  ∃ δ>0,∃ N₀:Z,∀ (Q:Z1 Pt) (X Y:Pt->Z) (q:Pt) (W e:ℕ),
   InF k M Q->bP Q X Y->
   (∀ d:Z,0 < d->(Q.filter (fun p=>d<=X p/\X p<=16*d)).card<=W)->
   q∈Q->Y q=0->(∀ i∈Q,X q<=X i)->
   (Q.filter (fun i=>(i,q)∈au Q X)).card<=e->
   (Q.filter (fun i=>Y i=0)).card<=k->
   N₀<=Q.card->(W:Z)<=δ*Q.card->(e:Z)<=δ*Q.card->
   (((Q×ˢ Q).filter (fun z=>X z.2 < X z.1/\|Y z.1|<=4 * |Y z.2|)).card:Z)<=
    M*(Q.card*(2*W)*(k-3:ℕ)+
     Q.card*((2*β*Q.card+k)*(k-3:ℕ)+1)):= by
 obtain ⟨δ,hδ,N₀,H⟩:=gM hk hM hβ;refine ⟨δ,hδ,N₀,?_⟩;intro Q X Y q W e hQ hc hW hq hYq hXq he hZ hn hWn hen;have zs:=H Q X Y q W e hQ hc hW hq hYq hXq he hn hWn hen
 have zt:=H Q X (fun p=>-Y p) q W e hQ hc.neg hW hq (by simp[hYq]) hXq he hn hWn hen
 beta_reduce at zt
 set n:=Q.card with hndef
 set V:=⌊2*β*n⌋₊ + k with hV
 have zu:∀ d:Z,0 < d->(Q.filter (fun i=>d<=|Y i|/\|Y i|<=2*d)).card<=V:=by
  intro d hd;have h1:=zs d hd;have h2:=zt d hd
  have kk:Q.filter (fun i=>d<=|Y i|/\|Y i|<=2*d)⊆
    Q.filter (fun i=>d<=Y i/\Y i<=2*d)∪
     Q.filter (fun i=>d<=-Y i/\-Y i<=2*d):= by
   intro i hi;obtain ⟨hiQ,h1,h2⟩:=Z3 hi;rcases le_total 0 (Y i) with hy | hy
   · rw[abs_of_nonneg hy] at h1 h2
     exact mem_union_left _ (Z4 ⟨hiQ,h1,h2⟩)
   · rw[abs_of_nonpos hy] at h1 h2
     exact mem_union_right _ (Z4 ⟨hiQ,h1,h2⟩)
  have q7:((Q.filter (fun i=>d<=|Y i|/\|Y i|<=2*d)).card:Z)<=2*β*n:=by
   have h3:=(Z2 kk).trans (Finset.card_union_le _ _)
   have h4:((Q.filter (fun i=>d<=|Y i|/\|Y i|<=2*d)).card:Z)<=
     (Q.filter (fun i=>d<=Y i/\Y i<=2*d)).card +
      (Q.filter (fun i=>d<=-Y i/\-Y i<=2*d)).card:=by exact_mod_cast h3
   linarith
  have:=Nat.le_floor q7;omega
 have zv:(Q.filter (fun i=>Y i=0)).card<=V:=by omega
 have hF:=iD hM hQ hc zu zv;have zw:=fq hQ.1 hc.pos hW
 have zx:(((Q×ˢ Q).filter (fun z=>X z.2 < X z.1/\|Y z.1|<=4 * |Y z.2|)).card:Z)<=
   M*(n*(2*W)*(k-3:ℕ)+n*(V*(k-3:ℕ)+1)):= by
  exact_mod_cast hF.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right zw _))
 have zy:(V:Z)<=2*β*n+k:=by
  rw[hV];push_cast
  have:=Nat.floor_le (by positivity:(0:Z)<=2*β*n)
  linarith
 calc _<=_:=zx
   _<=_:=by gcongr
end DyadicDistances
end BLBC
end
section
namespace BLBC
open scoped Classical
namespace DyadicDistances
theorem fM {x:Pt->Z} {u v:Pt} (hu:0 < x u) (hv:0 < x v)
  (h:gn (fun z=>1/x z) u v):gn x u v:= by
 obtain ⟨h1,h2⟩:=h;simp only at h1 h2;rw[mul_one_div,div_lt_div_iff₀ hu hv] at h1;rw[mul_one_div,div_lt_div_iff₀ hv hu] at h2
 exact ⟨by linarith,by linarith⟩
theorem jT {P:Z1 Pt} {x:Pt->Z} {w:ℕ}
  (hw:∀ d:Z,0 < d->(P.filter (fun p=>d<=x p/\x p<=2*d)).card<=w) :
  ∀ d:Z,0 < d->(P.filter (fun p=>d<=x p/\x p<=16*d)).card<=4*w:= by
 intro d hd
 have kk:P.filter (fun p=>d<=x p/\x p<=16*d)⊆
   ((P.filter (fun p=>d<=x p/\x p<=2*d)∪
    P.filter (fun p=>2*d<=x p/\x p<=2*(2*d)))∪
   (P.filter (fun p=>4*d<=x p/\x p<=2*(4*d))∪
    P.filter (fun p=>8*d<=x p/\x p<=2*(8*d)))):= by
  intro p hp;obtain ⟨qc,h1,h2⟩:=Z3 hp;simp only[Finset.mem_union,mem_filter]
  by_cases a:x p<=2*d
  · exact Or.inl (Or.inl ⟨qc,h1,a⟩)
  by_cases b:x p<=4*d
  · exact Or.inl (Or.inr ⟨qc,by linarith,by linarith⟩)
  by_cases c:x p<=8*d
  · exact Or.inr (Or.inl ⟨qc,by linarith,by linarith⟩)
  · exact Or.inr (Or.inr ⟨qc,by linarith,by linarith⟩)
 calc _<=_:=Z2 kk
   _<=_:=Finset.card_union_le _ _
   _<=(w+w)+(w+w):= by
       gcongr
       · exact(Finset.card_union_le _ _).trans
           (add_le_add (hw d hd) (hw (2*d) (by positivity)))
       · exact(Finset.card_union_le _ _).trans
           (add_le_add (hw (4*d) (by positivity)) (hw (8*d) (by positivity)))
   _=4*w:=by ring
set_option maxHeartbeats 1600000 in
theorem fc {k M:ℕ} (hk:4<=k) (hM:1<=M) :
  ∃ δ>0,∃ N₀:Z,∀ P:Z1 Pt,InF k M P->∀ x:Pt →ᵃ[Z] Z,
   (∀ p∈P,0 < x p)->Set.InjOn x P->N₀<=P.card->
   ∃ d:Z,0 < d/\δ*P.card<=((P.filter (fun p=>d<=x p/\x p<=2*d)).card:Z):= by
 set K:=k-3 with hKdef
 have hK:1<=K:=by omega
 have xd:(1:Z)<=K:=by exact_mod_cast hK
 have ql:(1:Z)<=M:=by exact_mod_cast hM
 have zz:(0:Z)<=k:=Z6 k
 set β:Z:=1/(64*K ^ 2*M ^ 2) with hβ
 have hβ0:0 < β:=by positivity
 obtain ⟨δF,hδF,NF,HF⟩:=iE hk hM hβ0
 set C1:Z:=2*K*M ^ 2*(k*K+1)+M with hC1
 have hC10:0<=C1:=by positivity
 set δ₀:Z:=min (δF/(128*K)) (1/(512*K ^ 2*M ^ 2)) with hδ₀
 have hδ₀0:0 < δ₀:=by positivity
 have hδ₀1:δ₀*(128*K)<=δF:=by
  have:=min_le_left (δF/(128*K)) (1/(512*K ^ 2*M ^ 2))
  rw[<-hδ₀,le_div_iff₀ (by positivity)] at this
  exact this
 have hδ₀2:δ₀*(512*K ^ 2*M ^ 2)<=1:=by
  have:=min_le_right (δF/(128*K)) (1/(512*K ^ 2*M ^ 2))
  rw[<-hδ₀,le_div_iff₀ (by positivity)] at this
  exact this
 refine ⟨δ₀,hδ₀0,max (max (2*NF) (2*(8*C1+3))) 8,?_⟩;intro P hP x mv ms hn
 by_contra hcon
 push Not at hcon
 set n:=P.card with hndef
 have hn8:(8:Z)<=n:=(le_max_right _ _).trans hn;have hnF:2*NF<=n:=((le_max_left _ _).trans (le_max_left _ _)).trans hn;have hnC:2*(8*C1+3)<=n:=((le_max_right _ _).trans (le_max_left _ _)).trans hn
 have hn8':8<=n:=by exact_mod_cast hn8
 set w₀:=⌊δ₀*n⌋₊ with hw0
 have hw:∀ d:Z,0 < d->(P.filter (fun p=>d<=x p/\x p<=2*d)).card<=w₀:=
  fun d hd=>Nat.le_floor (hcon d hd).le
 have hw0r:(w₀:Z)<=δ₀*n:=Nat.floor_le (by positivity)
 set W:=4*w₀ with hWdef
 have hW16:∀ d:Z,0 < d->(P.filter (fun p=>d<=x p/\x p<=16*d)).card<=W:=
  jT hw
 set E:Pt->ℕ:=fun h=>(P.filter (fun i=>(i,h)∈au P x)).card with hE
 have zw:=fq hP.1 mv hW16;have hsumE:∑ h∈P,E h=(au P x).card:=cZ P x
 set m:=n/4 with hm
 obtain ⟨Lo,hLoP,hLoc,hLo⟩:=aK ms (show m<=P.card by omega)
 have hHinj:Set.InjOn (fun p=>-x p) ((P \ Lo:Z1 Pt):Set Pt):=by
  intro a ha b hb vz;exact ms (Finset.mem_sdiff.mp ha).1 (Finset.mem_sdiff.mp hb).1 (neg_inj.mp vz)
 obtain ⟨Hi,hHiP,hHic,hHi⟩:=aK hHinj
  (show m<=(P \ Lo).card by rw[card_sdiff_of_subset hLoP];omega)
 have hLone:Lo.Nonempty:=by rw[<-Finset.card_pos];omega
 have hHine:Hi.Nonempty:=by rw[<-Finset.card_pos];omega
 obtain ⟨q,hqLo,hqmin⟩:=Lo.exists_min_image E hLone;obtain ⟨p,hpHi,hpmin⟩:=Hi.exists_min_image E hHine
 have hEq:m*E q<=n*(2*W)*K:=by
  calc m*E q=∑ _h∈Lo,E q:=by rw[sum_const,smul_eq_mul,hLoc]
    _<=∑ h∈Lo,E h:=sum_le_sum hqmin
    _<=∑ h∈P,E h:=sum_le_sum_of_subset hLoP
    _=_:=hsumE
    _<=_:=zw
 have hEp:m*E p<=n*(2*W)*K:=by
  calc m*E p=∑ _h∈Hi,E p:=by rw[sum_const,smul_eq_mul,hHic]
    _<=∑ h∈Hi,E h:=sum_le_sum hpmin
    _<=∑ h∈P,E h:=
        sum_le_sum_of_subset (hHiP.trans Finset.sdiff_subset)
    _=_:=hsumE
    _<=_:=zw
 have hqP:q∈P:=hLoP hqLo;have hpPL:p∈P \ Lo:=hHiP hpHi;have qc:p∈P:=(Finset.mem_sdiff.mp hpPL).1;have hqp:x q < x p:=hLo q hqLo p hpPL
 set Q:=P.filter (fun z=>x q<=x z/\x z<=x p) with hQdef
 have hQP:Q⊆P:=filter_subset _ _
 have hQisl:IsIsland P Q:=by
  refine ⟨hQP,x ⁻¹' Set.Icc (x q) (x p),(convex_Icc _ _).affine_preimage x,?_⟩;ext z;simp[hQdef,Set.mem_Icc]
 have hQF:InF k M Q:=hP.island hQisl;have hqQ:q∈Q:=Z4 ⟨hqP,le_rfl,hqp.le⟩;have hpQ:p∈Q:=Z4 ⟨qc,hqp.le,le_rfl⟩
 have hQcard:n<=Q.card+2*m:=by
  have kk:P⊆Q∪Lo∪Hi:=by
   intro z hz
   by_cases hzL:z∈Lo
   · exact mem_union_left _ (mem_union_right _ hzL)
   by_cases ml:z∈Hi
   · exact mem_union_right _ ml
   have hzPL:z∈P \ Lo:=Finset.mem_sdiff.mpr ⟨hz,hzL⟩;have h1:=hLo q hqLo z hzPL;have h2:=hHi p hpHi z (Finset.mem_sdiff.mpr ⟨hzPL,ml⟩)
   exact mem_union_left _
    (mem_union_left _ (Z4 ⟨hz,h1.le,by linarith⟩))
  have:=(Z2 kk).trans ((Finset.card_union_le _ _).trans
   (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  rw[hLoc,hHic] at this;omega
 set N:=Q.card with hNdef
 have hnN:n<=2*N:=by omega
 set yt:Pt->Z:=fun z=>(z.2-q.2)*(p.1-q.1)-(p.2-q.2)*(z.1-q.1) with hyt
 have hyaff:gG yt:=by
  intro z w a b vz;simp only[hyt,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  have hb:b=1-a:=by linarith
  subst hb;ring
 have hyq:yt q=0:=by simp[hyt]
 have hyp:yt p=0:=by simp only[hyt];ring
 have hpq:p≠q:=fun e=>by rw[e] at hqp;exact lt_irrefl _ hqp
 have hZ:(Q.filter (fun i=>yt i=0)).card<=k:=by
  have wx:Collinear Z ((Q.filter (fun i=>yt i=0):Z1 Pt):Set Pt):=by
   apply aA (p:=q) (q:=p)
   intro z hz;exact dm hpq (Z3 hz).2
  exact(cD hQF.1 (filter_subset _ _) wx).le
 have hxQ:∀ z∈Q,0 < x z:=fun z hz=>mv z (hQP hz)
 have hcx:bP Q x yt:=
  gD (α:=fun z=>x z) (β:=yt) (l:=fun _=>1) (eb x) hyaff
   (gC 1) (fun _ _=>one_pos) (fun z _=>by simp) (fun z _=>by simp)
   hxQ (ms.mono (coe_subset.mpr hQP))
 have hcJ:bP Q (fun z=>1/x z) (fun z=>yt z/x z):=
  gD (α:=fun _=>1) (β:=yt) (l:=fun z=>x z) (gC 1) hyaff
   (eb x) hxQ (fun _ _=>rfl) (fun _ _=>rfl)
   (fun z hz=>by have:=hxQ z hz;positivity)
   (fun a ha b hb vz=>ms (hQP ha) (hQP hb) (by simpa using vz))
 have hWx:∀ d:Z,0 < d->(Q.filter (fun z=>d<=x z/\x z<=16*d)).card<=W:=
  fun d hd=>(Z2 (Finset.filter_subset_filter _ hQP)).trans (hW16 d hd)
 have hWJ:∀ d:Z,0 < d->
   (Q.filter (fun z=>d<=1/x z/\1/x z<=16*d)).card<=W:= by
  intro d hd
  refine le_trans (Z2 ?_) (hW16 (1/(16*d)) (by positivity))
  intro z hz;obtain ⟨hzQ,h1,h2⟩:=Z3 hz;have kr:=hxQ z hzQ;refine Z4 ⟨hQP hzQ,?_,?_⟩
  · rw[div_le_iff₀ (by positivity)]
    rw[div_le_iff₀ kr] at h2;linarith
  · rw[le_div_iff₀ kr] at h1
    have e:16*(1/(16*d))=1/d:=by field_simp
    rw[e,le_div_iff₀ hd];linarith
 have hEqQ:(Q.filter (fun i=>(i,q)∈au Q x)).card<=E q:=by
  apply Z2
  intro i hi;obtain ⟨hiQ,hb⟩:=Z3 hi;exact Z4 ⟨hQP hiQ,fp hQP (fun _ _ _ _ h=>h) hb⟩
 have hEpQ:(Q.filter (fun i=>(i,p)∈au Q (fun z=>1/x z))).card<=E p:=by
  apply Z2
  intro i hi;obtain ⟨hiQ,hb⟩:=Z3 hi
  exact Z4 ⟨hQP hiQ,fp hQP
   (fun u hu v hv h=>fM (hxQ u hu) (hxQ v hv) h) hb⟩
 have hZJ:(Q.filter (fun i=>yt i/x i=0)).card<=k:=by
  have:Q.filter (fun i=>yt i/x i=0)=Q.filter (fun i=>yt i=0):=
   filter_congr (fun i hi=>by
    rw[div_eq_zero_iff];exact ⟨fun h=>h.resolve_right (hxQ i hi).ne',fun h=>Or.inl h⟩)
  rw[this];exact hZ
 have v1:(n:Z)<=2*N:=by exact_mod_cast hnN
 have hN0:(0:Z)<=N:=Z6 N
 have hWr:(W:Z)<=8*δ₀*N:=by
  rw[hWdef];push_cast;nlinarith
 have v2:(n:Z)<=8*m:=by
  have:n<=8*m:=by omega
  exact_mod_cast this
 have hm0:(0:Z) < m:=by
  have:0 < m:=by omega
  exact_mod_cast this
 have xr:(0:Z)<=W:=Z6 W
 have hEbound:∀ e:ℕ,m*e<=n*(2*W)*K->(e:Z)<=δF*N:=by
  intro e he
  have h1:(m:Z)*e<=n*(2*W)*K:=by exact_mod_cast he
  have h2:(n:Z)*(2*W)*K<=8*m*(2*W)*K:=by gcongr
  have h3:(m:Z)*e<=m*(16*W*K):=by linarith
  have h4:(e:Z)<=16*W*K:=le_of_mul_le_mul_left h3 hm0
  have h5:16*(W:Z)*K<=16*(8*δ₀*N)*K:=by gcongr
  have h6:16*(8*δ₀*N)*K=δ₀*(128*K)*N:=by ring
  have h7:δ₀*(128*K)*N<=δF*N:=Z9 hδ₀1 hN0;linarith
 have hWδ:(W:Z)<=δF*N:=by
  have:8*δ₀*N<=δ₀*(128*K)*N:= by
   have:=Z8 xd hδ₀0.le;nlinarith
  nlinarith
 have hNF:NF<=N:=by linarith
 have hF:=HF Q x yt q W (E q) hQF hcx hWx hqQ hyq
  (fun i hi=>(Z3 hi).2.1) hEqQ hZ hNF hWδ (hEbound _ hEq)
 have hR:=HF Q (fun z=>1/x z) (fun z=>yt z/x z) p W (E p) hQF hcJ hWJ hpQ
  (by simp[hyp]) (fun i hi=>one_div_le_one_div_of_le (hxQ i hi)
   (Z3 hi).2.2) hEpQ hZJ hNF hWδ (hEbound _ hEp)
 beta_reduce at hR
 set F:=(Q×ˢ Q).filter (fun z=>x z.2 < x z.1/\|yt z.1|<=4 * |yt z.2|) with hFdef
 set R:=(Q×ˢ Q).filter (fun z=>1/x z.2 < 1/x z.1/\
  |yt z.1/x z.1|<=4 * |yt z.2/x z.2|) with hRdef
 set BP:=(Q×ˢ Q).filter (fun z=>x z.2 < x z.1/\¬ Sees Q z.1 z.2) with hBPdef
 have v5:BP.card<=F.card*K+R.card*K:=by
  have vy:BP⊆F.biUnion (fun z=>(bB Q z.1 z.2).image (fun a=>(a,z.2)))∪
    R.biUnion (fun z=>(bB Q z.2 z.1).image (fun b=>(z.2,b))):= by
   intro z hz;obtain ⟨hzQQ,mu,hns⟩:=Z3 hz;obtain ⟨haQ,hbQ⟩:=mem_product.mp hzQQ
   have k5:z.1≠z.2:=fun e=>by rw[e] at mu;exact lt_irrefl _ mu
   obtain ⟨j,yn,hsb⟩:=ar k5 hns;have ye:=hcx.btw haQ yn hbQ hsb mu
   by_cases hFj:|yt j|<=4 * |yt z.2|
   · refine mem_union_left _ ?_
     simp only[Finset.mem_biUnion,Finset.mem_image];refine ⟨(j,z.2),?_,z.1,bj haQ hsb,rfl⟩;exact Z4 ⟨mem_product.mpr ⟨yn,hbQ⟩,ye.1,hFj⟩
   by_cases hRj:|yt j/x j|<=4 * |yt z.1/x z.1|
   · refine mem_union_right _ ?_
     simp only[Finset.mem_biUnion,Finset.mem_image];refine ⟨(j,z.1),?_,z.2,bA hbQ hsb,rfl⟩
     exact Z4 ⟨mem_product.mpr ⟨yn,haQ⟩,
      one_div_lt_one_div_of_lt (hxQ j yn) ye.2,hRj⟩
   exfalso;push Not at hFj hRj;have hxa:=hxQ z.1 haQ;have hxj:=hxQ j yn
   rw[abs_div,abs_div,abs_of_pos hxa,abs_of_pos hxj,mul_div_assoc',
    div_lt_div_iff₀ hxa hxj] at hRj
   have yr:=hcx.interp_le haQ yn hbQ hsb;have t1:|yt z.1-yt z.2|<=|yt z.1| + |yt z.2|:=abs_sub _ _
   have t2:|yt j|<=|yt j-yt z.2| + |yt z.2|:=by
    have:=abs_sub_abs_le_abs_sub (yt j) (yt z.2);linarith
   have hyb:=abs_nonneg (yt z.2);have e1:=Z9 t2 hxa.le;have e2:=Z8 t1 hxj.le;have e3:x j * |yt z.2|<=x z.1 * |yt z.2|:=Z9 ye.2.le hyb;have e4:=mul_lt_mul_of_pos_right hFj hxa;have e5:=mul_nonneg (abs_nonneg (yt j)) hxa.le;linarith
  calc BP.card<=_:=Z2 vy
    _<=_:=Finset.card_union_le _ _
    _<=F.card*K+R.card*K:= by
      gcongr
      · exact am subset_rfl (fun z hz=>by
          have x1:=mem_product.mp (Z3 hz).1;exact card_image_le.trans (aW hQF.1 x1.1 x1.2))
      · exact am subset_rfl (fun z hz=>by
          have x1:=mem_product.mp (Z3 hz).1;exact card_image_le.trans (aW hQF.1 x1.2 x1.1))
 obtain ⟨t,ht⟩:=dM (X:=fun z=>x z)
  (ms.mono (coe_subset.mpr hQP)) (Nat.div_le_self N 2)
 set L:=Q.filter (fun z=>x z<=t) with hL
 set U:=Q.filter (fun z=>¬ x z<=t) with hU
 have hLU':L.card+U.card=N:=card_filter_add_card_filter_not _
 have hUi:IsIsland Q U:=
  hcx.island_filter (aF Q) (convex_Ioi t) convex_univ _ (fun z _=>by simp)
 have yf:∀ b∈L,U.card<=M*((U.filter (fun a=>¬ Sees Q b a)).card+1):=by
  intro b hb;have hbU:b∉U:=fun h=>(Z3 h).2 (Z3 hb).2;exact bk hQF hM hUi (Z3 hb).1 hbU
 have vr:=sum_le_sum yf
 rw[sum_const,smul_eq_mul,<-mul_sum,sum_add_distrib,
  sum_const,smul_eq_mul,mul_one] at vr
 have hBPlow:∑ b∈L,(U.filter (fun a=>¬ Sees Q b a)).card<=BP.card:=by
  calc ∑ b∈L,(U.filter (fun a=>¬ Sees Q b a)).card
     =((U×ˢ L).filter (fun z=>¬ Sees Q z.2 z.1)).card:= by rw[ap]
    _<=BP.card:= by
        apply Z2
        intro z hz;obtain ⟨hzUL,hns⟩:=Z3 hz;obtain ⟨haU,hbL⟩:=mem_product.mp hzUL;obtain ⟨haQ,hat⟩:=Z3 haU;obtain ⟨hbQ,hbt⟩:=Z3 hbL;push Not at hat
        exact Z4 ⟨mem_product.mpr ⟨haQ,hbQ⟩,by linarith,
          fun hs=>hns hs.symm⟩
 have hLU:L.card*U.card<=M*(BP.card+L.card):=
  vr.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hBPlow _))
 have hL2:2*L.card<=N:=by rw[hL,ht];omega
 have hL3:N<=2*L.card+1:=by rw[hL,ht];omega
 have hU2:N<=2*U.card:=by omega
 have hL2r:2*(L.card:Z)<=N:=by exact_mod_cast hL2
 have hL3r:(N:Z)<=2*L.card+1:=by exact_mod_cast hL3
 have hU2r:(N:Z)<=2*U.card:=by exact_mod_cast hU2
 have hLUr:(L.card:Z)*U.card<=M*(BP.card+L.card):=by exact_mod_cast hLU
 have hBPr:(BP.card:Z)<=F.card*K+R.card*K:=by exact_mod_cast v5
 set A:Z:=N*(2*W)*K+N*((2*β*N+k)*K+1) with hA
 have hFr:(F.card:Z)<=M*A:=hF;have hRr:(R.card:Z)<=M*A:=hR
 have s1:(BP.card:Z)<=2*M*A*K:=by
  have:((F.card:Z)+R.card)*K<=(2*M*A)*K:=
   Z9 (by linarith) (by positivity)
  linarith
 have s2:4*M ^ 2*K ^ 2*β=1/16:=by rw[hβ];field_simp;ring
 have s3:(4*M ^ 2*K ^ 2*W:Z)<=N/16:=by
  have a1:4*M ^ 2*K ^ 2*(W:Z)<=4*M ^ 2*K ^ 2*(8*δ₀*N):=
   Z8 hWr (by positivity)
  have a2:4*(M:Z) ^ 2*K ^ 2*(8*δ₀*N)=δ₀*(512*K ^ 2*M ^ 2)*N/16:=by ring
  have a3:δ₀*(512*K ^ 2*M ^ 2)*N/16<=1*N/16:=by gcongr
  linarith
 have s4:(M:Z)*BP.card<=N ^ 2/8+2*K*M ^ 2*(k*K+1)*N:=by
  have a1:(M:Z)*BP.card<=M*(2*M*A*K):=Z8 s1 (by positivity)
  have a2:(M:Z)*(2*M*A*K)=(4*M ^ 2*K ^ 2*W)*N +
    (4*M ^ 2*K ^ 2*β)*N ^ 2+2*K*M ^ 2*(k*K+1)*N:= by
   rw[hA];ring
  have a3:(4*M ^ 2*K ^ 2*W:Z)*N<=N/16*N:=Z9 s3 hN0;rw[s2] at a2;nlinarith
 have s5:(L.card:Z)*U.card<=N ^ 2/8+C1*N:=by
  have a1:(M:Z)*L.card<=M*N:=Z8 (by linarith) (by positivity)
  have a2:(M:Z)*N<=M*N:=le_rfl;rw[hC1];nlinarith
 have s6:((N:Z)-1)*N<=4*((L.card:Z)*U.card):=by
  have hL0:(0:Z)<=L.card:=Z6 _;nlinarith
 have hNbig:8*C1+3<=(N:Z):=by linarith
 nlinarith
end DyadicDistances
open DyadicDistances
theorem gx {k M:ℕ} (hk:4<=k) (hM:1<=M) :
  ∃ c:Z,0 < c/\∀ P:Z1 Pt,InF k M P->∀ x:Pt →ᵃ[Z] Z,
   (∀ p∈P,0 < x p)->Set.InjOn x P->
   ∃ d:Z,0 < d/\c*P.card<=((P.filter (fun p=>d<=x p/\x p<=2*d)).card:Z):= by
 obtain ⟨δ,hδ,N₀,H⟩:=fc hk hM
 set N1:Z:=max N₀ 1 with hN₁
 have hN₁:0 < N1:=lt_of_lt_of_le one_pos (le_max_right _ _)
 refine ⟨min δ (1/N1),lt_min hδ (by positivity),?_⟩
 intro P hP x mv ms
 by_cases hbig:N₀<=P.card
 · obtain ⟨d,hd,hc⟩:=H P hP x mv ms hbig
   exact ⟨d,hd,le_trans (Z9 (min_le_left _ _) (Z6 _)) hc⟩
 push Not at hbig;rcases P.eq_empty_or_nonempty with hPe | ⟨p₀,hp0⟩
 · exact ⟨1,one_pos,by simp[hPe]⟩
 refine ⟨x p₀,mv p₀ hp0,?_⟩
 have h1:(1:Z)<=(P.filter (fun p=>x p₀<=x p/\x p<=2*x p₀)).card:=by
  have:1<=(P.filter (fun p=>x p₀<=x p/\x p<=2*x p₀)).card:=
   Finset.card_pos.mpr ⟨p₀,Z4 ⟨hp0,le_rfl,by linarith [mv p₀ hp0]⟩⟩
  exact_mod_cast this
 have h2:min δ (1/N1)*P.card<=1/N1*P.card:=
  Z9 (min_le_right _ _) (Z6 _)
 have h3:1/N1*P.card<=1:=by
  rw[one_div_mul_eq_div,div_le_one hN₁];exact(le_of_lt hbig).trans (le_max_left _ _)
 linarith
end BLBC
end
section
open Set
namespace BLBC
open scoped Classical
namespace MassOnLine
theorem iG (W:Z1 Pt) (f:Pt->Z) {m:ℕ} (hm:m<=W.card) :
  ∃ S⊆W,S.card=m/\∀ a∈S,∀ b∈W,b∉S->f a<=f b:= by
 induction m with
 | zero=>exact ⟨∅,empty_subset _,rfl,by simp⟩
 | succ m ih=>
  obtain ⟨S,hSW,hSc,hS⟩:=ih (by omega)
  have k5:(W \ S).Nonempty:=by rw[<-Finset.card_pos,card_sdiff_of_subset hSW];omega
  obtain ⟨b₀,hb0,hmin⟩:=(W \ S).exists_min_image f k5;have hb0S:b₀∉S:=(Finset.mem_sdiff.mp hb0).2;refine ⟨insert b₀ S,insert_subset (Finset.mem_sdiff.mp hb0).1 hSW,?_,?_⟩
  · rw[card_insert_of_notMem hb0S,hSc]
  · intro a ha b k6 k7
    have hbS':b∉S:=fun h=>k7 (mem_insert_of_mem h);rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hmin b (Finset.mem_sdiff.mpr ⟨k6,hbS'⟩)
    · exact hS a ha b k6 hbS'
theorem ix (h:Pt →ᵃ[Z] Z) (q p:Pt) (a:Z) :
  h (lineMap q p a)=h q+a*(h p-h q):= by
 rw[AffineMap.apply_lineMap,lineMap_apply];simp only[vsub_eq_sub,smul_eq_mul,vadd_eq_add];ring
theorem jm (q p:Pt) (a:Z) :
  (lineMap q p a:Pt).1=q.1+a*(p.1-q.1):= by
 rw[lineMap_apply];simp only[vsub_eq_sub,vadd_eq_add,Prod.fst_add,Prod.smul_fst,Prod.fst_sub,smul_eq_mul];ring
theorem fV {p r q:Pt} (hs:Sbtw Z p r q) :
  ∃ a:Z,0 < a/\a < 1/\r=lineMap p q a:= by
 obtain ⟨⟨a,⟨h0,h1⟩,hr⟩,hrp,hrq⟩:=hs;refine ⟨a,lt_of_le_of_ne h0 ?_,lt_of_le_of_ne h1 ?_,hr.symm⟩
 · rintro rfl;apply hrp;rw[<-hr];simp
 · rintro rfl;apply hrq;rw[<-hr];simp
theorem cO {p r q:Pt} (hs:Sbtw Z p r q):q∈line[Z,p,r]:=
 hs.wbtw.collinear.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hs.left_ne
theorem fv {p r q:Pt} (hs:Sbtw Z p r q):p∈line[Z,q,r]:=
 cO hs.symm
theorem fo {k:ℕ} {P:Z1 Pt} (hP:NoKCollinear k P) {a b:Pt} (ha:a∈P)
  (hb:b∈P) (vz:a≠b) (X:Z1 (Pt×Pt)) (g:Pt×Pt->Pt)
  (hX:∀ x∈X,g x∈P/\g x≠a/\g x≠b/\g x∈line[Z,a,b])
  (ms:Set.InjOn g X):X.card<=k-3:= by
 refine le_trans ?_ (dV hP ha hb vz);refine card_le_card_of_injOn g (fun x hx=>?_) ms;obtain ⟨h1,h2,h3,h4⟩:=hX x hx;simp only[coe_filter,Zc];exact ⟨h1,h2,h3,h4⟩
theorem fg {k M:ℕ} {P:Z1 Pt} (hP:InF k M P) (h:Pt →ᵃ[Z] Z)
  {s t b:Z} (hts:t < s) (hτ:2*t<=b*(s-t))
  (hx:∀ p∈P,p.1∈Icc (0:Z) 1)
  {T:Z1 Pt} (hTP:T⊆P)
  (hTdown:∀ p∈T,∀ r∈P,t < h r->h r < h p->r∈T)
  (J:Z1 ℕ) (W V:ℕ->Z1 Pt) (hW:∀ j∈J,IsIsland P (W j))
  (hWdisj:(J:Set ℕ).PairwiseDisjoint W)
  (hWh:∀ j∈J,∀ q∈W j,|h q|<=t)
  (hWV:∀ j∈J,∀ q∈W j,∀ r∈P,|h r|<=t->|r.1-q.1|<=b->r∈V j) :
  (T.filter (fun p=>s < h p)).card*∑ j∈J,(W j).card/M<=
   (k-3)*(T.card*T.card)+(k-3)*∑ j∈J,(W j).card*(V j).card:= by
 set T':=T.filter (fun p=>s < h p) with hT'def
 set Wall:=J.biUnion W with hWall
 set BP:=(T'×ˢ Wall).filter (fun x=>¬ Sees P x.1 x.2) with v5
 have hWP:∀ j∈J,W j⊆P:=fun j hj=>(hW j hj).1;have memT':∀ p∈T',p∈T/\s < h p:=fun p hp=>Z3 hp;have memWall:∀ q∈Wall,∃ j∈J,q∈W j:=fun q hq=>Finset.mem_biUnion.mp hq
 have notW:∀ p∈T',∀ j∈J,p∉W j:=by
  intro p hp j hj mj;have h1:=hWh j hj p mj;have h2:=(memT' p hp).2;have:=le_abs_self (h p);linarith
 have x3:T'.card*∑ j∈J,(W j).card/M<=BP.card:=by
  have hp:∀ p∈T',∑ j∈J,(W j).card/M<=(Wall.filter (fun q=>¬ Sees P p q)).card:=by
   intro p hp;rw[hWall,Finset.filter_biUnion,card_biUnion]
   · refine sum_le_sum (fun j hj=>?_)
     exact dX hP (hW j hj) (hTP (memT' p hp).1) (notW p hp j hj)
   · intro i hi j hj hij
     exact Finset.disjoint_filter_filter (hWdisj hi hj hij)
  calc T'.card*∑ j∈J,(W j).card/M=∑ _p∈T',∑ j∈J,(W j).card/M:= by
        rw[sum_const,smul_eq_mul]
    _<=∑ p∈T',(Wall.filter (fun q=>¬ Sees P p q)).card:=sum_le_sum hp
    _=BP.card:= by
        rw[v5,card_filter,sum_product];refine sum_congr rfl (fun p _=>?_);rw[card_filter]
 have k5:∀ x∈BP,x.1≠x.2:=by
  intro x hx he;obtain ⟨hx1,hx2⟩:=mem_product.mp (Z3 hx).1;obtain ⟨j,hj,hq⟩:=memWall x.2 hx2;exact notW x.1 hx1 j hj (he ▸ hq)
 have kt:∀ x∈BP,∃ r∈P,Sbtw Z x.1 r x.2:=
  fun x hx=>ar (k5 x hx) (Z3 hx).2
 let ku:Pt×Pt->Pt:=fun x=>
  if hb:∃ r∈P,Sbtw Z x.1 r x.2 then hb.choose else x.1
 have kv:∀ x∈BP,ku x∈P/\Sbtw Z x.1 (ku x) x.2:=by
  intro x hx;have:=(kt x hx).choose_spec;simp only[ku,dif_pos (kt x hx)];exact this
 have hdata:∀ x∈BP,x.1∈T/\s < h x.1/\x.1∈P/\x.2∈P/\|h x.2|<=t/\
   ∃ j∈J,x.2∈W j:= by
  intro x hx;obtain ⟨hx1,hx2⟩:=mem_product.mp (Z3 hx).1;obtain ⟨j,hj,hq⟩:=memWall x.2 hx2
  exact ⟨(memT' _ hx1).1,(memT' _ hx1).2,hTP (memT' _ hx1).1,hWP j hj hq,hWh j hj _ hq,
   j,hj,hq⟩
 have hheight:∀ x∈BP,∃ a:Z,0 < a/\a < 1/\
   h (ku x)=h x.2+a*(h x.1-h x.2)/\(ku x).1=x.2.1+a*(x.1.1-x.2.1):= by
  intro x hx;obtain ⟨a,h0,h1,hr⟩:=fV (kv x hx).2.symm
  exact ⟨a,h0,h1,by rw[hr,ix],by rw[hr,jm]⟩
 set BPA:=BP.filter (fun x=>t < h (ku x)) with hBPA
 set BPB:=BP.filter (fun x=>¬ t < h (ku x)) with hBPB
 have q6:BP.card=BPA.card+BPB.card:=(card_filter_add_card_filter_not _).symm
 have hA:BPA.card<=(k-3)*(T.card*T.card):=by
  let FA:Pt×Pt->Pt×Pt:=fun x=>(x.1,ku x)
  have himg:BPA.image FA⊆T×ˢ T:=by
   intro y hy;obtain ⟨x,hx,rfl⟩:=Z5 hy;obtain ⟨hxBP,hxt⟩:=Z3 hx;obtain ⟨h1T,h1s,-,-,h2t,-⟩:=hdata x hxBP;obtain ⟨a,h0,h1,hh,-⟩:=hheight x hxBP;refine mem_product.mpr ⟨h1T,hTdown x.1 h1T _ (kv x hxBP).1 hxt ?_⟩;have:h x.2<=t:=(le_abs_self _).trans h2t;rw[hh];nlinarith
  calc BPA.card<=(k-3)*(BPA.image FA).card:= by
        refine card_le_mul_card_image _ _ (fun y hy=>?_);obtain ⟨x₀,hx₀,rfl⟩:=Z5 hy;have hx₀BP:=(Z3 hx₀).1
        refine fo hP.1 (hdata x₀ hx₀BP).2.2.1 (kv x₀ hx₀BP).1
          (kv x₀ hx₀BP).2.left_ne _ Prod.snd (fun x hx=>?_) ?_
        · obtain ⟨kx,hxe⟩:=Z3 hx
          have hxBP:=(Z3 kx).1;have e1:x.1=x₀.1:=(Prod.ext_iff.mp hxe).1;have e2:ku x=ku x₀:=(Prod.ext_iff.mp hxe).2;have hs:=(kv x hxBP).2;refine ⟨(hdata x hxBP).2.2.2.1,?_,?_,?_⟩
          · rw[<-e1];exact fun h'=>k5 x hxBP h'.symm
          · rw[<-e2];exact hs.ne_right.symm
          · rw[<-e1,<-e2];exact cO hs
        · intro x hx x' kw he
          have e1:x.1=x₀.1:=(Prod.ext_iff.mp (Z3 hx).2).1;have vd:x'.1=x₀.1:=(Prod.ext_iff.mp (Z3 kw).2).1;exact Prod.ext (e1.trans vd.symm) he
    _<=(k-3)*(T.card*T.card):= by
        rw[<-card_product];exact Nat.mul_le_mul_left _ (Z2 himg)
 have hB:BPB.card<=(k-3)*∑ j∈J,(W j).card*(V j).card:=by
  let FB:Pt×Pt->Pt×Pt:=fun x=>(x.2,ku x)
  have himg:BPB.image FB⊆J.biUnion (fun j=>W j×ˢ V j):=by
   intro y hy;obtain ⟨x,hxm,rfl⟩:=Z5 hy;obtain ⟨hxBP,hxt⟩:=Z3 hxm;obtain ⟨-,h1s,h1P,-,h2t,j,hj,hq⟩:=hdata x hxBP;obtain ⟨a,h0,h1,hh,hfst⟩:=hheight x hxBP;refine Finset.mem_biUnion.mpr ⟨j,hj,mem_product.mpr ⟨hq,?_⟩⟩;have hq1:=abs_le.mp h2t
   have hgap:s-t<=h x.1-h x.2:=by linarith
   have mv:0 < s-t:=by linarith
   have hht:h (ku x)<=t:=not_lt.mp hxt;refine hWV j hj x.2 hq _ (kv x hxBP).1 ?_ ?_
   · rw[abs_le];constructor
     · rw[hh];nlinarith
     · exact hht
   ·
    have hθ:a*(s-t)<=b*(s-t):=by
     have:a*(h x.1-h x.2)<=2*t:=by rw[hh] at hht;linarith
     nlinarith
    have hθτ:a<=b:=le_of_mul_le_mul_right hθ mv;have hx1:=hx _ h1P;have hx2:=hx _ (hWP j hj hq)
    have hd:|x.1.1-x.2.1|<=1:=by rw[abs_le];constructor <;> linarith [hx1.1,hx1.2,hx2.1,hx2.2]
    rw[hfst,add_sub_cancel_left,abs_mul,abs_of_pos h0]
    calc a * |x.1.1-x.2.1|<=a*1:=by gcongr
      _<=b:=by linarith
  calc BPB.card<=(k-3)*(BPB.image FB).card:= by
        refine card_le_mul_card_image _ _ (fun y hy=>?_);obtain ⟨x₀,hx₀,rfl⟩:=Z5 hy;have hx₀BP:=(Z3 hx₀).1
        refine fo hP.1 (hdata x₀ hx₀BP).2.2.2.1 (kv x₀ hx₀BP).1
          (kv x₀ hx₀BP).2.ne_right.symm _ Prod.fst (fun x hx=>?_) ?_
        · obtain ⟨hxB,hxe⟩:=Z3 hx
          have hxBP:=(Z3 hxB).1;have e1:x.2=x₀.2:=(Prod.ext_iff.mp hxe).1;have e2:ku x=ku x₀:=(Prod.ext_iff.mp hxe).2;have hs:=(kv x hxBP).2;refine ⟨(hdata x hxBP).2.2.1,?_,?_,?_⟩
          · rw[<-e1];exact k5 x hxBP
          · rw[<-e2];exact hs.left_ne
          · rw[<-e1,<-e2];exact fv hs
        · intro x hx x' kw he
          have e1:x.2=x₀.2:=(Prod.ext_iff.mp (Z3 hx).2).1;have vd:x'.2=x₀.2:=(Prod.ext_iff.mp (Z3 kw).2).1;exact Prod.ext he (e1.trans vd.symm)
    _<=(k-3)*∑ j∈J,(W j).card*(V j).card:= by
        refine Nat.mul_le_mul_left _ ((Z2 himg).trans ?_);refine card_biUnion_le.trans (le_of_eq ?_);exact sum_congr rfl (fun j _=>card_product _ _)
 calc T'.card*∑ j∈J,(W j).card/M<=BP.card:=x3
   _=BPA.card+BPB.card:=q6
   _<=_:=Nat.add_le_add hA hB
theorem jy (n M:ℕ) (hM:1<=M):(n:Z)/M-1<=((n/M:ℕ):Z):=by
 have ql:(0:Z) < M:=by exact_mod_cast hM
 have h1:=Nat.div_add_mod n M
 have h2:=Nat.mod_lt n (show 0 < M by omega)
 have:(n:Z)=M*(n/M:ℕ)+(n % M:ℕ):=by exact_mod_cast h1.symm
 have h3:((n % M:ℕ):Z) < M:=by exact_mod_cast h2
 rw[div_sub_one ql.ne',div_le_iff₀ ql,this];nlinarith
set_option maxHeartbeats 1000000 in
theorem eY {k M:ℕ} (hk:4<=k) (hM:1<=M) {P:Z1 Pt}
  (hP:InF k M P) (hx:∀ p∈P,p.1∈Icc (0:Z) 1) (h:Pt →ᵃ[Z] Z)
  {t s f t₀ δ b a:Z} {N:ℕ} (hN:0 < N) (J:Z1 ℕ) (c:ℕ->Z)
  (hts:t < s) (hτ2:2*t<=f*(s-t)) (htt0:t<=t₀)
  (hδpos:0 < δ) (hapos:0 < a) (hδa:δ<=a/(64*k*M))
  (hη1:b<=δ/16) (hη2:J.card*b<=a/16) (hc:a/2<=∑ i∈J,c i)
  (xf:4 < δ*P.card) (xg:8*M*((J.card:Z)+1) < a*P.card)
  (e1:δ*P.card < (P.filter (fun p=>t₀ < h p)).card)
  (e2:∀ i∈J,(c i-b)*P.card < (P.filter (fun p=>(-t < h p/\h p < t)/\
   (i:Z)/N < p.1/\p.1 < ((i:Z)+1)/N)).card)
  (e3:∀ i∈J,((P.filter (fun p=>|h p|<=t/\(i:Z)/N-f<=p.1/\
   p.1<=((i:Z)+1)/N+f)).card:Z) < δ*a/(128*k*M)*P.card)
  (e4:((P.filter (fun p=>t < h p/\h p<=s)).card:Z) < (δ/8+2*b)*P.card) :
  False:= by
 set nP:Z:=(P.card:Z) with hnP
 have hnPpos:0 < nP:=by
  by_contra h0
  push Not at h0;nlinarith
 set K:Z:=(k:Z) with hK
 have hKpos:0 < K:=by rw[hK];exact_mod_cast (show 0 < k by omega)
 have hMpos:(0:Z) < M:=by exact_mod_cast (show 0 < M by omega)
 have qs:(0:Z) < N:=by exact_mod_cast hN
 set ζ:=δ*a/(128*K*M) with hζ
 set α:ℕ->Z:=fun i=>(i:Z)/N with hα
 set β:ℕ->Z:=fun i=>((i:Z)+1)/N with hβ
 set U:=P.filter (fun p=>t < h p) with hU
 have hcountG:(P.filter (fun p=>t₀ < h p)).card<=U.card:=by
  refine Z2 (fun p hp=>?_);simp only[hU,mem_filter] at hp ⊢;exact ⟨hp.1,lt_of_le_of_lt htt0 hp.2⟩
 set m₀:=⌊δ*nP⌋₊ with hm₀
 have hm0U:m₀<=U.card:=by
  have h1:(m₀:Z)<=δ*nP:=Nat.floor_le (by positivity)
  have h2:δ*nP < U.card:=lt_of_lt_of_le e1 (by exact_mod_cast hcountG)
  exact_mod_cast (h1.trans h2.le)
 obtain ⟨T,hTU,hTcard,hTmin⟩:=iG U h hm0U;have hTP:T⊆P:=hTU.trans (filter_subset _ _)
 have hTdown:∀ p∈T,∀ r∈P,t < h r->h r < h p->r∈T:=by
  intro p hp r hr htr hrp
  by_contra hrT
  have:=hTmin p hp r (Z4 ⟨hr,htr⟩) hrT;linarith
 set C:ℕ->Set Pt:=fun i=>h ⁻¹' Icc (-t) t∩cT ⁻¹' Ico (α i) (β i) with hC
 have hCconv:∀ i,Convex Z (C i):=fun i=>
  ((convex_Icc _ _).affine_preimage h).inter ((convex_Ico _ _).affine_preimage cT)
 set W:ℕ->Z1 Pt:=fun i=>P.filter (·∈C i) with hW
 set V:ℕ->Z1 Pt:=fun i=>
  P.filter (fun p=>|h p|<=t/\α i-f<=p.1/\p.1<=β i+f) with hV
 have hmemW:∀ i p,p∈W i↔p∈P/\(-t<=h p/\h p<=t)/\(α i<=p.1/\p.1 < β i):=by
  intro i p
  simp only[hW,hC,mem_filter,mem_inter_iff,mem_preimage,mem_Icc,mem_Ico,
   fstA_apply]
 have hWisl:∀ i∈J,IsIsland P (W i):=fun i _=>(aF P).inter_convex (hCconv i)
 have hWdisj:(J:Set ℕ).PairwiseDisjoint W:=by
  intro i _ j _ hij;refine Finset.disjoint_left.mpr (fun p hpi hpj=>hij ?_);have h1:=((hmemW i p).mp hpi).2.2;have h2:=((hmemW j p).mp hpj).2.2;simp only[hα,hβ] at h1 h2;rcases lt_trichotomy i j with mu | qh | hgt
  · exfalso
    have:((i:Z)+1)/N<=(j:Z)/N:= by rw[div_le_div_iff_of_pos_right qs];exact_mod_cast mu
    linarith [h1.2,h2.1]
  · exact qh
  · exfalso
    have:((j:Z)+1)/N<=(i:Z)/N:= by rw[div_le_div_iff_of_pos_right qs];exact_mod_cast hgt
    linarith [h2.2,h1.1]
 have hWh:∀ i∈J,∀ q∈W i,|h q|<=t:=fun i _ q hq=>
  abs_le.mpr ((hmemW i q).mp hq).2.1
 have hWV:∀ i∈J,∀ q∈W i,∀ r∈P,|h r|<=t->|r.1-q.1|<=f->r∈V i:=by
  intro i _ q hq r hr hrt hrq;have qn:=((hmemW i q).mp hq).2.2;have:=abs_le.mp hrq
  exact Z4 ⟨hr,hrt,by linarith [qn.1],by linarith [qn.2]⟩
 have key:=fg hP h hts hτ2 hx hTP hTdown J W V hWisl hWdisj hWh hWV
 set T':=T.filter (fun p=>s < h p) with hT'
 set mid:=P.filter (fun p=>t < h p/\h p<=s) with m0
 have v9:(T.card:Z)<=δ*nP:=by rw[hTcard];exact Nat.floor_le (by positivity)
 have hTgt:δ*nP-1 < T.card:=by rw[hTcard];exact Nat.sub_one_lt_floor _
 have hTsplit:T.card<=T'.card+mid.card:=by
  rw[<-card_filter_add_card_filter_not (s:=T) (fun p=>s < h p)];refine Nat.add_le_add_left (Z2 (fun p hp=>?_)) _;simp only[mem_filter] at hp;have hpU:=hTU hp.1;simp only[hU,mem_filter] at hpU;rw[m0,mem_filter];exact ⟨hpU.1,hpU.2,not_lt.mp hp.2⟩
 have hT':δ*nP/2 < T'.card:=by
  have:(T.card:Z)<=T'.card+mid.card:=by exact_mod_cast hTsplit
  nlinarith
 have hWO:∀ i∈J,(P.filter (fun p=>(-t < h p/\h p < t)/\
   (i:Z)/N < p.1/\p.1 < ((i:Z)+1)/N)).card<=(W i).card:= by
  intro i _;refine Z2 (fun p hp=>?_);simp only[mem_filter] at hp;exact(hmemW i p).mpr ⟨hp.1,⟨hp.2.1.1.le,hp.2.1.2.le⟩,hp.2.2.1.le,hp.2.2.2⟩
 set sumW:=∑ i∈J,((W i).card:Z) with hsumW
 have hsumW_low:(7*a/16)*nP<=sumW:=by
  have h1:∑ i∈J,(c i-b)*nP<=sumW:=
   sum_le_sum (fun i hi=>(e2 i hi).le.trans (by exact_mod_cast hWO i hi))
  have h2:(a/2-J.card*b)*nP<=∑ i∈J,(c i-b)*nP:=by
   rw[<-sum_mul,sum_sub_distrib,sum_const,nsmul_eq_mul];gcongr
  nlinarith
 have hsumW_up:sumW<=nP:=by
  have:∑ i∈J,(W i).card<=P.card:= by
   rw[<-card_biUnion hWdisj];exact Z2 (Finset.biUnion_subset.mpr (fun i _=>filter_subset _ _))
  rw[hsumW,hnP];exact_mod_cast this
 have hfloor:(a/(4*M))*nP<=∑ i∈J,(((W i).card/M:ℕ):Z):=by
  have h1:sumW/M-J.card<=∑ i∈J,(((W i).card/M:ℕ):Z):=by
   calc sumW/M-J.card=∑ i∈J,(((W i).card:Z)/M-1):= by
         rw[sum_sub_distrib,<-sum_div,sum_const,nsmul_eq_mul,mul_one]
     _<=_:=sum_le_sum (fun i _=>jy _ _ hM)
  have h2:(J.card:Z)<=a*nP/(8*M):=by rw[le_div_iff₀ (by positivity)];nlinarith
  have h3:(7*a/16)*nP/M<=sumW/M:=by gcongr
  have h4:(a/(4*M))*nP+a*nP/(8*M)<=(7*a/16)*nP/M:=by
   have e:(a/(4*M))*nP+a*nP/(8*M)=(3*a/8)*nP/M:=by field_simp;ring
   rw[e]
   apply div_le_div_of_nonneg_right _ hMpos.le
   nlinarith
  linarith
 have hWV_sum:∑ i∈J,((W i).card:Z)*(V i).card<=ζ*nP*nP:=by
  calc ∑ i∈J,((W i).card:Z)*(V i).card<=∑ i∈J,((W i).card:Z)*(ζ*nP):=
        sum_le_sum (fun i hi=>by gcongr;exact(e3 i hi).le)
    _=sumW*(ζ*nP):=by rw[hsumW,sum_mul]
    _<=nP*(ζ*nP):=by gcongr
    _=ζ*nP*nP:=by ring
 have hk3:((k-3:ℕ):Z)<=K:=by rw[hK];exact_mod_cast Nat.sub_le k 3
 have keyR:(T'.card:Z)*∑ i∈J,(((W i).card/M:ℕ):Z)<=
   K*(δ*nP*(δ*nP))+K*(ζ*nP*nP):= by
  have h1:((T'.card*∑ i∈J,(W i).card/M:ℕ):Z)<=
    (((k-3)*(T.card*T.card)+(k-3)*∑ i∈J,(W i).card*(V i).card:ℕ) :
     Z):= by
   exact_mod_cast key
  rw[Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_sum,
   Nat.cast_sum] at h1
  simp only[Nat.cast_mul] at h1
  have h2:((k-3:ℕ):Z)*((T.card:Z)*T.card)<=K*(δ*nP*(δ*nP)):=by
   have h0:(0:Z)<=T.card:=Z6 _
   have:(T.card:Z)*T.card<=δ*nP*(δ*nP):=by gcongr
   exact mul_le_mul hk3 this (by positivity) hKpos.le
  have h3:((k-3:ℕ):Z)*∑ i∈J,((W i).card:Z)*(V i).card<=
    K*(ζ*nP*nP):=
   mul_le_mul hk3 hWV_sum (sum_nonneg (fun _ _=>by positivity)) hKpos.le
  linarith
 have x3:δ*nP/2*((a/(4*M))*nP)<=
   (T'.card:Z)*∑ i∈J,(((W i).card/M:ℕ):Z):=
  mul_le_mul hT'.le hfloor (by positivity) (Z6 _)
 have hδK:K*δ<=a/(64*M):=by
  calc K*δ<=K*(a/(64*K*M)):=by gcongr
    _=a/(64*M):=by field_simp
 have hζK:K*ζ=δ*a/(128*M):=by rw[hζ];field_simp
 have hfin:δ*nP/2*((a/(4*M))*nP)<=
   (δ*nP*nP)*(a/(64*M))+(δ*nP*nP)*(a/(128*M)):= by
  calc δ*nP/2*((a/(4*M))*nP)<=K*(δ*nP*(δ*nP))+K*(ζ*nP*nP):=
        x3.trans keyR
    _=(δ*nP*nP)*(K*δ)+nP*nP*(K*ζ):=by ring
    _<=(δ*nP*nP)*(a/(64*M))+nP*nP*(δ*a/(128*M)):= by rw[hζK];gcongr
    _=(δ*nP*nP)*(a/(64*M))+(δ*nP*nP)*(a/(128*M)):=by ring
 have hpos':0 < δ*nP*nP*(a/M):=by positivity
 have e5:δ*nP/2*((a/(4*M))*nP)=(δ*nP*nP*(a/M))/8:=by field_simp;ring
 have e6:(δ*nP*nP)*(a/(64*M))+(δ*nP*nP)*(a/(128*M)) =
   (δ*nP*nP*(a/M))*(3/128):= by
  field_simp;ring
 rw[e5,e6] at hfin;linarith
end MassOnLine
end BLBC
end
section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace BLBC
open scoped Classical
namespace MassOnLine
theorem ce {x:EReal}
  (h:∀ m:ℕ,((-b7 m:Z):EReal)<=x/\x<=((b7 m:Z):EReal)):x=0:= by
 induction x using EReal.rec with
 | bot=>exact absurd (h 0).1 (by simp)
 | top=>exact absurd (h 0).2 (by simp)
 | coe r=>
  have hr:∀ m,|r|<=b7 m:=fun m=>by
   obtain ⟨h1,h2⟩:=h m;rw[coe_le_coe_iff] at h1 h2;exact abs_le.mpr ⟨h1,h2⟩
  by_contra k5
  have hne':r≠0:=fun h0=>k5 (by simp[h0])
  obtain ⟨m,hm⟩:=db (abs_pos.mpr hne');exact absurd (hr m) (not_le.mpr hm)
theorem dp {α y c:Z} (hc:0 < c) (h:∀ m,α-c*b7 m<=y):α<=y:=by
 by_contra mu
 push Not at mu;obtain ⟨m,hm⟩:=db (div_pos (sub_pos.mpr mu) hc);have:=h m;rw[lt_div_iff₀ hc] at hm;linarith
theorem gv (a:Measure Z) [IsFiniteMeasure a] (hat:∀ x,a {x}=0) {ε:Z}
  (hε:0 < ε):∃ N:ℕ,0 < N/\∀ i:ℕ,i < N->
   (a (Icc ((i:Z)/N) (((i:Z)+1)/N))).toReal < ε:= by
 have hr:∀ x:Z,∃ r>0,a (closedBall x r) < ENNReal.ofReal ε:=by
  intro x;have ht:=tendsto_measure_cthickening_of_isCompact (μ:=a) (isCompact_singleton (x:=x));rw[hat x] at ht;have wc:=ht.eventually (gt_mem_nhds (ofReal_pos.mpr hε));obtain ⟨δ,hδ,hball⟩:=Metric.eventually_nhds_iff.mp wc
  refine ⟨δ/2,by positivity,?_⟩
  have:=hball (y:=δ/2)
   (by rw[Real.dist_eq,sub_zero,abs_of_pos (by positivity)];linarith)
  rwa[cthickening_singleton _ (by positivity)] at this
 choose r mt hrε using hr
 obtain ⟨δ,hδ,hleb⟩:=lebesgue_number_lemma_of_metric (s:=Icc (0:Z) 1)
  (c:=fun x=>ball x (r x)) isCompact_Icc (fun x=>isOpen_ball)
  (fun y _=>mem_iUnion.mpr ⟨y,mem_ball_self (mt y)⟩)
 obtain ⟨N,hN⟩:=exists_nat_one_div_lt hδ;refine ⟨N+1,Nat.succ_pos N,fun i hi=>?_⟩
 have hN1:(0:Z) < ((N+1:ℕ):Z):=by positivity
 have hi':(i:Z)+1<=((N+1:ℕ):Z):=by exact_mod_cast hi
 have hmem:(i:Z)/((N+1:ℕ):Z)∈Icc (0:Z) 1:=by
  refine ⟨by positivity,?_⟩
  rw[div_le_one hN1];linarith
 obtain ⟨x,hx⟩:=hleb _ hmem
 have kk:Icc ((i:Z)/((N+1:ℕ):Z)) (((i:Z)+1)/((N+1:ℕ):Z))⊆
   closedBall x (r x):= by
  intro y hy
  apply Metric.ball_subset_closedBall
  apply hx
  rw[mem_ball,Real.dist_eq]
  have wl:((i:Z)+1)/((N+1:ℕ):Z)-(i:Z)/((N+1:ℕ):Z) < δ:=by
   rw[<-sub_div,add_sub_cancel_left];push_cast;linarith
  rw[abs_lt];constructor <;> linarith [hy.1,hy.2]
 have:=(Zb kk).trans_lt (hrε x)
 exact(toReal_lt_toReal (Z7 _ _) ofReal_ne_top).mpr this |>.trans_le
  (le_of_eq (toReal_ofReal hε.le))
theorem dE {N:ℕ} (hN:0 < N) :
  Icc (0:Z) 1⊆⋃ i∈Finset.range N,Icc ((i:Z)/N) (((i:Z)+1)/N):= by
 intro x hx
 have qm:(0:Z) < N:=by exact_mod_cast hN
 set i:=min ⌊x*N⌋₊ (N-1) with hi
 have hiN:i < N:=by omega
 refine mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr hiN,?_,?_⟩
 · rw[div_le_iff₀ qm]
   calc (i:Z)<=⌊x*N⌋₊:=by exact_mod_cast min_le_left _ _
     _<=x*N:=Nat.floor_le (by nlinarith [hx.1])
 · rw[le_div_iff₀ qm]
   rcases le_or_gt ⌊x*N⌋₊ (N-1) with h | h
   · have:i=⌊x*N⌋₊:=min_eq_left h
     rw[this];exact(Nat.lt_floor_add_one _).le
   · have:i=N-1:=min_eq_right h.le
     rw[this]
     have:((N-1:ℕ):Z)+1=N:= by rw[Nat.cast_sub (by omega)];push_cast;ring
     rw[this];nlinarith [hx.2]
theorem iT (a:Measure Z) [IsFiniteMeasure a] {N:ℕ} (hN:0 < N) :
  ∑ i∈Finset.range N,a (Icc ((i:Z)/N) (((i:Z)+1)/N))<=2*a univ:= by
 have qm:(0:Z) < N:=by exact_mod_cast hN
 have q6:∀ i:ℕ,Icc ((i:Z)/N) (((i:Z)+1)/N) =
   Ico ((i:Z)/N) (((i:Z)+1)/N)∪{((i:Z)+1)/N}:= by
  intro i;rw[Ico_union_right];rw[div_le_div_iff_of_pos_right qm];linarith
 calc ∑ i∈Finset.range N,a (Icc ((i:Z)/N) (((i:Z)+1)/N))
     <=∑ i∈Finset.range N,(a (Ico ((i:Z)/N) (((i:Z)+1)/N))+
         a {((i:Z)+1)/N}):= by
       refine sum_le_sum (fun i _=>?_);rw[q6 i];exact measure_union_le _ _
   _=a (⋃ i∈Finset.range N,Ico ((i:Z)/N) (((i:Z)+1)/N))+
         a (⋃ i∈Finset.range N,({((i:Z)+1)/N}:Set Z)):= by
       rw[sum_add_distrib,measure_biUnion_finset,measure_biUnion_finset]
       · intro i _ j _ hij
         refine disjoint_singleton.mpr (fun h=>hij ?_);have:=(div_left_inj' qm.ne').mp h;exact_mod_cast (add_right_cancel this)
       · exact fun _ _=>Zd _
       · intro i _ j _ hij
         refine Set.disjoint_left.mpr (fun x hxi hxj=>hij ?_);rcases lt_trichotomy i j with h | h | h
         · have:((i:Z)+1)/N<=j/N:= by
             rw[div_le_div_iff_of_pos_right qm];exact_mod_cast h
           linarith [hxi.2,hxj.1]
         · exact h
         · have:((j:Z)+1)/N<=i/N:= by
             rw[div_le_div_iff_of_pos_right qm];exact_mod_cast h
           linarith [hxj.2,hxi.1]
       · exact fun _ _=>measurableSet_Ico
   _<=a univ+a univ:=add_le_add (Zb (subset_univ _)) (Zb (subset_univ _))
   _=2*a univ:=by rw[two_mul]
theorem f8 (b ρ':Measure Z) [IsFiniteMeasure b] [IsFiniteMeasure ρ']
  (hat:∀ x,ρ' {x}=0) (hsupp:ρ' (Icc 0 1)ᶜ=0) (hρ:b univ<=1)
  {ζ:Z} (hζ:0 < ζ) :
  ∃ (N:ℕ) (J:Z1 ℕ),0 < N/\J⊆Finset.range N/\
   (∀ i∈J,(b (Icc ((i:Z)/N) (((i:Z)+1)/N))).toReal < ζ)/\
   (ρ' univ).toReal/2<=∑ i∈J,(ρ' (Ioo ((i:Z)/N) (((i:Z)+1)/N))).toReal:= by
 set a:=(ρ' univ).toReal with ha
 have ha0:0<=a:=toReal_nonneg;rcases ha0.eq_or_lt with ha0' | hapos
 · refine ⟨1,∅,one_pos,empty_subset _,by simp,?_⟩
   rw[<-ha0'];simp
 obtain ⟨N,hN,hgrid⟩:=gv ρ' hat (ε:=a*ζ/4) (by positivity)
 set cell:ℕ->Set Z:=fun i=>Icc ((i:Z)/N) (((i:Z)+1)/N) with wa
 set J:=(Finset.range N).filter (fun i=>(b (cell i)).toReal < ζ) with hJ
 set B:=(Finset.range N).filter (fun i=>¬ (b (cell i)).toReal < ζ) with hB
 refine ⟨N,J,hN,filter_subset _ _,fun i hi=>(Z3 hi).2,?_⟩
 have hoc:∀ i:ℕ,(ρ' (Ioo ((i:Z)/N) (((i:Z)+1)/N))).toReal =
   (ρ' (cell i)).toReal:= by
  intro i;congr 1;refine le_antisymm (Zb Ioo_subset_Icc_self) ?_
  calc ρ' (cell i)<=ρ' (Ioo ((i:Z)/N) (((i:Z)+1)/N)∪
        ({(i:Z)/N}∪{((i:Z)+1)/N})):= by
        refine Zb (fun x hx=>?_);rcases eq_or_lt_of_le hx.1 with h | h
        · exact Or.inr (Or.inl h.symm)
        rcases eq_or_lt_of_le hx.2 with h' | h'
        · exact Or.inr (Or.inr h')
        exact Or.inl ⟨h,h'⟩
    _<=ρ' (Ioo ((i:Z)/N) (((i:Z)+1)/N))+
        (ρ' {(i:Z)/N} + ρ' {((i:Z)+1)/N}):=
        (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
    _=_:=by rw[hat,hat];simp
 have v8:a<=∑ i∈Finset.range N,(ρ' (cell i)).toReal:=by
  have h1:ρ' univ=ρ' (Icc 0 1):=by rw[<-measure_add_measure_compl (s:=Icc (0:Z) 1) measurableSet_Icc,hsupp,add_zero]
  have h2:ρ' (Icc 0 1)<=∑ i∈Finset.range N,ρ' (cell i):=
   (Zb (dE hN)).trans (measure_biUnion_finset_le _ _)
  rw[ha,h1,<-ENNReal.toReal_sum (fun i _=>Z7 _ _)];exact toReal_mono (ENNReal.sum_ne_top.mpr (fun i _=>Z7 _ _)) h2
 have hBcard:ζ*B.card<=2:=by
  have h1:∑ i∈B,(b (cell i)).toReal<=2:=by
   have hs:=iT b hN
   have hle2:∑ i∈Finset.range N,b (cell i)<=2:=hs.trans (by
    calc 2*b univ<=2*1:=by gcongr
      _=2:=mul_one 2)
   calc ∑ i∈B,(b (cell i)).toReal<=∑ i∈Finset.range N,(b (cell i)).toReal:=
         sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
           (fun _ _ _=>toReal_nonneg)
     _=(∑ i∈Finset.range N,b (cell i)).toReal:=
         (ENNReal.toReal_sum (fun i _=>Z7 _ _)).symm
     _<=(2:ℝ≥0∞).toReal:=toReal_mono (by norm_num) hle2
     _=2:=by norm_num
  calc ζ*B.card=∑ _i∈B,ζ:=by rw[sum_const,nsmul_eq_mul,mul_comm]
    _<=∑ i∈B,(b (cell i)).toReal:=
        sum_le_sum (fun i hi=>not_lt.mp (Z3 hi).2)
    _<=2:=h1
 have hBmass:∑ i∈B,(ρ' (cell i)).toReal<=a/2:=by
  calc ∑ i∈B,(ρ' (cell i)).toReal<=∑ _i∈B,a*ζ/4:=
        sum_le_sum (fun i hi=>(hgrid i (Finset.mem_range.mp
          (Z3 hi).1)).le)
    _=B.card*(a*ζ/4):=by rw[sum_const,nsmul_eq_mul]
    _<=a/2:=by nlinarith
 have vr:=Finset.sum_filter_add_sum_filter_not (Finset.range N)
  (fun i=>(b (cell i)).toReal < ζ) (fun i=>(ρ' (cell i)).toReal)
 rw[<-hJ,<-hB] at vr
 simp_rw [hoc]
 linarith
set_option maxHeartbeats 4000000 in
theorem dn {k M:ℕ} (hk:4<=k) (hM:1<=M) (S:FSeq k M)
  (hx:∀ n,∀ p∈S.P n,p.1∈Icc (0:Z) 1)
  {lam:PM (Z×EReal)}
  (w6:Tendsto (fun n=>ac a8 (S.P n) (S.nonempty n)) atTop (𝓝 lam))
  (h:Pt →ᵃ[Z] Z) (H:Z×EReal->EReal) (hH:Continuous H)
  (hHh:∀ p,H (a8 p)=((h p:Z):EReal))
  (hfib:∀ x:Z,{z:Z×EReal | H z=0/\z.1=x}.Subsingleton)
  (hL:o (lam:Measure (Z×EReal)) {z | H z=0}≠0) :
  (lam:Measure (Z×EReal)) {z | 0 < H z}=0:= by
 by_contra mv
 set lm:Measure (Z×EReal):=(lam:Measure (Z×EReal)) with hlm
 have hlim':Tendsto (fun n=>ac ((fun _=>a8) n) (S.P n) (S.nonempty n)) atTop
   (𝓝 lam):=w6
 obtain ⟨t₀,ht₀,hc1⟩:∃ t₀:Z,0 < t₀/\lm {z | ((t₀:Z):EReal) < H z}≠0:= by
  by_contra hall
  push Not at hall
  apply mv
  have kk:{z | 0 < H z}⊆⋃ m:ℕ,{z | ((b7 m:Z):EReal) < H z}:=by
   intro z hz;obtain ⟨r,mt,hrz⟩:=EReal.lt_iff_exists_real_btwn.mp hz
   have hr0':0 < r:=by exact_mod_cast mt
   obtain ⟨m,hm⟩:=db hr0';exact mem_iUnion.mpr ⟨m,lt_trans (coe_lt_coe_iff.mpr hm) hrz⟩
  exact Za kk (measure_iUnion_null (fun m=>hall _ (cq m)))
 set c₁:=(lm {z | ((t₀:Z):EReal) < H z}).toReal with hc₁def
 have hc₁pos:0 < c₁:=toReal_pos hc1 (Z7 _ _)
 set Z0_:Set (Z×EReal):={z | H z=0} with hZ
 have hZc:IsClosed Z0_:=isClosed_eq hH Ze
 have:IsFiniteMeasure (o lm):=by unfold o;infer_instance
 set f:Measure Z:=(lm.restrict Z0_).map Prod.fst with hρ
 set ρ':Measure Z:=((o lm).restrict Z0_).map Prod.fst with hρ'
 have hρapp:∀ s:Set Z,MeasurableSet s->f s=lm (Prod.fst ⁻¹' s∩Z0_):=by
  intro s hs;rw[hρ,Measure.map_apply measurable_fst hs,Measure.restrict_apply (measurable_fst hs)]
 have hρ'app:∀ s:Set Z,MeasurableSet s->ρ' s=o lm (Prod.fst ⁻¹' s∩Z0_):=by
  intro s hs;rw[hρ',Measure.map_apply measurable_fst hs,Measure.restrict_apply (measurable_fst hs)]
 have hρ'at:∀ x,ρ' {x}=0:=by
  intro x;rw[hρ'app _ (Zd x)]
  have kk:Prod.fst ⁻¹' {x}∩Z0_⊆{z:Z×EReal | H z=0/\z.1=x}:=
   fun z hz=>⟨hz.2,hz.1⟩
  rcases (hfib x).eq_empty_or_singleton with he | ⟨z0,hz0⟩
  · rw[he] at kk;exact Za kk measure_empty
  · rw[hz0] at kk;exact Za kk (cd _ _)
 have hF:IsClosed (Prod.fst ⁻¹' Icc (0:Z) 1:Set (Z×EReal)):=
  isClosed_Icc.preimage continuous_fst
 have hlamF:lm (Prod.fst ⁻¹' Icc (0:Z) 1)ᶜ=0:=
  bQ hlim' hF
   (Eventually.of_forall fun n p hp=>hx n p hp)
 have hsupp:ρ' (Icc 0 1)ᶜ=0:=by
  rw[hρ'app _ measurableSet_Icc.compl];refine Za inter_subset_left ?_
  exact le_antisymm ((Measure.le_iff'.mp (aZ lm) _).trans (le_of_eq hlamF))
   zero_le
 have hρ1:f univ<=1:=by
  rw[hρapp _ MeasurableSet.univ];exact prob_le_one
 set a:=(ρ' univ).toReal with ha
 have hapos:0 < a:=by
  rw[ha,hρ'app _ MeasurableSet.univ,preimage_univ,univ_inter];exact toReal_pos hL (Z7 _ _)
 set K:Z:=(k:Z) with hK
 have hKpos:0 < K:=by rw[hK];exact_mod_cast (show 0 < k by omega)
 have hMpos:(0:Z) < M:=by exact_mod_cast (show 0 < M by omega)
 set δ:=min (c₁/2) (a/(64*K*M)) with hδ
 have hδpos:0 < δ:=lt_min (by positivity) (by positivity)
 have hδc:δ < c₁:=lt_of_le_of_lt (min_le_left _ _) (by linarith)
 have hδa:δ<=a/(64*K*M):=min_le_right _ _
 set ζ:=δ*a/(128*K*M) with hζ
 have hζpos:0 < ζ:=by positivity
 obtain ⟨N,J,hN,-,hJsmall,hJmass⟩:=f8 f ρ' hρ'at hsupp hρ1 hζpos
 have qs:(0:Z) < N:=by exact_mod_cast hN
 set α:ℕ->Z:=fun i=>(i:Z)/N with hα
 set β:ℕ->Z:=fun i=>((i:Z)+1)/N with hβ
 set As:ℕ->Set (Z×EReal):=fun m=>
  H ⁻¹' Icc (((-(b7 m) ^ 2:Z)):EReal) ((b7 m:Z):EReal) with mo
 set Vs:ℕ->ℕ->Set (Z×EReal):=fun i m=>
  H ⁻¹' Icc (((-(b7 m) ^ 2:Z)):EReal) (((b7 m) ^ 2:Z):EReal)∩
   Prod.fst ⁻¹' Icc (α i-4*b7 m) (β i+4*b7 m) with hVs
 have hsq_le:∀ m,(b7 m) ^ 2<=b7 m:=fun m=>by have:=cV m;have:=cq m;nlinarith
 have hAs_closed:∀ m,IsClosed (As m):=fun m=>isClosed_Icc.preimage hH
 have hVs_closed:∀ i m,IsClosed (Vs i m):=fun i m=>
  (isClosed_Icc.preimage hH).inter (isClosed_Icc.preimage continuous_fst)
 have hsq_anti:Antitone (fun m=>(b7 m) ^ 2):=fun m m' hmm'=>by
  have:=gw hmm';have:=cq m';simp only;nlinarith
 have hAs_anti:Antitone As:=by
  intro m m' hmm' z hz;simp only[mo,mem_preimage,mem_Icc] at hz ⊢;refine ⟨le_trans ?_ hz.1,hz.2.trans ?_⟩
  · exact coe_le_coe_iff.mpr (by have:=hsq_anti hmm';simp only at this;linarith)
  · exact coe_le_coe_iff.mpr (gw hmm')
 have hVs_anti:∀ i,Antitone (Vs i):=by
  intro i m m' hmm' z hz;simp only[hVs,mem_inter_iff,mem_preimage,mem_Icc] at hz ⊢;have h1:=hsq_anti hmm';have h2:=gw hmm';simp only at h1
  refine ⟨⟨le_trans ?_ hz.1.1,hz.1.2.trans ?_⟩,⟨by linarith [hz.2.1],by linarith [hz.2.2]⟩⟩
  · exact coe_le_coe_iff.mpr (by linarith)
  · exact coe_le_coe_iff.mpr h1
 have hAs_inter:(⋂ m,As m)=Z0_:=by
  ext z;simp only[mo,mem_iInter,mem_preimage,mem_Icc,hZ,Zc];constructor
  · intro hz
    refine ce (fun m=>⟨le_trans ?_ (hz m).1,(hz m).2⟩)
    exact coe_le_coe_iff.mpr (by linarith [hsq_le m])
  · intro hz m
    rw[hz]
    exact ⟨EReal.coe_nonpos.mpr (by nlinarith [cq m]),
     EReal.coe_nonneg.mpr (cq m).le⟩
 have hVs_inter:∀ i,(⋂ m,Vs i m)=Prod.fst ⁻¹' Icc (α i) (β i)∩Z0_:=by
  intro i;ext z;simp only[hVs,mem_iInter,mem_inter_iff,mem_preimage,mem_Icc,hZ,Zc];constructor
  · intro hz
    refine ⟨⟨?_,?_⟩,ce (fun m=>⟨le_trans ?_ (hz m).1.1,
     (hz m).1.2.trans ?_⟩)⟩
    · exact dp (c:=4) (by norm_num) (fun m=>(hz m).2.1)
    · have:=dp (α:=-β i) (y:=-z.1) (c:=4) (by norm_num)
       (fun m=>by linarith [(hz m).2.2])
      linarith
    · exact coe_le_coe_iff.mpr (by linarith [hsq_le m])
    · exact coe_le_coe_iff.mpr (hsq_le m)
  · rintro ⟨⟨h1,h2⟩,hz⟩ m
    rw[hz];have:=cq m
    exact ⟨⟨EReal.coe_nonpos.mpr (by nlinarith),EReal.coe_nonneg.mpr (by positivity)⟩,
     by linarith,by linarith⟩
 have hA_ev:∀ᶠ m in atTop,lm (As m) < lm Z0_+ENNReal.ofReal (δ/8):=by
  have ht:=tendsto_measure_iInter_atTop (μ:=lm)
   (fun m=>(hAs_closed m).measurableSet.nullMeasurableSet) hAs_anti
   ⟨0,Z7 _ _⟩
  rw[hAs_inter] at ht
  exact ht.eventually (gt_mem_nhds (ENNReal.lt_add_right (Z7 _ _)
   (ofReal_pos.mpr (by positivity)).ne'))
 have hV_ev:∀ i∈J,∀ᶠ m in atTop,lm (Vs i m) < ENNReal.ofReal ζ:=by
  intro i hi
  have ht:=tendsto_measure_iInter_atTop (μ:=lm)
   (fun m=>(hVs_closed i m).measurableSet.nullMeasurableSet) (hVs_anti i)
   ⟨0,Z7 _ _⟩
  rw[hVs_inter i] at ht;refine ht.eventually (gt_mem_nhds ?_);rw[<-hρapp _ measurableSet_Icc];exact(ENNReal.lt_ofReal_iff_toReal_lt (Z7 _ _)).mpr (hJsmall i hi)
 have ht_ev:∀ᶠ m in atTop,b7 m < t₀:=b6 ht₀
 obtain ⟨m,hAm,htm,hVm⟩:=
  (hA_ev.and (ht_ev.and ((eventually_all_finset J).mpr hV_ev))).exists
 set e:=b7 m with he
 have hepos:0 < e:=cq m;have hehalf:e<=1/2:=cV m
 set t:=e ^ 2 with ht
 set s:=e with hs
 set g:=4*e with hτ
 have htpos:0 < t:=by positivity
 have hts:t < s:=by rw[ht,hs];nlinarith
 have htt0:t<=t₀:=by rw[ht];nlinarith
 have hτ2:2*t<=g*(s-t):=by rw[ht,hs,hτ];nlinarith
 set G0:Set (Z×EReal):={z | ((t₀:Z):EReal) < H z} with hG0
 set O:ℕ->Set (Z×EReal):=fun i=>
  H ⁻¹' Ioo ((-t:Z):EReal) ((t:Z):EReal)∩Prod.fst ⁻¹' Ioo (α i) (β i) with hO
 set Bo:Set (Z×EReal):=H ⁻¹' Ioo ((-t:Z):EReal) ((t:Z):EReal) with hBo
 have hG₀open:IsOpen G0:=isOpen_lt Ze hH
 have hOopen:∀ i,IsOpen (O i):=fun i=>
  (isOpen_Ioo.preimage hH).inter (isOpen_Ioo.preimage continuous_fst)
 have hBoopen:IsOpen Bo:=isOpen_Ioo.preimage hH
 have hZBo:Z0_⊆Bo:=by
  intro z hz;simp only[hZ,Zc] at hz;simp only[hBo,mem_preimage,mem_Ioo,hz]
  exact ⟨EReal.coe_neg'.mpr (by linarith),EReal.coe_pos.mpr htpos⟩
 have hOρ':∀ i,(ρ' (Ioo (α i) (β i))).toReal<=(lm (O i)).toReal:=by
  intro i;rw[hρ'app _ measurableSet_Ioo];refine toReal_mono (Z7 _ _) ?_;refine(Measure.le_iff'.mp (aZ lm) _).trans (Zb ?_)
  rintro z ⟨ko,wk⟩
  exact ⟨hZBo wk,ko⟩
 set b:=min (δ/16) (a/(16*((J.card:Z)+1))) with hη
 have hηpos:0 < b:=lt_min (by positivity) (by positivity)
 have hη1:b<=δ/16:=min_le_left _ _
 have hη2:(J.card:Z)*b<=a/16:=by
  have:b<=a/(16*((J.card:Z)+1)):=min_le_right _ _;have xq:(0:Z)<=J.card:=Z6 _
  calc (J.card:Z)*b<=J.card*(a/(16*((J.card:Z)+1))):=by gcongr
    _<=a/16:= by
      rw[mul_div_assoc',div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
 obtain ⟨N₀,hN₀⟩:=exists_nat_gt (max (4/δ) (8*M*((J.card:Z)+1)/a));have E1:=ad hlim' hG₀open (r:=δ) hδc
 have E2:∀ᶠ n in atTop,∀ i∈J,((lm (O i)).toReal-b)*(S.P n).card <
   aa a8 (S.P n) (O i):=
  (eventually_all_finset J).mpr (fun i _=>
   ad hlim' (hOopen i) (by linarith))
 have E3:∀ᶠ n in atTop,∀ i∈J,(aa a8 (S.P n) (Vs i m):Z) < ζ*(S.P n).card:=
  (eventually_all_finset J).mpr (fun i hi=>
   af hlim' (hVs_closed i m)
    ((toReal_lt_toReal (Z7 _ _) ofReal_ne_top).mpr (hVm i hi)
     |>.trans_le (le_of_eq (toReal_ofReal hζpos.le))))
 have E4:=af hlim' (hAs_closed m)
  (r:=(lm (As m)).toReal+b) (by linarith)
 have E5:=ad hlim' hBoopen
  (r:=(lm Bo).toReal-b) (by linarith)
 have E6:∀ᶠ n in atTop,N₀<=(S.P n).card:=S.card_tendsto.eventually_ge_atTop N₀
 obtain ⟨n,e1,e2,e3,e4,e5,e6⟩:=
  (E1.and (E2.and (E3.and (E4.and (E5.and E6))))).exists
 set P:=S.P n with hPdef
 have vd:δ*P.card < (P.filter (fun p=>t₀ < h p)).card:=by
  rw[<-aI a8 P G0 _ (fun p _=>by simp only[hG0,Zc,hHh,coe_lt_coe_iff])]
  exact e1
 have ve:∀ i∈J,((lm (O i)).toReal-b)*P.card < (P.filter (fun p=>(-t < h p/\h p < t)/\
   (i:Z)/N < p.1/\p.1 < ((i:Z)+1)/N)).card:= by
  intro i hi
  rw[<-aI a8 P (O i) _ (fun p _=>by
   simp only[hO,hBo,hα,hβ,mem_inter_iff,mem_preimage,mem_Ioo,hHh,coe_lt_coe_iff,
    jf])]
  exact e2 i hi
 have vf:∀ i∈J,((P.filter (fun p=>|h p|<=t/\(i:Z)/N-g<=p.1/\
   p.1<=((i:Z)+1)/N+g)).card:Z) < δ*a/(128*k*M)*P.card:= by
  intro i hi
  rw[<-aI a8 P (Vs i m) _ (fun p _=>by
   simp only[hVs,hα,hβ,mem_inter_iff,mem_preimage,mem_Icc,hHh,coe_le_coe_iff,
    jf,abs_le]
   constructor
   · rintro ⟨⟨h1,h2⟩,h3,h4⟩;exact ⟨⟨h1,h2⟩,h3,h4⟩
   · rintro ⟨⟨h1,h2⟩,h3,h4⟩;exact ⟨⟨h1,h2⟩,h3,h4⟩)]
  exact e3 i hi
 set Mid:Set (Z×EReal):=H ⁻¹' Ioc ((t:Z):EReal) ((s:Z):EReal) with hMid
 have hMidcount:aa a8 P Mid=(P.filter (fun p=>t < h p/\h p<=s)).card:=
  aI _ _ _ _ (fun p _=>by simp only[hMid,mem_preimage,mem_Ioc,hHh,coe_lt_coe_iff,coe_le_coe_iff])
 have hBoMid:aa a8 P Bo+aa a8 P Mid<=aa a8 P (As m):=by
  rw[<-iK]
  · refine bI _ _ (fun z hz=>?_)
    have hst':((-t:Z):EReal)<=((t:Z):EReal):=
     coe_le_coe_iff.mpr (by linarith)
    have hts'':((t:Z):EReal)<=((s:Z):EReal):=coe_le_coe_iff.mpr hts.le;simp only[mo,mem_preimage,mem_Icc];rcases hz with hz | hz
    · simp only[hBo,mem_preimage,mem_Ioo] at hz
      exact ⟨hz.1.le,hz.2.le.trans hts''⟩
    · simp only[hMid,mem_preimage,mem_Ioc] at hz
      exact ⟨hst'.trans hz.1.le,hz.2⟩
  · refine Set.disjoint_left.mpr (fun z ko wk=>?_)
    simp only[hBo,hMid,mem_preimage,mem_Ioo,mem_Ioc] at ko wk;exact absurd (ko.2.trans wk.1) (lt_irrefl _)
 have hAZ:(lm (As m)).toReal < (lm Z0_).toReal+δ/8:=by
  have:=(toReal_lt_toReal (Z7 _ _)
   (ENNReal.add_ne_top.mpr ⟨Z7 _ _,ofReal_ne_top⟩)).mpr hAm
  rwa[toReal_add (Z7 _ _) ofReal_ne_top,
   toReal_ofReal (by positivity)] at this
 have hBZ:(lm Z0_).toReal<=(lm Bo).toReal:=
  toReal_mono (Z7 _ _) (Zb hZBo)
 have vg:((P.filter (fun p=>t < h p/\h p<=s)).card:Z) < (δ/8+2*b)*P.card:=by
  have h1:(aa a8 P Bo:Z)+(P.filter (fun p=>t < h p/\h p<=s)).card<=
    aa a8 P (As m):= by
   rw[<-hMidcount];exact_mod_cast hBoMid
  have hPc:(0:Z)<=P.card:=Z6 _
  have h2:((lm (As m)).toReal+b)*P.card<=((lm Z0_).toReal+δ/8+b)*P.card:=by gcongr
  have h3:((lm Z0_).toReal-b)*P.card<=((lm Bo).toReal-b)*P.card:=by gcongr
  have e4'':(aa a8 P (As m):Z) < ((lm (As m)).toReal+b)*P.card:=e4;have e5'':((lm Bo).toReal-b)*P.card < aa a8 P Bo:=e5;nlinarith
 have hN₀':max (4/δ) (8*M*((J.card:Z)+1)/a) < P.card:=
  lt_of_lt_of_le hN₀ (by exact_mod_cast e6)
 have xf:4 < δ*P.card:=by
  have:=lt_of_le_of_lt (le_max_left _ _) hN₀';rw[div_lt_iff₀ hδpos] at this;linarith
 have xg:8*M*((J.card:Z)+1) < a*P.card:=by
  have:=lt_of_le_of_lt (le_max_right _ _) hN₀';rw[div_lt_iff₀ hapos] at this;linarith
 have hc:a/2<=∑ i∈J,(lm (O i)).toReal:=
  hJmass.trans (sum_le_sum (fun i _=>hOρ' i))
 exact eY hk hM (S.inF n) (hx n) h hN J (fun i=>(lm (O i)).toReal) hts hτ2
  htt0 hδpos hapos hδa hη1 hη2 hc xf xg vd ve vf vg
end MassOnLine
end BLBC
end
section
open MeasureTheory Set Filter Topology
namespace BLBC
open scoped Classical
namespace MassOnLine
theorem en {y:EReal} {c:Z} :
  y+(c:EReal)=0↔y=((-c:Z):EReal):= by
 induction y using EReal.rec with
 | bot=>exact ⟨fun h=>by simp at h,fun h=>absurd h (EReal.bot_ne_coe _)⟩
 | top=>exact ⟨fun h=>by simp at h,fun h=>absurd h (EReal.top_ne_coe _)⟩
 | coe r=>
  rw[<-EReal.coe_add,EReal.coe_eq_zero,coe_eq_coe_iff];constructor <;> intro h <;> linarith
noncomputable def c8 (a b:Z):Pt →ᵃ[Z] Z:=
 (LinearMap.snd Z Z Z-a • LinearMap.fst Z Z Z).toAffineMap+AffineMap.const Z Pt (-b)
theorem gr (a b:Z) (p:Pt):c8 a b p=p.2-(a*p.1+b):=by
 simp[c8];ring
noncomputable def dK (a b:Z) (z:Z×EReal):EReal:=
 z.2+((-(a*z.1+b):Z):EReal)
theorem dP (a b:Z):Continuous (dK a b):=by
 have hc:Continuous (fun z:Z×EReal=>(z.2,((-(a*z.1+b):Z):EReal))):=
  continuous_snd.prodMk (continuous_coe_real_ereal.comp (by fun_prop))
 refine continuous_iff_continuousAt.mpr (fun z=>?_)
 show ContinuousAt ((fun p:EReal×EReal=>p.1+p.2) ∘
  (fun z:Z×EReal=>(z.2,((-(a*z.1+b):Z):EReal)))) z
 exact(EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _))
  (Or.inr (EReal.coe_ne_top _))).comp hc.continuousAt
theorem dv (a b:Z) (z:Z×EReal) :
  dK a b z=0↔z.2=((a*z.1+b:Z):EReal):= by
 rw[dK,en,neg_neg]
theorem ij (a b:Z) (p:Pt) :
  dK a b (a8 p)=((c8 a b p:Z):EReal):= by
 rw[dK,gr,a8,<-EReal.coe_add];rfl
theorem fa {R:Z} (hR:0 < R) {L:Set Pt} (hL:IsLine L) :
  ∃ (A:Pt ≃ᵃ[Z] Pt) (a b:Z),(∀ p∈bp R,(A p).1∈Icc (0:Z) 1)/\
   ∀ p,p∈L↔(A p).2=a*(A p).1+b:= by
 obtain ⟨a',b',c',vz,rfl⟩:=hL
 have hR2:(2*R)≠0:=by positivity
 by_cases hb:b'=0
 · have ha:a'≠0:= by
    rintro rfl;exact vz (by rw[hb])
   have hdet:(0:Z)*0-1/(2*R)*1≠0:=by
    simp only[zero_mul,zero_sub,mul_one,neg_ne_zero,one_div,ne_eq,inv_eq_zero];exact hR2
   refine ⟨(a5 0 (1/(2*R)) 1 0 hdet).toAffineEquiv.trans
    (constVAdd Z Pt ((1/2:Z),(0:Z))),0,c'/a',?_,?_⟩
   · rintro p ⟨-,hp2⟩
     simp only[AffineEquiv.trans_apply,coe_toAffineEquiv,mat2Equiv_apply,
      constVAdd_apply,vadd_eq_add,Prod.fst_add]
     obtain ⟨h1,h2⟩:=hp2;constructor
     · have:0<=(p.2+R)/(2*R):=div_nonneg (by linarith) (by positivity)
       have e:(1/2:Z)+(0*p.1+1/(2*R)*p.2)=(p.2+R)/(2*R):=by field_simp;ring
       linarith
     · have:(p.2+R)/(2*R)<=1:=by rw[div_le_one (by positivity)];linarith
       have e:(1/2:Z)+(0*p.1+1/(2*R)*p.2)=(p.2+R)/(2*R):=by field_simp;ring
       linarith
   · intro p
     simp only[Zc,AffineEquiv.trans_apply,coe_toAffineEquiv,
      mat2Equiv_apply,constVAdd_apply,vadd_eq_add,Prod.snd_add,hb]
     constructor
     · intro h;field_simp;linarith
     · intro h;field_simp at h;linarith
 · have hdet:1/(2*R)*1-0*0≠(0:Z):= by
    simp only[mul_one,mul_zero,sub_zero,one_div,ne_eq,inv_eq_zero];exact hR2
   refine ⟨(a5 (1/(2*R)) 0 0 1 hdet).toAffineEquiv.trans
    (constVAdd Z Pt ((1/2:Z),(0:Z))),-2*R*a'/b',
    (c'+a'*R)/b',?_,?_⟩
   · rintro p ⟨hp1,-⟩
     simp only[AffineEquiv.trans_apply,coe_toAffineEquiv,mat2Equiv_apply,
      constVAdd_apply,vadd_eq_add,Prod.fst_add]
     obtain ⟨h1,h2⟩:=hp1
     have e:(1/2:Z)+(1/(2*R)*p.1+0*p.2)=(p.1+R)/(2*R):=by field_simp;ring
     rw[e]
     exact ⟨div_nonneg (by linarith) (by positivity),
      by rw[div_le_one (by positivity)];linarith⟩
   · intro p
     simp only[Zc,AffineEquiv.trans_apply,coe_toAffineEquiv,
      mat2Equiv_apply,constVAdd_apply,vadd_eq_add,Prod.snd_add,Prod.fst_add]
     constructor
     · intro h;field_simp;linear_combination h
     · intro h;field_simp at h;linear_combination h
end MassOnLine
open MassOnLine
theorem fZ {k M:ℕ} (hk:4<=k) (hM:1<=M) (S:FSeq k M)
  (hx:∀ n,∀ p∈S.P n,p.1∈Icc (0:Z) 1)
  {lam:PM (Z×EReal)}
  (w6:Tendsto (fun n=>ac a8 (S.P n) (S.nonempty n)) atTop (𝓝 lam))
  (a b:Z)
  (hL:o (lam:Measure (Z×EReal))
   {z | z.2=((a*z.1+b:Z):EReal)}≠0) :
  (lam:Measure (Z×EReal)) {z | z.2≠((a*z.1+b:Z):EReal)}=0:= by
 have hfib:∀ x:Z,{z:Z×EReal | dK a b z=0/\z.1=x}.Subsingleton:=by
  rintro x z ⟨hz,ko⟩ z' ⟨x1,hz1'⟩
  rw[dv] at hz x1
  exact Prod.ext (ko.trans hz1'.symm) (by rw[hz,x1,ko,hz1'])
 have hset:{z:Z×EReal | dK a b z=0}={z | z.2=((a*z.1+b:Z):EReal)}:=by ext z;exact dv a b z
 have hL':o (lam:Measure (Z×EReal)) {z | dK a b z=0}≠0:=by rwa[hset]
 have h1:=dn hk hM S hx w6 (c8 a b) (dK a b) (dP a b)
  (ij a b) hfib hL'
 have hset':{z:Z×EReal | -dK a b z=0}={z | dK a b z=0}:=by ext z;simp only[Zc,EReal.neg_eq_zero_iff]
 have h2:=dn hk hM S hx w6 (-c8 a b) (fun z=>-dK a b z)
  (continuous_neg.comp (dP a b))
  (fun p=>by simp[ij])
  (fun x=>by
   simp only[EReal.neg_eq_zero_iff];exact hfib x)
  (by rwa[hset'])
 refine Za (fun z hz=>?_) (measure_union_null h1 h2);have k5:dK a b z≠0:=fun h0=>hz ((dv a b z).mp h0);rcases lt_or_gt_of_ne k5 with mu | hgt
 · exact Or.inr (EReal.neg_pos.mpr mu)
 · exact Or.inl hgt
theorem bi {k M:ℕ} (hk:4<=k) (hM:1<=M) (S:FSeq k M) (R:Z)
  (xt:∀ n,(S.P n:Set Pt)⊆bp R) {μ:PM Pt}
  (w6:Tendsto (fun n=>ac id (S.P n) (S.nonempty n)) atTop (𝓝 μ))
  {L:Set Pt} (hL:IsLine L) (mv:o (μ:Measure Pt) L≠0) :
  (μ:Measure Pt) Lᶜ=0:= by
 have hR:0 < R:=by
  by_contra hR
  push Not at hR;obtain ⟨n,hn⟩:=(S.card_tendsto.eventually_ge_atTop 2).exists
  have kk:S.P n⊆{((0:Z),(0:Z))}:=by
   intro p hp;obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩:=xt n hp
   have:p=(0,0):=Prod.ext (by linarith) (by linarith)
   simp[this]
  have:=Z2 kk;simp at this;omega
 obtain ⟨A,a,b,hAsq,hAL⟩:=fa hR hL
 set S':=S.image A with hS'
 have kw:∀ n,∀ p∈S'.P n,p.1∈Icc (0:Z) 1:=by
  intro n p hp;obtain ⟨q,hq,rfl⟩:=Z5 hp;exact hAsq q (xt n hq)
 set g:Pt->Z×EReal:=a8 ∘ A with hg
 have hgc:Continuous g:=bY.comp (continuous_of_finiteDimensional
  (A:Pt →ᵃ[Z] Pt))
 have hginj:Injective g:=by
  intro p q hpq;have h1:=congrArg Prod.fst hpq;have h2:=congrArg Prod.snd hpq;simp only[hg,Function.comp_apply,a8,coe_eq_coe_iff] at h1 h2;exact A.injective (Prod.ext h1 h2)
 have hlim':Tendsto (fun n=>ac a8 (S'.P n) (S'.nonempty n)) atTop
   (𝓝 (μ.map hgc.measurable.aemeasurable)):= by
  have:=ax w6 hgc;refine this.congr (fun n=>?_);exact(aH a8 A.injective.injOn (S.nonempty n) (S'.nonempty n)).symm
 set G:Set (Z×EReal):={z | z.2=((a*z.1+b:Z):EReal)} with hGdef
 have hGc:IsClosed G:=isClosed_eq continuous_snd
  (continuous_coe_real_ereal.comp (by fun_prop))
 have hpre:g ⁻¹' G=L:=by
  ext p
  simp only[hGdef,hg,mem_preimage,Function.comp_apply,Zc,a8,
   coe_eq_coe_iff]
  exact(hAL p).symm
 have hL':o ((μ.map hgc.measurable.aemeasurable:PM (Z×EReal)):Measure (Z×EReal))
   {z | z.2=((a*z.1+b:Z):EReal)}≠0:= by
  rw[ProbabilityMeasure.toMeasure_map _ _,bz _ hgc.measurable hginj
   hGc.measurableSet,hpre]
  exact mv
 have key:=fZ hk hM S' kw hlim' a b hL'
 have hm:MeasurableSet {z:Z×EReal | z.2≠((a*z.1+b:Z):EReal)}:=
  hGc.measurableSet.compl
 rw[ProbabilityMeasure.toMeasure_map _ _,Measure.map_apply hgc.measurable hm] at key
 have:g ⁻¹' {z:Z×EReal | z.2≠((a*z.1+b:Z):EReal)}=Lᶜ:= by rw[<-hpre];rfl
 rwa[this] at key
end BLBC
end
section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace BLBC
open scoped Classical
namespace PlanarAtom
theorem gN (A:Pt ≃ᵃ[Z] Pt) {L:Set Pt} (hL:IsLine L):IsLine (A ⁻¹' L):=by
 obtain ⟨a,b,c,vz,rfl⟩:=hL
 set f:Pt →ₗ[Z] Z:=
  (a • LinearMap.fst Z Z Z+b • LinearMap.snd Z Z Z).comp (A.linear:Pt →ₗ[Z] Pt) with hψdef
 have mr:∀ p:Pt,a*(A.linear p).1+b*(A.linear p).2=f p:=fun p=>by simp[hψdef]
 have hψ:∀ p:Pt,f p=f (1,0)*p.1+f (0,1)*p.2:=by
  intro p
  have:p=p.1 • ((1:Z),(0:Z))+p.2 • ((0:Z),(1:Z)):=by ext <;> simp
  conv_lhs=>rw[this]
  rw[map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul];ring
 have hA:∀ p,A p=A.linear p+A 0:=fun p=>by
  have:=congrFun (AffineMap.decomp (A:Pt →ᵃ[Z] Pt)) p
  simpa using this
 refine ⟨f (1,0),f (0,1),c-(a*(A 0).1+b*(A 0).2),?_,?_⟩
 · intro h
   obtain ⟨h1,h2⟩:=Prod.ext_iff.mp h;obtain ⟨p,hp⟩:=A.linear.surjective (a,b);have e:=mr p;rw[hψ,hp] at e;simp only at h1 h2 e;rw[h1,h2] at e
   have ha:a=0:=by nlinarith [sq_nonneg a,sq_nonneg b]
   have hb:b=0:=by nlinarith [sq_nonneg a,sq_nonneg b]
   exact vz (by rw[ha,hb])
 · ext p
   simp only[mem_preimage,Zc,hA p,Prod.fst_add,Prod.snd_add];have e:=mr p;rw[hψ p] at e;constructor <;> intro h <;> linarith
def aS (C u:Z):Set Pt:={p | -u/2<=p.1/\|p.2|<=C*(p.1+u)}
theorem gj (C u:Z):Convex Z (aS C u):=by
 intro p hp q hq a b ha hb vz;simp only[aS,Zc,abs_le] at hp hq ⊢;obtain ⟨hp1,hp2,hp3⟩:=hp;obtain ⟨hq1,hq2,hq3⟩:=hq;simp only[Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
 have e1:a*u+b*u=u:=by rw[<-add_mul,vz,one_mul]
 have e2:a*(C*u)+b*(C*u)=C*u:=by rw[<-add_mul,vz,one_mul]
 refine ⟨?_,?_,?_⟩
 · nlinarith [Z8 hp1 ha,Z8 hq1 hb]
 · nlinarith [Z8 hp2 ha,Z8 hq2 hb]
 · nlinarith [Z8 hp3 ha,Z8 hq3 hb]
theorem dw {C u:Z} (hu:0 < u):aS C u⊆cw u:=by
 intro p hp;simp only[aS,cw,Zc] at hp ⊢;linarith [hp.1]
theorem h8 {C u:Z} (hu:0 < u) {p:Pt}
  (hp:p∈aS C u):Psi u p∈bp (max 1 C):= by
 simp only[aS,Zc] at hp;obtain ⟨hp1,hp2⟩:=hp
 have hd:0 < p.1+u:=by linarith
 simp only[Psi,bp,mem_prod,mem_Icc];refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
 · have:-1<=p.1/(p.1+u):=by rw[le_div_iff₀ hd];linarith
   linarith [le_max_left (1:Z) C]
 · have:p.1/(p.1+u)<=1:=by rw[div_le_iff₀ hd];linarith
   linarith [le_max_left (1:Z) C]
 · have h1:|p.2/(p.1+u)|<=C:= by
    rw[abs_div,abs_of_pos hd,div_le_iff₀ hd];linarith
   have:=(abs_le.mp h1).1;linarith [le_max_right (1:Z) C]
 · have h1:|p.2/(p.1+u)|<=C:= by
    rw[abs_div,abs_of_pos hd,div_le_iff₀ hd];linarith
   have:=(abs_le.mp h1).2;linarith [le_max_right (1:Z) C]
theorem cs {C u:Z} (hu:0 < u) (hu2:u<=1/2) (huC:u<=C/2) :
  ball (0:Pt) (u ^ 2)⊆aS C u:= by
 intro p hp;rw[mem_ball,d4] at hp;simp only[Prod.fst_zero,Prod.snd_zero,sub_zero,max_lt_iff] at hp;obtain ⟨h1,h2⟩:=hp;obtain ⟨h1a,h1b⟩:=abs_lt.mp h1;simp only[aS,Zc]
 have hd:u/2<=p.1+u:=by nlinarith
 have hC0:0<=C:=by linarith
 have h3:=Z8 hd hC0;have h4:u*u<=C/2*u:=Z9 huC hu.le;constructor
 · nlinarith
 · nlinarith
theorem fx {u δ:Z} (hu:0 < u) (hu2:u<=1/2) (hδ:2*u<=δ) {p:Pt}
  (hp:p∈ball (0:Pt) (u ^ 2)):Psi u p∈closedBall (0:Pt) δ:= by
 rw[mem_ball,d4] at hp;simp only[Prod.fst_zero,Prod.snd_zero,sub_zero,max_lt_iff] at hp;obtain ⟨h1,h2⟩:=hp;obtain ⟨h1a,h1b⟩:=abs_lt.mp h1
 have hd:u/2<=p.1+u:=by nlinarith
 have hd0:0 < p.1+u:=by linarith
 rw[mem_closedBall,d4];simp only[Psi,Prod.fst_zero,Prod.snd_zero,sub_zero,max_le_iff];constructor
 · rw[abs_div,abs_of_pos hd0,div_le_iff₀ hd0];nlinarith [abs_nonneg p.1]
 · rw[abs_div,abs_of_pos hd0,div_le_iff₀ hd0];nlinarith [abs_nonneg p.2]
theorem iu {c C u:Z} (hc:0 < c) (hC:0<=C) (hu:0 < u) {p:Pt}
  (hp1:c < p.1) (hp2:|p.2| < C*p.1) :
  dist (Psi u p) ((1:Z),p.2/p.1)<=(1+C)*u/c:= by
 have hx:0 < p.1:=hc.trans hp1
 have hd:0 < p.1+u:=by linarith
 have hud:u/(p.1+u)<=u/c:=div_le_div_of_nonneg_left hu.le hc (by linarith)
 have hslope:|p.2/p.1|<=C:=by rw[abs_div,abs_of_pos hx,div_le_iff₀ hx];linarith
 rw[d4];simp only[Psi]
 have hb:(1+C)*u/c=u/c+C*(u/c):=by ring
 have mv:0<=u/c:=by positivity
 apply max_le
 · have e:p.1/(p.1+u)-1=-(u/(p.1+u)):=by field_simp;ring
   rw[e,abs_neg,abs_of_nonneg (by positivity)]
   nlinarith
 · have e:p.2/(p.1+u)-p.2/p.1=-(p.2/p.1)*(u/(p.1+u)):= by
    field_simp;ring
   rw[e,abs_mul,abs_neg,abs_of_nonneg (by positivity:0<=u/(p.1+u))]
   have:=mul_le_mul hslope hud (by positivity) hC
   nlinarith
theorem eJ {s:Z} (hs:s≠0) (z0:Pt) :
  ∃ A:Pt ≃ᵃ[Z] Pt,A z0=0/\∀ p,(A p).1=s*(p.1-z0.1):= by
 have hdet:s*1-0*0≠(0:Z):=by simpa using hs
 refine ⟨(a5 s 0 0 1 hdet).toAffineEquiv.trans
  (constVAdd Z Pt (-(s*z0.1),-z0.2)),?_,?_⟩
 · simp only[AffineEquiv.trans_apply,coe_toAffineEquiv,mat2Equiv_apply,
    constVAdd_apply,vadd_eq_add]
   ext <;> simp
 · intro p
   simp only[AffineEquiv.trans_apply,coe_toAffineEquiv,mat2Equiv_apply,
    constVAdd_apply,vadd_eq_add,Prod.fst_add]
   ring
theorem gQ (a:Measure Pt) (mv:a {p | 0 < p.1}≠0) :
  ∃ c C:Z,0 < c/\0 < C/\a {p:Pt | c < p.1/\|p.2| < C*p.1}≠0:= by
 by_contra hcon
 push Not at hcon
 apply mv
 have kk:{p:Pt | 0 < p.1}⊆
   ⋃ m:ℕ,{p:Pt | 1/((m:Z)+1) < p.1/\|p.2| < ((m:Z)+1)*p.1}:= by
  intro p hp;simp only[Zc] at hp;obtain ⟨m,hm⟩:=exists_nat_gt (max (1/p.1) (|p.2| / p.1))
  have h1:1/p.1 < m+1:=by linarith [le_max_left (1/p.1) (|p.2| / p.1)]
  have h2:|p.2| / p.1 < m+1:=by linarith [le_max_right (1/p.1) (|p.2| / p.1)]
  rw[mem_iUnion];refine ⟨m,?_⟩;simp only[Zc];constructor
  · rw[div_lt_iff₀ (by positivity)]
    rw[div_lt_iff₀ hp] at h1;linarith
  · rwa[div_lt_iff₀ hp] at h2
 exact Za kk
  (measure_iUnion_null (fun m=>hcon _ _ (by positivity) (by positivity)))
set_option maxHeartbeats 2000000 in
theorem fE {k M:ℕ} (hk:4<=k) (hM:1<=M) (S:FSeq k M)
  {μ:PM Pt}
  (w6:Tendsto (fun n=>ac id (S.P n) (S.nonempty n)) atTop (𝓝 μ))
  (h0:(μ:Measure Pt) {0}≠0)
  (hlines:∀ L,IsLine L->o (μ:Measure Pt) L=0)
  (mv:o (μ:Measure Pt) {p | 0 < p.1}≠0):False:= by
 set μm:Measure Pt:=(μ:Measure Pt) with hμm
 have hnaF:IsFiniteMeasure (o μm):=by unfold o;infer_instance
 obtain ⟨c,C,hc,hC,hB⟩:=gQ _ mv
 set B:Set Pt:={p:Pt | c < p.1/\|p.2| < C*p.1} with hBdef
 have hBo:IsOpen B:=(isOpen_lt Ze continuous_fst).inter
  (isOpen_lt (continuous_abs.comp continuous_snd) (Ze.mul continuous_fst))
 set a:Z:=(μm {0}).toReal with ha
 have hapos:0 < a:=toReal_pos h0 (Z7 _ _);obtain ⟨u,hu⟩:∃ u:ℕ->Z,u=fun m=>b7 m*min 1 C:=⟨_,rfl⟩
 have hu0:∀ m,0 < u m:=fun m=>by rw[hu];exact mul_pos (cq m) (lt_min one_pos hC)
 have huE:∀ m,u m<=b7 m:=fun m=>by
  rw[hu]
  calc b7 m*min 1 C<=b7 m*1:=
        Z8 (min_le_left 1 C) (cq m).le
    _=b7 m:=mul_one _
 have hu2:∀ m,u m<=1/2:=fun m=>(huE m).trans (cV m)
 have huC:∀ m,u m<=C/2:=fun m=>by
  rw[hu]
  calc b7 m*min 1 C<=1/2*C:=
        mul_le_mul (cV m) (min_le_right 1 C) (le_min zero_le_one hC.le) (by norm_num)
    _=C/2:=by ring
 have hulim:∀ ε>0,∀ᶠ m in atTop,u m < ε:=fun ε hε=>
  (b6 hε).mono fun m hm=>(huE m).trans_lt hm
 have wc:∀ m,∀ᶠ n in atTop,
   a/2*(S.P n).card < aa id (S.P n) (ball 0 (u m ^ 2)):= by
  intro m;refine ad w6 isOpen_ball ?_
  have h1:μm {0}<=μm (ball 0 (u m ^ 2)):=
   Zb (singleton_subset_iff.mpr (mem_ball_self (by have:=hu0 m;positivity)))
  have h2:a<=(μm (ball 0 (u m ^ 2))).toReal:=
   toReal_mono (Z7 _ _) h1
  linarith
 obtain ⟨φ1,hφ₁,hφ₁P⟩:=extraction_forall_of_eventually wc
 have hPsi:∀ m,∃ h,ao (Psi (u m)) h (cw (u m)) cW:=
  fun m=>df (hu0 m)
 choose mq hinvP using hPsi
 obtain ⟨W,hW⟩:∃ W:ℕ->Z1 Pt,
   W=fun m=>(S.P (φ1 m)).filter (fun p=>p∈aS C (u m)):=⟨_,rfl⟩
 obtain ⟨W',hW'⟩:∃ W':ℕ->Z1 Pt,W'=fun m=>(W m).image (Psi (u m)):=⟨_,rfl⟩
 have hWmem:∀ m p,p∈W m↔p∈S.P (φ1 m)/\p∈aS C (u m):=fun m p=>by rw[hW];exact mem_filter
 have hWsub:∀ m,(W m:Set Pt)⊆cw (u m):=fun m p hp=>
  dw (hu0 m) ((hWmem m p).mp hp).2
 have ms:∀ m,InjOn (Psi (u m)) (W m):=fun m=>(hinvP m).injOn.mono (hWsub m)
 have hWisl:∀ m,IsIsland (S.P (φ1 m)) (W m):=fun m=>
  ⟨fun p hp=>((hWmem m p).mp hp).1,aS C (u m),gj C (u m),by ext p;simp only[Finset.mem_coe,mem_inter_iff,hWmem]⟩
 have hW'card:∀ m,(W' m).card=(W m).card:=fun m=>by rw[hW'];exact Finset.card_image_of_injOn (ms m)
 have hWQ:∀ m,(W m).card<=(S.P (φ1 m)).card:=fun m=>by rw[hW];exact card_filter_le _ _
 have hcntW:∀ m,aa id (S.P (φ1 m)) (ball 0 (u m ^ 2))<=(W m).card:=fun m=>by
  refine(bI id _ (cs (hu0 m) (hu2 m) (huC m))).trans (le_of_eq ?_);rw[hW];rfl
 have hWbig:∀ m,a/2*(S.P (φ1 m)).card < (W m).card:=fun m=>
  lt_of_lt_of_le (hφ₁P m) (by exact_mod_cast hcntW m)
 have hW'ne:∀ m,(W' m).Nonempty:=fun m=>by
  rw[<-Finset.card_pos,hW'card];have h1:=hWbig m
  have:(0:Z)<=a/2*(S.P (φ1 m)).card:=by positivity
  exact_mod_cast this.trans_lt h1
 have hW'F:∀ m,InF k M (W' m):=fun m=>by rw[hW'];exact(hinvP m).inF_image (hWsub m) ((S.inF (φ1 m)).island (hWisl m))
 have hW't:Tendsto (fun m=>(W' m).card) atTop atTop:=by
  have hQt:Tendsto (fun m=>(S.P (φ1 m)).card) atTop atTop:=
   S.card_tendsto.comp hφ₁.tendsto_atTop
  refine tendsto_atTop.2 (fun b=>?_)
  filter_upwards [tendsto_atTop.1 hQt ⌈2*(b:Z)/a⌉₊] with m hm
  rw[hW'card]
  have h1:2*(b:Z)/a<=(S.P (φ1 m)).card:=(Nat.le_ceil _).trans (by exact_mod_cast hm)
  rw[div_le_iff₀ hapos] at h1;have h2:=hWbig m
  have:(b:Z) < (W m).card:=by nlinarith
  exact_mod_cast this.le
 let S':FSeq k M:=⟨W',hW'F,hW'ne,hW't⟩
 have hsq':∀ m,∀ p∈W' m,id p∈bp (max 1 C):=fun m p hp=>by
  rw[hW'] at hp;obtain ⟨q,hq,rfl⟩:=Z5 hp;exact h8 (hu0 m) ((hWmem m q).mp hq).2
 obtain ⟨φ2,lam,hφ₂,hlam⟩:=ah (fun _=>id) W' hW'ne
  (K:=bp (max 1 C)) (by unfold bp;exact isCompact_Icc.prod isCompact_Icc) hsq'
 have hlam0:∀ δ>0,a/2<=((lam:Measure Pt) (closedBall 0 δ)).toReal:=by
  intro δ hδ;refine aq hlam isClosed_closedBall ?_
  filter_upwards [hφ₂.tendsto_atTop.eventually (hulim (δ/2) (by positivity))] with n hn
  have h1:aa id (S.P (φ1 (φ2 n))) (ball 0 (u (φ2 n) ^ 2))<=
    aa id (W' (φ2 n)) (closedBall 0 δ):= by
   rw[hW']
   refine bS (ms (φ2 n)) (fun p hp hpb=>⟨(hWmem _ p).mpr
    ⟨hp,cs (hu0 _) (hu2 _) (huC _) hpb⟩,
    fx (hu0 _) (hu2 _) (by linarith) hpb⟩)
  have h2:=hφ₁P (φ2 n);have h3:(W' (φ2 n)).card<=(S.P (φ1 (φ2 n))).card:=(hW'card _).trans_le (hWQ _)
  have h4:a/2*(W' (φ2 n)).card<=a/2*(S.P (φ1 (φ2 n))).card:=
   Z8 (by exact_mod_cast h3) (by positivity)
  have h5:(aa id (S.P (φ1 (φ2 n))) (ball 0 (u (φ2 n) ^ 2)):Z)<=
    aa id (W' (φ2 n)) (closedBall 0 δ):=by exact_mod_cast h1
  linarith
 have hatom:(lam:Measure Pt) {0}≠0:=by
  have ht:=tendsto_measure_cthickening_of_isClosed (μ:=(lam:Measure Pt))
   (s:={(0:Pt)}) ⟨1,one_pos,Z7 _ _⟩ isClosed_singleton
  have hge:ENNReal.ofReal (a/2)<=(lam:Measure Pt) {0}:=by
   refine ge_of_tendsto (ht.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:Z)))) ?_
   filter_upwards [self_mem_nhdsWithin] with δ (hδ:0 < δ)
   rw[cthickening_singleton _ hδ.le,
    ENNReal.ofReal_le_iff_le_toReal (Z7 _ _)]
   exact hlam0 δ hδ
  intro h;rw[h] at hge
  have:0 < ENNReal.ofReal (a/2):=ofReal_pos.mpr (by positivity)
  exact absurd hge (not_le.mpr this)
 set fB:Pt->Pt:=fun p=>((1:Z),p.2/p.1) with hfB
 have hfBm:Measurable fB:=measurable_const.prodMk (measurable_snd.div measurable_fst)
 have hfBc:ContinuousOn fB B:=continuousOn_const.prodMk
  (continuousOn_snd.div continuousOn_fst (fun p hp=>(hc.trans hp.1).ne'))
 have hρδ:∀ F:Set Pt,∀ δ:Z,0 < δ->
   o μm (fB ⁻¹' F∩B)<=(lam:Measure Pt) (cthickening δ F):= by
  intro F δ hδ
  set G:Set Pt:=B∩fB ⁻¹' thickening (δ/2) F with hG
  have hGo:IsOpen G:=hfBc.isOpen_inter_preimage hBo Metric.isOpen_thickening
  have h1:o μm (fB ⁻¹' F∩B)<=μm G:=by
   refine(Zb ?_).trans (Measure.le_iff'.mp (aZ μm) G)
   rintro p ⟨hpF,hpB⟩
   exact ⟨hpB,Metric.self_subset_thickening (by positivity) F hpF⟩
  have h2:(μm G).toReal<=((lam:Measure Pt) (cthickening δ F)).toReal:=by
   refine le_of_forall_lt_imp_le_of_dense (fun r hr=>?_);rcases lt_or_ge r 0 with mt | mt
   · exact mt.le.trans toReal_nonneg
   refine aq hlam Metric.isClosed_cthickening ?_
   have hevG:=(hφ₁.comp hφ₂).tendsto_atTop.eventually
    (ad w6 hGo hr)
   have hevu:=hφ₂.tendsto_atTop.eventually
    (hulim (c*δ/(2*(1+C))) (by positivity))
   filter_upwards [hevG,hevu] with n hnG hnu
   simp only[Function.comp_apply] at hnG
   have h1:aa id (S.P (φ1 (φ2 n))) G<=
     aa id (W' (φ2 n)) (cthickening δ F):= by
    rw[hW'];refine bS (ms (φ2 n)) (fun p hp hpG=>?_);obtain ⟨hpB,hpF⟩:p∈B/\fB p∈thickening (δ/2) F:=hpG;have hu':=hu0 (φ2 n);refine ⟨(hWmem _ p).mpr ⟨hp,?_⟩,?_⟩
    · obtain ⟨hp1,hp2⟩:=hpB
      simp only[aS,Zc];constructor
      · linarith
      · nlinarith
    · obtain ⟨z,hzF,hz⟩:=mem_thickening_iff.mp hpF
      have hd:=iu hc hC.le hu' hpB.1 hpB.2
      have hsmall:(1+C)*u (φ2 n)/c<=δ/2:=by
       rw[div_le_iff₀ hc]
       rw[lt_div_iff₀ (by positivity)] at hnu
       nlinarith
      apply Metric.thickening_subset_cthickening
      rw[mem_thickening_iff];refine ⟨z,hzF,?_⟩
      calc dist (Psi (u (φ2 n)) p) z
          <=dist (Psi (u (φ2 n)) p) ((1:Z),p.2/p.1)+dist ((1:Z),p.2/p.1) z:=
            dist_triangle _ _ _
        _ < δ/2+δ/2:=add_lt_add_of_le_of_lt (hd.trans hsmall) hz
        _=δ:=by ring
   have h3:(W' (φ2 n)).card<=(S.P (φ1 (φ2 n))).card:=(hW'card _).trans_le (hWQ _)
   have h4:r*(W' (φ2 n)).card<=r*(S.P (φ1 (φ2 n))).card:=
    Z8 (by exact_mod_cast h3) mt
   have h5:(aa id (S.P (φ1 (φ2 n))) G:Z)<=
     aa id (W' (φ2 n)) (cthickening δ F):=by exact_mod_cast h1
   linarith
  calc o μm (fB ⁻¹' F∩B)<=μm G:=h1
    _<=(lam:Measure Pt) (cthickening δ F):=
      (ENNReal.toReal_le_toReal (Z7 _ _) (Z7 _ _)).mp h2
 set e:Measure Pt:=((o μm).restrict B).map fB with hρ
 have hρF:∀ F,MeasurableSet F->e F=o μm (fB ⁻¹' F∩B):=fun F hF=>by rw[hρ,Measure.map_apply hfBm hF,Measure.restrict_apply (hfBm hF)]
 have hρcl:∀ F,IsClosed F->e F<=(lam:Measure Pt) F:=by
  intro F hF;rw[hρF F hF.measurableSet]
  have ht:=tendsto_measure_cthickening_of_isClosed (μ:=(lam:Measure Pt))
   ⟨1,one_pos,Z7 _ _⟩ hF
  refine ge_of_tendsto (ht.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:Z)))) ?_
  filter_upwards [self_mem_nhdsWithin] with δ (hδ:0 < δ)
  exact hρδ F δ hδ
 have hρat:∀ z,e {z}=0:=by
  intro z;rw[hρF _ (Zd z)]
  refine Za ?_ (hlines {p | -z.2*p.1+1*p.2=0} ⟨-z.2,1,0,by simp,rfl⟩)
  rintro p ⟨hpz,hpB⟩
  have hx:p.1≠0:=(hc.trans hpB.1).ne';have h2:p.2/p.1=z.2:=congrArg Prod.snd (show fB p=z from hpz);simp only[Zc];field_simp at h2;linarith
 set Lv:Set Pt:={p | p.1=1} with hLv
 have hLvl:IsLine Lv:=⟨1,0,1,by simp,by ext p;simp[hLv]⟩
 have hLvc:IsClosed Lv:=isClosed_eq continuous_fst Ze
 have hρL:e Lvᶜ=0:=by
  rw[hρF _ hLvc.measurableSet.compl]
  convert measure_empty (μ:=o μm)
  ext p;simp[hfB,hLv]
 have hρU:e univ≠0:=by
  rw[hρF _ MeasurableSet.univ,preimage_univ,univ_inter];exact hB
 set N:Set Pt:={z | (lam:Measure Pt) {z}=0} with hN
 have hNm:MeasurableSet N:=ak _
 have hNc:Nᶜ.Countable:=by
  have:Nᶜ={z | 0 < (lam:Measure Pt) {z}}:= by ext z;simp[hN,pos_iff_ne_zero]
  rw[this]
  exact Measure.countable_meas_pos_of_disjoint_iUnion (fun z=>Zd z)
   (fun x y kq=>Set.disjoint_singleton.mpr kq)
 have hρsing:NullSingletonClass e:=⟨hρat⟩;have hρN:e Nᶜ=0:=hNc.measure_zero e
 have hρLN:e univ<=e (Lv∩N):=by
  calc e univ<=e (Lv∩N)+e (Lv∩N)ᶜ:=measure_univ_le_add_compl _
    _<=e (Lv∩N)+(e Lvᶜ + e Nᶜ):= by
        gcongr;rw[compl_inter];exact measure_union_le _ _
    _=e (Lv∩N):=by rw[hρL,hρN];simp
 have hreg:e (Lv∩N)<=(lam:Measure Pt) (Lv∩N):=by
  by_contra mu
  push Not at mu
  obtain ⟨K,hKE,hKc,hK⟩:=
   (hLvc.measurableSet.inter hNm).exists_lt_isClosed_of_ne_top (Z7 e _) mu
  exact absurd ((hρcl K hKc).trans (Zb hKE)) (not_le.mpr hK)
 have hnalam:o (lam:Measure Pt) Lv≠0:=by
  unfold o;rw[Measure.restrict_apply hLvc.measurableSet];intro h;exact hρU (nonpos_iff_eq_zero.mp (hρLN.trans (hreg.trans h.le)))
 have hS'':=bi hk hM (S'.comp φ2 hφ₂) (max 1 C)
  (fun n p hp=>hsq' (φ2 n) p hp) hlam hLvl hnalam
 apply hatom
 refine Za (fun z hz=>?_) hS'';rw[mem_singleton_iff] at hz;subst hz;simp[hLv]
end PlanarAtom
open PlanarAtom
theorem jj {k M:ℕ} (hk:4<=k) (hM:1<=M) (S:FSeq k M) (R:Z)
  (xt:∀ n,(S.P n:Set Pt)⊆bp R) {μ:PM Pt}
  (w6:Tendsto (fun n=>ac id (S.P n) (S.nonempty n)) atTop (𝓝 μ))
  (hna:o (μ:Measure Pt)≠0) :
  (∃ L,IsLine L/\(μ:Measure Pt) Lᶜ=0)\/bG (μ:Measure Pt):= by
 by_contra hcon
 rw[not_or] at hcon;obtain ⟨hnl,hat⟩:=hcon
 have hlines:∀ L,IsLine L->o (μ:Measure Pt) L=0:=fun L hL=>by
  by_contra h
  exact hnl ⟨L,hL,bi hk hM S R xt w6 hL h⟩
 obtain ⟨z0,hz0⟩:∃ z0,(μ:Measure Pt) {z0}≠0:= by
  unfold bG at hat;push Not at hat;exact hat
 have hV:=hlines {p | p.1=z0.1} ⟨1,0,z0.1,by simp,by ext p;simp⟩
 have hside:∃ s:Z,s≠0/\
   o (μ:Measure Pt) {p | 0 < s*(p.1-z0.1)}≠0:= by
  by_contra h
  push Not at h;have h1:=h 1 one_ne_zero
  have h2:=h (-1) (by norm_num)
  apply hna
  rw[<-Measure.measure_univ_eq_zero];refine Za (fun p _=>?_) (measure_union_null (measure_union_null h1 h2) hV);simp only[mem_union,Zc];rcases lt_trichotomy p.1 z0.1 with mu | qh | hgt
  · left;right;linarith
  · right;exact qh
  · left;left;linarith
 obtain ⟨s,hs,hspos⟩:=hside;obtain ⟨A,hA0,hA1⟩:=eJ hs z0;have hAc:Continuous A:=continuous_of_finiteDimensional (A:Pt →ᵃ[Z] Pt);have hAm:Measurable A:=hAc.measurable
 have hlim':Tendsto (fun n=>ac id ((S.image A).P n) ((S.image A).nonempty n))
   atTop (𝓝 (μ.map hAm.aemeasurable)):= by
  have:=ax w6 hAc;refine this.congr (fun n=>?_)
  exact(aH id A.injective.injOn (S.nonempty n)
   ((S.image A).nonempty n)).symm
 refine fE hk hM (S.image A) hlim' ?_ ?_ ?_
 · rw[ProbabilityMeasure.toMeasure_map _ _,Measure.map_apply hAm (Zd 0)]
   have:A ⁻¹' {0}={z0}:= by
    ext p;simp only[mem_preimage,mem_singleton_iff];constructor
    · intro h;exact A.injective (h.trans hA0.symm)
    · rintro rfl;exact hA0
   rwa[this]
 · intro L hL
   rw[ProbabilityMeasure.toMeasure_map _ _,
    bz _ hAm A.injective hL.isClosed.measurableSet]
   exact hlines _ (gN A hL)
 · rw[ProbabilityMeasure.toMeasure_map _ _,bz _ hAm A.injective
    (isOpen_lt Ze continuous_fst).measurableSet]
   have:A ⁻¹' {p:Pt | 0 < p.1}={p | 0 < s*(p.1-z0.1)}:= by
    ext p;simp[hA1]
   rwa[this]
end BLBC
end
section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace BLBC
open scoped Classical
namespace MarginalDichotomy
theorem gg {s t H:Z} {p q z:Pt} (hp1:p.1∈Icc (0:Z) 1)
  (hq1:q.1∈Icc (0:Z) 1) (ko:z.1∈Icc (0:Z) 1) (hp:|p.2-s*p.1-t|<=H)
  (hq:|q.2-s*q.1-t|<=H) (hz:|z.2-s*z.1-t|<=H) :
  |(z.2-q.2)*(p.1-q.1)-(p.2-q.2)*(z.1-q.1)|<=4*H:= by
 have e:(z.2-q.2)*(p.1-q.1)-(p.2-q.2)*(z.1-q.1) =
   ((z.2-s*z.1-t)-(q.2-s*q.1-t))*(p.1-q.1) -
    ((p.2-s*p.1-t)-(q.2-s*q.1-t))*(z.1-q.1):=by ring
 rw[e];obtain ⟨hp1a,hp1b⟩:=hp1;obtain ⟨hq1a,hq1b⟩:=hq1;obtain ⟨hz1a,hz1b⟩:=ko
 have h1:|p.1-q.1|<=1:=abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩
 have h2:|z.1-q.1|<=1:=abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩
 have h3:|(z.2-s*z.1-t)-(q.2-s*q.1-t)|<=2*H:=
  (abs_sub _ _).trans (by linarith)
 have h4:|(p.2-s*p.1-t)-(q.2-s*q.1-t)|<=2*H:=
  (abs_sub _ _).trans (by linarith)
 calc _<=|((z.2-s*z.1-t)-(q.2-s*q.1-t))*(p.1-q.1)| +
       |((p.2-s*p.1-t)-(q.2-s*q.1-t))*(z.1-q.1)|:=abs_sub _ _
   _=|(z.2-s*z.1-t)-(q.2-s*q.1-t)| * |p.1-q.1| +
       |(p.2-s*p.1-t)-(q.2-s*q.1-t)| * |z.1-q.1|:=by rw[abs_mul,abs_mul]
   _<=2*H*1+2*H*1:= by
       have hH:0<=H:=(abs_nonneg _).trans hp
       exact add_le_add (mul_le_mul h3 h1 (abs_nonneg _) (by linarith))
         (mul_le_mul h4 h2 (abs_nonneg _) (by linarith))
   _=4*H:=by ring
theorem ec {k:ℕ} (hk:2<=k) {P T:Z1 Pt} (hP:NoKCollinear k P)
  (hTP:T⊆P) (hT:k<=T.card) :
  ∃ p∈T,∃ q∈T,∃ z∈T,(z.2-q.2)*(p.1-q.1)-(p.2-q.2)*(z.1-q.1)≠0:= by
 by_contra h
 push Not at h
 obtain ⟨p,hp,q,hq,hpq⟩:=Finset.one_lt_card.mp (by omega:1 < T.card)
 have kk:(T:Set Pt)⊆line[Z,q,p]:=fun z hz=>dm hpq (h p hp q hq z hz);have:=cD hP hTP (aA kk);omega
noncomputable def fL (w:Pt×Pt×Pt):Z:=
 |(w.2.2.2-w.2.1.2)*(w.1.1-w.2.1.1)-(w.1.2-w.2.1.2)*(w.2.2.1-w.2.1.1)|
theorem f7 {k:ℕ} (hk:2<=k) {P:Z1 Pt} (hP:NoKCollinear k P)
  (hx:∀ p∈P,p.1∈Icc (0:Z) 1) {δ:Z} (hδ0:0<=δ)
  (hbig:(k:Z)<=(1-δ)*P.card) :
  ∃ s t H:Z,0 < H/\
   (1-δ)*P.card<=(P.filter (fun p=>|p.2-s*p.1-t|<=H)).card/\
   ∀ s' t':Z,
    ((P.filter (fun p=>|p.2-s'*p.1-t'|<=H/2)).card:Z) < (1-δ)*P.card:= by
 have hPk:k<=P.card:=by
  have:(1-δ)*(P.card:Z)<=P.card:=by nlinarith [(Z6 P.card:(0:Z)<=_)]
  exact_mod_cast hbig.trans this
 set Tr:=(P×ˢ P×ˢ P).filter (fun w=>fL w≠0) with hTr
 have hmemTr:∀ p∈P,∀ q∈P,∀ z∈P,
   (z.2-q.2)*(p.1-q.1)-(p.2-q.2)*(z.1-q.1)≠0->(p,q,z)∈Tr:= by
  intro p hp q hq z hz k5;rw[hTr,mem_filter]
  refine ⟨by simp[hp,hq,hz],?_⟩
  simp only[fL,ne_eq,abs_eq_zero];exact k5
 have hTrne:Tr.Nonempty:=by
  obtain ⟨p,hp,q,hq,z,hz,k5⟩:=ec hk hP (subset_refl P) hPk;exact ⟨_,hmemTr p hp q hq z hz k5⟩
 obtain ⟨w0,yv,hmin⟩:=Tr.exists_min_image fL hTrne
 have hD:0 < fL w0:=by
  have:=(Z3 yv).2;exact lt_of_le_of_ne (abs_nonneg _) (Ne.symm this)
 set Fe:Set Z:={H | 0<=H/\∃ s t:Z,
  (1-δ)*P.card<=(P.filter (fun p=>|p.2-s*p.1-t|<=H)).card} with hFe
 have x3:∀ H∈Fe,fL w0/4<=H:=by
  rintro H ⟨-,s,t,hst⟩
  have hT:k<=(P.filter (fun p=>|p.2-s*p.1-t|<=H)).card:=by exact_mod_cast hbig.trans hst
  obtain ⟨p,hp,q,hq,z,hz,k5⟩:=ec hk hP (filter_subset _ _) hT;obtain ⟨qc,hps⟩:=Z3 hp;obtain ⟨hqP,hqs⟩:=Z3 hq;obtain ⟨hzP,hzs⟩:=Z3 hz;have h1:=hmin _ (hmemTr p qc q hqP z hzP k5);have h2:=gg (hx p qc) (hx q hqP) (hx z hzP) hps hqs hzs;simp only[fL] at h1 ⊢;linarith
 have k5:Fe.Nonempty:=by
  refine ⟨∑ p∈P,|p.2|,sum_nonneg (fun p _=>abs_nonneg _),0,0,?_⟩
  have:P.filter (fun p=>|p.2-0*p.1-0|<=∑ p∈P,|p.2|)=P:= by
   apply filter_true_of_mem
   intro p hp;simp only[zero_mul,sub_zero];exact single_le_sum (f:=fun p:Pt=>|p.2|) (fun p _=>abs_nonneg _) hp
  rw[this];nlinarith [(Z6 P.card:(0:Z)<=_)]
 have hbdd:BddBelow Fe:=⟨0,fun H hH=>hH.1⟩;have hinf:fL w0/4<=sInf Fe:=le_csInf k5 x3
 obtain ⟨H,hHFe,hHlt⟩:=exists_lt_of_csInf_lt k5
  (by linarith:sInf Fe < 2*sInf Fe)
 have hHpos:0 < H:=by linarith [x3 H hHFe]
 obtain ⟨-,s,t,hst⟩:=hHFe;refine ⟨s,t,H,hHpos,hst,fun s' t'=>?_⟩
 by_contra hcon
 push Not at hcon
 have:sInf Fe<=H/2:=csInf_le hbdd ⟨by linarith,s',t',hcon⟩
 linarith
noncomputable def g8 (s t H:Z) (hH:H≠0):Pt ≃ᵃ[Z] Pt:=
 (a5 1 0 (-s/H) (1/H) (by simpa using hH)).toAffineEquiv.trans
  (constVAdd Z Pt ((0:Z),-t/H))
theorem g7 (s t H:Z) (hH:H≠0) (p:Pt) :
  g8 s t H hH p=(p.1,(p.2-s*p.1-t)/H):= by
 simp only[g8,AffineEquiv.trans_apply,coe_toAffineEquiv,mat2Equiv_apply,
  constVAdd_apply,vadd_eq_add]
 ext
 · simp
 · simp only[Prod.snd_add]
   field_simp;ring
theorem ja (s t H:Z):Convex Z {p:Pt | |p.2-s*p.1-t|<=H}:=by
 intro p hp q hq a b ha hb vz;simp only[Zc,abs_le] at hp hq ⊢;simp only[Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
 have e1:a*t+b*t=t:=by rw[<-add_mul,vz,one_mul]
 have e2:a*H+b*H=H:=by rw[<-add_mul,vz,one_mul]
 constructor
 · nlinarith [Z8 hp.1 ha,Z8 hq.1 hb]
 · nlinarith [Z8 hp.2 ha,Z8 hq.2 hb]
theorem d5 {α:Type*} (f:Pt->α) (P:Z1 Pt) (s:Set α)
  (Q:Pt->Prop) [DecidablePred Q] (h:∀ p∈P,f p∈s->Q p) :
  aa f P s<=(P.filter Q).card:= by
 unfold aa;refine Z2 (fun p hp=>?_);simp only[mem_filter] at hp ⊢;exact ⟨hp.1,h p hp.1 hp.2⟩
theorem aY {α:Type*} [MeasurableSpace α] (μ:PM α) {s:Set α}
  (hs:MeasurableSet s):((μ:Measure α) s).toReal+((μ:Measure α) sᶜ).toReal=1:= by
 rw[<-toReal_add (Z7 _ _) (Z7 _ _),
  measure_add_measure_compl hs,measure_univ,ENNReal.toReal_one]
set_option maxHeartbeats 4000000 in
theorem de {k M:ℕ} (hk:4<=k) (hM:1<=M) (S:FSeq k M)
  (hx:∀ n,∀ p∈S.P n,p.1∈Icc (0:Z) 1) {f:PM Z}
  (w6:Tendsto (fun n=>ac Prod.fst (S.P n) (S.nonempty n)) atTop (𝓝 f))
  {δ:Z} (hδ:0 < δ) (hδa:2*δ < (o (f:Measure Z) univ).toReal)
  (hbig:∀ n,(k:Z)<=(1-δ)*(S.P n).card) :
  (∀ t,((f:Measure Z) {t}).toReal<=δ)/\
  ∃ (φ:ℕ->ℕ) (W:ℕ->Z1 Pt) (A:ℕ->Pt ≃ᵃ[Z] Pt)
   (μ:PM Pt) (hW:∀ n,(W n).Nonempty),
   StrictMono φ/\(∀ n,IsIsland (S.P (φ n)) (W n))/\
   (∀ n,(1-δ)*(S.P (φ n)).card<=(W n).card)/\
   (∀ n,((W n).image (A n):Set Pt)⊆bp 1)/\
   Tendsto (fun n=>ac (A n) (W n) (hW n)) atTop (𝓝 μ)/\
   ∀ L,IsLine L->(μ:Measure Pt) L=0:= by
 set νm:Measure Z:=(f:Measure Z) with hνm
 set N:Set Z:={t | νm {t}=0} with hN
 have hNm:MeasurableSet N:=ak νm
 have haN:(o νm univ).toReal=(νm N).toReal:=by unfold o;rw[Measure.restrict_apply_univ]
 have hδ1:δ < 1/2:=by
  have h1:(νm N).toReal<=1:=by rw[<-aY f hNm];linarith [toReal_nonneg (a:=νm Nᶜ)]
  linarith
 have hstrip:=fun n=>f7 (by omega:2<=k) (S.inF n).1 (hx n) hδ.le (hbig n)
 choose s t H hH hHin hHout using hstrip
 obtain ⟨A,hAdef⟩:∃ A:ℕ->Pt ≃ᵃ[Z] Pt,
   A=fun n=>g8 (s n) (t n) (H n) (hH n).ne':=⟨_,rfl⟩
 have hA:∀ n p,A n p=(p.1,(p.2-s n*p.1-t n)/H n):=fun n p=>by rw[hAdef];exact g7 _ _ _ _ p
 obtain ⟨W,hWdef⟩:∃ W:ℕ->Z1 Pt,
   W=fun n=>(S.P n).filter (fun p=>|p.2-s n*p.1-t n|<=H n):=⟨_,rfl⟩
 have hWmem:∀ n p,p∈W n↔p∈S.P n/\|p.2-s n*p.1-t n|<=H n:=fun n p=>by rw[hWdef];exact mem_filter
 have hWsub:∀ n,W n⊆S.P n:=fun n p hp=>((hWmem n p).mp hp).1
 have hWcard:∀ n,(1-δ)*(S.P n).card<=(W n).card:=fun n=>by rw[hWdef];exact hHin n
 have q0:∀ n,(0:Z) < (S.P n).card:=fun n=>by exact_mod_cast (S.nonempty n).card_pos
 have hWne:∀ n,(W n).Nonempty:=fun n=>by
  rw[<-Finset.card_pos];have h1:=hWcard n;have h2:=q0 n
  have:(0:Z) < (W n).card:=by nlinarith
  exact_mod_cast this
 have hWisl:∀ n,IsIsland (S.P n) (W n):=fun n=>
  ⟨hWsub n,{p:Pt | |p.2-s n*p.1-t n|<=H n},ja _ _ _,by ext p;simp only[Finset.mem_coe,mem_inter_iff,hWmem,Zc]⟩
 have hWsq:∀ n,∀ p∈W n,A n p∈bp 1:=fun n p hp=>by
  obtain ⟨qc,hps⟩:=(hWmem n p).mp hp;obtain ⟨h1,h2⟩:=hx n p qc;rw[hA];simp only[bp,mem_prod,mem_Icc]
  refine ⟨⟨by linarith,h2⟩,?_⟩
  rw[<-abs_le,abs_div,abs_of_pos (hH n),div_le_one (hH n)];exact hps
 obtain ⟨φ1,lam,hφ₁,hlam⟩:=ah (fun n=>a8 ∘ A n) S.P
  S.nonempty (K:=Icc (0:Z) 1×ˢ (univ:Set EReal)) (isCompact_Icc.prod isCompact_univ)
  (fun n p hp=>⟨by simp only[Function.comp_apply,a8,hA];exact hx n p hp,mem_univ _⟩)
 obtain ⟨β,hβI,φ2,hφ₂,hβ⟩:=(isCompact_Icc (a:=(0:Z)) (b:=1)).tendsto_subseq
  (x:=fun n=>((W (φ1 n)).card:Z)/(S.P (φ1 n)).card) (fun n=>
   ⟨by positivity,(div_le_one (q0 _)).mpr (by exact_mod_cast Z2 (hWsub _))⟩)
 obtain ⟨φ3,μ,hφ₃,hμ⟩:=ah (fun n=>⇑(A (φ1 (φ2 n))))
  (fun n=>W (φ1 (φ2 n))) (fun n=>hWne _) (gs 1) (fun n p hp=>hWsq _ p hp)
 obtain ⟨c,hψdef⟩:∃ c:ℕ->ℕ,c=fun n=>φ1 (φ2 (φ3 n)):=⟨_,rfl⟩
 have hψm:StrictMono c:=by rw[hψdef];exact hφ₁.comp (hφ₂.comp hφ₃)
 have hlamψ:Tendsto (fun n=>ac (a8 ∘ A (c n)) (S.P (c n)) (S.nonempty _)) atTop
   (𝓝 lam):= by
  rw[hψdef];exact hlam.comp (hφ₂.comp hφ₃).tendsto_atTop
 have hβψ:Tendsto (fun n=>((W (c n)).card:Z)/(S.P (c n)).card) atTop (𝓝 β):=by rw[hψdef];exact hβ.comp hφ₃.tendsto_atTop
 have hνψ:Tendsto (fun n=>ac Prod.fst (S.P (c n)) (S.nonempty _)) atTop (𝓝 f):=
  w6.comp hψm.tendsto_atTop
 have hμψ:Tendsto (fun n=>ac (A (c n)) (W (c n)) (hWne _)) atTop (𝓝 μ):=by rw[hψdef];exact hμ
 have hβ1:1-δ<=β:=ge_of_tendsto hβψ (Eventually.of_forall fun n=>
  (le_div_iff₀ (q0 _)).mpr (hWcard _))
 have hβpos:0 < β:=by linarith
 set μm:Measure Pt:=(μ:Measure Pt) with hμm
 have hμx:Tendsto (fun n=>ac Prod.fst (W (c n)) (hWne _)) atTop
   (𝓝 (μ.map continuous_fst.measurable.aemeasurable)):= by
  refine(ax hμψ continuous_fst).congr (fun n=>?_);congr 1
  funext p
  simp only[Function.comp_apply,hA]
 have hμxE:∀ E,MeasurableSet E->
   (((μ.map continuous_fst.measurable.aemeasurable:PM Z):Measure Z) E)=μm (Prod.fst ⁻¹' E):=
  fun E hE=>by rw[ProbabilityMeasure.toMeasure_map _ _,Measure.map_apply measurable_fst hE]
 have hdomx:∀ E,MeasurableSet E->
   β*(μm (Prod.fst ⁻¹' E)).toReal<=(νm E).toReal:=fun E hE=>by
  rw[<-hμxE E hE];exact bN (fun n=>hWsub (c n)) hμx hνψ hβψ hE
 have hμre:Tendsto (fun n=>ac (a8 ∘ A (c n)) (W (c n)) (hWne _)) atTop
   (𝓝 (μ.map bY.measurable.aemeasurable)):=ax hμψ bY
 have hdomre:∀ E,MeasurableSet E->
   β*(μm (a8 ⁻¹' E)).toReal<=((lam:Measure (Z×EReal)) E).toReal:=fun E hE=>by
  have:=bN (fun n=>hWsub (c n)) hμre hlamψ hβψ hE
  rwa[ProbabilityMeasure.toMeasure_map _ _,Measure.map_apply bY.measurable hE]
   at this
 have hF1:∀ x:Z,x∈N->μm (Prod.fst ⁻¹' {x})=0:=by
  intro x hxN;have h:=hdomx {x} (Zd x);rw[show νm {x}=0 from hxN,toReal_zero] at h
  have h0:(μm (Prod.fst ⁻¹' {x})).toReal=0:=
   le_antisymm (by nlinarith [toReal_nonneg (a:=μm (Prod.fst ⁻¹' {x}))])
    toReal_nonneg
  exact(toReal_eq_zero_iff _).mp h0 |>.resolve_right (Z7 _ _)
 have hF2:0 < (μm (Prod.fst ⁻¹' N)).toReal:=by
  have e1:=aY f hNm;have e2:=aY μ (measurable_fst hNm);have h1:=hdomx Nᶜ hNm.compl;rw[preimage_compl] at h1
  by_contra mx
  push Not at mx;have:(μm (Prod.fst ⁻¹' N)).toReal=0:=le_antisymm mx toReal_nonneg;rw[haN] at hδa;nlinarith
 have hF3:o μm univ≠0:=by
  unfold o;rw[Measure.restrict_apply_univ];intro h
  have kk:Prod.fst ⁻¹' N⊆{z:Pt | μm {z}=0}:=by
   intro z hz
   exact Za (fun w hw=>by rw[mem_singleton_iff] at hw;subst hw;exact mem_singleton _) (hF1 z.1 hz)
  have:=Za kk h;rw[this,toReal_zero] at hF2;exact lt_irrefl _ hF2
 let SP:FSeq k M:=S.mapSeq c hψm (fun n=>A (c n))
 let SW:FSeq k M:={
  P:=fun n=>(W (c n)).image (A (c n))
  inF:=fun n=>aB _ ((S.inF _).island (hWisl _))
  nonempty:=fun n=>(hWne _).image _
  card_tendsto:= by
   refine aL (by linarith:(0:Z) < 1-δ)
    (S.card_tendsto.comp hψm.tendsto_atTop) (fun n=>?_)
   rw[Finset.card_image_of_injective _ (A _).injective];exact hWcard _}
 have hlimW:Tendsto (fun n=>ac id (SW.P n) (SW.nonempty n)) atTop (𝓝 μ):=
  hμψ.congr (fun n=>(aH id (A (c n)).injective.injOn (hWne _) _).symm)
 have hlimP:Tendsto (fun n=>ac a8 (SP.P n) (SP.nonempty n)) atTop (𝓝 lam):=
  hlamψ.congr (fun n=>(aH a8 (A (c n)).injective.injOn (S.nonempty _) _).symm)
 have hsqW:∀ n,(SW.P n:Set Pt)⊆bp 1:=fun n z hz=>by
  obtain ⟨p,hp,rfl⟩:=Z5 hz;exact hWsq _ p hp
 have hxP:∀ n,∀ p∈SP.P n,p.1∈Icc (0:Z) 1:=fun n z hz=>by
  obtain ⟨p,hp,rfl⟩:=Z5 hz;rw[hA];exact hx _ p hp
 have hF4:∀ L,IsLine L->o μm L=0:=by
  intro L hL
  by_contra hLna
  have hsupp:=bi hk hM SW 1 hsqW hlimW hL hLna;obtain ⟨a',b',c',vz,hLdef⟩:=hL
  by_cases hb:b'=0
  ·
   have w3:a'≠0:=by rintro rfl;exact vz (by rw[hb])
   set x0:=c'/a'
   have hLx:L=Prod.fst ⁻¹' {x0}:=by
    rw[hLdef];ext p;simp only[Zc,hb,zero_mul,add_zero,mem_preimage,mem_singleton_iff,x0];constructor
    · intro h;field_simp;linarith
    · intro h;rw[h];field_simp
   have hx0:x0∉N:=by
    intro hx0N;have h1:=hF1 x0 hx0N
    have h2:μm univ=0:=by
     have:μm univ<=μm L+μm Lᶜ:=measure_univ_le_add_compl L;rw[hsupp,add_zero,hLx,h1] at this;exact le_antisymm this zero_le
    simp[μm] at h2
   have hNsub:Prod.fst ⁻¹' N⊆Lᶜ:=by
    intro z hz hzL;rw[hLx] at hzL;simp only[mem_preimage,mem_singleton_iff] at hzL;exact hx0 (hzL ▸ hz)
   have:=Za hNsub hsupp;rw[this,toReal_zero] at hF2;exact lt_irrefl _ hF2
  ·
   set g1:=-a'/b'
   set g0:=c'/b'
   have hLg:∀ p:Pt,p∈L↔p.2=g1*p.1+g0:=by
    intro p;rw[hLdef];simp only[Zc,g1,g0];constructor
    · intro h;field_simp;linarith
    · intro h;rw[h];field_simp;ring
   set G:Set (Z×EReal):={z | z.2=((g1*z.1+g0:Z):EReal)} with hG
   have hGc:IsClosed G:=isClosed_eq continuous_snd
    (continuous_coe_real_ereal.comp (by fun_prop))
   have hGpre:a8 ⁻¹' G=L:=by
    ext p;simp only[hG,mem_preimage,Zc,a8,coe_eq_coe_iff];exact(hLg p).symm
   set Nl:Set (Z×EReal):={z | (lam:Measure (Z×EReal)) {z}=0} with hNl
   have hNlm:MeasurableSet Nl:=ak _
   have hNlc:Nlᶜ.Countable:=by
    have:Nlᶜ={z | 0 < (lam:Measure (Z×EReal)) {z}}:= by ext z;simp[hNl,pos_iff_ne_zero]
    rw[this]
    exact Measure.countable_meas_pos_of_disjoint_iUnion
     (fun z=>Zd z) (fun x y kq=>Set.disjoint_singleton.mpr kq)
   have hnaF:IsFiniteMeasure (o μm):=by unfold o;infer_instance
   have vx:NullSingletonClass (o μm):=
    ⟨fun z=>cd μm z⟩
   have my:o μm (a8 ⁻¹' Nlᶜ)=0:=
    (hNlc.preimage (fun p q hpq=>by
     simp only[a8,Prod.mk.injEq,coe_eq_coe_iff] at hpq;exact Prod.ext hpq.1 hpq.2)).measure_zero _
   have wr:o μm L<=μm (a8 ⁻¹' (G∩Nl)):=by
    rw[preimage_inter,hGpre]
    calc o μm L<=o μm (L∩a8 ⁻¹' Nl)+
          o μm (a8 ⁻¹' Nlᶜ):= by
          refine(Zb (fun p hp=>?_)).trans (measure_union_le _ _)
          by_cases hpN:a8 p∈Nl
          · exact Or.inl ⟨hp,hpN⟩
          · exact Or.inr hpN
      _=o μm (L∩a8 ⁻¹' Nl):=by rw[my,add_zero]
      _<=μm (L∩a8 ⁻¹' Nl):=Measure.le_iff'.mp (aZ μm) _
   have hc3:=hdomre (G∩Nl) (hGc.measurableSet.inter hNlm)
   have mv:0 < (o μm L).toReal:=
    toReal_pos hLna (Z7 _ _)
   have hc4:(o μm L).toReal<=(μm (a8 ⁻¹' (G∩Nl))).toReal:=
    toReal_mono (Z7 _ _) wr
   have hGna:o (lam:Measure (Z×EReal))
     {z | z.2=((g1*z.1+g0:Z):EReal)}≠0:= by
    unfold o;rw[Measure.restrict_apply hGc.measurableSet];intro h0
    rw[show {z:Z×EReal | z.2=((g1*z.1+g0:Z):EReal)}∩
     {z | (lam:Measure (Z×EReal)) {z}=0}=G∩Nl from rfl,h0,
     toReal_zero] at hc3
    nlinarith
   have hlamG:=fZ hk hM SP hxP hlimP g1 g0 hGna
   set O:Set (Z×EReal):={z | (((g1*z.1+g0-1/2:Z)):EReal) < z.2/\
    z.2 < (((g1*z.1+g0+1/2:Z)):EReal)} with hO
   have hOo:IsOpen O:=by
    refine(isOpen_lt (continuous_coe_real_ereal.comp (by fun_prop)) continuous_snd).inter
     (isOpen_lt continuous_snd (continuous_coe_real_ereal.comp (by fun_prop)))
   have hOlam:((lam:Measure (Z×EReal)) O).toReal=1:=by
    have kk:Oᶜ⊆{z | z.2≠((g1*z.1+g0:Z):EReal)}:=by
     intro z hz hzG
     apply hz
     simp only[hO,Zc];rw[hzG]
     exact ⟨coe_lt_coe_iff.mpr (by linarith),
      coe_lt_coe_iff.mpr (by linarith)⟩
    have h0:=Za kk hlamG;have e:=aY lam hOo.measurableSet;rw[h0,toReal_zero,add_zero] at e;exact e
   have wc:=ad hlamψ hOo
    (show 1-δ < ((lam:Measure (Z×EReal)) O).toReal by rw[hOlam];linarith)
   obtain ⟨n,hn⟩:=wc.exists
   have hcount:aa (a8 ∘ A (c n)) (S.P (c n)) O<=
     ((S.P (c n)).filter (fun p=>|p.2-(s (c n)+H (c n)*g1)*p.1 -
      (t (c n)+H (c n)*g0)|<=H (c n)/2)).card:= by
    refine d5 _ _ _ _ (fun p qc hpO=>?_)
    simp only[Function.comp_apply,hA,a8,hO,Zc,
     coe_lt_coe_iff] at hpO
    obtain ⟨h1,h2⟩:=hpO;have hHn:=hH (c n)
    have hY:H (c n)*((p.2-s (c n)*p.1-t (c n))/H (c n)) =
      p.2-s (c n)*p.1-t (c n):=mul_div_cancel₀ _ hHn.ne'
    have kp:=mul_lt_mul_of_pos_left h1 hHn;have xo:=mul_lt_mul_of_pos_left h2 hHn;rw[abs_le];constructor <;> nlinarith
   have:=hHout (c n) (s (c n)+H (c n)*g1) (t (c n)+H (c n)*g0)
   have hcount':(aa (a8 ∘ A (c n)) (S.P (c n)) O:Z)<=
     ((S.P (c n)).filter (fun p=>|p.2-(s (c n)+H (c n)*g1)*p.1 -
      (t (c n)+H (c n)*g0)|<=H (c n)/2)).card:=by exact_mod_cast hcount
   linarith
 have hF5:¬ ∃ L,IsLine L/\μm Lᶜ=0:=by
  rintro ⟨L,hL,hLc⟩
  apply hF3
  have h1:o μm Lᶜ=0:=
   Za (fun _ h=>h) (le_antisymm
    ((Measure.le_iff'.mp (aZ μm) _).trans (le_of_eq hLc)) zero_le)
  exact le_antisymm ((measure_univ_le_add_compl L).trans (by rw[hF4 L hL,h1,add_zero]))
   zero_le
 have hF6:bG μm:=by
  rcases jj hk hM SW 1 hsqW hlimW (fun h=>hF3 (by rw[h];rfl)) with h | h
  · exact absurd h hF5
  · exact h
 have hF7:∀ L,IsLine L->μm L=0:=by
  intro L hL;have:=hF4 L hL;unfold o at this
  have hall:{z:Pt | μm {z}=0}=univ:=by ext z;simp only[Zc,mem_univ,iff_true];exact hF6 z
  rwa[hall,Measure.restrict_univ] at this
 refine ⟨fun x0=>?_,c,fun n=>W (c n),fun n=>A (c n),μ,fun n=>hWne _,hψm,
  fun n=>hWisl _,fun n=>hWcard _,fun n=>?_,hμψ,hF7⟩
 · have hv:μm (Prod.fst ⁻¹' {x0})=0:=
    hF7 _ ⟨1,0,x0,by simp,by ext p;simp⟩
   have h1:=hdomx {x0}ᶜ (Zd x0).compl;have e1:=aY f (Zd x0);have e2:=aY μ (measurable_fst (Zd x0));rw[preimage_compl] at h1;rw[hv,toReal_zero,zero_add] at e2;rw[e2] at h1;linarith
 · intro z hz
   obtain ⟨p,hp,rfl⟩:=Z5 hz;exact hWsq _ p hp
instance isFiniteMeasure_nonatomicPart {α:Type*} [MeasurableSpace α] (μ:Measure α)
  [IsFiniteMeasure μ]:IsFiniteMeasure (o μ):= by
 unfold o;infer_instance
theorem bc {α:Type*} [MeasurableSpace α]
  (a:PM α):(o (a:Measure α) univ).toReal<=1:= by
 have h:o (a:Measure α) univ<=1:=
  (Measure.le_iff'.mp (aZ _) univ).trans prob_le_one
 exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rwa[ENNReal.ofReal_one])
theorem ci {k M:ℕ} (S:FSeq k M) (x:ℕ->Pt →ᵃ[Z] Z)
  (R:Z) (hR:∀ n,∀ p∈S.P n,x n p∈Icc (-R) R) {c:PM Z}
  (w6:Tendsto (fun n=>ac (x n) (S.P n) (S.nonempty n)) atTop (𝓝 c))
  (hfreq:∃ᶠ n in atTop,(x n).linear=0):av (c:Measure Z):= by
 obtain ⟨φ,hφ,hφl⟩:=extraction_of_frequently_atTop hfreq
 have hconst:∀ n,∀ p,x (φ n) p=x (φ n) 0:=fun n p=>by
  have:=congrFun (AffineMap.decomp (x (φ n))) p;rw[this];simp[hφl n]
 have hcR:∀ n,x (φ n) 0∈Icc (-R) R:=fun n=>by
  obtain ⟨p,hp⟩:=S.nonempty (φ n);rw[<-hconst n p];exact hR _ p hp
 obtain ⟨c0,-,φ',hφ',hc⟩:=(isCompact_Icc (a:=-R) (b:=R)).tendsto_subseq hcR
 have hlim':Tendsto (fun n=>ac (x (φ (φ' n))) (S.P (φ (φ' n))) (S.nonempty _))
   atTop (𝓝 c):=w6.comp (hφ.comp hφ').tendsto_atTop
 have hball:∀ ε>0,(c:Measure Z) (closedBall c0 ε)=1:=by
  intro ε hε;refine bw hlim' isClosed_closedBall ?_
  filter_upwards [hc (Metric.closedBall_mem_nhds c0 hε)] with n hn p _
  rw[hconst];exact hn
 have hat:(c:Measure Z) {c0}=1:=by
  have ht:=tendsto_measure_cthickening_of_isClosed (μ:=(c:Measure Z)) (s:={c0})
   ⟨1,one_pos,Z7 _ _⟩ isClosed_singleton
  have mw:=ht.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:Z)));refine tendsto_nhds_unique mw (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε (hε:0 < ε)
  rw[cthickening_singleton _ hε.le,hball ε hε]
 unfold av o;rw[Measure.restrict_eq_zero]
 have kk:{z:Z | (c:Measure Z) {z}=0}⊆{c0}ᶜ:=by
  intro z hz hzc;rw[mem_singleton_iff] at hzc;rw[Zc,hzc,hat] at hz;exact one_ne_zero hz
 refine Za kk ?_;rw[prob_compl_eq_one_sub (Zd c0),hat,tsub_self]
theorem fJ (f:Pt →ᵃ[Z] Z) (hf:f.linear≠0) {R:Z} (hR:0 < R) :
  ∃ A:Pt ≃ᵃ[Z] Pt,∀ p,(A p).1=(f p+R)/(2*R):= by
 obtain ⟨v,hv⟩:∃ v,f.linear v≠0:= by
  by_contra h
  push Not at h;exact hf (LinearMap.ext h)
 let s:Pt →ᵃ[Z] Z:=(2*R)⁻¹ • (f+AffineMap.const Z Pt R)
 have hs:∀ p,s p=(f p+R)/(2*R):=fun p=>by
  simp[s,div_eq_inv_mul];ring
 have k5:s v≠s 0:=by
  rw[hs,hs]
  have h2R:(2*R)≠0:=by positivity
  intro h
  apply hv
  have:f.linear v=f v-f 0:=by have:=f.map_vadd 0 v;simp only[vadd_eq_add,add_zero] at this;linarith
  rw[this];field_simp at h;linarith
 obtain ⟨T,hT⟩:=bq s k5;exact ⟨T,fun p=>(hT p).trans (hs p)⟩
theorem cA {k M:ℕ} (hk:4<=k) (hM:1<=M) (S:FSeq k M)
  (x:ℕ->Pt →ᵃ[Z] Z) (R:Z) (hR:∀ n,∀ p∈S.P n,x n p∈Icc (-R) R)
  {c:PM Z}
  (w6:Tendsto (fun n=>ac (x n) (S.P n) (S.nonempty n)) atTop (𝓝 c))
  {δ:Z} (hδ:0 < δ) (hδa:2*δ < (o (c:Measure Z) univ).toReal) :
  (∀ t,((c:Measure Z) {t}).toReal<=δ)/\
  ∃ (φ:ℕ->ℕ) (W:ℕ->Z1 Pt) (A:ℕ->Pt ≃ᵃ[Z] Pt)
   (μ:PM Pt) (hW:∀ n,(W n).Nonempty),
   StrictMono φ/\(∀ n,IsIsland (S.P (φ n)) (W n))/\
   (∀ n,(1-δ)*(S.P (φ n)).card<=(W n).card)/\
   (∀ n,((W n).image (A n):Set Pt)⊆bp 1)/\
   Tendsto (fun n=>ac (A n) (W n) (hW n)) atTop (𝓝 μ)/\
   ∀ L,IsLine L->(μ:Measure Pt) L=0:= by
 have wc:∀ᶠ n in atTop,(x n).linear≠0:=by
  by_contra h
  rw[not_eventually] at h;simp only[ne_eq,not_not] at h;have:=ci S x R hR w6 h;unfold av at this;rw[this] at hδa;simp at hδa;linarith
 have hδ1:δ < 1:=by
  have:=bc c;linarith
 have kh:∀ᶠ n in atTop,(k:Z)<=(1-δ)*(S.P n).card:=by
  have h1:Tendsto (fun n=>((S.P n).card:Z)) atTop atTop:=
   tendsto_natCast_atTop_atTop.comp S.card_tendsto
  exact(h1.const_mul_atTop (by linarith)).eventually_ge_atTop _
 obtain ⟨N0,hN0⟩:=eventually_atTop.mp (wc.and kh)
 set R':=max R 1 with hR'
 have hR'pos:0 < R':=lt_of_lt_of_le one_pos (le_max_right _ _)
 have hcoord:∀ m,∃ A:Pt ≃ᵃ[Z] Pt,∀ p,(A p).1=(x (m+N0) p+R')/(2*R'):=
  fun m=>fJ _ (hN0 (m+N0) (by omega)).1 hR'pos
 choose A0 hA0 using hcoord
 have hshift:StrictMono (fun m:ℕ=>m+N0):=fun a b h=>by simp only;omega
 set S':=S.mapSeq (fun m=>m+N0) hshift A0 with hS'
 have kw:∀ m,∀ p∈S'.P m,p.1∈Icc (0:Z) 1:=by
  intro m z hz;obtain ⟨p,hp,rfl⟩:=Z5 hz;rw[hA0];obtain ⟨h1,h2⟩:=hR _ p hp;have kp:-R'<=x (m+N0) p:=le_trans (neg_le_neg (le_max_left R 1)) h1;have xo:x (m+N0) p<=R':=h2.trans (le_max_left R 1);constructor
  · exact div_nonneg (by linarith) (by positivity)
  · rw[div_le_one (by positivity)];linarith
 set g:Z->Z:=fun u=>(u+R')/(2*R') with hg
 have hgc:Continuous g:=by fun_prop
 have hginj:Injective g:=by
  intro u v huv;simp only[hg] at huv;field_simp at huv;linarith
 have hlim':Tendsto (fun m=>ac Prod.fst (S'.P m) (S'.nonempty m)) atTop
   (𝓝 (c.map hgc.measurable.aemeasurable)):= by
  have h0:Tendsto (fun m=>ac (x (m+N0)) (S.P (m+N0)) (S.nonempty _)) atTop
    (𝓝 c):=w6.comp hshift.tendsto_atTop
  have h1:=ax h0 hgc;refine h1.congr (fun m=>?_)
  refine Eq.trans ?_ (aH Prod.fst (A0 m).injective.injOn
   (S.nonempty _) (S'.nonempty m)).symm
  congr 1
  funext p
  simp only[Function.comp_apply,hA0,hg]
 have hδa':2*δ < (o ((c.map hgc.measurable.aemeasurable:PM Z):Measure Z)
   univ).toReal:= by
  rw[ProbabilityMeasure.toMeasure_map _ _,bz _ hgc.measurable hginj
   MeasurableSet.univ,preimage_univ]
  exact hδa
 have hbig':∀ m,(k:Z)<=(1-δ)*(S'.P m).card:=by
  intro m
  rw[show S'.P m=(S.P (m+N0)).image (A0 m) from rfl,
   Finset.card_image_of_injective _ (A0 m).injective]
  exact(hN0 (m+N0) (by omega)).2
 obtain ⟨hat,φ,W',A',μ,hW',hφ,hisl,hWc,xt,hμ,hL⟩:=
  de hk hM S' kw hlim' hδ hδa' hbig'
 refine ⟨fun u=>?_,fun n=>φ n+N0,fun n=>(W' n).image (A0 (φ n)).symm,
  fun n=>(A0 (φ n)).trans (A' n),μ,fun n=>(hW' n).image _,fun a b h=>?_,
  fun n=>?_,fun n=>?_,fun n=>?_,?_,hL⟩
 · have:=hat (g u)
   rwa[ProbabilityMeasure.toMeasure_map _ _,Measure.map_apply hgc.measurable
    (Zd _),show g ⁻¹' {g u}={u} by ext v;simp only[mem_preimage,mem_singleton_iff,hginj.eq_iff]] at this
 · simp only;have:=hφ h;omega
 · have h1:=(bu (A0 (φ n)).symm).isIsland_image (subset_univ _) (hisl n)
   have h2:((S'.P (φ n)).image (A0 (φ n)).symm)=S.P (φ n+N0):=by
    rw[show S'.P (φ n)=(S.P (φ n+N0)).image (A0 (φ n)) from rfl,Finset.image_image]
    have:((A0 (φ n)).symm ∘ (A0 (φ n)))=id:=by funext p;simp
    rw[this,Finset.image_id]
   rwa[h2] at h1
 · rw[Finset.card_image_of_injective _ (A0 (φ n)).symm.injective]
   have:=hWc n
   rwa[show S'.P (φ n)=(S.P (φ n+N0)).image (A0 (φ n)) from rfl,
    Finset.card_image_of_injective _ (A0 (φ n)).injective] at this
 · rw[Finset.image_image]
   convert xt n using 3
   funext w
   simp
 · refine hμ.congr (fun n=>?_)
   rw[aH _ (A0 (φ n)).symm.injective.injOn (hW' n)];congr 1
   funext w
   simp
end MarginalDichotomy
open MarginalDichotomy
theorem c7 {k M:ℕ} (hk:4<=k) (hM:1<=M) (S:FSeq k M)
  (x:ℕ->Pt →ᵃ[Z] Z) (R:Z) (hR:∀ n,∀ p∈S.P n,x n p∈Icc (-R) R)
  {b:PM Z}
  (w6:Tendsto (fun n=>ac (x n) (S.P n) (S.nonempty n)) atTop (𝓝 b)) :
  av (b:Measure Z)\/bG (b:Measure Z):= by
 by_cases hpa:av (b:Measure Z)
 · exact Or.inl hpa
 right
 have mv:0 < (o (b:Measure Z) univ).toReal:=by
  refine toReal_pos (fun h=>hpa ?_) (Z7 _ _);unfold av;exact Measure.measure_univ_eq_zero.mp h
 intro u
 have mx:∀ δ,0 < δ->δ < (o (b:Measure Z) univ).toReal/2->
   ((b:Measure Z) {u}).toReal<=δ:=
  fun δ hδ hδa=>(cA hk hM S x R hR w6 hδ (by linarith)).1 u
 have h0:((b:Measure Z) {u}).toReal<=0:=by
  refine le_of_forall_gt_imp_ge_of_dense (fun δ hδ=>?_);rcases lt_or_ge δ ((o (b:Measure Z) univ).toReal/2) with h | h
  · exact mx δ hδ h
  · exact(mx ((o (b:Measure Z) univ).toReal/4) (by linarith)
     (by linarith)).trans (by linarith)
 have:=le_antisymm h0 toReal_nonneg;exact(toReal_eq_zero_iff _).mp this |>.resolve_right (Z7 _ _)
theorem c6 {k M:ℕ} (hk:4<=k) (hM:1<=M) (S:FSeq k M)
  (x:ℕ->Pt →ᵃ[Z] Z) (R:Z) (hR:∀ n,∀ p∈S.P n,x n p∈Icc (-R) R)
  {b:PM Z}
  (w6:Tendsto (fun n=>ac (x n) (S.P n) (S.nonempty n)) atTop (𝓝 b))
  (hna:¬ av (b:Measure Z)) :
  ∃ (c R':Z) (φ:ℕ->ℕ) (W:ℕ->Z1 Pt) (A:ℕ->Pt ≃ᵃ[Z] Pt)
   (μ:PM Pt) (hW:∀ n,(W n).Nonempty),
   0 < c/\StrictMono φ/\(∀ n,IsIsland (S.P (φ n)) (W n))/\
   (∀ n,c*(S.P (φ n)).card<=(W n).card)/\
   (∀ n,((W n).image (A n):Set Pt)⊆bp R')/\
   Tendsto (fun n=>ac (A n) (W n) (hW n)) atTop (𝓝 μ)/\
   ∀ L,IsLine L->(μ:Measure Pt) L=0:= by
 have mv:0 < (o (b:Measure Z) univ).toReal:=by
  refine toReal_pos (fun h=>hna ?_) (Z7 _ _);unfold av;exact Measure.measure_univ_eq_zero.mp h
 set a:=(o (b:Measure Z) univ).toReal
 have ha1:a<=1:=bc b
 obtain ⟨-,φ,W,A,μ,hW,hφ,hisl,hWc,xt,hμ,hL⟩:=
  cA hk hM S x R hR w6 (δ:=a/4) (by positivity) (by linarith)
 exact ⟨1-a/4,1,φ,W,A,μ,hW,by linarith,hφ,hisl,hWc,xt,hμ,hL⟩
end BLBC
end
section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace BLBC
open scoped Classical
namespace AtomlessBlock
section Ceil
variable {Ns:ℕ -> ℕ}
theorem bH (hN:Tendsto Ns atTop atTop) {a:Z} (ha:0<=a) :
  Tendsto (fun n=>(⌈a*Ns n⌉₊:Z)/Ns n) atTop (𝓝 a):= by
 have h1:Tendsto (fun n=>a+1/(Ns n:Z)) atTop (𝓝 (a+0)):=
  tendsto_const_nhds.add (a9 hN)
 rw[add_zero] at h1;refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
 · filter_upwards [hN.eventually_ge_atTop 1] with n hn
   have v1:(0:Z) < Ns n:=by exact_mod_cast hn
   rw[le_div_iff₀ v1];exact Nat.le_ceil _
 · filter_upwards [hN.eventually_ge_atTop 1] with n hn
   have v1:(0:Z) < Ns n:=by exact_mod_cast hn
   rw[div_le_iff₀ v1,add_mul,one_div_mul_cancel v1.ne']
   exact(Nat.ceil_lt_add_one (by positivity)).le
theorem ba (hN:Tendsto Ns atTop atTop) {b:Z} (wf:0<=b) (hb:b < 1) :
  ∀ᶠ n in atTop,⌈b*Ns n⌉₊ < Ns n:= by
 filter_upwards [hN.eventually_ge_atTop ⌈1/(1-b)⌉₊] with n hn
 have h1:1/(1-b)<=Ns n:=(Nat.le_ceil _).trans (by exact_mod_cast hn)
 rw[div_le_iff₀ (by linarith)] at h1
 have h2:=Nat.ceil_lt_add_one (by positivity:0<=b*Ns n)
 have:(⌈b*Ns n⌉₊:Z) < Ns n:=by nlinarith
 exact_mod_cast this
theorem aP (hN:Tendsto Ns atTop atTop) {a b:Z} (ha:0<=a)
  (vz:a < b):∀ᶠ n in atTop,⌈a*Ns n⌉₊ < ⌈b*Ns n⌉₊:= by
 filter_upwards [hN.eventually_ge_atTop ⌈1/(b-a)⌉₊] with n hn
 have h1:1/(b-a)<=Ns n:=(Nat.le_ceil _).trans (by exact_mod_cast hn)
 rw[div_le_iff₀ (by linarith)] at h1
 have h2:=Nat.ceil_lt_add_one (by positivity:0<=a*Ns n)
 have h3:=Nat.le_ceil (b*Ns n)
 have:(⌈a*Ns n⌉₊:Z) < ⌈b*Ns n⌉₊:=by nlinarith
 exact_mod_cast this
theorem bU {a b:Z} (vz:a<=b) (N:ℕ):⌈a*N⌉₊<=⌈b*N⌉₊:=
 Nat.ceil_mono (Z9 vz (Z6 _))
theorem fi (hN:Tendsto Ns atTop atTop) {a s b:Z} (ha:0<=a) (hs:0<=s)
  (vz:a < b) (e:Z) :
  Tendsto (fun n=>((⌈s*Ns n⌉₊:Z)+e - ⌈a*Ns n⌉₊) /
   ((⌈b*Ns n⌉₊:Z)+1 - ⌈a*Ns n⌉₊)) atTop (𝓝 ((s-a)/(b-a))):= by
 have hb:0<=b:=by linarith
 have mq:=a9 hN
 have hnum:Tendsto (fun n=>(⌈s*Ns n⌉₊:Z)/Ns n+e*(1/Ns n) -
   (⌈a*Ns n⌉₊:Z)/Ns n) atTop (𝓝 (s+e*0-a)):=
  ((bH hN hs).add (mq.const_mul e)).sub (bH hN ha)
 have hden:Tendsto (fun n=>(⌈b*Ns n⌉₊:Z)/Ns n+1*(1/Ns n) -
   (⌈a*Ns n⌉₊:Z)/Ns n) atTop (𝓝 (b+1*0-a)):=
  ((bH hN hb).add (mq.const_mul 1)).sub (bH hN ha)
 rw[mul_zero,add_zero] at hnum hden
 refine(hnum.div hden (by linarith)).congr' ?_
 filter_upwards [hN.eventually_ge_atTop 1] with n hn
 have v1:(Ns n:Z)≠0:=by
  have:(0:Z) < Ns n:=by exact_mod_cast hn
  exact this.ne'
 have e1:(⌈s*Ns n⌉₊:Z)/Ns n+e*(1/Ns n)-(⌈a*Ns n⌉₊:Z)/Ns n =
   ((⌈s*Ns n⌉₊:Z)+e - ⌈a*Ns n⌉₊)/Ns n:=by ring
 have e2:(⌈b*Ns n⌉₊:Z)/Ns n+1*(1/Ns n)-(⌈a*Ns n⌉₊:Z)/Ns n =
   ((⌈b*Ns n⌉₊:Z)+1 - ⌈a*Ns n⌉₊)/Ns n:=by ring
 simp only[Pi.div_apply];rw[e1,e2,div_div_div_cancel_right₀ v1]
end Ceil
theorem cx {P:Z1 Pt} {x:Pt->Z} (hx:InjOn x P) {i j:ℕ} (hij:i<=j)
  (hj:j < P.card) :
  (P.filter (fun p=>val (P.image x) i<=x p/\x p<=val (P.image x) j)).card=j+1-i:=
 (bK hx (fun y=>val (P.image x) i<=y/\y<=val (P.image x) j)).trans
  (ff hij (by rw[Finset.card_image_of_injOn hx];exact hj))
theorem fd {P:Z1 Pt} {x:Pt->Z} (hx:InjOn x P) {i j:ℕ}
  (hij:i<=j) (hj:j < P.card) :
  (P.filter (fun p=>val (P.image x) i<=x p/\x p < val (P.image x) j)).card=j-i:=
 (bK hx (fun y=>val (P.image x) i<=y/\y < val (P.image x) j)).trans
  (fe hij (by rw[Finset.card_image_of_injOn hx];exact hj))
theorem gi {P:Z1 Pt} {x:Pt →ᵃ[Z] Z} {α β y:Z} (hαβ:α < β)
  (hy:y<=β) :
  aa (fun p=>(x p-α)/(β-α)) (bD P x α β)
   (Iic ((y-α)/(β-α)))=(P.filter (fun p=>α<=x p/\x p<=y)).card:= by
 unfold aa bD;rw[Finset.filter_filter];congr 1;refine filter_congr (fun p _=>?_);rw[mem_Iic,div_le_div_iff_of_pos_right (sub_pos.mpr hαβ)];constructor
 · rintro ⟨⟨h1,_⟩,h3⟩;exact ⟨h1,by linarith⟩
 · rintro ⟨h1,h2⟩;exact ⟨⟨h1,h2.trans hy⟩,by linarith⟩
theorem gh {P:Z1 Pt} {x:Pt →ᵃ[Z] Z} {α β y:Z} (hαβ:α < β)
  (hy:y<=β) :
  aa (fun p=>(x p-α)/(β-α)) (bD P x α β)
   (Iio ((y-α)/(β-α)))=(P.filter (fun p=>α<=x p/\x p < y)).card:= by
 unfold aa bD;rw[Finset.filter_filter];congr 1;refine filter_congr (fun p _=>?_);rw[mem_Iio,div_lt_div_iff_of_pos_right (sub_pos.mpr hαβ)];constructor
 · rintro ⟨⟨h1,_⟩,h3⟩;exact ⟨h1,by linarith⟩
 · rintro ⟨h1,h2⟩;exact ⟨⟨h1,(h2.trans_le hy).le⟩,by linarith⟩
variable {k M:ℕ}
noncomputable def Vs (S:FSeq k M) (x:ℕ->Pt →ᵃ[Z] Z) (n:ℕ):Z1 Z:=
 (S.P n).image (x n)
noncomputable def Qs (S:FSeq k M) (x:ℕ->Pt →ᵃ[Z] Z) (n:ℕ) (s:Z):Z:=
 Qf (Vs S x n) s
noncomputable def Rs (S:FSeq k M) (x:ℕ->Pt →ᵃ[Z] Z) (n:ℕ) (a b s:Z):Z:=
 (Qs S x n s-Qs S x n a)/(Qs S x n b-Qs S x n a)
section Sequence
variable {S:FSeq k M} {x:ℕ -> Pt →ᵃ[Z] Z}
theorem gl (ms:∀ n,InjOn (x n) (S.P n)) (n:ℕ):(Vs S x n).card=(S.P n).card:=
 Finset.card_image_of_injOn (ms n)
theorem ds (ms:∀ n,InjOn (x n) (S.P n)) (n:ℕ) (s:Z) :
  Qs S x n s=val (Vs S x n) ⌈s*(S.P n).card⌉₊:= by
 rw[Qs,Qf,gl ms]
theorem bC (n:ℕ):Monotone (Qs S x n):=kc _
theorem d0 (n:ℕ) (s:Z):∃ p∈S.P n,x n p=Qs S x n s:=by
 have hV:0 < (Vs S x n).card:=Finset.card_pos.mpr ((S.nonempty n).image _);obtain ⟨p,hp,hpx⟩:=Z5 (ke hV s);exact ⟨p,hp,hpx⟩
theorem aG {φ:ℕ->ℕ} (hφ:StrictMono φ) :
  Tendsto (fun n=>(S.P (φ n)).card) atTop atTop:=
 S.card_tendsto.comp hφ.tendsto_atTop
theorem a6 (ms:∀ n,InjOn (x n) (S.P n)) {φ:ℕ->ℕ} (hφ:StrictMono φ)
  {a b:Z} (ha:0<=a) (vz:a < b) (hb:b < 1) :
  ∀ᶠ n in atTop,Qs S x (φ n) a < Qs S x (φ n) b:= by
 filter_upwards [aP (aG hφ) ha vz,
  ba (aG hφ) (ha.trans vz.le) hb] with n h1 h2
 rw[ds ms,ds ms]
 exact dR h1 (by rw[gl ms];exact h2)
theorem jb (ms:∀ n,InjOn (x n) (S.P n)) {n:ℕ} {a b:Z} (vz:a<=b)
  (hb:⌈b*(S.P n).card⌉₊ < (S.P n).card) :
  (bD (S.P n) (x n) (Qs S x n a) (Qs S x n b)).card =
   ⌈b*(S.P n).card⌉₊ + 1 - ⌈a*(S.P n).card⌉₊:= by
 unfold bD;rw[ds ms,ds ms];exact cx (ms n) (bU vz _) hb
def dD (S:FSeq k M) (x:ℕ->Pt →ᵃ[Z] Z) (ψ:ℕ->ℕ) (Rl:ℚ×ℚ×ℚ->Z):Prop:=
 StrictMono ψ/\∀ w:ℚ×ℚ×ℚ,
  Tendsto (fun n=>max 0 (min 1 (Rs S x (ψ n) w.1 w.2.1 w.2.2))) atTop (𝓝 (Rl w))
theorem iH (S:FSeq k M) (x:ℕ->Pt →ᵃ[Z] Z):∃ a Rl,dD S x a Rl:=by
 obtain ⟨a,hψ,Rl,h⟩:=jo
  (fun n (w:ℚ×ℚ×ℚ)=>max 0 (min 1 (Rs S x n w.1 w.2.1 w.2.2)))
  (fun n w=>⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩)
 exact ⟨a,Rl,hψ,h⟩
theorem b4 (ms:∀ n,InjOn (x n) (S.P n)) {c:ℕ->ℕ} {Rl:ℚ×ℚ×ℚ->Z}
  (hD:dD S x c Rl) {a s b:ℚ} (ha:0<=a) (has:a<=s) (hsb:s<=b) (vz:a < b)
  (hb:b < 1) :
  Tendsto (fun n=>Rs S x (c n) a b s) atTop (𝓝 (Rl (a,b,s))):= by
 refine(hD.2 (a,b,s)).congr' ?_
 filter_upwards [a6 ms hD.1 (a:=(a:Z)) (b:=(b:Z)) (by exact_mod_cast ha)
  (by exact_mod_cast vz) (by exact_mod_cast hb)] with n hn
 have h1:=bC (S:=S) (x:=x) (c n) (show (a:Z)<=s by exact_mod_cast has)
 have h2:=bC (S:=S) (x:=x) (c n) (show (s:Z)<=b by exact_mod_cast hsb)
 have hd:0 < Qs S x (c n) b-Qs S x (c n) a:=sub_pos.mpr hn
 have hR0:0<=Rs S x (c n) a b s:=div_nonneg (by linarith) hd.le
 have hR1:Rs S x (c n) a b s<=1:=by rw[Rs,div_le_one hd];linarith
 rw[min_eq_right hR1,max_eq_right hR0]
theorem cE (ms:∀ n,InjOn (x n) (S.P n)) {c:ℕ->ℕ} {Rl:ℚ×ℚ×ℚ->Z}
  (hD:dD S x c Rl) {a s b:ℚ} (ha:0<=a) (has:a<=s) (hsb:s<=b) (vz:a < b)
  (hb:b < 1) {e:ℕ->ℕ} (hθ:StrictMono e) :
  Tendsto (fun n=>Rs S x (c (e n)) a b s) atTop (𝓝 (Rl (a,b,s))):=
 (b4 ms hD ha has hsb vz hb).comp hθ.tendsto_atTop
def bb (S:FSeq k M) (x:ℕ->Pt →ᵃ[Z] Z):Prop:=
 ∃ (c:Z) (φ:ℕ->ℕ) (α β:ℕ->Z) (ν:PM Z)
  (hB:∀ n,(bD (S.P (φ n)) (x (φ n)) (α n) (β n)).Nonempty),
  0 < c/\StrictMono φ/\(∀ n,α n < β n)/\
  (∀ n,∃ p∈S.P (φ n),x (φ n) p=α n)/\(∀ n,∃ p∈S.P (φ n),x (φ n) p=β n)/\
  (∀ n,c*(S.P (φ n)).card<=
   (bD (S.P (φ n)) (x (φ n)) (α n) (β n)).card)/\
  Tendsto (fun n=>ac (fun p=>(x (φ n) p-α n)/(β n-α n))
   (bD (S.P (φ n)) (x (φ n)) (α n) (β n)) (hB n)) atTop (𝓝 ν)/\
  bG (ν:Measure Z)
theorem eW (hk:4<=k) (hM:1<=M) (H:¬ bb S x) {c:Z}
  {φ:ℕ->ℕ} {α β:ℕ->Z} {a:PM Z}
  (hB:∀ n,(bD (S.P (φ n)) (x (φ n)) (α n) (β n)).Nonempty)
  (hc:0 < c) (hφ:StrictMono φ) (hαβ:∀ n,α n < β n)
  (hα:∀ n,∃ p∈S.P (φ n),x (φ n) p=α n) (hβ:∀ n,∃ p∈S.P (φ n),x (φ n) p=β n)
  (kh:∀ n,c*(S.P (φ n)).card<=
   (bD (S.P (φ n)) (x (φ n)) (α n) (β n)).card)
  (hν:Tendsto (fun n=>ac (fun p=>(x (φ n) p-α n)/(β n-α n))
   (bD (S.P (φ n)) (x (φ n)) (α n) (β n)) (hB n)) atTop (𝓝 a)) :
  av (a:Measure Z):= by
 have hBisl:∀ n,IsIsland (S.P (φ n))
   (bD (S.P (φ n)) (x (φ n)) (α n) (β n)):=fun n=>
  ⟨filter_subset _ _,(x (φ n)) ⁻¹' Icc (α n) (β n),
   (convex_Icc _ _).affine_preimage _,by
    ext p
    simp only[bD,coe_filter,Zc,mem_inter_iff,
     Finset.mem_coe,mem_preimage,mem_Icc]⟩
 let S₁:FSeq k M:=⟨fun n=>bD (S.P (φ n)) (x (φ n)) (α n) (β n),
  fun n=>(S.inF _).island (hBisl n),hB,
  aL (g:=fun n=>(S.P (φ n)).card) hc
   (S.card_tendsto.comp hφ.tendsto_atTop) kh⟩
 have hy:∀ n,∃ y:Pt →ᵃ[Z] Z,∀ p,y p=(x (φ n) p-α n)/(β n-α n):=fun n=>
  ⟨(β n-α n)⁻¹ • (x (φ n)-AffineMap.const Z Pt (α n)),fun p=>by simp[div_eq_inv_mul]⟩
 choose y hy using hy
 have hlimy:Tendsto (fun n=>ac (y n) (S₁.P n) (S₁.nonempty n)) atTop (𝓝 a):=by
  refine hν.congr (fun n=>?_)
  have:(fun p=>(x (φ n) p-α n)/(β n-α n))=⇑(y n):=
   funext (fun p=>(hy n p).symm)
  simp only[this];rfl
 have hyR:∀ n,∀ p∈S₁.P n,y n p∈Icc (-1:Z) 1:=by
  intro n p hp;have hp':p∈bD (S.P (φ n)) (x (φ n)) (α n) (β n):=hp;simp only[bD,mem_filter] at hp';obtain ⟨-,h1,h2⟩:=hp';have hd:0 < β n-α n:=sub_pos.mpr (hαβ n);rw[hy n p];constructor
  · have:0<=(x (φ n) p-α n)/(β n-α n):=div_nonneg (by linarith) hd.le
    linarith
  · rw[div_le_one hd];linarith
 rcases c7 hk hM S₁ y 1 hyR hlimy with h | h
 · exact h
 · exact absurd ⟨c,φ,α,β,a,hB,hc,hφ,hαβ,hα,hβ,kh,hν,h⟩ H
theorem d9 (ms:∀ n,InjOn (x n) (S.P n)) {n:ℕ} {a s b:Z} (has:a<=s)
  (hsb:s<=b) (mu:Qs S x n a < Qs S x n b)
  (hb:⌈b*(S.P n).card⌉₊ < (S.P n).card) :
  ((bD (S.P n) (x n) (Qs S x n a) (Qs S x n b)).card:Z) =
    (⌈b*(S.P n).card⌉₊:Z)+1 - ⌈a*(S.P n).card⌉₊/\
  (aa (fun p=>(x n p-Qs S x n a)/(Qs S x n b-Qs S x n a))
    (bD (S.P n) (x n) (Qs S x n a) (Qs S x n b))
    (Iic (Rs S x n a b s)):Z)=(⌈s*(S.P n).card⌉₊:Z)+1 - ⌈a*(S.P n).card⌉₊/\
  (aa (fun p=>(x n p-Qs S x n a)/(Qs S x n b-Qs S x n a))
    (bD (S.P n) (x n) (Qs S x n a) (Qs S x n b))
    (Iio (Rs S x n a b s)):Z)=(⌈s*(S.P n).card⌉₊:Z)+0 - ⌈a*(S.P n).card⌉₊:= by
 have has':=bU has (S.P n).card;have y4:=bU hsb (S.P n).card;have hQ:Qs S x n s<=Qs S x n b:=bC n hsb;refine ⟨?_,?_,?_⟩
 · rw[jb ms (has.trans hsb) hb,Nat.cast_sub (by omega)]
   push_cast;ring
 · rw[Rs,gi mu hQ,ds ms,ds ms,Vs,
    cx (ms n) has' (by omega),Nat.cast_sub (by omega)]
   push_cast;ring
 · rw[Rs,gh mu hQ,ds ms,ds ms,Vs,
    fd (ms n) has' (by omega),Nat.cast_sub has']
   ring
theorem js (hk:4<=k) (hM:1<=M) (ms:∀ n,InjOn (x n) (S.P n))
  (H:¬ bb S x) {c:ℕ->ℕ} (hψ:StrictMono c) {a b:Z} (ha:0<=a)
  (vz:a < b) (hb:b < 1) :
  ∃ e:ℕ->ℕ,StrictMono e/\∃ f:PM Z,av (f:Measure Z)/\
   ∀ s z:Z,a<=s->s<=b->((f:Measure Z) (Iio z)).toReal < (s-a)/(b-a)->
    (s-a)/(b-a) < ((f:Measure Z) (Iic z)).toReal->
    Tendsto (fun n=>Rs S x (c (e n)) a b s) atTop (𝓝 z):= by
 have hN:=aG (S:=S) hψ
 obtain ⟨n0,hn0⟩:=eventually_atTop.mp ((aP hN ha vz).and
  (ba hN (ha.trans vz.le) hb))
 obtain ⟨φ,hφd⟩:∃ φ:ℕ->ℕ,φ=fun n=>c (n+n0):=⟨_,rfl⟩
 have hφ:StrictMono φ:=by rw[hφd];exact hψ.comp (strictMono_id.add_const n0)
 have hcond:∀ n,⌈a*(S.P (φ n)).card⌉₊ < ⌈b*(S.P (φ n)).card⌉₊/\
   ⌈b*(S.P (φ n)).card⌉₊ < (S.P (φ n)).card:=fun n=>by
  rw[hφd];exact hn0 (n+n0) (by omega)
 have mu:∀ n,Qs S x (φ n) a < Qs S x (φ n) b:=fun n=>by
  rw[ds ms,ds ms]
  exact dR (hcond n).1 (by rw[gl ms];exact(hcond n).2)
 have hB:∀ n,(bD (S.P (φ n)) (x (φ n)) (Qs S x (φ n) a)
   (Qs S x (φ n) b)).Nonempty:=fun n=>by
  obtain ⟨p,hp,hpx⟩:=d0 (S:=S) (x:=x) (φ n) a;exact ⟨p,Z4 ⟨hp,hpx.ge,hpx.le.trans (mu n).le⟩⟩
 have kh:∀ n,(b-a)/2*(S.P (φ n)).card<=(bD (S.P (φ n)) (x (φ n))
   (Qs S x (φ n) a) (Qs S x (φ n) b)).card:=fun n=>by
  rw[(d9 ms (n:=φ n) (s:=a) le_rfl vz.le (mu n) (hcond n).2).1];have h1:=Nat.le_ceil (b*(S.P (φ n)).card)
  have h2:=Nat.ceil_lt_add_one (by positivity:0<=a*(S.P (φ n)).card)
  have:(0:Z)<=(S.P (φ n)).card:=Z6 _;nlinarith
 obtain ⟨e,f,hθ,w6⟩:=ah
  (fun n p=>(x (φ n) p-Qs S x (φ n) a)/(Qs S x (φ n) b-Qs S x (φ n) a))
  (fun n=>bD (S.P (φ n)) (x (φ n)) (Qs S x (φ n) a) (Qs S x (φ n) b)) hB
  (K:=Icc (0:Z) 1) isCompact_Icc (fun n p hp=>by
   simp only[bD,mem_filter] at hp;have hd:=sub_pos.mpr (mu n)
   exact ⟨div_nonneg (by linarith [hp.2.1]) hd.le,by rw[div_le_one hd];linarith [hp.2.2]⟩)
 have hpa:av (f:Measure Z):=
  eW hk hM H (φ:=fun n=>φ (e n)) (fun n=>hB (e n))
   (by linarith:0 < (b-a)/2) (hφ.comp hθ) (fun n=>mu (e n))
   (fun n=>d0 _ _) (fun n=>d0 _ _) (fun n=>kh (e n)) w6
 refine ⟨fun n=>e n+n0,(strictMono_id.add_const n0).comp hθ,f,hpa,?_⟩;intro s z has hsb ko wk;have hNθ:=aG (S:=S) (hφ.comp hθ)
 have key:Tendsto (fun n=>Rs S x (φ (e n)) a b s) atTop (𝓝 z):=by
  refine eT w6
   (lo:=fun i=>((⌈s*(S.P (φ (e i))).card⌉₊:Z)+1 - ⌈a*(S.P (φ (e i))).card⌉₊) /
    ((⌈b*(S.P (φ (e i))).card⌉₊:Z)+1 - ⌈a*(S.P (φ (e i))).card⌉₊))
   (hi:=fun i=>((⌈s*(S.P (φ (e i))).card⌉₊:Z)+0 - ⌈a*(S.P (φ (e i))).card⌉₊) /
    ((⌈b*(S.P (φ (e i))).card⌉₊:Z)+1 - ⌈a*(S.P (φ (e i))).card⌉₊))
   (fi hNθ ha (ha.trans has) vz 1) (fi hNθ ha (ha.trans has) vz 0)
   (Eventually.of_forall (fun i=>?_)) (Eventually.of_forall (fun i=>?_)) ko wk
  · obtain ⟨e1,e2,-⟩:=d9 ms (n:=φ (e i)) has hsb (mu (e i)) (hcond (e i)).2
    rw[e1,e2]
    have mv:(0:Z) < (⌈b*(S.P (φ (e i))).card⌉₊:Z)+1 -
      ⌈a*(S.P (φ (e i))).card⌉₊:= by
     have:(⌈a*(S.P (φ (e i))).card⌉₊:Z) < ⌈b*(S.P (φ (e i))).card⌉₊:= by exact_mod_cast (hcond (e i)).1
     linarith
    rw[div_mul_cancel₀ _ mv.ne']
  · obtain ⟨e1,-,e3⟩:=d9 ms (n:=φ (e i)) has hsb (mu (e i)) (hcond (e i)).2
    rw[e1,e3]
    have mv:(0:Z) < (⌈b*(S.P (φ (e i))).card⌉₊:Z)+1 -
      ⌈a*(S.P (φ (e i))).card⌉₊:= by
     have:(⌈a*(S.P (φ (e i))).card⌉₊:Z) < ⌈b*(S.P (φ (e i))).card⌉₊:= by exact_mod_cast (hcond (e i)).1
     linarith
    rw[div_mul_cancel₀ _ mv.ne']
 subst hφd;exact key
def j2 (Rl:ℚ×ℚ×ℚ->Z) (u v:ℚ):Set Z:=
 {s | ∃ p₁ p₂:ℚ,u<=p₁/\(p₁:Z) < s/\s < p₂/\p₂<=v/\Rl (u,v,p₁)=Rl (u,v,p₂)}
theorem dF (hk:4<=k) (hM:1<=M) (ms:∀ n,InjOn (x n) (S.P n))
  (H:¬ bb S x) {c:ℕ->ℕ} {Rl:ℚ×ℚ×ℚ->Z} (hD:dD S x c Rl)
  {u v:ℚ} (hu:0<=u) (huv:u < v) (hv:v < 1) :
  volume (Ioo (u:Z) v \ j2 Rl u v)=0:= by
 have hu':(0:Z)<=u:=by exact_mod_cast hu
 have vw:(u:Z) < v:=by exact_mod_cast huv
 obtain ⟨e,hθ,f,hpa,hq⟩:=js hk hM ms H hD.1 hu' vw
  (by exact_mod_cast hv)
 refine Za ?_ (eh hpa vw.le)
 rintro s ⟨hs,hns⟩
 refine ⟨hs,fun hsJ=>hns ?_⟩;rw[mem_iUnion₂] at hsJ;obtain ⟨z,-,hsz⟩:=hsJ
 have hvu:(0:Z) < v-u:=by linarith
 have hval:∀ p:ℚ,(u:Z)+(v-u)*((f:Measure Z) (Iio z)).toReal < p->
   (p:Z) < u+(v-u)*((f:Measure Z) (Iic z)).toReal->u<=p->p<=v->
   Rl (u,v,p)=z:= by
  intro p h1 h2 h3 h4
  have h3':(u:Z)<=p:=by exact_mod_cast h3
  have h4':(p:Z)<=v:=by exact_mod_cast h4
  have x1:=hq p z h3' h4' (by rw[lt_div_iff₀ hvu];linarith)
   (by rw[div_lt_iff₀ hvu];linarith)
  exact tendsto_nhds_unique (cE ms hD hu h3 h4 huv hv hθ) x1
 obtain ⟨p₁,hp₁a,hp₁b⟩:=exists_rat_btwn (max_lt hsz.1 hs.1);obtain ⟨p₂,hp2a,hp2b⟩:=exists_rat_btwn (lt_min hsz.2 hs.2);have e1:=le_max_left (u+(v-u)*((f:Measure Z) (Iio z)).toReal) (u:Z);have e2:=le_max_right (u+(v-u)*((f:Measure Z) (Iio z)).toReal) (u:Z);have e3:=min_le_left (u+(v-u)*((f:Measure Z) (Iic z)).toReal) (v:Z);have e4:=min_le_right (u+(v-u)*((f:Measure Z) (Iic z)).toReal) (v:Z)
 have hp1u:u<=p₁:=by exact_mod_cast (e2.trans hp₁a.le)
 have hp2v:p₂<=v:=by exact_mod_cast (hp2b.le.trans e4)
 have hp1v:p₁<=v:=by exact_mod_cast (hp₁b.trans hs.2).le
 have hp2u:u<=p₂:=by exact_mod_cast (hs.1.trans hp2a).le
 refine ⟨p₁,p₂,hp1u,hp₁b,hp2a,hp2v,?_⟩
 rw[hval p₁ (by linarith) (by linarith [hsz.2]) hp1u hp1v,
  hval p₂ (by linarith [hsz.1]) (by linarith) hp2u hp2v]
def Lft (S:FSeq k M) (x:ℕ->Pt →ᵃ[Z] Z) (ψ:ℕ->ℕ) (t lo hi:Z):Prop:=
 ∀ η:Z,0 < η->∀ᶠ n in atTop,0 < Qs S x (ψ n) t-Qs S x (ψ n) hi/\
  Qs S x (ψ n) hi-Qs S x (ψ n) lo<=η*(Qs S x (ψ n) t-Qs S x (ψ n) hi)
def Rgt (S:FSeq k M) (x:ℕ->Pt →ᵃ[Z] Z) (ψ:ℕ->ℕ) (t lo hi:Z):Prop:=
 ∀ η:Z,0 < η->∀ᶠ n in atTop,0 < Qs S x (ψ n) lo-Qs S x (ψ n) t/\
  Qs S x (ψ n) hi-Qs S x (ψ n) lo<=η*(Qs S x (ψ n) lo-Qs S x (ψ n) t)
theorem jZ {b:ℕ->ℕ} {t lo hi lo' hi':Z} (h:Lft S x b t lo hi) (hlo:lo<=lo')
  (hhi:hi'<=hi):Lft S x b t lo' hi':= by
 intro a hη
 filter_upwards [h a hη] with n ⟨h1,h2⟩
 have e1:=bC (S:=S) (x:=x) (b n) hlo;have e2:=bC (S:=S) (x:=x) (b n) hhi
 refine ⟨by linarith,?_⟩
 have:=Z8 (show Qs S x (b n) t-Qs S x (b n) hi<=
  Qs S x (b n) t-Qs S x (b n) hi' by linarith) hη.le
 linarith
theorem jW {b:ℕ->ℕ} {t lo hi lo' hi':Z} (h:Rgt S x b t lo hi) (hlo:lo<=lo')
  (hhi:hi'<=hi):Rgt S x b t lo' hi':= by
 intro a hη
 filter_upwards [h a hη] with n ⟨h1,h2⟩
 have e1:=bC (S:=S) (x:=x) (b n) hlo;have e2:=bC (S:=S) (x:=x) (b n) hhi
 refine ⟨by linarith,?_⟩
 have:=Z8 (show Qs S x (b n) lo-Qs S x (b n) t<=
  Qs S x (b n) lo'-Qs S x (b n) t by linarith) hη.le
 linarith
theorem i6 (ms:∀ n,InjOn (x n) (S.P n)) {e:ℕ->ℕ} {Rl:ℚ×ℚ×ℚ->Z}
  (hD:dD S x e Rl) {u v t p₁ p₂:ℚ} (hu:0<=u) (huv:u < v) (hvt:v < t)
  (ht:t < 1) (hR:Rl (u,t,v)<=1/2) (h1:u<=p₁) (h12:p₁<=p₂) (h2:p₂<=v)
  (hc:Rl (u,v,p₁)=Rl (u,v,p₂)):Lft S x e t p₁ p₂:= by
 intro c hη
 have e1:=(b4 ms hD hu huv.le hvt.le (huv.trans hvt) ht).eventually
  (gt_mem_nhds (show Rl (u,t,v) < 2/3 by linarith))
 have hdiff:Tendsto (fun n=>Rs S x (e n) u v p₂-Rs S x (e n) u v p₁) atTop
   (𝓝 (Rl (u,v,p₂)-Rl (u,v,p₁))):=
  (b4 ms hD hu (h1.trans h12) h2 huv (hvt.trans ht)).sub
   (b4 ms hD hu h1 (h12.trans h2) huv (hvt.trans ht))
 rw[hc,sub_self] at hdiff
 have e2:=hdiff.eventually (gt_mem_nhds (show (0:Z) < c/2 by positivity))
 have e3:=a6 ms hD.1 (a:=(u:Z)) (b:=(v:Z)) (by exact_mod_cast hu)
  (by exact_mod_cast huv) (by exact_mod_cast (hvt.trans ht))
 filter_upwards [e1,e2,e3] with n xf xg hn3
 have m1:=bC (S:=S) (x:=x) (e n) (show (u:Z)<=p₁ by exact_mod_cast h1)
 have m2:=bC (S:=S) (x:=x) (e n) (show (p₁:Z)<=p₂ by exact_mod_cast h12)
 have m3:=bC (S:=S) (x:=x) (e n) (show (p₂:Z)<=v by exact_mod_cast h2)
 have m4:=bC (S:=S) (x:=x) (e n) (show (v:Z)<=t by exact_mod_cast hvt.le)
 have hA:0 < Qs S x (e n) v-Qs S x (e n) u:=sub_pos.mpr hn3
 have hT:0 < Qs S x (e n) t-Qs S x (e n) u:=by linarith
 rw[Rs,div_lt_iff₀ hT] at xf;rw[Rs,Rs,<-sub_div,div_lt_iff₀ hA] at xg
 refine ⟨by linarith,?_⟩
 have mm:(Qs S x (e n) v-Qs S x (e n) u)/2<=Qs S x (e n) t-Qs S x (e n) p₂:=by linarith
 have:=Z8 mm hη.le;nlinarith
theorem iV (ms:∀ n,InjOn (x n) (S.P n)) {e:ℕ->ℕ} {Rl:ℚ×ℚ×ℚ->Z}
  (hD:dD S x e Rl) {t u v p₁ p₂:ℚ} (ht:0<=t) (htu:t < u) (huv:u < v)
  (hv:v < 1) (hR:1/2<=Rl (t,v,u)) (h1:u<=p₁) (h12:p₁<=p₂) (h2:p₂<=v)
  (hc:Rl (u,v,p₁)=Rl (u,v,p₂)):Rgt S x e t p₁ p₂:= by
 intro c hη;have hu:0<=u:=ht.trans htu.le
 have e1:=(b4 ms hD ht htu.le huv.le (htu.trans huv) hv).eventually
  (lt_mem_nhds (show 1/3 < Rl (t,v,u) by linarith))
 have hdiff:Tendsto (fun n=>Rs S x (e n) u v p₂-Rs S x (e n) u v p₁) atTop
   (𝓝 (Rl (u,v,p₂)-Rl (u,v,p₁))):=
  (b4 ms hD hu (h1.trans h12) h2 huv hv).sub
   (b4 ms hD hu h1 (h12.trans h2) huv hv)
 rw[hc,sub_self] at hdiff
 have e2:=hdiff.eventually (gt_mem_nhds (show (0:Z) < c/2 by positivity))
 have e3:=a6 ms hD.1 (a:=(t:Z)) (b:=(u:Z)) (by exact_mod_cast ht)
  (by exact_mod_cast htu) (by exact_mod_cast (huv.trans hv))
 have e4:=a6 ms hD.1 (a:=(u:Z)) (b:=(v:Z)) (by exact_mod_cast hu)
  (by exact_mod_cast huv) (by exact_mod_cast hv)
 filter_upwards [e1,e2,e3,e4] with n xf xg hn3 z9
 have m1:=bC (S:=S) (x:=x) (e n) (show (u:Z)<=p₁ by exact_mod_cast h1)
 have hA:0 < Qs S x (e n) v-Qs S x (e n) u:=sub_pos.mpr z9
 have hT:0 < Qs S x (e n) v-Qs S x (e n) t:=by linarith
 rw[Rs,lt_div_iff₀ hT] at xf;rw[Rs,Rs,<-sub_div,div_lt_iff₀ hA] at xg
 refine ⟨by linarith,?_⟩
 have mm:(Qs S x (e n) v-Qs S x (e n) u)/2<=Qs S x (e n) p₁-Qs S x (e n) t:=by linarith
 have:=Z8 mm hη.le;nlinarith
theorem eG {P:Z1 Pt} {x:Pt->Z} (hx:InjOn x P) {ia ib:ℕ}
  (vz:ia<=ib) (hb:ib < P.card) (g:Z->Prop) [DecidablePred g]
  (hg:∀ y₁ y₂ y,g y₁->g y₂->y₁<=y->y<=y₂->g y) {c:Z} (hc:0 < c)
  (hcount:c*((ib:Z)+1-ia)<=(P.filter (fun p=>
   (val (P.image x) ia<=x p/\x p<=val (P.image x) ib)/\g (x p))).card) :
  ∃ j₀ j₁,ia<=j₀/\j₀<=j₁/\j₁<=ib/\c*((ib:Z)+1-ia)<=(j₁:Z)+1-j₀/\
   ∀ i,j₀<=i->i<=j₁->g (val (P.image x) i):= by
 have hVc:(P.image x).card=P.card:=Finset.card_image_of_injOn hx
 obtain ⟨I,hI⟩:∃ I,I=(Finset.range (P.image x).card).filter (fun i=>
   (val (P.image x) ia<=val (P.image x) i/\val (P.image x) i<=val (P.image x) ib)/\
    g (val (P.image x) i)):=⟨_,rfl⟩
 have hIc:(P.filter (fun p=>(val (P.image x) ia<=x p/\x p<=val (P.image x) ib)/\
   g (x p))).card=I.card:= by
  rw[bK hx (fun y=>(val (P.image x) ia<=y/\y<=val (P.image x) ib)/\g y),
   aN,hI]
 rw[hIc] at hcount
 have mv:(0:Z) < I.card:=by
  have:(0:Z) < (ib:Z)+1-ia:= by
   have:(ia:Z)<=ib:=by exact_mod_cast vz
   linarith
  exact lt_of_lt_of_le (mul_pos hc this) hcount
 have hIne:I.Nonempty:=Finset.card_pos.mp (by exact_mod_cast mv)
 have hmem:∀ j∈I,j < P.card/\ia<=j/\j<=ib/\g (val (P.image x) j):=by
  intro j hj;rw[hI] at hj;simp only[mem_filter,Finset.mem_range] at hj;obtain ⟨hj,⟨h1,h2⟩,h3⟩:=hj;rw[hVc] at hj
  refine ⟨hj,(be (by rw[hVc];omega) (by rw[hVc];exact hj)).mp h1,
   (be (by rw[hVc];exact hj) (by rw[hVc];exact hb)).mp h2,h3⟩
 obtain ⟨-,h0a,-,hg0⟩:=hmem _ (I.min'_mem hIne);obtain ⟨-,-,h1b,hg1⟩:=hmem _ (I.max'_mem hIne);have kn:I.min' hIne<=I.max' hIne:=I.min'_le _ (I.max'_mem hIne);refine ⟨I.min' hIne,I.max' hIne,h0a,kn,h1b,?_,?_⟩
 · have kk:I⊆Finset.Icc (I.min' hIne) (I.max' hIne):=fun j hj=>
    Finset.mem_Icc.mpr ⟨I.min'_le j hj,I.le_max' j hj⟩
   have:=Z2 kk;rw[Nat.card_Icc] at this
   have h':(I.card:Z)<=((I.max' hIne+1-I.min' hIne:ℕ):Z):=by exact_mod_cast this
   rw[Nat.cast_sub (by omega)] at h'
   push_cast at h';linarith
 · intro i hi0 xs
   exact hg _ _ _ hg0 hg1 (dG _ hi0) (dG _ xs)
def iQ (k M:ℕ) (c:Z):Prop:=
 ∀ P:Z1 Pt,InF k M P->∀ x:Pt →ᵃ[Z] Z,InjOn x P->∀ ia ib:ℕ,ia<=ib->
  ib < P.card->∀ T σ:Z,(σ=1\/σ=-1)->
  (∀ i,ia<=i->i<=ib->0 < σ*(val (P.image x) i-T))->
  ∃ j₀ j₁,ia<=j₀/\j₀<=j₁/\j₁<=ib/\c*((ib:Z)+1-ia)<=(j₁:Z)+1-j₀/\
   ∀ i i',j₀<=i->i<=j₁->j₀<=i'->i'<=j₁->
    |val (P.image x) i'-val (P.image x) i|<=σ*(val (P.image x) i-T)
theorem i9 (hk:4<=k) (hM:1<=M):∃ c,0 < c/\iQ k M c:=by
 obtain ⟨c,hc,hdy⟩:=gx hk hM;refine ⟨c,hc,?_⟩;intro P hP x hx ia ib vz hb T σ hσ mv;have hVc:(P.image x).card=P.card:=Finset.card_image_of_injOn hx
 obtain ⟨P',hP'⟩:∃ P',P'=P.filter (fun p=>val (P.image x) ia<=x p/\
   x p<=val (P.image x) ib):=⟨_,rfl⟩
 have hP'isl:IsIsland P P':=by
  refine ⟨by rw[hP'];exact filter_subset _ _,
   x ⁻¹' Icc (val (P.image x) ia) (val (P.image x) ib),(convex_Icc _ _).affine_preimage _,
   ?_⟩
  rw[hP'];ext p
  simp only[coe_filter,Zc,mem_inter_iff,Finset.mem_coe,mem_preimage,
   mem_Icc]
 have hP'card:P'.card=ib+1-ia:=by rw[hP'];exact cx hx vz hb
 obtain ⟨y,hy⟩:∃ y:Pt →ᵃ[Z] Z,∀ p,y p=σ*(x p-T):=
  ⟨σ • (x-AffineMap.const Z Pt T),fun p=>by simp⟩
 have hσ0:σ≠0:=by rcases hσ with rfl | rfl <;> norm_num
 have hypos:∀ p∈P',0 < y p:=by
  intro p hp;rw[hP'] at hp;simp only[mem_filter] at hp;obtain ⟨qc,h1,h2⟩:=hp;obtain ⟨i,hi,hix⟩:=dA (mem_image_of_mem x qc);rw[hy,<-hix];rw[<-hix] at h1 h2;refine mv i ?_ ?_
  · exact(be (by rw[hVc];omega) hi).mp h1
  · exact(be hi (by rw[hVc];exact hb)).mp h2
 have hyinj:InjOn y P':=by
  intro p hp q hq hpq;rw[hy,hy] at hpq
  have hxpq:x p=x q:=by
   have:=mul_left_cancel₀ hσ0 hpq;linarith
  exact hx (hP'isl.1 hp) (hP'isl.1 hq) hxpq
 obtain ⟨d,hd,hcount⟩:=hdy P' (hP.island hP'isl) y hypos hyinj
 have hfilt:P'.filter (fun p=>d<=y p/\y p<=2*d)=P.filter (fun p=>
   (val (P.image x) ia<=x p/\x p<=val (P.image x) ib)/\
    (d<=σ*(x p-T)/\σ*(x p-T)<=2*d)):= by
  ext p;simp only[hP',mem_filter,hy]
  tauto
 rw[hfilt,hP'card,Nat.cast_sub (by omega)] at hcount
 push_cast at hcount
 obtain ⟨j₀,j₁,h0,kn,h1,wl,hg⟩:=eG hx vz hb
  (fun z=>d<=σ*(z-T)/\σ*(z-T)<=2*d) (by
   intro y₁ y₂ z hy₁ hy₂ hz1 hz2;rcases hσ with rfl | rfl
   · constructor <;> linarith [hy₁.1,hy₂.2]
   · constructor <;> linarith [hy₂.1,hy₁.2]) hc hcount
 refine ⟨j₀,j₁,h0,kn,h1,wl,fun i i' hi0 xs hi0' hi1'=>?_⟩;obtain ⟨g1,g2⟩:=hg i hi0 xs;obtain ⟨g1',g2'⟩:=hg i' hi0' hi1';rw[abs_le];rcases hσ with rfl | rfl
 · constructor <;> linarith
 · constructor <;> linarith
theorem dq {c:Z} (hc:0 < c) (hDW:iQ k M c)
  (ms:∀ n,InjOn (x n) (S.P n)) {e:ℕ->ℕ} (hψ:StrictMono e) {a b t σ:Z}
  (hσ:σ=1\/σ=-1) (ha:0<=a) (vz:a < b) (hb:b < 1)
  (mv:∀ᶠ n in atTop,∀ i,⌈a*(S.P (e n)).card⌉₊<=i->i<=⌈b*(S.P (e n)).card⌉₊->
   0 < σ*(val (Vs S x (e n)) i-Qs S x (e n) t)) :
  ∃ u v:ℚ,a<=u/\u < v/\(v:Z)<=b/\c/2*(b-a)<=v-u/\
   ∃ f:ℕ->ℕ,StrictMono f/\∀ᶠ n in atTop,
    |Qs S x (e (f n)) v-Qs S x (e (f n)) u|<=
     σ*(Qs S x (e (f n)) u-Qs S x (e (f n)) t)/\
    |Qs S x (e (f n)) u-Qs S x (e (f n)) v|<=
     σ*(Qs S x (e (f n)) v-Qs S x (e (f n)) t):= by
 have hN:=aG (S:=S) hψ
 have hex:∀ n,∃ j₀ j₁:ℕ,(⌈b*(S.P (e n)).card⌉₊ < (S.P (e n)).card/\
   ∀ i,⌈a*(S.P (e n)).card⌉₊<=i->i<=⌈b*(S.P (e n)).card⌉₊->
    0 < σ*(val (Vs S x (e n)) i-Qs S x (e n) t))->
   ⌈a*(S.P (e n)).card⌉₊<=j₀/\j₀<=j₁/\j₁<=⌈b*(S.P (e n)).card⌉₊/\
   c*((⌈b*(S.P (e n)).card⌉₊:Z)+1 - ⌈a*(S.P (e n)).card⌉₊)<=(j₁:Z)+1-j₀/\
   ∀ i i',j₀<=i->i<=j₁->j₀<=i'->i'<=j₁->
    |val (Vs S x (e n)) i'-val (Vs S x (e n)) i|<=
     σ*(val (Vs S x (e n)) i-Qs S x (e n) t):= by
  intro n
  by_cases hcond:⌈b*(S.P (e n)).card⌉₊ < (S.P (e n)).card/\
    ∀ i,⌈a*(S.P (e n)).card⌉₊<=i->i<=⌈b*(S.P (e n)).card⌉₊->
     0 < σ*(val (Vs S x (e n)) i-Qs S x (e n) t)
  · obtain ⟨j₀,j₁,h⟩:=hDW (S.P (e n)) (S.inF _) (x (e n)) (ms _) _ _
     (bU vz.le _) hcond.1 (Qs S x (e n) t) σ hσ hcond.2
    exact ⟨j₀,j₁,fun _=>h⟩
  · exact ⟨0,0,fun h=>absurd h hcond⟩
 choose j₀ j₁ hj using hex
 have hw:=((ba hN (ha.trans vz.le) hb).and mv).mono (fun n hn=>hj n hn)
 obtain ⟨u,v,hau,huv,hvb,wl,f,hθ,hθev⟩:=e7
  (N:=fun n=>(S.P (e n)).card) (j₀:=j₀) (j₁:=j₁) hN ha vz hc
  (hw.mono fun n h=>⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩)
 refine ⟨u,v,hau,huv,hvb,wl,f,hθ,?_⟩
 filter_upwards [hθev,hθ.tendsto_atTop.eventually hw] with n hn hwn
 obtain ⟨h1,h2⟩:=hn;obtain ⟨-,-,-,-,hpair⟩:=hwn
 have vw:=bU (show (u:Z)<=v by exact_mod_cast huv.le) (S.P (e (f n))).card
 rw[ds ms _ (u:Z),ds ms _ (v:Z)]
 exact ⟨hpair _ _ h1 (vw.trans h2) (h1.trans vw) h2,
  hpair _ _ (h1.trans vw) h2 h1 (vw.trans h2)⟩
variable {e:ℕ -> ℕ} {Rl:ℚ × ℚ × ℚ -> Z}
theorem fG {c:Z} (hc:0 < c) (hDW:iQ k M c)
  (ms:∀ n,InjOn (x n) (S.P n)) (hD:dD S x e Rl) {a b t:ℚ} (ha:0<=a)
  (vz:a < b) (hbt:b < t) (ht:t < 1) :
  ∃ u v:ℚ,a<=u/\u < v/\v<=b/\c/2*((b:Z)-a)<=(v:Z)-u/\
   Rl (u,t,v)<=1/2:= by
 have hN:=aG (S:=S) hD.1
 have wf:(0:Z)<=b:=by exact_mod_cast (ha.trans vz.le)
 have ht0:(0:Z)<=t:=by exact_mod_cast (ha.trans (vz.trans hbt).le)
 obtain ⟨u,v,hau,huv,hvb,wl,f,hθ,wc⟩:=dq hc hDW ms hD.1
  (a:=a) (b:=b) (t:=t) (σ:=-1) (Or.inr rfl) (by exact_mod_cast ha)
  (by exact_mod_cast vz) (by exact_mod_cast (hbt.trans ht)) (by
   filter_upwards [aP hN wf (show (b:Z) < t by exact_mod_cast hbt),
    ba hN ht0 (show (t:Z) < 1 by exact_mod_cast ht)] with n h1 h2
   intro i _ hi;rw[ds ms]
   have:=dR (V:=Vs S x (e n)) (show i < ⌈(t:Z)*(S.P (e n)).card⌉₊ by omega)
    (by rw[gl ms];exact h2)
   linarith)
 have vu:a<=u:=by exact_mod_cast hau
 have vv:v<=b:=by exact_mod_cast hvb
 have hu0:0<=u:=ha.trans vu;have hvt:v < t:=vv.trans_lt hbt;refine ⟨u,v,vu,huv,vv,wl,?_⟩;refine le_of_tendsto (cE ms hD hu0 huv.le hvt.le (huv.trans hvt) ht hθ) ?_
 filter_upwards [wc,a6 ms (hD.1.comp hθ) (a:=(u:Z)) (b:=(t:Z))
  (by exact_mod_cast hu0) (by exact_mod_cast (huv.trans hvt)) (by exact_mod_cast ht)]
  with n hn mu
 obtain ⟨-,h2⟩:=hn;have q2:Qs S x (e (f n)) u < Qs S x (e (f n)) t:=mu;rw[Rs,div_le_iff₀ (sub_pos.mpr q2)];have:=le_abs_self (Qs S x (e (f n)) u-Qs S x (e (f n)) v);have:=neg_abs_le (Qs S x (e (f n)) u-Qs S x (e (f n)) v);linarith
theorem e9 {c:Z} (hc:0 < c) (hDW:iQ k M c)
  (ms:∀ n,InjOn (x n) (S.P n)) (hD:dD S x e Rl) {t a b:ℚ} (ht:0<=t)
  (hta:t < a) (vz:a < b) (hb:b < 1) :
  ∃ u v:ℚ,a<=u/\u < v/\v<=b/\c/2*((b:Z)-a)<=(v:Z)-u/\
   1/2<=Rl (t,v,u):= by
 have hN:=aG (S:=S) hD.1
 have ha0:(0:Z)<=a:=by exact_mod_cast (ht.trans hta.le)
 have ht0:(0:Z)<=t:=by exact_mod_cast ht
 obtain ⟨u,v,hau,huv,hvb,wl,f,hθ,wc⟩:=dq hc hDW ms hD.1
  (a:=a) (b:=b) (t:=t) (σ:=1) (Or.inl rfl) ha0
  (by exact_mod_cast vz) (by exact_mod_cast hb) (by
   filter_upwards [aP hN ht0 (show (t:Z) < a by exact_mod_cast hta),
    ba hN (ha0.trans (show (a:Z)<=b by exact_mod_cast vz.le))
     (show (b:Z) < 1 by exact_mod_cast hb)] with n h1 h2
   intro i hi hib;rw[ds ms]
   have:=dR (V:=Vs S x (e n)) (show ⌈(t:Z)*(S.P (e n)).card⌉₊ < i by omega)
    (by rw[gl ms];omega)
   linarith)
 have vu:a<=u:=by exact_mod_cast hau
 have vv:v<=b:=by exact_mod_cast hvb
 have htu:t < u:=hta.trans_le vu;have hv1:v < 1:=vv.trans_lt hb;refine ⟨u,v,vu,huv,vv,wl,?_⟩;refine ge_of_tendsto (cE ms hD ht htu.le huv.le (htu.trans huv) hv1 hθ) ?_
 filter_upwards [wc,a6 ms (hD.1.comp hθ) (a:=(t:Z)) (b:=(u:Z))
  (by exact_mod_cast ht) (by exact_mod_cast htu) (by exact_mod_cast (huv.trans hv1))]
  with n hn mu
 obtain ⟨h1,-⟩:=hn;have q2:Qs S x (e (f n)) t < Qs S x (e (f n)) u:=mu
 have m:=bC (S:=S) (x:=x) (e (f n)) (show (u:Z)<=v by exact_mod_cast huv.le)
 have mv:0 < Qs S x (e (f n)) v-Qs S x (e (f n)) t:=by linarith
 rw[Rs,le_div_iff₀ mv];have:=le_abs_self (Qs S x (e (f n)) v-Qs S x (e (f n)) u);linarith
theorem g4 (hk:4<=k) (hM:1<=M) {c:Z} (hc:0 < c) (hDW:iQ k M c)
  (ms:∀ n,InjOn (x n) (S.P n)) (H:¬ bb S x) (hD:dD S x e Rl) {t:ℚ}
  (ht1:t < 1) :
  volume (Ioo 0 (t:Z) \ {p | ∃ lo hi,lo < p/\p < hi/\Lft S x e t lo hi})=0:= by
 obtain ⟨E,hE⟩:∃ E,E=Ioo 0 (t:Z) \ {p | ∃ lo hi,lo < p/\p < hi/\Lft S x e t lo hi}:=
  ⟨_,rfl⟩
 rw[<-hE]
 have hEsub:E=E∩Ioo 0 (t:Z):=by rw[hE];exact(inter_eq_left.mpr sdiff_subset).symm
 rw[hEsub]
 refine ex (c:=min c 1/2) (by positivity) (by linarith [min_le_right c 1]) ?_
 intro a b ha vz hbt
 have w3:(0:ℚ) < a:=by exact_mod_cast ha
 have hbt':b < t:=by exact_mod_cast hbt
 obtain ⟨u,v,hau,huv,hvb,wl,hR⟩:=fG hc hDW ms hD w3.le vz hbt' ht1;have hu0:0<=u:=w3.le.trans hau;have hvt:v < t:=hvb.trans_lt hbt';refine ⟨u,v,hau,huv,hvb,?_,?_⟩
 · have hab':(a:Z) < b:=by exact_mod_cast vz
   have:min c 1/2*((b:Z)-a)<=c/2*((b:Z)-a):=
    Z9 (by linarith [min_le_left c 1]) (by linarith)
   linarith
 · refine Za ?_ (dF hk hM ms H hD hu0 huv (hvt.trans ht1))
   rintro s ⟨hsE,hsuv⟩
   refine ⟨hsuv,fun hsC=>?_⟩;obtain ⟨p₁,p₂,h1,hp1s,hsp2,h2,q7⟩:=hsC;rw[hE] at hsE
   have h12:p₁<=p₂:=by exact_mod_cast (hp1s.trans hsp2).le
   exact hsE.2 ⟨p₁,p₂,hp1s,hsp2,
    i6 ms hD hu0 huv hvt ht1 hR h1 h12 h2 q7⟩
theorem gZ (hk:4<=k) (hM:1<=M) {c:Z} (hc:0 < c) (hDW:iQ k M c)
  (ms:∀ n,InjOn (x n) (S.P n)) (H:¬ bb S x) (hD:dD S x e Rl) {t:ℚ}
  (ht0:0 < t) :
  volume (Ioo (t:Z) 1 \ {p | ∃ lo hi,lo < p/\p < hi/\Rgt S x e t lo hi})=0:= by
 obtain ⟨E,hE⟩:∃ E,E=Ioo (t:Z) 1 \ {p | ∃ lo hi,lo < p/\p < hi/\Rgt S x e t lo hi}:=
  ⟨_,rfl⟩
 rw[<-hE]
 have hEsub:E=E∩Ioo (t:Z) 1:=by rw[hE];exact(inter_eq_left.mpr sdiff_subset).symm
 rw[hEsub]
 refine ex (c:=min c 1/2) (by positivity) (by linarith [min_le_right c 1]) ?_
 intro a b ha vz wn
 have w3:t < a:=by exact_mod_cast ha
 have hb1':b < 1:=by exact_mod_cast wn
 obtain ⟨u,v,hau,huv,hvb,wl,hR⟩:=
  e9 hc hDW ms hD ht0.le w3 vz hb1'
 have htu:t < u:=w3.trans_le hau;have hv1:v < 1:=hvb.trans_lt hb1';refine ⟨u,v,hau,huv,hvb,?_,?_⟩
 · have hab':(a:Z) < b:=by exact_mod_cast vz
   have:min c 1/2*((b:Z)-a)<=c/2*((b:Z)-a):=
    Z9 (by linarith [min_le_left c 1]) (by linarith)
   linarith
 · refine Za ?_
    (dF hk hM ms H hD (ht0.le.trans htu.le) huv hv1)
   rintro s ⟨hsE,hsuv⟩
   refine ⟨hsuv,fun hsC=>?_⟩;obtain ⟨p₁,p₂,h1,hp1s,hsp2,h2,q7⟩:=hsC;rw[hE] at hsE
   have h12:p₁<=p₂:=by exact_mod_cast (hp1s.trans hsp2).le
   exact hsE.2 ⟨p₁,p₂,hp1s,hsp2,
    iV ms hD ht0.le htu huv hv1 hR h1 h12 h2 q7⟩
end Sequence
end AtomlessBlock
end BLBC
end
section
open Finset
namespace BLBC
namespace ThreeStrips
theorem iA (z z':Fin 3->Z) (hz:z 0+z 1+z 2=0)
  (x1:z' 0+z' 1+z' 2=0) :
  Real.sign (z 0-z' 0)*Real.sign (z 1-z' 1)+
    Real.sign (z 0-z' 0)*Real.sign (z 2-z' 2)+
    Real.sign (z 1-z' 1)*Real.sign (z 2-z' 2) =
   if z=z' then 0 else-1:= by
 have h3:z 2-z' 2=-((z 0-z' 0)+(z 1-z' 1)):=by linarith
 split_ifs with h
 · subst h;simp
 have k5:z 0-z' 0≠0\/z 1-z' 1≠0:=by
  by_contra hcon
  push Not at hcon
  apply h
  funext i
  fin_cases i <;> simp <;> linarith [hcon.1,hcon.2]
 rw[h3]
 set a:=z 0-z' 0
 set b:=z 1-z' 1
 rcases lt_trichotomy a 0 with ha | ha | ha <;> rcases lt_trichotomy b 0 with hb | hb | hb <;>
  rcases lt_trichotomy (a+b) 0 with vz | vz | vz
 all_goals
  first
  | (exfalso;linarith)
  | (simp only[ha,hb,Real.sign_zero] at k5 ⊢;exact absurd rfl (by tauto))
  | (simp[Real.sign_of_neg,Real.sign_of_pos,ha,hb,vz,Real.sign_zero,neg_pos.mpr];done)
  | (rw[Real.sign_of_neg ha,Real.sign_of_neg hb,Real.sign_of_pos (by linarith)];norm_num)
  | (rw[Real.sign_of_pos ha,Real.sign_of_pos hb,Real.sign_of_neg (by linarith)];norm_num)
theorem jp {x y z:Z} (hx:0<=x) (hy:0<=y) (hz:0<=z) :
  27*(x*y*z)<=(x+y+z) ^ 3:= by
 nlinarith [mul_nonneg hx (sq_nonneg (y-z)),mul_nonneg hy (sq_nonneg (z-x)),
  mul_nonneg hz (sq_nonneg (x-y)),mul_nonneg (add_nonneg (add_nonneg hx hy) hz)
   (add_nonneg (add_nonneg (sq_nonneg (x-y)) (sq_nonneg (y-z))) (sq_nonneg (z-x)))]
theorem kf {u x y z:Z} (hx:0<=x) (hy:0<=y) (hz:0<=z)
  (h:u ^ 3<=x*y*z):3*u<=x+y+z:= by
 by_contra mu
 push Not at mu
 have h0:0<=x+y+z:=by positivity
 have h1:(x+y+z) ^ 3 < (3*u) ^ 3:=by exact pow_lt_pow_left₀ mu h0 (by norm_num)
 nlinarith [jp hx hy hz]
theorem j3 {u a b c:Z} (hu:0<=u) (ha:0<=a) (hb:0<=b) (hc:0<=c)
  (h:u ^ 3<=a*b*c):4*u<=a+b+2*Real.sqrt (c*u):= by
 set s:=Real.sqrt (c*u) with hs
 set t:=Real.sqrt (a*b) with ht
 have xp:0<=s:=sqrt_nonneg _;have ht0:0<=t:=sqrt_nonneg _
 have xb:s ^ 2=c*u:=sq_sqrt (by positivity)
 have wm:t ^ 2=a*b:=sq_sqrt (by positivity)
 have vz:2*t<=a+b:=by
  have:=sqrt_le_sqrt (show a*b<=((a+b)/2) ^ 2 by nlinarith [sq_nonneg (a-b)])
  rw[sqrt_sq (by positivity)] at this
  linarith
 have h4:(u ^ 2) ^ 2<=(t*s) ^ 2:=by
  have:u ^ 4<=u*(a*b*c):= by
   have:=Z8 h hu;nlinarith
  calc (u ^ 2) ^ 2=u ^ 4:=by ring
    _<=u*(a*b*c):=this
    _=t ^ 2*s ^ 2:=by rw[wm,xb];ring
    _=(t*s) ^ 2:=by ring
 have h2:u ^ 2<=t*s:=by
  by_contra mu
  push Not at mu
  have h0:0<=t*s:=by positivity
  nlinarith
 have hts:2*u<=t+s:=by nlinarith [sq_nonneg (t-s)]
 linarith
section Pair
variable {ι:Type*}
theorem g6 (T:Z1 ι) (D:Z1 (Z×Z)) (q:ι->Z×Z) (hq:∀ z∈T,q z∈D)
  (u:ι->Z) (G:Z×Z->Z) :
  ∑ p∈D,(∑ z∈T with q z=p,u z)*G p=∑ z∈T,u z*G (q z):= by
 rw[<-Finset.sum_fiberwise_of_maps_to hq (fun z=>u z*G (q z))];refine sum_congr rfl (fun p _=>?_);rw[sum_mul];refine sum_congr rfl (fun z hz=>?_);rw[(Z3 hz).2]
noncomputable def ay (D:Z1 (Z×Z)) (φ ψ:Z×Z->Z):Z:=
 ∑ p∈D,∑ p'∈D,φ p*ψ p'*(Real.sign (p.1-p'.1)*Real.sign (p.2-p'.2))
theorem gX (a b:Z):|Real.sign a*Real.sign b|<=1:=by
 rw[abs_mul]
 have h1:|Real.sign a|<=1:=by rcases Real.sign_apply_eq a with h | h | h <;> rw[h] <;> norm_num
 have h2:|Real.sign b|<=1:=by rcases Real.sign_apply_eq b with h | h | h <;> rw[h] <;> norm_num
 calc |Real.sign a| * |Real.sign b|<=1*1:= by
       exact mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
   _=1:=by norm_num
theorem eg (D:Z1 (Z×Z)) (φ a:Z×Z->Z) :
  |ay D φ a|<=(∑ p∈D,|φ p|)*∑ p∈D,|a p|:= by
 unfold ay;rw[sum_mul_sum];refine(Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun p _=>?_));refine(Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun p' _=>?_));rw[abs_mul,abs_mul];have:=gX (p.1-p'.1) (p.2-p'.2)
 have h0:0<=|φ p| * |a p'|:=by positivity
 nlinarith
theorem fU (D:Z1 (Z×Z)) (φ φ' a:Z×Z->Z) :
  ay D (fun p=>φ p-φ' p) a=ay D φ a-ay D φ' a:= by
 unfold ay;rw[<-sum_sub_distrib];refine sum_congr rfl (fun p _=>?_);rw[<-sum_sub_distrib];refine sum_congr rfl (fun p' _=>?_);ring
theorem ft (D:Z1 (Z×Z)) (φ a ψ':Z×Z->Z) :
  ay D φ (fun p=>a p-ψ' p)=ay D φ a-ay D φ ψ':= by
 unfold ay;rw[<-sum_sub_distrib];refine sum_congr rfl (fun p _=>?_);rw[<-sum_sub_distrib];refine sum_congr rfl (fun p' _=>?_);ring
theorem fT (S:Z1 Z) (β:Z->Z) :
  ∑ a∈S,∑ a'∈S,β a*β a'*Real.sign (a-a')=0:= by
 have h:∑ a∈S,∑ a'∈S,β a*β a'*Real.sign (a-a') =
   -∑ a∈S,∑ a'∈S,β a*β a'*Real.sign (a-a'):= by
  conv_rhs=>rw[Finset.sum_comm]
  rw[<-sum_neg_distrib];refine sum_congr rfl (fun a _=>?_);rw[<-sum_neg_distrib];refine sum_congr rfl (fun a' _=>?_)
  rw[show a'-a=-(a-a') by ring,Real.sign_neg]
  ring
 linarith
theorem gp (S S':Z1 Z) (β β':Z->Z) :
  ay (S×ˢ S') (fun p=>β p.1*β' p.2) (fun p=>β p.1*β' p.2)=0:= by
 unfold ay
 have:∀ p∈S×ˢ S',∑ p'∈S×ˢ S',β p.1*β' p.2*(β p'.1*β' p'.2)*
   (Real.sign (p.1-p'.1)*Real.sign (p.2-p'.2)) =
   ∑ a'∈S,∑ b'∈S',(β p.1*β a'*Real.sign (p.1-a'))*
    (β' p.2*β' b'*Real.sign (p.2-b')):= by
  intro p _;rw[sum_product];refine sum_congr rfl (fun a' _=>sum_congr rfl (fun b' _=>?_));ring
 rw[sum_congr rfl this,sum_product]
 have h2:∀ a∈S,∀ b∈S',∑ a'∈S,∑ b'∈S',(β a*β a'*Real.sign (a-a'))*
   (β' b*β' b'*Real.sign (b-b')) =
   (∑ a'∈S,β a*β a'*Real.sign (a-a'))*
    (∑ b'∈S',β' b*β' b'*Real.sign (b-b')):= by
  intro a _ b _;rw[sum_mul_sum]
 rw[sum_congr rfl (fun a ha=>sum_congr rfl (fun b hb=>h2 a ha b hb))]
 simp_rw [<-sum_mul_sum]
 rw[fT,zero_mul]
theorem c4 {ι:Type*} (T:Z1 ι) (S S':Z1 Z) (β β':Z->Z)
  (hβ:∀ a,0<=β a) (hβ':∀ b,0<=β' b) (hS:∑ a∈S,β a<=1)
  (hS':∑ b∈S',β' b<=1)
  (q:ι->Z×Z) (hq:∀ z∈T,q z∈S×ˢ S') (ms:Set.InjOn q T)
  (u:ι->Z) (hu:∀ z,0<=u z) (hm1:∑ z∈T,u z<=1)
  (h4:4*∑ z∈T,u z<=2+2*∑ z∈T,Real.sqrt (β (q z).1*β' (q z).2*u z)) :
  |∑ z∈T,∑ z'∈T,u z*u z' *
    (Real.sign ((q z).1-(q z').1)*Real.sign ((q z).2-(q z').2))|
   <=4*Real.sqrt (3*(1-∑ z∈T,u z)):= by
 classical
 set D:=S×ˢ S' with hD
 set m:=∑ z∈T,u z with hm
 set f:Z×Z->Z:=fun p=>∑ z∈T with q z=p,u z with hν
 set c:Z×Z->Z:=fun p=>β p.1*β' p.2 with hρ
 have hν0:∀ p,0<=f p:=fun p=>sum_nonneg (fun z _=>hu z);have hρ0:∀ p,0<=c p:=fun p=>mul_nonneg (hβ _) (hβ' _);have hm0:0<=m:=sum_nonneg (fun z _=>hu z)
 have hνsum:∑ p∈D,f p=m:=by
  have:=g6 T D q hq u (fun _=>1)
  simpa using this
 have hρsum:∑ p∈D,c p<=1:=by
  rw[hD,sum_product]
  have:∑ a∈S,∑ b∈S',c (a,b)=(∑ a∈S,β a)*∑ b∈S',β' b:= by rw[sum_mul_sum]
  rw[this]
  calc (∑ a∈S,β a)*∑ b∈S',β' b<=1*1:=
        mul_le_mul hS hS' (sum_nonneg (fun b _=>hβ' b)) zero_le_one
    _=1:=one_mul 1
 have hνq:∀ z∈T,f (q z)=u z:=by
  intro z hz
  have:T.filter (fun z'=>q z'=q z)={z}:= by
   ext z';simp only[mem_filter,Finset.mem_singleton];constructor
   · rintro ⟨x1,h⟩;exact ms x1 hz h
   · rintro rfl;exact ⟨hz,rfl⟩
  simp only[hν,this,Finset.sum_singleton]
 have xt:∑ z∈T,Real.sqrt (β (q z).1*β' (q z).2*u z)<=
   ∑ p∈D,Real.sqrt (f p*c p):= by
  have himg:T.image q⊆D:=by
   intro p hp;obtain ⟨z,hz,rfl⟩:=Z5 hp;exact hq z hz
  calc ∑ z∈T,Real.sqrt (β (q z).1*β' (q z).2*u z)
     =∑ z∈T,Real.sqrt (f (q z)*c (q z)):= by
        refine sum_congr rfl (fun z hz=>?_);rw[hνq z hz,hρ]
        ring_nf
    _=∑ p∈T.image q,Real.sqrt (f p*c p):=by rw[sum_image ms]
    _<=∑ p∈D,Real.sqrt (f p*c p):=
        sum_le_sum_of_subset_of_nonneg himg (fun _ _ _=>sqrt_nonneg _)
 have hH:∑ p∈D,(Real.sqrt (f p)-Real.sqrt (c p)) ^ 2<=3*(1-m):=by
  have e:∀ p,(Real.sqrt (f p)-Real.sqrt (c p)) ^ 2 =
    f p+c p-2*Real.sqrt (f p*c p):= by
   intro p;rw[sub_sq,sq_sqrt (hν0 p),sq_sqrt (hρ0 p),Real.sqrt_mul (hν0 p)];ring
  simp_rw [e]
  rw[sum_sub_distrib,sum_add_distrib,<-mul_sum,hνsum];linarith
 have hL1:∑ p∈D,|f p-c p|<=2*Real.sqrt (3*(1-m)):=by
  have hfac:∀ p,|f p-c p| =
    |Real.sqrt (f p)-Real.sqrt (c p)| *(Real.sqrt (f p)+Real.sqrt (c p)):= by
   intro p
   have h1:f p-c p=(Real.sqrt (f p)-Real.sqrt (c p))*
     (Real.sqrt (f p)+Real.sqrt (c p)):= by
    have:=sq_sqrt (hν0 p);have:=sq_sqrt (hρ0 p);nlinarith
   rw[h1,abs_mul,abs_of_nonneg (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _))]
  have hCS:=Finset.sum_mul_sq_le_sq_mul_sq D
   (fun p=>|Real.sqrt (f p)-Real.sqrt (c p)|) (fun p=>Real.sqrt (f p)+Real.sqrt (c p))
  have hP:∑ p∈D,(Real.sqrt (f p)+Real.sqrt (c p)) ^ 2<=4:=by
   have:∀ p,(Real.sqrt (f p)+Real.sqrt (c p)) ^ 2<=2*(f p+c p):= by
    intro p;have:=sq_sqrt (hν0 p);have:=sq_sqrt (hρ0 p);nlinarith [sq_nonneg (Real.sqrt (f p)-Real.sqrt (c p))]
   calc ∑ p∈D,(Real.sqrt (f p)+Real.sqrt (c p)) ^ 2<=∑ p∈D,2*(f p+c p):=
         sum_le_sum (fun p _=>this p)
     _=2*(∑ p∈D,f p+∑ p∈D,c p):= by rw[<-mul_sum,sum_add_distrib]
     _<=4:=by rw[hνsum];linarith
  have hsq2:∑ p∈D,|Real.sqrt (f p)-Real.sqrt (c p)| ^ 2<=3*(1-m):=by simp_rw [sq_abs];exact hH
  have h12:(∑ p∈D,|f p-c p|) ^ 2<=2 ^ 2*(3*(1-m)):=by
   simp_rw [hfac]
   refine hCS.trans ?_
   have h0:0<=∑ p∈D,|Real.sqrt (f p)-Real.sqrt (c p)| ^ 2:=
    sum_nonneg (fun _ _=>sq_nonneg _)
   have h0':0<=3*(1-m):=by linarith
   nlinarith
  have h0:0<=∑ p∈D,|f p-c p|:=sum_nonneg (fun _ _=>abs_nonneg _)
  calc ∑ p∈D,|f p-c p|=Real.sqrt ((∑ p∈D,|f p-c p|) ^ 2):=(sqrt_sq h0).symm
    _<=Real.sqrt (2 ^ 2*(3*(1-m))):=sqrt_le_sqrt h12
    _=2*Real.sqrt (3*(1-m)):= by rw[Real.sqrt_mul (by norm_num),sqrt_sq (by norm_num)]
 have hI:ay D f f=∑ z∈T,∑ z'∈T,u z*u z' *
   (Real.sign ((q z).1-(q z').1)*Real.sign ((q z).2-(q z').2)):= by
  have e1:ay D f f=∑ p∈D,f p*∑ p'∈D,f p' *
    (Real.sign (p.1-p'.1)*Real.sign (p.2-p'.2)):= by
   unfold ay;refine sum_congr rfl (fun p _=>?_);rw[mul_sum];refine sum_congr rfl (fun p' _=>?_);ring
  rw[e1,g6 T D q hq u];refine sum_congr rfl (fun z _=>?_)
  rw[g6 T D q hq u (fun p'=>Real.sign ((q z).1-p'.1)*Real.sign ((q z).2-p'.2)),
   mul_sum]
  refine sum_congr rfl (fun z' _=>?_);ring
 rw[<-hI]
 have hdecomp:ay D f f=ay D (fun p=>f p-c p) f +
   ay D c (fun p=>f p-c p)+ay D c c:= by
  rw[fU,ft];ring
 have hρρ:ay D c c=0:=gp S S' β β';have hA:=eg D (fun p=>f p-c p) f;have hB:=eg D c (fun p=>f p-c p)
 have hνabs:∑ p∈D,|f p|=m:=by rw[<-hνsum];exact sum_congr rfl (fun p _=>abs_of_nonneg (hν0 p))
 have hρabs:∑ p∈D,|c p|<=1:=by rw[sum_congr rfl (fun p _=>abs_of_nonneg (hρ0 p))];exact hρsum
 rw[hνabs] at hA;have hL0:0<=∑ p∈D,|f p-c p|:=sum_nonneg (fun _ _=>abs_nonneg _)
 have hA':|ay D (fun p=>f p-c p) f|<=∑ p∈D,|f p-c p|:=by
  refine hA.trans ?_;nlinarith
 have hB':|ay D c (fun p=>f p-c p)|<=∑ p∈D,|f p-c p|:=by
  refine hB.trans ?_;nlinarith
 rw[hdecomp,hρρ,add_zero]
 calc |ay D (fun p=>f p-c p) f+ay D c (fun p=>f p-c p)|
     <=|ay D (fun p=>f p-c p) f| + |ay D c (fun p=>f p-c p)|:=
       abs_add_le _ _
   _<=2*∑ p∈D,|f p-c p|:=by linarith
   _<=4*Real.sqrt (3*(1-m)):=by linarith
end Pair
noncomputable def aw (S0 S1 S2:Z1 Z):Z1 (Z×Z×Z):=
 (S0×ˢ S1×ˢ S2).filter (fun z=>z.1+z.2.1+z.2.2=0)
theorem aR {S0 S1 S2:Z1 Z} {z:Z×Z×Z} :
  z∈aw S0 S1 S2↔
   (z.1∈S0/\z.2.1∈S1/\z.2.2∈S2)/\z.1+z.2.1+z.2.2=0:= by
 simp[aw,mem_product]
theorem et {ι:Type*} (T:Z1 ι) (S S':Z1 Z) (β β':Z->Z)
  (hβ:∀ a,0<=β a) (hβ':∀ b,0<=β' b) (q:ι->Z×Z) (hq:∀ z∈T,q z∈S×ˢ S')
  (ms:Set.InjOn q T) :
  ∑ z∈T,β (q z).1*β' (q z).2<=(∑ a∈S,β a)*∑ b∈S',β' b:= by
 classical
 have himg:T.image q⊆S×ˢ S':=by
  intro p hp;obtain ⟨z,hz,rfl⟩:=Z5 hp;exact hq z hz
 calc ∑ z∈T,β (q z).1*β' (q z).2=∑ p∈T.image q,β p.1*β' p.2:= by
       rw[sum_image ms]
   _<=∑ p∈S×ˢ S',β p.1*β' p.2:=
       sum_le_sum_of_subset_of_nonneg himg
         (fun p _ _=>mul_nonneg (hβ _) (hβ' _))
   _=(∑ a∈S,β a)*∑ b∈S',β' b:= by rw[sum_product,sum_mul_sum]
theorem ck {s s' f f':Z} (hs:0<=s) (hs':0<=s') (hf:0<=f)
  (hf':0<=f') (h:s<=1-f) (h':s'<=1-f'):s*s'<=1-f/\s*s'<=1-f':= by
 constructor <;> nlinarith
theorem iL (S0 S1 S2:Z1 Z) (β0 β1 β2:Z->Z)
  (h0:∀ a,0<=β0 a) (h1:∀ a,0<=β1 a) (h2:∀ a,0<=β2 a)
  (f0 f1 f2:Z) (hf0:0<=f0) (hf1:0<=f1) (hf2:0<=f2)
  (xp:∑ a∈S0,β0 a<=1-f0) (x9:∑ a∈S1,β1 a<=1-f1)
  (xb:∑ a∈S2,β2 a<=1-f2)
  (u:Z×Z×Z->Z) (hu:∀ z,0<=u z)
  (hcube:∀ z∈aw S0 S1 S2,u z ^ 3<=(β0 z.1*β1 z.2.1*β2 z.2.2) ^ 2) :
  (∑ z∈aw S0 S1 S2,u z<=1-2/3*f0)/\
  (∑ z∈aw S0 S1 S2,u z<=1-2/3*f1)/\
  (∑ z∈aw S0 S1 S2,u z<=1-2/3*f2)/\
  (∑ z∈aw S0 S1 S2,u z) ^ 2-∑ z∈aw S0 S1 S2,u z ^ 2<=
   12*Real.sqrt (3*(1-∑ z∈aw S0 S1 S2,u z)):= by
 classical
 set T:=aw S0 S1 S2 with hT
 set m:=∑ z∈T,u z with hm
 have hTsum:∀ z∈T,z.2.2=-z.1-z.2.1:=by intro z hz;have:=(aR.mp hz).2;linarith
 have hTmem:∀ z∈T,z.1∈S0/\z.2.1∈S1/\z.2.2∈S2:=fun z hz=>
  (aR.mp hz).1
 have inj01:Set.InjOn (fun z:Z×Z×Z=>(z.1,z.2.1)) T:=by
  intro z hz z' x1 h;simp only[Prod.mk.injEq] at h;have:=hTsum z hz;have:=hTsum z' x1
  exact Prod.ext h.1 (Prod.ext h.2 (by linarith))
 have inj02:Set.InjOn (fun z:Z×Z×Z=>(z.1,z.2.2)) T:=by
  intro z hz z' x1 h;simp only[Prod.mk.injEq] at h;have:=hTsum z hz;have:=hTsum z' x1
  exact Prod.ext h.1 (Prod.ext (by linarith) h.2)
 have inj12:Set.InjOn (fun z:Z×Z×Z=>(z.2.1,z.2.2)) T:=by
  intro z hz z' x1 h;simp only[Prod.mk.injEq] at h;have:=hTsum z hz;have:=hTsum z' x1
  exact Prod.ext (by linarith) (Prod.ext h.1 h.2)
 have m01:∀ z∈T,(z.1,z.2.1)∈S0×ˢ S1:=fun z hz=>
  mem_product.mpr ⟨(hTmem z hz).1,(hTmem z hz).2.1⟩
 have m02:∀ z∈T,(z.1,z.2.2)∈S0×ˢ S2:=fun z hz=>
  mem_product.mpr ⟨(hTmem z hz).1,(hTmem z hz).2.2⟩
 have m12:∀ z∈T,(z.2.1,z.2.2)∈S1×ˢ S2:=fun z hz=>
  mem_product.mpr ⟨(hTmem z hz).2.1,(hTmem z hz).2.2⟩
 have sb0:0<=∑ a∈S0,β0 a:=sum_nonneg (fun a _=>h0 a);have sb1:0<=∑ a∈S1,β1 a:=sum_nonneg (fun a _=>h1 a);have sb2:0<=∑ a∈S2,β2 a:=sum_nonneg (fun a _=>h2 a);have P01:=et T S0 S1 β0 β1 h0 h1 _ m01 inj01;have P02:=et T S0 S2 β0 β2 h0 h2 _ m02 inj02;have P12:=et T S1 S2 β1 β2 h1 h2 _ m12 inj12;simp only at P01 P02 P12;obtain ⟨Q01a,Q01b⟩:=ck sb0 sb1 hf0 hf1 xp x9;obtain ⟨Q02a,Q02b⟩:=ck sb0 sb2 hf0 hf2 xp xb;obtain ⟨Q12a,Q12b⟩:=ck sb1 sb2 hf1 hf2 x9 xb
 have hcube':∀ z∈T,u z ^ 3<=
   (β0 z.1*β1 z.2.1)*(β0 z.1*β2 z.2.2)*(β1 z.2.1*β2 z.2.2):= by
  intro z hz;have:=hcube z hz
  calc u z ^ 3<=(β0 z.1*β1 z.2.1*β2 z.2.2) ^ 2:=this
    _=_:=by ring
 have hA3:3*m<=∑ z∈T,β0 z.1*β1 z.2.1+∑ z∈T,β0 z.1*β2 z.2.2 +
   ∑ z∈T,β1 z.2.1*β2 z.2.2:= by
  rw[hm,mul_sum,<-sum_add_distrib,<-sum_add_distrib];refine sum_le_sum (fun z hz=>?_)
  exact kf (mul_nonneg (h0 _) (h1 _)) (mul_nonneg (h0 _) (h2 _))
   (mul_nonneg (h1 _) (h2 _)) (hcube' z hz)
 have hm0:0<=m:=sum_nonneg (fun z _=>hu z)
 have wf:∑ a∈S0,β0 a<=1:=by linarith
 have wn:∑ a∈S1,β1 a<=1:=by linarith
 have zr:∑ a∈S2,β2 a<=1:=by linarith
 have T01:∑ z∈T,β0 z.1*β1 z.2.1<=1:=by nlinarith
 have T02:∑ z∈T,β0 z.1*β2 z.2.2<=1:=by nlinarith
 have T12:∑ z∈T,β1 z.2.1*β2 z.2.2<=1:=by nlinarith
 have r0:m<=1-2/3*f0:=by linarith
 have r1:m<=1-2/3*f1:=by linarith
 have r2:m<=1-2/3*f2:=by linarith
 refine ⟨r0,r1,r2,?_⟩
 have hm1:m<=1:=by linarith
 have I01:=c4 T S0 S1 β0 β1 h0 h1 wf wn _ m01 inj01 u hu hm1 (by
  have:∀ z∈T,4*u z<=β0 z.1*β2 z.2.2+β1 z.2.1*β2 z.2.2 +
    2*Real.sqrt (β0 z.1*β1 z.2.1*u z):=fun z hz=>
   j3 (hu z) (mul_nonneg (h0 _) (h2 _)) (mul_nonneg (h1 _) (h2 _))
    (mul_nonneg (h0 _) (h1 _)) (by have:=hcube' z hz;nlinarith)
  have hs:=sum_le_sum this
  rw[<-mul_sum,sum_add_distrib,sum_add_distrib,
   <-mul_sum] at hs
  simp only;linarith)
 have I02:=c4 T S0 S2 β0 β2 h0 h2 wf zr _ m02 inj02 u hu hm1 (by
  have:∀ z∈T,4*u z<=β0 z.1*β1 z.2.1+β1 z.2.1*β2 z.2.2 +
    2*Real.sqrt (β0 z.1*β2 z.2.2*u z):=fun z hz=>
   j3 (hu z) (mul_nonneg (h0 _) (h1 _)) (mul_nonneg (h1 _) (h2 _))
    (mul_nonneg (h0 _) (h2 _)) (by have:=hcube' z hz;nlinarith)
  have hs:=sum_le_sum this
  rw[<-mul_sum,sum_add_distrib,sum_add_distrib,
   <-mul_sum] at hs
  simp only;linarith)
 have I12:=c4 T S1 S2 β1 β2 h1 h2 wn zr _ m12 inj12 u hu hm1 (by
  have:∀ z∈T,4*u z<=β0 z.1*β1 z.2.1+β0 z.1*β2 z.2.2 +
    2*Real.sqrt (β1 z.2.1*β2 z.2.2*u z):=fun z hz=>
   j3 (hu z) (mul_nonneg (h0 _) (h1 _)) (mul_nonneg (h0 _) (h2 _))
    (mul_nonneg (h1 _) (h2 _)) (by have:=hcube' z hz;nlinarith)
  have hs:=sum_le_sum this
  rw[<-mul_sum,sum_add_distrib,sum_add_distrib,
   <-mul_sum] at hs
  simp only;linarith)
 simp only at I01 I02 I12
 have hsign:∀ z∈T,∀ z'∈T,
   Real.sign (z.1-z'.1)*Real.sign (z.2.1-z'.2.1)+
    Real.sign (z.1-z'.1)*Real.sign (z.2.2-z'.2.2)+
    Real.sign (z.2.1-z'.2.1)*Real.sign (z.2.2-z'.2.2) =
   -1+if z=z' then 1 else 0:= by
  intro z hz z' x1;have hsz:=(aR.mp hz).2;have hsz':=(aR.mp x1).2
  have:=iA ![z.1,z.2.1,z.2.2] ![z'.1,z'.2.1,z'.2.2]
   (by simpa using hsz) (by simpa using hsz')
  simp only[Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
   Matrix.head_cons,Matrix.tail_cons] at this
  rw[this]
  by_cases hzz:z=z'
  · subst hzz;simp
  · have hv:¬ (![z.1,z.2.1,z.2.2]=![z'.1,z'.2.1,z'.2.2]):= by
     intro hv
     apply hzz
     have e0:=congrFun hv 0;have e1:=congrFun hv 1;have e2:=congrFun hv 2
     simp only[Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] at e0 e1 e2
     exact Prod.ext e0 (Prod.ext e1 e2)
    simp[hv,hzz]
 have vr:∑ z∈T,∑ z'∈T,u z*u z' *
   (Real.sign (z.1-z'.1)*Real.sign (z.2.1-z'.2.1))+
   ∑ z∈T,∑ z'∈T,u z*u z' *
   (Real.sign (z.1-z'.1)*Real.sign (z.2.2-z'.2.2))+
   ∑ z∈T,∑ z'∈T,u z*u z' *
   (Real.sign (z.2.1-z'.2.1)*Real.sign (z.2.2-z'.2.2)) =
   -(m ^ 2-∑ z∈T,u z ^ 2):= by
  rw[<-sum_add_distrib,<-sum_add_distrib]
  have:∀ z∈T,(∑ z'∈T,u z*u z' *
    (Real.sign (z.1-z'.1)*Real.sign (z.2.1-z'.2.1))+
    ∑ z'∈T,u z*u z'*(Real.sign (z.1-z'.1)*Real.sign (z.2.2-z'.2.2))+
    ∑ z'∈T,u z*u z'*(Real.sign (z.2.1-z'.2.1)*Real.sign (z.2.2-z'.2.2))) =
    -(u z*m)+u z ^ 2:= by
   intro z hz;rw[<-sum_add_distrib,<-sum_add_distrib]
   have e:∀ z'∈T,u z*u z'*(Real.sign (z.1-z'.1)*Real.sign (z.2.1-z'.2.1))+
     u z*u z'*(Real.sign (z.1-z'.1)*Real.sign (z.2.2-z'.2.2))+
     u z*u z'*(Real.sign (z.2.1-z'.2.1)*Real.sign (z.2.2-z'.2.2)) =
     -(u z*u z')+u z*(if z=z' then u z' else 0):= by
    intro z' x1;rw[<-mul_add,<-mul_add,hsign z hz z' x1]
    split_ifs with hzz
    · subst hzz;ring
    · ring
   rw[sum_congr rfl e,sum_add_distrib,sum_neg_distrib,
    <-mul_sum,<-mul_sum,Finset.sum_ite_eq]
   simp[hz];ring
  rw[sum_congr rfl this,sum_add_distrib,sum_neg_distrib,
   <-sum_mul]
  ring
 have key:m ^ 2-∑ z∈T,u z ^ 2<=|∑ z∈T,∑ z'∈T,u z*u z' *
   (Real.sign (z.1-z'.1)*Real.sign (z.2.1-z'.2.1))| +
   |∑ z∈T,∑ z'∈T,u z*u z'*(Real.sign (z.1-z'.1)*Real.sign (z.2.2-z'.2.2))| +
   |∑ z∈T,∑ z'∈T,u z*u z' *
    (Real.sign (z.2.1-z'.2.1)*Real.sign (z.2.2-z'.2.2))|:= by
  have a1:=neg_abs_le (∑ z∈T,∑ z'∈T,u z*u z' *
   (Real.sign (z.1-z'.1)*Real.sign (z.2.1-z'.2.1)))
  have a2:=neg_abs_le (∑ z∈T,∑ z'∈T,u z*u z' *
   (Real.sign (z.1-z'.1)*Real.sign (z.2.2-z'.2.2)))
  have a3:=neg_abs_le (∑ z∈T,∑ z'∈T,u z*u z' *
   (Real.sign (z.2.1-z'.2.1)*Real.sign (z.2.2-z'.2.2)))
  linarith
 linarith
end ThreeStrips
end BLBC
end
section
open Set
namespace BLBC
open scoped Classical
namespace ThreeStrips
noncomputable def tri (A:Fin 3->Z1 Pt):ℕ:=(ae (A 0) (A 1) (A 2)).card
structure iy (k M:ℕ) (c η:Z) (P:Z1 Pt) (A:Fin 3->Z1 Pt) (X r:Fin 3->Z) :
  Prop where
 inF:InF k M P
 sub:∀ i,A i⊆P
 dens:∀ i,c*P.card<=(A i).card
 strip:∀ i,∀ p∈A i,|p.1-X i|<=r i
 ne:∀ i j,i≠j->X i≠X j
 ratio:∀ i j,i≠j->r i<=η * |X i-X j|
noncomputable def wt (X:Fin 3->Z):Fin 3->Z:=![X 1-X 2,X 2-X 0,X 0-X 1]
@[simp] theorem wt_zero (X:Fin 3 -> Z):wt X 0=X 1 - X 2:=rfl
@[simp] theorem wt_one (X:Fin 3 -> Z):wt X 1=X 2 - X 0:=rfl
@[simp] theorem wt_two (X:Fin 3 -> Z):wt X 2=X 0 - X 1:=rfl
noncomputable def Yh (X:Fin 3->Z) (l0 l1 H:Z) (i:Fin 3) (p:Pt):Z:=
 wt X i*(p.2-(l0+l1*p.1))/H
def Wit (A:Fin 3->Z1 Pt) (X:Fin 3->Z) (δ H l0 l1:Z):Prop:=
 ∀ i,(1-δ)*(A i).card<=
  (((A i).filter (fun p=>|wt X i*(p.2-(l0+l1*p.1))|<=H)).card:Z)
theorem bo {X:Fin 3->Z} (k5:∀ i j,i≠j->X i≠X j) (i:Fin 3):wt X i≠0:=by
 fin_cases i <;> simp only[Fin.zero_eta,Fin.isValue,Fin.mk_one,Fin.reduceFinMk,wt_zero,
  wt_one,wt_two,ne_eq,sub_eq_zero]
 · exact k5 1 2 (by decide)
 · exact k5 2 0 (by decide)
 · exact k5 0 1 (by decide)
theorem gm {X:Fin 3->Z} {l0 l1 H:Z} (hH:0 < H) (i:Fin 3) (p:Pt) :
  |Yh X l0 l1 H i p|<=1↔|wt X i*(p.2-(l0+l1*p.1))|<=H:= by
 rw[Yh,abs_div,abs_of_pos hH,div_le_one hH]
def gy (p q s:Pt):Z:=(q.1-p.1)*(s.2-p.2)-(s.1-p.1)*(q.2-p.2)
theorem di {p q s:Pt} (h:Collinear Z ({p,q,s}:Set Pt)) :
  gy p q s=0:= by
 obtain ⟨v,hv⟩:=(collinear_iff_of_mem (p₀:=p) (by simp)).mp h
 obtain ⟨a,ha⟩:=hv q (by simp)
 obtain ⟨b,hb⟩:=hv s (by simp)
 have hq1:q.1=a*v.1+p.1:=by rw[ha];simp
 have hq2:q.2=a*v.2+p.2:=by rw[ha];simp
 have x9:s.1=b*v.1+p.1:=by rw[hb];simp
 have xb:s.2=b*v.2+p.2:=by rw[hb];simp
 unfold gy;rw[hq1,hq2,x9,xb];ring
theorem du {p q s:Pt} (hpq:p≠q) (h:gy p q s=0) :
  s∈line[Z,p,q]:= by
 unfold gy at h
 by_cases h1:p.1=q.1
 · have h2:p.2≠q.2:=fun h2=>hpq (Prod.ext h1 h2)
   have xo:q.2-p.2≠0:=sub_ne_zero.mpr (Ne.symm h2)
   have x9:s.1=p.1:=by
    rw[<-h1,sub_self,zero_mul,zero_sub,neg_eq_zero] at h;rcases mul_eq_zero.mp h with h | h
    · linarith
    · exact absurd h xo
   have:s=lineMap p q ((s.2-p.2)/(q.2-p.2)):= by
    rw[lineMap_apply];refine Prod.ext ?_ ?_
    · simp[<-h1,x9]
    · simp only[vsub_eq_sub,vadd_eq_add,Prod.snd_add,Prod.smul_snd,Prod.snd_sub,
       smul_eq_mul]
      rw[div_mul_cancel₀ _ xo];ring
   rw[this];exact lineMap_mem_affineSpan_pair _ _ _
 · have kp:q.1-p.1≠0:=sub_ne_zero.mpr (Ne.symm h1)
   have:s=lineMap p q ((s.1-p.1)/(q.1-p.1)):= by
    rw[lineMap_apply];refine Prod.ext ?_ ?_
    · simp only[vsub_eq_sub,vadd_eq_add,Prod.fst_add,Prod.smul_fst,Prod.fst_sub,
       smul_eq_mul]
      rw[div_mul_cancel₀ _ kp];ring
    · simp only[vsub_eq_sub,vadd_eq_add,Prod.snd_add,Prod.smul_snd,Prod.snd_sub,
       smul_eq_mul]
      have key:(s.1-p.1)/(q.1-p.1)*(q.2-p.2)=s.2-p.2:=by
       rw[div_mul_eq_mul_div,div_eq_iff kp];linarith
      linarith
   rw[this];exact lineMap_mem_affineSpan_pair _ _ _
theorem io {k:ℕ} (hk:2<=k) {P B:Z1 Pt} (hP:NoKCollinear k P)
  (hB:B⊆P) (kh:k<=B.card):∃ p∈B,∃ q∈B,∃ s∈B,gy p q s≠0:= by
 by_contra h
 push Not at h;obtain ⟨S,hSB,hSc⟩:=Finset.exists_subset_card_eq kh
 obtain ⟨p,hp,q,hq,hpq⟩:=Finset.one_lt_card.mp (by omega:1 < S.card)
 apply hP S (hSB.trans hB) hSc
 apply aA (p:=p) (q:=q)
 intro s hs;exact du hpq (h p (hSB hp) q (hSB hq) s (hSB hs))
theorem gf (p q s:Pt) (l0 l1:Z) :
  gy p q s=-((q.1-s.1)*(p.2-(l0+l1*p.1))+(s.1-p.1)*(q.2-(l0+l1*q.1))+
   (p.1-q.1)*(s.2-(l0+l1*s.1))):= by
 unfold gy;ring
theorem jP {X r:Fin 3->Z} {a:Z} (k5:∀ i j,i≠j->X i≠X j)
  (hratio:∀ i j,i≠j->r i<=a * |X i-X j|) {p q s:Pt} (hp:|p.1-X 0|<=r 0)
  (hq:|q.1-X 1|<=r 1) (hs:|s.1-X 2|<=r 2) (wx:gy p q s=0)
  (l0 l1 H:Z) (hH:H≠0) :
  ∃ κ0 κ1 κ2:Z,|κ0-1|<=2*a/\|κ1-1|<=2*a/\|κ2-1|<=2*a/\
   κ0*Yh X l0 l1 H 0 p+κ1*Yh X l0 l1 H 1 q+κ2*Yh X l0 l1 H 2 s=0:= by
 have w0:=bo k5 0;have w1:=bo k5 1;have w2:=bo k5 2;simp only[wt_zero,wt_one,wt_two] at w0 w1 w2;have yv:X 1-X 2≠0:=w0;have wd:X 2-X 0≠0:=w1;have hw2:X 0-X 1≠0:=w2
 refine ⟨(q.1-s.1)/(X 1-X 2),(s.1-p.1)/(X 2-X 0),(p.1-q.1)/(X 0-X 1),
  ?_,?_,?_,?_⟩
 · have h1:=hratio 1 2 (by decide)
   have h2:=hratio 2 1 (by decide)
   rw[abs_sub_comm (X 2)] at h2;rw[div_sub_one yv,abs_div,div_le_iff₀ (abs_pos.mpr yv)]
   calc |q.1-s.1-(X 1-X 2)|=|(q.1-X 1)-(s.1-X 2)|:=by ring_nf
     _<=|q.1-X 1| + |s.1-X 2|:=abs_sub _ _
     _<=2*a * |X 1-X 2|:=by linarith
 · have h1:=hratio 2 0 (by decide)
   have h2:=hratio 0 2 (by decide)
   rw[abs_sub_comm (X 0)] at h2;rw[div_sub_one wd,abs_div,div_le_iff₀ (abs_pos.mpr wd)]
   calc |s.1-p.1-(X 2-X 0)|=|(s.1-X 2)-(p.1-X 0)|:=by ring_nf
     _<=|s.1-X 2| + |p.1-X 0|:=abs_sub _ _
     _<=2*a * |X 2-X 0|:=by linarith
 · have h1:=hratio 0 1 (by decide)
   have h2:=hratio 1 0 (by decide)
   rw[abs_sub_comm (X 1)] at h2;rw[div_sub_one hw2,abs_div,div_le_iff₀ (abs_pos.mpr hw2)]
   calc |p.1-q.1-(X 0-X 1)|=|(p.1-X 0)-(q.1-X 1)|:=by ring_nf
     _<=|p.1-X 0| + |q.1-X 1|:=abs_sub _ _
     _<=2*a * |X 0-X 1|:=by linarith
 · have:=gf p q s l0 l1
   rw[wx] at this;simp only[Yh,wt_zero,wt_one,wt_two]
   have t0:(q.1-s.1)/(X 1-X 2)*((X 1-X 2)*(p.2-(l0+l1*p.1))/H) =
     (q.1-s.1)*(p.2-(l0+l1*p.1))/H:=by field_simp
   have t1:(s.1-p.1)/(X 2-X 0)*((X 2-X 0)*(q.2-(l0+l1*q.1))/H) =
     (s.1-p.1)*(q.2-(l0+l1*q.1))/H:=by field_simp
   have t2:(p.1-q.1)/(X 0-X 1)*((X 0-X 1)*(s.2-(l0+l1*s.1))/H) =
     (p.1-q.1)*(s.2-(l0+l1*s.1))/H:=by field_simp
   rw[t0,t1,t2,<-add_div,<-add_div,div_eq_zero_iff]
   left
   linarith
theorem b9 {k:ℕ} {P:Z1 Pt} (hP:NoKCollinear k P)
  (Tr:Z1 (Pt×Pt×Pt)) (f:Pt×Pt×Pt->Pt×Pt) (g:Pt×Pt×Pt->Pt)
  (hfg:∀ t∈Tr,∀ t'∈Tr,f t=f t'->g t=g t'->t=t')
  (hmem:∀ t∈Tr,(f t).1∈P/\(f t).2∈P/\(f t).1≠(f t).2/\g t∈P/\
   g t≠(f t).1/\g t≠(f t).2/\g t∈line[Z,(f t).1,(f t).2])
  (C D:Z1 Pt) :
  ((Tr.filter (fun t=>(f t).1∈C/\(f t).2∈D)).card:Z)<=k*C.card*D.card:= by
 have key:(Tr.filter (fun t=>(f t).1∈C/\(f t).2∈D)).card<=
   ∑ x∈C×ˢ D,(Tr.filter (fun t=>f t=x)).card:= by
  rw[<-card_biUnion]
  · refine Z2 (fun t ht=>?_)
    simp only[mem_filter] at ht;simp only[Finset.mem_biUnion,mem_filter,mem_product];exact ⟨f t,⟨ht.2.1,ht.2.2⟩,ht.1,rfl⟩
  · intro x _ y _ kq
    simp only[Function.onFun];rw[disjoint_filter];intro t _ h1 h2;exact kq (h1.symm.trans h2)
 have hfib:∀ x∈C×ˢ D,(Tr.filter (fun t=>f t=x)).card<=k:=by
  intro x _
  by_cases k5:(Tr.filter (fun t=>f t=x)).Nonempty
  · obtain ⟨t₀,ht₀⟩:=k5
    have ht0':=Z3 ht₀;obtain ⟨h1,h2,h3,-⟩:=hmem t₀ ht0'.1;rw[ht0'.2] at h1 h2 h3;have:=dV hP h1 h2 h3;refine le_trans ?_ (this.trans (Nat.sub_le k 3));refine card_le_card_of_injOn g (fun t ht=>?_) (fun t ht t' mw h=>?_)
    · have mw:=Z3 ht
      obtain ⟨-,-,-,h4,h5,h6,h7⟩:=hmem t mw.1;rw[mw.2] at h5 h6 h7;simp only[coe_filter,Zc];exact ⟨h4,h5,h6,h7⟩
    · have h1:=Z3 ht
      have h2:=Z3 mw;exact hfg t h1.1 t' h2.1 (h1.2.trans h2.2.symm) h
  · rw[Finset.not_nonempty_iff_eq_empty.mp k5];simp
 have:((Tr.filter (fun t=>(f t).1∈C/\(f t).2∈D)).card:Z)<=
   ∑ _x∈C×ˢ D,(k:Z):= by
  have:=key.trans (sum_le_sum hfib);exact_mod_cast this
 rw[sum_const,card_product,nsmul_eq_mul] at this;push_cast at this;linarith
theorem ai {A1 A2 A3:Z1 Pt} {t:Pt×Pt×Pt} :
  t∈ae A1 A2 A3↔(t.1∈A1/\t.2.1∈A2/\t.2.2∈A3)/\t.1≠t.2.1/\t.1≠t.2.2/\
   t.2.1≠t.2.2/\Collinear Z ({t.1,t.2.1,t.2.2}:Set Pt):= by
 simp[ae,mem_product]
theorem eL {a b c:Pt} (h:Collinear Z ({a,b,c}:Set Pt)) :
  Collinear Z ({a,c,b}:Set Pt)/\Collinear Z ({b,c,a}:Set Pt):= by
 constructor
 · refine h.subset ?_
   intro x hx;simp only[mem_insert_iff,mem_singleton_iff] at hx ⊢;tauto
 · refine h.subset ?_
   intro x hx;simp only[mem_insert_iff,mem_singleton_iff] at hx ⊢;tauto
theorem bZ {k:ℕ} {P:Z1 Pt} (hP:NoKCollinear k P) {A1 A2 A3:Z1 Pt}
  (h₁:A1⊆P) (h₂:A2⊆P) (h₃:A3⊆P) (C D:Z1 Pt) :
  (((ae A1 A2 A3).filter (fun t=>t.1∈C/\t.2.1∈D)).card:Z)<=
   k*C.card*D.card:= by
 refine b9 hP _ (fun t=>(t.1,t.2.1)) (fun t=>t.2.2) ?_ ?_ C D
 · intro t _ t' _ h1 h2
   simp only[Prod.mk.injEq] at h1;exact Prod.ext h1.1 (Prod.ext h1.2 h2)
 · intro t ht
   obtain ⟨⟨m1,m2,m3⟩,qd,qe,qg,wx⟩:=ai.mp ht
   exact ⟨h₁ m1,h₂ m2,qd,h₃ m3,Ne.symm qe,Ne.symm qg,
    wx.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) qd⟩
theorem cN {k:ℕ} {P:Z1 Pt} (hP:NoKCollinear k P) {A1 A2 A3:Z1 Pt}
  (h₁:A1⊆P) (h₂:A2⊆P) (h₃:A3⊆P) (C D:Z1 Pt) :
  (((ae A1 A2 A3).filter (fun t=>t.1∈C/\t.2.2∈D)).card:Z)<=
   k*C.card*D.card:= by
 refine b9 hP _ (fun t=>(t.1,t.2.2)) (fun t=>t.2.1) ?_ ?_ C D
 · intro t _ t' _ h1 h2
   simp only[Prod.mk.injEq] at h1;exact Prod.ext h1.1 (Prod.ext h2 h1.2)
 · intro t ht
   obtain ⟨⟨m1,m2,m3⟩,qd,qe,qg,wx⟩:=ai.mp ht
   exact ⟨h₁ m1,h₃ m3,qe,h₂ m2,Ne.symm qd,qg,
    (eL wx).1.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) qe⟩
theorem ef {k:ℕ} {P:Z1 Pt} (hP:NoKCollinear k P) {A1 A2 A3:Z1 Pt}
  (h₁:A1⊆P) (h₂:A2⊆P) (h₃:A3⊆P) (C D:Z1 Pt) :
  (((ae A1 A2 A3).filter (fun t=>t.2.1∈C/\t.2.2∈D)).card:Z)<=
   k*C.card*D.card:= by
 refine b9 hP _ (fun t=>(t.2.1,t.2.2)) (fun t=>t.1) ?_ ?_ C D
 · intro t _ t' _ h1 h2
   simp only[Prod.mk.injEq] at h1;exact Prod.ext h2 (Prod.ext h1.1 h1.2)
 · intro t ht
   obtain ⟨⟨m1,m2,m3⟩,qd,qe,qg,wx⟩:=ai.mp ht
   exact ⟨h₂ m2,h₃ m3,qg,h₁ m1,qd,qe,
    (eL wx).2.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) qg⟩
theorem fR {k:ℕ} {P:Z1 Pt} (hP:NoKCollinear k P) {A:Fin 3->Z1 Pt}
  (hA:∀ i,A i⊆P) :
  (tri A:Z)<=k*(A 0).card*(A 1).card/\(tri A:Z)<=k*(A 0).card*(A 2).card/\
   (tri A:Z)<=k*(A 1).card*(A 2).card:= by
 have e01:=bZ hP (hA 0) (hA 1) (hA 2) (A 0) (A 1);have e02:=cN hP (hA 0) (hA 1) (hA 2) (A 0) (A 2);have e12:=ef hP (hA 0) (hA 1) (hA 2) (A 1) (A 2)
 have f01:(ae (A 0) (A 1) (A 2)).filter (fun t=>t.1∈A 0/\t.2.1∈A 1) =
   ae (A 0) (A 1) (A 2):=
  filter_true_of_mem
   (fun t ht=>⟨(ai.mp ht).1.1,(ai.mp ht).1.2.1⟩)
 have f02:(ae (A 0) (A 1) (A 2)).filter (fun t=>t.1∈A 0/\t.2.2∈A 2) =
   ae (A 0) (A 1) (A 2):=
  filter_true_of_mem
   (fun t ht=>⟨(ai.mp ht).1.1,(ai.mp ht).1.2.2⟩)
 have f12:(ae (A 0) (A 1) (A 2)).filter (fun t=>t.2.1∈A 1/\t.2.2∈A 2) =
   ae (A 0) (A 1) (A 2):=
  filter_true_of_mem (fun t ht=>
   ⟨(ai.mp ht).1.2.1,(ai.mp ht).1.2.2⟩)
 rw[f01] at e01;rw[f02] at e02;rw[f12] at e12;exact ⟨e01,e02,e12⟩
theorem je {k:ℕ} {P:Z1 Pt} (hP:NoKCollinear k P) {A:Fin 3->Z1 Pt}
  (hA:∀ i,A i⊆P) :
  (tri A:Z) ^ 3<=(k:Z) ^ 3*((A 0).card*(A 1).card*(A 2).card:Z) ^ 2:= by
 obtain ⟨h1,h2,h3⟩:=fR hP hA;have e0:(0:Z)<=tri A:=Z6 _
 calc (tri A:Z) ^ 3=tri A*tri A*tri A:=by ring
   _<=(k*(A 0).card*(A 1).card)*(k*(A 0).card*(A 2).card)*
       (k*(A 1).card*(A 2).card):= by
       gcongr
   _=(k:Z) ^ 3*((A 0).card*(A 1).card*(A 2).card:Z) ^ 2:=by ring
theorem ga (P:Z1 Pt) :
  ∃ d>0,∀ p∈P,∀ q∈P,∀ s∈P,gy p q s≠0->d<=|gy p q s|:= by
 by_cases k5:((P×ˢ P×ˢ P).filter (fun t=>gy t.1 t.2.1 t.2.2≠0)).Nonempty
 · obtain ⟨t₀,ht₀,hmin⟩:=Finset.exists_min_image _ (fun t=>|gy t.1 t.2.1 t.2.2|) k5
   refine ⟨|gy t₀.1 t₀.2.1 t₀.2.2|,abs_pos.mpr (Z3 ht₀).2,?_⟩;intro p hp q hq s hs h
   exact hmin (p,q,s)
    (Z4 ⟨mem_product.mpr ⟨hp,mem_product.mpr ⟨hq,hs⟩⟩,h⟩)
 · refine ⟨1,one_pos,fun p hp q hq s hs h=>?_⟩
   exact absurd ⟨(p,q,s),Z4
    ⟨mem_product.mpr ⟨hp,mem_product.mpr ⟨hq,hs⟩⟩,h⟩⟩ k5
theorem ip {k:ℕ} (hk:2<=k) {P:Z1 Pt} (hP:NoKCollinear k P)
  {A:Fin 3->Z1 Pt} (hA0:A 0⊆P) {X:Fin 3->Z} (hw:wt X 0≠0) {δ:Z}
  (hk0:(k:Z)<=(1-δ)*(A 0).card) :
  ∃ h>0,∀ H l0 l1,Wit A X δ H l0 l1->h<=H:= by
 set D:Z:=2*∑ p∈P,|p.1| + 1 with hD
 have hD0:0 < D:=by
  have:0<=∑ p∈P,|p.1|:=sum_nonneg (fun p _=>abs_nonneg _);linarith
 have hDle:∀ p∈P,∀ q∈P,|p.1-q.1|<=D:=by
  intro p hp q hq
  have h1:|p.1|<=∑ p∈P,|p.1|:=
   single_le_sum (f:=fun p:Pt=>|p.1|) (fun p _=>abs_nonneg _) hp
  have h2:|q.1|<=∑ p∈P,|p.1|:=
   single_le_sum (f:=fun p:Pt=>|p.1|) (fun p _=>abs_nonneg _) hq
  have:=abs_sub p.1 q.1;linarith
 obtain ⟨d,hd,hdle⟩:=ga P;have yv:0 < |wt X 0|:=abs_pos.mpr hw
 refine ⟨|wt X 0| * d/(3*D),by positivity,fun H l0 l1 hW=>?_⟩
 set B:=(A 0).filter (fun p=>|wt X 0*(p.2-(l0+l1*p.1))|<=H) with hB
 have hBk:k<=B.card:=by
  have:=hk0.trans (hW 0);exact_mod_cast this
 have v5:B⊆P:=(filter_subset _ _).trans hA0;obtain ⟨p,hp,q,hq,s,hs,hdet⟩:=io hk hP v5 hBk
 have he:∀ x∈B,|x.2-(l0+l1*x.1)|<=H / |wt X 0|:=by
  intro x hx;have:=(Z3 hx).2;rw[abs_mul] at this;rw[le_div_iff₀ yv];linarith
 have h1:=hdle p (v5 hp) q (v5 hq) s (v5 hs) hdet;rw[gf p q s l0 l1,abs_neg] at h1;have hHw:0<=H / |wt X 0|:=le_trans (abs_nonneg _) (he p hp)
 have b1:|(q.1-s.1)*(p.2-(l0+l1*p.1))|<=D*(H / |wt X 0|):=by
  rw[abs_mul];exact mul_le_mul (hDle q (v5 hq) s (v5 hs)) (he p hp) (abs_nonneg _) hD0.le
 have b2:|(s.1-p.1)*(q.2-(l0+l1*q.1))|<=D*(H / |wt X 0|):=by
  rw[abs_mul];exact mul_le_mul (hDle s (v5 hs) p (v5 hp)) (he q hq) (abs_nonneg _) hD0.le
 have b3:|(p.1-q.1)*(s.2-(l0+l1*s.1))|<=D*(H / |wt X 0|):=by
  rw[abs_mul];exact mul_le_mul (hDle p (v5 hp) q (v5 hq)) (he s hs) (abs_nonneg _) hD0.le
 have htot:=(abs_add_three _ _ _).trans (add_le_add (add_le_add b1 b2) b3)
 have:d<=3*D*(H / |wt X 0|):=by linarith
 rw[div_le_iff₀ (by positivity)]
 rw[mul_div_assoc'] at this;rw[le_div_iff₀ yv] at this;linarith
theorem iI {k:ℕ} (hk:2<=k) {P:Z1 Pt} (hP:NoKCollinear k P)
  {A:Fin 3->Z1 Pt} (hA:∀ i,A i⊆P) {X:Fin 3->Z} (hw:wt X 0≠0) {δ:Z}
  (hδ0:0<=δ) (hk0:(k:Z)<=(1-δ)*(A 0).card) :
  ∃ H l0 l1:Z,0 < H/\Wit A X δ H l0 l1/\∀ l0' l1',¬ Wit A X δ (H/2) l0' l1':= by
 set H0:Z:=1+∑ i:Fin 3,∑ p∈P,|wt X i*p.2| with hH0
 have hH0pos:0 < H0:=by
  have:0<=∑ i:Fin 3,∑ p∈P,|wt X i*p.2|:=
   sum_nonneg (fun i _=>sum_nonneg (fun p _=>abs_nonneg _))
  linarith
 have xr:Wit A X δ H0 0 0:=by
  intro i
  have hfil:(A i).filter (fun p=>|wt X i*(p.2-(0+0*p.1))|<=H0)=A i:=by
   refine filter_true_of_mem (fun p hp=>?_);simp only[zero_mul,add_zero,sub_zero]
   have h1:|wt X i*p.2|<=∑ p∈P,|wt X i*p.2|:=
    single_le_sum (f:=fun p:Pt=>|wt X i*p.2|) (fun p _=>abs_nonneg _)
     (hA i hp)
   have h2:∑ p∈P,|wt X i*p.2|<=∑ i:Fin 3,∑ p∈P,|wt X i*p.2|:=
    single_le_sum (f:=fun i:Fin 3=>∑ p∈P,|wt X i*p.2|)
     (fun i _=>sum_nonneg (fun p _=>abs_nonneg _)) (Finset.mem_univ i)
   linarith
  rw[hfil];have:(0:Z)<=(A i).card:=Z6 _;nlinarith
 obtain ⟨h,hh,x3⟩:=ip hk hP (hA 0) hw hk0
 have hex:∃ t:ℕ,∀ l0 l1,¬ Wit A X δ (H0/2 ^ (t+1)) l0 l1:=by
  obtain ⟨n,hn⟩:=pow_unbounded_of_one_lt (H0/h) (one_lt_two:(1:Z) < 2);refine ⟨n,fun l0 l1 hW=>?_⟩;have h1:=x3 _ _ _ hW
  have h2:H0 < 2 ^ n*h:=by rwa[div_lt_iff₀ hh] at hn
  have h3:H0/2 ^ (n+1) < h:=by
   rw[div_lt_iff₀ (by positivity),pow_succ]
   nlinarith [pow_pos (two_pos:(0:Z) < 2) n]
  linarith
 classical
 refine ⟨H0/2 ^ (Nat.find hex),?_⟩;have hspec:=Nat.find_spec hex;rcases hfind:Nat.find hex with _ | s
 · refine ⟨0,0,by simpa using hH0pos,by simpa using xr,fun l0' l1'=>?_⟩
   have:=hspec l0' l1';rw[hfind] at this
   simpa using this
 · have hmin:=Nat.find_min hex (show s < Nat.find hex by omega)
   push Not at hmin;obtain ⟨l0,l1,hW⟩:=hmin
   refine ⟨l0,l1,by positivity,hW,fun l0' l1'=>?_⟩
   have:=hspec l0' l1';rw[hfind] at this;rw[div_div,<-pow_succ];exact this
end ThreeStrips
end BLBC
end
section
open Set
namespace BLBC
open scoped Classical
namespace ThreeStrips
noncomputable def aV (A:Z1 Pt) (Y:Pt->Z) (τ a:Z):Z1 Pt:=
 A.filter (fun p=>|Y p-a| < τ)
noncomputable def ej (A:Z1 Pt) (Y:Pt->Z) (S:Z1 Z) (τ R:Z):Z1 Pt:=
 A.filter (fun p=>|Y p|<=R/\∀ a∈S,τ<=|Y p-a|)
noncomputable def bx (A:Z1 Pt) (Y:Pt->Z) (R:Z):Z1 Pt:=
 A.filter (fun p=>R < |Y p|)
theorem eN (A:Z1 Pt) (Y:Pt->Z) (b a:Z):aV A Y b a⊆A:=
 filter_subset _ _
theorem es (A:Z1 Pt) (Y:Pt->Z) (S:Z1 Z) (b R:Z) {p:Pt}
  (hp:p∈A):(∃ a∈S,|Y p-a| < b)\/p∈ej A Y S b R\/p∈bx A Y R:= by
 by_cases hf:R < |Y p|
 · exact Or.inr (Or.inr (Z4 ⟨hp,hf⟩))
 by_cases hc:∃ a∈S,|Y p-a| < b
 · exact Or.inl hc
 push Not at hf hc;exact Or.inr (Or.inl (Z4 ⟨hp,hf,hc⟩))
theorem jh (A:Z1 Pt) (Y:Pt->Z) (S:Z1 Z) (c R:Z)
  (hgap:∀ a∈S,∀ b∈S,a≠b->2*c<=|a-b|) (hSR:∀ a∈S,|a| + c<=R) :
  ∑ a∈S,((aV A Y c a).card:Z)+(bx A Y R).card<=A.card:= by
 have m6:(S:Set Z).PairwiseDisjoint (aV A Y c):=by
  intro a ha b hb vz;simp only[Function.onFun];rw[Finset.disjoint_left];intro p hpa hpb;have h1:=(Z3 hpa).2;have h2:=(Z3 hpb).2;have:=hgap a ha b hb vz
  have:|a-b| < 2*c:=by
   calc |a-b|=|(Y p-b)-(Y p-a)|:=by ring_nf
     _<=|Y p-b| + |Y p-a|:=abs_sub _ _
     _ < 2*c:=by linarith
  linarith
 have kh:=card_biUnion m6
 have hdisj2:Disjoint (S.biUnion (aV A Y c)) (bx A Y R):=by
  rw[Finset.disjoint_left];intro p hp hpf;obtain ⟨a,ha,hpa⟩:=Finset.mem_biUnion.mp hp;have h1:=(Z3 hpa).2;have h2:=(Z3 hpf).2;have:=hSR a ha
  have:|Y p| < |a| + c:=by
   calc |Y p|=|(Y p-a)+a|:=by ring_nf
     _<=|Y p-a| + |a|:=abs_add_le _ _
     _ < |a| + c:=by linarith
  linarith
 have kk:S.biUnion (aV A Y c)∪bx A Y R⊆A:=by
  intro p hp;rcases Finset.mem_union.mp hp with hp | hp
  · obtain ⟨a,_,hpa⟩:=Finset.mem_biUnion.mp hp
    exact eN A Y c a hpa
  · exact filter_subset _ _ hp
 have:=Z2 kk;rw[card_union_of_disjoint hdisj2,kh] at this;exact_mod_cast this
theorem bW {κ y K B:Z} (hκ:|κ|<=K) (hy:|y|<=B):|κ*y|<=K*B:=by
 rw[abs_mul];exact mul_le_mul hκ hy (abs_nonneg _) ((abs_nonneg _).trans hκ)
theorem ei {y0 y1 y2 a b d κ0 κ1 κ2 e c Smax:Z}
  (hk0:|κ0-1|<=2*c) (hk1:|κ1-1|<=2*c) (hk2:|κ2-1|<=2*c)
  (hrel:κ0*y0+κ1*y1+κ2*y2=0) (h0:|y0-a| < e) (h1:|y1-b| < e)
  (h2:|y2-d| < e) (ha:|a|<=Smax) (hb:|b|<=Smax) (hd:|d|<=Smax)
  (hη:6*c*(Smax+e)<=e):|a+b+d| < 4*e:= by
 have hy0:|y0|<=Smax+e:=by have:=abs_sub_abs_le_abs_sub y0 a;linarith
 have hy1:|y1|<=Smax+e:=by have:=abs_sub_abs_le_abs_sub y1 b;linarith
 have hy2:|y2|<=Smax+e:=by have:=abs_sub_abs_le_abs_sub y2 d;linarith
 have e0:=bW (abs_sub_comm κ0 1 ▸ hk0) hy0;have e1:=bW (abs_sub_comm κ1 1 ▸ hk1) hy1;have e2:=bW (abs_sub_comm κ2 1 ▸ hk2) hy2
 have vr:a+b+d=(a-y0)+(b-y1)+(d-y2)+
   ((1-κ0)*y0+(1-κ1)*y1+(1-κ2)*y2):=by linear_combination hrel
 rw[vr];have t1:=abs_add_three (a-y0) (b-y1) (d-y2);have t2:=abs_add_three ((1-κ0)*y0) ((1-κ1)*y1) ((1-κ2)*y2)
 have t3:=abs_add_le ((a-y0)+(b-y1)+(d-y2))
  ((1-κ0)*y0+(1-κ1)*y1+(1-κ2)*y2)
 rw[abs_sub_comm a,abs_sub_comm b,abs_sub_comm d] at t1;linarith
theorem bv {y0 y1 y2 b d κ0 κ1 κ2 c a Smax R:Z}
  (hk0:|κ0-1|<=2*a) (hk1:|κ1-1|<=2*a) (hk2:|κ2-1|<=2*a)
  (hrel:κ0*y0+κ1*y1+κ2*y2=0) (h1:|y1-b| < c) (h2:|y2-d| < c)
  (hb:|b|<=Smax) (hd:|d|<=Smax) (hη:a<=1/8) (hR:6*(Smax+c)<=R)
  (hτ:0 < c) (hS:0<=Smax):|y0|<=R:= by
 have hy1:|y1|<=Smax+c:=by have:=abs_sub_abs_le_abs_sub y1 b;linarith
 have hy2:|y2|<=Smax+c:=by have:=abs_sub_abs_le_abs_sub y2 d;linarith
 have hκ1:|κ1|<=5/4:=by have:=abs_sub_abs_le_abs_sub κ1 1;rw[abs_one] at this;linarith
 have hκ2:|κ2|<=5/4:=by have:=abs_sub_abs_le_abs_sub κ2 1;rw[abs_one] at this;linarith
 have hκ0:3/4<=|κ0|:=by have:=abs_sub_abs_le_abs_sub 1 κ0;rw[abs_one,abs_sub_comm] at this;linarith
 have e1:=bW hκ1 hy1;have e2:=bW hκ2 hy2
 have:κ0*y0=-(κ1*y1+κ2*y2):=by linarith
 have h3:|κ0| * |y0|<=5/4*(Smax+c)+5/4*(Smax+c):=by
  rw[<-abs_mul,this,abs_neg];exact(abs_add_le _ _).trans (add_le_add e1 e2)
 by_contra mu
 push Not at mu;have:3/4 * |y0|<=|κ0| * |y0|:=Z9 hκ0 (abs_nonneg _);nlinarith
theorem dW {wi wj wh cj ch f1 x Xi ri a Smax:Z} (hwj:wj≠0) (hwh:wh≠0)
  (hf:wi*f1=cj/wj-ch/wh) (hx:|x-Xi|<=ri) (hrj:ri<=a * |wj|)
  (hrh:ri<=a * |wh|) (hcj:|cj|<=Smax) (hch:|ch|<=Smax) (_hη:0<=a) :
  |wi*f1*(x-Xi)|<=2*a*Smax:= by
 have hri:0<=ri:=(abs_nonneg _).trans hx
 have hj:ri / |wj|<=a:=by rw[div_le_iff₀ (abs_pos.mpr hwj)];exact hrj
 have hh:ri / |wh|<=a:=by rw[div_le_iff₀ (abs_pos.mpr hwh)];exact hrh
 rw[hf,abs_mul]
 have h1:|cj/wj-ch/wh|<=|cj| / |wj| + |ch| / |wh|:=by rw[<-abs_div,<-abs_div];exact abs_sub _ _
 have h2:(|cj| / |wj| + |ch| / |wh|)*ri=|cj| *(ri / |wj|)+|ch| *(ri / |wh|):=by ring
 have h3:|cj| *(ri / |wj|)<=Smax*a:=
  mul_le_mul hcj hj (div_nonneg hri (abs_nonneg _)) ((abs_nonneg _).trans hcj)
 have h4:|ch| *(ri / |wh|)<=Smax*a:=
  mul_le_mul hch hh (div_nonneg hri (abs_nonneg _)) ((abs_nonneg _).trans hch)
 calc |cj/wj-ch/wh| * |x-Xi|<=(|cj| / |wj| + |ch| / |wh|)*ri:=
       mul_le_mul h1 hx (abs_nonneg _) (by positivity)
   _<=2*a*Smax:=by rw[h2];linarith
theorem jl {X r:Fin 3->Z} {a Smax:Z} (k5:∀ i j,i≠j->X i≠X j)
  (hratio:∀ i j,i≠j->r i<=a * |X i-X j|) (hη0:0<=a) (c:Fin 3->Z)
  (hc:c 0+c 1+c 2=0) (hS:∀ i,|c i|<=Smax) :
  ∃ f0 f1:Z,∀ i,∀ x:Z,|x-X i|<=r i->
   |wt X i*(f0+f1*x)-c i|<=2*a*Smax:= by
 have w0:=bo k5 0;have w1:=bo k5 1;have w2:=bo k5 2;simp only[wt_zero,wt_one,wt_two] at w0 w1 w2;have w01:X 0-X 1≠0:=w2
 obtain ⟨f1,hf1⟩:∃ f1:Z,f1=(c 0/(X 1-X 2)-c 1/(X 2-X 0))/(X 0-X 1):=
  ⟨_,rfl⟩
 obtain ⟨f0,hf0⟩:∃ f0:Z,f0=c 0/(X 1-X 2)-f1*X 0:=⟨_,rfl⟩
 have E0:f0+f1*X 0=c 0/(X 1-X 2):=by rw[hf0];ring
 have E1:f0+f1*X 1=c 1/(X 2-X 0):=by rw[hf0,hf1];field_simp;ring
 have E2:f0+f1*X 2=c 2/(X 0-X 1):=by
  have wr:c 2=-(c 0+c 1):=by linarith
  rw[hf0,hf1,wr];field_simp;ring
 refine ⟨f0,f1,fun i x hx=>?_⟩
 fin_cases i
 · simp only[Fin.zero_eta,Fin.isValue,wt_zero]
   have:(X 1-X 2)*(f0+f1*x)-c 0=(X 1-X 2)*f1*(x-X 0):= by
    have:(X 1-X 2)*(f0+f1*X 0)=c 0:=by rw[E0];field_simp
    linear_combination this
   rw[this]
   refine dW (wj:=X 2-X 0) (wh:=X 0-X 1) (cj:=c 1) (ch:=c 2) w1 w01 ?_ hx
    ?_ ?_ (hS 1) (hS 2) hη0
   · rw[<-E1,<-E2];ring
   · have:=hratio 0 2 (by decide);rwa[abs_sub_comm] at this
   · exact hratio 0 1 (by decide)
 · simp only[Fin.mk_one,Fin.isValue,wt_one]
   have:(X 2-X 0)*(f0+f1*x)-c 1=(X 2-X 0)*f1*(x-X 1):= by
    have:(X 2-X 0)*(f0+f1*X 1)=c 1:=by rw[E1];field_simp
    linear_combination this
   rw[this]
   refine dW (wj:=X 0-X 1) (wh:=X 1-X 2) (cj:=c 2) (ch:=c 0) w01 w0 ?_ hx
    ?_ ?_ (hS 2) (hS 0) hη0
   · rw[<-E2,<-E0];ring
   · have:=hratio 1 0 (by decide);rwa[abs_sub_comm] at this
   · exact hratio 1 2 (by decide)
 · simp only[Fin.reduceFinMk,Fin.isValue,wt_two]
   have:(X 0-X 1)*(f0+f1*x)-c 2=(X 0-X 1)*f1*(x-X 2):= by
    have:(X 0-X 1)*(f0+f1*X 2)=c 2:=by rw[E2];field_simp
    linear_combination this
   rw[this]
   refine dW (wj:=X 1-X 2) (wh:=X 2-X 0) (cj:=c 0) (ch:=c 1) w0 w1 ?_ hx
    ?_ ?_ (hS 0) (hS 1) hη0
   · rw[<-E0,<-E1];ring
   · have:=hratio 2 1 (by decide);rwa[abs_sub_comm] at this
   · exact hratio 2 0 (by decide)
theorem iR (A:Fin 3->Z1 Pt) (Y:Fin 3->Pt->Z) (Sb:Fin 3->Z1 Z)
  (c R:Z)
  (vr:∀ t∈ae (A 0) (A 1) (A 2),∀ a∈Sb 0,∀ b∈Sb 1,∀ d∈Sb 2,
   |Y 0 t.1-a| < c->|Y 1 t.2.1-b| < c->|Y 2 t.2.2-d| < c->a+b+d=0)
  (hfar0:∀ t∈ae (A 0) (A 1) (A 2),R < |Y 0 t.1|->∀ b∈Sb 1,∀ d∈Sb 2,
   |Y 1 t.2.1-b| < c->|Y 2 t.2.2-d| < c->False)
  (hfar1:∀ t∈ae (A 0) (A 1) (A 2),R < |Y 1 t.2.1|->∀ a∈Sb 0,∀ d∈Sb 2,
   |Y 0 t.1-a| < c->|Y 2 t.2.2-d| < c->False)
  (hfar2:∀ t∈ae (A 0) (A 1) (A 2),R < |Y 2 t.2.2|->∀ a∈Sb 0,∀ b∈Sb 1,
   |Y 0 t.1-a| < c->|Y 1 t.2.1-b| < c->False) :
  (tri A:Z)<=∑ z∈aw (Sb 0) (Sb 1) (Sb 2),
    ((ae (aV (A 0) (Y 0) c z.1) (aV (A 1) (Y 1) c z.2.1)
     (aV (A 2) (Y 2) c z.2.2)).card:Z)+
   ((((ae (A 0) (A 1) (A 2)).filter
    (fun t=>t.1∈ej (A 0) (Y 0) (Sb 0) c R/\t.2.1∈A 1)).card:Z)+
   (((ae (A 0) (A 1) (A 2)).filter
    (fun t=>t.1∈A 0/\t.2.1∈ej (A 1) (Y 1) (Sb 1) c R)).card:Z)+
   (((ae (A 0) (A 1) (A 2)).filter
    (fun t=>t.1∈A 0/\t.2.2∈ej (A 2) (Y 2) (Sb 2) c R)).card:Z))+
   ((((ae (A 0) (A 1) (A 2)).filter
    (fun t=>t.1∈bx (A 0) (Y 0) R/\t.2.1∈bx (A 1) (Y 1) R)).card:Z)+
   (((ae (A 0) (A 1) (A 2)).filter
    (fun t=>t.1∈bx (A 0) (Y 0) R/\t.2.2∈bx (A 2) (Y 2) R)).card:Z)+
   (((ae (A 0) (A 1) (A 2)).filter
    (fun t=>t.2.1∈bx (A 1) (Y 1) R/\t.2.2∈bx (A 2) (Y 2) R)).card:Z)):= by
 set Tr:=ae (A 0) (A 1) (A 2) with hTr
 set Bi:=(aw (Sb 0) (Sb 1) (Sb 2)).biUnion (fun z=>
  ae (aV (A 0) (Y 0) c z.1) (aV (A 1) (Y 1) c z.2.1) (aV (A 2) (Y 2) c z.2.2))
  with hBi
 set R0:=Tr.filter (fun t=>t.1∈ej (A 0) (Y 0) (Sb 0) c R/\t.2.1∈A 1) with hR0
 set R1:=Tr.filter (fun t=>t.1∈A 0/\t.2.1∈ej (A 1) (Y 1) (Sb 1) c R) with hR1
 set R2:=Tr.filter (fun t=>t.1∈A 0/\t.2.2∈ej (A 2) (Y 2) (Sb 2) c R) with hR2
 set F01:=Tr.filter (fun t=>t.1∈bx (A 0) (Y 0) R/\t.2.1∈bx (A 1) (Y 1) R)
  with hF01
 set F02:=Tr.filter (fun t=>t.1∈bx (A 0) (Y 0) R/\t.2.2∈bx (A 2) (Y 2) R)
  with hF02
 set F12:=Tr.filter (fun t=>t.2.1∈bx (A 1) (Y 1) R/\t.2.2∈bx (A 2) (Y 2) R)
  with hF12
 have kk:Tr⊆Bi∪R0∪R1∪R2∪F01∪F02∪F12:=by
  rintro ⟨p,q,s⟩ ht
  have mw:=ai.mp ht;obtain ⟨⟨hp,hq,hs⟩,-,-,-,-⟩:=mw;simp only at hp hq hs;simp only[Finset.mem_union]
  by_cases r0:p∈ej (A 0) (Y 0) (Sb 0) c R
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
     (Z4 ⟨ht,r0,hq⟩))))))
  by_cases r1:q∈ej (A 1) (Y 1) (Sb 1) c R
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Z4 ⟨ht,hp,r1⟩)))))
  by_cases r2:s∈ej (A 2) (Y 2) (Sb 2) c R
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Z4 ⟨ht,hp,r2⟩))))
  by_cases f01:p∈bx (A 0) (Y 0) R/\q∈bx (A 1) (Y 1) R
  · exact Or.inl (Or.inl (Or.inr (Z4 ⟨ht,f01⟩)))
  by_cases f02:p∈bx (A 0) (Y 0) R/\s∈bx (A 2) (Y 2) R
  · exact Or.inl (Or.inr (Z4 ⟨ht,f02⟩))
  by_cases f12:q∈bx (A 1) (Y 1) R/\s∈bx (A 2) (Y 2) R
  · exact Or.inr (Z4 ⟨ht,f12⟩)
  have T0:=es (A 0) (Y 0) (Sb 0) c R hp;have T1:=es (A 1) (Y 1) (Sb 1) c R hq;have T2:=es (A 2) (Y 2) (Sb 2) c R hs
  have farv:∀ {i:Fin 3} {x:Pt},x∈bx (A i) (Y i) R->R < |Y i x|:=
   fun hx=>(Z3 hx).2
  have c0:∃ a∈Sb 0,|Y 0 p-a| < c:=by
   rcases T0 with h | h | h
   · exact h
   · exact absurd h r0
   · exfalso
     have g1:∃ b∈Sb 1,|Y 1 q-b| < c:=by
      rcases T1 with h' | h' | h'
      · exact h'
      · exact absurd h' r1
      · exact absurd ⟨h,h'⟩ f01
     have g2:∃ d∈Sb 2,|Y 2 s-d| < c:=by
      rcases T2 with h' | h' | h'
      · exact h'
      · exact absurd h' r2
      · exact absurd ⟨h,h'⟩ f02
     obtain ⟨b,hb,hqb⟩:=g1;obtain ⟨d,hd,hsd⟩:=g2;exact hfar0 _ ht (farv h) b hb d hd hqb hsd
  have c1:∃ b∈Sb 1,|Y 1 q-b| < c:=by
   rcases T1 with h | h | h
   · exact h
   · exact absurd h r1
   · exfalso
     have g0:∃ a∈Sb 0,|Y 0 p-a| < c:=c0
     have g2:∃ d∈Sb 2,|Y 2 s-d| < c:=by
      rcases T2 with h' | h' | h'
      · exact h'
      · exact absurd h' r2
      · exact absurd ⟨h,h'⟩ f12
     obtain ⟨a,ha,hpa⟩:=g0;obtain ⟨d,hd,hsd⟩:=g2;exact hfar1 _ ht (farv h) a ha d hd hpa hsd
  have c2:∃ d∈Sb 2,|Y 2 s-d| < c:=by
   rcases T2 with h | h | h
   · exact h
   · exact absurd h r2
   · exfalso
     obtain ⟨a,ha,hpa⟩:=c0;obtain ⟨b,hb,hqb⟩:=c1;exact hfar2 _ ht (farv h) a ha b hb hpa hqb
  obtain ⟨a,ha,hpa⟩:=c0;obtain ⟨b,hb,hqb⟩:=c1;obtain ⟨d,hd,hsd⟩:=c2;refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ?_)))));refine Finset.mem_biUnion.mpr ⟨(a,b,d),?_,?_⟩
  · exact aR.mpr ⟨⟨ha,hb,hd⟩,vr _ ht a ha b hb d hd hpa hqb hsd⟩
  · obtain ⟨-,n1,n2,n3,wx⟩:=ai.mp ht
    exact ai.mpr ⟨⟨Z4 ⟨hp,hpa⟩,Z4 ⟨hq,hqb⟩,
     Z4 ⟨hs,hsd⟩⟩,n1,n2,n3,wx⟩
 have kh:=Z2 kk;have u1:=Finset.card_union_le (Bi∪R0∪R1∪R2∪F01∪F02) F12;have u2:=Finset.card_union_le (Bi∪R0∪R1∪R2∪F01) F02;have u3:=Finset.card_union_le (Bi∪R0∪R1∪R2) F01;have u4:=Finset.card_union_le (Bi∪R0∪R1) R2;have u5:=Finset.card_union_le (Bi∪R0) R1;have u6:=Finset.card_union_le Bi R0
 have hBi_le:=card_biUnion_le (s:=aw (Sb 0) (Sb 1) (Sb 2)) (t:=fun z=>
  ae (aV (A 0) (Y 0) c z.1) (aV (A 1) (Y 1) c z.2.1) (aV (A 2) (Y 2) c z.2.2))
 rw[<-hBi] at hBi_le
 have htot:Tr.card<=∑ z∈aw (Sb 0) (Sb 1) (Sb 2),
   (ae (aV (A 0) (Y 0) c z.1) (aV (A 1) (Y 1) c z.2.1)
    (aV (A 2) (Y 2) c z.2.2)).card +
   (R0.card+R1.card+R2.card)+(F01.card+F02.card+F12.card):=by omega
 unfold tri;rw[<-hTr];exact_mod_cast htot
theorem iW (A:Z1 Pt) (Y:Pt->Z) (S:Z1 Z) (c R ϖ b:Z)
  (hrem:((A.filter (fun p=>|Y p|<=R/\∀ a∈S,c<=|Y p-a|)).card:Z)<=b*A.card)
  (hϖ:0<=ϖ) (hϖS:ϖ * S.card<=b) :
  ((ej A Y (S.filter (fun x=>ϖ * A.card<=((aV A Y c x).card:Z))) c R).card:Z)<=
   2*b*A.card:= by
 set Sb:=S.filter (fun x=>ϖ * A.card<=((aV A Y c x).card:Z)) with hSb
 set Sm:=S.filter (fun x=>¬ ϖ * A.card<=((aV A Y c x).card:Z)) with hSm
 have kk:ej A Y Sb c R⊆
   A.filter (fun p=>|Y p|<=R/\∀ a∈S,c<=|Y p-a|)∪Sm.biUnion (aV A Y c):= by
  intro p hp;obtain ⟨hpA,hpR,hpS⟩:=Z3 hp;rw[Finset.mem_union]
  by_cases hall:∀ a∈S,c<=|Y p-a|
  · exact Or.inl (Z4 ⟨hpA,hpR,hall⟩)
  · push Not at hall
    obtain ⟨a,haS,hpa⟩:=hall;have haSb:a∉Sb:=fun h=>absurd (hpS a h) (not_le.mpr hpa)
    have haSm:a∈Sm:=by
     rw[hSm,mem_filter];rw[hSb,mem_filter] at haSb;exact ⟨haS,fun h=>haSb ⟨haS,h⟩⟩
    exact Or.inr (Finset.mem_biUnion.mpr ⟨a,haSm,Z4 ⟨hpA,hpa⟩⟩)
 have h1:=(Z2 kk).trans (Finset.card_union_le _ _);have h2:=card_biUnion_le (s:=Sm) (t:=aV A Y c)
 have h3:∑ x∈Sm,((aV A Y c x).card:Z)<=∑ _x∈S,ϖ * A.card:=by
  calc ∑ x∈Sm,((aV A Y c x).card:Z)<=∑ _x∈Sm,ϖ * A.card:=
        sum_le_sum (fun x hx=>le_of_lt (not_le.mp (Z3 hx).2))
    _<=∑ _x∈S,ϖ * A.card:= by
        rw[sum_const,sum_const];have hc:Sm.card<=S.card:=card_filter_le _ _;have:(0:Z)<=ϖ * A.card:=mul_nonneg hϖ (Z6 _);simp only[nsmul_eq_mul]
        have:(Sm.card:Z)<=S.card:=by exact_mod_cast hc
        nlinarith
 rw[sum_const,nsmul_eq_mul] at h3
 have h4:((ej A Y Sb c R).card:Z)<=
   ((A.filter (fun p=>|Y p|<=R/\∀ a∈S,c<=|Y p-a|)).card:Z)+
    ∑ x∈Sm,((aV A Y c x).card:Z):= by
  have:=h1.trans (Nat.add_le_add_left h2 _);exact_mod_cast this
 have hA0:(0:Z)<=A.card:=Z6 _;nlinarith
theorem i7 {A:Z1 Pt} {Y:Pt->Z} {R δ:Z} (hR:1<=R)
  (hwit:(1-δ)*A.card<=((A.filter (fun p=>|Y p|<=1)).card:Z)) :
  ((bx A Y R).card:Z)<=δ*A.card:= by
 have m6:Disjoint (bx A Y R) (A.filter (fun p=>|Y p|<=1)):=by
  rw[Finset.disjoint_left];intro p hp hp';have:=(Z3 hp).2;have:=(Z3 hp').2;linarith
 have kk:bx A Y R∪A.filter (fun p=>|Y p|<=1)⊆A:=
  Finset.union_subset (filter_subset _ _) (filter_subset _ _)
 have:=Z2 kk;rw[card_union_of_disjoint m6] at this
 have:((bx A Y R).card:Z)+((A.filter (fun p=>|Y p|<=1)).card:Z)<=A.card:= by exact_mod_cast this
 linarith
theorem h9 {e K L x y z:Z} (hx:0 < x) (hy:0 < y) (hz:0 < z) (he:0 < e)
  (hL:0 < L) (hK:0 < K) (h1:e<=K*x*z) (h2:e<=K*y*z)
  (h3:L ^ 3*(x*y*z) ^ 2<=e ^ 3):K*x*y<=(K/L) ^ 3*e:= by
 have h4:e ^ 3<=e*(K*x*z)*(K*y*z):=by
  have:=mul_le_mul h1 h2 he.le (by positivity)
  have:=Z8 this he.le;nlinarith
 have h5:L ^ 3*(x*y)*(x*y*z ^ 2)<=K ^ 2*e*(x*y*z ^ 2):=by nlinarith
 have h6:L ^ 3*(x*y)<=K ^ 2*e:=le_of_mul_le_mul_right h5 (by positivity)
 rw[div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
 nlinarith
theorem jC {σ0 κ Λ e ez c0 c1 c2 a0 a1 a2:Z} (hσ0:0<=σ0) (hκ:0<=κ)
  (he:0 < e) (_hc0:0<=c0) (_hc1:0<=c1) (_hc2:0<=c2)
  (ha0:0 < a0) (ha1:0 < a1) (ha2:0 < a2)
  (kk:ez ^ 3<=(Λ*(1+κ)) ^ 3*(c0*c1*c2) ^ 2)
  (hext:(σ0*Λ) ^ 3*(a0*a1*a2) ^ 2<=e ^ 3) :
  (σ0/(1+κ)*ez/e) ^ 3<=(c0/a0*(c1/a1)*(c2/a2)) ^ 2:= by
 have hk1:0 < 1+κ:=by linarith
 have e1:(σ0/(1+κ)*ez/e) ^ 3=(σ0*ez) ^ 3/((1+κ) ^ 3*e ^ 3):=by field_simp
 have e2:(c0/a0*(c1/a1)*(c2/a2)) ^ 2=(c0*c1*c2) ^ 2/(a0*a1*a2) ^ 2:=by field_simp
 rw[e1,e2,div_le_div_iff₀ (by positivity) (by positivity)]
 calc (σ0*ez) ^ 3*(a0*a1*a2) ^ 2=σ0 ^ 3*ez ^ 3*(a0*a1*a2) ^ 2:=by ring
   _<=σ0 ^ 3*((Λ*(1+κ)) ^ 3*(c0*c1*c2) ^ 2)*(a0*a1*a2) ^ 2:= by gcongr
   _=(c0*c1*c2) ^ 2*(1+κ) ^ 3*((σ0*Λ) ^ 3*(a0*a1*a2) ^ 2):=by ring
   _<=(c0*c1*c2) ^ 2*(1+κ) ^ 3*e ^ 3:=by gcongr
   _=(c0*c1*c2) ^ 2*((1+κ) ^ 3*e ^ 3):=by ring
theorem jz {u b0 b1 b2 δ:Z} (h:1-δ/2 < u) (hδ0:0 < δ) (hδ1:δ<=1)
  (wf:0<=b0) (wn:0<=b1) (zr:0<=b2) (hb0':b0<=1) (hb1':b1<=1) (hb2':b2<=1)
  (hcube:u ^ 3<=(b0*b1*b2) ^ 2):1-δ < b0/\1-δ < b1/\1-δ < b2:= by
 have h1:(1-δ) ^ 2<=(1-δ/2) ^ 3:=by nlinarith [sq_nonneg δ]
 have h2:(1-δ/2) ^ 3 < u ^ 3:=pow_lt_pow_left₀ h (by linarith) (by norm_num)
 have hp:0<=b0*b1*b2:=by positivity
 have h3:1-δ < b0*b1*b2:=by
  by_contra mx
  push Not at mx;have:(b0*b1*b2) ^ 2<=(1-δ) ^ 2:=pow_le_pow_left₀ hp mx 2;linarith
 have h12:b1*b2<=1:=by nlinarith
 have h02:b0*b2<=1:=by nlinarith
 have kn:b0*b1<=1:=by nlinarith
 refine ⟨?_,?_,?_⟩ <;> nlinarith
theorem cI {C δ ξ σ' m g Q:Z} (hC:8<=C) (hδ:δ=1/(9*C))
  (hξ:ξ=δ ^ 2/10000) (hσ1:1-ξ/8<=σ') (hσ2:σ'<=1) (hg0:0<=g) (hgδ:g<=δ)
  (n1:σ'*(1-ξ/4-3*C*g ^ 2)<=m) (n2:m<=1-2/3*g)
  (n4:m ^ 2-Q<=12*Real.sqrt (3*(1-m))) (n5:Q<=(1-δ/2)*m):False:= by
 have hCpos:0 < C:=by linarith
 have hδpos:0 < δ:=by rw[hδ];positivity
 have hCδ:C*δ=1/9:=by rw[hδ];field_simp
 have hδle:δ<=1/72:=by rw[hδ,div_le_div_iff₀ (by positivity) (by norm_num)];linarith
 have hξpos:0 < ξ:=by rw[hξ];positivity
 have hξle:ξ<=δ/720000:=by rw[hξ];nlinarith
 have hσ0:0<=σ':=by nlinarith
 have hg2:3*C*g ^ 2<=g/3:=by
  have:3*C*g ^ 2<=3*C*δ*g:= by
   have:=Z8 hgδ (by positivity:0<=3*C*g)
   nlinarith
  rw[show 3*C*δ*g=3*(C*δ)*g by ring,hCδ] at this
  linarith
 have hm1:σ'*(1-ξ/4)-g/3<=m:=by
  have:σ'*(3*C*g ^ 2)<=g/3:= by
   have h0:0<=3*C*g ^ 2:=by positivity
   nlinarith
  nlinarith
 have hg98:g<=9*ξ/8:=by nlinarith
 have hg2':3*C*g ^ 2<=ξ/1000:=by
  have h1:g ^ 2<=(9*ξ/8) ^ 2:=pow_le_pow_left₀ hg0 hg98 2
  have h2:3*C*g ^ 2<=3*C*(9*ξ/8) ^ 2:=by nlinarith
  have h3:C*ξ<=1/6480000:=by
   have:C*ξ<=C*(δ/720000):=Z8 hξle hCpos.le
   rw[show C*(δ/720000)=C*δ/720000 by ring,hCδ] at this
   linarith
  nlinarith
 have hmlow:1-ξ/2<=m:=by nlinarith
 have hm1':m<=1:=by linarith
 have xt:Real.sqrt (3*(1-m))<=δ/50:=by
  have:3*(1-m)<=(δ/50) ^ 2:=by nlinarith
  calc Real.sqrt (3*(1-m))<=Real.sqrt ((δ/50) ^ 2):=sqrt_le_sqrt this
    _=δ/50:=sqrt_sq (by positivity)
 have hA:m*(m-1+δ/2)<=12*(δ/50):=by nlinarith
 have hB1:99/100<=m:=by nlinarith
 have hB2:49/100*δ<=m-1+δ/2:=by nlinarith
 have hB:99/100*(49/100*δ)<=m*(m-1+δ/2):=
  mul_le_mul hB1 hB2 (by positivity) (by linarith)
 nlinarith
theorem cQ {k M:ℕ} {c a:Z} {P:Z1 Pt} {A:Fin 3->Z1 Pt}
  {X r:Fin 3->Z} (hconf:iy k M c a P A X r) (l0 l1 H:Z) (hH:H≠0)
  {t:Pt×Pt×Pt} (ht:t∈ae (A 0) (A 1) (A 2)) :
  ∃ κ0 κ1 κ2:Z,|κ0-1|<=2*a/\|κ1-1|<=2*a/\|κ2-1|<=2*a/\
   κ0*Yh X l0 l1 H 0 t.1+κ1*Yh X l0 l1 H 1 t.2.1+κ2*Yh X l0 l1 H 2 t.2.2=0:= by
 obtain ⟨⟨m1,m2,m3⟩,-,-,-,wx⟩:=ai.mp ht
 exact jP hconf.ne hconf.ratio (hconf.strip 0 _ m1) (hconf.strip 1 _ m2)
  (hconf.strip 2 _ m3) (di wx) l0 l1 H hH
theorem jD {k M:ℕ} {c e:Z} {P:Z1 Pt} {A:Fin 3->Z1 Pt}
  {X r:Fin 3->Z} (hconf:iy k M c e P A X r) {l0 l1 H:Z} (hH:H≠0)
  {S:Fin 3->Z1 Z} {f Smax:Z} (hSmax:∀ i,∀ a∈S i,|a|<=Smax)
  (y7:∀ a∈S 0,∀ b∈S 1,∀ d∈S 2,a+b+d≠0->4*f<=|a+b+d|)
  (hητ:6*e*(Smax+f)<=f) :
  ∀ t∈ae (A 0) (A 1) (A 2),∀ a∈S 0,∀ b∈S 1,∀ d∈S 2,
   |Yh X l0 l1 H 0 t.1-a| < f->|Yh X l0 l1 H 1 t.2.1-b| < f->
   |Yh X l0 l1 H 2 t.2.2-d| < f->a+b+d=0:= by
 intro t ht a ha b hb d hd h0 h1 h2;obtain ⟨κ0,κ1,κ2,k0,k1,k2,hrel⟩:=cQ hconf l0 l1 H hH ht
 have:=ei k0 k1 k2 hrel h0 h1 h2 (hSmax 0 a ha) (hSmax 1 b hb)
  (hSmax 2 d hd) hητ
 by_contra k5
 have:=y7 a ha b hb d hd k5;linarith
theorem jE {k M:ℕ} {c e:Z} {P:Z1 Pt} {A:Fin 3->Z1 Pt}
  {X r:Fin 3->Z} (hconf:iy k M c e P A X r) {l0 l1 H:Z} (hH:H≠0)
  {S:Fin 3->Z1 Z} {f Smax R:Z} (hSmax:∀ i,∀ a∈S i,|a|<=Smax)
  (hη:e<=1/8) (hR:6*(Smax+f)<=R) (hτ:0 < f) (hS:0<=Smax) :
  (∀ t∈ae (A 0) (A 1) (A 2),R < |Yh X l0 l1 H 0 t.1|->∀ b∈S 1,∀ d∈S 2,
   |Yh X l0 l1 H 1 t.2.1-b| < f->|Yh X l0 l1 H 2 t.2.2-d| < f->False)/\
  (∀ t∈ae (A 0) (A 1) (A 2),R < |Yh X l0 l1 H 1 t.2.1|->∀ a∈S 0,∀ d∈S 2,
   |Yh X l0 l1 H 0 t.1-a| < f->|Yh X l0 l1 H 2 t.2.2-d| < f->False)/\
  (∀ t∈ae (A 0) (A 1) (A 2),R < |Yh X l0 l1 H 2 t.2.2|->∀ a∈S 0,∀ b∈S 1,
   |Yh X l0 l1 H 0 t.1-a| < f->|Yh X l0 l1 H 1 t.2.1-b| < f->False):= by
 refine ⟨?_,?_,?_⟩
 · intro t ht hfar b hb d hd h1 h2
   obtain ⟨κ0,κ1,κ2,k0,k1,k2,hrel⟩:=cQ hconf l0 l1 H hH ht;have:=bv k0 k1 k2 hrel h1 h2 (hSmax 1 b hb) (hSmax 2 d hd) hη hR hτ hS;linarith
 · intro t ht hfar a ha d hd h0 h2
   obtain ⟨κ0,κ1,κ2,k0,k1,k2,hrel⟩:=cQ hconf l0 l1 H hH ht
   have hrel':κ1*Yh X l0 l1 H 1 t.2.1+κ0*Yh X l0 l1 H 0 t.1 +
     κ2*Yh X l0 l1 H 2 t.2.2=0:=by linarith
   have:=bv k1 k0 k2 hrel' h0 h2 (hSmax 0 a ha) (hSmax 2 d hd) hη hR hτ hS;linarith
 · intro t ht hfar a ha b hb h0 h1
   obtain ⟨κ0,κ1,κ2,k0,k1,k2,hrel⟩:=cQ hconf l0 l1 H hH ht
   have hrel':κ2*Yh X l0 l1 H 2 t.2.2+κ0*Yh X l0 l1 H 0 t.1 +
     κ1*Yh X l0 l1 H 1 t.2.1=0:=by linarith
   have:=bv k2 k0 k1 hrel' h0 h1 (hSmax 0 a ha) (hSmax 1 b hb) hη hR hτ hS;linarith
theorem i0 {k:ℕ} {A:Fin 3->Z1 Pt} {P:Z1 Pt} (hP:NoKCollinear k P)
  (hA:∀ i,A i⊆P) (ha:∀ i,0 < (A i).card) {L C:Z} (hL:0 < L) (hk:0 < k)
  (hLC:((k:Z)/L) ^ 3<=C)
  (hext:L ^ 3*(((A 0).card:Z)*(A 1).card*(A 2).card) ^ 2<=(tri A:Z) ^ 3) :
  0 < (tri A:Z)/\
  (k:Z)*(A 0).card*(A 1).card<=C*tri A/\
  (k:Z)*(A 0).card*(A 2).card<=C*tri A/\
  (k:Z)*(A 1).card*(A 2).card<=C*tri A:= by
 obtain ⟨kn,h02,h12⟩:=fR hP hA
 have a0:(0:Z) < (A 0).card:=by exact_mod_cast ha 0
 have a1:(0:Z) < (A 1).card:=by exact_mod_cast ha 1
 have a2:(0:Z) < (A 2).card:=by exact_mod_cast ha 2
 have zz:(0:Z) < k:=by exact_mod_cast hk
 have he:0 < (tri A:Z):=by
  have h1:0 < L ^ 3*(((A 0).card:Z)*(A 1).card*(A 2).card) ^ 2:=by positivity
  have h2:0 < (tri A:Z) ^ 3:=lt_of_lt_of_le h1 hext
  by_contra mx
  push Not at mx;have:(tri A:Z)=0:=le_antisymm mx (Z6 _);rw[this] at h2;norm_num at h2
 refine ⟨he,?_,?_,?_⟩
 · have:=h9 a0 a1 a2 he hL zz h02 h12 hext
   nlinarith
 · have h3:L ^ 3*(((A 0).card:Z)*(A 2).card*(A 1).card) ^ 2<=(tri A:Z) ^ 3:= by
    have:(((A 0).card:Z)*(A 2).card*(A 1).card) =
     ((A 0).card:Z)*(A 1).card*(A 2).card:=by ring
    rw[this];exact hext
   have h12':(tri A:Z)<=k*(A 2).card*(A 1).card:=by linarith [h12]
   have:=h9 a0 a2 a1 he hL zz kn h12' h3;nlinarith
 · have h3:L ^ 3*(((A 1).card:Z)*(A 2).card*(A 0).card) ^ 2<=(tri A:Z) ^ 3:= by
    have:(((A 1).card:Z)*(A 2).card*(A 0).card) =
     ((A 0).card:Z)*(A 1).card*(A 2).card:=by ring
    rw[this];exact hext
   have h01':(tri A:Z)<=k*(A 1).card*(A 0).card:=by linarith [kn]
   have h02':(tri A:Z)<=k*(A 2).card*(A 0).card:=by linarith [h02]
   have:=h9 a1 a2 a0 he hL zz h01' h02' h3;nlinarith
theorem eS {K u v a b s t D:Z} (hK:0<=K) (_hu0:0<=u) (x7:0<=v)
  (hu:u<=s*a) (hv:v<=t*b) (hs:0<=s) (ht:0<=t) (ha:0<=a)
  (hD:K*a*b<=D):K*u*v<=s*t*D:= by
 calc K*u*v<=K*(s*a)*v:=
       Z9 (Z8 hu hK) x7
   _<=K*(s*a)*(t*b):=Z8 hv (by positivity)
   _=s*t*(K*a*b):=by ring
   _<=s*t*D:=Z8 hD (by positivity)
theorem c9 {k M:ℕ} {c e:Z} {P:Z1 Pt} {A:Fin 3->Z1 Pt}
  {X r:Fin 3->Z} (hconf:iy k M c e P A X r) {l0 l1 H:Z} (hH:H≠0)
  (Sb:Fin 3->Z1 Z) {j Smax R f g C:Z} (hSmax:∀ i,∀ a∈Sb i,|a|<=Smax)
  (y7:∀ a∈Sb 0,∀ b∈Sb 1,∀ d∈Sb 2,a+b+d≠0->4*j<=|a+b+d|)
  (hητ:6*e*(Smax+j)<=j) (hη:e<=1/8) (hR:6*(Smax+j)<=R) (hτ:0 < j)
  (hS0:0<=Smax) (hθ:0<=f) (hg:0<=g)
  (hrem:∀ i,((ej (A i) (Yh X l0 l1 H i) (Sb i) j R).card:Z)<=2*f*(A i).card)
  (hfar:∀ i,((bx (A i) (Yh X l0 l1 H i) R).card:Z)<=g*(A i).card)
  (d01:(k:Z)*(A 0).card*(A 1).card<=C*tri A)
  (d02:(k:Z)*(A 0).card*(A 2).card<=C*tri A)
  (d12:(k:Z)*(A 1).card*(A 2).card<=C*tri A) :
  (tri A:Z)*(1-6*f*C-3*C*g ^ 2)<=∑ z∈aw (Sb 0) (Sb 1) (Sb 2),
    ((ae (aV (A 0) (Yh X l0 l1 H 0) j z.1) (aV (A 1) (Yh X l0 l1 H 1) j z.2.1)
     (aV (A 2) (Yh X l0 l1 H 2) j z.2.2)).card:Z):= by
 have hP:=hconf.inF.1;have hA:=hconf.sub;obtain ⟨f0,f1,f2⟩:=jE hconf hH hSmax hη hR hτ hS0
 have vy:=iR A (Yh X l0 l1 H) Sb j R
  (jD hconf hH hSmax y7 hητ) f0 f1 f2
 have hk:(0:Z)<=k:=Z6 _;have n:∀ (B:Z1 Pt),(0:Z)<=B.card:=fun B=>Z6 _
 have r0:=bZ hP (hA 0) (hA 1) (hA 2)
  (ej (A 0) (Yh X l0 l1 H 0) (Sb 0) j R) (A 1)
 have r1:=bZ hP (hA 0) (hA 1) (hA 2) (A 0)
  (ej (A 1) (Yh X l0 l1 H 1) (Sb 1) j R)
 have r2:=cN hP (hA 0) (hA 1) (hA 2) (A 0)
  (ej (A 2) (Yh X l0 l1 H 2) (Sb 2) j R)
 have e01:=bZ hP (hA 0) (hA 1) (hA 2)
  (bx (A 0) (Yh X l0 l1 H 0) R) (bx (A 1) (Yh X l0 l1 H 1) R)
 have e02:=cN hP (hA 0) (hA 1) (hA 2)
  (bx (A 0) (Yh X l0 l1 H 0) R) (bx (A 2) (Yh X l0 l1 H 2) R)
 have e12:=ef hP (hA 0) (hA 1) (hA 2)
  (bx (A 1) (Yh X l0 l1 H 1) R) (bx (A 2) (Yh X l0 l1 H 2) R)
 have hθ2:0<=2*f:=by linarith
 have b0:=eS hk (n _) (n _) (hrem 0) (le_of_eq (one_mul _).symm) hθ2 zero_le_one
  (n _) d01
 have b1:=eS hk (n _) (n _) (le_of_eq (one_mul _).symm) (hrem 1) zero_le_one hθ2
  (n _) d01
 have b2:=eS hk (n _) (n _) (le_of_eq (one_mul _).symm) (hrem 2) zero_le_one hθ2
  (n _) d02
 have c01:=eS hk (n _) (n _) (hfar 0) (hfar 1) hg hg (n _) d01;have c02:=eS hk (n _) (n _) (hfar 0) (hfar 2) hg hg (n _) d02;have c12:=eS hk (n _) (n _) (hfar 1) (hfar 2) hg hg (n _) d12;nlinarith
theorem i3 {w y x l0 l1 H f0 f1 c b a Smax:Z} (hH:0 < H)
  (hY:|w*(y-(l0+l1*x))/H-c| < b) (hF:|w*(f0+f1*x)-c|<=2*a*Smax)
  (hτ:b<=1/4) (hηS:2*a*Smax<=1/4) :
  |w*(y-((l0+H*f0)+(l1+H*f1)*x))|<=H/2:= by
 have e:w*(y-((l0+H*f0)+(l1+H*f1)*x)) =
   H*((w*(y-(l0+l1*x))/H-c)-(w*(f0+f1*x)-c)):= by
  field_simp;ring
 rw[e,abs_mul,abs_of_pos hH];have:=abs_sub (w*(y-(l0+l1*x))/H-c) (w*(f0+f1*x)-c)
 have h2:|w*(y-(l0+l1*x))/H-c-(w*(f0+f1*x)-c)|<=1/2:=by linarith
 calc H * |w*(y-(l0+l1*x))/H-c-(w*(f0+f1*x)-c)|<=H*(1/2):=
       Z8 h2 hH.le
   _=H/2:=by ring
theorem ep {A:Fin 3->Z1 Pt} {X r:Fin 3->Z}
  {a δ H l0 l1 b Smax:Z} (hstrip:∀ i,∀ p∈A i,|p.1-X i|<=r i)
  (k5:∀ i j,i≠j->X i≠X j) (hratio:∀ i j,i≠j->r i<=a * |X i-X j|)
  (hη0:0<=a) (hH:0 < H) (hτ:b<=1/4) (hηS:2*a*Smax<=1/4)
  (c:Fin 3->Z) (hc:c 0+c 1+c 2=0) (hS:∀ i,|c i|<=Smax)
  (hbig:∀ i,(1-δ)*(A i).card<=((aV (A i) (Yh X l0 l1 H i) b (c i)).card:Z)) :
  ∃ l0' l1',Wit A X δ (H/2) l0' l1':= by
 obtain ⟨f0,f1,hf⟩:=jl k5 hratio hη0 c hc hS;refine ⟨l0+H*f0,l1+H*f1,fun i=>(hbig i).trans ?_⟩;refine Nat.cast_le.mpr (Z2 ?_);intro p hp;obtain ⟨hpA,hpc⟩:=Z3 hp;refine Z4 ⟨hpA,?_⟩;exact i3 hH hpc (hf i p.1 (hstrip i p hpA)) hτ hηS
theorem ji (A:Z1 Pt) (Y:Pt->Z) (S:Z1 Z) (c R:Z) (hA:0 < A.card)
  (hgap:∀ a∈S,∀ b∈S,a≠b->2*c<=|a-b|) (hSR:∀ a∈S,|a| + c<=R) :
  ∑ a∈S,((aV A Y c a).card:Z)/A.card<=1-((bx A Y R).card:Z)/A.card:= by
 have h:=jh A Y S c R hgap hSR
 have hA':(0:Z) < A.card:=by exact_mod_cast hA
 rw[<-sum_div,div_le_iff₀ hA',sub_mul,div_mul_cancel₀ _ hA'.ne',one_mul];linarith
theorem jn {A:Z1 Pt} {X:Fin 3->Z} {l0 l1 H R δ:Z} {i:Fin 3} (hH:0 < H)
  (hR:1<=R) (hA:0 < A.card)
  (hwit:(1-δ)*A.card<=
   ((A.filter (fun p=>|wt X i*(p.2-(l0+l1*p.1))|<=H)).card:Z)) :
  ((bx A (Yh X l0 l1 H i) R).card:Z)/A.card<=δ:= by
 have hA':(0:Z) < A.card:=by exact_mod_cast hA
 rw[div_le_iff₀ hA'];refine i7 hR ?_
 have:A.filter (fun p=>|Yh X l0 l1 H i p|<=1) =
   A.filter (fun p=>|wt X i*(p.2-(l0+l1*p.1))|<=H):=
  filter_congr (fun p _=>gm hH i p)
 rw[this];exact hwit
theorem cM {k:ℕ} {Λ C δ ξ σ0 κ a:Z} (hΛ:0 < Λ) (hΛk:Λ<=k)
  (hC:C=(2*k/Λ) ^ 3) (hδ:δ=1/(9*C)) (hξ:ξ=δ ^ 2/10000)
  (hσ0:σ0=1-ξ/16) (hκ:κ=ξ/16) (hθ:a=ξ/(24*C)) :
  0 < k/\8<=C/\0 < δ/\δ<=1/72/\0 < ξ/\ξ<=1/\1/2<=σ0/\σ0<=1/\0<=κ/\
   0<=a/\6*a*C=ξ/4/\((k:Z)/(σ0*Λ)) ^ 3<=C/\
   1-ξ/8<=σ0/(1+κ)/\σ0/(1+κ)<=1:= by
 have hk:(0:Z) < k:=lt_of_lt_of_le hΛ hΛk
 have hkn:0 < k:=by exact_mod_cast hk
 have h1:1<=k/Λ:=by rw[le_div_iff₀ hΛ];linarith
 have hC8:8<=C:=by
  rw[hC,mul_div_assoc]
  have:(2:Z)<=2*(k/Λ):=by linarith
  calc (8:Z)=2 ^ 3:=by norm_num
    _<=(2*(k/Λ)) ^ 3:=pow_le_pow_left₀ (by norm_num) this 3
 have hδ0:0 < δ:=by rw[hδ];positivity
 have hδ1:δ<=1/72:=by rw[hδ,div_le_div_iff₀ (by positivity) (by norm_num)];linarith
 have hξ0:0 < ξ:=by rw[hξ];positivity
 have hξ1:ξ<=1:=by rw[hξ];nlinarith
 have hσ1:1/2<=σ0:=by rw[hσ0];linarith
 have hσ2:σ0<=1:=by rw[hσ0];linarith
 have hκ0:0<=κ:=by rw[hκ];positivity
 refine ⟨hkn,hC8,hδ0,hδ1,hξ0,hξ1,hσ1,hσ2,hκ0,?_,?_,?_,?_,?_⟩
 · rw[hθ];positivity
 · rw[hθ];field_simp;ring
 · rw[hC]
   have:(k:Z)/(σ0*Λ)<=2*k/Λ:= by
    rw[div_le_div_iff₀ (by positivity) hΛ]
    nlinarith [mul_nonneg (mul_pos hk hΛ).le (by linarith:(0:Z)<=2*σ0-1)]
   exact pow_le_pow_left₀ (by positivity) this 3
 · rw[le_div_iff₀ (by linarith),hσ0,hκ]
   nlinarith
 · rw[div_le_one (by linarith)];linarith
theorem gI {ι:Type*} (T:Z1 ι) (u:ι->Z) (b:Z) (hu:∀ z,0<=u z)
  (hb:∀ z∈T,u z<=b):∑ z∈T,u z ^ 2<=b*∑ z∈T,u z:= by
 rw[mul_sum];refine sum_le_sum (fun z hz=>?_);have:=hb z hz;have:=hu z;nlinarith
set_option maxHeartbeats 800000 in
theorem eF {k M:ℕ} {c e:Z} {P:Z1 Pt} {A:Fin 3->Z1 Pt}
  {X r:Fin 3->Z}
  (hconf:iy k M c e P A X r) (ha:∀ i,0 < (A i).card)
  {Λ C δ ξ σ0 κ j:Z} (hΛ:0 < Λ) (hΛk:Λ<=k)
  (hC:C=(2*k/Λ) ^ 3) (hδ:δ=1/(9*C)) (hξ:ξ=δ ^ 2/10000)
  (hσ0:σ0=1-ξ/16) (hκ:κ=ξ/16) (hθ:j=ξ/(24*C))
  (hext:(σ0*Λ) ^ 3*(((A 0).card:Z)*(A 1).card*(A 2).card) ^ 2<=(tri A:Z) ^ 3)
  {H l0 l1:Z} (hH:0 < H) (hwit:Wit A X δ H l0 l1)
  (hmin:∀ l0' l1',¬ Wit A X δ (H/2) l0' l1')
  (S:Fin 3->Z1 Z) {l Smax R ϖ:Z} (hτ:0 < l) (hτ4:l<=1/4)
  (hSmax:∀ i,∀ a∈S i,|a|<=Smax) (hSmax0:0<=Smax)
  (hgap:∀ i,∀ a∈S i,∀ b∈S i,a≠b->2*l<=|a-b|)
  (y7:∀ a∈S 0,∀ b∈S 1,∀ d∈S 2,a+b+d≠0->4*l<=|a+b+d|)
  (hR:6*(Smax+l)<=R) (hR1:1<=R)
  (hη0:0<=e) (hη8:e<=1/8) (hητ:6*e*(Smax+l)<=l)
  (hηS:2*e*Smax<=1/4)
  (hrem:∀ i,(((A i).filter (fun p=>|Yh X l0 l1 H i p|<=R/\
    ∀ a∈S i,l<=|Yh X l0 l1 H i p-a|)).card:Z)<=j*(A i).card)
  (hϖ:0<=ϖ) (hϖS:∀ i,ϖ*(S i).card<=j)
  (kk:∀ B:Fin 3->Z1 Pt,(∀ i,B i⊆A i)->(∀ i,ϖ*(A i).card<=(B i).card)->
   (tri B:Z) ^ 3<=(Λ*(1+κ)) ^ 3*(((B 0).card:Z)*(B 1).card*(B 2).card) ^ 2) :
  False:= by
 obtain ⟨hk,hC8,hδ0,hδ1,hξ0,hξ1,hσ1,hσ2,hκ0,hθ0,hθC,hLC,hσ'1,hσ'2⟩:=
  cM hΛ hΛk hC hδ hξ hσ0 hκ hθ
 have hP:=hconf.inF.1;have hA:=hconf.sub
 have hσpos:(0:Z) < σ0:=by linarith
 have hσΛ:0 < σ0*Λ:=mul_pos hσpos hΛ;obtain ⟨he,d01,d02,d12⟩:=i0 hP hA ha hσΛ hk hLC hext
 have hai:∀ i,(0:Z) < (A i).card:=fun i=>by exact_mod_cast ha i
 obtain ⟨Sb,hSb⟩:∃ Sb:Fin 3->Z1 Z,Sb=fun i=>(S i).filter
   (fun x=>ϖ*(A i).card<=((aV (A i) (Yh X l0 l1 H i) l x).card:Z)):=⟨_,rfl⟩
 have hSbS:∀ i,Sb i⊆S i:=fun i=>by rw[hSb];exact filter_subset _ _
 have hSbbig:∀ i,∀ x∈Sb i,
   ϖ*(A i).card<=((aV (A i) (Yh X l0 l1 H i) l x).card:Z):=
  fun i x hx=>by rw[hSb] at hx;exact(Z3 hx).2
 obtain ⟨f,hf⟩:∃ f:Fin 3->Z,
   f=fun i=>((bx (A i) (Yh X l0 l1 H i) R).card:Z)/(A i).card:=⟨_,rfl⟩
 have hfδ:∀ i,f i<=δ:=fun i=>by rw[hf];exact jn hH hR1 (ha i) (hwit i)
 have hf0:∀ i,0<=f i:=fun i=>by rw[hf];positivity
 obtain ⟨g,hg⟩:∃ g:Z,g=max (f 0) (max (f 1) (f 2)):=⟨_,rfl⟩;have hg0:0<=g:=hg ▸ le_max_of_le_left (hf0 0);have hgδ:g<=δ:=hg ▸ max_le (hfδ 0) (max_le (hfδ 1) (hfδ 2))
 have hfg:∀ i,f i<=g:=by
  intro i;fin_cases i
  · exact hg ▸ le_max_left _ _
  · exact hg ▸ (le_max_left _ _).trans (le_max_right _ _)
  · exact hg ▸ (le_max_right _ _).trans (le_max_right _ _)
 have hfar:∀ i,((bx (A i) (Yh X l0 l1 H i) R).card:Z)<=g*(A i).card:=by
  intro i;have:=hfg i;rw[hf] at this;simp only at this
  rwa[div_le_iff₀ (hai i)] at this
 have hremb:∀ i,
   ((ej (A i) (Yh X l0 l1 H i) (Sb i) l R).card:Z)<=2*j*(A i).card:= by
  intro i;rw[hSb];exact iW (A i) (Yh X l0 l1 H i) (S i) l R ϖ j (hrem i) hϖ (hϖS i)
 have hSmaxb:∀ i,∀ a∈Sb i,|a|<=Smax:=fun i a ha=>hSmax i a (hSbS i ha)
 have hsepb:∀ a∈Sb 0,∀ b∈Sb 1,∀ d∈Sb 2,a+b+d≠0->4*l<=|a+b+d|:=
  fun a ha b hb d hd=>y7 a (hSbS 0 ha) b (hSbS 1 hb) d (hSbS 2 hd)
 have x3:=c9 hconf hH.ne' Sb hSmaxb hsepb hητ hη8 hR hτ hSmax0 hθ0
  hg0 hremb hfar d01 d02 d12
 rw[hθC] at x3
 have hs:∀ i,∑ a∈Sb i,((aV (A i) (Yh X l0 l1 H i) l a).card:Z)/(A i).card<=
   1-f i:= by
  intro i;rw[hf]
  exact ji (A i) (Yh X l0 l1 H i) (Sb i) l R (ha i)
   (fun a ha b hb vz=>hgap i a (hSbS i ha) b (hSbS i hb) vz)
   (fun a ha=>by have:=hSmaxb i a ha;linarith)
 obtain ⟨u,hu⟩:∃ u:Z×Z×Z->Z,u=fun z=>σ0/(1+κ)*
   ((ae (aV (A 0) (Yh X l0 l1 H 0) l z.1) (aV (A 1) (Yh X l0 l1 H 1) l z.2.1)
    (aV (A 2) (Yh X l0 l1 H 2) l z.2.2)).card:Z)/tri A:=⟨_,rfl⟩
 have hu0:∀ z,0<=u z:=fun z=>by
  rw[hu]
  have:0<=σ0/(1+κ):= by
   have:(0:Z) < σ0:=by linarith
   positivity
  positivity
 have hcube:∀ z∈aw (Sb 0) (Sb 1) (Sb 2),u z ^ 3<=
   (((aV (A 0) (Yh X l0 l1 H 0) l z.1).card:Z)/(A 0).card *
    (((aV (A 1) (Yh X l0 l1 H 1) l z.2.1).card:Z)/(A 1).card)*
    (((aV (A 2) (Yh X l0 l1 H 2) l z.2.2).card:Z)/(A 2).card)) ^ 2:= by
  intro z hz;obtain ⟨⟨hz0,ko,wk⟩,-⟩:=aR.mp hz
  have hB:=kk ![aV (A 0) (Yh X l0 l1 H 0) l z.1,aV (A 1) (Yh X l0 l1 H 1) l z.2.1,
   aV (A 2) (Yh X l0 l1 H 2) l z.2.2] (fun i=>by
    fin_cases i <;> exact eN _ _ _ _) (fun i=>by
    fin_cases i
    · exact hSbbig 0 _ hz0
    · exact hSbbig 1 _ ko
    · exact hSbbig 2 _ wk)
  rw[hu]
  exact jC (by linarith) hκ0 he (Z6 _)
   (Z6 _) (Z6 _) (hai 0) (hai 1) (hai 2) hB hext
 have conc:=iL (Sb 0) (Sb 1) (Sb 2)
  (fun a=>((aV (A 0) (Yh X l0 l1 H 0) l a).card:Z)/(A 0).card)
  (fun a=>((aV (A 1) (Yh X l0 l1 H 1) l a).card:Z)/(A 1).card)
  (fun a=>((aV (A 2) (Yh X l0 l1 H 2) l a).card:Z)/(A 2).card)
  (fun _=>div_nonneg (Z6 _) (Z6 _))
  (fun _=>div_nonneg (Z6 _) (Z6 _))
  (fun _=>div_nonneg (Z6 _) (Z6 _))
  (f 0) (f 1) (f 2) (hf0 0) (hf0 1) (hf0 2) (hs 0) (hs 1) (hs 2) u hu0 hcube
 obtain ⟨c0,c1,c2,c3⟩:=conc
 set m:=∑ z∈aw (Sb 0) (Sb 1) (Sb 2),u z with hm
 have n1:σ0/(1+κ)*(1-ξ/4-3*C*g ^ 2)<=m:=by
  have e1:m=σ0/(1+κ)*(∑ z∈aw (Sb 0) (Sb 1) (Sb 2),
    ((ae (aV (A 0) (Yh X l0 l1 H 0) l z.1) (aV (A 1) (Yh X l0 l1 H 1) l z.2.1)
     (aV (A 2) (Yh X l0 l1 H 2) l z.2.2)).card:Z))/tri A:= by
   rw[hm,hu,mul_sum,sum_div]
  rw[e1,le_div_iff₀ he]
  have hσ'0:0<=σ0/(1+κ):=by
   have:(0:Z) < σ0:=by linarith
   positivity
  have:=Z8 x3 hσ'0;linarith
 have n2:m<=1-2/3*g:=by
  have:g<=3/2*(1-m):= by
   rw[hg];refine max_le ?_ (max_le ?_ ?_) <;> linarith
  linarith
 by_cases hex:∃ z∈aw (Sb 0) (Sb 1) (Sb 2),1-δ/2 < u z
 · obtain ⟨z,hz,hzu⟩:=hex
   obtain ⟨⟨hz0,ko,wk⟩,hzs⟩:=aR.mp hz
   have mx:∀ i (a:Z),((aV (A i) (Yh X l0 l1 H i) l a).card:Z)/(A i).card<=1:=
    fun i a=>by
     rw[div_le_one (hai i)];exact_mod_cast Z2 (eN _ _ _ _)
   obtain ⟨b0,b1,b2⟩:=jz hzu hδ0 (by linarith)
    (div_nonneg (Z6 _) (Z6 _))
    (div_nonneg (Z6 _) (Z6 _))
    (div_nonneg (Z6 _) (Z6 _))
    (mx 0 z.1) (mx 1 z.2.1) (mx 2 z.2.2) (hcube z hz)
   have hbig:∀ i,(1-δ)*(A i).card<=
     ((aV (A i) (Yh X l0 l1 H i) l (![z.1,z.2.1,z.2.2] i)).card:Z):= by
    intro i
    fin_cases i
    · have:=(lt_div_iff₀ (hai 0)).mp b0;exact this.le
    · have:=(lt_div_iff₀ (hai 1)).mp b1;exact this.le
    · have:=(lt_div_iff₀ (hai 2)).mp b2;exact this.le
   obtain ⟨l0',l1',hw⟩:=ep hconf.strip hconf.ne hconf.ratio hη0 hH hτ4
    hηS ![z.1,z.2.1,z.2.2] hzs (fun i=>by
     fin_cases i
     · exact hSmaxb 0 _ hz0
     · exact hSmaxb 1 _ ko
     · exact hSmaxb 2 _ wk) hbig
   exact hmin l0' l1' hw
 · push Not at hex
   exact cI hC8 hδ hξ hσ'1 hσ'2 hg0 hgδ n1 n2 c3
    (gI _ u _ hu0 hex)
end ThreeStrips
end BLBC
end
section
open Set Filter Topology MeasureTheory
namespace BLBC
open scoped Classical
namespace ThreeStrips
theorem eX {Q:ℕ->Z1 Pt} (hQ:∀ n,(Q n).Nonempty)
  {μ:PM Pt} (hμ:Tendsto (fun n=>ac id (Q n) (hQ n)) atTop (𝓝 μ))
  {F:Set Pt} (hF:IsClosed F) {c:Z}
  (hcount:∀ n,c*(Q n).card<=aa id (Q n) F) :
  c<=((μ:Measure Pt) F).toReal:= by
 by_contra h
 push Not at h;obtain ⟨n,hn⟩:=(af hμ hF h).exists;linarith [hcount n]
theorem f4 {Q A:ℕ->Z1 Pt} (hQ:∀ n,(Q n).Nonempty)
  (hA:∀ n,(A n).Nonempty) {μ:PM Pt}
  (hμ:Tendsto (fun n=>ac id (Q n) (hQ n)) atTop (𝓝 μ))
  (f:ℕ->Pt->Pt) (ms:∀ n,Injective (f n))
  {α:PM EReal}
  (hα:Tendsto (fun n=>ac (fun p=>((f n p).2:EReal)) (A n) (hA n)) atTop
   (𝓝 α))
  {c:Z} (hc:0 < c) (kh:∀ n,c*(Q n).card<=(A n).card)
  (ε:ℕ->Z) (hε:Tendsto ε atTop (𝓝 0)) (hAx:∀ n,∀ p∈A n,|(f n p).1|<=ε n)
  {R:Z} (y8:∀ n,∀ p∈A n,|(f n p).2|<=R->f n p∈Q n)
  {K:Set Z} (hK:IsCompact K) (hKR:K⊆Icc (-(R-1)) (R-1)) :
  ENNReal.ofReal c*(α:Measure EReal) ((↑) '' K)<=
   (μ:Measure Pt) ({(0:Z)}×ˢ K):= by
 have key:∀ b:Z,0 < b->b<=1->
   ENNReal.ofReal c*(α:Measure EReal) ((↑) '' K)<=
    (μ:Measure Pt) (cthickening b ({(0:Z)}×ˢ K)):= by
  intro b hρ hρ1
  by_contra mu
  push Not at mu
  have hGo:IsOpen (((↑):Z->EReal) '' thickening b K):=
   EReal.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_thickening
  have hKG:(α:Measure EReal) ((↑) '' K)<=
    (α:Measure EReal) (((↑):Z->EReal) '' thickening b K):=
   Zb (image_mono (Metric.self_subset_thickening hρ K))
  have hFc:IsClosed (cthickening b ({(0:Z)}×ˢ K)):=Metric.isClosed_cthickening
  obtain ⟨m,hm⟩:∃ m:Z,
    m=((μ:Measure Pt) (cthickening b ({(0:Z)}×ˢ K))).toReal:=⟨_,rfl⟩
  obtain ⟨a,ha⟩:∃ a:Z,
    a=((α:Measure EReal) (((↑):Z->EReal) '' thickening b K)).toReal:=
   ⟨_,rfl⟩
  have q2:m < c*a:=by
   have h1:(μ:Measure Pt) (cthickening b ({(0:Z)}×ˢ K)) <
     ENNReal.ofReal c*(α:Measure EReal) (((↑):Z->EReal) '' thickening b K):=
    lt_of_lt_of_le mu (mul_le_mul_right hKG _)
   have h2:=(toReal_lt_toReal (Z7 _ _)
    (ENNReal.mul_ne_top ofReal_ne_top (Z7 _ _))).mpr h1
   rwa[ENNReal.toReal_mul,toReal_ofReal hc.le,<-hm,<-ha] at h2
  have hm0:0<=m:=by rw[hm];exact toReal_nonneg
  have z7:m/c < a:=by rw[div_lt_iff₀ hc];linarith
  obtain ⟨r,hr⟩:∃ r:Z,r=(m/c+a)/2:=⟨_,rfl⟩
  have mt:0<=r:=by
   have:0<=m/c:=div_nonneg hm0 hc.le;rw[hr];linarith
  have wu:r < a:=by rw[hr];linarith
  have v2:m < c*r:=by
   have:c*r=(m+c*a)/2:=by rw[hr];field_simp
   rw[this];linarith
  have e1:=ad hα hGo (ha ▸ wu);have e2:=af hμ hFc (hm ▸ v2);have e3:∀ᶠ n in atTop,ε n < b:=hε.eventually_lt_const hρ;obtain ⟨n,h1,h2,h3⟩:=(e1.and (e2.and e3)).exists
  have hcount:aa (fun p=>((f n p).2:EReal)) (A n)
    (((↑):Z->EReal) '' thickening b K)<=
    aa id (Q n) (cthickening b ({(0:Z)}×ˢ K)):= by
   unfold aa;refine card_le_card_of_injOn (f n) (fun p hp=>?_) ((ms n).injOn);have hp':=Z3 hp;obtain ⟨hpA,hpG⟩:=hp';obtain ⟨v,hv,hve⟩:=hpG;have x8:v=(f n p).2:=coe_injective hve;rw[x8] at hv;obtain ⟨w,hwK,hdist⟩:=mem_thickening_iff.mp hv;rw[Real.dist_eq] at hdist;have hw:=hKR hwK;refine Z4 ⟨y8 n p hpA ?_,?_⟩
   · have:=abs_sub_abs_le_abs_sub (f n p).2 w
     have:|w|<=R-1:=abs_le.mpr ⟨hw.1,hw.2⟩;linarith
   · refine Metric.mem_cthickening_of_dist_le _ ((0:Z),w) _ _ ⟨rfl,hwK⟩ ?_
     rw[Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero];exact max_le ((hAx n p hpA).trans h3.le) hdist.le
  have q7:=kh n
  have hcount':(aa (fun p=>((f n p).2:EReal)) (A n)
    (((↑):Z->EReal) '' thickening b K):Z)<=
    aa id (Q n) (cthickening b ({(0:Z)}×ˢ K)):=by exact_mod_cast hcount
  have:r*(c*(Q n).card)<=r*(A n).card:=Z8 q7 mt;nlinarith
 have hs:IsClosed ({(0:Z)}×ˢ K):=isClosed_singleton.prod hK.isClosed
 have ht:=tendsto_measure_cthickening_of_isClosed (μ:=(μ:Measure Pt))
  ⟨1,one_pos,Z7 _ _⟩ hs
 have mw:=ht.mono_left (nhdsWithin_le_nhds (s:=Ioi 0));refine ge_of_tendsto mw ?_
 filter_upwards [Ioc_mem_nhdsGT one_pos] with b hρ
 exact key b hρ.1 hρ.2
theorem cK {β:Type*} [MeasurableSpace β] [MeasurableSingletonClass β]
  (a:Measure β) [IsFiniteMeasure a]:{z:β | a {z}≠0}.Countable:= by
 have hc:=Measure.countable_meas_pos_of_disjoint_iUnion (μ:=a)
  (As:=fun z:β=>({z}:Set β)) (fun z=>Zd z)
  (fun x y kq=>disjoint_singleton.mpr kq)
 refine hc.mono (fun z hz=>?_);exact pos_iff_ne_zero.mpr hz
theorem fy {α:Measure EReal} [IsFiniteMeasure α] {μ:Measure Pt}
  [IsFiniteMeasure μ] {c R:Z} (hc:0 < c)
  (q4:∀ K:Set Z,IsCompact K->K⊆Icc (-(R-1)) (R-1)->
   ENNReal.ofReal c*α ((↑) '' K)<=μ ({(0:Z)}×ˢ K))
  (hna:o α ((↑) '' Ioo (-(R-1)) (R-1))≠0) :
  o μ {z:Pt | z.1=0}≠0:= by
 have hNc:({v:Z | α {(v:EReal)}=0})ᶜ.Countable:=by
  refine((cK α).preimage coe_injective).mono (fun v hv=>?_)
  simpa using hv
 have hNm:MeasurableSet {v:Z | α {(v:EReal)}=0}:=by
  have:=hNc.measurableSet.compl
  rwa[compl_compl] at this
 have hDc:{v:Z | μ {((0:Z),v)}≠0}.Countable:=by
  have ms:Injective (fun v:Z=>((0:Z),v)):=fun x y h=>(Prod.mk.inj h).2;exact(cK μ).preimage ms
 set I:Set Z:=Ioo (-(R-1)) (R-1) with hI
 set N:Set Z:={v:Z | α {(v:EReal)}=0} with hN
 set D:Set Z:={v:Z | μ {((0:Z),v)}≠0} with hD
 set B:Set Z:=(I∩N) \ D with hB
 have hBm:MeasurableSet B:=(measurableSet_Ioo.inter hNm).diff hDc.measurableSet
 have h1:o α ((↑) '' I)=α ((↑) '' (I∩N)):=by
  unfold o
  rw[Measure.restrict_apply (measurableEmbedding_coe.measurableSet_image'
   measurableSet_Ioo)]
  congr 1;ext z;constructor
  · rintro ⟨⟨v,hv,rfl⟩,hz⟩
    exact ⟨v,⟨hv,hz⟩,rfl⟩
  · rintro ⟨v,⟨hv,hz⟩,rfl⟩
    exact ⟨⟨v,hv,rfl⟩,hz⟩
 have h2:α ((↑) '' (I∩N))<=α ((↑) '' B):=by
  have kk:((↑) '' (I∩N):Set EReal)⊆
    (↑) '' B∪⋃ v∈N∩D,({(v:EReal)}:Set EReal):= by
   rintro _ ⟨v,hv,rfl⟩
   by_cases hvD:v∈D
   · exact Or.inr (mem_biUnion ⟨hv.2,hvD⟩ rfl)
   · exact Or.inl ⟨v,⟨hv,hvD⟩,rfl⟩
  have vx:α (⋃ v∈N∩D,({(v:EReal)}:Set EReal))=0:=
   (measure_biUnion_null_iff (hDc.mono inter_subset_right)).mpr (fun v hv=>hv.1)
  calc α ((↑) '' (I∩N))<=α ((↑) '' B∪⋃ v∈N∩D,({(v:EReal)}:Set EReal)):=
        Zb kk
    _<=α ((↑) '' B)+α (⋃ v∈N∩D,({(v:EReal)}:Set EReal)):=measure_union_le _ _
    _=α ((↑) '' B):=by rw[vx,add_zero]
 have hBpos:0 < α ((↑) '' B):=by
  rw[h1] at hna;exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hna) h2
 obtain ⟨F,hFB,hFc,hF0⟩:=(measurableEmbedding_coe.measurableSet_image' hBm)
  |>.exists_lt_isClosed_of_ne_top (Z7 _ _) hBpos
 set K:Set Z:=((↑):Z->EReal) ⁻¹' F with hK
 have hKF:((↑) '' K:Set EReal)=F:=
  image_preimage_eq_of_subset (hFB.trans (image_subset_range _ _))
 have hKB:K⊆B:=fun v hv=>by
  obtain ⟨w,hw,hwv⟩:=hFB hv
  rwa[coe_injective hwv] at hw
 have hKc:IsCompact K:=
  isCompact_of_isClosed_isBounded (hFc.preimage continuous_coe_real_ereal)
   ((Metric.isBounded_Ioo _ _).subset (fun v hv=>(hKB hv).1.1))
 have hKR:K⊆Icc (-(R-1)) (R-1):=fun v hv=>Ioo_subset_Icc_self (hKB hv).1.1;have h3:=q4 K hKc hKR;rw[hKF] at h3
 have mv:0 < μ ({(0:Z)}×ˢ K):=
  lt_of_lt_of_le (ENNReal.mul_pos (ofReal_pos.mpr hc).ne' hF0.ne') h3
 intro h0
 have mx:μ ({(0:Z)}×ˢ K)<=o μ {z:Pt | z.1=0}:=by
  unfold o;rw[Measure.restrict_apply (measurableSet_eq_fun measurable_fst measurable_const)];refine Zb ?_
  rintro ⟨x,v⟩ ⟨hx,hv⟩
  simp only[mem_singleton_iff] at hx;subst hx;refine ⟨rfl,?_⟩;have:=(hKB hv).2
  simpa[hD] using this
 rw[h0] at mx;exact absurd (lt_of_lt_of_le mv mx) (lt_irrefl _)
theorem fD:IsLine {z:Pt | z.1=0}:=
 ⟨1,0,0,by simp,by ext z;simp⟩
theorem dz {k M:ℕ} (hk:4<=k) (hM:1<=M) (P:ℕ->Z1 Pt)
  (hP:∀ n,InF k M (P n)) (kh:Tendsto (fun n=>(P n).card) atTop atTop)
  (T:ℕ->Pt ≃ᵃ[Z] Pt) (A G:ℕ->Z1 Pt) (hAP:∀ n,A n⊆P n)
  (hGP:∀ n,G n⊆P n) {c:Z} (hc:0 < c) (hAc:∀ n,c*(P n).card<=(A n).card)
  (hGc:∀ n,c*(P n).card<=(G n).card) (hA:∀ n,(A n).Nonempty)
  (ε:ℕ->Z) (hε:Tendsto ε atTop (𝓝 0)) (hε1:∀ n,ε n<=1)
  (hAx:∀ n,∀ p∈A n,|(T n p).1|<=ε n)
  (hGx:∀ n,∀ p∈G n,|(T n p).1-1|<=1/2/\|(T n p).2|<=2)
  {α:PM EReal}
  (w6:Tendsto (fun n=>ac (fun p=>((T n p).2:EReal)) (A n) (hA n)) atTop
   (𝓝 α))
  (R:Z) (hR:2<=R) :
  o (α:Measure EReal) ((↑) '' Ioo (-(R-1)) (R-1))=0:= by
 by_contra hna
 obtain ⟨box,hbox⟩:∃ box:Set Pt,box=Icc (-1:Z) 2×ˢ Icc (-R) R:=⟨_,rfl⟩
 obtain ⟨W,hW⟩:∃ W:ℕ->Z1 Pt,W=fun n=>(P n).filter (fun p=>T n p∈box):=
  ⟨_,rfl⟩
 obtain ⟨Q,hQ⟩:∃ Q:ℕ->Z1 Pt,Q=fun n=>(W n).image (T n):=⟨_,rfl⟩
 have hmemW:∀ n p,p∈W n↔p∈P n/\T n p∈box:=fun n p=>by rw[hW];exact mem_filter
 have hWisl:∀ n,IsIsland (P n) (W n):=by
  intro n;refine ⟨fun p hp=>((hmemW n p).mp hp).1,T n ⁻¹' box,?_,?_⟩
  · rw[hbox]
    exact((convex_Icc _ _).prod (convex_Icc _ _)).affine_preimage (T n).toAffineMap
  · ext p
    simp only[Finset.mem_coe,mem_inter_iff,mem_preimage];exact hmemW n p
 have hQinF:∀ n,InF k M (Q n):=fun n=>by rw[hQ];exact aB (T n) ((hP n).island (hWisl n))
 have hQcard:∀ n,(Q n).card=(W n).card:=fun n=>by rw[hQ];exact Finset.card_image_of_injective _ (T n).injective
 have hGW:∀ n,G n⊆W n:=by
  intro n p hp;refine(hmemW n p).mpr ⟨hGP n hp,?_⟩;obtain ⟨h1,h2⟩:=hGx n p hp;rw[hbox];rw[abs_le] at h1 h2
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
 have hWP:∀ n,(W n).card<=(P n).card:=fun n=>
  Z2 (fun p hp=>((hmemW n p).mp hp).1)
 have hGQ:∀ n,c*(P n).card<=(Q n).card:=fun n=>by
  rw[hQcard]
  exact(hGc n).trans (by exact_mod_cast Z2 (hGW n))
 have hQP:∀ n,((Q n).card:Z)<=(P n).card:=fun n=>by rw[hQcard];exact_mod_cast hWP n
 have hQne:∀ n,(Q n).Nonempty:=by
  intro n
  have h1:(1:Z)<=(P n).card:=by
   have:=Z2 (hAP n);have h2:=(hA n).card_pos;exact_mod_cast le_trans h2 this
  have:0 < ((Q n).card:Z):=lt_of_lt_of_le (by nlinarith) (hGQ n)
  exact Finset.card_pos.mp (by exact_mod_cast this)
 have hQtend:Tendsto (fun n=>(Q n).card) atTop atTop:=by
  refine tendsto_atTop.mpr (fun b=>?_)
  filter_upwards [kh.eventually_ge_atTop ⌈(b:Z)/c⌉₊] with n hn
  have h1:(b:Z)/c<=(P n).card:=(Nat.ceil_le.mp hn)
  have h2:(b:Z)<=c*(P n).card:=by rw[div_le_iff₀ hc] at h1;linarith
  exact_mod_cast h2.trans (hGQ n)
 have xt:∀ n,∀ z∈Q n,z∈bp R:=by
  intro n z hz;rw[hQ] at hz;obtain ⟨p,hp,rfl⟩:=Z5 hz;have:=((hmemW n p).mp hp).2;rw[hbox] at this;obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩:=this
  exact ⟨⟨by linarith,by linarith⟩,⟨h3,h4⟩⟩
 obtain ⟨φ,μ,hφ,hμ⟩:=ah (fun _=>id) Q hQne
  (K:=bp R) (isCompact_Icc.prod isCompact_Icc) (fun n z hz=>xt n z hz)
 let S:FSeq k M:=
  {P:=fun n=>Q (φ n)
   inF:=fun n=>hQinF (φ n)
   nonempty:=fun n=>hQne (φ n)
   card_tendsto:=hQtend.comp hφ.tendsto_atTop}
 have q4:∀ K:Set Z,IsCompact K->K⊆Icc (-(R-1)) (R-1)->
   ENNReal.ofReal c*(α:Measure EReal) ((↑) '' K)<=
    (μ:Measure Pt) ({(0:Z)}×ˢ K):= by
  intro K hK hKR
  refine f4 (Q:=fun n=>Q (φ n)) (A:=fun n=>A (φ n))
   (fun n=>hQne (φ n)) (fun n=>hA (φ n)) hμ (fun n=>T (φ n))
   (fun n=>(T (φ n)).injective) (w6.comp hφ.tendsto_atTop) hc
   (fun n=>?_) (fun n=>ε (φ n)) (hε.comp hφ.tendsto_atTop)
   (fun n p hp=>hAx (φ n) p hp) (R:=R) (fun n p hp hpR=>?_) hK hKR
  · exact(Z8 (hQP (φ n)) hc.le).trans (hAc (φ n))
  · rw[hQ]
    refine mem_image_of_mem _ ((hmemW (φ n) p).mpr ⟨hAP (φ n) hp,?_⟩);rw[hbox];have h1:=(hAx (φ n) p hp).trans (hε1 (φ n));rw[abs_le] at h1 hpR
    exact ⟨⟨by linarith,by linarith⟩,⟨hpR.1,hpR.2⟩⟩
 have mv:=fy hc q4 hna
 have vx:=bi hk hM S R (fun n z hz=>xt (φ n) z hz) hμ
  fD mv
 have hF1:IsClosed {z:Pt | |z.1-1|<=1/2}:=
  isClosed_le (continuous_abs.comp (continuous_fst.sub Ze)) Ze
 have hcount:∀ n,c*(Q (φ n)).card<=aa id (Q (φ n)) {z:Pt | |z.1-1|<=1/2}:=by
  intro n;refine le_trans (Z8 (hQP (φ n)) hc.le) ((hGc (φ n)).trans ?_);unfold aa
  refine Nat.cast_le.mpr (card_le_card_of_injOn (T (φ n)) (fun p hp=>?_)
   ((T (φ n)).injective.injOn))
  refine Z4 ⟨?_,(hGx (φ n) p hp).1⟩;rw[hQ];exact mem_image_of_mem _ (hGW (φ n) hp)
 have hge:=eX (fun n=>hQne (φ n)) hμ hF1 hcount
 have kk:{z:Pt | |z.1-1|<=1/2}⊆{z:Pt | z.1=0}ᶜ:=by
  intro z hz h0;simp only[Zc] at hz h0;rw[h0,abs_le] at hz;linarith [hz.2]
 have:=Za kk vx;rw[this,toReal_zero] at hge;linarith
theorem eE {k M:ℕ} (hk:4<=k) (hM:1<=M) (P:ℕ->Z1 Pt)
  (hP:∀ n,InF k M (P n)) (kh:Tendsto (fun n=>(P n).card) atTop atTop)
  (T:ℕ->Pt ≃ᵃ[Z] Pt) (A G:ℕ->Z1 Pt) (hAP:∀ n,A n⊆P n)
  (hGP:∀ n,G n⊆P n) {c:Z} (hc:0 < c) (hAc:∀ n,c*(P n).card<=(A n).card)
  (hGc:∀ n,c*(P n).card<=(G n).card) (hA:∀ n,(A n).Nonempty)
  (ε:ℕ->Z) (hε:Tendsto ε atTop (𝓝 0)) (hε1:∀ n,ε n<=1)
  (hAx:∀ n,∀ p∈A n,|(T n p).1|<=ε n)
  (hGx:∀ n,∀ p∈G n,|(T n p).1-1|<=1/2/\|(T n p).2|<=2)
  {α:PM EReal}
  (w6:Tendsto (fun n=>ac (fun p=>((T n p).2:EReal)) (A n) (hA n)) atTop
   (𝓝 α)) :
  o (α:Measure EReal) (range ((↑):Z->EReal))=0:= by
 have kk:range ((↑):Z->EReal)⊆
   ⋃ n:ℕ,((↑):Z->EReal) '' Ioo (-((n:Z)+2-1)) ((n:Z)+2-1):= by
  rintro _ ⟨v,rfl⟩
  obtain ⟨n,hn⟩:=exists_nat_gt |v|
  refine mem_iUnion.mpr ⟨n,v,?_,rfl⟩;rw[abs_lt] at hn
  exact ⟨by linarith [hn.1],by linarith [hn.2]⟩
 refine Za kk (measure_iUnion_null (fun n=>?_))
 exact dz hk hM P hP kh T A G hAP hGP hc hAc hGc hA ε hε hε1 hAx hGx w6
  ((n:Z)+2) (by linarith [(Z6 n:(0:Z)<=n)])
theorem fb (α:Measure EReal) [IsFiniteMeasure α]
  (h:o α (range ((↑):Z->EReal))=0) {a:Z} (hθ:0 < a) :
  ∃ S:Z1 Z,(α (range ((↑):Z->EReal) \ (↑) '' (S:Set Z))).toReal < a:= by
 have hrm:MeasurableSet (range ((↑):Z->EReal)):=
  measurableEmbedding_coe.measurableSet_range
 have h':α (range ((↑):Z->EReal)∩{z | α {z}=0})=0:=by
  have:=h;unfold o at this
  rwa[Measure.restrict_apply hrm] at this
 set At:Set Z:={v:Z | α {(v:EReal)}≠0} with hAt
 have hAtc:At.Countable:=(cK α).preimage coe_injective;rcases At.eq_empty_or_nonempty with hemp | k5
 · refine ⟨∅,?_⟩
   have:range ((↑):Z->EReal) \ (↑) '' ((∅:Z1 Z):Set Z)⊆
     range ((↑):Z->EReal)∩{z | α {z}=0}:= by
    rintro _ ⟨⟨v,rfl⟩,-⟩
    refine ⟨⟨v,rfl⟩,?_⟩
    by_contra hv
    have:v∈At:=hv;rw[hemp] at this;exact this
   rw[Za this h',toReal_zero];exact hθ
 obtain ⟨e,he⟩:=hAtc.exists_eq_range k5
 set s:ℕ->Set EReal:=fun n=>
  range ((↑):Z->EReal) \ (↑) '' ((Finset.image e (Finset.range n):Z1 Z):Set Z)
  with hs
 have hsm:∀ n,MeasurableSet (s n):=fun n=>
  hrm.diff ((Finset.finite_toSet _).image _).measurableSet
 have hanti:Antitone s:=by
  intro m n hmn z hz;refine ⟨hz.1,fun x1=>hz.2 ?_⟩;obtain ⟨v,hv,rfl⟩:=x1;refine ⟨v,?_,rfl⟩;simp only[coe_image,coe_range,mem_image,mem_Iio] at hv ⊢;obtain ⟨i,hi,rfl⟩:=hv;exact ⟨i,lt_of_lt_of_le hi hmn,rfl⟩
 have hinter:⋂ n,s n⊆range ((↑):Z->EReal)∩{z | α {z}=0}:=by
  intro z hz;have hz0:=mem_iInter.mp hz 0;obtain ⟨v,rfl⟩:=hz0.1;refine ⟨⟨v,rfl⟩,?_⟩
  by_contra hv
  have hvA:v∈At:=hv;rw[he] at hvA;obtain ⟨i,rfl⟩:=hvA;have:=(mem_iInter.mp hz (i+1)).2
  apply this
  refine ⟨e i,?_,rfl⟩;simp only[coe_image,coe_range,mem_image,mem_Iio];exact ⟨i,Nat.lt_succ_self i,rfl⟩
 have w6:=tendsto_measure_iInter_atTop (μ:=α) (fun n=>(hsm n).nullMeasurableSet)
  hanti ⟨0,Z7 _ _⟩
 rw[Za hinter h'] at w6;have wc:=(ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp w6;rw[toReal_zero] at wc;obtain ⟨n,hn⟩:=(wc.eventually_lt_const hθ).exists;exact ⟨Finset.image e (Finset.range n),hn⟩
end ThreeStrips
end BLBC
end
section
open Set Filter Topology MeasureTheory
namespace BLBC
open scoped Classical
namespace ThreeStrips
def bf (k M:ℕ) (lam:Z):Prop:=
 ∀ c:Z,0 < c->∀ ε:Z,0 < ε->∃ η:Z,0 < η/\∃ N:ℕ,
  ∀ (P:Z1 Pt) (A:Fin 3->Z1 Pt) (X r:Fin 3->Z),
   iy k M c η P A X r->N<=P.card->
   (tri A:Z) ^ 3<=(lam+ε) ^ 3*(((A 0).card:Z)*(A 1).card*(A 2).card) ^ 2
theorem dS (k M:ℕ):bf k M k:=by
 intro c _ ε hε;refine ⟨1,one_pos,0,fun P A X r hconf _=>?_⟩;refine(je hconf.inF.1 hconf.sub).trans ?_;have hk:(0:Z)<=k:=Z6 _;gcongr;linarith
noncomputable def Lam (k M:ℕ):Z:=sInf {lam:Z | 0<=lam/\bf k M lam}
theorem jH (k M:ℕ):0<=Lam k M:=
 le_csInf ⟨k,Z6 _,dS k M⟩
  (fun x (hx:x∈{lam:Z | 0<=lam/\bf k M lam})=>hx.1)
theorem jI (k M:ℕ):BddBelow {lam:Z | 0<=lam/\bf k M lam}:=
 ⟨0,fun x (hx:x∈{lam:Z | 0<=lam/\bf k M lam})=>hx.1⟩
theorem j4 (k M:ℕ):Lam k M<=k:=
 csInf_le (jI k M) ⟨Z6 _,dS k M⟩
theorem er (k M:ℕ):bf k M (Lam k M):=by
 intro c hc ε hε
 obtain ⟨lam,⟨hl0,hlU⟩,mu⟩:=exists_lt_of_csInf_lt
  (s:={lam:Z | 0<=lam/\bf k M lam}) ⟨k,Z6 _,dS k M⟩
  (show Lam k M < Lam k M+ε/2 by linarith)
 obtain ⟨a,hη,N,hN⟩:=hlU c hc (ε/2) (by linarith)
 refine ⟨a,hη,N,fun P A X r hconf kh=>(hN P A X r hconf kh).trans ?_⟩
 have h1:lam+ε/2<=Lam k M+ε:=by linarith
 have h2:0<=lam+ε/2:=by linarith
 exact Z9 (pow_le_pow_left₀ h2 h1 3) (sq_nonneg _)
theorem ey {k M:ℕ} {lam:Z} (h0:0<=lam) (mu:lam < Lam k M) :
  ¬ bf k M lam:=
 fun hU=>absurd (csInf_le (jI k M) ⟨h0,hU⟩) (not_le.mpr mu)
theorem gR (a0 a1 b0 b1 b2:Z) (ha:a1≠0) (hb:b2≠0) :
  ∃ T:Pt ≃ᵃ[Z] Pt,∀ p,(T p).1=a0+a1*p.1/\(T p).2=b0+(b1*p.1+b2*p.2):= by
 have hdet:a1*b2-0*b1≠0:=by simp[ha,hb]
 refine ⟨(a5 a1 0 b1 b2 hdet).toAffineEquiv.trans
  (constVAdd Z Pt (a0,b0)),fun p=>?_⟩
 rw[AffineEquiv.trans_apply,coe_toAffineEquiv,mat2Equiv_apply,
  constVAdd_apply,vadd_eq_add]
 exact ⟨by simp only[Prod.fst_add];ring,by simp only[Prod.snd_add]⟩
theorem gb (X:Fin 3->Z) (i:Fin 3) :
  ∃ j,j≠i/\|wt X i|<=2 * |wt X j|:= by
 have vr:wt X 0+wt X 1+wt X 2=0:=by simp only[wt_zero,wt_one,wt_two];ring
 fin_cases i
 · rcases le_total |wt X 1| |wt X 2| with h | h
   · refine ⟨2,by decide,?_⟩
     have:|wt X 0|<=|wt X 1| + |wt X 2|:=by rw[show wt X 0=-(wt X 1+wt X 2) by linarith,abs_neg];exact abs_add_le _ _
     simp only[Fin.zero_eta,Fin.isValue];linarith
   · refine ⟨1,by decide,?_⟩
     have:|wt X 0|<=|wt X 1| + |wt X 2|:=by rw[show wt X 0=-(wt X 1+wt X 2) by linarith,abs_neg];exact abs_add_le _ _
     simp only[Fin.zero_eta,Fin.isValue];linarith
 · rcases le_total |wt X 0| |wt X 2| with h | h
   · refine ⟨2,by decide,?_⟩
     have:|wt X 1|<=|wt X 0| + |wt X 2|:=by rw[show wt X 1=-(wt X 0+wt X 2) by linarith,abs_neg];exact abs_add_le _ _
     simp only[Fin.mk_one,Fin.isValue];linarith
   · refine ⟨0,by decide,?_⟩
     have:|wt X 1|<=|wt X 0| + |wt X 2|:=by rw[show wt X 1=-(wt X 0+wt X 2) by linarith,abs_neg];exact abs_add_le _ _
     simp only[Fin.mk_one,Fin.isValue];linarith
 · rcases le_total |wt X 0| |wt X 1| with h | h
   · refine ⟨1,by decide,?_⟩
     have:|wt X 2|<=|wt X 0| + |wt X 1|:=by rw[show wt X 2=-(wt X 0+wt X 1) by linarith,abs_neg];exact abs_add_le _ _
     simp only[Fin.reduceFinMk,Fin.isValue];linarith
   · refine ⟨0,by decide,?_⟩
     have:|wt X 2|<=|wt X 0| + |wt X 1|:=by rw[show wt X 2=-(wt X 0+wt X 1) by linarith,abs_neg];exact abs_add_le _ _
     simp only[Fin.reduceFinMk,Fin.isValue];linarith
theorem dk {X r:Fin 3->Z} {a:Z} (k5:∀ i j,i≠j->X i≠X j)
  (hratio:∀ i j,i≠j->r i<=a * |X i-X j|) {i j:Fin 3} (hij:j≠i) {x:Z}
  (hx:|x-X i|<=r i):|(x-X i)/(X j-X i)|<=a:= by
 have hd:X j-X i≠0:=sub_ne_zero.mpr (k5 j i hij);rw[abs_div,div_le_iff₀ (abs_pos.mpr hd),abs_sub_comm (X j)];exact hx.trans (hratio i j (Ne.symm hij))
theorem gA {k M:ℕ} (hk:4<=k) (hM:1<=M) {c δ:Z} (hc:0 < c)
  (hδ:δ<=1/2) (P:ℕ->Z1 Pt) (A:ℕ->Fin 3->Z1 Pt) (X r:ℕ->Fin 3->Z)
  (a:ℕ->Z) (hconf:∀ n,iy k M c (a n) (P n) (A n) (X n) (r n))
  (hη:Tendsto a atTop (𝓝 0)) (hη2:∀ n,a n<=1/2)
  (kh:Tendsto (fun n=>(P n).card) atTop atTop)
  (H l0 l1:ℕ->Z) (hH:∀ n,0 < H n) (hwit:∀ n,Wit (A n) (X n) δ (H n) (l0 n) (l1 n))
  (hA:∀ n i,(A n i).Nonempty) (i:Fin 3) {α:PM EReal}
  (w6:Tendsto (fun n=>ac (fun p=>((Yh (X n) (l0 n) (l1 n) (H n) i p:Z) :
   EReal)) (A n i) (hA n i)) atTop (𝓝 α)) :
  o (α:Measure EReal) (range ((↑):Z->EReal))=0:= by
 choose j hj using fun n=>gb (X n) i
 have hXd:∀ n,X n (j n)-X n i≠0:=fun n=>sub_ne_zero.mpr ((hconf n).ne _ _ (hj n).1);have hwi:∀ n,wt (X n) i≠0:=fun n=>bo (hconf n).ne i;have hwj:∀ n,wt (X n) (j n)≠0:=fun n=>bo (hconf n).ne (j n)
 choose T hT using fun n=>gR (-(X n i)/(X n (j n)-X n i))
  (1/(X n (j n)-X n i)) (-(wt (X n) i*l0 n)/H n) (-(wt (X n) i*l1 n)/H n)
  (wt (X n) i/H n) (one_div_ne_zero (hXd n)) (div_ne_zero (hwi n) (hH n).ne')
 have hT1:∀ n p,(T n p).1=(p.1-X n i)/(X n (j n)-X n i):=fun n p=>by rw[(hT n p).1];field_simp;ring
 have zg:∀ n p,(T n p).2=Yh (X n) (l0 n) (l1 n) (H n) i p:=fun n p=>by rw[(hT n p).2,Yh];field_simp;ring
 set G:ℕ->Z1 Pt:=fun n=>(A n (j n)).filter
  (fun p=>|wt (X n) (j n)*(p.2-(l0 n+l1 n*p.1))|<=H n) with hGdef
 have hδ':1/2<=1-δ:=by linarith
 refine eE hk hM P (fun n=>(hconf n).inF) kh T (fun n=>A n i) G
  (fun n=>(hconf n).sub i) (fun n=>(filter_subset _ _).trans ((hconf n).sub (j n)))
  (c:=c/2) (by linarith) (fun n=>?_) (fun n=>?_) (fun n=>hA n i) a hη
  (fun n=>(hη2 n).trans (by norm_num)) (fun n p hp=>?_) (fun n p hp=>?_)
  (w6.congr (fun n=>?_))
 · have:=(hconf n).dens i
   have h0:(0:Z)<=(P n).card:=Z6 _;linarith
 · have h1:=(hconf n).dens (j n)
   have h2:=hwit n (j n);have h0:(0:Z)<=(P n).card:=Z6 _
   have h3:(1/2)*((A n (j n)).card:Z)<=(1-δ)*(A n (j n)).card:=
    Z9 hδ' (Z6 _)
   simp only[hGdef];nlinarith
 · rw[hT1]
   exact dk (hconf n).ne (hconf n).ratio (hj n).1 ((hconf n).strip i p hp)
 · obtain ⟨hpA,mh⟩:=Z3 hp
   constructor
   · rw[hT1]
     have e:(p.1-X n i)/(X n (j n)-X n i)-1 =
       -((p.1-X n (j n))/(X n i-X n (j n))):= by
      have:X n i-X n (j n)≠0:=sub_ne_zero.mpr ((hconf n).ne _ _ (hj n).1.symm);have h2:=hXd n;field_simp;ring
     rw[e,abs_neg]
     exact(dk (hconf n).ne (hconf n).ratio (hj n).1.symm
      ((hconf n).strip (j n) p hpA)).trans (hη2 n)
   · rw[zg,Yh,abs_div,abs_of_pos (hH n),div_le_iff₀ (hH n),abs_mul]
     have h2:=(hj n).2;rw[abs_mul] at mh
     have:|wt (X n) i| * |p.2-(l0 n+l1 n*p.1)|<=
       2 * |wt (X n) (j n)| * |p.2-(l0 n+l1 n*p.1)|:=
      Z9 h2 (abs_nonneg _)
     linarith
 · show ac _ _ _=ac _ _ _
   congr 1
   funext p
   rw[zg]
theorem f6 (F:Z1 Z) (hF:∀ x∈F,0 < x) :
  ∃ m:Z,0 < m/\m<=1/\∀ x∈F,m<=x:= by
 obtain ⟨x0,hx0,hmin⟩:=(insert 1 F).exists_min_image id (Finset.insert_nonempty 1 F)
 refine ⟨x0,?_,hmin 1 (Finset.mem_insert_self _ _),
  fun x hx=>hmin x (mem_insert_of_mem hx)⟩
 rcases Finset.mem_insert.mp hx0 with h | h
 · rw[h];norm_num
 · exact hF x0 h
theorem jA (S:Fin 3->Z1 Z):∃ c:Z,0 < c/\c<=1/4/\
  (∀ i,∀ a∈S i,∀ b∈S i,a≠b->2*c<=|a-b|)/\
  (∀ a∈S 0,∀ b∈S 1,∀ d∈S 2,a+b+d≠0->4*c<=|a+b+d|):= by
 set F1:Z1 Z:=Finset.univ.biUnion (fun i:Fin 3=>
  ((S i×ˢ S i).filter (fun z=>z.1≠z.2)).image (fun z=>|z.1-z.2|)) with hF1
 set F2:Z1 Z:=((S 0×ˢ S 1×ˢ S 2).filter (fun z=>z.1+z.2.1+z.2.2≠0)).image
  (fun z=>|z.1+z.2.1+z.2.2|) with hF2
 obtain ⟨m,hm0,hm1,hm⟩:=f6 (F1∪F2) (by
  intro x hx;rcases Finset.mem_union.mp hx with hx | hx
  · obtain ⟨i,-,hx⟩:=Finset.mem_biUnion.mp hx
    obtain ⟨z,hz,rfl⟩:=Z5 hx;exact abs_pos.mpr (sub_ne_zero.mpr (Z3 hz).2)
  · obtain ⟨z,hz,rfl⟩:=Z5 hx
    exact abs_pos.mpr (Z3 hz).2)
 refine ⟨m/4,by positivity,by linarith,fun i a ha b hb vz=>?_,
  fun a ha b hb d hd hs=>?_⟩
 · have:|a-b|∈F1∪F2:=mem_union_left _ (Finset.mem_biUnion.mpr ⟨i,
    Finset.mem_univ _,Finset.mem_image.mpr ⟨(a,b),Z4
     ⟨mem_product.mpr ⟨ha,hb⟩,vz⟩,rfl⟩⟩)
   have:=hm _ this;linarith
 · have:|a+b+d|∈F1∪F2:=mem_union_right _ (Finset.mem_image.mpr
    ⟨(a,b,d),Z4 ⟨mem_product.mpr ⟨ha,
     mem_product.mpr ⟨hb,hd⟩⟩,hs⟩,rfl⟩)
   have:=hm _ this;linarith
theorem eu {A:ℕ->Z1 Pt} (hA:∀ n,(A n).Nonempty) (Y:ℕ->Pt->Z)
  {α:PM EReal}
  (w6:Tendsto (fun n=>ac (fun p=>((Y n p:Z):EReal)) (A n) (hA n)) atTop
   (𝓝 α))
  (S:Z1 Z) {b c R:Z} (hτ:0 < c)
  (hS:((α:Measure EReal) (range ((↑):Z->EReal) \ (↑) '' (S:Set Z))).toReal < b) :
  ∀ᶠ n in atTop,(((A n).filter (fun p=>|Y n p|<=R/\∀ a∈S,c<=|Y n p-a|)).card:Z) <
   b*(A n).card:= by
 set E:Set Z:={y | |y|<=R/\∀ a∈S,c<=|y-a|} with hE
 have hEc:IsClosed E:=by
  have h1:IsClosed {y:Z | |y|<=R}:=isClosed_le continuous_abs Ze
  have h2:IsClosed {y:Z | ∀ a∈S,c<=|y-a|}:=by
   have:{y:Z | ∀ a∈S,c<=|y-a|}=⋂ a∈S,{y:Z | c<=|y-a|}:= by ext y;simp
   rw[this]
   exact isClosed_biInter (fun a _=>isClosed_le Ze
    (continuous_abs.comp (continuous_id.sub Ze)))
  exact h1.inter h2
 have hEcpt:IsCompact E:=isCompact_of_isClosed_isBounded hEc
  ((Metric.isBounded_Icc (-R) R).subset (fun y hy=>abs_le.mp hy.1))
 have hF:IsClosed (((↑):Z->EReal) '' E):=
  (hEcpt.image continuous_coe_real_ereal).isClosed
 have kk:((↑):Z->EReal) '' E⊆range ((↑):Z->EReal) \ (↑) '' (S:Set Z):=by
  rintro _ ⟨y,hy,rfl⟩
  refine ⟨⟨y,rfl⟩,?_⟩
  rintro ⟨a,ha,hay⟩
  have hay':a=y:=coe_injective hay;have:=hy.2 a ha;rw[hay',sub_self,abs_zero] at this;linarith
 have mx:((α:Measure EReal) ((↑) '' E)).toReal < b:=
  lt_of_le_of_lt (toReal_mono (Z7 _ _) (Zb kk)) hS
 filter_upwards [af w6 hF mx] with n hn
 have e:aa (fun p=>((Y n p:Z):EReal)) (A n) ((↑) '' E) =
   ((A n).filter (fun p=>|Y n p|<=R/\∀ a∈S,c<=|Y n p-a|)).card:= by
  unfold aa;congr 1;exact filter_congr (fun p _=>coe_injective.mem_set_image)
 rw[e] at hn;exact hn
set_option maxHeartbeats 800000 in
theorem eZ {k M:ℕ} {Λ C δ ξ σ0 κ e:Z} (hΛ:0 < Λ) (hΛk:Λ<=k)
  (hUB:bf k M Λ)
  (hC:C=(2*k/Λ) ^ 3) (hδ:δ=1/(9*C)) (hξ:ξ=δ ^ 2/10000)
  (hσ0:σ0=1-ξ/16) (hκ:κ=ξ/16) (hθ:e=ξ/(24*C))
  {c:Z} (hc:0 < c)
  (P:ℕ->Z1 Pt) (A:ℕ->Fin 3->Z1 Pt) (X r:ℕ->Fin 3->Z) (b:ℕ->Z)
  (hconf:∀ n,iy k M c (b n) (P n) (A n) (X n) (r n))
  (hη:Tendsto b atTop (𝓝 0)) (hη0:∀ n,0<=b n)
  (kh:Tendsto (fun n=>(P n).card) atTop atTop)
  (hext:∀ n,(σ0*Λ) ^ 3*(((A n 0).card:Z)*(A n 1).card*(A n 2).card) ^ 2<=
   (tri (A n):Z) ^ 3)
  (H l0 l1:ℕ->Z) (hH:∀ n,0 < H n) (hwit:∀ n,Wit (A n) (X n) δ (H n) (l0 n) (l1 n))
  (hmin:∀ n l0' l1',¬ Wit (A n) (X n) δ (H n/2) l0' l1')
  (hA:∀ n i,(A n i).Nonempty) (α:Fin 3->PM EReal)
  (w6:∀ i,Tendsto (fun n=>ac (fun p=>((Yh (X n) (l0 n) (l1 n) (H n) i p:Z) :
   EReal)) (A n i) (hA n i)) atTop (𝓝 (α i)))
  (hatom:∀ i,o (α i:Measure EReal) (range ((↑):Z->EReal))=0) :
  False:= by
 obtain ⟨hk0,hC8,hδ0,hδ1,hξ0,hξ1,hσ1,hσ2,hκ0,hθ0,-,-,-,-⟩:=
  cM hΛ hΛk hC hδ hξ hσ0 hκ hθ
 have hCpos:0 < C:=by linarith
 have hθpos:0 < e:=by rw[hθ];positivity
 have hκpos:0 < κ:=by rw[hκ];positivity
 choose S hS using fun i=>fb (α i:Measure EReal) (hatom i) hθpos
 obtain ⟨g,hτ,hτ4,hgap,y7⟩:=jA S;obtain ⟨Smax,hSmaxdef⟩:∃ Smax:Z,Smax=∑ i,∑ a∈S i,|a|:=⟨_,rfl⟩
 have hSmax:∀ i,∀ a∈S i,|a|<=Smax:=fun i a ha=>by
  rw[hSmaxdef]
  exact(single_le_sum (fun a _=>abs_nonneg a) ha).trans
   (single_le_sum (f:=fun i=>∑ a∈S i,|a|)
    (fun i _=>sum_nonneg (fun a _=>abs_nonneg a)) (Finset.mem_univ i))
 have hSmax0:0<=Smax:=by rw[hSmaxdef];exact sum_nonneg (fun i _=>sum_nonneg (fun a _=>abs_nonneg a))
 obtain ⟨R,hRdef⟩:∃ R:Z,R=6*(Smax+g)+1:=⟨_,rfl⟩;obtain ⟨ϖ,hϖdef⟩:∃ ϖ:Z,ϖ=e/(∑ i,((S i).card:Z)+1):=⟨_,rfl⟩
 have hden:0 < ∑ i,((S i).card:Z)+1:=by
  have:0<=∑ i,((S i).card:Z):=sum_nonneg (fun i _=>Z6 _);linarith
 have hϖ0:0 < ϖ:=by rw[hϖdef];exact div_pos hθpos hden
 have hϖS:∀ i,ϖ*(S i).card<=e:=by
  intro i
  have vr:((S i).card:Z)<=∑ i,((S i).card:Z)+1:=by
   have:=single_le_sum (f:=fun i=>((S i).card:Z))
    (fun i _=>Z6 _) (Finset.mem_univ i)
   linarith
  rw[hϖdef,div_mul_eq_mul_div,div_le_iff₀ hden];exact Z8 vr hθ0
 obtain ⟨η0,hη0pos,N0,hN0⟩:=hUB (c * ϖ) (mul_pos hc hϖ0) (κ*Λ) (mul_pos hκpos hΛ)
 have hE:∀ᶠ n in atTop,∀ i,(((A n i).filter (fun p=>|Yh (X n) (l0 n) (l1 n) (H n) i p|<=R/\
   ∀ a∈S i,g<=|Yh (X n) (l0 n) (l1 n) (H n) i p-a|)).card:Z) < e*(A n i).card:=
  eventually_all.mpr (fun i=>eu (fun n=>hA n i)
   (fun n=>Yh (X n) (l0 n) (l1 n) (H n) i) (w6 i) (S i) hτ (hS i))
 have hST:0 < Smax+g:=by linarith
 have e1:=hη.eventually_lt_const hη0pos
 have e2:=hη.eventually_lt_const (show (0:Z) < 1/8 by norm_num)
 have e3:=hη.eventually_lt_const (show (0:Z) < g/(6*(Smax+g)) by positivity)
 have e4:=hη.eventually_lt_const (show (0:Z) < 1/(8*(Smax+1)) by positivity)
 have e5:=kh.eventually_ge_atTop N0;obtain ⟨n,hEn,h1,h2,h3,h4,h5⟩:=(hE.and (e1.and (e2.and (e3.and (e4.and e5))))).exists
 have hητ:6*b n*(Smax+g)<=g:=by
  have:=(lt_div_iff₀ (by positivity:(0:Z) < 6*(Smax+g))).mp h3
  linarith
 have hηS:2*b n*Smax<=1/4:=by
  have:=(lt_div_iff₀ (by positivity:(0:Z) < 8*(Smax+1))).mp h4
  nlinarith [hη0 n]
 refine eF (hconf n) (fun i=>(hA n i).card_pos) hΛ hΛk hC hδ hξ hσ0 hκ hθ
  (hext n) (hH n)
  (hwit n) (hmin n) S hτ hτ4 hSmax hSmax0 hgap y7 (by rw[hRdef];linarith)
  (by rw[hRdef];linarith) (hη0 n) h2.le hητ hηS (fun i=>(hEn i).le) hϖ0.le hϖS
  (fun B hB hBd=>?_)
 have hconfB:iy k M (c * ϖ) η0 (P n) B (X n) (r n):=
  {inF:=(hconf n).inF
   sub:=fun i=>(hB i).trans ((hconf n).sub i)
   dens:=fun i=>by
    have h6:=(hconf n).dens i;have h7:=hBd i
    have:c * ϖ*(P n).card=ϖ*(c*(P n).card):=by ring
    rw[this];exact(Z8 h6 hϖ0.le).trans h7
   strip:=fun i p hp=>(hconf n).strip i p (hB i hp)
   ne:=(hconf n).ne
   ratio:=fun i j hij=>((hconf n).ratio i j hij).trans
    (Z9 h1.le (abs_nonneg _))}
 have:=hN0 (P n) B (X n) (r n) hconfB h5
 calc (tri B:Z) ^ 3<=(Λ+κ*Λ) ^ 3*(((B 0).card:Z)*(B 1).card*(B 2).card) ^ 2:=
       this
   _=(Λ*(1+κ)) ^ 3*(((B 0).card:Z)*(B 1).card*(B 2).card) ^ 2:=by ring
theorem eU:Tendsto (fun m:ℕ=>1/((m:Z)+2)) atTop (𝓝 0):=
 tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
set_option maxHeartbeats 800000 in
theorem jt {k M:ℕ} (hk:4<=k) (hM:1<=M):Lam k M=0:=by
 by_contra k5
 have hΛ:0 < Lam k M:=lt_of_le_of_ne (jH k M) (Ne.symm k5);obtain ⟨C,hC⟩:∃ C:Z,C=(2*k/Lam k M) ^ 3:=⟨_,rfl⟩;obtain ⟨δ,hδ⟩:∃ δ:Z,δ=1/(9*C):=⟨_,rfl⟩;obtain ⟨ξ,hξ⟩:∃ ξ:Z,ξ=δ ^ 2/10000:=⟨_,rfl⟩;obtain ⟨σ0,hσ0⟩:∃ σ0:Z,σ0=1-ξ/16:=⟨_,rfl⟩;obtain ⟨κ,hκ⟩:∃ κ:Z,κ=ξ/16:=⟨_,rfl⟩;obtain ⟨a,hθ⟩:∃ a:Z,a=ξ/(24*C):=⟨_,rfl⟩
 obtain ⟨hk0,hC8,hδ0,hδ1,hξ0,hξ1,hσ1,hσ2,hκ0,hθ0,-,-,-,-⟩:=
  cM hΛ (j4 k M) hC hδ hξ hσ0 hκ hθ
 have hσlt:σ0*Lam k M < Lam k M:=by
  have:σ0 < 1:=by rw[hσ0];linarith
  nlinarith
 have hnot:=ey (by positivity) hσlt
 unfold bf at hnot;push Not at hnot;obtain ⟨c,hc,ε',hε',hseq⟩:=hnot
 have hδc:0 < (1-δ)*c:=mul_pos (by linarith) hc
 obtain ⟨N1,hN₁⟩:∃ N1:ℕ,N1=⌈(k:Z)/((1-δ)*c)⌉₊:=⟨_,rfl⟩
 choose P A X r hconf hcardm hext' using fun m:ℕ=>
  hseq (1/((m:Z)+2)) (by positivity) (m+N1)
 have hkA:∀ m,(k:Z)<=(1-δ)*(A m 0).card:=by
  intro m
  have h1:(k:Z)/((1-δ)*c)<=N1:=by rw[hN₁];exact Nat.le_ceil _
  have h2:(N1:Z)<=(P m).card:=by exact_mod_cast (Nat.le_add_left N1 m).trans (hcardm m)
  have h3:=(hconf m).dens 0;rw[div_le_iff₀ hδc] at h1
  have h4:(1-δ)*(c*(P m).card)<=(1-δ)*(A m 0).card:=
   Z8 h3 (by linarith)
  nlinarith
 have hApos:∀ m i,(A m i).Nonempty:=by
  intro m i
  have h1:(k:Z)/((1-δ)*c)<=N1:=by rw[hN₁];exact Nat.le_ceil _
  have h2:(N1:Z)<=(P m).card:=by exact_mod_cast (Nat.le_add_left N1 m).trans (hcardm m)
  have h3:=(hconf m).dens i
  have hk4:(4:Z)<=k:=by exact_mod_cast hk
  rw[div_le_iff₀ hδc] at h1
  have:(0:Z) < (A m i).card:=by nlinarith
  exact Finset.card_pos.mp (by exact_mod_cast this)
 have hext:∀ m,(σ0*Lam k M) ^ 3 *
   (((A m 0).card:Z)*(A m 1).card*(A m 2).card) ^ 2<=(tri (A m):Z) ^ 3:= by
  intro m;refine le_trans ?_ (hext' m).le
  refine Z9 (pow_le_pow_left₀ (by positivity) (by linarith) 3)
   (sq_nonneg _)
 choose H l0 l1 hH hwit hmin using fun m=>
  iI (by omega:2<=k) (hconf m).inF.1 (hconf m).sub
   (bo (hconf m).ne 0) hδ0.le (hkA m)
 obtain ⟨α,φ,hφ,hφlim⟩:=CompactSpace.tendsto_subseq (fun m (i:Fin 3)=>
  ac (fun p=>((Yh (X m) (l0 m) (l1 m) (H m) i p:Z):EReal)) (A m i) (hApos m i))
 have w6:=tendsto_pi_nhds.mp hφlim
 have hη:Tendsto (fun n=>1/((φ n:ℕ)+2:Z)) atTop (𝓝 0):=
  eU.comp hφ.tendsto_atTop
 have kh:Tendsto (fun n=>(P (φ n)).card) atTop atTop:=by
  refine tendsto_atTop_mono (fun n=>?_) tendsto_id;exact(hφ.id_le n).trans ((Nat.le_add_right _ _).trans (hcardm (φ n)))
 have hη2:∀ n,1/((φ n:ℕ)+2:Z)<=1/2:=fun n=>by
  rw[div_le_div_iff₀ (by positivity) (by norm_num)]
  have:(0:Z)<=(φ n:ℕ):=Z6 _;linarith
 have hatom:∀ i,o (α i:Measure EReal) (range ((↑):Z->EReal))=0:=
  fun i=>gA hk hM hc (by linarith) (fun n=>P (φ n)) (fun n=>A (φ n))
   (fun n=>X (φ n)) (fun n=>r (φ n)) (fun n=>1/((φ n:ℕ)+2:Z))
   (fun n=>hconf (φ n)) hη hη2 kh (fun n=>H (φ n)) (fun n=>l0 (φ n))
   (fun n=>l1 (φ n)) (fun n=>hH (φ n)) (fun n=>hwit (φ n))
   (fun n i=>hApos (φ n) i) i (w6 i)
 exact eZ hΛ (j4 k M) (er k M) hC hδ hξ hσ0 hκ hθ hc
  (fun n=>P (φ n)) (fun n=>A (φ n)) (fun n=>X (φ n)) (fun n=>r (φ n))
  (fun n=>1/((φ n:ℕ)+2:Z)) (fun n=>hconf (φ n)) hη (fun n=>by positivity)
  kh (fun n=>hext (φ n)) (fun n=>H (φ n)) (fun n=>l0 (φ n)) (fun n=>l1 (φ n))
  (fun n=>hH (φ n)) (fun n=>hwit (φ n)) (fun n=>hmin (φ n)) (fun n i=>hApos (φ n) i)
  α w6 hatom
theorem fS {k M:ℕ} (hk:4<=k) (hM:1<=M) :
  ∀ c:Z,0 < c->∀ ε:Z,0 < ε->∃ a:Z,0 < a/\∃ N:ℕ,
   ∀ (P:Z1 Pt) (A:Fin 3->Z1 Pt) (X r:Fin 3->Z),
    iy k M c a P A X r->N<=P.card->(tri A:Z)<=ε*(P.card:Z) ^ 2:= by
 intro c hc ε hε;have hU:=er k M;rw[jt hk hM] at hU;obtain ⟨a,hη,N,hN⟩:=hU c hc ε hε;refine ⟨a,hη,N,fun P A X r hconf kh=>?_⟩;have h:=hN P A X r hconf kh;rw[zero_add] at h
 have ha:∀ i,((A i).card:Z)<=P.card:=fun i=>by exact_mod_cast Z2 (hconf.sub i)
 have hprod:((A 0).card:Z)*(A 1).card*(A 2).card<=(P.card:Z) ^ 3:=by
  have h0:(0:Z)<=(A 0).card:=Z6 _;have h1:(0:Z)<=(A 1).card:=Z6 _;have h2:(0:Z)<=(A 2).card:=Z6 _
  calc ((A 0).card:Z)*(A 1).card*(A 2).card<=(P.card:Z)*P.card*P.card:= by
        gcongr
        · exact hconf.sub 0
        · exact hconf.sub 1
        · exact hconf.sub 2
    _=(P.card:Z) ^ 3:=by ring
 have xt:(((A 0).card:Z)*(A 1).card*(A 2).card) ^ 2<=((P.card:Z) ^ 3) ^ 2:=
  pow_le_pow_left₀ (by positivity) hprod 2
 have hcube:(tri A:Z) ^ 3<=(ε*(P.card:Z) ^ 2) ^ 3:=by
  calc (tri A:Z) ^ 3<=ε ^ 3*(((A 0).card:Z)*(A 1).card*(A 2).card) ^ 2:=h
    _<=ε ^ 3*((P.card:Z) ^ 3) ^ 2:=Z8 xt (by positivity)
    _=(ε*(P.card:Z) ^ 2) ^ 3:=by ring
 by_contra mu
 push Not at mu
 have:=pow_lt_pow_left₀ mu (by positivity) (by norm_num:(3:ℕ)≠0)
 linarith
theorem eM (E:Pt ≃ᵃ[Z] Pt) {a b c:Pt} (h:Collinear Z ({a,b,c}:Set Pt)) :
  Collinear Z ({E a,E b,E c}:Set Pt):= by
 have:=(bu E).collinear_image (subset_univ _) h
 simpa[image_insert_eq,image_singleton] using this
theorem jK (E:Pt ≃ᵃ[Z] Pt) (A:Fin 3->Z1 Pt) :
  tri (fun i=>(A i).image E)=tri A:= by
 unfold tri
 symm
 refine Finset.card_nbij' (fun t=>(E t.1,E t.2.1,E t.2.2))
  (fun t=>(E.symm t.1,E.symm t.2.1,E.symm t.2.2)) (fun t ht=>?_) (fun t ht=>?_)
  (fun t _=>?_) (fun t _=>?_)
 · obtain ⟨⟨m1,m2,m3⟩,qd,qe,qg,wx⟩:=ai.mp (Finset.mem_coe.mp ht)
   refine Finset.mem_coe.mpr (ai.mpr ⟨⟨mem_image_of_mem _ m1,
    mem_image_of_mem _ m2,mem_image_of_mem _ m3⟩,E.injective.ne qd,
    E.injective.ne qe,E.injective.ne qg,eM E wx⟩)
 · obtain ⟨⟨m1,m2,m3⟩,qd,qe,qg,wx⟩:=ai.mp (Finset.mem_coe.mp ht)
   obtain ⟨a,ha,w5⟩:=Z5 m1;obtain ⟨b,hb,hbe⟩:=Z5 m2;obtain ⟨d,hd,hde⟩:=Z5 m3
   refine Finset.mem_coe.mpr (ai.mpr ⟨⟨?_,?_,?_⟩,E.symm.injective.ne qd,
    E.symm.injective.ne qe,E.symm.injective.ne qg,eM E.symm wx⟩)
   · show E.symm t.1∈A 0
     rw[<-w5,E.symm_apply_apply];exact ha
   · show E.symm t.2.1∈A 1
     rw[<-hbe,E.symm_apply_apply];exact hb
   · show E.symm t.2.2∈A 2
     rw[<-hde,E.symm_apply_apply];exact hd
 · simp only[AffineEquiv.symm_apply_apply]
 · simp only[AffineEquiv.apply_symm_apply]
theorem fP (x:Pt →ᵃ[Z] Z) (p:Pt) :
  x p=x.linear ((1:Z),(0:Z))*p.1+x.linear ((0:Z),(1:Z))*p.2+x 0:= by
 have h1:x p=x.linear p+x 0:=by
  have:=congrFun (AffineMap.decomp x) p
  simpa using this
 have h2:p=p.1 • ((1:Z),(0:Z))+p.2 • ((0:Z),(1:Z)):=by ext <;> simp
 rw[h1]
 conv_lhs=>rw[h2]
 rw[map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul];ring
end ThreeStrips
open ThreeStrips
theorem iS {k M:ℕ} (hk:4<=k) (hM:1<=M) :
  ∀ c:Z,0 < c->∀ ε:Z,0 < ε->∃ a:Z,0 < a/\∃ N:ℕ,
   ∀ P:Z1 Pt,InF k M P->N<=P.card->
   ∀ (x:Pt →ᵃ[Z] Z) (A:Fin 3->Z1 Pt) (X r:Fin 3->Z),
    (∀ i,A i⊆P)->(∀ i,c*P.card<=(A i).card)->
    (∀ i,∀ p∈A i,|x p-X i|<=r i)->
    (∀ i j,i≠j->X i≠X j)->(∀ i j,i≠j->r i<=a * |X i-X j|)->
    ((ae (A 0) (A 1) (A 2)).card:Z)<=ε*(P.card:Z) ^ 2:= by
 intro c hc ε hε;obtain ⟨a,hη,N,hN⟩:=fS hk hM c hc ε hε
 refine ⟨min a (1/4),lt_min hη (by norm_num),N,
  fun P hP hNP x A X r hA hdens hstrip k5 hratio=>?_⟩
 have hratio':∀ i j,i≠j->r i<=a * |X i-X j|:=fun i j hij=>
  (hratio i j hij).trans (Z9 (min_le_left _ _) (abs_nonneg _))
 have hratio4:∀ i j,i≠j->r i<=1/4 * |X i-X j|:=fun i j hij=>
  (hratio i j hij).trans (Z9 (min_le_right _ _) (abs_nonneg _))
 have hε0:(0:Z)<=ε*(P.card:Z) ^ 2:=by positivity
 by_cases hemp:∀ i,(A i).Nonempty
 swap
 · push Not at hemp
   obtain ⟨i,hi⟩:=hemp
   have hi':A i=∅:=by simpa[Finset.not_nonempty_iff_eq_empty] using hi
   have:ae (A 0) (A 1) (A 2)=∅:= by
    refine Finset.eq_empty_of_forall_notMem (fun t ht=>?_);obtain ⟨⟨m1,m2,m3⟩,-⟩:=ai.mp ht
    have hall:∀ j:Fin 3,∃ q,q∈A j:=by
     intro j
     fin_cases j
     exacts [⟨_,m1⟩,⟨_,m2⟩,⟨_,m3⟩]
    obtain ⟨q,hq⟩:=hall i;rw[hi'] at hq;simp at hq
   rw[this]
   simpa using hε0
 obtain ⟨a1,ha1⟩:∃ a1:Z,a1=x.linear ((1:Z),(0:Z)):=⟨_,rfl⟩;obtain ⟨b1,wn⟩:∃ b1:Z,b1=x.linear ((0:Z),(1:Z)):=⟨_,rfl⟩
 have hx:∀ p,x p=a1*p.1+b1*p.2+x 0:=fun p=>by rw[ha1,wn];exact fP x p
 have hdet:a1*a1-b1*(-b1)≠0:=by
  intro h0
  have vz:a1 ^ 2+b1 ^ 2=0:=by linarith
  have hα:a1=0:=by nlinarith [sq_nonneg a1,sq_nonneg b1]
  have hβ:b1=0:=by nlinarith [sq_nonneg a1,sq_nonneg b1]
  obtain ⟨p0,w7⟩:=hemp 0;obtain ⟨p1,hp1⟩:=hemp 1;have h0:=hstrip 0 p0 w7;have h1:=hstrip 1 p1 hp1;rw[hx,hα,hβ] at h0 h1;simp only[zero_mul,add_zero,zero_add] at h0 h1
  have r0:=hratio4 0 1 (by decide)
  have r1:=hratio4 1 0 (by decide)
  rw[abs_sub_comm (X 1)] at r1
  have:|X 0-X 1|<=|x 0-X 0| + |x 0-X 1|:=by
   calc |X 0-X 1|=|(x 0-X 1)-(x 0-X 0)|:=by ring_nf
     _<=|x 0-X 1| + |x 0-X 0|:=abs_sub _ _
     _=|x 0-X 0| + |x 0-X 1|:=by ring
  have mv:0 < |X 0-X 1|:=abs_pos.mpr (sub_ne_zero.mpr (k5 0 1 (by decide)))
  linarith
 set E:Pt ≃ᵃ[Z] Pt:=(a5 a1 b1 (-b1) a1 hdet).toAffineEquiv.trans
  (constVAdd Z Pt (x 0,(0:Z))) with hEdef
 have hE1:∀ p,(E p).1=x p:=by
  intro p
  rw[hEdef,AffineEquiv.trans_apply,coe_toAffineEquiv,mat2Equiv_apply,
   constVAdd_apply,vadd_eq_add,Prod.fst_add,hx p]
  ring
 have hconf:iy k M c a (P.image E) (fun i=>(A i).image E) X r:=
  {inF:=aB E hP
   sub:=fun i=>image_subset_image (hA i)
   dens:=fun i=>by
    rw[Finset.card_image_of_injective _ E.injective,
     Finset.card_image_of_injective _ E.injective]
    exact hdens i
   strip:=fun i q hq=>by
    obtain ⟨p,hp,rfl⟩:=Z5 hq;rw[hE1];exact hstrip i p hp
   ne:=k5
   ratio:=hratio'}
 have hcardE:(P.image E).card=P.card:=Finset.card_image_of_injective _ E.injective
 have:=hN _ _ _ _ hconf (by rw[hcardE];exact hNP)
 rw[jK,hcardE] at this;exact this
end BLBC
end
section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace BLBC
open scoped Classical
namespace AtomlessBlock
theorem jV {qa qa1 qb qb1 qt a:Z} (hη:0 < a) (ha:qa<=qa1) (hb:qb<=qb1)
  (hL1:0 < qt-qa1) (hL2:qa1-qa<=a*(qt-qa1)) (hR1:0 < qb-qt)
  (hR2:qb1-qb<=a*(qb-qt)) :
  (qa+qa1)/2 < (qb+qb1)/2/\(qa1-qa)/2<=a*((qb+qb1)/2-(qa+qa1)/2)/\
   (qb1-qb)/2<=a*((qb+qb1)/2-(qa+qa1)/2):= by
 have h1:qt-qa1<=(qb+qb1)/2-(qa+qa1)/2:=by linarith
 have h2:qb-qt<=(qb+qb1)/2-(qa+qa1)/2:=by linarith
 have e1:=Z8 h1 hη.le;have e2:=Z8 h2 hη.le;have p1:=mul_pos hη hL1;have p2:=mul_pos hη hR1
 exact ⟨by linarith,by linarith,by linarith⟩
variable {k M:ℕ}
theorem ii {S:FSeq k M} {x:ℕ->Pt →ᵃ[Z] Z} {n m a:ℕ} (hm:0 < m) {p:Pt}
  (hp:p∈bs (S.P n) (x n) m a) :
  Qs S x n ((a:Z)/(m:Z))<=x n p/\x n p<=Qs S x n (((a:Z)+1)/(m:Z)):=
 fA hm hp
theorem dZ (hk:4<=k) (hM:1<=M) {S:FSeq k M}
  {x:ℕ->Pt →ᵃ[Z] Z} (ms:∀ n,InjOn (x n) (S.P n)) {g:ℕ->ℕ} (hψ:StrictMono g)
  {m₀ r:ℕ} (hr:0 < r) (hm₀:256*(k-3)*M<=m₀)
  (ya:(((Finset.range (m₀*r)).filter
   (fun a=>¬ bX m₀ r (Lft S x g) (Rgt S x g) a)).card:Z)<=
    1/(384*((k-3:ℕ):Z)*M)*((m₀*r:ℕ):Z)):False:= by
 have hK:(0:Z) < ((k-3:ℕ):Z):=by exact_mod_cast (show 0 < k-3 by omega)
 have qz:(0:Z) < M:=by exact_mod_cast hM
 have hm₀pos:0 < m₀:=
  lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega)) hm₀
 have qr:0 < m₀*r:=Nat.mul_pos hm₀pos hr
 have q5:(0:Z) < ((m₀*r:ℕ):Z):=by exact_mod_cast qr
 obtain ⟨f,hη,N₀,H8⟩:=iS hk hM (1/(2*((m₀*r:ℕ):Z))) (by positivity)
  (1/(64*(M:Z)*((m₀*r:ℕ):Z) ^ 3)) (by positivity)
 have hN:=aG (S:=S) hψ
 have hgood:∀ᶠ n in atTop,∀ a∈Finset.range (m₀*r),
   bX m₀ r (Lft S x g) (Rgt S x g) a->∀ i∈Finset.Ico 1 m₀,
   (a/r < i->0 < Qs S x (g n) ((i:Z)/m₀) -
     Qs S x (g n) (((a:Z)+1)/((m₀*r:ℕ):Z))/\
    Qs S x (g n) (((a:Z)+1)/((m₀*r:ℕ):Z)) -
     Qs S x (g n) ((a:Z)/((m₀*r:ℕ):Z))<=
    f*(Qs S x (g n) ((i:Z)/m₀)-Qs S x (g n) (((a:Z)+1)/((m₀*r:ℕ):Z))))/\
   (i<=a/r->0 < Qs S x (g n) ((a:Z)/((m₀*r:ℕ):Z)) -
     Qs S x (g n) ((i:Z)/m₀)/\
    Qs S x (g n) (((a:Z)+1)/((m₀*r:ℕ):Z)) -
     Qs S x (g n) ((a:Z)/((m₀*r:ℕ):Z))<=
    f*(Qs S x (g n) ((a:Z)/((m₀*r:ℕ):Z))-Qs S x (g n) ((i:Z)/m₀))):= by
  rw[Filter.eventually_all_finset];intro a _
  by_cases hga:bX m₀ r (Lft S x g) (Rgt S x g) a
  · have hall:∀ᶠ n in atTop,∀ i∈Finset.Ico 1 m₀,
      (a/r < i->0 < Qs S x (g n) ((i:Z)/m₀) -
        Qs S x (g n) (((a:Z)+1)/((m₀*r:ℕ):Z))/\
       Qs S x (g n) (((a:Z)+1)/((m₀*r:ℕ):Z)) -
        Qs S x (g n) ((a:Z)/((m₀*r:ℕ):Z))<=
       f*(Qs S x (g n) ((i:Z)/m₀) -
        Qs S x (g n) (((a:Z)+1)/((m₀*r:ℕ):Z))))/\
      (i<=a/r->0 < Qs S x (g n) ((a:Z)/((m₀*r:ℕ):Z)) -
        Qs S x (g n) ((i:Z)/m₀)/\
       Qs S x (g n) (((a:Z)+1)/((m₀*r:ℕ):Z)) -
        Qs S x (g n) ((a:Z)/((m₀*r:ℕ):Z))<=
       f*(Qs S x (g n) ((a:Z)/((m₀*r:ℕ):Z)) -
        Qs S x (g n) ((i:Z)/m₀))):= by
     rw[Filter.eventually_all_finset];intro i hi;obtain ⟨hL,hR⟩:=hga i hi
     by_cases hai:a/r < i
     · filter_upwards [hL hai f hη] with n hn
       exact ⟨fun _=>hn,fun h=>absurd h (not_le.mpr hai)⟩
     · filter_upwards [hR (not_lt.mp hai) f hη] with n hn
       exact ⟨fun h=>absurd h hai,fun _=>hn⟩
    filter_upwards [hall] with n hn _
    exact hn
  · exact Eventually.of_forall (fun n h=>absurd h hga)
 obtain ⟨n,hgn,hN₀,h8M,h2m⟩:=(hgood.and ((hN.eventually_ge_atTop N₀).and
  ((hN.eventually_ge_atTop (8*M)).and (hN.eventually_ge_atTop (2*(m₀*r)))))).exists
 obtain ⟨a,b,c,ha,hb,hc,hga,hgb,hgc,vz,hbc,zo⟩:=fI hk hM
  (S.inF (g n)) (ms (g n)) hr hm₀ (bX m₀ r (Lft S x g) (Rgt S x g))
  (δ:=1/(384*((k-3:ℕ):Z)*M))
  (le_of_eq (one_div_mul_cancel (ne_of_gt (mul_pos (mul_pos (by norm_num) hK) qz))))
  ya h8M (by omega)
 obtain ⟨Xc,hXc⟩:∃ Xc:ℕ->Z,Xc=fun j:ℕ=>(Qs S x (g n) ((j:Z)/((m₀*r:ℕ):Z))+
   Qs S x (g n) (((j:Z)+1)/((m₀*r:ℕ):Z)))/2:=⟨_,rfl⟩
 obtain ⟨rc,hrc⟩:∃ rc:ℕ->Z,rc=fun j:ℕ=>
   (Qs S x (g n) (((j:Z)+1)/((m₀*r:ℕ):Z)) -
    Qs S x (g n) ((j:Z)/((m₀*r:ℕ):Z)))/2:=⟨_,rfl⟩
 have hcellmono:∀ j:ℕ,Qs S x (g n) ((j:Z)/((m₀*r:ℕ):Z))<=
   Qs S x (g n) (((j:Z)+1)/((m₀*r:ℕ):Z)):=fun j=>
  bC _ (div_le_div_of_nonneg_right (by linarith) q5.le)
 have hpair:∀ j j',j < m₀*r->j' < m₀*r->bX m₀ r (Lft S x g) (Rgt S x g) j->
   bX m₀ r (Lft S x g) (Rgt S x g) j'->j/r < j'/r->
   Xc j < Xc j'/\rc j<=f*(Xc j'-Xc j)/\rc j'<=f*(Xc j'-Xc j):= by
  intro j j' hj we hgj hgj' hjj'
  have hj'm:j'/r < m₀:=Nat.div_lt_of_lt_mul (by rw[mul_comm];exact we)
  have hi:j/r+1∈Finset.Ico 1 m₀:=Finset.mem_Ico.mpr ⟨Nat.le_add_left 1 _,by omega⟩
  have hL:=(hgn j (Finset.mem_range.mpr hj) hgj (j/r+1) hi).1 (by omega)
  have hR:=(hgn j' (Finset.mem_range.mpr we) hgj' (j/r+1) hi).2 (by omega)
  simp only[hXc,hrc];exact jV hη (hcellmono j) (hcellmono j') hL.1 hL.2 hR.1 hR.2
 have hidx_lt:∀ i:Fin 3,![a,b,c] i < m₀*r:=by intro i;fin_cases i <;> simp[ha,hb,hc]
 have hidx_good:∀ i:Fin 3,bX m₀ r (Lft S x g) (Rgt S x g) (![a,b,c] i):=by intro i;fin_cases i <;> simp[hga,hgb,hgc]
 have hidx_mono:∀ i j:Fin 3,i < j->![a,b,c] i/r < ![a,b,c] j/r:=by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> omega
 have qs:(0:Z) < (S.P (g n)).card:=by exact_mod_cast (S.nonempty (g n)).card_pos
 have h2m':(2*((m₀*r:ℕ):Z))<=(S.P (g n)).card:=by exact_mod_cast h2m
 have H8':=H8 (S.P (g n)) (S.inF _) hN₀ (x (g n))
  (fun i=>bs (S.P (g n)) (x (g n)) (m₀*r) (![a,b,c] i))
  (fun i=>Xc (![a,b,c] i)) (fun i=>rc (![a,b,c] i))
  (fun i=>filter_subset _ _)
  (fun i=>by
   have h:=(d8 (ms (g n)) qr (hidx_lt i)).2
   have e:1/(2*((m₀*r:ℕ):Z))*(S.P (g n)).card<=
     ((S.P (g n)).card:Z)/((m₀*r:ℕ):Z)-1:= by
    rw[div_sub_one q5.ne',le_div_iff₀ q5]
    have:1/(2*((m₀*r:ℕ):Z))*(S.P (g n)).card*((m₀*r:ℕ):Z) =
      ((S.P (g n)).card:Z)/2:= by
     field_simp
    rw[this];linarith
   exact e.trans h)
  (fun i p hp=>by
   have h:=ii (S:=S) (x:=x) (n:=g n) qr hp;simp only[hXc,hrc];rw[abs_le];constructor <;> linarith [h.1,h.2])
  (fun i j hij=>by
   rcases lt_or_gt_of_ne hij with h | h
   · exact(hpair _ _ (hidx_lt i) (hidx_lt j) (hidx_good i) (hidx_good j)
      (hidx_mono i j h)).1.ne
   · exact(hpair _ _ (hidx_lt j) (hidx_lt i) (hidx_good j) (hidx_good i)
      (hidx_mono j i h)).1.ne')
  (fun i j hij=>by
   rcases lt_or_gt_of_ne hij with h | h
   · obtain ⟨h1,h2,-⟩:=hpair _ _ (hidx_lt i) (hidx_lt j) (hidx_good i) (hidx_good j)
      (hidx_mono i j h)
     rw[abs_sub_comm,abs_of_pos (sub_pos.mpr h1)];exact h2
   · obtain ⟨h1,-,h3⟩:=hpair _ _ (hidx_lt j) (hidx_lt i) (hidx_good j) (hidx_good i)
      (hidx_mono j i h)
     rw[abs_of_pos (sub_pos.mpr h1)];exact h3)
 have H8'':((ae (bs (S.P (g n)) (x (g n)) (m₀*r) a)
   (bs (S.P (g n)) (x (g n)) (m₀*r) b)
   (bs (S.P (g n)) (x (g n)) (m₀*r) c)).card:Z)<=
   1/(64*(M:Z)*((m₀*r:ℕ):Z) ^ 3)*((S.P (g n)).card:Z) ^ 2:=H8'
 have mv:0 < 1/(64*(M:Z)*((m₀*r:ℕ):Z) ^ 3)*((S.P (g n)).card:Z) ^ 2:=by positivity
 have qh:((S.P (g n)).card:Z) ^ 2/(32*M*((m₀*r:ℕ):Z) ^ 3) =
   2*(1/(64*(M:Z)*((m₀*r:ℕ):Z) ^ 3)*((S.P (g n)).card:Z) ^ 2):= by
  field_simp;ring
 linarith
theorem blockConclusion_of_injOn (hk:4<=k) (hM:1<=M) (S:FSeq k M)
  (x:ℕ->Pt →ᵃ[Z] Z) (ms:∀ n,InjOn (x n) (S.P n)):bb S x:= by
 by_contra H
 obtain ⟨c,hc,hDW⟩:=i9 hk hM;obtain ⟨a,Rl,hD⟩:=iH S x;obtain ⟨m₀,hm0d⟩:∃ m₀:ℕ,m₀=256*(k-3)*M:=⟨_,rfl⟩
 have hm₀:0 < m₀:=by rw[hm0d];exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega)
 have hm0':(0:ℚ) < m₀:=by exact_mod_cast hm₀
 have hK:(0:Z) < ((k-3:ℕ):Z):=by exact_mod_cast (show 0 < k-3 by omega)
 have qz:(0:Z) < M:=by exact_mod_cast hM
 have hL:∀ i∈Finset.Ico 1 m₀,volume (Ioo 0 ((i:Z)/m₀) \
   {p | ∃ lo hi,lo < p/\p < hi/\Lft S x a ((i:Z)/m₀) lo hi})=0:= by
  intro i hi;have hi':=Finset.mem_Ico.mp hi
  have ht1:(i:ℚ)/m₀ < 1:=by rw[div_lt_one hm0'];exact_mod_cast hi'.2
  have h:=g4 hk hM hc hDW ms H hD ht1
  have e:(((i:ℚ)/m₀:ℚ):Z)=(i:Z)/m₀:=by push_cast;rfl
  rw[e] at h;exact h
 have hR:∀ i∈Finset.Ico 1 m₀,volume (Ioo ((i:Z)/m₀) 1 \
   {p | ∃ lo hi,lo < p/\p < hi/\Rgt S x a ((i:Z)/m₀) lo hi})=0:= by
  intro i hi;have hi':=Finset.mem_Ico.mp hi
  have ht0:0 < (i:ℚ)/m₀:=by
   have:(0:ℚ) < i:=by exact_mod_cast hi'.1
   positivity
  have h:=gZ hk hM hc hDW ms H hD ht0
  have e:(((i:ℚ)/m₀:ℚ):Z)=(i:Z)/m₀:=by push_cast;rfl
  rw[e] at h;exact h
 obtain ⟨r,hr,ya⟩:=eI hm₀ (Lft:=Lft S x a) (Rgt:=Rgt S x a)
  (fun _ _ _ _ _ h h1 h2=>jZ h h1 h2) (fun _ _ _ _ _ h h1 h2=>jW h h1 h2)
  hL hR (δ:=1/(384*((k-3:ℕ):Z)*M))
  (one_div_pos.mpr (mul_pos (mul_pos (by norm_num) hK) qz))
 exact dZ hk hM ms hD.1 hr hm0d.ge ya
end AtomlessBlock
theorem eQ {k M:ℕ} (hk:4<=k) (hM:1<=M) (S:FSeq k M)
  (x:ℕ->Pt →ᵃ[Z] Z) (ms:∀ n,Set.InjOn (x n) (S.P n)) :
  ∃ (c:Z) (φ:ℕ->ℕ) (α β:ℕ->Z) (a:PM Z)
   (hB:∀ n,(bD (S.P (φ n)) (x (φ n)) (α n) (β n)).Nonempty),
   0 < c/\StrictMono φ/\(∀ n,α n < β n)/\
   (∀ n,∃ p∈S.P (φ n),x (φ n) p=α n)/\(∀ n,∃ p∈S.P (φ n),x (φ n) p=β n)/\
   (∀ n,c*(S.P (φ n)).card<=(bD (S.P (φ n)) (x (φ n)) (α n) (β n)).card)/\
   Tendsto (fun n=>ac (fun p=>(x (φ n) p-α n)/(β n-α n))
    (bD (S.P (φ n)) (x (φ n)) (α n) (β n)) (hB n)) atTop (𝓝 a)/\
   bG (a:Measure Z):=
 AtomlessBlock.blockConclusion_of_injOn hk hM S x ms
end BLBC
end
section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace BLBC
open scoped Classical
namespace AtMostOneAtom
noncomputable def dT (t:Z):Z:=t/(1 + |t|)
theorem aQ:Continuous dT:=
 continuous_id.div (Ze.add continuous_abs)
  (fun t=>(by positivity:(0:Z) < 1 + |t|).ne')
theorem go:Injective dT:=by
 intro t s h;simp only[dT] at h
 have ht:0 < 1 + |t|:=by positivity
 have hs:0 < 1 + |s|:=by positivity
 rw[div_eq_div_iff ht.ne' hs.ne'] at h
 rcases abs_cases t with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> rcases abs_cases s with ⟨h3,h4⟩ | ⟨h3,h4⟩ <;>
  rw[h1,h3] at h <;> nlinarith
theorem fh {a:PM Z} (h:bG (a:Measure Z)) :
  bG ((a.map aQ.measurable.aemeasurable:PM Z):Measure Z):= by
 intro t
 rw[ProbabilityMeasure.toMeasure_map _ _,
  Measure.map_apply aQ.measurable (Zd t)]
 rcases (dT ⁻¹' {t}).eq_empty_or_nonempty with h0 | ⟨s,hs⟩
 · rw[h0,measure_empty]
 · refine Za (fun s' hs'=>?_) (h s)
   exact go ((show dT s'=t from hs').trans (show dT s=t from hs).symm)
theorem dj {u:ℕ->Z} {a:Z} {b:ℕ->ℕ} (hψ:StrictMono b)
  (h:∀ n,|u n-a| < 1/((b n:Z)+1)):Tendsto u atTop (𝓝 a):= by
 refine Metric.tendsto_atTop.2 (fun ε hε=>?_);obtain ⟨K,hK⟩:=exists_nat_one_div_lt hε;refine ⟨K,fun n hn=>?_⟩;rw[Real.dist_eq]
 have hKn:(K:Z)<=b n:=by exact_mod_cast hn.trans (hψ.id_le n)
 calc |u n-a| < 1/((b n:Z)+1):=h n
   _<=1/((K:Z)+1):=one_div_le_one_div_of_le (by positivity) (by linarith)
   _ < ε:=hK
theorem fH (P:Z1 Pt) (x:Pt →ᵃ[Z] Z) {δ:Z} (hδ:0 < δ) :
  ∃ f:Pt →ᵃ[Z] Z,InjOn f P/\∀ p∈P,|f p-x p|<=δ:= by
 obtain ⟨t,ht⟩:=bl P;obtain ⟨C,hC⟩:∃ C:Z,C=∑ p∈P,|lin t p| + 1:=⟨_,rfl⟩
 have hCpos:0 < C:=by rw[hC];positivity
 have hCge:∀ p∈P,|lin t p|<=C:=fun p hp=>by
  have:=single_le_sum (f:=fun p=>|lin t p|) (fun q _=>abs_nonneg _) hp;linarith
 obtain ⟨a,⟨hη0,hηδ⟩,hηbad⟩:=Set.Infinite.exists_notMem_finset
  (Set.Ioo_infinite (show (0:Z) < δ/C by positivity))
   ((P×ˢ P).image (fun pq=>(x pq.2-x pq.1)/(lin t pq.1-lin t pq.2)))
 have hf:∀ p,(x+a • (lin t).toAffineMap) p=x p+a*lin t p:=fun p=>by simp[AffineMap.coe_add,AffineMap.coe_smul]
 refine ⟨x+a • (lin t).toAffineMap,fun p hp q hq hpq=>?_,fun p hp=>?_⟩
 · rw[hf,hf] at hpq
   by_contra k5
   have hl:lin t p-lin t q≠0:=sub_ne_zero.mpr (fun h=>k5 (ht hp hq h))
   apply hηbad
   refine Finset.mem_image.mpr ⟨(p,q),mem_product.mpr ⟨hp,hq⟩,?_⟩;simp only;rw[div_eq_iff hl]
   linear_combination (-1:Z)*hpq
 · rw[hf,add_sub_cancel_left,abs_mul,abs_of_pos hη0]
   rw[lt_div_iff₀ hCpos] at hηδ;nlinarith [hCge p hp]
theorem dc {P:ℕ->Z1 Pt} {hP:∀ n,(P n).Nonempty}
  {x f:ℕ->Pt->Z} {a:PM Z}
  (w6:Tendsto (fun n=>ac (x n) (P n) (hP n)) atTop (𝓝 a))
  (hclose:∀ n,∀ p∈P n,|f n p-x n p|<=1/((n:Z)+1)) {z:Z}
  (hz:0 < (a:Measure Z) {z}) {r:Z} (hr:0 < r) :
  ∀ᶠ n in atTop,((a:Measure Z) {z}).toReal/2*(P n).card<=
   aa (f n) (P n) (ball z r):= by
 have x1:0 < ((a:Measure Z) {z}).toReal:=toReal_pos hz.ne' (Z7 _ _)
 have mu:((a:Measure Z) {z}).toReal/2 <
   ((a:Measure Z) (ball z (r/2))).toReal:= by
  have:((a:Measure Z) {z}).toReal<=((a:Measure Z) (ball z (r/2))).toReal:=
   toReal_mono (Z7 _ _)
    (Zb (singleton_subset_iff.mpr (mem_ball_self (by linarith))))
  linarith
 filter_upwards [ad w6 isOpen_ball mu,
  cp (e:=1) (show 0 < r/2 by linarith)] with n hn hn'
 refine hn.le.trans ?_
 exact_mod_cast bM (fun p hp hpz=>⟨hp,by
  simp only[mem_ball,Real.dist_eq] at hpz ⊢;have:=hclose n p hp
  calc |f n p-z|<=|f n p-x n p| + |x n p-z|:=abs_sub_le _ _ _
    _ < r:=by linarith⟩)
set_option maxHeartbeats 1000000 in
theorem gO {k M:ℕ} (hk:4<=k) (hM:1<=M) (S:FSeq k M) {N:ℕ->ℕ}
  (hN:StrictMono N) (F:ℕ->Pt →ᵃ[Z] Z) (B:ℕ->Z1 Pt) (v5:∀ n,B n⊆S.P (N n))
  (hB:∀ n,(B n).Nonempty) (α β:ℕ->Z) (hαβ:∀ n,α n < β n)
  (hBαβ:∀ n,∀ p∈B n,α n<=F n p/\F n p<=β n)
  (hαm:∀ n,∃ p∈S.P (N n),F n p=α n) (hβm:∀ n,∃ p∈S.P (N n),F n p=β n)
  {c:Z} (hc:0 < c) (kh:∀ n,c*(S.P (N n)).card<=(B n).card)
  {νB:PM Z}
  (hlimB:Tendsto (fun n=>ac (fun p=>(F n p-α n)/(β n-α n)) (B n) (hB n))
   atTop (𝓝 νB)) (hνB:bG (νB:Measure Z))
  {a b cb:Z} (vz:a < b) (hcb:0 < cb)
  (hα:Tendsto α atTop (𝓝 a)) (hd:Tendsto (fun n=>β n-α n) atTop (𝓝 0))
  (hb:∀ n,cb*(S.P (N n)).card<=
   aa (F n) (S.P (N n)) (ball b ((b-a)/4))) :
  False:= by
 have hdpos:∀ n,0 < β n-α n:=fun n=>sub_pos.mpr (hαβ n)
 have hT:∀ n,∃ T:Pt ≃ᵃ[Z] Pt,∀ z,(T z).1=F n z-α n:=by
  intro n;obtain ⟨p,-,hp⟩:=hαm n;obtain ⟨q,-,hq⟩:=hβm n
  obtain ⟨T,hT⟩:=bq (F n) (p:=p) (q:=q)
   (by rw[hp,hq];exact(hαβ n).ne)
  refine ⟨T.trans (constVAdd Z Pt ((-α n,0):Pt)),fun z=>?_⟩
  simp only[AffineEquiv.trans_apply,constVAdd_apply,vadd_eq_add,Prod.fst_add,
   hT]
  ring
 choose T hT using hT
 have hPsi:∀ n,∃ h:Pt->Pt,ao (Psi (β n-α n)) h (cw (β n-α n)) cW:=
  fun n=>df (hdpos n)
 choose mq e using hPsi
 obtain ⟨V,hVdef⟩:∃ V:ℕ->Z1 Pt,
   V=fun n=>(S.P (N n)).filter (fun p=>α n<=F n p):=⟨_,rfl⟩
 have hVmem:∀ n p,p∈V n↔p∈S.P (N n)/\α n<=F n p:=fun n p=>by rw[hVdef];simp only[mem_filter]
 have hVP:∀ n,V n⊆S.P (N n):=fun n p hp=>((hVmem n p).1 hp).1;have hBV:∀ n,B n⊆V n:=fun n p hp=>(hVmem n p).2 ⟨v5 n hp,(hBαβ n p hp).1⟩
 have hVisl:∀ n,IsIsland (S.P (N n)) (V n):=fun n=>by
  rw[hVdef];exact(aF _).inter_convex ((convex_Ici (α n)).affine_preimage (F n))
 have hTV:∀ n,∀ p∈V n,T n p∈cw (β n-α n):=fun n p hp=>by
  have h1:=((hVmem n p).1 hp).2;have h2:=hdpos n
  show-(β n-α n) < (T n p).1
  rw[hT];linarith
 have hGinj:∀ n,InjOn (fun p=>Psi (β n-α n) (T n p)) (V n):=fun n p hp q hq h=>
  (T n).injective ((e n).injOn (hTV n p hp) (hTV n q hq) h)
 obtain ⟨Q,hQdef⟩:∃ Q:ℕ->Z1 Pt,
   Q=fun n=>(V n).image (fun p=>Psi (β n-α n) (T n p)):=⟨_,rfl⟩
 have hQF:∀ n,InF k M (Q n):=fun n=>by
  have h1:InF k M ((V n).image (T n)):=
   aB (T n) ((S.inF (N n)).island (hVisl n))
  have h2:=(e n).inF_image (P:=(V n).image (T n)) (fun z hz=>by
   obtain ⟨p,hp,rfl⟩:=Z5 hz;exact hTV n p hp) h1
  rw[Finset.image_image] at h2;rw[hQdef];exact h2
 have hQcard:∀ n,(Q n).card=(V n).card:=fun n=>by rw[hQdef];exact Finset.card_image_of_injOn (hGinj n)
 have hBcardQ:∀ n,(B n).card<=(Q n).card:=fun n=>by rw[hQcard];exact Z2 (hBV n)
 have hQcardP:∀ n,(Q n).card<=(S.P (N n)).card:=fun n=>by rw[hQcard];exact Z2 (hVP n)
 let SQ:FSeq k M:=FSeq.ofDominating S hN Q hQF hc
  (fun n=>(kh n).trans (by exact_mod_cast hBcardQ n))
 have hQne:∀ n,(Q n).Nonempty:=SQ.nonempty
 have hX:∀ n,∀ p,(Psi (β n-α n) (T n p)).1 =
   (F n p-α n)/(F n p-α n+(β n-α n)):=fun n p=>by
  simp only[Psi,hT]
 have hXmem:∀ n,∀ q∈Q n,q.1∈Icc (0:Z) 1:=fun n q hq=>by
  rw[hQdef] at hq;obtain ⟨p,hp,rfl⟩:=Z5 hq;rw[hX n p];have h0:=((hVmem n p).1 hp).2;have hd0:=hdpos n;constructor
  · exact div_nonneg (by linarith) (by linarith)
  · rw[div_le_one (by linarith)];linarith
 obtain ⟨χ,μ,hχ,hlimQ⟩:=ah (fun _=>Prod.fst) Q hQne
  isCompact_Icc hXmem
 obtain ⟨Bi,hBidef⟩:∃ Bi:ℕ->Z1 Pt,
   Bi=fun n=>(B n).image (fun p=>Psi (β n-α n) (T n p)):=⟨_,rfl⟩
 have hBiQ:∀ n,Bi n⊆Q n:=fun n=>by rw[hBidef,hQdef];exact image_subset_image (hBV n)
 have hBine:∀ n,(Bi n).Nonempty:=fun n=>by rw[hBidef];exact(hB n).image _
 have hBicard:∀ n,(Bi n).card=(B n).card:=fun n=>by rw[hBidef];exact Finset.card_image_of_injOn ((hGinj n).mono (hBV n))
 have hratio_mem:∀ n,((Bi (χ n)).card:Z)/(Q (χ n)).card∈Icc (0:Z) 1:=fun n=>by
  have hQpos:(0:Z) < (Q (χ n)).card:=by exact_mod_cast (hQne _).card_pos
  refine ⟨by positivity,?_⟩
  rw[div_le_one hQpos];exact_mod_cast Z2 (hBiQ _)
 obtain ⟨β',-,χ2,hχ2,hratio⟩:=isCompact_Icc.tendsto_subseq hratio_mem
 have hβ'pos:c<=β':=by
  refine ge_of_tendsto hratio (Eventually.of_forall (fun n=>?_))
  have hQpos:(0:Z) < (Q (χ (χ2 n))).card:=by exact_mod_cast (hQne _).card_pos
  simp only[Function.comp_apply];rw[le_div_iff₀ hQpos,hBicard]
  calc c*((Q (χ (χ2 n))).card:Z)<=c*(S.P (N (χ (χ2 n)))).card:=
        Z8 (by exact_mod_cast hQcardP _) hc.le
    _<=_:=kh _
 have hBieq:∀ m,ac Prod.fst (Bi m) (hBine m) =
   ac (dT ∘ fun p=>(F m p-α m)/(β m-α m)) (B m) (hB m):= by
  intro m
  have key:∀ (X:Z1 Pt) (hXne:X.Nonempty),
    X=(B m).image (fun p=>Psi (β m-α m) (T m p))->
    ac Prod.fst X hXne =
     ac (dT ∘ fun p=>(F m p-α m)/(β m-α m)) (B m) (hB m):= by
   rintro X hXne rfl
   refine(aH _ ((hGinj m).mono (hBV m)) (hB m) hXne).trans
    (gd (fun p hp=>?_) (hB m))
   simp only[Function.comp_apply,dT];rw[hX m p]
   have h0:0<=F m p-α m:=by linarith [(hBαβ m p hp).1]
   have hdm:=hdpos m;have hz0:0<=(F m p-α m)/(β m-α m):=div_nonneg h0 hdm.le;rw[abs_of_nonneg hz0];field_simp;ring
  exact key _ _ (by rw[hBidef])
 have h0:Tendsto (fun n=>ac
   (fun p=>(F (χ (χ2 n)) p-α (χ (χ2 n)))/(β (χ (χ2 n))-α (χ (χ2 n))))
   (B (χ (χ2 n))) (hB (χ (χ2 n)))) atTop (𝓝 νB):=
  hlimB.comp (hχ.comp hχ2).tendsto_atTop
 have hWlim:Tendsto (fun n=>ac Prod.fst (Bi (χ (χ2 n))) (hBine _)) atTop
   (𝓝 (νB.map aQ.measurable.aemeasurable)):=
  (ax h0 aQ).congr (fun n=>(hBieq _).symm)
 have hPlim:Tendsto (fun n=>ac Prod.fst (Q (χ (χ2 n))) (hQne _)) atTop (𝓝 μ):=
  hlimQ.comp hχ2.tendsto_atTop
 have hdom:∀ E:Set Z,MeasurableSet E->
   β'*(((νB.map aQ.measurable.aemeasurable:PM Z):Measure Z) E).toReal<=
    ((μ:Measure Z) E).toReal:=fun E hE=>
  bN (f:=fun _=>Prod.fst) (W:=fun n=>Bi (χ (χ2 n)))
   (P:=fun n=>Q (χ (χ2 n))) (fun n=>hBiQ _) hWlim hPlim hratio hE
 have hnotPA:¬ av (μ:Measure Z):=by
  intro hpa
  set g:PM Z:=νB.map aQ.measurable.aemeasurable with hρ
  have hρat:bG (g:Measure Z):=fh hνB
  set C:={z:Z | (μ:Measure Z) {z}=0} with hC
  have hCm:MeasurableSet C:=ak _
  have hμC:(μ:Measure Z) C=0:=by
   unfold av o at hpa;rw[<-Measure.restrict_eq_zero];exact hpa
  have h1:=hdom C hCm;rw[hμC,toReal_zero] at h1
  have hρC:(g:Measure Z) C=0:=by
   have h2:((g:Measure Z) C).toReal=0:=
    le_antisymm (by nlinarith [toReal_nonneg (a:=(g:Measure Z) C)])
     toReal_nonneg
   exact((toReal_eq_zero_iff _).mp h2).resolve_right (Z7 _ _)
  have hCc:Cᶜ.Countable:=by
   have:Cᶜ={z | 0 < (μ:Measure Z) {z}}:= by ext z;simp[hC,pos_iff_ne_zero]
   rw[this]
   exact Measure.countable_meas_pos_of_disjoint_iUnion (fun z=>Zd z)
    (fun x y kq=>Set.disjoint_singleton.mpr kq)
  have:NullSingletonClass (g:Measure Z):=⟨hρat⟩;have hρCc:(g:Measure Z) Cᶜ=0:=hCc.measure_zero _
  have h3:(g:Measure Z) univ<=(g:Measure Z) C+(g:Measure Z) Cᶜ:=by rw[<-union_compl_self C];exact measure_union_le _ _
  rw[hρC,hρCc,measure_univ] at h3;simp at h3
 have hev1:∀ δ>0,∀ᶠ n in atTop,
   cb*(Q n).card<=aa Prod.fst (Q n) (closedBall 1 δ):= by
  intro δ hδ
  have hα':∀ᶠ n in atTop,|α n-a| < (b-a)/4:=by
   have:=(Metric.tendsto_nhds.mp hα) ((b-a)/4) (by linarith)
   simpa[Real.dist_eq] using this
  have hd':∀ᶠ n in atTop,β n-α n<=δ*((b-a)/2):=
   hd.eventually (eventually_le_nhds (by nlinarith))
  filter_upwards [hα',hd'] with n xf xg
  rw[hQdef];simp only;rw[Finset.card_image_of_injOn (hGinj n),bT _ (hGinj n)]
  calc cb*((V n).card:Z)<=cb*(S.P (N n)).card:=
        Z8 (by exact_mod_cast Z2 (hVP n)) hcb.le
    _<=aa (F n) (S.P (N n)) (ball b ((b-a)/4)):=hb n
    _<=_:= by
      refine Nat.cast_le.mpr (bM (fun p hp hpb=>?_));simp only[mem_ball,Real.dist_eq] at hpb;rw[abs_lt] at hpb xf
      have hu:(b-a)/2 < F n p-α n:=by linarith
      refine ⟨(hVmem n p).2 ⟨hp,by linarith⟩,?_⟩
      simp only[Function.comp_apply,mem_closedBall,Real.dist_eq];rw[hX n p];have hd0:=hdpos n
      have hud:0 < F n p-α n+(β n-α n):=by linarith
      have:(F n p-α n)/(F n p-α n+(β n-α n))-1 =
          -((β n-α n)/(F n p-α n+(β n-α n))):= by
        field_simp;ring
      rw[this,abs_neg,abs_of_nonneg (div_nonneg hd0.le hud.le),div_le_iff₀ hud];nlinarith
 have hμ1:0 < (μ:Measure Z) {1}:=
  ct (f:=fun _=>Prod.fst) (P:=fun n=>Q (χ n)) hlimQ hcb
   (fun δ hδ=>hχ.tendsto_atTop.eventually (hev1 δ hδ))
 have hlimQ':Tendsto (fun n=>ac ((fun _:ℕ=>(AffineMap.fst:Pt →ᵃ[Z] Z)) n)
   ((SQ.comp χ hχ).P n) ((SQ.comp χ hχ).nonempty n)) atTop (𝓝 μ):=hlimQ
 rcases c7 hk hM (SQ.comp χ hχ) (fun _=>AffineMap.fst) 1
   (fun n q hq=>by
    have:=hXmem (χ n) q hq
    exact ⟨by simp;linarith [this.1],by simpa using this.2⟩) hlimQ' with hpa | hal
 · exact hnotPA hpa
 · exact hμ1.ne' (hal 1)
theorem da {k M:ℕ} (hk:4<=k) (hM:1<=M) (S:FSeq k M)
  (f:ℕ->Pt →ᵃ[Z] Z) (ms:∀ n,InjOn (f n) (S.P n)) {a b ca cb:Z} (vz:a < b)
  (hca:0 < ca) (hcb:0 < cb)
  (ha:∀ r>0,∀ᶠ n in atTop,ca*(S.P n).card<=aa (f n) (S.P n) (ball a r))
  (hb:∀ᶠ n in atTop,
   cb*(S.P n).card<=aa (f n) (S.P n) (ball b ((b-a)/4))):False:= by
 have wc:∀ m:ℕ,∀ᶠ n in atTop,
   ca*(S.P n).card<=aa (f n) (S.P n) (ball a (1/((m:Z)+1)))/\
   cb*(S.P n).card<=aa (f n) (S.P n) (ball b ((b-a)/4)):=
  fun m=>(ha _ (by positivity)).and hb
 obtain ⟨φ,hφ,hφP⟩:=Filter.extraction_forall_of_eventually wc
 obtain ⟨W,hWdef⟩:∃ W:ℕ->Z1 Pt,W=fun m=>
   (S.P (φ m)).filter (fun p=>f (φ m) p∈ball a (1/((m:Z)+1))):=⟨_,rfl⟩
 have hWmem:∀ m p,p∈W m↔p∈S.P (φ m)/\|f (φ m) p-a| < 1/((m:Z)+1):=by intro m p;rw[hWdef];simp only[mem_filter,mem_ball,Real.dist_eq]
 have hWP:∀ m,W m⊆S.P (φ m):=fun m p hp=>((hWmem m p).1 hp).1
 have hWcard:∀ m,ca*(S.P (φ m)).card<=(W m).card:=fun m=>by
  have:=(hφP m).1;rw[aX] at this;rw[hWdef];exact this
 have hWisl:∀ m,IsIsland (S.P (φ m)) (W m):=fun m=>by
  rw[hWdef];exact(aF _).inter_convex ((convex_ball a _).affine_preimage (f (φ m)))
 have hWF:∀ m,InF k M (W m):=fun m=>(S.inF (φ m)).island (hWisl m)
 let SW:FSeq k M:=FSeq.ofDominating S hφ W hWF hca hWcard
 have hinjW:∀ m,InjOn (f (φ m)) (SW.P m):=fun m=>(ms (φ m)).mono (hWP m)
 obtain ⟨c,e,α,β,νB,hB,hc,hψ,hαβ,hαm,hβm,kh,hlimB,hνB⟩:=
  eQ hk hM SW (fun m=>f (φ m)) hinjW
 have hBmem:∀ n p,p∈bD (W (e n)) (f (φ (e n))) (α n) (β n)↔
   p∈W (e n)/\α n<=f (φ (e n)) p/\f (φ (e n)) p<=β n:= by
  intro n p;simp only[bD,mem_filter]
 have hαa:∀ n,|α n-a| < 1/((e n:Z)+1):=fun n=>by
  obtain ⟨p,hp,hpα⟩:=hαm n;have hpα':f (φ (e n)) p=α n:=hpα;rw[<-hpα'];exact((hWmem (e n) p).1 hp).2
 have hβa:∀ n,|β n-a| < 1/((e n:Z)+1):=fun n=>by
  obtain ⟨p,hp,hpβ⟩:=hβm n;have hpβ':f (φ (e n)) p=β n:=hpβ;rw[<-hpβ'];exact((hWmem (e n) p).1 hp).2
 have hα:=dj hψ hαa
 have hd:Tendsto (fun n=>β n-α n) atTop (𝓝 0):=by simpa using (dj hψ hβa).sub hα
 refine gO hk hM S (hφ.comp hψ) (fun n=>f (φ (e n)))
  (fun n=>bD (W (e n)) (f (φ (e n))) (α n) (β n))
  (fun n p hp=>hWP _ ((hBmem n p).1 hp).1) hB α β hαβ
  (fun n p hp=>((hBmem n p).1 hp).2)
  (fun n=>let ⟨p,hp,h⟩:=hαm n;⟨p,hWP _ hp,h⟩)
  (fun n=>let ⟨p,hp,h⟩:=hβm n;⟨p,hWP _ hp,h⟩)
  (c:=c*ca) (by positivity) (fun n=>?_) hlimB hνB vz hcb hα hd
  (fun n=>(hφP (e n)).2)
 calc c*ca*((S.P (φ (e n))).card:Z)=c*(ca*(S.P (φ (e n))).card):=by ring
   _<=c*(W (e n)).card:=Z8 (hWcard (e n)) hc.le
   _<=_:=kh n
end AtMostOneAtom
open AtMostOneAtom
theorem gB {k M:ℕ} (hk:4<=k) (hM:1<=M) (S:FSeq k M)
  (x:ℕ->Pt →ᵃ[Z] Z) {c:PM Z}
  (w6:Tendsto (fun n=>ac (x n) (S.P n) (S.nonempty n)) atTop (𝓝 c))
  (a b:Z) (ha:0 < (c:Measure Z) {a}) (hb:0 < (c:Measure Z) {b}):a=b:= by
 by_contra k5
 have hf:∀ n,∃ f:Pt →ᵃ[Z] Z,
   InjOn f (S.P n)/\∀ p∈S.P n,|f p-x n p|<=1/((n:Z)+1):=
  fun n=>fH (S.P n) (x n) (by positivity)
 choose f hfinj hfclose using hf
 have key:∀ z,0 < (c:Measure Z) {z}->∀ r>0,∀ᶠ n in atTop,
   ((c:Measure Z) {z}).toReal/2*(S.P n).card<=aa (f n) (S.P n) (ball z r):=
  fun z hz r hr=>dc (x:=fun n=>x n) (f:=fun n=>f n) w6
   hfclose hz hr
 have mv:∀ z,0 < (c:Measure Z) {z}->0 < ((c:Measure Z) {z}).toReal/2:=
  fun z hz=>by
   have:=toReal_pos hz.ne' (Z7 _ _);positivity
 rcases lt_or_gt_of_ne k5 with h | h
 · exact da hk hM S f hfinj h (mv a ha) (mv b hb) (key a ha)
    (key b hb _ (by linarith))
 · exact da hk hM S f hfinj h (mv b hb) (mv a ha) (key b hb)
    (key a ha _ (by linarith))
end BLBC
end
section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace BLBC
open scoped Classical
namespace StripGap
theorem jB {μ:Measure Z} {a b t:Z} (ha:aj μ a) (hb:aj μ b)
  (hat:a<=t) (htb:t<=b) (ht:¬ aj μ t) :
  ∃ a' b',a' < b'/\aj μ a'/\aj μ b'/\∀ z∈Ioo a' b',¬ aj μ z:= by
 set T:={z | aj μ z} with hTdef
 have hT:IsClosed T:=dx μ;have hne1:(T∩Icc a t).Nonempty:=⟨a,ha,le_refl a,hat⟩;have hne2:(T∩Icc t b).Nonempty:=⟨b,hb,htb,le_refl b⟩;have hbdd1:BddAbove (T∩Icc a t):=⟨t,fun z hz=>hz.2.2⟩;have hbdd2:BddBelow (T∩Icc t b):=⟨t,fun z hz=>hz.2.1⟩;have hm1:=(hT.inter isClosed_Icc).csSup_mem hne1 hbdd1;have hm2:=(hT.inter isClosed_Icc).csInf_mem hne2 hbdd2
 have hne1t:sSup (T∩Icc a t)≠t:=by intro h;apply ht;have:=hm1.1;rw[h] at this;exact this
 have hne2t:sInf (T∩Icc t b)≠t:=by intro h;apply ht;have:=hm2.1;rw[h] at this;exact this
 refine ⟨sSup (T∩Icc a t),sInf (T∩Icc t b),
  (lt_of_le_of_ne hm1.2.2 hne1t).trans (lt_of_le_of_ne hm2.2.1 (Ne.symm hne2t)),
  hm1.1,hm2.1,?_⟩
 intro z hz hzT;rcases le_or_gt z t with hzt | hzt
 · have:z<=sSup (T∩Icc a t):=le_csSup hbdd1 ⟨hzT,hm1.2.1.trans hz.1.le,hzt⟩
   linarith [hz.1]
 · have:sInf (T∩Icc t b)<=z:=csInf_le hbdd2 ⟨hzT,hzt.le,hz.2.le.trans hm2.2.2⟩
   linarith [hz.2]
theorem fl (P:Z1 Pt) (x:Pt →ᵃ[Z] Z) :
  ∃ f:Pt →ᵃ[Z] Z,InjOn f P/\∀ p∈P,∀ q∈P,x p < x q->f p < f q:= by
 obtain ⟨t,ht⟩:=bl P
 have wc:∀ᶠ a in 𝓝 (0:Z),∀ pq∈P×ˢ P,
   x pq.1 < x pq.2->x pq.1+a*lin t pq.1 < x pq.2+a*lin t pq.2:= by
  rw[eventually_all_finset];intro pq _
  by_cases mu:x pq.1 < x pq.2
  · have hc:Tendsto (fun a:Z=>x pq.2+a*lin t pq.2-(x pq.1+a*lin t pq.1))
      (𝓝 0) (𝓝 (x pq.2-x pq.1)):=
     (by fun_prop:Continuous
      (fun a:Z=>x pq.2+a*lin t pq.2-(x pq.1+a*lin t pq.1))).tendsto' 0 _
      (by simp)
    filter_upwards [hc.eventually_const_lt (sub_pos.mpr mu)] with a hη _
    linarith
  · exact Eventually.of_forall (fun _ h=>absurd h mu)
 obtain ⟨a,hη,hη0⟩:=((wc.filter_mono nhdsWithin_le_nhds).and
  (self_mem_nhdsWithin:Ioi (0:Z)∈𝓝[>] 0)).exists
 have hη0':0 < a:=hη0
 have hf:∀ p,(x+a • (lin t).toAffineMap) p=x p+a*lin t p:=fun p=>by simp[AffineMap.coe_add,AffineMap.coe_smul]
 refine ⟨x+a • (lin t).toAffineMap,fun p hp q hq hpq=>?_,fun p hp q hq mu=>?_⟩
 · rw[hf,hf] at hpq
   rcases lt_trichotomy (x p) (x q) with h | h | h
   · have:=hη (p,q) (mem_product.mpr ⟨hp,hq⟩) h
     simp only at this;linarith
   · have:a*lin t p=a*lin t q:=by linarith
     exact ht hp hq (mul_left_cancel₀ hη0'.ne' this)
   · have:=hη (q,p) (mem_product.mpr ⟨hq,hp⟩) h
     simp only at this;linarith
 · rw[hf,hf]
   exact hη (p,q) (mem_product.mpr ⟨hp,hq⟩) mu
theorem bF {W:Z1 Pt} {f:Pt->Z} (hf:InjOn f W) {m:ℕ} (hm1:1<=m)
  (hm:m<=W.card):∃ r∈W,(W.filter (fun p=>f p<=f r)).card=m:= by
 obtain ⟨S,hSW,hSc,hS⟩:=aK hf hm
 have k5:S.Nonempty:=by rw[<-Finset.card_pos];omega
 obtain ⟨r,hr,hmax⟩:=S.exists_max_image f k5;refine ⟨r,hSW hr,?_⟩;rw[<-hSc];congr 1;ext p;simp only[mem_filter];constructor
 · rintro ⟨mj,hpr⟩
   by_contra hpS
   have:=hS r hr p (Finset.mem_sdiff.mpr ⟨mj,hpS⟩);linarith
 · intro hpS
   exact ⟨hSW hpS,hmax p hpS⟩
theorem fK {W:Z1 Pt} {f:Pt->Z} (hf:InjOn f W) {m:ℕ} (hm1:1<=m)
  (hm:m<=W.card):∃ r∈W,(W.filter (fun p=>f r<=f p)).card=m:= by
 have hf':InjOn (fun p=>-f p) W:=fun p hp q hq h=>hf hp hq (neg_inj.mp h);obtain ⟨r,hr,hc⟩:=bF hf' hm1 hm;refine ⟨r,hr,?_⟩
 simpa using hc
theorem f9 (P:Z1 Pt) (x:Pt →ᵃ[Z] Z) {a b ε:Z} (vz:a+ε<=b-ε)
  {m:ℕ} (hm1:1<=m) (hma:m<=aa x P (ball a ε))
  (hmb:m<=aa x P (ball b ε)) :
  ∃ Q:Z1 Pt,IsIsland P Q/\m<=aa x Q (ball a ε)/\
   m<=aa x Q (ball b ε)/\
   Q.card<=2*m+aa x P (Icc (a+ε) (b-ε)):= by
 obtain ⟨f,hfinj,hfmono⟩:=fl P x
 have hsubA:((P.filter (fun p=>x p∈ball a ε):Z1 Pt):Set Pt)⊆P:=
  coe_subset.mpr (filter_subset _ _)
 have hsubB:((P.filter (fun p=>x p∈ball b ε):Z1 Pt):Set Pt)⊆P:=
  coe_subset.mpr (filter_subset _ _)
 obtain ⟨q₀,hq0,hqc⟩:=fK (hfinj.mono hsubA) hm1 hma;obtain ⟨r₀,hr0,hrc⟩:=bF (hfinj.mono hsubB) hm1 hmb;obtain ⟨hq0P,hq0x⟩:=Z3 hq0;obtain ⟨hr0P,hr0x⟩:=Z3 hr0;rw[Real.ball_eq_Ioo,mem_Ioo] at hq0x hr0x
 set D:Set Pt:=f ⁻¹' Icc (f q₀) (f r₀) with hD
 have hmemQ:∀ p,p∈P.filter (·∈D)↔p∈P/\f q₀<=f p/\f p<=f r₀:=by
  intro p;rw[mem_filter,hD,mem_preimage,mem_Icc]
 refine ⟨P.filter (·∈D),(aF P).inter_convex ((convex_Icc _ _).affine_preimage f),
  ?_,?_,?_⟩
 · rw[<-hqc]
   refine Z2 (fun p hp=>?_);obtain ⟨hpA,hpf⟩:=Z3 hp;obtain ⟨qc,hpx⟩:=Z3 hpA;have hpx':=hpx;rw[Real.ball_eq_Ioo,mem_Ioo] at hpx';refine Z4 ⟨(hmemQ p).mpr ⟨qc,hpf,?_⟩,hpx⟩
   exact(hfmono p qc r₀ hr0P (by linarith)).le
 · rw[<-hrc]
   refine Z2 (fun p hp=>?_);obtain ⟨hpB,hpf⟩:=Z3 hp;obtain ⟨qc,hpx⟩:=Z3 hpB;have hpx':=hpx;rw[Real.ball_eq_Ioo,mem_Ioo] at hpx';refine Z4 ⟨(hmemQ p).mpr ⟨qc,?_,hpf⟩,hpx⟩
   exact(hfmono q₀ hq0P p qc (by linarith)).le
 · have kk:P.filter (·∈D)⊆
     ((P.filter (fun p=>x p∈ball a ε)).filter (fun p=>f q₀<=f p)∪
      P.filter (fun p=>x p∈Icc (a+ε) (b-ε)))∪
     (P.filter (fun p=>x p∈ball b ε)).filter (fun p=>f p<=f r₀):= by
    intro p hp;obtain ⟨qc,hp1,hp2⟩:=(hmemQ p).mp hp
    have hlo:a-ε < x p:=by
     by_contra h
     have:=hfmono p qc q₀ hq0P (by linarith)
     linarith
    have hhi:x p < b+ε:=by
     by_contra h
     have:=hfmono r₀ hr0P p qc (by linarith)
     linarith
    simp only[Finset.mem_union,mem_filter,Real.ball_eq_Ioo,mem_Ioo,mem_Icc]
    by_cases h1:x p < a+ε
    · exact Or.inl (Or.inl ⟨⟨qc,hlo,h1⟩,hp1⟩)
    · by_cases h2:x p<=b-ε
      · exact Or.inl (Or.inr ⟨qc,by linarith,h2⟩)
      · exact Or.inr ⟨⟨qc,by linarith,hhi⟩,hp2⟩
   refine(Z2 kk).trans ?_;refine(Finset.card_union_le _ _).trans ?_
   have:=Finset.card_union_le ((P.filter (fun p=>x p∈ball a ε)).filter
    (fun p=>f q₀<=f p)) (P.filter (fun p=>x p∈Icc (a+ε) (b-ε)))
   rw[aX];omega
theorem e8 (P:Z1 Pt) (s:Pt →ᵃ[Z] Z)
  (h1:1<=(P.filter (fun p=>s p < -1/2)).card)
  (mx:(P.filter (fun p=>s p < -1/2)).card<=(P.filter (fun p=>1/2 < s p)).card) :
  ∃ Q:Z1 Pt,IsIsland P Q/\P.filter (fun p=>s p < -1/2)⊆Q/\
   (P.filter (fun p=>s p < -1/2)).card<=(Q.filter (fun p=>1/2 < s p)).card/\
   Q.card<=2*(P.filter (fun p=>s p < -1/2)).card +
    (P.filter (fun p=>|s p|<=1/2)).card:= by
 obtain ⟨f,hfinj,hfmono⟩:=fl P s
 have hsubW:((P.filter (fun p=>1/2 < s p):Z1 Pt):Set Pt)⊆P:=
  coe_subset.mpr (filter_subset _ _)
 obtain ⟨r₀,hr0,hrc⟩:=bF (hfinj.mono hsubW) h1 mx;obtain ⟨hr0P,hr0s⟩:=Z3 hr0
 set D:Set Pt:=f ⁻¹' Iic (f r₀) with hD
 have hmemQ:∀ p,p∈P.filter (·∈D)↔p∈P/\f p<=f r₀:=by
  intro p;rw[mem_filter,hD,mem_preimage,mem_Iic]
 refine ⟨P.filter (·∈D),(aF P).inter_convex ((convex_Iic _).affine_preimage f),
  ?_,?_,?_⟩
 · intro p hp
   obtain ⟨qc,hps⟩:=Z3 hp
   exact(hmemQ p).mpr ⟨qc,(hfmono p qc r₀ hr0P (by linarith)).le⟩
 · conv_lhs=>rw[<-hrc]
   refine Z2 (fun p hp=>?_);obtain ⟨mj,hpf⟩:=Z3 hp;obtain ⟨qc,hps⟩:=Z3 mj;exact Z4 ⟨(hmemQ p).mpr ⟨qc,hpf⟩,hps⟩
 · have kk:P.filter (·∈D)⊆
     (P.filter (fun p=>s p < -1/2)∪P.filter (fun p=>|s p|<=1/2))∪
      (P.filter (fun p=>1/2 < s p)).filter (fun p=>f p<=f r₀):= by
    intro p hp;obtain ⟨qc,hpf⟩:=(hmemQ p).mp hp;simp only[Finset.mem_union,mem_filter]
    by_cases h1:s p < -1/2
    · exact Or.inl (Or.inl ⟨qc,h1⟩)
    · by_cases h2:|s p|<=1/2
      · exact Or.inl (Or.inr ⟨qc,h2⟩)
      · refine Or.inr ⟨⟨qc,?_⟩,hpf⟩
        rw[abs_le] at h2;push Not at h1
        by_contra h3
        exact h2 ⟨by linarith,not_lt.mp h3⟩
   refine(Z2 kk).trans ?_;refine(Finset.card_union_le _ _).trans ?_
   have:=Finset.card_union_le (P.filter (fun p=>s p < -1/2))
    (P.filter (fun p=>|s p|<=1/2))
   omega
theorem ew {u:Z} (hu:-3<=u):-3<=u/(u+4)/\u/(u+4)<=1:=by
 have h:0 < u+4:=by linarith
 constructor
 · rw[le_div_iff₀ h];linarith
 · rw[div_le_iff₀ h];linarith
theorem jO {u:Z} (hu:-3<=u) (hu':u < -1/2):u/(u+4)<=-1/7:=by
 have h:0 < u+4:=by linarith
 rw[div_le_iff₀ h];linarith
theorem jx {u:Z} (hu':1/2 < u):1/9<=u/(u+4):=by
 have h:0 < u+4:=by linarith
 rw[le_div_iff₀ h];linarith
theorem jX {u:Z} (hu:-3<=u) (h:u/(u+4)∈ball (0:Z) (1/10)) :
  |u|<=1/2:= by
 have h4:0 < u+4:=by linarith
 rw[Real.ball_eq_Ioo,mem_Ioo,zero_sub,zero_add] at h;obtain ⟨h1,h2⟩:=h;rw[lt_div_iff₀ h4] at h1;rw[div_lt_iff₀ h4] at h2;rw[abs_le];constructor <;> linarith
theorem i8 {k M:ℕ} (hk:4<=k) (hM:1<=M) (S:FSeq k M)
  (x:ℕ->Pt →ᵃ[Z] Z) (R:Z) (hR:∀ n,∀ p∈S.P n,x n p∈Icc (-R) R)
  {f:PM Z}
  (w6:Tendsto (fun n=>ac (x n) (S.P n) (S.nonempty n)) atTop (𝓝 f))
  {a b:Z} (vz:a < b) (ha:aj (f:Measure Z) a)
  (hb:aj (f:Measure Z) b) (hgap:∀ z∈Ioo a b,¬ aj (f:Measure Z) z) :
  False:= by
 set e:=(b-a)/4 with he
 have he0:0 < e:=by rw[he];linarith
 set ε:ℕ->Z:=fun j=>e/((j:Z)+1) with hεdef
 have hε0:∀ j,0 < ε j:=fun j=>by simp only[hεdef];positivity
 have hεe:∀ j,ε j<=e:=fun j=>by
  simp only[hεdef]
  rw[div_le_iff₀ (by positivity)]
  have:(0:Z)<=j:=Z6 j;nlinarith
 have hεab:∀ j,a+ε j<=b-ε j:=fun j=>by
  have:=hεe j;rw[he] at this;linarith
 have step:∀ j:ℕ,∃ n m:ℕ,j+1<=m/\m<=aa (x n) (S.P n) (ball a (ε j))/\
   m<=aa (x n) (S.P n) (ball b (ε j))/\
   aa (x n) (S.P n) (Icc (a+ε j) (b-ε j))<=m:= by
  intro j;have hpa:=toReal_pos (ha (ε j) (hε0 j)).ne' (Z7 _ _);have hpb:=toReal_pos (hb (ε j) (hε0 j)).ne' (Z7 _ _)
  set r:=min ((f:Measure Z) (ball a (ε j))).toReal
   ((f:Measure Z) (ball b (ε j))).toReal/2 with hr
  have mt:0 < r:=by rw[hr];exact half_pos (lt_min hpa hpb)
  have wu:r < ((f:Measure Z) (ball a (ε j))).toReal:=by
   rw[hr];linarith [min_le_left ((f:Measure Z) (ball a (ε j))).toReal
    ((f:Measure Z) (ball b (ε j))).toReal]
  have wv:r < ((f:Measure Z) (ball b (ε j))).toReal:=by
   rw[hr];linarith [min_le_right ((f:Measure Z) (ball a (ε j))).toReal
    ((f:Measure Z) (ball b (ε j))).toReal]
  have m0:((f:Measure Z) (Icc (a+ε j) (b-ε j))).toReal < r:=by
   rw[aC _ (fun z hz=>hgap z
    ⟨by linarith [hz.1,hε0 j],by linarith [hz.2,hε0 j]⟩)]
   simpa using mt
  have e1:=ad w6 isOpen_ball wu;have e2:=ad w6 isOpen_ball wv;have e3:=af w6 isClosed_Icc m0
  have e4:∀ᶠ n in atTop,((j:Z)+1)/r<=(S.P n).card:=
   (tendsto_natCast_atTop_atTop.comp S.card_tendsto).eventually_ge_atTop _
  obtain ⟨n,h1,h2,h3,h4⟩:=(e1.and (e2.and (e3.and e4))).exists;rw[div_le_iff₀ mt] at h4
  refine ⟨n,min (aa (x n) (S.P n) (ball a (ε j)))
   (aa (x n) (S.P n) (ball b (ε j))),?_,min_le_left _ _,min_le_right _ _,?_⟩
  · apply le_min
    · have:((j+1:ℕ):Z) < aa (x n) (S.P n) (ball a (ε j)):= by
       push_cast;linarith
      exact_mod_cast this.le
    · have:((j+1:ℕ):Z) < aa (x n) (S.P n) (ball b (ε j)):= by
       push_cast;linarith
      exact_mod_cast this.le
  · apply le_min
    · have:(aa (x n) (S.P n) (Icc (a+ε j) (b-ε j)):Z) <
        aa (x n) (S.P n) (ball a (ε j)):=by linarith
      exact_mod_cast this.le
    · have:(aa (x n) (S.P n) (Icc (a+ε j) (b-ε j)):Z) <
        aa (x n) (S.P n) (ball b (ε j)):=by linarith
      exact_mod_cast this.le
 choose n m hm1 hma hmb m0 using step
 have step2:∀ j,∃ Q:Z1 Pt,IsIsland (S.P (n j)) Q/\
   m j<=aa (x (n j)) Q (ball a (ε j))/\
   m j<=aa (x (n j)) Q (ball b (ε j))/\Q.card<=3*m j:= by
  intro j
  obtain ⟨Q,hQ,h1,h2,h3⟩:=f9 (S.P (n j)) (x (n j)) (hεab j)
   (by have:=hm1 j;omega) (hma j) (hmb j)
  exact ⟨Q,hQ,h1,h2,by have:=m0 j;omega⟩
 choose Q hQisl hQa hQb hQc using step2
 have hQcard:∀ j,j+1<=(Q j).card:=fun j=>by
  have:=hQa j;have:=ed (x (n j)) (Q j) (ball a (ε j));have:=hm1 j;omega
 have hQne:∀ j,(Q j).Nonempty:=fun j=>Finset.card_pos.mp (by have:=hQcard j;omega)
 have hQF:∀ j,InF k M (Q j):=fun j=>(S.inF (n j)).island (hQisl j)
 have hQR:∀ j,∀ p∈Q j,x (n j) p∈Icc (-R) R:=fun j p hp=>
  hR (n j) p ((hQisl j).1 hp)
 obtain ⟨φ,μ,hφ,hμ⟩:=ah (fun j=>⇑(x (n j))) Q hQne
  isCompact_Icc hQR
 let S':FSeq k M:=⟨fun j=>Q (φ j),fun j=>hQF (φ j),fun j=>hQne (φ j),
  tendsto_atTop_mono (fun j=>le_trans (hφ.id_le j) (by have:=hQcard (φ j);omega))
   tendsto_id⟩
 have hatom:∀ c,(c=a\/c=b)->0 < (μ:Measure Z) {c}:=by
  intro c hc
  refine ct hμ (c:=1/3) (by norm_num) (fun δ hδ=>?_)
  filter_upwards [hφ.tendsto_atTop.eventually (cp (e:=e) hδ)] with j hj
  have kk:ball c (ε (φ j))⊆closedBall c δ:=
   Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hj)
  have h1:=bI (x (n (φ j))) (Q (φ j)) kk
  have h2:m (φ j)<=aa (x (n (φ j))) (Q (φ j)) (ball c (ε (φ j))):=by
   rcases hc with rfl | rfl
   · exact hQa (φ j)
   · exact hQb (φ j)
  have h3:=hQc (φ j)
  have h4:((Q (φ j)).card:Z)<=
    3*aa (x (n (φ j))) (Q (φ j)) (closedBall c δ):= by
   exact_mod_cast (show (Q (φ j)).card<=3*aa (x (n (φ j))) (Q (φ j))
    (closedBall c δ) by omega)
  linarith
 exact vz.ne (gB hk hM S' (fun j=>x (n (φ j))) hμ a b
  (hatom a (Or.inl rfl)) (hatom b (Or.inr rfl)))
theorem fF {k M:ℕ} {P:Z1 Pt} (hP:InF k M P) (s:Pt →ᵃ[Z] Z)
  (hs3:∀ p∈P,-3<=s p)
  (h1:1<=(P.filter (fun p=>s p < -1/2)).card)
  (mx:(P.filter (fun p=>s p < -1/2)).card<=(P.filter (fun p=>1/2 < s p)).card) :
  ∃ Q:Z1 Pt,InF k M Q/\(P.filter (fun p=>s p < -1/2)).card<=Q.card/\
   Q.card<=2*(P.filter (fun p=>s p < -1/2)).card +
    (P.filter (fun p=>|s p|<=1/2)).card/\
   (∀ p∈Q,cT p∈Icc (-3) 1)/\
   (P.filter (fun p=>s p < -1/2)).card<=aa cT Q (Icc (-3) (-1/7))/\
   (P.filter (fun p=>s p < -1/2)).card<=aa cT Q (Icc (1/9) 1)/\
   aa cT Q (ball 0 (1/10))<=(P.filter (fun p=>|s p|<=1/2)).card:= by
 obtain ⟨Q0,hQ₀isl,kk,hright,kh⟩:=e8 P s h1 mx;have hQ0P:Q0⊆P:=hQ₀isl.1
 obtain ⟨p,hp⟩:=Finset.card_pos.mp
  (show 0 < (P.filter (fun p=>s p < -1/2)).card by omega)
 obtain ⟨q,hq⟩:=Finset.card_pos.mp
  (show 0 < (P.filter (fun p=>1/2 < s p)).card by omega)
 have hpq:s p≠s q:=by
  have h1:=(Z3 hp).2;have h2:=(Z3 hq).2;intro h;linarith
 obtain ⟨T,hT⟩:=bq s hpq
 obtain ⟨g,e⟩:=df (show (0:Z) < 4 by norm_num)
 have hTH:((Q0.image T:Z1 Pt):Set Pt)⊆cw 4:=by
  intro z hz;obtain ⟨w,hw,rfl⟩:=Z5 hz
  show-4 < (T w).1
  rw[hT];linarith [hs3 w (hQ0P hw)]
 have hinjT:InjOn (⇑T) (Q0:Set Pt):=T.injective.injOn;have hinjPsi:InjOn (Psi 4) ((Q0.image T:Z1 Pt):Set Pt):=e.injOn.mono hTH
 have hval:∀ w,(Psi 4 (T w)).1=s w/(s w+4):=fun w=>by simp only[Psi,hT]
 have hcount:∀ S:Set Z,aa cT ((Q0.image T).image (Psi 4)) S =
   aa (fun w=>s w/(s w+4)) Q0 S:= by
  intro S;rw[bT _ hinjPsi,bT _ hinjT];exact fm (fun w _=>hval w) S
 have hcardQ:((Q0.image T).image (Psi 4)).card=Q0.card:=by rw[Finset.card_image_of_injOn hinjPsi,Finset.card_image_of_injective _ T.injective]
 refine ⟨(Q0.image T).image (Psi 4),
  e.inF_image hTH (aB T (hP.island hQ₀isl)),?_,?_,?_,?_,?_,?_⟩
 · rw[hcardQ];exact Z2 kk
 · rw[hcardQ];exact kh
 · intro z hz
   obtain ⟨y,hy,rfl⟩:=Z5 hz;obtain ⟨w,hw,rfl⟩:=Z5 hy
   show (Psi 4 (T w)).1∈Icc (-3) 1
   rw[hval];exact ew (hs3 w (hQ0P hw))
 · rw[hcount,aX]
   refine Z2 (fun w hw=>?_);obtain ⟨hwP,hws⟩:=Z3 hw;refine Z4 ⟨kk hw,?_⟩;exact ⟨(ew (hs3 w hwP)).1,jO (hs3 w hwP) hws⟩
 · rw[hcount,aX]
   refine hright.trans (Z2 (fun w hw=>?_));obtain ⟨hwQ,hws⟩:=Z3 hw;refine Z4 ⟨hwQ,?_⟩;exact ⟨jx hws,(ew (hs3 w (hQ0P hwQ))).2⟩
 · rw[hcount]
   refine Z2 (fun w hw=>?_);obtain ⟨hwQ,hwb⟩:=Z3 hw;exact Z4 ⟨hQ0P hwQ,jX (hs3 w (hQ0P hwQ)) hwb⟩
end StripGap
open StripGap
theorem dH {k M:ℕ} (hk:4<=k) (hM:1<=M) (S:FSeq k M)
  (x:ℕ->Pt →ᵃ[Z] Z) (R:Z) (hR:∀ n,∀ p∈S.P n,x n p∈Icc (-R) R)
  {c:PM Z}
  (w6:Tendsto (fun n=>ac (x n) (S.P n) (S.nonempty n)) atTop (𝓝 c))
  {a b t:Z} (ha:aj (c:Measure Z) a) (hb:aj (c:Measure Z) b)
  (hat:a<=t) (htb:t<=b):aj (c:Measure Z) t:= by
 by_contra ht
 obtain ⟨a',b',hab',w3,k8,hgap⟩:=jB ha hb hat htb ht;exact i8 hk hM S x R hR w6 hab' w3 k8 hgap
theorem jL {k M:ℕ} (hk:4<=k) (hM:1<=M) :
  ∃ A:ℕ,1<=A/\∀ P:Z1 Pt,InF k M P->∀ s:Pt →ᵃ[Z] Z,
   (∀ p∈P,-3<=s p)->
   (P.filter (fun p=>s p < -1/2)).card<=(P.filter (fun p=>1/2 < s p)).card->
   (P.filter (fun p=>s p < -1/2)).card<=
    A*(1+(P.filter (fun p=>|s p|<=1/2)).card):= by
 by_contra hcon
 push Not at hcon
 choose P hPF s hs3 mx mu using fun j:ℕ=>hcon (j+1) (by omega)
 have step:∀ j:ℕ,∃ Q:Z1 Pt,InF k M Q/\j+1<=Q.card/\
   (∀ p∈Q,cT p∈Icc (-3) 1)/\
   Q.card<=3*aa cT Q (Icc (-3) (-1/7))/\
   Q.card<=3*aa cT Q (Icc (1/9) 1)/\
   (j+1)*aa cT Q (ball 0 (1/10))<=Q.card:= by
  intro j;have hl:=mu j
  set Nm:=((P j).filter (fun p=>s j p < -1/2)).card with hNm
  set N0:=((P j).filter (fun p=>|s j p|<=1/2)).card with hN0def
  have hN0:(j+1)*N0 < Nm:=by nlinarith
  have hN0':N0 < Nm:=by nlinarith
  have hj:j+1<=Nm:=by nlinarith
  obtain ⟨Q,hQF,hQ1,hQ2,hQ3,hQ4,hQ5,hQ6⟩:=
   fF (hPF j) (s j) (hs3 j) (by omega) (mx j)
  refine ⟨Q,hQF,by omega,hQ3,by omega,by omega,?_⟩
  calc (j+1)*aa cT Q (ball 0 (1/10))<=(j+1)*N0:=
        Nat.mul_le_mul_left _ hQ6
    _<=Q.card:=by omega
 choose Q hQF hQcard hQmem hQl hQr hQm using step
 have hQne:∀ j,(Q j).Nonempty:=fun j=>
  Finset.card_pos.mp (by have:=hQcard j;omega)
 obtain ⟨φ,μ,hφ,hμ⟩:=ah (fun _=>⇑cT) Q hQne
  (isCompact_Icc (a:=(-3:Z)) (b:=1)) hQmem
 let S':FSeq k M:=⟨fun j=>Q (φ j),fun j=>hQF (φ j),fun j=>hQne (φ j),
  tendsto_atTop_mono (fun j=>le_trans (hφ.id_le j) (by have:=hQcard (φ j);omega))
   tendsto_id⟩
 have mv:∀ F:Set Z,IsClosed F->(∀ j,(Q j).card<=3*aa cT (Q j) F)->
   0 < (μ:Measure Z) F:= by
  intro F hF hcnt
  have:=aq hμ hF (r:=1/3) (Eventually.of_forall (fun j=>by
   have:((Q (φ j)).card:Z)<=3*aa cT (Q (φ j)) F:= by exact_mod_cast hcnt (φ j)
   linarith))
  exact(ENNReal.toReal_pos_iff.mp (by linarith)).1
 obtain ⟨a,ha,haS⟩:=aJ _ (mv _ isClosed_Icc hQl);obtain ⟨b,hb,k7⟩:=aJ _ (mv _ isClosed_Icc hQr)
 have h0:(μ:Measure Z) (ball 0 (1/10))=0:=by
  refine bL hμ isOpen_ball (fun r hr=>?_);obtain ⟨N,hN⟩:=exists_nat_gt (1/r)
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop N)] with j hj
  have h1:(((φ j+1)*aa cT (Q (φ j)) (ball 0 (1/10)):ℕ):Z)<=
    (Q (φ j)).card:=by exact_mod_cast hQm (φ j)
  push_cast at h1
  have h2:(N:Z)<=φ j:=by exact_mod_cast hj
  rw[div_lt_iff₀ hr] at hN;have h3:(0:Z)<=aa cT (Q (φ j)) (ball 0 (1/10)):=Z6 _
  have h4:1<=((φ j:Z)+1)*r:=by nlinarith [Z9 h2 hr.le]
  show (aa cT (Q (φ j)) (ball 0 (1/10)):Z)<=r*(Q (φ j)).card
  calc (aa cT (Q (φ j)) (ball 0 (1/10)):Z)
     =aa cT (Q (φ j)) (ball 0 (1/10))*1:=(mul_one _).symm
    _<=aa cT (Q (φ j)) (ball 0 (1/10))*(((φ j:Z)+1)*r):=
        Z8 h4 h3
    _=(((φ j:Z)+1)*aa cT (Q (φ j)) (ball 0 (1/10)))*r:=by ring
    _<=(Q (φ j)).card*r:=Z9 h1 hr.le
    _=r*(Q (φ j)).card:=mul_comm _ _
 have hS0:=dH hk hM S' (fun _=>cT) 3
  (fun j p hp=>by
   have:=hQmem (φ j) p hp
   exact ⟨by linarith [this.1],by linarith [this.2]⟩)
  hμ haS k7 (show a<=0 by linarith [ha.2]) (show (0:Z)<=b by linarith [hb.1])
 have:=hS0 (1/10) (by norm_num)
 rw[h0] at this;exact lt_irrefl 0 this
end BLBC
end
section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace BLBC
open scoped Classical
namespace InteriorSupport
theorem dy {μ:Measure Pt} {f:Pt->Pt} (hf:Continuous f) {z:Pt}
  (hz:aj μ z):aj (μ.map f) (f z):= by
 intro ε hε;rw[Measure.map_apply hf.measurable isOpen_ball.measurableSet];obtain ⟨δ,hδ,hδf⟩:=Metric.continuous_iff.mp hf z ε hε;exact(hz δ hδ).trans_le (Zb (fun w hw=>hδf w hw))
theorem d3 {p q:Pt} (hpq:p≠q) :
  ∃ A:Pt ≃ᵃ[Z] Pt,A p=0/\A q=(1,0):= by
 obtain ⟨d1,hd1⟩:∃ d1:Z,d1=q.1-p.1:=⟨_,rfl⟩;obtain ⟨d2,hd2⟩:∃ d2:Z,d2=q.2-p.2:=⟨_,rfl⟩
 have hD:d1 ^ 2+d2 ^ 2≠0:=by
  intro h0
  apply hpq
  have h1:d1=0:=by nlinarith [sq_nonneg d1,sq_nonneg d2]
  have h2:d2=0:=by nlinarith [sq_nonneg d1,sq_nonneg d2]
  ext <;> linarith
 have hdet:d1/(d1 ^ 2+d2 ^ 2)*(-d1/(d1 ^ 2+d2 ^ 2)) -
   d2/(d1 ^ 2+d2 ^ 2)*(d2/(d1 ^ 2+d2 ^ 2))≠0:= by
  have e:d1/(d1 ^ 2+d2 ^ 2)*(-d1/(d1 ^ 2+d2 ^ 2)) -
    d2/(d1 ^ 2+d2 ^ 2)*(d2/(d1 ^ 2+d2 ^ 2))=-(1/(d1 ^ 2+d2 ^ 2)):= by
   field_simp;ring
  rw[e]
  simpa using hD
 refine ⟨(constVAdd Z Pt (-p)).trans (a5 _ _ _ _ hdet).toAffineEquiv,?_,?_⟩
 · simp
 · simp only[AffineEquiv.trans_apply,constVAdd_apply,vadd_eq_add,
    coe_toAffineEquiv,mat2Equiv_apply,Prod.fst_add,Prod.snd_add,Prod.fst_neg,
    Prod.snd_neg]
   have e1:-p.1+q.1=d1:=by rw[hd1];ring
   have e2:-p.2+q.2=d2:=by rw[hd2];ring
   rw[e1,e2];ext
   · field_simp
   · field_simp
     ring
theorem cS {μ:Measure Pt} [IsProbabilityMeasure μ]
  (hconv:Convex Z {z | aj μ z}) (hlines:∀ L,IsLine L->μ L=0) :
  (interior {z | aj μ z}).Nonempty:= by
 rw[hconv.interior_nonempty_iff_affineSpan_eq_top]
 by_contra k5
 obtain ⟨z0,-,hz0⟩:=aJ μ (s:=univ) (by simp)
 have hdir:vectorSpan Z {z | aj μ z}≠⊤:=by
  intro h
  apply k5
  rw[<-AffineSubspace.direction_eq_top_iff_of_nonempty
   ⟨z0,subset_affineSpan Z _ hz0⟩,direction_affineSpan]
  exact h
 obtain ⟨f,hf0,hfle⟩:=Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hdir)
 have hfw:∀ w:Pt,f w=f (1,0)*w.1+f (0,1)*w.2:=by
  intro w
  have:w=w.1 • ((1:Z),(0:Z))+w.2 • ((0:Z),(1:Z)):=by ext <;> simp
  conv_lhs=>rw[this]
  rw[map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul];ring
 have hL:IsLine {w:Pt | f (1,0)*w.1+f (0,1)*w.2=f z0}:=by
  refine ⟨f (1,0),f (0,1),f z0,?_,rfl⟩;intro h;obtain ⟨h1,h2⟩:=Prod.ext_iff.mp h
  apply hf0
  ext
  · simp only at h1;simp[h1]
  · simp only at h2;simp[h2]
 have hTL:{z | aj μ z}⊆{w:Pt | f (1,0)*w.1+f (0,1)*w.2=f z0}:=by
  intro w hw;have hmem:=hfle (vsub_mem_vectorSpan Z hw hz0);rw[LinearMap.mem_ker,vsub_eq_sub,map_sub,sub_eq_zero] at hmem;simp only[Zc];rw[<-hfw w,hmem]
 have yb:μ {z | aj μ z}ᶜ=0:=
  aC μ (fun z hz=>hz)
 have hLc:=Za (compl_subset_compl.mpr hTL) yb
 have h1:μ univ<=0:=by
  calc μ univ<=μ _+μ _:=
        measure_univ_le_add_compl {w:Pt | f (1,0)*w.1+f (0,1)*w.2=f z0}
    _=0:=by rw[hlines _ hL,hLc,add_zero]
 simp at h1
set_option maxHeartbeats 1000000 in
theorem iC {k M:ℕ} (hk:4<=k) (hM:1<=M) (S:FSeq k M) (A:Pt ≃ᵃ[Z] Pt)
  {j:PM Pt}
  (w6:Tendsto (fun n=>ac A (S.P n) (S.nonempty n)) atTop (𝓝 j))
  {s:Z} (xp:0 < s) (x9:s < 1)
  (h0:aj (j:Measure Pt) 0) (h1:aj (j:Measure Pt) (1,0)) :
  aj (j:Measure Pt) (s,0):= by
 by_contra hs
 obtain ⟨ε,hε,hε0⟩:=(cm _ _).mp hs;obtain ⟨f,hη⟩:∃ f:Z,f=min (ε/2) (min (s/2) ((1-s)/2)):=⟨_,rfl⟩
 have hη0:0 < f:=by rw[hη];exact lt_min (by linarith) (lt_min (by linarith) (by linarith))
 have hηε:f<=ε/2:=by rw[hη];exact min_le_left _ _
 have hηs:f<=s/2:=by rw[hη];exact(min_le_right _ _).trans (min_le_left _ _)
 have hηs':f<=(1-s)/2:=by rw[hη];exact(min_le_right _ _).trans (min_le_right _ _)
 obtain ⟨C,hC⟩:∃ C:Set Pt,C={w | -1<=w.1/\w.1<=2/\|w.2|<=f}:=⟨_,rfl⟩
 have hCc:Convex Z C:=by
  rw[hC];intro p hp q hq a b ha hb vz;simp only[Zc,abs_le] at hp hq ⊢;obtain ⟨hp1,hp2,hp3,hp4⟩:=hp;obtain ⟨hq1,hq2,hq3,hq4⟩:=hq;simp only[Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul];refine ⟨?_,?_,?_,?_⟩
  · nlinarith [Z8 hp1 ha,Z8 hq1 hb]
  · nlinarith [Z8 hp2 ha,Z8 hq2 hb]
  · nlinarith [Z8 hp3 ha,Z8 hq3 hb]
  · nlinarith [Z8 hp4 ha,Z8 hq4 hb]
 obtain ⟨xA,kx⟩:∃ xA:Pt →ᵃ[Z] Z,∀ w,xA w=(A w).1:=
  ⟨(AffineMap.fst:Pt →ᵃ[Z] Z).comp (A:Pt →ᵃ[Z] Pt),fun w=>rfl⟩
 obtain ⟨Q,hQ⟩:∃ Q:ℕ->Z1 Pt,Q=fun n=>(S.P n).filter (fun w=>A w∈C):=
  ⟨_,rfl⟩
 have hQmem:∀ n w,w∈Q n↔w∈S.P n/\A w∈C:=fun n w=>by rw[hQ];exact mem_filter
 have hQisl:∀ n,IsIsland (S.P n) (Q n):=fun n=>
  ⟨fun w hw=>((hQmem n w).mp hw).1,(A:Pt →ᵃ[Z] Pt) ⁻¹' C,hCc.affine_preimage _,by
   ext w;simp only[Finset.mem_coe,mem_inter_iff,hQmem,mem_preimage,AffineEquiv.coe_toAffineMap]⟩
 have hQcard:∀ n,(Q n).card<=(S.P n).card:=fun n=>by rw[hQ];exact card_filter_le _ _
 have hQR:∀ n,∀ w∈Q n,xA w∈Icc (-2:Z) 2:=fun n w hw=>by
  have hC':=((hQmem n w).mp hw).2;rw[hC] at hC';obtain ⟨h1,h2,-⟩:=hC';rw[kx]
  exact ⟨by linarith,h2⟩
 have xe:∀ n,aa A (S.P n) (ball 0 f)<=
   aa xA (Q n) (closedBall 0 f):= by
  intro n;unfold aa;refine Z2 (fun w hw=>?_);obtain ⟨hwP,hwb⟩:=Z3 hw;rw[mem_ball,d4] at hwb;simp only[Prod.fst_zero,Prod.snd_zero,sub_zero,max_lt_iff,abs_lt] at hwb;obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩:=hwb;refine Z4 ⟨(hQmem n w).mpr ⟨hwP,?_⟩,?_⟩
  · rw[hC]
    refine ⟨by linarith,by linarith,?_⟩
    rw[abs_le]
    exact ⟨by linarith,by linarith⟩
  · rw[mem_closedBall,Real.dist_eq,sub_zero,kx,abs_le]
    exact ⟨by linarith,by linarith⟩
 have my:∀ n,aa A (S.P n) (ball (1,0) f)<=
   aa xA (Q n) (closedBall 1 f):= by
  intro n;unfold aa;refine Z2 (fun w hw=>?_);obtain ⟨hwP,hwb⟩:=Z3 hw;rw[mem_ball,d4] at hwb;simp only[sub_zero,max_lt_iff,abs_lt] at hwb;obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩:=hwb;refine Z4 ⟨(hQmem n w).mpr ⟨hwP,?_⟩,?_⟩
  · rw[hC]
    refine ⟨by linarith,by linarith,?_⟩
    rw[abs_le]
    exact ⟨by linarith,by linarith⟩
  · rw[mem_closedBall,Real.dist_eq,kx,abs_le]
    exact ⟨by linarith,by linarith⟩
 have hcm:∀ n,aa xA (Q n) (ball s f)<=
   aa A (S.P n) (closedBall (s,0) f):= by
  intro n;unfold aa;refine Z2 (fun w hw=>?_);obtain ⟨hwQ,hwb⟩:=Z3 hw;obtain ⟨hwP,hwC⟩:=(hQmem n w).mp hwQ;rw[hC] at hwC;obtain ⟨-,-,h3⟩:=hwC;rw[mem_ball,Real.dist_eq,kx] at hwb;refine Z4 ⟨hwP,?_⟩;rw[mem_closedBall,d4];simp only[sub_zero];exact max_le hwb.le h3
 have hνmid:(j:Measure Pt) (closedBall (s,0) f)=0:=
  Za (Metric.closedBall_subset_ball (by linarith)) hε0
 have w7:=toReal_pos (h0 f hη0).ne' (Z7 _ _);have hp1:=toReal_pos (h1 f hη0).ne' (Z7 _ _)
 obtain ⟨r,hr⟩:∃ r:Z,r=min ((j:Measure Pt) (ball 0 f)).toReal
   ((j:Measure Pt) (ball (1,0) f)).toReal/2:=⟨_,rfl⟩
 have mt:0 < r:=by rw[hr];exact half_pos (lt_min w7 hp1)
 have wu:r < ((j:Measure Pt) (ball 0 f)).toReal:=by
  rw[hr];linarith [min_le_left ((j:Measure Pt) (ball 0 f)).toReal
   ((j:Measure Pt) (ball (1,0) f)).toReal]
 have wv:r < ((j:Measure Pt) (ball (1,0) f)).toReal:=by
  rw[hr];linarith [min_le_right ((j:Measure Pt) (ball 0 f)).toReal
   ((j:Measure Pt) (ball (1,0) f)).toReal]
 obtain ⟨N,hN⟩:=eventually_atTop.mp
  ((ad w6 isOpen_ball wu).and
   (ad w6 isOpen_ball wv))
 have hbig0:∀ n,r*(S.P (n+N)).card <
   aa xA (Q (n+N)) (closedBall 0 f):=fun n=>by
  have h:=(hN (n+N) (Nat.le_add_left N n)).1
  have h':(aa A (S.P (n+N)) (ball 0 f):Z)<=
    aa xA (Q (n+N)) (closedBall 0 f):=by exact_mod_cast xe (n+N)
  linarith
 have hbig1:∀ n,r*(S.P (n+N)).card <
   aa xA (Q (n+N)) (closedBall 1 f):=fun n=>by
  have h:=(hN (n+N) (Nat.le_add_left N n)).2
  have h':(aa A (S.P (n+N)) (ball (1,0) f):Z)<=
    aa xA (Q (n+N)) (closedBall 1 f):=by exact_mod_cast my (n+N)
  linarith
 have hbigQ:∀ n,r*(S.P (n+N)).card < (Q (n+N)).card:=fun n=>by
  have h:=hbig0 n
  have h':(aa xA (Q (n+N)) (closedBall 0 f):Z)<=(Q (n+N)).card:=by exact_mod_cast ed _ _ _
  linarith
 have hQne:∀ n,(Q (n+N)).Nonempty:=fun n=>by
  rw[<-Finset.card_pos];have h:=hbigQ n
  have:(0:Z)<=r*(S.P (n+N)).card:=by positivity
  exact_mod_cast this.trans_lt h
 obtain ⟨i,ν1,hψ,hν1⟩:=ah (fun _=>⇑xA)
  (fun n=>Q (n+N)) hQne (K:=Icc (-2:Z) 2) isCompact_Icc
  (fun n w hw=>hQR (n+N) w hw)
 have hψN:Tendsto (fun n=>i n+N) atTop atTop:=
  (tendsto_add_atTop_nat N).comp hψ.tendsto_atTop
 let S':FSeq k M:=⟨fun n=>Q (i n+N),fun n=>(S.inF _).island (hQisl _),
  fun n=>hQne (i n),
  aL (g:=fun n=>(S.P (i n+N)).card) mt (S.card_tendsto.comp hψN)
   (fun n=>(hbigQ (i n)).le)⟩
 have hQrS:∀ n,r*(Q (i n+N)).card<=r*(S.P (i n+N)).card:=fun n=>
  Z8 (by exact_mod_cast hQcard _) mt.le
 have mv:∀ c:Z,(∀ n,r*(S.P (i n+N)).card<=
   aa xA (Q (i n+N)) (closedBall c f))->
   0 < (ν1:Measure Z) (closedBall c f):= by
  intro c hc
  have mx:=aq hν1 isClosed_closedBall (r:=r)
   (Eventually.of_forall (fun n=>(hQrS n).trans (hc n)))
  refine pos_iff_ne_zero.mpr (fun h=>?_);rw[h,toReal_zero] at mx;linarith
 obtain ⟨a,ha_mem,ha⟩:=aJ _
  (mv 0 (fun n=>(hbig0 (i n)).le))
 obtain ⟨b,hb_mem,hb⟩:=aJ _
  (mv 1 (fun n=>(hbig1 (i n)).le))
 rw[mem_closedBall,Real.dist_eq,abs_le] at ha_mem hb_mem
 have m0:(ν1:Measure Z) (ball s f)=0:=by
  refine bL hν1 isOpen_ball (fun r' q1=>?_)
  have e:=af w6 isClosed_closedBall
   (r:=r'*r) (by rw[hνmid,toReal_zero];positivity)
  filter_upwards [hψN.eventually e] with n hn
  have h1:(aa xA (Q (i n+N)) (ball s f):Z)<=
    aa A (S.P (i n+N)) (closedBall (s,0) f):=by exact_mod_cast hcm _
  have h2:=hbigQ (i n)
  have h3:r'*(r*(S.P (i n+N)).card)<=r'*(Q (i n+N)).card:=
   Z8 h2.le q1.le
  show (aa xA (Q (i n+N)) (ball s f):Z)<=r'*(Q (i n+N)).card
  nlinarith
 have hst:=dH hk hM S' (fun _=>xA) 2 (fun n w hw=>hQR _ w hw) hν1 (t:=s)
  ha hb (by linarith) (by linarith)
 exact(hst f hη0).ne' m0
theorem iv {k M:ℕ} (hk:4<=k) (hM:1<=M) (S:FSeq k M)
  {μ:PM Pt}
  (w6:Tendsto (fun n=>ac id (S.P n) (S.nonempty n)) atTop (𝓝 μ)) :
  Convex Z {z | aj (μ:Measure Pt) z}:= by
 intro p hp q hq a b ha hb vz
 by_cases hpq:p=q
 · rw[hpq,<-add_smul,vz,one_smul];exact hq
 obtain ⟨A,hAp,hAq⟩:=d3 hpq;have hAc:Continuous A:=continuous_of_finiteDimensional (A:Pt →ᵃ[Z] Pt)
 have hAsc:Continuous A.symm:=
  continuous_of_finiteDimensional (A.symm:Pt →ᵃ[Z] Pt)
 have hlimA:Tendsto (fun n=>ac A (S.P n) (S.nonempty n)) atTop
   (𝓝 (μ.map hAc.measurable.aemeasurable)):=ax w6 hAc
 have hmapμ:((μ.map hAc.measurable.aemeasurable:PM Pt):Measure Pt)=(μ:Measure Pt).map A:=
  ProbabilityMeasure.toMeasure_map _ _
 have h0:aj ((μ.map hAc.measurable.aemeasurable:PM Pt):Measure Pt) 0:=by rw[hmapμ,<-hAp];exact dy hAc hp
 have h1:aj ((μ.map hAc.measurable.aemeasurable:PM Pt):Measure Pt) (1,0):=by rw[hmapμ,<-hAq];exact dy hAc hq
 have hcombo:A (a • p+b • q)=(b,0):=by
  have:=Convex.combo_affine_apply (f:=(A:Pt →ᵃ[Z] Pt)) (x:=p) (y:=q) vz;rw[AffineEquiv.coe_toAffineMap] at this;rw[this,hAp,hAq];ext <;> simp
 show aj _ (a • p+b • q)
 rcases hb.lt_or_eq with wf | wf
 · rcases (show b<=1 by linarith).lt_or_eq with wn | wn
   · have key:=iC hk hM S A hlimA wf wn h0 h1
     rw[hmapμ,<-hcombo] at key;have h2:=dy hAsc key;have q8:(A.symm ∘ A:Pt->Pt)=id:=funext A.symm_apply_apply
     rwa[Measure.map_map hAsc.measurable hAc.measurable,q8,Measure.map_id,
      A.symm_apply_apply] at h2
   · have ha0:a=0:=by linarith
     rw[ha0,wn,zero_smul,one_smul,zero_add];exact hq
 · have ha1:a=1:=by linarith
   rw[ha1,<-wf,zero_smul,one_smul,add_zero];exact hp
theorem cG {a:PM Z} (h:bG (a:Measure Z)) :
  ¬ av (a:Measure Z):= by
 intro hpa
 have h1:o (a:Measure Z)=(a:Measure Z):=by
  unfold o;have:{z | (a:Measure Z) {z}=0}=univ:=eq_univ_of_forall h;rw[this,Measure.restrict_univ]
 unfold av at hpa;rw[h1] at hpa;have h2:=measure_univ (μ:=(a:Measure Z));rw[hpa] at h2;simp at h2
theorem dN {k M:ℕ} (hk:4<=k) (hM:1<=M)
  (hunb:∀ N:ℕ,∃ P:Z1 Pt,InF k M P/\N<=P.card) :
  ∃ (S:FSeq k M) (R:Z) (μ:PM Pt),
   (∀ n,(S.P n:Set Pt)⊆bp R)/\
   Tendsto (fun n=>ac id (S.P n) (S.nonempty n)) atTop (𝓝 μ)/\
   (∀ L,IsLine L->(μ:Measure Pt) L=0):= by
 choose P hP using hunb
 let S₀:FSeq k M:=⟨fun n=>P (n+1),fun n=>(hP (n+1)).1,
  fun n=>Finset.card_pos.mp (by have:=(hP (n+1)).2;omega),
  tendsto_atTop_mono (fun n=>le_trans (Nat.le_succ n) (hP (n+1)).2) tendsto_id⟩
 have hx:∀ n,∃ x:Pt →ᵃ[Z] Z,InjOn x (S₀.P n):=fun n=>by
  obtain ⟨t,ht⟩:=bl (S₀.P n);exact ⟨(lin t).toAffineMap,ht⟩
 choose x hxinj using hx
 obtain ⟨c,φ,α,β,a,hB,hc,hφ,hαβ,-,-,kh,hν,hat⟩:=eQ hk hM S₀ x hxinj
 have hBisl:∀ n,IsIsland (S₀.P (φ n)) (bD (S₀.P (φ n)) (x (φ n)) (α n) (β n)):=fun n=>
  ⟨filter_subset _ _,(x (φ n)) ⁻¹' Icc (α n) (β n),
   (convex_Icc _ _).affine_preimage _,by
    ext p
    simp only[bD,coe_filter,Zc,mem_inter_iff,Finset.mem_coe,
     mem_preimage,mem_Icc]⟩
 let S₁:FSeq k M:=⟨fun n=>bD (S₀.P (φ n)) (x (φ n)) (α n) (β n),
  fun n=>(S₀.inF _).island (hBisl n),hB,
  aL (g:=fun n=>(S₀.P (φ n)).card) hc (S₀.card_tendsto.comp hφ.tendsto_atTop)
   kh⟩
 have hy:∀ n,∃ y:Pt →ᵃ[Z] Z,∀ p,y p=(x (φ n) p-α n)/(β n-α n):=fun n=>
  ⟨(β n-α n)⁻¹ • (x (φ n)-AffineMap.const Z Pt (α n)),fun p=>by simp[div_eq_inv_mul]⟩
 choose y hy using hy
 have hlimy:Tendsto (fun n=>ac (y n) (S₁.P n) (S₁.nonempty n)) atTop (𝓝 a):=by
  refine hν.congr (fun n=>?_);have:(fun p=>(x (φ n) p-α n)/(β n-α n))=⇑(y n):=funext (fun p=>(hy n p).symm);simp only[this];rfl
 have hyR:∀ n,∀ p∈S₁.P n,y n p∈Icc (-1:Z) 1:=by
  intro n p hp;have hp':p∈bD (S₀.P (φ n)) (x (φ n)) (α n) (β n):=hp;simp only[bD,mem_filter] at hp';obtain ⟨-,h1,h2⟩:=hp';have hd:0 < β n-α n:=sub_pos.mpr (hαβ n);rw[hy n p];constructor
  · have:0<=(x (φ n) p-α n)/(β n-α n):=div_nonneg (by linarith) hd.le
    linarith
  · rw[div_le_one hd];linarith
 obtain ⟨c',R',φ',W,A,μ,hW,q7,hφ',hWisl,hWcard,hWsq,hμ,hlines⟩:=
  c6 hk hM S₁ y 1 hyR hlimy (cG hat)
 let S₂:FSeq k M:=⟨fun n=>(W n).image (A n),
  fun n=>aB (A n) ((S₁.inF (φ' n)).island (hWisl n)),
  fun n=>(hW n).image _,
  Tendsto.congr (fun n=>(Finset.card_image_of_injective _ (A n).injective).symm)
   (aL (g:=fun n=>(S₁.P (φ' n)).card) q7
    (S₁.card_tendsto.comp hφ'.tendsto_atTop) hWcard)⟩
 refine ⟨S₂,R',μ,fun n=>hWsq n,?_,hlines⟩;refine hμ.congr (fun n=>?_);exact(aH id (A n).injective.injOn (hW n) (S₂.nonempty n)).symm
end InteriorSupport
open InteriorSupport
theorem gu {k M:ℕ} (hk:4<=k) (hM:1<=M)
  (hunb:∀ N:ℕ,∃ P:Z1 Pt,InF k M P/\N<=P.card) :
  ∃ (S:FSeq k M) (R:Z) (μ:PM Pt),
   (∀ n,(S.P n:Set Pt)⊆bp R)/\
   Tendsto (fun n=>ac id (S.P n) (S.nonempty n)) atTop (𝓝 μ)/\
   (∀ L,IsLine L->(μ:Measure Pt) L=0)/\
   (interior {z | aj (μ:Measure Pt) z}).Nonempty:= by
 obtain ⟨S,R,μ,xt,w6,hlines⟩:=dN hk hM hunb
 exact ⟨S,R,μ,xt,w6,hlines,
  cS (iv hk hM S w6) hlines⟩
end BLBC
end
section
open Set Filter Topology
namespace BLBC
def qf (v:Pt):Z:=v.1 ^ 2+v.2 ^ 2
theorem iM (v:Pt):0<=qf v:=by unfold qf;positivity
theorem jw {v:Pt} (hv:v≠0):0 < qf v:=by
 unfold qf;rcases (iM v).lt_or_eq with h | h
 · exact h
 · exfalso;apply hv
   have h1:v.1 ^ 2=0:=by unfold qf at h;nlinarith [sq_nonneg v.1,sq_nonneg v.2]
   have h2:v.2 ^ 2=0:=by unfold qf at h;nlinarith [sq_nonneg v.1,sq_nonneg v.2]
   exact Prod.ext (pow_eq_zero_iff two_ne_zero |>.mp h1) (pow_eq_zero_iff two_ne_zero |>.mp h2)
theorem iY (r:Z) (v:Pt):qf (r • v)=r ^ 2*qf v:=by simp only[qf,Prod.smul_fst,Prod.smul_snd,smul_eq_mul];ring
theorem fn:Continuous qf:=by unfold qf;fun_prop
theorem gY {v:Pt} {r:Z} (hr:0<=r) (h:qf v<=r ^ 2) :
  |v.1|<=r/\|v.2|<=r:= by
 unfold qf at h;constructor
 · exact abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg v.2]) hr |> fun h'=>abs_le.mpr h'
 · exact abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg v.1]) hr |> fun h'=>abs_le.mpr h'
theorem al {A:Pt ≃ₗ[Z] Pt} {c p:Pt} {a:Z} :
  p∈ag A c a↔qf (A.symm (p-c))<=a ^ 2:= by
 constructor
 · rintro ⟨v,hv,rfl⟩;simpa[qf] using hv
 · intro h;exact ⟨A.symm (p-c),h,by simp⟩
theorem cU (A:Pt ≃ₗ[Z] Pt) (c:Pt) {a ρ':Z} (h0:0<=a) (h:a<=ρ') :
  ag A c a⊆ag A c ρ':=fun p hp=>by
 rw[al] at hp ⊢;exact hp.trans (pow_le_pow_left₀ h0 h 2)
theorem br (A:Pt ≃ₗ[Z] Pt):Continuous A:=
 LinearMap.continuous_of_finiteDimensional (A:Pt →ₗ[Z] Pt)
theorem bd (A:Pt ≃ₗ[Z] Pt) (c:Pt) (a:Z):IsCompact (ag A c a):=by
 have hdisk:IsCompact {v:Pt | qf v<=a ^ 2}:=by
  refine isCompact_of_isClosed_isBounded (isClosed_le fn Ze) ?_;refine(isBounded_closedBall (x:=(0:Pt)) (r:=|a|)).subset fun v hv=>?_;rw[mem_closedBall_zero_iff,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  have:=gY (abs_nonneg a) (by rwa[sq_abs])
  exact max_le this.1 this.2
 have:ag A c a=(fun v=>c+A v) '' {v:Pt | qf v<=a ^ 2}:= by
  ext p;simp only[ag,mem_image,Zc];constructor <;> rintro ⟨v,hv,h⟩ <;> exact ⟨v,hv,h.symm⟩
 rw[this];exact hdisk.image (Ze.add (br A))
theorem an (A:Pt ≃ₗ[Z] Pt) (c:Pt) (a:Z) :
  Bornology.IsBounded (ag A c a):=
 (bd A c a).isBounded
def cc (A:Pt ≃ₗ[Z] Pt) (c:Pt) (ρ:Z):Set Pt:=
 {p | qf (A.symm (p-c)) < ρ ^ 2}
theorem fC (A:Pt ≃ₗ[Z] Pt) (c:Pt) (a:Z):IsOpen (cc A c a):=
 isOpen_lt (fn.comp ((br A.symm).comp
  (continuous_id.sub Ze))) Ze
theorem c5 (A:Pt ≃ₗ[Z] Pt) (c:Pt) (a:Z) :
  cc A c a⊆ag A c a:=fun _ hp=>al.mpr (le_of_lt hp)
theorem dd (A:Pt ≃ₗ[Z] Pt) (c:Pt) {a ρ':Z} (h0:0<=a)
  (h:a < ρ'):ag A c a⊆cc A c ρ':=fun p hp=>by
 rw[al] at hp;exact hp.trans_lt (pow_lt_pow_left₀ h h0 two_ne_zero)
theorem cy (A:Pt ≃ₗ[Z] Pt) (c:Pt) {r:Z} (hr:0 < r) (a:Z) :
  ag ((smulOfNeZero Z Pt r hr.ne').trans A) c a=ag A c (r*a):= by
 ext p;simp only[ag,Zc,LinearEquiv.trans_apply,LinearEquiv.smulOfNeZero_apply];constructor
 · rintro ⟨v,hv,rfl⟩
   refine ⟨r • v,?_,rfl⟩
   show qf (r • v)<=(r*a) ^ 2
   have:qf v<=a ^ 2:=hv;rw[iY,mul_pow];exact Z8 this (sq_nonneg r)
 · rintro ⟨w,hw,rfl⟩
   refine ⟨r⁻¹ • w,?_,by rw[smul_smul,mul_inv_cancel₀ hr.ne',one_smul]⟩
   have h1:qf w<=(r*a) ^ 2:=hw
   show qf (r⁻¹ • w)<=a ^ 2
   rw[iY,inv_pow];rw[mul_pow] at h1
   rw[inv_mul_le_iff₀ (by positivity)]
   linarith
def dO (ρ:Z):Set Pt:=ag (LinearEquiv.refl Z Pt) 0 ρ
theorem ig {p:Pt} {a:Z}:p∈dO a↔qf p<=a ^ 2:=by simp[dO,al]
theorem aD {S:Set Z} (hS:S.Finite) (mv:∀ y∈S,0 < y) :
  ∃ δ>0,∀ y∈S,δ < y:= by
 rcases S.eq_empty_or_nonempty with rfl | k5
 · exact ⟨1,one_pos,by simp⟩
 · have hne':hS.toFinset.Nonempty:=by simpa using k5
   set m:=hS.toFinset.min' hne'
   have hm:m∈S:=by simpa using hS.toFinset.min'_mem hne'
   refine ⟨m/2,by linarith [mv m hm],fun y hy=>?_⟩
   have:m<=y:=hS.toFinset.min'_le y (by simpa using hy)
   linarith [mv m hm]
namespace CountingMeasure
variable (ξ:CountingMeasure)
theorem mass_eq_sum {s:Set Pt} (hs:(s∩Function.support ξ.mult).Finite) :
  ξ.mass s=∑ p∈hs.toFinset,ξ.mult p:=
 finsum_mem_eq_sum _ hs
theorem mass_le_mass {s t:Set Pt} (h:s∩Function.support ξ.mult⊆t)
  (ht:(t∩Function.support ξ.mult).Finite):ξ.mass s<=ξ.mass t:= by
 have hs:(s∩Function.support ξ.mult).Finite:=
  ht.subset fun x hx=>⟨h hx,hx.2⟩
 rw[mass_eq_sum ξ hs,mass_eq_sum ξ ht];refine sum_le_sum_of_subset fun x hx=>?_;rw[Set.Finite.mem_toFinset] at hx ⊢;exact ⟨h hx,hx.2⟩
theorem mass_mono {s t:Set Pt} (h:s⊆t) (ht:Bornology.IsBounded t) :
  ξ.mass s<=ξ.mass t:=
 ξ.mass_le_mass (fun _ hx=>h hx.1) (ξ.locFin t ht)
theorem sum_le_mass (F:Z1 Pt) {s:Set Pt} (hF:(F:Set Pt)⊆s)
  (hs:(s∩Function.support ξ.mult).Finite):∑ p∈F,ξ.mult p<=ξ.mass s:= by
 rw[mass_eq_sum ξ hs,<-Finset.sum_filter_ne_zero];refine sum_le_sum_of_subset fun x hx=>?_;rw[mem_filter] at hx;rw[Set.Finite.mem_toFinset];exact ⟨hF hx.1,hx.2⟩
theorem card_le_sum (F:Z1 Pt) (hF:∀ p∈F,ξ.mult p≠0) :
  F.card<=∑ p∈F,ξ.mult p:= by
 rw[Finset.card_eq_sum_ones];exact sum_le_sum fun p hp=>Nat.one_le_iff_ne_zero.mpr (hF p hp)
theorem mass_singleton (p:Pt):ξ.mass {p}=ξ.mult p:=finsum_mem_singleton
theorem mass_eq_zero {s:Set Pt} (h:∀ p∈s,ξ.mult p=0):ξ.mass s=0:=
 finsum_mem_of_eqOn_zero h
theorem cR (B:Pt ≃ᵃ[Z] Pt) {s:Set Pt}
  (hs:Bornology.IsBounded s):Bornology.IsBounded (B '' s):= by
 obtain ⟨r,hr⟩:=hs.subset_closedBall 0
 exact((isCompact_closedBall (0:Pt) r).image
  (continuous_of_finiteDimensional B.toAffineMap)).isBounded.subset (image_mono hr)
noncomputable def map (B:Pt ≃ᵃ[Z] Pt):CountingMeasure where
 mult q:=ξ.mult (B.symm q)
 locFin s hs:= by
  refine((ξ.locFin _ (cR B.symm hs)).image B).subset ?_
  rintro q ⟨hq,qn⟩
  exact ⟨B.symm q,⟨⟨q,hq,rfl⟩,qn⟩,by simp⟩
@[simp] theorem map_mult (B:Pt ≃ᵃ[Z] Pt) (q:Pt):(ξ.map B).mult q=ξ.mult (B.symm q) :=
 rfl
theorem f3 (B:Pt ≃ᵃ[Z] Pt) (s:Set Pt):(ξ.map B).mass s=ξ.mass (B.symm '' s):=
 (finsum_mem_image B.symm.injective.injOn).symm
theorem jg (B:Pt ≃ᵃ[Z] Pt) :
  Function.support (ξ.map B).mult=B '' Function.support ξ.mult:= by
 ext q;simp only[Function.mem_support,map_mult,mem_image]
 exact ⟨fun h=>⟨B.symm q,h,by simp⟩,by rintro ⟨p,hp,rfl⟩;simpa using hp⟩
theorem IsInfinite.map {ξ:CountingMeasure} (h:ξ.IsInfinite) (B:Pt ≃ᵃ[Z] Pt) :
  (ξ.map B).IsInfinite:= by
 unfold IsInfinite;rw[jg];exact h.image B.injective.injOn
theorem cY (B:Pt ≃ᵃ[Z] Pt) (A:Pt ≃ₗ[Z] Pt) (c:Pt) (a:Z) :
  B.symm '' ag A c a=ag (A.trans B.symm.linear) (B.symm c) a:= by
 have key:∀ v,B.symm (c+A v)=B.symm c+B.symm.linear (A v):=by
  intro v;have:=B.symm.map_vadd c (A v)
  simpa[vadd_eq_add,add_comm] using this
 ext p;simp only[ag,mem_image,Zc,LinearEquiv.trans_apply];constructor
 · rintro ⟨q,⟨v,hv,rfl⟩,rfl⟩;exact ⟨v,hv,key v⟩
 · rintro ⟨v,hv,rfl⟩;exact ⟨c+A v,⟨v,hv,rfl⟩,key v⟩
theorem Doubling.map {ξ:CountingMeasure} {D:ℕ} (hD:ξ.Doubling D) (B:Pt ≃ᵃ[Z] Pt) :
  (ξ.map B).Doubling D:= by
 intro A c;rw[f3,f3,cY,cY];exact hD _ _
theorem Doubling.radius {ξ:CountingMeasure} {D:ℕ} (hD:ξ.Doubling D) (A:Pt ≃ₗ[Z] Pt)
  (c:Pt) {r:Z} (hr:0 < r) :
  ξ.mass (ag A c (2*r))<=D*(1+ξ.mass (ag A c r)):= by
 have:=hD ((smulOfNeZero Z Pt r hr.ne').trans A) c
 rwa[cy A c hr,cy A c hr,mul_one,mul_comm r 2] at this
end CountingMeasure
def iw:Set Pt:={p | p.2=0}
theorem eo {p q:Pt} (h:p≠q) :
  (q-p).1*(q-p).1 - -(q-p).2*(q-p).2≠0:= by
 have h':=jw (sub_ne_zero.mpr h.symm);simp only[qf] at h'
 exact ne_of_gt (by nlinarith)
noncomputable def dL (p q:Pt) (h:p≠q):Pt ≃ᵃ[Z] Pt:=
 (a5 (q-p).1 (-(q-p).2) (q-p).2 (q-p).1
  (eo h)).toAffineEquiv.trans (constVAdd Z Pt p)
theorem ea (p q:Pt) (h:p≠q) (v:Pt) :
  dL p q h v =
   p+((q-p).1*v.1 + -(q-p).2*v.2,(q-p).2*v.1+(q-p).1*v.2):= by
 simp[dL,vadd_eq_add]
theorem cz (p q:Pt) (h:p≠q) :
  dL p q h '' iw=(line[Z,p,q]:Set Pt):= by
 ext x;rw[SetLike.mem_coe,mem_affineSpan_pair_iff_exists_lineMap_eq];constructor
 · rintro ⟨v,hv,rfl⟩
   refine ⟨v.1,?_⟩;have hv2:v.2=0:=hv;rw[lineMap_apply,ea,hv2,vsub_eq_sub,vadd_eq_add];ext <;> simp <;> ring
 · rintro ⟨r,rfl⟩
   refine ⟨(r,0),rfl,?_⟩;rw[lineMap_apply,ea,vsub_eq_sub,vadd_eq_add];ext <;> simp <;> ring
theorem fj {x a:Z} (ha:0 < a) (h:(x/a) ^ 2<=1):-a<=x/\x<=a:=by
 rw[div_pow,div_le_one (by positivity)] at h
 exact abs_le_of_sq_le_sq' h ha.le
namespace CountingMeasure
variable (ξ:CountingMeasure)
theorem finite_and_mass_le {s:Set Pt} {D:ℕ}
  (h:∀ F:Z1 Pt,(F:Set Pt)⊆s∩Function.support ξ.mult->∑ p∈F,ξ.mult p<=D) :
  (s∩Function.support ξ.mult).Finite/\ξ.mass s<=D:= by
 have hfin:(s∩Function.support ξ.mult).Finite:=by
  by_contra hinf
  obtain ⟨F,hF,kh⟩:=Set.Infinite.exists_subset_card_eq hinf (D+1);have h1:=ξ.card_le_sum F (fun p hp=>(hF hp).2);have h2:=h F hF;omega
 refine ⟨hfin,?_⟩;rw[ξ.mass_eq_sum hfin];exact h _ hfin.coe_toFinset.subset
theorem mass_le_of_finite {D:ℕ} (hD:ξ.Doubling D) (hfin:(Function.support ξ.mult).Finite)
  (s:Set Pt):ξ.mass s<=D:= by
 obtain ⟨R0,hR0⟩:=hfin.isBounded.subset_closedBall 0
 set R:Z:=|R0| + 1 with hRdef
 have hR:0 < R:=by positivity
 have hbd:∀ p∈Function.support ξ.mult,-R < p.1/\p.1 < R/\-R < p.2/\p.2 < R:=by
  intro p hp;have h1:=hR0 hp;rw[mem_closedBall_zero_iff,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at h1;have h2:=le_abs_self R0;have h3:=(le_max_left _ _).trans h1;have h4:=(le_max_right _ _).trans h1;rw[abs_le] at h3 h4;refine ⟨?_,?_,?_,?_⟩ <;> linarith
 have mm:=hD.radius (LinearEquiv.refl Z Pt) ((5*R,0):Pt) (r:=7*R/2) (by positivity)
 have hin:ξ.mass (ag (LinearEquiv.refl Z Pt) ((5*R,0):Pt) (7*R/2))=0:=by
  apply mass_eq_zero
  intro p hp
  by_contra k5
  obtain ⟨h1,h2,h3,h4⟩:=hbd p k5;rw[al] at hp
  simp only[refl_symm,refl_apply,qf,Prod.fst_sub,Prod.snd_sub,
   sub_zero] at hp
  nlinarith [mul_pos (show 0 < R-p.1 by linarith) (show 0 < 9*R-p.1 by linarith),
   sq_nonneg p.2]
 have hout:ξ.mass s<=
   ξ.mass (ag (LinearEquiv.refl Z Pt) ((5*R,0):Pt) (2*(7*R/2))):= by
  refine ξ.mass_le_mass (fun p hp=>?_) (ξ.locFin _ (an _ _ _));obtain ⟨h1,h2,h3,h4⟩:=hbd p hp.2;rw[al]
  simp only[refl_symm,refl_apply,qf,Prod.fst_sub,Prod.snd_sub,
   sub_zero]
  nlinarith [mul_pos (show 0 < R+p.1 by linarith) (show 0 < 11*R-p.1 by linarith),
   mul_pos (show 0 < R-p.2 by linarith) (show 0 < R+p.2 by linarith)]
 rw[hin] at mm;omega
theorem sum_axis_le {D:ℕ} (hD:ξ.Doubling D) (F:Z1 Pt) (hF:(F:Set Pt)⊆iw) :
  ∑ p∈F,ξ.mult p<=D:= by
 obtain ⟨R0,hR0⟩:=F.finite_toSet.isBounded.subset_closedBall 0
 set R:Z:=|R0| + 1 with hRdef
 have hR:0 < R:=by positivity
 have hFR:∀ p∈F,-R < p.1/\p.1 < R:=by
  intro p hp;have h1:=hR0 hp;rw[mem_closedBall_zero_iff,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at h1;have h2:=le_abs_self R0;have h3:=(le_max_left _ _).trans h1;rw[abs_le] at h3;constructor <;> linarith
 have hS:=ξ.locFin (closedBall (0:Pt) (2*R+1)) isBounded_closedBall
 obtain ⟨δ,hδ,hδlt⟩:=aD
  (S:=(fun p:Pt=>|p.2|) ''
   ((closedBall (0:Pt) (2*R+1)∩Function.support ξ.mult)∩{p | p.2≠0}))
  ((hS.subset inter_subset_left).image _)
  (by rintro _ ⟨p,hp,rfl⟩;exact abs_pos.mpr hp.2)
 set ε:Z:=min δ 1/3 with hεdef
 have hε:0 < ε:=by positivity
 have hεδ:ε<=δ/3:=by have:=min_le_left δ 1;rw[hεdef];linarith
 have hε1:ε<=1/3:=by have:=min_le_right δ 1;rw[hεdef];linarith
 have h2R:(2*R)≠0:=by positivity
 set A:=a7 (2*R) ε h2R hε.ne'
 have hin:ξ.mass (ag A ((0,3*ε/2):Pt) 1)=0:=by
  apply mass_eq_zero
  intro p hp
  by_contra k5
  rw[al] at hp
  simp only[A,diagEquiv_symm_apply,Prod.fst_sub,Prod.snd_sub,qf,sub_zero,
   one_pow] at hp
  have hu:=fj (by positivity) (by nlinarith [sq_nonneg ((p.2-3*ε/2)/ε)] :
   (p.1/(2*R)) ^ 2<=1)
  have hv:=fj hε (by nlinarith [sq_nonneg (p.1/(2*R))] :
   ((p.2-3*ε/2)/ε) ^ 2<=1)
  have hp2:p.2≠0:=by intro h0;rw[h0] at hv;linarith [hv.2]
  have hmem:p∈(closedBall (0:Pt) (2*R+1)∩Function.support ξ.mult)∩
    {p | p.2≠0}:= by
   refine ⟨⟨?_,k5⟩,hp2⟩;rw[mem_closedBall_zero_iff,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
   exact max_le (abs_le.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩)
    (abs_le.mpr ⟨by linarith [hv.1],by linarith [hv.2]⟩)
  have h1:δ < |p.2|:=hδlt _ ⟨p,hmem,rfl⟩
  rw[abs_of_pos (by linarith [hv.1])] at h1
  linarith [hv.2]
 have hout:∑ p∈F,ξ.mult p<=ξ.mass (ag A ((0,3*ε/2):Pt) 2):=by
  refine ξ.sum_le_mass F (fun p hp=>?_) (ξ.locFin _ (an _ _ _));have hp2:p.2=0:=hF hp;obtain ⟨h1,h2⟩:=hFR p hp;rw[al];simp only[A,diagEquiv_symm_apply,Prod.fst_sub,Prod.snd_sub,qf,sub_zero,hp2]
  have e1:(0-3*ε/2)/ε=-3/2:=by field_simp;ring
  have e2:(p.1/(2*R)) ^ 2<=1/4:=by
   rw[div_pow,div_le_iff₀ (by positivity)]
   nlinarith [mul_pos (show 0 < R-p.1 by linarith) (show 0 < R+p.1 by linarith)]
  rw[e1];nlinarith
 have:=hD A ((0,3*ε/2):Pt);rw[hin] at this;omega
theorem line_finite_and_mass_le {D:ℕ} (hD:ξ.Doubling D) {p q:Pt} (h:p≠q) :
  ((line[Z,p,q]:Set Pt)∩Function.support ξ.mult).Finite/\
   ξ.mass (line[Z,p,q]:Set Pt)<=D:= by
 apply ξ.finite_and_mass_le
 intro F hF
 set C:=dL p q h
 have key:=(ξ.map C.symm).sum_axis_le (hD.map C.symm) (F.image C.symm) (by
  intro y hy;rw[coe_image] at hy;obtain ⟨x,hx,rfl⟩:=hy;have kw:=(hF hx).1;rw[<-cz p q h] at kw;obtain ⟨v,hv,rfl⟩:=kw
  simpa[C] using hv)
 rw[sum_image (fun x _ y _ kq=>C.symm.injective kq)] at key
 simpa using key
theorem exists_small_ellipse (A:Pt ≃ₗ[Z] Pt) (c:Pt) :
  ∃ r>0,r<=1/\ag A c r∩Function.support ξ.mult⊆{c}:= by
 have hS:=ξ.locFin _ (an A c 1)
 obtain ⟨δ,hδ,hδlt⟩:=aD
  (S:=(fun p=>qf (A.symm (p-c))) '' ((ag A c 1∩Function.support ξ.mult) \ {c}))
  ((hS.sdiff (t:={c})).image _)
  (by
   rintro _ ⟨p,hp,rfl⟩
   exact jw ((LinearEquiv.map_ne_zero_iff A.symm).mpr (sub_ne_zero.mpr hp.2)))
 have hm1:=min_le_left δ 1;have hm2:=min_le_right δ 1;have hm0:0 < min δ 1:=lt_min hδ one_pos
 refine ⟨min δ 1/2,by positivity,by linarith,fun p hp=>?_⟩
 by_contra hpc
 have hp1:p∈ag A c 1:=cU A c (by positivity) (by linarith) hp.1
 have h1:=hδlt _ ⟨p,⟨⟨hp1,hp.2⟩,hpc⟩,rfl⟩;have h2:=al.mp hp.1;nlinarith
theorem exists_radius (hinf:ξ.IsInfinite) (A:Pt ≃ₗ[Z] Pt) (c:Pt) {T:ℕ}
  (hT:ξ.mult c < T) :
  ∃ a>0,ξ.mass (ag A c (a/2)) < T/\T<=ξ.mass (ag A c a):= by
 let f:ℤ->ℕ:=fun k=>ξ.mass (ag A c ((2:Z) ^ k))
 have vl:∀ j k:ℤ,j<=k->f j<=f k:=fun j k hjk=>
  ξ.mass_mono (cU A c (by positivity) (zpow_le_zpow_right₀ one_le_two hjk))
   (an _ _ _)
 obtain ⟨r,hr,-,kk⟩:=ξ.exists_small_ellipse A c
 obtain ⟨n,hn⟩:=exists_pow_lt_of_lt_one hr (show (1/2:Z) < 1 by norm_num)
 have hsmall:f (-(n:ℤ)) < T:=by
  have e:(2:Z) ^ (-(n:ℤ))=(1/2) ^ n:=by rw[zpow_neg,zpow_natCast,one_div,inv_pow]
  calc f (-(n:ℤ))<=ξ.mass {c}:=
        ξ.mass_le_mass (fun p hp=>kk ⟨cU A c (by positivity)
          (by rw[e];exact hn.le) hp.1,hp.2⟩) (Set.toFinite _)
    _=ξ.mult c:=ξ.mass_singleton c
    _ < T:=hT
 obtain ⟨F,hF,kh⟩:=hinf.exists_subset_card_eq T
 set b:Z:=1+∑ p∈F,qf (A.symm (p-c)) with hρ
 obtain ⟨N,hN⟩:=pow_unbounded_of_one_lt b (show (1:Z) < 2 by norm_num)
 have hlarge:T<=f N:=by
  calc T=F.card:=kh.symm
    _<=∑ p∈F,ξ.mult p:=ξ.card_le_sum F (fun p hp=>hF hp)
    _<=f N:=ξ.sum_le_mass F (fun p hp=>?_) (ξ.locFin _ (an _ _ _))
  rw[al,zpow_natCast]
  have h1:qf (A.symm (p-c))<=∑ p∈F,qf (A.symm (p-c)):=
   single_le_sum (fun p _=>iM (A.symm (p-c))) hp
  have h3:(1:Z)<=2 ^ N:=one_le_pow₀ (by norm_num)
  nlinarith
 obtain ⟨k,hk,hkmin⟩:=Int.exists_least_of_bdd (P:=fun k=>T<=f k)
  ⟨-(n:ℤ),fun z hz=>by
   by_contra mu
   have:=vl z (-(n:ℤ)) (not_le.mp mu).le;omega⟩ ⟨N,hlarge⟩
 refine ⟨2 ^ k,by positivity,?_,hk⟩
 have hk1:¬ T<=f (k-1):=fun h=>by have:=hkmin _ h;omega
 have e:(2:Z) ^ k/2=2 ^ (k-1):=by rw[zpow_sub_one₀ two_ne_zero,div_eq_mul_inv]
 rw[e];exact not_le.mp hk1
def iterBound (D b:ℕ):ℕ->ℕ
 | 0=>b
 | j+1=>D*(1+iterBound D b j)
theorem Doubling.mass_le_iterBound {ξ:CountingMeasure} {D b:ℕ} (hD:ξ.Doubling D)
  (A:Pt ≃ₗ[Z] Pt) (c:Pt) {r:Z} (hr:0 < r) (hb:ξ.mass (ag A c r)<=b) (j:ℕ) :
  ξ.mass (ag A c (2 ^ j*r))<=iterBound D b j:= by
 induction j with
 | zero=>simpa[iterBound] using hb
 | succ j ih=>
  have:=hD.radius A c (r:=2 ^ j*r) (by positivity)
  rw[show 2*(2 ^ j*r)=2 ^ (j+1)*r by ring] at this
  simp only[iterBound]
  calc _<=D*(1+ξ.mass (ag A c (2 ^ j*r))):=this
    _<=D*(1+iterBound D b j):=by gcongr
end CountingMeasure
end BLBC
end
section
open Set Filter Topology
namespace BLBC
namespace CountingMeasure
noncomputable def jY {I:Type*} (e:I->Bool×Pt)
  (hfin:∀ s,Bornology.IsBounded s->{i | (e i).1=true/\(e i).2∈s}.Finite) :
  CountingMeasure where
 mult q:={i | e i=(true,q)}.ncard
 locFin s hs:= by
  refine((hfin s hs).image fun i=>(e i).2).subset ?_
  rintro q ⟨hq,qn⟩
  obtain ⟨i,hi⟩:=Set.nonempty_of_ncard_ne_zero qn;have hi':e i=(true,q):=hi
  exact ⟨i,⟨by rw[hi'],by rw[hi'];exact hq⟩,show (e i).2=q by rw[hi']⟩
def box (B:ℕ->ℕ) (N:ℕ):Set (ℕ×ℕ):={i | i.1<=N/\i.2 < B i.1}
theorem dY (B:ℕ->ℕ) (N:ℕ):(box B N).Finite:=by
 refine((Set.finite_Iic N).prod (Set.finite_Iio (∑ j∈Finset.range (N+1),B j))).subset ?_
 rintro i ⟨xs,xu⟩
 refine ⟨xs,?_⟩;simp only[Set.mem_Iio]
 exact xu.trans_le (single_le_sum (fun j _=>Nat.zero_le _)
  (Finset.mem_range.mpr (by omega)))
def ShellBound (e:ℕ×ℕ->Bool×Pt) (B:ℕ->ℕ):Prop:=
 ∀ i,(e i).1=true->(i.1:Z)<=‖(e i).2‖/\i.2 < B i.1
theorem ShellBound.mem_box {e:ℕ×ℕ->Bool×Pt} {B:ℕ->ℕ} (he:ShellBound e B)
  {i:ℕ×ℕ} (hi:(e i).1=true) {R:Z} (hR:‖(e i).2‖<=R):i∈box B ⌈R⌉₊:= by
 obtain ⟨h1,h2⟩:=he i hi;refine ⟨?_,h2⟩;have:(i.1:Z)<=⌈R⌉₊:=h1.trans (hR.trans (Nat.le_ceil R));exact_mod_cast this
theorem ShellBound.finite {e:ℕ×ℕ->Bool×Pt} {B:ℕ->ℕ} (he:ShellBound e B)
  {s:Set Pt} (hs:Bornology.IsBounded s) :
  {i | (e i).1=true/\(e i).2∈s}.Finite:= by
 obtain ⟨R,hR⟩:=hs.subset_closedBall 0
 exact(dY B ⌈R⌉₊).subset fun i hi=>
  he.mem_box hi.1 (mem_closedBall_zero_iff.mp (hR hi.2))
variable (ξ:CountingMeasure)
theorem bO {p:Pt} {j:ℕ} (h:⌊‖p‖⌋₊=j):‖p‖ < j+1:=by rw[<-h];exact Nat.lt_floor_add_one _
noncomputable def shellPts (j:ℕ):Z1 Pt:=
 (Set.Finite.subset (ξ.locFin (closedBall (0:Pt) (j+1)) isBounded_closedBall)
  (show {p:Pt | ⌊‖p‖⌋₊=j}∩Function.support ξ.mult⊆_ from fun _ hp=>
   ⟨mem_closedBall_zero_iff.mpr (bO hp.1).le,hp.2⟩)).toFinset
theorem fY {j:ℕ} {p:Pt}:p∈ξ.shellPts j↔⌊‖p‖⌋₊=j/\ξ.mult p≠0:=by simp[shellPts]
noncomputable def copies (j:ℕ):Z1 (Σ _:Pt,ℕ):=
 (ξ.shellPts j).sigma fun q=>Finset.range (ξ.mult q)
theorem mem_copies {j:ℕ} {x:Σ _:Pt,ℕ} :
  x∈ξ.copies j↔(⌊‖x.1‖⌋₊=j/\ξ.mult x.1≠0)/\x.2 < ξ.mult x.1:= by
 rw[copies,Finset.mem_sigma,fY,Finset.mem_range]
theorem card_copies_le (j:ℕ) :
  (ξ.copies j).card<=ξ.mass (closedBall (0:Pt) (j+1)):= by
 rw[copies,Finset.card_sigma];simp only[card_range];refine ξ.sum_le_mass _ (fun p hp=>?_) (ξ.locFin _ isBounded_closedBall);rw[Finset.mem_coe,fY] at hp;exact mem_closedBall_zero_iff.mpr (bO hp.1).le
noncomputable def enum (i:ℕ×ℕ):Bool×Pt:=
 if h:i.2 < (ξ.copies i.1).card then
  (true,((ξ.copies i.1).equivFin.symm ⟨i.2,h⟩).1.1)
 else (false,0)
theorem enum_shell {i:ℕ×ℕ} (hi:(ξ.enum i).1=true) :
  ⌊‖(ξ.enum i).2‖⌋₊=i.1/\i.2 < (ξ.copies i.1).card:= by
 unfold enum at hi ⊢
 split_ifs at hi ⊢ with h
 · have hm:=ξ.mem_copies.mp ((ξ.copies i.1).equivFin.symm ⟨i.2,h⟩).2
   exact ⟨hm.1.1,h⟩
theorem norm_enum_le (i:ℕ×ℕ):‖(ξ.enum i).2‖<=i.1+1:=by
 by_cases hi:(ξ.enum i).1=true
 · exact(bO (ξ.enum_shell hi).1).le
 · have:ξ.enum i=(false,0):= by
    unfold enum at hi ⊢
    split_ifs at hi ⊢
    · simp at hi
    · rfl
   rw[this,norm_zero];positivity
theorem shellBound_enum {B:ℕ->ℕ}
  (hB:∀ j:ℕ,ξ.mass (closedBall (0:Pt) (j+1))<=B j) :
  ShellBound ξ.enum B:=fun i hi=>by
 obtain ⟨h1,h2⟩:=ξ.enum_shell hi;refine ⟨?_,h2.trans_le ((ξ.card_copies_le _).trans (hB _))⟩;rw[<-h1];exact Nat.floor_le (norm_nonneg _)
theorem mult_eq_ncard_enum (q:Pt):ξ.mult q={i | ξ.enum i=(true,q)}.ncard:=by
 set j0:=⌊‖q‖⌋₊
 have hmemP:∀ c,c < ξ.mult q->(⟨q,c⟩:Σ _:Pt,ℕ)∈ξ.copies j0:=by
  intro c hc;exact ξ.mem_copies.mpr ⟨⟨rfl,Nat.ne_zero_of_lt hc⟩,hc⟩
 calc ξ.mult q=(↑(Finset.range (ξ.mult q)):Set ℕ).ncard:=by simp
   _={i | ξ.enum i=(true,q)}.ncard:= by
     apply Set.ncard_congr (fun c hc=>
       (j0,((ξ.copies j0).equivFin ⟨⟨q,c⟩,hmemP c (by simpa using hc)⟩:ℕ)))
     · intro c hc
       simp only[Zc,enum];rw[dif_pos (Fin.isLt _)];simp
     · intro c c' hc q7 h
       simp only[Prod.mk.injEq,true_and] at h;have:=(ξ.copies j0).equivFin.injective (Fin.ext h)
       simpa using this
     · rintro ⟨j,k⟩ hi
       simp only[Zc,enum] at hi
       split_ifs at hi with h
       · simp only[Prod.mk.injEq,true_and] at hi
         set y:=(ξ.copies j).equivFin.symm ⟨k,h⟩ with hy
         have hym:=y.2;obtain ⟨⟨q',c'⟩,hy'⟩:=y;simp only at hi;subst q'
         replace hym:=ξ.mem_copies.mp hym
         have hj:j0=j:=hym.1.1;subst hj
         refine ⟨c',by simpa using hym.2,?_⟩
         have hk:((ξ.copies j0).equivFin ⟨⟨q,c'⟩,hy'⟩:ℕ)=k:=by rw[hy,Equiv.apply_symm_apply]
         simp only[Prod.mk.injEq,true_and];exact hk
       · simp at hi
noncomputable def integral (ξ:CountingMeasure) (f:Pt->Z):Z:=
 ∑ᶠ p,(ξ.mult p:Z)*f p
def VagueTendsto (ξ:ℕ->CountingMeasure) (η:CountingMeasure):Prop:=
 ∀ f:Pt->Z,Continuous f->HasCompactSupport f->
  Tendsto (fun n=>(ξ n).integral f) atTop (𝓝 (η.integral f))
theorem b5 (ξ:CountingMeasure) (f:Pt->Z) :
  Function.support (fun p=>(ξ.mult p:Z)*f p)⊆
   Function.support ξ.mult∩Function.support f:= by
 intro p hp;rw[Function.mem_support] at hp
 exact ⟨fun h=>hp (by simp[h]),fun h=>hp (by simp[h])⟩
theorem mass_cast_eq_sum (ξ:CountingMeasure) {s:Set Pt}
  (hs:(s∩Function.support ξ.mult).Finite) :
  (ξ.mass s:Z)=∑ p∈hs.toFinset,(ξ.mult p:Z):= by
 rw[ξ.mass_eq_sum hs,Nat.cast_sum]
theorem mass_le_integral (ξ:CountingMeasure) {f:Pt->Z} {K S:Set Pt}
  (hf0:∀ p,0<=f p) (hf1:∀ p∈K,1<=f p) (hK:Bornology.IsBounded K)
  (hS:Bornology.IsBounded S) (hfS:Function.support f⊆S) :
  (ξ.mass K:Z)<=ξ.integral f:= by
 classical
 have hU:=ξ.locFin (K∪S) (hK.union hS);have hKf:=ξ.locFin K hK
 have kk:Function.support (fun p=>(ξ.mult p:Z)*f p)⊆↑hU.toFinset:=by
  intro p hp;have:=b5 ξ f hp;rw[Set.Finite.coe_toFinset];exact ⟨Or.inr (hfS this.2),this.1⟩
 rw[integral,finsum_eq_sum_of_support_subset _ kk,ξ.mass_cast_eq_sum hKf]
 calc ∑ p∈hKf.toFinset,(ξ.mult p:Z)
     <=∑ p∈hKf.toFinset,(ξ.mult p:Z)*f p:= by
       refine sum_le_sum fun p hp=>?_;rw[Set.Finite.mem_toFinset] at hp;have:=hf1 p hp.1;have h0:(0:Z)<=ξ.mult p:=Z6 _;nlinarith
   _<=∑ p∈hU.toFinset,(ξ.mult p:Z)*f p:= by
       refine sum_le_sum_of_subset_of_nonneg (fun p hp=>?_) fun p _ _=>
         mul_nonneg (Z6 _) (hf0 p)
       rw[Set.Finite.mem_toFinset] at hp ⊢;exact ⟨Or.inl hp.1,hp.2⟩
theorem integral_le_mass (ξ:CountingMeasure) {f:Pt->Z} {S:Set Pt}
  (hf1:∀ p,f p<=1) (hS:Bornology.IsBounded S)
  (hfS:Function.support f⊆S):ξ.integral f<=ξ.mass S:= by
 have hSf:=ξ.locFin S hS
 have kk:Function.support (fun p=>(ξ.mult p:Z)*f p)⊆↑hSf.toFinset:=by
  intro p hp;have:=b5 ξ f hp;rw[Set.Finite.coe_toFinset];exact ⟨hfS this.2,this.1⟩
 rw[integral,finsum_eq_sum_of_support_subset _ kk,ξ.mass_cast_eq_sum hSf];refine sum_le_sum fun p _=>?_;have h0:(0:Z)<=ξ.mult p:=Z6 _;nlinarith [hf1 p]
theorem cP {e:ℕ×ℕ->Bool×Pt} {B:ℕ->ℕ} (ζ:CountingMeasure)
  (he:∀ q,ζ.mult q={i | e i=(true,q)}.ncard) (hB:ShellBound e B)
  {f:Pt->Z} {R:Z} (hf:Function.support f⊆closedBall 0 R) :
  ζ.integral f =
   ∑ i∈(dY B ⌈R⌉₊).toFinset,if (e i).1=true then f (e i).2 else 0:= by
 classical
 set I:=(dY B ⌈R⌉₊).toFinset with hI
 set J:=I.filter (fun i=>(e i).1=true) with hJ
 rw[<-Finset.sum_filter,<-hJ,Finset.sum_comp f (fun i=>(e i).2)];rw[integral,finsum_eq_sum_of_support_subset _ (s:=J.image (fun i=>(e i).2)) ?_]
 · refine sum_congr rfl fun q _=>?_
   by_cases hfq:f q=0
   · simp[hfq]
   have hqR:‖q‖<=R:=mem_closedBall_zero_iff.mp (hf hfq)
   have hcount:{i | e i=(true,q)}.ncard=(J.filter (fun i=>(e i).2=q)).card:=by
    rw[<-Set.ncard_coe_finset];congr 1;ext i
    simp only[Zc,Finset.mem_coe,mem_filter,hJ,hI,
     Set.Finite.mem_toFinset]
    constructor
    · intro h
      have xs:(e i).1=true:=by rw[h]
      have xu:(e i).2=q:=by rw[h]
      exact ⟨⟨hB.mem_box xs (xu ▸ hqR),xs⟩,xu⟩
    · rintro ⟨⟨-,h1⟩,h2⟩
      exact Prod.ext h1 h2
   rw[nsmul_eq_mul,he,hcount]
 · intro q hq
   have qn:=b5 ζ f hq;have h1:=qn.1;rw[Function.mem_support,he] at h1;obtain ⟨i,hi⟩:=Set.nonempty_of_ncard_ne_zero h1;have hi':e i=(true,q):=hi
   have xs:(e i).1=true:=by rw[hi']
   have xu:(e i).2=q:=by rw[hi']
   rw[coe_image];refine ⟨i,?_,xu⟩;rw[Finset.mem_coe,hJ,mem_filter,hI,Set.Finite.mem_toFinset];exact ⟨hB.mem_box xs (xu ▸ mem_closedBall_zero_iff.mp (hf qn.2)),xs⟩
noncomputable def fO (S:Set Pt) (ε:Z) (p:Pt):Z:=max 0 (1-infDist p S/ε)
theorem ee (S:Set Pt) (ε:Z):Continuous (fO S ε):=
 Ze.max (Ze.sub ((Metric.continuous_infDist_pt S).div_const ε))
theorem eO (S:Set Pt) (ε:Z) (p:Pt):0<=fO S ε p:=le_max_left _ _
theorem gE (S:Set Pt) {ε:Z} (hε:0 < ε) (p:Pt):fO S ε p<=1:=by
 refine max_le zero_le_one ?_;have:=div_nonneg (Metric.infDist_nonneg (x:=p) (s:=S)) hε.le;linarith
theorem gF {S:Set Pt} (ε:Z) {p:Pt} (hp:p∈S):fO S ε p=1:=by simp[fO,Metric.infDist_zero_of_mem hp]
theorem aU (S:Set Pt) {ε:Z} (hε:0 < ε) :
  Function.support (fO S ε)⊆{p | infDist p S<=ε}:= by
 intro p hp;rw[Function.mem_support] at hp
 by_contra h
 apply hp
 rw[Zc,not_le] at h;refine le_antisymm (max_le le_rfl ?_) (eO _ _ _);rw[sub_nonpos,le_div_iff₀ hε];linarith
theorem bE {S:Set Pt} (hS:IsCompact S) (k5:S.Nonempty) (ε:Z) :
  IsCompact {p | infDist p S<=ε}:= by
 refine(hS.cthickening (r:=ε)).of_isClosed_subset
  (isClosed_le (Metric.continuous_infDist_pt S) Ze) fun p hp=>?_
 obtain ⟨y,hy,hdist⟩:=hS.exists_infDist_eq_dist k5 p;exact Metric.mem_cthickening_of_dist_le p y ε S hy (hdist ▸ hp)
theorem co {S:Set Pt} (hS:IsCompact S) (k5:S.Nonempty) {ε:Z}
  (hε:0 < ε):HasCompactSupport (fO S ε):=
 HasCompactSupport.intro (bE hS k5 ε) fun p hp=>by
  by_contra h
  exact hp (aU S hε h)
theorem VagueTendsto.mass_le_of_isCompact {ξ:ℕ->CountingMeasure} {a:CountingMeasure}
  (hv:VagueTendsto ξ a) {K:Set Pt} (hK:IsCompact K) :
  ∀ᶠ n in atTop,(ξ n).mass K<=a.mass K:= by
 rcases K.eq_empty_or_nonempty with rfl | k5
 · exact Eventually.of_forall fun n=>by simp[mass]
 have hS:=a.locFin _ (bE hK k5 1).isBounded
 obtain ⟨δ,hδ,hδlt⟩:=aD
  (S:=(fun p=>infDist p K) '' (({p | infDist p K<=1}∩
   Function.support a.mult) \ K))
  ((hS.sdiff (t:=K)).image _)
  (by
   rintro _ ⟨p,hp,rfl⟩
   exact(hK.isClosed.notMem_iff_infDist_pos k5).mp hp.2)
 set ε:=min δ 1 with hεdef
 have hε:0 < ε:=lt_min hδ one_pos
 have hT:Bornology.IsBounded {p | infDist p K<=ε}:=
  (bE hK k5 ε).isBounded
 have hηT:a.mass {p | infDist p K<=ε}<=a.mass K:=by
  refine a.mass_le_mass (fun p hp=>?_) (a.locFin K hK.isBounded)
  by_contra hpK
  have h1:infDist p K<=1:=hp.1.trans (min_le_right _ _);have:=hδlt _ ⟨p,⟨⟨h1,hp.2⟩,hpK⟩,rfl⟩;have h2:infDist p K<=ε:=hp.1;linarith [min_le_left δ 1]
 have w6:=hv _ (ee K ε) (co hK k5 hε)
 have x4:a.integral (fO K ε)<=a.mass K:=
  (a.integral_le_mass (gE K hε) hT
   (aU K hε)).trans (by exact_mod_cast hηT)
 filter_upwards [w6.eventually (gt_mem_nhds (show a.integral (fO K ε) <
  a.integral (fO K ε)+1/2 by linarith))] with n hn
 have x3:((ξ n).mass K:Z)<=(ξ n).integral (fO K ε):=
  (ξ n).mass_le_integral (eO K ε) (fun p hp=>(gF ε hp).ge)
   hK.isBounded hT (aU K hε)
 have:((ξ n).mass K:Z) < a.mass K+1:=by linarith
 exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast this)
theorem VagueTendsto.mass_le_of_isOpen {ξ:ℕ->CountingMeasure} {a:CountingMeasure}
  (hv:VagueTendsto ξ a) {G:Set Pt} (hG:IsOpen G) (hGb:Bornology.IsBounded G) :
  ∀ᶠ n in atTop,a.mass G<=(ξ n).mass G:= by
 have hF:=a.locFin G hGb
 set F:=G∩Function.support a.mult with hFdef
 rcases F.eq_empty_or_nonempty with hF0 | k5
 · refine Eventually.of_forall fun n=>?_
   rw[show a.mass G=0 from a.mass_eq_zero fun p hp=>by by_contra h;exact(hF0 ▸ (⟨hp,h⟩:p∈F):p∈(∅:Set Pt))]
   exact Nat.zero_le _
 obtain ⟨R,hR⟩:=hGb.subset_closedBall 0
 have hGc:(Gᶜ).Nonempty:=by
  refine ⟨((|R| + 1:Z),(0:Z)),fun h=>?_⟩;have:=mem_closedBall_zero_iff.mp (hR h)
  rw[Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_zero,
   abs_of_pos (by positivity:(0:Z) < |R| + 1)] at this
  have:=(le_max_left _ _).trans this;linarith [le_abs_self R]
 obtain ⟨δ,hδ,hδlt⟩:=aD (S:=(fun q=>infDist q Gᶜ) '' F)
  (hF.image _)
  (by
   rintro _ ⟨q,hq,rfl⟩
   exact(hG.isClosed_compl.notMem_iff_infDist_pos hGc).mp (by simpa using hq.1))
 set ε:=δ/2 with hεdef
 have hε:0 < ε:=by positivity
 have hFc:IsCompact F:=hF.isCompact
 have hsubG:{p | infDist p F<=ε}⊆G:=by
  intro p hp;obtain ⟨q,hq,hdist⟩:=hFc.exists_infDist_eq_dist k5 p
  by_contra hpG
  have h1:=hδlt _ ⟨q,hq,rfl⟩;have h2:infDist q Gᶜ<=dist q p:=Metric.infDist_le_dist_of_mem hpG;have h3:dist p q<=ε:=hdist ▸ hp;rw[dist_comm] at h3;linarith
 have w6:=hv _ (ee F ε) (co hFc k5 hε)
 have x3:(a.mass G:Z)<=a.integral (fO F ε):=by
  have h1:a.mass G<=a.mass F:=
   a.mass_le_mass (fun p hp=>hp) (hF.subset inter_subset_left)
  exact(by exact_mod_cast h1:(a.mass G:Z)<=a.mass F).trans
   (a.mass_le_integral (eO F ε) (fun p hp=>(gF ε hp).ge)
    (hF.isBounded) hGb ((aU F hε).trans hsubG))
 filter_upwards [w6.eventually (lt_mem_nhds (show a.integral (fO F ε)-1/2 <
  a.integral (fO F ε) by linarith))] with n hn
 have x4:(ξ n).integral (fO F ε)<=(ξ n).mass G:=
  (ξ n).integral_le_mass (gE F hε) hGb
   ((aU F hε).trans hsubG)
 have:(a.mass G:Z) < (ξ n).mass G+1:=by linarith
 exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
def EventuallyDoubling (ξ:ℕ->CountingMeasure) (D:ℕ):Prop:=
 ∀ (A:Pt ≃ₗ[Z] Pt) (c:Pt),∀ᶠ n in atTop,
  (ξ n).mass (ag A c 2)<=D*(1+(ξ n).mass (ag A c 1))
theorem EventuallyDoubling.of_forall {ξ:ℕ->CountingMeasure} {D:ℕ}
  (hD:∀ n,(ξ n).Doubling D):EventuallyDoubling ξ D:=fun A c=>
 Eventually.of_forall fun n=>hD n A c
end CountingMeasure
open CountingMeasure
theorem cu (ξ:ℕ->CountingMeasure)
  (hbd:∀ K:Set Pt,IsCompact K->∃ B:ℕ,∀ n,(ξ n).mass K<=B) :
  ∃ (φ:ℕ->ℕ) (a:CountingMeasure),StrictMono φ/\VagueTendsto (fun n=>ξ (φ n)) a:= by
 choose B hB using fun j:ℕ=>hbd (closedBall (0:Pt) (j+1)) (isCompact_closedBall _ _)
 set E:ℕ->(ℕ×ℕ->Bool×Pt):=fun n=>(ξ n).enum with hEdef
 set S:Set (ℕ×ℕ->Bool×Pt):=
  Set.pi univ (fun i=>univ×ˢ closedBall (0:Pt) (i.1+1)) with hSdef
 have hS:IsCompact S:=
  isCompact_univ_pi fun i=>isCompact_univ.prod (isCompact_closedBall _ _)
 have hES:∀ n,E n∈S:=fun n i _=>
  ⟨trivial,mem_closedBall_zero_iff.mpr ((ξ n).norm_enum_le i)⟩
 obtain ⟨e,-,φ,hφ,w6⟩:=hS.tendsto_subseq hES
 have hcoord:∀ i,Tendsto (fun n=>E (φ n) i) atTop (𝓝 (e i)):=fun i=>
  tendsto_pi_nhds.mp w6 i
 have hflag:∀ i,∀ᶠ n in atTop,(E (φ n) i).1=(e i).1:=fun i=>by
  have h:=(continuous_fst.tendsto _).comp (hcoord i);rw[nhds_discrete Bool] at h;exact tendsto_pure.mp h
 have hpt:∀ i,Tendsto (fun n=>(E (φ n) i).2) atTop (𝓝 (e i).2):=fun i=>
  (continuous_snd.tendsto _).comp (hcoord i)
 have hEB:∀ n,ShellBound (E n) B:=fun n=>(ξ n).shellBound_enum fun j=>hB j n
 have heB:ShellBound e B:=by
  intro i hi;have wc:∀ᶠ n in atTop,(E (φ n) i).1=true:=(hflag i).mono fun n hn=>hn.trans hi;obtain ⟨n,hn⟩:=wc.exists;refine ⟨?_,(hEB (φ n) i hn).2⟩
  exact(isClosed_le Ze continuous_norm).mem_of_tendsto (hpt i)
   (wc.mono fun n hn=>(hEB (φ n) i hn).1)
 let a:=jY e fun s hs=>heB.finite hs
 refine ⟨φ,a,hφ,fun f hf hfc=>?_⟩;obtain ⟨R,hR⟩:=hfc.isCompact.isBounded.subset_closedBall 0;have hfR:Function.support f⊆closedBall 0 R:=(subset_tsupport f).trans hR;have hη:=cP a (fun q=>rfl) heB hfR
 have hξ:∀ n,(ξ (φ n)).integral f=∑ i∈(dY B ⌈R⌉₊).toFinset,
   if (E (φ n) i).1=true then f (E (φ n) i).2 else 0:=fun n=>
  cP (ξ (φ n)) (ξ (φ n)).mult_eq_ncard_enum (hEB (φ n)) hfR
 simp only[hξ,hη];refine tendsto_finsetSum _ fun i _=>?_
 by_cases hi:(e i).1=true
 · simp only[hi,ite_true]
   refine((hf.tendsto _).comp (hpt i)).congr' ?_
   filter_upwards [hflag i] with n hn
   simp[hn.trans hi]
 · simp only[hi]
   refine tendsto_const_nhds.congr' ?_
   filter_upwards [hflag i] with n hn
   simp[hn,hi]
theorem cJ {ξ:ℕ->CountingMeasure} {a:CountingMeasure} {D:Z}
  (hv:VagueTendsto ξ a)
  (hD:∀ (A:Pt ≃ₗ[Z] Pt) (c:Pt),∀ᶠ n in atTop,
   ((ξ n).mass (ag A c 2):Z)<=D*(1+(ξ n).mass (ag A c 1)))
  (A:Pt ≃ₗ[Z] Pt) (c:Pt) :
  (a.mass (ag A c 2):Z)<=D*(1+a.mass (ag A c 1)):= by
 have hS:=a.locFin _ (an A c 2)
 obtain ⟨δ,hδ,hδlt⟩:=aD
  (S:=(fun p=>qf (A.symm (p-c))-1) ''
   ((ag A c 2∩Function.support a.mult) \ ag A c 1))
  ((hS.sdiff (t:=ag A c 1)).image _)
  (by
   rintro _ ⟨p,hp,rfl⟩
   have:=hp.2;rw[al] at this;simp only[one_pow,not_le] at this;linarith)
 set ε:Z:=min (δ/3) 1 with hεdef
 have hε:0 < ε:=by positivity
 have hε1:ε<=1:=min_le_right _ _;have hεδ:ε<=δ/3:=min_le_left _ _
 have hmass:a.mass (ag A c (1+ε))<=a.mass (ag A c 1):=by
  refine a.mass_le_mass (fun p hp=>?_) (a.locFin _ (an A c 1))
  by_contra hp1
  have hp2:p∈ag A c 2:=cU A c (by positivity) (by linarith) hp.1
  have h1:=hδlt _ ⟨p,⟨⟨hp2,hp.2⟩,hp1⟩,rfl⟩;have h2:=al.mp hp.1;nlinarith
 have hε':(0:Z) < 1+ε:=by positivity
 have mm:∀ᶠ n in atTop,((ξ n).mass (ag A c (2*(1+ε))):Z)<=
   D*(1+(ξ n).mass (ag A c (1+ε))):= by
  have:=hD ((smulOfNeZero Z Pt (1+ε) hε'.ne').trans A) c
  simpa only [cy A c hε',mul_one,mul_comm (1+ε) 2] using this
 have hGb:Bornology.IsBounded (cc A c (2*(1+ε))):=
  (an A c (2*(1+ε))).subset (c5 _ _ _)
 obtain ⟨n,⟨xf,xg⟩,hn3⟩:=((hv.mass_le_of_isCompact (bd A c (1+ε))).and
  (hv.mass_le_of_isOpen (fC A c (2*(1+ε))) hGb) |>.and mm).exists
 have hD0:0<=D:=by
  by_contra hneg
  have h1:(0:Z)<=(ξ n).mass (ag A c (2*(1+ε))):=Z6 _
  have h2:(0:Z) < 1+(ξ n).mass (ag A c (1+ε)):=by positivity
  nlinarith [not_le.mp hneg]
 have h2E:a.mass (ag A c 2)<=(ξ n).mass (ag A c (2*(1+ε))):=
  calc a.mass (ag A c 2)<=a.mass (cc A c (2*(1+ε))):=
        a.mass_mono (dd A c (by norm_num) (by linarith)) hGb
    _<=(ξ n).mass (cc A c (2*(1+ε))):=xg
    _<=(ξ n).mass (ag A c (2*(1+ε))):=
        (ξ n).mass_mono (c5 _ _ _) (an _ _ _)
 have hn1':((ξ n).mass (ag A c (1+ε)):Z)<=a.mass (ag A c (1+ε)):=by exact_mod_cast xf
 have hmass':(a.mass (ag A c (1+ε)):Z)<=a.mass (ag A c 1):=by exact_mod_cast hmass
 calc (a.mass (ag A c 2):Z)<=(ξ n).mass (ag A c (2*(1+ε))):= by
       exact_mod_cast h2E
   _<=D*(1+(ξ n).mass (ag A c (1+ε))):=hn3
   _<=D*(1+a.mass (ag A c (1+ε))):=by gcongr
   _<=D*(1+a.mass (ag A c 1)):=by gcongr
theorem cf {ξ:ℕ->CountingMeasure} {a:CountingMeasure} {D:ℕ}
  (hv:VagueTendsto ξ a) (hD:EventuallyDoubling ξ D):a.Doubling D:= by
 intro A c
 have h:=cJ (D:=D) hv
  (fun A c=>(hD A c).mono fun n hn=>by exact_mod_cast hn) A c
 exact_mod_cast h
end BLBC
end
section
open MeasureTheory Set Filter Topology
namespace BLBC
namespace EllipseMeasure
noncomputable def sig (θ:Z) (u:Pt):Z:=-(Real.cos θ*u.1+Real.sin θ*u.2)
noncomputable def tau (θ:Z) (u:Pt):Z:=-(Real.sin θ*u.1)+Real.cos θ*u.2
noncomputable def gV (θ:Z):Set Pt:={u | |tau θ u|<=(sig θ u+3)/5}
noncomputable def cF (θ:Z):Set Pt:={u | u∈gV θ/\sig θ u < -1/2}
theorem dl (a:Z) (u:Pt):sig a u ^ 2+tau a u ^ 2=qf u:=by
 simp only[sig,tau,qf]
 linear_combination (u.1 ^ 2+u.2 ^ 2)*Real.sin_sq_add_cos_sq a
theorem ka (a:Z) (u v:Pt):sig a (u+v)=sig a u+sig a v:=by simp only[sig,Prod.fst_add,Prod.snd_add];ring
theorem j8 (a:Z) (u v:Pt):tau a (u+v)=tau a u+tau a v:=by simp only[tau,Prod.fst_add,Prod.snd_add];ring
theorem g9 (b a:Z) (u:Pt):sig b (a • u)=a*sig b u:=by simp only[sig,Prod.smul_fst,Prod.smul_snd,smul_eq_mul];ring
theorem g5 (b a:Z) (u:Pt):tau b (a • u)=a*tau b u:=by simp only[tau,Prod.smul_fst,Prod.smul_snd,smul_eq_mul];ring
theorem j9 (a:Z) (u v:Pt):sig a (u-v)=sig a u-sig a v:=by simp only[sig,Prod.fst_sub,Prod.snd_sub];ring
theorem j7 (a:Z) (u v:Pt):tau a (u-v)=tau a u-tau a v:=by simp only[tau,Prod.fst_sub,Prod.snd_sub];ring
noncomputable def ju (θ:Z):Pt →ₗ[Z] Z:=
 -(Real.cos θ • LinearMap.fst Z Z Z+Real.sin θ • LinearMap.snd Z Z Z)
theorem iU (a:Z) (u:Pt):ju a u=sig a u:=by simp[ju,sig]
theorem jq (c:Z):Convex Z (gV c):=by
 intro x hx y hy a b ha hb vz;simp only[gV,Zc] at hx hy ⊢;rw[ka,j8,g9,g9,g5,g5];rw[abs_le] at hx hy ⊢;obtain ⟨hx1,hx2⟩:=hx;obtain ⟨hy1,hy2⟩:=hy;constructor
 · nlinarith [Z8 hx1 ha,Z8 hy1 hb]
 · nlinarith [Z8 hx2 ha,Z8 hy2 hb]
theorem dI {a:Z} {u:Pt} (hu:u∈gV a):-3<=sig a u:=by
 have:=(abs_nonneg (tau a u)).trans hu;linarith
theorem ek {a:Z} {u:Pt} (hu:u∈gV a) (hs:|sig a u|<=1/2) :
  qf u<=1:= by
 rw[<-dl a u];have h1:=abs_le.mp hs;have h2:=abs_le.mp (show |tau a u|<=(sig a u+3)/5 from hu);nlinarith
theorem eV {a:Z} {u:Pt} (hu:u∈cF a):qf u<=4 ^ 2:=by
 rw[<-dl a u];have h0:=dI hu.1;have h1:=hu.2;have h2:=abs_le.mp (show |tau a u|<=(sig a u+3)/5 from hu.1);nlinarith
noncomputable def gU:Z1 ℤ:=Finset.Icc (-16) 16
noncomputable def ang (j:ℤ):Z:=j*Real.pi/16
theorem iF {u:Pt} (h1:1 < qf u) (h2:qf u<=2 ^ 2) :
  ∃ j∈gU,u∈cF (ang j):= by
 set z:ℂ:=⟨u.1,u.2⟩ with hz
 have hu0:z≠0:=by
  intro h
  have e1:u.1=0:=by simpa[hz] using congrArg Complex.re h
  have e2:u.2=0:=by simpa[hz] using congrArg Complex.im h
  simp[qf,e1,e2] at h1;linarith
 have hnorm:‖z‖ ^ 2=qf u:=by rw[Complex.sq_norm,Complex.normSq_apply];simp[hz,qf];ring
 have xh:0<=‖z‖:=norm_nonneg _
 have xf:1 < ‖z‖:=by nlinarith
 have xg:‖z‖<=2:=by nlinarith
 set α:=Complex.arg z with hα
 have hcos:u.1=‖z‖ * Real.cos α:=by rw[hα,Complex.cos_arg hu0];field_simp;rfl
 have hsin:u.2=‖z‖ * Real.sin α:=by rw[hα,Complex.sin_arg];field_simp;rfl
 set j:ℤ:=round (α*16/Real.pi) with hj
 have hpi:=Real.pi_pos;have hround:=abs_sub_round (α*16/Real.pi);rw[<-hj] at hround;have hαlo:=Complex.neg_pi_lt_arg z;have hαhi:=Complex.arg_le_pi z;rw[<-hα] at hαlo hαhi
 have hx:|α-ang j|<=Real.pi/32:=by
  have e:α-ang j=(Real.pi/16)*(α*16/Real.pi-j):=by simp only[ang];field_simp
  rw[e,abs_mul,abs_of_pos (by positivity)]
  calc Real.pi/16 * |α*16/Real.pi-j|<=Real.pi/16*(1/2):=by gcongr
    _=Real.pi/32:=by ring
 refine ⟨j,?_,?_⟩
 · have hb:|(j:Z)|<=33/2:= by
    have hy:|α*16/Real.pi|<=16:=by
     rw[abs_le];constructor
     · rw[le_div_iff₀ hpi];linarith
     · rw[div_le_iff₀ hpi];linarith
    have:=abs_sub_abs_le_abs_sub (j:Z) (α*16/Real.pi);rw[abs_sub_comm] at this;linarith
   have hj1:j<=16:=by
    have:(j:Z) < 17:=by linarith [(abs_le.mp hb).2]
    have:j < 17:=by exact_mod_cast this
    omega
   have hj2:-16<=j:=by
    have:(-17:Z) < j:=by linarith [(abs_le.mp hb).1]
    have:(-17:ℤ) < j:=by exact_mod_cast this
    omega
   simp only[gU,Finset.mem_Icc];exact ⟨hj2,hj1⟩
 · set x:=α-ang j with hxdef
   have hsig:sig (ang j) u=-(‖z‖ * Real.cos x):=by rw[hxdef,Real.cos_sub,sig,hcos,hsin];ring
   have htau:tau (ang j) u=‖z‖ * Real.sin x:=by rw[hxdef,Real.sin_sub,tau,hcos,hsin];ring
   have hpi':Real.pi < 3.15:=Real.pi_lt_d2
   have hxs:|x|<=1/10:=by linarith
   have hx2:x ^ 2<=1/100:=by
    have:=sq_abs x;nlinarith [abs_nonneg x]
   have hc:=Real.one_sub_sq_div_two_le_cos (x:=x);have my:=Real.cos_le_one x;have hs:=(Real.abs_sin_le_abs (x:=x)).trans hxs;refine ⟨?_,?_⟩
   · simp only[gV,Zc]
     rw[hsig,htau,abs_mul,abs_of_nonneg xh];nlinarith [abs_nonneg (Real.sin x)]
   · rw[hsig]
     nlinarith
noncomputable def gH (L:Pt ≃ₗ[Z] Pt) (c p:Pt) (r:Z):Pt →ᵃ[Z] Pt where
 toFun z:=L.symm (r⁻¹ • (z-p)-c)
 linear:=L.symm.toLinearMap ∘ₗ (r⁻¹ • LinearMap.id)
 map_vadd' z v:= by
  simp only[vadd_eq_add,LinearMap.coe_comp,LinearEquiv.coe_coe,Function.comp_apply,
   LinearMap.smul_apply,LinearMap.id_coe,id_eq]
  rw[<-map_add];congr 1;rw[add_sub_assoc,smul_sub,smul_add,smul_sub]
  abel
theorem fs (L:Pt ≃ₗ[Z] Pt) (c p:Pt) (r:Z) (z:Pt) :
  gH L c p r z=L.symm (r⁻¹ • (z-p)-c):=rfl
open scoped Classical
noncomputable def fQ (k M A:ℕ):Prop:=
 ∀ P:Z1 Pt,InF k M P->∀ s:Pt →ᵃ[Z] Z,
   (∀ p∈P,-3<=s p)->
   (P.filter (fun p=>s p < -1/2)).card<=(P.filter (fun p=>1/2 < s p)).card->
   (P.filter (fun p=>s p < -1/2)).card<=
    A*(1+(P.filter (fun p=>|s p|<=1/2)).card)
theorem jF {k M A:ℕ} (hA:fQ k M A) {P:Z1 Pt} (hP:InF k M P)
  (f:Pt →ᵃ[Z] Pt) (a:Z)
  (hgap:(P.filter (fun z=>f z∈cF a)).card<=
   (P.filter (fun z=>f z∈gV a/\1/2 < sig a (f z))).card) :
  (P.filter (fun z=>f z∈cF a)).card<=
   A*(1+(P.filter (fun z=>qf (f z)<=1 ^ 2)).card):= by
 set W:=P.filter (fun z=>z∈f ⁻¹' gV a) with hWdef
 have hW:InF k M W:=
  hP.island ((aF P).inter_convex ((jq a).affine_preimage f))
 set s:Pt →ᵃ[Z] Z:=(ju a).toAffineMap.comp f with hsdef
 have hs:∀ z,s z=sig a (f z):=fun z=>iU a (f z)
 have e1:W.filter (fun z=>s z < -1/2)=P.filter (fun z=>f z∈cF a):=by
  ext z;simp only[hWdef,mem_filter,hs,mem_preimage];simp only[cF,Zc]
  tauto
 have e2:W.filter (fun z=>1/2 < s z) =
   P.filter (fun z=>f z∈gV a/\1/2 < sig a (f z)):= by
  ext z;simp only[hWdef,mem_filter,hs,mem_preimage]
  tauto
 have e3:(W.filter (fun z=>|s z|<=1/2)).card<=
   (P.filter (fun z=>qf (f z)<=1 ^ 2)).card:= by
  refine Z2 fun z hz=>?_;simp only[hWdef,mem_filter,hs,mem_preimage] at hz ⊢
  exact ⟨hz.1.1,by rw[one_pow];exact ek hz.1.2 hz.2⟩
 have key:=hA W hW s (fun z hz=>by rw[hs];exact dI (Z3 hz).2) (by rw[e1,e2];exact hgap)
 rw[e1] at key
 exact key.trans (by gcongr)
theorem it {k M A:ℕ} (hA:fQ k M A) {P:Z1 Pt} (hP:InF k M P)
  (f:Pt →ᵃ[Z] Pt)
  (hgap:∀ j∈gU,(P.filter (fun z=>f z∈cF (ang j))).card<=
   (P.filter (fun z=>f z∈gV (ang j)/\1/2 < sig (ang j) (f z))).card) :
  (P.filter (fun z=>qf (f z)<=2 ^ 2)).card<=
   (1+gU.card*A)*(1+(P.filter (fun z=>qf (f z)<=1 ^ 2)).card):= by
 set N:=(P.filter (fun z=>qf (f z)<=1 ^ 2)).card with hN
 have kk:P.filter (fun z=>qf (f z)<=2 ^ 2)⊆P.filter (fun z=>qf (f z)<=1 ^ 2)∪
   gU.biUnion (fun j=>P.filter (fun z=>f z∈cF (ang j))):= by
  intro z hz;rw[mem_filter] at hz;rw[Finset.mem_union]
  by_cases h1:qf (f z)<=1 ^ 2
  · exact Or.inl (Z4 ⟨hz.1,h1⟩)
  · right
    obtain ⟨j,hj,hjs⟩:=iF (by rw[one_pow] at h1;linarith) hz.2
    exact Finset.mem_biUnion.mpr ⟨j,hj,Z4 ⟨hz.1,hjs⟩⟩
 calc (P.filter (fun z=>qf (f z)<=2 ^ 2)).card
     <=N+(gU.biUnion (fun j=>P.filter (fun z=>f z∈cF (ang j)))).card:=
       (Z2 kk).trans (Finset.card_union_le _ _)
   _<=N+∑ j∈gU,(P.filter (fun z=>f z∈cF (ang j))).card:= by gcongr;exact card_biUnion_le
   _<=N+∑ j∈gU,A*(1+N):= by
       gcongr with j hj;exact jF hA hP f (ang j) (hgap j hj)
   _<=(1+gU.card*A)*(1+N):= by
       rw[sum_const,smul_eq_mul];nlinarith
noncomputable def fX (Q:Z1 Pt):CountingMeasure where
 mult w:=if w∈Q then 1 else 0
 locFin s _:=Q.finite_toSet.subset fun w hw=>by
  by_contra h
  have h':w∉Q:=fun hq=>h hq
  exact hw.2 (by simp[h'])
theorem iB (Q:Z1 Pt) (s:Set Pt) :
  (fX Q).mass s=(Q.filter (·∈s)).card:= by
 unfold CountingMeasure.mass;rw[finsum_mem_eq_sum_of_inter_support_eq _ (t:=Q.filter (·∈s)),Finset.card_eq_sum_ones]
 · refine sum_congr rfl fun w hw=>?_
   simp[fX,(Z3 hw).1]
 · ext w
   simp only[fX,mem_inter_iff,Function.mem_support,ne_eq,ite_eq_right_iff,
    Classical.not_imp,coe_filter,Zc]
   tauto
noncomputable def jM (Q:Z1 Pt) (p:Pt) (r:Z):CountingMeasure:=
 fX (Q.image (fun z=>r⁻¹ • (z-p)))
theorem iN (Q:Z1 Pt) (p:Pt) {r:Z} (hr:r≠0) (s:Set Pt) :
  (jM Q p r).mass s=(Q.filter (fun z=>r⁻¹ • (z-p)∈s)).card:= by
 rw[jM,iB,filter_image,Finset.card_image_of_injective];intro a b h;have:=smul_right_injective Pt (inv_ne_zero hr) h
 simpa using this
theorem cn (Q:Z1 Pt) (p:Pt) {r:Z} (hr:r≠0) (L:Pt ≃ₗ[Z] Pt)
  (c:Pt) (a:Z) :
  (jM Q p r).mass (ag L c a)=(Q.filter (fun z=>qf (gH L c p r z)<=a ^ 2)).card:= by
 rw[iN Q p hr];congr 1;refine filter_congr fun z _=>?_;rw[al,fs]
theorem fw {r:Z} (hr:0 < r) (v:Pt) (a:Z) :
  qf (r⁻¹ • v)<=a ^ 2↔qf v<=(r*a) ^ 2:= by
 rw[iY,inv_pow,inv_mul_le_iff₀ (by positivity),mul_pow]
theorem eD (Q:Z1 Pt) (p:Pt) {r:Z} (hr:0 < r) (a:Z) :
  (jM Q p r).mass (dO a)=(Q.filter (fun z=>qf (z-p)<=(r*a) ^ 2)).card:= by
 rw[dO,cn Q p hr.ne'];congr 1;refine filter_congr fun z _=>?_
 rw[fs,refl_symm,refl_apply,sub_zero,
  fw hr]
theorem i5 (Q:Z1 Pt) (p:Pt) {r:Z} (hr:r≠0) (s:Set Pt) :
  (jM Q p r).mass s<=Q.card:= by
 rw[iN Q p hr];exact card_filter_le _ _
theorem eH (Q:Z1 Pt) (p:Pt) {T:ℕ} (hT:2<=T) (hQ:T<=Q.card) :
  ∃ r>0,(Q.filter (fun z=>qf (z-p)<=(r/2) ^ 2)).card < T/\
   T<=(Q.filter (fun z=>qf (z-p)<=r ^ 2)).card/\
   ∀ ε>0,T<=(Q.filter (fun z=>qf (z-p)<=ε ^ 2)).card->r<=ε:= by
 have hQne:Q.Nonempty:=Finset.card_pos.mp (by omega)
 set V:=(Q.image (fun z=>qf (z-p))).filter
  (fun v=>T<=(Q.filter (fun z=>qf (z-p)<=v)).card) with hV
 have hVne:V.Nonempty:=by
  set vm:=(Q.image (fun z=>qf (z-p))).max' (hQne.image _)
  refine ⟨vm,Z4 ⟨Finset.max'_mem _ _,?_⟩⟩
  rw[filter_true_of_mem fun z hz=>
   Finset.le_max' _ _ (mem_image_of_mem (fun z=>qf (z-p)) hz)]
  exact hQ
 set v₀:=V.min' hVne
 have hkey:∀ v,T<=(Q.filter (fun z=>qf (z-p)<=v)).card->v₀<=v:=by
  intro v hv
  set F:=Q.filter (fun z=>qf (z-p)<=v) with hF
  have hFne:F.Nonempty:=Finset.card_pos.mp (by omega)
  set v':=(F.image (fun z=>qf (z-p))).max' (hFne.image _)
  obtain ⟨z₀,hz₀,hz0v⟩:=Z5 (Finset.max'_mem (F.image (fun z=>qf (z-p)))
   (hFne.image _))
  have hv'v:v'<=v:=by
   calc v'=qf (z₀-p):=hz0v.symm
     _<=v:=(Z3 hz₀).2
  have hcnt:F.card<=(Q.filter (fun z=>qf (z-p)<=v')).card:=by
   refine Z2 fun z hz=>Z4
    ⟨(Z3 hz).1,
     Finset.le_max' _ _ (mem_image_of_mem (fun z=>qf (z-p)) hz)⟩
  have hv'V:v'∈V:=by
   refine Z4 ⟨?_,by omega⟩
   exact Finset.mem_image.mpr ⟨z₀,(Z3 hz₀).1,hz0v⟩
  exact(Finset.min'_le V v' hv'V).trans hv'v
 have hv0V:v₀∈V:=Finset.min'_mem V hVne;have hTv0:T<=(Q.filter (fun z=>qf (z-p)<=v₀)).card:=(Z3 hv0V).2
 have hv₀pos:0 < v₀:=by
  by_contra hneg
  push Not at hneg
  have:(Q.filter (fun z=>qf (z-p)<=v₀)).card<=1:= by
   calc (Q.filter (fun z=>qf (z-p)<=v₀)).card<=({p}:Z1 Pt).card:= by
         refine Z2 fun z hz=>?_;have h:=(Z3 hz).2
         have:z-p=0:= by
           by_contra k5
           have:=jw k5;linarith
         simp[sub_eq_zero.mp this]
     _=1:=Finset.card_singleton p
  omega
 refine ⟨Real.sqrt v₀,Real.sqrt_pos.mpr hv₀pos,?_,?_,?_⟩
 · have e:(Real.sqrt v₀/2) ^ 2=v₀/4:= by
    rw[div_pow,sq_sqrt hv₀pos.le];ring
   rw[e]
   by_contra h
   push Not at h;have:=hkey _ h;linarith
 · rwa[sq_sqrt hv₀pos.le]
 · intro ε hε h
   calc Real.sqrt v₀<=Real.sqrt (ε ^ 2):=sqrt_le_sqrt (hkey _ h)
     _=ε:=sqrt_sq hε.le
theorem gq {z p:Pt} {ε:Z} (h:dist z p < ε/2):qf (z-p)<=ε ^ 2:=by
 rw[dist_eq_norm] at h
 have h1:|(z-p).1| < ε/2:=by have:=norm_fst_le (z-p);rw[Real.norm_eq_abs] at this;linarith
 have h2:|(z-p).2| < ε/2:=by have:=norm_snd_le (z-p);rw[Real.norm_eq_abs] at this;linarith
 have h0:0<=‖z-p‖:=norm_nonneg _;unfold qf;have e1:=sq_abs (z-p).1;have e2:=sq_abs (z-p).2;nlinarith [abs_nonneg (z-p).1,abs_nonneg (z-p).2]
theorem eK {P:ℕ->Z1 Pt} {hP:∀ n,(P n).Nonempty}
  {μ:PM Pt}
  (w6:Tendsto (fun n=>ac id (P n) (hP n)) atTop (𝓝 μ))
  (kh:Tendsto (fun n=>(P n).card) atTop atTop) {p:Pt}
  (hp:aj (μ:Measure Pt) p) (T:ℕ) {ε:Z} (hε:0 < ε) :
  ∀ᶠ n in atTop,T<=((P n).filter (fun z=>qf (z-p)<=ε ^ 2)).card:= by
 set m:=((μ:Measure Pt) (ball p (ε/2))).toReal with hm
 have hm0:0 < m:=toReal_pos (hp _ (by positivity)).ne' (Z7 _ _)
 have h1:=ad (f:=fun _=>id) w6 isOpen_ball
  (show m/2 < m by linarith)
 have h2:=kh.eventually_ge_atTop ⌈2*T/m⌉₊
 filter_upwards [h1,h2] with n xf xg
 have h3:(2*T/m:Z)<=(P n).card:=(Nat.le_ceil _).trans (by exact_mod_cast xg)
 have h4:(T:Z)<=m/2*(P n).card:=by rw[div_le_iff₀ hm0] at h3;linarith
 have h5:aa id (P n) (ball p (ε/2))<=
   ((P n).filter (fun z=>qf (z-p)<=ε ^ 2)).card:=
  Z2 fun z hz=>by
   rw[mem_filter] at hz ⊢;exact ⟨hz.1,gq (mem_ball.mp hz.2)⟩
 have:(T:Z) < aa id (P n) (ball p (ε/2)):= by have:=xf;linarith
 exact_mod_cast (show (T:Z)<=((P n).filter (fun z=>qf (z-p)<=ε ^ 2)).card by exact this.le.trans (by exact_mod_cast h5))
theorem ic (L:Pt →ₗ[Z] Pt) (v:Pt) :
  ‖L v‖<=(‖L ((1:Z),(0:Z))‖ + ‖L ((0:Z),(1:Z))‖)*‖v‖:= by
 have hv:v=v.1 • ((1:Z),(0:Z))+v.2 • ((0:Z),(1:Z)):=by ext <;> simp
 have h1:|v.1|<=‖v‖:=by have:=norm_fst_le v;rwa[Real.norm_eq_abs] at this
 have h2:|v.2|<=‖v‖:=by have:=norm_snd_le v;rwa[Real.norm_eq_abs] at this
 calc ‖L v‖=‖v.1 • L ((1:Z),(0:Z))+v.2 • L ((0:Z),(1:Z))‖:= by
       conv_lhs=>rw[hv]
       rw[map_add,map_smul,map_smul]
   _<=|v.1| * ‖L ((1:Z),(0:Z))‖ + |v.2| * ‖L ((0:Z),(1:Z))‖:= by
       refine(norm_add_le _ _).trans ?_;rw[norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
   _<=‖v‖ * ‖L ((1:Z),(0:Z))‖ + ‖v‖ * ‖L ((0:Z),(1:Z))‖:=by gcongr
   _=_:=by ring
open scoped ENNReal in
theorem iq {P:ℕ->Z1 Pt} {hP:∀ n,(P n).Nonempty}
  {μ:PM Pt}
  (w6:Tendsto (fun n=>ac id (P n) (hP n)) atTop (𝓝 μ))
  {p:Pt} {e:Z} (hρ:0 < e)
  (hsupp:∀ q∈ball p e,aj (μ:Measure Pt) q)
  (hatom:(μ:Measure Pt) {p}=0)
  {r:ℕ->Z} (hrpos:∀ n,0 < r n) (mt:∀ ε>0,∀ᶠ n in atTop,r n<=ε)
  (L:Pt ≃ₗ[Z] Pt) (c:Pt) (i:Z) :
  ∀ᶠ n in atTop,((P n).filter (fun z=>gH L c p (r n) z∈cF i)).card<=
   ((P n).filter (fun z=>gH L c p (r n) z∈gV i/\
    1/2 < sig i (gH L c p (r n) z))).card:= by
 set cL:=‖L ((1:Z),(0:Z))‖ + ‖L ((0:Z),(1:Z))‖ with hcL
 have hcL0:0<=cL:=by positivity
 set d:=e/(4*(cL+1)) with hd
 have hd0:0 < d:=by positivity
 set g:Pt->Pt:=fun z=>L.symm (z-p) with hg
 have hgc:Continuous g:=
  (br L.symm).comp (continuous_id.sub Ze)
 have hsigc:Continuous (sig i):=by unfold sig;fun_prop
 have htauc:Continuous (tau i):=by unfold tau;fun_prop
 obtain ⟨G,hG⟩:∃ G:Set Pt,G={z | d < sig i (g z)/\6 * |tau i (g z)| < sig i (g z)}:=
  ⟨_,rfl⟩
 have hGo:IsOpen G:=hG ▸
  (isOpen_lt Ze (hsigc.comp hgc)).inter
   (isOpen_lt (Ze.mul (htauc.comp hgc).abs) (hsigc.comp hgc))
 set v₀:Pt:=(-(2*d)*Real.cos i,-(2*d)*Real.sin i) with hv0
 set q:Pt:=p+L v₀ with hq
 have hqG:q∈G:=by
  have hgq:g q=v₀:=by simp[hg,hq]
  have hs:sig i v₀=2*d:=by
   simp only[hv0,sig]
   linear_combination (2*d)*Real.sin_sq_add_cos_sq i
  have ht:tau i v₀=0:=by simp only[hv0,tau];ring
  rw[hG]
  show d < sig i (g q)/\6 * |tau i (g q)| < sig i (g q)
  rw[hgq,hs,ht,abs_zero,mul_zero];constructor <;> linarith
 have hqball:q∈ball p e:=by
  rw[mem_ball,dist_eq_norm,hq,add_sub_cancel_left];have h1:=ic L.toLinearMap v₀
  have h2:‖v₀‖<=2*d:=by
   rw[Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs];have hc:=Real.abs_cos_le_one i;have hs:=Real.abs_sin_le_one i;refine max_le ?_ ?_
   · rw[abs_mul,abs_neg,abs_of_pos (by positivity:(0:Z) < 2*d)]
     nlinarith
   · rw[abs_mul,abs_neg,abs_of_pos (by positivity:(0:Z) < 2*d)]
     nlinarith
  calc ‖L v₀‖<=cL * ‖v₀‖:=h1
    _<=cL*(2*d):=by gcongr
    _ < e:= by
      rw[hd]
      have:cL*(2*(e/(4*(cL+1))))=e*cL/(2*(cL+1)):= by field_simp;ring
      rw[this,div_lt_iff₀ (by positivity)]
      nlinarith
 have hGpos:0 < (μ:Measure Pt) G:=by
  obtain ⟨ε,hε,hεG⟩:=Metric.isOpen_iff.mp hGo q hqG;exact(hsupp q hqball ε hε).trans_le (Zb hεG)
 set m:=((μ:Measure Pt) G).toReal with hm
 have hm0:0 < m:=toReal_pos hGpos.ne' (Z7 _ _)
 obtain ⟨δ,hδ,hδm⟩:∃ δ>0,((μ:Measure Pt) (closedBall p δ)).toReal < m/2:= by
  have ht:=tendsto_measure_cthickening_of_isClosed (μ:=(μ:Measure Pt)) (s:={p})
   ⟨1,one_pos,Z7 _ _⟩ isClosed_singleton
  rw[hatom] at ht
  have wc:=ht.eventually (gt_mem_nhds (show (0:ℝ≥0∞) < ENNReal.ofReal (m/2) from
   ofReal_pos.mpr (by positivity)))
  obtain ⟨ε,hε,hεb⟩:=Metric.eventually_nhds_iff.mp wc
  refine ⟨ε/2,by positivity,?_⟩
  have:=hεb (show dist (ε/2) 0 < ε by rw[Real.dist_eq,sub_zero,abs_of_pos (by positivity)];linarith)
  rw[cthickening_singleton _ (by positivity)] at this
  exact ENNReal.toReal_lt_of_lt_ofReal this
 obtain ⟨R0,hR0⟩:=(an L c 4).subset_closedBall 0
 set a:=sig i (L.symm c) with ha
 set b:=tau i (L.symm c) with hb
 have h1:=mt (δ/(|R0| + 1)) (by positivity)
 have h2:=mt (d/(30*(|a| + |b| + 1))) (by positivity)
 have h3:=af (f:=fun _=>id) w6 isClosed_closedBall
  hδm
 have h4:=ad (f:=fun _=>id) w6 hGo
  (show m/2 < m by linarith)
 filter_upwards [h1,h2,h3,h4] with n xf xg hn3 z9
 have hr:=hrpos n
 have hA:((P n).filter (fun z=>gH L c p (r n) z∈cF i)).card<=
   aa id (P n) (closedBall p δ):= by
  refine Z2 fun z hz=>?_;rw[mem_filter] at hz ⊢;refine ⟨hz.1,?_⟩
  have hw:(r n)⁻¹ • (z-p)∈ag L c 4:=
   al.mpr (eV hz.2)
  have hn:=mem_closedBall_zero_iff.mp (hR0 hw);rw[norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr,inv_mul_le_iff₀ hr] at hn;rw[id,mem_closedBall,dist_eq_norm]
  have:r n*R0<=δ:= by
   calc r n*R0<=r n*(|R0| + 1):=by gcongr;linarith [le_abs_self R0]
     _<=δ/(|R0| + 1)*(|R0| + 1):=by gcongr
     _=δ:=div_mul_cancel₀ _ (by positivity)
  linarith
 have hB:aa id (P n) G<=((P n).filter (fun z=>gH L c p (r n) z∈gV i/\
    1/2 < sig i (gH L c p (r n) z))).card:= by
  refine Z2 fun z hz=>?_;have x1:=Z3 hz;refine Z4 ⟨x1.1,?_⟩;have hzG:=x1.2;rw[hG] at hzG;obtain ⟨hS,hU⟩:d < sig i (g z)/\6 * |tau i (g z)| < sig i (g z):=hzG
  have hu:gH L c p (r n) z=(r n)⁻¹ • g z-L.symm c:=by simp[fs,hg,map_sub,map_smul]
  have hsu:sig i (gH L c p (r n) z)=(r n)⁻¹ * sig i (g z)-a:=by rw[hu,j9,g9]
  have htu:tau i (gH L c p (r n) z)=(r n)⁻¹ * tau i (g z)-b:=by rw[hu,j7,g5]
  set ι:=(r n)⁻¹ with hιdef
  have hι:0 < ι:=inv_pos.mpr hr
  have hιd:30*(|a| + |b| + 1)<=ι*d:=by
   rw[le_div_iff₀ (by positivity)] at xg
   calc 30*(|a| + |b| + 1)=ι*(r n*(30*(|a| + |b| + 1))):= by
         rw[hιdef,<-mul_assoc,inv_mul_cancel₀ hr.ne',one_mul]
     _<=ι*d:=by gcongr
  have hιS:ι*d<=ι*sig i (g z):=by gcongr
  have hιU:6*(ι * |tau i (g z)|) < ι*sig i (g z):=by nlinarith
  have habs:|ι*tau i (g z)-b|<=ι * |tau i (g z)| + |b|:=by
   calc |ι*tau i (g z)-b|<=|ι*tau i (g z)| + |b|:=abs_sub _ _
     _=ι * |tau i (g z)| + |b|:=by rw[abs_mul,abs_of_pos hι]
  have e1:=le_abs_self a;have e2:=neg_abs_le a;have e3:=abs_nonneg b;refine ⟨?_,?_⟩
  · show |tau i _|<=(sig i _+3)/5
    rw[hsu,htu];linarith
  · rw[hsu]
    linarith
 have mu:(aa id (P n) (closedBall p δ):Z) < aa id (P n) G:=by linarith
 have q2:aa id (P n) (closedBall p δ) < aa id (P n) G:=by exact_mod_cast mu
 omega
theorem dh {ξ:ℕ->CountingMeasure} {D:ℕ}
  (hD:CountingMeasure.EventuallyDoubling ξ D) (A:Pt ≃ₗ[Z] Pt) (c:Pt) {r:Z}
  (hr:0 < r) :
  ∀ᶠ n in atTop,(ξ n).mass (ag A c (2*r))<=D*(1+(ξ n).mass (ag A c r)):= by
 have:=hD ((smulOfNeZero Z Pt r hr.ne').trans A) c
 simpa only [cy A c hr,mul_one,mul_comm r 2] using this
theorem d6 {R:Z} {i:ℕ} (hi:4*(|R| + 1) < 2 ^ i) :
  closedBall (0:Pt) R⊆dO (2 ^ i*(1/2)):= by
 intro x hx;rw[mem_closedBall_zero_iff,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at hx;have hR:=le_abs_self R
 have h1:|x.1|<=|R| + 1:=by linarith [(le_max_left _ _).trans hx]
 have h2:|x.2|<=|R| + 1:=by linarith [(le_max_right _ _).trans hx]
 have kp:=pow_le_pow_left₀ (abs_nonneg _) h1 2;have xo:=pow_le_pow_left₀ (abs_nonneg _) h2 2
 have h3:2*(|R| + 1)<=2 ^ i*(1/2):=by linarith
 have h3':=pow_le_pow_left₀ (by positivity) h3 2
 rw[ig,qf,<-sq_abs x.1,<-sq_abs x.2];nlinarith
end EllipseMeasure
open EllipseMeasure
theorem gT {k M:ℕ} (hk:4<=k) (hM:1<=M)
  (hunb:∀ N:ℕ,∃ P:Z1 Pt,InF k M P/\N<=P.card) :
  ∃ (D:ℕ) (ξ:CountingMeasure),ξ.IsInfinite/\ξ.Doubling D:= by
 obtain ⟨A,hA1,hA⟩:=jL hk hM;have hA':fQ k M A:=hA;obtain ⟨S,-,μ,-,w6,hline,hint⟩:=gu hk hM hunb
 set D:=1+gU.card*A with hD
 set T:=D+1 with hT
 have hdirs:gU.card=33:=by rfl
 have zg:2<=T:=by rw[hT,hD,hdirs];omega
 obtain ⟨p,hp⟩:=hint;obtain ⟨b,hρ,hball⟩:=Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp);have hsupp:∀ q∈ball p b,aj (μ:Measure Pt) q:=fun q hq=>hball hq
 have hatom:(μ:Measure Pt) {p}=0:=by
  refine Za (t:={z:Pt | 1*z.1+0*z.2=p.1}) ?_
   (hline _ ⟨1,0,p.1,by simp,rfl⟩)
  intro z hz;rw[Set.mem_singleton_iff] at hz;subst hz;simp
 have hrad:∀ n,∃ r>0,T<=(S.P n).card->
   ((S.P n).filter (fun z=>qf (z-p)<=(r/2) ^ 2)).card < T/\
   T<=((S.P n).filter (fun z=>qf (z-p)<=r ^ 2)).card/\
   ∀ ε>0,T<=((S.P n).filter (fun z=>qf (z-p)<=ε ^ 2)).card->r<=ε:= by
  intro n
  by_cases h:T<=(S.P n).card
  · obtain ⟨r,hr,h1,h2,h3⟩:=eH (S.P n) p zg h
    exact ⟨r,hr,fun _=>⟨h1,h2,h3⟩⟩
  · exact ⟨1,one_pos,fun h'=>absurd h' h⟩
 choose r hrpos hrprop using hrad
 have hbig:∀ᶠ n in atTop,T<=(S.P n).card:=S.card_tendsto.eventually_ge_atTop T
 have mt:∀ ε>0,∀ᶠ n in atTop,r n<=ε:=fun ε hε=>by
  filter_upwards [hbig,eK w6 S.card_tendsto
   (hsupp p (mem_ball_self hρ)) T hε] with n h1 h2
  exact(hrprop n h1).2.2 ε hε h2
 set ξ:ℕ->CountingMeasure:=fun n=>jM (S.P n) p (r n) with hξ
 have hED:CountingMeasure.EventuallyDoubling ξ D:=by
  intro L c
  have hgap:=(Finset.eventually_all gU).2 fun j _=>
   iq w6 hρ hsupp hatom hrpos mt L c (ang j)
  filter_upwards [hgap] with n hn
  simp only[hξ];rw[cn _ _ (hrpos n).ne',cn _ _ (hrpos n).ne'];exact it hA' (S.inF n) (gH L c p (r n)) hn
 have hiter:∀ i:ℕ,∀ᶠ n in atTop,
   (ξ n).mass (dO (2 ^ i*(1/2)))<=CountingMeasure.iterBound D (T-1) i:= by
  intro i
  induction i with
  | zero=>
   filter_upwards [hbig] with n hn
   have:=(hrprop n hn).1;simp only[hξ,CountingMeasure.iterBound,pow_zero,one_mul]
   rw[eD _ _ (hrpos n),show r n*(1/2)=r n/2 by ring]
   omega
  | succ i ih=>
   filter_upwards [ih,dh hED (LinearEquiv.refl Z Pt) 0
    (r:=2 ^ i*(1/2)) (by positivity)] with n h1 h2
   rw[show (2:Z) ^ (i+1)*(1/2)=2*(2 ^ i*(1/2)) by ring]
   simp only[CountingMeasure.iterBound];exact h2.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left h1 _))
 have hbd:∀ K:Set Pt,IsCompact K->∃ B:ℕ,∀ n,(ξ n).mass K<=B:=by
  intro K hK;obtain ⟨R0,hR0⟩:=hK.isBounded.subset_closedBall 0;obtain ⟨i,hi⟩:=pow_unbounded_of_one_lt (4*(|R0| + 1)) (one_lt_two:(1:Z) < 2);obtain ⟨N,hN⟩:=eventually_atTop.mp (hiter i)
  refine ⟨CountingMeasure.iterBound D (T-1) i+∑ m∈Finset.range N,(S.P m).card,
   fun n=>?_⟩
  by_cases hn:N<=n
  · have h1:=(ξ n).mass_mono (hR0.trans (d6 hi))
     (an _ _ _)
    have h2:=hN n hn;omega
  · have h1:(ξ n).mass K<=(S.P n).card:=i5 _ _ (hrpos n).ne' _
    have h2:(S.P n).card<=∑ m∈Finset.range N,(S.P m).card:=
     single_le_sum (f:=fun m=>(S.P m).card) (fun _ _=>Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
    omega
 obtain ⟨φ,a,hφ,hv⟩:=cu ξ hbd
 have hηD:a.Doubling D:=cf hv
  (fun L c=>hφ.tendsto_atTop.eventually (hED L c))
 have hT1:T<=a.mass (dO 1):=by
  obtain ⟨n,xf,xg⟩:=((hφ.tendsto_atTop.eventually hbig).and
   (hv.mass_le_of_isCompact (bd (LinearEquiv.refl Z Pt) 0 1))).exists
  have h:=(hrprop (φ n) xf).2.1
  have e:(ξ (φ n)).mass (dO 1) =
    ((S.P (φ n)).filter (fun z=>qf (z-p)<=r (φ n) ^ 2)).card:= by
   simp only[hξ];rw[eD _ _ (hrpos _),mul_one]
  have hn2':(ξ (φ n)).mass (dO 1)<=a.mass (dO 1):=xg;omega
 refine ⟨D,a,?_,hηD⟩
 by_contra h
 have:=a.mass_le_of_finite hηD (Set.not_infinite.mp h) (dO 1);omega
end BLBC
end
section
open Set Filter Topology
namespace BLBC
namespace CountingMeasure
theorem ie (B:Pt ≃ᵃ[Z] Pt) {s:Set Pt} {p:Pt}:p∈B.symm '' s↔B p∈s:=by
 constructor
 · rintro ⟨x,hx,rfl⟩;simpa using hx
 · intro h;exact ⟨B p,h,by simp⟩
theorem iZ (s a b:Z) (hs:0 < s) (ha:0 < a) (p:Pt) :
  qf ((a7 (s*a) a (by positivity) ha.ne').symm p)<=b ^ 2↔
   qf ((a7 s 1 hs.ne' one_ne_zero).symm p)<=(a*b) ^ 2:= by
 simp only[diagEquiv_symm_apply,qf,div_one]
 have e:(p.1/(s*a)) ^ 2+(p.2/a) ^ 2=((p.1/s) ^ 2+p.2 ^ 2)/a ^ 2:=by field_simp
 rw[e,div_le_iff₀ (by positivity),mul_pow]
 constructor <;> intro h <;> linarith
theorem axis_finite_and_mass_le (ξ:CountingMeasure) {D:ℕ} (hD:ξ.Doubling D) :
  (iw∩Function.support ξ.mult).Finite/\ξ.mass iw<=D:=
 ξ.finite_and_mass_le fun F hF=>ξ.sum_axis_le hD F fun _ hx=>(hF hx).1
theorem gP {D:ℕ} (ξ₀:CountingMeasure) (hinf₀:ξ₀.IsInfinite)
  (hD₀:ξ₀.Doubling D) :
  ∃ ξ:CountingMeasure,ξ.IsInfinite/\ξ.Doubling D/\
   ∀ a:CountingMeasure,a.IsInfinite->a.Doubling D->∀ p q:Pt,p≠q->
    a.mass (line[Z,p,q]:Set Pt)<=ξ.mass iw:= by
 set LM:Set ℕ:={m | ∃ ξ:CountingMeasure,ξ.IsInfinite/\ξ.Doubling D/\
  ∃ p q:Pt,p≠q/\ξ.mass (line[Z,p,q]:Set Pt)=m} with hLM
 have k5:LM.Nonempty:=by
  refine ⟨_,ξ₀,hinf₀,hD₀,(0:Pt),((1,0):Pt),?_,rfl⟩;intro h;have:=congrArg Prod.fst h;simp at this
 have hbdd:BddAbove LM:=by
  refine ⟨D,?_⟩
  rintro m ⟨ξ,-,hD,p,q,hpq,rfl⟩
  exact(ξ.line_finite_and_mass_le hD hpq).2
 obtain ⟨ξ,hinf,hD,p,q,hpq,hm⟩:=Nat.sSup_mem k5 hbdd
 set C:=dL p q hpq
 refine ⟨ξ.map C.symm,hinf.map _,hD.map _,fun a hηinf hηD p' q' hpq'=>?_⟩
 have h1:(ξ.map C.symm).mass iw=sSup LM:=by
  have hCC:C.symm.symm=C:=AffineEquiv.ext fun _=>rfl;rw[f3,hCC,cz,hm]
 rw[h1];exact le_csSup hbdd ⟨a,hηinf,hηD,p',q',hpq',rfl⟩
theorem exists_radii (ξ:CountingMeasure) (hinf:ξ.IsInfinite) {T:ℕ} (hT:ξ.mult 0 < T) :
  ∃ a:ℕ->Z,∀ n:ℕ,0 < a n/\
   ξ.mass (ag (a7 ((n:Z)+1) 1 (by positivity) one_ne_zero) 0 (a n/2)) < T/\
   T<=ξ.mass (ag (a7 ((n:Z)+1) 1 (by positivity) one_ne_zero) 0 (a n)):= by
 have:=fun n:ℕ=>ξ.exists_radius hinf
  (a7 ((n:Z)+1) 1 (by positivity) one_ne_zero) 0 hT
 choose a ha h1 h2 using this
 exact ⟨a,fun n=>⟨ha n,h1 n,h2 n⟩⟩
theorem tendsto_scale (ξ:CountingMeasure) {T:ℕ} (a:ℕ->Z) (mv:∀ n,0 < a n)
  (hlarge:∀ n:ℕ,
   T<=ξ.mass (ag (a7 ((n:Z)+1) 1 (by positivity) one_ne_zero) 0 (a n)))
  (hfin:(iw∩Function.support ξ.mult).Finite) (haxis:ξ.mass iw < T)
  (C:Z) (hC:0 < C):∀ᶠ n:ℕ in atTop,C < ((n:Z)+1)*a n:= by
 have hS:=ξ.locFin (closedBall (0:Pt) C) isBounded_closedBall
 obtain ⟨δ,hδ,hδlt⟩:=aD
  (S:=(fun p:Pt=>|p.2|) ''
   ((closedBall (0:Pt) C∩Function.support ξ.mult)∩{p | p.2≠0}))
  ((hS.subset inter_subset_left).image _)
  (by rintro _ ⟨p,hp,rfl⟩;exact abs_pos.mpr hp.2)
 obtain ⟨N,hN⟩:=exists_nat_gt (C/δ)
 filter_upwards [eventually_ge_atTop N] with n hn
 by_contra mx
 rw[not_lt] at mx
 set s:Z:=(n:Z)+1 with hsdef
 have hs:1<=s:=by rw[hsdef];linarith [(n.cast_nonneg:(0:Z)<=n)]
 have xp:0 < s:=by linarith
 have hNs:C/δ < s:=by
  have:(N:Z)<=n:=by exact_mod_cast hn
  linarith
 have hsδ:C/s < δ:=by
  rw[div_lt_iff₀ xp];rw[div_lt_iff₀ hδ] at hNs;linarith
 have kk:ag (a7 s 1 xp.ne' one_ne_zero) 0 (a n)∩Function.support ξ.mult⊆
   iw:= by
  rintro p ⟨hp,hpsupp⟩
  by_contra hp2
  have hp2':p.2≠0:=hp2;rw[al] at hp;simp only[diagEquiv_symm_apply,qf,sub_zero,div_one] at hp;have ha0:0<=a n:=(mv n).le
  have h1:=abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg p.2]:(p.1/s) ^ 2<=a n ^ 2) ha0
  have h2:=abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (p.1/s)]:p.2 ^ 2<=a n ^ 2) ha0
  have kp:-(s*a n)<=p.1/\p.1<=s*a n:=by
   constructor
   · have:=h1.1;rw[le_div_iff₀ xp] at this;linarith
   · have:=h1.2;rw[div_le_iff₀ xp] at this;linarith
  have han:a n<=C/s:=by rw[le_div_iff₀ xp];linarith
  have hCs:C/s<=C:=div_le_self hC.le hs
  have hmem:p∈(closedBall (0:Pt) C∩Function.support ξ.mult)∩
    {p | p.2≠0}:= by
   refine ⟨⟨?_,hpsupp⟩,hp2'⟩;rw[mem_closedBall_zero_iff,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
   exact max_le (abs_le.mpr ⟨by linarith [kp.1],by linarith [kp.2]⟩)
    (abs_le.mpr ⟨by linarith [h2.1],by linarith [h2.2]⟩)
  have h3:δ < |p.2|:=hδlt _ ⟨p,hmem,rfl⟩;have h4:|p.2|<=a n:=abs_le.mpr h2;linarith
 have h5:=ξ.mass_le_mass kk hfin;have h6:T<=ξ.mass (ag (a7 s 1 xp.ne' one_ne_zero) 0 (a n)):=hlarge n;omega
theorem jk {D:ℕ} (ξ:CountingMeasure) (hinf:ξ.IsInfinite) (hD:ξ.Doubling D)
  (hmax:∀ b:CountingMeasure,b.IsInfinite->b.Doubling D->∀ p q:Pt,p≠q->
   b.mass (line[Z,p,q]:Set Pt)<=ξ.mass iw):False:= by
 set m:=ξ.mass iw with hm
 obtain ⟨hfin,hmD⟩:=ξ.axis_finite_and_mass_le hD
 set T:=D+1 with hT
 have hT0:ξ.mult 0 < T:=by
  have:ξ.mass {0}<=m:=
   ξ.mass_le_mass (fun p hp=>by rw[hp.1];rfl) hfin
  rw[mass_singleton] at this;omega
 obtain ⟨a,ha⟩:=ξ.exists_radii hinf hT0
 have hs:∀ n:ℕ,(0:Z) < (n:Z)+1:=fun n=>by positivity
 let K:ℕ->Pt ≃ᵃ[Z] Pt:=fun n=>
  (a7 (((n:Z)+1)*a n) (a n) (by have:=(ha n).1;positivity)
   (ha n).1.ne').symm.toAffineEquiv
 let ξn:ℕ->CountingMeasure:=fun n=>ξ.map (K n)
 have hdisk:∀ n c,(ξn n).mass (dO c) =
   ξ.mass (ag (a7 ((n:Z)+1) 1 (by positivity) one_ne_zero) 0 (a n*c)):= by
  intro n c;simp only[ξn];rw[f3];congr 1;ext p;rw[ie,ig,al,sub_zero,coe_toAffineEquiv];exact iZ _ _ _ (hs n) (ha n).1 p
 have hξnD:∀ n,(ξn n).Doubling D:=fun n=>hD.map (K n)
 have hclosed:∀ j:ℕ,closedBall (0:Pt) (j+1)⊆dO (2 ^ (j+2)*(1/2)):=by
  intro j p hp;rw[mem_closedBall_zero_iff,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at hp;have h1:=abs_le.mp ((le_max_left _ _).trans hp);have h2:=abs_le.mp ((le_max_right _ _).trans hp)
  have hj:(j:Z)+1<=2 ^ j:=by
   have:j+1<=2 ^ j:=Nat.lt_two_pow_self;exact_mod_cast this
  have e:(2:Z) ^ (j+2)*(1/2)=2*2 ^ j:=by ring
  rw[ig,e];unfold qf
  have hp1:p.1 ^ 2<=(2 ^ j) ^ 2:=by nlinarith
  have hp2:p.2 ^ 2<=(2 ^ j) ^ 2:=by nlinarith
  nlinarith [pow_pos (show (0:Z) < 2 by norm_num) j]
 have hB:∀ n (j:ℕ),(ξn n).mass (closedBall (0:Pt) (j+1))<=
   iterBound D D (j+2):= by
  intro n j
  have hb:(ξn n).mass (ag (LinearEquiv.refl Z Pt) 0 (1/2))<=D:=by
   have:=(ha n).2.1;rw[<-mul_one_div,<-hdisk] at this;exact Nat.lt_succ_iff.mp this
  exact((ξn n).mass_mono (hclosed j) (an _ _ _)).trans
   ((hξnD n).mass_le_iterBound _ _ (by norm_num) hb (j+2))
 have hbd:∀ K:Set Pt,IsCompact K->∃ B:ℕ,∀ n,(ξn n).mass K<=B:=by
  intro K hK;obtain ⟨R,hR⟩:=hK.isBounded.subset_closedBall 0;refine ⟨iterBound D D (⌈R⌉₊ + 2),fun n=>le_trans ?_ (hB n ⌈R⌉₊)⟩
  refine(ξn n).mass_mono (hR.trans (Metric.closedBall_subset_closedBall ?_))
   isBounded_closedBall
  linarith [Nat.le_ceil R]
 obtain ⟨φ,b,hφ,hv⟩:=cu ξn hbd
 have hηD:b.Doubling D:=
  cf hv (EventuallyDoubling.of_forall fun n=>hξnD (φ n))
 have hK:∀ K,IsCompact K->∀ᶠ n in atTop,(ξn (φ n)).mass K<=b.mass K:=fun K hK=>
  hv.mass_le_of_isCompact hK
 have hT1:T<=b.mass (dO 1):=by
  obtain ⟨n,hn⟩:=(hK (dO 1) (bd _ _ _)).exists;refine le_trans ?_ hn;rw[hdisk,mul_one];exact(ha (φ n)).2.2
 have hηinf:b.IsInfinite:=by
  by_contra h
  have:=b.mass_le_of_finite hηD (Set.not_infinite.mp h) (dO 1);omega
 obtain ⟨r,hr,-,kk⟩:=b.exists_small_ellipse (LinearEquiv.refl Z Pt) 0
 have wc:∀ᶠ n:ℕ in atTop,m<=(ξn n).mass (dO r):=by
  set F:=hfin.toFinset
  set C:Z:=(∑ x∈F,|x.1|)/r+1
  have hC:0 < C:=by positivity
  filter_upwards [ξ.tendsto_scale a (fun n=>(ha n).1) (fun n=>(ha n).2.2) hfin (by omega)
   C hC] with n hn
  rw[hdisk,hm,ξ.mass_eq_sum hfin];refine ξ.sum_le_mass F (fun x hx=>?_) (ξ.locFin _ (an _ _ _));rw[Finset.mem_coe,Set.Finite.mem_toFinset] at hx;have hx2:x.2=0:=hx.1;rw[al,sub_zero];simp only[diagEquiv_symm_apply,qf,div_one,hx2]
  have hxF:|x.1|<=∑ x∈F,|x.1|:=
   single_le_sum (f:=fun x:Pt=>|x.1|) (fun _ _=>abs_nonneg _)
    (by rw[Set.Finite.mem_toFinset];exact hx)
  have hCr:(∑ x∈F,|x.1|) < C*r:=by
   have:C*r=(∑ x∈F,|x.1|)+r:= by simp only[C];rw[add_mul,div_mul_cancel₀ _ hr.ne',one_mul]
   linarith
  have h1:|x.1| / ((n:Z)+1)<=a n*r:=by
   rw[div_le_iff₀ (hs n)];nlinarith
  have h2:(x.1/((n:Z)+1)) ^ 2<=(a n*r) ^ 2:=by
   rw[<-sq_abs,abs_div,abs_of_pos (hs n)]
   exact pow_le_pow_left₀ (by positivity) h1 2
  linarith
 have hm0:m<=b.mult 0:=by
  obtain ⟨n,xf,xg⟩:=((hφ.tendsto_atTop.eventually wc).and
   (hK _ (bd (LinearEquiv.refl Z Pt) 0 r))).exists
  have:b.mass (dO r)<=b.mass {0}:=
   b.mass_le_mass kk (Set.toFinite _)
  rw[mass_singleton] at this;have hn2':(ξn (φ n)).mass (dO r)<=b.mass (dO r):=xg;omega
 obtain ⟨q,hq,qo⟩:=(hηinf.sdiff (Set.finite_singleton (0:Pt))).nonempty;have hq0':(0:Pt)≠q:=fun h=>qo h.symm;have hline:=b.line_finite_and_mass_le hηD hq0'
 have vr:b.mult 0+b.mult q<=b.mass (line[Z,(0:Pt),q]:Set Pt):=by
  rw[<-Finset.sum_pair hq0'];refine b.sum_le_mass _ ?_ hline.1;intro x hx
  simp only[coe_insert,Finset.coe_singleton,Set.mem_insert_iff,
   Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · exact left_mem_affineSpan_pair Z _ _
  · exact right_mem_affineSpan_pair Z _ _
 have hmax':=hmax b hηinf hηD 0 q hq0';have hq1:1<=b.mult q:=Nat.one_le_iff_ne_zero.mpr hq;omega
end CountingMeasure
open CountingMeasure
theorem fz (D:ℕ) (ξ:CountingMeasure) (hinf:ξ.IsInfinite) :
  ¬ ξ.Doubling D:= by
 intro hD;obtain ⟨ξ',hinf',mm,hmax⟩:=gP ξ hinf hD;exact jk ξ' hinf' mm hmax
end BLBC
end
section
namespace BLBC
def IslandConclusion (k M:ℕ):Prop:=
 ∃ N:ℕ,∀ P:Z1 Pt,N<=P.card->NoKCollinear k P->
  ∃ W:Z1 Pt,∃ p:Pt,IsIsland P W/\W.card=M/\p∈P/\p∉W/\∀ q∈W,Sees P p q
theorem cH (k M:ℕ) :
  IslandConclusion k M↔∃ N:ℕ,∀ P:Z1 Pt,InF k M P->P.card < N:= by
 constructor
 · rintro ⟨N,hN⟩
   refine ⟨N,fun P hP=>?_⟩
   by_contra mu
   push Not at mu;obtain ⟨W,p,hW,hWc,hp,mj,hsee⟩:=hN P mu hP.1;obtain ⟨q,hq,hnot⟩:=hP.2 W hW hWc p hp mj;exact hnot (hsee q hq)
 · rintro ⟨N,hN⟩
   refine ⟨N,fun P hP hno=>?_⟩
   by_contra hcon
   have hF:InF k M P:=by
    refine ⟨hno,fun W hW hWc p hp mj=>?_⟩
    by_contra hall
    push Not at hall;exact hcon ⟨W,p,hW,hWc,hp,mj,hall⟩
   exact absurd (hN P hF) (not_lt.mpr hP)
def dQ (k ℓ:ℕ):Prop:=
 ∃ N:ℕ,∀ P:Z1 Pt,N<=P.card->
  HasKCollinear k P\/∃ S:Z1 Pt,IsVisibleClique P S/\S.card=ℓ
theorem em (P:Z1 Pt):IsVisibleClique P ∅:=
 ⟨empty_subset _,by simp⟩
theorem IsVisibleClique.insert {P S:Z1 Pt} (hS:IsVisibleClique P S) {p:Pt}
  (hp:p∈P) (hsee:∀ q∈S,Sees P p q):IsVisibleClique P (insert p S):= by
 refine ⟨insert_subset hp hS.1,?_⟩;rw[coe_insert];exact Set.pairwise_insert.mpr ⟨hS.2,fun q hq _=>⟨hsee q hq,(hsee q hq).symm⟩⟩
theorem dg {k:ℕ} (hI:∀ M,1<=M->IslandConclusion k M) :
  ∀ ℓ,dQ k ℓ:= by
 intro ℓ
 induction ℓ with
 | zero=>exact ⟨0,fun P _=>Or.inr ⟨∅,em P,rfl⟩⟩
 | succ ℓ ih=>
  obtain ⟨N',qm⟩:=ih;obtain ⟨N,hN⟩:=hI (max N' 1) (le_max_right _ _);refine ⟨N,fun P hP=>?_⟩
  by_cases hc:HasKCollinear k P
  · exact Or.inl hc
  right
  obtain ⟨W,p,hW,hWc,hp,mj,hsee⟩:=hN P hP ((eA k P).mpr hc)
  rcases qm W (by rw[hWc];exact le_max_left _ _) with wx | ⟨S,hS,hSc⟩
  · exact absurd (wx.mono hW.1) hc
  have hSP:IsVisibleClique P S:=(hW.isVisibleClique_iff hS.1).mp hS;have hpS:p∉S:=fun h=>mj (hS.1 h);refine ⟨insert p S,hSP.insert hp (fun q hq=>hsee q (hS.1 hq)),?_⟩;rw[card_insert_of_notMem hpS,hSc]
theorem cg (hI:∀ k M,4<=k->1<=M->IslandConclusion k M)
  (k ℓ:ℕ):dQ k ℓ:= by
 obtain ⟨N,hN⟩:=dg (hI (max k 4) · (le_max_right _ _)) ℓ;exact ⟨N,fun P hP=>(hN P hP).imp_left (fun h=>h.of_le (le_max_left _ _))⟩
end BLBC
end
section
open MeasureTheory Set Filter Topology
namespace BLBC
theorem ik {k M:ℕ} (hk:4<=k) (hM:1<=M):IslandConclusion k M:=by
 rw[cH]
 by_contra hcon
 push Not at hcon;obtain ⟨D,ξ,hinf,hD⟩:=gT hk hM hcon;exact fz D ξ hinf hD
theorem big_line_big_clique (k ℓ:ℕ) :
  ∃ N:ℕ,∀ P:Z1 Pt,N<=P.card->
   HasKCollinear k P\/∃ S:Z1 Pt,IsVisibleClique P S/\S.card=ℓ:=
 cg (fun _ _ hk hM=>ik hk hM) k ℓ
end BLBC
end
theorem OMA.solution:type_of% @OMA.S_wp_big_line_big_clique_conjecture.main:=by
 classical
 intro k ℓ _ _
 let e:EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] ℝ × ℝ :=
  { toFun:=fun p=>(p 0,p 1)
    invFun:=fun q=>WithLp.toLp 2 ![q.1,q.2]
    map_add':=fun _ _=>rfl
    map_smul':=fun _ _=>rfl
    left_inv:=fun p=>by ext i; fin_cases i <;> rfl
    right_inv:=fun _=>rfl }
 obtain ⟨N,hN⟩:=BLBC.big_line_big_clique ℓ k
 refine ⟨N,fun S hS=>?_⟩
 have hSc:(S.image e).card=S.card:=Finset.card_image_of_injective S e.injective
 rcases hN (S.image e) (by rw [hSc]; exact hS) with ⟨L,hLS,hLc,hcol⟩ | ⟨K,⟨hKS,hvis⟩,hKc⟩
 · refine Or.inl ⟨L.image e.symm,?_,?_,?_⟩
   · intro x hx; obtain ⟨y,hy,rfl⟩:=Z5 hx; obtain ⟨z,hz,rfl⟩:=Z5 (hLS hy); simpa using hz
   · rw [Finset.card_image_of_injective L e.symm.injective,hLc]
   · rw [collinear_iff_exists_forall_eq_smul_vadd]
     obtain ⟨p₀,v,hpv⟩:=(collinear_iff_exists_forall_eq_smul_vadd (L:Set (ℝ × ℝ))).mp hcol
     refine ⟨e.symm p₀,e.symm v,fun q hq=>?_⟩
     obtain ⟨x,hx,rfl⟩:=Z5 hq
     obtain ⟨t,ht⟩:=hpv x hx
     exact ⟨t,by rw [ht,vadd_eq_add,vadd_eq_add,map_add,map_smul]⟩
 · refine Or.inr ⟨K.image e.symm,?_,?_,fun v hv w hw hvw u hu hm=>?_⟩
   · intro x hx; obtain ⟨y,hy,rfl⟩:=Z5 hx; obtain ⟨z,hz,rfl⟩:=Z5 (hKS hy); simpa using hz
   · rw [Finset.card_image_of_injective K e.symm.injective,hKc]
   · obtain ⟨v',hv',rfl⟩:=Z5 hv; obtain ⟨w',hw',rfl⟩:=Z5 hw
     have hne:v'≠w':=fun h=>hvw (by rw [h])
     have hmem:e u ∈ openSegment ℝ v' w':=by
       rcases hm with ⟨a,b,ha,hb,h1,hab⟩
       refine ⟨a,b,ha,hb,h1,?_⟩
       have:=congrArg e hab; simpa [map_add,map_smul] using this
     refine (hvis hv' hw' hne).2 (e u) (Finset.mem_image_of_mem e hu)
       ⟨mem_segment_iff_wbtw.mp (openSegment_subset_segment ℝ v' w' hmem),?_,?_⟩
     · intro h; rcases hmem with ⟨a,b,_,hb,h1,hab⟩
       have h2:a•v'+b•w'=a•v'+b•v':=hab.trans (h.trans ((one_smul ℝ v').symm.trans (by rw [←h1,add_smul])))
       exact hb.ne' ((smul_eq_zero.mp (by rw [smul_sub,sub_eq_zero]; exact add_left_cancel h2)).resolve_right (sub_ne_zero.mpr hne.symm))
     · intro h; rcases hmem with ⟨a,b,ha,_,h1,hab⟩
       have h2:a•v'+b•w'=a•w'+b•w':=hab.trans (h.trans ((one_smul ℝ w').symm.trans (by rw [←h1,add_smul])))
       exact ha.ne' ((smul_eq_zero.mp (by rw [smul_sub,sub_eq_zero]; exact add_right_cancel h2)).resolve_right (sub_ne_zero.mpr hne))
